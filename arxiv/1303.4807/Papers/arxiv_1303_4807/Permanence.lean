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

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Papers.arxiv_1303_4807.System

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Order.IntermediateValue

/-!
# Positive Invariance and Truncated Flow Bounds

Establishes global bounds for Bohr almost periodic functions on `ℝ`, uniform Lipschitz bounds
for the two-species two-patch vector field on compact cubes, and positive invariance of both the
open positive orthant `(0, ∞)^4` and the closed nonnegative orthant `ℝ^4_{+0}` (Lemma 2.1).

## Main declarations

* **Global bounds of almost periodic functions**: `infNonneg_le_all`, `le_supNonneg_all`,
  `abs_le_supNonneg_all`.
* **Truncated global flow**: `clampBox`, `truncatedPatchField`,
  `CompetitivePatchParams.exists_lipschitz_on_box`,
  `CompetitivePatchParams.exists_lipschitz_truncatedPatchField`,
  `CompetitivePatchParams.eq_nonautFlow_of_isSolutionOn`.
* **Positive invariance (Lemma 2.1)**: `CompetitivePatchParams.posOrthant_invariant_Icc`,
  `CompetitivePatchParams.posOrthant_invariant`,
  `CompetitivePatchParams.nonnegOrthant_invariant_Icc`,
  `CompetitivePatchParams.nonnegOrthant_invariant`.

## Source correspondence

* Source file in `arXiv:1303.4807v1`:
  - Lemma 2.1 (Section 2, lines 148–150): `CompetitivePatchParams.nonnegOrthant_invariant`
    and `CompetitivePatchParams.posOrthant_invariant`.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_1303_4807

/-! ### 1. Global Bounds for Bohr Almost Periodic Functions on `ℝ` -/

section AlmostPeriodicBounds

/-- Every value `f t` (`t ∈ ℝ`) of a Bohr almost periodic function satisfies
`infNonneg f ≤ f t`. -/
theorem infNonneg_le_all {f : ℝ → ℝ} (hf : IsAlmostPeriodic f) (t : ℝ) :
    infNonneg f ≤ f t := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨τ, _, hτ_ap⟩ := hf.exists_mem_almostPeriods_ge hε (-t)
  have hnonneg : 0 ≤ t + τ := by linarith
  have hdist : |f (t + τ) - f t| ≤ ε := by
    have hd := (mem_almostPeriods_iff.mp hτ_ap) t
    rwa [Real.dist_eq] at hd
  have h1 : infNonneg f ≤ f (t + τ) := infNonneg_le_of_isAlmostPeriodic hf hnonneg
  have h2 : f (t + τ) - f t ≤ ε := (abs_le.mp hdist).2
  linarith [h1, h2]

/-- Every value `f t` (`t ∈ ℝ`) of a Bohr almost periodic function satisfies
`f t ≤ supNonneg f`. -/
theorem le_supNonneg_all {f : ℝ → ℝ} (hf : IsAlmostPeriodic f) (t : ℝ) :
    f t ≤ supNonneg f := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨τ, _, hτ_ap⟩ := hf.exists_mem_almostPeriods_ge hε (-t)
  have hnonneg : 0 ≤ t + τ := by linarith
  have hdist : |f (t + τ) - f t| ≤ ε := by
    have hd := (mem_almostPeriods_iff.mp hτ_ap) t
    rwa [Real.dist_eq] at hd
  have h1 : f (t + τ) ≤ supNonneg f := le_supNonneg_of_isAlmostPeriodic hf hnonneg
  have h2 : -ε ≤ f (t + τ) - f t := (abs_le.mp hdist).1
  linarith [h1, h2]

/-- If `f` is Bohr almost periodic and nonnegative on `ℝ`, then `|f t| ≤ supNonneg f` for all
`t : ℝ`. -/
theorem abs_le_supNonneg_all {f : ℝ → ℝ} (hf : IsAlmostPeriodic f)
    (hnonneg : ∀ t, 0 ≤ f t) (t : ℝ) :
    |f t| ≤ supNonneg f := by
  rw [abs_of_nonneg (hnonneg t)]
  exact le_supNonneg_all hf t

end AlmostPeriodicBounds

/-! ### 2. Truncated Vector Field and Local Lipschitz Property -/

section TruncatedFlow

/-- Coordinatewise clamping of `z : State` into the cube `[-R, R]^4`. -/
@[expose] def clampBox (R : ℝ) (z : State) : State :=
  fun i ↦ max (-R) (min R (z i))

/-- Definitional unfolding of `clampBox`. -/
theorem clampBox_def (R : ℝ) (z : State) :
    clampBox R z = fun i ↦ max (-R) (min R (z i)) :=
  rfl

/-- Evaluation of `clampBox` at coordinate `i`. -/
@[simp]
theorem clampBox_apply (R : ℝ) (z : State) (i : Fin 4) :
    clampBox R z i = max (-R) (min R (z i)) :=
  rfl

/-- `clampBox R` fixes states whose coordinates all satisfy `|z i| ≤ R`. -/
theorem clampBox_eq_self {R : ℝ} {z : State} (hz : ∀ i, |z i| ≤ R) :
    clampBox R z = z := by
  ext i
  obtain ⟨hlow, hhigh⟩ := abs_le.mp (hz i)
  simp [clampBox_apply, min_eq_right hhigh, max_eq_right hlow]

/-- When `0 ≤ R`, every coordinate of `clampBox R z` has absolute value at most `R`. -/
theorem abs_clampBox_le {R : ℝ} (hR : 0 ≤ R) (z : State) (i : Fin 4) :
    |clampBox R z i| ≤ R := by
  rw [clampBox_apply, abs_le]
  refine ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem abs_min_sub_min_le (r x y : ℝ) : |min r x - min r y| ≤ |x - y| := by
  rcases le_total r x with hrx | hxr <;> rcases le_total r y with hry | hyr
  · simp [min_eq_left hrx, min_eq_left hry]
  · rw [min_eq_left hrx, min_eq_right hyr]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [min_eq_right hxr, min_eq_left hry]
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · simp [min_eq_right hxr, min_eq_right hyr]

/-- `clampBox R` is `1`-Lipschitz on `State = Fin 4 → ℝ`. -/
theorem lipschitzWith_clampBox (R : ℝ) : LipschitzWith 1 (clampBox R) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro z₁ z₂
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  rw [Real.dist_eq, clampBox_apply, clampBox_apply, max_comm (-R), max_comm (-R)]
  exact ((abs_max_sub_max_le_abs (min R (z₁ i)) (min R (z₂ i)) (-R)).trans
    (abs_min_sub_min_le R (z₁ i) (z₂ i))).trans
    (by simpa [Real.dist_eq] using dist_le_pi_dist z₁ z₂ i)

/-- Truncated vector field obtained by composing `patchField P t` with `clampBox R`. -/
@[expose] def truncatedPatchField (P : CompetitivePatchParams) (R : ℝ) (t : ℝ) (z : State) :
    State :=
  patchField P t (clampBox R z)

/-- Definitional unfolding of `truncatedPatchField`. -/
theorem truncatedPatchField_def (P : CompetitivePatchParams) (R : ℝ) (t : ℝ) (z : State) :
    truncatedPatchField P R t z = patchField P t (clampBox R z) :=
  rfl

/-- `truncatedPatchField P R` agrees with `patchField P` whenever all coordinates lie in
`[-R, R]`. -/
theorem truncatedPatchField_eq_patchField {P : CompetitivePatchParams} {R : ℝ} {z : State}
    (hz : ∀ i, |z i| ≤ R) (t : ℝ) :
    truncatedPatchField P R t z = patchField P t z := by
  rw [truncatedPatchField_def, clampBox_eq_self hz]

/-- Joint continuity of `(t, z) ↦ truncatedPatchField P R t z` under `(H_1)`. -/
theorem CompetitivePatchParams.continuous_uncurry_truncatedPatchField
    {P : CompetitivePatchParams} (hH1 : P.H1) (R : ℝ) :
    Continuous (Function.uncurry (truncatedPatchField P R)) := by
  have hclamp : Continuous (clampBox R) := (lipschitzWith_clampBox R).continuous
  have heq : Function.uncurry (truncatedPatchField P R) =
      Function.uncurry (patchField P) ∘ fun p : ℝ × State ↦ (p.1, clampBox R p.2) := by
    ext p i
    exact congr_fun (truncatedPatchField_def P R p.1 p.2) i
  rw [heq]
  exact (P.continuous_uncurry_patchField hH1).comp
    (continuous_fst.prodMk (hclamp.comp continuous_snd))

private theorem bilinear_lotkaVolterra_lip_bound {M R d r a b D u₀ u₁ u₂ v₀ v₁ v₂ : ℝ}
    (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hr0 : 0 ≤ r) (hrM : r ≤ M) (ha0 : 0 ≤ a) (haM : a ≤ M)
    (hb0 : 0 ≤ b) (hbM : b ≤ M) (hD0 : 0 ≤ D) (hDM : D ≤ M)
    (hu₀ : |u₀| ≤ R) (hu₁ : |u₁| ≤ R) (hv₀ : |v₀| ≤ R)
    (hc₀ : |u₀ - v₀| ≤ d) (hc₁ : |u₁ - v₁| ≤ d) (hc₂ : |u₂ - v₂| ≤ d) :
    |(u₀ * (r - a * u₀ - b * u₁) + D * (u₂ - u₀)) -
     (v₀ * (r - a * v₀ - b * v₁) + D * (v₂ - v₀))| ≤
    (M * (3 + 4 * R)) * d := by
  have hd : 0 ≤ d := (abs_nonneg _).trans hc₀
  have hid :
      (u₀ * (r - a * u₀ - b * u₁) + D * (u₂ - u₀)) -
      (v₀ * (r - a * v₀ - b * v₁) + D * (v₂ - v₀)) =
      (r * (u₀ - v₀) - a * (u₀ + v₀) * (u₀ - v₀)) +
      (-b * u₁ * (u₀ - v₀) - b * v₀ * (u₁ - v₁)) +
      (D * (u₂ - v₂) - D * (u₀ - v₀)) := by ring
  rw [hid]
  have hb1 : |r * (u₀ - v₀)| ≤ M * d := by
    rw [abs_mul, abs_of_nonneg hr0]; exact mul_le_mul hrM hc₀ (abs_nonneg _) hM
  have hb2 : |a * (u₀ + v₀) * (u₀ - v₀)| ≤ M * (2 * R) * d := by
    rw [abs_mul, abs_mul, abs_of_nonneg ha0]
    have huv : |u₀ + v₀| ≤ 2 * R := (abs_add_le u₀ v₀).trans (by linarith)
    exact mul_le_mul (mul_le_mul haM huv (abs_nonneg _) hM) hc₀ (abs_nonneg _) (by positivity)
  have hb3 : |-b * u₁ * (u₀ - v₀)| ≤ M * R * d := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hb0]
    exact mul_le_mul (mul_le_mul hbM hu₁ (abs_nonneg _) hM) hc₀ (abs_nonneg _) (by positivity)
  have hb4 : |b * v₀ * (u₁ - v₁)| ≤ M * R * d := by
    rw [abs_mul, abs_mul, abs_of_nonneg hb0]
    exact mul_le_mul (mul_le_mul hbM hv₀ (abs_nonneg _) hM) hc₁ (abs_nonneg _) (by positivity)
  have hb5 : |D * (u₂ - v₂)| ≤ M * d := by
    rw [abs_mul, abs_of_nonneg hD0]; exact mul_le_mul hDM hc₂ (abs_nonneg _) hM
  have hb6 : |D * (u₀ - v₀)| ≤ M * d := by
    rw [abs_mul, abs_of_nonneg hD0]; exact mul_le_mul hDM hc₀ (abs_nonneg _) hM
  have t1 : |(r * (u₀ - v₀) - a * (u₀ + v₀) * (u₀ - v₀)) +
      (-b * u₁ * (u₀ - v₀) - b * v₀ * (u₁ - v₁)) +
      (D * (u₂ - v₂) - D * (u₀ - v₀))| ≤
      |r * (u₀ - v₀)| + |a * (u₀ + v₀) * (u₀ - v₀)| +
      |-b * u₁ * (u₀ - v₀)| + |b * v₀ * (u₁ - v₁)| +
      |D * (u₂ - v₂)| + |D * (u₀ - v₀)| := by
    have s1 := abs_add_le
      ((r * (u₀ - v₀) - a * (u₀ + v₀) * (u₀ - v₀)) + (-b * u₁ * (u₀ - v₀) - b * v₀ * (u₁ - v₁)))
      (D * (u₂ - v₂) - D * (u₀ - v₀))
    have s2 := abs_add_le (r * (u₀ - v₀) - a * (u₀ + v₀) * (u₀ - v₀))
      (-b * u₁ * (u₀ - v₀) - b * v₀ * (u₁ - v₁))
    have s3 := abs_sub (r * (u₀ - v₀)) (a * (u₀ + v₀) * (u₀ - v₀))
    have s4 := abs_sub (-b * u₁ * (u₀ - v₀)) (b * v₀ * (u₁ - v₁))
    have s5 := abs_sub (D * (u₂ - v₂)) (D * (u₀ - v₀))
    linarith
  have hsum : M * d + M * (2 * R) * d + M * R * d + M * R * d + M * d + M * d =
      (M * (3 + 4 * R)) * d := by ring
  linarith

/-- Uniform Lipschitz constant of `patchField P t` on the cube `[-R, R]^4` (`0 ≤ R`). -/
theorem CompetitivePatchParams.exists_lipschitz_on_box {P : CompetitivePatchParams}
    (hH1 : P.H1) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, ∀ u v : State,
      (∀ i, |u i| ≤ R) → (∀ i, |v i| ≤ R) →
      ‖patchField P t u - patchField P t v‖ ≤ K * ‖u - v‖ := by
  rcases hH1 with ⟨hr₁_nn, hr₁_ap, hr₂_nn, hr₂_ap, hs₁_nn, hs₁_ap, hs₂_nn, hs₂_ap,
    ha₁₁_nn, ha₁₁_ap, ha₁₂_nn, ha₁₂_ap, ha₂₁_nn, ha₂₁_ap, ha₂₂_nn, ha₂₂_ap,
    hb₁₁_nn, hb₁₁_ap, hb₁₂_nn, hb₁₂_ap, hb₂₁_nn, hb₂₁_ap, hb₂₂_nn, hb₂₂_ap,
    hD₁_nn, hD₁_ap, hD₂_nn, hD₂_ap⟩
  let M1 : ℝ :=
    max (max (supNonneg P.r₁) (supNonneg P.r₂)) (max (supNonneg P.s₁) (supNonneg P.s₂))
  let M2 : ℝ :=
    max (max (supNonneg P.a₁₁) (supNonneg P.a₁₂)) (max (supNonneg P.a₂₁) (supNonneg P.a₂₂))
  let M3 : ℝ :=
    max (max (supNonneg P.b₁₁) (supNonneg P.b₁₂)) (max (supNonneg P.b₂₁) (supNonneg P.b₂₂))
  let M4 : ℝ := max (supNonneg P.D₁) (supNonneg P.D₂)
  let M : ℝ := max (max M1 M2) (max M3 M4)
  have hM_nn : 0 ≤ M := by
    have h0 : 0 ≤ supNonneg P.r₁ :=
      supNonneg_nonneg_of_isAlmostPeriodic hr₁_ap (fun s _ ↦ hr₁_nn s)
    have h1 : supNonneg P.r₁ ≤ M :=
      (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
    exact h0.trans h1
  refine ⟨M * (3 + 4 * R), by positivity, fun t u v hu hv ↦ ?_⟩
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have hcoord : ∀ j : Fin 4, |u j - v j| ≤ ‖u - v‖ := fun j ↦ by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (u - v) j
  have hle_M1 :
      supNonneg P.r₁ ≤ M ∧ supNonneg P.r₂ ≤ M ∧ supNonneg P.s₁ ≤ M ∧ supNonneg P.s₂ ≤ M := by
    have hM1 : M1 ≤ M := (le_max_left M1 M2).trans (le_max_left _ _)
    exact ⟨((le_max_left _ _).trans (le_max_left _ _)).trans hM1,
      ((le_max_right _ _).trans (le_max_left _ _)).trans hM1,
      ((le_max_left _ _).trans (le_max_right _ _)).trans hM1,
      ((le_max_right _ _).trans (le_max_right _ _)).trans hM1⟩
  have hle_M2 :
      supNonneg P.a₁₁ ≤ M ∧ supNonneg P.a₁₂ ≤ M ∧ supNonneg P.a₂₁ ≤ M ∧ supNonneg P.a₂₂ ≤ M := by
    have hM2 : M2 ≤ M := (le_max_right M1 M2).trans (le_max_left _ _)
    exact ⟨((le_max_left _ _).trans (le_max_left _ _)).trans hM2,
      ((le_max_right _ _).trans (le_max_left _ _)).trans hM2,
      ((le_max_left _ _).trans (le_max_right _ _)).trans hM2,
      ((le_max_right _ _).trans (le_max_right _ _)).trans hM2⟩
  have hle_M3 :
      supNonneg P.b₁₁ ≤ M ∧ supNonneg P.b₁₂ ≤ M ∧ supNonneg P.b₂₁ ≤ M ∧ supNonneg P.b₂₂ ≤ M := by
    have hM3 : M3 ≤ M := (le_max_left M3 M4).trans (le_max_right _ _)
    exact ⟨((le_max_left _ _).trans (le_max_left _ _)).trans hM3,
      ((le_max_right _ _).trans (le_max_left _ _)).trans hM3,
      ((le_max_left _ _).trans (le_max_right _ _)).trans hM3,
      ((le_max_right _ _).trans (le_max_right _ _)).trans hM3⟩
  have hle_M4 : supNonneg P.D₁ ≤ M ∧ supNonneg P.D₂ ≤ M := by
    have hM4 : M4 ≤ M := (le_max_right M3 M4).trans (le_max_right _ _)
    exact ⟨(le_max_left _ _).trans hM4, (le_max_right _ _).trans hM4⟩
  fin_cases i
  · simp only [Pi.sub_apply, Real.norm_eq_abs, Fin.zero_eta, patchField_zero]
    exact bilinear_lotkaVolterra_lip_bound hM_nn hR
      (hr₁_nn t) ((le_supNonneg_all hr₁_ap t).trans hle_M1.1)
      (ha₁₁_nn t) ((le_supNonneg_all ha₁₁_ap t).trans hle_M2.1)
      (ha₁₂_nn t) ((le_supNonneg_all ha₁₂_ap t).trans hle_M2.2.1)
      (hD₁_nn t) ((le_supNonneg_all hD₁_ap t).trans hle_M4.1)
      (hu 0) (hu 1) (hv 0)
      (hcoord 0) (hcoord 1) (hcoord 2)
  · simp only [Pi.sub_apply, Real.norm_eq_abs, Fin.mk_one, patchField_one]
    convert bilinear_lotkaVolterra_lip_bound hM_nn hR
      (hr₂_nn t) ((le_supNonneg_all hr₂_ap t).trans hle_M1.2.1)
      (ha₂₂_nn t) ((le_supNonneg_all ha₂₂_ap t).trans hle_M2.2.2.2)
      (ha₂₁_nn t) ((le_supNonneg_all ha₂₁_ap t).trans hle_M2.2.2.1)
      (hD₂_nn t) ((le_supNonneg_all hD₂_ap t).trans hle_M4.2)
      (hu 1) (hu 0) (hv 1)
      (hcoord 1) (hcoord 0) (hcoord 3) using 2
    ring
  · simp only [Pi.sub_apply, Real.norm_eq_abs, Fin.reduceFinMk, patchField_two]
    exact bilinear_lotkaVolterra_lip_bound hM_nn hR
      (hs₁_nn t) ((le_supNonneg_all hs₁_ap t).trans hle_M1.2.2.1)
      (hb₁₁_nn t) ((le_supNonneg_all hb₁₁_ap t).trans hle_M3.1)
      (hb₁₂_nn t) ((le_supNonneg_all hb₁₂_ap t).trans hle_M3.2.1)
      (hD₁_nn t) ((le_supNonneg_all hD₁_ap t).trans hle_M4.1)
      (hu 2) (hu 3) (hv 2)
      (hcoord 2) (hcoord 3) (hcoord 0)
  · simp only [Pi.sub_apply, Real.norm_eq_abs, Fin.reduceFinMk, patchField_three]
    convert bilinear_lotkaVolterra_lip_bound hM_nn hR
      (hs₂_nn t) ((le_supNonneg_all hs₂_ap t).trans hle_M1.2.2.2)
      (hb₂₂_nn t) ((le_supNonneg_all hb₂₂_ap t).trans hle_M3.2.2.2)
      (hb₂₁_nn t) ((le_supNonneg_all hb₂₁_ap t).trans hle_M3.2.2.1)
      (hD₂_nn t) ((le_supNonneg_all hD₂_ap t).trans hle_M4.2)
      (hu 3) (hu 2) (hv 3)
      (hcoord 3) (hcoord 2) (hcoord 1) using 2
    ring

/-- Global Lipschitz bound on `truncatedPatchField P R t` for all `t : ℝ`. -/
theorem CompetitivePatchParams.exists_lipschitz_truncatedPatchField
    {P : CompetitivePatchParams} (hH1 : P.H1) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : ℝ, ∀ t : ℝ, ∀ u v : State,
      ‖truncatedPatchField P R t u - truncatedPatchField P R t v‖ ≤ K * ‖u - v‖ := by
  obtain ⟨K, hK_nn, hK⟩ := P.exists_lipschitz_on_box hH1 hR
  refine ⟨K, fun t u v ↦ ?_⟩
  have h1 := hK t (clampBox R u) (clampBox R v) (abs_clampBox_le hR u) (abs_clampBox_le hR v)
  have h2 : ‖clampBox R u - clampBox R v‖ ≤ ‖u - v‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    simpa using lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_clampBox R) u v
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hK_nn)

/-- Any trajectory solving `patchField P` on `[a, b]` inside `[-R, R]^4` coincides with
`ODE.nonautFlow (truncatedPatchField P R) a b t₀ (z t₀)` on `[a, b]`. -/
theorem CompetitivePatchParams.eq_nonautFlow_of_isSolutionOn
    {P : CompetitivePatchParams} (hH1 : P.H1) {R a b t₀ : ℝ} (hR : 0 ≤ R)
    (ht₀ : t₀ ∈ Set.Icc a b) {z : ℝ → State}
    (hz_sol : IsSolutionOn P (Set.Icc a b) z)
    (hz_bdd : ∀ t ∈ Set.Icc a b, ∀ i, |z t i| ≤ R) :
    EqOn z (ODE.nonautFlow (truncatedPatchField P R) a b t₀ (z t₀)) (Set.Icc a b) := by
  obtain ⟨K, hK⟩ := P.exists_lipschitz_truncatedPatchField hH1 hR
  have hcont : ContinuousOn (Function.uncurry (truncatedPatchField P R))
      (Set.Icc a b ×ˢ Set.univ) :=
    (P.continuous_uncurry_truncatedPatchField hH1 R).continuousOn
  refine ODE.eq_nonautFlow_of_hasDerivWithinAt ht₀ hcont (fun t _ u v ↦ hK t u v)
    (fun t ht ↦ (hz_sol t ht).continuousWithinAt) rfl (fun t ht ↦ ?_)
  rw [truncatedPatchField_eq_patchField (hz_bdd t ht) t]
  exact hz_sol t ht

end TruncatedFlow

/-! ### 3. Positive Invariance of `posOrthant` and `nonnegOrthant` (Lemma 2.1) -/

section PositiveInvariance

/-- **Strict positive invariance on `[t₀, T]`**: under `(H_1)`, any solution on `[t₀, T]` starting
in `posOrthant` at `t₀` remains strictly positive on `[t₀, T]`. -/
theorem CompetitivePatchParams.posOrthant_invariant_Icc {P : CompetitivePatchParams}
    (hH1 : P.H1) {t₀ T : ℝ} {z : ℝ → State}
    (hz₀ : z t₀ ∈ posOrthant) (hz_sol : IsSolutionOn P (Set.Icc t₀ T) z) :
    ∀ t ∈ Set.Icc t₀ T, z t ∈ posOrthant := by
  intro t₁ ht₁
  by_contra hnot
  simp only [mem_posOrthant_iff, not_forall, not_lt] at hnot
  obtain ⟨i₀, hi₀⟩ := hnot
  have hcont_Icc : ContinuousOn z (Set.Icc t₀ T) :=
    fun t ht ↦ (hz_sol t ht).continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.image_of_continuousOn hcont_Icc).isBounded.subset_closedBall 0
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hz_norm : ∀ t ∈ Set.Icc t₀ T, ∀ j, |z t j| ≤ M := by
    intro t ht j
    have hm : z t ∈ Metric.closedBall (0 : State) M₀ := hM₀ ⟨t, ht, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hm
    exact ((norm_le_pi_norm (z t) j).trans hm).trans (le_max_left _ _)
  rcases hH1 with ⟨hr₁_nn, _, hr₂_nn, _, hs₁_nn, _, hs₂_nn, _,
    ha₁₁_nn, ha₁₁_ap, ha₁₂_nn, ha₁₂_ap, ha₂₁_nn, ha₂₁_ap, ha₂₂_nn, ha₂₂_ap,
    hb₁₁_nn, hb₁₁_ap, hb₁₂_nn, hb₁₂_ap, hb₂₁_nn, hb₂₁_ap, hb₂₂_nn, hb₂₂_ap,
    hD₁_nn, hD₁_ap, hD₂_nn, hD₂_ap⟩
  let C1 : ℝ :=
    max (max (supNonneg P.a₁₁) (supNonneg P.a₁₂)) (max (supNonneg P.a₂₁) (supNonneg P.a₂₂))
  let C2 : ℝ :=
    max (max (supNonneg P.b₁₁) (supNonneg P.b₁₂)) (max (supNonneg P.b₂₁) (supNonneg P.b₂₂))
  let C3 : ℝ := max (supNonneg P.D₁) (supNonneg P.D₂)
  let C : ℝ := max (max C1 C2) C3 + 1
  have hC_pos : 0 < C := by
    have h0 : 0 ≤ supNonneg P.a₁₁ :=
      supNonneg_nonneg_of_isAlmostPeriodic ha₁₁_ap (fun s _ ↦ ha₁₁_nn s)
    have h1 : 0 ≤ max (max C1 C2) C3 :=
      h0.trans ((le_max_left _ _).trans
        ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))))
    dsimp [C]; linarith
  have hle_C1 :
      supNonneg P.a₁₁ ≤ C ∧ supNonneg P.a₁₂ ≤ C ∧ supNonneg P.a₂₁ ≤ C ∧ supNonneg P.a₂₂ ≤ C := by
    have h : C1 ≤ C := ((le_max_left C1 C2).trans (le_max_left _ _)).trans (by dsimp [C]; linarith)
    exact ⟨((le_max_left _ _).trans (le_max_left _ _)).trans h,
      ((le_max_right _ _).trans (le_max_left _ _)).trans h,
      ((le_max_left _ _).trans (le_max_right _ _)).trans h,
      ((le_max_right _ _).trans (le_max_right _ _)).trans h⟩
  have hle_C2 :
      supNonneg P.b₁₁ ≤ C ∧ supNonneg P.b₁₂ ≤ C ∧ supNonneg P.b₂₁ ≤ C ∧ supNonneg P.b₂₂ ≤ C := by
    have h : C2 ≤ C := ((le_max_right C1 C2).trans (le_max_left _ _)).trans (by dsimp [C]; linarith)
    exact ⟨((le_max_left _ _).trans (le_max_left _ _)).trans h,
      ((le_max_right _ _).trans (le_max_left _ _)).trans h,
      ((le_max_left _ _).trans (le_max_right _ _)).trans h,
      ((le_max_right _ _).trans (le_max_right _ _)).trans h⟩
  have hle_C3 : supNonneg P.D₁ ≤ C ∧ supNonneg P.D₂ ≤ C := by
    have h : C3 ≤ C := (le_max_right _ C3).trans (by dsimp [C]; linarith)
    exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩
  let L : ℝ := C * (2 * M + 1)
  have hL_pos : 0 < L := mul_pos hC_pos (by positivity)
  let S : Set ℝ := {t ∈ Set.Icc t₀ T | ∃ j : Fin 4, z t j ≤ 0}
  have hS_ne : S.Nonempty := ⟨t₁, ht₁, i₀, hi₀⟩
  have hS_bdd : BddBelow S := ⟨t₀, fun t ht ↦ ht.1.1⟩
  have hS_closed : IsClosed S := by
    have heq : S = Set.Icc t₀ T ∩ ⋃ j : Fin 4, {t ∈ Set.Icc t₀ T | z t j ≤ 0} := by
      ext t
      simp only [S, mem_inter_iff, mem_ofPred_eq, mem_iUnion]
      tauto
    rw [heq]
    refine isClosed_Icc.inter (isClosed_iUnion_of_finite fun j ↦ ?_)
    have hcont_j : ContinuousOn (fun t ↦ z t j) (Set.Icc t₀ T) :=
      (continuous_apply j).comp_continuousOn hcont_Icc
    exact ContinuousOn.preimage_isClosed_of_isClosed hcont_j isClosed_Icc isClosed_Iic
  let tStar : ℝ := sInf S
  have htStar_mem : tStar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  obtain ⟨⟨ht₀_le, htStar_le_T⟩, iStar, hiStar_le⟩ := htStar_mem
  have ht₀_lt_tStar : t₀ < tStar := by
    rcases eq_or_lt_of_le ht₀_le with h_eq | hlt
    · exfalso
      rw [← h_eq] at hiStar_le
      linarith [hz₀ iStar]
    · exact hlt
  have hpos_before : ∀ t ∈ Set.Ico t₀ tStar, ∀ j, 0 < z t j := by
    intro t ht j
    by_contra hle
    push Not at hle
    have htS : t ∈ S := ⟨⟨ht.1, ht.2.le.trans htStar_le_T⟩, j, hle⟩
    exact not_lt_of_ge (csInf_le hS_bdd htS) ht.2
  have hnonneg_on : ∀ t ∈ Set.Icc t₀ tStar, ∀ j, 0 ≤ z t j := by
    intro t ht j
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · have hcont_j : ContinuousWithinAt (fun s ↦ z s j) (Set.Icc t₀ T) tStar :=
        ((continuous_apply j).comp_continuousOn hcont_Icc) tStar ⟨ht₀_le, htStar_le_T⟩
      have hnhds : Filter.Tendsto (fun s ↦ z s j) (𝓝[<] tStar) (𝓝 (z tStar j)) :=
        hcont_j.tendsto.mono_left (nhdsWithin_le_iff.mpr
          (Filter.mem_of_superset (Ioo_mem_nhdsLT ht₀_lt_tStar) fun x hx ↦
            ⟨hx.1.le, hx.2.le.trans htStar_le_T⟩))
      refine ge_of_tendsto hnhds ?_
      filter_upwards [Ioo_mem_nhdsLT ht₀_lt_tStar] with s hs
      exact (hpos_before s ⟨hs.1.le, hs.2⟩ j).le
    · exact (hpos_before t ⟨ht.1, hlt⟩ j).le
  have hiStar_eq : z tStar iStar = 0 :=
    le_antisymm hiStar_le (hnonneg_on tStar ⟨ht₀_le, le_rfl⟩ iStar)
  have hlower_deriv : ∀ t ∈ Set.Icc t₀ tStar, -L * z t iStar ≤ patchField P t (z t) iStar := by
    intro t ht
    have hnn := hnonneg_on t ht
    have hbnd := hz_norm t ⟨ht.1, ht.2.trans htStar_le_T⟩
    have hquad : ∀ (r a b D u₀ u₁ u₂ : ℝ),
        0 ≤ r → 0 ≤ a → a ≤ C → 0 ≤ b → b ≤ C → 0 ≤ D → D ≤ C →
        0 ≤ u₀ → u₀ ≤ M → 0 ≤ u₁ → u₁ ≤ M → 0 ≤ u₂ →
        -L * u₀ ≤ u₀ * (r - a * u₀ - b * u₁) + D * (u₂ - u₀) := by
      intro r a b D u₀ u₁ u₂ hr0 ha0 haC hb0 hbC hD0 hDC hu₀0 hu₀M hu₁0 hu₁M hu₂0
      have h1 : a * u₀ ≤ C * M := mul_le_mul haC hu₀M hu₀0 hC_pos.le
      have h2 : b * u₁ ≤ C * M := mul_le_mul hbC hu₁M hu₁0 hC_pos.le
      have h3 : -L ≤ r - a * u₀ - b * u₁ - D := by dsimp [L]; nlinarith
      have h4 : (-L) * u₀ ≤ (r - a * u₀ - b * u₁ - D) * u₀ :=
        mul_le_mul_of_nonneg_right h3 hu₀0
      have h5 : 0 ≤ D * u₂ := mul_nonneg hD0 hu₂0
      nlinarith
    fin_cases iStar
    · simp only [Fin.zero_eta, patchField_zero]
      exact hquad _ _ _ _ _ _ _ (hr₁_nn t)
        (ha₁₁_nn t) ((le_supNonneg_all ha₁₁_ap t).trans hle_C1.1)
        (ha₁₂_nn t) ((le_supNonneg_all ha₁₂_ap t).trans hle_C1.2.1)
        (hD₁_nn t) ((le_supNonneg_all hD₁_ap t).trans hle_C3.1)
        (hnn 0) ((le_abs_self _).trans (hbnd 0))
        (hnn 1) ((le_abs_self _).trans (hbnd 1)) (hnn 2)
    · simp only [Fin.mk_one, patchField_one]
      convert hquad _ _ _ _ _ _ _ (hr₂_nn t)
        (ha₂₂_nn t) ((le_supNonneg_all ha₂₂_ap t).trans hle_C1.2.2.2)
        (ha₂₁_nn t) ((le_supNonneg_all ha₂₁_ap t).trans hle_C1.2.2.1)
        (hD₂_nn t) ((le_supNonneg_all hD₂_ap t).trans hle_C3.2)
        (hnn 1) ((le_abs_self _).trans (hbnd 1))
        (hnn 0) ((le_abs_self _).trans (hbnd 0)) (hnn 3) using 1
      ring
    · simp only [Fin.reduceFinMk, patchField_two]
      exact hquad _ _ _ _ _ _ _ (hs₁_nn t)
        (hb₁₁_nn t) ((le_supNonneg_all hb₁₁_ap t).trans hle_C2.1)
        (hb₁₂_nn t) ((le_supNonneg_all hb₁₂_ap t).trans hle_C2.2.1)
        (hD₁_nn t) ((le_supNonneg_all hD₁_ap t).trans hle_C3.1)
        (hnn 2) ((le_abs_self _).trans (hbnd 2))
        (hnn 3) ((le_abs_self _).trans (hbnd 3)) (hnn 0)
    · simp only [Fin.reduceFinMk, patchField_three]
      convert hquad _ _ _ _ _ _ _ (hs₂_nn t)
        (hb₂₂_nn t) ((le_supNonneg_all hb₂₂_ap t).trans hle_C2.2.2.2)
        (hb₂₁_nn t) ((le_supNonneg_all hb₂₁_ap t).trans hle_C2.2.2.1)
        (hD₂_nn t) ((le_supNonneg_all hD₂_ap t).trans hle_C3.2)
        (hnn 3) ((le_abs_self _).trans (hbnd 3))
        (hnn 2) ((le_abs_self _).trans (hbnd 2)) (hnn 1) using 1
      ring
  let g : ℝ → ℝ := fun t ↦ Real.exp (L * (t - t₀)) * z t iStar
  have hg_cont : ContinuousOn g (Set.Icc t₀ tStar) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.mul
      ((continuous_apply iStar).comp_continuousOn
        (hcont_Icc.mono (Set.Icc_subset_Icc_right htStar_le_T)))
  have hg_deriv : ∀ t ∈ interior (Set.Icc t₀ tStar),
      HasDerivWithinAt g (Real.exp (L * (t - t₀)) * L * z t iStar +
        Real.exp (L * (t - t₀)) * patchField P t (z t) iStar) (interior (Set.Icc t₀ tStar)) t := by
    intro t ht
    rw [interior_Icc] at ht
    have hzd : HasDerivAt (fun s ↦ z s iStar) (patchField P t (z t) iStar) t := by
      have hwithin : HasDerivWithinAt (fun s ↦ z s iStar) (patchField P t (z t) iStar)
          (Set.Icc t₀ T) t :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ)
          iStar).hasFDerivAt.comp_hasDerivWithinAt t
          (hz_sol t ⟨ht.1.le, ht.2.le.trans htStar_le_T⟩)
      exact hwithin.hasDerivAt (Icc_mem_nhds ht.1 (ht.2.trans_le htStar_le_T))
    have hexpd : HasDerivAt (fun s ↦ Real.exp (L * (s - t₀)))
        (Real.exp (L * (t - t₀)) * L) t := by
      simpa using ((hasDerivAt_id t).sub_const t₀ |>.const_mul L).exp
    exact (hexpd.mul hzd).hasDerivWithinAt
  have hg_mono : MonotoneOn g (Set.Icc t₀ tStar) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₀ tStar) hg_cont hg_deriv
      (fun t ht ↦ by
        have hlow := hlower_deriv t (interior_subset ht)
        have hexp_pos : 0 < Real.exp (L * (t - t₀)) := Real.exp_pos _
        nlinarith)
  have hle_g : g t₀ ≤ g tStar :=
    hg_mono ⟨le_rfl, ht₀_lt_tStar.le⟩ ⟨ht₀_lt_tStar.le, le_rfl⟩ ht₀_lt_tStar.le
  simp only [g, sub_self, mul_zero, Real.exp_zero, one_mul, hiStar_eq, mul_zero] at hle_g
  linarith [hz₀ iStar]

/-- **Strict positive invariance** of `(0, ∞)^4`: under `(H_1)`, any solution starting in
`posOrthant` at `t₀` remains strictly positive on `[t₀, ∞)`. -/
theorem CompetitivePatchParams.posOrthant_invariant {P : CompetitivePatchParams}
    (hH1 : P.H1) {t₀ : ℝ} {z : ℝ → State}
    (hz₀ : z t₀ ∈ posOrthant) (hz_sol : IsSolutionOn P (Set.Ici t₀) z) :
    ∀ t ≥ t₀, z t ∈ posOrthant :=
  fun T hT ↦ P.posOrthant_invariant_Icc hH1 hz₀
    (fun s hs ↦ (hz_sol s hs.1).mono Set.Icc_subset_Ici_self) T ⟨hT, le_rfl⟩

/-- **Positive invariance of `ℝ^4_{+0}` on `[t₀, T]`**: under `(H_1)`, any trajectory on `[t₀, T]`
starting in `nonnegOrthant` at `t₀` stays in `nonnegOrthant` on `[t₀, T]`. -/
theorem CompetitivePatchParams.nonnegOrthant_invariant_Icc {P : CompetitivePatchParams}
    (hH1 : P.H1) {t₀ T : ℝ} {z : ℝ → State}
    (hz₀ : z t₀ ∈ nonnegOrthant) (hz_sol : IsSolutionOn P (Set.Icc t₀ T) z) :
    ∀ t ∈ Set.Icc t₀ T, z t ∈ nonnegOrthant := by
  intro t₁ ht₁
  rcases eq_or_lt_of_le ht₁.1 with rfl | ht₀_lt_t₁
  · exact hz₀
  have hcont_Icc : ContinuousOn z (Set.Icc t₀ T) :=
    fun t ht ↦ (hz_sol t ht).continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.image_of_continuousOn hcont_Icc).isBounded.subset_closedBall 0
  let R : ℝ := max M₀ 0 + 2
  have hR_pos : 0 < R := by dsimp [R]; linarith [le_max_right M₀ 0]
  have hz_bdd : ∀ t ∈ Set.Icc t₀ T, ∀ j, |z t j| ≤ R := by
    intro t ht j
    have hm : z t ∈ Metric.closedBall (0 : State) M₀ := hM₀ ⟨t, ht, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hm
    have h1 : |z t j| ≤ M₀ := by
      simpa [Real.norm_eq_abs] using (norm_le_pi_norm (z t) j).trans hm
    have h2 : M₀ ≤ max M₀ 0 := le_max_left M₀ 0
    dsimp [R]; linarith
  obtain ⟨K, hK⟩ := P.exists_lipschitz_truncatedPatchField hH1 hR_pos.le
  have hcont_F : ContinuousOn (Function.uncurry (truncatedPatchField P R))
      (Set.Icc t₀ T ×ˢ Set.univ) :=
    (P.continuous_uncurry_truncatedPatchField hH1 R).continuousOn
  have ht₀_mem : t₀ ∈ Set.Icc t₀ T := ⟨le_rfl, ht₁.1.trans ht₁.2⟩
  have heq_flow : z t₁ = ODE.nonautFlow (truncatedPatchField P R) t₀ T t₀ (z t₀) t₁ :=
    P.eq_nonautFlow_of_isSolutionOn hH1 hR_pos.le ht₀_mem hz_sol hz_bdd ht₁
  rw [heq_flow]
  intro i
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hK_nn : 0 ≤ K := by
    by_contra hlt
    push Not at hlt
    have h1 := hK 0 (fun _ ↦ 1) 0
    have hn1 : ‖(fun _ : Fin 4 ↦ (1 : ℝ)) - 0‖ = 1 := by
      rw [sub_zero, pi_norm_const]; simp
    rw [hn1, mul_one] at h1
    linarith [norm_nonneg (truncatedPatchField P R 0 (fun _ ↦ 1) - truncatedPatchField P R 0 0)]
  let denom : ℝ := Real.exp (K * (T - t₀)) + 1
  have hdenom_pos : 0 < denom := by dsimp [denom]; positivity
  let δ : ℝ := min (1 / denom) (ε / denom)
  have hδ_pos : 0 < δ := lt_min (div_pos zero_lt_one hdenom_pos) (div_pos hε hdenom_pos)
  have hδ_exp_le_one : δ * Real.exp (K * (T - t₀)) ≤ 1 := by
    have h1 : δ ≤ 1 / denom := min_le_left _ _
    have h2 : Real.exp (K * (T - t₀)) ≤ denom := by dsimp [denom]; linarith
    calc δ * Real.exp (K * (T - t₀))
        ≤ (1 / denom) * denom :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (div_nonneg zero_le_one hdenom_pos.le)
      _ = 1 := one_div_mul_cancel hdenom_pos.ne'
  have hδ_exp_le_eps : δ * Real.exp (K * (T - t₀)) ≤ ε := by
    have h1 : δ ≤ ε / denom := min_le_right _ _
    have h2 : Real.exp (K * (T - t₀)) ≤ denom := by dsimp [denom]; linarith
    calc δ * Real.exp (K * (T - t₀))
        ≤ (ε / denom) * denom :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (div_nonneg hε.le hdenom_pos.le)
      _ = ε := div_mul_cancel₀ ε hdenom_pos.ne'
  let z₀' : State := fun j ↦ z t₀ j + δ
  have hz₀'_pos : z₀' ∈ posOrthant := fun j ↦ by dsimp [z₀']; linarith [hz₀ j]
  let w : ℝ → State := ODE.nonautFlow (truncatedPatchField P R) t₀ T t₀ z₀'
  have hw_dist : ∀ t ∈ Set.Icc t₀ T,
      dist (w t) (ODE.nonautFlow (truncatedPatchField P R) t₀ T t₀ (z t₀) t) ≤
        δ * Real.exp (K * (T - t₀)) := by
    intro t ht
    have hdist0 : dist z₀' (z t₀) ≤ δ := by
      rw [dist_pi_le_iff hδ_pos.le]
      intro j
      simp [z₀', abs_of_pos hδ_pos]
    have h1 := ODE.dist_nonautFlow_self_le ht₀_mem ht hcont_F (fun τ _ u v ↦ hK τ u v) z₀' (z t₀)
    have h2 : |t - t₀| ≤ T - t₀ := by
      rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
    have h3 : Real.exp (K * |t - t₀|) ≤ Real.exp (K * (T - t₀)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h2 hK_nn)
    exact h1.trans (mul_le_mul hdist0 h3 (Real.exp_pos _).le hδ_pos.le)
  have hw_bdd : ∀ t ∈ Set.Icc t₀ T, ∀ j, |w t j| ≤ R := by
    intro t ht j
    have hd1 : |w t j - z t j| ≤ δ * Real.exp (K * (T - t₀)) := by
      have heq_t : z t = ODE.nonautFlow (truncatedPatchField P R) t₀ T t₀ (z t₀) t :=
        P.eq_nonautFlow_of_isSolutionOn hH1 hR_pos.le ht₀_mem hz_sol hz_bdd ht
      rw [heq_t, ← Real.dist_eq]
      exact (dist_le_pi_dist _ _ j).trans (hw_dist t ht)
    have hm : z t ∈ Metric.closedBall (0 : State) M₀ := hM₀ ⟨t, ht, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hm
    have hzt : |z t j| ≤ max M₀ 0 := by
      have h1 : |z t j| ≤ M₀ := by
        simpa [Real.norm_eq_abs] using (norm_le_pi_norm (z t) j).trans hm
      exact h1.trans (le_max_left M₀ 0)
    have htri : |w t j| ≤ |w t j - z t j| + |z t j| := by
      simpa [sub_add_cancel] using abs_add_le (w t j - z t j) (z t j)
    dsimp [R]; linarith
  have hw_sol : IsSolutionOn P (Set.Icc t₀ T) w := by
    intro t ht
    have hd := ODE.hasDerivWithinAt_nonautFlow ht₀_mem hcont_F (fun τ _ u v ↦ hK τ u v) z₀' ht
    rwa [truncatedPatchField_eq_patchField (hw_bdd t ht) t] at hd
  have hw_init : w t₀ = z₀' := ODE.nonautFlow_init (truncatedPatchField P R) ht₀_mem z₀'
  have hw_pos : w t₁ ∈ posOrthant :=
    P.posOrthant_invariant_Icc hH1 (hw_init ▸ hz₀'_pos) hw_sol t₁ ht₁
  have hd_t₁ : |w t₁ i - ODE.nonautFlow (truncatedPatchField P R) t₀ T t₀ (z t₀) t₁ i| ≤
      δ * Real.exp (K * (T - t₀)) := by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist _ _ i).trans (hw_dist t₁ ht₁)
  linarith [hw_pos i, (abs_le.mp hd_t₁).2]

/-- **Positive invariance of `ℝ^4_{+0}`**: under `(H_1)`, any trajectory starting in
`nonnegOrthant` at `t₀` stays in `nonnegOrthant` for all `t ≥ t₀`. -/
theorem CompetitivePatchParams.nonnegOrthant_invariant {P : CompetitivePatchParams}
    (hH1 : P.H1) {t₀ : ℝ} {z : ℝ → State}
    (hz₀ : z t₀ ∈ nonnegOrthant) (hz_sol : IsSolutionOn P (Set.Ici t₀) z) :
    ∀ t ≥ t₀, z t ∈ nonnegOrthant :=
  fun T hT ↦ P.nonnegOrthant_invariant_Icc hH1 hz₀
    (fun s hs ↦ (hz_sol s hs.1).mono Set.Icc_subset_Ici_self) T ⟨hT, le_rfl⟩

/-- **Positive invariance of `ℝ^4_{+0}` (`IsPositivelyInvariantOn` form)**: under `(H_1)`,
`nonnegOrthant` is positively invariant for system `(1.2)`. -/
theorem CompetitivePatchParams.nonnegOrthant_isPositivelyInvariantOn
    {P : CompetitivePatchParams} (hH1 : P.H1) :
    P.IsPositivelyInvariantOn nonnegOrthant :=
  fun _ _ hz₀ _ hz_init hz_sol ↦ P.nonnegOrthant_invariant hH1 (hz_init ▸ hz₀) hz_sol

/-- **Strict positive invariance of `(0, ∞)^4` (`IsPositivelyInvariantOn` form)**: under `(H_1)`,
`posOrthant` is positively invariant for system `(1.2)`. -/
theorem CompetitivePatchParams.posOrthant_isPositivelyInvariantOn
    {P : CompetitivePatchParams} (hH1 : P.H1) :
    P.IsPositivelyInvariantOn posOrthant :=
  fun _ _ hz₀ _ hz_init hz_sol ↦ P.posOrthant_invariant hH1 (hz_init ▸ hz₀) hz_sol

end PositiveInvariance

end Papers.arxiv_1303_4807
