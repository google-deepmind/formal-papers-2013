module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eszter Gselmann, "Characterization of
   derivations through their actions on certain elementary functions", arXiv:1307.4277 (v1),
   https://arxiv.org/abs/1307.4277. Original paper copyright (c) 2013 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FunctionalEquation.KannappanKurepa
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_1307_4277.Regularity

import PaperLib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Characterization of Real Derivations Along Elementary Functions (Theorem 2, Lemma 3, Corollary 4)

This module formalizes Section 2 of Eszter Gselmann's paper (`arXiv:1307.4277v1`): the
characterization of additive functions `d : ℝ →+ ℝ` for which `x ↦ d (ξ x) - deriv ξ x * d x`
is regular for the elementary functions `ξ(x) = a ^ x`, `cos x`, `sin x`, `cosh x`, `sinh x`
(Theorem 2), the inverse-function regularity transfer principle (Lemma 3), the corresponding
characterizations for the inverse elementary functions `log`, `arccos`, `arcsin`, `arcosh`,
`arsinh` (Corollary 4), and a counterexample showing that the hypothesis `a ≠ 1` is essential
in Theorem 2(a).

## Main declarations

- `Papers.«arxiv-1307.4277».theorem2_rpow`, `Papers.«arxiv-1307.4277».theorem2_cos_Ioo`,
  `Papers.«arxiv-1307.4277».theorem2_cos`, `Papers.«arxiv-1307.4277».theorem2_sin_Ioo`,
  `Papers.«arxiv-1307.4277».theorem2_sin`, `Papers.«arxiv-1307.4277».theorem2_cosh_Ioi`,
  `Papers.«arxiv-1307.4277».theorem2_cosh`, `Papers.«arxiv-1307.4277».theorem2_sinh`,
  `Papers.«arxiv-1307.4277».theorem2`:
  Theorem 2, including sharpened open-interval versions for `cos`, `sin`, and `cosh` used to deduce
  Corollary 4 via Lemma 3.
- `Papers.«arxiv-1307.4277».lemma3`:
  Lemma 3, regularity equivalence between `x ↦ d (ξ x) - deriv ξ x * d x` on an open set `I ⊆ ℝ`
  and `u ↦ d (η u) - deriv η u * d u` on `ξ '' I` for a `C¹` bijection `ξ` with differentiable
  inverse `η`.
- `Papers.«arxiv-1307.4277».corollary4_log`, `Papers.«arxiv-1307.4277».corollary4_arccos`,
  `Papers.«arxiv-1307.4277».corollary4_arcsin`, `Papers.«arxiv-1307.4277».corollary4_arcosh`,
  `Papers.«arxiv-1307.4277».corollary4_arsinh`, `Papers.«arxiv-1307.4277».corollary4`:
  Corollary 4, deduced directly from Lemma 3 and Theorem 2.
- `Papers.«arxiv-1307.4277».counterexample_theorem2_rpow_one`:
  counterexample witnessing that Theorem 2(a) fails when `a = 1`.

## Source correspondence

- `main.tex` (`arXiv:1307.4277v1`), Section 2:
  Theorem 2 (lines 257–459), Lemma 3 (lines 464–493), and Corollary 4 (lines 498–522).

## Formalization notes

- In Theorem 2(a), the statement omits the positivity and non-degeneracy assumptions `0 < a` and
  `a ≠ 1` that are explicitly introduced at the beginning of Case (a) of the proof; we include
  `0 < a` and `a ≠ 1` in `theorem2_rpow` and `theorem2`, and verify necessity of `a ≠ 1` in
  `counterexample_theorem2_rpow_one`.
- In Lemma 3, the hypotheses that `I` be a nonempty interval and `(ξ⁻¹)' ≠ 0` are redundant given
  `IsOpen I`, `ContDiffOn ℝ 1 ξ I`, mutual inverse identities, and `DifferentiableAt ℝ η` on
  `ξ '' I`, so `lemma3` states the strictly more general result without redundant assumptions.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_1307_4277

/-! ### Private Algebraic and Regularity-Transfer Helpers -/

private theorem map_two_mul (d : ℝ →+ ℝ) (x : ℝ) : d (2 * x) = 2 * d x := by
  rw [two_mul, map_add, two_mul]

private theorem exists_derivation_of_sq_regularOn_Ioo {d : ℝ →+ ℝ} {a b : ℝ} (hab : a < b)
    (hreg : IsRegularOn (fun u ↦ d (u ^ 2) - 2 * u * d u) (Ioo a b)) :
    ∃ χ : Derivation ℚ ℝ ℝ, ∀ x : ℝ, d x = χ x + d 1 * x := by
  have hder := isAdditiveDerivation_sub_linear_of_sq_regularOn_Ioo hab hreg
  obtain ⟨χ, hχ⟩ := (Real.isAdditiveDerivation_iff_exists_derivation _).mp hder
  exact ⟨χ, fun x ↦ by linarith [hχ x]⟩

private theorem isRegularOn_double_add_mul_comp_bijOn {φ : ℝ → ℝ} {D U V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hV_sub : V ⊆ D) (hV2_sub : ∀ y ∈ V, 2 * y ∈ D)
    {f g f' g' w₂ : ℝ → ℝ}
    (hf_maps : MapsTo f V U) (hg_maps : MapsTo g U V)
    (hfg : ∀ u ∈ U, f (g u) = u) (hgf : ∀ y ∈ V, g (f y) = y)
    (hf' : ∀ y ∈ V, HasDerivAt f (f' y) y) (hg' : ∀ u ∈ U, HasDerivAt g (g' u) u)
    (hw₂ : ContinuousOn w₂ U) (hφ : IsRegularOn φ D) :
    IsRegularOn (fun u ↦ φ (2 * g u) + w₂ u * φ (g u)) U := by
  let V₁ : Set ℝ := (fun y : ℝ ↦ y / 2) ⁻¹' V
  have hV₁_open : IsOpen V₁ := (continuous_id.div_const 2).isOpen_preimage V hV
  have hV₁_sub : V₁ ⊆ D := fun y hy ↦ by
    simpa [mul_div_cancel₀ y two_ne_zero] using hV2_sub (y / 2) hy
  have hf_bij : BijOn f V U :=
    ⟨hf_maps,
     fun y₁ hy₁ y₂ hy₂ h ↦ by rw [← hgf y₁ hy₁, ← hgf y₂ hy₂, h],
     fun u hu ↦ ⟨g u, hg_maps hu, hfg u hu⟩⟩
  have hg_bij : BijOn g U V :=
    ⟨hg_maps,
     fun u₁ hu₁ u₂ hu₂ h ↦ by rw [← hfg u₁ hu₁, ← hfg u₂ hu₂, h],
     fun y hy ↦ ⟨f y, hf_maps hy, hgf y hy⟩⟩
  have hξ₁_bij : BijOn (fun y ↦ f (y / 2)) V₁ U :=
    ⟨fun y hy ↦ hf_maps hy,
     fun y₁ hy₁ y₂ hy₂ h ↦ by have heq := hf_bij.2.1 hy₁ hy₂ h; linarith,
     fun u hu ↦ ⟨2 * g u, by
       change 2 * g u / 2 ∈ V
       rw [mul_div_cancel_left₀ _ two_ne_zero]
       exact hg_maps hu,
       by dsimp only; rw [mul_div_cancel_left₀ _ two_ne_zero]; exact hfg u hu⟩⟩
  have hη₁_bij : BijOn (fun u ↦ 2 * g u) U V₁ :=
    ⟨fun u hu ↦ by
      change 2 * g u / 2 ∈ V
      rw [mul_div_cancel_left₀ _ two_ne_zero]
      exact hg_maps hu,
     fun u₁ hu₁ u₂ hu₂ h ↦ hg_bij.2.1 hu₁ hu₂ (by dsimp only at h; linarith),
     fun y hy ↦ ⟨f (y / 2), hf_maps hy, by dsimp only; rw [hgf (y / 2) hy]; ring⟩⟩
  have hξη₁ : ∀ u ∈ U, f (2 * g u / 2) = u := fun u hu ↦ by
    rw [mul_div_cancel_left₀ _ two_ne_zero]
    exact hfg u hu
  have hξ₁' : ∀ y ∈ V₁, HasDerivAt (fun y ↦ f (y / 2)) (f' (y / 2) * (1 / 2)) y := fun y hy ↦ by
    simpa [Function.comp_def] using (hf' (y / 2) hy).comp y ((hasDerivAt_id y).div_const 2)
  have hη₁' : ∀ u ∈ U, HasDerivAt (fun u ↦ 2 * g u) (2 * g' u) u := fun u hu ↦
    (hg' u hu).const_mul 2
  let Vs : Fin 2 → Set ℝ := ![V₁, V]
  let ξs : Fin 2 → ℝ → ℝ := ![fun y ↦ f (y / 2), f]
  let ηs : Fin 2 → ℝ → ℝ := ![fun u ↦ 2 * g u, g]
  let ξs' : Fin 2 → ℝ → ℝ := ![fun y ↦ f' (y / 2) * (1 / 2), f']
  let ηs' : Fin 2 → ℝ → ℝ := ![fun u ↦ 2 * g' u, g']
  let ws : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, w₂]
  have hsum := hφ.finset_sum_comp_bijOn_hasDerivAt Finset.univ hU Vs ξs ηs ξs' ηs' ws
    (fun i _ ↦ match i with | 0 => hV₁_open | 1 => hV)
    (fun i _ ↦ match i with | 0 => hV₁_sub | 1 => hV_sub)
    (fun i _ ↦ match i with | 0 => hξ₁_bij | 1 => hf_bij)
    (fun i _ ↦ match i with | 0 => hη₁_bij | 1 => hg_bij)
    (fun i _ u hu ↦ match i with | 0 => hξη₁ u hu | 1 => hfg u hu)
    (fun i _ y hy ↦ match i with | 0 => hξ₁' y hy | 1 => hf' y hy)
    (fun i _ u hu ↦ match i with | 0 => hη₁' u hu | 1 => hg' u hu)
    (fun i _ ↦ match i with | 0 => continuousOn_const | 1 => hw₂)
  refine hsum.congr hU.measurableSet fun u _ ↦ ?_
  simp [Fin.sum_univ_two, ws, ηs]

/-! ### Theorem 2: Elementary Functions -/

/-- **Theorem 2(a) (`arXiv:1307.4277v1`).** If `d : ℝ →+ ℝ` is additive,
`0 < a`, `a ≠ 1`, and `x ↦ d (a ^ x) - deriv (fun t ↦ a ^ t) x * d x` is regular on `ℝ`, then
there exists a real derivation `χ : Derivation ℚ ℝ ℝ` such that `d x = χ x + d 1 * x` for all
`x : ℝ`. -/
theorem theorem2_rpow {d : ℝ →+ ℝ} {a : ℝ} (ha_pos : 0 < a) (ha_ne : a ≠ 1)
    (hreg : IsRegularOn (fun x ↦ d (a ^ x) - deriv (fun t : ℝ ↦ a ^ t) x * d x) univ) :
    ∃ χ : Derivation ℚ ℝ ℝ, ∀ x : ℝ, d x = χ x + d 1 * x := by
  let φ : ℝ → ℝ := fun x ↦ d (a ^ x) - Real.log a * a ^ x * d x
  have hφ : IsRegularOn φ univ :=
    hreg.congr MeasurableSet.univ fun x _ ↦ by
      dsimp [φ]
      rw [deriv_const_rpow_id ha_pos]
  have hlog_ne : Real.log a ≠ 0 := fun h ↦
    ha_ne (by rw [← Real.exp_log ha_pos, h, Real.exp_zero])
  have hrpow_log : ∀ {u : ℝ}, 0 < u → a ^ (Real.log u / Real.log a) = u := fun hu ↦ by
    rw [Real.rpow_def_of_pos ha_pos, mul_div_cancel₀ _ hlog_ne, Real.exp_log hu]
  have hid : ∀ x : ℝ,
      φ (2 * x) - 2 * a ^ x * φ x = d ((a ^ x) ^ 2) - 2 * a ^ x * d (a ^ x) := by
    intro x
    have hpow : a ^ (2 * x) = (a ^ x) ^ 2 := by
      rw [two_mul, Real.rpow_add ha_pos, sq]
    dsimp [φ]
    rw [hpow, map_two_mul]
    ring
  have hcomb :
      IsRegularOn (fun u ↦ φ (2 * (Real.log u / Real.log a)) +
        -(2 * u) * φ (Real.log u / Real.log a)) (Ioi 0) :=
    isRegularOn_double_add_mul_comp_bijOn isOpen_Ioi isOpen_univ Subset.rfl (fun _ _ ↦ trivial)
      (f := fun y ↦ a ^ y) (g := fun u ↦ Real.log u / Real.log a)
      (f' := fun y ↦ Real.log a * 1 * a ^ y) (g' := fun u ↦ u⁻¹ / Real.log a)
      (w₂ := fun u ↦ -(2 * u))
      (fun y _ ↦ Real.rpow_pos_of_pos ha_pos y) (mapsTo_univ _ _)
      (fun _ hu ↦ hrpow_log hu)
      (fun y _ ↦ by rw [Real.log_rpow ha_pos, mul_div_cancel_right₀ _ hlog_ne])
      (fun y _ ↦ (hasDerivAt_id y).const_rpow ha_pos)
      (fun u hu ↦ (Real.hasDerivAt_log (ne_of_gt hu)).div_const (Real.log a))
      (continuous_const.mul continuous_id).neg.continuousOn hφ
  have hsq_Ioi : IsRegularOn (fun u ↦ d (u ^ 2) - 2 * u * d u) (Ioi 0) := by
    refine hcomb.congr measurableSet_Ioi fun u hu ↦ ?_
    have h := hid (Real.log u / Real.log a)
    rw [hrpow_log hu] at h
    linarith
  exact exists_derivation_of_sq_regularOn_Ioo (show (1 : ℝ) < 2 by norm_num)
    (hsq_Ioi.mono fun u hu ↦ lt_trans zero_lt_one hu.1)

/-- **Theorem 2(b) on `(0, π)` (`arXiv:1307.4277v1`).** Interval-local form of the
cosine characterization: regularity of `x ↦ d (Real.cos x) - deriv Real.cos x * d x` on
`Set.Ioo 0 Real.pi` suffices to force `d x = χ x + d 1 * x` for a real derivation `χ`. -/
theorem theorem2_cos_Ioo {d : ℝ →+ ℝ}
    (hreg : IsRegularOn (fun x ↦ d (Real.cos x) - deriv Real.cos x * d x) (Ioo 0 Real.pi)) :
    ∃ χ : Derivation ℚ ℝ ℝ, ∀ x : ℝ, d x = χ x + d 1 * x := by
  let φ : ℝ → ℝ := fun x ↦ d (Real.cos x) + Real.sin x * d x
  have hφ : IsRegularOn φ (Ioo 0 Real.pi) :=
    hreg.congr measurableSet_Ioo fun x _ ↦ by
      dsimp [φ]
      rw [Real.deriv_cos]
      ring
  have hid : ∀ x : ℝ,
      (φ (2 * x) - 4 * Real.cos x * φ x + d 1) / 2 =
        d (Real.cos x ^ 2) - 2 * Real.cos x * d (Real.cos x) := by
    intro x
    dsimp [φ]
    rw [Real.cos_two_mul, Real.sin_two_mul, map_sub, map_two_mul, map_two_mul]
    ring
  have hcos_mem : ∀ {y : ℝ}, y ∈ Ioo 0 (Real.pi / 2) → Real.cos y ∈ Ioo 0 1 := fun hy ↦ by
    have hpi : 0 < Real.pi := Real.pi_pos
    refine ⟨?_, ?_⟩
    · rw [← Real.cos_pi_div_two]
      exact Real.strictAntiOn_cos ⟨le_of_lt hy.1, by linarith [hy.2]⟩
        ⟨by linarith, by linarith⟩ hy.2
    · rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, by linarith⟩
        ⟨le_of_lt hy.1, by linarith [hy.2]⟩ hy.1
  have harccos_mem : ∀ {u : ℝ}, u ∈ Ioo 0 1 → Real.arccos u ∈ Ioo 0 (Real.pi / 2) := fun hu ↦
    ⟨Real.arccos_pos.mpr hu.2, Real.arccos_lt_pi_div_two.mpr hu.1⟩
  have hcomb :
      IsRegularOn (fun u ↦ φ (2 * Real.arccos u) + -(4 * u) * φ (Real.arccos u)) (Ioo 0 1) :=
    isRegularOn_double_add_mul_comp_bijOn (D := Ioo 0 Real.pi) (V := Ioo 0 (Real.pi / 2))
      isOpen_Ioo isOpen_Ioo
      (fun _ hy ↦ ⟨hy.1, by linarith [hy.2, Real.pi_pos]⟩)
      (fun _ hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      (f := Real.cos) (g := Real.arccos)
      (f' := fun y ↦ -Real.sin y) (g' := fun u ↦ -(1 / √(1 - u ^ 2)))
      (w₂ := fun u ↦ -(4 * u))
      (fun _ hy ↦ hcos_mem hy) (fun _ hu ↦ harccos_mem hu)
      (fun _ hu ↦ Real.cos_arccos (by linarith [hu.1]) (le_of_lt hu.2))
      (fun _ hy ↦ Real.arccos_cos (le_of_lt hy.1) (by linarith [hy.2, Real.pi_pos]))
      (fun y _ ↦ Real.hasDerivAt_cos y)
      (fun _ hu ↦ Real.hasDerivAt_arccos (by linarith [hu.1]) (ne_of_lt hu.2))
      (continuous_const.mul continuous_id).neg.continuousOn hφ
  have hsq : IsRegularOn (fun u ↦ d (u ^ 2) - 2 * u * d u) (Ioo 0 1) := by
    have hdiv := (hcomb.add_continuousOn measurableSet_Ioo
      (continuousOn_const (c := d 1))).div_const measurableSet_Ioo 2
    refine hdiv.congr measurableSet_Ioo fun u hu ↦ ?_
    have h := hid (Real.arccos u)
    rw [Real.cos_arccos (by linarith [hu.1]) (le_of_lt hu.2)] at h
    linarith
  exact exists_derivation_of_sq_regularOn_Ioo zero_lt_one hsq

/-- **Theorem 2(b) (`arXiv:1307.4277v1`).** If `d : ℝ →+ ℝ` is additive and
`x ↦ d (Real.cos x) - deriv Real.cos x * d x` is regular on `ℝ`, then there exists a real
derivation `χ : Derivation ℚ ℝ ℝ` such that `d x = χ x + d 1 * x` for all `x : ℝ`. -/
theorem theorem2_cos {d : ℝ →+ ℝ}
    (hreg : IsRegularOn (fun x ↦ d (Real.cos x) - deriv Real.cos x * d x) univ) :
    ∃ χ : Derivation ℚ ℝ ℝ, ∀ x : ℝ, d x = χ x + d 1 * x :=
  theorem2_cos_Ioo (hreg.mono (subset_univ _))

/-- **Theorem 2(c) on `(-π / 2, π / 2)` (`arXiv:1307.4277v1`).** Interval-local
form of the sine characterization: regularity of `x ↦ d (Real.sin x) - deriv Real.sin x * d x`
on `Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)` suffices to force `d x = χ x + d 1 * x` for a real
derivation `χ`. -/
theorem theorem2_sin_Ioo {d : ℝ →+ ℝ}
    (hreg : IsRegularOn (fun x ↦ d (Real.sin x) - deriv Real.sin x * d x)
      (Ioo (-(Real.pi / 2)) (Real.pi / 2))) :
    ∃ χ : Derivation ℚ ℝ ℝ, ∀ x : ℝ, d x = χ x + d 1 * x := by
  let φ : ℝ → ℝ := fun x ↦ d (Real.sin x) - Real.cos x * d x
  have hφ : IsRegularOn φ (Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
    hreg.congr measurableSet_Ioo fun x _ ↦ by
      dsimp [φ]
      rw [Real.deriv_sin]
  have hshift : IsRegularOn (fun x ↦ φ (x + -(Real.pi / 2))) (Ioo 0 Real.pi) :=
    (hφ.comp_add_right isOpen_Ioo (-(Real.pi / 2))).mono fun x hx ↦ by
      simp only [mem_preimage, mem_Ioo]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcont : ContinuousOn (fun x ↦ Real.sin x * d (Real.pi / 2)) (Ioo 0 Real.pi) :=
    (Real.continuous_sin.mul continuous_const).continuousOn
  have hadd := hshift.neg.add_continuousOn measurableSet_Ioo hcont
  have hcos : IsRegularOn (fun x ↦ d (Real.cos x) - deriv Real.cos x * d x) (Ioo 0 Real.pi) := by
    refine hadd.congr measurableSet_Ioo fun x _ ↦ ?_
    change -φ (x + -(Real.pi / 2)) + Real.sin x * d (Real.pi / 2) =
      d (Real.cos x) - deriv Real.cos x * d x
    dsimp [φ]
    rw [← sub_eq_add_neg, Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two,
      Real.deriv_cos, map_neg, map_sub]
    ring
  exact theorem2_cos_Ioo hcos

/-- **Theorem 2(c) (`arXiv:1307.4277v1`).** If `d : ℝ →+ ℝ` is additive and
`x ↦ d (Real.sin x) - deriv Real.sin x * d x` is regular on `ℝ`, then there exists a real
derivation `χ : Derivation ℚ ℝ ℝ` such that `d x = χ x + d 1 * x` for all `x : ℝ`. -/
theorem theorem2_sin {d : ℝ →+ ℝ}
    (hreg : IsRegularOn (fun x ↦ d (Real.sin x) - deriv Real.sin x * d x) univ) :
    ∃ χ : Derivation ℚ ℝ ℝ, ∀ x : ℝ, d x = χ x + d 1 * x :=
  theorem2_sin_Ioo (hreg.mono (subset_univ _))

/-- **Theorem 2(d) on `(0, ∞)` (`arXiv:1307.4277v1`).** Interval-local form of the
hyperbolic cosine characterization: regularity of `x ↦ d (Real.cosh x) - deriv Real.cosh x * d x`
on `Set.Ioi 0` suffices to force `d x = χ x + d 1 * x` for a real derivation `χ`. -/
theorem theorem2_cosh_Ioi {d : ℝ →+ ℝ}
    (hreg : IsRegularOn (fun x ↦ d (Real.cosh x) - deriv Real.cosh x * d x) (Ioi 0)) :
    ∃ χ : Derivation ℚ ℝ ℝ, ∀ x : ℝ, d x = χ x + d 1 * x := by
  let φ : ℝ → ℝ := fun x ↦ d (Real.cosh x) - Real.sinh x * d x
  have hφ : IsRegularOn φ (Ioi 0) :=
    hreg.congr measurableSet_Ioi fun x _ ↦ by
      dsimp [φ]
      rw [Real.deriv_cosh]
  have hid : ∀ x : ℝ,
      (φ (2 * x) - 4 * Real.cosh x * φ x + d 1) / 2 =
        d (Real.cosh x ^ 2) - 2 * Real.cosh x * d (Real.cosh x) := by
    intro x
    have hcosh2 : Real.cosh (2 * x) = 2 * Real.cosh x ^ 2 - 1 := by
      linarith [Real.cosh_two_mul x, Real.cosh_sq_sub_sinh_sq x]
    dsimp [φ]
    rw [hcosh2, Real.sinh_two_mul, map_sub, map_two_mul, map_two_mul]
    ring
  have hcosh_gt_one : ∀ {y : ℝ}, 0 < y → 1 < Real.cosh y := fun hy ↦ by
    rw [← Real.cosh_zero]
    exact Real.strictMonoOn_cosh_Ici le_rfl (le_of_lt hy) hy
  have hcomb :
      IsRegularOn (fun u ↦ φ (2 * Real.arcosh u) + -(4 * u) * φ (Real.arcosh u)) (Ioi 1) :=
    isRegularOn_double_add_mul_comp_bijOn (V := Ioi 0) isOpen_Ioi isOpen_Ioi Subset.rfl
      (fun _ hy ↦ show (0 : ℝ) < _ by linarith [hy.out])
      (f := Real.cosh) (g := Real.arcosh)
      (f' := Real.sinh) (g' := fun u ↦ (√(u ^ 2 - 1))⁻¹ * 1)
      (w₂ := fun u ↦ -(4 * u))
      (fun _ hy ↦ hcosh_gt_one hy)
      (fun _ hu ↦ (Real.arcosh_pos_iff (le_of_lt hu)).mpr hu)
      (fun _ hu ↦ Real.cosh_arcosh (le_of_lt hu))
      (fun _ hy ↦ Real.arcosh_cosh_of_nonneg (le_of_lt hy))
      (fun y _ ↦ Real.hasDerivAt_cosh y)
      (fun u hu ↦ (hasDerivAt_id u).arcosh hu)
      (continuous_const.mul continuous_id).neg.continuousOn hφ
  have hsq : IsRegularOn (fun u ↦ d (u ^ 2) - 2 * u * d u) (Ioi 1) := by
    have hdiv := (hcomb.add_continuousOn measurableSet_Ioi
      (continuousOn_const (c := d 1))).div_const measurableSet_Ioi 2
    refine hdiv.congr measurableSet_Ioi fun u hu ↦ ?_
    have h := hid (Real.arcosh u)
    rw [Real.cosh_arcosh (le_of_lt hu)] at h
    linarith
  exact exists_derivation_of_sq_regularOn_Ioo (show (1 : ℝ) < 2 by norm_num)
    (hsq.mono fun u hu ↦ hu.1)

/-- **Theorem 2(d) (`arXiv:1307.4277v1`).** If `d : ℝ →+ ℝ` is additive and
`x ↦ d (Real.cosh x) - deriv Real.cosh x * d x` is regular on `ℝ`, then there exists a real
derivation `χ : Derivation ℚ ℝ ℝ` such that `d x = χ x + d 1 * x` for all `x : ℝ`. -/
theorem theorem2_cosh {d : ℝ →+ ℝ}
    (hreg : IsRegularOn (fun x ↦ d (Real.cosh x) - deriv Real.cosh x * d x) univ) :
    ∃ χ : Derivation ℚ ℝ ℝ, ∀ x : ℝ, d x = χ x + d 1 * x :=
  theorem2_cosh_Ioi (hreg.mono (subset_univ _))

/-- **Theorem 2(e) (`arXiv:1307.4277v1`).** If `d : ℝ →+ ℝ` is additive and
`x ↦ d (Real.sinh x) - deriv Real.sinh x * d x` is regular on `ℝ`, then there exists a real
derivation `χ : Derivation ℚ ℝ ℝ` such that `d x = χ x + d 1 * x` for all `x : ℝ`. -/
theorem theorem2_sinh {d : ℝ →+ ℝ}
    (hreg : IsRegularOn (fun x ↦ d (Real.sinh x) - deriv Real.sinh x * d x) univ) :
    ∃ χ : Derivation ℚ ℝ ℝ, ∀ x : ℝ, d x = χ x + d 1 * x := by
  let φ : ℝ → ℝ := fun x ↦ d (Real.sinh x) - Real.cosh x * d x
  have hφ : IsRegularOn φ univ :=
    hreg.congr MeasurableSet.univ fun x _ ↦ by
      dsimp [φ]
      rw [Real.deriv_sinh]
  let x₀ : ℝ := Real.arsinh 1
  have hx₀ : Real.sinh x₀ = 1 := Real.sinh_arsinh 1
  let w : Fin 4 → ℝ → ℝ :=
    ![fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ -Real.cosh x₀, fun _ ↦ -Real.cosh x₀]
  let r : Fin 4 → ℝ := ![1, -1, 1, -1]
  let c : Fin 4 → ℝ := ![x₀, x₀, 0, 0]
  have hsum : IsRegularOn (fun y ↦ ∑ i : Fin 4, w i y * φ (r i * y + c i)) univ :=
    hφ.finset_sum_affine_univ Finset.univ w r c
      (fun i _ ↦ by fin_cases i <;> exact continuous_const)
      (fun i _ ↦ by fin_cases i <;> norm_num [r])
  have hcont : ContinuousOn (fun y ↦ (-2 * φ x₀ + 2 * d 1) * Real.cosh y) univ :=
    (continuous_const.mul Real.continuous_cosh).continuousOn
  have hcosh_reg : IsRegularOn (fun y ↦ d (Real.cosh y) - deriv Real.cosh y * d y) univ := by
    have hdiv := (hsum.add_continuousOn MeasurableSet.univ hcont).div_const MeasurableSet.univ 2
    refine hdiv.congr MeasurableSet.univ fun y _ ↦ ?_
    simp only [Fin.sum_univ_four, w, r, c, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, one_mul, neg_mul, add_zero]
    rw [show -y + x₀ = x₀ - y by ring, show y + x₀ = x₀ + y by ring]
    dsimp [φ]
    rw [Real.deriv_cosh, Real.sinh_add, Real.cosh_add, Real.sinh_sub, Real.cosh_sub,
      Real.sinh_neg, Real.cosh_neg, hx₀, one_mul, one_mul,
      map_add, map_add, map_sub, map_sub, map_neg, map_neg]
    ring
  exact theorem2_cosh hcosh_reg

/-- **Theorem 2 (`arXiv:1307.4277v1`).** Let `d : ℝ →+ ℝ` be additive. If
`x ↦ d (ξ x) - deriv ξ x * d x` is regular on `ℝ` for any of the elementary functions
`ξ(x) = a ^ x` (`0 < a`, `a ≠ 1`), `Real.cos`, `Real.sin`, `Real.cosh`, or `Real.sinh`, then
there exists a real derivation `χ : Derivation ℚ ℝ ℝ` such that `d x = χ x + d 1 * x` for all
`x : ℝ`. -/
theorem theorem2 {d : ℝ →+ ℝ}
    (h : (∃ a : ℝ, 0 < a ∧ a ≠ 1 ∧
            IsRegularOn (fun x ↦ d (a ^ x) - deriv (fun t : ℝ ↦ a ^ t) x * d x) univ) ∨
         IsRegularOn (fun x ↦ d (Real.cos x) - deriv Real.cos x * d x) univ ∨
         IsRegularOn (fun x ↦ d (Real.sin x) - deriv Real.sin x * d x) univ ∨
         IsRegularOn (fun x ↦ d (Real.cosh x) - deriv Real.cosh x * d x) univ ∨
         IsRegularOn (fun x ↦ d (Real.sinh x) - deriv Real.sinh x * d x) univ) :
    ∃ χ : Derivation ℚ ℝ ℝ, ∀ x : ℝ, d x = χ x + d 1 * x := by
  rcases h with ⟨a, ha_pos, ha_ne, hreg⟩ | hreg | hreg | hreg | hreg
  · exact theorem2_rpow ha_pos ha_ne hreg
  · exact theorem2_cos hreg
  · exact theorem2_sin hreg
  · exact theorem2_cosh hreg
  · exact theorem2_sinh hreg

/-! ### Lemma 3: Regularity Transfer Under Inverse Functions -/

/-- **Lemma 3 (`arXiv:1307.4277v1`).** Let `d : ℝ →+ ℝ` be additive, `I ⊆ ℝ` an
open set, and `ξ : ℝ → ℝ` a `C¹` function on `I` with left inverse `η` (`∀ x ∈ I, η (ξ x) = x`)
differentiable on `ξ '' I`. Then `x ↦ d (ξ x) - deriv ξ x * d x` is regular on `I` if and only if
`u ↦ d (η u) - deriv η u * d u` is regular on `ξ '' I`. -/
theorem lemma3 {d : ℝ →+ ℝ} {I : Set ℝ} (hI_open : IsOpen I) {ξ η : ℝ → ℝ}
    (hξ_c1 : ContDiffOn ℝ 1 ξ I)
    (hξ_inv : ∀ x ∈ I, η (ξ x) = x)
    (hη_diff : ∀ u ∈ ξ '' I, DifferentiableAt ℝ η u) :
    IsRegularOn (fun x ↦ d (ξ x) - deriv ξ x * d x) I ↔
      IsRegularOn (fun u ↦ d (η u) - deriv η u * d u) (ξ '' I) := by
  have hη_inv : ∀ u ∈ ξ '' I, ξ (η u) = u := by
    rintro _ ⟨x, hx, rfl⟩
    exact congrArg ξ (hξ_inv x hx)
  have hξ_inj : InjOn ξ I := fun x₁ hx₁ x₂ hx₂ h ↦ by
    rw [← hξ_inv x₁ hx₁, ← hξ_inv x₂ hx₂, h]
  have hJ_open : IsOpen (ξ '' I) := by
    rw [isOpen_iff_mem_nhds]
    rintro u₀ ⟨x₀, hx₀, rfl⟩
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (hI_open.mem_nhds hx₀)
    let ε : ℝ := δ / 2
    have hε_pos : 0 < ε := half_pos hδ_pos
    have hIcc_sub : Icc (x₀ - ε) (x₀ + ε) ⊆ I := fun x hx ↦ by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hε_eq : ε = δ / 2 := rfl
      exact ⟨by linarith [hx.1, hε_eq], by linarith [hx.2, hε_eq]⟩
    have hcont_Icc : ContinuousOn ξ (Icc (x₀ - ε) (x₀ + ε)) :=
      hξ_c1.continuousOn.mono hIcc_sub
    have hinj_Icc : InjOn ξ (Icc (x₀ - ε) (x₀ + ε)) := hξ_inj.mono hIcc_sub
    have hIoo_sub : ξ '' Ioo (x₀ - ε) (x₀ + ε) ⊆ ξ '' I :=
      image_mono (Ioo_subset_Icc_self.trans hIcc_sub)
    rcases hcont_Icc.strictMonoOn_of_injOn_Icc' (by linarith) hinj_Icc with hmono | hanti
    · have hlt1 : ξ (x₀ - ε) < ξ x₀ :=
        hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      have hlt2 : ξ x₀ < ξ (x₀ + ε) :=
        hmono ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
      exact Filter.mem_of_superset (Ioo_mem_nhds hlt1 hlt2)
        ((intermediate_value_Ioo (by linarith) hcont_Icc).trans hIoo_sub)
    · have hlt1 : ξ (x₀ + ε) < ξ x₀ :=
        hanti ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
      have hlt2 : ξ x₀ < ξ (x₀ - ε) :=
        hanti ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      exact Filter.mem_of_superset (Ioo_mem_nhds hlt1 hlt2)
        ((intermediate_value_Ioo' (by linarith) hcont_Icc).trans hIoo_sub)
  have hη_maps : MapsTo η (ξ '' I) I := by
    rintro u ⟨x, hx, rfl⟩
    rwa [hξ_inv x hx]
  have hξ_bij : BijOn ξ I (ξ '' I) := ⟨mapsTo_image ξ I, hξ_inj, Subset.rfl⟩
  have hη_bij : BijOn η (ξ '' I) I :=
    ⟨hη_maps,
     fun u₁ hu₁ u₂ hu₂ h ↦ by rw [← hη_inv u₁ hu₁, ← hη_inv u₂ hu₂, h],
     fun x hx ↦ ⟨ξ x, mem_image_of_mem ξ hx, hξ_inv x hx⟩⟩
  have hξ_hasDeriv : ∀ x ∈ I, HasDerivAt ξ (deriv ξ x) x := fun x hx ↦
    ((hξ_c1.differentiableOn one_ne_zero x hx).differentiableAt
      (hI_open.mem_nhds hx)).hasDerivAt
  have hξ'_cont : ContinuousOn (deriv ξ) I :=
    hξ_c1.continuousOn_deriv_of_isOpen hI_open le_rfl
  have hη_hasDeriv : ∀ u ∈ ξ '' I, HasDerivAt η (deriv η u) u := fun u hu ↦
    (hη_diff u hu).hasDerivAt
  have hη_cont : ContinuousOn η (ξ '' I) := fun u hu ↦
    (hη_diff u hu).continuousAt.continuousWithinAt
  have hchain : ∀ u ∈ ξ '' I, deriv ξ (η u) * deriv η u = 1 := fun u hu ↦ by
    have hcomp : HasDerivAt (ξ ∘ η) (deriv ξ (η u) * deriv η u) u :=
      (hξ_hasDeriv (η u) (hη_maps hu)).comp u (hη_hasDeriv u hu)
    have hev : (ξ ∘ η) =ᶠ[𝓝 u] id :=
      Filter.eventually_of_mem (hJ_open.mem_nhds hu) fun v hv ↦ hη_inv v hv
    exact (hcomp.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_id u)
  have hchain_x : ∀ x ∈ I, deriv ξ x * deriv η (ξ x) = 1 := fun x hx ↦ by
    have h := hchain (ξ x) (mem_image_of_mem ξ hx)
    rwa [hξ_inv x hx] at h
  have hη'_cont : ContinuousOn (deriv η) (ξ '' I) := by
    have hne : ∀ u ∈ ξ '' I, deriv ξ (η u) ≠ 0 := fun u hu h0 ↦ by
      have h1 := hchain u hu
      rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    have hinv : ContinuousOn (fun u ↦ (deriv ξ (η u))⁻¹) (ξ '' I) :=
      (hξ'_cont.comp hη_cont hη_maps).inv₀ hne
    exact hinv.congr fun u hu ↦ eq_inv_of_mul_eq_one_right (hchain u hu)
  constructor
  · intro hreg
    have hpull := hreg.comp_of_bijOn_hasDerivAt hI_open hJ_open hξ_bij hη_bij hη_inv
      hξ_hasDeriv hη_hasDeriv
    have hmul := hpull.continuousOn_mul hJ_open.measurableSet hη'_cont.neg
    refine hmul.congr hJ_open.measurableSet fun u hu ↦ ?_
    change -deriv η u * (d (ξ (η u)) - deriv ξ (η u) * d (η u)) = d (η u) - deriv η u * d u
    rw [hη_inv u hu]
    have hc := hchain u hu
    linear_combination d (η u) * hc
  · intro hreg
    have hpull := hreg.comp_of_bijOn_hasDerivAt hJ_open hI_open hη_bij hξ_bij hξ_inv
      hη_hasDeriv hξ_hasDeriv
    have hmul := hpull.continuousOn_mul hI_open.measurableSet hξ'_cont.neg
    refine hmul.congr hI_open.measurableSet fun x hx ↦ ?_
    change -deriv ξ x * (d (η (ξ x)) - deriv η (ξ x) * d (ξ x)) = d (ξ x) - deriv ξ x * d x
    rw [hξ_inv x hx]
    have hc := hchain_x x hx
    linear_combination d (ξ x) * hc

/-! ### Corollary 4: Inverse Elementary Functions -/

/-- **Corollary 4(a) (`arXiv:1307.4277v1`).** If `d : ℝ →+ ℝ` is additive and
`x ↦ d (Real.log x) - deriv Real.log x * d x` is regular on `(0, ∞)`, then there exists a real
derivation `χ : Derivation ℚ ℝ ℝ` such that `d x = χ x + d 1 * x` for all `x : ℝ`. -/
theorem corollary4_log {d : ℝ →+ ℝ}
    (hreg : IsRegularOn (fun x ↦ d (Real.log x) - deriv Real.log x * d x) (Ioi 0)) :
    ∃ χ : Derivation ℚ ℝ ℝ, ∀ x : ℝ, d x = χ x + d 1 * x := by
  have himg : Real.exp '' univ = Ioi (0 : ℝ) := by
    ext u
    simp only [mem_image, mem_univ, true_and, mem_Ioi]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ Real.exp_pos x, fun hu ↦ ⟨Real.log u, Real.exp_log hu⟩⟩
  have hexp_reg : IsRegularOn (fun x ↦ d (Real.exp x) - deriv Real.exp x * d x) univ := by
    refine (lemma3 (d := d) (I := univ) isOpen_univ Real.contDiff_exp.contDiffOn
      (fun x _ ↦ Real.log_exp x)
      (fun u hu ↦ by
        rw [himg] at hu
        exact (Real.hasDerivAt_log (ne_of_gt hu)).differentiableAt)).mpr ?_
    rwa [himg]
  have heq : (fun t : ℝ ↦ Real.exp 1 ^ t) = Real.exp := by
    funext t
    rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul]
  refine theorem2_rpow (a := Real.exp 1) (Real.exp_pos 1)
    (ne_of_gt (Real.one_lt_exp_iff.mpr zero_lt_one)) ?_
  simpa [heq] using hexp_reg

/-- **Corollary 4(b) (`arXiv:1307.4277v1`).** If `d : ℝ →+ ℝ` is additive and
`x ↦ d (Real.arccos x) - deriv Real.arccos x * d x` is regular on `(-1, 1)`, then there exists
a real derivation `χ : Derivation ℚ ℝ ℝ` such that `d x = χ x + d 1 * x` for all `x : ℝ`. -/
theorem corollary4_arccos {d : ℝ →+ ℝ}
    (hreg : IsRegularOn (fun x ↦ d (Real.arccos x) - deriv Real.arccos x * d x) (Ioo (-1) 1)) :
    ∃ χ : Derivation ℚ ℝ ℝ, ∀ x : ℝ, d x = χ x + d 1 * x := by
  have himg : Real.cos '' Ioo 0 Real.pi = Ioo (-1) 1 := by
    ext u
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨x, ⟨hx0, hxpi⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [← Real.cos_pi]
        exact Real.strictAntiOn_cos ⟨le_of_lt hx0, le_of_lt hxpi⟩
          ⟨le_of_lt Real.pi_pos, le_rfl⟩ hxpi
      · rw [← Real.cos_zero]
        exact Real.strictAntiOn_cos ⟨le_rfl, le_of_lt Real.pi_pos⟩
          ⟨le_of_lt hx0, le_of_lt hxpi⟩ hx0
    · rintro ⟨hu1, hu2⟩
      exact ⟨Real.arccos u, ⟨Real.arccos_pos.mpr hu2, Real.arccos_lt_pi.mpr hu1⟩,
        Real.cos_arccos (le_of_lt hu1) (le_of_lt hu2)⟩
  have hcos_reg :
      IsRegularOn (fun x ↦ d (Real.cos x) - deriv Real.cos x * d x) (Ioo 0 Real.pi) := by
    refine (lemma3 (d := d) (I := Ioo 0 Real.pi) isOpen_Ioo Real.contDiff_cos.contDiffOn
      (fun x hx ↦ Real.arccos_cos (le_of_lt hx.1) (le_of_lt hx.2))
      (fun u hu ↦ by
        rw [himg] at hu
        exact (Real.hasDerivAt_arccos (ne_of_gt hu.1) (ne_of_lt hu.2)).differentiableAt)).mpr ?_
    rwa [himg]
  exact theorem2_cos_Ioo hcos_reg

/-- **Corollary 4(c) (`arXiv:1307.4277v1`).** If `d : ℝ →+ ℝ` is additive and
`x ↦ d (Real.arcsin x) - deriv Real.arcsin x * d x` is regular on `(-1, 1)`, then there exists
a real derivation `χ : Derivation ℚ ℝ ℝ` such that `d x = χ x + d 1 * x` for all `x : ℝ`. -/
theorem corollary4_arcsin {d : ℝ →+ ℝ}
    (hreg : IsRegularOn (fun x ↦ d (Real.arcsin x) - deriv Real.arcsin x * d x) (Ioo (-1) 1)) :
    ∃ χ : Derivation ℚ ℝ ℝ, ∀ x : ℝ, d x = χ x + d 1 * x := by
  have himg : Real.sin '' Ioo (-(Real.pi / 2)) (Real.pi / 2) = Ioo (-1) 1 := by
    ext u
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      have hpi : 0 < Real.pi / 2 := half_pos Real.pi_pos
      refine ⟨?_, ?_⟩
      · rw [show (-1 : ℝ) = Real.sin (-(Real.pi / 2)) by simp [Real.sin_neg, Real.sin_pi_div_two]]
        exact Real.strictMonoOn_sin ⟨le_rfl, by linarith⟩ ⟨le_of_lt hx1, le_of_lt hx2⟩ hx1
      · rw [← Real.sin_pi_div_two]
        exact Real.strictMonoOn_sin ⟨le_of_lt hx1, le_of_lt hx2⟩ ⟨by linarith, le_rfl⟩ hx2
    · rintro ⟨hu1, hu2⟩
      exact ⟨Real.arcsin u,
        ⟨Real.neg_pi_div_two_lt_arcsin.mpr hu1, Real.arcsin_lt_pi_div_two.mpr hu2⟩,
        Real.sin_arcsin (le_of_lt hu1) (le_of_lt hu2)⟩
  have hsin_reg :
      IsRegularOn (fun x ↦ d (Real.sin x) - deriv Real.sin x * d x)
        (Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
    refine (lemma3 (d := d) (I := Ioo (-(Real.pi / 2)) (Real.pi / 2)) isOpen_Ioo
      Real.contDiff_sin.contDiffOn
      (fun x hx ↦ Real.arcsin_sin (le_of_lt hx.1) (le_of_lt hx.2))
      (fun u hu ↦ by
        rw [himg] at hu
        exact (Real.hasDerivAt_arcsin (ne_of_gt hu.1) (ne_of_lt hu.2)).differentiableAt)).mpr ?_
    rwa [himg]
  exact theorem2_sin_Ioo hsin_reg

/-- **Corollary 4(d) (`arXiv:1307.4277v1`).** If `d : ℝ →+ ℝ` is additive and
`x ↦ d (Real.arcosh x) - deriv Real.arcosh x * d x` is regular on `(1, ∞)`, then there exists
a real derivation `χ : Derivation ℚ ℝ ℝ` such that `d x = χ x + d 1 * x` for all `x : ℝ`. -/
theorem corollary4_arcosh {d : ℝ →+ ℝ}
    (hreg : IsRegularOn (fun x ↦ d (Real.arcosh x) - deriv Real.arcosh x * d x) (Ioi 1)) :
    ∃ χ : Derivation ℚ ℝ ℝ, ∀ x : ℝ, d x = χ x + d 1 * x := by
  have himg : Real.cosh '' Ioi 0 = Ioi 1 := by
    ext u
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← Real.cosh_zero]
      exact Real.strictMonoOn_cosh_Ici le_rfl (le_of_lt hx) hx
    · intro hu
      exact ⟨Real.arcosh u, (Real.arcosh_pos_iff (le_of_lt hu)).mpr hu,
        Real.cosh_arcosh (le_of_lt hu)⟩
  have hcosh_reg : IsRegularOn (fun x ↦ d (Real.cosh x) - deriv Real.cosh x * d x) (Ioi 0) := by
    refine (lemma3 (d := d) (I := Ioi 0) isOpen_Ioi Real.contDiff_cosh.contDiffOn
      (fun x hx ↦ Real.arcosh_cosh_of_nonneg (le_of_lt hx))
      (fun u hu ↦ by
        rw [himg] at hu
        exact ((hasDerivAt_id u).arcosh hu).differentiableAt)).mpr ?_
    rwa [himg]
  exact theorem2_cosh_Ioi hcosh_reg

/-- **Corollary 4(e) (`arXiv:1307.4277v1`).** If `d : ℝ →+ ℝ` is additive and
`x ↦ d (Real.arsinh x) - deriv Real.arsinh x * d x` is regular on `ℝ`, then there exists a real
derivation `χ : Derivation ℚ ℝ ℝ` such that `d x = χ x + d 1 * x` for all `x : ℝ`. -/
theorem corollary4_arsinh {d : ℝ →+ ℝ}
    (hreg : IsRegularOn (fun x ↦ d (Real.arsinh x) - deriv Real.arsinh x * d x) univ) :
    ∃ χ : Derivation ℚ ℝ ℝ, ∀ x : ℝ, d x = χ x + d 1 * x := by
  have himg : Real.sinh '' univ = univ := by
    ext u
    simp only [mem_image, mem_univ, true_and, iff_true]
    exact ⟨Real.arsinh u, Real.sinh_arsinh u⟩
  have hsinh_reg : IsRegularOn (fun x ↦ d (Real.sinh x) - deriv Real.sinh x * d x) univ := by
    refine (lemma3 (d := d) (I := univ) isOpen_univ Real.contDiff_sinh.contDiffOn
      (fun x _ ↦ Real.arsinh_sinh x)
      (fun u _ ↦ (Real.hasDerivAt_arsinh u).differentiableAt)).mpr ?_
    rwa [himg]
  exact theorem2_sinh hsinh_reg

/-- **Corollary 4 (`arXiv:1307.4277v1`).** Let `d : ℝ →+ ℝ` be additive. If
`x ↦ d (ξ x) - deriv ξ x * d x` is regular on the natural domain of `ξ` for any of the inverse
elementary functions `Real.log`, `Real.arccos`, `Real.arcsin`, `Real.arcosh`, or `Real.arsinh`,
then there exists a real derivation `χ : Derivation ℚ ℝ ℝ` such that `d x = χ x + d 1 * x` for
all `x : ℝ`. -/
theorem corollary4 {d : ℝ →+ ℝ}
    (h : IsRegularOn (fun x ↦ d (Real.log x) - deriv Real.log x * d x) (Ioi 0) ∨
         IsRegularOn (fun x ↦ d (Real.arccos x) - deriv Real.arccos x * d x) (Ioo (-1) 1) ∨
         IsRegularOn (fun x ↦ d (Real.arcsin x) - deriv Real.arcsin x * d x) (Ioo (-1) 1) ∨
         IsRegularOn (fun x ↦ d (Real.arcosh x) - deriv Real.arcosh x * d x) (Ioi 1) ∨
         IsRegularOn (fun x ↦ d (Real.arsinh x) - deriv Real.arsinh x * d x) univ) :
    ∃ χ : Derivation ℚ ℝ ℝ, ∀ x : ℝ, d x = χ x + d 1 * x := by
  rcases h with hreg | hreg | hreg | hreg | hreg
  · exact corollary4_log hreg
  · exact corollary4_arccos hreg
  · exact corollary4_arcsin hreg
  · exact corollary4_arcosh hreg
  · exact corollary4_arsinh hreg

/-! ### Sharpness Counterexample for `a = 1` in Theorem 2(a) -/

/-- **Counterexample for `a = 1` in Theorem 2(a).** When `a = 1`, `(1 : ℝ) ^ x = 1` is constant
with derivative `0`, so `x ↦ d ((1 : ℝ) ^ x) - deriv (fun t ↦ (1 : ℝ) ^ t) x * d x` is constant
(hence regular on `ℝ`) for every additive `d : ℝ →+ ℝ`, including additive homomorphisms not of
the form `χ x + d 1 * x`. -/
theorem counterexample_theorem2_rpow_one :
    ∃ d : ℝ →+ ℝ,
      IsRegularOn (fun x ↦ d ((1 : ℝ) ^ x) - deriv (fun t : ℝ ↦ (1 : ℝ) ^ t) x * d x) univ ∧
        ¬ ∃ χ : Derivation ℚ ℝ ℝ, ∀ x : ℝ, d x = χ x + d 1 * x := by
  obtain ⟨d, hd1, _, hnotder⟩ := Real.exists_addMonoidHom_not_pow_two_eq
  refine ⟨d, ?_, ?_⟩
  · have hfn :
        (fun x ↦ d ((1 : ℝ) ^ x) - deriv (fun t : ℝ ↦ (1 : ℝ) ^ t) x * d x) =
          fun _ ↦ 0 := by
      funext x
      have hone : (fun t : ℝ ↦ (1 : ℝ) ^ t) = fun _ ↦ (1 : ℝ) := by
        funext t
        exact Real.one_rpow t
      rw [hone, Real.one_rpow, deriv_const, zero_mul, sub_zero, hd1]
    rw [hfn]
    exact IsRegularOn.of_continuousOn continuousOn_const
  · rintro ⟨χ, hχ⟩
    apply hnotder
    refine (Real.isAdditiveDerivation_iff_exists_derivation d).mpr ⟨χ, fun x ↦ ?_⟩
    simpa [hd1] using hχ x

end Papers.arxiv_1307_4277
