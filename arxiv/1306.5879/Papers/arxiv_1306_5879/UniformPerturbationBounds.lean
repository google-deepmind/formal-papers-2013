module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Pourbarat, "Stable intersection of
   middle-$\alpha$ Cantor sets", arXiv:1306.5879 (v1), https://arxiv.org/abs/1306.5879. Original
   paper copyright (c) 2013 M. Pourbarat, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_1306_5879.PropositionOne

import Mathlib.Tactic

/-!
# Uniform Perturbation Bounds and Geometric Tail Estimates

This module establishes the shared transport interface `toTypeSigmaExpandingMapOn` onto fixed
transition finsets, open-thickening helpers, the `UniformPerturbBounds` parameter package for
nearby $C^{1+\varepsilon}$ regular Cantor presentations, uniform bi-Lipschitz bounds on
`limitGeom`, and the uniform geometric convergence estimate
`UniformPerturbBounds.abs_approxLimitGeom_sub_limitGeom_le`.

## Main declarations

* `Papers.arxiv_1306_5879.toTypeSigmaExpandingMapOn`: canonical transport of
  `Q.toTypeSigmaExpandingMap` onto `B = presentationTransitions P`.
* `Papers.arxiv_1306_5879.exists_Icc_thickening_subset_of_isOpen`: compact interval thickening
  inside any open real neighborhood.
* `Papers.arxiv_1306_5879.abs_div_sub_div_abs_le`: quotient perturbation estimate.
* `Papers.arxiv_1306_5879.UniformPerturbBounds`,
  `Papers.arxiv_1306_5879.UniformPerturbBounds.SatisfiedBy`: uniform expansion, length, Hölder,
  and distortion bounds on a $C^{1+\varepsilon}$ neighborhood.
* `Papers.arxiv_1306_5879.UniformPerturbBounds.SatisfiedBy.lipschitz_limitGeom`,
  `Papers.arxiv_1306_5879.UniformPerturbBounds.SatisfiedBy.inv_lipConst_mul_le_limitGeom`:
  uniform bi-Lipschitz estimates on `limitGeom`.
* `Papers.arxiv_1306_5879.UniformPerturbBounds.abs_approxLimitGeom_sub_limitGeom_le`:
  uniform geometric tail error `tailErrConst * rhoMax ^ n`.

## Source correspondence

* Section 2, Part 2 (`H.tex`, lines 262–265, Proposition 1): uniform $C^{1+\varepsilon}$ tail
  and Lipschitz bounds across perturbed expanding maps of fixed combinatorial type.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1306_5879

open Filter Function MeasureTheory Metric Set Topology intervalIntegral
open scoped NNReal ENNReal Affine

/-! ### 1. Transport onto fixed transition graphs and thickening helpers -/

section TransportAndThickening

/-- Canonical transport of `Q.toTypeSigmaExpandingMap` onto a target transition finset `B`
along `hB : presentationTransitions Q = B`. -/
noncomputable def toTypeSigmaExpandingMapOn {r : ℕ} (Q : RegularCantorPresentation r)
    {B : Finset (Fin r × Fin r)} (hB : presentationTransitions Q = B) :
    TypeSigmaExpandingMap B :=
  hB ▸ Q.toTypeSigmaExpandingMap

lemma toTypeSigmaExpandingMapOn_rfl {r : ℕ} (Q : RegularCantorPresentation r) :
    toTypeSigmaExpandingMapOn Q (rfl : presentationTransitions Q = presentationTransitions Q) =
      Q.toTypeSigmaExpandingMap := rfl

lemma fst_image_toTypeSigmaExpandingMapOn_cantorSet {r : ℕ} (Q : RegularCantorPresentation r)
    {B : Finset (Fin r × Fin r)} (hB : presentationTransitions Q = B) :
    Prod.fst '' (toTypeSigmaExpandingMapOn Q hB).cantorSet = Q.cantorSet := by
  cases hB
  exact Q.fst_image_toTypeSigmaExpandingMap_cantorSet

@[simp, grind =] lemma toTypeSigmaExpandingMapOn_baseInterval {r : ℕ}
    (Q : RegularCantorPresentation r) {B : Finset (Fin r × Fin r)}
    (hB : presentationTransitions Q = B) (i : Fin r) :
    (toTypeSigmaExpandingMapOn Q hB).baseInterval i = Q.markovInterval i := by
  cases hB; exact Q.toTypeSigmaExpandingMap_baseInterval i

@[simp, grind =] lemma toTypeSigmaExpandingMapOn_baseLeft {r : ℕ}
    (Q : RegularCantorPresentation r) {B : Finset (Fin r × Fin r)}
    (hB : presentationTransitions Q = B) (i : Fin r) :
    (toTypeSigmaExpandingMapOn Q hB).baseLeft i = Q.leftEnd i := by
  cases hB; rfl

@[simp, grind =] lemma toTypeSigmaExpandingMapOn_baseRight {r : ℕ}
    (Q : RegularCantorPresentation r) {B : Finset (Fin r × Fin r)}
    (hB : presentationTransitions Q = B) (i : Fin r) :
    (toTypeSigmaExpandingMapOn Q hB).baseRight i = Q.rightEnd i := by
  cases hB; rfl

@[simp, grind =] lemma toTypeSigmaExpandingMapOn_baseLength {r : ℕ}
    (Q : RegularCantorPresentation r) {B : Finset (Fin r × Fin r)}
    (hB : presentationTransitions Q = B) (i : Fin r) :
    (toTypeSigmaExpandingMapOn Q hB).baseLength i = Q.rightEnd i - Q.leftEnd i := by
  cases hB; rfl

@[simp, grind =] lemma toTypeSigmaExpandingMapOn_subInterval {r : ℕ}
    (Q : RegularCantorPresentation r) {B : Finset (Fin r × Fin r)}
    (hB : presentationTransitions Q = B) (e : B) :
    (toTypeSigmaExpandingMapOn Q hB).subInterval e =
      Q.markovInterval e.1.1 ∩ Q.expandingMap ⁻¹' Q.markovInterval e.1.2 := by
  cases hB; exact Q.toTypeSigmaExpandingMap_subInterval e

@[simp, grind =] lemma toTypeSigmaExpandingMapOn_branch {r : ℕ}
    (Q : RegularCantorPresentation r) {B : Finset (Fin r × Fin r)}
    (hB : presentationTransitions Q = B) (e : B) :
    (toTypeSigmaExpandingMapOn Q hB).branch e = Q.expandingMap := by
  cases hB; rfl

@[simp, grind =] lemma toTypeSigmaExpandingMapOn_holderExp {r : ℕ}
    (Q : RegularCantorPresentation r) {B : Finset (Fin r × Fin r)}
    (hB : presentationTransitions Q = B) :
    (toTypeSigmaExpandingMapOn Q hB).holderExp = Q.holderExp := by
  cases hB; rfl

@[simp, grind =] lemma toTypeSigmaExpandingMapOn_holderConst {r : ℕ}
    (Q : RegularCantorPresentation r) {B : Finset (Fin r × Fin r)}
    (hB : presentationTransitions Q = B) :
    (toTypeSigmaExpandingMapOn Q hB).holderConst = Q.holderConst := by
  cases hB; rfl

lemma invBranch_toTypeSigmaExpandingMapOn_spec {r : ℕ} {Q : RegularCantorPresentation r}
    {B : Finset (Fin r × Fin r)} (hB : presentationTransitions Q = B) (e : B) {x : ℝ}
    (hx : x ∈ Q.markovInterval e.1.2) :
    Q.expandingMap ((toTypeSigmaExpandingMapOn Q hB).invBranch e x) = x ∧
      (toTypeSigmaExpandingMapOn Q hB).invBranch e x ∈ Q.markovInterval e.1.1 := by
  cases hB
  rw [toTypeSigmaExpandingMapOn_rfl]
  have hx' : x ∈ Q.toTypeSigmaExpandingMap.baseInterval e.1.2 := by simpa using hx
  exact ⟨by simpa using Q.toTypeSigmaExpandingMap.branch_invBranch e hx', by
    simpa using Q.toTypeSigmaExpandingMap.sub_subset_base e
      (Q.toTypeSigmaExpandingMap.mapsTo_invBranch e hx')⟩

/-- Any compact interval `[a, b]` inside an open set `U ⊆ ℝ` admits a positive thickening
`[a - η, b + η] ⊆ U`. -/
lemma exists_Icc_thickening_subset_of_isOpen {a b : ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hsub : Set.Icc a b ⊆ U) : ∃ η > 0, Set.Icc (a - η) (b + η) ⊆ U := by
  by_contra hno; push Not at hno
  let F : ℕ → Set ℝ := fun n ↦ Set.Icc (a - 1 / ((n : ℝ) + 1)) (b + 1 / ((n : ℝ) + 1)) ∩ Uᶜ
  have hstep : ∀ n, F (n + 1) ⊆ F n := fun n x hx ↦ by
    have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (n : ℝ) + 1)
      (by exact_mod_cast Nat.le_succ (n + 1) : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + 1)
    exact ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, hx.2⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F hstep
    (fun n ↦ Set.not_subset.mp (hno (1 / ((n : ℝ) + 1)) (by positivity)))
    (isCompact_Icc.inter_right hU.isClosed_compl) (fun _ ↦ isClosed_Icc.inter hU.isClosed_compl)
  have hx_mem : ∀ n : ℕ, x ∈ F n := Set.mem_iInter.mp hx
  have hlim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hax : a ≤ x := by
    simpa using le_of_tendsto (tendsto_const_nhds.sub hlim) (.of_forall fun n ↦ (hx_mem n).1.1)
  have hxb : x ≤ b := by
    simpa using ge_of_tendsto (tendsto_const_nhds.add hlim) (.of_forall fun n ↦ (hx_mem n).1.2)
  exact (hx_mem 0).2 (hsub ⟨hax, hxb⟩)

/-- Quotient perturbation estimate `|a / b - c / d|` with uniform denominator lower bounds. -/
lemma abs_div_sub_div_abs_le {a b c d b0 d0 cmax amax bmax eps : ℝ}
    (hb : b0 ≤ |b|) (hd : d0 ≤ |d|) (hb0 : 0 < b0) (hd0 : 0 < d0)
    (hdmax : |d| ≤ cmax) (hcabs : |c| ≤ amax) (hac : |a - c| ≤ eps) (hbd : |b - d| ≤ bmax * eps)
    (heps : 0 ≤ eps) :
    |a / b - c / d| ≤ (cmax + amax * bmax) / (b0 * d0) * eps := by
  have hb_ne : b ≠ 0 := abs_pos.mp (hb0.trans_le hb)
  have hd_ne : d ≠ 0 := abs_pos.mp (hd0.trans_le hd)
  have heq : a / b - c / d = ((a - c) * d + c * (d - b)) / (b * d) := by
    field_simp [hb_ne, hd_ne]; ring
  rw [heq, abs_div, abs_mul]
  have hnum : |(a - c) * d + c * (d - b)| ≤ (cmax + amax * bmax) * eps := by
    have h1 : |(a - c) * d + c * (d - b)| ≤ |a - c| * |d| + |c| * |d - b| :=
      (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]) (by rw [abs_mul]))
    rw [abs_sub_comm d b] at h1
    have hA : |a - c| * |d| ≤ eps * cmax := mul_le_mul hac hdmax (abs_nonneg _) heps
    have hB : |c| * |b - d| ≤ amax * (bmax * eps) :=
      mul_le_mul hcabs hbd (abs_nonneg _) ((abs_nonneg c).trans hcabs)
    linarith [h1, hA, hB]
  calc
    |(a - c) * d + c * (d - b)| / (|b| * |d|)
      ≤ (cmax + amax * bmax) * eps / (b0 * d0) :=
        div_le_div₀ ((abs_nonneg _).trans hnum) hnum (mul_pos hb0 hd0)
          (mul_le_mul hb hd hd0.le (abs_nonneg _))
    _ = (cmax + amax * bmax) / (b0 * d0) * eps := by ring

end TransportAndThickening

/-! ### 2. Uniform perturbation bounds and uniform tail/Lipschitz estimates -/

section UniformBounds

/-- Uniform geometric, contraction, Hölder, and distortion parameters shared across all
presentations in a $C^{1+\varepsilon}$ neighborhood of `P`. -/
structure UniformPerturbBounds where
  /-- Uniform lower bound on base interval lengths (`0 < minL ≤ 1`). -/
  minL : ℝ
  /-- Uniform upper bound on base interval lengths (`1 ≤ maxL`). -/
  maxL : ℝ
  /-- Uniform lower bound on `|deriv expandingMap|` (`1 < cMin ≤ 2`). -/
  cMin : ℝ
  /-- Uniform upper bound on `|deriv expandingMap|` (`2 ≤ MMax`). -/
  MMax : ℝ
  /-- Uniform lower bound on Hölder exponents (`0 < epsMin`). -/
  epsMin : ℝ
  /-- Uniform upper bound on Hölder exponents. -/
  epsMax : ℝ
  /-- Uniform upper bound on Hölder constants (`0 ≤ holderConstMax`). -/
  holderConstMax : ℝ
  /-- Uniform upper bound on `distortionTailConst` (`0 ≤ tailConstMax`). -/
  tailConstMax : ℝ
  /-- Uniform upper bound `rhoMax < 1` on `contractionRate ^ holderExp`. -/
  rhoMax : ℝ
  minL_pos : 0 < minL
  minL_le_one : minL ≤ 1
  one_le_maxL : 1 ≤ maxL
  one_lt_cMin : 1 < cMin
  cMin_le_two : cMin ≤ 2
  two_le_MMax : 2 ≤ MMax
  epsMin_pos : 0 < epsMin
  epsMin_le_epsMax : epsMin ≤ epsMax
  holderConstMax_nn : 0 ≤ holderConstMax
  tailConstMax_nn : 0 ≤ tailConstMax
  rhoMax_pos : 0 < rhoMax
  rhoMax_lt_one : rhoMax < 1

/-- Predicate stating that `g : TypeSigmaExpandingMap B` satisfies all uniform bounds in `U`. -/
def UniformPerturbBounds.SatisfiedBy {A : Type*} [Fintype A] [DecidableEq A]
    {B : Finset (A × A)} (U : UniformPerturbBounds) (g : TypeSigmaExpandingMap B) : Prop :=
  (∀ a : A, U.minL ≤ g.baseLength a ∧ g.baseLength a ≤ U.maxL) ∧
  (∀ e : B, ∀ x ∈ g.subInterval e, U.cMin ≤ |deriv (g.branch e) x| ∧
    |deriv (g.branch e) x| ≤ U.MMax) ∧
  (U.epsMin ≤ g.holderExp ∧ g.holderExp ≤ U.epsMax) ∧
  (g.holderConst : ℝ) ≤ U.holderConstMax ∧
  g.distortionTailConst ≤ U.tailConstMax ∧
  g.contractionRate ^ g.holderExp ≤ U.rhoMax

namespace UniformPerturbBounds

lemma minL_le_maxL (U : UniformPerturbBounds) : U.minL ≤ U.maxL :=
  U.minL_le_one.trans U.one_le_maxL

lemma cMin_le_MMax (U : UniformPerturbBounds) : U.cMin ≤ U.MMax :=
  U.cMin_le_two.trans U.two_le_MMax

lemma SatisfiedBy.minBaseLength_ge {A : Type*} [Fintype A] [DecidableEq A]
    {B : Finset (A × A)} {U : UniformPerturbBounds} {g : TypeSigmaExpandingMap B}
    (h : U.SatisfiedBy g) : U.minL ≤ g.minBaseLength := by
  by_cases hA : (Finset.univ : Finset A).Nonempty
  · change U.minL ≤ if h : (Finset.univ : Finset A).Nonempty then
      Finset.univ.inf' h g.baseLength else 1
    rw [dite_eq_left hA, Finset.le_inf'_iff]; exact fun a _ ↦ (h.1 a).1
  · change U.minL ≤ if h : (Finset.univ : Finset A).Nonempty then
      Finset.univ.inf' h g.baseLength else 1
    rw [dite_eq_right hA]; exact U.minL_le_one

lemma SatisfiedBy.maxBaseLength_le {A : Type*} [Fintype A] [DecidableEq A]
    {B : Finset (A × A)} {U : UniformPerturbBounds} {g : TypeSigmaExpandingMap B}
    (h : U.SatisfiedBy g) : g.maxBaseLength ≤ U.maxL := by
  by_cases hA : (Finset.univ : Finset A).Nonempty
  · change (if h : (Finset.univ : Finset A).Nonempty then
      Finset.univ.sup' h g.baseLength else 1) ≤ U.maxL
    rw [dite_eq_left hA, Finset.sup'_le_iff]; exact fun a _ ↦ (h.1 a).2
  · change (if h : (Finset.univ : Finset A).Nonempty then
      Finset.univ.sup' h g.baseLength else 1) ≤ U.maxL
    rw [dite_eq_right hA]; exact U.one_le_maxL

lemma SatisfiedBy.cMin_le_minExpansion {A : Type*} [Fintype A] [DecidableEq A]
    {B : Finset (A × A)} {U : UniformPerturbBounds} {g : TypeSigmaExpandingMap B}
    (h : U.SatisfiedBy g) : U.cMin ≤ g.minExpansion := by
  by_cases hB : B.Nonempty
  · exact g.le_minExpansion hB fun e t ht ↦ (h.2.1 e t ht).1
  · change U.cMin ≤ if h : B.Nonempty then
      B.attach.inf' (Finset.attach_nonempty_iff.mpr h)
        (fun e ↦ sInf ((fun t ↦ |deriv (g.branch e) t|) '' g.subInterval e)) else 2
    rw [dite_eq_right hB]; exact U.cMin_le_two

lemma SatisfiedBy.maxExpansion_le_MMax {A : Type*} [Fintype A] [DecidableEq A]
    {B : Finset (A × A)} {U : UniformPerturbBounds} {g : TypeSigmaExpandingMap B}
    (h : U.SatisfiedBy g) : g.maxExpansion ≤ U.MMax := by
  by_cases hB : B.Nonempty
  · exact g.maxExpansion_le hB fun e t ht ↦ (h.2.1 e t ht).2
  · change (if h : B.Nonempty then
      B.attach.sup' (Finset.attach_nonempty_iff.mpr h)
        (fun e ↦ sSup ((fun t ↦ |deriv (g.branch e) t|) '' g.subInterval e)) else 2) ≤ U.MMax
    rw [dite_eq_right hB]; exact U.two_le_MMax

lemma SatisfiedBy.contractionRate_le {A : Type*} [Fintype A] [DecidableEq A]
    {B : Finset (A × A)} {U : UniformPerturbBounds} {g : TypeSigmaExpandingMap B}
    (h : U.SatisfiedBy g) : g.contractionRate ≤ U.cMin⁻¹ := by
  rw [TypeSigmaExpandingMap.contractionRate_def]
  exact inv_anti₀ (zero_lt_one.trans U.one_lt_cMin) h.cMin_le_minExpansion

lemma SatisfiedBy.minContractionRate_ge {A : Type*} [Fintype A] [DecidableEq A]
    {B : Finset (A × A)} {U : UniformPerturbBounds} {g : TypeSigmaExpandingMap B}
    (h : U.SatisfiedBy g) : U.MMax⁻¹ ≤ g.minContractionRate := by
  rw [TypeSigmaExpandingMap.minContractionRate_def]
  exact inv_anti₀
    ((zero_lt_one.trans g.one_lt_minExpansion).trans_le g.minExpansion_le_maxExpansion)
    h.maxExpansion_le_MMax

lemma SatisfiedBy.wordLength_le {A : Type*} [Fintype A] [DecidableEq A]
    {B : Finset (A × A)} {U : UniformPerturbBounds} {g : TypeSigmaExpandingMap B}
    (h : U.SatisfiedBy g) {n : ℕ} (w : AdmissibleWord B n) :
    g.wordLength w ≤ (U.cMin⁻¹) ^ n * U.maxL := by
  have hc0 : 0 ≤ g.contractionRate := g.contractionRate_pos.le
  have hpow := pow_le_pow_left₀ hc0 h.contractionRate_le n
  have hcMin_inv_nn : 0 ≤ U.cMin⁻¹ := inv_nonneg.mpr (zero_lt_one.trans U.one_lt_cMin).le
  exact (g.wordLength_le_geometric w).trans
    (mul_le_mul hpow h.maxBaseLength_le g.maxBaseLength_pos.le (pow_nonneg hcMin_inv_nn n))

lemma SatisfiedBy.wordLength_ge {A : Type*} [Fintype A] [DecidableEq A]
    {B : Finset (A × A)} {U : UniformPerturbBounds} {g : TypeSigmaExpandingMap B}
    (h : U.SatisfiedBy g) {n : ℕ} (w : AdmissibleWord B n) :
    (U.MMax⁻¹) ^ n * U.minL ≤ g.wordLength w := by
  have hM0 : 0 ≤ U.MMax⁻¹ := inv_nonneg.mpr (by linarith [U.two_le_MMax])
  have hpow := pow_le_pow_left₀ hM0 h.minContractionRate_ge n
  exact (mul_le_mul hpow h.minBaseLength_ge U.minL_pos.le
    (pow_nonneg g.minContractionRate_pos.le n)).trans
    (g.wordLength_pos_lower_bound w)

lemma SatisfiedBy.limitGeomNorm_bounds {A : Type*} [Fintype A] [DecidableEq A]
    {B : Finset (A × A)} {U : UniformPerturbBounds} {g : TypeSigmaExpandingMap B}
    (h : U.SatisfiedBy g) (θ : LeftShiftSpace B) :
    U.minL * Real.exp (-U.tailConstMax) ≤ g.limitGeomNorm θ ∧
      g.limitGeomNorm θ ≤ U.maxL * Real.exp U.tailConstMax := by
  have hD := h.2.2.2.2.1
  have hbd := g.limitGeomNorm_bounds θ
  refine ⟨(mul_le_mul h.minBaseLength_ge (Real.exp_le_exp.mpr (neg_le_neg hD))
      (Real.exp_pos _).le g.minBaseLength_pos.le).trans hbd.1,
    hbd.2.trans (mul_le_mul h.maxBaseLength_le (Real.exp_le_exp.mpr hD)
      (Real.exp_pos _).le (by linarith [U.one_le_maxL]))⟩

/-- Uniform bi-Lipschitz constant for `limitGeom` across all `g` satisfying `U`. -/
noncomputable def lipConst (U : UniformPerturbBounds) : ℝ :=
  U.maxL / U.minL * Real.exp (2 * U.tailConstMax)

lemma lipConst_pos (U : UniformPerturbBounds) : 0 < U.lipConst := by
  have := U.minL_pos; have := U.one_le_maxL; unfold lipConst; positivity

lemma SatisfiedBy.lipschitz_limitGeom {A : Type*} [Fintype A] [DecidableEq A]
    {B : Finset (A × A)} {U : UniformPerturbBounds} {g : TypeSigmaExpandingMap B}
    (h : U.SatisfiedBy g) (θ : LeftShiftSpace B)
    {x y : ℝ} (hx : x ∈ g.baseInterval (thetaZero θ)) (hy : y ∈ g.baseInterval (thetaZero θ)) :
    |g.limitGeom θ x - g.limitGeom θ y| ≤ U.lipConst * |x - y| := by
  have h1 := g.lipschitz_limitGeom θ hx hy
  have hL : g.maxBaseLength / g.minBaseLength * Real.exp (2 * g.distortionTailConst) ≤
      U.lipConst := by
    refine mul_le_mul
      (div_le_div₀ (by linarith [U.one_le_maxL] : 0 ≤ U.maxL)
        h.maxBaseLength_le U.minL_pos h.minBaseLength_ge)
      (Real.exp_le_exp.mpr (by linarith [h.2.2.2.2.1])) (Real.exp_pos _).le (by
        have := U.minL_pos; have := U.one_le_maxL; positivity)
  exact h1.trans (mul_le_mul_of_nonneg_right hL (abs_nonneg _))

lemma SatisfiedBy.inv_lipConst_mul_le_limitGeom {A : Type*} [Fintype A] [DecidableEq A]
    {B : Finset (A × A)} {U : UniformPerturbBounds} {g : TypeSigmaExpandingMap B}
    (h : U.SatisfiedBy g) (θ : LeftShiftSpace B)
    {x y : ℝ} (hx : x ∈ g.baseInterval (thetaZero θ)) (hy : y ∈ g.baseInterval (thetaZero θ)) :
    U.lipConst⁻¹ * |x - y| ≤ |g.limitGeom θ x - g.limitGeom θ y| := by
  have hD := h.2.2.2.2.1
  have hN := h.limitGeomNorm_bounds θ
  have hmvt : ∀ {a b : ℝ}, a ∈ g.baseInterval (thetaZero θ) →
      b ∈ g.baseInterval (thetaZero θ) → a ≤ b →
      U.lipConst⁻¹ * |a - b| ≤ |g.limitGeom θ a - g.limitGeom θ b| := by
    intro a b ha hb hab
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    · have hsub : Set.Icc a b ⊆ g.baseInterval (thetaZero θ) := Icc_subset_Icc ha.1 hb.2
      have hcont : ContinuousOn (g.limitGeom θ) (Set.Icc a b) :=
        (g.continuousOn_limitGeom θ).mono hsub
      have hderiv : ∀ z ∈ Set.Ioo a b, HasDerivAt (g.limitGeom θ)
          (g.baseLength (thetaZero θ) * g.limitDensity θ z / g.limitGeomNorm θ) z := by
        intro z hz
        have hz_base : z ∈ g.baseInterval (thetaZero θ) := hsub (Ioo_subset_Icc_self hz)
        have hnhds : g.baseInterval (thetaZero θ) ∈ 𝓝 z :=
          Icc_mem_nhds (ha.1.trans_lt hz.1) (hz.2.trans_le hb.2)
        exact (g.hasDerivWithinAt_limitGeom θ hz_base).hasDerivAt hnhds
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (g.limitGeom θ) _ hlt hcont hderiv
      have hξ_base : ξ ∈ g.baseInterval (thetaZero θ) := hsub (Ioo_subset_Icc_self hξ)
      have hdens := (g.limitDensity_bounds θ hξ_base).1
      have hdens_ge : Real.exp (-U.tailConstMax) ≤ g.limitDensity θ ξ :=
        (Real.exp_le_exp.mpr (neg_le_neg hD)).trans hdens
      have hnum_ge : U.minL * Real.exp (-U.tailConstMax) ≤
          g.baseLength (thetaZero θ) * g.limitDensity θ ξ :=
        mul_le_mul (h.1 _).1 hdens_ge (Real.exp_pos _).le (g.baseLength_pos _).le
      have hden_pos : 0 < U.maxL * Real.exp U.tailConstMax :=
        mul_pos (by linarith [U.one_le_maxL]) (Real.exp_pos _)
      have hinv_eq : U.lipConst⁻¹ =
          (U.minL * Real.exp (-U.tailConstMax)) / (U.maxL * Real.exp U.tailConstMax) := by
        have hml : U.minL ≠ 0 := U.minL_pos.ne'
        have hmL : U.maxL ≠ 0 := (by linarith [U.one_le_maxL] : 0 < U.maxL).ne'
        rw [lipConst, mul_inv, inv_div, ← Real.exp_neg, show -(2 * U.tailConstMax) =
          -U.tailConstMax - U.tailConstMax by ring, Real.exp_sub]
        field_simp [hml, hmL]
      have hslope_ge : U.lipConst⁻¹ ≤
          g.baseLength (thetaZero θ) * g.limitDensity θ ξ / g.limitGeomNorm θ := by
        rw [hinv_eq]
        exact div_le_div₀ (mul_nonneg (g.baseLength_pos _).le (g.limitDensity_pos θ ξ).le)
          hnum_ge (g.limitGeomNorm_pos θ) hN.2
      have hdiff_eq : g.limitGeom θ b - g.limitGeom θ a =
          (g.baseLength (thetaZero θ) * g.limitDensity θ ξ / g.limitGeomNorm θ) * (b - a) := by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
      have hpos_val : 0 ≤ (g.baseLength (thetaZero θ) * g.limitDensity θ ξ /
          g.limitGeomNorm θ) * (b - a) :=
        mul_nonneg (div_nonneg (mul_nonneg (g.baseLength_pos _).le
          (g.limitDensity_pos θ ξ).le) (g.limitGeomNorm_pos θ).le) (sub_pos.mpr hlt).le
      rw [abs_sub_comm a b, abs_sub_comm (g.limitGeom θ a) (g.limitGeom θ b), hdiff_eq,
        abs_of_nonneg hpos_val, abs_of_pos (sub_pos.mpr hlt)]
      exact mul_le_mul_of_nonneg_right hslope_ge (sub_pos.mpr hlt).le
  rcases le_total x y with hxy | hyx
  · exact hmvt hx hy hxy
  · rw [abs_sub_comm x y, abs_sub_comm (g.limitGeom θ x) (g.limitGeom θ y)]
    exact hmvt hy hx hyx

/-- Uniform tail error constant for `|approxLimitGeom g θ n x - limitGeom g θ x|`. -/
noncomputable def tailErrConst (U : UniformPerturbBounds) : ℝ :=
  let Nmin := U.minL * Real.exp (-U.tailConstMax)
  let Nmax := U.maxL * Real.exp U.tailConstMax
  let E0 := Real.exp U.tailConstMax * U.tailConstMax
  U.maxL * ((Nmax + Nmax * 1) / (Nmin * Nmin) * (U.maxL * E0)) + 1

lemma tailErrConst_pos (U : UniformPerturbBounds) : 0 < U.tailErrConst := by
  have := U.minL_pos; have := U.one_le_maxL; have := U.tailConstMax_nn
  unfold tailErrConst; positivity

private lemma abs_integral_sub_le {f₁ f₂ : ℝ → ℝ} {a b₀ b M : ℝ}
    (hf₁ : ContinuousOn f₁ (Icc a b₀)) (hf₂ : ContinuousOn f₂ (Icc a b₀))
    (ha : a ≤ b) (hb : b ≤ b₀) (hlen : b - a ≤ M)
    {E : ℝ} (hE : ∀ t ∈ Icc a b₀, |f₁ t - f₂ t| ≤ E) (hEnn : 0 ≤ E) :
    |(∫ t in a..b, f₁ t) - ∫ t in a..b, f₂ t| ≤ M * E := by
  have hsub : Icc a b ⊆ Icc a b₀ := Icc_subset_Icc le_rfl hb
  have h1 : IntervalIntegrable f₁ volume a b := (hf₁.mono hsub).intervalIntegrable_of_Icc ha
  have h2 : IntervalIntegrable f₂ volume a b := (hf₂.mono hsub).intervalIntegrable_of_Icc ha
  rw [← intervalIntegral.integral_sub h1 h2]
  have hdiff_int : IntervalIntegrable (fun t ↦ f₁ t - f₂ t) volume a b := h1.sub h2
  have hlo := intervalIntegral.integral_mono_on ha intervalIntegrable_const hdiff_int fun t ht ↦
    (abs_le.mp (hE t (hsub ht))).1
  have hhi := intervalIntegral.integral_mono_on ha hdiff_int intervalIntegrable_const fun t ht ↦
    (abs_le.mp (hE t (hsub ht))).2
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlo hhi
  exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans (mul_le_mul_of_nonneg_right hlen hEnn)

/-- Uniform geometric convergence
`|approxLimitGeom g θ n x - limitGeom g θ x| ≤ tailErrConst * rhoMax ^ n` across all expanding maps
`g` satisfying `U`. -/
theorem abs_approxLimitGeom_sub_limitGeom_le {A : Type*} [Fintype A] [DecidableEq A]
    {B : Finset (A × A)} (U : UniformPerturbBounds) {g : TypeSigmaExpandingMap B}
    (h : U.SatisfiedBy g) (θ : LeftShiftSpace B) (n : ℕ) {x : ℝ}
    (hx : x ∈ g.baseInterval (thetaZero θ)) :
    |g.approxLimitGeom θ n x - g.limitGeom θ x| ≤ U.tailErrConst * U.rhoMax ^ n := by
  let w := thetaSuffix θ n
  have hw_last : w.last = thetaZero θ := thetaSuffix_last θ n
  have hle : g.baseLeft (thetaZero θ) ≤ g.baseRight (thetaZero θ) := (g.lt_base _).le
  set D := U.tailConstMax
  set Nmin := U.minL * Real.exp (-D)
  set Nmax := U.maxL * Real.exp D
  set E0 := Real.exp D * D
  have hD_le : g.distortionTailConst ≤ D := h.2.2.2.2.1
  have hNmin_pos : 0 < Nmin := mul_pos U.minL_pos (Real.exp_pos _)
  have hE0_nn : 0 ≤ E0 := mul_nonneg (Real.exp_pos _).le U.tailConstMax_nn
  have hmaxL_nn : 0 ≤ U.maxL := by linarith [U.one_le_maxL]
  have hr_pow : (g.contractionRate ^ g.holderExp) ^ n ≤ U.rhoMax ^ n :=
    pow_le_pow_left₀ (g.contractionRate_rpow_holderExp_pos).le h.2.2.2.2.2 n
  have hdens_err : ∀ t ∈ g.baseInterval (thetaZero θ),
      |g.wordDensityRatio w t - g.limitDensity θ t| ≤ E0 * U.rhoMax ^ n := fun t ht ↦ by
    have h1 := g.abs_wordDensityRatio_sub_limitDensity_le θ n ht
    have h2 : Real.exp g.distortionTailConst * g.distortionTailConst ≤ E0 :=
      mul_le_mul (Real.exp_le_exp.mpr hD_le) hD_le g.distortionTailConst_nonneg
        (Real.exp_pos _).le
    exact h1.trans (mul_le_mul h2 hr_pow (pow_nonneg (g.contractionRate_rpow_holderExp_pos).le n)
      (mul_nonneg (Real.exp_pos _).le U.tailConstMax_nn))
  have hr_nn : 0 ≤ E0 * U.rhoMax ^ n := mul_nonneg hE0_nn (pow_nonneg U.rhoMax_pos.le n)
  have herr : ∀ {b : ℝ}, b ∈ g.baseInterval (thetaZero θ) →
      |(∫ t in g.baseLeft (thetaZero θ)..b, g.wordDensityRatio w t) -
          ∫ t in g.baseLeft (thetaZero θ)..b, g.limitDensity θ t| ≤
        U.maxL * (E0 * U.rhoMax ^ n) := fun {b} hb ↦
    abs_integral_sub_le (hw_last ▸ g.continuousOn_wordDensityRatio w)
      (g.continuousOn_limitDensity θ) hb.1 hb.2
      ((sub_le_sub_right hb.2 _).trans
        (by rw [← TypeSigmaExpandingMap.baseLength_def]; exact (h.1 _).2))
      hdens_err hr_nn
  have herr_R : |(∫ t in g.baseLeft (thetaZero θ)..g.baseRight (thetaZero θ),
        g.wordDensityRatio w t) - g.limitGeomNorm θ| ≤
      1 * (U.maxL * (E0 * U.rhoMax ^ n)) := by
    simpa [TypeSigmaExpandingMap.limitGeomNorm_def, one_mul] using herr (right_mem_Icc.mpr hle)
  have hwd_low : Nmin ≤ ∫ t in g.baseLeft (thetaZero θ)..g.baseRight (thetaZero θ),
      g.wordDensityRatio w t := by
    have hint : IntervalIntegrable (g.wordDensityRatio w) volume
        (g.baseLeft (thetaZero θ)) (g.baseRight (thetaZero θ)) :=
      (hw_last ▸ g.continuousOn_wordDensityRatio w).intervalIntegrable_of_Icc hle
    have h1 := intervalIntegral.integral_mono_on hle intervalIntegrable_const hint fun t ht ↦ by
      rw [← g.exp_wordLogDerivRatio w (hw_last ▸ ht)]
      exact Real.exp_le_exp.mpr (abs_le.mp (g.abs_wordLogDerivRatio_le θ n ht)).1
    rw [intervalIntegral.integral_const, smul_eq_mul, ← TypeSigmaExpandingMap.baseLength_def] at h1
    have hN_le : Nmin ≤ g.baseLength (thetaZero θ) * Real.exp (-g.distortionTailConst) :=
      mul_le_mul (h.1 _).1 (Real.exp_le_exp.mpr (neg_le_neg hD_le)) (Real.exp_pos _).le
        (g.baseLength_pos _).le
    exact hN_le.trans h1
  have hlim_low : Nmin ≤ g.limitGeomNorm θ := (h.limitGeomNorm_bounds θ).1
  have hlim_hi : g.limitGeomNorm θ ≤ Nmax := (h.limitGeomNorm_bounds θ).2
  have hnum_hi : |∫ t in g.baseLeft (thetaZero θ)..x, g.limitDensity θ t| ≤ Nmax := by
    have hsub : Icc (g.baseLeft (thetaZero θ)) x ⊆ g.baseInterval (thetaZero θ) :=
      Icc_subset_Icc le_rfl hx.2
    have hsub2 : Icc x (g.baseRight (thetaZero θ)) ⊆ g.baseInterval (thetaZero θ) :=
      Icc_subset_Icc hx.1 le_rfl
    have hint1 : IntervalIntegrable (g.limitDensity θ) volume (g.baseLeft (thetaZero θ)) x :=
      (g.continuousOn_limitDensity θ).mono hsub |>.intervalIntegrable_of_Icc hx.1
    have hint2 : IntervalIntegrable (g.limitDensity θ) volume x (g.baseRight (thetaZero θ)) :=
      (g.continuousOn_limitDensity θ).mono hsub2 |>.intervalIntegrable_of_Icc hx.2
    have hnn := intervalIntegral.integral_nonneg (μ := volume) hx.1 fun t _ ↦
      (g.limitDensity_pos θ t).le
    have hle_N : ∫ t in g.baseLeft (thetaZero θ)..x, g.limitDensity θ t ≤ g.limitGeomNorm θ := by
      rw [TypeSigmaExpandingMap.limitGeomNorm_def,
        ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      linarith [intervalIntegral.integral_nonneg (μ := volume) hx.2 fun t _ ↦
        (g.limitDensity_pos θ t).le]
    rw [abs_of_nonneg hnn]
    exact hle_N.trans hlim_hi
  have hquo := Papers.arxiv_1306_5879.abs_div_sub_div_abs_le (cmax := Nmax)
    (le_trans hwd_low (le_abs_self _))
    (le_trans hlim_low (le_abs_self _)) hNmin_pos hNmin_pos
    (by rw [abs_of_pos (g.limitGeomNorm_pos θ)]; exact hlim_hi)
    hnum_hi (herr hx) herr_R (mul_nonneg hmaxL_nn hr_nn)
  have hdiff : g.approxLimitGeom θ n x - g.limitGeom θ x =
      g.baseLength (thetaZero θ) *
        ((∫ t in g.baseLeft (thetaZero θ)..x, g.wordDensityRatio w t) /
          (∫ t in g.baseLeft (thetaZero θ)..g.baseRight (thetaZero θ), g.wordDensityRatio w t) -
          (∫ t in g.baseLeft (thetaZero θ)..x, g.limitDensity θ t) / g.limitGeomNorm θ) := by
    rw [TypeSigmaExpandingMap.approxLimitGeom_def, g.approxWordGeom_eq_integral w (hw_last ▸ hx),
      TypeSigmaExpandingMap.limitGeom_def]
    simp only [hw_last, TypeSigmaExpandingMap.limitGeomNorm_def, mul_div_assoc]; ring
  rw [hdiff, abs_mul, abs_of_pos (g.baseLength_pos _)]
  calc
    g.baseLength (thetaZero θ) * _
      ≤ U.maxL * ((Nmax + Nmax * 1) / (Nmin * Nmin) * (U.maxL * (E0 * U.rhoMax ^ n))) :=
        mul_le_mul (h.1 _).2 hquo (abs_nonneg _) hmaxL_nn
    _ ≤ U.tailErrConst * U.rhoMax ^ n := by
        have hrnn : 0 ≤ U.rhoMax ^ n := pow_nonneg U.rhoMax_pos.le n
        have heq : U.maxL * ((Nmax + Nmax * 1) / (Nmin * Nmin) *
            (U.maxL * (E0 * U.rhoMax ^ n))) = (U.tailErrConst - 1) * U.rhoMax ^ n := by
          dsimp [tailErrConst, Nmax, Nmin, E0, D]; ring
        rw [heq]; nlinarith

end UniformPerturbBounds

end UniformBounds

end Papers.arxiv_1306_5879
