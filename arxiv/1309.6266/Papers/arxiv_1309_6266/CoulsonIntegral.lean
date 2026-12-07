/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Pirzada, Mushtaq A. Bhat, "Energy of
   signed digraphs", arXiv:1309.6266v1, https://arxiv.org/abs/1309.6266. Original paper copyright
   (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1309_6266.CoulsonCalculus

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Coulson's Integral Formula for Signed Digraphs (Theorem 3.3 and Example 3.4)

This module formalizes Theorem 3.3 and Example 3.4 of S. Pirzada and Mushtaq A. Bhat,
*Energy of signed digraphs* (`arXiv:1309.6266v1`), under standard Lean axioms.

## Main declarations

- `coulsonIntegrand`, `coulsonPVSet`, `HasCauchyPV`: Coulson integrand
  `n - i x φ'_S(i x) / φ_S(i x)` and symmetric Cauchy principal value excising real poles.
- **Theorem 3.3**: `SignedDigraph.coulson_integral_formula` proving
  `HasCauchyPV S.imagEigs (coulsonIntegrand S) (π * S.energy)`.
- **Example 3.4**: `SignedDigraph.coulson_negCycle_four` evaluating
  `(1 / π) ∫ 4 / (x^4 + 1) dx = E(bfC_4) = 2 √2`.

## Source correspondence

- Section 3 (Theorem 3.3, Example 3.4) of `arXiv:1309.6266v1`.
-/

public section

open scoped Polynomial Real MeasureTheory

namespace Papers.arxiv_1309_6266

/-! ### 1. Coulson's Integral Formula (Theorem 3.3 and Example 3.4) -/

section CoulsonFirstFormula

/-- The Coulson integrand `n - i x φ'_S(i x) / φ_S(i x)` for a finite signed digraph `S`. -/
@[expose] noncomputable def coulsonIntegrand {V : Type*} [Fintype V] [DecidableEq V]
    (S : SignedDigraph V) (x : ℝ) : ℂ :=
  (Fintype.card V : ℂ) -
    (Complex.I * x * (S.charpoly.map (algebraMap ℝ ℂ)).derivative.eval (Complex.I * x)) /
      (S.charpoly.map (algebraMap ℝ ℂ)).eval (Complex.I * x)

theorem coulsonIntegrand_def {V : Type*} [Fintype V] [DecidableEq V]
    (S : SignedDigraph V) (x : ℝ) :
    coulsonIntegrand S x =
      (Fintype.card V : ℂ) -
        (Complex.I * x * (S.charpoly.map (algebraMap ℝ ℂ)).derivative.eval (Complex.I * x)) /
          (S.charpoly.map (algebraMap ℝ ℂ)).eval (Complex.I * x) := by rfl

/-- Real parts of purely imaginary eigenvalues `{ b ∈ ℝ | i b ∈ S.eigenvalues }`, i.e., the real
poles of `coulsonIntegrand S`. -/
@[expose] noncomputable def SignedDigraph.imagEigs {V : Type*} [Fintype V] [DecidableEq V]
    (S : SignedDigraph V) : Finset ℝ :=
  by classical exact ((S.eigenvalues.filter fun z : ℂ ↦ z.re = 0).map Complex.im).toFinset

/-- Symmetric truncated integration domain `[-R, R] \ ⋃_{b ∈ P} (b - ε, b + ε)` for Cauchy
principal values at finite real poles `P` and at `±∞`. -/
@[expose] def coulsonPVSet (P : Finset ℝ) (R ε : ℝ) : Set ℝ :=
  Set.Icc (-R) R \ ⋃ b ∈ P, Set.Ioo (b - ε) (b + ε)

theorem coulsonPVSet_def (P : Finset ℝ) (R ε : ℝ) :
    coulsonPVSet P R ε = Set.Icc (-R) R \ ⋃ b ∈ P, Set.Ioo (b - ε) (b + ε) := by rfl

/-- Symmetric Cauchy principal value
`lim_{R → ∞} lim_{ε → 0⁺} ∫_{coulsonPVSet P R ε} f(x) dx = L` (requiring local integrability on
`coulsonPVSet P R ε` for sufficiently large `R` and small `ε > 0`). -/
@[expose] def HasCauchyPV (P : Finset ℝ) (f : ℝ → ℂ) (L : ℂ) : Prop :=
  ∃ I : ℝ → ℂ,
    (∀ᶠ R : ℝ in Filter.atTop,
      (∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        MeasureTheory.IntegrableOn f (coulsonPVSet P R ε)) ∧
      Filter.Tendsto (fun ε : ℝ ↦ ∫ x in coulsonPVSet P R ε, f x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (I R))) ∧
    Filter.Tendsto I Filter.atTop (nhds L)

theorem hasCauchyPV_iff (P : Finset ℝ) (f : ℝ → ℂ) (L : ℂ) :
    HasCauchyPV P f L ↔
      ∃ I : ℝ → ℂ,
        (∀ᶠ R : ℝ in Filter.atTop,
          (∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
            MeasureTheory.IntegrableOn f (coulsonPVSet P R ε)) ∧
          Filter.Tendsto (fun ε : ℝ ↦ ∫ x in coulsonPVSet P R ε, f x)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (I R))) ∧
        Filter.Tendsto I Filter.atTop (nhds L) := by rfl

theorem mem_imagEigs_iff {V : Type*} [Fintype V] [DecidableEq V]
    (S : SignedDigraph V) (b : ℝ) :
    b ∈ S.imagEigs ↔ (Complex.I * b) ∈ S.eigenvalues := by
  classical
  simp only [SignedDigraph.imagEigs, Multiset.mem_toFinset, Multiset.mem_map, Multiset.mem_filter]
  constructor
  · rintro ⟨z, ⟨hz, hre⟩, rfl⟩
    have hz_eq : z = Complex.I * z.im := by
      apply Complex.ext <;> simp [hre]
    rwa [← hz_eq]
  · intro hb
    refine ⟨Complex.I * b, ⟨hb, by simp⟩, by simp⟩

private theorem neg_mem_imagEigs {V : Type*} [Fintype V] [DecidableEq V]
    (S : SignedDigraph V) {b : ℝ} (hb : b ∈ S.imagEigs) : -b ∈ S.imagEigs := by
  rw [mem_imagEigs_iff] at hb ⊢
  have hconj := charpoly_map_roots_conj S
  rw [SignedDigraph.eigenvalues_def] at hb ⊢
  have hm : starRingEnd ℂ (Complex.I * b) ∈
      (S.charpoly.map (algebraMap ℝ ℂ)).roots.map (starRingEnd ℂ) :=
    Multiset.mem_map.mpr ⟨Complex.I * b, hb, rfl⟩
  rw [hconj] at hm
  simpa only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, Complex.ofReal_neg,
    mul_neg] using hm

private theorem coulsonPVSet_neg_mem {V : Type*} [Fintype V] [DecidableEq V]
    (S : SignedDigraph V) (R ε x : ℝ) :
    -x ∈ coulsonPVSet S.imagEigs R ε ↔ x ∈ coulsonPVSet S.imagEigs R ε := by
  have hmem : (∃ b ∈ S.imagEigs, -x ∈ Set.Ioo (b - ε) (b + ε)) ↔
      (∃ b ∈ S.imagEigs, x ∈ Set.Ioo (b - ε) (b + ε)) := by
    constructor <;> rintro ⟨b, hb, hx1, hx2⟩
    · exact ⟨-b, neg_mem_imagEigs S hb, by linarith, by linarith⟩
    · exact ⟨-b, neg_mem_imagEigs S hb, by linarith, by linarith⟩
  simp only [coulsonPVSet, Set.mem_sdiff, Set.mem_Icc, Set.mem_iUnion, exists_prop]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩
  · exact ⟨⟨by linarith, by linarith⟩, fun h ↦ h3 (hmem.mpr h)⟩
  · exact ⟨⟨by linarith, by linarith⟩, fun h ↦ h3 (hmem.mp h)⟩

private theorem coulsonIntegrand_neg {V : Type*} [Fintype V] [DecidableEq V]
    (S : SignedDigraph V) (x : ℝ) :
    coulsonIntegrand S (-x) = starRingEnd ℂ (coulsonIntegrand S x) := by
  let pC := S.charpoly.map (algebraMap ℝ ℂ)
  have hcomp : pC.map (starRingEnd ℂ) = pC := by
    dsimp [pC]
    rw [Polynomial.map_map]
    congr 1; ext r; simp
  have hdcomp : pC.derivative.map (starRingEnd ℂ) = pC.derivative := by
    rw [← Polynomial.derivative_map, hcomp]
  have harg : Complex.I * (-x : ℝ) = starRingEnd ℂ (Complex.I * x) := by
    simp
  have hev1 : pC.eval (Complex.I * (-x : ℝ)) = starRingEnd ℂ (pC.eval (Complex.I * x)) := by
    rw [harg]
    conv_lhs => rw [← hcomp]
    exact Polynomial.eval_map_apply (starRingEnd ℂ) (Complex.I * x)
  have hev2 : pC.derivative.eval (Complex.I * (-x : ℝ)) =
      starRingEnd ℂ (pC.derivative.eval (Complex.I * x)) := by
    rw [harg]
    conv_lhs => rw [← hdcomp]
    exact Polynomial.eval_map_apply (starRingEnd ℂ) (Complex.I * x)
  dsimp [coulsonIntegrand]
  change (Fintype.card V : ℂ) -
      (Complex.I * (-x : ℝ) * pC.derivative.eval (Complex.I * (-x : ℝ))) /
        pC.eval (Complex.I * (-x : ℝ)) =
    starRingEnd ℂ ((Fintype.card V : ℂ) -
      (Complex.I * x * pC.derivative.eval (Complex.I * x)) / pC.eval (Complex.I * x))
  rw [hev1, hev2, harg]
  simp

private theorem setIntegral_im_eq_zero_of_symm {s : Set ℝ} {f : ℝ → ℂ}
    (hs : ∀ x : ℝ, -x ∈ s ↔ x ∈ s) (hf : ∀ x : ℝ, (f (-x)).im = -(f x).im) :
    ∫ x in s, (f x).im = 0 := by
  let g : ℝ → ℝ := fun x ↦ (f x).im
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' s = s := by ext x; exact hs x
  let e : MeasurableEmbedding (fun x : ℝ ↦ -x) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have hmap := e.setIntegral_map (μ := MeasureTheory.volume) g s
  rw [MeasureTheory.Measure.map_neg_eq_self (MeasureTheory.volume : MeasureTheory.Measure ℝ),
    hpre] at hmap
  have hflip : ∫ x in s, g (-x) = -∫ x in s, g x := by
    simp_rw [g, hf, MeasureTheory.integral_neg]
  linarith

private theorem coulson_eval_ne_zero_of_mem_pv {V : Type*} [Fintype V] [DecidableEq V]
    (S : SignedDigraph V) {R ε x : ℝ} (hε : 0 < ε) (hx : x ∈ coulsonPVSet S.imagEigs R ε) :
    (S.charpoly.map (algebraMap ℝ ℂ)).eval (Complex.I * x) ≠ 0 := by
  intro hev0
  have hp_ne : S.charpoly.map (algebraMap ℝ ℂ) ≠ 0 := by
    rw [SignedDigraph.charpoly_def]
    exact ((Matrix.charpoly_monic (S.adjMatrix ℝ)).map (algebraMap ℝ ℂ)).ne_zero
  have hmem : Complex.I * x ∈ S.eigenvalues := by
    rw [SignedDigraph.eigenvalues_def, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def]
    exact hev0
  have hxP : x ∈ S.imagEigs := (mem_imagEigs_iff S x).mpr hmem
  have hnot := (Set.mem_sdiff x).mp hx |>.2
  apply hnot
  exact Set.mem_biUnion hxP ⟨by linarith, by linarith⟩

private theorem coulsonIntegrand_eq_sum_of_mem_pv {V : Type*} [Fintype V] [DecidableEq V]
    (S : SignedDigraph V) {R ε x : ℝ} (hε : 0 < ε) (hx : x ∈ coulsonPVSet S.imagEigs R ε) :
    coulsonIntegrand S x = (S.eigenvalues.map fun z : ℂ ↦ z / (z - Complex.I * x)).sum := by
  let pC := S.charpoly.map (algebraMap ℝ ℂ)
  have hpC : pC.Monic := by
    dsimp [pC]
    rw [SignedDigraph.charpoly_def]
    exact (Matrix.charpoly_monic (S.adjMatrix ℝ)).map _
  have hdeg : pC.natDegree = Fintype.card V := by
    dsimp [pC]
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
      SignedDigraph.charpoly_def, Matrix.charpoly_natDegree_eq_dim]
  have hne := coulson_eval_ne_zero_of_mem_pv S hε hx
  have h := monic_coulson_rational_eq hpC hne
  rw [hdeg, ← mul_div_assoc] at h
  dsimp [coulsonIntegrand]
  rw [SignedDigraph.eigenvalues_def]
  exact h

private theorem coulsonTerm_re_eq_of_re_ne_zero {z : ℂ} (_hz : z.re ≠ 0) (x : ℝ) :
    (z / (z - Complex.I * x)).re =
      (|z.re| ^ 2 + z.im * (z.im - x)) / (|z.re| ^ 2 + (x - z.im) ^ 2) := by
  have hsq : Complex.normSq (z - Complex.I * x) = |z.re| ^ 2 + (x - z.im) ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, sub_zero, Complex.sub_im,
      Complex.mul_im, one_mul, zero_add, sq_abs]
    ring
  rw [Complex.div_re, hsq]
  simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, sub_zero, Complex.sub_im,
    Complex.mul_im, one_mul, zero_add, sq_abs]
  ring

private theorem coulsonTerm_re_hasDerivAt {z : ℂ} (hz : z.re ≠ 0) (x : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ |z.re| * Real.arctan ((t - z.im) / |z.re|) -
        (z.im / 2) * Real.log (|z.re| ^ 2 + (t - z.im) ^ 2))
      (z / (z - Complex.I * x)).re x := by
  have ha_pos : 0 < |z.re| := abs_pos.mpr hz
  have ha_ne : |z.re| ≠ 0 := ha_pos.ne'
  have hq_pos : 0 < |z.re| ^ 2 + (x - z.im) ^ 2 := by positivity
  have h1 : HasDerivAt (fun t : ℝ ↦ |z.re| * Real.arctan ((t - z.im) / |z.re|))
      (|z.re| * ((1 + ((x - z.im) / |z.re|) ^ 2)⁻¹ * (1 / |z.re|))) x :=
    ((Real.hasDerivAt_arctan' _).comp x (((hasDerivAt_id x).sub_const z.im).div_const
      |z.re|)).const_mul |z.re|
  have h2 : HasDerivAt (fun t : ℝ ↦ (z.im / 2) * Real.log (|z.re| ^ 2 + (t - z.im) ^ 2))
      ((z.im / 2) * ((|z.re| ^ 2 + (x - z.im) ^ 2)⁻¹ * (2 * (x - z.im)))) x := by
    have hp : HasDerivAt (fun t : ℝ ↦ |z.re| ^ 2 + (t - z.im) ^ 2) (2 * (x - z.im)) x := by
      have hsq : HasDerivAt (fun t : ℝ ↦ (t - z.im) ^ 2) (2 * (x - z.im) ^ 1 * 1) x :=
        ((hasDerivAt_id x).sub_const z.im).pow 2
      simpa using hsq.const_add (|z.re| ^ 2)
    exact ((Real.hasDerivAt_log hq_pos.ne').comp x hp).const_mul (z.im / 2)
  convert h1.sub h2 using 1
  rw [coulsonTerm_re_eq_of_re_ne_zero hz x]
  have hden : |z.re| ^ 2 + (x - z.im) ^ 2 ≠ 0 := hq_pos.ne'
  have hden1 : 1 + ((x - z.im) / |z.re|) ^ 2 ≠ 0 := by positivity
  field_simp [ha_ne, hden, hden1]
  ring

private theorem coulsonTerm_re_integrableOn_Icc {z : ℂ} (hz : z.re ≠ 0) (a b : ℝ) :
    MeasureTheory.IntegrableOn (fun x : ℝ ↦ (z / (z - Complex.I * x)).re) (Set.Icc a b) := by
  have hcont : Continuous fun x : ℝ ↦ (z / (z - Complex.I * x)).re := by
    simp_rw [coulsonTerm_re_eq_of_re_ne_zero hz]
    refine Continuous.div (by fun_prop) (by fun_prop) fun x ↦ by positivity
  exact hcont.continuousOn.integrableOn_Icc

private theorem coulsonTerm_re_abs_le {z : ℂ} (_hz : z.re ≠ 0) (x : ℝ) :
    |(z / (z - Complex.I * x)).re| ≤ ‖z‖ / |z.re| := by
  have h1 : |(z / (z - Complex.I * x)).re| ≤ ‖z / (z - Complex.I * x)‖ :=
    Complex.abs_re_le_norm _
  have h2 : |z.re| ≤ ‖z - Complex.I * x‖ := by
    have hre : |(z - Complex.I * x).re| = |z.re| := by simp
    rw [← hre]
    exact Complex.abs_re_le_norm _
  have hden_pos : 0 < |z.re| := abs_pos.mpr _hz
  rw [norm_div] at h1
  exact h1.trans (div_le_div_of_nonneg_left (norm_nonneg z) hden_pos h2)

private theorem pv_disjoint_holes (P : Finset ℝ) {R : ℝ}
    (hR : ∀ b ∈ P, |b| + 1 ≤ R) :
    ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 < ε ∧ ε < 1 ∧ (∀ b ∈ P, Set.Ioo (b - ε) (b + ε) ⊆ Set.Icc (-R) R) ∧
        (P : Set ℝ).PairwiseDisjoint (fun b ↦ Set.Ioo (b - ε) (b + ε)) := by
  classical
  let gaps := (P.product P).filter (fun p ↦ p.1 ≠ p.2) |>.image (fun p ↦ |p.1 - p.2| / 2)
  let δ : ℝ := if h : gaps.Nonempty then min 1 (gaps.min' h) else 1
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    split_ifs with h
    · refine lt_min zero_lt_one ?_
      rw [Finset.lt_min'_iff]
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨p, hp, rfl⟩
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      exact half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
    · exact zero_lt_one
  refine eventually_nhdsWithin_iff.mpr
    (Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun ε hε hε_pos ↦ ?_⟩)
  have hε_pos' : 0 < ε := hε_pos
  have hε_lt_δ : ε < δ := by
    rwa [Real.dist_eq, sub_zero, abs_of_pos hε_pos'] at hε
  have hε_lt1 : ε < 1 := by
    refine hε_lt_δ.trans_le ?_
    dsimp [δ]; split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  refine ⟨hε_pos', hε_lt1, fun b hb x hx ↦ ?_, fun b₁ hb₁ b₂ hb₂ hne ↦ ?_⟩
  · have hRb := hR b hb
    have hb1 : -R ≤ b - 1 := by linarith [neg_abs_le b]
    have hb2 : b + 1 ≤ R := by linarith [le_abs_self b]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · dsimp only [Function.onFun]
    rw [Set.disjoint_iff]
    intro x ⟨hx1, hx2⟩
    have hmem : |b₁ - b₂| / 2 ∈ gaps :=
      Finset.mem_image.mpr
        ⟨(b₁, b₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb₁, hb₂⟩, hne⟩, rfl⟩
    have hne_gaps : gaps.Nonempty := ⟨_, hmem⟩
    have hδ_le : δ ≤ |b₁ - b₂| / 2 := by
      dsimp [δ]
      rw [dite_eq_left_of_eq_true (eq_true hne_gaps)]
      exact (min_le_right _ _).trans (Finset.min'_le _ _ hmem)
    have hε_lt_gap : 2 * ε < |b₁ - b₂| := by linarith
    rcases le_or_gt b₁ b₂ with h12 | h21
    · rw [abs_of_nonpos (sub_nonpos.mpr h12)] at hε_lt_gap
      linarith [hx1.2, hx2.1]
    · rw [abs_of_pos (sub_pos.mpr h21)] at hε_lt_gap
      linarith [hx1.1, hx2.2]

private noncomputable def coulsonTermLimit (z : ℂ) (R : ℝ) : ℝ :=
  if _hz : z.re ≠ 0 then
    |z.re| * (Real.arctan ((R - z.im) / |z.re|) - Real.arctan ((-R - z.im) / |z.re|)) -
      (z.im / 2) * (Real.log (|z.re| ^ 2 + (R - z.im) ^ 2) -
        Real.log (|z.re| ^ 2 + (-R - z.im) ^ 2))
  else if _hz0 : z.im ≠ 0 then
    z.im * (Real.log (R + z.im) - Real.log (R - z.im))
  else 0

private theorem coulsonTermLimit_of_re_ne_zero {z : ℂ} (hz : z.re ≠ 0) (R : ℝ) :
    coulsonTermLimit z R =
      |z.re| * (Real.arctan ((R - z.im) / |z.re|) - Real.arctan ((-R - z.im) / |z.re|)) -
        (z.im / 2) * (Real.log (|z.re| ^ 2 + (R - z.im) ^ 2) -
          Real.log (|z.re| ^ 2 + (-R - z.im) ^ 2)) := by
  dsimp [coulsonTermLimit]
  simp [hz]

private theorem coulsonTermLimit_of_re_eq_zero {z : ℂ} (hz : z.re = 0) (hz0 : z.im ≠ 0) (R : ℝ) :
    coulsonTermLimit z R = z.im * (Real.log (R + z.im) - Real.log (R - z.im)) := by
  dsimp [coulsonTermLimit]
  simp [hz, hz0]

private theorem coulsonTermLimit_tendsto (z : ℂ) :
    Filter.Tendsto (coulsonTermLimit z) Filter.atTop (nhds (Real.pi * |z.re|)) := by
  by_cases hz : z.re ≠ 0
  · have hrew : ∀ᶠ R : ℝ in Filter.atTop,
        coulsonTermLimit z R =
          |z.re| * (Real.arctan ((R - z.im) / |z.re|) - Real.arctan ((-R - z.im) / |z.re|)) -
            (z.im / 2) * Real.log ((|z.re| ^ 2 + (R - z.im) ^ 2) /
              (|z.re| ^ 2 + (-R - z.im) ^ 2)) := by
      filter_upwards with R
      rw [coulsonTermLimit_of_re_ne_zero hz, Real.log_div (by positivity) (by positivity)]
    have ha_pos : 0 < |z.re| := abs_pos.mpr hz
    have ht1 : Filter.Tendsto (fun R : ℝ ↦ (R - z.im) / |z.re|) Filter.atTop Filter.atTop :=
      (Filter.tendsto_atTop_add_const_right _ (-z.im) Filter.tendsto_id).atTop_div_const ha_pos
    have ht2 : Filter.Tendsto (fun R : ℝ ↦ (-R - z.im) / |z.re|) Filter.atTop Filter.atBot :=
      (Filter.tendsto_atBot_add_const_right _ (-z.im)
        Filter.tendsto_neg_atTop_atBot).atBot_div_const ha_pos
    have hat1 : Filter.Tendsto (fun R : ℝ ↦ Real.arctan ((R - z.im) / |z.re|))
        Filter.atTop (nhds (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp ht1
    have hat2 : Filter.Tendsto (fun R : ℝ ↦ Real.arctan ((-R - z.im) / |z.re|))
        Filter.atTop (nhds (-(Real.pi / 2))) :=
      (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp ht2
    have hlog_rat : Filter.Tendsto
        (fun R : ℝ ↦ (|z.re| ^ 2 + (R - z.im) ^ 2) / (|z.re| ^ 2 + (-R - z.im) ^ 2))
        Filter.atTop (nhds 1) := by
      have hrew_r : ∀ᶠ R : ℝ in Filter.atTop,
          (|z.re| ^ 2 + (R - z.im) ^ 2) / (|z.re| ^ 2 + (-R - z.im) ^ 2) =
            ((|z.re| ^ 2 / R ^ 2) + (1 - z.im / R) ^ 2) /
              ((|z.re| ^ 2 / R ^ 2) + (-1 - z.im / R) ^ 2) := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
        have hR0 : R ≠ 0 := hR.ne'
        field_simp [hR0]
      have hlim_r : Filter.Tendsto
          (fun R : ℝ ↦ ((|z.re| ^ 2 / R ^ 2) + (1 - z.im / R) ^ 2) /
            ((|z.re| ^ 2 / R ^ 2) + (-1 - z.im / R) ^ 2)) Filter.atTop (nhds 1) := by
        have hsq : Filter.Tendsto (fun R : ℝ ↦ |z.re| ^ 2 / R ^ 2) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop (Filter.tendsto_pow_atTop (by norm_num))
        have hinv : Filter.Tendsto (fun R : ℝ ↦ z.im / R) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop Filter.tendsto_id
        have hnum := hsq.add (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).pow 2)
        have hden := hsq.add (((tendsto_const_nhds (x := (-1 : ℝ))).sub hinv).pow 2)
        have hdiv := hnum.div hden (by norm_num)
        rw [zero_add, zero_add, sub_zero, sub_zero, one_pow, neg_one_pow_two, div_one] at hdiv
        exact hdiv
      exact hlim_r.congr' (hrew_r.mono fun _ hx ↦ hx.symm)
    have hlog_lim : Filter.Tendsto
        (fun R : ℝ ↦ Real.log ((|z.re| ^ 2 + (R - z.im) ^ 2) /
          (|z.re| ^ 2 + (-R - z.im) ^ 2))) Filter.atTop (nhds 0) := by
      have hc := (Real.continuousAt_log one_ne_zero).tendsto.comp hlog_rat
      rw [Function.comp_def, Real.log_one] at hc
      exact hc
    have hfull := ((hat1.sub hat2).const_mul |z.re|).sub (hlog_lim.const_mul (z.im / 2))
    have hlim_eq : |z.re| * (Real.pi / 2 - -(Real.pi / 2)) - z.im / 2 * 0 = Real.pi * |z.re| := by
      ring
    rw [hlim_eq] at hfull
    exact hfull.congr' (hrew.mono fun _ hx ↦ hx.symm)
  · push Not at hz
    rw [hz, abs_zero, mul_zero]
    by_cases hz0 : z.im ≠ 0
    · have hrew : ∀ᶠ R : ℝ in Filter.atTop,
          coulsonTermLimit z R = z.im * Real.log ((R + z.im) / (R - z.im)) := by
        filter_upwards [Filter.eventually_gt_atTop (|z.im| + 1)] with R hR
        rw [coulsonTermLimit_of_re_eq_zero hz hz0]
        have hp1 : R + z.im ≠ 0 := by linarith [neg_abs_le z.im]
        have hp2 : R - z.im ≠ 0 := by linarith [le_abs_self z.im]
        rw [Real.log_div hp1 hp2]
      have hrat : Filter.Tendsto (fun R : ℝ ↦ (R + z.im) / (R - z.im)) Filter.atTop (nhds 1) := by
        have hrew2 : ∀ᶠ R : ℝ in Filter.atTop, (R + z.im) / (R - z.im) =
            (1 + z.im / R) / (1 - z.im / R) := by
          filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
          field_simp [hR.ne']
        have hinv : Filter.Tendsto (fun R : ℝ ↦ z.im / R) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop Filter.tendsto_id
        have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).div
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv) (by norm_num : (1 : ℝ) - 0 ≠ 0)
        rw [add_zero, sub_zero, div_one] at hlim
        exact hlim.congr' (hrew2.mono fun _ hx ↦ hx.symm)
      have hlog := ((Real.continuousAt_log one_ne_zero).tendsto.comp hrat).const_mul z.im
      have hlim : z.im * Real.log 1 = 0 := by simp
      rw [Function.comp_def] at hlog
      rw [hlim] at hlog
      exact hlog.congr' (hrew.mono fun _ hx ↦ hx.symm)
    · push Not at hz0
      have hrew : ∀ᶠ R : ℝ in Filter.atTop, coulsonTermLimit z R = 0 := by
        filter_upwards with R
        dsimp [coulsonTermLimit]
        simp [hz, hz0]
      exact tendsto_const_nhds.congr' (hrew.mono fun _ hx ↦ hx.symm)

private theorem coulsonTerm_pv_tendsto (P : Finset ℝ) (z : ℂ)
    (hz_mem : z.re = 0 → z.im ≠ 0 → z.im ∈ P) :
    ∀ᶠ R : ℝ in Filter.atTop,
      Filter.Tendsto (fun ε : ℝ ↦ ∫ x in coulsonPVSet P R ε, (z / (z - Complex.I * x)).re)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (coulsonTermLimit z R)) := by
  classical
  let M_P : ℝ := (∑ b ∈ P, |b|) + 1
  filter_upwards [Filter.eventually_ge_atTop (max M_P (|z.im| + 2))] with R hR
  have hR_P : ∀ b ∈ P, |b| + 1 ≤ R := fun b hb ↦ by
    have hle : |b| ≤ ∑ b' ∈ P, |b'| :=
      Finset.single_le_sum (fun b' _ ↦ abs_nonneg b') hb
    linarith [le_trans (le_max_left M_P _) hR]
  have hR_z : |z.im| + 2 ≤ R := le_trans (le_max_right M_P _) hR
  have hdisj := pv_disjoint_holes P hR_P
  by_cases hz : z.re ≠ 0
  · let B : ℝ := ‖z‖ / |z.re|
    have hint_Icc : MeasureTheory.IntegrableOn (fun x : ℝ ↦ (z / (z - Complex.I * x)).re)
        (Set.Icc (-R) R) := coulsonTerm_re_integrableOn_Icc hz (-R) R
    have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        ∫ x in coulsonPVSet P R ε, (z / (z - Complex.I * x)).re =
          (∫ x in (-R)..R, (z / (z - Complex.I * x)).re) -
            ∑ b ∈ P, ∫ x in Set.Ioo (b - ε) (b + ε), (z / (z - Complex.I * x)).re := by
      filter_upwards [hdisj] with ε ⟨_, _, hsub, hpd⟩
      have hU_sub : (⋃ b ∈ P, Set.Ioo (b - ε) (b + ε)) ⊆ Set.Icc (-R) R :=
        Set.iUnion₂_subset hsub
      have hU_meas : MeasurableSet (⋃ b ∈ P, Set.Ioo (b - ε) (b + ε)) :=
        MeasurableSet.biUnion P.countable_toSet fun _ _ ↦ measurableSet_Ioo
      rw [coulsonPVSet, MeasureTheory.setIntegral_sdiff hU_meas hint_Icc hU_sub,
        MeasureTheory.integral_biUnion_finset P (fun _ _ ↦ measurableSet_Ioo) hpd
          (fun b hb ↦ hint_Icc.mono_set (hsub b hb)),
        MeasureTheory.integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le (by linarith [abs_nonneg z.im])]
    have hsum_zero : Filter.Tendsto
        (fun ε : ℝ ↦ ∑ b ∈ P, ∫ x in Set.Ioo (b - ε) (b + ε), (z / (z - Complex.I * x)).re)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro η hη
      let C : ℝ := (P.card : ℝ) * (2 * B) + 1
      have hC_pos : 0 < C := by positivity
      refine ⟨min 1 (η / C), lt_min zero_lt_one (div_pos hη hC_pos), fun ε hε_pos hε ↦ ?_⟩
      rw [Real.dist_eq, sub_zero] at hε ⊢
      have hε0 : 0 < ε := hε_pos
      have hε_lt : ε < η / C := (abs_of_pos hε0 ▸ hε).trans_le (min_le_right _ _)
      have hnorm : ∀ b ∈ P,
          ‖∫ x in Set.Ioo (b - ε) (b + ε), (z / (z - Complex.I * x)).re‖ ≤ B * (2 * ε) := by
        intro b _
        have hIcc := coulsonTerm_re_integrableOn_Icc hz (b - ε) (b + ε)
        calc ‖∫ x in Set.Ioo (b - ε) (b + ε), (z / (z - Complex.I * x)).re‖
          _ ≤ ∫ x in Set.Ioo (b - ε) (b + ε), ‖(z / (z - Complex.I * x)).re‖ :=
              MeasureTheory.norm_integral_le_integral_norm _
          _ ≤ ∫ _ in Set.Ioo (b - ε) (b + ε), B := by
              refine MeasureTheory.setIntegral_mono_on ?_ ?_ measurableSet_Ioo fun x _ ↦ ?_
              · exact (hIcc.mono_set Set.Ioo_subset_Icc_self).norm
              · exact MeasureTheory.integrableOn_const (by simp)
              · exact coulsonTerm_re_abs_le hz x
          _ = B * (2 * ε) := by
              rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
                Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
              ring
      calc ‖∑ b ∈ P, ∫ x in Set.Ioo (b - ε) (b + ε), (z / (z - Complex.I * x)).re‖
        _ ≤ ∑ b ∈ P, ‖∫ x in Set.Ioo (b - ε) (b + ε), (z / (z - Complex.I * x)).re‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _ ∈ P, B * (2 * ε) := Finset.sum_le_sum hnorm
        _ = (P.card : ℝ) * (2 * B) * ε := by simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ < C * (η / C) := by
            have : (P.card : ℝ) * (2 * B) < C := by dsimp [C]; linarith
            nlinarith
        _ = η := by field_simp [hC_pos.ne']
    have hint_val : ∫ x in (-R)..R, (z / (z - Complex.I * x)).re = coulsonTermLimit z R := by
      let F : ℝ → ℝ := fun t ↦ |z.re| * Real.arctan ((t - z.im) / |z.re|) -
        (z.im / 2) * Real.log (|z.re| ^ 2 + (t - z.im) ^ 2)
      have hderiv : ∀ x ∈ Set.uIcc (-R) R, HasDerivAt F (z / (z - Complex.I * x)).re x :=
        fun x _ ↦ coulsonTerm_re_hasDerivAt hz x
      have hint_int : IntervalIntegrable (fun x : ℝ ↦ (z / (z - Complex.I * x)).re)
          MeasureTheory.volume (-R) R :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [abs_nonneg z.im])).mpr
          (hint_Icc.mono_set Set.Ioc_subset_Icc_self)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_int]
      dsimp [F]
      rw [coulsonTermLimit_of_re_ne_zero hz]
      ring
    have hev' : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        ∫ x in coulsonPVSet P R ε, (z / (z - Complex.I * x)).re =
          coulsonTermLimit z R -
            ∑ b ∈ P, ∫ x in Set.Ioo (b - ε) (b + ε), (z / (z - Complex.I * x)).re :=
      hev.mono fun ε hε ↦ by rw [hε, hint_val]
    have ht_eq := (tendsto_const_nhds (x := coulsonTermLimit z R)).sub hsum_zero
    rw [sub_zero] at ht_eq
    exact ht_eq.congr' (hev'.mono fun _ hx ↦ hx.symm)
  · push Not at hz
    by_cases hz0 : z.im = 0
    · have hz_zero : z = 0 := Complex.ext hz hz0
      have hconst : ∀ ε : ℝ,
          ∫ x in coulsonPVSet P R ε, (z / (z - Complex.I * x)).re = 0 := fun ε ↦ by
        simp [hz_zero]
      have hc : coulsonTermLimit z R = 0 := by dsimp [coulsonTermLimit]; simp [hz, hz0]
      rw [hc]
      exact tendsto_const_nhds.congr fun ε ↦ (hconst ε).symm
    · have hb₀_mem : z.im ∈ P := hz_mem hz hz0
      let b₀ : ℝ := z.im
      let P' : Finset ℝ := P.erase b₀
      have hrew_val : ∀ x : ℝ, x ≠ b₀ →
          (z / (z - Complex.I * x)).re = b₀ / (b₀ - x) := by
        intro x hne
        have hz_eq : z = Complex.I * b₀ := Complex.ext (by simpa using hz) (by simp [b₀])
        rw [hz_eq]
        have hsub : Complex.I * b₀ - Complex.I * x = Complex.I * ((b₀ - x : ℝ) : ℂ) := by
          push_cast; ring
        rw [hsub, mul_div_mul_left _ _ Complex.I_ne_zero, ← Complex.ofReal_div,
          Complex.ofReal_re]
      let gaps : Finset ℝ := P'.image fun b ↦ |b - b₀| / 2
      let d₀ : ℝ := if h : gaps.Nonempty then min (1 / 2) (gaps.min' h) else 1 / 2
      have hd₀_pos : 0 < d₀ := by
        dsimp [d₀]
        split_ifs with h
        · refine lt_min (by norm_num) ?_
          rw [Finset.lt_min'_iff]
          intro r hr
          rcases Finset.mem_image.mp hr with ⟨b, hb, rfl⟩
          exact half_pos (abs_pos.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hb)))
        · norm_num
      have hev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
          ∫ x in coulsonPVSet P R ε, (z / (z - Complex.I * x)).re =
            coulsonTermLimit z R -
              ∑ b ∈ P', ∫ x in Set.Ioo (b - ε) (b + ε), (z / (z - Complex.I * x)).re := by
        have hε_small : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε < d₀ :=
          eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr ⟨d₀, hd₀_pos,
            fun ε hε hpos ↦ by rwa [Real.dist_eq, sub_zero, abs_of_pos hpos] at hε⟩)
        filter_upwards [hdisj, hε_small] with ε ⟨_, _, hsub, hpd⟩ _hε_d₀
        let S0 : Set ℝ := Set.Icc (-R) R \ Set.Ioo (b₀ - ε) (b₀ + ε)
        have hS0_eq : S0 = Set.Icc (-R) (b₀ - ε) ∪ Set.Icc (b₀ + ε) R := by
          ext x
          simp only [S0, Set.mem_sdiff, Set.mem_Icc, Set.mem_Ioo, Set.mem_union]
          constructor
          · rintro ⟨⟨h1, h2⟩, hnot⟩
            by_cases hle : x ≤ b₀ - ε
            · exact Or.inl ⟨h1, hle⟩
            · push Not at hle
              exact Or.inr ⟨not_lt.mp fun hlt ↦ hnot ⟨hle, hlt⟩, h2⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨⟨h1, by linarith [le_abs_self b₀]⟩, fun ⟨h, _⟩ ↦ by linarith⟩
            · exact ⟨⟨by linarith [neg_abs_le b₀], h2⟩, fun ⟨_, h⟩ ↦ by linarith⟩
        have hdisj0 : Disjoint (Set.Icc (-R) (b₀ - ε)) (Set.Icc (b₀ + ε) R) :=
          Set.disjoint_left.mpr fun x h1 h2 ↦ by linarith [h1.2, h2.1]
        have hint_left : MeasureTheory.IntegrableOn
            (fun x : ℝ ↦ (z / (z - Complex.I * x)).re) (Set.Icc (-R) (b₀ - ε)) := by
          have hcont : ContinuousOn (fun x : ℝ ↦ b₀ / (b₀ - x)) (Set.Icc (-R) (b₀ - ε)) :=
            continuousOn_const.div (continuousOn_const.sub continuousOn_id)
              fun x hx ↦ by linarith [hx.2]
          refine hcont.integrableOn_Icc.congr_fun (fun x hx ↦ ?_) measurableSet_Icc
          exact (hrew_val x (by linarith [hx.2])).symm
        have hint_right : MeasureTheory.IntegrableOn
            (fun x : ℝ ↦ (z / (z - Complex.I * x)).re) (Set.Icc (b₀ + ε) R) := by
          have hcont : ContinuousOn (fun x : ℝ ↦ b₀ / (b₀ - x)) (Set.Icc (b₀ + ε) R) :=
            continuousOn_const.div (continuousOn_const.sub continuousOn_id)
              fun x hx ↦ by linarith [hx.1]
          refine hcont.integrableOn_Icc.congr_fun (fun x hx ↦ ?_) measurableSet_Icc
          exact (hrew_val x (by linarith [hx.1])).symm
        have hint_S0 : MeasureTheory.IntegrableOn
            (fun x : ℝ ↦ (z / (z - Complex.I * x)).re) S0 := by
          rw [hS0_eq]
          exact hint_left.union hint_right
        have hPV_eq : coulsonPVSet P R ε = S0 \ ⋃ b ∈ P', Set.Ioo (b - ε) (b + ε) := by
          ext x
          simp only [coulsonPVSet, S0, P', Set.mem_sdiff, Set.mem_iUnion, exists_prop,
            Finset.mem_erase]
          constructor
          · rintro ⟨hxI, hnot⟩
            refine ⟨⟨hxI, fun hb₀ ↦ hnot ⟨b₀, hb₀_mem, hb₀⟩⟩, ?_⟩
            rintro ⟨b, ⟨_, hb⟩, hxb⟩
            exact hnot ⟨b, hb, hxb⟩
          · rintro ⟨⟨hxI, hnot0⟩, hnot'⟩
            refine ⟨hxI, ?_⟩
            rintro ⟨b, hb, hxb⟩
            by_cases heq : b = b₀
            · subst heq; exact hnot0 hxb
            · exact hnot' ⟨b, ⟨heq, hb⟩, hxb⟩
        have hU'_sub : (⋃ b ∈ P', Set.Ioo (b - ε) (b + ε)) ⊆ S0 := by
          refine Set.iUnion₂_subset fun b hb x hx ↦ ⟨hsub b (Finset.erase_subset _ _ hb) hx, ?_⟩
          have hdisj_b := hpd (Finset.erase_subset _ _ hb) hb₀_mem (Finset.ne_of_mem_erase hb)
          exact Set.disjoint_left.mp hdisj_b hx
        have hU'_meas : MeasurableSet (⋃ b ∈ P', Set.Ioo (b - ε) (b + ε)) :=
          MeasurableSet.biUnion P'.countable_toSet fun _ _ ↦ measurableSet_Ioo
        have hpd' : (P' : Set ℝ).PairwiseDisjoint (fun b ↦ Set.Ioo (b - ε) (b + ε)) :=
          hpd.subset (Finset.coe_subset.mpr (Finset.erase_subset _ _))
        rw [hPV_eq, MeasureTheory.setIntegral_sdiff hU'_meas hint_S0 hU'_sub,
          MeasureTheory.integral_biUnion_finset P' (fun _ _ ↦ measurableSet_Ioo) hpd'
            (fun b hb ↦ hint_S0.mono_set
              ((Set.subset_iUnion₂_of_subset b hb (fun _ hx ↦ hx)).trans hU'_sub))]
        have hS0_int : ∫ x in S0, (z / (z - Complex.I * x)).re = coulsonTermLimit z R := by
          rw [hS0_eq, MeasureTheory.setIntegral_union hdisj0 measurableSet_Icc hint_left hint_right]
          have hI1 : ∫ x in Set.Icc (-R) (b₀ - ε), (z / (z - Complex.I * x)).re =
              ∫ x in (-R)..(b₀ - ε), b₀ / (b₀ - x) := by
            rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
              intervalIntegral.integral_of_le (by linarith [neg_abs_le b₀])]
            exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
              fun x hx ↦ hrew_val x (by linarith [hx.2])
          have hI2 : ∫ x in Set.Icc (b₀ + ε) R, (z / (z - Complex.I * x)).re =
              ∫ x in (b₀ + ε)..R, b₀ / (b₀ - x) := by
            rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
              intervalIntegral.integral_of_le (by linarith [le_abs_self b₀])]
            exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
              fun x hx ↦ hrew_val x (by linarith [hx.1])
          have hF_deriv1 : ∀ x ∈ Set.uIcc (-R) (b₀ - ε),
              HasDerivAt (fun t : ℝ ↦ -b₀ * Real.log (b₀ - t)) (b₀ / (b₀ - x)) x := by
            intro x hx
            rw [Set.uIcc_of_le (by linarith [neg_abs_le b₀])] at hx
            have hne : b₀ - x ≠ 0 := by linarith [hx.2]
            have hp : HasDerivAt (fun t : ℝ ↦ b₀ - t) (-1) x := by
              simpa using (hasDerivAt_id x).const_sub b₀
            have hlog : HasDerivAt (fun t : ℝ ↦ -(b₀ * Real.log (b₀ - t)))
                (-(b₀ * ((b₀ - x)⁻¹ * (-1)))) x :=
              (((Real.hasDerivAt_log hne).comp x hp).const_mul b₀).neg
            simpa only [neg_mul] using hlog.congr_deriv (by field_simp [hne])
          have hF_deriv2 : ∀ x ∈ Set.uIcc (b₀ + ε) R,
              HasDerivAt (fun t : ℝ ↦ -b₀ * Real.log (b₀ - t)) (b₀ / (b₀ - x)) x := by
            intro x hx
            rw [Set.uIcc_of_le (by linarith [le_abs_self b₀])] at hx
            have hne : b₀ - x ≠ 0 := by linarith [hx.1]
            have hp : HasDerivAt (fun t : ℝ ↦ b₀ - t) (-1) x := by
              simpa using (hasDerivAt_id x).const_sub b₀
            have hlog : HasDerivAt (fun t : ℝ ↦ -(b₀ * Real.log (b₀ - t)))
                (-(b₀ * ((b₀ - x)⁻¹ * (-1)))) x :=
              (((Real.hasDerivAt_log hne).comp x hp).const_mul b₀).neg
            simpa only [neg_mul] using hlog.congr_deriv (by field_simp [hne])
          have hint1 : IntervalIntegrable (fun x : ℝ ↦ b₀ / (b₀ - x))
              MeasureTheory.volume (-R) (b₀ - ε) := by
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [neg_abs_le b₀])]
            exact (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
              fun x hx h0 ↦ by
                have hsub : b₀ - x = 0 := h0
                linarith [hx.2]).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
          have hint2 : IntervalIntegrable (fun x : ℝ ↦ b₀ / (b₀ - x))
              MeasureTheory.volume (b₀ + ε) R := by
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [le_abs_self b₀])]
            exact (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
              fun x hx h0 ↦ by
                have hsub : b₀ - x = 0 := h0
                linarith [hx.1]).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
          rw [hI1, hI2, intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv1 hint1,
            intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv2 hint2]
          have hsub1 : b₀ - (b₀ - ε) = ε := by ring
          have hsub2 : b₀ - (b₀ + ε) = -ε := by ring
          have hsub3 : b₀ - (-R) = R + b₀ := by ring
          have hsub4 : b₀ - R = -(R - b₀) := by ring
          rw [hsub1, hsub2, hsub3, hsub4, Real.log_neg_eq_log ε, Real.log_neg_eq_log (R - b₀),
            coulsonTermLimit_of_re_eq_zero hz hz0]
          dsimp [b₀]
          ring
        rw [hS0_int]
      have hsum_zero : Filter.Tendsto
          (fun ε : ℝ ↦ ∑ b ∈ P', ∫ x in Set.Ioo (b - ε) (b + ε), (z / (z - Complex.I * x)).re)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        rw [Metric.tendsto_nhdsWithin_nhds]
        intro η hη
        let B : ℝ := |b₀| / d₀
        let C : ℝ := (P'.card : ℝ) * (2 * B) + 1
        have hC_pos : 0 < C := by positivity
        refine ⟨min d₀ (η / C), lt_min hd₀_pos (div_pos hη hC_pos), fun ε hε_pos hε ↦ ?_⟩
        rw [Real.dist_eq, sub_zero] at hε ⊢
        have hε0 : 0 < ε := hε_pos
        have hε_lt_d₀ : ε < d₀ := (abs_of_pos hε0 ▸ hε).trans_le (min_le_left _ _)
        have hε_lt : ε < η / C := (abs_of_pos hε0 ▸ hε).trans_le (min_le_right _ _)
        have hnorm : ∀ b ∈ P',
            ‖∫ x in Set.Ioo (b - ε) (b + ε), (z / (z - Complex.I * x)).re‖ ≤ B * (2 * ε) := by
          intro b hb
          have hmem_g : |b - b₀| / 2 ∈ gaps := Finset.mem_image.mpr ⟨b, hb, rfl⟩
          have hd₀_le : d₀ ≤ |b - b₀| / 2 := by
            dsimp [d₀]
            rw [dite_eq_left_of_eq_true (eq_true ⟨_, hmem_g⟩)]
            exact (min_le_right _ _).trans (Finset.min'_le _ _ hmem_g)
          have hbound : ∀ x ∈ Set.Ioo (b - ε) (b + ε), ‖(z / (z - Complex.I * x)).re‖ ≤ B := by
            intro x hx
            have hdist_x : d₀ ≤ |b₀ - x| := by
              have htri : |b - b₀| ≤ |b - x| + |b₀ - x| := by
                simpa [abs_sub_comm] using abs_sub_le b x b₀
              have hbx : |b - x| < ε := by
                rw [abs_sub_comm, abs_lt]; constructor <;> linarith [hx.1, hx.2]
              linarith
            have hne_x : x ≠ b₀ := fun h ↦ by
              rw [h, sub_self, abs_zero] at hdist_x; linarith
            rw [hrew_val x hne_x, Real.norm_eq_abs, abs_div]
            exact div_le_div_of_nonneg_left (abs_nonneg b₀) hd₀_pos hdist_x
          have hcont : ContinuousOn (fun x : ℝ ↦ b₀ / (b₀ - x)) (Set.Icc (b - ε) (b + ε)) :=
            continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun x hx ↦ by
              have htri : |b - b₀| ≤ |b - x| + |b₀ - x| := by
                simpa [abs_sub_comm] using abs_sub_le b x b₀
              have hbx : |b - x| ≤ ε := by
                rw [abs_sub_comm, abs_le]; constructor <;> linarith [hx.1, hx.2]
              intro h0
              have hb₀x : x = b₀ := by linarith
              rw [hb₀x] at hbx
              linarith
          have hint_Icc : MeasureTheory.IntegrableOn
              (fun x : ℝ ↦ (z / (z - Complex.I * x)).re) (Set.Icc (b - ε) (b + ε)) := by
            refine hcont.integrableOn_Icc.congr_fun (fun x hx ↦ ?_) measurableSet_Icc
            have htri : |b - b₀| ≤ |b - x| + |b₀ - x| := by
              simpa [abs_sub_comm] using abs_sub_le b x b₀
            have hbx : |b - x| ≤ ε := by
              rw [abs_sub_comm, abs_le]; constructor <;> linarith [hx.1, hx.2]
            have hne_x : x ≠ b₀ := fun h ↦ by
              rw [h] at hbx
              linarith
            exact (hrew_val x hne_x).symm
          calc ‖∫ x in Set.Ioo (b - ε) (b + ε), (z / (z - Complex.I * x)).re‖
            _ ≤ ∫ x in Set.Ioo (b - ε) (b + ε), ‖(z / (z - Complex.I * x)).re‖ :=
                MeasureTheory.norm_integral_le_integral_norm _
            _ ≤ ∫ _ in Set.Ioo (b - ε) (b + ε), B :=
                MeasureTheory.setIntegral_mono_on (hint_Icc.mono_set Set.Ioo_subset_Icc_self).norm
                  (MeasureTheory.integrableOn_const (by simp)) measurableSet_Ioo hbound
            _ = B * (2 * ε) := by
                rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
                  Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
                ring
        calc ‖∑ b ∈ P', ∫ x in Set.Ioo (b - ε) (b + ε), (z / (z - Complex.I * x)).re‖
          _ ≤ ∑ b ∈ P', ‖∫ x in Set.Ioo (b - ε) (b + ε), (z / (z - Complex.I * x)).re‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _ ∈ P', B * (2 * ε) := Finset.sum_le_sum hnorm
          _ = (P'.card : ℝ) * (2 * B) * ε := by simp [Finset.sum_const, nsmul_eq_mul]; ring
          _ < C * (η / C) := by
              have : (P'.card : ℝ) * (2 * B) < C := by dsimp [C]; linarith
              nlinarith
          _ = η := by field_simp [hC_pos.ne']
      have ht_eq := (tendsto_const_nhds (x := coulsonTermLimit z R)).sub hsum_zero
      rw [sub_zero] at ht_eq
      exact ht_eq.congr' (hev.mono fun _ hx ↦ hx.symm)

private theorem tendsto_multiset_sum {α : Type*} {l : Filter α} (m : Multiset ℂ)
    (f : ℂ → α → ℝ) (L : ℂ → ℝ) (hf : ∀ z ∈ m, Filter.Tendsto (f z) l (nhds (L z))) :
    Filter.Tendsto (fun x ↦ (m.map fun z ↦ f z x).sum) l (nhds (m.map L).sum) := by
  induction m using Multiset.induction with
  | empty => simpa using tendsto_const_nhds
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (hf a (Multiset.mem_cons_self a t)).add
      (ih fun z hz ↦ hf z (Multiset.mem_cons_of_mem hz))

private theorem multiset_const_mul_sum (c : ℝ) (m : Multiset ℂ) (f : ℂ → ℝ) :
    c * (m.map f).sum = (m.map fun z ↦ c * f z).sum := by
  induction m using Multiset.induction with
  | empty => simp
  | cons a t ih => simp only [Multiset.map_cons, Multiset.sum_cons, mul_add, ih]

namespace SignedDigraph

/-- For every `R : ℝ` and `ε > 0`, `coulsonIntegrand S` is Lebesgue integrable on
`coulsonPVSet S.imagEigs R ε`. -/
theorem integrableOn_coulsonIntegrand {V : Type*} [Fintype V] [DecidableEq V]
    (S : SignedDigraph V) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    MeasureTheory.IntegrableOn (coulsonIntegrand S) (coulsonPVSet S.imagEigs R ε) := by
  have hcpt : IsCompact (coulsonPVSet S.imagEigs R ε) :=
    isCompact_Icc.diff (isOpen_biUnion fun _ _ ↦ isOpen_Ioo)
  have hcont_c : ContinuousOn (coulsonIntegrand S) (coulsonPVSet S.imagEigs R ε) := by
    refine continuousOn_const.sub ?_
    refine ContinuousOn.div ?_ ?_ (fun x hx ↦ coulson_eval_ne_zero_of_mem_pv S hε hx)
    · exact (continuousOn_const.mul Complex.continuous_ofReal.continuousOn).mul
        (by fun_prop : Continuous fun x : ℝ ↦
          (S.charpoly.map (algebraMap ℝ ℂ)).derivative.eval (Complex.I * x)).continuousOn
    · exact (by fun_prop : Continuous fun x : ℝ ↦
        (S.charpoly.map (algebraMap ℝ ℂ)).eval (Complex.I * x)).continuousOn
  exact hcont_c.integrableOn_compact hcpt

/-- **Theorem 3.3 (Coulson's integral formula)**: for every finite signed digraph `S`,
`S.energy = (1 / π) p.v. ∫_{-∞}^{∞} (n - i x φ'_S(i x) / φ_S(i x)) dx`, formulated as the
symmetric Cauchy principal value `HasCauchyPV S.imagEigs (coulsonIntegrand S) (π * S.energy)`. -/
theorem coulson_integral_formula {V : Type*} [Fintype V] [DecidableEq V]
    (S : SignedDigraph V) :
    HasCauchyPV S.imagEigs (coulsonIntegrand S) ((Real.pi : ℂ) * S.energy) := by
  let I : ℝ → ℂ := fun R ↦ ((S.eigenvalues.map fun z ↦ coulsonTermLimit z R).sum : ℂ)
  refine ⟨I, ?_, ?_⟩
  · have h_each : ∀ z ∈ S.eigenvalues, ∀ᶠ R : ℝ in Filter.atTop,
        Filter.Tendsto (fun ε : ℝ ↦ ∫ x in coulsonPVSet S.imagEigs R ε,
            (z / (z - Complex.I * x)).re)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (coulsonTermLimit z R)) := by
      intro z _
      refine coulsonTerm_pv_tendsto S.imagEigs z fun hre _ ↦ ?_
      rw [mem_imagEigs_iff]
      have hz_eq : Complex.I * z.im = z := by apply Complex.ext <;> simp [hre]
      rwa [hz_eq]
    have h_all : ∀ᶠ R : ℝ in Filter.atTop, ∀ z ∈ S.eigenvalues,
        Filter.Tendsto (fun ε : ℝ ↦ ∫ x in coulsonPVSet S.imagEigs R ε,
            (z / (z - Complex.I * x)).re)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (coulsonTermLimit z R)) := by
      clear I
      have aux : ∀ m : Multiset ℂ,
          (∀ z ∈ m, ∀ᶠ R : ℝ in Filter.atTop,
            Filter.Tendsto (fun ε : ℝ ↦ ∫ x in coulsonPVSet S.imagEigs R ε,
                (z / (z - Complex.I * x)).re)
              (nhdsWithin 0 (Set.Ioi 0)) (nhds (coulsonTermLimit z R))) →
          ∀ᶠ R : ℝ in Filter.atTop, ∀ z ∈ m,
            Filter.Tendsto (fun ε : ℝ ↦ ∫ x in coulsonPVSet S.imagEigs R ε,
                (z / (z - Complex.I * x)).re)
              (nhdsWithin 0 (Set.Ioi 0)) (nhds (coulsonTermLimit z R)) := by
        intro m hm
        induction m using Multiset.induction with
        | empty => exact Filter.Eventually.of_forall fun _ _ hz ↦ (Multiset.notMem_zero _ hz).elim
        | cons a t ih =>
          have ha := hm a (Multiset.mem_cons_self a t)
          have ht := ih fun z hz ↦ hm z (Multiset.mem_cons_of_mem hz)
          filter_upwards [ha, ht] with R hRa hRt z hz
          rcases Multiset.mem_cons.mp hz with rfl | hzt
          · exact hRa
          · exact hRt z hzt
      exact aux S.eigenvalues h_each
    let M_P : ℝ := (∑ b ∈ S.imagEigs, |b|) + 1
    filter_upwards [h_all, Filter.eventually_ge_atTop M_P] with R hR_lim hR_P
    refine ⟨Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦
      S.integrableOn_coulsonIntegrand R hε, ?_⟩
    have hR_P' : ∀ b ∈ S.imagEigs, |b| + 1 ≤ R := fun b hb ↦ by
      have hle : |b| ≤ ∑ b' ∈ S.imagEigs, |b'| :=
        Finset.single_le_sum (fun b' _ ↦ abs_nonneg b') hb
      linarith
    have hdisj := pv_disjoint_holes S.imagEigs hR_P'
    have him_zero : ∀ ε : ℝ, ∫ x in coulsonPVSet S.imagEigs R ε,
        (coulsonIntegrand S x).im = 0 := fun ε ↦
      setIntegral_im_eq_zero_of_symm (coulsonPVSet_neg_mem S R ε)
        fun x ↦ by rw [coulsonIntegrand_neg]; simp
    have hrew_int : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
        ∫ x in coulsonPVSet S.imagEigs R ε, coulsonIntegrand S x =
          ((S.eigenvalues.map fun z ↦
              ∫ x in coulsonPVSet S.imagEigs R ε, (z / (z - Complex.I * x)).re).sum : ℂ) := by
      filter_upwards [hdisj] with ε hε
      have hε0 : 0 < ε := hε.1
      have hcpt : IsCompact (coulsonPVSet S.imagEigs R ε) :=
        isCompact_Icc.diff (isOpen_biUnion fun _ _ ↦ isOpen_Ioo)
      have hint_c : MeasureTheory.IntegrableOn (coulsonIntegrand S)
          (coulsonPVSet S.imagEigs R ε) := S.integrableOn_coulsonIntegrand R hε0
      have h_int_z : ∀ z ∈ S.eigenvalues,
          MeasureTheory.IntegrableOn (fun x : ℝ ↦ (z / (z - Complex.I * x)).re)
            (coulsonPVSet S.imagEigs R ε) := by
        intro z hz
        have hcont_z : ContinuousOn (fun x : ℝ ↦ (z / (z - Complex.I * x)).re)
            (coulsonPVSet S.imagEigs R ε) := by
          refine Complex.continuous_re.comp_continuousOn ?_
          refine continuousOn_const.div (continuousOn_const.sub
            (continuousOn_const.mul Complex.continuous_ofReal.continuousOn)) fun x hx h0 ↦ ?_
          have hzx : z = Complex.I * x := sub_eq_zero.mp h0
          have hmem_p : x ∈ S.imagEigs := by
            rw [mem_imagEigs_iff, ← hzx]
            exact hz
          exact hx.2 (Set.mem_biUnion hmem_p ⟨by linarith, by linarith⟩)
        exact hcont_z.integrableOn_compact hcpt
      have hre_sum : ∫ x in coulsonPVSet S.imagEigs R ε, (coulsonIntegrand S x).re =
          (S.eigenvalues.map fun z ↦
            ∫ x in coulsonPVSet S.imagEigs R ε, (z / (z - Complex.I * x)).re).sum := by
        have hcongr : ∫ x in coulsonPVSet S.imagEigs R ε, (coulsonIntegrand S x).re =
            ∫ x in coulsonPVSet S.imagEigs R ε,
              (S.eigenvalues.map fun z ↦ (z / (z - Complex.I * x)).re).sum := by
          refine MeasureTheory.setIntegral_congr_fun
            (isCompact_Icc.diff (isOpen_biUnion fun _ _ ↦ isOpen_Ioo)).measurableSet
            fun x hx ↦ ?_
          rw [coulsonIntegrand_eq_sum_of_mem_pv S hε0 hx]
          clear h_all h_each I hint_c
          induction S.eigenvalues using Multiset.induction with
          | empty => simp
          | cons a t ih => simp only [Multiset.map_cons, Multiset.sum_cons, Complex.add_re, ih]
        rw [hcongr]
        exact integral_multiset_sum h_int_z
      have hre_eq := (Complex.reCLM.integral_comp_comm hint_c).symm
      have him_eq := (Complex.imCLM.integral_comp_comm hint_c).symm
      apply Complex.ext
      · simpa [Complex.reCLM_apply] using hre_eq.trans hre_sum
      · simpa [Complex.imCLM_apply] using him_eq.trans (him_zero ε)
    have hsum_tend := tendsto_multiset_sum S.eigenvalues
      (fun z ε ↦ ∫ x in coulsonPVSet S.imagEigs R ε, (z / (z - Complex.I * x)).re)
      (fun z ↦ coulsonTermLimit z R) hR_lim
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hsum_tend).congr'
      (hrew_int.mono fun _ hx ↦ hx.symm)
  · have hsum := tendsto_multiset_sum S.eigenvalues coulsonTermLimit (fun z ↦ Real.pi * |z.re|)
      (fun z _ ↦ coulsonTermLimit_tendsto z)
    have hfin : (S.eigenvalues.map fun z ↦ Real.pi * |z.re|).sum = Real.pi * S.energy := by
      rw [energy_eq_sum_abs_re, multiset_const_mul_sum]
    rw [hfin] at hsum
    rw [← Complex.ofReal_mul]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp hsum

/-- **Example 3.4**: For `S = bfC_4`, `imagEigs = ∅`, the Coulson integrand is `4 / (x^4 + 1)`,
which is Lebesgue integrable on `ℝ` and satisfies `(1 / π) ∫ 4 / (x^4 + 1) dx = E(bfC_4) = 2 √2`. -/
theorem coulson_negCycle_four :
    (negCycle 4).imagEigs = ∅ ∧
    (∀ x : ℝ, coulsonIntegrand (negCycle 4) x = (4 : ℂ) / ((x : ℂ) ^ 4 + 1)) ∧
    MeasureTheory.Integrable (fun x : ℝ ↦ (4 : ℝ) / (x ^ 4 + 1)) ∧
    (Real.pi)⁻¹ * ∫ x : ℝ, (4 : ℝ) / (x ^ 4 + 1) = (negCycle 4).energy ∧
    (Real.pi)⁻¹ * ∫ x : ℝ, (4 : ℝ) / (x ^ 4 + 1) = 2 * Real.sqrt 2 := by
  have himag : (negCycle 4).imagEigs = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro b hb
    have hne_p : ((Polynomial.X ^ 4 + 1 : ℝ[X]).map (algebraMap ℝ ℂ)) ≠ 0 := by
      rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
        ← Polynomial.C_1]
      exact (Polynomial.monic_X_pow_add_C (1 : ℂ) (by decide : 4 ≠ 0)).ne_zero
    rw [mem_imagEigs_iff, eigenvalues_def, negCycle_charpoly (by decide),
      Polynomial.mem_roots hne_p, Polynomial.IsRoot.def, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one] at hb
    have hpow : (Complex.I * (b : ℂ)) ^ 4 = ((b ^ 4 : ℝ) : ℂ) := by
      rw [mul_pow, Complex.I_pow_four, one_mul]
      push_cast; rfl
    have hre := congrArg Complex.re hb
    rw [hpow] at hre
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.zero_re] at hre
    nlinarith [sq_nonneg (b ^ 2)]
  have hint_eq : ∀ x : ℝ, coulsonIntegrand (negCycle 4) x = (4 : ℂ) / ((x : ℂ) ^ 4 + 1) := by
    intro x
    have hchar := negCycle_charpoly (n := 4) (by decide)
    dsimp [coulsonIntegrand]
    rw [Fintype.card_fin, hchar]
    simp only [Nat.cast_ofNat, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one, Polynomial.derivative_add, Polynomial.derivative_pow,
      Polynomial.derivative_X, mul_one, Polynomial.derivative_one, add_zero,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_add, Polynomial.eval_one]
    have hpow4 : (Complex.I * (x : ℂ)) ^ 4 = (x : ℂ) ^ 4 := by
      rw [mul_pow, Complex.I_pow_four, one_mul]
    have hne : (x : ℂ) ^ 4 + 1 ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      norm_cast at hre
      nlinarith [sq_nonneg (x ^ 2)]
    have hpow3 : Complex.I * (x : ℂ) * (4 * (Complex.I * (x : ℂ)) ^ (4 - 1)) =
        4 * (x : ℂ) ^ 4 := by
      calc Complex.I * (x : ℂ) * (4 * (Complex.I * (x : ℂ)) ^ (4 - 1))
        _ = 4 * (Complex.I * (x : ℂ)) ^ 4 := by ring
        _ = 4 * (x : ℂ) ^ 4 := by rw [hpow4]
    rw [hpow4, hpow3]
    field_simp [hne]
    ring
  have hint : MeasureTheory.Integrable (fun x : ℝ ↦ (4 : ℝ) / (x ^ 4 + 1)) := by
    have hdom : MeasureTheory.Integrable (fun x : ℝ ↦ 8 * (1 + x ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul 8
    have haes : MeasureTheory.AEStronglyMeasurable (fun x : ℝ ↦ (4 : ℝ) / (x ^ 4 + 1))
        MeasureTheory.volume :=
      (Continuous.div continuous_const (by fun_prop) (fun x ↦ by positivity)).aestronglyMeasurable
    refine hdom.mono haes (Filter.Eventually.of_forall fun x ↦ ?_)
    have hpos1 : 0 < x ^ 4 + 1 := by positivity
    have hpos2 : 0 < 1 + x ^ 2 := by positivity
    have hle : 1 + x ^ 2 ≤ 2 * (x ^ 4 + 1) := by nlinarith [sq_nonneg (x ^ 2 - 1 / 2)]
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    calc (4 : ℝ) / (x ^ 4 + 1)
      _ = 8 / (2 * (x ^ 4 + 1)) := by field_simp [hpos1.ne']; ring
      _ ≤ 8 / (1 + x ^ 2) := by gcongr
      _ = 8 * (1 + x ^ 2)⁻¹ := by rw [div_eq_mul_inv]
  have hpv := coulson_integral_formula (negCycle 4)
  rw [himag] at hpv
  rcases hpv with ⟨I, hI_inner, hI_outer⟩
  have hev_I : ∀ᶠ R : ℝ in Filter.atTop,
      I R = ((∫ x in (-R)..R, (4 : ℝ) / (x ^ 4 + 1) : ℝ) : ℂ) := by
    filter_upwards [hI_inner, Filter.eventually_gt_atTop (0 : ℝ)] with R ⟨_, hR_tend⟩ hR0
    have hconst : ∀ ε : ℝ,
        ∫ x in coulsonPVSet ∅ R ε, coulsonIntegrand (negCycle 4) x =
          ((∫ x in (-R)..R, (4 : ℝ) / (x ^ 4 + 1) : ℝ) : ℂ) := by
      intro ε
      have hset : coulsonPVSet ∅ R ε = Set.Icc (-R) R := by simp [coulsonPVSet]
      rw [hset]
      have hcongr : ∫ x in Set.Icc (-R) R, coulsonIntegrand (negCycle 4) x =
          ∫ x in Set.Icc (-R) R, (((4 : ℝ) / (x ^ 4 + 1) : ℝ) : ℂ) := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
        rw [hint_eq x]; push_cast; rfl
      rw [hcongr, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith),
        ← intervalIntegral.integral_ofReal]
    exact tendsto_nhds_unique hR_tend (tendsto_const_nhds.congr fun ε ↦ (hconst ε).symm)
  have hlim1 : Filter.Tendsto (fun R : ℝ ↦ ((∫ x in (-R)..R, (4 : ℝ) / (x ^ 4 + 1) : ℝ) : ℂ))
      Filter.atTop (nhds ((Real.pi : ℂ) * (negCycle 4).energy)) :=
    hI_outer.congr' hev_I
  have hlim1_R : Filter.Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, (4 : ℝ) / (x ^ 4 + 1))
      Filter.atTop (nhds (Real.pi * (negCycle 4).energy)) := by
    have hre := Complex.continuous_re.continuousAt.tendsto.comp hlim1
    simpa [Function.comp_def] using hre
  have hlim2_R : Filter.Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, (4 : ℝ) / (x ^ 4 + 1))
      Filter.atTop (nhds (∫ x : ℝ, (4 : ℝ) / (x ^ 4 + 1))) :=
    MeasureTheory.intervalIntegral_tendsto_integral hint Filter.tendsto_neg_atTop_atBot
      Filter.tendsto_id
  have hint_eq_pi : ∫ x : ℝ, (4 : ℝ) / (x ^ 4 + 1) = Real.pi * (negCycle 4).energy :=
    tendsto_nhds_unique hlim2_R hlim1_R
  have hval : (Real.pi)⁻¹ * ∫ x : ℝ, (4 : ℝ) / (x ^ 4 + 1) = (negCycle 4).energy := by
    rw [hint_eq_pi, inv_mul_cancel_left₀ Real.pi_ne_zero]
  exact ⟨himag, hint_eq, hint, hval, hval.trans negCycle_four_energy⟩

end SignedDigraph

end CoulsonFirstFormula

end Papers.arxiv_1309_6266
