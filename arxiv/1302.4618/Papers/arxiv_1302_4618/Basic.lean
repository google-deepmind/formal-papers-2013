module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.InnerProductSpace.Frame

import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Phase Retrieval Foundations: Quotients, Intensity Operators, and Super-Analysis

Foundational definitions and algebraic/metric infrastructure for injectivity and stability of
phase retrieval (`arXiv:1302.4618`, Sections 1.1, 2.1, 2.2, and 3.1):

- Scalar phase subgroups `pmOneSubgroup`, `circleSubgroup`, and `realUnitsSubgroup` acting on
  finite-dimensional Euclidean spaces, together with quotient carriers `V / S`
  (`RealPhaseQuotient`, `ComplexPhaseQuotient`, `ComplexSignQuotient`, `ComplexRealRayQuotient`)
  and the quotient metric `d(x, y) = min ‖x - y‖ ‖x + y‖` on `RealPhaseQuotient M`.
- Quadratic intensity measurement maps `intensityMap`, `intensityQuotientReal`,
  `intensityQuotientComplex`, amplitude maps `sqrtIntensityMap`, `sqrtIntensityQuotientReal`,
  and squared inner-product measurements `sqInnerQuotient`.
- The complement property (`IsComplementProperty`) and full spark (`IsFullSpark`), with orthogonal
  complement characterizations.
- The realification linear isometry `realImagStack`, the real vector space `HermitianMat M` of
  `M × M` complex Hermitian matrices (`finrank = M ^ 2`), rank-one lifts `rankOneHermitian`, and
  the super-analysis operator `superAnalysisOp`.

## Main declarations

* `Papers.«arxiv-1302.4618».pmOneSubgroup`, `Papers.«arxiv-1302.4618».circleSubgroup`,
  `Papers.«arxiv-1302.4618».realUnitsSubgroup`.
* `Papers.«arxiv-1302.4618».RealPhaseQuotient`,
  `Papers.«arxiv-1302.4618».ComplexPhaseQuotient`,
  `Papers.«arxiv-1302.4618».ComplexSignQuotient`,
  `Papers.«arxiv-1302.4618».ComplexRealRayQuotient`,
  `Papers.«arxiv-1302.4618».normRealPhase`.
* `Papers.«arxiv-1302.4618».intensityMap`,
  `Papers.«arxiv-1302.4618».intensityQuotientReal`,
  `Papers.«arxiv-1302.4618».intensityQuotientComplex`,
  `Papers.«arxiv-1302.4618».sqrtIntensityMap`,
  `Papers.«arxiv-1302.4618».sqrtIntensityQuotientReal`,
  `Papers.«arxiv-1302.4618».sqInnerQuotient`.
* `Papers.«arxiv-1302.4618».IsComplementProperty`,
  `Papers.«arxiv-1302.4618».IsFullSpark`,
  `Papers.«arxiv-1302.4618».not_isComplementProperty_iff`.
* `Papers.«arxiv-1302.4618».realImagStack`,
  `Papers.«arxiv-1302.4618».HermitianMat`,
  `Papers.«arxiv-1302.4618».rankOneHermitian`,
  `Papers.«arxiv-1302.4618».finrank_hermitianMat`,
  `Papers.«arxiv-1302.4618».superAnalysisOp`,
  `Papers.«arxiv-1302.4618».superAnalysisOp_rankOneHermitian`,
  `Papers.«arxiv-1302.4618».analysisContinuousMap`.

## Source correspondence

* `stability_acha_2013_10_11_mixon.tex`:
  - Section 1.1 (`Notation`): quotient spaces `V / S` and intensity measurements `𝒜`.
  - Section 2.1 (`Definition 1`, complement property, full spark).
  - Section 2.2 (super-analysis operator `𝐀 : ℍ^{M×M} → ℝ^N`).
  - Section 3.1 (metric `d(x, y) = min {‖x - y‖, ‖x + y‖}` on `ℝ^M / {±1}` and `√𝒜`).
-/

public section

noncomputable section

open scoped InnerProductSpace RealInnerProductSpace Matrix

namespace Papers.arxiv_1302_4618

/-! ### Multiplicative Scalar Subgroups and Quotient Carriers `V / S` -/

section ScalarQuotients

/-- The multiplicative subgroup `{±1}` inside `𝕜ˣ`. -/
def pmOneSubgroup (𝕜 : Type*) [Field 𝕜] : Subgroup 𝕜ˣ where
  carrier := {u : 𝕜ˣ | (u : 𝕜) = 1 ∨ (u : 𝕜) = -1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Units.val_mul] at ha hb ⊢
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · left; simp [ha, hb]
    · right; simp [ha, hb]
    · right; simp [ha, hb]
    · left; simp [ha, hb]
  one_mem' := Or.inl rfl
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rcases ha with ha | ha
    · left
      have h : a = 1 := Units.ext ha
      simp [h]
    · right
      have h : a = -1 := Units.ext ha
      simp [h]

@[simp, grind =]
theorem mem_pmOneSubgroup_iff {𝕜 : Type*} [Field 𝕜] {u : 𝕜ˣ} :
    u ∈ pmOneSubgroup 𝕜 ↔ (u : 𝕜) = 1 ∨ (u : 𝕜) = -1 := by
  rfl

/-- The complex unit circle subgroup `𝕋 = {u ∈ ℂˣ | ‖u‖ = 1}`. -/
def circleSubgroup : Subgroup ℂˣ where
  carrier := {u : ℂˣ | ‖(u : ℂ)‖ = 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, norm_mul] at ha hb ⊢
    rw [ha, hb, mul_one]
  one_mem' := by simp
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    have hmul : ‖((a⁻¹ : ℂˣ) : ℂ)‖ * ‖(a : ℂ)‖ = 1 := by
      rw [← norm_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, norm_one]
    rw [ha, mul_one] at hmul
    exact hmul

@[simp, grind =]
theorem mem_circleSubgroup_iff {u : ℂˣ} : u ∈ circleSubgroup ↔ ‖(u : ℂ)‖ = 1 := by
  rfl

/-- The multiplicative subgroup `ℝ \ {0}` embedded in `ℂˣ`. -/
def realUnitsSubgroup : Subgroup ℂˣ where
  carrier := {u : ℂˣ | ∃ r : ℝ, r ≠ 0 ∧ (u : ℂ) = r}
  mul_mem' {a b} := by
    rintro ⟨r, hr, ha⟩ ⟨s, hs, hb⟩
    refine ⟨r * s, mul_ne_zero hr hs, ?_⟩
    push_cast
    simp [ha, hb]
  one_mem' := ⟨1, one_ne_zero, by simp⟩
  inv_mem' {a} := by
    rintro ⟨r, hr, ha⟩
    refine ⟨r⁻¹, inv_ne_zero hr, ?_⟩
    have hmul : ((a⁻¹ : ℂˣ) : ℂ) * (r : ℂ) = 1 := by
      rw [← ha]
      exact_mod_cast a.inv_mul
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    calc
      ((a⁻¹ : ℂˣ) : ℂ) = ((a⁻¹ : ℂˣ) : ℂ) * (r : ℂ) * (r : ℂ)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hrc, mul_one]
      _ = 1 * (r : ℂ)⁻¹ := by rw [hmul]
      _ = (r⁻¹ : ℝ) := by simp

@[simp, grind =]
theorem mem_realUnitsSubgroup_iff {u : ℂˣ} :
    u ∈ realUnitsSubgroup ↔ ∃ r : ℝ, r ≠ 0 ∧ (u : ℂ) = r := by
  rfl

/-- Quotient of `EuclideanSpace ℝ (Fin M)` modulo `{±1}`. -/
abbrev RealPhaseQuotient (M : ℕ) :=
  Quotient (MulAction.orbitRel (pmOneSubgroup ℝ) (EuclideanSpace ℝ (Fin M)))

/-- Quotient of `EuclideanSpace ℂ (Fin M)` modulo `𝕋`. -/
abbrev ComplexPhaseQuotient (M : ℕ) :=
  Quotient (MulAction.orbitRel circleSubgroup (EuclideanSpace ℂ (Fin M)))

/-- Quotient of `EuclideanSpace ℂ (Fin M)` modulo `{±1}`. -/
abbrev ComplexSignQuotient (M : ℕ) :=
  Quotient (MulAction.orbitRel (pmOneSubgroup ℂ) (EuclideanSpace ℂ (Fin M)))

/-- Quotient of `EuclideanSpace ℂ (Fin M)` modulo `ℝ \ {0}`. -/
abbrev ComplexRealRayQuotient (M : ℕ) :=
  Quotient (MulAction.orbitRel realUnitsSubgroup (EuclideanSpace ℂ (Fin M)))

/-- Canonical projection `ℝ^M → ℝ^M / {±1}`. -/
def mkRealPhase {M : ℕ} (x : EuclideanSpace ℝ (Fin M)) : RealPhaseQuotient M :=
  Quotient.mk'' x

/-- Definitional unfolding of `mkRealPhase`. -/
theorem mkRealPhase_def {M : ℕ} (x : EuclideanSpace ℝ (Fin M)) :
    mkRealPhase x = Quotient.mk'' x := by
  rfl

/-- Canonical projection `ℂ^M → ℂ^M / 𝕋`. -/
def mkComplexPhase {M : ℕ} (x : EuclideanSpace ℂ (Fin M)) : ComplexPhaseQuotient M :=
  Quotient.mk'' x

/-- Definitional unfolding of `mkComplexPhase`. -/
theorem mkComplexPhase_def {M : ℕ} (x : EuclideanSpace ℂ (Fin M)) :
    mkComplexPhase x = Quotient.mk'' x := by
  rfl

/-- Canonical projection `ℂ^M → ℂ^M / {±1}`. -/
def mkComplexSign {M : ℕ} (x : EuclideanSpace ℂ (Fin M)) : ComplexSignQuotient M :=
  Quotient.mk'' x

/-- Definitional unfolding of `mkComplexSign`. -/
theorem mkComplexSign_def {M : ℕ} (x : EuclideanSpace ℂ (Fin M)) :
    mkComplexSign x = Quotient.mk'' x := by
  rfl

/-- Canonical projection `ℂ^M → ℂ^M / (ℝ \ {0})`. -/
def mkComplexRealRay {M : ℕ} (x : EuclideanSpace ℂ (Fin M)) : ComplexRealRayQuotient M :=
  Quotient.mk'' x

/-- Definitional unfolding of `mkComplexRealRay`. -/
theorem mkComplexRealRay_def {M : ℕ} (x : EuclideanSpace ℂ (Fin M)) :
    mkComplexRealRay x = Quotient.mk'' x := by
  rfl

/-- Zero class in `ℝ^M / {±1}`. -/
instance instZeroRealPhaseQuotient {M : ℕ} : Zero (RealPhaseQuotient M) := ⟨mkRealPhase 0⟩

/-- Zero class in `ℂ^M / 𝕋`. -/
instance instZeroComplexPhaseQuotient {M : ℕ} : Zero (ComplexPhaseQuotient M) := ⟨mkComplexPhase 0⟩

/-- Zero class in `ℂ^M / {±1}`. -/
instance instZeroComplexSignQuotient {M : ℕ} : Zero (ComplexSignQuotient M) := ⟨mkComplexSign 0⟩

/-- Zero class in `ℂ^M / (ℝ \ {0})`. -/
instance instZeroComplexRealRayQuotient {M : ℕ} : Zero (ComplexRealRayQuotient M) :=
  ⟨mkComplexRealRay 0⟩

theorem zero_realPhaseQuotient_def (M : ℕ) :
    (0 : RealPhaseQuotient M) = mkRealPhase 0 := by
  rfl

theorem zero_complexPhaseQuotient_def (M : ℕ) :
    (0 : ComplexPhaseQuotient M) = mkComplexPhase 0 := by
  rfl

@[simp, grind =]
theorem mkRealPhase_eq_iff {M : ℕ} {x y : EuclideanSpace ℝ (Fin M)} :
    mkRealPhase x = mkRealPhase y ↔ x = y ∨ x = -y := by
  rw [mkRealPhase_def, mkRealPhase_def, Quotient.eq'', MulAction.orbitRel_apply]
  constructor
  · rintro ⟨⟨u, hu⟩, hyx⟩
    rcases mem_pmOneSubgroup_iff.mp hu with h1 | h1
    · left
      have h : u = 1 := Units.ext h1
      have h' : y = x := by simpa [h, Subgroup.smul_def] using hyx
      exact h'.symm
    · right
      have h : u = -1 := Units.ext h1
      have h' : (-1 : ℝ) • y = x := by simpa [h, Subgroup.smul_def, Units.smul_def] using hyx
      rw [← h']
      simp
  · rintro (rfl | rfl)
    · exact ⟨1, by simp⟩
    · refine ⟨⟨-1, mem_pmOneSubgroup_iff.mpr (Or.inr rfl)⟩, ?_⟩
      simp [Subgroup.smul_def, Units.smul_def]

@[simp, grind =]
theorem mkRealPhase_neg {M : ℕ} (x : EuclideanSpace ℝ (Fin M)) :
    mkRealPhase (-x) = mkRealPhase x :=
  mkRealPhase_eq_iff.mpr (Or.inr rfl)

@[simp, grind =]
theorem mkRealPhase_eq_zero_iff {M : ℕ} {x : EuclideanSpace ℝ (Fin M)} :
    mkRealPhase x = 0 ↔ x = 0 := by
  rw [zero_realPhaseQuotient_def, mkRealPhase_eq_iff, neg_zero, or_self]

@[simp, grind =]
theorem mkComplexPhase_eq_iff {M : ℕ} {x y : EuclideanSpace ℂ (Fin M)} :
    mkComplexPhase x = mkComplexPhase y ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ y = c • x := by
  rw [mkComplexPhase_def, mkComplexPhase_def, Quotient.eq'', MulAction.orbitRel_apply]
  constructor
  · rintro ⟨⟨u, hu⟩, hux⟩
    have hnorm : ‖((u⁻¹ : ℂˣ) : ℂ)‖ = 1 := mem_circleSubgroup_iff.mp (circleSubgroup.inv_mem hu)
    refine ⟨((u⁻¹ : ℂˣ) : ℂ), hnorm, ?_⟩
    have hsmul : (u : ℂ) • y = x := by simpa [Subgroup.smul_def, Units.smul_def] using hux
    calc
      y = ((u⁻¹ : ℂˣ) : ℂ) • ((u : ℂ) • y) := by
        rw [smul_smul]
        have : ((u⁻¹ : ℂˣ) : ℂ) * (u : ℂ) = 1 := by exact_mod_cast u.inv_mul
        rw [this, one_smul]
      _ = ((u⁻¹ : ℂˣ) : ℂ) • x := by rw [hsmul]
  · rintro ⟨c, hc, rfl⟩
    have hne : c ≠ 0 := by
      intro h0
      simp [h0] at hc
    refine ⟨⟨(Units.mk0 c hne)⁻¹, circleSubgroup.inv_mem (mem_circleSubgroup_iff.mpr hc)⟩, ?_⟩
    simp [Subgroup.smul_def, Units.smul_def, smul_smul, hne]

@[simp, grind =]
theorem mkComplexPhase_eq_zero_iff {M : ℕ} {x : EuclideanSpace ℂ (Fin M)} :
    mkComplexPhase x = 0 ↔ x = 0 := by
  rw [zero_complexPhaseQuotient_def, mkComplexPhase_eq_iff]
  constructor
  · rintro ⟨c, hc, h0⟩
    by_contra hx
    have hsm : c • x = 0 := h0.symm
    rcases smul_eq_zero.mp hsm with rfl | h
    · simp at hc
    · exact hx h
  · rintro rfl
    exact ⟨1, by simp, by simp⟩

@[simp, grind =]
theorem mkComplexSign_eq_iff {M : ℕ} {x y : EuclideanSpace ℂ (Fin M)} :
    mkComplexSign x = mkComplexSign y ↔ x = y ∨ x = -y := by
  rw [mkComplexSign_def, mkComplexSign_def, Quotient.eq'', MulAction.orbitRel_apply]
  constructor
  · rintro ⟨⟨u, hu⟩, hyx⟩
    rcases mem_pmOneSubgroup_iff.mp hu with h1 | h1
    · left
      have h : u = 1 := Units.ext h1
      have h' : y = x := by simpa [h, Subgroup.smul_def] using hyx
      exact h'.symm
    · right
      have h : u = -1 := Units.ext h1
      have h' : (-1 : ℂ) • y = x := by simpa [h, Subgroup.smul_def, Units.smul_def] using hyx
      rw [← h']
      simp
  · rintro (rfl | rfl)
    · exact ⟨1, by simp⟩
    · refine ⟨⟨-1, mem_pmOneSubgroup_iff.mpr (Or.inr rfl)⟩, ?_⟩
      simp [Subgroup.smul_def, Units.smul_def]

@[simp, grind =]
theorem mkComplexRealRay_eq_iff {M : ℕ} {x y : EuclideanSpace ℂ (Fin M)} :
    mkComplexRealRay x = mkComplexRealRay y ↔ ∃ r : ℝ, r ≠ 0 ∧ y = (r : ℂ) • x := by
  rw [mkComplexRealRay_def, mkComplexRealRay_def, Quotient.eq'', MulAction.orbitRel_apply]
  constructor
  · rintro ⟨⟨u, hu⟩, hyx⟩
    obtain ⟨r, hr, hu_eq⟩ := mem_realUnitsSubgroup_iff.mp hu
    refine ⟨r⁻¹, inv_ne_zero hr, ?_⟩
    have hsmul : (r : ℂ) • y = x := by
      simpa [Subgroup.smul_def, Units.smul_def, hu_eq] using hyx
    calc
      y = (r⁻¹ : ℂ) • ((r : ℂ) • y) := by
        rw [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr), one_smul]
      _ = ((r⁻¹ : ℝ) : ℂ) • x := by simp [hsmul]
  · rintro ⟨r, hr, rfl⟩
    have hne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    refine ⟨⟨(Units.mk0 (r : ℂ) hne)⁻¹,
      realUnitsSubgroup.inv_mem (mem_realUnitsSubgroup_iff.mpr ⟨r, hr, rfl⟩)⟩, ?_⟩
    simp only [Subgroup.smul_def, Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0]
    rw [smul_smul, inv_mul_cancel₀ hne, one_smul]

end ScalarQuotients

/-! ### Metric on `ℝ^M / {±1}` -/

section RealPhaseMetric

/-- Distance `d(x, y) = min {‖x - y‖, ‖x + y‖}` on `ℝ^M / {±1}`. -/
instance instDistRealPhaseQuotient {M : ℕ} : Dist (RealPhaseQuotient M) where
  dist := Quotient.lift₂ (fun x y : EuclideanSpace ℝ (Fin M) ↦ min ‖x - y‖ ‖x + y‖)
    fun x₁ y₁ x₂ y₂ hx hy ↦ by
      have hx' : mkRealPhase x₁ = mkRealPhase x₂ := Quotient.sound hx
      have hy' : mkRealPhase y₁ = mkRealPhase y₂ := Quotient.sound hy
      rw [mkRealPhase_eq_iff] at hx' hy'
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
      · rfl
      · rw [sub_neg_eq_add, show x₁ + -y₂ = x₁ - y₂ by abel, min_comm]
      · have h1 : ‖-x₂ - y₁‖ = ‖x₂ + y₁‖ := by
          rw [← norm_neg, show -(-x₂ - y₁) = x₂ + y₁ by abel]
        have h2 : ‖-x₂ + y₁‖ = ‖x₂ - y₁‖ := by
          rw [← norm_neg, show -(-x₂ + y₁) = x₂ - y₁ by abel]
        rw [h1, h2, min_comm]
      · have h1 : ‖-x₂ - -y₂‖ = ‖x₂ - y₂‖ := by
          rw [← norm_neg, show -(-x₂ - -y₂) = x₂ - y₂ by abel]
        have h2 : ‖-x₂ + -y₂‖ = ‖x₂ + y₂‖ := by
          rw [← norm_neg, show -(-x₂ + -y₂) = x₂ + y₂ by abel]
        rw [h1, h2]

@[simp, grind =]
theorem dist_mkRealPhase_eq {M : ℕ} (x y : EuclideanSpace ℝ (Fin M)) :
    dist (mkRealPhase x) (mkRealPhase y) = min ‖x - y‖ ‖x + y‖ := by
  rfl

/-- Metric space structure on `ℝ^M / {±1}` induced by `d(x, y) = min {‖x - y‖, ‖x + y‖}`. -/
instance instMetricSpaceRealPhaseQuotient {M : ℕ} : MetricSpace (RealPhaseQuotient M) where
  dist_self q := by
    induction q using Quotient.ind with
    | _ x =>
      change dist (mkRealPhase x) (mkRealPhase x) = 0
      simp
  dist_comm q r := by
    induction q using Quotient.ind with
    | _ x =>
      induction r using Quotient.ind with
      | _ y =>
        change dist (mkRealPhase x) (mkRealPhase y) = dist (mkRealPhase y) (mkRealPhase x)
        simp [norm_sub_rev, add_comm]
  dist_triangle q r s := by
    induction q using Quotient.ind with
    | _ x =>
      induction r using Quotient.ind with
      | _ y =>
        induction s using Quotient.ind with
        | _ z =>
          change dist (mkRealPhase x) (mkRealPhase z) ≤
            dist (mkRealPhase x) (mkRealPhase y) + dist (mkRealPhase y) (mkRealPhase z)
          simp only [dist_mkRealPhase_eq]
          have hmm : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
            calc ‖x - z‖ = ‖(x - y) + (y - z)‖ := by abel_nf
              _ ≤ ‖x - y‖ + ‖y - z‖ := norm_add_le _ _
          have hmp : ‖x + z‖ ≤ ‖x - y‖ + ‖y + z‖ := by
            calc ‖x + z‖ = ‖(x - y) + (y + z)‖ := by abel_nf
              _ ≤ ‖x - y‖ + ‖y + z‖ := norm_add_le _ _
          have hpm : ‖x + z‖ ≤ ‖x + y‖ + ‖y - z‖ := by
            calc ‖x + z‖ = ‖(x + y) - (y - z)‖ := by abel_nf
              _ ≤ ‖x + y‖ + ‖y - z‖ := norm_sub_le _ _
          have hpp : ‖x - z‖ ≤ ‖x + y‖ + ‖y + z‖ := by
            calc ‖x - z‖ = ‖(x + y) - (y + z)‖ := by abel_nf
              _ ≤ ‖x + y‖ + ‖y + z‖ := norm_sub_le _ _
          rcases min_cases ‖x - y‖ ‖x + y‖ with ⟨hxy, _⟩ | ⟨hxy, _⟩ <;>
            rcases min_cases ‖y - z‖ ‖y + z‖ with ⟨hyz, _⟩ | ⟨hyz, _⟩
          · rw [hxy, hyz]; exact (min_le_left _ _).trans hmm
          · rw [hxy, hyz]; exact (min_le_right _ _).trans hmp
          · rw [hxy, hyz]; exact (min_le_right _ _).trans hpm
          · rw [hxy, hyz]; exact (min_le_left _ _).trans hpp
  eq_of_dist_eq_zero {q r} h := by
    induction q using Quotient.ind with
    | _ x =>
      induction r using Quotient.ind with
      | _ y =>
        change dist (mkRealPhase x) (mkRealPhase y) = 0 at h
        rw [dist_mkRealPhase_eq] at h
        have h0 : ‖x - y‖ = 0 ∨ ‖x + y‖ = 0 := by
          rcases min_cases ‖x - y‖ ‖x + y‖ with ⟨hm, _⟩ | ⟨hm, _⟩
          · exact Or.inl (hm ▸ h)
          · exact Or.inr (hm ▸ h)
        change mkRealPhase x = mkRealPhase y
        rw [mkRealPhase_eq_iff]
        rcases h0 with h1 | h1
        · left
          exact sub_eq_zero.mp (norm_eq_zero.mp h1)
        · right
          exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp h1)

/-- The well-defined Euclidean norm on `ℝ^M / {±1}`. -/
def normRealPhase {M : ℕ} : RealPhaseQuotient M → ℝ :=
  Quotient.lift (fun x ↦ ‖x‖) fun _ _ h ↦ by
    have heq : mkRealPhase _ = mkRealPhase _ := Quotient.sound h
    rw [mkRealPhase_eq_iff] at heq
    rcases heq with rfl | rfl
    · rfl
    · simp

/-- Definitional unfolding of `normRealPhase`. -/
theorem normRealPhase_def {M : ℕ} :
    (normRealPhase (M := M)) = Quotient.lift (fun x ↦ ‖x‖) (fun _ _ h ↦ by
      have heq : mkRealPhase _ = mkRealPhase _ := Quotient.sound h
      rw [mkRealPhase_eq_iff] at heq
      rcases heq with rfl | rfl <;> simp) := by
  rfl

@[simp, grind =]
theorem normRealPhase_mk {M : ℕ} (x : EuclideanSpace ℝ (Fin M)) :
    normRealPhase (mkRealPhase x) = ‖x‖ := by
  rfl

@[simp, grind =]
theorem normRealPhase_zero {M : ℕ} : normRealPhase (0 : RealPhaseQuotient M) = 0 := by
  rw [zero_realPhaseQuotient_def, normRealPhase_mk, norm_zero]

theorem normRealPhase_nonneg {M : ℕ} (x : RealPhaseQuotient M) : 0 ≤ normRealPhase x := by
  induction x using Quotient.ind with
  | _ u => exact norm_nonneg u

theorem normRealPhase_eq_dist_zero {M : ℕ} (x : RealPhaseQuotient M) :
    normRealPhase x = dist x 0 := by
  induction x using Quotient.ind with
  | _ u =>
    change normRealPhase (mkRealPhase u) = dist (mkRealPhase u) (mkRealPhase 0)
    simp

@[simp, grind =]
theorem normRealPhase_pos_iff {M : ℕ} {x : RealPhaseQuotient M} :
    0 < normRealPhase x ↔ x ≠ 0 := by
  rw [normRealPhase_eq_dist_zero, dist_pos]

end RealPhaseMetric

/-! ### Intensity, Amplitude, and Squared Inner-Product Operators -/

section IntensityMaps

/-- Quadratic intensity measurement map `x ↦ (‖⟪φ_n, x⟫‖²)ₙ`. -/
def intensityMap {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    (Φ : Fin N → EuclideanSpace 𝕜 (Fin M)) (x : EuclideanSpace 𝕜 (Fin M)) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun n ↦ ‖⟪Φ n, x⟫_𝕜‖ ^ 2

/-- Definitional unfolding of `intensityMap`. -/
theorem intensityMap_def {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    (Φ : Fin N → EuclideanSpace 𝕜 (Fin M)) (x : EuclideanSpace 𝕜 (Fin M)) :
    intensityMap Φ x = WithLp.toLp 2 fun n ↦ ‖⟪Φ n, x⟫_𝕜‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem intensityMap_apply {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    (Φ : Fin N → EuclideanSpace 𝕜 (Fin M)) (x : EuclideanSpace 𝕜 (Fin M)) (n : Fin N) :
    intensityMap Φ x n = ‖⟪Φ n, x⟫_𝕜‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem intensityMap_zero {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    (Φ : Fin N → EuclideanSpace 𝕜 (Fin M)) :
    intensityMap Φ 0 = 0 := by
  ext n
  simp [intensityMap_def]

@[simp, grind =]
theorem intensityMap_neg {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    (Φ : Fin N → EuclideanSpace 𝕜 (Fin M)) (x : EuclideanSpace 𝕜 (Fin M)) :
    intensityMap Φ (-x) = intensityMap Φ x := by
  ext n
  simp [intensityMap_def]

theorem intensityMap_smul {𝕜 : Type*} [RCLike 𝕜] {M N : ℕ}
    (Φ : Fin N → EuclideanSpace 𝕜 (Fin M)) (c : 𝕜) (x : EuclideanSpace 𝕜 (Fin M)) :
    intensityMap Φ (c • x) = (‖c‖ ^ 2) • intensityMap Φ x := by
  ext n
  simp [intensityMap_def, inner_smul_right, mul_pow]

/-- Real intensity measurement map lifted to `ℝ^M / {±1}`. -/
def intensityQuotientReal {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) :
    RealPhaseQuotient M → EuclideanSpace ℝ (Fin N) :=
  Quotient.lift (intensityMap Φ) fun _ _ h ↦ by
    have heq : mkRealPhase _ = mkRealPhase _ := Quotient.sound h
    rw [mkRealPhase_eq_iff] at heq
    rcases heq with rfl | rfl
    · rfl
    · exact intensityMap_neg Φ _

/-- Definitional unfolding of `intensityQuotientReal`. -/
theorem intensityQuotientReal_def {M N : ℕ} (Φ : Fin N → EuclideanSpace ℝ (Fin M)) :
    intensityQuotientReal Φ = Quotient.lift (intensityMap Φ) (fun _ _ h ↦ by
      have heq : mkRealPhase _ = mkRealPhase _ := Quotient.sound h
      rw [mkRealPhase_eq_iff] at heq
      rcases heq with rfl | rfl
      · rfl
      · exact intensityMap_neg Φ _) := by
  rfl

@[simp, grind =]
theorem intensityQuotientReal_mk {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin M)) :
    intensityQuotientReal Φ (mkRealPhase x) = intensityMap Φ x := by
  rfl

@[simp, grind =]
theorem intensityQuotientReal_zero {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) :
    intensityQuotientReal Φ 0 = 0 := by
  rw [zero_realPhaseQuotient_def, intensityQuotientReal_mk, intensityMap_zero]

/-- Complex intensity measurement map lifted to `ℂ^M / 𝕋`. -/
def intensityQuotientComplex {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℂ (Fin M)) :
    ComplexPhaseQuotient M → EuclideanSpace ℝ (Fin N) :=
  Quotient.lift (intensityMap Φ) fun _ _ h ↦ by
    have heq : mkComplexPhase _ = mkComplexPhase _ := Quotient.sound h
    rw [mkComplexPhase_eq_iff] at heq
    obtain ⟨c, hc, rfl⟩ := heq
    rw [intensityMap_smul, hc, one_pow, one_smul]

/-- Definitional unfolding of `intensityQuotientComplex`. -/
theorem intensityQuotientComplex_def {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℂ (Fin M)) :
    intensityQuotientComplex Φ = Quotient.lift (intensityMap Φ) (fun _ _ h ↦ by
      have heq : mkComplexPhase _ = mkComplexPhase _ := Quotient.sound h
      rw [mkComplexPhase_eq_iff] at heq
      obtain ⟨c, hc, rfl⟩ := heq
      rw [intensityMap_smul, hc, one_pow, one_smul]) := by
  rfl

@[simp, grind =]
theorem intensityQuotientComplex_mk {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℂ (Fin M)) (x : EuclideanSpace ℂ (Fin M)) :
    intensityQuotientComplex Φ (mkComplexPhase x) = intensityMap Φ x := by
  rfl

@[simp, grind =]
theorem intensityQuotientComplex_zero {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℂ (Fin M)) :
    intensityQuotientComplex Φ 0 = 0 := by
  rw [zero_complexPhaseQuotient_def, intensityQuotientComplex_mk, intensityMap_zero]

/-- Entrywise amplitude measurement map `x ↦ (|⟪φ_n, x⟫|)ₙ` on `ℝ^M`. -/
def sqrtIntensityMap {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin M)) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun n ↦ |⟪Φ n, x⟫_ℝ|

/-- Definitional unfolding of `sqrtIntensityMap`. -/
theorem sqrtIntensityMap_def {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin M)) :
    sqrtIntensityMap Φ x = WithLp.toLp 2 fun n ↦ |⟪Φ n, x⟫_ℝ| := by
  rfl

@[simp, grind =]
theorem sqrtIntensityMap_apply {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin M)) (n : Fin N) :
    sqrtIntensityMap Φ x n = |⟪Φ n, x⟫_ℝ| := by
  rfl

@[simp, grind =]
theorem sqrtIntensityMap_zero {M N : ℕ} (Φ : Fin N → EuclideanSpace ℝ (Fin M)) :
    sqrtIntensityMap Φ 0 = 0 := by
  ext n
  simp [sqrtIntensityMap_def]

@[simp, grind =]
theorem sqrtIntensityMap_neg {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin M)) :
    sqrtIntensityMap Φ (-x) = sqrtIntensityMap Φ x := by
  ext n
  simp [sqrtIntensityMap_def]

/-- Entrywise amplitude measurement map lifted to `ℝ^M / {±1}`. -/
def sqrtIntensityQuotientReal {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) :
    RealPhaseQuotient M → EuclideanSpace ℝ (Fin N) :=
  Quotient.lift (sqrtIntensityMap Φ) fun _ _ h ↦ by
    have heq : mkRealPhase _ = mkRealPhase _ := Quotient.sound h
    rw [mkRealPhase_eq_iff] at heq
    rcases heq with rfl | rfl
    · rfl
    · exact sqrtIntensityMap_neg Φ _

/-- Definitional unfolding of `sqrtIntensityQuotientReal`. -/
theorem sqrtIntensityQuotientReal_def {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) :
    sqrtIntensityQuotientReal Φ = Quotient.lift (sqrtIntensityMap Φ) (fun _ _ h ↦ by
      have heq : mkRealPhase _ = mkRealPhase _ := Quotient.sound h
      rw [mkRealPhase_eq_iff] at heq
      rcases heq with rfl | rfl
      · rfl
      · exact sqrtIntensityMap_neg Φ _) := by
  rfl

@[simp, grind =]
theorem sqrtIntensityQuotientReal_mk {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin M)) :
    sqrtIntensityQuotientReal Φ (mkRealPhase x) = sqrtIntensityMap Φ x := by
  rfl

@[simp, grind =]
theorem sqrtIntensityQuotientReal_zero {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) :
    sqrtIntensityQuotientReal Φ 0 = 0 := by
  rw [zero_realPhaseQuotient_def, sqrtIntensityQuotientReal_mk, sqrtIntensityMap_zero]

/-- Squared inner-product map `ℬ(x)(n) = ⟪φ_n, x⟫²` lifted to `ℂ^M / {±1}`. -/
def sqInnerQuotient {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℂ (Fin M)) :
    ComplexSignQuotient M → EuclideanSpace ℂ (Fin N) :=
  Quotient.lift (fun x ↦ WithLp.toLp 2 fun n ↦ ⟪Φ n, x⟫_ℂ ^ 2) fun x y h ↦ by
    have heq : mkComplexSign x = mkComplexSign y := Quotient.sound h
    rw [mkComplexSign_eq_iff] at heq
    rcases heq with rfl | rfl
    · rfl
    · ext n
      simp

/-- Definitional unfolding of `sqInnerQuotient`. -/
theorem sqInnerQuotient_def {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℂ (Fin M)) :
    sqInnerQuotient Φ = Quotient.lift (fun x ↦ WithLp.toLp 2 fun n ↦ ⟪Φ n, x⟫_ℂ ^ 2)
      (fun x y h ↦ by
        have heq : mkComplexSign x = mkComplexSign y := Quotient.sound h
        rw [mkComplexSign_eq_iff] at heq
        rcases heq with rfl | rfl
        · rfl
        · ext n
          simp) := by
  rfl

@[simp, grind =]
theorem sqInnerQuotient_mk {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℂ (Fin M)) (x : EuclideanSpace ℂ (Fin M)) (n : Fin N) :
    sqInnerQuotient Φ (mkComplexSign x) n = ⟪Φ n, x⟫_ℂ ^ 2 := by
  rfl

/-- Continuous linear analysis operator `x ↦ (⟪φ_n, x⟫)ₙ` on `ℝ^M`. -/
def analysisContinuousMap {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) :
    EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (TauCeti.analysisMap ℝ Φ).toContinuousLinearMap

/-- Definitional unfolding of `analysisContinuousMap`. -/
theorem analysisContinuousMap_def {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) :
    analysisContinuousMap Φ = (TauCeti.analysisMap ℝ Φ).toContinuousLinearMap := by
  rfl

@[simp, grind =]
theorem analysisContinuousMap_apply {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin M)) (n : Fin N) :
    analysisContinuousMap Φ x n = ⟪Φ n, x⟫_ℝ := by
  simp [analysisContinuousMap_def]

theorem norm_sqrtIntensityMap_eq_norm_analysisContinuousMap {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin M)) :
    ‖sqrtIntensityMap Φ x‖ = ‖analysisContinuousMap Φ x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp [Real.norm_eq_abs]

end IntensityMaps

/-! ### Complement Property and Full Spark -/

section ComplementProperty

/-- A finite family `{φ_n}` satisfies the **complement property** over `𝕜` if for every
subset `S`, either `{φ_n}_{n ∈ S}` or `{φ_n}_{n ∈ Sᶜ}` spans the whole space. -/
def IsComplementProperty {𝕜 V ι : Type*} [DivisionRing 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [Fintype ι] [DecidableEq ι] (Φ : ι → V) : Prop :=
  ∀ S : Finset ι,
    Submodule.span 𝕜 (Φ '' (S : Set ι)) = ⊤ ∨
      Submodule.span 𝕜 (Φ '' ((Sᶜ : Finset ι) : Set ι)) = ⊤

theorem isComplementProperty_def {𝕜 V ι : Type*} [DivisionRing 𝕜] [AddCommGroup V]
    [Module 𝕜 V] [Fintype ι] [DecidableEq ι] (Φ : ι → V) :
    IsComplementProperty (𝕜 := 𝕜) Φ =
      ∀ S : Finset ι,
        Submodule.span 𝕜 (Φ '' (S : Set ι)) = ⊤ ∨
          Submodule.span 𝕜 (Φ '' ((Sᶜ : Finset ι) : Set ι)) = ⊤ := by
  rfl

/-- A finite family `{φ_n}` is **full spark** in dimension `M` if every `M`-element subfamily
spans the ambient space. -/
def IsFullSpark {𝕜 V ι : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (M : ℕ) (Φ : ι → V) : Prop :=
  ∀ S : Finset ι, S.card = M → Submodule.span 𝕜 (Φ '' (S : Set ι)) = ⊤

theorem isFullSpark_def {𝕜 V ι : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (M : ℕ) (Φ : ι → V) :
    IsFullSpark (𝕜 := 𝕜) M Φ =
      ∀ S : Finset ι, S.card = M → Submodule.span 𝕜 (Φ '' (S : Set ι)) = ⊤ := by
  rfl

private lemma span_image_eq_top_iff_forall_inner_zero {𝕜 : Type*} [RCLike 𝕜]
    {M : ℕ} {ι : Type*} (Φ : ι → EuclideanSpace 𝕜 (Fin M)) (S : Set ι) :
    Submodule.span 𝕜 (Φ '' S) = ⊤ ↔
      ∀ u : EuclideanSpace 𝕜 (Fin M), (∀ n ∈ S, ⟪Φ n, u⟫_𝕜 = 0) → u = 0 := by
  have hmem : ∀ u, u ∈ (Submodule.span 𝕜 (Φ '' S))ᗮ ↔ ∀ n ∈ S, ⟪Φ n, u⟫_𝕜 = 0 := by
    intro u
    rw [Submodule.mem_orthogonal]
    constructor
    · intro h n hn
      exact h (Φ n) (Submodule.subset_span ⟨n, hn, rfl⟩)
    · intro h v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨n, hn, rfl⟩
        exact h n hn
      · simp
      · intro x y _ _ hx hy
        rw [inner_add_left, hx, hy, add_zero]
      · intro a x _ hx
        rw [inner_smul_left, hx, mul_zero]
  constructor
  · intro hsp u hu
    have hu_orth : u ∈ (Submodule.span 𝕜 (Φ '' S))ᗮ := (hmem u).mpr hu
    rw [hsp, Submodule.top_orthogonal_eq_bot] at hu_orth
    exact (Submodule.mem_bot 𝕜).mp hu_orth
  · intro hzero
    have horth : (Submodule.span 𝕜 (Φ '' S))ᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro u hu
      exact hzero u ((hmem u).mp hu)
    calc
      Submodule.span 𝕜 (Φ '' S) = (Submodule.span 𝕜 (Φ '' S))ᗮᗮ :=
        (Submodule.orthogonal_orthogonal _).symm
      _ = (⊥ : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin M)))ᗮ := by rw [horth]
      _ = ⊤ := Submodule.bot_orthogonal_eq_top

/-- Orthogonal-complement failure characterization of `IsComplementProperty` in `𝕜^M`. -/
theorem not_isComplementProperty_iff {𝕜 : Type*} [RCLike 𝕜] {M : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (Φ : ι → EuclideanSpace 𝕜 (Fin M)) :
    ¬ IsComplementProperty (𝕜 := 𝕜) Φ ↔
      ∃ S : Finset ι, ∃ u : EuclideanSpace 𝕜 (Fin M), u ≠ 0 ∧
        ∃ v : EuclideanSpace 𝕜 (Fin M), v ≠ 0 ∧
          (∀ n ∈ S, ⟪Φ n, u⟫_𝕜 = 0) ∧ (∀ n ∈ Sᶜ, ⟪Φ n, v⟫_𝕜 = 0) := by
  simp only [IsComplementProperty, not_forall, not_or,
    span_image_eq_top_iff_forall_inner_zero, not_forall]
  constructor
  · rintro ⟨S, ⟨u, hu, hu0⟩, ⟨v, hv, hv0⟩⟩
    exact ⟨S, u, hu0, v, hv0, hu, hv⟩
  · rintro ⟨S, u, hu0, v, hv0, hu, hv⟩
    exact ⟨S, ⟨u, hu, hu0⟩, ⟨v, hv, hv0⟩⟩

end ComplementProperty

/-! ### Complex Realification, Hermitian Matrices, and Super-Analysis Operator -/

section HermitianAndSuperAnalysis

/-- Real linear isometric equivalence stacking the real and imaginary parts of `ℂ^M` into
`ℝ^{2M}`: the first `M` coordinates hold `Re(x_m)` and the last `M` coordinates hold `Im(x_m)`. -/
def realImagStack (M : ℕ) :
    EuclideanSpace ℂ (Fin M) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * M)) :=
  { toFun := fun x ↦ WithLp.toLp 2 fun k : Fin (2 * M) ↦
      if h : (k : ℕ) < M then (x ⟨k, h⟩).re else (x ⟨(k : ℕ) - M, by omega⟩).im
    invFun := fun y ↦ WithLp.toLp 2 fun m : Fin M ↦
      ⟨y ⟨m, by omega⟩, y ⟨M + m, by omega⟩⟩
    left_inv := fun x ↦ by
      ext m
      have hm : (m : ℕ) < M := m.isLt
      have hnot : ¬ (M + (m : ℕ) < M) := by omega
      simp [hm, hnot]
    right_inv := fun y ↦ by
      ext k
      by_cases hk : (k : ℕ) < M
      · simp [hk]
      · simp [hk, show M + ((k : ℕ) - M) = (k : ℕ) by omega]
    map_add' := fun x y ↦ by
      ext k
      by_cases hk : (k : ℕ) < M <;> simp [hk]
    map_smul' := fun c x ↦ by
      ext k
      by_cases hk : (k : ℕ) < M <;> simp [hk]
    norm_map' := fun x ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      change ∑ k : Fin (2 * M),
          ‖if h : (k : ℕ) < M then (x ⟨k, h⟩).re else (x ⟨(k : ℕ) - M, by omega⟩).im‖ ^ 2 =
        ∑ m : Fin M, ‖x m‖ ^ 2
      refine (Fintype.sum_equiv (finCongr (two_mul M)) _ (fun j : Fin (M + M) ↦
        ‖if h : (j : ℕ) < M then (x ⟨j, h⟩).re else (x ⟨(j : ℕ) - M, by omega⟩).im‖ ^ 2)
        (fun _ ↦ rfl)).trans ?_
      rw [Fin.sum_univ_add]
      simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.is_lt, dite_true,
        show ∀ m : Fin M, ¬ (M + (m : ℕ) < M) from fun m ↦ by omega, dite_false,
        Nat.add_sub_cancel_left, Fin.eta, Real.norm_eq_abs, sq_abs, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring }

@[simp, grind =]
theorem realImagStack_apply_castAdd {M : ℕ} (x : EuclideanSpace ℂ (Fin M)) (m : Fin M) :
    realImagStack M x (Fin.cast (two_mul M).symm (Fin.castAdd M m)) = (x m).re := by
  change (if h : (m : ℕ) < M then (x ⟨m, h⟩).re else _) = (x m).re
  simp [m.isLt]

@[simp, grind =]
theorem realImagStack_apply_natAdd {M : ℕ} (x : EuclideanSpace ℂ (Fin M)) (m : Fin M) :
    realImagStack M x (Fin.cast (two_mul M).symm (Fin.natAdd M m)) = (x m).im := by
  change (if h : M + (m : ℕ) < M then _ else (x ⟨M + (m : ℕ) - M, _⟩).im) = (x m).im
  have hnot : ¬ (M + (m : ℕ) < M) := by omega
  simp [hnot]

@[simp, grind =]
theorem realImagStack_symm_apply {M : ℕ} (y : EuclideanSpace ℝ (Fin (2 * M))) (m : Fin M) :
    (realImagStack M).symm y m =
      ⟨y (Fin.cast (two_mul M).symm (Fin.castAdd M m)),
       y (Fin.cast (two_mul M).symm (Fin.natAdd M m))⟩ := by
  rfl

theorem inner_realImagStack {M : ℕ} (x y : EuclideanSpace ℂ (Fin M)) :
    ⟪realImagStack M x, realImagStack M y⟫_ℝ = Complex.re ⟪x, y⟫_ℂ := by
  have hnorm : ∀ z : EuclideanSpace ℂ (Fin M), ‖realImagStack M z‖ ^ 2 = ‖z‖ ^ 2 := fun z ↦ by
    rw [(realImagStack M).norm_map]
  have h1 : 4 * ⟪realImagStack M x, realImagStack M y⟫_ℝ =
      ‖realImagStack M x + realImagStack M y‖ ^ 2 -
        ‖realImagStack M x - realImagStack M y‖ ^ 2 := by
    linarith [norm_add_sq_real (realImagStack M x) (realImagStack M y),
      norm_sub_sq_real (realImagStack M x) (realImagStack M y)]
  have h2 := hnorm (x + y)
  have h3 := hnorm (x - y)
  rw [map_add] at h2
  rw [map_sub] at h3
  have hc : 4 * Complex.re ⟪x, y⟫_ℂ = ‖x + y‖ ^ 2 - ‖x - y‖ ^ 2 := by
    have ha := @norm_add_sq ℂ _ _ _ _ x y
    have hs := @norm_sub_sq ℂ _ _ _ _ x y
    rw [RCLike.re_to_complex] at ha hs
    linarith
  linarith

/-- The real vector space `ℍ^{M×M}` of `M × M` complex Hermitian matrices. -/
abbrev HermitianMat (M : ℕ) :=
  selfAdjoint.submodule ℝ (Matrix (Fin M) (Fin M) ℂ)

/-- Rank-one Hermitian outer product `u u*` associated with `u ∈ ℂ^M`. -/
def rankOneHermitian {M : ℕ} (u : EuclideanSpace ℂ (Fin M)) : HermitianMat M :=
  ⟨Matrix.of fun i j ↦ u i * star (u j), by
    change (Matrix.of fun i j ↦ u i * star (u j)) ∈ selfAdjoint (Matrix (Fin M) (Fin M) ℂ)
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
    ext i j
    simp [mul_comm]⟩

/-- Definitional unfolding of `rankOneHermitian`. -/
theorem rankOneHermitian_def {M : ℕ} (u : EuclideanSpace ℂ (Fin M)) :
    (rankOneHermitian u : Matrix (Fin M) (Fin M) ℂ) = Matrix.of fun i j ↦ u i * star (u j) := by
  rfl

@[simp, grind =]
theorem coe_rankOneHermitian {M : ℕ} (u : EuclideanSpace ℂ (Fin M)) (i j : Fin M) :
    (rankOneHermitian u : Matrix (Fin M) (Fin M) ℂ) i j = u i * star (u j) := by
  rfl

private def hermitianDiagUpperEquiv (M : ℕ) :
    HermitianMat M ≃ₗ[ℝ] (Fin M → ℝ) × ({p : Fin M × Fin M // p.1 < p.2} → ℂ) where
  toFun H :=
    (fun i ↦ ((H : Matrix (Fin M) (Fin M) ℂ) i i).re,
     fun p ↦ (H : Matrix (Fin M) (Fin M) ℂ) p.1.1 p.1.2)
  invFun du :=
    ⟨Matrix.of fun i j ↦
        if h : i = j then (du.1 i : ℂ)
        else if hlt : i < j then du.2 ⟨(i, j), hlt⟩
        else star (du.2 ⟨(j, i), lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm h)⟩), by
      change _ ∈ selfAdjoint (Matrix (Fin M) (Fin M) ℂ)
      rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
      ext i j
      by_cases h : i = j
      · subst h
        simp
      · by_cases hlt : i < j
        · have hne : j ≠ i := Ne.symm h
          have hnot : ¬ j < i := lt_asymm hlt
          simp [h, hlt, hne, hnot]
        · have hji : j < i := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm h)
          have hne : j ≠ i := Ne.symm h
          simp [h, hlt, hne, hji]⟩
  left_inv H := by
    ext i j
    have hH : (H : Matrix (Fin M) (Fin M) ℂ).IsHermitian :=
      Matrix.isHermitian_iff_isSelfAdjoint.mpr H.2
    by_cases h : i = j
    · subst h
      have him : ((H : Matrix (Fin M) (Fin M) ℂ) i i).im = 0 := by
        have hdiag := congr_fun (congr_fun hH.eq i) i
        simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.ext_iff,
          Complex.conj_im] at hdiag
        linarith
      simp [Complex.ext_iff, him]
    · by_cases hlt : i < j
      · simp [h, hlt]
      · simpa [h, hlt] using congr_fun (congr_fun hH.eq i) j
  right_inv du := by
    ext i
    · simp
    · simp [i.2.ne, i.2]
  map_add' H₁ H₂ := by
    ext i <;> simp
  map_smul' c H := by
    ext i <;> simp

private lemma card_lt_pairs_mul_two_add (M : ℕ) :
    M + 2 * Fintype.card {p : Fin M × Fin M // p.1 < p.2} = M ^ 2 := by
  have hsplit : Fintype.card (Fin M × Fin M) =
      Fintype.card {p : Fin M × Fin M // p.1 = p.2} +
        Fintype.card {p : Fin M × Fin M // p.1 ≠ p.2} := by
    classical
    simpa [Fintype.card_sum] using
      (Fintype.card_congr (Equiv.sumCompl (fun p : Fin M × Fin M ↦ p.1 = p.2))).symm
  have heq_card : Fintype.card {p : Fin M × Fin M // p.1 = p.2} = M := by
    refine (Fintype.card_congr ?_).trans (Fintype.card_fin M)
    exact ⟨fun p ↦ p.1.1, fun i ↦ ⟨(i, i), rfl⟩, fun p ↦ Subtype.ext (Prod.ext rfl p.2),
      fun _ ↦ rfl⟩
  have hne_split : Fintype.card {p : Fin M × Fin M // p.1 ≠ p.2} =
      Fintype.card {p : Fin M × Fin M // p.1 < p.2} +
        Fintype.card {p : Fin M × Fin M // p.2 < p.1} := by
    classical
    let e : {p : Fin M × Fin M // p.1 ≠ p.2} ≃
        {p : Fin M × Fin M // p.1 < p.2} ⊕ {p : Fin M × Fin M // p.2 < p.1} :=
      { toFun := fun p ↦ if h : p.1.1 < p.1.2 then Sum.inl ⟨p.1, h⟩
          else Sum.inr ⟨p.1, lt_of_le_of_ne (le_of_not_gt h) (Ne.symm p.2)⟩
        invFun := fun s ↦ match s with
          | Sum.inl p => ⟨p.1, ne_of_lt p.2⟩
          | Sum.inr p => ⟨p.1, ne_of_gt p.2⟩
        left_inv := fun p ↦ by
          by_cases h : p.1.1 < p.1.2 <;> simp [h]
        right_inv := fun s ↦ by
          rcases s with p | p
          · simp [p.2]
          · simp [lt_asymm p.2] }
    simpa using Fintype.card_congr e
  have hswap : Fintype.card {p : Fin M × Fin M // p.2 < p.1} =
      Fintype.card {p : Fin M × Fin M // p.1 < p.2} := by
    refine Fintype.card_congr ?_
    exact ⟨fun p ↦ ⟨p.1.swap, p.2⟩, fun p ↦ ⟨p.1.swap, p.2⟩,
      fun p ↦ Subtype.ext (Prod.swap_swap p.1), fun p ↦ Subtype.ext (Prod.swap_swap p.1)⟩
  have hprod : Fintype.card (Fin M × Fin M) = M ^ 2 := by
    simp [Fintype.card_prod, sq]
  linarith

/-- The real dimension of the space `ℍ^{M×M}` of `M × M` complex Hermitian matrices is `M²`. -/
theorem finrank_hermitianMat (M : ℕ) : Module.finrank ℝ (HermitianMat M) = M ^ 2 := by
  have hfin : Module.finrank ℝ (HermitianMat M) =
      Module.finrank ℝ ((Fin M → ℝ) × ({p : Fin M × Fin M // p.1 < p.2} → ℂ)) :=
    (hermitianDiagUpperEquiv M).finrank_eq
  rw [hfin, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_pi_fintype,
    Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_comm _ 2]
  exact card_lt_pairs_mul_two_add M

/-- The super-analysis linear operator `𝐀 : ℍ^{M×M} → ℝ^N` defined by
`(𝐀 H)(n) = ⟨H, φ_n φ_n^*⟩_HS = Re (φ_n^* H φ_n)`. -/
def superAnalysisOp {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℂ (Fin M)) :
    HermitianMat M →ₗ[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun H := WithLp.toLp 2 fun n ↦
    Complex.re (star (Φ n).ofLp ⬝ᵥ ((H : Matrix (Fin M) (Fin M) ℂ) *ᵥ (Φ n).ofLp))
  map_add' H₁ H₂ := by
    ext n
    simp [Matrix.add_mulVec, dotProduct_add]
  map_smul' c H := by
    ext n
    simp [Matrix.smul_mulVec, dotProduct_smul]

/-- Definitional unfolding of `superAnalysisOp`. -/
theorem superAnalysisOp_def {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℂ (Fin M)) (H : HermitianMat M) :
    superAnalysisOp Φ H = WithLp.toLp 2 fun n ↦
      Complex.re (star (Φ n).ofLp ⬝ᵥ ((H : Matrix (Fin M) (Fin M) ℂ) *ᵥ (Φ n).ofLp)) := by
  rfl

@[simp, grind =]
theorem superAnalysisOp_apply {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℂ (Fin M)) (H : HermitianMat M) (n : Fin N) :
    superAnalysisOp Φ H n =
      Complex.re (star (Φ n).ofLp ⬝ᵥ ((H : Matrix (Fin M) (Fin M) ℂ) *ᵥ (Φ n).ofLp)) := by
  rfl

/-- Lifting `x` to `x x*` linearizes intensity measurements: `𝐀 (x x*) = 𝒜(x)`. -/
@[simp, grind =]
theorem superAnalysisOp_rankOneHermitian {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℂ (Fin M)) (x : EuclideanSpace ℂ (Fin M)) :
    superAnalysisOp Φ (rankOneHermitian x) = intensityMap Φ x := by
  ext n
  rw [superAnalysisOp_apply, intensityMap_apply]
  have hmul : star (Φ n).ofLp ⬝ᵥ
      ((rankOneHermitian x : Matrix (Fin M) (Fin M) ℂ) *ᵥ (Φ n).ofLp) =
      (⟪Φ n, x⟫_ℂ) * star (⟪Φ n, x⟫_ℂ) := by
    simp only [dotProduct, Matrix.mulVec, coe_rankOneHermitian,
      EuclideanSpace.inner_eq_star_dotProduct]
    calc
      ∑ i, star (Φ n i) * ∑ j, (x i * star (x j)) * Φ n j
        = ∑ i, ∑ j, (x i * star (Φ n i)) * (star (x j) * Φ n j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = (∑ i, x i * star (Φ n i)) * ∑ j, star (x j) * Φ n j := by
          rw [Finset.sum_mul_sum]
      _ = (x.ofLp ⬝ᵥ star (Φ n).ofLp) * star (x.ofLp ⬝ᵥ star (Φ n).ofLp) := by
          simp [dotProduct, star_sum, mul_comm]
  rw [hmul, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem superAnalysisOp_rankOneHermitian_sub {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℂ (Fin M)) (x y : EuclideanSpace ℂ (Fin M)) :
    superAnalysisOp Φ (rankOneHermitian x - rankOneHermitian y) =
      intensityMap Φ x - intensityMap Φ y := by
  rw [map_sub, superAnalysisOp_rankOneHermitian, superAnalysisOp_rankOneHermitian]

end HermitianAndSuperAnalysis

end Papers.arxiv_1302_4618

end
