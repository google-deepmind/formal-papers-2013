module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexisz Tamás Gaál, "Long range order in a hard disk model in statistical mechanics",
arXiv:1311.5523 (v1), https://arxiv.org/abs/1311.5523, DOI: 10.1214/ECP.v19-3047.
Original paper copyright (c) 2013 Alexisz Tamás Gaál, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_1311_5523.AdmissibleOpenness
public import Papers.arxiv_1311_5523.DeterministicRigidity
public import Papers.arxiv_1311_5523.MeasureSymmetry

/-!
# Finite-Volume Gibbs Measures and Spontaneous Rotational Symmetry Breaking

This module constructs the finite-volume Gibbs probability measures `P_{N, l}` of the hard disk
crystal model and proves spontaneous breaking of continuous rotational symmetry in both the
first-moment sense and the uniform per-triangle gradient `L²` sense: partition-function positivity
and finiteness (`Section 3`), lattice translation `ψ_b` and point-reflection `ϕ` invariance
(`Sections 4–5`), expected bond displacement, expected `L²(U_N)`
side-length deviation, uniform per-triangle gradient convergence as `l ↓ 1`,
and an explicit `N = 2` Gibbs-measure instantiation at `ε = 1 / 20`, `l = 41 / 40`.

## Main declarations

- `refMeasure_admissibleBoxConfigs_pos`,
  `refMeasure_admissibleBoxConfigs_lt_top`, `gibbsBoxMeasure`,
  `gibbsBoxMeasure_apply`, `isProbabilityMeasure_gibbsBoxMeasure`,
  `gibbsMeasure`, `isProbabilityMeasure_gibbsMeasure`,
  `ae_gibbsMeasure_mem_admissiblePeriodicConfigs`,
  `gibbsMeasure_compl_admissiblePeriodicConfigs_eq_zero`: partition-function bounds
  and finite-volume Gibbs probability measures.
- `preimage_translateBoxConfig_admissibleBoxConfigs`,
  `preimage_reflectBoxConfig_admissibleBoxConfigs`,
  `measurePreserving_translateBoxConfig_gibbsBoxMeasure`,
  `measurePreserving_translateConfig_gibbsMeasure`,
  `measurePreserving_reflectBoxConfig_gibbsBoxMeasure`,
  `measurePreserving_reflectConfig_gibbsMeasure`: `ψ_b` and `ϕ` invariance.
- `integral_gibbsMeasure_bond_sub`,
  `exists_pos_gibbsMeasure_l2_grad_sub_smul_le`,
  `l2_grad_sub_smul_le_sum_area_excess`,
  `l2_grad_sub_smul_le_card_mul_area`,
  `integral_gibbsMeasure_l2_eq_card_mul_area_mul_integral`,
  `integral_gibbsMeasure_triJacobianSet_sub_smul_sq_le`: expected bond displacement,
  expected side-length rigidity, and area-excess bounds.
- `boxSupExpectedGradError`, `uniformExpectedGradError`,
  `bddAbove_range_boxSupExpectedGradError`,
  `tendsto_uniformExpectedGradError_nhdsWithin_one`,
  `tendsto_expectedGradError_uniform_in_box`,
  `exists_eps_tendsto_uniformExpectedGradError`,
  `boxTwo_gibbsMeasure_spec`: uniform gradient convergence and explicit `N = 2`
  instantiation.

## Source correspondence

Corresponds to Section 3 (positivity and finiteness of `δ_0 ⊗ λ^{I_N \ {0}}(Ω_{N, l})` and
definition of `P_{N, l}`), Section 4, and Section 5 (`\label{lemmaeq2}`, and the proof of
`\label{thm1}`) of arXiv:1311.5523v1.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped Matrix Matrix.Norms.Frobenius ENNReal NNReal

namespace Papers.arxiv_1311_5523

/-! ### 1. Partition-function bounds and finite-volume Gibbs measure `P_{N, l}` -/

/-- For `1 ≤ N` and `1 < l < 1 + ε`, `admissibleBoxConfigs N hN ε l` has strictly positive
reference measure. -/
theorem refMeasure_admissibleBoxConfigs_pos {N : ℕ} (hN : 1 ≤ N) {ε l : ℝ}
    (hl1 : 1 < l) (hl2 : l < 1 + ε) :
    0 < refMeasure N (admissibleBoxConfigs N hN ε l) := by
  refine refMeasure_pos_of_isOpen hN (isOpen_admissibleBoxConfigs hN ε l)
    (boxRestrict_scaledStandardConfig_mem_admissibleBoxConfigs hN hl1 hl2) ?_
  rw [boxRestrict_apply, scaledStandardConfig_apply, ZeroMemClass.coe_zero, smul_zero]

private lemma norm_latticeElem_sub_zero_le {B : ℝ} {ω : Config}
    (hbond : ∀ x y : triangularLattice, IsBond x y → ‖ω x - ω y‖ ≤ B) :
    ∀ a b : ℕ, ‖ω (latticeElem a b) - ω 0‖ ≤ ((a : ℝ) + (b : ℝ)) * B := by
  have h00 : latticeElem 0 0 = 0 := Subtype.ext latticePt_zero
  have hstep_b : ∀ b : ℕ, ‖ω (latticeElem 0 b) - ω 0‖ ≤ (b : ℝ) * B := fun b ↦ by
    induction b with
    | zero => simp only [Nat.cast_zero, h00, sub_self, norm_zero, zero_mul, le_rfl]
    | succ b ih =>
      have hbnd : IsBond (latticeElem 0 ((b + 1 : ℕ) : ℤ)) (latticeElem 0 b) := by
        rw [isBond_iff, coe_latticeElem, coe_latticeElem, ← latticePt_sub, sub_self,
          show (b + 1 : ℕ) - (b : ℤ) = 1 by omega,
          show latticePt 0 1 = tau by simp [latticePt_def], norm_tau]
      calc ‖ω (latticeElem 0 ((b + 1 : ℕ) : ℤ)) - ω 0‖
          ≤ ‖ω (latticeElem 0 ((b + 1 : ℕ) : ℤ)) - ω (latticeElem 0 b)‖ +
              ‖ω (latticeElem 0 b) - ω 0‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ B + (b : ℝ) * B := add_le_add (hbond _ _ hbnd) ih
        _ = ((b + 1 : ℕ) : ℝ) * B := by push_cast; ring
  intro a; induction a with
  | zero => exact fun b ↦ by simpa only [Nat.cast_zero, zero_add] using hstep_b b
  | succ a ih =>
    intro b
    have hbnd : IsBond (latticeElem ((a + 1 : ℕ) : ℤ) b) (latticeElem a b) := by
      rw [isBond_iff, coe_latticeElem, coe_latticeElem, ← latticePt_sub,
        show ((a + 1 : ℕ) : ℤ) - (a : ℤ) = 1 by omega, sub_self,
        show latticePt 1 0 = e1 by simp [latticePt_def], norm_e1]
    calc ‖ω (latticeElem ((a + 1 : ℕ) : ℤ) b) - ω 0‖
        ≤ ‖ω (latticeElem ((a + 1 : ℕ) : ℤ) b) - ω (latticeElem a b)‖ +
            ‖ω (latticeElem a b) - ω 0‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ B + ((a : ℝ) + (b : ℝ)) * B := add_le_add (hbond _ _ hbnd) (ih b)
      _ = (((a + 1 : ℕ) : ℝ) + (b : ℝ)) * B := by push_cast; ring

/-- For `1 ≤ N`, `0 ≤ ε`, and any `l : ℝ`, `admissibleBoxConfigs N hN ε l` has finite reference
measure. -/
theorem refMeasure_admissibleBoxConfigs_lt_top {N : ℕ} (hN : 1 ≤ N) {ε : ℝ}
    (hε : 0 ≤ ε) (l : ℝ) :
    refMeasure N (admissibleBoxConfigs N hN ε l) < ⊤ := by
  have h1e : 0 ≤ 1 + ε := by linarith
  refine refMeasure_lt_top_of_norm_le hN (B := 2 * (N : ℝ) * (1 + ε)) (by positivity) ?_
  intro ω₀ hω₀ h0 r
  set ω := periodicExtend N hN l ω₀
  have hadm : IsAdmissible ε ω := mem_admissibleBoxConfigs_iff.mp hω₀
  have hω_zero : ω 0 = 0 := by
    have hr := congrFun (boxRestrict_periodicExtend N hN l ω₀) ⟨0, zero_mem_boxLattice hN⟩
    rwa [boxRestrict_apply, h0] at hr
  have hω_r : ω r.1 = ω₀ r := by
    simpa only [boxRestrict_apply] using congrFun (boxRestrict_periodicExtend N hN l ω₀) r
  rcases (mem_boxLattice_iff N r.1).mp r.2 with ⟨a, b, ha, hb, hr_pt⟩
  have hbond : ∀ x y : triangularLattice, IsBond x y → ‖ω x - ω y‖ ≤ 1 + ε :=
    fun x y hxy ↦ ((hasBondLengthBounds_iff.mp hadm.hasBondLengthBounds) x y hxy).2.le
  have hab : (a : ℝ) + (b : ℝ) ≤ 2 * (N : ℝ) := by
    linarith [Nat.cast_le (α := ℝ).mpr ha.le, Nat.cast_le (α := ℝ).mpr hb.le]
  calc ‖ω₀ r‖ = ‖ω (latticeElem a b) - ω 0‖ := by
        rw [← hω_r, (Subtype.ext hr_pt : r.1 = latticeElem a b), hω_zero, sub_zero]
    _ ≤ ((a : ℝ) + (b : ℝ)) * (1 + ε) := norm_latticeElem_sub_zero_le hbond a b
    _ ≤ (2 * (N : ℝ)) * (1 + ε) := mul_le_mul_of_nonneg_right hab h1e
    _ = 2 * (N : ℝ) * (1 + ε) := by ring

/-- Finite-box Gibbs measure `P_{N, l}` on `BoxConfig N`, defined as the normalized restriction of
`refMeasure N` to `admissibleBoxConfigs N hN ε l`. -/
noncomputable def gibbsBoxMeasure (N : ℕ) (hN : 1 ≤ N) (ε l : ℝ) : Measure (BoxConfig N) :=
  (refMeasure N (admissibleBoxConfigs N hN ε l))⁻¹ •
    (refMeasure N).restrict (admissibleBoxConfigs N hN ε l)

/-- Definitional unfolding lemma for `gibbsBoxMeasure`. -/
theorem gibbsBoxMeasure_def (N : ℕ) (hN : 1 ≤ N) (ε l : ℝ) :
    gibbsBoxMeasure N hN ε l = (refMeasure N (admissibleBoxConfigs N hN ε l))⁻¹ •
      (refMeasure N).restrict (admissibleBoxConfigs N hN ε l) := rfl

/-- Evaluation formula for `gibbsBoxMeasure N hN ε l` on any Borel measurable `A ⊆ BoxConfig N`. -/
theorem gibbsBoxMeasure_apply {N : ℕ} (hN : 1 ≤ N) (ε l : ℝ) {A : Set (BoxConfig N)}
    (hA : MeasurableSet A) :
    gibbsBoxMeasure N hN ε l A = refMeasure N (admissibleBoxConfigs N hN ε l ∩ A) /
      refMeasure N (admissibleBoxConfigs N hN ε l) := by
  rw [gibbsBoxMeasure_def, smul_apply, Measure.restrict_apply hA, smul_eq_mul,
    Set.inter_comm, ENNReal.div_eq_inv_mul]

/-- For `1 ≤ N` and `1 < l < 1 + ε`, `gibbsBoxMeasure N hN ε l` is a probability measure. -/
theorem isProbabilityMeasure_gibbsBoxMeasure {N : ℕ} (hN : 1 ≤ N) {ε l : ℝ}
    (hl1 : 1 < l) (hl2 : l < 1 + ε) :
    IsProbabilityMeasure (gibbsBoxMeasure N hN ε l) := by
  refine ⟨?_⟩
  rw [gibbsBoxMeasure_def, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (refMeasure_admissibleBoxConfigs_pos hN hl1 hl2).ne'
    (refMeasure_admissibleBoxConfigs_lt_top hN (by linarith) l).ne

/-- Periodic finite-volume Gibbs measure `P_{N, l}` on `Config`, defined as the pushforward of
`gibbsBoxMeasure N hN ε l` along `periodicExtend N hN l`. -/
noncomputable def gibbsMeasure (N : ℕ) (hN : 1 ≤ N) (ε l : ℝ) : Measure Config :=
  Measure.map (periodicExtend N hN l) (gibbsBoxMeasure N hN ε l)

/-- Definitional unfolding lemma for `gibbsMeasure`. -/
theorem gibbsMeasure_def (N : ℕ) (hN : 1 ≤ N) (ε l : ℝ) :
    gibbsMeasure N hN ε l = Measure.map (periodicExtend N hN l) (gibbsBoxMeasure N hN ε l) := rfl

/-- For `1 ≤ N` and `1 < l < 1 + ε`, `gibbsMeasure N hN ε l` is a probability measure. -/
theorem isProbabilityMeasure_gibbsMeasure {N : ℕ} (hN : 1 ≤ N) {ε l : ℝ}
    (hl1 : 1 < l) (hl2 : l < 1 + ε) :
    IsProbabilityMeasure (gibbsMeasure N hN ε l) := by
  let _ := isProbabilityMeasure_gibbsBoxMeasure hN hl1 hl2
  refine ⟨?_⟩
  rw [gibbsMeasure_def, Measure.map_apply (measurable_periodicExtend N hN l) MeasurableSet.univ,
    preimage_univ, measure_univ]

private lemma measurableSet_admissiblePeriodicConfigs {N : ℕ} (hN : 1 ≤ N) (ε l : ℝ) :
    MeasurableSet (admissiblePeriodicConfigs N ε l) := by
  have hmeas_br : Measurable (boxRestrict N) := measurable_pi_iff.mpr fun r ↦ by
    rw [show (fun ω : Config ↦ boxRestrict N ω r) = fun ω ↦ ω r.1 from
      funext fun ω ↦ boxRestrict_apply N ω r]
    exact measurable_pi_apply r.1
  have hmeas_per : MeasurableSet (periodicConfigs N l) := by
    rw [show periodicConfigs N l = ⋂ x : triangularLattice, ⋂ y : triangularLattice,
        {ω : Config | ω (x + N • y) = ω x + (l * N : ℝ) • (y : Plane)} by
      ext ω; simp only [mem_periodicConfigs_iff, isPeriodic_iff, mem_iInter, mem_ofPred]]
    exact MeasurableSet.iInter fun x ↦ MeasurableSet.iInter fun y ↦
      measurableSet_eq_fun (measurable_pi_apply (x + N • y))
        ((measurable_pi_apply x).add measurable_const)
  rw [show admissiblePeriodicConfigs N ε l =
      periodicConfigs N l ∩ boxRestrict N ⁻¹' admissibleBoxConfigs N hN ε l by
    ext ω; simp only [mem_inter_iff, mem_periodicConfigs_iff, mem_preimage]
    exact ⟨fun h ↦ ⟨(mem_admissiblePeriodicConfigs_iff.mp h).1,
      (boxRestrict_mem_admissibleBoxConfigs_iff hN
        (mem_admissiblePeriodicConfigs_iff.mp h).1).mpr h⟩,
      fun ⟨hper, hbox⟩ ↦ (boxRestrict_mem_admissibleBoxConfigs_iff hN hper).mp hbox⟩]
  exact hmeas_per.inter ((isOpen_admissibleBoxConfigs hN ε l).measurableSet.preimage hmeas_br)

/-- The complement of `admissiblePeriodicConfigs N ε l` has measure zero under
`gibbsMeasure N hN ε l`. -/
theorem gibbsMeasure_compl_admissiblePeriodicConfigs_eq_zero {N : ℕ} (hN : 1 ≤ N) (ε l : ℝ) :
    gibbsMeasure N hN ε l (admissiblePeriodicConfigs N ε l)ᶜ = 0 := by
  rw [gibbsMeasure_def, Measure.map_apply (measurable_periodicExtend N hN l)
    (measurableSet_admissiblePeriodicConfigs hN ε l).compl,
    show periodicExtend N hN l ⁻¹' (admissiblePeriodicConfigs N ε l)ᶜ =
        (admissibleBoxConfigs N hN ε l)ᶜ by
      ext ω₀
      simp only [mem_preimage, mem_compl_iff, periodicExtend_mem_admissiblePeriodicConfigs_iff hN],
    gibbsBoxMeasure_def, smul_apply,
    Measure.restrict_apply (isOpen_admissibleBoxConfigs hN ε l).measurableSet.compl,
    compl_inter_self, measure_empty, smul_zero]

/-- Under `1 ≤ N` and `1 < l < 1 + ε`, `gibbsMeasure N hN ε l` assigns mass `1` to
`admissiblePeriodicConfigs N ε l` and hence almost every configuration belongs to
`admissiblePeriodicConfigs N ε l`. -/
theorem ae_gibbsMeasure_mem_admissiblePeriodicConfigs {N : ℕ} (hN : 1 ≤ N) {ε l : ℝ}
    (hl1 : 1 < l) (hl2 : l < 1 + ε) :
    ∀ᵐ ω ∂(gibbsMeasure N hN ε l), ω ∈ admissiblePeriodicConfigs N ε l := by
  let _ := isProbabilityMeasure_gibbsMeasure hN hl1 hl2
  have hmass : gibbsMeasure N hN ε l (admissiblePeriodicConfigs N ε l) = 1 :=
    (prob_compl_eq_zero_iff (measurableSet_admissiblePeriodicConfigs hN ε l)).mp
      (gibbsMeasure_compl_admissiblePeriodicConfigs_eq_zero hN ε l)
  rw [ae_iff]
  exact (prob_compl_eq_zero_iff (measurableSet_admissiblePeriodicConfigs hN ε l)).mpr hmass

/-! ### 2. Invariance of `Ω_{N, l}` and `P_{N, l}` under lattice translations and reflection -/

/-- Lattice translation `translateConfig b` preserves admissibility `(Ω1)`–`(Ω3)`. -/
@[grind =]
theorem isAdmissible_translateConfig_iff (b : triangularLattice) {ε : ℝ} {ω : Config} :
    IsAdmissible ε (translateConfig b ω) ↔ IsAdmissible ε ω := by
  have hfwd : ∀ (c : triangularLattice) {ω' : Config},
      IsAdmissible ε ω' → IsAdmissible ε (translateConfig c ω') := fun c ω' hω' ↦ by
    rw [isAdmissible_iff] at hω' ⊢; refine ⟨?_, ?_, ?_⟩
    · rw [hasBondLengthBounds_iff]; intro x y hxy
      rw [translateConfig_apply, translateConfig_apply, sub_sub_sub_cancel_right]
      refine (hasBondLengthBounds_iff.mp hω'.1) (x + c) (y + c) ?_
      rw [isBond_iff, AddSubgroup.coe_add, AddSubgroup.coe_add, add_sub_add_right_eq_sub]
      exact (isBond_iff x y).mp hxy
    · rw [hasInjectiveExtension_iff]; intro p q hpq
      rw [affineExt_translateConfig, affineExt_translateConfig, sub_left_inj] at hpq
      exact add_right_cancel (hω'.2.1 hpq)
    · rw [isOrientationPreserving_iff]; intro x z hz
      rw [triJacobian_translateConfig c ω' x hz]
      exact (isOrientationPreserving_iff.mp hω'.2.2) (x + c) z hz
  refine ⟨fun h ↦ ?_, hfwd b⟩
  have hback := hfwd (-b) h
  rw [translateConfig_comp, neg_add_cancel, isAdmissible_iff] at hback
  rw [isAdmissible_iff]; refine ⟨?_, ?_, ?_⟩
  · rw [hasBondLengthBounds_iff]; intro x y hxy
    simpa only [translateConfig_apply, add_zero, sub_sub_sub_cancel_right] using
      (hasBondLengthBounds_iff.mp hback.1) x y hxy
  · rw [hasInjectiveExtension_iff]; intro p q hpq; apply hback.2.1
    rw [affineExt_translateConfig, affineExt_translateConfig, ZeroMemClass.coe_zero,
      add_zero, add_zero, hpq]
  · rw [isOrientationPreserving_iff]; intro x z hz
    have hor := (isOrientationPreserving_iff.mp hback.2.2) x z hz
    rwa [triJacobian_translateConfig 0 ω x hz, add_zero] at hor

/-- Point-reflection `reflectConfig` preserves admissibility `(Ω1)`–`(Ω3)`. -/
@[grind =]
theorem isAdmissible_reflectConfig_iff {ε : ℝ} {ω : Config} :
    IsAdmissible ε (reflectConfig ω) ↔ IsAdmissible ε ω := by
  have hfwd : ∀ {ω' : Config}, IsAdmissible ε ω' → IsAdmissible ε (reflectConfig ω') :=
      fun hω' ↦ by
    rw [isAdmissible_iff] at hω' ⊢; refine ⟨?_, ?_, ?_⟩
    · rw [hasBondLengthBounds_iff]; intro x y hxy
      rw [reflectConfig_apply, reflectConfig_apply, neg_sub_neg, norm_sub_rev]
      refine (hasBondLengthBounds_iff.mp hω'.1) (-x) (-y) ?_
      rw [isBond_iff, AddSubgroup.coe_neg, AddSubgroup.coe_neg, neg_sub_neg, norm_sub_rev]
      exact (isBond_iff x y).mp hxy
    · rw [hasInjectiveExtension_iff]; intro p q hpq
      rw [affineExt_reflectConfig, affineExt_reflectConfig, neg_inj] at hpq
      exact neg_inj.mp (hω'.2.1 hpq)
    · rw [isOrientationPreserving_iff]; intro x z hz; rcases hz with rfl | rfl
      · rw [triJacobian_reflectConfig_e1]
        exact (isOrientationPreserving_iff.mp hω'.2.2) (-x - latticeElem 0 1) tau (by simp)
      · rw [triJacobian_reflectConfig_tau]
        exact (isOrientationPreserving_iff.mp hω'.2.2) (-x - latticeElem 0 1) e1 (by simp)
  exact ⟨fun h ↦ by simpa only [reflectConfig_reflectConfig] using hfwd h, hfwd⟩

/-- Invariance of `admissibleBoxConfigs N hN ε l` under `translateBoxConfig N hN l b`. -/
theorem preimage_translateBoxConfig_admissibleBoxConfigs {N : ℕ} (hN : 1 ≤ N) (ε l : ℝ)
    (b : triangularLattice) :
    translateBoxConfig N hN l b ⁻¹' admissibleBoxConfigs N hN ε l =
      admissibleBoxConfigs N hN ε l := by
  ext ω₀; rw [mem_preimage, mem_admissibleBoxConfigs_iff, periodicExtend_translateBoxConfig,
    isAdmissible_translateConfig_iff, mem_admissibleBoxConfigs_iff]

/-- Invariance of `admissibleBoxConfigs N hN ε l` under `reflectBoxConfig N hN l`. -/
theorem preimage_reflectBoxConfig_admissibleBoxConfigs {N : ℕ} (hN : 1 ≤ N) (ε l : ℝ) :
    reflectBoxConfig N hN l ⁻¹' admissibleBoxConfigs N hN ε l =
      admissibleBoxConfigs N hN ε l := by
  ext ω₀; rw [mem_preimage, mem_admissibleBoxConfigs_iff, periodicExtend_reflectBoxConfig,
    isAdmissible_reflectConfig_iff, mem_admissibleBoxConfigs_iff]

private lemma measurePreserving_smul_restrict {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : α → α} (hmp : MeasurePreserving F μ μ) {U : Set α} (hU : MeasurableSet U)
    (hpre : F ⁻¹' U = U) (c : ℝ≥0∞) :
    MeasurePreserving F (c • μ.restrict U) (c • μ.restrict U) := by
  refine ⟨hmp.measurable, Measure.ext fun A hA ↦ ?_⟩
  rw [Measure.map_apply hmp.measurable hA, smul_apply, smul_apply,
    Measure.restrict_apply (hA.preimage hmp.measurable), Measure.restrict_apply hA,
    show F ⁻¹' A ∩ U = F ⁻¹' (A ∩ U) by rw [preimage_inter, hpre]]
  conv_rhs => rw [← hmp.map_eq, Measure.map_apply hmp.measurable (hA.inter hU)]

/-- `gibbsBoxMeasure N hN ε l` is invariant under `translateBoxConfig N hN l b`. -/
theorem measurePreserving_translateBoxConfig_gibbsBoxMeasure (N : ℕ) (hN : 1 ≤ N) (ε l : ℝ)
    (b : triangularLattice) :
    MeasurePreserving (translateBoxConfig N hN l b)
      (gibbsBoxMeasure N hN ε l) (gibbsBoxMeasure N hN ε l) := by
  rw [gibbsBoxMeasure_def]
  exact measurePreserving_smul_restrict (measurePreserving_translateBoxConfig N hN l b)
    (isOpen_admissibleBoxConfigs hN ε l).measurableSet
    (preimage_translateBoxConfig_admissibleBoxConfigs hN ε l b) _

/-- `gibbsMeasure N hN ε l` is invariant under `translateConfig b`. -/
theorem measurePreserving_translateConfig_gibbsMeasure (N : ℕ) (hN : 1 ≤ N) (ε l : ℝ)
    (b : triangularLattice) :
    MeasurePreserving (translateConfig b)
      (gibbsMeasure N hN ε l) (gibbsMeasure N hN ε l) := by
  refine ⟨measurable_translateConfig b, ?_⟩
  rw [gibbsMeasure_def, Measure.map_map (measurable_translateConfig b)
    (measurable_periodicExtend N hN l),
    show translateConfig b ∘ periodicExtend N hN l =
      periodicExtend N hN l ∘ translateBoxConfig N hN l b from
      funext fun ω₀ ↦ (periodicExtend_translateBoxConfig N hN l b ω₀).symm,
    ← Measure.map_map (measurable_periodicExtend N hN l) (measurable_translateBoxConfig N hN l b),
    (measurePreserving_translateBoxConfig_gibbsBoxMeasure N hN ε l b).map_eq]

/-- `gibbsBoxMeasure N hN ε l` is invariant under `reflectBoxConfig N hN l`. -/
theorem measurePreserving_reflectBoxConfig_gibbsBoxMeasure (N : ℕ) (hN : 1 ≤ N) (ε l : ℝ) :
    MeasurePreserving (reflectBoxConfig N hN l)
      (gibbsBoxMeasure N hN ε l) (gibbsBoxMeasure N hN ε l) := by
  rw [gibbsBoxMeasure_def]
  exact measurePreserving_smul_restrict (measurePreserving_reflectBoxConfig N hN l)
    (isOpen_admissibleBoxConfigs hN ε l).measurableSet
    (preimage_reflectBoxConfig_admissibleBoxConfigs hN ε l) _

/-- `gibbsMeasure N hN ε l` is invariant under `reflectConfig`. -/
theorem measurePreserving_reflectConfig_gibbsMeasure (N : ℕ) (hN : 1 ≤ N) (ε l : ℝ) :
    MeasurePreserving reflectConfig
      (gibbsMeasure N hN ε l) (gibbsMeasure N hN ε l) := by
  refine ⟨measurable_reflectConfig, ?_⟩
  rw [gibbsMeasure_def, Measure.map_map measurable_reflectConfig
    (measurable_periodicExtend N hN l),
    show reflectConfig ∘ periodicExtend N hN l =
      periodicExtend N hN l ∘ reflectBoxConfig N hN l from
      funext fun ω₀ ↦ (periodicExtend_reflectBoxConfig N hN l ω₀).symm,
    ← Measure.map_map (measurable_periodicExtend N hN l) (measurable_reflectBoxConfig N hN l),
    (measurePreserving_reflectBoxConfig_gibbsBoxMeasure N hN ε l).map_eq]

/-! ### 3. Expected bond-displacement identity -/

/-- Under `1 ≤ N` and `1 < l < 1 + ε`, for every `x, z ∈ triangularLattice` with `IsBond 0 z`,
`ω ↦ ω (x + z) - ω x` is Bochner integrable with respect to `gibbsMeasure N hN ε l`. -/
theorem integrable_gibbsMeasure_bond_sub {N : ℕ} (hN : 1 ≤ N) {ε l : ℝ}
    (hl1 : 1 < l) (hl2 : l < 1 + ε) (x z : triangularLattice) (hz : IsBond 0 z) :
    Integrable (fun ω : Config ↦ ω (x + z) - ω x) (gibbsMeasure N hN ε l) := by
  let _ := isProbabilityMeasure_gibbsMeasure hN hl1 hl2
  have hmeas : Measurable (fun ω : Config ↦ ω (x + z) - ω x) :=
    (measurable_pi_apply (x + z)).sub (measurable_pi_apply x)
  have hbnd : IsBond (x + z) x := by
    rw [isBond_iff, AddSubgroup.coe_add, add_sub_cancel_left]
    have hz' := (isBond_iff 0 z).mp hz
    rwa [ZeroMemClass.coe_zero, zero_sub, norm_neg] at hz'
  refine (integrable_const (1 + ε)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_gibbsMeasure_mem_admissiblePeriodicConfigs hN hl1 hl2] with ω hω
  exact ((hasBondLengthBounds_iff.mp hω.2.hasBondLengthBounds) (x + z) x hbnd).2.le

/-- Expected bond-displacement identity: for `1 ≤ N`, `1 < l < 1 + ε`, `x ∈ I`, and `z ∈ I` with
`IsBond 0 z`, `∫ ω, (ω (x + z) - ω x) ∂(gibbsMeasure N hN ε l) = l • (z : Plane)`. -/
theorem integral_gibbsMeasure_bond_sub {N : ℕ} (hN : 1 ≤ N) {ε l : ℝ}
    (hl1 : 1 < l) (hl2 : l < 1 + ε) (x z : triangularLattice) (hz : IsBond 0 z) :
    ∫ ω, (ω (x + z) - ω x) ∂(gibbsMeasure N hN ε l) = l • (z : Plane) := by
  set P := gibbsMeasure N hN ε l
  let _ := isProbabilityMeasure_gibbsMeasure hN hl1 hl2
  set g₀ : Config → Plane := fun ω ↦ ω z - ω 0
  have hg₀_meas : Measurable g₀ := (measurable_pi_apply z).sub (measurable_pi_apply 0)
  have hshift : ∀ y : triangularLattice,
      ∫ ω, (ω (y + z) - ω y) ∂P = ∫ ω, g₀ ω ∂P := fun y ↦ by
    have hmp := measurePreserving_translateConfig_gibbsMeasure N hN ε l y
    simp_rw [show ∀ ω : Config, ω (y + z) - ω y = g₀ (translateConfig y ω) from fun ω ↦ by
      ext i; simp only [g₀, translateConfig_apply, zero_add, add_comm z y, PiLp.sub_apply]; ring]
    rw [← integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hg₀_meas.aestronglyMeasurable), hmp.map_eq]
  have hsum_eq : ∑ k ∈ Finset.range N, ∫ ω, (ω (k • z + z) - ω (k • z)) ∂P =
      (N : ℝ) • ∫ ω, (ω (x + z) - ω x) ∂P := by
    simp_rw [hshift]; rw [Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
  have htel_ae : (fun ω : Config ↦ ∑ k ∈ Finset.range N, (ω (k • z + z) - ω (k • z))) =ᵐ[P]
      fun _ω ↦ (l * N : ℝ) • (z : Plane) := by
    filter_upwards [ae_gibbsMeasure_mem_admissiblePeriodicConfigs hN hl1 hl2] with ω hω
    simp_rw [show ∀ k : ℕ, ω (k • z + z) - ω (k • z) = ω ((k + 1) • z) - ω (k • z) from
      fun k ↦ by rw [succ_nsmul]]
    rw [Finset.sum_range_sub (fun k : ℕ ↦ ω (k • z)) N, zero_nsmul]
    have hper := (isPeriodic_iff N l ω).mp hω.1 0 z
    rw [zero_add] at hper; rw [hper, add_sub_cancel_left]
  have hsum_int : ∑ k ∈ Finset.range N, ∫ ω, (ω (k • z + z) - ω (k • z)) ∂P =
      (N : ℝ) • (l • (z : Plane)) := by
    rw [← integral_finsetSum (Finset.range N)
      (fun k _ ↦ integrable_gibbsMeasure_bond_sub hN hl1 hl2 (k • z) z hz),
      integral_congr_ae htel_ae, integral_const, probReal_univ, one_smul, mul_comm l (N : ℝ),
      mul_smul]
  exact smul_right_injective Plane (Nat.cast_ne_zero.mpr (by omega)) (hsum_eq.symm.trans hsum_int)

/-! ### 4. Expected `L²(U_N)` side-length deviation bound -/

private noncomputable def matFromEquilEdges (u v : Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match j with | 0 => u i | 1 => (2 / √3) * (v i - (1 / 2) * u i)

private lemma eq_matFromEquilEdges (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A = matFromEquilEdges (Matrix.toEuclideanLin A e1) (Matrix.toEuclideanLin A tau) := by
  have h3 : (√3 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  ext i j; fin_cases j
  · change A i 0 = (A *ᵥ e1.ofLp) i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · change A i 1 = (2 / √3) * ((A *ᵥ tau.ofLp) i - (1 / 2) * (A *ᵥ e1.ofLp) i)
    fin_cases i <;>
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, e1_zero, e1_one,
          tau_zero, tau_one]
        field_simp [h3]; ring

private lemma measurable_triJacobian (x : triangularLattice) {z : Plane}
    (hz : z ∈ ({e1, tau} : Set Plane)) :
    Measurable (fun ω : Config ↦ triJacobian ω x z) := by
  have heval : ∀ y : triangularLattice, Measurable (fun ω : Config ↦ ω y) := measurable_pi_apply
  have hcont_mat : Continuous (fun uv : Plane × Plane ↦ matFromEquilEdges uv.1 uv.2) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases j <;> dsimp only [matFromEquilEdges, Matrix.of_apply]
    · exact (PiLp.continuous_apply 2 _ i).comp continuous_fst
    · exact continuous_const.mul (((PiLp.continuous_apply 2 _ i).comp continuous_snd).sub
        (continuous_const.mul ((PiLp.continuous_apply 2 _ i).comp continuous_fst)))
  have he1 : e1 ∈ ({e1, tau} : Set Plane) := by simp
  have htau : tau ∈ ({e1, tau} : Set Plane) := by simp
  rcases hz with rfl | rfl
  · rw [show (fun ω : Config ↦ triJacobian ω x e1) = fun ω ↦
        matFromEquilEdges (ω (x + ⟨e1, mem_triangularLattice_of_mem_pair he1⟩) - ω x)
          (ω (x + ⟨planeMul tau e1, planeMul_mem_triangularLattice_of_mem
            tau_mem_triangularLattice (mem_triangularLattice_of_mem_pair he1)⟩) - ω x) by
      ext ω : 1; conv_lhs => rw [eq_matFromEquilEdges (triJacobian ω x e1)]
      rw [toEuclideanLin_triJacobian_self ω x he1]
      conv_lhs => arg 2; rw [(planeMul_e1 tau).symm]
      rw [toEuclideanLin_triJacobian_tau_mul ω x he1]]
    exact hcont_mat.measurable.comp
      (((heval _).sub (heval _)).prodMk ((heval _).sub (heval _)))
  · rw [show (fun ω : Config ↦ triJacobian ω x tau) = fun ω ↦
        matFromEquilEdges
          (ω (x + ⟨tau, mem_triangularLattice_of_mem_pair htau⟩) -
            ω (x + ⟨planeMul tau tau, planeMul_mem_triangularLattice_of_mem
              tau_mem_triangularLattice (mem_triangularLattice_of_mem_pair htau)⟩))
          (ω (x + ⟨tau, mem_triangularLattice_of_mem_pair htau⟩) - ω x) by
      ext ω : 1; conv_lhs => rw [eq_matFromEquilEdges (triJacobian ω x tau)]
      conv_lhs => arg 1; rw [show e1 = tau - planeMul tau tau by rw [planeMul_tau_tau]; abel]
      rw [toEuclideanLin_triJacobian_sub ω x htau, toEuclideanLin_triJacobian_self ω x htau]]
    exact hcont_mat.measurable.comp
      (((heval _).sub (heval _)).prodMk ((heval _).sub (heval _)))

private lemma measurable_triJacobianSet {T : Set Plane} (hT : T ∈ allTriangles) :
    Measurable (fun ω : Config ↦ triJacobianSet ω T) := by
  rcases (mem_allTriangles_iff T).mp hT with ⟨x, z, hz, rfl⟩
  rw [show (fun ω : Config ↦ triJacobianSet ω (openTriangle x z)) = fun ω ↦ triJacobian ω x z from
    funext fun ω ↦ triJacobianSet_openTriangle ω x hz]
  exact measurable_triJacobian x hz

private lemma measurable_norm_sub_sq {α : Type*} [MeasurableSpace α]
    {J : α → Matrix (Fin 2) (Fin 2) ℝ} (hJ : Measurable J) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Measurable (fun a ↦ ‖J a - M‖ ^ 2) := by
  have hentry (i j : Fin 2) : Measurable (fun a ↦ (J a i j - M i j) ^ 2) :=
    ((((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hJ)).sub
      measurable_const)).pow_const 2
  rw [show (fun a ↦ ‖J a - M‖ ^ 2) = fun a ↦
      (J a 0 0 - M 0 0) ^ 2 + (J a 0 1 - M 0 1) ^ 2 +
        (J a 1 0 - M 1 0) ^ 2 + (J a 1 1 - M 1 1) ^ 2 by
    ext a; rw [Matrix.frobenius_norm_sq_fin_two]; simp only [Matrix.sub_apply]]
  exact (((hentry 0 0).add (hentry 0 1)).add (hentry 1 0)).add (hentry 1 1)

private lemma integrable_gibbsMeasure_triJacobianSet_sub_sq {N : ℕ} (hN : 1 ≤ N) {ε l : ℝ}
    (hε : 0 < ε) (hl1 : 1 < l) (hl2 : l < 1 + ε) {T : Set Plane} (hT : T ∈ allTriangles)
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Integrable (fun ω : Config ↦ ‖triJacobianSet ω T - M‖ ^ 2) (gibbsMeasure N hN ε l) := by
  let _ := isProbabilityMeasure_gibbsMeasure hN hl1 hl2
  have hmeas := measurable_norm_sub_sq (measurable_triJacobianSet hT) M
  refine (integrable_const ((4 * (1 + ε) + ‖M‖) ^ 2)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_gibbsMeasure_mem_admissiblePeriodicConfigs hN hl1 hl2] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hbond : ∀ x y : triangularLattice, IsBond x y → ‖ω x - ω y‖ ≤ 1 + ε :=
    fun x y hxy ↦ ((hasBondLengthBounds_iff.mp hω.2.hasBondLengthBounds) x y hxy).2.le
  have hJ := norm_triJacobianSet_le_of_bond_bound (by positivity : 0 ≤ 1 + ε) hbond hT
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add hJ le_rfl)) 2

private lemma integrable_gibbsMeasure_l2_grad_sub_sq {N : ℕ} (hN : 1 ≤ N) {ε l : ℝ}
    (hε : 0 < ε) (hl1 : 1 < l) (hl2 : l < 1 + ε) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Integrable (fun ω : Config ↦
      ∫ p in closedBoxHull N, ‖GeometricRigidity.fderivMatrix (fderiv ℝ (affineExt ω) p) - M‖ ^ 2)
      (gibbsMeasure N hN ε l) := by
  rw [show (fun ω : Config ↦
      ∫ p in closedBoxHull N, ‖GeometricRigidity.fderivMatrix (fderiv ℝ (affineExt ω) p) - M‖ ^ 2) =
    fun ω ↦ ∑ T ∈ boxTriangles N, (√3 / 4) * ‖triJacobianSet ω T - M‖ ^ 2 from
      funext fun ω ↦ setIntegral_closedBoxHull_norm_sub_sq N ω M]
  exact integrable_finsetSum (boxTriangles N) fun T hT ↦
    (integrable_gibbsMeasure_triJacobianSet_sub_sq hN hε hl1 hl2
      (boxTriangles_subset_allTriangles N hT) M).const_mul (√3 / 4)

private lemma integrable_gibbsMeasure_boxBondDisp_sq {N : ℕ} (hN : 1 ≤ N) {ε l : ℝ}
    (hl1 : 1 < l) (hl2 : l < 1 + ε) (b : BoxBond N) :
    Integrable (fun ω : Config ↦ (‖boxBondDisp N hN ω b‖ - 1) ^ 2) (gibbsMeasure N hN ε l) := by
  let _ := isProbabilityMeasure_gibbsMeasure hN hl1 hl2
  have hmeas : Measurable (fun ω : Config ↦ (‖boxBondDisp N hN ω b‖ - 1) ^ 2) :=
    (((measurable_boxBondDisp N hN b).norm.sub measurable_const)).pow_const 2
  refine (integrable_const (ε ^ 2)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_gibbsMeasure_mem_admissiblePeriodicConfigs hN hl1 hl2] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _)]; refine Quotient.inductionOn b fun e ↦ ?_
  rw [norm_boxBondDisp_mk_of_isPeriodic hN hω.1 e]
  obtain ⟨h1, h2⟩ := (hasBondLengthBounds_iff.mp hω.2.hasBondLengthBounds) e.1.1 e.1.2 e.2
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
    (abs_le.mpr ⟨by linarith, by linarith⟩ : |‖ω e.1.1 - ω e.1.2‖ - 1| ≤ ε) 2

/-- Deterministic and expected `L²(U_N)` side-length deviation bounds: there exists a universal
constant `c > 0` independent of `N`, `ε`, and `l` such that for all `ε ∈ (0, 1]`, `N ≥ 1`, and
`l ∈ (1, 1 + ε)`, `‖∇ω̂ - l • 1‖²_{L²(U_N)} ≤ c * ∑ b : BoxBond N, (‖boxBondDisp N hN ω b‖ - 1)²`
holds both deterministically on `admissiblePeriodicConfigs N ε l` and in expectation under
`gibbsMeasure N hN ε l`. -/
theorem exists_pos_gibbsMeasure_l2_grad_sub_smul_le :
    ∃ c > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (N : ℕ) (hN : 1 ≤ N) {l : ℝ}, 1 < l → l < 1 + ε →
      (have : NeZero N := ⟨by omega⟩
       (∀ ω ∈ admissiblePeriodicConfigs N ε l,
          ∫ p in closedBoxHull N,
            ‖GeometricRigidity.fderivMatrix (fderiv ℝ (affineExt ω) p) - l • 1‖ ^ 2 ≤
            c * ∑ b : BoxBond N, (‖boxBondDisp N hN ω b‖ - 1) ^ 2) ∧
        ∫ ω, (∫ p in closedBoxHull N,
            ‖GeometricRigidity.fderivMatrix (fderiv ℝ (affineExt ω) p) - l • 1‖ ^ 2)
          ∂(gibbsMeasure N hN ε l) ≤
          c * ∑ b : BoxBond N,
            ∫ ω, (‖boxBondDisp N hN ω b‖ - 1) ^ 2 ∂(gibbsMeasure N hN ε l)) := by
  obtain ⟨c, hc_pos, hc_det⟩ := exists_pos_l2_grad_sub_smul_le_sum_boxBond
  refine ⟨c, hc_pos, ?_⟩; intro ε hε0 hε1 N hN l hl1 hl2; dsimp only
  let _ : NeZero N := ⟨by omega⟩
  have hdet : ∀ ω ∈ admissiblePeriodicConfigs N ε l,
      ∫ p in closedBoxHull N,
          ‖GeometricRigidity.fderivMatrix (fderiv ℝ (affineExt ω) p) - l • 1‖ ^ 2 ≤
        c * ∑ b : BoxBond N, (‖boxBondDisp N hN ω b‖ - 1) ^ 2 := fun ω hω ↦
    hc_det hε0 hε1 N hN hl1 hl2 hω.1 (hasBondLengthBounds_iff.mp hω.2.hasBondLengthBounds)
      (isOrientationPreserving_iff.mp hω.2.isOrientationPreserving)
  refine ⟨hdet, ?_⟩
  set P := gibbsMeasure N hN ε l
  have hint_lhs := integrable_gibbsMeasure_l2_grad_sub_sq hN hε0 hl1 hl2 (l • 1)
  have hint_sum : Integrable
      (fun ω : Config ↦ ∑ b : BoxBond N, (‖boxBondDisp N hN ω b‖ - 1) ^ 2) P :=
    integrable_finsetSum Finset.univ fun b _ ↦ integrable_gibbsMeasure_boxBondDisp_sq hN hl1 hl2 b
  calc ∫ ω, (∫ p in closedBoxHull N,
          ‖GeometricRigidity.fderivMatrix (fderiv ℝ (affineExt ω) p) - l • 1‖ ^ 2) ∂P
      ≤ ∫ ω, (c * ∑ b : BoxBond N, (‖boxBondDisp N hN ω b‖ - 1) ^ 2) ∂P := by
        refine integral_mono_ae hint_lhs (hint_sum.const_mul c) ?_
        filter_upwards [ae_gibbsMeasure_mem_admissiblePeriodicConfigs hN hl1 hl2] with ω hω
        exact hdet ω hω
    _ = c * ∑ b : BoxBond N, ∫ ω, (‖boxBondDisp N hN ω b‖ - 1) ^ 2 ∂P := by
        rw [integral_const_mul, integral_finsetSum Finset.univ
          (fun b _ ↦ integrable_gibbsMeasure_boxBondDisp_sq hN hl1 hl2 b)]

/-- Universal positive constant `c > 0` in the global side-length rigidity estimate on `U_N`. -/
noncomputable def sideLengthRigidityConst : ℝ :=
  exists_pos_gibbsMeasure_l2_grad_sub_smul_le.choose

/-- `sideLengthRigidityConst` is strictly positive. -/
theorem sideLengthRigidityConst_pos : 0 < sideLengthRigidityConst :=
  exists_pos_gibbsMeasure_l2_grad_sub_smul_le.choose_spec.1

/-- Deterministic and expected `L²(U_N)` side-length deviation bounds stated with
`sideLengthRigidityConst`. -/
theorem sideLengthRigidityConst_spec {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (N : ℕ) (hN : 1 ≤ N) {l : ℝ} (hl1 : 1 < l) (hl2 : l < 1 + ε) :
    have : NeZero N := ⟨by omega⟩
    (∀ ω ∈ admissiblePeriodicConfigs N ε l,
      ∫ p in closedBoxHull N,
          ‖GeometricRigidity.fderivMatrix (fderiv ℝ (affineExt ω) p) - l • 1‖ ^ 2 ≤
        sideLengthRigidityConst * ∑ b : BoxBond N, (‖boxBondDisp N hN ω b‖ - 1) ^ 2) ∧
    ∫ ω, (∫ p in closedBoxHull N,
        ‖GeometricRigidity.fderivMatrix (fderiv ℝ (affineExt ω) p) - l • 1‖ ^ 2)
      ∂(gibbsMeasure N hN ε l) ≤
      sideLengthRigidityConst * ∑ b : BoxBond N,
        ∫ ω, (‖boxBondDisp N hN ω b‖ - 1) ^ 2 ∂(gibbsMeasure N hN ε l) :=
  exists_pos_gibbsMeasure_l2_grad_sub_smul_le.choose_spec.2 hε0 hε1 N hN hl1 hl2

/-! ### 5. Area-excess bounds, triangle symmetry, and uniform gradient convergence as `l ↓ 1` -/

/-- Deterministic area-excess bound: under `0 < ε`, `ε ≤ 1`,
`AreaLinearLowerBound ε`, `1 ≤ N`, `1 < l < 1 + ε`, and `ω ∈ admissiblePeriodicConfigs N ε l`,
`‖∇ω̂ - l • 1‖²_{L²(U_N)}` is bounded by `4 * √3 * ε * sideLengthRigidityConst` times the sum of
deformed triangle area excesses over `boxTriangles N`. -/
theorem l2_grad_sub_smul_le_sum_area_excess {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hlin : AreaLinearLowerBound ε) {N : ℕ} (hN : 1 ≤ N) {l : ℝ} (hl1 : 1 < l)
    (hl2 : l < 1 + ε) {ω : Config} (hω : ω ∈ admissiblePeriodicConfigs N ε l) :
    ∫ p in closedBoxHull N,
        ‖GeometricRigidity.fderivMatrix (fderiv ℝ (affineExt ω) p) - l • 1‖ ^ 2 ≤
      4 * √3 * ε * sideLengthRigidityConst *
        ∑ T ∈ boxTriangles N,
          (volume.real (affineExt ω '' T) - volume.real (openTriangle 0 e1)) := by
  let _ : NeZero N := ⟨by omega⟩
  have hside := (sideLengthRigidityConst_spec hε0 hε1 N hN hl1 hl2).1 ω hω
  rw [← sum_boxTriangles_equilateralEdge_sq_eq_sum_boxBond hN hω.1] at hside
  have hbond := hasBondLengthBounds_iff.mp hω.2.hasBondLengthBounds
  have htri : ∀ T ∈ boxTriangles N,
      ∑ i : Fin 3,
          (‖Matrix.toEuclideanLin (triJacobianSet ω T) (Matrix.equilateralEdge i)‖ - 1) ^ 2 ≤
        4 * √3 * ε * (volume.real (affineExt ω '' T) - volume.real (openTriangle 0 e1)) := by
    intro T hT
    have hT_all := boxTriangles_subset_allTriangles N hT
    have hi0 := norm_toEuclideanLin_triJacobianSet_equilateralEdge_mem_Ioo hbond hT_all 0
    have hi1 := norm_toEuclideanLin_triJacobianSet_equilateralEdge_mem_Ioo hbond hT_all 1
    have hi2 := norm_toEuclideanLin_triJacobianSet_equilateralEdge_mem_Ioo hbond hT_all 2
    rw [Fin.sum_univ_three]
    simp only [Matrix.equilateralEdge_zero, Matrix.equilateralEdge_one,
      Matrix.equilateralEdge_two, equilateralEdge₁_eq_e1, equilateralEdge₂_eq_tau,
      equilateralEdge₃_eq_e3] at hi0 hi1 hi2 ⊢
    rw [show volume.real (affineExt ω '' T) - volume.real (openTriangle 0 e1) =
        heronArea ‖Matrix.toEuclideanLin (triJacobianSet ω T) e1‖
          ‖Matrix.toEuclideanLin (triJacobianSet ω T) tau‖
          ‖Matrix.toEuclideanLin (triJacobianSet ω T) e3‖ - √3 / 4 by
      rw [← abs_det_triJacobianSet_mul_area_eq_heronArea_equilateral hT_all ω,
        volume_real_openTriangle 0 (by simp)]
      rcases (mem_allTriangles_iff T).mp hT_all with ⟨x, z, hz, rfl⟩
      rw [triJacobianSet_openTriangle ω x hz, Measure.real,
        volume_image_affineExt_openTriangle ω x hz,
        ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg _) (by positivity))]]
    exact sum_sq_sub_one_le_of_areaLinearLowerBound hε0 hlin hi0.1 hi0.2 hi1.1 hi1.2 hi2.1 hi2.2
  have hsum_le : ∑ T ∈ boxTriangles N, ∑ i : Fin 3,
        (‖Matrix.toEuclideanLin (triJacobianSet ω T) (Matrix.equilateralEdge i)‖ - 1) ^ 2 ≤
      4 * √3 * ε * ∑ T ∈ boxTriangles N,
        (volume.real (affineExt ω '' T) - volume.real (openTriangle 0 e1)) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum htri
  calc ∫ p in closedBoxHull N,
        ‖GeometricRigidity.fderivMatrix (fderiv ℝ (affineExt ω) p) - l • 1‖ ^ 2
      ≤ sideLengthRigidityConst * ∑ T ∈ boxTriangles N, ∑ i : Fin 3,
          (‖Matrix.toEuclideanLin (triJacobianSet ω T) (Matrix.equilateralEdge i)‖ - 1) ^ 2 := hside
    _ ≤ sideLengthRigidityConst * (4 * √3 * ε * ∑ T ∈ boxTriangles N,
          (volume.real (affineExt ω '' T) - volume.real (openTriangle 0 e1))) :=
        mul_le_mul_of_nonneg_left hsum_le sideLengthRigidityConst_pos.le
    _ = 4 * √3 * ε * sideLengthRigidityConst * ∑ T ∈ boxTriangles N,
          (volume.real (affineExt ω '' T) - volume.real (openTriangle 0 e1)) := by ring

/-- Uniform deterministic `L²(U_N)` gradient bound: for `0 < ε`, `ε ≤ 1`,
`AreaLinearLowerBound ε`, `1 ≤ N`, `1 < l < 1 + ε`, and `ω ∈ admissiblePeriodicConfigs N ε l`,
`‖∇ω̂ - l • 1‖²_{L²(U_N)} ≤ 4 * √3 * ε * sideLengthRigidityConst * |T_N| * λ(△_{0, 1}) * (l² - 1)`.
-/
theorem l2_grad_sub_smul_le_card_mul_area {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hlin : AreaLinearLowerBound ε) {N : ℕ} (hN : 1 ≤ N) {l : ℝ} (hl1 : 1 < l)
    (hl2 : l < 1 + ε) {ω : Config} (hω : ω ∈ admissiblePeriodicConfigs N ε l) :
    ∫ p in closedBoxHull N,
        ‖GeometricRigidity.fderivMatrix (fderiv ℝ (affineExt ω) p) - l • 1‖ ^ 2 ≤
      4 * √3 * ε * sideLengthRigidityConst * (boxTriangles N).card *
        volume.real (openTriangle 0 e1) * (l ^ 2 - 1) := by
  have h1 := l2_grad_sub_smul_le_sum_area_excess hε0 hε1 hlin hN hl1 hl2 hω
  rw [sum_boxTriangles_volume_real_image_sub hN (by linarith : 0 < l) hω.1
    hω.2.hasInjectiveExtension] at h1
  linarith

/-- By lattice translation and point-reflection invariance of `gibbsMeasure N hN ε l`, the expected
squared Frobenius deviation `∫ ω, ‖triJacobianSet ω T - M‖² ∂(gibbsMeasure N hN ε l)` equals
`∫ ω, ‖triJacobian ω 0 e1 - M‖² ∂(gibbsMeasure N hN ε l)` for every `T ∈ allTriangles` and `M`. -/
theorem integral_gibbsMeasure_triJacobianSet_sub_sq_eq (N : ℕ) (hN : 1 ≤ N) (ε l : ℝ)
    {T : Set Plane} (hT : T ∈ allTriangles) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ∫ ω, ‖triJacobianSet ω T - M‖ ^ 2 ∂(gibbsMeasure N hN ε l) =
      ∫ ω, ‖triJacobian ω 0 e1 - M‖ ^ 2 ∂(gibbsMeasure N hN ε l) := by
  set P := gibbsMeasure N hN ε l
  set H₀ : Config → ℝ := fun ω ↦ ‖triJacobian ω 0 e1 - M‖ ^ 2
  have he1 : e1 ∈ ({e1, tau} : Set Plane) := by simp
  have htau : tau ∈ ({e1, tau} : Set Plane) := by simp
  have hH₀_meas : Measurable H₀ := measurable_norm_sub_sq (measurable_triJacobian 0 he1) M
  rcases (mem_allTriangles_iff T).mp hT with ⟨x, z, hz, rfl⟩
  simp_rw [triJacobianSet_openTriangle _ x hz]
  rcases hz with rfl | rfl
  · have hmp := measurePreserving_translateConfig_gibbsMeasure N hN ε l x
    simp_rw [show ∀ ω : Config, ‖triJacobian ω x e1 - M‖ ^ 2 = H₀ (translateConfig x ω) from
      fun ω ↦ by simp only [H₀, triJacobian_translateConfig x ω 0 he1, zero_add]]
    rw [← integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hH₀_meas.aestronglyMeasurable), hmp.map_eq]
  · set g : Config → Config := reflectConfig ∘ translateConfig (x + latticeElem 0 1)
    have hmp : MeasurePreserving g P P :=
      (measurePreserving_reflectConfig_gibbsMeasure N hN ε l).comp
        (measurePreserving_translateConfig_gibbsMeasure N hN ε l (x + latticeElem 0 1))
    simp_rw [show ∀ ω : Config, ‖triJacobian ω x tau - M‖ ^ 2 = H₀ (g ω) from fun ω ↦ by
      simp only [H₀, g, Function.comp_apply, triJacobian_reflectConfig_e1,
        triJacobian_translateConfig _ _ _ htau,
        show (-0 - latticeElem 0 1) + (x + latticeElem 0 1) = x by abel]]
    rw [← integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hH₀_meas.aestronglyMeasurable), hmp.map_eq]

/-- Symmetry decomposition of the expected `L²(U_N)` gradient error: for `1 ≤ N`, `0 < ε`,
`1 < l < 1 + ε`, and any `T ∈ boxTriangles N`,
`E_{P_{N, l}}[‖∇ω̂ - l • 1‖²_{L²(U_N)}] = |T_N| * λ(△_{0, 1}) * E_{P_{N, l}}[‖∇ω̂(T) - l • 1‖²]`. -/
theorem integral_gibbsMeasure_l2_eq_card_mul_area_mul_integral {N : ℕ} (hN : 1 ≤ N) {ε l : ℝ}
    (hε : 0 < ε) (hl1 : 1 < l) (hl2 : l < 1 + ε) {T : Set Plane} (hT : T ∈ boxTriangles N) :
    ∫ ω, (∫ p in closedBoxHull N,
        ‖GeometricRigidity.fderivMatrix (fderiv ℝ (affineExt ω) p) - l • 1‖ ^ 2)
      ∂(gibbsMeasure N hN ε l) =
      (boxTriangles N).card * volume.real (openTriangle 0 e1) *
        ∫ ω, ‖triJacobianSet ω T - l • 1‖ ^ 2 ∂(gibbsMeasure N hN ε l) := by
  set P := gibbsMeasure N hN ε l
  rw [show (fun ω : Config ↦ ∫ p in closedBoxHull N,
      ‖GeometricRigidity.fderivMatrix (fderiv ℝ (affineExt ω) p) - l • 1‖ ^ 2) =
    fun ω ↦ ∑ T' ∈ boxTriangles N, (√3 / 4) * ‖triJacobianSet ω T' - l • 1‖ ^ 2 from
      funext fun ω ↦ setIntegral_closedBoxHull_norm_sub_sq N ω (l • 1),
    integral_finsetSum (boxTriangles N) (fun T' hT' ↦
      (integrable_gibbsMeasure_triJacobianSet_sub_sq hN hε hl1 hl2
        (boxTriangles_subset_allTriangles N hT') (l • 1)).const_mul (√3 / 4))]
  have hterm : ∀ T' ∈ boxTriangles N,
      ∫ ω, (√3 / 4) * ‖triJacobianSet ω T' - l • 1‖ ^ 2 ∂P =
        (√3 / 4) * ∫ ω, ‖triJacobianSet ω T - l • 1‖ ^ 2 ∂P := fun T' hT' ↦ by
    rw [integral_const_mul,
      integral_gibbsMeasure_triJacobianSet_sub_sq_eq N hN ε l
        (boxTriangles_subset_allTriangles N hT') (l • 1),
      ← integral_gibbsMeasure_triJacobianSet_sub_sq_eq N hN ε l
        (boxTriangles_subset_allTriangles N hT) (l • 1)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    volume_real_openTriangle 0 (by simp)]
  ring

/-- Quantitative box-size-uniform bound on `E_{P_{N, l}}[‖∇ω̂(T) - l • 1‖²]` for `0 < ε`, `ε ≤ 1`,
`AreaLinearLowerBound ε`, `1 ≤ N`, `1 < l < 1 + ε`, and `T ∈ allTriangles`. -/
theorem integral_gibbsMeasure_triJacobianSet_sub_smul_sq_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hlin : AreaLinearLowerBound ε) {N : ℕ} (hN : 1 ≤ N) {l : ℝ} (hl1 : 1 < l)
    (hl2 : l < 1 + ε) {T : Set Plane} (hT : T ∈ allTriangles) :
    ∫ ω, ‖triJacobianSet ω T - l • 1‖ ^ 2 ∂(gibbsMeasure N hN ε l) ≤
      4 * √3 * ε * sideLengthRigidityConst * (l ^ 2 - 1) := by
  set P := gibbsMeasure N hN ε l
  let _ := isProbabilityMeasure_gibbsMeasure hN hl1 hl2
  have hT₀_mem : openTriangle 0 e1 ∈ boxTriangles N :=
    (mem_boxTriangles_iff N _).mpr ⟨0, 0, hN, hN,
      Or.inl (congrArg (openTriangle · e1) (Subtype.ext latticePt_zero).symm)⟩
  rw [integral_gibbsMeasure_triJacobianSet_sub_sq_eq N hN ε l hT (l • 1),
    ← integral_gibbsMeasure_triJacobianSet_sub_sq_eq N hN ε l
      (boxTriangles_subset_allTriangles N hT₀_mem) (l • 1)]
  have hexp_le : ∫ ω, (∫ p in closedBoxHull N,
        ‖GeometricRigidity.fderivMatrix (fderiv ℝ (affineExt ω) p) - l • 1‖ ^ 2) ∂P ≤
      4 * √3 * ε * sideLengthRigidityConst * (boxTriangles N).card *
        volume.real (openTriangle 0 e1) * (l ^ 2 - 1) := by
    calc ∫ ω, (∫ p in closedBoxHull N,
            ‖GeometricRigidity.fderivMatrix (fderiv ℝ (affineExt ω) p) - l • 1‖ ^ 2) ∂P
        ≤ ∫ _ω, (4 * √3 * ε * sideLengthRigidityConst * (boxTriangles N).card *
            volume.real (openTriangle 0 e1) * (l ^ 2 - 1)) ∂P := by
          refine integral_mono_ae (integrable_gibbsMeasure_l2_grad_sub_sq hN hε0 hl1 hl2 (l • 1))
            (integrable_const _) ?_
          filter_upwards [ae_gibbsMeasure_mem_admissiblePeriodicConfigs hN hl1 hl2] with ω hω
          exact l2_grad_sub_smul_le_card_mul_area hε0 hε1 hlin hN hl1 hl2 hω
      _ = 4 * √3 * ε * sideLengthRigidityConst * (boxTriangles N).card *
            volume.real (openTriangle 0 e1) * (l ^ 2 - 1) := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [integral_gibbsMeasure_l2_eq_card_mul_area_mul_integral hN hε0 hl1 hl2 hT₀_mem] at hexp_le
  have hpos : 0 < (boxTriangles N).card * volume.real (openTriangle 0 e1) := by
    rw [card_boxTriangles, volume_real_openTriangle 0 (by simp)]; push_cast; positivity
  exact le_of_mul_le_mul_left (by linarith) hpos

private lemma norm_sub_one_sq_le_two_mul_norm_sub_smul_sq (J : Matrix (Fin 2) (Fin 2) ℝ) (l : ℝ) :
    ‖J - 1‖ ^ 2 ≤ 2 * ‖J - l • 1‖ ^ 2 + 4 * (l - 1) ^ 2 := by
  have hsplit : J - 1 = (J - l • 1) + (l - 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [sub_smul, one_smul]; abel
  have hnorm_smul : ‖(l - 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 = 2 * (l - 1) ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Matrix.frobenius_norm_sq_fin_two]
    norm_num; ring
  have hsq : ‖J - 1‖ ^ 2 ≤ (‖J - l • 1‖ + ‖(l - 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hsplit ▸ norm_add_le _ _) 2
  nlinarith [sq_nonneg (‖J - l • 1‖ - ‖(l - 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖)]

private lemma integral_gibbsMeasure_triJacobianSet_sub_one_sq_le {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (hlin : AreaLinearLowerBound ε) {N : ℕ} (hN : 1 ≤ N) {l : ℝ}
    (hl1 : 1 < l) (hl2 : l < 1 + ε) {T : Set Plane} (hT : T ∈ allTriangles) :
    ∫ ω, ‖triJacobianSet ω T - 1‖ ^ 2 ∂(gibbsMeasure N hN ε l) ≤
      8 * √3 * ε * sideLengthRigidityConst * (l ^ 2 - 1) + 4 * (l - 1) ^ 2 := by
  let _ := isProbabilityMeasure_gibbsMeasure hN hl1 hl2
  have hint1 := integrable_gibbsMeasure_triJacobianSet_sub_sq hN hε0 hl1 hl2 hT 1
  have hintl := integrable_gibbsMeasure_triJacobianSet_sub_sq hN hε0 hl1 hl2 hT (l • 1)
  have hmono := integral_mono hint1 ((hintl.const_mul 2).add (integrable_const _))
    (fun ω ↦ norm_sub_one_sq_le_two_mul_norm_sub_smul_sq (triJacobianSet ω T) l)
  rw [integral_add' (hintl.const_mul 2) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, smul_eq_mul, one_mul] at hmono
  linarith [integral_gibbsMeasure_triJacobianSet_sub_smul_sq_le hε0 hε1 hlin hN hl1 hl2 hT]

/-- Maximum expected squared Frobenius gradient deviation from `1` over `boxTriangles N`. -/
noncomputable def boxSupExpectedGradError (N : ℕ) (hN : 1 ≤ N) (ε l : ℝ) : ℝ :=
  (boxTriangles N).sup' (by rw [← Finset.card_pos, card_boxTriangles]; positivity)
    (fun T ↦ ∫ ω, ‖triJacobianSet ω T - 1‖ ^ 2 ∂(gibbsMeasure N hN ε l))

/-- Definitional unfolding lemma for `boxSupExpectedGradError`. -/
theorem boxSupExpectedGradError_def (N : ℕ) (hN : 1 ≤ N) (ε l : ℝ) :
    boxSupExpectedGradError N hN ε l =
      (boxTriangles N).sup' (by rw [← Finset.card_pos, card_boxTriangles]; positivity)
        (fun T ↦ ∫ ω, ‖triJacobianSet ω T - 1‖ ^ 2 ∂(gibbsMeasure N hN ε l)) := rfl

/-- Supremum over all box sizes `N ≥ 1` of `boxSupExpectedGradError N hN ε l`, representing
`\sup_{N \in \mathbb{N}} \sup_{\triangle \in \mathcal{T}_N} E_{P_{N, l}}[‖∇ω̂(△) - 1‖²]`. -/
noncomputable def uniformExpectedGradError (ε l : ℝ) : ℝ :=
  sSup (Set.range fun N : {N : ℕ // 1 ≤ N} ↦ boxSupExpectedGradError N.1 N.2 ε l)

/-- Definitional unfolding lemma for `uniformExpectedGradError`. -/
theorem uniformExpectedGradError_def (ε l : ℝ) :
    uniformExpectedGradError ε l =
      sSup (Set.range fun N : {N : ℕ // 1 ≤ N} ↦ boxSupExpectedGradError N.1 N.2 ε l) := rfl

/-- For `0 < ε` and `1 < l < 1 + ε`, the range of `boxSupExpectedGradError N.1 N.2 ε l` over `N ≥ 1`
is bounded above, ensuring that `uniformExpectedGradError ε l` is a genuine supremum. -/
theorem bddAbove_range_boxSupExpectedGradError {ε l : ℝ} (hε : 0 < ε) (hl1 : 1 < l)
    (hl2 : l < 1 + ε) :
    BddAbove (Set.range fun N : {N : ℕ // 1 ≤ N} ↦ boxSupExpectedGradError N.1 N.2 ε l) := by
  refine ⟨(4 * (1 + ε) + 2) ^ 2, ?_⟩
  rintro _ ⟨⟨N, hN⟩, rfl⟩; dsimp only; rw [boxSupExpectedGradError_def]
  refine Finset.sup'_le _ _ fun T hT ↦ ?_
  set P := gibbsMeasure N hN ε l
  let _ := isProbabilityMeasure_gibbsMeasure hN hl1 hl2
  have hT_all := boxTriangles_subset_allTriangles N hT
  have hnorm_one : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
      (by rw [Matrix.frobenius_norm_sq_fin_two]; norm_num)
  calc ∫ ω, ‖triJacobianSet ω T - 1‖ ^ 2 ∂P
      ≤ ∫ _ω, (4 * (1 + ε) + 2) ^ 2 ∂P := by
        refine integral_mono_ae
          (integrable_gibbsMeasure_triJacobianSet_sub_sq hN hε hl1 hl2 hT_all 1)
          (integrable_const _) ?_
        filter_upwards [ae_gibbsMeasure_mem_admissiblePeriodicConfigs hN hl1 hl2] with ω hω
        have hbond : ∀ x y : triangularLattice, IsBond x y → ‖ω x - ω y‖ ≤ 1 + ε :=
          fun x y hxy ↦ ((hasBondLengthBounds_iff.mp hω.2.hasBondLengthBounds) x y hxy).2.le
        have hJ := norm_triJacobianSet_le_of_bond_bound (by positivity : 0 ≤ 1 + ε) hbond hT_all
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans (add_le_add hJ hnorm_one)) 2
    _ = (4 * (1 + ε) + 2) ^ 2 := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- `uniformExpectedGradError ε l` is nonnegative for all `ε, l : ℝ`. -/
theorem uniformExpectedGradError_nonneg (ε l : ℝ) : 0 ≤ uniformExpectedGradError ε l := by
  rw [uniformExpectedGradError_def]
  by_cases hbdd : BddAbove (Set.range fun N : {N : ℕ // 1 ≤ N} ↦
      boxSupExpectedGradError N.1 N.2 ε l)
  · have hT₀ : openTriangle 0 e1 ∈ boxTriangles 1 :=
      (mem_boxTriangles_iff 1 _).mpr ⟨0, 0, Nat.zero_lt_one, Nat.zero_lt_one,
        Or.inl (congrArg (openTriangle · e1) (Subtype.ext latticePt_zero).symm)⟩
    have h0_le : 0 ≤ boxSupExpectedGradError 1 le_rfl ε l := by
      rw [boxSupExpectedGradError_def]
      exact (integral_nonneg fun _ ↦ sq_nonneg _).trans (Finset.le_sup'
        (f := fun T ↦ ∫ ω, ‖triJacobianSet ω T - 1‖ ^ 2 ∂(gibbsMeasure 1 le_rfl ε l)) hT₀)
    exact h0_le.trans (le_csSup hbdd ⟨⟨1, le_rfl⟩, rfl⟩)
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Uniform finite-volume rotational symmetry breaking: for
any `ε ∈ (0, 1]` satisfying `AreaLinearLowerBound ε`, `uniformExpectedGradError ε l` converges to
`0` as `l ↓ 1`. -/
theorem tendsto_uniformExpectedGradError_nhdsWithin_one {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hlin : AreaLinearLowerBound ε) :
    Filter.Tendsto (uniformExpectedGradError ε) (𝓝[>] 1) (𝓝 0) := by
  set U : ℝ → ℝ := fun l ↦ 8 * √3 * ε * sideLengthRigidityConst * (l ^ 2 - 1) + 4 * (l - 1) ^ 2
  have hU_cont : Continuous U := by fun_prop
  have hU_lim : Filter.Tendsto U (𝓝[>] 1) (𝓝 0) := by
    simpa only [U, one_pow, sub_self, mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero] using
      (hU_cont.tendsto 1).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU_lim
    (Eventually.of_forall (uniformExpectedGradError_nonneg ε)) ?_
  filter_upwards [Ioo_mem_nhdsGT (by linarith : (1 : ℝ) < 1 + ε)] with l ⟨hl1, hl2⟩
  rw [uniformExpectedGradError_def]
  refine csSup_le ⟨boxSupExpectedGradError 1 le_rfl ε l, ⟨1, le_rfl⟩, rfl⟩ ?_
  rintro _ ⟨⟨N, hN⟩, rfl⟩; dsimp only; rw [boxSupExpectedGradError_def]
  exact Finset.sup'_le _ _ fun T hT ↦
    integral_gibbsMeasure_triJacobianSet_sub_one_sq_le hε0 hε1 hlin hN hl1 hl2
      (boxTriangles_subset_allTriangles N hT)

/-- Quantifier-explicit uniform `ε-δ` formulation of per-triangle gradient convergence as `l ↓ 1`
without supremum operators. -/
theorem tendsto_expectedGradError_uniform_in_box {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hlin : AreaLinearLowerBound ε) :
    ∀ η > 0, ∃ δ > 0, ∀ l : ℝ, 1 < l → l < 1 + δ → l < 1 + ε →
      ∀ (N : ℕ) (hN : 1 ≤ N), ∀ T ∈ boxTriangles N,
        ∫ ω, ‖triJacobianSet ω T - 1‖ ^ 2 ∂(gibbsMeasure N hN ε l) < η := by
  intro η hη
  obtain ⟨δ, hδ, hlim⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (tendsto_uniformExpectedGradError_nhdsWithin_one hε0 hε1 hlin) η hη
  refine ⟨δ, hδ, fun l hl1 hld hl2 N hN T hT ↦ ?_⟩
  have hsup_lt : uniformExpectedGradError ε l < η := by
    have h := hlim hl1 (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (uniformExpectedGradError_nonneg ε l)] at h
  have hle_box : ∫ ω, ‖triJacobianSet ω T - 1‖ ^ 2 ∂(gibbsMeasure N hN ε l) ≤
      boxSupExpectedGradError N hN ε l := by
    rw [boxSupExpectedGradError_def]
    exact Finset.le_sup'
      (f := fun T' ↦ ∫ ω, ‖triJacobianSet ω T' - 1‖ ^ 2 ∂(gibbsMeasure N hN ε l)) hT
  have hle_sup : boxSupExpectedGradError N hN ε l ≤ uniformExpectedGradError ε l := by
    rw [uniformExpectedGradError_def]
    exact le_csSup (bddAbove_range_boxSupExpectedGradError hε0 hl1 hl2) ⟨⟨N, hN⟩, rfl⟩
  exact (hle_box.trans hle_sup).trans_lt hsup_lt

/-- Unconditional existence of `ε ∈ (0, 1]` satisfying `AreaLinearLowerBound ε` and uniform
gradient convergence `Tendsto (uniformExpectedGradError ε) (𝓝[>] 1) (𝓝 0)`. -/
theorem exists_eps_tendsto_uniformExpectedGradError :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ AreaLinearLowerBound ε ∧
      Filter.Tendsto (uniformExpectedGradError ε) (𝓝[>] 1) (𝓝 0) := by
  obtain ⟨ε, hε0, hε1, hlin⟩ := exists_pos_areaLinearLowerBound
  exact ⟨ε, hε0, hε1, hlin, tendsto_uniformExpectedGradError_nhdsWithin_one hε0 hε1 hlin⟩

/-! ### 6. Explicit configuration-space and Gibbs-measure instantiation at `N = 2` -/

/-- Explicit verification that `ε = 1 / 20` satisfies `AreaLinearLowerBound (1 / 20)`. -/
theorem areaLinearLowerBound_one_div_twenty : AreaLinearLowerBound (1 / 20) := by
  rw [areaLinearLowerBound_def]; intro a₁ a₂ a₃ ha₁₀ ha₁ ha₂₀ ha₂ ha₃₀ ha₃
  set x₁ := a₁ - 1; set x₂ := a₂ - 1; set x₃ := a₃ - 1
  have hsq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_pos : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hpow : ∀ t : ℝ, 0 < t → t < 1 / 20 → (7 / 3) * t ^ 2 + 4 * t ^ 3 + t ^ 4 ≤ t := by
    intro t ht0 ht
    have h_sq : t ^ 2 ≤ (1 / 20) * t := by nlinarith
    have h_cu : t ^ 3 ≤ (1 / 400) * t := by
      have := mul_le_mul ht.le h_sq (sq_nonneg t) (by norm_num); linarith
    have h_qu : t ^ 4 ≤ (1 / 8000) * t := by
      have := mul_le_mul ht.le h_cu (by positivity) (by norm_num); linarith
    linarith
  have hlhs : (√3 + (x₁ + x₂ + x₃) / √3) ^ 2 =
      3 + 2 * (x₁ + x₂ + x₃) + (x₁ + x₂ + x₃) ^ 2 / 3 := by
    field_simp [ne_of_gt hsqrt3_pos]; rw [hsq3]; ring
  have hrad_ge : (√3 + (x₁ + x₂ + x₃) / √3) ^ 2 ≤
      (a₁ + a₂ + a₃) * (-a₁ + a₂ + a₃) * (a₁ - a₂ + a₃) * (a₁ + a₂ - a₃) := by
    have hdiff : (a₁ + a₂ + a₃) * (-a₁ + a₂ + a₃) * (a₁ - a₂ + a₃) * (a₁ + a₂ - a₃) -
        (3 + 2 * (x₁ + x₂ + x₃) + (x₁ + x₂ + x₃) ^ 2 / 3) =
      2 * (x₁ + x₂ + x₃) - (7 / 3) * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) +
        (22 / 3) * (x₁ * x₂ + x₂ * x₃ + x₃ * x₁) - 4 * (x₁ ^ 3 + x₂ ^ 3 + x₃ ^ 3) +
        4 * (x₁ * x₂ * (x₁ + x₂) + x₂ * x₃ * (x₂ + x₃) + x₃ * x₁ * (x₃ + x₁)) -
        (x₁ ^ 4 + x₂ ^ 4 + x₃ ^ 4) +
        2 * (x₁ ^ 2 * x₂ ^ 2 + x₂ ^ 2 * x₃ ^ 2 + x₃ ^ 2 * x₁ ^ 2) := by
      simp only [x₁, x₂, x₃]; ring
    have hx₁ : 0 < x₁ ∧ x₁ < 1 / 20 := ⟨by linarith, by linarith⟩
    have hx₂ : 0 < x₂ ∧ x₂ < 1 / 20 := ⟨by linarith, by linarith⟩
    have hx₃ : 0 < x₃ ∧ x₃ < 1 / 20 := ⟨by linarith, by linarith⟩
    have hp1 : 0 ≤ x₁ * x₂ + x₂ * x₃ + x₃ * x₁ := by
      linarith [mul_pos hx₁.1 hx₂.1, mul_pos hx₂.1 hx₃.1, mul_pos hx₃.1 hx₁.1]
    have hp2 : 0 ≤ x₁ * x₂ * (x₁ + x₂) + x₂ * x₃ * (x₂ + x₃) + x₃ * x₁ * (x₃ + x₁) := by
      have s1 : 0 < x₁ * x₂ * (x₁ + x₂) := mul_pos (mul_pos hx₁.1 hx₂.1) (by linarith)
      have s2 : 0 < x₂ * x₃ * (x₂ + x₃) := mul_pos (mul_pos hx₂.1 hx₃.1) (by linarith)
      have s3 : 0 < x₃ * x₁ * (x₃ + x₁) := mul_pos (mul_pos hx₃.1 hx₁.1) (by linarith)
      linarith
    have hp3 : 0 ≤ x₁ ^ 2 * x₂ ^ 2 + x₂ ^ 2 * x₃ ^ 2 + x₃ ^ 2 * x₁ ^ 2 := by positivity
    rw [hlhs]; linarith [hpow x₁ hx₁.1 hx₁.2, hpow x₂ hx₂.1 hx₂.2, hpow x₃ hx₃.1 hx₃.2]
  have hbase_nn : 0 ≤ √3 + (x₁ + x₂ + x₃) / √3 := by
    have : 0 ≤ x₁ + x₂ + x₃ := by linarith
    positivity
  have hsqrt_le := (Real.sqrt_sq hbase_nn).symm.trans_le (Real.sqrt_le_sqrt hrad_ge)
  rw [heronArea_def]
  linarith [show (1 / (4 * √3)) * (x₁ + x₂ + x₃) + √3 / 4 =
    (1 / 4) * (√3 + (x₁ + x₂ + x₃) / √3) by ring]

/-- Explicit instantiation at `N = 2` (`4` box sites, `8` box triangles, `24` periodic bond
classes), `ε = 1 / 20`, and `l = 41 / 40 ∈ (1, 1 + 1 / 20)`, simultaneously verifying
`AreaLinearLowerBound (1 / 20)`, admissibility of `scaledStandardConfig (41 / 40)` and a distinct
`SO(2)`-rotated configuration, positivity and finiteness of `refMeasure 2`, probability-measure
normalization of `gibbsMeasure 2`, and uniform gradient convergence as `l ↓ 1`. -/
theorem boxTwo_gibbsMeasure_spec :
    let hN2 : 1 ≤ 2 := by omega
    (boxLattice 2).card = 4 ∧ (boxTriangles 2).card = 8 ∧ Fintype.card (BoxBond 2) = 24 ∧
      AreaLinearLowerBound (1 / 20) ∧
      scaledStandardConfig (41 / 40) ∈ admissiblePeriodicConfigs 2 (1 / 20) (41 / 40) ∧
      (admissiblePeriodicConfigs 2 (1 / 20) (41 / 40)).Nonempty ∧
      (∃ ω ∈ admissibleConfigs (1 / 20), ω ≠ scaledStandardConfig (41 / 40)) ∧
      0 < refMeasure 2 (admissibleBoxConfigs 2 hN2 (1 / 20) (41 / 40)) ∧
      refMeasure 2 (admissibleBoxConfigs 2 hN2 (1 / 20) (41 / 40)) < ⊤ ∧
      IsProbabilityMeasure (gibbsMeasure 2 hN2 (1 / 20) (41 / 40)) ∧
      Filter.Tendsto (uniformExpectedGradError (1 / 20)) (𝓝[>] 1) (𝓝 0) := by
  dsimp only
  have hl1 : (1 : ℝ) < 41 / 40 := by norm_num
  have hl2 : (41 / 40 : ℝ) < 1 + 1 / 20 := by norm_num
  set R₉₀ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ match i, j with | 0, 0 => 0 | 0, 1 => -1 | 1, 0 => 1 | 1, 1 => 0
  have hR₉₀ : R₉₀ ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    refine ⟨?_, by rw [Matrix.det_fin_two]; simp [R₉₀]⟩
    rw [Matrix.mem_orthogonalGroup_iff']; ext i j
    fin_cases i <;> fin_cases j <;> simp [R₉₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hrot_adm :=
    rotate_mem_admissibleConfigs hR₉₀ (scaledStandardConfig_mem_admissibleConfigs hl1 hl2)
  have hrot_ne : (fun x ↦ Matrix.toEuclideanLin R₉₀ (scaledStandardConfig (41 / 40) x)) ≠
      scaledStandardConfig (41 / 40) := fun heq ↦ by
    have hx := congrArg (fun p : Plane ↦ p 0) (congrFun heq (latticeElem 1 0))
    change (R₉₀ *ᵥ (scaledStandardConfig (41 / 40) (latticeElem 1 0)).ofLp) 0 =
      scaledStandardConfig (41 / 40) (latticeElem 1 0) 0 at hx
    simp [R₉₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, latticePt_def] at hx; norm_num at hx
  exact ⟨by rw [card_boxLattice]; norm_num, by rw [card_boxTriangles]; norm_num,
    by rw [card_boxBond]; norm_num, areaLinearLowerBound_one_div_twenty,
    scaledStandardConfig_mem_admissiblePeriodicConfigs 2 hl1 hl2,
    ⟨scaledStandardConfig (41 / 40), scaledStandardConfig_mem_admissiblePeriodicConfigs 2 hl1 hl2⟩,
    ⟨_, hrot_adm, hrot_ne⟩, refMeasure_admissibleBoxConfigs_pos (by omega) hl1 hl2,
    refMeasure_admissibleBoxConfigs_lt_top (by omega) (by norm_num) (41 / 40),
    isProbabilityMeasure_gibbsMeasure (by omega) hl1 hl2,
    tendsto_uniformExpectedGradError_nhdsWithin_one (by norm_num) (by norm_num)
      areaLinearLowerBound_one_div_twenty⟩

end Papers.arxiv_1311_5523

end
