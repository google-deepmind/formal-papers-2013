module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Papers.arxiv_1310_5351.Counterexample
public import Papers.arxiv_1310_5351.Defs
public import Papers.arxiv_1310_5351.LeviAndEntropy
public import TauCeti.Geometry.Manifold.Instances.ClosedBall.Basic

import PaperLib.Analysis.Matrix.TransientGrowth.Basic
import PaperLib.Analysis.ODE.PeanoBaker.Caratheodory
import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Algebra.Lie.Killing
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Refutation of Proposition 1 (`prop:P1`) and Associated Intermediate Bounds

Proves under standard Lean axioms that all standing and local hypotheses of Proposition 1
(`prop:P1`, `Eq3.1`) — including Hurwitz stability of every mode, distinct modes, nontrivial
radical and semisimple Levi–Malcev factors, and a compact connected $C^\infty$ manifold domain
$\mathscr{X}$ smoothly embedded in $\mathbb{R}^2$ — hold jointly on the non-abelian $2 \times 2$
counterexample system `ceA`, while `IsGUES` is inhabited on a genuine two-mode Hurwitz-stable
$2 \times 2$ system with distinct modes, and establishes Case-2 refutations of Proposition 1
(`prop:P1`, under both existential and universal switching quantification), (`Eq3.5`), and
(`Eq3.3`).

## Main declarations

- `Papers.arxiv_1310_5351.exists_switchedSystem_nonVacuity`: non-vacuity witness showing both
  that all standing and local hypotheses of Proposition 1 hold jointly on `(ceA, ceUnitBall)` and
  that `IsGUES` is inhabited on a genuine two-mode `2 × 2` system with distinct Hurwitz modes.
- `Papers.arxiv_1310_5351.proposition1_literal_refuted`,
  `Papers.arxiv_1310_5351.not_proposition1_literal`: refutation of the literal statement of
  Proposition 1 (`prop:P1`, `Eq3.1`).
- `Papers.arxiv_1310_5351.proposition1_forall_switching_refuted`,
  `Papers.arxiv_1310_5351.not_proposition1_forall_switching`: stronger refutation showing
  Proposition 1 still fails when (`Eq3.1`) holds for every admissible switching signal `σ`.
- `Papers.arxiv_1310_5351.eq_3_5_refuted`, `Papers.arxiv_1310_5351.eq_3_3_refuted`:
  standard-Lean-axioms refutations of the intermediate criteria (`Eq3.5`) and (`Eq3.3`).

## Source correspondence

Disproves Proposition 1 (`prop:P1`, `Eq3.1`–`Eq3.5`, `main.tex:242-274`) of
`main.tex` (`arXiv:1310.5351`). No downstream compiled results
depend on Proposition 1.

## Formalization Notes

See `README.md#formalization-notes` for full mathematical documentation of the refutation.
-/

public section

namespace Papers.arxiv_1310_5351

open Filter MeasureTheory Set
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator Topology

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Non-vacuity witness and Case-2 refutations of Proposition 1 (`prop:P1`) -/

section RefutationTheorems

private lemma ceA_semisimple_nontrivial_short :
    ∃ h : LieSubalgebra ℝ (generatedLieAlgebra ceA),
      LieAlgebra.IsSemisimple ℝ h ∧
      Nontrivial h ∧
      IsCompl (LieAlgebra.radical ℝ (generatedLieAlgebra ceA)).toSubmodule h.toSubmodule ∧
      (∀ p, ∃ y : h, (y : Matrix (Fin 2) (Fin 2) ℝ) = ceAh p) := by
  rcases ceA_semisimple_nontrivial with ⟨h, hss, hnt, hcomp, _, _, hy⟩
  exact ⟨h, hss, hnt, hcomp, hy⟩

/-- **Standing-hypothesis non-vacuity witness**:
1. Every standing and local hypothesis of Section 2 and Proposition 1 (distinct modes,
   `∀ p, (A p).IsHurwitzStable`, `IsLeviMalcevDecomp A A_m A_h` with nontrivial radical and
   nontrivial semisimple complement, compact connected $C^\infty$ manifold `X` smoothly embedded in
   $\mathbb{R}^2$ with nonempty interior, compact subset `K ⊆ X` with nonempty interior, admissible
   switching `σ`, and the entropy strict inequality `Eq3.1`) holds simultaneously on `ceA` and
   `ceUnitBall`.
2. Conversely, `IsGUES` is genuinely inhabited on a $2 \times 2$ switched system with distinct
   Hurwitz-stable modes `B 0 ≠ B 1`. -/
theorem exists_switchedSystem_nonVacuity :
    (∃ (A A_m A_h : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
        (X K : Set (EuclideanSpace ℝ (Fin 2))) (σ : ℝ → Fin 2)
        (_ : ChartedSpace (EuclideanHalfSpace 2) X),
      (∃ p q, A p ≠ A q) ∧
      (∀ p, (A p).IsHurwitzStable) ∧
      IsLeviMalcevDecomp A A_m A_h ∧
      Nontrivial (LieAlgebra.radical ℝ (generatedLieAlgebra A)) ∧
      (∃ h : LieSubalgebra ℝ (generatedLieAlgebra A),
        LieAlgebra.IsSemisimple ℝ h ∧ Nontrivial h ∧
        IsCompl (LieAlgebra.radical ℝ (generatedLieAlgebra A)).toSubmodule h.toSubmodule ∧
        (∀ p, ∃ y : h, (y : Matrix (Fin 2) (Fin 2) ℝ) = A_h p)) ∧
      IsManifold (𝓡∂ 2) (∞ : ℕ∞ω) X ∧
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (∞ : ℕ∞ω)
        (Subtype.val : X → EuclideanSpace ℝ (Fin 2)) ∧
      IsCompact X ∧ IsConnected X ∧ (interior X).Nonempty ∧
      IsCompact K ∧ K ⊆ X ∧ K.Nonempty ∧ (interior K).Nonempty ∧
      IsAdmissibleSwitching σ ∧
      (∀ p, topologicalEntropy (evolOp A_h σ) X K <
        ((-(A_m p).spectralAbscissa : ℝ) : EReal))) ∧
    (∃ B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ,
      (∃ p q, B p ≠ B q) ∧ (∀ p, (B p).IsHurwitzStable) ∧ IsGUES B) := by
  refine ⟨⟨ceA, ceAm, ceAh, ceUnitBall, ceUnitBall, (fun _ ↦ 0), instChartedSpaceCeUnitBall,
    ⟨0, 1, ceA_mode_ne⟩, ceA_isHurwitzStable, ceA_isLeviMalcevDecomp, ceA_radical_nontrivial,
    ceA_semisimple_nontrivial_short, ceUnitBall_isManifold, ceUnitBall_contMDiff_subtypeVal,
    ceUnitBall_isCompact, ceUnitBall_isConnected, ceUnitBall_interior_nonempty,
    ceUnitBall_isCompact, Subset.rfl, ceUnitBall_nonempty, ceUnitBall_interior_nonempty,
    isAdmissibleSwitching_const 0, fun p ↦ ?_⟩, ?_⟩
  · rw [topologicalEntropy_ceA_const0_unitBall, spectralAbscissa_ceAm p]
    rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]
    norm_num
  · let c : Fin 2 → ℝ := fun p ↦ if p = 0 then -1 else -2
    let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun p ↦ c p • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    have hB_ne : B 0 ≠ B 1 := by
      intro h
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
      simp [B, c] at h00
    have hB_stab : ∀ p, (B p).IsHurwitzStable := fun p ↦ by
      rw [Matrix.isHurwitzStable_fin_two_iff]
      fin_cases p <;> simp [B, c, Matrix.det_fin_two]
    refine ⟨B, ⟨0, 1, hB_ne⟩, hB_stab, ?_⟩
    rw [isGUES_iff]
    refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩
    intro σ hσ x₀ t ht
    let θ : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, c (σ s)
    let Z : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun r ↦ Real.exp (θ r) • 1
    have hθ_int_all : IntervalIntegrable (fun s ↦ c (σ s)) volume 0 t :=
      (isAdmissibleSwitching_iff.mp hσ t ht).intervalIntegrable ht fun _ ↦ continuousOn_const
    have hθ_cont : ContinuousOn θ (Icc 0 t) := by
      have hprim := intervalIntegral.continuousOn_primitive_interval' hθ_int_all left_mem_uIcc
      rwa [uIcc_of_le ht] at hprim
    have hZ_cont_pi : ContinuousOn Z (Icc 0 t) :=
      (Real.continuous_exp.comp_continuousOn hθ_cont).smul continuousOn_const
    have hev_eq : evolOp B σ t = Z t := by
      let _ : TopologicalSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
        Matrix.linftyOpTopologicalSpace (Fin 2) (Fin 2) ℝ
      have hcontZ_l : ContinuousOn Z (Icc 0 t) := by
        convert hZ_cont_pi
        exact (Matrix.linftyOpTopologicalSpace_eq (Fin 2) (Fin 2) ℝ).symm
      have hZ_bp := PeanoBaker.isBoundedIntegrableOn_of_continuousOn ht hcontZ_l
      have hbp := isBoundedIntegrableOn_switchedMatrixPath B hσ ht
      have hBZ_bp := hbp.mul hZ_bp
      have hcont1 : ContinuousOn (evolOp B σ) (Icc 0 t) := by
        have h : evolOp B σ = TauCeti.dysonSeriesLeft (switchedMatrixPath B σ) :=
          funext (evolOp_def B σ)
        rw [h]
        exact PeanoBaker.continuousOn_dysonSeriesLeft_of_isBoundedIntegrableOn hbp
      have hZ_int : ∀ r ∈ Icc 0 t,
          Z r = Z 0 + ∫ s in (0 : ℝ)..r, switchedMatrixPath B σ s * Z s := by
        intro r hr
        rcases eq_or_lt_of_le hr.1 with rfl | hr0
        · simp [Z, θ]
        obtain ⟨Q, hQ⟩ := (isAdmissibleSwitching_iff.mp hσ) r hr.1
        have hcont_Zr : ContinuousOn Z (Icc 0 r) :=
          hcontZ_l.mono (Icc_subset_Icc_right hr.2)
        have hint_r : IntervalIntegrable (fun s ↦ switchedMatrixPath B σ s * Z s) volume 0 r :=
          hBZ_bp.intervalIntegrable_of_mem (left_mem_Icc.mpr ht) hr
        have hderiv_r : ∀ s ∈ Ioo 0 r \ (Q : Set ℝ),
            HasDerivAt Z (switchedMatrixPath B σ s * Z s) s := by
          intro s hs
          have hloc := hQ s hs
          have hcont_c : ContinuousAt (fun u ↦ c (σ u)) s :=
            ContinuousAt.congr (continuousAt_const : ContinuousAt (fun _ ↦ c (σ s)) s)
              (by filter_upwards [hloc] with u hu; simp [hu])
          have hθ_int_r : IntervalIntegrable (fun u ↦ c (σ u)) volume 0 r :=
            hθ_int_all.mono_set (by
              rw [uIcc_of_le hr0.le, uIcc_of_le ht]
              exact Icc_subset_Icc_right hr.2)
          have hθ_d : HasDerivAt θ (c (σ s)) s := by
            refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ hcont_c
            · exact hθ_int_r.mono_set (by
                rw [uIcc_of_le hs.1.1.le, uIcc_of_le hr0.le]
                exact Icc_subset_Icc_right hs.1.2.le)
            · have hint_ioo : IntegrableOn (fun u ↦ c (σ u)) (Ioo 0 r) volume :=
                hθ_int_r.1.mono_set Ioo_subset_Ioc_self
              exact AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
                hint_ioo.aestronglyMeasurable (isOpen_Ioo.mem_nhds hs.1)
          have hexp_d := (Real.hasDerivAt_exp (θ s)).comp s hθ_d
          have hZ_d := hexp_d.smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)
          refine hZ_d.congr_deriv ?_
          rw [switchedMatrixPath_apply]
          change (Real.exp (θ s) * c (σ s)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
            (c (σ s) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
              (Real.exp (θ s) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          rw [smul_mul_smul_comm, mul_one, mul_comm]
        have hftc := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le Z
          (fun s ↦ switchedMatrixPath B σ s * Z s) hr0.le Q.countable_toSet hcont_Zr hderiv_r
          hint_r
        rw [hftc]
        abel
      exact PeanoBaker.eqOn_of_hasDeriv_mul_left_of_isBoundedIntegrableOn hbp hcont1 hcontZ_l
        (by simp [Z, θ])
        (fun r hr ↦ by
          simpa only [evolOp_zero, switchedMatrixPath_apply] using
            evolOp_eq_one_add_integral B hσ ht hr)
        hZ_int ⟨ht, le_rfl⟩
    have hθ_le : θ t ≤ -t := by
      have hmono := intervalIntegral.integral_mono_on ht hθ_int_all intervalIntegrable_const
        fun s _ ↦ show c (σ s) ≤ (-1 : ℝ) by
          generalize hq : σ s = q
          fin_cases q <;> norm_num [c]
      simpa [θ] using hmono
    rw [hev_eq]
    simp only [Z, map_smul, map_one, FunLike.coe_smul, Pi.smul_apply, one_apply_eq_self,
      norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul, neg_one_mul]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hθ_le) (norm_nonneg x₀)

/-- **Literal refutation of Proposition 1 (`prop:P1`, `Eq3.1`)**:
there exists a Hurwitz-stable switched system `ceA` with distinct modes admitting a nontrivial
Levi–Malcev decomposition `ceAm + ceAh`, a compact connected $2$-dimensional $C^\infty$ manifold
`X = ceUnitBall` smoothly embedded in $\mathbb{R}^2$, compact subset `K = ceUnitBall`, and an
admissible switching signal `σ ≡ 0` satisfying `h(K, Φ^h_σ) = 0 < 1/10 = -bar_lam_p^m` for all
`p`, yet `¬ IsGUES ceA`. -/
theorem proposition1_literal_refuted :
    ∃ (A A_m A_h : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (X K : Set (EuclideanSpace ℝ (Fin 2))) (σ : ℝ → Fin 2)
      (_ : ChartedSpace (EuclideanHalfSpace 2) X),
      (∃ p q, A p ≠ A q) ∧
      (∀ p, (A p).IsHurwitzStable) ∧
      IsLeviMalcevDecomp A A_m A_h ∧
      Nontrivial (LieAlgebra.radical ℝ (generatedLieAlgebra A)) ∧
      (∃ h : LieSubalgebra ℝ (generatedLieAlgebra A),
        LieAlgebra.IsSemisimple ℝ h ∧ Nontrivial h ∧
        IsCompl (LieAlgebra.radical ℝ (generatedLieAlgebra A)).toSubmodule h.toSubmodule ∧
        (∀ p, ∃ y : h, (y : Matrix (Fin 2) (Fin 2) ℝ) = A_h p)) ∧
      IsManifold (𝓡∂ 2) (∞ : ℕ∞ω) X ∧
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (∞ : ℕ∞ω)
        (Subtype.val : X → EuclideanSpace ℝ (Fin 2)) ∧
      IsCompact X ∧ IsConnected X ∧ (interior X).Nonempty ∧
      IsCompact K ∧ K ⊆ X ∧ K.Nonempty ∧ (interior K).Nonempty ∧
      IsAdmissibleSwitching σ ∧
      (∀ p, topologicalEntropy (evolOp A_h σ) X K <
        ((-(A_m p).spectralAbscissa : ℝ) : EReal)) ∧
      ¬ IsGUES A :=
  ⟨ceA, ceAm, ceAh, ceUnitBall, ceUnitBall, (fun _ ↦ 0), instChartedSpaceCeUnitBall,
    ⟨0, 1, ceA_mode_ne⟩, ceA_isHurwitzStable, ceA_isLeviMalcevDecomp, ceA_radical_nontrivial,
    ceA_semisimple_nontrivial_short, ceUnitBall_isManifold, ceUnitBall_contMDiff_subtypeVal,
    ceUnitBall_isCompact, ceUnitBall_isConnected, ceUnitBall_interior_nonempty,
    ceUnitBall_isCompact, Subset.rfl, ceUnitBall_nonempty, ceUnitBall_interior_nonempty,
    isAdmissibleSwitching_const 0,
    fun p ↦ by
      rw [topologicalEntropy_ceA_const0_unitBall, spectralAbscissa_ceAm p, ← EReal.coe_zero,
        EReal.coe_lt_coe_iff]
      norm_num,
    not_isGUES_ceA⟩

/-- Negated universal form of Proposition 1 (`prop:P1`). -/
theorem not_proposition1_literal :
    ¬ (∀ (P ι : Type) [Finite P] [Nonempty P] [Fintype ι] [DecidableEq ι] [Nonempty ι]
        (A A_m A_h : P → Matrix ι ι ℝ) (X K : Set (EuclideanSpace ℝ ι))
        [ChartedSpace (EuclideanHalfSpace (Fintype.card ι)) X] (σ : ℝ → P),
        (∃ p q, A p ≠ A q) →
        (∀ p, (A p).IsHurwitzStable) →
        IsLeviMalcevDecomp A A_m A_h →
        Nontrivial (LieAlgebra.radical ℝ (generatedLieAlgebra A)) →
        (∃ h : LieSubalgebra ℝ (generatedLieAlgebra A),
          LieAlgebra.IsSemisimple ℝ h ∧ Nontrivial h ∧
          IsCompl (LieAlgebra.radical ℝ (generatedLieAlgebra A)).toSubmodule h.toSubmodule ∧
          (∀ p, ∃ y : h, (y : Matrix ι ι ℝ) = A_h p)) →
        IsManifold (𝓡∂ (Fintype.card ι)) (∞ : ℕ∞ω) X →
        ContMDiff (𝓡∂ (Fintype.card ι)) 𝓘(ℝ, EuclideanSpace ℝ ι) (∞ : ℕ∞ω)
          (Subtype.val : X → EuclideanSpace ℝ ι) →
        IsCompact X → IsConnected X → (interior X).Nonempty →
        IsCompact K → K ⊆ X → K.Nonempty → (interior K).Nonempty →
        IsAdmissibleSwitching σ →
        (∀ p, topologicalEntropy (evolOp A_h σ) X K <
          ((-(A_m p).spectralAbscissa : ℝ) : EReal)) →
        IsGUES A) := by
  intro hprop
  obtain ⟨A, A_m, A_h, X, K, σ, hcs, hne, hstab, hdecomp, hrad, hss, hman, hcont, hX, hXconn,
    hXint, hK, hKX, hKne, hKint, hσ, hent, hnG⟩ := proposition1_literal_refuted
  let _ : ChartedSpace (EuclideanHalfSpace (Fintype.card (Fin 2))) X := hcs
  exact hnG (hprop (Fin 2) (Fin 2) A A_m A_h X K σ hne hstab hdecomp hrad hss hman hcont hX
    hXconn hXint hK hKX hKne hKint hσ hent)

/-- **Universal-switching refutation of Proposition 1 (`prop:P1`)**: even when (`Eq3.1`) is
required for **every** admissible switching signal `σ` simultaneously (taking `K = {0} ⊆ ceUnitBall`
compact and nonempty), all hypotheses of Proposition 1 hold on `(ceA, ceUnitBall)` while
`¬ IsGUES ceA`. -/
theorem proposition1_forall_switching_refuted :
    ∃ (A A_m A_h : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (X K : Set (EuclideanSpace ℝ (Fin 2)))
      (_ : ChartedSpace (EuclideanHalfSpace 2) X),
      (∃ p q, A p ≠ A q) ∧
      (∀ p, (A p).IsHurwitzStable) ∧
      IsLeviMalcevDecomp A A_m A_h ∧
      Nontrivial (LieAlgebra.radical ℝ (generatedLieAlgebra A)) ∧
      (∃ h : LieSubalgebra ℝ (generatedLieAlgebra A),
        LieAlgebra.IsSemisimple ℝ h ∧ Nontrivial h ∧
        IsCompl (LieAlgebra.radical ℝ (generatedLieAlgebra A)).toSubmodule h.toSubmodule ∧
        (∀ p, ∃ y : h, (y : Matrix (Fin 2) (Fin 2) ℝ) = A_h p)) ∧
      IsManifold (𝓡∂ 2) (∞ : ℕ∞ω) X ∧
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (∞ : ℕ∞ω)
        (Subtype.val : X → EuclideanSpace ℝ (Fin 2)) ∧
      IsCompact X ∧ IsConnected X ∧ (interior X).Nonempty ∧
      IsCompact K ∧ K ⊆ X ∧ K.Nonempty ∧
      (∀ σ : ℝ → Fin 2, IsAdmissibleSwitching σ →
        ∀ p, topologicalEntropy (evolOp A_h σ) X K <
          ((-(A_m p).spectralAbscissa : ℝ) : EReal)) ∧
      ¬ IsGUES A :=
  ⟨ceA, ceAm, ceAh, ceUnitBall, {(0 : EuclideanSpace ℝ (Fin 2))}, instChartedSpaceCeUnitBall,
    ⟨0, 1, ceA_mode_ne⟩, ceA_isHurwitzStable, ceA_isLeviMalcevDecomp, ceA_radical_nontrivial,
    ceA_semisimple_nontrivial_short, ceUnitBall_isManifold, ceUnitBall_contMDiff_subtypeVal,
    ceUnitBall_isCompact, ceUnitBall_isConnected, ceUnitBall_interior_nonempty,
    isCompact_singleton, Set.singleton_subset_iff.mpr zero_mem_ceUnitBall,
    Set.singleton_nonempty 0,
    fun σ _ p ↦ by
      rw [topologicalEntropy_singleton_zero, spectralAbscissa_ceAm p, ← EReal.coe_zero,
        EReal.coe_lt_coe_iff]
      norm_num,
    not_isGUES_ceA⟩

/-- Negated universal-switching form of Proposition 1 (`prop:P1`). -/
theorem not_proposition1_forall_switching :
    ¬ (∀ (P ι : Type) [Finite P] [Nonempty P] [Fintype ι] [DecidableEq ι] [Nonempty ι]
        (A A_m A_h : P → Matrix ι ι ℝ) (X K : Set (EuclideanSpace ℝ ι))
        [ChartedSpace (EuclideanHalfSpace (Fintype.card ι)) X],
        (∃ p q, A p ≠ A q) →
        (∀ p, (A p).IsHurwitzStable) →
        IsLeviMalcevDecomp A A_m A_h →
        Nontrivial (LieAlgebra.radical ℝ (generatedLieAlgebra A)) →
        (∃ h : LieSubalgebra ℝ (generatedLieAlgebra A),
          LieAlgebra.IsSemisimple ℝ h ∧ Nontrivial h ∧
          IsCompl (LieAlgebra.radical ℝ (generatedLieAlgebra A)).toSubmodule h.toSubmodule ∧
          (∀ p, ∃ y : h, (y : Matrix ι ι ℝ) = A_h p)) →
        IsManifold (𝓡∂ (Fintype.card ι)) (∞ : ℕ∞ω) X →
        ContMDiff (𝓡∂ (Fintype.card ι)) 𝓘(ℝ, EuclideanSpace ℝ ι) (∞ : ℕ∞ω)
          (Subtype.val : X → EuclideanSpace ℝ ι) →
        IsCompact X → IsConnected X → (interior X).Nonempty →
        IsCompact K → K ⊆ X → K.Nonempty →
        (∀ σ : ℝ → P, IsAdmissibleSwitching σ →
          ∀ p, topologicalEntropy (evolOp A_h σ) X K <
            ((-(A_m p).spectralAbscissa : ℝ) : EReal)) →
        IsGUES A) := by
  intro hprop
  obtain ⟨A, A_m, A_h, X, K, hcs, hne, hstab, hdecomp, hrad, hss, hman, hcont, hX, hXconn,
    hXint, hK, hKX, hKne, hent, hnG⟩ := proposition1_forall_switching_refuted
  let _ : ChartedSpace (EuclideanHalfSpace (Fintype.card (Fin 2))) X := hcs
  exact hnG (hprop (Fin 2) (Fin 2) A A_m A_h X K hne hstab hdecomp hrad hss hman hcont hX hXconn
    hXint hK hKX hKne hent)

/-- **Refutation of (`Eq3.5`) (`main.tex:265-268`)**: for `ceA` (with distinct Hurwitz modes and
nontrivial Levi–Malcev factors) and **every** admissible switching signal `σ`,
$\bar{\lambda}_p^{\mathfrak{m}} + {\lambda_p^{\mathfrak{h}}}^* = -1/10 < 0$ for all `p`, yet
`¬ IsGUES ceA`. -/
theorem eq_3_5_refuted :
    ∃ (A A_m A_h : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      (∃ p q, A p ≠ A q) ∧
      (∀ p, (A p).IsHurwitzStable) ∧
      IsLeviMalcevDecomp A A_m A_h ∧
      Nontrivial (LieAlgebra.radical ℝ (generatedLieAlgebra A)) ∧
      (∃ h : LieSubalgebra ℝ (generatedLieAlgebra A),
        LieAlgebra.IsSemisimple ℝ h ∧ Nontrivial h ∧
        IsCompl (LieAlgebra.radical ℝ (generatedLieAlgebra A)).toSubmodule h.toSubmodule ∧
        (∀ p, ∃ y : h, (y : Matrix (Fin 2) (Fin 2) ℝ) = A_h p)) ∧
      (∀ σ : ℝ → Fin 2, IsAdmissibleSwitching σ →
        ∀ p, ((A_m p).spectralAbscissa : EReal) + charLyapunovExp (evolOp A_h σ) < 0) ∧
      ¬ IsGUES A :=
  ⟨ceA, ceAm, ceAh, ⟨0, 1, ceA_mode_ne⟩, ceA_isHurwitzStable, ceA_isLeviMalcevDecomp,
    ceA_radical_nontrivial, ceA_semisimple_nontrivial_short,
    fun σ hσ p ↦ by
      have htr : ∀ q, (ceAh q).trace = 0 := trace_eq_zero_of_leviMalcev ceA_isLeviMalcevDecomp
      rw [charLyapunovExp_semisimple_eq_zero htr hσ, add_zero, spectralAbscissa_ceAm p,
        ← EReal.coe_zero, EReal.coe_lt_coe_iff]
      norm_num,
    not_isGUES_ceA⟩

/-- **Refutation of (`Eq3.3`) (`main.tex:253-257`)**: there exists a $1$-mode Hurwitz-stable system
`B` (`[[-1, 10], [0, -1]]`) with Levi–Malcev decomposition `B = B + 0` (solvable Lie algebra),
initial state `x₀`, and admissible switching `σ ≡ 0` whose radical evolution violates the norm
bound $\lVert \Phi^{\mathfrak{m}}(t) x_0 \rVert \le e^{\bar{\lambda}_p^{\mathfrak{m}} t}
\lVert x_0 \rVert$ for **every** $t > 0$. -/
theorem eq_3_3_refuted :
    ∃ (B B_m B_h : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ)
      (σ : ℝ → Fin 1) (x₀ : EuclideanSpace ℝ (Fin 2)),
      (∀ p, (B p).IsHurwitzStable) ∧
      IsLeviMalcevDecomp B B_m B_h ∧
      IsAdmissibleSwitching σ ∧
      ∀ t : ℝ, 0 < t →
        Real.exp ((B_m 0).spectralAbscissa * t) * ‖x₀‖ <
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (evolOpM B_m B_h σ t) x₀‖ := by
  let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 1 10
  let B0 : Matrix (Fin 2) (Fin 2) ℝ := (-1 : Matrix (Fin 2) (Fin 2) ℝ) + N
  let B : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ B0
  let B_h : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
  have hBstab : ∀ p : Fin 1, (B p).IsHurwitzStable := fun _ ↦ by
    rw [Matrix.isHurwitzStable_fin_two_iff]
    simp [B, B0, N, Matrix.det_fin_two]
  have hB_decomp : IsLeviMalcevDecomp B B B_h := by
    let 𝔤 := generatedLieAlgebra B
    have hab : IsLieAbelian 𝔤 := by
      refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
      have hspan : ∀ z ∈ 𝔤, ∃ c : ℝ, z = c • B0 := by
        intro z hz
        dsimp only [𝔤] at hz
        rw [generatedLieAlgebra_def] at hz
        induction hz using LieSubalgebra.lieSpan_induction with
        | mem u hu =>
          rcases hu with ⟨_, rfl⟩
          exact ⟨1, by simp [B]⟩
        | zero => exact ⟨0, by simp⟩
        | add _ _ _ _ ih1 ih2 =>
          rcases ih1 with ⟨c1, rfl⟩
          rcases ih2 with ⟨c2, rfl⟩
          exact ⟨c1 + c2, (add_smul c1 c2 B0).symm⟩
        | smul r _ _ ih =>
          rcases ih with ⟨c, rfl⟩
          exact ⟨r * c, smul_smul r c B0⟩
        | lie _ _ _ _ ih1 ih2 =>
          rcases ih1 with ⟨c1, rfl⟩
          rcases ih2 with ⟨c2, rfl⟩
          exact ⟨0, by simp [smul_lie, lie_smul]⟩
      obtain ⟨c1, hc1⟩ := hspan x hx
      obtain ⟨c2, hc2⟩ := hspan y hy
      apply Subtype.ext
      change ⁅x, y⁆ = 0
      rw [hc1, hc2, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
    have hrad : LieAlgebra.radical ℝ 𝔤 = ⊤ :=
      let _ := hab
      LieAlgebra.radical_eq_top_of_isSolvable ℝ 𝔤
    have hkill : LieAlgebra.IsKilling ℝ (⊥ : LieSubalgebra ℝ 𝔤) := by
      refine ⟨le_antisymm (fun x _ ↦ ?_) bot_le⟩
      have hx0 : x = 0 := Subtype.ext ((LieSubalgebra.mem_bot x.1).mp x.2)
      rw [hx0]
      exact zero_mem _
    have hss : LieAlgebra.IsSemisimple ℝ (⊥ : LieSubalgebra ℝ 𝔤) :=
      let _ := hkill; inferInstance
    rw [isLeviMalcevDecomp_def]
    refine ⟨⊥, hss, ?_, fun _ ↦ by simp [B_h],
      fun p ↦ ⟨⟨⟨B p, mem_generatedLieAlgebra B p⟩,
        by rw [hrad]; exact LieSubmodule.mem_top _⟩, rfl⟩,
      fun _ ↦ ⟨0, rfl⟩⟩
    rw [hrad, LieSubmodule.top_toSubmodule, LieSubalgebra.bot_toSubmodule]
    exact isCompl_top_bot
  have hspec_B0 : (B 0).spectralAbscissa = -1 := by
    have hchar : (B 0).charpoly =
        (Polynomial.X + Polynomial.C (1 : ℝ)) ^ 2 := by
      rw [Matrix.charpoly_fin_two]
      simp [B, B0, N, Matrix.det_fin_two, map_ofNat]
      ring
    rw [Matrix.spectralAbscissa_real_eq_sSup_charpoly, hchar]
    have hroots : {z : ℂ | Polynomial.aeval z ((Polynomial.X + Polynomial.C (1 : ℝ)) ^ 2) = 0} =
        {(-1 : ℂ)} := by
      ext z
      simp [map_pow, map_add, add_eq_zero_iff_eq_neg]
    rw [hroots, Set.image_singleton, Complex.neg_re, Complex.one_re, csSup_singleton]
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hx0_norm : ‖x₀‖ = 1 := by simp [x₀]
  refine ⟨B, B, B_h, (fun _ ↦ 0), x₀, hBstab, hB_decomp, isAdmissibleSwitching_const 0,
    fun t ht ↦ ?_⟩
  have hN2 : N ^ 2 = 0 := by
    rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N, Matrix.mul_apply, Fin.sum_univ_two]
  have hev_m : evolOpM B B_h (fun _ ↦ 0) t = Real.exp (-t) • (1 + t • N) := by
    have hconj : conjRadicalPath B B_h (fun _ ↦ 0) = fun _ ↦ B0 := by
      ext s i j
      have hBh : ∀ r, evolOp B_h (fun _ ↦ 0) r = 1 := fun r ↦ by
        rw [evolOp_const]
        simp [B_h]
      simp [conjRadicalPath_apply, hBh, B]
    have hsw : switchedMatrixPath B (fun _ ↦ 0) = fun _ ↦ B0 :=
      funext fun _ ↦ switchedMatrixPath_apply B _ _
    rw [evolOpM_def, hconj, ← hsw, ← evolOp_def, evolOp_const]
    have hB0_eq : B0 = (-1 : Matrix (Fin 2) (Fin 2) ℝ) + N := rfl
    have hsplit : t • B0 = (-t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + t • N := by
      rw [hB0_eq, smul_add, smul_neg, neg_smul]
    have hcomm : Commute ((-t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (t • N) :=
      ((Commute.one_left N).smul_left (-t)).smul_right t
    rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm]
    have hexp1 : NormedSpace.exp ((-t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        Real.exp (-t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      have hdiag : (-t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal (fun _ ↦ -t) := by
        ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
      rw [hdiag, Matrix.exp_diagonal]
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, Real.exp_eq_exp_ℝ]
    have hexpN : NormedSpace.exp (t • N) = 1 + t • N := by
      have hS2 : (t • N) ^ 2 = 0 := by simp [smul_pow, hN2]
      have hSk : ∀ k : ℕ, 2 ≤ k → ((Nat.factorial k : ℝ)⁻¹) • (t • N) ^ k = 0 := by
        intro k hk
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
        rw [pow_add, hS2, mul_zero, smul_zero]
      rw [NormedSpace.exp_eq_tsum ℝ]
      dsimp only
      rw [tsum_eq_sum (s := Finset.range 2) fun k hk ↦ hSk k (by
        simp only [Finset.mem_range, not_lt] at hk; exact hk)]
      simp [Finset.sum_range_succ]
    rw [hexp1, hexpN, smul_mul_assoc, one_mul]
  rw [hspec_B0, hx0_norm, mul_one, hev_m, map_smul, FunLike.coe_smul, Pi.smul_apply,
    norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-t))]
  have h1 : 1 < ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (1 + t • N) x₀‖ := by
    have hsq : 1 < ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (1 + t • N) x₀‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0 : (Matrix.toEuclideanCLM (𝕜 := ℝ) (1 + t • N) x₀).ofLp 0 = 10 * t := by
        simp [x₀, N, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, EuclideanSpace.single]
        ring
      have h1_c : (Matrix.toEuclideanCLM (𝕜 := ℝ) (1 + t • N) x₀).ofLp 1 = 1 := by
        simp [x₀, N, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, EuclideanSpace.single]
      rw [h0, h1_c]
      simp only [Real.norm_eq_abs, sq_abs, one_pow]
      nlinarith [sq_pos_of_pos ht]
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) (1 + t • N) x₀)]
  simpa [neg_one_mul] using mul_lt_mul_of_pos_left h1 (Real.exp_pos (-t))

end RefutationTheorems

end Papers.arxiv_1310_5351
