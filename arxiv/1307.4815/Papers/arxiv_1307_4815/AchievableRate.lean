module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongpeng Wu, Chengshan Xiao, Xiqi Gao, John
   D. Matyjas, Zhi Ding, "Linear Precoder Design for MIMO Interference Channels with
   Finite-Alphabet Signaling", arXiv:1307.4815 (v1), https://arxiv.org/abs/1307.4815, DOI:
   https://doi.org/10.1109/TCOMM.2013.072213.130132. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import PaperLib.InformationTheory.KullbackLeibler.GreedyMixture
public import PaperLib.InformationTheory.Entropy.Differential
public import Papers.arxiv_1307_4815.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Achievable Finite-Alphabet Rates for K-User MIMO Interference Channels

This module formalizes Proposition 1 of Yongpeng Wu, Chengshan Xiao, Xiqi Gao, John D. Matyjas,
and Zhi Ding, *Linear Precoder Design for MIMO Interference Channels with Finite-Alphabet
Signaling*, `arXiv:1307.4815v1`: the exact explicit expression for the per-user mutual
information $R_{j,\mathrm{finite}}$ under independent uniform discrete constellation inputs and
proper circularly symmetric complex Gaussian noise $\mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I})$,
its two-user specialization, and fundamental nonnegativity and constellation-capacity bounds,
all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1307_4815.finiteUserOutputPDFReal`: exact conditional output mixture density
  $p(\mathbf{y}_j \mid \mathbf{x}_{j,m_j})$ relative to Lebesgue volume on
  $\mathbb{C}^{N_{r_j}}$.
- `Papers.arxiv_1307_4815.finiteMarginalOutputPDFReal`: exact marginal output mixture density
  $p(\mathbf{y}_j)$ relative to Lebesgue volume on $\mathbb{C}^{N_{r_j}}$.
- `Papers.arxiv_1307_4815.finiteMutualInfoRate_eq_finiteUserRate`: **Proposition 1**, proving
  from canonical `InformationTheory.mutualInfo` that the finite-alphabet mutual information
  $I(\mathbf{y}_j; \mathbf{x}_j)$ in bits equals `finiteUserRate ch fc G σSq j`.
- `Papers.arxiv_1307_4815.finiteUserRate_twoUser_zero`,
  `Papers.arxiv_1307_4815.finiteUserRate_twoUser_one`: exact two-user explicit simplifications
  for $K = 2$ (`\label{R_1}` and `\label{R_2}`).
- `Papers.arxiv_1307_4815.finiteUserRate_nonneg`,
  `Papers.arxiv_1307_4815.finiteUserRate_le_logb_M`: nonnegativity and constellation capacity
  saturation upper bound $0 \le R_{j,\mathrm{finite}} \le \log_2 M_j$.

## Source correspondence

In `LPIC_double_column_final_arxiv.tex` (`arXiv:1307.4815v1`):
- Section III-A and Appendix A, equations
  `\label{eqn:achievable_Rj}`–`\label{eqn:achievable_H_2}` and
  `\label{eqn:H_y_3}`–`\label{eqn:H_y_6}`:
  `finiteMutualInfoRate_eq_finiteUserRate`, `finiteMarginalEntropy_eq`,
  `finiteConditionalEntropy_eq`.
- Equations `\label{R_1}`, `\label{R_2}`:
  `finiteUserRate_twoUser_zero`, `finiteUserRate_twoUser_one`.

## Formalization Notes

See `README.md#formalization-notes` for the missing $\log_2$ factor in the leading term of
the displayed equation `\label{eqn:H_yx_4}` inside Appendix A (corrected in `\label{eqn:H_yx_5}`
and `\label{eqn:H_y_6}`).
-/

public section

open MeasureTheory ProbabilityTheory Real Matrix TauCeti TauCeti.Probability InformationTheory
open scoped ENNReal NNReal BigOperators ComplexOrder

namespace Papers.arxiv_1307_4815

section Prop1Densities

variable {K : ℕ} {Nt Nr : Fin K → ℕ}

/-- Conditional channel transition density $p(\mathbf{y}_j \mid \mathbf{x}_{j,m_j})$ with respect
to Lebesgue volume on $\mathbb{C}^{N_{r_j}}$. -/
noncomputable def finiteUserOutputPDFReal (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K)
    (mj : fc.CodebookIdx j) (y : Fin (Nr j) → ℂ) : ℝ :=
  (1 / ∏ i ∈ Finset.univ.erase j, (fc.M i : ℝ)) *
    ∑ mRest : fc.InterfIdx j,
      properComplexGaussianPDFReal
        (receivedMean ch G j (fun i ↦ fc.xVec i (fc.joinInterf j mj mRest i)))
        (noiseCovMatrix (Nr j) σSq) y

theorem finiteUserOutputPDFReal_def (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K)
    (mj : fc.CodebookIdx j) (y : Fin (Nr j) → ℂ) :
    finiteUserOutputPDFReal ch fc G σSq j mj y =
      (1 / ∏ i ∈ Finset.univ.erase j, (fc.M i : ℝ)) *
        ∑ mRest : fc.InterfIdx j,
          properComplexGaussianPDFReal
            (receivedMean ch G j (fun i ↦ fc.xVec i (fc.joinInterf j mj mRest i)))
            (noiseCovMatrix (Nr j) σSq) y := by
  rfl

/-- Unconditional marginal output density $p(\mathbf{y}_j)$ with respect to Lebesgue volume on
$\mathbb{C}^{N_{r_j}}$. -/
noncomputable def finiteMarginalOutputPDFReal (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K)
    (y : Fin (Nr j) → ℂ) : ℝ :=
  (1 / ∏ i : Fin K, (fc.M i : ℝ)) *
    ∑ m : fc.JointIdx,
      properComplexGaussianPDFReal
        (receivedMean ch G j (fun i ↦ fc.xVec i (m i)))
        (noiseCovMatrix (Nr j) σSq) y

theorem finiteMarginalOutputPDFReal_def (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K)
    (y : Fin (Nr j) → ℂ) :
    finiteMarginalOutputPDFReal ch fc G σSq j y =
      (1 / ∏ i : Fin K, (fc.M i : ℝ)) *
        ∑ m : fc.JointIdx,
          properComplexGaussianPDFReal
            (receivedMean ch G j (fun i ↦ fc.xVec i (m i)))
            (noiseCovMatrix (Nr j) σSq) y := by
  rfl

theorem finiteUserOutputPDFReal_eq_finiteLikelihood (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) {σSq : ℝ} (hσ : 0 < σSq)
    (j : Fin K) (mj : fc.CodebookIdx j) (y : Fin (Nr j) → ℂ) :
    finiteUserOutputPDFReal ch fc G σSq j mj y =
      finiteLikelihood ch fc G σSq j (fc.xVec j mj) y :=
  (finiteLikelihood_eq_outputDensity ch fc G hσ j mj y).symm

theorem finiteUserOutputPDFReal_pos (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) {σSq : ℝ} (hσ : 0 < σSq)
    (j : Fin K) (mj : fc.CodebookIdx j) (y : Fin (Nr j) → ℂ) :
    0 < finiteUserOutputPDFReal ch fc G σSq j mj y := by
  have hprod : 0 < ∏ i ∈ Finset.univ.erase j, (fc.M i : ℝ) :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (fc.M_pos i)
  have hC : (noiseCovMatrix (Nr j) σSq).PosDef := posDef_noiseCovMatrix hσ
  rw [finiteUserOutputPDFReal_def]
  exact mul_pos (one_div_pos.mpr hprod)
    (Finset.sum_pos (fun mRest _ ↦ properComplexGaussianPDFReal_pos _ y hC) Finset.univ_nonempty)

theorem finiteMarginalOutputPDFReal_pos (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) {σSq : ℝ} (hσ : 0 < σSq)
    (j : Fin K) (y : Fin (Nr j) → ℂ) :
    0 < finiteMarginalOutputPDFReal ch fc G σSq j y := by
  have hprod : 0 < ∏ i : Fin K, (fc.M i : ℝ) :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (fc.M_pos i)
  have hC : (noiseCovMatrix (Nr j) σSq).PosDef := posDef_noiseCovMatrix hσ
  rw [finiteMarginalOutputPDFReal_def]
  exact mul_pos (one_div_pos.mpr hprod)
    (Finset.sum_pos (fun m _ ↦ properComplexGaussianPDFReal_pos _ y hC) Finset.univ_nonempty)

theorem measurable_finiteUserOutputPDFReal (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K)
    (mj : fc.CodebookIdx j) :
    Measurable (finiteUserOutputPDFReal ch fc G σSq j mj) := by
  rw [funext (finiteUserOutputPDFReal_def ch fc G σSq j mj)]
  refine measurable_const.mul (Finset.measurable_sum _ fun _ _ ↦ ?_)
  exact measurable_properComplexGaussianPDFReal _ _

theorem measurable_finiteMarginalOutputPDFReal (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K) :
    Measurable (finiteMarginalOutputPDFReal ch fc G σSq j) := by
  rw [funext (finiteMarginalOutputPDFReal_def ch fc G σSq j)]
  refine measurable_const.mul (Finset.measurable_sum _ fun _ _ ↦ ?_)
  exact measurable_properComplexGaussianPDFReal _ _

theorem finiteMarginalOutputPDFReal_eq_avg (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K)
    (y : Fin (Nr j) → ℂ) :
    finiteMarginalOutputPDFReal ch fc G σSq j y =
      (fc.M j : ℝ)⁻¹ * ∑ mj : fc.CodebookIdx j,
        finiteUserOutputPDFReal ch fc G σSq j mj y := by
  rw [finiteMarginalOutputPDFReal_def]
  simp_rw [finiteUserOutputPDFReal_def, ← Finset.mul_sum, ← mul_assoc]
  have hsplit : (∑ m : fc.JointIdx,
      properComplexGaussianPDFReal (receivedMean ch G j (fun i ↦ fc.xVec i (m i)))
        (noiseCovMatrix (Nr j) σSq) y) =
      ∑ mj : fc.CodebookIdx j, ∑ mRest : fc.InterfIdx j,
        properComplexGaussianPDFReal
          (receivedMean ch G j (fun i ↦ fc.xVec i (fc.joinInterf j mj mRest i)))
          (noiseCovMatrix (Nr j) σSq) y := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (fc.splitJointEquiv j) _ _ fun m ↦ ?_
    simp
  rw [hsplit]
  have hprod : (∏ i : Fin K, (fc.M i : ℝ)) =
      (fc.M j : ℝ) * ∏ i ∈ Finset.univ.erase j, (fc.M i : ℝ) :=
    (Finset.mul_prod_erase Finset.univ (fun i ↦ (fc.M i : ℝ)) (Finset.mem_univ j)).symm
  rw [hprod, one_div, mul_inv]
  simp only [one_div, mul_assoc]

private theorem mixtureMeasure_eq_withDensity {ι : Type*} [Fintype ι]
    {d : ℕ} (μMap : ι → Fin d → ℂ) {σSq : ℝ} (hσ : 0 < σSq) (c : ℕ) (hc : 0 < c)
    (_hcard : Fintype.card ι = c) :
    ((c : ℝ≥0∞)⁻¹) • ∑ i : ι, properComplexGaussianMeasure (μMap i) (noiseCovMatrix d σSq) =
      volume.withDensity (fun y ↦ ENNReal.ofReal ((1 / (c : ℝ)) *
        ∑ i : ι, properComplexGaussianPDFReal (μMap i) (noiseCovMatrix d σSq) y)) := by
  have hC : (noiseCovMatrix d σSq).PosDef := posDef_noiseCovMatrix hσ
  have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hwith : ∀ i : ι,
      properComplexGaussianMeasure (μMap i) (noiseCovMatrix d σSq) =
      volume.withDensity (fun y ↦ ENNReal.ofReal
        (properComplexGaussianPDFReal (μMap i) (noiseCovMatrix d σSq) y)) := fun i ↦ by
    rw [properComplexGaussianMeasure_eq_withDensity _ hC]
    simp_rw [properComplexGaussianPDF_eq_ofReal]
  simp_rw [hwith]
  ext s hs
  rw [smul_apply, smul_eq_mul, ← Measure.sum_fintype, Measure.sum_apply _ hs, tsum_fintype]
  simp_rw [withDensity_apply _ hs]
  have hconst : ((c : ℝ≥0∞)⁻¹) = ENNReal.ofReal (1 / (c : ℝ)) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos hc_pos, ENNReal.ofReal_natCast]
  rw [hconst, ← lintegral_finsetSum _ fun i _ ↦
    (measurable_properComplexGaussianPDFReal _ _).ennreal_ofReal,
    ← lintegral_const_mul _ (Finset.measurable_sum _ fun _ _ ↦
      (measurable_properComplexGaussianPDFReal _ _).ennreal_ofReal)]
  refine setLIntegral_congr_fun hs fun y _ ↦ ?_
  rw [ENNReal.ofReal_mul (one_div_nonneg.mpr hc_pos.le)]
  congr 1
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ properComplexGaussianPDFReal_nonneg _ _ _]

theorem finiteUserOutputMeasure_eq_withDensity (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) {σSq : ℝ} (hσ : 0 < σSq)
    (j : Fin K) (mj : fc.CodebookIdx j) :
    finiteUserOutputMeasure ch fc G σSq j mj =
      volume.withDensity (fun y ↦ ENNReal.ofReal (finiteUserOutputPDFReal ch fc G σSq j mj y)) := by
  rw [finiteUserOutputMeasure_def]
  simp_rw [finiteUserOutputPDFReal_def, ← Nat.cast_prod]
  exact mixtureMeasure_eq_withDensity
    (fun mRest ↦ receivedMean ch G j (fun i ↦ fc.xVec i (fc.joinInterf j mj mRest i)))
    hσ (∏ i ∈ Finset.univ.erase j, fc.M i) (fc.prod_erase_M_pos j) (fc.card_interfIdx j)

theorem finiteMarginalOutputMeasure_eq_withDensity (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) {σSq : ℝ} (hσ : 0 < σSq)
    (j : Fin K) :
    finiteMarginalOutputMeasure ch fc G σSq j =
      volume.withDensity
        (fun y ↦ ENNReal.ofReal (finiteMarginalOutputPDFReal ch fc G σSq j y)) := by
  rw [finiteMarginalOutputMeasure_def]
  simp_rw [finiteMarginalOutputPDFReal_def, ← Nat.cast_prod]
  exact mixtureMeasure_eq_withDensity
    (fun m ↦ receivedMean ch G j (fun i ↦ fc.xVec i (m i)))
    hσ (∏ i : Fin K, fc.M i) fc.prod_M_pos fc.card_jointIdx

instance instIsProbabilityMeasureUniformCodebookMeasure (fc : FiniteConstellation K Nt)
    (j : Fin K) :
    IsProbabilityMeasure (uniformCodebookMeasure fc j) := by
  refine ⟨?_⟩
  rw [uniformCodebookMeasure_def, smul_apply, smul_eq_mul,
    Measure.count_apply MeasurableSet.univ, Set.encard_eq_coe_toFinset_card,
    Set.toFinset_univ, Finset.card_univ, fc.card_codebookIdx j]
  exact ENNReal.inv_mul_cancel (by simp [(fc.M_pos j).ne']) (ENNReal.natCast_ne_top _)

instance instIsProbabilityMeasureFiniteUserOutputMeasure (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K)
    (mj : fc.CodebookIdx j) :
    IsProbabilityMeasure (finiteUserOutputMeasure ch fc G σSq j mj) := by
  refine ⟨?_⟩
  rw [finiteUserOutputMeasure_def, smul_apply, smul_eq_mul, ← Measure.sum_fintype,
    Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [measure_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    fc.card_interfIdx j, ← Nat.cast_prod]
  rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (fc.prod_erase_M_pos j).ne')
    (ENNReal.natCast_ne_top _)]

instance instIsProbabilityMeasureFiniteMarginalOutputMeasure (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K) :
    IsProbabilityMeasure (finiteMarginalOutputMeasure ch fc G σSq j) := by
  refine ⟨?_⟩
  rw [finiteMarginalOutputMeasure_def, smul_apply, smul_eq_mul, ← Measure.sum_fintype,
    Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [measure_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    fc.card_jointIdx, ← Nat.cast_prod]
  rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr fc.prod_M_pos.ne')
    (ENNReal.natCast_ne_top _)]

instance instIsProbabilityMeasureFiniteJointLaw (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K) :
    IsProbabilityMeasure (finiteJointLaw ch fc G σSq j) := by
  refine ⟨?_⟩
  rw [finiteJointLaw_def, smul_apply, smul_eq_mul, ← Measure.sum_fintype,
    Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  have hprod : ∀ mj : fc.CodebookIdx j,
      ((Measure.dirac mj).prod (finiteUserOutputMeasure ch fc G σSq j mj)) Set.univ = 1 :=
    fun mj ↦ measure_univ
  simp only [hprod, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    fc.card_codebookIdx j]
  exact ENNReal.inv_mul_cancel (by simp [(fc.M_pos j).ne']) (ENNReal.natCast_ne_top _)

theorem fst_finiteJointLaw (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K) :
    (finiteJointLaw ch fc G σSq j).fst = uniformCodebookMeasure fc j := by
  rw [finiteJointLaw_def, uniformCodebookMeasure_def]
  ext s hs
  rw [Measure.fst_apply hs, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  congr 1
  rw [← Measure.sum_fintype, Measure.sum_apply _ (measurable_fst hs), tsum_fintype]
  have hdirac : ∀ mj : fc.CodebookIdx j,
      ((Measure.dirac mj).prod (finiteUserOutputMeasure ch fc G σSq j mj)) (Prod.fst ⁻¹' s) =
        s.indicator 1 mj := fun mj ↦ by
    have hset : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set (Fin (Nr j) → ℂ)) := by
      ext ⟨a, b⟩; simp
    rw [hset, Measure.prod_prod, measure_univ, mul_one, Measure.dirac_apply' _ hs]
  simp_rw [hdirac]
  classical
  rw [Measure.count_apply hs, Set.encard_eq_coe_toFinset_card]
  simp [Set.indicator_apply]

theorem snd_finiteJointLaw (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K) :
    (finiteJointLaw ch fc G σSq j).snd = finiteMarginalOutputMeasure ch fc G σSq j := by
  rw [finiteJointLaw_def, finiteMarginalOutputMeasure_def]
  ext s hs
  rw [Measure.snd_apply hs, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ← Measure.sum_fintype, ← Measure.sum_fintype, Measure.sum_apply _ (measurable_snd hs),
    Measure.sum_apply _ hs, tsum_fintype, tsum_fintype]
  have hsnd : ∀ mj : fc.CodebookIdx j,
      ((Measure.dirac mj).prod (finiteUserOutputMeasure ch fc G σSq j mj)) (Prod.snd ⁻¹' s) =
        finiteUserOutputMeasure ch fc G σSq j mj s := fun mj ↦ by
    have hset : Prod.snd ⁻¹' s = (Set.univ : Set (fc.CodebookIdx j)) ×ˢ s := by
      ext ⟨a, b⟩; simp
    rw [hset, Measure.prod_prod, measure_univ, one_mul]
  simp_rw [hsnd, finiteUserOutputMeasure_def, smul_apply, smul_eq_mul,
    ← Measure.sum_fintype, Measure.sum_apply _ hs, tsum_fintype, ← Finset.mul_sum]
  rw [← mul_assoc]
  have hsplit : (∑ m : fc.JointIdx,
      properComplexGaussianMeasure
        (receivedMean ch G j (fun i ↦ fc.xVec i (m i))) (noiseCovMatrix (Nr j) σSq) s) =
      ∑ mj : fc.CodebookIdx j, ∑ mRest : fc.InterfIdx j,
        properComplexGaussianMeasure
          (receivedMean ch G j (fun i ↦ fc.xVec i (fc.joinInterf j mj mRest i)))
          (noiseCovMatrix (Nr j) σSq) s := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (fc.splitJointEquiv j) _ _ fun m ↦ ?_
    simp
  rw [hsplit]
  have hprod : (∏ i : Fin K, (fc.M i : ℝ≥0∞)) =
      (fc.M j : ℝ≥0∞) * ∏ i ∈ Finset.univ.erase j, (fc.M i : ℝ≥0∞) :=
    (Finset.mul_prod_erase Finset.univ (fun i ↦ (fc.M i : ℝ≥0∞)) (Finset.mem_univ j)).symm
  rw [hprod, ENNReal.mul_inv (Or.inl (by simp [(fc.M_pos j).ne']))
    (Or.inl (ENNReal.natCast_ne_top _))]

end Prop1Densities

section Proposition1

variable {K : ℕ} {Nt Nr : Fin K → ℕ}

private theorem noiseCovMatrix_det_re (d : ℕ) (σSq : ℝ) :
    (noiseCovMatrix d σSq).det.re = σSq ^ d := by
  rw [noiseCovMatrix_def, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
    ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem noiseCovMatrix_inv {d : ℕ} {σSq : ℝ} (hσ : 0 < σSq) :
    (noiseCovMatrix d σSq)⁻¹ = ((σSq⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  apply Matrix.inv_eq_right_inv
  rw [noiseCovMatrix_def, smul_mul_smul_comm, one_mul, ← Complex.ofReal_mul,
    mul_inv_cancel₀ hσ.ne', Complex.ofReal_one, one_smul]

private theorem properComplexGaussianPDFReal_noiseCov {d : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    (μ y : Fin d → ℂ) :
    properComplexGaussianPDFReal μ (noiseCovMatrix d σSq) y =
      (Real.pi ^ d * σSq ^ d)⁻¹ * Real.exp (-complexNormSq (y - μ) / σSq) := by
  have hC : (noiseCovMatrix d σSq).PosDef := posDef_noiseCovMatrix hσ
  rw [properComplexGaussianPDFReal_of_posDef _ _ hC, Fintype.card_fin, noiseCovMatrix_det_re,
    noiseCovMatrix_inv hσ, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    ← complexNormSq_eq_re_dotProduct, mul_comm σSq⁻¹, ← div_eq_mul_inv, neg_div,
    div_eq_inv_mul]

private theorem complexNormSq_sub_le {d : ℕ} (y μ : Fin d → ℂ) :
    complexNormSq (y - μ) ≤ 2 * complexNormSq y + 2 * complexNormSq μ := by
  simp only [complexNormSq_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  have htri : ‖(y - μ) r‖ ≤ ‖y r‖ + ‖μ r‖ := by
    simpa [Pi.sub_apply] using norm_sub_le (y r) (μ r)
  nlinarith [sq_nonneg (‖y r‖ - ‖μ r‖), norm_nonneg ((y - μ) r)]

private theorem integrable_complexNormSq_properComplexGaussianMeasure {d : ℕ}
    (m : Fin d → ℂ) (C : Matrix (Fin d) (Fin d) ℂ) :
    Integrable (fun z : Fin d → ℂ ↦ complexNormSq z) (properComplexGaussianMeasure m C) := by
  simp only [complexNormSq_def]
  refine integrable_finsetSum Finset.univ fun r _ ↦ ?_
  have hsub : Integrable (fun z : Fin d → ℂ ↦ ‖z r - m r‖ ^ 2)
      (properComplexGaussianMeasure m C) :=
    integrable_norm_sq_sub_eval_properComplexGaussianMeasure m C r
  have hdom : Integrable (fun z : Fin d → ℂ ↦ 2 * ‖z r - m r‖ ^ 2 + 2 * ‖m r‖ ^ 2)
      (properComplexGaussianMeasure m C) :=
    (hsub.const_mul 2).add (integrable_const _)
  refine hdom.mono' ((measurable_pi_apply r).norm.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have htri : ‖z r‖ ≤ ‖z r - m r‖ + ‖m r‖ := by
    simpa [sub_add_cancel] using norm_add_le (z r - m r) (m r)
  nlinarith [sq_nonneg (‖z r - m r‖ - ‖m r‖), norm_nonneg (z r)]

private theorem integrable_pdf_mul_complexNormSq {d : ℕ} (m : Fin d → ℂ)
    {C : Matrix (Fin d) (Fin d) ℂ} (hC : C.PosDef) :
    Integrable (fun z : Fin d → ℂ ↦ properComplexGaussianPDFReal m C z * complexNormSq z)
      volume := by
  have hint := integrable_complexNormSq_properComplexGaussianMeasure m C
  rw [properComplexGaussianMeasure_eq_withDensity m hC,
    integrable_withDensity_iff (measurable_properComplexGaussianPDF m C)
      (ae_of_all _ fun z ↦ (properComplexGaussianPDF_ne_top m C z).lt_top)] at hint
  refine hint.congr (ae_of_all _ fun z ↦ ?_)
  simp [toReal_properComplexGaussianPDF, mul_comm]

private theorem integral_noiseMeasure_eq_volume {d : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    (f : (Fin d → ℂ) → ℝ) :
    (∫ nVec, f nVec ∂noiseMeasure d σSq) =
      ∫ nVec, properComplexGaussianPDFReal 0 (noiseCovMatrix d σSq) nVec * f nVec ∂volume := by
  have hC : (noiseCovMatrix d σSq).PosDef := posDef_noiseCovMatrix hσ
  rw [noiseMeasure_def, properComplexGaussianMeasure_eq_withDensity 0 hC,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_properComplexGaussianPDF 0 (noiseCovMatrix d σSq))
      (ae_of_all _ fun nVec ↦ (properComplexGaussianPDF_ne_top _ _ _).lt_top)]
  refine integral_congr_ae (ae_of_all _ fun nVec ↦ ?_)
  simp [toReal_properComplexGaussianPDF]

private theorem integrable_gaussianPDF_mul_log_bounds {d : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    (μ0 : Fin d → ℂ) {g : (Fin d → ℂ) → ℝ} (hg_meas : Measurable g) (hg_pos : ∀ y, 0 < g y)
    {A B : ℝ} (hupper : ∀ y, Real.log (g y) ≤ A)
    (hlower : ∀ y, B - (2 / σSq) * complexNormSq y ≤ Real.log (g y)) :
    Integrable (fun y ↦ properComplexGaussianPDFReal μ0 (noiseCovMatrix d σSq) y *
      Real.log (g y)) volume := by
  have hC : (noiseCovMatrix d σSq).PosDef := posDef_noiseCovMatrix hσ
  set K0 : ℝ := |A| + |B|
  have h1 : Integrable (fun y ↦
      K0 * properComplexGaussianPDFReal μ0 (noiseCovMatrix d σSq) y) volume :=
    (integrable_properComplexGaussianPDFReal μ0 (noiseCovMatrix d σSq)).const_mul K0
  have h2 : Integrable (fun y ↦
      (2 / σSq) * (properComplexGaussianPDFReal μ0 (noiseCovMatrix d σSq) y *
        complexNormSq y)) volume :=
    (integrable_pdf_mul_complexNormSq μ0 hC).const_mul (2 / σSq)
  have hdom : Integrable (fun y ↦
      properComplexGaussianPDFReal μ0 (noiseCovMatrix d σSq) y *
        (K0 + (2 / σSq) * complexNormSq y)) volume := by
    refine (h1.add h2).congr (ae_of_all _ fun y ↦ ?_)
    simp only [Pi.add_apply]
    ring
  have hmeas_int : AEStronglyMeasurable (fun y ↦
      properComplexGaussianPDFReal μ0 (noiseCovMatrix d σSq) y * Real.log (g y)) volume :=
    ((measurable_properComplexGaussianPDFReal _ _).mul hg_meas.log).aestronglyMeasurable
  refine hdom.mono' hmeas_int (ae_of_all _ fun y ↦ ?_)
  have hpos_g0 : 0 ≤ properComplexGaussianPDFReal μ0 (noiseCovMatrix d σSq) y :=
    properComplexGaussianPDFReal_nonneg _ _ _
  have hbound : |Real.log (g y)| ≤ K0 + (2 / σSq) * complexNormSq y := by
    rw [abs_le]
    have _ := hg_pos y
    have h3 : 0 ≤ (2 / σSq) * complexNormSq y :=
      mul_nonneg (div_nonneg (by norm_num) hσ.le) (complexNormSq_nonneg y)
    constructor
    · linarith [abs_nonneg A, neg_abs_le B, hlower y]
    · linarith [le_abs_self A, abs_nonneg B, hupper y]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos_g0]
  exact mul_le_mul_of_nonneg_left hbound hpos_g0

private theorem mixturePDF_bounds {ι : Type*} [Fintype ι] {d : ℕ} (μMap : ι → Fin d → ℂ)
    {σSq : ℝ} (hσ : 0 < σSq) (i0 : ι) (y : Fin d → ℂ) :
    ((Fintype.card ι : ℝ)⁻¹ * (Real.pi ^ d * σSq ^ d)⁻¹) *
        Real.exp (-(2 * complexNormSq y + 2 * complexNormSq (μMap i0)) / σSq) ≤
      (1 / (Fintype.card ι : ℝ)) *
        ∑ i : ι, properComplexGaussianPDFReal (μMap i) (noiseCovMatrix d σSq) y ∧
    (1 / (Fintype.card ι : ℝ)) *
        ∑ i : ι, properComplexGaussianPDFReal (μMap i) (noiseCovMatrix d σSq) y ≤
      (Real.pi ^ d * σSq ^ d)⁻¹ := by
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (@Fintype.card_pos ι _ ⟨i0⟩)
  set cNorm : ℝ := (Real.pi ^ d * σSq ^ d)⁻¹
  have hcNorm_pos : 0 < cNorm := inv_pos.mpr (mul_pos (pow_pos Real.pi_pos _) (pow_pos hσ _))
  constructor
  · have hsingle : properComplexGaussianPDFReal (μMap i0) (noiseCovMatrix d σSq) y ≤
        ∑ i : ι, properComplexGaussianPDFReal (μMap i) (noiseCovMatrix d σSq) y :=
      Finset.single_le_sum (fun i _ ↦ properComplexGaussianPDFReal_nonneg _ _ _)
        (Finset.mem_univ i0)
    have hsq := complexNormSq_sub_le y (μMap i0)
    have hexp_ge : cNorm * Real.exp (-(2 * complexNormSq y + 2 * complexNormSq (μMap i0)) / σSq) ≤
        properComplexGaussianPDFReal (μMap i0) (noiseCovMatrix d σSq) y := by
      rw [properComplexGaussianPDFReal_noiseCov hσ]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hsq) hσ.le)) hcNorm_pos.le
    calc ((Fintype.card ι : ℝ)⁻¹ * cNorm) *
          Real.exp (-(2 * complexNormSq y + 2 * complexNormSq (μMap i0)) / σSq)
        = (1 / (Fintype.card ι : ℝ)) *
            (cNorm * Real.exp (-(2 * complexNormSq y + 2 * complexNormSq (μMap i0)) / σSq)) := by
          rw [one_div, mul_assoc]
      _ ≤ (1 / (Fintype.card ι : ℝ)) *
            properComplexGaussianPDFReal (μMap i0) (noiseCovMatrix d σSq) y :=
          mul_le_mul_of_nonneg_left hexp_ge (one_div_nonneg.mpr hcard_pos.le)
      _ ≤ (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, _ :=
          mul_le_mul_of_nonneg_left hsingle (one_div_nonneg.mpr hcard_pos.le)
  · have hsum_le : (∑ i : ι, properComplexGaussianPDFReal (μMap i) (noiseCovMatrix d σSq) y) ≤
        (Fintype.card ι : ℝ) * cNorm := by
      calc _ ≤ ∑ _i : ι, cNorm := Finset.sum_le_sum fun i _ ↦ by
              rw [properComplexGaussianPDFReal_noiseCov hσ]
              have hexp : Real.exp (-complexNormSq (y - μMap i) / σSq) ≤ 1 := by
                refine Real.exp_le_one_iff.mpr ?_
                rw [neg_div, neg_nonpos]
                exact div_nonneg (complexNormSq_nonneg _) hσ.le
              nlinarith
        _ = (Fintype.card ι : ℝ) * cNorm := by simp
    calc (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, _
        ≤ (1 / (Fintype.card ι : ℝ)) * ((Fintype.card ι : ℝ) * cNorm) :=
          mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr hcard_pos.le)
      _ = cNorm := by field_simp [hcard_pos.ne']

theorem finiteUserOutputPDFReal_le_M_mul_marginal (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) {σSq : ℝ} (hσ : 0 < σSq)
    (j : Fin K) (mj : fc.CodebookIdx j) (y : Fin (Nr j) → ℂ) :
    finiteUserOutputPDFReal ch fc G σSq j mj y ≤
      (fc.M j : ℝ) * finiteMarginalOutputPDFReal ch fc G σSq j y := by
  rw [finiteMarginalOutputPDFReal_eq_avg]
  have hMj : (0 : ℝ) < fc.M j := Nat.cast_pos.mpr (fc.M_pos j)
  rw [← mul_assoc, mul_inv_cancel₀ hMj.ne', one_mul]
  refine Finset.single_le_sum (fun m' _ ↦ (finiteUserOutputPDFReal_pos ch fc G hσ j m' y).le)
    (Finset.mem_univ mj)

private theorem integrable_gaussianPDF_mul_log_user_div_marginal (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) {σSq : ℝ} (hσ : 0 < σSq)
    (j : Fin K) (mj : fc.CodebookIdx j) (μ0 : Fin (Nr j) → ℂ) :
    Integrable (fun y ↦
      properComplexGaussianPDFReal μ0 (noiseCovMatrix (Nr j) σSq) y *
        Real.log (finiteUserOutputPDFReal ch fc G σSq j mj y /
          finiteMarginalOutputPDFReal ch fc G σSq j y)) volume := by
  obtain ⟨m0Rest⟩ := fc.instNonemptyInterfIdx j
  set μBase := receivedMean ch G j (fun i ↦ fc.xVec i (fc.joinInterf j mj m0Rest i))
  set prodInv : ℝ := 1 / ∏ i ∈ Finset.univ.erase j, (fc.M i : ℝ)
  set cNorm : ℝ := (Real.pi ^ Nr j * σSq ^ Nr j)⁻¹
  have hprodInv_pos : 0 < prodInv :=
    one_div_pos.mpr (Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (fc.M_pos i))
  have hcNorm_pos : 0 < cNorm := inv_pos.mpr (mul_pos (pow_pos Real.pi_pos _) (pow_pos hσ _))
  refine integrable_gaussianPDF_mul_log_bounds hσ μ0
    ((measurable_finiteUserOutputPDFReal ch fc G σSq j mj).div
      (measurable_finiteMarginalOutputPDFReal ch fc G σSq j))
    (fun y ↦ div_pos (finiteUserOutputPDFReal_pos ch fc G hσ j mj y)
      (finiteMarginalOutputPDFReal_pos ch fc G hσ j y))
    (A := Real.log (fc.M j : ℝ))
    (B := Real.log prodInv - 2 * complexNormSq μBase / σSq) ?_ ?_
  · intro y
    refine Real.log_le_log (div_pos (finiteUserOutputPDFReal_pos ch fc G hσ j mj y)
      (finiteMarginalOutputPDFReal_pos ch fc G hσ j y)) ?_
    rw [div_le_iff₀ (finiteMarginalOutputPDFReal_pos ch fc G hσ j y)]
    exact finiteUserOutputPDFReal_le_M_mul_marginal ch fc G hσ j mj y
  · intro y
    have hnum := (mixturePDF_bounds
      (fun mRest ↦ receivedMean ch G j (fun i ↦ fc.xVec i (fc.joinInterf j mj mRest i)))
      hσ m0Rest y).1
    have hden := (mixturePDF_bounds
      (fun m : fc.JointIdx ↦ receivedMean ch G j (fun i ↦ fc.xVec i (m i)))
      hσ (fc.joinInterf j mj m0Rest) y).2
    rw [fc.card_interfIdx j, Nat.cast_prod] at hnum
    rw [fc.card_jointIdx, Nat.cast_prod] at hden
    have hratio : prodInv * Real.exp (-(2 * complexNormSq y + 2 * complexNormSq μBase) / σSq) ≤
        finiteUserOutputPDFReal ch fc G σSq j mj y /
          finiteMarginalOutputPDFReal ch fc G σSq j y := by
      calc prodInv * Real.exp (-(2 * complexNormSq y + 2 * complexNormSq μBase) / σSq)
          = (prodInv * cNorm * Real.exp (-(2 * complexNormSq y + 2 * complexNormSq μBase) / σSq)) /
              cNorm := by field_simp [hcNorm_pos.ne']
        _ ≤ finiteUserOutputPDFReal ch fc G σSq j mj y / cNorm := by
            refine div_le_div_of_nonneg_right ?_ hcNorm_pos.le
            rw [finiteUserOutputPDFReal_def]
            simpa [prodInv, one_div, cNorm] using hnum
        _ ≤ finiteUserOutputPDFReal ch fc G σSq j mj y /
              finiteMarginalOutputPDFReal ch fc G σSq j y := by
            refine div_le_div_of_nonneg_left (finiteUserOutputPDFReal_pos ch fc G hσ j mj y).le
              (finiteMarginalOutputPDFReal_pos ch fc G hσ j y) ?_
            rw [finiteMarginalOutputPDFReal_def]
            exact hden
    have hle := Real.log_le_log (mul_pos hprodInv_pos (Real.exp_pos _)) hratio
    rw [Real.log_mul hprodInv_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hle
    linarith [show Real.log prodInv + -(2 * complexNormSq y + 2 * complexNormSq μBase) / σSq =
      Real.log prodInv - 2 * complexNormSq μBase / σSq - (2 / σSq) * complexNormSq y by ring]

theorem integrable_finiteUserOutputPDFReal_mul_log_div (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) {σSq : ℝ} (hσ : 0 < σSq)
    (j : Fin K) (mj : fc.CodebookIdx j) :
    Integrable (fun y ↦
      finiteUserOutputPDFReal ch fc G σSq j mj y *
        Real.log (finiteUserOutputPDFReal ch fc G σSq j mj y /
          finiteMarginalOutputPDFReal ch fc G σSq j y)) volume := by
  have hsum : Integrable (fun y ↦
      ∑ mRest : fc.InterfIdx j,
        properComplexGaussianPDFReal
          (receivedMean ch G j (fun i ↦ fc.xVec i (fc.joinInterf j mj mRest i)))
          (noiseCovMatrix (Nr j) σSq) y *
          Real.log (finiteUserOutputPDFReal ch fc G σSq j mj y /
            finiteMarginalOutputPDFReal ch fc G σSq j y)) volume :=
    integrable_finsetSum Finset.univ fun mRest _ ↦
      integrable_gaussianPDF_mul_log_user_div_marginal ch fc G hσ j mj _
  refine (hsum.const_mul (1 / ∏ i ∈ Finset.univ.erase j, (fc.M i : ℝ))).congr
    (ae_of_all _ fun y ↦ ?_)
  simp only [finiteUserOutputPDFReal_def, mul_assoc, Finset.sum_mul]

private theorem kernel_comp_uniformCodebookMeasure (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K) :
    ⇑(Kernel.ofFunOfCountable (finiteUserOutputMeasure ch fc G σSq j)) ∘ₘ
        uniformCodebookMeasure fc j =
      finiteMarginalOutputMeasure ch fc G σSq j := by
  let κ := Kernel.ofFunOfCountable (finiteUserOutputMeasure ch fc G σSq j)
  ext s hs
  rw [Measure.bind_apply hs κ.aemeasurable, lintegral_congr (fun mj ↦ rfl)]
  rw [uniformCodebookMeasure_def, lintegral_smul_measure, lintegral_count, tsum_fintype]
  rw [finiteMarginalOutputMeasure_def, smul_apply, smul_eq_mul, ← Measure.sum_fintype,
    Measure.sum_apply _ hs, tsum_fintype]
  have hsplit : (∑ m : fc.JointIdx,
      properComplexGaussianMeasure (receivedMean ch G j (fun i ↦ fc.xVec i (m i)))
        (noiseCovMatrix (Nr j) σSq) s) =
      ∑ mj : fc.CodebookIdx j, ∑ mRest : fc.InterfIdx j,
        properComplexGaussianMeasure
          (receivedMean ch G j (fun i ↦ fc.xVec i (fc.joinInterf j mj mRest i)))
          (noiseCovMatrix (Nr j) σSq) s := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (fc.splitJointEquiv j) _ _ fun m ↦ ?_
    simp
  rw [hsplit]
  have hprod : (∏ i : Fin K, (fc.M i : ℝ≥0∞)) =
      (fc.M j : ℝ≥0∞) * ∏ i ∈ Finset.univ.erase j, (fc.M i : ℝ≥0∞) :=
    (Finset.mul_prod_erase Finset.univ (fun i ↦ (fc.M i : ℝ≥0∞)) (Finset.mem_univ j)).symm
  rw [hprod, ENNReal.mul_inv (Or.inl (by simp [(fc.M_pos j).ne']))
    (Or.inl (ENNReal.natCast_ne_top _)), smul_eq_mul, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun mj _ ↦ ?_
  change finiteUserOutputMeasure ch fc G σSq j mj s = _
  rw [finiteUserOutputMeasure_def, smul_apply, smul_eq_mul, ← Measure.sum_fintype,
    Measure.sum_apply _ hs, tsum_fintype]

private theorem compProd_uniformCodebookMeasure (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K) :
    uniformCodebookMeasure fc j ⊗ₘ
        Kernel.ofFunOfCountable (finiteUserOutputMeasure ch fc G σSq j) =
      finiteJointLaw ch fc G σSq j := by
  let κ := Kernel.ofFunOfCountable (finiteUserOutputMeasure ch fc G σSq j)
  have _ : IsMarkovKernel κ :=
    ⟨fun mj ↦ instIsProbabilityMeasureFiniteUserOutputMeasure ch fc G σSq j mj⟩
  ext s hs
  rw [Measure.compProd_apply hs, uniformCodebookMeasure_def, lintegral_smul_measure,
    lintegral_count, tsum_fintype, finiteJointLaw_def, smul_apply, smul_eq_mul,
    ← Measure.sum_fintype, Measure.sum_apply _ hs, tsum_fintype]
  congr 1
  refine Finset.sum_congr rfl fun mj _ ↦ ?_
  change finiteUserOutputMeasure ch fc G σSq j mj (Prod.mk mj ⁻¹' s) =
    ((Measure.dirac mj).prod (finiteUserOutputMeasure ch fc G σSq j mj)) s
  rw [Measure.prod_apply hs, lintegral_dirac]

private theorem sum_joint_diffMean {K : ℕ} {Nt Nr : Fin K → ℕ}
    (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt)
    (j : Fin K) (m n : fc.JointIdx) (nVec : Fin (Nr j) → ℂ) :
    receivedMean ch G j (fun i ↦ fc.xVec i (m i)) + nVec -
        receivedMean ch G j (fun i ↦ fc.xVec i (n i)) =
      (∑ i : Fin K, (ch.H j i * G i) *ᵥ fc.diffVec i (m i) (n i)) + nVec := by
  rw [add_sub_right_comm]
  congr 1
  simp only [receivedMean_def, ← Finset.sum_sub_distrib, ← Matrix.mulVec_sub, fc.diffVec_def]

private theorem sum_interf_diffMean {K : ℕ} {Nt Nr : Fin K → ℕ}
    (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt)
    (j : Fin K) (mj : fc.CodebookIdx j) (mRest nRest : fc.InterfIdx j)
    (nVec : Fin (Nr j) → ℂ) :
    receivedMean ch G j (fun i ↦ fc.xVec i (fc.joinInterf j mj mRest i)) + nVec -
        receivedMean ch G j (fun i ↦ fc.xVec i (fc.joinInterf j mj nRest i)) =
      (∑ i : {i : Fin K // i ≠ j},
        (ch.H j i.1 * G i.1) *ᵥ fc.diffVec i.1 (mRest i) (nRest i)) + nVec := by
  rw [add_sub_right_comm]
  congr 1
  simp only [receivedMean_def, ← Finset.sum_sub_distrib, ← Matrix.mulVec_sub]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  simp only [fc.joinInterf_self, sub_self, Matrix.mulVec_zero, zero_add]
  refine Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_erase.mp hi).1⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
    (fun b _ ↦ ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, rfl⟩) ?_
  intro i hi
  rw [fc.joinInterf_ne j mj mRest (Finset.mem_erase.mp hi).1,
    fc.joinInterf_ne j mj nRest (Finset.mem_erase.mp hi).1, fc.diffVec_def]

private theorem finiteUserOutputPDFReal_div_marginal_shifted (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) {σSq : ℝ} (hσ : 0 < σSq)
    (j : Fin K) (m : fc.JointIdx) (nVec : Fin (Nr j) → ℂ) :
    finiteUserOutputPDFReal ch fc G σSq j (m j)
        (receivedMean ch G j (fun i ↦ fc.xVec i (m i)) + nVec) /
      finiteMarginalOutputPDFReal ch fc G σSq j
        (receivedMean ch G j (fun i ↦ fc.xVec i (m i)) + nVec) =
      (fc.M j : ℝ) *
        (finiteH2 ch fc G σSq j (fc.projInterf j m) nVec /
          finiteH1 ch fc G σSq j m nVec) := by
  have hnum_shift : finiteUserOutputPDFReal ch fc G σSq j (m j)
      (receivedMean ch G j (fun i ↦ fc.xVec i (m i)) + nVec) =
      (1 / ∏ i ∈ Finset.univ.erase j, (fc.M i : ℝ)) *
        (finiteH2 ch fc G σSq j (fc.projInterf j m) nVec / (Real.pi ^ Nr j * σSq ^ Nr j)) := by
    rw [finiteUserOutputPDFReal_def]
    congr 1
    simp_rw [properComplexGaussianPDFReal_noiseCov hσ, ← div_eq_inv_mul, ← Finset.sum_div]
    congr 1
    rw [finiteH2_def]
    refine Finset.sum_congr rfl fun nRest _ ↦ ?_
    have hmean : receivedMean ch G j (fun i ↦ fc.xVec i (m i)) + nVec -
        receivedMean ch G j (fun i ↦ fc.xVec i (fc.joinInterf j (m j) nRest i)) =
        (∑ i : {i : Fin K // i ≠ j},
          (ch.H j i.1 * G i.1) *ᵥ fc.diffVec i.1 (fc.projInterf j m i) (nRest i)) + nVec := by
      have hsub := sum_interf_diffMean ch fc G j (m j) (fc.projInterf j m) nRest nVec
      simpa [fc.joinInterf_projInterf] using hsub
    rw [hmean]
  have hden_shift : finiteMarginalOutputPDFReal ch fc G σSq j
      (receivedMean ch G j (fun i ↦ fc.xVec i (m i)) + nVec) =
      (1 / ∏ i : Fin K, (fc.M i : ℝ)) *
        (finiteH1 ch fc G σSq j m nVec / (Real.pi ^ Nr j * σSq ^ Nr j)) := by
    rw [finiteMarginalOutputPDFReal_def]
    congr 1
    simp_rw [properComplexGaussianPDFReal_noiseCov hσ, ← div_eq_inv_mul, ← Finset.sum_div]
    congr 1
    rw [finiteH1_def]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [sum_joint_diffMean]
  rw [hnum_shift, hden_shift]
  have hc_ne : Real.pi ^ Nr j * σSq ^ Nr j ≠ 0 :=
    (mul_pos (pow_pos Real.pi_pos _) (pow_pos hσ _)).ne'
  have hM_ne : (fc.M j : ℝ) ≠ 0 := (Nat.cast_pos.mpr (fc.M_pos j)).ne'
  have hprod : (∏ i : Fin K, (fc.M i : ℝ)) =
      (fc.M j : ℝ) * ∏ i ∈ Finset.univ.erase j, (fc.M i : ℝ) :=
    (Finset.mul_prod_erase Finset.univ (fun i ↦ (fc.M i : ℝ)) (Finset.mem_univ j)).symm
  have hpe_ne : (∏ i ∈ Finset.univ.erase j, (fc.M i : ℝ)) ≠ 0 :=
    (Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (fc.M_pos i)).ne'
  rw [hprod]
  field_simp [hc_ne, hM_ne, hpe_ne]

private theorem relDiffEntropy_mixture_eq {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ}
    (μMap : ι → Fin d → ℂ) {σSq : ℝ} (hσ : 0 < σSq)
    (H : ι → (Fin d → ℂ) → ℝ) (hH_pos : ∀ i nVec, 0 < H i nVec)
    (hshift : ∀ i nVec, (1 / (Fintype.card ι : ℝ)) * ∑ k : ι,
        properComplexGaussianPDFReal (μMap k) (noiseCovMatrix d σSq) (μMap i + nVec) =
      H i nVec / ((Fintype.card ι : ℝ) * (Real.pi ^ d * σSq ^ d))) :
    (InformationTheory.relDiffEntropy volume
        (((Fintype.card ι : ℝ≥0∞)⁻¹) •
          ∑ i : ι, properComplexGaussianMeasure (μMap i) (noiseCovMatrix d σSq))).toReal /
        Real.log 2 =
      Real.logb 2 (Fintype.card ι : ℝ) + (d : ℝ) * Real.logb 2 (Real.pi * σSq) -
        (1 / (Fintype.card ι : ℝ)) *
          ∑ i : ι, ∫ nVec, Real.logb 2 (H i nVec) ∂noiseMeasure d σSq := by
  let p : (Fin d → ℂ) → ℝ := fun y ↦ (1 / (Fintype.card ι : ℝ)) *
    ∑ i : ι, properComplexGaussianPDFReal (μMap i) (noiseCovMatrix d σSq) y
  have hC : (noiseCovMatrix d σSq).PosDef := posDef_noiseCovMatrix hσ
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have hcard_pos : 0 < Fintype.card ι := @Fintype.card_pos ι _ ⟨i0⟩
  have hcard_real : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hcard_pos
  have hwith : (((Fintype.card ι : ℝ≥0∞)⁻¹) •
        ∑ i : ι, properComplexGaussianMeasure (μMap i) (noiseCovMatrix d σSq)) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (p y)) :=
    mixtureMeasure_eq_withDensity μMap hσ (Fintype.card ι) hcard_pos rfl
  have hp_meas : Measurable p :=
    measurable_const.mul (Finset.measurable_sum _ fun _ _ ↦
      measurable_properComplexGaussianPDFReal _ _)
  have hp_pos : ∀ y, 0 < p y := fun y ↦ mul_pos (one_div_pos.mpr hcard_real)
    (Finset.sum_pos (fun i _ ↦ properComplexGaussianPDFReal_pos _ y hC) Finset.univ_nonempty)
  have hac : (((Fintype.card ι : ℝ≥0∞)⁻¹) •
        ∑ i : ι, properComplexGaussianMeasure (μMap i) (noiseCovMatrix d σSq)) ≪ volume := by
    rw [hwith]; exact withDensity_absolutelyContinuous _ _
  have hrn_toReal : (fun y ↦ ((((Fintype.card ι : ℝ≥0∞)⁻¹) •
        ∑ i : ι, properComplexGaussianMeasure (μMap i) (noiseCovMatrix d σSq)).rnDeriv
      volume y).toReal) =ᵐ[volume] p := by
    have hrn : (((Fintype.card ι : ℝ≥0∞)⁻¹) •
          ∑ i : ι, properComplexGaussianMeasure (μMap i) (noiseCovMatrix d σSq)).rnDeriv
        volume =ᵐ[volume] fun y ↦ ENNReal.ofReal (p y) := by
      rw [hwith]; exact Measure.rnDeriv_withDensity volume hp_meas.ennreal_ofReal
    exact hrn.mono fun y hy ↦ by simp [hy, ENNReal.toReal_ofReal (hp_pos y).le]
  set cNorm : ℝ := (Real.pi ^ d * σSq ^ d)⁻¹
  have hcNorm_pos : 0 < cNorm := inv_pos.mpr (mul_pos (pow_pos Real.pi_pos _) (pow_pos hσ _))
  have hint_pdf_log : ∀ μ0 : Fin d → ℂ, Integrable (fun y ↦
      properComplexGaussianPDFReal μ0 (noiseCovMatrix d σSq) y * Real.log (p y)) volume :=
    fun μ0 ↦ integrable_gaussianPDF_mul_log_bounds hσ μ0 hp_meas hp_pos
      (A := Real.log cNorm)
      (B := Real.log ((Fintype.card ι : ℝ)⁻¹ * cNorm) - 2 * complexNormSq (μMap i0) / σSq)
      (fun y ↦ Real.log_le_log (hp_pos y) (mixturePDF_bounds μMap hσ i0 y).2)
      (fun y ↦ by
        have hle := Real.log_le_log
          (mul_pos (mul_pos (inv_pos.mpr hcard_real) hcNorm_pos) (Real.exp_pos _))
          (mixturePDF_bounds μMap hσ i0 y).1
        rw [Real.log_mul (mul_pos (inv_pos.mpr hcard_real) hcNorm_pos).ne'
          (Real.exp_pos _).ne', Real.log_exp] at hle
        have hdiv : -(2 * complexNormSq y + 2 * complexNormSq (μMap i0)) / σSq =
            -(2 * complexNormSq (μMap i0) / σSq) - (2 / σSq) * complexNormSq y := by ring
        change _ ≤ Real.log (p y) at hle
        linarith [hle, hdiv])
  have hint_rn : Integrable (fun y ↦
      ((((Fintype.card ι : ℝ≥0∞)⁻¹) •
          ∑ i : ι, properComplexGaussianMeasure (μMap i) (noiseCovMatrix d σSq)).rnDeriv
        volume y).toReal *
      Real.log ((((Fintype.card ι : ℝ≥0∞)⁻¹) •
          ∑ i : ι, properComplexGaussianMeasure (μMap i) (noiseCovMatrix d σSq)).rnDeriv
        volume y).toReal) volume := by
    have hsum : Integrable (fun y ↦ ∑ i : ι,
        properComplexGaussianPDFReal (μMap i) (noiseCovMatrix d σSq) y *
          Real.log (p y)) volume :=
      integrable_finsetSum Finset.univ fun i _ ↦ hint_pdf_log _
    have htot : Integrable (fun y ↦ p y * Real.log (p y)) volume :=
      (hsum.const_mul (1 / (Fintype.card ι : ℝ))).congr (ae_of_all _ fun y ↦ by
        change (1 / (Fintype.card ι : ℝ)) * ∑ i : ι,
            properComplexGaussianPDFReal (μMap i) (noiseCovMatrix d σSq) y * Real.log (p y) =
          p y * Real.log (p y)
        simp only [p, mul_assoc, ← Finset.sum_mul])
    exact htot.congr (hrn_toReal.mono fun y hy ↦ by simp [hy])
  rw [relDiffEntropy_of_integrable hac hint_rn, EReal.toReal_coe]
  rw [show (∫ y, ((((Fintype.card ι : ℝ≥0∞)⁻¹) •
      ∑ i : ι, properComplexGaussianMeasure (μMap i) (noiseCovMatrix d σSq)).rnDeriv
        volume y).toReal *
      Real.log ((((Fintype.card ι : ℝ≥0∞)⁻¹) •
        ∑ i : ι, properComplexGaussianMeasure (μMap i) (noiseCovMatrix d σSq)).rnDeriv
          volume y).toReal ∂volume) = ∫ y, p y * Real.log (p y) ∂volume from
    integral_congr_ae (hrn_toReal.mono fun y hy ↦ by simp [hy])]
  have hsum_int : (∫ y, p y * Real.log (p y) ∂volume) =
      (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, ∫ y,
        properComplexGaussianPDFReal (μMap i) (noiseCovMatrix d σSq) y *
          Real.log (p y) ∂volume := by
    have hfun : (fun y ↦ p y * Real.log (p y)) = fun y ↦ (1 / (Fintype.card ι : ℝ)) *
        ∑ i : ι, properComplexGaussianPDFReal (μMap i) (noiseCovMatrix d σSq) y *
          Real.log (p y) := by
      ext y; simp only [p, mul_assoc, Finset.sum_mul]
    rw [hfun, integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_pdf_log _]
  have hterm : ∀ i : ι,
      (∫ y, properComplexGaussianPDFReal (μMap i) (noiseCovMatrix d σSq) y *
        Real.log (p y) ∂volume) =
      -(Real.log (Fintype.card ι : ℝ) + (d : ℝ) * Real.log (Real.pi * σSq)) +
        ∫ nVec, Real.log (H i nVec) ∂noiseMeasure d σSq := fun i ↦ by
    rw [← integral_add_left_eq_self _ (μMap i)]
    have hg0 : ∀ nVec,
        properComplexGaussianPDFReal (μMap i) (noiseCovMatrix d σSq) (μMap i + nVec) =
        properComplexGaussianPDFReal 0 (noiseCovMatrix d σSq) nVec := fun nVec ↦ by
      rw [properComplexGaussianPDFReal_noiseCov hσ, properComplexGaussianPDFReal_noiseCov hσ,
        add_sub_cancel_left, sub_zero]
    have hden_ne : (Real.pi ^ d * σSq ^ d) ≠ 0 :=
      (mul_pos (pow_pos Real.pi_pos _) (pow_pos hσ _)).ne'
    have hp_shift : ∀ nVec, p (μMap i + nVec) =
        H i nVec / ((Fintype.card ι : ℝ) * (Real.pi ^ d * σSq ^ d)) := hshift i
    have hint_g0 := integrable_properComplexGaussianPDFReal (0 : Fin d → ℂ) (noiseCovMatrix d σSq)
    have hint_shifted : Integrable (fun nVec ↦
        properComplexGaussianPDFReal 0 (noiseCovMatrix d σSq) nVec *
          Real.log (p (μMap i + nVec))) volume :=
      ((hint_pdf_log (μMap i)).comp_add_left (μMap i)).congr
        (ae_of_all _ fun nVec ↦ by simp [hg0 nVec])
    have hint_H : Integrable (fun nVec ↦
        properComplexGaussianPDFReal 0 (noiseCovMatrix d σSq) nVec *
          Real.log (H i nVec)) volume := by
      have hcongr : (fun nVec ↦
          properComplexGaussianPDFReal 0 (noiseCovMatrix d σSq) nVec * Real.log (H i nVec)) =
          fun nVec ↦ properComplexGaussianPDFReal 0 (noiseCovMatrix d σSq) nVec *
            Real.log (p (μMap i + nVec)) +
          (Real.log (Fintype.card ι : ℝ) + (d : ℝ) * Real.log (Real.pi * σSq)) *
            properComplexGaussianPDFReal 0 (noiseCovMatrix d σSq) nVec := by
        ext nVec
        rw [hp_shift, Real.log_div (hH_pos i nVec).ne' (mul_ne_zero hcard_real.ne' hden_ne),
          Real.log_mul hcard_real.ne' hden_ne, ← mul_pow, Real.log_pow]
        ring
      rw [hcongr]
      exact hint_shifted.add (hint_g0.const_mul _)
    have hsplit_fn : (fun nVec ↦
        properComplexGaussianPDFReal (μMap i) (noiseCovMatrix d σSq) (μMap i + nVec) *
          Real.log (p (μMap i + nVec))) =
        fun nVec ↦ properComplexGaussianPDFReal 0 (noiseCovMatrix d σSq) nVec *
          Real.log (H i nVec) -
          (Real.log (Fintype.card ι : ℝ) + (d : ℝ) * Real.log (Real.pi * σSq)) *
            properComplexGaussianPDFReal 0 (noiseCovMatrix d σSq) nVec := by
      ext nVec
      rw [hg0, hp_shift, Real.log_div (hH_pos i nVec).ne' (mul_ne_zero hcard_real.ne' hden_ne),
        Real.log_mul hcard_real.ne' hden_ne, ← mul_pow, Real.log_pow]
      ring
    rw [hsplit_fn, integral_sub hint_H (hint_g0.const_mul _), integral_const_mul,
      integral_properComplexGaussianPDFReal_eq_one 0 hC, mul_one,
      integral_noiseMeasure_eq_volume hσ]
    ring
  rw [hsum_int]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hnoise_div : (∑ i : ι, ∫ nVec, Real.logb 2 (H i nVec) ∂noiseMeasure d σSq) =
      (∑ i : ι, ∫ nVec, Real.log (H i nVec) ∂noiseMeasure d σSq) / Real.log 2 := by
    simp only [Real.logb, ← Finset.sum_div, integral_div]
  rw [hnoise_div, Real.logb, Real.logb]
  field_simp [hcard_real.ne']
  ring

/-- Differential entropy identity (corrected `\label{eqn:H_y_5}`) for the unconditional received
vector $\mathbf{y}_j$ (in bits):
$H(\mathbf{y}_j) = \sum_{i=1}^K \log_2 M_i + N_{r_j} \log_2(\pi \sigma^2) -
\frac{1}{\prod_i M_i}\sum_m E_{\mathbf{n}}[\log_2 H_{1,j}(m, \mathbf{n})]$. -/
theorem finiteMarginalEntropy_eq (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) {σSq : ℝ} (hσ : 0 < σSq) (j : Fin K) :
    (InformationTheory.relDiffEntropy volume
      (finiteMarginalOutputMeasure ch fc G σSq j)).toReal / Real.log 2 =
      (∑ i : Fin K, Real.logb 2 (fc.M i)) +
        (Nr j : ℝ) * Real.logb 2 (Real.pi * σSq) -
        (1 / ∏ i : Fin K, (fc.M i : ℝ)) *
          ∑ m : fc.JointIdx, ∫ nVec, Real.logb 2 (finiteH1 ch fc G σSq j m nVec)
            ∂noiseMeasure (Nr j) σSq := by
  have hrel := relDiffEntropy_mixture_eq
    (fun m : fc.JointIdx ↦ receivedMean ch G j (fun i ↦ fc.xVec i (m i))) hσ
    (fun m nVec ↦ finiteH1 ch fc G σSq j m nVec)
    (fun m nVec ↦ by
      rw [finiteH1_def]
      exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)
    (fun m nVec ↦ by
      simp_rw [properComplexGaussianPDFReal_noiseCov hσ, sum_joint_diffMean, ← div_eq_inv_mul,
        ← Finset.sum_div, finiteH1_def]
      ring)
  rw [finiteMarginalOutputMeasure_def]
  simp only [fc.card_jointIdx, Nat.cast_prod] at hrel ⊢
  have hlogb_prod : Real.logb 2 (∏ i : Fin K, (fc.M i : ℝ)) =
      ∑ i : Fin K, Real.logb 2 (fc.M i) := by
    rw [Real.logb, Real.log_prod (fun i _ ↦ (Nat.cast_pos.mpr (fc.M_pos i)).ne')]
    simp only [Real.logb, Finset.sum_div]
  rw [← hlogb_prod]
  exact hrel

/-- Conditional differential entropy identity (corrected `\label{eqn:H_y_6}`) for
$H(\mathbf{y}_j \mid \mathbf{x}_j) = \frac{1}{M_j} \sum_{m_j}
H(\mathbf{y}_j \mid \mathbf{x}_{j,m_j})$ in bits:
$H(\mathbf{y}_j \mid \mathbf{x}_j) = \sum_{i \ne j} \log_2 M_i + N_{r_j} \log_2(\pi \sigma^2) -
\frac{1}{\prod_i M_i}\sum_m E_{\mathbf{n}}[\log_2 H_{2,j}(m_{-j}, \mathbf{n})]$. -/
theorem finiteConditionalEntropy_eq (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) {σSq : ℝ} (hσ : 0 < σSq) (j : Fin K) :
    (fc.M j : ℝ)⁻¹ * ∑ mj : fc.CodebookIdx j,
        (InformationTheory.relDiffEntropy volume
          (finiteUserOutputMeasure ch fc G σSq j mj)).toReal / Real.log 2 =
      (∑ i ∈ Finset.univ.erase j, Real.logb 2 (fc.M i)) +
        (Nr j : ℝ) * Real.logb 2 (Real.pi * σSq) -
        (1 / ∏ i : Fin K, (fc.M i : ℝ)) *
          ∑ m : fc.JointIdx,
            ∫ nVec, Real.logb 2 (finiteH2 ch fc G σSq j (fc.projInterf j m) nVec)
              ∂noiseMeasure (Nr j) σSq := by
  have hterm : ∀ mj : fc.CodebookIdx j,
      (InformationTheory.relDiffEntropy volume
        (finiteUserOutputMeasure ch fc G σSq j mj)).toReal / Real.log 2 =
        (∑ i ∈ Finset.univ.erase j, Real.logb 2 (fc.M i)) +
          (Nr j : ℝ) * Real.logb 2 (Real.pi * σSq) -
          (1 / ∏ i ∈ Finset.univ.erase j, (fc.M i : ℝ)) *
            ∑ mRest : fc.InterfIdx j,
              ∫ nVec, Real.logb 2 (finiteH2 ch fc G σSq j mRest nVec)
                ∂noiseMeasure (Nr j) σSq := fun mj ↦ by
    have hrel := relDiffEntropy_mixture_eq
      (fun mRest : fc.InterfIdx j ↦
        receivedMean ch G j (fun i ↦ fc.xVec i (fc.joinInterf j mj mRest i))) hσ
      (fun mRest nVec ↦ finiteH2 ch fc G σSq j mRest nVec)
      (fun mRest nVec ↦ by
        rw [finiteH2_def]
        exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)
      (fun mRest nVec ↦ by
        simp_rw [properComplexGaussianPDFReal_noiseCov hσ, sum_interf_diffMean, ← div_eq_inv_mul,
          ← Finset.sum_div, finiteH2_def]
        ring)
    rw [finiteUserOutputMeasure_def]
    simp only [fc.card_interfIdx j, Nat.cast_prod] at hrel ⊢
    have hlogb_prod : Real.logb 2 (∏ i ∈ Finset.univ.erase j, (fc.M i : ℝ)) =
        ∑ i ∈ Finset.univ.erase j, Real.logb 2 (fc.M i) := by
      rw [Real.logb, Real.log_prod (fun i _ ↦ (Nat.cast_pos.mpr (fc.M_pos i)).ne')]
      simp only [Real.logb, Finset.sum_div]
    rw [← hlogb_prod]
    exact hrel
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    fc.card_codebookIdx j, nsmul_eq_mul]
  have hsplit_sum : (∑ m : fc.JointIdx,
      ∫ nVec, Real.logb 2 (finiteH2 ch fc G σSq j (fc.projInterf j m) nVec)
        ∂noiseMeasure (Nr j) σSq) =
      (fc.M j : ℝ) * ∑ mRest : fc.InterfIdx j,
        ∫ nVec, Real.logb 2 (finiteH2 ch fc G σSq j mRest nVec) ∂noiseMeasure (Nr j) σSq := by
    have heq : (∑ x : fc.CodebookIdx j × fc.InterfIdx j,
        ∫ nVec, Real.logb 2 (finiteH2 ch fc G σSq j (fc.projInterf j
          ((fc.splitJointEquiv j).symm x)) nVec) ∂noiseMeasure (Nr j) σSq) =
        ∑ m : fc.JointIdx, ∫ nVec, Real.logb 2 (finiteH2 ch fc G σSq j (fc.projInterf j m) nVec)
          ∂noiseMeasure (Nr j) σSq :=
      Fintype.sum_equiv (fc.splitJointEquiv j).symm _ _ fun _ ↦ rfl
    rw [← heq, Fintype.sum_prod_type]
    simp only [fc.splitJointEquiv_symm_apply, fc.projInterf_joinInterf, Finset.sum_const,
      Finset.card_univ, fc.card_codebookIdx j, nsmul_eq_mul]
  have hprod : (∏ i : Fin K, (fc.M i : ℝ)) =
      (fc.M j : ℝ) * ∏ i ∈ Finset.univ.erase j, (fc.M i : ℝ) :=
    (Finset.mul_prod_erase Finset.univ (fun i ↦ (fc.M i : ℝ)) (Finset.mem_univ j)).symm
  have hMj_ne : (fc.M j : ℝ) ≠ 0 := (Nat.cast_pos.mpr (fc.M_pos j)).ne'
  have hpe_ne : (∏ i ∈ Finset.univ.erase j, (fc.M i : ℝ)) ≠ 0 :=
    (Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (fc.M_pos i)).ne'
  rw [hsplit_sum, hprod]
  field_simp [hMj_ne, hpe_ne]

/-- **Proposition 1**: for proper circularly symmetric complex Gaussian
noise $\mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I}_{N_{r_j}})$ ($\sigma^2 > 0$) and independent
uniform discrete constellation inputs, the canonical mutual information rate $I(\mathbf{x}_j;
\mathbf{y}_j)$ in bits equals the explicit closed-form expression `finiteUserRate ch fc G σSq j`. -/
theorem finiteMutualInfoRate_eq_finiteUserRate (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) {σSq : ℝ} (hσ : 0 < σSq)
    (j : Fin K) :
    finiteMutualInfoRate ch fc G σSq j = finiteUserRate ch fc G σSq j := by
  have hC : (noiseCovMatrix (Nr j) σSq).PosDef := posDef_noiseCovMatrix hσ
  have hmi_eq : InformationTheory.mutualInfo (finiteJointLaw ch fc G σSq j) =
      ∫⁻ mj, klDiv (finiteUserOutputMeasure ch fc G σSq j mj)
        (finiteMarginalOutputMeasure ch fc G σSq j) ∂uniformCodebookMeasure fc j := by
    let κ := Kernel.ofFunOfCountable (finiteUserOutputMeasure ch fc G σSq j)
    have _ : IsMarkovKernel κ :=
      ⟨fun mj ↦ instIsProbabilityMeasureFiniteUserOutputMeasure ch fc G σSq j mj⟩
    rw [← compProd_uniformCodebookMeasure ch fc G σSq j, ← channelMutualInfo_def,
      channelMutualInfo_eq_lintegral_klDiv, kernel_comp_uniformCodebookMeasure]
    rfl
  have hkl_ne_top : ∀ mj : fc.CodebookIdx j,
      klDiv (finiteUserOutputMeasure ch fc G σSq j mj)
        (finiteMarginalOutputMeasure ch fc G σSq j) ≠ ∞ := fun mj ↦ by
    rw [finiteUserOutputMeasure_eq_withDensity ch fc G hσ j mj,
      finiteMarginalOutputMeasure_eq_withDensity ch fc G hσ j]
    exact klDiv_withDensity_ne_top (measurable_finiteUserOutputPDFReal ch fc G σSq j mj)
      (measurable_finiteMarginalOutputPDFReal ch fc G σSq j)
      (fun y ↦ (finiteUserOutputPDFReal_pos ch fc G hσ j mj y).le)
      (fun y ↦ finiteMarginalOutputPDFReal_pos ch fc G hσ j y)
      (integrable_finiteUserOutputPDFReal_mul_log_div ch fc G hσ j mj)
  have hkl_toReal : ∀ mj : fc.CodebookIdx j,
      (klDiv (finiteUserOutputMeasure ch fc G σSq j mj)
        (finiteMarginalOutputMeasure ch fc G σSq j)).toReal =
        densityKLDiv volume (finiteUserOutputPDFReal ch fc G σSq j mj)
          (finiteMarginalOutputPDFReal ch fc G σSq j) := fun mj ↦ by
    have hp1 : IsProbabilityMeasure (volume.withDensity
        (fun y ↦ ENNReal.ofReal (finiteUserOutputPDFReal ch fc G σSq j mj y))) := by
      rw [← finiteUserOutputMeasure_eq_withDensity ch fc G hσ j mj]; infer_instance
    have hp2 : IsProbabilityMeasure (volume.withDensity
        (fun y ↦ ENNReal.ofReal (finiteMarginalOutputPDFReal ch fc G σSq j y))) := by
      rw [← finiteMarginalOutputMeasure_eq_withDensity ch fc G hσ j]; infer_instance
    rw [finiteUserOutputMeasure_eq_withDensity ch fc G hσ j mj,
      finiteMarginalOutputMeasure_eq_withDensity ch fc G hσ j]
    exact toReal_klDiv_withDensity_eq_densityKLDiv
      (measurable_finiteUserOutputPDFReal ch fc G σSq j mj)
      (measurable_finiteMarginalOutputPDFReal ch fc G σSq j)
      (fun y ↦ (finiteUserOutputPDFReal_pos ch fc G hσ j mj y).le)
      (fun y ↦ finiteMarginalOutputPDFReal_pos ch fc G hσ j y)
      (integrable_finiteUserOutputPDFReal_mul_log_div ch fc G hσ j mj)
  rw [finiteMutualInfoRate_def, hmi_eq, uniformCodebookMeasure_def, lintegral_smul_measure,
    lintegral_count, tsum_fintype, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_sum (fun mj _ ↦ hkl_ne_top mj)]
  simp_rw [hkl_toReal, densityKLDiv_def]
  have hkl_expand : ∀ mj : fc.CodebookIdx j,
      (∫ y, finiteUserOutputPDFReal ch fc G σSq j mj y *
        Real.log (finiteUserOutputPDFReal ch fc G σSq j mj y /
          finiteMarginalOutputPDFReal ch fc G σSq j y) ∂volume) =
      (1 / ∏ i ∈ Finset.univ.erase j, (fc.M i : ℝ)) *
        ∑ mRest : fc.InterfIdx j,
          (Real.log (fc.M j : ℝ) -
            ∫ nVec, Real.log (finiteH1 ch fc G σSq j (fc.joinInterf j mj mRest) nVec /
              finiteH2 ch fc G σSq j mRest nVec) ∂noiseMeasure (Nr j) σSq) := fun mj ↦ by
    have hfun : (fun y ↦ finiteUserOutputPDFReal ch fc G σSq j mj y *
        Real.log (finiteUserOutputPDFReal ch fc G σSq j mj y /
          finiteMarginalOutputPDFReal ch fc G σSq j y)) =
        fun y ↦ (1 / ∏ i ∈ Finset.univ.erase j, (fc.M i : ℝ)) *
          ∑ mRest : fc.InterfIdx j,
            properComplexGaussianPDFReal
              (receivedMean ch G j (fun i ↦ fc.xVec i (fc.joinInterf j mj mRest i)))
              (noiseCovMatrix (Nr j) σSq) y *
              Real.log (finiteUserOutputPDFReal ch fc G σSq j mj y /
                finiteMarginalOutputPDFReal ch fc G σSq j y) := by
      ext y; simp only [finiteUserOutputPDFReal_def, mul_assoc, Finset.sum_mul]
    rw [hfun, integral_const_mul, integral_finsetSum _ fun mRest _ ↦
      integrable_gaussianPDF_mul_log_user_div_marginal ch fc G hσ j mj _]
    congr 1
    refine Finset.sum_congr rfl fun mRest _ ↦ ?_
    set m := fc.joinInterf j mj mRest
    set μm := receivedMean ch G j (fun i ↦ fc.xVec i (m i))
    rw [← integral_add_left_eq_self _ μm]
    have hg0 : ∀ nVec,
        properComplexGaussianPDFReal μm (noiseCovMatrix (Nr j) σSq) (μm + nVec) =
        properComplexGaussianPDFReal 0 (noiseCovMatrix (Nr j) σSq) nVec := fun nVec ↦ by
      rw [properComplexGaussianPDFReal_noiseCov hσ, properComplexGaussianPDFReal_noiseCov hσ,
        add_sub_cancel_left, sub_zero]
    have hH1_pos : ∀ nVec, 0 < finiteH1 ch fc G σSq j m nVec := fun nVec ↦ by
      rw [finiteH1_def]; exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
    have hH2_pos : ∀ nVec, 0 < finiteH2 ch fc G σSq j mRest nVec := fun nVec ↦ by
      rw [finiteH2_def]; exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
    have hMj_pos : (0 : ℝ) < fc.M j := Nat.cast_pos.mpr (fc.M_pos j)
    have hratio_log : ∀ nVec,
        Real.log (finiteUserOutputPDFReal ch fc G σSq j mj (μm + nVec) /
          finiteMarginalOutputPDFReal ch fc G σSq j (μm + nVec)) =
        Real.log (fc.M j : ℝ) -
          Real.log (finiteH1 ch fc G σSq j m nVec / finiteH2 ch fc G σSq j mRest nVec) := by
      intro nVec
      have hdiv := finiteUserOutputPDFReal_div_marginal_shifted ch fc G hσ j m nVec
      change finiteUserOutputPDFReal ch fc G σSq j (fc.joinInterf j mj mRest j) _ / _ = _ at hdiv
      rw [fc.joinInterf_self, fc.projInterf_joinInterf] at hdiv
      rw [hdiv, Real.log_mul hMj_pos.ne' (div_pos (hH2_pos nVec) (hH1_pos nVec)).ne',
        ← inv_div, Real.log_inv]
      ring
    have hint_g0 := integrable_properComplexGaussianPDFReal (0 : Fin (Nr j) → ℂ)
      (noiseCovMatrix (Nr j) σSq)
    have hint_shifted : Integrable (fun nVec ↦
        properComplexGaussianPDFReal 0 (noiseCovMatrix (Nr j) σSq) nVec *
          Real.log (finiteUserOutputPDFReal ch fc G σSq j mj (μm + nVec) /
            finiteMarginalOutputPDFReal ch fc G σSq j (μm + nVec))) volume :=
      ((integrable_gaussianPDF_mul_log_user_div_marginal ch fc G hσ j mj μm).comp_add_left μm).congr
        (ae_of_all _ fun nVec ↦ by simp [μm, m, hg0 nVec])
    have hint_ratio : Integrable (fun nVec ↦
        properComplexGaussianPDFReal 0 (noiseCovMatrix (Nr j) σSq) nVec *
          Real.log (finiteH1 ch fc G σSq j m nVec / finiteH2 ch fc G σSq j mRest nVec))
        volume := by
      have hcongr : (fun nVec ↦
          properComplexGaussianPDFReal 0 (noiseCovMatrix (Nr j) σSq) nVec *
            Real.log (finiteH1 ch fc G σSq j m nVec / finiteH2 ch fc G σSq j mRest nVec)) =
          fun nVec ↦ Real.log (fc.M j : ℝ) *
            properComplexGaussianPDFReal 0 (noiseCovMatrix (Nr j) σSq) nVec -
            properComplexGaussianPDFReal 0 (noiseCovMatrix (Nr j) σSq) nVec *
              Real.log (finiteUserOutputPDFReal ch fc G σSq j mj (μm + nVec) /
                finiteMarginalOutputPDFReal ch fc G σSq j (μm + nVec)) := by
        ext nVec; rw [hratio_log nVec]; ring
      rw [hcongr]
      exact (hint_g0.const_mul _).sub hint_shifted
    have hsplit_fn : (fun nVec ↦
        properComplexGaussianPDFReal μm (noiseCovMatrix (Nr j) σSq) (μm + nVec) *
          Real.log (finiteUserOutputPDFReal ch fc G σSq j mj (μm + nVec) /
            finiteMarginalOutputPDFReal ch fc G σSq j (μm + nVec))) =
        fun nVec ↦ Real.log (fc.M j : ℝ) *
          properComplexGaussianPDFReal 0 (noiseCovMatrix (Nr j) σSq) nVec -
          properComplexGaussianPDFReal 0 (noiseCovMatrix (Nr j) σSq) nVec *
            Real.log (finiteH1 ch fc G σSq j m nVec / finiteH2 ch fc G σSq j mRest nVec) := by
      ext nVec; rw [hg0, hratio_log]; ring
    rw [hsplit_fn, integral_sub (hint_g0.const_mul _) hint_ratio, integral_const_mul,
      integral_properComplexGaussianPDFReal_eq_one 0 hC, mul_one,
      integral_noiseMeasure_eq_volume hσ]
  simp_rw [hkl_expand, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    fc.card_interfIdx j, nsmul_eq_mul, ← Finset.mul_sum]
  have hsplit_joint : (∑ mj : fc.CodebookIdx j, ∑ mRest : fc.InterfIdx j,
      ∫ nVec, Real.log (finiteH1 ch fc G σSq j (fc.joinInterf j mj mRest) nVec /
        finiteH2 ch fc G σSq j mRest nVec) ∂noiseMeasure (Nr j) σSq) =
      ∑ m : fc.JointIdx, ∫ nVec, Real.log (finiteH1 ch fc G σSq j m nVec /
        finiteH2 ch fc G σSq j (fc.projInterf j m) nVec) ∂noiseMeasure (Nr j) σSq := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (fc.splitJointEquiv j).symm _ _ fun ⟨mj, mRest⟩ ↦ ?_
    simp
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, fc.card_codebookIdx j,
    nsmul_eq_mul, hsplit_joint, finiteUserRate_def]
  have hlogb_sum : (∑ m : fc.JointIdx,
      ∫ nVec, Real.logb 2 (finiteH1 ch fc G σSq j m nVec /
        finiteH2 ch fc G σSq j (fc.projInterf j m) nVec) ∂noiseMeasure (Nr j) σSq) =
      (∑ m : fc.JointIdx,
        ∫ nVec, Real.log (finiteH1 ch fc G σSq j m nVec /
          finiteH2 ch fc G σSq j (fc.projInterf j m) nVec) ∂noiseMeasure (Nr j) σSq) /
        Real.log 2 := by
    simp only [Real.logb, ← Finset.sum_div, integral_div]
  have hMj_ne : (fc.M j : ℝ) ≠ 0 := (Nat.cast_pos.mpr (fc.M_pos j)).ne'
  have hpe_ne : (∏ i ∈ Finset.univ.erase j, (fc.M i : ℝ)) ≠ 0 :=
    (Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (fc.M_pos i)).ne'
  have hprod : (∏ i : Fin K, (fc.M i : ℝ)) =
      (fc.M j : ℝ) * ∏ i ∈ Finset.univ.erase j, (fc.M i : ℝ) :=
    (Finset.mul_prod_erase Finset.univ (fun i ↦ (fc.M i : ℝ)) (Finset.mem_univ j)).symm
  rw [hlogb_sum, Real.logb, hprod, Nat.cast_prod]
  field_simp [hMj_ne, hpe_ne, (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

end Proposition1

section TwoUserAndBounds

variable {K : ℕ} {Nt Nr : Fin K → ℕ}

private theorem continuous_expSum {d : ℕ} {ι : Type*} [Fintype ι]
    (v : ι → Fin d → ℂ) (σSq : ℝ) :
    Continuous (fun nVec : Fin d → ℂ ↦ ∑ n : ι, Real.exp (-complexNormSq (v n + nVec) / σSq)) := by
  simp only [complexNormSq_def]
  fun_prop

private theorem continuous_finiteH1 (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K) (m : fc.JointIdx) :
    Continuous (finiteH1 ch fc G σSq j m) := by
  rw [funext (finiteH1_def ch fc G σSq j m)]
  exact continuous_expSum _ σSq

private theorem continuous_finiteH2 (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K) (mRest : fc.InterfIdx j) :
    Continuous (finiteH2 ch fc G σSq j mRest) := by
  rw [funext (finiteH2_def ch fc G σSq j mRest)]
  exact continuous_expSum _ σSq

theorem finiteH1_pos (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K) (m : fc.JointIdx)
    (nVec : Fin (Nr j) → ℂ) : 0 < finiteH1 ch fc G σSq j m nVec := by
  rw [finiteH1_def]
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

theorem finiteH2_pos (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K) (mRest : fc.InterfIdx j)
    (nVec : Fin (Nr j) → ℂ) : 0 < finiteH2 ch fc G σSq j mRest nVec := by
  rw [finiteH2_def]
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

theorem finiteH2_le_finiteH1 (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K) (m : fc.JointIdx)
    (nVec : Fin (Nr j) → ℂ) :
    finiteH2 ch fc G σSq j (fc.projInterf j m) nVec ≤ finiteH1 ch fc G σSq j m nVec := by
  rw [finiteH1_def, finiteH2_def]
  have hsplit := Fintype.sum_equiv (fc.splitJointEquiv j)
    (fun n : fc.JointIdx ↦ Real.exp (-complexNormSq
      ((∑ i : Fin K, (ch.H j i * G i) *ᵥ fc.diffVec i (m i) (n i)) + nVec) / σSq))
    (fun p : fc.CodebookIdx j × fc.InterfIdx j ↦ Real.exp (-complexNormSq
      ((∑ i : Fin K, (ch.H j i * G i) *ᵥ fc.diffVec i (m i) (fc.joinInterf j p.1 p.2 i)) + nVec) /
      σSq)) (fun n ↦ by simp)
  rw [hsplit, Fintype.sum_prod_type]
  have hle := Finset.single_le_sum (f := fun mj' : fc.CodebookIdx j ↦
      ∑ nRest : fc.InterfIdx j, Real.exp (-complexNormSq
        ((∑ i : Fin K, (ch.H j i * G i) *ᵥ fc.diffVec i (m i) (fc.joinInterf j mj' nRest i)) +
          nVec) / σSq))
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ (m j))
  refine le_trans (le_of_eq ?_) hle
  refine Finset.sum_congr rfl fun nRest _ ↦ ?_
  have hf : (∑ i : Fin K,
      (ch.H j i * G i) *ᵥ fc.diffVec i (m i) (fc.joinInterf j (m j) nRest i)) =
      (ch.H j j * G j) *ᵥ fc.diffVec j (m j) (fc.joinInterf j (m j) nRest j) +
      ∑ i ∈ Finset.univ.erase j,
        (ch.H j i * G i) *ᵥ fc.diffVec i (m i) (fc.joinInterf j (m j) nRest i) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
  have hsum_eq : (∑ i : {i : Fin K // i ≠ j},
      (ch.H j i.1 * G i.1) *ᵥ fc.diffVec i.1 (fc.projInterf j m i) (nRest i)) =
      ∑ i ∈ Finset.univ.erase j,
        (ch.H j i * G i) *ᵥ fc.diffVec i (m i) (fc.joinInterf j (m j) nRest i) :=
    Finset.sum_bij (fun (i : {i : Fin K // i ≠ j}) _ ↦ i.1)
      (fun (i : {i : Fin K // i ≠ j}) _ ↦ Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun b hb ↦ ⟨⟨b, (Finset.mem_erase.mp hb).1⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ ↦ by rw [fc.joinInterf_ne j (m j) nRest i.2, fc.projInterf_apply])
  rw [hf, fc.joinInterf_self, fc.diffVec_self, Matrix.mulVec_zero, zero_add, hsum_eq]

private theorem integrable_logb_expSum {d : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    (f : (Fin d → ℂ) → ℝ) (hf_cont : Continuous f) (Mbound : ℝ)
    (hf_pos : ∀ nVec, 0 < f nVec)
    (hf_le : ∀ nVec, f nVec ≤ Mbound)
    (hf_ge : ∀ nVec, Real.exp (-complexNormSq nVec / σSq) ≤ f nVec) :
    Integrable (fun nVec : Fin d → ℂ ↦ Real.logb 2 (f nVec)) (noiseMeasure d σSq) := by
  have hmeas : Measurable (fun nVec ↦ Real.logb 2 (f nVec)) :=
    (hf_cont.measurable.log).div_const _
  have hdom : Integrable (fun nVec : Fin d → ℂ ↦
      (|Real.log Mbound| + complexNormSq nVec / σSq) / Real.log 2) (noiseMeasure d σSq) := by
    have h1 := (integrable_const (|Real.log Mbound|)).add
      ((integrable_complexNormSq_properComplexGaussianMeasure (0 : Fin d → ℂ)
        (noiseCovMatrix d σSq)).div_const σSq)
    rw [noiseMeasure_def]
    exact (h1.div_const (Real.log 2)).congr (ae_of_all _ fun nVec ↦ by simp)
  refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun nVec ↦ ?_)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, Real.norm_eq_abs, abs_div, abs_of_pos hlog2_pos]
  refine div_le_div_of_nonneg_right ?_ hlog2_pos.le
  rw [abs_le]
  constructor
  · have h := Real.log_le_log (Real.exp_pos _) (hf_ge nVec)
    rw [Real.log_exp] at h
    have hneg_div : -complexNormSq nVec / σSq = -(complexNormSq nVec / σSq) := neg_div _ _
    linarith [abs_nonneg (Real.log Mbound), h, hneg_div]
  · have h := Real.log_le_log (hf_pos nVec) (hf_le nVec)
    linarith [le_abs_self (Real.log Mbound), div_nonneg (complexNormSq_nonneg nVec) hσ.le]

theorem integrable_logb_finiteH1 (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) {σSq : ℝ} (hσ : 0 < σSq)
    (j : Fin K) (m : fc.JointIdx) :
    Integrable (fun nVec : Fin (Nr j) → ℂ ↦
      Real.logb 2 (finiteH1 ch fc G σSq j m nVec)) (noiseMeasure (Nr j) σSq) := by
  refine integrable_logb_expSum hσ _ (continuous_finiteH1 ch fc G σSq j m)
    (∏ i : Fin K, (fc.M i : ℝ)) (finiteH1_pos ch fc G σSq j m) (fun nVec ↦ ?_) (fun nVec ↦ ?_)
  · rw [finiteH1_def]
    calc _ ≤ ∑ _n : fc.JointIdx, (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ Real.exp_le_one_iff.mpr
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (complexNormSq_nonneg _)) hσ.le)
      _ = ∏ i : Fin K, (fc.M i : ℝ) := by simp [fc.card_jointIdx]
  · rw [finiteH1_def]
    have hs := Finset.single_le_sum (f := fun n : fc.JointIdx ↦ Real.exp (-complexNormSq
        ((∑ i : Fin K, (ch.H j i * G i) *ᵥ fc.diffVec i (m i) (n i)) + nVec) / σSq))
      (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ m)
    simpa [fc.diffVec_self] using hs

theorem integrable_logb_finiteH2 (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (G : PrecoderProfile K Nt) {σSq : ℝ} (hσ : 0 < σSq)
    (j : Fin K) (mRest : fc.InterfIdx j) :
    Integrable (fun nVec : Fin (Nr j) → ℂ ↦
      Real.logb 2 (finiteH2 ch fc G σSq j mRest nVec)) (noiseMeasure (Nr j) σSq) := by
  refine integrable_logb_expSum hσ _ (continuous_finiteH2 ch fc G σSq j mRest)
    (∏ i ∈ Finset.univ.erase j, (fc.M i : ℝ)) (finiteH2_pos ch fc G σSq j mRest)
    (fun nVec ↦ ?_) (fun nVec ↦ ?_)
  · rw [finiteH2_def]
    calc _ ≤ ∑ _n : fc.InterfIdx j, (1 : ℝ) := Finset.sum_le_sum fun n _ ↦
            Real.exp_le_one_iff.mpr
              (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (complexNormSq_nonneg _)) hσ.le)
      _ = ∏ i ∈ Finset.univ.erase j, (fc.M i : ℝ) := by simp [fc.card_interfIdx j]
  · rw [finiteH2_def]
    have hs := Finset.single_le_sum (f := fun nRest : fc.InterfIdx j ↦ Real.exp (-complexNormSq
        ((∑ i : {i : Fin K // i ≠ j},
          (ch.H j i.1 * G i.1) *ᵥ fc.diffVec i.1 (mRest i) (nRest i)) + nVec) / σSq))
      (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ mRest)
    simpa [fc.diffVec_self] using hs

/-- Splitting `finiteUserRate` into separate `finiteH2` and `finiteH1` expectations. -/
theorem finiteUserRate_eq_sub_add (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) {σSq : ℝ} (hσ : 0 < σSq) (j : Fin K) :
    finiteUserRate ch fc G σSq j =
      Real.logb 2 (fc.M j) +
        (1 / ∏ i ∈ Finset.univ.erase j, (fc.M i : ℝ)) *
          ∑ mRest : fc.InterfIdx j,
            ∫ nVec, Real.logb 2 (finiteH2 ch fc G σSq j mRest nVec) ∂noiseMeasure (Nr j) σSq -
        (1 / ∏ i : Fin K, (fc.M i : ℝ)) *
          ∑ m : fc.JointIdx,
            ∫ nVec, Real.logb 2 (finiteH1 ch fc G σSq j m nVec) ∂noiseMeasure (Nr j) σSq := by
  rw [finiteUserRate_def]
  have hlog_split : ∀ m : fc.JointIdx,
      (∫ nVec, Real.logb 2 (finiteH1 ch fc G σSq j m nVec /
          finiteH2 ch fc G σSq j (fc.projInterf j m) nVec) ∂noiseMeasure (Nr j) σSq) =
        (∫ nVec, Real.logb 2 (finiteH1 ch fc G σSq j m nVec) ∂noiseMeasure (Nr j) σSq) -
          (∫ nVec, Real.logb 2 (finiteH2 ch fc G σSq j (fc.projInterf j m) nVec)
            ∂noiseMeasure (Nr j) σSq) := fun m ↦ by
    have hfun : (fun nVec ↦ Real.logb 2 (finiteH1 ch fc G σSq j m nVec /
        finiteH2 ch fc G σSq j (fc.projInterf j m) nVec)) =
        fun nVec ↦ Real.logb 2 (finiteH1 ch fc G σSq j m nVec) -
          Real.logb 2 (finiteH2 ch fc G σSq j (fc.projInterf j m) nVec) := by
      ext nVec
      exact Real.logb_div (finiteH1_pos ch fc G σSq j m nVec).ne'
        (finiteH2_pos ch fc G σSq j (fc.projInterf j m) nVec).ne'
    rw [hfun, integral_sub (integrable_logb_finiteH1 ch fc G hσ j m)
      (integrable_logb_finiteH2 ch fc G hσ j (fc.projInterf j m))]
  simp_rw [hlog_split, Finset.sum_sub_distrib]
  have hsplit_sum : (∑ m : fc.JointIdx,
      ∫ nVec, Real.logb 2 (finiteH2 ch fc G σSq j (fc.projInterf j m) nVec)
        ∂noiseMeasure (Nr j) σSq) =
      (fc.M j : ℝ) * ∑ mRest : fc.InterfIdx j,
        ∫ nVec, Real.logb 2 (finiteH2 ch fc G σSq j mRest nVec) ∂noiseMeasure (Nr j) σSq := by
    have heq : (∑ x : fc.CodebookIdx j × fc.InterfIdx j,
        ∫ nVec, Real.logb 2 (finiteH2 ch fc G σSq j (fc.projInterf j
          ((fc.splitJointEquiv j).symm x)) nVec) ∂noiseMeasure (Nr j) σSq) =
        ∑ m : fc.JointIdx, ∫ nVec, Real.logb 2 (finiteH2 ch fc G σSq j (fc.projInterf j m) nVec)
          ∂noiseMeasure (Nr j) σSq :=
      Fintype.sum_equiv (fc.splitJointEquiv j).symm _ _ fun _ ↦ rfl
    rw [← heq, Fintype.sum_prod_type]
    simp only [fc.splitJointEquiv_symm_apply, fc.projInterf_joinInterf, Finset.sum_const,
      Finset.card_univ, fc.card_codebookIdx j, nsmul_eq_mul]
  have hprod : (∏ i : Fin K, (fc.M i : ℝ)) =
      (fc.M j : ℝ) * ∏ i ∈ Finset.univ.erase j, (fc.M i : ℝ) :=
    (Finset.mul_prod_erase Finset.univ (fun i ↦ (fc.M i : ℝ)) (Finset.mem_univ j)).symm
  have hMj_ne : (fc.M j : ℝ) ≠ 0 := (Nat.cast_pos.mpr (fc.M_pos j)).ne'
  have hpe_ne : (∏ i ∈ Finset.univ.erase j, (fc.M i : ℝ)) ≠ 0 :=
    (Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (fc.M_pos i)).ne'
  rw [mul_sub, hsplit_sum, hprod]; field_simp [hMj_ne, hpe_ne]; ring

private def twoUserJointEquiv {Nt : Fin 2 → ℕ} (fc : FiniteConstellation 2 Nt) :
    fc.JointIdx ≃ fc.CodebookIdx 0 × fc.CodebookIdx 1 where
  toFun m := (m 0, m 1)
  invFun p i := match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
  left_inv m := by funext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl

private def twoUserInterfEquivZero {Nt : Fin 2 → ℕ} (fc : FiniteConstellation 2 Nt) :
    fc.InterfIdx 0 ≃ fc.CodebookIdx 1 where
  toFun f := f ⟨1, by decide⟩
  invFun x i := by
    have hi : i.1 = ⟨1, by decide⟩ := by
      rcases i with ⟨⟨k, hk⟩, hne⟩; interval_cases k <;> [exact False.elim (hne rfl); rfl]
    exact hi ▸ x
  left_inv f := by funext ⟨i, hi⟩; fin_cases i <;> [exact False.elim (hi rfl); rfl]
  right_inv _ := rfl

private def twoUserInterfEquivOne {Nt : Fin 2 → ℕ} (fc : FiniteConstellation 2 Nt) :
    fc.InterfIdx 1 ≃ fc.CodebookIdx 0 where
  toFun f := f ⟨0, by decide⟩
  invFun x i := by
    have hi : i.1 = ⟨0, by decide⟩ := by
      rcases i with ⟨⟨k, hk⟩, hne⟩; interval_cases k <;> [rfl; exact False.elim (hne rfl)]
    exact hi ▸ x
  left_inv f := by funext ⟨i, hi⟩; fin_cases i <;> [rfl; exact False.elim (hi rfl)]
  right_inv _ := rfl

/-- Two-user simplification of Proposition 1 for user `0` when $K = 2$. -/
theorem finiteUserRate_twoUser_zero {Nt Nr : Fin 2 → ℕ} (ch : MIMOICChannel 2 Nt Nr)
    (fc : FiniteConstellation 2 Nt) (G : PrecoderProfile 2 Nt) {σSq : ℝ} (hσ : 0 < σSq) :
    finiteUserRate ch fc G σSq 0 =
      Real.logb 2 (fc.M 0) +
        (1 / (fc.M 1 : ℝ)) * ∑ m1 : fc.CodebookIdx 1,
          ∫ nVec, Real.logb 2 (∑ n1 : fc.CodebookIdx 1, Real.exp (-complexNormSq
            ((ch.H 0 1 * G 1) *ᵥ fc.diffVec 1 m1 n1 + nVec) / σSq))
            ∂noiseMeasure (Nr 0) σSq -
        (1 / ((fc.M 0 : ℝ) * (fc.M 1 : ℝ))) *
          ∑ m0 : fc.CodebookIdx 0, ∑ m1 : fc.CodebookIdx 1,
            ∫ nVec, Real.logb 2 (∑ n0 : fc.CodebookIdx 0, ∑ n1 : fc.CodebookIdx 1,
              Real.exp (-complexNormSq
                ((ch.H 0 0 * G 0) *ᵥ fc.diffVec 0 m0 n0 +
                  (ch.H 0 1 * G 1) *ᵥ fc.diffVec 1 m1 n1 + nVec) / σSq))
              ∂noiseMeasure (Nr 0) σSq := by
  rw [finiteUserRate_eq_sub_add ch fc G hσ 0]
  have herase : Finset.univ.erase (0 : Fin 2) = {(1 : Fin 2)} := by decide
  have huniq : (Finset.univ : Finset {i : Fin 2 // i ≠ 0}) = {⟨1, by decide⟩} := by decide
  rw [herase, Finset.prod_singleton, Fin.prod_univ_two]
  have hsum2 : (∑ mRest : fc.InterfIdx 0,
      ∫ nVec, Real.logb 2 (finiteH2 ch fc G σSq 0 mRest nVec) ∂noiseMeasure (Nr 0) σSq) =
      ∑ m1 : fc.CodebookIdx 1,
        ∫ nVec, Real.logb 2 (∑ n1 : fc.CodebookIdx 1, Real.exp (-complexNormSq
          ((ch.H 0 1 * G 1) *ᵥ fc.diffVec 1 m1 n1 + nVec) / σSq))
          ∂noiseMeasure (Nr 0) σSq := by
    refine Fintype.sum_equiv (twoUserInterfEquivZero fc) _ _ fun mRest ↦ ?_
    congr 1; ext nVec; congr 1; rw [finiteH2_def]
    refine Fintype.sum_equiv (twoUserInterfEquivZero fc) _ _ fun nRest ↦ ?_
    rw [Finset.sum_congr huniq (fun _ _ ↦ rfl), Finset.sum_singleton]; rfl
  have hsum1 : (∑ m : fc.JointIdx,
      ∫ nVec, Real.logb 2 (finiteH1 ch fc G σSq 0 m nVec) ∂noiseMeasure (Nr 0) σSq) =
      ∑ m0 : fc.CodebookIdx 0, ∑ m1 : fc.CodebookIdx 1,
        ∫ nVec, Real.logb 2 (∑ n0 : fc.CodebookIdx 0, ∑ n1 : fc.CodebookIdx 1,
          Real.exp (-complexNormSq
            ((ch.H 0 0 * G 0) *ᵥ fc.diffVec 0 m0 n0 +
              (ch.H 0 1 * G 1) *ᵥ fc.diffVec 1 m1 n1 + nVec) / σSq))
          ∂noiseMeasure (Nr 0) σSq := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (twoUserJointEquiv fc) _ _ fun m ↦ ?_
    congr 1; ext nVec; congr 1
    rw [finiteH1_def, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (twoUserJointEquiv fc) _ _ fun n ↦ ?_
    simp [Fin.sum_univ_two, twoUserJointEquiv]
  rw [hsum2, hsum1]

/-- Two-user simplification of Proposition 1 for user `1` when $K = 2$. -/
theorem finiteUserRate_twoUser_one {Nt Nr : Fin 2 → ℕ} (ch : MIMOICChannel 2 Nt Nr)
    (fc : FiniteConstellation 2 Nt) (G : PrecoderProfile 2 Nt) {σSq : ℝ} (hσ : 0 < σSq) :
    finiteUserRate ch fc G σSq 1 =
      Real.logb 2 (fc.M 1) +
        (1 / (fc.M 0 : ℝ)) * ∑ m0 : fc.CodebookIdx 0,
          ∫ nVec, Real.logb 2 (∑ n0 : fc.CodebookIdx 0, Real.exp (-complexNormSq
            ((ch.H 1 0 * G 0) *ᵥ fc.diffVec 0 m0 n0 + nVec) / σSq))
            ∂noiseMeasure (Nr 1) σSq -
        (1 / ((fc.M 0 : ℝ) * (fc.M 1 : ℝ))) *
          ∑ m0 : fc.CodebookIdx 0, ∑ m1 : fc.CodebookIdx 1,
            ∫ nVec, Real.logb 2 (∑ n0 : fc.CodebookIdx 0, ∑ n1 : fc.CodebookIdx 1,
              Real.exp (-complexNormSq
                ((ch.H 1 0 * G 0) *ᵥ fc.diffVec 0 m0 n0 +
                  (ch.H 1 1 * G 1) *ᵥ fc.diffVec 1 m1 n1 + nVec) / σSq))
              ∂noiseMeasure (Nr 1) σSq := by
  rw [finiteUserRate_eq_sub_add ch fc G hσ 1]
  have herase : Finset.univ.erase (1 : Fin 2) = {(0 : Fin 2)} := by decide
  have huniq : (Finset.univ : Finset {i : Fin 2 // i ≠ 1}) = {⟨0, by decide⟩} := by decide
  rw [herase, Finset.prod_singleton, Fin.prod_univ_two]
  have hsum2 : (∑ mRest : fc.InterfIdx 1,
      ∫ nVec, Real.logb 2 (finiteH2 ch fc G σSq 1 mRest nVec) ∂noiseMeasure (Nr 1) σSq) =
      ∑ m0 : fc.CodebookIdx 0,
        ∫ nVec, Real.logb 2 (∑ n0 : fc.CodebookIdx 0, Real.exp (-complexNormSq
          ((ch.H 1 0 * G 0) *ᵥ fc.diffVec 0 m0 n0 + nVec) / σSq))
          ∂noiseMeasure (Nr 1) σSq := by
    refine Fintype.sum_equiv (twoUserInterfEquivOne fc) _ _ fun mRest ↦ ?_
    congr 1; ext nVec; congr 1; rw [finiteH2_def]
    refine Fintype.sum_equiv (twoUserInterfEquivOne fc) _ _ fun nRest ↦ ?_
    rw [Finset.sum_congr huniq (fun _ _ ↦ rfl), Finset.sum_singleton]; rfl
  have hsum1 : (∑ m : fc.JointIdx,
      ∫ nVec, Real.logb 2 (finiteH1 ch fc G σSq 1 m nVec) ∂noiseMeasure (Nr 1) σSq) =
      ∑ m0 : fc.CodebookIdx 0, ∑ m1 : fc.CodebookIdx 1,
        ∫ nVec, Real.logb 2 (∑ n0 : fc.CodebookIdx 0, ∑ n1 : fc.CodebookIdx 1,
          Real.exp (-complexNormSq
            ((ch.H 1 0 * G 0) *ᵥ fc.diffVec 0 m0 n0 +
              (ch.H 1 1 * G 1) *ᵥ fc.diffVec 1 m1 n1 + nVec) / σSq))
          ∂noiseMeasure (Nr 1) σSq := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (twoUserJointEquiv fc) _ _ fun m ↦ ?_
    congr 1; ext nVec; congr 1
    rw [finiteH1_def, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (twoUserJointEquiv fc) _ _ fun n ↦ ?_
    simp [Fin.sum_univ_two, twoUserJointEquiv]
  rw [hsum2, hsum1]

/-- Nonnegativity $0 \le R_{j,\mathrm{finite}}$ of the finite-alphabet mutual information rate
for any $\sigma^2 > 0$. -/
theorem finiteUserRate_nonneg (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) {σSq : ℝ} (hσ : 0 < σSq) (j : Fin K) :
    0 ≤ finiteUserRate ch fc G σSq j := by
  rw [← finiteMutualInfoRate_eq_finiteUserRate ch fc G hσ j, finiteMutualInfoRate_def]
  exact div_nonneg ENNReal.toReal_nonneg (Real.log_pos (by norm_num)).le

/-- Constellation capacity upper bound $R_{j,\mathrm{finite}} \le \log_2 M_j$. -/
theorem finiteUserRate_le_logb_M (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (G : PrecoderProfile K Nt) (σSq : ℝ) (j : Fin K) :
    finiteUserRate ch fc G σSq j ≤ Real.logb 2 (fc.M j) := by
  rw [finiteUserRate_def]
  have hprod_pos : 0 < ∏ i : Fin K, (fc.M i : ℝ) :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (fc.M_pos i)
  have hint_nonneg : ∀ m : fc.JointIdx,
      0 ≤ ∫ nVec, Real.logb 2 (finiteH1 ch fc G σSq j m nVec /
        finiteH2 ch fc G σSq j (fc.projInterf j m) nVec) ∂noiseMeasure (Nr j) σSq := fun m ↦
    integral_nonneg fun nVec ↦ Real.logb_nonneg (by norm_num)
      ((one_le_div (finiteH2_pos ch fc G σSq j (fc.projInterf j m) nVec)).mpr
        (finiteH2_le_finiteH1 ch fc G σSq j m nVec))
  have hsum_nonneg : 0 ≤ (1 / ∏ i : Fin K, (fc.M i : ℝ)) *
      ∑ m : fc.JointIdx, ∫ nVec, Real.logb 2 (finiteH1 ch fc G σSq j m nVec /
        finiteH2 ch fc G σSq j (fc.projInterf j m) nVec) ∂noiseMeasure (Nr j) σSq :=
    mul_nonneg (one_div_nonneg.mpr hprod_pos.le) (Finset.sum_nonneg fun m _ ↦ hint_nonneg m)
  linarith

end TwoUserAndBounds

end Papers.arxiv_1307_4815
