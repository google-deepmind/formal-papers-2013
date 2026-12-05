module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: He Chen, Yonghui Li, Raymond H. Y. Louie,
   Branka Vucetic, "Autonomous Demand Side Management Based on Energy Consumption Scheduling and
   Instantaneous Load Billing: An Aggregative Game Approach", arXiv:1306.3383 (v1),
   https://arxiv.org/abs/1306.3383, DOI: https://doi.org/10.1109/TSG.2014.2311122. Original
   paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1306_3383.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nash Equilibrium Analysis, Strong Monotonicity, and Lipschitz Bounds

This module formalizes Section III-B and Appendices A–D of Chen, Li, Louie, and Vucetic
(`arXiv:1306.3383v1`) under standard Lean axioms:

1. **Feasible set geometry (`lemma:property_set_function` part 1)**: nonemptiness, convexity,
   closedness, and compactness of each individual action set $\mathcal{Q}_n$
   (`individualFeasibleSet_nonempty`, `individualFeasibleSet_convex`,
   `individualFeasibleSet_isClosed`, `individualFeasibleSet_isCompact`) and of the joint feasible
   set $\mathcal{Q} = \prod_{n=1}^N \mathcal{Q}_n$ (`jointFeasibleSet_nonempty`,
   `jointFeasibleSet_convex`, `jointFeasibleSet_isClosed`, `jointFeasibleSet_isCompact`).
2. **Payoff smoothness, diagonal Hessian positivity, and convexity (`lemma:property_set_function`
   part 2, `appendix_A.tex` eq. `(12)`)**: diagonal Hessian entry `slotHessianDiag` and its strict
   positivity `pos_slotHessianDiag`, first and second derivatives of each player's slot cost
   (`hasDerivAt_slotCost_player`, `contDiffOn_slotCost_player`, `strictConvexOn_slotCost_player`),
   convexity of `instantaneousBill` in $\mathbf{q}_n$, and concavity of `dsmPayoff` in
   $\mathbf{q}_n$.
3. **Variational inequality equivalence (`lemma:eq_game_VI`, `game.tex` eq. `(9)`–`(11)`)**:
   identification of each player's payoff gradient with the negative player pseudogradient
   (`gradient_dsmPayoff_player_eq_neg_playerPseudogradient`) and equivalence between pure Nash
   equilibria and solutions of $\mathrm{VI}(\mathcal{Q}, \mathbf{F})$
   (`isDsmNashEquilibrium_iff_isVariationalInequalitySol`).
4. **Jacobian quadratic-form lower bound, strong monotonicity, Lipschitz continuity, and unique
   Nash equilibrium (`Prop:unique_NE`, `appendix_B.tex` eq. `(13)`–`(22)`, `appendix_C.tex`,
   `appendix_D.tex`)**: transposed slot Jacobian `slotJacobianTranspose`, auxiliary vector bound
   `slotAuxVector_dotProduct_self_le`, eigenvalue gap `slotEigenGap` and positivity
   `pos_slotEigenGap` under $2 \le N$ and $b_h < 3 + 4 / (N - 1)$, uniform quadratic-form lower
   bound `quadForm_slotJacobianTranspose_ge`, strong and strict monotonicity of
   `gamePseudogradient` (`exists_strongMonotoneConst_gamePseudogradient`,
   `isStrictlyMonotone_gamePseudogradient`), Lipschitz continuity of `gamePseudogradient` and
   `playerPseudogradient` (`exists_lipschitzConst_gamePseudogradient`,
   `exists_lipschitzConst_playerPseudogradient_agg`), and existence and uniqueness of the pure
   Nash equilibrium (`existsUnique_isDsmNashEquilibrium`).

## Main declarations

- `Papers.arxiv_1306_3383.individualFeasibleSet_nonempty`,
  `Papers.arxiv_1306_3383.individualFeasibleSet_convex`,
  `Papers.arxiv_1306_3383.individualFeasibleSet_isClosed`,
  `Papers.arxiv_1306_3383.individualFeasibleSet_isCompact`,
  `Papers.arxiv_1306_3383.jointFeasibleSet_nonempty`,
  `Papers.arxiv_1306_3383.jointFeasibleSet_convex`,
  `Papers.arxiv_1306_3383.jointFeasibleSet_isClosed`,
  `Papers.arxiv_1306_3383.jointFeasibleSet_isCompact`: topological and convex geometry of the
  individual and joint feasible sets.
- `Papers.arxiv_1306_3383.slotHessianDiag`, `Papers.arxiv_1306_3383.pos_slotHessianDiag`,
  `Papers.arxiv_1306_3383.hasDerivAt_slotCost_player`,
  `Papers.arxiv_1306_3383.contDiffOn_slotCost_player`,
  `Papers.arxiv_1306_3383.strictConvexOn_slotCost_player`,
  `Papers.arxiv_1306_3383.convexOn_instantaneousBill_player`,
  `Papers.arxiv_1306_3383.concaveOn_dsmPayoff_player`: smoothness, diagonal Hessian positivity,
  and unilateral convexity/concavity of instantaneous billing and payoffs.
- `Papers.arxiv_1306_3383.gradient_dsmPayoff_player_eq_neg_playerPseudogradient`,
  `Papers.arxiv_1306_3383.isDsmNashEquilibrium_iff_isVariationalInequalitySol`: variational
  inequality characterization of Nash equilibria.
- `Papers.arxiv_1306_3383.slotJacobianTranspose`, `Papers.arxiv_1306_3383.slotAuxVector`,
  `Papers.arxiv_1306_3383.slotAuxVector_dotProduct_self_le`,
  `Papers.arxiv_1306_3383.slotEigenGap`, `Papers.arxiv_1306_3383.pos_slotEigenGap`,
  `Papers.arxiv_1306_3383.quadForm_slotJacobianTranspose_ge`,
  `Papers.arxiv_1306_3383.exists_strongMonotoneConst_gamePseudogradient`,
  `Papers.arxiv_1306_3383.isStrictlyMonotone_gamePseudogradient`,
  `Papers.arxiv_1306_3383.exists_lipschitzConst_gamePseudogradient`,
  `Papers.arxiv_1306_3383.exists_lipschitzConst_playerPseudogradient_agg`,
  `Papers.arxiv_1306_3383.existsUnique_isDsmNashEquilibrium`: strong monotonicity, Lipschitz
  regularity, and unique Nash equilibrium existence.

## Source correspondence

Anchored to `game.tex`, `appendix_A.tex`, `appendix_B.tex`,
`appendix_C.tex`, and `appendix_D.tex`:

- `game.tex` `lemma:property_set_function` & `appendix_A.tex` eq. `(12)`:
  `individualFeasibleSet_nonempty`, `individualFeasibleSet_convex`,
  `individualFeasibleSet_isClosed`, `individualFeasibleSet_isCompact`, `jointFeasibleSet_nonempty`,
  `jointFeasibleSet_convex`, `jointFeasibleSet_isClosed`, `jointFeasibleSet_isCompact`,
  `slotHessianDiag`, `pos_slotHessianDiag`, `hasDerivAt_slotCost_player`,
  `contDiffOn_slotCost_player`, `strictConvexOn_slotCost_player`,
  `convexOn_instantaneousBill_player`, `concaveOn_dsmPayoff_player`.
- `game.tex` `lemma:eq_game_VI` eq. `(9)`–`(11)`:
  `gradient_dsmPayoff_player_eq_neg_playerPseudogradient`,
  `isDsmNashEquilibrium_iff_isVariationalInequalitySol`.
- `game.tex` `Prop:unique_NE` & `appendix_B.tex` eq. `(13)`–`(22)`: `slotJacobianTranspose`,
  `slotAuxVector`, `slotAuxVector_dotProduct_self_le`, `slotEigenGap`, `pos_slotEigenGap`,
  `quadForm_slotJacobianTranspose_ge`, `exists_strongMonotoneConst_gamePseudogradient`,
  `isStrictlyMonotone_gamePseudogradient`, `existsUnique_isDsmNashEquilibrium`.
- `appendix_C.tex` eq. `(23)`–`(28)` & `appendix_D.tex`:
  `exists_lipschitzConst_gamePseudogradient`, `exists_lipschitzConst_playerPseudogradient_agg`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1306_3383

noncomputable section

private lemma continuousOn_finset_sum' {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} {S : Set X}
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using continuousOn_const
  | @insert a s ha ih =>
    have hSum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hSum]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

section FeasibleSetGeometry

variable {N H : ℕ}

/-- Nonemptiness of each consumer's individual feasible consumption set $\mathcal{Q}_n$,
constructed by convex interpolation between `cfg.qMin n` and `cfg.qMax n`. -/
theorem individualFeasibleSet_nonempty (cfg : DsmConfig N H) (n : Fin N) :
    (individualFeasibleSet cfg n).Nonempty := by
  set sMin := ∑ h, cfg.qMin n h
  set sMax := ∑ h, cfg.qMax n h
  obtain ⟨hMin, hMax⟩ := cfg.totalEnergy_mem_Icc n
  by_cases hEq : sMin = sMax
  · refine ⟨WithLp.toLp 2 (fun h ↦ cfg.qMin n h), mem_individualFeasibleSet_iff.mpr ⟨?_, ?_⟩⟩
    · simp only [sMin] at hMin hEq
      change sMin = cfg.totalEnergy n
      linarith
    · intro h
      exact ⟨le_rfl, cfg.qMin_le_qMax n h⟩
  · have hLt : sMin < sMax := lt_of_le_of_ne (hMin.trans hMax) hEq
    have hDenom : 0 < sMax - sMin := sub_pos.mpr hLt
    set t := (cfg.totalEnergy n - sMin) / (sMax - sMin)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hMin) hDenom.le
    have ht1 : t ≤ 1 := (div_le_one hDenom).mpr (sub_le_sub_right hMax sMin)
    refine ⟨WithLp.toLp 2 (fun h ↦ (1 - t) * cfg.qMin n h + t * cfg.qMax n h),
      mem_individualFeasibleSet_iff.mpr ⟨?_, ?_⟩⟩
    · change ∑ h, ((1 - t) * cfg.qMin n h + t * cfg.qMax n h) = cfg.totalEnergy n
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      change (1 - t) * sMin + t * sMax = cfg.totalEnergy n
      have hMul : t * (sMax - sMin) = cfg.totalEnergy n - sMin :=
        div_mul_cancel₀ _ (ne_of_gt hDenom)
      linarith
    · intro h
      have hBounds := cfg.qMin_le_qMax n h
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
      change cfg.qMin n h ≤ (1 - t) * cfg.qMin n h + t * cfg.qMax n h ∧
        (1 - t) * cfg.qMin n h + t * cfg.qMax n h ≤ cfg.qMax n h
      exact ⟨by nlinarith, by nlinarith⟩

/-- Convexity of each consumer's individual feasible consumption set $\mathcal{Q}_n$. -/
theorem individualFeasibleSet_convex (cfg : DsmConfig N H) (n : Fin N) :
    Convex ℝ (individualFeasibleSet cfg n) := by
  intro x hx y hy a b ha hb hab
  rw [mem_individualFeasibleSet_iff] at hx hy ⊢
  refine ⟨?_, fun h ↦ ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.1, hy.1]
    calc a * cfg.totalEnergy n + b * cfg.totalEnergy n
        = (a + b) * cfg.totalEnergy n := by ring
      _ = cfg.totalEnergy n := by rw [hab, one_mul]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    obtain ⟨hxMin, hxMax⟩ := hx.2 h
    obtain ⟨hyMin, hyMax⟩ := hy.2 h
    refine ⟨?_, ?_⟩
    · calc cfg.qMin n h = (a + b) * cfg.qMin n h := by rw [hab, one_mul]
        _ = a * cfg.qMin n h + b * cfg.qMin n h := by ring
        _ ≤ a * x h + b * y h := add_le_add (mul_le_mul_of_nonneg_left hxMin ha)
            (mul_le_mul_of_nonneg_left hyMin hb)
    · calc a * x h + b * y h
          ≤ a * cfg.qMax n h + b * cfg.qMax n h := add_le_add
            (mul_le_mul_of_nonneg_left hxMax ha) (mul_le_mul_of_nonneg_left hyMax hb)
        _ = (a + b) * cfg.qMax n h := by ring
        _ = cfg.qMax n h := by rw [hab, one_mul]

/-- Closedness of each consumer's individual feasible consumption set $\mathcal{Q}_n$. -/
theorem individualFeasibleSet_isClosed (cfg : DsmConfig N H) (n : Fin N) :
    IsClosed (individualFeasibleSet cfg n) := by
  have hEq : individualFeasibleSet cfg n =
      {qn : Profile H | (∑ h, qn h) = cfg.totalEnergy n} ∩
        ⋂ h : Fin H, {qn : Profile H | qn h ∈ Set.Icc (cfg.qMin n h) (cfg.qMax n h)} := by
    ext qn
    simp only [mem_individualFeasibleSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_iInter, Set.mem_Icc]
  rw [hEq]
  refine IsClosed.inter ?_ (isClosed_iInter fun h ↦
    isClosed_Icc.preimage (PiLp.continuous_apply 2 _ h))
  refine isClosed_eq ?_ continuous_const
  have hcoord : ∀ h : Fin H, Continuous (fun qn : Profile H ↦ qn h) :=
    fun h ↦ PiLp.continuous_apply 2 _ h
  fun_prop

/-- Compactness of each consumer's individual feasible consumption set $\mathcal{Q}_n$. -/
theorem individualFeasibleSet_isCompact (cfg : DsmConfig N H) (n : Fin N) :
    IsCompact (individualFeasibleSet cfg n) := by
  set R := Real.sqrt (∑ h, (cfg.qMax n h) ^ 2)
  refine (isCompact_closedBall (0 : Profile H) R).of_isClosed_subset
    (individualFeasibleSet_isClosed cfg n) fun qn hqn ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hNormSq : ‖qn‖ ^ 2 ≤ ∑ h, (cfg.qMax n h) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun h _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    have h0 : 0 ≤ qn h := nonneg_apply_of_mem_individualFeasibleSet hqn h
    have hMax : qn h ≤ cfg.qMax n h := ((mem_individualFeasibleSet_iff.mp hqn).2 h).2
    exact sq_le_sq.mpr (by rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans hMax)]; exact hMax)
  exact Real.le_sqrt_of_sq_le hNormSq

/-- Nonemptiness of the joint feasible consumption set $\mathcal{Q}$. -/
theorem jointFeasibleSet_nonempty (cfg : DsmConfig N H) :
    (jointFeasibleSet cfg).Nonempty :=
  GameTheory.nonempty_piLpStrategySet (individualFeasibleSet_nonempty cfg)

/-- Convexity of the joint feasible consumption set $\mathcal{Q}$. -/
theorem jointFeasibleSet_convex (cfg : DsmConfig N H) :
    Convex ℝ (jointFeasibleSet cfg) :=
  GameTheory.convex_piLpStrategySet (individualFeasibleSet_convex cfg)

/-- Closedness of the joint feasible consumption set $\mathcal{Q}$. -/
theorem jointFeasibleSet_isClosed (cfg : DsmConfig N H) :
    IsClosed (jointFeasibleSet cfg) :=
  GameTheory.isClosed_piLpStrategySet (individualFeasibleSet_isClosed cfg)

/-- Completeness of the joint feasible consumption set $\mathcal{Q}$. -/
theorem jointFeasibleSet_isComplete (cfg : DsmConfig N H) :
    IsComplete (jointFeasibleSet cfg) :=
  (jointFeasibleSet_isClosed cfg).isComplete

/-- Compactness of the joint feasible consumption set $\mathcal{Q}$. -/
theorem jointFeasibleSet_isCompact (cfg : DsmConfig N H) :
    IsCompact (jointFeasibleSet cfg) :=
  GameTheory.isCompact_piLpStrategySet (individualFeasibleSet_isCompact cfg)

end FeasibleSetGeometry

section PayoffConvexity

variable {N H : ℕ}

/-- Diagonal entry $q_n^h p_h''(q_\Sigma^h) + 2 p_h'(q_\Sigma^h)$ of the Hessian
$\nabla_{\mathbf{q}_n}^2 \mathcal{B}_n(\mathbf{q}_n, \mathbf{q}_{-n})$ in slot `h`. -/
def slotHessianDiag (cfg : DsmConfig N H) (h : Fin H) (qnh qSigmaH : ℝ) : ℝ :=
  qnh * (cfg.priceCoeffA h * cfg.priceExpB h * (cfg.priceExpB h - 1) *
    qSigmaH ^ (cfg.priceExpB h - 2)) +
    2 * (cfg.priceCoeffA h * cfg.priceExpB h * qSigmaH ^ (cfg.priceExpB h - 1))

/-- Definitional unfolding of `slotHessianDiag`. -/
theorem slotHessianDiag_def (cfg : DsmConfig N H) (h : Fin H) (qnh qSigmaH : ℝ) :
    slotHessianDiag cfg h qnh qSigmaH =
      qnh * (cfg.priceCoeffA h * cfg.priceExpB h * (cfg.priceExpB h - 1) *
        qSigmaH ^ (cfg.priceExpB h - 2)) +
        2 * (cfg.priceCoeffA h * cfg.priceExpB h * qSigmaH ^ (cfg.priceExpB h - 1)) :=
  rfl

/-- Evaluation of `slotHessianDiag`. -/
@[simp, grind =]
theorem slotHessianDiag_apply (cfg : DsmConfig N H) (h : Fin H) (qnh qSigmaH : ℝ) :
    slotHessianDiag cfg h qnh qSigmaH =
      qnh * (cfg.priceCoeffA h * cfg.priceExpB h * (cfg.priceExpB h - 1) *
        qSigmaH ^ (cfg.priceExpB h - 2)) +
        2 * (cfg.priceCoeffA h * cfg.priceExpB h * qSigmaH ^ (cfg.priceExpB h - 1)) :=
  rfl

/-- Strict positivity of every diagonal entry of $\nabla_{\mathbf{q}_n}^2 \mathcal{B}_n$ when
$q_n^h \ge 0$ and $q_\Sigma^h > 0$. -/
theorem pos_slotHessianDiag (cfg : DsmConfig N H) (h : Fin H) {qnh qSigmaH : ℝ}
    (hqnh : 0 ≤ qnh) (hqSigmaH : 0 < qSigmaH) :
    0 < slotHessianDiag cfg h qnh qSigmaH := by
  rw [slotHessianDiag_apply]
  have ha : 0 < cfg.priceCoeffA h := cfg.pos_priceCoeffA h
  have hb : 0 < cfg.priceExpB h := lt_of_lt_of_le zero_lt_one (cfg.one_le_priceExpB h)
  have hb1 : 0 ≤ cfg.priceExpB h - 1 := sub_nonneg.mpr (cfg.one_le_priceExpB h)
  have hpow2 : 0 ≤ qSigmaH ^ (cfg.priceExpB h - 2) := Real.rpow_nonneg hqSigmaH.le _
  have hpow1 : 0 < qSigmaH ^ (cfg.priceExpB h - 1) := Real.rpow_pos_of_pos hqSigmaH _
  have hterm1 : 0 ≤ qnh * (cfg.priceCoeffA h * cfg.priceExpB h * (cfg.priceExpB h - 1) *
      qSigmaH ^ (cfg.priceExpB h - 2)) :=
    mul_nonneg hqnh (mul_nonneg (mul_nonneg (mul_nonneg ha.le hb.le) hb1) hpow2)
  have hterm2 : 0 < 2 * (cfg.priceCoeffA h * cfg.priceExpB h * qSigmaH ^ (cfg.priceExpB h - 1)) :=
    mul_pos zero_lt_two (mul_pos (mul_pos ha hb) hpow1)
  linarith

/-- First derivative of a single player's slot cost $x \mapsto p_h(s_{-n}^h + x) x$ at $x$ when
$s_{-n}^h + x > 0$. -/
theorem hasDerivAt_slotCost_player (cfg : DsmConfig N H) (h : Fin H) (sOther x : ℝ)
    (hs : 0 < sOther + x) :
    HasDerivAt (fun y ↦ slotPrice cfg h (sOther + y) * y)
      (slotPseudogradient cfg h x (sOther + x)) x := by
  have hsNe : sOther + x ≠ 0 := ne_of_gt hs
  have hAff : HasDerivAt (fun y ↦ sOther + y) 1 x := by
    simpa using (hasDerivAt_id' x).const_add sOther
  have hPow : HasDerivAt (fun y ↦ (sOther + y) ^ cfg.priceExpB h)
      (cfg.priceExpB h * (sOther + x) ^ (cfg.priceExpB h - 1) * 1) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hsNe)).comp x hAff
  have hPrice : HasDerivAt (fun y ↦ slotPrice cfg h (sOther + y))
      (cfg.priceCoeffA h * (cfg.priceExpB h * (sOther + x) ^ (cfg.priceExpB h - 1) * 1)) x := by
    simpa only [slotPrice_apply] using (hPow.const_mul (cfg.priceCoeffA h)).add_const _
  have hProd := hPrice.mul (hasDerivAt_id' x)
  convert hProd using 1
  simp only [slotPseudogradient_apply, slotPrice_apply, mul_one]
  have hrpow : (sOther + x) ^ cfg.priceExpB h =
      (sOther + x) ^ (cfg.priceExpB h - 1) * (sOther + x) := by
    conv_lhs => rw [← sub_add_cancel (cfg.priceExpB h) 1]
    rw [Real.rpow_add hs, Real.rpow_one]
  rw [hrpow]
  ring

/-- Second derivative of a single player's slot cost (derivative of `slotPseudogradient`) at $x$
when $s_{-n}^h + x > 0$. -/
theorem hasDerivAt_slotPseudogradient_player (cfg : DsmConfig N H) (h : Fin H) (sOther x : ℝ)
    (hs : 0 < sOther + x) :
    HasDerivAt (fun y ↦ slotPseudogradient cfg h y (sOther + y))
      (slotHessianDiag cfg h x (sOther + x)) x := by
  have hsNe : sOther + x ≠ 0 := ne_of_gt hs
  have hAff : HasDerivAt (fun y ↦ sOther + y) 1 x := by
    simpa using (hasDerivAt_id' x).const_add sOther
  have hPow : HasDerivAt (fun y ↦ (sOther + y) ^ (cfg.priceExpB h - 1))
      ((cfg.priceExpB h - 1) * (sOther + x) ^ (cfg.priceExpB h - 1 - 1) * 1) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hsNe)).comp x hAff
  have hLin : HasDerivAt (fun y ↦ cfg.priceExpB h * y + (sOther + y))
      (cfg.priceExpB h * 1 + 1) x :=
    ((hasDerivAt_id' x).const_mul (cfg.priceExpB h)).add hAff
  have hProd := (hPow.const_mul (cfg.priceCoeffA h)).mul hLin
  have hFull := hProd.add_const (cfg.priceBaseC h)
  refine hFull.congr_deriv ?_
  have hSub : cfg.priceExpB h - 1 - 1 = cfg.priceExpB h - 2 := by ring
  have hrpow : (sOther + x) ^ (cfg.priceExpB h - 1) =
      (sOther + x) ^ (cfg.priceExpB h - 2) * (sOther + x) := by
    conv_lhs => rw [← sub_add_cancel (cfg.priceExpB h - 1) 1]
    rw [Real.rpow_add hs, Real.rpow_one, hSub]
  simp only [slotHessianDiag_apply, hSub, hrpow]
  ring

/-- Twice continuous differentiability of $x \mapsto p_h(s_{-n}^h + x) x$ on
$\{x \in \mathbb{R} \mid 0 \le x \wedge 0 < s_{-n}^h + x\}$. -/
theorem contDiffOn_slotCost_player (cfg : DsmConfig N H) (h : Fin H) (sOther : ℝ) :
    ContDiffOn ℝ 2 (fun x ↦ slotPrice cfg h (sOther + x) * x)
      {x : ℝ | 0 ≤ x ∧ 0 < sOther + x} := by
  have hAff : ContDiffOn ℝ 2 (fun x ↦ sOther + x) {x : ℝ | 0 ≤ x ∧ 0 < sOther + x} :=
    contDiffOn_const.add contDiffOn_id
  have hNe : ∀ x ∈ {x : ℝ | 0 ≤ x ∧ 0 < sOther + x}, sOther + x ≠ 0 :=
    fun _ hx ↦ ne_of_gt hx.2
  have hPow : ContDiffOn ℝ 2 (fun x ↦ (sOther + x) ^ cfg.priceExpB h)
      {x : ℝ | 0 ≤ x ∧ 0 < sOther + x} :=
    hAff.rpow_const_of_ne hNe
  have hPrice : ContDiffOn ℝ 2 (fun x ↦ slotPrice cfg h (sOther + x))
      {x : ℝ | 0 ≤ x ∧ 0 < sOther + x} := by
    simpa only [slotPrice_apply] using (contDiffOn_const.mul hPow).add contDiffOn_const
  exact hPrice.mul contDiffOn_id

/-- Strict convexity of $x \mapsto p_h(s_{-n}^h + x) x$ on
$\{x \in \mathbb{R} \mid 0 \le x \wedge 0 < s_{-n}^h + x\}$. -/
theorem strictConvexOn_slotCost_player (cfg : DsmConfig N H) (h : Fin H) (sOther : ℝ) :
    StrictConvexOn ℝ {x : ℝ | 0 ≤ x ∧ 0 < sOther + x}
      (fun x ↦ slotPrice cfg h (sOther + x) * x) := by
  set S := {x : ℝ | 0 ≤ x ∧ 0 < sOther + x}
  have hS_eq : S = Set.Ici (0 : ℝ) ∩ Set.Ioi (-sOther) := by
    ext x
    simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioi]
    exact and_congr_right fun _ ↦ ⟨fun hx ↦ by linarith, fun hx ↦ by linarith⟩
  have hS_conv : Convex ℝ S := by
    rw [hS_eq]
    exact (convex_Ici 0).inter (convex_Ioi (-sOther))
  set f := fun x ↦ slotPrice cfg h (sOther + x) * x
  set f' := fun x ↦ slotPseudogradient cfg h x (sOther + x)
  have hf_deriv : ∀ x ∈ S, HasDerivAt f (f' x) x :=
    fun x hx ↦ hasDerivAt_slotCost_player cfg h sOther x hx.2
  have hf_cont : ContinuousOn f S :=
    fun x hx ↦ (hf_deriv x hx).continuousAt.continuousWithinAt
  have hf'_deriv : ∀ x ∈ S, HasDerivAt f' (slotHessianDiag cfg h x (sOther + x)) x :=
    fun x hx ↦ hasDerivAt_slotPseudogradient_player cfg h sOther x hx.2
  have hDeriv_eq : Set.EqOn (deriv f) f' (interior S) :=
    fun x hx ↦ (hf_deriv x (interior_subset hx)).deriv
  have hf'_mono : StrictMonoOn (deriv f) (interior S) := by
    have hf'_cont : ContinuousOn f' (interior S) :=
      fun x hx ↦ (hf'_deriv x (interior_subset hx)).continuousAt.continuousWithinAt
    refine strictMonoOn_of_deriv_pos hS_conv.interior (hf'_cont.congr hDeriv_eq) fun x hx ↦ ?_
    have hxS : x ∈ S := interior_subset (interior_subset hx)
    have hEqDeriv : deriv (deriv f) x = deriv f' x :=
      (Filter.eventuallyEq_of_mem (isOpen_interior.mem_nhds (interior_subset hx))
        hDeriv_eq).deriv_eq
    rw [hEqDeriv, (hf'_deriv x hxS).deriv]
    exact pos_slotHessianDiag cfg h hxS.1 hxS.2
  exact StrictMonoOn.strictConvexOn_of_deriv hS_conv hf_cont hf'_mono

private lemma convexOn_finset_sum {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) {ι : Type*} (s : Finset ι) {g : ι → E → ℝ}
    (hg : ∀ i ∈ s, ConvexOn ℝ S (g i)) :
    ConvexOn ℝ S (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using convexOn_const (0 : ℝ) hS
  | @insert a s ha ih =>
    have hSum : (fun x ↦ ∑ i ∈ insert a s, g i x) =
        g a + fun x ↦ ∑ i ∈ s, g i x := by
      ext x
      simp only [Finset.sum_insert ha, Pi.add_apply]
    rw [hSum]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Unilateral convexity of consumer `n`'s instantaneous load bill on `individualFeasibleSet cfg n`
whenever `q ∈ jointFeasibleSet cfg`. -/
theorem convexOn_instantaneousBill_player (cfg : DsmConfig N H) {q : JointProfile N H}
    (hq : q ∈ jointFeasibleSet cfg) (n : Fin N) :
    ConvexOn ℝ (individualFeasibleSet cfg n)
      (fun yn ↦
        instantaneousBill cfg n (WithLp.toLp 2 (Function.update (WithLp.ofLp q) n yn))) := by
  have hRewrite :
      (fun yn : Profile H ↦
        instantaneousBill cfg n (WithLp.toLp 2 (Function.update (WithLp.ofLp q) n yn))) =
      fun yn ↦ ∑ h : Fin H,
        slotPrice cfg h ((∑ m ∈ Finset.univ.erase n, q m h) + yn h) * yn h := by
    ext yn
    simp only [instantaneousBill_apply, Function.update_self]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    congr 2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n), Function.update_self, add_comm]
    refine congrArg (· + yn h) (Finset.sum_congr rfl fun m hm ↦ ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
  rw [hRewrite]
  refine convexOn_finset_sum (individualFeasibleSet_convex cfg n) Finset.univ fun h _ ↦ ?_
  set sOther := ∑ m ∈ Finset.univ.erase n, q m h
  have hMaps : Set.MapsTo (fun yn : Profile H ↦ yn h) (individualFeasibleSet cfg n)
      {x : ℝ | 0 ≤ x ∧ 0 < sOther + x} := by
    intro yn hyn
    refine ⟨nonneg_apply_of_mem_individualFeasibleSet hyn h, ?_⟩
    have hqMin : ∑ m, cfg.qMin m h ≤ sOther + yn h := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n), add_comm]
      refine add_le_add (Finset.sum_le_sum fun m hm ↦ ?_)
        ((mem_individualFeasibleSet_iff.mp hyn).2 h).1
      exact ((mem_individualFeasibleSet_iff.mp (hq m)).2 h).1
    exact (cfg.pos_sum_qMin h).trans_le hqMin
  exact ((strictConvexOn_slotCost_player cfg h sOther).convexOn.comp_linearMap
    (EuclideanSpace.proj h).toLinearMap).subset hMaps (individualFeasibleSet_convex cfg n)

/-- Unilateral concavity of consumer `n`'s payoff `dsmPayoff` on `individualFeasibleSet cfg n`
whenever `q ∈ jointFeasibleSet cfg`. -/
theorem concaveOn_dsmPayoff_player (cfg : DsmConfig N H) {q : JointProfile N H}
    (hq : q ∈ jointFeasibleSet cfg) (n : Fin N) :
    ConcaveOn ℝ (individualFeasibleSet cfg n)
      (fun yn ↦ dsmPayoff cfg n (Function.update (WithLp.ofLp q) n yn)) :=
  (convexOn_instantaneousBill_player cfg hq n).neg

end PayoffConvexity

section VariationalInequalityEquivalence

variable {N H : ℕ}

/-- Fréchet differentiability of consumer `n`'s unilateral payoff at `q n` when
`q ∈ jointFeasibleSet cfg`. -/
theorem hasFDerivAt_dsmPayoff_player (cfg : DsmConfig N H) {q : JointProfile N H}
    (hq : q ∈ jointFeasibleSet cfg) (n : Fin N) :
    HasFDerivAt (fun yn : Profile H ↦ dsmPayoff cfg n (Function.update (WithLp.ofLp q) n yn))
      (- ∑ h : Fin H,
        slotPseudogradient cfg h (q n h) (aggregatedLoad q h) •
          (EuclideanSpace.proj h : Profile H →L[ℝ] ℝ)) (q n) := by
  have hRewrite : (fun yn : Profile H ↦
      dsmPayoff cfg n (Function.update (WithLp.ofLp q) n yn)) =
      fun yn ↦ - ∑ h : Fin H,
        slotPrice cfg h ((∑ m ∈ Finset.univ.erase n, q m h) + yn h) * yn h := by
    ext yn
    simp only [dsmPayoff_apply, instantaneousBill_apply, Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    congr 2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n), Function.update_self, add_comm]
    refine congrArg (· + yn h) (Finset.sum_congr rfl fun m hm ↦ ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
  rw [hRewrite]
  have hSum := HasFDerivAt.sum fun h (_ : h ∈ Finset.univ) ↦ by
    set sOther := ∑ m ∈ Finset.univ.erase n, q m h
    have hSumEq : sOther + q n h = aggregatedLoad q h := by
      rw [aggregatedLoad_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ n), add_comm]
    have hPos : 0 < sOther + q n h := by
      rw [hSumEq]
      exact pos_aggregatedLoad_of_mem_jointFeasibleSet hq h
    have h1D := hasDerivAt_slotCost_player cfg h sOther (q n h) hPos
    have hComp := h1D.comp_hasFDerivAt (q n)
      (EuclideanSpace.proj h : Profile H →L[ℝ] ℝ).hasFDerivAt
    exact hComp.congr_fderiv (by rw [hSumEq])
  have hNeg := hSum.neg
  have hFunEq : (-∑ h ∈ Finset.univ,
      (fun y ↦ slotPrice cfg h ((∑ m ∈ Finset.univ.erase n, q m h) + y) * y) ∘
        ⇑(EuclideanSpace.proj h : Profile H →L[ℝ] ℝ)) =
      fun yn : Profile H ↦ - ∑ h : Fin H,
        slotPrice cfg h ((∑ m ∈ Finset.univ.erase n, q m h) + yn h) * yn h := by
    ext yn
    simp only [Pi.neg_apply, Finset.sum_apply, Function.comp_apply]
    rfl
  rwa [hFunEq] at hNeg

/-- Differentiability of consumer `n`'s unilateral payoff at `q n` when
`q ∈ jointFeasibleSet cfg`. -/
theorem differentiableAt_dsmPayoff_player (cfg : DsmConfig N H) {q : JointProfile N H}
    (hq : q ∈ jointFeasibleSet cfg) (n : Fin N) :
    DifferentiableAt ℝ
      (fun yn : Profile H ↦ dsmPayoff cfg n (Function.update (WithLp.ofLp q) n yn)) (q n) :=
  (hasFDerivAt_dsmPayoff_player cfg hq n).differentiableAt

/-- Identification of consumer `n`'s Riesz payoff gradient with `-playerPseudogradient`. -/
theorem gradient_dsmPayoff_player_eq_neg_playerPseudogradient (cfg : DsmConfig N H)
    {q : JointProfile N H} (hq : q ∈ jointFeasibleSet cfg) (n : Fin N) :
    gradient (fun yn : Profile H ↦ dsmPayoff cfg n (Function.update (WithLp.ofLp q) n yn)) (q n) =
      -playerPseudogradient cfg (q n) (aggregatedLoad q) := by
  have hfd := hasFDerivAt_dsmPayoff_player cfg hq n
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, hfd.fderiv, FunLike.coe_neg, Pi.neg_apply,
    FunLike.coe_sum, Finset.sum_apply, PiLp.inner_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    RCLike.inner_apply, conj_trivial, PiLp.neg_apply, playerPseudogradient_apply]
  change -(slotPseudogradient cfg h (q n h) (aggregatedLoad q h) * v h) =
    v h * -slotPseudogradient cfg h (q n h) (aggregatedLoad q h)
  ring

/-- Agreement between `gamePseudogradient cfg` and `GameTheory.weightedNegPseudogradient` with
unit weights on `jointFeasibleSet cfg`. -/
theorem gamePseudogradient_eq_weightedNegPseudogradient (cfg : DsmConfig N H)
    {q : JointProfile N H} (hq : q ∈ jointFeasibleSet cfg) :
    gamePseudogradient cfg q =
      GameTheory.weightedNegPseudogradient (fun _ : Fin N ↦ (1 : ℝ)) (dsmPayoff cfg) q := by
  ext n h
  simp only [gamePseudogradient_apply, GameTheory.weightedNegPseudogradient_apply,
    gradient_dsmPayoff_player_eq_neg_playerPseudogradient cfg hq n, neg_smul, one_smul, neg_neg]

/-- Equivalence between pure Nash equilibria of the DSM aggregative game and solutions of
$\mathrm{VI}(\mathcal{Q}, \mathbf{F})$ (`lemma:eq_game_VI`). -/
theorem isDsmNashEquilibrium_iff_isVariationalInequalitySol (cfg : DsmConfig N H)
    (qStar : JointProfile N H) :
    IsDsmNashEquilibrium cfg qStar ↔
      GameTheory.IsVariationalInequalitySol (jointFeasibleSet cfg)
        (gamePseudogradient cfg) qStar := by
  rw [isDsmNashEquilibrium_def, jointFeasibleSet_def]
  have hRosen := GameTheory.isNashEquilibriumOn_iff_isVariationalInequalitySol_pseudogradient
    (S := individualFeasibleSet cfg) (r := fun _ : Fin N ↦ (1 : ℝ)) (u := dsmPayoff cfg)
    (fun _ ↦ zero_lt_one)
    (fun n x hx ↦ by
      have hx' : WithLp.toLp 2 x ∈ jointFeasibleSet cfg := fun m ↦ hx m (Set.mem_univ m)
      simpa using concaveOn_dsmPayoff_player cfg hx' n)
    (fun n x hx ↦ by
      have hx' : WithLp.toLp 2 x ∈ jointFeasibleSet cfg := fun m ↦ hx m (Set.mem_univ m)
      simpa using differentiableAt_dsmPayoff_player cfg hx' n)
    (x := qStar)
  rw [hRosen, GameTheory.isVariationalInequalitySol_iff, GameTheory.isVariationalInequalitySol_iff]
  refine and_congr_right fun hqStar ↦ ?_
  rw [gamePseudogradient_eq_weightedNegPseudogradient cfg hqStar]

end VariationalInequalityEquivalence

section MonotonicityLipschitzAndUniqueness

variable {N H : ℕ}

/-- Transposed Jacobian matrix
$\mathbf{G}_h(\mathbf{l}^h) = \nabla_{\mathbf{l}^h}\mathbf{g}_h(\mathbf{l}^h)$ of the slot-`h`
pseudogradient mapping (`appendix_B.tex` eq. `(16)`). -/
def slotJacobianTranspose (cfg : DsmConfig N H) (h : Fin H) (l : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun n m ↦
    let qSigmaH := ∑ k, l k
    let sigmaH := cfg.priceCoeffA h * cfg.priceExpB h * qSigmaH ^ (cfg.priceExpB h - 2)
    if n = m then
      sigmaH * (2 * qSigmaH + (cfg.priceExpB h - 1) * l n)
    else
      sigmaH * (qSigmaH + (cfg.priceExpB h - 1) * l n)

/-- Definitional unfolding of `slotJacobianTranspose`. -/
theorem slotJacobianTranspose_def (cfg : DsmConfig N H) (h : Fin H) (l : Fin N → ℝ) :
    slotJacobianTranspose cfg h l = Matrix.of fun n m ↦
      let qSigmaH := ∑ k, l k
      let sigmaH := cfg.priceCoeffA h * cfg.priceExpB h * qSigmaH ^ (cfg.priceExpB h - 2)
      if n = m then
        sigmaH * (2 * qSigmaH + (cfg.priceExpB h - 1) * l n)
      else
        sigmaH * (qSigmaH + (cfg.priceExpB h - 1) * l n) :=
  rfl

/-- Entry evaluation of `slotJacobianTranspose`. -/
@[simp, grind =]
theorem slotJacobianTranspose_apply (cfg : DsmConfig N H) (h : Fin H) (l : Fin N → ℝ)
    (n m : Fin N) :
    slotJacobianTranspose cfg h l n m =
      if n = m then
        (cfg.priceCoeffA h * cfg.priceExpB h * (∑ k, l k) ^ (cfg.priceExpB h - 2)) *
          (2 * (∑ k, l k) + (cfg.priceExpB h - 1) * l n)
      else
        (cfg.priceCoeffA h * cfg.priceExpB h * (∑ k, l k) ^ (cfg.priceExpB h - 2)) *
          ((∑ k, l k) + (cfg.priceExpB h - 1) * l n) :=
  rfl

/-- Auxiliary vector $\mathbf{z}^h = q_\Sigma^h \mathbf{1} + (b_h - 1)\mathbf{l}^h$ used in the
symmetrized Jacobian decomposition (`appendix_B.tex` eq. `(17)`). -/
def slotAuxVector (cfg : DsmConfig N H) (h : Fin H) (l : Fin N → ℝ) : Fin N → ℝ :=
  fun n ↦ (∑ k, l k) + (cfg.priceExpB h - 1) * l n

/-- Definitional unfolding of `slotAuxVector`. -/
theorem slotAuxVector_def (cfg : DsmConfig N H) (h : Fin H) (l : Fin N → ℝ) :
    slotAuxVector cfg h l = fun n ↦ (∑ k, l k) + (cfg.priceExpB h - 1) * l n :=
  rfl

/-- Coordinate evaluation of `slotAuxVector`. -/
@[simp, grind =]
theorem slotAuxVector_apply (cfg : DsmConfig N H) (h : Fin H) (l : Fin N → ℝ) (n : Fin N) :
    slotAuxVector cfg h l n = (∑ k, l k) + (cfg.priceExpB h - 1) * l n :=
  rfl

/-- Euclidean norm-square upper bound $(\mathbf{z}^h)^T \mathbf{z}^h \le (N - 1 + b_h^2)
(q_\Sigma^h)^2$ for nonnegative slot loads (`appendix_B.tex` eq. `(20)`). -/
theorem slotAuxVector_dotProduct_self_le (cfg : DsmConfig N H) (h : Fin H) {l : Fin N → ℝ}
    (hl : ∀ n, 0 ≤ l n) :
    ∑ n, (slotAuxVector cfg h l n) ^ 2 ≤ (N - 1 + (cfg.priceExpB h) ^ 2) * (∑ n, l n) ^ 2 := by
  set S := ∑ n, l n
  set b := cfg.priceExpB h
  have hSumSq : ∑ n, (l n) ^ 2 ≤ S ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    have hDiag : ∑ n : Fin N, (l n) ^ 2 =
        ∑ n : Fin N, ∑ m : Fin N, if n = m then l n * l m else 0 := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.sum_ite_eq Finset.univ n,
        ite_eq_left_iff.mpr fun hn ↦ absurd (Finset.mem_univ n) hn, sq]
    rw [hDiag]
    refine Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun m _ ↦ ?_
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hl n) (hl m)
  have hExpand : ∑ n, (slotAuxVector cfg h l n) ^ 2 =
      ((N : ℝ) + 2 * (b - 1)) * S ^ 2 + (b - 1) ^ 2 * ∑ n, (l n) ^ 2 := by
    have hTerm : ∀ n : Fin N, (slotAuxVector cfg h l n) ^ 2 =
        S ^ 2 + 2 * (b - 1) * S * l n + (b - 1) ^ 2 * (l n) ^ 2 := fun n ↦ by
      simp only [slotAuxVector_apply]
      ring
    simp_rw [hTerm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    change (N : ℝ) * S ^ 2 + 2 * (b - 1) * S * S + (b - 1) ^ 2 * ∑ n, (l n) ^ 2 = _
    ring
  rw [hExpand]
  have hB1Sq : 0 ≤ (b - 1) ^ 2 := sq_nonneg _
  nlinarith

/-- Spectral gap parameter $\kappa_h = (N + 1 + b) - \sqrt{N(N - 1 + b^2)}$
(`appendix_B.tex` eq. `(21)`). -/
def slotEigenGap (N : ℕ) (b : ℝ) : ℝ :=
  (N + 1 + b) - Real.sqrt (N * (N - 1 + b ^ 2))

/-- Definitional unfolding of `slotEigenGap`. -/
theorem slotEigenGap_def (N : ℕ) (b : ℝ) :
    slotEigenGap N b = (N + 1 + b) - Real.sqrt (N * (N - 1 + b ^ 2)) :=
  rfl

/-- Strict positivity of `slotEigenGap N b` whenever $2 \le N$, $1 \le b$, and
$b < 3 + 4 / (N - 1)$ (`appendix_B.tex` eq. `(22)`). -/
theorem pos_slotEigenGap {N : ℕ} {b : ℝ} (hN : 2 ≤ N) (hb1 : 1 ≤ b)
    (hb2 : b < 3 + 4 / ((N : ℝ) - 1)) :
    0 < slotEigenGap N b := by
  rw [slotEigenGap_def, sub_pos]
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hNm1 : 0 < (N : ℝ) - 1 := by linarith
  have hRad : 0 ≤ (N : ℝ) * ((N : ℝ) - 1 + b ^ 2) := by
    have : 0 ≤ b ^ 2 := sq_nonneg b
    positivity
  have hRHS : 0 ≤ (N : ℝ) + 1 + b := by linarith
  rw [Real.sqrt_lt' (by linarith)]
  have hMul : ((N : ℝ) - 1) * b < 3 * (N : ℝ) + 1 := by
    have h1 := mul_lt_mul_of_pos_left hb2 hNm1
    have h2 : ((N : ℝ) - 1) * (3 + 4 / ((N : ℝ) - 1)) = 3 * (N : ℝ) + 1 := by
      field_simp [ne_of_gt hNm1]
      ring
    linarith
  have hId : ((N : ℝ) + 1 + b) ^ 2 - (N : ℝ) * ((N : ℝ) - 1 + b ^ 2) =
      (1 + b) * ((3 * (N : ℝ) + 1) - ((N : ℝ) - 1) * b) := by ring
  have hProd : 0 < (1 + b) * ((3 * (N : ℝ) + 1) - ((N : ℝ) - 1) * b) :=
    mul_pos (by linarith) (by linarith)
  linarith

/-- Uniform quadratic-form lower bound for `slotJacobianTranspose` (`appendix_B.tex`
eq. `(17)`–`(21)`). -/
theorem quadForm_slotJacobianTranspose_ge (cfg : DsmConfig N H) (h : Fin H)
    (hN : 2 ≤ N) (hb : cfg.priceExpB h < 3 + 4 / ((N : ℝ) - 1))
    {l : Fin N → ℝ} (hl : ∀ n, 0 ≤ l n) (hlSum : 0 < ∑ n, l n) (v : Fin N → ℝ) :
    ∑ n, ∑ m, v n * slotJacobianTranspose cfg h l n m * v m ≥
      (1 / 2) * (cfg.priceCoeffA h * cfg.priceExpB h * (∑ n, l n) ^ (cfg.priceExpB h - 2)) *
        min (slotEigenGap N (cfg.priceExpB h) * ∑ n, l n) (2 * ∑ n, l n) * ∑ n, v n ^ 2 := by
  set S := ∑ n, l n
  set b := cfg.priceExpB h
  set σ := cfg.priceCoeffA h * b * S ^ (b - 2)
  set z := slotAuxVector cfg h l
  set V₁ := ∑ n, v n
  set V₂ := ∑ n, v n ^ 2
  set Z₁ := ∑ n, z n
  set Z₂ := ∑ n, z n ^ 2
  set W := ∑ n, z n * v n
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
    linarith
  have hb1 : 1 ≤ b := cfg.one_le_priceExpB h
  have _ := pos_slotEigenGap hN hb1 hb
  have hσ_pos : 0 < σ :=
    mul_pos (mul_pos (cfg.pos_priceCoeffA h) (lt_of_lt_of_le zero_lt_one hb1))
      (Real.rpow_pos_of_pos hlSum _)
  have hQuadEq : ∑ n, ∑ m, v n * slotJacobianTranspose cfg h l n m * v m =
      σ * (W * V₁ + S * V₂) := by
    have hEntry : ∀ n m : Fin N, v n * slotJacobianTranspose cfg h l n m * v m =
        σ * (z n * v n * v m + (if n = m then S * v n ^ 2 else 0)) := by
      intro n m
      simp only [slotJacobianTranspose_apply, z, slotAuxVector_apply]
      split_ifs with hnm
      · subst hnm
        change v n * (σ * (2 * S + (b - 1) * l n)) * v n =
          σ * ((S + (b - 1) * l n) * v n * v n + S * v n ^ 2)
        ring
      · change v n * (σ * (S + (b - 1) * l n)) * v m =
          σ * ((S + (b - 1) * l n) * v n * v m + 0)
        ring
    simp_rw [hEntry, ← Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    have hFirst : (∑ n : Fin N, ∑ m : Fin N, z n * v n * v m) = W * V₁ := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
    have hSecond : (∑ n : Fin N, ∑ m : Fin N, if n = m then S * v n ^ 2 else 0) = S * V₂ := by
      have hInner : ∀ n : Fin N, (∑ m : Fin N, if n = m then S * v n ^ 2 else 0) = S * v n ^ 2 :=
        fun n ↦ by
          rw [Finset.sum_ite_eq Finset.univ n,
            ite_eq_left_iff.mpr fun hn ↦ absurd (Finset.mem_univ n) hn]
      simp_rw [hInner]
      exact (Finset.mul_sum Finset.univ (fun n ↦ v n ^ 2) S).symm
    rw [hFirst, hSecond]
  have hZ₁_eq : Z₁ = ((N : ℝ) - 1 + b) * S := by
    simp only [Z₁, z, slotAuxVector_apply, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    change (N : ℝ) * S + (b - 1) * S = ((N : ℝ) - 1 + b) * S
    ring
  have hZ₁_pos : 0 < Z₁ := by
    rw [hZ₁_eq]
    exact mul_pos (by linarith) hlSum
  have hCS_Z : Z₁ ^ 2 ≤ (N : ℝ) * Z₂ := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N)) z (fun _ ↦ (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hcs
    change Z₁ ^ 2 ≤ Z₂ * (N : ℝ) at hcs
    linarith
  have hZ₂_pos : 0 < Z₂ := by
    nlinarith [sq_pos_of_pos hZ₁_pos]
  have hNZ₂_pos : 0 < (N : ℝ) * Z₂ := mul_pos hN_pos hZ₂_pos
  have hV₂_nonneg : 0 ≤ V₂ := Finset.sum_nonneg fun n _ ↦ sq_nonneg (v n)
  have hProj_nonneg : 0 ≤ (N : ℝ) * W ^ 2 - 2 * Z₁ * W * V₁ + Z₂ * V₁ ^ 2 := by
    have hId : (N : ℝ) * ((N : ℝ) * W ^ 2 - 2 * Z₁ * W * V₁ + Z₂ * V₁ ^ 2) =
        ((N : ℝ) * W - Z₁ * V₁) ^ 2 + ((N : ℝ) * Z₂ - Z₁ ^ 2) * V₁ ^ 2 := by ring
    have hRhs : 0 ≤ ((N : ℝ) * W - Z₁ * V₁) ^ 2 + ((N : ℝ) * Z₂ - Z₁ ^ 2) * V₁ ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hCS_Z) (sq_nonneg _))
    nlinarith
  have hProj_le : (N : ℝ) * W ^ 2 - 2 * Z₁ * W * V₁ + Z₂ * V₁ ^ 2 ≤
      ((N : ℝ) * Z₂ - Z₁ ^ 2) * V₂ := by
    let p : Fin N → ℝ := fun n ↦ ((N : ℝ) * W - Z₁ * V₁) * z n + (Z₂ * V₁ - Z₁ * W)
    have hpv : ∑ n, p n * v n = (N : ℝ) * W ^ 2 - 2 * Z₁ * W * V₁ + Z₂ * V₁ ^ 2 := by
      have : ∀ n, p n * v n = ((N : ℝ) * W - Z₁ * V₁) * (z n * v n) + (Z₂ * V₁ - Z₁ * W) * v n :=
        fun n ↦ by dsimp [p]; ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
      change ((N : ℝ) * W - Z₁ * V₁) * W + (Z₂ * V₁ - Z₁ * W) * V₁ = _
      ring
    have hpp : ∑ n, p n ^ 2 =
        ((N : ℝ) * Z₂ - Z₁ ^ 2) * ((N : ℝ) * W ^ 2 - 2 * Z₁ * W * V₁ + Z₂ * V₁ ^ 2) := by
      have : ∀ n, p n ^ 2 = ((N : ℝ) * W - Z₁ * V₁) ^ 2 * z n ^ 2 +
          2 * ((N : ℝ) * W - Z₁ * V₁) * (Z₂ * V₁ - Z₁ * W) * z n + (Z₂ * V₁ - Z₁ * W) ^ 2 :=
        fun n ↦ by dsimp [p]; ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change ((N : ℝ) * W - Z₁ * V₁) ^ 2 * Z₂ +
        2 * ((N : ℝ) * W - Z₁ * V₁) * (Z₂ * V₁ - Z₁ * W) * Z₁ +
        (N : ℝ) * (Z₂ * V₁ - Z₁ * W) ^ 2 = _
      ring
    have hcs_pv := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N)) p v
    rw [hpv, hpp] at hcs_pv
    rcases eq_or_lt_of_le hProj_nonneg with hZero | hPos
    · rw [← hZero]
      exact mul_nonneg (sub_nonneg.mpr hCS_Z) hV₂_nonneg
    · exact le_of_mul_le_mul_right (by linarith [hcs_pv]) hPos
  have hSqPlus : 0 ≤ (N : ℝ) * W ^ 2 + 2 * Real.sqrt ((N : ℝ) * Z₂) * W * V₁ + Z₂ * V₁ ^ 2 := by
    have hId : (Real.sqrt (N : ℝ) * W + Real.sqrt Z₂ * V₁) ^ 2 =
        (N : ℝ) * W ^ 2 + 2 * Real.sqrt ((N : ℝ) * Z₂) * W * V₁ + Z₂ * V₁ ^ 2 := by
      rw [Real.sqrt_mul hN_pos.le]
      calc (Real.sqrt (N : ℝ) * W + Real.sqrt Z₂ * V₁) ^ 2
          = (Real.sqrt (N : ℝ)) ^ 2 * W ^ 2 +
              2 * (Real.sqrt (N : ℝ) * Real.sqrt Z₂) * W * V₁ +
              (Real.sqrt Z₂) ^ 2 * V₁ ^ 2 := by ring
        _ = (N : ℝ) * W ^ 2 + 2 * (Real.sqrt (N : ℝ) * Real.sqrt Z₂) * W * V₁ +
              Z₂ * V₁ ^ 2 := by
            rw [Real.sq_sqrt hN_pos.le, Real.sq_sqrt hZ₂_pos.le]
    rw [← hId]
    exact sq_nonneg _
  have hFactor :
      ((N : ℝ) * Z₂ - Z₁ ^ 2) * V₂ + 2 * (Z₁ + Real.sqrt ((N : ℝ) * Z₂)) * W * V₁ =
      (Real.sqrt ((N : ℝ) * Z₂) + Z₁) *
        ((Real.sqrt ((N : ℝ) * Z₂) - Z₁) * V₂ + 2 * W * V₁) := by
    have hSq : (Real.sqrt ((N : ℝ) * Z₂)) ^ 2 = (N : ℝ) * Z₂ := Real.sq_sqrt hNZ₂_pos.le
    calc ((N : ℝ) * Z₂ - Z₁ ^ 2) * V₂ + 2 * (Z₁ + Real.sqrt ((N : ℝ) * Z₂)) * W * V₁
        = ((Real.sqrt ((N : ℝ) * Z₂)) ^ 2 - Z₁ ^ 2) * V₂ +
            2 * (Z₁ + Real.sqrt ((N : ℝ) * Z₂)) * W * V₁ := by rw [hSq]
      _ = (Real.sqrt ((N : ℝ) * Z₂) + Z₁) *
            ((Real.sqrt ((N : ℝ) * Z₂) - Z₁) * V₂ + 2 * W * V₁) := by ring
  have hSumPos : 0 < Real.sqrt ((N : ℝ) * Z₂) + Z₁ :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hZ₁_pos
  have hLower2WV : (Z₁ - Real.sqrt ((N : ℝ) * Z₂)) * V₂ ≤ 2 * W * V₁ := by
    have hProdNonneg : 0 ≤ (Real.sqrt ((N : ℝ) * Z₂) + Z₁) *
        ((Real.sqrt ((N : ℝ) * Z₂) - Z₁) * V₂ + 2 * W * V₁) := by
      linarith
    have hDiv := nonneg_of_mul_nonneg_right hProdNonneg hSumPos
    linarith
  have hZ₂_bound : Z₂ ≤ ((N : ℝ) - 1 + b ^ 2) * S ^ 2 :=
    slotAuxVector_dotProduct_self_le cfg h hl
  have hSqrt_bound :
      Real.sqrt ((N : ℝ) * Z₂) ≤ Real.sqrt ((N : ℝ) * ((N : ℝ) - 1 + b ^ 2)) * S := by
    calc Real.sqrt ((N : ℝ) * Z₂)
        ≤ Real.sqrt ((N : ℝ) * (((N : ℝ) - 1 + b ^ 2) * S ^ 2)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hZ₂_bound hN_pos.le)
      _ = Real.sqrt ((N : ℝ) * ((N : ℝ) - 1 + b ^ 2) * S ^ 2) := by ring_nf
      _ = Real.sqrt ((N : ℝ) * ((N : ℝ) - 1 + b ^ 2)) * Real.sqrt (S ^ 2) :=
          Real.sqrt_mul (mul_nonneg hN_pos.le (by nlinarith)) (S ^ 2)
      _ = Real.sqrt ((N : ℝ) * ((N : ℝ) - 1 + b ^ 2)) * S := by
          rw [Real.sqrt_sq hlSum.le]
  have hGapBound : slotEigenGap N b * S * V₂ ≤ 2 * W * V₁ + 2 * S * V₂ := by
    have hGapId : slotEigenGap N b * S =
        Z₁ + 2 * S - Real.sqrt ((N : ℝ) * ((N : ℝ) - 1 + b ^ 2)) * S := by
      rw [slotEigenGap_def, hZ₁_eq]
      ring
    rw [hGapId]
    nlinarith
  have hMinLe : min (slotEigenGap N b * S) (2 * S) * V₂ ≤ 2 * W * V₁ + 2 * S * V₂ :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hV₂_nonneg).trans hGapBound
  rw [ge_iff_le, hQuadEq]
  nlinarith

private lemma hasDerivAt_slotPseudogradient_segment (cfg : DsmConfig N H) (h : Fin H)
    {x y : JointProfile N H} {t : ℝ} (ht : 0 < ∑ m, ((1 - t) * y m h + t * x m h)) :
    HasDerivAt
      (fun r ↦ ∑ n,
        slotPseudogradient cfg h ((1 - r) * y n h + r * x n h)
          (∑ m, ((1 - r) * y m h + r * x m h)) * (x n h - y n h))
      (∑ n, ∑ m, (x n h - y n h) *
        slotJacobianTranspose cfg h (fun k ↦ (1 - t) * y k h + t * x k h) n m * (x m h - y m h))
      t := by
  set b := cfg.priceExpB h
  set l : ℝ → Fin N → ℝ := fun r k ↦ (1 - r) * y k h + r * x k h
  set s : ℝ → ℝ := fun r ↦ ∑ m, l r m
  have hl_deriv : ∀ n, HasDerivAt (fun r ↦ l r n) (x n h - y n h) t := by
    intro n
    have h1 : HasDerivAt (fun r : ℝ ↦ (1 - r) * y n h + r * x n h)
        ((-1) * y n h + 1 * x n h) t :=
      (((hasDerivAt_id' t).const_sub 1).mul_const (y n h)).add
        ((hasDerivAt_id' t).mul_const (x n h))
    convert h1 using 1
    ring
  have hs_deriv : HasDerivAt s (∑ m, (x m h - y m h)) t := by
    have hSum := HasDerivAt.sum fun m (_ : m ∈ Finset.univ) ↦ hl_deriv m
    have hEq : (∑ m ∈ Finset.univ, fun r ↦ l r m) = s := by
      ext r
      exact Finset.sum_apply r Finset.univ _
    rwa [hEq] at hSum
  have hsNe : s t ≠ 0 := ne_of_gt ht
  have hPow : HasDerivAt (fun r ↦ (s r) ^ (b - 1))
      ((b - 1) * (s t) ^ (b - 1 - 1) * ∑ m, (x m h - y m h)) t :=
    (Real.hasDerivAt_rpow_const (Or.inl hsNe)).comp t hs_deriv
  have hOuter := HasDerivAt.sum fun n (_ : n ∈ Finset.univ) ↦ by
    have hLin : HasDerivAt (fun r ↦ b * l r n + s r)
        (b * (x n h - y n h) + ∑ m, (x m h - y m h)) t :=
      ((hl_deriv n).const_mul b).add hs_deriv
    exact (((hPow.const_mul (cfg.priceCoeffA h)).mul hLin).add_const (cfg.priceBaseC h)).mul_const
      (x n h - y n h)
  have hOuterFun : (∑ n ∈ Finset.univ, fun r ↦
      (((fun y ↦ cfg.priceCoeffA h * s y ^ (b - 1)) * fun r ↦ b * l r n + s r) r +
        cfg.priceBaseC h) * (x n h - y n h)) =
      fun r ↦ ∑ n,
        slotPseudogradient cfg h ((1 - r) * y n h + r * x n h)
          (∑ m, ((1 - r) * y m h + r * x m h)) * (x n h - y n h) := by
    ext r
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [Pi.mul_apply, slotPseudogradient_apply, l, s, b]
  rw [hOuterFun] at hOuter
  refine hOuter.congr_deriv ?_
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hSub : b - 1 - 1 = b - 2 := by ring
  have hrpow : (s t) ^ (b - 1) = (s t) ^ (b - 2) * s t := by
    conv_lhs => rw [← sub_add_cancel (b - 1) 1]
    rw [Real.rpow_add ht, Real.rpow_one, hSub]
  have hRow : (cfg.priceCoeffA h * ((b - 1) * (s t) ^ (b - 1 - 1) * ∑ m, (x m h - y m h)) *
        (b * l t n + s t) +
      cfg.priceCoeffA h * (s t) ^ (b - 1) * (b * (x n h - y n h) + ∑ m, (x m h - y m h))) =
      ∑ m, slotJacobianTranspose cfg h (l t) n m * (x m h - y m h) := by
    have hEntry : ∀ m : Fin N,
        slotJacobianTranspose cfg h (l t) n m * (x m h - y m h) =
          (cfg.priceCoeffA h * b * (s t) ^ (b - 2)) *
            ((s t + (b - 1) * l t n) * (x m h - y m h) +
              if n = m then s t * (x n h - y n h) else 0) := by
      intro m
      simp only [slotJacobianTranspose_apply]
      split_ifs with hnm
      · subst hnm
        change (cfg.priceCoeffA h * b * (s t) ^ (b - 2)) * (2 * s t + (b - 1) * l t n) *
            (x n h - y n h) =
          (cfg.priceCoeffA h * b * (s t) ^ (b - 2)) *
            ((s t + (b - 1) * l t n) * (x n h - y n h) + s t * (x n h - y n h))
        ring
      · change (cfg.priceCoeffA h * b * (s t) ^ (b - 2)) * (s t + (b - 1) * l t n) *
            (x m h - y m h) =
          (cfg.priceCoeffA h * b * (s t) ^ (b - 2)) *
            ((s t + (b - 1) * l t n) * (x m h - y m h) + 0)
        ring
    simp_rw [hEntry, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq Finset.univ n,
      ite_eq_left_iff.mpr fun hn ↦ absurd (Finset.mem_univ n) hn]
    rw [hSub, hrpow]
    ring
  rw [hRow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp only [l]
  ring

/-- Existence of a positive strong monotonicity modulus for `gamePseudogradient cfg` on
`jointFeasibleSet cfg` whenever $2 \le N$ and $b_h < 3 + 4 / (N - 1)$ (`appendix_B.tex`). -/
theorem exists_strongMonotoneConst_gamePseudogradient (cfg : DsmConfig N H)
    (hN : 2 ≤ N) (hb : ∀ h, cfg.priceExpB h < 3 + 4 / ((N : ℝ) - 1)) :
    ∃ μ > 0, GameTheory.IsStronglyMonotoneOperatorOn (jointFeasibleSet cfg) μ
      (gamePseudogradient cfg) := by
  let sMin : Fin H → ℝ := fun h ↦ ∑ n, cfg.qMin n h
  let sMax : Fin H → ℝ := fun h ↦ ∑ n, cfg.qMax n h
  have hsMin_pos : ∀ h, 0 < sMin h := fun h ↦ cfg.pos_sum_qMin h
  have hsMax_pos : ∀ h, 0 < sMax h := fun h ↦
    (hsMin_pos h).trans_le (Finset.sum_le_sum fun n _ ↦ cfg.qMin_le_qMax n h)
  let μSlot : Fin H → ℝ := fun h ↦
    (1 / 2) * (cfg.priceCoeffA h * cfg.priceExpB h *
        min ((sMin h) ^ (cfg.priceExpB h - 2)) ((sMax h) ^ (cfg.priceExpB h - 2))) *
      (min (slotEigenGap N (cfg.priceExpB h)) 2 * sMin h)
  have hμSlot_pos : ∀ h, 0 < μSlot h := by
    intro h
    have hb1 : 1 ≤ cfg.priceExpB h := cfg.one_le_priceExpB h
    have hPowMin : 0 < min ((sMin h) ^ (cfg.priceExpB h - 2)) ((sMax h) ^ (cfg.priceExpB h - 2)) :=
      lt_min (Real.rpow_pos_of_pos (hsMin_pos h) _) (Real.rpow_pos_of_pos (hsMax_pos h) _)
    have hGapPos : 0 < slotEigenGap N (cfg.priceExpB h) := pos_slotEigenGap hN hb1 (hb h)
    exact mul_pos (mul_pos (by norm_num) (mul_pos (mul_pos (cfg.pos_priceCoeffA h)
      (lt_of_lt_of_le zero_lt_one hb1)) hPowMin))
      (mul_pos (lt_min hGapPos zero_lt_two) (hsMin_pos h))
  let μ : ℝ := if hH : 0 < H then
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hH⟩⟩) μSlot else 1
  have hμ_pos : 0 < μ := by
    dsimp only [μ]
    split_ifs with hH
    · rw [Finset.lt_inf'_iff]
      exact fun h _ ↦ hμSlot_pos h
    · exact zero_lt_one
  refine ⟨μ, hμ_pos, ?_⟩
  rw [GameTheory.isStronglyMonotoneOperatorOn_iff]
  intro x hx y hy
  let γ : ℝ → JointProfile N H := fun t ↦ (1 - t) • y + t • x
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ jointFeasibleSet cfg := fun t ht ↦
    jointFeasibleSet_convex cfg hy hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_coord : ∀ (t : ℝ) (n : Fin N) (h : Fin H), γ t n h = (1 - t) * y n h + t * x n h :=
    fun t n h ↦ by simp only [γ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  let φ : ℝ → ℝ := fun t ↦ inner ℝ (gamePseudogradient cfg (γ t)) (x - y)
  let φ' : ℝ → ℝ := fun t ↦ ∑ h : Fin H, ∑ n : Fin N, ∑ m : Fin N,
    (x n h - y n h) * slotJacobianTranspose cfg h (fun k ↦ γ t k h) n m * (x m h - y m h)
  have hφ_eq : ∀ t : ℝ, φ t = ∑ h : Fin H, ∑ n : Fin N,
      slotPseudogradient cfg h ((1 - t) * y n h + t * x n h)
        (∑ m, ((1 - t) * y m h + t * x m h)) * (x n h - y n h) := by
    intro t
    simp only [φ, PiLp.inner_apply, gamePseudogradient_apply, playerPseudogradient_apply,
      aggregatedLoad_apply, PiLp.sub_apply, hγ_coord, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [Finset.sum_comm]
  have hSum_bounds : ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (h : Fin H),
      sMin h ≤ ∑ m, ((1 - t) * y m h + t * x m h) ∧
        ∑ m, ((1 - t) * y m h + t * x m h) ≤ sMax h := by
    intro t ht h
    have hqt := hγ_mem t ht
    have hEq : (∑ m, ((1 - t) * y m h + t * x m h)) = ∑ m, γ t m h := by
      simp_rw [hγ_coord]
    rw [hEq]
    exact ⟨Finset.sum_le_sum fun m _ ↦ ((mem_individualFeasibleSet_iff.mp (hqt m)).2 h).1,
      Finset.sum_le_sum fun m _ ↦ ((mem_individualFeasibleSet_iff.mp (hqt m)).2 h).2⟩
  have hDeriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have h1 := HasDerivAt.sum fun h (_ : h ∈ Finset.univ) ↦ by
      have hsPos : 0 < ∑ m, ((1 - t) * y m h + t * x m h) :=
        (hsMin_pos h).trans_le (hSum_bounds t ht h).1
      simpa only [hγ_coord] using hasDerivAt_slotPseudogradient_segment cfg h hsPos
    have h1Fun : (∑ h ∈ Finset.univ, fun r ↦ ∑ n,
        slotPseudogradient cfg h ((1 - r) * y n h + r * x n h)
          (∑ m, ((1 - r) * y m h + r * x m h)) * (x n h - y n h)) = φ := by
      ext r
      rw [Finset.sum_apply, hφ_eq]
    rw [h1Fun] at h1
    exact h1
  have hCont : ContinuousOn φ' (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    refine continuousOn_finset_sum' Finset.univ fun h _ ↦
      continuousOn_finset_sum' Finset.univ fun n _ ↦
        continuousOn_finset_sum' Finset.univ fun m _ ↦ ?_
    refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const ?_) continuousOn_const
    have hSumCont : ContinuousOn (fun t : ℝ ↦ ∑ k, γ t k h) (Set.Icc 0 1) :=
      continuousOn_finset_sum' Finset.univ fun k _ ↦ by
        simp_rw [hγ_coord]
        exact ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add
          (continuousOn_id.mul continuousOn_const)
    have hSumNe : ∀ t ∈ Set.Icc (0 : ℝ) 1, (∑ k, γ t k h) ≠ 0 := by
      intro t ht
      have hPos : 0 < ∑ k, γ t k h := by
        simp_rw [hγ_coord]
        exact (hsMin_pos h).trans_le (hSum_bounds t ht h).1
      exact ne_of_gt hPos
    have hPowCont : ContinuousOn (fun t : ℝ ↦ (∑ k, γ t k h) ^ (cfg.priceExpB h - 2))
        (Set.Icc 0 1) :=
      hSumCont.rpow_const fun t ht ↦ Or.inl (hSumNe t ht)
    have hCoeffCont : ContinuousOn
        (fun t : ℝ ↦ cfg.priceCoeffA h * cfg.priceExpB h *
          (∑ k, γ t k h) ^ (cfg.priceExpB h - 2)) (Set.Icc 0 1) :=
      continuousOn_const.mul hPowCont
    have hlCont : ContinuousOn (fun t : ℝ ↦ γ t n h) (Set.Icc 0 1) := by
      simp_rw [hγ_coord]
      exact ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add
        (continuousOn_id.mul continuousOn_const)
    have hEntryEq : (fun t : ℝ ↦ slotJacobianTranspose cfg h (fun k ↦ γ t k h) n m) =
        fun t ↦ if n = m then
          (cfg.priceCoeffA h * cfg.priceExpB h * (∑ k, γ t k h) ^ (cfg.priceExpB h - 2)) *
            (2 * (∑ k, γ t k h) + (cfg.priceExpB h - 1) * γ t n h)
        else
          (cfg.priceCoeffA h * cfg.priceExpB h * (∑ k, γ t k h) ^ (cfg.priceExpB h - 2)) *
            ((∑ k, γ t k h) + (cfg.priceExpB h - 1) * γ t n h) := by
      ext t
      exact slotJacobianTranspose_apply cfg h (fun k ↦ γ t k h) n m
    rw [hEntryEq]
    split_ifs
    · exact hCoeffCont.mul ((continuousOn_const.mul hSumCont).add
        (continuousOn_const.mul hlCont))
    · exact hCoeffCont.mul (hSumCont.add (continuousOn_const.mul hlCont))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hCont.intervalIntegrable
  have hDiffEq : inner ℝ (gamePseudogradient cfg x - gamePseudogradient cfg y) (x - y) =
      φ 1 - φ 0 := by
    have hγ1 : γ 1 = x := by simp [γ]
    have hγ0 : γ 0 = y := by simp [γ]
    simp only [φ, hγ1, hγ0, inner_sub_left]
  have hPointwise : ∀ t ∈ Set.Icc (0 : ℝ) 1, μ * ‖x - y‖ ^ 2 ≤ φ' t := by
    intro t ht
    have hqt := hγ_mem t ht
    have hSlotGe : ∀ h : Fin H,
        μSlot h * ∑ n : Fin N, (x n h - y n h) ^ 2 ≤
          ∑ n : Fin N, ∑ m : Fin N,
            (x n h - y n h) *
              slotJacobianTranspose cfg h (fun k ↦ γ t k h) n m * (x m h - y m h) := by
      intro h
      have hl : ∀ n, 0 ≤ γ t n h := fun n ↦ nonneg_apply_of_mem_individualFeasibleSet (hqt n) h
      have hBnd : sMin h ≤ ∑ k, γ t k h ∧ ∑ k, γ t k h ≤ sMax h := by
        simpa only [hγ_coord] using hSum_bounds t ht h
      have hlSum : 0 < ∑ k, γ t k h := (hsMin_pos h).trans_le hBnd.1
      have hQuad := quadForm_slotJacobianTranspose_ge cfg h hN (hb h) hl hlSum
        (fun k ↦ x k h - y k h)
      have hPowGe : min ((sMin h) ^ (cfg.priceExpB h - 2)) ((sMax h) ^ (cfg.priceExpB h - 2)) ≤
          (∑ k, γ t k h) ^ (cfg.priceExpB h - 2) := by
        by_cases hb2 : 2 ≤ cfg.priceExpB h
        · exact (min_le_left _ _).trans
            (Real.rpow_le_rpow (hsMin_pos h).le hBnd.1 (sub_nonneg.mpr hb2))
        · push Not at hb2
          exact (min_le_right _ _).trans
            (Real.rpow_le_rpow_of_nonpos hlSum hBnd.2 (sub_nonpos.mpr hb2.le))
      have hMinGe : min (slotEigenGap N (cfg.priceExpB h)) 2 * sMin h ≤
          min (slotEigenGap N (cfg.priceExpB h) * ∑ k, γ t k h) (2 * ∑ k, γ t k h) := by
        refine le_min ?_ ?_
        · exact mul_le_mul (min_le_left _ _) hBnd.1 (hsMin_pos h).le
            (pos_slotEigenGap hN (cfg.one_le_priceExpB h) (hb h)).le
        · exact mul_le_mul (min_le_right _ _) hBnd.1 (hsMin_pos h).le zero_le_two
      have hV2 : 0 ≤ ∑ n : Fin N, (x n h - y n h) ^ 2 := Finset.sum_nonneg fun n _ ↦ sq_nonneg _
      have hCoeff1 : 0 ≤ (1 / 2) * (cfg.priceCoeffA h * cfg.priceExpB h *
          min ((sMin h) ^ (cfg.priceExpB h - 2)) ((sMax h) ^ (cfg.priceExpB h - 2))) := by
        have hPowPos : 0 < min ((sMin h) ^ (cfg.priceExpB h - 2))
            ((sMax h) ^ (cfg.priceExpB h - 2)) :=
          lt_min (Real.rpow_pos_of_pos (hsMin_pos h) _) (Real.rpow_pos_of_pos (hsMax_pos h) _)
        exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (cfg.pos_priceCoeffA h).le
          (zero_le_one.trans (cfg.one_le_priceExpB h))) hPowPos.le)
      have hCoeff2 : 0 ≤ (1 / 2) * (cfg.priceCoeffA h * cfg.priceExpB h *
          (∑ k, γ t k h) ^ (cfg.priceExpB h - 2)) :=
        mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (cfg.pos_priceCoeffA h).le
          (zero_le_one.trans (cfg.one_le_priceExpB h))) (Real.rpow_nonneg hlSum.le _))
      have hCoeffLe : (1 / 2) * (cfg.priceCoeffA h * cfg.priceExpB h *
          min ((sMin h) ^ (cfg.priceExpB h - 2)) ((sMax h) ^ (cfg.priceExpB h - 2))) ≤
          (1 / 2) * (cfg.priceCoeffA h * cfg.priceExpB h *
            (∑ k, γ t k h) ^ (cfg.priceExpB h - 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hPowGe
            (mul_nonneg (cfg.pos_priceCoeffA h).le (zero_le_one.trans (cfg.one_le_priceExpB h))))
          (by norm_num)
      have hProdLe : μSlot h ≤ (1 / 2) * (cfg.priceCoeffA h * cfg.priceExpB h *
          (∑ k, γ t k h) ^ (cfg.priceExpB h - 2)) *
          min (slotEigenGap N (cfg.priceExpB h) * ∑ k, γ t k h) (2 * ∑ k, γ t k h) :=
        mul_le_mul hCoeffLe hMinGe
          (mul_nonneg (le_min (pos_slotEigenGap hN (cfg.one_le_priceExpB h) (hb h)).le
            zero_le_two) (hsMin_pos h).le) hCoeff2
      exact (mul_le_mul_of_nonneg_right hProdLe hV2).trans hQuad.le
    have hNormSq : ‖x - y‖ ^ 2 = ∑ h : Fin H, ∑ n : Fin N, (x n h - y n h) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp_rw [EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [hNormSq, Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ ↦ ?_
    have hμLe : μ ≤ μSlot h := by
      dsimp only [μ]
      split_ifs with hH
      · exact Finset.inf'_le _ (Finset.mem_univ h)
      · exact absurd (Fin.pos h) hH
    exact (mul_le_mul_of_nonneg_right hμLe (Finset.sum_nonneg fun n _ ↦ sq_nonneg _)).trans
      (hSlotGe h)
  have hInt := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    intervalIntegrable_const hCont.intervalIntegrable hPointwise
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul, hFTC, ← hDiffEq] at hInt
  exact hInt

/-- Strict monotonicity of `gamePseudogradient cfg` on `jointFeasibleSet cfg` whenever $2 \le N$
and $b_h < 3 + 4 / (N - 1)$ (`appendix_B.tex`). -/
theorem isStrictlyMonotone_gamePseudogradient (cfg : DsmConfig N H)
    (hN : 2 ≤ N) (hb : ∀ h, cfg.priceExpB h < 3 + 4 / ((N : ℝ) - 1)) :
    GameTheory.IsStrictlyMonotoneOperatorOn (jointFeasibleSet cfg) (gamePseudogradient cfg) := by
  obtain ⟨μ, hμ_pos, hstrong⟩ := exists_strongMonotoneConst_gamePseudogradient cfg hN hb
  exact hstrong.isStrictlyMonotoneOperatorOn hμ_pos

private lemma abs_slotPseudogradient_sub_le (cfg : DsmConfig N H) (h : Fin H)
    {qnh snh qSigmaH sSigmaH : ℝ}
    (hsnh : 0 ≤ snh) (hsnhMax : snh ≤ ∑ m, cfg.qMax m h)
    (hqSigma : (∑ m, cfg.qMin m h) ≤ qSigmaH ∧ qSigmaH ≤ ∑ m, cfg.qMax m h)
    (hsSigma : (∑ m, cfg.qMin m h) ≤ sSigmaH ∧ sSigmaH ≤ ∑ m, cfg.qMax m h) :
    |slotPseudogradient cfg h qnh qSigmaH - slotPseudogradient cfg h snh sSigmaH| ≤
      (cfg.priceCoeffA h * cfg.priceExpB h *
          (∑ m, cfg.qMax m h) ^ (cfg.priceExpB h - 1)) * |qnh - snh| +
        (cfg.priceCoeffA h * (cfg.priceExpB h - 1) *
            max ((∑ m, cfg.qMin m h) ^ (cfg.priceExpB h - 2))
              ((∑ m, cfg.qMax m h) ^ (cfg.priceExpB h - 2)) *
            ((cfg.priceExpB h + 1) * ∑ m, cfg.qMax m h) +
          cfg.priceCoeffA h * (∑ m, cfg.qMax m h) ^ (cfg.priceExpB h - 1)) *
          |qSigmaH - sSigmaH| := by
  set sMin := ∑ m, cfg.qMin m h
  set sMax := ∑ m, cfg.qMax m h
  set b := cfg.priceExpB h
  have hsMin_pos : 0 < sMin := cfg.pos_sum_qMin h
  have hsMax_pos : 0 < sMax := hsMin_pos.trans_le (hqSigma.1.trans hqSigma.2)
  have ha : 0 < cfg.priceCoeffA h := cfg.pos_priceCoeffA h
  have hb1 : 1 ≤ b := cfg.one_le_priceExpB h
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb1
  have hTri : |slotPseudogradient cfg h qnh qSigmaH - slotPseudogradient cfg h snh sSigmaH| ≤
      |slotPseudogradient cfg h qnh qSigmaH - slotPseudogradient cfg h snh qSigmaH| +
        |slotPseudogradient cfg h snh qSigmaH - slotPseudogradient cfg h snh sSigmaH| :=
    abs_sub_le _ _ _
  have hPart1 : |slotPseudogradient cfg h qnh qSigmaH - slotPseudogradient cfg h snh qSigmaH| ≤
      (cfg.priceCoeffA h * b * sMax ^ (b - 1)) * |qnh - snh| := by
    have hDiff : slotPseudogradient cfg h qnh qSigmaH - slotPseudogradient cfg h snh qSigmaH =
        (cfg.priceCoeffA h * b * qSigmaH ^ (b - 1)) * (qnh - snh) := by
      simp only [slotPseudogradient_apply]
      ring
    rw [hDiff, abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg ha.le hb_pos.le)
      (Real.rpow_nonneg (hsMin_pos.le.trans hqSigma.1) _))]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hsMin_pos.le.trans hqSigma.1) hqSigma.2 (sub_nonneg.mpr hb1))
      (mul_nonneg ha.le hb_pos.le)
  set C₂ := cfg.priceCoeffA h * (b - 1) * max (sMin ^ (b - 2)) (sMax ^ (b - 2)) *
      ((b + 1) * sMax) + cfg.priceCoeffA h * sMax ^ (b - 1)
  have hPart2 : |slotPseudogradient cfg h snh qSigmaH - slotPseudogradient cfg h snh sSigmaH| ≤
      C₂ * |qSigmaH - sSigmaH| := by
    let g : ℝ → ℝ := fun u ↦ slotPseudogradient cfg h snh u
    let g' : ℝ → ℝ := fun u ↦ cfg.priceCoeffA h * (b - 1) * u ^ (b - 2) * (b * snh + u) +
      cfg.priceCoeffA h * u ^ (b - 1)
    have hDeriv : ∀ u ∈ Set.Icc sMin sMax, HasDerivWithinAt g (g' u) (Set.Icc sMin sMax) u := by
      intro u hu
      have huPos : 0 < u := hsMin_pos.trans_le hu.1
      have hPow : HasDerivAt (fun x ↦ x ^ (b - 1)) ((b - 1) * u ^ (b - 1 - 1)) u :=
        Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt huPos))
      have hLin : HasDerivAt (fun x ↦ b * snh + x) 1 u := (hasDerivAt_id' u).const_add _
      have hFull := ((hPow.const_mul (cfg.priceCoeffA h)).mul hLin).add_const (cfg.priceBaseC h)
      refine (hFull.congr_deriv ?_).hasDerivWithinAt
      have hSub : b - 1 - 1 = b - 2 := by ring
      rw [hSub]
      dsimp only [g']
      ring
    have hBound : ∀ u ∈ Set.Icc sMin sMax, ‖g' u‖ ≤ C₂ := by
      intro u hu
      have huPos : 0 < u := hsMin_pos.trans_le hu.1
      have hg'Nonneg : 0 ≤ g' u := by
        dsimp only [g']
        exact add_nonneg
          (mul_nonneg (mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hb1))
            (Real.rpow_nonneg huPos.le _)) (by nlinarith))
          (mul_nonneg ha.le (Real.rpow_nonneg huPos.le _))
      rw [Real.norm_eq_abs, abs_of_nonneg hg'Nonneg]
      have hPow2Le : u ^ (b - 2) ≤ max (sMin ^ (b - 2)) (sMax ^ (b - 2)) := by
        by_cases hb2 : 2 ≤ b
        · exact (Real.rpow_le_rpow huPos.le hu.2 (sub_nonneg.mpr hb2)).trans (le_max_right _ _)
        · push Not at hb2
          exact (Real.rpow_le_rpow_of_nonpos hsMin_pos hu.1 (sub_nonpos.mpr hb2.le)).trans
            (le_max_left _ _)
      have hPow1Le : u ^ (b - 1) ≤ sMax ^ (b - 1) :=
        Real.rpow_le_rpow huPos.le hu.2 (sub_nonneg.mpr hb1)
      have hLinLe : b * snh + u ≤ (b + 1) * sMax := by nlinarith [hu.2]
      have hTerm1 : cfg.priceCoeffA h * (b - 1) * u ^ (b - 2) * (b * snh + u) ≤
          cfg.priceCoeffA h * (b - 1) * max (sMin ^ (b - 2)) (sMax ^ (b - 2)) *
            ((b + 1) * sMax) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left hPow2Le (mul_nonneg ha.le (sub_nonneg.mpr hb1)))
          hLinLe (by nlinarith)
          (mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hb1))
            (le_trans (Real.rpow_nonneg huPos.le _) hPow2Le))
      have hTerm2 : cfg.priceCoeffA h * u ^ (b - 1) ≤ cfg.priceCoeffA h * sMax ^ (b - 1) :=
        mul_le_mul_of_nonneg_left hPow1Le ha.le
      exact add_le_add hTerm1 hTerm2
    simpa only [g, Real.norm_eq_abs] using
      (convex_Icc sMin sMax).norm_image_sub_le_of_norm_hasDerivWithin_le hDeriv hBound
        hsSigma hqSigma
  exact hTri.trans (add_le_add hPart1 hPart2)

/-- Uniform Lipschitz continuity of each player's pseudogradient
$\mathbf{F}_n(\mathbf{q}_n, \mathbf{q}_\Sigma)$ in the aggregate profile $\mathbf{q}_\Sigma$
(`appendix_D.tex`). -/
theorem exists_lipschitzConst_playerPseudogradient_agg (cfg : DsmConfig N H) :
    ∃ L > 0, ∀ (n : Fin N) (qn : Profile H), qn ∈ individualFeasibleSet cfg n →
      ∀ qSigma ∈ {qSigma : Profile H |
          ∀ h, (∑ m, cfg.qMin m h) ≤ qSigma h ∧ qSigma h ≤ ∑ m, cfg.qMax m h},
        ∀ sSigma ∈ {qSigma : Profile H |
            ∀ h, (∑ m, cfg.qMin m h) ≤ qSigma h ∧ qSigma h ≤ ∑ m, cfg.qMax m h},
          ‖playerPseudogradient cfg qn qSigma - playerPseudogradient cfg qn sSigma‖ ≤
            L * ‖qSigma - sSigma‖ := by
  let C₂ : Fin H → ℝ := fun h ↦
    cfg.priceCoeffA h * (cfg.priceExpB h - 1) *
        max ((∑ m, cfg.qMin m h) ^ (cfg.priceExpB h - 2))
          ((∑ m, cfg.qMax m h) ^ (cfg.priceExpB h - 2)) *
        ((cfg.priceExpB h + 1) * ∑ m, cfg.qMax m h) +
      cfg.priceCoeffA h * (∑ m, cfg.qMax m h) ^ (cfg.priceExpB h - 1)
  have hC₂Nonneg : ∀ h, 0 ≤ C₂ h := by
    intro h
    have hsMinPos : 0 < ∑ m, cfg.qMin m h := cfg.pos_sum_qMin h
    have hsMaxNonneg : 0 ≤ ∑ m, cfg.qMax m h :=
      Finset.sum_nonneg fun m _ ↦ (cfg.nonneg_qMin m h).trans (cfg.qMin_le_qMax m h)
    exact add_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (cfg.pos_priceCoeffA h).le
        (sub_nonneg.mpr (cfg.one_le_priceExpB h)))
        (le_trans (Real.rpow_nonneg hsMinPos.le _) (le_max_left _ _)))
        (mul_nonneg (by linarith [cfg.one_le_priceExpB h]) hsMaxNonneg))
      (mul_nonneg (cfg.pos_priceCoeffA h).le (Real.rpow_nonneg hsMaxNonneg _))
  refine ⟨Real.sqrt (∑ h, (C₂ h) ^ 2) + 1, by positivity, ?_⟩
  intro n qn hqn qSigma hqSigma sSigma hsSigma
  have hCoord : ∀ h : Fin H,
      |(playerPseudogradient cfg qn qSigma - playerPseudogradient cfg qn sSigma) h| ≤
        C₂ h * |(qSigma - sSigma) h| := by
    intro h
    have hqn0 : 0 ≤ qn h := nonneg_apply_of_mem_individualFeasibleSet hqn h
    have hqnMax : qn h ≤ ∑ m, cfg.qMax m h :=
      ((mem_individualFeasibleSet_iff.mp hqn).2 h).2.trans
        (Finset.single_le_sum (fun m _ ↦ (cfg.nonneg_qMin m h).trans (cfg.qMin_le_qMax m h))
          (Finset.mem_univ n))
    have hBnd := abs_slotPseudogradient_sub_le (qnh := qn h) cfg h hqn0 hqnMax
      (hqSigma h) (hsSigma h)
    simp only [PiLp.sub_apply, playerPseudogradient_apply, sub_self, abs_zero, mul_zero,
      zero_add] at hBnd ⊢
    exact hBnd
  have hSq : ‖playerPseudogradient cfg qn qSigma - playerPseudogradient cfg qn sSigma‖ ^ 2 ≤
      (∑ h, (C₂ h) ^ 2) * ‖qSigma - sSigma‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun h _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    have h2 : ((playerPseudogradient cfg qn qSigma - playerPseudogradient cfg qn sSigma) h) ^ 2 ≤
        (C₂ h) ^ 2 * ((qSigma - sSigma) h) ^ 2 := by
      have hSqLe :
          |(playerPseudogradient cfg qn qSigma - playerPseudogradient cfg qn sSigma) h| ^ 2 ≤
            (C₂ h * |(qSigma - sSigma) h|) ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_abs, abs_of_nonneg (mul_nonneg (hC₂Nonneg h) (abs_nonneg _))]
          exact hCoord h)
      simpa only [sq_abs, mul_pow] using hSqLe
    have h3 : ((qSigma - sSigma) h) ^ 2 ≤ ‖qSigma - sSigma‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hTerm := Finset.single_le_sum (f := fun k : Fin H ↦ ‖(qSigma - sSigma) k‖ ^ 2)
        (fun k _ ↦ sq_nonneg _) (Finset.mem_univ h)
      simpa only [Real.norm_eq_abs, sq_abs] using hTerm
    exact h2.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg _))
  have hNorm : ‖playerPseudogradient cfg qn qSigma - playerPseudogradient cfg qn sSigma‖ ≤
      Real.sqrt (∑ h, (C₂ h) ^ 2) * ‖qSigma - sSigma‖ := by
    calc ‖playerPseudogradient cfg qn qSigma - playerPseudogradient cfg qn sSigma‖
        = Real.sqrt
            (‖playerPseudogradient cfg qn qSigma - playerPseudogradient cfg qn sSigma‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((∑ h, (C₂ h) ^ 2) * ‖qSigma - sSigma‖ ^ 2) := Real.sqrt_le_sqrt hSq
      _ = Real.sqrt (∑ h, (C₂ h) ^ 2) * Real.sqrt (‖qSigma - sSigma‖ ^ 2) :=
          Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
      _ = Real.sqrt (∑ h, (C₂ h) ^ 2) * ‖qSigma - sSigma‖ := by
          rw [Real.sqrt_sq (norm_nonneg _)]
  exact hNorm.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

/-- Global Lipschitz continuity of the joint pseudogradient operator $\mathbf{F}(\mathbf{q})$
on `jointFeasibleSet cfg` (`appendix_C.tex` eq. `(23)`–`(28)`). -/
theorem exists_lipschitzConst_gamePseudogradient (cfg : DsmConfig N H) :
    ∃ L > 0, ∀ q ∈ jointFeasibleSet cfg, ∀ s ∈ jointFeasibleSet cfg,
      ‖gamePseudogradient cfg q - gamePseudogradient cfg s‖ ≤ L * ‖q - s‖ := by
  let C₁ : Fin H → ℝ := fun h ↦
    cfg.priceCoeffA h * cfg.priceExpB h * (∑ m, cfg.qMax m h) ^ (cfg.priceExpB h - 1)
  let C₂ : Fin H → ℝ := fun h ↦
    cfg.priceCoeffA h * (cfg.priceExpB h - 1) *
        max ((∑ m, cfg.qMin m h) ^ (cfg.priceExpB h - 2))
          ((∑ m, cfg.qMax m h) ^ (cfg.priceExpB h - 2)) *
        ((cfg.priceExpB h + 1) * ∑ m, cfg.qMax m h) +
      cfg.priceCoeffA h * (∑ m, cfg.qMax m h) ^ (cfg.priceExpB h - 1)
  let K : Fin N → Fin H → ℝ := fun _ h ↦ C₁ h + C₂ h * Real.sqrt (N : ℝ)
  have hC₁Nonneg : ∀ h, 0 ≤ C₁ h := fun h ↦
    mul_nonneg (mul_nonneg (cfg.pos_priceCoeffA h).le
      (zero_le_one.trans (cfg.one_le_priceExpB h)))
      (Real.rpow_nonneg (Finset.sum_nonneg fun m _ ↦
        (cfg.nonneg_qMin m h).trans (cfg.qMin_le_qMax m h)) _)
  have hC₂Nonneg : ∀ h, 0 ≤ C₂ h := by
    intro h
    have hsMinPos : 0 < ∑ m, cfg.qMin m h := cfg.pos_sum_qMin h
    have hsMaxNonneg : 0 ≤ ∑ m, cfg.qMax m h :=
      Finset.sum_nonneg fun m _ ↦ (cfg.nonneg_qMin m h).trans (cfg.qMin_le_qMax m h)
    exact add_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (cfg.pos_priceCoeffA h).le
        (sub_nonneg.mpr (cfg.one_le_priceExpB h)))
        (le_trans (Real.rpow_nonneg hsMinPos.le _) (le_max_left _ _)))
        (mul_nonneg (by linarith [cfg.one_le_priceExpB h]) hsMaxNonneg))
      (mul_nonneg (cfg.pos_priceCoeffA h).le (Real.rpow_nonneg hsMaxNonneg _))
  refine ⟨Real.sqrt (∑ n : Fin N, ∑ h : Fin H, (K n h) ^ 2) + 1, by positivity, ?_⟩
  intro q hq s hs
  have hCoord : ∀ (n : Fin N) (h : Fin H),
      |(gamePseudogradient cfg q - gamePseudogradient cfg s) n h| ≤ K n h * ‖q - s‖ := by
    intro n h
    have hsnh0 : 0 ≤ s n h := nonneg_apply_of_mem_individualFeasibleSet (hs n) h
    have hsnhMax : s n h ≤ ∑ m, cfg.qMax m h :=
      ((mem_individualFeasibleSet_iff.mp (hs n)).2 h).2.trans
        (Finset.single_le_sum (fun m _ ↦ (cfg.nonneg_qMin m h).trans (cfg.qMin_le_qMax m h))
          (Finset.mem_univ n))
    have hqAgg : (∑ m, cfg.qMin m h) ≤ aggregatedLoad q h ∧
        aggregatedLoad q h ≤ ∑ m, cfg.qMax m h := by
      rw [aggregatedLoad_apply]
      exact ⟨Finset.sum_le_sum fun m _ ↦ ((mem_individualFeasibleSet_iff.mp (hq m)).2 h).1,
        Finset.sum_le_sum fun m _ ↦ ((mem_individualFeasibleSet_iff.mp (hq m)).2 h).2⟩
    have hsAgg : (∑ m, cfg.qMin m h) ≤ aggregatedLoad s h ∧
        aggregatedLoad s h ≤ ∑ m, cfg.qMax m h := by
      rw [aggregatedLoad_apply]
      exact ⟨Finset.sum_le_sum fun m _ ↦ ((mem_individualFeasibleSet_iff.mp (hs m)).2 h).1,
        Finset.sum_le_sum fun m _ ↦ ((mem_individualFeasibleSet_iff.mp (hs m)).2 h).2⟩
    have hBnd := abs_slotPseudogradient_sub_le (qnh := q n h) cfg h hsnh0 hsnhMax hqAgg hsAgg
    have hOwn : |q n h - s n h| ≤ ‖q - s‖ := by
      have hSqLe : (q n h - s n h) ^ 2 ≤ ‖q - s‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        have h1 : (q n h - s n h) ^ 2 ≤ ‖(q - s) n‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hT := Finset.single_le_sum (f := fun k : Fin H ↦ ‖(q - s) n k‖ ^ 2)
            (fun k _ ↦ sq_nonneg _) (Finset.mem_univ h)
          simpa only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using hT
        exact h1.trans (Finset.single_le_sum (f := fun m : Fin N ↦ ‖(q - s) m‖ ^ 2)
          (fun m _ ↦ sq_nonneg _) (Finset.mem_univ n))
      calc |q n h - s n h| = Real.sqrt ((q n h - s n h) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (‖q - s‖ ^ 2) := Real.sqrt_le_sqrt hSqLe
        _ = ‖q - s‖ := Real.sqrt_sq (norm_nonneg _)
    have hAgg : |aggregatedLoad q h - aggregatedLoad s h| ≤ Real.sqrt (N : ℝ) * ‖q - s‖ := by
      have hSqLe : (aggregatedLoad q h - aggregatedLoad s h) ^ 2 ≤ (N : ℝ) * ‖q - s‖ ^ 2 := by
        simp only [aggregatedLoad_apply, ← Finset.sum_sub_distrib]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
          (fun _ ↦ (1 : ℝ)) (fun m ↦ q m h - s m h)
        simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, one_mul] at hcs
        refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N))
        rw [PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [EuclideanSpace.norm_sq_eq]
        have hT := Finset.single_le_sum (f := fun k : Fin H ↦ ‖(q - s) m k‖ ^ 2)
          (fun k _ ↦ sq_nonneg _) (Finset.mem_univ h)
        simpa only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using hT
      calc |aggregatedLoad q h - aggregatedLoad s h|
          = Real.sqrt ((aggregatedLoad q h - aggregatedLoad s h) ^ 2) :=
            (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt ((N : ℝ) * ‖q - s‖ ^ 2) := Real.sqrt_le_sqrt hSqLe
        _ = Real.sqrt (N : ℝ) * Real.sqrt (‖q - s‖ ^ 2) := Real.sqrt_mul (Nat.cast_nonneg N) _
        _ = Real.sqrt (N : ℝ) * ‖q - s‖ := by rw [Real.sqrt_sq (norm_nonneg _)]
    simp only [PiLp.sub_apply, gamePseudogradient_apply, playerPseudogradient_apply]
    calc |slotPseudogradient cfg h (q n h) (aggregatedLoad q h) -
            slotPseudogradient cfg h (s n h) (aggregatedLoad s h)|
        ≤ C₁ h * |q n h - s n h| + C₂ h * |aggregatedLoad q h - aggregatedLoad s h| := hBnd
      _ ≤ C₁ h * ‖q - s‖ + C₂ h * (Real.sqrt (N : ℝ) * ‖q - s‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hOwn (hC₁Nonneg h))
            (mul_le_mul_of_nonneg_left hAgg (hC₂Nonneg h))
      _ = K n h * ‖q - s‖ := by dsimp [K]; ring
  have hSq : ‖gamePseudogradient cfg q - gamePseudogradient cfg s‖ ^ 2 ≤
      (∑ n : Fin N, ∑ h : Fin H, (K n h) ^ 2) * ‖q - s‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun h _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    have hKNonneg : 0 ≤ K n h :=
      add_nonneg (hC₁Nonneg h) (mul_nonneg (hC₂Nonneg h) (Real.sqrt_nonneg _))
    have hSqLe : |((gamePseudogradient cfg q - gamePseudogradient cfg s) n) h| ^ 2 ≤
        (K n h * ‖q - s‖) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_abs, abs_of_nonneg (mul_nonneg hKNonneg (norm_nonneg _))]
        exact hCoord n h)
    simpa only [sq_abs, mul_pow] using hSqLe
  have hNorm : ‖gamePseudogradient cfg q - gamePseudogradient cfg s‖ ≤
      Real.sqrt (∑ n : Fin N, ∑ h : Fin H, (K n h) ^ 2) * ‖q - s‖ := by
    calc ‖gamePseudogradient cfg q - gamePseudogradient cfg s‖
        = Real.sqrt (‖gamePseudogradient cfg q - gamePseudogradient cfg s‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((∑ n : Fin N, ∑ h : Fin H, (K n h) ^ 2) * ‖q - s‖ ^ 2) :=
          Real.sqrt_le_sqrt hSq
      _ = Real.sqrt (∑ n : Fin N, ∑ h : Fin H, (K n h) ^ 2) * Real.sqrt (‖q - s‖ ^ 2) :=
          Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
      _ = Real.sqrt (∑ n : Fin N, ∑ h : Fin H, (K n h) ^ 2) * ‖q - s‖ := by
          rw [Real.sqrt_sq (norm_nonneg _)]
  exact hNorm.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

/-- Existence and uniqueness of the pure Nash equilibrium of the DSM aggregative game whenever
$2 \le N$ and $b_h < 3 + 4 / (N - 1)$ (`Prop:unique_NE`). -/
theorem existsUnique_isDsmNashEquilibrium (cfg : DsmConfig N H)
    (hN : 2 ≤ N) (hb : ∀ h, cfg.priceExpB h < 3 + 4 / ((N : ℝ) - 1)) :
    ∃! qStar, IsDsmNashEquilibrium cfg qStar := by
  obtain ⟨μ, hμ_pos, hstrong⟩ := exists_strongMonotoneConst_gamePseudogradient cfg hN hb
  obtain ⟨L₀, _, hlip₀⟩ := exists_lipschitzConst_gamePseudogradient cfg
  set L := max μ L₀
  have hlip : ∀ q ∈ jointFeasibleSet cfg, ∀ s ∈ jointFeasibleSet cfg,
      ‖gamePseudogradient cfg q - gamePseudogradient cfg s‖ ≤ L * ‖q - s‖ :=
    fun q hq s hs ↦ (hlip₀ q hq s hs).trans
      (mul_le_mul_of_nonneg_right (le_max_right μ L₀) (norm_nonneg _))
  obtain ⟨qStar, hqStar, huniq⟩ :=
    GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
      (jointFeasibleSet_nonempty cfg) (jointFeasibleSet_isComplete cfg)
      (jointFeasibleSet_convex cfg) hμ_pos (le_max_left μ L₀) hstrong hlip
  refine ⟨qStar, (isDsmNashEquilibrium_iff_isVariationalInequalitySol cfg qStar).mpr hqStar, ?_⟩
  intro q' hq'
  exact huniq q' ((isDsmNashEquilibrium_iff_isVariationalInequalitySol cfg q').mp hq')

end MonotonicityLipschitzAndUniqueness

end

end Papers.arxiv_1306_3383
