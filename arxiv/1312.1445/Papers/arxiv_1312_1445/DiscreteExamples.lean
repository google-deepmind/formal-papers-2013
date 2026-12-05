module

public import Papers.arxiv_1312_1445.CategoryProb

/-!
# Elementary Bayesian Applications: Urn, Three-Card, and Monty Hall (`arXiv:1312.1445v1`)

Formalization of Section 4 of Jared Culbertson and Kirk Sturtz,
*Bayesian Machine Learning via Category Theory* (`arXiv:1312.1445v1`, Dec 2013; public domain).

## Main declarations

All declarations live in `namespace Papers.arxiv_1312_1445`:
- **Finite discrete helpers**: `finiteProbMeasure`, `isProbabilityMeasure_finiteProbMeasure`,
  `finiteProbArrow`, `finiteKernel`, `isMarkovKernel_finiteKernel`, `finiteKernelArrow`,
  `comp_countable_apply_singleton`, `jointOfLeftCond_finite_apply_singleton`,
  `tensorProd_finite_apply_singleton`, `jointOfLeftCond_prod_univ_singleton`,
  `isInferenceMap_unique_of_marginal_pos`.
- **Example 4 (Million dollar draw / Urn problem)**:
  `urnObj`, `ballObj`, `urnPrior`, `urnSampling`, `urnModel`, `urn_marginal_blue`,
  `urn_marginal_red`, `urn_joint_values`, `urnInference`, `urn_isInferenceMap`,
  `urn_inference_unique`, `urn_inference_values`, `urnSecondSampling`, `urnPredJoint`,
  `urn_pred_blue_red`, `urn_pred_blue_blue`, `urn_pred_cond_red_given_blue`, `urnSwitchSampling`,
  `urnSwitchJoint`, `urn_switch_blue_red`, `urn_switch_blue_blue`, `urn_switch_eq_stay`.
- **Example 5 (Three-card problem)**:
  `cardObj`, `faceObj`, `cardPrior`, `cardSampling`, `threeCardModel`, `threeCard_joint_values`,
  `threeCard_marginal_values`, `cardInference`, `threeCard_isInferenceMap`,
  `threeCard_inference_unique`, `cardFlipSampling`, `cardFlipAltSampling`,
  `threeCard_null_ae_eq`, `threeCard_alt_joint_ne_and_eq`, `threeCard_pred_values`.
- **Example 6 (Monty Hall problem)**:
  `doorObj`, `montyPrizePrior`, `montyChoicePrior`, `montyPrior`, `montySampling`, `montyModel`,
  `monty_marginal_values`, `montyInference`, `monty_isInferenceMap`, `monty_inference_open_one`,
  `monty_inference_open_two`, `monty_switch_strictly_better`,
  `monty_posterior_independent_of_null`.

## Source correspondence

All references refer to Section 4 of `bmlvct.tex`:
- Example 4 (Million Dollar Draw, Eqs. (17)–(18)):
  `urnModel`, `urnInference`, `urnPredJoint`, `urnSwitchJoint`.
- Example 5 (Three-Card Problem, lines 921–1094):
  `threeCardModel`, `cardInference`, `cardFlipSampling`, `threeCard_null_ae_eq`.
- Example 6 (Monty Hall Problem, lines 1098–1138):
  `montyModel`, `montyInference`, `monty_switch_strictly_better`.

## Formalization notes

- Example 6 (`bmlvct.tex` line 1131) prints `\mathcal{S}((1,1), \{2\}) = \frac{1}{2}` twice in
  place of `\mathcal{S}((1,1), \{3\}) = \frac{1}{2}` for the third entry; `montySampling` assigns
  `1/2` to both remaining doors (`1` and `2` in `Fin 3`).
- Example 4 (`bmlvct.tex` line 870) omits the subscript `2` on `\mathcal{S}_2` in the display
  for $K(U \times \{b\} \times \{r\})$.
-/

public section

noncomputable section

namespace Papers.arxiv_1312_1445

open CategoryTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

/-! ### 1. Finite Discrete Probability and Kernel Helpers -/

section DiscreteHelpers

/-- Finite probability measure induced by `NNReal` weights. -/
def finiteProbMeasure {α : Type*} [MeasurableSpace α] (w : α → ℝ≥0) : Measure α :=
  Measure.sum (fun a : α ↦ (w a : ℝ≥0∞) • Measure.dirac a)

/-- Proof that `finiteProbMeasure w` is a probability measure when `HasSum w 1`. -/
theorem isProbabilityMeasure_finiteProbMeasure {α : Type*} [MeasurableSpace α]
    (w : α → ℝ≥0) (hw : HasSum w 1) : IsProbabilityMeasure (finiteProbMeasure w) :=
  HasSum.isProbabilityMeasure_sum_dirac_nnreal hw

@[simp, grind =]
theorem finiteProbMeasure_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (w : α → ℝ≥0) (a : α) :
    finiteProbMeasure w {a} = (w a : ℝ≥0∞) :=
  Measure.sum_smul_dirac_singleton

/-- Distribution morphism `terminal ⟶ CondProbCat.of α` backed by `finiteProbMeasure`. -/
def finiteProbArrow.{u} (α : Type u) [MeasurableSpace α] [Countable α]
    [MeasurableSpace.CountablyGenerated α] (w : α → ℝ≥0) (hw : HasSum w 1) :
    CondProbCat.terminal.{u} ⟶ CondProbCat.of α :=
  let _ : IsProbabilityMeasure (finiteProbMeasure w) :=
    isProbabilityMeasure_finiteProbMeasure w hw
  CondProbCat.distFromUnit (CondProbCat.of α) (finiteProbMeasure w)
    (isPerfectMeasure_of_countable _)

@[simp, grind =]
theorem toMeasure_finiteProbArrow_singleton.{u} (α : Type u) [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] [MeasurableSpace.CountablyGenerated α]
    (w : α → ℝ≥0) (hw : HasSum w 1) (a : α) :
    CondProbCat.toMeasure (finiteProbArrow α w hw) {a} = (w a : ℝ≥0∞) := by
  rw [finiteProbArrow, CondProbCat.toMeasure_distFromUnit, finiteProbMeasure_singleton]

/-- Markov kernel out of a countable space specified by `NNReal` row weights. -/
def finiteKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Countable α] [MeasurableSingletonClass α] (q : α → β → ℝ≥0) : Kernel α β :=
  Kernel.ofFunOfCountable (fun a ↦ finiteProbMeasure (q a))

/-- Proof that `finiteKernel q` is a Markov kernel when every row sums to `1`. -/
theorem isMarkovKernel_finiteKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Countable α] [MeasurableSingletonClass α] (q : α → β → ℝ≥0)
    (hq : ∀ a : α, HasSum (q a) 1) : IsMarkovKernel (finiteKernel q) :=
  ⟨fun a ↦ show IsProbabilityMeasure (finiteProbMeasure (q a)) from
    isProbabilityMeasure_finiteProbMeasure (q a) (hq a)⟩

@[simp, grind =]
theorem finiteKernel_apply_singleton {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Countable α] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (q : α → β → ℝ≥0) (a : α) (b : β) :
    finiteKernel q a {b} = (q a b : ℝ≥0∞) :=
  finiteProbMeasure_singleton (q a) b

/-- `CondProbCat` morphism `CondProbCat.of α ⟶ CondProbCat.of β` backed by `finiteKernel`. -/
def finiteKernelArrow.{u} {α β : Type u} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] [MeasurableSpace.CountablyGenerated α]
    [MeasurableSpace β] [Countable β] [MeasurableSpace.CountablyGenerated β]
    (q : α → β → ℝ≥0) (hq : ∀ a : α, HasSum (q a) 1) :
    CondProbCat.of α ⟶ CondProbCat.of β :=
  let _ : IsMarkovKernel (finiteKernel q) := isMarkovKernel_finiteKernel q hq
  CondProbCat.ofCountable (finiteKernel q)

@[simp, grind =]
theorem finiteKernelArrow_apply_singleton.{u} {α β : Type u} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] [MeasurableSpace.CountablyGenerated α]
    [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β]
    [MeasurableSpace.CountablyGenerated β]
    (q : α → β → ℝ≥0) (hq : ∀ a : α, HasSum (q a) 1) (a : α) (b : β) :
    (finiteKernelArrow q hq).kernel a {b} = (q a b : ℝ≥0∞) :=
  finiteKernel_apply_singleton q a b

private lemma hasSum_of_sum_eq_one {α : Type*} [Fintype α] {w : α → ℝ≥0}
    (h : ∑ a : α, w a = 1) : HasSum w 1 :=
  h ▸ hasSum_fintype w

/-- Marginal evaluation on singletons over a countable domain. -/
theorem comp_countable_apply_singleton.{u} {α β : Type u} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] [MeasurableSpace.CountablyGenerated α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [MeasurableSpace.CountablyGenerated β]
    (P : CondProbCat.terminal.{u} ⟶ CondProbCat.of α)
    (K : CondProbCat.of α ⟶ CondProbCat.of β) (b : β) :
    CondProbCat.toMeasure (P ≫ K) {b} =
      ∑' a : α, CondProbCat.toMeasure P {a} * K.kernel a {b} := by
  rw [CondProbCat.toMeasure_comp, Measure.bind_apply (measurableSet_singleton b)
    K.kernel.aemeasurable, lintegral_countable']
  exact tsum_congr fun a ↦ mul_comm _ _

/-- Joint singleton evaluation for `jointOfLeftCond` on spaces with measurable singletons. -/
theorem jointOfLeftCond_finite_apply_singleton.{u} {α β : Type u} [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace.CountablyGenerated α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [MeasurableSpace.CountablyGenerated β]
    (P : CondProbCat.terminal.{u} ⟶ CondProbCat.of α)
    (K : CondProbCat.of α ⟶ CondProbCat.of β) (a : α) (b : β) :
    CondProbCat.toMeasure (CondProbCat.jointOfLeftCond P K) {(a, b)} =
      CondProbCat.toMeasure P {a} * K.kernel a {b} := by
  rw [← Set.singleton_prod_singleton, CondProbCat.jointOfLeftCond_apply_prod P K
    (measurableSet_singleton a) (measurableSet_singleton b), Measure.restrict_singleton,
    lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mul_comm]

/-- Product singleton evaluation for `tensorProd` on spaces with measurable singletons. -/
theorem tensorProd_finite_apply_singleton.{u} {α β : Type u} [MeasurableSpace α]
    [MeasurableSpace.CountablyGenerated α]
    [MeasurableSpace β] [MeasurableSpace.CountablyGenerated β]
    (P : CondProbCat.terminal.{u} ⟶ CondProbCat.of α)
    (Q : CondProbCat.terminal.{u} ⟶ CondProbCat.of β) (a : α) (b : β) :
    CondProbCat.toMeasure (CondProbCat.tensorProd P Q) {(a, b)} =
      CondProbCat.toMeasure P {a} * CondProbCat.toMeasure Q {b} := by
  simpa [Set.singleton_prod_singleton] using (CondProbCat.prod_measure_comm P Q).2 {a} {b}

/-- Cylinder evaluation for a second-stage conditional kernel on `(H × D₁) × D₂`. -/
theorem jointOfLeftCond_prod_univ_singleton.{u} {H D₁ D₂ : Type u} [MeasurableSpace H] [Fintype H]
    [MeasurableSingletonClass H] [MeasurableSpace.CountablyGenerated H]
    [MeasurableSpace D₁] [Finite D₁] [MeasurableSingletonClass D₁]
    [MeasurableSpace.CountablyGenerated D₁] [MeasurableSpace D₂] [MeasurableSingletonClass D₂]
    [MeasurableSpace.CountablyGenerated D₂]
    (J : CondProbCat.terminal.{u} ⟶ CondProbCat.prod (CondProbCat.of H) (CondProbCat.of D₁))
    (S₂ : CondProbCat.prod (CondProbCat.of H) (CondProbCat.of D₁) ⟶ CondProbCat.of D₂)
    (d₁ : D₁) (d₂ : D₂) :
    CondProbCat.toMeasure (CondProbCat.jointOfLeftCond J S₂) ((Set.univ ×ˢ {d₁}) ×ˢ {d₂}) =
      ∑ h : H, CondProbCat.toMeasure J {(h, d₁)} * S₂.kernel (h, d₁) {d₂} := by
  classical
  have _ := Fintype.ofFinite D₁
  rw [CondProbCat.jointOfLeftCond_apply_prod J S₂
    (MeasurableSet.univ.prod (measurableSet_singleton d₁)) (measurableSet_singleton d₂),
    ← lintegral_indicator (MeasurableSet.univ.prod (measurableSet_singleton d₁)), lintegral_fintype]
  have hsum : ∑ p : H × D₁,
      ((Set.univ ×ˢ ({d₁} : Set D₁)).indicator (fun p ↦ S₂.kernel p {d₂}) p) *
        CondProbCat.toMeasure J {p} =
      ∑ h : H, ∑ x : D₁,
        ((Set.univ ×ˢ ({d₁} : Set D₁)).indicator (fun p ↦ S₂.kernel p {d₂}) (h, x)) *
          CondProbCat.toMeasure J {(h, x)} := Fintype.sum_prod_type _
  rw [hsum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Finset.sum_eq_single d₁]
  · simp [mul_comm]
  · intro x _ hx; simp [hx]
  · simp

/-- Uniqueness of the inference map on countable spaces when every data singleton has positive
marginal probability. -/
theorem isInferenceMap_unique_of_marginal_pos.{u} {H D : CondProbCat.{u}}
    (M : BayesianModel H D) [Countable D] {I I' : D ⟶ H}
    (hI : M.IsInferenceMap I) (hI' : M.IsInferenceMap I')
    (hpos : ∀ d : D, CondProbCat.toMeasure M.marginalData {d} ≠ 0) : I' = I := by
  have hae : I'.kernel =ᵐ[CondProbCat.toMeasure M.marginalData] I.kernel := by
    rw [BayesianModel.marginalData_def, CondProbCat.toMeasure_comp] at hpos ⊢
    exact hI'.ae_unique hI
  rw [Filter.EventuallyEq, ae_iff_of_countable] at hae
  ext d s hs; exact congrArg (fun μ : Measure H ↦ μ s) (hae d (hpos d))

private lemma nnreal_mul_coe_eq {a b c d : ℝ≥0} (h : a * b = c * d) :
    (a : ℝ≥0∞) * (b : ℝ≥0∞) = (c : ℝ≥0∞) * (d : ℝ≥0∞) := by
  exact_mod_cast h

end DiscreteHelpers

/-! ### 2. Example 4: Million Dollar Draw (Urn Problem) -/

section UrnExample

/-- Hypothesis space $U = \{0, 1\}$ (Urn 1, Urn 2) for the Million Dollar Draw urn model. -/
abbrev urnObj : CondProbCat.{0} := CondProbCat.of (Fin 2)

/-- Data space $B = \{\mathrm{false}, \mathrm{true}\}$ (blue, red) for the urn model. -/
abbrev ballObj : CondProbCat.{0} := CondProbCat.of Bool

/-- Uniform prior $P_U = \frac{1}{2} \delta_{u_1} + \frac{1}{2} \delta_{u_2}$. -/
def urnPrior : CondProbCat.terminal.{0} ⟶ urnObj :=
  finiteProbArrow (Fin 2) (fun _ ↦ (1 / 2 : ℝ≥0)) (hasSum_of_sum_eq_one (by simp))

private lemma urnPrior_apply (u : Fin 2) :
    CondProbCat.toMeasure urnPrior {u} = ((1 / 2 : ℝ≥0) : ℝ≥0∞) :=
  finiteProbMeasure_singleton _ _

private def urnSamplingWeights (u : Fin 2) (b : Bool) : ℝ≥0 :=
  if u = 0 then (if b then 3 / 5 else 2 / 5) else (if b then 1 / 4 else 3 / 4)

private lemma urnSamplingWeights_sum (u : Fin 2) : HasSum (urnSamplingWeights u) 1 :=
  hasSum_of_sum_eq_one <| by fin_cases u <;> simp [urnSamplingWeights] <;> norm_num

/-- Binomial sampling distribution $\mathcal{S} : U \to B$ for the urn model. -/
def urnSampling : urnObj ⟶ ballObj :=
  finiteKernelArrow urnSamplingWeights urnSamplingWeights_sum

private lemma urnSampling_apply (u : Fin 2) (b : Bool) :
    urnSampling.kernel u {b} = (urnSamplingWeights u b : ℝ≥0∞) :=
  finiteProbMeasure_singleton _ _

/-- Bayesian model for the Million Dollar Draw urn problem. -/
def urnModel : BayesianModel urnObj ballObj := ⟨urnPrior, urnSampling⟩

/-- Marginal probability of drawing a blue ball: $P_B(\{b\}) = 23 / 40$. -/
theorem urn_marginal_blue :
    CondProbCat.toMeasure urnModel.marginalData {false} = 23 / 40 := by
  rw [BayesianModel.marginalData_def]
  change CondProbCat.toMeasure (urnPrior ≫ urnSampling) {false} = 23 / 40
  rw [comp_countable_apply_singleton (α := Fin 2) (β := Bool), tsum_fintype, Fin.sum_univ_two,
    urnPrior_apply, urnPrior_apply, urnSampling_apply, urnSampling_apply,
    show (23 / 40 : ℝ≥0∞) = ((23 / 40 : ℝ≥0) : ℝ≥0∞) by
      rw [ENNReal.coe_div (by norm_num)]; norm_num]
  simp only [urnSamplingWeights]; norm_cast; norm_num

/-- Marginal probability of drawing a red ball: $P_B(\{r\}) = 17 / 40$. -/
theorem urn_marginal_red :
    CondProbCat.toMeasure urnModel.marginalData {true} = 17 / 40 := by
  rw [BayesianModel.marginalData_def]
  change CondProbCat.toMeasure (urnPrior ≫ urnSampling) {true} = 17 / 40
  rw [comp_countable_apply_singleton (α := Fin 2) (β := Bool), tsum_fintype, Fin.sum_univ_two,
    urnPrior_apply, urnPrior_apply, urnSampling_apply, urnSampling_apply,
    show (17 / 40 : ℝ≥0∞) = ((17 / 40 : ℝ≥0) : ℝ≥0∞) by
      rw [ENNReal.coe_div (by norm_num)]; norm_num]
  simp only [urnSamplingWeights]; norm_cast; norm_num

/-- Exact joint distribution values $J(\{(u, b)\})$ for the urn model. -/
theorem urn_joint_values :
    CondProbCat.toMeasure urnModel.jointDist {(0, false)} = 1 / 5 ∧
    CondProbCat.toMeasure urnModel.jointDist {(1, false)} = 3 / 8 ∧
    CondProbCat.toMeasure urnModel.jointDist {(0, true)} = 3 / 10 ∧
    CondProbCat.toMeasure urnModel.jointDist {(1, true)} = 1 / 8 := by
  simp only [BayesianModel.jointDist_def]
  change CondProbCat.toMeasure (CondProbCat.jointOfLeftCond urnPrior urnSampling) {(0, false)} = _ ∧
    CondProbCat.toMeasure (CondProbCat.jointOfLeftCond urnPrior urnSampling) {(1, false)} = _ ∧
    CondProbCat.toMeasure (CondProbCat.jointOfLeftCond urnPrior urnSampling) {(0, true)} = _ ∧
    CondProbCat.toMeasure (CondProbCat.jointOfLeftCond urnPrior urnSampling) {(1, true)} = _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [jointOfLeftCond_finite_apply_singleton (α := Fin 2) (β := Bool),
      urnPrior_apply, urnSampling_apply]
    simp only [urnSamplingWeights]
    rw [show (1 / 5 : ℝ≥0∞) = ((1 / 5 : ℝ≥0) : ℝ≥0∞) by
      rw [ENNReal.coe_div (by norm_num)]; norm_num]
    norm_cast; norm_num
  · rw [jointOfLeftCond_finite_apply_singleton (α := Fin 2) (β := Bool),
      urnPrior_apply, urnSampling_apply]
    simp only [urnSamplingWeights]
    rw [show (3 / 8 : ℝ≥0∞) = ((3 / 8 : ℝ≥0) : ℝ≥0∞) by
      rw [ENNReal.coe_div (by norm_num)]; norm_num]
    norm_cast; norm_num
  · rw [jointOfLeftCond_finite_apply_singleton (α := Fin 2) (β := Bool),
      urnPrior_apply, urnSampling_apply]
    simp only [urnSamplingWeights]
    rw [show (3 / 10 : ℝ≥0∞) = ((3 / 10 : ℝ≥0) : ℝ≥0∞) by
      rw [ENNReal.coe_div (by norm_num)]; norm_num]
    norm_cast; norm_num
  · rw [jointOfLeftCond_finite_apply_singleton (α := Fin 2) (β := Bool),
      urnPrior_apply, urnSampling_apply]
    simp only [urnSamplingWeights]
    rw [show (1 / 8 : ℝ≥0∞) = ((1 / 8 : ℝ≥0) : ℝ≥0∞) by
      rw [ENNReal.coe_div (by norm_num)]; norm_num]
    norm_cast; norm_num

private def urnInferenceWeights (b : Bool) (u : Fin 2) : ℝ≥0 :=
  if b then (if u = 0 then 12 / 17 else 5 / 17) else (if u = 0 then 8 / 23 else 15 / 23)

private lemma urnInferenceWeights_sum (b : Bool) : HasSum (urnInferenceWeights b) 1 :=
  hasSum_of_sum_eq_one <| by cases b <;> simp [Fin.sum_univ_two, urnInferenceWeights] <;> norm_num

/-- Inference map $\mathcal{I} : B \to U$ for the urn model. -/
def urnInference : ballObj ⟶ urnObj :=
  finiteKernelArrow urnInferenceWeights urnInferenceWeights_sum

private lemma urnInference_apply (b : Bool) (u : Fin 2) :
    urnInference.kernel b {u} = (urnInferenceWeights b u : ℝ≥0∞) :=
  finiteProbMeasure_singleton _ _

/-- Verification that `urnInference` satisfies Bayes' rule (`IsInferenceMap`) for `urnModel`. -/
theorem urn_isInferenceMap : urnModel.IsInferenceMap urnInference := by
  rw [BayesianModel.isInferenceMap_iff_countable]
  intro u b; change Fin 2 at u; change Bool at b
  refine ⟨?_, ?_⟩
  · dsimp only [urnModel]; rw [BayesianModel.jointDist_def,
      jointOfLeftCond_finite_apply_singleton (α := Fin 2) (β := Bool), mul_comm]
  · have hmb' : CondProbCat.toMeasure urnModel.marginalData {false} =
        ((23 / 40 : ℝ≥0) : ℝ≥0∞) := by
      rw [urn_marginal_blue, ENNReal.coe_div (by norm_num)]; norm_num
    have hmr' : CondProbCat.toMeasure urnModel.marginalData {true} =
        ((17 / 40 : ℝ≥0) : ℝ≥0∞) := by
      rw [urn_marginal_red, ENNReal.coe_div (by norm_num)]; norm_num
    rw [BayesianModel.jointDist_def]
    change CondProbCat.toMeasure (CondProbCat.jointOfLeftCond urnPrior urnSampling) {(u, b)} =
      urnInference.kernel b {u} * CondProbCat.toMeasure urnModel.marginalData {b}
    rw [jointOfLeftCond_finite_apply_singleton (α := Fin 2) (β := Bool),
      urnPrior_apply, urnSampling_apply, urnInference_apply]
    cases b
    · rw [hmb']; fin_cases u <;>
        simp only [urnSamplingWeights, urnInferenceWeights] <;>
        exact nnreal_mul_coe_eq (by norm_num)
    · rw [hmr']; fin_cases u <;>
        simp only [urnSamplingWeights, urnInferenceWeights] <;>
        exact nnreal_mul_coe_eq (by norm_num)

/-- Uniqueness of `urnInference` as an inference map for `urnModel`. -/
theorem urn_inference_unique {I : ballObj ⟶ urnObj} (hI : urnModel.IsInferenceMap I) :
    I = urnInference := by
  refine isInferenceMap_unique_of_marginal_pos urnModel urn_isInferenceMap hI fun b ↦ ?_
  cases b
  · rw [urn_marginal_blue]; exact ENNReal.div_ne_zero.mpr ⟨by norm_num, by simp⟩
  · rw [urn_marginal_red]; exact ENNReal.div_ne_zero.mpr ⟨by norm_num, by simp⟩

/-- Posterior probabilities of Urn 1 and Urn 2 given blue or red. -/
theorem urn_inference_values :
    urnInference.kernel false {0} = 8 / 23 ∧ urnInference.kernel false {1} = 15 / 23 ∧
    urnInference.kernel true {0} = 12 / 17 ∧ urnInference.kernel true {1} = 5 / 17 := by
  rw [urnInference_apply, urnInference_apply, urnInference_apply, urnInference_apply]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [urnInferenceWeights]

private def urnSecondWeights (p : Fin 2 × Bool) (b₂ : Bool) : ℝ≥0 :=
  if p.1 = 0 then (if p.2 then (1 / 2) else (if b₂ then 3 / 4 else 1 / 4))
  else (if p.2 then (if b₂ then 0 else 1) else (if b₂ then 1 / 3 else 2 / 3))

private lemma urnSecondWeights_sum (p : Fin 2 × Bool) : HasSum (urnSecondWeights p) 1 :=
  hasSum_of_sum_eq_one <| by
    rcases p with ⟨u, b₁⟩
    fin_cases u <;> cases b₁ <;> simp [urnSecondWeights] <;> norm_num

/-- Second-draw conditional $\mathcal{S}_2 : U \times B_1 \to B_2$ from the same urn without
replacement. -/
def urnSecondSampling : CondProbCat.prod urnObj ballObj ⟶ ballObj :=
  finiteKernelArrow urnSecondWeights urnSecondWeights_sum

private lemma urnSecondSampling_apply (p : Fin 2 × Bool) (b : Bool) :
    urnSecondSampling.kernel p {b} = (urnSecondWeights p b : ℝ≥0∞) :=
  finiteProbMeasure_singleton _ _

/-- Three-stage prediction joint $K$ on $(U \times B_1) \times B_2$. -/
def urnPredJoint :
    CondProbCat.terminal.{0} ⟶ CondProbCat.prod (CondProbCat.prod urnObj ballObj) ballObj :=
  CondProbCat.jointOfLeftCond urnModel.jointDist urnSecondSampling

/-- Prediction joint probability $K(U \times \{b\} \times \{r\}) = 11 / 40$. -/
theorem urn_pred_blue_red :
    CondProbCat.toMeasure urnPredJoint ((Set.univ ×ˢ {false}) ×ˢ {true}) = 11 / 40 := by
  rw [urnPredJoint, jointOfLeftCond_prod_univ_singleton, Fin.sum_univ_two]
  have ⟨hj0, hj1, _, _⟩ := urn_joint_values
  rw [hj0, hj1, urnSecondSampling_apply, urnSecondSampling_apply]
  have h15 : (1 / 5 : ℝ≥0∞) = ((1 / 5 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  have h38 : (3 / 8 : ℝ≥0∞) = ((3 / 8 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  have h11 : (11 / 40 : ℝ≥0∞) = ((11 / 40 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  rw [h15, h38, h11]; simp only [urnSecondWeights]; norm_cast; norm_num

/-- Prediction joint probability $K(U \times \{b\} \times \{b\}) = 12 / 40$. -/
theorem urn_pred_blue_blue :
    CondProbCat.toMeasure urnPredJoint ((Set.univ ×ˢ {false}) ×ˢ {false}) = 12 / 40 := by
  rw [urnPredJoint, jointOfLeftCond_prod_univ_singleton, Fin.sum_univ_two]
  have ⟨hj0, hj1, _, _⟩ := urn_joint_values
  rw [hj0, hj1, urnSecondSampling_apply, urnSecondSampling_apply]
  have h15 : (1 / 5 : ℝ≥0∞) = ((1 / 5 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  have h38 : (3 / 8 : ℝ≥0∞) = ((3 / 8 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  have h12 : (12 / 40 : ℝ≥0∞) = ((12 / 40 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  rw [h15, h38, h12]; simp only [urnSecondWeights]; norm_cast; norm_num

/-- Conditional probability $\Pr(\{r\} \mid \{b\}) = 11 / 23$ after drawing a blue ball. -/
theorem urn_pred_cond_red_given_blue :
    CondProbCat.toMeasure urnPredJoint ((Set.univ ×ˢ {false}) ×ˢ {true}) /
      CondProbCat.toMeasure urnModel.marginalData {false} = 11 / 23 := by
  rw [urn_pred_blue_red, urn_marginal_blue]
  have h1 : (11 / 40 : ℝ≥0∞) = ((11 / 40 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  have h2 : (23 / 40 : ℝ≥0∞) = ((23 / 40 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  have h3 : (11 / 23 : ℝ≥0∞) = ((11 / 23 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  rw [h1, h2, h3, ← ENNReal.coe_div (by norm_num)]; norm_cast; norm_num

private def urnSwitchWeights (p : Fin 2 × Bool) (b₂ : Bool) : ℝ≥0 :=
  if p.1 = 0 then (if b₂ then 1 / 4 else 3 / 4) else (if b₂ then 3 / 5 else 2 / 5)

private lemma urnSwitchWeights_sum (p : Fin 2 × Bool) : HasSum (urnSwitchWeights p) 1 :=
  hasSum_of_sum_eq_one <| by
    rcases p with ⟨u, _⟩; fin_cases u <;> simp [urnSwitchWeights] <;> norm_num

/-- Switching-urn conditional $\hat{\mathcal{S}}_2 : U \times B_1 \to B_2$ for draw 2. -/
def urnSwitchSampling : CondProbCat.prod urnObj ballObj ⟶ ballObj :=
  finiteKernelArrow urnSwitchWeights urnSwitchWeights_sum

private lemma urnSwitchSampling_apply (p : Fin 2 × Bool) (b : Bool) :
    urnSwitchSampling.kernel p {b} = (urnSwitchWeights p b : ℝ≥0∞) :=
  finiteProbMeasure_singleton _ _

/-- Decision joint $\hat{K}$ on $(U \times B_1) \times B_2$ when switching urns on draw 2. -/
def urnSwitchJoint :
    CondProbCat.terminal.{0} ⟶ CondProbCat.prod (CondProbCat.prod urnObj ballObj) ballObj :=
  CondProbCat.jointOfLeftCond urnModel.jointDist urnSwitchSampling

/-- Switching joint probability $\hat{K}(U \times \{b\} \times \{r\}) = 11 / 40$. -/
theorem urn_switch_blue_red :
    CondProbCat.toMeasure urnSwitchJoint ((Set.univ ×ˢ {false}) ×ˢ {true}) = 11 / 40 := by
  rw [urnSwitchJoint, jointOfLeftCond_prod_univ_singleton, Fin.sum_univ_two]
  have ⟨hj0, hj1, _, _⟩ := urn_joint_values
  rw [hj0, hj1, urnSwitchSampling_apply, urnSwitchSampling_apply]
  have h15 : (1 / 5 : ℝ≥0∞) = ((1 / 5 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  have h38 : (3 / 8 : ℝ≥0∞) = ((3 / 8 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  have h11 : (11 / 40 : ℝ≥0∞) = ((11 / 40 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  rw [h15, h38, h11]; simp only [urnSwitchWeights]; norm_cast; norm_num

/-- Switching joint probability $\hat{K}(U \times \{b\} \times \{b\}) = 12 / 40$. -/
theorem urn_switch_blue_blue :
    CondProbCat.toMeasure urnSwitchJoint ((Set.univ ×ˢ {false}) ×ˢ {false}) = 12 / 40 := by
  rw [urnSwitchJoint, jointOfLeftCond_prod_univ_singleton, Fin.sum_univ_two]
  have ⟨hj0, hj1, _, _⟩ := urn_joint_values
  rw [hj0, hj1, urnSwitchSampling_apply, urnSwitchSampling_apply]
  have h15 : (1 / 5 : ℝ≥0∞) = ((1 / 5 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  have h38 : (3 / 8 : ℝ≥0∞) = ((3 / 8 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  have h12 : (12 / 40 : ℝ≥0∞) = ((12 / 40 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  rw [h15, h38, h12]; simp only [urnSwitchWeights]; norm_cast; norm_num

/-- Switching urns yields the exact same draw-2 odds as staying. -/
theorem urn_switch_eq_stay :
    CondProbCat.toMeasure urnSwitchJoint ((Set.univ ×ˢ {false}) ×ˢ {true}) =
      CondProbCat.toMeasure urnPredJoint ((Set.univ ×ˢ {false}) ×ˢ {true}) ∧
    CondProbCat.toMeasure urnSwitchJoint ((Set.univ ×ˢ {false}) ×ˢ {false}) =
      CondProbCat.toMeasure urnPredJoint ((Set.univ ×ˢ {false}) ×ˢ {false}) :=
  ⟨urn_switch_blue_red.trans urn_pred_blue_red.symm,
    urn_switch_blue_blue.trans urn_pred_blue_blue.symm⟩

end UrnExample

/-! ### 3. Example 5: The Three-Card Problem -/

section ThreeCardExample

/-- Card space $C = \{0, 1, 2\}$ (RR, RG, GG) for the three-card model. -/
abbrev cardObj : CondProbCat.{0} := CondProbCat.of (Fin 3)

/-- Face color space $F = \{\mathrm{false}, \mathrm{true}\}$ (red, green) for the three-card model.
-/
abbrev faceObj : CondProbCat.{0} := CondProbCat.of Bool

/-- Uniform prior $P_C = \frac{1}{3}(\delta_0 + \delta_1 + \delta_2)$. -/
def cardPrior : CondProbCat.terminal.{0} ⟶ cardObj :=
  finiteProbArrow (Fin 3) (fun _ ↦ (1 / 3 : ℝ≥0)) (hasSum_of_sum_eq_one (by simp))

private lemma cardPrior_apply (c : Fin 3) :
    CondProbCat.toMeasure cardPrior {c} = ((1 / 3 : ℝ≥0) : ℝ≥0∞) :=
  finiteProbMeasure_singleton _ _

private def cardSamplingWeights (c : Fin 3) (f : Bool) : ℝ≥0 :=
  if c = 0 then (if f then 0 else 1)
  else if c = 1 then 1 / 2
  else (if f then 1 else 0)

private lemma cardSamplingWeights_sum (c : Fin 3) : HasSum (cardSamplingWeights c) 1 :=
  hasSum_of_sum_eq_one <| by fin_cases c <;> simp [cardSamplingWeights]

/-- Sampling distribution $\mathcal{S} : C \to F$ exposing one face uniformly at random. -/
def cardSampling : cardObj ⟶ faceObj :=
  finiteKernelArrow cardSamplingWeights cardSamplingWeights_sum

private lemma cardSampling_apply (c : Fin 3) (f : Bool) :
    cardSampling.kernel c {f} = (cardSamplingWeights c f : ℝ≥0∞) :=
  finiteProbMeasure_singleton _ _

/-- Bayesian model for the three-card problem. -/
def threeCardModel : BayesianModel cardObj faceObj := ⟨cardPrior, cardSampling⟩

/-- Exact joint distribution values $J(\{(c, f)\})$ for the three-card model. -/
theorem threeCard_joint_values :
    CondProbCat.toMeasure threeCardModel.jointDist {(0, false)} = 1 / 3 ∧
    CondProbCat.toMeasure threeCardModel.jointDist {(0, true)} = 0 ∧
    CondProbCat.toMeasure threeCardModel.jointDist {(1, false)} = 1 / 6 ∧
    CondProbCat.toMeasure threeCardModel.jointDist {(1, true)} = 1 / 6 ∧
    CondProbCat.toMeasure threeCardModel.jointDist {(2, false)} = 0 ∧
    CondProbCat.toMeasure threeCardModel.jointDist {(2, true)} = 1 / 3 := by
  simp only [BayesianModel.jointDist_def]
  change CondProbCat.toMeasure
      (CondProbCat.jointOfLeftCond cardPrior cardSampling) {(0, false)} = _ ∧
    CondProbCat.toMeasure (CondProbCat.jointOfLeftCond cardPrior cardSampling) {(0, true)} = _ ∧
    CondProbCat.toMeasure (CondProbCat.jointOfLeftCond cardPrior cardSampling) {(1, false)} = _ ∧
    CondProbCat.toMeasure (CondProbCat.jointOfLeftCond cardPrior cardSampling) {(1, true)} = _ ∧
    CondProbCat.toMeasure (CondProbCat.jointOfLeftCond cardPrior cardSampling) {(2, false)} = _ ∧
    CondProbCat.toMeasure (CondProbCat.jointOfLeftCond cardPrior cardSampling) {(2, true)} = _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [jointOfLeftCond_finite_apply_singleton (α := Fin 3) (β := Bool),
      cardPrior_apply, cardSampling_apply]
    simp [cardSamplingWeights]
  · rw [jointOfLeftCond_finite_apply_singleton (α := Fin 3) (β := Bool),
      cardPrior_apply, cardSampling_apply]
    simp [cardSamplingWeights]
  · rw [jointOfLeftCond_finite_apply_singleton (α := Fin 3) (β := Bool),
      cardPrior_apply, cardSampling_apply]
    simp only [cardSamplingWeights]
    rw [show (1 / 6 : ℝ≥0∞) = ((1 / 6 : ℝ≥0) : ℝ≥0∞) by
      rw [ENNReal.coe_div (by norm_num)]; norm_num]
    norm_cast; norm_num
  · rw [jointOfLeftCond_finite_apply_singleton (α := Fin 3) (β := Bool),
      cardPrior_apply, cardSampling_apply]
    simp only [cardSamplingWeights]
    rw [show (1 / 6 : ℝ≥0∞) = ((1 / 6 : ℝ≥0) : ℝ≥0∞) by
      rw [ENNReal.coe_div (by norm_num)]; norm_num]
    norm_cast; norm_num
  · rw [jointOfLeftCond_finite_apply_singleton (α := Fin 3) (β := Bool),
      cardPrior_apply, cardSampling_apply]
    simp [cardSamplingWeights]
  · rw [jointOfLeftCond_finite_apply_singleton (α := Fin 3) (β := Bool),
      cardPrior_apply, cardSampling_apply]
    simp [cardSamplingWeights]

/-- Marginal face probabilities $P_F(\{r\}) = P_F(\{g\}) = 1 / 2$. -/
theorem threeCard_marginal_values :
    CondProbCat.toMeasure threeCardModel.marginalData {false} = 1 / 2 ∧
    CondProbCat.toMeasure threeCardModel.marginalData {true} = 1 / 2 := by
  rw [BayesianModel.marginalData_def]
  change CondProbCat.toMeasure (cardPrior ≫ cardSampling) {false} = 1 / 2 ∧
    CondProbCat.toMeasure (cardPrior ≫ cardSampling) {true} = 1 / 2
  constructor <;>
    (rw [comp_countable_apply_singleton (α := Fin 3) (β := Bool), tsum_fintype,
      Fin.sum_univ_three, cardPrior_apply, cardPrior_apply, cardPrior_apply,
      cardSampling_apply, cardSampling_apply, cardSampling_apply]
     simp only [cardSamplingWeights]
     rw [show (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) by
       rw [ENNReal.coe_div (by norm_num)]; norm_num]
     norm_cast; norm_num)

private def cardInferenceWeights (f : Bool) (c : Fin 3) : ℝ≥0 :=
  if f then (if c = 1 then 1 / 3 else if c = 2 then 2 / 3 else 0)
  else (if c = 0 then 2 / 3 else if c = 1 then 1 / 3 else 0)

private lemma cardInferenceWeights_sum (f : Bool) : HasSum (cardInferenceWeights f) 1 :=
  hasSum_of_sum_eq_one <| by
    cases f <;> simp [Fin.sum_univ_three, cardInferenceWeights] <;> norm_num

/-- Inference map $\mathcal{I} : F \to C$ for the three-card model. -/
def cardInference : faceObj ⟶ cardObj :=
  finiteKernelArrow cardInferenceWeights cardInferenceWeights_sum

private lemma cardInference_apply (f : Bool) (c : Fin 3) :
    cardInference.kernel f {c} = (cardInferenceWeights f c : ℝ≥0∞) :=
  finiteProbMeasure_singleton _ _

/-- Verification that `cardInference` satisfies Bayes' rule for `threeCardModel`. -/
theorem threeCard_isInferenceMap : threeCardModel.IsInferenceMap cardInference := by
  rw [BayesianModel.isInferenceMap_iff_countable]
  intro c f; change Fin 3 at c; change Bool at f
  refine ⟨?_, ?_⟩
  · dsimp only [threeCardModel]; rw [BayesianModel.jointDist_def,
      jointOfLeftCond_finite_apply_singleton (α := Fin 3) (β := Bool), mul_comm]
  · have hm0' : CondProbCat.toMeasure threeCardModel.marginalData {false} =
        ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
      rw [threeCard_marginal_values.1, ENNReal.coe_div (by norm_num)]; norm_num
    have hm1' : CondProbCat.toMeasure threeCardModel.marginalData {true} =
        ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
      rw [threeCard_marginal_values.2, ENNReal.coe_div (by norm_num)]; norm_num
    rw [BayesianModel.jointDist_def]
    change CondProbCat.toMeasure (CondProbCat.jointOfLeftCond cardPrior cardSampling) {(c, f)} =
      cardInference.kernel f {c} * CondProbCat.toMeasure threeCardModel.marginalData {f}
    rw [jointOfLeftCond_finite_apply_singleton (α := Fin 3) (β := Bool),
      cardPrior_apply, cardSampling_apply, cardInference_apply]
    cases f
    · rw [hm0']; fin_cases c <;>
        simp only [cardSamplingWeights, cardInferenceWeights] <;>
        exact nnreal_mul_coe_eq (by norm_num)
    · rw [hm1']; fin_cases c <;>
        simp only [cardSamplingWeights, cardInferenceWeights] <;>
        exact nnreal_mul_coe_eq (by norm_num)

/-- Uniqueness of `cardInference` as an inference map for `threeCardModel`. -/
theorem threeCard_inference_unique {I : faceObj ⟶ cardObj}
    (hI : threeCardModel.IsInferenceMap I) : I = cardInference := by
  refine isInferenceMap_unique_of_marginal_pos threeCardModel threeCard_isInferenceMap hI fun f ↦ ?_
  obtain ⟨hm0, hm1⟩ := threeCard_marginal_values
  cases f
  · rw [hm0]; exact ENNReal.div_ne_zero.mpr ⟨by norm_num, by simp⟩
  · rw [hm1]; exact ENNReal.div_ne_zero.mpr ⟨by norm_num, by simp⟩

private def cardFlipWeights (p : Fin 3 × Bool) (f₂ : Bool) : ℝ≥0 :=
  if p.1 = 1 then (if f₂ = !p.2 then 1 else 0) else (if f₂ = p.2 then 1 else 0)

private lemma cardFlipWeights_sum (p : Fin 3 × Bool) : HasSum (cardFlipWeights p) 1 :=
  hasSum_of_sum_eq_one <| by
    rcases p with ⟨c, f₁⟩; fin_cases c <;> cases f₁ <;> simp [cardFlipWeights]

/-- Deterministic flip conditional $\mathcal{S}_2 : C \times F_1 \to F_2$ revealing the opposite
face of the drawn card. -/
def cardFlipSampling : CondProbCat.prod cardObj faceObj ⟶ faceObj :=
  finiteKernelArrow cardFlipWeights cardFlipWeights_sum

private lemma cardFlipSampling_apply (p : Fin 3 × Bool) (f : Bool) :
    cardFlipSampling.kernel p {f} = (cardFlipWeights p f : ℝ≥0∞) :=
  finiteProbMeasure_singleton _ _

private def cardFlipAltWeights (p : Fin 3 × Bool) (f₂ : Bool) : ℝ≥0 :=
  if p = (0, true) then (if f₂ then 0 else 1)
  else if p = (2, false) then (if f₂ then 1 else 0)
  else cardFlipWeights p f₂

private lemma cardFlipAltWeights_sum (p : Fin 3 × Bool) : HasSum (cardFlipAltWeights p) 1 :=
  hasSum_of_sum_eq_one <| by
    rcases p with ⟨c, f₁⟩
    fin_cases c <;> cases f₁ <;> simp [cardFlipAltWeights, cardFlipWeights]

/-- Alternative flip conditional differing on the $J$-null pairs `(0, true)` and `(2, false)`. -/
def cardFlipAltSampling : CondProbCat.prod cardObj faceObj ⟶ faceObj :=
  finiteKernelArrow cardFlipAltWeights cardFlipAltWeights_sum

private lemma cardFlipAltSampling_apply (p : Fin 3 × Bool) (f : Bool) :
    cardFlipAltSampling.kernel p {f} = (cardFlipAltWeights p f : ℝ≥0∞) :=
  finiteProbMeasure_singleton _ _

/-- Any conditional kernel agreeing with `cardFlipSampling` on the positive-probability pairs
agrees $J$-almost everywhere and induces the same joint distribution on $(C \times F_1) \times F_2$.
-/
theorem threeCard_null_ae_eq (S₂ : CondProbCat.prod cardObj faceObj ⟶ faceObj)
    (h00 : S₂.kernel (0, false) = cardFlipSampling.kernel (0, false))
    (h10 : S₂.kernel (1, false) = cardFlipSampling.kernel (1, false))
    (h11 : S₂.kernel (1, true) = cardFlipSampling.kernel (1, true))
    (h21 : S₂.kernel (2, true) = cardFlipSampling.kernel (2, true)) :
    S₂.kernel =ᵐ[CondProbCat.toMeasure threeCardModel.jointDist] cardFlipSampling.kernel ∧
    CondProbCat.jointOfLeftCond threeCardModel.jointDist S₂ =
      CondProbCat.jointOfLeftCond threeCardModel.jointDist cardFlipSampling := by
  have ⟨_, hj0t, _, _, hj2f, _⟩ := threeCard_joint_values
  have hae : S₂.kernel =ᵐ[CondProbCat.toMeasure threeCardModel.jointDist]
      cardFlipSampling.kernel := by
    rw [Filter.EventuallyEq, ae_iff_of_countable]
    rintro ⟨c, f₁⟩ hpos
    fin_cases c <;> cases f₁
    · exact h00
    · exact absurd hj0t hpos
    · exact h10
    · exact h11
    · exact absurd hj2f hpos
    · exact h21
  have := S₂.isMarkovKernel; have := cardFlipSampling.isMarkovKernel
  refine ⟨hae, CondProbCat.toMeasure_injective ?_⟩
  rw [CondProbCat.toMeasure_jointOfLeftCond, CondProbCat.toMeasure_jointOfLeftCond]
  exact Measure.compProd_congr hae

/-- `cardFlipAltSampling` differs from `cardFlipSampling` yet produces the exact same prediction
joint distribution. -/
theorem threeCard_alt_joint_ne_and_eq :
    cardFlipAltSampling ≠ cardFlipSampling ∧
    CondProbCat.jointOfLeftCond threeCardModel.jointDist cardFlipAltSampling =
      CondProbCat.jointOfLeftCond threeCardModel.jointDist cardFlipSampling := by
  refine ⟨fun hEq ↦ ?_, (threeCard_null_ae_eq cardFlipAltSampling ?_ ?_ ?_ ?_).2⟩
  · have h0 := congrArg (fun k : CondProbCat.prod cardObj faceObj ⟶ faceObj ↦
      k.kernel (0, true) {false}) hEq
    rw [cardFlipAltSampling_apply, cardFlipSampling_apply] at h0
    simp [cardFlipAltWeights, cardFlipWeights] at h0
  all_goals (
    refine Measure.ext_of_singleton fun b ↦ ?_
    rw [cardFlipAltSampling_apply, cardFlipSampling_apply]
    simp [cardFlipAltWeights])

/-- Exact three-card prediction values: $K(C \times \{r\} \times \{r\}) = 1/3$,
$K(C \times \{r\} \times \{g\}) = 1/6$, and $\Pr(\{r\} \mid \{r\}) = 2/3$. -/
theorem threeCard_pred_values :
    let K := CondProbCat.jointOfLeftCond threeCardModel.jointDist cardFlipSampling
    CondProbCat.toMeasure K ((Set.univ ×ˢ {false}) ×ˢ {false}) = 1 / 3 ∧
    CondProbCat.toMeasure K ((Set.univ ×ˢ {false}) ×ˢ {true}) = 1 / 6 ∧
    CondProbCat.toMeasure K ((Set.univ ×ˢ {false}) ×ˢ {false}) /
      CondProbCat.toMeasure threeCardModel.marginalData {false} = 2 / 3 := by
  intro K
  have ⟨hj0, _, hj1, _, hj2, _⟩ := threeCard_joint_values
  have ⟨hm0, _⟩ := threeCard_marginal_values
  have hK0 : CondProbCat.toMeasure K ((Set.univ ×ˢ {false}) ×ˢ {false}) = 1 / 3 := by
    rw [show K = CondProbCat.jointOfLeftCond threeCardModel.jointDist cardFlipSampling from rfl,
      jointOfLeftCond_prod_univ_singleton, Fin.sum_univ_three, hj0, hj1, hj2,
      cardFlipSampling_apply, cardFlipSampling_apply, cardFlipSampling_apply]
    simp [cardFlipWeights]
  have hK1 : CondProbCat.toMeasure K ((Set.univ ×ˢ {false}) ×ˢ {true}) = 1 / 6 := by
    rw [show K = CondProbCat.jointOfLeftCond threeCardModel.jointDist cardFlipSampling from rfl,
      jointOfLeftCond_prod_univ_singleton, Fin.sum_univ_three, hj0, hj1, hj2,
      cardFlipSampling_apply, cardFlipSampling_apply, cardFlipSampling_apply]
    simp [cardFlipWeights]
  refine ⟨hK0, hK1, ?_⟩
  have h13 : (1 / 3 : ℝ≥0∞) = ((1 / 3 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  have h12 : (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  have h23 : (2 / 3 : ℝ≥0∞) = ((2 / 3 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  rw [hK0, hm0, h13, h12, h23, ← ENNReal.coe_div (by norm_num)]
  norm_cast; norm_num

end ThreeCardExample

/-! ### 4. Example 6: The Monty Hall Problem -/

section MontyHallExample

/-- Door space $D = C = O = \{0, 1, 2\}$ (corresponding to curtains $1, 2, 3$) for Monty Hall. -/
abbrev doorObj : CondProbCat.{0} := CondProbCat.of (Fin 3)

/-- Uniform prize prior $P_D = \frac{1}{3}(\delta_0 + \delta_1 + \delta_2)$. -/
def montyPrizePrior : CondProbCat.terminal.{0} ⟶ doorObj :=
  finiteProbArrow (Fin 3) (fun _ ↦ (1 / 3 : ℝ≥0)) (hasSum_of_sum_eq_one (by simp))

/-- Deterministic selection $P_C = \delta_0$ (contestant chooses curtain 1). -/
def montyChoicePrior : CondProbCat.terminal.{0} ⟶ doorObj :=
  finiteProbArrow (Fin 3) (fun c ↦ if c = 0 then (1 : ℝ≥0) else 0)
    (hasSum_of_sum_eq_one (by simp))

/-- Product prior $P_D \otimes P_C : 1 \to D \times C$. -/
def montyPrior : CondProbCat.terminal.{0} ⟶ CondProbCat.prod doorObj doorObj :=
  CondProbCat.tensorProd montyPrizePrior montyChoicePrior

private lemma montyPrior_apply (p : Fin 3 × Fin 3) :
    CondProbCat.toMeasure montyPrior {p} =
      ((1 / 3 : ℝ≥0) : ℝ≥0∞) * (((if p.2 = 0 then (1 : ℝ≥0) else 0) : ℝ≥0) : ℝ≥0∞) := by
  rw [montyPrior, tensorProd_finite_apply_singleton, montyPrizePrior, montyChoicePrior,
    toMeasure_finiteProbArrow_singleton, toMeasure_finiteProbArrow_singleton]

private def montySamplingWeights (p : Fin 3 × Fin 3) (k : Fin 3) : ℝ≥0 :=
  if p.1 = p.2 then (if k = p.2 then 0 else 1 / 2)
  else (if k ≠ p.1 ∧ k ≠ p.2 then 1 else 0)

private lemma montySamplingWeights_sum (p : Fin 3 × Fin 3) :
    HasSum (montySamplingWeights p) 1 :=
  hasSum_of_sum_eq_one <| by
    rcases p with ⟨i, j⟩
    rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [montySamplingWeights] <;> norm_num

/-- Completed symmetric Monty Hall sampling kernel $\mathcal{S} : D \times C \to O$. -/
def montySampling : CondProbCat.prod doorObj doorObj ⟶ doorObj :=
  finiteKernelArrow montySamplingWeights montySamplingWeights_sum

private lemma montySampling_apply (p : Fin 3 × Fin 3) (k : Fin 3) :
    montySampling.kernel p {k} = (montySamplingWeights p k : ℝ≥0∞) :=
  finiteProbMeasure_singleton _ _

/-- Bayesian model for the Monty Hall problem. -/
def montyModel : BayesianModel (CondProbCat.prod doorObj doorObj) doorObj :=
  ⟨montyPrior, montySampling⟩

/-- Marginal probabilities of the opened door: $P_O(\{0\}) = 0$ and $P_O(\{1\}) = P_O(\{2\}) = 1/2$.
-/
theorem monty_marginal_values :
    CondProbCat.toMeasure montyModel.marginalData {0} = 0 ∧
    CondProbCat.toMeasure montyModel.marginalData {1} = 1 / 2 ∧
    CondProbCat.toMeasure montyModel.marginalData {2} = 1 / 2 := by
  have hmarg : ∀ k : Fin 3, CondProbCat.toMeasure montyModel.marginalData {k} =
      ∑ p : Fin 3 × Fin 3, CondProbCat.toMeasure montyPrior {p} * montySampling.kernel p {k} :=
    fun k ↦ by
      dsimp only [montyModel]
      rw [BayesianModel.marginalData_def,
        comp_countable_apply_singleton (α := Fin 3 × Fin 3) (β := Fin 3)
          montyPrior montySampling k, tsum_fintype]
  have hterm : ∀ i j k : Fin 3,
      CondProbCat.toMeasure montyPrior {(i, j)} * montySampling.kernel (i, j) {k} =
        (((1 / 3 : ℝ≥0) * (if j = 0 then 1 else 0) *
          montySamplingWeights (i, j) k : ℝ≥0) : ℝ≥0∞) := fun i j k ↦ by
    rw [montyPrior_apply, montySampling_apply]; push_cast; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hmarg 0, Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, hterm]; norm_cast; simp [montySamplingWeights]
  · rw [hmarg 1, Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, hterm]
    rw [show (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) by
      rw [ENNReal.coe_div (by norm_num)]; norm_num]
    norm_cast; simp [montySamplingWeights]; norm_num
  · rw [hmarg 2, Fintype.sum_prod_type, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, hterm]
    rw [show (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) by
      rw [ENNReal.coe_div (by norm_num)]; norm_num]
    norm_cast; simp [montySamplingWeights]; norm_num

private def montyInferenceWeights (k : Fin 3) (p : Fin 3 × Fin 3) : ℝ≥0 :=
  if p.2 ≠ 0 then 0
  else if k = 0 then (if p.1 = 0 then 1 else 0)
  else if k = 1 then (if p.1 = 0 then 1 / 3 else if p.1 = 2 then 2 / 3 else 0)
  else (if p.1 = 0 then 1 / 3 else if p.1 = 1 then 2 / 3 else 0)

private lemma montyInferenceWeights_sum (k : Fin 3) :
    HasSum (montyInferenceWeights k) 1 :=
  hasSum_of_sum_eq_one <| by
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three]
    fin_cases k <;> simp [montyInferenceWeights] <;> norm_num

/-- Inference map $\mathcal{I} : O \to D \times C$ for the Monty Hall problem. -/
def montyInference : doorObj ⟶ CondProbCat.prod doorObj doorObj :=
  finiteKernelArrow montyInferenceWeights montyInferenceWeights_sum

private lemma montyInference_apply (k : Fin 3) (p : Fin 3 × Fin 3) :
    montyInference.kernel k {p} = (montyInferenceWeights k p : ℝ≥0∞) :=
  finiteProbMeasure_singleton _ _

/-- Verification that `montyInference` satisfies Bayes' rule (`IsInferenceMap`) for `montyModel`. -/
theorem monty_isInferenceMap : montyModel.IsInferenceMap montyInference := by
  rw [BayesianModel.isInferenceMap_iff_countable]
  rintro ⟨i, j⟩ k
  change Fin 3 at i; change Fin 3 at j; change Fin 3 at k
  refine ⟨?_, ?_⟩
  · dsimp only [montyModel]; rw [BayesianModel.jointDist_def,
      jointOfLeftCond_finite_apply_singleton (α := Fin 3 × Fin 3) (β := Fin 3), mul_comm]
  · have hm0' : CondProbCat.toMeasure montyModel.marginalData {0} =
        ((0 : ℝ≥0) : ℝ≥0∞) := by simpa using monty_marginal_values.1
    have hm1' : CondProbCat.toMeasure montyModel.marginalData {1} =
        ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
      rw [monty_marginal_values.2.1, ENNReal.coe_div (by norm_num)]; norm_num
    have hm2' : CondProbCat.toMeasure montyModel.marginalData {2} =
        ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
      rw [monty_marginal_values.2.2, ENNReal.coe_div (by norm_num)]; norm_num
    rw [BayesianModel.jointDist_def]
    change CondProbCat.toMeasure (CondProbCat.jointOfLeftCond montyPrior montySampling)
        {((i, j), k)} =
      montyInference.kernel k {(i, j)} * CondProbCat.toMeasure montyModel.marginalData {k}
    rw [jointOfLeftCond_finite_apply_singleton (α := Fin 3 × Fin 3) (β := Fin 3),
      montyPrior_apply, montySampling_apply, montyInference_apply]
    fin_cases k <;> dsimp
    · rw [hm0']; fin_cases i <;> fin_cases j <;>
        simp only [montySamplingWeights, montyInferenceWeights] <;>
        exact nnreal_mul_coe_eq (by norm_num)
    · rw [hm1']; fin_cases i <;> fin_cases j <;>
        simp only [montySamplingWeights, montyInferenceWeights] <;>
        exact nnreal_mul_coe_eq (by norm_num)
    · rw [hm2']; fin_cases i <;> fin_cases j <;>
        simp only [montySamplingWeights, montyInferenceWeights] <;>
        exact nnreal_mul_coe_eq (by norm_num)

/-- Posterior given Monty opens curtain `1` (door 2): stay wins `1/3`, switch to `2` wins `2/3`.
-/
theorem monty_inference_open_one :
    montyInference.kernel 1 {(0, 0)} = 1 / 3 ∧
    montyInference.kernel 1 {(2, 0)} = 2 / 3 := by
  rw [montyInference_apply, montyInference_apply]
  refine ⟨?_, ?_⟩ <;> simp [montyInferenceWeights]

/-- Posterior given Monty opens curtain `2` (door 3): stay wins `1/3`, switch to `1` wins `2/3`.
-/
theorem monty_inference_open_two :
    montyInference.kernel 2 {(0, 0)} = 1 / 3 ∧
    montyInference.kernel 2 {(1, 0)} = 2 / 3 := by
  rw [montyInference_apply, montyInference_apply]
  refine ⟨?_, ?_⟩ <;> simp [montyInferenceWeights]

/-- Switching strictly improves winning probability (`2/3 > 1/3`) whenever Monty opens either
non-chosen curtain `1` or `2`. -/
theorem monty_switch_strictly_better :
    montyInference.kernel 1 {(0, 0)} < montyInference.kernel 1 {(2, 0)} ∧
    montyInference.kernel 2 {(0, 0)} < montyInference.kernel 2 {(1, 0)} := by
  rw [monty_inference_open_one.1, monty_inference_open_one.2,
    monty_inference_open_two.1, monty_inference_open_two.2]
  have h13 : (1 / 3 : ℝ≥0∞) = ((1 / 3 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  have h23 : (2 / 3 : ℝ≥0∞) = ((2 / 3 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  have hlt : (1 / 3 : ℝ≥0∞) < 2 / 3 := by
    rw [h13, h23]; exact_mod_cast (by norm_num : (1 / 3 : ℝ≥0) < 2 / 3)
  exact ⟨hlt, hlt⟩

/-- For an observed opened curtain `k ∈ {1, 2}`, the point measurement `δ_k` is absolutely
continuous with respect to `P_O`, so all inference maps for `montyModel` yield the exact same
posterior regardless of their values at the `P_O`-null door `0`. -/
theorem monty_posterior_independent_of_null {k : Fin 3} (hk : k = 1 ∨ k = 2)
    {I' : doorObj ⟶ CondProbCat.prod doorObj doorObj} (hI' : montyModel.IsInferenceMap I') :
    let μk := CondProbCat.distFromUnit doorObj (Measure.dirac k) (isPerfectMeasure_dirac k)
    BayesianModel.posterior I' μk = BayesianModel.posterior montyInference μk := by
  intro μk
  refine montyModel.posterior_eq_of_absolutelyContinuous hI' monty_isInferenceMap ?_
  rw [CondProbCat.toMeasure_distFromUnit]
  refine Measure.AbsolutelyContinuous.mk fun S _ hS0 ↦ ?_
  have hPk_pos : CondProbCat.toMeasure montyModel.marginalData {k} ≠ 0 := by
    obtain ⟨_, hm1, hm2⟩ := monty_marginal_values
    rcases hk with rfl | rfl <;> [rw [hm1]; rw [hm2]] <;>
      exact ENNReal.div_ne_zero.mpr ⟨by norm_num, by simp⟩
  have hk_not_mem : k ∉ S := fun hkS ↦
    hPk_pos (le_zero_iff.mp ((measure_mono (Set.singleton_subset_iff.mpr hkS)).trans_eq hS0))
  simp [hk_not_mem]

end MontyHallExample

end Papers.arxiv_1312_1445
