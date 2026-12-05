module

public import PaperLib.Probability.Filtering.KalmanRecursion
public import PaperLib.Probability.Kernel.PerfectDisintegration
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Conditioning
public import Mathlib.CategoryTheory.Monad.Kleisli
public import Mathlib.MeasureTheory.Category.MeasCat
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.Probability.Kernel.Category.Stoch
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

import Mathlib.CategoryTheory.Discrete.Basic

/-!
# Functorial Stochastic Processes, Hidden Markov Models, and the Giry Monad

Formalizes Sections 9 and 10 of Culbertson and Sturtz,
*Bayesian Machine Learning via Category Theory* (`arXiv:1312.1445v1`, December 2013, Public Domain):

1. **Markov Transformations and Generalized Stochastic Processes (Section 9.1)**:
   `MarkovTransformation`, `markovTransformation_chapmanKolmogorov`, `isTerminalConstUnitStoch`,
   `GeneralizedStochasticProcess`, `GeneralizedStochasticProcess.toMeasure`,
   `GeneralizedStochasticProcess.ofMeasures`, `discreteStochasticProcessEquiv`,
   `GeneralizedStochasticProcess.mapNatTrans`, and the projective-family GP functorial point
   `gaussianProcessFunctorialPoint` (all universe-polymorphic over `Stoch.{u}`).
2. **Hidden Markov Models and Linear-Gaussian Kalman Filtering (Section 9.2)**:
   `hmmPosterior`, `hmmPredictedPrior`, `hmm_bayes_consistency`, `linearGaussStepKernel`,
   `linearGaussStepKernel_comp_multivariateGaussian`, `kalmanPosteriorKernel`,
   `kalmanUpdateMean`, `kalmanPosteriorKernel_apply_eq`, `kalman_observation_isBayesianInverse`,
   and `kalman_filter_predict_step` reusing `KalmanRecursion` and
   `EuclideanSpace.gaussianCondKernel`.
3. **Giry Monad, Mixture Models, and Decision Rules (Section 10)**:
   `stochToKleisliGiry` (`Stoch.{u} ⥤ Kleisli MeasCat.Giry.{u}`), `giryBindProb`,
   `giryMixtureKernel`, `giryMixtureKernel_comp`, the Giry Eilenberg–Moore algebra predicate
   `IsDecisionRule`, `not_isDecisionRule_of_indistinguishable`, `boolPositiveDecisionRule`,
   `isDecisionRule_boolPositive`, `boolMajorityDecisionRule`, and `not_isDecisionRule_boolMajority`.

## Main declarations

All declarations live in `namespace Papers.arxiv_1312_1445`:
- `MarkovTransformation`, `markovTransformation_chapmanKolmogorov`, `isTerminalConstUnitStoch`,
  `GeneralizedStochasticProcess`, `GeneralizedStochasticProcess.constUnitHom`,
  `GeneralizedStochasticProcess.toMeasure`, `GeneralizedStochasticProcess.ofMeasures`,
  `discreteStochasticProcessEquiv`, `GeneralizedStochasticProcess.mapNatTrans`,
  `gaussianProcessFunctorialPoint`
- `hmmPosterior`, `hmmPredictedPrior`, `hmm_bayes_consistency`, `linearGaussStepKernel`,
  `linearGaussStepKernel_comp_multivariateGaussian`, `kalmanPosteriorKernel`, `kalmanUpdateMean`,
  `kalmanPosteriorKernel_apply_eq`, `kalman_observation_isBayesianInverse`,
  `kalman_filter_predict_step`
- `stochToKleisliGiry`, `giryBindProb`, `giryMixtureKernel`, `giryMixtureKernel_comp`,
  `IsDecisionRule`, `not_isDecisionRule_of_indistinguishable`, `boolPositiveDecisionRule`,
  `isDecisionRule_boolPositive`, `boolMajorityDecisionRule`, `not_isDecisionRule_boolMajority`

## Source correspondence

- `bmlvct.tex`:
  - Section 9.1 (Definition 17 Markov transformation, Definition 18 generalized stochastic process,
    functor-category diagrams): `MarkovTransformation`, `markovTransformation_chapmanKolmogorov`,
    `GeneralizedStochasticProcess`, `discreteStochasticProcessEquiv`,
    `GeneralizedStochasticProcess.mapNatTrans`, `gaussianProcessFunctorialPoint`.
  - Section 9.2 (Hidden Markov Model diagram and Kalman filter example): `hmmPosterior`,
    `hmmPredictedPrior`, `hmm_bayes_consistency`, `kalmanPosteriorKernel`,
    `kalman_observation_isBayesianInverse`, `kalman_filter_predict_step`.
  - Section 10 (Giry monad `K(G) ≃ P`, mixture models `ε_X`, Giry Eilenberg–Moore decision
    rules `r`): `stochToKleisliGiry`, `giryBindProb`, `giryMixtureKernel`, `IsDecisionRule`,
    `not_isDecisionRule_of_indistinguishable`, `isDecisionRule_boolPositive`,
    `not_isDecisionRule_boolMajority`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1312_1445

open CategoryTheory Complex Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace CategoryTheory.MonoidalCategory

/-! ### 1. Markov Transformations & Generalized Stochastic Processes (Section 9.1) -/

section MarkovAndGeneralizedProcesses

universe u v w

/-- A **Markov transformation** on a preordered (e.g. linearly ordered) time index `T` is a
functor `T ⥤ Stoch.{u}`. -/
abbrev MarkovTransformation (T : Type v) [Preorder T] := T ⥤ Stoch.{u}

/-- Identity arrow property of a Markov transformation: `F(t ≤ t) = 𝟙 (F t)`. -/
theorem markovTransformation_map_self {T : Type v} [Preorder T]
    (F : MarkovTransformation.{u, v} T) (t : T) :
    F.map (homOfLE (le_refl t)) = 𝟙 (F.obj t) := by
  rw [← F.map_id]; rfl

/-- Composition arrow property of a Markov transformation:
`F(t₁ ≤ t₃) = F(t₁ ≤ t₂) ≫ F(t₂ ≤ t₃)`. -/
theorem markovTransformation_map_comp {T : Type v} [Preorder T]
    (F : MarkovTransformation.{u, v} T) {t₁ t₂ t₃ : T} (h₁₂ : t₁ ≤ t₂) (h₂₃ : t₂ ≤ t₃) :
    F.map (homOfLE (h₁₂.trans h₂₃)) = F.map (homOfLE h₁₂) ≫ F.map (homOfLE h₂₃) := by
  rw [← F.map_comp]; rfl

/-- Chapman–Kolmogorov equation: for any `t₁ ≤ t₂ ≤ t₃`, state `x : (F.obj t₁).obj`, and measurable
set `B ⊆ (F.obj t₃).obj`,
`F_{t₁, t₃}(B | x) = ∫⁻ u, F_{t₂, t₃}(B | u) ∂F_{t₁, t₂}(· | x)`. -/
theorem markovTransformation_chapmanKolmogorov {T : Type v} [Preorder T]
    (F : MarkovTransformation.{u, v} T) {t₁ t₂ t₃ : T} (h₁₂ : t₁ ≤ t₂) (h₂₃ : t₂ ≤ t₃)
    (x : (F.obj t₁).obj) {B : Set (F.obj t₃).obj} (hB : MeasurableSet B) :
    (F.map (homOfLE (h₁₂.trans h₂₃))).hom.hom x B =
      ∫⁻ u, (F.map (homOfLE h₂₃)).hom.hom u B ∂((F.map (homOfLE h₁₂)).hom.hom x) := by
  rw [markovTransformation_map_comp F h₁₂ h₂₃]
  change ((F.map (homOfLE h₂₃)).hom.hom ∘ₖ (F.map (homOfLE h₁₂)).hom.hom) x B = _
  rw [Kernel.comp_apply' _ _ _ hB]

/-- The constant functor `(Functor.const X).obj (𝟙_ Stoch.{u})` is a terminal object in
`X ⥤ Stoch.{u}`. -/
noncomputable def isTerminalConstUnitStoch (X : Type v) [Category.{w} X] :
    Limits.IsTerminal ((Functor.const X).obj (𝟙_ Stoch.{u})) :=
  Limits.IsTerminal.ofUniqueHom
    (fun F ↦ { app := fun x ↦ ComonObj.counit (X := F.obj x) })
    fun F η ↦ by
      ext x : 2
      exact MarkovCategory.eq_discard (F.obj x) (η.app x)

/-- Generalized stochastic process: for any category `X`, a point
`(Functor.const X).obj (𝟙_ Stoch.{u}) ⟶ F` in the functor category `X ⥤ Stoch.{u}`. -/
abbrev GeneralizedStochasticProcess {X : Type v} [Category.{w} X] (F : X ⥤ Stoch.{u}) :=
  (Functor.const X).obj (𝟙_ Stoch.{u}) ⟶ F

namespace GeneralizedStochasticProcess

variable {X : Type v} [Category.{w} X] {F : X ⥤ Stoch.{u}}

/-- Extract the marginal probability measure `μ_t : Measure (F.obj t).obj` of a generalized
stochastic process `μ : 1 ⟶ F`. -/
noncomputable def toMeasure (μ : GeneralizedStochasticProcess F) (t : X) :
    Measure (F.obj t).obj :=
  (μ.app t).hom.hom PUnit.unit

/-- Definitional expansion of `GeneralizedStochasticProcess.toMeasure`. -/
theorem toMeasure_def (μ : GeneralizedStochasticProcess F) (t : X) :
    μ.toMeasure t = (μ.app t).hom.hom PUnit.unit := rfl

/-- Each marginal `μ.toMeasure t` is a probability measure. -/
instance instIsProbabilityMeasureToMeasure (μ : GeneralizedStochasticProcess F) (t : X) :
    IsProbabilityMeasure (μ.toMeasure t) := by
  rw [toMeasure_def]; infer_instance

/-- Markov evolution law: for every morphism `f : t₁ ⟶ t₂` in `X`,
`F(f) ∘ₘ μ_{t₁} = μ_{t₂}`. -/
@[simp, grind =]
theorem toMeasure_map_eq (μ : GeneralizedStochasticProcess F) {t₁ t₂ : X} (f : t₁ ⟶ t₂) :
    (F.map f).hom.hom ∘ₘ μ.toMeasure t₁ = μ.toMeasure t₂ := by
  ext s hs
  have hnat := congrArg (fun k : ((Functor.const X).obj (𝟙_ Stoch.{u})).obj t₁ ⟶ F.obj t₂ ↦
    k.hom.hom PUnit.unit s) (μ.naturality f)
  change ((F.map f).hom.hom ∘ₘ μ.toMeasure t₁) s = μ.toMeasure t₂ s
  rw [Measure.bind_apply hs (F.map f).hom.hom.aemeasurable]
  simpa [toMeasure_def, WideSubcategory.comp_def, SFinKer.comp_hom,
    Kernel.comp_apply' _ _ _ hs] using hnat.symm

/-- Canonical morphism `1 ⟶ Z` in `Stoch.{u}` induced by a probability measure on `Z.obj`. -/
noncomputable def constUnitHom {Z : Stoch.{u}} (ν : Measure Z.obj) [IsProbabilityMeasure ν] :
    (𝟙_ Stoch.{u}) ⟶ Z :=
  ⟨⟨Kernel.const PUnit.{u + 1} ν, Kernel.const.instIsSFiniteKernel⟩,
    Kernel.const.instIsMarkovKernel⟩

/-- Evaluation of `constUnitHom ν` at `PUnit.unit`. -/
theorem constUnitHom_apply {Z : Stoch.{u}} (ν : Measure Z.obj) [IsProbabilityMeasure ν] :
    (constUnitHom ν).hom.hom PUnit.unit = ν := rfl

/-- Construct a `GeneralizedStochasticProcess F` from any compatible family of probability measures.
-/
noncomputable def ofMeasures (μ : ∀ t : X, Measure (F.obj t).obj)
    [∀ t, IsProbabilityMeasure (μ t)]
    (hcompat : ∀ {t₁ t₂ : X} (f : t₁ ⟶ t₂), (F.map f).hom.hom ∘ₘ μ t₁ = μ t₂) :
    GeneralizedStochasticProcess F where
  app t := constUnitHom (μ t)
  naturality {t₁ t₂} f := by
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp]
    ext p s hs
    cases p
    rw [WideSubcategory.comp_def, SFinKer.comp_hom]
    rw [Kernel.comp_apply' _ _ _ hs, constUnitHom_apply, constUnitHom_apply,
      ← Measure.bind_apply hs (F.map f).hom.hom.aemeasurable, hcompat f]

/-- `ofMeasures` recovers the input measure at every `t : X`. -/
@[simp, grind =]
theorem toMeasure_ofMeasures (μ : ∀ t : X, Measure (F.obj t).obj)
    [∀ t, IsProbabilityMeasure (μ t)]
    (hcompat : ∀ {t₁ t₂ : X} (f : t₁ ⟶ t₂), (F.map f).hom.hom ∘ₘ μ t₁ = μ t₂) (t : X) :
    (ofMeasures μ hcompat).toMeasure t = μ t := rfl

/-- Natural transformation transport: any `η : F ⟶ G` pushes a stochastic process `μ : 1 ⟶ F`
to `μ ≫ η : 1 ⟶ G`. -/
noncomputable def mapNatTrans {G : X ⥤ Stoch.{u}} (η : F ⟶ G)
    (μ : GeneralizedStochasticProcess F) : GeneralizedStochasticProcess G :=
  μ ≫ η

/-- Marginal of `μ.mapNatTrans η` at `t` equals `(η.app t) ∘ₘ μ.toMeasure t`. -/
@[simp, grind =]
theorem toMeasure_mapNatTrans {G : X ⥤ Stoch.{u}} (η : F ⟶ G)
    (μ : GeneralizedStochasticProcess F) (t : X) :
    (μ.mapNatTrans η).toMeasure t = (η.app t).hom.hom ∘ₘ μ.toMeasure t := by
  change (μ.app t ≫ η.app t).hom.hom PUnit.unit = _
  ext s hs
  change ((η.app t).hom.hom ∘ₖ (μ.app t).hom.hom) PUnit.unit s =
    ((η.app t).hom.hom ∘ₘ (μ.app t).hom.hom PUnit.unit) s
  rw [Kernel.comp_apply' _ _ _ hs, ← Measure.bind_apply hs (η.app t).hom.hom.aemeasurable]

end GeneralizedStochasticProcess

/-- Discrete specialization: a generalized stochastic process on the constant functor
`Discrete α → Stoch.{u}` with value `Y` is canonically in bijection with `α → ProbabilityMeasure Y`.
-/
noncomputable def discreteStochasticProcessEquiv (α : Type v) (Y : Type u) [MeasurableSpace Y] :
    GeneralizedStochasticProcess (Discrete.functor (fun _ : α ↦ (⟨SFinKer.of Y⟩ : Stoch.{u}))) ≃
      (α → ProbabilityMeasure Y) where
  toFun μ a :=
    ⟨μ.toMeasure ⟨a⟩, GeneralizedStochasticProcess.instIsProbabilityMeasureToMeasure μ ⟨a⟩⟩
  invFun ν :=
    GeneralizedStochasticProcess.ofMeasures
      (F := Discrete.functor (fun _ : α ↦ (⟨SFinKer.of Y⟩ : Stoch.{u})))
      (fun a ↦ (ν a.as : Measure Y))
      fun {t₁ t₂} f ↦ by
        obtain rfl : t₁ = t₂ := Discrete.ext (Discrete.eq_of_hom f)
        obtain rfl : f = 𝟙 t₁ := Subsingleton.elim _ _
        rw [CategoryTheory.Functor.map_id]
        change (Kernel.id : Kernel Y Y) ∘ₘ (ν t₁.as : Measure Y) = (ν t₁.as : Measure Y)
        exact Measure.id_comp
  left_inv μ := by
    ext t p s hs
    cases p
    dsimp [GeneralizedStochasticProcess.ofMeasures, GeneralizedStochasticProcess.toMeasure_def]
    rfl
  right_inv ν := by
    funext a
    apply ProbabilityMeasure.toMeasure_injective
    ext s hs
    dsimp [GeneralizedStochasticProcess.ofMeasures, GeneralizedStochasticProcess.toMeasure_def]
    rfl

/-- Gaussian process as a functorial point: on the opposite poset `(Finset T)ᵒᵖ` (with morphisms
`op I ⟶ op J` for `J ⊆ I`), the projective family `gaussianProjectiveFamily m K` defines a
`GeneralizedStochasticProcess` on the restriction functor. -/
noncomputable def gaussianProcessFunctorialPoint {T : Type u} (m : T → ℝ) {K : T → T → ℝ}
    (hK : IsCovarianceKernel K) :
    let F : (Finset T)ᵒᵖ ⥤ Stoch.{u} :=
      { obj := fun I ↦ ⟨SFinKer.of (I.unop → ℝ)⟩
        map := fun {I J} f ↦
          ⟨⟨Kernel.deterministic (Finset.restrict₂ (π := fun _ : T ↦ ℝ) f.unop.le)
              (Finset.measurable_restrict₂ f.unop.le), inferInstance⟩, inferInstance⟩
        map_id := fun I ↦ by
          ext : 2
          ext x s hs
          change (Kernel.deterministic (Finset.restrict₂ (π := fun _ : T ↦ ℝ) (le_refl I.unop))
            (Finset.measurable_restrict₂ _) x) s = (Kernel.id x) s
          have hres : Finset.restrict₂ (π := fun _ : T ↦ ℝ) (le_refl I.unop) x = x := rfl
          rw [Kernel.deterministic_apply' _ _ hs, Kernel.id_apply, Measure.dirac_apply' _ hs, hres]
          rfl
        map_comp := fun {I J L} f g ↦ by
          ext : 2
          rw [WideSubcategory.comp_def, SFinKer.comp_hom]
          dsimp
          rw [Kernel.deterministic_comp_deterministic]; rfl }
    GeneralizedStochasticProcess F := by
  intro F
  refine GeneralizedStochasticProcess.ofMeasures (F := F)
    (fun I ↦ gaussianProjectiveFamily m K I.unop) ?_
  intro I J f
  rw [Measure.deterministic_comp_eq_map]
  exact (isProjectiveMeasureFamily_gaussianProjectiveFamily m hK I.unop J.unop f.unop.le).symm

end MarkovAndGeneralizedProcesses

/-! ### 2. Hidden Markov Models & Linear-Gaussian Kalman Filtering (Section 9.2) -/

section HiddenMarkovModels

universe u v

/-- Updated HMM posterior measure `μ̂_t = I_t ∘ₘ d_t` at step `t : ℕ`. -/
noncomputable def hmmPosterior {F : ℕ ⥤ Stoch.{u}} {Y : ℕ → Type v}
    [∀ t, MeasurableSpace (Y t)] (I : ∀ t, Kernel (Y t) (F.obj t).obj)
    (d : ∀ t, Measure (Y t)) (t : ℕ) : Measure (F.obj t).obj :=
  I t ∘ₘ d t

/-- `hmmPosterior I d t` is a probability measure whenever `I t` is Markov and `d t` is a
probability measure. -/
instance instIsProbabilityMeasureHmmPosterior {F : ℕ ⥤ Stoch.{u}} {Y : ℕ → Type v}
    [∀ t, MeasurableSpace (Y t)] (I : ∀ t, Kernel (Y t) (F.obj t).obj)
    [∀ t, IsMarkovKernel (I t)] (d : ∀ t, Measure (Y t)) [∀ t, IsProbabilityMeasure (d t)]
    (t : ℕ) : IsProbabilityMeasure (hmmPosterior I d t) := by
  dsimp [hmmPosterior]; infer_instance

/-- Recursive HMM predicted prior sequence `μ₀, F_{0,1} ∘ₘ μ̂₀, F_{1,2} ∘ₘ μ̂₁, ...`. -/
noncomputable def hmmPredictedPrior (F : ℕ ⥤ Stoch.{u}) {Y : ℕ → Type v}
    [∀ t, MeasurableSpace (Y t)] (I : ∀ t, Kernel (Y t) (F.obj t).obj)
    (d : ∀ t, Measure (Y t)) (μ₀ : Measure (F.obj 0).obj) : ∀ t : ℕ, Measure (F.obj t).obj
  | 0 => μ₀
  | t + 1 => (F.map (homOfLE (Nat.le_succ t))).hom.hom ∘ₘ hmmPosterior I d t

/-- `hmmPredictedPrior` preserves probability measures across all steps `t : ℕ`. -/
instance instIsProbabilityMeasureHmmPredictedPrior (F : ℕ ⥤ Stoch.{u}) {Y : ℕ → Type v}
    [∀ t, MeasurableSpace (Y t)] (I : ∀ t, Kernel (Y t) (F.obj t).obj)
    [∀ t, IsMarkovKernel (I t)] (d : ∀ t, Measure (Y t)) [∀ t, IsProbabilityMeasure (d t)]
    (μ₀ : Measure (F.obj 0).obj) [IsProbabilityMeasure μ₀] (t : ℕ) :
    IsProbabilityMeasure (hmmPredictedPrior F I d μ₀ t) := by
  cases t with
  | zero => exact ‹IsProbabilityMeasure μ₀›
  | succ t => dsimp [hmmPredictedPrior]; infer_instance

/-- Bayesian consistency of HMM filtering: whenever `I t` is a Bayesian inverse of `S t` under
`hmmPredictedPrior F I d μ₀ t` and the observation `d t` matches the prior-predictive law
`S t ∘ₘ hmmPredictedPrior F I d μ₀ t`, the posterior equals the prior and the next predicted prior
agrees with the unconditioned Markov pushforward. -/
theorem hmm_bayes_consistency (F : ℕ ⥤ Stoch.{u}) {Y : ℕ → Type v}
    [∀ t, MeasurableSpace (Y t)] (S : ∀ t, Kernel (F.obj t).obj (Y t))
    [∀ t, IsMarkovKernel (S t)] (I : ∀ t, Kernel (Y t) (F.obj t).obj)
    (d : ∀ t, Measure (Y t)) (μ₀ : Measure (F.obj 0).obj) [IsProbabilityMeasure μ₀]
    [∀ t, IsMarkovKernel (I t)] [∀ t, IsProbabilityMeasure (d t)] (t : ℕ)
    (hbayes : IsBayesianInverse (hmmPredictedPrior F I d μ₀ t) (S t) (I t))
    (hobs : d t = S t ∘ₘ hmmPredictedPrior F I d μ₀ t) :
    hmmPosterior I d t = hmmPredictedPrior F I d μ₀ t ∧
      hmmPredictedPrior F I d μ₀ (t + 1) =
        (F.map (homOfLE (Nat.le_succ t))).hom.hom ∘ₘ hmmPredictedPrior F I d μ₀ t := by
  have hpost : hmmPosterior I d t = hmmPredictedPrior F I d μ₀ t := by
    rw [hmmPosterior, hobs]
    exact hbayes.comp_eq_self
  refine ⟨hpost, ?_⟩
  simp [hmmPredictedPrior, hpost]

end HiddenMarkovModels

section KalmanFilterBridge

/-- Linear-Gaussian Markov transition/observation kernel `x ↦ multivariateGaussian (b + A x) Q`
between Euclidean spaces. -/
noncomputable def linearGaussStepKernel {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ) (Q : Matrix κ κ ℝ) :
    Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ κ) :=
  Kernel.mk (fun x ↦ multivariateGaussian (b + Matrix.toEuclideanLin A x) Q)
    (measurable_multivariateGaussian.comp
      ((measurable_const.add
        (Matrix.toEuclideanLin A).continuous_of_finiteDimensional.measurable).prodMk
        measurable_const))

/-- Pointwise evaluation of `linearGaussStepKernel`. -/
@[simp, grind =]
theorem linearGaussStepKernel_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ) (Q : Matrix κ κ ℝ)
    (x : EuclideanSpace ℝ ι) :
    linearGaussStepKernel A b Q x = multivariateGaussian (b + Matrix.toEuclideanLin A x) Q := rfl

/-- `linearGaussStepKernel A b Q` is a Markov kernel. -/
instance instIsMarkovKernelLinearGaussStepKernel {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ)
    (Q : Matrix κ κ ℝ) :
    IsMarkovKernel (linearGaussStepKernel A b Q) where
  isProbabilityMeasure x := by rw [linearGaussStepKernel_apply]; infer_instance

/-- **Linear-Gaussian Pushforward Law**: pushing `multivariateGaussian μ P` through
`linearGaussStepKernel A b Q` yields `multivariateGaussian (b + A μ) (A * P * Aᵀ + Q)`. -/
theorem linearGaussStepKernel_comp_multivariateGaussian {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (μ : EuclideanSpace ℝ ι) {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ) {Q : Matrix κ κ ℝ} (hQ : Q.PosSemidef) :
    linearGaussStepKernel A b Q ∘ₘ multivariateGaussian μ P =
      multivariateGaussian (b + Matrix.toEuclideanLin A μ) (A * P * Aᵀ + Q) := by
  have hAPA : (A * P * Aᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.mul_mul_conjTranspose_same A
  have hcov : (A * P * Aᵀ + Q).PosSemidef := hAPA.add hQ
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [← Measure.snd_compProd, Measure.snd, charFun_apply,
    integral_map measurable_snd.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop)),
    charFun_multivariateGaussian hcov]
  have hint : Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦ cexp (⟪p.2, t⟫ * I))
      (multivariateGaussian μ P ⊗ₘ linearGaussStepKernel A b Q) :=
    (integrable_const (1 : ℝ)).mono (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun _ ↦ by simp)
  rw [Measure.integral_compProd hint]
  let u : EuclideanSpace ℝ ι := Matrix.toEuclideanLin Aᵀ t
  have hinner : ∀ x : EuclideanSpace ℝ ι,
      ∫ y, cexp (⟪y, t⟫ * I) ∂(linearGaussStepKernel A b Q x) =
        cexp (⟪t, b⟫ * I - (t.ofLp ⬝ᵥ Q *ᵥ t.ofLp : ℝ) / 2) * cexp (⟪x, u⟫ * I) := fun x ↦ by
    rw [← charFun_apply, linearGaussStepKernel_apply, charFun_multivariateGaussian hQ t,
      ← Complex.exp_add]
    congr 1
    have hmean : ⟪t, b + Matrix.toEuclideanLin A x⟫ = ⟪t, b⟫ + ⟪x, u⟫ := by
      rw [inner_add_right]
      congr 1
      rw [real_inner_comm]
      simp only [u, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      calc ∑ i, t.ofLp i * ∑ j, A i j * x.ofLp j
          = ∑ i, ∑ j, t.ofLp i * (A i j * x.ofLp j) :=
              Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
        _ = ∑ j, ∑ i, x.ofLp j * (A i j * t.ofLp i) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ j, (∑ i, A i j * t.ofLp i) * x.ofLp j :=
              Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum, mul_comm]
    rw [hmean]; push_cast; ring
  simp_rw [hinner]
  rw [integral_const_mul, ← charFun_apply, charFun_multivariateGaussian hP u, ← Complex.exp_add]
  congr 1
  have hmean_tot : ⟪t, b + Matrix.toEuclideanLin A μ⟫ = ⟪t, b⟫ + ⟪u, μ⟫ := by
    rw [inner_add_right]
    congr 1
    rw [real_inner_comm]
    simp only [u, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    calc ∑ i, t.ofLp i * ∑ j, A i j * μ.ofLp j
        = ∑ i, ∑ j, t.ofLp i * (A i j * μ.ofLp j) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
      _ = ∑ j, μ.ofLp j * ∑ i, A i j * t.ofLp i := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hquad_tot : t.ofLp ⬝ᵥ (A * P * Aᵀ + Q) *ᵥ t.ofLp =
      u.ofLp ⬝ᵥ P *ᵥ u.ofLp + t.ofLp ⬝ᵥ Q *ᵥ t.ofLp := by
    rw [Matrix.add_mulVec, dotProduct_add]
    congr 1
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose,
      ← Matrix.mulVec_mulVec]
    simp [u, Matrix.toLpLin_apply]
  rw [hmean_tot, hquad_tot]; push_cast; ring

private lemma posSemidef_blockDiag {nx nz : Type*} [Finite nx] [Finite nz]
    {S : Matrix nx nx ℝ} (hS : S.PosSemidef) {R : Matrix nz nz ℝ} (hR : R.PosSemidef) :
    (Matrix.fromBlocks S (0 : Matrix nx nz ℝ) (0 : Matrix nz nx ℝ) R).PosSemidef := by
  classical
  cases nonempty_fintype nx
  cases nonempty_fintype nz
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.fromBlocks_transpose,
      hS.isHermitian.isSymm.eq, hR.isHermitian.isSymm.eq]
    simp only [Matrix.transpose_zero]
  · simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
      Pi.star_apply, star_trivial]
    exact add_nonneg (hS.dotProduct_mulVec_nonneg _) (hR.dotProduct_mulVec_nonneg _)

private lemma posSemidef_kalmanJoint {nx nz : Type*} [Fintype nx] [Finite nz]
    {S_pred : Matrix nx nx ℝ} (hS : S_pred.PosSemidef)
    (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ} (hR : R.PosSemidef) :
    (Matrix.fromBlocks S_pred (S_pred * Hᵀ) (H * S_pred)
      (kalmanInnovCov H R S_pred)).PosSemidef := by
  classical
  let _ := Fintype.ofFinite nz
  let B : Matrix (nx ⊕ nz) (nx ⊕ nz) ℝ := Matrix.fromBlocks 1 0 H 1
  have hD : (Matrix.fromBlocks S_pred (0 : Matrix nx nz ℝ) (0 : Matrix nz nx ℝ) R).PosSemidef :=
    posSemidef_blockDiag hS hR
  have hBconj : Bᴴ = Matrix.fromBlocks (1 : Matrix nx nx ℝ) Hᵀ 0 (1 : Matrix nz nz ℝ) := by
    simp only [B, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.fromBlocks_transpose,
      Matrix.transpose_one, Matrix.transpose_zero]
  have heq : B * Matrix.fromBlocks S_pred (0 : Matrix nx nz ℝ) (0 : Matrix nz nx ℝ) R * Bᴴ =
      Matrix.fromBlocks S_pred (S_pred * Hᵀ) (H * S_pred) (kalmanInnovCov H R S_pred) := by
    rw [hBconj, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [kalmanInnovCov_def]
  exact heq ▸ hD.mul_mul_conjTranspose_same B

/-- **Bayesian Kalman Posterior Kernel**: given prior `N(μ_pred, S_pred)` and linear-Gaussian
observation `y = H x + v` (`v ~ N(0, R)`), returns the canonical conditional Gaussian kernel
`EuclideanSpace.gaussianCondKernel` of the joint block Gaussian distribution. -/
noncomputable def kalmanPosteriorKernel {nx nz : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nz] [DecidableEq nz] (μ_pred : EuclideanSpace ℝ nx) (S_pred : Matrix nx nx ℝ)
    (H : Matrix nz nx ℝ) (R : Matrix nz nz ℝ) :
    Kernel (EuclideanSpace ℝ nz) (EuclideanSpace ℝ nx) :=
  (EuclideanSpace.sumEquivProd.symm (μ_pred, toLp 2 (H *ᵥ μ_pred.ofLp))).gaussianCondKernel
    (Matrix.fromBlocks S_pred (S_pred * Hᵀ) (H * S_pred) (kalmanInnovCov H R S_pred))

/-- Kalman measurement-updated mean `μ_pred + K (y - H μ_pred)` using `kalmanFilterGain`. -/
noncomputable def kalmanUpdateMean {nx nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nz]
    (μ_pred : EuclideanSpace ℝ nx) (S_pred : Matrix nx nx ℝ) (H : Matrix nz nx ℝ)
    (R : Matrix nz nz ℝ) (y : EuclideanSpace ℝ nz) : EuclideanSpace ℝ nx :=
  μ_pred + (kalmanFilterGain H R S_pred).toEuclideanLin (y - toLp 2 (H *ᵥ μ_pred.ofLp))

/-- When `S_pred` is positive semidefinite and `R` is positive definite, `kalmanPosteriorKernel`
evaluates at `y` to `multivariateGaussian (kalmanUpdateMean ...) (kalmanMeasUpdateCov H R S_pred)`.
-/
theorem kalmanPosteriorKernel_apply_eq {nx nz : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nz] [DecidableEq nz] (μ_pred : EuclideanSpace ℝ nx) {S_pred : Matrix nx nx ℝ}
    (hS : S_pred.PosSemidef) (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ} (hR : R.PosDef)
    (y : EuclideanSpace ℝ nz) :
    kalmanPosteriorKernel μ_pred S_pred H R y =
      multivariateGaussian (kalmanUpdateMean μ_pred S_pred H R y)
        (kalmanMeasUpdateCov H R S_pred) := by
  let m_joint : EuclideanSpace ℝ (nx ⊕ nz) :=
    EuclideanSpace.sumEquivProd.symm (μ_pred, toLp 2 (H *ᵥ μ_pred.ofLp))
  let S_joint : Matrix (nx ⊕ nz) (nx ⊕ nz) ℝ :=
    Matrix.fromBlocks S_pred (S_pred * Hᵀ) (H * S_pred) (kalmanInnovCov H R S_pred)
  have h22 : (S_joint.submatrix Sum.inr Sum.inr).PosDef := by
    have heq : S_joint.submatrix Sum.inr Sum.inr = kalmanInnovCov H R S_pred := by ext i j; rfl
    exact heq ▸ posDef_kalmanInnovCov H hS hR
  rw [kalmanPosteriorKernel, EuclideanSpace.gaussianCondKernel_apply,
    EuclideanSpace.gaussianCondMean_of_posDef m_joint h22 y, Matrix.gaussianCondCov_of_posDef h22]
  have h11 : S_joint.submatrix Sum.inl Sum.inl = S_pred := by ext i j; rfl
  have h12 : S_joint.submatrix Sum.inl Sum.inr = S_pred * Hᵀ := by ext i j; rfl
  have h21 : S_joint.submatrix Sum.inr Sum.inl = H * S_pred := by ext i j; rfl
  have h22' : S_joint.submatrix Sum.inr Sum.inr = H * S_pred * Hᵀ + R := by
    ext i j; simp [S_joint, kalmanInnovCov_def]
  have hm1 : (EuclideanSpace.sumEquivProd m_joint).1 = μ_pred := by simp [m_joint]
  have hm2 : (EuclideanSpace.sumEquivProd m_joint).2 = toLp 2 (H *ᵥ μ_pred.ofLp) := by
    simp [m_joint]
  rw [h11, h12, h21, h22', hm1, hm2, ← kalmanFilterGain_def H R S_pred,
    ← Matrix.mul_assoc (kalmanFilterGain H R S_pred) H S_pred,
    ← kalmanMeasUpdateCov_eq_sub H R S_pred]
  rfl

/-- Kalman observation Bayesian inversion: when `S_pred` is positive semidefinite and `R` is
positive definite, `kalmanPosteriorKernel μ_pred S_pred H R` is a Bayesian inverse of the
linear-Gaussian observation kernel `linearGaussStepKernel H 0 R` under
`multivariateGaussian μ_pred S_pred`. -/
theorem kalman_observation_isBayesianInverse {nx nz : Type*} [Fintype nx] [DecidableEq nx]
    [Fintype nz] [DecidableEq nz] (μ_pred : EuclideanSpace ℝ nx) {S_pred : Matrix nx nx ℝ}
    (hS : S_pred.PosSemidef) (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ} (hR : R.PosDef) :
    IsBayesianInverse (multivariateGaussian μ_pred S_pred)
      (linearGaussStepKernel H 0 R) (kalmanPosteriorKernel μ_pred S_pred H R) := by
  let m_joint : EuclideanSpace ℝ (nx ⊕ nz) :=
    EuclideanSpace.sumEquivProd.symm (μ_pred, toLp 2 (H *ᵥ μ_pred.ofLp))
  let S_joint : Matrix (nx ⊕ nz) (nx ⊕ nz) ℝ :=
    Matrix.fromBlocks S_pred (S_pred * Hᵀ) (H * S_pred) (kalmanInnovCov H R S_pred)
  have hjoint_psd : S_joint.PosSemidef := posSemidef_kalmanJoint hS H hR.posSemidef
  have he_symm_meas :
      Measurable (⇑(EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := nx) (κ := nz)).symm) :=
    EuclideanSpace.sumEquivProd.symm.continuous.measurable
  have he_meas : Measurable (⇑(EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := nx) (κ := nz))) :=
    EuclideanSpace.sumEquivProd.continuous.measurable
  have hjoint_map_symm :
      (multivariateGaussian μ_pred S_pred ⊗ₘ linearGaussStepKernel H 0 R).map
          EuclideanSpace.sumEquivProd.symm =
        multivariateGaussian m_joint S_joint := by
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    rw [charFun_apply, integral_map he_symm_meas.aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop)), charFun_multivariateGaussian hjoint_psd]
    have hint : Integrable (fun p : EuclideanSpace ℝ nx × EuclideanSpace ℝ nz ↦
        cexp (⟪EuclideanSpace.sumEquivProd.symm p, t⟫ * I))
        (multivariateGaussian μ_pred S_pred ⊗ₘ linearGaussStepKernel H 0 R) :=
      (integrable_const (1 : ℝ)).mono (Measurable.aestronglyMeasurable (by fun_prop))
        (ae_of_all _ fun _ ↦ by simp)
    rw [Measure.integral_compProd hint]
    let t₁ : EuclideanSpace ℝ nx := (EuclideanSpace.sumEquivProd t).1
    let t₂ : EuclideanSpace ℝ nz := (EuclideanSpace.sumEquivProd t).2
    let u : EuclideanSpace ℝ nx := Matrix.toEuclideanLin Hᵀ t₂
    have he_inner : ∀ p : EuclideanSpace ℝ nx × EuclideanSpace ℝ nz,
        ⟪EuclideanSpace.sumEquivProd.symm p, t⟫ = ⟪p.1, t₁⟫ + ⟪p.2, t₂⟫ := fun p ↦ by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type]
      rfl
    have hinner : ∀ x : EuclideanSpace ℝ nx,
        ∫ y, cexp (⟪EuclideanSpace.sumEquivProd.symm (x, y), t⟫ * I)
            ∂(linearGaussStepKernel H 0 R x) =
          cexp (-((t₂.ofLp ⬝ᵥ R *ᵥ t₂.ofLp : ℝ) : ℂ) / 2) * cexp (⟪x, t₁ + u⟫ * I) := fun x ↦ by
      have hsplit : ∀ y : EuclideanSpace ℝ nz,
          cexp (⟪EuclideanSpace.sumEquivProd.symm (x, y), t⟫ * I) =
            cexp (⟪x, t₁⟫ * I) * cexp (⟪y, t₂⟫ * I) := fun y ↦ by
        rw [he_inner (x, y), ← Complex.exp_add]; congr 1; push_cast; ring
      simp_rw [hsplit]
      rw [integral_const_mul, ← charFun_apply, linearGaussStepKernel_apply, zero_add,
        charFun_multivariateGaussian hR.posSemidef t₂, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hHu : ⟪t₂, Matrix.toEuclideanLin H x⟫ = ⟪x, u⟫ := by
        rw [real_inner_comm]
        simp only [u, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
          Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        calc ∑ i, t₂.ofLp i * ∑ j, H i j * x.ofLp j
            = ∑ i, ∑ j, t₂.ofLp i * (H i j * x.ofLp j) :=
                Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
          _ = ∑ j, (∑ i, H i j * t₂.ofLp i) * x.ofLp j := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hHu, inner_add_right]; push_cast; ring
    simp_rw [hinner]
    rw [integral_const_mul, ← charFun_apply, charFun_multivariateGaussian hS (t₁ + u),
      ← Complex.exp_add]
    congr 1
    have hmean_tot : ⟪t, m_joint⟫ = ⟪t₁ + u, μ_pred⟫ := by
      rw [real_inner_comm, he_inner (μ_pred, toLp 2 (H *ᵥ μ_pred.ofLp))]
      dsimp only
      have hHu : ⟪toLp 2 (H *ᵥ μ_pred.ofLp), t₂⟫ = ⟪u, μ_pred⟫ := by
        simp only [u, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
          Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        calc ∑ i, t₂.ofLp i * ∑ j, H i j * μ_pred.ofLp j
            = ∑ i, ∑ j, t₂.ofLp i * (H i j * μ_pred.ofLp j) :=
                Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
          _ = ∑ j, μ_pred.ofLp j * ∑ i, H i j * t₂.ofLp i := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hHu, real_inner_comm, inner_add_left]
    have hquad_tot : t.ofLp ⬝ᵥ S_joint *ᵥ t.ofLp =
        (t₁ + u).ofLp ⬝ᵥ S_pred *ᵥ (t₁ + u).ofLp + t₂.ofLp ⬝ᵥ R *ᵥ t₂.ofLp := by
      let B : Matrix (nx ⊕ nz) (nx ⊕ nz) ℝ := Matrix.fromBlocks 1 0 H 1
      have hB_eq : S_joint = B * Matrix.fromBlocks S_pred 0 0 R * Bᵀ := by
        have hBT : Bᵀ = Matrix.fromBlocks (1 : Matrix nx nx ℝ) Hᵀ 0 (1 : Matrix nz nz ℝ) := by
          simp [B, Matrix.fromBlocks_transpose]
        rw [hBT, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
        simp [S_joint, kalmanInnovCov_def]
      let w : (nx ⊕ nz) → ℝ := Bᵀ *ᵥ t.ofLp
      have hwinl : ∀ i : nx, w (Sum.inl i) = (t₁ + u).ofLp i := fun i ↦ by
        simp only [w, B, Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
          Matrix.fromBlocks_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, Sum.elim_inl,
          Function.comp_apply, u, WithLp.ofLp_add, Pi.add_apply, Matrix.toLpLin_apply]
        rfl
      have hwinr : ∀ j : nz, w (Sum.inr j) = t₂.ofLp j := fun j ↦ by
        simp only [w, B, Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
          Matrix.fromBlocks_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, zero_add, Sum.elim_inr,
          Function.comp_apply]
        rfl
      calc t.ofLp ⬝ᵥ S_joint *ᵥ t.ofLp
          = t.ofLp ⬝ᵥ (B * (Matrix.fromBlocks S_pred (0 : Matrix nx nz ℝ) (0 : Matrix nz nx ℝ) R *
              Bᵀ)) *ᵥ t.ofLp := by rw [hB_eq, Matrix.mul_assoc]
        _ = (Bᵀ *ᵥ t.ofLp) ⬝ᵥ (Matrix.fromBlocks S_pred (0 : Matrix nx nz ℝ)
              (0 : Matrix nz nx ℝ) R * Bᵀ) *ᵥ t.ofLp := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
              ← Matrix.mulVec_transpose]
        _ = w ⬝ᵥ Matrix.fromBlocks S_pred (0 : Matrix nx nz ℝ) (0 : Matrix nz nx ℝ) R *ᵥ w := by
            rw [Matrix.mulVec_mulVec]
        _ = (t₁ + u).ofLp ⬝ᵥ S_pred *ᵥ (t₁ + u).ofLp + t₂.ofLp ⬝ᵥ R *ᵥ t₂.ofLp := by
            simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
              Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
              Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
              hwinl, hwinr]
    rw [hmean_tot, hquad_tot]; push_cast; ring
  have hLHS : multivariateGaussian μ_pred S_pred ⊗ₘ linearGaussStepKernel H 0 R =
      (multivariateGaussian m_joint S_joint).map EuclideanSpace.sumEquivProd := by
    have hmap := congrArg (Measure.map EuclideanSpace.sumEquivProd) hjoint_map_symm
    rw [Measure.map_map he_meas he_symm_meas] at hmap
    have hid : (⇑(EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := nx) (κ := nz)) ∘
        ⇑(EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := nx) (κ := nz)).symm) = id :=
      funext fun p ↦ EuclideanSpace.sumEquivProd.apply_symm_apply p
    rwa [hid, Measure.map_id] at hmap
  have hfac := EuclideanSpace.map_snd_fst_multivariateGaussian m_joint hjoint_psd
  have hm2 : (EuclideanSpace.sumEquivProd m_joint).2 = toLp 2 (H *ᵥ μ_pred.ofLp) := by
    simp [m_joint]
  have hS22 : S_joint.submatrix Sum.inr Sum.inr = H * S_pred * Hᵀ + R := by
    ext i j; simp [S_joint, kalmanInnovCov_def]
  have h0_mean : (0 : EuclideanSpace ℝ nz) + Matrix.toEuclideanLin H μ_pred =
      toLp 2 (H *ᵥ μ_pred.ofLp) := by
    ext j; simp [Matrix.toLpLin_apply]
  have hswap := congrArg (Measure.map Prod.swap) hfac
  rw [Measure.map_map measurable_swap (by fun_prop), hm2, hS22] at hswap
  have hswap_id : (Prod.swap ∘ fun x : EuclideanSpace ℝ (nx ⊕ nz) ↦
      ((EuclideanSpace.sumEquivProd x).2, (EuclideanSpace.sumEquivProd x).1)) =
      ⇑EuclideanSpace.sumEquivProd := by
    ext x <;> rfl
  rw [hswap_id] at hswap
  rw [isBayesianInverse_iff_compProd_eq,
    linearGaussStepKernel_comp_multivariateGaussian μ_pred hS H 0 hR.posSemidef, h0_mean, hLHS]
  exact hswap.symm

/-- Kalman filter predict-update step: propagating the Bayesian Kalman posterior
`kalmanPosteriorKernel μ_pred S_pred H R y` through the linear-Gaussian dynamics
`linearGaussStepKernel F b Q` produces
`multivariateGaussian (b + F μ_filt) (kalmanCovarianceStep F H Q R S_pred)`. -/
theorem kalman_filter_predict_step {nx nz : Type*} [Fintype nx] [DecidableEq nx] [Fintype nz]
    [DecidableEq nz] (μ_pred : EuclideanSpace ℝ nx) {S_pred : Matrix nx nx ℝ}
    (hS : S_pred.PosSemidef) (H : Matrix nz nx ℝ) {R : Matrix nz nz ℝ} (hR : R.PosDef)
    (F : Matrix nx nx ℝ) (b : EuclideanSpace ℝ nx) {Q : Matrix nx nx ℝ} (hQ : Q.PosSemidef)
    (y : EuclideanSpace ℝ nz) :
    linearGaussStepKernel F b Q ∘ₘ (kalmanPosteriorKernel μ_pred S_pred H R y) =
      multivariateGaussian
        (b + Matrix.toEuclideanLin F (kalmanUpdateMean μ_pred S_pred H R y))
        (kalmanCovarianceStep F H Q R S_pred) := by
  rw [kalmanPosteriorKernel_apply_eq μ_pred hS H hR y,
    linearGaussStepKernel_comp_multivariateGaussian _ (posSemidef_kalmanMeasUpdateCov H hS hR)
      F b hQ,
    kalmanCovarianceStep_eq_mul_measUpdateCov]

end KalmanFilterBridge

/-! ### 3. Giry Monad, Mixture Models, and Decision Rules (Section 10) -/

section GiryDecisionRules

universe u

/-- Faithful embedding of `Stoch.{u}` into the Kleisli category `Kleisli MeasCat.Giry.{u}`. -/
noncomputable def stochToKleisliGiry : Stoch.{u} ⥤ Kleisli MeasCat.Giry.{u} where
  obj X := Kleisli.mk MeasCat.Giry (MeasCat.of X.obj)
  map {X Y} κ := Kleisli.Hom.mk ⟨fun x ↦ κ.hom.hom x, κ.hom.hom.measurable⟩
  map_id X := by
    apply Kleisli.Hom.ext
    apply Subtype.ext
    funext x
    change (Kernel.id : Kernel X.obj X.obj) x = Measure.dirac x
    rw [Kernel.id_apply]
  map_comp {X Y Z} κ η := by
    apply Kleisli.Hom.ext
    apply Subtype.ext
    funext x
    change (η.hom.hom ∘ₖ κ.hom.hom) x =
      Measure.join (Measure.map (fun a ↦ η.hom.hom a) (κ.hom.hom x))
    ext s hs
    rw [Kernel.comp_apply' _ _ _ hs, Measure.join_apply hs,
      lintegral_map (Measure.measurable_coe hs) η.hom.hom.measurable]

/-- `stochToKleisliGiry` is faithful on morphisms. -/
instance instFaithfulStochToKleisliGiry : stochToKleisliGiry.{u}.Faithful where
  map_injective {X Y κ₁ κ₂} h := by
    let eval : (stochToKleisliGiry.{u}.obj X ⟶ stochToKleisliGiry.{u}.obj Y) →
        X.obj → Measure Y.obj := fun f x ↦ f.of.1 x
    ext x s hs
    exact congrArg (fun f ↦ eval f x s) h

end GiryDecisionRules

/-- Pushforward of a `ProbabilityMeasure X` along a Markov kernel `κ : Kernel X Y`, realizing
the Giry-monad arrow action `P(f)(P)(B) = ∫_X f_B dP`. -/
noncomputable def giryBindProb {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) [IsMarkovKernel κ] (P : ProbabilityMeasure X) : ProbabilityMeasure Y :=
  ⟨κ ∘ₘ (P : Measure X), inferInstance⟩

/-- Evaluation of `giryBindProb κ P` on a measurable set `B ⊆ Y`. -/
@[simp, grind =]
theorem giryBindProb_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) [IsMarkovKernel κ] (P : ProbabilityMeasure X) {B : Set Y}
    (hB : MeasurableSet B) :
    (giryBindProb κ P : Measure Y) B = ∫⁻ x, κ x B ∂(P : Measure X) :=
  Measure.bind_apply hB κ.aemeasurable

/-- `giryBindProb` preserves the identity kernel. -/
@[simp]
theorem giryBindProb_id {X : Type*} [MeasurableSpace X] (P : ProbabilityMeasure X) :
    giryBindProb (Kernel.id : Kernel X X) P = P :=
  ProbabilityMeasure.toMeasure_injective Measure.id_comp

/-- `giryBindProb` respects kernel composition. -/
theorem giryBindProb_comp {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (κ : Kernel X Y) [IsMarkovKernel κ] (η : Kernel Y Z) [IsMarkovKernel η]
    (P : ProbabilityMeasure X) :
    giryBindProb (η ∘ₖ κ) P = giryBindProb η (giryBindProb κ P) :=
  ProbabilityMeasure.toMeasure_injective (Measure.comp_assoc.symm)

/-- **Mixture Model Kernel `ε_X`**: Markov kernel from `ProbabilityMeasure X` to
`X` sending `P ↦ (P : Measure X)` (`ε_X(P, B) = P(B)`). -/
noncomputable def giryMixtureKernel (X : Type*) [MeasurableSpace X] :
    Kernel (ProbabilityMeasure X) X :=
  Kernel.mk (fun P : ProbabilityMeasure X ↦ (P : Measure X)) measurable_subtype_coe

/-- Pointwise evaluation `ε_X(P, B) = P(B)`. -/
@[simp, grind =]
theorem giryMixtureKernel_apply {X : Type*} [MeasurableSpace X] (P : ProbabilityMeasure X) :
    giryMixtureKernel X P = (P : Measure X) := rfl

/-- `giryMixtureKernel X` is a Markov kernel. -/
instance instIsMarkovKernelGiryMixtureKernel (X : Type*) [MeasurableSpace X] :
    IsMarkovKernel (giryMixtureKernel X) where
  isProbabilityMeasure P := P.prop

/-- **Mixture Model Evaluation**: composing `giryMixtureKernel X` with a prior
`Γ : Measure (ProbabilityMeasure X)` produces the mixture measure
`B ↦ ∫⁻ P, (P : Measure X) B ∂Γ`. -/
theorem giryMixtureKernel_comp {X : Type*} [MeasurableSpace X]
    (Γ : Measure (ProbabilityMeasure X)) {B : Set X} (hB : MeasurableSet B) :
    (giryMixtureKernel X ∘ₘ Γ) B = ∫⁻ P : ProbabilityMeasure X, (P : Measure X) B ∂Γ :=
  Measure.bind_apply hB (giryMixtureKernel X).aemeasurable

/-- Composing `giryMixtureKernel X` with a Dirac point mass at `P` recovers `P`. -/
@[simp]
theorem giryMixtureKernel_comp_dirac {X : Type*} [MeasurableSpace X] (P : ProbabilityMeasure X) :
    giryMixtureKernel X ∘ₘ Measure.dirac (P : ProbabilityMeasure X) = (P : Measure X) :=
  Measure.dirac_bind (giryMixtureKernel X).measurable P

/-- A **decision rule** on a measurable space `X` is an Eilenberg–Moore algebra for the Giry
monad on probability measures: a measurable map `r : ProbabilityMeasure X → X` satisfying both
the unit law `r (diracProba x) = x` and the monad associativity law `r (μ_X Γ) = r (Γ.map r)`. -/
def IsDecisionRule {X : Type*} [MeasurableSpace X] (r : ProbabilityMeasure X → X) : Prop :=
  Measurable r ∧
    (∀ x : X, r (diracProba x) = x) ∧
    (∀ Γ : ProbabilityMeasure (ProbabilityMeasure X),
      r ⟨giryMixtureKernel X ∘ₘ (Γ : Measure _), inferInstance⟩ =
        r ⟨(Γ : Measure _).map r, inferInstance⟩)

/-- **Measurable Indistinguishability Obstruction**: if `x, y : X` cannot be separated by any
measurable set, then `diracProba x = diracProba y`, so no `IsDecisionRule` exists when `x ≠ y`. -/
theorem not_isDecisionRule_of_indistinguishable {X : Type*} [MeasurableSpace X] {x y : X}
    (hne : x ≠ y) (hind : ∀ A : Set X, MeasurableSet A → (x ∈ A ↔ y ∈ A)) :
    ∀ r : ProbabilityMeasure X → X, ¬ IsDecisionRule r := by
  intro r ⟨_, hr, _⟩
  have hdirac : diracProba x = diracProba y := by
    apply ProbabilityMeasure.toMeasure_injective
    ext A hA
    rw [diracProba, diracProba]
    change Measure.dirac x A = Measure.dirac y A
    rw [Measure.dirac_apply' x hA, Measure.dirac_apply' y hA]
    by_cases hx : x ∈ A
    · simp [hx, (hind A hA).mp hx]
    · have hy : y ∉ A := fun hy ↦ hx ((hind A hA).mpr hy)
      simp [hx, hy]
  exact hne (by rw [← hr x, ← hr y, hdirac])

/-- Support-positivity decision rule on `Bool`, selecting `true` iff `P {true} > 0`. -/
noncomputable def boolPositiveDecisionRule (P : ProbabilityMeasure Bool) : Bool :=
  decide (0 < (P : Measure Bool) {true})

private lemma measurable_boolPositiveDecisionRule : Measurable boolPositiveDecisionRule := by
  classical
  intro s _
  let U : Set (ProbabilityMeasure Bool) :=
    {P : ProbabilityMeasure Bool | 0 < (P : Measure Bool) {true}}
  have hU : MeasurableSet U := by
    have hmeas : Measurable (fun P : ProbabilityMeasure Bool ↦ (P : Measure Bool) {true}) :=
      (Measure.measurable_coe (measurableSet_singleton true)).comp measurable_subtype_coe
    exact hmeas measurableSet_Ioi
  have hpre : boolPositiveDecisionRule ⁻¹' s =
      (if true ∈ s then U else ∅) ∪ (if false ∈ s then Uᶜ else ∅) := by
    ext P
    simp only [Set.mem_preimage, boolPositiveDecisionRule, Set.mem_union]
    by_cases hp : 0 < (P : Measure Bool) {true}
    · by_cases hts : true ∈ s <;> by_cases hfs : false ∈ s <;> simp [hp, U, hts, hfs]
    · by_cases hts : true ∈ s <;> by_cases hfs : false ∈ s <;> simp [hp, U, hts, hfs]
  rw [hpre]
  by_cases h1 : true ∈ s <;> by_cases h2 : false ∈ s <;> simp [h1, h2, hU, hU.compl]

/-- `boolPositiveDecisionRule` is a genuine Giry Eilenberg–Moore `IsDecisionRule` on `Bool`. -/
theorem isDecisionRule_boolPositive : IsDecisionRule boolPositiveDecisionRule := by
  refine ⟨measurable_boolPositiveDecisionRule, ?_, ?_⟩
  · intro b
    cases b
    · have h0 : ((diracProba false : Measure Bool) {true}) = 0 := by simp [diracProba]
      simp [boolPositiveDecisionRule, h0]
    · have h1 : ((diracProba true : Measure Bool) {true}) = 1 := by simp [diracProba]
      simp [boolPositiveDecisionRule, h1]
  · intro Γ
    have heval_meas : Measurable (fun P : ProbabilityMeasure Bool ↦ (P : Measure Bool) {true}) :=
      (Measure.measurable_coe (measurableSet_singleton true)).comp measurable_subtype_coe
    have hsupp_eq : Function.support (fun P : ProbabilityMeasure Bool ↦ (P : Measure Bool) {true}) =
        boolPositiveDecisionRule ⁻¹' {true} := by
      ext P
      simp [Function.mem_support, boolPositiveDecisionRule, pos_iff_ne_zero]
    have hlhs : 0 < (giryMixtureKernel Bool ∘ₘ (Γ : Measure _) : Measure Bool) {true} ↔
        0 < (Γ : Measure _) (boolPositiveDecisionRule ⁻¹' {true}) := by
      rw [giryMixtureKernel_comp _ (measurableSet_singleton true),
        lintegral_pos_iff_support heval_meas, hsupp_eq]
    have hrhs : 0 < ((Γ : Measure _).map boolPositiveDecisionRule : Measure Bool) {true} ↔
        0 < (Γ : Measure _) (boolPositiveDecisionRule ⁻¹' {true}) := by
      rw [Measure.map_apply measurable_boolPositiveDecisionRule (measurableSet_singleton true)]
    dsimp only [boolPositiveDecisionRule]
    rw [decide_eq_decide]
    exact hlhs.trans hrhs.symm

/-- Majority-vote map on `Bool`, selecting `true` iff `P {true} ≥ 1/2`. -/
noncomputable def boolMajorityDecisionRule (P : ProbabilityMeasure Bool) : Bool :=
  decide ((2⁻¹ : ℝ≥0∞) ≤ (P : Measure Bool) {true})

/-- Although `boolMajorityDecisionRule` is measurable and fixes all Dirac masses, it fails the
Giry Eilenberg–Moore associativity law (`¬ IsDecisionRule boolMajorityDecisionRule`). -/
theorem not_isDecisionRule_boolMajority : ¬ IsDecisionRule boolMajorityDecisionRule := by
  rintro ⟨hr, _, hEM⟩
  let m₁ : Measure Bool :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  have hm₁ : IsProbabilityMeasure m₁ := by
    refine ⟨?_⟩
    simp [m₁, ENNReal.inv_two_add_inv_two]
  let P₁ : ProbabilityMeasure Bool := ⟨m₁, hm₁⟩
  let P₀ : ProbabilityMeasure Bool := diracProba false
  let γ : Measure (ProbabilityMeasure Bool) :=
    (2 / 3 : ℝ≥0∞) • Measure.dirac P₁ + (1 / 3 : ℝ≥0∞) • Measure.dirac P₀
  have hγ : IsProbabilityMeasure γ := by
    refine ⟨?_⟩
    simp only [γ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.add_div, show (2 : ℝ≥0∞) + 1 = 3 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]
  let Γ : ProbabilityMeasure (ProbabilityMeasure Bool) := ⟨γ, hγ⟩
  have hP₁_true : (P₁ : Measure Bool) {true} = (2⁻¹ : ℝ≥0∞) := by
    simp [P₁, m₁]
  have hP₀_true : (P₀ : Measure Bool) {true} = 0 := by
    simp [P₀, diracProba]
  have hr₁ : boolMajorityDecisionRule P₁ = true := by
    simp [boolMajorityDecisionRule, hP₁_true]
  have hr₀ : boolMajorityDecisionRule P₀ = false := by
    simp [boolMajorityDecisionRule, hP₀_true]
  have hLHS_val : (giryMixtureKernel Bool ∘ₘ (Γ : Measure _) : Measure Bool) {true} =
      (1 / 3 : ℝ≥0∞) := by
    rw [giryMixtureKernel_comp _ (measurableSet_singleton true)]
    change ∫⁻ P, (P : Measure Bool) {true} ∂γ = 1 / 3
    simp only [γ, lintegral_add_measure, lintegral_smul_measure]
    have hmeas : Measurable (fun P : ProbabilityMeasure Bool ↦ (P : Measure Bool) {true}) :=
      (Measure.measurable_coe (measurableSet_singleton true)).comp measurable_subtype_coe
    rw [lintegral_dirac' _ hmeas, lintegral_dirac' _ hmeas, hP₁_true, hP₀_true, smul_eq_mul,
      smul_eq_mul, mul_zero, add_zero, div_eq_mul_inv, mul_right_comm,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul, one_div]
  have hRHS_val : ((Γ : Measure _).map boolMajorityDecisionRule : Measure Bool) {true} =
      (2 / 3 : ℝ≥0∞) := by
    rw [Measure.map_apply hr (measurableSet_singleton true)]
    change γ (boolMajorityDecisionRule ⁻¹' {true}) = 2 / 3
    have h1 : P₁ ∈ boolMajorityDecisionRule ⁻¹' {true} := by simp [hr₁]
    have h0 : P₀ ∉ boolMajorityDecisionRule ⁻¹' {true} := by simp [hr₀]
    simp [γ, Measure.dirac_apply' _ (hr (measurableSet_singleton true)), h1, h0]
  have hEM_Γ := hEM Γ
  have hLHS_bool :
      boolMajorityDecisionRule ⟨giryMixtureKernel Bool ∘ₘ (Γ : Measure _), inferInstance⟩ =
        false := by
    simp only [boolMajorityDecisionRule, ProbabilityMeasure.coe_mk, hLHS_val,
      decide_eq_false_iff_not, not_le, one_div]
    rw [ENNReal.inv_lt_inv]
    norm_num
  have hRHS_bool :
      boolMajorityDecisionRule ⟨(Γ : Measure _).map boolMajorityDecisionRule, inferInstance⟩ =
        true := by
    simp only [boolMajorityDecisionRule, ProbabilityMeasure.coe_mk, hRHS_val, decide_eq_true_eq]
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    calc (2⁻¹ : ℝ≥0∞) * 3
        ≤ 2⁻¹ * (2 * 2) := by gcongr; norm_num
      _ = (2⁻¹ * 2) * 2 := (mul_assoc _ _ _).symm
      _ = 1 * 2 := by rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
      _ = 2 := one_mul 2
  rw [hLHS_bool, hRHS_bool] at hEM_Γ
  exact Bool.false_ne_true hEM_Γ

end Papers.arxiv_1312_1445
