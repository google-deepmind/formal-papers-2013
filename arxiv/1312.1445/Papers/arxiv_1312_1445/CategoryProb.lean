module

public import PaperLib.Probability.Kernel.PerfectDisintegration
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal

import PaperLib.MeasureTheory.MeasurableSpace.DoobDynkin

/-!
# The Category of Conditional Probabilities and the Bayesian Paradigm (`arXiv:1312.1445v1`)

Formalization of Sections 2–3 and Appendix A of Jared Culbertson and Kirk Sturtz,
*Bayesian Machine Learning via Category Theory* (`arXiv:1312.1445v1`, Dec 2013; public domain).

## Main declarations

All declarations live in `namespace Papers.arxiv_1312_1445`:
- **Appendix A**: `lintegral_dirac_eval`, `integral_dirac_eval`, `lintegral_map_pullback`,
  `integral_map_pullback`, `lintegral_deterministic_apply`.
- **Perfection permanence**: `isPerfectMeasure_of_countable`, `isPerfectMeasure_of_fst_snd`,
  `isPerfectMeasure_prod`, `isPerfectMeasure_compProd_of_standardBorelSpace`.
- **Category $\mathcal{P}$**: `CondProbCat`, `CondProbCat.Hom`, `CondProbCat.instLargeCategory`,
  `CondProbCat.id_eq_dirac`, `CondProbCat.comp_apply_lintegral`, `CondProbCat.expectation`,
  `CondProbCat.comp_apply_expectation`, `CondProbCat.isPerfectMeasure_fiber`,
  `CondProbCat.ofStandardBorel`, `CondProbCat.ofCountable`, `CondProbCat.ofMeasurable`,
  `CondProbCat.terminal`, `CondProbCat.terminalFrom`, `CondProbCat.isTerminalOfIndiscrete`,
  `CondProbCat.terminalIsTerminal`, `CondProbCat.distFromUnit`, `CondProbCat.toMeasure`,
  `CondProbCat.prob_eq_sum_dirac_of_finite`.
- **Weak products and disintegration**: `CondProbCat.prod`, `CondProbCat.fst`, `CondProbCat.snd`,
  `CondProbCat.swap`, `CondProbCat.tensorProd`, `CondProbCat.prod_measure_comm`,
  `CondProbCat.exists_nonUnique_weakProduct_pairing`, `CondProbCat.jointOfLeftCond`,
  `CondProbCat.jointOfRightCond`, `CondProbCat.jointOfLeftCond_eq_jointOfRightCond_iff`,
  `CondProbCat.isIndependent_of_factors_through_terminal`, `CondProbCat.regularConditional`,
  `CondProbCat.regularConditional_unique_of_comp_snd`, `CondProbCat.inferenceExistence`.
- **Bayesian paradigm**: `BayesianModel`, `BayesianModel.marginalData`, `BayesianModel.jointDist`,
  `BayesianModel.IsInferenceMap`, `BayesianModel.isInferenceMap_iff_productRule`,
  `BayesianModel.productRule`, `BayesianModel.exists_inferenceMap`, `BayesianModel.posterior`,
  `BayesianModel.posterior_eq_of_absolutelyContinuous`,
  `BayesianModel.isInferenceMap_iff_countable`.

## Source correspondence

`bmlvct.tex`: Appendix A (`lintegral_dirac_eval`,
`integral_dirac_eval`, `lintegral_map_pullback`, `integral_map_pullback`,
`lintegral_deterministic_apply`), Sec. 2 (Eq. (1)), Sec. 2.1 (weak products, Eqs. (4), (7)),
Sec. 2.2 (joint distributions from conditionals, Eqs. (9), (11)), Sec. 2.3 (Theorem 1,
Corollary 2), Sec. 3 (Bayesian models, Eq. (13), Remark 3).

## Formalization notes

- Equiperfectness (Sec. 2, line 225) is captured directly by `preservesPerfect` in
  `CondProbCat.Hom`.
- Sec. 2.1 (line 405) states uniqueness of weak products fails unless a factor is terminal; when
  both factors admit a nontrivial measurable event (hence are nonempty), non-uniqueness holds
  unconditionally (`exists_nonUnique_weakProduct_pairing`).
-/

@[expose] public section

namespace Papers.arxiv_1312_1445

open CategoryTheory MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal ProbabilityTheory

/-- Every measure on a countable measurable space is perfect. -/
theorem isPerfectMeasure_of_countable {X : Type*} [MeasurableSpace X] [Countable X]
    (μ : Measure X) : IsPerfectMeasure μ := by
  rw [isPerfectMeasure_iff]
  intro f _ E _
  refine ⟨f '' (f ⁻¹' E), ((to_countable (f ⁻¹' E)).image f).measurableSet,
    image_preimage_subset f E, ?_⟩
  have hempty : f ⁻¹' (E \ f '' (f ⁻¹' E)) = ∅ := by
    ext x
    simp only [mem_preimage, Set.mem_sdiff, mem_image, mem_empty_iff_false, iff_false, not_and]
    exact fun hx h ↦ h ⟨x, hx, rfl⟩
  rw [hempty, measure_empty]

private theorem isPerfectMeasure_of_comap_eq_standardBorel {Z W : Type*}
    [mZ : MeasurableSpace Z] [MeasurableSpace W] [StandardBorelSpace W]
    {μ : Measure Z} [IsFiniteMeasure μ] {Φ : Z → W}
    (hΦ : MeasurableSpace.comap Φ inferInstance = mZ) {B : Set W} (hB : MeasurableSet B)
    (hB_sub : B ⊆ Set.range Φ) (hB_null : μ (Φ ⁻¹' B)ᶜ = 0) : IsPerfectMeasure μ := by
  have hΦ_meas : Measurable Φ := measurable_iff_comap_le.mpr hΦ.le
  rw [isPerfectMeasure_iff]
  intro g hg E hE
  by_cases hE_univ : E = Set.univ
  · subst hE_univ; exact ⟨Set.univ, MeasurableSet.univ, Subset.rfl, by simp⟩
  obtain ⟨c₀, hc₀⟩ := nonempty_iff_ne_empty.mpr fun h ↦ hE_univ (compl_empty_iff.mp h)
  obtain ⟨k, hk_meas, rfl⟩ := MeasurableSpace.comap_le_comap_iff_exists_measurable_comp.mp
    (hΦ ▸ hg.comap_le : MeasurableSpace.comap g inferInstance ≤ _)
  have hE_comap : MeasurableSet[MeasurableSpace.comap Φ inferInstance] ((k ∘ Φ) ⁻¹' E) := by
    rw [hΦ]; exact hE
  obtain ⟨S, hS, hS_eq⟩ := MeasurableSpace.measurableSet_comap.mp hE_comap
  classical
  let k' : W → ℝ := fun w ↦ if w ∈ B then k w else c₀
  have hk'_meas : Measurable k' := Measurable.ite hB hk_meas measurable_const
  have hk'_pre : k' ⁻¹' E = B ∩ S := by
    ext w; simp only [mem_preimage, k', mem_inter_iff]
    by_cases hwB : w ∈ B
    · rw [ite_eq_left hwB]; obtain ⟨z, rfl⟩ := hB_sub hwB
      have hz : (k (Φ z) ∈ E) ↔ (Φ z ∈ S) := by
        rw [← Set.mem_preimage (f := Φ), hS_eq, Set.mem_preimage, Function.comp_apply]
      exact ⟨fun h ↦ ⟨hwB, hz.mp h⟩, fun ⟨_, h⟩ ↦ hz.mpr h⟩
    · rw [ite_eq_right hwB]; exact ⟨fun h ↦ False.elim (hc₀ h), fun ⟨h, _⟩ ↦ False.elim (hwB h)⟩
  have hk'E_meas : MeasurableSet (k' ⁻¹' E) := hk'_pre ▸ hB.inter hS
  let μW : Measure W := (μ.map Φ).restrict B
  obtain ⟨B_E, hBE_meas, hBE_sub, hBE_null⟩ :=
    (isPerfectMeasure_iff.mp (isPerfectMeasure_of_standardBorelSpace μW)) k' hk'_meas E hk'E_meas
  refine ⟨B_E, hBE_meas, hBE_sub, ?_⟩
  have hsplit : (k ∘ Φ) ⁻¹' (E \ B_E) ⊆
      ((k ∘ Φ) ⁻¹' (E \ B_E) ∩ Φ ⁻¹' B) ∪ (Φ ⁻¹' B)ᶜ := fun z hz ↦ by
    by_cases hzB : z ∈ Φ ⁻¹' B <;> [exact Or.inl ⟨hz, hzB⟩; exact Or.inr hzB]
  have hpart1_eq : (k ∘ Φ) ⁻¹' (E \ B_E) ∩ Φ ⁻¹' B = Φ ⁻¹' (k' ⁻¹' (E \ B_E) ∩ B) := by
    ext z; simp only [mem_inter_iff, mem_preimage, Set.mem_sdiff, Function.comp_apply, k']
    by_cases hzB : Φ z ∈ B <;> simp [hzB]
  have hpart1_meas : MeasurableSet (k' ⁻¹' (E \ B_E) ∩ B) := by
    rw [preimage_sdiff]; exact (hk'E_meas.diff (hk'_meas hBE_meas)).inter hB
  have hpart1_null : μ ((k ∘ Φ) ⁻¹' (E \ B_E) ∩ Φ ⁻¹' B) = 0 := by
    rw [hpart1_eq, ← Measure.map_apply hΦ_meas hpart1_meas, ← Measure.restrict_apply' hB]
    exact hBE_null
  exact measure_mono_null hsplit (measure_union_null hpart1_null hB_null)

private lemma exists_borel_full_marczewskiReal {X : Type*}
    [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X] {μ : Measure X}
    (hμ : IsPerfectMeasure μ) :
    ∃ B : Set ℝ, MeasurableSet B ∧ B ⊆ Set.range (MeasurableSpace.marczewskiReal X) ∧
      μ (MeasurableSpace.marczewskiReal X ⁻¹' B)ᶜ = 0 := by
  let φ := MeasurableSpace.marczewskiReal X
  have hpre : φ ⁻¹' Set.range φ = Set.univ := by ext x; simp
  obtain ⟨B, hB, hB_sub, hnull⟩ := (isPerfectMeasure_iff.mp hμ) φ
    (MeasurableSpace.measurable_marczewskiReal X) (Set.range φ) (hpre ▸ MeasurableSet.univ)
  refine ⟨B, hB, hB_sub, ?_⟩
  have hcompl : (φ ⁻¹' B)ᶜ = φ ⁻¹' (Set.range φ \ B) := by ext x; simp
  rwa [hcompl]

/-- On a product of countably generated measurable spaces, any finite measure whose two marginals
are perfect is itself perfect. -/
theorem isPerfectMeasure_of_fst_snd {X Y : Type*}
    [mX : MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    [mY : MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
    {J : Measure (X × Y)} [IsFiniteMeasure J]
    (hfst : IsPerfectMeasure J.fst) (hsnd : IsPerfectMeasure J.snd) : IsPerfectMeasure J := by
  obtain ⟨B₁, hB₁, hB₁_sub, hB₁_null⟩ := exists_borel_full_marczewskiReal hfst
  obtain ⟨B₂, hB₂, hB₂_sub, hB₂_null⟩ := exists_borel_full_marczewskiReal hsnd
  let φ₁ := MeasurableSpace.marczewskiReal X
  let φ₂ := MeasurableSpace.marczewskiReal Y
  have hcomap : MeasurableSpace.comap (Prod.map φ₁ φ₂) inferInstance = mX.prod mY := by
    rw [Prod.instMeasurableSpace, MeasurableSpace.comap_prodMap,
      MeasurableSpace.comap_marczewskiReal_eq, MeasurableSpace.comap_marczewskiReal_eq]
  have hsub : B₁ ×ˢ B₂ ⊆ Set.range (Prod.map φ₁ φ₂) := by
    rintro ⟨r₁, r₂⟩ ⟨hr₁, hr₂⟩
    obtain ⟨x, rfl⟩ := hB₁_sub hr₁; obtain ⟨y, rfl⟩ := hB₂_sub hr₂; exact ⟨(x, y), rfl⟩
  have hcompl : (Prod.map φ₁ φ₂ ⁻¹' (B₁ ×ˢ B₂))ᶜ ⊆
      Prod.fst ⁻¹' (φ₁ ⁻¹' B₁)ᶜ ∪ Prod.snd ⁻¹' (φ₂ ⁻¹' B₂)ᶜ := fun ⟨x, y⟩ hxy ↦ by
    simp only [mem_compl_iff, mem_preimage, Prod.map_apply, mem_prod, not_and] at hxy
    by_cases hx : φ₁ x ∈ B₁ <;> [exact Or.inr (hxy hx); exact Or.inl hx]
  have hnull₁ : J (Prod.fst ⁻¹' (φ₁ ⁻¹' B₁)ᶜ) = 0 := by
    rw [← Measure.fst_apply (MeasurableSpace.measurable_marczewskiReal X hB₁).compl]; exact hB₁_null
  have hnull₂ : J (Prod.snd ⁻¹' (φ₂ ⁻¹' B₂)ᶜ) = 0 := by
    rw [← Measure.snd_apply (MeasurableSpace.measurable_marczewskiReal Y hB₂).compl]; exact hB₂_null
  exact isPerfectMeasure_of_comap_eq_standardBorel hcomap (hB₁.prod hB₂) hsub
    (measure_mono_null hcompl (measure_union_null hnull₁ hnull₂))

/-- The product of two perfect probability measures on countably generated spaces is perfect. -/
theorem isPerfectMeasure_prod {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
    {P : Measure X} {Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : IsPerfectMeasure P) (hQ : IsPerfectMeasure Q) : IsPerfectMeasure (P.prod Q) :=
  isPerfectMeasure_of_fst_snd (by simpa using hP) (by simpa using hQ)

/-- If `ν` is a perfect probability measure on a countably generated measurable space `Y` and `κ`
is a Markov kernel into a standard Borel space `B`, then `ν ⊗ₘ κ` is perfect. -/
theorem isPerfectMeasure_compProd_of_standardBorelSpace {Y B : Type*}
    [mY : MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
    [mB : MeasurableSpace B] [StandardBorelSpace B]
    (ν : Measure Y) [IsProbabilityMeasure ν] (hν : IsPerfectMeasure ν)
    (κ : ProbabilityTheory.Kernel Y B) [ProbabilityTheory.IsMarkovKernel κ] :
    IsPerfectMeasure (ν ⊗ₘ κ) := by
  obtain ⟨B_Y, hB_Y, hB_Y_sub, hB_Y_null⟩ := exists_borel_full_marczewskiReal hν
  let φ := MeasurableSpace.marczewskiReal Y
  have hcomap : MeasurableSpace.comap (Prod.map φ (id : B → B)) inferInstance = mY.prod mB := by
    rw [Prod.instMeasurableSpace, MeasurableSpace.comap_prodMap,
      MeasurableSpace.comap_marczewskiReal_eq, MeasurableSpace.comap_id]
  have hsub : B_Y ×ˢ (Set.univ : Set B) ⊆ Set.range (Prod.map φ id) := by
    rintro ⟨r, b⟩ ⟨hr, _⟩; obtain ⟨y, rfl⟩ := hB_Y_sub hr; exact ⟨(y, b), rfl⟩
  have hcompl_eq :
      (Prod.map φ (id : B → B) ⁻¹' (B_Y ×ˢ Set.univ))ᶜ = (φ ⁻¹' B_Y)ᶜ ×ˢ Set.univ := by
    ext ⟨y, b⟩; simp
  have hnull : (ν ⊗ₘ κ) (Prod.map φ (id : B → B) ⁻¹' (B_Y ×ˢ Set.univ))ᶜ = 0 := by
    rw [hcompl_eq, Measure.compProd_apply_prod
      (MeasurableSpace.measurable_marczewskiReal Y hB_Y).compl MeasurableSet.univ]
    simp only [measure_univ, setLIntegral_one, hB_Y_null]
  exact isPerfectMeasure_of_comap_eq_standardBorel hcomap
    (hB_Y.prod MeasurableSet.univ) hsub hnull

/-! ### 1. Integrals over Probability Measures -/

/-- Lebesgue integration of a measurable function `f : X → ℝ≥0∞` against `Measure.dirac x₀`. -/
theorem lintegral_dirac_eval {X : Type*} [MeasurableSpace X] (x₀ : X)
    {f : X → ℝ≥0∞} (hf : Measurable f) : ∫⁻ x, f x ∂Measure.dirac x₀ = f x₀ :=
  lintegral_dirac' x₀ hf

/-- Bochner integration of a measurable function `f : X → ℝ` against `Measure.dirac x₀`. -/
theorem integral_dirac_eval {X : Type*} [MeasurableSpace X] (x₀ : X)
    {f : X → ℝ} (hf : Measurable f) : ∫ x, f x ∂Measure.dirac x₀ = f x₀ :=
  integral_dirac' f x₀ hf.stronglyMeasurable

/-- Pullback identity for Lebesgue integration under a pushforward measure `P.map f`. -/
theorem lintegral_map_pullback {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) {f : X → Y} (hf : Measurable f) {φ : Y → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ y, φ y ∂(P.map f) = ∫⁻ x, φ (f x) ∂P :=
  lintegral_map hφ hf

/-- Pullback identity for Bochner integration under a pushforward measure `P.map f`. -/
theorem integral_map_pullback {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) {f : X → Y} (hf : Measurable f) {φ : Y → ℝ} (hφ : Measurable φ) :
    ∫ y, φ y ∂(P.map f) = ∫ x, φ (f x) ∂P :=
  MeasureTheory.integral_map hf.aemeasurable hφ.stronglyMeasurable.aestronglyMeasurable

/-- Integrating `Kernel.deterministic f hf` on a measurable set `B` yields `P (f ⁻¹' B)`. -/
theorem lintegral_deterministic_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) {f : X → Y} (hf : Measurable f) {B : Set Y} (hB : MeasurableSet B) :
    ∫⁻ x, Kernel.deterministic f hf x B ∂P = P (f ⁻¹' B) := by
  simp_rw [Kernel.deterministic_apply' _ _ hB]
  exact lintegral_indicator_one (hf hB)

/-! ### 2. The Category of Conditional Probabilities (`CondProbCat`) -/

universe u

/-- Objects of the category $\mathcal{P}$: countably generated measurable spaces. -/
structure CondProbCat : Type (u + 1) where
  /-- Construct an object of `CondProbCat` from a countably generated measurable space. -/
  of ::
  /-- Underlying carrier type. -/
  carrier : Type u
  [measurableSpace : MeasurableSpace carrier]
  [countablyGenerated : MeasurableSpace.CountablyGenerated carrier]

instance instCoeSortCondProbCat : CoeSort CondProbCat.{u} (Type u) := ⟨CondProbCat.carrier⟩

instance instMeasurableSpaceCondProbCat (X : CondProbCat.{u}) : MeasurableSpace X :=
  X.measurableSpace

instance instCountablyGeneratedCondProbCat (X : CondProbCat.{u}) :
    MeasurableSpace.CountablyGenerated X :=
  X.countablyGenerated

@[simp]
theorem CondProbCat.coe_of (X : Type u) [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] : (CondProbCat.of X : Type u) = X := rfl

instance instInhabitedCondProbCat : Inhabited CondProbCat.{u} := ⟨CondProbCat.of PUnit⟩

namespace CondProbCat

/-- Morphisms in `CondProbCat`: Markov kernels preserving perfection under composition
(`preservesPerfect`, capturing equiperfectness). -/
@[ext]
structure Hom (X Y : CondProbCat.{u}) : Type u where
  /-- Underlying Markov kernel. -/
  kernel : Kernel X Y
  [isMarkovKernel : IsMarkovKernel kernel]
  /-- Composition with any perfect probability measure yields a perfect probability measure. -/
  preservesPerfect :
    ∀ μ : Measure X, IsProbabilityMeasure μ → IsPerfectMeasure μ → IsPerfectMeasure (kernel ∘ₘ μ)

noncomputable instance instLargeCategory : LargeCategory CondProbCat.{u} where
  Hom X Y := Hom X Y
  id X :=
    { kernel := Kernel.id
      isMarkovKernel := inferInstance
      preservesPerfect := fun μ _ hμ ↦ by
        rw [Kernel.id, Measure.deterministic_comp_eq_map measurable_id, Measure.map_id]; exact hμ }
  comp T U :=
    { kernel := U.kernel ∘ₖ T.kernel
      isMarkovKernel := by
        have := T.isMarkovKernel; have := U.isMarkovKernel; infer_instance
      preservesPerfect := fun μ hμ hμp ↦ by
        have := T.isMarkovKernel; have := U.isMarkovKernel
        rw [← Measure.comp_assoc]
        exact U.preservesPerfect (T.kernel ∘ₘ μ) inferInstance (T.preservesPerfect μ hμ hμp) }
  id_comp T := Hom.ext (Kernel.comp_id T.kernel)
  comp_id T := Hom.ext (Kernel.id_comp T.kernel)
  assoc T U V := Hom.ext (Kernel.comp_assoc V.kernel U.kernel T.kernel).symm

instance instIsMarkovKernelHom {X Y : CondProbCat.{u}} (T : X ⟶ Y) :
    IsMarkovKernel T.kernel := T.isMarkovKernel

/-- Extensionality for morphisms in `CondProbCat`. -/
@[ext]
theorem hom_ext {X Y : CondProbCat.{u}} {T U : X ⟶ Y} (h : T.kernel = U.kernel) : T = U :=
  Hom.ext h

@[simp, grind =]
theorem id_kernel (X : CondProbCat.{u}) : (𝟙 X : X ⟶ X).kernel = Kernel.id := rfl

@[simp, grind =]
theorem comp_kernel {X Y Z : CondProbCat.{u}} (T : X ⟶ Y) (U : Y ⟶ Z) :
    (T ≫ U).kernel = U.kernel ∘ₖ T.kernel := rfl

/-- The identity morphism in `CondProbCat` is the Dirac kernel `δ_{Id_X}`. -/
theorem id_eq_dirac (X : CondProbCat.{u}) (x : X) :
    (𝟙 X : X ⟶ X).kernel x = Measure.dirac x := Kernel.id_apply x

/-- Composition in `CondProbCat` is marginalization over the intermediate space. -/
theorem comp_apply_lintegral {X Y Z : CondProbCat.{u}} (T : X ⟶ Y) (U : Y ⟶ Z) (x : X)
    {C : Set Z} (hC : MeasurableSet C) :
    (T ≫ U).kernel x C = ∫⁻ y, U.kernel y C ∂(T.kernel x) := by
  rw [comp_kernel, Kernel.comp_apply' _ _ _ hC]

/-- The $P$-expectation $\mathbb{E}_P[f] = \int_X f(x)\,dP$. -/
noncomputable def expectation {X : Type*} [MeasurableSpace X] (P : Measure X)
    (f : X → ℝ) : ℝ := ∫ x, f x ∂P

/-- Definitional equation for `CondProbCat.expectation`. -/
theorem expectation_def {X : Type*} [MeasurableSpace X] (P : Measure X) (f : X → ℝ) :
    expectation P f = ∫ x, f x ∂P := rfl

/-- Real-valued composition formula $(U \circ T)(C \mid x) = \mathbb{E}_{T_x}[U_C]$. -/
theorem comp_apply_expectation {X Y Z : CondProbCat.{u}} (T : X ⟶ Y) (U : Y ⟶ Z) (x : X)
    {C : Set Z} (hC : MeasurableSet C) :
    ((T ≫ U).kernel x C).toReal = expectation (T.kernel x) (fun y ↦ (U.kernel y C).toReal) := by
  rw [expectation_def, comp_apply_lintegral T U x hC]
  exact (integral_toReal (U.kernel.measurable_coe hC).aemeasurable
    (ae_of_all _ fun y ↦ measure_lt_top (U.kernel y) C)).symm

/-- Every fiber `T.kernel x` of a `CondProbCat` morphism is a perfect probability measure. -/
theorem isPerfectMeasure_fiber {X Y : CondProbCat.{u}} (T : X ⟶ Y) (x : X) :
    IsPerfectMeasure (T.kernel x) := by
  have hcomp : T.kernel ∘ₘ Measure.dirac x = T.kernel x :=
    Measure.dirac_bind T.kernel.measurable x
  rw [← hcomp]
  exact T.preservesPerfect (Measure.dirac x) inferInstance (isPerfectMeasure_dirac x)

/-- Lift any Markov kernel into a standard Borel object to a morphism in `CondProbCat`. -/
noncomputable def ofStandardBorel {X Y : CondProbCat.{u}} (K : Kernel X Y)
    [StandardBorelSpace Y] [IsMarkovKernel K] : X ⟶ Y where
  kernel := K
  isMarkovKernel := inferInstance
  preservesPerfect μ _ _ := isPerfectMeasure_of_standardBorelSpace (K ∘ₘ μ)

@[simp, grind =]
theorem ofStandardBorel_kernel {X Y : CondProbCat.{u}} (K : Kernel X Y)
    [StandardBorelSpace Y] [IsMarkovKernel K] : (ofStandardBorel K : X ⟶ Y).kernel = K := rfl

/-- Lift any Markov kernel into a countable object to a morphism in `CondProbCat`. -/
noncomputable def ofCountable {X Y : CondProbCat.{u}} (K : Kernel X Y)
    [Countable Y] [IsMarkovKernel K] : X ⟶ Y where
  kernel := K
  isMarkovKernel := inferInstance
  preservesPerfect μ _ _ := isPerfectMeasure_of_countable (K ∘ₘ μ)

@[simp, grind =]
theorem ofCountable_kernel {X Y : CondProbCat.{u}} (K : Kernel X Y)
    [Countable Y] [IsMarkovKernel K] : (ofCountable K : X ⟶ Y).kernel = K := rfl

/-- Embed a measurable function `f : X → Y` into `CondProbCat` as the Dirac kernel `δ_f`. -/
noncomputable def ofMeasurable {X Y : CondProbCat.{u}} (f : X → Y) (hf : Measurable f) :
    X ⟶ Y where
  kernel := Kernel.deterministic f hf
  isMarkovKernel := inferInstance
  preservesPerfect μ _ hμp := by rw [Measure.deterministic_comp_eq_map hf]; exact hμp.map hf

@[simp, grind =]
theorem ofMeasurable_kernel {X Y : CondProbCat.{u}} (f : X → Y) (hf : Measurable f) :
    (ofMeasurable f hf : X ⟶ Y).kernel = Kernel.deterministic f hf := rfl

@[simp]
theorem ofMeasurable_id (X : CondProbCat.{u}) :
    ofMeasurable (id : X → X) measurable_id = 𝟙 X := by ext : 1; rfl

@[simp]
theorem ofMeasurable_comp {X Y Z : CondProbCat.{u}} {f : X → Y} {g : Y → Z}
    (hf : Measurable f) (hg : Measurable g) :
    ofMeasurable (g ∘ f) (hg.comp hf) = ofMeasurable f hf ≫ ofMeasurable g hg := by
  ext : 1; exact (Kernel.deterministic_comp_deterministic hf hg).symm

/-- `δ_f(B | x) = 𝟙_{f⁻¹(B)}(x)`. -/
theorem ofMeasurable_apply_eq_indicator {X Y : CondProbCat.{u}} (f : X → Y)
    (hf : Measurable f) (x : X) {B : Set Y} (hB : MeasurableSet B) :
    (ofMeasurable f hf : X ⟶ Y).kernel x B = (f ⁻¹' B).indicator 1 x := by
  rw [ofMeasurable_kernel, Kernel.deterministic_apply' _ _ hB]; rfl

/-! ### 3. Terminal Object and Distributions -/

/-- Canonical terminal object $1 = \{\star\}$ in `CondProbCat`. -/
abbrev terminal : CondProbCat.{u} := CondProbCat.of PUnit

/-- The unique morphism from any `X : CondProbCat` to `terminal`. -/
noncomputable def terminalFrom (X : CondProbCat.{u}) : X ⟶ terminal :=
  ofMeasurable (fun _ ↦ PUnit.unit) measurable_const

@[simp, grind =]
theorem terminalFrom_kernel (X : CondProbCat.{u}) :
    (terminalFrom X : X ⟶ terminal).kernel =
      Kernel.deterministic (fun _ ↦ PUnit.unit) measurable_const := rfl

/-- Any nonempty countably generated space equipped with the indiscrete $\sigma$-algebra `⊥` is
terminal in `CondProbCat`. -/
noncomputable def isTerminalOfIndiscrete (Y : CondProbCat.{u}) [Nonempty Y]
    (hY : Y.measurableSpace = ⊥) : Limits.IsTerminal Y := by
  let y₀ : Y := Classical.arbitrary Y
  refine Limits.IsTerminal.ofUniqueHom
    (fun X ↦ ofMeasurable (fun _ ↦ y₀) measurable_const) (fun X m ↦ ?_)
  ext x s hs
  rw [ofMeasurable_kernel, Kernel.deterministic_apply' _ _ hs]
  rcases MeasurableSpace.measurableSet_bot_iff.mp
      (hY ▸ (hs : MeasurableSet[Y.measurableSpace] s) : MeasurableSet[⊥] s) with rfl | rfl
  · simp
  · simp [measure_univ]

/-- `CondProbCat.terminal` is a terminal object in `CondProbCat`. -/
noncomputable def terminalIsTerminal : Limits.IsTerminal (terminal : CondProbCat.{u}) := by
  refine Limits.IsTerminal.ofUniqueHom terminalFrom (fun X m ↦ ?_)
  ext x s hs
  rw [terminalFrom_kernel, Kernel.deterministic_apply' _ _ hs]
  have := m.isMarkovKernel
  by_cases hmem : PUnit.unit ∈ s
  · have hs_univ : s = Set.univ := by ext u; cases u; simp [hmem]
    simp [hs_univ]
  · have hs_empty : s = ∅ := by ext u; cases u; simp [hmem]
    simp [hs_empty]

/-- Represent a perfect probability measure `P` on `X` as an arrow `terminal ⟶ X`. -/
noncomputable def distFromUnit (X : CondProbCat.{u}) (P : Measure X)
    [IsProbabilityMeasure P] (hP : IsPerfectMeasure P) : terminal.{u} ⟶ X where
  kernel := Kernel.const PUnit P
  isMarkovKernel := inferInstance
  preservesPerfect μ hμ _ := by
    have hcomp : Kernel.const PUnit P ∘ₘ μ = P := by
      ext s hs; rw [Measure.bind_apply hs (Kernel.aemeasurable _)]; simp
    rw [hcomp]; exact hP

/-- Extract the underlying probability measure from a distribution morphism `terminal ⟶ X`. -/
noncomputable def toMeasure {X : CondProbCat.{u}} (P : terminal.{u} ⟶ X) : Measure X :=
  P.kernel PUnit.unit

/-- Definitional equation for `CondProbCat.toMeasure`. -/
theorem toMeasure_def {X : CondProbCat.{u}} (P : terminal.{u} ⟶ X) :
    toMeasure P = P.kernel PUnit.unit := rfl

instance instIsProbabilityMeasureToMeasure {X : CondProbCat.{u}} (P : terminal.{u} ⟶ X) :
    IsProbabilityMeasure (toMeasure P) := by
  have := P.isMarkovKernel
  rw [toMeasure_def]
  infer_instance

/-- Every distribution morphism `P : terminal ⟶ X` yields a perfect probability measure. -/
theorem isPerfectMeasure_toMeasure {X : CondProbCat.{u}} (P : terminal.{u} ⟶ X) :
    IsPerfectMeasure (toMeasure P) := isPerfectMeasure_fiber P PUnit.unit

@[simp, grind =]
theorem toMeasure_distFromUnit (X : CondProbCat.{u}) (P : Measure X)
    [IsProbabilityMeasure P] (hP : IsPerfectMeasure P) :
    toMeasure (distFromUnit X P hP) = P := Kernel.const_apply P PUnit.unit

@[simp, grind =]
theorem toMeasure_comp {X Y : CondProbCat.{u}} (P : terminal.{u} ⟶ X) (T : X ⟶ Y) :
    toMeasure (P ≫ T) = T.kernel ∘ₘ toMeasure P := by
  rw [toMeasure_def, toMeasure_def, comp_kernel, Kernel.comp_apply]

/-- Distributions `terminal ⟶ X` are uniquely determined by their underlying measures. -/
theorem toMeasure_injective {X : CondProbCat.{u}} :
    Function.Injective (toMeasure (X := X)) := fun P Q hPQ ↦ by
  ext u s hs; cases u; exact congrArg (fun μ : Measure X ↦ μ s) hPQ

/-- Discrete decomposition of a finite probability measure: $P = \sum_x P(\{x\}) \delta_x$ with
$\sum_x P(\{x\}) = 1$. -/
theorem prob_eq_sum_dirac_of_finite {X : Type*} [MeasurableSpace X] [Fintype X]
    [MeasurableSingletonClass X] (P : Measure X) [IsProbabilityMeasure P] :
    P = ∑ x : X, P {x} • Measure.dirac x ∧ ∑ x : X, P {x} = 1 := by
  refine ⟨?_, ?_⟩
  · have hsum := Measure.sum_smul_dirac P; rw [Measure.sum_fintype] at hsum; exact hsum.symm
  · have h1 := measure_univ (μ := P)
    rw [← Measure.sum_smul_dirac P, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype] at h1
    simp

/-! ### 4. Weak Products, Tensor Products, and Joint Distributions -/

/-- The product object $X \times Y$ in `CondProbCat` carrying the product $\sigma$-algebra. -/
abbrev prod (X Y : CondProbCat.{u}) : CondProbCat.{u} := CondProbCat.of (X × Y)

/-- Canonical first projection $\delta_{\pi_X} : X \times Y \to X$. -/
noncomputable def fst (X Y : CondProbCat.{u}) : prod X Y ⟶ X :=
  ofMeasurable Prod.fst measurable_fst

/-- Canonical second projection $\delta_{\pi_Y} : X \times Y \to Y$. -/
noncomputable def snd (X Y : CondProbCat.{u}) : prod X Y ⟶ Y :=
  ofMeasurable Prod.snd measurable_snd

/-- Coordinate swap $\delta_{\mathrm{swap}} : X \times Y \to Y \times X$. -/
noncomputable def swap (X Y : CondProbCat.{u}) : prod X Y ⟶ prod Y X :=
  ofMeasurable Prod.swap measurable_swap

theorem toMeasure_comp_fst {X Y : CondProbCat.{u}} (J : terminal.{u} ⟶ prod X Y) :
    toMeasure (J ≫ fst X Y) = (toMeasure J).fst := by
  rw [toMeasure_comp, fst, ofMeasurable_kernel, Measure.deterministic_comp_eq_map]; rfl

theorem toMeasure_comp_snd {X Y : CondProbCat.{u}} (J : terminal.{u} ⟶ prod X Y) :
    toMeasure (J ≫ snd X Y) = (toMeasure J).snd := by
  rw [toMeasure_comp, snd, ofMeasurable_kernel, Measure.deterministic_comp_eq_map]; rfl

theorem toMeasure_comp_swap {X Y : CondProbCat.{u}} (J : terminal.{u} ⟶ prod X Y) :
    toMeasure (J ≫ swap X Y) = (toMeasure J).map Prod.swap := by
  rw [toMeasure_comp, swap, ofMeasurable_kernel, Measure.deterministic_comp_eq_map]

/-- Tensor product distribution $P \otimes Q : 1 \to X \times Y$. -/
noncomputable def tensorProd {X Y : CondProbCat.{u}}
    (P : terminal.{u} ⟶ X) (Q : terminal.{u} ⟶ Y) : terminal.{u} ⟶ prod X Y :=
  distFromUnit (prod X Y) ((toMeasure P).prod (toMeasure Q))
    (isPerfectMeasure_prod (isPerfectMeasure_toMeasure P) (isPerfectMeasure_toMeasure Q))

@[simp, grind =]
theorem toMeasure_tensorProd {X Y : CondProbCat.{u}}
    (P : terminal.{u} ⟶ X) (Q : terminal.{u} ⟶ Y) :
    toMeasure (tensorProd P Q) = (toMeasure P).prod (toMeasure Q) := toMeasure_distFromUnit _ _ _

/-- First marginal of `tensorProd P Q` is `P`. -/
@[simp]
theorem tensorProd_comp_fst {X Y : CondProbCat.{u}}
    (P : terminal.{u} ⟶ X) (Q : terminal.{u} ⟶ Y) : tensorProd P Q ≫ fst X Y = P :=
  toMeasure_injective (by rw [toMeasure_comp_fst, toMeasure_tensorProd, Measure.fst_prod])

/-- Second marginal of `tensorProd P Q` is `Q`. -/
@[simp]
theorem tensorProd_comp_snd {X Y : CondProbCat.{u}}
    (P : terminal.{u} ⟶ X) (Q : terminal.{u} ⟶ Y) : tensorProd P Q ≫ snd X Y = Q :=
  toMeasure_injective (by rw [toMeasure_comp_snd, toMeasure_tensorProd, Measure.snd_prod])

/-- Fubini symmetry for `tensorProd` and rectangular product evaluation. -/
theorem prod_measure_comm {X Y : CondProbCat.{u}}
    (P : terminal.{u} ⟶ X) (Q : terminal.{u} ⟶ Y) :
    tensorProd P Q ≫ swap X Y = tensorProd Q P ∧
      ∀ (A : Set X) (B : Set Y),
        toMeasure (tensorProd P Q) (A ×ˢ B) = toMeasure P A * toMeasure Q B := by
  refine ⟨toMeasure_injective ?_, fun A B ↦ ?_⟩
  · rw [toMeasure_comp_swap, toMeasure_tensorProd, toMeasure_tensorProd, Measure.prod_swap]
  · rw [toMeasure_tensorProd, Measure.prod_prod]

private lemma isProbability_half_dirac {Z : Type*} [MeasurableSpace Z] (z₁ z₂ : Z) :
    IsProbabilityMeasure
      ((1 / 2 : ℝ≥0∞) • Measure.dirac z₁ + (1 / 2 : ℝ≥0∞) • Measure.dirac z₂) :=
  ⟨by
    simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩

private lemma isPerfectMeasure_half_dirac {Z : Type*} [MeasurableSpace Z] (z₁ z₂ : Z) :
    IsPerfectMeasure
      ((1 / 2 : ℝ≥0∞) • Measure.dirac z₁ + (1 / 2 : ℝ≥0∞) • Measure.dirac z₂) := by
  rw [isPerfectMeasure_iff]
  intro f hf E hE
  classical
  let S : Set ℝ := {f z₁, f z₂} ∩ E
  have hS : MeasurableSet S := ((Set.toFinite {f z₁, f z₂}).inter_of_left E).measurableSet
  refine ⟨S, hS, Set.inter_subset_right, ?_⟩
  have h1 : z₁ ∉ f ⁻¹' (E \ S) := fun h ↦ h.2 ⟨by simp, h.1⟩
  have h2 : z₂ ∉ f ⁻¹' (E \ S) := fun h ↦ h.2 ⟨by simp, h.1⟩
  have hpre : MeasurableSet (f ⁻¹' (E \ S)) := hE.diff (hf hS)
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ hpre, Measure.dirac_apply' _ hpre,
    Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, mul_zero, add_zero]

/-- Non-uniqueness of weak products in `CondProbCat`: whenever `X` and `Y` each admit a
nontrivial measurable subset, there exist marginals `P : 1 ⟶ X`, `Q : 1 ⟶ Y`, and a joint
distribution `J : 1 ⟶ X × Y` sharing those marginals with `J ≠ tensorProd P Q`. -/
theorem exists_nonUnique_weakProduct_pairing {X Y : CondProbCat.{u}}
    (hX : ∃ A : Set X, MeasurableSet A ∧ A.Nonempty ∧ Aᶜ.Nonempty)
    (hY : ∃ B : Set Y, MeasurableSet B ∧ B.Nonempty ∧ Bᶜ.Nonempty) :
    ∃ (P : terminal.{u} ⟶ X) (Q : terminal.{u} ⟶ Y) (J : terminal.{u} ⟶ prod X Y),
      J ≫ fst X Y = P ∧ J ≫ snd X Y = Q ∧ J ≠ tensorProd P Q := by
  obtain ⟨A, hA, ⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ := hX
  obtain ⟨B, hB, ⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩ := hY
  let μP : Measure X := (1 / 2 : ℝ≥0∞) • Measure.dirac x₁ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₂
  let μQ : Measure Y := (1 / 2 : ℝ≥0∞) • Measure.dirac y₁ + (1 / 2 : ℝ≥0∞) • Measure.dirac y₂
  let μJ : Measure (X × Y) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac (x₁, y₁) + (1 / 2 : ℝ≥0∞) • Measure.dirac (x₂, y₂)
  have hμP_prob := isProbability_half_dirac x₁ x₂
  have hμQ_prob := isProbability_half_dirac y₁ y₂
  have hμJ_prob := isProbability_half_dirac (x₁, y₁) (x₂, y₂)
  let P := distFromUnit X μP (isPerfectMeasure_half_dirac x₁ x₂)
  let Q := distFromUnit Y μQ (isPerfectMeasure_half_dirac y₁ y₂)
  let J := distFromUnit (prod X Y) μJ (isPerfectMeasure_half_dirac (x₁, y₁) (x₂, y₂))
  have hμJ_fst : μJ.fst = μP := by
    ext S hS; rw [Measure.fst_apply hS]
    simp only [μJ, μP, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurable_fst hS), Measure.dirac_apply' _ hS]
    by_cases h1 : x₁ ∈ S <;> by_cases h2 : x₂ ∈ S <;> simp [h1, h2]
  have hμJ_snd : μJ.snd = μQ := by
    ext S hS; rw [Measure.snd_apply hS]
    simp only [μJ, μQ, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurable_snd hS), Measure.dirac_apply' _ hS]
    by_cases h1 : y₁ ∈ S <;> by_cases h2 : y₂ ∈ S <;> simp [h1, h2]
  refine ⟨P, Q, J, toMeasure_injective ?_, toMeasure_injective ?_, fun hEq ↦ ?_⟩
  · rw [toMeasure_comp_fst, toMeasure_distFromUnit]; exact hμJ_fst
  · rw [toMeasure_comp_snd, toMeasure_distFromUnit]; exact hμJ_snd
  · have hrect := congrArg (fun m : terminal.{u} ⟶ prod X Y ↦ toMeasure m (A ×ˢ B)) hEq
    rw [toMeasure_distFromUnit, toMeasure_tensorProd, Measure.prod_prod,
      toMeasure_distFromUnit, toMeasure_distFromUnit] at hrect
    have hx₂' : x₂ ∉ A := hx₂; have hy₂' : y₂ ∉ B := hy₂
    have hJ_val : μJ (A ×ˢ B) = 1 / 2 := by
      simp [μJ, Measure.dirac_apply' _ (hA.prod hB), hx₁, hy₁, hx₂']
    have hP_val : μP A = 1 / 2 := by simp [μP, Measure.dirac_apply' _ hA, hx₁, hx₂']
    have hQ_val : μQ B = 1 / 2 := by simp [μQ, Measure.dirac_apply' _ hB, hy₁, hy₂']
    rw [hJ_val, hP_val, hQ_val] at hrect
    have h1 : (1 / 2 : ℝ≥0∞) = 1 :=
      (ENNReal.mul_eq_left (by norm_num) (by simp)).mp hrect.symm
    rw [one_div, ENNReal.inv_eq_one] at h1; norm_num at h1

/-- Joint distribution $J_h : 1 \to X \times Y$ determined by `P : 1 ⟶ X` and `h : X ⟶ Y`. -/
noncomputable def jointOfLeftCond {X Y : CondProbCat.{u}}
    (P : terminal.{u} ⟶ X) (h : X ⟶ Y) : terminal.{u} ⟶ prod X Y :=
  distFromUnit (prod X Y) ((toMeasure P) ⊗ₘ h.kernel) <| by
    refine isPerfectMeasure_of_fst_snd ?_ ?_
    · simpa using isPerfectMeasure_toMeasure P
    · rw [Measure.snd_compProd]
      exact h.preservesPerfect (toMeasure P) inferInstance (isPerfectMeasure_toMeasure P)

@[simp, grind =]
theorem toMeasure_jointOfLeftCond {X Y : CondProbCat.{u}}
    (P : terminal.{u} ⟶ X) (h : X ⟶ Y) :
    toMeasure (jointOfLeftCond P h) = (toMeasure P) ⊗ₘ h.kernel := toMeasure_distFromUnit _ _ _

/-- Rectangular formula $J_h(A \times B) = \int_A h_B \, dP_X$. -/
theorem jointOfLeftCond_apply_prod {X Y : CondProbCat.{u}}
    (P : terminal.{u} ⟶ X) (h : X ⟶ Y) {A : Set X} {B : Set Y}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    toMeasure (jointOfLeftCond P h) (A ×ˢ B) = ∫⁻ a in A, h.kernel a B ∂(toMeasure P) := by
  rw [toMeasure_jointOfLeftCond, Measure.compProd_apply_prod hA hB]

@[simp]
theorem jointOfLeftCond_comp_fst {X Y : CondProbCat.{u}}
    (P : terminal.{u} ⟶ X) (h : X ⟶ Y) : jointOfLeftCond P h ≫ fst X Y = P :=
  toMeasure_injective (by rw [toMeasure_comp_fst, toMeasure_jointOfLeftCond, Measure.fst_compProd])

@[simp]
theorem jointOfLeftCond_comp_snd {X Y : CondProbCat.{u}}
    (P : terminal.{u} ⟶ X) (h : X ⟶ Y) : jointOfLeftCond P h ≫ snd X Y = P ≫ h :=
  toMeasure_injective (by
    rw [toMeasure_comp_snd, toMeasure_jointOfLeftCond, Measure.snd_compProd, toMeasure_comp])

/-- Joint distribution $J_k : 1 \to X \times Y$ determined by `Q : 1 ⟶ Y` and `k : Y ⟶ X`. -/
noncomputable def jointOfRightCond {X Y : CondProbCat.{u}}
    (Q : terminal.{u} ⟶ Y) (k : Y ⟶ X) : terminal.{u} ⟶ prod X Y :=
  jointOfLeftCond Q k ≫ swap Y X

@[simp, grind =]
theorem toMeasure_jointOfRightCond {X Y : CondProbCat.{u}}
    (Q : terminal.{u} ⟶ Y) (k : Y ⟶ X) :
    toMeasure (jointOfRightCond Q k) = ((toMeasure Q) ⊗ₘ k.kernel).map Prod.swap := by
  rw [jointOfRightCond, toMeasure_comp_swap, toMeasure_jointOfLeftCond]

/-- Rectangular formula $J_k(A \times B) = \int_B k_A \, dP_Y$. -/
theorem jointOfRightCond_apply_prod {X Y : CondProbCat.{u}}
    (Q : terminal.{u} ⟶ Y) (k : Y ⟶ X) {A : Set X} {B : Set Y}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    toMeasure (jointOfRightCond Q k) (A ×ˢ B) = ∫⁻ b in B, k.kernel b A ∂(toMeasure Q) := by
  rw [toMeasure_jointOfRightCond, Measure.map_apply measurable_swap (hA.prod hB),
    Set.preimage_swap_prod, Measure.compProd_apply_prod hB hA]

@[simp]
theorem jointOfRightCond_comp_fst {X Y : CondProbCat.{u}}
    (Q : terminal.{u} ⟶ Y) (k : Y ⟶ X) : jointOfRightCond Q k ≫ fst X Y = Q ≫ k :=
  toMeasure_injective <| by
    rw [toMeasure_comp_fst, toMeasure_jointOfRightCond, Measure.fst_map_swap, Measure.snd_compProd,
      toMeasure_comp]

@[simp]
theorem jointOfRightCond_comp_snd {X Y : CondProbCat.{u}}
    (Q : terminal.{u} ⟶ Y) (k : Y ⟶ X) : jointOfRightCond Q k ≫ snd X Y = Q :=
  toMeasure_injective <| by
    rw [toMeasure_comp_snd, toMeasure_jointOfRightCond, Measure.snd_map_swap, Measure.fst_compProd]

/-- Compatibility condition: $J_h = J_k$ iff
$\int_A h_B \, dP_X = \int_B k_A \, dP_Y$ on all measurable rectangles $A \times B$. -/
theorem jointOfLeftCond_eq_jointOfRightCond_iff {X Y : CondProbCat.{u}}
    (P : terminal.{u} ⟶ X) (Q : terminal.{u} ⟶ Y) (h : X ⟶ Y) (k : Y ⟶ X) :
    jointOfLeftCond P h = jointOfRightCond Q k ↔
      ∀ (A : Set X) (B : Set Y), MeasurableSet A → MeasurableSet B →
        ∫⁻ a in A, h.kernel a B ∂(toMeasure P) = ∫⁻ b in B, k.kernel b A ∂(toMeasure Q) := by
  rw [← toMeasure_injective.eq_iff, toMeasure_jointOfLeftCond, toMeasure_jointOfRightCond,
    eq_comm, map_swap_compProd_eq_iff]
  constructor
  · intro hEq A B hA hB
    have h1 := hEq A B hA hB
    rw [Measure.compProd_apply_prod hA hB] at h1
    exact h1.symm
  · intro hEq A B hA hB
    rw [Measure.compProd_apply_prod hA hB, hEq A B hA hB]

/-- Independence in `CondProbCat`: if `h : X ⟶ Y` factors through `terminal` as `Q ∘ !_X`, then
`jointOfLeftCond P h = tensorProd P Q`. -/
theorem isIndependent_of_factors_through_terminal {X Y : CondProbCat.{u}}
    (P : terminal.{u} ⟶ X) (Q : terminal.{u} ⟶ Y) (h : X ⟶ Y)
    (hh : h = terminalFrom X ≫ Q) : jointOfLeftCond P h = tensorProd P Q := by
  refine toMeasure_injective ?_
  rw [toMeasure_jointOfLeftCond, toMeasure_tensorProd, hh]
  have hk : (terminalFrom X ≫ Q).kernel = Kernel.const X (toMeasure Q) := by
    ext x s hs
    rw [comp_kernel, Kernel.comp_apply' _ _ _ hs, terminalFrom_kernel,
      Kernel.deterministic_apply, lintegral_dirac' _ (Q.kernel.measurable_coe hs),
      Kernel.const_apply, toMeasure_def]
  rw [hk, Measure.compProd_const]

/-! ### 5. Regular Conditional Probabilities and Inference Existence -/

private lemma prod_map_eq_map_prod {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] (μ : Measure A) (ν : Measure B)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : A → C} {g : B → D}
    (hf : Measurable f) (hg : Measurable g) :
    (μ.map f).prod (ν.map g) = (μ.prod ν).map (Prod.map f g) := by
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  have hpre : Prod.map f g ⁻¹' (s ×ˢ t) = (f ⁻¹' s) ×ˢ (g ⁻¹' t) := rfl
  rw [Measure.map_apply (hf.prodMap hg) (hs.prod ht), hpre,
    Measure.prod_prod, Measure.map_apply hf hs, Measure.map_apply hg ht]

private lemma sectionKernel_rect_of_comp_snd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {P_Y : Measure Y} {J : Measure (X × Y)}
    (f' : Kernel Y (X × Y)) (hPush : f' ∘ₘ P_Y = J)
    (hSect : Kernel.deterministic Prod.snd measurable_snd ∘ₖ f' = Kernel.id)
    {A : Set X} {B C : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) :
    ∫⁻ p in A ×ˢ B, (Kernel.deterministic Prod.snd measurable_snd : Kernel (X × Y) Y) p C ∂J =
      ∫⁻ y in C, f' y (A ×ˢ B) ∂P_Y := by
  classical
  have hDet : ∀ (y : Y) (D : Set Y), MeasurableSet D → f' y (Set.univ ×ˢ D) =
      if y ∈ D then 1 else 0 := fun y D hD ↦ by
    have h1 := DFunLike.congr_fun (DFunLike.congr_fun hSect y) D
    rw [Kernel.comp_apply' (Kernel.deterministic Prod.snd measurable_snd) f' y hD,
      lintegral_deterministic_apply (f' y) measurable_snd hD,
      ← Set.univ_prod, Kernel.id_apply, Measure.dirac_apply' y hD] at h1
    by_cases hy : y ∈ D <;> simpa [hy] using h1
  have hNull : ∀ (y : Y) (D : Set Y), MeasurableSet D → y ∉ D → f' y (A ×ˢ D) = 0 :=
    fun y D hD hy ↦ by
      have hsub : A ×ˢ D ⊆ Set.univ ×ˢ D := by rintro ⟨x, y'⟩ ⟨_, hy'⟩; exact ⟨Set.mem_univ x, hy'⟩
      exact le_zero_iff.mp ((measure_mono hsub).trans_eq (by simp [hDet y D hD, hy]))
  have hFull : ∀ (y : Y) (D : Set Y), MeasurableSet D → y ∈ D →
      f' y (A ×ˢ D) = f' y (A ×ˢ Set.univ) := fun y D hD hy ↦ by
    have hsplit : A ×ˢ Set.univ = (A ×ˢ D) ∪ (A ×ˢ Dᶜ) := by
      ext ⟨x, y'⟩; simp only [mem_prod, mem_univ, mem_union, mem_compl_iff]; tauto
    have hdisj : Disjoint (A ×ˢ D) (A ×ˢ Dᶜ) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    rw [hsplit, measure_union hdisj (hA.prod hD.compl),
      hNull y Dᶜ hD.compl (by simp [hy]), add_zero]
  have hL : ∫⁻ p in A ×ˢ B,
      (Kernel.deterministic Prod.snd measurable_snd : Kernel (X × Y) Y) p C ∂J =
      J (A ×ˢ (B ∩ C)) := by
    have hfun : ∀ p : X × Y, (Kernel.deterministic Prod.snd measurable_snd : Kernel (X × Y) Y) p C =
        (Set.univ ×ˢ C).indicator 1 p := fun p ↦ by
      rw [Kernel.deterministic_apply' _ _ hC]; by_cases hp : p.2 ∈ C <;> simp [hp]
    simp_rw [hfun]
    rw [lintegral_indicator_one (MeasurableSet.univ.prod hC),
      Measure.restrict_apply (MeasurableSet.univ.prod hC), Set.prod_inter_prod, Set.univ_inter,
      Set.inter_comm C B]
  have hR1 : ∫⁻ y in C, f' y (A ×ˢ B) ∂P_Y = ∫⁻ y in B ∩ C, f' y (A ×ˢ Set.univ) ∂P_Y := by
    have hfun : ∀ y : Y, f' y (A ×ˢ B) =
        B.indicator (fun y ↦ f' y (A ×ˢ Set.univ)) y := fun y ↦ by
      by_cases hy : y ∈ B <;> simp [hy, hFull, hNull, hB]
    simp_rw [hfun]; rw [lintegral_indicator hB, Measure.restrict_restrict hB]
  have hR2 : ∫⁻ y in B ∩ C, f' y (A ×ˢ Set.univ) ∂P_Y = ∫⁻ y, f' y (A ×ˢ (B ∩ C)) ∂P_Y := by
    have hfun : ∀ y : Y, f' y (A ×ˢ (B ∩ C)) =
        (B ∩ C).indicator (fun y ↦ f' y (A ×ˢ Set.univ)) y := fun y ↦ by
      by_cases hy : y ∈ B ∩ C <;> simp [hy, hFull, hNull, hB.inter hC]
    simp_rw [hfun]; rw [lintegral_indicator (hB.inter hC)]
  rw [hL, hR1, hR2, ← Measure.bind_apply (hA.prod (hB.inter hC)) f'.aemeasurable, hPush]

/-- Existence and uniqueness of regular conditional distributions: given countably generated spaces
`X` and `Y` and a joint distribution `J : 1 ⟶ X × Y` with marginal `P_Y = δ_{π_Y} ∘ J`, there
exists a `CondProbCat` arrow `f : Y ⟶ X × Y` making `f ∘ P_Y = J` and `δ_{π_Y} ∘ f = 1_Y` commute
and satisfying the rectangular integral identity, uniquely up to `P_Y`-measure zero among all
arrows satisfying the rectangular integral identity. -/
theorem regularConditional {X Y : CondProbCat.{u}} (J : terminal.{u} ⟶ prod X Y) :
    let P_Y := J ≫ snd X Y
    ∃ f : Y ⟶ prod X Y,
      P_Y ≫ f = J ∧ f ≫ snd X Y = 𝟙 Y ∧
      (∀ (A : Set X) (B C : Set Y), MeasurableSet A → MeasurableSet B → MeasurableSet C →
        ∫⁻ p in A ×ˢ B, (snd X Y).kernel p C ∂(toMeasure J) =
          ∫⁻ y in C, f.kernel y (A ×ˢ B) ∂(toMeasure P_Y)) ∧
      (∀ f' : Y ⟶ prod X Y,
        (∀ (A : Set X) (B C : Set Y), MeasurableSet A → MeasurableSet B → MeasurableSet C →
          ∫⁻ p in A ×ˢ B, (snd X Y).kernel p C ∂(toMeasure J) =
            ∫⁻ y in C, f'.kernel y (A ×ˢ B) ∂(toMeasure P_Y)) →
        f'.kernel =ᵐ[toMeasure P_Y] f.kernel) := by
  intro P_Y
  let μJ : Measure (X × Y) := toMeasure J
  have hJ_prob : @IsProbabilityMeasure (X × Y) Prod.instMeasurableSpace μJ :=
    instIsProbabilityMeasureToMeasure J
  let φ : X → ℝ := MeasurableSpace.marczewskiReal X
  have hφ_fst : Measurable (φ ∘ Prod.fst : X × Y → ℝ) :=
    (MeasurableSpace.measurable_marczewskiReal X).comp measurable_fst
  have hpre_univ : (φ ∘ Prod.fst : X × Y → ℝ) ⁻¹' Set.range φ = Set.univ := by ext ⟨x, y⟩; simp
  obtain ⟨B, hB, hB_sub, hB_sdiff_null⟩ := (isPerfectMeasure_iff.mp (isPerfectMeasure_toMeasure J))
    (φ ∘ Prod.fst) hφ_fst (Set.range φ) (hpre_univ ▸ MeasurableSet.univ)
  have hBc_null : μJ ((φ ∘ Prod.fst : X × Y → ℝ) ⁻¹' B)ᶜ = 0 := by
    have heq : ((φ ∘ Prod.fst : X × Y → ℝ) ⁻¹' B)ᶜ = (φ ∘ Prod.fst) ⁻¹' (Set.range φ \ B) := by
      ext ⟨x, y⟩; simp
    rwa [heq]
  have hB_full : μJ ((φ ∘ Prod.fst : X × Y → ℝ) ⁻¹' B) = 1 :=
    (prob_compl_eq_zero_iff (hφ_fst hB)).mp hBc_null
  have hB_ne : B.Nonempty := by
    by_contra hempty; rw [not_nonempty_iff_eq_empty] at hempty
    rw [hempty, preimage_empty, measure_empty] at hB_full; exact zero_ne_one hB_full
  have hNonemptyB : Nonempty B := hB_ne.to_subtype
  have hStdB : StandardBorelSpace B := hB.standardBorel
  let ψ : X × Y → Y × ℝ := fun p ↦ (p.2, φ p.1)
  have hψ : Measurable ψ := measurable_snd.prodMk hφ_fst
  let ι : Y × B → Y × ℝ := Prod.map id ((↑) : B → ℝ)
  have hι : MeasurableEmbedding ι :=
    MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtype_coe hB)
  let J_B : Measure (Y × B) := (μJ.map ψ).comap ι
  have hJB_rect : ∀ (D : Set Y) (C : Set ℝ), MeasurableSet D → MeasurableSet C →
      J_B (D ×ˢ (((↑) : B → ℝ) ⁻¹' C)) = μJ ((φ ⁻¹' C) ×ˢ D) := fun D C hD hC ↦ by
    rw [Measure.comap_apply ι hι.injective (fun _ hs ↦ hι.measurableSet_image.mpr hs)
      (μJ.map ψ) (hD.prod (measurable_subtype_coe hC))]
    have himg : ι '' (D ×ˢ (((↑) : B → ℝ) ⁻¹' C)) = D ×ˢ (C ∩ B) := by
      ext ⟨y, r⟩; simp only [ι, mem_image, mem_prod, mem_preimage, mem_inter_iff]
      exact ⟨fun ⟨⟨y', ⟨r', hr'B⟩⟩, ⟨hy'D, hr'C⟩, hp⟩ ↦ by cases hp; exact ⟨hy'D, hr'C, hr'B⟩,
        fun ⟨hyD, hrC, hrB⟩ ↦ ⟨(y, ⟨r, hrB⟩), ⟨hyD, hrC⟩, rfl⟩⟩
    rw [himg, Measure.map_apply hψ (hD.prod (hC.inter hB))]
    have hpre_eq :
        ψ ⁻¹' (D ×ˢ (C ∩ B)) = ((φ ⁻¹' C) ×ˢ D) ∩ ((φ ∘ Prod.fst : X × Y → ℝ) ⁻¹' B) := by
      ext ⟨x, y⟩; simp [ψ, and_comm, and_assoc]
    rw [hpre_eq]
    have hdiff : μJ (((φ ⁻¹' C) ×ˢ D) \ ((φ ∘ Prod.fst : X × Y → ℝ) ⁻¹' B)) = 0 :=
      measure_mono_null (fun _ h ↦ h.2) hBc_null
    have hsplit := measure_inter_add_sdiff ((φ ⁻¹' C) ×ˢ D) (hφ_fst hB) (μ := μJ)
    rwa [hdiff, add_zero] at hsplit
  have hJB_prob : IsProbabilityMeasure J_B := ⟨by
    have h1 := hJB_rect Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ
    simpa only [preimage_univ, univ_prod_univ, measure_univ] using h1⟩
  have hJB_fst : J_B.fst = μJ.snd := by
    ext D hD; rw [Measure.fst_apply hD, Measure.snd_apply hD]
    have h1 := hJB_rect D Set.univ hD MeasurableSet.univ
    simpa only [preimage_univ, prod_univ, univ_prod] using h1
  obtain ⟨s, hs_meas, hs_inv⟩ :=
    MeasurableSpace.exists_measurable_section_of_subset_range_marczewskiReal hB_sub
  let K_B : Kernel Y B := J_B.condKernel
  let K : Kernel Y X := K_B.map s
  have hK_markov : IsMarkovKernel K := Kernel.IsMarkovKernel.map K_B hs_meas
  let fk : Kernel Y (X × Y) := K ×ₖ Kernel.id
  have hfk_markov : IsMarkovKernel fk := by dsimp only [fk]; infer_instance
  have hK_disint : (μJ.snd ⊗ₘ K).map Prod.swap = μJ := by
    rw [map_swap_compProd_eq_iff]; intro A D hA hD
    obtain ⟨C, hC, hCA⟩ :=
      (MeasurableSpace.measurableSet_iff_exists_preimage_marczewskiReal X).mp hA
    have hs_pre := MeasurableSpace.preimage_section_of_marczewskiReal hs_inv hCA
    calc
      ∫⁻ y in D, K y A ∂μJ.snd = ∫⁻ y in D, K_B y (((↑) : B → ℝ) ⁻¹' C) ∂J_B.fst := by
        rw [hJB_fst]; exact setLIntegral_congr_fun hD fun y _ ↦ by
          rw [Kernel.map_apply' _ hs_meas _ hA, hs_pre]
      _ = (J_B.fst ⊗ₘ K_B) (D ×ˢ (((↑) : B → ℝ) ⁻¹' C)) :=
        (Measure.compProd_apply_prod hD (measurable_subtype_coe hC)).symm
      _ = J_B (D ×ˢ (((↑) : B → ℝ) ⁻¹' C)) := by rw [J_B.disintegrate K_B]
      _ = μJ ((φ ⁻¹' C) ×ˢ D) := hJB_rect D C hD hC
      _ = μJ (A ×ˢ D) := by rw [hCA]
  have hfk_pres : ∀ ν : Measure Y, IsProbabilityMeasure ν → IsPerfectMeasure ν →
      IsPerfectMeasure (fk ∘ₘ ν) := fun ν _ hνp ↦ by
    have hfk_map : fk = (K_B ×ₖ Kernel.id).map (Prod.map s id) := by
      ext y : 1
      rw [Kernel.map_apply _ (hs_meas.prodMap measurable_id), Kernel.prod_apply,
        Kernel.prod_apply, Kernel.map_apply _ hs_meas,
        ← prod_map_eq_map_prod _ _ hs_meas measurable_id, Measure.map_id]
    have hcomp_eq : fk ∘ₘ ν = (ν ⊗ₘ K_B).map (Prod.map s id ∘ Prod.swap) := by
      rw [hfk_map, ← Measure.map_comp ν _ (hs_meas.prodMap measurable_id),
        ← Measure.map_map (hs_meas.prodMap measurable_id) measurable_swap]
      congr 1
      rw [← Kernel.map_prod_swap, ← Measure.map_comp ν (Kernel.id ×ₖ K_B) measurable_swap,
        ← Measure.compProd_eq_comp_prod]
    rw [hcomp_eq]
    exact (isPerfectMeasure_compProd_of_standardBorelSpace ν hνp K_B).map
      ((hs_meas.prodMap measurable_id).comp measurable_swap)
  let f : Y ⟶ prod X Y := ⟨fk, hfk_pres⟩
  have hfk_push : fk ∘ₘ μJ.snd = μJ := by
    calc fk ∘ₘ μJ.snd = (Kernel.map (Kernel.id ×ₖ K) Prod.swap) ∘ₘ μJ.snd := by
          rw [Kernel.map_prod_swap]
      _ = ((Kernel.id ×ₖ K) ∘ₘ μJ.snd).map Prod.swap :=
          (Measure.map_comp μJ.snd (Kernel.id ×ₖ K) measurable_swap).symm
      _ = (μJ.snd ⊗ₘ K).map Prod.swap := by rw [← Measure.compProd_eq_comp_prod]
      _ = μJ := hK_disint
  have hf_push : P_Y ≫ f = J := toMeasure_injective <| by
    rw [toMeasure_comp, toMeasure_comp_snd]; exact hfk_push
  have hfk_sect : Kernel.deterministic Prod.snd measurable_snd ∘ₖ fk = Kernel.id := by
    rw [Kernel.deterministic_comp_eq_map, ← Kernel.snd_eq]; exact Kernel.snd_prod K Kernel.id
  have hf_sect : f ≫ snd X Y = 𝟙 Y := by ext : 1; exact hfk_sect
  have hf_rect : ∀ (A : Set X) (B C : Set Y), MeasurableSet A → MeasurableSet B →
      MeasurableSet C →
      ∫⁻ p in A ×ˢ B, (snd X Y).kernel p C ∂(toMeasure J) =
        ∫⁻ y in C, f.kernel y (A ×ˢ B) ∂(toMeasure P_Y) := fun A B C hA hB hC ↦ by
    rw [snd, ofMeasurable_kernel, toMeasure_comp_snd]
    exact @sectionKernel_rect_of_comp_snd X Y _ _ μJ.snd μJ fk
      hfk_push hfk_sect A B C hA hB hC
  refine ⟨f, hf_push, hf_sect, hf_rect, fun f' hf'_rect ↦ ?_⟩
  have hf'_markov : @IsMarkovKernel Y (X × Y) _ Prod.instMeasurableSpace f'.kernel :=
    f'.isMarkovKernel
  refine Kernel.ae_eq_of_compProd_eq (Measure.ext_prod₃ fun {C A B} hC hA hB ↦ ?_)
  have h1 := hf'_rect A B C hA hB hC
  have h2 := hf_rect A B C hA hB hC
  rw [Measure.compProd_apply_prod hC (hA.prod hB),
    Measure.compProd_apply_prod hC (hA.prod hB), ← h1, h2]

/-- Any two `CondProbCat` sections `f, f' : Y ⟶ X × Y` satisfying `P_Y ≫ g = J` and
`g ≫ snd X Y = 𝟙 Y` automatically satisfy the rectangular integral equation and hence agree
`(J ≫ snd X Y)`-almost everywhere. -/
theorem regularConditional_unique_of_comp_snd {X Y : CondProbCat.{u}}
    (J : terminal.{u} ⟶ prod X Y) {f f' : Y ⟶ prod X Y}
    (hf_push : (J ≫ snd X Y) ≫ f = J) (hf_sect : f ≫ snd X Y = 𝟙 Y)
    (hf'_push : (J ≫ snd X Y) ≫ f' = J) (hf'_sect : f' ≫ snd X Y = 𝟙 Y) :
    f'.kernel =ᵐ[toMeasure (J ≫ snd X Y)] f.kernel := by
  have hmf : @IsMarkovKernel Y (X × Y) _ Prod.instMeasurableSpace f.kernel := f.isMarkovKernel
  have hmf' : @IsMarkovKernel Y (X × Y) _ Prod.instMeasurableSpace f'.kernel := f'.isMarkovKernel
  refine Kernel.ae_eq_of_compProd_eq (Measure.ext_prod₃ fun {C A B} hC hA hB ↦ ?_)
  have hf_push' : f.kernel ∘ₘ toMeasure (J ≫ snd X Y) = toMeasure J :=
    (toMeasure_comp (J ≫ snd X Y) f).symm.trans (congrArg toMeasure hf_push)
  have hf_sect' : Kernel.deterministic Prod.snd measurable_snd ∘ₖ f.kernel = Kernel.id := by
    simpa [comp_kernel, snd, ofMeasurable_kernel, id_kernel] using congrArg Hom.kernel hf_sect
  have hf'_push' : f'.kernel ∘ₘ toMeasure (J ≫ snd X Y) = toMeasure J :=
    (toMeasure_comp (J ≫ snd X Y) f').symm.trans (congrArg toMeasure hf'_push)
  have hf'_sect' : Kernel.deterministic Prod.snd measurable_snd ∘ₖ f'.kernel = Kernel.id := by
    simpa [comp_kernel, snd, ofMeasurable_kernel, id_kernel] using congrArg Hom.kernel hf'_sect
  have h1 := @sectionKernel_rect_of_comp_snd X Y _ _ (toMeasure (J ≫ snd X Y)) (toMeasure J)
    f'.kernel hf'_push' hf'_sect' A B C hA hB hC
  have h2 := @sectionKernel_rect_of_comp_snd X Y _ _ (toMeasure (J ≫ snd X Y)) (toMeasure J)
    f.kernel hf_push' hf_sect' A B C hA hB hC
  rw [Measure.compProd_apply_prod hC (hA.prod hB),
    Measure.compProd_apply_prod hC (hA.prod hB), ← h1, h2]

/-- Symmetric inference existence: simultaneous disintegrations `f : Y ⟶ X × Y` and `g : X ⟶ X × Y`
satisfying all marginal triangles and the symmetric rectangular integration identity. -/
theorem inferenceExistence {X Y : CondProbCat.{u}} (J : terminal.{u} ⟶ prod X Y) :
    let P_X := J ≫ fst X Y
    let P_Y := J ≫ snd X Y
    ∃ (f : Y ⟶ prod X Y) (g : X ⟶ prod X Y),
      P_Y ≫ f = J ∧ P_X ≫ g = J ∧ f ≫ snd X Y = 𝟙 Y ∧ g ≫ fst X Y = 𝟙 X ∧
      P_X ≫ (g ≫ snd X Y) = P_Y ∧ P_Y ≫ (f ≫ fst X Y) = P_X ∧
      (∀ (U : Set X) (V : Set Y), MeasurableSet U → MeasurableSet V →
        ∫⁻ x in U, (g ≫ snd X Y).kernel x V ∂(toMeasure P_X) = toMeasure J (U ×ˢ V) ∧
        toMeasure J (U ×ˢ V) =
          ∫⁻ y in V, (f ≫ fst X Y).kernel y U ∂(toMeasure P_Y)) := by
  intro P_X P_Y
  obtain ⟨f, hf_push, hf_sect, hf_rect, _⟩ := regularConditional J
  have hSwap : (J ≫ swap X Y) ≫ snd Y X = P_X := toMeasure_injective <| by
    rw [toMeasure_comp_snd, toMeasure_comp_swap, Measure.snd_map_swap, toMeasure_comp_fst]
  obtain ⟨g₀, hg₀_push, hg₀_sect, hg₀_rect, _⟩ := regularConditional (J ≫ swap X Y)
  let g : X ⟶ prod X Y := g₀ ≫ swap Y X
  have hg_push : P_X ≫ g = J := toMeasure_injective <| by
    calc toMeasure (P_X ≫ g) = (toMeasure (P_X ≫ g₀)).map Prod.swap := by
          rw [← Category.assoc, toMeasure_comp_swap]
      _ = (toMeasure (J ≫ swap X Y)).map Prod.swap := by rw [← hSwap, hg₀_push]
      _ = toMeasure J := by
          rw [toMeasure_comp_swap, Measure.map_map measurable_swap measurable_swap]
          simp [Function.comp_def]
  have hsw₁ : swap Y X ≫ fst X Y = snd Y X := by
    ext : 1; rw [comp_kernel, swap, fst, snd, ofMeasurable_kernel, ofMeasurable_kernel,
      ofMeasurable_kernel, Kernel.deterministic_comp_deterministic]; rfl
  have hsw₂ : swap Y X ≫ snd X Y = fst Y X := by
    ext : 1; rw [comp_kernel, swap, fst, snd, ofMeasurable_kernel, ofMeasurable_kernel,
      ofMeasurable_kernel, Kernel.deterministic_comp_deterministic]; rfl
  have hg_sect : g ≫ fst X Y = 𝟙 X := by rw [Category.assoc, hsw₁]; exact hg₀_sect
  refine ⟨f, g, hf_push, hg_push, hf_sect, hg_sect,
    by rw [← Category.assoc, hg_push], by rw [← Category.assoc, hf_push],
    fun U V hU hV ↦ ⟨?_, ?_⟩⟩
  · have hleft := hg₀_rect V Set.univ U hV MeasurableSet.univ hU
    rw [hSwap] at hleft
    have hdet : ∀ p : Y × X, (snd Y X).kernel p U = (Set.univ ×ˢ U).indicator 1 p := fun p ↦ by
      rw [snd, ofMeasurable_kernel, Kernel.deterministic_apply' _ _ hU]
      by_cases hp : p.2 ∈ U <;> simp [hp]
    simp_rw [hdet] at hleft
    rw [lintegral_indicator_one (MeasurableSet.univ.prod hU),
      Measure.restrict_apply (MeasurableSet.univ.prod hU), Set.prod_inter_prod, Set.univ_inter,
      Set.inter_univ, toMeasure_comp_swap, Measure.map_apply measurable_swap (hV.prod hU),
      Set.preimage_swap_prod] at hleft
    have hstep : ∀ x : X, (g ≫ snd X Y).kernel x V = g₀.kernel x (V ×ˢ Set.univ) := fun x ↦ by
      change ((g₀ ≫ swap Y X) ≫ snd X Y).kernel x V = _
      rw [Category.assoc, hsw₂, comp_kernel, fst, ofMeasurable_kernel,
        Kernel.deterministic_comp_eq_map, Kernel.map_apply' _ measurable_fst _ hV, Set.prod_univ]
    simp_rw [hstep]; exact hleft.symm
  · have hright := hf_rect U Set.univ V hU MeasurableSet.univ hV
    have hdet : ∀ p : X × Y, (snd X Y).kernel p V = (Set.univ ×ˢ V).indicator 1 p := fun p ↦ by
      rw [snd, ofMeasurable_kernel, Kernel.deterministic_apply' _ _ hV]
      by_cases hp : p.2 ∈ V <;> simp [hp]
    simp_rw [hdet] at hright
    rw [lintegral_indicator_one (MeasurableSet.univ.prod hV),
      Measure.restrict_apply (MeasurableSet.univ.prod hV), Set.prod_inter_prod, Set.univ_inter,
      Set.inter_univ] at hright
    have hstep : ∀ y : Y, (f ≫ fst X Y).kernel y U = f.kernel y (U ×ˢ Set.univ) := fun y ↦ by
      rw [comp_kernel, fst, ofMeasurable_kernel, Kernel.deterministic_comp_eq_map,
        Kernel.map_apply' _ measurable_fst _ hU, Set.prod_univ]
    simp_rw [hstep]; exact hright

end CondProbCat

/-! ### 6. The Bayesian Paradigm using `CondProbCat` -/

/-- A Bayesian model over countably generated hypothesis space `H` and data space `D` consists of
a prior `prior : 1 ⟶ H` and sampling kernel `sampling : H ⟶ D`. -/
@[ext]
structure BayesianModel (H D : CondProbCat.{u}) : Type u where
  /-- Prior probability distribution on `H`. -/
  prior : CondProbCat.terminal.{u} ⟶ H
  /-- Sampling distribution from `H` to `D`. -/
  sampling : H ⟶ D

namespace BayesianModel

variable {H D : CondProbCat.{u}} (M : BayesianModel H D)

/-- Marginal data distribution $P_D = \mathcal{S} \circ P_H : 1 \to D$. -/
noncomputable def marginalData : CondProbCat.terminal.{u} ⟶ D := M.prior ≫ M.sampling

/-- Definitional equation for `BayesianModel.marginalData`. -/
theorem marginalData_def : M.marginalData = M.prior ≫ M.sampling := rfl

/-- Joint distribution $J : 1 \to H \times D$ induced by `M.prior` and `M.sampling`. -/
noncomputable def jointDist : CondProbCat.terminal.{u} ⟶ CondProbCat.prod H D :=
  CondProbCat.jointOfLeftCond M.prior M.sampling

/-- Definitional equation for `BayesianModel.jointDist`. -/
theorem jointDist_def : M.jointDist = CondProbCat.jointOfLeftCond M.prior M.sampling := rfl

/-- `I : D ⟶ H` is an *inference map* for `M` when `I.kernel` is a Bayesian inverse of
`M.sampling.kernel` under `CondProbCat.toMeasure M.prior`. -/
def IsInferenceMap (I : D ⟶ H) : Prop :=
  IsBayesianInverse (CondProbCat.toMeasure M.prior) M.sampling.kernel I.kernel

/-- Definitional equation for `BayesianModel.IsInferenceMap`. -/
theorem isInferenceMap_def (I : D ⟶ H) :
    M.IsInferenceMap I =
      IsBayesianInverse (CondProbCat.toMeasure M.prior) M.sampling.kernel I.kernel := rfl

/-- Characterization of `IsInferenceMap` via the rectangular product rule. -/
theorem isInferenceMap_iff_productRule (I : D ⟶ H) :
    M.IsInferenceMap I ↔
      ∀ (A : Set H) (B : Set D), MeasurableSet A → MeasurableSet B →
        ∫⁻ b in B, I.kernel b A ∂(CondProbCat.toMeasure M.marginalData) =
          CondProbCat.toMeasure M.jointDist (A ×ˢ B) ∧
        CondProbCat.toMeasure M.jointDist (A ×ˢ B) =
          ∫⁻ a in A, M.sampling.kernel a B ∂(CondProbCat.toMeasure M.prior) := by
  rw [isInferenceMap_def, isBayesianInverse_iff_setLIntegral_eq]
  simp only [marginalData_def, CondProbCat.toMeasure_comp, jointDist_def]
  constructor
  · intro h A B hA hB
    rw [CondProbCat.jointOfLeftCond_apply_prod M.prior M.sampling hA hB]
    exact ⟨(h A B hA hB).symm, rfl⟩
  · intro h A B hA hB
    have hAB := (h A B hA hB).1.symm
    rwa [CondProbCat.jointOfLeftCond_apply_prod M.prior M.sampling hA hB] at hAB

/-- **Product rule**: every inference map `I` satisfies
$\int_B \mathcal{I}_A \, dP_D = J(A \times B) = \int_A \mathcal{S}_B \, dP_H$. -/
theorem productRule {I : D ⟶ H} (hI : M.IsInferenceMap I)
    {A : Set H} {B : Set D} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ b in B, I.kernel b A ∂(CondProbCat.toMeasure M.marginalData) =
      CondProbCat.toMeasure M.jointDist (A ×ˢ B) ∧
    CondProbCat.toMeasure M.jointDist (A ×ˢ B) =
      ∫⁻ a in A, M.sampling.kernel a B ∂(CondProbCat.toMeasure M.prior) :=
  (M.isInferenceMap_iff_productRule I).mp hI A B hA hB

/-- Existence of an inference map `I : D ⟶ H` in `CondProbCat` for every Bayesian model. -/
theorem exists_inferenceMap : ∃ I : D ⟶ H, M.IsInferenceMap I := by
  obtain ⟨f, _, _, _, _, _, _, _, hrect⟩ := CondProbCat.inferenceExistence M.jointDist
  have hJD_snd : M.jointDist ≫ CondProbCat.snd H D = M.marginalData :=
    CondProbCat.jointOfLeftCond_comp_snd M.prior M.sampling
  refine ⟨f ≫ CondProbCat.fst H D, ?_⟩
  rw [isInferenceMap_iff_productRule]; intro A B hA hB; refine ⟨?_, ?_⟩
  · have h2 := (hrect A B hA hB).2; rw [hJD_snd] at h2; exact h2.symm
  · rw [jointDist_def, CondProbCat.jointOfLeftCond_apply_prod M.prior M.sampling hA hB]

/-- Posterior distribution $\hat{P}_H = \mathcal{I} \circ \mu : 1 \to H$ given a measurement
distribution $\mu : 1 \to D$. -/
noncomputable def posterior (I : D ⟶ H) (μ : CondProbCat.terminal.{u} ⟶ D) :
    CondProbCat.terminal.{u} ⟶ H := μ ≫ I

/-- Evaluation of the posterior distribution on measurable events $A \in \Sigma_H$. -/
theorem posterior_apply (I : D ⟶ H) (μ : CondProbCat.terminal.{u} ⟶ D)
    {A : Set H} (hA : MeasurableSet A) :
    CondProbCat.toMeasure (posterior I μ) A =
      ∫⁻ d, I.kernel d A ∂(CondProbCat.toMeasure μ) := by
  rw [posterior, CondProbCat.toMeasure_comp, Measure.bind_apply hA I.kernel.aemeasurable]

/-- Uniqueness of the posterior under absolute continuity: if `I` and `I'` are inference maps for
`M` and `μ ≪ P_D`, then `posterior I μ = posterior I' μ`. -/
theorem posterior_eq_of_absolutelyContinuous {I I' : D ⟶ H}
    (hI : M.IsInferenceMap I) (hI' : M.IsInferenceMap I')
    {μ : CondProbCat.terminal.{u} ⟶ D}
    (hμ : CondProbCat.toMeasure μ ≪ CondProbCat.toMeasure M.marginalData) :
    posterior I μ = posterior I' μ := by
  refine CondProbCat.toMeasure_injective ?_
  rw [posterior, posterior, CondProbCat.toMeasure_comp, CondProbCat.toMeasure_comp]
  rw [marginalData_def, CondProbCat.toMeasure_comp] at hμ
  exact IsBayesianInverse.comp_eq_of_absolutelyContinuous hI hI' hμ

/-- On countable hypothesis and data spaces with measurable singletons, `I` is an inference map for
`M` iff Bayes' point equation
$\mathcal{S}(\{d\} \mid h) P_H(\{h\}) = J(\{(h, d)\}) = \mathcal{I}(\{h\} \mid d) P_D(\{d\})$
holds for all `h` and `d`. -/
theorem isInferenceMap_iff_countable [Countable H] [MeasurableSingletonClass H]
    [Countable D] [MeasurableSingletonClass D] (I : D ⟶ H) :
    M.IsInferenceMap I ↔
      ∀ (h : H) (d : D),
        M.sampling.kernel h {d} * CondProbCat.toMeasure M.prior {h} =
          CondProbCat.toMeasure M.jointDist {(h, d)} ∧
        CondProbCat.toMeasure M.jointDist {(h, d)} =
          I.kernel d {h} * CondProbCat.toMeasure M.marginalData {d} := by
  rw [isInferenceMap_def, isBayesianInverse_iff_discrete]
  have hJ_sing : ∀ (h : H) (d : D),
      CondProbCat.toMeasure M.jointDist {(h, d)} =
        M.sampling.kernel h {d} * CondProbCat.toMeasure M.prior {h} := fun h d ↦ by
    rw [← Set.singleton_prod_singleton, jointDist_def,
      CondProbCat.jointOfLeftCond_apply_prod M.prior M.sampling
        (measurableSet_singleton h) (measurableSet_singleton d),
      Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mul_comm]
  constructor
  · intro hBayes h d
    rw [marginalData_def, CondProbCat.toMeasure_comp]
    exact ⟨(hJ_sing h d).symm, (hJ_sing h d).trans (hBayes h d)⟩
  · intro hBayes h d
    obtain ⟨h1, h2⟩ := hBayes h d
    rw [marginalData_def, CondProbCat.toMeasure_comp] at h2
    exact h1.trans h2

end BayesianModel

end Papers.arxiv_1312_1445
