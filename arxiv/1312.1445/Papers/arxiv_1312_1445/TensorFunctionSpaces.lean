module

/-
Provenance: Formalization adapted from Jared Culbertson and Kirk Sturtz,
"Bayesian Machine Learning via Category Theory" (arXiv:1312.1445v1, 2013-12-05,
https://arxiv.org/abs/1312.1445), distributed under the Creative Commons
Public Domain dedication (https://creativecommons.org/licenses/publicdomain/).
-/

public import PaperLib.MeasureTheory.MeasurableSpace.TensorClosed
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.MeasureTheory.Category.MeasCat
public import Mathlib.Probability.Kernel.Category.Stoch
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Tensor Product Measurable Spaces, Function Spaces, and Weak Closedness

Formalizes Sections 5, 6.1–6.2, Appendix B, and Section 2.1 (line 403) of Culbertson and Sturtz
(`arXiv:1312.1445v1`, `bmlvct.tex`):
1. **Product-Set Structure and Fubini Symmetry (Sec. 2.1, line 403)**:
   Refutes that every measurable set in $X \times Y$ is a countable union of rectangles via
   the Borel diagonal in $\mathbb{R} \times \mathbb{R}$, while proving Fubini symmetry.
2. **Coinduced $\sigma$-Algebra, Tensor Product $X \otimes Y$, and Restriction (Sec. 5)**:
   Coinduced universal property, graph functions, Figure 1 identities, measurability of
   $X \otimes Y \to X \times Y$, and failure of its converse on $\mathbb{R} \times \mathbb{R}$.
3. **Left/Right Tensor Fibers, $\Gamma_Q$, and $1_X \otimes P$ (Secs. 5.1–5.2)**:
   Fiberwise left/right tensors, product-measurable coincidence, $\Gamma_{\mathrm{id}}$
   non-measurability on $\mathbb{R} \otimes \mathbb{R}$, repaired product kernels on $X \times Y$,
   and slice-measurable $1_X \otimes P$ on $X \otimes Z$ (deterministic and countable).
4. **Symmetric Monoidal Categories (Sec. 5.3)**:
   `MonoidalCategory` and `SymmetricCategory` on `MeasCat` under `TensorProd`, contrasted
   with `Stoch` preserving `CountablyGenerated` under `Prod` while `TensorProd ℝ ℝ` does not.
5. **Function Spaces and SMCC on `MeasCat` (Sec. 6.1)**:
   `MonoidalClosed MeasCat` with internal hom `MeasurableFunc`, currying evaluation,
   induced $\sigma$-algebra universal property, graph map, and diagonal obstruction.
6. **Stochastic Processes, SMwCC, Separated Cylinders, and Appendix B (Sec. 6.2 & App. B)**:
   `StochasticProcess`, `ParameterizedStochasticProcess`, evaluation transpose $\overline{P}$,
   unconditional perfect-fiber counterexample on $\mathbb{R}^\mathbb{R}$, `separatedCylinders`,
   existence/uniqueness of independent product processes, and Appendix B non-uniqueness.

## Main declarations

All declarations live in `namespace Papers.arxiv_1312_1445`:
- `exists_measurableSet_real_prod_not_countable_iUnion_rect`, `fubini_prod_eq_lintegral`,
  `fubini_prod_swap`
- `coinduced_measurable_iff`, `induced_measurable_iff`, `graphFun`, `tensorGraphFun`,
  `tensorProd_fst_comp_sliceLeft`, `tensorProd_snd_comp_sliceRight`,
  `tensorProd_fst_comp_sliceRight`, `tensorProd_snd_comp_sliceLeft`,
  `not_measurable_prod_to_tensorProd_real`, `isProbabilityMeasure_map_toProd`
- `ltensorFiber`, `rtensorFiber`, `ltensorFiber_eq_rtensorFiber_of_prod`,
  `ltensorFiber_id_left_eq`, `rtensorFiber_id_left_eq`,
  `not_measurable_graphMeasure_id_tensorProd_real`, `productGraphKernel`, `fst_productGraphKernel`,
  `snd_productGraphKernel`, `tensorIdLeftProduct`, `fst_comp_tensorIdLeftProduct`,
  `snd_comp_tensorIdLeftProduct`, `tensorIdLeft`, `sliceMeasurable_deterministic`,
  `sliceMeasurable_of_countable`, `fst_comp_tensorIdLeft`, `snd_comp_tensorIdLeft`
- `instMonoidalCategoryTensorProd`, `instSymmetricCategoryTensorProd`, `ihomFunctor`,
  `ihomAdjunction`, `instMonoidalClosedMeasCat`, `measCat_curry_apply`,
  `measCat_monoidalClosed_curry_eq`, `not_measurable_tensorGraphFun_id_real`,
  `stoch_tensor_countablyGenerated`
- `StochasticProcess`, `ParameterizedStochasticProcess`,
  `ParameterizedStochasticProcess.evalTransposeMeasure`,
  `ParameterizedStochasticProcess.evalTransposeKernel`,
  `ParameterizedStochasticProcess.evalTransposeKernelOfCountable`,
  `ParameterizedStochasticProcess.evalTransposeKernel_eq_comp`,
  `exists_perfect_stochasticProcess_nonMeasurable_eval`, `productStochasticProcess`,
  `productStochasticProcess_cylinder`, `eq_productStochasticProcess_of_cylinder`,
  `evalTransposeKernel_productStochasticProcess`
- `appBP`, `appBQ`, `appB_countablyGenerated_measFunc`, `appB_isPerfectMeasure_P`,
  `appB_isPerfectMeasure_Q`, `appB_ne`, `appB_evalTranspose_eq`

## Source correspondence

`bmlvct.tex` (`arXiv:1312.1445v1`):
- Line 403 remark (Sec. 2.1): `exists_measurableSet_real_prod_not_countable_iUnion_rect`,
  `fubini_prod_eq_lintegral`, `fubini_prod_swap`.
- Sec. 5 & Lemma 7 (coinduced $\sigma$-algebras): `coinduced_measurable_iff`, `graphFun`,
  `tensorGraphFun`, `tensorProd_fst_comp_sliceLeft`, `tensorProd_snd_comp_sliceRight`,
  `not_measurable_prod_to_tensorProd_real`, `isProbabilityMeasure_map_toProd`.
- Secs. 5.1–5.2 (graphs and tensor products of conditionals):
  `ltensorFiber`, `rtensorFiber`, `ltensorFiber_id_left_eq`, `rtensorFiber_id_left_eq`,
  `not_measurable_graphMeasure_id_tensorProd_real`, `productGraphKernel`,
  `tensorIdLeftProduct`, `tensorIdLeft`, `sliceMeasurable_deterministic`,
  `sliceMeasurable_of_countable`.
- Sec. 5.3: `instMonoidalCategoryTensorProd`, `instSymmetricCategoryTensorProd`,
  `stoch_tensor_countablyGenerated`, `MeasurableSpace.not_countablyGenerated_tensorProd_real`.
- Sec. 6.1 & Lemma 8 (induced $\sigma$-algebras and graph map):
  `instMonoidalClosedMeasCat`, `measCat_curry_apply`, `measCat_monoidalClosed_curry_eq`,
  `induced_measurable_iff`, `MeasurableFunc.graphMap`, `not_measurable_tensorGraphFun_id_real`,
  `MeasurableSpace.not_measurable_diag_tensorProd_real`.
- Sec. 6.2 (Definitions 9–10, Lemma 11, Remark 12, lines 1801–1807): `StochasticProcess`,
  `ParameterizedStochasticProcess`, `evalTransposeKernel`,
  `exists_perfect_stochasticProcess_nonMeasurable_eval`, `IsAtomSeparated`,
  `IsAtomUnseparated`, `separatedCylinders`, `isPiSystem_separatedCylinders`,
  `generateFrom_separatedCylinders`, `productStochasticProcess`,
  `eq_productStochasticProcess_of_cylinder`.
- Appendix B (lines 3317–3358): `appBP`, `appBQ`, `appB_ne`, `appB_evalTranspose_eq`.

## Formalization notes

Statement discrepancies in `arXiv:1312.1445v1`:
1. Line 403 claims every measurable set in $X \times Y$ is a countable union of rectangles;
   this fails for the Borel diagonal in $\mathbb{R} \times \mathbb{R}$, though Fubini symmetry
   holds via $\pi$-$\lambda$.
2. Sections 5.1–5.3 and 6.1–6.2 treat `TensorProd` and `MeasurableFunc` as countably generated
   spaces and treat $\Gamma_Q$, $\Gamma_\cdot : Y^X \to (X \otimes Y)^X$ (Sec. 6.1, lines
   1615–1686), $1_X \otimes P$, and $\overline{P}$ as measurable
   in full generality; however, $\mathbb{R} \otimes \mathbb{R}$ and $\mathbb{R}^\mathbb{R}$
   are not countably generated, $\Gamma_{\mathrm{id}_{\mathbb{R}}}$ fails measurability into
   $\mathbb{R} \otimes \mathbb{R}$ (`not_measurable_tensorGraphFun_id_real`), $\Gamma_{\mathrm{id}}$
   on $\mathbb{R} \otimes \mathbb{R}$ fails measurability as a kernel, and even for a perfect
   probability measure on $\mathbb{R}^\mathbb{R}$, $x \mapsto P(\mathrm{ev}_x^{-1}(\{1\}))$ fails
   Borel measurability.
-/

@[expose] public section

namespace Papers.arxiv_1312_1445

open CategoryTheory MeasureTheory ProbabilityTheory MeasurableSpace Set Function
open scoped Cardinal ENNReal MonoidalCategory

/-! ### 1. Product-Set Discrepancy at Line 403 and Fubini Repair -/

/-- The diagonal in `ℝ × ℝ` is Borel measurable, yet is not a countable union of
rectangles (measurable or arbitrary). -/
theorem exists_measurableSet_real_prod_not_countable_iUnion_rect :
    ∃ S : Set (ℝ × ℝ), MeasurableSet S ∧
      ¬ ∃ A B : ℕ → Set ℝ, S = ⋃ n : ℕ, A n ×ˢ B n := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 = p.2}
  have hS_meas : MeasurableSet S :=
    ((measurable_fst.sub measurable_snd) (measurableSet_singleton (0 : ℝ))).congr
      (by ext p; simp [S, sub_eq_zero])
  refine ⟨S, hS_meas, ?_⟩
  rintro ⟨A, B, hEq⟩
  have hsub_rect : ∀ n : ℕ, (A n ×ˢ B n).Subsingleton := fun n p hp q hq ↦ by
    have hp12 : p.1 = p.2 := show p ∈ S from hEq ▸ mem_iUnion.mpr ⟨n, hp⟩
    have hq12 : q.1 = q.2 := show q ∈ S from hEq ▸ mem_iUnion.mpr ⟨n, hq⟩
    have h1 : p.1 = q.2 := show (p.1, q.2) ∈ S from hEq ▸ mem_iUnion.mpr ⟨n, ⟨hp.1, hq.2⟩⟩
    ext <;> [exact h1.trans hq12.symm; exact hp12.symm.trans h1]
  have hS_count : S.Countable := hEq ▸ Set.countable_iUnion fun n ↦ (hsub_rect n).countable
  have : Countable S := hS_count.to_subtype
  have : Countable ℝ := (show Injective (fun x : ℝ ↦ (⟨(x, x), rfl⟩ : S)) from
    fun _ _ h ↦ congrArg (fun p : S ↦ p.1.1) h).countable
  have hle : #ℝ ≤ ℵ₀ := Cardinal.mk_le_aleph0
  rw [Cardinal.mk_real] at hle
  exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum

/-- Fubini's theorem for product measures: `(P.prod Q) s` equals both iterated slice
integrals for any measurable `s : Set (X × Y)`. -/
theorem fubini_prod_eq_lintegral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (Q : Measure Y) [SFinite P] [SFinite Q]
    {s : Set (X × Y)} (hs : MeasurableSet s) :
    P.prod Q s = ∫⁻ y, P ((fun x ↦ (x, y)) ⁻¹' s) ∂Q ∧
      P.prod Q s = ∫⁻ x, Q (Prod.mk x ⁻¹' s) ∂P :=
  ⟨Measure.prod_apply_symm hs, Measure.prod_apply hs⟩

/-- Symmetry of product measures (`(P.prod Q).map Prod.swap = Q.prod P`). -/
theorem fubini_prod_swap {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) (Q : Measure Y) [SFinite P] [SFinite Q] :
    (P.prod Q).map Prod.swap = Q.prod P :=
  Measure.prod_swap

/-! ### 2. Coinduced σ-Algebra, Tensor Product `X ⊗ Y`, and Restriction Map -/

/-- Universal property of a coinduced `σ`-algebra: `g : Y → Z` is measurable iff every
`g ∘ f i` is measurable. -/
theorem coinduced_measurable_iff {ι : Type*} {X : ι → Type*} {Y Z : Type*}
    [∀ i, MeasurableSpace (X i)] [mZ : MeasurableSpace Z] (f : ∀ i, X i → Y) (g : Y → Z) :
    Measurable[⨅ i, MeasurableSpace.map (f i) inferInstance, mZ] g ↔
      ∀ i, Measurable (g ∘ f i) :=
  measurable_iff_comp_of_coinduced f g

/-- Universal property of an induced `σ`-algebra: `f : X → Y` is measurable iff every
`g i ∘ f` is measurable. -/
theorem induced_measurable_iff {ι : Type*} {X Y : Type*} {Z : ι → Type*}
    [mX : MeasurableSpace X] [∀ i, MeasurableSpace (Z i)] (g : ∀ i, Y → Z i) (f : X → Y) :
    Measurable[mX, ⨆ i, MeasurableSpace.comap (g i) inferInstance] f ↔
      ∀ i, Measurable (g i ∘ f) :=
  measurable_iff_comp_of_induced g f

/-- The graph map `x ↦ (x, f x)` into `X × Y`. -/
def graphFun {X Y : Type*} (f : X → Y) (x : X) : X × Y := (x, f x)
theorem graphFun_def {X Y : Type*} (f : X → Y) : graphFun f = fun x ↦ (x, f x) := rfl
@[simp, grind =] theorem graphFun_apply {X Y : Type*} (f : X → Y) (x : X) :
    graphFun f x = (x, f x) := rfl

/-- Measurability of `graphFun f : X → X × Y` whenever `f` is measurable. -/
@[fun_prop] theorem measurable_graphFun {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → Y} (hf : Measurable f) : Measurable (graphFun f) := measurable_id.prodMk hf

/-- The graph map `x ↦ ⟨x, f x⟩` into `TensorProd X Y`. -/
def tensorGraphFun {X Y : Type*} (f : X → Y) (x : X) : TensorProd X Y := ⟨x, f x⟩
theorem tensorGraphFun_def {X Y : Type*} (f : X → Y) :
    tensorGraphFun f = fun x ↦ ⟨x, f x⟩ := rfl
@[simp, grind =] theorem tensorGraphFun_apply {X Y : Type*} (f : X → Y) (x : X) :
    tensorGraphFun f x = ⟨x, f x⟩ := rfl

/-- First projection composed with `TensorProd.sliceLeft x` gives `Function.const Y x`. -/
theorem tensorProd_fst_comp_sliceLeft {X Y : Type*} (x : X) :
    (TensorProd.fst : TensorProd X Y → X) ∘ TensorProd.sliceLeft x = Function.const Y x := rfl

/-- Second projection composed with `TensorProd.sliceRight y` gives `Function.const X y`. -/
theorem tensorProd_snd_comp_sliceRight {X Y : Type*} (y : Y) :
    (TensorProd.snd : TensorProd X Y → Y) ∘ TensorProd.sliceRight y = Function.const X y := rfl

/-- First projection composed with `TensorProd.sliceRight y` is `id`. -/
theorem tensorProd_fst_comp_sliceRight {X Y : Type*} (y : Y) :
    (TensorProd.fst : TensorProd X Y → X) ∘ TensorProd.sliceRight y = id := rfl

/-- Second projection composed with `TensorProd.sliceLeft x` is `id`. -/
theorem tensorProd_snd_comp_sliceLeft {X Y : Type*} (x : X) :
    (TensorProd.snd : TensorProd X Y → Y) ∘ TensorProd.sliceLeft x = id := rfl

/-- The inverse restriction map `ℝ × ℝ → TensorProd ℝ ℝ` from the Borel product `σ`-algebra
to the tensor product `σ`-algebra is not measurable. -/
theorem not_measurable_prod_to_tensorProd_real :
    ¬ Measurable (TensorProd.toProdEquiv ℝ ℝ).symm := fun hsymm ↦
  not_measurable_diag_tensorProd_real (hsymm.comp (measurable_id.prodMk measurable_id))

/-- Pushing a probability measure on `TensorProd X Y` forward along `TensorProd.toProdEquiv`
yields a probability measure on `X × Y`. -/
theorem isProbabilityMeasure_map_toProd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (MeasurableSpace.TensorProd X Y)) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (P.map (MeasurableSpace.TensorProd.toProdEquiv X Y)) :=
  have : AEMeasurable (MeasurableSpace.TensorProd.toProdEquiv X Y) P :=
    MeasurableSpace.TensorProd.measurable_toProd.aemeasurable
  inferInstance

/-! ### 3. Left/Right Tensors, Conditional Graphs, and `1_X ⊗ P` -/

section FiberTensors

variable {Z X Y : Type*} [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]

/-- Fiberwise left-tensor set function `(P ⋉ Q)(s | z) = ∫⁻ y, P z (sliceRight y ⁻¹' s) ∂Q z`. -/
noncomputable def ltensorFiber (P : Kernel Z X) (Q : Kernel Z Y)
    (z : Z) (s : Set (TensorProd X Y)) : ℝ≥0∞ :=
  ∫⁻ y, P z (TensorProd.sliceRight y ⁻¹' s) ∂Q z
theorem ltensorFiber_def (P : Kernel Z X) (Q : Kernel Z Y) (z : Z) (s : Set (TensorProd X Y)) :
    ltensorFiber P Q z s = ∫⁻ y, P z (TensorProd.sliceRight y ⁻¹' s) ∂Q z := rfl

/-- Fiberwise right-tensor set function `(P ⋊ Q)(s | z) = ∫⁻ x, Q z (sliceLeft x ⁻¹' s) ∂P z`. -/
noncomputable def rtensorFiber (P : Kernel Z X) (Q : Kernel Z Y)
    (z : Z) (s : Set (TensorProd X Y)) : ℝ≥0∞ :=
  ∫⁻ x, Q z (TensorProd.sliceLeft x ⁻¹' s) ∂P z
theorem rtensorFiber_def (P : Kernel Z X) (Q : Kernel Z Y) (z : Z) (s : Set (TensorProd X Y)) :
    rtensorFiber P Q z s = ∫⁻ x, Q z (TensorProd.sliceLeft x ⁻¹' s) ∂P z := rfl

/-- On any product-measurable set `(TensorProd.toProdEquiv X Y) ⁻¹' t`, `ltensorFiber` and
`rtensorFiber` agree with `(P z).prod (Q z) t`. -/
theorem ltensorFiber_eq_rtensorFiber_of_prod (P : Kernel Z X) (Q : Kernel Z Y)
    (z : Z) [SFinite (P z)] [SFinite (Q z)] {t : Set (X × Y)} (ht : MeasurableSet t) :
    ltensorFiber P Q z (TensorProd.toProdEquiv X Y ⁻¹' t) = (P z).prod (Q z) t ∧
      rtensorFiber P Q z (TensorProd.toProdEquiv X Y ⁻¹' t) = (P z).prod (Q z) t :=
  ⟨(Measure.prod_apply_symm ht).symm, (Measure.prod_apply ht).symm⟩

/-- For `Z = X` and `P = Kernel.id`, `ltensorFiber` equals `Q x (sliceLeft x ⁻¹' s)` on
measurable subsets `s` of `TensorProd X Y`. -/
theorem ltensorFiber_id_left_eq (Q : Kernel X Y) (x : X) {s : Set (TensorProd X Y)}
    (hs : MeasurableSet s) :
    ltensorFiber Kernel.id Q x s = Q x (TensorProd.sliceLeft x ⁻¹' s) := by
  have hfun : ∀ y : Y,
      Kernel.id x (TensorProd.sliceRight y ⁻¹' s) =
        (TensorProd.sliceLeft x ⁻¹' s).indicator 1 y := fun y ↦ by
    rw [Kernel.id_apply, Measure.dirac_apply' x ((TensorProd.measurableSet_iff.mp hs).2 y)]
    by_cases hxy : ⟨x, y⟩ ∈ s <;> simp [hxy]
  rw [ltensorFiber_def]; simp_rw [hfun]
  exact lintegral_indicator_one ((TensorProd.measurableSet_iff.mp hs).1 x)

/-- For `Z = X` and `P = Kernel.id` with `[MeasurableSingletonClass X]`, `rtensorFiber`
also equals `Q x (sliceLeft x ⁻¹' s)`. -/
theorem rtensorFiber_id_left_eq [MeasurableSingletonClass X] (Q : Kernel X Y) (x : X)
    (s : Set (TensorProd X Y)) :
    rtensorFiber Kernel.id Q x s = Q x (TensorProd.sliceLeft x ⁻¹' s) := by
  rw [rtensorFiber_def, Kernel.id_apply, lintegral_dirac]

end FiberTensors

private lemma exists_not_measurableSet_real_local : ∃ N : Set ℝ, ¬ MeasurableSet N := by
  by_contra hall; push Not at hall
  exact not_measurable_diag_tensorProd_real fun S _ ↦ hall _

/-- **Erratum 1b counterexample**: for `X = Y = ℝ` and `Q = Kernel.id`, the fiberwise
measure map `x ↦ (Q x).map (TensorProd.sliceLeft x) : ℝ → Measure (TensorProd ℝ ℝ)` is
not measurable. -/
theorem not_measurable_graphMeasure_id_tensorProd_real :
    ¬ Measurable (fun x : ℝ ↦ (Kernel.id x).map (TensorProd.sliceLeft x : ℝ → TensorProd ℝ ℝ)) := by
  intro hmeas; obtain ⟨N, hN⟩ := exists_not_measurableSet_real_local
  let S : Set (TensorProd ℝ ℝ) := TensorProd.toProdEquiv ℝ ℝ ⁻¹' ((fun t : ℝ ↦ (t, t)) '' N)
  have hS : MeasurableSet S := by
    change MeasurableSet[tensorProd _ _] ((TensorProd.toProdEquiv ℝ ℝ).symm ⁻¹' S)
    have heq : (TensorProd.toProdEquiv ℝ ℝ).symm ⁻¹' S = (fun t : ℝ ↦ (t, t)) '' N := by
      ext p; simp [S]
    exact heq ▸ measurableSet_tensorProd_diag_image N
  have hInd_eq : (fun x : ℝ ↦
      ((Kernel.id x).map (TensorProd.sliceLeft x : ℝ → TensorProd ℝ ℝ)) S) =
      N.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext x; rw [Measure.map_apply (TensorProd.measurable_sliceLeft x) hS, Kernel.id_apply,
      Measure.dirac_apply' x ((TensorProd.measurableSet_iff.mp hS).1 x)]
    by_cases hx : x ∈ N <;> simp [S, hx]
  have hN_pre : (fun x : ℝ ↦
      ((Kernel.id x).map (TensorProd.sliceLeft x : ℝ → TensorProd ℝ ℝ)) S) ⁻¹' {1} = N := by
    rw [hInd_eq]; ext x; by_cases hx : x ∈ N <;> simp [hx]
  exact hN (hN_pre ▸ ((Measure.measurable_coe hS).comp hmeas) (measurableSet_singleton (1 : ℝ≥0∞)))

section RepairedGraphs

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Product-space conditional graph kernel `Γ_Q := Kernel.id ×ₖ Q : Kernel X (X × Y)` on `X × Y`. -/
noncomputable def productGraphKernel (Q : Kernel X Y) : Kernel X (X × Y) := Kernel.id ×ₖ Q
theorem productGraphKernel_def (Q : Kernel X Y) : productGraphKernel Q = Kernel.id ×ₖ Q := rfl
instance instIsMarkovKernelProductGraphKernel (Q : Kernel X Y) [IsMarkovKernel Q] :
    IsMarkovKernel (productGraphKernel Q) := by rw [productGraphKernel_def]; infer_instance

/-- Evaluation of `productGraphKernel Q` at `x` on a measurable set `s ⊆ X × Y`. -/
theorem productGraphKernel_apply' (Q : Kernel X Y) [IsSFiniteKernel Q]
    (x : X) {s : Set (X × Y)} (hs : MeasurableSet s) :
    productGraphKernel Q x s = Q x (Prod.mk x ⁻¹' s) := Kernel.id_prod_apply' Q x hs

/-- First marginal of `productGraphKernel Q` is `Kernel.id`. -/
@[simp] theorem fst_productGraphKernel (Q : Kernel X Y) [IsMarkovKernel Q] :
    Kernel.deterministic Prod.fst measurable_fst ∘ₖ productGraphKernel Q = Kernel.id := by
  rw [Kernel.deterministic_comp_eq_map, ← Kernel.fst_eq, productGraphKernel_def, Kernel.fst_prod]

/-- Second marginal of `productGraphKernel Q` is `Q`. -/
@[simp] theorem snd_productGraphKernel (Q : Kernel X Y) [IsSFiniteKernel Q] :
    Kernel.deterministic Prod.snd measurable_snd ∘ₖ productGraphKernel Q = Q := by
  rw [Kernel.deterministic_comp_eq_map, ← Kernel.snd_eq, productGraphKernel_def, Kernel.snd_prod]

/-- Fiberwise pushforward identities for `(Q x).map (TensorProd.sliceLeft x)`. -/
theorem map_sliceLeft_proj {Q : Kernel X Y} (x : X) [IsProbabilityMeasure (Q x)] :
    ((Q x).map (TensorProd.sliceLeft x : Y → TensorProd X Y)).map TensorProd.fst =
        Measure.dirac x ∧
      ((Q x).map (TensorProd.sliceLeft x : Y → TensorProd X Y)).map TensorProd.snd = Q x := by
  refine ⟨?_, ?_⟩
  · rw [Measure.map_map TensorProd.measurable_fst (TensorProd.measurable_sliceLeft x)]
    change (Q x).map (fun _ ↦ x) = Measure.dirac x; simp [Measure.map_const]
  · rw [Measure.map_map TensorProd.measurable_snd (TensorProd.measurable_sliceLeft x)]
    exact Measure.map_id

end RepairedGraphs

section TensorIdLeft

variable {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]

/-- Product-space left-identity tensor kernel `1_X ∥ₖ P : Kernel (X × Z) (X × Y)`. -/
noncomputable def tensorIdLeftProduct (X : Type*) [MeasurableSpace X] (P : Kernel Z Y) :
    Kernel (X × Z) (X × Y) := Kernel.id ∥ₖ P
theorem tensorIdLeftProduct_def (X : Type*) [MeasurableSpace X] (P : Kernel Z Y) :
    tensorIdLeftProduct X P = Kernel.id ∥ₖ P := rfl
instance instIsMarkovKernelTensorIdLeftProduct (X : Type*) [MeasurableSpace X]
    (P : Kernel Z Y) [IsMarkovKernel P] : IsMarkovKernel (tensorIdLeftProduct X P) := by
  rw [tensorIdLeftProduct_def]; infer_instance

/-- First projection diagram identity for `tensorIdLeftProduct X P`. -/
@[simp] theorem fst_comp_tensorIdLeftProduct (X : Type*) [MeasurableSpace X]
    (P : Kernel Z Y) [IsMarkovKernel P] :
    Kernel.deterministic Prod.fst measurable_fst ∘ₖ tensorIdLeftProduct X P =
      Kernel.deterministic Prod.fst measurable_fst := by
  ext ⟨x, z⟩ s hs
  rw [Kernel.comp_apply' _ _ _ hs, Kernel.deterministic_apply' _ _ hs, tensorIdLeftProduct_def]
  simp_rw [Kernel.deterministic_apply' _ _ hs]
  have hfun : (fun p : X × Y ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1) =
      (s ×ˢ Set.univ).indicator 1 := by ext ⟨u, v⟩; by_cases hu : u ∈ s <;> simp [hu]
  simp_rw [hfun, lintegral_indicator_one (hs.prod MeasurableSet.univ),
    Kernel.parallelComp_apply_prod, Kernel.id_apply, Measure.dirac_apply' x hs,
    measure_univ, mul_one]; rfl

/-- Second projection diagram identity for `tensorIdLeftProduct X P`. -/
@[simp] theorem snd_comp_tensorIdLeftProduct (X : Type*) [MeasurableSpace X]
    (P : Kernel Z Y) [IsSFiniteKernel P] :
    Kernel.deterministic Prod.snd measurable_snd ∘ₖ tensorIdLeftProduct X P =
      P ∘ₖ Kernel.deterministic Prod.snd measurable_snd := by
  ext ⟨x, z⟩ s hs
  rw [Kernel.comp_apply' _ _ _ hs, Kernel.comp_apply' _ _ _ hs, Kernel.deterministic_apply,
    lintegral_dirac' _ (P.measurable_coe hs), tensorIdLeftProduct_def]
  simp_rw [Kernel.deterministic_apply' _ _ hs]
  have hfun : (fun p : X × Y ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2) =
      (Set.univ ×ˢ s).indicator 1 := by ext ⟨u, v⟩; by_cases hv : v ∈ s <;> simp [hv]
  simp_rw [hfun, lintegral_indicator_one (MeasurableSet.univ.prod hs),
    Kernel.parallelComp_apply_prod, Kernel.id_apply, measure_univ, one_mul]

/-- Every deterministic kernel automatically satisfies slice-measurability on `TensorProd X Y`. -/
theorem sliceMeasurable_deterministic (X : Type*) [MeasurableSpace X]
    {f : Z → Y} (hf : Measurable f) :
    ∀ (A : Set (TensorProd X Y)) (z : Z), MeasurableSet A →
      Measurable (fun x : X ↦ Kernel.deterministic f hf z (TensorProd.sliceLeft x ⁻¹' A)) :=
  fun A z hA ↦ by
    have hfun : (fun x : X ↦ Kernel.deterministic f hf z (TensorProd.sliceLeft x ⁻¹' A)) =
        (TensorProd.sliceRight (f z) ⁻¹' A).indicator 1 := by
      ext x; rw [Kernel.deterministic_apply' hf z ((TensorProd.measurableSet_iff.mp hA).1 x)]
      by_cases hx : ⟨x, f z⟩ ∈ A <;> simp [hx]
    rw [hfun]; exact measurable_one.indicator ((TensorProd.measurableSet_iff.mp hA).2 (f z))

/-- When `X` is countable with measurable singletons, slice-measurability holds automatically. -/
theorem sliceMeasurable_of_countable (X : Type*) [MeasurableSpace X] [Countable X]
    [MeasurableSingletonClass X] (P : Kernel Z Y) :
    ∀ (A : Set (TensorProd X Y)) (z : Z), MeasurableSet A →
      Measurable (fun x : X ↦ P z (TensorProd.sliceLeft x ⁻¹' A)) :=
  fun _ _ _ ↦ measurable_of_countable _

/-- Measurability of the fiberwise `1_X ⊗ P` family under slice-measurability. -/
theorem measurable_tensorIdLeft (X : Type*) [MeasurableSpace X] (P : Kernel Z Y)
    (hslice : ∀ (A : Set (TensorProd X Y)) (z : Z), MeasurableSet A →
      Measurable (fun x : X ↦ P z (TensorProd.sliceLeft x ⁻¹' A))) :
    Measurable (fun p : TensorProd X Z ↦ (P p.snd).map (TensorProd.sliceLeft p.fst)) := by
  refine Measure.measurable_measure.mpr fun A hA ↦ TensorProd.measurable_iff.mpr ⟨?_, ?_⟩
  · intro x; simp_rw [Measure.map_apply (TensorProd.measurable_sliceLeft x) hA]
    exact P.measurable_coe ((TensorProd.measurableSet_iff.mp hA).1 x)
  · intro z; simp_rw [Measure.map_apply (TensorProd.measurable_sliceLeft _) hA]
    exact hslice A z hA

/-- Tensor-product left-identity conditional kernel `1_X ⊗ P : Kernel (TensorProd X Z)
(TensorProd X Y)` whenever slice probabilities `x ↦ P z (sliceLeft x ⁻¹' A)` are measurable. -/
noncomputable def tensorIdLeft (X : Type*) [MeasurableSpace X] (P : Kernel Z Y)
    (hslice : ∀ (A : Set (TensorProd X Y)) (z : Z), MeasurableSet A →
      Measurable (fun x : X ↦ P z (TensorProd.sliceLeft x ⁻¹' A))) :
    Kernel (TensorProd X Z) (TensorProd X Y) :=
  Kernel.mk (fun p ↦ (P p.snd).map (TensorProd.sliceLeft p.fst))
    (measurable_tensorIdLeft X P hslice)

theorem tensorIdLeft_def (X : Type*) [MeasurableSpace X] (P : Kernel Z Y)
    (hslice : ∀ (A : Set (TensorProd X Y)) (z : Z), MeasurableSet A →
      Measurable (fun x : X ↦ P z (TensorProd.sliceLeft x ⁻¹' A))) :
    tensorIdLeft X P hslice = Kernel.mk (fun p ↦ (P p.snd).map (TensorProd.sliceLeft p.fst))
      (measurable_tensorIdLeft X P hslice) := rfl

@[simp, grind =] theorem tensorIdLeft_apply (X : Type*) [MeasurableSpace X] (P : Kernel Z Y)
    (hslice : ∀ (A : Set (TensorProd X Y)) (z : Z), MeasurableSet A →
      Measurable (fun x : X ↦ P z (TensorProd.sliceLeft x ⁻¹' A))) (p : TensorProd X Z) :
    tensorIdLeft X P hslice p = (P p.snd).map (TensorProd.sliceLeft p.fst) := rfl

instance instIsMarkovKernelTensorIdLeft (X : Type*) [MeasurableSpace X] (P : Kernel Z Y)
    [IsMarkovKernel P] (hslice : ∀ (A : Set (TensorProd X Y)) (z : Z), MeasurableSet A →
      Measurable (fun x : X ↦ P z (TensorProd.sliceLeft x ⁻¹' A))) :
    IsMarkovKernel (tensorIdLeft X P hslice) where
  isProbabilityMeasure p := by
    rw [tensorIdLeft_apply]
    have : AEMeasurable (TensorProd.sliceLeft p.fst : Y → TensorProd X Y) (P p.snd) :=
      (TensorProd.measurable_sliceLeft p.fst).aemeasurable
    infer_instance

/-- First projection identity for `tensorIdLeft X P`. -/
@[simp] theorem fst_comp_tensorIdLeft (X : Type*) [MeasurableSpace X] (P : Kernel Z Y)
    [IsMarkovKernel P] (hslice : ∀ (A : Set (TensorProd X Y)) (z : Z), MeasurableSet A →
      Measurable (fun x : X ↦ P z (TensorProd.sliceLeft x ⁻¹' A))) :
    Kernel.deterministic TensorProd.fst TensorProd.measurable_fst ∘ₖ tensorIdLeft X P hslice =
      Kernel.deterministic TensorProd.fst TensorProd.measurable_fst := by
  ext p s hs
  rw [Kernel.comp_apply' _ _ _ hs, Kernel.deterministic_apply' _ _ hs, tensorIdLeft_apply]
  simp_rw [Kernel.deterministic_apply' _ _ hs]
  rw [lintegral_map (by fun_prop) (TensorProd.measurable_sliceLeft p.fst)]
  have hconst : ∀ y : Y,
      s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (TensorProd.sliceLeft p.fst y).fst =
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.fst := fun _ ↦ rfl
  simp_rw [hconst, lintegral_const, measure_univ, mul_one]

/-- Second projection identity for `tensorIdLeft X P`. -/
@[simp] theorem snd_comp_tensorIdLeft (X : Type*) [MeasurableSpace X] (P : Kernel Z Y)
    (hslice : ∀ (A : Set (TensorProd X Y)) (z : Z), MeasurableSet A →
      Measurable (fun x : X ↦ P z (TensorProd.sliceLeft x ⁻¹' A))) :
    Kernel.deterministic TensorProd.snd TensorProd.measurable_snd ∘ₖ tensorIdLeft X P hslice =
      P ∘ₖ Kernel.deterministic TensorProd.snd TensorProd.measurable_snd := by
  ext p s hs
  rw [Kernel.comp_apply' _ _ _ hs, Kernel.comp_apply' _ _ _ hs, Kernel.deterministic_apply,
    lintegral_dirac' _ (P.measurable_coe hs), tensorIdLeft_apply]
  simp_rw [Kernel.deterministic_apply' _ _ hs]
  rw [lintegral_map (by fun_prop) (TensorProd.measurable_sliceLeft p.fst)]
  have hfun : (fun y : Y ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (TensorProd.sliceLeft p.fst y).snd) =
      s.indicator 1 := by ext y; rfl
  rw [hfun, lintegral_indicator_one hs]

end TensorIdLeft

/-! ### 4. Symmetric Monoidal Closed Structure on `MeasCat` and `Stoch` Countable Generation -/

section MeasCatSMCC

universe u

/-- `MeasCat` is a monoidal category under `TensorProd` and terminal unit `PUnit`. -/
scoped instance instMonoidalCategoryTensorProd : MonoidalCategory MeasCat.{u} where
  tensorObj X Y := MeasCat.of (TensorProd X Y)
  whiskerLeft _ {_ _} f := ⟨TensorProd.map id f.1, TensorProd.measurable_map measurable_id f.2⟩
  whiskerRight {_ _} f _ := ⟨TensorProd.map f.1 id, TensorProd.measurable_map f.2 measurable_id⟩
  tensorHom f g := ⟨TensorProd.map f.1 g.1, TensorProd.measurable_map f.2 g.2⟩
  tensorUnit := MeasCat.of PUnit
  associator X Y Z :=
    { hom := ⟨(TensorProd.assoc X Y Z).toFun, (TensorProd.assoc X Y Z).measurable_toFun⟩
      inv := ⟨(TensorProd.assoc X Y Z).invFun, (TensorProd.assoc X Y Z).measurable_invFun⟩
      hom_inv_id := Subtype.ext (funext fun _ ↦ rfl)
      inv_hom_id := Subtype.ext (funext fun _ ↦ rfl) }
  leftUnitor X :=
    { hom := ⟨(TensorProd.leftUnitor X).toFun, (TensorProd.leftUnitor X).measurable_toFun⟩
      inv := ⟨(TensorProd.leftUnitor X).invFun, (TensorProd.leftUnitor X).measurable_invFun⟩
      hom_inv_id := Subtype.ext (funext fun _ ↦ rfl)
      inv_hom_id := Subtype.ext (funext fun _ ↦ rfl) }
  rightUnitor X :=
    { hom := ⟨(TensorProd.rightUnitor X).toFun, (TensorProd.rightUnitor X).measurable_toFun⟩
      inv := ⟨(TensorProd.rightUnitor X).invFun, (TensorProd.rightUnitor X).measurable_invFun⟩
      hom_inv_id := Subtype.ext (funext fun _ ↦ rfl)
      inv_hom_id := Subtype.ext (funext fun _ ↦ rfl) }
  tensorHom_def _ _ := Subtype.ext (funext fun _ ↦ rfl)
  id_tensorHom_id _ _ := Subtype.ext (funext fun _ ↦ rfl)
  tensorHom_comp_tensorHom _ _ _ _ := Subtype.ext (funext fun _ ↦ rfl)
  whiskerLeft_id _ _ := Subtype.ext (funext fun _ ↦ rfl)
  id_whiskerRight _ _ := Subtype.ext (funext fun _ ↦ rfl)
  associator_naturality _ _ _ := Subtype.ext (funext fun _ ↦ rfl)
  leftUnitor_naturality _ := Subtype.ext (funext fun _ ↦ rfl)
  rightUnitor_naturality _ := Subtype.ext (funext fun _ ↦ rfl)
  pentagon _ _ _ _ := Subtype.ext (funext fun _ ↦ rfl)
  triangle _ _ := Subtype.ext (funext fun _ ↦ rfl)

/-- `MeasCat` is a symmetric monoidal category under `TensorProd`. -/
scoped instance instSymmetricCategoryTensorProd : SymmetricCategory MeasCat.{u} where
  braiding X Y :=
    { hom := ⟨(TensorProd.comm X.carrier Y.carrier).toFun,
        (TensorProd.comm X.carrier Y.carrier).measurable_toFun⟩
      inv := ⟨(TensorProd.comm X.carrier Y.carrier).invFun,
        (TensorProd.comm X.carrier Y.carrier).measurable_invFun⟩
      hom_inv_id := Subtype.ext (funext fun _ ↦ rfl)
      inv_hom_id := Subtype.ext (funext fun _ ↦ rfl) }
  braiding_naturality_right _ _ _ _ := Subtype.ext (funext fun _ ↦ rfl)
  braiding_naturality_left _ _ := Subtype.ext (funext fun _ ↦ rfl)
  hexagon_forward _ _ _ := Subtype.ext (funext fun _ ↦ rfl)
  hexagon_reverse _ _ _ := Subtype.ext (funext fun _ ↦ rfl)
  symmetry _ _ := Subtype.ext (funext fun _ ↦ rfl)

/-- Internal-hom endofunctor `Y ↦ MeasCat.of (MeasurableFunc X Y)` on `MeasCat`. -/
def ihomFunctor (X : MeasCat.{u}) : MeasCat.{u} ⥤ MeasCat.{u} where
  obj Y := MeasCat.of (MeasurableFunc X Y)
  map {_ _} g :=
    ⟨fun f ↦ ⟨g.1 ∘ f, g.2.comp f.measurable⟩,
      MeasurableFunc.measurable_toMeasurableFunc_iff.mpr fun x ↦
        g.2.comp (MeasurableFunc.measurable_evalAt x)⟩
  map_id _ := Subtype.ext (funext fun _ ↦ MeasurableFunc.ext (funext fun _ ↦ rfl))
  map_comp _ _ := Subtype.ext (funext fun _ ↦ MeasurableFunc.ext (funext fun _ ↦ rfl))

/-- Currying adjunction `tensorLeft X ⊣ ihomFunctor X` in `MeasCat`. -/
def ihomAdjunction (X : MeasCat.{u}) : MonoidalCategory.tensorLeft X ⊣ ihomFunctor X where
  unit :=
    { app _ := ⟨MeasurableFunc.tensorUnit, MeasurableFunc.measurable_tensorUnit⟩
      naturality _ _ _ := Subtype.ext (funext fun _ ↦ MeasurableFunc.ext (funext fun _ ↦ rfl)) }
  counit :=
    { app Y := ⟨fun p : TensorProd X (MeasurableFunc X Y) ↦ p.snd p.fst,
        MeasurableFunc.measurable_eval⟩
      naturality _ _ _ := Subtype.ext (funext fun _ ↦ rfl) }
  left_triangle_components _ := Subtype.ext (funext fun _ ↦ rfl)
  right_triangle_components _ :=
    Subtype.ext (funext fun _ ↦ MeasurableFunc.ext (funext fun _ ↦ rfl))

/-- `MeasCat` is a symmetric monoidal closed category (SMCC) with internal hom
`MeasurableFunc X Y`. -/
scoped instance instMonoidalClosedMeasCat : MonoidalClosed MeasCat.{u} where
  closed X := { rightAdj := ihomFunctor X, adj := ihomAdjunction X }

/-- Evaluation of the currying bijection `(ihomAdjunction X).homEquiv Z Y f` in `MeasCat`. -/
theorem measCat_curry_apply {X Z Y : MeasCat.{u}} (f : X ⊗ Z ⟶ Y) (z : Z) (x : X) :
    (show MeasurableFunc X Y from (ihomAdjunction X).homEquiv Z Y f z) x = f ⟨x, z⟩ := rfl

/-- `MonoidalClosed.curry f` in `MeasCat` agrees definitionally with `ihomAdjunction`. -/
theorem measCat_monoidalClosed_curry_eq {X Z Y : MeasCat.{u}} (f : X ⊗ Z ⟶ Y) :
    MonoidalClosed.curry f = (ihomAdjunction X).homEquiv Z Y f := rfl

end MeasCatSMCC

/-- **Section 6 Graph Map counterexample**: for `X = Y = ℝ` and `f = id : MeasurableFunc ℝ ℝ`,
the graph `x ↦ ⟨x, f x⟩` is not measurable into `TensorProd ℝ ℝ`, so no Graph Map
`Γ_· : Y^X → (X ⊗ Y)^X` exists on `TensorProd`. -/
theorem not_measurable_tensorGraphFun_id_real :
    ∃ f : MeasurableFunc ℝ ℝ, ¬ Measurable (fun x : ℝ ↦ (⟨x, f x⟩ : TensorProd ℝ ℝ)) :=
  ⟨⟨id, measurable_id⟩, not_measurable_diag_tensorProd_real⟩

/-- In `Stoch` (under the standard product `σ`-algebra), tensor product preserves
`CountablyGenerated`, unlike `TensorProd ℝ ℝ`. -/
theorem stoch_tensor_countablyGenerated (X Y : Stoch)
    [MeasurableSpace.CountablyGenerated X.obj] [MeasurableSpace.CountablyGenerated Y.obj] :
    MeasurableSpace.CountablyGenerated (X ⊗ Y).obj := by
  change MeasurableSpace.CountablyGenerated (X.obj.carrier × Y.obj.carrier); infer_instance

/-! ### 5. Stochastic Processes, SMwCC Transposes, Separated Cylinders, and Non-Unique Currying -/

/-- A stochastic process from `X` to `Y`: a probability measure on `MeasurableFunc X Y`. -/
@[ext] structure StochasticProcess (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] where
  /-- The probability measure on `MeasurableFunc X Y`. -/
  measure : Measure (MeasurableFunc X Y)
  /-- Proof that `measure` is a probability measure. -/
  [isProbability : IsProbabilityMeasure measure]

instance instIsProbabilityMeasureStochasticProcess {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (P : StochasticProcess X Y) :
    IsProbabilityMeasure P.measure :=
  P.isProbability

/-- A parameterized stochastic process from `X` to `Y` indexed by `Z`: a Markov kernel
`Z → Measure (MeasurableFunc X Y)`. -/
@[ext] structure ParameterizedStochasticProcess (Z X Y : Type*)
    [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y] where
  /-- The underlying Markov kernel into `MeasurableFunc X Y`. -/
  kernel : Kernel Z (MeasurableFunc X Y)
  /-- Proof that `kernel` is a Markov kernel. -/
  [isMarkov : IsMarkovKernel kernel]

instance instIsMarkovKernelParameterizedStochasticProcess {Z X Y : Type*}
    [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
    (P : ParameterizedStochasticProcess Z X Y) :
    IsMarkovKernel P.kernel :=
  P.isMarkov

namespace StochasticProcess

/-- View an unparameterized stochastic process as a `PUnit.{1}`-parameterized process. -/
noncomputable def toParameterized {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : StochasticProcess X Y) : ParameterizedStochasticProcess PUnit.{1} X Y where
  kernel := Kernel.const PUnit.{1} P.measure

theorem toParameterized_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : StochasticProcess X Y) : P.toParameterized = ⟨Kernel.const PUnit.{1} P.measure⟩ := rfl
@[simp, grind =] theorem toParameterized_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : StochasticProcess X Y) (u : PUnit.{1}) : P.toParameterized.kernel u = P.measure := rfl

end StochasticProcess

namespace ParameterizedStochasticProcess

variable {Z X Y : Type*} [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]

/-- Fiberwise evaluation transpose `\overline{P}(· | (x, z)) = (P z).map (evalAt x)`. -/
noncomputable def evalTransposeMeasure (P : ParameterizedStochasticProcess Z X Y)
    (x : X) (z : Z) : Measure Y :=
  (P.kernel z).map (MeasurableFunc.evalAt x)

theorem evalTransposeMeasure_def (P : ParameterizedStochasticProcess Z X Y) (x : X) (z : Z) :
    P.evalTransposeMeasure x z = (P.kernel z).map (MeasurableFunc.evalAt x) := rfl

instance instIsProbabilityMeasureEvalTransposeMeasure (P : ParameterizedStochasticProcess Z X Y)
    (x : X) (z : Z) : IsProbabilityMeasure (P.evalTransposeMeasure x z) := by
  rw [evalTransposeMeasure_def]
  have : AEMeasurable (MeasurableFunc.evalAt x : MeasurableFunc X Y → Y) (P.kernel z) :=
    (MeasurableFunc.measurable_evalAt x).aemeasurable
  infer_instance

/-- Evaluation of `P.evalTransposeMeasure x z` on measurable `B ⊆ Y` is
`P.kernel z (evalAt x ⁻¹' B)`. -/
@[simp, grind =] theorem evalTransposeMeasure_apply (P : ParameterizedStochasticProcess Z X Y)
    (x : X) (z : Z) {B : Set Y} (hB : MeasurableSet B) :
    P.evalTransposeMeasure x z B = P.kernel z (MeasurableFunc.evalAt x ⁻¹' B) :=
  Measure.map_apply (MeasurableFunc.measurable_evalAt x) hB

/-- Measurability of the fiberwise evaluation transpose on `TensorProd X Z`. -/
theorem measurable_evalTranspose (P : ParameterizedStochasticProcess Z X Y)
    (hslice : ∀ (B : Set Y) (z : Z), MeasurableSet B →
      Measurable (fun x : X ↦ P.kernel z (MeasurableFunc.evalAt x ⁻¹' B))) :
    Measurable (fun p : TensorProd X Z ↦ P.evalTransposeMeasure p.fst p.snd) := by
  refine Measure.measurable_measure.mpr fun B hB ↦ TensorProd.measurable_iff.mpr ⟨?_, ?_⟩
  · intro x; simp_rw [evalTransposeMeasure_apply P x _ hB]
    exact P.kernel.measurable_coe (MeasurableFunc.measurable_evalAt x hB)
  · intro z; simp_rw [evalTransposeMeasure_apply P _ z hB]; exact hslice B z hB

/-- Conditional transpose Markov kernel `\overline{P} : Kernel (TensorProd X Z) Y` when
every slice function `x ↦ P.kernel z (evalAt x ⁻¹' B)` is measurable. -/
noncomputable def evalTransposeKernel (P : ParameterizedStochasticProcess Z X Y)
    (hslice : ∀ (B : Set Y) (z : Z), MeasurableSet B →
      Measurable (fun x : X ↦ P.kernel z (MeasurableFunc.evalAt x ⁻¹' B))) :
    Kernel (TensorProd X Z) Y :=
  Kernel.mk (fun p ↦ P.evalTransposeMeasure p.fst p.snd) (P.measurable_evalTranspose hslice)

theorem evalTransposeKernel_def (P : ParameterizedStochasticProcess Z X Y)
    (hslice : ∀ (B : Set Y) (z : Z), MeasurableSet B →
      Measurable (fun x : X ↦ P.kernel z (MeasurableFunc.evalAt x ⁻¹' B))) :
    P.evalTransposeKernel hslice = Kernel.mk (fun p ↦ P.evalTransposeMeasure p.fst p.snd)
      (P.measurable_evalTranspose hslice) := rfl

@[simp, grind =] theorem evalTransposeKernel_apply (P : ParameterizedStochasticProcess Z X Y)
    (hslice : ∀ (B : Set Y) (z : Z), MeasurableSet B →
      Measurable (fun x : X ↦ P.kernel z (MeasurableFunc.evalAt x ⁻¹' B)))
    (p : TensorProd X Z) :
    P.evalTransposeKernel hslice p = P.evalTransposeMeasure p.fst p.snd := rfl

instance instIsMarkovKernelEvalTransposeKernel (P : ParameterizedStochasticProcess Z X Y)
    (hslice : ∀ (B : Set Y) (z : Z), MeasurableSet B →
      Measurable (fun x : X ↦ P.kernel z (MeasurableFunc.evalAt x ⁻¹' B))) :
    IsMarkovKernel (P.evalTransposeKernel hslice) where
  isProbabilityMeasure p := by rw [evalTransposeKernel_apply]; infer_instance

/-- Factorization of the evaluation transpose through `1_X ⊗ P` and `δ_{ev}`. -/
theorem evalTransposeKernel_eq_comp (P : ParameterizedStochasticProcess Z X Y)
    (hslice : ∀ (B : Set Y) (z : Z), MeasurableSet B →
      Measurable (fun x : X ↦ P.kernel z (MeasurableFunc.evalAt x ⁻¹' B)))
    (hsliceU : ∀ (A : Set (TensorProd X (MeasurableFunc X Y))) (z : Z), MeasurableSet A →
      Measurable (fun x : X ↦ P.kernel z (TensorProd.sliceLeft x ⁻¹' A))) :
    Kernel.deterministic (fun p : TensorProd X (MeasurableFunc X Y) ↦ p.snd p.fst)
        MeasurableFunc.measurable_eval ∘ₖ tensorIdLeft X P.kernel hsliceU =
      P.evalTransposeKernel hslice := by
  ext p B hB
  rw [Kernel.comp_apply' _ _ _ hB, evalTransposeKernel_apply,
    evalTransposeMeasure_apply P p.fst p.snd hB, tensorIdLeft_apply]
  simp_rw [Kernel.deterministic_apply' MeasurableFunc.measurable_eval _ hB]
  rw [lintegral_map (by fun_prop) (TensorProd.measurable_sliceLeft p.fst)]
  have hfun : (fun f : MeasurableFunc X Y ↦
      B.indicator (fun _ ↦ (1 : ℝ≥0∞))
        ((TensorProd.sliceLeft p.fst f).snd (TensorProd.sliceLeft p.fst f).fst)) =
      (MeasurableFunc.evalAt p.fst ⁻¹' B).indicator 1 := by
    ext f; by_cases hf : f p.fst ∈ B <;> simp [hf]
  rw [hfun, lintegral_indicator_one (MeasurableFunc.measurable_evalAt p.fst hB)]

/-- Measurability of the evaluation transpose on `X × Z` when `X` is countable with
measurable singletons. -/
theorem measurable_evalTransposeCountable [Countable X] [MeasurableSingletonClass X]
    (P : ParameterizedStochasticProcess Z X Y) :
    Measurable (fun p : X × Z ↦ P.evalTransposeMeasure p.1 p.2) := by
  refine Measure.measurable_measure.mpr fun B hB s hs ↦ ?_
  have hpre : (fun p : X × Z ↦ P.evalTransposeMeasure p.1 p.2 B) ⁻¹' s =
      ⋃ x : X, {x} ×ˢ ((fun z ↦ P.kernel z (MeasurableFunc.evalAt x ⁻¹' B)) ⁻¹' s) := by
    ext ⟨x, z⟩; simp [evalTransposeMeasure_apply P x z hB]
  rw [hpre]
  exact MeasurableSet.iUnion fun x ↦ (measurableSet_singleton x).prod
    ((P.kernel.measurable_coe (MeasurableFunc.measurable_evalAt x hB)) hs)

/-- When `X` is countable with measurable singletons, every parameterized stochastic process
`P` automatically admits a Markov transpose kernel on `X × Z`. -/
noncomputable def evalTransposeKernelOfCountable [Countable X] [MeasurableSingletonClass X]
    (P : ParameterizedStochasticProcess Z X Y) : Kernel (X × Z) Y :=
  Kernel.mk (fun p ↦ P.evalTransposeMeasure p.1 p.2) P.measurable_evalTransposeCountable

theorem evalTransposeKernelOfCountable_def [Countable X] [MeasurableSingletonClass X]
    (P : ParameterizedStochasticProcess Z X Y) :
    P.evalTransposeKernelOfCountable =
      Kernel.mk (fun p ↦ P.evalTransposeMeasure p.1 p.2) P.measurable_evalTransposeCountable := rfl

@[simp, grind =] theorem evalTransposeKernelOfCountable_apply [Countable X]
    [MeasurableSingletonClass X] (P : ParameterizedStochasticProcess Z X Y) (p : X × Z) :
    P.evalTransposeKernelOfCountable p = P.evalTransposeMeasure p.1 p.2 := rfl

instance instIsMarkovKernelEvalTransposeKernelOfCountable
    [Countable X] [MeasurableSingletonClass X] (P : ParameterizedStochasticProcess Z X Y) :
    IsMarkovKernel P.evalTransposeKernelOfCountable where
  isProbabilityMeasure p := by rw [evalTransposeKernelOfCountable_apply]; infer_instance

end ParameterizedStochasticProcess

/-! #### Erratum 1c: Non-measurability of evaluation transpose for a perfect process on `ℝ^ℝ` -/

private lemma exists_unique_support_of_zero_one_real (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h01 : ∀ B : Set ℝ, MeasurableSet B → ν B = 0 ∨ ν B = 1) : ∃ r : ℝ, ν {r} = 1 := by
  classical
  let ℬ : Set (Set ℝ) := {B ∈ TopologicalSpace.countableBasis ℝ | ν B = 0}
  let Z : Set ℝ := ⋃ B ∈ ℬ, B
  have hZ_open : IsOpen Z := isOpen_biUnion fun _ hB ↦
    TopologicalSpace.isOpen_of_mem_countableBasis (Set.mem_sep_iff.mp hB).1
  have hZ_null : ν Z = 0 :=
    (measure_biUnion_null_iff ((TopologicalSpace.countable_countableBasis ℝ).mono fun _ hB ↦
      (Set.mem_sep_iff.mp hB).1)).mpr fun _ hB ↦ (Set.mem_sep_iff.mp hB).2
  have hZc_one : ν Zᶜ = 1 := by rw [prob_compl_eq_one_sub hZ_open.measurableSet, hZ_null, tsub_zero]
  have hZc_ne : Zᶜ.Nonempty := by
    by_contra hempty; rw [not_nonempty_iff_eq_empty] at hempty
    rw [hempty, measure_empty] at hZc_one; exact zero_ne_one hZc_one
  obtain ⟨r, hr⟩ := hZc_ne
  have hsub : Zᶜ ⊆ {r} := fun s hs ↦ by
    by_contra hne
    obtain ⟨U, V, hUo, hVo, hrU, hsV, hUV⟩ := t2_separation (Ne.symm hne)
    obtain ⟨B₁, hB₁_basis, hrB₁, hB₁U⟩ :=
      (TopologicalSpace.isBasis_countableBasis ℝ).exists_subset_of_mem_open hrU hUo
    obtain ⟨B₂, hB₂_basis, hsB₂, hB₂V⟩ :=
      (TopologicalSpace.isBasis_countableBasis ℝ).exists_subset_of_mem_open hsV hVo
    have hB₁_one : ν B₁ = 1 :=
      (h01 B₁ (TopologicalSpace.isOpen_of_mem_countableBasis hB₁_basis).measurableSet).resolve_left
        fun h0 ↦ hr (mem_biUnion ⟨hB₁_basis, h0⟩ hrB₁)
    have hB₂_one : ν B₂ = 1 :=
      (h01 B₂ (TopologicalSpace.isOpen_of_mem_countableBasis hB₂_basis).measurableSet).resolve_left
        fun h0 ↦ hs (mem_biUnion ⟨hB₂_basis, h0⟩ hsB₂)
    have hunion_le : ν (B₁ ∪ B₂) ≤ 1 := (measure_mono (subset_univ _)).trans_eq measure_univ
    rw [measure_union (hUV.mono hB₁U hB₂V)
      (TopologicalSpace.isOpen_of_mem_countableBasis hB₂_basis).measurableSet,
      hB₁_one, hB₂_one] at hunion_le; norm_num at hunion_le
  exact ⟨r, (Subset.antisymm hsub (singleton_subset_iff.mpr hr)) ▸ hZc_one⟩

/-- **Erratum 1c counterexample**: there exists a stochastic process `P` on `MeasurableFunc ℝ ℝ`
whose measure is both a probability measure and a perfect measure (`IsPerfectMeasure`), yet
`x ↦ P.measure (evalAt x ⁻¹' {1})` (and hence `x ↦ (P.measure).map (evalAt x)`) is not Borel
measurable in `x : ℝ`, and `x ↦ P.measure (sliceLeft x ⁻¹' U)` fails measurability for
`U = eval ⁻¹' {1} ⊆ TensorProd ℝ (MeasurableFunc ℝ ℝ)`. -/
theorem exists_perfect_stochasticProcess_nonMeasurable_eval :
    ∃ P : StochasticProcess ℝ ℝ,
      IsPerfectMeasure P.measure ∧
      ¬ Measurable (fun x : ℝ ↦ P.measure (MeasurableFunc.evalAt x ⁻¹' {1})) ∧
      ¬ Measurable (fun x : ℝ ↦ P.toParameterized.evalTransposeMeasure x PUnit.unit) ∧
      ∃ U : Set (TensorProd ℝ (MeasurableFunc ℝ ℝ)),
        MeasurableSet U ∧
        ¬ Measurable (fun x : ℝ ↦ P.measure (TensorProd.sliceLeft x ⁻¹' U)) := by
  obtain ⟨N, hN⟩ := exists_not_measurableSet_real_local
  let f₀ : ℝ → ℝ := N.indicator (fun _ ↦ (1 : ℝ))
  let ν : Measure (MeasurableFunc ℝ ℝ) := (Measure.dirac f₀).toMeasurableFunc
  let P : StochasticProcess ℝ ℝ := ⟨ν⟩
  have hν_01 : ∀ A : Set (MeasurableFunc ℝ ℝ), MeasurableSet A → ν A = 0 ∨ ν A = 1 := fun A hA ↦ by
    have hA' : MeasurableSet[MeasurableSpace.comap
        (fun f : MeasurableFunc ℝ ℝ ↦ (f : ℝ → ℝ)) inferInstance] A := by
      rwa [MeasurableFunc.comap_coe_eq]
    rcases MeasurableSpace.measurableSet_comap.mp hA' with ⟨C, hC, rfl⟩
    rw [show ν ((fun f : MeasurableFunc ℝ ℝ ↦ (f : ℝ → ℝ)) ⁻¹' C) = Measure.dirac f₀ C from
      Measure.toMeasurableFunc_preimage (Measure.dirac f₀) hC, Measure.dirac_apply' f₀ hC]
    by_cases hf₀ : f₀ ∈ C <;> simp [hf₀]
  have hperf : IsPerfectMeasure ν := fun φ hφ E hE ↦ by
    by_cases h0 : ν (φ ⁻¹' E) = 0
    · exact ⟨∅, MeasurableSet.empty, empty_subset E, by simpa only [sdiff_empty] using h0⟩
    · have hE1 : ν (φ ⁻¹' E) = 1 := (hν_01 _ hE).resolve_left h0
      have hmap01 : ∀ B : Set ℝ, MeasurableSet B → ν.map φ B = 0 ∨ ν.map φ B = 1 := fun B hB ↦
        (Measure.map_apply hφ hB).symm ▸ hν_01 _ (hφ hB)
      have : IsProbabilityMeasure (ν.map φ) :=
        have : AEMeasurable φ ν := hφ.aemeasurable; inferInstance
      obtain ⟨r, hr⟩ := exists_unique_support_of_zero_one_real (ν.map φ) hmap01
      rw [Measure.map_apply hφ (measurableSet_singleton r)] at hr
      have hrE : r ∈ E := by
        by_contra hrnE
        have hdisj : Disjoint (φ ⁻¹' {r}) (φ ⁻¹' E) := Set.disjoint_iff.mpr fun _ ⟨hgr, hgE⟩ ↦
          hrnE (mem_singleton_iff.mp hgr ▸ hgE)
        have hle : ν (φ ⁻¹' {r} ∪ φ ⁻¹' E) ≤ 1 :=
          (measure_mono (subset_univ _)).trans_eq measure_univ
        rw [measure_union hdisj hE, hr, hE1] at hle; norm_num at hle
      exact ⟨{r}, measurableSet_singleton r, singleton_subset_iff.mpr hrE,
        measure_mono_null (show φ ⁻¹' (E \ {r}) ⊆ (φ ⁻¹' {r})ᶜ from fun _ hg hgr ↦ hg.2 hgr)
          ((prob_compl_eq_zero_iff (hφ (measurableSet_singleton r))).mpr hr)⟩
  have hval : ∀ x : ℝ, P.measure (MeasurableFunc.evalAt x ⁻¹' {1}) =
      N.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := fun x ↦ by
    let C : Set (ℝ → ℝ) := (fun g : ℝ → ℝ ↦ g x) ⁻¹' {1}
    have hC : MeasurableSet C := (measurable_pi_apply x) (measurableSet_singleton 1)
    change ν (MeasurableFunc.evalAt x ⁻¹' {1}) = _
    rw [show MeasurableFunc.evalAt x ⁻¹' ({1} : Set ℝ) =
        (fun f : MeasurableFunc ℝ ℝ ↦ (f : ℝ → ℝ)) ⁻¹' C from rfl,
      Measure.toMeasurableFunc_preimage (Measure.dirac f₀) hC, Measure.dirac_apply' f₀ hC]
    by_cases hx : x ∈ N <;> simp [C, f₀, hx]
  have hnot_meas : ¬ Measurable (fun x : ℝ ↦ P.measure (MeasurableFunc.evalAt x ⁻¹' {1})) := by
    intro hm
    have hpre : (fun x : ℝ ↦ P.measure (MeasurableFunc.evalAt x ⁻¹' {1})) ⁻¹' {1} = N := by
      ext x; rw [mem_preimage, hval x]; by_cases hx : x ∈ N <;> simp [hx]
    exact hN (hpre ▸ hm (measurableSet_singleton 1))
  have hnot_map :
      ¬ Measurable (fun x : ℝ ↦ P.toParameterized.evalTransposeMeasure x PUnit.unit) := by
    intro hm; refine hnot_meas ?_
    have heq : (fun x : ℝ ↦ P.measure (MeasurableFunc.evalAt x ⁻¹' {1})) =
        fun x : ℝ ↦ P.toParameterized.evalTransposeMeasure x PUnit.unit ({1} : Set ℝ) := by
      ext x; rw [ParameterizedStochasticProcess.evalTransposeMeasure_apply
        P.toParameterized x PUnit.unit (measurableSet_singleton 1)]; rfl
    rw [heq]; exact (Measure.measurable_coe (measurableSet_singleton 1)).comp hm
  let U : Set (TensorProd ℝ (MeasurableFunc ℝ ℝ)) :=
    (fun p : TensorProd ℝ (MeasurableFunc ℝ ℝ) ↦ p.snd p.fst) ⁻¹' {1}
  refine ⟨P, hperf, hnot_meas, hnot_map, U,
    MeasurableFunc.measurable_eval (measurableSet_singleton 1), hnot_meas⟩

/-! #### Independent Product Stochastic Processes via Separated Cylinders (Lemma 11 & Remark 12) -/

section ProductProcesses

variable {Z X Y : Type*} [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]

/-- Measurability of the independent product stochastic process kernel on `MeasurableFunc X Y`
via `separatedCylinders`. -/
theorem measurable_productStochasticProcess [MeasurableSingletonClass X] [Nonempty Y]
    (S : Kernel (TensorProd X Z) Y) [IsMarkovKernel S] :
    Measurable (fun z ↦ (Measure.infinitePi (fun x ↦ S ⟨x, z⟩)).toMeasurableFunc) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_separatedCylinders.symm isPiSystem_separatedCylinders ?_
  rintro s (rfl | ⟨I, A, _, _, hA, rfl⟩)
  · simp only [measure_empty]; exact measurable_const
  · have hpre : (⋂ i ∈ I, MeasurableFunc.evalAt i ⁻¹' A i) =
        (fun f : MeasurableFunc X Y ↦ (f : X → Y)) ⁻¹' Set.pi (I : Set X) A := by ext f; simp
    have hcalc : ∀ z : Z, (Measure.infinitePi (fun x ↦ S ⟨x, z⟩)).toMeasurableFunc
        (⋂ i ∈ I, MeasurableFunc.evalAt i ⁻¹' A i) = ∏ i ∈ I, S ⟨i, z⟩ (A i) := fun z ↦ by
      rw [hpre, Measure.toMeasurableFunc_preimage _
          (MeasurableSet.pi I.countable_toSet fun i hi ↦ (hA i hi).1),
        Measure.infinitePi_pi _ fun i hi ↦ (hA i hi).1]
    simp_rw [hcalc]
    exact Finset.measurable_prod I fun i hi ↦
      (S.measurable_coe (hA i hi).1).comp (TensorProd.measurable_sliceLeft i)

/-- Product stochastic process `P(⋂ i ∈ I, ev_{x_i}⁻¹(B_i) | z) = ∏ i ∈ I, S(B_i | ⟨x_i, z⟩)`. -/
noncomputable def productStochasticProcess [MeasurableSingletonClass X] [Nonempty Y]
    (S : Kernel (TensorProd X Z) Y) [IsMarkovKernel S] : ParameterizedStochasticProcess Z X Y where
  kernel := Kernel.mk (fun z ↦ (Measure.infinitePi (fun x ↦ S ⟨x, z⟩)).toMeasurableFunc)
    (measurable_productStochasticProcess S)
  isMarkov := ⟨fun z ↦ by
    change IsProbabilityMeasure ((Measure.infinitePi (fun x ↦ S ⟨x, z⟩)).toMeasurableFunc)
    infer_instance⟩

theorem productStochasticProcess_def [MeasurableSingletonClass X] [Nonempty Y]
    (S : Kernel (TensorProd X Z) Y) [IsMarkovKernel S] :
    (productStochasticProcess S).kernel =
      Kernel.mk (fun z ↦ (Measure.infinitePi (fun x ↦ S ⟨x, z⟩)).toMeasurableFunc)
        (measurable_productStochasticProcess S) := rfl

@[simp, grind =] theorem productStochasticProcess_apply [MeasurableSingletonClass X] [Nonempty Y]
    (S : Kernel (TensorProd X Z) Y) [IsMarkovKernel S] (z : Z) :
    (productStochasticProcess S).kernel z =
      (Measure.infinitePi (fun x ↦ S ⟨x, z⟩)).toMeasurableFunc := rfl

/-- On any finite cylinder `⋂ i ∈ I, evalAt i ⁻¹' B i`, `productStochasticProcess S` equals
the product `∏ i ∈ I, S ⟨i, z⟩ (B i)`. -/
theorem productStochasticProcess_cylinder [MeasurableSingletonClass X] [Nonempty Y]
    (S : Kernel (TensorProd X Z) Y) [IsMarkovKernel S] (z : Z) (I : Finset X) {B : X → Set Y}
    (hB : ∀ i ∈ I, MeasurableSet (B i)) :
    (productStochasticProcess S).kernel z (⋂ i ∈ I, MeasurableFunc.evalAt i ⁻¹' B i) =
      ∏ i ∈ I, S ⟨i, z⟩ (B i) := by
  have hpre : (⋂ i ∈ I, MeasurableFunc.evalAt i ⁻¹' B i) =
      (fun f : MeasurableFunc X Y ↦ (f : X → Y)) ⁻¹' Set.pi (I : Set X) B := by ext f; simp
  rw [productStochasticProcess_apply, hpre,
    Measure.toMeasurableFunc_preimage _ (MeasurableSet.pi I.countable_toSet hB),
    Measure.infinitePi_pi _ hB]

/-- Uniqueness of the independent product stochastic process: any Markov kernel into
`MeasurableFunc X Y` satisfying the finite-cylinder product formula equals
`productStochasticProcess S`. -/
theorem eq_productStochasticProcess_of_cylinder [MeasurableSingletonClass X] [Nonempty Y]
    (S : Kernel (TensorProd X Z) Y) [IsMarkovKernel S] (P : ParameterizedStochasticProcess Z X Y)
    (hP : ∀ (z : Z) (I : Finset X) (B : X → Set Y), (∀ i ∈ I, MeasurableSet (B i)) →
      P.kernel z (⋂ i ∈ I, MeasurableFunc.evalAt i ⁻¹' B i) = ∏ i ∈ I, S ⟨i, z⟩ (B i)) :
    P = productStochasticProcess S := by
  refine ParameterizedStochasticProcess.ext (Kernel.ext fun z ↦ ?_)
  rw [productStochasticProcess_apply]
  refine Measure.toMeasurableFunc_unique (Measure.eq_infinitePi (μ := fun x ↦ S ⟨x, z⟩)
    fun I B hB ↦ ?_)
  rw [Measure.map_apply MeasurableFunc.measurable_coe
    (MeasurableSet.pi I.countable_toSet fun _ _ ↦ hB _)]
  have hpre : (fun f : MeasurableFunc X Y ↦ (f : X → Y)) ⁻¹' Set.pi (I : Set X) B =
      ⋂ i ∈ I, MeasurableFunc.evalAt i ⁻¹' B i := by ext f; simp
  rw [hpre]
  exact hP z I B (fun i _ ↦ hB i)

/-- Evaluation transpose of `productStochasticProcess S` recovers `S p` unconditionally on
`TensorProd X Z`. -/
theorem evalTransposeKernel_productStochasticProcess [MeasurableSingletonClass X] [Nonempty Y]
    (S : Kernel (TensorProd X Z) Y) [IsMarkovKernel S] :
    ∃ hslice : ∀ (B : Set Y) (z : Z), MeasurableSet B →
        Measurable (fun x : X ↦
          (productStochasticProcess S).kernel z (MeasurableFunc.evalAt x ⁻¹' B)),
      ∀ p : TensorProd X Z,
        (productStochasticProcess S).evalTransposeKernel hslice p = S p := by
  have hslice : ∀ (B : Set Y) (z : Z), MeasurableSet B →
      Measurable (fun x : X ↦
        (productStochasticProcess S).kernel z (MeasurableFunc.evalAt x ⁻¹' B)) :=
    fun B z hB ↦ by
      have heq : (fun x : X ↦
          (productStochasticProcess S).kernel z (MeasurableFunc.evalAt x ⁻¹' B)) =
          fun x : X ↦ S ⟨x, z⟩ B := by
        ext x; have hc := productStochasticProcess_cylinder S z {x} (fun _ _ ↦ hB)
        simpa only [Finset.mem_singleton, iInter_iInter_eq_left, Finset.prod_singleton] using hc
      rw [heq]; exact (S.measurable_coe hB).comp (TensorProd.measurable_sliceRight z)
  refine ⟨hslice, fun p ↦ ?_⟩
  ext B hB
  rw [ParameterizedStochasticProcess.evalTransposeKernel_apply,
    ParameterizedStochasticProcess.evalTransposeMeasure_apply _ p.fst p.snd hB]
  have hc := productStochasticProcess_cylinder S p.snd {p.fst} (fun _ _ ↦ hB)
  simpa only [Finset.mem_singleton, iInter_iInter_eq_left, Finset.prod_singleton] using hc

end ProductProcesses

/-! #### Appendix B: Failure of Unique Currying in Countably Generated Perfect Kernels -/

section AppendixB

/-- First indicator function `(b, c) = (1, 2)` on `Bool → Fin 3`. -/
def appBF12 : MeasurableFunc Bool (Fin 3) :=
  ⟨fun b ↦ if b then 2 else 1, measurable_of_countable _⟩
/-- Second indicator function `(c, b) = (2, 1)` on `Bool → Fin 3`. -/
def appBF21 : MeasurableFunc Bool (Fin 3) :=
  ⟨fun b ↦ if b then 1 else 2, measurable_of_countable _⟩
/-- Constant function `(b, b) = (1, 1)` on `Bool → Fin 3`. -/
def appBF11 : MeasurableFunc Bool (Fin 3) := ⟨fun _ ↦ 1, measurable_const⟩
/-- Constant function `(c, c) = (2, 2)` on `Bool → Fin 3`. -/
def appBF22 : MeasurableFunc Bool (Fin 3) := ⟨fun _ ↦ 2, measurable_const⟩

private lemma appBF12_ne_F21 : appBF12 ≠ appBF21 := fun h ↦ by
  have h0 := DFunLike.congr_fun h false; simp [appBF12, appBF21] at h0
private lemma appBF12_ne_F11 : appBF12 ≠ appBF11 := fun h ↦ by
  have h1 := DFunLike.congr_fun h true; simp [appBF12, appBF11] at h1
private lemma appBF12_ne_F22 : appBF12 ≠ appBF22 := fun h ↦ by
  have h0 := DFunLike.congr_fun h false; simp [appBF12, appBF22] at h0

private lemma appB_isPerfect (f g : MeasurableFunc Bool (Fin 3)) :
    IsPerfectMeasure
      ((1 / 2 : ℝ≥0∞) • Measure.dirac f + (1 / 2 : ℝ≥0∞) • Measure.dirac g) := by
  classical
  intro φ hφ E hE
  let B : Set ℝ := (if φ f ∈ E then {φ f} else ∅) ∪ (if φ g ∈ E then {φ g} else ∅)
  have hB : MeasurableSet B := by
    dsimp only [B]; refine MeasurableSet.union ?_ ?_ <;> split_ifs <;>
      first | exact measurableSet_singleton _ | exact MeasurableSet.empty
  have hBE : B ⊆ E := fun r hr ↦ by
    dsimp only [B] at hr; rcases hr with hr | hr <;> split_ifs at hr with hmem
    · exact (mem_singleton_iff.mp hr).symm ▸ hmem
    · exact False.elim hr
    · exact (mem_singleton_iff.mp hr).symm ▸ hmem
    · exact False.elim hr
  have hf_not : f ∉ φ ⁻¹' (E \ B) := fun ⟨hfE, hfnB⟩ ↦ hfnB (Or.inl (by simp [hfE]))
  have hg_not : g ∉ φ ⁻¹' (E \ B) := fun ⟨hgE, hgnB⟩ ↦ hgnB (Or.inr (by simp [hgE]))
  refine ⟨B, hB, hBE, ?_⟩
  have hEB : MeasurableSet (φ ⁻¹' (E \ B)) := hE.diff (hφ hB)
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' f hEB, Measure.dirac_apply' g hEB,
    indicator_of_notMem hf_not, indicator_of_notMem hg_not, mul_zero, add_zero]

/-- Balanced mixture stochastic process `P = (1/2) δ_{(1,2)} + (1/2) δ_{(2,1)}` on
`Bool → Fin 3`. -/
noncomputable def appBP : StochasticProcess Bool (Fin 3) where
  measure := (1 / 2 : ℝ≥0∞) • Measure.dirac appBF12 + (1 / 2 : ℝ≥0∞) • Measure.dirac appBF21
  isProbability := ⟨by simp [ENNReal.inv_two_add_inv_two]⟩

/-- Balanced mixture stochastic process `Q = (1/2) δ_{(1,1)} + (1/2) δ_{(2,2)}` on
`Bool → Fin 3`. -/
noncomputable def appBQ : StochasticProcess Bool (Fin 3) where
  measure := (1 / 2 : ℝ≥0∞) • Measure.dirac appBF11 + (1 / 2 : ℝ≥0∞) • Measure.dirac appBF22
  isProbability := ⟨by simp [ENNReal.inv_two_add_inv_two]⟩

theorem appBP_def :
    appBP.measure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac appBF12 + (1 / 2 : ℝ≥0∞) • Measure.dirac appBF21 := rfl
theorem appBQ_def :
    appBQ.measure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac appBF11 + (1 / 2 : ℝ≥0∞) • Measure.dirac appBF22 := rfl

/-- `MeasurableFunc Bool (Fin 3)` is countably generated. -/
theorem appB_countablyGenerated_measFunc :
    MeasurableSpace.CountablyGenerated (MeasurableFunc Bool (Fin 3)) := by
  have : Countable (MeasurableFunc Bool (Fin 3)) :=
    (DFunLike.coe_injective :
      Injective (fun f : MeasurableFunc Bool (Fin 3) ↦ (f : Bool → Fin 3))).countable
  infer_instance

/-- The mixture prior `appBP` is a perfect probability measure. -/
theorem appB_isPerfectMeasure_P : IsPerfectMeasure appBP.measure :=
  appB_isPerfect appBF12 appBF21

/-- The mixture prior `appBQ` is a perfect probability measure. -/
theorem appB_isPerfectMeasure_Q : IsPerfectMeasure appBQ.measure :=
  appB_isPerfect appBF11 appBF22

/-- The two mixture stochastic processes `appBP` and `appBQ` are distinct (`P ≠ Q`). -/
theorem appB_ne : appBP ≠ appBQ := by
  intro heq
  have hm := congrArg (fun S : StochasticProcess Bool (Fin 3) ↦ S.measure {appBF12}) heq
  have hm_meas : MeasurableSet ({appBF12} : Set (MeasurableFunc Bool (Fin 3))) := by
    have heval : ({appBF12} : Set (MeasurableFunc Bool (Fin 3))) =
        (MeasurableFunc.evalAt false ⁻¹' {1}) ∩ (MeasurableFunc.evalAt true ⁻¹' {2}) := by
      ext f; simp only [mem_singleton_iff, mem_inter_iff, mem_preimage, MeasurableFunc.evalAt_apply]
      refine ⟨?_, fun ⟨hf0, hf1⟩ ↦ MeasurableFunc.ext (funext fun b ↦ ?_)⟩
      · rintro rfl; simp [appBF12]
      · cases b <;> [exact hf0; exact hf1]
    rw [heval]
    exact (MeasurableFunc.measurable_evalAt false (measurableSet_singleton 1)).inter
      (MeasurableFunc.measurable_evalAt true (measurableSet_singleton 2))
  rw [appBP_def, appBQ_def] at hm
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hm_meas,
    indicator_of_mem (mem_singleton appBF12),
    indicator_of_notMem (mem_singleton_iff.not.mpr appBF12_ne_F21.symm),
    indicator_of_notMem (mem_singleton_iff.not.mpr appBF12_ne_F11.symm),
    indicator_of_notMem (mem_singleton_iff.not.mpr appBF12_ne_F22.symm)] at hm
  norm_num at hm

/-- Both `appBP` and `appBQ` induce the exact same evaluation transpose kernel
`x ↦ (1/2) • δ_1 + (1/2) • δ_2` on both `Bool × PUnit → Fin 3` and `TensorProd Bool PUnit → Fin 3`
(taking values `0`, `1/2`, `1/2` on `{0}`, `{1}`, `{2}`). -/
theorem appB_evalTranspose_eq :
    appBP.toParameterized.evalTransposeKernelOfCountable =
      appBQ.toParameterized.evalTransposeKernelOfCountable ∧
      (∀ (hP : ∀ (B : Set (Fin 3)) (u : PUnit.{1}), MeasurableSet B →
          Measurable (fun x : Bool ↦
            appBP.toParameterized.kernel u (MeasurableFunc.evalAt x ⁻¹' B)))
        (hQ : ∀ (B : Set (Fin 3)) (u : PUnit.{1}), MeasurableSet B →
          Measurable (fun x : Bool ↦
            appBQ.toParameterized.kernel u (MeasurableFunc.evalAt x ⁻¹' B))),
        appBP.toParameterized.evalTransposeKernel hP =
          appBQ.toParameterized.evalTransposeKernel hQ) ∧
      (∀ x : Bool,
        appBP.toParameterized.evalTransposeMeasure x PUnit.unit {0} = 0 ∧
        appBP.toParameterized.evalTransposeMeasure x PUnit.unit {1} = (1 / 2 : ℝ≥0∞) ∧
        appBP.toParameterized.evalTransposeMeasure x PUnit.unit {2} = (1 / 2 : ℝ≥0∞)) := by
  have hsingle : ∀ x : Bool,
      appBP.toParameterized.evalTransposeMeasure x PUnit.unit =
        (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : Fin 3) +
          (1 / 2 : ℝ≥0∞) • Measure.dirac (2 : Fin 3) ∧
      appBQ.toParameterized.evalTransposeMeasure x PUnit.unit =
        (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : Fin 3) +
          (1 / 2 : ℝ≥0∞) • Measure.dirac (2 : Fin 3) := fun x ↦ by
    refine ⟨?_, ?_⟩ <;>
    · ext B hB
      rw [ParameterizedStochasticProcess.evalTransposeMeasure_apply _ x PUnit.unit hB,
        StochasticProcess.toParameterized_apply]
      first | rw [appBP_def] | rw [appBQ_def]
      have hm_ev : MeasurableSet (MeasurableFunc.evalAt x ⁻¹' B) :=
        MeasurableFunc.measurable_evalAt x hB
      simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hm_ev,
        Measure.dirac_apply' _ hB]
      cases x <;> dsimp only [appBF12, appBF21, appBF11, appBF22] <;>
        by_cases h1 : (1 : Fin 3) ∈ B <;> by_cases h2 : (2 : Fin 3) ∈ B <;>
        simp [h1, h2, add_comm]
  refine ⟨?_, fun hP hQ ↦ ?_, fun x ↦ ?_⟩
  · ext ⟨x, u⟩ B hB
    rw [ParameterizedStochasticProcess.evalTransposeKernelOfCountable_apply,
      ParameterizedStochasticProcess.evalTransposeKernelOfCountable_apply,
      (hsingle x).1, (hsingle x).2]
  · ext p B hB
    rw [ParameterizedStochasticProcess.evalTransposeKernel_apply,
      ParameterizedStochasticProcess.evalTransposeKernel_apply,
      (hsingle p.fst).1, (hsingle p.fst).2]
  · rw [(hsingle x).1]; simp [Measure.dirac_apply' _ (measurableSet_singleton _)]

end AppendixB

end Papers.arxiv_1312_1445
