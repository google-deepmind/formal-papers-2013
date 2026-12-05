module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Topology.Sets.Opens
public import Papers.arxiv_1304_5772.AlgebraicCurvesAndContact
public import Papers.arxiv_1304_5772.OneFormsAndFoliations
public import Papers.arxiv_1304_5772.ParacomplexWeb

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Geometry.Manifold.Distribution.FlatChart

/-!
# Polar Curves, 2-Webs, and Theorem 2

Formalization of Sections 1–2 of Fernando Etayo's *Singular 2-webs and Polar Curves*
(`arXiv:1304.5772v1`):

1. **2-webs, singular 2-webs, and the polar locus**: `polarLocus`, `IsTwoWeb`,
   `IsSingularTwoWeb`, local flattening of any smooth planar 2-web to horizontal and vertical
   coordinate lines via Frobenius charts (`exists_local_diffeo_twoWeb_to_axes`), and the motivating
   punctured-plane example (`Example 1`: circles vs vertical lines).
2. **Algebraic foliations with non-algebraic leaves**: `ω = y dx - dy` is algebraic with
   exponential integral curves `{y = k exp x}` that are non-algebraic for every `k ≠ 0`
   (`expLeaf_not_algebraic`).
3. **Algebraic/rational tensor fields and Theorem 2**: characterization of the polar curve
   `{ω₁ η₂ - ω₂ η₁ = 0}` and its algebraic degree bound `max (p + s) (q + r)` (`theorem2_part1_*`),
   the unique smooth paracomplex structure `F` off the polar curve (`theorem2_part2_paracomplex`),
   rationality when `ω, η` are algebraic (`theorem2_part3_rational`), non-extendability across the
   polar curve (`remark3_no_paracomplex_on_polarLocus`), and gauge invariance up to sign
   (`remark4_gauge_invariance`, `remark4_swap_neg`).

## Main declarations

* `Papers.arxiv_1304_5772.SingularTwoWeb.polarLocus`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.IsTwoWeb`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.IsSingularTwoWeb`.
* `Papers.arxiv_1304_5772.SingularTwoWeb.exists_local_submersion_of_foliation`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.exists_local_diffeo_twoWeb_to_axes`.
* `Papers.arxiv_1304_5772.SingularTwoWeb.puncturedOrigin`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.ex1Foliation₁`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.ex1Foliation₂`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.ex1_isSingularTwoWeb`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.ex1_polarLocus_eq`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.ex1_paracomplexMatrix_eq`.
* `Papers.arxiv_1304_5772.SingularTwoWeb.expOmega₁`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.expOmega₂`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.expLeaf_integral`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.expLeaf_not_algebraic`.
* `Papers.arxiv_1304_5772.SingularTwoWeb.IsAlgebraicTensorCoeffsOn`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.IsRationalTensorCoeffsOn`.
* `Papers.arxiv_1304_5772.SingularTwoWeb.theorem2_part1_polar_locus`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.theorem2_part1_algebraic_degree`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.theorem2_part2_paracomplex`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.theorem2_part3_rational`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.remark3_no_paracomplex_on_polarLocus`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.remark4_gauge_invariance`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.remark4_swap_neg`.

## Source correspondence

* `main.tex`:
  - Section 1 (2-webs, singular 2-webs, polar curve, local flattening, Example 1);
  - Section 2 (`ω = y dx - dy` exponential leaves, algebraic/rational tensors, Theorem 2 (1)–(3),
    Remark 3, Remark 4).
-/

@[expose] public section

open Bundle Filter Module MvPolynomial Set TauCeti TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_1304_5772.SingularTwoWeb

/-! ### 1. Polar locus, regular 2-webs, and singular 2-webs -/

section WebDefs

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω} [IsManifold I (n + 1) M]

/-- The **polar locus** (tangency set) of two rank-`1` foliations `ℱ₁` and `ℱ₂` on `M`: the set
of points where their tangent distributions coincide. -/
def polarLocus (ℱ₁ ℱ₂ : Foliation I n M 1) : Set M :=
  {p : M | ℱ₁.distribution p = ℱ₂.distribution p}

/-- Definitional unfolding of `polarLocus`. -/
@[simp, grind =]
theorem mem_polarLocus_iff (ℱ₁ ℱ₂ : Foliation I n M 1) (p : M) :
    p ∈ polarLocus ℱ₁ ℱ₂ ↔ ℱ₁.distribution p = ℱ₂.distribution p :=
  Iff.rfl

/-- Two rank-`1` foliations `ℱ₁` and `ℱ₂` form a (regular) **2-web** if their tangent
distributions are complementary at every point (`T_p M = D₁(p) ⊕ D₂(p)`). -/
def IsTwoWeb (ℱ₁ ℱ₂ : Foliation I n M 1) : Prop :=
  ∀ p : M, IsCompl (ℱ₁.distribution p) (ℱ₂.distribution p)

/-- Definitional unfolding of `IsTwoWeb`. -/
theorem isTwoWeb_def (ℱ₁ ℱ₂ : Foliation I n M 1) :
    IsTwoWeb ℱ₁ ℱ₂ ↔ ∀ p : M, IsCompl (ℱ₁.distribution p) (ℱ₂.distribution p) :=
  Iff.rfl

/-- Two rank-`1` foliations form a **singular 2-web** if they are distinct foliations whose polar
locus is nonempty. -/
def IsSingularTwoWeb (ℱ₁ ℱ₂ : Foliation I n M 1) : Prop :=
  ℱ₁.distribution ≠ ℱ₂.distribution ∧ (polarLocus ℱ₁ ℱ₂).Nonempty

/-- Definitional unfolding of `IsSingularTwoWeb`. -/
theorem isSingularTwoWeb_def (ℱ₁ ℱ₂ : Foliation I n M 1) :
    IsSingularTwoWeb ℱ₁ ℱ₂ ↔ ℱ₁.distribution ≠ ℱ₂.distribution ∧ (polarLocus ℱ₁ ℱ₂).Nonempty :=
  Iff.rfl

/-- On a 2-web, the polar locus is empty (two complementary 1-dimensional subspaces cannot be
equal). -/
theorem polarLocus_eq_empty_of_isTwoWeb {ℱ₁ ℱ₂ : Foliation I n M 1} (h : IsTwoWeb ℱ₁ ℱ₂) :
    polarLocus ℱ₁ ℱ₂ = ∅ := by
  have : IsManifold I 1 M := IsManifold.of_le (n := n + 1) le_add_self
  ext p
  simp only [mem_polarLocus_iff, mem_empty_iff_false, iff_false]
  intro heq
  have hc := h p
  rw [heq] at hc
  have h1 := ℱ₂.isContMDiffDistribution.finrank_eq p
  have hbot : ℱ₂.distribution p = ⊥ := by
    simpa only [inf_idem] using hc.inf_eq_bot
  rw [hbot, finrank_bot] at h1
  omega

end WebDefs

section PlanarWebs

/-- On an open subset `U ⊆ ℝ × ℝ`, the polar locus of `foliationOfPlanarOneForm` for `(ω₁, ω₂)`
and `(η₁, η₂)` is `{p ∈ U | ω₁ p * η₂ p - ω₂ p * η₁ p = 0}`. -/
theorem mem_polarLocus_foliationOfPlanarOneForm_iff {U : Opens (ℝ × ℝ)}
    {ω₁ ω₂ η₁ η₂ : ℝ × ℝ → ℝ}
    (hω₁ : ContDiffOn ℝ ∞ ω₁ U) (hω₂ : ContDiffOn ℝ ∞ ω₂ U)
    (hωne : ∀ p ∈ U, ω₁ p ≠ 0 ∨ ω₂ p ≠ 0)
    (hη₁ : ContDiffOn ℝ ∞ η₁ U) (hη₂ : ContDiffOn ℝ ∞ η₂ U)
    (hηne : ∀ p ∈ U, η₁ p ≠ 0 ∨ η₂ p ≠ 0) (p : U) :
    p ∈ polarLocus (foliationOfPlanarOneForm U ω₁ ω₂ hω₁ hω₂ hωne)
        (foliationOfPlanarOneForm U η₁ η₂ hη₁ hη₂ hηne) ↔
      ω₁ p.1 * η₂ p.1 - ω₂ p.1 * η₁ p.1 = 0 := by
  rw [mem_polarLocus_iff, foliationOfPlanarOneForm_distribution,
    foliationOfPlanarOneForm_distribution]
  exact ker_planarOneForm_eq_iff_det_eq_zero U ω₁ ω₂ η₁ η₂ (hωne p.1 p.2) (hηne p.1 p.2)

/-- Two smooth nowhere-zero planar `1`-forms define a regular 2-web on `U` if and only if
`ω₁ η₂ - ω₂ η₁ ≠ 0` everywhere on `U`. -/
theorem isTwoWeb_foliationOfPlanarOneForm_iff {U : Opens (ℝ × ℝ)}
    {ω₁ ω₂ η₁ η₂ : ℝ × ℝ → ℝ}
    (hω₁ : ContDiffOn ℝ ∞ ω₁ U) (hω₂ : ContDiffOn ℝ ∞ ω₂ U)
    (hωne : ∀ p ∈ U, ω₁ p ≠ 0 ∨ ω₂ p ≠ 0)
    (hη₁ : ContDiffOn ℝ ∞ η₁ U) (hη₂ : ContDiffOn ℝ ∞ η₂ U)
    (hηne : ∀ p ∈ U, η₁ p ≠ 0 ∨ η₂ p ≠ 0) :
    IsTwoWeb (foliationOfPlanarOneForm U ω₁ ω₂ hω₁ hω₂ hωne)
        (foliationOfPlanarOneForm U η₁ η₂ hη₁ hη₂ hηne) ↔
      ∀ p ∈ U, ω₁ p * η₂ p - ω₂ p * η₁ p ≠ 0 := by
  rw [isTwoWeb_def]
  constructor
  · intro h p hp
    exact (isCompl_ker_planarOneForm_iff_det_ne_zero U ω₁ ω₂ η₁ η₂ (hωne p hp) (hηne p hp)).mp
      (h ⟨p, hp⟩)
  · intro h p
    exact (isCompl_ker_planarOneForm_iff_det_ne_zero U ω₁ ω₂ η₁ η₂ (hωne p.1 p.2)
      (hηne p.1 p.2)).mpr (h p.1 p.2)

private theorem exists_nonzero_functional_ker_eq_of_finrank_eq_one {W : Submodule ℝ (ℝ × ℝ)}
    (hW : finrank ℝ W = 1) :
    ∃ ℓ : (ℝ × ℝ) →L[ℝ] ℝ, ℓ ≠ 0 ∧ LinearMap.ker ℓ.toLinearMap = W := by
  obtain ⟨w, hw0, hw⟩ := finrank_eq_one_iff'.mp hW
  let w₀ : ℝ × ℝ := w.1
  have hw₀_mem : w₀ ∈ W := w.2
  have hw₀_ne : w₀ ≠ 0 := Subtype.val_injective.ne hw0
  let ℓ : (ℝ × ℝ) →L[ℝ] ℝ :=
    (-w₀.2) • ContinuousLinearMap.fst ℝ ℝ ℝ + w₀.1 • ContinuousLinearMap.snd ℝ ℝ ℝ
  refine ⟨ℓ, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (fun f : (ℝ × ℝ) →L[ℝ] ℝ ↦ f (1, 0)) h0
    have h2 := congrArg (fun f : (ℝ × ℝ) →L[ℝ] ℝ ↦ f (0, 1)) h0
    simp only [ℓ, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
      neg_eq_zero, zero_apply] at h1 h2
    exact hw₀_ne (Prod.ext h2 h1)
  · ext v
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    simp only [ℓ, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    constructor
    · intro hv
      by_cases hw1 : w₀.1 = 0
      · have hw2 : w₀.2 ≠ 0 := fun h2 ↦ hw₀_ne (Prod.ext hw1 h2)
        rw [hw1, zero_mul, add_zero] at hv
        have hv1 : v.1 = 0 := (mul_eq_zero.mp hv).resolve_left (neg_ne_zero.mpr hw2)
        have hveq : (v.2 / w₀.2) • w₀ = v := by
          ext <;> simp [hw1, hv1, div_mul_cancel₀ _ hw2]
        rw [← hveq]
        exact W.smul_mem _ hw₀_mem
      · have hveq : (v.1 / w₀.1) • w₀ = v := by
          ext
          · simp [div_mul_cancel₀ _ hw1]
          · simp only [Prod.smul_snd, smul_eq_mul]
            have hmul : w₀.1 * ((v.1 / w₀.1) * w₀.2) = w₀.1 * v.2 := by
              rw [← mul_assoc, mul_div_cancel₀ _ hw1]
              linarith
            exact mul_left_cancel₀ hw1 hmul
        rw [← hveq]
        exact W.smul_mem _ hw₀_mem
    · intro hv
      obtain ⟨c, hc⟩ := hw ⟨v, hv⟩
      have hcv : c • w₀ = v := congrArg Subtype.val hc
      rw [← hcv]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring

/-- Every smooth rank-`1` foliation on an open planar set `U ⊆ ℝ × ℝ` is locally given near any
point `p₀ ∈ U` as the kernel of the differential `dg` of a smooth submersion `g : ℝ × ℝ → ℝ`
(`fderiv ℝ g ≠ 0` on an open neighborhood `V ⊆ U`). -/
theorem exists_local_submersion_of_foliation {U : Opens (ℝ × ℝ)}
    (ℱ : Foliation 𝓘(ℝ, ℝ × ℝ) ∞ U 1) (p₀ : U) :
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧ V ⊆ U ∧ p₀.1 ∈ V ∧
      ∃ g : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ g V ∧
        (∀ q : U, q.1 ∈ V → fderiv ℝ g q.1 ≠ 0 ∧
          ∀ v : TangentSpace 𝓘(ℝ, ℝ × ℝ) q,
            v ∈ ℱ.distribution q ↔ fderiv ℝ g q.1 (openPlaneTangentEquiv q v) = 0) := by
  classical
  obtain ⟨Φ, W, hΦopen, hp₀Φ, hWdim, hΦsmooth, hΦflat, hΦinj⟩ :=
    ℱ.isInvolutiveDistribution.exists_flatChart_extend (m := (⊤ : ℕ∞)) (n := ∞) (by simp)
      (by simp) ℱ.isContMDiffDistribution (BoundarylessManifold.isInteriorPoint)
  obtain ⟨ℓ, hℓne, hℓker⟩ := exists_nonzero_functional_ker_eq_of_finrank_eq_one hWdim
  let V : Set (ℝ × ℝ) := Subtype.val '' Φ.source
  have hVopen : IsOpen V := U.isOpen.isOpenMap_subtype_val Φ.source hΦopen
  have hVU : V ⊆ U := by
    rintro _ ⟨q, _, rfl⟩
    exact q.2
  have hp₀V : p₀.1 ∈ V := ⟨p₀, hp₀Φ, rfl⟩
  let g : ℝ × ℝ → ℝ := fun z ↦ if hz : z ∈ U then ℓ (Φ ⟨z, hz⟩) else 0
  have hgΦ : ∀ q ∈ Φ.source, g q.1 = ℓ (Φ q) := fun q _ ↦ dite_eq_left q.2
  have hgsmooth : ContDiffOn ℝ ∞ g V := by
    intro z hz
    refine ContDiffAt.contDiffWithinAt ?_
    obtain ⟨q, hqΦ, rfl⟩ := hz
    have hΦat : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ Φ q :=
      (hΦsmooth q hqΦ).contMDiffAt (hΦopen.mem_nhds hqΦ)
    have hcomp : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (g ∘ (Subtype.val : U → ℝ × ℝ)) q := by
      have hev : (g ∘ (Subtype.val : U → ℝ × ℝ)) =ᶠ[𝓝 q] fun y : U ↦ ℓ (Φ y) := by
        filter_upwards [hΦopen.mem_nhds hqΦ] with y hy
        exact hgΦ y hy
      exact (ℓ.contMDiff.contMDiffAt.comp q hΦat).congr_of_eventuallyEq hev
    rw [← contMDiffAt_iff_contDiffAt]
    change ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ g q.1
    rwa [← contMDiffAt_subtype_iff]
  refine ⟨V, hVopen, hVU, hp₀V, g, hgsmooth, fun q hqV ↦ ?_⟩
  have hqΦ : q ∈ Φ.source := by
    obtain ⟨q', hq'Φ, hqq'⟩ := hqV
    exact Subtype.ext hqq'.symm ▸ hq'Φ
  have hgd : DifferentiableAt ℝ g q.1 :=
    (hgsmooth.contDiffAt (hVopen.mem_nhds hqV)).differentiableAt (by simp)
  have hΦat : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) Φ q :=
    ((hΦsmooth q hqΦ).contMDiffAt (hΦopen.mem_nhds hqΦ)).mdifferentiableAt (by simp)
  have hev : (g ∘ (Subtype.val : U → ℝ × ℝ)) =ᶠ[𝓝 q] fun y : U ↦ ℓ (Φ y) := by
    filter_upwards [hΦopen.mem_nhds hqΦ] with y hy
    exact hgΦ y hy
  have hderiv_eq (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) q) :
      fderiv ℝ g q.1 (openPlaneTangentEquiv q v) = ℓ (mvfderiv 𝓘(ℝ, ℝ × ℝ) Φ q v) := by
    have h1 : fderiv ℝ g q.1 (openPlaneTangentEquiv q v) =
        mvfderiv 𝓘(ℝ, ℝ × ℝ) (g ∘ (Subtype.val : U → ℝ × ℝ)) q v := by
      rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt hgd
        (contMDiff_subtype_val.mdifferentiableAt one_ne_zero)]
      congr 1
      rw [mvfderiv, ContinuousLinearMap.comp_apply, TauCeti.Manifold.mfderiv_subtype_val]
      rfl
    have h2 : mvfderiv 𝓘(ℝ, ℝ × ℝ) (fun y : U ↦ ℓ (Φ y)) q v =
        ℓ (mvfderiv 𝓘(ℝ, ℝ × ℝ) Φ q v) :=
      ℓ.mvfderiv_comp_apply hΦat v
    rw [h1, hev.mvfderiv_eq, h2]
  have hinj : Function.Injective (mvfderiv 𝓘(ℝ, ℝ × ℝ) Φ q) :=
    TauCeti.injective_mvfderiv_iff.mpr (hΦinj q hqΦ)
  have hinjL : Function.Injective
      ((mvfderiv 𝓘(ℝ, ℝ × ℝ) Φ q).comp (openPlaneTangentEquiv q).symm.toContinuousLinearMap) :=
    hinj.comp (openPlaneTangentEquiv q).symm.injective
  have hsurjL : Function.Surjective
      ((mvfderiv 𝓘(ℝ, ℝ × ℝ) Φ q).comp (openPlaneTangentEquiv q).symm.toContinuousLinearMap) :=
    LinearMap.surjective_of_injective hinjL
  have hsurj : Function.Surjective (mvfderiv 𝓘(ℝ, ℝ × ℝ) Φ q) := by
    intro u
    obtain ⟨w, hw⟩ := hsurjL u
    exact ⟨(openPlaneTangentEquiv q).symm w, hw⟩
  refine ⟨?_, fun v ↦ ?_⟩
  · intro hg0
    apply hℓne
    apply ContinuousLinearMap.ext
    intro u
    obtain ⟨v₀, hv₀⟩ := hsurj u
    have hv : ℓ (mvfderiv 𝓘(ℝ, ℝ × ℝ) Φ q v₀) = 0 := by
      rw [← hderiv_eq v₀, hg0, zero_apply]
    change ℓ u = (0 : (ℝ × ℝ) →L[ℝ] ℝ) u
    rw [← hv₀, hv, zero_apply]
  · rw [hderiv_eq v]
    have hmap : (ℱ.distribution q).map (mvfderiv 𝓘(ℝ, ℝ × ℝ) Φ q).toLinearMap = W := by
      rw [Submodule.map_mvfderiv_eq_map_mfderiv]
      exact hΦflat q hqΦ
    constructor
    · intro hv
      have hmem : mvfderiv 𝓘(ℝ, ℝ × ℝ) Φ q v ∈ W := hmap ▸ Submodule.mem_map_of_mem hv
      rwa [← hℓker, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hmem
    · intro hv
      have hmem : mvfderiv 𝓘(ℝ, ℝ × ℝ) Φ q v ∈
          (ℱ.distribution q).map (mvfderiv 𝓘(ℝ, ℝ × ℝ) Φ q).toLinearMap := by
        rw [hmap, ← hℓker, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
        exact hv
      obtain ⟨v', hv', hv'eq⟩ := Submodule.mem_map.mp hmem
      have heqv : v' = v := hinj hv'eq
      exact heqv ▸ hv'

/-- **Local flattening of a planar 2-web**: any smooth 2-web `(ℱ₁, ℱ₂)` on an open planar set
`U ⊆ ℝ × ℝ` is locally diffeomorphic around every `p₀ ∈ U` to the standard web of horizontal and
vertical coordinate lines (`dΨ` maps `ℱ₁` onto `ℝ × {0}` and `ℱ₂` onto `{0} × ℝ`). -/
theorem exists_local_diffeo_twoWeb_to_axes {U : Opens (ℝ × ℝ)}
    {ℱ₁ ℱ₂ : Foliation 𝓘(ℝ, ℝ × ℝ) ∞ U 1} (hweb : IsTwoWeb ℱ₁ ℱ₂) (p₀ : U) :
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧ V ⊆ U ∧ p₀.1 ∈ V ∧
      ∃ Ψ : ℝ × ℝ → ℝ × ℝ, ContDiffOn ℝ ∞ Ψ V ∧
        (fderiv ℝ Ψ p₀.1).IsInvertible ∧
        ∀ q : U, q.1 ∈ V →
          (∀ v : TangentSpace 𝓘(ℝ, ℝ × ℝ) q,
            v ∈ ℱ₁.distribution q ↔ (fderiv ℝ Ψ q.1 (openPlaneTangentEquiv q v)).2 = 0) ∧
          (∀ v : TangentSpace 𝓘(ℝ, ℝ × ℝ) q,
            v ∈ ℱ₂.distribution q ↔ (fderiv ℝ Ψ q.1 (openPlaneTangentEquiv q v)).1 = 0) := by
  obtain ⟨V₁, hV₁, hV₁U, hp₀1, g₂, hg₂s, hg₂⟩ := exists_local_submersion_of_foliation ℱ₁ p₀
  obtain ⟨V₂, hV₂, hV₂U, hp₀2, g₁, hg₁s, hg₁⟩ := exists_local_submersion_of_foliation ℱ₂ p₀
  let V := V₁ ∩ V₂
  have hVopen : IsOpen V := hV₁.inter hV₂
  have hVU : V ⊆ U := Set.inter_subset_left.trans hV₁U
  have hp₀V : p₀.1 ∈ V := ⟨hp₀1, hp₀2⟩
  let Ψ : ℝ × ℝ → ℝ × ℝ := fun z ↦ (g₁ z, g₂ z)
  have hΨsmooth : ContDiffOn ℝ ∞ Ψ V := (hg₁s.mono Set.inter_subset_right).prodMk
    (hg₂s.mono Set.inter_subset_left)
  have hderiv_split (q : U) (hq : q.1 ∈ V) (u : ℝ × ℝ) :
      fderiv ℝ Ψ q.1 u = (fderiv ℝ g₁ q.1 u, fderiv ℝ g₂ q.1 u) := by
    have hd1 : HasFDerivAt g₁ (fderiv ℝ g₁ q.1) q.1 :=
      ((hg₁s.mono Set.inter_subset_right).contDiffAt (hVopen.mem_nhds hq)).differentiableAt
        (by simp) |>.hasFDerivAt
    have hd2 : HasFDerivAt g₂ (fderiv ℝ g₂ q.1) q.1 :=
      ((hg₂s.mono Set.inter_subset_left).contDiffAt (hVopen.mem_nhds hq)).differentiableAt
        (by simp) |>.hasFDerivAt
    rw [(hd1.prodMk hd2).fderiv]
    rfl
  have hinv : (fderiv ℝ Ψ p₀.1).IsInvertible := by
    have hinj : Function.Injective (fderiv ℝ Ψ p₀.1) := by
      change Function.Injective (fderiv ℝ Ψ p₀.1).toLinearMap
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro u hu
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hderiv_split p₀ hp₀V u] at hu
      have hu1 : fderiv ℝ g₁ p₀.1 u = 0 := congrArg Prod.fst hu
      have hu2 : fderiv ℝ g₂ p₀.1 u = 0 := congrArg Prod.snd hu
      let v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p₀ := (openPlaneTangentEquiv p₀).symm u
      have hv1 : v ∈ ℱ₂.distribution p₀ := by
        rw [(hg₁ p₀ hp₀2).2 v, ContinuousLinearEquiv.apply_symm_apply]
        exact hu1
      have hv2 : v ∈ ℱ₁.distribution p₀ := by
        rw [(hg₂ p₀ hp₀1).2 v, ContinuousLinearEquiv.apply_symm_apply]
        exact hu2
      have hvbot : v ∈ ℱ₁.distribution p₀ ⊓ ℱ₂.distribution p₀ := ⟨hv2, hv1⟩
      rw [(hweb p₀).inf_eq_bot, Submodule.mem_bot] at hvbot
      have h0 : openPlaneTangentEquiv p₀ v = 0 := by
        rw [hvbot, map_zero]
      simpa only [v, ContinuousLinearEquiv.apply_symm_apply] using h0
    have hbij : Function.Bijective (fderiv ℝ Ψ p₀.1) :=
      ⟨hinj, LinearMap.surjective_of_injective hinj⟩
    exact ContinuousLinearMap.isInvertible_iff_bijective.mpr hbij
  refine ⟨V, hVopen, hVU, hp₀V, Ψ, hΨsmooth, hinv, fun q hq ↦ ⟨fun v ↦ ?_, fun v ↦ ?_⟩⟩
  · rw [(hg₂ q hq.1).2 v, hderiv_split q hq]
  · rw [(hg₁ q hq.2).2 v, hderiv_split q hq]

end PlanarWebs

/-! ### 2. Example 1: punctured plane with concentric circles and vertical lines -/

section Example1

/-- The punctured plane `ℝ² \ {(0, 0)}` as an open subset of `ℝ × ℝ`. -/
def puncturedOrigin : Opens (ℝ × ℝ) where
  carrier := {((0 : ℝ), (0 : ℝ))}ᶜ
  is_open' := isClosed_singleton.isOpen_compl

@[simp, grind =]
theorem mem_puncturedOrigin_iff (p : ℝ × ℝ) : p ∈ puncturedOrigin ↔ p ≠ (0, 0) :=
  Iff.rfl

/-- First coefficient of the circular `1`-form `ω = x dx + y dy` on `ℝ² \ {(0, 0)}`. -/
def ex1Omega₁ (p : ℝ × ℝ) : ℝ := p.1

/-- Second coefficient of the circular `1`-form `ω = x dx + y dy` on `ℝ² \ {(0, 0)}`. -/
def ex1Omega₂ (p : ℝ × ℝ) : ℝ := p.2

/-- First coefficient of the vertical-foliation `1`-form `η = dx`. -/
def ex1Eta₁ (_ : ℝ × ℝ) : ℝ := 1

/-- Second coefficient of the vertical-foliation `1`-form `η = dx`. -/
def ex1Eta₂ (_ : ℝ × ℝ) : ℝ := 0

/-- Smoothness and nonvanishing of `ω = x dx + y dy` on `puncturedOrigin`. -/
theorem ex1Omega_ne_zero : ∀ p ∈ puncturedOrigin, ex1Omega₁ p ≠ 0 ∨ ex1Omega₂ p ≠ 0 := by
  intro p hp
  by_contra! hboth
  exact hp (Prod.ext hboth.1 hboth.2)

/-- Foliation `ℱ₁` of concentric circles centered at `(0, 0)` on `puncturedOrigin`. -/
def ex1Foliation₁ : Foliation 𝓘(ℝ, ℝ × ℝ) ∞ puncturedOrigin 1 :=
  foliationOfPlanarOneForm puncturedOrigin ex1Omega₁ ex1Omega₂
    (contDiff_fst.contDiffOn : ContDiffOn ℝ ∞ ex1Omega₁ puncturedOrigin)
    (contDiff_snd.contDiffOn : ContDiffOn ℝ ∞ ex1Omega₂ puncturedOrigin) ex1Omega_ne_zero

/-- Foliation `ℱ₂` of vertical lines on `puncturedOrigin`. -/
def ex1Foliation₂ : Foliation 𝓘(ℝ, ℝ × ℝ) ∞ puncturedOrigin 1 :=
  foliationOfPlanarOneForm puncturedOrigin ex1Eta₁ ex1Eta₂
    (contDiffOn_const : ContDiffOn ℝ ∞ ex1Eta₁ puncturedOrigin)
    (contDiffOn_const : ContDiffOn ℝ ∞ ex1Eta₂ puncturedOrigin)
    (fun _ _ ↦ Or.inl one_ne_zero)

/-- Distribution of `ex1Foliation₁` equals `ker (x dx + y dy)`. -/
@[simp]
theorem ex1Foliation₁_distribution :
    ex1Foliation₁.distribution =
      RoughForm.ker (planarOneForm puncturedOrigin ex1Omega₁ ex1Omega₂) :=
  rfl

/-- Distribution of `ex1Foliation₂` equals `ker (dx)`. -/
@[simp]
theorem ex1Foliation₂_distribution :
    ex1Foliation₂.distribution = RoughForm.ker (planarOneForm puncturedOrigin ex1Eta₁ ex1Eta₂) :=
  rfl

/-- For `ω = x dx + y dy` and `η = dx` on `puncturedOrigin`, `ω ∧ η = -y dx ∧ dy`. -/
theorem ex1_wedge_eq (p : puncturedOrigin) :
    RoughForm.wedge (planarOneForm puncturedOrigin ex1Omega₁ ex1Omega₂)
        (planarOneForm puncturedOrigin ex1Eta₁ ex1Eta₂) p =
      (-p.1.2) • RoughForm.wedge (planarDx puncturedOrigin).1 (planarDy puncturedOrigin).1 p := by
  rw [planarOneForm_wedge_eq]
  simp [ex1Omega₁, ex1Omega₂, ex1Eta₁, ex1Eta₂]

/-- For concentric circles and vertical lines on `puncturedOrigin`, the polar locus is
`{ (x, y) ∈ puncturedOrigin | y = 0 }`. -/
@[simp]
theorem ex1_polarLocus_eq :
    polarLocus ex1Foliation₁ ex1Foliation₂ = {p : puncturedOrigin | p.1.2 = 0} := by
  ext p
  rw [mem_polarLocus_iff, ex1Foliation₁_distribution, ex1Foliation₂_distribution,
    ker_planarOneForm_eq_iff_det_eq_zero puncturedOrigin ex1Omega₁ ex1Omega₂ ex1Eta₁ ex1Eta₂
      (ex1Omega_ne_zero p.1 p.2) (Or.inl one_ne_zero)]
  simp [ex1Omega₁, ex1Omega₂, ex1Eta₁, ex1Eta₂]

/-- `ex1Foliation₁` and `ex1Foliation₂` form a genuine singular 2-web on `puncturedOrigin`. -/
theorem ex1_isSingularTwoWeb : IsSingularTwoWeb ex1Foliation₁ ex1Foliation₂ := by
  rw [isSingularTwoWeb_def]
  refine ⟨?_, ?_⟩
  · intro heq
    have hp01 : (0, 1) ∈ puncturedOrigin := by simp
    have hmem : (⟨(0, 1), hp01⟩ : puncturedOrigin) ∈
        polarLocus ex1Foliation₁ ex1Foliation₂ := by
      rw [mem_polarLocus_iff]
      exact congrFun heq ⟨(0, 1), hp01⟩
    rw [ex1_polarLocus_eq] at hmem
    norm_num at hmem
  · have hp10 : (1, 0) ∈ puncturedOrigin := by simp
    refine ⟨⟨(1, 0), hp10⟩, ?_⟩
    rw [ex1_polarLocus_eq]
    simp

/-- Every circle `t ↦ (r cos t, r sin t)` (`r > 0`) is an integral curve of `ℱ₁`
(`ω = x dx + y dy`). -/
theorem ex1_circle_integral (r t : ℝ) :
    let γ : ℝ → ℝ × ℝ := fun u ↦ (r * Real.cos u, r * Real.sin u)
    ex1Omega₁ (γ t) * (deriv γ t).1 + ex1Omega₂ (γ t) * (deriv γ t).2 = 0 := by
  intro γ
  have hd : HasDerivAt γ (-r * Real.sin t, r * Real.cos t) t := by
    have h1 : HasDerivAt (fun u ↦ r * Real.cos u) (-r * Real.sin t) t := by
      simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos t).const_mul r
    have h2 : HasDerivAt (fun u ↦ r * Real.sin u) (r * Real.cos t) t :=
      (Real.hasDerivAt_sin t).const_mul r
    exact h1.prodMk h2
  rw [hd.deriv]
  simp only [γ, ex1Omega₁, ex1Omega₂]
  ring

/-- Every vertical line `t ↦ (c, t)` is an integral curve of `ℱ₂` (`η = dx`). -/
theorem ex1_vertical_integral (c t : ℝ) :
    let γ : ℝ → ℝ × ℝ := fun u ↦ (c, u)
    ex1Eta₁ (γ t) * (deriv γ t).1 + ex1Eta₂ (γ t) * (deriv γ t).2 = 0 := by
  intro γ
  have hd : HasDerivAt γ (0, 1) t := (hasDerivAt_const t c).prodMk (hasDerivAt_id t)
  rw [hd.deriv]
  simp [ex1Eta₁, ex1Eta₂]

/-- Whenever `y ≠ 0`, the paracomplex matrix for `ω = x dx + y dy` and `η = dx` equals
`[[1, 0], [-2x / y, -1]]`. -/
theorem ex1_paracomplexMatrix_eq {x y : ℝ} (hy : y ≠ 0) :
    webParacomplexMatrix ex1Omega₁ ex1Omega₂ ex1Eta₁ ex1Eta₂ (x, y) =
      planarTensorMatrix 1 0 (-(2 * x) / y) (-1) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [webParacomplexMatrix_apply, planarTensorMatrix_apply]
  simp only [ex1Omega₁, ex1Omega₂, ex1Eta₁, ex1Eta₂]
  apply Prod.ext <;> field_simp [hy] <;> ring

/-- At every point `(x, 0)` (`x ≠ 0`) on the polar axis `{y = 0} \ {(0, 0)}`, no linear
involution acts as `+1` on `ker ω` and `-1` on `ker η`. -/
theorem ex1_no_paracomplex_on_axis {x : ℝ} (hx : x ≠ 0) :
    let p : puncturedOrigin := ⟨(x, 0), by simp [hx]⟩
    ¬ ∃ T : TangentSpace 𝓘(ℝ, ℝ × ℝ) p →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ) p,
        (∀ u ∈ ex1Foliation₁.distribution p, T u = u) ∧
        (∀ u ∈ ex1Foliation₂.distribution p, T u = -u) := by
  intro p
  let v := (openPlaneTangentEquiv p).symm (0, 1)
  have hv0 : v ≠ 0 := by
    intro h
    have h0 := congrArg (openPlaneTangentEquiv p) h
    simp [v] at h0
  have hv1 : v ∈ ex1Foliation₁.distribution p := by
    rw [ex1Foliation₁_distribution, mem_ker_planarOneForm_iff]
    simp [v, p, ex1Omega₁, ex1Omega₂]
  have hv2 : v ∈ ex1Foliation₂.distribution p := by
    rw [ex1Foliation₂_distribution, mem_ker_planarOneForm_iff]
    simp [v, ex1Eta₁, ex1Eta₂]
  exact no_paracomplex_of_non_disjoint hv0 hv1 hv2

end Example1

/-! ### 3. Section 2: Algebraic foliations with non-algebraic exponential leaves -/

section ExponentialFoliation

/-- First coefficient of `ω = y dx - dy`. -/
def expOmega₁ (p : ℝ × ℝ) : ℝ := p.2

/-- Second coefficient of `ω = y dx - dy`. -/
def expOmega₂ (_ : ℝ × ℝ) : ℝ := -1

/-- Both coefficients of `ω = y dx - dy` are algebraic on all of `ℝ × ℝ`. -/
theorem expOmega_isAlgebraic :
    IsAlgebraicOn expOmega₁ Set.univ ∧ IsAlgebraicOn expOmega₂ Set.univ :=
  ⟨⟨X 1, fun z _ ↦ by simp [expOmega₁]⟩, ⟨-1, fun z _ ↦ by simp [expOmega₂]⟩⟩

/-- The smooth foliation on all of `ℝ × ℝ` defined by `ω = y dx - dy`. -/
def expFoliation : Foliation 𝓘(ℝ, ℝ × ℝ) ∞ (⊤ : Opens (ℝ × ℝ)) 1 :=
  foliationOfPlanarOneForm ⊤ expOmega₁ expOmega₂
    (contDiff_snd.contDiffOn : ContDiffOn ℝ ∞ expOmega₁ ⊤)
    (contDiffOn_const : ContDiffOn ℝ ∞ expOmega₂ ⊤)
    (fun _ _ ↦ Or.inr (by simp [expOmega₂]))

/-- Every exponential curve `C_k = {(t, k exp t)}` is an integral curve of `ω = y dx - dy`. -/
theorem expLeaf_integral (k t : ℝ) :
    let γ : ℝ → ℝ × ℝ := fun u ↦ (u, k * Real.exp u)
    expOmega₁ (γ t) * (deriv γ t).1 + expOmega₂ (γ t) * (deriv γ t).2 = 0 := by
  intro γ
  have hd : HasDerivAt γ (1, k * Real.exp t) t :=
    (hasDerivAt_id t).prodMk ((Real.hasDerivAt_exp t).const_mul k)
  rw [hd.deriv]
  simp only [γ, expOmega₁, expOmega₂]
  ring

private theorem tendsto_sum_zero_of_forall {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun x : ℝ ↦ ∑ i ∈ s, f i x) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hi0 : Tendsto (f i) atTop (𝓝 0) := hf i (Finset.mem_insert_self i s)
    have hs0 : Tendsto (fun x : ℝ ↦ ∑ j ∈ s, f j x) atTop (𝓝 0) :=
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hadd : Tendsto (fun x : ℝ ↦ f i x + ∑ j ∈ s, f j x) atTop (𝓝 (0 + 0)) := hi0.add hs0
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards with x
    exact (Finset.sum_insert (f := fun j ↦ f j x) hi).symm

/-- For every `k ≠ 0`, the exponential curve `y = k exp x` is **not** contained in the zero locus
of any nonzero polynomial `P : MvPolynomial (Fin 2) ℝ`. -/
theorem expLeaf_not_algebraic {k : ℝ} (hk : k ≠ 0) :
    ¬ ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ ∀ x : ℝ, evalPlane P (x, k * Real.exp x) = 0 := by
  rintro ⟨P, hP, hvan⟩
  have hsupp : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
  let W : ℕ := P.totalDegree + 1
  let wt : (Fin 2 →₀ ℕ) → ℕ := fun m ↦ m 1 * W + m 0
  obtain ⟨m₀, hm₀, hm₀max⟩ := Finset.exists_max_image P.support wt hsupp
  have hc₀ : P.coeff m₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₀
  have hdom_ne : P.coeff m₀ * k ^ (m₀ 1) ≠ 0 := mul_ne_zero hc₀ (pow_ne_zero _ hk)
  have heval (x : ℝ) :
      evalPlane P (x, k * Real.exp x) =
        ∑ m ∈ P.support, P.coeff m * (x ^ (m 0) * (k * Real.exp x) ^ (m 1)) := by
    rw [evalPlane_def, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Fin.prod_univ_two]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  let term (m : Fin 2 →₀ ℕ) (x : ℝ) : ℝ :=
    (P.coeff m * k ^ (m 1)) * (x ^ (m 0) * (Real.exp x) ^ (m 1)) /
      (x ^ (m₀ 0) * (Real.exp x) ^ (m₀ 1))
  have hterm_self : ∀ᶠ x in atTop, term m₀ x = P.coeff m₀ * k ^ (m₀ 1) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hden : x ^ (m₀ 0) * (Real.exp x) ^ (m₀ 1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hx.ne') (pow_ne_zero _ (Real.exp_pos x).ne')
    simp only [term]
    field_simp [hden]
  have hterm_zero : ∀ m ∈ P.support.erase m₀, Tendsto (term m) atTop (𝓝 0) := by
    intro m hm
    have hm_ne : m ≠ m₀ := (Finset.mem_erase.mp hm).1
    have hm_mem : m ∈ P.support := (Finset.mem_erase.mp hm).2
    have hm_deg : m 0 + m 1 ≤ P.totalDegree := by
      have h1 := MvPolynomial.le_totalDegree hm_mem
      simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using h1
    have hm0_deg : m₀ 0 + m₀ 1 ≤ P.totalDegree := by
      have h1 := MvPolynomial.le_totalDegree hm₀
      simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using h1
    have hwt : wt m ≤ wt m₀ := hm₀max m hm_mem
    have hm1_le : m 1 ≤ m₀ 1 := by
      by_contra! hgt
      have h1 : m₀ 1 + 1 ≤ m 1 := hgt
      have hbad : wt m₀ < wt m := by
        dsimp only [wt, W]
        nlinarith
      exact absurd hwt (not_le_of_gt hbad)
    rcases eq_or_lt_of_le hm1_le with hm1_eq | hm1_lt
    · have hm0_lt : m 0 < m₀ 0 := by
        by_contra! hge
        rcases eq_or_lt_of_le hge with hm0_eq | hm0_gt
        · apply hm_ne
          ext i
          fin_cases i
          · exact hm0_eq.symm
          · exact hm1_eq
        · have hbad : wt m₀ < wt m := by
            dsimp only [wt]
            rw [hm1_eq]
            omega
          exact absurd hwt (not_le_of_gt hbad)
      have hsub_pos : 0 < m₀ 0 - m 0 := Nat.sub_pos_of_lt hm0_lt
      have hlim : Tendsto (fun x : ℝ ↦ (P.coeff m * k ^ (m 1)) / x ^ (m₀ 0 - m 0))
          atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop hsub_pos.ne')
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hx0 : x ≠ 0 := hx.ne'
      have hexp0 : (Real.exp x) ^ (m₀ 1) ≠ 0 := pow_ne_zero _ (Real.exp_pos x).ne'
      have hpow : x ^ (m₀ 0) = x ^ (m 0) * x ^ (m₀ 0 - m 0) := by
        rw [← pow_add, Nat.add_sub_cancel' hm0_lt.le]
      simp only [term, hm1_eq, hpow]
      field_simp [hx0, pow_ne_zero _ hx0, hexp0]
    · have hgap : 0 < m₀ 1 - m 1 := Nat.sub_pos_of_lt hm1_lt
      let C : ℝ := |P.coeff m * k ^ (m 1)|
      have hlim_exp : Tendsto (fun x : ℝ ↦ C * (x ^ (m 0) / Real.exp x)) atTop (𝓝 0) := by
        have hinv : Tendsto (fun x : ℝ ↦ x ^ (m 0) / Real.exp x) atTop (𝓝 0) := by
          simpa only [Function.comp_def, inv_div] using
            tendsto_inv_atTop_zero.comp (Real.tendsto_exp_div_pow_atTop (m 0))
        simpa only [mul_zero] using hinv.const_mul C
      have habs_ev : ∀ᶠ x in atTop, |term m x| ≤ C * (x ^ (m 0) / Real.exp x) := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
        have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
        have hexp1 : 1 ≤ Real.exp x := Real.one_le_exp (le_trans zero_le_one hx1)
        have hxp1 : 1 ≤ x ^ (m₀ 0) := one_le_pow₀ hx1
        have hexp_gap : Real.exp x ≤ (Real.exp x) ^ (m₀ 1 - m 1) :=
          le_self_pow₀ hexp1 hgap.ne'
        have hgap_mul : (Real.exp x) ^ (m₀ 1) =
            (Real.exp x) ^ (m 1) * (Real.exp x) ^ (m₀ 1 - m 1) := by
          rw [← pow_add, Nat.add_sub_cancel' hm1_lt.le]
        have hden : x ^ (m₀ 0) * (Real.exp x) ^ (m₀ 1) ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ hxpos.ne') (pow_ne_zero _ (Real.exp_pos x).ne')
        have hrew : term m x =
            (P.coeff m * k ^ (m 1)) *
              (x ^ (m 0) / (x ^ (m₀ 0) * (Real.exp x) ^ (m₀ 1 - m 1))) := by
          simp only [term, hgap_mul]
          field_simp [hden, pow_ne_zero _ (Real.exp_pos x).ne']
        rw [hrew, abs_mul, abs_div, abs_of_nonneg (pow_nonneg hxpos.le _),
          abs_of_nonneg (mul_nonneg (pow_nonneg hxpos.le _) (pow_nonneg (Real.exp_pos x).le _))]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine div_le_div_of_nonneg_left (pow_nonneg hxpos.le _) (Real.exp_pos x) ?_
        simpa only [one_mul] using
          mul_le_mul hxp1 hexp_gap (Real.exp_pos x).le (pow_nonneg hxpos.le _)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hlim_exp.neg) hlim_exp
        (habs_ev.mono fun x hx ↦ (abs_le.mp hx).1)
        (habs_ev.mono fun x hx ↦ (abs_le.mp hx).2)
  have hsum_zero : Tendsto (fun x : ℝ ↦ ∑ m ∈ P.support.erase m₀, term m x) atTop (𝓝 0) :=
    tendsto_sum_zero_of_forall (P.support.erase m₀) hterm_zero
  have hterm₀_lim : Tendsto (term m₀) atTop (𝓝 (P.coeff m₀ * k ^ (m₀ 1))) :=
    tendsto_const_nhds.congr' (hterm_self.mono fun _ h ↦ h.symm)
  have htot_lim : Tendsto (fun x : ℝ ↦ ∑ m ∈ P.support, term m x) atTop
      (𝓝 (P.coeff m₀ * k ^ (m₀ 1))) := by
    have hadd : Tendsto (fun x : ℝ ↦ term m₀ x + ∑ m ∈ P.support.erase m₀, term m x) atTop
        (𝓝 (P.coeff m₀ * k ^ (m₀ 1) + 0)) := hterm₀_lim.add hsum_zero
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards with x
    exact Finset.add_sum_erase P.support (fun m ↦ term m x) hm₀
  have htot_zero : Tendsto (fun x : ℝ ↦ ∑ m ∈ P.support, term m x) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _hx
    have h0 := hvan x
    rw [heval x] at h0
    have hdiv := congrArg (fun r : ℝ ↦ r / (x ^ (m₀ 0) * (Real.exp x) ^ (m₀ 1))) h0
    rw [zero_div, Finset.sum_div] at hdiv
    refine hdiv.symm.trans ?_
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [term, mul_pow]
    ring
  exact hdom_ne (tendsto_nhds_unique htot_lim htot_zero)

end ExponentialFoliation

/-! ### 4. Algebraic/rational tensors, Theorem 2, and Remarks 3–4 -/

section Theorem2

/-- A coordinate `(1, 1)`-tensor field `planarTensorMatrix a b c d` is **algebraic** on `s` if all
four coefficient functions `a, b, c, d` are polynomial on `s`. -/
def IsAlgebraicTensorCoeffsOn (a b c d : ℝ × ℝ → ℝ) (s : Set (ℝ × ℝ)) : Prop :=
  IsAlgebraicOn a s ∧ IsAlgebraicOn b s ∧ IsAlgebraicOn c s ∧ IsAlgebraicOn d s

/-- A coordinate `(1, 1)`-tensor field `planarTensorMatrix a b c d` is **rational** on `s` if all
four coefficient functions `a, b, c, d` are rational on `s`. -/
def IsRationalTensorCoeffsOn (a b c d : ℝ × ℝ → ℝ) (s : Set (ℝ × ℝ)) : Prop :=
  IsRationalOn a s ∧ IsRationalOn b s ∧ IsRationalOn c s ∧ IsRationalOn d s

/-- Every algebraic `(1, 1)`-tensor field on `s` is rational on `s`. -/
theorem IsAlgebraicTensorCoeffsOn.isRationalTensorCoeffsOn {a b c d : ℝ × ℝ → ℝ}
    {s : Set (ℝ × ℝ)} (h : IsAlgebraicTensorCoeffsOn a b c d s) :
    IsRationalTensorCoeffsOn a b c d s :=
  ⟨h.1.isRationalOn, h.2.1.isRationalOn, h.2.2.1.isRationalOn, h.2.2.2.isRationalOn⟩

/-- **Polar curve characterization via wedge product and determinant**: for two smooth
nowhere-zero `1`-forms `ω = ω₁ dx + ω₂ dy` and `η = η₁ dx + η₂ dy` on `U`, a point `p ∈ U` lies
on their polar locus if and only if `ω₁ p * η₂ p - ω₂ p * η₁ p = 0`, equivalently
`(ω ∧ η) p = 0`. -/
theorem theorem2_part1_polar_locus {U : Opens (ℝ × ℝ)} {ω₁ ω₂ η₁ η₂ : ℝ × ℝ → ℝ}
    (hω₁ : ContDiffOn ℝ ∞ ω₁ U) (hω₂ : ContDiffOn ℝ ∞ ω₂ U)
    (hωne : ∀ p ∈ U, ω₁ p ≠ 0 ∨ ω₂ p ≠ 0)
    (hη₁ : ContDiffOn ℝ ∞ η₁ U) (hη₂ : ContDiffOn ℝ ∞ η₂ U)
    (hηne : ∀ p ∈ U, η₁ p ≠ 0 ∨ η₂ p ≠ 0) (p : U) :
    (p ∈ polarLocus (foliationOfPlanarOneForm U ω₁ ω₂ hω₁ hω₂ hωne)
        (foliationOfPlanarOneForm U η₁ η₂ hη₁ hη₂ hηne) ↔
      ω₁ p.1 * η₂ p.1 - ω₂ p.1 * η₁ p.1 = 0) ∧
    (RoughForm.wedge (planarOneForm U ω₁ ω₂) (planarOneForm U η₁ η₂) p = 0 ↔
      ω₁ p.1 * η₂ p.1 - ω₂ p.1 * η₁ p.1 = 0) := by
  refine ⟨mem_polarLocus_foliationOfPlanarOneForm_iff hω₁ hω₂ hωne hη₁ hη₂ hηne p, ?_⟩
  rw [planarOneForm_wedge_eq]
  constructor
  · intro hw
    have hw' := congrArg
      (fun A : TangentSpace 𝓘(ℝ, ℝ × ℝ) p [⋀^Fin 2]→L[ℝ] ℝ ↦
        A ![(openPlaneTangentEquiv p).symm (1, 0), (openPlaneTangentEquiv p).symm (0, 1)]) hw
    simp only [ContinuousAlternatingMap.smul_apply, planarDx_wedge_planarDy_apply,
      ContinuousLinearEquiv.apply_symm_apply, mul_one, mul_zero, sub_zero, smul_eq_mul,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at hw'
    exact hw'
  · intro h0
    simp only [h0, zero_smul]

/-- **Algebraic degree bound for the polar curve**: if `ω₁, ω₂, η₁, η₂` are polynomials of total
degrees `≤ p, q, r, s`, then the polar polynomial `P₁ * Q₂ - P₂ * Q₁` defines the polar locus and
has total degree at most `max (p + s) (q + r)`. -/
theorem theorem2_part1_algebraic_degree (P₁ P₂ Q₁ Q₂ : MvPolynomial (Fin 2) ℝ)
    {p q r s : ℕ} (hp : P₁.totalDegree ≤ p) (hq : P₂.totalDegree ≤ q)
    (hr : Q₁.totalDegree ≤ r) (hs : Q₂.totalDegree ≤ s) :
    (P₁ * Q₂ - P₂ * Q₁).totalDegree ≤ max (p + s) (q + r) ∧
      ∀ z : ℝ × ℝ,
        evalPlane (P₁ * Q₂ - P₂ * Q₁) z =
          evalPlane P₁ z * evalPlane Q₂ z - evalPlane P₂ z * evalPlane Q₁ z := by
  refine ⟨?_, fun z ↦ by simp⟩
  refine (MvPolynomial.totalDegree_sub _ _).trans ?_
  exact max_le_max ((MvPolynomial.totalDegree_mul _ _).trans (add_le_add hp hs))
    ((MvPolynomial.totalDegree_mul _ _).trans (add_le_add hq hr))

/-- The open complement of the polar curve `{p ∈ U | ω₁ p * η₂ p - ω₂ p * η₁ p ≠ 0}` for two
smooth `1`-forms on `U`. -/
def nonPolarOpen (U : Opens (ℝ × ℝ)) (ω₁ ω₂ η₁ η₂ : ℝ × ℝ → ℝ)
    (hω₁ : ContDiffOn ℝ ∞ ω₁ U) (hω₂ : ContDiffOn ℝ ∞ ω₂ U)
    (hη₁ : ContDiffOn ℝ ∞ η₁ U) (hη₂ : ContDiffOn ℝ ∞ η₂ U) : Opens (ℝ × ℝ) where
  carrier := {p ∈ (U : Set (ℝ × ℝ)) | ω₁ p * η₂ p - ω₂ p * η₁ p ≠ 0}
  is_open' := by
    have hcont : ContinuousOn (fun p ↦ ω₁ p * η₂ p - ω₂ p * η₁ p) U :=
      ((hω₁.continuousOn.mul hη₂.continuousOn).sub (hω₂.continuousOn.mul hη₁.continuousOn))
    exact hcont.isOpen_inter_preimage U.isOpen isOpen_ne

@[simp, grind =]
theorem mem_nonPolarOpen_iff (U : Opens (ℝ × ℝ)) (ω₁ ω₂ η₁ η₂ : ℝ × ℝ → ℝ)
    (hω₁ : ContDiffOn ℝ ∞ ω₁ U) (hω₂ : ContDiffOn ℝ ∞ ω₂ U)
    (hη₁ : ContDiffOn ℝ ∞ η₁ U) (hη₂ : ContDiffOn ℝ ∞ η₂ U) (p : ℝ × ℝ) :
    p ∈ nonPolarOpen U ω₁ ω₂ η₁ η₂ hω₁ hω₂ hη₁ hη₂ ↔
      p ∈ U ∧ ω₁ p * η₂ p - ω₂ p * η₁ p ≠ 0 :=
  Iff.rfl

/-- **Existence and uniqueness of the paracomplex structure off the polar curve**: wherever
`ω₁ η₂ - ω₂ η₁ ≠ 0` on an open set `U`, `paracomplexOfPlanarCoeffs` is the unique
`SmoothAlmostParacomplexStructure` on `U` whose `+1`-eigendistribution is `ker ω` and whose
`-1`-eigendistribution is `ker η`. -/
theorem theorem2_part2_paracomplex (U : Opens (ℝ × ℝ)) (ω₁ ω₂ η₁ η₂ : ℝ × ℝ → ℝ)
    (hω₁ : ContDiffOn ℝ ∞ ω₁ U) (hω₂ : ContDiffOn ℝ ∞ ω₂ U)
    (hη₁ : ContDiffOn ℝ ∞ η₁ U) (hη₂ : ContDiffOn ℝ ∞ η₂ U)
    (hdet : ∀ p ∈ U, ω₁ p * η₂ p - ω₂ p * η₁ p ≠ 0) :
    let F := paracomplexOfPlanarCoeffs U ω₁ ω₂ η₁ η₂ hω₁ hω₂ hη₁ hη₂ hdet
    (∀ p : U, F.posEigenSubmodule p = RoughForm.ker (planarOneForm U ω₁ ω₂) p) ∧
    (∀ p : U, F.negEigenSubmodule p = RoughForm.ker (planarOneForm U η₁ η₂) p) ∧
    (∀ G : SmoothAlmostParacomplexStructure 𝓘(ℝ, ℝ × ℝ) U,
      (∀ p : U, G.posEigenSubmodule p = RoughForm.ker (planarOneForm U ω₁ ω₂) p) →
      (∀ p : U, G.negEigenSubmodule p = RoughForm.ker (planarOneForm U η₁ η₂) p) →
      G = F) := by
  intro F
  have hωne : ∀ p ∈ U, ω₁ p ≠ 0 ∨ ω₂ p ≠ 0 := fun p hp ↦ by
    by_contra! hboth
    apply hdet p hp
    rw [hboth.1, hboth.2]
    ring
  have hηne : ∀ p ∈ U, η₁ p ≠ 0 ∨ η₂ p ≠ 0 := fun p hp ↦ by
    by_contra! hboth
    apply hdet p hp
    rw [hboth.1, hboth.2]
    ring
  have hpos : ∀ p : U, F.posEigenSubmodule p = RoughForm.ker (planarOneForm U ω₁ ω₂) p := by
    intro p
    have hdual : (openPlaneTangentEquiv p).symm (dualVectorField ω₁ ω₂ p.1) ∈
        F.posEigenSubmodule p := by
      rw [SmoothAlmostParacomplexStructure.mem_posEigenSubmodule_iff]
      apply (openPlaneTangentEquiv p).injective
      rw [SmoothAlmostParacomplexStructure.coe_apply,
        openPlaneTangentEquiv_paracomplexOfPlanarCoeffs, ContinuousLinearEquiv.apply_symm_apply,
        dualVectorField_def]
      simpa using webParacomplexMatrix_apply_dual_omega ω₁ ω₂ η₁ η₂ (hdet p.1 p.2)
    have hspan_pos :
        RoughForm.ker (planarOneForm U ω₁ ω₂) p ≤ F.posEigenSubmodule p := by
      rw [ker_planarOneForm_eq_span_dualVectorField U ω₁ ω₂ (hωne p.1 p.2), Submodule.span_le]
      rintro _ rfl
      exact hdual
    have hneg_dual : (openPlaneTangentEquiv p).symm (dualVectorField η₁ η₂ p.1) ∈
        F.negEigenSubmodule p := by
      rw [SmoothAlmostParacomplexStructure.mem_negEigenSubmodule_iff]
      apply (openPlaneTangentEquiv p).injective
      rw [SmoothAlmostParacomplexStructure.coe_apply,
        openPlaneTangentEquiv_paracomplexOfPlanarCoeffs, ContinuousLinearEquiv.apply_symm_apply,
        map_neg, ContinuousLinearEquiv.apply_symm_apply, dualVectorField_def]
      simpa using webParacomplexMatrix_apply_dual_eta ω₁ ω₂ η₁ η₂ (hdet p.1 p.2)
    have hspan_neg :
        RoughForm.ker (planarOneForm U η₁ η₂) p ≤ F.negEigenSubmodule p := by
      rw [ker_planarOneForm_eq_span_dualVectorField U η₁ η₂ (hηne p.1 p.2), Submodule.span_le]
      rintro _ rfl
      exact hneg_dual
    have hcompl_ker := (isCompl_ker_planarOneForm_iff_det_ne_zero U ω₁ ω₂ η₁ η₂
      (hωne p.1 p.2) (hηne p.1 p.2)).mpr (hdet p.1 p.2)
    have hcompl_F := F.isCompl_eigenSubmodules p
    exact le_antisymm
      (fun v hv ↦ by
        by_contra hnot
        obtain ⟨u, hu, w, hw, hsum⟩ := Submodule.mem_sup.mp
          (hcompl_ker.codisjoint.eq_top ▸ Submodule.mem_top :
            v ∈ RoughForm.ker (planarOneForm U ω₁ ω₂) p ⊔
              RoughForm.ker (planarOneForm U η₁ η₂) p)
        have huF : u ∈ F.posEigenSubmodule p := hspan_pos hu
        have hvsub : v - u ∈ F.posEigenSubmodule p := F.posEigenSubmodule p |>.sub_mem hv huF
        have hvw : v - u = w := by
          rw [← hsum]
          abel
        have hwF : v - u ∈ F.negEigenSubmodule p := hvw ▸ hspan_neg hw
        have hzero : v - u ∈ F.posEigenSubmodule p ⊓ F.negEigenSubmodule p := ⟨hvsub, hwF⟩
        rw [hcompl_F.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hzero
        exact hnot (hzero ▸ hu))
      hspan_pos
  have hneg : ∀ p : U, F.negEigenSubmodule p = RoughForm.ker (planarOneForm U η₁ η₂) p := by
    intro p
    have hneg_dual : (openPlaneTangentEquiv p).symm (dualVectorField η₁ η₂ p.1) ∈
        F.negEigenSubmodule p := by
      rw [SmoothAlmostParacomplexStructure.mem_negEigenSubmodule_iff]
      apply (openPlaneTangentEquiv p).injective
      rw [SmoothAlmostParacomplexStructure.coe_apply,
        openPlaneTangentEquiv_paracomplexOfPlanarCoeffs, ContinuousLinearEquiv.apply_symm_apply,
        map_neg, ContinuousLinearEquiv.apply_symm_apply, dualVectorField_def]
      simpa using webParacomplexMatrix_apply_dual_eta ω₁ ω₂ η₁ η₂ (hdet p.1 p.2)
    have hspan_neg :
        RoughForm.ker (planarOneForm U η₁ η₂) p ≤ F.negEigenSubmodule p := by
      rw [ker_planarOneForm_eq_span_dualVectorField U η₁ η₂ (hηne p.1 p.2), Submodule.span_le]
      rintro _ rfl
      exact hneg_dual
    have hcompl_ker := (isCompl_ker_planarOneForm_iff_det_ne_zero U ω₁ ω₂ η₁ η₂
      (hωne p.1 p.2) (hηne p.1 p.2)).mpr (hdet p.1 p.2)
    have hcompl_F := F.isCompl_eigenSubmodules p
    exact le_antisymm
      (fun v hv ↦ by
        by_contra hnot
        obtain ⟨u, hu, w, hw, hsum⟩ := Submodule.mem_sup.mp
          (hcompl_ker.codisjoint.eq_top ▸ Submodule.mem_top :
            v ∈ RoughForm.ker (planarOneForm U ω₁ ω₂) p ⊔
              RoughForm.ker (planarOneForm U η₁ η₂) p)
        have hwF : w ∈ F.negEigenSubmodule p := hspan_neg hw
        have hvsub : v - w ∈ F.negEigenSubmodule p := (F.negEigenSubmodule p).sub_mem hv hwF
        have hvu : v - w = u := by
          rw [← hsum]
          abel
        have huF : v - w ∈ F.posEigenSubmodule p := hvu ▸ (hpos p ▸ hu)
        have hzero : v - w ∈ F.posEigenSubmodule p ⊓ F.negEigenSubmodule p := ⟨huF, hvsub⟩
        rw [hcompl_F.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hzero
        exact hnot (hzero ▸ hw))
      hspan_neg
  refine ⟨hpos, hneg, fun G hGpos hGneg ↦ ?_⟩
  exact SmoothAlmostParacomplexStructure.eq_of_eigenSubmodules
    (fun p ↦ (hGpos p).trans (hpos p).symm) (fun p ↦ (hGneg p).trans (hneg p).symm)

/-- **Paracomplex structure on the regular complement of the polar curve**: restricting an
arbitrary open planar domain `U` to `nonPolarOpen U ω₁ ω₂ η₁ η₂` yields the canonical paracomplex
structure with `+1`-eigenspace `ker ω` and `-1`-eigenspace `ker η`. -/
theorem theorem2_part2_off_polarLocus (U : Opens (ℝ × ℝ)) (ω₁ ω₂ η₁ η₂ : ℝ × ℝ → ℝ)
    (hω₁ : ContDiffOn ℝ ∞ ω₁ U) (hω₂ : ContDiffOn ℝ ∞ ω₂ U)
    (hη₁ : ContDiffOn ℝ ∞ η₁ U) (hη₂ : ContDiffOn ℝ ∞ η₂ U) :
    let Ureg := nonPolarOpen U ω₁ ω₂ η₁ η₂ hω₁ hω₂ hη₁ hη₂
    let hsub : (Ureg : Set (ℝ × ℝ)) ⊆ U := fun _ hp ↦ hp.1
    let F := paracomplexOfPlanarCoeffs Ureg ω₁ ω₂ η₁ η₂ (hω₁.mono hsub) (hω₂.mono hsub)
      (hη₁.mono hsub) (hη₂.mono hsub) (fun _ hp ↦ hp.2)
    (∀ p : Ureg, F.posEigenSubmodule p = RoughForm.ker (planarOneForm Ureg ω₁ ω₂) p) ∧
    (∀ p : Ureg, F.negEigenSubmodule p = RoughForm.ker (planarOneForm Ureg η₁ η₂) p) := by
  intro Ureg hsub F
  exact ⟨(theorem2_part2_paracomplex Ureg ω₁ ω₂ η₁ η₂ (hω₁.mono hsub) (hω₂.mono hsub)
      (hη₁.mono hsub) (hη₂.mono hsub) (fun _ hp ↦ hp.2)).1,
    (theorem2_part2_paracomplex Ureg ω₁ ω₂ η₁ η₂ (hω₁.mono hsub) (hω₂.mono hsub)
      (hη₁.mono hsub) (hη₂.mono hsub) (fun _ hp ↦ hp.2)).2.1⟩

/-- **Rationality of the paracomplex tensor for algebraic `1`-forms**: if `ω` and `η` have
polynomial coefficients on `s` and `ω₁ η₂ - ω₂ η₁ ≠ 0` on `s`, then the paracomplex
`(1, 1)`-tensor field given by `webParacomplexMatrix` has rational coefficients on `s`. -/
theorem theorem2_part3_rational {ω₁ ω₂ η₁ η₂ : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}
    (hω₁ : IsAlgebraicOn ω₁ s) (hω₂ : IsAlgebraicOn ω₂ s)
    (hη₁ : IsAlgebraicOn η₁ s) (hη₂ : IsAlgebraicOn η₂ s)
    (hdet : ∀ z ∈ s, ω₁ z * η₂ z - ω₂ z * η₁ z ≠ 0) :
    IsRationalTensorCoeffsOn
      (fun p ↦ (-η₁ p * ω₂ p - ω₁ p * η₂ p) / (-ω₂ p * η₁ p + ω₁ p * η₂ p))
      (fun p ↦ (-2 * ω₂ p * η₂ p) / (-ω₂ p * η₁ p + ω₁ p * η₂ p))
      (fun p ↦ (2 * ω₁ p * η₁ p) / (-ω₂ p * η₁ p + ω₁ p * η₂ p))
      (fun p ↦ (η₂ p * ω₁ p + ω₂ p * η₁ p) / (-ω₂ p * η₁ p + ω₁ p * η₂ p)) s := by
  obtain ⟨P₁, hP₁⟩ := hω₁
  obtain ⟨P₂, hP₂⟩ := hω₂
  obtain ⟨Q₁, hQ₁⟩ := hη₁
  obtain ⟨Q₂, hQ₂⟩ := hη₂
  let D : MvPolynomial (Fin 2) ℝ := -P₂ * Q₁ + P₁ * Q₂
  have hD : ∀ z ∈ s, evalPlane D z ≠ 0 := fun z hz h0 ↦ by
    apply hdet z hz
    simp only [D, evalPlane_add, evalPlane_mul, evalPlane_neg, ← hP₁ z hz, ← hP₂ z hz,
      ← hQ₁ z hz, ← hQ₂ z hz] at h0
    linear_combination h0
  refine ⟨⟨-Q₁ * P₂ - P₁ * Q₂, D, fun z hz ↦ ⟨hD z hz, ?_⟩⟩,
    ⟨-C 2 * P₂ * Q₂, D, fun z hz ↦ ⟨hD z hz, ?_⟩⟩,
    ⟨C 2 * P₁ * Q₁, D, fun z hz ↦ ⟨hD z hz, ?_⟩⟩,
    ⟨Q₂ * P₁ + P₂ * Q₁, D, fun z hz ↦ ⟨hD z hz, ?_⟩⟩⟩ <;>
  · simp only [D, evalPlane_add, evalPlane_sub, evalPlane_mul, evalPlane_neg, evalPlane_C,
      ← hP₁ z hz, ← hP₂ z hz, ← hQ₁ z hz, ← hQ₂ z hz]

/-- **Obstruction to a paracomplex structure on the polar locus**: at every point `p` of the
polar locus of two nowhere-zero `1`-forms `ω` and `η`, their kernels coincide and no linear
involution on `T_p U` can have `ker ω` and `ker η` as `+1` and `-1` eigenspaces. -/
theorem remark3_no_paracomplex_on_polarLocus {U : Opens (ℝ × ℝ)} {ω₁ ω₂ η₁ η₂ : ℝ × ℝ → ℝ}
    (hω₁ : ContDiffOn ℝ ∞ ω₁ U) (hω₂ : ContDiffOn ℝ ∞ ω₂ U)
    (hωne : ∀ p ∈ U, ω₁ p ≠ 0 ∨ ω₂ p ≠ 0)
    (hη₁ : ContDiffOn ℝ ∞ η₁ U) (hη₂ : ContDiffOn ℝ ∞ η₂ U)
    (hηne : ∀ p ∈ U, η₁ p ≠ 0 ∨ η₂ p ≠ 0) {p : U}
    (hp : p ∈ polarLocus (foliationOfPlanarOneForm U ω₁ ω₂ hω₁ hω₂ hωne)
        (foliationOfPlanarOneForm U η₁ η₂ hη₁ hη₂ hηne)) :
    ¬ ∃ T : TangentSpace 𝓘(ℝ, ℝ × ℝ) p →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ) p,
        (∀ u ∈ RoughForm.ker (planarOneForm U ω₁ ω₂) p, T u = u) ∧
        (∀ u ∈ RoughForm.ker (planarOneForm U η₁ η₂) p, T u = -u) := by
  let v := (openPlaneTangentEquiv p).symm (dualVectorField ω₁ ω₂ p.1)
  have hv0 : v ≠ 0 := by
    intro h
    have hz := congrArg (openPlaneTangentEquiv p) h
    simp only [v, ContinuousLinearEquiv.apply_symm_apply, map_zero] at hz
    have h1 := congrArg Prod.fst hz
    have h2 := congrArg Prod.snd hz
    simp only [dualVectorField_fst, dualVectorField_snd, neg_eq_zero, Prod.fst_zero,
      Prod.snd_zero] at h1 h2
    rcases hωne p.1 p.2 with hω | hω <;> simp_all
  have hv₁ : v ∈ RoughForm.ker (planarOneForm U ω₁ ω₂) p := dualVectorField_mem_ker U ω₁ ω₂ p
  have hker : RoughForm.ker (planarOneForm U ω₁ ω₂) p =
      RoughForm.ker (planarOneForm U η₁ η₂) p := by
    simpa only [mem_polarLocus_iff, foliationOfPlanarOneForm_distribution] using hp
  have hv₂ : v ∈ RoughForm.ker (planarOneForm U η₁ η₂) p := hker ▸ hv₁
  exact no_paracomplex_of_non_disjoint hv0 hv₁ hv₂

/-- **Gauge invariance of the foliations and paracomplex structure**: multiplying `ω` and `η` by
smooth nonvanishing functions `f` and `g` leaves both foliations and the paracomplex structure `F`
invariant. -/
theorem remark4_gauge_invariance {U : Opens (ℝ × ℝ)} {f g ω₁ ω₂ η₁ η₂ : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (hfne : ∀ p ∈ U, f p ≠ 0) (hgne : ∀ p ∈ U, g p ≠ 0)
    (hω₁ : ContDiffOn ℝ ∞ ω₁ U) (hω₂ : ContDiffOn ℝ ∞ ω₂ U)
    (hωne : ∀ p ∈ U, ω₁ p ≠ 0 ∨ ω₂ p ≠ 0)
    (hη₁ : ContDiffOn ℝ ∞ η₁ U) (hη₂ : ContDiffOn ℝ ∞ η₂ U)
    (hηne : ∀ p ∈ U, η₁ p ≠ 0 ∨ η₂ p ≠ 0) :
    have hfω₁ : ContDiffOn ℝ ∞ (fun q ↦ f q * ω₁ q) U := hf.mul hω₁
    have hfω₂ : ContDiffOn ℝ ∞ (fun q ↦ f q * ω₂ q) U := hf.mul hω₂
    have hgη₁ : ContDiffOn ℝ ∞ (fun q ↦ g q * η₁ q) U := hg.mul hη₁
    have hgη₂ : ContDiffOn ℝ ∞ (fun q ↦ g q * η₂ q) U := hg.mul hη₂
    have hfωne : ∀ p ∈ U, f p * ω₁ p ≠ 0 ∨ f p * ω₂ p ≠ 0 := fun p hp ↦
      (hωne p hp).imp (mul_ne_zero (hfne p hp)) (mul_ne_zero (hfne p hp))
    have hgηne : ∀ p ∈ U, g p * η₁ p ≠ 0 ∨ g p * η₂ p ≠ 0 := fun p hp ↦
      (hηne p hp).imp (mul_ne_zero (hgne p hp)) (mul_ne_zero (hgne p hp))
    foliationOfPlanarOneForm U (fun q ↦ f q * ω₁ q) (fun q ↦ f q * ω₂ q) hfω₁ hfω₂ hfωne =
        foliationOfPlanarOneForm U ω₁ ω₂ hω₁ hω₂ hωne ∧
      foliationOfPlanarOneForm U (fun q ↦ g q * η₁ q) (fun q ↦ g q * η₂ q) hgη₁ hgη₂ hgηne =
        foliationOfPlanarOneForm U η₁ η₂ hη₁ hη₂ hηne ∧
      ∀ hdet : ∀ p ∈ U, ω₁ p * η₂ p - ω₂ p * η₁ p ≠ 0,
        have hdet' : ∀ p ∈ U,
            (f p * ω₁ p) * (g p * η₂ p) - (f p * ω₂ p) * (g p * η₁ p) ≠ 0 := fun p hp h0 ↦ by
          apply hdet p hp
          have hmul : (f p * g p) * (ω₁ p * η₂ p - ω₂ p * η₁ p) = 0 := by
            linear_combination h0
          exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (hfne p hp) (hgne p hp))
        paracomplexOfPlanarCoeffs U (fun q ↦ f q * ω₁ q) (fun q ↦ f q * ω₂ q)
            (fun q ↦ g q * η₁ q) (fun q ↦ g q * η₂ q) hfω₁ hfω₂ hgη₁ hgη₂ hdet' =
          paracomplexOfPlanarCoeffs U ω₁ ω₂ η₁ η₂ hω₁ hω₂ hη₁ hη₂ hdet := by
  intro hfω₁ hfω₂ hgη₁ hgη₂ hfωne hgηne
  have hker_smul (h : ℝ × ℝ → ℝ) (hhne : ∀ p ∈ U, h p ≠ 0) (α₁ α₂ : ℝ × ℝ → ℝ) :
      RoughForm.ker (planarOneForm U (fun q ↦ h q * α₁ q) (fun q ↦ h q * α₂ q)) =
        RoughForm.ker (planarOneForm U α₁ α₂) := by
    funext p
    ext v
    rw [mem_ker_planarOneForm_iff, mem_ker_planarOneForm_iff]
    have hmul : h p.1 * α₁ p.1 * (openPlaneTangentEquiv p v).1 +
        h p.1 * α₂ p.1 * (openPlaneTangentEquiv p v).2 =
        h p.1 * (α₁ p.1 * (openPlaneTangentEquiv p v).1 +
          α₂ p.1 * (openPlaneTangentEquiv p v).2) := by ring
    rw [hmul, mul_eq_zero, or_iff_right (hhne p.1 p.2)]
  refine ⟨foliationOfPlanarOneForm_eq_of_ker_eq _ _ _ _ _ _ (hker_smul f hfne ω₁ ω₂),
    foliationOfPlanarOneForm_eq_of_ker_eq _ _ _ _ _ _ (hker_smul g hgne η₁ η₂),
    fun hdet ↦ ?_⟩
  intro hdet'
  ext p v
  apply (openPlaneTangentEquiv p).injective
  change openPlaneTangentEquiv p
      (paracomplexOfPlanarCoeffs U (fun q ↦ f q * ω₁ q) (fun q ↦ f q * ω₂ q)
        (fun q ↦ g q * η₁ q) (fun q ↦ g q * η₂ q) hfω₁ hfω₂ hgη₁ hgη₂ hdet' p v) =
    openPlaneTangentEquiv p
      (paracomplexOfPlanarCoeffs U ω₁ ω₂ η₁ η₂ hω₁ hω₂ hη₁ hη₂ hdet p v)
  rw [openPlaneTangentEquiv_paracomplexOfPlanarCoeffs,
    openPlaneTangentEquiv_paracomplexOfPlanarCoeffs,
    webParacomplexMatrix_smul f g ω₁ ω₂ η₁ η₂ (hfne p.1 p.2) (hgne p.1 p.2)]

/-- **Sign reversal under swapping the defining `1`-forms**: swapping `ω` and `η` negates
`paracomplexOfPlanarCoeffs`. -/
theorem remark4_swap_neg {U : Opens (ℝ × ℝ)} {ω₁ ω₂ η₁ η₂ : ℝ × ℝ → ℝ}
    (hω₁ : ContDiffOn ℝ ∞ ω₁ U) (hω₂ : ContDiffOn ℝ ∞ ω₂ U)
    (hη₁ : ContDiffOn ℝ ∞ η₁ U) (hη₂ : ContDiffOn ℝ ∞ η₂ U)
    (hdet : ∀ p ∈ U, ω₁ p * η₂ p - ω₂ p * η₁ p ≠ 0) :
    have hdet' : ∀ p ∈ U, η₁ p * ω₂ p - η₂ p * ω₁ p ≠ 0 := fun p hp h ↦
      hdet p hp (by linear_combination -h)
    paracomplexOfPlanarCoeffs U η₁ η₂ ω₁ ω₂ hη₁ hη₂ hω₁ hω₂ hdet' =
      (paracomplexOfPlanarCoeffs U ω₁ ω₂ η₁ η₂ hω₁ hω₂ hη₁ hη₂ hdet).neg := by
  intro hdet'
  ext p v
  apply (openPlaneTangentEquiv p).injective
  change openPlaneTangentEquiv p
      (paracomplexOfPlanarCoeffs U η₁ η₂ ω₁ ω₂ hη₁ hη₂ hω₁ hω₂ hdet' p v) =
    openPlaneTangentEquiv p
      ((paracomplexOfPlanarCoeffs U ω₁ ω₂ η₁ η₂ hω₁ hω₂ hη₁ hη₂ hdet).neg p v)
  rw [openPlaneTangentEquiv_paracomplexOfPlanarCoeffs,
    SmoothAlmostParacomplexStructure.neg_apply, map_neg,
    openPlaneTangentEquiv_paracomplexOfPlanarCoeffs, webParacomplexMatrix_swap]
  rfl

end Theorem2

end Papers.arxiv_1304_5772.SingularTwoWeb


