module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelito Camacho Calderón, Adriana Ortiz
   Rodríguez, "On the realization problem of plane real algebraic curves as Hessian curves",
   arXiv:1306.3483, https://arxiv.org/abs/1306.3483. Public domain dedication under CC Public
   Domain (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Papers.arxiv_1306_3483.SurfaceContact
public import TauCeti.Analysis.Normed.Module.FilledHull
public import TauCeti.Topology.JordanCurve.Interval

import Mathlib.Analysis.Calculus.ImplicitContDiff
import TauCeti.Topology.ConnectedComponents

/-!
# Affine Invariance, Smooth Curve Regularity, Outer Ovals, and Concentric Circles

Topological and differential-geometric infrastructure for planar Hessian curves: affine invariance
of the Hessian curve property (Proposition `\label{hessianas-afines}`), local smooth curve
regularity via the inverse function theorem, outer-oval decomposition via pairwise disjoint filled
hulls, and concentric-circle exteriors, formalized under standard Lean axioms.

## Main declarations

1. **Affine invariance of Hessian curves (Proposition `\label{hessianas-afines}`)**:
   `affineMap_apply_eq_linear_add`, `contDiff_affineEquiv`,
   `hessianFunc_comp_affineEquiv_div_det`, `isHessianCurve_preimage_affineEquiv`,
   `isHessianCurve_image_affineEquiv`, `isHessianCurve_of_affineEquiv`.
2. **Locally smooth embedded plane curves**:
   `IsLocallySmoothCurveAt`, `isLocallySmoothCurveAt_zeroLocus_of_fderiv_ne_zero`.
3. **Outer ovals and concentric circles**:
   `IsOuterOvalOf`, `ConsistsOfOuterOvals`, `consistsOfOuterOvals_of_disjoint_filledHull`,
   `IsFormedByConcentricCircles`, `isJordanCurve_sphere_fin2`,
   `IsFormedByConcentricCircles.isCompact`,
   `IsFormedByConcentricCircles.finite_and_natCard_connectedComponents`,
   `compl_filledHull_concentricCircles_eq`.

## Source correspondence

- Introduction & Preliminaries (`ACC-AOR.tex`): outer ovals and
  concentric circles.
- Proposition `\label{hessianas-afines}` (`ACC-AOR.tex`):
  `hessianFunc_comp_affineEquiv_div_det`, `isHessianCurve_preimage_affineEquiv`,
  `isHessianCurve_image_affineEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1306_3483

open Filter Function Metric Set WithLp
open scoped ContDiff Matrix Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Affine invariance of Hessian curves (Proposition \label{hessianas-afines}) -/

/-- Evaluation of a planar affine map as its linear part plus translation vector. -/
theorem affineMap_apply_eq_linear_add (T : ℝ² →ᵃ[ℝ] ℝ²) (q : ℝ²) :
    T q = T.linear q + T 0 := by
  simpa using T.map_vadd 0 q

/-- Every planar affine equivalence `ℝ² ≃ᵃ[ℝ] ℝ²` is smooth of arbitrary order `n`. -/
theorem contDiff_affineEquiv {n : WithTop ℕ∞} (T : ℝ² ≃ᵃ[ℝ] ℝ²) :
    ContDiff ℝ n T := by
  have hfun : (T : ℝ² → ℝ²) = fun q ↦ T.linear.toContinuousLinearMap q + T 0 := by
    funext q; exact affineMap_apply_eq_linear_add T.toAffineMap q
  rw [hfun]
  exact T.linear.toContinuousLinearMap.contDiff.add contDiff_const

private lemma hasFDerivAt_affineEquiv (T : ℝ² ≃ᵃ[ℝ] ℝ²) (q : ℝ²) :
    HasFDerivAt T T.linear.toContinuousLinearMap q := by
  have hfun : (T : ℝ² → ℝ²) = fun r ↦ T.linear.toContinuousLinearMap r + T 0 := by
    funext r; exact affineMap_apply_eq_linear_add T.toAffineMap r
  rw [hfun]
  exact (T.linear.toContinuousLinearMap.hasFDerivAt).add_const (T 0)

/-- **Hessian scaling under planar affine equivalences.** Dividing `f ∘ T` by the linear
determinant `J = LinearMap.det T.linear.toLinearMap` leaves the Hessian function invariant:
`hessianFunc (fun q ↦ f (T q) / J) p = hessianFunc f (T p)`. -/
theorem hessianFunc_comp_affineEquiv_div_det {f : ℝ² → ℝ} (hf : ContDiff ℝ 2 f)
    (T : ℝ² ≃ᵃ[ℝ] ℝ²) (p : ℝ²) :
    hessianFunc (fun q ↦ f (T q) / LinearMap.det T.linear.toLinearMap) p =
      hessianFunc f (T p) := by
  set J := LinearMap.det T.linear.toLinearMap
  have hJ_unit : IsUnit J := T.linear.isUnit_det'
  have hJ_ne : J ≠ 0 := hJ_unit.ne_zero
  let L : ℝ² →L[ℝ] ℝ² := T.linear.toContinuousLinearMap
  have hT_c : ContDiff ℝ 2 T := contDiff_affineEquiv T
  have hfT_c : ContDiff ℝ 2 (fun q ↦ f (T q)) := hf.comp hT_c
  let e₀ : ℝ² := EuclideanSpace.single 0 1
  let e₁ : ℝ² := EuclideanSpace.single 1 1
  have hpartial_comp : ∀ {h : ℝ² → ℝ} (hh : Differentiable ℝ h) (j : Fin 2) (q : ℝ²),
      fderiv ℝ (fun r ↦ h (T r)) q (EuclideanSpace.single j 1) =
        (L (EuclideanSpace.single j 1)) 0 * WaveFront.partialU h (T q) +
          (L (EuclideanSpace.single j 1)) 1 * WaveFront.partialV h (T q) := by
    intro h hh j q
    have hcomp : HasFDerivAt (fun r ↦ h (T r)) ((fderiv ℝ h (T q)).comp L) q :=
      (hh (T q)).hasFDerivAt.comp q (hasFDerivAt_affineEquiv T q)
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, WaveFront.fderiv_eq_partialU_add_partialV]
    simp [smul_eq_mul]
  have hf_d : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hfU_d : Differentiable ℝ (WaveFront.partialU f) :=
    (contDiffOn_univ.mp (hf.contDiffOn (s := univ) |>.partialU isOpen_univ
      (m := 1) (by norm_num))).differentiable one_ne_zero
  have hfV_d : Differentiable ℝ (WaveFront.partialV f) :=
    (contDiffOn_univ.mp (hf.contDiffOn (s := univ) |>.partialV isOpen_univ
      (m := 1) (by norm_num))).differentiable one_ne_zero
  have hdiv1 : ∀ j : Fin 2, (fun q ↦ fderiv ℝ (fun r ↦ f (T r) / J) q (EuclideanSpace.single j 1)) =
      fun q ↦ J⁻¹ * ((L (EuclideanSpace.single j 1)) 0 * WaveFront.partialU f (T q) +
        (L (EuclideanSpace.single j 1)) 1 * WaveFront.partialV f (T q)) := by
    intro j; funext q
    have hd : HasFDerivAt (fun r ↦ f (T r) * J⁻¹) (J⁻¹ • fderiv ℝ (fun r ↦ f (T r)) q) q := by
      simpa [mul_comm] using ((hfT_c.differentiable (by norm_num) q).hasFDerivAt.const_mul J⁻¹)
    simp only [div_eq_mul_inv, hd.fderiv, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, hpartial_comp hf_d j q]
  have hdiv2 : ∀ i j : Fin 2,
      fderiv ℝ (fun q ↦ fderiv ℝ (fun r ↦ f (T r) / J) q (EuclideanSpace.single j 1)) p
        (EuclideanSpace.single i 1) =
      J⁻¹ * ((L (EuclideanSpace.single j 1)) 0 *
          ((L (EuclideanSpace.single i 1)) 0 * WaveFront.partialU (WaveFront.partialU f) (T p) +
            (L (EuclideanSpace.single i 1)) 1 * WaveFront.partialV (WaveFront.partialU f) (T p)) +
        (L (EuclideanSpace.single j 1)) 1 *
          ((L (EuclideanSpace.single i 1)) 0 * WaveFront.partialU (WaveFront.partialV f) (T p) +
            (L (EuclideanSpace.single i 1)) 1 *
              WaveFront.partialV (WaveFront.partialV f) (T p))) := by
    intro i j
    rw [hdiv1 j]
    have h1 : DifferentiableAt ℝ (fun q ↦ WaveFront.partialU f (T q)) p :=
      (hfU_d (T p)).comp p ((hT_c.differentiable (by norm_num)) p)
    have h2 : DifferentiableAt ℝ (fun q ↦ WaveFront.partialV f (T q)) p :=
      (hfV_d (T p)).comp p ((hT_c.differentiable (by norm_num)) p)
    have hlin := (((h1.hasFDerivAt.const_mul ((L (EuclideanSpace.single j 1)) 0)).fun_add
      (h2.hasFDerivAt.const_mul ((L (EuclideanSpace.single j 1)) 1))).const_mul J⁻¹).fderiv
    rw [hlin]
    simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul, hpartial_comp hfU_d i p, hpartial_comp hfV_d i p]
  have hJ_eq : J = (L e₀) 0 * (L e₁) 1 - (L e₀) 1 * (L e₁) 0 := by
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [show J = (LinearMap.toMatrix b b T.linear.toLinearMap).det from
      (LinearMap.det_toMatrix b T.linear.toLinearMap).symm, Matrix.det_fin_two]
    simp [b, L, e₀, e₁, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
    ring
  have hsym := WaveFront.partialU_partialV_eq_partialV_partialU (hf.contDiffAt (x := T p))
  rw [hessianFunc_def, hessianFunc_def]
  change fderiv ℝ (fun q ↦ fderiv ℝ (fun r ↦ f (T r) / J) q e₀) p e₀ *
      fderiv ℝ (fun q ↦ fderiv ℝ (fun r ↦ f (T r) / J) q e₁) p e₁ -
    fderiv ℝ (fun q ↦ fderiv ℝ (fun r ↦ f (T r) / J) q e₁) p e₀ ^ 2 = _
  rw [hdiv2 0 0, hdiv2 1 1, hdiv2 0 1, ← hsym]
  change J⁻¹ * ((L e₀) 0 * ((L e₀) 0 * _ + (L e₀) 1 * _) +
      (L e₀) 1 * ((L e₀) 0 * _ + (L e₀) 1 * _)) *
    (J⁻¹ * ((L e₁) 0 * ((L e₁) 0 * _ + (L e₁) 1 * _) +
      (L e₁) 1 * ((L e₁) 0 * _ + (L e₁) 1 * _))) -
    (J⁻¹ * ((L e₁) 0 * ((L e₀) 0 * _ + (L e₀) 1 * _) +
      (L e₁) 1 * ((L e₀) 0 * _ + (L e₀) 1 * _))) ^ 2 = _
  set fUU := WaveFront.partialU (WaveFront.partialU f) (T p)
  set fUV := WaveFront.partialU (WaveFront.partialV f) (T p)
  set fVV := WaveFront.partialV (WaveFront.partialV f) (T p)
  calc J⁻¹ * ((L e₀) 0 * ((L e₀) 0 * fUU + (L e₀) 1 * fUV) +
        (L e₀) 1 * ((L e₀) 0 * fUV + (L e₀) 1 * fVV)) *
      (J⁻¹ * ((L e₁) 0 * ((L e₁) 0 * fUU + (L e₁) 1 * fUV) +
        (L e₁) 1 * ((L e₁) 0 * fUV + (L e₁) 1 * fVV))) -
      (J⁻¹ * ((L e₁) 0 * ((L e₀) 0 * fUU + (L e₀) 1 * fUV) +
        (L e₁) 1 * ((L e₀) 0 * fUV + (L e₀) 1 * fVV))) ^ 2
      = J⁻¹ ^ 2 * ((L e₀) 0 * (L e₁) 1 - (L e₀) 1 * (L e₁) 0) ^ 2 * (fUU * fVV - fUV ^ 2) := by
        ring
    _ = J⁻¹ ^ 2 * J ^ 2 * (fUU * fVV - fUV ^ 2) := by rw [hJ_eq]
    _ = fUU * fVV - fUV ^ 2 := by field_simp [hJ_ne]

/-- The preimage of a Hessian curve under an affine equivalence of `ℝ²` is a Hessian curve. -/
theorem isHessianCurve_preimage_affineEquiv {C : Set ℝ²} (hC : IsHessianCurve C)
    (T : ℝ² ≃ᵃ[ℝ] ℝ²) :
    IsHessianCurve (T ⁻¹' C) := by
  obtain ⟨f, hf, rfl⟩ := (isHessianCurve_iff C).mp hC
  rw [isHessianCurve_iff]
  refine ⟨fun q ↦ f (T q) / LinearMap.det T.linear.toLinearMap, ?_, ?_⟩
  · have hdiv : (fun q ↦ f (T q) / LinearMap.det T.linear.toLinearMap) =
        fun q ↦ (LinearMap.det T.linear.toLinearMap)⁻¹ • f (T q) := by
      funext q; simp [div_eq_inv_mul]
    rw [hdiv]
    exact (hf.comp (contDiff_affineEquiv T)).const_smul _
  · ext p
    simp [hessianFunc_comp_affineEquiv_div_det (hf.of_le (by simp)) T p]

/-- The image of a Hessian curve under an affine equivalence of `ℝ²` is a Hessian curve. -/
theorem isHessianCurve_image_affineEquiv {C : Set ℝ²} (hC : IsHessianCurve C)
    (T : ℝ² ≃ᵃ[ℝ] ℝ²) :
    IsHessianCurve (T '' C) := by
  have heq : T '' C = T.symm ⁻¹' C := T.toEquiv.image_eq_preimage_symm C
  rw [heq]
  exact isHessianCurve_preimage_affineEquiv hC T.symm

/-- Relational form of Proposition `\label{hessianas-afines}`: any plane curve equivalent to a
Hessian curve via a planar affine equivalence `ℝ² ≃ᵃ[ℝ] ℝ²` is itself a Hessian curve. -/
theorem isHessianCurve_of_affineEquiv {C C' : Set ℝ²} (hC : IsHessianCurve C)
    (heqv : ∃ T : ℝ² ≃ᵃ[ℝ] ℝ², T '' C = C') :
    IsHessianCurve C' := by
  rcases heqv with ⟨T, rfl⟩
  exact isHessianCurve_image_affineEquiv hC T


/-! ### 2. Locally smooth curves and the regular value theorem -/

/-- Set `C ⊆ E` is **locally a smooth embedded curve** at `p` when `p ∈ C` and some open
neighborhood `U` of `p` intersects `C` in the image of a $C^\infty$ topological embedding
`γ : (a, b) → E` with nonvanishing velocity everywhere on `(a, b)`. -/
def IsLocallySmoothCurveAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (p : E) : Prop :=
  p ∈ C ∧ ∃ (U : Set E) (a b : ℝ) (γ : ℝ → E),
    IsOpen U ∧ p ∈ U ∧ a < b ∧ ContDiffOn ℝ ∞ γ (Ioo a b) ∧
      (∀ t ∈ Ioo a b, deriv γ t ≠ 0) ∧
      Topology.IsEmbedding ((Ioo a b).domRestrict γ) ∧ γ '' Ioo a b = C ∩ U

/-- Definitional unfolding of `IsLocallySmoothCurveAt`. -/
theorem isLocallySmoothCurveAt_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (p : E) :
    IsLocallySmoothCurveAt C p ↔
      p ∈ C ∧ ∃ (U : Set E) (a b : ℝ) (γ : ℝ → E),
        IsOpen U ∧ p ∈ U ∧ a < b ∧ ContDiffOn ℝ ∞ γ (Ioo a b) ∧
          (∀ t ∈ Ioo a b, deriv γ t ≠ 0) ∧
          Topology.IsEmbedding ((Ioo a b).domRestrict γ) ∧ γ '' Ioo a b = C ∩ U := by rfl

@[simp, grind =] theorem isLocallySmoothCurveAt_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (C : Set E) (p : E) :
    IsLocallySmoothCurveAt C p ↔
      p ∈ C ∧ ∃ (U : Set E) (a b : ℝ) (γ : ℝ → E),
        IsOpen U ∧ p ∈ U ∧ a < b ∧ ContDiffOn ℝ ∞ γ (Ioo a b) ∧
          (∀ t ∈ Ioo a b, deriv γ t ≠ 0) ∧
          Topology.IsEmbedding ((Ioo a b).domRestrict γ) ∧ γ '' Ioo a b = C ∩ U := by rfl

/-- **Regular value local smooth curve theorem.** If `g : ℝ² → ℝ` is $C^\infty$ on an open
neighborhood `S` of `p`, `g p = 0`, and `fderiv ℝ g p ≠ 0`, then `{q | g q = 0}` is locally a
smooth embedded curve at `p`. -/
theorem isLocallySmoothCurveAt_zeroLocus_of_fderiv_ne_zero {g : ℝ² → ℝ} {S : Set ℝ²} {p : ℝ²}
    (hS : IsOpen S) (hpS : p ∈ S) (hg : ContDiffOn ℝ ∞ g S) (hp : g p = 0)
    (hd : fderiv ℝ g p ≠ 0) :
    IsLocallySmoothCurveAt {q | g q = 0} p := by
  have hg_at : ContDiffAt ℝ ∞ g p := hg.contDiffAt (hS.mem_nhds hpS)
  have hd_uv : WaveFront.partialU g p ≠ 0 ∨ WaveFront.partialV g p ≠ 0 := by
    by_contra! h0
    apply hd
    ext v
    rw [WaveFront.fderiv_eq_partialU_add_partialV, h0.1, h0.2]
    simp
  have hex_cle : ∃ e : (ℝ × ℝ) ≃L[ℝ] ℝ², fderiv ℝ (g ∘ e) (e.symm p) (0, 1) ≠ 0 := by
    rcases hd_uv with hU | hV
    · let L : (ℝ × ℝ) ≃ₗ[ℝ] ℝ² :=
        { toFun := fun xy ↦ toLp 2 ![xy.2, xy.1]
          invFun := fun q ↦ (q 1, q 0)
          left_inv := fun xy ↦ by simp
          right_inv := fun q ↦ by ext i; fin_cases i <;> simp
          map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
          map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
      let e : (ℝ × ℝ) ≃L[ℝ] ℝ² := L.toContinuousLinearEquiv
      refine ⟨e, ?_⟩
      have he_p : e (e.symm p) = p := e.apply_symm_apply p
      have hdiff : DifferentiableAt ℝ g (e (e.symm p)) :=
        he_p ▸ hg_at.differentiableAt (by simp)
      have hcomp : HasFDerivAt (g ∘ e) ((fderiv ℝ g (e (e.symm p))).comp (e : ℝ × ℝ →L[ℝ] ℝ²))
          (e.symm p) :=
        hdiff.hasFDerivAt.comp (e.symm p) e.hasFDerivAt
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, he_p]
      have he01 : (e : ℝ × ℝ →L[ℝ] ℝ²) (0, 1) = EuclideanSpace.single 0 1 := by
        ext i; fin_cases i <;> simp [e, L]
      rwa [he01]
    · let L : (ℝ × ℝ) ≃ₗ[ℝ] ℝ² :=
        { toFun := fun xy ↦ toLp 2 ![xy.1, xy.2]
          invFun := fun q ↦ (q 0, q 1)
          left_inv := fun xy ↦ by simp
          right_inv := fun q ↦ by ext i; fin_cases i <;> simp
          map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
          map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
      let e : (ℝ × ℝ) ≃L[ℝ] ℝ² := L.toContinuousLinearEquiv
      refine ⟨e, ?_⟩
      have he_p : e (e.symm p) = p := e.apply_symm_apply p
      have hdiff : DifferentiableAt ℝ g (e (e.symm p)) :=
        he_p ▸ hg_at.differentiableAt (by simp)
      have hcomp : HasFDerivAt (g ∘ e) ((fderiv ℝ g (e (e.symm p))).comp (e : ℝ × ℝ →L[ℝ] ℝ²))
          (e.symm p) :=
        hdiff.hasFDerivAt.comp (e.symm p) e.hasFDerivAt
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, he_p]
      have he01 : (e : ℝ × ℝ →L[ℝ] ℝ²) (0, 1) = EuclideanSpace.single 1 1 := by
        ext i; fin_cases i <;> simp [e, L]
      rwa [he01]
  obtain ⟨e, he01_ne⟩ := hex_cle
  let u₀ : ℝ × ℝ := e.symm p
  let G : ℝ × ℝ → ℝ := g ∘ e
  let S' : Set (ℝ × ℝ) := e ⁻¹' S
  have hS'_open : IsOpen S' := hS.preimage e.continuous
  have hu₀S' : u₀ ∈ S' := by simpa [S', u₀] using hpS
  have hGS' : ContDiffOn ℝ ∞ G S' := hg.comp e.contDiff.contDiffOn (fun _ hx ↦ hx)
  have hG_at : ContDiffAt ℝ ∞ G u₀ := hGS'.contDiffAt (hS'_open.mem_nhds hu₀S')
  have hG_zero : G u₀ = 0 := by simp [G, u₀, hp]
  -- Construct `Φ(x, y) = (x, G(x, y))` and apply the $C^\infty$ inverse function theorem!
  let Φ : ℝ × ℝ → ℝ × ℝ := fun xy ↦ (xy.1, G xy)
  have hΦ_on : ContDiffOn ℝ ∞ Φ S' := contDiffOn_fst.prodMk hGS'
  have hΦ_at : ContDiffAt ℝ ∞ Φ u₀ := hΦ_on.contDiffAt (hS'_open.mem_nhds hu₀S')
  have hΦ_u₀ : Φ u₀ = (u₀.1, 0) := Prod.ext rfl hG_zero
  let dG : ℝ × ℝ →L[ℝ] ℝ := fderiv ℝ G u₀
  let c₀ : ℝ := dG (0, 1)
  have hc₀_ne : c₀ ≠ 0 := he01_ne
  let a₀ : ℝ := dG (1, 0)
  let dΦ_lin : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun xy ↦ (xy.1, a₀ * xy.1 + c₀ * xy.2)
      invFun := fun zw ↦ (zw.1, (zw.2 - a₀ * zw.1) / c₀)
      left_inv := fun xy ↦ Prod.ext rfl (by dsimp only; field_simp [hc₀_ne]; ring)
      right_inv := fun zw ↦ Prod.ext rfl (by dsimp only; field_simp [hc₀_ne]; ring)
      map_add' := fun x y ↦ Prod.ext rfl (by simp only [Prod.fst_add, Prod.snd_add]; ring)
      map_smul' := fun r x ↦ Prod.ext rfl (by
        simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring) }
  let dΦ_cle : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := dΦ_lin.toContinuousLinearEquiv
  have hdG_eq : ∀ xy : ℝ × ℝ, dG xy = a₀ * xy.1 + c₀ * xy.2 := by
    intro xy
    have hsplit : xy = xy.1 • ((1 : ℝ), (0 : ℝ)) + xy.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hsplit, map_add, map_smul, map_smul]
    simp [a₀, c₀, mul_comm]
  have hΦ_fderiv : HasFDerivAt Φ (dΦ_cle : ℝ × ℝ →L[ℝ] ℝ × ℝ) u₀ := by
    have hraw : HasFDerivAt Φ ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod dG) u₀ :=
      hasFDerivAt_fst.prodMk (hG_at.differentiableAt (by simp)).hasFDerivAt
    refine hraw.congr_fderiv ?_
    ext <;> simp [dΦ_cle, dΦ_lin, a₀, c₀]
  let oph := hΦ_at.toOpenPartialHomeomorph Φ hΦ_fderiv (by simp)
  have hu₀_src : u₀ ∈ oph.source := hΦ_at.mem_toOpenPartialHomeomorph_source hΦ_fderiv (by simp)
  have himg_tgt : Φ u₀ ∈ oph.target :=
    hΦ_at.image_mem_toOpenPartialHomeomorph_target hΦ_fderiv (by simp)
  -- Find an open neighborhood `N ⊆ S' ∩ oph.source` of `u₀` where `fderiv ℝ Φ` is invertible!
  have hcont_fderiv : ContinuousOn (fderiv ℝ Φ) S' :=
    hΦ_on.continuousOn_fderiv_of_isOpen hS'_open (by simp)
  have hinv_nhds : {A : ℝ × ℝ →L[ℝ] ℝ × ℝ | ∃ eqv : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), ↑eqv = A} ∈
      𝓝 (dΦ_cle : ℝ × ℝ →L[ℝ] ℝ × ℝ) := dΦ_cle.nhds
  have hfderiv_u₀ : fderiv ℝ Φ u₀ = dΦ_cle := hΦ_fderiv.fderiv
  have hN_nhds : (fderiv ℝ Φ) ⁻¹'
      {A : ℝ × ℝ →L[ℝ] ℝ × ℝ | ∃ eqv : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), ↑eqv = A} ∈ 𝓝 u₀ :=
    (hcont_fderiv.continuousAt (hS'_open.mem_nhds hu₀S')).preimage_mem_nhds
      (hfderiv_u₀.symm ▸ hinv_nhds)
  obtain ⟨N, hN_sub, hN_open, hu₀N⟩ := _root_.mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem (hS'_open.mem_nhds hu₀S')
      (oph.open_source.mem_nhds hu₀_src)) hN_nhds)
  -- Then `M := oph.target ∩ oph.symm ⁻¹' N` is an open neighborhood of `(u₀.1, 0)` on which
  -- `oph.symm` is $C^\infty$!
  let M : Set (ℝ × ℝ) := oph.target ∩ oph.symm ⁻¹' N
  have hM_open : IsOpen M := oph.isOpen_inter_preimage_symm hN_open
  have hpt_M : (u₀.1, (0 : ℝ)) ∈ M := by
    refine ⟨hΦ_u₀ ▸ himg_tgt, ?_⟩
    simp only [mem_preimage]
    have hsymm_u₀ : oph.symm (u₀.1, 0) = u₀ := by
      rw [← hΦ_u₀]; exact oph.left_inv hu₀_src
    rwa [hsymm_u₀]
  have hsymm_smooth : ContDiffOn ℝ ∞ oph.symm M := by
    rw [contDiffOn_infty]
    intro n
    refine contDiffOn_of_locally_contDiffOn fun zw hzw ↦ ?_
    have hzw_tgt : zw ∈ oph.target := hzw.1
    have hsymm_N : oph.symm zw ∈ N := hzw.2
    obtain ⟨⟨hsymm_S', _⟩, eqv, heqv⟩ := hN_sub hsymm_N
    have hfderiv_zw : HasFDerivAt oph (eqv : ℝ × ℝ →L[ℝ] ℝ × ℝ) (oph.symm zw) := by
      change HasFDerivAt Φ (eqv : ℝ × ℝ →L[ℝ] ℝ × ℝ) (oph.symm zw)
      rw [heqv]
      exact ((hΦ_on.contDiffAt (hS'_open.mem_nhds hsymm_S')).differentiableAt (by simp)).hasFDerivAt
    have hcd_zw : ContDiffAt ℝ n oph (oph.symm zw) :=
      (hΦ_on.contDiffAt (hS'_open.mem_nhds hsymm_S')).of_le (by simp)
    obtain ⟨V_n, hV_n_nhds, hcd_V_n⟩ :=
      (oph.contDiffAt_symm hzw_tgt hfderiv_zw hcd_zw).contDiffOn le_rfl (by simp)
    obtain ⟨V_open, hV_sub, hVo, hzwV⟩ := _root_.mem_nhds_iff.mp hV_n_nhds
    exact ⟨V_open, hVo, hzwV, hcd_V_n.mono (inter_subset_right.trans hV_sub)⟩
  -- Pull back `M` along `t ↦ (t, 0)` to find an open interval `Ioo a b` around `u₀.1`!
  have hslice_open : IsOpen ((fun t : ℝ ↦ (t, (0 : ℝ))) ⁻¹' M) :=
    hM_open.preimage (continuous_id.prodMk continuous_const)
  have hu₀1_slice : u₀.1 ∈ (fun t : ℝ ↦ (t, (0 : ℝ))) ⁻¹' M := hpt_M
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hslice_open u₀.1 hu₀1_slice
  let a := u₀.1 - δ
  let b := u₀.1 + δ
  have hab : a < b := by dsimp [a, b]; linarith
  have hIoo_ball : Ioo a b = ball u₀.1 δ := (Real.ball_eq_Ioo u₀.1 δ).symm
  have hslice_maps : Set.MapsTo (fun t : ℝ ↦ (t, (0 : ℝ))) (Ioo a b) M := fun t ht ↦ by
    rw [hIoo_ball] at ht; exact hδ_sub ht
  let W' : Set (ℝ × ℝ) := N ∩ Prod.fst ⁻¹' Ioo a b
  have hW'_open : IsOpen W' := hN_open.inter (isOpen_Ioo.preimage continuous_fst)
  have hu₀W' : u₀ ∈ W' := ⟨hu₀N, by rw [hIoo_ball]; exact mem_ball_self hδ_pos⟩
  let U : Set ℝ² := e.symm ⁻¹' W'
  have hU_open : IsOpen U := hW'_open.preimage e.symm.continuous
  have hpU : p ∈ U := hu₀W'
  let γ : ℝ → ℝ² := fun t ↦ e (oph.symm (t, 0))
  have hγ_smooth : ContDiffOn ℝ ∞ γ (Ioo a b) :=
    e.contDiff.comp_contDiffOn
      (hsymm_smooth.comp (contDiffOn_id.prodMk contDiffOn_const) hslice_maps)
  have hΦ_γ_eq : ∀ t ∈ Ioo a b, oph.symm (t, 0) ∈ N ∧ Φ (oph.symm (t, 0)) = (t, 0) := by
    intro t ht
    have hM_mem := hslice_maps ht
    exact ⟨hM_mem.2, oph.right_inv hM_mem.1⟩
  have hγ_fst : ∀ t ∈ Ioo a b, (oph.symm (t, 0)).1 = t := fun t ht ↦
    congrArg Prod.fst (hΦ_γ_eq t ht).2
  have hγ_deriv : ∀ t ∈ Ioo a b, deriv γ t ≠ 0 := by
    intro t ht h0
    have hcd_pair : ContDiffAt ℝ ∞ (fun s : ℝ ↦ oph.symm (s, 0)) t :=
      ((hsymm_smooth.comp (contDiffOn_id.prodMk contDiffOn_const) hslice_maps).contDiffAt
        (isOpen_Ioo.mem_nhds ht))
    have hdiff_pair : DifferentiableAt ℝ (fun s : ℝ ↦ oph.symm (s, 0)) t :=
      hcd_pair.differentiableAt (by simp)
    have hfst_ev : (fun s : ℝ ↦ (oph.symm (s, 0)).1) =ᶠ[𝓝 t] id := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hγ_fst s hs
    have hdfst : HasDerivAt (fun s : ℝ ↦ (oph.symm (s, 0)).1) 1 t :=
      (hasDerivAt_id t).congr_of_eventuallyEq hfst_ev
    have hdfst' : HasDerivAt (fun s : ℝ ↦ (oph.symm (s, 0)).1)
        (deriv (fun s : ℝ ↦ oph.symm (s, 0)) t).1 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hdiff_pair.hasDerivAt
    have h1_eq : (deriv (fun s : ℝ ↦ oph.symm (s, 0)) t).1 = 1 := hdfst'.unique hdfst
    have hd_γ : HasDerivAt γ (e (deriv (fun s : ℝ ↦ oph.symm (s, 0)) t)) t :=
      (e : ℝ × ℝ →L[ℝ] ℝ²).hasFDerivAt.comp_hasDerivAt t hdiff_pair.hasDerivAt
    rw [hd_γ.deriv] at h0
    have hpair0 : deriv (fun s : ℝ ↦ oph.symm (s, 0)) t = 0 := e.injective (by simpa using h0)
    rw [hpair0] at h1_eq
    exact one_ne_zero h1_eq.symm
  have hγ_emb : Topology.IsEmbedding ((Ioo a b).domRestrict γ) := by
    let inv_map : ℝ² → ℝ := fun q ↦ (e.symm q).1
    have hcont_γ : Continuous ((Ioo a b).domRestrict γ) :=
      continuousOn_iff_continuous_domRestrict.mp hγ_smooth.continuousOn
    have hcont_inv : Continuous inv_map := continuous_fst.comp e.symm.continuous
    refine Topology.IsEmbedding.of_comp hcont_γ hcont_inv ?_
    have hcomp_val : inv_map ∘ (Ioo a b).domRestrict γ = (Subtype.val : ↥(Ioo a b) → ℝ) := by
      ext ⟨t, ht⟩
      simp [inv_map, γ, hγ_fst t ht]
    rw [hcomp_val]
    exact Topology.IsEmbedding.subtypeVal
  have hγ_img : γ '' Ioo a b = {q | g q = 0} ∩ U := by
    ext q
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨hN_t, hΦ_t⟩ := hΦ_γ_eq t ht
      have hG_t : G (oph.symm (t, 0)) = 0 := congrArg Prod.snd hΦ_t
      refine ⟨hG_t, ?_⟩
      simp only [U, W', mem_preimage, γ, e.symm_apply_apply, mem_inter_iff]
      exact ⟨hN_t, by rw [hγ_fst t ht]; exact ht⟩
    · rintro ⟨hq0, hqU⟩
      let xy := e.symm q
      have hxy_N : xy ∈ N := hqU.1
      have hxy_Ioo : xy.1 ∈ Ioo a b := hqU.2
      have hxy_src : xy ∈ oph.source := ((hN_sub hxy_N).1).2
      have hG_xy : G xy = 0 := by simpa [G, xy] using hq0
      have hΦ_xy : oph xy = (xy.1, 0) := Prod.ext rfl hG_xy
      refine ⟨xy.1, hxy_Ioo, ?_⟩
      calc γ xy.1 = e (oph.symm (oph xy)) := by rw [hΦ_xy]
        _ = e xy := by rw [oph.left_inv hxy_src]
        _ = q := e.apply_symm_apply q
  exact ⟨hp, U, a, b, γ, hU_open, hpU, hab, hγ_smooth, hγ_deriv, hγ_emb, hγ_img⟩


/-! ### 3. Outer ovals and concentric circles -/

/-- Subset `O` is an **outer oval** of `C ⊆ ℝ²` when it is a connected component of `C`, is a
Jordan curve, and lies in the unbounded exterior `(TauCeti.filledHull Q)ᶜ` of every other
connected component `Q` of `C`. -/
def IsOuterOvalOf (O C : Set ℝ²) : Prop :=
  (∃ p ∈ C, O = connectedComponentIn C p) ∧ TauCeti.IsJordanCurve O ∧
    ∀ q ∈ C, connectedComponentIn C q ≠ O → O ⊆ (TauCeti.filledHull (connectedComponentIn C q))ᶜ

/-- Definitional unfolding of `IsOuterOvalOf`. -/
theorem isOuterOvalOf_def (O C : Set ℝ²) :
    IsOuterOvalOf O C ↔
      (∃ p ∈ C, O = connectedComponentIn C p) ∧ TauCeti.IsJordanCurve O ∧
        ∀ q ∈ C, connectedComponentIn C q ≠ O →
          O ⊆ (TauCeti.filledHull (connectedComponentIn C q))ᶜ := by rfl

@[simp, grind =] theorem isOuterOvalOf_iff (O C : Set ℝ²) :
    IsOuterOvalOf O C ↔
      (∃ p ∈ C, O = connectedComponentIn C p) ∧ TauCeti.IsJordanCurve O ∧
        ∀ q ∈ C, connectedComponentIn C q ≠ O →
          O ⊆ (TauCeti.filledHull (connectedComponentIn C q))ᶜ := by rfl

/-- Compact locally smooth plane curve `C ⊆ ℝ²` **consists of `k` outer ovals**: it is compact,
locally smooth at every point, has finitely many (and exactly `k`) connected components, and every
connected component is an outer oval of `C`. -/
def ConsistsOfOuterOvals (C : Set ℝ²) (k : ℕ) : Prop :=
  IsCompact C ∧ (∀ p ∈ C, IsLocallySmoothCurveAt C p) ∧
    Finite (ConnectedComponents ↥C) ∧ Nat.card (ConnectedComponents ↥C) = k ∧
    ∀ p ∈ C, IsOuterOvalOf (connectedComponentIn C p) C

/-- Definitional unfolding of `ConsistsOfOuterOvals`. -/
theorem consistsOfOuterOvals_def (C : Set ℝ²) (k : ℕ) :
    ConsistsOfOuterOvals C k ↔
      IsCompact C ∧ (∀ p ∈ C, IsLocallySmoothCurveAt C p) ∧
        Finite (ConnectedComponents ↥C) ∧ Nat.card (ConnectedComponents ↥C) = k ∧
        ∀ p ∈ C, IsOuterOvalOf (connectedComponentIn C p) C := by rfl

@[simp, grind =] theorem consistsOfOuterOvals_iff (C : Set ℝ²) (k : ℕ) :
    ConsistsOfOuterOvals C k ↔
      IsCompact C ∧ (∀ p ∈ C, IsLocallySmoothCurveAt C p) ∧
        Finite (ConnectedComponents ↥C) ∧ Nat.card (ConnectedComponents ↥C) = k ∧
        ∀ p ∈ C, IsOuterOvalOf (connectedComponentIn C p) C := by rfl

private lemma subtype_val_image_preimage_eq {X : Type*} {C S : Set X} (h : S ⊆ C) :
    (Subtype.val : ↥C → X) '' (Subtype.val ⁻¹' S) = S := by
  rw [Subtype.image_preimage_coe, inter_eq_right.mpr h]

private lemma isConnected_preimage_subtype {X : Type*} [TopologicalSpace X] {C S : Set X}
    (hsub : S ⊆ C) (hconn : IsConnected S) :
    IsConnected ((Subtype.val : ↥C → X) ⁻¹' S) := by
  have himg := subtype_val_image_preimage_eq hsub
  obtain ⟨x, hx⟩ := hconn.nonempty
  refine ⟨⟨⟨x, hsub hx⟩, hx⟩, Topology.IsInducing.subtypeVal.isPreconnected_image.mp ?_⟩
  rw [himg]
  exact hconn.isPreconnected

/-- Constructor for `ConsistsOfOuterOvals`: if `C = ⋃ i : Fin k, O i` is a locally smooth union of
`k` Jordan curves whose filled hulls are pairwise disjoint, then `ConsistsOfOuterOvals C k`. -/
theorem consistsOfOuterOvals_of_disjoint_filledHull {C : Set ℝ²} {k : ℕ} {O : Fin k → Set ℝ²}
    (hsm : ∀ p ∈ C, IsLocallySmoothCurveAt C p)
    (hJ : ∀ i, TauCeti.IsJordanCurve (O i))
    (hdisj : Pairwise fun i j ↦ Disjoint (TauCeti.filledHull (O i)) (TauCeti.filledHull (O j)))
    (hC : C = ⋃ i, O i) :
    ConsistsOfOuterOvals C k := by
  have hO_compact : ∀ i, IsCompact (O i) := fun i ↦ (hJ i).isCompact
  have hO_closed : ∀ i, IsClosed (O i) := fun i ↦ (hO_compact i).isClosed
  have hO_conn : ∀ i, IsConnected (O i) := fun i ↦ (hJ i).isConnected
  have hO_disj : Pairwise fun i j ↦ Disjoint (O i) (O j) := fun i j hij ↦
    (hdisj hij).mono TauCeti.subset_filledHull TauCeti.subset_filledHull
  have hC_compact : IsCompact C := by
    rw [hC]; exact isCompact_iUnion hO_compact
  let U : Fin k → Set ↥C := fun i ↦ Subtype.val ⁻¹' O i
  have hU_closed : ∀ i, IsClosed (U i) := fun i ↦ (hO_closed i).preimage continuous_subtype_val
  have hU_disj : Pairwise (Disjoint on U) := fun i j hij ↦
    (hO_disj hij).preimage Subtype.val
  have hU_union : ⋃ i, U i = univ := by
    ext ⟨x, hx⟩
    simp only [mem_iUnion, U, mem_preimage, mem_univ, iff_true]
    rwa [hC, mem_iUnion] at hx
  have hU_conn : ∀ i, IsConnected (U i) := fun i ↦
    isConnected_preimage_subtype (by rw [hC]; exact subset_iUnion O i) (hO_conn i)
  have hU_clopen : ∀ i, IsClopen (U i) :=
    TauCeti.isClopen_of_finite_pairwiseDisjoint_closed_cover hU_closed hU_disj hU_union
  have hcomp_eq : ∀ (i : Fin k) {p : ℝ²}, p ∈ O i → connectedComponentIn C p = O i := by
    intro i p hp
    have hpC : p ∈ C := by rw [hC]; exact mem_iUnion.mpr ⟨i, hp⟩
    rw [connectedComponentIn_eq_image hpC]
    have hsub_u : connectedComponent (⟨p, hpC⟩ : ↥C) = U i := by
      refine Subset.antisymm ((hU_clopen i).connectedComponent_subset hp) ?_
      exact (hU_conn i).isPreconnected.subset_connectedComponent hp
    rw [hsub_u]
    exact subtype_val_image_preimage_eq (by rw [hC]; exact subset_iUnion O i)
  have hcard : Nat.card (ConnectedComponents ↥C) = k := by
    simpa using TauCeti.natCard_connectedComponents_eq_of_iUnion_eq_univ
      hU_closed hU_disj hU_union hU_conn
  have hfin : Finite (ConnectedComponents ↥C) := by
    have hclopen := hU_clopen
    have (i : Fin k) : Unique (ConnectedComponents (U i)) :=
      have := isPreconnected_iff_preconnectedSpace.1 (hU_conn i).isPreconnected
      have := (hU_conn i).nonempty.to_subtype
      uniqueOfSubsingleton (ConnectedComponents.mk (Classical.arbitrary _))
    exact Finite.of_equiv _ ((ConnectedComponents.equivOfIsClopen hclopen hU_disj hU_union).trans
      (Equiv.sigmaUnique (Fin k) _)).symm
  refine ⟨hC_compact, hsm, hfin, hcard, fun p hp ↦ ?_⟩
  have hp_u : p ∈ ⋃ i, O i := hC ▸ hp
  obtain ⟨i, hpi⟩ := mem_iUnion.mp hp_u
  have hcomp_p : connectedComponentIn C p = O i := hcomp_eq i hpi
  rw [hcomp_p]
  refine ⟨⟨p, hp, hcomp_p.symm⟩, hJ i, fun q hq hne ↦ ?_⟩
  obtain ⟨j, hqj⟩ := mem_iUnion.mp (hC ▸ hq)
  rw [hcomp_eq j hqj] at hne ⊢
  have hij : i ≠ j := fun h ↦ hne (h ▸ rfl)
  intro x hx hx_hull
  exact Disjoint.le_bot (hdisj hij) ⟨TauCeti.subset_filledHull hx, hx_hull⟩

/-- Planar set `C ⊆ ℝ²` is **formed by `k` concentric circles** when there exist a center `c ∈ ℝ²`
and strictly increasing positive radii `r : Fin k → ℝ` with `C = ⋃ i, Metric.sphere c (r i)`. -/
def IsFormedByConcentricCircles (C : Set ℝ²) (k : ℕ) : Prop :=
  ∃ (c : ℝ²) (r : Fin k → ℝ), StrictMono r ∧ (∀ i, 0 < r i) ∧ C = ⋃ i, sphere c (r i)

/-- Definitional unfolding of `IsFormedByConcentricCircles`. -/
theorem isFormedByConcentricCircles_def (C : Set ℝ²) (k : ℕ) :
    IsFormedByConcentricCircles C k ↔
      ∃ (c : ℝ²) (r : Fin k → ℝ), StrictMono r ∧ (∀ i, 0 < r i) ∧ C = ⋃ i, sphere c (r i) := by
  rfl

@[simp, grind =] theorem isFormedByConcentricCircles_iff (C : Set ℝ²) (k : ℕ) :
    IsFormedByConcentricCircles C k ↔
      ∃ (c : ℝ²) (r : Fin k → ℝ), StrictMono r ∧ (∀ i, 0 < r i) ∧ C = ⋃ i, sphere c (r i) := by
  rfl

private noncomputable def fin2LinearIsometryEquivComplex : ℝ² ≃ₗᵢ[ℝ] ℂ :=
  LinearEquiv.isometryOfInner
    { toFun := fun p ↦ ⟨p 0, p 1⟩
      invFun := fun z ↦ toLp 2 ![z.re, z.im]
      left_inv := fun p ↦ by ext i; fin_cases i <;> simp
      right_inv := fun z ↦ Complex.ext rfl rfl
      map_add' := fun p q ↦ Complex.ext (by simp) (by simp)
      map_smul' := fun c p ↦ Complex.ext (by simp) (by simp) }
    fun p q ↦ by
      simp [EuclideanSpace.inner_eq_star_dotProduct, Complex.inner, mul_comm]

/-- Every Euclidean circle `Metric.sphere c r` of positive radius in `ℝ²` is a Jordan curve. -/
theorem isJordanCurve_sphere_fin2 {c : ℝ²} {r : ℝ} (hr : 0 < r) :
    TauCeti.IsJordanCurve (sphere c r) := by
  let e := fin2LinearIsometryEquivComplex
  rw [← TauCeti.isJordanCurve_image_homeomorph_iff e.toHomeomorph]
  have himg : e.toHomeomorph '' sphere c r = sphere (e c) r := e.toIsometryEquiv.image_sphere c r
  rw [himg]
  exact TauCeti.isJordanCurve_sphere (e c) hr

/-- A curve formed by `k` concentric circles is compact. -/
theorem IsFormedByConcentricCircles.isCompact {C : Set ℝ²} {k : ℕ}
    (h : IsFormedByConcentricCircles C k) : IsCompact C := by
  obtain ⟨c, r, _, _, rfl⟩ := h
  exact isCompact_iUnion fun i ↦ isCompact_sphere c (r i)

/-- A curve formed by `k` concentric circles has finitely many connected components, and their
cardinality is `k`. -/
theorem IsFormedByConcentricCircles.finite_and_natCard_connectedComponents {C : Set ℝ²} {k : ℕ}
    (h : IsFormedByConcentricCircles C k) :
    Finite (ConnectedComponents ↥C) ∧ Nat.card (ConnectedComponents ↥C) = k := by
  obtain ⟨c, r, hmono, hr_pos, hC⟩ := h
  have hdisj : Pairwise fun i j ↦ Disjoint (sphere c (r i)) (sphere c (r j)) := by
    intro i j hij
    rw [disjoint_left]
    intro x hxi hxj
    rw [mem_sphere] at hxi hxj
    exact hij (hmono.injective (hxi.symm.trans hxj))
  let U : Fin k → Set ↥C := fun i ↦ Subtype.val ⁻¹' sphere c (r i)
  have hU_closed : ∀ i, IsClosed (U i) := fun i ↦ isClosed_sphere.preimage continuous_subtype_val
  have hU_disj : Pairwise (Disjoint on U) := fun i j hij ↦ (hdisj hij).preimage Subtype.val
  have hU_union : ⋃ i, U i = univ := by
    ext ⟨x, hx⟩
    simp only [mem_iUnion, U, mem_preimage, mem_univ, iff_true]
    rwa [hC, mem_iUnion] at hx
  have hU_conn : ∀ i, IsConnected (U i) := fun i ↦
    isConnected_preimage_subtype
      (by rw [hC]; exact subset_iUnion (fun j ↦ sphere c (r j)) i)
      ((isJordanCurve_sphere_fin2 (hr_pos i)).isConnected)
  have hU_clopen := TauCeti.isClopen_of_finite_pairwiseDisjoint_closed_cover
    hU_closed hU_disj hU_union
  have (i : Fin k) : Unique (ConnectedComponents (U i)) :=
    have := isPreconnected_iff_preconnectedSpace.1 (hU_conn i).isPreconnected
    have := (hU_conn i).nonempty.to_subtype
    uniqueOfSubsingleton (ConnectedComponents.mk (Classical.arbitrary _))
  refine ⟨Finite.of_equiv _ ((ConnectedComponents.equivOfIsClopen hU_clopen hU_disj hU_union).trans
      (Equiv.sigmaUnique (Fin k) _)).symm, ?_⟩
  simpa using TauCeti.natCard_connectedComponents_eq_of_iUnion_eq_univ
    hU_closed hU_disj hU_union hU_conn

private lemma one_lt_rank_fin2 : 1 < Module.rank ℝ ℝ² := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

/-- For a union `C = ⋃ i : Fin k, Metric.sphere c (r i)` of concentric circles of positive radii,
the exterior `(TauCeti.filledHull C)ᶜ` is connected, unbounded, and coincides with the region
`{p | ∀ i, r i < dist p c}`. -/
theorem compl_filledHull_concentricCircles_eq {k : ℕ} (c : ℝ²) (r : Fin k → ℝ)
    (hr : ∀ i, 0 < r i) :
    (TauCeti.filledHull (⋃ i, sphere c (r i)))ᶜ = {p | ∀ i, r i < dist p c} ∧
      IsConnected (TauCeti.filledHull (⋃ i, sphere c (r i)))ᶜ ∧
      ¬ Bornology.IsBounded (TauCeti.filledHull (⋃ i, sphere c (r i)))ᶜ := by
  set C : Set ℝ² := ⋃ i, sphere c (r i)
  have hC_compact : IsCompact C := isCompact_iUnion fun i ↦ isCompact_sphere c (r i)
  have hC_bdd : Bornology.IsBounded C := hC_compact.isBounded
  have hconn : IsConnected (TauCeti.filledHull C)ᶜ :=
    TauCeti.isConnected_compl_filledHull one_lt_rank_fin2 hC_bdd
  have hunbdd : ¬ Bornology.IsBounded (TauCeti.filledHull C)ᶜ := by
    intro hbdd
    have huniv : Bornology.IsBounded (univ : Set ℝ²) := by
      rw [← union_compl_self (TauCeti.filledHull C)]
      exact (TauCeti.isBounded_filledHull.mpr hC_bdd).union hbdd
    exact NormedSpace.unbounded_univ ℝ ℝ² huniv
  refine ⟨Subset.antisymm (fun p hp i ↦ ?_) (fun p hp ↦ ?_), hconn, hunbdd⟩
  · have hp_not : p ∉ TauCeti.filledHull (sphere c (r i)) := fun h ↦
      hp (TauCeti.filledHull_mono (subset_iUnion _ i) h)
    rw [TauCeti.filledHull_sphere c (hr i).le, mem_closedBall, not_le] at hp_not
    exact hp_not
  · cases isEmpty_or_nonempty (Fin k) with
    | inl hempty =>
      have hC_emp : C = ∅ := by simp [C]
      simp [hC_emp]
    | inr hne =>
      let R := Finset.univ.sup' Finset.univ_nonempty r
      have hhull_sub : TauCeti.filledHull C ⊆ closedBall c R := by
        have hsub_ball : C ⊆ closedBall c R := fun q hq ↦ by
          obtain ⟨i, hqi⟩ := mem_iUnion.mp hq
          rw [mem_closedBall, mem_sphere.mp hqi]
          exact Finset.le_sup' r (Finset.mem_univ i)
        calc TauCeti.filledHull C
            ⊆ closedConvexHull ℝ C :=
              TauCeti.filledHull_subset_closedConvexHull
                ((isJordanCurve_sphere_fin2 (hr hne.some)).nonempty.mono
                  (subset_iUnion _ hne.some))
          _ ⊆ closedBall c R :=
              closedConvexHull_min hsub_ball (convex_closedBall c R) isClosed_closedBall
      intro hp_hull
      have hdist_le : dist p c ≤ R := mem_closedBall.mp (hhull_sub hp_hull)
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty r
      have hlt : R < dist p c := by
        change Finset.univ.sup' Finset.univ_nonempty r < dist p c
        rw [hi₀]
        exact hp i₀
      linarith


end

end Papers.arxiv_1306_3483
