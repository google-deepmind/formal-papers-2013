module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Haltmeier, "Exact reconstruction
   formulas for a Radon transform over cones", arXiv:1310.0239 (v1, arXiv:1310.0239v1),
   https://arxiv.org/abs/1310.0239, DOI: https://doi.org/10.1088/0266-5611/30/3/035001. Original
   paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The Conical Radon Transform on Smooth Compactly Supported Functions

This module defines the open upper half-space `ℝ^{d - 1} × (0, ∞)` and the conical Radon
transform `conicalRadon d p f` for smooth compactly supported test functions
`f : 𝓓(upperHalfSpace d, ℝ)` from Haltmeier (`arXiv:1310.0239v1`), proves its basic algebraic
properties, integrability, compact slice support, `C^∞` smoothness on `ℝ^{d - 1} × (0, π / 2)`,
the radial-weight reduction to order `p = 0`, and a non-vacuity positivity witness for all `d ≥ 2`.

## Main declarations

* `Papers.arxiv_1310_0239.upperHalfSpace`: the open upper half-space `ℝ^{d - 1} × (0, ∞)`, with
  `upperHalfSpace_def` and `mem_upperHalfSpace`.
* `Papers.arxiv_1310_0239.rpowMulTestFun`: the multiplication operator `(x, y) ↦ y ^ α * f(x, y)`
  on `𝓓(upperHalfSpace d, ℝ)`, with algebraic and support API lemmas.
* `Papers.arxiv_1310_0239.exists_tsupport_subset_closedBall_prod_Icc`: compact box support
  extraction inside `upperHalfSpace d`.
* `Papers.arxiv_1310_0239.conicalRadon`: the conical Radon transform `ℛ^{(p)} f (u, θ)`, with
  `conicalRadon_def`, `conicalRadon_zero`, `conicalRadon_add`, and `conicalRadon_smul`.
* `Papers.arxiv_1310_0239.integrable_conicalRadon_sphere`,
  `Papers.arxiv_1310_0239.integrableOn_conicalRadon_Ioi`,
  `Papers.arxiv_1310_0239.conicalRadon_eq_setIntegral_Ioc`: integrability and compact radial
  interval reduction.
* `Papers.arxiv_1310_0239.contDiffOn_conicalRadon`,
  `Papers.arxiv_1310_0239.contDiff_conicalRadon_left`,
  `Papers.arxiv_1310_0239.tsupport_conicalRadon_left_subset_closedBall`,
  `Papers.arxiv_1310_0239.hasCompactSupport_conicalRadon_left`: `C^∞` smoothness and compact
  spatial support for fixed opening angle.
* `Papers.arxiv_1310_0239.conicalRadon_eq_cos_rpow_mul`: relation between `ℛ^{(p)}` and
  `ℛ^{(0)}`.
* `Papers.arxiv_1310_0239.exists_conicalRadon_pos`: positivity witness on a smooth product bump
  for every `d ≥ 2` and `p ∈ ℝ`.

## Source correspondence

Source: Markus Haltmeier, `arXiv:1310.0239v1` (`cone.tex`).

* Eq. (1.1) (`eq:C-radon`, `cone.tex:140-146`): `conicalRadon`.
* Lemma 2.1 / Eq. (2.1) (`lem:munu`, `eq:munu`, `cone.tex:442-477`): `conicalRadon_eq_cos_rpow_mul`.
-/

public section

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff Distributions Real

namespace Papers.arxiv_1310_0239

section UpperHalfSpace

/-- The open upper half-space `ℝ^{d - 1} × (0, ∞)` (`cone.tex:136`) serving as the domain of
test functions for the conical Radon transform. -/
@[expose] def upperHalfSpace (d : ℕ) :
    TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (d - 1)) × ℝ) :=
  ⟨{p | 0 < p.2}, isOpen_lt continuous_const continuous_snd⟩

/-- Unfolding equation for `upperHalfSpace`. -/
theorem upperHalfSpace_def (d : ℕ) :
    upperHalfSpace d = ⟨{p | 0 < p.2}, isOpen_lt continuous_const continuous_snd⟩ := by
  unfold upperHalfSpace
  rfl

/-- Membership characterization for `upperHalfSpace`. -/
@[simp, grind =]
theorem mem_upperHalfSpace {d : ℕ} (p : EuclideanSpace ℝ (Fin (d - 1)) × ℝ) :
    p ∈ upperHalfSpace d ↔ 0 < p.2 := by
  unfold upperHalfSpace
  rfl

end UpperHalfSpace

section RpowMulTestFun

/-- Multiplication of a test function on the upper half-space by the vertical power
`(x, y) ↦ y ^ α`, preserving `C^∞` smoothness and compact support inside `upperHalfSpace d`. -/
noncomputable def rpowMulTestFun {d : ℕ} (α : ℝ) (f : 𝓓(upperHalfSpace d, ℝ)) :
    𝓓(upperHalfSpace d, ℝ) where
  toFun p := p.2 ^ α * f p
  contDiff' := by
    rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hq : 0 < q.2
    · have hpow : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin (d - 1)) × ℝ ↦ x.2 ^ α) q :=
        contDiffAt_snd.rpow_const_of_ne hq.ne'
      exact hpow.mul f.contDiff.contDiffAt
    · have hq' : q ∉ (upperHalfSpace d : Set _) := hq
      have hnot : q ∉ tsupport f := fun h ↦ hq' (f.tsupport_subset h)
      have hev : (fun x : EuclideanSpace ℝ (Fin (d - 1)) × ℝ ↦ x.2 ^ α * f x) =ᶠ[𝓝 q] 0 := by
        have hzero : f =ᶠ[𝓝 q] 0 := by
          filter_upwards [(isClosed_tsupport ⇑f).isOpen_compl.mem_nhds hnot] with x hx
          exact image_eq_zero_of_notMem_tsupport hx
        filter_upwards [hzero] with x hx
        simp [hx]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  hasCompactSupport' := f.hasCompactSupport.mul_left
  tsupport_subset' :=
    Subset.trans (tsupport_mul_subset_right (f := fun p ↦ p.2 ^ α) (g := ⇑f)) f.tsupport_subset

/-- Pointwise evaluation of `rpowMulTestFun`. -/
@[simp, grind =]
theorem rpowMulTestFun_apply {d : ℕ} (α : ℝ) (f : 𝓓(upperHalfSpace d, ℝ))
    (p : EuclideanSpace ℝ (Fin (d - 1)) × ℝ) :
    rpowMulTestFun α f p = p.2 ^ α * f p := by
  unfold rpowMulTestFun
  rfl

/-- Outside the open upper half-space, `rpowMulTestFun α f` vanishes. -/
theorem rpowMulTestFun_apply_of_nonpos {d : ℕ} (α : ℝ) (f : 𝓓(upperHalfSpace d, ℝ))
    {p : EuclideanSpace ℝ (Fin (d - 1)) × ℝ} (hp : p.2 ≤ 0) :
    rpowMulTestFun α f p = 0 := by
  have hp' : p ∉ (upperHalfSpace d : Set _) := not_lt.mpr hp
  simp [rpowMulTestFun_apply, f.zero_on_compl hp']

/-- Multiplying by `y ^ 0` acts as the identity on `𝓓(upperHalfSpace d, ℝ)`. -/
@[simp]
theorem rpowMulTestFun_zero_order {d : ℕ} (f : 𝓓(upperHalfSpace d, ℝ)) :
    rpowMulTestFun 0 f = f := by
  ext p
  simp

/-- `rpowMulTestFun α` maps `0` to `0`. -/
@[simp]
theorem rpowMulTestFun_zero {d : ℕ} (α : ℝ) :
    rpowMulTestFun α (0 : 𝓓(upperHalfSpace d, ℝ)) = 0 := by
  ext p
  simp

/-- Additivity of `rpowMulTestFun α`. -/
theorem rpowMulTestFun_add {d : ℕ} (α : ℝ) (f g : 𝓓(upperHalfSpace d, ℝ)) :
    rpowMulTestFun α (f + g) = rpowMulTestFun α f + rpowMulTestFun α g := by
  ext p
  simp [mul_add]

/-- Scalar homogeneity of `rpowMulTestFun α`. -/
theorem rpowMulTestFun_smul {d : ℕ} (α c : ℝ) (f : 𝓓(upperHalfSpace d, ℝ)) :
    rpowMulTestFun α (c • f) = c • rpowMulTestFun α f := by
  ext p
  simp [mul_left_comm]

/-- Composition law for `rpowMulTestFun`. -/
theorem rpowMulTestFun_rpowMulTestFun {d : ℕ} (α β : ℝ) (f : 𝓓(upperHalfSpace d, ℝ)) :
    rpowMulTestFun α (rpowMulTestFun β f) = rpowMulTestFun (α + β) f := by
  ext p
  by_cases hp : 0 < p.2
  · simp [Real.rpow_add hp, mul_assoc]
  · have hp' : p.2 ≤ 0 := le_of_not_gt hp
    simp [rpowMulTestFun_apply_of_nonpos _ _ hp']

/-- The topological support of `rpowMulTestFun α f` is contained in that of `f`. -/
theorem tsupport_rpowMulTestFun_subset {d : ℕ} (α : ℝ) (f : 𝓓(upperHalfSpace d, ℝ)) :
    tsupport (rpowMulTestFun α f) ⊆ tsupport f :=
  tsupport_mul_subset_right (f := fun p ↦ p.2 ^ α) (g := ⇑f)

end RpowMulTestFun

section BoxSupport

/-- Every test function on `upperHalfSpace d` has topological support contained in a compact
cylinder `closedBall 0 R ×ˢ Icc ymin ymax` with `R > 0` and `0 < ymin ≤ ymax`. -/
theorem exists_tsupport_subset_closedBall_prod_Icc {d : ℕ} (f : 𝓓(upperHalfSpace d, ℝ)) :
    ∃ R > (0 : ℝ), ∃ ymin > (0 : ℝ), ∃ ymax : ℝ, ymin ≤ ymax ∧
      tsupport f ⊆ closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) R ×ˢ Icc ymin ymax := by
  by_cases hne : (tsupport f).Nonempty
  · have hK : IsCompact (tsupport f) := f.hasCompactSupport
    obtain ⟨R, hR⟩ := (hK.image continuous_fst).isBounded.subset_closedBall 0
    obtain ⟨ymin, hymin_mem, hymin_least⟩ :=
      (hK.image continuous_snd).exists_isLeast (hne.image Prod.snd)
    obtain ⟨ymax, hymax_mem, hymax_greatest⟩ :=
      (hK.image continuous_snd).exists_isGreatest (hne.image Prod.snd)
    obtain ⟨p_min, hp_min, rfl⟩ := hymin_mem
    have hp_min_pos : 0 < p_min.2 := f.tsupport_subset hp_min
    refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), p_min.2, hp_min_pos,
      ymax, hymin_least hymax_mem, fun p hp ↦ ⟨?_, ?_, ?_⟩⟩
    · exact closedBall_subset_closedBall (le_max_left R 1) (hR (mem_image_of_mem Prod.fst hp))
    · exact hymin_least (mem_image_of_mem Prod.snd hp)
    · exact hymax_greatest (mem_image_of_mem Prod.snd hp)
  · rw [not_nonempty_iff_eq_empty] at hne
    refine ⟨1, zero_lt_one, 1, zero_lt_one, 1, le_rfl, ?_⟩
    simp [hne]

end BoxSupport

section ConicalRadon

/-- Eq. (1.1) (`eq:C-radon`, `cone.tex:140-146`): the conical Radon transform `ℛ^{(p)} f (u, θ)` of
a test function `f` on `upperHalfSpace d`, integrating `f` over the one-sided cone with vertex
`(u, 0)`, axis `e_d`, half-opening angle `θ`, and radial weight `s ^ (-p)`. -/
noncomputable def conicalRadon (d : ℕ) (p : ℝ) (f : 𝓓(upperHalfSpace d, ℝ))
    (u : EuclideanSpace ℝ (Fin (d - 1))) (θ : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), s ^ (-p) * (s * Real.sin θ) ^ (d - 2) *
    ∫ n : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
      f (u + (s * Real.sin θ) • (n : EuclideanSpace ℝ (Fin (d - 1))), s * Real.cos θ)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))).toSphere

/-- Unfolding equation for `conicalRadon`. -/
theorem conicalRadon_def (d : ℕ) (p : ℝ) (f : 𝓓(upperHalfSpace d, ℝ))
    (u : EuclideanSpace ℝ (Fin (d - 1))) (θ : ℝ) :
    conicalRadon d p f u θ =
      ∫ s in Ioi (0 : ℝ), s ^ (-p) * (s * Real.sin θ) ^ (d - 2) *
        ∫ n : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
          f (u + (s * Real.sin θ) • (n : EuclideanSpace ℝ (Fin (d - 1))), s * Real.cos θ)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))).toSphere := by
  unfold conicalRadon
  rfl

/-- The conical Radon transform of the zero test function vanishes. -/
@[simp]
theorem conicalRadon_zero (d : ℕ) (p : ℝ) (u : EuclideanSpace ℝ (Fin (d - 1))) (θ : ℝ) :
    conicalRadon d p (0 : 𝓓(upperHalfSpace d, ℝ)) u θ = 0 := by
  simp [conicalRadon]

/-- Scalar homogeneity of the conical Radon transform. -/
theorem conicalRadon_smul {d : ℕ} (p c : ℝ) (f : 𝓓(upperHalfSpace d, ℝ))
    (u : EuclideanSpace ℝ (Fin (d - 1))) (θ : ℝ) :
    conicalRadon d p (c • f) u θ = c * conicalRadon d p f u θ := by
  simp only [conicalRadon_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, integral_const_mul]
  have h : (fun s : ℝ ↦ s ^ (-p) * (s * Real.sin θ) ^ (d - 2) *
      (c * ∫ n : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
        f (u + (s * Real.sin θ) • (n : EuclideanSpace ℝ (Fin (d - 1))), s * Real.cos θ)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))).toSphere)) =
      fun s : ℝ ↦ c * (s ^ (-p) * (s * Real.sin θ) ^ (d - 2) *
        ∫ n : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
          f (u + (s * Real.sin θ) • (n : EuclideanSpace ℝ (Fin (d - 1))), s * Real.cos θ)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))).toSphere) := by
    funext s
    ring
  rw [h, integral_const_mul]

/-- The inner sphere integrand of `conicalRadon` is integrable with respect to the surface measure
`(volume).toSphere` for all `f`, `u`, `s`, and `θ`. -/
theorem integrable_conicalRadon_sphere {d : ℕ} (f : 𝓓(upperHalfSpace d, ℝ))
    (u : EuclideanSpace ℝ (Fin (d - 1))) (s θ : ℝ) :
    Integrable (fun n : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1 ↦
      f (u + (s * Real.sin θ) • (n : EuclideanSpace ℝ (Fin (d - 1))), s * Real.cos θ))
        (volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))).toSphere := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hcont : Continuous (fun n : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1 ↦
      f (u + (s * Real.sin θ) • (n : EuclideanSpace ℝ (Fin (d - 1))), s * Real.cos θ)) := by
    fun_prop
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma contDiff_conicalRadon_sphere_integral {d : ℕ} (f : 𝓓(upperHalfSpace d, ℝ)) :
    ContDiff ℝ ∞ (fun q : (EuclideanSpace ℝ (Fin (d - 1)) × ℝ) × ℝ ↦
      ∫ n : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
        f (q.1.1 + (q.2 * Real.sin q.1.2) • (n : EuclideanSpace ℝ (Fin (d - 1))),
          q.2 * Real.cos q.1.2)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))).toSphere) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let σ : Measure E := (volume : Measure E).toSphere.map Subtype.val
  let Φ : ((E × ℝ) × ℝ) → E → ℝ := fun q n ↦
    f (q.1.1 + (q.2 * Real.sin q.1.2) • n, q.2 * Real.cos q.1.2)
  have hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ.uncurry := by
    refine f.contDiff.comp ?_
    refine ContDiff.prodMk ?_ ?_
    · exact contDiff_fst.fst.fst.add
        ((contDiff_fst.snd.mul (Real.contDiff_sin.comp contDiff_fst.fst.snd)).smul contDiff_snd)
    · exact contDiff_fst.snd.mul (Real.contDiff_cos.comp contDiff_fst.fst.snd)
  have hσ_null : σ (sphere (0 : E) 1)ᶜ = 0 := by
    rw [Measure.map_apply measurable_subtype_coe isClosed_sphere.measurableSet.compl]
    have hempty : Subtype.val ⁻¹' (sphere (0 : E) 1)ᶜ = (∅ : Set (sphere (0 : E) 1)) := by
      ext n
      simp
    rw [hempty, measure_empty]
  have hσ_ne_top : σ (sphere (0 : E) 1) ≠ ⊤ := by
    rw [Measure.map_apply measurable_subtype_coe isClosed_sphere.measurableSet]
    exact measure_ne_top _ _
  have hparam : ContDiff ℝ (⊤ : ℕ∞) (fun q ↦ ∫ n in sphere (0 : E) 1, Φ q n ∂σ) :=
    hΦ.parametric_integral (isCompact_sphere (0 : E) 1) Subset.rfl hσ_ne_top
  have heq : (fun q : (E × ℝ) × ℝ ↦ ∫ n : sphere (0 : E) 1, Φ q (n : E)
      ∂(volume : Measure E).toSphere) = fun q ↦ ∫ n in sphere (0 : E) 1, Φ q n ∂σ := by
    funext q
    have hcont : Continuous (Φ q) := by
      dsimp only [Φ]
      fun_prop
    have hmeas : AEStronglyMeasurable (Φ q) σ := hcont.aestronglyMeasurable
    have hcompl : ∀ᵐ n ∂σ, n ∉ sphere (0 : E) 1 → Φ q n = 0 := by
      have hae : ∀ᵐ n ∂σ, n ∈ sphere (0 : E) 1 := by
        rw [ae_iff]
        exact hσ_null
      filter_upwards [hae] with n hn hnot
      exact False.elim (hnot hn)
    rw [setIntegral_eq_integral_of_ae_compl_eq_zero hcompl,
      integral_map measurable_subtype_coe.aemeasurable hmeas]
  rw [heq]
  exact hparam

private lemma continuous_conicalRadon_sphere_integral {d : ℕ} (f : 𝓓(upperHalfSpace d, ℝ))
    (u : EuclideanSpace ℝ (Fin (d - 1))) (θ : ℝ) :
    Continuous (fun s : ℝ ↦
      ∫ n : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
        f (u + (s * Real.sin θ) • (n : EuclideanSpace ℝ (Fin (d - 1))), s * Real.cos θ)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))).toSphere) :=
  (contDiff_conicalRadon_sphere_integral f).continuous.comp
    ((continuous_const (y := (u, θ))).prodMk continuous_id :
      Continuous fun s : ℝ ↦ ((u, θ), s))

private lemma integrableOn_conicalRadon_Ioi_of_cos_pos {d : ℕ} (p : ℝ)
    (f : 𝓓(upperHalfSpace d, ℝ)) (u : EuclideanSpace ℝ (Fin (d - 1))) {θ : ℝ}
    (hcos : 0 < Real.cos θ) :
    IntegrableOn (fun s : ℝ ↦ s ^ (-p) * (s * Real.sin θ) ^ (d - 2) *
      ∫ n : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
        f (u + (s * Real.sin θ) • (n : EuclideanSpace ℝ (Fin (d - 1))), s * Real.cos θ)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))).toSphere) (Ioi (0 : ℝ)) := by
  obtain ⟨R, _, ymin, hymin, ymax, _, hsupp⟩ := exists_tsupport_subset_closedBall_prod_Icc f
  let K : Set ℝ := Icc (ymin / Real.cos θ) (ymax / Real.cos θ)
  let g : ℝ → ℝ := fun s ↦ s ^ (-p) * (s * Real.sin θ) ^ (d - 2) *
    ∫ n : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
      f (u + (s * Real.sin θ) • (n : EuclideanSpace ℝ (Fin (d - 1))), s * Real.cos θ)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))).toSphere
  have hg_cont : ContinuousOn g K := by
    have hpow : ContinuousOn (fun s : ℝ ↦ s ^ (-p)) K := by
      refine ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl ?_
      have hpos : 0 < ymin / Real.cos θ := div_pos hymin hcos
      exact (lt_of_lt_of_le hpos hs.1).ne'
    have hsin : Continuous (fun s : ℝ ↦ (s * Real.sin θ) ^ (d - 2)) :=
      (continuous_id.mul continuous_const).pow (d - 2)
    have hsphere : Continuous (fun s : ℝ ↦
        ∫ n : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
          f (u + (s * Real.sin θ) • (n : EuclideanSpace ℝ (Fin (d - 1))), s * Real.cos θ)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))).toSphere) :=
      continuous_conicalRadon_sphere_integral f u θ
    exact (hpow.mul hsin.continuousOn).mul hsphere.continuousOn
  have hg_int_K : IntegrableOn g K := hg_cont.integrableOn_Icc
  refine hg_int_K.of_forall_sdiff_eq_zero measurableSet_Ioi fun s hs ↦ ?_
  have hzero : ∀ n : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
      f (u + (s * Real.sin θ) • (n : EuclideanSpace ℝ (Fin (d - 1))), s * Real.cos θ) = 0 := by
    intro n
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hbox := hsupp hmem
    have hcos_mem : s * Real.cos θ ∈ Icc ymin ymax := hbox.2
    apply hs.2
    exact ⟨(div_le_iff₀ hcos).mpr hcos_mem.1, (le_div_iff₀ hcos).mpr hcos_mem.2⟩
  simp [g, hzero]

/-- For every `θ ∈ (0, π / 2)`, the outer integrand of `conicalRadon` is integrable on `(0, ∞)`. -/
theorem integrableOn_conicalRadon_Ioi {d : ℕ} (p : ℝ) (f : 𝓓(upperHalfSpace d, ℝ))
    (u : EuclideanSpace ℝ (Fin (d - 1))) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (π / 2)) :
    IntegrableOn (fun s : ℝ ↦ s ^ (-p) * (s * Real.sin θ) ^ (d - 2) *
      ∫ n : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
        f (u + (s * Real.sin θ) • (n : EuclideanSpace ℝ (Fin (d - 1))), s * Real.cos θ)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))).toSphere) (Ioi (0 : ℝ)) :=
  integrableOn_conicalRadon_Ioi_of_cos_pos p f u
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩)

/-- Additivity of the conical Radon transform in the test function `f`. -/
theorem conicalRadon_add {d : ℕ} (p : ℝ) (f g : 𝓓(upperHalfSpace d, ℝ))
    (u : EuclideanSpace ℝ (Fin (d - 1))) (θ : ℝ) :
    conicalRadon d p (f + g) u θ = conicalRadon d p f u θ + conicalRadon d p g u θ := by
  by_cases hcos : 0 < Real.cos θ
  · have hf := integrableOn_conicalRadon_Ioi_of_cos_pos p f u hcos
    have hg := integrableOn_conicalRadon_Ioi_of_cos_pos p g u hcos
    simp only [conicalRadon_def]
    have hsplit : (fun s : ℝ ↦ s ^ (-p) * (s * Real.sin θ) ^ (d - 2) *
        ∫ n : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
          (f + g) (u + (s * Real.sin θ) • (n : EuclideanSpace ℝ (Fin (d - 1))), s * Real.cos θ)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))).toSphere) =
        (fun s : ℝ ↦ s ^ (-p) * (s * Real.sin θ) ^ (d - 2) *
          ∫ n : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
            f (u + (s * Real.sin θ) • (n : EuclideanSpace ℝ (Fin (d - 1))), s * Real.cos θ)
              ∂(volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))).toSphere) +
        (fun s : ℝ ↦ s ^ (-p) * (s * Real.sin θ) ^ (d - 2) *
          ∫ n : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
            g (u + (s * Real.sin θ) • (n : EuclideanSpace ℝ (Fin (d - 1))), s * Real.cos θ)
              ∂(volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))).toSphere) := by
      funext s
      simp only [Pi.add_apply, FunLike.coe_add]
      rw [integral_add (integrable_conicalRadon_sphere f u s θ)
        (integrable_conicalRadon_sphere g u s θ), mul_add]
    rw [hsplit]
    exact integral_add hf hg
  · have hnonpos : Real.cos θ ≤ 0 := le_of_not_gt hcos
    have hvanish : ∀ (h : 𝓓(upperHalfSpace d, ℝ)), conicalRadon d p h u θ = 0 := by
      intro h
      rw [conicalRadon_def]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s (hs : 0 < s) ↦ ?_
      have hsub : ∀ n : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
          h (u + (s * Real.sin θ) • (n : EuclideanSpace ℝ (Fin (d - 1))), s * Real.cos θ) = 0 := by
        intro n
        have hp : (u + (s * Real.sin θ) • (n : EuclideanSpace ℝ (Fin (d - 1))),
            s * Real.cos θ) ∉ (upperHalfSpace d : Set _) := by
          simp [mul_nonpos_of_nonneg_of_nonpos hs.le hnonpos]
        exact h.zero_on_compl hp
      simp [hsub]
    rw [hvanish (f + g), hvanish f, hvanish g, add_zero]

/-- When `tsupport f ⊆ closedBall 0 R ×ˢ Icc ymin ymax` with `0 < ymin` and `θ ∈ (a, b)` for
`0 ≤ a` and `b < π / 2`, the `Ioi 0` integral in `conicalRadon` collapses to the bounded interval
`Ioc ymin (ymax / Real.cos b)`. -/
theorem conicalRadon_eq_setIntegral_Ioc {d : ℕ} (p : ℝ) {f : 𝓓(upperHalfSpace d, ℝ)}
    {R ymin ymax : ℝ} (hymin : 0 < ymin)
    (hsupp : tsupport f ⊆ closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) R ×ˢ Icc ymin ymax)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b < π / 2) {θ : ℝ} (hθ : θ ∈ Ioo a b)
    (u : EuclideanSpace ℝ (Fin (d - 1))) :
    conicalRadon d p f u θ =
      ∫ s in Ioc ymin (ymax / Real.cos b), s ^ (-p) * (s * Real.sin θ) ^ (d - 2) *
        ∫ n : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
          f (u + (s * Real.sin θ) • (n : EuclideanSpace ℝ (Fin (d - 1))), s * Real.cos θ)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))).toSphere := by
  have hθ_pos : 0 < θ := lt_of_le_of_lt ha hθ.1
  have hb_pos : 0 < b := lt_trans hθ_pos hθ.2
  have hb_mem : b ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [Real.pi_pos], hb⟩
  have hcos_b : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo hb_mem
  have hcos_lt_one : Real.cos θ < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [hθ.2, hb, Real.pi_pos]) hθ_pos
  have hcos_le : Real.cos b ≤ Real.cos θ :=
    Real.cos_le_cos_of_nonneg_of_le_pi hθ_pos.le (by linarith [hb, Real.pi_pos]) hθ.2.le
  have hsub : Ioc ymin (ymax / Real.cos b) ⊆ Ioi (0 : ℝ) :=
    fun s hs ↦ lt_trans hymin hs.1
  rw [conicalRadon_def]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub fun s hs ↦ ?_
  have hs_pos : 0 < s := hs.1
  have hzero : ∀ n : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
      f (u + (s * Real.sin θ) • (n : EuclideanSpace ℝ (Fin (d - 1))), s * Real.cos θ) = 0 := by
    intro n
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hcos_mem : s * Real.cos θ ∈ Icc ymin ymax := (hsupp hmem).2
    apply hs.2
    refine ⟨?_, ?_⟩
    · calc
        ymin ≤ s * Real.cos θ := hcos_mem.1
        _ < s * 1 := mul_lt_mul_of_pos_left hcos_lt_one hs_pos
        _ = s := mul_one s
    · rw [le_div_iff₀ hcos_b]
      calc
        s * Real.cos b ≤ s * Real.cos θ := mul_le_mul_of_nonneg_left hcos_le hs_pos.le
        _ ≤ ymax := hcos_mem.2
  simp [hzero]

/-- Joint `C^∞` smoothness of `(u, θ) ↦ conicalRadon d p f u θ` on `ℝ^{d - 1} × (0, π / 2)`. -/
theorem contDiffOn_conicalRadon (d : ℕ) (p : ℝ) (f : 𝓓(upperHalfSpace d, ℝ)) :
    ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin (d - 1)) × ℝ ↦ conicalRadon d p f q.1 q.2)
      (univ ×ˢ Ioo (0 : ℝ) (π / 2)) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  obtain ⟨R, _, ymin, hymin, ymax, _, hsupp⟩ := exists_tsupport_subset_closedBall_prod_Icc f
  intro q₀ hq₀
  let b : ℝ := (q₀.2 + π / 2) / 2
  have hq₀_lt_b : q₀.2 < b := by dsimp only [b]; linarith [hq₀.2.2]
  have hb_lt : b < π / 2 := by dsimp only [b]; linarith [hq₀.2.2]
  let U : Set (E × ℝ) := univ ×ˢ Ioo (0 : ℝ) b
  have hU_open : IsOpen U := isOpen_univ.prod isOpen_Ioo
  have hq₀_U : q₀ ∈ U := ⟨mem_univ _, hq₀.2.1, hq₀_lt_b⟩
  let k : Set ℝ := Icc ymin (ymax / Real.cos b)
  let s₀ : Set ℝ := Ioc ymin (ymax / Real.cos b)
  let F : (E × ℝ) → ℝ → ℝ := fun q s ↦ s ^ (-p) * (s * Real.sin q.2) ^ (d - 2) *
    ∫ n : sphere (0 : E) 1,
      f (q.1 + (s * Real.sin q.2) • (n : E), s * Real.cos q.2)
        ∂(volume : Measure E).toSphere
  have hF_smooth : ContDiffOn ℝ (⊤ : ℕ∞) F.uncurry (U ×ˢ k) := by
    have hpow : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : (E × ℝ) × ℝ ↦ x.2 ^ (-p)) (U ×ˢ k) :=
      contDiffOn_snd.rpow_const_of_ne fun x hx ↦ (lt_of_lt_of_le hymin hx.2.1).ne'
    have hsin : ContDiff ℝ (⊤ : ℕ∞)
        (fun x : (E × ℝ) × ℝ ↦ (x.2 * Real.sin x.1.2) ^ (d - 2)) :=
      (contDiff_snd.mul (Real.contDiff_sin.comp contDiff_fst.snd)).pow (d - 2)
    have hsphere : ContDiff ℝ (⊤ : ℕ∞) (fun x : (E × ℝ) × ℝ ↦
        ∫ n : sphere (0 : E) 1,
          f (x.1.1 + (x.2 * Real.sin x.1.2) • (n : E), x.2 * Real.cos x.1.2)
            ∂(volume : Measure E).toSphere) :=
      contDiff_conicalRadon_sphere_integral f
    exact (hpow.mul hsin.contDiffOn).mul hsphere.contDiffOn
  have hparam : ContDiffOn ℝ ∞ (fun q : E × ℝ ↦ ∫ s in s₀, F q s) U :=
    hF_smooth.parametric_integral hU_open isCompact_Icc Ioc_subset_Icc_self measure_Ioc_lt_top.ne
  have hcongr : EqOn (fun q : E × ℝ ↦ conicalRadon d p f q.1 q.2)
      (fun q : E × ℝ ↦ ∫ s in s₀, F q s) U := fun q hq ↦
    conicalRadon_eq_setIntegral_Ioc p hymin hsupp le_rfl hb_lt hq.2 q.1
  have hcontAt : ContDiffAt ℝ ∞ (fun q : E × ℝ ↦ conicalRadon d p f q.1 q.2) q₀ :=
    (hparam.congr hcongr).contDiffAt (hU_open.mem_nhds hq₀_U)
  exact hcontAt.contDiffWithinAt

/-- For fixed `θ ∈ (0, π / 2)`, the spatial slice `u ↦ conicalRadon d p f u θ` is `C^∞`. -/
theorem contDiff_conicalRadon_left (d : ℕ) (p : ℝ) (f : 𝓓(upperHalfSpace d, ℝ)) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) (π / 2)) :
    ContDiff ℝ ∞ (fun u : EuclideanSpace ℝ (Fin (d - 1)) ↦ conicalRadon d p f u θ) := by
  have hmap : ContDiff ℝ ∞ (fun u : EuclideanSpace ℝ (Fin (d - 1)) ↦ (u, θ)) := by fun_prop
  exact (contDiffOn_conicalRadon d p f).comp_contDiff (f := fun u ↦ (u, θ)) hmap
    fun u ↦ ⟨mem_univ u, hθ⟩

/-- Spatial support bound for `u ↦ conicalRadon d p f u θ` when `f` has support in
`closedBall 0 R ×ˢ Icc ymin ymax` and `θ ∈ (0, π / 2)`. -/
theorem tsupport_conicalRadon_left_subset_closedBall {d : ℕ} (p : ℝ)
    {f : 𝓓(upperHalfSpace d, ℝ)} {R ymin ymax : ℝ}
    (hsupp : tsupport f ⊆ closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) R ×ˢ Icc ymin ymax)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (π / 2)) :
    tsupport (fun u : EuclideanSpace ℝ (Fin (d - 1)) ↦ conicalRadon d p f u θ) ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) (R + ymax * Real.tan θ) := by
  refine closure_minimal (fun u hu ↦ ?_) isClosed_closedBall
  have hne : conicalRadon d p f u θ ≠ 0 := hu
  have hex : ∃ s ∈ Ioi (0 : ℝ), ∃ n : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
      f (u + (s * Real.sin θ) • (n : EuclideanSpace ℝ (Fin (d - 1))), s * Real.cos θ) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : conicalRadon d p f u θ = 0 := by
      rw [conicalRadon_def]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      simp [hall s hs]
    exact hne hzero
  obtain ⟨s, hs, n, hfn⟩ := hex
  have hmem := hsupp (subset_tsupport f hfn)
  have hnorm_sum : ‖u + (s * Real.sin θ) • (n : EuclideanSpace ℝ (Fin (d - 1)))‖ ≤ R := by
    simpa [mem_closedBall_zero_iff] using hmem.1
  have hy : s * Real.cos θ ≤ ymax := hmem.2.2
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_mem_Ioo ⟨hθ.1, lt_trans hθ.2 (half_lt_self Real.pi_pos)⟩
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have htan_nonneg : 0 ≤ Real.tan θ := by
    rw [Real.tan_eq_sin_div_cos]
    exact (div_pos hsin_pos hcos_pos).le
  have hrad_nonneg : 0 ≤ s * Real.sin θ := mul_nonneg hs.le hsin_pos.le
  have hrad_le : s * Real.sin θ ≤ ymax * Real.tan θ := by
    have hmul : s * Real.sin θ = (s * Real.cos θ) * Real.tan θ := by
      rw [Real.tan_eq_sin_div_cos]
      field_simp [hcos_pos.ne']
    rw [hmul]
    exact mul_le_mul_of_nonneg_right hy htan_nonneg
  rw [mem_closedBall_zero_iff]
  calc
    ‖u‖ = ‖u + (s * Real.sin θ) • (n : EuclideanSpace ℝ (Fin (d - 1))) -
          (s * Real.sin θ) • (n : EuclideanSpace ℝ (Fin (d - 1)))‖ := by simp
    _ ≤ ‖u + (s * Real.sin θ) • (n : EuclideanSpace ℝ (Fin (d - 1)))‖ +
          ‖(s * Real.sin θ) • (n : EuclideanSpace ℝ (Fin (d - 1)))‖ := norm_sub_le _ _
    _ = ‖u + (s * Real.sin θ) • (n : EuclideanSpace ℝ (Fin (d - 1)))‖ + s * Real.sin θ := by
      rw [norm_smul, norm_eq_of_mem_sphere n, mul_one, Real.norm_of_nonneg hrad_nonneg]
    _ ≤ R + ymax * Real.tan θ := add_le_add hnorm_sum hrad_le

/-- For fixed `θ ∈ (0, π / 2)`, the spatial slice `u ↦ conicalRadon d p f u θ` has compact
support. -/
theorem hasCompactSupport_conicalRadon_left {d : ℕ} (p : ℝ) (f : 𝓓(upperHalfSpace d, ℝ))
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (π / 2)) :
    HasCompactSupport (fun u : EuclideanSpace ℝ (Fin (d - 1)) ↦ conicalRadon d p f u θ) := by
  obtain ⟨R, _, ymin, _, ymax, _, hsupp⟩ := exists_tsupport_subset_closedBall_prod_Icc f
  exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
    (subset_tsupport _ |>.trans (tsupport_conicalRadon_left_subset_closedBall p hsupp hθ))

end ConicalRadon

section RelationToOrderZero

/-- Lemma 2.1, Eq. (2.1) (`lem:munu`, `eq:munu`, `cone.tex:442-455`): reduction of the order-`p`
conical Radon transform to order `0`,
`ℛ^{(p)} f (u, θ) = cos(θ) ^ p * ℛ^{(0)} (y ^ (-p) f) (u, θ)` for `θ ∈ (0, π / 2)` (with spatial
argument `u ∈ ℝ^{d - 1}`, correcting the quantifier variable slip `k` at `cone.tex:445`). -/
theorem conicalRadon_eq_cos_rpow_mul {d : ℕ} (hd : 2 ≤ d) (p : ℝ)
    (f : 𝓓(upperHalfSpace d, ℝ)) (u : EuclideanSpace ℝ (Fin (d - 1))) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) (π / 2)) :
    conicalRadon d p f u θ = Real.cos θ ^ p * conicalRadon d 0 (rpowMulTestFun (-p) f) u θ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  have hcos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  rw [conicalRadon_def, conicalRadon_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  have hpow : Real.cos θ ^ p * (s * Real.cos θ) ^ (-p) = s ^ (-p) := by
    rw [Real.mul_rpow hs.le hcos.le, mul_left_comm, ← Real.rpow_add hcos, add_neg_cancel,
      Real.rpow_zero, mul_one]
  simp only [neg_zero, Real.rpow_zero, one_mul, rpowMulTestFun_apply, integral_const_mul,
    Nat.add_sub_cancel_left]
  calc
    s ^ (-p) * (s * Real.sin θ) ^ k *
        ∫ n : sphere (0 : EuclideanSpace ℝ (Fin (2 + k - 1))) 1,
          f (u + (s * Real.sin θ) • (n : EuclideanSpace ℝ (Fin (2 + k - 1))), s * Real.cos θ)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (2 + k - 1)))).toSphere
      = (Real.cos θ ^ p * (s * Real.cos θ) ^ (-p)) * (s * Real.sin θ) ^ k *
          ∫ n : sphere (0 : EuclideanSpace ℝ (Fin (2 + k - 1))) 1,
            f (u + (s * Real.sin θ) • (n : EuclideanSpace ℝ (Fin (2 + k - 1))), s * Real.cos θ)
              ∂(volume : Measure (EuclideanSpace ℝ (Fin (2 + k - 1)))).toSphere := by
        rw [hpow]
    _ = Real.cos θ ^ p * ((s * Real.sin θ) ^ k * ((s * Real.cos θ) ^ (-p) *
          ∫ n : sphere (0 : EuclideanSpace ℝ (Fin (2 + k - 1))) 1,
            f (u + (s * Real.sin θ) • (n : EuclideanSpace ℝ (Fin (2 + k - 1))), s * Real.cos θ)
              ∂(volume : Measure (EuclideanSpace ℝ (Fin (2 + k - 1)))).toSphere)) := by
        ring

end RelationToOrderZero

section NonVacuity

private noncomputable def posBumpX (d : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin (d - 1))) :=
  ⟨3, 4, by norm_num, by norm_num⟩

private noncomputable def posBumpY : ContDiffBump (2 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private noncomputable def posBumpTestFun (d : ℕ) : 𝓓(upperHalfSpace d, ℝ) where
  toFun q := posBumpX d q.1 * posBumpY q.2
  contDiff' := ((posBumpX d).contDiff.comp contDiff_fst).mul (posBumpY.contDiff.comp contDiff_snd)
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) 4).prod
        (isCompact_closedBall (2 : ℝ) 1)) ?_
    rintro ⟨x, y⟩ hxy
    have hbx : posBumpX d x ≠ 0 := left_ne_zero_of_mul hxy
    have hby : posBumpY y ≠ 0 := right_ne_zero_of_mul hxy
    rw [← Function.mem_support, (posBumpX d).support_eq] at hbx
    rw [← Function.mem_support, posBumpY.support_eq] at hby
    exact ⟨ball_subset_closedBall hbx, ball_subset_closedBall hby⟩
  tsupport_subset' := by
    have hsub : Function.support (fun q : EuclideanSpace ℝ (Fin (d - 1)) × ℝ ↦
        posBumpX d q.1 * posBumpY q.2) ⊆
        closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) 4 ×ˢ closedBall (2 : ℝ) 1 := by
      rintro ⟨x, y⟩ hxy
      have hbx : posBumpX d x ≠ 0 := left_ne_zero_of_mul hxy
      have hby : posBumpY y ≠ 0 := right_ne_zero_of_mul hxy
      rw [← Function.mem_support, (posBumpX d).support_eq] at hbx
      rw [← Function.mem_support, posBumpY.support_eq] at hby
      exact ⟨ball_subset_closedBall hbx, ball_subset_closedBall hby⟩
    refine (closure_minimal hsub (isClosed_closedBall.prod isClosed_closedBall)).trans ?_
    rintro ⟨x, y⟩ ⟨_, hy⟩
    rw [mem_closedBall, Real.dist_eq, abs_le] at hy
    change 0 < y
    linarith

private lemma posBumpTestFun_apply (d : ℕ) (q : EuclideanSpace ℝ (Fin (d - 1)) × ℝ) :
    posBumpTestFun d q = posBumpX d q.1 * posBumpY q.2 :=
  rfl

/-- For every dimension `d ≥ 2` and every weight `p ∈ ℝ`, there exists a smooth test function
`f : 𝓓(upperHalfSpace d, ℝ)` whose conical Radon transform at `(0, π / 4)` is strictly
positive. -/
theorem exists_conicalRadon_pos {d : ℕ} (hd : 2 ≤ d) (p : ℝ) :
    ∃ f : 𝓓(upperHalfSpace d, ℝ), 0 < conicalRadon d p f 0 (π / 4) := by
  have hne : Nonempty (Fin (d - 1)) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin (d - 1))) := inferInstance
  refine ⟨posBumpTestFun d, ?_⟩
  have hθ : π / 4 ∈ Ioo (0 : ℝ) (π / 2) := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  let g : ℝ → ℝ := fun s ↦ s ^ (-p) * (s * Real.sin (π / 4)) ^ (d - 2) *
    ∫ n : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
      posBumpTestFun d (0 + (s * Real.sin (π / 4)) • (n : EuclideanSpace ℝ (Fin (d - 1))),
        s * Real.cos (π / 4)) ∂(volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))).toSphere
  have hg_int : IntegrableOn g (Ioi (0 : ℝ)) :=
    integrableOn_conicalRadon_Ioi p (posBumpTestFun d) 0 hθ
  have hsin_pos : 0 < Real.sin (π / 4) := by
    rw [Real.sin_pi_div_four]
    positivity
  have hcos_pos : 0 < Real.cos (π / 4) := by
    rw [Real.cos_pi_div_four]
    positivity
  have hg_nonneg : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ g s := by
    intro s (hs : 0 < s)
    refine mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _)
      (pow_nonneg (mul_nonneg hs.le hsin_pos.le) _)) ?_
    refine integral_nonneg fun n ↦ ?_
    rw [posBumpTestFun_apply]
    exact mul_nonneg (posBumpX d).nonneg posBumpY.nonneg
  have hg_cont : ContinuousOn g (Ioi (0 : ℝ)) := by
    have hpow : ContinuousOn (fun s : ℝ ↦ s ^ (-p)) (Ioi (0 : ℝ)) :=
      ContinuousOn.rpow_const continuousOn_id fun s (hs : 0 < s) ↦ Or.inl hs.ne'
    have hsin : Continuous (fun s : ℝ ↦ (s * Real.sin (π / 4)) ^ (d - 2)) :=
      (continuous_id.mul continuous_const).pow (d - 2)
    have hsphere : Continuous (fun s : ℝ ↦
        ∫ n : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
          posBumpTestFun d (0 + (s * Real.sin (π / 4)) • (n : EuclideanSpace ℝ (Fin (d - 1))),
            s * Real.cos (π / 4))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))).toSphere) :=
      continuous_conicalRadon_sphere_integral (posBumpTestFun d) 0 (π / 4)
    exact (hpow.mul hsin.continuousOn).mul hsphere.continuousOn
  let s₀ : ℝ := 2 / Real.cos (π / 4)
  have hs₀_pos : 0 < s₀ := div_pos two_pos hcos_pos
  have hs₀_cos : s₀ * Real.cos (π / 4) = 2 := div_mul_cancel₀ 2 hcos_pos.ne'
  have hs₀_sin : s₀ * Real.sin (π / 4) = 2 := by
    rw [← hs₀_cos, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hsphere_val :
      (∫ n : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
        posBumpTestFun d (0 + (s₀ * Real.sin (π / 4)) • (n : EuclideanSpace ℝ (Fin (d - 1))),
          s₀ * Real.cos (π / 4))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))).toSphere) =
        (volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))).toSphere.real univ := by
    have hconst : ∀ n : sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1,
        posBumpTestFun d (0 + (s₀ * Real.sin (π / 4)) • (n : EuclideanSpace ℝ (Fin (d - 1))),
          s₀ * Real.cos (π / 4)) = 1 := by
      intro n
      have hx_mem : 0 + (s₀ * Real.sin (π / 4)) • (n : EuclideanSpace ℝ (Fin (d - 1))) ∈
          closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) (posBumpX d).rIn := by
        rw [mem_closedBall_zero_iff, zero_add, hs₀_sin, norm_smul, norm_eq_of_mem_sphere n,
          mul_one, Real.norm_of_nonneg two_pos.le]
        change (2 : ℝ) ≤ 3
        norm_num
      have hy_mem : s₀ * Real.cos (π / 4) ∈ closedBall (2 : ℝ) posBumpY.rIn := by
        rw [hs₀_cos]
        exact mem_closedBall_self posBumpY.rIn_pos.le
      rw [posBumpTestFun_apply, (posBumpX d).one_of_mem_closedBall hx_mem,
        posBumpY.one_of_mem_closedBall hy_mem, mul_one]
    simp_rw [hconst]
    simp [Measure.real]
  have hsphere_pos :
      0 < (volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))).toSphere.real univ := by
    rw [Measure.toSphere_real_apply_univ]
    refine mul_pos (Nat.cast_pos.mpr Module.finrank_pos) ?_
    exact ENNReal.toReal_pos
      (isOpen_ball.measure_ne_zero volume (nonempty_ball.mpr zero_lt_one))
      measure_ball_lt_top.ne
  have hs₀_pos_g : 0 < g s₀ := by
    dsimp [g]
    rw [hsphere_val, hs₀_sin]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos hs₀_pos _) (pow_pos two_pos _)) hsphere_pos
  have hg_contAt : ContinuousAt g s₀ := hg_cont.continuousAt (isOpen_Ioi.mem_nhds hs₀_pos)
  have hmem_nhds : {s : ℝ | 0 < g s} ∩ Ioi (0 : ℝ) ∈ 𝓝 s₀ :=
    Filter.inter_mem (hg_contAt.eventually (lt_mem_nhds hs₀_pos_g)) (isOpen_Ioi.mem_nhds hs₀_pos)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hmem_nhds
  have hsupp_pos : 0 < volume (Function.support g ∩ Ioi (0 : ℝ)) := by
    have hball_sub : ball s₀ δ ⊆ Function.support g ∩ Ioi (0 : ℝ) := fun s hs ↦
      ⟨(hδ_sub hs).1.ne', (hδ_sub hs).2⟩
    have hball_pos : 0 < volume (ball s₀ δ) :=
      pos_iff_ne_zero.mpr (isOpen_ball.measure_ne_zero volume (nonempty_ball.mpr hδ_pos))
    exact lt_of_lt_of_le hball_pos (measure_mono hball_sub)
  rw [conicalRadon_def]
  exact (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi hg_nonneg) hg_int).mpr hsupp_pos

end NonVacuity

end Papers.arxiv_1310_0239
