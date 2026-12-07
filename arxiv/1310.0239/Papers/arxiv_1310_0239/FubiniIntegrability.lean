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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_1310_0239.FourierSlice

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.Decay
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Joint Fubini Integrability for Conical Radon Inversion

This module proves the joint Lebesgue integrability and uniform-in-vertex `L¹(0, π / 2)` bounds
needed to justify the Fubini–Tonelli interchanges and polar-coordinate substitutions in the exact
reconstruction formulas for the conical Radon transform (`d ≥ 2`, `p ∈ ℝ`) in Haltmeier
(`arXiv:1310.0239v1`).

## Main declarations

* `Papers.arxiv_1310_0239.integrableOn_fourier_hankel_bessel_prod`: joint integrability on
  `ℝ^{d - 1} × (0, π / 2)` of the Fourier–Hankel–Bessel inversion integrand (`d ≥ 2`, `y > 0`).
* `Papers.arxiv_1310_0239.inv_cos_rpow_mul_rieszFirst_conicalRadon`: radial-weight reduction of
  `(cos θ ^ (1 + p))⁻¹ * ℐ^{(1 - d)} ℛ^{(p)} f` to order `p = 0`.
* `Papers.arxiv_1310_0239.continuousOn_rieszFirst_conicalRadon`: joint continuity of
  `(u, θ) ↦ ℐ^{(1 - d)} ℛ^{(p)} f (u, θ)` on `ℝ^{d - 1} × (0, π / 2)`.
* `Papers.arxiv_1310_0239.integrable_Ioo_prod_toSphere_rieszFirst_conicalRadon`: joint
  integrability on `(0, π / 2) × S^{d - 2}` of the spherical back-projection integrand.
* `Papers.arxiv_1310_0239.integrableOn_Ioo_rieszFirst_conicalRadon_fixed`: integrability on
  `(0, π / 2)` of `θ ↦ (cos θ ^ (1 + p))⁻¹ * ℐ^{(1 - d)} ℛ^{(p)} f (z, θ)` for fixed `z`.
* `Papers.arxiv_1310_0239.integrable_conicalRadon_inversion_fbp2_integrand`: integrability on
  `ℝ^{d - 1}` of the Cartesian filtered back-projection integrand (`d ≥ 2`, `y > 0`).

## Source correspondence

Source: Markus Haltmeier, `arXiv:1310.0239v1` (`cone.tex`).

* Auxiliary integrability lemma supporting Section 2.2 (`cone.tex:648-674`):
  `integrableOn_fourier_hankel_bessel_prod`.
* Auxiliary Fubini integrability and continuity lemmas supporting the proof of Theorem 1.1
  (first display `cone.tex:251-260`, `cone.tex:728-757`):
  `inv_cos_rpow_mul_rieszFirst_conicalRadon`, `continuousOn_rieszFirst_conicalRadon`,
  `integrable_Ioo_prod_toSphere_rieszFirst_conicalRadon`,
  `integrableOn_Ioo_rieszFirst_conicalRadon_fixed`.
* Auxiliary integrability lemma supporting the proof of Theorem 1.1 (second display
  `cone.tex:262-275`, `cone.tex:763-803`):
  `integrable_conicalRadon_inversion_fbp2_integrand`.
-/

public section

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff Distributions Real RealInnerProductSpace FourierTransform ENNReal

namespace Papers.arxiv_1310_0239

private lemma cos_pos_Ioo {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (π / 2)) : 0 < Real.cos θ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩

private lemma sin_pos_Ioo {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (π / 2)) : 0 < Real.sin θ :=
  Real.sin_pos_of_mem_Ioo ⟨hθ.1, lt_trans hθ.2 (half_lt_self Real.pi_pos)⟩

private lemma tan_pos_Ioo {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (π / 2)) : 0 < Real.tan θ := by
  rw [Real.tan_eq_sin_div_cos]
  exact div_pos (sin_pos_Ioo hθ) (cos_pos_Ioo hθ)

private lemma norm_cexp_neg_I_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x k : E) : ‖Complex.exp (-Complex.I * (⟪x, k⟫ : ℂ))‖ = 1 := by
  rw [show -Complex.I * (⟪x, k⟫ : ℂ) = ((-⟪x, k⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_cexp_I_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x k : E) : ‖Complex.exp (Complex.I * (⟪x, k⟫ : ℂ))‖ = 1 := by
  rw [show Complex.I * (⟪x, k⟫ : ℂ) = ((⟪x, k⟫ : ℝ) : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma restrict_compl_singleton_eq_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] (z : E) : (volume : Measure E).restrict ({z}ᶜ : Set E) = volume :=
  Measure.restrict_eq_self_of_ae_mem <| by
    rw [ae_iff]
    simp

private lemma measurable_tan : Measurable Real.tan := by
  rw [funext Real.tan_eq_sin_div_cos]
  exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable

section JointFubiniIntegrability

private noncomputable def liftTestFun {d : ℕ} (f : 𝓓(upperHalfSpace d, ℝ))
    (q : EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1))) : ℂ :=
  if q.2 = 0 then 0 else (f (q.1, ‖q.2‖) : ℂ)

private lemma contDiff_liftTestFun {d : ℕ} (f : 𝓓(upperHalfSpace d, ℝ)) :
    ContDiff ℝ ∞ (liftTestFun f) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  obtain ⟨R, _, ymin, hymin, ymax, _, hsupp⟩ := exists_tsupport_subset_closedBall_prod_Icc f
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hq : q.2 ∈ ball (0 : E) ymin
  · have hev : liftTestFun f =ᶠ[𝓝 q] 0 := by
      filter_upwards [(isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _, hq⟩] with q' hq'
      have hnorm_lt : ‖q'.2‖ < ymin := by simpa [mem_ball_zero_iff] using hq'.2
      by_cases h0 : q'.2 = 0
      · simp [liftTestFun, h0]
      · have hnot : (q'.1, ‖q'.2‖) ∉ tsupport f := fun hm ↦ not_le.mpr hnorm_lt (hsupp hm).2.1
        simp [liftTestFun, h0, image_eq_zero_of_notMem_tsupport hnot]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hq_ne : q.2 ≠ 0 := fun h0 ↦ hq (by simpa [h0, mem_ball_zero_iff] using hymin)
    have hev : liftTestFun f =ᶠ[𝓝 q] fun q' : E × E ↦ (f (q'.1, ‖q'.2‖) : ℂ) := by
      filter_upwards [(isOpen_univ.prod isOpen_ne).mem_nhds ⟨mem_univ _, hq_ne⟩] with q' hq'
      simp [liftTestFun, show q'.2 ≠ 0 from hq'.2]
    have hnorm : ContDiffAt ℝ ∞ (fun q' : E × E ↦ ‖q'.2‖) q :=
      (contDiffAt_norm ℝ hq_ne).comp q contDiffAt_snd
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp q
      (f.contDiff.contDiffAt.comp q (contDiffAt_fst.prodMk hnorm))).congr_of_eventuallyEq hev

private lemma tsupport_liftTestFun_subset {d : ℕ} {f : 𝓓(upperHalfSpace d, ℝ)}
    {R ymin ymax : ℝ}
    (hsupp : tsupport f ⊆ closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) R ×ˢ Icc ymin ymax) :
    tsupport (liftTestFun f) ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) R ×ˢ
        closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) ymax := by
  refine closure_minimal (fun q hq ↦ ?_) (isClosed_closedBall.prod isClosed_closedBall)
  by_cases h0 : q.2 = 0
  · simp [liftTestFun, h0] at hq
  · have hnz : f (q.1, ‖q.2‖) ≠ 0 := by simpa [liftTestFun, h0] using hq
    have hbox := hsupp (subset_tsupport f hnz)
    exact ⟨hbox.1, by simpa [mem_closedBall_zero_iff] using hbox.2.2⟩

private lemma radialBesselLift_fourierFirst_eq {d : ℕ}
    (f : 𝓓(upperHalfSpace d, ℝ)) {R ymin ymax : ℝ}
    (hsupp : tsupport f ⊆ closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) R ×ˢ Icc ymin ymax)
    (k z : EuclideanSpace ℝ (Fin (d - 1))) :
    MeasureTheory.radialBesselLift (d - 1) (((d : ℝ) - 3) / 2)
        (fun y : ℝ ↦ fourierFirst (fun p ↦
          ((rpowMulTestFun (((d : ℝ) - 3) / 2) f p : ℝ) : ℂ)) k y) z =
      ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) R,
        Complex.exp (-Complex.I * (⟪x, k⟫ : ℂ)) * liftTestFun f (x, z) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let S : Set E := closedBall (0 : E) R
  by_cases hz : z = 0
  · subst hz
    rw [MeasureTheory.radialBesselLift_zero]
    symm
    exact setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ by simp [liftTestFun]
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    rw [MeasureTheory.radialBesselLift_of_ne_zero (d - 1) (((d : ℝ) - 3) / 2) _ hz,
      smul_eq_mul, fourierFirst_def, MeasureTheory.fourierPhys_def]
    simp only [smul_eq_mul]
    have hS_eq :
        (∫ x : E, Complex.exp (-Complex.I * (⟪x, k⟫ : ℂ)) *
          ((rpowMulTestFun (((d : ℝ) - 3) / 2) f (x, ‖z‖) : ℝ) : ℂ)) =
        ∫ x in S, Complex.exp (-Complex.I * (⟪x, k⟫ : ℂ)) *
          ((rpowMulTestFun (((d : ℝ) - 3) / 2) f (x, ‖z‖) : ℝ) : ℂ) := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      have hnot : (x, ‖z‖) ∉ tsupport f := fun hm ↦ hx (hsupp hm).1
      simp [rpowMulTestFun_apply, image_eq_zero_of_notMem_tsupport hnot]
    rw [hS_eq, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_closedBall fun x _ ↦ ?_
    rw [rpowMulTestFun_apply]
    simp only [liftTestFun, hz, ↓reduceIte]
    have hcancel : ‖z‖ ^ (-(((d : ℝ) - 3) / 2)) * ‖z‖ ^ (((d : ℝ) - 3) / 2) = 1 := by
      rw [← Real.rpow_add hz_pos, neg_add_cancel, Real.rpow_zero]
    push_cast
    calc ((‖z‖ ^ (-(((d : ℝ) - 3) / 2)) : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * (⟪x, k⟫ : ℂ)) *
            (((‖z‖ ^ (((d : ℝ) - 3) / 2) : ℝ) : ℂ) * (f (x, ‖z‖) : ℂ)))
        = Complex.exp (-Complex.I * (⟪x, k⟫ : ℂ)) *
            (((‖z‖ ^ (-(((d : ℝ) - 3) / 2)) * ‖z‖ ^ (((d : ℝ) - 3) / 2) : ℝ) : ℂ) *
              (f (x, ‖z‖) : ℂ)) := by push_cast; ring
      _ = Complex.exp (-Complex.I * (⟪x, k⟫ : ℂ)) * (f (x, ‖z‖) : ℂ) := by
          rw [hcancel]; norm_num

private lemma contDiff_iteratedFDeriv_of_infty {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F}
    (hg : ContDiff ℝ ∞ g) (m : ℕ) :
    ContDiff ℝ ∞ (iteratedFDeriv ℝ m g) := by
  induction m with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.contDiff.comp hg
  | succ m ih =>
    rw [iteratedFDeriv_succ_eq_comp_left]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E) F).symm.contDiff.comp
      (contDiff_infty_iff_fderiv.mp ih).2

private lemma exists_bound_one_add_norm_rpow_mul_iteratedFDeriv_radialBesselLift {d : ℕ}
    (f : 𝓓(upperHalfSpace d, ℝ)) :
    ∃ B > (0 : ℝ), ∀ m ≤ d,
      ∀ k z : EuclideanSpace ℝ (Fin (d - 1)),
        (1 + ‖k‖) ^ d * ‖iteratedFDeriv ℝ m (MeasureTheory.radialBesselLift (d - 1)
          (((d : ℝ) - 3) / 2) (fun y : ℝ ↦ fourierFirst (fun p ↦
            ((rpowMulTestFun (((d : ℝ) - 3) / 2) f p : ℝ) : ℂ)) k y)) z‖ ≤ B := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  obtain ⟨R, _, ymin, _, ymax, _, hsupp⟩ := exists_tsupport_subset_closedBall_prod_Icc f
  let S : Set E := closedBall (0 : E) R
  let Φ : E × E → ℂ := liftTestFun f
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_liftTestFun f
  have hΦ_tsupp : tsupport Φ ⊆ S ×ˢ closedBall (0 : E) ymax :=
    tsupport_liftTestFun_subset hsupp
  let Ψ : ∀ m : ℕ, E × E → (E [×m]→L[ℝ] ℂ) := fun m q ↦
    (iteratedFDeriv ℝ m Φ q).compContinuousLinearMap fun _ ↦ ContinuousLinearMap.inr ℝ E E
  have hΨ_contDiff : ∀ m : ℕ, ContDiff ℝ ∞ (Ψ m) := fun m ↦ by
    change ContDiff ℝ ∞
      ((ContinuousMultilinearMap.compContinuousLinearMapL fun _ ↦
        ContinuousLinearMap.inr ℝ E E) ∘ iteratedFDeriv ℝ m Φ)
    exact (ContinuousMultilinearMap.compContinuousLinearMapL fun _ ↦
      ContinuousLinearMap.inr ℝ E E).contDiff.comp (contDiff_iteratedFDeriv_of_infty hΦ m)
  have hΨ_tsupp : ∀ m : ℕ, tsupport (Ψ m) ⊆ S ×ˢ closedBall (0 : E) ymax := fun m ↦ by
    let L : ((E × E) [×m]→L[ℝ] ℂ) →L[ℝ] (E [×m]→L[ℝ] ℂ) :=
      ContinuousMultilinearMap.compContinuousLinearMapL fun _ ↦ ContinuousLinearMap.inr ℝ E E
    exact ((tsupport_comp_subset (map_zero L) _).trans
      (tsupport_iteratedFDeriv_subset m)).trans hΦ_tsupp
  have hΨ_supp : ∀ m : ℕ, HasCompactSupport (Ψ m) := fun m ↦
    HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall 0 R).prod (isCompact_closedBall 0 ymax))
      ((subset_tsupport _).trans (hΨ_tsupp m))
  have hΨ_bound : ∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ p ≤ d, ∀ q : E × E,
      ‖iteratedFDeriv ℝ p (Ψ m) q‖ ≤ C := fun m ↦
    (hΨ_supp m).exists_bound_iteratedFDeriv (hΨ_contDiff m) d
  choose C_fun _ hC_bd using hΨ_bound
  let M : ℝ := max 1 ((Finset.range (d + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos d)⟩
    C_fun)
  have hM_bd : ∀ m ≤ d, ∀ p ≤ d, ∀ q : E × E, ‖iteratedFDeriv ℝ p (Ψ m) q‖ ≤ M := by
    intro m hm p hp q
    have hmem : m ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
    exact (hC_bd m p hp q).trans ((Finset.le_sup' C_fun hmem).trans (le_max_right _ _))
  let B : ℝ := (2 * π) ^ d * (2 ^ d * (M * volume.real S)) + 1
  refine ⟨B, by positivity, fun m hm k z ↦ ?_⟩
  have hrad_eq : MeasureTheory.radialBesselLift (d - 1) (((d : ℝ) - 3) / 2)
      (fun y : ℝ ↦ fourierFirst (fun p ↦
        ((rpowMulTestFun (((d : ℝ) - 3) / 2) f p : ℝ) : ℂ)) k y) =
      fun z' : E ↦ ∫ x in S, Complex.exp (-Complex.I * (⟪x, k⟫ : ℂ)) * Φ (x, z') :=
    funext (radialBesselLift_fourierFirst_eq f hsupp k)
  rw [hrad_eq]
  let F_int : E → E → ℂ := fun z' x ↦ Complex.exp (-Complex.I * (⟪x, k⟫ : ℂ)) * Φ (x, z')
  let p_int : E → E → FormalMultilinearSeries ℝ E ℂ := fun z' x i ↦
    Complex.exp (-Complex.I * (⟪x, k⟫ : ℂ)) • Ψ i (x, z')
  have hp_taylor : ∀ x : E, HasFTaylorSeriesUpToOn (d : ℕ∞ω) (F_int · x) (p_int · x) univ := by
    intro x
    let ax : E →ᴬ[ℝ] E × E :=
      { toFun := fun w ↦ (x, w), linear := LinearMap.inr ℝ E E,
        map_vadd' p v := by simp, cont := by fun_prop }
    let Lx : ℂ →L[ℝ] ℂ :=
      ContinuousLinearMap.lsmul ℝ ℂ (E := ℂ) (Complex.exp (-Complex.I * (⟪x, k⟫ : ℂ)))
    have hmul := (((hΦ.ftaylorSeries.hasFTaylorSeriesUpToOn univ).comp_continuousAffineMap ax)
      |>.continuousLinearMap_comp Lx).of_le (WithTop.coe_le_coe.mpr (le_top : (d : ℕ∞) ≤ ⊤))
    refine (hmul.congr fun w _ ↦ rfl).congr_series fun i _ w _ ↦ ?_
    ext v
    rfl
  have hp_meas : ∀ z' ∈ (univ : Set E), ∀ i : ℕ, (i : ℕ∞ω) ≤ (d : ℕ∞ω) →
      AEStronglyMeasurable (p_int z' · i) (volume.restrict S) := fun z' _ i _ ↦
    ((by fun_prop : Continuous fun x : E ↦ Complex.exp (-Complex.I * (⟪x, k⟫ : ℂ))).smul
      ((hΨ_contDiff i).continuous.comp
        (continuous_id.prodMk continuous_const))).aestronglyMeasurable
  have hp_bound : ∀ᵐ x ∂(volume.restrict S), ∀ z' ∈ (univ : Set E),
      ∀ i : ℕ, (i : ℕ∞ω) ≤ (d : ℕ∞ω) → ‖p_int z' x i‖ ≤ M := by
    refine Eventually.of_forall fun x z' _ i hi ↦ ?_
    rw [show p_int z' x i = Complex.exp (-Complex.I * (⟪x, k⟫ : ℂ)) • Ψ i (x, z') from rfl,
      norm_smul, norm_cexp_neg_I_inner, one_mul, ← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
    exact hM_bd i (by exact_mod_cast hi) 0 (Nat.zero_le d) (x, z')
  have htaylor_top : HasFTaylorSeriesUpTo (d : ℕ∞ω) (fun z' ↦ ∫ x in S, F_int z' x)
      (fun z' i ↦ ∫ x in S, p_int z' x i) :=
    hasFTaylorSeriesUpToOn_univ_iff.mp <|
      hasFTaylorSeriesUpToOn_integral_of_le_bound isOpen_univ hp_meas hp_bound
        (fun _ _ ↦ integrableOn_const measure_closedBall_lt_top.ne) (Eventually.of_forall hp_taylor)
  have hfourier_eq : (∫ x in S, p_int z x m) = 𝓕 (fun x ↦ Ψ m (x, z)) ((2 * π)⁻¹ • k) := by
    have hcompl : ∫ x in S, p_int z x m = ∫ x : E, p_int z x m := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      have hnot : (x, z) ∉ tsupport (Ψ m) := fun hm' ↦ hx (hΨ_tsupp m hm').1
      simp [p_int, image_eq_zero_of_notMem_tsupport hnot]
    rw [hcompl, ← TauCeti.integral_exp_smul_eq_fourier]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [p_int]; congr 2; ring
  rw [(htaylor_top.eq_iteratedFDeriv (by exact_mod_cast hm) z).symm, hfourier_eq]
  have hΨ_slice_bd : ∀ p ≤ d, ∀ x : E, ‖iteratedFDeriv ℝ p (fun x' : E ↦ Ψ m (x', z)) x‖ ≤ M :=
    fun p hp x ↦ by
      let bz : E →ᴬ[ℝ] E × E :=
        { toFun := fun x' ↦ (x', z), linear := LinearMap.inl ℝ E E,
          map_vadd' q v := by simp, cont := by fun_prop }
      have htb : HasFTaylorSeriesUpTo ∞ (fun x' : E ↦ Ψ m (x', z))
          (fun x' i ↦ (iteratedFDeriv ℝ i (Ψ m) (x', z)).compContinuousLinearMap fun _ ↦
            ContinuousLinearMap.inl ℝ E E) :=
        hasFTaylorSeriesUpToOn_univ_iff.mp <|
          ((hΨ_contDiff m).ftaylorSeries.hasFTaylorSeriesUpToOn univ).comp_continuousAffineMap bz
      rw [← htb.eq_iteratedFDeriv (WithTop.coe_le_coe.mpr (le_top : (p : ℕ∞) ≤ ⊤)) x]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      have hprod : (∏ _ : Fin p, ‖ContinuousLinearMap.inl ℝ E E‖) ≤ 1 := by
        rw [Finset.prod_const, Finset.card_fin]
        exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ E E)
      exact (mul_le_of_le_one_right (norm_nonneg _) hprod).trans (hM_bd m hm p hp (x, z))
  have hdecay := TauCeti.one_add_norm_pow_mul_norm_fourier_le_of_tsupport_subset
    (((hΨ_contDiff m).comp (contDiff_id.prodMk contDiff_const)).of_le
      (WithTop.coe_le_coe.mpr (le_top : (d : ℕ∞) ≤ ⊤)))
    measure_closedBall_lt_top.ne
    (closure_minimal (fun x hx ↦ (hΨ_tsupp m (subset_tsupport _ hx)).1) isClosed_closedBall)
    hΨ_slice_bd ((2 * π)⁻¹ • k)
  have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
  have hscale : 1 + ‖k‖ ≤ (2 * π) * (1 + ‖(2 * π)⁻¹ • k‖) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h2pi_pos.le), mul_add, mul_one,
      ← mul_assoc, mul_inv_cancel₀ h2pi_pos.ne', one_mul]
    linarith [Real.two_le_pi]
  calc (1 + ‖k‖) ^ d * ‖𝓕 (fun x ↦ Ψ m (x, z)) ((2 * π)⁻¹ • k)‖
      ≤ ((2 * π) * (1 + ‖(2 * π)⁻¹ • k‖)) ^ d *
          ‖𝓕 (fun x ↦ Ψ m (x, z)) ((2 * π)⁻¹ • k)‖ := by gcongr
    _ = (2 * π) ^ d * ((1 + ‖(2 * π)⁻¹ • k‖) ^ d *
          ‖𝓕 (fun x ↦ Ψ m (x, z)) ((2 * π)⁻¹ • k)‖) := by rw [mul_pow, mul_assoc]
    _ ≤ (2 * π) ^ d * (2 ^ d * (M * volume.real S)) :=
          mul_le_mul_of_nonneg_left hdecay (by positivity)
    _ ≤ B := by dsimp only [B]; linarith

private lemma exists_hankelSecond_fourierFirst_decay_bound {d : ℕ} (hd : 2 ≤ d)
    (f : 𝓓(upperHalfSpace d, ℝ)) :
    ∃ C_H > (0 : ℝ), ∀ (k : EuclideanSpace ℝ (Fin (d - 1))) {lam : ℝ}, 0 < lam →
      lam ^ (-(((d : ℝ) - 3) / 2)) *
        ‖hankelSecond d
          (fun p ↦ fourierFirst
            (fun r ↦ ((rpowMulTestFun (((d : ℝ) - 3) / 2) f r : ℝ) : ℂ)) p.1 p.2)
          k lam‖ ≤
        C_H * (1 + ‖k‖) ^ (-(d : ℝ)) * (1 + lam) ^ (-(d : ℝ)) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let ν : ℝ := ((d : ℝ) - 3) / 2
  have hd1 : 1 ≤ d - 1 := by omega
  have hν_eq : (((d - 1 : ℕ) : ℝ) - 2) / 2 = ν := by
    dsimp only [ν]
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    ring
  obtain ⟨_, _, _, _, ymax, _, hsupp⟩ := exists_tsupport_subset_closedBall_prod_Icc f
  obtain ⟨B, hB_pos, hB⟩ := exists_bound_one_add_norm_rpow_mul_iteratedFDeriv_radialBesselLift f
  let C_H : ℝ := (2 * π) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) *
    (2 ^ d * (B * volume.real (closedBall (0 : E) ymax))) + 1
  refine ⟨C_H, by positivity, fun k {lam} hlam ↦ ?_⟩
  have hk1_pos : 0 < 1 + ‖k‖ := by linarith [norm_nonneg k]
  have h1lam_pos : 0 < 1 + lam := by linarith
  let h_k : ℝ → ℂ := fun y' ↦ fourierFirst (fun p ↦ ((rpowMulTestFun ν f p : ℝ) : ℂ)) k y'
  have hBk : ∀ m ≤ d, ∀ z : E,
      ‖iteratedFDeriv ℝ m (MeasureTheory.radialBesselLift (d - 1)
        ((((d - 1 : ℕ) : ℝ) - 2) / 2) h_k) z‖ ≤
        B * (1 + ‖k‖) ^ (-(d : ℝ)) := fun m hm z ↦ by
    rw [hν_eq, Real.rpow_neg hk1_pos.le, Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀ (pow_pos hk1_pos d), mul_comm]
    exact hB m hm k z
  have hU_bd := MeasureTheory.one_add_mul_rpow_neg_norm_unweightedHankel_le_of_tsupport_subset
    hd1 d (contDiff_fourierFirst_testFun (rpowMulTestFun ν f) k)
    (hasCompactSupport_fourierFirst_testFun (rpowMulTestFun ν f) k)
    (tsupport_fourierFirst_testFun_subset_Ioi (rpowMulTestFun ν f) k)
    ((tsupport_fourierFirst_testFun_subset
      ((tsupport_rpowMulTestFun_subset ν f).trans hsupp) k).trans fun _ hy' ↦ hy'.2)
    hBk hlam
  rw [hν_eq] at hU_bd
  rw [Real.rpow_neg h1lam_pos.le, Real.rpow_natCast,
    show C_H * (1 + ‖k‖) ^ (-(d : ℝ)) * ((1 + lam) ^ d)⁻¹ =
      (C_H * (1 + ‖k‖) ^ (-(d : ℝ))) / (1 + lam) ^ d by ring,
    le_div_iff₀ (pow_pos h1lam_pos d), mul_comm, hankelSecond_def]
  have hk_pow_nn : 0 ≤ (1 + ‖k‖) ^ (-(d : ℝ)) := Real.rpow_nonneg hk1_pos.le _
  calc (1 + lam) ^ d * (lam ^ (-ν) * ‖MeasureTheory.unweightedHankel ν h_k lam‖)
      ≤ (2 * π) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) *
          (2 ^ d * (B * (1 + ‖k‖) ^ (-(d : ℝ)) *
            volume.real (closedBall (0 : E) ymax))) := hU_bd
    _ = ((2 * π) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) *
          (2 ^ d * (B * volume.real (closedBall (0 : E) ymax)))) *
          (1 + ‖k‖) ^ (-(d : ℝ)) := by ring
    _ ≤ C_H * (1 + ‖k‖) ^ (-(d : ℝ)) := by
          dsimp only [C_H]
          gcongr
          linarith

private lemma image_mul_tan_Ioo_pi_div_two {y : ℝ} (hy : 0 < y) :
    (fun θ : ℝ ↦ y * Real.tan θ) '' Ioo (0 : ℝ) (π / 2) = Ioi (0 : ℝ) := by
  ext r
  simp only [mem_image, mem_Ioo, mem_Ioi]
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    exact mul_pos hy (tan_pos_Ioo hθ)
  · intro hr
    refine ⟨Real.arctan (r / y),
      ⟨Real.arctan_pos.mpr (div_pos hr hy), Real.arctan_lt_pi_div_two _⟩, ?_⟩
    rw [Real.tan_arctan, mul_div_cancel₀ _ hy.ne']

private lemma injOn_mul_tan_Ioo_pi_div_two {y : ℝ} (hy : 0 < y) :
    InjOn (fun θ : ℝ ↦ y * Real.tan θ) (Ioo (0 : ℝ) (π / 2)) := by
  intro θ₁ hθ₁ θ₂ hθ₂ heq
  have htan : Real.tan θ₁ = Real.tan θ₂ := mul_left_cancel₀ hy.ne' heq
  rw [← Real.arctan_tan (by linarith [Real.pi_pos, hθ₁.1]) hθ₁.2,
    ← Real.arctan_tan (by linarith [Real.pi_pos, hθ₂.1]) hθ₂.2, htan]

private lemma lintegral_Ioo_tan_sec_sq_eq {a : ℝ} (ha : 0 < a) :
    ∫⁻ θ in Ioo (0 : ℝ) (π / 2),
      ENNReal.ofReal ((1 + a * Real.tan θ) ^ (-2 : ℝ) * (a / Real.cos θ ^ 2)) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal ((1 + r) ^ (-2 : ℝ)) := by
  symm
  rw [← image_mul_tan_Ioo_pi_div_two ha]
  have hderiv : ∀ θ ∈ Ioo (0 : ℝ) (π / 2),
      HasDerivWithinAt (fun t : ℝ ↦ a * Real.tan t) (a / Real.cos θ ^ 2)
        (Ioo (0 : ℝ) (π / 2)) θ := fun θ hθ ↦ by
    simpa [div_eq_mul_inv] using
      ((Real.hasDerivAt_tan (cos_pos_Ioo hθ).ne').const_mul a).hasDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv
    (injOn_mul_tan_Ioo_pi_div_two ha) (fun r ↦ ENNReal.ofReal ((1 + r) ^ (-2 : ℝ)))]
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  have hjac : 0 < a / Real.cos θ ^ 2 := div_pos ha (pow_pos (cos_pos_Ioo hθ) 2)
  rw [abs_of_pos hjac, ← ENNReal.ofReal_mul hjac.le, mul_comm]

private lemma lintegral_Ioi_one_add_rpow_neg_two_lt_top :
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal ((1 + r) ^ (-2 : ℝ))) < ⊤ := by
  have hIoi1 : IntegrableOn (fun x : ℝ ↦ x ^ (-2 : ℝ)) (Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
  have hmp : MeasurePreserving (fun r : ℝ ↦ 1 + r) volume volume := by
    simpa only [add_comm] using measurePreserving_add_left volume (1 : ℝ)
  have hpre : (fun r : ℝ ↦ 1 + r) ⁻¹' Ioi (1 : ℝ) = Ioi (0 : ℝ) := by ext r; simp [mem_Ioi]
  have hshift : IntegrableOn (fun r : ℝ ↦ (1 + r) ^ (-2 : ℝ)) (Ioi (0 : ℝ)) := by
    have h := (hmp.integrableOn_comp_preimage
      (Homeomorph.addLeft (1 : ℝ)).measurableEmbedding).mpr hIoi1
    rwa [hpre] at h
  refine (hasFiniteIntegral_iff_ofReal ?_).mp hshift.hasFiniteIntegral
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  exact Real.rpow_nonneg (by linarith) _

private lemma lintegral_compl_zero_prod_Ioo_tan_sec_lt_top {d : ℕ} (hd : 2 ≤ d)
    {C : ℝ} (hC_nn : 0 ≤ C) :
    (∫⁻ k in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d - 1)))),
      ∫⁻ θ in Ioo (0 : ℝ) (π / 2),
        ENNReal.ofReal (C * (1 + ‖k‖) ^ (-(d : ℝ)) *
          ((1 + ‖k‖ * Real.tan θ) ^ (-2 : ℝ) * (‖k‖ / Real.cos θ ^ 2)))) < ⊤ := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let L₀ : ℝ≥0∞ := ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal ((1 + r) ^ (-2 : ℝ))
  have hinner : EqOn
      (fun k : E ↦ ∫⁻ θ in Ioo (0 : ℝ) (π / 2),
        ENNReal.ofReal (C * (1 + ‖k‖) ^ (-(d : ℝ)) *
          ((1 + ‖k‖ * Real.tan θ) ^ (-2 : ℝ) * (‖k‖ / Real.cos θ ^ 2))))
      (fun k : E ↦ ENNReal.ofReal (C * (1 + ‖k‖) ^ (-(d : ℝ))) * L₀)
      ({0}ᶜ : Set E) := fun k hk ↦ by
    have hrew : ∀ θ : ℝ,
        ENNReal.ofReal (C * (1 + ‖k‖) ^ (-(d : ℝ)) *
          ((1 + ‖k‖ * Real.tan θ) ^ (-2 : ℝ) * (‖k‖ / Real.cos θ ^ 2))) =
        ENNReal.ofReal (C * (1 + ‖k‖) ^ (-(d : ℝ))) *
          ENNReal.ofReal ((1 + ‖k‖ * Real.tan θ) ^ (-2 : ℝ) * (‖k‖ / Real.cos θ ^ 2)) := fun θ ↦
      ENNReal.ofReal_mul (mul_nonneg hC_nn (Real.rpow_nonneg (by positivity) _))
    simp_rw [hrew]
    have hmθ : Measurable fun θ : ℝ ↦
        ENNReal.ofReal ((1 + ‖k‖ * Real.tan θ) ^ (-2 : ℝ) * (‖k‖ / Real.cos θ ^ 2)) :=
      (((measurable_const.add (measurable_const.mul measurable_tan)).pow_const _).mul
        (measurable_const.div (Real.continuous_cos.measurable.pow_const 2))).ennreal_ofReal
    rw [lintegral_const_mul _ hmθ, lintegral_Ioo_tan_sec_sq_eq (norm_pos_iff.mpr hk)]
  rw [setLIntegral_congr_fun (measurableSet_singleton (0 : E)).compl hinner]
  have houter : (∫⁻ k in ({0}ᶜ : Set E), ENNReal.ofReal (C * (1 + ‖k‖) ^ (-(d : ℝ))) * L₀) ≤
      (∫⁻ k : E, ENNReal.ofReal (C * (1 + ‖k‖) ^ (-(d : ℝ)))) * L₀ := by
    have hm_k : Measurable fun k : E ↦ ENNReal.ofReal (C * (1 + ‖k‖) ^ (-(d : ℝ))) := by fun_prop
    rw [← lintegral_mul_const L₀ hm_k]
    exact setLIntegral_le_lintegral ({0}ᶜ : Set E) _
  have hint_k := (integrable_one_add_norm_rpow_neg hd).const_mul C
  have hfin_k : (∫⁻ k : E, ENNReal.ofReal (C * (1 + ‖k‖) ^ (-(d : ℝ)))) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun k ↦
      mul_nonneg hC_nn (Real.rpow_nonneg (by positivity) _))).mp hint_k.hasFiniteIntegral
  exact houter.trans_lt (ENNReal.mul_lt_top hfin_k lintegral_Ioi_one_add_rpow_neg_two_lt_top)

private lemma continuousOn_hankelSecond_of_continuous {d : ℕ}
    (H : EuclideanSpace ℝ (Fin (d - 1)) × ℝ → ℂ) (hH_cont : Continuous H)
    {C_H : ℝ} (hCH_nn : 0 ≤ C_H) (hH_bd : ∀ p, ‖H p‖ ≤ C_H)
    {ymin ymax : ℝ} (hymin : 0 < ymin) (hyle : ymin ≤ ymax)
    (hH_supp : ∀ k y', y' ∉ Icc ymin ymax → H (k, y') = 0) :
    ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin (d - 1)) × ℝ ↦
        hankelSecond d H q.1 (‖q.1‖ * Real.tan q.2))
      (({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d - 1)))) ×ˢ Ioo (0 : ℝ) (π / 2)) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let U₀ : Set (E × ℝ) := ({0}ᶜ : Set E) ×ˢ Ioo (0 : ℝ) (π / 2)
  let ν : ℝ := ((d : ℝ) - 3) / 2
  let G : (E × ℝ) → ℝ → ℂ := fun q y' ↦
    (Real.besselJ ν (y' * (‖q.1‖ * Real.tan q.2)) : ℂ) * H (q.1, y') * (y' : ℂ)
  have hrew : EqOn (fun q : E × ℝ ↦ hankelSecond d H q.1 (‖q.1‖ * Real.tan q.2))
      (fun q : E × ℝ ↦ ∫ y' in Icc ymin ymax, G q y') U₀ := fun q _ ↦ by
    dsimp only [G]
    rw [hankelSecond_def, MeasureTheory.unweightedHankel_def]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun y' hy' ↦ lt_of_lt_of_le hymin hy'.1) fun y' hy' ↦ ?_
    simp [hH_supp q.1 y' hy'.2]
  refine ContinuousOn.congr (fun q₀ hq₀ ↦ ?_) hrew
  have hk₀_pos : 0 < ‖q₀.1‖ := norm_pos_iff.mpr hq₀.1
  let r₀ : ℝ := ‖q₀.1‖ / 2
  have hr₀_pos : 0 < r₀ := half_pos hk₀_pos
  let a : ℝ := q₀.2 / 2
  let b : ℝ := (q₀.2 + π / 2) / 2
  have ha_pos : 0 < a := half_pos hq₀.2.1
  have hb_lt : b < π / 2 := by dsimp only [b]; linarith [hq₀.2.2]
  have ha_lt_b : a < b := by dsimp only [a, b]; linarith [hq₀.2.1, hq₀.2.2]
  have ha_mem : a ∈ Ioo (0 : ℝ) (π / 2) := ⟨ha_pos, lt_trans ha_lt_b hb_lt⟩
  have hb_mem : b ∈ Ioo (0 : ℝ) (π / 2) := ⟨lt_trans ha_pos ha_lt_b, hb_lt⟩
  let W : Set (E × ℝ) := ball q₀.1 r₀ ×ˢ Ioo a b
  have hW_nhds : W ∈ 𝓝 q₀ :=
    (isOpen_ball.prod isOpen_Ioo).mem_nhds
      ⟨mem_ball_self hr₀_pos, by dsimp only [a]; linarith [hq₀.2.1],
        by dsimp only [b]; linarith [hq₀.2.2]⟩
  let t_lo : ℝ := ymin * (r₀ * Real.tan a)
  let t_hi : ℝ := ymax * ((3 * r₀) * Real.tan b)
  have ht_lo_pos : 0 < t_lo := mul_pos hymin (mul_pos hr₀_pos (tan_pos_Ioo ha_mem))
  have hym : 0 < ymax := lt_of_lt_of_le hymin hyle
  have ht_mem : ∀ q ∈ W, ∀ y' ∈ Icc ymin ymax,
      y' * (‖q.1‖ * Real.tan q.2) ∈ Icc t_lo t_hi := fun q hq y' hy' ↦ by
    have hdist : ‖q.1 - q₀.1‖ < r₀ := by simpa [mem_ball, dist_eq_norm] using hq.1
    have hnorm_lo : r₀ ≤ ‖q.1‖ := by
      have hsub := norm_sub_norm_le q₀.1 q.1
      rw [norm_sub_rev] at hsub
      dsimp only [r₀] at hdist ⊢
      linarith
    have hnorm_hi : ‖q.1‖ ≤ 3 * r₀ := by
      have hadd : ‖q.1‖ ≤ ‖q₀.1‖ + ‖q.1 - q₀.1‖ := norm_le_insert' q.1 q₀.1
      dsimp only [r₀] at hdist ⊢
      linarith
    have hθ_mem : q.2 ∈ Ioo (0 : ℝ) (π / 2) := ⟨lt_trans ha_pos hq.2.1, lt_trans hq.2.2 hb_lt⟩
    have htan_lo : Real.tan a ≤ Real.tan q.2 :=
      Real.strictMonoOn_tan.monotoneOn ⟨by linarith [Real.pi_pos, ha_pos], ha_mem.2⟩
        ⟨by linarith [Real.pi_pos, hθ_mem.1], hθ_mem.2⟩ hq.2.1.le
    have htan_hi : Real.tan q.2 ≤ Real.tan b :=
      Real.strictMonoOn_tan.monotoneOn ⟨by linarith [Real.pi_pos, hθ_mem.1], hθ_mem.2⟩
        ⟨by linarith [Real.pi_pos, hb_mem.1], hb_mem.2⟩ hq.2.2.le
    have htan_a_pos : 0 < Real.tan a := tan_pos_Ioo ha_mem
    have hy'_pos : 0 < y' := lt_of_lt_of_le hymin hy'.1
    refine ⟨?_, ?_⟩
    · dsimp only [t_lo]
      exact mul_le_mul hy'.1 (mul_le_mul hnorm_lo htan_lo htan_a_pos.le (norm_nonneg q.1))
        (mul_pos hr₀_pos htan_a_pos).le hy'_pos.le
    · dsimp only [t_hi]
      exact mul_le_mul hy'.2
        (mul_le_mul hnorm_hi htan_hi (tan_pos_Ioo hθ_mem).le (by positivity))
        (mul_nonneg (norm_nonneg q.1) (tan_pos_Ioo hθ_mem).le) hym.le
  have hbessel_Icc : ContinuousOn (Real.besselJ ν) (Icc t_lo t_hi) := fun t ht ↦
    (Real.hasDerivAt_besselJ ν (lt_of_lt_of_le ht_lo_pos ht.1)).continuousAt.continuousWithinAt
  obtain ⟨M_J, hM_J⟩ := isCompact_Icc.exists_bound_of_continuousOn hbessel_Icc
  let B_q : ℝ := max M_J 0 * C_H * ymax
  have hcontAt : ContinuousAt (fun q ↦ ∫ y' in Icc ymin ymax, G q y') q₀ := by
    refine continuousAt_of_dominated (bound := fun _ ↦ B_q) ?_ ?_
      (integrableOn_const measure_Icc_lt_top.ne) ?_
    · filter_upwards [hW_nhds] with q hq
      have hGy_cont : ContinuousOn (G q) (Icc ymin ymax) := by
        have hJ_y : ContinuousOn
            (fun y' : ℝ ↦ (Real.besselJ ν (y' * (‖q.1‖ * Real.tan q.2)) : ℂ))
            (Icc ymin ymax) :=
          Complex.continuous_ofReal.comp_continuousOn <|
            hbessel_Icc.comp (continuousOn_id.mul continuousOn_const)
              fun y' hy' ↦ ht_mem q hq y' hy'
        have hH_y : ContinuousOn (fun y' : ℝ ↦ H (q.1, y')) (Icc ymin ymax) :=
          (hH_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
        exact (hJ_y.mul hH_y).mul Complex.continuous_ofReal.continuousOn
      exact hGy_cont.aestronglyMeasurable measurableSet_Icc
    · filter_upwards [hW_nhds] with q hq
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y' hy'
      have hy'_pos : 0 < y' := lt_of_lt_of_le hymin hy'.1
      have hJ_le : ‖Real.besselJ ν (y' * (‖q.1‖ * Real.tan q.2))‖ ≤ max M_J 0 :=
        (hM_J _ (ht_mem q hq y' hy')).trans (le_max_left _ _)
      dsimp only [G, B_q]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hy'_pos.le]
      exact mul_le_mul (mul_le_mul hJ_le (hH_bd (q.1, y')) (norm_nonneg _) (le_max_right _ _))
        hy'.2 hy'_pos.le (mul_nonneg (le_max_right _ _) hCH_nn)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with y' hy'
      have hy'_pos : 0 < y' := lt_of_lt_of_le hymin hy'.1
      have harg0 : 0 < y' * (‖q₀.1‖ * Real.tan q₀.2) :=
        mul_pos hy'_pos (mul_pos hk₀_pos (tan_pos_Ioo hq₀.2))
      have harg_at : ContinuousAt (fun q : E × ℝ ↦ y' * (‖q.1‖ * Real.tan q.2)) q₀ :=
        continuousAt_const.mul (continuous_fst.norm.continuousAt.mul
          ((Real.continuousAt_tan.mpr (cos_pos_Ioo hq₀.2).ne').comp continuous_snd.continuousAt))
      have hJ_at : ContinuousAt
          (fun q : E × ℝ ↦ (Real.besselJ ν (y' * (‖q.1‖ * Real.tan q.2)) : ℂ)) q₀ :=
        Complex.continuous_ofReal.continuousAt.comp
          (ContinuousAt.comp (g := Real.besselJ ν)
            (f := fun q : E × ℝ ↦ y' * (‖q.1‖ * Real.tan q.2))
            (Real.hasDerivAt_besselJ ν harg0).continuousAt harg_at)
      have hH_at : ContinuousAt (fun q : E × ℝ ↦ H (q.1, y')) q₀ :=
        (hH_cont.comp (continuous_fst.prodMk continuous_const)).continuousAt
      exact (hJ_at.mul hH_at).mul continuousAt_const
  exact hcontAt.continuousWithinAt

private lemma continuousOn_hankelSecond_fourierFirst_mul_tan {d : ℕ}
    (f : 𝓓(upperHalfSpace d, ℝ)) :
    ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin (d - 1)) × ℝ ↦
        hankelSecond d
            (fun p ↦ fourierFirst
              (fun r ↦ ((rpowMulTestFun (((d : ℝ) - 3) / 2) f r : ℝ) : ℂ)) p.1 p.2)
            q.1 (‖q.1‖ * Real.tan q.2))
      (({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d - 1)))) ×ˢ Ioo (0 : ℝ) (π / 2)) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let f₀ : 𝓓(upperHalfSpace d, ℝ) := rpowMulTestFun (((d : ℝ) - 3) / 2) f
  obtain ⟨R, _, ymin, hymin, ymax, hyle, hsupp₀⟩ := exists_tsupport_subset_closedBall_prod_Icc f₀
  obtain ⟨C₀, hC₀⟩ :=
    f₀.contDiff.continuous.bounded_above_of_compact_support f₀.hasCompactSupport
  have hfour_eq : ∀ p : E × ℝ, fourierFirst (fun q ↦ (f₀ q : ℂ)) p.1 p.2 =
      ∫ x in closedBall (0 : E) R,
        Complex.exp (-Complex.I * (⟪x, p.1⟫ : ℂ)) * (f₀ (x, p.2) : ℂ) :=
    fun p ↦ fourierFirst_testFun_eq_setIntegral hsupp₀ p.1 p.2
  have hfour_cont : Continuous fun p : E × ℝ ↦ fourierFirst (fun q ↦ (f₀ q : ℂ)) p.1 p.2 := by
    rw [funext hfour_eq]
    refine continuous_of_dominated (bound := fun _ ↦ C₀) ?_ ?_
      (integrableOn_const measure_closedBall_lt_top.ne) ?_
    · exact fun p ↦ (by fun_prop : Continuous fun x : E ↦
        Complex.exp (-Complex.I * (⟪x, p.1⟫ : ℂ)) * (f₀ (x, p.2) : ℂ)).aestronglyMeasurable
    · refine fun p ↦ Eventually.of_forall fun x ↦ ?_
      rw [norm_mul, norm_cexp_neg_I_inner, one_mul, Complex.norm_real]
      exact hC₀ _
    · exact Eventually.of_forall fun x ↦ by fun_prop
  let C_four : ℝ := max C₀ 0 * volume.real (closedBall (0 : E) R)
  have hfour_bd : ∀ p : E × ℝ, ‖fourierFirst (fun q ↦ (f₀ q : ℂ)) p.1 p.2‖ ≤ C_four := fun p ↦ by
    rw [hfour_eq p]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hle : ∀ x : E,
        ‖Complex.exp (-Complex.I * (⟪x, p.1⟫ : ℂ)) * (f₀ (x, p.2) : ℂ)‖ ≤ max C₀ 0 := fun x ↦ by
      rw [norm_mul, norm_cexp_neg_I_inner, one_mul, Complex.norm_real]
      exact (hC₀ _).trans (le_max_left _ _)
    have hint_f : IntegrableOn
        (fun x : E ↦ ‖Complex.exp (-Complex.I * (⟪x, p.1⟫ : ℂ)) * (f₀ (x, p.2) : ℂ)‖)
        (closedBall (0 : E) R) :=
      (by fun_prop : Continuous fun x : E ↦
        ‖Complex.exp (-Complex.I * (⟪x, p.1⟫ : ℂ)) * (f₀ (x, p.2) : ℂ)‖).continuousOn
        |>.integrableOn_compact (isCompact_closedBall 0 R)
    refine (setIntegral_mono hint_f
      (integrableOn_const measure_closedBall_lt_top.ne) hle).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  refine continuousOn_hankelSecond_of_continuous _ hfour_cont (by positivity) hfour_bd hymin hyle
    fun k y' hy' ↦ ?_
  exact image_eq_zero_of_notMem_tsupport
    fun hm ↦ hy' (tsupport_fourierFirst_testFun_subset hsupp₀ k hm)

/-- Joint Fubini integrability: for `d ≥ 2`, `f : 𝓓(upperHalfSpace d, ℝ)`, `x : ℝ^{d - 1}`, and
`y > 0`, the function
`(k, θ) ↦ hankelSecond d (fun p ↦ fourierFirst (y^((d-3)/2) f) p.1 p.2) k (‖k‖ tan θ) *
  J_{(d-3)/2}(‖k‖ tan θ * y) * exp(i ⟪x, k⟫) * (‖k‖^2 tan θ / cos^2 θ)`
is integrable on `ℝ^{d - 1} × (0, π / 2)`. -/
theorem integrableOn_fourier_hankel_bessel_prod {d : ℕ} (hd : 2 ≤ d)
    (f : 𝓓(upperHalfSpace d, ℝ)) (x : EuclideanSpace ℝ (Fin (d - 1))) {y : ℝ} (hy : 0 < y) :
    IntegrableOn
      (fun q : EuclideanSpace ℝ (Fin (d - 1)) × ℝ ↦
        hankelSecond d
            (fun p ↦ fourierFirst
              (fun r ↦ ((rpowMulTestFun (((d : ℝ) - 3) / 2) f r : ℝ) : ℂ)) p.1 p.2)
            q.1 (‖q.1‖ * Real.tan q.2) *
          (Real.besselJ (((d : ℝ) - 3) / 2) (‖q.1‖ * Real.tan q.2 * y) : ℂ) *
          Complex.exp (Complex.I * (⟪x, q.1⟫ : ℂ)) *
          ((‖q.1‖ ^ 2 * Real.tan q.2 / Real.cos q.2 ^ 2 : ℝ) : ℂ))
      (univ ×ˢ Ioo (0 : ℝ) (π / 2)) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let ν : ℝ := ((d : ℝ) - 3) / 2
  let F : E × ℝ → ℂ := fun q ↦
    hankelSecond d
        (fun p ↦ fourierFirst (fun r ↦ ((rpowMulTestFun ν f r : ℝ) : ℂ)) p.1 p.2)
        q.1 (‖q.1‖ * Real.tan q.2) *
      (Real.besselJ ν (‖q.1‖ * Real.tan q.2 * y) : ℂ) *
      Complex.exp (Complex.I * (⟪x, q.1⟫ : ℂ)) *
      ((‖q.1‖ ^ 2 * Real.tan q.2 / Real.cos q.2 ^ 2 : ℝ) : ℂ)
  let A : Set (E × ℝ) := univ ×ˢ Ioo (0 : ℝ) (π / 2)
  let U₀ : Set (E × ℝ) := ({0}ᶜ : Set E) ×ˢ Ioo (0 : ℝ) (π / 2)
  have hU₀_open : IsOpen U₀ := isOpen_ne.prod isOpen_Ioo
  have _hne : Nonempty (Fin (d - 1)) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial E := inferInstance
  have hnull : volume (A \ U₀) = 0 := by
    have hdiff : A \ U₀ = ({0} : Set E) ×ˢ Ioo (0 : ℝ) (π / 2) := by
      ext ⟨k, θ⟩
      constructor
      · rintro ⟨⟨_, hθ⟩, hnot⟩
        exact ⟨by_contra fun hk ↦ hnot ⟨hk, hθ⟩, hθ⟩
      · rintro ⟨rfl, hθ⟩
        exact ⟨⟨mem_univ _, hθ⟩, fun h ↦ h.1 rfl⟩
    rw [hdiff, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
  have hNull_int : IntegrableOn F (A \ U₀) := by
    rw [IntegrableOn, Measure.restrict_eq_zero.mpr hnull]
    exact integrable_zero_measure
  have hF_cont : ContinuousOn F U₀ := by
    have h1 := continuousOn_hankelSecond_fourierFirst_mul_tan f
    have h2 : ContinuousOn
        (fun q : E × ℝ ↦ (Real.besselJ ν (‖q.1‖ * Real.tan q.2 * y) : ℂ)) U₀ := by
      refine Complex.continuous_ofReal.comp_continuousOn fun q hq ↦ ?_
      have harg : 0 < ‖q.1‖ * Real.tan q.2 * y :=
        mul_pos (mul_pos (norm_pos_iff.mpr hq.1) (tan_pos_Ioo hq.2)) hy
      have hJ := (Real.hasDerivAt_besselJ ν harg).continuousAt
      have harg_cont : ContinuousAt (fun q' : E × ℝ ↦ ‖q'.1‖ * Real.tan q'.2 * y) q :=
        ((continuous_fst.norm.continuousAt).mul
          ((Real.continuousAt_tan.mpr (cos_pos_Ioo hq.2).ne').comp continuous_snd.continuousAt)).mul
          continuousAt_const
      exact (ContinuousAt.comp (g := Real.besselJ ν)
        (f := fun q' : E × ℝ ↦ ‖q'.1‖ * Real.tan q'.2 * y) hJ harg_cont).continuousWithinAt
    have h3 : ContinuousOn (fun q : E × ℝ ↦ Complex.exp (Complex.I * (⟪x, q.1⟫ : ℂ))) U₀ :=
      (by fun_prop : Continuous fun q : E × ℝ ↦
        Complex.exp (Complex.I * (⟪x, q.1⟫ : ℂ))).continuousOn
    have h4 : ContinuousOn
        (fun q : E × ℝ ↦ ((‖q.1‖ ^ 2 * Real.tan q.2 / Real.cos q.2 ^ 2 : ℝ) : ℂ)) U₀ := by
      refine Complex.continuous_ofReal.comp_continuousOn ?_
      refine ContinuousOn.div ?_ ((Real.continuous_cos.comp continuous_snd).continuousOn.pow 2)
        fun q hq ↦ pow_ne_zero 2 (cos_pos_Ioo hq.2).ne'
      exact (continuous_fst.norm.pow 2).continuousOn.mul
        (Real.continuousOn_tan.comp continuous_snd.continuousOn fun q hq ↦ (cos_pos_Ioo hq.2).ne')
    exact ((h1.mul h2).mul h3).mul h4
  have hU₀_meas : AEStronglyMeasurable F (volume.restrict U₀) :=
    hF_cont.aestronglyMeasurable hU₀_open.measurableSet
  obtain ⟨C_H, hCH_pos, hU_decay⟩ := exists_hankelSecond_fourierFirst_decay_bound hd f
  have hd1 : 1 ≤ d - 1 := by omega
  let C₂ : ℝ := (2 * π) ^ (-(((d - 1 : ℕ) : ℝ) / 2)) * (volume : Measure E).toSphere.real univ
  have hJ_bd : ∀ t : ℝ, 0 < t → |t ^ (-ν) * Real.besselJ ν t| ≤ C₂ := by
    intro t ht
    let i₀ : Fin (d - 1) := ⟨0, hd1⟩
    let x : E := EuclideanSpace.single i₀ t
    have hx_norm : ‖x‖ = t := by
      rw [EuclideanSpace.norm_eq,
        Fintype.sum_eq_single i₀ (fun j hj ↦ by
          have hxj : x j = 0 := by simp [x, hj]
          simp [hxj]),
        PiLp.single_eq_same, Real.norm_of_nonneg ht.le, Real.sqrt_sq ht.le]
    have hx_ne : x ≠ 0 := norm_pos_iff.mp (hx_norm ▸ ht)
    have hν_eq : (((d - 1 : ℕ) : ℝ) - 2) / 2 = ν := by
      dsimp only [ν]
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      ring
    have hsp := MeasureTheory.integral_toSphere_cexp_neg_inner_all hd1 hx_ne
    have hnorm_sp : ‖∫ u : sphere (0 : E) 1,
        Complex.exp (-Complex.I * (⟪x, (u : E)⟫ : ℂ))
        ∂(volume : Measure E).toSphere‖ ≤
        (volume : Measure E).toSphere.real univ := by
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      simp_rw [norm_cexp_neg_I_inner]
      simp [Measure.real]
    rw [hsp, Complex.norm_real, Real.norm_eq_abs, hx_norm, hν_eq, mul_assoc, abs_mul]
      at hnorm_sp
    have hA_pos : 0 < (2 * π) ^ (((d - 1 : ℕ) : ℝ) / 2) := by positivity
    rw [abs_of_pos hA_pos, ← le_div_iff₀' hA_pos, div_eq_inv_mul,
      ← Real.rpow_neg (by positivity)] at hnorm_sp
    exact hnorm_sp
  let C₁ : ℝ := C_H * C₂ * y ^ ν
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hU₀_fin : HasFiniteIntegral F (volume.restrict U₀) := by
    let H : E → ℝ → ℝ≥0∞ := fun k θ ↦
      ENNReal.ofReal (C₁ * (1 + ‖k‖) ^ (-(d : ℝ)) *
        ((1 + ‖k‖ * Real.tan θ) ^ (-2 : ℝ) * (‖k‖ / Real.cos θ ^ 2)))
    have hH_meas : Measurable (Function.uncurry H) := by
      have h1 : Measurable fun p : E × ℝ ↦ C₁ * (1 + ‖p.1‖) ^ (-(d : ℝ)) := by fun_prop
      have h2 : Measurable fun p : E × ℝ ↦ (1 + ‖p.1‖ * Real.tan p.2) ^ (-2 : ℝ) :=
        (measurable_const.add (continuous_fst.norm.measurable.mul
          (measurable_tan.comp measurable_snd))).pow_const _
      have h3 : Measurable fun p : E × ℝ ↦ ‖p.1‖ / Real.cos p.2 ^ 2 :=
        continuous_fst.norm.measurable.div (Real.continuous_cos.measurable.comp measurable_snd
          |>.pow_const 2)
      exact (h1.mul (h2.mul h3)).ennreal_ofReal
    have hbd_ae : ∀ᵐ q ∂(volume.restrict U₀), ‖F q‖ₑ ≤ H q.1 q.2 := by
      filter_upwards [ae_restrict_mem hU₀_open.measurableSet] with q hq
      obtain ⟨k, θ⟩ := q
      have hk_pos : 0 < ‖k‖ := norm_pos_iff.mpr hq.1
      have htan_pos : 0 < Real.tan θ := tan_pos_Ioo hq.2
      have hcos_pos : 0 < Real.cos θ := cos_pos_Ioo hq.2
      let lam : ℝ := ‖k‖ * Real.tan θ
      have hlam_pos : 0 < lam := mul_pos hk_pos htan_pos
      have h1lam_pos : 0 < 1 + lam := by linarith
      have hU_bd' := hU_decay k hlam_pos
      have hJ_fac : |(lam * y) ^ (-ν) * Real.besselJ ν (lam * y)| ≤ C₂ :=
        hJ_bd (lam * y) (mul_pos hlam_pos hy)
      have hpow_lam : lam ^ (2 * ν + 1) ≤ (1 + lam) ^ ((d : ℝ) - 2) := by
        have hexp : 2 * ν + 1 = (d : ℝ) - 2 := by dsimp only [ν]; ring
        have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        rw [hexp]
        exact Real.rpow_le_rpow hlam_pos.le (by linarith) (by linarith)
      have hcomb_lam :
          (1 + lam) ^ (-(d : ℝ)) * (1 + lam) ^ ((d : ℝ) - 2) = (1 + lam) ^ (-2 : ℝ) := by
        rw [← Real.rpow_add h1lam_pos]; congr 1; ring
      have hJ_abs : |(lam * y) ^ (-ν) * Real.besselJ ν (lam * y)| =
          lam ^ (-ν) * y ^ (-ν) * |Real.besselJ ν (lam * y)| := by
        rw [abs_mul, Real.mul_rpow hlam_pos.le hy.le, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos hlam_pos _), abs_of_pos (Real.rpow_pos_of_pos hy _)]
      have hy_cancel : y ^ ν * y ^ (-ν) = 1 := by
        rw [← Real.rpow_add hy, add_neg_cancel, Real.rpow_zero]
      have hpow2 : lam ^ (-ν) * lam ^ (-ν) * lam ^ (2 * ν + 1) = lam := by
        rw [← Real.rpow_add hlam_pos, ← Real.rpow_add hlam_pos,
          show -ν + -ν + (2 * ν + 1) = 1 by ring, Real.rpow_one]
      have hnorm_fac : ‖F (k, θ)‖ =
          (lam ^ (-ν) * ‖hankelSecond d (fun p ↦ fourierFirst
              (fun r ↦ ((rpowMulTestFun ν f r : ℝ) : ℂ)) p.1 p.2) k lam‖) *
            (y ^ ν * |(lam * y) ^ (-ν) * Real.besselJ ν (lam * y)|) *
            lam ^ (2 * ν + 1) * (‖k‖ / Real.cos θ ^ 2) := by
        dsimp only [F]
        rw [norm_mul, norm_mul, norm_mul, norm_cexp_I_inner, mul_one, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), hJ_abs]
        change ‖hankelSecond d (fun p ↦ fourierFirst
              (fun r ↦ ((rpowMulTestFun ν f r : ℝ) : ℂ)) p.1 p.2) k lam‖ *
            |Real.besselJ ν (lam * y)| * (‖k‖ ^ 2 * Real.tan θ / Real.cos θ ^ 2) = _
        rw [show ‖k‖ ^ 2 * Real.tan θ / Real.cos θ ^ 2 = lam * (‖k‖ / Real.cos θ ^ 2) by
          dsimp only [lam]; ring]
        calc _ = ‖hankelSecond d (fun p ↦ fourierFirst
                  (fun r ↦ ((rpowMulTestFun ν f r : ℝ) : ℂ)) p.1 p.2) k lam‖ *
                ((y ^ ν * y ^ (-ν)) * |Real.besselJ ν (lam * y)|) *
                ((lam ^ (-ν) * lam ^ (-ν) * lam ^ (2 * ν + 1)) * (‖k‖ / Real.cos θ ^ 2)) := by
              rw [hy_cancel, hpow2, one_mul]
          _ = _ := by ring
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hnorm_fac]
      calc (lam ^ (-ν) * ‖hankelSecond d (fun p ↦ fourierFirst
              (fun r ↦ ((rpowMulTestFun ν f r : ℝ) : ℂ)) p.1 p.2) k lam‖) *
            (y ^ ν * |(lam * y) ^ (-ν) * Real.besselJ ν (lam * y)|) *
            lam ^ (2 * ν + 1) * (‖k‖ / Real.cos θ ^ 2)
          ≤ (C_H * (1 + ‖k‖) ^ (-(d : ℝ)) * (1 + lam) ^ (-(d : ℝ))) * (y ^ ν * C₂) *
              (1 + lam) ^ ((d : ℝ) - 2) * (‖k‖ / Real.cos θ ^ 2) := by gcongr
        _ = C₁ * (1 + ‖k‖) ^ (-(d : ℝ)) *
              (((1 + lam) ^ (-(d : ℝ)) * (1 + lam) ^ ((d : ℝ) - 2)) *
                (‖k‖ / Real.cos θ ^ 2)) := by dsimp only [C₁]; ring
        _ = C₁ * (1 + ‖k‖) ^ (-(d : ℝ)) *
              ((1 + lam) ^ (-2 : ℝ) * (‖k‖ / Real.cos θ ^ 2)) := by rw [hcomb_lam]
    have hH_lint : (∫⁻ q in U₀, H q.1 q.2) < ⊤ := by
      rw [show (volume : Measure (E × ℝ)).restrict U₀ =
          (volume.restrict ({0}ᶜ : Set E)).prod (volume.restrict (Ioo (0 : ℝ) (π / 2))) by
        rw [Measure.volume_eq_prod, Measure.prod_restrict]]
      change (∫⁻ q : E × ℝ, Function.uncurry H q ∂((volume.restrict ({0}ᶜ : Set E)).prod
        (volume.restrict (Ioo (0 : ℝ) (π / 2))))) < ⊤
      rw [lintegral_prod _ hH_meas.aemeasurable]
      exact lintegral_compl_zero_prod_Ioo_tan_sec_lt_top hd hC₁_nn
    exact (lintegral_mono_ae hbd_ae).trans_lt hH_lint
  have hU₀_int : IntegrableOn F U₀ := ⟨hU₀_meas, hU₀_fin⟩
  exact (hU₀_int.union hNull_int).mono_set fun q hq ↦ by
    by_cases hq' : q ∈ U₀
    · exact Or.inl hq'
    · exact Or.inr ⟨hq, hq'⟩

end JointFubiniIntegrability

section BackprojectionIntegrability

/-- Radial-weight reduction for the conical back-projection integrand: for `d ≥ 2`, `p : ℝ`,
`f : 𝓓(upperHalfSpace d, ℝ)`, `u : ℝ^{d - 1}`, and `θ ∈ (0, π / 2)`,
`(cos θ ^ (1 + p))⁻¹ * ℐ^{(1 - d)} ℛ^{(p)} f (u, θ) =
  (cos θ)⁻¹ * ℐ^{(1 - d)} ℛ^{(0)} (y ^ (-p) f) (u, θ)`. -/
theorem inv_cos_rpow_mul_rieszFirst_conicalRadon {d : ℕ} (hd : 2 ≤ d) (p : ℝ)
    (f : 𝓓(upperHalfSpace d, ℝ)) (u : EuclideanSpace ℝ (Fin (d - 1))) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) (π / 2)) :
    (((Real.cos θ ^ (1 + p))⁻¹ : ℝ) : ℂ) *
        rieszFirst d (fun q ↦ (conicalRadon d p f q.1 q.2 : ℂ)) u θ =
      (((Real.cos θ)⁻¹ : ℝ) : ℂ) *
        rieszFirst d (fun q ↦ (conicalRadon d 0 (rpowMulTestFun (-p) f) q.1 q.2 : ℂ)) u θ := by
  have hcos : 0 < Real.cos θ := cos_pos_Ioo hθ
  rw [rieszFirst_conicalRadon_eq_cos_rpow_mul hd p f u hθ, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  rw [← Real.rpow_neg hcos.le, ← Real.rpow_add hcos, show -(1 + p) + p = -1 by ring,
    Real.rpow_neg_one]

private lemma exists_norm_rpow_mul_fourierFirst_conicalRadon_zero_le {d : ℕ} (hd : 2 ≤ d)
    (f₀ : 𝓓(upperHalfSpace d, ℝ)) :
    ∃ C > (0 : ℝ), ∀ {k : EuclideanSpace ℝ (Fin (d - 1))}, k ≠ 0 →
      ∀ {θ : ℝ}, θ ∈ Ioo (0 : ℝ) (π / 2) →
        (Real.cos θ)⁻¹ * (‖k‖ ^ ((d : ℝ) - 1) *
          ‖fourierFirst (fun q ↦ (conicalRadon d 0 f₀ q.1 q.2 : ℂ)) k θ‖) ≤
          C * (1 + ‖k‖) ^ (-(d : ℝ)) *
            ((1 + ‖k‖ * Real.tan θ) ^ (-2 : ℝ) * (‖k‖ / Real.cos θ ^ 2)) := by
  let ν : ℝ := ((d : ℝ) - 3) / 2
  obtain ⟨C_H, hCH_pos, hU_decay⟩ := exists_hankelSecond_fourierFirst_decay_bound hd f₀
  let C : ℝ := (2 * π) ^ (((d : ℝ) - 1) / 2) * C_H
  refine ⟨C, by positivity, fun {k} hk {θ} hθ ↦ ?_⟩
  have hk_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have hcos_pos : 0 < Real.cos θ := cos_pos_Ioo hθ
  have htan_pos : 0 < Real.tan θ := tan_pos_Ioo hθ
  let lam : ℝ := ‖k‖ * Real.tan θ
  have hlam_pos : 0 < lam := mul_pos hk_pos htan_pos
  have h1lam_pos : 0 < 1 + lam := by linarith
  rw [fourierslice_zero hd f₀ hk hθ, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  let H_val : ℝ := ‖hankelSecond d
    (fun p ↦ fourierFirst (fun q ↦ ((rpowMulTestFun ν f₀ q : ℝ) : ℂ)) p.1 p.2) k lam‖
  have hU_bd : H_val ≤ C_H * (1 + ‖k‖) ^ (-(d : ℝ)) * (1 + lam) ^ (-(d : ℝ)) * lam ^ ν := by
    have h := mul_le_mul_of_nonneg_right (hU_decay k hlam_pos)
      (Real.rpow_nonneg hlam_pos.le ν)
    have hcancel : lam ^ (-ν) * H_val * lam ^ ν = H_val := by
      calc lam ^ (-ν) * H_val * lam ^ ν = (lam ^ (-ν) * lam ^ ν) * H_val := by ring
        _ = 1 * H_val := by rw [← Real.rpow_add hlam_pos, neg_add_cancel, Real.rpow_zero]
        _ = H_val := one_mul H_val
    rwa [hcancel] at h
  have halg : (Real.cos θ)⁻¹ * (‖k‖ ^ ((d : ℝ) - 1) *
        ((2 * π) ^ (((d : ℝ) - 1) / 2) * (Real.tan θ ^ (((d : ℝ) - 1) / 2) / Real.cos θ) *
          ‖k‖ ^ ((3 - (d : ℝ)) / 2) * lam ^ ν)) =
      (2 * π) ^ (((d : ℝ) - 1) / 2) * lam ^ ((d : ℝ) - 2) * (‖k‖ / Real.cos θ ^ 2) := by
    have hlam_ν : lam ^ ν = ‖k‖ ^ (((d : ℝ) - 3) / 2) * Real.tan θ ^ (((d : ℝ) - 3) / 2) :=
      Real.mul_rpow hk_pos.le htan_pos.le
    have hk_comb : ‖k‖ ^ ((d : ℝ) - 1) * ‖k‖ ^ ((3 - (d : ℝ)) / 2) *
        ‖k‖ ^ (((d : ℝ) - 3) / 2) = ‖k‖ ^ ((d : ℝ) - 2) * ‖k‖ := by
      rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos, ← Real.rpow_add_one hk_pos.ne']
      congr 1; ring
    have htan_comb : Real.tan θ ^ (((d : ℝ) - 1) / 2) * Real.tan θ ^ (((d : ℝ) - 3) / 2) =
        Real.tan θ ^ ((d : ℝ) - 2) := by
      rw [← Real.rpow_add htan_pos]; congr 1; ring
    have hlam_d2 : ‖k‖ ^ ((d : ℝ) - 2) * Real.tan θ ^ ((d : ℝ) - 2) = lam ^ ((d : ℝ) - 2) :=
      (Real.mul_rpow hk_pos.le htan_pos.le).symm
    rw [hlam_ν]
    calc _ = (2 * π) ^ (((d : ℝ) - 1) / 2) *
            ((‖k‖ ^ ((d : ℝ) - 1) * ‖k‖ ^ ((3 - (d : ℝ)) / 2) * ‖k‖ ^ (((d : ℝ) - 3) / 2)) *
              (Real.tan θ ^ (((d : ℝ) - 1) / 2) * Real.tan θ ^ (((d : ℝ) - 3) / 2))) *
            ((Real.cos θ)⁻¹ / Real.cos θ) := by ring
      _ = (2 * π) ^ (((d : ℝ) - 1) / 2) *
            ((‖k‖ ^ ((d : ℝ) - 2) * Real.tan θ ^ ((d : ℝ) - 2)) * ‖k‖) *
            ((Real.cos θ)⁻¹ / Real.cos θ) := by rw [hk_comb, htan_comb]; ring
      _ = (2 * π) ^ (((d : ℝ) - 1) / 2) * lam ^ ((d : ℝ) - 2) *
            (‖k‖ / Real.cos θ ^ 2) := by
            rw [hlam_d2]
            field_simp [hcos_pos.ne']
  have hlam_le : lam ^ ((d : ℝ) - 2) * (1 + lam) ^ (-(d : ℝ)) ≤ (1 + lam) ^ (-2 : ℝ) := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    calc lam ^ ((d : ℝ) - 2) * (1 + lam) ^ (-(d : ℝ))
        ≤ (1 + lam) ^ ((d : ℝ) - 2) * (1 + lam) ^ (-(d : ℝ)) := by
          gcongr
          linarith
      _ = (1 + lam) ^ (-2 : ℝ) := by rw [← Real.rpow_add h1lam_pos]; congr 1; ring
  calc (Real.cos θ)⁻¹ * (‖k‖ ^ ((d : ℝ) - 1) *
        (((2 * π) ^ (((d : ℝ) - 1) / 2) * (Real.tan θ ^ (((d : ℝ) - 1) / 2) / Real.cos θ) *
          ‖k‖ ^ ((3 - (d : ℝ)) / 2)) * H_val))
      ≤ (Real.cos θ)⁻¹ * (‖k‖ ^ ((d : ℝ) - 1) *
          (((2 * π) ^ (((d : ℝ) - 1) / 2) * (Real.tan θ ^ (((d : ℝ) - 1) / 2) / Real.cos θ) *
            ‖k‖ ^ ((3 - (d : ℝ)) / 2)) *
            (C_H * (1 + ‖k‖) ^ (-(d : ℝ)) * (1 + lam) ^ (-(d : ℝ)) * lam ^ ν))) := by gcongr
    _ = C_H * (1 + ‖k‖) ^ (-(d : ℝ)) * (1 + lam) ^ (-(d : ℝ)) *
          ((Real.cos θ)⁻¹ * (‖k‖ ^ ((d : ℝ) - 1) *
            ((2 * π) ^ (((d : ℝ) - 1) / 2) * (Real.tan θ ^ (((d : ℝ) - 1) / 2) / Real.cos θ) *
              ‖k‖ ^ ((3 - (d : ℝ)) / 2) * lam ^ ν))) := by ring
    _ = C * (1 + ‖k‖) ^ (-(d : ℝ)) *
          (lam ^ ((d : ℝ) - 2) * (1 + lam) ^ (-(d : ℝ))) * (‖k‖ / Real.cos θ ^ 2) := by
          rw [halg]; dsimp only [C]; ring
    _ ≤ C * (1 + ‖k‖) ^ (-(d : ℝ)) * (1 + lam) ^ (-2 : ℝ) * (‖k‖ / Real.cos θ ^ 2) := by gcongr
    _ = C * (1 + ‖k‖) ^ (-(d : ℝ)) *
          ((1 + ‖k‖ * Real.tan θ) ^ (-2 : ℝ) * (‖k‖ / Real.cos θ ^ 2)) := by
          dsimp only [lam]; ring

/-- Joint continuity of `(u, θ) ↦ rieszFirst d (fun q ↦ (conicalRadon d p f q.1 q.2 : ℂ)) u θ`
on `ℝ^{d - 1} × (0, π / 2)` for `d ≥ 2`. -/
theorem continuousOn_rieszFirst_conicalRadon {d : ℕ} (hd : 2 ≤ d) (p : ℝ)
    (f : 𝓓(upperHalfSpace d, ℝ)) :
    ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin (d - 1)) × ℝ ↦
        rieszFirst d (fun r ↦ (conicalRadon d p f r.1 r.2 : ℂ)) q.1 q.2)
      (univ ×ˢ Ioo (0 : ℝ) (π / 2)) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  have _hne : Nonempty (Fin (d - 1)) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial E := inferInstance
  let f₀ : 𝓓(upperHalfSpace d, ℝ) := rpowMulTestFun (-p) f
  have hzero_cont : ContinuousOn
      (fun q : E × ℝ ↦ rieszFirst d (fun r ↦ (conicalRadon d 0 f₀ r.1 r.2 : ℂ)) q.1 q.2)
      (univ ×ˢ Ioo (0 : ℝ) (π / 2)) := by
    let ν : ℝ := ((d : ℝ) - 3) / 2
    let K : (E × ℝ) → E → ℂ := fun q k ↦
      Complex.exp (Complex.I * (⟪q.1, k⟫ : ℂ)) *
        (((2 * π) ^ (((d : ℝ) - 1) / 2) * (Real.tan q.2 ^ (((d : ℝ) - 1) / 2) / Real.cos q.2) *
          ‖k‖ ^ (((d : ℝ) + 1) / 2) : ℝ) : ℂ) *
        hankelSecond d
          (fun p ↦ fourierFirst (fun r ↦ ((rpowMulTestFun ν f₀ r : ℝ) : ℂ)) p.1 p.2)
          k (‖k‖ * Real.tan q.2)
    have hrew : EqOn
        (fun q : E × ℝ ↦ rieszFirst d (fun r ↦ (conicalRadon d 0 f₀ r.1 r.2 : ℂ)) q.1 q.2)
        (fun q : E × ℝ ↦ (((2 * π) ^ (1 - (d : ℝ)) : ℝ) : ℂ) *
          ∫ k in ({0}ᶜ : Set E), K q k)
        (univ ×ˢ Ioo (0 : ℝ) (π / 2)) := fun q hq ↦ by
      dsimp only
      rw [rieszFirst_conicalRadon_eq_integral hd 0 f₀ q.1 q.2]
      congr 1
      conv_lhs => rw [← restrict_compl_singleton_eq_self (0 : E)]
      refine setIntegral_congr_fun isOpen_ne.measurableSet fun k hk ↦ ?_
      have hk_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk
      rw [fourierslice_zero hd f₀ hk hq.2]
      dsimp only [K]
      have hk_pow : ‖k‖ ^ ((d : ℝ) - 1) * ‖k‖ ^ ((3 - (d : ℝ)) / 2) =
          ‖k‖ ^ (((d : ℝ) + 1) / 2) := by
        rw [← Real.rpow_add hk_pos]; congr 1; ring
      let H_c : ℂ := hankelSecond d
        (fun p ↦ fourierFirst (fun r ↦ ((rpowMulTestFun ν f₀ r : ℝ) : ℂ)) p.1 p.2)
        k (‖k‖ * Real.tan q.2)
      calc Complex.exp (Complex.I * (⟪q.1, k⟫ : ℂ)) * ((‖k‖ ^ ((d : ℝ) - 1) : ℝ) : ℂ) *
            ((((2 * π) ^ (((d : ℝ) - 1) / 2) *
              (Real.tan q.2 ^ (((d : ℝ) - 1) / 2) / Real.cos q.2) *
              ‖k‖ ^ ((3 - (d : ℝ)) / 2) : ℝ) : ℂ) * H_c)
          = Complex.exp (Complex.I * (⟪q.1, k⟫ : ℂ)) *
              (((2 * π) ^ (((d : ℝ) - 1) / 2) *
                (Real.tan q.2 ^ (((d : ℝ) - 1) / 2) / Real.cos q.2) *
                (‖k‖ ^ ((d : ℝ) - 1) * ‖k‖ ^ ((3 - (d : ℝ)) / 2)) : ℝ) : ℂ) * H_c := by
            push_cast; ring
        _ = Complex.exp (Complex.I * (⟪q.1, k⟫ : ℂ)) *
              (((2 * π) ^ (((d : ℝ) - 1) / 2) *
                (Real.tan q.2 ^ (((d : ℝ) - 1) / 2) / Real.cos q.2) *
                ‖k‖ ^ (((d : ℝ) + 1) / 2) : ℝ) : ℂ) * H_c := by rw [hk_pow]
    refine (ContinuousOn.const_mul (fun q₀ hq₀ ↦ ?_) _).congr hrew
    let a : ℝ := q₀.2 / 2
    let b : ℝ := (q₀.2 + π / 2) / 2
    have ha_pos : 0 < a := half_pos hq₀.2.1
    have hb_lt : b < π / 2 := by dsimp only [b]; linarith [hq₀.2.2]
    have ha_lt_b : a < b := by dsimp only [a, b]; linarith [hq₀.2.1, hq₀.2.2]
    let V : Set (E × ℝ) := univ ×ˢ Ioo a b
    have hV_nhds : V ∈ 𝓝 q₀ :=
      (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, by dsimp only [a]; linarith [hq₀.2.1],
        by dsimp only [b]; linarith [hq₀.2.2]⟩
    have hV_sub : V ⊆ univ ×ˢ Ioo (0 : ℝ) (π / 2) := fun q hq ↦
      ⟨mem_univ _, lt_trans ha_pos hq.2.1, lt_trans hq.2.2 hb_lt⟩
    obtain ⟨C, hC_pos, hmaj⟩ := exists_norm_rpow_mul_fourierFirst_conicalRadon_zero_le hd f₀
    have ha_mem : a ∈ Ioo (0 : ℝ) (π / 2) := ⟨ha_pos, lt_trans ha_lt_b hb_lt⟩
    have hb_mem : b ∈ Ioo (0 : ℝ) (π / 2) := ⟨lt_trans ha_pos ha_lt_b, hb_lt⟩
    let c₀ : ℝ := min 1 (Real.tan a)
    have hc₀_pos : 0 < c₀ := lt_min one_pos (tan_pos_Ioo ha_mem)
    let C_V : ℝ := C * c₀ ^ (-2 : ℝ) / Real.cos b ^ 2
    have hdom : IntegrableOn (fun k : E ↦ C_V * (1 + ‖k‖) ^ (-(d : ℝ))) ({0}ᶜ : Set E) :=
      ((integrable_one_add_norm_rpow_neg hd).const_mul C_V).integrableOn
    have hH_cont := continuousOn_hankelSecond_fourierFirst_mul_tan f₀
    have hK_cont_q : ∀ k ∈ ({0}ᶜ : Set E), ContinuousOn (fun q : E × ℝ ↦ K q k) V := fun k hk ↦ by
      have hexp : ContinuousOn
          (fun q : E × ℝ ↦ Complex.exp (Complex.I * (⟪q.1, k⟫ : ℂ))) V :=
        (by fun_prop : Continuous fun q : E × ℝ ↦
          Complex.exp (Complex.I * (⟪q.1, k⟫ : ℂ))).continuousOn
      have htan_V : ContinuousOn (fun q : E × ℝ ↦ Real.tan q.2) V :=
        Real.continuousOn_tan.comp continuous_snd.continuousOn
          fun q hq ↦ (cos_pos_Ioo (hV_sub hq).2).ne'
      have hpref : ContinuousOn (fun q : E × ℝ ↦
          (((2 * π) ^ (((d : ℝ) - 1) / 2) * (Real.tan q.2 ^ (((d : ℝ) - 1) / 2) / Real.cos q.2) *
            ‖k‖ ^ (((d : ℝ) + 1) / 2) : ℝ) : ℂ)) V := by
        refine Complex.continuous_ofReal.comp_continuousOn ?_
        refine (continuousOn_const.mul (ContinuousOn.div ?_
          (Real.continuous_cos.comp continuous_snd).continuousOn
          fun q hq ↦ (cos_pos_Ioo (hV_sub hq).2).ne')).mul continuousOn_const
        exact htan_V.rpow_const fun q hq ↦ Or.inl (tan_pos_Ioo (hV_sub hq).2).ne'
      have hhk : ContinuousOn (fun q : E × ℝ ↦
          hankelSecond d
            (fun p ↦ fourierFirst (fun r ↦ ((rpowMulTestFun ν f₀ r : ℝ) : ℂ)) p.1 p.2)
            k (‖k‖ * Real.tan q.2)) V :=
        hH_cont.comp (continuousOn_const.prodMk continuous_snd.continuousOn)
          fun q hq ↦ ⟨hk, (hV_sub hq).2⟩
      exact (hexp.mul hpref).mul hhk
    have hK_cont_k : ∀ q ∈ V, ContinuousOn (K q) ({0}ᶜ : Set E) := fun q hq ↦ by
      have hexp : ContinuousOn
          (fun k : E ↦ Complex.exp (Complex.I * (⟪q.1, k⟫ : ℂ))) ({0}ᶜ : Set E) :=
        (by fun_prop : Continuous fun k : E ↦
          Complex.exp (Complex.I * (⟪q.1, k⟫ : ℂ))).continuousOn
      have hpref : ContinuousOn (fun k : E ↦
          (((2 * π) ^ (((d : ℝ) - 1) / 2) * (Real.tan q.2 ^ (((d : ℝ) - 1) / 2) / Real.cos q.2) *
            ‖k‖ ^ (((d : ℝ) + 1) / 2) : ℝ) : ℂ)) ({0}ᶜ : Set E) := by
        refine Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul ?_)
        exact continuous_norm.continuousOn.rpow_const fun k hk ↦ Or.inl (norm_pos_iff.mpr hk).ne'
      have hhk : ContinuousOn (fun k : E ↦
          hankelSecond d
            (fun p ↦ fourierFirst (fun r ↦ ((rpowMulTestFun ν f₀ r : ℝ) : ℂ)) p.1 p.2)
            k (‖k‖ * Real.tan q.2)) ({0}ᶜ : Set E) :=
        hH_cont.comp (continuousOn_id.prodMk continuousOn_const) fun k hk ↦ ⟨hk, (hV_sub hq).2⟩
      exact (hexp.mul hpref).mul hhk
    have hcontAt : ContinuousAt (fun q ↦ ∫ k in ({0}ᶜ : Set E), K q k) q₀ := by
      refine continuousAt_of_dominated (bound := fun k ↦ C_V * (1 + ‖k‖) ^ (-(d : ℝ))) ?_ ?_
        hdom ?_
      · filter_upwards [hV_nhds] with q hq
        exact (hK_cont_k q hq).aestronglyMeasurable isOpen_ne.measurableSet
      · filter_upwards [hV_nhds] with q hq
        filter_upwards [ae_restrict_mem isOpen_ne.measurableSet] with k hk
        have hθ : q.2 ∈ Ioo (0 : ℝ) (π / 2) := (hV_sub hq).2
        have hcos_pos : 0 < Real.cos q.2 := cos_pos_Ioo hθ
        have htan_pos : 0 < Real.tan q.2 := tan_pos_Ioo hθ
        have hcos_le1 : Real.cos q.2 ≤ 1 := Real.cos_le_one q.2
        have hcos_b_pos : 0 < Real.cos b := cos_pos_Ioo hb_mem
        have hcos_b_le : Real.cos b ≤ Real.cos q.2 :=
          Real.cos_le_cos_of_nonneg_of_le_pi hθ.1.le (by linarith [hb_lt, Real.pi_pos]) hq.2.2.le
        have htan_a_le : Real.tan a ≤ Real.tan q.2 :=
          Real.strictMonoOn_tan.monotoneOn ⟨by linarith [Real.pi_pos, ha_pos], ha_mem.2⟩
            ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩ hq.2.1.le
        have hk_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk
        have hK_eq : ‖K q k‖ = ‖k‖ ^ ((d : ℝ) - 1) *
            ‖fourierFirst (fun r ↦ (conicalRadon d 0 f₀ r.1 r.2 : ℂ)) k q.2‖ := by
          have hfs := fourierslice_zero hd f₀ hk hθ
          have hk_pow : ‖k‖ ^ ((d : ℝ) - 1) * ‖k‖ ^ ((3 - (d : ℝ)) / 2) =
              ‖k‖ ^ (((d : ℝ) + 1) / 2) := by
            rw [← Real.rpow_add hk_pos]; congr 1; ring
          let H_n : ℝ := ‖hankelSecond d
            (fun p ↦ fourierFirst (fun r ↦ ((rpowMulTestFun ν f₀ r : ℝ) : ℂ)) p.1 p.2)
            k (‖k‖ * Real.tan q.2)‖
          dsimp only [K]
          rw [norm_mul, norm_mul, norm_cexp_I_inner, one_mul, hfs, norm_mul,
            Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
          change (2 * π) ^ (((d : ℝ) - 1) / 2) *
              (Real.tan q.2 ^ (((d : ℝ) - 1) / 2) / Real.cos q.2) *
              ‖k‖ ^ (((d : ℝ) + 1) / 2) * H_n =
            ‖k‖ ^ ((d : ℝ) - 1) * ((2 * π) ^ (((d : ℝ) - 1) / 2) *
              (Real.tan q.2 ^ (((d : ℝ) - 1) / 2) / Real.cos q.2) *
              ‖k‖ ^ ((3 - (d : ℝ)) / 2) * H_n)
          rw [← hk_pow]
          ring
        have hc1 : c₀ * (1 + ‖k‖) ≤ 1 + ‖k‖ * Real.tan q.2 := by
          have hc_le1 : c₀ ≤ 1 := min_le_left _ _
          have hc_le_tan : c₀ ≤ Real.tan q.2 := (min_le_right _ _).trans htan_a_le
          nlinarith [hk_pos]
        have hc_rpow : (1 + ‖k‖ * Real.tan q.2) ^ (-2 : ℝ) * ‖k‖ ≤ c₀ ^ (-2 : ℝ) := by
          have hk1_pos : 0 < 1 + ‖k‖ := by linarith
          have hrpow_le : (1 + ‖k‖ * Real.tan q.2) ^ (-2 : ℝ) ≤
              (c₀ * (1 + ‖k‖)) ^ (-2 : ℝ) := by
            rw [Real.rpow_neg (by linarith [mul_pos hk_pos (tan_pos_Ioo hθ)]),
              Real.rpow_neg (mul_pos hc₀_pos hk1_pos).le]
            exact inv_anti₀ (Real.rpow_pos_of_pos (mul_pos hc₀_pos hk1_pos) _)
              (Real.rpow_le_rpow (mul_pos hc₀_pos hk1_pos).le hc1 (by norm_num))
          calc (1 + ‖k‖ * Real.tan q.2) ^ (-2 : ℝ) * ‖k‖
              ≤ (c₀ * (1 + ‖k‖)) ^ (-2 : ℝ) * (1 + ‖k‖) := by
                gcongr; linarith
            _ = c₀ ^ (-2 : ℝ) * ((1 + ‖k‖) ^ (-2 : ℝ) * (1 + ‖k‖) ^ (1 : ℝ)) := by
                rw [Real.mul_rpow hc₀_pos.le hk1_pos.le, Real.rpow_one]; ring
            _ = c₀ ^ (-2 : ℝ) * (1 + ‖k‖) ^ (-1 : ℝ) := by
                rw [← Real.rpow_add hk1_pos]; norm_num
            _ ≤ c₀ ^ (-2 : ℝ) * 1 := by
                gcongr
                exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
            _ = c₀ ^ (-2 : ℝ) := mul_one _
        calc ‖K q k‖
            ≤ (Real.cos q.2)⁻¹ * ‖K q k‖ := by
              have hinv_ge : 1 ≤ (Real.cos q.2)⁻¹ := one_le_inv₀ hcos_pos |>.mpr hcos_le1
              exact le_mul_of_one_le_left (norm_nonneg _) hinv_ge
          _ ≤ C * (1 + ‖k‖) ^ (-(d : ℝ)) *
                ((1 + ‖k‖ * Real.tan q.2) ^ (-2 : ℝ) * (‖k‖ / Real.cos q.2 ^ 2)) := by
              rw [hK_eq]
              exact hmaj hk hθ
          _ = C * (1 + ‖k‖) ^ (-(d : ℝ)) *
                (((1 + ‖k‖ * Real.tan q.2) ^ (-2 : ℝ) * ‖k‖) / Real.cos q.2 ^ 2) := by ring
          _ ≤ C * (1 + ‖k‖) ^ (-(d : ℝ)) * (c₀ ^ (-2 : ℝ) / Real.cos b ^ 2) := by
              gcongr
          _ = C_V * (1 + ‖k‖) ^ (-(d : ℝ)) := by dsimp only [C_V]; ring
      · filter_upwards [ae_restrict_mem isOpen_ne.measurableSet] with k hk
        exact (hK_cont_q k hk).continuousAt hV_nhds
    exact hcontAt.continuousWithinAt
  have hcos_cont : ContinuousOn
      (fun q : E × ℝ ↦ ((Real.cos q.2 ^ p : ℝ) : ℂ)) (univ ×ˢ Ioo (0 : ℝ) (π / 2)) :=
    Complex.continuous_ofReal.comp_continuousOn <|
      (Real.continuous_cos.comp continuous_snd).continuousOn.rpow_const
        fun q hq ↦ Or.inl (cos_pos_Ioo hq.2).ne'
  refine (hcos_cont.mul hzero_cont).congr fun q hq ↦ ?_
  exact rieszFirst_conicalRadon_eq_cos_rpow_mul hd p f q.1 hq.2

private lemma exists_lintegral_Ioo_majorant_rieszFirst_conicalRadon {d : ℕ} (hd : 2 ≤ d)
    (p : ℝ) (f : 𝓓(upperHalfSpace d, ℝ)) :
    ∃ Ψ : ℝ → ℝ≥0∞, Measurable Ψ ∧
      (∫⁻ θ in Ioo (0 : ℝ) (π / 2), Ψ θ) < ⊤ ∧
      ∀ (u : EuclideanSpace ℝ (Fin (d - 1))) {θ : ℝ}, θ ∈ Ioo (0 : ℝ) (π / 2) →
        ‖(((Real.cos θ ^ (1 + p))⁻¹ : ℝ) : ℂ) *
          rieszFirst d (fun q ↦ (conicalRadon d p f q.1 q.2 : ℂ)) u θ‖ₑ ≤ Ψ θ := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  have _hne : Nonempty (Fin (d - 1)) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial E := inferInstance
  let f₀ : 𝓓(upperHalfSpace d, ℝ) := rpowMulTestFun (-p) f
  obtain ⟨C, hC_pos, hmaj⟩ := exists_norm_rpow_mul_fourierFirst_conicalRadon_zero_le hd f₀
  let C' : ℝ := (2 * π) ^ (1 - (d : ℝ)) * C
  have hC'_nn : 0 ≤ C' := by positivity
  let H : E → ℝ → ℝ≥0∞ := fun k θ ↦
    (Ioo (0 : ℝ) (π / 2)).indicator (fun t ↦
      ENNReal.ofReal (C' * (1 + ‖k‖) ^ (-(d : ℝ)) *
        ((1 + ‖k‖ * Real.tan t) ^ (-2 : ℝ) * (‖k‖ / Real.cos t ^ 2)))) θ
  have hH_meas : Measurable (Function.uncurry H) := by
    have hbase : Measurable fun p : E × ℝ ↦
        ENNReal.ofReal (C' * (1 + ‖p.1‖) ^ (-(d : ℝ)) *
          ((1 + ‖p.1‖ * Real.tan p.2) ^ (-2 : ℝ) * (‖p.1‖ / Real.cos p.2 ^ 2))) := by
      have h1 : Measurable fun p : E × ℝ ↦ C' * (1 + ‖p.1‖) ^ (-(d : ℝ)) := by fun_prop
      have h2 : Measurable fun p : E × ℝ ↦ (1 + ‖p.1‖ * Real.tan p.2) ^ (-2 : ℝ) :=
        (measurable_const.add (continuous_fst.norm.measurable.mul
          (measurable_tan.comp measurable_snd))).pow_const _
      have h3 : Measurable fun p : E × ℝ ↦ ‖p.1‖ / Real.cos p.2 ^ 2 :=
        continuous_fst.norm.measurable.div (Real.continuous_cos.measurable.comp measurable_snd
          |>.pow_const 2)
      exact (h1.mul (h2.mul h3)).ennreal_ofReal
    have heq : Function.uncurry H =
        (univ ×ˢ Ioo (0 : ℝ) (π / 2)).indicator fun p : E × ℝ ↦
          ENNReal.ofReal (C' * (1 + ‖p.1‖) ^ (-(d : ℝ)) *
            ((1 + ‖p.1‖ * Real.tan p.2) ^ (-2 : ℝ) * (‖p.1‖ / Real.cos p.2 ^ 2))) := by
      ext ⟨k, θ⟩
      by_cases hθ : θ ∈ Ioo (0 : ℝ) (π / 2) <;> simp [H, hθ]
    rw [heq]
    exact hbase.indicator (MeasurableSet.univ.prod measurableSet_Ioo)
  let μ_k : Measure E := (volume : Measure E).restrict ({0}ᶜ : Set E)
  let Ψ : ℝ → ℝ≥0∞ := fun θ ↦ ∫⁻ k, H k θ ∂μ_k
  have hΨ_meas : Measurable Ψ := hH_meas.lintegral_prod_left
  have hΨ_fin : (∫⁻ θ in Ioo (0 : ℝ) (π / 2), Ψ θ) < ⊤ := by
    dsimp only [Ψ, μ_k]
    rw [lintegral_lintegral_swap (f := fun θ k ↦ H k θ)
      (hH_meas.comp measurable_swap).aemeasurable]
    have hcongr : EqOn
        (fun k : E ↦ ∫⁻ θ in Ioo (0 : ℝ) (π / 2), H k θ)
        (fun k : E ↦ ∫⁻ θ in Ioo (0 : ℝ) (π / 2),
          ENNReal.ofReal (C' * (1 + ‖k‖) ^ (-(d : ℝ)) *
            ((1 + ‖k‖ * Real.tan θ) ^ (-2 : ℝ) * (‖k‖ / Real.cos θ ^ 2))))
        ({0}ᶜ : Set E) := fun k _ ↦
      setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ by simp [H, hθ]
    rw [setLIntegral_congr_fun (measurableSet_singleton (0 : E)).compl hcongr]
    exact lintegral_compl_zero_prod_Ioo_tan_sec_lt_top hd hC'_nn
  refine ⟨Ψ, hΨ_meas, hΨ_fin, fun u {θ} hθ ↦ ?_⟩
  have hcos_pos : 0 < Real.cos θ := cos_pos_Ioo hθ
  rw [inv_cos_rpow_mul_rieszFirst_conicalRadon hd p f u hθ,
    rieszFirst_conicalRadon_eq_integral hd 0 f₀ u θ, ← mul_assoc, ← Complex.ofReal_mul]
  have hpull : (((Real.cos θ)⁻¹ * (2 * π) ^ (1 - (d : ℝ)) : ℝ) : ℂ) *
      (∫ k : E, Complex.exp (Complex.I * (⟪u, k⟫ : ℂ)) * ((‖k‖ ^ ((d : ℝ) - 1) : ℝ) : ℂ) *
        fourierFirst (fun q ↦ (conicalRadon d 0 f₀ q.1 q.2 : ℂ)) k θ) =
      ∫ k in ({0}ᶜ : Set E),
        (((Real.cos θ)⁻¹ * (2 * π) ^ (1 - (d : ℝ)) : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (⟪u, k⟫ : ℂ)) * ((‖k‖ ^ ((d : ℝ) - 1) : ℝ) : ℂ) *
            fourierFirst (fun q ↦ (conicalRadon d 0 f₀ q.1 q.2 : ℂ)) k θ) := by
    conv_lhs => rw [← restrict_compl_singleton_eq_self (0 : E)]
    rw [← integral_const_mul]
  rw [hpull]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  refine setLIntegral_mono_ae' isOpen_ne.measurableSet (Eventually.of_forall fun k hk ↦ ?_)
  rw [← ofReal_norm]
  simp only [H, indicator_of_mem hθ]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [norm_mul, norm_mul, norm_mul, norm_cexp_I_inner, one_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg k) _)]
  calc (Real.cos θ)⁻¹ * (2 * π) ^ (1 - (d : ℝ)) *
        (‖k‖ ^ ((d : ℝ) - 1) * ‖fourierFirst (fun q ↦ (conicalRadon d 0 f₀ q.1 q.2 : ℂ)) k θ‖)
      = (2 * π) ^ (1 - (d : ℝ)) * ((Real.cos θ)⁻¹ *
          (‖k‖ ^ ((d : ℝ) - 1) *
            ‖fourierFirst (fun q ↦ (conicalRadon d 0 f₀ q.1 q.2 : ℂ)) k θ‖)) := by ring
    _ ≤ (2 * π) ^ (1 - (d : ℝ)) * (C * (1 + ‖k‖) ^ (-(d : ℝ)) *
          ((1 + ‖k‖ * Real.tan θ) ^ (-2 : ℝ) * (‖k‖ / Real.cos θ ^ 2))) :=
        mul_le_mul_of_nonneg_left (hmaj hk hθ) (by positivity)
    _ = C' * (1 + ‖k‖) ^ (-(d : ℝ)) *
          ((1 + ‖k‖ * Real.tan θ) ^ (-2 : ℝ) * (‖k‖ / Real.cos θ ^ 2)) := by
        dsimp only [C']; ring

/-- Joint integrability on `(0, π / 2) × S^{d - 2}` of the conical back-projection integrand
`(θ, n) ↦ (cos θ ^ (1 + p))⁻¹ * ℐ^{(1 - d)} ℛ^{(p)} f (x + (y tan θ) n, θ)`. -/
theorem integrable_Ioo_prod_toSphere_rieszFirst_conicalRadon {d : ℕ} (hd : 2 ≤ d) (p : ℝ)
    (f : 𝓓(upperHalfSpace d, ℝ)) (x : EuclideanSpace ℝ (Fin (d - 1))) (y : ℝ) :
    Integrable
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (d - 1))) 1 ↦
        (((Real.cos q.1 ^ (1 + p))⁻¹ : ℝ) : ℂ) *
          rieszFirst d (fun r ↦ (conicalRadon d p f r.1 r.2 : ℂ))
            (x + (y * Real.tan q.1) • (q.2 : EuclideanSpace ℝ (Fin (d - 1)))) q.1)
      ((volume.restrict (Ioo (0 : ℝ) (π / 2))).prod
        (volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))).toSphere) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let S := sphere (0 : E) 1
  let G : ℝ × S → ℂ := fun q ↦
    (((Real.cos q.1 ^ (1 + p))⁻¹ : ℝ) : ℂ) *
      rieszFirst d (fun r ↦ (conicalRadon d p f r.1 r.2 : ℂ))
        (x + (y * Real.tan q.1) • (q.2 : E)) q.1
  have hprod_eq : ((volume.restrict (Ioo (0 : ℝ) (π / 2))).prod (volume : Measure E).toSphere) =
      (volume.prod (volume : Measure E).toSphere).restrict
        (Ioo (0 : ℝ) (π / 2) ×ˢ (univ : Set S)) := by
    conv_lhs => rw [← Measure.restrict_univ (μ := (volume : Measure E).toSphere)]
    rw [Measure.prod_restrict]
  have hG_cont : ContinuousOn G (Ioo (0 : ℝ) (π / 2) ×ˢ (univ : Set S)) := by
    have hcos : ContinuousOn (fun q : ℝ × S ↦ (((Real.cos q.1 ^ (1 + p))⁻¹ : ℝ) : ℂ))
        (Ioo (0 : ℝ) (π / 2) ×ˢ (univ : Set S)) := by
      refine Complex.continuous_ofReal.comp_continuousOn ?_
      refine ContinuousOn.inv₀ ?_ fun q hq ↦ (Real.rpow_pos_of_pos (cos_pos_Ioo hq.1) _).ne'
      exact (Real.continuous_cos.comp continuous_fst).continuousOn.rpow_const
        fun q hq ↦ Or.inl (cos_pos_Ioo hq.1).ne'
    have harg : ContinuousOn (fun q : ℝ × S ↦ (x + (y * Real.tan q.1) • (q.2 : E), q.1))
        (Ioo (0 : ℝ) (π / 2) ×ˢ (univ : Set S)) := by
      have hsc : ContinuousOn (fun q : ℝ × S ↦ y * Real.tan q.1)
          (Ioo (0 : ℝ) (π / 2) ×ˢ (univ : Set S)) :=
        continuousOn_const.mul (Real.continuousOn_tan.comp continuous_fst.continuousOn
          fun q hq ↦ (cos_pos_Ioo hq.1).ne')
      have hvec : ContinuousOn (fun q : ℝ × S ↦ (q.2 : E))
          (Ioo (0 : ℝ) (π / 2) ×ˢ (univ : Set S)) :=
        (continuous_subtype_val.comp continuous_snd).continuousOn
      exact (continuousOn_const.add (hsc.smul hvec)).prodMk continuous_fst.continuousOn
    exact hcos.mul ((continuousOn_rieszFirst_conicalRadon hd p f).comp harg
      fun q hq ↦ ⟨mem_univ _, hq.1⟩)
  have hmeas : AEStronglyMeasurable G
      ((volume.restrict (Ioo (0 : ℝ) (π / 2))).prod (volume : Measure E).toSphere) := by
    rw [hprod_eq]
    exact hG_cont.aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
  obtain ⟨Ψ, hΨ_meas, hΨ_fin, hΨ_bd⟩ :=
    exists_lintegral_Ioo_majorant_rieszFirst_conicalRadon hd p f
  refine ⟨hmeas, ?_⟩
  have hbd : ∀ᵐ q ∂((volume.restrict (Ioo (0 : ℝ) (π / 2))).prod (volume : Measure E).toSphere),
      ‖G q‖ₑ ≤ Ψ q.1 := by
    rw [hprod_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with q hq
    exact hΨ_bd _ hq.1
  refine (lintegral_mono_ae hbd).trans_lt ?_
  rw [lintegral_prod (fun q : ℝ × S ↦ Ψ q.1) (hΨ_meas.comp measurable_fst).aemeasurable]
  simp only [lintegral_const]
  rw [lintegral_mul_const _ hΨ_meas]
  exact ENNReal.mul_lt_top hΨ_fin (measure_lt_top ((volume : Measure E).toSphere) univ)

/-- For any fixed spatial point `z : ℝ^{d - 1}` and `d ≥ 2`, the slice
`θ ↦ (cos θ ^ (1 + p))⁻¹ * ℐ^{(1 - d)} ℛ^{(p)} f (z, θ)` is integrable on `(0, π / 2)`. -/
theorem integrableOn_Ioo_rieszFirst_conicalRadon_fixed {d : ℕ} (hd : 2 ≤ d) (p : ℝ)
    (f : 𝓓(upperHalfSpace d, ℝ)) (z : EuclideanSpace ℝ (Fin (d - 1))) :
    IntegrableOn
      (fun θ : ℝ ↦
        (((Real.cos θ ^ (1 + p))⁻¹ : ℝ) : ℂ) *
          rieszFirst d (fun q ↦ (conicalRadon d p f q.1 q.2 : ℂ)) z θ)
      (Ioo (0 : ℝ) (π / 2)) := by
  let g : ℝ → ℂ := fun θ ↦
    (((Real.cos θ ^ (1 + p))⁻¹ : ℝ) : ℂ) *
      rieszFirst d (fun q ↦ (conicalRadon d p f q.1 q.2 : ℂ)) z θ
  have hg_cont : ContinuousOn g (Ioo (0 : ℝ) (π / 2)) := by
    have hcos : ContinuousOn (fun θ : ℝ ↦ (((Real.cos θ ^ (1 + p))⁻¹ : ℝ) : ℂ))
        (Ioo (0 : ℝ) (π / 2)) := by
      refine Complex.continuous_ofReal.comp_continuousOn ?_
      refine ContinuousOn.inv₀ ?_ fun θ hθ ↦ (Real.rpow_pos_of_pos (cos_pos_Ioo hθ) _).ne'
      exact Real.continuous_cos.continuousOn.rpow_const fun θ hθ ↦ Or.inl (cos_pos_Ioo hθ).ne'
    have hriesz : ContinuousOn
        (fun θ : ℝ ↦ rieszFirst d (fun q ↦ (conicalRadon d p f q.1 q.2 : ℂ)) z θ)
        (Ioo (0 : ℝ) (π / 2)) :=
      (continuousOn_rieszFirst_conicalRadon hd p f).comp
        (continuousOn_const.prodMk continuousOn_id) fun θ hθ ↦ ⟨mem_univ _, hθ⟩
    exact hcos.mul hriesz
  obtain ⟨Ψ, _, hΨ_fin, hΨ_bd⟩ := exists_lintegral_Ioo_majorant_rieszFirst_conicalRadon hd p f
  refine ⟨hg_cont.aestronglyMeasurable measurableSet_Ioo, ?_⟩
  have hbd : ∀ᵐ θ ∂(volume.restrict (Ioo (0 : ℝ) (π / 2))), ‖g θ‖ₑ ≤ Ψ θ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    exact hΨ_bd z hθ
  exact (lintegral_mono_ae hbd).trans_lt hΨ_fin

private lemma tan_substitution_weight_eq {y : ℝ} (hy : 0 < y) (p : ℝ)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (π / 2)) :
    (y / Real.cos θ ^ 2) *
      (((y * Real.tan θ) ^ 2 + y ^ 2) ^ ((p - 1) / 2) * Real.cos θ ^ (1 + p)) = y ^ p := by
  have hcos : 0 < Real.cos θ := cos_pos_Ioo hθ
  have hsq : (y * Real.tan θ) ^ 2 + y ^ 2 = (y / Real.cos θ) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hcos.ne']
    exact Real.sin_sq_add_cos_sq θ
  have hyc : 0 < y / Real.cos θ := div_pos hy hcos
  have hrpow : ((y / Real.cos θ) ^ 2) ^ ((p - 1) / 2) = y ^ (p - 1) * Real.cos θ ^ (1 - p) := by
    rw [← Real.rpow_natCast (y / Real.cos θ) 2, ← Real.rpow_mul hyc.le,
      show ((2 : ℕ) : ℝ) * ((p - 1) / 2) = p - 1 by push_cast; ring, Real.div_rpow hy.le hcos.le,
      div_eq_mul_inv, ← Real.rpow_neg hcos.le, show -(p - 1) = 1 - p by ring]
  rw [hsq, hrpow]
  have hcos_comb : Real.cos θ ^ (1 - p) * Real.cos θ ^ (1 + p) = Real.cos θ ^ 2 := by
    rw [← Real.rpow_add hcos, show 1 - p + (1 + p) = 2 by ring, Real.rpow_two]
  have hy_comb : y * y ^ (p - 1) = y ^ p := by
    calc y * y ^ (p - 1) = y ^ (1 : ℝ) * y ^ (p - 1) := by rw [Real.rpow_one]
      _ = y ^ p := by rw [← Real.rpow_add hy]; congr 1; ring
  calc (y / Real.cos θ ^ 2) * (y ^ (p - 1) * Real.cos θ ^ (1 - p) * Real.cos θ ^ (1 + p))
      = (y * y ^ (p - 1)) * ((Real.cos θ ^ (1 - p) * Real.cos θ ^ (1 + p)) / Real.cos θ ^ 2) := by
        ring
    _ = y ^ p * (Real.cos θ ^ 2 / Real.cos θ ^ 2) := by rw [hy_comb, hcos_comb]
    _ = y ^ p := by rw [div_self (pow_ne_zero 2 hcos.ne'), mul_one]

/-- Auxiliary Lebesgue integrability lemma on `ℝ^{d - 1}` for the Cartesian conical
back-projection integrand `u ↦ ((‖u - x‖^2 + y^2)^((p - 1) / 2) / ‖u - x‖^(d - 2)) *
  ℐ^{(1 - d)} ℛ^{(p)} f (u, arctan(‖u - x‖ / y))` (supporting `conicalRadon_inversion_fbp2` in
`Reconstruction.lean`). -/
theorem integrable_conicalRadon_inversion_fbp2_integrand {d : ℕ} (hd : 2 ≤ d) (p : ℝ)
    (f : 𝓓(upperHalfSpace d, ℝ)) (x : EuclideanSpace ℝ (Fin (d - 1))) {y : ℝ} (hy : 0 < y) :
    Integrable
      (fun u : EuclideanSpace ℝ (Fin (d - 1)) ↦
        ((((‖u - x‖ ^ 2 + y ^ 2) ^ ((p - 1) / 2) / ‖u - x‖ ^ (d - 2) : ℝ) : ℂ) *
          rieszFirst d (fun q ↦ (conicalRadon d p f q.1 q.2 : ℂ))
            u (Real.arctan (‖u - x‖ / y))))
      volume := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  have _hne : Nonempty (Fin (d - 1)) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial E := inferInstance
  let F_u : E → ℂ := fun u ↦
    ((((‖u - x‖ ^ 2 + y ^ 2) ^ ((p - 1) / 2) / ‖u - x‖ ^ (d - 2) : ℝ) : ℂ) *
      rieszFirst d (fun q ↦ (conicalRadon d p f q.1 q.2 : ℂ)) u (Real.arctan (‖u - x‖ / y)))
  let G_v : E → ℂ := fun v ↦
    ((((‖v‖ ^ 2 + y ^ 2) ^ ((p - 1) / 2) / ‖v‖ ^ (d - 2) : ℝ) : ℂ) *
      rieszFirst d (fun q ↦ (conicalRadon d p f q.1 q.2 : ℂ)) (x + v) (Real.arctan (‖v‖ / y)))
  have hcomp : (F_u ∘ fun v : E ↦ x + v) = G_v := by
    ext v
    simp [F_u, G_v]
  suffices hGv : Integrable G_v volume by
    rw [← hcomp] at hGv
    exact ((measurePreserving_add_left volume x).integrable_comp_emb
      (Homeomorph.addLeft x).measurableEmbedding).mp hGv
  have hGv_cont : ContinuousOn G_v ({0}ᶜ : Set E) := by
    have hw : ContinuousOn
        (fun v : E ↦ (((‖v‖ ^ 2 + y ^ 2) ^ ((p - 1) / 2) / ‖v‖ ^ (d - 2) : ℝ) : ℂ))
        ({0}ᶜ : Set E) := by
      refine Complex.continuous_ofReal.comp_continuousOn ?_
      refine ContinuousOn.div ?_ (continuous_norm.pow (d - 2)).continuousOn
        fun v hv ↦ pow_ne_zero (d - 2) (norm_pos_iff.mpr hv).ne'
      exact ((continuous_norm.pow 2).add continuous_const).continuousOn.rpow_const fun v _ ↦
        Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg ‖v‖) (sq_pos_of_pos hy)).ne'
    have harg : ContinuousOn (fun v : E ↦ (x + v, Real.arctan (‖v‖ / y))) ({0}ᶜ : Set E) :=
      (continuous_const.add continuous_id).continuousOn.prodMk
        (Real.continuous_arctan.comp (continuous_norm.div_const y)).continuousOn
    have hmem : ∀ v ∈ ({0}ᶜ : Set E),
        (x + v, Real.arctan (‖v‖ / y)) ∈ univ ×ˢ Ioo (0 : ℝ) (π / 2) := fun v hv ↦
      ⟨mem_univ _, Real.arctan_pos.mpr (div_pos (norm_pos_iff.mpr hv) hy),
        Real.arctan_lt_pi_div_two _⟩
    exact hw.mul ((continuousOn_rieszFirst_conicalRadon hd p f).comp harg hmem)
  have hGv_meas : AEStronglyMeasurable G_v volume := by
    rw [← restrict_compl_singleton_eq_self (0 : E)]
    exact hGv_cont.aestronglyMeasurable isOpen_ne.measurableSet
  obtain ⟨Ψ, hΨ_meas, hΨ_fin, hΨ_bd⟩ :=
    exists_lintegral_Ioo_majorant_rieszFirst_conicalRadon hd p f
  refine ⟨hGv_meas, ?_⟩
  let M : E → ℝ≥0∞ := ({0}ᶜ : Set E).indicator fun v ↦
    ENNReal.ofReal (((‖v‖ ^ 2 + y ^ 2) ^ ((p - 1) / 2) / ‖v‖ ^ (d - 2)) *
      Real.cos (Real.arctan (‖v‖ / y)) ^ (1 + p)) * Ψ (Real.arctan (‖v‖ / y))
  have hM_meas : Measurable M := by
    refine Measurable.indicator (Measurable.mul ?_ ?_) isOpen_ne.measurableSet
    · have h1 : Measurable fun v : E ↦ (‖v‖ ^ 2 + y ^ 2) ^ ((p - 1) / 2) / ‖v‖ ^ (d - 2) :=
        (((continuous_norm.pow 2).add continuous_const).measurable.pow_const _).div
          (continuous_norm.pow (d - 2)).measurable
      have h2 : Measurable fun v : E ↦ Real.cos (Real.arctan (‖v‖ / y)) ^ (1 + p) :=
        (Real.continuous_cos.comp (Real.continuous_arctan.comp
          (continuous_norm.div_const y))).measurable.pow_const _
      exact (h1.mul h2).ennreal_ofReal
    · exact hΨ_meas.comp (Real.continuous_arctan.comp (continuous_norm.div_const y)).measurable
  have hbd_ae : ∀ᵐ v : E, ‖G_v v‖ₑ ≤ M v := by
    rw [← restrict_compl_singleton_eq_self (0 : E)]
    filter_upwards [ae_restrict_mem isOpen_ne.measurableSet] with v hv
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let θ : ℝ := Real.arctan (‖v‖ / y)
    have hθ : θ ∈ Ioo (0 : ℝ) (π / 2) :=
      ⟨Real.arctan_pos.mpr (div_pos hv_pos hy), Real.arctan_lt_pi_div_two _⟩
    have hcos_pos : 0 < Real.cos θ := cos_pos_Ioo hθ
    have hwy_pos : 0 < ‖v‖ ^ 2 + y ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg ‖v‖) (sq_pos_of_pos hy)
    have hsplit : G_v v =
        (((((‖v‖ ^ 2 + y ^ 2) ^ ((p - 1) / 2) / ‖v‖ ^ (d - 2)) *
          Real.cos θ ^ (1 + p) : ℝ) : ℂ)) *
          ((((Real.cos θ ^ (1 + p))⁻¹ : ℝ) : ℂ) *
            rieszFirst d (fun q ↦ (conicalRadon d p f q.1 q.2 : ℂ)) (x + v) θ) := by
      dsimp only [G_v, θ]
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_assoc,
        mul_inv_cancel₀ (Real.rpow_pos_of_pos hcos_pos _).ne', mul_one]
    simp only [M, indicator_of_mem hv]
    rw [hsplit, eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_right (hΨ_bd (x + v) hθ) _
  refine (lintegral_mono_ae hbd_ae).trans_lt ?_
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hM_meas, finrank_euclideanSpace_fin,
    show d - 1 - 1 = d - 2 by omega]
  have hray : ∀ n : sphere (0 : E) 1,
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 2)) * M (r • (n : E))) =
        ENNReal.ofReal (y ^ p) * ∫⁻ θ in Ioo (0 : ℝ) (π / 2), Ψ θ := fun n ↦ by
    have hn_ne : (n : E) ≠ 0 := fun h0 ↦ by simpa [h0] using norm_eq_of_mem_sphere n
    let g_r : ℝ → ℝ≥0∞ := fun r ↦
      ENNReal.ofReal ((r ^ 2 + y ^ 2) ^ ((p - 1) / 2) *
        Real.cos (Real.arctan (r / y)) ^ (1 + p)) * Ψ (Real.arctan (r / y))
    have hcongr_r : EqOn (fun r : ℝ ↦ ENNReal.ofReal (r ^ (d - 2)) * M (r • (n : E)))
        g_r (Ioi (0 : ℝ)) := fun r (hr : 0 < r) ↦ by
      have hrn : r • (n : E) ∈ ({0}ᶜ : Set E) := smul_ne_zero hr.ne' hn_ne
      have hnorm : ‖r • (n : E)‖ = r := by
        rw [norm_smul, norm_eq_of_mem_sphere n, mul_one, Real.norm_of_nonneg hr.le]
      simp only [M, indicator_of_mem hrn, hnorm, g_r, ← mul_assoc]
      congr 1
      rw [← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
      congr 1
      rw [← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero (d - 2) hr.ne')]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr_r,
      ← image_mul_tan_Ioo_pi_div_two hy]
    have hderiv : ∀ θ ∈ Ioo (0 : ℝ) (π / 2),
        HasDerivWithinAt (fun t : ℝ ↦ y * Real.tan t) (y / Real.cos θ ^ 2)
          (Ioo (0 : ℝ) (π / 2)) θ := fun θ hθ ↦ by
      simpa [div_eq_mul_inv] using
        ((Real.hasDerivAt_tan (cos_pos_Ioo hθ).ne').const_mul y).hasDerivWithinAt
    rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv
      (injOn_mul_tan_Ioo_pi_div_two hy) g_r]
    have hcongr_θ : EqOn (fun θ : ℝ ↦ ENNReal.ofReal |y / Real.cos θ ^ 2| * g_r (y * Real.tan θ))
        (fun θ : ℝ ↦ ENNReal.ofReal (y ^ p) * Ψ θ) (Ioo (0 : ℝ) (π / 2)) := fun θ hθ ↦ by
      have hcos_pos : 0 < Real.cos θ := cos_pos_Ioo hθ
      have hjac_pos : 0 < y / Real.cos θ ^ 2 := div_pos hy (pow_pos hcos_pos 2)
      have harctan : Real.arctan (y * Real.tan θ / y) = θ := by
        rw [mul_div_cancel_left₀ _ hy.ne',
          Real.arctan_tan (by linarith [Real.pi_pos, hθ.1]) hθ.2]
      dsimp only [g_r]
      rw [abs_of_pos hjac_pos, harctan, ← mul_assoc, ← ENNReal.ofReal_mul hjac_pos.le,
        tan_substitution_weight_eq hy p hθ]
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr_θ, lintegral_const_mul _ hΨ_meas]
  simp_rw [hray, lintegral_const]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hΨ_fin) (measure_lt_top _ _)

end BackprojectionIntegrability

end Papers.arxiv_1310_0239
