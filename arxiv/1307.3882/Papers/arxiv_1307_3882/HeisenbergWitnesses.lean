module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kisil, "Boundedness of Relative
Convolutions on Nilpotent Lie Groups", arXiv:1307.3882 (v1), https://arxiv.org/abs/1307.3882
(Zb. Pr. Inst. Mat. NAN Ukr., 10(2013), N 4-5, pp. 185-189). Original paper copyright (c) 2013
V.V. Kisil, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_1307_3882.HeisenbergWeylBound

/-!
# Joint Non-Vacuous Heisenberg Witnesses and Full-Group Non-Square-Integrability Counterexamples

This module provides non-vacuous concrete realizations of the Heisenberg Proposition 3 bounds from
`HeisenbergWeylBound` together with the full-group non-square-integrability counterexamples for
Vladimir V. Kisil, *"Boundedness of Relative Convolutions on Nilpotent Lie Groups"*
(`arXiv:1307.3882v1`), under standard Lean axioms:

1. **Compactly supported box witness (`heisenbergBoxKernel`)**: $\mathbf{1}_{[-1/4, 1/4]^2}$
   satisfies all standing hypotheses of the Heisenberg support-ball Proposition 3 bound, yielding
   $0 < \|\rho_1(\mathbf{1}_{[-1/4, 1/4]^2})\| \le \frac{1}{4} \exp(\pi / 8)$
   (`norm_relativeConvL1Op_schrodingerRep_boxKernel_le`,
   `norm_relativeConvL1Op_schrodingerRep_boxKernel_pos`).
2. **Globally supported Gaussian-damped witness (`heisenbergGaussianDampedKernel`)**:
   $K(u, v) = \Phi_1(u, v, 0) e^{-2\pi(u^2 + v^2)}$ is everywhere nonzero on $\mathbb{R}^2$ (so
   $(\Phi_1 \circ s)^{-1}$ is unbounded on $\mathrm{supp}(K) = \mathbb{R}^2$), yet
   $K \cdot (\Phi_1 \circ s)^{-1} \in L^1(\mathbb{R}^2)$ with closed-form isotropic transform
   $\frac{1}{2} \exp(-\frac{\pi}{2}(g_x^2 + g_y^2))$, giving the two-sided bound
   $1/3 \le \|\rho_1(K)\| \le 1/2$
   (`norm_relativeConvL1Op_schrodingerRep_gaussianDamped_bounds`).
3. **Full-group non-square-integrability counterexamples**: any strongly continuous representation
   of `TauCeti.HeisenbergGroup ℝ` acting on `zAxis` by scalar unitary multiples fails
   full-group square-integrability with respect to every left-invariant Haar measure
   (`not_isSquareIntegrable_of_zAxis_scalar_of_isHaarMeasure`,
   `not_isSquareIntegrable_schrodingerRep_of_isHaarMeasure`).

## Source correspondence

* Section 3, Proposition 3, Eq. (12) (lines 364–397 of `nilpotent-boundedness-howe.tex`):
  `heisenbergBoxKernel`, `norm_relativeConvL1Op_schrodingerRep_boxKernel_le`,
  `norm_relativeConvL1Op_schrodingerRep_boxKernel_pos`,
  `heisenbergGaussianDampedKernel`,
  `parenTransform_zAxis_comp_gaussianDamped_mul_inv`,
  `norm_relativeConvL1Op_schrodingerRep_gaussianDamped_bounds`.

## Formalization notes

* Section 3 standing assumption (`arXiv:1307.3882v1`, lines 287–290):
  `not_isSquareIntegrable_of_zAxis_scalar_of_isHaarMeasure`,
  `not_isSquareIntegrable_of_zAxis_scalar`,
  `not_isSquareIntegrable_schrodingerRep_of_isHaarMeasure`, and
  `not_isSquareIntegrable_schrodingerRep` establish that `schrodingerRep ħ` is not
  square-integrable over `(HeisenbergGroup ℝ, μ)` for any $\hbar \in \mathbb{R}$ and any
  left-invariant Haar measure $\mu$ (see `Papers/arxiv-1307.3882/README.md`,
  `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1307_3882

open ContRepresentation Filter Function MeasureTheory Set TauCeti
  TauCeti.HeisenbergGroup Topology
open scoped BoundedContinuousFunction ComplexConjugate ENNReal InnerProductSpace NNReal Real

/-! ### Compactly supported box kernel witness -/

section BoxWitness

private noncomputable def heisenbergBox : Set (ℝ × ℝ) :=
  Icc (-(1 / 4 : ℝ)) (1 / 4) ×ˢ Icc (-(1 / 4 : ℝ)) (1 / 4)

private theorem measurableSet_heisenbergBox : MeasurableSet heisenbergBox :=
  measurableSet_Icc.prod measurableSet_Icc

private theorem volume_heisenbergBox :
    (volume : Measure (ℝ × ℝ)) heisenbergBox = ENNReal.ofReal (1 / 4) := by
  dsimp only [heisenbergBox]
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- Compactly supported box kernel $\mathbf{1}_{[-1/4, 1/4]^2}$ on $\mathbb{R} \times \mathbb{R}$,
providing a joint non-vacuous witness to the Heisenberg Proposition 3 support-ball bounds. -/
noncomputable def heisenbergBoxKernel : ℝ × ℝ → ℂ :=
  heisenbergBox.indicator (fun _ ↦ (1 : ℂ))

/-- Integrability of `heisenbergBoxKernel` on $\mathbb{R} \times \mathbb{R}$. -/
theorem integrable_heisenbergBoxKernel : Integrable heisenbergBoxKernel volume :=
  (integrable_indicator_iff measurableSet_heisenbergBox).mpr
    (integrableOn_const (by rw [volume_heisenbergBox]; exact ENNReal.ofReal_ne_top))

/-- The support of `heisenbergBoxKernel` lies inside the Euclidean disk of radius $1/2$. -/
theorem support_heisenbergBoxKernel_subset_ball :
    ∀ p ∈ support heisenbergBoxKernel, p.1 ^ 2 + (1 : ℝ) ^ 2 * p.2 ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
  intro p hp
  have hp_box : p ∈ heisenbergBox := by
    by_contra hnot
    exact hp (indicator_of_notMem hnot _)
  rcases hp_box with ⟨⟨hx₁, hx₂⟩, ⟨hy₁, hy₂⟩⟩
  nlinarith

/-- Explicit Proposition 3 upper bound on the box relative convolution operator:
$\|\rho_1(\mathbf{1}_{[-1/4,1/4]^2})\| \le \frac{1}{4}\exp(\pi/8)$. -/
theorem norm_relativeConvL1Op_schrodingerRep_boxKernel_le :
    let hKm : Integrable (heisenbergBoxKernel ∘ heisenbergQuotientZAxisHomeomorph)
        heisenbergPhaseMeasure := by
      simpa only [coe_heisenbergQuotientZAxisMeasurableEquiv] using
        measurePreserving_heisenbergQuotientZAxisMeasurableEquiv.integrable_comp_of_integrable
          integrable_heisenbergBoxKernel
    ‖relativeConvL1Op (schrodingerRep 1) (isUnitary_schrodingerRep 1)
        (isStronglyContinuous_schrodingerRep 1) isComplementedCommutatorSection_zAxis.continuous
        isComplementedCommutatorSection_zAxis.rightInverse heisenbergPhaseMeasure
        (hKm.toL1 (heisenbergBoxKernel ∘ heisenbergQuotientZAxisHomeomorph))‖ ≤
      Real.exp (Real.pi / 8) / 4 := by
  intro hKm
  have hbd := norm_relativeConvL1Op_schrodingerRep_le_exp_mul_L1_of_support_ball one_ne_zero
    integrable_heisenbergBoxKernel support_heisenbergBoxKernel_subset_ball
  have hL1 : ∫ p : ℝ × ℝ, ‖heisenbergBoxKernel p‖ = 1 / 4 := by
    have hnorm : (fun p : ℝ × ℝ ↦ ‖heisenbergBoxKernel p‖) =
        heisenbergBox.indicator (fun _ ↦ (1 : ℝ)) := by
      ext p
      by_cases hp : p ∈ heisenbergBox
      · simp [heisenbergBoxKernel, hp]
      · simp [heisenbergBoxKernel, hp]
    rw [hnorm, integral_indicator measurableSet_heisenbergBox, setIntegral_const, smul_eq_mul,
      mul_one, Measure.real_def, volume_heisenbergBox, ENNReal.toReal_ofReal (by norm_num)]
  rw [hL1] at hbd
  refine hbd.trans_eq ?_
  rw [show (Real.pi / 2) * (1 / 2 : ℝ) ^ 2 = Real.pi / 8 by ring]
  ring

/-- Non-triviality and positive lower bound for the box relative convolution operator:
$0 < \frac{1}{8}\exp(-\pi/8) \le \|\rho_1(\mathbf{1}_{[-1/4, 1/4]^2})\|$. -/
theorem norm_relativeConvL1Op_schrodingerRep_boxKernel_pos :
    let hKm : Integrable (heisenbergBoxKernel ∘ heisenbergQuotientZAxisHomeomorph)
        heisenbergPhaseMeasure := by
      simpa only [coe_heisenbergQuotientZAxisMeasurableEquiv] using
        measurePreserving_heisenbergQuotientZAxisMeasurableEquiv.integrable_comp_of_integrable
          integrable_heisenbergBoxKernel
    0 < ‖relativeConvL1Op (schrodingerRep 1) (isUnitary_schrodingerRep 1)
        (isStronglyContinuous_schrodingerRep 1) isComplementedCommutatorSection_zAxis.continuous
        isComplementedCommutatorSection_zAxis.rightInverse heisenbergPhaseMeasure
        (hKm.toL1 (heisenbergBoxKernel ∘ heisenbergQuotientZAxisHomeomorph))‖ := by
  intro hKm
  let T := relativeConvL1Op (schrodingerRep 1) (isUnitary_schrodingerRep 1)
    (isStronglyContinuous_schrodingerRep 1) isComplementedCommutatorSection_zAxis.continuous
    isComplementedCommutatorSection_zAxis.rightInverse heisenbergPhaseMeasure
    (hKm.toL1 (heisenbergBoxKernel ∘ heisenbergQuotientZAxisHomeomorph))
  have hinner : ⟪gaussianWavelet, T gaussianWavelet⟫_ℂ =
      ∫ p : ℝ × ℝ in heisenbergBox,
        starRingEnd ℂ (diagonalWavelet (schrodingerRep 1) (isUnitary_schrodingerRep 1)
          (isStronglyContinuous_schrodingerRep 1) gaussianWavelet ⟨p.1, p.2, 0⟩) := by
    dsimp only [T]
    rw [inner_relativeConvL1Op_apply,
      ← measurePreserving_heisenbergQuotientZAxisMeasurableEquiv_symm.integral_comp
        heisenbergQuotientZAxisMeasurableEquiv.symm.measurableEmbedding]
    have hL1_ae : (Integrable.toL1 (heisenbergBoxKernel ∘ heisenbergQuotientZAxisHomeomorph)
        hKm : HeisenbergGroup ℝ ⧸ (zAxis : Subgroup (HeisenbergGroup ℝ)) → ℂ) =ᵐ[
        heisenbergPhaseMeasure] heisenbergBoxKernel ∘ heisenbergQuotientZAxisHomeomorph :=
      Integrable.coeFn_toL1 hKm
    have hcongr : (∫ p : ℝ × ℝ,
        ((Integrable.toL1 (heisenbergBoxKernel ∘ heisenbergQuotientZAxisHomeomorph) hKm :
          HeisenbergGroup ℝ ⧸ (zAxis : Subgroup (HeisenbergGroup ℝ)) → ℂ)
          (heisenbergQuotientZAxisMeasurableEquiv.symm p)) *
        ⟪gaussianWavelet, schrodingerRep 1
          (heisenbergZAxisSection (heisenbergQuotientZAxisMeasurableEquiv.symm p))
          gaussianWavelet⟫_ℂ) =
        ∫ p : ℝ × ℝ, heisenbergBoxKernel p *
          starRingEnd ℂ (diagonalWavelet (schrodingerRep 1) (isUnitary_schrodingerRep 1)
            (isStronglyContinuous_schrodingerRep 1) gaussianWavelet ⟨p.1, p.2, 0⟩) := by
      refine integral_congr_ae ?_
      filter_upwards
        [measurePreserving_heisenbergQuotientZAxisMeasurableEquiv_symm.quasiMeasurePreserving.ae
          hL1_ae] with p hp
      rw [hp, Function.comp_apply, coe_heisenbergQuotientZAxisMeasurableEquiv_symm,
        heisenbergQuotientZAxisHomeomorph.apply_symm_apply, heisenbergZAxisSection_symm_apply,
        diagonalWavelet_apply, inner_conj_symm]
    rw [hcongr]
    have hind : (fun p : ℝ × ℝ ↦ heisenbergBoxKernel p *
        starRingEnd ℂ (diagonalWavelet (schrodingerRep 1) (isUnitary_schrodingerRep 1)
          (isStronglyContinuous_schrodingerRep 1) gaussianWavelet ⟨p.1, p.2, 0⟩)) =
        heisenbergBox.indicator (fun p ↦ starRingEnd ℂ (diagonalWavelet (schrodingerRep 1)
          (isUnitary_schrodingerRep 1) (isStronglyContinuous_schrodingerRep 1) gaussianWavelet
          ⟨p.1, p.2, 0⟩)) := by
      ext p
      by_cases hp : p ∈ heisenbergBox
      · simp [heisenbergBoxKernel, hp]
      · simp [heisenbergBoxKernel, hp]
    rw [hind, integral_indicator measurableSet_heisenbergBox]
  have hint_box : IntegrableOn (fun p : ℝ × ℝ ↦
      starRingEnd ℂ (diagonalWavelet (schrodingerRep 1) (isUnitary_schrodingerRep 1)
        (isStronglyContinuous_schrodingerRep 1) gaussianWavelet ⟨p.1, p.2, 0⟩))
      heisenbergBox volume := by
    refine ((integrableOn_const (C := (1 : ℝ)) (by
      rw [volume_heisenbergBox]; exact ENNReal.ofReal_ne_top)).mono' ?_ (.of_forall fun p ↦ ?_))
    · have hcont : Continuous fun p : ℝ × ℝ ↦
          starRingEnd ℂ (diagonalWavelet (schrodingerRep 1) (isUnitary_schrodingerRep 1)
            (isStronglyContinuous_schrodingerRep 1) gaussianWavelet ⟨p.1, p.2, 0⟩) :=
        Complex.continuous_conj.comp ((diagonalWavelet _ _ _ _).continuous.comp
          (continuous_iff.mpr ⟨continuous_fst, continuous_snd, continuous_const⟩))
      exact hcont.aestronglyMeasurable.restrict
    · rw [RCLike.norm_conj]
      exact (BoundedContinuousFunction.norm_coe_le_norm _ _).trans
        ((norm_diagonalWavelet_le _ _ _ _).trans_eq (by rw [norm_gaussianWavelet, one_pow]))
  have hpt_re (p : ℝ × ℝ) :
      (starRingEnd ℂ (diagonalWavelet (schrodingerRep 1) (isUnitary_schrodingerRep 1)
        (isStronglyContinuous_schrodingerRep 1) gaussianWavelet ⟨p.1, p.2, 0⟩)).re =
        Real.exp (-(Real.pi / 2) * (p.1 ^ 2 + p.2 ^ 2)) * Real.cos (Real.pi * p.1 * p.2) := by
    rw [Complex.conj_re]
    have hdiag : diagonalWavelet (schrodingerRep 1) (isUnitary_schrodingerRep 1)
        (isStronglyContinuous_schrodingerRep 1) gaussianWavelet ⟨p.1, p.2, 0⟩ =
        Complex.exp (((-(Real.pi / 2) * (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) +
          ((-(Real.pi * p.1 * p.2) : ℝ) : ℂ) * Complex.I) := by
      have hsec := diagonalWavelet_schrodingerRep_gaussianWavelet_section 1
        (heisenbergQuotientZAxisHomeomorph.symm p)
      simp only [heisenbergZAxisSection_symm_apply,
        heisenbergQuotientZAxisHomeomorph.apply_symm_apply] at hsec
      rw [hsec]; congr 1; push_cast; ring
    rw [hdiag, Complex.exp_re]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add, Real.cos_neg]
  have hre : (⟪gaussianWavelet, T gaussianWavelet⟫_ℂ).re =
      ∫ p : ℝ × ℝ in heisenbergBox,
        Real.exp (-(Real.pi / 2) * (p.1 ^ 2 + p.2 ^ 2)) * Real.cos (Real.pi * p.1 * p.2) := by
    rw [hinner]
    change Complex.reCLM _ = _
    rw [← Complex.reCLM.integral_comp_comm hint_box]
    exact setIntegral_congr_fun measurableSet_heisenbergBox fun p _ ↦ hpt_re p
  have hint_cos : IntegrableOn (fun p : ℝ × ℝ ↦
      Real.exp (-(Real.pi / 2) * (p.1 ^ 2 + p.2 ^ 2)) * Real.cos (Real.pi * p.1 * p.2))
      heisenbergBox volume :=
    hint_box.re.congr_fun (fun p _ ↦ by
      simpa only [RCLike.re_to_complex] using hpt_re p) measurableSet_heisenbergBox
  have hlow : (1 / 8 : ℝ) * Real.exp (-Real.pi / 8) ≤
      (⟪gaussianWavelet, T gaussianWavelet⟫_ℂ).re := by
    have hmono : ∫ p : ℝ × ℝ in heisenbergBox, ((1 / 2 : ℝ) * Real.exp (-Real.pi / 8)) ≤
        ∫ p : ℝ × ℝ in heisenbergBox,
          Real.exp (-(Real.pi / 2) * (p.1 ^ 2 + p.2 ^ 2)) * Real.cos (Real.pi * p.1 * p.2) := by
      refine setIntegral_mono_on
        (integrableOn_const (by rw [volume_heisenbergBox]; exact ENNReal.ofReal_ne_top))
        hint_cos measurableSet_heisenbergBox fun p hp ↦ ?_
      rcases hp with ⟨⟨hx₁, hx₂⟩, ⟨hy₁, hy₂⟩⟩
      have hp1 : p.1 ^ 2 ≤ 1 / 16 := by nlinarith
      have hp2 : p.2 ^ 2 ≤ 1 / 16 := by nlinarith
      have hexp_ge : Real.exp (-Real.pi / 8) ≤ Real.exp (-(Real.pi / 2) * (p.1 ^ 2 + p.2 ^ 2)) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, hp1, hp2])
      have habs_le : |Real.pi * p.1 * p.2| ≤ Real.pi / 3 := by
        have h1 : |p.1| ≤ 1 / 4 := abs_le.mpr ⟨hx₁, hx₂⟩
        have h2 : |p.2| ≤ 1 / 4 := abs_le.mpr ⟨hy₁, hy₂⟩
        have h12 : |p.1| * |p.2| ≤ 1 / 16 := by nlinarith [abs_nonneg p.1, abs_nonneg p.2]
        rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]
        nlinarith [Real.pi_pos, h12]
      have hcos_ge : 1 / 2 ≤ Real.cos (Real.pi * p.1 * p.2) := by
        rw [← Real.cos_abs, ← Real.cos_pi_div_three]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
          (by linarith [Real.pi_pos]) habs_le
      have hhalf := mul_le_mul hexp_ge hcos_ge (by positivity) (Real.exp_pos _).le
      linarith
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_heisenbergBox,
      ENNReal.toReal_ofReal (by norm_num)] at hmono
    rw [hre]
    linarith
  have hpos : 0 < (1 / 8 : ℝ) * Real.exp (-Real.pi / 8) := by positivity
  have hle_norm : (⟪gaussianWavelet, T gaussianWavelet⟫_ℂ).re ≤ ‖T‖ := by
    calc
      (⟪gaussianWavelet, T gaussianWavelet⟫_ℂ).re ≤ ‖⟪gaussianWavelet, T gaussianWavelet⟫_ℂ‖ :=
        Complex.re_le_norm _
      _ ≤ ‖gaussianWavelet‖ * ‖T gaussianWavelet‖ := norm_inner_le_norm _ _
      _ ≤ ‖gaussianWavelet‖ * (‖T‖ * ‖gaussianWavelet‖) :=
        mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
      _ = ‖T‖ := by rw [norm_gaussianWavelet]; ring
  exact hpos.trans_le (hlow.trans hle_norm)

end BoxWitness

/-! ### Globally supported Gaussian-damped kernel witness -/

section GaussianDampedWitness

/-- Globally supported continuous Gaussian-damped kernel
$K(u, v) = \Phi_1(u, v, 0) e^{-2\pi(u^2 + v^2)}$ on $\mathbb{R} \times \mathbb{R}$, satisfying
$K \cdot (\Phi_1 \circ s)^{-1} \in L^1(\mathbb{R}^2)$ despite $(\Phi_1 \circ s)^{-1}$ being
unbounded on $\mathrm{supp}(K) = \mathbb{R}^2$. -/
noncomputable def heisenbergGaussianDampedKernel (p : ℝ × ℝ) : ℂ :=
  diagonalWavelet (schrodingerRep 1) (isUnitary_schrodingerRep 1)
    (isStronglyContinuous_schrodingerRep 1) gaussianWavelet ⟨p.1, p.2, 0⟩ *
    ((Real.exp (-(2 * Real.pi) * (p.1 ^ 2 + p.2 ^ 2)) : ℝ) : ℂ)

/-- `heisenbergGaussianDampedKernel` is everywhere nonzero on $\mathbb{R} \times \mathbb{R}$, so
its support is all of $\mathbb{R} \times \mathbb{R}$. -/
theorem heisenbergGaussianDampedKernel_ne_zero (p : ℝ × ℝ) :
    heisenbergGaussianDampedKernel p ≠ 0 :=
  mul_ne_zero (diagonalWavelet_schrodingerRep_gaussianWavelet_ne_zero 1 _)
    (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))

private theorem heisenbergGaussianDampedKernel_mul_inv (p : ℝ × ℝ) :
    heisenbergGaussianDampedKernel p * (diagonalWavelet (schrodingerRep 1)
      (isUnitary_schrodingerRep 1) (isStronglyContinuous_schrodingerRep 1) gaussianWavelet
      ⟨p.1, p.2, 0⟩)⁻¹ =
      ((Real.exp (-(2 * Real.pi) * (p.1 ^ 2 + p.2 ^ 2)) : ℝ) : ℂ) := by
  dsimp only [heisenbergGaussianDampedKernel]
  rw [mul_right_comm, mul_inv_cancel₀ (diagonalWavelet_schrodingerRep_gaussianWavelet_ne_zero 1 _),
    one_mul]

/-- `heisenbergGaussianDampedKernel * (Φ₁ ∘ s)⁻¹` equals the planar Gaussian
`exp(-2π(u^2 + v^2))` and is integrable on $\mathbb{R} \times \mathbb{R}$. -/
theorem integrable_heisenbergGaussianDampedKernel_mul_inv :
    Integrable (fun p : ℝ × ℝ ↦ heisenbergGaussianDampedKernel p *
      (diagonalWavelet (schrodingerRep 1) (isUnitary_schrodingerRep 1)
        (isStronglyContinuous_schrodingerRep 1) gaussianWavelet ⟨p.1, p.2, 0⟩)⁻¹) volume := by
  simp_rw [heisenbergGaussianDampedKernel_mul_inv]
  have hexp_prod : (fun p : ℝ × ℝ ↦ ((Real.exp (-(2 * Real.pi) * (p.1 ^ 2 + p.2 ^ 2)) : ℝ) : ℂ)) =
      fun p : ℝ × ℝ ↦
        ((Real.exp (-(2 * Real.pi) * p.1 ^ 2) : ℝ) : ℂ) *
          ((Real.exp (-(2 * Real.pi) * p.2 ^ 2) : ℝ) : ℂ) := by
    ext p; rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  rw [hexp_prod, Measure.volume_eq_prod]
  have h1 : Integrable (fun u : ℝ ↦ ((Real.exp (-(2 * Real.pi) * u ^ 2) : ℝ) : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp (integrable_exp_neg_mul_sq (by positivity))
  exact h1.mul_prod h1

/-- Integrability of `heisenbergGaussianDampedKernel` on $\mathbb{R} \times \mathbb{R}$. -/
theorem integrable_heisenbergGaussianDampedKernel :
    Integrable heisenbergGaussianDampedKernel volume := by
  refine integrable_heisenbergGaussianDampedKernel_mul_inv.mono ?_ (.of_forall fun p ↦ ?_)
  · have hsec_cont : Continuous (fun p : ℝ × ℝ ↦ (⟨p.1, p.2, 0⟩ : HeisenbergGroup ℝ)) :=
      continuous_iff.mpr ⟨continuous_fst, continuous_snd, continuous_const⟩
    have hcont : Continuous heisenbergGaussianDampedKernel := by
      unfold heisenbergGaussianDampedKernel
      exact ((diagonalWavelet _ _ _ _).continuous.comp hsec_cont).mul
        (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.mul ((continuous_fst.pow 2).add (continuous_snd.pow 2)))))
    exact hcont.aestronglyMeasurable
  · rw [heisenbergGaussianDampedKernel_mul_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, heisenbergGaussianDampedKernel, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (Real.exp_pos _).le
      ((BoundedContinuousFunction.norm_coe_le_norm _ _).trans
        ((norm_diagonalWavelet_le _ _ _ _).trans_eq (by rw [norm_gaussianWavelet, one_pow])))

/-- Exact closed-form isotropic transform of `heisenbergGaussianDampedKernel * (Φ₁ ∘ s)⁻¹`:
$\wideparen{K\Phi_1^{-1}}(g) = \frac{1}{2} \exp(-\frac{\pi}{2}(g_x^2 + g_y^2))$. -/
theorem parenTransform_zAxis_comp_gaussianDamped_mul_inv (g : HeisenbergGroup ℝ) :
    parenTransform isComplementedCommutatorSection_zAxis (heisenbergCentralChar 1)
      heisenbergPhaseMeasure ((fun p : ℝ × ℝ ↦ heisenbergGaussianDampedKernel p *
        (diagonalWavelet (schrodingerRep 1) (isUnitary_schrodingerRep 1)
          (isStronglyContinuous_schrodingerRep 1) gaussianWavelet ⟨p.1, p.2, 0⟩)⁻¹) ∘
        heisenbergQuotientZAxisHomeomorph) g =
      (1 / 2 : ℂ) * Complex.exp (-(Real.pi / 2 : ℂ) * ((g.x : ℂ) ^ 2 + (g.y : ℂ) ^ 2)) := by
  rw [parenTransform_zAxis_comp_eq_symplecticFourier]
  simp_rw [heisenbergGaussianDampedKernel_mul_inv]
  let f₁ : ℝ → ℂ := fun u ↦
    Complex.exp ((-2 * Real.pi : ℂ) * (u : ℂ) ^ 2 +
      (-(2 * Real.pi * Complex.I * g.y)) * (u : ℂ) + 0)
  let f₂ : ℝ → ℂ := fun v ↦
    Complex.exp ((-2 * Real.pi : ℂ) * (v : ℂ) ^ 2 + (2 * Real.pi * Complex.I * g.x) * (v : ℂ) + 0)
  have hfac : (fun p : ℝ × ℝ ↦
      ((Real.exp (-(2 * Real.pi) * (p.1 ^ 2 + p.2 ^ 2)) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (1 : ℝ) * (g.x * p.2 - p.1 * g.y))) =
      fun p : ℝ × ℝ ↦ f₁ p.1 * f₂ p.2 := by
    ext p
    dsimp only [f₁, f₂]
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hfac, Measure.volume_eq_prod, integral_prod_mul f₁ f₂,
    integral_cexp_quadratic (by simp [Real.pi_pos] : (-2 * Real.pi : ℂ).re < 0),
    integral_cexp_quadratic (by simp [Real.pi_pos] : (-2 * Real.pi : ℂ).re < 0)]
  have hpre : (↑Real.pi / -(-2 * ↑Real.pi)) ^ (1 / 2 : ℂ) *
      (↑Real.pi / -(-2 * ↑Real.pi)) ^ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    rw [show (↑Real.pi : ℂ) / -(-2 * ↑Real.pi) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero],
      show (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_mul, ← Real.sqrt_eq_rpow,
      Real.mul_self_sqrt (by positivity)]
    norm_num
  have hexp_mul (A B C : ℂ) : (A * Complex.exp B) * (A * Complex.exp C) =
      (A * A) * Complex.exp (B + C) := by
    rw [Complex.exp_add]; ring
  rw [hexp_mul, hpre]; congr 2
  have hpi : (↑Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]
  rw [Complex.I_sq]
  ring

/-- Exact two-sided Proposition 3 operator-norm bounds for the globally supported kernel
`heisenbergGaussianDampedKernel`: $\frac{1}{3} \le \|\rho_1(K)\| \le \frac{1}{2}$. -/
theorem norm_relativeConvL1Op_schrodingerRep_gaussianDamped_bounds :
    let hKm : Integrable (heisenbergGaussianDampedKernel ∘ heisenbergQuotientZAxisHomeomorph)
        heisenbergPhaseMeasure := by
      simpa only [coe_heisenbergQuotientZAxisMeasurableEquiv] using
        measurePreserving_heisenbergQuotientZAxisMeasurableEquiv.integrable_comp_of_integrable
          integrable_heisenbergGaussianDampedKernel
    (1 / 3 : ℝ) ≤ ‖relativeConvL1Op (schrodingerRep 1) (isUnitary_schrodingerRep 1)
        (isStronglyContinuous_schrodingerRep 1) isComplementedCommutatorSection_zAxis.continuous
        isComplementedCommutatorSection_zAxis.rightInverse heisenbergPhaseMeasure
        (hKm.toL1 (heisenbergGaussianDampedKernel ∘ heisenbergQuotientZAxisHomeomorph))‖ ∧
      ‖relativeConvL1Op (schrodingerRep 1) (isUnitary_schrodingerRep 1)
          (isStronglyContinuous_schrodingerRep 1) isComplementedCommutatorSection_zAxis.continuous
          isComplementedCommutatorSection_zAxis.rightInverse heisenbergPhaseMeasure
          (hKm.toL1 (heisenbergGaussianDampedKernel ∘ heisenbergQuotientZAxisHomeomorph))‖ ≤
        (1 / 2 : ℝ) := by
  intro hKm
  let KΦ : ℝ × ℝ → ℂ := fun p ↦ heisenbergGaussianDampedKernel p *
    (diagonalWavelet (schrodingerRep 1) (isUnitary_schrodingerRep 1)
      (isStronglyContinuous_schrodingerRep 1) gaussianWavelet ⟨p.1, p.2, 0⟩)⁻¹
  let hKmΦ : Integrable (KΦ ∘ heisenbergQuotientZAxisHomeomorph) heisenbergPhaseMeasure := by
    simpa only [coe_heisenbergQuotientZAxisMeasurableEquiv] using
      measurePreserving_heisenbergQuotientZAxisMeasurableEquiv.integrable_comp_of_integrable
        integrable_heisenbergGaussianDampedKernel_mul_inv
  let T := relativeConvL1Op (schrodingerRep 1) (isUnitary_schrodingerRep 1)
    (isStronglyContinuous_schrodingerRep 1) isComplementedCommutatorSection_zAxis.continuous
    isComplementedCommutatorSection_zAxis.rightInverse heisenbergPhaseMeasure
    (hKm.toL1 (heisenbergGaussianDampedKernel ∘ heisenbergQuotientZAxisHomeomorph))
  have hcomp : (fun q ↦ (heisenbergGaussianDampedKernel ∘ heisenbergQuotientZAxisHomeomorph) q *
      (diagonalWavelet (schrodingerRep 1) (isUnitary_schrodingerRep 1)
        (isStronglyContinuous_schrodingerRep 1) gaussianWavelet (heisenbergZAxisSection q))⁻¹) =
      KΦ ∘ heisenbergQuotientZAxisHomeomorph := by
    ext q; simp only [KΦ, Function.comp_apply, heisenbergZAxisSection_def]
  have hupper_bcf : ‖parenTransformBCF isComplementedCommutatorSection_zAxis
      (isUnitaryChar_heisenbergCentralChar 1) heisenbergPhaseMeasure
      (hKmΦ.toL1 (KΦ ∘ heisenbergQuotientZAxisHomeomorph))‖ ≤ 1 / 2 := by
    refine (BoundedContinuousFunction.norm_le (by norm_num)).mpr fun g ↦ ?_
    rw [parenTransformBCF_toL1 isComplementedCommutatorSection_zAxis
      (isUnitaryChar_heisenbergCentralChar 1) hKmΦ g,
      parenTransform_zAxis_comp_gaussianDamped_mul_inv g, norm_mul,
      show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num,
      show -(Real.pi / 2 : ℂ) * ((g.x : ℂ) ^ 2 + (g.y : ℂ) ^ 2) =
        (((-(Real.pi / 2) * (g.x ^ 2 + g.y ^ 2) : ℝ) : ℂ)) by push_cast; ring,
      Complex.norm_exp_ofReal]
    exact mul_le_of_le_one_right (by norm_num)
      (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg g.x, sq_nonneg g.y]))
  have hupper : ‖T‖ ≤ 1 / 2 := by
    have hKmΦ' : Integrable (fun q ↦
        (heisenbergGaussianDampedKernel ∘ heisenbergQuotientZAxisHomeomorph) q *
          (diagonalWavelet (schrodingerRep 1) (isUnitary_schrodingerRep 1)
            (isStronglyContinuous_schrodingerRep 1) gaussianWavelet (heisenbergZAxisSection q))⁻¹)
        heisenbergPhaseMeasure := by
      simpa only [hcomp] using hKmΦ
    have hbd := norm_relativeConvL1Op_schrodingerRep_le_parenTransform one_ne_zero hKmΦ'
    refine hbd.trans (le_trans (le_of_eq ?_) hupper_bcf)
    congr 2
    refine Lp.ext ?_
    filter_upwards [hKmΦ'.coeFn_toL1, hKmΦ.coeFn_toL1] with q hq₁ hq₂
    rw [hq₁, hq₂]; exact congrFun hcomp q
  have hinner : ⟪gaussianWavelet, T gaussianWavelet⟫_ℂ = (1 / 3 : ℂ) := by
    dsimp only [T]
    rw [inner_relativeConvL1Op_apply,
      ← measurePreserving_heisenbergQuotientZAxisMeasurableEquiv_symm.integral_comp
        heisenbergQuotientZAxisMeasurableEquiv.symm.measurableEmbedding]
    have hL1_ae : (Integrable.toL1 (heisenbergGaussianDampedKernel ∘
        heisenbergQuotientZAxisHomeomorph) hKm :
        HeisenbergGroup ℝ ⧸ (zAxis : Subgroup (HeisenbergGroup ℝ)) → ℂ) =ᵐ[
        heisenbergPhaseMeasure]
        (heisenbergGaussianDampedKernel ∘ heisenbergQuotientZAxisHomeomorph) :=
      Integrable.coeFn_toL1 hKm
    have hcongr : (∫ p : ℝ × ℝ,
        ((Integrable.toL1 (heisenbergGaussianDampedKernel ∘ heisenbergQuotientZAxisHomeomorph)
          hKm : HeisenbergGroup ℝ ⧸ (zAxis : Subgroup (HeisenbergGroup ℝ)) → ℂ)
          (heisenbergQuotientZAxisMeasurableEquiv.symm p)) *
        ⟪gaussianWavelet, schrodingerRep 1
          (heisenbergZAxisSection (heisenbergQuotientZAxisMeasurableEquiv.symm p))
          gaussianWavelet⟫_ℂ) =
        ∫ p : ℝ × ℝ, ((Real.exp (-(3 * Real.pi) * p.1 ^ 2) *
          Real.exp (-(3 * Real.pi) * p.2 ^ 2) : ℝ) : ℂ) := by
      refine integral_congr_ae ?_
      filter_upwards
        [measurePreserving_heisenbergQuotientZAxisMeasurableEquiv_symm.quasiMeasurePreserving.ae
          hL1_ae] with p hp
      rw [hp, Function.comp_apply, coe_heisenbergQuotientZAxisMeasurableEquiv_symm,
        heisenbergQuotientZAxisHomeomorph.apply_symm_apply, heisenbergZAxisSection_symm_apply,
        ← inner_conj_symm gaussianWavelet, ← diagonalWavelet_apply (schrodingerRep 1)
          (isUnitary_schrodingerRep 1) (isStronglyContinuous_schrodingerRep 1)]
      have hconj_mul : diagonalWavelet (schrodingerRep 1) (isUnitary_schrodingerRep 1)
          (isStronglyContinuous_schrodingerRep 1) gaussianWavelet ⟨p.1, p.2, 0⟩ *
          starRingEnd ℂ (diagonalWavelet (schrodingerRep 1) (isUnitary_schrodingerRep 1)
            (isStronglyContinuous_schrodingerRep 1) gaussianWavelet ⟨p.1, p.2, 0⟩) =
          ((‖diagonalWavelet (schrodingerRep 1) (isUnitary_schrodingerRep 1)
            (isStronglyContinuous_schrodingerRep 1) gaussianWavelet ⟨p.1, p.2, 0⟩‖ ^ 2 : ℝ) :
            ℂ) := by
        simpa using Complex.mul_conj' (diagonalWavelet (schrodingerRep 1)
          (isUnitary_schrodingerRep 1) (isStronglyContinuous_schrodingerRep 1) gaussianWavelet
          ⟨p.1, p.2, 0⟩)
      have hnorm : ‖diagonalWavelet (schrodingerRep 1) (isUnitary_schrodingerRep 1)
          (isStronglyContinuous_schrodingerRep 1) gaussianWavelet ⟨p.1, p.2, 0⟩‖ =
          Real.exp (-(Real.pi / 2) * (p.1 ^ 2 + p.2 ^ 2)) := by
        simpa only [heisenbergZAxisSection_symm_apply,
          heisenbergQuotientZAxisHomeomorph.apply_symm_apply, one_pow, one_mul] using
          norm_diagonalWavelet_schrodingerRep_gaussianWavelet_section 1
            (heisenbergQuotientZAxisHomeomorph.symm p)
      calc
        heisenbergGaussianDampedKernel p *
            starRingEnd ℂ (diagonalWavelet (schrodingerRep 1) (isUnitary_schrodingerRep 1)
              (isStronglyContinuous_schrodingerRep 1) gaussianWavelet ⟨p.1, p.2, 0⟩)
            = (diagonalWavelet (schrodingerRep 1) (isUnitary_schrodingerRep 1)
                (isStronglyContinuous_schrodingerRep 1) gaussianWavelet ⟨p.1, p.2, 0⟩ *
                starRingEnd ℂ (diagonalWavelet (schrodingerRep 1) (isUnitary_schrodingerRep 1)
                  (isStronglyContinuous_schrodingerRep 1) gaussianWavelet ⟨p.1, p.2, 0⟩)) *
                ((Real.exp (-(2 * Real.pi) * (p.1 ^ 2 + p.2 ^ 2)) : ℝ) : ℂ) := by
              dsimp only [heisenbergGaussianDampedKernel]; ring
        _ = ((‖diagonalWavelet (schrodingerRep 1) (isUnitary_schrodingerRep 1)
                (isStronglyContinuous_schrodingerRep 1) gaussianWavelet ⟨p.1, p.2, 0⟩‖ ^ 2 : ℝ) :
                ℂ) * ((Real.exp (-(2 * Real.pi) * (p.1 ^ 2 + p.2 ^ 2)) : ℝ) : ℂ) := by
              rw [hconj_mul]
        _ = ((Real.exp (-(3 * Real.pi) * p.1 ^ 2) * Real.exp (-(3 * Real.pi) * p.2 ^ 2) : ℝ) :
              ℂ) := by
              rw [hnorm, ← Real.exp_nat_mul, ← Complex.ofReal_mul, ← Real.exp_add,
                ← Real.exp_add]
              congr 2; push_cast; ring
    rw [hcongr, integral_complex_ofReal, Measure.volume_eq_prod,
      integral_prod_mul (fun u : ℝ ↦ Real.exp (-(3 * Real.pi) * u ^ 2))
        (fun v : ℝ ↦ Real.exp (-(3 * Real.pi) * v ^ 2)),
      integral_gaussian (3 * Real.pi),
      show Real.pi / (3 * Real.pi) = (3 : ℝ)⁻¹ by field_simp [Real.pi_ne_zero],
      Real.mul_self_sqrt (by positivity), Complex.ofReal_inv, Complex.ofReal_ofNat, one_div]
  have hlower : (1 / 3 : ℝ) ≤ ‖T‖ := by
    calc
      (1 / 3 : ℝ) = ‖(1 / 3 : ℂ)‖ := by norm_num
      _ = ‖⟪gaussianWavelet, T gaussianWavelet⟫_ℂ‖ := by rw [hinner]
      _ ≤ ‖gaussianWavelet‖ * ‖T gaussianWavelet‖ := norm_inner_le_norm _ _
      _ ≤ ‖gaussianWavelet‖ * (‖T‖ * ‖gaussianWavelet‖) :=
        mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
      _ = ‖T‖ := by rw [norm_gaussianWavelet]; ring
  exact ⟨hlower, hupper⟩

end GaussianDampedWitness

/-! ### Full-group non-square-integrability counterexamples on `HeisenbergGroup ℝ` -/

section FullGroupNonSquareIntegrable

/-- **Full-Group Non-Square-Integrability Criterion on `HeisenbergGroup ℝ`**: if a strongly
continuous representation `ρ` of `HeisenbergGroup ℝ` acts on `zAxis` by scalar unitary
multiples `c z • id` with `‖c z‖ = 1`, then `ρ` is **not** square-integrable with respect to any
left-invariant Haar measure `μ` on `HeisenbergGroup ℝ`
(see `Papers/arxiv-1307.3882/README.md`, `## Formalization Notes`). -/
theorem not_isSquareIntegrable_of_zAxis_scalar_of_isHaarMeasure
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {ρ : ContRepresentation ℂ (HeisenbergGroup ℝ) V} (hcont : ρ.IsStronglyContinuous)
    {c : ↥(zAxis : Subgroup (HeisenbergGroup ℝ)) → ℂ} (hc_norm : ∀ z, ‖c z‖ = 1)
    (hρ_z : ∀ z : ↥(zAxis : Subgroup (HeisenbergGroup ℝ)),
      ρ z = c z • ContinuousLinearMap.id ℂ V)
    (μ : Measure (HeisenbergGroup ℝ)) [μ.IsHaarMeasure] :
    ¬ IsSquareIntegrable ρ μ := by
  intro hsq
  obtain ⟨φ₀, hφ₀_ne, hφ₀⟩ := (isSquareIntegrable_iff _ _).mp hsq
  have hφφ : MemLp (fun g : HeisenbergGroup ℝ ↦ ⟪ρ g φ₀, φ₀⟫_ℂ) 2 μ :=
    (isSquareIntegrableVector_iff ρ μ φ₀).mp hφ₀ φ₀
  have hlt : ∫⁻ g, ‖⟪ρ g φ₀, φ₀⟫_ℂ‖ₑ ^ (2 : ℝ) ∂μ < ∞ := by
    have heq := eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      ENNReal.ofNat_ne_top hφφ.aestronglyMeasurable
    have hpow : (eLpNorm (fun g : HeisenbergGroup ℝ ↦ ⟪ρ g φ₀, φ₀⟫_ℂ) 2 μ) ^ (2 : ℝ) < ∞ :=
      ENNReal.rpow_lt_top_of_nonneg zero_le_two (memLp_iff.mp hφφ).ne
    simpa only [heq, ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), ENNReal.rpow_one] using hpow
  let ε : ℝ := ‖φ₀‖ ^ 2 / 2
  have hφ₀_pos : 0 < ‖φ₀‖ := norm_pos_iff.mpr hφ₀_ne
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  let F : ℝ × ℝ → ℝ := fun p ↦ ‖⟪ρ ⟨p.1, p.2, 0⟩ φ₀, φ₀⟫_ℂ‖
  have hsec_cont : Continuous (fun p : ℝ × ℝ ↦ (⟨p.1, p.2, 0⟩ : HeisenbergGroup ℝ)) :=
    continuous_iff.mpr ⟨continuous_fst, continuous_snd, continuous_const⟩
  have hF_cont : Continuous F :=
    continuous_norm.comp (((hcont φ₀).comp hsec_cont).inner continuous_const)
  have h00 : (0, 0) ∈ F ⁻¹' Ioi ε := by
    simp only [mem_preimage, mem_Ioi, F]
    change ε < ‖⟪ρ 1 φ₀, φ₀⟫_ℂ‖
    rw [map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _)]
    dsimp only [ε]; linarith [sq_pos_of_pos hφ₀_pos]
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (isOpen_Ioi.preimage hF_cont) (0, 0) h00
  let δ : ℝ := r / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  let B : Set (ℝ × ℝ × ℝ) := Ioo (-δ) δ ×ˢ Ioo (-δ) δ ×ˢ univ
  let S : Set (HeisenbergGroup ℝ) := homeomorphProd ⁻¹' B
  have hBm : MeasurableSet B :=
    measurableSet_Ioo.prod (measurableSet_Ioo.prod MeasurableSet.univ)
  have hS_meas : MeasurableSet S := hBm.preimage homeomorphProd.continuous.measurable
  have hhaar_S : haarMeasure S = ∞ := by
    rw [haarMeasure_def, Measure.map_apply homeomorphProd.symm.continuous.measurable hS_meas,
      show homeomorphProd.symm ⁻¹' S = B by
        ext p; simp [S],
      show B = Ioo (-δ) δ ×ˢ (Ioo (-δ) δ ×ˢ (univ : Set ℝ)) by rfl,
      Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_univ, Real.volume_Ioo,
      show δ - (-δ) = 2 * δ by ring,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by linarith)).ne',
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by linarith)).ne']
  have hμ_eq : μ = Measure.haarScalarFactor μ haarMeasure • haarMeasure :=
    Measure.isMulLeftInvariant_eq_smul μ haarMeasure
  have hfac_pos : 0 < Measure.haarScalarFactor μ haarMeasure :=
    Measure.haarScalarFactor_pos_of_isHaarMeasure μ haarMeasure
  have hμ_S : μ S = ∞ := by
    rw [hμ_eq, smul_apply, hhaar_S, ENNReal.smul_def, smul_eq_mul,
      ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hfac_pos.ne')]
  have hlow : ∀ g ∈ S, ENNReal.ofReal (ε ^ 2) ≤ ‖⟪ρ g φ₀, φ₀⟫_ℂ‖ₑ ^ (2 : ℝ) := by
    intro g hg
    simp only [S, B, mem_preimage, homeomorphProd_apply, mem_prod, mem_univ, and_true] at hg
    rcases hg with ⟨hx, hy⟩
    have hdist : dist (g.x, g.y) (0, 0) < r := by
      rw [Prod.dist_eq, dist_zero_right, dist_zero_right, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_lt ((abs_lt.mpr hx).trans (by dsimp only [δ]; linarith))
        ((abs_lt.mpr hy).trans (by dsimp only [δ]; linarith))
    have hF_gt : ε < F (g.x, g.y) := hr_sub hdist
    let z : ↥(zAxis : Subgroup (HeisenbergGroup ℝ)) :=
      ⟨⟨0, 0, g.z⟩, mem_zAxis_iff.mpr ⟨rfl, rfl⟩⟩
    have hg_mul : g = (⟨g.x, g.y, 0⟩ : HeisenbergGroup ℝ) * (z : HeisenbergGroup ℝ) := by
      ext <;> simp [z]
    have hnorm_eq : ‖⟪ρ g φ₀, φ₀⟫_ℂ‖ = F (g.x, g.y) := by
      rw [hg_mul, map_mul, mul_apply_eq_comp, hρ_z z, _root_.smul_apply,
        ContinuousLinearMap.id_apply, map_smul, inner_smul_left, norm_mul,
        Complex.norm_conj, hc_norm z, one_mul, ← hg_mul]
    have hsq : ε ^ 2 ≤ ‖⟪ρ g φ₀, φ₀⟫_ℂ‖ ^ 2 := by
      rw [hnorm_eq]
      exact pow_le_pow_left₀ hε_pos.le hF_gt.le 2
    rw [← ofReal_norm, ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hsq
  have htop : ∫⁻ _ in S, ENNReal.ofReal (ε ^ 2) ∂μ = ∞ := by
    rw [setLIntegral_const, hμ_S,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε_pos)).ne']
  have hmono : ∫⁻ _ in S, ENNReal.ofReal (ε ^ 2) ∂μ ≤
      ∫⁻ g in S, ‖⟪ρ g φ₀, φ₀⟫_ℂ‖ₑ ^ (2 : ℝ) ∂μ :=
    setLIntegral_mono' hS_meas fun g hg ↦ hlow g hg
  exact hlt.ne (top_unique (htop ▸ hmono.trans (setLIntegral_le_lintegral _ _)))

/-- Specialization of `not_isSquareIntegrable_of_zAxis_scalar_of_isHaarMeasure` to the canonical
Haar measure `TauCeti.HeisenbergGroup.haarMeasure`. -/
theorem not_isSquareIntegrable_of_zAxis_scalar
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {ρ : ContRepresentation ℂ (HeisenbergGroup ℝ) V} (hcont : ρ.IsStronglyContinuous)
    {c : ↥(zAxis : Subgroup (HeisenbergGroup ℝ)) → ℂ} (hc_norm : ∀ z, ‖c z‖ = 1)
    (hρ_z : ∀ z : ↥(zAxis : Subgroup (HeisenbergGroup ℝ)),
      ρ z = c z • ContinuousLinearMap.id ℂ V) :
    ¬ IsSquareIntegrable ρ TauCeti.HeisenbergGroup.haarMeasure :=
  not_isSquareIntegrable_of_zAxis_scalar_of_isHaarMeasure hcont hc_norm hρ_z
    TauCeti.HeisenbergGroup.haarMeasure

/-- **Full-Group Non-Square-Integrability of `schrodingerRep ħ`**: for every $\hbar \in \mathbb{R}$
and every left-invariant Haar measure `μ` on `HeisenbergGroup ℝ`, `schrodingerRep ħ` is **not**
square-integrable over the full group `(HeisenbergGroup ℝ, μ)` (whereas it is square-integrable
modulo `zAxis`; see `Papers/arxiv-1307.3882/README.md`, `## Formalization Notes`). -/
theorem not_isSquareIntegrable_schrodingerRep_of_isHaarMeasure (ħ : ℝ)
    (μ : Measure (HeisenbergGroup ℝ)) [μ.IsHaarMeasure] :
    ¬ IsSquareIntegrable (schrodingerRep ħ) μ :=
  not_isSquareIntegrable_of_zAxis_scalar_of_isHaarMeasure (isStronglyContinuous_schrodingerRep ħ)
    (c := fun (z : ↥(zAxis : Subgroup (HeisenbergGroup ℝ))) ↦ star (heisenbergCentralChar ħ z))
    (fun (z : ↥(zAxis : Subgroup (HeisenbergGroup ℝ))) ↦ by
      rw [RCLike.star_def, Complex.norm_conj]
      exact ((isUnitaryChar_iff _).mp (isUnitaryChar_heisenbergCentralChar ħ)).2 z)
    (schrodingerRep_zAxis ħ) μ

/-- Specialization of `not_isSquareIntegrable_schrodingerRep_of_isHaarMeasure` to the canonical
Haar measure `TauCeti.HeisenbergGroup.haarMeasure`. -/
theorem not_isSquareIntegrable_schrodingerRep (ħ : ℝ) :
    ¬ IsSquareIntegrable (schrodingerRep ħ) TauCeti.HeisenbergGroup.haarMeasure :=
  not_isSquareIntegrable_schrodingerRep_of_isHaarMeasure ħ TauCeti.HeisenbergGroup.haarMeasure

end FullGroupNonSquareIntegrable

end Papers.arxiv_1307_3882
