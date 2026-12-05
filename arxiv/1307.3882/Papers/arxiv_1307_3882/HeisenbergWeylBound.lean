module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kisil, "Boundedness of Relative
Convolutions on Nilpotent Lie Groups", arXiv:1307.3882 (v1), https://arxiv.org/abs/1307.3882
(Zb. Pr. Inst. Mat. NAN Ukr., 10(2013), N 4-5, pp. 185-189). Original paper copyright (c) 2013
V.V. Kisil, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_1307_3882.HeisenbergSchrodinger
public import Papers.arxiv_1307_3882.ModRelativeConvolution
public import TauCeti.Analysis.Pseudodifferential.Quantization

/-!
# Heisenberg Weyl PDO Realization and Proposition 3 Operator-Norm Bounds

This module connects the general modulo-$Z_0$ isotropic symbol bounds of `ModRelativeConvolution`
with the Schrödinger representations of `TauCeti.HeisenbergGroup ℝ` from Sections 1 and 3 of
Vladimir V. Kisil, *"Boundedness of Relative Convolutions on Nilpotent Lie Groups"*
(`arXiv:1307.3882v1`), under standard Lean axioms (see `HeisenbergWitnesses` for concrete
non-vacuous witnesses and full-group non-square-integrability counterexamples):

1. **Two-step nilpotent Fourier character law**: for any `[Group.IsTwoStepNilpotent G]`,
   `conjCosetDefectChar` packages `g ↦ χ (conjCosetDefect hs x g)` as a continuous unitary
   character vanishing on `Subgroup.center G`, proving `parenTransform` is center-invariant
   (`parenTransform_mul_center_eq`) and specializes on `HeisenbergGroup ℝ` to the planar Fourier
   transform `parenTransform_zAxis_comp_eq_fourier`.
2. **Exact pseudodifferential operator correspondence ($\rho_\hbar(\hat{a}) = a(X, D)$)**:
   `relativeConvL1Op_schrodingerRep_apply_schwartz_ae` identifies the relative convolution operator
   $\rho_\hbar(k)$ on $L^2(\mathbb{R})$ (acting on any Schwartz function
   $u \in \mathcal{S}(\mathbb{R})$) with `TauCeti.quantizeSchwartzValue` of the isotropic symbol
   $\wideparen{k}$; `relativeConvL1Op_schrodingerRep_fourierInv_eq_quantizeSchwartzValue` and
   `relativeConvL1Op_schrodingerRep_schwartzSymbol` invert this for symbols $a(x, \xi)$ whose
   symplectic inverse Fourier transform $K_a$ is integrable.
3. **Heisenberg Proposition 3 bounds**: `norm_parenTransformBCF_zAxis_comp_eq_iSup_fourier`,
   `norm_relativeConvL1Op_schrodingerRep_le_parenTransform`,
   `norm_relativeConvL1Op_schrodingerRep_le_iSup_fourier`,
   `norm_relativeConvL1Op_schrodingerRep_le_parenTransform_of_bounded_support`,
   `norm_relativeConvL1Op_schrodingerRep_le_parenTransform_of_support_ball`,
   `norm_relativeConvL1Op_schrodingerRep_le_exp_mul_L1_of_support_ball`, and
   `eLpNorm_quantizeSchwartzValue_le_iSup_fourier` establish the operator-norm bound
   $\|\rho_\hbar(f)\| \le \|\wideparen{f (\Phi \circ s)^{-1}}\|_\infty$ and its PDO $L^2$
   boundedness specialization.

## Source correspondence

* Section 1 (lines 189–196 of `nilpotent-boundedness-howe.tex`) & Section 3 (lines 399–405):
  `conjCosetDefectChar`, `parenTransform_mul_center_eq`, `parenTransform_zAxis_comp_eq_fourier`,
  `relativeConvL1Op_schrodingerRep_apply_schwartz_ae`,
  `relativeConvL1Op_schrodingerRep_fourierInv_eq_quantizeSchwartzValue`,
  `relativeConvL1Op_schrodingerRep_schwartzSymbol`,
  `eLpNorm_quantizeSchwartzValue_le_iSup_fourier`.
* Section 3, Proposition 3, Eq. (12) (lines 364–397):
  `norm_parenTransformBCF_zAxis_comp_eq_iSup_fourier`,
  `norm_relativeConvL1Op_schrodingerRep_le_parenTransform`,
  `norm_relativeConvL1Op_schrodingerRep_le_iSup_fourier`,
  `norm_relativeConvL1Op_schrodingerRep_le_parenTransform_of_bounded_support`,
  `norm_relativeConvL1Op_schrodingerRep_le_parenTransform_of_support_ball`,
  `norm_relativeConvL1Op_schrodingerRep_le_exp_mul_L1_of_support_ball`.
-/

public section

namespace Papers.arxiv_1307_3882

open ContRepresentation Filter FourierTransform Function MeasureTheory Set TauCeti
  TauCeti.HeisenbergGroup Topology
open scoped BoundedContinuousFunction ComplexConjugate ENNReal FourierTransform InnerProductSpace
  NNReal Real SchwartzMap

/-! ### Two-step nilpotent Fourier-character structure of `parenTransform` -/

section TwoStepNilpotentParen

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTwoStepNilpotent G]

/-- In a two-step nilpotent topological group `G`, for each `x : G ⧸ H` and unitary character `χ`
on `H`, the map `g ↦ χ (conjCosetDefect hs x g)` is a group homomorphism `G →* ℂ`. -/
noncomputable def conjCosetDefectChar {H : Subgroup G} {s : G ⧸ H → G}
    (hs : IsComplementedCommutatorSection H s) (χ : H →* ℂ) (x : G ⧸ H) : G →* ℂ where
  toFun g := χ (conjCosetDefect hs x g)
  map_one' := by simp
  map_mul' g₁ g₂ := by
    rw [conjCosetDefect_mul_right_of_isTwoStepNilpotent hs x g₁ g₂, map_mul]

/-- Definitional evaluation of `conjCosetDefectChar`. -/
theorem conjCosetDefectChar_def {H : Subgroup G} {s : G ⧸ H → G}
    (hs : IsComplementedCommutatorSection H s) (χ : H →* ℂ) (x : G ⧸ H) (g : G) :
    conjCosetDefectChar hs χ x g = χ (conjCosetDefect hs x g) := by rfl

/-- Pointwise evaluation of `conjCosetDefectChar`. -/
@[simp, grind =]
theorem conjCosetDefectChar_apply {H : Subgroup G} {s : G ⧸ H → G}
    (hs : IsComplementedCommutatorSection H s) (χ : H →* ℂ) (x : G ⧸ H) (g : G) :
    conjCosetDefectChar hs χ x g = χ (conjCosetDefect hs x g) := by rfl

/-- When `χ` is a continuous unitary character, `conjCosetDefectChar hs χ x` is a continuous
unitary character of `G`. -/
theorem isUnitaryChar_conjCosetDefectChar [IsTopologicalGroup G] {H : Subgroup G}
    {s : G ⧸ H → G} (hs : IsComplementedCommutatorSection H s) {χ : H →* ℂ}
    (hχ : IsUnitaryChar χ) (x : G ⧸ H) :
    IsUnitaryChar (conjCosetDefectChar hs χ x) := by
  obtain ⟨hχ_cont, hχ_norm⟩ := (isUnitaryChar_iff χ).mp hχ
  rw [isUnitaryChar_iff]
  refine ⟨hχ_cont.comp ((continuous_conjCosetDefect hs).comp
    (continuous_const.prodMk continuous_id)), fun g ↦ hχ_norm (conjCosetDefect hs x g)⟩

/-- On any two-step nilpotent group, `conjCosetDefectChar` is trivial on `Subgroup.center G`. -/
theorem conjCosetDefectChar_of_mem_center {H : Subgroup G} {s : G ⧸ H → G}
    (hs : IsComplementedCommutatorSection H s) (χ : H →* ℂ) (x : G ⧸ H) {z : G}
    (hz : z ∈ Subgroup.center G) : conjCosetDefectChar hs χ x z = 1 := by
  rw [conjCosetDefectChar_apply, conjCosetDefect_eq_one_of_mem_center hs x hz, map_one]

/-- On any two-step nilpotent group, `parenTransform hs χ ν k` is invariant under right
multiplication by elements of `Subgroup.center G`. -/
theorem parenTransform_mul_center_eq {H : Subgroup G} {s : G ⧸ H → G}
    (hs : IsComplementedCommutatorSection H s) (χ : H →* ℂ) [MeasurableSpace (G ⧸ H)]
    (ν : Measure (G ⧸ H)) (k : G ⧸ H → ℂ) (g : G) {z : G} (hz : z ∈ Subgroup.center G) :
    parenTransform hs χ ν k (g * z) = parenTransform hs χ ν k g := by
  simp only [parenTransform_apply]
  congr 1 with x
  rw [conjCosetDefect_mul_right_of_isTwoStepNilpotent hs x g z,
    conjCosetDefect_eq_one_of_mem_center hs x hz, mul_one]

end TwoStepNilpotentParen

/-- On `HeisenbergGroup ℝ`, `parenTransform` of a planar pullback
`K ∘ heisenbergQuotientZAxisHomeomorph` coincides with the two-dimensional Fourier transform
`𝓕 (K ∘ WithLp.ofLp)` evaluated at `WithLp.toLp 2 (ħ * g.y, -ħ * g.x)`. -/
theorem parenTransform_zAxis_comp_eq_fourier (ħ : ℝ) (K : ℝ × ℝ → ℂ) (g : HeisenbergGroup ℝ) :
    parenTransform isComplementedCommutatorSection_zAxis (heisenbergCentralChar ħ)
      heisenbergPhaseMeasure (K ∘ heisenbergQuotientZAxisHomeomorph) g =
      𝓕 (fun w : WithLp 2 (ℝ × ℝ) ↦ K w.ofLp) (WithLp.toLp 2 (ħ * g.y, -ħ * g.x)) := by
  rw [parenTransform_zAxis_comp_eq_symplecticFourier, Real.fourier_eq']
  have hemb : MeasurableEmbedding (WithLp.ofLp : WithLp 2 (ℝ × ℝ) → ℝ × ℝ) :=
    (MeasurableEquiv.toLp 2 (ℝ × ℝ)).symm.measurableEmbedding
  rw [← (WithLp.volume_preserving_ofLp ℝ ℝ).integral_comp hemb
    (fun p : ℝ × ℝ ↦ K p * Complex.exp (2 * Real.pi * Complex.I * ħ * (g.x * p.2 - p.1 * g.y)))]
  congr 1 with v
  rw [WithLp.prod_inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
  rw [mul_comm (K v.ofLp)]
  congr 2; push_cast; ring

/-! ### Exact pseudodifferential operator correspondence ($\rho_\hbar(\hat{a}) = a(X, D)$) -/

section WeylPDO

private noncomputable def heisenbergWeylTwistProdEquiv {ħ : ℝ} (hħ : ħ ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun w := (-ħ⁻¹ * w.2, 2 * Real.pi * w.1)
  invFun p := ((2 * Real.pi)⁻¹ * p.2, -(ħ * p.1))
  left_inv w := by
    ext
    · simp only; field_simp [Real.pi_ne_zero]
    · simp only; field_simp [hħ]
  right_inv p := by
    ext
    · simp only; field_simp [hħ]
    · simp only; field_simp [Real.pi_ne_zero]
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' c w := by ext <;> simp <;> ring
  continuous_toFun :=
    (continuous_const.mul continuous_snd).prodMk (continuous_const.mul continuous_fst)
  continuous_invFun :=
    (continuous_const.mul continuous_snd).prodMk (continuous_const.mul continuous_fst).neg

private theorem integrable_comp_continuousLinearEquiv_withLp {f : WithLp 2 (ℝ × ℝ) → ℂ}
    (hf : Integrable f volume) (e : WithLp 2 (ℝ × ℝ) ≃L[ℝ] WithLp 2 (ℝ × ℝ)) :
    Integrable (f ∘ e) volume := by
  have he_unit : IsUnit (e : WithLp 2 (ℝ × ℝ) →ₗ[ℝ] WithLp 2 (ℝ × ℝ)) :=
    ⟨⟨e, e.symm, LinearMap.ext fun x ↦ e.apply_symm_apply x,
      LinearMap.ext fun x ↦ e.symm_apply_apply x⟩, rfl⟩
  have hdet : LinearMap.det (e : WithLp 2 (ℝ × ℝ) →ₗ[ℝ] WithLp 2 (ℝ × ℝ)) ≠ 0 :=
    (LinearMap.isUnit_det _ he_unit).ne_zero
  have hmap : Measure.map e (volume : Measure (WithLp 2 (ℝ × ℝ))) =
      ENNReal.ofReal |(LinearMap.det (e : WithLp 2 (ℝ × ℝ) →ₗ[ℝ] WithLp 2 (ℝ × ℝ)))⁻¹| •
        volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := volume) hdet
  have hf_map : Integrable f (Measure.map e volume) := by
    rw [hmap]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact (integrable_map_measure hf_map.aestronglyMeasurable e.continuous.aemeasurable).mp hf_map

/-- **Direct PDO Realization of Heisenberg Relative Convolutions**: for any `ħ : ℝ`, any
integrable planar kernel `K : ℝ × ℝ → ℂ`, and any Schwartz function `u : 𝓢(ℝ, ℂ)`, the relative
convolution operator `relativeConvL1Op (schrodingerRep ħ)` applied to `u.toLp 2 volume`
agrees almost everywhere on `ℝ` with `TauCeti.quantizeSchwartzValue` of the Fourier-transformed
symbol `(x, ξ) ↦ 𝓕 (fun w ↦ K w.ofLp) (WithLp.toLp 2 (ξ / (2 * π), -ħ * x))`. -/
theorem relativeConvL1Op_schrodingerRep_apply_schwartz_ae (ħ : ℝ) {K : ℝ × ℝ → ℂ}
    (hK : Integrable K volume) (u : 𝓢(ℝ, ℂ)) :
    let hKm : Integrable (K ∘ heisenbergQuotientZAxisHomeomorph) heisenbergPhaseMeasure := by
      simpa only [coe_heisenbergQuotientZAxisMeasurableEquiv] using
        measurePreserving_heisenbergQuotientZAxisMeasurableEquiv.integrable_comp_of_integrable hK
    (relativeConvL1Op (schrodingerRep ħ) (isUnitary_schrodingerRep ħ)
      (isStronglyContinuous_schrodingerRep ħ) isComplementedCommutatorSection_zAxis.continuous
      isComplementedCommutatorSection_zAxis.rightInverse heisenbergPhaseMeasure
      (hKm.toL1 _) (u.toLp 2 volume) : ℝ → ℂ) =ᵐ[volume]
      TauCeti.quantizeSchwartzValue
        (fun p : ℝ × ℝ ↦
          𝓕 (fun w : WithLp 2 (ℝ × ℝ) ↦ K w.ofLp)
            (WithLp.toLp 2 (p.2 / (2 * Real.pi), -ħ * p.1)) •
            ContinuousLinearMap.id ℂ ℂ) u := by
  intro hKm
  let T := relativeConvL1Op (schrodingerRep ħ) (isUnitary_schrodingerRep ħ)
    (isStronglyContinuous_schrodingerRep ħ) isComplementedCommutatorSection_zAxis.continuous
    isComplementedCommutatorSection_zAxis.rightInverse heisenbergPhaseMeasure (hKm.toL1 _)
  let Tu : Lp ℂ 2 (volume : Measure ℝ) := T (u.toLp 2 volume)
  let Q : ℝ → ℂ := TauCeti.quantizeSchwartzValue
    (fun p : ℝ × ℝ ↦
      𝓕 (fun w : WithLp 2 (ℝ × ℝ) ↦ K w.ofLp)
        (WithLp.toLp 2 (p.2 / (2 * Real.pi), -ħ * p.1)) •
        ContinuousLinearMap.id ℂ ℂ) u
  have hemb : MeasurableEmbedding (WithLp.ofLp : WithLp 2 (ℝ × ℝ) → ℝ × ℝ) :=
    (MeasurableEquiv.toLp 2 (ℝ × ℝ)).symm.measurableEmbedding
  have hK_lp : Integrable (fun w : WithLp 2 (ℝ × ℝ) ↦ K w.ofLp)
      (volume : Measure (WithLp 2 (ℝ × ℝ))) :=
    (WithLp.volume_preserving_ofLp ℝ ℝ).integrable_comp_of_integrable hK
  have htoLp_cont : Continuous (WithLp.toLp 2 : ℝ × ℝ → WithLp 2 (ℝ × ℝ)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.continuous
  have hQ_eq (q : ℝ) : Q q = ∫ ζ : ℝ, Complex.exp (2 * Real.pi * Complex.I * q * ζ) *
      𝓕 (fun w : WithLp 2 (ℝ × ℝ) ↦ K w.ofLp) (WithLp.toLp 2 (ζ, -ħ * q)) *
      𝓕 (u : ℝ → ℂ) ζ := by
    dsimp only [Q]; rw [TauCeti.quantizeSchwartzValue_def]
    congr 1 with ζ
    simp only [Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial,
      smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
    have hexp : ((2 * Real.pi * (q * ζ) : ℝ) : ℂ) * Complex.I =
        2 * Real.pi * Complex.I * q * ζ := by push_cast; ring
    rw [hexp, SchwartzMap.fourier_coe]
    ring
  have hFu_int : Integrable (𝓕 (u : ℝ → ℂ)) volume := by
    rw [← SchwartzMap.fourier_coe]; exact (SchwartzMap.fourierTransformCLM ℂ u).integrable
  have hFu_inv (x : ℝ) : u x = ∫ ζ : ℝ, Complex.exp (2 * Real.pi * Complex.I * x * ζ) *
      𝓕 (u : ℝ → ℂ) ζ := by
    have hinv := congrFun (u.continuous.fourierInv_fourier_eq u.integrable hFu_int) x
    rw [← hinv, Real.fourierInv_eq']
    congr 1 with ζ
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
    congr 2; push_cast; ring
  obtain ⟨Cu, hCu_bd⟩ := u.decay' 0 0
  have hCu (x : ℝ) : ‖u x‖ ≤ Cu := by
    change ‖u.toFun x‖ ≤ Cu
    simpa only [pow_zero, norm_iteratedFDeriv_zero, one_mul] using hCu_bd x
  have hFK_bdd (w : WithLp 2 (ℝ × ℝ)) :
      ‖𝓕 (fun v : WithLp 2 (ℝ × ℝ) ↦ K v.ofLp) w‖ ≤ ∫ p : ℝ × ℝ, ‖K p‖ := by
    rw [Real.fourier_eq']
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    rw [← (WithLp.volume_preserving_ofLp ℝ ℝ).integral_comp hemb (fun p : ℝ × ℝ ↦ ‖K p‖)]
    congr 1 with v
    rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hQ_bdd (q : ℝ) : ‖Q q‖ ≤ (∫ p : ℝ × ℝ, ‖K p‖) * ∫ ζ : ℝ, ‖𝓕 (u : ℝ → ℂ) ζ‖ := by
    rw [hQ_eq q]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    refine integral_mono ?_ (hFu_int.norm.const_mul _) fun ζ ↦ ?_
    · refine (hFu_int.norm.const_mul (∫ p : ℝ × ℝ, ‖K p‖)).mono' ?_ (.of_forall fun ζ ↦ ?_)
      · refine AEStronglyMeasurable.norm (AEStronglyMeasurable.mul ?_ hFu_int.aestronglyMeasurable)
        refine (Continuous.aestronglyMeasurable ?_).mul
          (hK_lp.continuous_fourier.comp (htoLp_cont.comp
            (continuous_id.prodMk continuous_const))).aestronglyMeasurable
        exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      · rw [norm_norm, norm_mul, norm_mul,
          show (2 : ℂ) * Real.pi * Complex.I * q * ζ =
            ((2 * Real.pi * q * ζ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]
        exact mul_le_mul_of_nonneg_right (hFK_bdd _) (norm_nonneg _)
    · rw [norm_mul, norm_mul,
        show (2 : ℂ) * Real.pi * Complex.I * q * ζ =
          ((2 * Real.pi * q * ζ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      exact mul_le_mul_of_nonneg_right (hFK_bdd _) (norm_nonneg _)
  have hQ_meas : StronglyMeasurable Q := by
    have hfun : Q = fun q : ℝ ↦ ∫ ζ : ℝ, Complex.exp (2 * Real.pi * Complex.I * q * ζ) *
        𝓕 (fun w : WithLp 2 (ℝ × ℝ) ↦ K w.ofLp) (WithLp.toLp 2 (ζ, -ħ * q)) *
        𝓕 (u : ℝ → ℂ) ζ := funext hQ_eq
    rw [hfun]
    refine Continuous.stronglyMeasurable ?_
    refine continuous_of_dominated (F := fun (q : ℝ) (ζ : ℝ) ↦
        Complex.exp (2 * Real.pi * Complex.I * q * ζ) *
          𝓕 (fun w : WithLp 2 (ℝ × ℝ) ↦ K w.ofLp) (WithLp.toLp 2 (ζ, -ħ * q)) *
          𝓕 (u : ℝ → ℂ) ζ)
      (fun q ↦ ?_) (fun q ↦ .of_forall fun ζ ↦ ?_) (hFu_int.norm.const_mul (∫ p, ‖K p‖))
      (.of_forall fun ζ ↦ ?_)
    · refine ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (hK_lp.continuous_fourier.comp (htoLp_cont.comp
          (continuous_id.prodMk continuous_const)))).aestronglyMeasurable.mul
        hFu_int.aestronglyMeasurable
    · rw [norm_mul, norm_mul,
        show (2 : ℂ) * Real.pi * Complex.I * q * ζ =
          ((2 * Real.pi * q * ζ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      exact mul_le_mul_of_nonneg_right (hFK_bdd _) (norm_nonneg _)
    · refine ((Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul
          continuous_const)).mul
        (hK_lp.continuous_fourier.comp (htoLp_cont.comp
          (continuous_const.prodMk (continuous_const.mul continuous_id))))).mul continuous_const
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s _ hs ↦ by
      have : IsFiniteMeasure (volume.restrict s) := ⟨by simpa using hs⟩
      exact ((Lp.memLp Tu).restrict s).integrable one_le_two)
    (fun s _ hs ↦ ?_) (fun s hs_meas hs ↦ ?_)
  · refine IntegrableOn.mono_set (s := s) ?_ Subset.rfl
    refine ((integrableOn_const (C := (∫ p : ℝ × ℝ, ‖K p‖) * ∫ ζ : ℝ, ‖𝓕 (u : ℝ → ℂ) ζ‖)
      hs.ne).mono' (hQ_meas.aestronglyMeasurable.restrict) ?_)
    filter_upwards with q
    exact hQ_bdd q
  · let w : Lp ℂ 2 (volume : Measure ℝ) := indicatorConstLp 2 hs_meas hs.ne (1 : ℂ)
    have hw_ae : (w : ℝ → ℂ) =ᵐ[volume] s.indicator (fun _ ↦ (1 : ℂ)) := indicatorConstLp_coeFn
    have hw_int : Integrable (fun q : ℝ ↦ (w : ℝ → ℂ) q) volume :=
      (integrable_indicator_iff hs_meas).mpr (integrableOn_const hs.ne) |>.congr hw_ae.symm
    have hL : ∫ q in s, (Tu : ℝ → ℂ) q = ⟪w, T (u.toLp 2 volume)⟫_ℂ := by
      rw [L2.inner_def, ← integral_indicator hs_meas]
      refine integral_congr_ae ?_
      filter_upwards [hw_ae] with q hq
      rw [RCLike.inner_apply, hq]
      dsimp only [Tu]
      by_cases hqs : q ∈ s
      · simp [hqs]
      · simp [hqs]
    have hR : ∫ q in s, Q q = ∫ q : ℝ, starRingEnd ℂ ((w : ℝ → ℂ) q) * Q q := by
      rw [← integral_indicator hs_meas]
      refine integral_congr_ae ?_
      filter_upwards [hw_ae] with q hq
      rw [hq]
      by_cases hqs : q ∈ s
      · simp [hqs]
      · simp [hqs]
    rw [hL, hR]
    dsimp only [T]
    rw [inner_relativeConvL1Op_apply,
      ← measurePreserving_heisenbergQuotientZAxisMeasurableEquiv_symm.integral_comp
        heisenbergQuotientZAxisMeasurableEquiv.symm.measurableEmbedding]
    have hstep1 : (∫ p : ℝ × ℝ,
        ((Integrable.toL1 (K ∘ heisenbergQuotientZAxisHomeomorph) hKm :
          HeisenbergGroup ℝ ⧸ (zAxis : Subgroup (HeisenbergGroup ℝ)) → ℂ)
          (heisenbergQuotientZAxisMeasurableEquiv.symm p)) *
        ⟪w, schrodingerRep ħ
          (heisenbergZAxisSection (heisenbergQuotientZAxisMeasurableEquiv.symm p))
          (u.toLp 2 volume)⟫_ℂ) =
        ∫ p : ℝ × ℝ, K p * ∫ q : ℝ, starRingEnd ℂ ((w : ℝ → ℂ) q) *
          Complex.exp (2 * Real.pi * Complex.I * ħ * q * p.2) * u (q - p.1) := by
      refine integral_congr_ae ?_
      have hL1_ae : (Integrable.toL1 (K ∘ heisenbergQuotientZAxisHomeomorph) hKm :
          HeisenbergGroup ℝ ⧸ (zAxis : Subgroup (HeisenbergGroup ℝ)) → ℂ) =ᵐ[heisenbergPhaseMeasure]
          K ∘ heisenbergQuotientZAxisHomeomorph := Integrable.coeFn_toL1 hKm
      filter_upwards
        [measurePreserving_heisenbergQuotientZAxisMeasurableEquiv_symm.quasiMeasurePreserving.ae
          hL1_ae] with p hp
      rw [hp, Function.comp_apply, coe_heisenbergQuotientZAxisMeasurableEquiv_symm,
        heisenbergQuotientZAxisHomeomorph.apply_symm_apply, heisenbergZAxisSection_symm_apply]
      congr 1; rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_schrodingerRep ħ ⟨p.1, p.2, 0⟩ (u.toLp 2 volume),
        (measurePreserving_sub_right volume p.1).quasiMeasurePreserving.ae (u.coeFn_toLp 2 volume)]
        with q hq₁ hq₂
      rw [hq₁, hq₂, RCLike.inner_apply]
      have hexp : Complex.exp (-2 * Real.pi * Complex.I * ħ * (↑(0 : ℝ) - ↑q * ↑p.2)) =
          Complex.exp (2 * Real.pi * Complex.I * ħ * q * p.2) := by
        congr 1; push_cast; ring
      rw [hexp]; ring
    have hu_ae_int : Integrable (fun t : (ℝ × ℝ) × ℝ ↦
        K t.1 * (starRingEnd ℂ ((w : ℝ → ℂ) t.2) *
          Complex.exp (2 * Real.pi * Complex.I * ħ * t.2 * t.1.2) * u (t.2 - t.1.1)))
        (volume.prod volume) := by
      have hdom : Integrable (fun t : (ℝ × ℝ) × ℝ ↦ ‖K t.1‖ * (‖(w : ℝ → ℂ) t.2‖ * Cu))
          (volume.prod volume) :=
        hK.norm.mul_prod (hw_int.norm.mul_const Cu)
      refine hdom.mono' ?_ (.of_forall fun t ↦ ?_)
      · refine AEStronglyMeasurable.mul
          (hK.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst) ?_
        refine AEStronglyMeasurable.mul ?_ ?_
        · refine AEStronglyMeasurable.mul (Complex.continuous_conj.comp_aestronglyMeasurable
              ((Lp.aestronglyMeasurable w).comp_quasiMeasurePreserving
                Measure.quasiMeasurePreserving_snd)) ?_
          exact (by fun_prop : Continuous fun t : (ℝ × ℝ) × ℝ ↦
            Complex.exp (2 * Real.pi * Complex.I * ħ * t.2 * t.1.2)).aestronglyMeasurable
        · exact (u.continuous.comp (continuous_snd.sub (continuous_fst.comp continuous_fst))
            ).aestronglyMeasurable
      · rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj,
          show (2 : ℂ) * Real.pi * Complex.I * ħ * t.2 * t.1.2 =
            ((2 * Real.pi * ħ * t.2 * t.1.2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hCu _) (norm_nonneg _)) (norm_nonneg _)
    have hstep2 : (∫ p : ℝ × ℝ, K p * ∫ q : ℝ, starRingEnd ℂ ((w : ℝ → ℂ) q) *
        Complex.exp (2 * Real.pi * Complex.I * ħ * q * p.2) * u (q - p.1)) =
        ∫ q : ℝ, starRingEnd ℂ ((w : ℝ → ℂ) q) *
          ∫ p : ℝ × ℝ, K p * Complex.exp (2 * Real.pi * Complex.I * ħ * q * p.2) * u (q - p.1) := by
      have hswap := integral_integral_swap (μ := (volume : Measure (ℝ × ℝ)))
        (ν := (volume : Measure ℝ))
        (f := fun p q ↦ K p * (starRingEnd ℂ ((w : ℝ → ℂ) q) *
          Complex.exp (2 * Real.pi * Complex.I * ħ * q * p.2) * u (q - p.1))) hu_ae_int
      calc
        (∫ p : ℝ × ℝ, K p * ∫ q : ℝ, starRingEnd ℂ ((w : ℝ → ℂ) q) *
            Complex.exp (2 * Real.pi * Complex.I * ħ * q * p.2) * u (q - p.1))
            = ∫ p : ℝ × ℝ, ∫ q : ℝ, K p * (starRingEnd ℂ ((w : ℝ → ℂ) q) *
                Complex.exp (2 * Real.pi * Complex.I * ħ * q * p.2) * u (q - p.1)) := by
              congr 1 with p; rw [integral_const_mul]
        _ = ∫ q : ℝ, ∫ p : ℝ × ℝ, K p * (starRingEnd ℂ ((w : ℝ → ℂ) q) *
                Complex.exp (2 * Real.pi * Complex.I * ħ * q * p.2) * u (q - p.1)) := hswap
        _ = ∫ q : ℝ, starRingEnd ℂ ((w : ℝ → ℂ) q) *
              ∫ p : ℝ × ℝ, K p * Complex.exp (2 * Real.pi * Complex.I * ħ * q * p.2) *
                u (q - p.1) := by
              congr 1 with q; rw [← integral_const_mul]
              congr 1 with p; ring
    have hinner_swap (q : ℝ) : (∫ p : ℝ × ℝ, K p *
        Complex.exp (2 * Real.pi * Complex.I * ħ * q * p.2) * u (q - p.1)) = Q q := by
      rw [hQ_eq q]
      have hdom2 : Integrable (fun t : (ℝ × ℝ) × ℝ ↦
          K t.1 * Complex.exp (2 * Real.pi * Complex.I * ħ * q * t.1.2) *
            (Complex.exp (2 * Real.pi * Complex.I * (q - t.1.1 : ℝ) * t.2) * 𝓕 (u : ℝ → ℂ) t.2))
          (volume.prod volume) := by
        refine (hK.norm.mul_prod hFu_int.norm).mono' ?_ (.of_forall fun t ↦ ?_)
        · refine ((hK.aestronglyMeasurable.comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_fst).mul ?_).mul ?_
          · exact (Complex.continuous_exp.comp (continuous_const.mul
              (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)))
              ).aestronglyMeasurable
          · refine (by fun_prop : Continuous fun t : (ℝ × ℝ) × ℝ ↦
                Complex.exp (2 * Real.pi * Complex.I * (q - t.1.1 : ℝ) * t.2)
                ).aestronglyMeasurable.mul
              (hFu_int.aestronglyMeasurable.comp_quasiMeasurePreserving
                Measure.quasiMeasurePreserving_snd)
        · rw [norm_mul, norm_mul, norm_mul,
            show (2 : ℂ) * Real.pi * Complex.I * ħ * q * t.1.2 =
              ((2 * Real.pi * ħ * q * t.1.2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
            show (2 : ℂ) * Real.pi * Complex.I * (q - t.1.1 : ℝ) * t.2 =
              ((2 * Real.pi * (q - t.1.1) * t.2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one, one_mul]
      have hswap2 := integral_integral_swap (μ := (volume : Measure (ℝ × ℝ)))
        (ν := (volume : Measure ℝ))
        (f := fun p ζ ↦ K p * Complex.exp (2 * Real.pi * Complex.I * ħ * q * p.2) *
          (Complex.exp (2 * Real.pi * Complex.I * (q - p.1 : ℝ) * ζ) * 𝓕 (u : ℝ → ℂ) ζ)) hdom2
      calc
        (∫ p : ℝ × ℝ, K p * Complex.exp (2 * Real.pi * Complex.I * ħ * q * p.2) * u (q - p.1))
            = ∫ p : ℝ × ℝ, ∫ ζ : ℝ, K p * Complex.exp (2 * Real.pi * Complex.I * ħ * q * p.2) *
                (Complex.exp (2 * Real.pi * Complex.I * (q - p.1 : ℝ) * ζ) * 𝓕 (u : ℝ → ℂ) ζ) := by
              congr 1 with p; rw [hFu_inv (q - p.1), integral_const_mul]
        _ = ∫ ζ : ℝ, ∫ p : ℝ × ℝ, K p * Complex.exp (2 * Real.pi * Complex.I * ħ * q * p.2) *
                (Complex.exp (2 * Real.pi * Complex.I * (q - p.1 : ℝ) * ζ) * 𝓕 (u : ℝ → ℂ) ζ) :=
              hswap2
        _ = ∫ ζ : ℝ, Complex.exp (2 * Real.pi * Complex.I * q * ζ) *
                𝓕 (fun w : WithLp 2 (ℝ × ℝ) ↦ K w.ofLp) (WithLp.toLp 2 (ζ, -ħ * q)) *
                𝓕 (u : ℝ → ℂ) ζ := by
              congr 1 with ζ
              have hfac : ∀ p : ℝ × ℝ,
                  K p * Complex.exp (2 * Real.pi * Complex.I * ħ * q * p.2) *
                    (Complex.exp (2 * Real.pi * Complex.I * (q - p.1 : ℝ) * ζ) *
                      𝓕 (u : ℝ → ℂ) ζ) =
                  (Complex.exp (-2 * Real.pi * Complex.I * (p.1 * ζ - p.2 * (ħ * q))) * K p) *
                    (Complex.exp (2 * Real.pi * Complex.I * q * ζ) * 𝓕 (u : ℝ → ℂ) ζ) := fun p ↦ by
                have hexp1 : Complex.exp (2 * Real.pi * Complex.I * ħ * q * p.2) *
                    Complex.exp (2 * Real.pi * Complex.I * (q - p.1 : ℝ) * ζ) =
                    Complex.exp (-2 * Real.pi * Complex.I * (p.1 * ζ - p.2 * (ħ * q))) *
                      Complex.exp (2 * Real.pi * Complex.I * q * ζ) := by
                  rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
                calc
                  K p * Complex.exp (2 * Real.pi * Complex.I * ħ * q * p.2) *
                      (Complex.exp (2 * Real.pi * Complex.I * (q - p.1 : ℝ) * ζ) *
                        𝓕 (u : ℝ → ℂ) ζ)
                      = K p * (Complex.exp (2 * Real.pi * Complex.I * ħ * q * p.2) *
                          Complex.exp (2 * Real.pi * Complex.I * (q - p.1 : ℝ) * ζ)) *
                          𝓕 (u : ℝ → ℂ) ζ := by ring
                  _ = K p * (Complex.exp (-2 * Real.pi * Complex.I * (p.1 * ζ - p.2 * (ħ * q))) *
                          Complex.exp (2 * Real.pi * Complex.I * q * ζ)) * 𝓕 (u : ℝ → ℂ) ζ := by
                        rw [hexp1]
                  _ = _ := by ring
              have hint_eq : (∫ p : ℝ × ℝ,
                  K p * Complex.exp (2 * Real.pi * Complex.I * ħ * q * p.2) *
                    (Complex.exp (2 * Real.pi * Complex.I * (q - p.1 : ℝ) * ζ) *
                      𝓕 (u : ℝ → ℂ) ζ)) =
                  (∫ p : ℝ × ℝ,
                    Complex.exp (-2 * Real.pi * Complex.I * (p.1 * ζ - p.2 * (ħ * q))) * K p) *
                    (Complex.exp (2 * Real.pi * Complex.I * q * ζ) * 𝓕 (u : ℝ → ℂ) ζ) := by
                rw [← integral_mul_const]; exact integral_congr_ae (.of_forall hfac)
              have hinner_f : (∫ p : ℝ × ℝ,
                  Complex.exp (-2 * Real.pi * Complex.I * (p.1 * ζ - p.2 * (ħ * q))) * K p) =
                  ∫ v : WithLp 2 (ℝ × ℝ),
                    Complex.exp (↑(-2 * Real.pi * inner ℝ v (WithLp.toLp 2 (ζ, -ħ * q))) *
                      Complex.I) • K v.ofLp := by
                rw [← (WithLp.volume_preserving_ofLp ℝ ℝ).integral_comp hemb
                  (fun p : ℝ × ℝ ↦
                    Complex.exp (-2 * Real.pi * Complex.I * (p.1 * ζ - p.2 * (ħ * q))) * K p)]
                congr 1 with v
                rw [WithLp.prod_inner_apply]
                simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
                congr 2; push_cast; ring
              rw [hint_eq, hinner_f]
              conv_rhs => rw [Real.fourier_eq']
              ring
    rw [hstep1, hstep2]
    congr 1 with q; rw [hinner_swap q]

/-- **Exact $\rho_\hbar(\hat{a}) = a(X, D)$ Correspondence (Section 1)**: for $\hbar \ne 0$ and any
continuous integrable symbol $a : \mathbb{R} \times \mathbb{R} \to \mathbb{C}$ whose twisted
inverse Fourier transform $K_a = \mathcal{F}^{-1}((w_1, w_2) \mapsto a(-\hbar^{-1} w_2, 2\pi w_1))$
is integrable on `WithLp 2 (ℝ × ℝ)`, `relativeConvL1Op (schrodingerRep ħ)` with kernel
`p ↦ K_a (WithLp.toLp 2 p)` equals
`TauCeti.quantizeSchwartzValue (fun p ↦ a p • ContinuousLinearMap.id ℂ ℂ)` on every Schwartz
function $u \in \mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
theorem relativeConvL1Op_schrodingerRep_fourierInv_eq_quantizeSchwartzValue {ħ : ℝ} (hħ : ħ ≠ 0)
    {a : ℝ × ℝ → ℂ} (ha_cont : Continuous a) (ha_int : Integrable a volume)
    (hKa_int : Integrable (𝓕⁻ (fun w : WithLp 2 (ℝ × ℝ) ↦
      a (-ħ⁻¹ * w.ofLp.2, 2 * Real.pi * w.ofLp.1))) volume)
    (u : 𝓢(ℝ, ℂ)) :
    let b : WithLp 2 (ℝ × ℝ) → ℂ := fun w ↦ a (-ħ⁻¹ * w.ofLp.2, 2 * Real.pi * w.ofLp.1)
    let K_a : ℝ × ℝ → ℂ := fun p ↦ 𝓕⁻ b (WithLp.toLp 2 p)
    let hKa_prod : Integrable K_a volume :=
      (WithLp.volume_preserving_toLp ℝ ℝ).integrable_comp_of_integrable hKa_int
    let hKm : Integrable (K_a ∘ heisenbergQuotientZAxisHomeomorph) heisenbergPhaseMeasure := by
      simpa only [coe_heisenbergQuotientZAxisMeasurableEquiv] using
        measurePreserving_heisenbergQuotientZAxisMeasurableEquiv.integrable_comp_of_integrable
          hKa_prod
    (relativeConvL1Op (schrodingerRep ħ) (isUnitary_schrodingerRep ħ)
      (isStronglyContinuous_schrodingerRep ħ) isComplementedCommutatorSection_zAxis.continuous
      isComplementedCommutatorSection_zAxis.rightInverse heisenbergPhaseMeasure
      (hKm.toL1 _) (u.toLp 2 volume) : ℝ → ℂ) =ᵐ[volume]
      TauCeti.quantizeSchwartzValue (fun p : ℝ × ℝ ↦ a p • ContinuousLinearMap.id ℂ ℂ) u := by
  intro b K_a hKa_prod hKm
  let eProd := heisenbergWeylTwistProdEquiv hħ
  let e : WithLp 2 (ℝ × ℝ) ≃L[ℝ] WithLp 2 (ℝ × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).trans
      (eProd.trans (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm)
  let aLp : WithLp 2 (ℝ × ℝ) → ℂ := fun w ↦ a w.ofLp
  have haLp_int : Integrable aLp volume :=
    (WithLp.volume_preserving_ofLp ℝ ℝ).integrable_comp_of_integrable ha_int
  have hb_eq : b = aLp ∘ e := funext fun w ↦ by
    simp only [b, aLp, Function.comp_apply, e, eProd, ContinuousLinearEquiv.trans_apply,
      WithLp.prodContinuousLinearEquiv_symm_apply, WithLp.ofLp_toLp]; rfl
  have hb_cont : Continuous b := ha_cont.comp (eProd.continuous.comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).continuous)
  have hb_int : Integrable b volume := by
    rw [hb_eq]; exact integrable_comp_continuousLinearEquiv_withLp haLp_int e
  have hFb_int : Integrable (𝓕 b) volume := by
    have hneg : (fun w : WithLp 2 (ℝ × ℝ) ↦ 𝓕 b w) = fun w ↦ 𝓕⁻ b (-w) :=
      funext fun w ↦ by rw [Real.fourierInv_eq_fourier_neg, neg_neg]
    rw [show 𝓕 b = fun w ↦ 𝓕⁻ b (-w) from hneg]
    exact hKa_int.comp_neg
  have hFK : 𝓕 (fun w : WithLp 2 (ℝ × ℝ) ↦ K_a w.ofLp) = b := by
    have hcomp : (fun w : WithLp 2 (ℝ × ℝ) ↦ K_a w.ofLp) = 𝓕⁻ b := funext fun w ↦ by
      simp only [K_a, WithLp.toLp_ofLp]
    rw [hcomp]
    exact hb_cont.fourier_fourierInv_eq hb_int hFb_int
  have hsym (p : ℝ × ℝ) :
      𝓕 (fun w : WithLp 2 (ℝ × ℝ) ↦ K_a w.ofLp)
        (WithLp.toLp 2 (p.2 / (2 * Real.pi), -ħ * p.1)) = a p := by
    rw [hFK]
    change a (-ħ⁻¹ * (-ħ * p.1), 2 * Real.pi * (p.2 / (2 * Real.pi))) = a p
    congr 1; ext <;> field_simp [hħ, Real.pi_ne_zero]
  refine (relativeConvL1Op_schrodingerRep_apply_schwartz_ae ħ hKa_prod u).trans ?_
  filter_upwards with q
  simp only [hsym]

/-- **Schwartz-Symbol Specialization of $\rho_\hbar(\hat{a}) = a(X, D)$**: for $\hbar \ne 0$,
any Schwartz symbol `a : 𝓢(ℝ × ℝ, ℂ)`, and any Schwartz state `u : 𝓢(ℝ, ℂ)`, the twisted
inverse Fourier transform $K_a$ is automatically integrable and
`relativeConvL1Op (schrodingerRep ħ)` with kernel $K_a$ equals `TauCeti.quantizeSchwartzValue`
of `a` almost everywhere. -/
theorem relativeConvL1Op_schrodingerRep_schwartzSymbol {ħ : ℝ} (hħ : ħ ≠ 0) (a : 𝓢(ℝ × ℝ, ℂ))
    (u : 𝓢(ℝ, ℂ)) :
    let b : WithLp 2 (ℝ × ℝ) → ℂ := fun w ↦ a (-ħ⁻¹ * w.ofLp.2, 2 * Real.pi * w.ofLp.1)
    let K_a : ℝ × ℝ → ℂ := fun p ↦ 𝓕⁻ b (WithLp.toLp 2 p)
    let hKa_int : Integrable (𝓕⁻ b) volume := by
      let eProd := heisenbergWeylTwistProdEquiv hħ
      let e : WithLp 2 (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).trans eProd
      let bs : 𝓢(WithLp 2 (ℝ × ℝ), ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e a
      have hbs : (bs : WithLp 2 (ℝ × ℝ) → ℂ) = b := funext fun w ↦ rfl
      have hneg : (𝓕⁻ b : WithLp 2 (ℝ × ℝ) → ℂ) =
          fun w ↦ 𝓕 (bs : WithLp 2 (ℝ × ℝ) → ℂ) (-w) := by
        ext w; rw [Real.fourierInv_eq_fourier_neg, hbs]
      rw [hneg, ← SchwartzMap.fourier_coe]
      exact (SchwartzMap.fourierTransformCLM ℂ bs).integrable.comp_neg
    let hKa_prod : Integrable K_a volume :=
      (WithLp.volume_preserving_toLp ℝ ℝ).integrable_comp_of_integrable hKa_int
    let hKm : Integrable (K_a ∘ heisenbergQuotientZAxisHomeomorph) heisenbergPhaseMeasure := by
      simpa only [coe_heisenbergQuotientZAxisMeasurableEquiv] using
        measurePreserving_heisenbergQuotientZAxisMeasurableEquiv.integrable_comp_of_integrable
          hKa_prod
    (relativeConvL1Op (schrodingerRep ħ) (isUnitary_schrodingerRep ħ)
      (isStronglyContinuous_schrodingerRep ħ) isComplementedCommutatorSection_zAxis.continuous
      isComplementedCommutatorSection_zAxis.rightInverse heisenbergPhaseMeasure
      (hKm.toL1 _) (u.toLp 2 volume) : ℝ → ℂ) =ᵐ[volume]
      TauCeti.quantizeSchwartzValue (fun p : ℝ × ℝ ↦ a p • ContinuousLinearMap.id ℂ ℂ) u := by
  intro b K_a hKa_int hKa_prod hKm
  let aLp : 𝓢(WithLp 2 (ℝ × ℝ), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ) a
  have ha_int : Integrable (a : ℝ × ℝ → ℂ) volume :=
    (WithLp.volume_preserving_toLp ℝ ℝ).integrable_comp_of_integrable aLp.integrable
  exact relativeConvL1Op_schrodingerRep_fourierInv_eq_quantizeSchwartzValue hħ
    a.continuous ha_int hKa_int u

end WeylPDO

/-! ### Heisenberg Proposition 3 operator-norm bounds -/

section HeisenbergProp3

/-- On `HeisenbergGroup ℝ` with `ħ ≠ 0`, the supremum norm of `parenTransformBCF` of a planar
pullback `K ∘ heisenbergQuotientZAxisHomeomorph` equals the global supremum of the two-dimensional
Fourier transform `‖𝓕 (K ∘ WithLp.ofLp) w‖`. -/
theorem norm_parenTransformBCF_zAxis_comp_eq_iSup_fourier {ħ : ℝ} (hħ : ħ ≠ 0)
    {K : ℝ × ℝ → ℂ} (hK : Integrable K volume) :
    let hKm : Integrable (K ∘ heisenbergQuotientZAxisHomeomorph) heisenbergPhaseMeasure := by
      simpa only [coe_heisenbergQuotientZAxisMeasurableEquiv] using
        measurePreserving_heisenbergQuotientZAxisMeasurableEquiv.integrable_comp_of_integrable hK
    ‖parenTransformBCF isComplementedCommutatorSection_zAxis
        (isUnitaryChar_heisenbergCentralChar ħ) heisenbergPhaseMeasure
        (hKm.toL1 (K ∘ heisenbergQuotientZAxisHomeomorph))‖ =
      ⨆ w : WithLp 2 (ℝ × ℝ), ‖𝓕 (fun v : WithLp 2 (ℝ × ℝ) ↦ K v.ofLp) w‖ := by
  intro hKm
  have hemb : MeasurableEmbedding (WithLp.ofLp : WithLp 2 (ℝ × ℝ) → ℝ × ℝ) :=
    (MeasurableEquiv.toLp 2 (ℝ × ℝ)).symm.measurableEmbedding
  have hbdd_pt (w : WithLp 2 (ℝ × ℝ)) :
      ‖𝓕 (fun v : WithLp 2 (ℝ × ℝ) ↦ K v.ofLp) w‖ ≤ ∫ p : ℝ × ℝ, ‖K p‖ := by
    rw [Real.fourier_eq']
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    rw [← (WithLp.volume_preserving_ofLp ℝ ℝ).integral_comp hemb (fun p : ℝ × ℝ ↦ ‖K p‖)]
    congr 1 with v
    rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hbdd : BddAbove (Set.range fun w : WithLp 2 (ℝ × ℝ) ↦
      ‖𝓕 (fun v : WithLp 2 (ℝ × ℝ) ↦ K v.ofLp) w‖) :=
    ⟨∫ p : ℝ × ℝ, ‖K p‖, by rintro _ ⟨w, rfl⟩; exact hbdd_pt w⟩
  refine le_antisymm ?_ (ciSup_le fun w ↦ ?_)
  · refine (BoundedContinuousFunction.norm_le (Real.iSup_nonneg fun _ ↦ norm_nonneg _)).mpr
      fun g ↦ ?_
    rw [parenTransformBCF_toL1 isComplementedCommutatorSection_zAxis
      (isUnitaryChar_heisenbergCentralChar ħ) hKm g, parenTransform_zAxis_comp_eq_fourier]
    exact le_ciSup hbdd _
  · let g : HeisenbergGroup ℝ := ⟨-(w.ofLp.2 / ħ), w.ofLp.1 / ħ, 0⟩
    have hw_eq : WithLp.toLp 2 (ħ * g.y, -ħ * g.x) = w :=
      (congrArg (WithLp.toLp 2) (show (ħ * g.y, -ħ * g.x) = w.ofLp by
        ext <;> dsimp only [g] <;> field_simp [hħ])).trans (WithLp.toLp_ofLp 2 w)
    rw [← hw_eq, ← parenTransform_zAxis_comp_eq_fourier,
      ← parenTransformBCF_toL1 isComplementedCommutatorSection_zAxis
        (isUnitaryChar_heisenbergCentralChar ħ) hKm g]
    exact BoundedContinuousFunction.norm_coe_le_norm _ g

/-- **Heisenberg Proposition 3 (Quotient Form)**: for $\hbar \ne 0$ and any kernel
$f : H(\mathbb{R}) / Z \to \mathbb{C}$ such that $f \cdot (\Phi \circ s)^{-1}$ is
`heisenbergPhaseMeasure`-integrable (where $\Phi$ is the Gaussian diagonal wavelet of
`schrodingerRep ħ`), $\|\rho_\hbar(f)\| \le \|\wideparen{f (\Phi \circ s)^{-1}}\|_\infty$. -/
theorem norm_relativeConvL1Op_schrodingerRep_le_parenTransform {ħ : ℝ} (hħ : ħ ≠ 0)
    {f : HeisenbergGroup ℝ ⧸ (zAxis : Subgroup (HeisenbergGroup ℝ)) → ℂ}
    (hfΦ : Integrable (fun q ↦ f q * (diagonalWavelet (schrodingerRep ħ)
      (isUnitary_schrodingerRep ħ) (isStronglyContinuous_schrodingerRep ħ) gaussianWavelet
      (heisenbergZAxisSection q))⁻¹) heisenbergPhaseMeasure) :
    ‖relativeConvL1Op (schrodingerRep ħ) (isUnitary_schrodingerRep ħ)
        (isStronglyContinuous_schrodingerRep ħ) isComplementedCommutatorSection_zAxis.continuous
        isComplementedCommutatorSection_zAxis.rightInverse heisenbergPhaseMeasure
        ((integrable_of_integrable_mul_diagonalWavelet_comp_inv (schrodingerRep ħ)
          (isUnitary_schrodingerRep ħ) (isStronglyContinuous_schrodingerRep ħ)
          isComplementedCommutatorSection_zAxis.continuous gaussianWavelet hfΦ
          (Filter.Eventually.of_forall fun _ _ ↦
            diagonalWavelet_schrodingerRep_gaussianWavelet_ne_zero ħ _)).toL1 f)‖ ≤
      ‖parenTransformBCF isComplementedCommutatorSection_zAxis
        (isUnitaryChar_heisenbergCentralChar ħ) heisenbergPhaseMeasure (hfΦ.toL1 _)‖ :=
  (isModSquareIntegrable_schrodingerRep hħ).norm_relativeConvL1Op_le_parenTransform
    isUnimodularGroup_heisenbergQuotientZAxis (isIrreducibleUnitary_schrodingerRep hħ)
    (isStronglyContinuous_schrodingerRep ħ) isComplementedCommutatorSection_zAxis.continuous
    isComplementedCommutatorSection_zAxis.rightInverse isComplementedCommutatorSection_zAxis
    le_rfl (isUnitaryChar_heisenbergCentralChar ħ) (schrodingerRep_zAxis ħ) heisenbergPhaseMeasure
    norm_gaussianWavelet hfΦ (Filter.Eventually.of_forall fun _ _ ↦
      diagonalWavelet_schrodingerRep_gaussianWavelet_ne_zero ħ _)

/-- Pullback integrability from `ℝ × ℝ` to `HeisenbergGroup ℝ ⧸ zAxis` with
`heisenbergPhaseMeasure`. -/
theorem integrable_comp_heisenbergQuotientZAxisHomeomorph {K : ℝ × ℝ → ℂ}
    (hK : Integrable K volume) :
    Integrable (K ∘ heisenbergQuotientZAxisHomeomorph) heisenbergPhaseMeasure := by
  simpa only [coe_heisenbergQuotientZAxisMeasurableEquiv] using
    measurePreserving_heisenbergQuotientZAxisMeasurableEquiv.integrable_comp_of_integrable hK

/-- **Heisenberg Proposition 3 (Planar Fourier Form)**: for $\hbar \ne 0$ and any planar kernel
$K : \mathbb{R} \times \mathbb{R} \to \mathbb{C}$ whose Gaussian-weighted kernel
$K \cdot (\Phi \circ s)^{-1}$ is integrable on $\mathbb{R} \times \mathbb{R}$,
$\|\rho_\hbar(K)\| \le \sup_w \|\mathcal{F}(K \cdot (\Phi \circ s)^{-1})(w)\|$. -/
theorem norm_relativeConvL1Op_schrodingerRep_le_iSup_fourier {ħ : ℝ} (hħ : ħ ≠ 0)
    {K : ℝ × ℝ → ℂ}
    (hKΦ : Integrable (fun p : ℝ × ℝ ↦ K p * (diagonalWavelet (schrodingerRep ħ)
      (isUnitary_schrodingerRep ħ) (isStronglyContinuous_schrodingerRep ħ) gaussianWavelet
      ⟨p.1, p.2, 0⟩)⁻¹) volume) :
    let KΦ : ℝ × ℝ → ℂ := fun p ↦ K p * (diagonalWavelet (schrodingerRep ħ)
      (isUnitary_schrodingerRep ħ) (isStronglyContinuous_schrodingerRep ħ) gaussianWavelet
      ⟨p.1, p.2, 0⟩)⁻¹
    let hKmΦ := integrable_comp_heisenbergQuotientZAxisHomeomorph hKΦ
    let hKm : Integrable (K ∘ heisenbergQuotientZAxisHomeomorph) heisenbergPhaseMeasure :=
      integrable_of_integrable_mul_diagonalWavelet_comp_inv (schrodingerRep ħ)
        (isUnitary_schrodingerRep ħ) (isStronglyContinuous_schrodingerRep ħ)
        isComplementedCommutatorSection_zAxis.continuous gaussianWavelet
        (hKmΦ.congr (Filter.Eventually.of_forall fun q ↦ by
          simp only [Function.comp_apply, heisenbergZAxisSection_def]))
        (Filter.Eventually.of_forall fun _ _ ↦
          diagonalWavelet_schrodingerRep_gaussianWavelet_ne_zero ħ _)
    ‖relativeConvL1Op (schrodingerRep ħ) (isUnitary_schrodingerRep ħ)
        (isStronglyContinuous_schrodingerRep ħ) isComplementedCommutatorSection_zAxis.continuous
        isComplementedCommutatorSection_zAxis.rightInverse heisenbergPhaseMeasure
        (hKm.toL1 (K ∘ heisenbergQuotientZAxisHomeomorph))‖ ≤
      ⨆ w : WithLp 2 (ℝ × ℝ), ‖𝓕 (fun v : WithLp 2 (ℝ × ℝ) ↦ KΦ v.ofLp) w‖ := by
  intro KΦ hKmΦ hKm
  have hcomp : (fun q ↦ (K ∘ heisenbergQuotientZAxisHomeomorph) q *
      (diagonalWavelet (schrodingerRep ħ) (isUnitary_schrodingerRep ħ)
        (isStronglyContinuous_schrodingerRep ħ) gaussianWavelet (heisenbergZAxisSection q))⁻¹) =
      KΦ ∘ heisenbergQuotientZAxisHomeomorph := by
    ext q; simp only [KΦ, Function.comp_apply, heisenbergZAxisSection_def]
  have hKmΦ' : Integrable (fun q ↦ (K ∘ heisenbergQuotientZAxisHomeomorph) q *
      (diagonalWavelet (schrodingerRep ħ) (isUnitary_schrodingerRep ħ)
        (isStronglyContinuous_schrodingerRep ħ) gaussianWavelet (heisenbergZAxisSection q))⁻¹)
      heisenbergPhaseMeasure := by
    simpa only [hcomp] using hKmΦ
  have hbound := norm_relativeConvL1Op_schrodingerRep_le_parenTransform hħ hKmΦ'
  have hF := norm_parenTransformBCF_zAxis_comp_eq_iSup_fourier hħ hKΦ
  dsimp only at hF
  refine hbound.trans_eq ?_
  rw [← hF]
  congr 2
  refine Lp.ext ?_
  filter_upwards [hKmΦ'.coeFn_toL1, hKmΦ.coeFn_toL1] with q hq₁ hq₂
  rw [hq₁, hq₂]; exact congrFun hcomp q

/-- **Heisenberg Proposition 3 (Bounded-Support Form)**: if $K \in L^1(\mathbb{R}^2)$ and
$(\Phi(u, v, 0))^{-1}$ is bounded on $\mathrm{supp}(K)$, then
$\|\rho_\hbar(K)\| \le \sup_w \|\mathcal{F}(K \cdot (\Phi \circ s)^{-1})(w)\|$. -/
theorem norm_relativeConvL1Op_schrodingerRep_le_parenTransform_of_bounded_support {ħ : ℝ}
    (hħ : ħ ≠ 0) {K : ℝ × ℝ → ℂ} (hK : Integrable K volume)
    (hΦ_bdd : ∃ M : ℝ, ∀ p ∈ support K, ‖(diagonalWavelet (schrodingerRep ħ)
      (isUnitary_schrodingerRep ħ) (isStronglyContinuous_schrodingerRep ħ) gaussianWavelet
      ⟨p.1, p.2, 0⟩)⁻¹‖ ≤ M) :
    let KΦ : ℝ × ℝ → ℂ := fun p ↦ K p * (diagonalWavelet (schrodingerRep ħ)
      (isUnitary_schrodingerRep ħ) (isStronglyContinuous_schrodingerRep ħ) gaussianWavelet
      ⟨p.1, p.2, 0⟩)⁻¹
    ‖relativeConvL1Op (schrodingerRep ħ) (isUnitary_schrodingerRep ħ)
        (isStronglyContinuous_schrodingerRep ħ) isComplementedCommutatorSection_zAxis.continuous
        isComplementedCommutatorSection_zAxis.rightInverse heisenbergPhaseMeasure
        ((integrable_comp_heisenbergQuotientZAxisHomeomorph hK).toL1 _)‖ ≤
      ⨆ w : WithLp 2 (ℝ × ℝ), ‖𝓕 (fun v : WithLp 2 (ℝ × ℝ) ↦ KΦ v.ofLp) w‖ := by
  intro KΦ
  have hKm := integrable_comp_heisenbergQuotientZAxisHomeomorph hK
  have hKΦ : Integrable KΦ volume := by
    have hKΦ' := integrable_mul_diagonalWavelet_comp_inv_of_bounded_on_support (schrodingerRep ħ)
      (isUnitary_schrodingerRep ħ) (isStronglyContinuous_schrodingerRep ħ)
      isComplementedCommutatorSection_zAxis.continuous gaussianWavelet hKm ?_
    · have hcomp := measurePreserving_heisenbergQuotientZAxisMeasurableEquiv_symm
        |>.integrable_comp_of_integrable hKΦ'
      simpa only [coe_heisenbergQuotientZAxisMeasurableEquiv_symm, Function.comp_def,
        heisenbergQuotientZAxisHomeomorph.apply_symm_apply, heisenbergZAxisSection_symm_apply]
        using hcomp
    · obtain ⟨M, hM⟩ := hΦ_bdd
      refine ⟨M, fun q hq ↦ ⟨diagonalWavelet_schrodingerRep_gaussianWavelet_ne_zero ħ _, ?_⟩⟩
      rw [heisenbergZAxisSection_def]
      exact hM (heisenbergQuotientZAxisHomeomorph q) hq
  exact norm_relativeConvL1Op_schrodingerRep_le_iSup_fourier hħ hKΦ

/-- **Heisenberg Proposition 3 (Ellipsoidal Support-Ball Form)**: if $K \in L^1(\mathbb{R}^2)$ is
supported in $\{ (u, v) \mid u^2 + \hbar^2 v^2 \le R^2 \}$, then
$\|\rho_\hbar(K)\| \le \sup_w \|\mathcal{F}(K \cdot (\Phi \circ s)^{-1})(w)\|$. -/
theorem norm_relativeConvL1Op_schrodingerRep_le_parenTransform_of_support_ball {ħ R : ℝ}
    (hħ : ħ ≠ 0) {K : ℝ × ℝ → ℂ} (hK : Integrable K volume)
    (hsupp : ∀ p ∈ support K, p.1 ^ 2 + ħ ^ 2 * p.2 ^ 2 ≤ R ^ 2) :
    let KΦ : ℝ × ℝ → ℂ := fun p ↦ K p * (diagonalWavelet (schrodingerRep ħ)
      (isUnitary_schrodingerRep ħ) (isStronglyContinuous_schrodingerRep ħ) gaussianWavelet
      ⟨p.1, p.2, 0⟩)⁻¹
    ‖relativeConvL1Op (schrodingerRep ħ) (isUnitary_schrodingerRep ħ)
        (isStronglyContinuous_schrodingerRep ħ) isComplementedCommutatorSection_zAxis.continuous
        isComplementedCommutatorSection_zAxis.rightInverse heisenbergPhaseMeasure
        ((integrable_comp_heisenbergQuotientZAxisHomeomorph hK).toL1 _)‖ ≤
      ⨆ w : WithLp 2 (ℝ × ℝ), ‖𝓕 (fun v : WithLp 2 (ℝ × ℝ) ↦ KΦ v.ofLp) w‖ := by
  refine norm_relativeConvL1Op_schrodingerRep_le_parenTransform_of_bounded_support hħ hK
    ⟨Real.exp ((Real.pi / 2) * R ^ 2), fun p hp ↦ ?_⟩
  have hnorm : ‖diagonalWavelet (schrodingerRep ħ) (isUnitary_schrodingerRep ħ)
      (isStronglyContinuous_schrodingerRep ħ) gaussianWavelet ⟨p.1, p.2, 0⟩‖ =
      Real.exp (-(Real.pi / 2) * (p.1 ^ 2 + ħ ^ 2 * p.2 ^ 2)) := by
    simpa only [heisenbergZAxisSection_symm_apply,
      heisenbergQuotientZAxisHomeomorph.apply_symm_apply] using
      norm_diagonalWavelet_schrodingerRep_gaussianWavelet_section ħ
        (heisenbergQuotientZAxisHomeomorph.symm p)
  rw [norm_inv, hnorm, ← Real.exp_neg, neg_mul_eq_neg_mul, neg_neg]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hsupp p hp) (by positivity))

/-- **Explicit Gaussian-Ball Operator-Norm Bound**: when $K \in L^1(\mathbb{R}^2)$ is supported in
$\{ (u, v) \mid u^2 + \hbar^2 v^2 \le R^2 \}$,
$\|\rho_\hbar(K)\| \le \exp(\frac{\pi}{2} R^2) \|K\|_{L^1(\mathbb{R}^2)}$. -/
theorem norm_relativeConvL1Op_schrodingerRep_le_exp_mul_L1_of_support_ball {ħ R : ℝ}
    (hħ : ħ ≠ 0) {K : ℝ × ℝ → ℂ} (hK : Integrable K volume)
    (hsupp : ∀ p ∈ support K, p.1 ^ 2 + ħ ^ 2 * p.2 ^ 2 ≤ R ^ 2) :
    let hKm : Integrable (K ∘ heisenbergQuotientZAxisHomeomorph) heisenbergPhaseMeasure := by
      simpa only [coe_heisenbergQuotientZAxisMeasurableEquiv] using
        measurePreserving_heisenbergQuotientZAxisMeasurableEquiv.integrable_comp_of_integrable hK
    ‖relativeConvL1Op (schrodingerRep ħ) (isUnitary_schrodingerRep ħ)
        (isStronglyContinuous_schrodingerRep ħ) isComplementedCommutatorSection_zAxis.continuous
        isComplementedCommutatorSection_zAxis.rightInverse heisenbergPhaseMeasure
        (hKm.toL1 (K ∘ heisenbergQuotientZAxisHomeomorph))‖ ≤
      Real.exp ((Real.pi / 2) * R ^ 2) * ∫ p : ℝ × ℝ, ‖K p‖ := by
  intro hKm
  refine (norm_relativeConvL1Op_schrodingerRep_le_parenTransform_of_support_ball hħ hK hsupp).trans
    (ciSup_le fun w ↦ ?_)
  have hemb : MeasurableEmbedding (WithLp.ofLp : WithLp 2 (ℝ × ℝ) → ℝ × ℝ) :=
    (MeasurableEquiv.toLp 2 (ℝ × ℝ)).symm.measurableEmbedding
  rw [Real.fourier_eq']
  refine (norm_integral_le_integral_norm _).trans ?_
  have hnorm_eq : ∫ v : WithLp 2 (ℝ × ℝ), ‖Complex.exp (↑(-2 * Real.pi * inner ℝ v w) *
        Complex.I) • (K v.ofLp * (diagonalWavelet (schrodingerRep ħ) (isUnitary_schrodingerRep ħ)
        (isStronglyContinuous_schrodingerRep ħ) gaussianWavelet ⟨v.ofLp.1, v.ofLp.2, 0⟩)⁻¹)‖ =
      ∫ p : ℝ × ℝ, ‖K p * (diagonalWavelet (schrodingerRep ħ) (isUnitary_schrodingerRep ħ)
        (isStronglyContinuous_schrodingerRep ħ) gaussianWavelet ⟨p.1, p.2, 0⟩)⁻¹‖ := by
    rw [← (WithLp.volume_preserving_ofLp ℝ ℝ).integral_comp hemb
      (fun p : ℝ × ℝ ↦ ‖K p * (diagonalWavelet (schrodingerRep ħ) (isUnitary_schrodingerRep ħ)
        (isStronglyContinuous_schrodingerRep ħ) gaussianWavelet ⟨p.1, p.2, 0⟩)⁻¹‖)]
    congr 1 with v
    rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [hnorm_eq, ← integral_const_mul]
  refine integral_mono ?_ (hK.norm.const_mul _) fun p ↦ ?_
  · refine (hK.norm.const_mul (Real.exp ((Real.pi / 2) * R ^ 2))).mono' ?_
      (.of_forall fun p ↦ ?_)
    · refine AEStronglyMeasurable.norm (hK.aestronglyMeasurable.mul ?_)
      have hcontΦ : Continuous fun p : ℝ × ℝ ↦
          diagonalWavelet (schrodingerRep ħ) (isUnitary_schrodingerRep ħ)
            (isStronglyContinuous_schrodingerRep ħ) gaussianWavelet ⟨p.1, p.2, 0⟩ :=
        (diagonalWavelet _ _ _ _).continuous.comp
          (continuous_iff.mpr ⟨continuous_fst, continuous_snd, continuous_const⟩)
      exact hcontΦ.measurable.inv.aestronglyMeasurable
    · rw [norm_norm]
      by_cases hp : K p = 0
      · simp only [hp, zero_mul, norm_zero]
        positivity
      · have hnorm : ‖diagonalWavelet (schrodingerRep ħ) (isUnitary_schrodingerRep ħ)
            (isStronglyContinuous_schrodingerRep ħ) gaussianWavelet ⟨p.1, p.2, 0⟩‖ =
            Real.exp (-(Real.pi / 2) * (p.1 ^ 2 + ħ ^ 2 * p.2 ^ 2)) := by
          simpa only [heisenbergZAxisSection_symm_apply,
            heisenbergQuotientZAxisHomeomorph.apply_symm_apply] using
            norm_diagonalWavelet_schrodingerRep_gaussianWavelet_section ħ
              (heisenbergQuotientZAxisHomeomorph.symm p)
        rw [norm_mul, norm_inv, hnorm, ← Real.exp_neg, neg_mul_eq_neg_mul, neg_neg, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hsupp p hp) (by positivity)))
          (norm_nonneg _)
  · by_cases hp : K p = 0
    · simp only [hp, zero_mul, norm_zero, mul_zero, le_rfl]
    · have hnorm : ‖diagonalWavelet (schrodingerRep ħ) (isUnitary_schrodingerRep ħ)
          (isStronglyContinuous_schrodingerRep ħ) gaussianWavelet ⟨p.1, p.2, 0⟩‖ =
          Real.exp (-(Real.pi / 2) * (p.1 ^ 2 + ħ ^ 2 * p.2 ^ 2)) := by
        simpa only [heisenbergZAxisSection_symm_apply,
          heisenbergQuotientZAxisHomeomorph.apply_symm_apply] using
          norm_diagonalWavelet_schrodingerRep_gaussianWavelet_section ħ
            (heisenbergQuotientZAxisHomeomorph.symm p)
      rw [norm_mul, norm_inv, hnorm, ← Real.exp_neg, neg_mul_eq_neg_mul, neg_neg, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hsupp p hp) (by positivity)))
        (norm_nonneg _)

/-- **PDO $L^2$-Boundedness via Proposition 3**: combining the direct PDO realization
`relativeConvL1Op_schrodingerRep_apply_schwartz_ae` with
`norm_relativeConvL1Op_schrodingerRep_le_iSup_fourier` bounds the $L^2(\mathbb{R})$ eLpNorm of
`TauCeti.quantizeSchwartzValue` of the Fourier-transformed symbol on any Schwartz function
$u \in \mathcal{S}(\mathbb{R}, \mathbb{C})$. -/
theorem eLpNorm_quantizeSchwartzValue_le_iSup_fourier {ħ : ℝ} (hħ : ħ ≠ 0)
    {K : ℝ × ℝ → ℂ}
    (hKΦ : Integrable (fun p : ℝ × ℝ ↦ K p * (diagonalWavelet (schrodingerRep ħ)
      (isUnitary_schrodingerRep ħ) (isStronglyContinuous_schrodingerRep ħ) gaussianWavelet
      ⟨p.1, p.2, 0⟩)⁻¹) volume) (u : 𝓢(ℝ, ℂ)) :
    eLpNorm (TauCeti.quantizeSchwartzValue
        (fun p : ℝ × ℝ ↦
          𝓕 (fun w : WithLp 2 (ℝ × ℝ) ↦ K w.ofLp)
            (WithLp.toLp 2 (p.2 / (2 * Real.pi), -ħ * p.1)) •
            ContinuousLinearMap.id ℂ ℂ) u) 2 volume ≤
      ENNReal.ofReal ((⨆ w : WithLp 2 (ℝ × ℝ), ‖𝓕 (fun v : WithLp 2 (ℝ × ℝ) ↦
          K v.ofLp * (diagonalWavelet (schrodingerRep ħ) (isUnitary_schrodingerRep ħ)
            (isStronglyContinuous_schrodingerRep ħ) gaussianWavelet
            ⟨v.ofLp.1, v.ofLp.2, 0⟩)⁻¹) w‖) * ‖u.toLp 2 volume‖) := by
  let KΦ : ℝ × ℝ → ℂ := fun p ↦ K p * (diagonalWavelet (schrodingerRep ħ)
    (isUnitary_schrodingerRep ħ) (isStronglyContinuous_schrodingerRep ħ) gaussianWavelet
    ⟨p.1, p.2, 0⟩)⁻¹
  let hKmΦ : Integrable (KΦ ∘ heisenbergQuotientZAxisHomeomorph) heisenbergPhaseMeasure := by
    simpa only [coe_heisenbergQuotientZAxisMeasurableEquiv] using
      measurePreserving_heisenbergQuotientZAxisMeasurableEquiv.integrable_comp_of_integrable hKΦ
  let hKm : Integrable (K ∘ heisenbergQuotientZAxisHomeomorph) heisenbergPhaseMeasure :=
    integrable_of_integrable_mul_diagonalWavelet_comp_inv (schrodingerRep ħ)
      (isUnitary_schrodingerRep ħ) (isStronglyContinuous_schrodingerRep ħ)
      isComplementedCommutatorSection_zAxis.continuous gaussianWavelet
      (hKmΦ.congr (Filter.Eventually.of_forall fun q ↦ by
        simp only [KΦ, Function.comp_apply, heisenbergZAxisSection_def]))
      (Filter.Eventually.of_forall fun _ _ ↦
        diagonalWavelet_schrodingerRep_gaussianWavelet_ne_zero ħ _)
  have hK : Integrable K volume := by
    have hcomp := measurePreserving_heisenbergQuotientZAxisMeasurableEquiv_symm
      |>.integrable_comp_of_integrable hKm
    simpa only [coe_heisenbergQuotientZAxisMeasurableEquiv_symm, Function.comp_def,
      heisenbergQuotientZAxisHomeomorph.apply_symm_apply] using hcomp
  let T := relativeConvL1Op (schrodingerRep ħ) (isUnitary_schrodingerRep ħ)
    (isStronglyContinuous_schrodingerRep ħ) isComplementedCommutatorSection_zAxis.continuous
    isComplementedCommutatorSection_zAxis.rightInverse heisenbergPhaseMeasure
    (hKm.toL1 (K ∘ heisenbergQuotientZAxisHomeomorph))
  rw [← eLpNorm_congr_ae (relativeConvL1Op_schrodingerRep_apply_schwartz_ae ħ hK u)]
  have heLp_eq : eLpNorm ((T (u.toLp 2 volume) : ℝ → ℂ)) 2 volume =
      ENNReal.ofReal ‖T (u.toLp 2 volume)‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp (T (u.toLp 2 volume))).eLpNorm_lt_top.ne]
  rw [heLp_eq]
  exact ENNReal.ofReal_le_ofReal ((T.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (norm_relativeConvL1Op_schrodingerRep_le_iSup_fourier hħ hKΦ)
      (norm_nonneg _)))

end HeisenbergProp3

end Papers.arxiv_1307_3882

