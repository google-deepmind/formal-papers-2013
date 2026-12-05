module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kisil, "Boundedness of Relative
Convolutions on Nilpotent Lie Groups", arXiv:1307.3882 (v1), https://arxiv.org/abs/1307.3882
(Zb. Pr. Inst. Mat. NAN Ukr., 10(2013), N 4-5, pp. 185-189). Original paper copyright (c) 2013
V.V. Kisil, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_1307_3882.HeisenbergIsotropic
public import Papers.arxiv_1307_3882.ModWaveletTransform
public import TauCeti.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Schrödinger Representations, Moyal Square-Integrability, and Stone–von Neumann Irreducibility

Constructs `schrodingerRep ħ` of `TauCeti.HeisenbergGroup ℝ` on $L^2(\mathbb{R})$ by Kirillov
induction from `heisenbergPolarizingSubgroup`, proving unitarity, strong continuity, central scalar
action, Moyal square-integrability modulo `zAxis`, Stone–von Neumann irreducibility for
$\hbar \ne 0$, Gaussian diagonal wavelets, and the Heisenberg counterexamples from V. V. Kisil
(`arXiv:1307.3882v1`) under standard Lean axioms (`schrodingerRep`, `gaussianWavelet`,
`isModSquareIntegrable_schrodingerRep`, `not_bounded_inv_diagonalWavelet_schrodingerRep`,
`not_waveletTransformBCF_polarizing_equivariant`, `isIrreducibleUnitary_schrodingerRep`).

## Source correspondence & formalization notes
* Sections 1 & 3, Proposition 3 (Eq. (12), `nilpotent-boundedness-howe.tex` lines 364–397):
  `schrodingerRep`, `coeFn_schrodingerRep`, `schrodingerRep_zAxis`, `gaussianWavelet`,
  `isModSquareIntegrable_schrodingerRep`, `isIrreducibleUnitary_schrodingerRep`.
* Section 3, Lemma 1 & Proposition 3 (`arXiv:1307.3882v1`):
  `not_bounded_inv_diagonalWavelet_schrodingerRep`,
  `not_waveletTransformBCF_polarizing_equivariant`
  (see `Papers/arxiv-1307.3882/README.md`, `## Formalization Notes`). -/

public section

namespace Papers.arxiv_1307_3882

open ContRepresentation Filter FourierTransform Function MeasureTheory Set TauCeti
  TauCeti.HeisenbergGroup Topology
open scoped BoundedContinuousFunction ComplexConjugate ENNReal FourierTransform InnerProductSpace
  NNReal Real

/-! ### Polarizing $L^2$ equivalence and infinite-dimensional Schrödinger representation -/

/-- Linear isometric equivalence
$L^2(H(\mathbb{R}) / P, \nu_P) \simeq_{\mathbb{C}} L^2(\mathbb{R})$ induced by
`heisenbergQuotientPolarizingMeasurableEquiv`. -/
noncomputable def heisenbergPolarizingLpEquiv :
    Lp ℂ 2 heisenbergPolarizingMeasure ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  { Lp.compMeasurePreservingₗ ℂ heisenbergQuotientPolarizingMeasurableEquiv.symm
      measurePreserving_heisenbergQuotientPolarizingMeasurableEquiv_symm with
    invFun := Lp.compMeasurePreserving heisenbergQuotientPolarizingMeasurableEquiv
      measurePreserving_heisenbergQuotientPolarizingMeasurableEquiv
    left_inv η := by
      change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ η) = η
      rw [← Lp.compMeasurePreserving_comp_apply]
      have hid : (heisenbergQuotientPolarizingMeasurableEquiv.symm : ℝ → _) ∘
          heisenbergQuotientPolarizingMeasurableEquiv = id :=
        funext heisenbergQuotientPolarizingMeasurableEquiv.symm_apply_apply
      simp_rw [hid]; exact Lp.compMeasurePreserving_id_apply η
    right_inv ξ := by
      change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ ξ) = ξ
      rw [← Lp.compMeasurePreserving_comp_apply]
      have hid : (heisenbergQuotientPolarizingMeasurableEquiv : _ → ℝ) ∘
          heisenbergQuotientPolarizingMeasurableEquiv.symm = id :=
        funext heisenbergQuotientPolarizingMeasurableEquiv.apply_symm_apply
      simp_rw [hid]; exact Lp.compMeasurePreserving_id_apply ξ
    norm_map' η := Lp.norm_compMeasurePreserving η _ }
/-- Almost-everywhere evaluation of `heisenbergPolarizingLpEquiv`. -/
theorem coeFn_heisenbergPolarizingLpEquiv (η : Lp ℂ 2 heisenbergPolarizingMeasure) :
    (heisenbergPolarizingLpEquiv η : ℝ → ℂ) =ᵐ[volume]
      η ∘ heisenbergQuotientPolarizingHomeomorph.symm :=
  (Lp.coeFn_compMeasurePreserving η
    measurePreserving_heisenbergQuotientPolarizingMeasurableEquiv_symm).trans
    (Filter.Eventually.of_forall fun _ ↦ by
      rw [Function.comp_apply, coe_heisenbergQuotientPolarizingMeasurableEquiv_symm]; rfl)
/-- Almost-everywhere evaluation of `heisenbergPolarizingLpEquiv.symm`. -/
theorem coeFn_heisenbergPolarizingLpEquiv_symm (ξ : Lp ℂ 2 (volume : Measure ℝ)) :
    (heisenbergPolarizingLpEquiv.symm ξ :
      HeisenbergGroup ℝ ⧸ heisenbergPolarizingSubgroup → ℂ) =ᵐ[heisenbergPolarizingMeasure]
      ξ ∘ heisenbergQuotientPolarizingHomeomorph :=
  (Lp.coeFn_compMeasurePreserving ξ
    measurePreserving_heisenbergQuotientPolarizingMeasurableEquiv).trans
    (Filter.Eventually.of_forall fun _ ↦ by
      rw [Function.comp_apply, coe_heisenbergQuotientPolarizingMeasurableEquiv]; rfl)

/-- The **infinite-dimensional Schrödinger representation** $\rho_\hbar$ of `HeisenbergGroup ℝ` on
$L^2(\mathbb{R})$, conjugated from `kirillovInducedRep` on `heisenbergPolarizingSubgroup`. -/
noncomputable def schrodingerRep (ħ : ℝ) :
    ContRepresentation ℂ (HeisenbergGroup ℝ) (Lp ℂ 2 (volume : Measure ℝ)) :=
  ContRepresentation.ofMonoidHom
    { toFun := fun g ↦
        heisenbergPolarizingLpEquiv.toContinuousLinearEquiv.toContinuousLinearMap ∘L
          kirillovInducedRep isComplementedCommutatorSection_polarizing.continuous
            isComplementedCommutatorSection_polarizing.rightInverse
            (isUnitaryChar_heisenbergPolarizingChar ħ) heisenbergPolarizingMeasure g ∘L
          heisenbergPolarizingLpEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap
      map_one' := ContinuousLinearMap.ext fun _ ↦ by simp [ContinuousLinearMap.comp_apply]
      map_mul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
        simp [ContinuousLinearMap.comp_apply] }
/-- Pointwise operator unfolding of `schrodingerRep`. -/
theorem schrodingerRep_def (ħ : ℝ) (g : HeisenbergGroup ℝ) (ξ : Lp ℂ 2 (volume : Measure ℝ)) :
    schrodingerRep ħ g ξ = heisenbergPolarizingLpEquiv
      (kirillovInducedRep isComplementedCommutatorSection_polarizing.continuous
        isComplementedCommutatorSection_polarizing.rightInverse
        (isUnitaryChar_heisenbergPolarizingChar ħ) heisenbergPolarizingMeasure g
        (heisenbergPolarizingLpEquiv.symm ξ)) := by rfl
/-- `heisenbergPolarizingLpEquiv` intertwines `kirillovInducedRep` with `schrodingerRep ħ`. -/
theorem schrodingerRep_intertwine_kirillovInduced (ħ : ℝ) (g : HeisenbergGroup ℝ)
    (η : Lp ℂ 2 heisenbergPolarizingMeasure) :
    heisenbergPolarizingLpEquiv
      (kirillovInducedRep isComplementedCommutatorSection_polarizing.continuous
        isComplementedCommutatorSection_polarizing.rightInverse
        (isUnitaryChar_heisenbergPolarizingChar ħ) heisenbergPolarizingMeasure g η) =
      schrodingerRep ħ g (heisenbergPolarizingLpEquiv η) := by
  rw [schrodingerRep_def, LinearIsometryEquiv.symm_apply_apply]
/-- Unitary equivalence between `schrodingerRep ħ` and `kirillovInducedRep` on
$H(\mathbb{R})/P$. -/
theorem isUnitarilyEquiv_schrodingerRep_kirillovInduced (ħ : ℝ) :
    (schrodingerRep ħ).IsUnitarilyEquiv
      (kirillovInducedRep isComplementedCommutatorSection_polarizing.continuous
        isComplementedCommutatorSection_polarizing.rightInverse
        (isUnitaryChar_heisenbergPolarizingChar ħ) heisenbergPolarizingMeasure) :=
  (isUnitarilyEquiv_iff _ _).mpr ⟨heisenbergPolarizingLpEquiv.symm, fun g ξ ↦ by
    rw [schrodingerRep_def, LinearIsometryEquiv.symm_apply_apply]⟩
/-- The Schrödinger representation `schrodingerRep ħ` is unitary on $L^2(\mathbb{R})$. -/
theorem isUnitary_schrodingerRep (ħ : ℝ) : (schrodingerRep ħ).IsUnitary :=
  (isUnitary_iff_norm_map _).mpr fun g ξ ↦ by
    rw [schrodingerRep_def, LinearIsometryEquiv.norm_map,
      (isUnitary_kirillovInducedRep isComplementedCommutatorSection_polarizing.continuous
        isComplementedCommutatorSection_polarizing.rightInverse
        (isUnitaryChar_heisenbergPolarizingChar ħ) heisenbergPolarizingMeasure).norm_map,
      LinearIsometryEquiv.norm_map]
/-- The Schrödinger representation `schrodingerRep ħ` is strongly continuous on
$L^2(\mathbb{R})$. -/
theorem isStronglyContinuous_schrodingerRep (ħ : ℝ) :
    (schrodingerRep ħ).IsStronglyContinuous := fun ξ ↦
  heisenbergPolarizingLpEquiv.continuous.comp (isStronglyContinuous_kirillovInducedRep
    isComplementedCommutatorSection_polarizing.continuous
    isComplementedCommutatorSection_polarizing.rightInverse
    (isUnitaryChar_heisenbergPolarizingChar ħ) heisenbergPolarizingMeasure
    (heisenbergPolarizingLpEquiv.symm ξ))

private theorem smul_inv_heisenbergQuotientPolarizingHomeomorph_symm
    (g : HeisenbergGroup ℝ) (q : ℝ) :
    g⁻¹ • heisenbergQuotientPolarizingHomeomorph.symm q =
      heisenbergQuotientPolarizingHomeomorph.symm (q - g.x) := by
  simp only [heisenbergQuotientPolarizingHomeomorph_symm_apply]
  exact QuotientGroup.eq.mpr (mem_heisenbergPolarizingSubgroup_iff.mpr (by simp))

private theorem coe_mackeyCocycle_polarizing_symm (g : HeisenbergGroup ℝ) (q : ℝ) :
    (mackeyCocycle isComplementedCommutatorSection_polarizing.rightInverse g
      (heisenbergQuotientPolarizingHomeomorph.symm q) : HeisenbergGroup ℝ) =
      ⟨0, -g.y, -(g.z - q * g.y)⟩ := by
  rw [coe_mackeyCocycle, smul_inv_heisenbergQuotientPolarizingHomeomorph_symm,
    heisenbergPolarizingSection_symm_apply, heisenbergPolarizingSection_symm_apply]
  ext <;> simp; ring

/-- Explicit almost-everywhere action of `schrodingerRep ħ` on $L^2(\mathbb{R})$:
$(\rho_\hbar(g)\xi)(q) = \exp(-2\pi i \hbar (g_z - q g_y))\, \xi(q - g_x)$. -/
theorem coeFn_schrodingerRep (ħ : ℝ) (g : HeisenbergGroup ℝ) (ξ : Lp ℂ 2 (volume : Measure ℝ)) :
    (schrodingerRep ħ g ξ : ℝ → ℂ) =ᵐ[volume]
      fun q ↦ Complex.exp (-2 * Real.pi * Complex.I * ħ * (g.z - q * g.y)) * ξ (q - g.x) := by
  let η := heisenbergPolarizingLpEquiv.symm ξ
  let κ := kirillovInducedRep isComplementedCommutatorSection_polarizing.continuous
    isComplementedCommutatorSection_polarizing.rightInverse
    (isUnitaryChar_heisenbergPolarizingChar ħ) heisenbergPolarizingMeasure g η
  have hmp := measurePreserving_heisenbergQuotientPolarizingMeasurableEquiv_symm
  filter_upwards [coeFn_heisenbergPolarizingLpEquiv κ,
    hmp.quasiMeasurePreserving.ae (coeFn_kirillovInducedRep
      isComplementedCommutatorSection_polarizing.continuous
      isComplementedCommutatorSection_polarizing.rightInverse
      (isUnitaryChar_heisenbergPolarizingChar ħ) heisenbergPolarizingMeasure g η),
    hmp.quasiMeasurePreserving.ae
      ((measurePreserving_smul g⁻¹ heisenbergPolarizingMeasure).quasiMeasurePreserving.ae
        (coeFn_heisenbergPolarizingLpEquiv_symm ξ))] with q hq₁ hq₂ hq₃
  rw [schrodingerRep_def, hq₁, Function.comp_apply]
  rw [coe_heisenbergQuotientPolarizingMeasurableEquiv_symm] at hq₂ hq₃
  rw [hq₂, hq₃, Function.comp_apply, smul_inv_heisenbergQuotientPolarizingHomeomorph_symm,
    heisenbergQuotientPolarizingHomeomorph.apply_symm_apply, heisenbergPolarizingChar_apply,
    coe_mackeyCocycle_polarizing_symm]; congr 2; push_cast; ring

/-- On `zAxis`, `schrodingerRep ħ` acts by `star (heisenbergCentralChar ħ z)`. -/
theorem schrodingerRep_zAxis (ħ : ℝ) (z : (zAxis : Subgroup (HeisenbergGroup ℝ))) :
    schrodingerRep ħ z =
      star (heisenbergCentralChar ħ z) • ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  ContinuousLinearMap.ext fun ξ ↦ by
    rw [schrodingerRep_def, _root_.smul_apply, ContinuousLinearMap.id_apply,
      kirillovInducedRep_of_mem_center isComplementedCommutatorSection_polarizing.continuous
        isComplementedCommutatorSection_polarizing.rightInverse
        (isUnitaryChar_heisenbergPolarizingChar ħ) heisenbergPolarizingMeasure
        (zAxis_le_center z.2) (zAxis_le_heisenbergPolarizingSubgroup z.2),
      _root_.smul_apply, ContinuousLinearMap.id_apply, map_smul,
      LinearIsometryEquiv.apply_symm_apply, heisenbergPolarizingChar_apply,
      heisenbergCentralChar_apply]

/-! ### Failure of wavelet right-equivariance on `heisenbergPolarizingSubgroup` -/

/-- For $\hbar \ne 0$ and any nonzero $\phi \in L^2(\mathbb{R})$, $W_\phi \phi$ for
`schrodingerRep ħ` is not right-equivariant under `heisenbergPolarizingChar ħ` on $P$. -/
theorem not_waveletTransformBCF_polarizing_equivariant {ħ : ℝ} (hħ : ħ ≠ 0)
    {φ : Lp ℂ 2 (volume : Measure ℝ)} (hφ : φ ≠ 0) :
    ¬ ∀ (g : HeisenbergGroup ℝ) (p : heisenbergPolarizingSubgroup),
      waveletTransformBCF (schrodingerRep ħ) (isUnitary_schrodingerRep ħ)
        (isStronglyContinuous_schrodingerRep ħ) φ φ (g * p) =
      heisenbergPolarizingChar ħ p * waveletTransformBCF (schrodingerRep ħ)
        (isUnitary_schrodingerRep ħ) (isStronglyContinuous_schrodingerRep ħ) φ φ g := by
  intro heq
  have hfix (y : ℝ) : schrodingerRep ħ ⟨0, y, 0⟩ φ = φ := by
    have hp := heq 1 ⟨⟨0, y, 0⟩, mem_heisenbergPolarizingSubgroup_iff.mpr rfl⟩
    simp only [waveletTransformBCF_apply, one_mul, map_one, one_apply_eq_self,
      heisenbergPolarizingChar_apply] at hp
    have hinner : ⟪schrodingerRep ħ ⟨0, y, 0⟩ φ, φ⟫_ℂ = ⟪φ, φ⟫_ℂ := by simpa using hp
    have hsq : ‖schrodingerRep ħ ⟨0, y, 0⟩ φ - φ‖ ^ 2 = 0 := by
      rw [@norm_sub_sq ℂ, (isUnitary_schrodingerRep ħ).norm_map, hinner,
        inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, RCLike.re_eq_complex_re,
        ← Complex.ofReal_pow, Complex.ofReal_re]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  have hae_k : ∀ᵐ q : ℝ ∂volume, ∀ k : ℕ,
      Complex.exp (↑(2 * Real.pi * (q / (2 : ℝ) ^ (k + 1))) * Complex.I) * φ q = φ q := by
    rw [ae_all_iff]; intro k
    filter_upwards [coeFn_schrodingerRep ħ ⟨0, ((2 : ℝ) ^ (k + 1) * ħ)⁻¹, 0⟩ φ] with q hq
    rw [show (schrodingerRep ħ ⟨0, ((2 : ℝ) ^ (k + 1) * ħ)⁻¹, 0⟩ φ : ℝ → ℂ) q = φ q by
      rw [hfix], sub_zero] at hq
    refine Eq.trans ?_ hq.symm; congr 2; push_cast; field_simp [hħ]; ring
  refine hφ (Lp.ext_iff.mpr ?_)
  filter_upwards [hae_k, (by rw [ae_iff]; simp : ∀ᵐ q : ℝ ∂volume, q ≠ 0),
    Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with q hq hq0 hz0
  rw [hz0, Pi.zero_apply]; by_contra hφq
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt |q| one_lt_two
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp
    (mul_right_cancel₀ hφq (by rw [one_mul]; exact hq k))
  have hqn : q / (2 : ℝ) ^ (k + 1) = n := by
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    apply Complex.ofReal_injective; apply mul_right_cancel₀ Complex.I_ne_zero
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat] at hn ⊢
    rw [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_mul, Complex.ofReal_ofNat]
    linear_combination hn
  have habs : |(n : ℝ)| < 1 := by
    rw [← hqn, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (k + 1))]
    exact (div_lt_one (by positivity)).mpr (hk.trans (by norm_num [pow_succ]))
  have hn0 : n = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast habs)
  exact hq0 ((div_eq_zero_iff.mp (by rw [hqn, hn0, Int.cast_zero])).resolve_right (by positivity))

/-! ### Unit Gaussian wavelet and closed-form nonvanishing diagonal wavelet -/

/-- The normalized Gaussian function $\phi_0(q) = 2^{1/4} e^{-\pi q^2}$ on $\mathbb{R}$. -/
noncomputable def gaussianWaveletFn (q : ℝ) : ℂ :=
  (((2 : ℝ) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) * Complex.exp (-Real.pi * (q : ℂ) ^ 2)
/-- Pointwise unfolding of `gaussianWaveletFn`. -/
@[simp, grind =] theorem gaussianWaveletFn_apply (q : ℝ) :
    gaussianWaveletFn q =
      (((2 : ℝ) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) * Complex.exp (-Real.pi * (q : ℂ) ^ 2) := by rfl
/-- Real-valued representation of `gaussianWaveletFn`. -/
theorem gaussianWaveletFn_eq_ofReal (q : ℝ) :
    gaussianWaveletFn q = (((2 : ℝ) ^ ((1 : ℝ) / 4) * Real.exp (-Real.pi * q ^ 2) : ℝ) : ℂ) := by
  rw [gaussianWaveletFn_apply, Complex.ofReal_mul, Complex.ofReal_exp]; push_cast; rfl
/-- `gaussianWaveletFn` is invariant under complex conjugation. -/
theorem conj_gaussianWaveletFn (q : ℝ) :
    starRingEnd ℂ (gaussianWaveletFn q) = gaussianWaveletFn q := by
  rw [gaussianWaveletFn_eq_ofReal, Complex.conj_ofReal]
/-- Continuity of `gaussianWaveletFn` on $\mathbb{R}$. -/
@[continuity, fun_prop] theorem continuous_gaussianWaveletFn : Continuous gaussianWaveletFn :=
  (Complex.continuous_ofReal.comp
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))))
    ).congr fun q ↦ (gaussianWaveletFn_eq_ofReal q).symm
/-- `gaussianWaveletFn` is nonzero at every $q \in \mathbb{R}$. -/
theorem gaussianWaveletFn_ne_zero (q : ℝ) : gaussianWaveletFn q ≠ 0 :=
  (gaussianWaveletFn_eq_ofReal q).symm ▸ Complex.ofReal_ne_zero.mpr
    (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.exp_pos _)).ne'
/-- Uniform supremum bound $\|\phi_0(q)\| \le 2^{1/4}$ on $\mathbb{R}$. -/
theorem norm_gaussianWaveletFn_le (q : ℝ) : ‖gaussianWaveletFn q‖ ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) := by
  have hpos : 0 < (2 : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos zero_lt_two _
  rw [gaussianWaveletFn_eq_ofReal, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg hpos.le (Real.exp_pos _).le)]
  exact mul_le_of_le_one_right hpos.le
    (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg q]))

private theorem sq_rpow_two_quarter : ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt 2 := by
  rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul zero_le_two,
    show ((1 : ℝ) / 4) * 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
private theorem norm_sq_gaussianWaveletFn (q : ℝ) :
    ‖gaussianWaveletFn q‖ ^ 2 = Real.sqrt 2 * Real.exp (-(2 * Real.pi) * q ^ 2) := by
  have hpos : 0 ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) * Real.exp (-Real.pi * q ^ 2) :=
    mul_nonneg (Real.rpow_pos_of_pos zero_lt_two _).le (Real.exp_pos _).le
  rw [gaussianWaveletFn_eq_ofReal, Complex.norm_real, Real.norm_of_nonneg hpos, mul_pow,
    sq_rpow_two_quarter, ← Real.exp_nat_mul]; congr 2; push_cast; ring
private theorem integral_norm_sq_gaussianWaveletFn : ∫ q : ℝ, ‖gaussianWaveletFn q‖ ^ 2 = 1 := by
  simp_rw [norm_sq_gaussianWaveletFn]
  rw [integral_const_mul, integral_gaussian (2 * Real.pi),
    show Real.pi / (2 * Real.pi) = (2 : ℝ)⁻¹ by field_simp [Real.pi_ne_zero],
    Real.sqrt_inv, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr zero_lt_two)]

/-- Square-integrability of `gaussianWaveletFn` on $\mathbb{R}$. -/
theorem memLp_gaussianWaveletFn : MemLp gaussianWaveletFn 2 (volume : Measure ℝ) := by
  rw [memLp_two_iff_integrable_sq_norm continuous_gaussianWaveletFn.aestronglyMeasurable]
  simp_rw [norm_sq_gaussianWaveletFn]
  exact (integrable_exp_neg_mul_sq (by positivity : 0 < 2 * Real.pi)).const_mul _
/-- The **unit Gaussian mother wavelet** $\phi_0 \in L^2(\mathbb{R})$. -/
noncomputable def gaussianWavelet : Lp ℂ 2 (volume : Measure ℝ) :=
  memLp_gaussianWaveletFn.toLp gaussianWaveletFn
/-- Definitional unfolding of `gaussianWavelet`. -/
theorem gaussianWavelet_def :
    gaussianWavelet = memLp_gaussianWaveletFn.toLp gaussianWaveletFn := by rfl
/-- Almost-everywhere evaluation of `gaussianWavelet`. -/
theorem coeFn_gaussianWavelet :
    (gaussianWavelet : ℝ → ℂ) =ᵐ[volume] gaussianWaveletFn := memLp_gaussianWaveletFn.coeFn_toLp
/-- The Gaussian wavelet has unit $L^2(\mathbb{R})$ norm: $\|\phi_0\|_2 = 1$. -/
@[simp] theorem norm_gaussianWavelet : ‖gaussianWavelet‖ = 1 := by
  have hinner : ⟪gaussianWavelet, gaussianWavelet⟫_ℂ = 1 := by
    rw [L2.inner_def]
    have hae : (fun q : ℝ ↦
        ⟪(gaussianWavelet : ℝ → ℂ) q, (gaussianWavelet : ℝ → ℂ) q⟫_ℂ) =ᵐ[volume]
        fun q : ℝ ↦ ((‖gaussianWaveletFn q‖ ^ 2 : ℝ) : ℂ) := by
      filter_upwards [coeFn_gaussianWavelet] with q hq
      rw [hq, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
    rw [integral_congr_ae hae, integral_complex_ofReal, integral_norm_sq_gaussianWaveletFn,
      Complex.ofReal_one]
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_one] at hinner
  have hsq : ‖gaussianWavelet‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using hinner)
  nlinarith [norm_nonneg gaussianWavelet]
/-- `gaussianWavelet` is nonzero in $L^2(\mathbb{R})$. -/
theorem gaussianWavelet_ne_zero : gaussianWavelet ≠ 0 := fun h0 ↦ by
  have h := norm_gaussianWavelet; rw [h0, norm_zero] at h; exact zero_ne_one h

/-- Closed-form Gaussian diagonal wavelet along `heisenbergZAxisSection`: for
$(u, v) = \mathrm{heisenbergQuotientZAxisHomeomorph}(q)$,
$\Phi(s(q)) = \exp\bigl(-\frac{\pi}{2}(u^2 + \hbar^2 v^2) - \pi i \hbar u v\bigr)$. -/
theorem diagonalWavelet_schrodingerRep_gaussianWavelet_section (ħ : ℝ)
    (q : HeisenbergGroup ℝ ⧸ (zAxis : Subgroup (HeisenbergGroup ℝ))) :
    diagonalWavelet (schrodingerRep ħ) (isUnitary_schrodingerRep ħ)
      (isStronglyContinuous_schrodingerRep ħ) gaussianWavelet (heisenbergZAxisSection q) =
      Complex.exp (-(Real.pi / 2) *
        (((heisenbergQuotientZAxisHomeomorph q).1 : ℂ) ^ 2 +
          (ħ : ℂ) ^ 2 * ((heisenbergQuotientZAxisHomeomorph q).2 : ℂ) ^ 2) -
        Real.pi * Complex.I * ħ * (heisenbergQuotientZAxisHomeomorph q).1 *
          (heisenbergQuotientZAxisHomeomorph q).2) := by
  let u := (heisenbergQuotientZAxisHomeomorph q).1
  let v := (heisenbergQuotientZAxisHomeomorph q).2
  rw [diagonalWavelet_apply, heisenbergZAxisSection_def]
  change ⟪schrodingerRep ħ ⟨u, v, 0⟩ gaussianWavelet, gaussianWavelet⟫_ℂ = _; rw [L2.inner_def]
  have hae : (fun x : ℝ ↦ ⟪(schrodingerRep ħ ⟨u, v, 0⟩ gaussianWavelet : ℝ → ℂ) x,
      (gaussianWavelet : ℝ → ℂ) x⟫_ℂ) =ᵐ[volume] fun x : ℝ ↦ ((Real.sqrt 2 : ℝ) : ℂ) *
        Complex.exp ((-2 * Real.pi : ℂ) * (x : ℂ) ^ 2 +
          (2 * Real.pi * u - 2 * Real.pi * Complex.I * ħ * v) * (x : ℂ) +
          (-Real.pi * (u : ℂ) ^ 2)) := by
    filter_upwards [coeFn_schrodingerRep ħ ⟨u, v, 0⟩ gaussianWavelet,
      (measurePreserving_sub_right volume u).quasiMeasurePreserving.ae coeFn_gaussianWavelet,
      coeFn_gaussianWavelet] with x h₁ h₂ h₃
    rw [h₁, h₂, h₃, RCLike.inner_apply, map_mul, conj_gaussianWaveletFn]
    have hconj : starRingEnd ℂ (Complex.exp (-2 * Real.pi * Complex.I * ħ * ((0 : ℝ) - x * v))) =
        Complex.exp (-2 * Real.pi * Complex.I * ħ * v * x) := by
      rw [← Complex.exp_conj]; congr 1
      simp only [Complex.ofReal_zero, zero_sub, map_mul, map_neg, map_ofNat, Complex.conj_ofReal,
        Complex.conj_I]; ring
    have hc : (((2 : ℝ) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) * (((2 : ℝ) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) =
        ((Real.sqrt 2 : ℝ) : ℂ) := by rw [← Complex.ofReal_mul, ← sq, sq_rpow_two_quarter]
    rw [hconj, gaussianWaveletFn_apply, gaussianWaveletFn_apply, show
      ((((2 : ℝ) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) * Complex.exp (-Real.pi * (x : ℂ) ^ 2)) *
        (Complex.exp (-2 * Real.pi * Complex.I * ħ * v * x) *
          ((((2 : ℝ) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) *
            Complex.exp (-Real.pi * ((x - u : ℝ) : ℂ) ^ 2))) =
      ((((2 : ℝ) ^ ((1 : ℝ) / 4) : ℝ) : ℂ) * (((2 : ℝ) ^ ((1 : ℝ) / 4) : ℝ) : ℂ)) *
        (Complex.exp (-2 * Real.pi * Complex.I * ħ * v * x) *
          Complex.exp (-Real.pi * ((x - u : ℝ) : ℂ) ^ 2) *
          Complex.exp (-Real.pi * (x : ℂ) ^ 2)) by ring,
      hc, ← Complex.exp_add, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [integral_congr_ae hae, integral_const_mul,
    integral_cexp_quadratic (by simp [Real.pi_pos] : (-2 * Real.pi : ℂ).re < 0)]
  have hpre : ((Real.sqrt 2 : ℝ) : ℂ) * (↑Real.pi / -(-2 * ↑Real.pi)) ^ (1 / 2 : ℂ) = 1 := by
    rw [show (↑Real.pi : ℂ) / -(-2 * ↑Real.pi) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero],
      show (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_mul, ← Real.sqrt_eq_rpow,
      Real.sqrt_inv, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr zero_lt_two), Complex.ofReal_one]
  rw [← mul_assoc, hpre, one_mul]; congr 1; dsimp only [u, v]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  linear_combination 4 * (ħ : ℂ) ^ 2 * ((heisenbergQuotientZAxisHomeomorph q).2 : ℂ) ^ 2 *
    Complex.I_sq

/-- Strictly positive Gaussian norm $\|\Phi(s(q))\| = \exp(-\frac{\pi}{2}(u^2 + \hbar^2 v^2))$. -/
theorem norm_diagonalWavelet_schrodingerRep_gaussianWavelet_section (ħ : ℝ)
    (q : HeisenbergGroup ℝ ⧸ (zAxis : Subgroup (HeisenbergGroup ℝ))) :
    ‖diagonalWavelet (schrodingerRep ħ) (isUnitary_schrodingerRep ħ)
      (isStronglyContinuous_schrodingerRep ħ) gaussianWavelet (heisenbergZAxisSection q)‖ =
      Real.exp (-(Real.pi / 2) * ((heisenbergQuotientZAxisHomeomorph q).1 ^ 2 +
        ħ ^ 2 * (heisenbergQuotientZAxisHomeomorph q).2 ^ 2)) := by
  rw [diagonalWavelet_schrodingerRep_gaussianWavelet_section, Complex.norm_exp]; congr 1
  rw [show -(↑Real.pi / 2) * (((heisenbergQuotientZAxisHomeomorph q).1 : ℂ) ^ 2 +
        (ħ : ℂ) ^ 2 * ((heisenbergQuotientZAxisHomeomorph q).2 : ℂ) ^ 2) -
      ↑Real.pi * Complex.I * ↑ħ * ↑(heisenbergQuotientZAxisHomeomorph q).1 *
        ↑(heisenbergQuotientZAxisHomeomorph q).2 =
    ((-(Real.pi / 2) * ((heisenbergQuotientZAxisHomeomorph q).1 ^ 2 +
        ħ ^ 2 * (heisenbergQuotientZAxisHomeomorph q).2 ^ 2) : ℝ) : ℂ) -
      ((Real.pi * ħ * (heisenbergQuotientZAxisHomeomorph q).1 *
        (heisenbergQuotientZAxisHomeomorph q).2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]; ring

/-- The Gaussian diagonal wavelet $\Phi(g)$ is everywhere nonvanishing on `HeisenbergGroup ℝ`. -/
theorem diagonalWavelet_schrodingerRep_gaussianWavelet_ne_zero (ħ : ℝ) (g : HeisenbergGroup ℝ) :
    diagonalWavelet (schrodingerRep ħ) (isUnitary_schrodingerRep ħ)
      (isStronglyContinuous_schrodingerRep ħ) gaussianWavelet g ≠ 0 := by
  let q := QuotientGroup.mk (s := (zAxis : Subgroup (HeisenbergGroup ℝ))) g
  let z : (zAxis : Subgroup (HeisenbergGroup ℝ)) :=
    ⟨(heisenbergZAxisSection q)⁻¹ * g,
      QuotientGroup.eq.mp (isComplementedCommutatorSection_zAxis.rightInverse q)⟩
  have hg : g = heisenbergZAxisSection q * (z : HeisenbergGroup ℝ) := by dsimp only [z]; group
  rw [diagonalWavelet_apply, ← waveletTransformBCF_apply (schrodingerRep ħ)
    (isUnitary_schrodingerRep ħ) (isStronglyContinuous_schrodingerRep ħ), hg,
    waveletTransformBCF_mul_right_of_scalar (schrodingerRep ħ) (isUnitary_schrodingerRep ħ)
      (isStronglyContinuous_schrodingerRep ħ) (schrodingerRep_zAxis ħ) gaussianWavelet
      gaussianWavelet (heisenbergZAxisSection q) z]
  refine mul_ne_zero (by rw [heisenbergCentralChar_apply]; exact Complex.exp_ne_zero _) ?_
  rw [waveletTransformBCF_apply, ← diagonalWavelet_apply (schrodingerRep ħ)
    (isUnitary_schrodingerRep ħ) (isStronglyContinuous_schrodingerRep ħ),
    diagonalWavelet_schrodingerRep_gaussianWavelet_section]
  exact Complex.exp_ne_zero _

/-! ### Moyal identity, `IsModSquareIntegrable`, and failure of global $\Phi^{-1}$ boundedness -/

private theorem integrable_gaussianWaveletFn_shift_mul (u : ℝ) (v : Lp ℂ 2 (volume : Measure ℝ)) :
    Integrable (fun q : ℝ ↦ gaussianWaveletFn (q - u) * v q) volume := by
  have hshift : MemLp (fun q : ℝ ↦ gaussianWaveletFn (q - u)) 2 volume :=
    memLp_gaussianWaveletFn.comp_measurePreserving (measurePreserving_sub_right volume u)
  refine (L2.integrable_inner (𝕜 := ℂ) (hshift.toLp _) v).congr ?_
  filter_upwards [hshift.coeFn_toLp] with q hq
  rw [RCLike.inner_apply, hq, conj_gaussianWaveletFn, mul_comm]

private theorem memLp_two_gaussianWaveletFn_shift_mul (u : ℝ) (v : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (fun q : ℝ ↦ gaussianWaveletFn (q - u) * v q) 2 volume :=
  ((Lp.memLp v).norm.const_mul ((2 : ℝ) ^ ((1 : ℝ) / 4))).mono'
    ((continuous_gaussianWaveletFn.comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable v))
    (Filter.Eventually.of_forall fun _ ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_gaussianWaveletFn_le _) (norm_nonneg _))

private theorem inner_schrodingerRep_gaussianWavelet_eq_fourier (ħ u y : ℝ)
    (v : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪schrodingerRep ħ ⟨u, y, 0⟩ gaussianWavelet, v⟫_ℂ =
      𝓕 (fun q : ℝ ↦ gaussianWaveletFn (q - u) * v q) (ħ * y) := by
  rw [L2.inner_def, Real.fourier_eq']; refine integral_congr_ae ?_
  filter_upwards [coeFn_schrodingerRep ħ ⟨u, y, 0⟩ gaussianWavelet,
    (measurePreserving_sub_right volume u).quasiMeasurePreserving.ae coeFn_gaussianWavelet]
    with q h₁ h₂
  rw [h₁, h₂, RCLike.inner_apply, map_mul, conj_gaussianWaveletFn, smul_eq_mul, ← Complex.exp_conj,
    show starRingEnd ℂ (-2 * ↑Real.pi * Complex.I * ↑ħ * (↑(0 : ℝ) - ↑q * ↑y)) =
      ↑(-2 * Real.pi * ⟪q, ħ * y⟫_ℝ) * Complex.I by
      simp only [Complex.ofReal_zero, zero_sub, RCLike.inner_apply, conj_trivial, map_mul, map_neg,
        map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_ofNat]; ring]; ring

private theorem lintegral_enorm_sq_eq_ofReal_norm_sq (w : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫⁻ q : ℝ, ‖(w : ℝ → ℂ) q‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖w‖ ^ 2) := by
  have hw := Lp.memLp w
  have heq := eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    ENNReal.ofNat_ne_top hw.aestronglyMeasurable
  simp only [ENNReal.toReal_ofNat, one_div] at heq
  rw [Lp.norm_def, sq, ← ENNReal.toReal_mul, ← sq,
    ENNReal.ofReal_toReal (ENNReal.pow_ne_top (memLp_iff.mp hw).ne), heq, ← ENNReal.rpow_natCast,
    Nat.cast_ofNat, ← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]

private theorem lintegral_enorm_inner_schrodingerRep_slice_sq {ħ : ℝ} (hħ : ħ ≠ 0) (u : ℝ)
    (v : Lp ℂ 2 (volume : Measure ℝ)) {v₀ : ℝ → ℂ} (hv₀_ae : (v : ℝ → ℂ) =ᵐ[volume] v₀) :
    ∫⁻ y : ℝ, ‖⟪schrodingerRep ħ ⟨u, y, 0⟩ gaussianWavelet, v⟫_ℂ‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal |ħ|⁻¹ *
        ∫⁻ q : ℝ, ‖gaussianWaveletFn (q - u)‖ₑ ^ (2 : ℝ) * ‖v₀ q‖ₑ ^ (2 : ℝ) := by
  let f_u : ℝ → ℂ := fun q ↦ gaussianWaveletFn (q - u) * v q
  have hf₁ := integrable_gaussianWaveletFn_shift_mul u v
  have hf₂ := memLp_two_gaussianWaveletFn_shift_mul u v
  have hmul : ∫⁻ y : ℝ, ‖𝓕 f_u (ħ * y)‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal |ħ|⁻¹ * ∫⁻ w : ℝ, ‖𝓕 f_u w‖ₑ ^ (2 : ℝ) := by
    let hemb := (Homeomorph.smul (α := ℝ) (isUnit_iff_ne_zero.mpr hħ).unit).toMeasurableEquiv
    have hmap : ∫⁻ y : ℝ, ‖𝓕 f_u (ħ * y)‖ₑ ^ (2 : ℝ) =
        ∫⁻ w : ℝ, ‖𝓕 f_u w‖ₑ ^ (2 : ℝ) ∂Measure.map (fun y : ℝ ↦ ħ • y) volume :=
      (hemb.measurableEmbedding.lintegral_map (f := fun w ↦ ‖𝓕 f_u w‖ₑ ^ (2 : ℝ))).symm
    rw [hmap, Measure.map_addHaar_smul volume hħ, lintegral_smul_measure, Module.finrank_self,
      pow_one, abs_inv, smul_eq_mul]
  rw [show (fun y : ℝ ↦ ‖⟪schrodingerRep ħ ⟨u, y, 0⟩ gaussianWavelet, v⟫_ℂ‖ₑ ^ (2 : ℝ)) =
      fun y : ℝ ↦ ‖𝓕 f_u (ħ * y)‖ₑ ^ (2 : ℝ) from
      funext fun y ↦ by rw [inner_schrodingerRep_gaussianWavelet_eq_fourier ħ u y v], hmul]
  congr 1
  have he₁ := eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    ENNReal.ofNat_ne_top (hf₁.memLp_fourier_two hf₂).aestronglyMeasurable
  have he₂ := eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    ENNReal.ofNat_ne_top hf₂.aestronglyMeasurable
  simp only [ENNReal.toReal_ofNat, one_div] at he₁ he₂
  have hpow := congrArg (fun z : ℝ≥0∞ ↦ z ^ (2 : ℝ)) (hf₁.eLpNorm_fourier_two_eq hf₂)
  rw [he₁, he₂, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), ENNReal.rpow_one, ENNReal.rpow_one] at hpow
  dsimp only [f_u]; rw [hpow]; refine lintegral_congr_ae ?_
  filter_upwards [hv₀_ae] with q hq
  rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, hq]

private theorem lintegral_heisenbergPhaseMeasure_eq
    (Φ : HeisenbergGroup ℝ ⧸ (zAxis : Subgroup (HeisenbergGroup ℝ)) → ℝ≥0∞) :
    ∫⁻ q, Φ q ∂heisenbergPhaseMeasure =
      ∫⁻ p : ℝ × ℝ, Φ (heisenbergQuotientZAxisHomeomorph.symm p) := by
  rw [← measurePreserving_heisenbergQuotientZAxisMeasurableEquiv_symm.lintegral_comp_emb
    heisenbergQuotientZAxisMeasurableEquiv.symm.measurableEmbedding]
  exact lintegral_congr fun p ↦ by rw [congrFun coe_heisenbergQuotientZAxisMeasurableEquiv_symm p]

private theorem lintegral_prod_const_mul_swap {F : ℝ × ℝ → ℝ≥0∞} {g : ℝ → ℝ → ℝ≥0∞}
    (hF : Measurable F) (hg : Measurable (Function.uncurry g)) (c : ℝ≥0∞)
    (hslice : ∀ u : ℝ, (∫⁻ y : ℝ, F (u, y)) = c * ∫⁻ q : ℝ, g u q) :
    (∫⁻ p : ℝ × ℝ, F p) = c * ∫⁻ q : ℝ, ∫⁻ u : ℝ, g u q := by
  rw [Measure.volume_eq_prod, lintegral_prod F hF.aemeasurable, lintegral_congr hslice,
    lintegral_const_mul c hg.lintegral_prod_right, lintegral_lintegral_swap hg.aemeasurable]

/-- **Moyal $L^2$ norm identity** on $H(\mathbb{R}) / Z$: for $\hbar \ne 0$ and any
$v \in L^2(\mathbb{R})$,
$\int_{H(\mathbb{R}) / Z} |\langle \rho_\hbar(s(q))\phi_0, v \rangle|^2\, d\mu_0 =
|\hbar|^{-1} \|v\|_2^2$. -/
theorem lintegral_enorm_inner_schrodingerRep_gaussianWavelet_sq {ħ : ℝ} (hħ : ħ ≠ 0)
    (v : Lp ℂ 2 (volume : Measure ℝ)) :
    ∫⁻ q : HeisenbergGroup ℝ ⧸ (zAxis : Subgroup (HeisenbergGroup ℝ)),
      ‖⟪schrodingerRep ħ (heisenbergZAxisSection q) gaussianWavelet, v⟫_ℂ‖ₑ ^ (2 : ℝ)
        ∂heisenbergPhaseMeasure = ENNReal.ofReal (|ħ|⁻¹ * ‖v‖ ^ 2) := by
  obtain ⟨v₀, hv₀_meas, hv₀_ae⟩ : ∃ v₀ : ℝ → ℂ, Measurable v₀ ∧ (v : ℝ → ℂ) =ᵐ[volume] v₀ :=
    ⟨_, (Lp.aestronglyMeasurable v).measurable_mk, (Lp.aestronglyMeasurable v).ae_eq_mk⟩
  have hemb : Continuous fun p : ℝ × ℝ ↦ (⟨p.1, p.2, 0⟩ : HeisenbergGroup ℝ) :=
    continuous_iff.mpr ⟨continuous_fst, continuous_snd, continuous_const⟩
  have hm_F : Measurable fun p : ℝ × ℝ ↦
      ‖⟪schrodingerRep ħ ⟨p.1, p.2, 0⟩ gaussianWavelet, v⟫_ℂ‖ₑ ^ (2 : ℝ) :=
    (ENNReal.continuous_rpow_const.comp (continuous_eNorm.comp
      (((isStronglyContinuous_schrodingerRep ħ gaussianWavelet).comp hemb).inner
        continuous_const))).measurable
  have hm_G : Measurable (Function.uncurry fun u q : ℝ ↦
      ‖gaussianWaveletFn (q - u)‖ₑ ^ (2 : ℝ) * ‖v₀ q‖ₑ ^ (2 : ℝ)) :=
    ((ENNReal.continuous_rpow_const.comp (continuous_eNorm.comp
      (continuous_gaussianWaveletFn.comp (continuous_snd.sub continuous_fst)))).measurable).mul
      (((ENNReal.continuous_rpow_const.comp continuous_eNorm).measurable.comp hv₀_meas).comp
        measurable_snd)
  have hm_sub (q : ℝ) : Measurable fun u : ℝ ↦ ‖gaussianWaveletFn (q - u)‖ₑ ^ (2 : ℝ) :=
    (ENNReal.continuous_rpow_const.comp (continuous_eNorm.comp
      (continuous_gaussianWaveletFn.comp (continuous_const.sub continuous_id)))).measurable
  have hsub_sq (q : ℝ) : ∫⁻ u : ℝ, ‖gaussianWaveletFn (q - u)‖ₑ ^ (2 : ℝ) = 1 := by
    have hmp : MeasurePreserving (fun u : ℝ ↦ q - u) volume volume := by
      rw [show (fun u : ℝ ↦ q - u) = (q + ·) ∘ Neg.neg from funext fun u ↦ sub_eq_add_neg q u]
      exact (measurePreserving_add_left volume q).comp (Measure.measurePreserving_neg volume)
    refine (hmp.lintegral_comp (f := fun x : ℝ ↦ ‖gaussianWaveletFn x‖ₑ ^ (2 : ℝ))
      (ENNReal.continuous_rpow_const.measurable.comp
        (continuous_eNorm.measurable.comp continuous_gaussianWaveletFn.measurable))).trans <|
      (lintegral_congr_ae ?_).trans <| (lintegral_enorm_sq_eq_ofReal_norm_sq gaussianWavelet).trans
        (by rw [norm_gaussianWavelet, one_pow, ENNReal.ofReal_one])
    filter_upwards [coeFn_gaussianWavelet] with x hx; rw [hx]
  calc
    ∫⁻ q, ‖⟪schrodingerRep ħ (heisenbergZAxisSection q) gaussianWavelet, v⟫_ℂ‖ₑ ^ (2 : ℝ)
        ∂heisenbergPhaseMeasure
        = ∫⁻ p : ℝ × ℝ, ‖⟪schrodingerRep ħ ⟨p.1, p.2, 0⟩ gaussianWavelet, v⟫_ℂ‖ₑ ^ (2 : ℝ) := by
          rw [lintegral_heisenbergPhaseMeasure_eq]
          exact lintegral_congr fun p ↦ by rw [heisenbergZAxisSection_symm_apply]
    _ = ENNReal.ofReal |ħ|⁻¹ * ∫⁻ q : ℝ, ∫⁻ u : ℝ,
          ‖gaussianWaveletFn (q - u)‖ₑ ^ (2 : ℝ) * ‖v₀ q‖ₑ ^ (2 : ℝ) :=
          lintegral_prod_const_mul_swap hm_F hm_G (ENNReal.ofReal |ħ|⁻¹)
            fun u ↦ lintegral_enorm_inner_schrodingerRep_slice_sq hħ u v hv₀_ae
    _ = ENNReal.ofReal |ħ|⁻¹ * ∫⁻ q : ℝ, ‖v₀ q‖ₑ ^ (2 : ℝ) := by
          congr 1; refine lintegral_congr fun q ↦ ?_
          rw [lintegral_mul_const (‖v₀ q‖ₑ ^ (2 : ℝ)) (hm_sub q), hsub_sq q, one_mul]
    _ = ENNReal.ofReal |ħ|⁻¹ * ∫⁻ q : ℝ, ‖(v : ℝ → ℂ) q‖ₑ ^ (2 : ℝ) := by
          congr 1; refine lintegral_congr_ae ?_; filter_upwards [hv₀_ae] with q hq; rw [hq]
    _ = ENNReal.ofReal (|ħ|⁻¹ * ‖v‖ ^ 2) := by
          rw [lintegral_enorm_sq_eq_ofReal_norm_sq v,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg ħ))]

/-- For $\hbar \ne 0$, `gaussianWavelet` is square-integrable modulo `zAxis` for
`schrodingerRep ħ`. -/
theorem isModSquareIntegrableVector_gaussianWavelet {ħ : ℝ} (hħ : ħ ≠ 0) :
    IsModSquareIntegrableVector (schrodingerRep ħ) heisenbergZAxisSection
      heisenbergPhaseMeasure gaussianWavelet := by
  rw [isModSquareIntegrableVector_iff]; intro v
  have hf_meas : AEStronglyMeasurable
      (fun q ↦ ⟪schrodingerRep ħ (heisenbergZAxisSection q) gaussianWavelet, v⟫_ℂ)
      heisenbergPhaseMeasure :=
    (((isStronglyContinuous_schrodingerRep ħ gaussianWavelet).comp
      isComplementedCommutatorSection_zAxis.continuous).inner continuous_const
    ).aestronglyMeasurable
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    ENNReal.ofNat_ne_top hf_meas]; simp only [ENNReal.toReal_ofNat, one_div]
  rw [lintegral_enorm_inner_schrodingerRep_gaussianWavelet_sq hħ v]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
/-- For $\hbar \ne 0$, `schrodingerRep ħ` is square-integrable modulo `zAxis`. -/
theorem isModSquareIntegrable_schrodingerRep {ħ : ℝ} (hħ : ħ ≠ 0) :
    IsModSquareIntegrable (schrodingerRep ħ) heisenbergZAxisSection heisenbergPhaseMeasure :=
  (isModSquareIntegrable_iff _ _ _).mpr
    ⟨gaussianWavelet, gaussianWavelet_ne_zero, isModSquareIntegrableVector_gaussianWavelet hħ⟩

/-- No vector $\phi \in L^2(\mathbb{R})$ square-integrable modulo `zAxis` for `schrodingerRep ħ`
has a coset diagonal wavelet coefficient with uniformly bounded inverse on $H(\mathbb{R}) / Z$. -/
theorem not_bounded_inv_diagonalWavelet_schrodingerRep (ħ : ℝ) {φ : Lp ℂ 2 (volume : Measure ℝ)}
    (hφ : IsModSquareIntegrableVector (schrodingerRep ħ) heisenbergZAxisSection
      heisenbergPhaseMeasure φ) :
    ¬ ∃ M : ℝ, ∀ q : HeisenbergGroup ℝ ⧸ (zAxis : Subgroup (HeisenbergGroup ℝ)),
      diagonalWavelet (schrodingerRep ħ) (isUnitary_schrodingerRep ħ)
        (isStronglyContinuous_schrodingerRep ħ) φ (heisenbergZAxisSection q) ≠ 0 ∧
      ‖(diagonalWavelet (schrodingerRep ħ) (isUnitary_schrodingerRep ħ)
        (isStronglyContinuous_schrodingerRep ħ) φ (heisenbergZAxisSection q))⁻¹‖ ≤ M :=
  not_bounded_inv_diagonalWavelet_comp_of_measure_univ_eq_top (isUnitary_schrodingerRep ħ)
    (isStronglyContinuous_schrodingerRep ħ) heisenbergPhaseMeasure_univ hφ

/-! ### Stone–von Neumann irreducibility of `schrodingerRep` -/

private theorem topologicalClosure_span_modulations_gaussianWavelet_eq_top {ħ : ℝ} (hħ : ħ ≠ 0) :
    (Submodule.span ℂ
      (Set.range fun y : ℝ ↦ schrodingerRep ħ ⟨0, y, 0⟩ gaussianWavelet)).topologicalClosure =
      ⊤ := by
  let S₀ := Submodule.span ℂ (Set.range fun y : ℝ ↦ schrodingerRep ħ ⟨0, y, 0⟩ gaussianWavelet)
  have : CompleteSpace S₀.topologicalClosure := S₀.isClosed_topologicalClosure.completeSpace_coe
  refine Submodule.orthogonal_eq_bot_iff.mp (eq_bot_iff.mpr fun v hv ↦ ?_); rw [Submodule.mem_bot]
  have hF0 : 𝓕 (fun q : ℝ ↦ gaussianWaveletFn (q - 0) * v q) = 0 := by
    ext w
    have hy : ⟪schrodingerRep ħ ⟨0, ħ⁻¹ * w, 0⟩ gaussianWavelet, v⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal S₀.topologicalClosure v).mp hv _
        (S₀.le_topologicalClosure (Submodule.subset_span ⟨ħ⁻¹ * w, rfl⟩))
    rwa [inner_schrodingerRep_gaussianWavelet_eq_fourier ħ 0 (ħ⁻¹ * w) v,
      mul_inv_cancel_left₀ hħ w] at hy
  have he0 : eLpNorm (fun q : ℝ ↦ gaussianWaveletFn (q - 0) * v q) 2 volume = 0 := by
    rw [← (integrable_gaussianWaveletFn_shift_mul 0 v).eLpNorm_fourier_two_eq
      (memLp_two_gaussianWaveletFn_shift_mul 0 v), hF0]; simp
  refine Lp.ext_iff.mpr ?_
  filter_upwards [(eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp he0,
    Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with q hq hz0
  rw [hz0, Pi.zero_apply]; exact (mul_eq_zero.mp hq).resolve_left (gaussianWaveletFn_ne_zero _)

private theorem memLp_exp_mul_conj (w : ℝ) (ψ : Lp ℂ 2 (volume : Measure ℝ)) :
    MemLp (fun q : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * w * q) *
      starRingEnd ℂ (ψ q)) 2 volume := by
  refine (Lp.memLp ψ).norm.mono' ((Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.mul
    (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable ψ)))
    (Filter.Eventually.of_forall fun q ↦ ?_)
  rw [norm_mul, RCLike.norm_conj, show (2 : ℂ) * ↑Real.pi * Complex.I * ↑w * ↑q =
      ↑(2 * Real.pi * w * q) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

private theorem eq_smul_gaussianWavelet_of_shift_invariant (ψ : Lp ℂ 2 (volume : Measure ℝ))
    {ψ₀ : ℝ → ℂ} (hψ₀_meas : Measurable ψ₀) (hψ₀_ae : (ψ : ℝ → ℂ) =ᵐ[volume] ψ₀)
    (hae_shift : ∀ u : ℝ, ∀ᵐ q : ℝ ∂volume,
      gaussianWaveletFn q * ψ₀ (q - u) = gaussianWaveletFn (q - u) * ψ₀ q) :
    ψ = ⟪gaussianWavelet, ψ⟫_ℂ • gaussianWavelet := by
  let H : ℝ × ℝ → ℂ := fun p ↦
    gaussianWaveletFn p.1 * ψ₀ (p.1 - p.2) - gaussianWaveletFn (p.1 - p.2) * ψ₀ p.1
  have hH_meas : Measurable H :=
    ((continuous_gaussianWaveletFn.comp continuous_fst).measurable.mul
      (hψ₀_meas.comp (measurable_fst.sub measurable_snd))).sub
      ((continuous_gaussianWaveletFn.comp (continuous_fst.sub continuous_snd)).measurable.mul
        (hψ₀_meas.comp measurable_fst))
  have hH_lint : ∫⁻ p : ℝ × ℝ, ‖H p‖ₑ ∂(volume.prod volume) = 0 := by
    rw [lintegral_prod_symm _ hH_meas.eNorm.aemeasurable]
    have hu0 (u : ℝ) : ∫⁻ q : ℝ, ‖H (q, u)‖ₑ = 0 := by
      refine (lintegral_eq_zero_iff
        (hH_meas.comp (measurable_id.prodMk measurable_const)).eNorm).mpr ?_
      filter_upwards [hae_shift u] with q hq
      change ‖gaussianWaveletFn q * ψ₀ (q - u) - gaussianWaveletFn (q - u) * ψ₀ q‖ₑ = 0
      rw [hq, sub_self, eNorm_zero]
    simp [hu0]
  have hH_ae : ∀ᵐ q : ℝ ∂volume, ∀ᵐ u : ℝ ∂volume, H (q, u) = 0 :=
    Measure.ae_ae_of_ae_prod (p := fun p : ℝ × ℝ ↦ H p = 0) <| by
      filter_upwards [(lintegral_eq_zero_iff hH_meas.eNorm).mp hH_lint] with p hp
      exact eNorm_eq_zero.mp hp
  have hc_int : ⟪gaussianWavelet, ψ⟫_ℂ = ∫ y : ℝ, gaussianWaveletFn y * ψ₀ y := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [coeFn_gaussianWavelet, hψ₀_ae] with y hy₁ hy₂
    rw [hy₁, hy₂, RCLike.inner_apply, conj_gaussianWaveletFn, mul_comm]
  have hg_sq : ∫ y : ℝ, gaussianWaveletFn y * gaussianWaveletFn y = 1 := by
    rw [show (fun y : ℝ ↦ gaussianWaveletFn y * gaussianWaveletFn y) =
        fun y : ℝ ↦ ((‖gaussianWaveletFn y‖ ^ 2 : ℝ) : ℂ) by
        ext y; rw [gaussianWaveletFn_eq_ofReal, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos zero_lt_two _).le
            (Real.exp_pos _).le), ← Complex.ofReal_mul, ← sq],
      integral_complex_ofReal, integral_norm_sq_gaussianWaveletFn, Complex.ofReal_one]
  have hsub_int (g : ℝ → ℂ) (q : ℝ) : (∫ u : ℝ, g (q - u)) = ∫ y : ℝ, g y := by
    rw [show (fun u : ℝ ↦ g (q - u)) = fun u : ℝ ↦ g (q + (-1 : ℝ) * u) by ext u; congr 1; ring,
      Measure.integral_comp_mul_left (fun y : ℝ ↦ g (q + y)) (-1)]
    norm_num [integral_add_left_eq_self]
  refine Lp.ext_iff.mpr ?_
  filter_upwards [hψ₀_ae, hH_ae, Lp.coeFn_smul ⟪gaussianWavelet, ψ⟫_ℂ gaussianWavelet,
    coeFn_gaussianWavelet] with q hq₀ hqu hsm hgq
  rw [hq₀, hsm, Pi.smul_apply, hgq, smul_eq_mul]
  have hint_eq : ∫ u : ℝ, gaussianWaveletFn q * (gaussianWaveletFn (q - u) * ψ₀ (q - u)) =
      ∫ u : ℝ, (gaussianWaveletFn (q - u) * gaussianWaveletFn (q - u)) * ψ₀ q := by
    refine integral_congr_ae ?_; filter_upwards [hqu] with u hu
    dsimp only [H] at hu; linear_combination gaussianWaveletFn (q - u) * hu
  rw [integral_const_mul, integral_mul_const, hsub_int (fun y ↦ gaussianWaveletFn y * ψ₀ y) q,
    hsub_int (fun y ↦ gaussianWaveletFn y * gaussianWaveletFn y) q, ← hc_int, hg_sq, one_mul]
    at hint_eq
  linear_combination -hint_eq

private theorem span_modulations_induction {ħ : ℝ} (hħ : ħ ≠ 0)
    (P : Lp ℂ 2 (volume : Measure ℝ) → Prop) (hclosed : IsClosed {η | P η})
    (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b)) (hsmul : ∀ c : ℂ, ∀ a, P a → P (c • a))
    (hgen : ∀ y : ℝ, P (schrodingerRep ħ ⟨0, y, 0⟩ gaussianWavelet))
    (ξ : Lp ℂ 2 (volume : Measure ℝ)) : P ξ := by
  let S₀ := Submodule.span ℂ (Set.range fun y : ℝ ↦ schrodingerRep ħ ⟨0, y, 0⟩ gaussianWavelet)
  have hmem : ξ ∈ closure (S₀ : Set (Lp ℂ 2 (volume : Measure ℝ))) := by
    rw [← S₀.topologicalClosure_coe, topologicalClosure_span_modulations_gaussianWavelet_eq_top hħ]
    trivial
  exact closure_minimal (fun _ hη ↦ Submodule.span_induction (by rintro _ ⟨y, rfl⟩; exact hgen y)
    h0 (fun _ _ _ _ ↦ hadd _ _) (fun c _ _ ↦ hsmul c _) hη) hclosed hmem

/-- **Stone–von Neumann Irreducibility**: for $\hbar \ne 0$, `schrodingerRep ħ` on
$L^2(\mathbb{R})$ is irreducible unitary. -/
theorem isIrreducibleUnitary_schrodingerRep {ħ : ℝ} (hħ : ħ ≠ 0) :
    (schrodingerRep ħ).IsIrreducibleUnitary := by
  refine (isIrreducibleUnitary_iff _).mpr
    ⟨⟨0, gaussianWavelet, gaussianWavelet_ne_zero.symm⟩, isUnitary_schrodingerRep ħ, fun T hT ↦ ?_⟩
  let ψ : Lp ℂ 2 (volume : Measure ℝ) := T gaussianWavelet
  let ψ₀ : ℝ → ℂ := (Lp.aestronglyMeasurable ψ).mk ψ
  have hψ₀_meas : Measurable ψ₀ := (Lp.aestronglyMeasurable ψ).measurable_mk
  have hψ₀_ae : (ψ : ℝ → ℂ) =ᵐ[volume] ψ₀ := (Lp.aestronglyMeasurable ψ).ae_eq_mk
  have hcomm (g : HeisenbergGroup ℝ) (ξ : Lp ℂ 2 (volume : Measure ℝ)) :
      T (schrodingerRep ħ g ξ) = schrodingerRep ħ g (T ξ) := ContinuousLinearMap.ext_iff.mp (hT g) ξ
  have hinner_eq (w : ℝ) (ξ : Lp ℂ 2 (volume : Measure ℝ)) :
      ⟪schrodingerRep 1 ⟨0, w, 0⟩ gaussianWavelet, T ξ⟫_ℂ =
        ⟪(memLp_exp_mul_conj w ψ).toLp _, ξ⟫_ℂ := by
    refine span_modulations_induction hħ
      (fun η ↦ ⟪schrodingerRep 1 ⟨0, w, 0⟩ gaussianWavelet, T η⟫_ℂ =
        ⟪(memLp_exp_mul_conj w ψ).toLp _, η⟫_ℂ)
      (isClosed_eq (continuous_const.inner T.continuous) (continuous_const.inner continuous_id))
      (by rw [map_zero, inner_zero_right, inner_zero_right])
      (fun _ _ ha hb ↦ by rw [map_add, inner_add_right, inner_add_right, ha, hb])
      (fun _ _ ha ↦ by rw [map_smul, inner_smul_right, inner_smul_right, ha]) (fun y ↦ ?_) ξ
    rw [hcomm ⟨0, y, 0⟩ gaussianWavelet, L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [coeFn_schrodingerRep 1 ⟨0, w, 0⟩ gaussianWavelet, coeFn_gaussianWavelet,
      coeFn_schrodingerRep ħ ⟨0, y, 0⟩ ψ, (memLp_exp_mul_conj w ψ).coeFn_toLp,
      coeFn_schrodingerRep ħ ⟨0, y, 0⟩ gaussianWavelet] with q hm hg hTψ hn hgy
    rw [hm, hTψ, hn, hgy, sub_zero, hg, RCLike.inner_apply, RCLike.inner_apply, map_mul, map_mul,
      conj_gaussianWaveletFn, starRingEnd_self_apply, ← Complex.exp_conj, ← Complex.exp_conj,
      show starRingEnd ℂ (-2 * ↑Real.pi * Complex.I * ↑(1 : ℝ) * (↑(0 : ℝ) - ↑q * ↑w)) =
        starRingEnd ℂ (2 * ↑Real.pi * Complex.I * ↑w * ↑q) by
        simp only [Complex.ofReal_one, Complex.ofReal_zero, zero_sub, map_mul, map_neg, map_ofNat,
          map_one, Complex.conj_ofReal, Complex.conj_I]; ring]; ring
  have hae_shift (u : ℝ) : ∀ᵐ q : ℝ ∂volume,
      gaussianWaveletFn q * ψ₀ (q - u) = gaussianWaveletFn (q - u) * ψ₀ q := by
    let f₁ : ℝ → ℂ := fun q ↦ gaussianWaveletFn (q - 0) * (schrodingerRep ħ ⟨u, 0, 0⟩ ψ : ℝ → ℂ) q
    let f₂ : ℝ → ℂ := fun q ↦ gaussianWaveletFn (q - u) * ψ q
    have hf₁_int := integrable_gaussianWaveletFn_shift_mul 0 (schrodingerRep ħ ⟨u, 0, 0⟩ ψ)
    have hf₂_int := integrable_gaussianWaveletFn_shift_mul u ψ
    have hFd : 𝓕 (f₁ - f₂) = 0 := by
      ext w; rw [hf₁_int.fourier_sub hf₂_int, Pi.sub_apply, Pi.zero_apply]
      have h₁ :=
        inner_schrodingerRep_gaussianWavelet_eq_fourier 1 0 w (schrodingerRep ħ ⟨u, 0, 0⟩ ψ)
      rw [one_mul] at h₁
      have h₂ : ⟪(memLp_exp_mul_conj w ψ).toLp _, schrodingerRep ħ ⟨u, 0, 0⟩ gaussianWavelet⟫_ℂ =
          𝓕 f₂ w := by
        rw [L2.inner_def, Real.fourier_eq']; refine integral_congr_ae ?_
        filter_upwards [(memLp_exp_mul_conj w ψ).coeFn_toLp,
          coeFn_schrodingerRep ħ ⟨u, 0, 0⟩ gaussianWavelet,
          (measurePreserving_sub_right volume u).quasiMeasurePreserving.ae coeFn_gaussianWavelet]
          with q hn hξ hgu
        rw [hn, hξ, hgu, RCLike.inner_apply, map_mul, starRingEnd_self_apply, smul_eq_mul,
          ← Complex.exp_conj, show Complex.exp (-2 * ↑Real.pi * Complex.I * ↑ħ *
            (↑(0 : ℝ) - ↑q * ↑(0 : ℝ))) = 1 by simp, one_mul, show
            starRingEnd ℂ (2 * ↑Real.pi * Complex.I * ↑w * ↑q) =
            ↑(-2 * Real.pi * ⟪q, w⟫_ℝ) * Complex.I by
            simp only [RCLike.inner_apply, conj_trivial, map_mul, map_ofNat, Complex.conj_ofReal,
              Complex.conj_I, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]; ring]
        dsimp only [f₂]; ring
      have heq_w := hinner_eq w (schrodingerRep ħ ⟨u, 0, 0⟩ gaussianWavelet)
      rw [hcomm ⟨u, 0, 0⟩ gaussianWavelet, h₁, h₂] at heq_w; exact sub_eq_zero.mpr heq_w
    have he0 : eLpNorm (f₁ - f₂) 2 volume = 0 := by
      rw [← (hf₁_int.sub hf₂_int).eLpNorm_fourier_two_eq
        ((memLp_two_gaussianWaveletFn_shift_mul 0 _).sub
          (memLp_two_gaussianWaveletFn_shift_mul u ψ)), hFd]; simp
    filter_upwards [(eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp he0,
      coeFn_schrodingerRep ħ ⟨u, 0, 0⟩ ψ,
      (measurePreserving_sub_right volume u).quasiMeasurePreserving.ae hψ₀_ae, hψ₀_ae]
      with q hd hτ h₁ h₂
    dsimp only [Pi.sub_apply, Pi.zero_apply, f₁, f₂] at hd
    rw [sub_zero, hτ, h₁, h₂, show Complex.exp (-2 * ↑Real.pi * Complex.I * ↑ħ *
        (↑(0 : ℝ) - ↑q * ↑(0 : ℝ))) = 1 by simp, one_mul] at hd; exact sub_eq_zero.mp hd
  refine ⟨⟪gaussianWavelet, ψ⟫_ℂ, ContinuousLinearMap.ext fun ξ ↦ ?_⟩
  rw [_root_.smul_apply, ContinuousLinearMap.id_apply]
  refine span_modulations_induction hħ (fun η ↦ T η = ⟪gaussianWavelet, ψ⟫_ℂ • η)
    (isClosed_eq T.continuous (continuous_const_smul _)) (by rw [map_zero, smul_zero])
    (fun _ _ ha hb ↦ by rw [map_add, ha, hb, smul_add])
    (fun _ _ ha ↦ by rw [map_smul, ha, smul_comm]) (fun y ↦ ?_) ξ
  rw [hcomm ⟨0, y, 0⟩ gaussianWavelet, show T gaussianWavelet = ψ from rfl]
  conv_lhs => rw [eq_smul_gaussianWavelet_of_shift_invariant ψ hψ₀_meas hψ₀_ae hae_shift]
  rw [map_smul]

end Papers.arxiv_1307_3882
