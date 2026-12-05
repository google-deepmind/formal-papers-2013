module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kisil, "Boundedness of Relative
Convolutions on Nilpotent Lie Groups", arXiv:1307.3882 (v1), https://arxiv.org/abs/1307.3882
(Zb. Pr. Inst. Mat. NAN Ukr., 10(2013), N 4-5, pp. 185-189). Original paper copyright (c) 2013
V.V. Kisil, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_1307_3882.IsotropicSymbolBound
public import Papers.arxiv_1307_3882.ModWaveletTransform

/-!
# Modulo-Subgroup Relative Convolutions and Isotropic Symbol Operator-Norm Bounds

This module formalizes modulo-$Z_0$ conjugation-regular factorizations, wavelet operator-norm
bounds, and isotropic transform operator-norm bounds for relative convolutions along complemented
commutator sections, from Section 3 of Vladimir V. Kisil, *Boundedness of Relative Convolutions on
Nilpotent Lie Groups*, `arXiv:1307.3882v1`, under standard Lean axioms:

1. **Modulo-$Z_0$ conjugation-regular factorization and wavelet norm bounds**: for an irreducible
   unitary representation $\rho$ square-integrable modulo a normal subgroup $Z_0 \trianglelefteq G$
   with unimodular quotient $G / Z_0$, $\Phi(g)\rho(g)$ factors as
   $d_{\rho, \mu_0}\, \mathcal{M}_\phi^\rho \circ (\Lambda_{\chi_0} \otimes R_{\chi_0})(g) \circ
   \mathcal{W}_\phi^\rho$, yielding image-restricted and full-$L^2(G / Z_0, \mu_0)$ operator-norm
   bounds $\|\rho(f)\| \le \|(\Lambda_{\chi_0} \otimes R_{\chi_0})(f (\Phi \circ s)^{-1})\|$ for
   any unit vector $\phi$.
2. **Modulo-$Z_0$ isotropic multiplier action and operator-norm bounds**: when $s : G / H \to G$ is
   a complemented commutator section with $Z_0 \le H$ and $\rho$ acts on $H$ by $\overline{\chi}$,
   the relative convolution $(\Lambda_{\chi_0} \otimes R_{\chi_0})(k)$ acts on the image of
   $\mathcal{W}_\phi^\rho$ in $L^2(G / Z_0, \mu_0)$ as pointwise multiplication by
   $q \mapsto \wideparen{k}(s_0(q))$, establishing
   $\|\rho(f)\| \le \|\wideparen{f (\Phi \circ s)^{-1}}\|_\infty$ together with support-bounded,
   globally bounded, and $Z_0 \le [G, G]$ specializations.

## Main declarations

* `IsModSquareIntegrable.diagonalWavelet_smul_eq_modFormalDegree_smul_contravariant_modConjRegular`,
  `IsModSquareIntegrable.relativeConvL1Op_eq_modFormalDegree_smul_contravariant_modConjRegular`.
* `IsModSquareIntegrable.norm_relativeConvL1Op_le_modConjRegular_restrict_range`,
  `IsModSquareIntegrable.norm_relativeConvL1Op_le_modConjRegular`,
  `IsModSquareIntegrable.norm_relativeConvL1Op_le_modConjRegular_of_bounded_support`,
  `IsModSquareIntegrable.norm_relativeConvL1Op_le_modConjRegular_of_bounded`.
* `IsModSquareIntegrable.norm_relativeConvL1Op_le_parenTransform`,
  `IsModSquareIntegrable.norm_relativeConvL1Op_le_parenTransform_of_bounded_support`,
  `IsModSquareIntegrable.norm_relativeConvL1Op_le_parenTransform_of_bounded`,
  `IsModSquareIntegrable.norm_relativeConvL1Op_le_parenTransform_of_le_commutator`.

## Source correspondence

* Section 3, Lemma 1, Eq. (8) (lines 291–325 of `nilpotent-boundedness-howe.tex`, extended to
  representations square-integrable modulo $Z_0$):
  `IsModSquareIntegrable.diagonalWavelet_smul_eq_modFormalDegree_smul_contravariant_modConjRegular`,
  `IsModSquareIntegrable.relativeConvL1Op_eq_modFormalDegree_smul_contravariant_modConjRegular`,
  `IsModSquareIntegrable.norm_relativeConvL1Op_le_modConjRegular_restrict_range`,
  `IsModSquareIntegrable.norm_relativeConvL1Op_le_modConjRegular`,
  `IsModSquareIntegrable.norm_relativeConvL1Op_le_modConjRegular_of_bounded_support`,
  `IsModSquareIntegrable.norm_relativeConvL1Op_le_modConjRegular_of_bounded`.
* Section 3, Proposition 3, Eq. (12) (lines 364–397):
  `IsModSquareIntegrable.norm_relativeConvL1Op_le_parenTransform`,
  `IsModSquareIntegrable.norm_relativeConvL1Op_le_parenTransform_of_bounded_support`,
  `IsModSquareIntegrable.norm_relativeConvL1Op_le_parenTransform_of_bounded`,
  `IsModSquareIntegrable.norm_relativeConvL1Op_le_parenTransform_of_le_commutator`.

## Formalization notes

* Section 3, Proposition 3 (`arXiv:1307.3882v1`, lines 364–397): for nilpotent groups whose
  irreducible Kirillov representations act by a nontrivial character on a non-compact central
  subgroup $Z_0 \le H$ (such as the Schrödinger representation of the Heisenberg group), full-group
  square-integrability on $(G, \mu)$ fails and is repaired here via square-integrability modulo
  $Z_0$ on unimodular $G / Z_0$, assuming $f (\Phi \circ s)^{-1} \in L^1(G / H, \nu)$ with
  $\Phi \circ s \ne 0$ a.e. on $\mathrm{supp}(f)$ (see `Papers/arxiv-1307.3882/README.md`,
  `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1307_3882

open ContRepresentation Filter Function MeasureTheory Set Topology
open scoped BoundedContinuousFunction ComplexConjugate ENNReal InnerProductSpace NNReal

/-! ### Modulo-`Z₀` conjugation-regular factorization and wavelet operator-norm bounds -/

section ModWaveletNormEstimation

private theorem integrable_smul_section_orbit_mod {G V : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [R1Space G] [BorelSpace G] [NormedAddCommGroup V] [NormedSpace ℂ V]
    {ρ : ContRepresentation ℂ G V} (hcont : ρ.IsStronglyContinuous)
    {C : ℝ} (hC : ∀ g : G, ‖ρ g‖ ≤ C) {H : Subgroup G} {s : G ⧸ H → G}
    (hs_cont : Continuous s) (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H))
    {ν : Measure (G ⧸ H)} [ν.InnerRegularCompactLTTop] {k : G ⧸ H → ℂ}
    (hk : Integrable k ν) (v : V) : Integrable (fun x ↦ k x • ρ (s x) v) ν := by
  have : R1Space (G ⧸ H) := r1Space_of_continuous_rightInverse hs_cont hs_inv
  have : BorelSpace (G ⧸ H) := borelSpace_of_continuous_rightInverse hs_cont hs_inv
  refine (hk.norm.mul_const (C * ‖v‖)).mono'
    (hk.aefinStronglyMeasurable.aestronglyMeasurable_smul ((hcont v).comp hs_cont))
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_smul]; gcongr; exact (ρ (s x)).le_of_opNorm_le (hC (s x)) v

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

namespace IsModSquareIntegrable

variable {ρ : ContRepresentation ℂ G V} {Z₀ : Subgroup G} [hN : Z₀.Normal] {s₀ : G ⧸ Z₀ → G}
  {μ₀ : Measure (G ⧸ Z₀)} [μ₀.IsHaarMeasure] [μ₀.Regular]

/-- **Modulo-`Z₀` Conjugation-Regular Factorization of `Φ(g) • ρ(g)`**: for any regular Haar
measure `μ₀` on a unimodular quotient `G ⧸ Z₀`, `Φ(g) • ρ(g)` factors as
`(d_{ρ, μ₀} : ℂ) • (M_φ^ρ ∘L modConjRegularRep ... g ∘L W_φ^ρ)`. -/
theorem diagonalWavelet_smul_eq_modFormalDegree_smul_contravariant_modConjRegular
    (hsq : IsModSquareIntegrable ρ s₀ μ₀) (huni₀ : IsUnimodularGroup (G ⧸ Z₀))
    (hirr : ρ.IsIrreducibleUnitary) (hcont : ρ.IsStronglyContinuous)
    (hs₀_cont : Continuous s₀) (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀))
    {χ₀ : Z₀ →* ℂ} (hχ₀ : IsUnitaryChar χ₀)
    (hχ₀_conj : ∀ (g : G) (z : Z₀), χ₀ ⟨g * (z : G) * g⁻¹, hN.conj_mem z z.2 g⟩ = χ₀ z)
    (hρ_Z : ∀ z : Z₀, ρ z = star (χ₀ z) • ContinuousLinearMap.id ℂ V)
    {φ : V} (hφ : IsModSquareIntegrableVector ρ s₀ μ₀ φ) (g : G) :
    diagonalWavelet ρ hirr.2.1 hcont φ g • ρ g =
      (hsq.modFormalDegree hs₀_cont hs₀_inv hχ₀ hρ_Z huni₀ hirr hcont : ℂ) •
        (modContravariantTransformL2 ρ hφ ∘L
          modConjRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀ g ∘L
          modWaveletTransformL2 ρ hφ) := by
  have hd_pos := hsq.modFormalDegree_pos hs₀_cont hs₀_inv hχ₀ hρ_Z huni₀ hirr hcont
  ext v
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply,
    modConjRegularRep_modWaveletTransformL2 ρ hirr.2.1 hs₀_cont hs₀_inv hχ₀ hχ₀_conj hρ_Z huni₀
      hφ g v]
  have hop := congrArg (· (ρ g v))
    (hsq.modFormalDegree_spec hs₀_cont hs₀_inv hχ₀ hρ_Z huni₀ hirr hcont
      (hφ.map hs₀_cont hs₀_inv hχ₀ hρ_Z g) hφ)
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply,
    ContinuousLinearMap.id_apply, ← diagonalWavelet_apply ρ hirr.2.1 hcont] at hop
  rw [hop, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hd_pos.ne', Complex.ofReal_one,
    one_smul]

/-- **Modulo-`Z₀` Exact Factorization of `relativeConvL1Op` via `modConjRegularRep`**: `ρ(f)`
factors as `(d_{ρ, μ₀} : ℂ) • (M_φ^ρ ∘L (Λ_{χ₀} ⊗ R_{χ₀})(f (Φ ∘ s)⁻¹) ∘L W_φ^ρ)` whenever
`f (Φ ∘ s)⁻¹ ∈ L¹(G ⧸ H, ν)` and `Φ ∘ s ≠ 0` almost everywhere on `support f`. -/
theorem relativeConvL1Op_eq_modFormalDegree_smul_contravariant_modConjRegular
    (hsq : IsModSquareIntegrable ρ s₀ μ₀) (huni₀ : IsUnimodularGroup (G ⧸ Z₀))
    (hirr : ρ.IsIrreducibleUnitary) (hcont : ρ.IsStronglyContinuous)
    (hs₀_cont : Continuous s₀) (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀))
    {χ₀ : Z₀ →* ℂ} (hχ₀ : IsUnitaryChar χ₀)
    (hχ₀_conj : ∀ (g : G) (z : Z₀), χ₀ ⟨g * (z : G) * g⁻¹, hN.conj_mem z z.2 g⟩ = χ₀ z)
    (hρ_Z : ∀ z : Z₀, ρ z = star (χ₀ z) • ContinuousLinearMap.id ℂ V)
    {H : Subgroup G} {s : G ⧸ H → G} (hs_cont : Continuous s)
    (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H))
    (ν : Measure (G ⧸ H)) [ν.InnerRegularCompactLTTop]
    {φ : V} (hφ : IsModSquareIntegrableVector ρ s₀ μ₀ φ) {f : G ⧸ H → ℂ}
    (hfΦ : Integrable (fun x ↦ f x * (diagonalWavelet ρ hirr.2.1 hcont φ (s x))⁻¹) ν)
    (hΦ_ne : ∀ᵐ x ∂ν, f x ≠ 0 → diagonalWavelet ρ hirr.2.1 hcont φ (s x) ≠ 0) :
    relativeConvL1Op ρ hirr.2.1 hcont hs_cont hs_inv ν
        ((integrable_of_integrable_mul_diagonalWavelet_comp_inv ρ hirr.2.1 hcont hs_cont φ
          hfΦ hΦ_ne).toL1 f) =
      (hsq.modFormalDegree hs₀_cont hs₀_inv hχ₀ hρ_Z huni₀ hirr hcont : ℂ) •
        (modContravariantTransformL2 ρ hφ ∘L
          relativeConvL1Op (modConjRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀)
            (isUnitary_modConjRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀)
            (isStronglyContinuous_modConjRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀)
            hs_cont hs_inv ν (hfΦ.toL1 _) ∘L
          modWaveletTransformL2 ρ hφ) := by
  let d : ℂ := hsq.modFormalDegree hs₀_cont hs₀_inv hχ₀ hρ_Z huni₀ hirr hcont
  let M : Lp ℂ 2 μ₀ →L[ℂ] V := d • modContravariantTransformL2 ρ hφ
  let W : V →L[ℂ] Lp ℂ 2 μ₀ := modWaveletTransformL2 ρ hφ
  ext v; rw [relativeConvL1Op_toL1 ρ hirr.2.1 hcont hs_cont hs_inv ν]
  have hR : ((d • (modContravariantTransformL2 ρ hφ ∘L
        relativeConvL1Op (modConjRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀)
          (isUnitary_modConjRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀)
          (isStronglyContinuous_modConjRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀)
          hs_cont hs_inv ν (hfΦ.toL1 _) ∘L W)) v) =
      M (∫ x, (f x * (diagonalWavelet ρ hirr.2.1 hcont φ (s x))⁻¹) •
        modConjRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀ (s x) (W v) ∂ν) := by
    simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply,
      relativeConvL1Op_toL1 (modConjRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀)
        _ _ hs_cont hs_inv ν hfΦ (W v), M]
    rfl
  rw [hR]
  have hint := integrable_smul_section_orbit_mod
    (isStronglyContinuous_modConjRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀)
    (isUnitary_modConjRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀).norm_le_one
    hs_cont hs_inv hfΦ (W v)
  refine (integral_congr_ae ?_).trans (M.integral_comp_comm hint)
  filter_upwards [hΦ_ne] with x hx
  have hfac := congrArg (· v)
    (hsq.diagonalWavelet_smul_eq_modFormalDegree_smul_contravariant_modConjRegular
      huni₀ hirr hcont hs₀_cont hs₀_inv hχ₀ hχ₀_conj hρ_Z hφ (s x))
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply] at hfac
  rw [map_smul]
  change f x • ρ (s x) v = (f x * (diagonalWavelet ρ hirr.2.1 hcont φ (s x))⁻¹) •
    (d • modContravariantTransformL2 ρ hφ
      (modConjRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀ (s x) (W v)))
  rw [← hfac, smul_smul]
  by_cases hf0 : f x = 0
  · simp [hf0]
  · rw [inv_mul_cancel_right₀ (hx hf0)]

private theorem norm_modWaveletTransformL2_unit
    (hsq : IsModSquareIntegrable ρ s₀ μ₀) (huni₀ : IsUnimodularGroup (G ⧸ Z₀))
    (hirr : ρ.IsIrreducibleUnitary) (hcont : ρ.IsStronglyContinuous)
    (hs₀_cont : Continuous s₀) (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀))
    {χ₀ : Z₀ →* ℂ} (hχ₀ : IsUnitaryChar χ₀)
    (hρ_Z : ∀ z : Z₀, ρ z = star (χ₀ z) • ContinuousLinearMap.id ℂ V)
    {φ : V} (hφ_norm : ‖φ‖ = 1) (v : V) :
    ‖modWaveletTransformL2 ρ
        (hsq.isModSquareIntegrableVector hs₀_cont hs₀_inv hχ₀ hρ_Z huni₀ hirr hcont φ) v‖ =
      (Real.sqrt (hsq.modFormalDegree hs₀_cont hs₀_inv hχ₀ hρ_Z huni₀ hirr hcont))⁻¹ * ‖v‖ := by
  let hφ := hsq.isModSquareIntegrableVector hs₀_cont hs₀_inv hχ₀ hρ_Z huni₀ hirr hcont φ
  let d := hsq.modFormalDegree hs₀_cont hs₀_inv hχ₀ hρ_Z huni₀ hirr hcont
  have hd_pos : 0 < d := hsq.modFormalDegree_pos hs₀_cont hs₀_inv hχ₀ hρ_Z huni₀ hirr hcont
  have hinner := hsq.inner_modWaveletTransformL2 hs₀_cont hs₀_inv hχ₀ hρ_Z huni₀ hirr hcont
    hφ hφ v v
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    hφ_norm, one_pow, Complex.ofReal_one, mul_one, ← Complex.ofReal_mul] at hinner
  have hsq_eq : ‖modWaveletTransformL2 ρ hφ v‖ ^ 2 = ((Real.sqrt d)⁻¹ * ‖v‖) ^ 2 := by
    rw [Complex.ofReal_injective hinner, mul_pow, inv_pow, Real.sq_sqrt hd_pos.le]
  have hnn : 0 ≤ (Real.sqrt d)⁻¹ * ‖v‖ :=
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg d)) (norm_nonneg v)
  nlinarith [norm_nonneg (modWaveletTransformL2 ρ hφ v),
    sq_nonneg (‖modWaveletTransformL2 ρ hφ v‖ - (Real.sqrt d)⁻¹ * ‖v‖)]

private theorem norm_modFormalDegree_smul_contravariant_comp_wavelet_le
    (hsq : IsModSquareIntegrable ρ s₀ μ₀) (huni₀ : IsUnimodularGroup (G ⧸ Z₀))
    (hirr : ρ.IsIrreducibleUnitary) (hcont : ρ.IsStronglyContinuous)
    (hs₀_cont : Continuous s₀) (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀))
    {χ₀ : Z₀ →* ℂ} (hχ₀ : IsUnitaryChar χ₀)
    (hρ_Z : ∀ z : Z₀, ρ z = star (χ₀ z) • ContinuousLinearMap.id ℂ V)
    {φ : V} (hφ_norm : ‖φ‖ = 1) (T : Lp ℂ 2 μ₀ →L[ℂ] Lp ℂ 2 μ₀) :
    ‖(hsq.modFormalDegree hs₀_cont hs₀_inv hχ₀ hρ_Z huni₀ hirr hcont : ℂ) •
        (modContravariantTransformL2 ρ
            (hsq.isModSquareIntegrableVector hs₀_cont hs₀_inv hχ₀ hρ_Z huni₀ hirr hcont φ) ∘L
          T ∘L
          modWaveletTransformL2 ρ
            (hsq.isModSquareIntegrableVector hs₀_cont hs₀_inv hχ₀ hρ_Z huni₀ hirr hcont φ))‖ ≤
      ‖T.comp (LinearMap.range
        (modWaveletTransformL2 ρ
            (hsq.isModSquareIntegrableVector hs₀_cont hs₀_inv hχ₀ hρ_Z huni₀ hirr hcont φ) :
          V →ₗ[ℂ] Lp ℂ 2 μ₀)).subtypeL‖ := by
  let hφ := hsq.isModSquareIntegrableVector hs₀_cont hs₀_inv hχ₀ hρ_Z huni₀ hirr hcont φ
  let W := modWaveletTransformL2 ρ hφ
  let M := modContravariantTransformL2 ρ hφ
  let R := LinearMap.range (W : V →ₗ[ℂ] Lp ℂ 2 μ₀)
  let d := hsq.modFormalDegree hs₀_cont hs₀_inv hχ₀ hρ_Z huni₀ hirr hcont
  have hd_pos : 0 < d := hsq.modFormalDegree_pos hs₀_cont hs₀_inv hχ₀ hρ_Z huni₀ hirr hcont
  have hW_norm : ‖W‖ ≤ (Real.sqrt d)⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (Real.sqrt_nonneg d)) fun v ↦
      (hsq.norm_modWaveletTransformL2_unit huni₀ hirr hcont hs₀_cont hs₀_inv hχ₀ hρ_Z hφ_norm v).le
  have hM_norm : ‖M‖ ≤ (Real.sqrt d)⁻¹ := by
    dsimp only [M]; rw [modContravariantTransformL2_def ρ hφ, ContinuousLinearMap.adjoint.norm_map]
    exact hW_norm
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (T.comp R.subtypeL)) fun v ↦ ?_
  let u : R := ⟨W v, LinearMap.mem_range_self _ v⟩
  have hu_norm : ‖u‖ = (Real.sqrt d)⁻¹ * ‖v‖ :=
    hsq.norm_modWaveletTransformL2_unit huni₀ hirr hcont hs₀_cont hs₀_inv hχ₀ hρ_Z hφ_norm v
  have hTu : T (W v) = (T.comp R.subtypeL) u := rfl
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply]
  change ‖(d : ℂ) • M (T (W v))‖ ≤ ‖T.comp R.subtypeL‖ * ‖v‖
  rw [hTu, norm_smul, Complex.norm_of_nonneg hd_pos.le]
  calc
    d * ‖M ((T.comp R.subtypeL) u)‖
        ≤ d * (‖M‖ * ‖(T.comp R.subtypeL) u‖) := by gcongr; exact M.le_opNorm _
    _ ≤ d * ((Real.sqrt d)⁻¹ * (‖T.comp R.subtypeL‖ * ‖u‖)) := by
        gcongr; exact (T.comp R.subtypeL).le_opNorm u
    _ = (d * ((Real.sqrt d)⁻¹ * (Real.sqrt d)⁻¹)) * ‖T.comp R.subtypeL‖ * ‖v‖ := by
        rw [hu_norm]; ring
    _ = ‖T.comp R.subtypeL‖ * ‖v‖ := by
        rw [← mul_inv, Real.mul_self_sqrt hd_pos.le, mul_inv_cancel₀ hd_pos.ne', one_mul]

/-- **Image-Restricted Modulo-`Z₀` Wavelet Norm Bound for `relativeConvL1Op`**: when `‖φ‖ = 1`,
`‖ρ(f)‖` is bounded by the operator norm of `(Λ_{χ₀} ⊗ R_{χ₀})(f (Φ ∘ s)⁻¹)` restricted to the
range of `W_φ^ρ`. -/
theorem norm_relativeConvL1Op_le_modConjRegular_restrict_range
    (hsq : IsModSquareIntegrable ρ s₀ μ₀) (huni₀ : IsUnimodularGroup (G ⧸ Z₀))
    (hirr : ρ.IsIrreducibleUnitary) (hcont : ρ.IsStronglyContinuous)
    (hs₀_cont : Continuous s₀) (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀))
    {χ₀ : Z₀ →* ℂ} (hχ₀ : IsUnitaryChar χ₀)
    (hχ₀_conj : ∀ (g : G) (z : Z₀), χ₀ ⟨g * (z : G) * g⁻¹, hN.conj_mem z z.2 g⟩ = χ₀ z)
    (hρ_Z : ∀ z : Z₀, ρ z = star (χ₀ z) • ContinuousLinearMap.id ℂ V)
    {H : Subgroup G} {s : G ⧸ H → G} (hs_cont : Continuous s)
    (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H))
    (ν : Measure (G ⧸ H)) [ν.InnerRegularCompactLTTop] {φ : V} (hφ_norm : ‖φ‖ = 1)
    {f : G ⧸ H → ℂ}
    (hfΦ : Integrable (fun x ↦ f x * (diagonalWavelet ρ hirr.2.1 hcont φ (s x))⁻¹) ν)
    (hΦ_ne : ∀ᵐ x ∂ν, f x ≠ 0 → diagonalWavelet ρ hirr.2.1 hcont φ (s x) ≠ 0) :
    ‖relativeConvL1Op ρ hirr.2.1 hcont hs_cont hs_inv ν
        ((integrable_of_integrable_mul_diagonalWavelet_comp_inv ρ hirr.2.1 hcont hs_cont φ
          hfΦ hΦ_ne).toL1 f)‖ ≤
      ‖(relativeConvL1Op (modConjRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀)
          (isUnitary_modConjRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀)
          (isStronglyContinuous_modConjRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀)
          hs_cont hs_inv ν (hfΦ.toL1 _)).comp
        (LinearMap.range (modWaveletTransformL2 ρ
          (hsq.isModSquareIntegrableVector hs₀_cont hs₀_inv hχ₀ hρ_Z huni₀ hirr hcont φ) :
          V →ₗ[ℂ] Lp ℂ 2 μ₀)).subtypeL‖ := by
  rw [hsq.relativeConvL1Op_eq_modFormalDegree_smul_contravariant_modConjRegular
    huni₀ hirr hcont hs₀_cont hs₀_inv hχ₀ hχ₀_conj hρ_Z hs_cont hs_inv ν
    (hsq.isModSquareIntegrableVector hs₀_cont hs₀_inv hχ₀ hρ_Z huni₀ hirr hcont φ) hfΦ hΦ_ne]
  exact hsq.norm_modFormalDegree_smul_contravariant_comp_wavelet_le huni₀ hirr hcont
    hs₀_cont hs₀_inv hχ₀ hρ_Z hφ_norm _

/-- **Full-$L^2$ Modulo-`Z₀` Wavelet Norm Bound for `relativeConvL1Op`**:
`‖ρ(f)‖ ≤ ‖(Λ_{χ₀} ⊗ R_{χ₀})(f (Φ ∘ s)⁻¹)‖` on `Lp ℂ 2 μ₀` for any unit vector `φ` (`‖φ‖ = 1`). -/
theorem norm_relativeConvL1Op_le_modConjRegular
    (hsq : IsModSquareIntegrable ρ s₀ μ₀) (huni₀ : IsUnimodularGroup (G ⧸ Z₀))
    (hirr : ρ.IsIrreducibleUnitary) (hcont : ρ.IsStronglyContinuous)
    (hs₀_cont : Continuous s₀) (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀))
    {χ₀ : Z₀ →* ℂ} (hχ₀ : IsUnitaryChar χ₀)
    (hχ₀_conj : ∀ (g : G) (z : Z₀), χ₀ ⟨g * (z : G) * g⁻¹, hN.conj_mem z z.2 g⟩ = χ₀ z)
    (hρ_Z : ∀ z : Z₀, ρ z = star (χ₀ z) • ContinuousLinearMap.id ℂ V)
    {H : Subgroup G} {s : G ⧸ H → G} (hs_cont : Continuous s)
    (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H))
    (ν : Measure (G ⧸ H)) [ν.InnerRegularCompactLTTop] {φ : V} (hφ_norm : ‖φ‖ = 1)
    {f : G ⧸ H → ℂ}
    (hfΦ : Integrable (fun x ↦ f x * (diagonalWavelet ρ hirr.2.1 hcont φ (s x))⁻¹) ν)
    (hΦ_ne : ∀ᵐ x ∂ν, f x ≠ 0 → diagonalWavelet ρ hirr.2.1 hcont φ (s x) ≠ 0) :
    ‖relativeConvL1Op ρ hirr.2.1 hcont hs_cont hs_inv ν
        ((integrable_of_integrable_mul_diagonalWavelet_comp_inv ρ hirr.2.1 hcont hs_cont φ
          hfΦ hΦ_ne).toL1 f)‖ ≤
      ‖relativeConvL1Op (modConjRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀)
          (isUnitary_modConjRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀)
          (isStronglyContinuous_modConjRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀)
          hs_cont hs_inv ν (hfΦ.toL1 _)‖ :=
  (hsq.norm_relativeConvL1Op_le_modConjRegular_restrict_range huni₀ hirr hcont hs₀_cont hs₀_inv
    hχ₀ hχ₀_conj hρ_Z hs_cont hs_inv ν hφ_norm hfΦ hΦ_ne).trans (norm_comp_subtypeL_le _ _)

/-- Support-bounded full-$L^2$ modulo-`Z₀` wavelet norm bound for `relativeConvL1Op`. -/
theorem norm_relativeConvL1Op_le_modConjRegular_of_bounded_support
    (hsq : IsModSquareIntegrable ρ s₀ μ₀) (huni₀ : IsUnimodularGroup (G ⧸ Z₀))
    (hirr : ρ.IsIrreducibleUnitary) (hcont : ρ.IsStronglyContinuous)
    (hs₀_cont : Continuous s₀) (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀))
    {χ₀ : Z₀ →* ℂ} (hχ₀ : IsUnitaryChar χ₀)
    (hχ₀_conj : ∀ (g : G) (z : Z₀), χ₀ ⟨g * (z : G) * g⁻¹, hN.conj_mem z z.2 g⟩ = χ₀ z)
    (hρ_Z : ∀ z : Z₀, ρ z = star (χ₀ z) • ContinuousLinearMap.id ℂ V)
    {H : Subgroup G} {s : G ⧸ H → G} (hs_cont : Continuous s)
    (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H))
    (ν : Measure (G ⧸ H)) [ν.InnerRegularCompactLTTop] {φ : V} (hφ_norm : ‖φ‖ = 1)
    {f : G ⧸ H → ℂ} (hf : Integrable f ν)
    (hΦ_bdd : ∃ M : ℝ, ∀ x ∈ support f, diagonalWavelet ρ hirr.2.1 hcont φ (s x) ≠ 0 ∧
      ‖(diagonalWavelet ρ hirr.2.1 hcont φ (s x))⁻¹‖ ≤ M) :
    ‖relativeConvL1Op ρ hirr.2.1 hcont hs_cont hs_inv ν (hf.toL1 f)‖ ≤
      ‖relativeConvL1Op (modConjRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀)
          (isUnitary_modConjRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀)
          (isStronglyContinuous_modConjRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀)
          hs_cont hs_inv ν
          ((integrable_mul_diagonalWavelet_comp_inv_of_bounded_on_support ρ hirr.2.1 hcont
            hs_cont φ hf hΦ_bdd).toL1 _)‖ := by
  obtain ⟨M, hM⟩ := hΦ_bdd
  exact hsq.norm_relativeConvL1Op_le_modConjRegular huni₀ hirr hcont hs₀_cont hs₀_inv hχ₀ hχ₀_conj
    hρ_Z hs_cont hs_inv ν hφ_norm
    (integrable_mul_diagonalWavelet_comp_inv_of_bounded_on_support ρ hirr.2.1 hcont hs_cont φ hf
      ⟨M, hM⟩)
    (Filter.Eventually.of_forall fun x hx ↦ (hM x hx).1)

/-- Global-boundedness full-$L^2$ modulo-`Z₀` wavelet norm bound for `relativeConvL1Op`. -/
theorem norm_relativeConvL1Op_le_modConjRegular_of_bounded
    (hsq : IsModSquareIntegrable ρ s₀ μ₀) (huni₀ : IsUnimodularGroup (G ⧸ Z₀))
    (hirr : ρ.IsIrreducibleUnitary) (hcont : ρ.IsStronglyContinuous)
    (hs₀_cont : Continuous s₀) (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀))
    {χ₀ : Z₀ →* ℂ} (hχ₀ : IsUnitaryChar χ₀)
    (hχ₀_conj : ∀ (g : G) (z : Z₀), χ₀ ⟨g * (z : G) * g⁻¹, hN.conj_mem z z.2 g⟩ = χ₀ z)
    (hρ_Z : ∀ z : Z₀, ρ z = star (χ₀ z) • ContinuousLinearMap.id ℂ V)
    {H : Subgroup G} {s : G ⧸ H → G} (hs_cont : Continuous s)
    (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H))
    (ν : Measure (G ⧸ H)) [ν.InnerRegularCompactLTTop] {φ : V} (hφ_norm : ‖φ‖ = 1)
    {f : G ⧸ H → ℂ} (hf : Integrable f ν)
    (hΦ_bdd : ∃ M : ℝ, ∀ x : G ⧸ H, diagonalWavelet ρ hirr.2.1 hcont φ (s x) ≠ 0 ∧
      ‖(diagonalWavelet ρ hirr.2.1 hcont φ (s x))⁻¹‖ ≤ M) :
    ‖relativeConvL1Op ρ hirr.2.1 hcont hs_cont hs_inv ν (hf.toL1 f)‖ ≤
      ‖relativeConvL1Op (modConjRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀)
          (isUnitary_modConjRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀)
          (isStronglyContinuous_modConjRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀)
          hs_cont hs_inv ν
          ((integrable_mul_diagonalWavelet_comp_inv_of_bounded_on_support ρ hirr.2.1 hcont
            hs_cont φ hf (let ⟨M, hM⟩ := hΦ_bdd; ⟨M, fun x _ ↦ hM x⟩)).toL1 _)‖ :=
  let ⟨M, hM⟩ := hΦ_bdd
  hsq.norm_relativeConvL1Op_le_modConjRegular_of_bounded_support huni₀ hirr hcont hs₀_cont hs₀_inv
    hχ₀ hχ₀_conj hρ_Z hs_cont hs_inv ν hφ_norm hf ⟨M, fun x _ ↦ hM x⟩

end IsModSquareIntegrable

end ModWaveletNormEstimation

/-! ### Modulo-`Z₀` isotropic transform operator-norm bounds -/

section ModParenTransformBound

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [FirstCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

omit [FirstCountableTopology G] in
private theorem modConjRegularRep_section_modWaveletTransformL2_ae
    {ρ : ContRepresentation ℂ G V}
    {Z₀ : Subgroup G} [hN : Z₀.Normal] {s₀ : G ⧸ Z₀ → G}
    (hs₀_cont : Continuous s₀) (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀))
    {χ₀ : Z₀ →* ℂ} (hχ₀ : IsUnitaryChar χ₀)
    (hχ₀_conj : ∀ (g : G) (z : Z₀), χ₀ ⟨g * (z : G) * g⁻¹, hN.conj_mem z z.2 g⟩ = χ₀ z)
    {μ₀ : Measure (G ⧸ Z₀)} [μ₀.IsHaarMeasure] [μ₀.Regular] (huni₀ : IsUnimodularGroup (G ⧸ Z₀))
    {H : Subgroup G} {s : G ⧸ H → G} (hs : IsComplementedCommutatorSection H s)
    (hZ₀_H : Z₀ ≤ H) {χ : H →* ℂ}
    (hχ_eq : χ₀ = χ.comp (Subgroup.inclusion hZ₀_H))
    (hρ_H : ∀ h : H, ρ h = star (χ h) • ContinuousLinearMap.id ℂ V)
    {φ : V} (hφ : IsModSquareIntegrableVector ρ s₀ μ₀ φ) (x : G ⧸ H) (v : V) :
    (modConjRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀ (s x)
        (modWaveletTransformL2 ρ hφ v) : G ⧸ Z₀ → ℂ) =ᵐ[μ₀]
      fun q ↦ χ (conjCosetDefect hs x (s₀ q)) * modWaveletTransformL2 ρ hφ v q := by
  have : BorelSpace (G ⧸ Z₀) := borelSpace_of_continuous_rightInverse hs₀_cont hs₀_inv
  have hqmp : QuasiMeasurePreserving
      (fun q : G ⧸ Z₀ ↦ (s x : G ⧸ Z₀)⁻¹ * q * (s x : G ⧸ Z₀)) μ₀ μ₀ := by
    have hfun : (fun q : G ⧸ Z₀ ↦ (s x : G ⧸ Z₀)⁻¹ * q * (s x : G ⧸ Z₀)) =
        (fun q : G ⧸ Z₀ ↦ q * (s x : G ⧸ Z₀)) ∘ (fun q : G ⧸ Z₀ ↦ (s x : G ⧸ Z₀)⁻¹ * q) := rfl
    rw [hfun]
    exact (Measure.quasiMeasurePreserving_mul_right_of_regular μ₀ (s x : G ⧸ Z₀)).comp
      (measurePreserving_mul_left μ₀ (s x : G ⧸ Z₀)⁻¹).quasiMeasurePreserving
  filter_upwards [
    coeFn_modConjRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀ (s x)
      (modWaveletTransformL2 ρ hφ v),
    hqmp.ae (coeFn_modWaveletTransformL2 ρ hφ v),
    coeFn_modWaveletTransformL2 ρ hφ v] with q h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  set q' : G ⧸ Z₀ := (s x : G ⧸ Z₀)⁻¹ * q * (s x : G ⧸ Z₀)
  let c : Z₀ := ⟨(s₀ q')⁻¹ * ((s x)⁻¹ * s₀ q * s x), conjSectionCocycle_mem hs₀_inv (s x) (s x) q⟩
  let h : H := conjCosetDefect hs x (s₀ q)
  have hfac : (s x)⁻¹ * s₀ q * s x = s₀ q' * (c : G) := by dsimp only [c]; group
  have hdef : (s₀ q)⁻¹ * (s x)⁻¹ * s₀ q * s x = (h : G) := by
    dsimp only [h]; rw [coe_conjCosetDefect]
  have hsq' : s₀ q' = s₀ q * (h : G) * (c : G)⁻¹ := by
    have h₁' : s₀ q * ((s₀ q)⁻¹ * (s x)⁻¹ * s₀ q * s x) = (s x)⁻¹ * s₀ q * s x := by group
    rw [hdef, hfac] at h₁'
    exact eq_mul_inv_iff_mul_eq.mpr h₁'.symm
  have hχ₀_c : χ₀ c = χ (Subgroup.inclusion hZ₀_H c) := by rw [hχ_eq, MonoidHom.comp_apply]
  have hprod : χ (Subgroup.inclusion hZ₀_H c) * χ (h * (Subgroup.inclusion hZ₀_H c)⁻¹) = χ h := by
    have hne : χ (Subgroup.inclusion hZ₀_H c) ≠ 0 := by
      intro h0
      have h1 : ‖χ₀ c‖ = 1 := ((isUnitaryChar_iff χ₀).mp hχ₀).2 c
      rw [hχ₀_c, h0, norm_zero] at h1; exact zero_ne_one h1
    rw [map_mul, map_inv, mul_comm (χ h), ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  have hin : ⟪ρ (s₀ q') φ, v⟫_ℂ = χ (h * (Subgroup.inclusion hZ₀_H c)⁻¹) * ⟪ρ (s₀ q) φ, v⟫_ℂ := by
    have hmul_eq : s₀ q' = s₀ q * ((h * (Subgroup.inclusion hZ₀_H c)⁻¹ : H) : G) := by
      simpa [Subgroup.coe_mul, InvMemClass.coe_inv, mul_assoc] using hsq'
    rw [hmul_eq, map_mul, mul_apply_eq_comp, hρ_H, _root_.smul_apply,
      ContinuousLinearMap.id_apply, map_smul, inner_smul_left, RCLike.star_def,
      starRingEnd_self_apply]
  rw [hin, ← mul_assoc, hχ₀_c, hprod]

private theorem modConjRegularRep_relativeConvL1Op_modWaveletTransformL2_eq
    {ρ : ContRepresentation ℂ G V}
    {Z₀ : Subgroup G} [hN : Z₀.Normal] {s₀ : G ⧸ Z₀ → G}
    (hs₀_cont : Continuous s₀) (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀))
    {χ₀ : Z₀ →* ℂ} (hχ₀ : IsUnitaryChar χ₀)
    (hχ₀_conj : ∀ (g : G) (z : Z₀), χ₀ ⟨g * (z : G) * g⁻¹, hN.conj_mem z z.2 g⟩ = χ₀ z)
    {μ₀ : Measure (G ⧸ Z₀)} [μ₀.IsHaarMeasure] [μ₀.Regular] (huni₀ : IsUnimodularGroup (G ⧸ Z₀))
    {H : Subgroup G} {s : G ⧸ H → G} (hs : IsComplementedCommutatorSection H s)
    (hZ₀_H : Z₀ ≤ H) {χ : H →* ℂ} (hχ : IsUnitaryChar χ)
    (hχ_eq : χ₀ = χ.comp (Subgroup.inclusion hZ₀_H))
    (hρ_H : ∀ h : H, ρ h = star (χ h) • ContinuousLinearMap.id ℂ V)
    (ν : Measure (G ⧸ H)) [ν.InnerRegularCompactLTTop] (k : G ⧸ H →₁[ν] ℂ)
    {φ : V} (hφ : IsModSquareIntegrableVector ρ s₀ μ₀ φ) (v : V) :
    ∃ hmem : MemLp
        (fun q ↦ parenTransformBCF hs hχ ν k (s₀ q) * modWaveletTransformL2 ρ hφ v q) 2 μ₀,
      relativeConvL1Op (modConjRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀)
          (isUnitary_modConjRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀)
          (isStronglyContinuous_modConjRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀)
          hs.continuous hs.rightInverse ν k (modWaveletTransformL2 ρ hφ v) =
        hmem.toLp
          (fun q ↦ parenTransformBCF hs hχ ν k (s₀ q) * modWaveletTransformL2 ρ hφ v q) := by
  have : R1Space (G ⧸ Z₀) := r1Space_of_continuous_rightInverse hs₀_cont hs₀_inv
  have : BorelSpace (G ⧸ Z₀) := borelSpace_of_continuous_rightInverse hs₀_cont hs₀_inv
  have : R1Space (G ⧸ H) := r1Space_of_continuous_rightInverse hs.continuous hs.rightInverse
  have : BorelSpace (G ⧸ H) := borelSpace_of_continuous_rightInverse hs.continuous hs.rightInverse
  obtain ⟨hχ_cont, hχ_norm⟩ := (isUnitaryChar_iff χ).mp hχ
  let F := modWaveletTransformL2 ρ hφ v
  let B := parenTransformBCF hs hχ ν k
  have hmem : MemLp (fun q ↦ B (s₀ q) * F q) 2 μ₀ :=
    ((Lp.memLp F).norm.const_mul ‖B‖).mono'
      ((B.continuous.comp hs₀_cont).aestronglyMeasurable.mul (Lp.aestronglyMeasurable F))
      (Filter.Eventually.of_forall fun q ↦ by rw [norm_mul]; gcongr; exact B.norm_coe_le_norm _)
  refine ⟨hmem, ext_inner_left ℂ fun Ψ ↦ ?_⟩
  rw [inner_relativeConvL1Op_apply (modConjRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀)
    (isUnitary_modConjRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀)
    (isStronglyContinuous_modConjRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀)
    hs.continuous hs.rightInverse ν k Ψ F]
  have hL : ∫ x, k x *
        ⟪Ψ, modConjRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀ (s x) F⟫_ℂ ∂ν =
      ∫ x, k x * (∫ q, (conj (Ψ q) * F q) * χ (conjCosetDefect hs x (s₀ q)) ∂μ₀) ∂ν := by
    congr 1 with x; congr 1; rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [modConjRegularRep_section_modWaveletTransformL2_ae hs₀_cont hs₀_inv hχ₀
      hχ₀_conj huni₀ hs hZ₀_H hχ_eq hρ_H hφ x v] with q hq
    rw [RCLike.inner_apply, hq]; ring
  have hR : ⟪Ψ, hmem.toLp (fun q ↦ B (s₀ q) * F q)⟫_ℂ =
      ∫ q, (conj (Ψ q) * F q) * (∫ x, k x * χ (conjCosetDefect hs x (s₀ q)) ∂ν) ∂μ₀ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with q hq
    rw [RCLike.inner_apply, hq]
    dsimp only [B]
    rw [parenTransformBCF_apply]
    ring
  have hw_int : Integrable (fun q ↦ conj (Ψ q) * F q) μ₀ :=
    (L2.integrable_inner (𝕜 := ℂ) Ψ F).congr (Filter.Eventually.of_forall fun q ↦ by
      dsimp only; rw [RCLike.inner_apply]; ring)
  rw [hL, hR]
  have hcont_θ : Continuous fun p : (G ⧸ H) × (G ⧸ Z₀) ↦ χ (conjCosetDefect hs p.1 (s₀ p.2)) :=
    hχ_cont.comp ((continuous_conjCosetDefect hs).comp
      (continuous_fst.prodMk (hs₀_cont.comp continuous_snd)))
  exact integral_mul_integral_mul_cont_swap (L1.integrable_coeFn k) hw_int hcont_θ
    (fun p ↦ (hχ_norm _).le)

private theorem norm_modConjRegularRep_relativeConvL1Op_restrict_le_parenTransformBCF
    {ρ : ContRepresentation ℂ G V}
    {Z₀ : Subgroup G} [hN : Z₀.Normal] {s₀ : G ⧸ Z₀ → G}
    (hs₀_cont : Continuous s₀) (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀))
    {χ₀ : Z₀ →* ℂ} (hχ₀ : IsUnitaryChar χ₀)
    (hχ₀_conj : ∀ (g : G) (z : Z₀), χ₀ ⟨g * (z : G) * g⁻¹, hN.conj_mem z z.2 g⟩ = χ₀ z)
    {μ₀ : Measure (G ⧸ Z₀)} [μ₀.IsHaarMeasure] [μ₀.Regular] (huni₀ : IsUnimodularGroup (G ⧸ Z₀))
    {H : Subgroup G} {s : G ⧸ H → G} (hs : IsComplementedCommutatorSection H s)
    (hZ₀_H : Z₀ ≤ H) {χ : H →* ℂ} (hχ : IsUnitaryChar χ)
    (hχ_eq : χ₀ = χ.comp (Subgroup.inclusion hZ₀_H))
    (hρ_H : ∀ h : H, ρ h = star (χ h) • ContinuousLinearMap.id ℂ V)
    (ν : Measure (G ⧸ H)) [ν.InnerRegularCompactLTTop] (k : G ⧸ H →₁[ν] ℂ)
    {φ : V} (hφ : IsModSquareIntegrableVector ρ s₀ μ₀ φ) :
    ‖(relativeConvL1Op (modConjRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀)
        (isUnitary_modConjRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀)
        (isStronglyContinuous_modConjRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀)
        hs.continuous hs.rightInverse ν k).comp
      (LinearMap.range (modWaveletTransformL2 ρ hφ : V →ₗ[ℂ] Lp ℂ 2 μ₀)).subtypeL‖ ≤
      ‖parenTransformBCF hs hχ ν k‖ := by
  let B := parenTransformBCF hs hχ ν k
  let bnn : ℝ≥0 := ⟨‖B‖, norm_nonneg B⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun u ↦ ?_
  obtain ⟨v, hv⟩ := u.2
  have hu_eq : u.1 = modWaveletTransformL2 ρ hφ v := hv.symm
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, hu_eq]
  obtain ⟨hmem, heq⟩ := modConjRegularRep_relativeConvL1Op_modWaveletTransformL2_eq
    hs₀_cont hs₀_inv hχ₀ hχ₀_conj huni₀ hs hZ₀_H hχ hχ_eq hρ_H ν k hφ v
  rw [heq]
  change ‖hmem.toLp _‖ ≤ ‖B‖ * ‖(u : Lp ℂ 2 μ₀)‖
  rw [hu_eq, Lp.norm_def, Lp.norm_def]
  have heLp :
      eLpNorm (hmem.toLp _) 2 μ₀ ≤ bnn • eLpNorm (modWaveletTransformL2 ρ hφ v) 2 μ₀ := by
    refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable _) ?_ 2
    filter_upwards [hmem.coeFn_toLp] with q hq
    rw [hq, nnNorm_mul]; exact mul_le_mul' (B.norm_coe_le_norm (s₀ q)) le_rfl
  have hfin : (bnn • eLpNorm (modWaveletTransformL2 ρ hφ v) 2 μ₀) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.memLp _).eLpNorm_lt_top.ne
  refine (ENNReal.toReal_mono hfin heLp).trans_eq ?_
  rw [ENNReal.toReal_smul]; rfl

namespace IsModSquareIntegrable

variable {ρ : ContRepresentation ℂ G V} {Z₀ : Subgroup G} [hN : Z₀.Normal] {s₀ : G ⧸ Z₀ → G}
  {μ₀ : Measure (G ⧸ Z₀)} [μ₀.IsHaarMeasure] [μ₀.Regular]

/-- **Modulo-`Z₀` Isotropic Transform Norm Bound for Relative Convolutions**: when `s : G ⧸ H → G`
is a complemented commutator section, `Z₀ ≤ H` is normal in `G` with continuous section
`s₀ : G ⧸ Z₀ → G` and unimodular quotient `G ⧸ Z₀`, and `ρ` is irreducible unitary and
square-integrable modulo `Z₀` transforming on `H` by `star ∘ χ`,
`‖ρ(f)‖ ≤ ‖parenTransformBCF (f (Φ ∘ s)⁻¹)‖` for every unit vector `φ` (`‖φ‖ = 1`). -/
theorem norm_relativeConvL1Op_le_parenTransform (hsq : IsModSquareIntegrable ρ s₀ μ₀)
    (huni₀ : IsUnimodularGroup (G ⧸ Z₀)) (hirr : ρ.IsIrreducibleUnitary)
    (hcont : ρ.IsStronglyContinuous)
    (hs₀_cont : Continuous s₀) (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀))
    {H : Subgroup G} {s : G ⧸ H → G} (hs : IsComplementedCommutatorSection H s)
    (hZ₀_H : Z₀ ≤ H) {χ : H →* ℂ} (hχ : IsUnitaryChar χ)
    (hρ_H : ∀ h : H, ρ h = star (χ h) • ContinuousLinearMap.id ℂ V)
    (ν : Measure (G ⧸ H)) [ν.InnerRegularCompactLTTop] {φ : V} (hφ_norm : ‖φ‖ = 1)
    {f : G ⧸ H → ℂ}
    (hfΦ : Integrable (fun x ↦ f x * (diagonalWavelet ρ hirr.2.1 hcont φ (s x))⁻¹) ν)
    (hΦ_ne : ∀ᵐ x ∂ν, f x ≠ 0 → diagonalWavelet ρ hirr.2.1 hcont φ (s x) ≠ 0) :
    ‖relativeConvL1Op ρ hirr.2.1 hcont hs.continuous hs.rightInverse ν
        ((integrable_of_integrable_mul_diagonalWavelet_comp_inv ρ hirr.2.1 hcont hs.continuous φ
          hfΦ hΦ_ne).toL1 f)‖ ≤ ‖parenTransformBCF hs hχ ν (hfΦ.toL1 _)‖ := by
  let χ₀ : Z₀ →* ℂ := χ.comp (Subgroup.inclusion hZ₀_H)
  have hχ₀ : IsUnitaryChar χ₀ := isUnitaryChar_comp_inclusion hZ₀_H hχ
  have hρ_Z : ∀ z : Z₀, ρ z = star (χ₀ z) • ContinuousLinearMap.id ℂ V := fun z ↦ by
    change ρ ((Subgroup.inclusion hZ₀_H z : H) : G) = _
    exact hρ_H (Subgroup.inclusion hZ₀_H z)
  have hχ₀_conj : ∀ (g : G) (z : Z₀), χ₀ ⟨g * (z : G) * g⁻¹, hN.conj_mem z z.2 g⟩ = χ₀ z :=
    conj_char_eq_of_isIrreducibleUnitary hirr hρ_Z
  exact (hsq.norm_relativeConvL1Op_le_modConjRegular_restrict_range huni₀ hirr hcont hs₀_cont
    hs₀_inv hχ₀ hχ₀_conj hρ_Z hs.continuous hs.rightInverse ν hφ_norm hfΦ hΦ_ne).trans
    (norm_modConjRegularRep_relativeConvL1Op_restrict_le_parenTransformBCF hs₀_cont hs₀_inv hχ₀
      hχ₀_conj huni₀ hs hZ₀_H hχ rfl hρ_H ν (hfΦ.toL1 _)
      (hsq.isModSquareIntegrableVector hs₀_cont hs₀_inv hχ₀ hρ_Z huni₀ hirr hcont φ))

/-- Support-bounded modulo-`Z₀` isotropic transform norm bound for `relativeConvL1Op`. -/
theorem norm_relativeConvL1Op_le_parenTransform_of_bounded_support
    (hsq : IsModSquareIntegrable ρ s₀ μ₀)
    (huni₀ : IsUnimodularGroup (G ⧸ Z₀)) (hirr : ρ.IsIrreducibleUnitary)
    (hcont : ρ.IsStronglyContinuous)
    (hs₀_cont : Continuous s₀) (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀))
    {H : Subgroup G} {s : G ⧸ H → G} (hs : IsComplementedCommutatorSection H s)
    (hZ₀_H : Z₀ ≤ H) {χ : H →* ℂ} (hχ : IsUnitaryChar χ)
    (hρ_H : ∀ h : H, ρ h = star (χ h) • ContinuousLinearMap.id ℂ V)
    (ν : Measure (G ⧸ H)) [ν.InnerRegularCompactLTTop] {φ : V} (hφ_norm : ‖φ‖ = 1)
    {f : G ⧸ H → ℂ} (hf : Integrable f ν)
    (hΦ_bdd : ∃ M : ℝ, ∀ x ∈ support f, diagonalWavelet ρ hirr.2.1 hcont φ (s x) ≠ 0 ∧
      ‖(diagonalWavelet ρ hirr.2.1 hcont φ (s x))⁻¹‖ ≤ M) :
    ‖relativeConvL1Op ρ hirr.2.1 hcont hs.continuous hs.rightInverse ν (hf.toL1 f)‖ ≤
      ‖parenTransformBCF hs hχ ν
        ((integrable_mul_diagonalWavelet_comp_inv_of_bounded_on_support ρ hirr.2.1 hcont
          hs.continuous φ hf hΦ_bdd).toL1 _)‖ := by
  obtain ⟨M, hM⟩ := hΦ_bdd
  exact hsq.norm_relativeConvL1Op_le_parenTransform huni₀ hirr hcont hs₀_cont hs₀_inv hs hZ₀_H
    hχ hρ_H ν hφ_norm
    (integrable_mul_diagonalWavelet_comp_inv_of_bounded_on_support ρ hirr.2.1 hcont hs.continuous
      φ hf ⟨M, hM⟩) (Filter.Eventually.of_forall fun x hx ↦ (hM x hx).1)

/-- Global-boundedness modulo-`Z₀` isotropic transform norm bound for `relativeConvL1Op`. -/
theorem norm_relativeConvL1Op_le_parenTransform_of_bounded
    (hsq : IsModSquareIntegrable ρ s₀ μ₀)
    (huni₀ : IsUnimodularGroup (G ⧸ Z₀)) (hirr : ρ.IsIrreducibleUnitary)
    (hcont : ρ.IsStronglyContinuous)
    (hs₀_cont : Continuous s₀) (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀))
    {H : Subgroup G} {s : G ⧸ H → G} (hs : IsComplementedCommutatorSection H s)
    (hZ₀_H : Z₀ ≤ H) {χ : H →* ℂ} (hχ : IsUnitaryChar χ)
    (hρ_H : ∀ h : H, ρ h = star (χ h) • ContinuousLinearMap.id ℂ V)
    (ν : Measure (G ⧸ H)) [ν.InnerRegularCompactLTTop] {φ : V} (hφ_norm : ‖φ‖ = 1)
    {f : G ⧸ H → ℂ} (hf : Integrable f ν)
    (hΦ_bdd : ∃ M : ℝ, ∀ x : G ⧸ H, diagonalWavelet ρ hirr.2.1 hcont φ (s x) ≠ 0 ∧
      ‖(diagonalWavelet ρ hirr.2.1 hcont φ (s x))⁻¹‖ ≤ M) :
    ‖relativeConvL1Op ρ hirr.2.1 hcont hs.continuous hs.rightInverse ν (hf.toL1 f)‖ ≤
      ‖parenTransformBCF hs hχ ν
        ((integrable_mul_diagonalWavelet_comp_inv_of_bounded_on_support ρ hirr.2.1 hcont
          hs.continuous φ hf (let ⟨M, hM⟩ := hΦ_bdd; ⟨M, fun x _ ↦ hM x⟩)).toL1 _)‖ :=
  let ⟨M, hM⟩ := hΦ_bdd
  hsq.norm_relativeConvL1Op_le_parenTransform_of_bounded_support huni₀ hirr hcont hs₀_cont hs₀_inv
    hs hZ₀_H hχ hρ_H ν hφ_norm hf ⟨M, fun x _ ↦ hM x⟩

/-- Commutator-subgroup specialization of the modulo-`Z₀` isotropic transform norm bound: since any
complemented commutator section satisfies `[G, G] ≤ H`, assuming `Z₀ ≤ [G, G]` automatically yields
`Z₀ ≤ H`. -/
theorem norm_relativeConvL1Op_le_parenTransform_of_le_commutator
    (hsq : IsModSquareIntegrable ρ s₀ μ₀)
    (huni₀ : IsUnimodularGroup (G ⧸ Z₀)) (hirr : ρ.IsIrreducibleUnitary)
    (hcont : ρ.IsStronglyContinuous)
    (hs₀_cont : Continuous s₀) (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀))
    (hZ₀_comm : Z₀ ≤ commutator G)
    {H : Subgroup G} {s : G ⧸ H → G} (hs : IsComplementedCommutatorSection H s)
    {χ : H →* ℂ} (hχ : IsUnitaryChar χ)
    (hρ_H : ∀ h : H, ρ h = star (χ h) • ContinuousLinearMap.id ℂ V)
    (ν : Measure (G ⧸ H)) [ν.InnerRegularCompactLTTop] {φ : V} (hφ_norm : ‖φ‖ = 1)
    {f : G ⧸ H → ℂ} (hf : Integrable f ν)
    (hΦ_bdd : ∃ M : ℝ, ∀ x : G ⧸ H, diagonalWavelet ρ hirr.2.1 hcont φ (s x) ≠ 0 ∧
      ‖(diagonalWavelet ρ hirr.2.1 hcont φ (s x))⁻¹‖ ≤ M) :
    ‖relativeConvL1Op ρ hirr.2.1 hcont hs.continuous hs.rightInverse ν (hf.toL1 f)‖ ≤
      ‖parenTransformBCF hs hχ ν
        ((integrable_mul_diagonalWavelet_comp_inv_of_bounded_on_support ρ hirr.2.1 hcont
          hs.continuous φ hf (let ⟨M, hM⟩ := hΦ_bdd; ⟨M, fun x _ ↦ hM x⟩)).toL1 _)‖ :=
  hsq.norm_relativeConvL1Op_le_parenTransform_of_bounded huni₀ hirr hcont hs₀_cont hs₀_inv hs
    (hZ₀_comm.trans hs.commutator_le) hχ hρ_H ν hφ_norm hf hΦ_bdd

end IsModSquareIntegrable

end ModParenTransformBound

end Papers.arxiv_1307_3882
