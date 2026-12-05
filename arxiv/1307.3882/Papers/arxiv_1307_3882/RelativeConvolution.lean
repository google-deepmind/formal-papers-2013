module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kisil, "Boundedness of Relative
Convolutions on Nilpotent Lie Groups", arXiv:1307.3882 (v1), https://arxiv.org/abs/1307.3882
(Zb. Pr. Inst. Mat. NAN Ukr., 10(2013), N 4-5, pp. 185-189). Original paper copyright (c) 2013
V.V. Kisil, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_1307_3882.ComplementedCommutator
public import Papers.arxiv_1307_3882.GodementSchur

/-!
# Relative Convolutions and Wavelet Operator-Norm Bounds

This module formalizes Banach-space and unitary relative convolution operators along continuous
coset sections, operator-norm invariance under intertwining unitary equivalences, and wavelet
conjugation-regular factorizations and operator-norm bounds from Sections 2 and 3 of Vladimir V.
Kisil, *Boundedness of Relative Convolutions on Nilpotent Lie Groups*, `arXiv:1307.3882v1`, under
standard Lean axioms.

## Main declarations

* `banachRelativeConvL1Op`, `relativeConvL1Op`, `norm_banachRelativeConvL1Op_le_of_bound`,
  `norm_relativeConvL1Op_le`, `inner_relativeConvL1Op_apply`: Banach and unitary relative
  convolutions $\rho(k)v = \int_{G/H} k(x)\rho(s(x))v\, d\nu(x)$ along $s : G / H \to G$.
* `diagonalWavelet_map_unitary_eq`, `intertwine_integratedL1Op`,
  `norm_integratedL1Op_eq_of_intertwine`, `norm_integratedL1Op_eq_of_isUnitarilyEquiv`,
  `intertwine_relativeConvL1Op`, `norm_relativeConvL1Op_eq_of_intertwine`,
  `norm_relativeConvL1Op_eq_of_isUnitarilyEquiv`: invariance under unitary equivalences.
* `integrable_of_integrable_mul_diagonalWavelet_inv`,
  `integrable_of_integrable_mul_diagonalWavelet_comp_inv`,
  `integrable_mul_diagonalWavelet_inv_of_bounded_on_support`,
  `integrable_mul_diagonalWavelet_comp_inv_of_bounded_on_support`, `norm_comp_subtypeL_le`.
* `IsSquareIntegrable.diagonalWavelet_smul_eq_formalDegree_smul_contravariant_conjRegular`,
  `IsSquareIntegrable.integratedL1Op_eq_formalDegree_smul_contravariant_conjRegular`,
  `IsSquareIntegrable.relativeConvL1Op_eq_formalDegree_smul_contravariant_conjRegular`,
  `IsSquareIntegrable.norm_integratedL1Op_le_conjRegular_restrict_range`,
  `IsSquareIntegrable.norm_integratedL1Op_le_conjRegular`,
  `IsSquareIntegrable.norm_relativeConvL1Op_le_conjRegular_restrict_range`,
  `IsSquareIntegrable.norm_relativeConvL1Op_le_conjRegular`.

## Source correspondence

* Section 2, Eq. (7) (lines 264–276 of `nilpotent-boundedness-howe.tex`): `banachRelativeConvL1Op`,
  `relativeConvL1Op`, `norm_relativeConvL1Op_le`, `inner_relativeConvL1Op_apply`,
  `norm_integratedL1Op_eq_of_isUnitarilyEquiv`, `norm_relativeConvL1Op_eq_of_isUnitarilyEquiv`.
* Section 3, Lemma 1, Eq. (8) (lines 291–325):
  `IsSquareIntegrable.diagonalWavelet_smul_eq_formalDegree_smul_contravariant_conjRegular`,
  `IsSquareIntegrable.integratedL1Op_eq_formalDegree_smul_contravariant_conjRegular`,
  `IsSquareIntegrable.relativeConvL1Op_eq_formalDegree_smul_contravariant_conjRegular`,
  `IsSquareIntegrable.norm_integratedL1Op_le_conjRegular_restrict_range`,
  `IsSquareIntegrable.norm_integratedL1Op_le_conjRegular`,
  `IsSquareIntegrable.norm_integratedL1Op_le_conjRegular_of_bounded_support`,
  `IsSquareIntegrable.norm_integratedL1Op_le_conjRegular_of_bounded`,
  `IsSquareIntegrable.norm_relativeConvL1Op_le_conjRegular_restrict_range`,
  `IsSquareIntegrable.norm_relativeConvL1Op_le_conjRegular`,
  `IsSquareIntegrable.norm_relativeConvL1Op_le_conjRegular_of_bounded_support`,
  `IsSquareIntegrable.norm_relativeConvL1Op_le_conjRegular_of_bounded`.

## Formalization notes

* Section 3, Lemma 1 (`arXiv:1307.3882v1`, lines 291–302): since global boundedness of $\Phi^{-1}$
  fails on infinite-measure groups (`not_bounded_inv_diagonalWavelet_of_measure_univ_eq_top`), the
  primary theorems assume $f \Phi^{-1} \in L^1$ with $\Phi \ne 0$ a.e. on $\mathrm{supp}(f)$, with
  specializations for support-bounded and globally bounded $\Phi^{-1}$.
-/

public section

namespace Papers.arxiv_1307_3882

open ContRepresentation Filter Function MeasureTheory Set Topology
open scoped BoundedContinuousFunction ComplexConjugate ENNReal InnerProductSpace NNReal

/-! ### Banach-space and unitary relative convolution operators -/

section RelativeConvolution

private theorem norm_integral_smul_section_orbit_le {G V : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {ρ : ContRepresentation ℂ G V}
    {C : ℝ} (hC : ∀ g : G, ‖ρ g‖ ≤ C) {H : Subgroup G} (s : G ⧸ H → G)
    {ν : Measure (G ⧸ H)} {k : G ⧸ H → ℂ} (hk : Integrable k ν) (v : V) :
    ‖∫ x, k x • ρ (s x) v ∂ν‖ ≤ C * (∫ x, ‖k x‖ ∂ν) * ‖v‖ := by
  calc
    ‖∫ x, k x • ρ (s x) v ∂ν‖ ≤ ∫ x, ‖k x‖ * (C * ‖v‖) ∂ν :=
      norm_integral_le_of_norm_le (hk.norm.mul_const _) (Filter.Eventually.of_forall fun x ↦ by
        rw [norm_smul]; gcongr; exact (ρ (s x)).le_of_opNorm_le (hC (s x)) v)
    _ = C * (∫ x, ‖k x‖ ∂ν) * ‖v‖ := by rw [integral_mul_const]; ring

private theorem integrable_smul_section_orbit {G V : Type*} [Group G] [TopologicalSpace G]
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

section BanachDef

variable {G V : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [R1Space G]
  [BorelSpace G] [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- **Banach-space relative convolution operator** `ρ(k) v = ∫ x, k x • ρ (s x) v ∂ν` on
`L¹(G ⧸ H, ν; ℂ)` associated to a continuous coset section `s : G ⧸ H → G`. -/
noncomputable def banachRelativeConvL1Op (ρ : ContRepresentation ℂ G V)
    (hcont : ρ.IsStronglyContinuous) (hbdd : IsUniformlyBounded ρ)
    {H : Subgroup G} {s : G ⧸ H → G} (hs_cont : Continuous s)
    (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H))
    (ν : Measure (G ⧸ H)) [ν.InnerRegularCompactLTTop] : (G ⧸ H →₁[ν] ℂ) →L[ℂ] (V →L[ℂ] V) :=
  let hbdd' := (isUniformlyBounded_iff ρ).mp hbdd
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (fun (k : G ⧸ H →₁[ν] ℂ) (v : V) ↦ ∫ x, k x • ρ (s x) v ∂ν)
      (fun k₁ k₂ v ↦ by
        rw [← integral_add
          (integrable_smul_section_orbit hcont hbdd'.choose_spec.2 hs_cont hs_inv
            (L1.integrable_coeFn k₁) v)
          (integrable_smul_section_orbit hcont hbdd'.choose_spec.2 hs_cont hs_inv
            (L1.integrable_coeFn k₂) v)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add k₁ k₂] with x hx; rw [hx, Pi.add_apply, add_smul])
      (fun c k v ↦ by
        rw [← integral_smul]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c k] with x hx; rw [hx, Pi.smul_apply, smul_eq_mul, mul_smul])
      (fun k v w ↦ by
        rw [← integral_add
          (integrable_smul_section_orbit hcont hbdd'.choose_spec.2 hs_cont hs_inv
            (L1.integrable_coeFn k) v)
          (integrable_smul_section_orbit hcont hbdd'.choose_spec.2 hs_cont hs_inv
            (L1.integrable_coeFn k) w)]
        simp_rw [map_add, smul_add])
      (fun c k v ↦ by rw [← integral_smul]; simp_rw [map_smul, smul_comm c]))
    hbdd'.choose fun k v ↦ by
      change ‖∫ x, k x • ρ (s x) v ∂ν‖ ≤ hbdd'.choose * ‖k‖ * ‖v‖
      simpa only [L1.norm_eq_integral_norm] using
        norm_integral_smul_section_orbit_le hbdd'.choose_spec.2 s (L1.integrable_coeFn k) v

/-- Definitional evaluation of `banachRelativeConvL1Op`. -/
theorem banachRelativeConvL1Op_def (ρ : ContRepresentation ℂ G V) (hcont : ρ.IsStronglyContinuous)
    (hbdd : IsUniformlyBounded ρ) {H : Subgroup G} {s : G ⧸ H → G} (hs_cont : Continuous s)
    (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H)) (ν : Measure (G ⧸ H))
    [ν.InnerRegularCompactLTTop] (k : G ⧸ H →₁[ν] ℂ) (v : V) :
    banachRelativeConvL1Op ρ hcont hbdd hs_cont hs_inv ν k v = ∫ x, k x • ρ (s x) v ∂ν := by rfl

/-- Pointwise Bochner-integral formula for `banachRelativeConvL1Op`. -/
@[simp, grind =]
theorem banachRelativeConvL1Op_apply (ρ : ContRepresentation ℂ G V)
    (hcont : ρ.IsStronglyContinuous) (hbdd : IsUniformlyBounded ρ) {H : Subgroup G} {s : G ⧸ H → G}
    (hs_cont : Continuous s) (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H))
    (ν : Measure (G ⧸ H)) [ν.InnerRegularCompactLTTop] (k : G ⧸ H →₁[ν] ℂ) (v : V) :
    banachRelativeConvL1Op ρ hcont hbdd hs_cont hs_inv ν k v = ∫ x, k x • ρ (s x) v ∂ν := by rfl

/-- Evaluation of `banachRelativeConvL1Op` on `hk.toL1 k`. -/
theorem banachRelativeConvL1Op_toL1 (ρ : ContRepresentation ℂ G V) (hcont : ρ.IsStronglyContinuous)
    (hbdd : IsUniformlyBounded ρ) {H : Subgroup G} {s : G ⧸ H → G} (hs_cont : Continuous s)
    (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H)) (ν : Measure (G ⧸ H))
    [ν.InnerRegularCompactLTTop] {k : G ⧸ H → ℂ} (hk : Integrable k ν) (v : V) :
    banachRelativeConvL1Op ρ hcont hbdd hs_cont hs_inv ν (hk.toL1 k) v =
      ∫ x, k x • ρ (s x) v ∂ν := by
  rw [banachRelativeConvL1Op_apply]; refine integral_congr_ae ?_
  filter_upwards [hk.coeFn_toL1] with x hx; rw [hx]

/-- Operator-norm bound `‖ρ(k)‖ ≤ C * ‖k‖₁` for `banachRelativeConvL1Op` when `‖ρ g‖ ≤ C`. -/
theorem norm_banachRelativeConvL1Op_le_of_bound (ρ : ContRepresentation ℂ G V)
    (hcont : ρ.IsStronglyContinuous) (hbdd : IsUniformlyBounded ρ) {H : Subgroup G} {s : G ⧸ H → G}
    (hs_cont : Continuous s) (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H))
    (ν : Measure (G ⧸ H)) [ν.InnerRegularCompactLTTop] {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ g : G, ‖ρ g‖ ≤ C) (k : G ⧸ H →₁[ν] ℂ) :
    ‖banachRelativeConvL1Op ρ hcont hbdd hs_cont hs_inv ν k‖ ≤ C * ‖k‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC0 (norm_nonneg k)) fun v ↦ by
    simpa only [banachRelativeConvL1Op_apply, L1.norm_eq_integral_norm] using
      norm_integral_smul_section_orbit_le hC s (L1.integrable_coeFn k) v

end BanachDef

section UnitaryDef

variable {G V : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [R1Space G]
  [BorelSpace G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- **Unitary relative convolution operator** `ρ(k) v = ∫ x, k x • ρ (s x) v ∂ν` on
`L¹(G ⧸ H, ν; ℂ)` for a strongly continuous unitary representation `ρ`. -/
noncomputable def relativeConvL1Op (ρ : ContRepresentation ℂ G V) (hρ : ρ.IsUnitary)
    (hcont : ρ.IsStronglyContinuous) {H : Subgroup G} {s : G ⧸ H → G} (hs_cont : Continuous s)
    (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H)) (ν : Measure (G ⧸ H))
    [ν.InnerRegularCompactLTTop] : (G ⧸ H →₁[ν] ℂ) →L[ℂ] (V →L[ℂ] V) :=
  banachRelativeConvL1Op ρ hcont (isUniformlyBounded_of_isUnitary hρ) hs_cont hs_inv ν

/-- Definitional evaluation of `relativeConvL1Op`. -/
theorem relativeConvL1Op_def (ρ : ContRepresentation ℂ G V) (hρ : ρ.IsUnitary)
    (hcont : ρ.IsStronglyContinuous) {H : Subgroup G} {s : G ⧸ H → G} (hs_cont : Continuous s)
    (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H)) (ν : Measure (G ⧸ H))
    [ν.InnerRegularCompactLTTop] (k : G ⧸ H →₁[ν] ℂ) (v : V) :
    relativeConvL1Op ρ hρ hcont hs_cont hs_inv ν k v = ∫ x, k x • ρ (s x) v ∂ν := by rfl

/-- Pointwise Bochner-integral formula for `relativeConvL1Op`. -/
@[simp, grind =]
theorem relativeConvL1Op_apply (ρ : ContRepresentation ℂ G V) (hρ : ρ.IsUnitary)
    (hcont : ρ.IsStronglyContinuous) {H : Subgroup G} {s : G ⧸ H → G} (hs_cont : Continuous s)
    (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H)) (ν : Measure (G ⧸ H))
    [ν.InnerRegularCompactLTTop] (k : G ⧸ H →₁[ν] ℂ) (v : V) :
    relativeConvL1Op ρ hρ hcont hs_cont hs_inv ν k v = ∫ x, k x • ρ (s x) v ∂ν := by rfl

/-- Evaluation of `relativeConvL1Op` on `hk.toL1 k`. -/
theorem relativeConvL1Op_toL1 (ρ : ContRepresentation ℂ G V) (hρ : ρ.IsUnitary)
    (hcont : ρ.IsStronglyContinuous) {H : Subgroup G} {s : G ⧸ H → G} (hs_cont : Continuous s)
    (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H)) (ν : Measure (G ⧸ H))
    [ν.InnerRegularCompactLTTop] {k : G ⧸ H → ℂ} (hk : Integrable k ν) (v : V) :
    relativeConvL1Op ρ hρ hcont hs_cont hs_inv ν (hk.toL1 k) v = ∫ x, k x • ρ (s x) v ∂ν :=
  banachRelativeConvL1Op_toL1 ρ hcont (isUniformlyBounded_of_isUnitary hρ) hs_cont hs_inv ν hk v

/-- Agreement of `banachRelativeConvL1Op` and `relativeConvL1Op` for unitary representations. -/
theorem banachRelativeConvL1Op_eq_relativeConvL1Op (ρ : ContRepresentation ℂ G V)
    (hρ : ρ.IsUnitary) (hcont : ρ.IsStronglyContinuous) (hbdd : IsUniformlyBounded ρ)
    {H : Subgroup G} {s : G ⧸ H → G} (hs_cont : Continuous s)
    (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H)) (ν : Measure (G ⧸ H))
    [ν.InnerRegularCompactLTTop] :
    banachRelativeConvL1Op ρ hcont hbdd hs_cont hs_inv ν =
      relativeConvL1Op ρ hρ hcont hs_cont hs_inv ν := by
  ext k v; rw [banachRelativeConvL1Op_apply, relativeConvL1Op_apply]

/-- Operator-norm contractivity `‖ρ(k)‖ ≤ ‖k‖₁` of `relativeConvL1Op`. -/
theorem norm_relativeConvL1Op_le (ρ : ContRepresentation ℂ G V) (hρ : ρ.IsUnitary)
    (hcont : ρ.IsStronglyContinuous) {H : Subgroup G} {s : G ⧸ H → G} (hs_cont : Continuous s)
    (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H)) (ν : Measure (G ⧸ H))
    [ν.InnerRegularCompactLTTop] (k : G ⧸ H →₁[ν] ℂ) :
    ‖relativeConvL1Op ρ hρ hcont hs_cont hs_inv ν k‖ ≤ ‖k‖ := by
  rw [← banachRelativeConvL1Op_eq_relativeConvL1Op ρ hρ hcont
    (isUniformlyBounded_of_isUnitary hρ) hs_cont hs_inv]
  simpa only [one_mul] using norm_banachRelativeConvL1Op_le_of_bound ρ hcont
    (isUniformlyBounded_of_isUnitary hρ) hs_cont hs_inv ν zero_le_one hρ.norm_le_one k

/-- Matrix coefficient formula `⟪w, ρ(k) v⟫_ℂ = ∫ x, k x * ⟪w, ρ (s x) v⟫_ℂ ∂ν` for
`relativeConvL1Op` on a Hilbert space. -/
theorem inner_relativeConvL1Op_apply [CompleteSpace V] (ρ : ContRepresentation ℂ G V)
    (hρ : ρ.IsUnitary) (hcont : ρ.IsStronglyContinuous) {H : Subgroup G} {s : G ⧸ H → G}
    (hs_cont : Continuous s) (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H))
    (ν : Measure (G ⧸ H)) [ν.InnerRegularCompactLTTop] (k : G ⧸ H →₁[ν] ℂ) (w v : V) :
    ⟪w, relativeConvL1Op ρ hρ hcont hs_cont hs_inv ν k v⟫_ℂ =
      ∫ x, k x * ⟪w, ρ (s x) v⟫_ℂ ∂ν := by
  rw [relativeConvL1Op_apply]
  have hcomm := (innerSL ℂ w).integral_comp_comm
    (integrable_smul_section_orbit hcont hρ.norm_le_one hs_cont hs_inv (L1.integrable_coeFn k) v)
  simp only [innerSL_apply_apply, inner_smul_right] at hcomm
  exact hcomm.symm

end UnitaryDef

end RelativeConvolution

/-! ### Invariance under intertwining unitary equivalences -/

section UnitaryEquivInvariance

/-- An intertwining linear isometry equivalence `U : V₁ ≃ₗᵢ[ℂ] V₂` preserves diagonal wavelet
matrix coefficients: `Φ_{U φ}^{ρ₂} = Φ_φ^{ρ₁}`. -/
theorem diagonalWavelet_map_unitary_eq {G V₁ V₂ : Type*} [Monoid G] [TopologicalSpace G]
    [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]
    {ρ₁ : ContRepresentation ℂ G V₁} {ρ₂ : ContRepresentation ℂ G V₂}
    (hρ₁ : ρ₁.IsUnitary) (hcont₁ : ρ₁.IsStronglyContinuous)
    (hρ₂ : ρ₂.IsUnitary) (hcont₂ : ρ₂.IsStronglyContinuous)
    (U : V₁ ≃ₗᵢ[ℂ] V₂) (hU : ∀ (g : G) (v : V₁), U (ρ₁ g v) = ρ₂ g (U v)) (φ : V₁) :
    diagonalWavelet ρ₂ hρ₂ hcont₂ (U φ) = diagonalWavelet ρ₁ hρ₁ hcont₁ φ := by
  ext g; rw [diagonalWavelet_apply, diagonalWavelet_apply, ← hU g φ, U.inner_map_map]

section Complete

variable {G V₁ V₂ : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [R1Space G]
  [BorelSpace G] [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [CompleteSpace V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂] [CompleteSpace V₂]
  {ρ₁ : ContRepresentation ℂ G V₁} {ρ₂ : ContRepresentation ℂ G V₂}

omit [CompleteSpace V₁] [CompleteSpace V₂] in
private theorem norm_clm_conj_linearIsometryEquiv (U : V₁ ≃ₗᵢ[ℂ] V₂)
    (T₁ : V₁ →L[ℂ] V₁) (T₂ : V₂ →L[ℂ] V₂) (hT : ∀ v : V₁, U (T₁ v) = T₂ (U v)) : ‖T₁‖ = ‖T₂‖ :=
  le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T₂) fun v ↦ by
      rw [← U.norm_map (T₁ v), hT v, ← U.norm_map v]; exact T₂.le_opNorm (U v))
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T₁) fun w ↦ by
      rw [show T₂ w = U (T₁ (U.symm w)) by rw [hT, U.apply_symm_apply], U.norm_map,
        ← U.symm.norm_map w]
      exact T₁.le_opNorm (U.symm w))

/-- An intertwining linear isometry equivalence `U : V₁ ≃ₗᵢ[ℂ] V₂` intertwines `integratedL1Op`. -/
theorem intertwine_integratedL1Op (hρ₁ : ρ₁.IsUnitary) (hcont₁ : ρ₁.IsStronglyContinuous)
    (hρ₂ : ρ₂.IsUnitary) (hcont₂ : ρ₂.IsStronglyContinuous)
    (U : V₁ ≃ₗᵢ[ℂ] V₂) (hU : ∀ (g : G) (v : V₁), U (ρ₁ g v) = ρ₂ g (U v))
    (μ : Measure G) [μ.InnerRegularCompactLTTop] (k : G →₁[μ] ℂ) (v : V₁) :
    U (ρ₁.integratedL1Op hρ₁ hcont₁ μ k v) = ρ₂.integratedL1Op hρ₂ hcont₂ μ k (U v) := by
  let uCLM : V₁ →L[ℂ] V₂ := U.toContinuousLinearEquiv.toContinuousLinearMap
  have hint : Integrable (fun g ↦ k g • ρ₁ g v) μ :=
    ((L1.integrable_coeFn k).norm.mul_const ‖v‖).mono'
      ((L1.integrable_coeFn k).aefinStronglyMeasurable.aestronglyMeasurable_smul (hcont₁ v))
      (Filter.Eventually.of_forall fun g ↦ by rw [norm_smul, hρ₁.norm_map])
  rw [integratedL1Op_apply, integratedL1Op_apply]
  exact (uCLM.integral_comp_comm hint).symm.trans <|
    integral_congr_ae (Filter.Eventually.of_forall fun g ↦ by
      change U (k g • ρ₁ g v) = k g • ρ₂ g (U v); rw [map_smul, hU])

/-- Operator-norm invariance of `integratedL1Op` under an intertwining linear isometry. -/
theorem norm_integratedL1Op_eq_of_intertwine (hρ₁ : ρ₁.IsUnitary)
    (hcont₁ : ρ₁.IsStronglyContinuous) (hρ₂ : ρ₂.IsUnitary) (hcont₂ : ρ₂.IsStronglyContinuous)
    (U : V₁ ≃ₗᵢ[ℂ] V₂) (hU : ∀ (g : G) (v : V₁), U (ρ₁ g v) = ρ₂ g (U v))
    (μ : Measure G) [μ.InnerRegularCompactLTTop] (k : G →₁[μ] ℂ) :
    ‖ρ₁.integratedL1Op hρ₁ hcont₁ μ k‖ = ‖ρ₂.integratedL1Op hρ₂ hcont₂ μ k‖ :=
  norm_clm_conj_linearIsometryEquiv U _ _
    (intertwine_integratedL1Op hρ₁ hcont₁ hρ₂ hcont₂ U hU μ k)

/-- Unitarily equivalent representations induce isometric `integratedL1Op` operators. -/
theorem norm_integratedL1Op_eq_of_isUnitarilyEquiv (heq : ρ₁.IsUnitarilyEquiv ρ₂)
    (hρ₁ : ρ₁.IsUnitary) (hcont₁ : ρ₁.IsStronglyContinuous)
    (hρ₂ : ρ₂.IsUnitary) (hcont₂ : ρ₂.IsStronglyContinuous)
    (μ : Measure G) [μ.InnerRegularCompactLTTop] (k : G →₁[μ] ℂ) :
    ‖ρ₁.integratedL1Op hρ₁ hcont₁ μ k‖ = ‖ρ₂.integratedL1Op hρ₂ hcont₂ μ k‖ := by
  obtain ⟨U, hU⟩ := (isUnitarilyEquiv_iff ρ₁ ρ₂).mp heq
  exact norm_integratedL1Op_eq_of_intertwine hρ₁ hcont₁ hρ₂ hcont₂ U hU μ k

/-- An intertwining linear isometry equivalence `U : V₁ ≃ₗᵢ[ℂ] V₂` intertwines
`relativeConvL1Op`. -/
theorem intertwine_relativeConvL1Op (hρ₁ : ρ₁.IsUnitary) (hcont₁ : ρ₁.IsStronglyContinuous)
    (hρ₂ : ρ₂.IsUnitary) (hcont₂ : ρ₂.IsStronglyContinuous)
    (U : V₁ ≃ₗᵢ[ℂ] V₂) (hU : ∀ (g : G) (v : V₁), U (ρ₁ g v) = ρ₂ g (U v))
    {H : Subgroup G} {s : G ⧸ H → G} (hs_cont : Continuous s)
    (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H))
    (ν : Measure (G ⧸ H)) [ν.InnerRegularCompactLTTop] (k : G ⧸ H →₁[ν] ℂ) (v : V₁) :
    U (relativeConvL1Op ρ₁ hρ₁ hcont₁ hs_cont hs_inv ν k v) =
      relativeConvL1Op ρ₂ hρ₂ hcont₂ hs_cont hs_inv ν k (U v) := by
  let uCLM : V₁ →L[ℂ] V₂ := U.toContinuousLinearEquiv.toContinuousLinearMap
  have hint := integrable_smul_section_orbit hcont₁ hρ₁.norm_le_one hs_cont hs_inv
    (L1.integrable_coeFn k) v
  rw [relativeConvL1Op_apply, relativeConvL1Op_apply]
  exact (uCLM.integral_comp_comm hint).symm.trans <|
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      change U (k x • ρ₁ (s x) v) = k x • ρ₂ (s x) (U v); rw [map_smul, hU])

/-- Operator-norm invariance of `relativeConvL1Op` under an intertwining linear isometry. -/
theorem norm_relativeConvL1Op_eq_of_intertwine (hρ₁ : ρ₁.IsUnitary)
    (hcont₁ : ρ₁.IsStronglyContinuous) (hρ₂ : ρ₂.IsUnitary) (hcont₂ : ρ₂.IsStronglyContinuous)
    (U : V₁ ≃ₗᵢ[ℂ] V₂) (hU : ∀ (g : G) (v : V₁), U (ρ₁ g v) = ρ₂ g (U v))
    {H : Subgroup G} {s : G ⧸ H → G} (hs_cont : Continuous s)
    (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H))
    (ν : Measure (G ⧸ H)) [ν.InnerRegularCompactLTTop] (k : G ⧸ H →₁[ν] ℂ) :
    ‖relativeConvL1Op ρ₁ hρ₁ hcont₁ hs_cont hs_inv ν k‖ =
      ‖relativeConvL1Op ρ₂ hρ₂ hcont₂ hs_cont hs_inv ν k‖ :=
  norm_clm_conj_linearIsometryEquiv U _ _
    (intertwine_relativeConvL1Op hρ₁ hcont₁ hρ₂ hcont₂ U hU hs_cont hs_inv ν k)

/-- Unitarily equivalent representations induce isometric `relativeConvL1Op` operators. -/
theorem norm_relativeConvL1Op_eq_of_isUnitarilyEquiv (heq : ρ₁.IsUnitarilyEquiv ρ₂)
    (hρ₁ : ρ₁.IsUnitary) (hcont₁ : ρ₁.IsStronglyContinuous)
    (hρ₂ : ρ₂.IsUnitary) (hcont₂ : ρ₂.IsStronglyContinuous)
    {H : Subgroup G} {s : G ⧸ H → G} (hs_cont : Continuous s)
    (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H))
    (ν : Measure (G ⧸ H)) [ν.InnerRegularCompactLTTop] (k : G ⧸ H →₁[ν] ℂ) :
    ‖relativeConvL1Op ρ₁ hρ₁ hcont₁ hs_cont hs_inv ν k‖ =
      ‖relativeConvL1Op ρ₂ hρ₂ hcont₂ hs_cont hs_inv ν k‖ := by
  obtain ⟨U, hU⟩ := (isUnitarilyEquiv_iff ρ₁ ρ₂).mp heq
  exact norm_relativeConvL1Op_eq_of_intertwine hρ₁ hcont₁ hρ₂ hcont₂ U hU hs_cont hs_inv ν k

end Complete

end UnitaryEquivInvariance

/-! ### Wavelet factorization and conjugation-regular operator-norm bounds -/

section IntegrabilityHelpers

variable {G V : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

omit [MeasurableSpace G] [OpensMeasurableSpace G] in
private theorem integrable_of_integrable_mul_diagonalWavelet_map_inv {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (ρ : ContRepresentation ℂ G V)
    (hρ : ρ.IsUnitary) (hcont : ρ.IsStronglyContinuous) {s : X → G} (hs : Continuous s)
    {ν : Measure X} (φ : V) {f : X → ℂ}
    (hfΦ : Integrable (fun x ↦ f x * (diagonalWavelet ρ hρ hcont φ (s x))⁻¹) ν)
    (hΦ_ne : ∀ᵐ x ∂ν, f x ≠ 0 → diagonalWavelet ρ hρ hcont φ (s x) ≠ 0) : Integrable f ν := by
  let Φ := diagonalWavelet ρ hρ hcont φ
  have hprod : Integrable (fun x ↦ (f x * (Φ (s x))⁻¹) * Φ (s x)) ν :=
    (hfΦ.norm.mul_const ‖Φ‖).mono'
      (hfΦ.aestronglyMeasurable.mul (Φ.continuous.comp hs).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (Φ.norm_coe_le_norm (s x)) (norm_nonneg _))
  refine hprod.congr ?_
  filter_upwards [hΦ_ne] with x hx
  by_cases hf0 : f x = 0
  · simp [hf0]
  · exact inv_mul_cancel_right₀ (hx hf0) (f x)

omit [MeasurableSpace G] [OpensMeasurableSpace G] in
private theorem integrable_mul_diagonalWavelet_map_inv_of_bounded_on_support {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (ρ : ContRepresentation ℂ G V)
    (hρ : ρ.IsUnitary) (hcont : ρ.IsStronglyContinuous) {s : X → G} (hs : Continuous s)
    {ν : Measure X} (φ : V) {f : X → ℂ} (hf : Integrable f ν) (hΦ_bdd : ∃ M : ℝ, ∀ x ∈ support f,
      diagonalWavelet ρ hρ hcont φ (s x) ≠ 0 ∧ ‖(diagonalWavelet ρ hρ hcont φ (s x))⁻¹‖ ≤ M) :
    Integrable (fun x ↦ f x * (diagonalWavelet ρ hρ hcont φ (s x))⁻¹) ν := by
  obtain ⟨M, hM⟩ := hΦ_bdd
  refine (hf.norm.mul_const (max M 0)).mono'
    (hf.aestronglyMeasurable.mul
      ((diagonalWavelet ρ hρ hcont φ).continuous.comp hs).measurable.inv.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : f x = 0
  · simp [hx]
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left ((hM x hx).2.trans (le_max_left M 0))
      (norm_nonneg _)

/-- If `g ↦ f g * (Φ g)⁻¹` is `μ`-integrable and `Φ g ≠ 0` a.e. on `support f`, then `f` is
`μ`-integrable because `Φ = diagonalWavelet` is bounded and continuous. -/
theorem integrable_of_integrable_mul_diagonalWavelet_inv (ρ : ContRepresentation ℂ G V)
    (hρ : ρ.IsUnitary) (hcont : ρ.IsStronglyContinuous) {μ : Measure G} (φ : V) {f : G → ℂ}
    (hfΦ : Integrable (fun g ↦ f g * (diagonalWavelet ρ hρ hcont φ g)⁻¹) μ)
    (hΦ_ne : ∀ᵐ g ∂μ, f g ≠ 0 → diagonalWavelet ρ hρ hcont φ g ≠ 0) : Integrable f μ :=
  integrable_of_integrable_mul_diagonalWavelet_map_inv ρ hρ hcont continuous_id φ hfΦ hΦ_ne

/-- Quotient-section counterpart: if `x ↦ f x * (Φ (s x))⁻¹` is `ν`-integrable and `Φ (s x) ≠ 0`
a.e. on `support f`, then `f` is `ν`-integrable. -/
theorem integrable_of_integrable_mul_diagonalWavelet_comp_inv (ρ : ContRepresentation ℂ G V)
    (hρ : ρ.IsUnitary) (hcont : ρ.IsStronglyContinuous) {H : Subgroup G} {s : G ⧸ H → G}
    (hs_cont : Continuous s) {ν : Measure (G ⧸ H)} (φ : V) {f : G ⧸ H → ℂ}
    (hfΦ : Integrable (fun x ↦ f x * (diagonalWavelet ρ hρ hcont φ (s x))⁻¹) ν)
    (hΦ_ne : ∀ᵐ x ∂ν, f x ≠ 0 → diagonalWavelet ρ hρ hcont φ (s x) ≠ 0) : Integrable f ν :=
  integrable_of_integrable_mul_diagonalWavelet_map_inv ρ hρ hcont hs_cont φ hfΦ hΦ_ne

/-- If `f` is `μ`-integrable and `(Φ g)⁻¹` is uniformly bounded on `support f`, then
`g ↦ f g * (Φ g)⁻¹` is `μ`-integrable. -/
theorem integrable_mul_diagonalWavelet_inv_of_bounded_on_support (ρ : ContRepresentation ℂ G V)
    (hρ : ρ.IsUnitary) (hcont : ρ.IsStronglyContinuous) {μ : Measure G} (φ : V) {f : G → ℂ}
    (hf : Integrable f μ) (hΦ_bdd : ∃ M : ℝ, ∀ g ∈ support f,
      diagonalWavelet ρ hρ hcont φ g ≠ 0 ∧ ‖(diagonalWavelet ρ hρ hcont φ g)⁻¹‖ ≤ M) :
    Integrable (fun g ↦ f g * (diagonalWavelet ρ hρ hcont φ g)⁻¹) μ :=
  integrable_mul_diagonalWavelet_map_inv_of_bounded_on_support ρ hρ hcont continuous_id φ hf hΦ_bdd

/-- Quotient-section counterpart: if `f` is `ν`-integrable and `(Φ (s x))⁻¹` is uniformly bounded on
`support f`, then `x ↦ f x * (Φ (s x))⁻¹` is `ν`-integrable. -/
theorem integrable_mul_diagonalWavelet_comp_inv_of_bounded_on_support
    (ρ : ContRepresentation ℂ G V) (hρ : ρ.IsUnitary) (hcont : ρ.IsStronglyContinuous)
    {H : Subgroup G} {s : G ⧸ H → G} (hs_cont : Continuous s) {ν : Measure (G ⧸ H)} (φ : V)
    {f : G ⧸ H → ℂ} (hf : Integrable f ν) (hΦ_bdd : ∃ M : ℝ, ∀ x ∈ support f,
      diagonalWavelet ρ hρ hcont φ (s x) ≠ 0 ∧ ‖(diagonalWavelet ρ hρ hcont φ (s x))⁻¹‖ ≤ M) :
    Integrable (fun x ↦ f x * (diagonalWavelet ρ hρ hcont φ (s x))⁻¹) ν :=
  integrable_mul_diagonalWavelet_map_inv_of_bounded_on_support ρ hρ hcont hs_cont φ hf hΦ_bdd

end IntegrabilityHelpers

/-- Restricting a continuous linear operator `T : E →L[ℂ] E` to a submodule `S` via `S.subtypeL`
does not increase its operator norm: `‖T.comp S.subtypeL‖ ≤ ‖T‖`. -/
theorem norm_comp_subtypeL_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (S : Submodule ℂ E) : ‖T.comp S.subtypeL‖ ≤ ‖T‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x ↦ T.le_opNorm x.1

section WaveletNormEstimation

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

namespace IsSquareIntegrable

variable {ρ : ContRepresentation ℂ G V} {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]

/-- **Unnormalized Conjugation-Regular Factorization of `Φ(g) • ρ(g)`**: for any Haar normalization
`μ` on a unimodular locally compact group `G`, `Φ(g) • ρ(g)` factors as
`(d_ρ : ℂ) • (M_φ^ρ ∘L conjRegularRep μ g ∘L W_φ^ρ)`. -/
theorem diagonalWavelet_smul_eq_formalDegree_smul_contravariant_conjRegular
    (hsq : IsSquareIntegrable ρ μ) (huni : IsUnimodularGroup G) (hirr : ρ.IsIrreducibleUnitary)
    (hcont : ρ.IsStronglyContinuous) {φ : V} (hφ : IsSquareIntegrableVector ρ μ φ) (g : G) :
    diagonalWavelet ρ hirr.2.1 hcont φ g • ρ g =
      (hsq.formalDegree huni hirr hcont : ℂ) •
        (contravariantTransformL2 ρ hφ ∘L conjRegularRep μ g ∘L waveletTransformL2 ρ hφ) := by
  have hd_pos := hsq.formalDegree_pos huni hirr hcont
  ext v
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply,
    conjRegularRep_waveletTransformL2 ρ hirr.2.1 huni hφ g v]
  have hop := congrArg (· (ρ g v)) (hsq.formalDegree_spec huni hirr hcont (hφ.map g) hφ)
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply,
    ContinuousLinearMap.id_apply, ← diagonalWavelet_apply ρ hirr.2.1 hcont] at hop
  rw [hop, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hd_pos.ne', Complex.ofReal_one,
    one_smul]

/-- **Exact Factorization of `integratedL1Op` via `conjRegularRep`**: `ρ(f)` factors as
`(d_ρ : ℂ) • (M_φ^ρ ∘L (Λ ⊗ R)(f Φ⁻¹) ∘L W_φ^ρ)` whenever `f Φ⁻¹ ∈ L¹(G, μ)` and `Φ ≠ 0` a.e. on
`support f`. -/
theorem integratedL1Op_eq_formalDegree_smul_contravariant_conjRegular
    (hsq : IsSquareIntegrable ρ μ) (huni : IsUnimodularGroup G) (hirr : ρ.IsIrreducibleUnitary)
    (hcont : ρ.IsStronglyContinuous) {φ : V} (hφ : IsSquareIntegrableVector ρ μ φ) {f : G → ℂ}
    (hfΦ : Integrable (fun g ↦ f g * (diagonalWavelet ρ hirr.2.1 hcont φ g)⁻¹) μ)
    (hΦ_ne : ∀ᵐ g ∂μ, f g ≠ 0 → diagonalWavelet ρ hirr.2.1 hcont φ g ≠ 0) :
    ρ.integratedL1Op hirr.2.1 hcont μ
        ((integrable_of_integrable_mul_diagonalWavelet_inv ρ hirr.2.1 hcont φ hfΦ hΦ_ne).toL1 f) =
      (hsq.formalDegree huni hirr hcont : ℂ) •
        (contravariantTransformL2 ρ hφ ∘L
          (conjRegularRep μ).integratedL1Op (isUnitary_conjRegularRep μ)
            (isStronglyContinuous_conjRegularRep μ) μ (hfΦ.toL1 _) ∘L
          waveletTransformL2 ρ hφ) := by
  let d : ℂ := hsq.formalDegree huni hirr hcont
  let M : Lp ℂ 2 μ →L[ℂ] V := d • contravariantTransformL2 ρ hφ
  let W : V →L[ℂ] Lp ℂ 2 μ := waveletTransformL2 ρ hφ
  ext v; rw [ρ.integratedL1Op_toL1 hirr.2.1 hcont μ]
  have hR : ((hsq.formalDegree huni hirr hcont : ℂ) •
      (contravariantTransformL2 ρ hφ ∘L
        (conjRegularRep μ).integratedL1Op (isUnitary_conjRegularRep μ)
          (isStronglyContinuous_conjRegularRep μ) μ (hfΦ.toL1 _) ∘L W)) v =
      M (∫ g, (f g * (diagonalWavelet ρ hirr.2.1 hcont φ g)⁻¹) • conjRegularRep μ g (W v) ∂μ) := by
    simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply,
      (conjRegularRep μ).integratedL1Op_toL1 _ _ μ hfΦ (W v), M, d]; rfl
  rw [hR]
  have hint : Integrable (fun g ↦ (f g * (diagonalWavelet ρ hirr.2.1 hcont φ g)⁻¹) •
      conjRegularRep μ g (W v)) μ :=
    (hfΦ.norm.mul_const ‖W v‖).mono'
      (hfΦ.aefinStronglyMeasurable.aestronglyMeasurable_smul
        (isStronglyContinuous_conjRegularRep μ (W v)))
      (Filter.Eventually.of_forall fun g ↦ by rw [norm_smul, (isUnitary_conjRegularRep μ).norm_map])
  refine (integral_congr_ae ?_).trans (M.integral_comp_comm hint)
  filter_upwards [hΦ_ne] with g hg
  have hfac := congrArg (· v)
    (hsq.diagonalWavelet_smul_eq_formalDegree_smul_contravariant_conjRegular huni hirr hcont hφ g)
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply] at hfac
  rw [map_smul]
  change f g • ρ g v = (f g * (diagonalWavelet ρ hirr.2.1 hcont φ g)⁻¹) •
    (d • contravariantTransformL2 ρ hφ (conjRegularRep μ g (W v)))
  rw [← hfac, smul_smul]
  by_cases hf0 : f g = 0
  · simp [hf0]
  · rw [inv_mul_cancel_right₀ (hg hf0)]

/-- **Exact Factorization of `relativeConvL1Op` via `conjRegularRep`**: `ρ(f)` factors as
`(d_ρ : ℂ) • (M_φ^ρ ∘L (Λ ⊗ R)(f (Φ ∘ s)⁻¹) ∘L W_φ^ρ)` on `(G ⧸ H, ν)`. -/
theorem relativeConvL1Op_eq_formalDegree_smul_contravariant_conjRegular
    (hsq : IsSquareIntegrable ρ μ) (huni : IsUnimodularGroup G) (hirr : ρ.IsIrreducibleUnitary)
    (hcont : ρ.IsStronglyContinuous) {H : Subgroup G} {s : G ⧸ H → G} (hs_cont : Continuous s)
    (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H))
    (ν : Measure (G ⧸ H)) [ν.InnerRegularCompactLTTop]
    {φ : V} (hφ : IsSquareIntegrableVector ρ μ φ) {f : G ⧸ H → ℂ}
    (hfΦ : Integrable (fun x ↦ f x * (diagonalWavelet ρ hirr.2.1 hcont φ (s x))⁻¹) ν)
    (hΦ_ne : ∀ᵐ x ∂ν, f x ≠ 0 → diagonalWavelet ρ hirr.2.1 hcont φ (s x) ≠ 0) :
    relativeConvL1Op ρ hirr.2.1 hcont hs_cont hs_inv ν
        ((integrable_of_integrable_mul_diagonalWavelet_comp_inv ρ hirr.2.1 hcont hs_cont φ
          hfΦ hΦ_ne).toL1 f) =
      (hsq.formalDegree huni hirr hcont : ℂ) •
        (contravariantTransformL2 ρ hφ ∘L
          relativeConvL1Op (conjRegularRep μ) (isUnitary_conjRegularRep μ)
            (isStronglyContinuous_conjRegularRep μ) hs_cont hs_inv ν (hfΦ.toL1 _) ∘L
          waveletTransformL2 ρ hφ) := by
  let d : ℂ := hsq.formalDegree huni hirr hcont
  let M : Lp ℂ 2 μ →L[ℂ] V := d • contravariantTransformL2 ρ hφ
  let W : V →L[ℂ] Lp ℂ 2 μ := waveletTransformL2 ρ hφ
  ext v; rw [relativeConvL1Op_toL1 ρ hirr.2.1 hcont hs_cont hs_inv ν]
  have hR : ((hsq.formalDegree huni hirr hcont : ℂ) •
      (contravariantTransformL2 ρ hφ ∘L
        relativeConvL1Op (conjRegularRep μ) (isUnitary_conjRegularRep μ)
          (isStronglyContinuous_conjRegularRep μ) hs_cont hs_inv ν (hfΦ.toL1 _) ∘L W)) v =
      M (∫ x, (f x * (diagonalWavelet ρ hirr.2.1 hcont φ (s x))⁻¹) •
        conjRegularRep μ (s x) (W v) ∂ν) := by
    simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply,
      relativeConvL1Op_toL1 (conjRegularRep μ) _ _ hs_cont hs_inv ν hfΦ (W v), M, d]; rfl
  rw [hR]
  have hint := integrable_smul_section_orbit (isStronglyContinuous_conjRegularRep μ)
    (isUnitary_conjRegularRep μ).norm_le_one hs_cont hs_inv hfΦ (W v)
  refine (integral_congr_ae ?_).trans (M.integral_comp_comm hint)
  filter_upwards [hΦ_ne] with x hx
  have hfac := congrArg (· v)
    (hsq.diagonalWavelet_smul_eq_formalDegree_smul_contravariant_conjRegular huni hirr hcont hφ
      (s x))
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply] at hfac
  rw [map_smul]
  change f x • ρ (s x) v = (f x * (diagonalWavelet ρ hirr.2.1 hcont φ (s x))⁻¹) •
    (d • contravariantTransformL2 ρ hφ (conjRegularRep μ (s x) (W v)))
  rw [← hfac, smul_smul]
  by_cases hf0 : f x = 0
  · simp [hf0]
  · rw [inv_mul_cancel_right₀ (hx hf0)]

private theorem norm_waveletTransformL2_unit (hsq : IsSquareIntegrable ρ μ)
    (huni : IsUnimodularGroup G) (hirr : ρ.IsIrreducibleUnitary) (hcont : ρ.IsStronglyContinuous)
    {φ : V} (hφ_norm : ‖φ‖ = 1) (v : V) :
    ‖waveletTransformL2 ρ (hsq.isSquareIntegrableVector huni hirr hcont φ) v‖ =
      (Real.sqrt (hsq.formalDegree huni hirr hcont))⁻¹ * ‖v‖ := by
  let hφ := hsq.isSquareIntegrableVector huni hirr hcont φ
  let d := hsq.formalDegree huni hirr hcont
  have hd_pos : 0 < d := hsq.formalDegree_pos huni hirr hcont
  have hinner := hsq.inner_waveletTransformL2 huni hirr hcont hφ hφ v v
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    hφ_norm, one_pow, Complex.ofReal_one, mul_one, ← Complex.ofReal_mul] at hinner
  have hsq_eq : ‖waveletTransformL2 ρ hφ v‖ ^ 2 = ((Real.sqrt d)⁻¹ * ‖v‖) ^ 2 := by
    rw [Complex.ofReal_injective hinner, mul_pow, inv_pow, Real.sq_sqrt hd_pos.le]
  have hnn : 0 ≤ (Real.sqrt d)⁻¹ * ‖v‖ :=
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg d)) (norm_nonneg v)
  nlinarith [norm_nonneg (waveletTransformL2 ρ hφ v),
    sq_nonneg (‖waveletTransformL2 ρ hφ v‖ - (Real.sqrt d)⁻¹ * ‖v‖)]

private theorem norm_formalDegree_smul_contravariant_comp_wavelet_le
    (hsq : IsSquareIntegrable ρ μ) (huni : IsUnimodularGroup G) (hirr : ρ.IsIrreducibleUnitary)
    (hcont : ρ.IsStronglyContinuous) {φ : V} (hφ_norm : ‖φ‖ = 1)
    (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    ‖(hsq.formalDegree huni hirr hcont : ℂ) •
        (contravariantTransformL2 ρ (hsq.isSquareIntegrableVector huni hirr hcont φ) ∘L
          T ∘L waveletTransformL2 ρ (hsq.isSquareIntegrableVector huni hirr hcont φ))‖ ≤
      ‖T.comp (LinearMap.range
        (waveletTransformL2 ρ (hsq.isSquareIntegrableVector huni hirr hcont φ) :
          V →ₗ[ℂ] Lp ℂ 2 μ)).subtypeL‖ := by
  let hφ := hsq.isSquareIntegrableVector huni hirr hcont φ
  let W := waveletTransformL2 ρ hφ
  let M := contravariantTransformL2 ρ hφ
  let R := LinearMap.range (W : V →ₗ[ℂ] Lp ℂ 2 μ)
  let d := hsq.formalDegree huni hirr hcont
  have hd_pos : 0 < d := hsq.formalDegree_pos huni hirr hcont
  have hW_norm : ‖W‖ ≤ (Real.sqrt d)⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (Real.sqrt_nonneg d)) fun v ↦
      (hsq.norm_waveletTransformL2_unit huni hirr hcont hφ_norm v).le
  have hM_norm : ‖M‖ ≤ (Real.sqrt d)⁻¹ := by
    dsimp only [M]; rw [contravariantTransformL2_def ρ hφ, ContinuousLinearMap.adjoint.norm_map]
    exact hW_norm
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (T.comp R.subtypeL)) fun v ↦ ?_
  let u : R := ⟨W v, LinearMap.mem_range_self _ v⟩
  have hu_norm : ‖u‖ = (Real.sqrt d)⁻¹ * ‖v‖ :=
    hsq.norm_waveletTransformL2_unit huni hirr hcont hφ_norm v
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

/-- **Image-Restricted Wavelet Norm Bound for `integratedL1Op`**: when `‖φ‖ = 1`, `‖ρ(f)‖` is
bounded by the operator norm of `(Λ ⊗ R)(f Φ⁻¹)` restricted to the range of `W_φ^ρ`. -/
theorem norm_integratedL1Op_le_conjRegular_restrict_range (hsq : IsSquareIntegrable ρ μ)
    (huni : IsUnimodularGroup G) (hirr : ρ.IsIrreducibleUnitary) (hcont : ρ.IsStronglyContinuous)
    {φ : V} (hφ_norm : ‖φ‖ = 1) {f : G → ℂ}
    (hfΦ : Integrable (fun g ↦ f g * (diagonalWavelet ρ hirr.2.1 hcont φ g)⁻¹) μ)
    (hΦ_ne : ∀ᵐ g ∂μ, f g ≠ 0 → diagonalWavelet ρ hirr.2.1 hcont φ g ≠ 0) :
    ‖ρ.integratedL1Op hirr.2.1 hcont μ
        ((integrable_of_integrable_mul_diagonalWavelet_inv ρ hirr.2.1 hcont φ hfΦ hΦ_ne).toL1 f)‖ ≤
      ‖((conjRegularRep μ).integratedL1Op (isUnitary_conjRegularRep μ)
          (isStronglyContinuous_conjRegularRep μ) μ (hfΦ.toL1 _)).comp
        (LinearMap.range (waveletTransformL2 ρ
          (hsq.isSquareIntegrableVector huni hirr hcont φ) : V →ₗ[ℂ] Lp ℂ 2 μ)).subtypeL‖ := by
  rw [hsq.integratedL1Op_eq_formalDegree_smul_contravariant_conjRegular huni hirr hcont
    (hsq.isSquareIntegrableVector huni hirr hcont φ) hfΦ hΦ_ne]
  exact hsq.norm_formalDegree_smul_contravariant_comp_wavelet_le huni hirr hcont hφ_norm _

/-- **Full-$L^2$ Wavelet Norm Bound for `integratedL1Op`**: `‖ρ(f)‖ ≤ ‖(Λ ⊗ R)(f Φ⁻¹)‖` on
`Lp ℂ 2 μ` for any unit vector `φ` (`‖φ‖ = 1`). -/
theorem norm_integratedL1Op_le_conjRegular (hsq : IsSquareIntegrable ρ μ)
    (huni : IsUnimodularGroup G) (hirr : ρ.IsIrreducibleUnitary) (hcont : ρ.IsStronglyContinuous)
    {φ : V} (hφ_norm : ‖φ‖ = 1) {f : G → ℂ}
    (hfΦ : Integrable (fun g ↦ f g * (diagonalWavelet ρ hirr.2.1 hcont φ g)⁻¹) μ)
    (hΦ_ne : ∀ᵐ g ∂μ, f g ≠ 0 → diagonalWavelet ρ hirr.2.1 hcont φ g ≠ 0) :
    ‖ρ.integratedL1Op hirr.2.1 hcont μ
        ((integrable_of_integrable_mul_diagonalWavelet_inv ρ hirr.2.1 hcont φ hfΦ hΦ_ne).toL1 f)‖ ≤
      ‖(conjRegularRep μ).integratedL1Op (isUnitary_conjRegularRep μ)
          (isStronglyContinuous_conjRegularRep μ) μ (hfΦ.toL1 _)‖ :=
  (hsq.norm_integratedL1Op_le_conjRegular_restrict_range huni hirr hcont hφ_norm hfΦ hΦ_ne).trans
    (norm_comp_subtypeL_le _ _)

/-- Support-bounded full-$L^2$ wavelet norm bound for `integratedL1Op`. -/
theorem norm_integratedL1Op_le_conjRegular_of_bounded_support (hsq : IsSquareIntegrable ρ μ)
    (huni : IsUnimodularGroup G) (hirr : ρ.IsIrreducibleUnitary) (hcont : ρ.IsStronglyContinuous)
    {φ : V} (hφ_norm : ‖φ‖ = 1) {f : G → ℂ} (hf : Integrable f μ) (hΦ_bdd : ∃ M : ℝ,
      ∀ g ∈ support f, diagonalWavelet ρ hirr.2.1 hcont φ g ≠ 0 ∧
        ‖(diagonalWavelet ρ hirr.2.1 hcont φ g)⁻¹‖ ≤ M) :
    ‖ρ.integratedL1Op hirr.2.1 hcont μ (hf.toL1 f)‖ ≤
      ‖(conjRegularRep μ).integratedL1Op (isUnitary_conjRegularRep μ)
          (isStronglyContinuous_conjRegularRep μ) μ
          ((integrable_mul_diagonalWavelet_inv_of_bounded_on_support ρ hirr.2.1 hcont φ
            hf hΦ_bdd).toL1 _)‖ := by
  obtain ⟨M, hM⟩ := hΦ_bdd
  exact hsq.norm_integratedL1Op_le_conjRegular huni hirr hcont hφ_norm
    (integrable_mul_diagonalWavelet_inv_of_bounded_on_support ρ hirr.2.1 hcont φ hf ⟨M, hM⟩)
    (Filter.Eventually.of_forall fun g hg ↦ (hM g hg).1)

/-- Global-boundedness full-$L^2$ wavelet norm bound for `integratedL1Op`. -/
theorem norm_integratedL1Op_le_conjRegular_of_bounded (hsq : IsSquareIntegrable ρ μ)
    (huni : IsUnimodularGroup G) (hirr : ρ.IsIrreducibleUnitary) (hcont : ρ.IsStronglyContinuous)
    {φ : V} (hφ_norm : ‖φ‖ = 1) {f : G → ℂ} (hf : Integrable f μ) (hΦ_bdd : ∃ M : ℝ, ∀ g : G,
      diagonalWavelet ρ hirr.2.1 hcont φ g ≠ 0 ∧ ‖(diagonalWavelet ρ hirr.2.1 hcont φ g)⁻¹‖ ≤ M) :
    ‖ρ.integratedL1Op hirr.2.1 hcont μ (hf.toL1 f)‖ ≤
      ‖(conjRegularRep μ).integratedL1Op (isUnitary_conjRegularRep μ)
          (isStronglyContinuous_conjRegularRep μ) μ
          ((integrable_mul_diagonalWavelet_inv_of_bounded_on_support ρ hirr.2.1 hcont φ hf
            (let ⟨M, hM⟩ := hΦ_bdd; ⟨M, fun g _ ↦ hM g⟩)).toL1 _)‖ :=
  let ⟨M, hM⟩ := hΦ_bdd
  hsq.norm_integratedL1Op_le_conjRegular_of_bounded_support huni hirr hcont hφ_norm hf
    ⟨M, fun g _ ↦ hM g⟩

/-- **Image-Restricted Wavelet Norm Bound for `relativeConvL1Op`**: when `‖φ‖ = 1`, `‖ρ(f)‖` is
bounded by the operator norm of `(Λ ⊗ R)(f (Φ ∘ s)⁻¹)` restricted to the range of `W_φ^ρ`. -/
theorem norm_relativeConvL1Op_le_conjRegular_restrict_range (hsq : IsSquareIntegrable ρ μ)
    (huni : IsUnimodularGroup G) (hirr : ρ.IsIrreducibleUnitary) (hcont : ρ.IsStronglyContinuous)
    {H : Subgroup G} {s : G ⧸ H → G} (hs_cont : Continuous s)
    (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H)) (ν : Measure (G ⧸ H))
    [ν.InnerRegularCompactLTTop] {φ : V} (hφ_norm : ‖φ‖ = 1) {f : G ⧸ H → ℂ}
    (hfΦ : Integrable (fun x ↦ f x * (diagonalWavelet ρ hirr.2.1 hcont φ (s x))⁻¹) ν)
    (hΦ_ne : ∀ᵐ x ∂ν, f x ≠ 0 → diagonalWavelet ρ hirr.2.1 hcont φ (s x) ≠ 0) :
    ‖relativeConvL1Op ρ hirr.2.1 hcont hs_cont hs_inv ν
        ((integrable_of_integrable_mul_diagonalWavelet_comp_inv ρ hirr.2.1 hcont hs_cont φ
          hfΦ hΦ_ne).toL1 f)‖ ≤
      ‖(relativeConvL1Op (conjRegularRep μ) (isUnitary_conjRegularRep μ)
          (isStronglyContinuous_conjRegularRep μ) hs_cont hs_inv ν (hfΦ.toL1 _)).comp
        (LinearMap.range (waveletTransformL2 ρ
          (hsq.isSquareIntegrableVector huni hirr hcont φ) : V →ₗ[ℂ] Lp ℂ 2 μ)).subtypeL‖ := by
  rw [hsq.relativeConvL1Op_eq_formalDegree_smul_contravariant_conjRegular huni hirr hcont
    hs_cont hs_inv ν (hsq.isSquareIntegrableVector huni hirr hcont φ) hfΦ hΦ_ne]
  exact hsq.norm_formalDegree_smul_contravariant_comp_wavelet_le huni hirr hcont hφ_norm _

/-- **Full-$L^2$ Wavelet Norm Bound for `relativeConvL1Op`**: `‖ρ(f)‖ ≤ ‖(Λ ⊗ R)(f (Φ ∘ s)⁻¹)‖` on
`Lp ℂ 2 μ` for any unit vector `φ` (`‖φ‖ = 1`). -/
theorem norm_relativeConvL1Op_le_conjRegular (hsq : IsSquareIntegrable ρ μ)
    (huni : IsUnimodularGroup G) (hirr : ρ.IsIrreducibleUnitary) (hcont : ρ.IsStronglyContinuous)
    {H : Subgroup G} {s : G ⧸ H → G} (hs_cont : Continuous s)
    (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H)) (ν : Measure (G ⧸ H))
    [ν.InnerRegularCompactLTTop] {φ : V} (hφ_norm : ‖φ‖ = 1) {f : G ⧸ H → ℂ}
    (hfΦ : Integrable (fun x ↦ f x * (diagonalWavelet ρ hirr.2.1 hcont φ (s x))⁻¹) ν)
    (hΦ_ne : ∀ᵐ x ∂ν, f x ≠ 0 → diagonalWavelet ρ hirr.2.1 hcont φ (s x) ≠ 0) :
    ‖relativeConvL1Op ρ hirr.2.1 hcont hs_cont hs_inv ν
        ((integrable_of_integrable_mul_diagonalWavelet_comp_inv ρ hirr.2.1 hcont hs_cont φ
          hfΦ hΦ_ne).toL1 f)‖ ≤
      ‖relativeConvL1Op (conjRegularRep μ) (isUnitary_conjRegularRep μ)
          (isStronglyContinuous_conjRegularRep μ) hs_cont hs_inv ν (hfΦ.toL1 _)‖ :=
  (hsq.norm_relativeConvL1Op_le_conjRegular_restrict_range huni hirr hcont hs_cont hs_inv ν
    hφ_norm hfΦ hΦ_ne).trans (norm_comp_subtypeL_le _ _)

/-- Support-bounded full-$L^2$ wavelet norm bound for `relativeConvL1Op`. -/
theorem norm_relativeConvL1Op_le_conjRegular_of_bounded_support (hsq : IsSquareIntegrable ρ μ)
    (huni : IsUnimodularGroup G) (hirr : ρ.IsIrreducibleUnitary) (hcont : ρ.IsStronglyContinuous)
    {H : Subgroup G} {s : G ⧸ H → G} (hs_cont : Continuous s)
    (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H)) (ν : Measure (G ⧸ H))
    [ν.InnerRegularCompactLTTop] {φ : V} (hφ_norm : ‖φ‖ = 1) {f : G ⧸ H → ℂ} (hf : Integrable f ν)
    (hΦ_bdd : ∃ M : ℝ, ∀ x ∈ support f, diagonalWavelet ρ hirr.2.1 hcont φ (s x) ≠ 0 ∧
      ‖(diagonalWavelet ρ hirr.2.1 hcont φ (s x))⁻¹‖ ≤ M) :
    ‖relativeConvL1Op ρ hirr.2.1 hcont hs_cont hs_inv ν (hf.toL1 f)‖ ≤
      ‖relativeConvL1Op (conjRegularRep μ) (isUnitary_conjRegularRep μ)
          (isStronglyContinuous_conjRegularRep μ) hs_cont hs_inv ν
          ((integrable_mul_diagonalWavelet_comp_inv_of_bounded_on_support ρ hirr.2.1 hcont hs_cont
            φ hf hΦ_bdd).toL1 _)‖ := by
  obtain ⟨M, hM⟩ := hΦ_bdd
  exact hsq.norm_relativeConvL1Op_le_conjRegular huni hirr hcont hs_cont hs_inv ν hφ_norm
    (integrable_mul_diagonalWavelet_comp_inv_of_bounded_on_support ρ hirr.2.1 hcont hs_cont φ hf
      ⟨M, hM⟩) (Filter.Eventually.of_forall fun x hx ↦ (hM x hx).1)

/-- Global-boundedness full-$L^2$ wavelet norm bound for `relativeConvL1Op`. -/
theorem norm_relativeConvL1Op_le_conjRegular_of_bounded (hsq : IsSquareIntegrable ρ μ)
    (huni : IsUnimodularGroup G) (hirr : ρ.IsIrreducibleUnitary) (hcont : ρ.IsStronglyContinuous)
    {H : Subgroup G} {s : G ⧸ H → G} (hs_cont : Continuous s)
    (hs_inv : RightInverse s (QuotientGroup.mk : G → G ⧸ H)) (ν : Measure (G ⧸ H))
    [ν.InnerRegularCompactLTTop] {φ : V} (hφ_norm : ‖φ‖ = 1) {f : G ⧸ H → ℂ} (hf : Integrable f ν)
    (hΦ_bdd : ∃ M : ℝ, ∀ x : G ⧸ H, diagonalWavelet ρ hirr.2.1 hcont φ (s x) ≠ 0 ∧
      ‖(diagonalWavelet ρ hirr.2.1 hcont φ (s x))⁻¹‖ ≤ M) :
    ‖relativeConvL1Op ρ hirr.2.1 hcont hs_cont hs_inv ν (hf.toL1 f)‖ ≤
      ‖relativeConvL1Op (conjRegularRep μ) (isUnitary_conjRegularRep μ)
          (isStronglyContinuous_conjRegularRep μ) hs_cont hs_inv ν
          ((integrable_mul_diagonalWavelet_comp_inv_of_bounded_on_support ρ hirr.2.1 hcont hs_cont
            φ hf (let ⟨M, hM⟩ := hΦ_bdd; ⟨M, fun x _ ↦ hM x⟩)).toL1 _)‖ :=
  let ⟨M, hM⟩ := hΦ_bdd
  hsq.norm_relativeConvL1Op_le_conjRegular_of_bounded_support huni hirr hcont hs_cont hs_inv ν
    hφ_norm hf ⟨M, fun x _ ↦ hM x⟩

end IsSquareIntegrable

end WaveletNormEstimation

end Papers.arxiv_1307_3882
