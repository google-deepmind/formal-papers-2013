module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kisil, "Boundedness of Relative
Convolutions on Nilpotent Lie Groups", arXiv:1307.3882 (v1), https://arxiv.org/abs/1307.3882
(Zb. Pr. Inst. Mat. NAN Ukr., 10(2013), N 4-5, pp. 185-189). Original paper copyright (c) 2013
V.V. Kisil, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_1307_3882.EquivariantWavelet
public import Papers.arxiv_1307_3882.GodementSchur

/-!
# Modulo-Subgroup Wavelet Transforms, Godement–Schur Orthogonality, and Formal Degree

This module formalizes modulo-$Z_0$ square-integrable vectors, $L^2(G / Z_0, \mu_0)$ wavelet and
contravariant transforms, their intertwining relations, modulo-$Z_0$ Godement–Schur orthogonality
and formal degree, and the infinite-quotient-measure obstruction to global boundedness of
$(\Phi \circ s_0)^{-1}$, from Sections 2–3 of Vladimir V. Kisil, *"Boundedness of Relative
Convolutions on Nilpotent Lie Groups"* (`arXiv:1307.3882v1`), under standard Lean axioms:

1. **Modulo-$Z_0$ square-integrable vectors and $L^2$ transforms**: `IsModSquareIntegrableVector`,
   `modWaveletTransformL2` ($\mathcal{W}_\phi^\rho$, continuous via the closed graph theorem), and
   `modContravariantTransformL2` ($\mathcal{M}_\psi^\rho$).
2. **Intertwining**: `kirillovInducedRep_modWaveletTransformL2`,
   `modContravariantTransformL2_kirillovInducedRep`,
   `modContravariantTransformL2_comp_modWaveletTransformL2_comm`,
   `modRightRegularRep_modWaveletTransformL2`, and `modConjRegularRep_modWaveletTransformL2`.
3. **Modulo-$Z_0$ Godement–Schur orthogonality**: `IsModSquareIntegrable`,
   `IsModSquareIntegrable.isModSquareIntegrableVector`,
   `IsModSquareIntegrable.existsUnique_modFormalDegree`, and
   `IsModSquareIntegrable.modFormalDegree` ($d_{\rho, \mu_0} > 0$).
4. **Infinite-quotient-measure obstruction**:
   `not_bounded_inv_diagonalWavelet_comp_of_measure_univ_eq_top` shows $(\Phi \circ s_0)^{-1}$
   cannot be uniformly bounded across $G / Z_0$ when $\mu_0(G / Z_0) = \infty$.

## Main declarations

* `IsModSquareIntegrableVector`, `IsModSquareIntegrableVector.{add,smul,map}`,
  `modWaveletTransformL2`, `modContravariantTransformL2`.
* `kirillovInducedRep_modWaveletTransformL2`, `modContravariantTransformL2_kirillovInducedRep`,
  `modContravariantTransformL2_comp_modWaveletTransformL2_comm`,
  `modRightRegularRep_modWaveletTransformL2`, `modConjRegularRep_modWaveletTransformL2`.
* `IsModSquareIntegrable`, `IsModSquareIntegrable.{isModSquareIntegrableVector,
  existsUnique_modFormalDegree,modFormalDegree,modFormalDegree_pos,modFormalDegree_spec,
  inner_modWaveletTransformL2}`, `not_bounded_inv_diagonalWavelet_comp_of_measure_univ_eq_top`.

## Source correspondence

* Section 2 (lines 264–282 of `nilpotent-boundedness-howe.tex`) & Section 3, Proposition 3
  (Eq. (12), lines 364–397): `IsModSquareIntegrableVector`,
  `modWaveletTransformL2`, `modContravariantTransformL2`,
  `kirillovInducedRep_modWaveletTransformL2`, `modRightRegularRep_modWaveletTransformL2`,
  `modConjRegularRep_modWaveletTransformL2`, `IsModSquareIntegrable`,
  `IsModSquareIntegrable.modFormalDegree`, `IsModSquareIntegrable.modFormalDegree_spec`,
  `IsModSquareIntegrable.inner_modWaveletTransformL2`.

## Formalization notes

* Section 3, Proposition 3 (`arXiv:1307.3882v1`, lines 364–370): when $\mu_0(G / Z_0) = \infty$,
  `not_bounded_inv_diagonalWavelet_comp_of_measure_univ_eq_top` shows $(\Phi \circ s_0)^{-1}$
  cannot be globally bounded across $G / Z_0$ for any modulo-$Z_0$ square-integrable vector $\phi$;
  boundedness of $f \cdot (\Phi \circ s)^{-1}$ holds on bounded-support kernels or on quotients
  $G / H$ where $\Phi \circ s$ is bounded away from zero (see `Papers/arxiv-1307.3882/README.md`,
  `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1307_3882

open ContRepresentation Filter Function MeasureTheory Set Topology
open scoped BoundedContinuousFunction ComplexConjugate ENNReal InnerProductSpace NNReal

/-! ### Modulo-`Z₀` square-integrable vectors -/

section VectorDef

variable {G V : Type*} [Group G] {Z₀ : Subgroup G} [MeasurableSpace (G ⧸ Z₀)]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A vector `φ : V` is **square-integrable modulo `Z₀`** with respect to section `s₀` and
quotient measure `μ₀` when every matrix coefficient `q ↦ ⟪ρ (s₀ q) φ, v⟫_ℂ` belongs to
`L²(G ⧸ Z₀, μ₀)`. -/
def IsModSquareIntegrableVector (ρ : ContRepresentation ℂ G V) (s₀ : G ⧸ Z₀ → G)
    (μ₀ : Measure (G ⧸ Z₀)) (φ : V) : Prop :=
  ∀ v : V, MemLp (fun q : G ⧸ Z₀ ↦ ⟪ρ (s₀ q) φ, v⟫_ℂ) 2 μ₀

/-- Definitional unfolding of `IsModSquareIntegrableVector`. -/
theorem isModSquareIntegrableVector_def (ρ : ContRepresentation ℂ G V) (s₀ : G ⧸ Z₀ → G)
    (μ₀ : Measure (G ⧸ Z₀)) (φ : V) : IsModSquareIntegrableVector ρ s₀ μ₀ φ =
      ∀ v : V, MemLp (fun q : G ⧸ Z₀ ↦ ⟪ρ (s₀ q) φ, v⟫_ℂ) 2 μ₀ := by rfl

/-- Characterization of `IsModSquareIntegrableVector` by `L²` membership of coset wavelet matrix
coefficients. -/
@[simp, grind =]
theorem isModSquareIntegrableVector_iff (ρ : ContRepresentation ℂ G V) (s₀ : G ⧸ Z₀ → G)
    (μ₀ : Measure (G ⧸ Z₀)) (φ : V) : IsModSquareIntegrableVector ρ s₀ μ₀ φ ↔
      ∀ v : V, MemLp (fun q : G ⧸ Z₀ ↦ ⟪ρ (s₀ q) φ, v⟫_ℂ) 2 μ₀ := by rfl

/-- The zero vector is modulo-`Z₀` square-integrable. -/
theorem isModSquareIntegrableVector_zero (ρ : ContRepresentation ℂ G V) (s₀ : G ⧸ Z₀ → G)
    (μ₀ : Measure (G ⧸ Z₀)) : IsModSquareIntegrableVector ρ s₀ μ₀ 0 := fun _ ↦ by
  simpa only [map_zero, inner_zero_left, ← Pi.zero_def] using
    (MemLp.zero : MemLp (0 : G ⧸ Z₀ → ℂ) 2 μ₀)

namespace IsModSquareIntegrableVector

/-- Modulo-`Z₀` square-integrable vectors are closed under addition. -/
theorem add {ρ : ContRepresentation ℂ G V} {s₀ : G ⧸ Z₀ → G} {μ₀ : Measure (G ⧸ Z₀)} {φ₁ φ₂ : V}
    (h₁ : IsModSquareIntegrableVector ρ s₀ μ₀ φ₁) (h₂ : IsModSquareIntegrableVector ρ s₀ μ₀ φ₂) :
    IsModSquareIntegrableVector ρ s₀ μ₀ (φ₁ + φ₂) := fun v ↦ by
  simpa only [map_add, inner_add_left, Pi.add_def] using (h₁ v).add (h₂ v)

/-- Modulo-`Z₀` square-integrable vectors are closed under complex scalar multiplication. -/
theorem smul {ρ : ContRepresentation ℂ G V} {s₀ : G ⧸ Z₀ → G} {μ₀ : Measure (G ⧸ Z₀)} (c : ℂ)
    {φ : V} (hφ : IsModSquareIntegrableVector ρ s₀ μ₀ φ) :
    IsModSquareIntegrableVector ρ s₀ μ₀ (c • φ) := fun v ↦ by
  simpa only [map_smul, inner_smul_left] using (hφ v).const_mul (starRingEnd ℂ c)

end IsModSquareIntegrableVector
end VectorDef

section VectorMap

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

namespace IsModSquareIntegrableVector

/-- When `ρ` acts by `star ∘ χ₀` on a normal subgroup `Z₀` (`hχ₀ : IsUnitaryChar χ₀`), acting by
`ρ g` preserves modulo-`Z₀` square-integrability of vectors with respect to any regular Haar
measure on `G ⧸ Z₀`. -/
theorem map {ρ : ContRepresentation ℂ G V} {Z₀ : Subgroup G} [Z₀.Normal] {s₀ : G ⧸ Z₀ → G}
    (hs₀_cont : Continuous s₀) (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀))
    {χ₀ : Z₀ →* ℂ} (hχ₀ : IsUnitaryChar χ₀)
    (hρ_Z : ∀ z : Z₀, ρ z = star (χ₀ z) • ContinuousLinearMap.id ℂ V)
    {μ₀ : Measure (G ⧸ Z₀)} [μ₀.IsHaarMeasure] [μ₀.Regular]
    {φ : V} (hφ : IsModSquareIntegrableVector ρ s₀ μ₀ φ) (g : G) :
    IsModSquareIntegrableVector ρ s₀ μ₀ (ρ g φ) := by
  have : BorelSpace (G ⧸ Z₀) := borelSpace_of_continuous_rightInverse hs₀_cont hs₀_inv
  obtain ⟨hχ₀_cont, hχ₀_norm⟩ := (isUnitaryChar_iff χ₀).mp hχ₀
  intro v
  have hmem : MemLp (fun q : G ⧸ Z₀ ↦ ⟪ρ (s₀ (q * (g : G ⧸ Z₀))) φ, v⟫_ℂ) 2 μ₀ :=
    (hφ v).comp_mul_right_of_regular (g : G ⧸ Z₀)
  have hcoc_cont : Continuous fun q : G ⧸ Z₀ ↦ χ₀ (rightSectionCocycle hs₀_inv g q) :=
    hχ₀_cont.comp ((continuous_rightSectionCocycle hs₀_cont hs₀_inv).comp
      (continuous_const.prodMk continuous_id))
  have heq : (fun q : G ⧸ Z₀ ↦ ⟪ρ (s₀ q) (ρ g φ), v⟫_ℂ) =
      fun q : G ⧸ Z₀ ↦ χ₀ (rightSectionCocycle hs₀_inv g q) *
        ⟪ρ (s₀ (q * (g : G ⧸ Z₀))) φ, v⟫_ℂ := by
    ext q
    have hfac := (section_mul_rightSectionCocycle_eq hs₀_inv g q).symm
    rw [← mul_apply_eq_comp, ← map_mul, hfac, map_mul, mul_apply_eq_comp, hρ_Z, _root_.smul_apply,
      ContinuousLinearMap.id_apply, map_smul, inner_smul_left, RCLike.star_def,
      starRingEnd_self_apply]
  rw [heq]
  exact hmem.norm.mono' (hcoc_cont.aestronglyMeasurable.mul hmem.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun q ↦ by rw [norm_mul, hχ₀_norm, one_mul])

end IsModSquareIntegrableVector
end VectorMap

/-! ### $L^2(G / Z_0, \mu_0)$ wavelet and contravariant transforms and intertwining -/

section ModWaveletTransformL2
section Def

variable {G V : Type*} [Group G] {Z₀ : Subgroup G} [MeasurableSpace (G ⧸ Z₀)]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- **$L^2$ modulo-`Z₀` wavelet transform** `W_φ^ρ : V →L[ℂ] Lp ℂ 2 μ₀` associated to a
modulo-`Z₀` square-integrable vector `φ : V`, sending `v` to the `L²(G ⧸ Z₀, μ₀)` class of
`q ↦ ⟪ρ (s₀ q) φ, v⟫_ℂ`. Continuity is established unconditionally via the closed graph theorem. -/
noncomputable def modWaveletTransformL2 (ρ : ContRepresentation ℂ G V) {s₀ : G ⧸ Z₀ → G}
    {μ₀ : Measure (G ⧸ Z₀)} {φ : V} (hφ : IsModSquareIntegrableVector ρ s₀ μ₀ φ) :
    V →L[ℂ] Lp ℂ 2 μ₀ :=
  let L : V →ₗ[ℂ] Lp ℂ 2 μ₀ :=
    { toFun := fun v ↦ (hφ v).toLp (fun q ↦ ⟪ρ (s₀ q) φ, v⟫_ℂ)
      map_add' := fun v₁ v₂ ↦ Lp.ext <| by
        filter_upwards [(hφ (v₁ + v₂)).coeFn_toLp, Lp.coeFn_add ((hφ v₁).toLp _) ((hφ v₂).toLp _),
          (hφ v₁).coeFn_toLp, (hφ v₂).coeFn_toLp] with q h₁₂ hadd h₁ h₂
        rw [h₁₂, hadd, Pi.add_apply, h₁, h₂, inner_add_right]
      map_smul' := fun c v ↦ Lp.ext <| by
        filter_upwards [(hφ (c • v)).coeFn_toLp, Lp.coeFn_smul c ((hφ v).toLp _),
          (hφ v).coeFn_toLp] with q hc hsmul hv
        rw [hc, RingHom.id_apply, hsmul, Pi.smul_apply, hv, inner_smul_right, smul_eq_mul] }
  { toLinearMap := L
    cont := L.continuous_of_seq_closed_graph fun u x y hu hgu ↦ by
      obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hgu).exists_seq_tendsto_ae
      have hae_u : ∀ᵐ q ∂μ₀, ∀ i : ℕ, (L (u (ns i)) : G ⧸ Z₀ → ℂ) q = ⟪ρ (s₀ q) φ, u (ns i)⟫_ℂ :=
        ae_all_iff.mpr fun i ↦ (hφ (u (ns i))).coeFn_toLp
      refine Lp.ext ?_
      filter_upwards [hns_ae, hae_u, (hφ x).coeFn_toLp] with q hq_lim hq_eq hx_eq
      have hpt : Tendsto (fun i ↦ (L (u (ns i)) : G ⧸ Z₀ → ℂ) q) atTop (𝓝 ⟪ρ (s₀ q) φ, x⟫_ℂ) := by
        simp_rw [hq_eq]; exact tendsto_const_nhds.inner (hu.comp hns_mono.tendsto_atTop)
      exact (tendsto_nhds_unique hq_lim hpt).trans hx_eq.symm }

/-- Definitional evaluation of `modWaveletTransformL2`. -/
theorem modWaveletTransformL2_def (ρ : ContRepresentation ℂ G V) {s₀ : G ⧸ Z₀ → G}
    {μ₀ : Measure (G ⧸ Z₀)} {φ : V} (hφ : IsModSquareIntegrableVector ρ s₀ μ₀ φ) (v : V) :
    modWaveletTransformL2 ρ hφ v =
      ((isModSquareIntegrableVector_iff ρ s₀ μ₀ φ).mp hφ v).toLp (fun q ↦ ⟪ρ (s₀ q) φ, v⟫_ℂ) := by
  rfl

/-- Almost-everywhere evaluation `(W_φ^ρ v)(q) = ⟪ρ (s₀ q) φ, v⟫_ℂ` of `modWaveletTransformL2`. -/
theorem coeFn_modWaveletTransformL2 (ρ : ContRepresentation ℂ G V) {s₀ : G ⧸ Z₀ → G}
    {μ₀ : Measure (G ⧸ Z₀)} {φ : V} (hφ : IsModSquareIntegrableVector ρ s₀ μ₀ φ) (v : V) :
    (modWaveletTransformL2 ρ hφ v : G ⧸ Z₀ → ℂ) =ᵐ[μ₀] fun q ↦ ⟪ρ (s₀ q) φ, v⟫_ℂ :=
  (hφ v).coeFn_toLp

/-- Additivity of `modWaveletTransformL2` in the mother wavelet `φ`. -/
theorem modWaveletTransformL2_add_left (ρ : ContRepresentation ℂ G V) {s₀ : G ⧸ Z₀ → G}
    {μ₀ : Measure (G ⧸ Z₀)} {φ₁ φ₂ : V} (h₁ : IsModSquareIntegrableVector ρ s₀ μ₀ φ₁)
    (h₂ : IsModSquareIntegrableVector ρ s₀ μ₀ φ₂) :
    modWaveletTransformL2 ρ (h₁.add h₂) =
      modWaveletTransformL2 ρ h₁ + modWaveletTransformL2 ρ h₂ := by
  ext1 v; refine Lp.ext ?_
  filter_upwards [coeFn_modWaveletTransformL2 ρ (h₁.add h₂) v,
    Lp.coeFn_add (modWaveletTransformL2 ρ h₁ v) (modWaveletTransformL2 ρ h₂ v),
    coeFn_modWaveletTransformL2 ρ h₁ v, coeFn_modWaveletTransformL2 ρ h₂ v] with q h₁₂ hadd ha hb
  rw [h₁₂, _root_.add_apply, hadd, Pi.add_apply, ha, hb, map_add, inner_add_left]

/-- Conjugate-linearity `W_{c • φ}^ρ = star c • W_φ^ρ` of `modWaveletTransformL2` in `φ`. -/
theorem modWaveletTransformL2_smul_left (ρ : ContRepresentation ℂ G V) {s₀ : G ⧸ Z₀ → G}
    {μ₀ : Measure (G ⧸ Z₀)} (c : ℂ) {φ : V} (hφ : IsModSquareIntegrableVector ρ s₀ μ₀ φ) :
    modWaveletTransformL2 ρ (hφ.smul c) = star c • modWaveletTransformL2 ρ hφ := by
  ext1 v; refine Lp.ext ?_
  filter_upwards [coeFn_modWaveletTransformL2 ρ (hφ.smul c) v,
    Lp.coeFn_smul (star c) (modWaveletTransformL2 ρ hφ v),
    coeFn_modWaveletTransformL2 ρ hφ v] with q hc hsmul hv
  rw [hc, _root_.smul_apply, hsmul, Pi.smul_apply, hv, map_smul, inner_smul_left,
    RCLike.star_def, smul_eq_mul]

/-- **$L^2$ modulo-`Z₀` contravariant transform** `M_ψ^ρ : Lp ℂ 2 μ₀ →L[ℂ] V`, `(W_ψ^ρ)†`. -/
noncomputable def modContravariantTransformL2 (ρ : ContRepresentation ℂ G V) {s₀ : G ⧸ Z₀ → G}
    {μ₀ : Measure (G ⧸ Z₀)} {ψ : V} (hψ : IsModSquareIntegrableVector ρ s₀ μ₀ ψ) :
    Lp ℂ 2 μ₀ →L[ℂ] V := (modWaveletTransformL2 ρ hψ).adjoint

/-- Definitional adjoint characterization of `modContravariantTransformL2`. -/
theorem modContravariantTransformL2_def (ρ : ContRepresentation ℂ G V) {s₀ : G ⧸ Z₀ → G}
    {μ₀ : Measure (G ⧸ Z₀)} {ψ : V} (hψ : IsModSquareIntegrableVector ρ s₀ μ₀ ψ) :
    modContravariantTransformL2 ρ hψ = (modWaveletTransformL2 ρ hψ).adjoint := by rfl

/-- Adjoint inner-product relation `⟪w, M_ψ^ρ F⟫_ℂ = ⟪W_ψ^ρ w, F⟫_ℂ`. -/
@[simp, grind =]
theorem inner_modContravariantTransformL2_eq (ρ : ContRepresentation ℂ G V) {s₀ : G ⧸ Z₀ → G}
    {μ₀ : Measure (G ⧸ Z₀)} {ψ : V} (hψ : IsModSquareIntegrableVector ρ s₀ μ₀ ψ) (w : V)
    (F : Lp ℂ 2 μ₀) :
    ⟪w, modContravariantTransformL2 ρ hψ F⟫_ℂ = ⟪modWaveletTransformL2 ρ hψ w, F⟫_ℂ := by
  rw [modContravariantTransformL2_def, ContinuousLinearMap.adjoint_inner_right]

/-- Additivity of `modContravariantTransformL2` in the analyzing vector `ψ`. -/
theorem modContravariantTransformL2_add_left (ρ : ContRepresentation ℂ G V) {s₀ : G ⧸ Z₀ → G}
    {μ₀ : Measure (G ⧸ Z₀)} {ψ₁ ψ₂ : V} (h₁ : IsModSquareIntegrableVector ρ s₀ μ₀ ψ₁)
    (h₂ : IsModSquareIntegrableVector ρ s₀ μ₀ ψ₂) :
    modContravariantTransformL2 ρ (h₁.add h₂) =
      modContravariantTransformL2 ρ h₁ + modContravariantTransformL2 ρ h₂ := by
  rw [modContravariantTransformL2_def, modContravariantTransformL2_def,
    modContravariantTransformL2_def, modWaveletTransformL2_add_left, map_add]

/-- Complex linearity `M_{c • ψ}^ρ = c • M_ψ^ρ` of `modContravariantTransformL2` in `ψ`. -/
theorem modContravariantTransformL2_smul_left (ρ : ContRepresentation ℂ G V) {s₀ : G ⧸ Z₀ → G}
    {μ₀ : Measure (G ⧸ Z₀)} (c : ℂ) {ψ : V} (hψ : IsModSquareIntegrableVector ρ s₀ μ₀ ψ) :
    modContravariantTransformL2 ρ (hψ.smul c) = c • modContravariantTransformL2 ρ hψ := by
  rw [modContravariantTransformL2_def, modContravariantTransformL2_def,
    modWaveletTransformL2_smul_left, ContinuousLinearMap.adjoint.map_smulₛₗ, RCLike.star_def,
    RingHomCompTriple.comp_apply, RingHom.id_apply]

end Def

section Intertwining

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

omit [LocallyCompactSpace G] in
/-- **Left induced-regular intertwining of `modWaveletTransformL2`**:
`kirillovInducedRep hs₀_cont hs₀_inv hχ₀ μ₀ g (W_φ^ρ v) = W_φ^ρ (ρ g v)` when `ρ` acts on `Z₀` by
`star ∘ χ₀`. -/
theorem kirillovInducedRep_modWaveletTransformL2 (ρ : ContRepresentation ℂ G V) (hρ : ρ.IsUnitary)
    {Z₀ : Subgroup G} {s₀ : G ⧸ Z₀ → G} (hs₀_cont : Continuous s₀)
    (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀)) {χ₀ : Z₀ →* ℂ}
    (hχ₀ : IsUnitaryChar χ₀) (hρ_Z : ∀ z : Z₀, ρ z = star (χ₀ z) • ContinuousLinearMap.id ℂ V)
    {μ₀ : Measure (G ⧸ Z₀)} [SMulInvariantMeasure G (G ⧸ Z₀) μ₀]
    {φ : V} (hφ : IsModSquareIntegrableVector ρ s₀ μ₀ φ) (g : G) (v : V) :
    kirillovInducedRep hs₀_cont hs₀_inv hχ₀ μ₀ g (modWaveletTransformL2 ρ hφ v) =
      modWaveletTransformL2 ρ hφ (ρ g v) := by
  have : BorelSpace (G ⧸ Z₀) := borelSpace_of_continuous_rightInverse hs₀_cont hs₀_inv
  refine Lp.ext ?_
  filter_upwards [coeFn_kirillovInducedRep hs₀_cont hs₀_inv hχ₀ μ₀ g (modWaveletTransformL2 ρ hφ v),
    (measurePreserving_smul g⁻¹ μ₀).quasiMeasurePreserving.ae (coeFn_modWaveletTransformL2 ρ hφ v),
    coeFn_modWaveletTransformL2 ρ hφ (ρ g v)] with q h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  have hmul_eq := inv_mul_section_eq_mul_mackeyCocycle hs₀_inv g q
  calc
    χ₀ (mackeyCocycle hs₀_inv g q) * ⟪ρ (s₀ (g⁻¹ • q)) φ, v⟫_ℂ
        = ⟪star (χ₀ (mackeyCocycle hs₀_inv g q)) • ρ (s₀ (g⁻¹ • q)) φ, v⟫_ℂ := by
          rw [inner_smul_left, RCLike.star_def, starRingEnd_self_apply]
    _ = ⟪ρ (s₀ (g⁻¹ • q)) (star (χ₀ (mackeyCocycle hs₀_inv g q)) • φ), v⟫_ℂ := by rw [map_smul]
    _ = ⟪ρ (s₀ (g⁻¹ • q) * (mackeyCocycle hs₀_inv g q : G)) φ, v⟫_ℂ := by
          rw [map_mul, mul_apply_eq_comp, hρ_Z (mackeyCocycle hs₀_inv g q), _root_.smul_apply,
            ContinuousLinearMap.id_apply]
    _ = ⟪ρ (g⁻¹ * s₀ q) φ, v⟫_ℂ := by rw [← hmul_eq]
    _ = ⟪ρ g⁻¹ (ρ (s₀ q) φ), v⟫_ℂ := by rw [map_mul, mul_apply_eq_comp]
    _ = ⟪ρ (s₀ q) φ, ρ g v⟫_ℂ := by rw [hρ.inner_map_left, inv_inv]

omit [LocallyCompactSpace G] in
/-- **Left induced-regular intertwining of `modContravariantTransformL2`**:
`M_ψ^ρ (kirillovInducedRep ... g F) = ρ g (M_ψ^ρ F)`. -/
theorem modContravariantTransformL2_kirillovInducedRep (ρ : ContRepresentation ℂ G V)
    (hρ : ρ.IsUnitary) {Z₀ : Subgroup G} {s₀ : G ⧸ Z₀ → G} (hs₀_cont : Continuous s₀)
    (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀)) {χ₀ : Z₀ →* ℂ}
    (hχ₀ : IsUnitaryChar χ₀) (hρ_Z : ∀ z : Z₀, ρ z = star (χ₀ z) • ContinuousLinearMap.id ℂ V)
    {μ₀ : Measure (G ⧸ Z₀)} [SMulInvariantMeasure G (G ⧸ Z₀) μ₀]
    {ψ : V} (hψ : IsModSquareIntegrableVector ρ s₀ μ₀ ψ) (g : G) (F : Lp ℂ 2 μ₀) :
    modContravariantTransformL2 ρ hψ (kirillovInducedRep hs₀_cont hs₀_inv hχ₀ μ₀ g F) =
      ρ g (modContravariantTransformL2 ρ hψ F) := by
  have : BorelSpace (G ⧸ Z₀) := borelSpace_of_continuous_rightInverse hs₀_cont hs₀_inv
  have hop : kirillovInducedRep hs₀_cont hs₀_inv hχ₀ μ₀ g⁻¹ ∘L modWaveletTransformL2 ρ hψ =
      modWaveletTransformL2 ρ hψ ∘L ρ g⁻¹ := ContinuousLinearMap.ext fun v ↦
    kirillovInducedRep_modWaveletTransformL2 ρ hρ hs₀_cont hs₀_inv hχ₀ hρ_Z hψ g⁻¹ v
  have hadj := congrArg ContinuousLinearMap.adjoint hop
  simp only [ContinuousLinearMap.adjoint_comp,
    (isUnitary_kirillovInducedRep hs₀_cont hs₀_inv hχ₀ μ₀).adjoint_eq_inv,
    hρ.adjoint_eq_inv, inv_inv, ← modContravariantTransformL2_def] at hadj
  exact congrArg (· F) hadj

omit [LocallyCompactSpace G] in
/-- **Self-intertwining of `M_ψ^ρ ∘L W_φ^ρ`**: `M_ψ^ρ ∘L W_φ^ρ` commutes with `ρ g` when `ρ` acts
by `star ∘ χ₀` on `Z₀`. -/
theorem modContravariantTransformL2_comp_modWaveletTransformL2_comm
    (ρ : ContRepresentation ℂ G V) (hρ : ρ.IsUnitary) {Z₀ : Subgroup G} {s₀ : G ⧸ Z₀ → G}
    (hs₀_cont : Continuous s₀) (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀))
    {χ₀ : Z₀ →* ℂ} (hχ₀ : IsUnitaryChar χ₀)
    (hρ_Z : ∀ z : Z₀, ρ z = star (χ₀ z) • ContinuousLinearMap.id ℂ V)
    {μ₀ : Measure (G ⧸ Z₀)} [SMulInvariantMeasure G (G ⧸ Z₀) μ₀] {φ ψ : V}
    (hφ : IsModSquareIntegrableVector ρ s₀ μ₀ φ) (hψ : IsModSquareIntegrableVector ρ s₀ μ₀ ψ)
    (g : G) : (modContravariantTransformL2 ρ hψ ∘L modWaveletTransformL2 ρ hφ) ∘L ρ g =
      ρ g ∘L (modContravariantTransformL2 ρ hψ ∘L modWaveletTransformL2 ρ hφ) := by
  ext v; simp only [ContinuousLinearMap.comp_apply,
    ← kirillovInducedRep_modWaveletTransformL2 ρ hρ hs₀_cont hs₀_inv hχ₀ hρ_Z hφ g v,
    modContravariantTransformL2_kirillovInducedRep ρ hρ hs₀_cont hs₀_inv hχ₀ hρ_Z hψ g]

/-- **Modulo-`Z₀` right regular intertwining of `modWaveletTransformL2`**:
`modRightRegularRep ... g (W_φ^ρ v) = W_{ρ g φ}^ρ v`. -/
theorem modRightRegularRep_modWaveletTransformL2 (ρ : ContRepresentation ℂ G V)
    {Z₀ : Subgroup G} [hN : Z₀.Normal] {s₀ : G ⧸ Z₀ → G} (hs₀_cont : Continuous s₀)
    (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀)) {χ₀ : Z₀ →* ℂ}
    (hχ₀ : IsUnitaryChar χ₀)
    (hχ₀_conj : ∀ (g : G) (z : Z₀), χ₀ ⟨g * (z : G) * g⁻¹, hN.conj_mem z z.2 g⟩ = χ₀ z)
    (hρ_Z : ∀ z : Z₀, ρ z = star (χ₀ z) • ContinuousLinearMap.id ℂ V)
    {μ₀ : Measure (G ⧸ Z₀)} [μ₀.IsHaarMeasure] [μ₀.Regular]
    (huni₀ : IsUnimodularGroup (G ⧸ Z₀)) {φ : V}
    (hφ : IsModSquareIntegrableVector ρ s₀ μ₀ φ) (g : G) (v : V) :
    modRightRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀ g (modWaveletTransformL2 ρ hφ v) =
      modWaveletTransformL2 ρ (hφ.map hs₀_cont hs₀_inv hχ₀ hρ_Z g) v := by
  have : BorelSpace (G ⧸ Z₀) := borelSpace_of_continuous_rightInverse hs₀_cont hs₀_inv
  refine Lp.ext ?_
  filter_upwards [coeFn_modRightRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀ g
      (modWaveletTransformL2 ρ hφ v),
    (Measure.quasiMeasurePreserving_mul_right_of_regular μ₀ (g : G ⧸ Z₀)).ae
      (coeFn_modWaveletTransformL2 ρ hφ v),
    coeFn_modWaveletTransformL2 ρ (hφ.map hs₀_cont hs₀_inv hχ₀ hρ_Z g) v] with q h₁ h₂ h₃
  rw [h₁, h₂, h₃, ← mul_apply_eq_comp, ← map_mul,
    ← section_mul_rightSectionCocycle_eq hs₀_inv g q, map_mul, mul_apply_eq_comp, hρ_Z,
    _root_.smul_apply, ContinuousLinearMap.id_apply, map_smul, inner_smul_left,
    RCLike.star_def, starRingEnd_self_apply]

/-- **Modulo-`Z₀` conjugation regular intertwining of `modWaveletTransformL2`**:
`modConjRegularRep ... g (W_φ^ρ v) = W_{ρ g φ}^ρ (ρ g v)`. -/
theorem modConjRegularRep_modWaveletTransformL2 (ρ : ContRepresentation ℂ G V) (hρ : ρ.IsUnitary)
    {Z₀ : Subgroup G} [hN : Z₀.Normal] {s₀ : G ⧸ Z₀ → G} (hs₀_cont : Continuous s₀)
    (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀)) {χ₀ : Z₀ →* ℂ}
    (hχ₀ : IsUnitaryChar χ₀)
    (hχ₀_conj : ∀ (g : G) (z : Z₀), χ₀ ⟨g * (z : G) * g⁻¹, hN.conj_mem z z.2 g⟩ = χ₀ z)
    (hρ_Z : ∀ z : Z₀, ρ z = star (χ₀ z) • ContinuousLinearMap.id ℂ V)
    {μ₀ : Measure (G ⧸ Z₀)} [μ₀.IsHaarMeasure] [μ₀.Regular]
    (huni₀ : IsUnimodularGroup (G ⧸ Z₀)) {φ : V}
    (hφ : IsModSquareIntegrableVector ρ s₀ μ₀ φ) (g : G) (v : V) :
    modConjRegularRep hs₀_cont hs₀_inv hχ₀ hχ₀_conj μ₀ huni₀ g (modWaveletTransformL2 ρ hφ v) =
      modWaveletTransformL2 ρ (hφ.map hs₀_cont hs₀_inv hχ₀ hρ_Z g) (ρ g v) := by
  rw [modConjRegularRep_apply,
    modRightRegularRep_modWaveletTransformL2 ρ hs₀_cont hs₀_inv hχ₀ hχ₀_conj hρ_Z huni₀ hφ g v,
    kirillovInducedRep_modWaveletTransformL2 ρ hρ hs₀_cont hs₀_inv hχ₀ hρ_Z
      (hφ.map hs₀_cont hs₀_inv hχ₀ hρ_Z g) g v]

end Intertwining
end ModWaveletTransformL2

/-! ### Modulo-`Z₀` Godement–Schur orthogonality, formal degree, and infinite-measure disproof -/

section ModGodementSchur
section Def

variable {G V : Type*} [Group G] {Z₀ : Subgroup G} [MeasurableSpace (G ⧸ Z₀)]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A representation `ρ` is **square-integrable modulo `Z₀`** with respect to section `s₀` and
measure `μ₀` when there exists at least one nonzero vector `φ₀ : V` whose wavelet coefficients
`q ↦ ⟪ρ (s₀ q) φ₀, v⟫_ℂ` lie in `L²(G ⧸ Z₀, μ₀)`. -/
def IsModSquareIntegrable (ρ : ContRepresentation ℂ G V) (s₀ : G ⧸ Z₀ → G)
    (μ₀ : Measure (G ⧸ Z₀)) : Prop :=
  ∃ φ₀ : V, φ₀ ≠ 0 ∧ IsModSquareIntegrableVector ρ s₀ μ₀ φ₀

/-- Definitional unfolding of `IsModSquareIntegrable`. -/
theorem isModSquareIntegrable_def (ρ : ContRepresentation ℂ G V) (s₀ : G ⧸ Z₀ → G)
    (μ₀ : Measure (G ⧸ Z₀)) : IsModSquareIntegrable ρ s₀ μ₀ =
      ∃ φ₀ : V, φ₀ ≠ 0 ∧ IsModSquareIntegrableVector ρ s₀ μ₀ φ₀ := by rfl

/-- Characterization of `IsModSquareIntegrable` by existence of a nonzero admissible vector. -/
@[simp, grind =]
theorem isModSquareIntegrable_iff (ρ : ContRepresentation ℂ G V) (s₀ : G ⧸ Z₀ → G)
    (μ₀ : Measure (G ⧸ Z₀)) : IsModSquareIntegrable ρ s₀ μ₀ ↔
      ∃ φ₀ : V, φ₀ ≠ 0 ∧ IsModSquareIntegrableVector ρ s₀ μ₀ φ₀ := by rfl

end Def

section UnimodularIrreducible

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

omit [CompleteSpace V] in
private theorem lintegral_enorm_mod_inner_sq_swap {ρ : ContRepresentation ℂ G V}
    (hρ : ρ.IsUnitary) {Z₀ : Subgroup G} [Z₀.Normal] {s₀ : G ⧸ Z₀ → G}
    (hs₀_cont : Continuous s₀) (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀))
    {χ₀ : Z₀ →* ℂ} (hχ₀ : IsUnitaryChar χ₀)
    (hρ_Z : ∀ z : Z₀, ρ z = star (χ₀ z) • ContinuousLinearMap.id ℂ V)
    {μ₀ : Measure (G ⧸ Z₀)} [μ₀.IsHaarMeasure] [μ₀.Regular] (huni₀ : IsUnimodularGroup (G ⧸ Z₀))
    (u w : V) :
    ∫⁻ q, ‖⟪ρ (s₀ q) w, u⟫_ℂ‖ₑ ^ (2 : ℝ) ∂μ₀ = ∫⁻ q, ‖⟪ρ (s₀ q) u, w⟫_ℂ‖ₑ ^ (2 : ℝ) ∂μ₀ := by
  have : BorelSpace (G ⧸ Z₀) := borelSpace_of_continuous_rightInverse hs₀_cont hs₀_inv
  obtain ⟨_, hχ₀_norm⟩ := (isUnitaryChar_iff χ₀).mp hχ₀
  have hswap (q : G ⧸ Z₀) : ‖⟪ρ (s₀ q⁻¹) u, w⟫_ℂ‖ₑ ^ (2 : ℝ) = ‖⟪ρ (s₀ q) w, u⟫_ℂ‖ₑ ^ (2 : ℝ) := by
    have hz_mem : (s₀ q⁻¹)⁻¹ * (s₀ q)⁻¹ ∈ Z₀ :=
      QuotientGroup.eq.mp (by rw [hs₀_inv, QuotientGroup.mk_inv, hs₀_inv])
    let z : Z₀ := ⟨(s₀ q⁻¹)⁻¹ * (s₀ q)⁻¹, hz_mem⟩
    have hs_inv : (s₀ q)⁻¹ = s₀ q⁻¹ * (z : G) := by dsimp only [z]; group
    calc
      ‖⟪ρ (s₀ q⁻¹) u, w⟫_ℂ‖ₑ ^ (2 : ℝ)
          = ‖starRingEnd ℂ (star (χ₀ z)) * ⟪ρ (s₀ q⁻¹) u, w⟫_ℂ‖ₑ ^ (2 : ℝ) := by
            rw [eNorm_mul, show ‖starRingEnd ℂ (star (χ₀ z))‖ₑ = 1 by
              rw [eNorm_eq_nnNorm, ENNReal.coe_eq_one, ← NNReal.coe_inj, coe_nnNorm,
                NNReal.coe_one]; simp [hχ₀_norm], one_mul]
      _ = ‖⟪ρ (s₀ q⁻¹) (star (χ₀ z) • u), w⟫_ℂ‖ₑ ^ (2 : ℝ) := by rw [map_smul, inner_smul_left]
      _ = ‖⟪ρ (s₀ q⁻¹ * (z : G)) u, w⟫_ℂ‖ₑ ^ (2 : ℝ) := by
            rw [map_mul, mul_apply_eq_comp, hρ_Z z, _root_.smul_apply, ContinuousLinearMap.id_apply]
      _ = ‖⟪ρ (s₀ q)⁻¹ u, w⟫_ℂ‖ₑ ^ (2 : ℝ) := by rw [← hs_inv]
      _ = ‖⟪u, ρ (s₀ q) w⟫_ℂ‖ₑ ^ (2 : ℝ) := by rw [hρ.inner_map_left, inv_inv]
      _ = ‖⟪ρ (s₀ q) w, u⟫_ℂ‖ₑ ^ (2 : ℝ) := by
            rw [← inner_conj_symm (ρ (s₀ q) w) u, RCLike.eNorm_conj]
  calc
    ∫⁻ q, ‖⟪ρ (s₀ q) w, u⟫_ℂ‖ₑ ^ (2 : ℝ) ∂μ₀
        = ∫⁻ q, ‖⟪ρ (s₀ q⁻¹) u, w⟫_ℂ‖ₑ ^ (2 : ℝ) ∂μ₀ := by simp_rw [hswap]
    _ = ∫⁻ q, Measure.modularCharacter q * ‖⟪ρ (s₀ q) u, w⟫_ℂ‖ₑ ^ (2 : ℝ) ∂μ₀ :=
      TauCeti.lintegral_inv_eq_lintegral_modularCharacter_mul_of_regular (μ := μ₀)
        (fun q ↦ ‖⟪ρ (s₀ q) u, w⟫_ℂ‖ₑ ^ (2 : ℝ))
    _ = ∫⁻ q, ‖⟪ρ (s₀ q) u, w⟫_ℂ‖ₑ ^ (2 : ℝ) ∂μ₀ :=
      lintegral_congr fun q ↦ by rw [huni₀ q, ENNReal.coe_one, one_mul]

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G]
  [BorelSpace G] in
private theorem lintegral_enorm_mod_inner_sq_eq_ofReal_norm_sq {ρ : ContRepresentation ℂ G V}
    {Z₀ : Subgroup G} [MeasurableSpace (G ⧸ Z₀)] {s₀ : G ⧸ Z₀ → G} {μ₀ : Measure (G ⧸ Z₀)}
    {u : V} (hu : IsModSquareIntegrableVector ρ s₀ μ₀ u) (w : V) :
    ∫⁻ q, ‖⟪ρ (s₀ q) u, w⟫_ℂ‖ₑ ^ (2 : ℝ) ∂μ₀ =
      ENNReal.ofReal (‖modWaveletTransformL2 ρ hu w‖ ^ 2) := by
  have huw := (isModSquareIntegrableVector_iff ρ s₀ μ₀ u).mp hu w
  have hnorm : ‖modWaveletTransformL2 ρ hu w‖ =
      (eLpNorm (fun q ↦ ⟪ρ (s₀ q) u, w⟫_ℂ) 2 μ₀).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_modWaveletTransformL2 ρ hu w)]
  have hlt : eLpNorm (fun q ↦ ⟪ρ (s₀ q) u, w⟫_ℂ) 2 μ₀ < ∞ := memLp_iff.mp huw
  have heq := eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    ENNReal.ofNat_ne_top huw.aestronglyMeasurable
  simp only [ENNReal.toReal_ofNat, one_div] at heq
  rw [hnorm, sq, ← ENNReal.toReal_mul, ← sq, ENNReal.ofReal_toReal (ENNReal.pow_ne_top hlt.ne), heq,
    ← ENNReal.rpow_natCast, Nat.cast_ofNat, ← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero,
    ENNReal.rpow_one]

omit [LocallyCompactSpace G] in
private theorem exists_nonneg_mod_schur_scalar {ρ : ContRepresentation ℂ G V}
    (hirr : ρ.IsIrreducibleUnitary) {Z₀ : Subgroup G} {s₀ : G ⧸ Z₀ → G}
    (hs₀_cont : Continuous s₀) (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀))
    {χ₀ : Z₀ →* ℂ} (hχ₀ : IsUnitaryChar χ₀)
    (hρ_Z : ∀ z : Z₀, ρ z = star (χ₀ z) • ContinuousLinearMap.id ℂ V)
    {μ₀ : Measure (G ⧸ Z₀)} [SMulInvariantMeasure G (G ⧸ Z₀) μ₀]
    {u : V} (hu : IsModSquareIntegrableVector ρ s₀ μ₀ u) :
    ∃ α : ℝ, 0 ≤ α ∧ modContravariantTransformL2 ρ hu ∘L modWaveletTransformL2 ρ hu =
        (α : ℂ) • ContinuousLinearMap.id ℂ V ∧
      ∀ w : V, ‖modWaveletTransformL2 ρ hu w‖ ^ 2 = α * ‖w‖ ^ 2 := by
  obtain ⟨hnt, hρ, hschur⟩ := (isIrreducibleUnitary_iff ρ).mp hirr
  obtain ⟨c, hc⟩ := hschur (modContravariantTransformL2 ρ hu ∘L modWaveletTransformL2 ρ hu)
    (modContravariantTransformL2_comp_modWaveletTransformL2_comm ρ hρ hs₀_cont hs₀_inv hχ₀
      hρ_Z hu hu)
  have hinner (w : V) :
      ((‖modWaveletTransformL2 ρ hu w‖ ^ 2 : ℝ) : ℂ) = c * ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    simpa only [ContinuousLinearMap.comp_apply, inner_modContravariantTransformL2_eq,
      _root_.smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow] using
      congrArg (fun T : V →L[ℂ] V ↦ ⟪w, T w⟫_ℂ) hc
  obtain ⟨w₀, hw₀⟩ := @exists_ne V hnt 0
  have hw₀_pos : 0 < ‖w₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw₀)
  let α : ℝ := ‖modWaveletTransformL2 ρ hu w₀‖ ^ 2 / ‖w₀‖ ^ 2
  have hc_eq : c = (α : ℂ) := by
    have h₀ := hinner w₀
    have hw₀_c : ((‖w₀‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw₀_pos.ne'
    calc
      c = c * ((‖w₀‖ ^ 2 : ℝ) : ℂ) / ((‖w₀‖ ^ 2 : ℝ) : ℂ) := (mul_div_cancel_right₀ c hw₀_c).symm
      _ = ((‖modWaveletTransformL2 ρ hu w₀‖ ^ 2 : ℝ) : ℂ) / ((‖w₀‖ ^ 2 : ℝ) : ℂ) := by rw [← h₀]
      _ = (α : ℂ) := by simp [α, Complex.ofReal_div]
  refine ⟨α, div_nonneg (sq_nonneg _) hw₀_pos.le, hc_eq ▸ hc, fun w ↦ ?_⟩
  have hw := hinner w; rw [hc_eq, ← Complex.ofReal_mul] at hw; exact Complex.ofReal_injective hw

private theorem mod_schur_scalar_eq_div {ρ : ContRepresentation ℂ G V}
    (hirr : ρ.IsIrreducibleUnitary) {Z₀ : Subgroup G} [Z₀.Normal] {s₀ : G ⧸ Z₀ → G}
    (hs₀_cont : Continuous s₀) (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀))
    {χ₀ : Z₀ →* ℂ} (hχ₀ : IsUnitaryChar χ₀)
    (hρ_Z : ∀ z : Z₀, ρ z = star (χ₀ z) • ContinuousLinearMap.id ℂ V)
    {μ₀ : Measure (G ⧸ Z₀)} [μ₀.IsHaarMeasure] [μ₀.Regular] (huni₀ : IsUnimodularGroup (G ⧸ Z₀))
    {φ₀ : V} (hφ₀_ne : φ₀ ≠ 0) (hφ₀ : IsModSquareIntegrableVector ρ s₀ μ₀ φ₀) {α₀ : ℝ}
    (hα₀_nn : 0 ≤ α₀) (hα₀_norm : ∀ w : V, ‖modWaveletTransformL2 ρ hφ₀ w‖ ^ 2 = α₀ * ‖w‖ ^ 2)
    {u : V} (hu : IsModSquareIntegrableVector ρ s₀ μ₀ u) {αu : ℝ} (hαu_nn : 0 ≤ αu)
    (hαu_norm : ∀ w : V, ‖modWaveletTransformL2 ρ hu w‖ ^ 2 = αu * ‖w‖ ^ 2) :
    αu = (α₀ / ‖φ₀‖ ^ 2) * ‖u‖ ^ 2 := by
  have hρ := ((isIrreducibleUnitary_iff ρ).mp hirr).2.1
  have hφ₀_sq_pos : 0 < ‖φ₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hφ₀_ne)
  have hswap : ENNReal.ofReal (αu * ‖φ₀‖ ^ 2) = ENNReal.ofReal (α₀ * ‖u‖ ^ 2) := by
    rw [← hαu_norm φ₀, ← lintegral_enorm_mod_inner_sq_eq_ofReal_norm_sq hu φ₀,
      lintegral_enorm_mod_inner_sq_swap hρ hs₀_cont hs₀_inv hχ₀ hρ_Z huni₀ φ₀ u,
      lintegral_enorm_mod_inner_sq_eq_ofReal_norm_sq hφ₀ u, hα₀_norm u]
  have hreal : αu * ‖φ₀‖ ^ 2 = α₀ * ‖u‖ ^ 2 :=
    (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg hαu_nn hφ₀_sq_pos.le)
      (mul_nonneg hα₀_nn (sq_nonneg _))).mp hswap
  calc
    αu = αu * ‖φ₀‖ ^ 2 / ‖φ₀‖ ^ 2 := (mul_div_cancel_right₀ αu hφ₀_sq_pos.ne').symm
    _ = α₀ * ‖u‖ ^ 2 / ‖φ₀‖ ^ 2 := by rw [hreal]
    _ = (α₀ / ‖φ₀‖ ^ 2) * ‖u‖ ^ 2 := mul_div_right_comm α₀ (‖u‖ ^ 2) (‖φ₀‖ ^ 2)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [BorelSpace G] in
private theorem norm_modWaveletTransformL2_self_pos {ρ : ContRepresentation ℂ G V}
    (hcont : ρ.IsStronglyContinuous) {Z₀ : Subgroup G} [Z₀.Normal] {s₀ : G ⧸ Z₀ → G}
    (hs₀_cont : Continuous s₀) (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀))
    {χ₀ : Z₀ →* ℂ} (hχ₀ : IsUnitaryChar χ₀)
    (hρ_Z : ∀ z : Z₀, ρ z = star (χ₀ z) • ContinuousLinearMap.id ℂ V)
    {μ₀ : Measure (G ⧸ Z₀)} [μ₀.IsHaarMeasure] {φ₀ : V} (hφ₀_ne : φ₀ ≠ 0)
    (hφ₀ : IsModSquareIntegrableVector ρ s₀ μ₀ φ₀) : 0 < ‖modWaveletTransformL2 ρ hφ₀ φ₀‖ := by
  by_contra hle
  have hzero : modWaveletTransformL2 ρ hφ₀ φ₀ = 0 := norm_le_zero_iff.mp (le_of_not_gt hle)
  have hae0 : (fun q : G ⧸ Z₀ ↦ ⟪ρ (s₀ q) φ₀, φ₀⟫_ℂ) =ᵐ[μ₀] 0 := by
    filter_upwards [(coeFn_modWaveletTransformL2 ρ hφ₀ φ₀).symm,
      hzero ▸ Lp.coeFn_zero ℂ 2 μ₀] with q hq₁ hq₂
    exact hq₁.trans hq₂
  let U : Set (G ⧸ Z₀) := {q : G ⧸ Z₀ | ⟪ρ (s₀ q) φ₀, φ₀⟫_ℂ ≠ 0}
  have hU_open : IsOpen U :=
    isOpen_ne_fun (((hcont φ₀).comp hs₀_cont).inner continuous_const) continuous_const
  let q₁ : G ⧸ Z₀ := 1
  have hq₁_mem : q₁ ∈ U := by
    change ⟪ρ (s₀ q₁) φ₀, φ₀⟫_ℂ ≠ 0
    have hz_mem : s₀ q₁ ∈ Z₀ := by
      simpa using Z₀.inv_mem (QuotientGroup.eq.mp (hs₀_inv q₁) : (s₀ q₁)⁻¹ * 1 ∈ Z₀)
    let z : Z₀ := ⟨s₀ q₁, hz_mem⟩
    have hval : ⟪ρ (s₀ q₁) φ₀, φ₀⟫_ℂ = χ₀ z * ((‖φ₀‖ ^ 2 : ℝ) : ℂ) := by
      change ⟪ρ (z : G) φ₀, φ₀⟫_ℂ = _
      rw [hρ_Z z, _root_.smul_apply, ContinuousLinearMap.id_apply, inner_smul_left,
        RCLike.star_def, starRingEnd_self_apply, inner_self_eq_norm_sq_to_K,
        RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
    obtain ⟨_, hχ₀_norm⟩ := (isUnitaryChar_iff χ₀).mp hχ₀
    have hχ_ne : χ₀ z ≠ 0 := fun h0 ↦ by
      have h1 : ‖χ₀ z‖ = 1 := hχ₀_norm z; rw [h0, norm_zero] at h1; exact zero_ne_one h1
    rw [hval]
    exact mul_ne_zero hχ_ne
      (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hφ₀_ne)).ne')
  exact (hU_open.measure_pos μ₀ ⟨q₁, hq₁_mem⟩).ne' (ae_iff.mp hae0)

namespace IsModSquareIntegrable

/-- **Every vector of an irreducible modulo-`Z₀` square-integrable representation on a unimodular
quotient `G ⧸ Z₀` is modulo-`Z₀` square-integrable**. -/
theorem isModSquareIntegrableVector {ρ : ContRepresentation ℂ G V}
    {Z₀ : Subgroup G} [Z₀.Normal] {s₀ : G ⧸ Z₀ → G} (hs₀_cont : Continuous s₀)
    (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀)) {χ₀ : Z₀ →* ℂ}
    (hχ₀ : IsUnitaryChar χ₀) (hρ_Z : ∀ z : Z₀, ρ z = star (χ₀ z) • ContinuousLinearMap.id ℂ V)
    {μ₀ : Measure (G ⧸ Z₀)} [μ₀.IsHaarMeasure] [μ₀.Regular] (hsq : IsModSquareIntegrable ρ s₀ μ₀)
    (huni₀ : IsUnimodularGroup (G ⧸ Z₀)) (hirr : ρ.IsIrreducibleUnitary)
    (hcont : ρ.IsStronglyContinuous) (φ : V) : IsModSquareIntegrableVector ρ s₀ μ₀ φ := by
  have : BorelSpace (G ⧸ Z₀) := borelSpace_of_continuous_rightInverse hs₀_cont hs₀_inv
  obtain ⟨φ₀, hφ₀_ne, hφ₀⟩ := hsq
  obtain ⟨α₀, hα₀_nn, -, hα₀_norm⟩ :=
    exists_nonneg_mod_schur_scalar hirr hs₀_cont hs₀_inv hχ₀ hρ_Z hφ₀
  let c₀ : ℝ := α₀ / ‖φ₀‖ ^ 2
  have hnorm_of_sq {u : V} (hu : IsModSquareIntegrableVector ρ s₀ μ₀ u) (v : V) :
      ∫⁻ q, ‖⟪ρ (s₀ q) u, v⟫_ℂ‖ₑ ^ (2 : ℝ) ∂μ₀ = ENNReal.ofReal (c₀ * ‖u‖ ^ 2 * ‖v‖ ^ 2) := by
    obtain ⟨αu, hαu_nn, -, hαu_norm⟩ :=
      exists_nonneg_mod_schur_scalar hirr hs₀_cont hs₀_inv hχ₀ hρ_Z hu
    rw [lintegral_enorm_mod_inner_sq_eq_ofReal_norm_sq hu v, hαu_norm v,
      mod_schur_scalar_eq_div hirr hs₀_cont hs₀_inv hχ₀ hρ_Z huni₀ hφ₀_ne hφ₀ hα₀_nn hα₀_norm
        hu hαu_nn hαu_norm]
  let S₀ : Submodule ℂ V := Submodule.span ℂ (Set.range fun x : G ↦ ρ x φ₀)
  have hS₀_sq : ∀ u ∈ S₀, IsModSquareIntegrableVector ρ s₀ μ₀ u := fun u hu ↦
    Submodule.span_induction (by rintro _ ⟨x, rfl⟩; exact hφ₀.map hs₀_cont hs₀_inv hχ₀ hρ_Z x)
      (isModSquareIntegrableVector_zero ρ s₀ μ₀) (fun _ _ _ _ h₁ h₂ ↦ h₁.add h₂)
      (fun a _ _ h₁ ↦ h₁.smul a) hu
  have hS₀_dense : S₀.topologicalClosure = ⊤ := by
    have hcl : IsClosed (S₀.topologicalClosure : Set V) := S₀.isClosed_topologicalClosure
    have hinv : ∀ x : G, ∀ u ∈ S₀.topologicalClosure, ρ x u ∈ S₀.topologicalClosure :=
      fun x u hu ↦ by
        have hsub : S₀.topologicalClosure ≤ S₀.topologicalClosure.comap (ρ x).toLinearMap :=
          S₀.topologicalClosure_minimal
            (Submodule.span_le.mpr fun _ hy ↦ by
              rcases hy with ⟨y, rfl⟩
              refine S₀.le_topologicalClosure (Submodule.subset_span ⟨x * y, ?_⟩)
              change ρ (x * y) φ₀ = ρ x (ρ y φ₀); rw [map_mul, mul_apply_eq_comp])
            (hcl.preimage (ρ x).continuous)
        exact hsub hu
    have hne : S₀.topologicalClosure ≠ ⊥ := fun hbot ↦ hφ₀_ne <| (Submodule.mem_bot ℂ).mp <|
      hbot ▸ S₀.le_topologicalClosure (Submodule.subset_span ⟨1, by simp⟩)
    exact (hirr.eq_bot_or_eq_top_of_isClosed_invariant S₀.topologicalClosure hcl hinv).resolve_left
      hne
  have hmem_cl : φ ∈ closure (S₀ : Set V) := by rw [← S₀.topologicalClosure_coe, hS₀_dense]; trivial
  choose u hu_mem hu_dist using fun n : ℕ ↦
    Metric.mem_closure_iff.mp hmem_cl (1 / (n + 1 : ℝ)) (by positivity)
  have hu_lim : Tendsto u atTop (𝓝 φ) :=
    tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ (dist_comm φ (u n) ▸ (hu_dist n).le)) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [isModSquareIntegrableVector_iff]; intro v
  have hf_meas : AEStronglyMeasurable (fun q : G ⧸ Z₀ ↦ ⟪ρ (s₀ q) φ, v⟫_ℂ) μ₀ :=
    (((hcont φ).comp hs₀_cont).inner continuous_const).aestronglyMeasurable
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    ENNReal.ofNat_ne_top hf_meas]; simp only [ENNReal.toReal_ofNat, one_div]
  have hpt_lim (q : G ⧸ Z₀) : Tendsto (fun n ↦ ‖⟪ρ (s₀ q) (u n), v⟫_ℂ‖ₑ ^ (2 : ℝ)) atTop
      (𝓝 (‖⟪ρ (s₀ q) φ, v⟫_ℂ‖ₑ ^ (2 : ℝ))) :=
    (ENNReal.continuous_rpow_const.tendsto _).comp <| (continuous_eNorm.tendsto _).comp <|
      (((ρ (s₀ q)).continuous.tendsto φ).comp hu_lim).inner tendsto_const_nhds
  have hfn_meas (n : ℕ) : Measurable (fun q : G ⧸ Z₀ ↦ ‖⟪ρ (s₀ q) (u n), v⟫_ℂ‖ₑ ^ (2 : ℝ)) :=
    ENNReal.continuous_rpow_const.measurable.comp (continuous_eNorm.measurable.comp
      ((((hcont (u n)).comp hs₀_cont).inner continuous_const).measurable))
  have hfatou : ∫⁻ q, ‖⟪ρ (s₀ q) φ, v⟫_ℂ‖ₑ ^ (2 : ℝ) ∂μ₀ ≤
      ENNReal.ofReal (c₀ * ‖φ‖ ^ 2 * ‖v‖ ^ 2) := by
    calc
      ∫⁻ q, ‖⟪ρ (s₀ q) φ, v⟫_ℂ‖ₑ ^ (2 : ℝ) ∂μ₀
          = ∫⁻ q, liminf (fun n ↦ ‖⟪ρ (s₀ q) (u n), v⟫_ℂ‖ₑ ^ (2 : ℝ)) atTop ∂μ₀ := by
        congr 1 with q; exact ((hpt_lim q).liminf_eq).symm
      _ ≤ liminf (fun n ↦ ∫⁻ q, ‖⟪ρ (s₀ q) (u n), v⟫_ℂ‖ₑ ^ (2 : ℝ) ∂μ₀) atTop :=
        lintegral_liminf_le (μ := μ₀) hfn_meas
      _ = liminf (fun n ↦ ENNReal.ofReal (c₀ * ‖u n‖ ^ 2 * ‖v‖ ^ 2)) atTop := by
        simp_rw [fun n ↦ hnorm_of_sq (hS₀_sq (u n) (hu_mem n)) v]
      _ = ENNReal.ofReal (c₀ * ‖φ‖ ^ 2 * ‖v‖ ^ 2) :=
        Tendsto.liminf_eq <| (ENNReal.continuous_ofReal.tendsto _).comp <|
          (((continuous_norm.tendsto φ).comp hu_lim).pow 2 |>.const_mul c₀).mul_const (‖v‖ ^ 2)
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top).ne

/-- **Modulo-`Z₀` Godement–Schur Orthogonality and Existence/Uniqueness of the Formal Degree**:
there exists a unique `d > 0` such that `M_ψ^ρ ∘L W_φ^ρ = ((d⁻¹ : ℝ) : ℂ) • ⟪φ, ψ⟫_ℂ • id` for
all `φ, ψ : V`. -/
theorem existsUnique_modFormalDegree {ρ : ContRepresentation ℂ G V}
    {Z₀ : Subgroup G} [Z₀.Normal] {s₀ : G ⧸ Z₀ → G} (hs₀_cont : Continuous s₀)
    (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀)) {χ₀ : Z₀ →* ℂ}
    (hχ₀ : IsUnitaryChar χ₀) (hρ_Z : ∀ z : Z₀, ρ z = star (χ₀ z) • ContinuousLinearMap.id ℂ V)
    {μ₀ : Measure (G ⧸ Z₀)} [μ₀.IsHaarMeasure] [μ₀.Regular] (hsq : IsModSquareIntegrable ρ s₀ μ₀)
    (huni₀ : IsUnimodularGroup (G ⧸ Z₀)) (hirr : ρ.IsIrreducibleUnitary)
    (hcont : ρ.IsStronglyContinuous) :
    ∃! d : ℝ, 0 < d ∧ ∀ φ ψ : V,
      modContravariantTransformL2 ρ
          (hsq.isModSquareIntegrableVector hs₀_cont hs₀_inv hχ₀ hρ_Z huni₀ hirr hcont ψ) ∘L
          modWaveletTransformL2 ρ
            (hsq.isModSquareIntegrableVector hs₀_cont hs₀_inv hχ₀ hρ_Z huni₀ hirr hcont φ) =
        ((d⁻¹ : ℝ) : ℂ) • ⟪φ, ψ⟫_ℂ • ContinuousLinearMap.id ℂ V := by
  have : BorelSpace (G ⧸ Z₀) := borelSpace_of_continuous_rightInverse hs₀_cont hs₀_inv
  have hV := hsq.isModSquareIntegrableVector hs₀_cont hs₀_inv hχ₀ hρ_Z huni₀ hirr hcont
  rcases hsq with ⟨φ₀, hφ₀_ne, hφ₀⟩
  obtain ⟨α₀, hα₀_nn, -, hα₀_norm⟩ :=
    exists_nonneg_mod_schur_scalar hirr hs₀_cont hs₀_inv hχ₀ hρ_Z hφ₀
  have hφ₀_sq_pos : 0 < ‖φ₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hφ₀_ne)
  have hα₀_pos : 0 < α₀ := by
    have hpos := sq_pos_of_pos
      (norm_modWaveletTransformL2_self_pos hcont hs₀_cont hs₀_inv hχ₀ hρ_Z hφ₀_ne hφ₀)
    rw [hα₀_norm φ₀] at hpos; exact pos_of_mul_pos_left hpos hφ₀_sq_pos.le
  let c₀ : ℝ := α₀ / ‖φ₀‖ ^ 2
  have hc₀_pos : 0 < c₀ := div_pos hα₀_pos hφ₀_sq_pos
  have hdiag (φ : V) : modContravariantTransformL2 ρ (hV φ) ∘L modWaveletTransformL2 ρ (hV φ) =
      (c₀ : ℂ) • ⟪φ, φ⟫_ℂ • ContinuousLinearMap.id ℂ V := by
    obtain ⟨αφ, hαφ_nn, hαφ_op, hαφ_norm⟩ :=
      exists_nonneg_mod_schur_scalar hirr hs₀_cont hs₀_inv hχ₀ hρ_Z (hV φ)
    rw [hαφ_op, mod_schur_scalar_eq_div hirr hs₀_cont hs₀_inv hχ₀ hρ_Z huni₀ hφ₀_ne hφ₀ hα₀_nn
        hα₀_norm (hV φ) hαφ_nn hαφ_norm,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_mul, smul_smul]
  let D : V → V → (V →L[ℂ] V) := fun φ ψ ↦
    (modContravariantTransformL2 ρ (hV ψ) ∘L modWaveletTransformL2 ρ (hV φ)) -
      (c₀ : ℂ) • ⟪φ, ψ⟫_ℂ • ContinuousLinearMap.id ℂ V
  have hD_diag (φ : V) : D φ φ = 0 := sub_eq_zero.mpr (hdiag φ)
  have hW_add (φ ψ : V) := modWaveletTransformL2_add_left ρ (hV φ) (hV ψ)
  have hM_add (φ ψ : V) := modContravariantTransformL2_add_left ρ (hV φ) (hV ψ)
  have hW_I (ψ : V) : modWaveletTransformL2 ρ (hV (Complex.I • ψ)) =
      -Complex.I • modWaveletTransformL2 ρ (hV ψ) := by
    simpa only [RCLike.star_def, Complex.conj_I] using
      modWaveletTransformL2_smul_left ρ Complex.I (hV ψ)
  have hM_I (ψ : V) := modContravariantTransformL2_smul_left ρ Complex.I (hV ψ)
  have hD_add_symm (φ ψ : V) : D φ ψ + D ψ φ = 0 := by
    have hexp : D (φ + ψ) (φ + ψ) = D φ φ + D φ ψ + D ψ φ + D ψ ψ := by
      dsimp only [D]
      rw [hW_add, hM_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
        ContinuousLinearMap.comp_add, inner_add_left, inner_add_right, inner_add_right,
        add_smul, add_smul, add_smul, smul_add, smul_add, smul_add]; abel_nf
    rw [hD_diag, hD_diag, hD_diag, zero_add, add_zero] at hexp; exact hexp.symm
  have hD_sub_symm (φ ψ : V) : D φ ψ - D ψ φ = 0 := by
    have hI := hD_add_symm φ (Complex.I • ψ)
    have h1 : D φ (Complex.I • ψ) = Complex.I • D φ ψ := by
      dsimp only [D]
      rw [hM_I, ContinuousLinearMap.smul_comp, inner_smul_right, mul_smul,
        smul_comm (c₀ : ℂ) Complex.I, smul_sub]
    have h2 : D (Complex.I • ψ) φ = -(Complex.I • D ψ φ) := by
      dsimp only [D]
      rw [hW_I, ContinuousLinearMap.comp_smulₛₗ, RingHom.id_apply, inner_smul_left,
        Complex.conj_I, neg_mul, neg_smul, neg_smul, mul_smul, smul_neg,
        smul_comm (c₀ : ℂ) Complex.I, smul_sub, neg_sub_neg]; abel_nf
    rw [h1, h2, ← sub_eq_add_neg, ← smul_sub] at hI
    exact (smul_eq_zero.mp hI).resolve_left Complex.I_ne_zero
  have hD_zero (φ ψ : V) : D φ ψ = 0 := by
    have h2 : (2 : ℂ) • D φ ψ = 0 := by
      rw [two_smul]
      calc
        D φ ψ + D φ ψ = (D φ ψ + D ψ φ) + (D φ ψ - D ψ φ) := by abel_nf
        _ = 0 := by rw [hD_add_symm, hD_sub_symm, add_zero]
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  refine ⟨c₀⁻¹, ⟨inv_pos.mpr hc₀_pos, fun φ ψ ↦ ?_⟩, fun d' ⟨_, hd'_eq⟩ ↦ ?_⟩
  · rw [inv_inv]; exact sub_eq_zero.mp (hD_zero φ ψ)
  · have hcmp : (((d'⁻¹ : ℝ) : ℂ) • ⟪φ₀, φ₀⟫_ℂ • ContinuousLinearMap.id ℂ V) φ₀ =
        ((c₀ : ℂ) • ⟪φ₀, φ₀⟫_ℂ • ContinuousLinearMap.id ℂ V) φ₀ := by
      rw [← hd'_eq φ₀ φ₀, sub_eq_zero.mp (hD_zero φ₀ φ₀)]
    simp only [_root_.smul_apply, ContinuousLinearMap.id_apply, smul_smul] at hcmp
    have hne_c : (⟪φ₀, φ₀⟫_ℂ : ℂ) ≠ 0 := inner_self_ne_zero.mpr hφ₀_ne
    have hmul : ((d'⁻¹ : ℝ) : ℂ) * ⟪φ₀, φ₀⟫_ℂ = (c₀ : ℂ) * ⟪φ₀, φ₀⟫_ℂ := by
      have hsub : (((d'⁻¹ : ℝ) : ℂ) * ⟪φ₀, φ₀⟫_ℂ - (c₀ : ℂ) * ⟪φ₀, φ₀⟫_ℂ) • φ₀ = 0 := by
        rw [sub_smul, hcmp, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hφ₀_ne)
    exact inv_injective (by rw [Complex.ofReal_injective (mul_right_cancel₀ hne_c hmul), inv_inv])

/-- **Modulo-`Z₀` formal degree** $d_{\rho, \mu_0} > 0$ of an irreducible modulo-`Z₀`
square-integrable unitary representation `ρ`. -/
noncomputable def modFormalDegree {ρ : ContRepresentation ℂ G V}
    {Z₀ : Subgroup G} [Z₀.Normal] {s₀ : G ⧸ Z₀ → G} (hs₀_cont : Continuous s₀)
    (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀)) {χ₀ : Z₀ →* ℂ}
    (hχ₀ : IsUnitaryChar χ₀) (hρ_Z : ∀ z : Z₀, ρ z = star (χ₀ z) • ContinuousLinearMap.id ℂ V)
    {μ₀ : Measure (G ⧸ Z₀)} [μ₀.IsHaarMeasure] [μ₀.Regular] (hsq : IsModSquareIntegrable ρ s₀ μ₀)
    (huni₀ : IsUnimodularGroup (G ⧸ Z₀)) (hirr : ρ.IsIrreducibleUnitary)
    (hcont : ρ.IsStronglyContinuous) : ℝ :=
  (hsq.existsUnique_modFormalDegree hs₀_cont hs₀_inv hχ₀ hρ_Z huni₀ hirr hcont).choose

/-- Definitional characterization of `IsModSquareIntegrable.modFormalDegree`. -/
theorem modFormalDegree_def {ρ : ContRepresentation ℂ G V}
    {Z₀ : Subgroup G} [Z₀.Normal] {s₀ : G ⧸ Z₀ → G} (hs₀_cont : Continuous s₀)
    (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀)) {χ₀ : Z₀ →* ℂ}
    (hχ₀ : IsUnitaryChar χ₀) (hρ_Z : ∀ z : Z₀, ρ z = star (χ₀ z) • ContinuousLinearMap.id ℂ V)
    {μ₀ : Measure (G ⧸ Z₀)} [μ₀.IsHaarMeasure] [μ₀.Regular] (hsq : IsModSquareIntegrable ρ s₀ μ₀)
    (huni₀ : IsUnimodularGroup (G ⧸ Z₀)) (hirr : ρ.IsIrreducibleUnitary)
    (hcont : ρ.IsStronglyContinuous) :
    hsq.modFormalDegree hs₀_cont hs₀_inv hχ₀ hρ_Z huni₀ hirr hcont =
      (hsq.existsUnique_modFormalDegree hs₀_cont hs₀_inv hχ₀ hρ_Z huni₀ hirr hcont).choose := by
  rfl

/-- Positivity `0 < d_{ρ, μ₀}` of the modulo-`Z₀` formal degree. -/
theorem modFormalDegree_pos {ρ : ContRepresentation ℂ G V}
    {Z₀ : Subgroup G} [Z₀.Normal] {s₀ : G ⧸ Z₀ → G} (hs₀_cont : Continuous s₀)
    (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀)) {χ₀ : Z₀ →* ℂ}
    (hχ₀ : IsUnitaryChar χ₀) (hρ_Z : ∀ z : Z₀, ρ z = star (χ₀ z) • ContinuousLinearMap.id ℂ V)
    {μ₀ : Measure (G ⧸ Z₀)} [μ₀.IsHaarMeasure] [μ₀.Regular] (hsq : IsModSquareIntegrable ρ s₀ μ₀)
    (huni₀ : IsUnimodularGroup (G ⧸ Z₀)) (hirr : ρ.IsIrreducibleUnitary)
    (hcont : ρ.IsStronglyContinuous) :
    0 < hsq.modFormalDegree hs₀_cont hs₀_inv hχ₀ hρ_Z huni₀ hirr hcont :=
  (hsq.existsUnique_modFormalDegree hs₀_cont hs₀_inv hχ₀ hρ_Z huni₀ hirr hcont).choose_spec.1.1

/-- **Modulo-`Z₀` Godement–Schur Orthogonality Operator Identity**:
`M_ψ^ρ ∘L W_φ^ρ = ((d_{ρ, μ₀}⁻¹ : ℝ) : ℂ) • ⟪φ, ψ⟫_ℂ • id`. -/
theorem modFormalDegree_spec {ρ : ContRepresentation ℂ G V}
    {Z₀ : Subgroup G} [Z₀.Normal] {s₀ : G ⧸ Z₀ → G} (hs₀_cont : Continuous s₀)
    (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀)) {χ₀ : Z₀ →* ℂ}
    (hχ₀ : IsUnitaryChar χ₀) (hρ_Z : ∀ z : Z₀, ρ z = star (χ₀ z) • ContinuousLinearMap.id ℂ V)
    {μ₀ : Measure (G ⧸ Z₀)} [μ₀.IsHaarMeasure] [μ₀.Regular] (hsq : IsModSquareIntegrable ρ s₀ μ₀)
    (huni₀ : IsUnimodularGroup (G ⧸ Z₀)) (hirr : ρ.IsIrreducibleUnitary)
    (hcont : ρ.IsStronglyContinuous) {φ ψ : V}
    (hφ : IsModSquareIntegrableVector ρ s₀ μ₀ φ) (hψ : IsModSquareIntegrableVector ρ s₀ μ₀ ψ) :
    modContravariantTransformL2 ρ hψ ∘L modWaveletTransformL2 ρ hφ =
      (((hsq.modFormalDegree hs₀_cont hs₀_inv hχ₀ hρ_Z huni₀ hirr hcont)⁻¹ : ℝ) : ℂ) •
        ⟪φ, ψ⟫_ℂ • ContinuousLinearMap.id ℂ V :=
  (hsq.existsUnique_modFormalDegree hs₀_cont hs₀_inv hχ₀ hρ_Z huni₀ hirr hcont).choose_spec.1.2 φ ψ

/-- **Modulo-`Z₀` Godement–Schur Inner-Product Identity** in $L^2(G / Z_0, \mu_0)$:
`⟪W_ψ^ρ w, W_φ^ρ v⟫_ℂ = ((d_{ρ, μ₀}⁻¹ : ℝ) : ℂ) * ⟪φ, ψ⟫_ℂ * ⟪w, v⟫_ℂ`. -/
theorem inner_modWaveletTransformL2 {ρ : ContRepresentation ℂ G V}
    {Z₀ : Subgroup G} [Z₀.Normal] {s₀ : G ⧸ Z₀ → G} (hs₀_cont : Continuous s₀)
    (hs₀_inv : RightInverse s₀ (QuotientGroup.mk : G → G ⧸ Z₀)) {χ₀ : Z₀ →* ℂ}
    (hχ₀ : IsUnitaryChar χ₀) (hρ_Z : ∀ z : Z₀, ρ z = star (χ₀ z) • ContinuousLinearMap.id ℂ V)
    {μ₀ : Measure (G ⧸ Z₀)} [μ₀.IsHaarMeasure] [μ₀.Regular] (hsq : IsModSquareIntegrable ρ s₀ μ₀)
    (huni₀ : IsUnimodularGroup (G ⧸ Z₀)) (hirr : ρ.IsIrreducibleUnitary)
    (hcont : ρ.IsStronglyContinuous) {φ ψ : V}
    (hφ : IsModSquareIntegrableVector ρ s₀ μ₀ φ) (hψ : IsModSquareIntegrableVector ρ s₀ μ₀ ψ)
    (w v : V) :
    ⟪modWaveletTransformL2 ρ hψ w, modWaveletTransformL2 ρ hφ v⟫_ℂ =
      (((hsq.modFormalDegree hs₀_cont hs₀_inv hχ₀ hρ_Z huni₀ hirr hcont)⁻¹ : ℝ) : ℂ) *
        ⟪φ, ψ⟫_ℂ * ⟪w, v⟫_ℂ := by
  rw [← inner_modContravariantTransformL2_eq, ← ContinuousLinearMap.comp_apply,
    hsq.modFormalDegree_spec hs₀_cont hs₀_inv hχ₀ hρ_Z huni₀ hirr hcont hφ hψ]
  simp [inner_smul_right, mul_assoc]

end IsModSquareIntegrable
end UnimodularIrreducible

/-- On a quotient `G ⧸ Z₀` of infinite measure (`μ₀ univ = ∞`), no vector `φ` square-integrable
modulo `Z₀` for a strongly continuous unitary representation `ρ` can have a nonvanishing coset
diagonal wavelet coefficient `q ↦ diagonalWavelet ρ hρ hcont φ (s₀ q)` with uniformly bounded
pointwise inverse across `G ⧸ Z₀`. -/
theorem not_bounded_inv_diagonalWavelet_comp_of_measure_univ_eq_top {G V : Type*} [Group G]
    [TopologicalSpace G] {Z₀ : Subgroup G} [MeasurableSpace (G ⧸ Z₀)]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {ρ : ContRepresentation ℂ G V} (hρ : ρ.IsUnitary) (hcont : ρ.IsStronglyContinuous)
    {s₀ : G ⧸ Z₀ → G} {μ₀ : Measure (G ⧸ Z₀)} (hμ₀ : μ₀ univ = ∞)
    {φ : V} (hφ : IsModSquareIntegrableVector ρ s₀ μ₀ φ) :
    ¬ ∃ M : ℝ, ∀ q : G ⧸ Z₀, diagonalWavelet ρ hρ hcont φ (s₀ q) ≠ 0 ∧
      ‖(diagonalWavelet ρ hρ hcont φ (s₀ q))⁻¹‖ ≤ M := by
  rintro ⟨M, hM⟩
  let Φ := diagonalWavelet ρ hρ hcont φ
  let q₀ : G ⧸ Z₀ := ((1 : G) : G ⧸ Z₀)
  have hM_pos : 0 < M := (norm_pos_iff.mpr (inv_ne_zero (hM q₀).1)).trans_le (hM q₀).2
  have hlow (q : G ⧸ Z₀) : ENNReal.ofReal (M⁻¹ ^ 2) ≤ ‖⟪ρ (s₀ q) φ, φ⟫_ℂ‖ₑ ^ (2 : ℝ) := by
    have hq : M⁻¹ ≤ ‖Φ (s₀ q)‖ :=
      inv_le_of_inv_le₀ (norm_pos_iff.mpr (hM q).1) (by simpa only [norm_inv] using (hM q).2)
    have hsq : M⁻¹ ^ 2 ≤ ‖⟪ρ (s₀ q) φ, φ⟫_ℂ‖ ^ 2 := by
      rw [← diagonalWavelet_apply ρ hρ hcont φ (s₀ q)]
      exact pow_le_pow_left₀ (inv_nonneg.mpr hM_pos.le) hq 2
    rw [← ofReal_norm, ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hsq
  have hφφ := (isModSquareIntegrableVector_iff ρ s₀ μ₀ φ).mp hφ φ
  have hlt : ∫⁻ q, ‖⟪ρ (s₀ q) φ, φ⟫_ℂ‖ₑ ^ (2 : ℝ) ∂μ₀ < ∞ := by
    have heq := eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      ENNReal.ofNat_ne_top hφφ.aestronglyMeasurable
    have hpow : (eLpNorm (fun q : G ⧸ Z₀ ↦ ⟪ρ (s₀ q) φ, φ⟫_ℂ) 2 μ₀) ^ (2 : ℝ) < ∞ :=
      ENNReal.rpow_lt_top_of_nonneg zero_le_two (memLp_iff.mp hφφ).ne
    simpa only [heq, ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), ENNReal.rpow_one] using hpow
  have hc_ne : ENNReal.ofReal (M⁻¹ ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (inv_pos.mpr hM_pos))).ne'
  have htop : ∫⁻ _ : G ⧸ Z₀, ENNReal.ofReal (M⁻¹ ^ 2) ∂μ₀ = ∞ := by
    rw [lintegral_const, hμ₀, ENNReal.mul_top hc_ne]
  exact hlt.ne (top_unique (htop ▸ lintegral_mono hlow))

end ModGodementSchur

end Papers.arxiv_1307_3882
