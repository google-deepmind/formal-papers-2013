module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kisil, "Boundedness of Relative
Convolutions on Nilpotent Lie Groups", arXiv:1307.3882 (v1), https://arxiv.org/abs/1307.3882
(Zb. Pr. Inst. Mat. NAN Ukr., 10(2013), N 4-5, pp. 185-189). Original paper copyright (c) 2013
V.V. Kisil, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.RepresentationTheory.Continuous.SmoothTDLC
public import PaperLib.Topology.LocallyCompactGroupLie.DixmierMalliavin
public import TauCeti.MeasureTheory.Function.Lp.GroupConvolution
public import TauCeti.RepresentationTheory.Continuous.LeftRegular.Basic

/-!
# Integrated Representations and Wavelet Transforms

This module formalizes Banach-space integrated representation operators, bounded continuous and
$L^2$ wavelet (covariant) transforms, $L^1$/$L^2$ contravariant transforms, and left/right/adjoint
regular intertwining relations of Vladimir V. Kisil, *Boundedness of Relative Convolutions on
Nilpotent Lie Groups*, `arXiv:1307.3882v1`, under standard Lean axioms:

1. **Banach-space integrated representations**: `IsUniformlyBounded` and `banachIntegratedL1Op`
   extend any strongly continuous uniformly bounded representation $\rho$ on a complex Banach space
   $V$ to $L^1(G, \mu; \mathbb{C}) \to \mathcal{B}(V)$ satisfying $\|\rho(k)\| \le C \|k\|_1$,
   $\rho(L_g k) = \rho(g) \circ \rho(k)$, and $\rho(k_1 \star k_2) = \rho(k_1) \circ \rho(k_2)$.
2. **Covariant transform into $C_b(G, \mathbb{C})$**: `waveletTransformBCF` and `diagonalWavelet`
   realize $[\mathcal{W}_\phi v](g) = \langle \rho(g)\phi, v \rangle_{\mathbb{C}}
   = \langle \phi, \rho(g^{-1})v \rangle_{\mathbb{C}}$ and $\Phi = \mathcal{W}_\phi \phi$
   (Mathlib's $\langle x, y \rangle_{\mathbb{C}}$, antilinear in $x$ and linear in $y$, matches the
   source's physics-convention pairing $\langle y, x \rangle$).
3. **Regular representations on $L^2(G, \mu)$**: reusing `MeasureTheory.Measure.leftRegular`,
   `rightRegularRep` and `conjRegularRep` ($\Lambda \otimes R$) wrap right and conjugation
   translations on $L^2(G, \mu)$, with unweighted almost-everywhere evaluation on unimodular groups.
4. **$L^1$ and $L^2$ contravariant and wavelet transforms**: `contravariantTransformL1`,
   `IsSquareIntegrableVector`, `waveletTransformL2` (continuous via the closed graph theorem), and
   `contravariantTransformL2` establish $L^1 \cap L^2$ compatibility and regular intertwining.

## Main declarations

* `Papers.arxiv_1307_3882.IsUniformlyBounded`, `Papers.arxiv_1307_3882.banachIntegratedL1Op`,
  `Papers.arxiv_1307_3882.banachIntegratedL1Op_convolutionL`,
  `Papers.arxiv_1307_3882.integratedL1Op_convolutionL`.
* `Papers.arxiv_1307_3882.waveletTransformBCF`, `Papers.arxiv_1307_3882.diagonalWavelet`,
  `Papers.arxiv_1307_3882.rightRegularRep`, `Papers.arxiv_1307_3882.conjRegularRep`.
* `Papers.arxiv_1307_3882.contravariantTransformL1`,
  `Papers.arxiv_1307_3882.IsSquareIntegrableVector`,
  `Papers.arxiv_1307_3882.waveletTransformL2`,
  `Papers.arxiv_1307_3882.contravariantTransformL2`,
  `Papers.arxiv_1307_3882.contravariantTransformL2_toLp_eq_contravariantTransformL1`,
  `Papers.arxiv_1307_3882.leftRegular_waveletTransformL2`,
  `Papers.arxiv_1307_3882.rightRegularRep_waveletTransformL2`,
  `Papers.arxiv_1307_3882.conjRegularRep_waveletTransformL2`.

## Source correspondence

* Section 1, Eq. (1) (lines 168–187 of `nilpotent-boundedness-howe.tex`): `IsUniformlyBounded`,
  `banachIntegratedL1Op`, `norm_banachIntegratedL1Op_le_of_bound`,
  `banachIntegratedL1Op_leftTranslation`, `banachIntegratedL1Op_convolutionL`,
  `integratedL1Op_convolutionL`.
* Section 2, Eq. (2) (lines 209–219): `waveletTransformBCF`,
  `waveletTransformBCF_eq_inner_inv`, `norm_waveletTransformBCF_le`, `diagonalWavelet`.
* Section 2, Eq. (3) (lines 220–232) and Section 3 (line 303):
  `MeasureTheory.Measure.leftRegular`, `rightRegularRep`, `conjRegularRep`,
  `waveletTransformBCF_apply_map_eq`, `waveletTransformBCF_map_apply_eq`,
  `leftRegular_waveletTransformL2`, `rightRegularRep_waveletTransformL2`,
  `conjRegularRep_waveletTransformL2`.
* Section 2, Eqs. (4)–(5) (lines 234–253): `contravariantTransformL1`,
  `contravariantTransformL1_leftTranslation`, `IsSquareIntegrableVector`, `waveletTransformL2`,
  `contravariantTransformL2`, `contravariantTransformL2_toLp_eq_contravariantTransformL1`,
  `contravariantTransformL2_leftRegular`,
  `contravariantTransformL2_comp_waveletTransformL2_comm`.
-/

public section

namespace Papers.arxiv_1307_3882

open ContRepresentation Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ComplexConjugate ENNReal InnerProductSpace NNReal

/-! ### Uniformly bounded representations and Banach-space integrated $L^1$ operators -/

section UniformlyBounded

variable {𝕜 G V : Type*} [NontriviallyNormedField 𝕜] [Monoid G]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- A continuous representation `ρ` on a normed space is **uniformly bounded** when there exists a
nonnegative constant `C` bounding the operator norm `‖ρ g‖ ≤ C` for all `g : G`. -/
def IsUniformlyBounded (ρ : ContRepresentation 𝕜 G V) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ g : G, ‖ρ g‖ ≤ C

/-- Definitional unfolding of `IsUniformlyBounded`. -/
theorem isUniformlyBounded_def (ρ : ContRepresentation 𝕜 G V) :
    IsUniformlyBounded ρ = (∃ C : ℝ, 0 ≤ C ∧ ∀ g : G, ‖ρ g‖ ≤ C) := by rfl

/-- Characterization of `IsUniformlyBounded` by a uniform nonnegative operator-norm bound. -/
@[simp, grind =]
theorem isUniformlyBounded_iff (ρ : ContRepresentation 𝕜 G V) :
    IsUniformlyBounded ρ ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ g : G, ‖ρ g‖ ≤ C := by rfl

end UniformlyBounded

/-- Every unitary representation on an inner product space is uniformly bounded (with bound `1`). -/
theorem isUniformlyBounded_of_isUnitary {𝕜 G V : Type*} [RCLike 𝕜] [Monoid G]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] {ρ : ContRepresentation 𝕜 G V}
    (hρ : ρ.IsUnitary) : IsUniformlyBounded ρ :=
  ⟨1, zero_le_one, hρ.norm_le_one⟩

section BanachIntegratedL1

private theorem norm_integral_smul_banach_orbit_le {G V : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {ρ : ContRepresentation ℂ G V}
    {C : ℝ} (hC : ∀ g : G, ‖ρ g‖ ≤ C) {μ : Measure G} {k : G → ℂ} (hk : Integrable k μ) (v : V) :
    ‖∫ g, k g • ρ g v ∂μ‖ ≤ C * (∫ g, ‖k g‖ ∂μ) * ‖v‖ := by
  calc
    ‖∫ g, k g • ρ g v ∂μ‖ ≤ ∫ g, ‖k g‖ * (C * ‖v‖) ∂μ := by
      refine norm_integral_le_of_norm_le (hk.norm.mul_const _) (.of_forall fun g ↦ ?_)
      rw [norm_smul]; gcongr; exact (ρ g).le_of_opNorm_le (hC g) v
    _ = C * (∫ g, ‖k g‖ ∂μ) * ‖v‖ := by rw [integral_mul_const]; ring

private theorem integrable_smul_banach_orbit {G V : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [R1Space G] [BorelSpace G] [NormedAddCommGroup V] [NormedSpace ℂ V]
    {ρ : ContRepresentation ℂ G V} (hcont : ρ.IsStronglyContinuous) {C : ℝ}
    (hC : ∀ g : G, ‖ρ g‖ ≤ C) {μ : Measure G} [μ.InnerRegularCompactLTTop] {k : G → ℂ}
    (hk : Integrable k μ) (v : V) : Integrable (fun g ↦ k g • ρ g v) μ := by
  refine (hk.norm.mul_const (C * ‖v‖)).mono'
    (hk.aefinStronglyMeasurable.aestronglyMeasurable_smul (hcont v)) (.of_forall fun g ↦ ?_)
  rw [norm_smul]; gcongr; exact (ρ g).le_of_opNorm_le (hC g) v

section Def

variable {G V : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [R1Space G]
  [BorelSpace G] [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- **Banach-space integrated $L^1(G, \mu)$ representation operator**
`ρ(k) v = ∫ g, k g • ρ g v ∂μ` of a strongly continuous uniformly bounded representation `ρ`. -/
noncomputable def banachIntegratedL1Op (ρ : ContRepresentation ℂ G V)
    (hcont : ρ.IsStronglyContinuous) (hbdd : IsUniformlyBounded ρ)
    (μ : Measure G) [μ.InnerRegularCompactLTTop] : (G →₁[μ] ℂ) →L[ℂ] (V →L[ℂ] V) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (fun (k : G →₁[μ] ℂ) (v : V) ↦ ∫ g, k g • ρ g v ∂μ)
      (fun k₁ k₂ v ↦ by
        rw [← integral_add
          (integrable_smul_banach_orbit hcont hbdd.choose_spec.2 (L1.integrable_coeFn k₁) v)
          (integrable_smul_banach_orbit hcont hbdd.choose_spec.2 (L1.integrable_coeFn k₂) v)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add k₁ k₂] with g hg; rw [hg, Pi.add_apply, add_smul])
      (fun c k v ↦ by
        rw [← integral_smul]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c k] with g hg; rw [hg, Pi.smul_apply, smul_eq_mul, mul_smul])
      (fun k v w ↦ by
        rw [← integral_add
          (integrable_smul_banach_orbit hcont hbdd.choose_spec.2 (L1.integrable_coeFn k) v)
          (integrable_smul_banach_orbit hcont hbdd.choose_spec.2 (L1.integrable_coeFn k) w)]
        simp_rw [map_add, smul_add])
      (fun c k v ↦ by rw [← integral_smul]; simp_rw [map_smul, smul_comm c]))
    hbdd.choose fun k v ↦ by
      change ‖∫ g, k g • ρ g v ∂μ‖ ≤ hbdd.choose * ‖k‖ * ‖v‖
      simpa only [L1.norm_eq_integral_norm] using
        norm_integral_smul_banach_orbit_le hbdd.choose_spec.2 (L1.integrable_coeFn k) v

/-- Definitional evaluation of `banachIntegratedL1Op`. -/
theorem banachIntegratedL1Op_def (ρ : ContRepresentation ℂ G V) (hcont : ρ.IsStronglyContinuous)
    (hbdd : IsUniformlyBounded ρ) (μ : Measure G) [μ.InnerRegularCompactLTTop] (k : G →₁[μ] ℂ)
    (v : V) : banachIntegratedL1Op ρ hcont hbdd μ k v = ∫ g, k g • ρ g v ∂μ := by rfl

/-- Pointwise Bochner-integral formula for `banachIntegratedL1Op`. -/
@[simp, grind =]
theorem banachIntegratedL1Op_apply (ρ : ContRepresentation ℂ G V) (hcont : ρ.IsStronglyContinuous)
    (hbdd : IsUniformlyBounded ρ) (μ : Measure G) [μ.InnerRegularCompactLTTop] (k : G →₁[μ] ℂ)
    (v : V) : banachIntegratedL1Op ρ hcont hbdd μ k v = ∫ g, k g • ρ g v ∂μ := by rfl

/-- Evaluation of `banachIntegratedL1Op` on `hk.toL1 k`. -/
theorem banachIntegratedL1Op_toL1 (ρ : ContRepresentation ℂ G V) (hcont : ρ.IsStronglyContinuous)
    (hbdd : IsUniformlyBounded ρ) (μ : Measure G) [μ.InnerRegularCompactLTTop] {k : G → ℂ}
    (hk : Integrable k μ) (v : V) :
    banachIntegratedL1Op ρ hcont hbdd μ (hk.toL1 k) v = ∫ g, k g • ρ g v ∂μ := by
  rw [banachIntegratedL1Op_apply]; refine integral_congr_ae ?_
  filter_upwards [hk.coeFn_toL1] with g hg; rw [hg]

/-- Operator-norm bound `‖ρ(k)‖ ≤ C * ‖k‖₁` when `‖ρ g‖ ≤ C` for all `g : G`. -/
theorem norm_banachIntegratedL1Op_le_of_bound (ρ : ContRepresentation ℂ G V)
    (hcont : ρ.IsStronglyContinuous) (hbdd : IsUniformlyBounded ρ) (μ : Measure G)
    [μ.InnerRegularCompactLTTop] {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ g : G, ‖ρ g‖ ≤ C) (k : G →₁[μ] ℂ) :
    ‖banachIntegratedL1Op ρ hcont hbdd μ k‖ ≤ C * ‖k‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC0 (norm_nonneg k)) fun v ↦ by
    simpa only [banachIntegratedL1Op_apply, L1.norm_eq_integral_norm] using
      norm_integral_smul_banach_orbit_le hC (L1.integrable_coeFn k) v

/-- **Left-translation equivariance**: `ρ(L_g k) = ρ(g) ∘L ρ(k)`. -/
theorem banachIntegratedL1Op_leftTranslation [IsTopologicalGroup G] [CompleteSpace V]
    (ρ : ContRepresentation ℂ G V) (hcont : ρ.IsStronglyContinuous) (hbdd : IsUniformlyBounded ρ)
    (μ : Measure G) [μ.IsMulLeftInvariant] [μ.InnerRegularCompactLTTop] (g : G) (k : G →₁[μ] ℂ) :
    banachIntegratedL1Op ρ hcont hbdd μ (Lp.leftTranslation μ 1 ℂ g k) =
      ρ g ∘L banachIntegratedL1Op ρ hcont hbdd μ k := by
  ext v
  rw [banachIntegratedL1Op_apply, ContinuousLinearMap.comp_apply, banachIntegratedL1Op_apply,
    ← (ρ g).integral_comp_comm
      (integrable_smul_banach_orbit hcont hbdd.choose_spec.2 (L1.integrable_coeFn k) v)]
  have hl : ∫ x, Lp.leftTranslation μ 1 ℂ g k x • ρ x v ∂μ = ∫ x, k (g⁻¹ * x) • ρ x v ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_leftTranslation (𝕜 := ℂ) g k] with x hx; rw [hx]
  rw [hl, ← integral_mul_left_eq_self (fun x ↦ k (g⁻¹ * x) • ρ x v) g]
  exact integral_congr_ae (.of_forall fun x ↦ by
    simp only [inv_mul_cancel_left, map_mul, mul_apply_eq_comp, map_smul])

/-- **$L^1$ Convolution Algebra Homomorphism**: `ρ(k₁ ⋆ k₂) = ρ(k₁) ∘L ρ(k₂)` on any complex
Banach space `V`. -/
theorem banachIntegratedL1Op_convolutionL [IsTopologicalGroup G] [CompleteSpace V]
    (ρ : ContRepresentation ℂ G V) (hcont : ρ.IsStronglyContinuous) (hbdd : IsUniformlyBounded ρ)
    (μ : Measure G) [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    (k₁ k₂ : G →₁[μ] ℂ) :
    banachIntegratedL1Op ρ hcont hbdd μ (Lp.convolutionL μ 1 ENNReal.one_ne_top k₁ k₂) =
      banachIntegratedL1Op ρ hcont hbdd μ k₁ ∘L banachIntegratedL1Op ρ hcont hbdd μ k₂ := by
  ext v
  let ev : (G →₁[μ] ℂ) →L[ℂ] V :=
    (ContinuousLinearMap.apply ℂ V v).comp (banachIntegratedL1Op ρ hcont hbdd μ)
  have hint := ev.integral_comp_comm
    (Lp.integrable_smul_leftTranslation ENNReal.one_ne_top (L1.integrable_coeFn k₁) k₂)
  change ev (Lp.convolutionL μ 1 ENNReal.one_ne_top k₁ k₂) = _
  rw [Lp.convolutionL_apply, ← hint]
  simp only [ev, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, map_smul,
    banachIntegratedL1Op_leftTranslation]
  exact (banachIntegratedL1Op_apply ρ hcont hbdd μ k₁
    (banachIntegratedL1Op ρ hcont hbdd μ k₂ v)).symm

end Def

section UnitarySpecialization

variable {G H : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [R1Space G]
  [BorelSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- On an inner product space, `banachIntegratedL1Op` agrees with `integratedL1Op` for unitary
representations. -/
theorem banachIntegratedL1Op_eq_integratedL1Op (ρ : ContRepresentation ℂ G H) (hρ : ρ.IsUnitary)
    (hcont : ρ.IsStronglyContinuous) (hbdd : IsUniformlyBounded ρ) (μ : Measure G)
    [μ.InnerRegularCompactLTTop] :
    banachIntegratedL1Op ρ hcont hbdd μ = ρ.integratedL1Op hρ hcont μ := by
  ext k v; rw [banachIntegratedL1Op_apply, integratedL1Op_apply]

/-- Left-translation equivariance `ρ(L_g k) = ρ(g) ∘L ρ(k)` for `integratedL1Op`. -/
theorem integratedL1Op_leftTranslation [IsTopologicalGroup G] [CompleteSpace H]
    (ρ : ContRepresentation ℂ G H) (hρ : ρ.IsUnitary) (hcont : ρ.IsStronglyContinuous)
    (μ : Measure G) [μ.IsMulLeftInvariant] [μ.InnerRegularCompactLTTop] (g : G) (k : G →₁[μ] ℂ) :
    ρ.integratedL1Op hρ hcont μ (Lp.leftTranslation μ 1 ℂ g k) =
      ρ g ∘L ρ.integratedL1Op hρ hcont μ k := by
  rw [← banachIntegratedL1Op_eq_integratedL1Op ρ hρ hcont (isUniformlyBounded_of_isUnitary hρ) μ]
  exact banachIntegratedL1Op_leftTranslation ρ hcont (isUniformlyBounded_of_isUnitary hρ) μ g k

/-- **$L^1$ Convolution Algebra Homomorphism** `ρ(k₁ ⋆ k₂) = ρ(k₁) ∘L ρ(k₂)` for unitary
representations on a Hilbert space. -/
theorem integratedL1Op_convolutionL [IsTopologicalGroup G] [CompleteSpace H]
    (ρ : ContRepresentation ℂ G H) (hρ : ρ.IsUnitary) (hcont : ρ.IsStronglyContinuous)
    (μ : Measure G) [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    (k₁ k₂ : G →₁[μ] ℂ) :
    ρ.integratedL1Op hρ hcont μ (Lp.convolutionL μ 1 ENNReal.one_ne_top k₁ k₂) =
      ρ.integratedL1Op hρ hcont μ k₁ ∘L ρ.integratedL1Op hρ hcont μ k₂ := by
  rw [← banachIntegratedL1Op_eq_integratedL1Op ρ hρ hcont (isUniformlyBounded_of_isUnitary hρ) μ]
  exact banachIntegratedL1Op_convolutionL ρ hcont (isUniformlyBounded_of_isUnitary hρ) μ k₁ k₂

end UnitarySpecialization

end BanachIntegratedL1

/-! ### Wavelet (covariant) transform into $C_b(G, \mathbb{C})$ -/

section WaveletTransformBCF

variable {G V : Type*} [TopologicalSpace G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- **Wavelet (covariant) transform** `W_φ : V →L[ℂ] (G →ᵇ ℂ)` of a strongly continuous unitary
representation `ρ` with mother wavelet `φ : V`, given by `[W_φ v](g) = ⟪ρ g φ, v⟫_ℂ`. -/
noncomputable def waveletTransformBCF [Monoid G] (ρ : ContRepresentation ℂ G V) (hρ : ρ.IsUnitary)
    (hcont : ρ.IsStronglyContinuous) (φ : V) : V →L[ℂ] (G →ᵇ ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ BoundedContinuousFunction.ofNormedAddCommGroup
        (fun g ↦ ⟪ρ g φ, v⟫_ℂ) ((hcont φ).inner continuous_const) (‖φ‖ * ‖v‖)
        (fun g ↦ hρ.norm_inner_map_le g φ v)
      map_add' := fun v₁ v₂ ↦ by ext g; simp [inner_add_right]
      map_smul' := fun c v ↦ by ext g; simp [inner_smul_right] }
    ‖φ‖ fun v ↦ BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
      (mul_nonneg (norm_nonneg φ) (norm_nonneg v)) (fun g ↦ hρ.norm_inner_map_le g φ v)

/-- Definitional evaluation of `waveletTransformBCF`. -/
theorem waveletTransformBCF_def [Monoid G] (ρ : ContRepresentation ℂ G V) (hρ : ρ.IsUnitary)
    (hcont : ρ.IsStronglyContinuous) (φ v : V) (g : G) :
    waveletTransformBCF ρ hρ hcont φ v g = ⟪ρ g φ, v⟫_ℂ := by rfl

/-- Pointwise inner-product formula for `waveletTransformBCF`. -/
@[simp, grind =]
theorem waveletTransformBCF_apply [Monoid G] (ρ : ContRepresentation ℂ G V) (hρ : ρ.IsUnitary)
    (hcont : ρ.IsStronglyContinuous) (φ v : V) (g : G) :
    waveletTransformBCF ρ hρ hcont φ v g = ⟪ρ g φ, v⟫_ℂ := by rfl

/-- Operator-norm bound `‖W_φ‖ ≤ ‖φ‖` for `waveletTransformBCF`. -/
theorem norm_waveletTransformBCF_le [Monoid G] (ρ : ContRepresentation ℂ G V) (hρ : ρ.IsUnitary)
    (hcont : ρ.IsStronglyContinuous) (φ : V) : ‖waveletTransformBCF ρ hρ hcont φ‖ ≤ ‖φ‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg φ) _

/-- **Diagonal wavelet matrix coefficient** `Φ = W_φ φ : G →ᵇ ℂ`, `Φ(g) = ⟪ρ g φ, φ⟫_ℂ`. -/
noncomputable def diagonalWavelet [Monoid G] (ρ : ContRepresentation ℂ G V) (hρ : ρ.IsUnitary)
    (hcont : ρ.IsStronglyContinuous) (φ : V) : G →ᵇ ℂ :=
  waveletTransformBCF ρ hρ hcont φ φ

/-- Definitional characterization of `diagonalWavelet` as `waveletTransformBCF` at `(φ, φ)`. -/
theorem diagonalWavelet_def [Monoid G] (ρ : ContRepresentation ℂ G V) (hρ : ρ.IsUnitary)
    (hcont : ρ.IsStronglyContinuous) (φ : V) :
    diagonalWavelet ρ hρ hcont φ = waveletTransformBCF ρ hρ hcont φ φ := by rfl

/-- Pointwise inner-product evaluation of `diagonalWavelet`. -/
@[simp, grind =]
theorem diagonalWavelet_apply [Monoid G] (ρ : ContRepresentation ℂ G V) (hρ : ρ.IsUnitary)
    (hcont : ρ.IsStronglyContinuous) (φ : V) (g : G) :
    diagonalWavelet ρ hρ hcont φ g = ⟪ρ g φ, φ⟫_ℂ := by rfl

/-- At the group identity `1`, the diagonal wavelet coefficient evaluates to `(‖φ‖ : ℂ) ^ 2`. -/
theorem diagonalWavelet_one [Monoid G] (ρ : ContRepresentation ℂ G V) (hρ : ρ.IsUnitary)
    (hcont : ρ.IsStronglyContinuous) (φ : V) :
    diagonalWavelet ρ hρ hcont φ 1 = (‖φ‖ : ℂ) ^ 2 := by
  simp [diagonalWavelet_apply, inner_self_eq_norm_sq_to_K]

/-- Supremum-norm bound `‖Φ‖ ≤ ‖φ‖ ^ 2` for `diagonalWavelet`. -/
theorem norm_diagonalWavelet_le [Monoid G] (ρ : ContRepresentation ℂ G V) (hρ : ρ.IsUnitary)
    (hcont : ρ.IsStronglyContinuous) (φ : V) : ‖diagonalWavelet ρ hρ hcont φ‖ ≤ ‖φ‖ ^ 2 := by
  rw [diagonalWavelet_def, sq]
  exact ((waveletTransformBCF ρ hρ hcont φ).le_opNorm φ).trans
    (mul_le_mul_of_nonneg_right (norm_waveletTransformBCF_le ρ hρ hcont φ) (norm_nonneg φ))

/-- Right-translation intertwining `[W_{ρ(g)φ} v](x) = [W_φ v](x * g)` on `G →ᵇ ℂ`. -/
theorem waveletTransformBCF_map_apply_eq [Monoid G] (ρ : ContRepresentation ℂ G V)
    (hρ : ρ.IsUnitary) (hcont : ρ.IsStronglyContinuous) (φ v : V) (g x : G) :
    waveletTransformBCF ρ hρ hcont (ρ g φ) v x = waveletTransformBCF ρ hρ hcont φ v (x * g) := by
  simp [map_mul]

/-- Unitary adjoint expression `[W_φ v](g) = ⟪φ, ρ g⁻¹ v⟫_ℂ` for `waveletTransformBCF`. -/
theorem waveletTransformBCF_eq_inner_inv [Group G] (ρ : ContRepresentation ℂ G V)
    (hρ : ρ.IsUnitary) (hcont : ρ.IsStronglyContinuous) (φ v : V) (g : G) :
    waveletTransformBCF ρ hρ hcont φ v g = ⟪φ, ρ g⁻¹ v⟫_ℂ := by
  rw [waveletTransformBCF_apply, hρ.inner_map_left]

/-- Conjugate-inversion symmetry `Φ(g⁻¹) = star (Φ(g))` of `diagonalWavelet`. -/
theorem diagonalWavelet_inv [Group G] (ρ : ContRepresentation ℂ G V) (hρ : ρ.IsUnitary)
    (hcont : ρ.IsStronglyContinuous) (φ : V) (g : G) :
    diagonalWavelet ρ hρ hcont φ g⁻¹ = star (diagonalWavelet ρ hρ hcont φ g) := by
  rw [diagonalWavelet_apply, diagonalWavelet_apply, hρ.inner_map_left, inv_inv,
    RCLike.star_def, inner_conj_symm]

/-- Left-translation intertwining `[W_φ (ρ g v)](x) = [W_φ v](g⁻¹ * x)` on `G →ᵇ ℂ`. -/
theorem waveletTransformBCF_apply_map_eq [Group G] (ρ : ContRepresentation ℂ G V)
    (hρ : ρ.IsUnitary) (hcont : ρ.IsStronglyContinuous) (φ v : V) (g x : G) :
    waveletTransformBCF ρ hρ hcont φ (ρ g v) x = waveletTransformBCF ρ hρ hcont φ v (g⁻¹ * x) := by
  rw [waveletTransformBCF_apply, waveletTransformBCF_apply, map_mul, mul_apply_eq_comp,
    hρ.inner_map_right]

end WaveletTransformBCF

/-! ### Unitary right and conjugation regular representations on $L^2(G, \mu)$ -/

private theorem leftRegular_eq_leftTranslation {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant] (g : G) (f : Lp ℂ 2 μ) :
    μ.leftRegular ℂ ℂ 2 g f = Lp.leftTranslation μ 2 ℂ g f := by
  refine Lp.ext ?_
  filter_upwards [Measure.coeFn_leftRegular (𝕜 := ℂ) μ 2 g f,
    Lp.coeFn_leftTranslation (𝕜 := ℂ) g f] with x h₁ h₂
  exact h₁.trans h₂.symm

section RightAndConjRegularRep

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- **Unitary right regular representation** `R` of `G` on `Lp ℂ 2 μ`, wrapping
`MeasureTheory.Lp.rightTranslation μ 2 ℂ`. -/
noncomputable def rightRegularRep (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    ContRepresentation ℂ G (Lp ℂ 2 μ) :=
  ContRepresentation.ofMonoidHom
    { toFun := fun g ↦ (Lp.rightTranslation μ 2 ℂ g).toLinearIsometry.toContinuousLinearMap
      map_one' := by ext f; simp
      map_mul' := fun g h ↦ by ext f; simp }

/-- Definitional evaluation of `rightRegularRep`. -/
theorem rightRegularRep_def (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (g : G) (f : Lp ℂ 2 μ) :
    rightRegularRep μ g f = Lp.rightTranslation μ 2 ℂ g f := by rfl

/-- Evaluation of `rightRegularRep` as `Lp.rightTranslation`. -/
@[simp, grind =]
theorem rightRegularRep_apply (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (g : G) (f : Lp ℂ 2 μ) : rightRegularRep μ g f = Lp.rightTranslation μ 2 ℂ g f := by rfl

/-- The right regular representation on `Lp ℂ 2 μ` is unitary. -/
theorem isUnitary_rightRegularRep (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    (rightRegularRep μ).IsUnitary :=
  (ContRepresentation.isUnitary_iff_norm_map _).mpr fun _ _ ↦ LinearIsometryEquiv.norm_map _ _

/-- The right regular representation on `Lp ℂ 2 μ` is strongly continuous. -/
theorem isStronglyContinuous_rightRegularRep (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    (rightRegularRep μ).IsStronglyContinuous := fun f ↦
  Lp.continuous_rightTranslation_apply (𝕜 := ℂ) ENNReal.ofNat_ne_top f

/-- On a unimodular group, `rightRegularRep` acts unweighted a.e. by `x ↦ f(x * g)`. -/
theorem coeFn_rightRegularRep (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (huni : IsUnimodularGroup G) (g : G) (f : Lp ℂ 2 μ) :
    (rightRegularRep μ g f : G → ℂ) =ᵐ[μ] fun x ↦ f (x * g) := by
  filter_upwards [Lp.coeFn_rightTranslation (𝕜 := ℂ) g f] with x hx
  rw [rightRegularRep_apply, hx, huni g⁻¹, NNReal.coe_one, Real.one_rpow, one_smul]

/-- **Conjugation regular representation** `Λ ⊗ R` of `G` on `Lp ℂ 2 μ`, defined by composing
the canonical left regular representation `μ.leftRegular ℂ ℂ 2 g` and `rightRegularRep μ g`. -/
noncomputable def conjRegularRep (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    ContRepresentation ℂ G (Lp ℂ 2 μ) :=
  ContRepresentation.ofMonoidHom
    { toFun := fun g ↦ μ.leftRegular ℂ ℂ 2 g ∘L rightRegularRep μ g
      map_one' := by ext f; simp
      map_mul' := fun g h ↦ by
        ext f
        simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, map_mul,
          leftRegular_eq_leftTranslation, rightRegularRep_apply]
        rw [Lp.leftTranslation_rightTranslation g h] }

/-- Definitional operator factorization of `conjRegularRep`. -/
theorem conjRegularRep_def (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (g : G) :
    conjRegularRep μ g = μ.leftRegular ℂ ℂ 2 g ∘L rightRegularRep μ g := by rfl

/-- Evaluation of `conjRegularRep` as `μ.leftRegular ℂ ℂ 2` composed with `rightRegularRep`. -/
@[simp, grind =]
theorem conjRegularRep_apply (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (g : G) (f : Lp ℂ 2 μ) :
    conjRegularRep μ g f = μ.leftRegular ℂ ℂ 2 g (rightRegularRep μ g f) := by
  rfl

/-- The conjugation regular representation on `Lp ℂ 2 μ` is unitary. -/
theorem isUnitary_conjRegularRep (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    (conjRegularRep μ).IsUnitary :=
  (ContRepresentation.isUnitary_iff_norm_map _).mpr fun g f ↦ by
    rw [conjRegularRep_apply, (μ.isUnitary_leftRegular).norm_map,
      (isUnitary_rightRegularRep μ).norm_map]

/-- The conjugation regular representation on `Lp ℂ 2 μ` is strongly continuous. -/
theorem isStronglyContinuous_conjRegularRep (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    (conjRegularRep μ).IsStronglyContinuous := fun f ↦
  (ContRepresentation.IsStronglyContinuous.continuous_prod
    (μ.isUnitary_leftRegular)
    (fun k ↦ μ.continuous_leftRegular_apply (𝕜 := ℂ) 2 ENNReal.ofNat_ne_top k)).comp
    (continuous_id.prodMk (isStronglyContinuous_rightRegularRep μ f))

/-- On a unimodular group, `conjRegularRep` acts a.e. by conjugation `x ↦ f(g⁻¹ * x * g)`. -/
theorem coeFn_conjRegularRep (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (huni : IsUnimodularGroup G) (g : G) (f : Lp ℂ 2 μ) :
    (conjRegularRep μ g f : G → ℂ) =ᵐ[μ] fun x ↦ f (g⁻¹ * x * g) := by
  filter_upwards [Measure.coeFn_leftRegular (𝕜 := ℂ) μ 2 g (rightRegularRep μ g f),
    (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae
      (coeFn_rightRegularRep μ huni g f)] with x hx₁ hx₂
  exact hx₁.trans hx₂

end RightAndConjRegularRep

/-! ### $L^1$ and $L^2$ contravariant and wavelet transforms -/

section ContravariantTransformL1

variable {G V : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [R1Space G]
  [BorelSpace G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- **$L^1$ contravariant transform** `M_ψ^ρ : (G →₁[μ] ℂ) →L[ℂ] V`, `k ↦ ρ(k) ψ`. -/
noncomputable def contravariantTransformL1 (ρ : ContRepresentation ℂ G V) (hρ : ρ.IsUnitary)
    (hcont : ρ.IsStronglyContinuous) (μ : Measure G) [μ.InnerRegularCompactLTTop] (ψ : V) :
    (G →₁[μ] ℂ) →L[ℂ] V :=
  (ContinuousLinearMap.apply ℂ V ψ).comp (ρ.integratedL1Op hρ hcont μ)

/-- Definitional evaluation of `contravariantTransformL1`. -/
theorem contravariantTransformL1_def (ρ : ContRepresentation ℂ G V) (hρ : ρ.IsUnitary)
    (hcont : ρ.IsStronglyContinuous) (μ : Measure G) [μ.InnerRegularCompactLTTop] (ψ : V)
    (k : G →₁[μ] ℂ) : contravariantTransformL1 ρ hρ hcont μ ψ k = ρ.integratedL1Op hρ hcont μ k ψ :=
  by rfl

/-- Evaluation of `contravariantTransformL1` via `integratedL1Op`. -/
@[simp, grind =]
theorem contravariantTransformL1_apply (ρ : ContRepresentation ℂ G V) (hρ : ρ.IsUnitary)
    (hcont : ρ.IsStronglyContinuous) (μ : Measure G) [μ.InnerRegularCompactLTTop] (ψ : V)
    (k : G →₁[μ] ℂ) : contravariantTransformL1 ρ hρ hcont μ ψ k = ρ.integratedL1Op hρ hcont μ k ψ :=
  by rfl

/-- Evaluation of `contravariantTransformL1` on `hk.toL1 k`. -/
theorem contravariantTransformL1_toL1 (ρ : ContRepresentation ℂ G V) (hρ : ρ.IsUnitary)
    (hcont : ρ.IsStronglyContinuous) (μ : Measure G) [μ.InnerRegularCompactLTTop]
    (ψ : V) {k : G → ℂ} (hk : Integrable k μ) :
    contravariantTransformL1 ρ hρ hcont μ ψ (hk.toL1 k) = ∫ g, k g • ρ g ψ ∂μ :=
  ρ.integratedL1Op_toL1 hρ hcont μ hk ψ

/-- Operator-norm bound `‖M_ψ^ρ‖ ≤ ‖ψ‖` for `contravariantTransformL1`. -/
theorem norm_contravariantTransformL1_le (ρ : ContRepresentation ℂ G V) (hρ : ρ.IsUnitary)
    (hcont : ρ.IsStronglyContinuous) (μ : Measure G) [μ.InnerRegularCompactLTTop] (ψ : V) :
    ‖contravariantTransformL1 ρ hρ hcont μ ψ‖ ≤ ‖ψ‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ψ) fun k ↦ by
    rw [contravariantTransformL1_apply, mul_comm]
    exact ((ρ.integratedL1Op hρ hcont μ k).le_opNorm ψ).trans
      (mul_le_mul_of_nonneg_right (ρ.norm_integratedL1Op_le hρ hcont μ k) (norm_nonneg ψ))

/-- Left-translation intertwining `M_ψ^ρ (L_g k) = ρ(g) (M_ψ^ρ k)` on `L¹(G, μ)`. -/
theorem contravariantTransformL1_leftTranslation [IsTopologicalGroup G] [CompleteSpace V]
    (ρ : ContRepresentation ℂ G V) (hρ : ρ.IsUnitary) (hcont : ρ.IsStronglyContinuous)
    (μ : Measure G) [μ.IsMulLeftInvariant] [μ.InnerRegularCompactLTTop]
    (ψ : V) (g : G) (k : G →₁[μ] ℂ) :
    contravariantTransformL1 ρ hρ hcont μ ψ (Lp.leftTranslation μ 1 ℂ g k) =
      ρ g (contravariantTransformL1 ρ hρ hcont μ ψ k) := by
  rw [contravariantTransformL1_apply, integratedL1Op_leftTranslation,
    ContinuousLinearMap.comp_apply, contravariantTransformL1_apply]

end ContravariantTransformL1

section SquareIntegrableVector

variable {G V : Type*} [MeasurableSpace G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A vector `φ : V` is **square-integrable** (admissible) for `ρ` with respect to `μ` when every
wavelet matrix coefficient `g ↦ ⟪ρ g φ, v⟫_ℂ` belongs to `L²(G, μ)`. -/
def IsSquareIntegrableVector [Monoid G] (ρ : ContRepresentation ℂ G V) (μ : Measure G) (φ : V) :
    Prop := ∀ v : V, MemLp (fun g : G ↦ ⟪ρ g φ, v⟫_ℂ) 2 μ

/-- Definitional unfolding of `IsSquareIntegrableVector`. -/
theorem isSquareIntegrableVector_def [Monoid G] (ρ : ContRepresentation ℂ G V) (μ : Measure G)
    (φ : V) : IsSquareIntegrableVector ρ μ φ = ∀ v : V, MemLp (fun g : G ↦ ⟪ρ g φ, v⟫_ℂ) 2 μ := by
  rfl

/-- Characterization of `IsSquareIntegrableVector` by `L²` membership of matrix coefficients. -/
@[simp, grind =]
theorem isSquareIntegrableVector_iff [Monoid G] (ρ : ContRepresentation ℂ G V) (μ : Measure G)
    (φ : V) : IsSquareIntegrableVector ρ μ φ ↔ ∀ v : V, MemLp (fun g : G ↦ ⟪ρ g φ, v⟫_ℂ) 2 μ := by
  rfl

/-- The zero vector is square-integrable for any representation and measure. -/
theorem isSquareIntegrableVector_zero [Monoid G] (ρ : ContRepresentation ℂ G V) (μ : Measure G) :
    IsSquareIntegrableVector ρ μ 0 := fun _ ↦ by
  simpa only [map_zero, inner_zero_left, ← Pi.zero_def] using (MemLp.zero : MemLp (0 : G → ℂ) 2 μ)

namespace IsSquareIntegrableVector

/-- Square-integrable vectors are closed under addition. -/
theorem add [Monoid G] {ρ : ContRepresentation ℂ G V} {μ : Measure G} {φ₁ φ₂ : V}
    (h₁ : IsSquareIntegrableVector ρ μ φ₁) (h₂ : IsSquareIntegrableVector ρ μ φ₂) :
    IsSquareIntegrableVector ρ μ (φ₁ + φ₂) := fun v ↦ by
  simpa only [map_add, inner_add_left, Pi.add_def] using (h₁ v).add (h₂ v)

/-- Square-integrable vectors are closed under complex scalar multiplication. -/
theorem smul [Monoid G] {ρ : ContRepresentation ℂ G V} {μ : Measure G} (c : ℂ) {φ : V}
    (hφ : IsSquareIntegrableVector ρ μ φ) : IsSquareIntegrableVector ρ μ (c • φ) := fun v ↦ by
  simpa only [map_smul, inner_smul_left] using (hφ v).const_mul (starRingEnd ℂ c)

/-- Acting by `ρ g` preserves square-integrability for any regular Haar measure. -/
theorem map [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [BorelSpace G] {ρ : ContRepresentation ℂ G V} {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {φ : V} (hφ : IsSquareIntegrableVector ρ μ φ) (g : G) :
    IsSquareIntegrableVector ρ μ (ρ g φ) := fun v ↦ by
  simpa only [map_mul, mul_apply_eq_comp] using (hφ v).comp_mul_right_of_regular g

end IsSquareIntegrableVector
end SquareIntegrableVector

section WaveletAndContravariantL2
section Def

variable {G V : Type*} [Monoid G] [MeasurableSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- **$L^2$ wavelet (covariant) transform** `W_φ^ρ : V →L[ℂ] Lp ℂ 2 μ` associated to a
square-integrable vector `φ : V`, sending `v` to the `L²(G, μ)` class of `g ↦ ⟪ρ g φ, v⟫_ℂ`
(continuous via the closed graph theorem). -/
noncomputable def waveletTransformL2 (ρ : ContRepresentation ℂ G V) {μ : Measure G} {φ : V}
    (hφ : IsSquareIntegrableVector ρ μ φ) : V →L[ℂ] Lp ℂ 2 μ :=
  let L : V →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun v ↦ (hφ v).toLp (fun g ↦ ⟪ρ g φ, v⟫_ℂ)
      map_add' := fun v₁ v₂ ↦ Lp.ext <| by
        filter_upwards [(hφ (v₁ + v₂)).coeFn_toLp, Lp.coeFn_add ((hφ v₁).toLp _) ((hφ v₂).toLp _),
          (hφ v₁).coeFn_toLp, (hφ v₂).coeFn_toLp] with g h₁₂ hadd h₁ h₂
        rw [h₁₂, hadd, Pi.add_apply, h₁, h₂, inner_add_right]
      map_smul' := fun c v ↦ Lp.ext <| by
        filter_upwards [(hφ (c • v)).coeFn_toLp, Lp.coeFn_smul c ((hφ v).toLp _),
          (hφ v).coeFn_toLp] with g hc hsmul hv
        rw [hc, RingHom.id_apply, hsmul, Pi.smul_apply, hv, inner_smul_right, smul_eq_mul] }
  { toLinearMap := L
    cont := L.continuous_of_seq_closed_graph fun u x y hu hgu ↦ by
      obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hgu).exists_seq_tendsto_ae
      have hae_u : ∀ᵐ g ∂μ, ∀ i : ℕ, (L (u (ns i)) : G → ℂ) g = ⟪ρ g φ, u (ns i)⟫_ℂ :=
        ae_all_iff.mpr fun i ↦ (hφ (u (ns i))).coeFn_toLp
      refine Lp.ext ?_
      filter_upwards [hns_ae, hae_u, (hφ x).coeFn_toLp] with g hg_lim hg_eq hx_eq
      have hpt : Tendsto (fun i ↦ (L (u (ns i)) : G → ℂ) g) atTop (𝓝 ⟪ρ g φ, x⟫_ℂ) := by
        simp_rw [hg_eq]; exact tendsto_const_nhds.inner (hu.comp hns_mono.tendsto_atTop)
      exact (tendsto_nhds_unique hg_lim hpt).trans hx_eq.symm }

/-- Definitional evaluation of `waveletTransformL2`. -/
theorem waveletTransformL2_def (ρ : ContRepresentation ℂ G V) {μ : Measure G} {φ : V}
    (hφ : IsSquareIntegrableVector ρ μ φ) (v : V) : waveletTransformL2 ρ hφ v =
      ((isSquareIntegrableVector_iff ρ μ φ).mp hφ v).toLp (fun g ↦ ⟪ρ g φ, v⟫_ℂ) := by rfl

/-- Almost-everywhere evaluation `(W_φ^ρ v)(g) = ⟪ρ g φ, v⟫_ℂ` of `waveletTransformL2`. -/
theorem coeFn_waveletTransformL2 (ρ : ContRepresentation ℂ G V) {μ : Measure G} {φ : V}
    (hφ : IsSquareIntegrableVector ρ μ φ) (v : V) :
    (waveletTransformL2 ρ hφ v : G → ℂ) =ᵐ[μ] fun g ↦ ⟪ρ g φ, v⟫_ℂ := (hφ v).coeFn_toLp

/-- Additivity of `waveletTransformL2` in the mother wavelet `φ`. -/
theorem waveletTransformL2_add_left (ρ : ContRepresentation ℂ G V) {μ : Measure G} {φ₁ φ₂ : V}
    (h₁ : IsSquareIntegrableVector ρ μ φ₁) (h₂ : IsSquareIntegrableVector ρ μ φ₂) :
    waveletTransformL2 ρ (h₁.add h₂) = waveletTransformL2 ρ h₁ + waveletTransformL2 ρ h₂ := by
  ext1 v; refine Lp.ext ?_
  filter_upwards [coeFn_waveletTransformL2 ρ (h₁.add h₂) v,
    Lp.coeFn_add (waveletTransformL2 ρ h₁ v) (waveletTransformL2 ρ h₂ v),
    coeFn_waveletTransformL2 ρ h₁ v, coeFn_waveletTransformL2 ρ h₂ v] with g h₁₂ hadd ha hb
  rw [h₁₂, add_apply, hadd, Pi.add_apply, ha, hb, map_add, inner_add_left]

/-- Conjugate-linearity `W_{c • φ}^ρ = star c • W_φ^ρ` of `waveletTransformL2` in `φ`. -/
theorem waveletTransformL2_smul_left (ρ : ContRepresentation ℂ G V) {μ : Measure G} (c : ℂ)
    {φ : V} (hφ : IsSquareIntegrableVector ρ μ φ) :
    waveletTransformL2 ρ (hφ.smul c) = star c • waveletTransformL2 ρ hφ := by
  ext1 v; refine Lp.ext ?_
  filter_upwards [coeFn_waveletTransformL2 ρ (hφ.smul c) v,
    Lp.coeFn_smul (star c) (waveletTransformL2 ρ hφ v),
    coeFn_waveletTransformL2 ρ hφ v] with g hc hsmul hv
  rw [hc, _root_.smul_apply, hsmul, Pi.smul_apply, hv, map_smul, inner_smul_left,
    RCLike.star_def, smul_eq_mul]

/-- **$L^2$ contravariant transform** `M_ψ^ρ : Lp ℂ 2 μ →L[ℂ] V`, defined as `(W_ψ^ρ)†`. -/
noncomputable def contravariantTransformL2 (ρ : ContRepresentation ℂ G V) {μ : Measure G} {ψ : V}
    (hψ : IsSquareIntegrableVector ρ μ ψ) : Lp ℂ 2 μ →L[ℂ] V :=
  (waveletTransformL2 ρ hψ).adjoint

/-- Definitional adjoint characterization of `contravariantTransformL2`. -/
theorem contravariantTransformL2_def (ρ : ContRepresentation ℂ G V) {μ : Measure G} {ψ : V}
    (hψ : IsSquareIntegrableVector ρ μ ψ) :
    contravariantTransformL2 ρ hψ = (waveletTransformL2 ρ hψ).adjoint := by rfl

/-- Adjoint inner-product relation `⟪w, M_ψ^ρ F⟫_ℂ = ⟪W_ψ^ρ w, F⟫_ℂ`. -/
@[simp, grind =]
theorem inner_contravariantTransformL2_eq (ρ : ContRepresentation ℂ G V) {μ : Measure G} {ψ : V}
    (hψ : IsSquareIntegrableVector ρ μ ψ) (w : V) (F : Lp ℂ 2 μ) :
    ⟪w, contravariantTransformL2 ρ hψ F⟫_ℂ = ⟪waveletTransformL2 ρ hψ w, F⟫_ℂ := by
  rw [contravariantTransformL2_def, ContinuousLinearMap.adjoint_inner_right]

/-- Additivity of `contravariantTransformL2` in the analyzing vector `ψ`. -/
theorem contravariantTransformL2_add_left (ρ : ContRepresentation ℂ G V) {μ : Measure G} {ψ₁ ψ₂ : V}
    (h₁ : IsSquareIntegrableVector ρ μ ψ₁) (h₂ : IsSquareIntegrableVector ρ μ ψ₂) :
    contravariantTransformL2 ρ (h₁.add h₂) =
      contravariantTransformL2 ρ h₁ + contravariantTransformL2 ρ h₂ := by
  rw [contravariantTransformL2_def, contravariantTransformL2_def, contravariantTransformL2_def,
    waveletTransformL2_add_left, map_add]

/-- Complex linearity `M_{c • ψ}^ρ = c • M_ψ^ρ` of `contravariantTransformL2` in `ψ`. -/
theorem contravariantTransformL2_smul_left (ρ : ContRepresentation ℂ G V) {μ : Measure G} (c : ℂ)
    {ψ : V} (hψ : IsSquareIntegrableVector ρ μ ψ) :
    contravariantTransformL2 ρ (hψ.smul c) = c • contravariantTransformL2 ρ hψ := by
  rw [contravariantTransformL2_def, contravariantTransformL2_def, waveletTransformL2_smul_left,
    ContinuousLinearMap.adjoint.map_smulₛₗ, RCLike.star_def, RingHomCompTriple.comp_apply,
    RingHom.id_apply]

/-- When `M_φ^ρ ∘L W_φ^ρ = id`, `waveletTransformL2 ρ hφ` is an isometry: `‖W_φ^ρ v‖ = ‖v‖`. -/
theorem norm_waveletTransformL2_apply_of_comp_eq_id (ρ : ContRepresentation ℂ G V) {μ : Measure G}
    {φ : V} (hφ : IsSquareIntegrableVector ρ μ φ)
    (hcomp : contravariantTransformL2 ρ hφ ∘L waveletTransformL2 ρ hφ = ContinuousLinearMap.id ℂ V)
    (v : V) : ‖waveletTransformL2 ρ hφ v‖ = ‖v‖ := by
  have hsq_eq : ‖waveletTransformL2 ρ hφ v‖ ^ 2 = ‖v‖ ^ 2 := by
    have hv := congrArg (fun T : V →L[ℂ] V ↦ ⟪v, T v⟫_ℂ) hcomp
    simp only [ContinuousLinearMap.comp_apply, inner_contravariantTransformL2_eq,
      ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K] at hv
    exact_mod_cast hv
  nlinarith [norm_nonneg (waveletTransformL2 ρ hφ v), norm_nonneg v]

/-- When `M_φ^ρ ∘L W_φ^ρ = id`, `waveletTransformL2 ρ hφ` has operator norm at most `1`. -/
theorem norm_waveletTransformL2_le_one_of_comp_eq_id (ρ : ContRepresentation ℂ G V) {μ : Measure G}
    {φ : V} (hφ : IsSquareIntegrableVector ρ μ φ)
    (hcomp : contravariantTransformL2 ρ hφ ∘L waveletTransformL2 ρ hφ =
      ContinuousLinearMap.id ℂ V) : ‖waveletTransformL2 ρ hφ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [one_mul, norm_waveletTransformL2_apply_of_comp_eq_id ρ hφ hcomp v]

/-- When `M_φ^ρ ∘L W_φ^ρ = id`, `contravariantTransformL2 ρ hφ` has operator norm at most `1`. -/
theorem norm_contravariantTransformL2_le_one_of_comp_eq_id (ρ : ContRepresentation ℂ G V)
    {μ : Measure G} {φ : V} (hφ : IsSquareIntegrableVector ρ μ φ)
    (hcomp : contravariantTransformL2 ρ hφ ∘L waveletTransformL2 ρ hφ =
      ContinuousLinearMap.id ℂ V) : ‖contravariantTransformL2 ρ hφ‖ ≤ 1 := by
  rw [contravariantTransformL2_def, ContinuousLinearMap.adjoint.norm_map]
  exact norm_waveletTransformL2_le_one_of_comp_eq_id ρ hφ hcomp

end Def

/-- **Compatibility of $L^2$ and $L^1$ contravariant transforms** on $L^1(G, \mu) \cap L^2(G, \mu)$:
`M_ψ^ρ (hf2.toLp f) = M_ψ^ρ (hf1.toL1 f)`. -/
theorem contravariantTransformL2_toLp_eq_contravariantTransformL1 {G V : Type*} [Group G]
    [TopologicalSpace G] [MeasurableSpace G] [R1Space G] [BorelSpace G] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (ρ : ContRepresentation ℂ G V) (hρ : ρ.IsUnitary)
    (hcont : ρ.IsStronglyContinuous) (μ : Measure G) [μ.InnerRegularCompactLTTop] {ψ : V}
    (hψ : IsSquareIntegrableVector ρ μ ψ) {f : G → ℂ} (hf1 : Integrable f μ) (hf2 : MemLp f 2 μ) :
    contravariantTransformL2 ρ hψ (hf2.toLp f) =
      contravariantTransformL1 ρ hρ hcont μ ψ (hf1.toL1 f) := by
  refine ext_inner_left ℂ fun w ↦ ?_
  rw [inner_contravariantTransformL2_eq, contravariantTransformL1_apply,
    ρ.inner_integratedL1Op_apply hρ hcont μ (hf1.toL1 f) w ψ, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_waveletTransformL2 ρ hψ w, hf2.coeFn_toLp, hf1.coeFn_toL1]
    with g hW h2 h1
  rw [hW, h2, h1, RCLike.inner_apply, inner_conj_symm, mul_comm]

section LeftIntertwining

variable {G V : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- **Left regular intertwining of `waveletTransformL2`**: `Λ(g) (W_φ^ρ v) = W_φ^ρ (ρ(g) v)`. -/
theorem leftRegular_waveletTransformL2 (ρ : ContRepresentation ℂ G V) (hρ : ρ.IsUnitary)
    {μ : Measure G} [μ.IsMulLeftInvariant] {φ : V} (hφ : IsSquareIntegrableVector ρ μ φ)
    (g : G) (v : V) :
    μ.leftRegular ℂ ℂ 2 g (waveletTransformL2 ρ hφ v) = waveletTransformL2 ρ hφ (ρ g v) := by
  refine Lp.ext ?_
  filter_upwards [Measure.coeFn_leftRegular (𝕜 := ℂ) μ 2 g (waveletTransformL2 ρ hφ v),
    (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae (coeFn_waveletTransformL2 ρ hφ v),
    coeFn_waveletTransformL2 ρ hφ (ρ g v)] with x hx₁ hx₂ hx₃
  rw [hx₁, hx₂, hx₃, map_mul, mul_apply_eq_comp, hρ.inner_map_left, inv_inv]

/-- **Left regular intertwining of `contravariantTransformL2`**:
`M_ψ^ρ (Λ(g) F) = ρ(g) (M_ψ^ρ F)`. -/
theorem contravariantTransformL2_leftRegular (ρ : ContRepresentation ℂ G V) (hρ : ρ.IsUnitary)
    {μ : Measure G} [μ.IsMulLeftInvariant] {ψ : V} (hψ : IsSquareIntegrableVector ρ μ ψ)
    (g : G) (F : Lp ℂ 2 μ) :
    contravariantTransformL2 ρ hψ (μ.leftRegular ℂ ℂ 2 g F) =
      ρ g (contravariantTransformL2 ρ hψ F) := by
  have hop : μ.leftRegular ℂ ℂ 2 g⁻¹ ∘L waveletTransformL2 ρ hψ =
      waveletTransformL2 ρ hψ ∘L ρ g⁻¹ :=
    ContinuousLinearMap.ext fun v ↦ leftRegular_waveletTransformL2 ρ hρ hψ g⁻¹ v
  have hadj := congrArg ContinuousLinearMap.adjoint hop
  simp only [ContinuousLinearMap.adjoint_comp, (μ.isUnitary_leftRegular).adjoint_eq_inv,
    hρ.adjoint_eq_inv, inv_inv, ← contravariantTransformL2_def] at hadj
  exact congrArg (· F) hadj

/-- **Self-intertwining of `M_ψ^ρ ∘L W_φ^ρ`**: `M_ψ^ρ ∘L W_φ^ρ` commutes with `ρ g`. -/
theorem contravariantTransformL2_comp_waveletTransformL2_comm (ρ : ContRepresentation ℂ G V)
    (hρ : ρ.IsUnitary) {μ : Measure G} [μ.IsMulLeftInvariant] {φ ψ : V}
    (hφ : IsSquareIntegrableVector ρ μ φ) (hψ : IsSquareIntegrableVector ρ μ ψ) (g : G) :
    (contravariantTransformL2 ρ hψ ∘L waveletTransformL2 ρ hφ) ∘L ρ g =
      ρ g ∘L (contravariantTransformL2 ρ hψ ∘L waveletTransformL2 ρ hφ) := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, ← leftRegular_waveletTransformL2 ρ hρ hφ g v,
    contravariantTransformL2_leftRegular ρ hρ hψ g]

end LeftIntertwining

section RightAndConjIntertwining

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- **Right regular intertwining of `waveletTransformL2`** on a unimodular group:
`R(g) (W_φ^ρ v) = W_{ρ(g)φ}^ρ v`. -/
theorem rightRegularRep_waveletTransformL2 (ρ : ContRepresentation ℂ G V)
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] (huni : IsUnimodularGroup G)
    {φ : V} (hφ : IsSquareIntegrableVector ρ μ φ) (g : G) (v : V) :
    rightRegularRep μ g (waveletTransformL2 ρ hφ v) = waveletTransformL2 ρ (hφ.map g) v := by
  refine Lp.ext ?_
  filter_upwards [coeFn_rightRegularRep μ huni g (waveletTransformL2 ρ hφ v),
    (Measure.quasiMeasurePreserving_mul_right_of_regular μ g).ae (coeFn_waveletTransformL2 ρ hφ v),
    coeFn_waveletTransformL2 ρ (hφ.map g) v] with x hx₁ hx₂ hx₃
  rw [hx₁, hx₂, hx₃, map_mul, mul_apply_eq_comp]

/-- **Conjugation regular intertwining of `waveletTransformL2`** on a unimodular group:
`(Λ ⊗ R)(g) (W_φ^ρ v) = W_{ρ(g)φ}^ρ (ρ(g) v)`. -/
theorem conjRegularRep_waveletTransformL2 (ρ : ContRepresentation ℂ G V) (hρ : ρ.IsUnitary)
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] (huni : IsUnimodularGroup G)
    {φ : V} (hφ : IsSquareIntegrableVector ρ μ φ) (g : G) (v : V) :
    conjRegularRep μ g (waveletTransformL2 ρ hφ v) = waveletTransformL2 ρ (hφ.map g) (ρ g v) := by
  rw [conjRegularRep_apply, rightRegularRep_waveletTransformL2 ρ huni hφ g v,
    leftRegular_waveletTransformL2 ρ hρ (hφ.map g) g v]

end RightAndConjIntertwining

end WaveletAndContravariantL2

end Papers.arxiv_1307_3882
