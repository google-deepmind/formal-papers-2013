module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kisil, "Boundedness of Relative
Convolutions on Nilpotent Lie Groups", arXiv:1307.3882 (v1), https://arxiv.org/abs/1307.3882
(Zb. Pr. Inst. Mat. NAN Ukr., 10(2013), N 4-5, pp. 185-189). Original paper copyright (c) 2013
V.V. Kisil, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_1307_3882.RelativeConvolution

/-!
# Isotropic Symbol Operator-Norm Bounds for Relative Convolutions

This module formalizes the inner-regular Borel Fubini kernel-swap theorem and the full-group
unimodular isotropic transform operator-norm bounds for relative convolutions along complemented
commutator sections from Section 3 of Vladimir V. Kisil, *Boundedness of Relative Convolutions on
Nilpotent Lie Groups*, `arXiv:1307.3882v1`, under standard Lean axioms:

1. **Inner-regular Borel Fubini kernel swap (`integral_mul_integral_mul_cont_swap`)**: exchanges
   integration order in $\int_X u(x)\bigl(\int_Y w(y)\theta(x, y)\, d\mu(y)\bigr) d\nu(x)$ for
   $u \in L^1(X, \nu)$, $w \in L^1(Y, \mu)$, and any bounded continuous kernel
   $\theta : X \times Y \to \mathbb{C}$ satisfying $\|\theta(x, y)\| \le 1$ on $R_1$ Borel spaces
   with inner-regular measures, without requiring ambient $\sigma$-finiteness.
2. **Conjugation-regular multiplier action on the wavelet image**: when $s : G / H \to G$ is a
   complemented commutator section and $\rho$ acts on $H$ by the scalar character $\overline{\chi}$,
   the relative convolution $(\Lambda \otimes R)(k)$ acts on the image of $\mathcal{W}_\phi^\rho$ in
   $L^2(G, \mu)$ by pointwise multiplication by the isotropic symbol $\wideparen{k}$.
3. **Unimodular isotropic symbol operator-norm bounds**: combining the image-restricted wavelet
   norm bound with the $L^\infty$ multiplier bound yields
   $\|\rho(f)\| \le \|\wideparen{f (\Phi \circ s)^{-1}}\|_\infty$ for any unit vector $\phi$
   (`IsSquareIntegrable.norm_relativeConvL1Op_le_parenTransform`), together with support-bounded and
   globally bounded specializations.

## Main declarations

* `integral_mul_integral_mul_cont_swap`: inner-regular Borel Fubini interchange for $L^1$ weights
  against a bounded continuous kernel.
* `IsSquareIntegrable.norm_relativeConvL1Op_le_parenTransform`,
  `IsSquareIntegrable.norm_relativeConvL1Op_le_parenTransform_of_bounded_support`,
  `IsSquareIntegrable.norm_relativeConvL1Op_le_parenTransform_of_bounded`:
  isotropic transform operator-norm bounds for relative convolutions.

## Source correspondence

* Section 3, Proposition 3, Eq. (12) (lines 364–397 of `nilpotent-boundedness-howe.tex`):
  `integral_mul_integral_mul_cont_swap`,
  `IsSquareIntegrable.norm_relativeConvL1Op_le_parenTransform`,
  `IsSquareIntegrable.norm_relativeConvL1Op_le_parenTransform_of_bounded_support`,
  `IsSquareIntegrable.norm_relativeConvL1Op_le_parenTransform_of_bounded`.

## Formalization notes

* Section 3, Proposition 3 (`arXiv:1307.3882v1`, lines 364–397): under the standing assumption that
  $\rho$ is square-integrable on $(G, \mu)$ (lines 287–290) and transforms on $H \le G$ by
  $\overline{\chi}$, the bound $\|\rho(f)\| \le \|\wideparen{f (\Phi \circ s)^{-1}}\|_\infty$ holds
  directly (`IsSquareIntegrable.norm_relativeConvL1Op_le_parenTransform`). For representations
  induced from characters nontrivial on a non-compact central subgroup $Z_0 \le H$, full-group
  square-integrability on $(G, \mu)$ is replaced by square-integrability modulo $Z_0$ (see
  `Papers/arxiv-1307.3882/README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1307_3882

open ContRepresentation Filter Function MeasureTheory Set Topology
open scoped BoundedContinuousFunction ComplexConjugate ENNReal InnerProductSpace NNReal

/-! ### Inner-regular Borel Fubini kernel swap -/

section KernelSwap

private theorem exists_compact_closed_seq_ae_compl_zero {Z : Type*} [TopologicalSpace Z]
    [R1Space Z] [MeasurableSpace Z] [BorelSpace Z] {m : Measure Z} [m.InnerRegularCompactLTTop]
    {f : Z → ℂ} (hf : Integrable f m) :
    ∃ K : ℕ → Set Z, (∀ i, IsCompact (K i) ∧ IsClosed (K i)) ∧
      SigmaFinite (m.restrict (⋃ i, K i)) ∧ ∀ᵐ z ∂m, z ∉ ⋃ i, K i → f z = 0 := by
  let S := hf.aefinStronglyMeasurable.sigmaFiniteSet
  have hSm : MeasurableSet S := hf.aefinStronglyMeasurable.measurableSet
  let A : ℕ → Set Z := fun n ↦ spanningSets (m.restrict S) n ∩ S
  have hAm (n : ℕ) : MeasurableSet (A n) := (measurableSet_spanningSets _ n).inter hSm
  have hAlt (n : ℕ) : m (A n) < ∞ := by
    rw [← Measure.restrict_apply (measurableSet_spanningSets _ n)]
    exact measure_spanningSets_lt_top (m.restrict S) n
  choose K₀ hK₀A hK₀c hK₀cl hK₀m using fun p : ℕ × ℕ ↦
    (hAm p.1).exists_isCompact_isClosed_sdiff_lt (hAlt p.1).ne
      (ε := (p.2 + 1 : ℝ≥0∞)⁻¹) (by simp)
  let K : ℕ → Set Z := fun i ↦ K₀ i.unpair
  let U : Set Z := ⋃ i, K i
  have hUS : U ⊆ S := iUnion_subset fun i ↦ (hK₀A i.unpair).trans inter_subset_right
  have hSU_null : m (S \ U) = 0 := by
    have hA_eq : ⋃ n, A n = S := by rw [← iUnion_inter, iUnion_spanningSets, univ_inter]
    have hsub : S \ U ⊆ ⋃ n, (A n \ U) := by rw [← hA_eq, Set.iUnion_sdiff]
    refine measure_mono_null hsub (measure_iUnion_null_iff.mpr fun n ↦ ?_)
    refine nonpos_iff_eq_zero.mp (ge_of_tendsto' ENNReal.tendsto_inv_nat_nhds_zero fun j ↦ ?_)
    have hKU : K₀ (n, j) ⊆ U := by
      simpa [K, Nat.unpair_pair] using subset_iUnion K (Nat.pair n j)
    exact (measure_mono (sdiff_subset_sdiff_right hKU)).trans
      ((hK₀m (n, j)).le.trans (ENNReal.inv_le_inv.mpr le_self_add))
  have hsig : SigmaFinite (m.restrict U) :=
    ⟨⟨⟨fun n ↦ spanningSets (m.restrict S) n, fun _ ↦ True.intro, fun n ↦ by
      rw [Measure.restrict_apply (measurableSet_spanningSets _ n)]
      exact (measure_mono (inter_subset_inter_right _ hUS)).trans_lt (hAlt n),
      iUnion_spanningSets _⟩⟩⟩
  have hcompl : ∀ᵐ z ∂m, z ∉ U → f z = 0 := by
    filter_upwards [(ae_restrict_iff' hSm.compl).mp hf.aefinStronglyMeasurable.ae_eq_zero_compl,
      compl_mem_ae_iff.mpr hSU_null] with z hzS hzSU hzU
    exact hzS fun hz_in_S ↦ hzSU ⟨hz_in_S, hzU⟩
  exact ⟨K, fun i ↦ ⟨hK₀c i.unpair, hK₀cl i.unpair⟩, hsig, hcompl⟩

private theorem stronglyMeasurable_indicator_prod_compact {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {K : Set X} (hKc : IsCompact K) (hKm : MeasurableSet K)
    {L : Set Y} (hLc : IsCompact L) (hLm : MeasurableSet L)
    {θ : X × Y → ℂ} (hθ : Continuous θ) :
    StronglyMeasurable ((K ×ˢ L).indicator θ) := by
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hKc
  have : CompactSpace ↥L := isCompact_iff_compactSpace.mp hLc
  let ι : ↥K × ↥L → X × Y := Prod.map Subtype.val Subtype.val
  have hι_emb : MeasurableEmbedding ι :=
    (MeasurableEmbedding.subtype_coe hKm).prodMap (MeasurableEmbedding.subtype_coe hLm)
  have hι_range : range ι = K ×ˢ L := by ext ⟨x, y⟩; simp [ι]
  have hsm_sub : StronglyMeasurable (θ ∘ ι) :=
    (HasCompactSupport.of_compactSpace (θ ∘ ι)).stronglyMeasurable_of_prod
      (hθ.comp (continuous_subtype_val.prodMap continuous_subtype_val))
  refine Measurable.stronglyMeasurable fun B hB ↦ ?_
  by_cases h0 : (0 : ℂ) ∈ B
  · have hpre : ((K ×ˢ L).indicator θ) ⁻¹' B = ι '' ((θ ∘ ι) ⁻¹' B) ∪ (K ×ˢ L)ᶜ := by
      ext p; by_cases hp : p ∈ K ×ˢ L
      · obtain ⟨q, rfl⟩ := hι_range ▸ hp; simp [hp, hι_emb.injective.mem_set_image]
      · simp only [mem_preimage, indicator_of_notMem hp, h0, mem_union, mem_compl_iff, hp,
          not_false_eq_true, or_true]
    rw [hpre]
    exact (hι_emb.measurableSet_image.mpr (hsm_sub.measurable hB)).union (hKm.prod hLm).compl
  · have hpre : ((K ×ˢ L).indicator θ) ⁻¹' B = ι '' ((θ ∘ ι) ⁻¹' B) := by
      ext p; by_cases hp : p ∈ K ×ˢ L
      · obtain ⟨q, rfl⟩ := hι_range ▸ hp; simp [hp, hι_emb.injective.mem_set_image]
      · have hni : p ∉ range ι := hι_range ▸ hp
        simp only [mem_preimage, indicator_of_notMem hp, h0, false_iff]
        exact fun hmem ↦ hni (image_subset_range _ _ hmem)
    rw [hpre]; exact hι_emb.measurableSet_image.mpr (hsm_sub.measurable hB)

/-- **Inner-Regular Borel Fubini Kernel Swap**: for integrable functions `u ∈ L¹(X, ν)` and
`w ∈ L¹(Y, μ)` on `R1Space` Borel spaces with inner-regular measures, and any continuous kernel
`θ : X × Y → ℂ` bounded in norm by `1`, iterated integrals of `u(x) * w(y) * θ(x, y)` commute
without requiring ambient σ-finiteness of `ν` or `μ`. -/
theorem integral_mul_integral_mul_cont_swap {X Y : Type*}
    [TopologicalSpace X] [R1Space X] [MeasurableSpace X] [BorelSpace X]
    {ν : Measure X} [ν.InnerRegularCompactLTTop]
    [TopologicalSpace Y] [R1Space Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure Y} [μ.InnerRegularCompactLTTop]
    {u : X → ℂ} (hu : Integrable u ν) {w : Y → ℂ} (hw : Integrable w μ)
    {θ : X × Y → ℂ} (hθ_cont : Continuous θ) (hθ_bdd : ∀ p, ‖θ p‖ ≤ 1) :
    ∫ x, u x * (∫ y, w y * θ (x, y) ∂μ) ∂ν = ∫ y, w y * (∫ x, u x * θ (x, y) ∂ν) ∂μ := by
  obtain ⟨K, hK, hνU, hu_compl⟩ := exists_compact_closed_seq_ae_compl_zero hu
  obtain ⟨L, hL, hμV, hw_compl⟩ := exists_compact_closed_seq_ae_compl_zero hw
  let U := ⋃ i, K i
  let V := ⋃ i, L i
  have hθ_ind_sm : StronglyMeasurable ((U ×ˢ V).indicator θ) := by
    let KN (N : ℕ) := ⋃ i ∈ Finset.range N, K i
    let LN (N : ℕ) := ⋃ i ∈ Finset.range N, L i
    refine stronglyMeasurable_of_tendsto atTop (fun N ↦ stronglyMeasurable_indicator_prod_compact
      ((Finset.range N).isCompact_biUnion fun i _ ↦ (hK i).1)
      ((Finset.range N).measurableSet_biUnion fun i _ ↦ (hK i).2.measurableSet)
      ((Finset.range N).isCompact_biUnion fun i _ ↦ (hL i).1)
      ((Finset.range N).measurableSet_biUnion fun i _ ↦ (hL i).2.measurableSet) hθ_cont) ?_
    rw [tendsto_pi_nhds]; intro p; refine tendsto_nhds_of_eventually_eq ?_
    by_cases hp : p ∈ U ×ˢ V
    · obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := And.intro (mem_iUnion.mp hp.1) (mem_iUnion.mp hp.2)
      filter_upwards [Filter.Ici_mem_atTop (max i j + 1)] with N (hN : max i j + 1 ≤ N)
      have hpN : p ∈ KN N ×ˢ LN N :=
        ⟨mem_biUnion (Finset.mem_range.mpr (Nat.lt_of_le_of_lt (le_max_left i j) hN)) hi,
         mem_biUnion (Finset.mem_range.mpr (Nat.lt_of_le_of_lt (le_max_right i j) hN)) hj⟩
      exact (indicator_of_mem hpN θ).trans (indicator_of_mem hp θ).symm
    · refine Filter.Eventually.of_forall fun N ↦ ?_
      have hpN : p ∉ KN N ×ˢ LN N := fun h ↦ hp
        ⟨let ⟨i, _, hi⟩ := mem_iUnion₂.mp h.1; mem_iUnion.mpr ⟨i, hi⟩,
         let ⟨j, _, hj⟩ := mem_iUnion₂.mp h.2; mem_iUnion.mpr ⟨j, hj⟩⟩
      exact (indicator_of_notMem hpN θ).trans (indicator_of_notMem hp θ).symm
  let ν' := ν.restrict U
  let μ' := μ.restrict V
  have hprod_int : Integrable (fun p : X × Y ↦ u p.1 * w p.2 * (U ×ˢ V).indicator θ p)
      (ν'.prod μ') := by
    have huw : Integrable (fun p : X × Y ↦ u p.1 * w p.2) (ν'.prod μ') :=
      hu.restrict.mul_prod hw.restrict
    refine huw.norm.mono' (huw.aestronglyMeasurable.mul hθ_ind_sm.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [norm_mul]
    by_cases hp : p ∈ U ×ˢ V
    · rw [indicator_of_mem hp]; exact mul_le_of_le_one_right (norm_nonneg _) (hθ_bdd p)
    · simp only [indicator_of_notMem hp, norm_zero, mul_zero]; positivity
  have hswap := integral_integral_swap (μ := ν') (ν := μ')
    (f := fun x y ↦ u x * w y * (U ×ˢ V).indicator θ (x, y)) hprod_int
  have hUm : MeasurableSet U := MeasurableSet.iUnion fun i ↦ (hK i).2.measurableSet
  have hVm : MeasurableSet V := MeasurableSet.iUnion fun i ↦ (hL i).2.measurableSet
  have hLHS : ∫ x, u x * (∫ y, w y * θ (x, y) ∂μ) ∂ν =
      ∫ x, ∫ y, u x * w y * (U ×ˢ V).indicator θ (x, y) ∂μ' ∂ν' := by
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (s := U)
      (hu_compl.mono fun x hx hxU ↦ by simp [hx hxU])]
    refine setIntegral_congr_fun hUm fun x hxU ↦ ?_
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (s := V)
      (hw_compl.mono fun y hy hyV ↦ by simp [hy hyV]), ← integral_const_mul]
    exact setIntegral_congr_fun hVm fun y hyV ↦ by
      rw [indicator_of_mem (show (x, y) ∈ U ×ˢ V from ⟨hxU, hyV⟩), mul_assoc]
  have hRHS : ∫ y, w y * (∫ x, u x * θ (x, y) ∂ν) ∂μ =
      ∫ y, ∫ x, u x * w y * (U ×ˢ V).indicator θ (x, y) ∂ν' ∂μ' := by
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (s := V)
      (hw_compl.mono fun y hy hyV ↦ by simp [hy hyV])]
    refine setIntegral_congr_fun hVm fun y hyV ↦ ?_
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (s := U)
      (hu_compl.mono fun x hx hxU ↦ by simp [hx hxU]), ← integral_const_mul]
    exact setIntegral_congr_fun hUm fun x hxU ↦ by
      rw [indicator_of_mem (show (x, y) ∈ U ×ˢ V from ⟨hxU, hyV⟩)]; ring
  exact hLHS.trans (hswap.trans hRHS.symm)

end KernelSwap

/-! ### Isotropic transform operator-norm bounds for complemented commutator sections -/

section ParenTransformBound

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [FirstCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

omit [FirstCountableTopology G] in
private theorem conjRegularRep_section_waveletTransformL2_ae
    {ρ : ContRepresentation ℂ G V} {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    (huni : IsUnimodularGroup G) {H : Subgroup G} {s : G ⧸ H → G}
    (hs : IsComplementedCommutatorSection H s) {χ : H →* ℂ}
    (hρ_H : ∀ h : H, ρ h = star (χ h) • ContinuousLinearMap.id ℂ V)
    {φ : V} (hφ : IsSquareIntegrableVector ρ μ φ) (x : G ⧸ H) (v : V) :
    (conjRegularRep μ (s x) (waveletTransformL2 ρ hφ v) : G → ℂ) =ᵐ[μ]
      fun g ↦ χ (conjCosetDefect hs x g) * waveletTransformL2 ρ hφ v g := by
  have hqmp : QuasiMeasurePreserving (fun g : G ↦ (s x)⁻¹ * g * s x) μ μ :=
    (Measure.quasiMeasurePreserving_mul_right_of_regular μ (s x)).comp
      (measurePreserving_mul_left μ (s x)⁻¹).quasiMeasurePreserving
  filter_upwards [coeFn_conjRegularRep μ huni (s x) (waveletTransformL2 ρ hφ v),
    hqmp.ae (coeFn_waveletTransformL2 ρ hφ v),
    coeFn_waveletTransformL2 ρ hφ v] with g h₁ h₂ h₃
  rw [h₁, h₂, h₃, conj_section_eq_mul_conjCosetDefect hs x g, map_mul, mul_apply_eq_comp,
    hρ_H (conjCosetDefect hs x g), _root_.smul_apply, ContinuousLinearMap.id_apply, map_smul,
    inner_smul_left, RCLike.star_def, starRingEnd_self_apply]

private theorem conjRegularRep_relativeConvL1Op_waveletTransformL2_eq
    {ρ : ContRepresentation ℂ G V} {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    (huni : IsUnimodularGroup G) {H : Subgroup G} {s : G ⧸ H → G}
    (hs : IsComplementedCommutatorSection H s) {χ : H →* ℂ} (hχ : IsUnitaryChar χ)
    (hρ_H : ∀ h : H, ρ h = star (χ h) • ContinuousLinearMap.id ℂ V)
    (ν : Measure (G ⧸ H)) [ν.InnerRegularCompactLTTop] (k : G ⧸ H →₁[ν] ℂ)
    {φ : V} (hφ : IsSquareIntegrableVector ρ μ φ) (v : V) :
    ∃ hmem : MemLp (fun g ↦ parenTransformBCF hs hχ ν k g * waveletTransformL2 ρ hφ v g) 2 μ,
      relativeConvL1Op (conjRegularRep μ) (isUnitary_conjRegularRep μ)
        (isStronglyContinuous_conjRegularRep μ) hs.continuous hs.rightInverse ν k
        (waveletTransformL2 ρ hφ v) =
      hmem.toLp (fun g ↦ parenTransformBCF hs hχ ν k g * waveletTransformL2 ρ hφ v g) := by
  have : R1Space (G ⧸ H) := r1Space_of_continuous_rightInverse hs.continuous hs.rightInverse
  have : BorelSpace (G ⧸ H) := borelSpace_of_continuous_rightInverse hs.continuous hs.rightInverse
  obtain ⟨hχ_cont, hχ_norm⟩ := (isUnitaryChar_iff χ).mp hχ
  let F := waveletTransformL2 ρ hφ v
  let B := parenTransformBCF hs hχ ν k
  have hmem : MemLp (fun g ↦ B g * F g) 2 μ :=
    ((Lp.memLp F).norm.const_mul ‖B‖).mono'
      (B.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable F))
      (Filter.Eventually.of_forall fun g ↦ by rw [norm_mul]; gcongr; exact B.norm_coe_le_norm g)
  refine ⟨hmem, ext_inner_left ℂ fun Ψ ↦ ?_⟩
  rw [inner_relativeConvL1Op_apply (conjRegularRep μ) (isUnitary_conjRegularRep μ)
    (isStronglyContinuous_conjRegularRep μ) hs.continuous hs.rightInverse ν k Ψ F]
  have hL : ∫ x, k x * ⟪Ψ, conjRegularRep μ (s x) F⟫_ℂ ∂ν =
      ∫ x, k x * (∫ g, (conj (Ψ g) * F g) * χ (conjCosetDefect hs x g) ∂μ) ∂ν := by
    congr 1 with x; congr 1; rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [conjRegularRep_section_waveletTransformL2_ae huni hs hρ_H hφ x v] with g hg
    rw [RCLike.inner_apply, hg]; ring
  have hR : ⟪Ψ, hmem.toLp (fun g ↦ B g * F g)⟫_ℂ =
      ∫ g, (conj (Ψ g) * F g) * (∫ x, k x * χ (conjCosetDefect hs x g) ∂ν) ∂μ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with g hg
    rw [RCLike.inner_apply, hg]
    dsimp only [B]
    rw [parenTransformBCF_apply]
    ring
  have hw_int : Integrable (fun g ↦ conj (Ψ g) * F g) μ :=
    (L2.integrable_inner (𝕜 := ℂ) Ψ F).congr (Filter.Eventually.of_forall fun g ↦ by
      dsimp only; rw [RCLike.inner_apply]; ring)
  rw [hL, hR]
  exact integral_mul_integral_mul_cont_swap (L1.integrable_coeFn k) hw_int
    (hχ_cont.comp (continuous_conjCosetDefect hs)) (fun p ↦ (hχ_norm _).le)

private theorem norm_conjRegularRep_relativeConvL1Op_restrict_le_parenTransformBCF
    {ρ : ContRepresentation ℂ G V} {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    (huni : IsUnimodularGroup G) {H : Subgroup G} {s : G ⧸ H → G}
    (hs : IsComplementedCommutatorSection H s) {χ : H →* ℂ} (hχ : IsUnitaryChar χ)
    (hρ_H : ∀ h : H, ρ h = star (χ h) • ContinuousLinearMap.id ℂ V)
    (ν : Measure (G ⧸ H)) [ν.InnerRegularCompactLTTop] (k : G ⧸ H →₁[ν] ℂ)
    {φ : V} (hφ : IsSquareIntegrableVector ρ μ φ) :
    ‖(relativeConvL1Op (conjRegularRep μ) (isUnitary_conjRegularRep μ)
        (isStronglyContinuous_conjRegularRep μ) hs.continuous hs.rightInverse ν k).comp
      (LinearMap.range (waveletTransformL2 ρ hφ : V →ₗ[ℂ] Lp ℂ 2 μ)).subtypeL‖ ≤
      ‖parenTransformBCF hs hχ ν k‖ := by
  let B := parenTransformBCF hs hχ ν k
  let bnn : ℝ≥0 := ⟨‖B‖, norm_nonneg B⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun u ↦ ?_
  obtain ⟨v, hv⟩ := u.2
  have hu_eq : u.1 = waveletTransformL2 ρ hφ v := hv.symm
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, hu_eq]
  obtain ⟨hmem, heq⟩ :=
    conjRegularRep_relativeConvL1Op_waveletTransformL2_eq huni hs hχ hρ_H ν k hφ v
  rw [heq]
  change ‖hmem.toLp _‖ ≤ ‖B‖ * ‖(u : Lp ℂ 2 μ)‖
  rw [hu_eq, Lp.norm_def, Lp.norm_def]
  have heLp : eLpNorm (hmem.toLp _) 2 μ ≤ bnn • eLpNorm (waveletTransformL2 ρ hφ v) 2 μ := by
    refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable _) ?_ 2
    filter_upwards [hmem.coeFn_toLp] with g hg
    rw [hg, nnNorm_mul]; exact mul_le_mul' (B.norm_coe_le_norm g) le_rfl
  have hfin : (bnn • eLpNorm (waveletTransformL2 ρ hφ v) 2 μ) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.memLp _).eLpNorm_lt_top.ne
  refine (ENNReal.toReal_mono hfin heLp).trans_eq ?_
  rw [ENNReal.toReal_smul]; rfl

namespace IsSquareIntegrable

variable {ρ : ContRepresentation ℂ G V} {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]

/-- **Isotropic Transform Norm Bound for Relative Convolutions**: when `s : G ⧸ H → G` is a
complemented commutator section and an irreducible `(G, μ)`-square-integrable representation `ρ`
transforms on `H` by `star ∘ χ`, `‖ρ(f)‖ ≤ ‖parenTransformBCF (f (Φ ∘ s)⁻¹)‖` for `‖φ‖ = 1`. -/
theorem norm_relativeConvL1Op_le_parenTransform (hsq : IsSquareIntegrable ρ μ)
    (huni : IsUnimodularGroup G) (hirr : ρ.IsIrreducibleUnitary) (hcont : ρ.IsStronglyContinuous)
    {H : Subgroup G} {s : G ⧸ H → G} (hs : IsComplementedCommutatorSection H s) {χ : H →* ℂ}
    (hχ : IsUnitaryChar χ) (hρ_H : ∀ h : H, ρ h = star (χ h) • ContinuousLinearMap.id ℂ V)
    (ν : Measure (G ⧸ H)) [ν.InnerRegularCompactLTTop] {φ : V} (hφ_norm : ‖φ‖ = 1) {f : G ⧸ H → ℂ}
    (hfΦ : Integrable (fun x ↦ f x * (diagonalWavelet ρ hirr.2.1 hcont φ (s x))⁻¹) ν)
    (hΦ_ne : ∀ᵐ x ∂ν, f x ≠ 0 → diagonalWavelet ρ hirr.2.1 hcont φ (s x) ≠ 0) :
    ‖relativeConvL1Op ρ hirr.2.1 hcont hs.continuous hs.rightInverse ν
        ((integrable_of_integrable_mul_diagonalWavelet_comp_inv ρ hirr.2.1 hcont hs.continuous φ
          hfΦ hΦ_ne).toL1 f)‖ ≤ ‖parenTransformBCF hs hχ ν (hfΦ.toL1 _)‖ :=
  (hsq.norm_relativeConvL1Op_le_conjRegular_restrict_range huni hirr hcont hs.continuous
    hs.rightInverse ν hφ_norm hfΦ hΦ_ne).trans
    (norm_conjRegularRep_relativeConvL1Op_restrict_le_parenTransformBCF huni hs hχ hρ_H ν
      (hfΦ.toL1 _) (hsq.isSquareIntegrableVector huni hirr hcont φ))

/-- Support-bounded isotropic transform norm bound for `relativeConvL1Op`. -/
theorem norm_relativeConvL1Op_le_parenTransform_of_bounded_support (hsq : IsSquareIntegrable ρ μ)
    (huni : IsUnimodularGroup G) (hirr : ρ.IsIrreducibleUnitary) (hcont : ρ.IsStronglyContinuous)
    {H : Subgroup G} {s : G ⧸ H → G} (hs : IsComplementedCommutatorSection H s) {χ : H →* ℂ}
    (hχ : IsUnitaryChar χ) (hρ_H : ∀ h : H, ρ h = star (χ h) • ContinuousLinearMap.id ℂ V)
    (ν : Measure (G ⧸ H)) [ν.InnerRegularCompactLTTop] {φ : V} (hφ_norm : ‖φ‖ = 1) {f : G ⧸ H → ℂ}
    (hf : Integrable f ν) (hΦ_bdd : ∃ M : ℝ, ∀ x ∈ support f,
      diagonalWavelet ρ hirr.2.1 hcont φ (s x) ≠ 0 ∧
        ‖(diagonalWavelet ρ hirr.2.1 hcont φ (s x))⁻¹‖ ≤ M) :
    ‖relativeConvL1Op ρ hirr.2.1 hcont hs.continuous hs.rightInverse ν (hf.toL1 f)‖ ≤
      ‖parenTransformBCF hs hχ ν
        ((integrable_mul_diagonalWavelet_comp_inv_of_bounded_on_support ρ hirr.2.1 hcont
          hs.continuous φ hf hΦ_bdd).toL1 _)‖ := by
  obtain ⟨M, hM⟩ := hΦ_bdd
  exact hsq.norm_relativeConvL1Op_le_parenTransform huni hirr hcont hs hχ hρ_H ν hφ_norm
    (integrable_mul_diagonalWavelet_comp_inv_of_bounded_on_support ρ hirr.2.1 hcont hs.continuous
      φ hf ⟨M, hM⟩) (Filter.Eventually.of_forall fun x hx ↦ (hM x hx).1)

/-- Global-boundedness isotropic transform norm bound for `relativeConvL1Op`. -/
theorem norm_relativeConvL1Op_le_parenTransform_of_bounded (hsq : IsSquareIntegrable ρ μ)
    (huni : IsUnimodularGroup G) (hirr : ρ.IsIrreducibleUnitary) (hcont : ρ.IsStronglyContinuous)
    {H : Subgroup G} {s : G ⧸ H → G} (hs : IsComplementedCommutatorSection H s) {χ : H →* ℂ}
    (hχ : IsUnitaryChar χ) (hρ_H : ∀ h : H, ρ h = star (χ h) • ContinuousLinearMap.id ℂ V)
    (ν : Measure (G ⧸ H)) [ν.InnerRegularCompactLTTop] {φ : V} (hφ_norm : ‖φ‖ = 1) {f : G ⧸ H → ℂ}
    (hf : Integrable f ν) (hΦ_bdd : ∃ M : ℝ, ∀ x : G ⧸ H,
      diagonalWavelet ρ hirr.2.1 hcont φ (s x) ≠ 0 ∧
        ‖(diagonalWavelet ρ hirr.2.1 hcont φ (s x))⁻¹‖ ≤ M) :
    ‖relativeConvL1Op ρ hirr.2.1 hcont hs.continuous hs.rightInverse ν (hf.toL1 f)‖ ≤
      ‖parenTransformBCF hs hχ ν
        ((integrable_mul_diagonalWavelet_comp_inv_of_bounded_on_support ρ hirr.2.1 hcont
          hs.continuous φ hf (let ⟨M, hM⟩ := hΦ_bdd; ⟨M, fun x _ ↦ hM x⟩)).toL1 _)‖ :=
  let ⟨M, hM⟩ := hΦ_bdd
  hsq.norm_relativeConvL1Op_le_parenTransform_of_bounded_support huni hirr hcont hs hχ hρ_H ν
    hφ_norm hf ⟨M, fun x _ ↦ hM x⟩

end IsSquareIntegrable

end ParenTransformBound

end Papers.arxiv_1307_3882
