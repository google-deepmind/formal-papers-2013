module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kisil, "Boundedness of Relative
Convolutions on Nilpotent Lie Groups", arXiv:1307.3882 (v1), https://arxiv.org/abs/1307.3882
(Zb. Pr. Inst. Mat. NAN Ukr., 10(2013), N 4-5, pp. 185-189). Original paper copyright (c) 2013
V.V. Kisil, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_1307_3882.WaveletTransform

/-!
# Godement–Schur Orthogonality and Formal Degree

This module formalizes square-integrable unitary representations, the formal degree, Godement–Schur
orthogonality, the conjugation regular factorization of weighted representation operators, and the
infinite-measure obstruction to global boundedness of $\Phi^{-1}$ for Vladimir V. Kisil,
*Boundedness of Relative Convolutions on Nilpotent Lie Groups*, `arXiv:1307.3882v1`, under standard
Lean axioms:

1. **Square-integrable representations and formal degree on unimodular groups**:
   `IsSquareIntegrable` asserts the existence of a nonzero admissible vector; for an irreducible
   strongly continuous unitary representation $\rho$ on a unimodular locally compact group $G$,
   `IsSquareIntegrable.isSquareIntegrableVector` proves that *every* vector is square-integrable,
   and `IsSquareIntegrable.existsUnique_formalDegree` / `IsSquareIntegrable.formalDegree` produce
   the unique $d_\rho > 0$ satisfying
   $\mathcal{M}_\psi^\rho \circ \mathcal{W}_\phi^\rho
   = d_\rho^{-1} \langle \phi, \psi \rangle_{\mathbb{C}} I_V$.
2. **Shifted-wavelet reconstruction and conjugation regular factorization**:
   `IsSquareIntegrable.contravariant_comp_wavelet_map_of_comp_eq_id`,
   `IsSquareIntegrable.contravariant_comp_wavelet_map_of_formalDegree_eq_one`, and
   `IsSquareIntegrable.diagonalWavelet_smul_eq_contravariant_conjRegular` establish
   $\Phi(g) \rho(g) = \mathcal{M}_\phi^\rho \circ (\Lambda \otimes R)(g)
   \circ \mathcal{W}_\phi^\rho$ when $d_\rho = 1$.
3. **Infinite-measure obstruction for bounded $\Phi^{-1}$**:
   `not_bounded_inv_diagonalWavelet_of_measure_univ_eq_top` proves that whenever $\mu(G) = \infty$,
   no square-integrable vector $\phi$ can satisfy $\Phi(g) \ne 0$ and $\|\Phi(g)^{-1}\| \le M$
   uniformly across all $g \in G$.

## Main declarations

* `Papers.arxiv_1307_3882.IsSquareIntegrable`,
  `Papers.arxiv_1307_3882.IsSquareIntegrable.isSquareIntegrableVector`,
  `Papers.arxiv_1307_3882.IsSquareIntegrable.existsUnique_formalDegree`,
  `Papers.arxiv_1307_3882.IsSquareIntegrable.formalDegree`,
  `Papers.arxiv_1307_3882.IsSquareIntegrable.formalDegree_pos`,
  `Papers.arxiv_1307_3882.IsSquareIntegrable.formalDegree_spec`,
  `Papers.arxiv_1307_3882.IsSquareIntegrable.inner_waveletTransformL2`.
* `Papers.arxiv_1307_3882.IsSquareIntegrable.contravariant_comp_wavelet_map_of_comp_eq_id`,
  `Papers.arxiv_1307_3882.IsSquareIntegrable.diagonalWavelet_smul_eq_contravariant_conjRegular`,
  `Papers.arxiv_1307_3882.not_bounded_inv_diagonalWavelet_of_measure_univ_eq_top`.

## Source correspondence

* Section 2, Eq. (6) (lines 253–262 of `nilpotent-boundedness-howe.tex`): `IsSquareIntegrable`,
  `IsSquareIntegrable.isSquareIntegrableVector`,
  `IsSquareIntegrable.existsUnique_formalDegree`, `IsSquareIntegrable.formalDegree`,
  `IsSquareIntegrable.formalDegree_spec`, `IsSquareIntegrable.inner_waveletTransformL2`,
  `IsSquareIntegrable.contravariantTransformL2_comp_waveletTransformL2_of_formalDegree_eq_one`,
  `IsSquareIntegrable.contravariantTransformL2_comp_waveletTransformL2_eq_id_iff`.
* Section 3 (lines 307–322):
  `IsSquareIntegrable.contravariant_comp_wavelet_map_of_comp_eq_id`,
  `IsSquareIntegrable.contravariant_comp_wavelet_map_of_formalDegree_eq_one`,
  `IsSquareIntegrable.diagonalWavelet_smul_eq_contravariant_conjRegular`.

## Formalization notes

* Section 3, Lemma 1 and Proposition 3 (`arXiv:1307.3882v1`, lines 291–305 and 364–376):
  when $\mu(G) = \infty$ (in particular on any non-compact connected nilpotent Lie group),
  `not_bounded_inv_diagonalWavelet_of_measure_univ_eq_top` shows that global boundedness of
  $\Phi^{-1}$ on $G$ contradicts square-integrability of $\phi$ on $G$; boundedness holds on
  bounded-support kernels or on the quotient $G / Z_0$ when $\Phi$ is nonvanishing on compact sets
  (see `Papers/arxiv-1307.3882/README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1307_3882

open ContRepresentation Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ComplexConjugate ENNReal InnerProductSpace NNReal

section Def

variable {G V : Type*} [Monoid G] [MeasurableSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A representation `ρ` is **square-integrable** with respect to `μ` when there exists at least one
nonzero square-integrable vector `φ₀ : V`. -/
def IsSquareIntegrable (ρ : ContRepresentation ℂ G V) (μ : Measure G) : Prop :=
  ∃ φ₀ : V, φ₀ ≠ 0 ∧ IsSquareIntegrableVector ρ μ φ₀

/-- Definitional unfolding of `IsSquareIntegrable`. -/
theorem isSquareIntegrable_def (ρ : ContRepresentation ℂ G V) (μ : Measure G) :
    IsSquareIntegrable ρ μ = ∃ φ₀ : V, φ₀ ≠ 0 ∧ IsSquareIntegrableVector ρ μ φ₀ := by rfl

/-- Characterization of `IsSquareIntegrable` by existence of a nonzero admissible vector. -/
@[simp, grind =]
theorem isSquareIntegrable_iff (ρ : ContRepresentation ℂ G V) (μ : Measure G) :
    IsSquareIntegrable ρ μ ↔ ∃ φ₀ : V, φ₀ ≠ 0 ∧ IsSquareIntegrableVector ρ μ φ₀ := by rfl

end Def

section UnimodularIrreducible

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

omit [CompleteSpace V] in
private theorem lintegral_enorm_inner_sq_swap {ρ : ContRepresentation ℂ G V} (hρ : ρ.IsUnitary)
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] (huni : IsUnimodularGroup G) (u w : V) :
    ∫⁻ g, ‖⟪ρ g w, u⟫_ℂ‖ₑ ^ (2 : ℝ) ∂μ = ∫⁻ g, ‖⟪ρ g u, w⟫_ℂ‖ₑ ^ (2 : ℝ) ∂μ := by
  have hswap (g : G) : ‖⟪ρ g⁻¹ u, w⟫_ℂ‖ₑ ^ (2 : ℝ) = ‖⟪ρ g w, u⟫_ℂ‖ₑ ^ (2 : ℝ) := by
    rw [hρ.inner_map_left, inv_inv, ← inner_conj_symm (ρ g w) u, RCLike.eNorm_conj]
  calc
    ∫⁻ g, ‖⟪ρ g w, u⟫_ℂ‖ₑ ^ (2 : ℝ) ∂μ = ∫⁻ g, ‖⟪ρ g⁻¹ u, w⟫_ℂ‖ₑ ^ (2 : ℝ) ∂μ := by simp_rw [hswap]
    _ = ∫⁻ g, Measure.modularCharacter g * ‖⟪ρ g u, w⟫_ℂ‖ₑ ^ (2 : ℝ) ∂μ :=
      TauCeti.lintegral_inv_eq_lintegral_modularCharacter_mul_of_regular (μ := μ)
        (fun g ↦ ‖⟪ρ g u, w⟫_ℂ‖ₑ ^ (2 : ℝ))
    _ = ∫⁻ g, ‖⟪ρ g u, w⟫_ℂ‖ₑ ^ (2 : ℝ) ∂μ :=
      lintegral_congr fun g ↦ by rw [huni g, ENNReal.coe_one, one_mul]

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [BorelSpace G] in
private theorem lintegral_enorm_inner_sq_eq_ofReal_norm_sq {ρ : ContRepresentation ℂ G V}
    {μ : Measure G} {u : V} (hu : IsSquareIntegrableVector ρ μ u) (w : V) :
    ∫⁻ g, ‖⟪ρ g u, w⟫_ℂ‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (‖waveletTransformL2 ρ hu w‖ ^ 2) := by
  have huw : MemLp (fun g : G ↦ ⟪ρ g u, w⟫_ℂ) 2 μ := (isSquareIntegrableVector_iff ρ μ u).mp hu w
  have hnorm : ‖waveletTransformL2 ρ hu w‖ = (eLpNorm (fun g ↦ ⟪ρ g u, w⟫_ℂ) 2 μ).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_waveletTransformL2 ρ hu w)]
  have hlt : eLpNorm (fun g ↦ ⟪ρ g u, w⟫_ℂ) 2 μ < ∞ := memLp_iff.mp huw
  have heq := eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    ENNReal.ofNat_ne_top huw.aestronglyMeasurable
  simp only [ENNReal.toReal_ofNat, one_div] at heq
  rw [hnorm, sq, ← ENNReal.toReal_mul, ← sq, ENNReal.ofReal_toReal (ENNReal.pow_ne_top hlt.ne), heq,
    ← ENNReal.rpow_natCast, Nat.cast_ofNat, ← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero,
    ENNReal.rpow_one]

omit [LocallyCompactSpace G] in
private theorem exists_nonneg_schur_scalar {ρ : ContRepresentation ℂ G V}
    (hirr : ρ.IsIrreducibleUnitary) {μ : Measure G} [μ.IsMulLeftInvariant]
    {u : V} (hu : IsSquareIntegrableVector ρ μ u) :
    ∃ α : ℝ, 0 ≤ α ∧
      contravariantTransformL2 ρ hu ∘L waveletTransformL2 ρ hu =
        (α : ℂ) • ContinuousLinearMap.id ℂ V ∧
      ∀ w : V, ‖waveletTransformL2 ρ hu w‖ ^ 2 = α * ‖w‖ ^ 2 := by
  obtain ⟨c, hc⟩ := hirr.2.2 (contravariantTransformL2 ρ hu ∘L waveletTransformL2 ρ hu)
    (contravariantTransformL2_comp_waveletTransformL2_comm ρ hirr.2.1 hu hu)
  have hinner (w : V) : ((‖waveletTransformL2 ρ hu w‖ ^ 2 : ℝ) : ℂ) = c * ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    have hw := congrArg (fun T : V →L[ℂ] V ↦ ⟪w, T w⟫_ℂ) hc
    simpa only [ContinuousLinearMap.comp_apply, inner_contravariantTransformL2_eq,
      _root_.smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow] using hw
  obtain ⟨w₀, hw₀⟩ := @exists_ne V hirr.1 0
  have hw₀_pos : 0 < ‖w₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw₀)
  let α : ℝ := ‖waveletTransformL2 ρ hu w₀‖ ^ 2 / ‖w₀‖ ^ 2
  have hc_eq : c = (α : ℂ) := by
    have h₀ := hinner w₀
    have hw₀_c : ((‖w₀‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw₀_pos.ne'
    calc
      c = c * ((‖w₀‖ ^ 2 : ℝ) : ℂ) / ((‖w₀‖ ^ 2 : ℝ) : ℂ) := (mul_div_cancel_right₀ c hw₀_c).symm
      _ = ((‖waveletTransformL2 ρ hu w₀‖ ^ 2 : ℝ) : ℂ) / ((‖w₀‖ ^ 2 : ℝ) : ℂ) := by rw [← h₀]
      _ = (α : ℂ) := by simp [α, Complex.ofReal_div]
  refine ⟨α, div_nonneg (sq_nonneg _) hw₀_pos.le, hc_eq ▸ hc, fun w ↦ ?_⟩
  have hw := hinner w; rw [hc_eq, ← Complex.ofReal_mul] at hw; exact Complex.ofReal_injective hw

private theorem schur_scalar_eq_div {ρ : ContRepresentation ℂ G V} (hirr : ρ.IsIrreducibleUnitary)
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] (huni : IsUnimodularGroup G) {φ₀ : V}
    (hφ₀_ne : φ₀ ≠ 0) (hφ₀ : IsSquareIntegrableVector ρ μ φ₀) {α₀ : ℝ} (hα₀_nn : 0 ≤ α₀)
    (hα₀_norm : ∀ w : V, ‖waveletTransformL2 ρ hφ₀ w‖ ^ 2 = α₀ * ‖w‖ ^ 2) {u : V}
    (hu : IsSquareIntegrableVector ρ μ u) {αu : ℝ} (hαu_nn : 0 ≤ αu)
    (hαu_norm : ∀ w : V, ‖waveletTransformL2 ρ hu w‖ ^ 2 = αu * ‖w‖ ^ 2) :
    αu = (α₀ / ‖φ₀‖ ^ 2) * ‖u‖ ^ 2 := by
  have hφ₀_sq_pos : 0 < ‖φ₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hφ₀_ne)
  have hswap : ENNReal.ofReal (αu * ‖φ₀‖ ^ 2) = ENNReal.ofReal (α₀ * ‖u‖ ^ 2) := by
    rw [← hαu_norm φ₀, ← lintegral_enorm_inner_sq_eq_ofReal_norm_sq hu φ₀,
      lintegral_enorm_inner_sq_swap hirr.2.1 huni φ₀ u,
      lintegral_enorm_inner_sq_eq_ofReal_norm_sq hφ₀ u, hα₀_norm u]
  have hreal : αu * ‖φ₀‖ ^ 2 = α₀ * ‖u‖ ^ 2 :=
    (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg hαu_nn hφ₀_sq_pos.le)
      (mul_nonneg hα₀_nn (sq_nonneg _))).mp hswap
  calc
    αu = αu * ‖φ₀‖ ^ 2 / ‖φ₀‖ ^ 2 := (mul_div_cancel_right₀ αu hφ₀_sq_pos.ne').symm
    _ = α₀ * ‖u‖ ^ 2 / ‖φ₀‖ ^ 2 := by rw [hreal]
    _ = (α₀ / ‖φ₀‖ ^ 2) * ‖u‖ ^ 2 := mul_div_right_comm α₀ (‖u‖ ^ 2) (‖φ₀‖ ^ 2)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [BorelSpace G] in
private theorem norm_waveletTransformL2_self_pos {ρ : ContRepresentation ℂ G V}
    (hcont : ρ.IsStronglyContinuous) {μ : Measure G} [μ.IsHaarMeasure] {φ₀ : V}
    (hφ₀_ne : φ₀ ≠ 0) (hφ₀ : IsSquareIntegrableVector ρ μ φ₀) :
    0 < ‖waveletTransformL2 ρ hφ₀ φ₀‖ := by
  by_contra hle
  have hzero : waveletTransformL2 ρ hφ₀ φ₀ = 0 := norm_le_zero_iff.mp (le_of_not_gt hle)
  have hae0 : (fun g : G ↦ ⟪ρ g φ₀, φ₀⟫_ℂ) =ᵐ[μ] 0 := by
    filter_upwards [(coeFn_waveletTransformL2 ρ hφ₀ φ₀).symm,
      hzero ▸ Lp.coeFn_zero ℂ 2 μ] with g hg₁ hg₂
    exact hg₁.trans hg₂
  let U : Set G := {g : G | ⟪ρ g φ₀, φ₀⟫_ℂ ≠ 0}
  have hU_open : IsOpen U := isOpen_ne_fun ((hcont φ₀).inner continuous_const) continuous_const
  exact (hU_open.measure_pos μ ⟨1, by simp [U, hφ₀_ne]⟩).ne' (ae_iff.mp hae0)

namespace IsSquareIntegrable

/-- **Every vector of an irreducible square-integrable representation on a unimodular group is
square-integrable**: one nonzero square-integrable vector forces every `φ : V` to be
square-integrable. -/
theorem isSquareIntegrableVector {ρ : ContRepresentation ℂ G V}
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] (hsq : IsSquareIntegrable ρ μ)
    (huni : IsUnimodularGroup G) (hirr : ρ.IsIrreducibleUnitary)
    (hcont : ρ.IsStronglyContinuous) (φ : V) : IsSquareIntegrableVector ρ μ φ := by
  obtain ⟨φ₀, hφ₀_ne, hφ₀⟩ := hsq
  obtain ⟨α₀, hα₀_nn, -, hα₀_norm⟩ := exists_nonneg_schur_scalar hirr hφ₀
  let c₀ : ℝ := α₀ / ‖φ₀‖ ^ 2
  have hnorm_of_sq {u : V} (hu : IsSquareIntegrableVector ρ μ u) (v : V) :
      ∫⁻ g, ‖⟪ρ g u, v⟫_ℂ‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (c₀ * ‖u‖ ^ 2 * ‖v‖ ^ 2) := by
    obtain ⟨αu, hαu_nn, -, hαu_norm⟩ := exists_nonneg_schur_scalar hirr hu
    rw [lintegral_enorm_inner_sq_eq_ofReal_norm_sq hu v, hαu_norm v,
      schur_scalar_eq_div hirr huni hφ₀_ne hφ₀ hα₀_nn hα₀_norm hu hαu_nn hαu_norm]
  let S₀ : Submodule ℂ V := Submodule.span ℂ (Set.range fun x : G ↦ ρ x φ₀)
  have hS₀_sq : ∀ u ∈ S₀, IsSquareIntegrableVector ρ μ u := fun u hu ↦
    Submodule.span_induction (by rintro _ ⟨x, rfl⟩; exact hφ₀.map x)
      (isSquareIntegrableVector_zero ρ μ) (fun _ _ _ _ h₁ h₂ ↦ h₁.add h₂)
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
  have hmem_cl : φ ∈ closure (S₀ : Set V) := by
    rw [← S₀.topologicalClosure_coe, hS₀_dense]; trivial
  choose u hu_mem hu_dist using fun n : ℕ ↦
    Metric.mem_closure_iff.mp hmem_cl (1 / (n + 1 : ℝ)) (by positivity)
  have hu_lim : Tendsto u atTop (𝓝 φ) :=
    tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ (dist_comm φ (u n) ▸ (hu_dist n).le)) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [isSquareIntegrableVector_iff]
  intro v
  have hf_meas : AEStronglyMeasurable (fun g : G ↦ ⟪ρ g φ, v⟫_ℂ) μ :=
    ((hcont φ).inner continuous_const).aestronglyMeasurable
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    ENNReal.ofNat_ne_top hf_meas]
  simp only [ENNReal.toReal_ofNat, one_div]
  have hpt_lim (g : G) :
      Tendsto (fun n ↦ ‖⟪ρ g (u n), v⟫_ℂ‖ₑ ^ (2 : ℝ)) atTop (𝓝 (‖⟪ρ g φ, v⟫_ℂ‖ₑ ^ (2 : ℝ))) :=
    (ENNReal.continuous_rpow_const.tendsto _).comp <| (continuous_eNorm.tendsto _).comp <|
      (((ρ g).continuous.tendsto φ).comp hu_lim).inner tendsto_const_nhds
  have hfn_meas (n : ℕ) : Measurable (fun g : G ↦ ‖⟪ρ g (u n), v⟫_ℂ‖ₑ ^ (2 : ℝ)) :=
    ENNReal.continuous_rpow_const.measurable.comp
      (continuous_eNorm.measurable.comp (((hcont (u n)).inner continuous_const).measurable))
  have hfatou : ∫⁻ g, ‖⟪ρ g φ, v⟫_ℂ‖ₑ ^ (2 : ℝ) ∂μ ≤
      ENNReal.ofReal (c₀ * ‖φ‖ ^ 2 * ‖v‖ ^ 2) := by
    calc
      ∫⁻ g, ‖⟪ρ g φ, v⟫_ℂ‖ₑ ^ (2 : ℝ) ∂μ
          = ∫⁻ g, liminf (fun n ↦ ‖⟪ρ g (u n), v⟫_ℂ‖ₑ ^ (2 : ℝ)) atTop ∂μ := by
        congr 1 with g; exact ((hpt_lim g).liminf_eq).symm
      _ ≤ liminf (fun n ↦ ∫⁻ g, ‖⟪ρ g (u n), v⟫_ℂ‖ₑ ^ (2 : ℝ) ∂μ) atTop :=
        lintegral_liminf_le hfn_meas
      _ = liminf (fun n ↦ ENNReal.ofReal (c₀ * ‖u n‖ ^ 2 * ‖v‖ ^ 2)) atTop := by
        simp_rw [hnorm_of_sq (hS₀_sq (u _) (hu_mem _)) v]
      _ = ENNReal.ofReal (c₀ * ‖φ‖ ^ 2 * ‖v‖ ^ 2) :=
        Tendsto.liminf_eq <| (ENNReal.continuous_ofReal.tendsto _).comp <|
          (((continuous_norm.tendsto φ).comp hu_lim).pow 2 |>.const_mul c₀).mul_const (‖v‖ ^ 2)
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top).ne

/-- **Godement–Schur Orthogonality and Existence/Uniqueness of the Formal Degree**:
there exists a unique `d > 0` such that `M_ψ^ρ ∘L W_φ^ρ = (d⁻¹ : ℂ) • ⟪φ, ψ⟫_ℂ • id` for all
`φ, ψ : V`. -/
theorem existsUnique_formalDegree {ρ : ContRepresentation ℂ G V}
    {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] (hsq : IsSquareIntegrable ρ μ)
    (huni : IsUnimodularGroup G) (hirr : ρ.IsIrreducibleUnitary) (hcont : ρ.IsStronglyContinuous) :
    ∃! d : ℝ, 0 < d ∧ ∀ φ ψ : V,
      contravariantTransformL2 ρ (hsq.isSquareIntegrableVector huni hirr hcont ψ) ∘L
          waveletTransformL2 ρ (hsq.isSquareIntegrableVector huni hirr hcont φ) =
        ((d⁻¹ : ℝ) : ℂ) • ⟪φ, ψ⟫_ℂ • ContinuousLinearMap.id ℂ V := by
  have hV : ∀ u : V, IsSquareIntegrableVector ρ μ u :=
    hsq.isSquareIntegrableVector huni hirr hcont
  rcases hsq with ⟨φ₀, hφ₀_ne, hφ₀⟩
  obtain ⟨α₀, hα₀_nn, -, hα₀_norm⟩ := exists_nonneg_schur_scalar hirr hφ₀
  have hφ₀_sq_pos : 0 < ‖φ₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hφ₀_ne)
  have hα₀_pos : 0 < α₀ := by
    have hpos : 0 < ‖waveletTransformL2 ρ hφ₀ φ₀‖ ^ 2 :=
      sq_pos_of_pos (norm_waveletTransformL2_self_pos hcont hφ₀_ne hφ₀)
    rw [hα₀_norm φ₀] at hpos; exact pos_of_mul_pos_left hpos hφ₀_sq_pos.le
  let c₀ : ℝ := α₀ / ‖φ₀‖ ^ 2
  have hc₀_pos : 0 < c₀ := div_pos hα₀_pos hφ₀_sq_pos
  have hdiag (φ : V) :
      contravariantTransformL2 ρ (hV φ) ∘L waveletTransformL2 ρ (hV φ) =
        (c₀ : ℂ) • ⟪φ, φ⟫_ℂ • ContinuousLinearMap.id ℂ V := by
    obtain ⟨αφ, hαφ_nn, hαφ_op, hαφ_norm⟩ := exists_nonneg_schur_scalar hirr (hV φ)
    rw [hαφ_op, schur_scalar_eq_div hirr huni hφ₀_ne hφ₀ hα₀_nn hα₀_norm (hV φ) hαφ_nn hαφ_norm,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_mul, smul_smul]
  let D : V → V → (V →L[ℂ] V) := fun φ ψ ↦
    (contravariantTransformL2 ρ (hV ψ) ∘L waveletTransformL2 ρ (hV φ)) -
      (c₀ : ℂ) • ⟪φ, ψ⟫_ℂ • ContinuousLinearMap.id ℂ V
  have hD_diag (φ : V) : D φ φ = 0 := sub_eq_zero.mpr (hdiag φ)
  have hW_add (φ ψ : V) :
      waveletTransformL2 ρ (hV (φ + ψ)) =
        waveletTransformL2 ρ (hV φ) + waveletTransformL2 ρ (hV ψ) :=
    waveletTransformL2_add_left ρ (hV φ) (hV ψ)
  have hM_add (φ ψ : V) :
      contravariantTransformL2 ρ (hV (φ + ψ)) =
        contravariantTransformL2 ρ (hV φ) + contravariantTransformL2 ρ (hV ψ) :=
    contravariantTransformL2_add_left ρ (hV φ) (hV ψ)
  have hW_I (ψ : V) :
      waveletTransformL2 ρ (hV (Complex.I • ψ)) = -Complex.I • waveletTransformL2 ρ (hV ψ) := by
    simpa only [RCLike.star_def, Complex.conj_I] using
      waveletTransformL2_smul_left ρ Complex.I (hV ψ)
  have hM_I (ψ : V) :
      contravariantTransformL2 ρ (hV (Complex.I • ψ)) =
        Complex.I • contravariantTransformL2 ρ (hV ψ) :=
    contravariantTransformL2_smul_left ρ Complex.I (hV ψ)
  have hD_add_symm (φ ψ : V) : D φ ψ + D ψ φ = 0 := by
    have hexp : D (φ + ψ) (φ + ψ) = D φ φ + D φ ψ + D ψ φ + D ψ ψ := by
      dsimp only [D]
      rw [hW_add, hM_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
        ContinuousLinearMap.comp_add, inner_add_left, inner_add_right, inner_add_right,
        add_smul, add_smul, add_smul, smul_add, smul_add, smul_add]
      abel_nf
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
        smul_comm (c₀ : ℂ) Complex.I, smul_sub, neg_sub_neg]
      abel_nf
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
    have hd'_inv : d'⁻¹ = c₀ := Complex.ofReal_injective (mul_right_cancel₀ hne_c hmul)
    exact inv_injective (by rw [hd'_inv, inv_inv])

/-- **Formal degree** $d_\rho > 0$ of an irreducible square-integrable unitary representation `ρ`
with respect to the regular Haar measure `μ` on a unimodular locally compact group `G`. -/
noncomputable def formalDegree {ρ : ContRepresentation ℂ G V} {μ : Measure G}
    [μ.IsHaarMeasure] [μ.Regular] (hsq : IsSquareIntegrable ρ μ) (huni : IsUnimodularGroup G)
    (hirr : ρ.IsIrreducibleUnitary) (hcont : ρ.IsStronglyContinuous) : ℝ :=
  (hsq.existsUnique_formalDegree huni hirr hcont).choose

/-- Definitional characterization of `IsSquareIntegrable.formalDegree`. -/
theorem formalDegree_def {ρ : ContRepresentation ℂ G V} {μ : Measure G}
    [μ.IsHaarMeasure] [μ.Regular] (hsq : IsSquareIntegrable ρ μ) (huni : IsUnimodularGroup G)
    (hirr : ρ.IsIrreducibleUnitary) (hcont : ρ.IsStronglyContinuous) :
    hsq.formalDegree huni hirr hcont =
      (hsq.existsUnique_formalDegree huni hirr hcont).choose := by rfl

/-- Positivity `0 < d_ρ` of the formal degree. -/
theorem formalDegree_pos {ρ : ContRepresentation ℂ G V} {μ : Measure G}
    [μ.IsHaarMeasure] [μ.Regular] (hsq : IsSquareIntegrable ρ μ) (huni : IsUnimodularGroup G)
    (hirr : ρ.IsIrreducibleUnitary) (hcont : ρ.IsStronglyContinuous) :
    0 < hsq.formalDegree huni hirr hcont :=
  (hsq.existsUnique_formalDegree huni hirr hcont).choose_spec.1.1

/-- **Godement–Schur Orthogonality Operator Identity**:
`M_ψ^ρ ∘L W_φ^ρ = ((d_ρ)⁻¹ : ℂ) • ⟪φ, ψ⟫_ℂ • id`. -/
theorem formalDegree_spec {ρ : ContRepresentation ℂ G V} {μ : Measure G}
    [μ.IsHaarMeasure] [μ.Regular] (hsq : IsSquareIntegrable ρ μ) (huni : IsUnimodularGroup G)
    (hirr : ρ.IsIrreducibleUnitary) (hcont : ρ.IsStronglyContinuous) {φ ψ : V}
    (hφ : IsSquareIntegrableVector ρ μ φ) (hψ : IsSquareIntegrableVector ρ μ ψ) :
    contravariantTransformL2 ρ hψ ∘L waveletTransformL2 ρ hφ =
      (((hsq.formalDegree huni hirr hcont)⁻¹ : ℝ) : ℂ) • ⟪φ, ψ⟫_ℂ • ContinuousLinearMap.id ℂ V :=
  (hsq.existsUnique_formalDegree huni hirr hcont).choose_spec.1.2 φ ψ

/-- Uniqueness characterization of `IsSquareIntegrable.formalDegree`. -/
theorem formalDegree_eq {ρ : ContRepresentation ℂ G V} {μ : Measure G}
    [μ.IsHaarMeasure] [μ.Regular] (hsq : IsSquareIntegrable ρ μ) (huni : IsUnimodularGroup G)
    (hirr : ρ.IsIrreducibleUnitary) (hcont : ρ.IsStronglyContinuous) {d : ℝ} (hd : 0 < d)
    (hspec : ∀ φ ψ : V,
      contravariantTransformL2 ρ (hsq.isSquareIntegrableVector huni hirr hcont ψ) ∘L
          waveletTransformL2 ρ (hsq.isSquareIntegrableVector huni hirr hcont φ) =
        ((d⁻¹ : ℝ) : ℂ) • ⟪φ, ψ⟫_ℂ • ContinuousLinearMap.id ℂ V) :
    d = hsq.formalDegree huni hirr hcont :=
  (hsq.existsUnique_formalDegree huni hirr hcont).choose_spec.2 d ⟨hd, hspec⟩

/-- **Godement–Schur Orthogonality Inner-Product Identity** in $L^2(G, \mu)$:
`⟪W_ψ^ρ w, W_φ^ρ v⟫_ℂ = ((d_ρ)⁻¹ : ℂ) * ⟪φ, ψ⟫_ℂ * ⟪w, v⟫_ℂ`. -/
theorem inner_waveletTransformL2 {ρ : ContRepresentation ℂ G V} {μ : Measure G}
    [μ.IsHaarMeasure] [μ.Regular] (hsq : IsSquareIntegrable ρ μ) (huni : IsUnimodularGroup G)
    (hirr : ρ.IsIrreducibleUnitary) (hcont : ρ.IsStronglyContinuous) {φ ψ : V}
    (hφ : IsSquareIntegrableVector ρ μ φ) (hψ : IsSquareIntegrableVector ρ μ ψ) (w v : V) :
    ⟪waveletTransformL2 ρ hψ w, waveletTransformL2 ρ hφ v⟫_ℂ =
      (((hsq.formalDegree huni hirr hcont)⁻¹ : ℝ) : ℂ) * ⟪φ, ψ⟫_ℂ * ⟪w, v⟫_ℂ := by
  rw [← inner_contravariantTransformL2_eq, ← ContinuousLinearMap.comp_apply,
    hsq.formalDegree_spec huni hirr hcont hφ hψ]
  simp [inner_smul_right, mul_assoc]

/-- **Normalized Wavelet Inversion Identity** when `d_ρ = 1`: `M_ψ^ρ ∘L W_φ^ρ = ⟪φ, ψ⟫_ℂ • id`. -/
theorem contravariantTransformL2_comp_waveletTransformL2_of_formalDegree_eq_one
    {ρ : ContRepresentation ℂ G V} {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    (hsq : IsSquareIntegrable ρ μ) (huni : IsUnimodularGroup G) (hirr : ρ.IsIrreducibleUnitary)
    (hcont : ρ.IsStronglyContinuous) (hd1 : hsq.formalDegree huni hirr hcont = 1) {φ ψ : V}
    (hφ : IsSquareIntegrableVector ρ μ φ) (hψ : IsSquareIntegrableVector ρ μ ψ) :
    contravariantTransformL2 ρ hψ ∘L waveletTransformL2 ρ hφ =
      ⟪φ, ψ⟫_ℂ • ContinuousLinearMap.id ℂ V := by
  rw [hsq.formalDegree_spec huni hirr hcont hφ hψ, hd1, inv_one, Complex.ofReal_one, one_smul]

/-- Wavelet admissibility normalization criterion: `M_φ^ρ ∘L W_φ^ρ = id ↔ ‖φ‖ ^ 2 = d_ρ`. -/
theorem contravariantTransformL2_comp_waveletTransformL2_eq_id_iff
    {ρ : ContRepresentation ℂ G V} {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    (hsq : IsSquareIntegrable ρ μ) (huni : IsUnimodularGroup G) (hirr : ρ.IsIrreducibleUnitary)
    (hcont : ρ.IsStronglyContinuous) {φ : V} (hφ : IsSquareIntegrableVector ρ μ φ) :
    contravariantTransformL2 ρ hφ ∘L waveletTransformL2 ρ hφ = ContinuousLinearMap.id ℂ V ↔
      ‖φ‖ ^ 2 = hsq.formalDegree huni hirr hcont := by
  have hd_pos := hsq.formalDegree_pos huni hirr hcont
  rw [hsq.formalDegree_spec huni hirr hcont hφ hφ, smul_smul, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  obtain ⟨v₀, hv₀⟩ := @exists_ne V hirr.1 0
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hv := congrArg (· v₀) h
    simp only [_root_.smul_apply, ContinuousLinearMap.id_apply] at hv
    have hsub : ((((hsq.formalDegree huni hirr hcont)⁻¹ * ‖φ‖ ^ 2 : ℝ) : ℂ) - 1) • v₀ = 0 := by
      rw [sub_smul, one_smul, hv, sub_self]
    have h1 : (hsq.formalDegree huni hirr hcont)⁻¹ * ‖φ‖ ^ 2 = 1 :=
      Complex.ofReal_injective <| sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv₀)
    exact (inv_mul_eq_one₀ hd_pos.ne').mp h1 |>.symm
  · rw [h, inv_mul_cancel₀ hd_pos.ne', Complex.ofReal_one, one_smul]

/-- **Shifted-Wavelet Reconstruction Identity** (general Haar normalization): when
`M_φ^ρ ∘L W_φ^ρ = id`, `M_φ^ρ ∘L W_{ρ(g)φ}^ρ = ((‖φ‖ ^ 2)⁻¹ * Φ(g)) • id`. -/
theorem contravariant_comp_wavelet_map_of_comp_eq_id
    {ρ : ContRepresentation ℂ G V} {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    (hsq : IsSquareIntegrable ρ μ) (huni : IsUnimodularGroup G) (hirr : ρ.IsIrreducibleUnitary)
    (hcont : ρ.IsStronglyContinuous) {φ : V} (hφ : IsSquareIntegrableVector ρ μ φ)
    (hcomp : contravariantTransformL2 ρ hφ ∘L waveletTransformL2 ρ hφ = ContinuousLinearMap.id ℂ V)
    (g : G) :
    contravariantTransformL2 ρ hφ ∘L waveletTransformL2 ρ (hφ.map g) =
      ((((‖φ‖ ^ 2)⁻¹ : ℝ) : ℂ) * diagonalWavelet ρ hirr.2.1 hcont φ g) •
        ContinuousLinearMap.id ℂ V := by
  have hnorm_sq := (hsq.contravariantTransformL2_comp_waveletTransformL2_eq_id_iff huni hirr hcont
    hφ).mp hcomp
  rw [hsq.formalDegree_spec huni hirr hcont (hφ.map g) hφ, ← hnorm_sq, diagonalWavelet_apply,
    smul_smul]

/-- **Shifted-Wavelet Reconstruction Identity** (formal-degree-one Haar normalization): when
`d_ρ = 1`, `M_φ^ρ ∘L W_{ρ(g)φ}^ρ = Φ(g) • id` for every square-integrable vector `φ`. -/
theorem contravariant_comp_wavelet_map_of_formalDegree_eq_one
    {ρ : ContRepresentation ℂ G V} {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    (hsq : IsSquareIntegrable ρ μ) (huni : IsUnimodularGroup G) (hirr : ρ.IsIrreducibleUnitary)
    (hcont : ρ.IsStronglyContinuous) (hd1 : hsq.formalDegree huni hirr hcont = 1) {φ : V}
    (hφ : IsSquareIntegrableVector ρ μ φ) (g : G) :
    contravariantTransformL2 ρ hφ ∘L waveletTransformL2 ρ (hφ.map g) =
      diagonalWavelet ρ hirr.2.1 hcont φ g • ContinuousLinearMap.id ℂ V := by
  rw [hsq.contravariantTransformL2_comp_waveletTransformL2_of_formalDegree_eq_one huni hirr hcont
    hd1 (hφ.map g) hφ, diagonalWavelet_apply]

/-- **Conjugation Regular Factorization of `Φ(g) • ρ(g)`**: when `d_ρ = 1`, the weighted action
operator `Φ(g) • ρ(g)` factors as `M_φ^ρ ∘L conjRegularRep μ g ∘L W_φ^ρ`. -/
theorem diagonalWavelet_smul_eq_contravariant_conjRegular
    {ρ : ContRepresentation ℂ G V} {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    (hsq : IsSquareIntegrable ρ μ) (huni : IsUnimodularGroup G) (hirr : ρ.IsIrreducibleUnitary)
    (hcont : ρ.IsStronglyContinuous) (hd1 : hsq.formalDegree huni hirr hcont = 1) {φ : V}
    (hφ : IsSquareIntegrableVector ρ μ φ) (g : G) :
    diagonalWavelet ρ hirr.2.1 hcont φ g • ρ g =
      contravariantTransformL2 ρ hφ ∘L conjRegularRep μ g ∘L waveletTransformL2 ρ hφ := by
  ext v
  simp only [ContinuousLinearMap.comp_apply,
    conjRegularRep_waveletTransformL2 ρ hirr.2.1 huni hφ g v]
  have hop := congrArg (· (ρ g v))
    (hsq.contravariant_comp_wavelet_map_of_formalDegree_eq_one huni hirr hcont hd1 hφ g)
  simpa only [ContinuousLinearMap.comp_apply, _root_.smul_apply,
    ContinuousLinearMap.id_apply] using hop.symm

end IsSquareIntegrable

end UnimodularIrreducible

/-- On a group of infinite measure (`μ univ = ∞`), no square-integrable vector `φ` for a strongly
continuous unitary representation `ρ` can have a nonvanishing diagonal wavelet coefficient
`Φ = diagonalWavelet ρ hρ hcont φ` with uniformly bounded pointwise inverse `Φ⁻¹`. -/
theorem not_bounded_inv_diagonalWavelet_of_measure_univ_eq_top {G V : Type*} [Monoid G]
    [TopologicalSpace G] [MeasurableSpace G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {ρ : ContRepresentation ℂ G V} (hρ : ρ.IsUnitary) (hcont : ρ.IsStronglyContinuous)
    {μ : Measure G} (hμ : μ univ = ∞) {φ : V} (hφ : IsSquareIntegrableVector ρ μ φ) :
    ¬ ∃ M : ℝ, ∀ g : G, diagonalWavelet ρ hρ hcont φ g ≠ 0 ∧
      ‖(diagonalWavelet ρ hρ hcont φ g)⁻¹‖ ≤ M := by
  rintro ⟨M, hM⟩
  let Φ := diagonalWavelet ρ hρ hcont φ
  have hM_pos : 0 < M := (norm_pos_iff.mpr (inv_ne_zero (hM 1).1)).trans_le (hM 1).2
  have hlow (g : G) : ENNReal.ofReal (M⁻¹ ^ 2) ≤ ‖⟪ρ g φ, φ⟫_ℂ‖ₑ ^ (2 : ℝ) := by
    have hg : M⁻¹ ≤ ‖Φ g‖ :=
      inv_le_of_inv_le₀ (norm_pos_iff.mpr (hM g).1) (by simpa only [norm_inv] using (hM g).2)
    have hsq : M⁻¹ ^ 2 ≤ ‖⟪ρ g φ, φ⟫_ℂ‖ ^ 2 := by
      rw [← diagonalWavelet_apply ρ hρ hcont φ g]
      exact pow_le_pow_left₀ (inv_nonneg.mpr hM_pos.le) hg 2
    rw [← ofReal_norm, ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hsq
  have hφφ : MemLp (fun g : G ↦ ⟪ρ g φ, φ⟫_ℂ) 2 μ :=
    (isSquareIntegrableVector_iff ρ μ φ).mp hφ φ
  have hlt : ∫⁻ g, ‖⟪ρ g φ, φ⟫_ℂ‖ₑ ^ (2 : ℝ) ∂μ < ∞ := by
    have heq := eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      ENNReal.ofNat_ne_top hφφ.aestronglyMeasurable
    have h2 : eLpNorm (fun g : G ↦ ⟪ρ g φ, φ⟫_ℂ) 2 μ < ∞ := memLp_iff.mp hφφ
    have hpow : (eLpNorm (fun g : G ↦ ⟪ρ g φ, φ⟫_ℂ) 2 μ) ^ (2 : ℝ) < ∞ :=
      ENNReal.rpow_lt_top_of_nonneg zero_le_two h2.ne
    simpa only [heq, ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), ENNReal.rpow_one] using hpow
  have hc_ne : ENNReal.ofReal (M⁻¹ ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (inv_pos.mpr hM_pos))).ne'
  have htop : ∫⁻ _ : G, ENNReal.ofReal (M⁻¹ ^ 2) ∂μ = ∞ := by
    rw [lintegral_const, hμ, ENNReal.mul_top hc_ne]
  exact hlt.ne (top_unique (htop ▸ lintegral_mono hlow))

end Papers.arxiv_1307_3882
