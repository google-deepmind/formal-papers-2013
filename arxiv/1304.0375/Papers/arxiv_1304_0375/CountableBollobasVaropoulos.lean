module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monica Patriche, "Existence of equilibrium
   for an abstract economy with private information and a countable space of actions",
   arXiv:1304.0375, https://arxiv.org/abs/1304.0375. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1304_0375.BollobasVaropoulos
public import PaperLib.Topology.FixedPoint.ProbabilityMeasure
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# Countable Bollobás–Varopoulos Measurable Representation

This module proves the countable Bollobás–Varopoulos measurable representation theorem on
atomless probability spaces (B. Bollobás and N. T. Varopoulos, *Representation of systems of
measurable sets*, Math. Proc. Cambridge Philos. Soc. **78** (1975), 323–325; H. Yu and Z. Zhang,
*Pure strategy equilibria in games with countable actions*, J. Math. Econom. **43** (2007),
192–200) via the finite Bollobás–Varopoulos theorem (`exists_fin_disjoint_subset_measure_eq`),
weak-$*$ compactness in $L^2(T, \lambda)$, Krein–Milman extreme points, and Lindenstrauss's
atomless perturbation argument.

## Main declarations

- `Papers.«arxiv-1304.0375».exists_nat_disjoint_subset_measure_eq`: countable Bollobás–Varopoulos
  theorem on an atomless probability space.
-/

@[expose] public section

namespace Papers.arxiv_1304_0375

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

section CountableBollobasVaropoulos

/-- Every bounded measurable function on a probability space defines a weak-$*$ functional in the
closed unit ball of `WeakDual ℝ (Lp ℝ 2 lam)` via the $L^2$ inner product. -/
private noncomputable def l2WeakFunctional {T : Type*} [MeasurableSpace T]
    (lam : Measure T)
    {g : T → ℝ} (hg : MemLp g 2 lam) : WeakDual ℝ (Lp ℝ 2 lam) :=
  StrongDual.toWeakDual ((InnerProductSpace.toDual ℝ (Lp ℝ 2 lam)) (hg.toLp g))

private lemma l2WeakFunctional_apply {T : Type*} [MeasurableSpace T]
    (lam : Measure T)
    {g : T → ℝ} (hg : MemLp g 2 lam) (f : Lp ℝ 2 lam) :
    l2WeakFunctional lam hg f = ∫ t, g t * (f : T → ℝ) t ∂lam := by
  change ⟪hg.toLp g, f⟫_ℝ = ∫ t, g t * (f : T → ℝ) t ∂lam
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with t ht
  simp [ht, mul_comm]

private lemma norm_toStrongDual_l2WeakFunctional_le_of_ae_bound {T : Type*} [MeasurableSpace T]
    (lam : Measure T) [IsProbabilityMeasure lam]
    {g : T → ℝ} {C : ℝ} (hC : 0 ≤ C) (hg : MemLp g 2 lam)
    (hbound : ∀ᵐ t ∂lam, |g t| ≤ C) :
    ‖WeakDual.toStrongDual (l2WeakFunctional lam hg)‖ ≤ C := by
  change ‖(InnerProductSpace.toDual ℝ (Lp ℝ 2 lam)) (hg.toLp g)‖ ≤ C
  rw [LinearIsometryEquiv.norm_map, Lp.norm_def, eLpNorm_congr_ae hg.coeFn_toLp]
  calc (eLpNorm g 2 lam).toReal
      ≤ ((lam Set.univ) ^ (ENNReal.toReal (2 : ℝ≥0∞))⁻¹ * ENNReal.ofReal C).toReal :=
        ENNReal.toReal_mono (by simp)
          (eLpNorm_le_of_ae_bound hg.aestronglyMeasurable
            (hbound.mono fun t ht ↦ by rw [Real.norm_eq_abs]; exact ht))
    _ = C := by simp [measure_univ (μ := lam), ENNReal.toReal_ofReal hC]

private lemma integrable_finset_sum_apply {T : Type*} [MeasurableSpace T]
    (μ : Measure T) (s : Finset ℕ) (f : ℕ → T → ℝ)
    (hf : ∀ k ∈ s, Integrable (f k) μ) :
    Integrable (fun t ↦ ∑ k ∈ s, f k t) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma integral_finset_sum_apply {T : Type*} [MeasurableSpace T]
    (μ : Measure T) (s : Finset ℕ) (f : ℕ → T → ℝ)
    (hf : ∀ k ∈ s, Integrable (f k) μ) :
    ∫ t, ∑ k ∈ s, f k t ∂μ = ∑ k ∈ s, ∫ t, f k t ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_apply μ s f fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)),
      ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)]

private lemma continuous_finset_sum_weakDual {X E : Type*} [TopologicalSpace X]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (s : Finset ℕ) (F : ℕ → X → WeakDual ℝ E) (f : E)
    (hF : ∀ k ∈ s, Continuous (fun x ↦ F k x f)) :
    Continuous (fun x ↦ ∑ k ∈ s, F k x f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk))

/-- **Countable Bollobás–Varopoulos theorem**: on an atomless probability space
$(T, \mathcal{T}, \lambda)$, any sequence of measurable sets $(E_k)_{k \in \mathbb{N}}$ and
weights $(w_k)_{k \in \mathbb{N}}$ in $\mathbb{R}_{\ge 0}$ satisfying
$\sum_{k \in s} w_k \le \lambda(\bigcup_{k \in s} E_k)$ for every finite $s \subseteq \mathbb{N}$
admits pairwise disjoint measurable subsets $B_k \subseteq E_k$ with $\lambda(B_k) = w_k$. -/
theorem exists_nat_disjoint_subset_measure_eq {T : Type*} [MeasurableSpace T]
    {lam : Measure T} [IsProbabilityMeasure lam] [IsAtomless lam]
    (E : ℕ → Set T) (hE : ∀ k : ℕ, MeasurableSet (E k))
    (w : ℕ → ℝ≥0∞)
    (hhall : ∀ s : Finset ℕ, ∑ k ∈ s, w k ≤ lam (⋃ k ∈ s, E k)) :
    ∃ B : ℕ → Set T, (∀ k : ℕ, MeasurableSet (B k)) ∧
      Pairwise (fun k₁ k₂ ↦ Disjoint (B k₁) (B k₂)) ∧
      (∀ k : ℕ, B k ⊆ E k) ∧ ∀ k : ℕ, lam (B k) = w k := by
  classical
  let H := Lp ℝ 2 lam
  let W := WeakDual ℝ H
  have : LocallyConvexSpace ℝ W := weakDual_locallyConvexSpace H
  let B₁ : Set W := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) 1
  have hB₁_cpt : IsCompact B₁ := WeakDual.isCompact_closedBall 0 1
  let oneH : H := (memLp_const (1 : ℝ)).toLp (fun _ : T ↦ (1 : ℝ))
  have honeH_ae : (oneH : T → ℝ) =ᵐ[lam] fun _ : T ↦ (1 : ℝ) :=
    (memLp_const (1 : ℝ)).coeFn_toLp
  let K : Set (ℕ → W) :=
    { Λ : ℕ → W |
      (∀ k : ℕ, Λ k ∈ B₁) ∧
      (∀ k : ℕ, Λ k oneH = (w k).toReal) ∧
      (∀ (k : ℕ) (f : H), (0 : H) ≤ f → 0 ≤ Λ k f) ∧
      (∀ (k : ℕ) (f : H), (0 : H) ≤ f → Λ k f ≤ ∫ t in E k, (f : T → ℝ) t ∂lam) ∧
      (∀ (s : Finset ℕ) (f : H), (0 : H) ≤ f →
        ∑ k ∈ s, Λ k f ≤ ∫ t, (f : T → ℝ) t ∂lam) }
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {Λ : ℕ → W | ∀ k : ℕ, Λ k ∈ B₁} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun k ↦ hB₁_cpt.isClosed.preimage (continuous_apply k)
    have h2 : IsClosed {Λ : ℕ → W | ∀ k : ℕ, Λ k oneH = (w k).toReal} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun k ↦ isClosed_eq
        ((WeakDual.eval_continuous oneH).comp (continuous_apply k)) continuous_const
    have h3 : IsClosed {Λ : ℕ → W | ∀ (k : ℕ) (f : H), (0 : H) ≤ f → 0 ≤ Λ k f} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun k ↦ isClosed_iInter fun f ↦ isClosed_iInter fun _ ↦
        isClosed_le continuous_const ((WeakDual.eval_continuous f).comp (continuous_apply k))
    have h4 : IsClosed {Λ : ℕ → W | ∀ (k : ℕ) (f : H), (0 : H) ≤ f →
        Λ k f ≤ ∫ t in E k, (f : T → ℝ) t ∂lam} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun k ↦ isClosed_iInter fun f ↦ isClosed_iInter fun _ ↦
        isClosed_le ((WeakDual.eval_continuous f).comp (continuous_apply k)) continuous_const
    have h5 : IsClosed {Λ : ℕ → W | ∀ (s : Finset ℕ) (f : H), (0 : H) ≤ f →
        ∑ k ∈ s, Λ k f ≤ ∫ t, (f : T → ℝ) t ∂lam} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun s ↦ isClosed_iInter fun f ↦ isClosed_iInter fun _ ↦
        isClosed_le (continuous_finset_sum_weakDual s (fun k (Λ : ℕ → W) ↦ Λ k) f fun k _ ↦
          (WeakDual.eval_continuous f).comp (continuous_apply k)) continuous_const
    exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
  have hK_sub_box : K ⊆ Set.univ.pi (fun _ : ℕ ↦ B₁) := fun Λ hΛ k _ ↦ hΛ.1 k
  have hK_cpt : IsCompact K :=
    (isCompact_univ_pi fun _ : ℕ ↦ hB₁_cpt).of_isClosed_subset hK_closed hK_sub_box
  have hK_conv : Convex ℝ K := by
    rintro Λ₁ hΛ₁ Λ₂ hΛ₂ a b ha hb hab
    have heval : ∀ (k : ℕ) (f : H),
        (a • Λ₁ + b • Λ₂) k f = a * Λ₁ k f + b * Λ₂ k f := fun _ _ ↦ rfl
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k f hf ↦ ?_, fun k f hf ↦ ?_, fun s f hf ↦ ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, B₁, Set.mem_preimage, Metric.mem_closedBall,
        dist_zero_right, map_add, map_smul]
      calc ‖a • WeakDual.toStrongDual (Λ₁ k) + b • WeakDual.toStrongDual (Λ₂ k)‖
          ≤ ‖a • WeakDual.toStrongDual (Λ₁ k)‖ + ‖b • WeakDual.toStrongDual (Λ₂ k)‖ :=
            norm_add_le _ _
        _ = a * ‖WeakDual.toStrongDual (Λ₁ k)‖ + b * ‖WeakDual.toStrongDual (Λ₂ k)‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := by
            gcongr
            · simpa [B₁] using hΛ₁.1 k
            · simpa [B₁] using hΛ₂.1 k
        _ = 1 := by linarith
    · rw [heval, hΛ₁.2.1 k, hΛ₂.2.1 k, ← add_mul, hab, one_mul]
    · rw [heval]
      exact add_nonneg (mul_nonneg ha (hΛ₁.2.2.1 k f hf)) (mul_nonneg hb (hΛ₂.2.2.1 k f hf))
    · rw [heval]
      calc a * Λ₁ k f + b * Λ₂ k f
          ≤ a * (∫ t in E k, (f : T → ℝ) t ∂lam) + b * (∫ t in E k, (f : T → ℝ) t ∂lam) := by
            gcongr
            · exact hΛ₁.2.2.2.1 k f hf
            · exact hΛ₂.2.2.2.1 k f hf
        _ = (a + b) * (∫ t in E k, (f : T → ℝ) t ∂lam) := (add_mul _ _ _).symm
        _ = ∫ t in E k, (f : T → ℝ) t ∂lam := by rw [hab, one_mul]
    · simp_rw [heval, Finset.sum_add_distrib, ← Finset.mul_sum]
      calc a * ∑ k ∈ s, Λ₁ k f + b * ∑ k ∈ s, Λ₂ k f
          ≤ a * (∫ t, (f : T → ℝ) t ∂lam) + b * (∫ t, (f : T → ℝ) t ∂lam) := by
            gcongr
            · exact hΛ₁.2.2.2.2 s f hf
            · exact hΛ₂.2.2.2.2 s f hf
        _ = (a + b) * (∫ t, (f : T → ℝ) t ∂lam) := (add_mul _ _ _).symm
        _ = ∫ t, (f : T → ℝ) t ∂lam := by rw [hab, one_mul]
  have hK_ne : K.Nonempty := by
    have hfin_seq : ∀ N : ℕ, ∃ B_fin : Fin N → Set T,
        (∀ k : Fin N, MeasurableSet (B_fin k)) ∧
        Pairwise (fun k₁ k₂ ↦ Disjoint (B_fin k₁) (B_fin k₂)) ∧
        (∀ k : Fin N, B_fin k ⊆ E k.1) ∧
        (∀ k : Fin N, lam (B_fin k) = w k.1) := by
      intro N
      refine exists_fin_disjoint_subset_measure_eq N (fun k : Fin N ↦ E k.1)
        (fun k ↦ hE k.1) (fun k : Fin N ↦ w k.1) fun J ↦ ?_
      let J' : Finset ℕ := J.image Fin.val
      have hsum_eq : ∑ k ∈ J, w k.1 = ∑ m ∈ J', w m :=
        (Finset.sum_image fun a _ b _ h ↦ Fin.ext h).symm
      have hunion_eq : (⋃ k ∈ J, E k.1) = ⋃ m ∈ J', E m := by
        ext t; simp [J']
      rw [hsum_eq, hunion_eq]
      exact hhall J'
    choose B_fin hB_meas hB_disj hB_sub hB_eq using hfin_seq
    let ind_set : ℕ → ℕ → Set T := fun N k ↦ if h : k < N then B_fin N ⟨k, h⟩ else ∅
    have hind_meas : ∀ N k, MeasurableSet (ind_set N k) := fun N k ↦ by
      dsimp [ind_set]; split_ifs with h
      · exact hB_meas N ⟨k, h⟩
      · exact MeasurableSet.empty
    let ind_fn : ℕ → ℕ → T → ℝ := fun N k ↦ (ind_set N k).indicator (fun _ ↦ (1 : ℝ))
    have hind_memLp : ∀ N k, MemLp (ind_fn N k) 2 lam := fun N k ↦
      MemLp.of_bound (measurable_const.indicator (hind_meas N k)).aestronglyMeasurable 1
        (Eventually.of_forall fun t ↦ by
          dsimp [ind_fn]
          rw [abs_of_nonneg (Set.indicator_nonneg (s := ind_set N k) (f := fun _ ↦ (1 : ℝ))
            (fun _ _ ↦ zero_le_one) t)]
          exact Set.indicator_le_self' (fun _ _ ↦ zero_le_one) t)
    let Λ_seq : ℕ → (ℕ → W) := fun N k ↦ l2WeakFunctional lam (hind_memLp N k)
    have hΛ_in_box : ∀ N : ℕ, Λ_seq N ∈ Set.univ.pi (fun _ : ℕ ↦ B₁) := by
      intro N k _
      simp only [Λ_seq, B₁, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
      refine norm_toStrongDual_l2WeakFunctional_le_of_ae_bound lam zero_le_one (hind_memLp N k)
        (Eventually.of_forall fun t ↦ ?_)
      dsimp [ind_fn]
      rw [abs_of_nonneg (Set.indicator_nonneg (s := ind_set N k) (f := fun _ ↦ (1 : ℝ))
        (fun _ _ ↦ zero_le_one) t)]
      exact Set.indicator_le_self' (fun _ _ ↦ zero_le_one) t
    obtain ⟨Λ₀, hΛ₀_box, hΛ₀_cluster⟩ :=
      (isCompact_univ_pi fun _ : ℕ ↦ hB₁_cpt).exists_clusterPt
        (f := Filter.map Λ_seq atTop)
        (Filter.le_principal_iff.mpr
          (Filter.eventually_map.mpr (Filter.Eventually.of_forall hΛ_in_box)))
    have hlim_in_K : ∀ (F : Set (ℕ → W)), IsClosed F →
        (∀ᶠ N in atTop, Λ_seq N ∈ F) → Λ₀ ∈ F := by
      intro F hF hev
      rw [← hF.closure_eq]
      exact mem_closure_iff_clusterPt.mpr
        (hΛ₀_cluster.mono (Filter.le_principal_iff.mpr (Filter.eventually_map.mpr hev)))
    have hf_ae_nonneg : ∀ f : H, (0 : H) ≤ f → ∀ᵐ t ∂lam, 0 ≤ (f : T → ℝ) t := by
      intro f hf
      have h0 : ((0 : H) : T → ℝ) =ᵐ[lam] (0 : T → ℝ) := Lp.coeFn_zero ℝ 2 lam
      filter_upwards [(Lp.coeFn_le (f := (0 : H)) (g := f)).mpr hf, h0] with t ht1 ht2
      rwa [ht2] at ht1
    refine ⟨Λ₀, fun k ↦ hΛ₀_box k trivial, fun k ↦ ?_, fun k f hf ↦ ?_,
      fun k f hf ↦ ?_, fun s f hf ↦ ?_⟩
    · refine hlim_in_K _ (isClosed_eq ((WeakDual.eval_continuous oneH).comp (continuous_apply k))
        continuous_const) ?_
      filter_upwards [Filter.eventually_gt_atTop k] with N hkN
      dsimp [Λ_seq]
      rw [l2WeakFunctional_apply]
      have hae : (fun t ↦ ind_fn N k t * (oneH : T → ℝ) t) =ᵐ[lam]
          (B_fin N ⟨k, hkN⟩).indicator (fun _ ↦ (1 : ℝ)) := by
        filter_upwards [honeH_ae] with t ht
        simp [ind_fn, ind_set, hkN, ht]
      rw [integral_congr_ae hae, integral_indicator (hB_meas N ⟨k, hkN⟩),
        setIntegral_const, Measure.real, hB_eq N ⟨k, hkN⟩]
      simp [smul_eq_mul]
    · refine hlim_in_K _
        (isClosed_le continuous_const ((WeakDual.eval_continuous f).comp (continuous_apply k))) ?_
      filter_upwards [Filter.eventually_gt_atTop k] with N hkN
      dsimp [Λ_seq]
      rw [l2WeakFunctional_apply]
      refine integral_nonneg_of_ae ?_
      filter_upwards [hf_ae_nonneg f hf] with t ht
      exact mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t) ht
    · refine hlim_in_K _
        (isClosed_le ((WeakDual.eval_continuous f).comp (continuous_apply k)) continuous_const) ?_
      filter_upwards [Filter.eventually_gt_atTop k] with N hkN
      dsimp [Λ_seq]
      rw [l2WeakFunctional_apply, ← integral_indicator (hE k)]
      refine integral_mono_ae
        ((hind_memLp N k).integrable_mul (Lp.memLp f))
        (((Lp.memLp f).integrable one_le_two).integrableOn.integrable_indicator (hE k)) ?_
      filter_upwards [hf_ae_nonneg f hf] with t ht
      have hind_eq : ind_fn N k t = (B_fin N ⟨k, hkN⟩).indicator (fun _ ↦ (1 : ℝ)) t := by
        simp [ind_fn, ind_set, hkN]
      rw [hind_eq]
      by_cases htB : t ∈ B_fin N ⟨k, hkN⟩
      · have htE : t ∈ E k := hB_sub N ⟨k, hkN⟩ htB
        simp [htB, htE]
      · simp only [htB, Set.indicator_of_notMem, not_false_eq_true, zero_mul]
        exact Set.indicator_nonneg (fun _ _ ↦ ht) t
    · refine hlim_in_K _ (isClosed_le (continuous_finset_sum_weakDual s
        (fun k (Λ : ℕ → W) ↦ Λ k) f fun k _ ↦
        (WeakDual.eval_continuous f).comp (continuous_apply k)) continuous_const) ?_
      filter_upwards [Filter.eventually_gt_atTop (s.sup id)] with N hNs
      have hl2 : ∀ k, Λ_seq N k f = ∫ t, ind_fn N k t * (f : T → ℝ) t ∂lam :=
        fun k ↦ l2WeakFunctional_apply lam (hind_memLp N k) f
      simp_rw [hl2]
      rw [← integral_finset_sum_apply lam s (fun k t ↦ ind_fn N k t * (f : T → ℝ) t) fun k _ ↦
        (hind_memLp N k).integrable_mul (Lp.memLp f)]
      refine integral_mono_ae
        (integrable_finset_sum_apply lam s (fun k t ↦ ind_fn N k t * (f : T → ℝ) t) fun k _ ↦
          (hind_memLp N k).integrable_mul (Lp.memLp f))
        ((Lp.memLp f).integrable one_le_two) ?_
      filter_upwards [hf_ae_nonneg f hf] with t ht
      have hsum_le_one : ∑ k ∈ s, ind_fn N k t ≤ 1 := by
        by_cases hex : ∃ (k : ℕ) (hk : k ∈ s),
          t ∈ B_fin N ⟨k, lt_of_le_of_lt (Finset.le_sup (f := id) hk) hNs⟩
        · obtain ⟨k₀, hk₀s, htk₀⟩ := hex
          have hk₀N : k₀ < N := lt_of_le_of_lt (Finset.le_sup (f := id) hk₀s) hNs
          rw [Finset.sum_eq_single k₀]
          · have hind_eq : ind_fn N k₀ t =
                (B_fin N ⟨k₀, hk₀N⟩).indicator (fun _ ↦ (1 : ℝ)) t := by
              simp [ind_fn, ind_set, hk₀N]
            rw [hind_eq, Set.indicator_of_mem htk₀]
          · intro k hks hne
            have hkN : k < N := lt_of_le_of_lt (Finset.le_sup (f := id) hks) hNs
            have hdisj := hB_disj N (fun h : (⟨k, hkN⟩ : Fin N) = ⟨k₀, hk₀N⟩ ↦
              hne (congrArg Fin.val h))
            have hind_eq : ind_fn N k t = (B_fin N ⟨k, hkN⟩).indicator (fun _ ↦ (1 : ℝ)) t := by
              simp [ind_fn, ind_set, hkN]
            rw [hind_eq, Set.indicator_of_notMem (Set.disjoint_right.mp hdisj htk₀)]
          · intro hnot; exact absurd hk₀s hnot
        · push Not at hex
          have h0 : ∑ k ∈ s, ind_fn N k t = 0 := Finset.sum_eq_zero fun k hks ↦ by
            have hkN : k < N := lt_of_le_of_lt (Finset.le_sup (f := id) hks) hNs
            have hind_eq : ind_fn N k t = (B_fin N ⟨k, hkN⟩).indicator (fun _ ↦ (1 : ℝ)) t := by
              simp [ind_fn, ind_set, hkN]
            rw [hind_eq, Set.indicator_of_notMem (hex k hks)]
          linarith
      calc ∑ k ∈ s, ind_fn N k t * (f : T → ℝ) t
          = (∑ k ∈ s, ind_fn N k t) * (f : T → ℝ) t := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (f : T → ℝ) t := mul_le_mul_of_nonneg_right hsum_le_one ht
        _ = (f : T → ℝ) t := one_mul _
  -- Apply Krein-Milman to obtain an extreme point Λ_ext ∈ K.extremePoints ℝ
  obtain ⟨Λ_ext, hΛ_ext⟩ := hK_cpt.extremePoints_nonempty hK_ne
  have hΛ_mem : Λ_ext ∈ K := extremePoints_subset hΛ_ext
  let g_lp : ℕ → H := fun k ↦
    (InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual (Λ_ext k))
  have hg_inner : ∀ (k : ℕ) (f : H), Λ_ext k f = ∫ t, (g_lp k : T → ℝ) t * (f : T → ℝ) t ∂lam := by
    intro k f
    have h1 : Λ_ext k f = WeakDual.toStrongDual (Λ_ext k) f := rfl
    rw [h1, ← LinearIsometryEquiv.apply_symm_apply (InnerProductSpace.toDual ℝ H)
      (WeakDual.toStrongDual (Λ_ext k))]
    change ⟪g_lp k, f⟫_ℝ = _
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards with t
    exact mul_comm _ _
  let g : ℕ → T → ℝ := fun k ↦ (Lp.aestronglyMeasurable (g_lp k)).aemeasurable.mk (g_lp k)
  have hg_meas : ∀ k : ℕ, Measurable (g k) := fun k ↦
    (Lp.aestronglyMeasurable (g_lp k)).aemeasurable.measurable_mk
  have hg_ae : ∀ k : ℕ, g k =ᵐ[lam] (g_lp k : T → ℝ) := fun k ↦
    (Lp.aestronglyMeasurable (g_lp k)).aemeasurable.ae_eq_mk.symm
  have hg_int : ∀ k : ℕ, Integrable (g k) lam := fun k ↦
    ((Lp.memLp (g_lp k)).integrable one_le_two).congr (hg_ae k).symm
  let indH (S : Set T) (hS : MeasurableSet S) : H :=
    (memLp_indicator_const 2 hS.nullMeasurableSet (1 : ℝ) (Or.inr (measure_ne_top lam S))).toLp
      (S.indicator (fun _ ↦ (1 : ℝ)))
  have hindH_nonneg : ∀ (S : Set T) (hS : MeasurableSet S), (0 : H) ≤ indH S hS := by
    intro S hS
    rw [← Lp.coeFn_le]
    have h0 : ((0 : H) : T → ℝ) =ᵐ[lam] (0 : T → ℝ) := Lp.coeFn_zero ℝ 2 lam
    filter_upwards [(memLp_indicator_const 2 hS.nullMeasurableSet (1 : ℝ)
      (Or.inr (measure_ne_top lam S))).coeFn_toLp, h0] with t ht h0t
    rw [ht, h0t]
    exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t
  have hg_setIntegral : ∀ (k : ℕ) (S : Set T) (hS : MeasurableSet S),
      Λ_ext k (indH S hS) = ∫ t in S, g k t ∂lam := by
    intro k S hS
    rw [hg_inner k (indH S hS), ← integral_indicator hS]
    refine integral_congr_ae ?_
    filter_upwards [hg_ae k, (memLp_indicator_const 2 hS.nullMeasurableSet (1 : ℝ)
      (Or.inr (measure_ne_top lam S))).coeFn_toLp] with t hgt hindt
    rw [hindt]
    by_cases htS : t ∈ S <;> simp [htS, hgt]
  -- Pointwise a.e. bounds: 0 ≤ g k ≤ 1_{E k} and ∑_{k ∈ s} g k ≤ 1
  have hg_nonneg : ∀ k : ℕ, 0 ≤ᵐ[lam] g k := by
    intro k
    let S := {t : T | g k t < 0}
    have hS : MeasurableSet S := measurableSet_lt (hg_meas k) measurable_const
    by_cases hS0 : lam S = 0
    · filter_upwards [compl_mem_ae_iff.mpr hS0] with t ht
      by_contra hgt
      push Not at hgt
      exact ht hgt
    · have hint_pos : 0 < ∫ t in S, -g k t ∂lam := by
        refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (hg_int k).integrableOn.neg).mpr ?_
        · filter_upwards [ae_restrict_mem hS] with t (ht : g k t < 0)
          simp only [Pi.neg_apply, Pi.zero_apply]
          linarith
        · have hsub : S ⊆ Function.support (fun t ↦ -g k t) ∩ S :=
            fun t (ht : g k t < 0) ↦ ⟨by simp [ne_of_lt ht], ht⟩
          exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hS0) (measure_mono hsub)
      rw [integral_neg] at hint_pos
      have hnonneg := hΛ_mem.2.2.1 k (indH S hS) (hindH_nonneg S hS)
      rw [hg_setIntegral k S hS] at hnonneg
      linarith
  have hg_le_E : ∀ k : ℕ, g k ≤ᵐ[lam] (E k).indicator (fun _ ↦ (1 : ℝ)) := by
    intro k
    have hout : ∀ᵐ t ∂lam, t ∉ E k → g k t ≤ 0 := by
      let S := (E k)ᶜ ∩ {t : T | 0 < g k t}
      have hS : MeasurableSet S :=
        (hE k).compl.inter (measurableSet_lt measurable_const (hg_meas k))
      by_cases hS0 : lam S = 0
      · filter_upwards [compl_mem_ae_iff.mpr hS0] with t ht htE
        by_contra hgt
        push Not at hgt
        exact ht ⟨htE, hgt⟩
      · have hint_pos : 0 < ∫ t in S, g k t ∂lam := by
          refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (hg_int k).integrableOn).mpr ?_
          · filter_upwards [ae_restrict_of_ae (hg_nonneg k)] with t ht; exact ht
          · have hsub : S ⊆ Function.support (g k) ∩ S := fun t ht ↦ ⟨ne_of_gt ht.2, ht⟩
            exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hS0) (measure_mono hsub)
        have hle := hΛ_mem.2.2.2.1 k (indH S hS) (hindH_nonneg S hS)
        rw [hg_setIntegral k S hS] at hle
        have h0 : ∫ t in E k, (indH S hS : T → ℝ) t ∂lam = 0 := by
          rw [← integral_indicator (hE k)]
          refine integral_eq_zero_of_ae ?_
          have hind_ae := (memLp_indicator_const 2 hS.nullMeasurableSet (1 : ℝ)
            (Or.inr (measure_ne_top lam S))).coeFn_toLp
          filter_upwards [hind_ae] with t hindt
          dsimp [indH]
          by_cases htE : t ∈ E k
          · have htS : t ∉ S := fun htS ↦ htS.1 htE
            simp [htE, hindt, htS]
          · simp [htE]
        linarith
    have hin : ∀ᵐ t ∂lam, t ∈ E k → g k t ≤ 1 := by
      let S := E k ∩ {t : T | 1 < g k t}
      have hS : MeasurableSet S := (hE k).inter (measurableSet_lt measurable_const (hg_meas k))
      by_cases hS0 : lam S = 0
      · filter_upwards [compl_mem_ae_iff.mpr hS0] with t ht htE
        by_contra hgt
        push Not at hgt
        exact ht ⟨htE, hgt⟩
      · have hle := hΛ_mem.2.2.2.1 k (indH S hS) (hindH_nonneg S hS)
        rw [hg_setIntegral k S hS] at hle
        have hrhs : ∫ t in E k, (indH S hS : T → ℝ) t ∂lam = (lam S).toReal := by
          rw [← integral_indicator (hE k)]
          have hae : (E k).indicator (fun t ↦ (indH S hS : T → ℝ) t) =ᵐ[lam]
              S.indicator (fun _ ↦ (1 : ℝ)) := by
            have hind_ae := (memLp_indicator_const 2 hS.nullMeasurableSet (1 : ℝ)
              (Or.inr (measure_ne_top lam S))).coeFn_toLp
            filter_upwards [hind_ae] with t hindt
            by_cases htE : t ∈ E k
            · simp only [htE, Set.indicator_of_mem, indH]
              rw [hindt]
            · have htS : t ∉ S := fun h ↦ htE h.1
              simp [htE, htS]
          rw [integral_congr_ae hae, integral_indicator hS, setIntegral_const]
          simp [Measure.real, smul_eq_mul]
        have hint_diff : 0 < ∫ t in S, (g k t - 1) ∂lam := by
          refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
            ((hg_int k).integrableOn.sub (integrableOn_const (hs := measure_ne_top lam S)))).mpr ?_
          · filter_upwards [ae_restrict_mem hS] with t ht
            exact sub_nonneg.mpr (le_of_lt ht.2)
          · have hsub : S ⊆ Function.support (fun t ↦ g k t - 1) ∩ S :=
              fun t ht ↦ ⟨sub_ne_zero.mpr (ne_of_gt ht.2), ht⟩
            exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hS0) (measure_mono hsub)
        rw [integral_sub (hg_int k).integrableOn
          (integrableOn_const (hs := measure_ne_top lam S)),
          setIntegral_const, Measure.real, smul_eq_mul, mul_one] at hint_diff
        linarith
    filter_upwards [hout, hin] with t ht1 ht2
    by_cases htE : t ∈ E k
    · simp [htE, ht2 htE]
    · simp [htE, ht1 htE]
  have hg_sum_le : ∀ s : Finset ℕ, ∑ k ∈ s, g k ≤ᵐ[lam] 1 := by
    intro s
    let S := {t : T | 1 < ∑ k ∈ s, g k t}
    have hS : MeasurableSet S := measurableSet_lt measurable_const
      (Finset.measurable_sum s fun k _ ↦ hg_meas k)
    by_cases hS0 : lam S = 0
    · filter_upwards [compl_mem_ae_iff.mpr hS0] with t ht
      by_contra hgt
      push Not at hgt
      simp only [Finset.sum_apply, Pi.one_apply] at hgt
      simp only [S] at ht
      exact ht hgt
    · have hle := hΛ_mem.2.2.2.2 s (indH S hS) (hindH_nonneg S hS)
      simp_rw [hg_setIntegral _ S hS] at hle
      have hrhs : ∫ t, (indH S hS : T → ℝ) t ∂lam = (lam S).toReal := by
        rw [integral_congr_ae (memLp_indicator_const 2 hS.nullMeasurableSet (1 : ℝ)
          (Or.inr (measure_ne_top lam S))).coeFn_toLp, integral_indicator hS, setIntegral_const]
        simp [Measure.real, smul_eq_mul]
      have hint_sum_on : Integrable (fun t ↦ ∑ k ∈ s, g k t) (lam.restrict S) :=
        integrable_finset_sum_apply (lam.restrict S) s g fun k _ ↦ (hg_int k).integrableOn
      have hint_diff : 0 < ∫ t in S, ((∑ k ∈ s, g k t) - 1) ∂lam := by
        refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
          (hint_sum_on.sub (integrableOn_const (hs := measure_ne_top lam S)))).mpr ?_
        · filter_upwards [ae_restrict_mem hS] with t (ht : 1 < ∑ k ∈ s, g k t)
          exact sub_nonneg.mpr (le_of_lt ht)
        · have hsub : S ⊆ Function.support (fun t ↦ (∑ k ∈ s, g k t) - 1) ∩ S :=
            fun t (ht : 1 < ∑ k ∈ s, g k t) ↦ ⟨sub_ne_zero.mpr (ne_of_gt ht), ht⟩
          exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hS0) (measure_mono hsub)
      rw [integral_sub hint_sum_on
        (integrableOn_const (hs := measure_ne_top lam S)),
        integral_finset_sum_apply (lam.restrict S) s g fun k _ ↦ (hg_int k).integrableOn,
        setIntegral_const, Measure.real, smul_eq_mul, mul_one] at hint_diff
      linarith
  -- Lindenstrauss extreme-point dichotomy: g k t ∈ {0, 1} a.e. for all k
  have hg_zero_one : ∀ k : ℕ, ∀ᵐ t ∂lam, g k t = 0 ∨ g k t = 1 := by
    by_contra hall
    push Not at hall
    obtain ⟨k₀, hk₀⟩ := hall
    let band : ℕ → ℕ → Set T := fun k m ↦
      E k ∩ {t : T | (1 / (m + 2 : ℝ)) ≤ g k t ∧ g k t ≤ 1 - 1 / (m + 2 : ℝ)}
    have hband_meas : ∀ k m, MeasurableSet (band k m) := fun k m ↦
      (hE k).inter ((measurableSet_le measurable_const (hg_meas k)).inter
        (measurableSet_le (hg_meas k) measurable_const))
    have hex_n : ∃ n : ℕ, 0 < lam (band k₀ n) := by
      by_contra hnone
      push Not at hnone
      have hzero : ∀ n : ℕ, lam (band k₀ n) = 0 := fun n ↦ nonpos_iff_eq_zero.mp (hnone n)
      apply hk₀
      filter_upwards [hg_nonneg k₀, hg_le_E k₀,
        ae_all_iff.mpr fun n ↦ compl_mem_ae_iff.mpr (hzero n)] with t h0 h1 hnot
      by_cases htE : t ∈ E k₀
      · simp only [htE, Set.indicator_of_mem] at h1
        by_contra h01
        have hpos1 : 0 < g k₀ t := lt_of_le_of_ne h0 (Ne.symm h01.1)
        have hpos2 : 0 < 1 - g k₀ t := sub_pos.mpr (lt_of_le_of_ne h1 h01.2)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hpos1 hpos2)
        have hn1 : (1 / (n + 2 : ℝ)) ≤ g k₀ t := by
          have : (1 / (n + 2 : ℝ)) ≤ 1 / (n + 1 : ℝ) := by gcongr; linarith
          linarith [lt_of_lt_of_le hn (min_le_left _ _)]
        have hn2 : g k₀ t ≤ 1 - 1 / (n + 2 : ℝ) := by
          have : (1 / (n + 2 : ℝ)) ≤ 1 / (n + 1 : ℝ) := by gcongr; linarith
          linarith [lt_of_lt_of_le hn (min_le_right _ _)]
        exact hnot n ⟨htE, hn1, hn2⟩
      · simp only [htE, Set.indicator_of_notMem, not_false_eq_true] at h1
        exact fun h01 ↦ h01.1 (le_antisymm h1 h0)
    obtain ⟨n, hn_pos⟩ := hex_n
    let A := band k₀ n
    have hA_meas : MeasurableSet A := hband_meas k₀ n
    have hg_memLp : ∀ k : ℕ, MemLp (g k) 2 lam := fun k ↦
      (Lp.memLp (g_lp k)).ae_eq (hg_ae k).symm
    have hg_rep : ∀ (k : ℕ) (f : H), Λ_ext k f = l2WeakFunctional lam (hg_memLp k) f := by
      intro k f
      rw [hg_inner k f, l2WeakFunctional_apply]
      refine integral_congr_ae ?_
      filter_upwards [hg_ae k] with t ht
      rw [ht]
    -- Helper constructing a balanced perturbation function and functional on any positive-measure S
    have hpert_spec : ∀ (S : Set T) (hS : MeasurableSet S) (hS_pos : 0 < lam S)
        (δ : ℝ), 0 < δ → δ ≤ 1 →
        ∃ (h : T → ℝ) (hh_memLp : MemLp h 2 lam),
          (∀ t, |h t| ≤ δ) ∧
          (∀ t ∉ S, h t = 0) ∧
          l2WeakFunctional lam hh_memLp oneH = 0 ∧
          l2WeakFunctional lam hh_memLp ≠ 0 := by
      intro S hS hS_pos δ hδ_pos _
      obtain ⟨S₁, hS₁_meas, hS₁_sub, hS₁_eq⟩ :=
        IsAtomless.exists_subset_measure_eq (μ := lam) hS ENNReal.half_le_self
      let S₂ := S \ S₁
      have hS₂_meas : MeasurableSet S₂ := hS.diff hS₁_meas
      have hS₁_fin : lam S₁ ≠ ∞ := (measure_lt_top lam S₁).ne
      have hS₂_eq : lam S₂ = lam S / 2 := by
        rw [measure_sdiff hS₁_sub hS₁_meas.nullMeasurableSet hS₁_fin, hS₁_eq]
        exact ENNReal.sub_eq_of_eq_add (ENNReal.div_ne_top (measure_ne_top lam S) two_ne_zero)
          (ENNReal.add_halves _).symm
      let h : T → ℝ := fun t ↦ if t ∈ S₁ then δ else if t ∈ S₂ then -δ else 0
      have hh_meas : Measurable h :=
        measurable_const.ite hS₁_meas (measurable_const.ite hS₂_meas measurable_const)
      have hh_bound : ∀ t, |h t| ≤ δ := fun t ↦ by
        dsimp [h]; split_ifs
        · exact (abs_of_pos hδ_pos).le
        · rw [abs_neg]; exact (abs_of_pos hδ_pos).le
        · simp [hδ_pos.le]
      have hh_out : ∀ t ∉ S, h t = 0 := fun t htS ↦ by
        dsimp [h]
        have h1 : t ∉ S₁ := fun h1 ↦ htS (hS₁_sub h1)
        have h2 : t ∉ S₂ := fun h2 ↦ htS h2.1
        simp [h1, h2]
      have hh_memLp : MemLp h 2 lam :=
        MemLp.of_bound hh_meas.aestronglyMeasurable δ
          (Eventually.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact hh_bound t)
      have hh_eq_ind : h = fun t ↦ S₁.indicator (fun _ ↦ δ) t - S₂.indicator (fun _ ↦ δ) t := by
        ext t
        dsimp [h]
        by_cases ht₁ : t ∈ S₁
        · have ht₂ : t ∉ S₂ := fun h2 ↦ h2.2 ht₁
          simp [ht₁, ht₂]
        · by_cases ht₂ : t ∈ S₂ <;> simp [ht₁, ht₂]
      refine ⟨h, hh_memLp, hh_bound, hh_out, ?_, ?_⟩
      · rw [l2WeakFunctional_apply]
        have hae : (fun t ↦ h t * (oneH : T → ℝ) t) =ᵐ[lam] h := by
          filter_upwards [honeH_ae] with t ht; simp [ht]
        rw [integral_congr_ae hae, hh_eq_ind,
          integral_sub ((integrable_const δ).indicator hS₁_meas)
            ((integrable_const δ).indicator hS₂_meas),
          integral_indicator hS₁_meas, integral_indicator hS₂_meas,
          setIntegral_const, setIntegral_const, Measure.real, Measure.real,
          hS₁_eq, hS₂_eq, sub_self]
      · intro h0
        have heval := DFunLike.congr_fun h0 (indH S₁ hS₁_meas)
        have hzero0 : (0 : W) (indH S₁ hS₁_meas) = 0 := rfl
        rw [l2WeakFunctional_apply, hzero0] at heval
        have hae : (fun t ↦ h t * (indH S₁ hS₁_meas : T → ℝ) t) =ᵐ[lam]
            S₁.indicator (fun _ ↦ δ) := by
          filter_upwards [(memLp_indicator_const 2 hS₁_meas.nullMeasurableSet (1 : ℝ)
            (Or.inr (measure_ne_top lam S₁))).coeFn_toLp] with t hindt
          dsimp [indH]
          rw [hindt]
          by_cases ht₁ : t ∈ S₁ <;> simp [h, ht₁]
        rw [integral_congr_ae hae, integral_indicator hS₁_meas, setIntegral_const,
          Measure.real, hS₁_eq, smul_eq_mul] at heval
        have hpos_m : 0 < (lam S / 2).toReal := by
          rw [ENNReal.toReal_div, ENNReal.toReal_ofNat]
          exact div_pos (ENNReal.toReal_pos hS_pos.ne' (measure_ne_top lam S)) two_pos
        linarith [mul_pos hpos_m hδ_pos]
    -- Any perturbation sequence Δ ∈ L² with zero mass, [0, 1_E] bounds, and sum ≤ 1 stays in K
    have hpert_mem_K : ∀ (Δ : ℕ → T → ℝ) (hΔ_memLp : ∀ k, MemLp (Δ k) 2 lam),
        (∀ k, l2WeakFunctional lam (hΔ_memLp k) oneH = 0) →
        (∀ k, ∀ᵐ t ∂lam, 0 ≤ g k t + Δ k t ∧ g k t + Δ k t ≤ (E k).indicator 1 t) →
        (∀ s : Finset ℕ, ∀ᵐ t ∂lam, ∑ k ∈ s, (g k t + Δ k t) ≤ 1) →
        (fun k ↦ Λ_ext k + l2WeakFunctional lam (hΔ_memLp k)) ∈ K := by
      intro Δ hΔ_memLp hΔ_one hΔ_bounds hΔ_sum
      have hcomb : ∀ k, Λ_ext k + l2WeakFunctional lam (hΔ_memLp k) =
          l2WeakFunctional lam ((hg_memLp k).add (hΔ_memLp k)) := by
        intro k; refine DFunLike.ext _ _ fun f ↦ ?_
        change Λ_ext k f + l2WeakFunctional lam (hΔ_memLp k) f =
          l2WeakFunctional lam ((hg_memLp k).add (hΔ_memLp k)) f
        have hint1 : Integrable (fun t ↦ g k t * (f : T → ℝ) t) lam :=
          (hg_memLp k).integrable_mul (Lp.memLp f)
        have hint2 : Integrable (fun t ↦ Δ k t * (f : T → ℝ) t) lam :=
          (hΔ_memLp k).integrable_mul (Lp.memLp f)
        rw [hg_rep k, l2WeakFunctional_apply, l2WeakFunctional_apply, l2WeakFunctional_apply,
          ← integral_add hint1 hint2]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        simp [add_mul]
      refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k f hf ↦ ?_, fun k f hf ↦ ?_, fun s f hf ↦ ?_⟩
      · simp only [B₁, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, hcomb k]
        refine norm_toStrongDual_l2WeakFunctional_le_of_ae_bound lam zero_le_one
          ((hg_memLp k).add (hΔ_memLp k)) ?_
        filter_upwards [hΔ_bounds k] with t ⟨h0, h1⟩
        simp only [Pi.add_apply]
        rw [abs_of_nonneg h0]
        exact h1.trans (Set.indicator_le_self' (fun _ _ ↦ zero_le_one) t)
      · dsimp only
        change Λ_ext k oneH + l2WeakFunctional lam (hΔ_memLp k) oneH = (w k).toReal
        rw [hΔ_one k, add_zero]; exact hΛ_mem.2.1 k
      · dsimp only
        rw [hcomb k, l2WeakFunctional_apply]
        refine integral_nonneg_of_ae ?_
        have hf0 : ∀ᵐ t ∂lam, 0 ≤ (f : T → ℝ) t := by
          have h0 : ((0 : H) : T → ℝ) =ᵐ[lam] (0 : T → ℝ) := Lp.coeFn_zero ℝ 2 lam
          filter_upwards [(Lp.coeFn_le (f := (0 : H)) (g := f)).mpr hf, h0] with t ht1 ht2
          rwa [ht2] at ht1
        filter_upwards [hΔ_bounds k, hf0] with t ⟨h0, _⟩ hft
        exact mul_nonneg h0 hft
      · dsimp only
        rw [hcomb k, l2WeakFunctional_apply, ← integral_indicator (hE k)]
        refine integral_mono_ae
          (((hg_memLp k).add (hΔ_memLp k)).integrable_mul (Lp.memLp f))
          (((Lp.memLp f).integrable one_le_two).integrableOn.integrable_indicator (hE k)) ?_
        have hf0 : ∀ᵐ t ∂lam, 0 ≤ (f : T → ℝ) t := by
          have h0 : ((0 : H) : T → ℝ) =ᵐ[lam] (0 : T → ℝ) := Lp.coeFn_zero ℝ 2 lam
          filter_upwards [(Lp.coeFn_le (f := (0 : H)) (g := f)).mpr hf, h0] with t ht1 ht2
          rwa [ht2] at ht1
        filter_upwards [hΔ_bounds k, hf0] with t ⟨h0, h1⟩ hft
        by_cases htE : t ∈ E k
        · simp only [htE, Set.indicator_of_mem, Pi.add_apply, Pi.one_apply] at h1 ⊢
          exact (mul_le_mul_of_nonneg_right h1 hft).trans_eq (one_mul _)
        · simp only [htE, Set.indicator_of_notMem, not_false_eq_true] at h1
          have heq0 : g k t + Δ k t = 0 := le_antisymm h1 h0
          simp only [htE, Set.indicator_of_notMem, not_false_eq_true, Pi.add_apply, heq0, zero_mul]
          exact le_rfl
      · dsimp only
        have hl2 : ∀ k, (Λ_ext k + l2WeakFunctional lam (hΔ_memLp k)) f =
            ∫ t, (g k + Δ k) t * (f : T → ℝ) t ∂lam := by
          intro k
          rw [DFunLike.congr_fun (hcomb k) f, l2WeakFunctional_apply]
        rw [Finset.sum_congr rfl fun k _ ↦ hl2 k]
        rw [← integral_finset_sum_apply lam s (fun k t ↦ (g k + Δ k) t * (f : T → ℝ) t) fun k _ ↦
          ((hg_memLp k).add (hΔ_memLp k)).integrable_mul (Lp.memLp f)]
        refine integral_mono_ae
          (integrable_finset_sum_apply lam s (fun k t ↦ (g k + Δ k) t * (f : T → ℝ) t) fun k _ ↦
            ((hg_memLp k).add (hΔ_memLp k)).integrable_mul (Lp.memLp f))
          ((Lp.memLp f).integrable one_le_two) ?_
        have hf0 : ∀ᵐ t ∂lam, 0 ≤ (f : T → ℝ) t := by
          have h0 : ((0 : H) : T → ℝ) =ᵐ[lam] (0 : T → ℝ) := Lp.coeFn_zero ℝ 2 lam
          filter_upwards [(Lp.coeFn_le (f := (0 : H)) (g := f)).mpr hf, h0] with t ht1 ht2
          rwa [ht2] at ht1
        filter_upwards [hΔ_sum s, hf0] with t hsum hft
        calc ∑ k ∈ s, (g k + Δ k) t * (f : T → ℝ) t
            = (∑ k ∈ s, (g k t + Δ k t)) * (f : T → ℝ) t := by
                simp only [Pi.add_apply]; rw [Finset.sum_mul]
          _ ≤ 1 * (f : T → ℝ) t := mul_le_mul_of_nonneg_right hsum hft
          _ = (f : T → ℝ) t := one_mul _
    -- Helper turning two symmetric valid perturbations Δ, -Δ with Δ k₀ = h into a contradiction
    have hcontra_of_pert : ∀ (Δ : ℕ → T → ℝ) (hΔ_memLp : ∀ k, MemLp (Δ k) 2 lam),
        l2WeakFunctional lam (hΔ_memLp k₀) ≠ 0 →
        (∀ k, l2WeakFunctional lam (hΔ_memLp k) oneH = 0) →
        (∀ k, ∀ᵐ t ∂lam, 0 ≤ g k t + Δ k t ∧ g k t + Δ k t ≤ (E k).indicator 1 t) →
        (∀ k, ∀ᵐ t ∂lam, 0 ≤ g k t - Δ k t ∧ g k t - Δ k t ≤ (E k).indicator 1 t) →
        (∀ s : Finset ℕ, ∀ᵐ t ∂lam, ∑ k ∈ s, (g k t + Δ k t) ≤ 1) →
        (∀ s : Finset ℕ, ∀ᵐ t ∂lam, ∑ k ∈ s, (g k t - Δ k t) ≤ 1) →
        False := by
      intro Δ hΔ_memLp hk₀_ne hΔ_one hΔ_pos hΔ_neg hsum_pos hsum_neg
      have hneg_memLp : ∀ k, MemLp (fun t ↦ -Δ k t) 2 lam := fun k ↦ (hΔ_memLp k).neg
      have hneg_one : ∀ k, l2WeakFunctional lam (hneg_memLp k) oneH = 0 := by
        intro k; rw [l2WeakFunctional_apply]
        have : (fun t ↦ -Δ k t * (oneH : T → ℝ) t) = fun t ↦ -(Δ k t * (oneH : T → ℝ) t) := by
          ext t; ring
        rw [this, integral_neg, ← l2WeakFunctional_apply (hg := hΔ_memLp k), hΔ_one k, neg_zero]
      have hneg_bounds : ∀ k, ∀ᵐ t ∂lam,
          0 ≤ g k t + (-Δ k t) ∧ g k t + (-Δ k t) ≤ (E k).indicator 1 t := by
        intro k; filter_upwards [hΔ_neg k] with t ht
        simpa [sub_eq_add_neg] using ht
      have hneg_sum : ∀ s : Finset ℕ, ∀ᵐ t ∂lam, ∑ k ∈ s, (g k t + (-Δ k t)) ≤ 1 := by
        intro s; filter_upwards [hsum_neg s] with t ht
        simpa [sub_eq_add_neg] using ht
      let Λ₁ : ℕ → W := fun k ↦ Λ_ext k + l2WeakFunctional lam (hΔ_memLp k)
      let Λ₂ : ℕ → W := fun k ↦ Λ_ext k + l2WeakFunctional lam (hneg_memLp k)
      have hΛ₁ : Λ₁ ∈ K := hpert_mem_K Δ hΔ_memLp hΔ_one hΔ_pos hsum_pos
      have hΛ₂ : Λ₂ ∈ K := hpert_mem_K (fun k t ↦ -Δ k t) hneg_memLp hneg_one hneg_bounds hneg_sum
      have hmid : (1 / 2 : ℝ) • Λ₁ + (1 / 2 : ℝ) • Λ₂ = Λ_ext := by
        funext k
        refine DFunLike.ext _ _ fun f ↦ ?_
        change (1 / 2 : ℝ) * (Λ_ext k f + l2WeakFunctional lam (hΔ_memLp k) f) +
          (1 / 2 : ℝ) * (Λ_ext k f + l2WeakFunctional lam (hneg_memLp k) f) = Λ_ext k f
        rw [l2WeakFunctional_apply, l2WeakFunctional_apply]
        have : (fun t ↦ -Δ k t * (f : T → ℝ) t) = fun t ↦ -(Δ k t * (f : T → ℝ) t) := by
          ext t; ring
        rw [this, integral_neg]
        ring
      have hne12 : Λ₁ ≠ Λ₂ := by
        intro heq
        have hk₀ := congrFun heq k₀
        apply hk₀_ne
        refine DFunLike.ext _ _ fun f ↦ ?_
        have hfk₀ := DFunLike.congr_fun hk₀ f
        change Λ_ext k₀ f + l2WeakFunctional lam (hΔ_memLp k₀) f =
          Λ_ext k₀ f + l2WeakFunctional lam (hneg_memLp k₀) f at hfk₀
        rw [l2WeakFunctional_apply (hg := hΔ_memLp k₀),
          l2WeakFunctional_apply (hg := hneg_memLp k₀)] at hfk₀
        have : (fun t ↦ -Δ k₀ t * (f : T → ℝ) t) = fun t ↦ -(Δ k₀ t * (f : T → ℝ) t) := by
          ext t; ring
        rw [this, integral_neg] at hfk₀
        change l2WeakFunctional lam (hΔ_memLp k₀) f = 0
        rw [l2WeakFunctional_apply (hg := hΔ_memLp k₀)]
        linarith
      have h1_eq : Λ₁ = Λ_ext :=
        hΛ_ext.2 hΛ₁ hΛ₂ ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hmid⟩
      have h2_eq : Λ₂ = Λ_ext :=
        hΛ_ext.2 hΛ₂ hΛ₁ ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
          by rw [add_comm]; exact hmid⟩
      exact hne12 (h1_eq.trans h2_eq.symm)
    -- Case 1: some k₁ ≠ k₀ is also strictly fractional on A vs Case 2: all k ≠ k₀ are 0 a.e. on A
    by_cases hother : ∃ (k₁ : ℕ) (m : ℕ), k₁ ≠ k₀ ∧ 0 < lam (A ∩ band k₁ m)
    · obtain ⟨k₁, m, hk₁_ne, hA'_pos⟩ := hother
      let A' := A ∩ band k₁ m
      have hA'_meas : MeasurableSet A' := hA_meas.inter (hband_meas k₁ m)
      let δ := min (1 / (n + 2 : ℝ)) (1 / (m + 2 : ℝ))
      have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
      have hδ_le : δ ≤ 1 := (min_le_left _ _).trans (by rw [div_le_one (by positivity)]; linarith)
      obtain ⟨h, hh_memLp, hh_bound, hh_out, hh_one, hh_ne⟩ :=
        hpert_spec A' hA'_meas hA'_pos δ hδ_pos hδ_le
      let Δ : ℕ → T → ℝ := fun k ↦ if k = k₀ then h else if k = k₁ then -h else 0
      have hΔ_memLp : ∀ k, MemLp (Δ k) 2 lam := fun k ↦ by
        dsimp [Δ]; split_ifs
        · exact hh_memLp
        · exact hh_memLp.neg
        · exact memLp_const (0 : ℝ)
      have hΔ_one : ∀ k, l2WeakFunctional lam (hΔ_memLp k) oneH = 0 := fun k ↦ by
        rw [l2WeakFunctional_apply]
        by_cases hk0 : k = k₀
        · subst hk0; simp only [Δ, ↓reduceIte]
          rw [← l2WeakFunctional_apply (hg := hh_memLp)]; exact hh_one
        · by_cases hk1 : k = k₁
          · subst hk1; simp only [Δ, hk0, ↓reduceIte, Pi.neg_apply]
            have : (fun t ↦ -h t * (oneH : T → ℝ) t) = fun t ↦ -(h t * (oneH : T → ℝ) t) := by
              ext t; ring
            rw [this, integral_neg, ← l2WeakFunctional_apply (hg := hh_memLp), hh_one, neg_zero]
          · simp [Δ, hk0, hk1]
      have hk₀_ne : l2WeakFunctional lam (hΔ_memLp k₀) ≠ 0 := by
        intro h0; apply hh_ne; refine DFunLike.ext _ _ fun f ↦ ?_
        have hf0 := DFunLike.congr_fun h0 f
        rw [l2WeakFunctional_apply] at hf0 ⊢
        simpa [Δ] using hf0
      have hΔ_bounds_pm : ∀ (sgn : ℝ), |sgn| = 1 → ∀ k, ∀ᵐ t ∂lam,
          0 ≤ g k t + sgn * Δ k t ∧ g k t + sgn * Δ k t ≤ (E k).indicator 1 t := by
        intro sgn hsgn k
        filter_upwards [hg_nonneg k, hg_le_E k] with t h0 h1
        have hsd : |sgn * Δ k t| ≤ δ := by
          rw [abs_mul, hsgn, one_mul]
          dsimp [Δ]; split_ifs
          · exact hh_bound t
          · simp only [Pi.neg_apply, abs_neg]; exact hh_bound t
          · simp [hδ_pos.le]
        by_cases htA' : t ∈ A'
        · obtain ⟨⟨htE₀, hlo₀, hhi₀⟩, ⟨htE₁, hlo₁, hhi₁⟩⟩ := htA'
          by_cases hk0 : k = k₀
          · subst hk0; simp only [htE₀, Set.indicator_of_mem, Pi.one_apply] at h1 ⊢
            have habs := abs_le.mp hsd
            have hδn : δ ≤ 1 / (n + 2 : ℝ) := min_le_left _ _
            constructor <;> linarith
          · by_cases hk1 : k = k₁
            · subst hk1; simp only [htE₁, Set.indicator_of_mem, Pi.one_apply] at h1 ⊢
              have habs := abs_le.mp hsd
              have hδm : δ ≤ 1 / (m + 2 : ℝ) := min_le_right _ _
              constructor <;> linarith
            · have hΔ0 : Δ k t = 0 := by simp [Δ, hk0, hk1]
              rw [hΔ0, mul_zero, add_zero]; exact ⟨h0, h1⟩
        · have hΔ0 : Δ k t = 0 := by
            dsimp [Δ]; split_ifs
            · exact hh_out t htA'
            · simp [hh_out t htA']
            · rfl
          rw [hΔ0, mul_zero, add_zero]; exact ⟨h0, h1⟩
      have hΔ_sum_pm : ∀ (sgn : ℝ), |sgn| = 1 → ∀ s : Finset ℕ, ∀ᵐ t ∂lam,
          ∑ k ∈ s, (g k t + sgn * Δ k t) ≤ 1 := by
        intro sgn hsgn s
        filter_upwards [hg_sum_le s, hg_sum_le (insert k₁ s), hg_sum_le (insert k₀ s)] with
          t hs hs1 hs0
        simp only [Finset.sum_apply, Pi.one_apply] at hs hs1 hs0
        by_cases htA' : t ∈ A'
        · obtain ⟨⟨_, hlo₀, _⟩, ⟨_, hlo₁, _⟩⟩ := htA'
          have habs : -δ ≤ sgn * h t ∧ sgn * h t ≤ δ :=
            abs_le.mp (by rw [abs_mul, hsgn, one_mul]; exact hh_bound t)
          by_cases hk0 : k₀ ∈ s
          · by_cases hk1 : k₁ ∈ s
            · have hsumΔ : ∑ k ∈ s, Δ k t = 0 := by
                have hsub : ({k₀, k₁} : Finset ℕ) ⊆ s := by
                  intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl <;> assumption
                rw [← Finset.sum_sdiff hsub]
                have hzero : ∑ k ∈ s \ {k₀, k₁}, Δ k t = 0 :=
                  Finset.sum_eq_zero fun k hk ↦ by
                    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
                      not_or] at hk
                    simp [Δ, hk.2.1, hk.2.2]
                rw [hzero, zero_add, Finset.sum_pair hk₁_ne.symm]
                simp [Δ, hk₁_ne]
              calc ∑ k ∈ s, (g k t + sgn * Δ k t)
                  = (∑ k ∈ s, g k t) + sgn * ∑ k ∈ s, Δ k t := by
                      rw [Finset.sum_add_distrib, Finset.mul_sum]
                _ ≤ 1 := by rw [hsumΔ, mul_zero, add_zero]; exact hs
            · have hsumΔ : ∑ k ∈ s, Δ k t = h t := by
                rw [← Finset.add_sum_erase s _ hk0]
                have hzero : ∑ k ∈ s.erase k₀, Δ k t = 0 :=
                  Finset.sum_eq_zero fun k hk ↦ by
                    have hne0 : k ≠ k₀ := (Finset.mem_erase.mp hk).1
                    have hne1 : k ≠ k₁ := fun h1 ↦ hk1 (h1 ▸ (Finset.mem_erase.mp hk).2)
                    simp [Δ, hne0, hne1]
                simp [Δ, hzero]
              have hsum_le' : (∑ k ∈ s, g k t) + g k₁ t ≤ 1 := by
                simpa [Finset.sum_insert hk1, add_comm] using hs1
              have hδm : δ ≤ 1 / (m + 2 : ℝ) := min_le_right _ _
              calc ∑ k ∈ s, (g k t + sgn * Δ k t)
                  = (∑ k ∈ s, g k t) + sgn * ∑ k ∈ s, Δ k t := by
                      rw [Finset.sum_add_distrib, Finset.mul_sum]
                _ = (∑ k ∈ s, g k t) + sgn * h t := by rw [hsumΔ]
                _ ≤ 1 := by linarith
          · by_cases hk1 : k₁ ∈ s
            · have hsumΔ : ∑ k ∈ s, Δ k t = -h t := by
                rw [← Finset.add_sum_erase s _ hk1]
                have hzero : ∑ k ∈ s.erase k₁, Δ k t = 0 :=
                  Finset.sum_eq_zero fun k hk ↦ by
                    have hne1 : k ≠ k₁ := (Finset.mem_erase.mp hk).1
                    have hne0 : k ≠ k₀ := fun h0 ↦ hk0 (h0 ▸ (Finset.mem_erase.mp hk).2)
                    simp [Δ, hne0, hne1]
                simp [Δ, hk₁_ne, hzero]
              have hsum_le' : (∑ k ∈ s, g k t) + g k₀ t ≤ 1 := by
                simpa [Finset.sum_insert hk0, add_comm] using hs0
              have hδn : δ ≤ 1 / (n + 2 : ℝ) := min_le_left _ _
              calc ∑ k ∈ s, (g k t + sgn * Δ k t)
                  = (∑ k ∈ s, g k t) + sgn * ∑ k ∈ s, Δ k t := by
                      rw [Finset.sum_add_distrib, Finset.mul_sum]
                _ = (∑ k ∈ s, g k t) - sgn * h t := by rw [hsumΔ]; ring
                _ ≤ 1 := by linarith
            · have hsumΔ : ∑ k ∈ s, Δ k t = 0 :=
                Finset.sum_eq_zero fun k hk ↦ by
                  have hne0 : k ≠ k₀ := fun h0 ↦ hk0 (h0 ▸ hk)
                  have hne1 : k ≠ k₁ := fun h1 ↦ hk1 (h1 ▸ hk)
                  simp [Δ, hne0, hne1]
              calc ∑ k ∈ s, (g k t + sgn * Δ k t)
                  = (∑ k ∈ s, g k t) + sgn * ∑ k ∈ s, Δ k t := by
                      rw [Finset.sum_add_distrib, Finset.mul_sum]
                _ ≤ 1 := by rw [hsumΔ, mul_zero, add_zero]; exact hs
        · have hsumΔ : ∑ k ∈ s, Δ k t = 0 :=
            Finset.sum_eq_zero fun k _ ↦ by
              dsimp [Δ]; split_ifs
              · exact hh_out t htA'
              · simp [hh_out t htA']
              · rfl
          calc ∑ k ∈ s, (g k t + sgn * Δ k t)
              = (∑ k ∈ s, g k t) + sgn * ∑ k ∈ s, Δ k t := by
                  rw [Finset.sum_add_distrib, Finset.mul_sum]
            _ ≤ 1 := by rw [hsumΔ, mul_zero, add_zero]; exact hs
      exact hcontra_of_pert Δ hΔ_memLp hk₀_ne hΔ_one
        (fun k ↦ by filter_upwards [hΔ_bounds_pm 1 (by simp) k] with t ht; simpa using ht)
        (fun k ↦ by
          filter_upwards [hΔ_bounds_pm (-1) (by simp) k] with t ht
          simpa [sub_eq_add_neg] using ht)
        (fun s ↦ by filter_upwards [hΔ_sum_pm 1 (by simp) s] with t ht; simpa using ht)
        (fun s ↦ by
          filter_upwards [hΔ_sum_pm (-1) (by simp) s] with t ht
          simpa [sub_eq_add_neg] using ht)
    · push Not at hother
      have hother_zero : ∀ k : ℕ, k ≠ k₀ → ∀ᵐ t ∂lam, t ∈ A → g k t = 0 := by
        intro k hk_ne
        have hzero : ∀ m : ℕ, lam (A ∩ band k m) = 0 :=
          fun m ↦ nonpos_iff_eq_zero.mp (hother k m hk_ne)
        filter_upwards [hg_nonneg k, hg_le_E k, hg_sum_le {k₀, k},
          ae_all_iff.mpr fun m ↦ compl_mem_ae_iff.mpr (hzero m)] with t h0 h1 hsum hnot htA
        have hsum' : g k₀ t + g k t ≤ 1 := by simpa [Finset.sum_pair hk_ne.symm] using hsum
        have hlt1 : g k t < 1 := by
          have : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
          linarith [htA.2.1]
        by_cases htE : t ∈ E k
        · by_contra hne0
          have hpos1 : 0 < g k t := lt_of_le_of_ne h0 (Ne.symm hne0)
          have hpos2 : 0 < 1 - g k t := sub_pos.mpr hlt1
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min hpos1 hpos2)
          have hm1 : (1 / (m + 2 : ℝ)) ≤ g k t := by
            have : (1 / (m + 2 : ℝ)) ≤ 1 / (m + 1 : ℝ) := by gcongr; linarith
            linarith [lt_of_lt_of_le hm (min_le_left _ _)]
          have hm2 : g k t ≤ 1 - 1 / (m + 2 : ℝ) := by
            have : (1 / (m + 2 : ℝ)) ≤ 1 / (m + 1 : ℝ) := by gcongr; linarith
            linarith [lt_of_lt_of_le hm (min_le_right _ _)]
          exact hnot m ⟨htA, htE, hm1, hm2⟩
        · simp only [htE, Set.indicator_of_notMem, not_false_eq_true] at h1
          exact le_antisymm h1 h0
      let δ := 1 / (n + 2 : ℝ)
      have hδ_pos : 0 < δ := by positivity
      have hδ_le : δ ≤ 1 := by dsimp [δ]; rw [div_le_one (by positivity)]; linarith
      obtain ⟨h, hh_memLp, hh_bound, hh_out, hh_one, hh_ne⟩ :=
        hpert_spec A hA_meas hn_pos δ hδ_pos hδ_le
      let Δ : ℕ → T → ℝ := fun k ↦ if k = k₀ then h else 0
      have hΔ_memLp : ∀ k, MemLp (Δ k) 2 lam := fun k ↦ by
        dsimp [Δ]; split_ifs
        · exact hh_memLp
        · exact memLp_const (0 : ℝ)
      have hΔ_one : ∀ k, l2WeakFunctional lam (hΔ_memLp k) oneH = 0 := fun k ↦ by
        rw [l2WeakFunctional_apply]
        by_cases hk0 : k = k₀
        · subst hk0; simp only [Δ, ↓reduceIte]; rw [← l2WeakFunctional_apply]; exact hh_one
        · simp [Δ, hk0]
      have hk₀_ne : l2WeakFunctional lam (hΔ_memLp k₀) ≠ 0 := by
        intro h0; apply hh_ne; refine DFunLike.ext _ _ fun f ↦ ?_
        have hf0 := DFunLike.congr_fun h0 f
        rw [l2WeakFunctional_apply] at hf0 ⊢
        simpa [Δ] using hf0
      have hΔ_bounds_pm : ∀ (sgn : ℝ), |sgn| = 1 → ∀ k, ∀ᵐ t ∂lam,
          0 ≤ g k t + sgn * Δ k t ∧ g k t + sgn * Δ k t ≤ (E k).indicator 1 t := by
        intro sgn hsgn k
        filter_upwards [hg_nonneg k, hg_le_E k] with t h0 h1
        by_cases hk0 : k = k₀
        · subst hk0
          by_cases htA : t ∈ A
          · obtain ⟨htE, hlo, hhi⟩ := htA
            have habs : -δ ≤ sgn * h t ∧ sgn * h t ≤ δ :=
              abs_le.mp (by rw [abs_mul, hsgn, one_mul]; exact hh_bound t)
            simp only [htE, Set.indicator_of_mem, Pi.one_apply, Δ, ↓reduceIte] at h1 ⊢
            constructor <;> linarith
          · simp only [Δ, ↓reduceIte, hh_out t htA, mul_zero, add_zero]
            exact ⟨h0, h1⟩
        · simp only [Δ, hk0, ↓reduceIte, Pi.zero_apply, mul_zero, add_zero]
          exact ⟨h0, h1⟩
      have hΔ_sum_pm : ∀ (sgn : ℝ), |sgn| = 1 → ∀ s : Finset ℕ, ∀ᵐ t ∂lam,
          ∑ k ∈ s, (g k t + sgn * Δ k t) ≤ 1 := by
        intro sgn hsgn s
        have hall_other : ∀ᵐ t ∂lam, ∀ k ∈ s, k ≠ k₀ → t ∈ A → g k t = 0 := by
          simp_rw [← Finset.mem_coe]
          rw [ae_ball_iff s.countable_toSet]
          intro k _
          by_cases hk0 : k = k₀
          · exact Eventually.of_forall fun _ hne ↦ absurd hk0 hne
          · filter_upwards [hother_zero k hk0] with t ht _ htA; exact ht htA
        filter_upwards [hg_sum_le s, hall_other] with t hs hoth
        simp only [Finset.sum_apply, Pi.one_apply] at hs
        by_cases hk0 : k₀ ∈ s
        · by_cases htA : t ∈ A
          · have hhi : g k₀ t ≤ 1 - 1 / (n + 2 : ℝ) := htA.2.2
            have habs : -δ ≤ sgn * h t ∧ sgn * h t ≤ δ :=
              abs_le.mp (by rw [abs_mul, hsgn, one_mul]; exact hh_bound t)
            rw [← Finset.add_sum_erase s _ hk0]
            have hrest : ∑ k ∈ s.erase k₀, (g k t + sgn * Δ k t) = 0 :=
              Finset.sum_eq_zero fun k hk ↦ by
                have hne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
                have hmem : k ∈ s := (Finset.mem_erase.mp hk).2
                simp [Δ, hne, hoth k hmem hne htA]
            rw [hrest, add_zero]
            simp only [Δ, ↓reduceIte]
            linarith
          · have hsumΔ : ∑ k ∈ s, Δ k t = 0 :=
              Finset.sum_eq_zero fun k _ ↦ by
                dsimp [Δ]; split_ifs
                · exact hh_out t htA
                · rfl
            calc ∑ k ∈ s, (g k t + sgn * Δ k t)
                = (∑ k ∈ s, g k t) + sgn * ∑ k ∈ s, Δ k t := by
                    rw [Finset.sum_add_distrib, Finset.mul_sum]
              _ ≤ 1 := by rw [hsumΔ, mul_zero, add_zero]; exact hs
        · have hsumΔ : ∑ k ∈ s, Δ k t = 0 :=
            Finset.sum_eq_zero fun k hk ↦ by
              have hne : k ≠ k₀ := fun h0 ↦ hk0 (h0 ▸ hk)
              simp [Δ, hne]
          calc ∑ k ∈ s, (g k t + sgn * Δ k t)
              = (∑ k ∈ s, g k t) + sgn * ∑ k ∈ s, Δ k t := by
                  rw [Finset.sum_add_distrib, Finset.mul_sum]
            _ ≤ 1 := by rw [hsumΔ, mul_zero, add_zero]; exact hs
      exact hcontra_of_pert Δ hΔ_memLp hk₀_ne hΔ_one
        (fun k ↦ by filter_upwards [hΔ_bounds_pm 1 (by simp) k] with t ht; simpa using ht)
        (fun k ↦ by
          filter_upwards [hΔ_bounds_pm (-1) (by simp) k] with t ht
          simpa [sub_eq_add_neg] using ht)
        (fun s ↦ by filter_upwards [hΔ_sum_pm 1 (by simp) s] with t ht; simpa using ht)
        (fun s ↦ by
          filter_upwards [hΔ_sum_pm (-1) (by simp) s] with t ht
          simpa [sub_eq_add_neg] using ht)
  -- Construct measurable subsets B₀ k = {t | 1/2 ≤ g k t} and trim null overlaps/overshoots
  let B₀ : ℕ → Set T := fun k ↦ {t : T | (1 / 2 : ℝ) ≤ g k t}
  have hB₀_meas : ∀ k : ℕ, MeasurableSet (B₀ k) := fun k ↦
    measurableSet_le measurable_const (hg_meas k)
  have hB₀_ind : ∀ k : ℕ, (B₀ k).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[lam] g k := by
    intro k
    filter_upwards [hg_zero_one k] with t ht
    rcases ht with h0 | h1
    · have hnot : t ∉ B₀ k := by simp [B₀, h0]
      simp [h0, hnot]
    · have hmem : t ∈ B₀ k := by simp [B₀, h1]; norm_num
      simp [h1, hmem]
  have hB₀_meas_eq : ∀ k : ℕ, lam (B₀ k) = w k := by
    intro k
    have hw_lt_top : w k < ∞ :=
      lt_of_le_of_lt (by simpa using hhall {k}) (measure_lt_top lam _)
    have htoReal : (lam (B₀ k)).toReal = (w k).toReal := by
      calc (lam (B₀ k)).toReal
          = ∫ t, (B₀ k).indicator (fun _ ↦ (1 : ℝ)) t ∂lam := by
              rw [integral_indicator (hB₀_meas k), setIntegral_const, Measure.real, smul_eq_mul,
                mul_one]
        _ = ∫ t, g k t ∂lam := integral_congr_ae (hB₀_ind k)
        _ = ∫ t, g k t * (oneH : T → ℝ) t ∂lam := by
              refine integral_congr_ae ?_
              filter_upwards [honeH_ae] with t ht; simp [ht]
        _ = ∫ t, (g_lp k : T → ℝ) t * (oneH : T → ℝ) t ∂lam :=
              integral_congr_ae ((hg_ae k).mul EventuallyEq.rfl)
        _ = Λ_ext k oneH := (hg_inner k oneH).symm
        _ = (w k).toReal := hΛ_mem.2.1 k
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top lam (B₀ k)) hw_lt_top.ne).mp htoReal
  have hB₀_sub_null : ∀ k : ℕ, lam (B₀ k \ E k) = 0 := by
    intro k
    refine compl_mem_ae_iff.mp ?_
    filter_upwards [hg_zero_one k, hg_le_E k] with t h01 hle hmem
    rcases hmem with ⟨htB, htE⟩
    simp only [htE, Set.indicator_of_notMem, not_false_eq_true] at hle
    rcases h01 with h0 | h1
    · simp [B₀, h0] at htB; norm_num at htB
    · linarith
  have hB₀_disj_null : ∀ j k : ℕ, j ≠ k → lam (B₀ j ∩ B₀ k) = 0 := by
    intro j k hne
    refine compl_mem_ae_iff.mp ?_
    filter_upwards [hg_zero_one j, hg_zero_one k, hg_sum_le {j, k}] with t hj01 hk01 hsum hmem
    rcases hmem with ⟨htj, htk⟩
    have hsum' : g j t + g k t ≤ 1 := by simpa [Finset.sum_pair hne] using hsum
    rcases hj01 with hj0 | hj1
    · simp [B₀, hj0] at htj; norm_num at htj
    · rcases hk01 with hk0 | hk1
      · simp [B₀, hk0] at htk; norm_num at htk
      · linarith
  let B : ℕ → Set T := fun k ↦ (B₀ k ∩ E k) \ (⋃ j ∈ Finset.range k, B₀ j)
  refine ⟨B, fun k ↦ ?_, fun j k hne ↦ ?_, fun k t ht ↦ ht.1.2, fun k ↦ ?_⟩
  · exact ((hB₀_meas k).inter (hE k)).diff
      (Finset.measurableSet_biUnion _ fun j _ ↦ hB₀_meas j)
  · wlog hlt : j < k generalizing j k
    · exact (this k j hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    rw [Set.disjoint_left]
    intro t htj htk
    apply htk.2
    exact Set.mem_biUnion (Finset.mem_range.mpr hlt) htj.1.1
  · have hsub : B k ⊆ B₀ k := fun t ht ↦ ht.1.1
    have hdiff_sub : B₀ k \ B k ⊆ (B₀ k \ E k) ∪ (⋃ j ∈ Finset.range k, B₀ j ∩ B₀ k) := by
      intro t ⟨htB, htnotB⟩
      by_cases htE : t ∈ E k
      · right
        have hmemU : t ∈ ⋃ j ∈ Finset.range k, B₀ j := by
          by_contra hnotU
          exact htnotB ⟨⟨htB, htE⟩, hnotU⟩
        rcases Set.mem_iUnion₂.mp hmemU with ⟨j, hj, htj⟩
        exact Set.mem_iUnion₂.mpr ⟨j, hj, htj, htB⟩
      · exact Or.inl ⟨htB, htE⟩
    have hdiff_null : lam (B₀ k \ B k) = 0 := by
      refine measure_mono_null hdiff_sub (measure_union_null (hB₀_sub_null k) ?_)
      exact measure_iUnion_null fun j ↦
        measure_iUnion_null fun hj ↦ hB₀_disj_null j k (Nat.ne_of_lt (Finset.mem_range.mp hj))
    have hB_meas : MeasurableSet (B k) :=
      ((hB₀_meas k).inter (hE k)).diff
        (Finset.measurableSet_biUnion _ fun j _ ↦ hB₀_meas j)
    rw [← hB₀_meas_eq k, ← measure_inter_add_sdiff (B₀ k) hB_meas,
      Set.inter_eq_right.mpr hsub]
    simp [hdiff_null]

end CountableBollobasVaropoulos

end Papers.arxiv_1304_0375
