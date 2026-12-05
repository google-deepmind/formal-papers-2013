module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monica Patriche, "On the maximal reduction
   of games", arXiv:1303.6991 (v1), https://arxiv.org/abs/1303.6991v1. Original paper copyright (c)
   2013 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.MixedDominance

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.TietzeExtension

/-!
# Mixed-Strategy Dominance Relations and Game Reduction Hierarchy

Formalization of Subsections 4.1 ("Measurable spaces") and 4.2 ("Types of dominance relations and
reductions") of Monica Patriche, *On the maximal reduction of games* (`arXiv:1303.6991v1`,
`2013-03-27`, `main.tex`, lines 820–1115) in Lean with standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Subspace $\sigma$-algebra, Dirac probability measures, finite discrete convex representation,
  Prokhorov compactness, and weak convergence:
  `subspaceMeasurableSet_iff`, `subspaceMeasurableSet_eq_inter_iff`, `dirac_def18_apply`,
  `dirac_def18_apply_of_mem`, `dirac_def18_apply_of_notMem`,
  `theorem5_finite_dirac_representation`, `theorem5_measureReal_finset_eq_sum`,
  `theorem5_measureReal_set_eq_sum`, `theorem6_compactSpace_iff`,
  `theorem6_isCompact_supportedOn_iff`, `WeakConverges`, `weakConverges_def`,
  `weakConverges_iff_forall_boundedContinuous_tendsto`,
  `weakConverges_iff_forall_continuousMap_tendsto`.
- Robson weak upper semicontinuity and mixed dominance relations:
  `lemma5_robson_limsup_integral_le`, `lemma5_robson_limsup_integral_le_of_nonneg`,
  `corollary5_upperSemicontinuous_mixedPayoff`, `definition20_mixedStrictDominatesPure_iff`,
  `theorem7_part1`, `theorem7_part2`, `theorem7_part2_stronglyMeasurable`.
- Mixed game reductions, equilibrium preservation, hierarchy implications, finite equivalence,
  and deleted-extremum mass-shifting lifts:
  `IsMixedPureToAmbReduction`, `IsMixedPureToSubReduction`, `IsMixedAmbToAmbReduction`,
  `IsMixedSubToSubReduction`, `IsMixedGKZReduction`, `IsMixedProdReduction`,
  `IsMixedAmbIteratedReduction`, `IsMixedPureIteratedReduction`,
  `theorem8_part1_subToAmb`, `theorem8_part1_subMixedToAmbMixed`, `theorem8_part2`,
  `theorem8_part3`, `theorem9_finite_sub_iff`, `theorem9_finite_amb_iff`,
  `exists_mixedStrictDominatesOpp_of_maxWitness`, `theorem10_sub_of_deleted_max`,
  `corollary6_amb_of_deleted_max`.

## Source correspondence (`main.tex`, `arXiv:1303.6991v1`, §4.1–4.2)

- **Subsection 4.1 (lines 834–920)**:
  - Subspace $\sigma$-algebra (lines 836–839): `subspaceMeasurableSet_iff`,
    `subspaceMeasurableSet_eq_inter_iff`.
  - Def. 18 (lines 841–853): `dirac_def18_apply`, `dirac_def18_apply_of_mem`,
    `dirac_def18_apply_of_notMem` on `MeasureTheory.diracProba`.
  - Thm. 5 (lines 855–861): `theorem5_finite_dirac_representation`,
    `theorem5_measureReal_finset_eq_sum`, `theorem5_measureReal_set_eq_sum`.
  - Thm. 6 (lines 877–880): `theorem6_compactSpace_iff`, `theorem6_isCompact_supportedOn_iff`.
  - Def. 19 (lines 884–891): `WeakConverges`, `weakConverges_def`, `weakConverges_iff`,
    `weakConverges_iff_forall_continuousMap_tendsto`,
    `weakConverges_iff_forall_boundedContinuous_tendsto`.
  - Lem. 5 & Cor. 5 (lines 893–907): `lemma5_robson_limsup_integral_le`,
    `lemma5_robson_limsup_integral_le_of_nonneg`, `corollary5_upperSemicontinuous_mixedPayoff`.
  - Def. 20 (lines 911–920): `definition20_mixedStrictDominatesPure_iff`. (Repaired Lemma 6, lines
    922–947, is proved in `Papers.arxiv_1303_6991.MixedReductions` alongside Subsection 4.3.)
- **Subsection 4.2 (lines 949–1115)**:
  - Def. 21 (lines 957–977): `GameTheory.MixedStrictDominatesProd`,
    `GameTheory.MixedStrictDominatesOpp`, `GameTheory.MixedStrictDominatesPure`.
  - Thm. 7 (lines 980–995): `theorem7_part1`, `theorem7_part2`,
    `theorem7_part2_stronglyMeasurable`.
  - Def. 22 (lines 1001–1018): `GameTheory.IsGKZReduction` (part i),
    `IsMixedPureToAmbReduction` (part ii), `IsMixedPureToSubReduction` (part iii),
    `IsMixedAmbToAmbReduction` (part iv), `IsMixedSubToSubReduction` (part v), plus
    `IsMixedGKZReduction` and `IsMixedProdReduction`.
  - Thm. 8 (lines 1022–1056): `theorem8_part1_subToAmb`, `theorem8_part1_subMixedToAmbMixed`,
    `theorem8_part2`, `theorem8_part3`.
  - Thm. 9 (lines 1058–1080): `theorem9_finite_sub_iff`, `theorem9_finite_amb_iff`.
  - Thm. 10 & Cor. 6 (lines 1082–1113): `exists_mixedStrictDominatesOpp_of_maxWitness`,
    `theorem10_sub_of_deleted_max`, `corollary6_amb_of_deleted_max`.

## Formalization Notes

- **Typographical / cross-reference**: Cor. 5 (line 904) and Def. 20 (line 916) write
  `$u_i(\mu_i, s_{-i})$` inside the integrand for `$u_i(s_i, s_{-i})$`; Def. 22(iv)–(v)
  (lines 1014, 1018) print `$y \succ_H m$` for `$\mu \succ_H m$`; Thm. 9 proof (line 1068) writes
  `$\succ_{\Delta(H)}$` for `$\succ_H$`.
- **Substantive discrepancy**: Thm. 8(i) (line 1026) falsely claims
  $(G \Rightarrow H) \implies (G \rightarrow H)$; refuted on a $2 \times 2$ coordination game in
  `Papers.arxiv_1303_6991.ErrataCounterexamples`. Moreover, in Thm. 8(iii) (line 1036), the
  first step $(\Delta(G) \rightarrow \Delta(H)) \implies (\Delta(G) \hookrightarrow \Delta(H))$
  requires nonempty subgame strategy sets $(H_j)_{j \in I}$.
-/

public section

namespace Papers.arxiv_1303_6991

open GameTheory MeasureTheory Filter Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

/-! ### 1. Measurable spaces, Dirac measures, finite representation, and weak topology -/

section MeasurableAndWeakTopology

/-- Measurable sets of the subspace $\sigma$-algebra on `H ⊆ G` are precisely intersections of
ambient measurable sets with `H`. -/
theorem subspaceMeasurableSet_iff {G : Type*} [MeasurableSpace G] {H : Set G} {s : Set H} :
    MeasurableSet s ↔ ∃ A : Set G, MeasurableSet A ∧ Subtype.val '' s = H ∩ A := by
  rw [MeasurableSpace.measurableSet_comap]
  refine ⟨fun ⟨A, hA, hAs⟩ ↦ ⟨A, hA, ?_⟩, fun ⟨A, hA, hAs⟩ ↦ ⟨A, hA, ?_⟩⟩
  · ext x
    simp only [Set.mem_image, Set.mem_inter_iff, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨hxH, hx⟩ ↦ ⟨hxH, by rwa [← hAs] at hx⟩,
      fun ⟨hxH, hxA⟩ ↦ ⟨hxH, by rwa [← hAs]⟩⟩
  · ext ⟨x, hx⟩
    have hmem : x ∈ Subtype.val '' s ↔ x ∈ H ∩ A := by rw [hAs]
    simpa [hx] using hmem.symm

/-- When `H` itself is measurable in `G`, the measurable subsets of `G` contained in `H` are
precisely the sets of the form `H ∩ A` for measurable `A ⊆ G`. -/
theorem subspaceMeasurableSet_eq_inter_iff {G : Type*} [MeasurableSpace G] {H : Set G}
    (hH : MeasurableSet H) {B : Set G} (hBH : B ⊆ H) :
    MeasurableSet B ↔ ∃ A : Set G, MeasurableSet A ∧ B = H ∩ A :=
  ⟨fun hB ↦ ⟨B, hB, (Set.inter_eq_right.mpr hBH).symm⟩,
    fun ⟨_, hA, hEq⟩ ↦ hEq ▸ hH.inter hA⟩

/-- Evaluation of the Dirac probability measure `diracProba x` on a measurable set `H` returns `1`
if `x ∈ H` and `0` otherwise. -/
theorem dirac_def18_apply {G : Type*} [MeasurableSpace G] (x : G) {H : Set G}
    (hH : MeasurableSet H) [Decidable (x ∈ H)] :
    (diracProba x : Measure G) H = if x ∈ H then 1 else 0 := by
  rw [ProbabilityMeasure.toMeasure_diracProba, Measure.dirac_apply' _ hH]
  split_ifs with hx <;> simp [hx]

/-- The Dirac probability measure `diracProba x` assigns mass `1` to every set containing `x`. -/
theorem dirac_def18_apply_of_mem {G : Type*} [MeasurableSpace G] {x : G} {H : Set G}
    (hx : x ∈ H) : (diracProba x : Measure G) H = 1 := by
  rw [ProbabilityMeasure.toMeasure_diracProba, Measure.dirac_apply_of_mem hx]

/-- The Dirac probability measure `diracProba x` assigns mass `0` to every set not containing `x`
when singletons are measurable. -/
theorem dirac_def18_apply_of_notMem {G : Type*} [MeasurableSpace G] [MeasurableSingletonClass G]
    {x : G} {H : Set G} (hx : x ∉ H) : (diracProba x : Measure G) H = 0 := by
  rw [ProbabilityMeasure.toMeasure_diracProba, Measure.dirac_apply x H, Set.indicator_of_notMem hx]

/-- On a finite discrete measurable space `X`, every probability measure `μ` admits a unique
convex representation `μ = ∑ x, c x • Measure.dirac x` with `0 ≤ c x` and `∑ x, c x = 1`. -/
theorem theorem5_finite_dirac_representation {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (μ : ProbabilityMeasure X) :
    ∃! c : X → ℝ, (∀ x, 0 ≤ c x) ∧ (∑ x : X, c x = 1) ∧
      (μ : Measure X) = ∑ x : X, ENNReal.ofReal (c x) • Measure.dirac x :=
  ProbabilityMeasure.unique_sum_dirac_of_fintype μ

/-- Real measure of a finite subset `E` under a finite discrete Dirac convex representation. -/
theorem theorem5_measureReal_finset_eq_sum {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (μ : ProbabilityMeasure X) {c : X → ℝ} (hc0 : ∀ x, 0 ≤ c x)
    (hμ : (μ : Measure X) = ∑ x : X, ENNReal.ofReal (c x) • Measure.dirac x) (E : Finset X) :
    (μ : Measure X).real (E : Set X) = ∑ x ∈ E, c x :=
  ProbabilityMeasure.measureReal_finset_eq_sum_of_fintype μ hc0 hμ E

/-- Real measure of an arbitrary subset `E` under a finite discrete Dirac convex representation. -/
theorem theorem5_measureReal_set_eq_sum {X : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (μ : ProbabilityMeasure X) {c : X → ℝ} (hc0 : ∀ x, 0 ≤ c x)
    (hμ : (μ : Measure X) = ∑ x : X, ENNReal.ofReal (c x) • Measure.dirac x) (E : Set X)
    [DecidablePred (· ∈ E)] :
    (μ : Measure X).real E = ∑ x ∈ Finset.univ.filter (· ∈ E), c x :=
  ProbabilityMeasure.measureReal_set_eq_sum_of_fintype μ hc0 hμ E

/-- A subset `G` of a Borel metric space `X` is compact if and only if `ProbabilityMeasure G` is
compact in the weak topology. -/
theorem theorem6_compactSpace_iff {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {G : Set X} : IsCompact G ↔ CompactSpace (ProbabilityMeasure G) :=
  isCompact_iff_compactSpace.trans compactSpace_iff_compactSpace_probabilityMeasure

/-- A subset `G` of a Borel metric space `X` is compact if and only if
`ProbabilityMeasure.SupportedOn G` is compact in the weak topology on `ProbabilityMeasure X`. -/
theorem theorem6_isCompact_supportedOn_iff {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {G : Set X} :
    IsCompact G ↔ IsCompact (ProbabilityMeasure.SupportedOn G) := by
  refine ⟨fun hG ↦ ?_, fun hK ↦ ?_⟩
  · have : CompactSpace G := isCompact_iff_compactSpace.mp hG
    have : CompactSpace (ProbabilityMeasure G) :=
      compactSpace_iff_compactSpace_probabilityMeasure.mp this
    have hG_meas : MeasurableSet G := hG.isClosed.measurableSet
    let e := ProbabilityMeasure.supportedOnEquiv G hG_meas
    have he_cont : Continuous (fun ν : ProbabilityMeasure G ↦ (e ν).1) := by
      rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
      intro f
      let fG : G →ᵇ ℝ := f.compContinuous ⟨Subtype.val, continuous_subtype_val⟩
      have heq : (fun ν : ProbabilityMeasure G ↦ ∫ x, f x ∂((e ν).1 : Measure X)) =
          fun ν : ProbabilityMeasure G ↦ ∫ z : G, fG z ∂(ν : Measure G) := funext fun ν ↦
        (ProbabilityMeasure.integral_subtype_eq hG_meas ν f).symm
      rw [heq]
      exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction fG
    have himg : Set.range (fun ν : ProbabilityMeasure G ↦ (e ν).1) =
        ProbabilityMeasure.SupportedOn G := by
      ext μ; refine ⟨fun ⟨ν, hν⟩ ↦ hν ▸ (e ν).2, fun hμ ↦ ⟨e.symm ⟨μ, hμ⟩, by simp [e]⟩⟩
    exact himg ▸ isCompact_range he_cont
  · have hK_closed : IsClosed (ProbabilityMeasure.SupportedOn G) := hK.isClosed
    have hG_closed : IsClosed G := by
      have hpre : (diracProba : X → ProbabilityMeasure X) ⁻¹'
          ProbabilityMeasure.SupportedOn G = G := by
        ext x; simp only [Set.mem_preimage, ProbabilityMeasure.diracProba_mem_supportedOn_iff']
      exact hpre ▸ hK_closed.preimage continuous_diracProba
    have hG_meas : MeasurableSet G := hG_closed.measurableSet
    let e := ProbabilityMeasure.supportedOnEquiv G hG_meas
    have he_symm_cont : Continuous (fun μ : ProbabilityMeasure.SupportedOn G ↦ e.symm μ) := by
      rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
      intro f
      obtain ⟨g, -, hg_eq⟩ := f.exists_norm_eq_domRestrict_eq_of_closed hG_closed
      have heq : (fun μ : ProbabilityMeasure.SupportedOn G ↦
            ∫ x : G, f x ∂(e.symm μ : Measure G)) =
          fun μ : ProbabilityMeasure.SupportedOn G ↦ ∫ x : X, g x ∂(μ.1 : Measure X) := by
        ext μ
        have hfg : (fun x : G ↦ f x) = fun x : G ↦ g x.1 := funext fun x ↦ by
          have hx := congrArg (fun h : G →ᵇ ℝ ↦ h x) hg_eq
          exact hx.symm
        simp_rw [hfg]
        exact ProbabilityMeasure.integral_supportedOnEquiv_symm_eq hG_meas μ g
      rw [heq]
      exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).comp
        continuous_subtype_val
    have _ : CompactSpace (ProbabilityMeasure.SupportedOn G) := isCompact_iff_compactSpace.mp hK
    have hrange : Set.range (fun μ : ProbabilityMeasure.SupportedOn G ↦ e.symm μ) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun ν ↦ ⟨e ν, by simp [e]⟩
    have hcompP : CompactSpace (ProbabilityMeasure G) := isCompact_univ_iff.mp
      (hrange ▸ isCompact_range he_symm_cont)
    exact isCompact_iff_compactSpace.mpr
      (compactSpace_iff_compactSpace_probabilityMeasure.mpr hcompP)

/-- Weak convergence `μₙ →^w μ` of sequences in `ProbabilityMeasure G`. -/
@[expose]
def WeakConverges {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
    (μs : ℕ → ProbabilityMeasure G) (μ : ProbabilityMeasure G) : Prop :=
  Tendsto μs atTop (𝓝 μ)

/-- Definitional equality for `WeakConverges`. -/
theorem weakConverges_def {G : Type*} [TopologicalSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace G] (μs : ℕ → ProbabilityMeasure G) (μ : ProbabilityMeasure G) :
    WeakConverges μs μ = Tendsto μs atTop (𝓝 μ) := rfl

/-- Logical characterization of `WeakConverges`. -/
@[simp, grind =]
theorem weakConverges_iff {G : Type*} [TopologicalSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace G] {μs : ℕ → ProbabilityMeasure G} {μ : ProbabilityMeasure G} :
    WeakConverges μs μ ↔ Tendsto μs atTop (𝓝 μ) := Iff.rfl

/-- Characterization of weak convergence on any topological measurable space via bounded continuous
test functions. -/
theorem weakConverges_iff_forall_boundedContinuous_tendsto {G : Type*} [TopologicalSpace G]
    [MeasurableSpace G] [OpensMeasurableSpace G] {μs : ℕ → ProbabilityMeasure G}
    {μ : ProbabilityMeasure G} : WeakConverges μs μ ↔ ∀ f : G →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ x, f x ∂(μs n : Measure G)) atTop (𝓝 (∫ x, f x ∂(μ : Measure G))) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto

/-- Characterization of weak convergence on a compact space via all continuous real-valued
functions `C(G, ℝ)`. -/
theorem weakConverges_iff_forall_continuousMap_tendsto {G : Type*} [TopologicalSpace G]
    [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] {μs : ℕ → ProbabilityMeasure G}
    {μ : ProbabilityMeasure G} : WeakConverges μs μ ↔ ∀ f : C(G, ℝ),
      Tendsto (fun n ↦ ∫ x, f x ∂(μs n : Measure G)) atTop (𝓝 (∫ x, f x ∂(μ : Measure G))) :=
  Iff.trans weakConverges_iff_forall_boundedContinuous_tendsto
    (ContinuousMap.equivBoundedOfCompact ..).symm.forall_congr_left

/-- Robson weak upper semicontinuity: if `u : G → ℝ` is upper semicontinuous and bounded below on a
compact Borel metric space `G`, then `ν ↦ ∫ u dν` is weakly upper semicontinuous and
`limsupₙ ∫ u dμₙ ≤ ∫ u dμ` whenever `μₙ →^w μ`. -/
theorem lemma5_robson_limsup_integral_le {G : Type*} [MetricSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {u : G → ℝ} (husc : UpperSemicontinuous u)
    (hbelow : BddBelow (Set.range u)) {μs : ℕ → ProbabilityMeasure G} {μ : ProbabilityMeasure G}
    (hμ : WeakConverges μs μ) :
    UpperSemicontinuous (fun ν : ProbabilityMeasure G ↦ ∫ x, u x ∂(ν : Measure G)) ∧
      atTop.limsup (fun n ↦ ∫ x, u x ∂(μs n : Measure G)) ≤ ∫ x, u x ∂(μ : Measure G) :=
  ⟨husc.upperSemicontinuous_integral_probabilityMeasure hbelow,
    husc.limsup_integral_le_of_tendsto hbelow hμ⟩

/-- Nonnegative specialization of Robson weak upper semicontinuity on a compact Borel metric space
`G`. -/
theorem lemma5_robson_limsup_integral_le_of_nonneg {G : Type*} [MetricSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {u : G → ℝ} (husc : UpperSemicontinuous u)
    (h0 : ∀ x, 0 ≤ u x) {μs : ℕ → ProbabilityMeasure G} {μ : ProbabilityMeasure G}
    (hμ : WeakConverges μs μ) :
    UpperSemicontinuous (fun ν : ProbabilityMeasure G ↦ ∫ x, u x ∂(ν : Measure G)) ∧
      atTop.limsup (fun n ↦ ∫ x, u x ∂(μs n : Measure G)) ≤ ∫ x, u x ∂(μ : Measure G) :=
  ⟨husc.upperSemicontinuous_integral_probabilityMeasure_of_nonneg h0,
    husc.limsup_integral_le_of_tendsto_of_nonneg h0 hμ⟩

/-- On a compact Borel metric strategy set `G i`, if `z ↦ u i (update s i z)` is upper
semicontinuous and bounded below on `G i`, then `q ↦ mixedPayoffAgainst u i (e q) s` is weakly
upper semicontinuous on `ProbabilityMeasure ↥(G i)`. -/
theorem corollary5_upperSemicontinuous_mixedPayoff {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    [∀ j, MeasurableSpace (X j)] {i : ι} [MetricSpace (X i)] [BorelSpace (X i)]
    {G : ∀ j, Set (X j)} {u : ι → (∀ j, X j) → ℝ} (hGi : IsCompact (G i)) (s : ∀ j, X j)
    (husc : UpperSemicontinuousOn (fun z ↦ u i (Function.update s i z)) (G i))
    (hbelow : BddBelow ((fun z ↦ u i (Function.update s i z)) '' G i)) :
    UpperSemicontinuous fun q : ProbabilityMeasure ↥(G i) ↦
      mixedPayoffAgainst u i
        (ProbabilityMeasure.supportedOnEquiv (G i) hGi.isClosed.measurableSet q).1 s := by
  have _ : CompactSpace ↥(G i) := isCompact_iff_compactSpace.mp hGi
  have hGi_meas : MeasurableSet (G i) := hGi.isClosed.measurableSet
  have hfun : (fun q : ProbabilityMeasure ↥(G i) ↦ mixedPayoffAgainst u i
        (ProbabilityMeasure.supportedOnEquiv (G i) hGi_meas q).1 s) =
      fun q : ProbabilityMeasure ↥(G i) ↦
        ∫ z : ↥(G i), u i (Function.update s i z.1) ∂(q : Measure ↥(G i)) := by
    ext q
    rw [mixedPayoffAgainst_apply]
    exact (ProbabilityMeasure.integral_subtype_eq hGi_meas q _).symm
  rw [hfun]
  refine UpperSemicontinuous.upperSemicontinuous_integral_probabilityMeasure
    (upperSemicontinuousOn_iff_restrict.mpr husc) ?_
  simpa only [Set.image_eq_range] using hbelow

end MeasurableAndWeakTopology

/-! ### 2. Mixed dominance relations, reduction hierarchy, finite equivalence, and extremum lift -/

section MixedReductionHierarchy

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ j, MeasurableSpace (X j)]

/-- Expected-payoff characterization of mixed strict dominance over a pure strategy
`MixedStrictDominatesPure H u i μ x` (`μ ≻_H x`). -/
theorem definition20_mixedStrictDominatesPure_iff {i : ι}
    {H : ∀ j, Set (X j)} {u : ι → (∀ j, X j) → ℝ} {μ : ProbabilityMeasure (X i)} {x : X i} :
    MixedStrictDominatesPure H u i μ x ↔
      (∀ j, j ≠ i → (H j).Nonempty) ∧ ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
        u i (Function.update s i x) < mixedPayoffAgainst u i μ s :=
  mixedStrictDominatesPure_iff

/-- Product-measure mixed strict dominance $\mu \succ_{\Delta(H)} m$ implies pure-opponent mixed
strict dominance $\mu \succ_H m$ when $u_i$ is strongly measurable and opponent strategy sets
$H_j$ are measurable, proved by evaluating against product Dirac profiles $\prod_{j \ne i}
\delta_{s_j}$. -/
theorem theorem7_part1 [Fintype ι] {H : ∀ j, Set (X j)}
    {u : ι → (∀ j, X j) → ℝ} {i : ι} {μ m : ProbabilityMeasure (X i)}
    (hu : StronglyMeasurable (u i)) (hH : ∀ j, MeasurableSet (H j))
    (h : MixedStrictDominatesProd H u i μ m) :
    MixedStrictDominatesOpp H u i μ m :=
  h.mixedStrictDominatesOpp_of_measurable hu fun j _ ↦ hH j

/-- Mixed strict dominance of $\mu$ over pure strategy $x$ is equivalent to mixed strict dominance
of $\mu$ over the Dirac measure `diracProba x` whenever unilateral payoff sections against
$H_{-i}$ are strongly measurable. -/
theorem theorem7_part2_stronglyMeasurable {H : ∀ j, Set (X j)} {u : ι → (∀ j, X j) → ℝ} {i : ι}
    {μ : ProbabilityMeasure (X i)} {x : X i}
    (hf : ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
      StronglyMeasurable fun z : X i ↦ u i (Function.update s i z)) :
    MixedStrictDominatesPure H u i μ x ↔ MixedStrictDominatesOpp H u i μ (diracProba x) := by
  rw [mixedStrictDominatesPure_iff, mixedStrictDominatesOpp_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun s hs ↦ ?_
  rw [mixedPayoffAgainst_apply u i (diracProba x) s,
    ProbabilityMeasure.integral_diracProba' (fun z ↦ u i (Function.update s i z)) x (hf s hs)]

/-- Mixed strict dominance of $\mu$ over pure strategy $x$ is equivalent to mixed strict dominance
of $\mu$ over `diracProba x` when singletons in $X_i$ are measurable. -/
theorem theorem7_part2 {H : ∀ j, Set (X j)} {u : ι → (∀ j, X j) → ℝ} {i : ι}
    [MeasurableSingletonClass (X i)] {μ : ProbabilityMeasure (X i)} {x : X i} :
    MixedStrictDominatesPure H u i μ x ↔ MixedStrictDominatesOpp H u i μ (diracProba x) := by
  rw [mixedStrictDominatesPure_iff, mixedStrictDominatesOpp_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun s _ ↦ ?_
  rw [mixedPayoffAgainst_apply u i (diracProba x) s,
    ProbabilityMeasure.integral_diracProba (fun z ↦ u i (Function.update s i z)) x]

private lemma stronglyMeasurable_update_section {u : ι → (∀ j, X j) → ℝ} {i : ι}
    (hu : StronglyMeasurable (u i)) (s : ∀ j, X j) :
    StronglyMeasurable fun z : X i ↦ u i (Function.update s i z) := by
  refine hu.comp_measurable (measurable_pi_iff.mpr fun j ↦ ?_)
  by_cases hji : j = i
  · subst hji; simpa only [Function.update_self] using measurable_id'
  · simpa only [Function.update_of_ne hji] using measurable_const

/-- Pure-to-ambient-mixed reduction ($G \mapsto H$): $H_i \subseteq G_i$ for all $i$, and every
deleted pure strategy $x \in G_i \setminus H_i$ is strictly dominated relative to $H_{-i}$ by some
$\mu \in \Delta(G_i)$. -/
@[expose]
def IsMixedPureToAmbReduction (u : ι → (∀ j, X j) → ℝ) (G H : ∀ i, Set (X i)) : Prop :=
  (∀ i, H i ⊆ G i) ∧ ∀ i, ∀ x ∈ G i, x ∉ H i →
    ∃ μ ∈ ProbabilityMeasure.SupportedOn (G i), MixedStrictDominatesPure H u i μ x

/-- Definitional equality for `IsMixedPureToAmbReduction`. -/
theorem isMixedPureToAmbReduction_def (u : ι → (∀ j, X j) → ℝ) (G H : ∀ i, Set (X i)) :
    IsMixedPureToAmbReduction u G H = ((∀ i, H i ⊆ G i) ∧ ∀ i, ∀ x ∈ G i, x ∉ H i →
      ∃ μ ∈ ProbabilityMeasure.SupportedOn (G i), MixedStrictDominatesPure H u i μ x) := rfl

/-- Logical characterization of `IsMixedPureToAmbReduction`. -/
@[simp, grind =]
theorem isMixedPureToAmbReduction_iff {u : ι → (∀ j, X j) → ℝ} {G H : ∀ i, Set (X i)} :
    IsMixedPureToAmbReduction u G H ↔ (∀ i, H i ⊆ G i) ∧ ∀ i, ∀ x ∈ G i, x ∉ H i →
      ∃ μ ∈ ProbabilityMeasure.SupportedOn (G i), MixedStrictDominatesPure H u i μ x := Iff.rfl

/-- Reflexivity of `IsMixedPureToAmbReduction`. -/
theorem IsMixedPureToAmbReduction.refl (u : ι → (∀ j, X j) → ℝ) (G : ∀ i, Set (X i)) :
    IsMixedPureToAmbReduction u G G :=
  ⟨fun _ ↦ Subset.rfl, fun _ _ hx hnx ↦ (hnx hx).elim⟩

/-- Coordinatewise inclusion extracted from `IsMixedPureToAmbReduction`. -/
theorem IsMixedPureToAmbReduction.subset {u : ι → (∀ j, X j) → ℝ} {G H : ∀ i, Set (X i)}
    (h : IsMixedPureToAmbReduction u G H) (i : ι) : H i ⊆ G i := h.1 i

/-- Pure-to-subgame-mixed reduction ($G \rightrightarrows H$): $H_i \subseteq G_i$ for all $i$, and
every deleted pure strategy $x \in G_i \setminus H_i$ is strictly dominated relative to $H_{-i}$ by
some $\mu \in \Delta(H_i)$. -/
@[expose]
def IsMixedPureToSubReduction (u : ι → (∀ j, X j) → ℝ) (G H : ∀ i, Set (X i)) : Prop :=
  (∀ i, H i ⊆ G i) ∧ ∀ i, ∀ x ∈ G i, x ∉ H i →
    ∃ μ ∈ ProbabilityMeasure.SupportedOn (H i), MixedStrictDominatesPure H u i μ x

/-- Definitional equality for `IsMixedPureToSubReduction`. -/
theorem isMixedPureToSubReduction_def (u : ι → (∀ j, X j) → ℝ) (G H : ∀ i, Set (X i)) :
    IsMixedPureToSubReduction u G H = ((∀ i, H i ⊆ G i) ∧ ∀ i, ∀ x ∈ G i, x ∉ H i →
      ∃ μ ∈ ProbabilityMeasure.SupportedOn (H i), MixedStrictDominatesPure H u i μ x) := rfl

/-- Logical characterization of `IsMixedPureToSubReduction`. -/
@[simp, grind =]
theorem isMixedPureToSubReduction_iff {u : ι → (∀ j, X j) → ℝ} {G H : ∀ i, Set (X i)} :
    IsMixedPureToSubReduction u G H ↔ (∀ i, H i ⊆ G i) ∧ ∀ i, ∀ x ∈ G i, x ∉ H i →
      ∃ μ ∈ ProbabilityMeasure.SupportedOn (H i), MixedStrictDominatesPure H u i μ x := Iff.rfl

/-- Reflexivity of `IsMixedPureToSubReduction`. -/
theorem IsMixedPureToSubReduction.refl (u : ι → (∀ j, X j) → ℝ) (G : ∀ i, Set (X i)) :
    IsMixedPureToSubReduction u G G :=
  ⟨fun _ ↦ Subset.rfl, fun _ _ hx hnx ↦ (hnx hx).elim⟩

/-- Coordinatewise inclusion extracted from `IsMixedPureToSubReduction`. -/
theorem IsMixedPureToSubReduction.subset {u : ι → (∀ j, X j) → ℝ} {G H : ∀ i, Set (X i)}
    (h : IsMixedPureToSubReduction u G H) (i : ι) : H i ⊆ G i := h.1 i

/-- Ambient mixed-to-mixed reduction ($\Delta(G) \hookrightarrow \Delta(H)$): $H_i \subseteq G_i$
for all $i$, and every mixed strategy $m \in \Delta(G_i) \setminus \Delta(H_i)$ is strictly
dominated relative to $H_{-i}$ by some $\mu \in \Delta(G_i)$. -/
@[expose]
def IsMixedAmbToAmbReduction (u : ι → (∀ j, X j) → ℝ) (G H : ∀ i, Set (X i)) : Prop :=
  (∀ i, H i ⊆ G i) ∧ ∀ i, ∀ m ∈ ProbabilityMeasure.SupportedOn (G i),
    m ∉ ProbabilityMeasure.SupportedOn (H i) →
      ∃ μ ∈ ProbabilityMeasure.SupportedOn (G i), MixedStrictDominatesOpp H u i μ m

/-- Definitional equality for `IsMixedAmbToAmbReduction`. -/
theorem isMixedAmbToAmbReduction_def (u : ι → (∀ j, X j) → ℝ) (G H : ∀ i, Set (X i)) :
    IsMixedAmbToAmbReduction u G H = ((∀ i, H i ⊆ G i) ∧ ∀ i,
      ∀ m ∈ ProbabilityMeasure.SupportedOn (G i), m ∉ ProbabilityMeasure.SupportedOn (H i) →
        ∃ μ ∈ ProbabilityMeasure.SupportedOn (G i), MixedStrictDominatesOpp H u i μ m) := rfl

/-- Logical characterization of `IsMixedAmbToAmbReduction`. -/
@[simp, grind =]
theorem isMixedAmbToAmbReduction_iff {u : ι → (∀ j, X j) → ℝ} {G H : ∀ i, Set (X i)} :
    IsMixedAmbToAmbReduction u G H ↔ (∀ i, H i ⊆ G i) ∧ ∀ i,
      ∀ m ∈ ProbabilityMeasure.SupportedOn (G i), m ∉ ProbabilityMeasure.SupportedOn (H i) →
        ∃ μ ∈ ProbabilityMeasure.SupportedOn (G i), MixedStrictDominatesOpp H u i μ m := Iff.rfl

/-- Reflexivity of `IsMixedAmbToAmbReduction`. -/
theorem IsMixedAmbToAmbReduction.refl (u : ι → (∀ j, X j) → ℝ) (G : ∀ i, Set (X i)) :
    IsMixedAmbToAmbReduction u G G :=
  ⟨fun _ ↦ Subset.rfl, fun _ _ hm hnm ↦ (hnm hm).elim⟩

/-- Coordinatewise inclusion extracted from `IsMixedAmbToAmbReduction`. -/
theorem IsMixedAmbToAmbReduction.subset {u : ι → (∀ j, X j) → ℝ} {G H : ∀ i, Set (X i)}
    (h : IsMixedAmbToAmbReduction u G H) (i : ι) : H i ⊆ G i := h.1 i

/-- Subgame mixed-to-mixed reduction ($\Delta(G) \Rrightarrow \Delta(H)$): $H_i \subseteq G_i$ for
all $i$, and every mixed strategy $m \in \Delta(G_i) \setminus \Delta(H_i)$ is strictly dominated
relative to $H_{-i}$ by some $\mu \in \Delta(H_i)$. -/
@[expose]
def IsMixedSubToSubReduction (u : ι → (∀ j, X j) → ℝ) (G H : ∀ i, Set (X i)) : Prop :=
  (∀ i, H i ⊆ G i) ∧ ∀ i, ∀ m ∈ ProbabilityMeasure.SupportedOn (G i),
    m ∉ ProbabilityMeasure.SupportedOn (H i) →
      ∃ μ ∈ ProbabilityMeasure.SupportedOn (H i), MixedStrictDominatesOpp H u i μ m

/-- Definitional equality for `IsMixedSubToSubReduction`. -/
theorem isMixedSubToSubReduction_def (u : ι → (∀ j, X j) → ℝ) (G H : ∀ i, Set (X i)) :
    IsMixedSubToSubReduction u G H = ((∀ i, H i ⊆ G i) ∧ ∀ i,
      ∀ m ∈ ProbabilityMeasure.SupportedOn (G i), m ∉ ProbabilityMeasure.SupportedOn (H i) →
        ∃ μ ∈ ProbabilityMeasure.SupportedOn (H i), MixedStrictDominatesOpp H u i μ m) := rfl

/-- Logical characterization of `IsMixedSubToSubReduction`. -/
@[simp, grind =]
theorem isMixedSubToSubReduction_iff {u : ι → (∀ j, X j) → ℝ} {G H : ∀ i, Set (X i)} :
    IsMixedSubToSubReduction u G H ↔ (∀ i, H i ⊆ G i) ∧ ∀ i,
      ∀ m ∈ ProbabilityMeasure.SupportedOn (G i), m ∉ ProbabilityMeasure.SupportedOn (H i) →
        ∃ μ ∈ ProbabilityMeasure.SupportedOn (H i), MixedStrictDominatesOpp H u i μ m := Iff.rfl

/-- Reflexivity of `IsMixedSubToSubReduction`. -/
theorem IsMixedSubToSubReduction.refl (u : ι → (∀ j, X j) → ℝ) (G : ∀ i, Set (X i)) :
    IsMixedSubToSubReduction u G G :=
  ⟨fun _ ↦ Subset.rfl, fun _ _ hm hnm ↦ (hnm hm).elim⟩

/-- Coordinatewise inclusion extracted from `IsMixedSubToSubReduction`. -/
theorem IsMixedSubToSubReduction.subset {u : ι → (∀ j, X j) → ℝ} {G H : ∀ i, Set (X i)}
    (h : IsMixedSubToSubReduction u G H) (i : ι) : H i ⊆ G i := h.1 i

/-- Mixed Gilboa–Kalai–Zemel reduction ($\Delta(G) \Rightarrow \Delta(H)$): every mixed strategy in
$\Delta(G_i) \setminus \Delta(H_i)$ is strictly dominated against independent product mixed
profiles in $\Delta(H_{-i})$ by some $\mu \in \Delta(H_i)$. -/
@[expose]
def IsMixedGKZReduction [Fintype ι] (u : ι → (∀ j, X j) → ℝ) (G H : ∀ i, Set (X i)) : Prop :=
  (∀ i, H i ⊆ G i) ∧ ∀ i, ∀ m ∈ ProbabilityMeasure.SupportedOn (G i),
    m ∉ ProbabilityMeasure.SupportedOn (H i) →
      ∃ μ ∈ ProbabilityMeasure.SupportedOn (H i), MixedStrictDominatesProd H u i μ m

/-- Definitional equality for `IsMixedGKZReduction`. -/
theorem isMixedGKZReduction_def [Fintype ι] (u : ι → (∀ j, X j) → ℝ) (G H : ∀ i, Set (X i)) :
    IsMixedGKZReduction u G H = ((∀ i, H i ⊆ G i) ∧ ∀ i,
      ∀ m ∈ ProbabilityMeasure.SupportedOn (G i), m ∉ ProbabilityMeasure.SupportedOn (H i) →
        ∃ μ ∈ ProbabilityMeasure.SupportedOn (H i), MixedStrictDominatesProd H u i μ m) := rfl

/-- Logical characterization of `IsMixedGKZReduction`. -/
@[simp, grind =]
theorem isMixedGKZReduction_iff [Fintype ι] {u : ι → (∀ j, X j) → ℝ} {G H : ∀ i, Set (X i)} :
    IsMixedGKZReduction u G H ↔ (∀ i, H i ⊆ G i) ∧ ∀ i,
      ∀ m ∈ ProbabilityMeasure.SupportedOn (G i), m ∉ ProbabilityMeasure.SupportedOn (H i) →
        ∃ μ ∈ ProbabilityMeasure.SupportedOn (H i), MixedStrictDominatesProd H u i μ m := Iff.rfl

/-- Reflexivity of `IsMixedGKZReduction`. -/
theorem IsMixedGKZReduction.refl [Fintype ι] (u : ι → (∀ j, X j) → ℝ) (G : ∀ i, Set (X i)) :
    IsMixedGKZReduction u G G :=
  ⟨fun _ ↦ Subset.rfl, fun _ _ hm hnm ↦ (hnm hm).elim⟩

/-- Coordinatewise inclusion extracted from `IsMixedGKZReduction`. -/
theorem IsMixedGKZReduction.subset [Fintype ι] {u : ι → (∀ j, X j) → ℝ} {G H : ∀ i, Set (X i)}
    (h : IsMixedGKZReduction u G H) (i : ι) : H i ⊆ G i := h.1 i

/-- One-step mixed-extension reduction ($\Delta(G) \to \Delta(H)$): every mixed strategy in
$\Delta(G_i) \setminus \Delta(H_i)$ is strictly dominated against independent product mixed
profiles in $\Delta(G_{-i})$ by some $\mu \in \Delta(G_i)$. -/
@[expose]
def IsMixedProdReduction [Fintype ι] (u : ι → (∀ j, X j) → ℝ) (G H : ∀ i, Set (X i)) : Prop :=
  (∀ i, H i ⊆ G i) ∧ ∀ i, ∀ m ∈ ProbabilityMeasure.SupportedOn (G i),
    m ∉ ProbabilityMeasure.SupportedOn (H i) →
      ∃ μ ∈ ProbabilityMeasure.SupportedOn (G i), MixedStrictDominatesProd G u i μ m

/-- Definitional equality for `IsMixedProdReduction`. -/
theorem isMixedProdReduction_def [Fintype ι] (u : ι → (∀ j, X j) → ℝ) (G H : ∀ i, Set (X i)) :
    IsMixedProdReduction u G H = ((∀ i, H i ⊆ G i) ∧ ∀ i,
      ∀ m ∈ ProbabilityMeasure.SupportedOn (G i), m ∉ ProbabilityMeasure.SupportedOn (H i) →
        ∃ μ ∈ ProbabilityMeasure.SupportedOn (G i), MixedStrictDominatesProd G u i μ m) := rfl

/-- Logical characterization of `IsMixedProdReduction`. -/
@[simp, grind =]
theorem isMixedProdReduction_iff [Fintype ι] {u : ι → (∀ j, X j) → ℝ} {G H : ∀ i, Set (X i)} :
    IsMixedProdReduction u G H ↔ (∀ i, H i ⊆ G i) ∧ ∀ i,
      ∀ m ∈ ProbabilityMeasure.SupportedOn (G i), m ∉ ProbabilityMeasure.SupportedOn (H i) →
        ∃ μ ∈ ProbabilityMeasure.SupportedOn (G i), MixedStrictDominatesProd G u i μ m := Iff.rfl

/-- Reflexivity of `IsMixedProdReduction`. -/
theorem IsMixedProdReduction.refl [Fintype ι] (u : ι → (∀ j, X j) → ℝ) (G : ∀ i, Set (X i)) :
    IsMixedProdReduction u G G :=
  ⟨fun _ ↦ Subset.rfl, fun _ _ hm hnm ↦ (hnm hm).elim⟩

/-- Coordinatewise inclusion extracted from `IsMixedProdReduction`. -/
theorem IsMixedProdReduction.subset [Fintype ι] {u : ι → (∀ j, X j) → ℝ} {G H : ∀ i, Set (X i)}
    (h : IsMixedProdReduction u G H) (i : ι) : H i ⊆ G i := h.1 i

/-- Iterated ambient mixed-to-mixed reduction ($\Delta(G) \hookrightarrow^* \Delta(H)$). -/
@[expose]
def IsMixedAmbIteratedReduction (u : ι → (∀ j, X j) → ℝ) (G H : ∀ i, Set (X i)) : Prop :=
  ∃ A : ℕ → ∀ i, Set (X i),
    A 0 = G ∧ (∀ t, IsMixedAmbToAmbReduction u (A t) (A (t + 1))) ∧ ∀ i, H i = ⋂ t, A t i

/-- Definitional equality for `IsMixedAmbIteratedReduction`. -/
theorem isMixedAmbIteratedReduction_def (u : ι → (∀ j, X j) → ℝ) (G H : ∀ i, Set (X i)) :
    IsMixedAmbIteratedReduction u G H = (∃ A : ℕ → ∀ i, Set (X i),
      A 0 = G ∧ (∀ t, IsMixedAmbToAmbReduction u (A t) (A (t + 1))) ∧
        ∀ i, H i = ⋂ t, A t i) := rfl

/-- Logical characterization of `IsMixedAmbIteratedReduction`. -/
@[simp, grind =]
theorem isMixedAmbIteratedReduction_iff {u : ι → (∀ j, X j) → ℝ} {G H : ∀ i, Set (X i)} :
    IsMixedAmbIteratedReduction u G H ↔ ∃ A : ℕ → ∀ i, Set (X i),
      A 0 = G ∧ (∀ t, IsMixedAmbToAmbReduction u (A t) (A (t + 1))) ∧
        ∀ i, H i = ⋂ t, A t i := Iff.rfl

/-- Reflexivity of `IsMixedAmbIteratedReduction`. -/
theorem IsMixedAmbIteratedReduction.refl (u : ι → (∀ j, X j) → ℝ) (G : ∀ i, Set (X i)) :
    IsMixedAmbIteratedReduction u G G :=
  ⟨fun _ ↦ G, rfl, fun _ ↦ IsMixedAmbToAmbReduction.refl u G, fun _ ↦ (Set.iInter_const _).symm⟩

/-- Iterated pure-to-ambient-mixed reduction ($G \mapsto^* H$). -/
@[expose]
def IsMixedPureIteratedReduction (u : ι → (∀ j, X j) → ℝ) (G H : ∀ i, Set (X i)) : Prop :=
  ∃ A : ℕ → ∀ i, Set (X i),
    A 0 = G ∧ (∀ t, IsMixedPureToAmbReduction u (A t) (A (t + 1))) ∧ ∀ i, H i = ⋂ t, A t i

/-- Definitional equality for `IsMixedPureIteratedReduction`. -/
theorem isMixedPureIteratedReduction_def (u : ι → (∀ j, X j) → ℝ) (G H : ∀ i, Set (X i)) :
    IsMixedPureIteratedReduction u G H = (∃ A : ℕ → ∀ i, Set (X i),
      A 0 = G ∧ (∀ t, IsMixedPureToAmbReduction u (A t) (A (t + 1))) ∧
        ∀ i, H i = ⋂ t, A t i) := rfl

/-- Logical characterization of `IsMixedPureIteratedReduction`. -/
@[simp, grind =]
theorem isMixedPureIteratedReduction_iff {u : ι → (∀ j, X j) → ℝ} {G H : ∀ i, Set (X i)} :
    IsMixedPureIteratedReduction u G H ↔ ∃ A : ℕ → ∀ i, Set (X i),
      A 0 = G ∧ (∀ t, IsMixedPureToAmbReduction u (A t) (A (t + 1))) ∧
        ∀ i, H i = ⋂ t, A t i := Iff.rfl

/-- Reflexivity of `IsMixedPureIteratedReduction`. -/
theorem IsMixedPureIteratedReduction.refl (u : ι → (∀ j, X j) → ℝ) (G : ∀ i, Set (X i)) :
    IsMixedPureIteratedReduction u G G :=
  ⟨fun _ ↦ G, rfl, fun _ ↦ IsMixedPureToAmbReduction.refl u G, fun _ ↦ (Set.iInter_const _).symm⟩

omit [DecidableEq ι] [∀ j, MeasurableSpace (X j)] in
/-- Every stage of an antitone iterated reduction sequence is contained in the initial strategy
sets $G$. -/
theorem iterated_stage_subset {R : (∀ i, Set (X i)) → (∀ i, Set (X i)) → Prop}
    (hR : ∀ S T, R S T → ∀ i, T i ⊆ S i) {G : ∀ i, Set (X i)} {A : ℕ → ∀ i, Set (X i)}
    (h0 : A 0 = G) (hstep : ∀ t, R (A t) (A (t + 1))) (t : ℕ) (i : ι) : A t i ⊆ G i := by
  induction t with
  | zero => rw [h0]
  | succ t ih => exact (hR _ _ (hstep t) i).trans ih

/-- Coordinatewise inclusion extracted from `IsMixedAmbIteratedReduction`. -/
theorem IsMixedAmbIteratedReduction.subset {u : ι → (∀ j, X j) → ℝ} {G H : ∀ i, Set (X i)}
    (h : IsMixedAmbIteratedReduction u G H) (i : ι) : H i ⊆ G i :=
  let ⟨_, hA0, _, hAi⟩ := h; fun _ hx ↦ hA0 ▸ (Set.mem_iInter.mp (hAi i ▸ hx) 0)

/-- Coordinatewise inclusion extracted from `IsMixedPureIteratedReduction`. -/
theorem IsMixedPureIteratedReduction.subset {u : ι → (∀ j, X j) → ℝ} {G H : ∀ i, Set (X i)}
    (h : IsMixedPureIteratedReduction u G H) (i : ι) : H i ⊆ G i :=
  let ⟨_, hA0, _, hAi⟩ := h; fun _ hx ↦ hA0 ▸ (Set.mem_iInter.mp (hAi i ▸ hx) 0)

/-- Equilibrium lifting under $G \rightrightarrows H$ and integrability: any constrained pure Nash
equilibrium on $H$ remains a constrained pure Nash equilibrium on $G$. -/
theorem IsMixedPureToSubReduction.isNashEquilibriumOn {u : ι → (∀ j, X j) → ℝ}
    {G H : ∀ i, Set (X i)} (h : IsMixedPureToSubReduction u G H) {s : ∀ j, X j}
    (hs : IsNashEquilibriumOn H u s)
    (hint : ∀ i, ∀ μ ∈ ProbabilityMeasure.SupportedOn (H i),
      Integrable (fun z ↦ u i (Function.update s i z)) (μ : Measure (X i))) :
    IsNashEquilibriumOn G u s := by
  rw [isNashEquilibriumOn_iff]
  refine ⟨fun i ↦ h.1 i (hs.mem i), fun i y hyG ↦ ?_⟩
  by_cases hyH : y ∈ H i
  · exact hs.le hyH
  · obtain ⟨μ, hμH, hdom⟩ := h.2 i y hyG hyH
    have hlt := hdom.lt_of_mem fun j _ ↦ hs.mem j
    have hae : ∀ᵐ z ∂(μ : Measure (X i)), u i (Function.update s i z) ≤ u i s := by
      filter_upwards [mem_ae_iff.mpr (ProbabilityMeasure.mem_supportedOn_iff.mp hμH)] with z hz
      exact hs.le hz
    have hle : mixedPayoffAgainst u i μ s ≤ u i s := by
      rw [mixedPayoffAgainst_apply]
      exact (integral_mono_ae (hint i μ hμH) (integrable_const _) hae).trans_eq (by simp)
    exact (hlt.trans_le hle).le

/-- Mixed equilibrium lifting under $\Delta(G) \Rightarrow \Delta(H)$: every constrained mixed Nash
equilibrium on $H$ remains a constrained mixed Nash equilibrium on $G$. -/
theorem IsMixedGKZReduction.isMixedNashEquilibriumOn [Fintype ι]
    {u : ι → (∀ j, X j) → ℝ} {G H : ∀ i, Set (X i)} (h : IsMixedGKZReduction u G H)
    {σ : ∀ j, ProbabilityMeasure (X j)} (hσ : IsMixedNashEquilibriumOn H u σ) :
    IsMixedNashEquilibriumOn G u σ := by
  rw [isMixedNashEquilibriumOn_iff]
  refine ⟨fun i ↦ ProbabilityMeasure.supportedOn_mono (h.1 i) (hσ.mem i), fun i m hmG ↦ ?_⟩
  by_cases hmH : m ∈ ProbabilityMeasure.SupportedOn (H i)
  · exact hσ.le hmH
  · obtain ⟨μ, hμH, hdom⟩ := h.2 i m hmG hmH
    exact (hdom.lt_of_mem fun j _ ↦ hσ.mem j).le.trans (hσ.le hμH)

/-- Mixed equilibrium survival under $\Delta(G) \to \Delta(H)$: every constrained mixed Nash
equilibrium on $G$ is supported coordinatewise on $H$. -/
theorem IsMixedProdReduction.mem_supportedOn_of_mixedNashEquilibrium [Fintype ι]
    {u : ι → (∀ j, X j) → ℝ} {G H : ∀ i, Set (X i)} (h : IsMixedProdReduction u G H)
    {σ : ∀ j, ProbabilityMeasure (X j)} (hσ : IsMixedNashEquilibriumOn G u σ) (i : ι) :
    σ i ∈ ProbabilityMeasure.SupportedOn (H i) := by
  by_contra hns
  obtain ⟨μ, hμG, hdom⟩ := h.2 i (σ i) (hσ.mem i) hns
  have hlt := hdom.lt_of_mem fun j _ ↦ hσ.mem j
  rw [Function.update_eq_self i σ] at hlt
  exact absurd (hσ.le hμG) (not_le_of_gt hlt)

/-- Subgame pure-to-mixed reduction implies ambient pure-to-mixed reduction:
$(G \rightrightarrows H) \implies (G \mapsto H)$. -/
theorem IsMixedPureToSubReduction.isMixedPureToAmbReduction {u : ι → (∀ j, X j) → ℝ}
    {G H : ∀ i, Set (X i)} (h : IsMixedPureToSubReduction u G H) :
    IsMixedPureToAmbReduction u G H :=
  ⟨h.1, fun i x hx hnx ↦ let ⟨μ, hμ, hd⟩ := h.2 i x hx hnx
    ⟨μ, ProbabilityMeasure.supportedOn_mono (h.1 i) hμ, hd⟩⟩

/-- Subgame mixed-to-mixed reduction implies ambient mixed-to-mixed reduction:
$(\Delta(G) \Rrightarrow \Delta(H)) \implies (\Delta(G) \hookrightarrow \Delta(H))$. -/
theorem IsMixedSubToSubReduction.isMixedAmbToAmbReduction {u : ι → (∀ j, X j) → ℝ}
    {G H : ∀ i, Set (X i)} (h : IsMixedSubToSubReduction u G H) :
    IsMixedAmbToAmbReduction u G H :=
  ⟨h.1, fun i m hm hnm ↦ let ⟨μ, hμ, hd⟩ := h.2 i m hm hnm
    ⟨μ, ProbabilityMeasure.supportedOn_mono (h.1 i) hμ, hd⟩⟩

/-- Subgame pure-to-mixed reduction implies ambient pure-to-mixed reduction
($(G \rightrightarrows H) \implies (G \mapsto H)$). -/
theorem theorem8_part1_subToAmb {u : ι → (∀ j, X j) → ℝ} {G H : ∀ j, Set (X j)}
    (h : IsMixedPureToSubReduction u G H) : IsMixedPureToAmbReduction u G H :=
  h.isMixedPureToAmbReduction

/-- Subgame mixed-to-mixed reduction implies ambient mixed-to-mixed reduction
($(\Delta(G) \Rrightarrow \Delta(H)) \implies (\Delta(G) \hookrightarrow \Delta(H))$). -/
theorem theorem8_part1_subMixedToAmbMixed {u : ι → (∀ j, X j) → ℝ} {G H : ∀ j, Set (X j)}
    (h : IsMixedSubToSubReduction u G H) : IsMixedAmbToAmbReduction u G H :=
  h.isMixedAmbToAmbReduction

/-- Mixed Gilboa–Kalai–Zemel reduction implies subgame mixed-to-mixed reduction when target sets
$H_i$ are measurable and payoffs are strongly measurable:
$(\Delta(G) \Rightarrow \Delta(H)) \implies (\Delta(G) \Rrightarrow \Delta(H))$. -/
theorem IsMixedGKZReduction.isMixedSubToSubReduction_of_measurable [Fintype ι]
    {u : ι → (∀ j, X j) → ℝ} (hu : ∀ i, StronglyMeasurable (u i)) {G H : ∀ i, Set (X i)}
    (hH : ∀ i, MeasurableSet (H i)) (h : IsMixedGKZReduction u G H) :
    IsMixedSubToSubReduction u G H :=
  ⟨h.1, fun i m hm hnm ↦ let ⟨μ, hμ, hd⟩ := h.2 i m hm hnm
    ⟨μ, hμ, theorem7_part1 (hu i) hH hd⟩⟩

/-- Subgame mixed-to-mixed reduction implies pure-to-subgame-mixed reduction when singletons are
measurable: $(\Delta(G) \Rrightarrow \Delta(H)) \implies (G \rightrightarrows H)$. -/
theorem IsMixedSubToSubReduction.isMixedPureToSubReduction [∀ j, MeasurableSingletonClass (X j)]
    {u : ι → (∀ j, X j) → ℝ} {G H : ∀ i, Set (X i)} (h : IsMixedSubToSubReduction u G H) :
    IsMixedPureToSubReduction u G H :=
  ⟨h.1, fun i x hx hnx ↦
    let ⟨μ, hμ, hd⟩ := h.2 i (diracProba x)
      (ProbabilityMeasure.diracProba_mem_supportedOn_iff'.mpr hx)
      (fun hmem ↦ hnx (ProbabilityMeasure.diracProba_mem_supportedOn_iff'.mp hmem))
    ⟨μ, hμ, theorem7_part2.mpr hd⟩⟩

/-- Subgame mixed-to-mixed reduction implies pure-to-subgame-mixed reduction when $G_i, H_i$ are
measurable and payoffs are strongly measurable (without requiring measurable singletons):
$(\Delta(G) \Rrightarrow \Delta(H)) \implies (G \rightrightarrows H)$. -/
theorem IsMixedSubToSubReduction.isMixedPureToSubReduction_of_measurable
    {u : ι → (∀ j, X j) → ℝ} (hu : ∀ i, StronglyMeasurable (u i)) {G H : ∀ i, Set (X i)}
    (hG : ∀ i, MeasurableSet (G i)) (hH : ∀ i, MeasurableSet (H i))
    (h : IsMixedSubToSubReduction u G H) :
    IsMixedPureToSubReduction u G H :=
  ⟨h.1, fun i x hx hnx ↦
    let ⟨μ, hμ, hd⟩ := h.2 i (diracProba x)
      ((ProbabilityMeasure.diracProba_mem_supportedOn_iff (hG i)).mpr hx)
      (fun hmem ↦ hnx ((ProbabilityMeasure.diracProba_mem_supportedOn_iff (hH i)).mp hmem))
    ⟨μ, hμ, (theorem7_part2_stronglyMeasurable
      fun s _ ↦ stronglyMeasurable_update_section (hu i) s).mpr hd⟩⟩

/-- Ambient mixed-to-mixed reduction implies pure-to-ambient-mixed reduction when singletons are
measurable: $(\Delta(G) \hookrightarrow \Delta(H)) \implies (G \mapsto H)$. -/
theorem IsMixedAmbToAmbReduction.isMixedPureToAmbReduction [∀ j, MeasurableSingletonClass (X j)]
    {u : ι → (∀ j, X j) → ℝ} {G H : ∀ i, Set (X i)} (h : IsMixedAmbToAmbReduction u G H) :
    IsMixedPureToAmbReduction u G H :=
  ⟨h.1, fun i x hx hnx ↦
    let ⟨μ, hμ, hd⟩ := h.2 i (diracProba x)
      (ProbabilityMeasure.diracProba_mem_supportedOn_iff'.mpr hx)
      (fun hmem ↦ hnx (ProbabilityMeasure.diracProba_mem_supportedOn_iff'.mp hmem))
    ⟨μ, hμ, theorem7_part2.mpr hd⟩⟩

/-- Ambient mixed-to-mixed reduction implies pure-to-ambient-mixed reduction when $G_i, H_i$ are
measurable and payoffs are strongly measurable (without requiring measurable singletons):
$(\Delta(G) \hookrightarrow \Delta(H)) \implies (G \mapsto H)$. -/
theorem IsMixedAmbToAmbReduction.isMixedPureToAmbReduction_of_measurable
    {u : ι → (∀ j, X j) → ℝ} (hu : ∀ i, StronglyMeasurable (u i)) {G H : ∀ i, Set (X i)}
    (hG : ∀ i, MeasurableSet (G i)) (hH : ∀ i, MeasurableSet (H i))
    (h : IsMixedAmbToAmbReduction u G H) :
    IsMixedPureToAmbReduction u G H :=
  ⟨h.1, fun i x hx hnx ↦
    let ⟨μ, hμ, hd⟩ := h.2 i (diracProba x)
      ((ProbabilityMeasure.diracProba_mem_supportedOn_iff (hG i)).mpr hx)
      (fun hmem ↦ hnx ((ProbabilityMeasure.diracProba_mem_supportedOn_iff (hH i)).mp hmem))
    ⟨μ, hμ, (theorem7_part2_stronglyMeasurable
      fun s _ ↦ stronglyMeasurable_update_section (hu i) s).mpr hd⟩⟩

/-- Iterated ambient mixed reduction implies iterated pure-to-ambient-mixed reduction when
singletons are measurable: $(\Delta(G) \hookrightarrow^* \Delta(H)) \implies (G \mapsto^* H)$. -/
theorem IsMixedAmbIteratedReduction.isMixedPureIteratedReduction
    [∀ j, MeasurableSingletonClass (X j)] {u : ι → (∀ j, X j) → ℝ} {G H : ∀ i, Set (X i)}
    (h : IsMixedAmbIteratedReduction u G H) : IsMixedPureIteratedReduction u G H :=
  let ⟨A, hA0, hAstep, hAi⟩ := h; ⟨A, hA0, fun t ↦ (hAstep t).isMixedPureToAmbReduction, hAi⟩

/-- One-step mixed-extension reduction implies ambient mixed-to-mixed reduction when target
strategy sets are nonempty, ambient sets $G_i$ are measurable, and payoffs are strongly measurable:
$(\Delta(G) \to \Delta(H)) \implies (\Delta(G) \hookrightarrow \Delta(H))$. -/
theorem IsMixedProdReduction.isMixedAmbToAmbReduction_of_measurable [Fintype ι]
    {u : ι → (∀ j, X j) → ℝ} (hu : ∀ i, StronglyMeasurable (u i)) {G H : ∀ i, Set (X i)}
    (hG : ∀ i, MeasurableSet (G i)) (h : IsMixedProdReduction u G H)
    (hne : ∀ j, (H j).Nonempty) : IsMixedAmbToAmbReduction u G H :=
  ⟨h.1, fun i m hm hnm ↦ let ⟨μ, hμ, hd⟩ := h.2 i m hm hnm
    ⟨μ, hμ, (theorem7_part1 (hu i) hG hd).mono (fun j _ ↦ h.1 j) fun j _ ↦ hne j⟩⟩

/-- Chained subgame reduction hierarchy under strongly measurable payoffs and measurable strategy
subsets: $(\Delta(G) \Rightarrow \Delta(H)) \implies (\Delta(G) \Rrightarrow \Delta(H))$ and
$(\Delta(G) \Rrightarrow \Delta(H)) \implies (G \rightrightarrows H)$. -/
theorem theorem8_part2 [Fintype ι] {u : ι → (∀ j, X j) → ℝ}
    (hu : ∀ i, StronglyMeasurable (u i)) {G H : ∀ j, Set (X j)} (hG : ∀ j, MeasurableSet (G j))
    (hH : ∀ j, MeasurableSet (H j)) :
    (IsMixedGKZReduction u G H → IsMixedSubToSubReduction u G H) ∧
      (IsMixedSubToSubReduction u G H → IsMixedPureToSubReduction u G H) :=
  ⟨fun h ↦ h.isMixedSubToSubReduction_of_measurable hu hH,
    fun h ↦ h.isMixedPureToSubReduction_of_measurable hu hG hH⟩

/-- Chained ambient reduction hierarchy under strongly measurable payoffs and measurable strategy
subsets: for nonempty $H_j$, $(\Delta(G) \rightarrow \Delta(H)) \implies
(\Delta(G) \hookrightarrow \Delta(H))$, and unconditionally
$(\Delta(G) \hookrightarrow \Delta(H)) \implies (G \mapsto H)$. -/
theorem theorem8_part3 [Fintype ι] {u : ι → (∀ j, X j) → ℝ}
    (hu : ∀ i, StronglyMeasurable (u i)) {G H : ∀ j, Set (X j)} (hG : ∀ j, MeasurableSet (G j))
    (hH : ∀ j, MeasurableSet (H j)) :
    ((∀ j, (H j).Nonempty) → IsMixedProdReduction u G H → IsMixedAmbToAmbReduction u G H) ∧
      (IsMixedAmbToAmbReduction u G H → IsMixedPureToAmbReduction u G H) :=
  ⟨fun hne h ↦ h.isMixedAmbToAmbReduction_of_measurable hu hG hne,
    fun h ↦ h.isMixedPureToAmbReduction_of_measurable hu hG hH⟩

private lemma exists_mixedStrictDominatesOpp_of_pure_finite [∀ j, Finite (X j)]
    [∀ j, DiscreteMeasurableSpace (X j)] {u : ι → (∀ j, X j) → ℝ} {G H S : ∀ i, Set (X i)}
    (hHS : ∀ i, H i ⊆ S i) (hred : ∀ i, ∀ x ∈ G i, x ∉ H i →
      ∃ μ ∈ ProbabilityMeasure.SupportedOn (S i), MixedStrictDominatesPure H u i μ x)
    {i : ι} {m : ProbabilityMeasure (X i)} (hmG : m ∈ ProbabilityMeasure.SupportedOn (G i))
    (hmH : m ∉ ProbabilityMeasure.SupportedOn (H i)) :
    ∃ μ ∈ ProbabilityMeasure.SupportedOn (S i), MixedStrictDominatesOpp H u i μ m := by
  classical
  have _ : Fintype (X i) := Fintype.ofFinite (X i)
  let c : X i → ℝ := fun x ↦ (m : Measure (X i)).real {x}
  have hc0 : ∀ x, 0 ≤ c x := fun _ ↦ measureReal_nonneg
  have hcm : ∀ x, (m : Measure (X i)) {x} = ENNReal.ofReal (c x) := fun x ↦
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hc_out : ∀ x, x ∉ G i → c x = 0 := fun x hx ↦ by
    simp [c, Measure.real,
      measure_mono_null (Set.singleton_subset_iff.mpr hx)
        (ProbabilityMeasure.mem_supportedOn_iff.mp hmG)]
  let μx : X i → ProbabilityMeasure (X i) := fun x ↦
    if hx : x ∈ G i ∧ x ∉ H i then (hred i x hx.1 hx.2).choose else diracProba x
  have hμx : ∀ x (hx : x ∈ G i) (hnx : x ∉ H i), μx x ∈ ProbabilityMeasure.SupportedOn (S i) ∧
      MixedStrictDominatesPure H u i (μx x) x := fun x hx hnx ↦ by
    dsimp only [μx]; split_ifs with h
    · exact (hred i x hx hnx).choose_spec
    · exact (h ⟨hx, hnx⟩).elim
  let M : Measure (X i) := ∑ x : X i, if x ∈ H i then ENNReal.ofReal (c x) • Measure.dirac x
    else ENNReal.ofReal (c x) • (μx x : Measure (X i))
  have hMuniv : M Set.univ = 1 := by
    simp only [M, sum_apply]
    simp_rw [fun x ↦ show (if x ∈ H i then ENNReal.ofReal (c x) • Measure.dirac x else
      ENNReal.ofReal (c x) • (μx x : Measure (X i))) Set.univ = ENNReal.ofReal (c x) by
        split_ifs <;> simp, ← hcm]
    rw [sum_measure_singleton (s := Finset.univ) (μ := (m : Measure (X i))), Finset.coe_univ]
    exact measure_univ
  let μ : ProbabilityMeasure (X i) := ⟨M, ⟨hMuniv⟩⟩
  have hμS : μ ∈ ProbabilityMeasure.SupportedOn (S i) := by
    rw [ProbabilityMeasure.mem_supportedOn_iff]; change M (S i)ᶜ = 0; simp only [M, sum_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_; split_ifs with hxH
    · simp only [smul_apply, smul_eq_mul, Measure.dirac_apply,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (hHS i hxH)), mul_zero]
    · simp only [smul_apply, smul_eq_mul]
      by_cases hxG : x ∈ G i
      · rw [ProbabilityMeasure.mem_supportedOn_iff.mp (hμx x hxG hxH).1, mul_zero]
      · simp [hc_out x hxG]
  have hex : ∃ x₀ ∈ G i, x₀ ∉ H i ∧ 0 < c x₀ := by
    by_contra hno; push Not at hno; apply hmH; rw [ProbabilityMeasure.mem_supportedOn_iff]
    have h0 : (m : Measure (X i)) (H i)ᶜ = ∑ x ∈ Finset.univ.filter (· ∉ H i),
        (m : Measure (X i)) {x} := by
      rw [← measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
        (fun _ _ ↦ measurableSet_singleton _)]; congr 1; ext; simp
    rw [h0]; refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hnx : x ∉ H i := (Finset.mem_filter.mp hx).2
    have hcx0 : c x = 0 := by
      by_cases hxG : x ∈ G i
      · exact le_antisymm (hno x hxG hnx) (hc0 x)
      · exact hc_out x hxG
    rw [hcm x, hcx0, ENNReal.ofReal_zero]
  obtain ⟨x₀, hx₀G, hx₀H, hcx₀⟩ := hex
  refine ⟨μ, hμS, mixedStrictDominatesOpp_iff.mpr
    ⟨fun _ hj ↦ (hμx x₀ hx₀G hx₀H).2.nonempty_opp hj, fun s hs ↦ ?_⟩⟩
  let f : X i → ℝ := fun z ↦ u i (Function.update s i z)
  have hm_eq : mixedPayoffAgainst u i m s = ∑ x : X i, c x * f x :=
    mixedPayoffAgainst_eq_sum_of_fintype u i m s
  have hμ_eq : mixedPayoffAgainst u i μ s =
      ∑ x : X i, if x ∈ H i then c x * f x else c x * mixedPayoffAgainst u i (μx x) s := by
    rw [mixedPayoffAgainst_apply]
    change ∫ z, f z ∂M = _; dsimp only [M]
    have hfin : ∀ x : X i, IsFiniteMeasure (if x ∈ H i then ENNReal.ofReal (c x) • Measure.dirac x
        else ENNReal.ofReal (c x) • (μx x : Measure (X i))) := fun x ↦ ⟨by split_ifs <;> simp⟩
    rw [integral_finsetSum_measure (fun x _ ↦ let _ := hfin x; Integrable.of_finite)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; split_ifs with hxH
    · rw [integral_smul_measure, ENNReal.toReal_ofReal (hc0 x), smul_eq_mul, integral_dirac]
    · rw [integral_smul_measure, ENNReal.toReal_ofReal (hc0 x), smul_eq_mul,
        mixedPayoffAgainst_apply]
  rw [hm_eq, hμ_eq]
  refine Finset.sum_lt_sum (fun x _ ↦ ?_) ⟨x₀, Finset.mem_univ _, ?_⟩
  · split_ifs with hxH
    · rfl
    · by_cases hxG : x ∈ G i
      · exact mul_le_mul_of_nonneg_left ((hμx x hxG hxH).2.lt_of_mem hs).le (hc0 x)
      · simp [hc_out x hxG]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hx₀H h).elim]
    exact mul_lt_mul_of_pos_left ((hμx x₀ hx₀G hx₀H).2.lt_of_mem hs) hcx₀

/-- On finite discrete games, subgame mixed-to-mixed reduction is equivalent to pure-to-subgame
mixed reduction: $(\Delta(G) \Rrightarrow \Delta(H)) \iff (G \rightrightarrows H)$. -/
theorem theorem9_finite_sub_iff [∀ j, Finite (X j)] [∀ j, DiscreteMeasurableSpace (X j)]
    {u : ι → (∀ j, X j) → ℝ} {G H : ∀ j, Set (X j)} :
    IsMixedSubToSubReduction u G H ↔ IsMixedPureToSubReduction u G H :=
  ⟨fun h ↦ h.isMixedPureToSubReduction, fun h ↦
    ⟨h.1, fun _ _ hmG hmH ↦ exists_mixedStrictDominatesOpp_of_pure_finite (fun _ ↦ Subset.rfl)
      h.2 hmG hmH⟩⟩

/-- On finite discrete games, ambient mixed-to-mixed reduction is equivalent to pure-to-ambient
mixed reduction: $(\Delta(G) \hookrightarrow \Delta(H)) \iff (G \mapsto H)$. -/
theorem theorem9_finite_amb_iff [∀ j, Finite (X j)] [∀ j, DiscreteMeasurableSpace (X j)]
    {u : ι → (∀ j, X j) → ℝ} {G H : ∀ j, Set (X j)} :
    IsMixedAmbToAmbReduction u G H ↔ IsMixedPureToAmbReduction u G H :=
  ⟨fun h ↦ h.isMixedPureToAmbReduction, fun h ↦
    ⟨h.1, fun _ _ hmG hmH ↦ exists_mixedStrictDominatesOpp_of_pure_finite h.1 h.2 hmG hmH⟩⟩

/-- Witness replacement along a weakly dominating deleted extremum $x^* \in G_i \setminus H_i$:
if $m \in \Delta(G_i) \setminus \Delta(H_i)$ and unilateral sections are integrable against $m$ and
$\mu^*$, shifting the $(H_i)^c$-mass of $m$ to a mixed dominator $\mu^* \in \Delta(S_i)$ of $x^*$
produces a strict mixed dominator $\mu \in \Delta(S_i)$ of $m$. -/
theorem exists_mixedStrictDominatesOpp_of_maxWitness {u : ι → (∀ j, X j) → ℝ}
    {G H S : ∀ i, Set (X i)} {i : ι} (hHS : H i ⊆ S i) (hHi_meas : MeasurableSet (H i))
    {xStar : X i} (hxDom : ∀ z ∈ G i \ H i, WeaklyDominatesRel H u i xStar z)
    {μStar : ProbabilityMeasure (X i)} (hμStarS : μStar ∈ ProbabilityMeasure.SupportedOn (S i))
    (hdomStar : MixedStrictDominatesPure H u i μStar xStar)
    {m : ProbabilityMeasure (X i)} (hmG : m ∈ ProbabilityMeasure.SupportedOn (G i))
    (hmH : m ∉ ProbabilityMeasure.SupportedOn (H i))
    (hint : ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
      Integrable (fun z ↦ u i (Function.update s i z)) (m : Measure (X i)) ∧
      Integrable (fun z ↦ u i (Function.update s i z)) (μStar : Measure (X i))) :
    ∃ μ ∈ ProbabilityMeasure.SupportedOn (S i), MixedStrictDominatesOpp H u i μ m := by
  let c : ℝ≥0∞ := (m : Measure (X i)) (H i)ᶜ
  have hc_ne0 : c ≠ 0 := by simpa [c, ProbabilityMeasure.mem_supportedOn_iff] using hmH
  have hc_lt_top : c < ∞ := measure_lt_top _ _
  have hc_pos : 0 < c.toReal := ENNReal.toReal_pos hc_ne0 hc_lt_top.ne
  let M : Measure (X i) := (m : Measure (X i)).restrict (H i) + c • (μStar : Measure (X i))
  have hMuniv : M Set.univ = 1 := by
    simp only [M, add_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      smul_apply, smul_eq_mul, measure_univ, mul_one, c]
    rw [measure_add_measure_compl hHi_meas]; exact measure_univ
  let μ : ProbabilityMeasure (X i) := ⟨M, ⟨hMuniv⟩⟩
  have hμS : μ ∈ ProbabilityMeasure.SupportedOn (S i) := by
    rw [ProbabilityMeasure.mem_supportedOn_iff]; change M (S i)ᶜ = 0
    have h1 : (m : Measure (X i)).restrict (H i) (S i)ᶜ = 0 :=
      le_antisymm ((measure_mono (Set.compl_subset_compl.mpr hHS)).trans_eq (by
        rw [Measure.restrict_apply hHi_meas.compl, Set.compl_inter_self, measure_empty])) bot_le
    simp only [M, add_apply, h1, zero_add, smul_apply, smul_eq_mul]
    rw [ProbabilityMeasure.mem_supportedOn_iff.mp hμStarS, mul_zero]
  refine ⟨μ, hμS, mixedStrictDominatesOpp_iff.mpr
    ⟨fun _ hj ↦ hdomStar.nonempty_opp hj, fun s hs ↦ ?_⟩⟩
  obtain ⟨hint_m, hint_μStar⟩ := hint s hs
  let f : X i → ℝ := fun z ↦ u i (Function.update s i z)
  have hm_int : mixedPayoffAgainst u i m s = ∫ z, f z ∂((m : Measure (X i)).restrict (H i)) +
      ∫ z, f z ∂((m : Measure (X i)).restrict (H i)ᶜ) := by
    rw [mixedPayoffAgainst_apply]
    conv_lhs => rw [← Measure.restrict_add_restrict_compl (μ := (m : Measure (X i))) hHi_meas]
    exact integral_add_measure hint_m.restrict hint_m.restrict
  have hμ_int : mixedPayoffAgainst u i μ s = ∫ z, f z ∂((m : Measure (X i)).restrict (H i)) +
      c.toReal * mixedPayoffAgainst u i μStar s := by
    rw [mixedPayoffAgainst_apply]
    change ∫ z, f z ∂M = _
    rw [integral_add_measure hint_m.restrict (hint_μStar.smul_measure hc_lt_top.ne),
      integral_smul_measure, smul_eq_mul, mixedPayoffAgainst_apply]
  have hae_le : ∀ᵐ z ∂((m : Measure (X i)).restrict (H i)ᶜ), f z ≤ f xStar := by
    filter_upwards [ae_restrict_mem hHi_meas.compl,
      ae_restrict_of_ae (mem_ae_iff.mpr (ProbabilityMeasure.mem_supportedOn_iff.mp hmG))] with
      z hzH hzG using (hxDom z ⟨hzG, hzH⟩).le_of_mem hs
  have hle_compl : ∫ z, f z ∂((m : Measure (X i)).restrict (H i)ᶜ) ≤ c.toReal * f xStar :=
    (integral_mono_ae hint_m.restrict (integrable_const _) hae_le).trans_eq (by
      simp [f, integral_const, Measure.restrict_apply MeasurableSet.univ, Measure.real, c])
  have hlt_star : c.toReal * f xStar < c.toReal * mixedPayoffAgainst u i μStar s :=
    mul_lt_mul_of_pos_left (hdomStar.lt_of_mem hs) hc_pos
  linarith

private lemma exists_mixedStrictDominatesOpp_of_maxElim {u : ι → (∀ j, X j) → ℝ}
    {G H S : ∀ i, Set (X i)} {i : ι} (hHS : H i ⊆ S i) (hHi_meas : MeasurableSet (H i))
    (hxMax : (G i \ H i).Nonempty →
      ∃ xStar ∈ G i \ H i, ∀ z ∈ G i \ H i, WeaklyDominatesRel H u i xStar z)
    (hred : ∀ x ∈ G i, x ∉ H i →
      ∃ μ ∈ ProbabilityMeasure.SupportedOn (S i), MixedStrictDominatesPure H u i μ x)
    {m : ProbabilityMeasure (X i)} (hmG : m ∈ ProbabilityMeasure.SupportedOn (G i))
    (hmH : m ∉ ProbabilityMeasure.SupportedOn (H i))
    (hint : ∀ μ ∈ ProbabilityMeasure.SupportedOn (S i), ∀ s : ∀ j, X j,
      (∀ j, j ≠ i → s j ∈ H j) →
        Integrable (fun z ↦ u i (Function.update s i z)) (m : Measure (X i)) ∧
        Integrable (fun z ↦ u i (Function.update s i z)) (μ : Measure (X i))) :
    ∃ μ ∈ ProbabilityMeasure.SupportedOn (S i), MixedStrictDominatesOpp H u i μ m := by
  have hGH_ne : (G i \ H i).Nonempty := by
    by_contra hemp; apply hmH; rw [ProbabilityMeasure.mem_supportedOn_iff]
    exact measure_mono_null
      (fun x hx ↦ by by_contra hmemG; exact hemp ⟨x, not_not.mp hmemG, hx⟩)
      (ProbabilityMeasure.mem_supportedOn_iff.mp hmG)
  obtain ⟨xStar, ⟨hxSG, hxSH⟩, hxDom⟩ := hxMax hGH_ne
  obtain ⟨μStar, hμStarS, hdomStar⟩ := hred xStar hxSG hxSH
  exact exists_mixedStrictDominatesOpp_of_maxWitness hHS hHi_meas hxDom hμStarS hdomStar hmG hmH
    (hint μStar hμStarS)

/-- Extremum lifting (integrable subgame form): under $G \rightrightarrows H$, measurable $H_i$,
integrability of unilateral payoff sections on $\Delta(G_i)$, and a weakly dominating deleted
extremum $x^* \in G_i \setminus H_i$, we obtain $\Delta(G) \Rrightarrow \Delta(H)$. -/
theorem IsMixedPureToSubReduction.isMixedSubToSubReduction_of_integrable
    {u : ι → (∀ j, X j) → ℝ} {G H : ∀ i, Set (X i)}
    (hred : IsMixedPureToSubReduction u G H) (hH : ∀ i, MeasurableSet (H i))
    (hxMax : ∀ i, (G i \ H i).Nonempty →
      ∃ xStar ∈ G i \ H i, ∀ z ∈ G i \ H i, WeaklyDominatesRel H u i xStar z)
    (hint : ∀ i, ∀ ν ∈ ProbabilityMeasure.SupportedOn (G i), ∀ s : ∀ j, X j,
      (∀ j, j ≠ i → s j ∈ H j) →
        Integrable (fun z ↦ u i (Function.update s i z)) (ν : Measure (X i))) :
    IsMixedSubToSubReduction u G H :=
  ⟨hred.1, fun i _ hmG hmH ↦ exists_mixedStrictDominatesOpp_of_maxElim Subset.rfl (hH i)
    (hxMax i) (hred.2 i) hmG hmH fun μ hμ s hs ↦
      ⟨hint i _ hmG s hs, hint i μ (ProbabilityMeasure.supportedOn_mono (hred.1 i) hμ) s hs⟩⟩

/-- Extremum lifting (integrable ambient form): under $G \mapsto H$, measurable $H_i$,
integrability of unilateral payoff sections on $\Delta(G_i)$, and a weakly dominating deleted
extremum $x^* \in G_i \setminus H_i$, we obtain $\Delta(G) \hookrightarrow \Delta(H)$. -/
theorem IsMixedPureToAmbReduction.isMixedAmbToAmbReduction_of_integrable
    {u : ι → (∀ j, X j) → ℝ} {G H : ∀ i, Set (X i)}
    (hred : IsMixedPureToAmbReduction u G H) (hH : ∀ i, MeasurableSet (H i))
    (hxMax : ∀ i, (G i \ H i).Nonempty →
      ∃ xStar ∈ G i \ H i, ∀ z ∈ G i \ H i, WeaklyDominatesRel H u i xStar z)
    (hint : ∀ i, ∀ ν ∈ ProbabilityMeasure.SupportedOn (G i), ∀ s : ∀ j, X j,
      (∀ j, j ≠ i → s j ∈ H j) →
        Integrable (fun z ↦ u i (Function.update s i z)) (ν : Measure (X i))) :
    IsMixedAmbToAmbReduction u G H :=
  ⟨hred.1, fun i _ hmG hmH ↦ exists_mixedStrictDominatesOpp_of_maxElim (hred.1 i) (hH i)
    (hxMax i) (hred.2 i) hmG hmH fun μ hμ s hs ↦ ⟨hint i _ hmG s hs, hint i μ hμ s hs⟩⟩

private lemma integrable_section_of_bounded_on_pi {u : ι → (∀ j, X j) → ℝ} {G H : ∀ j, Set (X j)}
    (hHG : ∀ j, H j ⊆ G j) {i : ι} {ν : ProbabilityMeasure (X i)}
    (hν : ν ∈ ProbabilityMeasure.SupportedOn (G i)) {s : ∀ j, X j}
    (hs : ∀ j, j ≠ i → s j ∈ H j)
    (hmeas : Measurable fun z ↦ u i (Function.update s i z))
    {C : ℝ} (hC : ∀ p ∈ Set.pi Set.univ G, |u i p| ≤ C) :
    Integrable (fun z ↦ u i (Function.update s i z)) (ν : Measure (X i)) := by
  refine Integrable.of_bound hmeas.aestronglyMeasurable C ?_
  filter_upwards [mem_ae_iff.mpr (ProbabilityMeasure.mem_supportedOn_iff.mp hν)] with z hz
  rw [Real.norm_eq_abs]
  refine hC _ fun j _ ↦ ?_
  by_cases hji : j = i
  · subst hji; simpa only [Function.update_self] using hz
  · simpa only [Function.update_of_ne hji] using hHG j (hs j hji)

/-- Under $G \rightrightarrows H$, measurable $H_i$, measurable payoff sections bounded on
$\prod_j G_j$, and a weakly dominating deleted extremum $x^* \in G_i \setminus H_i$, we have
$\Delta(G) \Rrightarrow \Delta(H)$. -/
theorem theorem10_sub_of_deleted_max
    {u : ι → (∀ j, X j) → ℝ} {G H : ∀ j, Set (X j)} (hred : IsMixedPureToSubReduction u G H)
    (hH : ∀ i, MeasurableSet (H i))
    (hmeas : ∀ i, ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
      Measurable fun z ↦ u i (Function.update s i z))
    (hbdd : ∀ i, ∃ C : ℝ, ∀ s ∈ Set.pi Set.univ G, |u i s| ≤ C)
    (hxMax : ∀ i, (G i \ H i).Nonempty →
      ∃ xStar ∈ G i \ H i, ∀ z ∈ G i \ H i, WeaklyDominatesRel H u i xStar z) :
    IsMixedSubToSubReduction u G H :=
  hred.isMixedSubToSubReduction_of_integrable hH hxMax fun i _ hν s hs ↦
    let ⟨_, hC⟩ := hbdd i
    integrable_section_of_bounded_on_pi hred.subset hν hs (hmeas i s hs) hC

/-- Under $G \mapsto H$, measurable $H_i$, measurable payoff sections bounded on $\prod_j G_j$, and
a weakly dominating deleted extremum $x^* \in G_i \setminus H_i$, we have
$\Delta(G) \hookrightarrow \Delta(H)$. -/
theorem corollary6_amb_of_deleted_max
    {u : ι → (∀ j, X j) → ℝ} {G H : ∀ j, Set (X j)} (hred : IsMixedPureToAmbReduction u G H)
    (hH : ∀ i, MeasurableSet (H i))
    (hmeas : ∀ i, ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
      Measurable fun z ↦ u i (Function.update s i z))
    (hbdd : ∀ i, ∃ C : ℝ, ∀ s ∈ Set.pi Set.univ G, |u i s| ≤ C)
    (hxMax : ∀ i, (G i \ H i).Nonempty →
      ∃ xStar ∈ G i \ H i, ∀ z ∈ G i \ H i, WeaklyDominatesRel H u i xStar z) :
    IsMixedAmbToAmbReduction u G H :=
  hred.isMixedAmbToAmbReduction_of_integrable hH hxMax fun i _ hν s hs ↦
    let ⟨_, hC⟩ := hbdd i
    integrable_section_of_bounded_on_pi hred.subset hν hs (hmeas i s hs) hC

end MixedReductionHierarchy

end Papers.arxiv_1303_6991

end
