module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monica Patriche, "On the maximal reduction
   of games", arXiv:1303.6991 (v1), https://arxiv.org/abs/1303.6991v1. Original paper copyright (c)
   2013 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1303_6991.MixedHierarchy

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Maximal Mixed-Strategy Reductions, Extremum Lifting, and Jointly Continuous Uniqueness

Formalization of repaired Lemma 6 and Subsections 4.3 ("Dufwenberg-Stegeman-like Lemma") and 4.4
("Existence and uniqueness of maximal reductions") of Monica Patriche, *On the maximal reduction of
games* (`arXiv:1303.6991v1`, `2013-03-27`, `main.tex`, lines
922–947 and 1116–1280) in Lean with standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- Upper-semicontinuous extremum lifting, repaired Lemma 6, and mixed Dufwenberg–Stegeman lemmas:
  `IsMixedPureToSubReduction.isMixedSubToSubReduction_of_upperSemicontinuousOn`,
  `IsMixedPureToAmbReduction.isMixedAmbToAmbReduction_of_upperSemicontinuousOn`,
  `lemma6_repaired_ambIterated`, `lemma6_repaired_maxElim`,
  `lemma7_finite_mixed_dufwenberg_stegeman`, `lemma8_mixed_dufwenberg_stegeman`,
  `corollary7_self_mixed_dufwenberg_stegeman`, `corollary8_maxElim_mixed_dufwenberg_stegeman`.
- Previous-stage mixed reductions, fast elimination sequence, tube-lemma compactness, Lindelöf
  open-cover nonemptiness, and repaired Theorem 11:
  `IsMixedWrtPrevReduction`, `fastMixedPureReduction`, `fastMixedPureReductionSeq`,
  `IsMixedWrtPrevIteratedReduction`, `IsConsistentMixedWrtPrevIteratedReduction`,
  `IsMaximalMixedWrtPrevReduction`, `continuousOn_mixedPayoffAgainst_of_continuousOn`,
  `isCompact_fastMixedPureReduction_of_continuousOn`,
  `nonempty_fastMixedPureReduction_of_continuousOn`,
  `theorem11_repaired_existence`, `theorem11_repaired_inclusion`,
  `theorem11_repaired_existsUnique`, `theorem11_repaired_consistent`.
- Concrete witnesses: `mixedOnlyWitness_lemma7`, `compactIntervalQuadPayoff`,
  `compactIntervalWitness_theorem11`.

## Source correspondence (`main.tex`, `arXiv:1303.6991v1`, §4)

- **Subsection 4.1, Lemma 6 (lines 922–947, repaired)**:
  - `lemma6_repaired_ambIterated`, `lemma6_repaired_maxElim`.
- **Subsection 4.3 (lines 1116–1195)**:
  - Lem. 7 (lines 1119–1132): `lemma7_finite_mixed_dufwenberg_stegeman`.
  - Lem. 8 (lines 1137–1173): `lemma8_mixed_dufwenberg_stegeman`.
  - Cor. 7 (lines 1177–1185): `corollary7_self_mixed_dufwenberg_stegeman`.
  - Cor. 8 (lines 1187–1195): `corollary8_maxElim_mixed_dufwenberg_stegeman`.
- **Subsection 4.4 (lines 1197–1280)**:
  - Thm. 11 (lines 1201–1280, repaired): `IsMixedWrtPrevReduction`, `fastMixedPureReduction`,
    `fastMixedPureReductionSeq`, `IsMixedWrtPrevIteratedReduction`,
    `IsConsistentMixedWrtPrevIteratedReduction`, `IsMaximalMixedWrtPrevReduction`,
    `theorem11_repaired_existence`, `theorem11_repaired_inclusion`,
    `theorem11_repaired_existsUnique`, `theorem11_repaired_consistent`.
- **Non-vacuity witnesses**: `mixedOnlyWitness_lemma7`, `compactIntervalWitness_theorem11`.

## Formalization Notes

- **Typographical / cross-reference**: Lem. 8 proof (line 1149) cites "Corollary 2" for Cor. 5;
  Cor. 8 proof (line 1195) cites "Theorem 6" for Thm. 10 / Cor. 6; Thm. 11 proof (lines 1228,
  1238, 1269) cites "Corollary 4", writes `$G \rightrightarrows H$` for `$G \mapsto H$`, and prints
  `$\cap_{t \in C(t)_i}$` for `$\bigcap_t C(t)_i$`.
- **Substantive repairs** (disproved on genuine carriers in
  `Papers.arxiv_1303_6991.ErrataCounterexamples`):
  - Lem. 6 (line 922) fails as stated even on a finite $4 \times 2$ game because pure actions
    outside the contour $Z$ can mix to strictly dominate $z^*$; repaired with an undominated mixed
    dominator $\mu^* \in \Delta(H_i)$ under $\Delta(G) \hookrightarrow^* \Delta(H)$ or
    deleted-extremum elimination (`lemma6_repaired_ambIterated`, `lemma6_repaired_maxElim`).
  - Thm. 11 (line 1201) fails both for next-stage iteration $A_t \mapsto A_{t+1}$ (non-uniqueness
    on a $2 \times 2$ coordination game) and under separate upper semicontinuity (non-compact
    maximal reduction on $[0, 1]^2$); repaired via previous-stage dominance
    `IsMixedWrtPrevReduction` and joint continuity on compact Borel metric strategy sets.
-/

public section

namespace Papers.arxiv_1303_6991

open GameTheory MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

/-! ### 1. Upper-semicontinuous extremum lifting, repaired Lemma 6, and Subsection 4.3 -/

section MixedDufwenbergStegeman

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ j, MeasurableSpace (X j)]

/-- Extremum lifting (compact upper-semicontinuous subgame form): under $G \rightrightarrows H$,
compact $G_i$ in Hausdorff `OpensMeasurableSpace`, measurable $H_i$, upper-semicontinuous
bounded-below sections, and a weakly dominating extremum $x^* \in G_i \setminus H_i$, we obtain
$\Delta(G) \Rrightarrow \Delta(H)$. -/
theorem IsMixedPureToSubReduction.isMixedSubToSubReduction_of_upperSemicontinuousOn
    [∀ j, TopologicalSpace (X j)] [∀ j, OpensMeasurableSpace (X j)]
    [∀ j, T2Space (X j)] {u : ι → (∀ j, X j) → ℝ}
    {G H : ∀ i, Set (X i)} (hred : IsMixedPureToSubReduction u G H) (hG : ∀ i, IsCompact (G i))
    (hH : ∀ i, MeasurableSet (H i))
    (husc : ∀ i, ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
      UpperSemicontinuousOn (fun z ↦ u i (Function.update s i z)) (G i))
    (hbelow : ∀ i, ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
      BddBelow ((fun z ↦ u i (Function.update s i z)) '' G i))
    (hxMax : ∀ i, (G i \ H i).Nonempty →
      ∃ xStar ∈ G i \ H i, ∀ z ∈ G i \ H i, WeaklyDominatesRel H u i xStar z) :
    IsMixedSubToSubReduction u G H :=
  hred.isMixedSubToSubReduction_of_integrable hH hxMax fun i _ hν s hs ↦
    integrable_of_upperSemicontinuousOn_of_mem_supportedOn (hG i) (hG i).isClosed.measurableSet
      (husc i s hs) (hbelow i s hs) hν

/-- Extremum lifting (compact upper-semicontinuous ambient form): under $G \mapsto H$, compact
$G_i$ in Hausdorff `OpensMeasurableSpace`, measurable $H_i$, upper-semicontinuous bounded-below
sections, and a weakly dominating extremum $x^* \in G_i \setminus H_i$, we obtain
$\Delta(G) \hookrightarrow \Delta(H)$. -/
theorem IsMixedPureToAmbReduction.isMixedAmbToAmbReduction_of_upperSemicontinuousOn
    [∀ j, TopologicalSpace (X j)] [∀ j, OpensMeasurableSpace (X j)]
    [∀ j, T2Space (X j)] {u : ι → (∀ j, X j) → ℝ}
    {G H : ∀ i, Set (X i)} (hred : IsMixedPureToAmbReduction u G H) (hG : ∀ i, IsCompact (G i))
    (hH : ∀ i, MeasurableSet (H i))
    (husc : ∀ i, ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
      UpperSemicontinuousOn (fun z ↦ u i (Function.update s i z)) (G i))
    (hbelow : ∀ i, ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
      BddBelow ((fun z ↦ u i (Function.update s i z)) '' G i))
    (hxMax : ∀ i, (G i \ H i).Nonempty →
      ∃ xStar ∈ G i \ H i, ∀ z ∈ G i \ H i, WeaklyDominatesRel H u i xStar z) :
    IsMixedAmbToAmbReduction u G H :=
  hred.isMixedAmbToAmbReduction_of_integrable hH hxMax fun i _ hν s hs ↦
    integrable_of_upperSemicontinuousOn_of_mem_supportedOn (hG i) (hG i).isClosed.measurableSet
      (husc i s hs) (hbelow i s hs) hν

/-- On a finite discrete game under $G \mapsto^* H$, any mixed dominator $\mu' \in \Delta(G_i)$ of
pure strategy $x$ relative to $H_{-i}$ yields an undominated mixed dominator $\mu^* \in \Delta(H_i)$
of $x$. -/
theorem lemma7_finite_mixed_dufwenberg_stegeman [∀ j, Finite (X j)]
    [∀ j, DiscreteMeasurableSpace (X j)] {G H : ∀ j, Set (X j)} {u : ι → (∀ j, X j) → ℝ}
    (hiter : IsMixedPureIteratedReduction u G H) {i : ι} {μ' : ProbabilityMeasure (X i)} {x : X i}
    (hμ' : μ' ∈ ProbabilityMeasure.SupportedOn (G i))
    (hdom : MixedStrictDominatesPure H u i μ' x) :
    ∃ μStar ∈ ProbabilityMeasure.SupportedOn (H i),
      (∀ μ ∈ ProbabilityMeasure.SupportedOn (G i), ¬ MixedStrictDominatesOpp H u i μ μStar) ∧
        MixedStrictDominatesPure H u i μStar x := by
  obtain ⟨μStar, hμStarG, hmax, hdomStar⟩ :=
    exists_maximal_mixedStrictDominatesPure_of_finite hμ' hdom
  obtain ⟨A, hA0, hAstep, hAi⟩ := hiter
  have hAamb : ∀ t, IsMixedAmbToAmbReduction u (A t) (A (t + 1)) := fun t ↦
    theorem9_finite_amb_iff.mpr (hAstep t)
  have hmem_t : ∀ t, μStar ∈ ProbabilityMeasure.SupportedOn (A t i) := fun t ↦ by
    induction t with
    | zero => simpa only [hA0] using hμStarG
    | succ t ih =>
      by_contra hnt
      obtain ⟨μ, hμAt, hμdom⟩ := (hAamb t).2 i μStar ih hnt
      exact hmax μ (ProbabilityMeasure.supportedOn_mono (iterated_stage_subset
        (fun _ _ h ↦ h.subset) hA0 hAamb t i) hμAt)
        (hμdom.mono (fun j _ ↦ hAi j ▸ Set.iInter_subset (fun s ↦ A s j) (t + 1))
          fun j hj ↦ hdom.nonempty_opp hj)
  refine ⟨μStar, ?_, hmax, hdomStar⟩
  rw [hAi i, ← ProbabilityMeasure.supportedOn_iInter]
  exact Set.mem_iInter.mpr hmem_t

/-- Under iterated ambient mixed reduction $\Delta(G) \hookrightarrow^* \Delta(H)$ on a compact
Borel metric strategy set $G_i$ with upper-semicontinuous bounded-below sections against $H_{-i}$,
any mixed dominator $\mu' \in \Delta(G_i)$ of pure strategy $x$ relative to $H_{-i}$ yields an
undominated mixed dominator $\mu^* \in \Delta(H_i)$ of $x$. -/
theorem lemma6_repaired_ambIterated {G H : ∀ j, Set (X j)} {u : ι → (∀ j, X j) → ℝ}
    (hamb : IsMixedAmbIteratedReduction u G H) {i : ι} [MetricSpace (X i)] [BorelSpace (X i)]
    (hGi : IsCompact (G i))
    (husc : ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
      UpperSemicontinuousOn (fun z ↦ u i (Function.update s i z)) (G i))
    (hbelow : ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
      BddBelow ((fun z ↦ u i (Function.update s i z)) '' G i))
    {μ' : ProbabilityMeasure (X i)} {x : X i} (hμ' : μ' ∈ ProbabilityMeasure.SupportedOn (G i))
    (hdom : MixedStrictDominatesPure H u i μ' x) :
    ∃ μStar ∈ ProbabilityMeasure.SupportedOn (H i),
      (∀ μ ∈ ProbabilityMeasure.SupportedOn (G i), ¬ MixedStrictDominatesOpp H u i μ μStar) ∧
        MixedStrictDominatesPure H u i μStar x := by
  obtain ⟨μStar, hμStarG, hmax, hdomStar⟩ :=
    exists_maximal_mixedStrictDominatesPure_of_isCompact_of_upperSemicontinuousOn hGi husc hbelow
      hμ' hdom
  obtain ⟨A, hA0, hAstep, hAi⟩ := hamb
  have hmem_t : ∀ t, μStar ∈ ProbabilityMeasure.SupportedOn (A t i) := fun t ↦ by
    induction t with
    | zero => simpa only [hA0] using hμStarG
    | succ t ih =>
      by_contra hnt
      obtain ⟨μ, hμAt, hμdom⟩ := (hAstep t).2 i μStar ih hnt
      exact hmax μ (ProbabilityMeasure.supportedOn_mono
        (iterated_stage_subset (fun _ _ h ↦ h.subset) hA0 hAstep t i) hμAt)
        (hμdom.mono (fun j _ ↦ hAi j ▸ Set.iInter_subset (fun s ↦ A s j) (t + 1))
          fun j hj ↦ hdom.nonempty_opp hj)
  refine ⟨μStar, ?_, hmax, hdomStar⟩
  rw [hAi i, ← ProbabilityMeasure.supportedOn_iInter]
  exact Set.mem_iInter.mpr hmem_t

private lemma exists_mem_maximal_mixedStrictDominates_of_pureIterated_maxElim
    {G H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    (hiter : IsMixedPureIteratedReduction u G H) {i : ι} [MetricSpace (X i)] [BorelSpace (X i)]
    (hGi : IsCompact (G i)) (hHi : MeasurableSet (H i))
    (husc : ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
      UpperSemicontinuousOn (fun z ↦ u i (Function.update s i z)) (G i))
    (hbelow : ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
      BddBelow ((fun z ↦ u i (Function.update s i z)) '' G i))
    (hxMax : (G i \ H i).Nonempty → ∃ xStar ∈ G i \ H i,
      ∀ z ∈ G i \ H i, WeaklyDominatesRel H u i xStar z)
    (hint : ∀ ν ∈ ProbabilityMeasure.SupportedOn (G i), ∀ s : ∀ j, X j,
      (∀ j, j ≠ i → s j ∈ H j) →
        Integrable (fun z ↦ u i (Function.update s i z)) (ν : Measure (X i)))
    {μ' : ProbabilityMeasure (X i)} {x : X i} (hμ' : μ' ∈ ProbabilityMeasure.SupportedOn (G i))
    (hdom : MixedStrictDominatesPure H u i μ' x) :
    ∃ μStar ∈ ProbabilityMeasure.SupportedOn (H i),
      (∀ μ ∈ ProbabilityMeasure.SupportedOn (G i), ¬ MixedStrictDominatesOpp H u i μ μStar) ∧
        MixedStrictDominatesPure H u i μStar x := by
  classical
  obtain ⟨μStar, hμStarG, hmax, hdomStar⟩ :=
    exists_maximal_mixedStrictDominatesPure_of_isCompact_of_upperSemicontinuousOn hGi husc hbelow
      hμ' hdom
  refine ⟨μStar, ?_, hmax, hdomStar⟩
  by_contra hnt
  have hGH_ne : (G i \ H i).Nonempty := by
    by_contra hemp; apply hnt; rw [ProbabilityMeasure.mem_supportedOn_iff]
    exact measure_mono_null (fun z hz ↦ by by_contra hmemG; exact hemp ⟨z, not_not.mp hmemG, hz⟩)
      (ProbabilityMeasure.mem_supportedOn_iff.mp hμStarG)
  obtain ⟨xStar, ⟨hxSG, hxSH⟩, hxDom⟩ := hxMax hGH_ne
  have hHG : H i ⊆ G i := hiter.subset i
  obtain ⟨A, hA0, hAstep, hAi⟩ := hiter
  have hex_t : ∃ t, xStar ∉ A t i := by
    by_contra hall; push Not at hall; exact hxSH (hAi i ▸ Set.mem_iInter.mpr hall)
  let t₀ := Nat.find hex_t
  have ht₀_nmem : xStar ∉ A t₀ i := Nat.find_spec hex_t
  have ht₀_pos : 0 < t₀ := Nat.pos_of_ne_zero fun h0 ↦ ht₀_nmem (by simpa only [h0, hA0] using hxSG)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero ht₀_pos.ne'
  rw [hk] at ht₀_nmem
  have hk_mem : xStar ∈ A k i := by
    by_contra hnk
    have hlt : k < t₀ := hk ▸ Nat.lt_succ_self k
    exact Nat.lt_le_asymm hlt (Nat.find_min' hex_t hnk)
  obtain ⟨μₓ, hμₓA, hdomₓ⟩ := (hAstep k).2 i xStar hk_mem ht₀_nmem
  have hμₓG : μₓ ∈ ProbabilityMeasure.SupportedOn (G i) := ProbabilityMeasure.supportedOn_mono
    (iterated_stage_subset (fun _ _ h ↦ h.subset) hA0 hAstep k i) hμₓA
  have hdomₓH : MixedStrictDominatesPure H u i μₓ xStar :=
    hdomₓ.mono (fun j _ ↦ hAi j ▸ Set.iInter_subset (fun s ↦ A s j) (k + 1))
      fun j hj ↦ hdom.nonempty_opp hj
  obtain ⟨μ, hμG, hμdom⟩ := exists_mixedStrictDominatesOpp_of_maxWitness (S := G) hHG hHi hxDom
    hμₓG hdomₓH hμStarG hnt fun s hs ↦ ⟨hint μStar hμStarG s hs, hint μₓ hμₓG s hs⟩
  exact hmax μ hμG hμdom

/-- Under $G \mapsto^* H$ on a compact Borel metric strategy set $G_i$, measurable $H_i$,
upper-semicontinuous bounded-below sections, and a weakly dominating deleted extremum
$x^* \in G_i \setminus H_i$, any mixed dominator $\mu' \in \Delta(G_i)$ of $x$ yields an
undominated mixed dominator $\mu^* \in \Delta(H_i)$ of $x$. -/
theorem lemma6_repaired_maxElim {G H : ∀ j, Set (X j)}
    {u : ι → (∀ j, X j) → ℝ} (hiter : IsMixedPureIteratedReduction u G H) {i : ι}
    [MetricSpace (X i)] [BorelSpace (X i)] (hGi : IsCompact (G i)) (hHi : MeasurableSet (H i))
    (husc : ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
      UpperSemicontinuousOn (fun z ↦ u i (Function.update s i z)) (G i))
    (hbelow : ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ H j) →
      BddBelow ((fun z ↦ u i (Function.update s i z)) '' G i))
    (hxMax : (G i \ H i).Nonempty → ∃ xStar ∈ G i \ H i,
      ∀ z ∈ G i \ H i, WeaklyDominatesRel H u i xStar z)
    {μ' : ProbabilityMeasure (X i)} {x : X i} (hμ' : μ' ∈ ProbabilityMeasure.SupportedOn (G i))
    (hdom : MixedStrictDominatesPure H u i μ' x) :
    ∃ μStar ∈ ProbabilityMeasure.SupportedOn (H i),
      (∀ μ ∈ ProbabilityMeasure.SupportedOn (G i), ¬ MixedStrictDominatesOpp H u i μ μStar) ∧
        MixedStrictDominatesPure H u i μStar x :=
  exists_mem_maximal_mixedStrictDominates_of_pureIterated_maxElim hiter hGi hHi husc hbelow hxMax
    (fun _ hν s hs ↦ integrable_of_upperSemicontinuousOn_of_mem_supportedOn hGi
      hGi.isClosed.measurableSet (husc s hs) (hbelow s hs) hν)
    hμ' hdom

/-- On a compact Borel metric strategy set $G_i$ with nonnegative own-upper-semicontinuous payoff
sections on $\prod_j G_j$, if $\Delta(G) \hookrightarrow^* \Delta(H)$ and $\mu' \in \Delta(G_i)$
satisfies $\mu' \succ_H x$, then there exists $\mu^* \in \Delta(H_i)$ undominated in $\Delta(G_i)$
such that $\mu^* \succ_H x$. -/
theorem lemma8_mixed_dufwenberg_stegeman {G H : ∀ j, Set (X j)} {u : ι → (∀ j, X j) → ℝ}
    (hamb : IsMixedAmbIteratedReduction u G H) {i : ι} [MetricSpace (X i)] [BorelSpace (X i)]
    (hGi : IsCompact (G i))
    (hnonneg : ∀ s ∈ Set.pi Set.univ G, 0 ≤ u i s)
    (husc : ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ G j) →
      UpperSemicontinuousOn (fun z ↦ u i (Function.update s i z)) (G i))
    {μ' : ProbabilityMeasure (X i)} {x : X i} (hμ' : μ' ∈ ProbabilityMeasure.SupportedOn (G i))
    (hdom : MixedStrictDominatesPure H u i μ' x) :
    ∃ μStar ∈ ProbabilityMeasure.SupportedOn (H i),
      (∀ μ ∈ ProbabilityMeasure.SupportedOn (G i), ¬ MixedStrictDominatesOpp H u i μ μStar) ∧
        MixedStrictDominatesPure H u i μStar x :=
  lemma6_repaired_ambIterated hamb hGi
    (fun s hs ↦ husc s fun j hj ↦ hamb.subset j (hs j hj))
    (fun _ hs ↦ ⟨0, by
      rintro _ ⟨z, hz, rfl⟩
      exact hnonneg _ fun j _ ↦ by
        by_cases hji : j = i
        · subst hji; simpa only [Function.update_self] using hz
        · simpa only [Function.update_of_ne hji] using hamb.subset j (hs j hji)⟩)
    hμ' hdom

/-- Self-reduction specialization ($H = G$): on a compact Borel metric strategy set $G_i$ with
nonnegative own-upper-semicontinuous payoff sections on $\prod_j G_j$, any mixed dominator
$\mu' \in \Delta(G_i)$ of $x$ relative to $G_{-i}$ yields an undominated mixed dominator
$\mu^* \in \Delta(G_i)$ of $x$. -/
theorem corollary7_self_mixed_dufwenberg_stegeman {G : ∀ j, Set (X j)} {u : ι → (∀ j, X j) → ℝ}
    {i : ι} [MetricSpace (X i)] [BorelSpace (X i)] (hGi : IsCompact (G i))
    (hnonneg : ∀ s ∈ Set.pi Set.univ G, 0 ≤ u i s)
    (husc : ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ G j) →
      UpperSemicontinuousOn (fun z ↦ u i (Function.update s i z)) (G i))
    {μ' : ProbabilityMeasure (X i)} {x : X i} (hμ' : μ' ∈ ProbabilityMeasure.SupportedOn (G i))
    (hdom : MixedStrictDominatesPure G u i μ' x) :
    ∃ μStar ∈ ProbabilityMeasure.SupportedOn (G i),
      (∀ μ ∈ ProbabilityMeasure.SupportedOn (G i), ¬ MixedStrictDominatesOpp G u i μ μStar) ∧
        MixedStrictDominatesPure G u i μStar x :=
  lemma8_mixed_dufwenberg_stegeman (IsMixedAmbIteratedReduction.refl u G) hGi hnonneg husc hμ' hdom

/-- Deleted-extremum variant of the compact upper-semicontinuous mixed Dufwenberg–Stegeman result
under $G \mapsto^* H$, measurable $H_i$, nonnegative own-upper-semicontinuous payoff sections on
$\prod_j G_j$, and a weakly dominating deleted extremum $x^* \in G_i \setminus H_i$. -/
theorem corollary8_maxElim_mixed_dufwenberg_stegeman
    {G H : ∀ j, Set (X j)} {u : ι → (∀ j, X j) → ℝ}
    (hiter : IsMixedPureIteratedReduction u G H) {i : ι} [MetricSpace (X i)] [BorelSpace (X i)]
    (hGi : IsCompact (G i)) (hHi : MeasurableSet (H i))
    (hnonneg : ∀ s ∈ Set.pi Set.univ G, 0 ≤ u i s)
    (husc : ∀ s : ∀ j, X j, (∀ j, j ≠ i → s j ∈ G j) →
      UpperSemicontinuousOn (fun z ↦ u i (Function.update s i z)) (G i))
    (hxMax : (G i \ H i).Nonempty → ∃ xStar ∈ G i \ H i,
      ∀ z ∈ G i \ H i, WeaklyDominatesRel H u i xStar z)
    {μ' : ProbabilityMeasure (X i)} {x : X i} (hμ' : μ' ∈ ProbabilityMeasure.SupportedOn (G i))
    (hdom : MixedStrictDominatesPure H u i μ' x) :
    ∃ μStar ∈ ProbabilityMeasure.SupportedOn (H i),
      (∀ μ ∈ ProbabilityMeasure.SupportedOn (G i), ¬ MixedStrictDominatesOpp H u i μ μStar) ∧
        MixedStrictDominatesPure H u i μStar x :=
  lemma6_repaired_maxElim hiter hGi hHi
    (fun s hs ↦ husc s fun j hj ↦ hiter.subset j (hs j hj))
    (fun _ hs ↦ ⟨0, by
      rintro _ ⟨z, hz, rfl⟩
      exact hnonneg _ fun j _ ↦ by
        by_cases hji : j = i
        · subst hji; simpa only [Function.update_self] using hz
        · simpa only [Function.update_of_ne hji] using hiter.subset j (hs j hji)⟩)
    hxMax hμ' hdom

end MixedDufwenbergStegeman

/-! ### 2. Previous-stage mixed reductions and jointly continuous compact games (Subsection 4.4) -/

section CompactJointlyContinuousMixedReductions

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ j, MeasurableSpace (X j)]

/-- One-step pure-to-mixed reduction relative to the previous strategy sets $G_{-i}$: $H_i \subseteq
G_i$ for all $i$, and every $x \in G_i \setminus H_i$ is strictly dominated relative to $G_{-i}$ by
some $\mu \in \Delta(G_i)$. -/
@[expose] def IsMixedWrtPrevReduction (u : ι → (∀ j, X j) → ℝ) (G H : ∀ i, Set (X i)) : Prop :=
  (∀ i, H i ⊆ G i) ∧ ∀ i, ∀ x ∈ G i, x ∉ H i →
    ∃ μ ∈ ProbabilityMeasure.SupportedOn (G i), MixedStrictDominatesPure G u i μ x
/-- Definitional equality for `IsMixedWrtPrevReduction`. -/
theorem isMixedWrtPrevReduction_def (u : ι → (∀ j, X j) → ℝ) (G H : ∀ i, Set (X i)) :
    IsMixedWrtPrevReduction u G H = ((∀ i, H i ⊆ G i) ∧ ∀ i, ∀ x ∈ G i, x ∉ H i →
      ∃ μ ∈ ProbabilityMeasure.SupportedOn (G i), MixedStrictDominatesPure G u i μ x) := rfl
/-- Logical characterization of `IsMixedWrtPrevReduction`. -/
@[simp, grind =] theorem isMixedWrtPrevReduction_iff {u : ι → (∀ j, X j) → ℝ}
    {G H : ∀ i, Set (X i)} : IsMixedWrtPrevReduction u G H ↔ (∀ i, H i ⊆ G i) ∧
      ∀ i, ∀ x ∈ G i, x ∉ H i →
        ∃ μ ∈ ProbabilityMeasure.SupportedOn (G i), MixedStrictDominatesPure G u i μ x := Iff.rfl
/-- Reflexivity of `IsMixedWrtPrevReduction`. -/
theorem IsMixedWrtPrevReduction.refl (u : ι → (∀ j, X j) → ℝ) (G : ∀ i, Set (X i)) :
    IsMixedWrtPrevReduction u G G := ⟨fun _ ↦ Subset.rfl, fun _ _ hx hnx ↦ (hnx hx).elim⟩
/-- Coordinatewise inclusion extracted from `IsMixedWrtPrevReduction`. -/
theorem IsMixedWrtPrevReduction.subset {u : ι → (∀ j, X j) → ℝ} {G H : ∀ i, Set (X i)}
    (h : IsMixedWrtPrevReduction u G H) (i : ι) : H i ⊆ G i := h.1 i

/-- Fast one-step mixed-dominance reduction operator retaining all pure strategies in $G_i$ not
strictly dominated by any mixed strategy $\mu \in \Delta(G_i)$ relative to $G_{-i}$. -/
noncomputable def fastMixedPureReduction (u : ι → (∀ j, X j) → ℝ) (G : ∀ i, Set (X i))
    (i : ι) : Set (X i) :=
  {x ∈ G i | ∀ μ ∈ ProbabilityMeasure.SupportedOn (G i), ¬ MixedStrictDominatesPure G u i μ x}
/-- Definitional equality for `fastMixedPureReduction`. -/
theorem fastMixedPureReduction_def (u : ι → (∀ j, X j) → ℝ) (G : ∀ i, Set (X i)) (i : ι) :
    fastMixedPureReduction u G i =
      {x ∈ G i | ∀ μ ∈ ProbabilityMeasure.SupportedOn (G i),
        ¬ MixedStrictDominatesPure G u i μ x} := by rfl
/-- Membership characterization for `fastMixedPureReduction`. -/
@[simp, grind =] theorem mem_fastMixedPureReduction_iff {u : ι → (∀ j, X j) → ℝ}
    {G : ∀ i, Set (X i)} {i : ι} {x : X i} : x ∈ fastMixedPureReduction u G i ↔
      x ∈ G i ∧ ∀ μ ∈ ProbabilityMeasure.SupportedOn (G i),
        ¬ MixedStrictDominatesPure G u i μ x := by rfl
/-- `fastMixedPureReduction u G i` is a subset of `G i`. -/
theorem fastMixedPureReduction_subset (u : ι → (∀ j, X j) → ℝ) (G : ∀ i, Set (X i)) (i : ι) :
    fastMixedPureReduction u G i ⊆ G i := fun _ hx ↦ (mem_fastMixedPureReduction_iff.mp hx).1
/-- `fastMixedPureReduction u G` is a valid `IsMixedWrtPrevReduction`. -/
theorem isMixedWrtPrevReduction_fastMixedPureReduction (u : ι → (∀ j, X j) → ℝ)
    (G : ∀ i, Set (X i)) : IsMixedWrtPrevReduction u G (fastMixedPureReduction u G) := by
  refine ⟨fastMixedPureReduction_subset u G, fun i x hxG hnx ↦ ?_⟩
  by_contra hno; push Not at hno
  exact hnx (mem_fastMixedPureReduction_iff.mpr ⟨hxG, hno⟩)

/-- Fast iterated mixed-dominance reduction sequence starting at `G`. -/
noncomputable def fastMixedPureReductionSeq (u : ι → (∀ j, X j) → ℝ) (G : ∀ i, Set (X i)) :
    ℕ → ∀ i, Set (X i)
  | 0 => G
  | t + 1 => fastMixedPureReduction u (fastMixedPureReductionSeq u G t)
/-- Base stage of `fastMixedPureReductionSeq`. -/
@[simp, grind =] theorem fastMixedPureReductionSeq_zero (u : ι → (∀ j, X j) → ℝ)
    (G : ∀ i, Set (X i)) : fastMixedPureReductionSeq u G 0 = G := by rfl
/-- Inductive step of `fastMixedPureReductionSeq`. -/
@[simp, grind =] theorem fastMixedPureReductionSeq_succ (u : ι → (∀ j, X j) → ℝ)
    (G : ∀ i, Set (X i)) (t : ℕ) : fastMixedPureReductionSeq u G (t + 1) =
      fastMixedPureReduction u (fastMixedPureReductionSeq u G t) := by rfl
/-- Every stage `fastMixedPureReductionSeq u G t i` is contained in `G i`. -/
theorem fastMixedPureReductionSeq_subset (u : ι → (∀ j, X j) → ℝ) (G : ∀ i, Set (X i)) (t : ℕ)
    (i : ι) : fastMixedPureReductionSeq u G t i ⊆ G i :=
  iterated_stage_subset (R := IsMixedWrtPrevReduction u) (fun _ _ h ↦ h.subset)
    (fastMixedPureReductionSeq_zero u G)
    (fun s ↦ (fastMixedPureReductionSeq_succ u G s).symm ▸
      isMixedWrtPrevReduction_fastMixedPureReduction u _) t i
/-- `fastMixedPureReductionSeq u G` is antitone in `t`. -/
theorem fastMixedPureReductionSeq_antitone (u : ι → (∀ j, X j) → ℝ) (G : ∀ i, Set (X i))
    {s t : ℕ} (hst : s ≤ t) (i : ι) :
    fastMixedPureReductionSeq u G t i ⊆ fastMixedPureReductionSeq u G s i := by
  induction hst with
  | refl => exact Subset.rfl
  | @step m _ ih =>
    rw [fastMixedPureReductionSeq_succ]
    exact (fastMixedPureReduction_subset u _ i).trans ih

/-- Iterated pure-to-mixed reduction sequence under `IsMixedWrtPrevReduction`. -/
@[expose] def IsMixedWrtPrevIteratedReduction (u : ι → (∀ j, X j) → ℝ)
    (G H : ∀ i, Set (X i)) : Prop :=
  ∃ A : ℕ → ∀ i, Set (X i),
    A 0 = G ∧ (∀ t, IsMixedWrtPrevReduction u (A t) (A (t + 1))) ∧ ∀ i, H i = ⋂ t, A t i
/-- Definitional equality for `IsMixedWrtPrevIteratedReduction`. -/
theorem isMixedWrtPrevIteratedReduction_def (u : ι → (∀ j, X j) → ℝ) (G H : ∀ i, Set (X i)) :
    IsMixedWrtPrevIteratedReduction u G H = (∃ A : ℕ → ∀ i, Set (X i),
      A 0 = G ∧ (∀ t, IsMixedWrtPrevReduction u (A t) (A (t + 1))) ∧
        ∀ i, H i = ⋂ t, A t i) := rfl
/-- Logical characterization of `IsMixedWrtPrevIteratedReduction`. -/
@[simp, grind =] theorem isMixedWrtPrevIteratedReduction_iff {u : ι → (∀ j, X j) → ℝ}
    {G H : ∀ i, Set (X i)} : IsMixedWrtPrevIteratedReduction u G H ↔ ∃ A : ℕ → ∀ i, Set (X i),
      A 0 = G ∧ (∀ t, IsMixedWrtPrevReduction u (A t) (A (t + 1))) ∧
        ∀ i, H i = ⋂ t, A t i := Iff.rfl
/-- Reflexivity of `IsMixedWrtPrevIteratedReduction`. -/
theorem IsMixedWrtPrevIteratedReduction.refl (u : ι → (∀ j, X j) → ℝ) (G : ∀ i, Set (X i)) :
    IsMixedWrtPrevIteratedReduction u G G :=
  ⟨fun _ ↦ G, rfl, fun _ ↦ IsMixedWrtPrevReduction.refl u G, fun _ ↦ (Set.iInter_const _).symm⟩
/-- Coordinatewise inclusion extracted from `IsMixedWrtPrevIteratedReduction`. -/
theorem IsMixedWrtPrevIteratedReduction.subset {u : ι → (∀ j, X j) → ℝ} {G H : ∀ i, Set (X i)}
    (h : IsMixedWrtPrevIteratedReduction u G H) (i : ι) : H i ⊆ G i :=
  let ⟨_, hA0, _, hAi⟩ := h; fun _ hx ↦ hA0 ▸ (Set.mem_iInter.mp (hAi i ▸ hx) 0)

/-- Consistent iterated mixed reduction whose stages all satisfy predicate `P`. -/
@[expose] def IsConsistentMixedWrtPrevIteratedReduction (P : (∀ i, Set (X i)) → Prop)
    (u : ι → (∀ j, X j) → ℝ) (G H : ∀ i, Set (X i)) : Prop :=
  ∃ A : ℕ → ∀ i, Set (X i), A 0 = G ∧ (∀ t, P (A t)) ∧
    (∀ t, IsMixedWrtPrevReduction u (A t) (A (t + 1))) ∧ ∀ i, H i = ⋂ t, A t i
/-- Definitional equality for `IsConsistentMixedWrtPrevIteratedReduction`. -/
theorem isConsistentMixedWrtPrevIteratedReduction_def (P : (∀ i, Set (X i)) → Prop)
    (u : ι → (∀ j, X j) → ℝ) (G H : ∀ i, Set (X i)) :
    IsConsistentMixedWrtPrevIteratedReduction P u G H = (∃ A : ℕ → ∀ i, Set (X i), A 0 = G ∧
      (∀ t, P (A t)) ∧ (∀ t, IsMixedWrtPrevReduction u (A t) (A (t + 1))) ∧
        ∀ i, H i = ⋂ t, A t i) := rfl
/-- Logical characterization of `IsConsistentMixedWrtPrevIteratedReduction`. -/
@[simp, grind =] theorem isConsistentMixedWrtPrevIteratedReduction_iff {P : (∀ i, Set (X i)) → Prop}
    {u : ι → (∀ j, X j) → ℝ} {G H : ∀ i, Set (X i)} :
    IsConsistentMixedWrtPrevIteratedReduction P u G H ↔ ∃ A : ℕ → ∀ i, Set (X i), A 0 = G ∧
      (∀ t, P (A t)) ∧ (∀ t, IsMixedWrtPrevReduction u (A t) (A (t + 1))) ∧
        ∀ i, H i = ⋂ t, A t i := Iff.rfl
/-- Forgetting stage consistency yields `IsMixedWrtPrevIteratedReduction`. -/
theorem IsConsistentMixedWrtPrevIteratedReduction.isMixedWrtPrevIteratedReduction
    {P : (∀ i, Set (X i)) → Prop} {u : ι → (∀ j, X j) → ℝ} {G H : ∀ i, Set (X i)}
    (h : IsConsistentMixedWrtPrevIteratedReduction P u G H) :
    IsMixedWrtPrevIteratedReduction u G H :=
  let ⟨A, hA0, _, hAstep, hAi⟩ := h; ⟨A, hA0, hAstep, hAi⟩
/-- Coordinatewise inclusion extracted from `IsConsistentMixedWrtPrevIteratedReduction`. -/
theorem IsConsistentMixedWrtPrevIteratedReduction.subset {P : (∀ i, Set (X i)) → Prop}
    {u : ι → (∀ j, X j) → ℝ} {G H : ∀ i, Set (X i)}
    (h : IsConsistentMixedWrtPrevIteratedReduction P u G H) (i : ι) : H i ⊆ G i :=
  h.isMixedWrtPrevIteratedReduction.subset i

/-- Maximal iterated `IsMixedWrtPrevReduction` reduction: `H` is an iterated reduction of `G` and
every one-step previous-stage mixed reduction of `H` coincides with `H`. -/
@[expose] def IsMaximalMixedWrtPrevReduction (u : ι → (∀ j, X j) → ℝ)
    (G H : ∀ i, Set (X i)) : Prop :=
  IsMixedWrtPrevIteratedReduction u G H ∧ ∀ H', IsMixedWrtPrevReduction u H H' → H' = H
/-- Definitional equality for `IsMaximalMixedWrtPrevReduction`. -/
theorem isMaximalMixedWrtPrevReduction_def (u : ι → (∀ j, X j) → ℝ) (G H : ∀ i, Set (X i)) :
    IsMaximalMixedWrtPrevReduction u G H = (IsMixedWrtPrevIteratedReduction u G H ∧
      ∀ H', IsMixedWrtPrevReduction u H H' → H' = H) := rfl
/-- Logical characterization of `IsMaximalMixedWrtPrevReduction`. -/
@[simp, grind =] theorem isMaximalMixedWrtPrevReduction_iff {u : ι → (∀ j, X j) → ℝ}
    {G H : ∀ i, Set (X i)} : IsMaximalMixedWrtPrevReduction u G H ↔
      IsMixedWrtPrevIteratedReduction u G H ∧
        ∀ H', IsMixedWrtPrevReduction u H H' → H' = H := Iff.rfl

/-- Characterization of `IsMaximalMixedWrtPrevReduction` by absence of mixed strict dominance on
$H$. -/
theorem isMaximalMixedWrtPrevReduction_iff_no_mixedStrictDominatesPure {u : ι → (∀ j, X j) → ℝ}
    {G H : ∀ i, Set (X i)} : IsMaximalMixedWrtPrevReduction u G H ↔
      IsMixedWrtPrevIteratedReduction u G H ∧
        ∀ i, ∀ μ ∈ ProbabilityMeasure.SupportedOn (H i), ∀ x ∈ H i,
          ¬ MixedStrictDominatesPure H u i μ x := by
  refine ⟨fun ⟨hiter, hmax⟩ ↦ ⟨hiter, fun i μ hμ x hxH hdom ↦ ?_⟩,
    fun ⟨hiter, hno⟩ ↦ ⟨hiter, fun H' hred ↦ funext fun i ↦ Subset.antisymm (hred.1 i) ?_⟩⟩
  · let H' : ∀ j, Set (X j) := Function.update H i (H i \ {x})
    have hred : IsMixedWrtPrevReduction u H H' := ⟨fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp only [H', Function.update_self]; exact Set.sdiff_subset
      · simp only [H', Function.update_of_ne hji, Subset.rfl], fun j y hyH hny ↦ by
      by_cases hji : j = i
      · subst hji; simp only [H', Function.update_self, Set.mem_sdiff, Set.mem_singleton_iff] at hny
        obtain rfl : y = x := by_contra fun hne ↦ hny ⟨hyH, hne⟩
        exact ⟨μ, hμ, hdom⟩
      · simp only [H', Function.update_of_ne hji] at hny; exact (hny hyH).elim⟩
    have heq : H' i = H i := congrFun (hmax H' hred) i
    simp only [H', Function.update_self] at heq; exact (heq.symm.subset hxH).2 rfl
  · intro x hxH; by_contra hnx
    obtain ⟨μ, hμ, hdom⟩ := hred.2 i x hxH hnx; exact hno i μ hμ x hxH hdom

omit [∀ j, MeasurableSpace (X j)] in
private lemma continuous_update_fn [∀ j, TopologicalSpace (X j)] {α : Type*}
    [TopologicalSpace α] (i : ι) {f : α → ∀ j, X j} {g : α → X i}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun a ↦ Function.update (f a) i (g a) :=
  continuous_pi fun j ↦ by
    by_cases hji : j = i
    · subst hji; simpa only [Function.update_self] using hg
    · simp only [Function.update_of_ne hji]; exact (continuous_apply j).comp hf

omit [∀ j, MeasurableSpace (X j)] in
private lemma update_mem_pi {S : ∀ j, Set (X j)} {i : ι} {z : X i} {s : ∀ j, X j}
    (hz : z ∈ S i) (hs : ∀ j, j ≠ i → s j ∈ S j) : Function.update s i z ∈ Set.pi Set.univ S :=
  fun j _ ↦ by
    by_cases hji : j = i
    · subst hji; simpa only [Function.update_self] using hz
    · simpa only [Function.update_of_ne hji] using hs j hji

/-- On compact product strategy sets, integrating a jointly continuous payoff against a supported
probability measure yields a continuous function of pure profiles. -/
theorem continuousOn_mixedPayoffAgainst_of_continuousOn [∀ j, TopologicalSpace (X j)] {i : ι}
    [OpensMeasurableSpace (X i)] {S : ∀ j, Set (X j)} (hS : ∀ j, IsCompact (S j))
    (hSi_meas : MeasurableSet (S i)) {u : ι → (∀ j, X j) → ℝ}
    (hcont : ContinuousOn (u i) (Set.pi Set.univ S)) {μ : ProbabilityMeasure (X i)}
    (hμ : μ ∈ ProbabilityMeasure.SupportedOn (S i)) :
    ContinuousOn (mixedPayoffAgainst u i μ) (Set.pi Set.univ S) := by
  let Ki := ↥(S i); let Kall := ↥(Set.pi Set.univ S)
  have _ : CompactSpace Ki := isCompact_iff_compactSpace.mp (hS i)
  let ν : ProbabilityMeasure Ki := (ProbabilityMeasure.supportedOnEquiv (S i) hSi_meas).symm ⟨μ, hμ⟩
  let f : Ki × Kall → ℝ := fun p ↦ u i (Function.update p.2.1 i p.1.1)
  have hf_cont : Continuous f := hcont.comp_continuous
    (continuous_update_fn i (continuous_subtype_val.comp continuous_snd)
      (continuous_subtype_val.comp continuous_fst))
    fun p ↦ update_mem_pi p.1.2 fun j _ ↦ p.2.2 j trivial
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  intro s₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  let W : Set (Ki × Kall) := {p | |f p - f (p.1, s₀)| < ε / 2}
  have hW_open : IsOpen W := isOpen_lt (continuous_abs.comp
    (hf_cont.sub (hf_cont.comp (continuous_fst.prodMk continuous_const)))) continuous_const
  obtain ⟨U, V, _, hVo, hU_univ, hs₀V, hUV⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton hW_open (show (Set.univ : Set Ki) ×ˢ {s₀} ⊆ W by
      rintro ⟨x, s⟩ ⟨_, rfl⟩; simp [W, half_pos hε])
  refine Filter.mem_of_superset (hVo.mem_nhds (hs₀V (Set.mem_singleton s₀))) fun s hsV ↦ ?_
  have hsec : ∀ t : Kall, Continuous fun x : Ki ↦ f (x, t) := fun t ↦
    hf_cont.comp (continuous_id.prodMk continuous_const)
  have hint_s : Integrable (fun x : Ki ↦ f (x, s)) (ν : Measure Ki) :=
    (hsec s).integrable_probabilityMeasure ν
  have hint_s₀ : Integrable (fun x : Ki ↦ f (x, s₀)) (ν : Measure Ki) :=
    (hsec s₀).integrable_probabilityMeasure ν
  have heq : ∀ t : Kall, mixedPayoffAgainst u i μ t.1 = ∫ x : Ki, f (x, t) ∂(ν : Measure Ki) :=
    fun t ↦ by
      rw [mixedPayoffAgainst_apply]
      exact (ProbabilityMeasure.integral_supportedOnEquiv_symm_eq hSi_meas ⟨μ, hμ⟩
        (fun z ↦ u i (Function.update t.1 i z))).symm
  change dist ((Set.pi Set.univ S).domRestrict (mixedPayoffAgainst u i μ) s)
      ((Set.pi Set.univ S).domRestrict (mixedPayoffAgainst u i μ) s₀) < ε
  rw [Set.domRestrict_apply, Set.domRestrict_apply, Real.dist_eq, heq s, heq s₀,
    ← integral_sub hint_s hint_s₀]
  calc |∫ x : Ki, (f (x, s) - f (x, s₀)) ∂(ν : Measure Ki)|
      ≤ ∫ x : Ki, |f (x, s) - f (x, s₀)| ∂(ν : Measure Ki) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _ : Ki, ε / 2 ∂(ν : Measure Ki) :=
        integral_mono (hint_s.sub hint_s₀).abs (integrable_const _) fun x ↦
          (hUV (Set.mk_mem_prod (hU_univ (Set.mem_univ x)) hsV)).le
    _ = ε / 2 := by simp
    _ < ε := half_lt_self hε

private lemma isOpen_mixedStrictDominatesPure_subtype [∀ j, TopologicalSpace (X j)] {i : ι}
    [OpensMeasurableSpace (X i)] {S H : ∀ j, Set (X j)}
    (hS : ∀ j, IsCompact (S j)) (hSi_meas : MeasurableSet (S i))
    (hHsub : ∀ j, j ≠ i → H j ⊆ S j) (hHcomp : ∀ j, j ≠ i → IsCompact (H j))
    {u : ι → (∀ j, X j) → ℝ} (hcont : ContinuousOn (u i) (Set.pi Set.univ S))
    {μ : ProbabilityMeasure (X i)} (hμ : μ ∈ ProbabilityMeasure.SupportedOn (S i)) :
    IsOpen {q : ↥(S i) | MixedStrictDominatesPure H u i μ q.1} := by
  by_cases hne_opp : ∀ j, j ≠ i → (H j).Nonempty
  · have hμ_cont := continuousOn_mixedPayoffAgainst_of_continuousOn hS hSi_meas hcont hμ
    let Kopp := ∀ j : {j // j ≠ i}, ↥(H j.1)
    have _ : ∀ j : {j // j ≠ i}, CompactSpace ↥(H j.1) := fun j ↦
      isCompact_iff_compactSpace.mp (hHcomp j.1 j.2)
    let combineOpp : X i → Kopp → ∀ j, X j := fun x p j ↦
      if h : j = i then h ▸ x else (p ⟨j, h⟩).1
    have hcomb_cont : Continuous (fun r : ↥(S i) × Kopp ↦ combineOpp r.1.1 r.2) :=
      continuous_pi fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp only [combineOpp, ↓reduceDIte]
          exact continuous_subtype_val.comp continuous_fst
        · have hc : Continuous fun r : ↥(S i) × Kopp ↦ (r.2 ⟨j, hji⟩).1 :=
            continuous_subtype_val.comp
              ((continuous_apply (⟨j, hji⟩ : {k // k ≠ i})).comp continuous_snd)
          simpa only [combineOpp, hji, ↓reduceDIte] using hc
    have hcomb_mem : ∀ (q : ↥(S i)) (p : Kopp), combineOpp q.1 p ∈ Set.pi Set.univ S :=
      fun q p j _ ↦ by
        by_cases hji : j = i
        · subst hji; simpa only [combineOpp, ↓reduceDIte] using q.2
        · simpa only [combineOpp, hji, ↓reduceDIte] using hHsub j hji (p ⟨j, hji⟩).2
    refine isOpen_iff_mem_nhds.mpr fun q₀ hq₀ ↦ ?_
    let g_opp : Kopp → ↥(Set.pi Set.univ S) := fun p ↦ ⟨combineOpp q₀.1 p, hcomb_mem q₀ p⟩
    have hg_cont : Continuous g_opp := Continuous.subtype_mk
      (hcomb_cont.comp (continuous_const.prodMk continuous_id)) _
    let U : Set (↥(S i) × Kopp) :=
      {r | u i (combineOpp r.1.1 r.2) < mixedPayoffAgainst u i μ (g_opp r.2).1}
    have hU_open : IsOpen U := isOpen_lt
      (hcont.comp_continuous hcomb_cont fun r ↦ hcomb_mem r.1 r.2)
      ((continuousOn_iff_continuous_domRestrict.mp hμ_cont).comp (hg_cont.comp continuous_snd))
    obtain ⟨V, _, hVo, _, hq₀V, hW_univ, hVW⟩ := generalized_tube_lemma isCompact_singleton
      isCompact_univ hU_open (show ({q₀} : Set ↥(S i)) ×ˢ (Set.univ : Set Kopp) ⊆ U by
        rintro ⟨q, p⟩ ⟨hq, _⟩
        have hqq₀ : q = q₀ := Set.mem_singleton_iff.mp hq
        subst hqq₀
        have hlt := hq₀.lt_of_mem (s := combineOpp q.1 p) fun j hj ↦ by
          simpa only [combineOpp, hj, ↓reduceDIte] using (p ⟨j, hj⟩).2
        have hupd : Function.update (combineOpp q.1 p) i q.1 = combineOpp q.1 p := by
          ext j; by_cases hji : j = i <;> [subst hji; skip] <;> simp [combineOpp, *]
        simpa only [U, Set.mem_ofPred_eq, hupd, g_opp] using hlt)
    refine Filter.mem_of_superset (hVo.mem_nhds (hq₀V (Set.mem_singleton q₀))) fun q hqV ↦ ?_
    refine mixedStrictDominatesPure_iff.mpr ⟨hne_opp, fun s hs ↦ ?_⟩
    let p : Kopp := fun j ↦ ⟨s j.1, hs j.1 j.2⟩
    have hmemU := hVW (Set.mk_mem_prod hqV (hW_univ (Set.mem_univ p)))
    have hcomb_eq : combineOpp q.1 p = Function.update s i q.1 := by
      ext j; by_cases hji : j = i
      · subst hji; simp [combineOpp]
      · simp [combineOpp, hji, p]
    have hcongr := mixedPayoffAgainst_congr_opp u i μ (s₁ := (g_opp p).1) (s₂ := s)
      fun j hji ↦ by simp [g_opp, combineOpp, hji, p]
    have hmemlt : u i (combineOpp q.1 p) < mixedPayoffAgainst u i μ (g_opp p).1 := hmemU
    rwa [hcomb_eq, hcongr] at hmemlt
  · rw [show {q : ↥(S i) | MixedStrictDominatesPure H u i μ q.1} = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun _ hdom ↦ hne_opp fun j hj ↦ hdom.nonempty_opp hj]
    exact isOpen_empty

/-- One step of `fastMixedPureReduction` preserves compactness on compact Hausdorff spaces with
jointly continuous payoffs. -/
theorem isCompact_fastMixedPureReduction_of_continuousOn [∀ j, TopologicalSpace (X j)] {i : ι}
    [T2Space (X i)] [OpensMeasurableSpace (X i)]
    {S : ∀ j, Set (X j)} (hS : ∀ j, IsCompact (S j)) {u : ι → (∀ j, X j) → ℝ}
    (hcont : ContinuousOn (u i) (Set.pi Set.univ S)) :
    IsCompact (fastMixedPureReduction u S i) := by
  have _ : CompactSpace ↥(S i) := isCompact_iff_compactSpace.mp (hS i)
  have hSi_meas : MeasurableSet (S i) := (hS i).isClosed.measurableSet
  have hcl : IsClosed {q : ↥(S i) | q.1 ∈ fastMixedPureReduction u S i} := by
    rw [← isOpen_compl_iff]
    have hEq : ({q : ↥(S i) | q.1 ∈ fastMixedPureReduction u S i}ᶜ : Set ↥(S i)) =
        ⋃ μ : ↥(ProbabilityMeasure.SupportedOn (S i)),
          {q : ↥(S i) | MixedStrictDominatesPure S u i μ.1 q.1} := by
      ext q
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, mem_fastMixedPureReduction_iff, q.2,
        true_and, not_forall, not_not, Set.mem_iUnion, Subtype.exists, exists_prop]
    rw [hEq]
    exact isOpen_iUnion fun μ ↦ isOpen_mixedStrictDominatesPure_subtype hS hSi_meas
      (fun _ _ ↦ Subset.rfl) (fun j _ ↦ hS j) hcont μ.2
  have himg : Subtype.val '' {q : ↥(S i) | q.1 ∈ fastMixedPureReduction u S i} =
      fastMixedPureReduction u S i :=
    Set.ext fun x ↦ ⟨fun ⟨_, hx, hax⟩ ↦ hax ▸ hx,
      fun hx ↦ ⟨⟨x, fastMixedPureReduction_subset u S i hx⟩, hx, rfl⟩⟩
  exact himg ▸ hcl.isCompact.image continuous_subtype_val

private lemma exists_mixedStrictDominatesOpp_of_compact_cover
    [∀ j, MetricSpace (X j)] [∀ j, BorelSpace (X j)] {i : ι}
    {S H : ∀ j, Set (X j)} {u : ι → (∀ j, X j) → ℝ} (hS : ∀ j, IsCompact (S j))
    (hcont : ContinuousOn (u i) (Set.pi Set.univ S))
    (hHsub : ∀ j, H j ⊆ S j) (hHcomp : ∀ j, j ≠ i → IsCompact (H j))
    (hHne : ∀ j, j ≠ i → (H j).Nonempty)
    {T : Set (X i)} (hTS : T ⊆ S i) (hT_closed : IsClosed T)
    (hred : ∀ x ∈ S i, x ∉ T →
      ∃ μ ∈ ProbabilityMeasure.SupportedOn (S i), MixedStrictDominatesPure H u i μ x)
    {m : ProbabilityMeasure (X i)} (hmS : m ∈ ProbabilityMeasure.SupportedOn (S i))
    (hmT : m ∉ ProbabilityMeasure.SupportedOn T) :
    ∃ μ ∈ ProbabilityMeasure.SupportedOn (S i), MixedStrictDominatesOpp H u i μ m := by
  classical
  have hSi_closed : IsClosed (S i) := (hS i).isClosed
  have hSi_meas : MeasurableSet (S i) := hSi_closed.measurableSet
  have hT_meas : MeasurableSet T := hT_closed.measurableSet
  let K := ↥(S i); have _ : CompactSpace K := isCompact_iff_compactSpace.mp (hS i)
  let U : ↥(ProbabilityMeasure.SupportedOn (S i)) → Set K :=
    fun μ ↦ {q : K | MixedStrictDominatesPure H u i μ.1 q.1}
  have hU_open : ∀ μ, IsOpen (U μ) := fun μ ↦
    isOpen_mixedStrictDominatesPure_subtype hS hSi_meas (fun j _ ↦ hHsub j) hHcomp hcont μ.2
  obtain ⟨T₀, hT₀_count, hT₀_eq⟩ := TopologicalSpace.isOpen_iUnion_countable U hU_open
  have hST_ne : (S i \ T).Nonempty := by
    by_contra hemp; apply hmT; rw [ProbabilityMeasure.mem_supportedOn_iff]
    exact measure_mono_null (fun x hx ↦ by by_contra hm; exact hemp ⟨x, not_not.mp hm, hx⟩)
      (ProbabilityMeasure.mem_supportedOn_iff.mp hmS)
  have hT₀_ne : T₀.Nonempty := by
    obtain ⟨x₀, hx₀S, hx₀T⟩ := hST_ne; obtain ⟨μ₀, hμ₀S, hdom₀⟩ := hred x₀ hx₀S hx₀T
    have hmem : (⟨x₀, hx₀S⟩ : K) ∈ ⋃ μ ∈ T₀, U μ := by
      rw [hT₀_eq]; exact Set.mem_iUnion.mpr ⟨⟨μ₀, hμ₀S⟩, hdom₀⟩
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨μ, hμT₀, _⟩ := hmem; exact ⟨μ, hμT₀⟩
  obtain ⟨seq, hseq_eq⟩ := hT₀_count.exists_eq_range hT₀_ne
  let V : ℕ → Set (X i) := fun n ↦ (S i \ T) ∩ ((Subtype.val : K → X i) '' U (seq n))
  have hV_meas : ∀ n, MeasurableSet (V n) := fun n ↦ (hSi_meas.diff hT_meas).inter
    ((MeasurableEmbedding.subtype_coe hSi_meas).measurableSet_image.mpr
      (hU_open (seq n)).measurableSet)
  let E : ℕ → Set (X i) := disjointed V
  have hE_meas : ∀ n, MeasurableSet (E n) := MeasurableSet.disjointed hV_meas
  have hE_disj : Pairwise (Function.onFun Disjoint E) := disjoint_disjointed V
  have hE_iUnion : (⋃ n, E n) = S i \ T := by
    rw [iUnion_disjointed]
    refine Set.Subset.antisymm (Set.iUnion_subset fun _ ↦ Set.inter_subset_left)
      fun x ⟨hxS, hxT⟩ ↦ by
        obtain ⟨μ, hμS, hdom⟩ := hred x hxS hxT
        have hmem : (⟨x, hxS⟩ : K) ∈ ⋃ μ ∈ T₀, U μ := by
          rw [hT₀_eq]; exact Set.mem_iUnion.mpr ⟨⟨μ, hμS⟩, hdom⟩
        simp only [Set.mem_iUnion, exists_prop] at hmem
        obtain ⟨μ, hμT₀, hq⟩ := hmem
        rw [hseq_eq] at hμT₀; obtain ⟨n, rfl⟩ := hμT₀
        exact Set.mem_iUnion.mpr ⟨n, ⟨⟨hxS, hxT⟩, ⟨x, hxS⟩, hq, rfl⟩⟩
  let M : Measure (X i) := (m : Measure (X i)).restrict T +
    Measure.sum fun n ↦ ((m : Measure (X i)) (E n)) • ((seq n).1 : Measure (X i))
  have hm_compl_T : 0 < (m : Measure (X i)) (S i \ T) := by
    have hm_ne0 : (m : Measure (X i)) Tᶜ ≠ 0 := by
      simpa [ProbabilityMeasure.mem_supportedOn_iff] using hmT
    have hdiff : (m : Measure (X i)) (S i \ T) = (m : Measure (X i)) Tᶜ := by
      have h1 : (m : Measure (X i)) (Tᶜ ∩ (S i)ᶜ) = 0 :=
        measure_mono_null Set.inter_subset_right (ProbabilityMeasure.mem_supportedOn_iff.mp hmS)
      have h2 : Tᶜ = (S i \ T) ∪ (Tᶜ ∩ (S i)ᶜ) := by
        ext x
        simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
        tauto
      have hdisj2 : Disjoint (S i \ T) (Tᶜ ∩ (S i)ᶜ) :=
        Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.2 hx₁.1
      rw [h2, measure_union hdisj2 (hT_meas.compl.inter hSi_meas.compl), h1, add_zero]
    exact hdiff ▸ pos_iff_ne_zero.mpr hm_ne0
  have htsum_E : ∑' n, (m : Measure (X i)) (E n) = (m : Measure (X i)) (S i \ T) := by
    rw [← hE_iUnion, measure_iUnion hE_disj hE_meas]
  have hMuniv : M Set.univ = 1 := by
    simp only [M, add_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Measure.sum_apply _ MeasurableSet.univ, smul_apply, smul_eq_mul, measure_univ, mul_one,
      htsum_E]
    have hdisj : Disjoint T (S i \ T) := Set.disjoint_left.mpr fun _ hxT hx ↦ hx.2 hxT
    rw [← measure_union hdisj (hSi_meas.diff hT_meas), Set.union_sdiff_cancel hTS]
    exact (ProbabilityMeasure.mem_supportedOn_iff_measure_eq_one hSi_meas).mp hmS
  let μ : ProbabilityMeasure (X i) := ⟨M, ⟨hMuniv⟩⟩
  have hμS : μ ∈ ProbabilityMeasure.SupportedOn (S i) := by
    rw [ProbabilityMeasure.mem_supportedOn_iff]; change M (S i)ᶜ = 0
    have h1 : (m : Measure (X i)).restrict T (S i)ᶜ = 0 :=
      le_antisymm ((measure_mono (Set.compl_subset_compl.mpr hTS)).trans_eq (by
        rw [Measure.restrict_apply hT_meas.compl, Set.compl_inter_self, measure_empty])) bot_le
    simp only [M, add_apply, h1, zero_add, Measure.sum_apply _ hSi_meas.compl, smul_apply,
      smul_eq_mul, ProbabilityMeasure.mem_supportedOn_iff.mp (seq _).2, mul_zero, tsum_zero]
  refine ⟨μ, hμS, mixedStrictDominatesOpp_iff.mpr ⟨hHne, fun p hp ↦ ?_⟩⟩
  let _ : IsProbabilityMeasure M := ⟨hMuniv⟩
  let f : X i → ℝ := (S i).piecewise (fun z ↦ u i (Function.update p i z)) 0
  have hpS : ∀ j, j ≠ i → p j ∈ S j := fun j hj ↦ hHsub j (hp j hj)
  have hf_contOn : ContinuousOn (fun z ↦ u i (Function.update p i z)) (S i) :=
    hcont.comp (continuous_update_fn i continuous_const continuous_id).continuousOn
      fun z hz ↦ update_mem_pi hz hpS
  have hf_meas : Measurable f := hf_contOn.measurable_piecewise continuousOn_const hSi_meas
  have hf_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |f z| ≤ C := by
    obtain ⟨C, hC⟩ := ((hS i).image_of_continuousOn hf_contOn.abs).bddAbove
    refine ⟨max C 0, le_max_right _ _, fun z ↦ ?_⟩
    by_cases hz : z ∈ S i
    · simpa [f, hz] using (hC ⟨z, hz, rfl⟩).trans (le_max_left C 0)
    · simp [f, hz]
  obtain ⟨C, _, hC⟩ := hf_bdd
  have hf_int : ∀ (ν : Measure (X i)) [IsFiniteMeasure ν], Integrable f ν := fun ν _ ↦
    Integrable.of_bound hf_meas.aestronglyMeasurable C (Filter.Eventually.of_forall fun z ↦ by
      simpa only [Real.norm_eq_abs] using hC z)
  have hf_eq_payoff : ∀ ν ∈ ProbabilityMeasure.SupportedOn (S i),
      ∫ z, f z ∂(ν : Measure (X i)) = mixedPayoffAgainst u i ν p := fun ν hν ↦ by
    rw [mixedPayoffAgainst_apply]
    exact integral_congr_ae (by
      filter_upwards [mem_ae_iff.mpr (ProbabilityMeasure.mem_supportedOn_iff.mp hν)] with z hz
      simp [f, hz])
  have hm_split : (m : Measure (X i)) =
      (m : Measure (X i)).restrict T + Measure.sum fun n ↦ (m : Measure (X i)).restrict (E n) := by
    conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem (s := S i)
      (mem_ae_iff.mpr (ProbabilityMeasure.mem_supportedOn_iff.mp hmS))]
    have hdisj3 : Disjoint T (S i \ T) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1
    rw [← Set.union_sdiff_cancel hTS, Measure.restrict_union hdisj3 (hSi_meas.diff hT_meas),
      ← hE_iUnion, Measure.restrict_iUnion hE_disj hE_meas]
  have hf_sum_m : Integrable f (Measure.sum fun n ↦ (m : Measure (X i)).restrict (E n)) := by
    have _ : IsFiniteMeasure (Measure.sum fun n ↦ (m : Measure (X i)).restrict (E n)) :=
      ⟨by rw [← Measure.restrict_iUnion hE_disj hE_meas]; exact measure_lt_top _ _⟩
    exact hf_int _
  have hf_sum_M : Integrable f
      (Measure.sum fun n ↦ ((m : Measure (X i)) (E n)) • ((seq n).1 : Measure (X i))) := by
    have _ : IsFiniteMeasure
        (Measure.sum fun n ↦ ((m : Measure (X i)) (E n)) • ((seq n).1 : Measure (X i))) := by
      refine ⟨by simp only [Measure.sum_apply _ MeasurableSet.univ, smul_apply, smul_eq_mul,
        measure_univ, mul_one, htsum_E]; exact measure_lt_top _ _⟩
    exact hf_int _
  have hm_eq : mixedPayoffAgainst u i m p = ∫ z, f z ∂((m : Measure (X i)).restrict T) +
      ∑' n, ∫ z, f z ∂((m : Measure (X i)).restrict (E n)) := by
    rw [← hf_eq_payoff m hmS]; nth_rw 1 [hm_split]
    rw [integral_add_measure (hf_int _) hf_sum_m, (hasSum_integral_measure hf_sum_m).tsum_eq]
  have hμ_eq : mixedPayoffAgainst u i μ p = ∫ z, f z ∂((m : Measure (X i)).restrict T) +
      ∑' n, ((m : Measure (X i)) (E n)).toReal * mixedPayoffAgainst u i (seq n).1 p := by
    rw [← hf_eq_payoff μ hμS]; change ∫ z, f z ∂M = _
    rw [integral_add_measure (hf_int _) hf_sum_M, ← (hasSum_integral_measure hf_sum_M).tsum_eq]
    congr 1; refine tsum_congr fun n ↦ ?_
    rw [integral_smul_measure, smul_eq_mul, hf_eq_payoff _ (seq n).2]
  have hsum_m : Summable fun n ↦ ∫ z, f z ∂((m : Measure (X i)).restrict (E n)) :=
    (hasSum_integral_measure hf_sum_m).summable
  have hsum_μ : Summable fun n ↦
      ((m : Measure (X i)) (E n)).toReal * mixedPayoffAgainst u i (seq n).1 p := by
    have h_eq : (fun n ↦ ((m : Measure (X i)) (E n)).toReal *
          mixedPayoffAgainst u i (seq n).1 p) = fun n ↦ ∫ z, f z ∂(((m : Measure (X i)) (E n)) •
            ((seq n).1 : Measure (X i))) := funext fun n ↦ by
      rw [integral_smul_measure, smul_eq_mul, hf_eq_payoff _ (seq n).2]
    rw [h_eq]; exact (hasSum_integral_measure hf_sum_M).summable
  have hle_term : ∀ n, ∫ z, f z ∂((m : Measure (X i)).restrict (E n)) ≤
      ((m : Measure (X i)) (E n)).toReal * mixedPayoffAgainst u i (seq n).1 p := fun n ↦ by
    have hae : ∀ᵐ z ∂((m : Measure (X i)).restrict (E n)),
        f z ≤ mixedPayoffAgainst u i (seq n).1 p := by
      filter_upwards [ae_restrict_mem (hE_meas n)] with z hzE
      have hzV := disjointed_subset V n hzE
      obtain ⟨⟨x, hxS⟩, hdom, rfl⟩ := hzV.2
      simpa only [f, Set.piecewise_eq_of_mem _ _ _ hxS] using (hdom.lt_of_mem hp).le
    exact (integral_mono_ae (hf_int _) (integrable_const _) hae).trans_eq (by
      simp [integral_const, Measure.restrict_apply MeasurableSet.univ, Measure.real])
  have hex_n₀ : ∃ n₀, 0 < (m : Measure (X i)) (E n₀) := by
    by_contra hno; push Not at hno; simp only [nonpos_iff_eq_zero] at hno
    rw [tsum_congr hno, tsum_zero] at htsum_E; exact hm_compl_T.ne' htsum_E.symm
  obtain ⟨n₀, hn₀⟩ := hex_n₀
  have hlt_n₀ : ∫ z, f z ∂((m : Measure (X i)).restrict (E n₀)) <
      ((m : Measure (X i)) (E n₀)).toReal * mixedPayoffAgainst u i (seq n₀).1 p := by
    let g := fun z ↦ mixedPayoffAgainst u i (seq n₀).1 p - f z
    have hgn : 0 < ∫ z, g z ∂((m : Measure (X i)).restrict (E n₀)) := by
      have hae_pos : ∀ᵐ z ∂((m : Measure (X i)).restrict (E n₀)), 0 < g z := by
        filter_upwards [ae_restrict_mem (hE_meas n₀)] with z hzE
        have hzV := disjointed_subset V n₀ hzE
        obtain ⟨⟨x, hxS⟩, hdom, rfl⟩ := hzV.2
        simpa only [g, f, Set.piecewise_eq_of_mem _ _ _ hxS] using sub_pos.mpr (hdom.lt_of_mem hp)
      rw [integral_pos_iff_support_of_nonneg_ae (hae_pos.mono fun _ h ↦ h.le)
        ((integrable_const _).sub (hf_int _))]
      have hnull : ((m : Measure (X i)).restrict (E n₀)) (Function.support g)ᶜ = 0 :=
        measure_mono_null (s := (Function.support g)ᶜ) (t := {z | ¬ 0 < g z})
          (fun _ hz hpos ↦ hz (ne_of_gt hpos)) (ae_iff.mp hae_pos)
      refine pos_iff_ne_zero.mpr fun hzero ↦ ?_
      have hle : (m : Measure (X i)) (E n₀) ≤ ((m : Measure (X i)).restrict (E n₀))
          (Function.support g) + ((m : Measure (X i)).restrict (E n₀)) (Function.support g)ᶜ := by
        have h1 : (m : Measure (X i)) (E n₀) = ((m : Measure (X i)).restrict (E n₀)) Set.univ := by
          simp [Measure.restrict_apply MeasurableSet.univ]
        rw [h1, ← Set.union_compl_self (Function.support g)]; exact measure_union_le _ _
      rw [hzero, hnull, zero_add] at hle; exact absurd hle (not_le_of_gt hn₀)
    have hsub : ∫ z, g z ∂((m : Measure (X i)).restrict (E n₀)) =
        ((m : Measure (X i)) (E n₀)).toReal * mixedPayoffAgainst u i (seq n₀).1 p -
          ∫ z, f z ∂((m : Measure (X i)).restrict (E n₀)) := by
      rw [integral_sub (integrable_const _) (hf_int _)]
      simp [integral_const, Measure.restrict_apply MeasurableSet.univ, Measure.real]
    linarith
  have htsum_lt : ∑' n, ∫ z, f z ∂((m : Measure (X i)).restrict (E n)) <
      ∑' n, ((m : Measure (X i)) (E n)).toReal * mixedPayoffAgainst u i (seq n).1 p := by
    have hdiff_pos : 0 < ∑' n, (((m : Measure (X i)) (E n)).toReal *
        mixedPayoffAgainst u i (seq n).1 p - ∫ z, f z ∂((m : Measure (X i)).restrict (E n))) :=
      (sub_pos.mpr hlt_n₀).trans_le ((hsum_μ.sub hsum_m).le_tsum n₀ fun n _ ↦ sub_nonneg.mpr
        (hle_term n))
    rw [hsum_μ.tsum_sub hsum_m] at hdiff_pos; linarith
  linarith

/-- One step of `fastMixedPureReduction` preserves nonemptiness on compact Borel metric spaces with
jointly continuous payoffs. -/
theorem nonempty_fastMixedPureReduction_of_continuousOn
    [∀ j, MetricSpace (X j)] [∀ j, BorelSpace (X j)] {i : ι}
    {S : ∀ j, Set (X j)} (hS : ∀ j, IsCompact (S j)) (hne : ∀ j, (S j).Nonempty)
    {u : ι → (∀ j, X j) → ℝ} (hcont : ContinuousOn (u i) (Set.pi Set.univ S)) :
    (fastMixedPureReduction u S i).Nonempty := by
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hred : ∀ x ∈ S i, x ∉ (∅ : Set (X i)) →
      ∃ μ ∈ ProbabilityMeasure.SupportedOn (S i), MixedStrictDominatesPure S u i μ x :=
    fun x hxS _ ↦ (isMixedWrtPrevReduction_fastMixedPureReduction u S).2 i x hxS (by simp [hemp])
  obtain ⟨x₀, hx₀⟩ := hne i; obtain ⟨μ₀, hμ₀S, hdom₀⟩ := hred x₀ hx₀ (Set.notMem_empty _)
  obtain ⟨μStar, hμStarS, hmax, _⟩ :=
    exists_maximal_mixedStrictDominatesPure_of_isCompact_of_upperSemicontinuousOn (hS i)
      (fun s hs ↦ (hcont.comp (continuous_update_fn i continuous_const continuous_id).continuousOn
        fun z hz ↦ update_mem_pi hz hs).upperSemicontinuousOn)
      (fun s hs ↦ ((hS i).image_of_continuousOn (hcont.comp
        (continuous_update_fn i continuous_const continuous_id).continuousOn
        fun z hz ↦ update_mem_pi hz hs)).bddBelow)
      hμ₀S hdom₀
  have hμStar_not_empty : μStar ∉ ProbabilityMeasure.SupportedOn (∅ : Set (X i)) := by
    rw [ProbabilityMeasure.supportedOn_empty]; exact Set.notMem_empty _
  obtain ⟨μ, hμS, hμdom⟩ := exists_mixedStrictDominatesOpp_of_compact_cover hS hcont
    (fun _ ↦ Subset.rfl) (fun j _ ↦ hS j) (fun j _ ↦ hne j) (Set.empty_subset _) isClosed_empty
    hred hμStarS hμStar_not_empty
  exact hmax μ hμS hμdom

private lemma fastMixedPureReductionSeq_invariants_of_continuousOn
    [∀ j, MetricSpace (X j)] [∀ j, BorelSpace (X j)] {G : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} (hG : ∀ j, IsCompact (G j)) (hne : ∀ j, (G j).Nonempty)
    (hcont : ∀ i, ContinuousOn (u i) (Set.pi Set.univ G)) :
    ∀ t i, IsClosed (fastMixedPureReductionSeq u G t i) ∧
      IsCompact (fastMixedPureReductionSeq u G t i) ∧
      (fastMixedPureReductionSeq u G t i).Nonempty := fun t ↦ by
  induction t with
  | zero => intro i; rw [fastMixedPureReductionSeq_zero]; exact ⟨(hG i).isClosed, hG i, hne i⟩
  | succ t ih =>
    intro i
    rw [fastMixedPureReductionSeq_succ]
    have hcomp_t : ∀ j, IsCompact (fastMixedPureReductionSeq u G t j) := fun j ↦ (ih j).2.1
    have hne_t : ∀ j, (fastMixedPureReductionSeq u G t j).Nonempty := fun j ↦ (ih j).2.2
    have hcont_t := (hcont i).mono (Set.pi_mono fun j _ ↦ fastMixedPureReductionSeq_subset u G t j)
    have hkc := isCompact_fastMixedPureReduction_of_continuousOn hcomp_t hcont_t
    exact ⟨hkc.isClosed, hkc, nonempty_fastMixedPureReduction_of_continuousOn hcomp_t hne_t hcont_t⟩

/-- Every stage `fastMixedPureReductionSeq u G t i` is compact. -/
theorem isCompact_fastMixedPureReductionSeq_of_continuousOn
    [∀ j, MetricSpace (X j)] [∀ j, BorelSpace (X j)] {G : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} (hG : ∀ j, IsCompact (G j)) (hne : ∀ j, (G j).Nonempty)
    (hcont : ∀ i, ContinuousOn (u i) (Set.pi Set.univ G)) (t : ℕ) (i : ι) :
    IsCompact (fastMixedPureReductionSeq u G t i) :=
  (fastMixedPureReductionSeq_invariants_of_continuousOn hG hne hcont t i).2.1

/-- Every stage `fastMixedPureReductionSeq u G t i` is nonempty. -/
theorem nonempty_fastMixedPureReductionSeq_of_continuousOn
    [∀ j, MetricSpace (X j)] [∀ j, BorelSpace (X j)] {G : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} (hG : ∀ j, IsCompact (G j)) (hne : ∀ j, (G j).Nonempty)
    (hcont : ∀ i, ContinuousOn (u i) (Set.pi Set.univ G)) (t : ℕ) (i : ι) :
    (fastMixedPureReductionSeq u G t i).Nonempty :=
  (fastMixedPureReductionSeq_invariants_of_continuousOn hG hne hcont t i).2.2

/-- The intersection limit `⋂ t, fastMixedPureReductionSeq u G t i` is compact. -/
theorem isCompact_iInter_fastMixedPureReductionSeq_of_continuousOn
    [∀ j, MetricSpace (X j)] [∀ j, BorelSpace (X j)] {G : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} (hG : ∀ j, IsCompact (G j)) (hne : ∀ j, (G j).Nonempty)
    (hcont : ∀ i, ContinuousOn (u i) (Set.pi Set.univ G)) (i : ι) :
    IsCompact (⋂ t, fastMixedPureReductionSeq u G t i) :=
  (hG i).of_isClosed_subset (isClosed_iInter fun t ↦
    (fastMixedPureReductionSeq_invariants_of_continuousOn hG hne hcont t i).1)
    ((Set.iInter_subset (fun t ↦ fastMixedPureReductionSeq u G t i) 0).trans_eq
      (congrFun (fastMixedPureReductionSeq_zero u G) i))

/-- The intersection limit `⋂ t, fastMixedPureReductionSeq u G t i` is nonempty. -/
theorem nonempty_iInter_fastMixedPureReductionSeq_of_continuousOn
    [∀ j, MetricSpace (X j)] [∀ j, BorelSpace (X j)] {G : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} (hG : ∀ j, IsCompact (G j)) (hne : ∀ j, (G j).Nonempty)
    (hcont : ∀ i, ContinuousOn (u i) (Set.pi Set.univ G)) (i : ι) :
    (⋂ t, fastMixedPureReductionSeq u G t i).Nonempty :=
  let hinv := fastMixedPureReductionSeq_invariants_of_continuousOn hG hne hcont
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun t ↦ fastMixedPureReductionSeq u G t i)
    (fun t ↦ by
      rw [fastMixedPureReductionSeq_succ]
      exact fastMixedPureReduction_subset u _ i)
    (fun t ↦ (hinv t i).2.2) (by rw [fastMixedPureReductionSeq_zero]; exact hG i)
    fun t ↦ (hinv t i).1

/-- The limit of `fastMixedPureReductionSeq u G` is a maximal `IsMixedWrtPrevReduction` reduction.
-/
theorem isMaximalMixedWrtPrevReduction_iInter_fastMixedPureReductionSeq_of_continuousOn
    [∀ j, MetricSpace (X j)] [∀ j, BorelSpace (X j)] {G : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} (hG : ∀ j, IsCompact (G j)) (hne : ∀ j, (G j).Nonempty)
    (hcont : ∀ i, ContinuousOn (u i) (Set.pi Set.univ G)) :
    IsMaximalMixedWrtPrevReduction u G (fun i ↦ ⋂ t, fastMixedPureReductionSeq u G t i) := by
  let H : ∀ i, Set (X i) := fun i ↦ ⋂ t, fastMixedPureReductionSeq u G t i
  have hiter : IsMixedWrtPrevIteratedReduction u G H := ⟨fastMixedPureReductionSeq u G,
    fastMixedPureReductionSeq_zero u G,
    fun t ↦ by
      rw [fastMixedPureReductionSeq_succ]
      exact isMixedWrtPrevReduction_fastMixedPureReduction u _,
    fun _ ↦ rfl⟩
  rw [isMaximalMixedWrtPrevReduction_iff_no_mixedStrictDominatesPure]
  refine ⟨hiter, fun i μ hμ x hxH hdom ↦ ?_⟩
  let K := ↥(Set.pi Set.univ G)
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_univ_pi hG)
  have hinv := fastMixedPureReductionSeq_invariants_of_continuousOn hG hne hcont
  have hμG : μ ∈ ProbabilityMeasure.SupportedOn (G i) :=
    ProbabilityMeasure.supportedOn_mono (hiter.subset i) hμ
  have hμ_cont := continuousOn_mixedPayoffAgainst_of_continuousOn hG (hG i).isClosed.measurableSet
    (hcont i) hμG
  let W : Set K := {q | u i (Function.update q.1 i x) < mixedPayoffAgainst u i μ q.1}
  have hW_open : IsOpen W := isOpen_lt
    ((hcont i).comp_continuous (continuous_update_fn i continuous_subtype_val continuous_const)
      fun q ↦ update_mem_pi (hiter.subset i hxH) fun j _ ↦ q.2 j trivial)
    (continuousOn_iff_continuous_domRestrict.mp hμ_cont)
  let C : ℕ → Set K := fun t ↦
    ⋂ j : ι, (fun q : K ↦ q.1 j) ⁻¹' fastMixedPureReductionSeq u G t j
  let F : ℕ → Set K := fun t ↦ C t ∩ Wᶜ
  have hF_empty : (⋂ t, F t) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun q hq ↦
    (Set.mem_iInter.mp hq 0).2 (hdom.lt_of_mem fun j _ ↦
      Set.mem_iInter.mpr fun t ↦ Set.mem_iInter.mp (Set.mem_iInter.mp hq t).1 j)
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subfamily_closed F
    (fun t ↦ (isClosed_iInter fun j ↦ (hinv t j).1.preimage
      ((continuous_apply j).comp continuous_subtype_val)).inter hW_open.isClosed_compl)
    (Set.disjoint_left.mpr fun q _ hq ↦ by rw [hF_empty] at hq; exact hq)
  let t₀ : ℕ := T.sup id
  have hF_anti : Antitone F := antitone_nat_of_succ_le fun t q hq ↦
    ⟨Set.mem_iInter.mpr fun j ↦ by
      have hqj := Set.mem_iInter.mp hq.1 j
      rw [Set.mem_preimage, fastMixedPureReductionSeq_succ] at hqj
      exact fastMixedPureReduction_subset u _ j hqj, hq.2⟩
  have hFt₀_empty : F t₀ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun q hq ↦
    Set.disjoint_left.mp hT (Set.mem_univ q)
      (Set.mem_iInter₂.mpr fun t ht ↦ hF_anti (Finset.le_sup (f := id) ht) hq)
  have hμ_t₀ : μ ∈ ProbabilityMeasure.SupportedOn (fastMixedPureReductionSeq u G t₀ i) :=
    ProbabilityMeasure.supportedOn_mono
      (Set.iInter_subset (fun t ↦ fastMixedPureReductionSeq u G t i) t₀) hμ
  have hx_succ : x ∈ fastMixedPureReduction u (fastMixedPureReductionSeq u G t₀) i := by
    have hmem := Set.mem_iInter.mp hxH (t₀ + 1)
    rwa [fastMixedPureReductionSeq_succ] at hmem
  refine (mem_fastMixedPureReduction_iff.mp hx_succ).2 μ hμ_t₀
    (mixedStrictDominatesPure_iff.mpr ⟨fun j _ ↦ (hinv t₀ j).2.2, fun s hs ↦ ?_⟩)
  obtain ⟨y₀, hy₀H⟩ := nonempty_iInter_fastMixedPureReductionSeq_of_continuousOn hG hne hcont i
  let s' : ∀ j, X j := Function.update s i y₀
  have hs'K : s' ∈ Set.pi Set.univ G := update_mem_pi (hiter.subset i hy₀H) fun j hj ↦
    fastMixedPureReductionSeq_subset u G t₀ j (hs j hj)
  have hs'C : (⟨s', hs'K⟩ : K) ∈ C t₀ := Set.mem_iInter.mpr fun j ↦ by
    by_cases hji : j = i
    · subst hji; simpa only [Set.mem_preimage, s', Function.update_self]
        using Set.mem_iInter.mp hy₀H t₀
    · simpa only [Set.mem_preimage, s', Function.update_of_ne hji] using hs j hji
  have hs'W : (⟨s', hs'K⟩ : K) ∈ W := by
    by_contra hns'W
    have hmemF : (⟨s', hs'K⟩ : K) ∈ F t₀ := ⟨hs'C, hns'W⟩; rw [hFt₀_empty] at hmemF; exact hmemF
  have hcongr := mixedPayoffAgainst_congr_opp u i μ (s₁ := s') (s₂ := s)
    fun j hji ↦ Function.update_of_ne hji _ _
  have hs'lt : u i (Function.update s' i x) < mixedPayoffAgainst u i μ s' := hs'W
  dsimp only [s'] at hs'lt
  rwa [Function.update_idem, hcongr] at hs'lt

private lemma iInter_fastMixedPureReductionSeq_subset_aux
    [∀ j, MetricSpace (X j)] [∀ j, BorelSpace (X j)] {G H : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} (hG : ∀ j, IsCompact (G j)) (hne : ∀ j, (G j).Nonempty)
    (hcont : ∀ i, ContinuousOn (u i) (Set.pi Set.univ G))
    (hiter : IsMixedWrtPrevIteratedReduction u G H) (i : ι) :
    (⋂ t, fastMixedPureReductionSeq u G t i) ⊆ H i := by
  let M : ∀ i, Set (X i) := fun i ↦ ⋂ t, fastMixedPureReductionSeq u G t i
  have hM_max := isMaximalMixedWrtPrevReduction_iInter_fastMixedPureReductionSeq_of_continuousOn
    hG hne hcont
  have hM_no := (isMaximalMixedWrtPrevReduction_iff_no_mixedStrictDominatesPure.mp hM_max).2
  have hM_ne : ∀ j, (M j).Nonempty :=
    nonempty_iInter_fastMixedPureReductionSeq_of_continuousOn hG hne hcont
  have hinv := fastMixedPureReductionSeq_invariants_of_continuousOn hG hne hcont
  obtain ⟨B, hB0, hBstep, hBi⟩ := hiter
  have hsub_s : ∀ s i, M i ⊆ B s i := fun s ↦ by
    induction s with
    | zero => rw [hB0]; exact fun i ↦ hM_max.1.subset i
    | succ s ih =>
      intro i x hxM; by_contra hnx
      obtain ⟨μ, hμBs, hdom⟩ := (hBstep s).2 i x (ih i hxM) hnx
      have hμG : μ ∈ ProbabilityMeasure.SupportedOn (G i) :=
        ProbabilityMeasure.supportedOn_mono
          (iterated_stage_subset (fun _ _ h ↦ h.subset) hB0 hBstep s i) hμBs
      have hdomM : MixedStrictDominatesPure M u i μ x :=
        hdom.mono (fun j _ ↦ ih j) fun j _ ↦ hM_ne j
      obtain ⟨μStar, hμStarG, hmax, hdomStar⟩ :=
        exists_maximal_mixedStrictDominatesPure_of_isCompact_of_upperSemicontinuousOn (hG i)
          (fun s hs ↦ ((hcont i).comp (continuous_update_fn i continuous_const
            continuous_id).continuousOn fun z hz ↦ update_mem_pi hz fun j hj ↦
              hM_max.1.subset j (hs j hj)).upperSemicontinuousOn)
          (fun s hs ↦ ((hG i).image_of_continuousOn ((hcont i).comp (continuous_update_fn i
            continuous_const continuous_id).continuousOn fun z hz ↦ update_mem_pi hz fun j hj ↦
              hM_max.1.subset j (hs j hj))).bddBelow)
          hμG hdomM
      have hμ_t : ∀ t, μStar ∈ ProbabilityMeasure.SupportedOn (fastMixedPureReductionSeq u G t i) :=
        fun t ↦ by
          induction t with
          | zero => simpa only [fastMixedPureReductionSeq_zero] using hμStarG
          | succ t iht =>
            by_contra hnt
            rw [fastMixedPureReductionSeq_succ] at hnt
            have hcont_t := (hcont i).mono (Set.pi_mono fun j _ ↦
              fastMixedPureReductionSeq_subset u G t j)
            have hclosed_succ :
                IsClosed (fastMixedPureReduction u (fastMixedPureReductionSeq u G t) i) := by
              have hc := (hinv (t + 1) i).1
              rwa [fastMixedPureReductionSeq_succ] at hc
            obtain ⟨ν, hνt, hνdom⟩ := exists_mixedStrictDominatesOpp_of_compact_cover
              (fun j ↦ (hinv t j).2.1) hcont_t (fun _ ↦ Subset.rfl) (fun j _ ↦ (hinv t j).2.1)
              (fun j _ ↦ (hinv t j).2.2) (fastMixedPureReduction_subset u _ i) hclosed_succ
              (fun z hz hnz ↦ (isMixedWrtPrevReduction_fastMixedPureReduction u _).2 i z hz hnz)
              iht hnt
            exact hmax ν (ProbabilityMeasure.supportedOn_mono
              (fastMixedPureReductionSeq_subset u G t i) hνt)
              (hνdom.mono
                (fun j _ ↦ Set.iInter_subset (fun r ↦ fastMixedPureReductionSeq u G r j) t)
                fun j _ ↦ hM_ne j)
      have hμStarM : μStar ∈ ProbabilityMeasure.SupportedOn (M i) := by
        rw [← ProbabilityMeasure.supportedOn_iInter]; exact Set.mem_iInter.mpr hμ_t
      exact hM_no i μStar hμStarM x hxM hdomStar
  exact hBi i ▸ Set.subset_iInter fun s ↦ hsub_s s i

private lemma eq_iInter_fastMixedPureReductionSeq_of_isCompact_of_isMaximal
    [∀ j, MetricSpace (X j)] [∀ j, BorelSpace (X j)] {G H : ∀ i, Set (X i)}
    {u : ι → (∀ j, X j) → ℝ} (hG : ∀ j, IsCompact (G j)) (hne : ∀ j, (G j).Nonempty)
    (hcont : ∀ i, ContinuousOn (u i) (Set.pi Set.univ G))
    (hH_comp : ∀ i, IsCompact (H i)) (hH_max : IsMaximalMixedWrtPrevReduction u G H) :
    H = fun i ↦ ⋂ t, fastMixedPureReductionSeq u G t i := by
  have hM_sub : ∀ i, (⋂ t, fastMixedPureReductionSeq u G t i) ⊆ H i :=
    iInter_fastMixedPureReductionSeq_subset_aux hG hne hcont hH_max.1
  have hH_ne : ∀ i, (H i).Nonempty := fun i ↦
    let ⟨y, hy⟩ := nonempty_iInter_fastMixedPureReductionSeq_of_continuousOn hG hne hcont i
    ⟨y, hM_sub i hy⟩
  have hH_no := (isMaximalMixedWrtPrevReduction_iff_no_mixedStrictDominatesPure.mp hH_max).2
  have hH_sub : ∀ t i, H i ⊆ fastMixedPureReductionSeq u G t i := fun t ↦ by
    induction t with
    | zero => intro i; rw [fastMixedPureReductionSeq_zero]; exact hH_max.1.subset i
    | succ t ih =>
      intro i x hxH; by_contra hnx
      rw [fastMixedPureReductionSeq_succ] at hnx
      obtain ⟨μ, hμt, hdom⟩ := (isMixedWrtPrevReduction_fastMixedPureReduction u _).2 i x
        (ih i hxH) hnx
      have hμG : μ ∈ ProbabilityMeasure.SupportedOn (G i) :=
        ProbabilityMeasure.supportedOn_mono (fastMixedPureReductionSeq_subset u G t i) hμt
      have hdomH : MixedStrictDominatesPure H u i μ x :=
        hdom.mono (fun j _ ↦ ih j) fun j _ ↦ hH_ne j
      obtain ⟨μStar, hμStarG, hmax, hdomStar⟩ :=
        exists_maximal_mixedStrictDominatesPure_of_isCompact_of_upperSemicontinuousOn (hG i)
          (fun s hs ↦ ((hcont i).comp (continuous_update_fn i continuous_const
            continuous_id).continuousOn fun z hz ↦ update_mem_pi hz fun j hj ↦
              hH_max.1.subset j (hs j hj)).upperSemicontinuousOn)
          (fun s hs ↦ ((hG i).image_of_continuousOn ((hcont i).comp (continuous_update_fn i
            continuous_const continuous_id).continuousOn fun z hz ↦ update_mem_pi hz fun j hj ↦
              hH_max.1.subset j (hs j hj))).bddBelow)
          hμG hdomH
      have hμStarH : μStar ∈ ProbabilityMeasure.SupportedOn (H i) := by
        by_contra hnt
        obtain ⟨B, hB0, hBstep, hBi⟩ := hH_max.1
        have hredGH : ∀ z ∈ G i, z ∉ H i →
            ∃ ν ∈ ProbabilityMeasure.SupportedOn (G i), MixedStrictDominatesPure H u i ν z := by
          classical
          intro z hzG hnz
          have hex_s : ∃ s, z ∉ B s i := by
            by_contra hall; push Not at hall; exact hnz (hBi i ▸ Set.mem_iInter.mpr hall)
          let s₀ := Nat.find hex_s
          have hs₀_nmem : z ∉ B s₀ i := Nat.find_spec hex_s
          have hs₀_pos : 0 < s₀ :=
            Nat.pos_of_ne_zero fun h0 ↦ hs₀_nmem (by simpa only [h0, hB0] using hzG)
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hs₀_pos.ne'
          have hk' : s₀ = k + 1 := hk
          have hk_nmem : z ∉ B (k + 1) i := hk' ▸ hs₀_nmem
          have hk_mem : z ∈ B k i := by
            by_contra hnk; have hlt : k < s₀ := hk ▸ Nat.lt_succ_self k
            exact Nat.lt_le_asymm hlt (Nat.find_min' hex_s hnk)
          obtain ⟨ν, hνBk, hνdom⟩ := (hBstep k).2 i z hk_mem hk_nmem
          refine ⟨ν, ProbabilityMeasure.supportedOn_mono
            (iterated_stage_subset (fun _ _ h ↦ h.subset) hB0 hBstep k i) hνBk,
            hνdom.mono (fun j _ ↦ hBi j ▸ Set.iInter_subset (fun r ↦ B r j) k)
              fun j _ ↦ hH_ne j⟩
        obtain ⟨ν, hνG, hνdom⟩ := exists_mixedStrictDominatesOpp_of_compact_cover hG (hcont i)
          hH_max.1.subset (fun j _ ↦ hH_comp j) (fun j _ ↦ hH_ne j) (hH_max.1.subset i)
          (hH_comp i).isClosed hredGH hμStarG hnt
        exact hmax ν hνG hνdom
      exact hH_no i μStar hμStarH x hxH hdomStar
  exact funext fun i ↦ Subset.antisymm (Set.subset_iInter fun t ↦ hH_sub t i) (hM_sub i)

/-- A compact Borel metric game with nonempty strategy sets and jointly continuous payoffs admits a
nonempty, compact, jointly continuous (hence own-upper-semicontinuous) maximal iterated
previous-stage mixed reduction `M`. -/
theorem theorem11_repaired_existence [∀ j, MetricSpace (X j)] [∀ j, BorelSpace (X j)]
    {G : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    (hG : ∀ j, IsCompact (G j)) (hne : ∀ j, (G j).Nonempty)
    (hcont : ∀ i, ContinuousOn (u i) (Set.pi Set.univ G)) :
    ∃ M : ∀ i, Set (X i),
      (∀ i, IsCompact (M i) ∧ (M i).Nonempty) ∧
      IsMaximalMixedWrtPrevReduction u G M ∧
      (∀ i, ContinuousOn (u i) (Set.pi Set.univ M)) :=
  let M : ∀ i, Set (X i) := fun i ↦ ⋂ t, fastMixedPureReductionSeq u G t i
  have hMmax := isMaximalMixedWrtPrevReduction_iInter_fastMixedPureReductionSeq_of_continuousOn
    hG hne hcont
  ⟨M,
    fun i ↦ ⟨isCompact_iInter_fastMixedPureReductionSeq_of_continuousOn hG hne hcont i,
      nonempty_iInter_fastMixedPureReductionSeq_of_continuousOn hG hne hcont i⟩,
    hMmax,
    fun i ↦ (hcont i).mono (Set.pi_mono fun j _ ↦ hMmax.1.subset j)⟩

/-- On a compact Borel metric game with nonempty strategy sets and jointly continuous payoffs, the
fast previous-stage mixed reduction limit is contained in every iterated previous-stage mixed
reduction `H` of `G` (ensuring every such `H` is nonempty). -/
theorem theorem11_repaired_inclusion [∀ j, MetricSpace (X j)] [∀ j, BorelSpace (X j)]
    {G H : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    (hG : ∀ j, IsCompact (G j)) (hne : ∀ j, (G j).Nonempty)
    (hcont : ∀ i, ContinuousOn (u i) (Set.pi Set.univ G))
    (hiter : IsMixedWrtPrevIteratedReduction u G H) (i : ι) :
    (⋂ t, fastMixedPureReductionSeq u G t i) ⊆ H i :=
  iInter_fastMixedPureReductionSeq_subset_aux hG hne hcont hiter i

/-- On a compact Borel metric game with nonempty strategy sets and jointly continuous payoffs,
there exists a unique compact maximal iterated previous-stage mixed reduction `M`. -/
theorem theorem11_repaired_existsUnique [∀ j, MetricSpace (X j)] [∀ j, BorelSpace (X j)]
    {G : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    (hG : ∀ j, IsCompact (G j)) (hne : ∀ j, (G j).Nonempty)
    (hcont : ∀ i, ContinuousOn (u i) (Set.pi Set.univ G)) :
    ∃! M : ∀ i, Set (X i),
      (∀ i, IsCompact (M i)) ∧ IsMaximalMixedWrtPrevReduction u G M :=
  ⟨fun i ↦ ⋂ t, fastMixedPureReductionSeq u G t i,
    ⟨isCompact_iInter_fastMixedPureReductionSeq_of_continuousOn hG hne hcont,
      isMaximalMixedWrtPrevReduction_iInter_fastMixedPureReductionSeq_of_continuousOn hG hne hcont⟩,
    fun _ ⟨hH_comp, hH_max⟩ ↦
      eq_iInter_fastMixedPureReductionSeq_of_isCompact_of_isMaximal hG hne hcont hH_comp hH_max⟩

/-- On a compact Borel metric game with nonempty strategy sets and jointly continuous payoffs,
there exists a unique maximal compact-stage consistent iterated previous-stage mixed reduction `M`.
-/
theorem theorem11_repaired_consistent [∀ j, MetricSpace (X j)] [∀ j, BorelSpace (X j)]
    {G : ∀ i, Set (X i)} {u : ι → (∀ j, X j) → ℝ}
    (hG : ∀ j, IsCompact (G j)) (hne : ∀ j, (G j).Nonempty)
    (hcont : ∀ i, ContinuousOn (u i) (Set.pi Set.univ G)) :
    ∃! M : ∀ i, Set (X i),
      IsConsistentMixedWrtPrevIteratedReduction (fun S ↦ ∀ j, IsCompact (S j)) u G M ∧
      ∀ H', IsMixedWrtPrevReduction u M H' → H' = M := by
  let M : ∀ i, Set (X i) := fun i ↦ ⋂ t, fastMixedPureReductionSeq u G t i
  have hconsM : IsConsistentMixedWrtPrevIteratedReduction
      (fun S ↦ ∀ j, IsCompact (S j)) u G M :=
    ⟨fastMixedPureReductionSeq u G, fastMixedPureReductionSeq_zero u G,
      fun t j ↦ isCompact_fastMixedPureReductionSeq_of_continuousOn hG hne hcont t j,
      fun t ↦ by
        rw [fastMixedPureReductionSeq_succ]
        exact isMixedWrtPrevReduction_fastMixedPureReduction u _,
      fun _ ↦ rfl⟩
  have hmaxM := isMaximalMixedWrtPrevReduction_iInter_fastMixedPureReductionSeq_of_continuousOn
    hG hne hcont
  refine ⟨M, ⟨hconsM, hmaxM.2⟩, fun H ⟨⟨B, hB0, hBcomp, hBstep, hBi⟩, hHmax⟩ ↦ ?_⟩
  have hH_comp : ∀ j, IsCompact (H j) := fun j ↦
    (hG j).of_isClosed_subset (hBi j ▸ isClosed_iInter fun t ↦ (hBcomp t j).isClosed)
      (hBi j ▸ hB0 ▸ Set.iInter_subset (fun t ↦ B t j) 0)
  exact eq_iInter_fastMixedPureReductionSeq_of_isCompact_of_isMaximal hG hne hcont hH_comp
    ⟨⟨B, hB0, hBstep, hBi⟩, hHmax⟩

end CompactJointlyContinuousMixedReductions

/-! ### 3. Concrete non-vacuity and separation witnesses -/

section ConcreteWitnesses

/-- Finite discrete $3 \times 2$ witness for mixed-only dominance: `halfZeroOneMeasure` strictly
dominates action `2` of player `0` while no pure strategy does, and the finite mixed
Dufwenberg–Stegeman result produces an undominated mixed dominator in `Δ(mixedOnlyG 0)`. -/
theorem mixedOnlyWitness_lemma7 :
    (∀ y : Fin 3, ¬ StrictDominatesRel mixedOnlyG mixedOnlyDomPayoff 0 y 2) ∧
      ∃ μStar ∈ ProbabilityMeasure.SupportedOn (mixedOnlyG 0),
        (∀ μ ∈ ProbabilityMeasure.SupportedOn (mixedOnlyG 0),
          ¬ MixedStrictDominatesOpp mixedOnlyG mixedOnlyDomPayoff 0 μ μStar) ∧
          MixedStrictDominatesPure mixedOnlyG mixedOnlyDomPayoff 0 μStar 2 :=
  ⟨not_strictDominatesRel_mixedOnly_two,
    lemma7_finite_mixed_dufwenberg_stegeman
      (IsMixedPureIteratedReduction.refl mixedOnlyDomPayoff mixedOnlyG)
      halfZeroOneMeasure_mem_supportedOn_mixedOnlyG
      mixedStrictDominatesPure_halfZeroOne_two⟩

/-- Payoff profile on `[0, 1]^2` returning `s 0` for player `0` and `-(s 1 - s 0)^2` for player
`1`, witnessing two-step fast elimination and unique compact maximal previous-stage mixed
reduction. -/
def compactIntervalQuadPayoff (i : Fin 2) (s : Fin 2 → ℝ) : ℝ :=
  if i = 0 then s 0 else -((s 1 - s 0) ^ 2)

/-- Definitional equality for `compactIntervalQuadPayoff`. -/
theorem compactIntervalQuadPayoff_def (i : Fin 2) (s : Fin 2 → ℝ) :
    compactIntervalQuadPayoff i s = if i = 0 then s 0 else -((s 1 - s 0) ^ 2) := by rfl

/-- Pointwise evaluation formula for `compactIntervalQuadPayoff`. -/
@[simp, grind =] theorem compactIntervalQuadPayoff_apply (i : Fin 2) (s : Fin 2 → ℝ) :
    compactIntervalQuadPayoff i s = if i = 0 then s 0 else -((s 1 - s 0) ^ 2) := by rfl

private lemma compactIntervalQuadPayoff_continuousOn (i : Fin 2) :
    ContinuousOn (compactIntervalQuadPayoff i)
      (Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
  rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) i with rfl | rfl
  · have h0 : compactIntervalQuadPayoff 0 = fun s ↦ s 0 := funext fun s ↦ by simp
    rw [h0]; exact (continuous_apply 0).continuousOn
  · have h1 : compactIntervalQuadPayoff 1 = fun s ↦ -((s 1 - s 0) ^ 2) := funext fun s ↦ by simp
    rw [h1]; exact (((continuous_apply 1).sub (continuous_apply 0)).pow 2).neg.continuousOn

private lemma compactIntervalQuadPayoff_fast_one :
    fastMixedPureReduction compactIntervalQuadPayoff (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) =
      fun i ↦ if i = 0 then ({1} : Set ℝ) else Set.Icc (0 : ℝ) 1 := by
  funext i; ext x; rw [mem_fastMixedPureReduction_iff]
  rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) i with rfl | rfl
  · simp only [↓reduceIte, Set.mem_singleton_iff, Set.mem_Icc]
    refine ⟨fun ⟨⟨_, hx1⟩, hnd⟩ ↦ by_contra fun hne1 ↦
        hnd (diracProba 1)
          (ProbabilityMeasure.diracProba_mem_supportedOn_iff'.mpr ⟨zero_le_one, le_rfl⟩)
          (mixedStrictDominatesPure_iff.mpr ⟨fun _ _ ↦ ⟨0, le_rfl, zero_le_one⟩, fun s _ ↦ ?_⟩),
      ?_⟩
    · rw [mixedPayoffAgainst_diracProba]
      simp [lt_of_le_of_ne hx1 hne1]
    · rintro rfl
      refine ⟨⟨zero_le_one, le_rfl⟩, fun μ hμ hdom ↦ ?_⟩
      have hlt := hdom.lt_of_mem (s := fun _ ↦ 0) fun _ _ ↦ ⟨le_rfl, zero_le_one⟩
      have hint_le : mixedPayoffAgainst compactIntervalQuadPayoff 0 μ (fun _ ↦ 0) ≤ 1 := by
        rw [mixedPayoffAgainst_apply]
        have hae : ∀ᵐ z ∂(μ : Measure ℝ),
            compactIntervalQuadPayoff 0 (Function.update (fun _ : Fin 2 ↦ (0 : ℝ)) 0 z) ≤ 1 := by
          filter_upwards [mem_ae_iff.mpr (ProbabilityMeasure.mem_supportedOn_iff.mp hμ)] with z hz
          simpa using hz.2
        have hint_f : Integrable (fun z ↦ compactIntervalQuadPayoff 0
            (Function.update (fun _ : Fin 2 ↦ (0 : ℝ)) 0 z)) (μ : Measure ℝ) := by
          have heq : (fun z ↦ compactIntervalQuadPayoff 0
              (Function.update (fun _ : Fin 2 ↦ (0 : ℝ)) 0 z)) = id := by
            ext z; simp
          rw [heq, ← Measure.restrict_eq_self_of_ae_mem (s := Set.Icc (0 : ℝ) 1)
            (mem_ae_iff.mpr (ProbabilityMeasure.mem_supportedOn_iff.mp hμ))]
          exact continuousOn_id.integrableOn_compact isCompact_Icc
        exact (integral_mono_ae hint_f (integrable_const _) hae).trans_eq (by simp)
      simp only [compactIntervalQuadPayoff_apply, ↓reduceIte, Function.update_self] at hlt
      linarith
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
    refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun μ _ hdom ↦ ?_⟩⟩
    have hlt := hdom.lt_of_mem (s := fun _ ↦ x) fun _ _ ↦ hx
    have hint_nonpos :
        mixedPayoffAgainst compactIntervalQuadPayoff 1 μ (fun _ ↦ x) ≤ 0 := by
      rw [mixedPayoffAgainst_apply]
      exact integral_nonpos fun z ↦ show compactIntervalQuadPayoff 1
        (Function.update (fun _ : Fin 2 ↦ x) 1 z) ≤ 0 by
        simp only [compactIntervalQuadPayoff_apply, one_ne_zero, ↓reduceIte, neg_nonpos]
        exact sq_nonneg _
    simp only [compactIntervalQuadPayoff_apply, one_ne_zero, ↓reduceIte, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, neg_zero] at hlt
    linarith

/-- Compact interval `[0, 1]^2` witness: one fast previous-stage step reduces `[0, 1]^2` to
`{1} × [0, 1]`, and `[0, 1]^2` admits a unique compact maximal previous-stage mixed reduction. -/
theorem compactIntervalWitness_theorem11 :
    fastMixedPureReduction compactIntervalQuadPayoff (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) =
        (fun i ↦ if i = 0 then ({1} : Set ℝ) else Set.Icc (0 : ℝ) 1) ∧
      (∃! M : Fin 2 → Set ℝ, (∀ i, IsCompact (M i)) ∧
        IsMaximalMixedWrtPrevReduction compactIntervalQuadPayoff
          (fun _ ↦ Set.Icc (0 : ℝ) 1) M) :=
  ⟨compactIntervalQuadPayoff_fast_one,
    theorem11_repaired_existsUnique (fun _ ↦ isCompact_Icc)
      (fun _ ↦ ⟨0, le_rfl, zero_le_one⟩) compactIntervalQuadPayoff_continuousOn⟩

end ConcreteWitnesses

end Papers.arxiv_1303_6991

end
