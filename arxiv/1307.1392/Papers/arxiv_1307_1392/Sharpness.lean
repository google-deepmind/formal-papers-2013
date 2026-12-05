module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. N. Davtyan, R. R. Kamalian, "An
   inequality for the number of vertices with an interval spectrum in edge labelings of regular
   graphs", arXiv:1307.1392v1, https://arxiv.org/abs/1307.1392. Original paper copyright (c) 2013
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1307_1392.MainBounds

import Mathlib.Tactic.FinCases

/-!
# Non-Vacuity and Sharpness Witnesses for Regular and Cubic Interval-Spectrum Bounds

Explicit finite regular graph constructions certifying joint satisfiability, sharpness, and strict
component-count sensitivity of the Davtyan--Kamalian upper bounds (`arXiv:1307.1392v1`):

1. **Cubic sharpness on $K_4$ (`⊤ : SimpleGraph (Fin 4)`)**: an explicit bijective `[1, 6]` edge
   labeling `cubicSharpLabeling` of the complete graph $K_4$ achieving
   $|V_{\mathrm{int}}(K_4, \varphi)| = 2 = \lfloor (3 \cdot 4 - 2 \cdot 1) / 4 \rfloor =
   \lfloor (3 \cdot 4 - 2) / 4 \rfloor$, with $\eta(K_4[V_{\mathrm{int}}]) = 1$, simultaneously
   attaining equality in the main theorem and all three corollaries while exhibiting both interval
   and non-interval vertex spectra.
2. **Multi-component sharpness on $K_3 \sqcup K_3$ (`twoTrianglesGraph` on `Fin 6`)**: an explicit
   bijective `[1, 6]` edge labeling `twoTrianglesLabeling` of the $2$-regular disjoint union of two
   triangles with $|V_{\mathrm{int}}| = 4$ and $\eta = 2$ connected components, attaining exact
   equality $4 = \lfloor (2 \cdot 6 - 2 \cdot 2) / (2 \cdot (2 - 1)) \rfloor$ in the
   component-sensitive main bound while strictly separating it from the component-independent bound
   $\lfloor (2 \cdot 6 - 2) / (2 \cdot (2 - 1)) \rfloor = 5$.

## Main declarations

- `Papers.«arxiv-1307.1392».cubicSharpLabeling`: bijective `[1, 6]` edge labeling of
  `⊤ : SimpleGraph (Fin 4)` attaining `|V_int| = 2` and `η = 1`.
- `Papers.«arxiv-1307.1392».cubic_sharpness_witness`: joint non-vacuity and simultaneous equality
  witness for the path-forest proposition, main theorem, and cubic corollaries on $K_4$.
- `Papers.«arxiv-1307.1392».twoTrianglesGraph` and
  `Papers.«arxiv-1307.1392».twoTrianglesLabeling`: $2$-regular graph $K_3 \sqcup K_3$ on `Fin 6`
  and bijective `[1, 6]` edge labeling with `|V_int| = 4` and `η = 2`.
- `Papers.«arxiv-1307.1392».two_component_sharpness_and_strict_improvement`: multi-component
  equality and strict separation witness between the component-dependent and component-independent
  regular bounds.

## Source correspondence

- `main.tex`, lines 122--200: concrete domain-object instantiation and
  sharpness verification for Proposition 1, Theorem 1, and Corollaries 1--3.
-/

public section

namespace Papers.arxiv_1307_1392

open SimpleGraph

/-! ### Helper for Finite Surjective `[1, m]` Edge Labelings -/

private lemma isBijectiveEdgeLabeling_of_mapsTo_of_surjOn {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} (hm : G.edgeFinset.card = m)
    {φ : G.EdgeLabeling ℕ}
    (hmaps : ∀ e : G.edgeSet, φ e ∈ Set.Icc 1 m)
    (hsurj : ∀ k ∈ Set.Icc 1 m, ∃ e : G.edgeSet, φ e = k) :
    G.IsBijectiveEdgeLabeling φ := by
  classical
  have hncard : G.edgeSet.ncard = m := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset, hm]
  rw [SimpleGraph.isBijectiveEdgeLabeling_iff, hncard]
  have hMaps : Set.MapsTo φ Set.univ (Set.Icc 1 m) := fun e _ ↦ hmaps e
  have hSurj : Set.SurjOn φ Set.univ (Set.Icc 1 m) := by
    intro k hk
    obtain ⟨e, he⟩ := hsurj k hk
    exact ⟨e, Set.mem_univ e, he⟩
  refine ⟨hMaps, ?_, hSurj⟩
  let φFn : G.edgeSet → ℕ := φ
  have himg : (Finset.univ : Finset G.edgeSet).image φFn = Finset.Icc 1 m := by
    ext k
    rw [Finset.mem_image, Finset.mem_Icc]
    exact ⟨fun ⟨e, _, he⟩ ↦ he ▸ hmaps e, fun hk ↦ by
      obtain ⟨e, he⟩ := hsurj k hk
      exact ⟨e, Finset.mem_univ e, he⟩⟩
  have hcard_dom : (Finset.univ : Finset G.edgeSet).card = m := by
    rw [Finset.card_univ, ← G.edgeFinset_card, hm]
  have hcard_img :
      ((Finset.univ : Finset G.edgeSet).image φFn).card =
        (Finset.univ : Finset G.edgeSet).card := by
    rw [himg, Nat.card_Icc, hcard_dom]
    omega
  have hinj_fin : Set.InjOn φFn ↑(Finset.univ : Finset G.edgeSet) :=
    Finset.injOn_of_card_image_eq hcard_img
  simpa [φFn] using hinj_fin

/-! ### 1. Cubic Sharpness Witness on $K_4$ (`⊤ : SimpleGraph (Fin 4)`) -/

private def cubicEdgeVal (u v : Fin 4) : ℕ :=
  let a := min u.1 v.1
  let b := max u.1 v.1
  if a = 0 ∧ b = 1 then 3
  else if a = 0 ∧ b = 2 then 1
  else if a = 0 ∧ b = 3 then 2
  else if a = 1 ∧ b = 2 then 4
  else if a = 1 ∧ b = 3 then 5
  else 6

private lemma cubicEdgeVal_symm (u v : Fin 4) : cubicEdgeVal u v = cubicEdgeVal v u := by
  fin_cases u <;> fin_cases v <;> rfl

/-- Explicit edge labeling of the cubic complete graph `⊤ : SimpleGraph (Fin 4)` assigning
`{0, 1} ↦ 3`, `{0, 2} ↦ 1`, `{0, 3} ↦ 2`, `{1, 2} ↦ 4`, `{1, 3} ↦ 5`, and `{2, 3} ↦ 6`. -/
def cubicSharpLabeling : (⊤ : SimpleGraph (Fin 4)).EdgeLabeling ℕ :=
  fun e ↦ Sym2.lift ⟨cubicEdgeVal, cubicEdgeVal_symm⟩ e.1

private lemma cubicSharpLabeling_get (u v : Fin 4)
    (h : (⊤ : SimpleGraph (Fin 4)).Adj u v) :
    cubicSharpLabeling.get u v h = cubicEdgeVal u v := rfl

/-- The complete graph on `Fin 4` is cubic (`3`-regular) with minimum degree `3`. -/
theorem isRegularOfDegree_three_completeGraph_fin4 :
    (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 ∧
      3 = (⊤ : SimpleGraph (Fin 4)).minDegree := by
  have hreg : (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 := by
    intro v
    fin_cases v <;> decide
  exact ⟨hreg, hreg.minDegree_eq.symm⟩

/-- `cubicSharpLabeling` is a bijective `[1, 6]` edge labeling of `⊤ : SimpleGraph (Fin 4)`. -/
theorem isBijectiveEdgeLabeling_cubicSharpLabeling :
    (⊤ : SimpleGraph (Fin 4)).IsBijectiveEdgeLabeling cubicSharpLabeling := by
  refine isBijectiveEdgeLabeling_of_mapsTo_of_surjOn (m := 6) (by decide) ?_ ?_
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := (⊤ : SimpleGraph (Fin 4)).mem_edgeSet.mp he
      change cubicEdgeVal u v ∈ Set.Icc 1 6
      rw [Set.mem_Icc]
      fin_cases u <;> fin_cases v <;> simp_all [cubicEdgeVal]
  · rintro k ⟨h1, h6⟩
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨s(0, 2), by decide⟩, rfl⟩
    · exact ⟨⟨s(0, 3), by decide⟩, rfl⟩
    · exact ⟨⟨s(0, 1), by decide⟩, rfl⟩
    · exact ⟨⟨s(1, 2), by decide⟩, rfl⟩
    · exact ⟨⟨s(1, 3), by decide⟩, rfl⟩
    · exact ⟨⟨s(2, 3), by decide⟩, rfl⟩

private lemma incidentColorSet_cubicSharpLabeling_zero :
    cubicSharpLabeling.incidentColorSet (0 : Fin 4) = Set.Icc 1 3 := by
  ext c
  rw [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [cubicSharpLabeling_get]
    fin_cases u <;> simp_all [cubicEdgeVal]
  · intro ⟨h1, h3⟩
    rcases (by omega : c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨3, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩

private lemma incidentColorSet_cubicSharpLabeling_one :
    cubicSharpLabeling.incidentColorSet (1 : Fin 4) = Set.Icc 3 5 := by
  ext c
  rw [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [cubicSharpLabeling_get]
    fin_cases u <;> simp_all [cubicEdgeVal]
  · intro ⟨h3, h5⟩
    rcases (by omega : c = 3 ∨ c = 4 ∨ c = 5) with rfl | rfl | rfl
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨3, by decide, rfl⟩

private lemma not_isIntervalSet_cubicSharpLabeling_two :
    ¬ IsIntervalSet (cubicSharpLabeling.incidentColorSet (2 : Fin 4)) := by
  intro hInt
  have h1 : 1 ∈ cubicSharpLabeling.incidentColorSet (2 : Fin 4) := ⟨0, by decide, rfl⟩
  have h4 : 4 ∈ cubicSharpLabeling.incidentColorSet (2 : Fin 4) := ⟨1, by decide, rfl⟩
  have h2 : 2 ∈ cubicSharpLabeling.incidentColorSet (2 : Fin 4) :=
    hInt.ordConnected.out h1 h4 ⟨by omega, by omega⟩
  rw [EdgeLabeling.mem_incidentColorSet_iff] at h2
  rcases h2 with ⟨u, hu, hget⟩
  rw [cubicSharpLabeling_get] at hget
  fin_cases u <;> simp_all [cubicEdgeVal]

private lemma not_isIntervalSet_cubicSharpLabeling_three :
    ¬ IsIntervalSet (cubicSharpLabeling.incidentColorSet (3 : Fin 4)) := by
  intro hInt
  have h2 : 2 ∈ cubicSharpLabeling.incidentColorSet (3 : Fin 4) := ⟨0, by decide, rfl⟩
  have h5 : 5 ∈ cubicSharpLabeling.incidentColorSet (3 : Fin 4) := ⟨1, by decide, rfl⟩
  have h3 : 3 ∈ cubicSharpLabeling.incidentColorSet (3 : Fin 4) :=
    hInt.ordConnected.out h2 h5 ⟨by omega, by omega⟩
  rw [EdgeLabeling.mem_incidentColorSet_iff] at h3
  rcases h3 with ⟨u, hu, hget⟩
  rw [cubicSharpLabeling_get] at hget
  fin_cases u <;> simp_all [cubicEdgeVal]

/-- Under `cubicSharpLabeling` on $K_4$, the interval-spectrum vertex set is exactly `{0, 1}`. -/
theorem intervalSpectrumVerts_cubicSharpLabeling :
    intervalSpectrumVerts (⊤ : SimpleGraph (Fin 4)) cubicSharpLabeling = {(0 : Fin 4), 1} := by
  ext x
  rw [mem_intervalSpectrumVerts_iff]
  fin_cases x
  · change IsIntervalSet (cubicSharpLabeling.incidentColorSet 0) ↔ (0 : Fin 4) ∈ {(0 : Fin 4), 1}
    rw [incidentColorSet_cubicSharpLabeling_zero]
    exact ⟨fun _ ↦ by simp, fun _ ↦ isIntervalSet_iff.mpr ⟨1, 3, by omega, rfl⟩⟩
  · change IsIntervalSet (cubicSharpLabeling.incidentColorSet 1) ↔ (1 : Fin 4) ∈ {(0 : Fin 4), 1}
    rw [incidentColorSet_cubicSharpLabeling_one]
    exact ⟨fun _ ↦ by simp, fun _ ↦ isIntervalSet_iff.mpr ⟨3, 5, by omega, rfl⟩⟩
  · change IsIntervalSet (cubicSharpLabeling.incidentColorSet 2) ↔ (2 : Fin 4) ∈ {(0 : Fin 4), 1}
    exact ⟨fun h ↦ absurd h not_isIntervalSet_cubicSharpLabeling_two, fun h ↦ absurd h (by decide)⟩
  · change IsIntervalSet (cubicSharpLabeling.incidentColorSet 3) ↔ (3 : Fin 4) ∈ {(0 : Fin 4), 1}
    exact ⟨fun h ↦ absurd h not_isIntervalSet_cubicSharpLabeling_three,
      fun h ↦ absurd h (by decide)⟩

/-- Joint non-vacuity and sharpness witness on $K_4$: `(⊤ : SimpleGraph (Fin 4))` with
`cubicSharpLabeling` satisfies all hypotheses of the path-forest proposition, main theorem, and
cubic corollaries, with `|V_int| = 2`, `η = 1`, and exact equality `2 = ⌊(3 * 4 - 2 * 1) / 4⌋ =
⌊(3 * 4 - 2) / 4⌋`. -/
theorem cubic_sharpness_witness :
    let G : SimpleGraph (Fin 4) := ⊤
    G.IsRegularOfDegree 3 ∧
      2 ≤ G.minDegree ∧
      G.IsBijectiveEdgeLabeling cubicSharpLabeling ∧
      (intervalSpectrumVerts G cubicSharpLabeling).ncard = 2 ∧
      Nat.card (G.induce (intervalSpectrumVerts G cubicSharpLabeling)).ConnectedComponent = 1 ∧
      ((intervalSpectrumVerts G cubicSharpLabeling).ncard : ℤ) =
        ⌊(3 * (Fintype.card (Fin 4) : ℚ) -
            2 * Nat.card
              (G.induce (intervalSpectrumVerts G cubicSharpLabeling)).ConnectedComponent) / 4⌋ ∧
      ((intervalSpectrumVerts G cubicSharpLabeling).ncard : ℤ) =
        ⌊(3 * (Fintype.card (Fin 4) : ℚ) - 2) / 4⌋ := by
  dsimp only
  obtain ⟨hcubic, hmin⟩ := isRegularOfDegree_three_completeGraph_fin4
  have hbij := isBijectiveEdgeLabeling_cubicSharpLabeling
  have hverts := intervalSpectrumVerts_cubicSharpLabeling
  have hncard :
      (intervalSpectrumVerts (⊤ : SimpleGraph (Fin 4)) cubicSharpLabeling).ncard = 2 := by
    rw [hverts, Set.ncard_pair (by decide)]
  have h0 : (0 : Fin 4) ∈ intervalSpectrumVerts (⊤ : SimpleGraph (Fin 4)) cubicSharpLabeling := by
    rw [hverts]
    simp
  have hconn :
      ((⊤ : SimpleGraph (Fin 4)).induce
        (intervalSpectrumVerts (⊤ : SimpleGraph (Fin 4)) cubicSharpLabeling)).Connected := by
    have : Nonempty (intervalSpectrumVerts (⊤ : SimpleGraph (Fin 4)) cubicSharpLabeling) :=
      ⟨⟨0, h0⟩⟩
    refine Connected.mk ?_
    intro u v
    rcases u with ⟨u, hu⟩
    rcases v with ⟨v, hv⟩
    have hu' : u = 0 ∨ u = 1 := by rw [hverts] at hu; simpa using hu
    have hv' : v = 0 ∨ v = 1 := by rw [hverts] at hv; simpa using hv
    rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
    · exact Reachable.refl _
    · exact Adj.reachable (show (⊤ : SimpleGraph (Fin 4)).Adj (0 : Fin 4) 1 from by decide)
    · exact Adj.reachable (show (⊤ : SimpleGraph (Fin 4)).Adj (1 : Fin 4) 0 from by decide)
    · exact Reachable.refl _
  have hcomp :
      Nat.card ((⊤ : SimpleGraph (Fin 4)).induce
        (intervalSpectrumVerts (⊤ : SimpleGraph (Fin 4))
          cubicSharpLabeling)).ConnectedComponent = 1 := by
    have : Subsingleton ((⊤ : SimpleGraph (Fin 4)).induce
        (intervalSpectrumVerts (⊤ : SimpleGraph (Fin 4))
          cubicSharpLabeling)).ConnectedComponent := by
      refine ⟨fun c₁ c₂ ↦ ?_⟩
      refine c₁.ind fun u ↦ c₂.ind fun v ↦ ?_
      exact ConnectedComponent.eq.mpr (hconn.preconnected u v)
    have : Nonempty ((⊤ : SimpleGraph (Fin 4)).induce
        (intervalSpectrumVerts (⊤ : SimpleGraph (Fin 4))
          cubicSharpLabeling)).ConnectedComponent :=
      ((⊤ : SimpleGraph (Fin 4)).induce _).nonempty_connectedComponent_iff.mpr hconn.nonempty
    exact Nat.card_unique
  refine ⟨hcubic, by omega, hbij, hncard, hcomp, ?_, ?_⟩
  · rw [hncard, hcomp]
    norm_num
  · rw [hncard]
    norm_num

/-! ### 2. Multi-Component Sharpness on $K_3 \sqcup K_3$ (`twoTrianglesGraph` on `Fin 6`) -/

/-- The $2$-regular graph $K_3 \sqcup K_3$ on `Fin 6` consisting of two vertex-disjoint triangles
`{0, 1, 2}` and `{3, 4, 5}`. -/
def twoTrianglesGraph : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ u.1 / 3 = v.1 / 3
  symm := ⟨fun _ _ ⟨hne, hq⟩ ↦ ⟨hne.symm, hq.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency in `twoTrianglesGraph`. -/
instance instDecidableRelTwoTrianglesGraphAdj : DecidableRel twoTrianglesGraph.Adj :=
  fun u v ↦ by
    rw [show twoTrianglesGraph.Adj u v ↔ u ≠ v ∧ u.1 / 3 = v.1 / 3 from by
      rw [twoTrianglesGraph]]
    infer_instance

private def twoTrianglesEdgeVal (u v : Fin 6) : ℕ :=
  let a := min u.1 v.1
  let b := max u.1 v.1
  if a = 0 ∧ b = 1 then 2
  else if a = 0 ∧ b = 2 then 1
  else if a = 1 ∧ b = 2 then 3
  else if a = 3 ∧ b = 4 then 5
  else if a = 3 ∧ b = 5 then 4
  else 6

private lemma twoTrianglesEdgeVal_symm (u v : Fin 6) :
    twoTrianglesEdgeVal u v = twoTrianglesEdgeVal v u := by
  fin_cases u <;> fin_cases v <;> rfl

/-- Explicit bijective `[1, 6]` edge labeling of `twoTrianglesGraph` assigning `{0, 1} ↦ 2`,
`{0, 2} ↦ 1`, `{1, 2} ↦ 3`, `{3, 4} ↦ 5`, `{3, 5} ↦ 4`, and `{4, 5} ↦ 6`. -/
def twoTrianglesLabeling : twoTrianglesGraph.EdgeLabeling ℕ :=
  fun e ↦ Sym2.lift ⟨twoTrianglesEdgeVal, twoTrianglesEdgeVal_symm⟩ e.1

private lemma twoTrianglesLabeling_get (u v : Fin 6) (h : twoTrianglesGraph.Adj u v) :
    twoTrianglesLabeling.get u v h = twoTrianglesEdgeVal u v := rfl

/-- `twoTrianglesGraph` is `2`-regular. -/
theorem isRegularOfDegree_two_twoTrianglesGraph :
    twoTrianglesGraph.IsRegularOfDegree 2 := by
  intro v
  rw [← twoTrianglesGraph.card_neighborFinset_eq_degree]
  fin_cases v <;> decide

private lemma twoTrianglesGraph_adj_iff (u v : Fin 6) :
    twoTrianglesGraph.Adj u v ↔ u ≠ v ∧ u.1 / 3 = v.1 / 3 := by
  rw [twoTrianglesGraph]

/-- `twoTrianglesLabeling` is a bijective `[1, 6]` edge labeling of `twoTrianglesGraph`. -/
theorem isBijectiveEdgeLabeling_twoTrianglesLabeling :
    twoTrianglesGraph.IsBijectiveEdgeLabeling twoTrianglesLabeling := by
  refine isBijectiveEdgeLabeling_of_mapsTo_of_surjOn (m := 6) (by decide) ?_ ?_
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v ∧ u.1 / 3 = v.1 / 3 :=
        (twoTrianglesGraph_adj_iff u v).mp (twoTrianglesGraph.mem_edgeSet.mp he)
      change twoTrianglesEdgeVal u v ∈ Set.Icc 1 6
      rw [Set.mem_Icc]
      fin_cases u <;> fin_cases v <;> simp_all [twoTrianglesEdgeVal]
  · rintro k ⟨h1, h6⟩
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨s(0, 2), by rw [mem_edgeSet, twoTrianglesGraph_adj_iff]; decide⟩, rfl⟩
    · exact ⟨⟨s(0, 1), by rw [mem_edgeSet, twoTrianglesGraph_adj_iff]; decide⟩, rfl⟩
    · exact ⟨⟨s(1, 2), by rw [mem_edgeSet, twoTrianglesGraph_adj_iff]; decide⟩, rfl⟩
    · exact ⟨⟨s(3, 5), by rw [mem_edgeSet, twoTrianglesGraph_adj_iff]; decide⟩, rfl⟩
    · exact ⟨⟨s(3, 4), by rw [mem_edgeSet, twoTrianglesGraph_adj_iff]; decide⟩, rfl⟩
    · exact ⟨⟨s(4, 5), by rw [mem_edgeSet, twoTrianglesGraph_adj_iff]; decide⟩, rfl⟩

private lemma incidentColorSet_twoTriangles (x : Fin 6) :
    twoTrianglesLabeling.incidentColorSet x =
      match x with
      | 0 => {1, 2}
      | 1 => {2, 3}
      | 2 => {1, 3}
      | 3 => {4, 5}
      | 4 => {5, 6}
      | 5 => {4, 6} := by
  ext c
  rw [EdgeLabeling.mem_incidentColorSet_iff]
  fin_cases x <;>
    · constructor
      · rintro ⟨u, hu, rfl⟩
        rw [twoTrianglesLabeling_get]
        rw [twoTrianglesGraph_adj_iff] at hu
        fin_cases u <;> simp_all [twoTrianglesEdgeVal]
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (rfl | rfl)
        all_goals
          first
          | exact ⟨0, (twoTrianglesGraph_adj_iff _ _).mpr (by decide), rfl⟩
          | exact ⟨1, (twoTrianglesGraph_adj_iff _ _).mpr (by decide), rfl⟩
          | exact ⟨2, (twoTrianglesGraph_adj_iff _ _).mpr (by decide), rfl⟩
          | exact ⟨3, (twoTrianglesGraph_adj_iff _ _).mpr (by decide), rfl⟩
          | exact ⟨4, (twoTrianglesGraph_adj_iff _ _).mpr (by decide), rfl⟩
          | exact ⟨5, (twoTrianglesGraph_adj_iff _ _).mpr (by decide), rfl⟩

private lemma isIntervalSet_pair_succ (a : ℕ) : IsIntervalSet ({a, a + 1} : Set ℕ) := by
  rw [isIntervalSet_iff]
  refine ⟨a, a + 1, by omega, ?_⟩
  ext n
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Icc]
  omega

private lemma not_isIntervalSet_pair_add_two (a : ℕ) : ¬ IsIntervalSet ({a, a + 2} : Set ℕ) := by
  intro hInt
  have hmid : a + 1 ∈ ({a, a + 2} : Set ℕ) :=
    hInt.ordConnected.out (Set.mem_insert a _) (Set.mem_insert_of_mem a rfl) ⟨by omega, by omega⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmid
  omega

/-- Under `twoTrianglesLabeling`, the interval-spectrum vertices of `twoTrianglesGraph` are
`{0, 1, 3, 4}`. -/
theorem intervalSpectrumVerts_twoTrianglesLabeling :
    intervalSpectrumVerts twoTrianglesGraph twoTrianglesLabeling =
      {(0 : Fin 6), 1, 3, 4} := by
  ext x
  rw [mem_intervalSpectrumVerts_iff, incidentColorSet_twoTriangles x]
  fin_cases x
  · change IsIntervalSet {1, 2} ↔ (0 : Fin 6) ∈ {(0 : Fin 6), 1, 3, 4}
    exact ⟨fun _ ↦ by decide, fun _ ↦ isIntervalSet_pair_succ 1⟩
  · change IsIntervalSet {2, 3} ↔ (1 : Fin 6) ∈ {(0 : Fin 6), 1, 3, 4}
    exact ⟨fun _ ↦ by decide, fun _ ↦ isIntervalSet_pair_succ 2⟩
  · change IsIntervalSet {1, 3} ↔ (2 : Fin 6) ∈ {(0 : Fin 6), 1, 3, 4}
    exact ⟨fun h ↦ absurd h (not_isIntervalSet_pair_add_two 1), fun h ↦ absurd h (by decide)⟩
  · change IsIntervalSet {4, 5} ↔ (3 : Fin 6) ∈ {(0 : Fin 6), 1, 3, 4}
    exact ⟨fun _ ↦ by decide, fun _ ↦ isIntervalSet_pair_succ 4⟩
  · change IsIntervalSet {5, 6} ↔ (4 : Fin 6) ∈ {(0 : Fin 6), 1, 3, 4}
    exact ⟨fun _ ↦ by decide, fun _ ↦ isIntervalSet_pair_succ 5⟩
  · change IsIntervalSet {4, 6} ↔ (5 : Fin 6) ∈ {(0 : Fin 6), 1, 3, 4}
    exact ⟨fun h ↦ absurd h (not_isIntervalSet_pair_add_two 4), fun h ↦ absurd h (by decide)⟩

/-- Multi-component sharpness and strict improvement on `twoTrianglesGraph`:
`|V_int| = 4`, `η = 2`, the component-dependent bound equals `4` (attaining equality), and the
component-independent bound equals `5` (strictly larger). -/
theorem two_component_sharpness_and_strict_improvement :
    let S := intervalSpectrumVerts twoTrianglesGraph twoTrianglesLabeling
    twoTrianglesGraph.IsRegularOfDegree 2 ∧
      twoTrianglesGraph.IsBijectiveEdgeLabeling twoTrianglesLabeling ∧
      S.ncard = 4 ∧
      Nat.card (twoTrianglesGraph.induce S).ConnectedComponent = 2 ∧
      (S.ncard : ℤ) =
        ⌊((2 : ℚ) * Fintype.card (Fin 6) -
            2 * Nat.card (twoTrianglesGraph.induce S).ConnectedComponent) /
          (2 * ((2 : ℚ) - 1))⌋ ∧
      ⌊((2 : ℚ) * Fintype.card (Fin 6) -
          2 * Nat.card (twoTrianglesGraph.induce S).ConnectedComponent) /
        (2 * ((2 : ℚ) - 1))⌋ <
        ⌊((2 : ℚ) * Fintype.card (Fin 6) - 2) / (2 * ((2 : ℚ) - 1))⌋ := by
  dsimp only
  have hverts :
      intervalSpectrumVerts twoTrianglesGraph twoTrianglesLabeling = {(0 : Fin 6), 1, 3, 4} :=
    intervalSpectrumVerts_twoTrianglesLabeling
  have hncard : (intervalSpectrumVerts twoTrianglesGraph twoTrianglesLabeling).ncard = 4 := by
    rw [hverts]
    have hfin :
        ({(0 : Fin 6), 1, 3, 4} : Set (Fin 6)) =
          ↑({(0 : Fin 6), 1, 3, 4} : Finset (Fin 6)) := by
      simp
    rw [hfin, Set.ncard_coe_finset]
    decide
  have h0S : (0 : Fin 6) ∈ intervalSpectrumVerts twoTrianglesGraph twoTrianglesLabeling := by
    rw [hverts]; decide
  have h3S : (3 : Fin 6) ∈ intervalSpectrumVerts twoTrianglesGraph twoTrianglesLabeling := by
    rw [hverts]; decide
  let S := intervalSpectrumVerts twoTrianglesGraph twoTrianglesLabeling
  let H := twoTrianglesGraph.induce S
  let c₀ : H.ConnectedComponent := H.connectedComponentMk ⟨0, h0S⟩
  let c₃ : H.ConnectedComponent := H.connectedComponentMk ⟨3, h3S⟩
  have hc_ne : c₀ ≠ c₃ := by
    intro hEq
    have hreach : H.Reachable ⟨0, h0S⟩ ⟨3, h3S⟩ := ConnectedComponent.eq.mp hEq
    obtain ⟨p⟩ := hreach
    have hconst : ∀ {u v : S} (w : H.Walk u v), u.1.1 / 3 = v.1.1 / 3 := by
      intro u v w
      induction w with
      | nil => rfl
      | @cons a b _ hadj _ ih =>
        have hq : a.1.1 / 3 = b.1.1 / 3 :=
          ((twoTrianglesGraph_adj_iff a.1 b.1).mp hadj).2
        exact hq.trans ih
    have hbad := hconst p
    norm_num at hbad
  have hc_cover : ∀ c : H.ConnectedComponent, c = c₀ ∨ c = c₃ := by
    refine ConnectedComponent.ind fun ⟨u, hu⟩ ↦ ?_
    have huS : u ∈ intervalSpectrumVerts twoTrianglesGraph twoTrianglesLabeling := hu
    have hu' : u = 0 ∨ u = 1 ∨ u = 3 ∨ u = 4 := by
      rw [hverts] at huS
      simpa using huS
    rcases hu' with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · left
      exact ConnectedComponent.eq.mpr (Adj.reachable ((twoTrianglesGraph_adj_iff 1 0).mpr
        (by decide)))
    · exact Or.inr rfl
    · right
      exact ConnectedComponent.eq.mpr (Adj.reachable ((twoTrianglesGraph_adj_iff 4 3).mpr
        (by decide)))
  have hcomp : Nat.card H.ConnectedComponent = 2 := by
    classical
    have e : Bool ≃ H.ConnectedComponent :=
      { toFun := fun b ↦ if b then c₀ else c₃
        invFun := fun c ↦ decide (c = c₀)
        left_inv := fun b ↦ by
          cases b <;> simp [hc_ne.symm]
        right_inv := fun c ↦ by
          rcases hc_cover c with rfl | rfl <;> simp [hc_ne.symm] }
    rw [← Nat.card_congr e]
    simp
  refine ⟨isRegularOfDegree_two_twoTrianglesGraph,
    isBijectiveEdgeLabeling_twoTrianglesLabeling, hncard, hcomp, ?_, ?_⟩
  · rw [hncard]
    change (4 : ℤ) = ⌊((2 : ℚ) * Fintype.card (Fin 6) - 2 * Nat.card H.ConnectedComponent) /
      (2 * ((2 : ℚ) - 1))⌋
    rw [hcomp]
    norm_num
  · change ⌊((2 : ℚ) * Fintype.card (Fin 6) - 2 * Nat.card H.ConnectedComponent) /
      (2 * ((2 : ℚ) - 1))⌋ <
      ⌊((2 : ℚ) * Fintype.card (Fin 6) - 2) / (2 * ((2 : ℚ) - 1))⌋
    rw [hcomp]
    norm_num

end Papers.arxiv_1307_1392
