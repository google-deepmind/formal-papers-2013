module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Petros A. Petrosyan, "On interval edge-colorings of outerplanar graphs", arXiv:1303.1039
(2013-03-05), https://arxiv.org/abs/1303.1039. Original paper copyright (c) 2013 Petros A.
Petrosyan, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_1303_1039.SubcubicCase1Coloring
public import Papers.arxiv_1303_1039.SubcubicCase2Coloring

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Interval Edge-Colorings of Subcubic Outerplanar Graphs (Lemma 1, Theorem 1, and Theorem 2)

Formalizes the main results of Section 2 of Petros A. Petrosyan's *On interval edge-colorings of
outerplanar graphs* (`arXiv:1303.1039`, 2013-03-05) for finite `2`-vertex-connected subcubic
outerplanar graphs under standard Lean axioms:

- `lemma_1`: every finite `2`-vertex-connected outerplanar graph with `maxDegree = 3` contains
  either two adjacent degree-`2` vertices or a `(3, 2, 3)`-triangle.
- `theorem_1`: every finite `2`-vertex-connected outerplanar graph with `maxDegree ≤ 3` that is not
  an odd cycle is interval colorable and satisfies `minIntervalColors ≤ 4`, proved by strong
  induction on `|E(G)|` over Cases 1.1, 1.2a, 1.2b, 2a, and 2b.
- `theorem_2`: every finite `2`-vertex-connected outerplanar graph with `maxDegree = 3` is
  interval colorable with `minIntervalColors = 3` when `|V(G)|` is even and `4` when `|V(G)|` is
  odd.

## Main declarations

- `lemma_1`, `theorem_1`, `theorem_2`.

## Source correspondence

- `article.tex` (Section 2, lines 207–367):
  - Lemma 1: `lemma_1`.
  - Theorem 1: `theorem_1`.
  - Theorem 2: `theorem_2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1303_1039

open SimpleGraph

/-! ### 1. Subcubic Outerplanar Structure Lemma (Lemma 1) -/

section LemmaOne

/-- Every finite `2`-vertex-connected outerplanar simple graph `G` with maximum degree
`G.maxDegree = 3` contains either two adjacent vertices of degree `2` or three mutually adjacent
vertices `u, v, w` with `G.degree u = 3`, `G.degree w = 3`, and `G.degree v = 2`. -/
theorem lemma_1 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (hout : G.IsOuterplanar) (hΔ : G.maxDegree = 3) :
    (∃ u v : V, G.Adj u v ∧ G.degree u = 2 ∧ G.degree v = 2) ∨
      (∃ u v w : V, G.Adj u v ∧ G.Adj v w ∧ G.Adj u w ∧
        G.degree u = 3 ∧ G.degree w = 3 ∧ G.degree v = 2) :=
  PaperLib.SimpleGraph.IsOuterplanar.exists_adj_degree_two_or_triangle_of_maxDegree_eq_three
    h2 hout hΔ

end LemmaOne

/-! ### 2. Interval Colorability with at Most Four Colors (Theorem 1) -/

section TheoremOne

universe u

private lemma five_le_card_of_six_le_edges {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hedge : 6 ≤ G.edgeFinset.card)
    (hΔ : G.maxDegree ≤ 3) {v₀ : V} (hdv₀ : G.degree v₀ = 2) :
    5 ≤ Fintype.card V := by
  classical
  have hsum : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hsplit : G.degree v₀ + ∑ v ∈ Finset.univ.erase v₀, G.degree v = ∑ v : V, G.degree v :=
    Finset.add_sum_erase Finset.univ (fun v ↦ G.degree v) (Finset.mem_univ v₀)
  have hrest : ∑ v ∈ Finset.univ.erase v₀, G.degree v ≤ 3 * (Fintype.card V - 1) := by
    have hle := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ.erase v₀) ↦
      (G.degree_le_maxDegree v).trans hΔ
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ,
      smul_eq_mul, mul_comm] at hle
    exact hle
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  omega

private lemma exists_normalized_le_four_of_edges :
    ∀ (m : ℕ) {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = m → G.IsVertexConnected 2 → G.IsOuterplanar → G.maxDegree ≤ 3 →
      ¬ IsOddCycle G →
      ∃ t : ℕ, 1 ≤ t ∧ t ≤ 4 ∧
        ∃ c : G.EdgeLabeling ℕ, G.IsNormalizedIntervalEdgeColoring t c := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro V _ G _ hm h2 hout hΔ hnot
    classical
    by_cases hm5 : G.edgeFinset.card ≤ 5
    · exact exists_isNormalizedIntervalEdgeColoring_le_four_of_card_edges_le_five
        h2 hout hΔ hnot hm5
    · have hm6 : 6 ≤ G.edgeFinset.card := by omega
      by_cases hΔ2 : G.maxDegree ≤ 2
      · obtain ⟨c, hc⟩ :=
          exists_isNormalizedIntervalEdgeColoring_le_two_of_maxDegree_le h2 hout hΔ2 hnot
        exact ⟨2, by omega, by omega, c, hc⟩
      · have hΔ3 : G.maxDegree = 3 := by omega
        rcases lemma_1 h2 hout hΔ3 with
          ⟨u, v, huv, hdu, hdv⟩ | ⟨u, v, w, huv, hvw, huw, hdu, hdw, hdv⟩
        · have hcard5 : 5 ≤ Fintype.card V := five_le_card_of_six_le_edges hm6 hΔ hdu
          obtain ⟨x, y, hxu, hxv, hyu, hyv, hxy_ne, hnu, hnv⟩ :=
            case1_external_neighbors h2 hcard5 huv hdu hdv
          by_cases hxy : G.Adj x y
          · obtain ⟨h2', hout', hΔ', hedg_lt, hdx', hdy'⟩ :=
              case12_induce_props h2 hout hΔ3 hcard5 hdu hdv hnu hnv hxu hxv hyu hyv hxy
            by_cases hodd' : IsOddCycle (G.induce ({u, v}ᶜ : Set V))
            · obtain ⟨c, hc⟩ :=
                case12_oddCycle_coloring huv hnu hnv hxu hxv hyu hyv hxy hodd'
              exact ⟨4, by omega, by omega, c, hc⟩
            · obtain ⟨t, ht1, ht4, c', hc'⟩ :=
                ih (G.induce ({u, v}ᶜ : Set V)).edgeFinset.card (by omega)
                  (G.induce ({u, v}ᶜ : Set V)) rfl h2' hout' hΔ' hodd'
              exact case12_extend_coloring huv hnu hnv hxu hxv hyu hyv hxy
                hdx' hdy' ht1 ht4 hc'
          · let H := case1SplitGraph G u v x y
            have h2H := case1SplitGraph_isVertexConnected_two
              h2 hcard5 hnu hnv hxu hxv hyu hyv hxy_ne
            have houtH := case1SplitGraph_isOuterplanar
              hout huv hnu hnv hxu hxv hyu hyv hxy_ne
            have hΔH := case1SplitGraph_maxDegree_le
              hΔ hnu hnv hxu hxv hyu hyv hxy_ne hxy
            have hnotH := case1SplitGraph_not_isOddCycle
              hΔ3 hdu hdv hnu hnv hxu hxv hyu hyv hxy_ne hxy
            have heq_edges := case1SplitGraph_card_edges_lt
              huv.ne hdu hdv hnu hnv hxu hxv hyu hyv hxy_ne hxy
            have hlt_edges : H.edgeFinset.card < m := by
              dsimp only [H]
              omega
            obtain ⟨t, ht1, ht4, c', hc'⟩ :=
              ih H.edgeFinset.card hlt_edges H rfl h2H houtH hΔH hnotH
            have hx_mem : x ∈ ({u, v}ᶜ : Set V) := by simp [hxu, hxv]
            have hdx' : 2 ≤ H.degree ⟨x, hx_mem⟩ := h2H.two_le_degree_of_two ⟨x, hx_mem⟩
            have ht2 : 2 ≤ t := hdx'.trans (hc'.isIntervalEdgeColoring.degree_le ⟨x, hx_mem⟩)
            obtain ⟨c, hc⟩ :=
              case11_extend_coloring huv hnu hnv hxu hxv hyu hyv hxy_ne hxy ht2 hc'
            exact ⟨t, ht1, ht4, c, hc⟩
        · have hcard5 : 5 ≤ Fintype.card V := five_le_card_of_six_le_edges hm6 hΔ hdv
          obtain ⟨x, y, hx_not, hy_not, hxy_ne, hnv, hnu, hnw⟩ :=
            case2_external_neighbors h2 hcard5 huv hvw huw hdu hdv hdw
          let H := case2ContractGraph G u v w x y
          have h2H := case2ContractGraph_isVertexConnected_two
            h2 hcard5 hx_not hy_not hxy_ne hnv hnu hnw
          have houtH := case2ContractGraph_isOuterplanar hout huw hx_not hy_not hnu hnw
          have hΔH := case2ContractGraph_maxDegree_le
            hΔ hx_not hy_not hxy_ne hnv hnu hnw
          have heq_edges := case2ContractGraph_card_edges_lt
            huv.ne hvw.ne huw.ne hdu hdv hdw hx_not hy_not hxy_ne hnv hnu hnw
          have hlt_edges : H.edgeFinset.card < m := by
            dsimp only [H]
            omega
          by_cases hoddH : IsOddCycle H
          · obtain ⟨c, hc⟩ :=
              case2_oddCycle_coloring huv hvw huw hx_not hy_not hxy_ne hnv hnu hnw hoddH
            exact ⟨4, by omega, by omega, c, hc⟩
          · obtain ⟨t, ht1, ht4, c', hc'⟩ :=
              ih H.edgeFinset.card hlt_edges H rfl h2H houtH hΔH hoddH
            have hdeg_none : H.degree none = 2 :=
              case2ContractGraph_degree_none hx_not hy_not hxy_ne
            have ht2 : 2 ≤ t := hdeg_none ▸ hc'.isIntervalEdgeColoring.degree_le none
            exact case2_extend_coloring
              huv hvw huw hx_not hy_not hxy_ne hnv hnu hnw ht2 ht4 hc'

/-- Every finite `2`-vertex-connected outerplanar graph `G` with `G.maxDegree ≤ 3` that is not an
odd cycle is interval colorable (`G.IsIntervalColorable`) and satisfies
`G.minIntervalColors ≤ 4`. -/
theorem theorem_1 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (hout : G.IsOuterplanar) (hΔ : G.maxDegree ≤ 3)
    (hnot : ¬ IsOddCycle G) :
    G.IsIntervalColorable ∧ G.minIntervalColors ≤ 4 := by
  classical
  obtain ⟨t, ht1, ht4, c, hc⟩ :=
    exists_normalized_le_four_of_edges G.edgeFinset.card G rfl h2 hout hΔ hnot
  have hcol : G.IsIntervalColorable := hc.isIntervalEdgeColoring.isIntervalColorable ht1
  exact ⟨hcol, (IsIntervalColorable.minIntervalColors_le ht1 hc.isIntervalEdgeColoring).trans ht4⟩

end TheoremOne

/-! ### 3. Exact Chromatic Interval Span `w(G)` for `Δ(G) = 3` (Theorem 2) -/

section TheoremTwo

private lemma cycle_two_neighbors_pair {V : Type*}
    {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k)
    (e : Fin (2 * k) ≃ V) (hadj : ∀ i j : Fin (2 * k), (cycleGraph (2 * k)).Adj i j →
      G.Adj (e i) (e j))
    {c₀ : (cycleGraph (2 * k)).EdgeLabeling ℕ}
    (hc₀ : (cycleGraph (2 * k)).IsNormalizedIntervalEdgeColoring 2 c₀)
    (v : V) :
    ∃ a₁ a₂ : V, a₁ ≠ a₂ ∧ G.Adj v a₁ ∧ G.Adj v a₂ ∧
      (cycleGraph (2 * k)).Adj (e.symm v) (e.symm a₁) ∧
      (cycleGraph (2 * k)).Adj (e.symm v) (e.symm a₂) ∧
      (∃ h₁, c₀.get (e.symm v) (e.symm a₁) h₁ = 1) ∧
      (∃ h₂, c₀.get (e.symm v) (e.symm a₂) h₂ = 2) ∧
      (∀ w : V, (cycleGraph (2 * k)).Adj (e.symm v) (e.symm w) → w = a₁ ∨ w = a₂) := by
  classical
  let C := cycleGraph (2 * k)
  let i := e.symm v
  have hdegC : C.degree i = 2 := by
    have hdeg_gen : ∀ (n : ℕ) (_ : 3 ≤ n) (x : Fin n), (cycleGraph n).degree x = 2 := by
      intro n hn x
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
      exact cycleGraph_degree_three_le (n := m) (v := x)
    exact hdeg_gen (2 * k) (by omega) i
  obtain ⟨a, ha1, ha2, hinc⟩ := hc₀.exists_incidentColorSet_eq_pair_of_degree_eq_two hdegC
  have ha_eq : a = 1 := by omega
  subst ha_eq
  have h1mem : 1 ∈ c₀.incidentColorSet i := by rw [hinc]; simp
  have h2mem : 2 ∈ c₀.incidentColorSet i := by rw [hinc]; simp
  obtain ⟨j₁, hj₁, hcj₁⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp h1mem
  obtain ⟨j₂, hj₂, hcj₂⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp h2mem
  have hjne : j₁ ≠ j₂ := by
    intro h
    subst h
    rw [hcj₁] at hcj₂
    omega
  have ha1_adj : G.Adj v (e j₁) := by
    rw [← e.apply_symm_apply v]
    exact hadj (e.symm v) j₁ hj₁
  have ha2_adj : G.Adj v (e j₂) := by
    rw [← e.apply_symm_apply v]
    exact hadj (e.symm v) j₂ hj₂
  refine ⟨e j₁, e j₂, fun h ↦ hjne (e.injective h), ha1_adj, ha2_adj, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [i] using hj₁
  · simpa [i] using hj₂
  · refine ⟨by simpa [i] using hj₁, ?_⟩
    simpa [i, Equiv.symm_apply_apply] using hcj₁
  · refine ⟨by simpa [i] using hj₂, ?_⟩
    simpa [i, Equiv.symm_apply_apply] using hcj₂
  · intro w hw
    have hpair_sub : ({j₁, j₂} : Finset (Fin (2 * k))) ⊆ C.neighborFinset i := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [C.mem_neighborFinset]
      rcases hz with rfl | rfl <;> assumption
    have hpair_eq : C.neighborFinset i = {j₁, j₂} :=
      (Finset.eq_of_subset_of_card_le hpair_sub
        (by rw [C.card_neighborFinset_eq_degree, hdegC, Finset.card_pair hjne])).symm
    have hw_mem : e.symm w ∈ C.neighborFinset i := (C.mem_neighborFinset i (e.symm w)).mpr hw
    rw [hpair_eq, Finset.mem_insert, Finset.mem_singleton] at hw_mem
    rcases hw_mem with h | h
    · left; exact (e.apply_symm_apply w).symm.trans (congrArg e h)
    · right; exact (e.apply_symm_apply w).symm.trans (congrArg e h)

private lemma exists_isNormalizedIntervalEdgeColoring_three_of_even {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (hout : G.IsOuterplanar) (hΔ : G.maxDegree = 3)
    (heven : Even (Fintype.card V)) :
    ∃ c : G.EdgeLabeling ℕ, G.IsNormalizedIntervalEdgeColoring 3 c := by
  classical
  have hcard3 : 3 ≤ Fintype.card V := ((isVertexConnected_two_iff_card G).mp h2).1
  obtain ⟨k, hk_sum⟩ := heven
  have hn2k : Fintype.card V = 2 * k := by omega
  have hk2 : 2 ≤ k := by omega
  have hf : cycleGraph (2 * k) ⊑ G := by
    rw [← hn2k, ← Nat.card_eq_fintype_card]
    exact
      PaperLib.SimpleGraph.IsOuterplanar.cycleGraph_natCard_isContained_of_isVertexConnected_two
        hout h2
  obtain ⟨f0⟩ := hf
  let C := cycleGraph (2 * k)
  let e : Fin (2 * k) ≃ V := Equiv.ofBijective f0
    ((Fintype.bijective_iff_injective_and_card f0).mpr
      ⟨f0.injective, by rw [Fintype.card_fin, hn2k]⟩)
  have he_adj : ∀ i j : Fin (2 * k), C.Adj i j → G.Adj (e i) (e j) := fun i j h ↦
    f0.toHom.map_adj h
  obtain ⟨c₀, hc₀⟩ := exists_isNormalizedIntervalEdgeColoring_cycleGraph_even hk2
  let raw : V → V → ℕ := fun a b ↦
    if h : C.Adj (e.symm a) (e.symm b) then c₀.get (e.symm a) (e.symm b) h else 3
  have hraw_symm : ∀ a b : V, raw a b = raw b a := fun a b ↦ by
    dsimp only [raw]
    split_ifs with h1c h2c h3c
    · exact EdgeLabeling.get_comm _ _ h1c
    · exact absurd h1c.symm h2c
    · exact absurd h3c.symm h1c
    · rfl
  let g : Sym2 V → ℕ := Sym2.lift ⟨raw, hraw_symm⟩
  have hg_cycle : ∀ {a b : V} (h : C.Adj (e.symm a) (e.symm b)),
      g s(a, b) = c₀.get (e.symm a) (e.symm b) h := fun h ↦ by
    change raw _ _ = _; dsimp only [raw]; simp [h]
  have hg_noncycle : ∀ {a b : V}, ¬ C.Adj (e.symm a) (e.symm b) → g s(a, b) = 3 := fun h ↦ by
    change raw _ _ = _; dsimp only [raw]; simp [h]
  have hnbr_spec : ∀ v : V, ∃ a₁ a₂ : V, a₁ ≠ a₂ ∧ G.Adj v a₁ ∧ G.Adj v a₂ ∧
      g s(v, a₁) = 1 ∧ g s(v, a₂) = 2 ∧
      ∀ w : V, G.Adj v w → w ≠ a₁ → w ≠ a₂ → g s(v, w) = 3 := fun v ↦ by
    obtain ⟨a₁, a₂, hne, ha1, ha2, hc1, hc2, ⟨h1, hget1⟩, ⟨h2c, hget2⟩, hall⟩ :=
      cycle_two_neighbors_pair hk2 e he_adj hc₀ v
    refine ⟨a₁, a₂, hne, ha1, ha2, (hg_cycle hc1).trans (by convert hget1),
      (hg_cycle hc2).trans (by convert hget2), fun w _ hw1 hw2 ↦ hg_noncycle fun hc ↦ ?_⟩
    rcases hall w hc with rfl | rfl <;> contradiction
  have hdeg_le3 : ∀ v : V, G.degree v ≤ 3 := fun v ↦ (G.degree_le_maxDegree v).trans hΔ.le
  refine ⟨EdgeLabeling.ofSym2 G g, IsNormalizedIntervalEdgeColoring.ofSym2 ?_ ?_ ?_ ?_⟩
  · intro v w₁ w₂ hw1 hw2 heq
    obtain ⟨a₁, a₂, hne, ha1, ha2, hg1, hg2, hrest⟩ := hnbr_spec v
    by_cases hw1_c : w₁ = a₁ ∨ w₁ = a₂ <;> by_cases hw2_c : w₂ = a₁ ∨ w₂ = a₂
    · rcases hw1_c with rfl | rfl <;> rcases hw2_c with rfl | rfl
      · rfl
      · rw [hg1, hg2] at heq; omega
      · rw [hg2, hg1] at heq; omega
      · rfl
    · push Not at hw2_c
      have h3 := hrest w₂ hw2 hw2_c.1 hw2_c.2
      rcases hw1_c with rfl | rfl
      · rw [hg1, h3] at heq; omega
      · rw [hg2, h3] at heq; omega
    · push Not at hw1_c
      have h3 := hrest w₁ hw1 hw1_c.1 hw1_c.2
      rcases hw2_c with rfl | rfl
      · rw [h3, hg1] at heq; omega
      · rw [h3, hg2] at heq; omega
    · push Not at hw1_c hw2_c
      by_contra hwne
      have hsub : ({a₁, a₂, w₁, w₂} : Finset V) ⊆ G.neighborFinset v := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [G.mem_neighborFinset]
        rcases hz with rfl | rfl | rfl | rfl <;> assumption
      have hcard4 : ({a₁, a₂, w₁, w₂} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hne, hw1_c.1.symm, hw2_c.1.symm]),
          Finset.card_insert_of_notMem (by simp [hw1_c.2.symm, hw2_c.2.symm]),
          Finset.card_pair hwne]
      have hc := Finset.card_le_card hsub
      rw [hcard4, G.card_neighborFinset_eq_degree] at hc
      have := hdeg_le3 v
      omega
  · intro u v huv
    rw [Set.mem_Icc]
    by_cases hc : C.Adj (e.symm u) (e.symm v)
    · rw [hg_cycle hc]
      have hmem := hc₀.get_mem_Icc hc
      rw [Set.mem_Icc] at hmem
      omega
    · rw [hg_noncycle hc]
      omega
  · intro col hcol
    rw [Set.mem_Icc] at hcol
    have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v₀, hv₀⟩ := G.exists_maximal_degree_vertex
    have hv₀_deg : G.degree v₀ = 3 := hv₀.symm.trans hΔ
    obtain ⟨a₁, a₂, hne, ha1, ha2, hg1, hg2, hrest⟩ := hnbr_spec v₀
    rcases (show col = 1 ∨ col = 2 ∨ col = 3 by omega) with rfl | rfl | rfl
    · exact ⟨v₀, a₁, ha1, hg1⟩
    · exact ⟨v₀, a₂, ha2, hg2⟩
    · have hpos : 0 < (G.neighborFinset v₀ \ {a₁, a₂}).card := by
        have hsub : ({a₁, a₂} : Finset V) ⊆ G.neighborFinset v₀ := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [G.mem_neighborFinset]
          rcases hz with rfl | rfl <;> assumption
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair hne,
          G.card_neighborFinset_eq_degree, hv₀_deg]
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_sdiff, G.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton] at hw
      push Not at hw
      exact ⟨v₀, w, hw.1, hrest w hw.1 hw.2.1 hw.2.2⟩
  · intro v
    obtain ⟨a₁, a₂, hne, ha1, ha2, hg1, hg2, hrest⟩ := hnbr_spec v
    by_cases hex3 : ∃ w : V, G.Adj v w ∧ w ≠ a₁ ∧ w ≠ a₂
    · obtain ⟨w₀, hw₀, hw1, hw2⟩ := hex3
      have hset : {col : ℕ | ∃ w : V, G.Adj v w ∧ g s(v, w) = col} = Set.Icc 1 3 := by
        ext col
        simp only [Set.mem_ofPred_eq, Set.mem_Icc]
        refine ⟨fun ⟨w, hw, hfw⟩ ↦ ?_, fun hcol ↦ ?_⟩
        · by_cases hc : w = a₁ ∨ w = a₂
          · rcases hc with rfl | rfl
            · rw [← hfw, hg1]; omega
            · rw [← hfw, hg2]; omega
          · push Not at hc
            rw [← hfw, hrest w hw hc.1 hc.2]; omega
        · rcases (show col = 1 ∨ col = 2 ∨ col = 3 by omega) with rfl | rfl | rfl
          · exact ⟨a₁, ha1, hg1⟩
          · exact ⟨a₂, ha2, hg2⟩
          · exact ⟨w₀, hw₀, hrest w₀ hw₀ hw1 hw2⟩
      rw [hset]
      exact Set.ordConnected_Icc
    · push Not at hex3
      have hset : {col : ℕ | ∃ w : V, G.Adj v w ∧ g s(v, w) = col} = Set.Icc 1 2 := by
        ext col
        simp only [Set.mem_ofPred_eq, Set.mem_Icc]
        refine ⟨fun ⟨w, hw, hfw⟩ ↦ ?_, fun hcol ↦ ?_⟩
        · have hw_eq : w = a₁ ∨ w = a₂ := by
            by_cases hw1 : w = a₁
            · exact Or.inl hw1
            · exact Or.inr (hex3 w hw hw1)
          rcases hw_eq with rfl | rfl
          · rw [← hfw, hg1]; omega
          · rw [← hfw, hg2]; omega
        · rcases (show col = 1 ∨ col = 2 by omega) with rfl | rfl
          · exact ⟨a₁, ha1, hg1⟩
          · exact ⟨a₂, ha2, hg2⟩
      rw [hset]
      exact Set.ordConnected_Icc

/-- Every finite `2`-vertex-connected outerplanar graph `G` with `G.maxDegree = 3` is interval
colorable (`G.IsIntervalColorable`), with `G.minIntervalColors = 3` when `Fintype.card V` is even
and `G.minIntervalColors = 4` when `Fintype.card V` is odd. -/
theorem theorem_2 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (hout : G.IsOuterplanar) (hΔ : G.maxDegree = 3) :
    G.IsIntervalColorable ∧
      G.minIntervalColors = if Even (Fintype.card V) then 3 else 4 := by
  classical
  have hcard3 : 3 ≤ Fintype.card V := ((isVertexConnected_two_iff_card G).mp h2).1
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀, hv₀⟩ := G.exists_maximal_degree_vertex
  have hnot : ¬ IsOddCycle G :=
    not_isOddCycle_of_exists_degree_three ⟨v₀, hv₀.symm.trans hΔ⟩
  obtain ⟨hcol, hle4⟩ := theorem_1 h2 hout hΔ.le hnot
  have hge3 : 3 ≤ G.minIntervalColors := hΔ ▸ hcol.maxDegree_le_minIntervalColors
  refine ⟨hcol, ?_⟩
  split_ifs with heven
  · obtain ⟨c, hc⟩ := exists_isNormalizedIntervalEdgeColoring_three_of_even h2 hout hΔ heven
    have hle3 : G.minIntervalColors ≤ 3 :=
      IsIntervalColorable.minIntervalColors_le (by decide) hc.isIntervalEdgeColoring
    omega
  · have hne3 : G.minIntervalColors ≠ 3 := by
      intro h3
      obtain ⟨c, hc⟩ := hcol.exists_isNormalizedIntervalEdgeColoring_minIntervalColors
      rw [h3] at hc
      exact heven (hc.even_card_of_three_of_forall_two_le_degree h2.two_le_degree_of_two)
    omega

end TheoremTwo

end Papers.arxiv_1303_1039
