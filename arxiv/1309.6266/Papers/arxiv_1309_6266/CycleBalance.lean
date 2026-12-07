/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Pirzada, Mushtaq A. Bhat, "Energy of
   signed digraphs", arXiv:1309.6266v1, https://arxiv.org/abs/1309.6266. Original paper copyright
   (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1309_6266.Defs

/-!
# Undirected Sachs Theorem (Theorem 1.2) and Acharya's Spectral Criterion (Theorem 1.3)

This module formalizes Theorems 1.2 and 1.3 of S. Pirzada and Mushtaq A. Bhat, *Energy of signed
digraphs* (`arXiv:1309.6266v1`), under standard Lean axioms.

## Main declarations

- **Basic figures and undirected Sachs theorem (`Theorem 1.2`)**: `BasicFigure`,
  `BasicFigure.componentCount`, `BasicFigure.cycleCount`, `isGraphDicycle`,
  `SignedSimpleGraph.IsBasicFigure`, `SignedSimpleGraph.basicFigures`,
  `SignedSimpleGraph.undirectedCycleSign`,
  `SignedSimpleGraph.skewCharpolyCoeff_eq_sum_basicFigures`.
- **Cycle-list bridge and Acharya's spectral criterion (`Theorem 1.3`)**:
  `SignedDigraph.isCycleBalanced_iff_isCospectral_toUnsigned`,
  `SignedSimpleGraph.isBalanced_iff_toSymm_isCycleBalanced`, and
  `SignedSimpleGraph.isBalanced_iff_cospectral_toUnsigned`.

## Source correspondence

- Section 1 (`arXiv:1309.6266v1`):
  - Theorem 1.2: `SignedSimpleGraph.skewCharpolyCoeff_eq_sum_basicFigures`.
  - Theorem 1.3: `SignedDigraph.isCycleBalanced_iff_isCospectral_toUnsigned` (directed) and
    `SignedSimpleGraph.isBalanced_iff_cospectral_toUnsigned` (undirected).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1309_6266

/-! ### 1. Basic Figures and Undirected Sachs Coefficient Theorem (Theorem 1.2) -/

section UndirectedSachs

/-- Pure-data representation of an undirected basic figure (elementary subgraph whose components
are edges `K_2` and undirected simple cycles of length at least `3`). -/
@[ext]
structure BasicFigure (V : Type*) where
  /-- The `K_2` edge components of the basic figure. -/
  edges : Finset (Sym2 V)
  /-- The undirected cycle components (unordered pairs `{c, c⁻¹}`) of length `≥ 3`. -/
  cycles : Finset (Sym2 (Equiv.Perm V))

namespace BasicFigure

/-- Number of components `p(L) = |E(L)| + c(L)` of a basic figure `L`. -/
@[expose] def componentCount {V : Type*} (B : BasicFigure V) : ℕ := B.edges.card + B.cycles.card

theorem componentCount_def {V : Type*} (B : BasicFigure V) :
    B.componentCount = B.edges.card + B.cycles.card := by rfl

/-- Number of cyclic components `c(L)` of a basic figure `L`. -/
@[expose] def cycleCount {V : Type*} (B : BasicFigure V) : ℕ := B.cycles.card

theorem cycleCount_def {V : Type*} (B : BasicFigure V) :
    B.cycleCount = B.cycles.card := by rfl

noncomputable instance instDecidableEq {V : Type*} : DecidableEq (BasicFigure V) :=
  fun B₁ B₂ ↦ by
    classical exact (decidable_of_iff (B₁.edges = B₂.edges ∧ B₁.cycles = B₂.cycles)
      ⟨fun ⟨h1, h2⟩ ↦ BasicFigure.ext h1 h2, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩ : Decidable (B₁ = B₂))

end BasicFigure

/-- A permutation `c : Equiv.Perm V` is a directed simple cycle of length `≥ 3` in `G` if it is a
single cycle of support size `≥ 3` whose arcs lie in `G`. -/
@[expose] def isGraphDicycle {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (c : Equiv.Perm V) : Prop :=
  c.IsCycle ∧ 3 ≤ c.support.card ∧ ∀ u ∈ c.support, G.Adj u (c u)

theorem isGraphDicycle_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (c : Equiv.Perm V) :
    isGraphDicycle G c ↔ c.IsCycle ∧ 3 ≤ c.support.card ∧ ∀ u ∈ c.support, G.Adj u (c u) := by
  rfl

theorem isGraphDicycle_inv {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {c : Equiv.Perm V} (hc : isGraphDicycle G c) : isGraphDicycle G c⁻¹ :=
  ⟨hc.1.inv, by simpa using hc.2.1, fun u hu ↦ by
    have hcu : c⁻¹ u ∈ c.support := by
      rw [← Equiv.Perm.support_inv]; exact Equiv.Perm.apply_mem_support.mpr hu
    have hadj := hc.2.2 (c⁻¹ u) hcu
    rw [show c (c⁻¹ u) = u by simp] at hadj
    exact hadj.symm⟩

theorem isGraphDicycle_inv_ne_self {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {c : Equiv.Perm V} (hc : isGraphDicycle G c) : c⁻¹ ≠ c := fun h ↦ by
  have hle : c.support.card ≤ 2 := hc.1.orderOf ▸ Nat.le_of_dvd (by decide)
    (orderOf_dvd_of_pow_eq_one (by rw [sq]; nth_rw 1 [← h]; exact inv_mul_cancel c))
  linarith [hc.2.1]

namespace SignedSimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Predicate for `B : BasicFigure V` to be a basic figure of `Sg` of order `k`. -/
@[expose] def IsBasicFigure (Sg : SignedSimpleGraph V) (k : ℕ) (B : BasicFigure V) : Prop :=
  (∀ e ∈ B.edges, e ∈ Sg.graph.edgeSet) ∧
    (∀ C ∈ B.cycles, ∃ c, isGraphDicycle Sg.graph c ∧ C = s(c, c⁻¹)) ∧
    (∀ ⦃e₁⦄, e₁ ∈ B.edges → ∀ ⦃e₂⦄, e₂ ∈ B.edges → e₁ ≠ e₂ → Disjoint e₁.toFinset e₂.toFinset) ∧
    (∀ ⦃C₁⦄, C₁ ∈ B.cycles → ∀ ⦃C₂⦄, C₂ ∈ B.cycles → C₁ ≠ C₂ →
      Disjoint (SimpleGraph.cycleSupport C₁) (SimpleGraph.cycleSupport C₂)) ∧
    (∀ ⦃e⦄, e ∈ B.edges → ∀ ⦃C⦄, C ∈ B.cycles → Disjoint e.toFinset (SimpleGraph.cycleSupport C)) ∧
    (B.edges.biUnion Sym2.toFinset ∪ B.cycles.biUnion SimpleGraph.cycleSupport).card = k

theorem isBasicFigure_def (Sg : SignedSimpleGraph V) (k : ℕ) (B : BasicFigure V) :
    Sg.IsBasicFigure k B ↔
      (∀ e ∈ B.edges, e ∈ Sg.graph.edgeSet) ∧
        (∀ C ∈ B.cycles, ∃ c, isGraphDicycle Sg.graph c ∧ C = s(c, c⁻¹)) ∧
        (∀ ⦃e₁⦄, e₁ ∈ B.edges → ∀ ⦃e₂⦄, e₂ ∈ B.edges → e₁ ≠ e₂ → Disjoint e₁.toFinset e₂.toFinset) ∧
        (∀ ⦃C₁⦄, C₁ ∈ B.cycles → ∀ ⦃C₂⦄, C₂ ∈ B.cycles → C₁ ≠ C₂ →
          Disjoint (SimpleGraph.cycleSupport C₁) (SimpleGraph.cycleSupport C₂)) ∧
        (∀ ⦃e⦄, e ∈ B.edges → ∀ ⦃C⦄, C ∈ B.cycles →
          Disjoint e.toFinset (SimpleGraph.cycleSupport C)) ∧
        (B.edges.biUnion Sym2.toFinset ∪ B.cycles.biUnion SimpleGraph.cycleSupport).card = k :=
  by rfl

/-- All permutations on `V` of support size `k` whose arcs belong to `G`. -/
@[expose] noncomputable def allRoutings (G : SimpleGraph V) (k : ℕ) : Finset (Equiv.Perm V) := by
  classical
  exact Finset.univ.filter fun σ : Equiv.Perm V ↦
    σ.support.card = k ∧ ∀ u ∈ σ.support, G.Adj u (σ u)

theorem mem_allRoutings_iff {G : SimpleGraph V} {k : ℕ} {σ : Equiv.Perm V} :
    σ ∈ allRoutings G k ↔ σ.support.card = k ∧ ∀ u ∈ σ.support, G.Adj u (σ u) := by
  classical simp [allRoutings]

/-- Sign product of `Sg` around a directed permutation cycle `c`. -/
@[expose] def permDicycleSign (Sg : SignedSimpleGraph V) (c : Equiv.Perm V) : ℤ :=
  ∏ u ∈ c.support, Sg.signInt s(u, c u)

theorem permDicycleSign_def (Sg : SignedSimpleGraph V) (c : Equiv.Perm V) :
    Sg.permDicycleSign c = ∏ u ∈ c.support, Sg.signInt s(u, c u) := by rfl

theorem permDicycleSign_inv (Sg : SignedSimpleGraph V) (c : Equiv.Perm V) :
    permDicycleSign Sg c⁻¹ = permDicycleSign Sg c := by
  rw [permDicycleSign, permDicycleSign, Equiv.Perm.support_inv]
  refine (Finset.prod_nbij (fun v ↦ c v) (fun _ hv ↦ Equiv.Perm.apply_mem_support.mpr hv)
    (fun _ _ _ _ h ↦ c.injective h)
    (fun u hu ↦ ⟨c⁻¹ u, by
      rw [← Equiv.Perm.support_inv] at hu ⊢; exact Equiv.Perm.apply_mem_support.mpr hu, by simp⟩)
    (fun v _ ↦ by simp [Sym2.eq_swap])).symm

private theorem permDicycleSign_swap_eq_one (Sg : SignedSimpleGraph V) {u v : V} (h : u ≠ v) :
    permDicycleSign Sg (Equiv.swap u v) = 1 := by
  rw [permDicycleSign, Equiv.Perm.support_swap h, Finset.prod_pair h]
  simp [Equiv.swap_apply_left, Equiv.swap_apply_right, Sym2.eq_swap]

/-- Integer sign `s(Z) ∈ {-1, 1}` of an undirected cycle component `Z = s(c, c⁻¹)`. -/
@[expose] def undirectedCycleSign (Sg : SignedSimpleGraph V) (C : Sym2 (Equiv.Perm V)) : ℤ :=
  C.lift ⟨fun c₁ c₂ ↦ if permDicycleSign Sg c₁ = permDicycleSign Sg c₂ then
    permDicycleSign Sg c₁ else 1, fun c₁ c₂ ↦ by
      dsimp only
      by_cases h1 : permDicycleSign Sg c₁ = permDicycleSign Sg c₂ <;>
        by_cases h2 : permDicycleSign Sg c₂ = permDicycleSign Sg c₁
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), h1]
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]⟩

theorem undirectedCycleSign_def (Sg : SignedSimpleGraph V) (C : Sym2 (Equiv.Perm V)) :
    Sg.undirectedCycleSign C =
      C.lift ⟨fun c₁ c₂ ↦ if permDicycleSign Sg c₁ = permDicycleSign Sg c₂ then
        permDicycleSign Sg c₁ else 1, fun c₁ c₂ ↦ by
          dsimp only
          by_cases h1 : permDicycleSign Sg c₁ = permDicycleSign Sg c₂ <;>
            by_cases h2 : permDicycleSign Sg c₂ = permDicycleSign Sg c₁
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
              ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), h1]
          · exact absurd h1.symm h2
          · exact absurd h2.symm h1
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
              ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]⟩ := by rfl

@[simp] theorem undirectedCycleSign_pair_inv (Sg : SignedSimpleGraph V) (c : Equiv.Perm V) :
    Sg.undirectedCycleSign s(c, c⁻¹) = permDicycleSign Sg c := by
  simp [undirectedCycleSign, permDicycleSign_inv Sg c]

/-- Extract the basic figure underlying a permutation `σ` (`2`-cycles become edges, cycles of
length `≥ 3` become unordered pairs `s(c, c⁻¹)`). -/
@[expose] def toBasicFigure (σ : Equiv.Perm V) : BasicFigure V where
  edges := (σ.cycleFactorsFinset.filter (fun c ↦ c.support.card = 2)).biUnion
    fun c ↦ c.support.image fun u ↦ s(u, c u)
  cycles := (σ.cycleFactorsFinset.filter (fun c ↦ 3 ≤ c.support.card)).image fun c ↦ s(c, c⁻¹)

theorem toBasicFigure_edges (σ : Equiv.Perm V) :
    (toBasicFigure σ).edges =
      (σ.cycleFactorsFinset.filter (fun c ↦ c.support.card = 2)).biUnion
        fun c ↦ c.support.image fun u ↦ s(u, c u) := by rfl

theorem toBasicFigure_cycles (σ : Equiv.Perm V) :
    (toBasicFigure σ).cycles =
      (σ.cycleFactorsFinset.filter (fun c ↦ 3 ≤ c.support.card)).image fun c ↦ s(c, c⁻¹) := by rfl

/-- Finite set `\pounds_k(Sg)` of all basic figures of order `k` in `Sg`. -/
@[expose] noncomputable def basicFigures (Sg : SignedSimpleGraph V) (k : ℕ) :
    Finset (BasicFigure V) :=
  (allRoutings Sg.graph k).image toBasicFigure

private def swapOfEdge (e : Sym2 V) : Equiv.Perm V := e.lift ⟨Equiv.swap, Equiv.swap_comm⟩

omit [Fintype V] in
private theorem sym2_eq_of_toFinset_eq {e₁ e₂ : Sym2 V} (h : e₁.toFinset = e₂.toFinset) :
    e₁ = e₂ := Sym2.ext fun x ↦ by simp only [← Sym2.mem_toFinset, h]

omit [Fintype V] in
private theorem isCycle_swapOfEdge {e : Sym2 V} (he : ¬ e.IsDiag) : (swapOfEdge e).IsCycle :=
  Sym2.ind (fun _ _ h ↦ Equiv.Perm.isCycle_swap (Sym2.mk_isDiag_iff.not.mp h)) e he

private theorem support_swapOfEdge {e : Sym2 V} (he : ¬ e.IsDiag) :
    (swapOfEdge e).support = e.toFinset :=
  Sym2.ind (fun _ _ h ↦
    (Equiv.Perm.support_swap (Sym2.mk_isDiag_iff.not.mp h)).trans Sym2.toFinset_mk_eq.symm) e he

private theorem card_support_swapOfEdge {e : Sym2 V} (he : ¬ e.IsDiag) :
    (swapOfEdge e).support.card = 2 := by
  rw [support_swapOfEdge he, Sym2.card_toFinset_of_not_isDiag e he]

private theorem adj_swapOfEdge {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet)
    {u : V} (hu : u ∈ (swapOfEdge e).support) : G.Adj u (swapOfEdge e u) :=
  Sym2.ind (fun a b (hab : G.Adj a b) hu ↦ by
    rw [swapOfEdge, Sym2.lift_mk, Equiv.Perm.support_swap (G.ne_of_adj hab)] at hu
    rcases Finset.mem_insert.mp hu with rfl | h
    · simpa [swapOfEdge] using hab
    · rw [Finset.mem_singleton.mp h]; simpa [swapOfEdge] using hab.symm) e he hu

private theorem isCycle_eq_swap_of_card_two {c : Equiv.Perm V} (hc : c.IsCycle)
    (h2 : c.support.card = 2) {u : V} (hu : u ∈ c.support) : c = Equiv.swap u (c u) := by
  have hsq : c ^ 2 = 1 := by rw [← h2, ← hc.orderOf, pow_orderOf_eq_one]
  exact hc.eq_swap_of_apply_apply_eq_self (Equiv.Perm.mem_support.mp hu)
    (by simpa [sq] using congrFun (congrArg DFunLike.coe hsq) u)

private theorem mem_toBasicFigure_edges_iff {σ : Equiv.Perm V} {e : Sym2 V} :
    e ∈ (toBasicFigure σ).edges ↔ ¬ e.IsDiag ∧ swapOfEdge e ∈ σ.cycleFactorsFinset := by
  simp only [toBasicFigure, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
  refine ⟨?_, fun ⟨hnd, hm⟩ ↦ Sym2.ind (fun u v hnd hm ↦ by
      rw [Sym2.mk_isDiag_iff] at hnd
      exact ⟨Equiv.swap u v, ⟨hm, by rw [Equiv.Perm.support_swap hnd, Finset.card_pair hnd]⟩,
        u, by simp [hnd], by simp⟩) e hnd hm⟩
  rintro ⟨c, ⟨hm, h2⟩, u, hu, rfl⟩
  refine ⟨by simpa [Sym2.mk_isDiag_iff] using (Equiv.Perm.mem_support.mp hu).symm, ?_⟩
  change Equiv.swap u (c u) ∈ σ.cycleFactorsFinset
  rwa [← isCycle_eq_swap_of_card_two (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hm).1 h2 hu]

private theorem mem_toBasicFigure_cycles_iff {σ : Equiv.Perm V} {C : Sym2 (Equiv.Perm V)} :
    C ∈ (toBasicFigure σ).cycles ↔
      ∃ c ∈ σ.cycleFactorsFinset, 3 ≤ c.support.card ∧ C = s(c, c⁻¹) := by
  simp only [toBasicFigure, Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨c, ⟨hm, h3⟩, hEq⟩ ↦ ⟨c, hm, h3, hEq.symm⟩,
    fun ⟨c, hm, h3, hEq⟩ ↦ ⟨c, ⟨hm, h3⟩, hEq.symm⟩⟩

private theorem isBasicFigure_toBasicFigure {G : SimpleGraph V} {k : ℕ} {σ : Equiv.Perm V}
    (hσ : σ ∈ allRoutings G k) (Sg : SignedSimpleGraph V) (hG : Sg.graph = G) :
    Sg.IsBasicFigure k (toBasicFigure σ) := by
  subst hG
  obtain ⟨hcard, hadj⟩ := mem_allRoutings_iff.mp hσ
  have hcadj : ∀ c ∈ σ.cycleFactorsFinset, ∀ u ∈ c.support, Sg.graph.Adj u (c u) :=
      fun c hc u hu ↦ by
    rw [(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 u hu]
    exact hadj u (Equiv.Perm.mem_cycleFactorsFinset_support_le hc hu)
  have hdisj := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ
  refine ⟨fun e he ↦ ?_, fun C hC ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_,
    fun C₁ hC₁ C₂ hC₂ hne ↦ ?_, fun e he C hC ↦ ?_, ?_⟩
  · obtain ⟨hnd, hm⟩ := mem_toBasicFigure_edges_iff.mp he
    induction e using Sym2.ind with
    | _ u v =>
      rw [Sym2.mk_isDiag_iff] at hnd
      simpa [Equiv.swap_apply_left] using hcadj (Equiv.swap u v) hm u (by simp [hnd])
  · obtain ⟨c, hm, h3, rfl⟩ := mem_toBasicFigure_cycles_iff.mp hC
    exact ⟨c, ⟨(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hm).1, h3, hcadj c hm⟩, rfl⟩
  · obtain ⟨h1, hm₁⟩ := mem_toBasicFigure_edges_iff.mp he₁
    obtain ⟨h2, hm₂⟩ := mem_toBasicFigure_edges_iff.mp he₂
    rw [← support_swapOfEdge h1, ← support_swapOfEdge h2]
    exact (hdisj hm₁ hm₂ fun hEq ↦ hne <| sym2_eq_of_toFinset_eq <| by
      rw [← support_swapOfEdge h1, ← support_swapOfEdge h2, hEq]).disjoint_support
  · obtain ⟨c₁, hm₁, _, rfl⟩ := mem_toBasicFigure_cycles_iff.mp hC₁
    obtain ⟨c₂, hm₂, _, rfl⟩ := mem_toBasicFigure_cycles_iff.mp hC₂
    rw [SimpleGraph.cycleSupport_pair_inv, SimpleGraph.cycleSupport_pair_inv]
    exact (hdisj hm₁ hm₂ fun hEq ↦ hne (by rw [hEq])).disjoint_support
  · obtain ⟨hnd, hme⟩ := mem_toBasicFigure_edges_iff.mp he
    obtain ⟨c, hmc, h3, rfl⟩ := mem_toBasicFigure_cycles_iff.mp hC
    rw [← support_swapOfEdge hnd, SimpleGraph.cycleSupport_pair_inv]
    exact (hdisj hme hmc fun hEq ↦ by
      have := card_support_swapOfEdge hnd; rw [hEq] at this; omega).disjoint_support
  · rw [← hcard]; congr 1; ext u
    rw [Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset]
    simp only [Finset.mem_union, Finset.mem_biUnion]
    refine ⟨?_, fun ⟨c, hmc, hu⟩ ↦ ?_⟩
    · rintro (⟨e, he, hu⟩ | ⟨C, hC, hu⟩)
      · obtain ⟨hnd, hme⟩ := mem_toBasicFigure_edges_iff.mp he
        exact ⟨swapOfEdge e, hme, by rwa [support_swapOfEdge hnd]⟩
      · obtain ⟨c, hmc, _, rfl⟩ := mem_toBasicFigure_cycles_iff.mp hC
        exact ⟨c, hmc, by rwa [SimpleGraph.cycleSupport_pair_inv] at hu⟩
    · have hc_cyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hmc).1
      have h2le := hc_cyc.two_le_card_support
      by_cases h2 : c.support.card = 2
      · refine Or.inl ⟨s(u, c u), mem_toBasicFigure_edges_iff.mpr
          ⟨by simpa [Sym2.mk_isDiag_iff] using (Equiv.Perm.mem_support.mp hu).symm, ?_⟩, by simp⟩
        change Equiv.swap u (c u) ∈ σ.cycleFactorsFinset
        rwa [← isCycle_eq_swap_of_card_two hc_cyc h2 hu]
      · exact Or.inr ⟨s(c, c⁻¹), mem_toBasicFigure_cycles_iff.mpr ⟨c, hmc, by omega, rfl⟩,
          by simpa [SimpleGraph.cycleSupport_pair_inv] using hu⟩

private theorem exists_allRouting_of_orient {Sg : SignedSimpleGraph V} {k : ℕ}
    {B : BasicFigure V} (hB : Sg.IsBasicFigure k B)
    (orient : Sym2 (Equiv.Perm V) → Equiv.Perm V)
    (horient : ∀ C ∈ B.cycles, isGraphDicycle Sg.graph (orient C) ∧ C = s(orient C, (orient C)⁻¹)) :
    ∃ σ ∈ allRoutings Sg.graph k,
      σ.cycleFactorsFinset = B.edges.image swapOfEdge ∪ B.cycles.image orient ∧
        toBasicFigure σ = B := by
  classical
  let s : Finset (Equiv.Perm V) := B.edges.image swapOfEdge ∪ B.cycles.image orient
  have hnd : ∀ e ∈ B.edges, ¬ e.IsDiag := fun e he ↦ Sg.graph.not_isDiag_of_mem_edgeSet (hB.1 e he)
  have hsw : ∀ e ∈ B.edges, (swapOfEdge e).support = e.toFinset :=
    fun e he ↦ support_swapOfEdge (hnd e he)
  have hcs : ∀ C ∈ B.cycles, (orient C).support = SimpleGraph.cycleSupport C := fun C hC ↦ by
    conv_rhs => rw [(horient C hC).2]
    exact (SimpleGraph.cycleSupport_pair_inv (orient C)).symm
  have hcyc : ∀ c ∈ s, c.IsCycle := fun c hc ↦ by
    simp only [s, Finset.mem_union, Finset.mem_image] at hc
    rcases hc with ⟨e, he, rfl⟩ | ⟨C, hC, rfl⟩
    · exact isCycle_swapOfEdge (hnd e he)
    · exact (horient C hC).1.1
  have hdisj : (s : Set (Equiv.Perm V)).Pairwise Equiv.Perm.Disjoint := fun c₁ hc₁ c₂ hc₂ hne ↦ by
    rw [Equiv.Perm.disjoint_iff_disjoint_support]
    simp only [Finset.mem_coe, s, Finset.mem_union, Finset.mem_image] at hc₁ hc₂
    rcases hc₁ with ⟨e₁, he₁, rfl⟩ | ⟨C₁, hC₁, rfl⟩ <;>
      rcases hc₂ with ⟨e₂, he₂, rfl⟩ | ⟨C₂, hC₂, rfl⟩
    · rw [hsw e₁ he₁, hsw e₂ he₂]; exact hB.2.2.1 he₁ he₂ fun h ↦ hne (by rw [h])
    · rw [hsw e₁ he₁, hcs C₂ hC₂]; exact hB.2.2.2.2.1 he₁ hC₂
    · rw [hcs C₁ hC₁, hsw e₂ he₂]; exact (hB.2.2.2.2.1 he₂ hC₁).symm
    · rw [hcs C₁ hC₁, hcs C₂ hC₂]; exact hB.2.2.2.1 hC₁ hC₂ fun h ↦ hne (by rw [h])
  let σ : Equiv.Perm V := s.noncommProd id (hdisj.mono' fun _ _ h ↦ h.commute)
  have hcf : σ.cycleFactorsFinset = s :=
    Equiv.Perm.cycleFactorsFinset_eq_finset.mpr ⟨hcyc, hdisj, rfl⟩
  have hsupp : σ.support = B.edges.biUnion Sym2.toFinset ∪
      B.cycles.biUnion SimpleGraph.cycleSupport := by
    ext u
    rw [Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset, hcf]
    simp only [s, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
    exact ⟨fun ⟨_, h, hu⟩ ↦ h.elim (fun ⟨e, he, hEq⟩ ↦ Or.inl ⟨e, he, hsw e he ▸ hEq ▸ hu⟩)
        (fun ⟨C, hC, hEq⟩ ↦ Or.inr ⟨C, hC, hcs C hC ▸ hEq ▸ hu⟩),
      fun h ↦ h.elim (fun ⟨e, he, hu⟩ ↦ ⟨swapOfEdge e, Or.inl ⟨e, he, rfl⟩, (hsw e he).symm ▸ hu⟩)
        (fun ⟨C, hC, hu⟩ ↦ ⟨orient C, Or.inr ⟨C, hC, rfl⟩, (hcs C hC).symm ▸ hu⟩)⟩
  refine ⟨σ, mem_allRoutings_iff.mpr ⟨by rw [hsupp, hB.2.2.2.2.2], fun u hu ↦ ?_⟩, hcf, ?_⟩
  · obtain ⟨c, hc, huc⟩ := Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp hu
    rw [← (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 u huc]
    rw [hcf] at hc
    simp only [s, Finset.mem_union, Finset.mem_image] at hc
    rcases hc with ⟨e, he, rfl⟩ | ⟨C, hC, rfl⟩
    · exact adj_swapOfEdge (hB.1 e he) huc
    · exact (horient C hC).1.2.2 u huc
  · ext e
    · rw [mem_toBasicFigure_edges_iff, hcf]; simp only [s, Finset.mem_union, Finset.mem_image]
      refine ⟨?_, fun he ↦ ⟨hnd e he, Or.inl ⟨e, he, rfl⟩⟩⟩
      rintro ⟨he_nd, ⟨e', he', hEq⟩ | ⟨C, hC, hEq⟩⟩
      · exact (sym2_eq_of_toFinset_eq <| (hsw e' he').symm.trans
          (by rw [hEq, support_swapOfEdge he_nd])) ▸ he'
      · have h2 := card_support_swapOfEdge he_nd
        rw [← hEq] at h2; linarith [(horient C hC).1.2.1]
    · rw [mem_toBasicFigure_cycles_iff, hcf]; simp only [s, Finset.mem_union, Finset.mem_image]
      refine ⟨?_, fun hC ↦ ⟨orient e, Or.inr ⟨e, hC, rfl⟩,
        (horient e hC).1.2.1, (horient e hC).2⟩⟩
      rintro ⟨c, (⟨e', he', rfl⟩ | ⟨C', hC', rfl⟩), h3, rfl⟩
      · have h2 := card_support_swapOfEdge (hnd e' he'); omega
      · rwa [← (horient C' hC').2]

@[simp, grind =] theorem mem_basicFigures_iff {Sg : SignedSimpleGraph V} {k : ℕ}
    {B : BasicFigure V} : B ∈ Sg.basicFigures k ↔ Sg.IsBasicFigure k B := by
  rw [basicFigures, Finset.mem_image]
  refine ⟨fun ⟨_, hσ, hEq⟩ ↦ hEq ▸ isBasicFigure_toBasicFigure hσ Sg rfl, fun hB ↦ ?_⟩
  classical
  let orient : Sym2 (Equiv.Perm V) → Equiv.Perm V := fun C ↦
    if hC : C ∈ B.cycles then (hB.2.1 C hC).choose else 1
  obtain ⟨σ, hσ, _, hto⟩ := exists_allRouting_of_orient hB orient fun C hC ↦ by
    simp only [orient, hC, ↓reduceDIte]; exact (hB.2.1 C hC).choose_spec
  exact ⟨σ, hσ, hto⟩

private noncomputable def linSubOfPerm (σ : Equiv.Perm V) : LinearSubdigraph V where
  arcs := σ.support.image fun u ↦ (u, σ u)

private theorem linSubOfPerm_toPerm (σ : Equiv.Perm V) : (linSubOfPerm σ).toPerm = σ := by
  classical
  have hlin : LinearSubdigraph.IsLinearArcSet (linSubOfPerm σ).arcs := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 (hu : u₁ = u₂)
      subst hu
      rcases Finset.mem_image.mp h1 with ⟨a, _, ha⟩
      rcases Finset.mem_image.mp h2 with ⟨b, _, hb⟩
      rcases Prod.mk.inj ha with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hb with ⟨hba, rfl⟩
      rw [hba]
    · rintro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 (hv : v₁ = v₂)
      subst hv
      rcases Finset.mem_image.mp h1 with ⟨a, _, ha⟩
      rcases Finset.mem_image.mp h2 with ⟨b, _, hb⟩
      rcases Prod.mk.inj ha with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hb with ⟨rfl, hvb⟩
      have hab : a = b := σ.injective hvb.symm
      subst hab; rfl
    · ext x
      simp only [linSubOfPerm, Finset.mem_image, Prod.exists]
      constructor
      · rintro ⟨u, v, ⟨a, ha, huv⟩, hEq⟩
        rcases Prod.mk.inj huv with ⟨rfl, rfl⟩
        subst hEq
        exact ⟨σ⁻¹ a, a, ⟨σ⁻¹ a, Equiv.Perm.mem_support.mpr (by
          intro h; apply Equiv.Perm.mem_support.mp ha
          simpa using congrArg σ h), by simp⟩, rfl⟩
      · rintro ⟨u, v, ⟨a, ha, huv⟩, hEq⟩
        rcases Prod.mk.inj huv with ⟨rfl, rfl⟩
        subst hEq
        exact ⟨σ a, σ (σ a), ⟨σ a, Equiv.Perm.apply_mem_support.mpr ha, rfl⟩, rfl⟩
  ext u
  rw [LinearSubdigraph.toPerm_eq_of_isLinear hlin]
  by_cases hu : u ∈ σ.support
  · exact LinearSubdigraph.nextOfArcs_eq_of_mem hlin.1
      (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
  · rw [Equiv.Perm.notMem_support.mp hu]
    refine LinearSubdigraph.nextOfArcs_eq_self_of_notMem fun v hv ↦ ?_
    rcases Finset.mem_image.mp hv with ⟨a, ha, hEq⟩
    rcases Prod.mk.inj hEq with ⟨rfl, _⟩
    exact hu ha

private theorem linSubOfPerm_componentCount (σ : Equiv.Perm V) :
    (linSubOfPerm σ).componentCount = σ.cycleFactorsFinset.card := by
  classical
  rw [LinearSubdigraph.componentCount_def, LinearSubdigraph.cycles_def]
  let f : Equiv.Perm V → Finset (V × V) := fun c ↦ c.support.image fun u ↦ (u, σ u)
  have hto : ∀ u v : V, (linSubOfPerm σ).toPerm.SameCycle u v ↔ σ.SameCycle u v := by
    rw [linSubOfPerm_toPerm]; exact fun _ _ ↦ .rfl
  have hmap : (linSubOfPerm σ).arcs.image (linSubOfPerm σ).cycleOfArc =
      σ.cycleFactorsFinset.image f := by
    ext Z
    simp only [Finset.mem_image, linSubOfPerm, f]
    constructor
    · rintro ⟨e, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨σ.cycleOf u, Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hu, ?_⟩
      ext ⟨a, b⟩
      simp only [LinearSubdigraph.mem_cycleOfArc_iff, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨x, hx, rfl, rfl⟩
        have hsc := (Equiv.Perm.mem_support_cycleOf_iff' (Equiv.Perm.mem_support.mp hu)).mp hx
        exact ⟨⟨x, Equiv.Perm.mem_cycleFactorsFinset_support_le
          (Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hu) hx, rfl, rfl⟩,
          (hto u x).mpr hsc⟩
      · rintro ⟨⟨x, _, rfl, rfl⟩, hsc⟩
        exact ⟨x, (Equiv.Perm.mem_support_cycleOf_iff' (Equiv.Perm.mem_support.mp hu)).mpr
          ((hto u x).mp hsc), rfl, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      have hpos : 0 < c.support.card := lt_of_lt_of_le (by decide)
        (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.two_le_card_support
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      have huσ : u ∈ σ.support := Equiv.Perm.mem_cycleFactorsFinset_support_le hc hu
      have hcf : σ.cycleOf u = c := by
        by_contra hne
        have hdisj := (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ
          (Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr huσ) hc hne).disjoint_support
        exact Finset.disjoint_left.mp hdisj
          ((Equiv.Perm.mem_support_cycleOf_iff' (Equiv.Perm.mem_support.mp huσ)).mpr .rfl) hu
      refine ⟨(u, σ u), ⟨u, huσ, rfl⟩, ?_⟩
      ext ⟨a, b⟩
      simp only [LinearSubdigraph.mem_cycleOfArc_iff, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨x, _, rfl, rfl⟩, hsc⟩
        rw [← hcf]
        exact ⟨x, (Equiv.Perm.mem_support_cycleOf_iff' (Equiv.Perm.mem_support.mp huσ)).mpr
          ((hto u x).mp hsc), rfl, rfl⟩
      · rintro ⟨x, hx, rfl, rfl⟩
        rw [← hcf] at hx
        have hsc := (Equiv.Perm.mem_support_cycleOf_iff' (Equiv.Perm.mem_support.mp huσ)).mp hx
        exact ⟨⟨x, Equiv.Perm.mem_cycleFactorsFinset_support_le
          (Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr huσ) hx, rfl, rfl⟩,
          (hto u x).mpr hsc⟩
  rw [hmap]
  refine Finset.card_image_of_injOn fun c₁ hc₁ c₂ hc₂ hEq ↦ ?_
  by_contra hne
  have hdisj := (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ hc₁ hc₂ hne).disjoint_support
  have hpos : 0 < c₁.support.card := lt_of_lt_of_le (by decide)
    (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₁).1.two_le_card_support
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  have hu2 : (u, σ u) ∈ f c₂ := hEq ▸ Finset.mem_image.mpr ⟨u, hu, rfl⟩
  rcases Finset.mem_image.mp hu2 with ⟨v, hv, hEq2⟩
  have huv : u = v := (congrArg Prod.fst hEq2).symm
  exact Finset.disjoint_left.mp hdisj hu (huv ▸ hv)

private theorem toBasicFigure_componentCount (σ : Equiv.Perm V) :
    (toBasicFigure σ).componentCount = σ.cycleFactorsFinset.card := by
  rw [BasicFigure.componentCount]
  have he_bij : (toBasicFigure σ).edges.card =
      (σ.cycleFactorsFinset.filter fun c ↦ c.support.card = 2).card := by
    refine Finset.card_bij (fun e _ ↦ swapOfEdge e) ?_ ?_ ?_
    · intro e he
      obtain ⟨hnd, hmem⟩ := mem_toBasicFigure_edges_iff.mp he
      exact Finset.mem_filter.mpr ⟨hmem, card_support_swapOfEdge hnd⟩
    · intro e₁ he₁ e₂ he₂ hEq
      have h1 := (mem_toBasicFigure_edges_iff.mp he₁).1
      have h2 := (mem_toBasicFigure_edges_iff.mp he₂).1
      exact sym2_eq_of_toFinset_eq <| by
        rw [← support_swapOfEdge h1, ← support_swapOfEdge h2, hEq]
    · intro c hc
      obtain ⟨hm, h2⟩ := Finset.mem_filter.mp hc
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < c.support.card)
      have hne : u ≠ c u := (Equiv.Perm.mem_support.mp hu).symm
      refine ⟨s(u, c u), mem_toBasicFigure_edges_iff.mpr ⟨by simpa [Sym2.mk_isDiag_iff], ?_⟩,
        ?_⟩
      · change Equiv.swap u (c u) ∈ σ.cycleFactorsFinset
        rwa [← isCycle_eq_swap_of_card_two (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hm).1 h2 hu]
      · exact (isCycle_eq_swap_of_card_two
          (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hm).1 h2 hu).symm
  have hc_bij : (toBasicFigure σ).cycles.card =
      (σ.cycleFactorsFinset.filter fun c ↦ 3 ≤ c.support.card).card := by
    dsimp only [toBasicFigure]
    refine Finset.card_image_of_injOn (f := fun c : Equiv.Perm V ↦ s(c, c⁻¹))
      fun c₁ hc₁ c₂ hc₂ hEq ↦ ?_
    obtain ⟨hm1, _⟩ := Finset.mem_filter.mp hc₁
    obtain ⟨hm2, _⟩ := Finset.mem_filter.mp hc₂
    rcases Sym2.eq_iff.mp hEq with ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · have hsupp : c₁.support = c₂.support := by rw [h, Equiv.Perm.support_inv]
      by_contra hne
      have hdisj := (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ hm1 hm2 hne).disjoint_support
      rw [hsupp] at hdisj
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < c₂.support.card)
      exact Finset.disjoint_left.mp hdisj hu hu
  have hpart : (σ.cycleFactorsFinset.filter fun c ↦ c.support.card = 2).card +
      (σ.cycleFactorsFinset.filter fun c ↦ 3 ≤ c.support.card).card =
      σ.cycleFactorsFinset.card := by
    have hcomp : (σ.cycleFactorsFinset.filter fun c ↦ 3 ≤ c.support.card) =
        σ.cycleFactorsFinset.filter fun c ↦ ¬ c.support.card = 2 := by
      ext c
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro hm
      have h2 := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hm).1.two_le_card_support
      omega
    rw [hcomp]
    exact Finset.card_filter_add_card_filter_not (fun c : Equiv.Perm V ↦ c.support.card = 2)
  rw [he_bij, hc_bij, hpart]

private theorem prod_permDicycleSign_eq (Sg : SignedSimpleGraph V) {k : ℕ} {σ : Equiv.Perm V}
    (hσ : σ ∈ allRoutings Sg.graph k) :
    Sg.toSymmSignedDigraph.linearSign (linSubOfPerm σ) =
      ∏ C ∈ (toBasicFigure σ).cycles, Sg.undirectedCycleSign C := by
  have hadj : ∀ u ∈ σ.support, Sg.graph.Adj u (σ u) := (mem_allRoutings_iff.mp hσ).2
  have hlin : Sg.toSymmSignedDigraph.linearSign (linSubOfPerm σ) =
      ∏ c ∈ σ.cycleFactorsFinset, permDicycleSign Sg c := by
    have hdisj := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ
    have hsupp : σ.support = σ.cycleFactorsFinset.biUnion Equiv.Perm.support := by
      ext x; rw [Finset.mem_biUnion]
      exact Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset
    rw [SignedDigraph.linearSign_eq_prod_arcs, linSubOfPerm,
      Finset.prod_image (fun x _ y _ h ↦ congrArg Prod.fst h), hsupp,
      Finset.prod_biUnion (fun c₁ hc₁ c₂ hc₂ hne ↦ (hdisj hc₁ hc₂ hne).disjoint_support)]
    refine Finset.prod_congr rfl fun c hc ↦ ?_
    rw [permDicycleSign]
    refine Finset.prod_congr rfl fun u hu ↦ ?_
    have hGu : Sg.graph.Adj u (σ u) := hadj u (Equiv.Perm.mem_cycleFactorsFinset_support_le hc hu)
    have hσc : c u = σ u := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 u hu
    rw [← hσc] at hGu ⊢
    have hsg : Sg.toSymmSignedDigraph.sign u (c u) = Sg.signInt s(u, c u) :=
      Sg.toSymmSignedDigraph_sign_of_adj hGu
    rw [hsg]
  rw [hlin, ← Finset.prod_filter_mul_prod_filter_not σ.cycleFactorsFinset
    (fun c : Equiv.Perm V ↦ 3 ≤ c.support.card) (permDicycleSign Sg)]
  have htwo : ∏ c ∈ σ.cycleFactorsFinset.filter (fun c ↦ ¬ 3 ≤ c.support.card),
      permDicycleSign Sg c = 1 := by
    refine Finset.prod_eq_one fun c hc ↦ ?_
    rcases Finset.mem_filter.mp hc with ⟨hm, hnot⟩
    have hcyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hm).1
    have h2 : c.support.card = 2 := by have := hcyc.two_le_card_support; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < c.support.card)
    rw [isCycle_eq_swap_of_card_two hcyc h2 hu]
    exact permDicycleSign_swap_eq_one Sg (Equiv.Perm.mem_support.mp hu).symm
  rw [htwo, mul_one]
  dsimp only [toBasicFigure]
  refine (Finset.prod_congr rfl fun c _ ↦ (undirectedCycleSign_pair_inv Sg c).symm).trans ?_
  refine (Finset.prod_image (f := Sg.undirectedCycleSign)
    (g := fun c : Equiv.Perm V ↦ s(c, c⁻¹)) fun c₁ hc₁ c₂ hc₂ hEq ↦ ?_).symm
  obtain ⟨hm1, _⟩ := Finset.mem_filter.mp hc₁
  obtain ⟨hm2, _⟩ := Finset.mem_filter.mp hc₂
  rcases Sym2.eq_iff.mp hEq with ⟨h, _⟩ | ⟨h, _⟩
  · exact h
  · have hsupp : c₁.support = c₂.support := by rw [h, Equiv.Perm.support_inv]
    by_contra hne
    have hdisj := (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ hm1 hm2 hne).disjoint_support
    rw [hsupp] at hdisj
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < c₂.support.card)
    exact Finset.disjoint_left.mp hdisj hu hu

/-- Undirected Sachs coefficient formula: for any finite signed simple graph `Sg` and `k : ℕ`,
the `k`-th coefficient `c_k` of `φ_{Sg}(x)` equals
`∑_{L ∈ \pounds_k(Sg)} (-1)^{p(L)} 2^{c(L)} ∏_{Z ∈ c(L)} s(Z)`. -/
theorem skewCharpolyCoeff_eq_sum_basicFigures (Sg : SignedSimpleGraph V) (k : ℕ) :
    (Sg.adjMatrix ℝ).skewCharpolyCoeff k =
      ∑ B ∈ Sg.basicFigures k,
        (-1 : ℝ) ^ B.componentCount * (2 : ℝ) ^ B.cycleCount *
          ∏ Z ∈ B.cycles, (Sg.undirectedCycleSign Z : ℝ) := by
  classical
  change (Sg.toSymmSignedDigraph.adjMatrix ℝ).skewCharpolyCoeff k = _
  rw [Sg.toSymmSignedDigraph.skewCharpolyCoeff_eq_sum_linearSubdigraphs k]
  have hlin_bij :
      ∑ L ∈ Sg.toSymmSignedDigraph.linearSubdigraphs k,
        (-1 : ℝ) ^ L.componentCount * ∏ Z ∈ L.cycles, (Sg.toSymmSignedDigraph.cycleSign Z : ℝ) =
      ∑ σ ∈ allRoutings Sg.graph k,
        (-1 : ℝ) ^ (toBasicFigure σ).componentCount *
          ∏ C ∈ (toBasicFigure σ).cycles, (Sg.undirectedCycleSign C : ℝ) := by
    symm
    refine Finset.sum_nbij linSubOfPerm ?_ ?_ ?_ ?_
    · intro σ hσ
      obtain ⟨hcard, hadj⟩ := mem_allRoutings_iff.mp hσ
      refine SignedDigraph.mem_linearSubdigraphs_iff.mpr ⟨fun e he ↦ ?_, ?_, ?_⟩
      · rcases Finset.mem_image.mp he with ⟨u, hu, rfl⟩
        exact (toSymmSignedDigraph_digraph_adj Sg u (σ u)).mpr (hadj u hu)
      · refine ⟨?_, ?_, ?_⟩
        · rintro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 (hu : u₁ = u₂)
          subst hu
          rcases Finset.mem_image.mp h1 with ⟨a, _, ha⟩
          rcases Finset.mem_image.mp h2 with ⟨b, _, hb⟩
          rcases Prod.mk.inj ha with ⟨rfl, rfl⟩
          rcases Prod.mk.inj hb with ⟨hba, rfl⟩
          rw [hba]
        · rintro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 (hv : v₁ = v₂)
          subst hv
          rcases Finset.mem_image.mp h1 with ⟨a, _, ha⟩
          rcases Finset.mem_image.mp h2 with ⟨b, _, hb⟩
          rcases Prod.mk.inj ha with ⟨rfl, rfl⟩
          rcases Prod.mk.inj hb with ⟨rfl, hvb⟩
          have hab : a = b := σ.injective hvb.symm
          subst hab; rfl
        · ext u
          simp only [linSubOfPerm, Finset.mem_image]
          constructor
          · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
            exact ⟨(σ⁻¹ a, a), ⟨σ⁻¹ a, Equiv.Perm.mem_support.mpr (fun h ↦
              Equiv.Perm.mem_support.mp ha (by simpa using congrArg σ h)), by simp⟩, rfl⟩
          · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
            exact ⟨(σ a, σ (σ a)), ⟨σ a, Equiv.Perm.apply_mem_support.mpr ha, rfl⟩, rfl⟩
      · rw [linSubOfPerm, Finset.card_image_of_injective _ (fun x y h ↦ congrArg Prod.fst h),
          hcard]
    · intro σ₁ _ σ₂ _ hEq
      ext u
      by_cases h1 : u ∈ σ₁.support
      · have hm : (u, σ₁ u) ∈ (linSubOfPerm σ₂).arcs := by
          rw [← hEq]; exact Finset.mem_image.mpr ⟨u, h1, rfl⟩
        rcases Finset.mem_image.mp hm with ⟨v, _, hv⟩
        rcases Prod.mk.inj hv with ⟨rfl, hEq'⟩
        exact hEq'.symm
      · have h2 : u ∉ σ₂.support := by
          intro h2
          have hm : (u, σ₂ u) ∈ (linSubOfPerm σ₁).arcs := by
            rw [hEq]; exact Finset.mem_image.mpr ⟨u, h2, rfl⟩
          rcases Finset.mem_image.mp hm with ⟨v, hv, hEq1⟩
          rcases Prod.mk.inj hEq1 with ⟨rfl, _⟩
          exact h1 hv
        rw [Equiv.Perm.notMem_support.mp h1, Equiv.Perm.notMem_support.mp h2]
    · intro L hL
      have hL' := SignedDigraph.mem_linearSubdigraphs_iff.mp (Finset.mem_coe.mp hL)
      refine ⟨L.toPerm, Finset.mem_coe.mpr (mem_allRoutings_iff.mpr ⟨?_, ?_⟩), ?_⟩
      · rw [← hL'.2.2]
        refine Finset.card_bij (fun u _ ↦ (u, L.toPerm u)) ?_ ?_ ?_
        · intro u hu
          have hex : ∃ v : V, (u, v) ∈ L.arcs := by
            by_contra hnex
            exact Equiv.Perm.mem_support.mp hu
              (LinearSubdigraph.toPerm_eq_self_of_notMem hL'.2.1 fun v hv ↦ hnex ⟨v, hv⟩)
          rcases hex with ⟨v, hv⟩
          have hnext : L.toPerm u = v := LinearSubdigraph.toPerm_eq_of_mem hL'.2.1 hv
          rwa [hnext]
        · intro u₁ _ u₂ _ h; exact congrArg Prod.fst h
        · rintro ⟨u, v⟩ huv
          have hnext : L.toPerm u = v := LinearSubdigraph.toPerm_eq_of_mem hL'.2.1 huv
          have hne : u ≠ v := Sg.graph.ne_of_adj
            ((toSymmSignedDigraph_digraph_adj Sg u v).mp (hL'.1 (u, v) huv))
          refine ⟨u, Equiv.Perm.mem_support.mpr (hnext ▸ hne.symm), by simp [hnext]⟩
      · intro u hu
        have hex : ∃ v : V, (u, v) ∈ L.arcs := by
          by_contra hnex
          exact Equiv.Perm.mem_support.mp hu
            (LinearSubdigraph.toPerm_eq_self_of_notMem hL'.2.1 fun v hv ↦ hnex ⟨v, hv⟩)
        rcases hex with ⟨v, hv⟩
        have hnext : L.toPerm u = v := LinearSubdigraph.toPerm_eq_of_mem hL'.2.1 hv
        rw [hnext]
        exact (toSymmSignedDigraph_digraph_adj Sg u v).mp (hL'.1 (u, v) hv)
      · ext ⟨u, v⟩
        simp only [linSubOfPerm, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨a, ha, rfl, rfl⟩
          have hex : ∃ w : V, (a, w) ∈ L.arcs := by
            by_contra hnex
            exact Equiv.Perm.mem_support.mp ha
              (LinearSubdigraph.toPerm_eq_self_of_notMem hL'.2.1 fun w hw ↦ hnex ⟨w, hw⟩)
          rcases hex with ⟨w, hw⟩
          have hnext : L.toPerm a = w := LinearSubdigraph.toPerm_eq_of_mem hL'.2.1 hw
          rwa [hnext]
        · intro huv
          have hnext : L.toPerm u = v := LinearSubdigraph.toPerm_eq_of_mem hL'.2.1 huv
          have hne : u ≠ v := Sg.graph.ne_of_adj
            ((toSymmSignedDigraph_digraph_adj Sg u v).mp (hL'.1 (u, v) huv))
          exact ⟨u, Equiv.Perm.mem_support.mpr (hnext ▸ hne.symm), rfl, hnext⟩
    · intro σ hσ
      have hprod : ∏ Z ∈ (linSubOfPerm σ).cycles, (Sg.toSymmSignedDigraph.cycleSign Z : ℝ) =
          (Sg.toSymmSignedDigraph.linearSign (linSubOfPerm σ) : ℝ) := by
        rw [SignedDigraph.linearSign_def]; push_cast; rfl
      rw [hprod, linSubOfPerm_componentCount, toBasicFigure_componentCount,
        prod_permDicycleSign_eq Sg hσ]
      simp
  rw [hlin_bij, basicFigures]
  rw [← Finset.sum_fiberwise_of_maps_to (fun σ hσ ↦ Finset.mem_image_of_mem toBasicFigure hσ)]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  rw [← basicFigures] at hB
  have hB' := mem_basicFigures_iff.mp hB
  let base : Sym2 (Equiv.Perm V) → Equiv.Perm V := fun C ↦
    if hC : C ∈ B.cycles then (hB'.2.1 C hC).choose else 1
  have hbase : ∀ C ∈ B.cycles, isGraphDicycle Sg.graph (base C) ∧ C = s(base C, (base C)⁻¹) :=
    fun C hC ↦ by simp only [base, hC, ↓reduceDIte]; exact (hB'.2.1 C hC).choose_spec
  let orientOf (b : B.cycles → Bool) (C : Sym2 (Equiv.Perm V)) : Equiv.Perm V :=
    if hC : C ∈ B.cycles then if b ⟨C, hC⟩ then base C else (base C)⁻¹ else 1
  have horientOf : ∀ (b : B.cycles → Bool) (C : Sym2 (Equiv.Perm V)), C ∈ B.cycles →
      isGraphDicycle Sg.graph (orientOf b C) ∧ C = s(orientOf b C, (orientOf b C)⁻¹) := by
    intro b C hC
    simp only [orientOf, hC, ↓reduceDIte]
    rcases hbase C hC with ⟨hd, hEq⟩
    cases b ⟨C, hC⟩
    · exact ⟨isGraphDicycle_inv hd, hEq.trans Sym2.eq_swap⟩
    · exact ⟨hd, hEq⟩
  let fiber := (allRoutings Sg.graph k).filter fun σ ↦ toBasicFigure σ = B
  have hfib_card : fiber.card = 2 ^ B.cycleCount := by
    rw [BasicFigure.cycleCount, ← Fintype.card_bool, ← Fintype.card_coe B.cycles,
      ← Fintype.card_fun]
    change fiber.card = (Finset.univ : Finset (B.cycles → Bool)).card
    symm
    refine Finset.card_bij (fun b _ ↦ (exists_allRouting_of_orient hB' (orientOf b)
      (horientOf b)).choose) ?_ ?_ ?_
    · intro b _
      have hs := (exists_allRouting_of_orient hB' (orientOf b) (horientOf b)).choose_spec
      exact Finset.mem_filter.mpr ⟨hs.1, hs.2.2⟩
    · intro b₁ _ b₂ _ hEq
      have hs1 := (exists_allRouting_of_orient hB' (orientOf b₁) (horientOf b₁)).choose_spec
      have hs2 := (exists_allRouting_of_orient hB' (orientOf b₂) (horientOf b₂)).choose_spec
      ext ⟨C, hC⟩
      have hmem1 : orientOf b₁ C ∈ (exists_allRouting_of_orient hB' (orientOf b₂)
          (horientOf b₂)).choose.cycleFactorsFinset := by
        rw [← hEq, hs1.2.1]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hC)
      rw [hs2.2.1, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hmem1
      rcases hmem1 with ⟨e, he_mem, he⟩ | ⟨C', hC', hCeq⟩
      · have h3 := (horientOf b₁ C hC).1.2.1
        have hnd : ¬ e.IsDiag := Sg.graph.not_isDiag_of_mem_edgeSet (hB'.1 e he_mem)
        have h2 := card_support_swapOfEdge hnd
        rw [he] at h2; omega
      · have hpair :
            s(orientOf b₁ C, (orientOf b₁ C)⁻¹) = s(orientOf b₂ C', (orientOf b₂ C')⁻¹) := by
          rw [hCeq]
        rw [← (horientOf b₁ C hC).2, ← (horientOf b₂ C' hC').2] at hpair
        subst hpair
        have hb := hCeq
        simp only [orientOf, hC, ↓reduceDIte] at hb
        have hne_inv : (base C)⁻¹ ≠ base C := isGraphDicycle_inv_ne_self (hbase C hC).1
        cases hb1 : b₁ ⟨C, hC⟩ <;> cases hb2 : b₂ ⟨C, hC⟩
        · rfl
        · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hb
          exact absurd hb.symm hne_inv
        · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hb
          exact absurd hb hne_inv
        · rfl
    · intro σ hσ
      rcases Finset.mem_filter.mp hσ with ⟨hσ_all, htoB⟩
      have hchoose : ∀ C : B.cycles, ∃ b0 : Bool,
          (if b0 then base C.1 else (base C.1)⁻¹) ∈ σ.cycleFactorsFinset := by
        intro ⟨C, hC⟩
        have hC' : C ∈ (toBasicFigure σ).cycles := htoB.symm ▸ hC
        rcases mem_toBasicFigure_cycles_iff.mp hC' with ⟨c, hc, _, hCeq⟩
        rw [(hbase C hC).2] at hCeq
        rcases Sym2.eq_iff.mp hCeq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact ⟨true, by simpa using h1 ▸ hc⟩
        · exact ⟨false, by simpa using h1 ▸ hc⟩
      let b : B.cycles → Bool := fun C ↦ (hchoose C).choose
      refine ⟨b, Finset.mem_univ b, ?_⟩
      have hs := (exists_allRouting_of_orient hB' (orientOf b) (horientOf b)).choose_spec
      set σ' := (exists_allRouting_of_orient hB' (orientOf b) (horientOf b)).choose
      rw [← Equiv.Perm.cycleFactorsFinset_noncommProd σ',
        ← Equiv.Perm.cycleFactorsFinset_noncommProd σ]
      congr 1
      rw [hs.2.1]
      ext c
      simp only [Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨e, he, rfl⟩ | ⟨C, hC, rfl⟩)
        · have he' : e ∈ (toBasicFigure σ).edges := htoB.symm ▸ he
          exact (mem_toBasicFigure_edges_iff.mp he').2
        · simpa [orientOf, hC, b] using (hchoose ⟨C, hC⟩).choose_spec
      · intro hc
        have h2le := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.two_le_card_support
        by_cases h2 : c.support.card = 2
        · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < c.support.card)
          have he : s(u, c u) ∈ B.edges := by
            rw [← htoB]
            exact mem_toBasicFigure_edges_iff.mpr
              ⟨by simpa [Sym2.mk_isDiag_iff] using (Equiv.Perm.mem_support.mp hu).symm, by
                change Equiv.swap u (c u) ∈ σ.cycleFactorsFinset
                rwa [← isCycle_eq_swap_of_card_two
                  (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1 h2 hu]⟩
          left
          refine ⟨s(u, c u), he, ?_⟩
          exact (isCycle_eq_swap_of_card_two
            (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1 h2 hu).symm
        · have hC : s(c, c⁻¹) ∈ B.cycles := by
            rw [← htoB]
            exact mem_toBasicFigure_cycles_iff.mpr ⟨c, hc, by omega, rfl⟩
          right
          refine ⟨s(c, c⁻¹), hC, ?_⟩
          have hmem_b := (hchoose ⟨s(c, c⁻¹), hC⟩).choose_spec
          have hsame : s(orientOf b s(c, c⁻¹), (orientOf b s(c, c⁻¹))⁻¹) = s(c, c⁻¹) :=
            (horientOf b s(c, c⁻¹) hC).2.symm
          rcases Sym2.eq_iff.mp hsame with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact h1
          · by_contra hne
            have hdisj := (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ
              (by simpa [orientOf, hC, b] using hmem_b) hc hne).disjoint_support
            rw [h1, Equiv.Perm.support_inv] at hdisj
            obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < c.support.card)
            exact Finset.disjoint_left.mp hdisj hu hu
  have hconst : ∑ σ ∈ fiber,
      (-1 : ℝ) ^ (toBasicFigure σ).componentCount *
        ∏ C ∈ (toBasicFigure σ).cycles, (Sg.undirectedCycleSign C : ℝ) =
      ∑ _σ ∈ fiber,
        (-1 : ℝ) ^ B.componentCount * ∏ C ∈ B.cycles, (Sg.undirectedCycleSign C : ℝ) := by
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    rw [(Finset.mem_filter.mp hσ).2]
  rw [hconst, Finset.sum_const, hfib_card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

end SignedSimpleGraph

end UndirectedSachs

/-! ### 2. Cycle Bridge and Acharya's Spectral Criterion (Theorem 1.3) -/

section AcharyaCriterion

namespace SignedDigraph

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem cycle_exists_isDirectedCycle'_of_mem_cycles {S : SignedDigraph V} {k : ℕ}
    {L : LinearSubdigraph V} (hL : S.IsLinearSubdigraph k L) {Z : Finset (V × V)}
    (hZ : Z ∈ L.cycles) :
    ∃ C : List V, S.IsDirectedCycle' C ∧ C.length = Z.card ∧
      S.cycleSign Z = S.cycleSignList C := by
  classical
  rcases Finset.mem_image.mp hZ with ⟨⟨u₀, v₀⟩, he₀, rfl⟩
  let σ : Equiv.Perm V := L.toPerm
  have hZ_arcs : ∀ u v : V, (u, v) ∈ L.cycleOfArc (u₀, v₀) ↔
      (u, v) ∈ L.arcs ∧ σ.SameCycle u₀ u := by
    intro u v; simp [σ]
  have hnext : ∀ u v : V, (u, v) ∈ L.arcs → σ u = v := fun u v huv ↦
    LinearSubdigraph.toPerm_eq_of_mem hL.2.1 huv
  have hv₀ : σ u₀ = v₀ := hnext u₀ v₀ he₀
  have hclosed : ∀ u : V, (∃ w : V, (u, w) ∈ L.arcs) → (σ u, σ (σ u)) ∈ L.arcs := by
    rintro u ⟨w, huw⟩
    have hw_in : w ∈ L.arcs.image Prod.fst := by
      rw [hL.2.1.2.2]; exact Finset.mem_image.mpr ⟨(u, w), huw, rfl⟩
    rcases Finset.mem_image.mp hw_in with ⟨⟨a, w'⟩, haw, ha⟩
    have ha' : a = w := ha
    rw [ha'] at haw
    rw [hnext u w huw, hnext w w' haw]
    exact haw
  have hpow_arc : ∀ n : ℕ, ((σ ^ n) u₀, (σ ^ (n + 1)) u₀) ∈ L.arcs := by
    intro n
    induction n with
    | zero => simpa [hv₀] using he₀
    | succ n ih =>
      have := hclosed ((σ ^ n) u₀) ⟨(σ ^ (n + 1)) u₀, ih⟩
      simpa [pow_succ', Equiv.Perm.mul_apply] using this
  by_cases hfix : σ u₀ = u₀
  · have hv0 : v₀ = u₀ := hv₀.symm.trans hfix
    have hsing : L.cycleOfArc (u₀, v₀) = {(u₀, u₀)} := by
      ext ⟨a, b⟩
      simp only [hZ_arcs, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hab, ⟨m, hm⟩⟩
        have hm0 : (σ ^ m) u₀ = u₀ := Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfix m
        have ha : a = u₀ := by rw [← hm, hm0]
        rw [ha] at hab ⊢
        exact ⟨rfl, (hnext u₀ b hab).symm.trans hfix⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨hv0 ▸ he₀, Equiv.Perm.SameCycle.rfl⟩
    refine ⟨[u₀], ?_, by simp [hsing], ?_⟩
    · rw [isDirectedCycle'_iff_forall]
      refine ⟨List.cons_ne_nil _ _, List.nodup_singleton _, fun i hi ↦ ?_⟩
      simp only [List.length_singleton] at hi
      have hi0 : i = 0 := by omega
      subst hi0
      simpa using hL.1 (u₀, u₀) (hv0 ▸ he₀)
    · rw [cycleSign_def, cycleSignList_def, hsing, Finset.prod_singleton]
      simp
  · let m := (σ.cycleOf u₀).support.card
    let C := σ.toList u₀
    have hm_len : C.length = m := Equiv.Perm.length_toList σ u₀
    have hnd : C.Nodup := Equiv.Perm.nodup_toList σ u₀
    have hm_pos : 0 < m := by
      have hcyc := Equiv.Perm.isCycle_cycleOf σ hfix
      exact lt_of_lt_of_le (by decide) hcyc.two_le_card_support
    have hZ_eq : L.cycleOfArc (u₀, v₀) =
        (Finset.range m).image (fun i ↦ ((σ ^ i) u₀, (σ ^ (i + 1)) u₀)) := by
      ext ⟨a, b⟩
      simp only [hZ_arcs, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
      constructor
      · rintro ⟨hab, hsc⟩
        have hmem_list : a ∈ σ.toList u₀ :=
          Equiv.Perm.mem_toList_iff.mpr ⟨hsc, Equiv.Perm.mem_support.mpr hfix⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem_list
        have hi' : i < m := hm_len ▸ hi
        rw [Equiv.Perm.getElem_toList σ u₀ i hi] at hab ⊢
        refine ⟨i, hi', rfl, ?_⟩
        rw [← hnext _ _ hab, pow_succ', Equiv.Perm.mul_apply]
      · rintro ⟨i, _, rfl, rfl⟩
        exact ⟨hpow_arc i, ⟨(i : ℤ), zpow_natCast σ i ▸ rfl⟩⟩
    have hinj : Set.InjOn (fun i ↦ ((σ ^ i) u₀, (σ ^ (i + 1)) u₀)) (Finset.range m) := by
      intro i hi j hj hEq
      have hi' : i < C.length := hm_len.symm ▸ Finset.mem_range.mp hi
      have hj' : j < C.length := hm_len.symm ▸ Finset.mem_range.mp hj
      have hpt : C[i]'hi' = C[j]'hj' := by
        rw [Equiv.Perm.getElem_toList σ u₀ i hi', Equiv.Perm.getElem_toList σ u₀ j hj']
        exact congrArg Prod.fst hEq
      exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi'⟩)
        (a₂ := ⟨j, hj'⟩) hpt)
    refine ⟨C, ?_, ?_, ?_⟩
    · rw [isDirectedCycle'_iff_forall]
      refine ⟨List.ne_nil_of_length_pos (hm_len.symm ▸ hm_pos), hnd, fun i hi ↦ ?_⟩
      have hmod_lt : (i + 1) % C.length < C.length := Nat.mod_lt _ (hm_len.symm ▸ hm_pos)
      rw [Equiv.Perm.getElem_toList σ u₀ i hi,
        Equiv.Perm.getElem_toList σ u₀ ((i + 1) % C.length) hmod_lt]
      have hord : orderOf (σ.cycleOf u₀) = m :=
        (Equiv.Perm.isCycle_cycleOf σ hfix).orderOf
      have hmod : (σ ^ ((i + 1) % C.length)) u₀ = (σ ^ (i + 1)) u₀ := by
        rw [hm_len, ← Equiv.Perm.cycleOf_pow_apply_self σ u₀ ((i + 1) % m),
          ← Equiv.Perm.cycleOf_pow_apply_self σ u₀ (i + 1), ← hord, pow_mod_orderOf]
      rw [hmod]
      exact hL.1 _ (hpow_arc i)
    · rw [hZ_eq, Finset.card_image_of_injOn hinj, Finset.card_range, hm_len]
    · rw [hZ_eq, cycleSign_def, Finset.prod_image (fun x hx y hy h ↦ hinj hx hy h),
        cycleSignList_eq_prod_fin]
      have hCpos : 0 < C.length := hm_len.symm ▸ hm_pos
      have hord' : orderOf (σ.cycleOf u₀) = C.length :=
        (Equiv.Perm.isCycle_cycleOf σ hfix).orderOf.trans hm_len.symm
      have hfin : (∏ i : Fin C.length, S.sign C[i.1] (C[(i.1 + 1) % C.length]'(Nat.mod_lt _
          hCpos))) =
          ∏ i ∈ Finset.range C.length, S.sign ((σ ^ i) u₀) ((σ ^ (i + 1)) u₀) := by
        refine Finset.prod_bij (fun (i : Fin C.length) _ ↦ (i : ℕ))
          (fun i _ ↦ Finset.mem_range.mpr i.2) (fun i _ j _ h ↦ Fin.ext h)
          (fun i hi ↦ ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_univ _, rfl⟩)
          (fun i _ ↦ ?_)
        let j : ℕ := i.1
        have hj : j < C.length := i.2
        have hmod_lt : (j + 1) % C.length < C.length := Nat.mod_lt _ hCpos
        change S.sign (C[j]'hj) (C[(j + 1) % C.length]'hmod_lt) =
          S.sign ((σ ^ j) u₀) ((σ ^ (j + 1)) u₀)
        rw [Equiv.Perm.getElem_toList σ u₀ j hj,
          Equiv.Perm.getElem_toList σ u₀ ((j + 1) % C.length) hmod_lt]
        have hmod : (σ ^ ((j + 1) % C.length)) u₀ = (σ ^ (j + 1)) u₀ := by
          rw [← Equiv.Perm.cycleOf_pow_apply_self σ u₀ ((j + 1) % C.length),
            ← Equiv.Perm.cycleOf_pow_apply_self σ u₀ (j + 1), ← hord', pow_mod_orderOf]
        rw [hmod]
      refine (hfin.trans ?_).symm
      rw [hm_len]

theorem exists_linearSubdigraph_of_isDirectedCycle' {S : SignedDigraph V} {C : List V}
    (hC : S.IsDirectedCycle' C) :
    ∃ L ∈ S.linearSubdigraphs C.length,
      L.componentCount = 1 ∧ S.linearSign L = S.cycleSignList C := by
  classical
  rcases isDirectedCycle'_iff_forall.mp hC with ⟨hne, hnd, hadj⟩
  have hpos : 0 < C.length := List.length_pos_iff.mpr hne
  let L : LinearSubdigraph V :=
    ⟨(Finset.univ : Finset (Fin C.length)).image fun i ↦
      (C[i.1], C[(i.1 + 1) % C.length]'(Nat.mod_lt _ hpos))⟩
  have hlin : LinearSubdigraph.IsLinearArcSet L.arcs := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 (hu : u₁ = u₂)
      rcases Finset.mem_image.mp h1 with ⟨i, _, hi⟩
      rcases Finset.mem_image.mp h2 with ⟨j, _, hj⟩
      cases hi; cases hj
      have hij : i = j := List.nodup_iff_injective_getElem.mp hnd hu
      subst hij; rfl
    · rintro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 (hv : v₁ = v₂)
      rcases Finset.mem_image.mp h1 with ⟨i, _, hi⟩
      rcases Finset.mem_image.mp h2 with ⟨j, _, hj⟩
      cases hi; cases hj
      have hmod_eq : (⟨(i.1 + 1) % C.length, Nat.mod_lt _ hpos⟩ : Fin C.length) =
          ⟨(j.1 + 1) % C.length, Nat.mod_lt _ hpos⟩ :=
        List.nodup_iff_injective_getElem.mp hnd hv
      have hi1 : (i.1 + 1) % C.length = (j.1 + 1) % C.length := Fin.mk.inj hmod_eq
      have hij : i.1 = j.1 := by
        by_cases hlt1 : i.1 + 1 < C.length <;> by_cases hlt2 : j.1 + 1 < C.length
        · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hi1; omega
        · have hjlast : j.1 + 1 = C.length := by omega
          rw [Nat.mod_eq_of_lt hlt1, hjlast, Nat.mod_self] at hi1; omega
        · have hilast : i.1 + 1 = C.length := by omega
          rw [hilast, Nat.mod_self, Nat.mod_eq_of_lt hlt2] at hi1; omega
        · omega
      exact Fin.ext hij |> fun h ↦ by subst h; rfl
    · ext x
      simp only [L, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        let j : Fin C.length := ⟨(i.1 + C.length - 1) % C.length, Nat.mod_lt _ hpos⟩
        refine ⟨(C[j.1], C[(j.1 + 1) % C.length]'(Nat.mod_lt _ hpos)), ⟨j, rfl⟩, ?_⟩
        have hstep : (j.1 + 1) % C.length = i.1 := by
          dsimp [j]
          rw [Nat.mod_add_mod, show i.1 + C.length - 1 + 1 = i.1 + C.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
        simp [hstep]
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        let j : Fin C.length := ⟨(i.1 + 1) % C.length, Nat.mod_lt _ hpos⟩
        exact ⟨(C[j.1], C[(j.1 + 1) % C.length]'(Nat.mod_lt _ hpos)), ⟨j, rfl⟩, rfl⟩
  have hinj_i : Function.Injective (fun i : Fin C.length ↦
      (C[i.1], C[(i.1 + 1) % C.length]'(Nat.mod_lt _ hpos))) := fun i j hEq ↦
    List.nodup_iff_injective_getElem.mp hnd (congrArg Prod.fst hEq)
  have hmem : L ∈ S.linearSubdigraphs C.length := by
    refine mem_linearSubdigraphs_iff.mpr ⟨fun e he ↦ ?_, hlin, ?_⟩
    · rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      exact hadj i.1 i.2
    · rw [Finset.card_image_of_injective _ hinj_i, Finset.card_univ, Fintype.card_fin]
  have hstep : ∀ (i : ℕ) (hi : i < C.length),
      L.toPerm C[i] = C[(i + 1) % C.length]'(Nat.mod_lt _ hpos) := fun i hi ↦
    LinearSubdigraph.toPerm_eq_of_mem hlin
      (Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩)
  have hpow : ∀ n : ℕ, (L.toPerm ^ n) (C[0]'hpos) = C[n % C.length]'(Nat.mod_lt _ hpos) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hstep _ (Nat.mod_lt _ hpos)]
      simp
  have hcycs : L.cycles = {L.arcs} := by
    ext Z
    simp only [LinearSubdigraph.mem_cycles_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨e, he, rfl⟩
      rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      ext ⟨a, b⟩
      simp only [LinearSubdigraph.mem_cycleOfArc_iff]
      refine ⟨fun h ↦ h.1, fun hab ↦ ⟨hab, ?_⟩⟩
      rcases Finset.mem_image.mp hab with ⟨j, _, hj⟩
      rcases Prod.mk.inj hj with ⟨rfl, rfl⟩
      have h1 : L.toPerm.SameCycle (C[0]'hpos) C[i.1] := ⟨(i.1 : ℤ), by
        simpa [Nat.mod_eq_of_lt i.2] using hpow i.1⟩
      have h2 : L.toPerm.SameCycle (C[0]'hpos) C[j.1] := ⟨(j.1 : ℤ), by
        simpa [Nat.mod_eq_of_lt j.2] using hpow j.1⟩
      exact h1.symm.trans h2
    · intro hEq
      subst hEq
      refine ⟨(C[0]'hpos, C[1 % C.length]'(Nat.mod_lt _ hpos)),
        Finset.mem_image.mpr ⟨⟨0, hpos⟩, Finset.mem_univ _, rfl⟩, ?_⟩
      ext ⟨a, b⟩
      simp only [LinearSubdigraph.mem_cycleOfArc_iff]
      refine ⟨fun h ↦ h.1, fun hab ↦ ⟨hab, ?_⟩⟩
      rcases Finset.mem_image.mp hab with ⟨j, _, hj⟩
      rcases Prod.mk.inj hj with ⟨rfl, rfl⟩
      exact ⟨(j.1 : ℤ), by simpa [Nat.mod_eq_of_lt j.2] using hpow j.1⟩
  refine ⟨L, hmem, by rw [LinearSubdigraph.componentCount_def, hcycs, Finset.card_singleton], ?_⟩
  rw [linearSign_eq_prod_arcs, Finset.prod_image (fun x _ y _ h ↦ hinj_i h),
    cycleSignList_eq_prod_fin]

theorem charpoly_eq_iff_skewCharpolyCoeff_eq (S₁ S₂ : SignedDigraph V) :
    S₁.charpoly = S₂.charpoly ↔
      ∀ k : ℕ, (S₁.adjMatrix ℝ).skewCharpolyCoeff k = (S₂.adjMatrix ℝ).skewCharpolyCoeff k := by
  rw [charpoly_def, charpoly_def, Matrix.charpoly_eq_iff_skewCharpolyCoeff_eq]

theorem mem_arcs_of_mem_cycles {L : LinearSubdigraph V} {Z : Finset (V × V)}
    (hZ : Z ∈ L.cycles) {e : V × V} (he : e ∈ Z) : e ∈ L.arcs := by
  classical
  rcases LinearSubdigraph.mem_cycles_iff.mp hZ with ⟨e₀, _, rfl⟩
  exact (LinearSubdigraph.mem_cycleOfArc_iff.mp he).1

theorem sum_card_cycles_eq_card_arcs (L : LinearSubdigraph V) :
    ∑ W ∈ L.cycles, W.card = L.arcs.card := by
  rw [← L.biUnion_cycles_eq_arcs, Finset.card_biUnion L.pairwiseDisjoint_cycles]
  rfl

/-- Acharya's spectral criterion for finite signed digraphs: `S` is cycle balanced if and only if
it is cospectral with its underlying unsigned sidigraph `S^u`. -/
theorem isCycleBalanced_iff_isCospectral_toUnsigned (S : SignedDigraph V) :
    S.IsCycleBalanced ↔ S.IsCospectral S.toUnsigned := by
  classical
  constructor
  · intro hbal
    rw [isCospectral_def, charpoly_eq_iff_skewCharpolyCoeff_eq]
    intro k
    rw [S.skewCharpolyCoeff_eq_sum_linearSubdigraphs k,
      S.toUnsigned.skewCharpolyCoeff_eq_sum_linearSubdigraphs k]
    have hlin_eq : S.toUnsigned.linearSubdigraphs k = S.linearSubdigraphs k := by
      ext L; simp [isLinearSubdigraph_def]
    rw [hlin_eq]
    refine Finset.sum_congr rfl fun L hL ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun Z hZ ↦ ?_
    have hL' := mem_linearSubdigraphs_iff.mp hL
    obtain ⟨C, hC, _, hsign⟩ := cycle_exists_isDirectedCycle'_of_mem_cycles hL' hZ
    have hZ1 : S.cycleSign Z = 1 := hsign.trans (hbal C hC)
    have hZu : S.toUnsigned.cycleSign Z = 1 := by
      rw [cycleSign_def]
      refine Finset.prod_eq_one fun e he ↦
        toUnsigned_sign_of_adj (hL'.1 e (mem_arcs_of_mem_cycles hZ he))
    rw [hZ1, hZu]
  · intro hcos
    by_contra hnot
    rw [isCycleBalanced_def] at hnot
    push Not at hnot
    have hex : ∃ n : ℕ, ∃ C : List V,
        S.IsDirectedCycle' C ∧ C.length = n ∧ S.cycleSignList C ≠ 1 := by
      rcases hnot with ⟨C, hC, hs⟩
      exact ⟨C.length, C, hC, rfl, hs⟩
    let k := @Nat.find _ (Classical.decPred _) hex
    have hk_spec : ∃ C : List V, S.IsDirectedCycle' C ∧ C.length = k ∧
        S.cycleSignList C ≠ 1 :=
      @Nat.find_spec _ (Classical.decPred _) hex
    rcases hk_spec with ⟨C₀, hC₀, hC₀_len, hs₀⟩
    obtain ⟨L₀, hL₀, hp₀, hsign₀⟩ := exists_linearSubdigraph_of_isDirectedCycle' hC₀
    have hneg₀ : S.linearSign L₀ = -1 := by
      have h1 := linearSign_eq_one_or_neg_one (mem_linearSubdigraphs_iff.mp hL₀)
      rw [hsign₀] at h1
      exact hsign₀.symm ▸ h1.resolve_left hs₀
    have hcoeff_eq := (charpoly_eq_iff_skewCharpolyCoeff_eq S S.toUnsigned).mp hcos C₀.length
    rw [S.skewCharpolyCoeff_eq_sum_linearSubdigraphs C₀.length,
      S.toUnsigned.skewCharpolyCoeff_eq_sum_linearSubdigraphs C₀.length] at hcoeff_eq
    have hlin_eq : S.toUnsigned.linearSubdigraphs C₀.length = S.linearSubdigraphs C₀.length := by
      ext L; simp [isLinearSubdigraph_def]
    rw [hlin_eq] at hcoeff_eq
    have hle_each : ∀ L ∈ S.linearSubdigraphs C₀.length,
        (-1 : ℝ) ^ L.componentCount * ∏ Z ∈ L.cycles, (S.toUnsigned.cycleSign Z : ℝ) ≤
        (-1 : ℝ) ^ L.componentCount * ∏ Z ∈ L.cycles, (S.cycleSign Z : ℝ) := by
      intro L hL
      have hL' := mem_linearSubdigraphs_iff.mp hL
      have hprod_u : (∏ Z ∈ L.cycles, (S.toUnsigned.cycleSign Z : ℝ)) = 1 := by
        refine Finset.prod_eq_one fun Z hZ ↦ ?_
        rw [cycleSign_def]
        norm_cast
        refine Finset.prod_eq_one fun e he ↦
          toUnsigned_sign_of_adj (hL'.1 e (mem_arcs_of_mem_cycles hZ he))
      rw [hprod_u, mul_one]
      have hcomp_pos : 0 < L.componentCount := by
        have hpos : 0 < C₀.length := List.length_pos_iff.mpr (isDirectedCycle'_iff_forall.mp hC₀).1
        have hne_arcs : L.arcs.Nonempty := Finset.card_pos.mp (hL'.2.2.symm ▸ hpos)
        rcases hne_arcs with ⟨e, he⟩
        exact Finset.card_pos.mpr ⟨L.cycleOfArc e, Finset.mem_image_of_mem _ he⟩
      by_cases hp1 : L.componentCount = 1
      · rw [hp1, pow_one]
        rcases linearSign_eq_one_or_neg_one hL' with h1 | h1
        · have hp : (∏ Z ∈ L.cycles, (S.cycleSign Z : ℝ)) = 1 := by
            have := congrArg (Int.cast (R := ℝ)) h1
            rw [linearSign_def] at this; push_cast at this; exact this
          rw [hp]; norm_num
        · have hm : (∏ Z ∈ L.cycles, (S.cycleSign Z : ℝ)) = -1 := by
            have := congrArg (Int.cast (R := ℝ)) h1
            rw [linearSign_def] at this; push_cast at this; exact this
          rw [hm]; norm_num
      · have hp2 : 2 ≤ L.componentCount := by omega
        have hprod_s : (∏ Z ∈ L.cycles, (S.cycleSign Z : ℝ)) = 1 := by
          refine Finset.prod_eq_one fun Z hZ ↦ ?_
          obtain ⟨CZ, hCZ, hlenZ, hsignZ⟩ := cycle_exists_isDirectedCycle'_of_mem_cycles hL' hZ
          have hZ_lt : CZ.length < k := by
            have hsum : ∑ W ∈ L.cycles, W.card = C₀.length := by
              rw [sum_card_cycles_eq_card_arcs, hL'.2.2]
            have hmem_pos : ∀ W ∈ L.cycles, 0 < W.card := fun W hW ↦ by
              rcases LinearSubdigraph.mem_cycles_iff.mp hW with ⟨e₀, he₀, rfl⟩
              exact Finset.card_pos.mpr ⟨e₀, LinearSubdigraph.mem_cycleOfArc_self he₀⟩
            have hother : ∃ Z' ∈ L.cycles, Z' ≠ Z := by
              have hlt : 1 < L.cycles.card := by rw [← LinearSubdigraph.componentCount_def]; omega
              obtain ⟨Z₁, hZ₁, Z₂, hZ₂, hne⟩ := Finset.one_lt_card.mp hlt
              by_cases h1 : Z₁ = Z
              · exact ⟨Z₂, hZ₂, h1 ▸ hne.symm⟩
              · exact ⟨Z₁, hZ₁, h1⟩
            rcases hother with ⟨Z', hZ', hne⟩
            have hle_sum : Z.card + Z'.card ≤ ∑ W ∈ L.cycles, W.card := by
              have hsub : {Z, Z'} ⊆ L.cycles := by intro x hx; aesop
              calc Z.card + Z'.card = ∑ W ∈ ({Z, Z'} : Finset _), W.card := by
                    rw [Finset.sum_pair hne.symm]
                _ ≤ ∑ W ∈ L.cycles, W.card := Finset.sum_le_sum_of_subset_of_nonneg hsub
                    (fun _ _ _ ↦ Nat.zero_le _)
            have := hmem_pos Z' hZ'
            omega
          have hbal_Z : S.cycleSignList CZ = 1 := by
            by_contra hne
            exact @Nat.find_min _ (Classical.decPred _) hex CZ.length hZ_lt ⟨CZ, hCZ, rfl, hne⟩
          norm_cast
          exact hsignZ.trans hbal_Z
        rw [hprod_s, mul_one]
    have hlt_L₀ :
        (-1 : ℝ) ^ L₀.componentCount * ∏ Z ∈ L₀.cycles, (S.toUnsigned.cycleSign Z : ℝ) <
        (-1 : ℝ) ^ L₀.componentCount * ∏ Z ∈ L₀.cycles, (S.cycleSign Z : ℝ) := by
      have hprod_u : (∏ Z ∈ L₀.cycles, (S.toUnsigned.cycleSign Z : ℝ)) = 1 := by
        refine Finset.prod_eq_one fun Z hZ ↦ ?_
        rw [cycleSign_def]
        norm_cast
        refine Finset.prod_eq_one fun e he ↦
          toUnsigned_sign_of_adj ((mem_linearSubdigraphs_iff.mp hL₀).1 e
            (mem_arcs_of_mem_cycles hZ he))
      have hprod_s : (∏ Z ∈ L₀.cycles, (S.cycleSign Z : ℝ)) = -1 := by
        have := congrArg (Int.cast (R := ℝ)) hneg₀
        rw [linearSign_def] at this; push_cast at this; exact this
      rw [hp₀, hprod_u, hprod_s]
      norm_num
    have hlt_sum := Finset.sum_lt_sum hle_each ⟨L₀, hL₀, hlt_L₀⟩
    linarith

end SignedDigraph

namespace SignedSimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

private def walkFromOfCycle {G : SimpleGraph V} {C : List V} (hne : C ≠ [])
    (hadj : ∀ i (hi : i < C.length),
      G.Adj C[i] (C[(i + 1) % C.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hne))))
    (i : ℕ) (hi : i < C.length) : G.Walk C[i] (C[0]'(List.length_pos_iff.mpr hne)) :=
  if hlt : i + 1 < C.length then
    SimpleGraph.Walk.cons
      (by simpa [Nat.mod_eq_of_lt hlt] using hadj i hi)
      (walkFromOfCycle hne hadj (i + 1) hlt)
  else
    have hlast : i = C.length - 1 := by omega
    have hmod : (i + 1) % C.length = 0 := by
      rw [hlast, Nat.sub_add_cancel (List.length_pos_iff.mpr hne), Nat.mod_self]
    SimpleGraph.Walk.cons
      (by simpa [hmod] using hadj i hi)
      SimpleGraph.Walk.nil
termination_by C.length - i

omit [Fintype V] [DecidableEq V] in
private theorem support_walkFromOfCycle {G : SimpleGraph V} {C : List V} (hne : C ≠ [])
    (hadj : ∀ i (hi : i < C.length),
      G.Adj C[i] (C[(i + 1) % C.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hne))))
    (i : ℕ) (hi : i < C.length) :
    (walkFromOfCycle hne hadj i hi).support =
      C.drop i ++ [C[0]'(List.length_pos_iff.mpr hne)] := by
  rw [walkFromOfCycle]
  split_ifs with hlt
  · simp only [SimpleGraph.Walk.support_cons, support_walkFromOfCycle hne hadj (i + 1) hlt]
    rw [List.drop_eq_getElem_cons hi, List.cons_append]
  · have hlast : i = C.length - 1 := by omega
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil]
    rw [List.drop_eq_getElem_cons hi, List.drop_of_length_le (by omega), List.cons_append,
      List.nil_append]
termination_by C.length - i

omit [Fintype V] [DecidableEq V] in
private theorem walkFromOfCycle_edges_prod (Sg : SignedSimpleGraph V) {C : List V} (hne : C ≠ [])
    (hadj : ∀ i (hi : i < C.length),
      Sg.graph.Adj C[i] (C[(i + 1) % C.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hne))))
    (i : ℕ) (hi : i < C.length) :
    ((walkFromOfCycle hne hadj i hi).edges.map Sg.signInt).prod =
      ∏ j : Fin (C.length - i),
        Sg.toSymmSignedDigraph.sign (C[i + j.1]'(by omega))
          (C[(i + j.1 + 1) % C.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hne))) := by
  rw [walkFromOfCycle]
  split_ifs with hlt
  · simp only [SimpleGraph.Walk.edges_cons, List.map_cons, List.prod_cons]
    have ih := walkFromOfCycle_edges_prod Sg hne hadj (i + 1) hlt
    rw [ih]
    have hmod_lt : (i + 1) % C.length < C.length := Nat.mod_lt _ (List.length_pos_iff.mpr hne)
    have hs1 : Sg.signInt s(C[i], C[i + 1]) =
        Sg.toSymmSignedDigraph.sign C[i] (C[(i + 1) % C.length]'hmod_lt) := by
      have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt hlt
      have hadj' : Sg.graph.Adj C[i] C[i + 1] := by simpa [hmod] using hadj i hi
      simpa [hmod] using (Sg.toSymmSignedDigraph_sign_of_adj hadj').symm
    rw [hs1]
    have hsplit : (∏ j : Fin (C.length - i),
        Sg.toSymmSignedDigraph.sign (C[i + j.1]'(by omega))
          (C[(i + j.1 + 1) % C.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hne)))) =
        Sg.toSymmSignedDigraph.sign C[i] (C[(i + 1) % C.length]'hmod_lt) *
        ∏ j : Fin (C.length - (i + 1)),
          Sg.toSymmSignedDigraph.sign (C[(i + 1) + j.1]'(by omega))
            (C[((i + 1) + j.1 + 1) % C.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hne))) := by
      have hlen : C.length - i = (C.length - (i + 1)) + 1 := by omega
      let e : Fin (C.length - i) ≃ Fin ((C.length - (i + 1)) + 1) := finCongr hlen
      rw [← Equiv.prod_comp e.symm]
      rw [Fin.prod_univ_succ]
      refine congrArg₂ (· * ·) (by congr 1) (Finset.prod_congr rfl fun j _ ↦ ?_)
      dsimp [e]
      have hidx : i + (j.1 + 1) = i + 1 + j.1 := by omega
      simp_rw [hidx]
    exact hsplit.symm
  · have hlast : i = C.length - 1 := by omega
    have hlen1 : C.length - i = 1 := by omega
    simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have hmod_lt : (i + 1) % C.length < C.length := Nat.mod_lt _ (List.length_pos_iff.mpr hne)
    have hmod : (i + 1) % C.length = 0 := by
      rw [hlast, Nat.sub_add_cancel (List.length_pos_iff.mpr hne), Nat.mod_self]
    have hadj' : Sg.graph.Adj C[i] (C[0]'(List.length_pos_iff.mpr hne)) := by
      simpa [hmod] using hadj i hi
    have hs1 : Sg.signInt s(C[i], C[0]'(List.length_pos_iff.mpr hne)) =
        Sg.toSymmSignedDigraph.sign C[i] (C[(i + 1) % C.length]'hmod_lt) := by
      simpa [hmod] using (Sg.toSymmSignedDigraph_sign_of_adj hadj').symm
    rw [hs1]
    have hprod1 : (∏ j : Fin (C.length - i),
        Sg.toSymmSignedDigraph.sign (C[i + j.1]'(by omega))
          (C[(i + j.1 + 1) % C.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hne)))) =
        Sg.toSymmSignedDigraph.sign C[i] (C[(i + 1) % C.length]'hmod_lt) := by
      let e : Fin (C.length - i) ≃ Fin 1 := finCongr hlen1
      rw [← Equiv.prod_comp e.symm, Fin.prod_univ_one]
      simp [e]
    exact hprod1.symm
termination_by C.length - i

omit [Fintype V] [DecidableEq V] in
/-- Equivalence between undirected balance of `Sg` and directed cycle balance of
`\overleftrightarrow{Sg}`: every 2-cycle in `\overleftrightarrow{Sg}` has sign `(±1)^2 = +1`, and
directed cycles of length `≥ 3` match simple graph cycles. -/
theorem isBalanced_iff_toSymm_isCycleBalanced (Sg : SignedSimpleGraph V) :
    Sg.IsBalanced ↔ Sg.toSymmSignedDigraph.IsCycleBalanced := by
  classical
  constructor
  · intro hbal C hC
    rcases SignedDigraph.isDirectedCycle'_iff_forall.mp hC with ⟨hne, hnd, hadj⟩
    have hpos : 0 < C.length := List.length_pos_iff.mpr hne
    have hadj_g : ∀ i (hi : i < C.length),
        Sg.graph.Adj C[i] (C[(i + 1) % C.length]'(Nat.mod_lt _ hpos)) := fun i hi ↦
      (toSymmSignedDigraph_digraph_adj Sg _ _).mp (hadj i hi)
    have hlen2 : 2 ≤ C.length := by
      by_contra hlt
      have h1 : C.length = 1 := by omega
      have ha := hadj_g 0 (by omega)
      have hmod : (0 + 1) % C.length = 0 := by simp [h1]
      simp_rw [hmod] at ha
      exact Sg.graph.ne_of_adj ha rfl
    by_cases h2 : C.length = 2
    · rcases List.length_eq_two.mp h2 with ⟨a, b, rfl⟩
      have ha0 : Sg.graph.Adj a b := by simpa using hadj_g 0 (by simp)
      have ha1 : Sg.graph.Adj b a := by simpa using hadj_g 1 (by simp)
      rw [SignedDigraph.cycleSignList_eq_prod_fin]
      have hprod2 : (∏ i : Fin ([a, b].length),
          Sg.toSymmSignedDigraph.sign ([a, b][i.1])
            ([a, b][(i.1 + 1) % [a, b].length]'(Nat.mod_lt _ (by simp)))) =
          Sg.toSymmSignedDigraph.sign a b * Sg.toSymmSignedDigraph.sign b a := by
        change (∏ i : Fin 2, Sg.toSymmSignedDigraph.sign ([a, b][i.1])
          ([a, b][(i.1 + 1) % 2])) = _
        rw [Fin.prod_univ_two]; rfl
      have hs0 : Sg.toSymmSignedDigraph.sign a b = Sg.signInt s(a, b) := by simp [ha0]
      have hs1 : Sg.toSymmSignedDigraph.sign b a = Sg.signInt s(a, b) := by
        simp [ha1, Sym2.eq_swap]
      rw [hprod2, hs0, hs1]
      exact signInt_sq Sg s(a, b)
    · have h3 : 3 ≤ C.length := by omega
      let p := walkFromOfCycle hne hadj_g 1 (by omega)
      let hadj0 : Sg.graph.Adj C[0] (C[1]'(by omega)) := by
        simpa [Nat.mod_eq_of_lt (by omega : 1 < C.length)] using hadj_g 0 hpos
      let w : Sg.graph.Walk C[0] C[0] := SimpleGraph.Walk.cons hadj0 p
      have hpsupp : p.support = C.drop 1 ++ [C[0]] :=
        support_walkFromOfCycle hne hadj_g 1 (by omega)
      have hp_path : p.IsPath := by
        rw [SimpleGraph.Walk.isPath_def, hpsupp]
        rcases C with _ | ⟨x, t⟩
        · exact absurd rfl hne
        · simp only [List.drop_succ_cons, List.drop_zero, List.getElem_cons_zero]
          rw [List.nodup_cons] at hnd
          exact List.nodup_append.mpr ⟨hnd.2, List.nodup_singleton x,
            fun y hy1 z hz hEq ↦ hnd.1 (List.mem_singleton.mp hz ▸ hEq ▸ hy1)⟩
      have he_not_mem : s(C[0], C[1]'(by omega)) ∉ p.edges := by
        intro hmem
        obtain ⟨i, hi_len, hi_eq⟩ := (SimpleGraph.Walk.mk_mem_edges_iff_exists p).mp hmem
        have hplen : p.length = C.length - 1 := by
          have := p.length_support
          rw [hpsupp, List.length_append, List.length_drop, List.length_singleton] at this
          omega
        have hi_lt : i < C.length - 1 := hplen ▸ hi_len
        have hget0 : p.getVert i = C[i + 1] := by
          rw [p.getVert_eq_support_getElem (by omega : i ≤ p.length)]
          simp only [hpsupp]
          rw [List.getElem_append_left (by simp; omega), List.getElem_drop]
          congr 1; omega
        have hget1 : p.getVert (i + 1) =
            if hlt : i + 2 < C.length then C[i + 2] else C[0] := by
          rw [p.getVert_eq_support_getElem (by omega : i + 1 ≤ p.length)]
          simp only [hpsupp]
          split_ifs with hlt
          · rw [List.getElem_append_left (by simp; omega), List.getElem_drop]
            congr 1; omega
          · have hlen_drop : (C.drop 1).length = C.length - 1 := List.length_drop
            have hi1_eq : i + 1 = (C.drop 1).length := by omega
            rw [List.getElem_append_right (by simp; omega)]
            simp [hi1_eq]
        rw [hget0, hget1] at hi_eq
        split_ifs at hi_eq with hlt
        · rcases Sym2.eq_iff.mp hi_eq with ⟨hA, _⟩ | ⟨_, hB⟩
          · exact absurd (Fin.mk.inj
              (List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i + 1, by omega⟩) (a₂ := ⟨0, hpos⟩)
                hA)) (by omega)
          · exact absurd (Fin.mk.inj
              (List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i + 2, hlt⟩)
                (a₂ := ⟨0, hpos⟩) hB)) (by omega)
        · rcases Sym2.eq_iff.mp hi_eq with ⟨hA, _⟩ | ⟨hA, _⟩
          · exact absurd (Fin.mk.inj
              (List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i + 1, by omega⟩) (a₂ := ⟨0, hpos⟩)
                hA)) (by omega)
          · have hi1 : i + 1 = 1 := Fin.mk.inj (List.nodup_iff_injective_getElem.mp hnd
              (a₁ := ⟨i + 1, by omega⟩) (a₂ := ⟨1, by omega⟩) hA)
            omega
      have hw_cyc : w.IsCycle :=
        (SimpleGraph.Walk.cons_isCycle_iff p hadj0).mpr ⟨hp_path, he_not_mem⟩
      have hw_prod := hbal w hw_cyc
      have hwalk0 : walkFromOfCycle hne hadj_g 0 hpos = w := by
        rw [walkFromOfCycle]
        split_ifs with hlt
        · rfl
        · omega
      rw [← hwalk0, walkFromOfCycle_edges_prod Sg hne hadj_g 0 hpos] at hw_prod
      simpa [SignedDigraph.cycleSignList_eq_prod_fin] using hw_prod
  · intro hbal v w hw
    let C := w.support.dropLast
    have hlen3 : 3 ≤ w.length := hw.three_le_length
    have hsupp_len : w.support.length = w.length + 1 := w.length_support
    have hClen : C.length = w.length := by simp [C, hsupp_len]
    have hne : C ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hnd : C.Nodup := hw.nodup_dropLast_support
    have hC_get : ∀ i (hi : i < C.length), C[i] = w.getVert i := fun i hi ↦ by
      rw [w.getVert_eq_support_getElem (by omega : i ≤ w.length)]
      simp [C, List.getElem_dropLast]
    have hC_succ : ∀ i (hi : i < C.length),
        C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = w.getVert (i + 1) := fun i hi ↦ by
      by_cases hlt : i + 1 < C.length
      · have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt hlt
        simp_rw [hmod]
        exact hC_get (i + 1) hlt
      · have hlast : i + 1 = C.length := by omega
        have hmod : (i + 1) % C.length = 0 := by rw [hlast, Nat.mod_self]
        simp_rw [hmod]
        rw [hC_get 0 (by omega), hlast, hClen, SimpleGraph.Walk.getVert_length,
          SimpleGraph.Walk.getVert_zero]
    have hC_cyc : Sg.toSymmSignedDigraph.IsDirectedCycle' C := by
      rw [SignedDigraph.isDirectedCycle'_iff_forall]
      refine ⟨hne, hnd, fun i hi ↦ ?_⟩
      have hadj_w : Sg.graph.Adj (w.getVert i) (w.getVert (i + 1)) :=
        w.adj_getVert_succ (by omega)
      rw [hC_get i hi, hC_succ i hi]
      exact (toSymmSignedDigraph_digraph_adj Sg _ _).mpr hadj_w
    have hbalC := hbal C hC_cyc
    rw [SignedDigraph.cycleSignList_eq_prod_fin] at hbalC
    have hedge_prod : (w.edges.map Sg.signInt).prod =
        ∏ i : Fin C.length,
          Sg.toSymmSignedDigraph.sign (C[i.1])
            (C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (by omega))) := by
      rw [← List.prod_ofFn]
      congr 1
      refine List.ext_getElem (by simp [w.length_edges, hClen]) fun i hi1 hi2 ↦ ?_
      simp only [List.getElem_map, List.getElem_ofFn]
      have hiw : i < w.length := by simpa [w.length_edges] using hi1
      have hiC : i < C.length := hClen ▸ hiw
      rw [w.getElem_edges (by simpa [w.length_edges] using hiw)]
      rw [hC_get i hiC, hC_succ i hiC]
      have hadj_w : Sg.graph.Adj (w.getVert i) (w.getVert (i + 1)) := w.adj_getVert_succ hiw
      simp [hadj_w]
    exact hedge_prod.trans hbalC

/-- Acharya's spectral criterion for undirected signed simple graphs: `Sg` is balanced iff
`\overleftrightarrow{Sg}` is cospectral with `\overleftrightarrow{Sg^u}`. -/
theorem isBalanced_iff_cospectral_toUnsigned (Sg : SignedSimpleGraph V) :
    Sg.IsBalanced ↔ Sg.toSymmSignedDigraph.IsCospectral Sg.toUnsigned.toSymmSignedDigraph := by
  rw [isBalanced_iff_toSymm_isCycleBalanced,
    Sg.toSymmSignedDigraph.isCycleBalanced_iff_isCospectral_toUnsigned,
    toUnsigned_toSymmSignedDigraph]

end SignedSimpleGraph

end AcharyaCriterion

end Papers.arxiv_1309_6266
