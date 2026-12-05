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

public import PaperLib.Combinatorics.IntervalEdgeColoring.Basic
public import PaperLib.Combinatorics.SetFamily.ConsecutiveIntervals
public import PaperLib.Combinatorics.SimpleGraph.LocalAntimagic
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Interval Vertex Spectra, Surrounding Subgraphs, and Path-Forest Structure

Core definitions, API lemmas, and the path-forest structural proposition for vertices with an
interval incident spectrum in edge labelings of finite simple graphs (`arXiv:1307.1392v1`,
`main.tex`, lines 76--126).

## Main declarations

- `Papers.«arxiv-1307.1392».IsIntervalSet`: predicate that a subset `S : Set ℕ` is a nonempty
  finite set of consecutive integers (`∃ a b : ℕ, a ≤ b ∧ S = Set.Icc a b`), with equivalences to
  integer intervals in `ℤ`, `Nonempty ∧ Finite ∧ Set.OrdConnected`, and
  `Finset.IsConsecutiveInterval`.
- `Papers.«arxiv-1307.1392».isBijectiveEdgeLabeling_iff_mapsTo_and_injective`: equivalence between
  `SimpleGraph.IsBijectiveEdgeLabeling φ` and injective labelings `E(G) → {1, ..., |E(G)|}`
  ($\varphi \in \tau(G)$).
- `Papers.«arxiv-1307.1392».intervalSpectrumVerts`: the subset $V_{\mathrm{int}}(G, \varphi)$ of
  vertices whose incident spectrum `φ.incidentColorSet x` ($S_G(x, \varphi)$) is an interval.
- `Papers.«arxiv-1307.1392».surroundingSubgraph`: the surrounding subgraph
  $\mathrm{Surr}[H\text{ in }G]$ of a subgraph $H \subseteq G$, with vertex set
  $\{x \in V(G) \mid \rho_G(x, V(H)) \le 1\}$ (`G.edistToSet x H.verts ≤ 1`) and edges $E(H)$
  together with edges between $V(\mathrm{Surr}[H\text{ in }G]) \setminus V(H)$ and $V(H)$.
- `Papers.«arxiv-1307.1392».intervalSpectrumVerts_induce_isAcyclic_and_components_path`: when
  $\delta(G) \ge 2$, $\varphi \in \tau(G)$, and $V_{\mathrm{int}}(G, \varphi) \ne \emptyset$, the
  induced subgraph $G[V_{\mathrm{int}}(G, \varphi)]$ is a forest each connected component of which
  is isomorphic to a simple path.

## Source correspondence

- `main.tex`, lines 76--115: standing finite simple graph parameters
  $\delta(G)$ (`SimpleGraph.minDegree`), $\eta(G)$ (`Nat.card H.ConnectedComponent`),
  $\rho_G(x, V_0)$ (`SimpleGraph.edistToSet`), $\mathrm{Surr}[H\text{ in }G]$
  (`surroundingSubgraph`), intervals (`IsIntervalSet`), $\tau(G)$
  (`SimpleGraph.IsBijectiveEdgeLabeling`), $S_G(x, \varphi)$
  (`SimpleGraph.EdgeLabeling.incidentColorSet`), and $V_{\mathrm{int}}(G, \varphi)$
  (`intervalSpectrumVerts`).
- `main.tex`, lines 122--126 (Proposition 1):
  `intervalSpectrumVerts_induce_isAcyclic_and_components_path`.
-/

public section

namespace Papers.arxiv_1307_1392

open SimpleGraph

/-! ### 1. Intervals of Consecutive Integers -/

/-- A subset `S : Set ℕ` is an **interval** if it is a nonempty finite set of consecutive natural
numbers, i.e., `S = Set.Icc a b` for some `a ≤ b`. -/
def IsIntervalSet (S : Set ℕ) : Prop :=
  ∃ a b : ℕ, a ≤ b ∧ S = Set.Icc a b

lemma isIntervalSet_def (S : Set ℕ) :
    IsIntervalSet S = (∃ a b : ℕ, a ≤ b ∧ S = Set.Icc a b) := by
  rw [IsIntervalSet]

/-- Characterization of `IsIntervalSet` as a nonempty closed natural-number interval. -/
lemma isIntervalSet_iff {S : Set ℕ} :
    IsIntervalSet S ↔ ∃ a b : ℕ, a ≤ b ∧ S = Set.Icc a b := by
  rw [IsIntervalSet]

/-- An interval set is nonempty. -/
theorem IsIntervalSet.nonempty {S : Set ℕ} (hS : IsIntervalSet S) : S.Nonempty := by
  rcases isIntervalSet_iff.mp hS with ⟨a, b, hab, rfl⟩
  exact Set.nonempty_Icc.mpr hab

/-- An interval set is finite. -/
theorem IsIntervalSet.finite {S : Set ℕ} (hS : IsIntervalSet S) : S.Finite := by
  rcases isIntervalSet_iff.mp hS with ⟨a, b, _, rfl⟩
  exact Set.finite_Icc a b

/-- An interval set is order-connected. -/
theorem IsIntervalSet.ordConnected {S : Set ℕ} (hS : IsIntervalSet S) : Set.OrdConnected S := by
  rcases isIntervalSet_iff.mp hS with ⟨a, b, _, rfl⟩
  exact Set.ordConnected_Icc

/-- The empty set is not an interval set. -/
@[simp]
lemma not_isIntervalSet_empty : ¬ IsIntervalSet ∅ := by
  intro h
  exact Set.not_nonempty_empty h.nonempty

/-- A subset `S : Set ℕ` is an interval if and only if its cast image in `ℤ` is a nonempty closed
integer interval `Set.Icc a b`. -/
theorem isIntervalSet_iff_natCast_image_eq_Icc {S : Set ℕ} :
    IsIntervalSet S ↔ ∃ a b : ℤ, a ≤ b ∧ (Nat.cast '' S : Set ℤ) = Set.Icc a b := by
  constructor
  · rintro ⟨a, b, hab, rfl⟩
    refine ⟨a, b, Int.ofNat_le.mpr hab, ?_⟩
    ext z
    simp only [Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨n, ⟨hna, hnb⟩, rfl⟩
      exact ⟨Int.ofNat_le.mpr hna, Int.ofNat_le.mpr hnb⟩
    · rintro ⟨hza, hzb⟩
      have hz0 : 0 ≤ z := le_trans (Int.natCast_nonneg a) hza
      refine ⟨z.toNat, ⟨?_, ?_⟩, Int.toNat_of_nonneg hz0⟩ <;> omega
  · rintro ⟨a, b, hab, hEq⟩
    have ha_mem : a ∈ (Nat.cast '' S : Set ℤ) := by
      rw [hEq]
      exact ⟨le_refl a, hab⟩
    rcases ha_mem with ⟨a₀, _, rfl⟩
    have hb0 : 0 ≤ b := le_trans (Int.natCast_nonneg a₀) hab
    refine ⟨a₀, b.toNat, by omega, ?_⟩
    ext n
    have hmem : ((n : ℤ) ∈ (Nat.cast '' S : Set ℤ)) ↔ n ∈ S :=
      Nat.cast_injective.mem_set_image
    rw [← hmem, hEq, Set.mem_Icc, Set.mem_Icc]
    omega

/-- A subset `S : Set ℕ` is an interval if and only if it is nonempty, finite, and
order-connected. -/
theorem isIntervalSet_iff_nonempty_finite_ordConnected {S : Set ℕ} :
    IsIntervalSet S ↔ S.Nonempty ∧ S.Finite ∧ Set.OrdConnected S := by
  refine ⟨fun h ↦ ⟨h.nonempty, h.finite, h.ordConnected⟩, ?_⟩
  rintro ⟨hne, hfin, hord⟩
  have ha_mem : sInf S ∈ S := Nat.sInf_mem hne
  have hb_mem : sSup S ∈ S := Nat.sSup_mem hne hfin.bddAbove
  refine ⟨sInf S, sSup S, le_csSup hfin.bddAbove ha_mem, ?_⟩
  refine Set.Subset.antisymm (fun x hx ↦ ⟨Nat.sInf_le hx, le_csSup hfin.bddAbove hx⟩) ?_
  exact hord.out ha_mem hb_mem

/-- Coercion of a `Finset ℕ` is an interval set if and only if it satisfies
`Finset.IsConsecutiveInterval`. -/
theorem isIntervalSet_coe_finset_iff (J : Finset ℕ) :
    IsIntervalSet (J : Set ℕ) ↔ J.IsConsecutiveInterval := by
  rw [isIntervalSet_iff, Finset.isConsecutiveInterval_iff]
  constructor <;> rintro ⟨a, b, hab, hJ⟩ <;> refine ⟨a, b, hab, ?_⟩
  · apply Finset.coe_injective
    simpa [Finset.coe_Icc] using hJ
  · simp [hJ]

/-- An interval set `S : Set ℕ` equals `Set.Icc (sInf S) (sSup S)` with
`sSup S + 1 = sInf S + S.ncard`. -/
theorem IsIntervalSet.eq_Icc_sInf_sSup_and_ncard {S : Set ℕ} (hS : IsIntervalSet S) :
    S = Set.Icc (sInf S) (sSup S) ∧ sSup S + 1 = sInf S + S.ncard := by
  rcases hS with ⟨a, b, hab, rfl⟩
  have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hab
  have hmin : sInf (Set.Icc a b) = a := by
    refine le_antisymm (Nat.sInf_le ⟨le_refl a, hab⟩) ?_
    exact le_csInf hne fun x hx ↦ hx.1
  have hmax : sSup (Set.Icc a b) = b := by
    refine le_antisymm ?_ (le_csSup (Set.finite_Icc a b).bddAbove ⟨hab, le_refl b⟩)
    exact csSup_le hne fun x hx ↦ hx.2
  have hcard : (Set.Icc a b).ncard = b + 1 - a := by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
  rw [hmin, hmax, hcard]
  exact ⟨rfl, by omega⟩

/-! ### 2. Edge Labelings, Incident Vertex Spectra, and `intervalSpectrumVerts` -/

section LabelingAndSpectrum

variable {V : Type*} {G : SimpleGraph V}

/-- On a graph with finitely many edges, an injective edge labeling `φ : G.EdgeLabeling ℕ` taking
values in `{1, ..., |E(G)|}` is equivalent to `G.IsBijectiveEdgeLabeling φ`. -/
theorem isBijectiveEdgeLabeling_iff_mapsTo_and_injective [Finite G.edgeSet]
    {φ : G.EdgeLabeling ℕ} :
    G.IsBijectiveEdgeLabeling φ ↔
      (∀ e : G.edgeSet, φ e ∈ Set.Icc 1 G.edgeSet.ncard) ∧ Function.Injective φ := by
  rw [SimpleGraph.isBijectiveEdgeLabeling_iff]
  refine ⟨fun h ↦ ⟨fun e ↦ h.mapsTo (Set.mem_univ e), Set.injOn_univ.mp h.injOn⟩, ?_⟩
  rintro ⟨hmaps, hinj⟩
  have hMaps : Set.MapsTo φ Set.univ (Set.Icc 1 G.edgeSet.ncard) := fun e _ ↦ hmaps e
  refine ⟨hMaps, Set.injOn_univ.mpr hinj, ?_⟩
  let m := G.edgeSet.ncard
  have hcard_dom : (Set.univ : Set G.edgeSet).ncard = m := by
    rw [Set.ncard_univ, Nat.card_coe_set_eq]
  have hcard_img : (φ '' Set.univ).ncard = m := by
    rw [Set.ncard_image_of_injective Set.univ hinj, hcard_dom]
  have hsub : φ '' Set.univ ⊆ Set.Icc 1 m := Set.image_subset_iff.mpr fun e _ ↦ hmaps e
  have hcard_cod : (Set.Icc 1 m).ncard = m := by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
    omega
  have heq : φ '' Set.univ = Set.Icc 1 m :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [hcard_cod, hcard_img]) (Set.finite_Icc 1 m)
  intro y hy
  rw [← heq] at hy
  exact hy

/-- Every injective edge labeling is a proper edge coloring. -/
theorem isProperEdgeColoring_of_injective {K : Type*} {φ : G.EdgeLabeling K}
    (hinj : Function.Injective φ) : G.IsProperEdgeColoring φ := by
  rw [SimpleGraph.isProperEdgeColoring_iff]
  intro e₁ e₂ hadj heq
  exact hadj.ne (hinj heq)

/-- Every bijective `[1, |E(G)|]` edge labeling is a proper edge coloring. -/
theorem isProperEdgeColoring_of_isBijectiveEdgeLabeling [Finite G.edgeSet]
    {φ : G.EdgeLabeling ℕ} (hφ : G.IsBijectiveEdgeLabeling φ) :
    G.IsProperEdgeColoring φ :=
  isProperEdgeColoring_of_injective hφ.injective

/-- Characterization of the vertex spectrum `φ.incidentColorSet x` ($S_G(x, \varphi)$) in terms of
edges `e ∈ E(G)` incident with `x`. -/
theorem mem_incidentColorSet_iff_exists_incident_edge {K : Type*} (φ : G.EdgeLabeling K)
    (x : V) (c : K) :
    c ∈ φ.incidentColorSet x ↔ ∃ e : G.edgeSet, x ∈ e.1 ∧ φ e = c := by
  rw [EdgeLabeling.mem_incidentColorSet_iff]
  constructor
  · rintro ⟨u, hadj, rfl⟩
    refine ⟨⟨s(x, u), G.mem_edgeSet.mpr hadj⟩, Sym2.mem_mk_left x u, ?_⟩
    rw [EdgeLabeling.get_eq]
  · rintro ⟨⟨e, he⟩, hxe, rfl⟩
    induction e using Sym2.ind with
    | _ a b =>
      rcases Sym2.mem_iff.mp (show x ∈ s(a, b) from hxe) with rfl | rfl
      · have hadj : G.Adj x b := G.mem_edgeSet.mp he
        exact ⟨b, hadj, EdgeLabeling.get_eq φ x b hadj⟩
      · have hadj : G.Adj x a := (G.mem_edgeSet.mp he).symm
        refine ⟨a, hadj, ?_⟩
        rw [EdgeLabeling.get_eq]
        exact congrArg φ (Subtype.ext Sym2.eq_swap)

/-- The subset $V_{\mathrm{int}}(G, \varphi)$ of vertices of `G` whose incident spectrum
`φ.incidentColorSet x` under `φ` is an interval of consecutive integers. -/
def intervalSpectrumVerts (G : SimpleGraph V) (φ : G.EdgeLabeling ℕ) : Set V :=
  {x : V | IsIntervalSet (φ.incidentColorSet x)}

lemma intervalSpectrumVerts_def (G : SimpleGraph V) (φ : G.EdgeLabeling ℕ) :
    intervalSpectrumVerts G φ = {x : V | IsIntervalSet (φ.incidentColorSet x)} := by
  rw [intervalSpectrumVerts]

@[simp]
lemma mem_intervalSpectrumVerts_iff {φ : G.EdgeLabeling ℕ} {x : V} :
    x ∈ intervalSpectrumVerts G φ ↔ IsIntervalSet (φ.incidentColorSet x) := by
  rw [intervalSpectrumVerts, Set.mem_ofPred_eq]

/-- Every vertex in `intervalSpectrumVerts G φ` is non-isolated in `G`. -/
theorem not_isIsolated_of_mem_intervalSpectrumVerts {φ : G.EdgeLabeling ℕ} {x : V}
    (hx : x ∈ intervalSpectrumVerts G φ) : ¬ G.IsIsolated x := by
  rw [mem_intervalSpectrumVerts_iff] at hx
  exact (φ.incidentColorSet_nonempty_iff x).mp hx.nonempty

/-- For a vertex `x ∈ intervalSpectrumVerts G φ` under a bijective edge labeling on a locally
finite graph, `φ.incidentColorSet x = Set.Icc (φ.minIncidentColor x) (φ.maxIncidentColor x)` and
`φ.maxIncidentColor x + 1 = φ.minIncidentColor x + G.degree x`. -/
theorem incidentColorSet_eq_Icc_and_degree [Finite G.edgeSet] [G.LocallyFinite]
    {φ : G.EdgeLabeling ℕ} (hφ : G.IsBijectiveEdgeLabeling φ) {x : V}
    (hx : x ∈ intervalSpectrumVerts G φ) :
    φ.incidentColorSet x = Set.Icc (φ.minIncidentColor x) (φ.maxIncidentColor x) ∧
      φ.maxIncidentColor x + 1 = φ.minIncidentColor x + G.degree x := by
  rw [mem_intervalSpectrumVerts_iff] at hx
  obtain ⟨hIcc, hspan⟩ := hx.eq_Icc_sInf_sSup_and_ncard
  have hdeg : (φ.incidentColorSet x).ncard = G.degree x :=
    (isProperEdgeColoring_of_isBijectiveEdgeLabeling hφ).ncard_incidentColorSet_eq_degree x
  rw [← EdgeLabeling.minIncidentColor_def, ← EdgeLabeling.maxIncidentColor_def] at hIcc hspan
  rw [hdeg] at hspan
  exact ⟨hIcc, hspan⟩

end LabelingAndSpectrum

/-! ### 3. Surrounding Subgraph $\mathrm{Surr}[H\text{ in }G]$ -/

section SurroundingSubgraph

variable {V : Type*}

private lemma edistToSet_le_zero_of_mem (G : SimpleGraph V) {H : G.Subgraph} {x : V}
    (hx : x ∈ H.verts) : G.edistToSet x H.verts ≤ 1 := by
  calc
    G.edistToSet x H.verts ≤ G.edist x x := G.edistToSet_le_of_mem hx
    _ = 0 := G.edist_self
    _ ≤ 1 := zero_le

/-- The **surrounding subgraph** $\mathrm{Surr}[H\text{ in }G]$ of a subgraph `H` in `G`, with
vertex set `{x : V | G.edistToSet x H.verts ≤ 1}` and edges consisting of all edges of `H`
together with all edges of `G` joining `{x | G.edistToSet x H.verts ≤ 1} \ H.verts` to
`H.verts`. -/
def surroundingSubgraph (G : SimpleGraph V) (H : G.Subgraph) : G.Subgraph where
  verts := {x : V | G.edistToSet x H.verts ≤ 1}
  Adj x y :=
    H.Adj x y ∨
      (G.Adj x y ∧
        ((x ∈ {z : V | G.edistToSet z H.verts ≤ 1} \ H.verts ∧ y ∈ H.verts) ∨
          (y ∈ {z : V | G.edistToSet z H.verts ≤ 1} \ H.verts ∧ x ∈ H.verts)))
  adj_sub := by
    rintro x y (hH | ⟨hG, _⟩)
    · exact H.adj_sub hH
    · exact hG
  edge_vert := by
    rintro x y (hH | ⟨_, ⟨hx, _⟩ | ⟨_, hx⟩⟩)
    · exact edistToSet_le_zero_of_mem G (H.edge_vert hH)
    · exact hx.1
    · exact edistToSet_le_zero_of_mem G hx
  symm := ⟨by
    rintro x y (hH | ⟨hG, h1 | h2⟩)
    · exact Or.inl (H.adj_symm hH)
    · exact Or.inr ⟨hG.symm, Or.inr h1⟩
    · exact Or.inr ⟨hG.symm, Or.inl h2⟩⟩

@[simp]
lemma surroundingSubgraph_verts (G : SimpleGraph V) (H : G.Subgraph) :
    (surroundingSubgraph G H).verts = {x : V | G.edistToSet x H.verts ≤ 1} := by
  rw [surroundingSubgraph]

/-- Membership in `(surroundingSubgraph G H).verts` holds if and only if `x ∈ H.verts` or `x` is
adjacent in `G` to some vertex of `H.verts`. -/
theorem mem_surroundingSubgraph_verts_iff {G : SimpleGraph V} {H : G.Subgraph} {x : V} :
    x ∈ (surroundingSubgraph G H).verts ↔ x ∈ H.verts ∨ ∃ y ∈ H.verts, G.Adj x y := by
  rw [surroundingSubgraph_verts, Set.mem_ofPred_eq]
  constructor
  · intro hle
    by_contra hnot
    push Not at hnot
    obtain ⟨hxH, hnoAdj⟩ := hnot
    have h2 : (2 : ℕ∞) ≤ G.edistToSet x H.verts := by
      rw [G.le_edistToSet_iff]
      intro y hy
      by_contra hlt
      have hlt2 : G.edist x y < ((1 : ℕ) + 1 : ℕ∞) := not_le.mp hlt
      have hle1 : G.edist x y ≤ 1 := ENat.lt_natCast_add_one_iff.mp hlt2
      rcases G.edist_le_one_iff_adj_or_eq.mp hle1 with hadj | rfl
      · exact hnoAdj y hy hadj
      · exact hxH hy
    exact absurd (le_trans h2 hle) (by decide)
  · rintro (hx | ⟨y, hy, hadj⟩)
    · exact edistToSet_le_zero_of_mem G hx
    · calc
        G.edistToSet x H.verts ≤ G.edist x y := G.edistToSet_le_of_mem hy
        _ = 1 := G.edist_eq_one_iff_adj.mpr hadj

@[simp]
lemma surroundingSubgraph_adj {G : SimpleGraph V} {H : G.Subgraph} {x y : V} :
    (surroundingSubgraph G H).Adj x y ↔
      H.Adj x y ∨
        (G.Adj x y ∧ ((x ∉ H.verts ∧ y ∈ H.verts) ∨ (y ∉ H.verts ∧ x ∈ H.verts))) := by
  rw [surroundingSubgraph]
  refine or_congr_right (and_congr_right fun hG ↦ ?_)
  constructor
  · rintro (⟨⟨_, hxnot⟩, hy⟩ | ⟨⟨_, hynot⟩, hx⟩)
    · exact Or.inl ⟨hxnot, hy⟩
    · exact Or.inr ⟨hynot, hx⟩
  · rintro (⟨hxnot, hy⟩ | ⟨hynot, hx⟩)
    · exact Or.inl ⟨⟨by
        have := mem_surroundingSubgraph_verts_iff (G := G) (H := H) (x := x)
        rw [surroundingSubgraph_verts] at this
        exact this.mpr (Or.inr ⟨y, hy, hG⟩), hxnot⟩, hy⟩
    · exact Or.inr ⟨⟨by
        have := mem_surroundingSubgraph_verts_iff (G := G) (H := H) (x := y)
        rw [surroundingSubgraph_verts] at this
        exact this.mpr (Or.inr ⟨x, hx, hG.symm⟩), hynot⟩, hx⟩

@[simp]
lemma surroundingSubgraph_bot (G : SimpleGraph V) :
    surroundingSubgraph G ⊥ = ⊥ := by
  ext x y
  · rw [mem_surroundingSubgraph_verts_iff]
    simp
  · simp

/-- Edge-set decomposition of `surroundingSubgraph G H` matching the definition
$E(\mathrm{Surr}[H\text{ in }G]) = E(H) \cup \{s(x, y) \in E(G) \mid
x \in V(\mathrm{Surr}[H\text{ in }G]) \setminus V(H), y \in H.verts\}$. -/
theorem surroundingSubgraph_edgeSet (G : SimpleGraph V) (H : G.Subgraph) :
    (surroundingSubgraph G H).edgeSet =
      H.edgeSet ∪
        {e : Sym2 V | ∃ x y : V, e = s(x, y) ∧ G.Adj x y ∧
          x ∈ (surroundingSubgraph G H).verts \ H.verts ∧ y ∈ H.verts} := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Subgraph.mem_edgeSet, Set.mem_union, Set.mem_ofPred_eq, Sym2.eq_iff]
    rw [surroundingSubgraph_adj]
    refine or_congr_right ?_
    constructor
    · rintro ⟨hG, ⟨hunot, hv⟩ | ⟨hvnot, hu⟩⟩
      · exact ⟨u, v, Or.inl ⟨rfl, rfl⟩, hG,
          ⟨mem_surroundingSubgraph_verts_iff.mpr (Or.inr ⟨v, hv, hG⟩), hunot⟩, hv⟩
      · exact ⟨v, u, Or.inr ⟨rfl, rfl⟩, hG.symm,
          ⟨mem_surroundingSubgraph_verts_iff.mpr (Or.inr ⟨u, hu, hG.symm⟩), hvnot⟩, hu⟩
    · rintro ⟨x, y, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hG, ⟨_, hxnot⟩, hy⟩
      · exact ⟨hG, Or.inl ⟨hxnot, hy⟩⟩
      · exact ⟨hG.symm, Or.inr ⟨hxnot, hy⟩⟩

/-- When `H` is an induced subgraph of `G`, two vertices are adjacent in `surroundingSubgraph G H`
if and only if they are adjacent in `G` and at least one of them belongs to `H.verts`. -/
theorem surroundingSubgraph_adj_of_isInduced {G : SimpleGraph V} {H : G.Subgraph}
    (hInd : H.IsInduced) {x y : V} :
    (surroundingSubgraph G H).Adj x y ↔ G.Adj x y ∧ (x ∈ H.verts ∨ y ∈ H.verts) := by
  rw [surroundingSubgraph_adj]
  constructor
  · rintro (hH | ⟨hG, ⟨_, hy⟩ | ⟨_, hx⟩⟩)
    · exact ⟨H.adj_sub hH, Or.inl (H.edge_vert hH)⟩
    · exact ⟨hG, Or.inr hy⟩
    · exact ⟨hG, Or.inl hx⟩
  · rintro ⟨hG, hx | hy⟩
    · by_cases hy : y ∈ H.verts
      · exact Or.inl (hInd hx hy hG)
      · exact Or.inr ⟨hG, Or.inr ⟨hy, hx⟩⟩
    · by_cases hx : x ∈ H.verts
      · exact Or.inl (hInd hx hy hG)
      · exact Or.inr ⟨hG, Or.inl ⟨hx, hy⟩⟩

/-- When `H` is an induced subgraph of `G`, the edge set of `surroundingSubgraph G H` consists of
all edges of `G` incident with at least one vertex of `H.verts`. -/
theorem surroundingSubgraph_edgeSet_of_isInduced {G : SimpleGraph V} {H : G.Subgraph}
    (hInd : H.IsInduced) :
    (surroundingSubgraph G H).edgeSet = {e ∈ G.edgeSet | ∃ y ∈ H.verts, y ∈ e} := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Subgraph.mem_edgeSet, surroundingSubgraph_adj_of_isInduced hInd,
      Set.mem_ofPred_eq, mem_edgeSet, Sym2.mem_iff]
    constructor
    · rintro ⟨hG, hu | hv⟩
      · exact ⟨hG, u, hu, Or.inl rfl⟩
      · exact ⟨hG, v, hv, Or.inr rfl⟩
    · rintro ⟨hG, y, hy, rfl | rfl⟩
      · exact ⟨hG, Or.inl hy⟩
      · exact ⟨hG, Or.inr hy⟩

end SurroundingSubgraph

/-! ### 4. Path-Forest Structure of $G[V_{\mathrm{int}}(G, \varphi)]$ (Proposition 1) -/

section PathForestStructure

variable {V : Type*}

/-- If an edge `{x, y}` has `x, y ∈ intervalSpectrumVerts G φ` under an injective edge labeling `φ`,
then its label cannot have both predecessor and successor in `φ.incidentColorSet x` whenever `y` has
degree at least `2` in `G`. Consequently, `φ.get x y h` is an endpoint of `φ.incidentColorSet x`. -/
private lemma get_eq_min_or_max_of_adj_intervalSpectrumVerts [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {φ : G.EdgeLabeling ℕ}
    (hφ : G.IsBijectiveEdgeLabeling φ) {x y : V} (hxy : G.Adj x y)
    (hx : x ∈ intervalSpectrumVerts G φ) (hy : y ∈ intervalSpectrumVerts G φ)
    (hdegy : 2 ≤ G.degree y) :
    φ.get x y hxy = φ.minIncidentColor x ∨ φ.get x y hxy = φ.maxIncidentColor x := by
  obtain ⟨hxIcc, _⟩ := incidentColorSet_eq_Icc_and_degree hφ hx
  obtain ⟨hyIcc, hyspan⟩ := incidentColorSet_eq_Icc_and_degree hφ hy
  set ℓ := φ.get x y hxy
  have hℓx : ℓ ∈ Set.Icc (φ.minIncidentColor x) (φ.maxIncidentColor x) := by
    rw [← hxIcc]
    exact φ.mem_incidentColorSet_of_adj hxy
  have hℓy : ℓ ∈ Set.Icc (φ.minIncidentColor y) (φ.maxIncidentColor y) := by
    rw [← hyIcc]
    change φ.get x y hxy ∈ φ.incidentColorSet y
    rw [EdgeLabeling.get_comm]
    exact φ.mem_incidentColorSet_of_adj hxy.symm
  by_contra hnot
  push Not at hnot
  obtain ⟨hne_min, hne_max⟩ := hnot
  have hlt_min : φ.minIncidentColor x < ℓ := lt_of_le_of_ne hℓx.1 (Ne.symm hne_min)
  have hlt_max : ℓ < φ.maxIncidentColor x := lt_of_le_of_ne hℓx.2 hne_max
  have hpred_x : ℓ - 1 ∈ φ.incidentColorSet x := by
    rw [hxIcc, Set.mem_Icc]
    omega
  have hsucc_x : ℓ + 1 ∈ φ.incidentColorSet x := by
    rw [hxIcc, Set.mem_Icc]
    omega
  have hℓy1 : φ.minIncidentColor y ≤ ℓ := hℓy.1
  have hℓy2 : ℓ ≤ φ.maxIncidentColor y := hℓy.2
  have hy_shared : ∃ m : ℕ, m ≠ ℓ ∧ m ∈ φ.incidentColorSet x ∧ m ∈ φ.incidentColorSet y := by
    by_cases hymin : φ.minIncidentColor y < ℓ
    · refine ⟨ℓ - 1, by omega, hpred_x, ?_⟩
      rw [hyIcc, Set.mem_Icc]
      omega
    · refine ⟨ℓ + 1, by omega, hsucc_x, ?_⟩
      rw [hyIcc, Set.mem_Icc]
      omega
  rcases hy_shared with ⟨m, hm_ne, hmx, hmy⟩
  obtain ⟨ex, hx_mem, hφex⟩ := (mem_incidentColorSet_iff_exists_incident_edge φ x m).mp hmx
  obtain ⟨ey, hy_mem, hφey⟩ := (mem_incidentColorSet_iff_exists_incident_edge φ y m).mp hmy
  have hexey : ex = ey := hφ.injective (hφex.trans hφey.symm)
  subst hexey
  have hpair : ex.1 = s(x, y) :=
    (Sym2.mem_and_mem_iff hxy.ne).mp ⟨hx_mem, hy_mem⟩
  have hex_eq : ex = ⟨s(x, y), G.mem_edgeSet.mpr hxy⟩ := Subtype.ext hpair
  apply hm_ne
  rw [← hφex, hex_eq]
  exact (EdgeLabeling.get_eq φ x y hxy).symm

/-- Every vertex in $G[V_{\mathrm{int}}(G, \varphi)]$ has degree at most `2` whenever
$\delta(G) \ge 2$ and $\varphi \in \tau(G)$. -/
private lemma degree_induce_intervalSpectrumVerts_le_two [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 2 ≤ G.minDegree)
    {φ : G.EdgeLabeling ℕ} (hφ : G.IsBijectiveEdgeLabeling φ)
    [Fintype (intervalSpectrumVerts G φ)]
    [DecidableRel (G.induce (intervalSpectrumVerts G φ)).Adj]
    (u : intervalSpectrumVerts G φ) :
    (G.induce (intervalSpectrumVerts G φ)).degree u ≤ 2 := by
  classical
  let H := G.induce (intervalSpectrumVerts G φ)
  let f : {w : intervalSpectrumVerts G φ // w ∈ H.neighborFinset u} → ℕ :=
    fun w ↦ φ.get u.1 w.1.1 (induce_adj.mp ((H.mem_neighborFinset u w.1).mp w.2))
  have hinj : Function.Injective f := by
    intro w₁ w₂ heq
    ext1
    ext1
    have h₁ : G.Adj u.1 w₁.1.1 := induce_adj.mp ((H.mem_neighborFinset u w₁.1).mp w₁.2)
    dsimp only [f] at heq
    rw [EdgeLabeling.get_eq, EdgeLabeling.get_eq] at heq
    have hsym := Subtype.ext_iff.mp (hφ.injective heq)
    change s(u.1, w₁.1.1) = s(u.1, w₂.1.1) at hsym
    rcases Sym2.eq_iff.mp hsym with ⟨_, h⟩ | ⟨huw₂, hw₁u⟩
    · exact h
    · exact hw₁u.trans huw₂
  have himg : Finset.univ.image f ⊆ {φ.minIncidentColor u.1, φ.maxIncidentColor u.1} := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨w, _, rfl⟩
    have hadj : G.Adj u.1 w.1.1 := induce_adj.mp ((H.mem_neighborFinset u w.1).mp w.2)
    have hdegw : 2 ≤ G.degree w.1.1 := le_trans hδ (G.minDegree_le_degree w.1.1)
    rcases get_eq_min_or_max_of_adj_intervalSpectrumVerts G hφ hadj u.2 w.1.2 hdegw with h | h <;>
      simp [f, h]
  calc
    (G.induce (intervalSpectrumVerts G φ)).degree u = (H.neighborFinset u).card :=
      (H.card_neighborFinset_eq_degree u).symm
    _ = (Finset.univ.image f).card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
    _ ≤ ({φ.minIncidentColor u.1, φ.maxIncidentColor u.1} : Finset ℕ).card :=
      Finset.card_le_card himg
    _ ≤ 2 := Finset.card_le_two

/-- Under a bijective edge labeling, $G[V_{\mathrm{int}}(G, \varphi)]$ contains no cycles. -/
private lemma isAcyclic_induce_intervalSpectrumVerts [Finite V]
    (G : SimpleGraph V) {φ : G.EdgeLabeling ℕ} (hφ : G.IsBijectiveEdgeLabeling φ) :
    (G.induce (intervalSpectrumVerts G φ)).IsAcyclic := by
  classical
  have : Fintype V := Fintype.ofFinite V
  intro u₀ p hp
  let emb : G.induce (intervalSpectrumVerts G φ) ↪g G :=
    Embedding.induce (intervalSpectrumVerts G φ)
  let q : G.Walk u₀.1 u₀.1 := p.map emb.toHom
  have hq : q.IsCycle :=
    (Walk.isCycle_map_iff_of_injective (f := emb.toHom) Subtype.val_injective).mpr hp
  have hmem_int : ∀ z ∈ q.support, z ∈ intervalSpectrumVerts G φ := by
    intro z hz
    change z ∈ (p.map emb.toHom).support at hz
    rw [Walk.support_map] at hz
    rcases List.mem_map.mp hz with ⟨w, _, rfl⟩
    exact w.2
  let S : Finset G.edgeSet := Finset.univ.filter fun e : G.edgeSet ↦ e.1 ∈ q.toSubgraph.edgeSet
  have hS_ne : S.Nonempty := by
    have hnotnil : ¬ q.Nil := hq.not_nil
    cases hq_eq : q with
    | nil =>
      rw [hq_eq] at hnotnil
      exact absurd Walk.Nil.nil hnotnil
    | @cons _ b _ hadj rest =>
      refine ⟨⟨s(u₀.1, b), G.mem_edgeSet.mpr hadj⟩, ?_⟩
      simp [S, hq_eq]
  obtain ⟨e₀, he₀S, hmin⟩ := S.exists_min_image φ hS_ne
  have he₀_sub : e₀.1 ∈ q.toSubgraph.edgeSet := (Finset.mem_filter.mp he₀S).2
  rcases e₀ with ⟨e_val, he_G⟩
  induction e_val using Sym2.ind with
  | _ x y =>
    have hxy_sub : q.toSubgraph.Adj x y := Subgraph.mem_edgeSet.mp he₀_sub
    have hxy : G.Adj x y := G.mem_edgeSet.mp he_G
    have hx_supp : x ∈ q.support := by
      have hx_v : x ∈ q.toSubgraph.verts := q.toSubgraph.edge_vert hxy_sub
      simpa using hx_v
    have hy_supp : y ∈ q.support := by
      have hy_v : y ∈ q.toSubgraph.verts := q.toSubgraph.edge_vert hxy_sub.symm
      simpa using hy_v
    let ℓ := φ ⟨s(x, y), he_G⟩
    have hsucc_mem : ∀ z w : V, z ∈ q.support → q.toSubgraph.Adj z w →
        s(z, w) = s(x, y) → ℓ + 1 ∈ φ.incidentColorSet z := by
      intro z w hz_supp hzw_sub hpair_eq
      have hcard2 : (q.toSubgraph.neighborSet z).ncard = 2 :=
        hq.ncard_neighborSet_toSubgraph_eq_two hz_supp
      obtain ⟨w', hw'_mem, hw'_ne⟩ : ∃ w' ∈ q.toSubgraph.neighborSet z, w' ≠ w := by
        by_contra hall
        push Not at hall
        have hsub : q.toSubgraph.neighborSet z ⊆ {w} := fun t ht ↦ hall t ht
        have hle1 : (q.toSubgraph.neighborSet z).ncard ≤ 1 :=
          le_trans (Set.ncard_le_ncard hsub) (by simp)
        omega
      have hzw'_sub : q.toSubgraph.Adj z w' := hw'_mem
      have hzw' : G.Adj z w' := q.toSubgraph.adj_sub hzw'_sub
      let e' : G.edgeSet := ⟨s(z, w'), G.mem_edgeSet.mpr hzw'⟩
      have he'S : e' ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Subgraph.mem_edgeSet.mpr hzw'_sub
      have he'_ne : e' ≠ ⟨s(x, y), he_G⟩ := by
        intro heq
        have hsym : s(z, w') = s(z, w) := (congrArg Subtype.val heq).trans hpair_eq.symm
        rcases Sym2.eq_iff.mp hsym with ⟨_, h⟩ | ⟨_, hw'z⟩
        · exact hw'_ne h
        · exact absurd hw'z.symm hzw'.ne
      have hle_φ : ℓ ≤ φ e' := hmin e' he'S
      have hne_φ : φ e' ≠ ℓ := fun hEq ↦ he'_ne (hφ.injective hEq)
      have hlt_φ : ℓ < φ e' := lt_of_le_of_ne hle_φ (Ne.symm hne_φ)
      have hz_int : IsIntervalSet (φ.incidentColorSet z) :=
        (mem_intervalSpectrumVerts_iff (G := G)).mp (hmem_int z hz_supp)
      have hℓ_mem : ℓ ∈ φ.incidentColorSet z := by
        refine (mem_incidentColorSet_iff_exists_incident_edge φ z ℓ).mpr ?_
        refine ⟨⟨s(x, y), he_G⟩, ?_, rfl⟩
        change z ∈ s(x, y)
        rw [← hpair_eq]
        exact Sym2.mem_mk_left z w
      have he'_mem : φ e' ∈ φ.incidentColorSet z :=
        (mem_incidentColorSet_iff_exists_incident_edge φ z (φ e')).mpr
          ⟨e', Sym2.mem_mk_left z w', rfl⟩
      exact hz_int.ordConnected.out hℓ_mem he'_mem ⟨by omega, by omega⟩
    have hx_succ : ℓ + 1 ∈ φ.incidentColorSet x :=
      hsucc_mem x y hx_supp hxy_sub rfl
    have hy_succ : ℓ + 1 ∈ φ.incidentColorSet y :=
      hsucc_mem y x hy_supp hxy_sub.symm (Sym2.eq_swap)
    obtain ⟨ex, hx_inc, hφex⟩ := (mem_incidentColorSet_iff_exists_incident_edge φ x (ℓ + 1)).mp
      hx_succ
    obtain ⟨ey, hy_inc, hφey⟩ := (mem_incidentColorSet_iff_exists_incident_edge φ y (ℓ + 1)).mp
      hy_succ
    have hexey : ex = ey := hφ.injective (hφex.trans hφey.symm)
    subst hexey
    have hpair : ex.1 = s(x, y) := (Sym2.mem_and_mem_iff hxy.ne).mp ⟨hx_inc, hy_inc⟩
    have hex_eq : ex = ⟨s(x, y), he_G⟩ := Subtype.ext hpair
    have hcontra : ℓ + 1 = ℓ := by
      rw [← hφex, hex_eq]
    omega

/-- If `G` is a finite simple graph with minimum degree at least `2`, `φ` is a bijective
`[1, |E(G)|]` edge labeling of `G`, and `intervalSpectrumVerts G φ` is nonempty, then the induced
subgraph `G.induce (intervalSpectrumVerts G φ)` is a nonempty forest each connected component of
which is isomorphic to a simple path graph. -/
theorem intervalSpectrumVerts_induce_isAcyclic_and_components_path
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hδ : 2 ≤ G.minDegree) {φ : G.EdgeLabeling ℕ}
    (hφ : G.IsBijectiveEdgeLabeling φ)
    (hne : (intervalSpectrumVerts G φ).Nonempty) :
    Nonempty (G.induce (intervalSpectrumVerts G φ)).ConnectedComponent ∧
      (G.induce (intervalSpectrumVerts G φ)).IsAcyclic ∧
      ∀ C : (G.induce (intervalSpectrumVerts G φ)).ConnectedComponent,
        Nonempty (C.toSimpleGraph ≃g pathGraph (Nat.card C)) := by
  classical
  have hne_sub : Nonempty (intervalSpectrumVerts G φ) := hne.to_subtype
  have hcomp_ne : Nonempty (G.induce (intervalSpectrumVerts G φ)).ConnectedComponent :=
    (G.induce (intervalSpectrumVerts G φ)).nonempty_connectedComponent_iff.mpr hne_sub
  have hacyc : (G.induce (intervalSpectrumVerts G φ)).IsAcyclic :=
    isAcyclic_induce_intervalSpectrumVerts G hφ
  refine ⟨hcomp_ne, hacyc, fun C ↦ ?_⟩
  let H := G.induce (intervalSpectrumVerts G φ)
  have htree : C.toSimpleGraph.IsTree := hacyc.isTree_connectedComponent C
  have hdegC : ∀ u : C, C.toSimpleGraph.degree u ≤ 2 := by
    intro u
    let g : C.toSimpleGraph.neighborSet u → H.neighborSet u.1 :=
      fun w ↦ ⟨w.1.1, (C.toSimpleGraph_adj u.2 w.1.2).mp w.2⟩
    have hg_inj : Function.Injective g := by
      intro a b h
      dsimp only [g] at h
      injection h with hval
      exact Subtype.ext (Subtype.ext hval)
    have hle : C.toSimpleGraph.degree u ≤ H.degree u.1 := by
      rw [← C.toSimpleGraph.card_neighborSet_eq_degree u, ← H.card_neighborSet_eq_degree u.1]
      exact Fintype.card_le_of_injective g hg_inj
    exact le_trans hle (degree_induce_intervalSpectrumVerts_le_two G hδ hφ u.1)
  rw [Nat.card_eq_fintype_card]
  exact htree.nonempty_iso_pathGraph_of_degree_le_two hdegC

end PathForestStructure

end Papers.arxiv_1307_1392
