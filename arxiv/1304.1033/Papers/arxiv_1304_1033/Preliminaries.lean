module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Carlos Hervés-Beloso and Monica Patriche,
"A Fixed Point Theorem and Equilibria of Abstract Economies with w-Upper Semicontinuous
Set-Valued Maps", arXiv:1304.1033 (v1), https://arxiv.org/abs/1304.1033. Original paper copyright
(c) 2013 Carlos Hervés-Beloso and Monica Patriche, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6 of
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Mathlib.Analysis.LocallyConvex.Basic
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Semicontinuity.Hemicontinuity

import PaperLib.Topology.FixedPoint.FanGlicksberg
import Mathlib.Analysis.LocallyConvex.AbsConvex

/-!
# Preliminaries on Set-Valued Maps and w-Upper Semicontinuity

This module formalizes the set-valued correspondence preliminaries, neighborhood-thickening
constructions, w-upper semicontinuity notions, and concrete interval counterexamples on subsets of
real topological vector spaces.

Given topological spaces $X, Y$ and $T : X \to \mathcal{P}(Y)$, we define its graph
$\mathrm{Gr}(T) \subseteq X \times Y$ and graph adherence
$\overline{T}(x) = \{y \in Y \mid (x, y) \in \overline{\mathrm{Gr}(T)}\}$, establish closedness,
monotonicity, compact-codomain upper hemicontinuity, and open-subspace restriction of
$\overline{T}$, introduce almost upper semicontinuity, and prove stability of upper hemicontinuity
under $x \mapsto (S(x) + C) \cap K$ for closed $C$ and compact $K$. For $Y \subseteq E$ and
$D \subseteq Y$, we define $T^V$, $T_{(1, 2)}^V$, and $T_{1, 2, V}$, prove
$\bigcap_{V \in \mathcal{B}} \overline{T^V}(x) \subseteq \overline{T}(x)$, formalize w-upper,
almost w-upper, and dual almost w-upper semicontinuity, and verify two real-interval examples.

## Main declarations

- `setValuedGraph`, `graphAdherence`, `closure_subset_graphAdherence`,
  `upperHemicontinuous_of_isClosed_setValuedGraph_of_isCompact`,
  `upperHemicontinuous_graphAdherence_of_subset_isCompact`, `graphAdherence_restrict_isOpen`.
- `AlmostUpperHemicontinuous`, `UpperHemicontinuous.almostUpperHemicontinuous`,
  `upperHemicontinuous_add_inter`.
- `IsOpenSymmNhdsZero`, `IsAbsConvexSymmNhds`, `isAbsConvexSymmNhds_iff_symm`,
  `hasBasis_isOpenSymmNhdsZero`, `hasBasis_isAbsConvexSymmNhds`.
- `thickenedMap`, `iInter_graphAdherence_thickenedMap_subset`,
  `iInter_graphAdherence_thickenedMap_isAbsConvexSymmNhds_subset`,
  `iInter_closure_add_subset_graphAdherence`.
- `IsWUpperSemicontinuous`, `IsAlmostWUpperSemicontinuous`,
  `isAlmostWUpperSemicontinuous_of_isCompact`, `dualThickenedMap`, `dualThickenedSubMap`,
  `image_subtypeVal_graphAdherence_dualThickenedMap`, `IsDualAlmostWUpperSemicontinuous`.
- `exampleTwoOneMap`, `not_upperHemicontinuous_exampleTwoOneMap`,
  `not_upperHemicontinuous_exampleTwoOneMap_inter_singleton`,
  `isWUpperSemicontinuous_exampleTwoOneMap`, `isAlmostWUpperSemicontinuous_exampleTwoOneMap`,
  `exampleTwoTwoMapOne`, `exampleTwoTwoMapTwo`, `not_upperHemicontinuous_exampleTwoTwoMapOne`,
  `isDualAlmostWUpperSemicontinuous_exampleTwoTwo`.

## Source correspondence

- Paper: Carlos Hervés-Beloso and Monica Patriche, "A Fixed Point Theorem and Equilibria of
  Abstract Economies with w-Upper Semicontinuous Set-Valued Maps", `arXiv:1304.1033v1`, Section 2
  ("Preliminaries and Notation", lines 111–291 of `main.tex`).
- Graph and graph adherence (lines 122–128): `setValuedGraph`, `graphAdherence`,
  `closure_subset_graphAdherence`, `subset_graphAdherence`, `isClosed_graphAdherence`,
  `setValuedGraph_graphAdherence_eq_closure`, `isClosed_setValuedGraph_graphAdherence`,
  `graphAdherence_mono`, `graphAdherence_inter_subset`, `graphAdherence_subset_of_isClosed`,
  `graphAdherence_eq_self_of_isClosed_setValuedGraph`, `graphAdherence_const_of_isClosed`,
  `closure_eq_self_of_isClosed_setValuedGraph`, `graphAdherence_restrict_isOpen`,
  `graphAdherence_congr_of_isOpen`, `upperHemicontinuous_of_isClosed_subspace_graph_of_isCompact`,
  `upperHemicontinuous_of_isClosed_setValuedGraph_of_isCompact`,
  `upperHemicontinuous_graphAdherence_of_isClosed_of_isCompact`,
  `upperHemicontinuous_graphAdherence_of_subset_isCompact`.
- Almost upper semicontinuity & Lemma 2.1 (lines 130–145): `AlmostUpperHemicontinuous`,
  `UpperHemicontinuous.almostUpperHemicontinuous`, `upperHemicontinuous_add_inter`.
- Thickened maps & Lemma 2.2 (lines 150–185): `IsOpenSymmNhdsZero`, `IsAbsConvexSymmNhds`,
  `isAbsConvexSymmNhds_iff_symm`, `IsAbsConvexSymmNhds.biInter`, `hasBasis_isAbsConvexSymmNhds`,
  `thickenedMap`, `iInter_graphAdherence_thickenedMap_subset`,
  `iInter_closure_add_subset_graphAdherence`,
  `iInter_graphAdherence_thickenedMap_isAbsConvexSymmNhds_subset`.
- Definitions 2.1–2.3 (lines 192–203, 243–250): `IsWUpperSemicontinuous`,
  `IsAlmostWUpperSemicontinuous`, `isAlmostWUpperSemicontinuous_of_isCompact`, `dualThickenedMap`,
  `dualThickenedSubMap`, `image_subtypeVal_graphAdherence_dualThickenedMap`,
  `IsDualAlmostWUpperSemicontinuous`.
- Examples 2.1–2.2 (lines 205–239, 252–291): `exampleTwoOneMap`,
  `not_upperHemicontinuous_exampleTwoOneMap`, `thickenedMap_exampleTwoOneMap_Ioo`,
  `not_upperHemicontinuous_exampleTwoOneMap_inter_singleton`,
  `graphAdherence_thickenedMap_exampleTwoOneMap_Ioo`, `isWUpperSemicontinuous_exampleTwoOneMap`,
  `isAlmostWUpperSemicontinuous_exampleTwoOneMap`, `exampleTwoTwoMapOne`, `exampleTwoTwoMapTwo`,
  `not_upperHemicontinuous_exampleTwoTwoMapOne`, `dualThickenedMap_exampleTwoTwo_Ioo_le_two`,
  `dualThickenedMap_exampleTwoTwo_Ioo_gt_two`, `graphAdherence_dualThickenedMap_exampleTwoTwo_Ioo`,
  `upperHemicontinuous_graphAdherence_dualThickenedMap_exampleTwoTwo`,
  `isDualAlmostWUpperSemicontinuous_exampleTwoTwo`.
-/

public section

namespace Papers.arxiv_1304_1033

open Set Filter Topology
open scoped Pointwise

/-! ### Graphs and Graph Adherence of Set-Valued Maps -/

section GraphDefs

/-- The graph $\{(x, y) \in X \times Y \mid y \in T(x)\}$ of a set-valued map
$T : X \to \mathcal{P}(Y)$. -/
@[expose]
def setValuedGraph {X Y : Type*} (T : X → Set Y) : Set (X × Y) :=
  {p : X × Y | p.2 ∈ T p.1}

lemma setValuedGraph_def {X Y : Type*} (T : X → Set Y) :
    setValuedGraph T = {p : X × Y | p.2 ∈ T p.1} := rfl

@[simp, grind =] lemma mem_setValuedGraph_iff {X Y : Type*} {T : X → Set Y} {p : X × Y} :
    p ∈ setValuedGraph T ↔ p.2 ∈ T p.1 := Iff.rfl

end GraphDefs

section GraphAdherence

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The graph-adherence correspondence $\overline{T} : X \to \mathcal{P}(Y)$ of a set-valued map
$T : X \to \mathcal{P}(Y)$ between topological spaces, sending each $x \in X$ to
$\{y \in Y \mid (x, y) \in \overline{\mathrm{Gr}(T)}\}$. -/
@[expose]
def graphAdherence (T : X → Set Y) (x : X) : Set Y :=
  {y : Y | (x, y) ∈ closure (setValuedGraph T)}

lemma graphAdherence_def (T : X → Set Y) (x : X) :
    graphAdherence T x = {y : Y | (x, y) ∈ closure (setValuedGraph T)} := rfl

@[simp, grind =] lemma mem_graphAdherence_iff {T : X → Set Y} {x : X} {y : Y} :
    y ∈ graphAdherence T x ↔ (x, y) ∈ closure (setValuedGraph T) := Iff.rfl

/-- For every set-valued map $T : X \to \mathcal{P}(Y)$ between topological spaces and every
$x \in X$, the fiber closure $\overline{T(x)}$ is contained in $\overline{T}(x)$. -/
lemma closure_subset_graphAdherence (T : X → Set Y) (x : X) :
    closure (T x) ⊆ graphAdherence T x := by
  intro y hy
  rw [mem_graphAdherence_iff, mem_closure_iff]
  intro O hO hxyO
  have hpre : IsOpen (Prod.mk x ⁻¹' O) := hO.preimage (continuous_const.prodMk continuous_id)
  rcases mem_closure_iff.mp hy (Prod.mk x ⁻¹' O) hpre hxyO with ⟨y', hy'O, hy'T⟩
  exact ⟨(x, y'), hy'O, hy'T⟩

/-- Every value $T(x)$ of a set-valued map $T : X \to \mathcal{P}(Y)$ is contained in its graph
adherence $\overline{T}(x)$. -/
lemma subset_graphAdherence (T : X → Set Y) (x : X) :
    T x ⊆ graphAdherence T x :=
  subset_closure.trans (closure_subset_graphAdherence T x)

/-- The graph of $\overline{T}$ equals the closure of the graph of $T$ in $X \times Y$. -/
@[simp] lemma setValuedGraph_graphAdherence_eq_closure (T : X → Set Y) :
    setValuedGraph (graphAdherence T) = closure (setValuedGraph T) := by ext ⟨x, y⟩; simp

/-- The graph of the graph-adherence correspondence $\overline{T}$ is closed in $X \times Y$. -/
lemma isClosed_setValuedGraph_graphAdherence (T : X → Set Y) :
    IsClosed (setValuedGraph (graphAdherence T)) := by
  rw [setValuedGraph_graphAdherence_eq_closure]; exact isClosed_closure

/-- Every fiber $\overline{T}(x)$ of the graph-adherence correspondence is closed in $Y$. -/
lemma isClosed_graphAdherence (T : X → Set Y) (x : X) : IsClosed (graphAdherence T x) :=
  isClosed_closure.preimage (continuous_const.prodMk continuous_id)

/-- Monotonicity of `graphAdherence`: if $S(z) \subseteq T(z)$ for all $z \in X$, then
$\overline{S}(x) \subseteq \overline{T}(x)$ for every $x \in X$. -/
lemma graphAdherence_mono {S T : X → Set Y} (hST : ∀ z, S z ⊆ T z) (x : X) :
    graphAdherence S x ⊆ graphAdherence T x :=
  fun _ hy ↦ closure_mono (fun p hp ↦ hST p.1 hp) hy

/-- The graph adherence of a pointwise intersection is contained in the intersection of the graph
adherences. -/
lemma graphAdherence_inter_subset (S T : X → Set Y) (x : X) :
    graphAdherence (fun z ↦ S z ∩ T z) x ⊆ graphAdherence S x ∩ graphAdherence T x :=
  subset_inter (graphAdherence_mono (fun _ ↦ inter_subset_left) x)
    (graphAdherence_mono (fun _ ↦ inter_subset_right) x)

/-- If a set-valued map $T : X \to \mathcal{P}(Y)$ has a closed graph in $X \times Y$, then
$\overline{T}(x) = T(x)$ for every $x \in X$. -/
lemma graphAdherence_eq_self_of_isClosed_setValuedGraph {T : X → Set Y}
    (hT : IsClosed (setValuedGraph T)) (x : X) : graphAdherence T x = T x := by
  ext y; rw [mem_graphAdherence_iff, hT.closure_eq, mem_setValuedGraph_iff]

/-- If a set-valued map $T : X \to \mathcal{P}(Y)$ has a closed graph in $X \times Y$, then every
fiber $T(x)$ equals its closure $\overline{T(x)}$ in $Y$. -/
lemma closure_eq_self_of_isClosed_setValuedGraph {T : X → Set Y}
    (hT : IsClosed (setValuedGraph T)) (x : X) : closure (T x) = T x := by
  have hclosed : IsClosed (T x) := by
    rw [← graphAdherence_eq_self_of_isClosed_setValuedGraph hT x]
    exact isClosed_graphAdherence T x
  exact hclosed.closure_eq

/-- If $C \subseteq Y$ is closed and $T(z) \subseteq C$ for all $z \in X$, then
$\overline{T}(x) \subseteq C$ for every $x \in X$. -/
lemma graphAdherence_subset_of_isClosed {T : X → Set Y} {C : Set Y} (hC : IsClosed C)
    (hTC : ∀ z, T z ⊆ C) (x : X) : graphAdherence T x ⊆ C := by
  intro y hy
  have hsub : closure (setValuedGraph T) ⊆ Prod.snd ⁻¹' C :=
    closure_minimal (fun p hp ↦ hTC p.1 hp) (hC.preimage continuous_snd)
  exact hsub hy

/-- For any closed set $C \subseteq Y$, the graph adherence of the constant correspondence
$z \mapsto C$ on a topological space $X$ equals $C$ at every $x \in X$. -/
lemma graphAdherence_const_of_isClosed {C : Set Y} (hC : IsClosed C) (x : X) :
    graphAdherence (fun _ : X ↦ C) x = C :=
  Subset.antisymm (graphAdherence_subset_of_isClosed hC (fun _ ↦ Subset.rfl) x)
    (by simpa [hC.closure_eq] using closure_subset_graphAdherence (fun _ : X ↦ C) x)

/-- If $D \subseteq Y$ is compact, $F : X \to \mathcal{P}(Y)$ satisfies $F(x) \subseteq D$ for all
$x \in X$, and $\{(x, d) \in X \times D \mid d \in F(x)\}$ is closed in $X \times D$, then $F$ is
upper hemicontinuous. -/
theorem upperHemicontinuous_of_isClosed_subspace_graph_of_isCompact {D : Set Y} {F : X → Set Y}
    (hD : IsCompact D) (hFD : ∀ x, F x ⊆ D)
    (hclosed : IsClosed {p : X × D | (p.2 : Y) ∈ F p.1}) :
    UpperHemicontinuous F := by
  rw [← upperHemicontinuousOn_univ_iff]
  refine upperHemicontinuousOn_of_isClosed_subspace_graph hD (fun x _ ↦ hFD x) ?_
  exact hclosed.preimage ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

/-- If $D \subseteq Y$ is compact, $F : X \to \mathcal{P}(Y)$ satisfies $F(x) \subseteq D$ for all
$x \in X$, and $F$ has a closed graph in $X \times Y$, then $F$ is upper hemicontinuous. -/
theorem upperHemicontinuous_of_isClosed_setValuedGraph_of_isCompact {D : Set Y} {F : X → Set Y}
    (hD : IsCompact D) (hFD : ∀ x, F x ⊆ D) (hclosed : IsClosed (setValuedGraph F)) :
    UpperHemicontinuous F :=
  upperHemicontinuous_of_isClosed_subspace_graph_of_isCompact hD hFD
    (hclosed.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))

/-- If $D \subseteq Y$ is closed and compact and $F(x) \subseteq D$ for all $x \in X$, then the
graph-adherence correspondence $\overline{F}$ is upper hemicontinuous. -/
theorem upperHemicontinuous_graphAdherence_of_isClosed_of_isCompact {D : Set Y} {F : X → Set Y}
    (hD_closed : IsClosed D) (hD_cpt : IsCompact D) (hFD : ∀ x, F x ⊆ D) :
    UpperHemicontinuous (graphAdherence F) :=
  upperHemicontinuous_of_isClosed_setValuedGraph_of_isCompact hD_cpt
    (graphAdherence_subset_of_isClosed hD_closed hFD) (isClosed_setValuedGraph_graphAdherence F)

/-- In a Hausdorff space $Y$, if $D \subseteq Y$ is compact and $F(x) \subseteq D$ for all
$x \in X$, then the graph-adherence correspondence $\overline{F}$ is upper hemicontinuous. -/
theorem upperHemicontinuous_graphAdherence_of_subset_isCompact [T2Space Y] {D : Set Y}
    {F : X → Set Y} (hD : IsCompact D) (hFD : ∀ x, F x ⊆ D) :
    UpperHemicontinuous (graphAdherence F) :=
  upperHemicontinuous_graphAdherence_of_isClosed_of_isCompact hD.isClosed hD hFD

/-- Restricting a set-valued map $T : X \to \mathcal{P}(Y)$ to an open subset $W \subseteq X$
commutes with `graphAdherence` at every point $x \in W$. -/
lemma graphAdherence_restrict_isOpen {W : Set X} (hW : IsOpen W) (T : X → Set Y) (x : W) :
    graphAdherence (fun z : W ↦ T z.1) x = graphAdherence T x.1 := by
  ext y
  rw [mem_graphAdherence_iff, mem_graphAdherence_iff, mem_closure_iff, mem_closure_iff]
  constructor
  · intro h O hO hxyO
    have hpre : IsOpen ((fun p : W × Y ↦ (p.1.1, p.2)) ⁻¹' O) :=
      hO.preimage ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    rcases h _ hpre hxyO with ⟨⟨z, y'⟩, hzO, hy'T⟩
    exact ⟨(z.1, y'), hzO, hy'T⟩
  · intro h O' hO' hxyO'
    rcases isOpen_prod_iff.mp hO' x y hxyO' with ⟨U₁, U₂, hU₁, hU₂, hxU₁, hyU₂, hprod⟩
    rcases isOpen_induced_iff.mp hU₁ with ⟨V₁, hV₁, hV₁eq⟩
    have hxV₁ : x.1 ∈ V₁ := by change x ∈ Subtype.val ⁻¹' V₁; rwa [hV₁eq]
    rcases h ((V₁ ∩ W) ×ˢ U₂) ((hV₁.inter hW).prod hU₂) ⟨⟨hxV₁, x.2⟩, hyU₂⟩ with
      ⟨⟨x', y'⟩, ⟨⟨hx'V₁, hx'W⟩, hy'U₂⟩, hy'T⟩
    have hx'U₁ : (⟨x', hx'W⟩ : W) ∈ U₁ := by rw [← hV₁eq]; exact hx'V₁
    exact ⟨(⟨x', hx'W⟩, y'), hprod ⟨hx'U₁, hy'U₂⟩, hy'T⟩

/-- If two set-valued maps $S, T : X \to \mathcal{P}(Y)$ agree on an open set $W \subseteq X$, then
their graph adherences agree at every $x \in W$. -/
lemma graphAdherence_congr_of_isOpen {W : Set X} {S T : X → Set Y} (hW : IsOpen W)
    (hST : ∀ z ∈ W, S z = T z) {x : X} (hx : x ∈ W) :
    graphAdherence S x = graphAdherence T x := by
  rw [← graphAdherence_restrict_isOpen hW S ⟨x, hx⟩,
    ← graphAdherence_restrict_isOpen hW T ⟨x, hx⟩]
  congr 1; ext ⟨z, hz⟩; rw [hST z hz]

end GraphAdherence

/-! ### Almost Upper Semicontinuity and Stability Under Closed-Compact Operations -/

section AlmostUpperHemicontinuous

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A set-valued map $T : X \to \mathcal{P}(Y)$ between topological spaces is almost upper
semicontinuous if for every $x \in X$ and every open set $V \subseteq Y$ with $T(x) \subseteq V$,
there exists an open neighborhood $U \subseteq X$ of $x$ such that $T(y) \subseteq \overline{V}$
for all $y \in U$. -/
def AlmostUpperHemicontinuous (T : X → Set Y) : Prop :=
  ∀ x : X, ∀ V : Set Y, IsOpen V → T x ⊆ V →
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, T y ⊆ closure V

lemma almostUpperHemicontinuous_def (T : X → Set Y) :
    AlmostUpperHemicontinuous T ↔
      ∀ x : X, ∀ V : Set Y, IsOpen V → T x ⊆ V →
        ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, T y ⊆ closure V := Iff.rfl

@[simp, grind =] lemma almostUpperHemicontinuous_iff {T : X → Set Y} :
    AlmostUpperHemicontinuous T ↔
      ∀ x : X, ∀ V : Set Y, IsOpen V → T x ⊆ V →
        ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, T y ⊆ closure V := Iff.rfl

/-- Every upper hemicontinuous set-valued map $T : X \to \mathcal{P}(Y)$ is almost upper
semicontinuous. -/
lemma UpperHemicontinuous.almostUpperHemicontinuous {T : X → Set Y} (hT : UpperHemicontinuous T) :
    AlmostUpperHemicontinuous T := by
  intro x V hV hTV
  rcases mem_nhds_iff.mp (hT.forall_isOpen x V hV hTV) with ⟨U, hU_sub, hU_open, hxU⟩
  exact ⟨U, hU_open, hxU, fun y hyU ↦ (hU_sub hyU).trans subset_closure⟩

end AlmostUpperHemicontinuous

section UpperHemicontinuousAddInter

/-- Let $X$ be a topological space and $Y$ be a topological additive group. If
$S : X \to \mathcal{P}(Y)$ is upper hemicontinuous, $C \subseteq Y$ is closed, and $K \subseteq Y$
is compact, then the correspondence $x \mapsto (S(x) + C) \cap K$ is upper hemicontinuous. -/
theorem upperHemicontinuous_add_inter {X Y : Type*} [TopologicalSpace X] [AddCommGroup Y]
    [TopologicalSpace Y] [IsTopologicalAddGroup Y] {S : X → Set Y} {C K : Set Y}
    (hS : UpperHemicontinuous S) (hC : IsClosed C) (hK : IsCompact K) :
    UpperHemicontinuous (fun x ↦ (S x + C) ∩ K) := by
  refine UpperHemicontinuous.of_forall_isOpen fun x V hV hSV ↦ ?_
  let F : Set Y := K ∩ Vᶜ
  have hFC_closed : IsClosed (F + -C) :=
    hC.neg.add_left_of_isCompact (hK.inter_right hV.isClosed_compl)
  have hSx : S x ⊆ (F + -C)ᶜ := by
    intro y hyS hyFC
    rcases mem_add.mp hyFC with ⟨f, ⟨hfK, hfV⟩, w, hwC, hfw⟩
    have hyc : y + -w = f := by rw [← hfw]; abel
    exact hfV (hSV ⟨hyc ▸ add_mem_add hyS (mem_neg.mp hwC), hfK⟩)
  refine (hS.forall_isOpen x (F + -C)ᶜ hFC_closed.isOpen_compl hSx).mono fun x' hx' z hz ↦ ?_
  by_contra hzV
  rcases mem_add.mp hz.1 with ⟨y, hyS, c, hcC, hyc⟩
  exact hx' hyS (mem_add.mpr ⟨z, ⟨hz.2, hzV⟩, -c, neg_mem_neg.mpr hcC, by rw [← hyc]; abel⟩)

end UpperHemicontinuousAddInter

/-! ### Neighborhood Bases, Thickened Maps, and w-Upper Semicontinuity -/

section SymmNhds

variable {E : Type*} [AddGroup E] [TopologicalSpace E]

/-- Predicate stating that $V \subseteq E$ is an open symmetric neighborhood of $0$ in a
topological additive group $E$, meaning $V$ is open, $0 \in V$, and $-v \in V$ for all $v \in V$. -/
def IsOpenSymmNhdsZero (V : Set E) : Prop := IsOpen V ∧ (0 : E) ∈ V ∧ ∀ v ∈ V, -v ∈ V

lemma isOpenSymmNhdsZero_def (V : Set E) :
    IsOpenSymmNhdsZero V ↔ IsOpen V ∧ (0 : E) ∈ V ∧ ∀ v ∈ V, -v ∈ V := Iff.rfl

@[simp, grind =] lemma isOpenSymmNhdsZero_iff {V : Set E} :
    IsOpenSymmNhdsZero V ↔ IsOpen V ∧ (0 : E) ∈ V ∧ ∀ v ∈ V, -v ∈ V := Iff.rfl

/-- In any topological additive group $E$, the open symmetric neighborhoods of $0$ form a
neighborhood basis of $0$. -/
lemma hasBasis_isOpenSymmNhdsZero [IsTopologicalAddGroup E] :
    (𝓝 (0 : E)).HasBasis IsOpenSymmNhdsZero id := by
  refine Filter.hasBasis_iff.mpr fun U ↦ ⟨fun hU ↦ ?_, fun ⟨V, hV, hVU⟩ ↦
    Filter.mem_of_superset (hV.1.mem_nhds hV.2.1) hVU⟩
  rcases mem_nhds_iff.mp hU with ⟨O, hOU, hO_open, h0O⟩
  refine ⟨O ∩ Neg.neg ⁻¹' O, ⟨hO_open.inter (hO_open.preimage continuous_neg),
    ⟨h0O, by simpa using h0O⟩, fun v hv ↦ ⟨hv.2, by simpa using hv.1⟩⟩,
    inter_subset_left.trans hOU⟩

end SymmNhds

section AbsConvexNhds

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- Predicate stating that $V \subseteq E$ is an open absolutely convex symmetric neighborhood of
$0$ in a real topological module $E$, meaning $V$ is open, $0 \in V$, $V$ is convex over
$\mathbb{R}$, and $V$ is balanced over $\mathbb{R}$. -/
def IsAbsConvexSymmNhds (V : Set E) : Prop :=
  IsOpen V ∧ (0 : E) ∈ V ∧ Convex ℝ V ∧ Balanced ℝ V

lemma isAbsConvexSymmNhds_def (V : Set E) :
    IsAbsConvexSymmNhds V ↔ IsOpen V ∧ (0 : E) ∈ V ∧ Convex ℝ V ∧ Balanced ℝ V := Iff.rfl

@[simp, grind =] lemma isAbsConvexSymmNhds_iff {V : Set E} :
    IsAbsConvexSymmNhds V ↔ IsOpen V ∧ (0 : E) ∈ V ∧ Convex ℝ V ∧ Balanced ℝ V := Iff.rfl

/-- Every open absolutely convex symmetric neighborhood of $0$ is an open symmetric neighborhood of
$0$. -/
lemma IsAbsConvexSymmNhds.isOpenSymmNhdsZero {V : Set E} (hV : IsAbsConvexSymmNhds V) :
    IsOpenSymmNhdsZero V :=
  ⟨hV.1, hV.2.1, fun _ hv ↦ hV.2.2.2.neg_mem_iff.mpr hv⟩

/-- Over $\mathbb{R}$, a subset $V \subseteq E$ satisfies `IsAbsConvexSymmNhds` if and only if $V$
is an open convex symmetric neighborhood of $0$. -/
lemma isAbsConvexSymmNhds_iff_symm {V : Set E} :
    IsAbsConvexSymmNhds V ↔ IsOpen V ∧ (0 : E) ∈ V ∧ Convex ℝ V ∧ ∀ v ∈ V, -v ∈ V := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.isOpenSymmNhdsZero.2.2⟩, ?_⟩
  rintro ⟨hOpen, h0, hConv, hSymm⟩
  refine ⟨hOpen, h0, hConv, balanced_iff_smul_mem.mpr fun a ha v hv ↦ ?_⟩
  rcases abs_le.mp (Real.norm_eq_abs a ▸ ha) with ⟨ha_low, ha_high⟩
  have hcomb : ((1 + a) / 2) • v + ((1 - a) / 2) • (-v) ∈ V :=
    hConv hv (hSymm v hv) (by linarith) (by linarith) (by ring)
  have heq : ((1 + a) / 2) • v + ((1 - a) / 2) • (-v) = a • v := by
    rw [smul_neg, ← sub_eq_add_neg, ← sub_smul]; congr 1; ring
  rwa [heq] at hcomb

/-- The intersection of two open absolutely convex symmetric neighborhoods of $0$ is again an open
absolutely convex symmetric neighborhood of $0$. -/
lemma IsAbsConvexSymmNhds.inter {V₁ V₂ : Set E} (h₁ : IsAbsConvexSymmNhds V₁)
    (h₂ : IsAbsConvexSymmNhds V₂) : IsAbsConvexSymmNhds (V₁ ∩ V₂) :=
  ⟨h₁.1.inter h₂.1, ⟨h₁.2.1, h₂.2.1⟩, h₁.2.2.1.inter h₂.2.2.1, h₁.2.2.2.inter h₂.2.2.2⟩

/-- The whole space $E$ is an open absolutely convex symmetric neighborhood of $0$. -/
lemma isAbsConvexSymmNhds_univ : IsAbsConvexSymmNhds (univ : Set E) :=
  ⟨isOpen_univ, mem_univ 0, convex_univ, balanced_univ⟩

/-- Finite intersections of open absolutely convex symmetric neighborhoods of $0$ remain open
absolutely convex symmetric neighborhoods of $0$. -/
lemma IsAbsConvexSymmNhds.biInter {ι : Type*} (s : Finset ι) {V : ι → Set E}
    (hV : ∀ k ∈ s, IsAbsConvexSymmNhds (V k)) :
    IsAbsConvexSymmNhds (⋂ k ∈ s, V k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isAbsConvexSymmNhds_univ
  | insert a s _ ih =>
    rw [Finset.set_biInter_insert]
    exact (hV a (Finset.mem_insert_self a s)).inter
      (ih fun k hk ↦ hV k (Finset.mem_insert_of_mem hk))

/-- In any locally convex real topological vector space $E$, the open absolutely convex symmetric
neighborhoods of $0$ form a neighborhood basis of $0$. -/
lemma hasBasis_isAbsConvexSymmNhds [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] :
    (𝓝 (0 : E)).HasBasis IsAbsConvexSymmNhds id :=
  (nhds_hasBasis_absConvex_open ℝ E).to_hasBasis
    (fun V hV ↦ ⟨V, ⟨hV.2.1, hV.1, hV.2.2.2, hV.2.2.1⟩, Subset.rfl⟩)
    (fun V hV ↦ ⟨V, ⟨hV.2.1, hV.1, hV.2.2.2, hV.2.2.1⟩, Subset.rfl⟩)

end AbsConvexNhds

section ThickenedDefs

variable {X E : Type*} {Y : Set E} [Add E]

/-- Given a subset $Y \subseteq E$ of a space with addition, a subset $D \subseteq Y$, a set-valued
map $T : X \to \mathcal{P}(Y)$, and $V \subseteq E$, the thickened correspondence
$T^V : X \to \mathcal{P}(Y)$ sends $x \in X$ to $\{y \in D \mid y \in T(x) + V\}$. -/
@[expose]
def thickenedMap (D : Set Y) (T : X → Set Y) (V : Set E) (x : X) : Set Y :=
  {y ∈ D | (y : E) ∈ (((↑) : Y → E) '' T x) + V}

lemma thickenedMap_def (D : Set Y) (T : X → Set Y) (V : Set E) (x : X) :
    thickenedMap D T V x = {y ∈ D | (y : E) ∈ (((↑) : Y → E) '' T x) + V} := rfl

@[simp, grind =]
lemma mem_thickenedMap_iff {D : Set Y} {T : X → Set Y} {V : Set E} {x : X} {y : Y} :
    y ∈ thickenedMap D T V x ↔ y ∈ D ∧ (y : E) ∈ (((↑) : Y → E) '' T x) + V := Iff.rfl

/-- Every value $T^V(x)$ of `thickenedMap` is contained in $D$. -/
lemma thickenedMap_subset (D : Set Y) (T : X → Set Y) (V : Set E) (x : X) :
    thickenedMap D T V x ⊆ D := fun _ hy ↦ hy.1

/-- Monotonicity of `thickenedMap` in the neighborhood parameter: if $V_1 \subseteq V_2$, then
$T^{V_1}(x) \subseteq T^{V_2}(x)$ for every $x \in X$. -/
lemma thickenedMap_mono_nhds {D : Set Y} {T : X → Set Y} {V₁ V₂ : Set E} (hV : V₁ ⊆ V₂) (x : X) :
    thickenedMap D T V₁ x ⊆ thickenedMap D T V₂ x :=
  fun _ hy ↦ ⟨hy.1, add_subset_add_left hV hy.2⟩

/-- Monotonicity of `thickenedMap` in the correspondence: if $S(x) \subseteq T(x)$, then
$S^V(x) \subseteq T^V(x)$. -/
lemma thickenedMap_mono_map {D : Set Y} {S T : X → Set Y} {V : Set E} {x : X} (hST : S x ⊆ T x) :
    thickenedMap D S V x ⊆ thickenedMap D T V x :=
  fun _ hy ↦ ⟨hy.1, add_subset_add_right (image_mono hST) hy.2⟩

/-- Given a subset $Y \subseteq E$ of a space with addition, a subset $D \subseteq Y$, two
set-valued maps $T_1, T_2 : X \to \mathcal{P}(Y)$, and $V \subseteq E$, the dual thickened
correspondence $T_{(1, 2)}^V : X \to \mathcal{P}(D)$ sends $x \in X$ to
$\{d \in D \mid d \in (T_1(x) + V) \cap T_2(x)\}$. -/
@[expose]
def dualThickenedMap (D : Set Y) (T₁ T₂ : X → Set Y) (V : Set E) (x : X) : Set D :=
  {d : D | ((d : Y) : E) ∈ (((↑) : Y → E) '' T₁ x) + V ∧ (d : Y) ∈ T₂ x}

lemma dualThickenedMap_def (D : Set Y) (T₁ T₂ : X → Set Y) (V : Set E) (x : X) :
    dualThickenedMap D T₁ T₂ V x =
      {d : D | ((d : Y) : E) ∈ (((↑) : Y → E) '' T₁ x) + V ∧ (d : Y) ∈ T₂ x} := rfl

@[simp, grind =]
lemma mem_dualThickenedMap_iff {D : Set Y} {T₁ T₂ : X → Set Y} {V : Set E} {x : X} {d : D} :
    d ∈ dualThickenedMap D T₁ T₂ V x ↔
      ((d : Y) : E) ∈ (((↑) : Y → E) '' T₁ x) + V ∧ (d : Y) ∈ T₂ x := Iff.rfl

/-- Ambient-subspace version of `dualThickenedMap` valued in $\mathcal{P}(Y)$, sending $x \in X$
to $\{y \in D \mid y \in (T_1(x) + V) \cap T_2(x)\}$. -/
@[expose]
def dualThickenedSubMap (D : Set Y) (T₁ T₂ : X → Set Y) (V : Set E) (x : X) : Set Y :=
  {y ∈ D | (y : E) ∈ (((↑) : Y → E) '' T₁ x) + V ∧ y ∈ T₂ x}

lemma dualThickenedSubMap_def (D : Set Y) (T₁ T₂ : X → Set Y) (V : Set E) (x : X) :
    dualThickenedSubMap D T₁ T₂ V x =
      {y ∈ D | (y : E) ∈ (((↑) : Y → E) '' T₁ x) + V ∧ y ∈ T₂ x} := rfl

@[simp, grind =]
lemma mem_dualThickenedSubMap_iff {D : Set Y} {T₁ T₂ : X → Set Y} {V : Set E} {x : X} {y : Y} :
    y ∈ dualThickenedSubMap D T₁ T₂ V x ↔
      y ∈ D ∧ ((y : E) ∈ (((↑) : Y → E) '' T₁ x) + V ∧ y ∈ T₂ x) := Iff.rfl

/-- Every value of `dualThickenedSubMap` equals the intersection of `thickenedMap` with $T_2(x)$. -/
lemma dualThickenedSubMap_eq_thickenedMap_inter (D : Set Y) (T₁ T₂ : X → Set Y) (V : Set E)
    (x : X) : dualThickenedSubMap D T₁ T₂ V x = thickenedMap D T₁ V x ∩ T₂ x := by
  ext y; simp [and_assoc]

/-- Every value of `dualThickenedSubMap` is contained in $D$. -/
lemma dualThickenedSubMap_subset (D : Set Y) (T₁ T₂ : X → Set Y) (V : Set E) (x : X) :
    dualThickenedSubMap D T₁ T₂ V x ⊆ D := fun _ hy ↦ hy.1

end ThickenedDefs

section ThickenedMaps

private lemma exists_nhds_basis_add_sub_mem {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] {𝔅 : Set (Set E)} (h𝔅 : (𝓝 (0 : E)).HasBasis (· ∈ 𝔅) id)
    {y₀ : E} {OE : Set E} (hOE : IsOpen OE) (hy₀ : y₀ ∈ OE) :
    ∃ W ∈ 𝔅, (0 : E) ∈ interior W ∧ ∀ w₁ ∈ W, ∀ w₂ ∈ W, y₀ + w₁ - w₂ ∈ OE := by
  have hf_nhds : (fun p : E × E ↦ y₀ + p.1 - p.2) ⁻¹' OE ∈ 𝓝 ((0 : E), (0 : E)) :=
    (hOE.preimage ((continuous_const.add continuous_fst).sub continuous_snd)).mem_nhds
      (by simpa using hy₀)
  rcases mem_nhds_prod_iff.mp hf_nhds with ⟨N₁, hN₁, N₂, hN₂, hNprod⟩
  rcases h𝔅.mem_iff.mp (Filter.inter_mem hN₁ hN₂) with ⟨W, hW𝔅, hWsub⟩
  refine ⟨W, hW𝔅, mem_interior_iff_mem_nhds.mpr (h𝔅.mem_of_mem hW𝔅), fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  exact hNprod (mk_mem_prod (hWsub hw₁).1 (hWsub hw₂).2)

/-- Let $X$ be a topological space, $E$ be a topological additive group, $Y \subseteq E$,
$D \subseteq Y$, $T : X \to \mathcal{P}(Y)$, and $\mathcal{B}$ be any neighborhood basis of $0$ in
$E$. Then $\bigcap_{V \in \mathcal{B}} \overline{T^V}(x) \subseteq \overline{T}(x)$ for every
$x \in X$. -/
theorem iInter_graphAdherence_thickenedMap_subset {X E : Type*} [TopologicalSpace X]
    [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] {Y : Set E} {D : Set Y}
    {T : X → Set Y} {𝔅 : Set (Set E)} (h𝔅 : (𝓝 (0 : E)).HasBasis (· ∈ 𝔅) id) (x : X) :
    (⋂ V ∈ 𝔅, graphAdherence (thickenedMap D T V) x) ⊆ graphAdherence T x := by
  intro y hy; rw [mem_graphAdherence_iff, mem_closure_iff]; intro O hO hxyO
  rcases isOpen_prod_iff.mp hO x y hxyO with ⟨U, OY, hU, hOY, hxU, hyOY, hprod⟩
  rcases isOpen_induced_iff.mp hOY with ⟨OE, hOE, hOE_eq⟩
  have hyOE : (y : E) ∈ OE := by change y ∈ Subtype.val ⁻¹' OE; rwa [hOE_eq]
  obtain ⟨W, hW𝔅, h0W, hWsub⟩ := exists_nhds_basis_add_sub_mem h𝔅 hOE hyOE
  let GY : Set Y := {z : Y | (z : E) - (y : E) ∈ interior W}
  have hGY_open : IsOpen GY :=
    isOpen_interior.preimage (continuous_subtype_val.sub continuous_const)
  have hyW : (x, y) ∈ closure (setValuedGraph (thickenedMap D T W)) :=
    mem_graphAdherence_iff.mp (mem_iInter₂.mp hy W hW𝔅)
  rcases mem_closure_iff.mp hyW (U ×ˢ GY) (hU.prod hGY_open) ⟨hxU, by simpa [GY] using h0W⟩ with
    ⟨⟨x', z⟩, ⟨hx'U, hzGY⟩, hzTW⟩
  rcases mem_add.mp (mem_thickenedMap_iff.mp hzTW).2 with ⟨_, ⟨y', hy'T, rfl⟩, w₂, hw₂W, hy'w⟩
  have hy'eq : (y' : E) = (y : E) + ((z : E) - (y : E)) - w₂ := by rw [← hy'w]; abel
  have hy'OY : y' ∈ OY := by
    rw [← hOE_eq]; change (y' : E) ∈ OE; rw [hy'eq]
    exact hWsub _ (interior_subset hzGY) _ hw₂W
  exact ⟨(x', y'), hprod ⟨hx'U, hy'OY⟩, hy'T⟩

/-- In a locally convex real topological vector space $E$, for every subset $Y \subseteq E$,
subset $D \subseteq Y$, set-valued map $T : X \to \mathcal{P}(Y)$, and $x \in X$, the intersection
$\bigcap_{V} \overline{T^V}(x)$ over all open absolutely convex symmetric neighborhoods $V$ of $0$
is contained in $\overline{T}(x)$. -/
theorem iInter_graphAdherence_thickenedMap_isAbsConvexSymmNhds_subset {X E : Type*}
    [TopologicalSpace X] [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {Y : Set E} {D : Set Y} {T : X → Set Y} (x : X) :
    (⋂ (V : Set E) (_ : IsAbsConvexSymmNhds V), graphAdherence (thickenedMap D T V) x) ⊆
      graphAdherence T x :=
  iInter_graphAdherence_thickenedMap_subset (𝔅 := {V | IsAbsConvexSymmNhds V})
    hasBasis_isAbsConvexSymmNhds x

/-- Let $X$ be a topological space, $E$ be a topological additive group, $Y \subseteq E$,
$T : X \to \mathcal{P}(Y)$, and $\mathcal{B}$ be a neighborhood basis of $0$ in $E$. Every point
$y \in Y$ belonging to $\overline{T(x) + V}$ in $E$ for all $V \in \mathcal{B}$ belongs to
$\overline{T(x)}$ in $Y$ and hence to $\overline{T}(x)$. -/
lemma iInter_closure_add_subset_graphAdherence {X E : Type*} [TopologicalSpace X]
    [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] {Y : Set E}
    {T : X → Set Y} {𝔅 : Set (Set E)} (h𝔅 : (𝓝 (0 : E)).HasBasis (· ∈ 𝔅) id) (x : X) :
    {y : Y | ∀ V ∈ 𝔅, (y : E) ∈ closure ((((↑) : Y → E) '' T x) + V)} ⊆ graphAdherence T x := by
  refine Subset.trans ?_ (closure_subset_graphAdherence T x)
  intro y hy; rw [mem_closure_iff]; intro OY hOY hyOY
  rcases isOpen_induced_iff.mp hOY with ⟨OE, hOE, hOE_eq⟩
  have hyOE : (y : E) ∈ OE := by change y ∈ Subtype.val ⁻¹' OE; rwa [hOE_eq]
  obtain ⟨W, hW𝔅, h0W, hWsub⟩ := exists_nhds_basis_add_sub_mem h𝔅 hOE hyOE
  have hG_open : IsOpen {z : E | z - (y : E) ∈ interior W} :=
    isOpen_interior.preimage (continuous_id.sub continuous_const)
  rcases mem_closure_iff.mp (hy W hW𝔅) _ hG_open (by simpa using h0W) with ⟨z, hzG, hzAdd⟩
  rcases mem_add.mp hzAdd with ⟨_, ⟨y', hy'T, rfl⟩, w₂, hw₂W, hy'w⟩
  have hy'eq : (y' : E) = (y : E) + (z - (y : E)) - w₂ := by rw [← hy'w]; abel
  have hy'OY : y' ∈ OY := by
    rw [← hOE_eq]; change (y' : E) ∈ OE; rw [hy'eq]
    exact hWsub _ (interior_subset hzG) _ hw₂W
  exact ⟨y', hy'OY, hy'T⟩

/-- When $D \subseteq Y$ is closed, pushing the graph adherence of `dualThickenedMap` forward along
the subtype coercion $D \to Y$ yields the graph adherence of `dualThickenedSubMap`. -/
lemma image_subtypeVal_graphAdherence_dualThickenedMap {X E : Type*} [TopologicalSpace X]
    [TopologicalSpace E] {Y : Set E} [Add E] {D : Set Y} (hD : IsClosed D)
    (T₁ T₂ : X → Set Y) (V : Set E) (x : X) :
    ((↑) : D → Y) '' graphAdherence (dualThickenedMap D T₁ T₂ V) x =
      graphAdherence (dualThickenedSubMap D T₁ T₂ V) x := by
  ext y; constructor
  · rintro ⟨d, hd, rfl⟩
    rw [mem_graphAdherence_iff, mem_closure_iff] at hd ⊢
    intro O hO hxdO
    have hpre : IsOpen ((fun p : X × D ↦ (p.1, (p.2 : Y))) ⁻¹' O) :=
      hO.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    rcases hd _ hpre hxdO with ⟨⟨x', d'⟩, hO', hd'T⟩
    exact ⟨(x', (d' : Y)), hO', d'.2, (mem_dualThickenedMap_iff.mp hd'T).1,
      (mem_dualThickenedMap_iff.mp hd'T).2⟩
  · intro hy
    have hyD : y ∈ D :=
      graphAdherence_subset_of_isClosed hD (dualThickenedSubMap_subset D T₁ T₂ V) x hy
    refine ⟨⟨y, hyD⟩, ?_, rfl⟩
    rw [mem_graphAdherence_iff, mem_closure_iff] at hy ⊢
    intro O' hO' hxdO'
    rcases isOpen_prod_iff.mp hO' x ⟨y, hyD⟩ hxdO' with ⟨U, WD, hU, hWD, hxU, hyWD, hprod⟩
    rcases isOpen_induced_iff.mp hWD with ⟨WY, hWY, hWY_eq⟩
    have hyWY : y ∈ WY := by change (⟨y, hyD⟩ : D) ∈ Subtype.val ⁻¹' WY; rwa [hWY_eq]
    rcases hy (U ×ˢ WY) (hU.prod hWY) ⟨hxU, hyWY⟩ with ⟨⟨x', y'⟩, ⟨hx'U, hy'WY⟩, hy'Sub⟩
    rcases mem_dualThickenedSubMap_iff.mp hy'Sub with ⟨hy'D, hy'Add, hy'T₂⟩
    have hd'WD : (⟨y', hy'D⟩ : D) ∈ WD := by rw [← hWY_eq]; exact hy'WY
    exact ⟨(x', ⟨y', hy'D⟩), hprod ⟨hx'U, hd'WD⟩, hy'Add, hy'T₂⟩

end ThickenedMaps

section WUpperSemicontinuity

variable {X E : Type*} [TopologicalSpace X] [AddGroup E] [TopologicalSpace E] {Y : Set E}

/-- A set-valued map $T : X \to \mathcal{P}(Y)$ into a subset $Y \subseteq E$ of a topological
additive group $E$ is w-upper semicontinuous with respect to $D \subseteq Y$ if there exists a
neighborhood basis $\mathcal{B}$ of $0$ in $E$ consisting of open symmetric neighborhoods of $0$
such that $T^V$ is upper hemicontinuous for every $V \in \mathcal{B}$. -/
def IsWUpperSemicontinuous (D : Set Y) (T : X → Set Y) : Prop :=
  ∃ 𝔅 : Set (Set E), (𝓝 (0 : E)).HasBasis (· ∈ 𝔅) id ∧
    (∀ V ∈ 𝔅, IsOpenSymmNhdsZero V) ∧ ∀ V ∈ 𝔅, UpperHemicontinuous (thickenedMap D T V)

lemma isWUpperSemicontinuous_def (D : Set Y) (T : X → Set Y) :
    IsWUpperSemicontinuous D T ↔
      ∃ 𝔅 : Set (Set E), (𝓝 (0 : E)).HasBasis (· ∈ 𝔅) id ∧
        (∀ V ∈ 𝔅, IsOpenSymmNhdsZero V) ∧ ∀ V ∈ 𝔅, UpperHemicontinuous (thickenedMap D T V) :=
  Iff.rfl

@[simp, grind =] lemma isWUpperSemicontinuous_iff {D : Set Y} {T : X → Set Y} :
    IsWUpperSemicontinuous D T ↔
      ∃ 𝔅 : Set (Set E), (𝓝 (0 : E)).HasBasis (· ∈ 𝔅) id ∧
        (∀ V ∈ 𝔅, IsOpenSymmNhdsZero V) ∧ ∀ V ∈ 𝔅, UpperHemicontinuous (thickenedMap D T V) :=
  Iff.rfl

/-- A set-valued map $T : X \to \mathcal{P}(Y)$ into a subset $Y \subseteq E$ of a topological
additive group $E$ is almost w-upper semicontinuous with respect to $D \subseteq Y$ if there exists
a neighborhood basis $\mathcal{B}$ of $0$ in $E$ consisting of open symmetric neighborhoods of $0$
such that $\overline{T^V}$ is upper hemicontinuous for every $V \in \mathcal{B}$. -/
def IsAlmostWUpperSemicontinuous (D : Set Y) (T : X → Set Y) : Prop :=
  ∃ 𝔅 : Set (Set E), (𝓝 (0 : E)).HasBasis (· ∈ 𝔅) id ∧
    (∀ V ∈ 𝔅, IsOpenSymmNhdsZero V) ∧
    ∀ V ∈ 𝔅, UpperHemicontinuous (graphAdherence (thickenedMap D T V))

lemma isAlmostWUpperSemicontinuous_def (D : Set Y) (T : X → Set Y) :
    IsAlmostWUpperSemicontinuous D T ↔
      ∃ 𝔅 : Set (Set E), (𝓝 (0 : E)).HasBasis (· ∈ 𝔅) id ∧
        (∀ V ∈ 𝔅, IsOpenSymmNhdsZero V) ∧
        ∀ V ∈ 𝔅, UpperHemicontinuous (graphAdherence (thickenedMap D T V)) := Iff.rfl

@[simp, grind =] lemma isAlmostWUpperSemicontinuous_iff {D : Set Y} {T : X → Set Y} :
    IsAlmostWUpperSemicontinuous D T ↔
      ∃ 𝔅 : Set (Set E), (𝓝 (0 : E)).HasBasis (· ∈ 𝔅) id ∧
        (∀ V ∈ 𝔅, IsOpenSymmNhdsZero V) ∧
        ∀ V ∈ 𝔅, UpperHemicontinuous (graphAdherence (thickenedMap D T V)) := Iff.rfl

/-- In a Hausdorff topological additive group $E$, if $D \subseteq Y$ is compact in the subspace
$Y \subseteq E$, then every set-valued map $T : X \to \mathcal{P}(Y)$ is almost w-upper
semicontinuous with respect to $D$. -/
theorem isAlmostWUpperSemicontinuous_of_isCompact [IsTopologicalAddGroup E] [T2Space E]
    {D : Set Y} (hD : IsCompact D) (T : X → Set Y) :
    IsAlmostWUpperSemicontinuous D T :=
  ⟨{V | IsOpenSymmNhdsZero V}, hasBasis_isOpenSymmNhdsZero, fun _ hV ↦ hV,
    fun V _ ↦ upperHemicontinuous_graphAdherence_of_subset_isCompact hD (thickenedMap_subset D T V)⟩

/-- A pair $(T_1, T_2)$ of set-valued maps $X \to \mathcal{P}(Y)$ into a subset $Y \subseteq E$ of
a topological additive group $E$ is dual almost w-upper semicontinuous with respect to
$D \subseteq Y$ if there exists a neighborhood basis $\mathcal{B}$ of $0$ in $E$ consisting of open
symmetric neighborhoods of $0$ such that $\overline{T_{(1, 2)}^V} : X \to \mathcal{P}(D)$ is lower
hemicontinuous for every $V \in \mathcal{B}$. -/
def IsDualAlmostWUpperSemicontinuous (D : Set Y) (T₁ T₂ : X → Set Y) : Prop :=
  ∃ 𝔅 : Set (Set E), (𝓝 (0 : E)).HasBasis (· ∈ 𝔅) id ∧
    (∀ V ∈ 𝔅, IsOpenSymmNhdsZero V) ∧
    ∀ V ∈ 𝔅, LowerHemicontinuous (graphAdherence (dualThickenedMap D T₁ T₂ V))

lemma isDualAlmostWUpperSemicontinuous_def (D : Set Y) (T₁ T₂ : X → Set Y) :
    IsDualAlmostWUpperSemicontinuous D T₁ T₂ ↔
      ∃ 𝔅 : Set (Set E), (𝓝 (0 : E)).HasBasis (· ∈ 𝔅) id ∧
        (∀ V ∈ 𝔅, IsOpenSymmNhdsZero V) ∧
        ∀ V ∈ 𝔅, LowerHemicontinuous (graphAdherence (dualThickenedMap D T₁ T₂ V)) := Iff.rfl

@[simp, grind =] lemma isDualAlmostWUpperSemicontinuous_iff {D : Set Y} {T₁ T₂ : X → Set Y} :
    IsDualAlmostWUpperSemicontinuous D T₁ T₂ ↔
      ∃ 𝔅 : Set (Set E), (𝓝 (0 : E)).HasBasis (· ∈ 𝔅) id ∧
        (∀ V ∈ 𝔅, IsOpenSymmNhdsZero V) ∧
        ∀ V ∈ 𝔅, LowerHemicontinuous (graphAdherence (dualThickenedMap D T₁ T₂ V)) := Iff.rfl

end WUpperSemicontinuity

/-! ### Interval Examples Separating Upper Hemicontinuity from w-Upper Semicontinuity -/

section IntervalExamples

private lemma hasBasis_nhds_zero_Ioo :
    (𝓝 (0 : ℝ)).HasBasis (fun V : Set ℝ ↦ ∃ ε > 0, V = Ioo (-ε) ε) id := by
  refine Metric.nhds_basis_ball.to_hasBasis (fun ε hε ↦ ?_) (fun V ⟨ε, hε, hV⟩ ↦ ?_)
  · refine ⟨Ioo (-ε) ε, ⟨ε, hε, rfl⟩, fun x hx ↦ ?_⟩
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
  · refine ⟨ε, hε, fun x hx ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hx
    rwa [hV]

private lemma isOpenSymmNhdsZero_Ioo {ε : ℝ} (hε : 0 < ε) :
    IsOpenSymmNhdsZero (Ioo (-ε) ε) :=
  ⟨isOpen_Ioo, ⟨by linarith, hε⟩, fun _ hv ↦ ⟨by linarith [hv.2], by linarith [hv.1]⟩⟩

private lemma exists_Ioo_gt_one_dist_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ x' : Ioo (0 : ℝ) 2, 1 < (x' : ℝ) ∧ dist x' (⟨1, by norm_num⟩ : Ioo (0 : ℝ) 2) < δ := by
  let r : ℝ := min (3 / 2) (1 + δ / 2)
  have hr_gt : 1 < r := lt_min (by norm_num) (by linarith)
  refine ⟨⟨r, by linarith, (min_le_left _ _).trans_lt (by norm_num)⟩, hr_gt, ?_⟩
  change |r - 1| < δ
  rw [abs_of_pos (by linarith)]; linarith [min_le_right (3 / 2) (1 + δ / 2)]

/-- Set-valued map $T_1 : (0, 2) \to \mathcal{P}((0, 2))$ sending $x \in (0, 1]$ to $(0, 1)$ and
$x \in (1, 2)$ to $[1, 2)$. -/
@[expose]
noncomputable def exampleTwoOneMap (x : Ioo (0 : ℝ) 2) : Set (Ioo (0 : ℝ) 2) :=
  if (x : ℝ) ≤ 1 then Subtype.val ⁻¹' Ioo (0 : ℝ) 1 else Subtype.val ⁻¹' Ico (1 : ℝ) 2

lemma exampleTwoOneMap_def (x : Ioo (0 : ℝ) 2) :
    exampleTwoOneMap x =
      if (x : ℝ) ≤ 1 then Subtype.val ⁻¹' Ioo (0 : ℝ) 1 else Subtype.val ⁻¹' Ico (1 : ℝ) 2 := rfl

@[simp, grind =] lemma mem_exampleTwoOneMap_iff {x y : Ioo (0 : ℝ) 2} :
    y ∈ exampleTwoOneMap x ↔
      if (x : ℝ) ≤ 1 then (y : ℝ) ∈ Ioo (0 : ℝ) 1 else (y : ℝ) ∈ Ico (1 : ℝ) 2 := by
  by_cases hx : (x : ℝ) ≤ 1 <;> simp [exampleTwoOneMap, hx]

/-- The interval correspondence `exampleTwoOneMap` on $(0, 2)$ is not upper hemicontinuous. -/
theorem not_upperHemicontinuous_exampleTwoOneMap : ¬ UpperHemicontinuous exampleTwoOneMap := by
  intro h
  let x₀ : Ioo (0 : ℝ) 2 := ⟨1, by norm_num⟩
  let V : Set (Ioo (0 : ℝ) 2) := Subtype.val ⁻¹' Ioo (0 : ℝ) 1
  have hx₀V : exampleTwoOneMap x₀ ⊆ V := fun _ hy ↦ by simpa [x₀, V] using hy
  rcases Metric.eventually_nhds_iff.mp
      (h.forall_isOpen x₀ V (isOpen_Ioo.preimage continuous_subtype_val) hx₀V) with ⟨δ, hδ, hball⟩
  obtain ⟨x', hr_gt, hdist⟩ := exists_Ioo_gt_one_dist_lt hδ
  have hx₀_mem : x₀ ∈ exampleTwoOneMap x' := by
    rw [mem_exampleTwoOneMap_iff, ite_eq_right (not_le.mpr hr_gt)]; exact ⟨le_rfl, by norm_num⟩
  exact lt_irrefl (1 : ℝ) (hball hdist hx₀_mem).2

/-- Intersecting `exampleTwoOneMap` pointwise with $\{1\}$ on $(0, 2)$ yields a correspondence that
is still not upper hemicontinuous. -/
theorem not_upperHemicontinuous_exampleTwoOneMap_inter_singleton :
    ¬ UpperHemicontinuous
      (fun x ↦ exampleTwoOneMap x ∩ {(⟨1, by norm_num⟩ : Ioo (0 : ℝ) 2)}) := by
  intro h
  let x₀ : Ioo (0 : ℝ) 2 := ⟨1, by norm_num⟩
  have hx₀_empty : exampleTwoOneMap x₀ ∩ {x₀} ⊆ ∅ := by
    rintro y ⟨hy, hy1⟩; rw [mem_singleton_iff] at hy1; subst hy1; simp [x₀] at hy
  rcases Metric.eventually_nhds_iff.mp (h.forall_isOpen x₀ ∅ isOpen_empty hx₀_empty) with
    ⟨δ, hδ, hball⟩
  obtain ⟨x', hr_gt, hdist⟩ := exists_Ioo_gt_one_dist_lt hδ
  have hx₀_mem : x₀ ∈ exampleTwoOneMap x' ∩ {x₀} := by
    refine ⟨?_, rfl⟩
    rw [mem_exampleTwoOneMap_iff, ite_eq_right (not_le.mpr hr_gt)]; exact ⟨le_rfl, by norm_num⟩
  exact hball hdist hx₀_mem

/-- For every $\varepsilon > 0$ and $x \in (0, 2)$, the thickened correspondence of
`exampleTwoOneMap` with respect to $\{1\}$ and $(-\varepsilon, \varepsilon)$ equals $\{1\}$. -/
lemma thickenedMap_exampleTwoOneMap_Ioo {ε : ℝ} (hε : 0 < ε) (x : Ioo (0 : ℝ) 2) :
    thickenedMap {(⟨1, by norm_num⟩ : Ioo (0 : ℝ) 2)} exampleTwoOneMap (Ioo (-ε) ε) x =
      {(⟨1, by norm_num⟩ : Ioo (0 : ℝ) 2)} := by
  let onePt : Ioo (0 : ℝ) 2 := ⟨1, by norm_num⟩
  refine Subset.antisymm (thickenedMap_subset _ _ _ _) (singleton_subset_iff.mpr ⟨rfl, ?_⟩)
  by_cases hx : (x : ℝ) ≤ 1
  · let t : ℝ := max (1 / 2) (1 - ε / 2)
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have ht1 : t < 1 := max_lt (by norm_num) (by linarith)
    let y : Ioo (0 : ℝ) 2 := ⟨t, ht0, by linarith⟩
    have hy : y ∈ exampleTwoOneMap x := by
      rw [mem_exampleTwoOneMap_iff, ite_eq_left hx]; exact ⟨ht0, ht1⟩
    exact mem_add.mpr ⟨t, ⟨y, hy, rfl⟩, 1 - t,
      ⟨by linarith, by linarith [le_max_right (1 / 2) (1 - ε / 2)]⟩, by ring⟩
  · have hone : onePt ∈ exampleTwoOneMap x := by
      rw [mem_exampleTwoOneMap_iff, ite_eq_right hx]; exact ⟨le_rfl, by norm_num⟩
    exact mem_add.mpr ⟨1, ⟨onePt, hone, rfl⟩, 0, ⟨by linarith, hε⟩, add_zero 1⟩

/-- For every $\varepsilon > 0$ and $x \in (0, 2)$, the graph adherence of the thickened
correspondence of `exampleTwoOneMap` with respect to $\{1\}$ and $(-\varepsilon, \varepsilon)$
equals $\{1\}$. -/
lemma graphAdherence_thickenedMap_exampleTwoOneMap_Ioo {ε : ℝ} (hε : 0 < ε) (x : Ioo (0 : ℝ) 2) :
    graphAdherence
        (thickenedMap {(⟨1, by norm_num⟩ : Ioo (0 : ℝ) 2)} exampleTwoOneMap (Ioo (-ε) ε))
        x = {(⟨1, by norm_num⟩ : Ioo (0 : ℝ) 2)} := by
  rw [funext (thickenedMap_exampleTwoOneMap_Ioo hε)]
  exact graphAdherence_const_of_isClosed isClosed_singleton x

/-- The correspondence `exampleTwoOneMap` on $(0, 2)$ is w-upper semicontinuous with respect to
$\{1\}$. -/
theorem isWUpperSemicontinuous_exampleTwoOneMap :
    IsWUpperSemicontinuous {(⟨1, by norm_num⟩ : Ioo (0 : ℝ) 2)} exampleTwoOneMap := by
  refine ⟨{V : Set ℝ | ∃ ε > 0, V = Ioo (-ε) ε}, hasBasis_nhds_zero_Ioo,
    fun _ ⟨_, hε, hV⟩ ↦ hV ▸ isOpenSymmNhdsZero_Ioo hε, fun _ ⟨_, hε, hV⟩ ↦ ?_⟩
  rw [hV, funext (thickenedMap_exampleTwoOneMap_Ioo hε)]; exact Semicontinuous.const

/-- The correspondence `exampleTwoOneMap` on $(0, 2)$ is almost w-upper semicontinuous with respect
to $\{1\}$. -/
theorem isAlmostWUpperSemicontinuous_exampleTwoOneMap :
    IsAlmostWUpperSemicontinuous {(⟨1, by norm_num⟩ : Ioo (0 : ℝ) 2)} exampleTwoOneMap := by
  refine ⟨{V : Set ℝ | ∃ ε > 0, V = Ioo (-ε) ε}, hasBasis_nhds_zero_Ioo,
    fun _ ⟨_, hε, hV⟩ ↦ hV ▸ isOpenSymmNhdsZero_Ioo hε, fun _ ⟨_, hε, hV⟩ ↦ ?_⟩
  rw [hV, funext (graphAdherence_thickenedMap_exampleTwoOneMap_Ioo hε)]
  exact Semicontinuous.const

/-- Set-valued map $T_1 : (0, 2) \to \mathcal{P}([1, 4])$ sending $x \in (0, 1)$ to $[2 - x, 2]$,
$1$ to $\{4\}$, and $x \in (1, 2)$ to $[1, 2]$. -/
@[expose]
noncomputable def exampleTwoTwoMapOne (x : Ioo (0 : ℝ) 2) : Set (Icc (1 : ℝ) 4) :=
  if (x : ℝ) < 1 then Subtype.val ⁻¹' Icc (2 - (x : ℝ)) 2
  else if (x : ℝ) = 1 then Subtype.val ⁻¹' {(4 : ℝ)} else Subtype.val ⁻¹' Icc (1 : ℝ) 2

lemma exampleTwoTwoMapOne_def (x : Ioo (0 : ℝ) 2) :
    exampleTwoTwoMapOne x =
      if (x : ℝ) < 1 then Subtype.val ⁻¹' Icc (2 - (x : ℝ)) 2
      else if (x : ℝ) = 1 then Subtype.val ⁻¹' {(4 : ℝ)}
      else Subtype.val ⁻¹' Icc (1 : ℝ) 2 := rfl

@[simp, grind =] lemma mem_exampleTwoTwoMapOne_iff {x : Ioo (0 : ℝ) 2} {y : Icc (1 : ℝ) 4} :
    y ∈ exampleTwoTwoMapOne x ↔
      if (x : ℝ) < 1 then (y : ℝ) ∈ Icc (2 - (x : ℝ)) 2
      else if (x : ℝ) = 1 then (y : ℝ) = 4 else (y : ℝ) ∈ Icc (1 : ℝ) 2 := by
  by_cases hx1 : (x : ℝ) < 1
  · simp [exampleTwoTwoMapOne, hx1]
  · by_cases hx2 : (x : ℝ) = 1 <;> simp [exampleTwoTwoMapOne, hx1, hx2]

/-- Set-valued map $T_2 : (0, 2) \to \mathcal{P}([1, 4])$ sending $x \in (0, 1]$ to $[2, 3]$ and
$x \in (1, 2)$ to $\{2\}$. -/
@[expose]
noncomputable def exampleTwoTwoMapTwo (x : Ioo (0 : ℝ) 2) : Set (Icc (1 : ℝ) 4) :=
  if (x : ℝ) ≤ 1 then Subtype.val ⁻¹' Icc (2 : ℝ) 3 else Subtype.val ⁻¹' {(2 : ℝ)}

lemma exampleTwoTwoMapTwo_def (x : Ioo (0 : ℝ) 2) :
    exampleTwoTwoMapTwo x =
      if (x : ℝ) ≤ 1 then Subtype.val ⁻¹' Icc (2 : ℝ) 3 else Subtype.val ⁻¹' {(2 : ℝ)} := rfl

@[simp, grind =] lemma mem_exampleTwoTwoMapTwo_iff {x : Ioo (0 : ℝ) 2} {y : Icc (1 : ℝ) 4} :
    y ∈ exampleTwoTwoMapTwo x ↔
      if (x : ℝ) ≤ 1 then (y : ℝ) ∈ Icc (2 : ℝ) 3 else (y : ℝ) = 2 := by
  by_cases hx : (x : ℝ) ≤ 1 <;> simp [exampleTwoTwoMapTwo, hx]

/-- The interval correspondence `exampleTwoTwoMapOne` on $(0, 2)$ into $[1, 4]$ is not upper
hemicontinuous. -/
theorem not_upperHemicontinuous_exampleTwoTwoMapOne :
    ¬ UpperHemicontinuous exampleTwoTwoMapOne := by
  intro h
  let x₀ : Ioo (0 : ℝ) 2 := ⟨1, by norm_num⟩
  let V : Set (Icc (1 : ℝ) 4) := Subtype.val ⁻¹' Ioo (3 : ℝ) 5
  have hx₀V : exampleTwoTwoMapOne x₀ ⊆ V := by
    intro y hy; have hy4 : (y : ℝ) = 4 := by simpa [x₀] using hy
    change (y : ℝ) ∈ Ioo (3 : ℝ) 5; rw [hy4]; norm_num
  rcases Metric.eventually_nhds_iff.mp
      (h.forall_isOpen x₀ V (isOpen_Ioo.preimage continuous_subtype_val) hx₀V) with ⟨δ, hδ, hball⟩
  obtain ⟨x', hr_gt, hdist⟩ := exists_Ioo_gt_one_dist_lt hδ
  let twoPt : Icc (1 : ℝ) 4 := ⟨2, by norm_num⟩
  have htwo_mem : twoPt ∈ exampleTwoTwoMapOne x' := by
    rw [mem_exampleTwoTwoMapOne_iff, ite_eq_right (not_lt.mpr hr_gt.le),
      ite_eq_right (ne_of_gt hr_gt)]; norm_num
  linarith [(hball hdist htwo_mem).1]

private lemma dualThickenedMap_exampleTwoTwo_subset_singleton (ε : ℝ) (x : Ioo (0 : ℝ) 2) :
    dualThickenedMap (Subtype.val ⁻¹' Icc (1 : ℝ) 2)
      exampleTwoTwoMapOne exampleTwoTwoMapTwo (Ioo (-ε) ε) x ⊆
        {⟨⟨2, by norm_num⟩, by norm_num⟩} := by
  intro d hd
  rcases mem_dualThickenedMap_iff.mp hd with ⟨_, hdT₂⟩
  have hd_le : ((d : Icc (1 : ℝ) 4) : ℝ) ≤ 2 := d.2.2
  have hd_ge : 2 ≤ ((d : Icc (1 : ℝ) 4) : ℝ) := by
    rw [mem_exampleTwoTwoMapTwo_iff] at hdT₂; split_ifs at hdT₂
    · exact hdT₂.1
    · linarith
  ext1; ext1; linarith

private lemma mem_dualThickenedMap_exampleTwoTwo_of_ne_one {ε : ℝ} (hε : 0 < ε)
    {x : Ioo (0 : ℝ) 2} (hx : (x : ℝ) ≠ 1) :
    (⟨⟨2, by norm_num⟩, by norm_num⟩ : ↥(Subtype.val ⁻¹' Icc (1 : ℝ) 2 : Set (Icc (1 : ℝ) 4))) ∈
      dualThickenedMap (Subtype.val ⁻¹' Icc (1 : ℝ) 2)
        exampleTwoTwoMapOne exampleTwoTwoMapTwo (Ioo (-ε) ε) x := by
  let twoY : Icc (1 : ℝ) 4 := ⟨2, by norm_num⟩
  have htwo2 : twoY ∈ exampleTwoTwoMapTwo x := by
    rw [mem_exampleTwoTwoMapTwo_iff]; split_ifs <;> norm_num
  refine mem_dualThickenedMap_iff.mpr ⟨?_, htwo2⟩
  have htwo1 : twoY ∈ exampleTwoTwoMapOne x := by
    rw [mem_exampleTwoTwoMapOne_iff]; by_cases hxlt : (x : ℝ) < 1
    · rw [ite_eq_left hxlt]; exact ⟨by linarith [x.2.1], le_rfl⟩
    · rw [ite_eq_right hxlt, ite_eq_right hx]; norm_num
  exact mem_add.mpr ⟨2, ⟨twoY, htwo1, rfl⟩, 0, ⟨by linarith, hε⟩, add_zero 2⟩

/-- For $\varepsilon \in (0, 2]$, the dual thickened map of
`exampleTwoTwoMapOne` and `exampleTwoTwoMapTwo` with respect to $[1, 2]$ and
$(-\varepsilon, \varepsilon)$ equals $\emptyset$ at $x = 1$ and $\{2\}$ at $x \ne 1$. -/
lemma dualThickenedMap_exampleTwoTwo_Ioo_le_two {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 2)
    (x : Ioo (0 : ℝ) 2) :
    dualThickenedMap (Subtype.val ⁻¹' Icc (1 : ℝ) 2)
      exampleTwoTwoMapOne exampleTwoTwoMapTwo (Ioo (-ε) ε) x =
        if (x : ℝ) = 1 then ∅ else {⟨⟨2, by norm_num⟩, by norm_num⟩} := by
  split_ifs with hx
  · refine eq_empty_iff_forall_notMem.mpr fun d hd ↦ ?_
    have hd2 : d = ⟨⟨2, by norm_num⟩, by norm_num⟩ :=
      dualThickenedMap_exampleTwoTwo_subset_singleton ε x hd
    subst hd2
    rcases mem_add.mp (mem_dualThickenedMap_iff.mp hd).1 with ⟨_, ⟨y, hy1, rfl⟩, v, hv, hyv⟩
    have hy4 : (y : ℝ) = 4 := by
      rwa [mem_exampleTwoTwoMapOne_iff, ite_eq_right (by linarith), ite_eq_left hx] at hy1
    change (y : ℝ) + v = 2 at hyv; linarith [hv.1]
  · exact Subset.antisymm (dualThickenedMap_exampleTwoTwo_subset_singleton ε x)
      (singleton_subset_iff.mpr (mem_dualThickenedMap_exampleTwoTwo_of_ne_one hε0 hx))

/-- For $\varepsilon > 2$, the dual thickened map of `exampleTwoTwoMapOne` and
`exampleTwoTwoMapTwo` with respect to $[1, 2]$ and $(-\varepsilon, \varepsilon)$ equals $\{2\}$
at every $x \in (0, 2)$. -/
lemma dualThickenedMap_exampleTwoTwo_Ioo_gt_two {ε : ℝ} (hε : 2 < ε) (x : Ioo (0 : ℝ) 2) :
    dualThickenedMap (Subtype.val ⁻¹' Icc (1 : ℝ) 2)
      exampleTwoTwoMapOne exampleTwoTwoMapTwo (Ioo (-ε) ε) x =
        {⟨⟨2, by norm_num⟩, by norm_num⟩} := by
  refine Subset.antisymm (dualThickenedMap_exampleTwoTwo_subset_singleton ε x)
    (singleton_subset_iff.mpr ?_)
  by_cases hx : (x : ℝ) = 1
  · let fourY : Icc (1 : ℝ) 4 := ⟨4, by norm_num⟩
    have hfour : fourY ∈ exampleTwoTwoMapOne x := by
      rw [mem_exampleTwoTwoMapOne_iff, ite_eq_right (by linarith), ite_eq_left hx]
    refine mem_dualThickenedMap_iff.mpr
      ⟨mem_add.mpr ⟨4, ⟨fourY, hfour, rfl⟩, -2, ⟨by linarith, by linarith⟩, by norm_num⟩, ?_⟩
    rw [mem_exampleTwoTwoMapTwo_iff, ite_eq_left hx.le]; norm_num
  · exact mem_dualThickenedMap_exampleTwoTwo_of_ne_one (by linarith) hx

/-- For every $\varepsilon > 0$ and $x \in (0, 2)$, the graph adherence of the dual thickened map
of `exampleTwoTwoMapOne` and `exampleTwoTwoMapTwo` with respect to $[1, 2]$ and
$(-\varepsilon, \varepsilon)$ equals $\{2\}$. -/
lemma graphAdherence_dualThickenedMap_exampleTwoTwo_Ioo {ε : ℝ} (hε : 0 < ε) (x : Ioo (0 : ℝ) 2) :
    graphAdherence
      (dualThickenedMap (Subtype.val ⁻¹' Icc (1 : ℝ) 2)
        exampleTwoTwoMapOne exampleTwoTwoMapTwo (Ioo (-ε) ε)) x =
        {⟨⟨2, by norm_num⟩, by norm_num⟩} := by
  let twoD : ↥(Subtype.val ⁻¹' Icc (1 : ℝ) 2 : Set (Icc (1 : ℝ) 4)) :=
    ⟨⟨2, by norm_num⟩, by norm_num⟩
  refine Subset.antisymm
    (graphAdherence_subset_of_isClosed isClosed_singleton
      (dualThickenedMap_exampleTwoTwo_subset_singleton ε) x) (singleton_subset_iff.mpr ?_)
  rw [mem_graphAdherence_iff, mem_closure_iff]
  intro O hO hxO
  have hpre : IsOpen ((fun z : Ioo (0 : ℝ) 2 ↦ (z, twoD)) ⁻¹' O) :=
    hO.preimage (continuous_id.prodMk continuous_const)
  rcases Metric.mem_nhds_iff.mp (hpre.mem_nhds hxO) with ⟨δ, hδ, hball⟩
  by_cases hx : (x : ℝ) = 1
  · let r : ℝ := max (1 / 2) (1 - δ / 2)
    have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hr1 : r < 1 := max_lt (by norm_num) (by linarith)
    let x' : Ioo (0 : ℝ) 2 := ⟨r, hr0, by linarith⟩
    have hdist : dist x' x < δ := by
      change |r - (x : ℝ)| < δ; rw [hx, abs_of_neg (by linarith)]
      linarith [le_max_right (1 / 2) (1 - δ / 2)]
    exact ⟨(x', twoD), hball hdist, mem_dualThickenedMap_exampleTwoTwo_of_ne_one hε (ne_of_lt hr1)⟩
  · exact ⟨(x, twoD), hxO, mem_dualThickenedMap_exampleTwoTwo_of_ne_one hε hx⟩

/-- For every $\varepsilon > 0$, the graph adherence of the dual thickened map of
`exampleTwoTwoMapOne` and `exampleTwoTwoMapTwo` with respect to $[1, 2]$ and
$(-\varepsilon, \varepsilon)$ is upper hemicontinuous with nonempty values. -/
theorem upperHemicontinuous_graphAdherence_dualThickenedMap_exampleTwoTwo {ε : ℝ} (hε : 0 < ε) :
    UpperHemicontinuous
      (graphAdherence
        (dualThickenedMap (Subtype.val ⁻¹' Icc (1 : ℝ) 2)
          exampleTwoTwoMapOne exampleTwoTwoMapTwo (Ioo (-ε) ε))) ∧
      ∀ x : Ioo (0 : ℝ) 2,
        (graphAdherence
          (dualThickenedMap (Subtype.val ⁻¹' Icc (1 : ℝ) 2)
            exampleTwoTwoMapOne exampleTwoTwoMapTwo (Ioo (-ε) ε)) x).Nonempty := by
  rw [funext (graphAdherence_dualThickenedMap_exampleTwoTwo_Ioo hε)]
  exact ⟨Semicontinuous.const, fun _ ↦ singleton_nonempty _⟩

/-- The pair `(exampleTwoTwoMapOne, exampleTwoTwoMapTwo)` is dual almost w-upper semicontinuous with
respect to $[1, 2] \subseteq [1, 4]$. -/
theorem isDualAlmostWUpperSemicontinuous_exampleTwoTwo :
    IsDualAlmostWUpperSemicontinuous (Subtype.val ⁻¹' Icc (1 : ℝ) 2)
      exampleTwoTwoMapOne exampleTwoTwoMapTwo := by
  refine ⟨{V : Set ℝ | ∃ ε > 0, V = Ioo (-ε) ε}, hasBasis_nhds_zero_Ioo,
    fun _ ⟨_, hε, hV⟩ ↦ hV ▸ isOpenSymmNhdsZero_Ioo hε, fun _ ⟨_, hε, hV⟩ ↦ ?_⟩
  rw [hV, funext (graphAdherence_dualThickenedMap_exampleTwoTwo_Ioo hε)]
  exact LowerHemicontinuous.const

end IntervalExamples

end Papers.arxiv_1304_1033

end
