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

public import Papers.arxiv_1304_1033.Preliminaries

import PaperLib.Topology.FixedPoint.FanGlicksberg

/-!
# Fixed-Point Theorems for Almost w-Upper Semicontinuous Set-Valued Maps

This module establishes product and single-space fixed-point theorems for set-valued correspondences
whose neighborhood thickenings have nonempty convex graph adherences in locally convex real
topological vector spaces, along with counterexamples and repaired statements for the single-space
specializations and a concrete non-upper-hemicontinuous interval witness.

First, we prove a product fixed-point theorem (`exists_fixedPt_pi_of_upperHemicontinuous`) for
families of correspondences $G_i : \prod_{j \in I} X_j \to \mathcal{P}(X_i)$ that satisfy
`UpperHemicontinuousOn` on $D = \prod_{i \in I} D_i$ with nonempty closed convex values in compact
convex subsets $D_i \subseteq X_i \subseteq E_i$ of arbitrary (not necessarily Hausdorff) locally
convex real topological vector spaces $E_i$. Combining this product engine with finite intersections
of open absolutely convex symmetric neighborhoods of $0$ and the intersection inclusion
$\bigcap_V \overline{S_i^V}(x) \subseteq \overline{S_i}(x)$ yields the main product fixed-point
theorem (`exists_fixedPt_pi_of_almostWUpperSemicontinuous`). Finally, we analyze the $|I| = 1$
corollaries, exhibit a compact real-interval counterexample showing that nonemptiness of
$\overline{S^V}(x)$ cannot be weakened to $S(x) \ne \emptyset$ or omitted, prove the repaired
single-space corollaries, and verify them on the discontinuous correspondence `exampleTwoOneMap`.

## Main declarations

- `exists_fixedPt_pi_of_upperHemicontinuous`,
  `exists_fixedPt_pi_of_forall_upperHemicontinuous`: product fixed-point theorems for upper
  hemicontinuous correspondences with closed convex values in compact convex subsets of locally
  convex real topological vector spaces (without assuming `T2Space`).
- `exists_mem_graphAdherence_pi_of_almostWUpperSemicontinuous`,
  `exists_fixedPt_pi_of_almostWUpperSemicontinuous`: product fixed-point theorems for families of
  correspondences whose thickened graph adherences $\overline{S_i^{V_i}}(x)$ are nonempty and convex
  on $\prod_{i \in I} D_i$.
- `corollaryCounterexampleX`, `corollaryCounterexampleD`, `corollaryCounterexampleMap`,
  `graphAdherence_thickenedMap_corollaryCounterexample_empty`,
  `not_exists_fixedPt_corollaryCounterexample`: compact real-interval counterexample to the literal
  single-space specializations when nonemptiness of $\overline{S^V}(x)$ is omitted.
- `exists_fixedPt_of_almostWUpperSemicontinuous`,
  `exists_mem_graphAdherence_of_almostWUpperSemicontinuous`: repaired single-space fixed-point
  corollaries.
- `graphAdherence_thickenedMap_exampleTwoOneMap_singleton`,
  `mem_graphAdherence_exampleTwoOneMap_one`: concrete application of
  `exists_mem_graphAdherence_of_almostWUpperSemicontinuous` to the non-upper-hemicontinuous interval
  correspondence `exampleTwoOneMap`.

## Source correspondence

- Paper: Carlos Hervés-Beloso and Monica Patriche, "A Fixed Point Theorem and Equilibria of
  Abstract Economies with w-Upper Semicontinuous Set-Valued Maps", `arXiv:1304.1033v1`, Section 3
  ("A New Fixed Point Theorem", lines 293–390 of `main.tex`).
- Product upper-hemicontinuous fixed-point step (lines 325–331):
  `exists_fixedPt_pi_of_upperHemicontinuous`,
  `exists_fixedPt_pi_of_forall_upperHemicontinuous`.
- Theorem 3.1 (lines 298–358):
  `exists_mem_graphAdherence_pi_of_almostWUpperSemicontinuous`,
  `exists_fixedPt_pi_of_almostWUpperSemicontinuous`.
- Corollaries 3.1 and 3.2 — statement discrepancy counterexample and repaired theorems
  (lines 360–390): `corollaryCounterexampleX`, `corollaryCounterexampleD`,
  `corollaryCounterexampleMap`, `graphAdherence_thickenedMap_corollaryCounterexample_empty`,
  `not_exists_fixedPt_corollaryCounterexample`, `exists_fixedPt_of_almostWUpperSemicontinuous`,
  `exists_mem_graphAdherence_of_almostWUpperSemicontinuous`,
  `graphAdherence_thickenedMap_exampleTwoOneMap_singleton`,
  `mem_graphAdherence_exampleTwoOneMap_one`.
-/

public section

namespace Papers.arxiv_1304_1033

open Set Filter Topology
open scoped Pointwise

/-! ### Product Fixed-Point Theorem for Upper Hemicontinuous Correspondences -/

section ProductUpperHemicontinuousFixedPoint

private lemma isClosed_subspace_graph_of_upperHemicontinuousOn_regular
    {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] [RegularSpace β]
    {K : Set α} {G : α → Set β} (hG_uhc : UpperHemicontinuousOn G K)
    (hG_closed : ∀ x ∈ K, IsClosed (G x)) :
    IsClosed {q : K × β | q.2 ∈ G q.1.1} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  rintro ⟨⟨x, hxK⟩, y⟩ hnot
  rw [mem_compl_iff, mem_ofPred_eq] at hnot
  obtain ⟨C, hC_nhds, hC_closed, hC_sub⟩ :=
    exists_mem_nhds_isClosed_subset ((hG_closed x hxK).isOpen_compl.mem_nhds hnot)
  rcases mem_nhds_iff.mp hC_nhds with ⟨W, hWC, hWo, hyW⟩
  have hGx_sub : G x ⊆ Cᶜ := fun z hz hzC ↦ hC_sub hzC hz
  rcases (upperHemicontinuousOn_iff_exists_open.mp hG_uhc) x hxK Cᶜ hC_closed.isOpen_compl hGx_sub
    with ⟨V, hVo, hxV, hsub⟩
  refine ⟨(Subtype.val ⁻¹' V) ×ˢ W, ?_, (hVo.preimage continuous_subtype_val).prod hWo, ⟨hxV, hyW⟩⟩
  rintro ⟨⟨x', hx'K⟩, y'⟩ ⟨hx'V, hy'W⟩ hy'G
  exact hsub x' hx'K hx'V hy'G (hWC hy'W)

/-- Product fixed-point theorem for upper hemicontinuous correspondences in locally convex spaces
(without requiring `T2Space`): let $(E_i)_{i \in I}$ be a family of locally convex real topological
vector spaces, let $X_i \subseteq E_i$ and $D_i \subseteq X_i$ be subsets such that each $D_i$ is
nonempty and compact and its image in $E_i$ is convex, and let
$G_i : \prod_{j \in I} X_j \to \mathcal{P}(X_i)$ be correspondences satisfying
`UpperHemicontinuousOn` on $D = \prod_{i \in I} D_i$ such that for every $x \in D$ and $i \in I$,
$G_i(x)$ is nonempty, closed in $X_i$, contained in $D_i$, and has convex image in $E_i$. Then there
exists $x^* \in D$ such that $x^*_i \in G_i(x^*)$ for every $i \in I$. -/
theorem exists_fixedPt_pi_of_upperHemicontinuous {I : Type*} {E : I → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, IsTopologicalAddGroup (E i)] [∀ i, ContinuousSMul ℝ (E i)]
    [∀ i, LocallyConvexSpace ℝ (E i)] {X : ∀ i, Set (E i)} {D : ∀ i, Set (X i)}
    {G : ∀ i, (∀ j, X j) → Set (X i)} (hD_ne : ∀ i, (D i).Nonempty)
    (hD_cpt : ∀ i, IsCompact (D i)) (hD_conv : ∀ i, Convex ℝ (((↑) : X i → E i) '' D i))
    (hG_uhc : ∀ i, UpperHemicontinuousOn (G i) (Set.pi univ D))
    (hG_closed : ∀ i, ∀ x ∈ Set.pi univ D, IsClosed (G i x))
    (hG_sub : ∀ i, ∀ x ∈ Set.pi univ D, G i x ⊆ D i)
    (hG_ne : ∀ i, ∀ x ∈ Set.pi univ D, (G i x).Nonempty)
    (hG_conv : ∀ i, ∀ x ∈ Set.pi univ D, Convex ℝ (((↑) : X i → E i) '' G i x)) :
    ∃ xStar ∈ Set.pi univ D, ∀ i, xStar i ∈ G i xStar := by
  let KD : Set (∀ i, X i) := Set.pi univ D
  let K : Set (∀ i, E i) := Set.pi univ fun i ↦ ((↑) : X i → E i) '' D i
  have hK_ne : K.Nonempty :=
    ⟨fun i ↦ ((hD_ne i).some : E i), fun i _ ↦ ⟨(hD_ne i).some, (hD_ne i).some_mem, rfl⟩⟩
  have hK_cpt : IsCompact K := isCompact_univ_pi fun i ↦ (hD_cpt i).image continuous_subtype_val
  have hK_conv : Convex ℝ K := convex_pi fun i _ ↦ hD_conv i
  have huX : ∀ (u : K) (i : I), u.1 i ∈ X i := fun u i ↦ by
    rcases u.2 i trivial with ⟨d, _, hd⟩
    exact hd ▸ d.2
  have huD : ∀ (u : K) (i : I), (⟨u.1 i, huX u i⟩ : X i) ∈ D i := fun u i ↦ by
    rcases u.2 i trivial with ⟨d, hdD, hd⟩
    have hdeq : (⟨u.1 i, huX u i⟩ : X i) = d := Subtype.ext hd.symm
    rwa [hdeq]
  let fromKVal : K → ∀ i, X i := fun u i ↦ ⟨u.1 i, huX u i⟩
  have hfromKVal_cont : Continuous fromKVal :=
    continuous_pi fun i ↦ ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
  let fromK : K → KD := fun u ↦ ⟨fromKVal u, fun i _ ↦ huD u i⟩
  have hfromK_cont : Continuous fromK := hfromKVal_cont.subtype_mk _
  let Φ : (∀ i, E i) → Set (∀ i, E i) := fun u ↦
    {v : ∀ i, E i | ∃ x : KD, (∀ i, (x.1 i : E i) = u i) ∧
      ∀ i, v i ∈ ((↑) : X i → E i) '' G i x.1}
  have hΦ_on_K : ∀ u : K, Φ u.1 = Set.pi univ fun i ↦ ((↑) : X i → E i) '' G i (fromK u).1 := by
    intro u
    ext v
    refine ⟨?_, fun hv ↦ ⟨fromK u, fun _ ↦ rfl, fun i ↦ hv i trivial⟩⟩
    rintro ⟨x, hx_eq, hv⟩
    have hx_from : x.1 = (fromK u).1 := funext fun i ↦ Subtype.ext (hx_eq i)
    rw [hx_from] at hv
    exact fun i _ ↦ hv i
  have hΦ_ne : ∀ u ∈ K, (Φ u).Nonempty := fun u hu ↦ by
    rw [hΦ_on_K ⟨u, hu⟩]
    exact ⟨fun i ↦ ((hG_ne i (fromK ⟨u, hu⟩).1 (fromK ⟨u, hu⟩).2).some : E i), fun i _ ↦
      ⟨_, (hG_ne i (fromK ⟨u, hu⟩).1 (fromK ⟨u, hu⟩).2).some_mem, rfl⟩⟩
  have hΦ_conv : ∀ u ∈ K, Convex ℝ (Φ u) := fun u hu ↦ by
    rw [hΦ_on_K ⟨u, hu⟩]
    exact convex_pi fun i _ ↦ hG_conv i (fromK ⟨u, hu⟩).1 (fromK ⟨u, hu⟩).2
  have hΦ_sub : ∀ u ∈ K, Φ u ⊆ K := fun u hu v hv i _ ↦ by
    rw [hΦ_on_K ⟨u, hu⟩] at hv
    exact image_mono (hG_sub i (fromK ⟨u, hu⟩).1 (fromK ⟨u, hu⟩).2) (hv i trivial)
  have hΦ_closed : HasClosedGraphOn K Φ := by
    rw [hasClosedGraphOn_iff]
    have hgraph_eq : correspondenceSubspaceGraph K Φ =
        ⋂ i : I, (fun p : K × K ↦ (fromK p.1, (fromK p.2).1 i)) ⁻¹'
          {q : KD × X i | q.2 ∈ G i q.1.1} := by
      ext p
      rw [mem_correspondenceSubspaceGraph_iff, hΦ_on_K p.1, mem_iInter]
      refine ⟨fun hp i ↦ ?_, fun hp i _ ↦ ⟨(fromK p.2).1 i, hp i, rfl⟩⟩
      rcases hp i trivial with ⟨y, hyG, hy_eq⟩
      have hy_from : y = (fromK p.2).1 i := Subtype.ext hy_eq
      change (fromK p.2).1 i ∈ G i (fromK p.1).1
      rwa [← hy_from]
    rw [hgraph_eq]
    refine isClosed_iInter fun i ↦
      (isClosed_subspace_graph_of_upperHemicontinuousOn_regular
        (hG_uhc i) (hG_closed i)).preimage ?_
    exact (hfromK_cont.comp continuous_fst).prodMk
      (((continuous_apply i).comp continuous_subtype_val).comp (hfromK_cont.comp continuous_snd))
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_cpt
  let idx := {U : Set (∀ i, E i) // U ∈ 𝓝 (0 : ∀ i, E i)}
  let F : idx → Set (K × K) := fun U ↦
    correspondenceSubspaceGraph K Φ ∩
      {p : K × K | (p.2 : ∀ i, E i) - (p.1 : ∀ i, E i) ∈ closure U.1}
  have hF_closed : ∀ U : idx, IsClosed (F U) := fun U ↦
    hΦ_closed.isClosed_correspondenceSubspaceGraph.inter (isClosed_closure.preimage
      ((continuous_subtype_val.comp continuous_snd).sub
        (continuous_subtype_val.comp continuous_fst)))
  have hF_fip : ∀ s : Finset idx, (⋂ U ∈ s, F U).Nonempty := fun s ↦ by
    have hInter_nhds : (⋂ U ∈ s, U.1) ∈ 𝓝 (0 : ∀ i, E i) :=
      (Filter.biInter_finset_mem s).mpr fun U _ ↦ U.2
    obtain ⟨u, huK, v, hvΦ, hdiff⟩ := exists_approx_fixedPt_of_mem_nhds_zero hK_ne hK_cpt
      hK_conv hΦ_closed hΦ_ne hΦ_conv hΦ_sub hInter_nhds
    refine ⟨(⟨u, huK⟩, ⟨v, hΦ_sub u huK hvΦ⟩),
      mem_iInter₂.mpr fun U hUs ↦ ⟨mem_correspondenceSubspaceGraph_iff.mpr hvΦ, ?_⟩⟩
    exact subset_closure (mem_iInter₂.mp hdiff U hUs)
  obtain ⟨⟨uStar, vStar⟩, hmem⟩ := CompactSpace.iInter_nonempty hF_closed hF_fip
  let xStar : ∀ i, X i := (fromK uStar).1
  have hxStar_D : xStar ∈ KD := (fromK uStar).2
  have hv_mem : vStar.1 ∈ Φ uStar.1 :=
    mem_correspondenceSubspaceGraph_iff.mp (mem_iInter.mp hmem ⟨univ, Filter.univ_mem⟩).1
  rw [hΦ_on_K uStar] at hv_mem
  refine ⟨xStar, hxStar_D, fun i ↦ ?_⟩
  by_contra hx_not
  rcases isClosed_induced_iff.mp (hG_closed i xStar hxStar_D) with ⟨C, hC_closed, hC_eq⟩
  have hx_notC : (xStar i : E i) ∉ C := fun hxC ↦ hx_not (hC_eq ▸ hxC)
  have hUi_nhds : (fun w : E i ↦ w + (xStar i : E i)) ⁻¹' Cᶜ ∈ 𝓝 (0 : E i) :=
    (hC_closed.isOpen_compl.preimage (continuous_id.add continuous_const)).mem_nhds
      (by simpa [zero_add] using hx_notC)
  obtain ⟨V₀, hV₀_open, h0V₀, hV₀_clos⟩ := exists_open_zero_closure_subset hUi_nhds
  let Upi : Set (∀ j, E j) := (fun z : ∀ j, E j ↦ z i) ⁻¹' V₀
  have hUpi_nhds : Upi ∈ 𝓝 (0 : ∀ j, E j) :=
    (hV₀_open.preimage (continuous_apply i)).mem_nhds h0V₀
  have hdiff_clos : vStar.1 - uStar.1 ∈ closure Upi :=
    (mem_iInter.mp hmem ⟨Upi, hUpi_nhds⟩).2
  have hcoord_clos : vStar.1 i - uStar.1 i ∈ closure V₀ :=
    closure_minimal (s := Upi) (t := (fun z : ∀ j, E j ↦ z i) ⁻¹' closure V₀)
      (fun _ hz ↦ subset_closure hz)
      (isClosed_closure.preimage (continuous_apply i)) hdiff_clos
  have hv_notC : vStar.1 i ∈ Cᶜ := by
    have hmem_pre := hV₀_clos hcoord_clos
    change (vStar.1 i - (xStar i : E i)) + (xStar i : E i) ∈ Cᶜ at hmem_pre
    rwa [sub_add_cancel] at hmem_pre
  rcases hv_mem i trivial with ⟨y, hyG, hy_eq⟩
  have hyC : (y : E i) ∈ C := by
    change y ∈ Subtype.val ⁻¹' C
    rwa [hC_eq]
  exact hv_notC (hy_eq ▸ hyC)

/-- Global upper-hemicontinuity specialization of `exists_fixedPt_pi_of_upperHemicontinuous` for
families of correspondences $G_i : \prod_{j \in I} X_j \to \mathcal{P}(X_i)$ that are globally
upper hemicontinuous on $\prod_{j \in I} X_j$. -/
theorem exists_fixedPt_pi_of_forall_upperHemicontinuous {I : Type*} {E : I → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, IsTopologicalAddGroup (E i)] [∀ i, ContinuousSMul ℝ (E i)]
    [∀ i, LocallyConvexSpace ℝ (E i)] {X : ∀ i, Set (E i)} {D : ∀ i, Set (X i)}
    {G : ∀ i, (∀ j, X j) → Set (X i)} (hD_ne : ∀ i, (D i).Nonempty)
    (hD_cpt : ∀ i, IsCompact (D i)) (hD_conv : ∀ i, Convex ℝ (((↑) : X i → E i) '' D i))
    (hG_uhc : ∀ i, UpperHemicontinuous (G i))
    (hG_closed : ∀ i, ∀ x ∈ Set.pi univ D, IsClosed (G i x))
    (hG_sub : ∀ i, ∀ x ∈ Set.pi univ D, G i x ⊆ D i)
    (hG_ne : ∀ i, ∀ x ∈ Set.pi univ D, (G i x).Nonempty)
    (hG_conv : ∀ i, ∀ x ∈ Set.pi univ D, Convex ℝ (((↑) : X i → E i) '' G i x)) :
    ∃ xStar ∈ Set.pi univ D, ∀ i, xStar i ∈ G i xStar :=
  exists_fixedPt_pi_of_upperHemicontinuous hD_ne hD_cpt hD_conv
    (fun i ↦ (hG_uhc i).upperHemicontinuousOn _) hG_closed hG_sub hG_ne hG_conv

end ProductUpperHemicontinuousFixedPoint

/-! ### Product Fixed-Point Theorem for Almost w-Upper Semicontinuous Correspondences -/

section ProductAlmostWUpperFixedPoint

private lemma isAbsConvexSymmNhds_biInter {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] {ι : Type*} (s : Finset ι) {V : ι → Set F}
    (hV : ∀ k ∈ s, IsAbsConvexSymmNhds (V k)) :
    IsAbsConvexSymmNhds (⋂ k ∈ s, V k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isAbsConvexSymmNhds_univ
  | insert a s _ ih =>
    rw [Finset.set_biInter_insert]
    exact (hV a (Finset.mem_insert_self a s)).inter
      (ih fun k hk ↦ hV k (Finset.mem_insert_of_mem hk))

/-- Product graph-adherence fixed-point theorem in Hausdorff locally convex spaces: let
$(E_i)_{i \in I}$ be a family of Hausdorff locally convex real topological vector spaces, let
$X_i \subseteq E_i$ and $D_i \subseteq X_i$ be subsets such that each $D_i$ is nonempty and compact
and its image in $E_i$ is convex, and let $S_i : \prod_{j \in I} X_j \to \mathcal{P}(X_i)$ be
correspondences such that for every $i \in I$, every open absolutely convex symmetric neighborhood
$V_i$ of $0$ in $E_i$, and every $x \in D = \prod_{j \in I} D_j$, the thickened graph adherence
$\overline{S_i^{V_i}}(x)$ is nonempty and has convex image in $E_i$. Then there exists $x^* \in D$
such that $x^*_i \in \overline{S_i}(x^*)$ for every $i \in I$. -/
theorem exists_mem_graphAdherence_pi_of_almostWUpperSemicontinuous {I : Type*} {E : I → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, IsTopologicalAddGroup (E i)] [∀ i, ContinuousSMul ℝ (E i)]
    [∀ i, LocallyConvexSpace ℝ (E i)] [∀ i, T2Space (E i)] {X : ∀ i, Set (E i)}
    {D : ∀ i, Set (X i)} {S : ∀ i, (∀ j, X j) → Set (X i)}
    (hD_ne : ∀ i, (D i).Nonempty) (hD_cpt : ∀ i, IsCompact (D i))
    (hD_conv : ∀ i, Convex ℝ (((↑) : X i → E i) '' D i))
    (hS_ne : ∀ i (V : Set (E i)), IsAbsConvexSymmNhds V →
      ∀ x ∈ Set.pi univ D, (graphAdherence (thickenedMap (D i) (S i) V) x).Nonempty)
    (hS_conv : ∀ i (V : Set (E i)), IsAbsConvexSymmNhds V →
      ∀ x ∈ Set.pi univ D,
        Convex ℝ (((↑) : X i → E i) '' graphAdherence (thickenedMap (D i) (S i) V) x)) :
    ∃ xStar ∈ Set.pi univ D, ∀ i, xStar i ∈ graphAdherence (S i) xStar := by
  classical
  let KD : Set (∀ i, X i) := Set.pi univ D
  have hKD_cpt : IsCompact KD := isCompact_univ_pi hD_cpt
  have : CompactSpace KD := isCompact_iff_compactSpace.mp hKD_cpt
  let 𝔅 := ∀ i, {V : Set (E i) // IsAbsConvexSymmNhds V}
  let Q : 𝔅 → Set KD := fun V ↦
    {x : KD | ∀ i, x.1 i ∈ graphAdherence (thickenedMap (D i) (S i) (V i).1) x.1}
  have hQ_closed : ∀ V : 𝔅, IsClosed (Q V) := fun V ↦ by
    have heq : Q V = ⋂ i : I, (fun x : KD ↦ (x.1, x.1 i)) ⁻¹'
        setValuedGraph (graphAdherence (thickenedMap (D i) (S i) (V i).1)) := by
      ext x
      simp only [Q, mem_ofPred_eq, mem_iInter, mem_preimage, mem_setValuedGraph_iff]
    rw [heq]
    exact isClosed_iInter fun i ↦ (isClosed_setValuedGraph_graphAdherence _).preimage
      (continuous_subtype_val.prodMk ((continuous_apply i).comp continuous_subtype_val))
  have hQ_ne : ∀ V : 𝔅, (Q V).Nonempty := fun V ↦ by
    obtain ⟨xV, hxV_D, hxV_fp⟩ := exists_fixedPt_pi_of_forall_upperHemicontinuous hD_ne hD_cpt
      hD_conv
      (fun i ↦ upperHemicontinuous_graphAdherence_of_subset_isCompact (hD_cpt i)
        (thickenedMap_subset (D i) (S i) (V i).1))
      (fun i x _ ↦ isClosed_graphAdherence _ x)
      (fun i x _ ↦ graphAdherence_subset_of_isClosed (hD_cpt i).isClosed
        (thickenedMap_subset (D i) (S i) (V i).1) x)
      (fun i x hx ↦ hS_ne i (V i).1 (V i).2 x hx)
      (fun i x hx ↦ hS_conv i (V i).1 (V i).2 x hx)
    exact ⟨⟨xV, hxV_D⟩, hxV_fp⟩
  have hQ_fip : ∀ s : Finset 𝔅, (⋂ V ∈ s, Q V).Nonempty := fun s ↦ by
    let V₀ : 𝔅 := fun i ↦
      ⟨⋂ V ∈ s, (V i).1, isAbsConvexSymmNhds_biInter s fun V _ ↦ (V i).2⟩
    obtain ⟨x₀, hx₀⟩ := hQ_ne V₀
    refine ⟨x₀, mem_iInter₂.mpr fun V hVs i ↦ ?_⟩
    exact graphAdherence_mono
      (thickenedMap_mono_nhds (biInter_subset_of_mem hVs)) x₀.1 (hx₀ i)
  obtain ⟨⟨xStar, hxStar_D⟩, hxStar_mem⟩ := CompactSpace.iInter_nonempty hQ_closed hQ_fip
  refine ⟨xStar, hxStar_D, fun i ↦ ?_⟩
  apply iInter_graphAdherence_thickenedMap_isAbsConvexSymmNhds_subset (D := D i) xStar
  refine mem_iInter₂.mpr fun Vi hVi ↦ ?_
  let Vsys : 𝔅 := fun j ↦ if h : j = i then h ▸ ⟨Vi, hVi⟩ else ⟨univ, isAbsConvexSymmNhds_univ⟩
  have hmem_Vsys := mem_iInter.mp hxStar_mem Vsys i
  simpa [Vsys] using hmem_Vsys

/-- Product fixed-point theorem for correspondences dominating a thickened graph adherence in
Hausdorff locally convex spaces: let $(E_i)_{i \in I}$ be a family of Hausdorff locally convex real
topological vector spaces, let $X_i \subseteq E_i$ and $D_i \subseteq X_i$ be subsets such that each
$D_i$ is nonempty and compact and its image in $E_i$ is convex, and let
$S_i, T_i : \prod_{j \in I} X_j \to \mathcal{P}(X_i)$ satisfy $\overline{S_i}(x) \subseteq T_i(x)$
on $D = \prod_{j \in I} D_j$ together with nonempty convex values of $\overline{S_i^{V_i}}(x)$ on
$D$ for every open absolutely convex symmetric neighborhood $V_i$ of $0$ in $E_i$. Then there exists
$x^* \in D$ such that $x^*_i \in T_i(x^*)$ for every $i \in I$. -/
theorem exists_fixedPt_pi_of_almostWUpperSemicontinuous {I : Type*} {E : I → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, IsTopologicalAddGroup (E i)] [∀ i, ContinuousSMul ℝ (E i)]
    [∀ i, LocallyConvexSpace ℝ (E i)] [∀ i, T2Space (E i)] {X : ∀ i, Set (E i)}
    {D : ∀ i, Set (X i)} {S T : ∀ i, (∀ j, X j) → Set (X i)}
    (hD_ne : ∀ i, (D i).Nonempty) (hD_cpt : ∀ i, IsCompact (D i))
    (hD_conv : ∀ i, Convex ℝ (((↑) : X i → E i) '' D i))
    (hST : ∀ i, ∀ x ∈ Set.pi univ D, graphAdherence (S i) x ⊆ T i x)
    (hS_ne : ∀ i (V : Set (E i)), IsAbsConvexSymmNhds V →
      ∀ x ∈ Set.pi univ D, (graphAdherence (thickenedMap (D i) (S i) V) x).Nonempty)
    (hS_conv : ∀ i (V : Set (E i)), IsAbsConvexSymmNhds V →
      ∀ x ∈ Set.pi univ D,
        Convex ℝ (((↑) : X i → E i) '' graphAdherence (thickenedMap (D i) (S i) V) x)) :
    ∃ xStar ∈ Set.pi univ D, ∀ i, xStar i ∈ T i xStar := by
  obtain ⟨xStar, hxStar_D, hxStar_S⟩ :=
    exists_mem_graphAdherence_pi_of_almostWUpperSemicontinuous hD_ne hD_cpt hD_conv hS_ne hS_conv
  exact ⟨xStar, hxStar_D, fun i ↦ hST i xStar hxStar_D (hxStar_S i)⟩

end ProductAlmostWUpperFixedPoint

/-! ### Counterexample to Omitting Thickened Nonemptiness and Repaired Single-Space Corollaries -/

section SingleSpaceCorollariesAndCounterexample

/-- Ambient compact convex interval $X = [0, 2] \subseteq \mathbb{R}$ for the single-space
fixed-point counterexample when nonemptiness of $\overline{S^V}(x)$ is omitted. -/
@[expose]
def corollaryCounterexampleX : Set ℝ := Icc 0 2

lemma corollaryCounterexampleX_def : corollaryCounterexampleX = Icc 0 2 := rfl

@[simp, grind =]
lemma mem_corollaryCounterexampleX_iff {r : ℝ} :
    r ∈ corollaryCounterexampleX ↔ r ∈ Icc 0 2 := Iff.rfl

/-- Compact convex subset $D = [0, 1] \subseteq [0, 2]$ inside `corollaryCounterexampleX`. -/
@[expose]
def corollaryCounterexampleD : Set corollaryCounterexampleX :=
  Subtype.val ⁻¹' Icc (0 : ℝ) 1

lemma corollaryCounterexampleD_def :
    corollaryCounterexampleD = Subtype.val ⁻¹' Icc (0 : ℝ) 1 := rfl

@[simp, grind =]
lemma mem_corollaryCounterexampleD_iff {x : corollaryCounterexampleX} :
    x ∈ corollaryCounterexampleD ↔ (x : ℝ) ∈ Icc (0 : ℝ) 1 := Iff.rfl

/-- Constant nonempty correspondence $S(x) = \{2\}$ on `corollaryCounterexampleX` taking values at
positive distance from `corollaryCounterexampleD`. -/
@[expose]
def corollaryCounterexampleMap :
    corollaryCounterexampleX → Set corollaryCounterexampleX :=
  fun _ ↦ {⟨2, by norm_num⟩}

lemma corollaryCounterexampleMap_def (x : corollaryCounterexampleX) :
    corollaryCounterexampleMap x = {⟨2, by norm_num⟩} := rfl

@[simp, grind =]
lemma mem_corollaryCounterexampleMap_iff {x y : corollaryCounterexampleX} :
    y ∈ corollaryCounterexampleMap x ↔ y = ⟨2, by norm_num⟩ :=
  mem_singleton_iff

private lemma image_subtypeVal_corollaryCounterexampleD :
    ((↑) : corollaryCounterexampleX → ℝ) '' corollaryCounterexampleD = Icc (0 : ℝ) 1 := by
  ext r
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hr
    exact ⟨⟨r, hr.1, hr.2.trans (by norm_num)⟩, hr, rfl⟩

/-- At the open absolutely convex symmetric zero neighborhood $V = (-1/2, 1/2) \subseteq
\mathbb{R}$, every value of the thickened graph adherence of `corollaryCounterexampleMap` with
respect to `corollaryCounterexampleD` is empty. -/
lemma graphAdherence_thickenedMap_corollaryCounterexample_empty :
    IsAbsConvexSymmNhds (Ioo (-1 / 2 : ℝ) (1 / 2)) ∧
      ∀ x : corollaryCounterexampleX,
        graphAdherence
          (thickenedMap corollaryCounterexampleD corollaryCounterexampleMap
            (Ioo (-1 / 2 : ℝ) (1 / 2))) x = ∅ := by
  refine ⟨isAbsConvexSymmNhds_iff_symm.mpr
    ⟨isOpen_Ioo, by norm_num, convex_Ioo _ _,
      fun v hv ↦ ⟨by linarith [hv.2], by linarith [hv.1]⟩⟩, fun x ↦ ?_⟩
  have hthick_empty : thickenedMap corollaryCounterexampleD corollaryCounterexampleMap
      (Ioo (-1 / 2 : ℝ) (1 / 2)) = fun _ ↦ (∅ : Set corollaryCounterexampleX) := by
    funext z
    refine eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_
    rcases mem_thickenedMap_iff.mp hy with ⟨hyD, hyAdd⟩
    rcases mem_add.mp hyAdd with ⟨_, ⟨w, hw, rfl⟩, v, hv, hwv⟩
    rw [mem_corollaryCounterexampleMap_iff] at hw
    subst hw
    have hy_le : (y : ℝ) ≤ 1 := (mem_corollaryCounterexampleD_iff.mp hyD).2
    change (2 : ℝ) + v = (y : ℝ) at hwv
    linarith [hv.1]
  rw [hthick_empty]
  exact graphAdherence_const_of_isClosed isClosed_empty x

/-- On $X = [0, 2] \subseteq \mathbb{R}$ and $D = [0, 1] \subseteq X$, the constant correspondence
$S(x) = \{2\}$ (`corollaryCounterexampleMap`) has nonempty compact convex domain $X$ and target $D$,
satisfies $\overline{S}(x) \subseteq S(x)$ and $S(x) \ne \emptyset$ for all $x \in X$, is both
w-upper semicontinuous and almost w-upper semicontinuous with respect to $D$, and has convex
thickened graph adherences $\overline{S^V}(x)$ for every open absolutely convex symmetric
neighborhood $V$ of $0$ in $\mathbb{R}$, yet admits no $x^* \in D$ with $x^* \in S(x^*)$ or
$x^* \in \overline{S}(x^*)$. -/
theorem not_exists_fixedPt_corollaryCounterexample :
    (corollaryCounterexampleX.Nonempty ∧ IsCompact corollaryCounterexampleX ∧
      Convex ℝ corollaryCounterexampleX) ∧
    (corollaryCounterexampleD.Nonempty ∧ IsCompact corollaryCounterexampleD ∧
      Convex ℝ (((↑) : corollaryCounterexampleX → ℝ) '' corollaryCounterexampleD)) ∧
    (∀ x, graphAdherence corollaryCounterexampleMap x ⊆ corollaryCounterexampleMap x ∧
      (corollaryCounterexampleMap x).Nonempty) ∧
    IsWUpperSemicontinuous corollaryCounterexampleD corollaryCounterexampleMap ∧
    IsAlmostWUpperSemicontinuous corollaryCounterexampleD corollaryCounterexampleMap ∧
    (∀ V : Set ℝ, IsAbsConvexSymmNhds V → ∀ x,
      Convex ℝ (((↑) : corollaryCounterexampleX → ℝ) ''
        graphAdherence
          (thickenedMap corollaryCounterexampleD corollaryCounterexampleMap V) x)) ∧
    (¬ ∃ xStar ∈ corollaryCounterexampleD, xStar ∈ corollaryCounterexampleMap xStar) ∧
    (¬ ∃ xStar ∈ corollaryCounterexampleD,
      xStar ∈ graphAdherence corollaryCounterexampleMap xStar) := by
  have hD_cpt : IsCompact corollaryCounterexampleD := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff, image_subtypeVal_corollaryCounterexampleD]
    exact isCompact_Icc
  have hconst_thick : ∀ V : Set ℝ,
      thickenedMap corollaryCounterexampleD corollaryCounterexampleMap V =
        fun _ ↦ {y ∈ corollaryCounterexampleD | (y : ℝ) ∈ ({(2 : ℝ)} + V)} := by
    intro V
    funext x
    ext y
    rw [mem_thickenedMap_iff]
    have himg : ((↑) : corollaryCounterexampleX → ℝ) '' corollaryCounterexampleMap x =
        {(2 : ℝ)} := by
      rw [corollaryCounterexampleMap_def, image_singleton]
    rw [himg]
    exact Iff.rfl
  have hga_self : ∀ x, graphAdherence corollaryCounterexampleMap x =
      corollaryCounterexampleMap x :=
    graphAdherence_const_of_isClosed isClosed_singleton
  refine ⟨⟨⟨0, by norm_num⟩, isCompact_Icc, convex_Icc 0 2⟩,
    ⟨⟨⟨0, by norm_num⟩, by norm_num⟩, hD_cpt, ?_⟩,
    fun x ↦ ⟨(hga_self x).le, ⟨⟨2, by norm_num⟩, mem_corollaryCounterexampleMap_iff.mpr rfl⟩⟩,
    ?_, isAlmostWUpperSemicontinuous_of_isCompact hD_cpt corollaryCounterexampleMap,
    ?_, ?_, ?_⟩
  · rw [image_subtypeVal_corollaryCounterexampleD]
    exact convex_Icc 0 1
  · refine isWUpperSemicontinuous_iff.mpr
      ⟨{V | IsOpenSymmNhdsZero V}, hasBasis_isOpenSymmNhdsZero, fun _ hV ↦ hV, fun V _ ↦ ?_⟩
    rw [hconst_thick V]
    exact Semicontinuous.const
  · intro V hV x
    let A : Set corollaryCounterexampleX :=
      {y ∈ corollaryCounterexampleD | (y : ℝ) ∈ ({(2 : ℝ)} + V)}
    have hga_clos : graphAdherence (fun _ : corollaryCounterexampleX ↦ A) x = closure A :=
      Subset.antisymm
        (graphAdherence_subset_of_isClosed isClosed_closure (fun _ ↦ subset_closure) x)
        (closure_subset_graphAdherence (fun _ : corollaryCounterexampleX ↦ A) x)
    rw [hconst_thick V, hga_clos]
    have himg_clos : ((↑) : corollaryCounterexampleX → ℝ) '' closure A =
        closure (((↑) : corollaryCounterexampleX → ℝ) '' A) :=
      Subset.antisymm (image_closure_subset_closure_image continuous_subtype_val)
        (closure_minimal (image_mono subset_closure)
          (isClosed_Icc.isClosedMap_subtype_val _ isClosed_closure))
    have himg_A : ((↑) : corollaryCounterexampleX → ℝ) '' A = Icc (0 : ℝ) 1 ∩ ({(2 : ℝ)} + V) := by
      ext r
      constructor
      · rintro ⟨y, ⟨hyD, hyV⟩, rfl⟩
        exact ⟨hyD, hyV⟩
      · rintro ⟨hrIcc, hrV⟩
        exact ⟨⟨r, hrIcc.1, hrIcc.2.trans (by norm_num)⟩, ⟨hrIcc, hrV⟩, rfl⟩
    rw [himg_clos, himg_A]
    exact ((convex_Icc 0 1).inter
      ((convex_singleton 2).add (isAbsConvexSymmNhds_iff.mp hV).2.2.1)).closure
  · rintro ⟨xStar, hxD, hxMap⟩
    have hx_le : (xStar : ℝ) ≤ 1 := (mem_corollaryCounterexampleD_iff.mp hxD).2
    have hx_eq : (xStar : ℝ) = 2 :=
      congrArg Subtype.val (mem_corollaryCounterexampleMap_iff.mp hxMap)
    linarith
  · rintro ⟨xStar, hxD, hxGA⟩
    rw [hga_self xStar] at hxGA
    have hx_le : (xStar : ℝ) ≤ 1 := (mem_corollaryCounterexampleD_iff.mp hxD).2
    have hx_eq : (xStar : ℝ) = 2 :=
      congrArg Subtype.val (mem_corollaryCounterexampleMap_iff.mp hxGA)
    linarith

private lemma graphAdherence_comp_homeomorph {α β γ : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [TopologicalSpace γ] (e : α ≃ₜ β) (M : β → Set γ) (a : α) :
    graphAdherence (fun z ↦ M (e z)) a = graphAdherence M (e a) := by
  let h : α × γ ≃ₜ β × γ := e.prodCongr (Homeomorph.refl γ)
  have hpre : h ⁻¹' setValuedGraph M = setValuedGraph (fun z ↦ M (e z)) := by
    ext ⟨z, y⟩
    exact Iff.rfl
  ext y
  rw [mem_graphAdherence_iff, mem_graphAdherence_iff, ← hpre, ← h.preimage_closure]
  exact Iff.rfl

/-- Single-space fixed-point theorem for correspondences dominating a thickened graph adherence in a
Hausdorff locally convex real topological vector space: let $X \subseteq F$ be a subset, $D
\subseteq X$ be nonempty and compact with convex image in $F$, and $S, T : X \to \mathcal{P}(X)$
satisfy $\overline{S}(x) \subseteq T(x)$ for all $x \in D$ together with nonempty convex values of
$\overline{S^V}(x)$ for every open absolutely convex symmetric neighborhood $V$ of $0$ in $F$ and
every $x \in D$. Then there exists $x^* \in D$ such that $x^* \in T(x^*)$. -/
theorem exists_fixedPt_of_almostWUpperSemicontinuous {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    [LocallyConvexSpace ℝ F] [T2Space F] {X : Set F} {D : Set X} {S T : X → Set X}
    (hD_ne : D.Nonempty) (hD_cpt : IsCompact D) (hD_conv : Convex ℝ (((↑) : X → F) '' D))
    (hST : ∀ x ∈ D, graphAdherence S x ⊆ T x)
    (hS_ne : ∀ V : Set F, IsAbsConvexSymmNhds V →
      ∀ x ∈ D, (graphAdherence (thickenedMap D S V) x).Nonempty)
    (hS_conv : ∀ V : Set F, IsAbsConvexSymmNhds V →
      ∀ x ∈ D, Convex ℝ (((↑) : X → F) '' graphAdherence (thickenedMap D S V) x)) :
    ∃ xStar ∈ D, xStar ∈ T xStar := by
  let e : (Unit → X) ≃ₜ X := Homeomorph.funUnique Unit X
  have hthick_comp : ∀ V : Set F,
      thickenedMap D (fun z : Unit → X ↦ S (e z)) V = fun z : Unit → X ↦ thickenedMap D S V (e z) :=
    fun V ↦ funext fun z ↦ by ext y; simp only [mem_thickenedMap_iff]
  obtain ⟨xStar, hxStar_D, hxStar_T⟩ :=
    exists_fixedPt_pi_of_almostWUpperSemicontinuous (I := Unit) (E := fun _ ↦ F)
      (X := fun _ ↦ X) (D := fun _ ↦ D)
      (S := fun _ z ↦ S (e z)) (T := fun _ z ↦ T (e z))
      (fun _ ↦ hD_ne) (fun _ ↦ hD_cpt) (fun _ ↦ hD_conv)
      (fun _ z hz ↦ by
        rw [graphAdherence_comp_homeomorph e S z]
        exact hST (e z) (hz () trivial))
      (fun _ V hV z hz ↦ by
        rw [hthick_comp V, graphAdherence_comp_homeomorph e _ z]
        exact hS_ne V hV (e z) (hz () trivial))
      (fun _ V hV z hz ↦ by
        rw [hthick_comp V, graphAdherence_comp_homeomorph e _ z]
        exact hS_conv V hV (e z) (hz () trivial))
  exact ⟨e xStar, hxStar_D () trivial, hxStar_T ()⟩

/-- Single-space graph-adherence fixed-point corollary: let $X \subseteq F$ be a subset of a
Hausdorff locally convex real topological vector space $F$, let $D \subseteq X$ be nonempty and
compact with convex image in $F$, and let $T : X \to \mathcal{P}(X)$ be a correspondence such that
$\overline{T^V}(x)$ is nonempty and has convex image in $F$ for every open absolutely convex
symmetric neighborhood $V$ of $0$ in $F$ and every $x \in D$. Then there exists $x^* \in D$ such
that $x^* \in \overline{T}(x^*)$. -/
theorem exists_mem_graphAdherence_of_almostWUpperSemicontinuous {F : Type*} [AddCommGroup F]
    [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    [LocallyConvexSpace ℝ F] [T2Space F] {X : Set F} {D : Set X} {T : X → Set X}
    (hD_ne : D.Nonempty) (hD_cpt : IsCompact D) (hD_conv : Convex ℝ (((↑) : X → F) '' D))
    (hT_ne : ∀ V : Set F, IsAbsConvexSymmNhds V →
      ∀ x ∈ D, (graphAdherence (thickenedMap D T V) x).Nonempty)
    (hT_conv : ∀ V : Set F, IsAbsConvexSymmNhds V →
      ∀ x ∈ D, Convex ℝ (((↑) : X → F) '' graphAdherence (thickenedMap D T V) x)) :
    ∃ xStar ∈ D, xStar ∈ graphAdherence T xStar :=
  exists_fixedPt_of_almostWUpperSemicontinuous hD_ne hD_cpt hD_conv (fun _ _ ↦ Subset.rfl)
    hT_ne hT_conv

/-- For every open absolutely convex symmetric zero neighborhood $V \subseteq \mathbb{R}$ and every
$x \in (0, 2)$, the thickened graph adherence of `exampleTwoOneMap` with respect to $\{1\}$ equals
$\{1\}$. -/
lemma graphAdherence_thickenedMap_exampleTwoOneMap_singleton {V : Set ℝ}
    (hV : IsAbsConvexSymmNhds V) (x : Ioo (0 : ℝ) 2) :
    graphAdherence (thickenedMap {(⟨1, by norm_num⟩ : Ioo (0 : ℝ) 2)} exampleTwoOneMap V) x =
      {(⟨1, by norm_num⟩ : Ioo (0 : ℝ) 2)} := by
  let onePt : Ioo (0 : ℝ) 2 := ⟨1, by norm_num⟩
  have hV_nhds : V ∈ 𝓝 (0 : ℝ) :=
    (isAbsConvexSymmNhds_iff.mp hV).1.mem_nhds (isAbsConvexSymmNhds_iff.mp hV).2.1
  rcases Metric.mem_nhds_iff.mp hV_nhds with ⟨ε, hε, hball⟩
  have hIoo_sub : Ioo (-ε) ε ⊆ V := fun r hr ↦ hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact abs_lt.mpr hr)
  refine Subset.antisymm
    (graphAdherence_subset_of_isClosed isClosed_singleton
      (thickenedMap_subset {onePt} exampleTwoOneMap V) x) ?_
  exact (graphAdherence_thickenedMap_exampleTwoOneMap_Ioo hε x).symm.trans_subset
    (graphAdherence_mono (thickenedMap_mono_nhds hIoo_sub) x)

/-- Concrete intended-domain witness on $(0, 2) \subseteq \mathbb{R}$: the interval correspondence
`exampleTwoOneMap` is not upper hemicontinuous and does not have $1$ as a fixed point, yet satisfies
every hypothesis of `exists_mem_graphAdherence_of_almostWUpperSemicontinuous` with respect to
$D = \{1\}$, yielding $1 \in \overline{T_1}(1)$. -/
theorem mem_graphAdherence_exampleTwoOneMap_one :
    ¬ UpperHemicontinuous exampleTwoOneMap ∧
      (⟨1, by norm_num⟩ : Ioo (0 : ℝ) 2) ∉ exampleTwoOneMap ⟨1, by norm_num⟩ ∧
      (⟨1, by norm_num⟩ : Ioo (0 : ℝ) 2) ∈ graphAdherence exampleTwoOneMap ⟨1, by norm_num⟩ := by
  let onePt : Ioo (0 : ℝ) 2 := ⟨1, by norm_num⟩
  refine ⟨not_upperHemicontinuous_exampleTwoOneMap, ?_, ?_⟩
  · intro hmem
    simp at hmem
  · obtain ⟨xStar, hxStar_D, hxStar_GA⟩ :=
      exists_mem_graphAdherence_of_almostWUpperSemicontinuous (D := {onePt}) (T := exampleTwoOneMap)
        (singleton_nonempty onePt) isCompact_singleton
        (by rw [image_singleton]; exact convex_singleton _)
        (fun V hV x _ ↦ by
          rw [graphAdherence_thickenedMap_exampleTwoOneMap_singleton hV x]
          exact singleton_nonempty onePt)
        (fun V hV x _ ↦ by
          rw [graphAdherence_thickenedMap_exampleTwoOneMap_singleton hV x, image_singleton]
          exact convex_singleton _)
    rwa [mem_singleton_iff.mp hxStar_D] at hxStar_GA

end SingleSpaceCorollariesAndCounterexample

end Papers.arxiv_1304_1033

end
