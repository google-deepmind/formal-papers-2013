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

public import Papers.arxiv_1304_1033.ExchangeEconomy

import Papers.arxiv_1304_1033.FixedPoint

/-!
# Existence of Equilibria in Locally Convex Spaces via Thickened Correspondences

This module establishes equilibrium existence theorems in Hausdorff locally convex real topological
vector spaces for Yuan's two-constraint abstract economies $(X_i, A_i, P_i, B_i)_{i \in I}$ under
almost w-upper and dual almost w-upper semicontinuous neighborhood thickenings. We prove
`GameTheory.exists_abstractEconomyEquilibrium_of_almostWUpperSemicontinuous` (omitting redundant
fiber/domain convexity and automatic compact-target almost w-upper semicontinuity), formalize the
discontinuous $[0, 4]$ benchmark economy on $I = \mathrm{Fin}\,2$ with explicit equilibrium
$x^\ast_i = 3/2$, prove that unrestricted nonemptiness and convexity of $\overline{T_{i, V_i}}$
contradicts $x_i \notin \overline{P_i}(x)$ whenever $I \ne \emptyset$, and establish the repaired
theorem `GameTheory.exists_abstractEconomyEquilibrium_of_dualAlmostWUpperSemicontinuous` together
with a multi-agent discontinuous witness satisfying dual almost w-upper semicontinuity on
$\overline{W_i}$.

## Main declarations

- `GameTheory.exists_abstractEconomyEquilibrium_of_almostWUpperSemicontinuous`: equilibrium
  existence via thickened graph adherences of $A_i \cap P_i$ on $W_i$ and $B_i$ on $\prod_i D_i$.
- `GameTheory.exampleFourOneX`, `GameTheory.exampleFourOneD`,
  `GameTheory.exampleFourOneLiteralSmallConstraint`,
  `GameTheory.not_isOpen_nonempty_inter_exampleFourOneLiteral_fin_two`,
  `GameTheory.exampleFourOneSmallConstraint`, `GameTheory.exampleFourOnePreference`,
  `GameTheory.exampleFourOneBigConstraint`,
  `GameTheory.isAbstractEconomyEquilibrium_exampleFourOne`,
  `GameTheory.exists_abstractEconomyEquilibrium_exampleFourOne_fin_two`: discontinuous $[0, 4]$
  economy counterexample for the un-repaired multi-agent formula, repaired benchmark, and
  multi-agent witness.
- `GameTheory.not_forall_nonempty_convex_dualThickenedSubMap_of_irrefl`: disproof of unrestricted
  global nonemptiness and convexity of $\overline{T_{i, V_i}}$ under $x_i \notin \overline{P_i}(x)$.
- `GameTheory.exists_abstractEconomyEquilibrium_of_dualAlmostWUpperSemicontinuous`: repaired
  equilibrium existence theorem for dual thickened correspondences $T_{i, V_i}$.
- `GameTheory.exampleFourTwoPreference`,
  `GameTheory.isDualAlmostWUpperSemicontinuous_exampleFourTwo`,
  `GameTheory.isAbstractEconomyEquilibrium_exampleFourTwo`,
  `GameTheory.exists_abstractEconomyEquilibrium_exampleFourTwo_fin_two`: multi-agent discontinuous
  witness for the dual-thickening equilibrium theorem.

## Source correspondence

- Paper: Carlos Hervés-Beloso and Monica Patriche, "A Fixed Point Theorem and Equilibria of
  Abstract Economies with w-Upper Semicontinuous Set-Valued Maps", `arXiv:1304.1033v1`, Section 4.3,
  Part I (lines 621–982 of `main.tex`).
- Theorem 4.1 (lines 626–722):
  `exists_abstractEconomyEquilibrium_of_almostWUpperSemicontinuous`.
- Example 4.1 (lines 724–853): `exampleFourOneX`, `exampleFourOneD`,
  `exampleFourOneLiteralSmallConstraint`,
  `not_isOpen_nonempty_inter_exampleFourOneLiteral_fin_two`,
  `exampleFourOneSmallConstraint`, `exampleFourOnePreference`, `exampleFourOneBigConstraint`,
  `not_upperHemicontinuous_exampleFourOneSmallConstraint`,
  `not_upperHemicontinuous_exampleFourOnePreference`,
  `not_upperHemicontinuous_exampleFourOneBigConstraint`,
  `exampleFourOneSmallConstraint_inter_preference`, `isOpen_nonempty_inter_exampleFourOne`,
  `notMem_graphAdherence_inter_exampleFourOne`,
  `graphAdherence_thickenedMap_exampleFourOneBigConstraint`,
  `isAlmostWUpperSemicontinuous_exampleFourOne`, `isAbstractEconomyEquilibrium_exampleFourOne`,
  `exists_abstractEconomyEquilibrium_exampleFourOne_fin_two`.
- Theorem 4.2 — statement discrepancy analysis, repaired theorem, and multi-agent witness
  (lines 858–982): `not_forall_nonempty_convex_dualThickenedSubMap_of_irrefl`,
  `exists_abstractEconomyEquilibrium_of_dualAlmostWUpperSemicontinuous`,
  `exampleFourTwoPreference`, `not_upperHemicontinuous_exampleFourTwoPreference`,
  `notMem_graphAdherence_exampleFourTwoPreference`,
  `graphAdherence_dualThickenedSubMap_exampleFourTwo`,
  `graphAdherence_dualThickenedSubMap_exampleFourTwo_two_empty`,
  `isDualAlmostWUpperSemicontinuous_exampleFourTwo`, `isAbstractEconomyEquilibrium_exampleFourTwo`,
  `exists_abstractEconomyEquilibrium_exampleFourTwo_fin_two`.
-/

public section

namespace Papers.arxiv_1304_1033

open Set Filter Topology
open scoped Pointwise

namespace GameTheory

/-! ### Piecewise Upper Hemicontinuity and Compact Neighborhood-Intersection Helpers -/

section Helpers

private lemma isClosed_pi_mem_graphAdherence {I : Type*} {X : I → Type*}
    [∀ i, TopologicalSpace (X i)] (D : ∀ i, Set (X i)) (i : I) (S : (∀ j, X j) → Set (X i)) :
    IsClosed {x : Set.pi univ D | x.1 i ∈ graphAdherence S x.1} := by
  have heq : {x : Set.pi univ D | x.1 i ∈ graphAdherence S x.1} =
      (fun x : Set.pi univ D ↦ (x.1, x.1 i)) ⁻¹' setValuedGraph (graphAdherence S) := rfl
  rw [heq]
  exact (isClosed_setValuedGraph_graphAdherence S).preimage
    (continuous_subtype_val.prodMk ((continuous_apply i).comp continuous_subtype_val))

private lemma upperHemicontinuous_piecewise_of_subset {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {W : Set α} (hW : IsOpen W) {F₁ F₂ G : α → Set β}
    (hF₁ : UpperHemicontinuous F₁) (hF₂ : UpperHemicontinuous F₂) (hsub : ∀ x ∈ W, F₁ x ⊆ F₂ x)
    (hG_on : ∀ x ∈ W, G x = F₁ x) (hG_off : ∀ x ∉ W, G x = F₂ x) : UpperHemicontinuous G := by
  refine UpperHemicontinuous.of_forall_isOpen fun x U hU hGU ↦ ?_
  by_cases hx : x ∈ W
  · rw [hG_on x hx] at hGU
    refine Filter.mem_of_superset
      (Filter.inter_mem (hW.mem_nhds hx) (hF₁.forall_isOpen x U hU hGU)) fun z ⟨hzW, hzF₁⟩ ↦ ?_
    change F₁ z ⊆ U at hzF₁; change G z ⊆ U; rwa [hG_on z hzW]
  · rw [hG_off x hx] at hGU
    refine Filter.mem_of_superset (hF₂.forall_isOpen x U hU hGU) fun z hzF₂ ↦ ?_
    change F₂ z ⊆ U at hzF₂; change G z ⊆ U
    by_cases hzW : z ∈ W
    · rw [hG_on z hzW]; exact (hsub z hzW).trans hzF₂
    · rwa [hG_off z hzW]

private lemma upperHemicontinuous_graphAdherence_inter_of_subset_isCompact {α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β] [T2Space β] {D : Set β} (hD : IsCompact D)
    {S₁ S₂ : α → Set β} (hS₂ : ∀ x, S₂ x ⊆ D) :
    UpperHemicontinuous (fun x ↦ graphAdherence S₁ x ∩ graphAdherence S₂ x) := by
  refine upperHemicontinuous_of_isClosed_setValuedGraph_of_isCompact hD
    (fun x ↦ inter_subset_right.trans (graphAdherence_subset_of_isClosed hD.isClosed hS₂ x)) ?_
  have heq : setValuedGraph (fun x ↦ graphAdherence S₁ x ∩ graphAdherence S₂ x) =
      setValuedGraph (graphAdherence S₁) ∩ setValuedGraph (graphAdherence S₂) := by
    ext p; simp only [mem_setValuedGraph_iff, mem_inter_iff]
  exact heq ▸ (isClosed_setValuedGraph_graphAdherence S₁).inter
    (isClosed_setValuedGraph_graphAdherence S₂)

section ProductHelpers

variable {I : Type*} {E : I → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
  [∀ i, TopologicalSpace (E i)] {X : ∀ i, Set (E i)} {D : ∀ i, Set (X i)}

private lemma exists_mem_pi_forall_isAbsConvexSymmNhds (hD_cpt : ∀ i, IsCompact (D i))
    {Φ : ∀ i, Set (E i) → (∀ j, X j) → Prop}
    (hΦ_closed : ∀ i (V : Set (E i)), IsAbsConvexSymmNhds V →
      IsClosed {x : Set.pi univ D | Φ i V x.1})
    (hΦ_mono : ∀ i {V₁ V₂ : Set (E i)}, V₁ ⊆ V₂ → ∀ x : ∀ j, X j, Φ i V₁ x → Φ i V₂ x)
    (hΦ_ne : ∀ V : (∀ i, {V : Set (E i) // IsAbsConvexSymmNhds V}),
      ∃ x ∈ Set.pi univ D, ∀ i, Φ i (V i).1 x) :
    ∃ xStar ∈ Set.pi univ D, ∀ i (Vi : Set (E i)), IsAbsConvexSymmNhds Vi → Φ i Vi xStar := by
  classical
  let KD : Set (∀ i, X i) := Set.pi univ D
  have : CompactSpace KD := isCompact_iff_compactSpace.mp (isCompact_univ_pi hD_cpt)
  let 𝔅 := ∀ i, {V : Set (E i) // IsAbsConvexSymmNhds V}
  let Q : 𝔅 → Set KD := fun V ↦ {x : KD | ∀ i, Φ i (V i).1 x.1}
  have hQ_closed : ∀ V : 𝔅, IsClosed (Q V) := fun V ↦ by
    have heq : Q V = ⋂ i : I, {x : KD | Φ i (V i).1 x.1} := by ext x; simp [Q]
    exact heq ▸ isClosed_iInter fun i ↦ hΦ_closed i (V i).1 (V i).2
  have hQ_fip : ∀ s : Finset 𝔅, (⋂ V ∈ s, Q V).Nonempty := fun s ↦ by
    let V₀ : 𝔅 := fun i ↦ ⟨⋂ V ∈ s, (V i).1, IsAbsConvexSymmNhds.biInter s fun V _ ↦ (V i).2⟩
    obtain ⟨x₀, hx₀_D, hx₀⟩ := hΦ_ne V₀
    exact ⟨⟨x₀, hx₀_D⟩, mem_iInter₂.mpr fun V hVs i ↦
      hΦ_mono i (biInter_subset_of_mem hVs) x₀ (hx₀ i)⟩
  obtain ⟨⟨xStar, hxStar_D⟩, hxStar_mem⟩ := CompactSpace.iInter_nonempty hQ_closed hQ_fip
  refine ⟨xStar, hxStar_D, fun i Vi hVi ↦ ?_⟩
  let Vsys : 𝔅 := fun j ↦ if h : j = i then h ▸ ⟨Vi, hVi⟩ else ⟨univ, isAbsConvexSymmNhds_univ⟩
  simpa [Vsys] using mem_iInter.mp hxStar_mem Vsys i

private lemma exists_fixedPt_pi_piecewise [∀ i, IsTopologicalAddGroup (E i)]
    [∀ i, ContinuousSMul ℝ (E i)] [∀ i, LocallyConvexSpace ℝ (E i)]
    {W : I → Set (∀ j, X j)} {F₁ F₂ : ∀ i, (∀ j, X j) → Set (X i)}
    (hD_ne : ∀ i, (D i).Nonempty) (hD_cpt : ∀ i, IsCompact (D i))
    (hD_conv : ∀ i, Convex ℝ (((↑) : X i → E i) '' D i)) (hW_open : ∀ i, IsOpen (W i))
    (hF₁_uhc : ∀ i, UpperHemicontinuous (F₁ i)) (hF₂_uhc : ∀ i, UpperHemicontinuous (F₂ i))
    (hF₁_closed : ∀ i x, IsClosed (F₁ i x)) (hF₂_closed : ∀ i x, IsClosed (F₂ i x))
    (hF₂_sub : ∀ i x, F₂ i x ⊆ D i) (hF₁₂ : ∀ i, ∀ x ∈ W i, F₁ i x ⊆ F₂ i x)
    (hF₁_ne : ∀ i, ∀ x ∈ Set.pi univ D, x ∈ W i → (F₁ i x).Nonempty)
    (hF₁_conv : ∀ i, ∀ x ∈ Set.pi univ D, x ∈ W i → Convex ℝ (((↑) : X i → E i) '' F₁ i x))
    (hF₂_ne : ∀ i, ∀ x ∈ Set.pi univ D, (F₂ i x).Nonempty)
    (hF₂_conv : ∀ i, ∀ x ∈ Set.pi univ D, Convex ℝ (((↑) : X i → E i) '' F₂ i x)) :
    ∃ xV ∈ Set.pi univ D, ∀ i, xV i ∈ F₂ i xV ∧ (xV ∈ W i → xV i ∈ F₁ i xV) := by
  classical
  let G : ∀ i, (∀ j, X j) → Set (X i) := fun i x ↦ if x ∈ W i then F₁ i x else F₂ i x
  obtain ⟨xV, hxV_D, hxV_fp⟩ := exists_fixedPt_pi_of_forall_upperHemicontinuous (G := G)
    hD_ne hD_cpt hD_conv
    (fun i ↦ upperHemicontinuous_piecewise_of_subset (hW_open i) (hF₁_uhc i) (hF₂_uhc i)
      (hF₁₂ i) (fun _ hx ↦ ite_eq_left hx) (fun _ hx ↦ ite_eq_right hx))
    (fun i x _ ↦ by dsimp only [G]; split_ifs; exacts [hF₁_closed i x, hF₂_closed i x])
    (fun i x _ ↦ by
      dsimp only [G]; split_ifs with hxW; exacts [(hF₁₂ i x hxW).trans (hF₂_sub i x), hF₂_sub i x])
    (fun i x hx ↦ by dsimp only [G]; split_ifs with hxW; exacts [hF₁_ne i x hx hxW, hF₂_ne i x hx])
    (fun i x hx ↦ by
      dsimp only [G]; split_ifs with hxW; exacts [hF₁_conv i x hx hxW, hF₂_conv i x hx])
  refine ⟨xV, hxV_D, fun i ↦ ?_⟩
  have hfp := hxV_fp i; dsimp only [G] at hfp
  by_cases hxW : xV ∈ W i
  · rw [ite_eq_left hxW] at hfp; exact ⟨hF₁₂ i xV hxW hfp, fun _ ↦ hfp⟩
  · rw [ite_eq_right hxW] at hfp; exact ⟨hfp, fun h ↦ (hxW h).elim⟩

end ProductHelpers
end Helpers

/-! ### Equilibrium Existence Under Thickened Graph-Adherence Convexity -/

section AlmostWUpperEquilibrium

variable {I : Type*} {E : I → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
  [∀ i, TopologicalSpace (E i)] [∀ i, IsTopologicalAddGroup (E i)] [∀ i, ContinuousSMul ℝ (E i)]
  [∀ i, LocallyConvexSpace ℝ (E i)] [∀ i, T2Space (E i)] {X : ∀ i, Set (E i)} {D : ∀ i, Set (X i)}

/-- Equilibrium existence theorem for two-constraint abstract economies in Hausdorff locally convex
real topological vector spaces: if each $D_i \subseteq X_i \subseteq E_i$ is nonempty and compact
with convex image in $E_i$, $A_i(x) \cap P_i(x) \subseteq B_i(x)$, $W_i = \{x \mid A_i(x) \cap
P_i(x) \ne \emptyset\}$ is open, $\overline{(A_i \cap P_i)^{V_i}}(x)$ on $W_i$ and
$\overline{B_i^{V_i}}(x)$ on $\prod_j D_j$ have nonempty convex values for every open absolutely
convex symmetric zero neighborhood $V_i$, and $x_i \notin \overline{A_i \cap P_i}(x)$, then there
exists an equilibrium $x^\ast \in \prod_{i \in I} D_i$ of $(A_i, P_i, B_i)_{i \in I}$. -/
theorem exists_abstractEconomyEquilibrium_of_almostWUpperSemicontinuous
    {A P B : ∀ i, (∀ j, X j) → Set (X i)}
    (hD_ne : ∀ i, (D i).Nonempty) (hD_cpt : ∀ i, IsCompact (D i))
    (hD_conv : ∀ i, Convex ℝ (((↑) : X i → E i) '' D i)) (hAPB : ∀ i x, A i x ∩ P i x ⊆ B i x)
    (hW_open : ∀ i, IsOpen {x : ∀ j, X j | (A i x ∩ P i x).Nonempty})
    (hH_ne : ∀ i (V : Set (E i)), IsAbsConvexSymmNhds V → ∀ x : ∀ j, X j,
      (A i x ∩ P i x).Nonempty →
        (graphAdherence (thickenedMap (D i) (fun z ↦ A i z ∩ P i z) V) x).Nonempty)
    (hH_conv : ∀ i (V : Set (E i)), IsAbsConvexSymmNhds V → ∀ x : ∀ j, X j,
      (A i x ∩ P i x).Nonempty →
        Convex ℝ (((↑) : X i → E i) ''
          graphAdherence (thickenedMap (D i) (fun z ↦ A i z ∩ P i z) V) x))
    (hB_ne : ∀ i (V : Set (E i)), IsAbsConvexSymmNhds V →
      ∀ x ∈ Set.pi univ D, (graphAdherence (thickenedMap (D i) (B i) V) x).Nonempty)
    (hB_conv : ∀ i (V : Set (E i)), IsAbsConvexSymmNhds V → ∀ x ∈ Set.pi univ D,
      Convex ℝ (((↑) : X i → E i) '' graphAdherence (thickenedMap (D i) (B i) V) x))
    (h_irrefl : ∀ i (x : ∀ j, X j), x i ∉ graphAdherence (fun z ↦ A i z ∩ P i z) x) :
    ∃ xStar ∈ Set.pi univ D, IsAbstractEconomyEquilibrium A P B xStar := by
  let H : ∀ i, (∀ j, X j) → Set (X i) := fun i z ↦ A i z ∩ P i z
  obtain ⟨xStar, hxStar_D, hVsys⟩ := exists_mem_pi_forall_isAbsConvexSymmNhds hD_cpt
    (Φ := fun i Vi x ↦ x i ∈ graphAdherence (thickenedMap (D i) (B i) Vi) x ∧
      (¬ (H i x).Nonempty ∨ x i ∈ graphAdherence (thickenedMap (D i) (H i) Vi) x))
    (fun i _ _ ↦ (isClosed_pi_mem_graphAdherence D i _).inter
      (((hW_open i).isClosed_compl.preimage continuous_subtype_val).union
        (isClosed_pi_mem_graphAdherence D i _)))
    (fun i _ _ hsub x hx ↦
      ⟨graphAdherence_mono (thickenedMap_mono_nhds hsub) x hx.1,
        hx.2.imp id fun hmem ↦ graphAdherence_mono (thickenedMap_mono_nhds hsub) x hmem⟩)
    (fun V ↦ by
      obtain ⟨xV, hxV_D, hxV⟩ := exists_fixedPt_pi_piecewise hD_ne hD_cpt hD_conv hW_open
        (fun i ↦ upperHemicontinuous_graphAdherence_of_subset_isCompact (hD_cpt i)
          (thickenedMap_subset _ _ _))
        (fun i ↦ upperHemicontinuous_graphAdherence_of_subset_isCompact (hD_cpt i)
          (thickenedMap_subset _ _ _))
        (fun _ x ↦ isClosed_graphAdherence _ x) (fun _ x ↦ isClosed_graphAdherence _ x)
        (fun i x ↦ graphAdherence_subset_of_isClosed (hD_cpt i).isClosed
          (thickenedMap_subset _ _ _) x)
        (fun i x _ ↦ graphAdherence_mono (fun z ↦ thickenedMap_mono_map (hAPB i z)) x)
        (fun i x _ hx ↦ hH_ne i (V i).1 (V i).2 x hx)
        (fun i x _ hx ↦ hH_conv i (V i).1 (V i).2 x hx)
        (fun i x hx ↦ hB_ne i (V i).1 (V i).2 x hx) (fun i x hx ↦ hB_conv i (V i).1 (V i).2 x hx)
      exact ⟨xV, hxV_D, fun i ↦ ⟨(hxV i).1, or_iff_not_imp_left.mpr fun hne ↦
        (hxV i).2 (not_not.mp hne)⟩⟩)
  refine ⟨xStar, hxStar_D, isAbstractEconomyEquilibrium_iff.mpr fun i ↦
    ⟨iInter_graphAdherence_thickenedMap_isAbsConvexSymmNhds_subset (D := D i) xStar
      (mem_iInter₂.mpr fun Vi hVi ↦ (hVsys i Vi hVi).1),
      not_nonempty_iff_eq_empty.mp fun hne ↦ h_irrefl i xStar ?_⟩⟩
  apply iInter_graphAdherence_thickenedMap_isAbsConvexSymmNhds_subset (D := D i) xStar
  exact mem_iInter₂.mpr fun Vi hVi ↦ (hVsys i Vi hVi).2.resolve_left (not_not.mpr hne)

end AlmostWUpperEquilibrium

/-! ### Discontinuous Benchmark Economy on $[0, 4]$ and Multi-Agent Non-Vacuity Witness -/

section DiscontinuousBenchmarkEconomy

/-- Choice interval $X_i = [0, 4] \subseteq \mathbb{R}$ for the discontinuous benchmark economy. -/
@[expose]
def exampleFourOneX : Set ℝ := Icc 0 4
lemma exampleFourOneX_def : exampleFourOneX = Icc 0 4 := rfl
@[simp, grind =] lemma mem_exampleFourOneX_iff {r : ℝ} : r ∈ exampleFourOneX ↔ r ∈ Icc 0 4 :=
  Iff.rfl

/-- Compact target interval $D_i = [0, 2] \subseteq [0, 4]$ inside `exampleFourOneX`. -/
@[expose]
def exampleFourOneD : Set exampleFourOneX := Subtype.val ⁻¹' Icc (0 : ℝ) 2
lemma exampleFourOneD_def : exampleFourOneD = Subtype.val ⁻¹' Icc (0 : ℝ) 2 := rfl
@[simp, grind =] lemma mem_exampleFourOneD_iff {y : exampleFourOneX} :
    y ∈ exampleFourOneD ↔ (y : ℝ) ∈ Icc 0 2 := Iff.rfl

private lemma nonempty_exampleFourOneD : exampleFourOneD.Nonempty := ⟨⟨0, by norm_num⟩, by norm_num⟩

private lemma image_subtypeVal_preimage_Icc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 4) :
    ((↑) : exampleFourOneX → ℝ) '' (Subtype.val ⁻¹' Icc a b) = Icc a b := by
  ext r; refine ⟨?_, fun hr ↦ ⟨⟨r, ha.trans hr.1, hr.2.trans hb⟩, hr, rfl⟩⟩
  rintro ⟨_, hy, rfl⟩; exact hy

private lemma isCompact_exampleFourOneD : IsCompact exampleFourOneD := by
  rw [Topology.IsInducing.subtypeVal.isCompact_iff, exampleFourOneD_def,
    image_subtypeVal_preimage_Icc le_rfl (by norm_num)]; exact isCompact_Icc

private lemma convex_image_exampleFourOneD :
    Convex ℝ (((↑) : exampleFourOneX → ℝ) '' exampleFourOneD) := by
  rw [exampleFourOneD_def, image_subtypeVal_preimage_Icc le_rfl (by norm_num)]; exact convex_Icc 0 2

private lemma exists_exampleFourOneX_pos_lt_half_dist {δ : ℝ} (hδ : 0 < δ) :
    ∃ tPt : exampleFourOneX, 0 < (tPt : ℝ) ∧ (tPt : ℝ) < 1 / 2 ∧
      dist tPt (⟨0, by norm_num⟩ : exampleFourOneX) < δ := by
  let r : ℝ := min (1 / 4) (δ / 2)
  have hr_pos : 0 < r := lt_min (by norm_num) (half_pos hδ)
  have hr_lt : r < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨⟨r, hr_pos.le, hr_lt.le.trans (by norm_num)⟩, hr_pos, hr_lt, ?_⟩
  change |r - 0| < δ; rw [sub_zero, abs_of_pos hr_pos]
  exact (min_le_right _ _).trans_lt (half_lt_self hδ)

private lemma Icc_two_add_subset_image_add_of_Ico_subset {a : ℝ} (ha0 : 0 ≤ a) (ha2 : a < 2)
    {S : Set exampleFourOneX} (hS : Subtype.val ⁻¹' Ico a 2 ⊆ S) {V : Set ℝ} (hV : IsOpen V) :
    Icc a 2 + V ⊆ (((↑) : exampleFourOneX → ℝ) '' S) + V := by
  intro q hq; rcases mem_add.mp hq with ⟨r, hr, v, hv, rfl⟩
  rcases lt_or_eq_of_le hr.2 with hr2 | rfl
  · exact mem_add.mpr ⟨r, ⟨⟨r, ha0.trans hr.1, hr2.le.trans (by norm_num)⟩, hS ⟨hr.1, hr2⟩, rfl⟩,
      v, hv, rfl⟩
  · rcases Metric.mem_nhds_iff.mp (hV.mem_nhds hv) with ⟨δ, hδ, hball⟩
    let t : ℝ := min ((2 - a) / 2) (δ / 2)
    have ht_pos : 0 < t := lt_min (by linarith) (half_pos hδ)
    have ht_le : t ≤ (2 - a) / 2 := min_le_left _ _
    have hvtV : v + t ∈ V := hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos ht_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ))
    exact mem_add.mpr ⟨2 - t, ⟨⟨2 - t, by linarith, by linarith⟩, hS ⟨by linarith, by linarith⟩,
      rfl⟩, v + t, hvtV, by ring⟩

private lemma graphAdherence_eq_empty_of_gt_one {I : Type*}
    {S : (I → exampleFourOneX) → Set exampleFourOneX} {x : I → exampleFourOneX} {j : I}
    (hj : 1 < (x j : ℝ)) (hS : ∀ z : I → exampleFourOneX, 1 < (z j : ℝ) → S z = ∅) :
    graphAdherence S x = ∅ := by
  rw [graphAdherence_congr_of_isOpen
    (isOpen_lt continuous_const (continuous_subtype_val.comp (continuous_apply j)))
    (T := fun _ ↦ ∅) hS hj, graphAdherence_const_of_isClosed isClosed_empty]

private lemma not_upperHemicontinuous_of_diag_zero {I : Type*}
    {F : (I → exampleFourOneX) → Set exampleFourOneX} {U : Set exampleFourOneX} (hU : IsOpen U)
    (h0 : F (fun _ ↦ (⟨0, by norm_num⟩ : exampleFourOneX)) ⊆ U)
    (hpos : ∀ t : exampleFourOneX, 0 < (t : ℝ) → (t : ℝ) < 1 / 2 → ¬ F (fun _ ↦ t) ⊆ U) :
    ¬ UpperHemicontinuous F := by
  intro hF; let diag : exampleFourOneX → I → exampleFourOneX := fun t _ ↦ t
  have hdiag : Continuous diag := continuous_pi fun _ ↦ continuous_id
  let zeroPt : exampleFourOneX := ⟨0, by norm_num⟩
  rcases Metric.mem_nhds_iff.mp (hdiag.continuousAt (hF.forall_isOpen (diag zeroPt) U hU h0)) with
    ⟨δ, hδ, hball⟩
  obtain ⟨tPt, hr_pos, hr_lt, hdist⟩ := exists_exampleFourOneX_pos_lt_half_dist hδ
  exact hpos tPt hr_pos hr_lt (hball hdist)

/-- First constraint correspondence $A_i : [0, 4]^I \to \mathcal{P}([0, 4])$ of the discontinuous
benchmark economy: $[1 - x_i, 2]$ on $(0, 1)^I$ when $x_i < 1/2$, $[1 - x_i, 2)$ on $(0, 1)^I$ when
$1/2 \le x_i$, $[3, 4]$ at $x = 0$, and $[0, 1/2]$ otherwise. -/
@[expose]
def exampleFourOneSmallConstraint {I : Type*} (i : I) (x : I → exampleFourOneX) :
    Set exampleFourOneX :=
  {y : exampleFourOneX |
    ((∀ j, (x j : ℝ) ∈ Ioo 0 1) ∧ (((x i : ℝ) < 1 / 2 ∧ (y : ℝ) ∈ Icc (1 - (x i : ℝ)) 2) ∨
      (1 / 2 ≤ (x i : ℝ) ∧ (y : ℝ) ∈ Ico (1 - (x i : ℝ)) 2))) ∨
    (¬ (∀ j, (x j : ℝ) ∈ Ioo 0 1) ∧ (((∀ j, (x j : ℝ) = 0) ∧ (y : ℝ) ∈ Icc 3 4) ∨
      (¬ (∀ j, (x j : ℝ) = 0) ∧ (y : ℝ) ∈ Icc 0 (1 / 2))))}

lemma exampleFourOneSmallConstraint_def {I : Type*} (i : I) (x : I → exampleFourOneX) :
    exampleFourOneSmallConstraint i x = {y : exampleFourOneX |
      ((∀ j, (x j : ℝ) ∈ Ioo 0 1) ∧ (((x i : ℝ) < 1 / 2 ∧ (y : ℝ) ∈ Icc (1 - (x i : ℝ)) 2) ∨
        (1 / 2 ≤ (x i : ℝ) ∧ (y : ℝ) ∈ Ico (1 - (x i : ℝ)) 2))) ∨
      (¬ (∀ j, (x j : ℝ) ∈ Ioo 0 1) ∧ (((∀ j, (x j : ℝ) = 0) ∧ (y : ℝ) ∈ Icc 3 4) ∨
        (¬ (∀ j, (x j : ℝ) = 0) ∧ (y : ℝ) ∈ Icc 0 (1 / 2))))} := rfl

@[simp, grind =] lemma mem_exampleFourOneSmallConstraint_iff {I : Type*} {i : I}
    {x : I → exampleFourOneX} {y : exampleFourOneX} :
    y ∈ exampleFourOneSmallConstraint i x ↔
      ((∀ j, (x j : ℝ) ∈ Ioo 0 1) ∧ (((x i : ℝ) < 1 / 2 ∧ (y : ℝ) ∈ Icc (1 - (x i : ℝ)) 2) ∨
        (1 / 2 ≤ (x i : ℝ) ∧ (y : ℝ) ∈ Ico (1 - (x i : ℝ)) 2))) ∨
      (¬ (∀ j, (x j : ℝ) ∈ Ioo 0 1) ∧ (((∀ j, (x j : ℝ) = 0) ∧ (y : ℝ) ∈ Icc 3 4) ∨
        (¬ (∀ j, (x j : ℝ) = 0) ∧ (y : ℝ) ∈ Icc 0 (1 / 2)))) := Iff.rfl

/-- Preference correspondence $P_i : [0, 4]^I \to \mathcal{P}([0, 4])$ of the discontinuous
benchmark economy, equal to $[3/2, 2 + x_i]$ when $x \in [0, 1)^I$ and $[1, 2]$ otherwise. -/
@[expose]
def exampleFourOnePreference {I : Type*} (i : I) (x : I → exampleFourOneX) :
    Set exampleFourOneX :=
  {y : exampleFourOneX | ((∀ j, (x j : ℝ) < 1) ∧ (y : ℝ) ∈ Icc (3 / 2) (2 + (x i : ℝ))) ∨
    (¬ (∀ j, (x j : ℝ) < 1) ∧ (y : ℝ) ∈ Icc 1 2)}

lemma exampleFourOnePreference_def {I : Type*} (i : I) (x : I → exampleFourOneX) :
    exampleFourOnePreference i x = {y : exampleFourOneX |
      ((∀ j, (x j : ℝ) < 1) ∧ (y : ℝ) ∈ Icc (3 / 2) (2 + (x i : ℝ))) ∨
      (¬ (∀ j, (x j : ℝ) < 1) ∧ (y : ℝ) ∈ Icc 1 2)} := rfl

@[simp, grind =] lemma mem_exampleFourOnePreference_iff {I : Type*} {i : I}
    {x : I → exampleFourOneX} {y : exampleFourOneX} :
    y ∈ exampleFourOnePreference i x ↔
      ((∀ j, (x j : ℝ) < 1) ∧ (y : ℝ) ∈ Icc (3 / 2) (2 + (x i : ℝ))) ∨
      (¬ (∀ j, (x j : ℝ) < 1) ∧ (y : ℝ) ∈ Icc 1 2) := Iff.rfl

/-- Second constraint correspondence $B_i : [0, 4]^I \to \mathcal{P}([0, 4])$ of the discontinuous
benchmark economy, equal to $[0, 2]$ on $(0, 1)^I$, $[3, 4]$ at $x = 0$, and $[0, 2)$ otherwise. -/
@[expose]
def exampleFourOneBigConstraint {I : Type*} (x : I → exampleFourOneX) :
    Set exampleFourOneX :=
  {y : exampleFourOneX | ((∀ j, (x j : ℝ) ∈ Ioo 0 1) ∧ (y : ℝ) ∈ Icc 0 2) ∨
    (¬ (∀ j, (x j : ℝ) ∈ Ioo 0 1) ∧ (((∀ j, (x j : ℝ) = 0) ∧ (y : ℝ) ∈ Icc 3 4) ∨
      (¬ (∀ j, (x j : ℝ) = 0) ∧ (y : ℝ) ∈ Ico 0 2)))}

lemma exampleFourOneBigConstraint_def {I : Type*} (x : I → exampleFourOneX) :
    exampleFourOneBigConstraint x = {y : exampleFourOneX |
      ((∀ j, (x j : ℝ) ∈ Ioo 0 1) ∧ (y : ℝ) ∈ Icc 0 2) ∨
      (¬ (∀ j, (x j : ℝ) ∈ Ioo 0 1) ∧ (((∀ j, (x j : ℝ) = 0) ∧ (y : ℝ) ∈ Icc 3 4) ∨
        (¬ (∀ j, (x j : ℝ) = 0) ∧ (y : ℝ) ∈ Ico 0 2)))} := rfl

@[simp, grind =] lemma mem_exampleFourOneBigConstraint_iff {I : Type*} {x : I → exampleFourOneX}
    {y : exampleFourOneX} :
    y ∈ exampleFourOneBigConstraint x ↔
      ((∀ j, (x j : ℝ) ∈ Ioo 0 1) ∧ (y : ℝ) ∈ Icc 0 2) ∨ (¬ (∀ j, (x j : ℝ) ∈ Ioo 0 1) ∧
        (((∀ j, (x j : ℝ) = 0) ∧ (y : ℝ) ∈ Icc 3 4) ∨
          (¬ (∀ j, (x j : ℝ) = 0) ∧ (y : ℝ) ∈ Ico 0 2))) := Iff.rfl

/-- For every agent $i \in I$, `exampleFourOneSmallConstraint i` is not upper hemicontinuous. -/
theorem not_upperHemicontinuous_exampleFourOneSmallConstraint {I : Type*} (i : I) :
    ¬ UpperHemicontinuous (exampleFourOneSmallConstraint i) := by
  refine not_upperHemicontinuous_of_diag_zero (U := Subtype.val ⁻¹' Ioo (5 / 2 : ℝ) 5)
    (isOpen_Ioo.preimage continuous_subtype_val) (fun y hy ↦ ?_) (fun t ht0 ht_half hsub ↦ ?_)
  · rcases mem_exampleFourOneSmallConstraint_iff.mp hy with ⟨hIoo, _⟩ | ⟨_, ⟨_, hy34⟩ | ⟨hz, _⟩⟩
    exacts [((hIoo i).1.false).elim, ⟨by linarith [hy34.1], by linarith [hy34.2]⟩,
      (hz fun _ ↦ rfl).elim]
  · have htwo : (⟨2, by norm_num⟩ : exampleFourOneX) ∈
        exampleFourOneSmallConstraint i (fun _ ↦ t) :=
      Or.inl ⟨fun _ ↦ ⟨ht0, ht_half.trans (by norm_num)⟩, Or.inl ⟨ht_half, by linarith, le_rfl⟩⟩
    linarith [(hsub htwo).1]

/-- For every agent $i \in I$, `exampleFourOnePreference i` is not upper hemicontinuous. -/
theorem not_upperHemicontinuous_exampleFourOnePreference {I : Type*} (i : I) :
    ¬ UpperHemicontinuous (exampleFourOnePreference i) := by
  intro h
  let diag : exampleFourOneX → I → exampleFourOneX := fun t _ ↦ t
  have hdiag : Continuous diag := continuous_pi fun _ ↦ continuous_id
  let onePt : exampleFourOneX := ⟨1, by norm_num⟩
  let U : Set exampleFourOneX := Subtype.val ⁻¹' Ioo (-1 : ℝ) (5 / 2)
  have hsubU : exampleFourOnePreference i (diag onePt) ⊆ U := fun y hy ↦ by
    rcases mem_exampleFourOnePreference_iff.mp hy with ⟨hlt, _⟩ | ⟨_, hy12⟩
    exacts [(lt_irrefl (1 : ℝ) (hlt i)).elim, ⟨by linarith [hy12.1], by linarith [hy12.2]⟩]
  rcases Metric.mem_nhds_iff.mp (hdiag.continuousAt (h.forall_isOpen (diag onePt) U
    (isOpen_Ioo.preimage continuous_subtype_val) hsubU)) with ⟨δ, hδ, hball⟩
  let r : ℝ := max (3 / 4) (1 - δ / 2)
  have hr_ge : 3 / 4 ≤ r := le_max_left _ _
  have hr_lt : r < 1 := max_lt (by norm_num) (by linarith)
  let tPt : exampleFourOneX := ⟨r, by linarith, by linarith⟩
  have hdist : dist tPt onePt < δ := by
    change |r - 1| < δ; rw [abs_of_neg (by linarith)]; linarith [le_max_right (3 / 4) (1 - δ / 2)]
  have hyP : (⟨2 + r, by linarith, by linarith⟩ : exampleFourOneX) ∈
      exampleFourOnePreference i (diag tPt) := Or.inl ⟨fun _ ↦ hr_lt, by linarith, le_rfl⟩
  linarith [(hball hdist hyP).2]

/-- Whenever $I$ is nonempty, `exampleFourOneBigConstraint` is not upper hemicontinuous. -/
theorem not_upperHemicontinuous_exampleFourOneBigConstraint {I : Type*} [Nonempty I] :
    ¬ UpperHemicontinuous (exampleFourOneBigConstraint (I := I)) := by
  let ⟨i₀⟩ := ‹Nonempty I›
  refine not_upperHemicontinuous_of_diag_zero (U := Subtype.val ⁻¹' Ioo (5 / 2 : ℝ) 5)
    (isOpen_Ioo.preimage continuous_subtype_val) (fun y hy ↦ ?_) (fun t ht0 ht_half hsub ↦ ?_)
  · rcases mem_exampleFourOneBigConstraint_iff.mp hy with ⟨hIoo, _⟩ | ⟨_, ⟨_, hy34⟩ | ⟨hz, _⟩⟩
    exacts [((hIoo i₀).1.false).elim, ⟨by linarith [hy34.1], by linarith [hy34.2]⟩,
      (hz fun _ ↦ rfl).elim]
  · have hone : (⟨1, by norm_num⟩ : exampleFourOneX) ∈
        exampleFourOneBigConstraint (fun _ : I ↦ t) :=
      Or.inl ⟨fun _ ↦ ⟨ht0, ht_half.trans (by norm_num)⟩, by norm_num⟩
    linarith [(hsub hone).1]

/-- Pointwise evaluation of $A_i(x) \cap P_i(x)$ in the discontinuous benchmark economy: equal to
$[3/2, 2]$ on $(0, 1)^I$ when $x_i < 1/2$, $[3/2, 2)$ on $(0, 1)^I$ when $1/2 \le x_i$, and
$\emptyset$ otherwise. -/
lemma exampleFourOneSmallConstraint_inter_preference {I : Type*} (i : I)
    (x : I → exampleFourOneX) :
    exampleFourOneSmallConstraint i x ∩ exampleFourOnePreference i x =
      {y : exampleFourOneX | (∀ j, (x j : ℝ) ∈ Ioo 0 1) ∧
        (((x i : ℝ) < 1 / 2 ∧ (y : ℝ) ∈ Icc (3 / 2) 2) ∨
          (1 / 2 ≤ (x i : ℝ) ∧ (y : ℝ) ∈ Ico (3 / 2) 2))} := by
  ext y
  rw [mem_inter_iff, mem_exampleFourOneSmallConstraint_iff, mem_exampleFourOnePreference_iff,
    mem_ofPred_eq]
  by_cases hIoo : ∀ j, (x j : ℝ) ∈ Ioo 0 1
  · have hlt1 : ∀ j, (x j : ℝ) < 1 := fun j ↦ (hIoo j).2
    have hxi0 : 0 < (x i : ℝ) := (hIoo i).1
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨_, ⟨hh, hyA⟩ | ⟨hh, hyA⟩⟩ | ⟨hn, _⟩, ⟨_, hyP⟩ | ⟨hnP, _⟩⟩
      exacts [⟨hIoo, Or.inl ⟨hh, hyP.1, hyA.2⟩⟩, (hnP hlt1).elim,
        ⟨hIoo, Or.inr ⟨hh, hyP.1, hyA.2⟩⟩, (hnP hlt1).elim, (hn hIoo).elim, (hn hIoo).elim]
    · rintro ⟨_, ⟨hh, hy⟩ | ⟨hh, hy⟩⟩
      exacts [⟨Or.inl ⟨hIoo, Or.inl ⟨hh, by linarith [hy.1], hy.2⟩⟩,
        Or.inl ⟨hlt1, hy.1, by linarith [hy.2]⟩⟩,
        ⟨Or.inl ⟨hIoo, Or.inr ⟨hh, by linarith [hy.1], hy.2⟩⟩,
          Or.inl ⟨hlt1, hy.1, by linarith [hy.2]⟩⟩]
  · refine ⟨?_, fun ⟨h, _⟩ ↦ (hIoo h).elim⟩
    rintro ⟨⟨h, _⟩ | ⟨_, ⟨hz, hy34⟩ | ⟨_, hy0half⟩⟩, ⟨_, hyP⟩ | ⟨_, hy12⟩⟩
    exacts [(hIoo h).elim, (hIoo h).elim, by rw [hz i] at hyP; linarith [hy34.1, hyP.2],
      by linarith [hy34.1, hy12.2], by linarith [hy0half.2, hyP.1],
      by linarith [hy0half.2, hy12.1]]

private lemma exampleFourOne_inter_subset_bigConstraint {I : Type*} (i : I)
    (x : I → exampleFourOneX) :
    exampleFourOneSmallConstraint i x ∩ exampleFourOnePreference i x ⊆
      exampleFourOneBigConstraint x := by
  rw [exampleFourOneSmallConstraint_inter_preference]; rintro y ⟨hIoo, ⟨_, hy⟩ | ⟨_, hy⟩⟩
  exacts [Or.inl ⟨hIoo, by linarith [hy.1], hy.2⟩, Or.inl ⟨hIoo, by linarith [hy.1], hy.2.le⟩]

private lemma nonempty_inter_exampleFourOne_iff {I : Type*} (i : I) (x : I → exampleFourOneX) :
    (exampleFourOneSmallConstraint i x ∩ exampleFourOnePreference i x).Nonempty ↔
      ∀ j, (x j : ℝ) ∈ Ioo 0 1 := by
  rw [exampleFourOneSmallConstraint_inter_preference]
  refine ⟨fun ⟨_, hy⟩ ↦ hy.1, fun hIoo ↦ ⟨⟨3 / 2, by norm_num⟩, hIoo, ?_⟩⟩
  by_cases hh : (x i : ℝ) < 1 / 2
  exacts [Or.inl ⟨hh, by norm_num⟩, Or.inr ⟨le_of_not_gt hh, by norm_num⟩]

/-- On any finite index type $I$, $W_i = \{x \mid A_i(x) \cap P_i(x) \ne \emptyset\} = (0, 1)^I$ is
open in $[0, 4]^I$. -/
lemma isOpen_nonempty_inter_exampleFourOne {I : Type*} [Finite I] (i : I) :
    IsOpen {x : I → exampleFourOneX |
      (exampleFourOneSmallConstraint i x ∩ exampleFourOnePreference i x).Nonempty} := by
  have heq : {x : I → exampleFourOneX |
      (exampleFourOneSmallConstraint i x ∩ exampleFourOnePreference i x).Nonempty} =
      Set.pi univ (fun _ : I ↦ Subtype.val ⁻¹' Ioo (0 : ℝ) 1) := by
    ext x; simp only [mem_ofPred_eq, nonempty_inter_exampleFourOne_iff, mem_univ_pi, mem_preimage]
  rw [heq]; exact isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo.preimage continuous_subtype_val

/-- For every agent $i \in I$ and profile $x \in [0, 4]^I$,
$x_i \notin \overline{A_i \cap P_i}(x)$. -/
lemma notMem_graphAdherence_inter_exampleFourOne {I : Type*} (i : I) (x : I → exampleFourOneX) :
    x i ∉ graphAdherence
      (fun z ↦ exampleFourOneSmallConstraint i z ∩ exampleFourOnePreference i z) x := by
  by_cases hle1 : ∀ j, (x j : ℝ) ≤ 1
  · intro hmem
    have hsub := graphAdherence_subset_of_isClosed (isClosed_Icc.preimage continuous_subtype_val)
      (T := fun z ↦ exampleFourOneSmallConstraint i z ∩ exampleFourOnePreference i z)
      (C := Subtype.val ⁻¹' Icc (3 / 2 : ℝ) 2)
      (fun z y hy ↦ by
        rw [exampleFourOneSmallConstraint_inter_preference] at hy
        rcases hy with ⟨_, ⟨_, hy⟩ | ⟨_, hy⟩⟩; exacts [hy, ⟨hy.1, hy.2.le⟩]) x hmem
    linarith [hle1 i, hsub.1]
  · push Not at hle1; rcases hle1 with ⟨j, hj⟩
    rw [graphAdherence_eq_empty_of_gt_one hj fun z hz ↦ by
      rw [exampleFourOneSmallConstraint_inter_preference]
      exact eq_empty_iff_forall_notMem.mpr fun _ ⟨hIoo, _⟩ ↦ not_lt_of_ge (hIoo j).2.le hz]
    exact notMem_empty _

private lemma graphAdherence_thickenedMap_inter_exampleFourOne_nonempty_convex {I : Type*}
    [Finite I] (i : I) {V : Set ℝ} (hV : IsAbsConvexSymmNhds V) {x : I → exampleFourOneX}
    (hx : (exampleFourOneSmallConstraint i x ∩ exampleFourOnePreference i x).Nonempty) :
    (graphAdherence (thickenedMap exampleFourOneD
      (fun z ↦ exampleFourOneSmallConstraint i z ∩ exampleFourOnePreference i z) V) x).Nonempty ∧
    Convex ℝ (((↑) : exampleFourOneX → ℝ) '' graphAdherence (thickenedMap exampleFourOneD
      (fun z ↦ exampleFourOneSmallConstraint i z ∩ exampleFourOnePreference i z) V) x) := by
  rcases isAbsConvexSymmNhds_iff.mp hV with ⟨hV_open, h0V, hV_conv, _⟩
  let C : Set exampleFourOneX := {y ∈ exampleFourOneD | (y : ℝ) ∈ Icc (3 / 2 : ℝ) 2 + V}
  have hthick_on_W : ∀ z ∈ {w : I → exampleFourOneX |
      (exampleFourOneSmallConstraint i w ∩ exampleFourOnePreference i w).Nonempty},
      thickenedMap exampleFourOneD
        (fun w ↦ exampleFourOneSmallConstraint i w ∩ exampleFourOnePreference i w) V z = C := by
    intro z hz; have hzIoo := (nonempty_inter_exampleFourOne_iff i z).mp hz
    have hsub1 : ((↑) : exampleFourOneX → ℝ) ''
        (exampleFourOneSmallConstraint i z ∩ exampleFourOnePreference i z) ⊆ Icc (3 / 2) 2 := by
      rintro _ ⟨w, hw, rfl⟩; rw [exampleFourOneSmallConstraint_inter_preference] at hw
      rcases hw with ⟨_, ⟨_, hw⟩ | ⟨_, hw⟩⟩; exacts [hw, ⟨hw.1, hw.2.le⟩]
    have hsub2 : Subtype.val ⁻¹' Ico (3 / 2 : ℝ) 2 ⊆
        exampleFourOneSmallConstraint i z ∩ exampleFourOnePreference i z := fun w hw ↦ by
      rw [exampleFourOneSmallConstraint_inter_preference]
      by_cases hh : (z i : ℝ) < 1 / 2
      exacts [⟨hzIoo, Or.inl ⟨hh, hw.1, hw.2.le⟩⟩, ⟨hzIoo, Or.inr ⟨le_of_not_gt hh, hw⟩⟩]
    ext y; rw [mem_thickenedMap_iff]
    exact and_congr_right fun _ ↦ ⟨fun hmem ↦ add_subset_add_right hsub1 hmem,
      fun hmem ↦ Icc_two_add_subset_image_add_of_Ico_subset (by norm_num) (by norm_num)
        hsub2 hV_open hmem⟩
  have hW_eq := graphAdherence_congr_of_isOpen (isOpen_nonempty_inter_exampleFourOne i)
    hthick_on_W hx
  have hcongr : graphAdherence (thickenedMap exampleFourOneD
      (fun z ↦ exampleFourOneSmallConstraint i z ∩ exampleFourOnePreference i z) V) x = closure C :=
    Subset.antisymm
      (hW_eq ▸ graphAdherence_subset_of_isClosed isClosed_closure (fun _ ↦ subset_closure) x)
      (hW_eq ▸ closure_subset_graphAdherence (fun _ ↦ C) x)
  rw [hcongr]
  refine ⟨⟨⟨3 / 2, by norm_num⟩, subset_closure
    ⟨by norm_num, mem_add.mpr ⟨3 / 2, by norm_num, 0, h0V, add_zero _⟩⟩⟩, ?_⟩
  have himg_clos : ((↑) : exampleFourOneX → ℝ) '' closure C =
      closure (((↑) : exampleFourOneX → ℝ) '' C) :=
    Subset.antisymm (image_closure_subset_closure_image continuous_subtype_val)
      (closure_minimal (image_mono subset_closure)
        (isClosed_Icc.isClosedMap_subtype_val _ isClosed_closure))
  have himg_C : ((↑) : exampleFourOneX → ℝ) '' C = Icc 0 2 ∩ (Icc (3 / 2) 2 + V) := by
    ext r; refine ⟨?_, fun ⟨hrD, hrV⟩ ↦ ⟨⟨r, hrD.1, hrD.2.trans (by norm_num)⟩, ⟨hrD, hrV⟩, rfl⟩⟩
    rintro ⟨_, ⟨hyD, hyV⟩, rfl⟩; exact ⟨hyD, hyV⟩
  rw [himg_clos, himg_C]
  exact ((convex_Icc 0 2).inter ((convex_Icc (3 / 2) 2).add hV_conv)).closure

/-- Whenever $I$ is nonempty and $V \subseteq \mathbb{R}$ is an open absolutely convex symmetric
zero neighborhood, $\overline{B_i^V}(x) = [0, 2]$ for every $x \in [0, 4]^I$. -/
lemma graphAdherence_thickenedMap_exampleFourOneBigConstraint {I : Type*} [Nonempty I] {V : Set ℝ}
    (hV : IsAbsConvexSymmNhds V) (x : I → exampleFourOneX) :
    graphAdherence (thickenedMap exampleFourOneD exampleFourOneBigConstraint V) x =
      exampleFourOneD := by
  let ⟨i₀⟩ := ‹Nonempty I›; rcases isAbsConvexSymmNhds_iff.mp hV with ⟨hV_open, h0V, _, _⟩
  have hthick_ne_zero : ∀ {z : I → exampleFourOneX}, (¬ ∀ j, (z j : ℝ) = 0) →
      thickenedMap exampleFourOneD exampleFourOneBigConstraint V z = exampleFourOneD := by
    intro z hz; refine Subset.antisymm (thickenedMap_subset _ _ _ _) fun y hyD ↦ ?_
    have hsub : Subtype.val ⁻¹' Ico (0 : ℝ) 2 ⊆ exampleFourOneBigConstraint z := fun w hw ↦ by
      by_cases hIoo : ∀ j, (z j : ℝ) ∈ Ioo 0 1
      exacts [Or.inl ⟨hIoo, hw.1, hw.2.le⟩, Or.inr ⟨hIoo, Or.inr ⟨hz, hw⟩⟩]
    exact mem_thickenedMap_iff.mpr ⟨hyD, Icc_two_add_subset_image_add_of_Ico_subset le_rfl
      (by norm_num) hsub hV_open (mem_add.mpr ⟨(y : ℝ), hyD, 0, h0V, add_zero _⟩)⟩
  refine Subset.antisymm (graphAdherence_subset_of_isClosed isCompact_exampleFourOneD.isClosed
    (thickenedMap_subset _ _ _) x) fun y hyD ↦ ?_
  by_cases hzero : ∀ j, (x j : ℝ) = 0
  · rw [mem_graphAdherence_iff, mem_closure_iff]; intro O hO hxyO
    let curve : exampleFourOneX → (I → exampleFourOneX) × exampleFourOneX := fun t ↦ (fun _ ↦ t, y)
    have hcurve : Continuous curve := (continuous_pi fun _ ↦ continuous_id).prodMk continuous_const
    let zeroPt : exampleFourOneX := ⟨0, by norm_num⟩
    have hcurve0 : curve zeroPt = (x, y) := Prod.ext (funext fun j ↦ Subtype.ext (hzero j).symm) rfl
    rcases Metric.mem_nhds_iff.mp ((hO.preimage hcurve).mem_nhds
      (show curve zeroPt ∈ O by rwa [hcurve0])) with ⟨δ, hδ, hball⟩
    obtain ⟨tPt, hr_pos, _, hdist⟩ := exists_exampleFourOneX_pos_lt_half_dist hδ
    refine ⟨curve tPt, hball hdist, ?_⟩
    rw [mem_setValuedGraph_iff, hthick_ne_zero fun hj ↦ ne_of_gt hr_pos (hj i₀)]; exact hyD
  · exact subset_graphAdherence _ x (by rwa [hthick_ne_zero hzero])

/-- Both `exampleFourOneBigConstraint` and $(A_i \cap P_i)|_{W_i}$ are almost w-upper
semicontinuous with respect to `exampleFourOneD`. -/
theorem isAlmostWUpperSemicontinuous_exampleFourOne {I : Type*} (i : I) :
    IsAlmostWUpperSemicontinuous exampleFourOneD (fun z : {x : I → exampleFourOneX |
      (exampleFourOneSmallConstraint i x ∩ exampleFourOnePreference i x).Nonempty} ↦
        exampleFourOneSmallConstraint i z.1 ∩ exampleFourOnePreference i z.1) ∧
    IsAlmostWUpperSemicontinuous exampleFourOneD (exampleFourOneBigConstraint (I := I)) :=
  ⟨isAlmostWUpperSemicontinuous_of_isCompact isCompact_exampleFourOneD _,
    isAlmostWUpperSemicontinuous_of_isCompact isCompact_exampleFourOneD _⟩

/-- Whenever $I$ is nonempty, $x^\ast_i = 3/2$ lies in $[0, 2]^I$ and is an equilibrium of
`(exampleFourOneSmallConstraint, exampleFourOnePreference, fun _ ↦ exampleFourOneBigConstraint)`. -/
theorem isAbstractEconomyEquilibrium_exampleFourOne {I : Type*} [Nonempty I] :
    (fun _ : I ↦ (⟨3 / 2, by norm_num⟩ : exampleFourOneX)) ∈
      Set.pi univ (fun _ : I ↦ exampleFourOneD) ∧
    IsAbstractEconomyEquilibrium exampleFourOneSmallConstraint exampleFourOnePreference
      (fun _ ↦ exampleFourOneBigConstraint) (fun _ : I ↦ ⟨3 / 2, by norm_num⟩) := by
  let ⟨i₀⟩ := ‹Nonempty I›; let xStar : I → exampleFourOneX := fun _ ↦ ⟨3 / 2, by norm_num⟩
  have hnotIoo : ¬ ∀ j, (xStar j : ℝ) ∈ Ioo 0 1 := fun hj ↦ by
    have h1 := (hj i₀).2; change (3 / 2 : ℝ) < 1 at h1; norm_num at h1
  have hnz : ¬ ∀ j, (xStar j : ℝ) = 0 := fun hj ↦ by
    have h0 := hj i₀; change (3 / 2 : ℝ) = 0 at h0; norm_num at h0
  refine ⟨fun _ _ ↦ by norm_num, isAbstractEconomyEquilibrium_iff.mpr fun i ↦
    ⟨subset_graphAdherence _ xStar (Or.inr ⟨hnotIoo, Or.inr ⟨hnz, by norm_num⟩⟩), ?_⟩⟩
  rw [exampleFourOneSmallConstraint_inter_preference]
  exact eq_empty_iff_forall_notMem.mpr fun _ ⟨h, _⟩ ↦ hnotIoo h

/-- Multi-agent intended-domain witness on $I = \mathrm{Fin}\,2$: none of $A_i, P_i, B_i$ is upper
hemicontinuous, yet all hypotheses of
`exists_abstractEconomyEquilibrium_of_almostWUpperSemicontinuous` hold and yield an equilibrium in
$[0, 2]^{\mathrm{Fin}\,2}$. -/
theorem exists_abstractEconomyEquilibrium_exampleFourOne_fin_two :
    (∀ i : Fin 2, ¬ UpperHemicontinuous (exampleFourOneSmallConstraint i) ∧
      ¬ UpperHemicontinuous (exampleFourOnePreference i) ∧
      ¬ UpperHemicontinuous (exampleFourOneBigConstraint (I := Fin 2))) ∧
    ∃ xStar ∈ Set.pi univ (fun _ : Fin 2 ↦ exampleFourOneD),
      IsAbstractEconomyEquilibrium exampleFourOneSmallConstraint exampleFourOnePreference
        (fun _ ↦ exampleFourOneBigConstraint) xStar :=
  ⟨fun i ↦ ⟨not_upperHemicontinuous_exampleFourOneSmallConstraint i,
    not_upperHemicontinuous_exampleFourOnePreference i,
    not_upperHemicontinuous_exampleFourOneBigConstraint⟩,
    exists_abstractEconomyEquilibrium_of_almostWUpperSemicontinuous
      (D := fun _ : Fin 2 ↦ exampleFourOneD) (fun _ ↦ nonempty_exampleFourOneD)
      (fun _ ↦ isCompact_exampleFourOneD) (fun _ ↦ convex_image_exampleFourOneD)
      exampleFourOne_inter_subset_bigConstraint isOpen_nonempty_inter_exampleFourOne
      (fun i _ hV _ hx ↦
        (graphAdherence_thickenedMap_inter_exampleFourOne_nonempty_convex i hV hx).1)
      (fun i _ hV _ hx ↦
        (graphAdherence_thickenedMap_inter_exampleFourOne_nonempty_convex i hV hx).2)
      (fun _ _ hV x _ ↦ (graphAdherence_thickenedMap_exampleFourOneBigConstraint hV x).symm ▸
        nonempty_exampleFourOneD)
      (fun _ _ hV x _ ↦ (graphAdherence_thickenedMap_exampleFourOneBigConstraint hV x).symm ▸
        convex_image_exampleFourOneD)
      notMem_graphAdherence_inter_exampleFourOne⟩

/-- Un-repaired global-product branch correspondence
$A_i^{\mathrm{lit}} : [0, 4]^I \to \mathcal{P}([0, 4])$ assigning $[1 - x_i, 2]$ on $(0, 1/2)^I$,
$[1 - x_i, 2)$ on $[1/2, 1)^I$, $[3, 4]$ at $x = 0$, and $[0, 1/2]$ otherwise. -/
@[expose]
def exampleFourOneLiteralSmallConstraint {I : Type*} (i : I) (x : I → exampleFourOneX) :
    Set exampleFourOneX :=
  {y : exampleFourOneX |
    ((∀ j, (x j : ℝ) ∈ Ioo 0 (1 / 2)) ∧ (y : ℝ) ∈ Icc (1 - (x i : ℝ)) 2) ∨
    ((∀ j, (x j : ℝ) ∈ Ico (1 / 2) 1) ∧ (y : ℝ) ∈ Ico (1 - (x i : ℝ)) 2) ∨
    (¬ (∀ j, (x j : ℝ) ∈ Ioo 0 (1 / 2)) ∧ ¬ (∀ j, (x j : ℝ) ∈ Ico (1 / 2) 1) ∧
      (((∀ j, (x j : ℝ) = 0) ∧ (y : ℝ) ∈ Icc 3 4) ∨
        (¬ (∀ j, (x j : ℝ) = 0) ∧ (y : ℝ) ∈ Icc 0 (1 / 2))))}

lemma exampleFourOneLiteralSmallConstraint_def {I : Type*} (i : I) (x : I → exampleFourOneX) :
    exampleFourOneLiteralSmallConstraint i x = {y : exampleFourOneX |
      ((∀ j, (x j : ℝ) ∈ Ioo 0 (1 / 2)) ∧ (y : ℝ) ∈ Icc (1 - (x i : ℝ)) 2) ∨
      ((∀ j, (x j : ℝ) ∈ Ico (1 / 2) 1) ∧ (y : ℝ) ∈ Ico (1 - (x i : ℝ)) 2) ∨
      (¬ (∀ j, (x j : ℝ) ∈ Ioo 0 (1 / 2)) ∧ ¬ (∀ j, (x j : ℝ) ∈ Ico (1 / 2) 1) ∧
        (((∀ j, (x j : ℝ) = 0) ∧ (y : ℝ) ∈ Icc 3 4) ∨
          (¬ (∀ j, (x j : ℝ) = 0) ∧ (y : ℝ) ∈ Icc 0 (1 / 2))))} := rfl

@[simp, grind =] lemma mem_exampleFourOneLiteralSmallConstraint_iff {I : Type*} {i : I}
    {x : I → exampleFourOneX} {y : exampleFourOneX} :
    y ∈ exampleFourOneLiteralSmallConstraint i x ↔
      ((∀ j, (x j : ℝ) ∈ Ioo 0 (1 / 2)) ∧ (y : ℝ) ∈ Icc (1 - (x i : ℝ)) 2) ∨
      ((∀ j, (x j : ℝ) ∈ Ico (1 / 2) 1) ∧ (y : ℝ) ∈ Ico (1 - (x i : ℝ)) 2) ∨
      (¬ (∀ j, (x j : ℝ) ∈ Ioo 0 (1 / 2)) ∧ ¬ (∀ j, (x j : ℝ) ∈ Ico (1 / 2) 1) ∧
        (((∀ j, (x j : ℝ) = 0) ∧ (y : ℝ) ∈ Icc 3 4) ∨
          (¬ (∀ j, (x j : ℝ) = 0) ∧ (y : ℝ) ∈ Icc 0 (1 / 2)))) := Iff.rfl

/-- On $I = \mathrm{Fin}\,2$, the nonemptiness locus
$\{x \in [0, 4]^2 \mid A_i^{\mathrm{lit}}(x) \cap P_i(x) \ne \emptyset\}$ of
`exampleFourOneLiteralSmallConstraint` and `exampleFourOnePreference` differs from $(0, 1)^2$ and
is not open in $[0, 4]^2$. -/
theorem not_isOpen_nonempty_inter_exampleFourOneLiteral_fin_two (i : Fin 2) :
    {x : Fin 2 → exampleFourOneX |
      (exampleFourOneLiteralSmallConstraint i x ∩ exampleFourOnePreference i x).Nonempty} ≠
      Set.pi univ (fun _ : Fin 2 ↦ Subtype.val ⁻¹' Ioo (0 : ℝ) 1) ∧
    ¬ IsOpen {x : Fin 2 → exampleFourOneX |
      (exampleFourOneLiteralSmallConstraint i x ∩ exampleFourOnePreference i x).Nonempty} := by
  have hnotMem : ∀ {z : Fin 2 → exampleFourOneX}, 1 / 2 ≤ (z 1 : ℝ) → (z 0 : ℝ) < 1 / 2 →
      0 < (z 1 : ℝ) →
      ¬ (exampleFourOneLiteralSmallConstraint i z ∩ exampleFourOnePreference i z).Nonempty := by
    rintro z hz1 hz0 hz1pos ⟨y, hyA, hyP⟩
    have hy_ge : 1 ≤ (y : ℝ) := by
      rcases mem_exampleFourOnePreference_iff.mp hyP with ⟨_, hy⟩ | ⟨_, hy⟩ <;> linarith [hy.1]
    rcases mem_exampleFourOneLiteralSmallConstraint_iff.mp hyA with
      ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, _, ⟨hz, _⟩ | ⟨_, hy⟩⟩
    exacts [by linarith [(h1 1).2], by linarith [(h2 0).1], by linarith [hz 1], by linarith [hy.2]]
  refine ⟨fun heq ↦ ?_, fun hOpen ↦ ?_⟩
  · let xMix : Fin 2 → exampleFourOneX := ![⟨1 / 4, by norm_num⟩, ⟨3 / 4, by norm_num⟩]
    have hxMix_pi : xMix ∈ Set.pi univ (fun _ : Fin 2 ↦ Subtype.val ⁻¹' Ioo (0 : ℝ) 1) := by
      intro j _; fin_cases j <;> norm_num [xMix]
    have hxMix_W : xMix ∈ {x : Fin 2 → exampleFourOneX |
        (exampleFourOneLiteralSmallConstraint i x ∩ exampleFourOnePreference i x).Nonempty} := by
      rwa [heq]
    exact hnotMem (z := xMix) (by norm_num [xMix]) (by norm_num [xMix]) (by norm_num [xMix]) hxMix_W
  · let xHalf : Fin 2 → exampleFourOneX := fun _ ↦ ⟨1 / 2, by norm_num⟩
    have hxHalf : xHalf ∈ {x : Fin 2 → exampleFourOneX |
        (exampleFourOneLiteralSmallConstraint i x ∩ exampleFourOnePreference i x).Nonempty} :=
      ⟨⟨3 / 2, by norm_num⟩, Or.inr (Or.inl ⟨fun _ ↦ by norm_num [xHalf], by norm_num [xHalf]⟩),
        Or.inl ⟨fun _ ↦ by norm_num [xHalf], by norm_num [xHalf]⟩⟩
    rcases Metric.mem_nhds_iff.mp (hOpen.mem_nhds hxHalf) with ⟨δ, hδ, hball⟩
    let r : ℝ := min (1 / 4) (δ / 2)
    have hr_pos : 0 < r := lt_min (by norm_num) (half_pos hδ)
    have hr_le : r ≤ 1 / 4 := min_le_left _ _
    let x' : Fin 2 → exampleFourOneX :=
      ![⟨1 / 2 - r, by linarith, by linarith⟩, ⟨1 / 2 + r, by linarith, by linarith⟩]
    have hdist : dist x' xHalf < δ := (dist_pi_lt_iff hδ).mpr fun j ↦ by
      fin_cases j
      · change |(1 / 2 - r) - 1 / 2| < δ
        rw [show (1 / 2 - r) - 1 / 2 = -r by ring, abs_neg, abs_of_pos hr_pos]
        exact (min_le_right _ _).trans_lt (half_lt_self hδ)
      · change |(1 / 2 + r) - 1 / 2| < δ
        rw [show (1 / 2 + r) - 1 / 2 = r by ring, abs_of_pos hr_pos]
        exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    exact hnotMem (z := x') (by change 1 / 2 ≤ 1 / 2 + r; linarith)
      (by change 1 / 2 - r < 1 / 2; linarith) (by change 0 < 1 / 2 + r; linarith) (hball hdist)
end DiscontinuousBenchmarkEconomy

/-! ### Dual-Thickening Equilibrium Theorem, Global-Hypothesis Disproof, and Multi-Agent Witness -/

section DualThickenedTheorems

variable {I : Type*} {E : I → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
  [∀ i, TopologicalSpace (E i)] [∀ i, IsTopologicalAddGroup (E i)] [∀ i, ContinuousSMul ℝ (E i)]
  [∀ i, LocallyConvexSpace ℝ (E i)] [∀ i, T2Space (E i)] {X : ∀ i, Set (E i)} {D : ∀ i, Set (X i)}

/-- On any nonempty agent set $I$ with Hausdorff locally convex spaces $E_i$ and nonempty compact
subsets $D_i \subseteq X_i$ having convex images in $E_i$, unrestricted nonemptiness and convexity
of $\overline{T_{i, V_i}}(x)$ on $\prod_j X_j$ for all open absolutely convex symmetric zero
neighborhoods $V_i$ is incompatible with $x_i \notin \overline{P_i}(x)$ on $\prod_j X_j$. -/
theorem not_forall_nonempty_convex_dualThickenedSubMap_of_irrefl [Nonempty I]
    (hD_ne : ∀ i, (D i).Nonempty) (hD_cpt : ∀ i, IsCompact (D i))
    (hD_conv : ∀ i, Convex ℝ (((↑) : X i → E i) '' D i)) (A P : ∀ i, (∀ j, X j) → Set (X i))
    (h_irrefl : ∀ i (x : ∀ j, X j), x i ∉ graphAdherence (P i) x) :
    ¬ (∀ i (V : Set (E i)), IsAbsConvexSymmNhds V → ∀ x : ∀ j, X j,
        (graphAdherence (dualThickenedSubMap (D i) (A i) (P i) V) x).Nonempty ∧
        Convex ℝ (((↑) : X i → E i) ''
          graphAdherence (dualThickenedSubMap (D i) (A i) (P i) V) x)) := by
  let ⟨i₀⟩ := ‹Nonempty I›; intro hT
  obtain ⟨xStar, _, hxStar_fp⟩ := exists_fixedPt_pi_of_forall_upperHemicontinuous hD_ne hD_cpt
    hD_conv
    (fun i ↦ upperHemicontinuous_graphAdherence_of_subset_isCompact (hD_cpt i)
      (dualThickenedSubMap_subset (D i) (A i) (P i) univ))
    (fun i x _ ↦ isClosed_graphAdherence _ x)
    (fun i x _ ↦ graphAdherence_subset_of_isClosed (hD_cpt i).isClosed
      (dualThickenedSubMap_subset _ _ _ _) x)
    (fun i x _ ↦ (hT i univ isAbsConvexSymmNhds_univ x).1)
    (fun i x _ ↦ (hT i univ isAbsConvexSymmNhds_univ x).2)
  refine h_irrefl i₀ xStar (graphAdherence_mono (fun z ↦ ?_) xStar (hxStar_fp i₀))
  rw [dualThickenedSubMap_eq_thickenedMap_inter]; exact inter_subset_right

/-- Repaired dual-thickening equilibrium existence theorem in Hausdorff locally convex real
topological vector spaces: if each $D_i \subseteq X_i \subseteq E_i$ is nonempty and compact with
convex image in $E_i$, $P_i(x) \subseteq D_i$, $A_i(x) \cap P_i(x) \subseteq B_i(x)$, $W_i = \{x
\mid A_i(x) \cap P_i(x) \ne \emptyset\}$ is open, $\overline{B_i^{V_i}}(x)$ is nonempty and convex
on $\prod_j D_j$ and $\overline{T_{i, V_i}}(x)$ is convex on $W_i$ for every open absolutely convex
symmetric zero neighborhood $V_i$, and $x_i \notin \overline{P_i}(x)$, then there exists an
equilibrium $x^\ast \in \prod_{i \in I} D_i$ of $(A_i, P_i, B_i)_{i \in I}$. -/
theorem exists_abstractEconomyEquilibrium_of_dualAlmostWUpperSemicontinuous
    {A P B : ∀ i, (∀ j, X j) → Set (X i)} (hD_ne : ∀ i, (D i).Nonempty)
    (hD_cpt : ∀ i, IsCompact (D i)) (hD_conv : ∀ i, Convex ℝ (((↑) : X i → E i) '' D i))
    (hPD : ∀ i x, P i x ⊆ D i) (hAPB : ∀ i x, A i x ∩ P i x ⊆ B i x)
    (hW_open : ∀ i, IsOpen {x : ∀ j, X j | (A i x ∩ P i x).Nonempty})
    (hB_ne : ∀ i (V : Set (E i)), IsAbsConvexSymmNhds V →
      ∀ x ∈ Set.pi univ D, (graphAdherence (thickenedMap (D i) (B i) V) x).Nonempty)
    (hB_conv : ∀ i (V : Set (E i)), IsAbsConvexSymmNhds V → ∀ x ∈ Set.pi univ D,
      Convex ℝ (((↑) : X i → E i) '' graphAdherence (thickenedMap (D i) (B i) V) x))
    (hT_conv : ∀ i (V : Set (E i)), IsAbsConvexSymmNhds V → ∀ x : ∀ j, X j,
      (A i x ∩ P i x).Nonempty → Convex ℝ (((↑) : X i → E i) ''
        graphAdherence (dualThickenedSubMap (D i) (A i) (P i) V) x))
    (h_irrefl : ∀ i (x : ∀ j, X j), x i ∉ graphAdherence (P i) x) :
    ∃ xStar ∈ Set.pi univ D, IsAbstractEconomyEquilibrium A P B xStar := by
  obtain ⟨xStar, hxStar_D, hVsys⟩ := exists_mem_pi_forall_isAbsConvexSymmNhds hD_cpt
    (Φ := fun i Vi x ↦ x i ∈ graphAdherence (thickenedMap (D i) (B i) Vi) x ∧
      ¬ (A i x ∩ P i x).Nonempty)
    (fun i _ _ ↦ (isClosed_pi_mem_graphAdherence D i _).inter
      ((hW_open i).isClosed_compl.preimage continuous_subtype_val))
    (fun i _ _ hsub x hx ↦ ⟨graphAdherence_mono (thickenedMap_mono_nhds hsub) x hx.1, hx.2⟩)
    (fun V ↦ by
      obtain ⟨xV, hxV_D, hxV⟩ := exists_fixedPt_pi_piecewise hD_ne hD_cpt hD_conv hW_open
        (F₁ := fun i x ↦ graphAdherence (dualThickenedSubMap (D i) (A i) (P i) (V i).1) x ∩
          graphAdherence (thickenedMap (D i) (B i) (V i).1) x)
        (F₂ := fun i x ↦ graphAdherence (thickenedMap (D i) (B i) (V i).1) x)
        (fun i ↦ upperHemicontinuous_graphAdherence_inter_of_subset_isCompact (hD_cpt i)
          (thickenedMap_subset _ _ _))
        (fun i ↦ upperHemicontinuous_graphAdherence_of_subset_isCompact (hD_cpt i)
          (thickenedMap_subset _ _ _))
        (fun _ x ↦ (isClosed_graphAdherence _ x).inter (isClosed_graphAdherence _ x))
        (fun _ x ↦ isClosed_graphAdherence _ x)
        (fun i x ↦ graphAdherence_subset_of_isClosed (hD_cpt i).isClosed
          (thickenedMap_subset _ _ _) x) (fun _ _ _ ↦ inter_subset_right)
        (fun i x _ ⟨y, hyA, hyP⟩ ↦ by
          have hyD : y ∈ D i := hPD i x hyP
          have h0V : (0 : E i) ∈ (V i).1 := (isAbsConvexSymmNhds_iff.mp (V i).2).2.1
          exact ⟨y, subset_graphAdherence _ x (mem_dualThickenedSubMap_iff.mpr
            ⟨hyD, mem_add.mpr ⟨(y : E i), ⟨y, hyA, rfl⟩, 0, h0V, add_zero _⟩, hyP⟩),
            subset_graphAdherence _ x (mem_thickenedMap_iff.mpr
              ⟨hyD, mem_add.mpr ⟨(y : E i), ⟨y, hAPB i x ⟨hyA, hyP⟩, rfl⟩, 0, h0V, add_zero _⟩⟩)⟩)
        (fun i x hx hne ↦ image_inter Subtype.val_injective ▸
          (hT_conv i (V i).1 (V i).2 x hne).inter (hB_conv i (V i).1 (V i).2 x hx))
        (fun i x hx ↦ hB_ne i (V i).1 (V i).2 x hx) (fun i x hx ↦ hB_conv i (V i).1 (V i).2 x hx)
      refine ⟨xV, hxV_D, fun i ↦ ⟨(hxV i).1, fun hne ↦ ?_⟩⟩
      refine h_irrefl i xV (graphAdherence_mono (fun z ↦ ?_) xV ((hxV i).2 hne).1)
      rw [dualThickenedSubMap_eq_thickenedMap_inter]; exact inter_subset_right)
  exact ⟨xStar, hxStar_D, isAbstractEconomyEquilibrium_iff.mpr fun i ↦
    ⟨iInter_graphAdherence_thickenedMap_isAbsConvexSymmNhds_subset (D := D i) xStar
      (mem_iInter₂.mpr fun Vi hVi ↦ (hVsys i Vi hVi).1),
      not_nonempty_iff_eq_empty.mp (hVsys i univ isAbsConvexSymmNhds_univ).2⟩⟩
end DualThickenedTheorems

section DualThickenedWitness

/-- Preference correspondence $P_i : [0, 4]^I \to \mathcal{P}([0, 4])$ for the dual-thickening
benchmark economy, valued in $[0, 2]$: equal to $\{3/2\}$ on $[0, 1)^I$ when $x_i = 0$, $[3/2, 2]$
on $[0, 1)^I$ when $x_i \ne 0$, and $\emptyset$ otherwise. -/
@[expose]
def exampleFourTwoPreference {I : Type*} (i : I) (x : I → exampleFourOneX) :
    Set exampleFourOneX :=
  {y : exampleFourOneX | (∀ j, (x j : ℝ) < 1) ∧
    (((x i : ℝ) = 0 ∧ (y : ℝ) = 3 / 2) ∨ ((x i : ℝ) ≠ 0 ∧ (y : ℝ) ∈ Icc (3 / 2) 2))}

lemma exampleFourTwoPreference_def {I : Type*} (i : I) (x : I → exampleFourOneX) :
    exampleFourTwoPreference i x = {y : exampleFourOneX | (∀ j, (x j : ℝ) < 1) ∧
      (((x i : ℝ) = 0 ∧ (y : ℝ) = 3 / 2) ∨ ((x i : ℝ) ≠ 0 ∧ (y : ℝ) ∈ Icc (3 / 2) 2))} := rfl

@[simp, grind =] lemma mem_exampleFourTwoPreference_iff {I : Type*} {i : I}
    {x : I → exampleFourOneX} {y : exampleFourOneX} :
    y ∈ exampleFourTwoPreference i x ↔ (∀ j, (x j : ℝ) < 1) ∧
      (((x i : ℝ) = 0 ∧ (y : ℝ) = 3 / 2) ∨ ((x i : ℝ) ≠ 0 ∧ (y : ℝ) ∈ Icc (3 / 2) 2)) := Iff.rfl

/-- For every agent $i \in I$, `exampleFourTwoPreference i` is not upper hemicontinuous. -/
theorem not_upperHemicontinuous_exampleFourTwoPreference {I : Type*} (i : I) :
    ¬ UpperHemicontinuous (exampleFourTwoPreference i) := by
  refine not_upperHemicontinuous_of_diag_zero (U := Subtype.val ⁻¹' Ioo (1 : ℝ) (7 / 4))
    (isOpen_Ioo.preimage continuous_subtype_val) (fun y hy ↦ ?_) (fun t ht0 ht_half hsub ↦ ?_)
  · rcases (mem_exampleFourTwoPreference_iff.mp hy).2 with ⟨_, hy32⟩ | ⟨hne, _⟩
    exacts [by change (y : ℝ) ∈ Ioo (1 : ℝ) (7 / 4); rw [hy32]; norm_num, (hne rfl).elim]
  · have htwo : (⟨2, by norm_num⟩ : exampleFourOneX) ∈
        exampleFourTwoPreference i (fun _ ↦ t) :=
      ⟨fun _ ↦ ht_half.trans (by norm_num), Or.inr ⟨ne_of_gt ht0, by norm_num⟩⟩
    linarith [(hsub htwo).2]

private lemma exampleFourTwoPreference_subset_exampleFourOneD {I : Type*} (i : I)
    (x : I → exampleFourOneX) :
    exampleFourTwoPreference i x ⊆ Subtype.val ⁻¹' Icc (3 / 2 : ℝ) 2 ∧
      exampleFourTwoPreference i x ⊆ exampleFourOneD := by
  have hsub : exampleFourTwoPreference i x ⊆ Subtype.val ⁻¹' Icc (3 / 2 : ℝ) 2 := by
    rintro y ⟨_, ⟨_, hy32⟩ | ⟨_, hy⟩⟩
    exacts [by change (y : ℝ) ∈ Icc (3 / 2 : ℝ) 2; rw [hy32]; norm_num, hy]
  exact ⟨hsub, fun y hy ↦ ⟨by linarith [(hsub hy).1], (hsub hy).2⟩⟩

private lemma exampleFourOneSmallConstraint_inter_exampleFourTwoPreference {I : Type*} (i : I)
    (x : I → exampleFourOneX) :
    exampleFourOneSmallConstraint i x ∩ exampleFourTwoPreference i x =
      exampleFourOneSmallConstraint i x ∩ exampleFourOnePreference i x := by
  rw [exampleFourOneSmallConstraint_inter_preference]; ext y
  rw [mem_inter_iff, mem_exampleFourOneSmallConstraint_iff, mem_exampleFourTwoPreference_iff,
    mem_ofPred_eq]
  by_cases hIoo : ∀ j, (x j : ℝ) ∈ Ioo 0 1
  · have hlt1 : ∀ j, (x j : ℝ) < 1 := fun j ↦ (hIoo j).2
    have hxi0 : 0 < (x i : ℝ) := (hIoo i).1
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨_, ⟨hh, hyA⟩ | ⟨hh, hyA⟩⟩ | ⟨hn, _⟩, _, ⟨h0, _⟩ | ⟨_, hyP⟩⟩
      exacts [(ne_of_gt hxi0 h0).elim, ⟨hIoo, Or.inl ⟨hh, hyP.1, hyA.2⟩⟩,
        (ne_of_gt hxi0 h0).elim, ⟨hIoo, Or.inr ⟨hh, hyP.1, hyA.2⟩⟩, (hn hIoo).elim, (hn hIoo).elim]
    · rintro ⟨_, ⟨hh, hy⟩ | ⟨hh, hy⟩⟩
      exacts [⟨Or.inl ⟨hIoo, Or.inl ⟨hh, by linarith [hy.1], hy.2⟩⟩,
        hlt1, Or.inr ⟨ne_of_gt hxi0, hy⟩⟩,
        ⟨Or.inl ⟨hIoo, Or.inr ⟨hh, by linarith [hy.1], hy.2⟩⟩,
          hlt1, Or.inr ⟨ne_of_gt hxi0, hy.1, hy.2.le⟩⟩]
  · refine ⟨?_, fun ⟨h, _⟩ ↦ (hIoo h).elim⟩
    rintro ⟨hyA, hyP⟩
    have hy32 := (exampleFourTwoPreference_subset_exampleFourOneD i x).1 hyP
    rcases hyA with ⟨h, _⟩ | ⟨_, ⟨_, hy34⟩ | ⟨_, hy0half⟩⟩
    exacts [(hIoo h).elim, by linarith [hy34.1, hy32.2], by linarith [hy0half.2, hy32.1]]

/-- Global graph-adherence irreflexivity $x_i \notin \overline{P_i}(x)$ for
`exampleFourTwoPreference` on $[0, 4]^I$. -/
lemma notMem_graphAdherence_exampleFourTwoPreference {I : Type*} (i : I)
    (x : I → exampleFourOneX) : x i ∉ graphAdherence (exampleFourTwoPreference i) x := by
  by_cases hle1 : ∀ j, (x j : ℝ) ≤ 1
  · intro hmem
    linarith [hle1 i, (graphAdherence_subset_of_isClosed
      (isClosed_Icc.preimage continuous_subtype_val)
      (fun z ↦ (exampleFourTwoPreference_subset_exampleFourOneD i z).1) x hmem).1]
  · push Not at hle1; rcases hle1 with ⟨j, hj⟩
    rw [graphAdherence_eq_empty_of_gt_one (S := exampleFourTwoPreference i) hj fun _ hz ↦
      eq_empty_iff_forall_notMem.mpr fun _ ⟨hlt, _⟩ ↦ not_lt_of_ge (hlt j).le hz]
    exact notMem_empty _

private lemma dualThickenedSubMap_exampleFourTwo_on_W {I : Type*} (i : I) {V : Set ℝ}
    (hV_open : IsOpen V) (h0V : (0 : ℝ) ∈ V) {z : I → exampleFourOneX}
    (hz : ∀ j, (z j : ℝ) ∈ Ioo 0 1) :
    dualThickenedSubMap exampleFourOneD (exampleFourOneSmallConstraint i)
      (exampleFourTwoPreference i) V z = Subtype.val ⁻¹' Icc (3 / 2 : ℝ) 2 := by
  refine Subset.antisymm (fun y hy ↦ (exampleFourTwoPreference_subset_exampleFourOneD i z).1
    (mem_dualThickenedSubMap_iff.mp hy).2.2) fun y hy ↦ ?_
  have hz_pos : 0 < (z i : ℝ) := (hz i).1
  have hsubA : Subtype.val ⁻¹' Ico (1 : ℝ) 2 ⊆ exampleFourOneSmallConstraint i z := fun w hw ↦ by
    by_cases hh : (z i : ℝ) < 1 / 2
    exacts [Or.inl ⟨hz, Or.inl ⟨hh, by linarith [hw.1], hw.2.le⟩⟩,
      Or.inl ⟨hz, Or.inr ⟨le_of_not_gt hh, by linarith [hw.1], hw.2⟩⟩]
  exact mem_dualThickenedSubMap_iff.mpr ⟨⟨by linarith [hy.1], hy.2⟩,
    Icc_two_add_subset_image_add_of_Ico_subset zero_le_one one_lt_two hsubA hV_open
      (mem_add.mpr ⟨(y : ℝ), ⟨by linarith [hy.1], hy.2⟩, 0, h0V, add_zero _⟩),
    ⟨fun j ↦ (hz j).2, Or.inr ⟨ne_of_gt hz_pos, hy⟩⟩⟩

/-- On any finite index type $I$, for every open absolutely convex symmetric zero neighborhood
$V \subseteq \mathbb{R}$ and every $x \in W_i$, $\overline{T_{i, V}}(x) = [3/2, 2]$. -/
lemma graphAdherence_dualThickenedSubMap_exampleFourTwo {I : Type*} [Finite I] (i : I) {V : Set ℝ}
    (hV : IsAbsConvexSymmNhds V) {x : I → exampleFourOneX}
    (hx : (exampleFourOneSmallConstraint i x ∩ exampleFourTwoPreference i x).Nonempty) :
    graphAdherence (dualThickenedSubMap exampleFourOneD (exampleFourOneSmallConstraint i)
      (exampleFourTwoPreference i) V) x = Subtype.val ⁻¹' Icc (3 / 2 : ℝ) 2 := by
  rcases isAbsConvexSymmNhds_iff.mp hV with ⟨hV_open, h0V, _, _⟩
  rw [exampleFourOneSmallConstraint_inter_exampleFourTwoPreference] at hx
  rw [graphAdherence_congr_of_isOpen (isOpen_nonempty_inter_exampleFourOne i)
    (T := fun _ ↦ Subtype.val ⁻¹' Icc (3 / 2 : ℝ) 2)
    (fun z hz ↦ dualThickenedSubMap_exampleFourTwo_on_W i hV_open h0V
      ((nonempty_inter_exampleFourOne_iff i z).mp hz)) hx]
  exact graphAdherence_const_of_isClosed (isClosed_Icc.preimage continuous_subtype_val) x

/-- Whenever $I$ is nonempty, at $x = (2, \dots, 2) \in [0, 2]^I$ outside $\overline{W_i}$,
$\overline{T_{i, V}}(x) = \emptyset$ for every $V \subseteq \mathbb{R}$. -/
lemma graphAdherence_dualThickenedSubMap_exampleFourTwo_two_empty {I : Type*} [Nonempty I]
    (i : I) (V : Set ℝ) :
    graphAdherence (dualThickenedSubMap exampleFourOneD (exampleFourOneSmallConstraint i)
      (exampleFourTwoPreference i) V) (fun _ : I ↦ (⟨2, by norm_num⟩ : exampleFourOneX)) = ∅ := by
  let ⟨i₀⟩ := ‹Nonempty I›
  exact graphAdherence_eq_empty_of_gt_one (j := i₀) (by change (1 : ℝ) < 2; norm_num) fun _ hz ↦
    eq_empty_iff_forall_notMem.mpr fun _ hy ↦
      not_lt_of_ge ((mem_dualThickenedSubMap_iff.mp hy).2.2.1 i₀).le hz

/-- On $\overline{W_i}$, `(exampleFourOneSmallConstraint i, exampleFourTwoPreference i)` is dual
almost w-upper semicontinuous with respect to `exampleFourOneD`. -/
theorem isDualAlmostWUpperSemicontinuous_exampleFourTwo {I : Type*} (i : I) :
    IsDualAlmostWUpperSemicontinuous exampleFourOneD
      (fun z : closure {x : I → exampleFourOneX |
          (exampleFourOneSmallConstraint i x ∩ exampleFourTwoPreference i x).Nonempty} ↦
        exampleFourOneSmallConstraint i z.1)
      (fun z ↦ exampleFourTwoPreference i z.1) := by
  let W := {x : I → exampleFourOneX |
    (exampleFourOneSmallConstraint i x ∩ exampleFourTwoPreference i x).Nonempty}
  let K : Set exampleFourOneD := {d | ((d : exampleFourOneX) : ℝ) ∈ Icc (3 / 2 : ℝ) 2}
  have hK_closed : IsClosed K :=
    isClosed_Icc.preimage (continuous_subtype_val.comp continuous_subtype_val)
  refine isDualAlmostWUpperSemicontinuous_iff.mpr
    ⟨{V : Set ℝ | IsOpenSymmNhdsZero V}, hasBasis_isOpenSymmNhdsZero, fun _ hV ↦ hV, fun V hV ↦ ?_⟩
  rcases isOpenSymmNhdsZero_iff.mp hV with ⟨hV_open, h0V, _⟩
  have hconst : graphAdherence
      (dualThickenedMap exampleFourOneD (fun z : closure W ↦ exampleFourOneSmallConstraint i z.1)
        (fun z : closure W ↦ exampleFourTwoPreference i z.1) V) = fun _ ↦ K := by
    funext z; refine Subset.antisymm (graphAdherence_subset_of_isClosed hK_closed
      (fun w d hd ↦ (exampleFourTwoPreference_subset_exampleFourOneD i w.1).1
        (mem_dualThickenedMap_iff.mp hd).2) z) fun d hdK ↦ ?_
    rw [mem_graphAdherence_iff, mem_closure_iff]; intro O hO hzdO
    let emb : closure W → closure W × exampleFourOneD := fun w ↦ (w, d)
    have hemb : Continuous emb := continuous_id.prodMk continuous_const
    rcases isOpen_induced_iff.mp (hO.preimage hemb) with ⟨U, hU_open, hU_eq⟩
    rcases mem_closure_iff.mp z.2 U hU_open (by change z ∈ Subtype.val ⁻¹' U; rwa [hU_eq]) with
      ⟨x', hx'U, hx'W⟩
    let w' : closure W := ⟨x', subset_closure hx'W⟩
    have hx'Ioo : ∀ j, (x' j : ℝ) ∈ Ioo 0 1 := by
      rwa [← nonempty_inter_exampleFourOne_iff i x',
        ← exampleFourOneSmallConstraint_inter_exampleFourTwoPreference]
    have hdSub : (d : exampleFourOneX) ∈ dualThickenedSubMap exampleFourOneD
        (exampleFourOneSmallConstraint i) (exampleFourTwoPreference i) V x' := by
      rwa [dualThickenedSubMap_exampleFourTwo_on_W i hV_open h0V hx'Ioo]
    rcases mem_dualThickenedSubMap_iff.mp hdSub with ⟨_, hdAdd, hdP⟩
    exact ⟨(w', d), by change w' ∈ emb ⁻¹' O; rwa [← hU_eq],
      mem_dualThickenedMap_iff.mpr ⟨hdAdd, hdP⟩⟩
  rw [hconst]; exact LowerHemicontinuous.const

/-- Whenever $I$ is nonempty, $x^\ast_i = 3/2$ lies in $[0, 2]^I$ and is an equilibrium of
`(exampleFourOneSmallConstraint, exampleFourTwoPreference, fun _ ↦ exampleFourOneBigConstraint)`. -/
theorem isAbstractEconomyEquilibrium_exampleFourTwo {I : Type*} [Nonempty I] :
    (fun _ : I ↦ (⟨3 / 2, by norm_num⟩ : exampleFourOneX)) ∈
      Set.pi univ (fun _ : I ↦ exampleFourOneD) ∧
    IsAbstractEconomyEquilibrium exampleFourOneSmallConstraint exampleFourTwoPreference
      (fun _ ↦ exampleFourOneBigConstraint) (fun _ : I ↦ ⟨3 / 2, by norm_num⟩) := by
  obtain ⟨hxD, heq⟩ := isAbstractEconomyEquilibrium_exampleFourOne (I := I)
  refine ⟨hxD, isAbstractEconomyEquilibrium_iff.mpr fun i ↦ ⟨heq.mem_graphAdherence i, ?_⟩⟩
  rw [exampleFourOneSmallConstraint_inter_exampleFourTwoPreference]; exact heq.inter_eq_empty i

/-- Multi-agent intended-domain witness on $I = \mathrm{Fin}\,2$ for
`exists_abstractEconomyEquilibrium_of_dualAlmostWUpperSemicontinuous`: none of $A_i, P_i, B_i$ is
upper hemicontinuous, $(A_i, P_i)$ is dual almost w-upper semicontinuous on $\overline{W_i}$,
$\overline{T_{i, V}}(2, 2) = \emptyset$, and all hypotheses hold to yield an equilibrium. -/
theorem exists_abstractEconomyEquilibrium_exampleFourTwo_fin_two :
    (∀ i : Fin 2, ¬ UpperHemicontinuous (exampleFourOneSmallConstraint i) ∧
      ¬ UpperHemicontinuous (exampleFourTwoPreference i) ∧
      ¬ UpperHemicontinuous (exampleFourOneBigConstraint (I := Fin 2)) ∧
      IsDualAlmostWUpperSemicontinuous exampleFourOneD (fun z : closure {x : Fin 2 → exampleFourOneX
        | (exampleFourOneSmallConstraint i x ∩ exampleFourTwoPreference i x).Nonempty} ↦
          exampleFourOneSmallConstraint i z.1) (fun z ↦ exampleFourTwoPreference i z.1) ∧
      graphAdherence (dualThickenedSubMap exampleFourOneD (exampleFourOneSmallConstraint i)
        (exampleFourTwoPreference i) (Ioo (-1 / 4 : ℝ) (1 / 4)))
        (fun _ : Fin 2 ↦ (⟨2, by norm_num⟩ : exampleFourOneX)) = ∅) ∧
    ∃ xStar ∈ Set.pi univ (fun _ : Fin 2 ↦ exampleFourOneD),
      IsAbstractEconomyEquilibrium exampleFourOneSmallConstraint exampleFourTwoPreference
        (fun _ ↦ exampleFourOneBigConstraint) xStar := by
  refine ⟨fun i ↦ ⟨not_upperHemicontinuous_exampleFourOneSmallConstraint i,
    not_upperHemicontinuous_exampleFourTwoPreference i,
    not_upperHemicontinuous_exampleFourOneBigConstraint,
    isDualAlmostWUpperSemicontinuous_exampleFourTwo i,
    graphAdherence_dualThickenedSubMap_exampleFourTwo_two_empty i _⟩,
    exists_abstractEconomyEquilibrium_of_dualAlmostWUpperSemicontinuous
      (D := fun _ : Fin 2 ↦ exampleFourOneD) (fun _ ↦ nonempty_exampleFourOneD)
      (fun _ ↦ isCompact_exampleFourOneD) (fun _ ↦ convex_image_exampleFourOneD)
      (fun i x ↦ (exampleFourTwoPreference_subset_exampleFourOneD i x).2)
      (fun i x ↦ (exampleFourOneSmallConstraint_inter_exampleFourTwoPreference i x).symm ▸
        exampleFourOne_inter_subset_bigConstraint i x)
      (fun i ↦ by
        simp_rw [exampleFourOneSmallConstraint_inter_exampleFourTwoPreference]
        exact isOpen_nonempty_inter_exampleFourOne i)
      (fun _ _ hV x _ ↦ (graphAdherence_thickenedMap_exampleFourOneBigConstraint hV x).symm ▸
        nonempty_exampleFourOneD)
      (fun _ _ hV x _ ↦ (graphAdherence_thickenedMap_exampleFourOneBigConstraint hV x).symm ▸
        convex_image_exampleFourOneD)
      (fun i _ hV _ hx ↦ ?_) notMem_graphAdherence_exampleFourTwoPreference⟩
  rw [graphAdherence_dualThickenedSubMap_exampleFourTwo i hV hx,
    image_subtypeVal_preimage_Icc (by norm_num) (by norm_num)]; exact convex_Icc (3 / 2) 2
end DualThickenedWitness
end GameTheory
end Papers.arxiv_1304_1033
end
