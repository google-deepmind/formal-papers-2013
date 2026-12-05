module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenxi Hong, Lihua You, "Some sharp bounds
   on the distance signless Laplacian spectral radius of graphs", arXiv:1308.3427 (v1),
   https://arxiv.org/abs/1308.3427v1. Original paper copyright (c) 2013 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Distance Spectral Preliminaries, Transmission Regularity, and Complete-Graph Rigidity

This module formalizes the distance spectral definitions, Perron–Frobenius irreducibility and
simplicity properties, transmission-regularity enclosure bounds, exact evaluations on complete
graphs, balanced complete bipartite graphs, and cycles, Aouchiche–Hansen complete-graph spectral
comparison and rigidity, and the distance-plus-transmission bound for the distance signless
Laplacian spectral radius under standard Lean axioms.

## Main declarations

- **Distance spectral radius (`Papers.arxiv_1308_3427`)**: `distSpectralRadius`,
  `distSpectralRadius_def`, `distSpectralRadius_nonneg`, `distSpectralRadius_isEmpty`,
  `distSpectralRadius_bot`, `distSpectralRadius_subsingleton`,
  `distSpectralRadius_eq_maxEigenvalue`, `distSpectralRadius_eq_eigenvalues₀_zero`,
  `Iso.distSpectralRadius_eq`, `distSpectralRadius_dotProduct_mulVec_le`.
- **Irreducibility, ordered spectrum & simplicity (`Papers.arxiv_1308_3427`)**:
  `isIrreducible_distanceMatrix`, `isIrreducible_distSignlessLapMatrix`,
  `distSignlessLapEigenvalues`, `distSignlessLapEigenvalues_def`,
  `distSignlessLapEigenvalues_antitone`, `distSignlessLapEigenvalues_zero_eq`,
  `Iso.distSignlessLapEigenvalues_eq`, `rootMultiplicity_charpoly_distSignlessLapMatrix_eq_one`.
- **Minimum transmission, transmission regularity & second distance degree**:
  `minTransmission`, `minTransmission_def`, `minTransmission_le_transmission`,
  `exists_transmission_eq_minTransmission`, `minTransmission_le_maxTransmission`,
  `Iso.minTransmission_eq`, `minTransmission_top`, `IsTransmissionRegularOf`,
  `IsTransmissionRegular`, `isTransmissionRegular_iff_forall_eq`,
  `isTransmissionRegular_iff_minTransmission_eq_maxTransmission`, `secondDistanceDegree`,
  `secondDistanceDegree_pos`, `defn21_index_typo_discrepancy`.
- **Transmission enclosure bounds & special families**:
  `minTransmission_le_distSpectralRadius`, `distSpectralRadius_le_maxTransmission`,
  `distSpectralRadius_bounds`, `distSpectralRadius_eq_minTransmission_iff`,
  `distSpectralRadius_eq_maxTransmission_iff`, `distSpectralRadius_eq_min_or_max_iff`,
  `sum_distSignlessLapMatrix_row`, `two_mul_minTransmission_le_distSignlessLapSpectralRadius`,
  `distSignlessLapSpectralRadius_le_two_mul_maxTransmission`,
  `distSignlessLapSpectralRadius_bounds`, `distSignlessLapSpectralRadius_eq_two_mul_min_or_max_iff`,
  `distSignlessLapSpectralRadius_completeGraph`,
  `distSignlessLapSpectralRadius_completeBipartiteGraph_same`,
  `distSignlessLapSpectralRadius_completeBipartiteGraph_half`,
  `distSignlessLapSpectralRadius_cycleGraph_odd`,
  `distSignlessLapSpectralRadius_cycleGraph_even`, `distSignlessLapSpectralRadius_cycleGraph`.
- **Complete-graph comparison, rigidity & distance-plus-transmission bound**:
  `distSignlessLapEigenvalues_top_zero`, `distSignlessLapEigenvalues_top_of_pos`,
  `posSemidef_distSignlessLapMatrix_sub_top`, `distSignlessLapEigenvalues_top_le`,
  `two_mul_card_sub_one_le_distSignlessLapSpectralRadius`,
  `card_sub_two_le_distSignlessLapEigenvalues`,
  `distSignlessLapEigenvalues_one_eq_card_sub_two_iff_eq_top`,
  `distSignlessLapEigenvalues_one_eq_card_sub_two_iff_iso_completeGraph`,
  `lem23_ge_typo_counterexample`, `maxTransmission_le_distSignlessLapSpectralRadius`,
  `distSignlessLapSpectralRadius_le_distSpectralRadius_add_maxTransmission`,
  `distSignlessLapSpectralRadius_eq_distSpectralRadius_add_maxTransmission_iff`.

## Source correspondence

Corresponds to `arXiv:1308.3427v1`, Section 1 (lines 84–98) and Section 3 (lines 352–406) of
`Some_sharp_bounds_on_the_distance_signless_Laplacian_spectral_radius_of_graphs.tex`:
- Section 1 (lines 84–98): `distSpectralRadius`, `isIrreducible_distanceMatrix`,
  `isIrreducible_distSignlessLapMatrix`, `distSignlessLapEigenvalues`,
  `rootMultiplicity_charpoly_distSignlessLapMatrix_eq_one`, `minTransmission`,
  `IsTransmissionRegularOf`, `IsTransmissionRegular`.
- `\label{thm 2.4}` (lines 357–361): `distSpectralRadius_bounds`,
  `distSpectralRadius_eq_minTransmission_iff`, `distSpectralRadius_eq_maxTransmission_iff`,
  `distSpectralRadius_eq_min_or_max_iff`.
- `\label{thm 2.3}` (lines 366–370): `sum_distSignlessLapMatrix_row`,
  `distSignlessLapSpectralRadius_bounds`,
  `distSignlessLapSpectralRadius_eq_two_mul_minTransmission_iff`,
  `distSignlessLapSpectralRadius_eq_two_mul_maxTransmission_iff`,
  `distSignlessLapSpectralRadius_eq_two_mul_min_or_max_iff`.
- Exact evaluations (lines 372–380): `distSignlessLapSpectralRadius_completeGraph`,
  `distSignlessLapSpectralRadius_completeBipartiteGraph_same`,
  `distSignlessLapSpectralRadius_completeBipartiteGraph_half`,
  `distSignlessLapSpectralRadius_cycleGraph_odd`, `distSignlessLapSpectralRadius_cycleGraph_even`,
  `distSignlessLapSpectralRadius_cycleGraph`.
- `\label{lem 2.3}` (lines 385–389): `two_mul_card_sub_one_le_distSignlessLapSpectralRadius`,
  `card_sub_two_le_distSignlessLapEigenvalues`,
  `distSignlessLapEigenvalues_one_eq_card_sub_two_iff_eq_top`,
  `distSignlessLapEigenvalues_one_eq_card_sub_two_iff_iso_completeGraph`.
- `\label{thm 2.5}` (lines 393–401): `maxTransmission_le_distSignlessLapSpectralRadius`,
  `distSignlessLapSpectralRadius_le_distSpectralRadius_add_maxTransmission`,
  `distSignlessLapSpectralRadius_eq_distSpectralRadius_add_maxTransmission_iff`.
- `\label{defn 2.1}` (lines 403–405): `secondDistanceDegree`, `secondDistanceDegree_pos`.

## Formalization Notes

1. In `\label{lem 2.3}` (`arXiv:1308.3427v1`, line 388), the equality characterization is printed
   with `\geq` instead of `=`: `"Moreover, \delta_2^Q(G) \geq \delta_2^Q(K_n) = n - 2 if and only
   if G is the complete graph K_n"`. Since `\delta_2^Q(G) \geq n - 2` holds for every connected
   graph on `n \geq 2` vertices by the preceding sentence, `G = pathGraph 3` (`P_3`) gives a
   connected non-complete counterexample (`lem23_ge_typo_counterexample`); the sharp repaired
   statement `\delta_2^Q(G) = n - 2 \leftrightarrow G = \top` is proved in
   `distSignlessLapEigenvalues_one_eq_card_sub_two_iff_eq_top`.
2. In `\label{defn 2.1}` (`arXiv:1308.3427v1`, line 404), the summation index is written as
   `T_i = \sum_{i=1}^n d_{ij} \mathcal{D}_i` instead of `T_i = \sum_{j=1}^n d_{ij} \mathcal{D}_j`.
   Every downstream use in Section 3
   uses `\sum_{j=1}^n d_{ij} \mathcal{D}_j`, and `defn21_index_typo_discrepancy` exhibits the
   discrepancy on `pathGraph 3` (`P_3`).
-/

public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_1308_3427

/-! ### 1. Distance Spectral Radius -/

section DistSpectralRadius

variable {V : Type*} [Fintype V]

/-- The *distance spectral radius* `\delta_1(G)` of a finite simple graph `G`, defined as the real
spectral radius of its all-pairs distance matrix `G.distanceMatrix ℝ`. -/
noncomputable def distSpectralRadius (G : SimpleGraph V) : ℝ :=
  (G.distanceMatrix ℝ).realSpectralRadius

theorem distSpectralRadius_def (G : SimpleGraph V) :
    distSpectralRadius G = (G.distanceMatrix ℝ).realSpectralRadius := by rfl

/-- Nonnegativity of the distance spectral radius `distSpectralRadius G`. -/
theorem distSpectralRadius_nonneg (G : SimpleGraph V) : 0 ≤ distSpectralRadius G := by
  rw [distSpectralRadius_def]; exact (G.distanceMatrix ℝ).realSpectralRadius_nonneg

@[simp]
theorem distSpectralRadius_isEmpty [IsEmpty V] (G : SimpleGraph V) : distSpectralRadius G = 0 := by
  rw [distSpectralRadius_def]; exact (G.distanceMatrix ℝ).realSpectralRadius_isEmpty

@[simp]
theorem distSpectralRadius_bot : distSpectralRadius (⊥ : SimpleGraph V) = 0 := by
  have hzero : (⊥ : SimpleGraph V).distanceMatrix ℝ = 0 := by ext u v; simp
  rw [distSpectralRadius_def, hzero, Matrix.realSpectralRadius_zero]

/-- On a subsingleton vertex type, the distance spectral radius of `G` is `0`. -/
theorem distSpectralRadius_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    distSpectralRadius G = 0 := by
  have hzero : G.distanceMatrix ℝ = 0 := by
    ext u v; rw [Subsingleton.elim v u, SimpleGraph.distanceMatrix_self, Matrix.zero_apply]
  rw [distSpectralRadius_def, hzero, Matrix.realSpectralRadius_zero]

/-- On a nonempty finite vertex type, `distSpectralRadius G` equals the largest eigenvalue
`maxEigenvalue` of `G.distanceMatrix ℝ`. -/
theorem distSpectralRadius_eq_maxEigenvalue [Nonempty V] (G : SimpleGraph V) :
    distSpectralRadius G = (G.isSymm_distanceMatrix ℝ).maxEigenvalue := by
  rw [distSpectralRadius_def]
  exact (G.isSymm_distanceMatrix ℝ).realSpectralRadius_eq_maxEigenvalue_of_nonneg
    G.distanceMatrix_nonneg

/-- On a nonempty finite vertex type, `distSpectralRadius G` equals the leading sorted eigenvalue
`(G.isHermitian_distanceMatrix ℝ).eigenvalues₀ 0` of `G.distanceMatrix ℝ`. -/
theorem distSpectralRadius_eq_eigenvalues₀_zero [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) :
    distSpectralRadius G =
      (G.isHermitian_distanceMatrix ℝ).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  rw [distSpectralRadius_eq_maxEigenvalue,
    (G.isSymm_distanceMatrix ℝ).maxEigenvalue_eq_eigenvalues₀_zero]

/-- Rayleigh upper bound for the distance matrix: for every vector `c : V → ℝ`,
`c ⬝ᵥ (G.distanceMatrix ℝ *ᵥ c) ≤ distSpectralRadius G * (c ⬝ᵥ c)`. -/
theorem distSpectralRadius_dotProduct_mulVec_le (G : SimpleGraph V) (c : V → ℝ) :
    c ⬝ᵥ (G.distanceMatrix ℝ *ᵥ c) ≤ distSpectralRadius G * (c ⬝ᵥ c) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · rw [distSpectralRadius_eq_maxEigenvalue]
    exact (G.isSymm_distanceMatrix ℝ).dotProduct_mulVec_le_maxEigenvalue_mul c

private lemma iso_distSpectralRadius_le {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    distSpectralRadius G ≤ distSpectralRadius H := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty W := e.toEquiv.symm.isEmpty
    rw [distSpectralRadius_isEmpty, distSpectralRadius_isEmpty]
  · obtain ⟨v, hv1, heig⟩ := (G.isSymm_distanceMatrix ℝ).exists_unit_eigenvector_maxEigenvalue
    rw [← distSpectralRadius_eq_maxEigenvalue G] at heig
    let w : W → ℝ := fun a ↦ v (e.toEquiv.symm a)
    have hw1 : w ⬝ᵥ w = 1 := by
      simpa only [dotProduct, w] using
        (Fintype.sum_equiv e.toEquiv.symm (fun a ↦ v (e.toEquiv.symm a) * v (e.toEquiv.symm a))
          (fun i ↦ v i * v i) fun _ ↦ rfl).trans hv1
    have hDw_vec : ∀ a : W,
        (H.distanceMatrix ℝ *ᵥ w) a = (G.distanceMatrix ℝ *ᵥ v) (e.toEquiv.symm a) := fun a ↦ by
      rw [← e.reindex_distanceMatrix ℝ, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
      refine Fintype.sum_equiv e.toEquiv.symm _ _ fun b ↦ ?_
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, w]; rfl
    have hDw : w ⬝ᵥ (H.distanceMatrix ℝ *ᵥ w) = v ⬝ᵥ (G.distanceMatrix ℝ *ᵥ v) := by
      simp only [dotProduct, hDw_vec, w]
      exact Fintype.sum_equiv e.toEquiv.symm _ _ fun _ ↦ rfl
    have hG_ray : v ⬝ᵥ (G.distanceMatrix ℝ *ᵥ v) = distSpectralRadius G := by
      rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one]
    have hH_ray := distSpectralRadius_dotProduct_mulVec_le H w
    rw [hDw, hG_ray, hw1, mul_one] at hH_ray; exact hH_ray

/-- Graph isomorphisms preserve the distance spectral radius. -/
theorem Iso.distSpectralRadius_eq {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    distSpectralRadius G = distSpectralRadius H :=
  le_antisymm (iso_distSpectralRadius_le e) (iso_distSpectralRadius_le e.symm)

end DistSpectralRadius

/-! ### 2. Irreducibility, Ordered Distance Signless Laplacian Eigenvalues, and Simplicity -/

section IrreducibilityAndEigenvalues

/-- For a connected simple graph `G` on a nontrivial vertex type `V`, the real distance matrix
`G.distanceMatrix ℝ` is irreducible. -/
theorem isIrreducible_distanceMatrix {V : Type*} [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) : (G.distanceMatrix ℝ).IsIrreducible := by
  refine ⟨G.distanceMatrix_nonneg, fun u v ↦ ?_⟩
  let _ : Quiver V := (G.distanceMatrix ℝ).toQuiver
  by_cases huv : u = v
  · subst huv; obtain ⟨w, huw⟩ := exists_ne u
    have h1 : (0 : ℝ) < G.distanceMatrix ℝ u w := by
      rw [SimpleGraph.distanceMatrix_apply]; exact Nat.cast_pos.mpr (hG.pos_dist_of_ne huw.symm)
    have h2 : (0 : ℝ) < G.distanceMatrix ℝ w u := by
      rw [SimpleGraph.distanceMatrix_apply]; exact Nat.cast_pos.mpr (hG.pos_dist_of_ne huw)
    refine ⟨(Quiver.Hom.toPath (PLift.up h1)).comp (Quiver.Hom.toPath (PLift.up h2)), ?_⟩
    rw [Quiver.Path.length_comp, Quiver.Path.length_toPath, Quiver.Path.length_toPath]; omega
  · have h1 : (0 : ℝ) < G.distanceMatrix ℝ u v := by
      rw [SimpleGraph.distanceMatrix_apply]; exact Nat.cast_pos.mpr (hG.pos_dist_of_ne huv)
    refine ⟨Quiver.Hom.toPath (PLift.up h1), ?_⟩
    rw [Quiver.Path.length_toPath]; exact Nat.one_pos

/-- For a connected finite simple graph `G` on a nontrivial vertex type `V`, the real distance
signless Laplacian matrix `G.distSignlessLapMatrix ℝ` is irreducible. -/
theorem isIrreducible_distSignlessLapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    (G.distSignlessLapMatrix ℝ).IsIrreducible := by
  refine ⟨G.distSignlessLapMatrix_nonneg, fun u v ↦ ?_⟩
  let _ : Quiver V := (G.distSignlessLapMatrix ℝ).toQuiver
  refine ⟨Quiver.Hom.toPath (PLift.up (hG.distSignlessLapMatrix_pos u v)), ?_⟩
  rw [Quiver.Path.length_toPath]; exact Nat.one_pos

/-- The real eigenvalues `\delta_1^Q(G) \ge \delta_2^Q(G) \ge \cdots \ge \delta_n^Q(G)` of the
distance signless Laplacian matrix `G.distSignlessLapMatrix ℝ`, indexed in nonincreasing order by
`Fin (Fintype.card V)`. -/
noncomputable def distSignlessLapEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Fin (Fintype.card V) → ℝ :=
  (G.isHermitian_distSignlessLapMatrix ℝ).eigenvalues₀

theorem distSignlessLapEigenvalues_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    distSignlessLapEigenvalues G = (G.isHermitian_distSignlessLapMatrix ℝ).eigenvalues₀ := by rfl

/-- The ordered distance signless Laplacian eigenvalues are antitone (nonincreasing). -/
theorem distSignlessLapEigenvalues_antitone {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Antitone (distSignlessLapEigenvalues G) := by
  rw [distSignlessLapEigenvalues_def]
  exact (G.isHermitian_distSignlessLapMatrix ℝ).eigenvalues₀_antitone

/-- On a nonempty finite vertex type, the leading distance signless Laplacian eigenvalue equals
`G.distSignlessLapSpectralRadius`. -/
theorem distSignlessLapEigenvalues_zero_eq {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) :
    distSignlessLapEigenvalues G ⟨0, Fintype.card_pos⟩ = G.distSignlessLapSpectralRadius := by
  rw [G.distSignlessLapSpectralRadius_eq_maxEigenvalue,
    (G.isSymm_distSignlessLapMatrix ℝ).maxEigenvalue_eq_eigenvalues₀_zero,
    distSignlessLapEigenvalues_def]

/-- Graph isomorphisms preserve the ordered distance signless Laplacian eigenvalues up to
`finCongr`. -/
theorem Iso.distSignlessLapEigenvalues_eq {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    distSignlessLapEigenvalues G =
      distSignlessLapEigenvalues H ∘ finCongr (Fintype.card_congr e.toEquiv) := by
  have hchar : (G.distSignlessLapMatrix ℝ).charpoly = (H.distSignlessLapMatrix ℝ).charpoly := by
    rw [← e.reindex_distSignlessLapMatrix ℝ, Matrix.charpoly_reindex]
  have hlist :
      List.ofFn (distSignlessLapEigenvalues G) = List.ofFn (distSignlessLapEigenvalues H) := by
    rw [distSignlessLapEigenvalues_def, distSignlessLapEigenvalues_def,
      ← (G.isHermitian_distSignlessLapMatrix ℝ).sort_roots_charpoly_eq_eigenvalues₀,
      ← (H.isHermitian_distSignlessLapMatrix ℝ).sort_roots_charpoly_eq_eigenvalues₀, hchar]
  funext i
  have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
  have hiW : i.val < Fintype.card W := Fintype.card_congr e.toEquiv ▸ i.isLt
  simp only [List.getElem?_ofFn, i.isLt, hiW, ↓reduceDIte, Option.some.injEq] at hget
  exact hget.trans (congrArg (distSignlessLapEigenvalues H) (Fin.ext rfl))

/-- For a connected finite simple graph `G` on a nontrivial vertex type `V`, the distance signless
Laplacian spectral radius `G.distSignlessLapSpectralRadius` is a simple root of the characteristic
polynomial of `G.distSignlessLapMatrix ℝ`. -/
theorem rootMultiplicity_charpoly_distSignlessLapMatrix_eq_one {V : Type*} [Fintype V]
    [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    (G.distSignlessLapMatrix ℝ).charpoly.rootMultiplicity G.distSignlessLapSpectralRadius = 1 :=
  (isIrreducible_distSignlessLapMatrix hG).rootMultiplicity_charpoly_eq_one
    hG.distSignlessLapPerronVec_pos hG.distSignlessLapMatrix_mulVec_perronVec

end IrreducibilityAndEigenvalues

/-! ### 3. Minimum Transmission, Transmission Regularity, and Second Distance Degree -/

section TransmissionAndSecondDegree

variable {V : Type*} [Fintype V]

/-- The *minimum transmission* `\mathcal{D}_n` of a finite simple graph `G`, defined as the infimum
of vertex transmissions over `Finset.univ` when `V` is nonempty and `0` when `V` is empty. -/
noncomputable def minTransmission (G : SimpleGraph V) : ℕ :=
  if h : (Finset.univ : Finset V).Nonempty then Finset.univ.inf' h G.transmission else 0

theorem minTransmission_def (G : SimpleGraph V) :
    minTransmission G =
      if h : (Finset.univ : Finset V).Nonempty then Finset.univ.inf' h G.transmission else 0 := by
  rfl

@[simp]
theorem minTransmission_isEmpty [IsEmpty V] (G : SimpleGraph V) : minTransmission G = 0 := by
  simp [minTransmission_def]

@[simp]
theorem minTransmission_bot : minTransmission (⊥ : SimpleGraph V) = 0 := by
  rw [minTransmission_def]; split_ifs with h
  · have hle := Finset.inf'_le (⊥ : SimpleGraph V).transmission h.choose_spec
    simp only [SimpleGraph.transmission_bot] at hle
    exact Nat.eq_zero_of_le_zero hle
  · rfl

/-- On a subsingleton vertex type, `minTransmission G = 0`. -/
theorem minTransmission_eq_zero_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    minTransmission G = 0 := by
  rw [minTransmission_def]; split_ifs with h
  · obtain ⟨u, hu⟩ := h
    exact le_antisymm
      ((Finset.inf'_le G.transmission hu).trans (G.transmission_eq_zero_of_subsingleton u).le)
      (Nat.zero_le _)
  · rfl

/-- `minTransmission G` is bounded above by every vertex transmission `G.transmission u`. -/
theorem minTransmission_le_transmission (G : SimpleGraph V) (u : V) :
    minTransmission G ≤ G.transmission u := by
  rw [minTransmission_def]; split_ifs with h
  · exact Finset.inf'_le G.transmission (Finset.mem_univ u)
  · exact absurd ⟨u, Finset.mem_univ u⟩ h

/-- On a nonempty finite vertex type, some vertex attains `minTransmission G`. -/
theorem exists_transmission_eq_minTransmission [Nonempty V] (G : SimpleGraph V) :
    ∃ u : V, G.transmission u = minTransmission G := by
  have h : (Finset.univ : Finset V).Nonempty := Finset.univ_nonempty
  obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_inf' h G.transmission
  refine ⟨u, ?_⟩; rw [minTransmission_def]; split_ifs
  · exact hu.symm

/-- `minTransmission G` is at most `G.maxTransmission`. -/
theorem minTransmission_le_maxTransmission (G : SimpleGraph V) :
    minTransmission G ≤ G.maxTransmission := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨u⟩⟩
  · simp
  · exact (minTransmission_le_transmission G u).trans (G.transmission_le_maxTransmission u)

/-- Graph isomorphisms preserve `minTransmission`. -/
theorem Iso.minTransmission_eq {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : minTransmission G = minTransmission H := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty W := e.toEquiv.symm.isEmpty; simp
  · have : Nonempty W := hV.map e
    refine le_antisymm ?_ ?_
    · obtain ⟨w, hw⟩ := exists_transmission_eq_minTransmission H
      have htr := e.transmission_eq (e.symm w); rw [e.apply_symm_apply] at htr
      rw [← hw, htr]; exact minTransmission_le_transmission G (e.symm w)
    · obtain ⟨u, hu⟩ := exists_transmission_eq_minTransmission G
      rw [← hu, ← e.transmission_eq u]; exact minTransmission_le_transmission H (e u)

/-- The minimum transmission of the complete graph `⊤` on `V` is `Fintype.card V - 1`. -/
theorem minTransmission_top : minTransmission (⊤ : SimpleGraph V) = Fintype.card V - 1 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [minTransmission_isEmpty, Fintype.card_eq_zero]
  · obtain ⟨u, hu⟩ := exists_transmission_eq_minTransmission (⊤ : SimpleGraph V)
    rw [← hu, SimpleGraph.transmission_top]

/-- A finite simple graph `G` is *`k`-transmission-regular* if every vertex has transmission `k`. -/
def IsTransmissionRegularOf (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ v : V, G.transmission v = k

theorem isTransmissionRegularOf_def (G : SimpleGraph V) (k : ℕ) :
    IsTransmissionRegularOf G k = (∀ v : V, G.transmission v = k) := by rfl

@[simp, grind =]
theorem isTransmissionRegularOf_iff {G : SimpleGraph V} {k : ℕ} :
    IsTransmissionRegularOf G k ↔ ∀ v : V, G.transmission v = k := by rfl

/-- A finite simple graph `G` is *transmission-regular* if all vertices share a common
transmission. -/
def IsTransmissionRegular (G : SimpleGraph V) : Prop :=
  ∃ k : ℕ, IsTransmissionRegularOf G k

theorem isTransmissionRegular_def (G : SimpleGraph V) :
    IsTransmissionRegular G = ∃ k : ℕ, IsTransmissionRegularOf G k := by rfl

@[simp, grind =]
theorem isTransmissionRegular_iff {G : SimpleGraph V} :
    IsTransmissionRegular G ↔ ∃ k : ℕ, IsTransmissionRegularOf G k := by rfl

/-- On a nonempty finite vertex type, `IsTransmissionRegular G` holds if and only if all vertices
have equal transmission. -/
theorem isTransmissionRegular_iff_forall_eq [Nonempty V] {G : SimpleGraph V} :
    IsTransmissionRegular G ↔ ∀ u v : V, G.transmission u = G.transmission v := by
  rw [isTransmissionRegular_iff]
  refine ⟨fun ⟨k, hk⟩ u v ↦ ?_, fun h ↦ ?_⟩
  · rw [isTransmissionRegularOf_iff] at hk; exact (hk u).trans (hk v).symm
  · obtain ⟨u₀⟩ := ‹Nonempty V›
    exact ⟨G.transmission u₀, isTransmissionRegularOf_iff.mpr fun v ↦ h v u₀⟩

/-- On a finite vertex type, `IsTransmissionRegular G` holds if and only if
`minTransmission G = G.maxTransmission`. -/
theorem isTransmissionRegular_iff_minTransmission_eq_maxTransmission {G : SimpleGraph V} :
    IsTransmissionRegular G ↔ minTransmission G = G.maxTransmission := by
  rw [isTransmissionRegular_iff]
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨fun _ ↦ ?_, fun _ ↦ ⟨0, isTransmissionRegularOf_iff.mpr fun v ↦ isEmptyElim v⟩⟩
    rw [minTransmission_isEmpty, SimpleGraph.maxTransmission_def]; simp
  · refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun heq ↦ ⟨G.maxTransmission, isTransmissionRegularOf_iff.mpr ?_⟩⟩
    · rw [isTransmissionRegularOf_iff] at hk
      obtain ⟨u, hu⟩ := exists_transmission_eq_minTransmission G
      obtain ⟨w, hw⟩ := G.exists_transmission_eq_maxTransmission
      rw [← hu, ← hw, hk u, hk w]
    · intro v; exact le_antisymm (G.transmission_le_maxTransmission v)
        (heq ▸ minTransmission_le_transmission G v)

/-- On a subsingleton vertex type, every graph is `0`-transmission-regular. -/
theorem isTransmissionRegularOf_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    IsTransmissionRegularOf G 0 :=
  isTransmissionRegularOf_iff.mpr fun v ↦ G.transmission_eq_zero_of_subsingleton v

/-- On a subsingleton vertex type, every graph is transmission-regular. -/
theorem isTransmissionRegular_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    IsTransmissionRegular G :=
  isTransmissionRegular_iff.mpr ⟨0, isTransmissionRegularOf_subsingleton G⟩

/-- The complete graph `⊤` on `V` is `(Fintype.card V - 1)`-transmission-regular. -/
theorem isTransmissionRegularOf_top :
    IsTransmissionRegularOf (⊤ : SimpleGraph V) (Fintype.card V - 1) :=
  isTransmissionRegularOf_iff.mpr SimpleGraph.transmission_top

/-- The complete graph `⊤` on `V` is transmission-regular. -/
theorem isTransmissionRegular_top : IsTransmissionRegular (⊤ : SimpleGraph V) :=
  isTransmissionRegular_iff.mpr ⟨Fintype.card V - 1, isTransmissionRegularOf_top⟩

/-- Graph isomorphisms preserve `IsTransmissionRegularOf`. -/
theorem Iso.isTransmissionRegularOf_iff {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} :
    IsTransmissionRegularOf G k ↔ IsTransmissionRegularOf H k := by
  simp only [Papers.arxiv_1308_3427.isTransmissionRegularOf_iff]
  refine ⟨fun h w ↦ ?_, fun h u ↦ (e.transmission_eq u).symm.trans (h (e u))⟩
  simpa [e.apply_symm_apply] using (e.transmission_eq (e.symm w)).trans (h (e.symm w))

/-- Graph isomorphisms preserve `IsTransmissionRegular`. -/
theorem Iso.isTransmissionRegular_iff {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    IsTransmissionRegular G ↔ IsTransmissionRegular H := by
  simp only [Papers.arxiv_1308_3427.isTransmissionRegular_iff]
  exact exists_congr fun _ ↦ Iso.isTransmissionRegularOf_iff e

/-- The *second distance degree* `T_u = \sum_v d_G(u, v) \mathcal{D}_v` of a vertex `u` in a finite
simple graph `G`. -/
noncomputable def secondDistanceDegree (G : SimpleGraph V) (u : V) : ℕ :=
  ∑ v : V, G.dist u v * G.transmission v

theorem secondDistanceDegree_def (G : SimpleGraph V) (u : V) :
    secondDistanceDegree G u = ∑ v : V, G.dist u v * G.transmission v := by rfl

@[simp, grind =]
theorem secondDistanceDegree_apply (G : SimpleGraph V) (u : V) :
    secondDistanceDegree G u = ∑ v : V, G.dist u v * G.transmission v := by rfl

/-- Graph isomorphisms preserve second distance degrees. -/
theorem Iso.secondDistanceDegree_eq {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (u : V) :
    secondDistanceDegree H (e u) = secondDistanceDegree G u := by
  rw [secondDistanceDegree_def, secondDistanceDegree_def]
  refine (Fintype.sum_equiv e.toEquiv (fun v ↦ G.dist u v * G.transmission v)
    (fun w ↦ H.dist (e u) w * H.transmission w) fun v ↦ ?_).symm
  change G.dist u v * G.transmission v = H.dist (e u) (e v) * H.transmission (e v)
  rw [e.dist_eq, e.transmission_eq]

/-- In a connected finite simple graph on a nontrivial vertex type, every vertex has strictly
positive second distance degree. -/
theorem secondDistanceDegree_pos [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) (u : V) :
    0 < secondDistanceDegree G u := by
  obtain ⟨v, hvu⟩ := exists_ne u; rw [secondDistanceDegree_def]
  refine lt_of_lt_of_le (Nat.mul_pos (hG.pos_dist_of_ne hvu.symm) (hG.transmission_pos v)) ?_
  exact Finset.single_le_sum (f := fun w ↦ G.dist u w * G.transmission w)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)

private lemma pathGraph_three_dists :
    (SimpleGraph.pathGraph 3).dist 0 1 = 1 ∧ (SimpleGraph.pathGraph 3).dist 1 2 = 1 ∧
      (SimpleGraph.pathGraph 3).dist 0 2 = 2 := by
  have h01 : (SimpleGraph.pathGraph 3).Adj 0 1 := by simp [SimpleGraph.pathGraph_adj]
  have h12 : (SimpleGraph.pathGraph 3).Adj 1 2 := by simp [SimpleGraph.pathGraph_adj]
  have hn02 : ¬ (SimpleGraph.pathGraph 3).Adj 0 2 := by simp [SimpleGraph.pathGraph_adj]
  refine ⟨SimpleGraph.dist_eq_one_iff_adj.mpr h01, SimpleGraph.dist_eq_one_iff_adj.mpr h12, ?_⟩
  have hle : (SimpleGraph.pathGraph 3).dist 0 2 ≤ 2 := by
    simpa using SimpleGraph.dist_le (.cons h01 (.cons h12 .nil))
  have hgt : 1 < (SimpleGraph.pathGraph 3).dist 0 2 :=
    (SimpleGraph.connected_pathGraph_add_one 2).one_lt_dist_of_ne_of_not_adj (by decide) hn02
  omega

private lemma pathGraph_three_transmissions :
    (SimpleGraph.pathGraph 3).transmission 0 = 3 ∧
      (SimpleGraph.pathGraph 3).transmission 1 = 2 ∧
      (SimpleGraph.pathGraph 3).transmission 2 = 3 := by
  obtain ⟨h01, h12, h02⟩ := pathGraph_three_dists
  have h10 : (SimpleGraph.pathGraph 3).dist 1 0 = 1 := by rw [SimpleGraph.dist_comm, h01]
  have h20 : (SimpleGraph.pathGraph 3).dist 2 0 = 2 := by rw [SimpleGraph.dist_comm, h02]
  have h21 : (SimpleGraph.pathGraph 3).dist 2 1 = 1 := by rw [SimpleGraph.dist_comm, h12]
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [SimpleGraph.transmission_def, Fin.sum_univ_three] <;>
    simp [h01, h12, h02, h10, h20, h21]

/-- On `pathGraph 3` at the leaf `0 : Fin 3`, the second distance degree `∑ v, d(0, v) * Tr(v)`
equals `8`, whereas the unindexed-summand expression `∑ v, d(0, v) * Tr(0)` equals `9`, and the
`(0 : Fin 3)`-row sum of `Tr(P₃)⁻¹ * Q_D(P₃) * Tr(P₃)` equals `17 / 3` (`= 3 + 8 / 3 ≠ 6`). -/
theorem defn21_index_typo_discrepancy :
    secondDistanceDegree (SimpleGraph.pathGraph 3) 0 = 8 ∧
      (∑ v : Fin 3,
        (SimpleGraph.pathGraph 3).dist 0 v * (SimpleGraph.pathGraph 3).transmission 0) = 9 ∧
      secondDistanceDegree (SimpleGraph.pathGraph 3) 0 ≠
        (∑ v : Fin 3,
          (SimpleGraph.pathGraph 3).dist 0 v * (SimpleGraph.pathGraph 3).transmission 0) ∧
      (∑ v : Fin 3,
        (Matrix.diagonal (fun w : Fin 3 ↦ (((SimpleGraph.pathGraph 3).transmission w : ℝ))⁻¹) *
          (SimpleGraph.pathGraph 3).distSignlessLapMatrix ℝ *
          Matrix.diagonal (fun w : Fin 3 ↦ ((SimpleGraph.pathGraph 3).transmission w : ℝ))) 0 v) =
        17 / 3 := by
  obtain ⟨h01, _, h02⟩ := pathGraph_three_dists
  obtain ⟨ht0, ht1, ht2⟩ := pathGraph_three_transmissions
  have hT0 : secondDistanceDegree (SimpleGraph.pathGraph 3) 0 = 8 := by
    rw [secondDistanceDegree_def, Fin.sum_univ_three]; simp [h01, h02, ht0, ht1, ht2]
  have hbad :
      (∑ v : Fin 3,
        (SimpleGraph.pathGraph 3).dist 0 v * (SimpleGraph.pathGraph 3).transmission 0) = 9 := by
    rw [Fin.sum_univ_three]; simp [h01, h02, ht0]
  refine ⟨hT0, hbad, by omega, ?_⟩
  rw [Fin.sum_univ_three]
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, SimpleGraph.distSignlessLapMatrix_apply_eq,
    SimpleGraph.distSignlessLapMatrix_apply_ne _ ℝ (by decide : (0 : Fin 3) ≠ 1),
    SimpleGraph.distSignlessLapMatrix_apply_ne _ ℝ (by decide : (0 : Fin 3) ≠ 2),
    h01, h02, ht0, ht1, ht2]
  norm_num

end TransmissionAndSecondDegree

/-! ### 4. Row-Sum Enclosure Bounds for Distance and Distance Signless Laplacian Spectral Radii -/

section RowSumEnclosure

variable {V : Type*} [Fintype V]

private lemma rowSum_le_realSpectralRadius [Nonempty V] {A : Matrix V V ℝ}
    (hA : ∀ u v, 0 ≤ A u v) {m : ℝ} (hrow : ∀ u, m ≤ ∑ v : V, A u v) :
    m ≤ A.realSpectralRadius := by
  obtain ⟨r, hr0, hρ, y, hy0, hy_ne, hAy⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hA
  have hr_eq : A.realSpectralRadius = r := by
    rw [Matrix.realSpectralRadius_def]
    change (spectralRadius ℂ (A.map (↑) : Matrix V V ℂ)).toReal = r
    rw [hρ, ENNReal.toReal_ofReal hr0]
  have h1ne : (1 : V → ℝ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h ‹Nonempty V›.some)
  have hle : m • (1 : V → ℝ) ≤ A *ᵥ (1 : V → ℝ) := fun u ↦ by
    simpa [Matrix.mulVec, dotProduct] using hrow u
  have hspec := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hA
    (fun _ ↦ zero_le_one) h1ne hle
  rw [hρ] at hspec
  rw [hr_eq]
  exact (ENNReal.ofReal_le_ofReal_iff hr0).mp hspec

private lemma realSpectralRadius_le_rowSum [Nonempty V] {A : Matrix V V ℝ}
    (hA : ∀ u v, 0 ≤ A u v) {M : ℝ} (hrow : ∀ u, ∑ v : V, A u v ≤ M) :
    A.realSpectralRadius ≤ M := by
  obtain ⟨r, hr0, hρ, y, hy0, hy_ne, hAy⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hA
  have hr_eq : A.realSpectralRadius = r := by
    rw [Matrix.realSpectralRadius_def]
    change (spectralRadius ℂ (A.map (↑) : Matrix V V ℂ)).toReal = r
    rw [hρ, ENNReal.toReal_ofReal hr0]
  have hle : A *ᵥ (1 : V → ℝ) ≤ M • (1 : V → ℝ) := fun u ↦ by
    simpa [Matrix.mulVec, dotProduct] using hrow u
  rw [hr_eq]; exact Matrix.le_of_smul_le_mulVec hA (fun _ ↦ zero_lt_one) hle hy0 hy_ne hAy.ge

private lemma rowSum_eq_of_isIrreducible_realSpectralRadius_le [Nonempty V] {A : Matrix V V ℝ}
    (hIrr : A.IsIrreducible) (hle : ∀ u, A.realSpectralRadius ≤ ∑ v : V, A u v) (u : V) :
    ∑ v : V, A u v = A.realSpectralRadius := by
  obtain ⟨r, -, v, hv, hAv⟩ := hIrr.exists_mulVec_eq_smul
  have hr : A.realSpectralRadius = r :=
    Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hIrr.nonneg hv hAv
  have hsmul : r • (1 : V → ℝ) ≤ A *ᵥ (1 : V → ℝ) := fun w ↦ by
    simpa [Matrix.mulVec, dotProduct, hr] using hle w
  simpa [Matrix.mulVec, dotProduct, hr] using
    congrFun (hIrr.mulVec_eq_smul_of_smul_le_mulVec hv hAv hsmul) u

private lemma rowSum_eq_of_isIrreducible_le_realSpectralRadius [Nonempty V] {A : Matrix V V ℝ}
    (hIrr : A.IsIrreducible) (hle : ∀ u, ∑ v : V, A u v ≤ A.realSpectralRadius) (u : V) :
    ∑ v : V, A u v = A.realSpectralRadius := by
  obtain ⟨r, -, v, hv, hAv⟩ := hIrr.exists_mulVec_eq_smul
  have hr : A.realSpectralRadius = r :=
    Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hIrr.nonneg hv hAv
  have hsmul : r • (-1 : V → ℝ) ≤ A *ᵥ (-1 : V → ℝ) := fun w ↦ by
    have hw := hr ▸ hle w
    have hmul : (A *ᵥ (-1 : V → ℝ)) w = -∑ j : V, A w j := by simp [Matrix.mulVec, dotProduct]
    rw [hmul, Pi.smul_apply, Pi.neg_apply, Pi.one_apply, smul_eq_mul, mul_neg_one]; linarith
  have hu := congrFun (hIrr.mulVec_eq_smul_of_smul_le_mulVec hv hAv hsmul) u
  have hmul : (A *ᵥ (-1 : V → ℝ)) u = -∑ j : V, A u j := by simp [Matrix.mulVec, dotProduct]
  rw [hmul, Pi.smul_apply, Pi.neg_apply, Pi.one_apply, smul_eq_mul, mul_neg_one, ← hr] at hu
  linarith

/-- Each row sum of `G.distanceMatrix ℝ` equals the vertex transmission `(G.transmission u : ℝ)`. -/
theorem sum_distanceMatrix_row (G : SimpleGraph V) (u : V) :
    ∑ v : V, G.distanceMatrix ℝ u v = (G.transmission u : ℝ) := by
  rw [SimpleGraph.transmission_def, Nat.cast_sum]; rfl

/-- If `G` is `k`-transmission-regular on a nonempty finite vertex type, then
`distSpectralRadius G = k`. -/
theorem IsTransmissionRegularOf.distSpectralRadius_eq [Nonempty V] {G : SimpleGraph V} {k : ℕ}
    (hk : IsTransmissionRegularOf G k) : distSpectralRadius G = (k : ℝ) := by
  rw [distSpectralRadius_def]
  refine Matrix.realSpectralRadius_eq_of_mulVec_eq_smul G.distanceMatrix_nonneg
    (v := (1 : V → ℝ)) (fun _ ↦ zero_lt_one) ?_
  ext u; rw [isTransmissionRegularOf_iff] at hk
  simpa [Matrix.mulVec, dotProduct, hk u] using sum_distanceMatrix_row G u

/-- Lower bound `\mathcal{D}_n \le \delta_1(G)` on the distance spectral radius. -/
theorem minTransmission_le_distSpectralRadius (G : SimpleGraph V) :
    (minTransmission G : ℝ) ≤ distSpectralRadius G := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · rw [distSpectralRadius_def]
    exact rowSum_le_realSpectralRadius G.distanceMatrix_nonneg fun u ↦ by
      rw [sum_distanceMatrix_row]; exact Nat.cast_le.mpr (minTransmission_le_transmission G u)

/-- Upper bound `\delta_1(G) \le \mathcal{D}_1` on the distance spectral radius. -/
theorem distSpectralRadius_le_maxTransmission (G : SimpleGraph V) :
    distSpectralRadius G ≤ (G.maxTransmission : ℝ) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · rw [distSpectralRadius_def]
    exact realSpectralRadius_le_rowSum G.distanceMatrix_nonneg fun u ↦ by
      rw [sum_distanceMatrix_row]; exact Nat.cast_le.mpr (G.transmission_le_maxTransmission u)

/-- For any finite simple graph `G`, `\mathcal{D}_n \le \delta_1(G) \le \mathcal{D}_1`. -/
theorem distSpectralRadius_bounds (G : SimpleGraph V) :
    (minTransmission G : ℝ) ≤ distSpectralRadius G ∧
      distSpectralRadius G ≤ (G.maxTransmission : ℝ) :=
  ⟨minTransmission_le_distSpectralRadius G, distSpectralRadius_le_maxTransmission G⟩

/-- For a finite connected simple graph `G`, `distSpectralRadius G = minTransmission G` holds if and
only if `G` is transmission-regular. -/
theorem distSpectralRadius_eq_minTransmission_iff {G : SimpleGraph V} (hG : G.Connected) :
    distSpectralRadius G = (minTransmission G : ℝ) ↔ IsTransmissionRegular G := by
  have : Nonempty V := hG.nonempty
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · exact iff_of_true (by rw [distSpectralRadius_subsingleton,
      minTransmission_eq_zero_of_subsingleton, Nat.cast_zero])
      (isTransmissionRegular_subsingleton G)
  · refine ⟨fun heq ↦ ?_, fun hreg ↦ ?_⟩
    · refine isTransmissionRegular_iff.mpr
        ⟨minTransmission G, isTransmissionRegularOf_iff.mpr fun u ↦ ?_⟩
      have hrow := rowSum_eq_of_isIrreducible_realSpectralRadius_le
        (isIrreducible_distanceMatrix hG)
        (fun w ↦ by
          rw [sum_distanceMatrix_row, ← distSpectralRadius_def, heq]
          exact Nat.cast_le.mpr (minTransmission_le_transmission G w)) u
      rw [sum_distanceMatrix_row, ← distSpectralRadius_def, heq] at hrow; exact_mod_cast hrow
    · obtain ⟨k, hk⟩ := isTransmissionRegular_iff.mp hreg
      obtain ⟨u, hu⟩ := exists_transmission_eq_minTransmission G
      rw [hk.distSpectralRadius_eq, ← hu, isTransmissionRegularOf_iff.mp hk u]

/-- For a finite connected simple graph `G`, `distSpectralRadius G = G.maxTransmission` holds if and
only if `G` is transmission-regular. -/
theorem distSpectralRadius_eq_maxTransmission_iff {G : SimpleGraph V} (hG : G.Connected) :
    distSpectralRadius G = (G.maxTransmission : ℝ) ↔ IsTransmissionRegular G := by
  have : Nonempty V := hG.nonempty
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · exact iff_of_true (by rw [distSpectralRadius_subsingleton,
      SimpleGraph.maxTransmission_eq_zero_of_subsingleton, Nat.cast_zero])
      (isTransmissionRegular_subsingleton G)
  · refine ⟨fun heq ↦ ?_, fun hreg ↦ ?_⟩
    · refine isTransmissionRegular_iff.mpr
        ⟨G.maxTransmission, isTransmissionRegularOf_iff.mpr fun u ↦ ?_⟩
      have hrow := rowSum_eq_of_isIrreducible_le_realSpectralRadius
        (isIrreducible_distanceMatrix hG)
        (fun w ↦ by
          rw [sum_distanceMatrix_row, ← distSpectralRadius_def, heq]
          exact Nat.cast_le.mpr (G.transmission_le_maxTransmission w)) u
      rw [sum_distanceMatrix_row, ← distSpectralRadius_def, heq] at hrow; exact_mod_cast hrow
    · obtain ⟨k, hk⟩ := isTransmissionRegular_iff.mp hreg
      obtain ⟨u, hu⟩ := G.exists_transmission_eq_maxTransmission
      rw [hk.distSpectralRadius_eq, ← hu, isTransmissionRegularOf_iff.mp hk u]

/-- For a finite connected simple graph `G`, equality holds at either endpoint of
`\mathcal{D}_n \le \delta_1(G) \le \mathcal{D}_1` if and only if `G` is transmission-regular. -/
theorem distSpectralRadius_eq_min_or_max_iff {G : SimpleGraph V} (hG : G.Connected) :
    (distSpectralRadius G = (minTransmission G : ℝ) ∨
      distSpectralRadius G = (G.maxTransmission : ℝ)) ↔ IsTransmissionRegular G := by
  rw [distSpectralRadius_eq_minTransmission_iff hG, distSpectralRadius_eq_maxTransmission_iff hG,
    or_self]

/-- Each row sum of `G.distSignlessLapMatrix ℝ` equals `2 * (G.transmission v : ℝ)`. -/
theorem sum_distSignlessLapMatrix_row [DecidableEq V] (G : SimpleGraph V) (v : V) :
    ∑ w : V, G.distSignlessLapMatrix ℝ v w = 2 * (G.transmission v : ℝ) := by
  have hmul : (G.distSignlessLapMatrix ℝ *ᵥ (1 : V → ℝ)) v =
      ∑ w : V, G.distSignlessLapMatrix ℝ v w := by simp [Matrix.mulVec, dotProduct]
  rw [← hmul, G.distSignlessLapMatrix_mulVec_apply_split, Pi.one_apply, mul_one]
  have hsum : ∑ u : V, (G.dist u v : ℝ) * (1 : V → ℝ) u = (G.transmission v : ℝ) := by
    rw [SimpleGraph.transmission_def, Nat.cast_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [Pi.one_apply, mul_one, G.dist_comm]
  rw [hsum, two_mul]

/-- If `G` is `k`-transmission-regular on a nonempty finite vertex type, then
`G.distSignlessLapSpectralRadius = 2 * k`. -/
theorem IsTransmissionRegularOf.distSignlessLapSpectralRadius_eq [Nonempty V] {G : SimpleGraph V}
    {k : ℕ} (hk : IsTransmissionRegularOf G k) :
    G.distSignlessLapSpectralRadius = 2 * (k : ℝ) := by
  classical
  rw [G.distSignlessLapSpectralRadius_def]
  refine Matrix.realSpectralRadius_eq_of_mulVec_eq_smul G.distSignlessLapMatrix_nonneg
    (v := (1 : V → ℝ)) (fun _ ↦ zero_lt_one) ?_
  ext v; rw [isTransmissionRegularOf_iff] at hk
  simpa [Matrix.mulVec, dotProduct, hk v] using sum_distSignlessLapMatrix_row G v

/-- Lower bound `2 * \mathcal{D}_n \le \delta_1^Q(G)` on the distance signless Laplacian spectral
radius. -/
theorem two_mul_minTransmission_le_distSignlessLapSpectralRadius (G : SimpleGraph V) :
    2 * (minTransmission G : ℝ) ≤ G.distSignlessLapSpectralRadius := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · rw [G.distSignlessLapSpectralRadius_def]
    refine rowSum_le_realSpectralRadius G.distSignlessLapMatrix_nonneg fun u ↦ ?_
    rw [sum_distSignlessLapMatrix_row]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (minTransmission_le_transmission G u))
      (by norm_num)

/-- Upper bound `\delta_1^Q(G) \le 2 * \mathcal{D}_1` on the distance signless Laplacian spectral
radius. -/
theorem distSignlessLapSpectralRadius_le_two_mul_maxTransmission (G : SimpleGraph V) :
    G.distSignlessLapSpectralRadius ≤ 2 * (G.maxTransmission : ℝ) := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · rw [G.distSignlessLapSpectralRadius_def]
    refine realSpectralRadius_le_rowSum G.distSignlessLapMatrix_nonneg fun u ↦ ?_
    rw [sum_distSignlessLapMatrix_row]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (G.transmission_le_maxTransmission u))
      (by norm_num)

/-- For any finite simple graph `G`,
`2 * \mathcal{D}_n \le \delta_1^Q(G) \le 2 * \mathcal{D}_1`. -/
theorem distSignlessLapSpectralRadius_bounds (G : SimpleGraph V) :
    2 * (minTransmission G : ℝ) ≤ G.distSignlessLapSpectralRadius ∧
      G.distSignlessLapSpectralRadius ≤ 2 * (G.maxTransmission : ℝ) :=
  ⟨two_mul_minTransmission_le_distSignlessLapSpectralRadius G,
    distSignlessLapSpectralRadius_le_two_mul_maxTransmission G⟩

/-- For a finite connected simple graph `G`,
`G.distSignlessLapSpectralRadius = 2 * minTransmission G` holds if and only if `G` is
transmission-regular. -/
theorem distSignlessLapSpectralRadius_eq_two_mul_minTransmission_iff {G : SimpleGraph V}
    (hG : G.Connected) :
    G.distSignlessLapSpectralRadius = 2 * (minTransmission G : ℝ) ↔ IsTransmissionRegular G := by
  classical
  have : Nonempty V := hG.nonempty
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · exact iff_of_true (by rw [SimpleGraph.distSignlessLapSpectralRadius_subsingleton,
      minTransmission_eq_zero_of_subsingleton, Nat.cast_zero, mul_zero])
      (isTransmissionRegular_subsingleton G)
  · refine ⟨fun heq ↦ ?_, fun hreg ↦ ?_⟩
    · refine isTransmissionRegular_iff.mpr
        ⟨minTransmission G, isTransmissionRegularOf_iff.mpr fun u ↦ ?_⟩
      have hrow := rowSum_eq_of_isIrreducible_realSpectralRadius_le
        (isIrreducible_distSignlessLapMatrix hG)
        (fun w ↦ by
          rw [sum_distSignlessLapMatrix_row, ← G.distSignlessLapSpectralRadius_def, heq]
          exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (minTransmission_le_transmission G w))
            (by norm_num)) u
      rw [sum_distSignlessLapMatrix_row, ← G.distSignlessLapSpectralRadius_def, heq] at hrow
      have hcast : (G.transmission u : ℝ) = (minTransmission G : ℝ) := by linarith
      exact_mod_cast hcast
    · obtain ⟨k, hk⟩ := isTransmissionRegular_iff.mp hreg
      obtain ⟨u, hu⟩ := exists_transmission_eq_minTransmission G
      rw [hk.distSignlessLapSpectralRadius_eq, ← hu, isTransmissionRegularOf_iff.mp hk u]

/-- For a finite connected simple graph `G`,
`G.distSignlessLapSpectralRadius = 2 * G.maxTransmission` holds if and only if `G` is
transmission-regular. -/
theorem distSignlessLapSpectralRadius_eq_two_mul_maxTransmission_iff {G : SimpleGraph V}
    (hG : G.Connected) :
    G.distSignlessLapSpectralRadius = 2 * (G.maxTransmission : ℝ) ↔ IsTransmissionRegular G := by
  classical
  have : Nonempty V := hG.nonempty
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · exact iff_of_true (by rw [SimpleGraph.distSignlessLapSpectralRadius_subsingleton,
      SimpleGraph.maxTransmission_eq_zero_of_subsingleton, Nat.cast_zero, mul_zero])
      (isTransmissionRegular_subsingleton G)
  · refine ⟨fun heq ↦ ?_, fun hreg ↦ ?_⟩
    · refine isTransmissionRegular_iff.mpr
        ⟨G.maxTransmission, isTransmissionRegularOf_iff.mpr fun u ↦ ?_⟩
      have hrow := rowSum_eq_of_isIrreducible_le_realSpectralRadius
        (isIrreducible_distSignlessLapMatrix hG)
        (fun w ↦ by
          rw [sum_distSignlessLapMatrix_row, ← G.distSignlessLapSpectralRadius_def, heq]
          exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (G.transmission_le_maxTransmission w))
            (by norm_num)) u
      rw [sum_distSignlessLapMatrix_row, ← G.distSignlessLapSpectralRadius_def, heq] at hrow
      have hcast : (G.transmission u : ℝ) = (G.maxTransmission : ℝ) := by linarith
      exact_mod_cast hcast
    · obtain ⟨k, hk⟩ := isTransmissionRegular_iff.mp hreg
      obtain ⟨u, hu⟩ := G.exists_transmission_eq_maxTransmission
      rw [hk.distSignlessLapSpectralRadius_eq, ← hu, isTransmissionRegularOf_iff.mp hk u]

/-- For a finite connected simple graph `G`, equality holds at either endpoint of
`2 * \mathcal{D}_n \le \delta_1^Q(G) \le 2 * \mathcal{D}_1` if and only if `G` is
transmission-regular. -/
theorem distSignlessLapSpectralRadius_eq_two_mul_min_or_max_iff {G : SimpleGraph V}
    (hG : G.Connected) :
    (G.distSignlessLapSpectralRadius = 2 * (minTransmission G : ℝ) ∨
      G.distSignlessLapSpectralRadius = 2 * (G.maxTransmission : ℝ)) ↔ IsTransmissionRegular G := by
  rw [distSignlessLapSpectralRadius_eq_two_mul_minTransmission_iff hG,
    distSignlessLapSpectralRadius_eq_two_mul_maxTransmission_iff hG, or_self]

end RowSumEnclosure

/-! ### 5. Exact Evaluations on Complete Graphs, Complete Bipartite Graphs, and Cycles -/

section SpecialFamilies

/-- For `1 ≤ n`, the complete graph `completeGraph (Fin n)` has distance signless Laplacian spectral
radius `2 * (n - 1)`. -/
theorem distSignlessLapSpectralRadius_completeGraph {n : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.completeGraph (Fin n)).distSignlessLapSpectralRadius = 2 * ((n : ℝ) - 1) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  change (⊤ : SimpleGraph (Fin n)).distSignlessLapSpectralRadius = 2 * ((n : ℝ) - 1)
  rw [SimpleGraph.distSignlessLapSpectralRadius_top, Fintype.card_fin]

private lemma connected_completeBipartiteGraph {α β : Type*} [Nonempty α] [Nonempty β] :
    (completeBipartiteGraph α β).Connected := by
  obtain ⟨a₀⟩ := ‹Nonempty α›; obtain ⟨b₀⟩ := ‹Nonempty β›
  refine ⟨fun u v ↦ ?_⟩
  have hreach_a₀ : ∀ x : α ⊕ β, (completeBipartiteGraph α β).Reachable (.inl a₀) x := by
    rintro (a | b)
    · by_cases ha : a = a₀
      · subst ha; rfl
      · have h1 : (completeBipartiteGraph α β).Adj (.inl a₀) (.inr b₀) := by simp
        have h2 : (completeBipartiteGraph α β).Adj (.inr b₀) (.inl a) := by simp
        exact h1.reachable.trans h2.reachable
    · have h1 : (completeBipartiteGraph α β).Adj (.inl a₀) (.inr b) := by simp
      exact h1.reachable
  exact (hreach_a₀ u).symm.trans (hreach_a₀ v)

private lemma dist_completeBipartiteGraph_inl_inl {α β : Type*} [Nonempty β] (a₁ a₂ : α)
    [DecidableEq α] :
    (completeBipartiteGraph α β).dist (.inl a₁) (.inl a₂) = if a₁ = a₂ then 0 else 2 := by
  have : Nonempty α := ⟨a₁⟩; obtain ⟨b₀⟩ := ‹Nonempty β›
  split_ifs with h
  · subst h; simp
  · have hne : (Sum.inl a₁ : α ⊕ β) ≠ Sum.inl a₂ := fun heq ↦ h (Sum.inl.inj heq)
    have hnadj : ¬ (completeBipartiteGraph α β).Adj (.inl a₁) (.inl a₂) := by simp
    have hgt := connected_completeBipartiteGraph.one_lt_dist_of_ne_of_not_adj hne hnadj
    have h1 : (completeBipartiteGraph α β).Adj (.inl a₁) (.inr b₀) := by simp
    have h2 : (completeBipartiteGraph α β).Adj (.inr b₀) (.inl a₂) := by simp
    have hle : (completeBipartiteGraph α β).dist (.inl a₁) (.inl a₂) ≤ 2 := by
      simpa using SimpleGraph.dist_le (.cons h1 (.cons h2 .nil))
    omega

private def completeBipartiteSwapIso (α β : Type*) :
    completeBipartiteGraph α β ≃g completeBipartiteGraph β α where
  toEquiv := Equiv.sumComm α β
  map_rel_iff' {u v} := by cases u <;> cases v <;> simp [or_comm]

/-- For `1 ≤ m`, every vertex in `completeBipartiteGraph (Fin m) (Fin m)` has transmission
`3 * m - 2`. -/
theorem isTransmissionRegularOf_completeBipartiteGraph_same {m : ℕ} (hm : 1 ≤ m) :
    IsTransmissionRegularOf (completeBipartiteGraph (Fin m) (Fin m)) (3 * m - 2) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hinl : ∀ a : Fin m,
      (completeBipartiteGraph (Fin m) (Fin m)).transmission (.inl a) = 3 * m - 2 := fun a ↦ by
    rw [SimpleGraph.transmission_def, Fintype.sum_sum_type]
    have hsame : ∑ a' : Fin m, (completeBipartiteGraph (Fin m) (Fin m)).dist (.inl a) (.inl a') =
        2 * (m - 1) := by
      have hite :
          ∑ a' : Fin m, (completeBipartiteGraph (Fin m) (Fin m)).dist (.inl a) (.inl a') =
            ∑ a' ∈ Finset.univ.erase a, 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), SimpleGraph.dist_self,
          zero_add]
        refine Finset.sum_congr rfl fun a' ha' ↦ ?_
        rw [dist_completeBipartiteGraph_inl_inl]
        simp [(Finset.mem_erase.mp ha').1.symm]
      rw [hite, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_comm]
    have hdiff : ∑ b : Fin m, (completeBipartiteGraph (Fin m) (Fin m)).dist (.inl a) (.inr b) =
        m := by
      have h1 : ∀ b : Fin m,
          (completeBipartiteGraph (Fin m) (Fin m)).dist (.inl a) (.inr b) = 1 := fun b ↦
        SimpleGraph.dist_eq_one_iff_adj.mpr (by simp)
      simp [h1]
    rw [hsame, hdiff]; omega
  refine isTransmissionRegularOf_iff.mpr ?_
  rintro (a | b)
  · exact hinl a
  · simpa [completeBipartiteSwapIso] using
      ((completeBipartiteSwapIso (Fin m) (Fin m)).transmission_eq (.inl b)).trans (hinl b)

/-- For `1 ≤ m`, the balanced complete bipartite graph `completeBipartiteGraph (Fin m) (Fin m)` has
distance signless Laplacian spectral radius `6 * m - 4`. -/
theorem distSignlessLapSpectralRadius_completeBipartiteGraph_same {m : ℕ} (hm : 1 ≤ m) :
    (completeBipartiteGraph (Fin m) (Fin m)).distSignlessLapSpectralRadius = 6 * (m : ℝ) - 4 := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  rw [(isTransmissionRegularOf_completeBipartiteGraph_same hm).distSignlessLapSpectralRadius_eq,
    Nat.cast_sub (by omega : 2 ≤ 3 * m)]; push_cast; ring

/-- For even `n ≥ 2`, `completeBipartiteGraph (Fin (n / 2)) (Fin (n / 2))` (`K_{n/2, n/2}`) has
distance signless Laplacian spectral radius `3 * n - 4`. -/
theorem distSignlessLapSpectralRadius_completeBipartiteGraph_half {n : ℕ} (hn : 2 ≤ n)
    (heven : Even n) :
    (completeBipartiteGraph (Fin (n / 2)) (Fin (n / 2))).distSignlessLapSpectralRadius =
      3 * (n : ℝ) - 4 := by
  obtain ⟨m, rfl⟩ := heven
  rw [show (m + m) / 2 = m by omega,
    distSignlessLapSpectralRadius_completeBipartiteGraph_same (by omega)]; push_cast; ring

private def cycleGraphAddRightAut {m : ℕ} (a : Fin (m + 2)) :
    SimpleGraph.cycleGraph (m + 2) ≃g SimpleGraph.cycleGraph (m + 2) where
  toEquiv := Equiv.addRight a
  map_rel_iff' {u v} := by
    change (SimpleGraph.cycleGraph (m + 2)).Adj (u + a) (v + a) ↔
      (SimpleGraph.cycleGraph (m + 2)).Adj u v
    simp only [SimpleGraph.cycleGraph_adj]
    have h1 : u + a - (v + a) = u - v := by abel
    have h2 : v + a - (u + a) = v - u := by abel
    rw [h1, h2]

private def cycleGraphNegAut (m : ℕ) :
    SimpleGraph.cycleGraph (m + 2) ≃g SimpleGraph.cycleGraph (m + 2) where
  toEquiv := Equiv.neg (Fin (m + 2))
  map_rel_iff' {u v} := by
    simp only [Equiv.neg_apply, SimpleGraph.cycleGraph_adj, neg_sub_neg]; exact or_comm

private lemma cycleGraph_forward_dist_le (m : ℕ) :
    ∀ k : ℕ, (hk : k < m + 2) → (SimpleGraph.cycleGraph (m + 2)).dist 0 ⟨k, hk⟩ ≤ k
  | 0, _ => by simp
  | k + 1, hk => by
    have hk' : k < m + 2 := Nat.lt_of_succ_lt hk
    have hadj : (SimpleGraph.cycleGraph (m + 2)).Adj ⟨k, hk'⟩ ⟨k + 1, hk⟩ := by
      rw [SimpleGraph.cycleGraph_adj']; right
      rw [Fin.sub_val_of_le (Fin.le_def.mpr (Nat.le_succ k))]
      dsimp; omega
    have hconn : (SimpleGraph.cycleGraph (m + 2)).Connected :=
      SimpleGraph.connected_cycleGraph_add_one
    have htri := hconn.dist_triangle (u := (0 : Fin (m + 2))) (v := ⟨k, hk'⟩) (w := ⟨k + 1, hk⟩)
    have hstep := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    have hih := cycleGraph_forward_dist_le m k hk'; omega

private lemma cycleGraph_circPotential_step {m : ℕ} {a b : Fin (m + 2)}
    (hadj : (SimpleGraph.cycleGraph (m + 2)).Adj a b) :
    min b.val (m + 2 - b.val) ≤ min a.val (m + 2 - a.val) + 1 := by
  have hdir : ∀ x y : Fin (m + 2), (x - y).val = 1 →
      min x.val (m + 2 - x.val) ≤ min y.val (m + 2 - y.val) + 1 ∧
        min y.val (m + 2 - y.val) ≤ min x.val (m + 2 - x.val) + 1 := fun x y h ↦ by
    by_cases hle : y.val ≤ x.val
    · rw [Fin.sub_val_of_le (Fin.le_def.mpr hle)] at h; omega
    · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (Nat.lt_of_not_ge hle))] at h; omega
  rcases SimpleGraph.cycleGraph_adj'.mp hadj with h | h
  · exact (hdir a b h).2
  · exact (hdir b a h).1

private lemma cycleGraph_circPotential_le_walk {m : ℕ} :
    ∀ {u v : Fin (m + 2)} (p : (SimpleGraph.cycleGraph (m + 2)).Walk u v),
      min v.val (m + 2 - v.val) ≤ min u.val (m + 2 - u.val) + p.length
  | _, _, .nil => by simp
  | _, _, .cons hadj q => by
    have hstep := cycleGraph_circPotential_step hadj
    have hih := cycleGraph_circPotential_le_walk q
    simp only [SimpleGraph.Walk.length_cons]; omega

private lemma cycleGraph_dist_zero {m : ℕ} (u : Fin (m + 2)) :
    (SimpleGraph.cycleGraph (m + 2)).dist 0 u = min u.val (m + 2 - u.val) := by
  refine le_antisymm ?_ ?_
  · refine le_min (cycleGraph_forward_dist_le m u.val u.isLt) ?_
    by_cases hu0 : u = 0
    · subst hu0; simp
    · have hu_pos : 0 < u.val := Nat.pos_of_ne_zero fun h ↦ hu0 (Fin.ext h)
      have hneg_iso := (cycleGraphNegAut m).dist_eq 0 u
      have hneg0 : cycleGraphNegAut m 0 = 0 := by simp [cycleGraphNegAut]
      have hnegu : (cycleGraphNegAut m u).val = m + 2 - u.val := by
        change (-u).val = m + 2 - u.val; rw [Fin.val_neg']
        have hlt : m + 2 - u.val < m + 2 := by omega
        exact Nat.mod_eq_of_lt hlt
      rw [← hneg_iso, hneg0]
      exact (cycleGraph_forward_dist_le m _ (cycleGraphNegAut m u).isLt).trans_eq hnegu
  · have hconn : (SimpleGraph.cycleGraph (m + 2)).Connected :=
      SimpleGraph.connected_cycleGraph_add_one
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist 0 u
    simpa [hp] using cycleGraph_circPotential_le_walk p

private lemma sum_range_min_sub_add_two (n : ℕ) :
    ∑ k ∈ Finset.range (n + 2), min k (n + 2 - k) =
      (∑ k ∈ Finset.range n, min k (n - k)) + n + 1 := by
  rw [Finset.sum_range_succ']; simp only [Nat.zero_min, add_zero]
  have hshift :
      ∑ j ∈ Finset.range (n + 1), min (j + 1) (n + 2 - (j + 1)) =
        ∑ j ∈ Finset.range (n + 1), (min j (n - j) + 1) :=
    Finset.sum_congr rfl fun j hj ↦ by have := Finset.mem_range.mp hj; omega
  rw [hshift, Finset.sum_range_succ, Nat.sub_self, Nat.min_zero, zero_add,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

private lemma sum_range_min_sub_eq_sq_div_four :
    ∀ n : ℕ, ∑ j ∈ Finset.range n, min j (n - j) = n ^ 2 / 4
  | 0 | 1 => by simp
  | n + 2 => by
    rw [sum_range_min_sub_add_two, sum_range_min_sub_eq_sq_div_four n]
    have hsq : (n + 2) ^ 2 = n ^ 2 + 4 * (n + 1) := by ring
    omega

/-- Every cycle graph `SimpleGraph.cycleGraph n` is `(n ^ 2 / 4)`-transmission-regular. -/
theorem isTransmissionRegularOf_cycleGraph (n : ℕ) :
    IsTransmissionRegularOf (SimpleGraph.cycleGraph n) (n ^ 2 / 4) := by
  refine isTransmissionRegularOf_iff.mpr fun u ↦ ?_
  match n with
  | 0 => exact u.elim0
  | 1 => rw [(SimpleGraph.cycleGraph 1).transmission_eq_zero_of_subsingleton u]; norm_num
  | m + 2 =>
    have hrot : (SimpleGraph.cycleGraph (m + 2)).transmission u =
        (SimpleGraph.cycleGraph (m + 2)).transmission 0 := by
      simpa [cycleGraphAddRightAut] using
        SimpleGraph.transmission_map_aut (cycleGraphAddRightAut u) 0
    have hsum :
        ∑ v : Fin (m + 2), (SimpleGraph.cycleGraph (m + 2)).dist 0 v =
          ∑ k ∈ Finset.range (m + 2), min k (m + 2 - k) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ min k (m + 2 - k)) (m + 2)]
      exact Finset.sum_congr rfl fun v _ ↦ cycleGraph_dist_zero v
    rw [hrot, SimpleGraph.transmission_def, hsum, sum_range_min_sub_eq_sq_div_four]

/-- For odd `n`, `(SimpleGraph.cycleGraph n).distSignlessLapSpectralRadius = (n ^ 2 - 1) / 2`. -/
theorem distSignlessLapSpectralRadius_cycleGraph_odd {n : ℕ} (hodd : Odd n) :
    (SimpleGraph.cycleGraph n).distSignlessLapSpectralRadius = ((n : ℝ) ^ 2 - 1) / 2 := by
  obtain ⟨k, rfl⟩ := hodd
  have : Nonempty (Fin (2 * k + 1)) := ⟨⟨0, by omega⟩⟩
  rw [(isTransmissionRegularOf_cycleGraph (2 * k + 1)).distSignlessLapSpectralRadius_eq]
  have hdiv : (2 * k + 1) ^ 2 / 4 = k * (k + 1) := by
    have : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
    omega
  rw [hdiv]; push_cast; ring

/-- For even `n`, `(SimpleGraph.cycleGraph n).distSignlessLapSpectralRadius = n ^ 2 / 2`. -/
theorem distSignlessLapSpectralRadius_cycleGraph_even {n : ℕ} (heven : Even n) :
    (SimpleGraph.cycleGraph n).distSignlessLapSpectralRadius = (n : ℝ) ^ 2 / 2 := by
  obtain ⟨k, rfl⟩ := heven
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have : Nonempty (Fin (k + k)) := ⟨⟨0, by omega⟩⟩
    rw [(isTransmissionRegularOf_cycleGraph (k + k)).distSignlessLapSpectralRadius_eq]
    have hdiv : (k + k) ^ 2 / 4 = k ^ 2 := by
      have : (k + k) ^ 2 = 4 * k ^ 2 := by ring
      omega
    rw [hdiv]; push_cast; ring

/-- Closed-form distance signless Laplacian spectral radius of the cycle graph `cycleGraph n`:
`(n ^ 2 - 1) / 2` when `n` is odd and `n ^ 2 / 2` when `n` is even. -/
theorem distSignlessLapSpectralRadius_cycleGraph (n : ℕ) [Decidable (Odd n)] :
    (SimpleGraph.cycleGraph n).distSignlessLapSpectralRadius =
      if Odd n then ((n : ℝ) ^ 2 - 1) / 2 else (n : ℝ) ^ 2 / 2 := by
  split_ifs with hodd
  · exact distSignlessLapSpectralRadius_cycleGraph_odd hodd
  · exact distSignlessLapSpectralRadius_cycleGraph_even (Nat.not_odd_iff_even.mp hodd)

end SpecialFamilies

/-! ### 6. Complete-Graph Spectral Comparison, Rigidity, and Distance-Plus-Transmission Bound -/

section CompleteGraphRigidityAndBounds

variable {V : Type*} [Fintype V]

private lemma distSignlessLapMatrix_top_mulVec [DecidableEq V] [Nonempty V] (x : V → ℝ) (v : V) :
    ((⊤ : SimpleGraph V).distSignlessLapMatrix ℝ *ᵥ x) v =
      ((Fintype.card V : ℝ) - 2) * x v + ∑ u : V, x u := by
  rw [(⊤ : SimpleGraph V).distSignlessLapMatrix_mulVec_apply_split,
    SimpleGraph.transmission_top, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have hdist : ∑ u : V, ((⊤ : SimpleGraph V).dist u v : ℝ) * x u = (∑ u : V, x u) - x v := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v), SimpleGraph.dist_self,
      Nat.cast_zero, zero_mul, zero_add]
    have herase :
        ∑ u ∈ Finset.univ.erase v, ((⊤ : SimpleGraph V).dist u v : ℝ) * x u =
          ∑ u ∈ Finset.univ.erase v, x u :=
      Finset.sum_congr rfl fun u hu ↦ by
        rw [SimpleGraph.dist_top_of_ne (Finset.mem_erase.mp hu).1, Nat.cast_one, one_mul]
    rw [herase, ← Finset.add_sum_erase Finset.univ x (Finset.mem_univ v)]; ring
  rw [hdist]; ring

private lemma dotProduct_distSignlessLapMatrix_top_mulVec [DecidableEq V] [Nonempty V]
    (x : V → ℝ) :
    x ⬝ᵥ ((⊤ : SimpleGraph V).distSignlessLapMatrix ℝ *ᵥ x) =
      ((Fintype.card V : ℝ) - 2) * (x ⬝ᵥ x) + (∑ v : V, x v) ^ 2 := by
  have h1 : x ⬝ᵥ ((⊤ : SimpleGraph V).distSignlessLapMatrix ℝ *ᵥ x) =
      ∑ v : V, (x v * (((Fintype.card V : ℝ) - 2) * x v) + x v * ∑ u : V, x u) := by
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [distSignlessLapMatrix_top_mulVec, mul_add]
  rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, sq]
  congr 1; simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dotProduct_distSignlessLapMatrix_decomp [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (x : V → ℝ) :
    x ⬝ᵥ (G.distSignlessLapMatrix ℝ *ᵥ x) =
      ((Fintype.card V : ℝ) - 2) * (x ⬝ᵥ x) + (∑ v : V, x v) ^ 2 +
        (∑ u : V, ∑ v : V,
          ((G.dist u v : ℝ) - ((⊤ : SimpleGraph V).dist u v : ℝ)) * (x u + x v) ^ 2) / 2 := by
  have hdiff := SimpleGraph.dotProduct_sub_distSignlessLapMatrix_mulVec (⊤ : SimpleGraph V) G x
  rw [Matrix.sub_mulVec, dotProduct_sub, dotProduct_distSignlessLapMatrix_top_mulVec] at hdiff
  linarith

/-- Leading distance signless Laplacian eigenvalue of `(⊤ : SimpleGraph V)` on `1 ≤ |V|`. -/
theorem distSignlessLapEigenvalues_top_zero [DecidableEq V] [Nonempty V] :
    distSignlessLapEigenvalues (⊤ : SimpleGraph V) ⟨0, Fintype.card_pos⟩ =
      2 * ((Fintype.card V : ℝ) - 1) := by
  rw [distSignlessLapEigenvalues_zero_eq, SimpleGraph.distSignlessLapSpectralRadius_top]

/-- Every non-leading distance signless Laplacian eigenvalue (`1 ≤ i.1`) of `(⊤ : SimpleGraph V)`
equals `|V| - 2`. -/
theorem distSignlessLapEigenvalues_top_of_pos [DecidableEq V] (i : Fin (Fintype.card V))
    (hi : 0 < i.val) :
    distSignlessLapEigenvalues (⊤ : SimpleGraph V) i = (Fintype.card V : ℝ) - 2 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by have := i.2; omega)
  let hH := (⊤ : SimpleGraph V).isHermitian_distSignlessLapMatrix ℝ
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hlow : ∀ k : Fin (Fintype.card V),
      (Fintype.card V : ℝ) - 2 ≤ distSignlessLapEigenvalues (⊤ : SimpleGraph V) k := fun k ↦ by
    let b : V → ℝ := ⇑(hH.eigenvectorBasis (e k))
    have hb1 : b ⬝ᵥ b = 1 := by
      have hnorm := hH.eigenvectorBasis.orthonormal.1 (e k)
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hnorm
      simpa [dotProduct, b, sq] using hnorm
    have hdot : b ⬝ᵥ ((⊤ : SimpleGraph V).distSignlessLapMatrix ℝ *ᵥ b) =
        distSignlessLapEigenvalues (⊤ : SimpleGraph V) k := by
      rw [hH.mulVec_eigenvectorBasis (e k), dotProduct_smul, smul_eq_mul, hb1, mul_one,
        hH.eigenvalues_apply_equivOfCardEq, distSignlessLapEigenvalues_def]
    rw [dotProduct_distSignlessLapMatrix_top_mulVec, hb1, mul_one] at hdot
    nlinarith [sq_nonneg (∑ v : V, b v)]
  have htrace : ∑ k : Fin (Fintype.card V), distSignlessLapEigenvalues (⊤ : SimpleGraph V) k =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    have hsum : ∑ k : Fin (Fintype.card V), distSignlessLapEigenvalues (⊤ : SimpleGraph V) k =
        ∑ v : V, hH.eigenvalues v := by
      rw [distSignlessLapEigenvalues_def]
      exact Fintype.sum_equiv e _ _ fun k ↦ (hH.eigenvalues_apply_equivOfCardEq k).symm
    have htr_eq : ∑ v : V, hH.eigenvalues v =
        ((⊤ : SimpleGraph V).distSignlessLapMatrix ℝ).trace := by
      simpa using hH.trace_eq_sum_eigenvalues.symm
    rw [hsum, htr_eq]
    simp only [Matrix.trace, Matrix.diag_apply, SimpleGraph.distSignlessLapMatrix_apply_eq,
      SimpleGraph.transmission_top, Nat.cast_sub Fintype.card_pos, Nat.cast_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have hi_mem : i ∈ Finset.univ.erase i₀ :=
    Finset.mem_erase.mpr ⟨fun h ↦ by simp [h, i₀] at hi, Finset.mem_univ i⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
    distSignlessLapEigenvalues_top_zero] at htrace
  have hcard_erase :
      ((Finset.univ.erase i₀).card : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have hsum_erase :
      ∑ k ∈ Finset.univ.erase i₀, distSignlessLapEigenvalues (⊤ : SimpleGraph V) k =
        ∑ _k ∈ Finset.univ.erase i₀, ((Fintype.card V : ℝ) - 2) := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard_erase]; linarith
  exact ((Finset.sum_eq_sum_iff_of_le fun k _ ↦ hlow k).mp hsum_erase.symm i hi_mem).symm

/-- For any connected finite simple graph `G`, `Q_D(G) - Q_D(⊤)` is positive semidefinite. -/
theorem posSemidef_distSignlessLapMatrix_sub_top [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) :
    (G.distSignlessLapMatrix ℝ - (⊤ : SimpleGraph V).distSignlessLapMatrix ℝ).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg
    ((G.isHermitian_distSignlessLapMatrix ℝ).sub
      ((⊤ : SimpleGraph V).isHermitian_distSignlessLapMatrix ℝ)) fun x ↦ ?_
  rw [star_trivial, SimpleGraph.dotProduct_sub_distSignlessLapMatrix_mulVec]
  refine div_nonneg (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_) (by norm_num)
  by_cases huv : u = v
  · subst huv; simp
  · have hd_top : ((⊤ : SimpleGraph V).dist u v : ℝ) = 1 := by
      simp [SimpleGraph.dist_top_of_ne huv]
    have hd_G : (1 : ℝ) ≤ (G.dist u v : ℝ) := by exact_mod_cast hG.pos_dist_of_ne huv
    exact mul_nonneg (by linarith) (sq_nonneg _)

/-- Weyl comparison between `G` and `⊤`: for any connected finite simple graph `G`, every ordered
distance signless Laplacian eigenvalue of `G` is at least the corresponding eigenvalue of `⊤`. -/
theorem distSignlessLapEigenvalues_top_le [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (i : Fin (Fintype.card V)) :
    distSignlessLapEigenvalues (⊤ : SimpleGraph V) i ≤ distSignlessLapEigenvalues G i :=
  ((⊤ : SimpleGraph V).isHermitian_distSignlessLapMatrix ℝ).eigenvalues₀_le_of_posSemidef_sub
    (G.isHermitian_distSignlessLapMatrix ℝ) (posSemidef_distSignlessLapMatrix_sub_top hG) i

/-- Lower bound `2 * (|V| - 1) ≤ \delta_1^Q(G)` for every connected finite simple graph `G`. -/
theorem two_mul_card_sub_one_le_distSignlessLapSpectralRadius {G : SimpleGraph V}
    (hG : G.Connected) :
    2 * ((Fintype.card V : ℝ) - 1) ≤ G.distSignlessLapSpectralRadius := by
  classical
  have : Nonempty V := hG.nonempty
  have h := distSignlessLapEigenvalues_top_le hG ⟨0, Fintype.card_pos⟩
  rwa [distSignlessLapEigenvalues_top_zero, distSignlessLapEigenvalues_zero_eq] at h

/-- Lower bound `|V| - 2 ≤ \delta_i^Q(G)` for every connected finite simple graph `G` and every
non-leading index `1 ≤ i.1` (`2 ≤ i ≤ n` in 1-based indexing). -/
theorem card_sub_two_le_distSignlessLapEigenvalues [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (i : Fin (Fintype.card V)) (hi : 1 ≤ i.val) :
    (Fintype.card V : ℝ) - 2 ≤ distSignlessLapEigenvalues G i := by
  have h := distSignlessLapEigenvalues_top_le hG i
  rwa [distSignlessLapEigenvalues_top_of_pos i hi] at h

private lemma gt_card_sub_two_of_ne_top [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    (hn : 2 ≤ Fintype.card V) (hne : G ≠ ⊤) :
    (Fintype.card V : ℝ) - 2 < distSignlessLapEigenvalues G ⟨1, hn⟩ := by
  have : Nonempty V := hG.nonempty
  refine lt_of_le_of_ne (card_sub_two_le_distSignlessLapEigenvalues hG ⟨1, hn⟩ le_rfl) fun heq ↦ ?_
  obtain ⟨a, b, hab, hnadj⟩ := SimpleGraph.ne_top_iff_exists_not_adj.mp hne
  have hd_ab : 2 ≤ G.dist a b := hG.one_lt_dist_of_ne_of_not_adj hab hnadj
  obtain ⟨p, hp_path, hp_len⟩ := hG.exists_path_of_dist a b
  have hcard3 : 3 ≤ Fintype.card V := by have := hp_path.length_lt; omega
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr (G.isHermitian_distSignlessLapMatrix ℝ)
  let w := hT.eigenvectorBasis finrank_euclideanSpace
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  let e₀ : V → ℝ := (w i₀).ofLp
  let u₁ : V → ℝ := fun _ ↦ 1
  let u₂ : V → ℝ := fun v ↦ if v = a ∨ v = b then 1 else 0
  let α : ℝ := if u₁ ⬝ᵥ e₀ = 0 then 1 else -(u₂ ⬝ᵥ e₀)
  let β : ℝ := if u₁ ⬝ᵥ e₀ = 0 then 0 else u₁ ⬝ᵥ e₀
  have hαβ_ne : ¬ (α = 0 ∧ β = 0) := fun ⟨hα, hβ⟩ ↦ by
    by_cases hu1 : u₁ ⬝ᵥ e₀ = 0 <;> simp [α, β, hu1] at hα hβ
  let x : V → ℝ := α • u₁ + β • u₂
  have hx_orth : x ⬝ᵥ e₀ = 0 := by
    simp only [x, add_dotProduct, smul_dotProduct, smul_eq_mul, α, β]
    split_ifs with hu1
    · rw [hu1, mul_zero, zero_mul, add_zero]
    · ring
  let xe : EuclideanSpace ℝ V := WithLp.toLp 2 x
  have hrepr0 : w.repr xe i₀ = 0 := by
    rw [OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    exact hx_orth
  have hnorm_sq : ∑ k : Fin (Fintype.card V), ‖w.repr xe k‖ ^ 2 = x ⬝ᵥ x := by
    have hsq := w.sum_sq_norm_inner_right xe; simp_rw [← w.repr_apply_apply] at hsq
    rw [hsq, EuclideanSpace.norm_sq_eq]; simp only [xe, Real.norm_eq_abs, dotProduct, sq]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← sq, sq_abs, sq]
  have hquad_exp : x ⬝ᵥ (G.distSignlessLapMatrix ℝ *ᵥ x) =
      ∑ k : Fin (Fintype.card V), distSignlessLapEigenvalues G k * ‖w.repr xe k‖ ^ 2 := by
    have hre := hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace xe
    have hinner : RCLike.re ⟪(G.distSignlessLapMatrix ℝ).toEuclideanLin xe, xe⟫_ℝ =
        x ⬝ᵥ (G.distSignlessLapMatrix ℝ *ᵥ x) := by
      simp only [RCLike.re_to_real, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        Matrix.toLpLin_apply, xe]
    rw [← hinner, hre]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [distSignlessLapEigenvalues_def]; rfl
  have hquad_le : x ⬝ᵥ (G.distSignlessLapMatrix ℝ *ᵥ x) ≤
      ((Fintype.card V : ℝ) - 2) * (x ⬝ᵥ x) := by
    rw [hquad_exp, ← hnorm_sq, Finset.mul_sum, heq]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases hk0 : k = i₀
    · subst hk0; simp [hrepr0]
    · refine mul_le_mul_of_nonneg_right (distSignlessLapEigenvalues_antitone G ?_) (sq_nonneg _)
      exact Fin.le_def.mpr (Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h))
  have hdecomp := dotProduct_distSignlessLapMatrix_decomp G x
  have hterm_nonneg : ∀ u v : V,
      0 ≤ ((G.dist u v : ℝ) - ((⊤ : SimpleGraph V).dist u v : ℝ)) * (x u + x v) ^ 2 := fun u v ↦ by
    by_cases huv : u = v
    · subst huv; simp
    · have hd_top : ((⊤ : SimpleGraph V).dist u v : ℝ) = 1 := by
        simp [SimpleGraph.dist_top_of_ne huv]
      have hd_G : (1 : ℝ) ≤ (G.dist u v : ℝ) := by exact_mod_cast hG.pos_dist_of_ne huv
      exact mul_nonneg (by linarith) (sq_nonneg _)
  have hab_term :
      (x a + x b) ^ 2 ≤
        ∑ u : V, ∑ v : V,
          ((G.dist u v : ℝ) - ((⊤ : SimpleGraph V).dist u v : ℝ)) * (x u + x v) ^ 2 := by
    have h1 : (x a + x b) ^ 2 ≤
        ((G.dist a b : ℝ) - ((⊤ : SimpleGraph V).dist a b : ℝ)) * (x a + x b) ^ 2 := by
      have hd_top : ((⊤ : SimpleGraph V).dist a b : ℝ) = 1 := by
        simp [SimpleGraph.dist_top_of_ne hab]
      have hd_G : (2 : ℝ) ≤ (G.dist a b : ℝ) := by exact_mod_cast hd_ab
      nlinarith [sq_nonneg (x a + x b)]
    exact h1.trans <| (Finset.single_le_sum (fun v _ ↦ hterm_nonneg a v) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (fun u _ ↦ Finset.sum_nonneg fun v _ ↦ hterm_nonneg u v)
        (Finset.mem_univ a))
  have hsum_x : ∑ v : V, x v = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (x a + x b)]) (sq_nonneg _))
  have hxab : x a + x b = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (∑ v : V, x v)]) (sq_nonneg _))
  have hxa : x a = α + β := by simp [x, u₁, u₂]
  have hxb : x b = α + β := by simp [x, u₁, u₂]
  have hβ_eq : β = -α := by linarith
  have hsum_u2 : ∑ v : V, u₂ v = 2 := by
    have hfilt : (Finset.univ.filter fun v : V ↦ v = a ∨ v = b) = ({a, b} : Finset V) := by
      ext v; simp
    simp only [u₂, Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilt,
      Finset.card_pair hab, Finset.sum_const, nsmul_eq_mul]; norm_num
  have hsum_eval : ∑ v : V, x v = (Fintype.card V : ℝ) * α + 2 * β := by
    simp only [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsum_u2, u₁, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    ring
  have hcard_ge : (3 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard3
  have hα0 : α = 0 := by nlinarith
  exact hαβ_ne ⟨hα0, by linarith⟩

/-- **Aouchiche–Hansen complete-graph rigidity**: for a connected finite simple graph `G` on at
least `2` vertices, `\delta_2^Q(G) = |V| - 2` holds if and only if `G = ⊤`. -/
theorem distSignlessLapEigenvalues_one_eq_card_sub_two_iff_eq_top [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    distSignlessLapEigenvalues G ⟨1, hn⟩ = (Fintype.card V : ℝ) - 2 ↔ G = ⊤ := by
  refine ⟨fun heq ↦ ?_, fun htop ↦ ?_⟩
  · by_contra hne; exact (gt_card_sub_two_of_ne_top hG hn hne).ne' heq
  · subst htop; exact distSignlessLapEigenvalues_top_of_pos ⟨1, hn⟩ Nat.one_pos

/-- Isomorphism form of complete-graph rigidity: for a connected finite simple graph `G` on `n ≥ 2`
vertices, `\delta_2^Q(G) = |V| - 2` holds if and only if `G` is isomorphic to
`completeGraph (Fin (Fintype.card V))`. -/
theorem distSignlessLapEigenvalues_one_eq_card_sub_two_iff_iso_completeGraph [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    distSignlessLapEigenvalues G ⟨1, hn⟩ = (Fintype.card V : ℝ) - 2 ↔
      Nonempty (G ≃g SimpleGraph.completeGraph (Fin (Fintype.card V))) := by
  rw [distSignlessLapEigenvalues_one_eq_card_sub_two_iff_eq_top hG hn]
  refine ⟨fun htop ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · subst htop
    exact ⟨{ toEquiv := Fintype.equivFin V
             map_rel_iff' := by intro a b; exact (Fintype.equivFin V).injective.ne_iff }⟩
  · rw [SimpleGraph.eq_top_iff_forall_ne_adj]
    exact fun a b hab ↦ e.map_adj_iff.mp (e.injective.ne hab)

/-- Counterexample to writing `≥` instead of `=` in the second-eigenvalue characterization of
complete graphs: `pathGraph 3` is connected on `3 ≥ 2` vertices and satisfies
`|V| - 2 ≤ \delta_2^Q(pathGraph 3)` (in fact `<`), yet `pathGraph 3 ≠ ⊤` and is not isomorphic to
`completeGraph (Fin 3)`. -/
theorem lem23_ge_typo_counterexample :
    (SimpleGraph.pathGraph 3).Connected ∧
      (Fintype.card (Fin 3) : ℝ) - 2 <
        distSignlessLapEigenvalues (SimpleGraph.pathGraph 3) ⟨1, by decide⟩ ∧
      (Fintype.card (Fin 3) : ℝ) - 2 ≤
        distSignlessLapEigenvalues (SimpleGraph.pathGraph 3) ⟨1, by decide⟩ ∧
      SimpleGraph.pathGraph 3 ≠ ⊤ ∧
      ¬ Nonempty (SimpleGraph.pathGraph 3 ≃g SimpleGraph.completeGraph (Fin 3)) := by
  have hconn : (SimpleGraph.pathGraph 3).Connected := SimpleGraph.connected_pathGraph_add_one 2
  have hne_top : SimpleGraph.pathGraph 3 ≠ ⊤ := fun htop ↦ by
    have hadj : (SimpleGraph.pathGraph 3).Adj 0 2 := by rw [htop]; decide
    simp [SimpleGraph.pathGraph_adj] at hadj
  have hlt := gt_card_sub_two_of_ne_top hconn (by decide) hne_top
  refine ⟨hconn, hlt, hlt.le, hne_top, fun ⟨e⟩ ↦ hne_top ?_⟩
  rw [SimpleGraph.eq_top_iff_forall_ne_adj]
  exact fun a b hab ↦ e.map_adj_iff.mp (e.injective.ne hab)

/-- Lower bound `\mathcal{D}_1 \le \delta_1^Q(G)` for any finite simple graph `G`. -/
theorem maxTransmission_le_distSignlessLapSpectralRadius (G : SimpleGraph V) :
    (G.maxTransmission : ℝ) ≤ G.distSignlessLapSpectralRadius := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [G.maxTransmission_eq_zero_of_subsingleton, Nat.cast_zero,
      SimpleGraph.distSignlessLapSpectralRadius_isEmpty]
  · obtain ⟨u, hu⟩ := G.exists_transmission_eq_maxTransmission
    rw [← hu]
    let c : V → ℝ := Pi.single u (1 : ℝ)
    have hc_ne : c ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [c] using congrFun h0 u)
    have hc_dot : c ⬝ᵥ c = 1 := by simp [c]
    have hc_quad : c ⬝ᵥ (G.distSignlessLapMatrix ℝ *ᵥ c) = (G.transmission u : ℝ) := by
      simp [c]
    exact G.le_distSignlessLapSpectralRadius_of_dotProduct_mulVec hc_ne
      (by rw [hc_dot, hc_quad, mul_one])

private lemma perron_quadratic_split {G : SimpleGraph V} (hG : G.Connected) :
    G.distSignlessLapSpectralRadius =
      (∑ v : V, hG.distSignlessLapPerronVec v ^ 2 * (G.transmission v : ℝ)) +
        hG.distSignlessLapPerronVec ⬝ᵥ (G.distanceMatrix ℝ *ᵥ hG.distSignlessLapPerronVec) := by
  classical
  let x := hG.distSignlessLapPerronVec
  have hQ : G.distSignlessLapSpectralRadius = x ⬝ᵥ (G.distSignlessLapMatrix ℝ *ᵥ x) := by
    rw [hG.distSignlessLapMatrix_mulVec_perronVec, dotProduct_smul, smul_eq_mul,
      hG.distSignlessLapPerronVec_dotProduct_self, mul_one]
  rw [hQ, SimpleGraph.distSignlessLapMatrix_def, Matrix.add_mulVec, dotProduct_add]
  congr 1; rw [SimpleGraph.transmissionMatrix_def]
  simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Upper bound `\delta_1^Q(G) \le \delta_1(G) + \mathcal{D}_1` for any connected finite simple
graph `G`. -/
theorem distSignlessLapSpectralRadius_le_distSpectralRadius_add_maxTransmission
    {G : SimpleGraph V} (hG : G.Connected) :
    G.distSignlessLapSpectralRadius ≤ distSpectralRadius G + (G.maxTransmission : ℝ) := by
  let x := hG.distSignlessLapPerronVec
  have hx1 : x ⬝ᵥ x = 1 := hG.distSignlessLapPerronVec_dotProduct_self
  have hTr_le : ∑ v : V, x v ^ 2 * (G.transmission v : ℝ) ≤ (G.maxTransmission : ℝ) := by
    calc ∑ v : V, x v ^ 2 * (G.transmission v : ℝ)
        ≤ ∑ v : V, x v ^ 2 * (G.maxTransmission : ℝ) :=
          Finset.sum_le_sum fun v _ ↦
            mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (G.transmission_le_maxTransmission v))
              (sq_nonneg _)
      _ = (x ⬝ᵥ x) * (G.maxTransmission : ℝ) := by
          rw [← Finset.sum_mul]; simp [dotProduct, sq]
      _ = (G.maxTransmission : ℝ) := by rw [hx1, one_mul]
  have hD_le : x ⬝ᵥ (G.distanceMatrix ℝ *ᵥ x) ≤ distSpectralRadius G := by
    simpa [hx1, mul_one] using distSpectralRadius_dotProduct_mulVec_le G x
  linarith [perron_quadratic_split hG]

/-- For a connected finite simple graph `G`, `\delta_1^Q(G) = \delta_1(G) + \mathcal{D}_1` holds if
and only if `G` is transmission-regular. -/
theorem distSignlessLapSpectralRadius_eq_distSpectralRadius_add_maxTransmission_iff
    {G : SimpleGraph V} (hG : G.Connected) :
    G.distSignlessLapSpectralRadius = distSpectralRadius G + (G.maxTransmission : ℝ) ↔
      IsTransmissionRegular G := by
  have : Nonempty V := hG.nonempty
  refine ⟨fun heq ↦ ?_, fun hreg ↦ ?_⟩
  · let x := hG.distSignlessLapPerronVec
    have hx1 : x ⬝ᵥ x = 1 := hG.distSignlessLapPerronVec_dotProduct_self
    have hD_le : x ⬝ᵥ (G.distanceMatrix ℝ *ᵥ x) ≤ distSpectralRadius G := by
      simpa [hx1, mul_one] using distSpectralRadius_dotProduct_mulVec_le G x
    have hsum_max : ∑ v : V, x v ^ 2 * (G.maxTransmission : ℝ) = (G.maxTransmission : ℝ) := by
      rw [← Finset.sum_mul, show (∑ v : V, x v ^ 2) = x ⬝ᵥ x by simp [dotProduct, sq], hx1,
        one_mul]
    have hdiff_zero :
        ∑ v : V, x v ^ 2 * ((G.maxTransmission : ℝ) - (G.transmission v : ℝ)) = 0 := by
      have h1 :
          ∑ v : V, x v ^ 2 * ((G.maxTransmission : ℝ) - (G.transmission v : ℝ)) =
            (∑ v : V, x v ^ 2 * (G.maxTransmission : ℝ)) -
              ∑ v : V, x v ^ 2 * (G.transmission v : ℝ) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hnonneg :
          0 ≤ ∑ v : V, x v ^ 2 * ((G.maxTransmission : ℝ) - (G.transmission v : ℝ)) :=
        Finset.sum_nonneg fun v _ ↦
          mul_nonneg (sq_nonneg _)
            (sub_nonneg.mpr (Nat.cast_le.mpr (G.transmission_le_maxTransmission v)))
      linarith [perron_quadratic_split hG]
    refine isTransmissionRegular_iff.mpr
      ⟨G.maxTransmission, isTransmissionRegularOf_iff.mpr fun v ↦ ?_⟩
    have hv0 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
      mul_nonneg (sq_nonneg (x w))
        (sub_nonneg.mpr (Nat.cast_le.mpr (G.transmission_le_maxTransmission w)))).mp
      hdiff_zero v (Finset.mem_univ v)
    have hxv_pos : 0 < x v ^ 2 := sq_pos_of_pos (hG.distSignlessLapPerronVec_pos v)
    have hsub0 : (G.maxTransmission : ℝ) - (G.transmission v : ℝ) = 0 :=
      (mul_eq_zero.mp hv0).resolve_left hxv_pos.ne'
    have hcast : (G.transmission v : ℝ) = (G.maxTransmission : ℝ) := by linarith
    exact_mod_cast hcast
  · obtain ⟨k, hk⟩ := isTransmissionRegular_iff.mp hreg
    obtain ⟨u, hu⟩ := G.exists_transmission_eq_maxTransmission
    rw [hk.distSignlessLapSpectralRadius_eq, hk.distSpectralRadius_eq, ← hu,
      isTransmissionRegularOf_iff.mp hk u, two_mul]

end CompleteGraphRigidityAndBounds

end Papers.arxiv_1308_3427
