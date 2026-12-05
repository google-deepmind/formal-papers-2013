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

public import PaperLib.Combinatorics.SpectralGraph.Hofmeister
public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_1308_3427.NonnegMatrixBounds

/-!
# Sharp Bounds on the Signless Laplacian Spectral Radius of Finite Simple Graphs

Graph-theoretic applications in Section 2 of Hong and You, *Some sharp bounds on the distance
signless Laplacian spectral radius of graphs* (`arXiv:1308.3427v1`), under standard Lean axioms.
Specializing the nonnegative matrix bounds from `NonnegMatrixBounds` to the adjacency matrix
$A(G)$ and the signless Laplacian matrix $Q(G) = D(G) + A(G)$ yields sharp upper bounds on the
signless Laplacian spectral radius $q_1(G)$ together with complete equality characterizations,
exact formulas for star graphs $S_n$, counterexamples to over-strong equality claims, and strict
inequality witnesses.

## Main declarations

- **Matrix bridges for $A(G)$ and $Q(G)$**:
  `matrixRowSum_adjMatrix`, `maxRowSum_adjMatrix`, `signlessLapMatrix_eq_add_diagonal`,
  `matrixRowSum_signlessLapMatrix`, `isIrreducible_signlessLapMatrix`, `degree_pos_of_connected`.
- **Adjacency-plus-maximum-degree bound ($q_1(G) \le \lambda_1(G) + \Delta$)**:
  `signlessLapSpectralRadius_le_adjSpectralRadius_add_maxDegree`,
  `signlessLapSpectralRadius_eq_adjSpectralRadius_add_maxDegree_iff`,
  `signlessLapSpectralRadius_eq_adjSpectralRadius_add_maxDegree_iff_exists_isRegularOfDegree`.
- **Neighbor-degree sums and Maden–Das–Çevik pairwise bound**:
  `neighborDegreeSum`, `weightedRowSum_adjMatrix`, `signlessMadenPairVal`, `signlessMadenBound`,
  `signlessLapSpectralRadius_le_signlessMadenBound`,
  `signlessLapSpectralRadius_eq_signlessMadenBound_of_isRegular`,
  `signlessLapSpectralRadius_eq_signlessMadenBound_iff_const`,
  `forall_degree_add_neighborDegreeSum_div_eq_iff`,
  `signlessLapSpectralRadius_eq_signlessMadenBound_iff`.
- **Star graph formulas and counterexamples**:
  `neighborDegreeSum_starGraph_center`, `neighborDegreeSum_starGraph_leaf`,
  `neighborDegreeSum_starGraph_leaf_ne_two_mul_sub_three`,
  `isSemiRegularBipartite_starGraph`, `signlessLapSpectralRadius_starGraph`,
  `signlessMadenBound_starGraph`, `prop_error1_and_counterexample`,
  `cor26_starGraph_three_counterexample`.
- **Parameterized degree-sequence bound ($q_1(G) \le \mathrm{signlessHongYouBound}(G, i)$)**:
  `signlessHongYouBound`, `maxDiag_signlessLapMatrix`, `maxOffDiag_signlessLapMatrix`,
  `hongYouBound_signlessLapMatrix`, `signlessLapSpectralRadius_le_signlessHongYouBound`,
  `signlessLapSpectralRadius_eq_signlessHongYouBound_zero_iff`,
  `signlessLapSpectralRadius_eq_signlessHongYouBound_of_one_le_iff`.
- **Strict-inequality and non-vacuity witnesses**:
  `pathGraph_four_signlessLapSpectralRadius_lt`, `pawGraphFinFour`,
  `pawGraphFinFour_strict_bounds`, `starGraph_fin_four_hongYou_witness`.

## Source correspondence

Section 2 of `arXiv:1308.3427v1`: `\label{cor 3.1}` (lines 133–135), `\label{error1}` (lines
215–221), Example 2.1 (lines 225–227), `\label{cor 2.6}` (lines 230–236), and `\label{cor 2.9}`
(lines 344–350).

## Formalization Notes

1. **`\label{error1}` (lines 215–221)**: As noted in `arXiv:1308.3427v1`, stating equality in the
   pairwise degree/2-degree bound with the conjunction "regular *and* bipartite semi-regular" is
   refuted by $K_3$ (`prop_error1_and_counterexample`), which is connected and regular with
   $q_1(K_3) = 4$ attaining the bound while not bipartite.
2. **Example 2.1 (lines 225–227) and `\label{cor 2.6}` (lines 230–236)**: For the star graph
   $S_n$ ($n \ge 3$) with degree sequence $(n - 1, 1, \ldots, 1)$, each leaf has neighbor-degree
   sum $s_v = n - 1$ (`neighborDegreeSum_starGraph_leaf`), rather than $2n - 3$
   (`neighborDegreeSum_starGraph_leaf_ne_two_mul_sub_three`). Substituting $s_v = n - 1$ gives
   Maden's bound equal to $n = q_1(S_n)$ (`signlessMadenBound_starGraph`,
   `signlessLapSpectralRadius_starGraph`). Consequently, $S_3$ with degrees $(2, 1, 1)$ attains
   equality in `\label{cor 2.6}` without being regular (`cor26_starGraph_three_counterexample`).
   For connected graphs on at least two vertices, equality holds if and only if $G$ is regular
   *or* semi-regular bipartite (`signlessLapSpectralRadius_eq_signlessMadenBound_iff`).
-/

public section

open scoped Matrix BigOperators Finset

namespace Papers.arxiv_1308_3427

/-! ### 1. Matrix Bridges for `G.adjMatrix ℝ` and `G.signlessLapMatrix ℝ` -/

section MatrixBridges

variable {V : Type*} [Fintype V]

/-- Every vertex in a connected finite simple graph on at least two vertices has positive degree. -/
theorem degree_pos_of_connected [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (v : V) :
    0 < G.degree v := by
  obtain ⟨u, hvu⟩ := exists_ne v
  obtain ⟨w⟩ := hG v u
  cases w with
  | nil => exact absurd rfl hvu.symm
  | @cons _ b _ hab _ =>
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨b, (G.mem_neighborFinset v b).mpr hab⟩

/-- Row sum of the real adjacency matrix `G.adjMatrix ℝ` at vertex `v` equals `G.degree v`. -/
theorem matrixRowSum_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    matrixRowSum (G.adjMatrix ℝ) v = (G.degree v : ℝ) := by
  rw [← mulVec_ones_eq_matrixRowSum]
  change (G.adjMatrix ℝ *ᵥ (1 : V → ℝ)) v = (G.degree v : ℝ)
  rw [G.adjMatrix_mulVec_one, SimpleGraph.degreeVec_apply]

/-- Maximum row sum of `G.adjMatrix ℝ` on `[Nonempty V]` equals `(G.maxDegree : ℝ)`. -/
theorem maxRowSum_adjMatrix [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    maxRowSum (G.adjMatrix ℝ) = (G.maxDegree : ℝ) := by
  refine le_antisymm ?_ ?_
  · rw [maxRowSum_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun v _ ↦ ?_
    rw [matrixRowSum_adjMatrix]
    exact Nat.cast_le.mpr (G.degree_le_maxDegree v)
  · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    rw [hv, ← matrixRowSum_adjMatrix]
    exact le_maxRowSum (G.adjMatrix ℝ) v

/-- Decomposition `Q(G) = A(G) + diag(r(A(G)))` for `G.signlessLapMatrix ℝ`. -/
theorem signlessLapMatrix_eq_add_diagonal [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.signlessLapMatrix ℝ =
      G.adjMatrix ℝ + Matrix.diagonal (matrixRowSum (G.adjMatrix ℝ)) := by
  ext u v
  by_cases huv : u = v
  · subst huv
    rw [G.signlessLapMatrix_apply_eq, Matrix.add_apply, Matrix.diagonal_apply_eq,
      matrixRowSum_adjMatrix, SimpleGraph.adjMatrix_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h (G.loopless.irrefl u), zero_add]
  · rw [G.signlessLapMatrix_apply_ne ℝ huv, Matrix.add_apply, Matrix.diagonal_apply_ne _ huv,
      add_zero, SimpleGraph.adjMatrix_apply]

/-- Row sum of the real signless Laplacian matrix `G.signlessLapMatrix ℝ` at `v` is `2 * d_v`. -/
theorem matrixRowSum_signlessLapMatrix [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) :
    matrixRowSum (G.signlessLapMatrix ℝ) v = 2 * (G.degree v : ℝ) := by
  rw [signlessLapMatrix_eq_add_diagonal, matrixRowSum_add_diagonal_rowSum, matrixRowSum_adjMatrix]

/-- For a connected simple graph on `[Nontrivial V]`, `G.signlessLapMatrix ℝ` is irreducible. -/
theorem isIrreducible_signlessLapMatrix [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    (G.signlessLapMatrix ℝ).IsIrreducible := by
  rw [signlessLapMatrix_eq_add_diagonal]
  exact isIrreducible_add_diagonal hG.isIrreducible_adjMatrix fun v ↦ by
    rw [matrixRowSum_adjMatrix]
    exact Nat.cast_nonneg _

end MatrixBridges

/-! ### 2. Signless Laplacian Bound in Terms of Adjacency Spectral Radius and Maximum Degree -/

section AdjPlusMaxDegreeBound

variable {V : Type*} [Fintype V]

/-- For any finite simple graph `G`, `q_1(G) ≤ λ_1(G) + Δ(G)`. -/
theorem signlessLapSpectralRadius_le_adjSpectralRadius_add_maxDegree (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.signlessLapSpectralRadius ≤ G.adjSpectralRadius + (G.maxDegree : ℝ) := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · rw [G.signlessLapSpectralRadius_def, signlessLapMatrix_eq_add_diagonal,
      G.adjSpectralRadius_def, ← maxRowSum_adjMatrix]
    refine realSpectralRadius_add_diagonal_rowSum_le_of_nonneg (fun i j ↦ ?_) G.isSymm_adjMatrix
    simp only [SimpleGraph.adjMatrix_apply]
    split_ifs <;> norm_num

private lemma eq_bot_of_subsingleton {U : Type*} [Subsingleton U] (G : SimpleGraph U) :
    G = ⊥ := by
  ext u v
  simp [Subsingleton.elim u v]

/-- For a connected finite simple graph `G`, `q_1(G) = λ_1(G) + Δ(G)` holds iff `G` is regular. -/
theorem signlessLapSpectralRadius_eq_adjSpectralRadius_add_maxDegree_iff {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    G.signlessLapSpectralRadius = G.adjSpectralRadius + (G.maxDegree : ℝ) ↔ G.IsRegular := by
  classical
  have : Nonempty V := hG.nonempty
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · have hreg : G.IsRegularOfDegree 0 := fun v ↦ G.degree_eq_zero_of_subsingleton v
    rw [hreg.signlessLapSpectralRadius_eq, hreg.adjSpectralRadius_eq, hreg.maxDegree_eq]
    exact ⟨fun _ ↦ hreg.isRegular, fun _ ↦ by norm_num⟩
  · rw [G.signlessLapSpectralRadius_def, signlessLapMatrix_eq_add_diagonal,
      G.adjSpectralRadius_def, ← maxRowSum_adjMatrix,
      realSpectralRadius_add_diagonal_rowSum_eq_iff hG.isIrreducible_adjMatrix G.isSymm_adjMatrix]
    simp_rw [matrixRowSum_adjMatrix, Nat.cast_inj]
    refine ⟨fun hall ↦ ?_, fun ⟨d, hd⟩ u v ↦ (hd u).trans (hd v).symm⟩
    obtain ⟨v₀⟩ := hG.nonempty
    exact ⟨G.degree v₀, fun u ↦ hall u v₀⟩

/-- Existential-degree form of
`signlessLapSpectralRadius_eq_adjSpectralRadius_add_maxDegree_iff`. -/
theorem signlessLapSpectralRadius_eq_adjSpectralRadius_add_maxDegree_iff_exists_isRegularOfDegree
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    G.signlessLapSpectralRadius = G.adjSpectralRadius + (G.maxDegree : ℝ) ↔
      ∃ d : ℕ, G.IsRegularOfDegree d := by
  rw [signlessLapSpectralRadius_eq_adjSpectralRadius_add_maxDegree_iff hG, G.isRegular_def]

end AdjPlusMaxDegreeBound

/-! ### 3. Neighbor-Degree Sums, Maden–Das–Çevik Bound, and Sharp Equality Characterization -/

section SignlessMadenBound

variable {V : Type*} [Fintype V]

/-- Sum of neighbor degrees $s_v = \sum_{u \sim v} d_u$ at vertex $v$ in a finite simple graph. -/
def neighborDegreeSum (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  ∑ u ∈ G.neighborFinset v, G.degree u

/-- Definitional unfolding of `neighborDegreeSum`. -/
theorem neighborDegreeSum_def (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    neighborDegreeSum G v = ∑ u ∈ G.neighborFinset v, G.degree u := by
  rw [neighborDegreeSum]

/-- Evaluation of `neighborDegreeSum` as a sum over `G.neighborFinset v`. -/
@[simp, grind =]
theorem neighborDegreeSum_apply (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    neighborDegreeSum G v = ∑ u ∈ G.neighborFinset v, G.degree u :=
  neighborDegreeSum_def G v

/-- Graph isomorphisms preserve `neighborDegreeSum`. -/
theorem neighborDegreeSum_iso {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (v : V) :
    neighborDegreeSum G v = neighborDegreeSum H (e v) := by
  rw [neighborDegreeSum_def, neighborDegreeSum_def]
  refine Finset.sum_bij (fun u _ ↦ e u)
    (fun u hu ↦ (H.mem_neighborFinset (e v) (e u)).mpr
      (e.map_adj_iff.mpr ((G.mem_neighborFinset v u).mp hu)))
    (fun _ _ _ _ h ↦ e.injective h)
    (fun w hw ↦ ⟨e.symm w, (G.mem_neighborFinset v (e.symm w)).mpr <| by
      have hadj : H.Adj (e v) (e (e.symm w)) := by
        simpa [e.apply_symm_apply] using (H.mem_neighborFinset (e v) w).mp hw
      exact e.map_adj_iff.mp hadj, e.apply_symm_apply w⟩)
    (fun u _ ↦ (e.degree_eq u).symm)

/-- In a connected simple graph on `[Nontrivial V]`, every `neighborDegreeSum G v` is positive. -/
theorem neighborDegreeSum_pos_of_connected [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (v : V) :
    0 < neighborDegreeSum G v := by
  have hv_pos : 0 < G.degree v := degree_pos_of_connected hG v
  rw [← G.card_neighborFinset_eq_degree] at hv_pos
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hv_pos
  rw [neighborDegreeSum_def]
  exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨u, hu, degree_pos_of_connected hG u⟩

/-- Bridge identifying `weightedRowSum (G.adjMatrix ℝ) v` with `(neighborDegreeSum G v : ℝ)`. -/
theorem weightedRowSum_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    weightedRowSum (G.adjMatrix ℝ) v = (neighborDegreeSum G v : ℝ) := by
  calc weightedRowSum (G.adjMatrix ℝ) v
      = ∑ u : V, (if G.Adj v u then (G.degree u : ℝ) else 0) := by
          rw [weightedRowSum_def]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [matrixRowSum_adjMatrix, SimpleGraph.adjMatrix_apply]
          split_ifs <;> ring
    _ = ∑ u ∈ Finset.univ.filter (G.Adj v), (G.degree u : ℝ) :=
          (Finset.sum_filter (G.Adj v) fun u ↦ (G.degree u : ℝ)).symm
    _ = (neighborDegreeSum G v : ℝ) := by
          rw [neighborDegreeSum_def, Nat.cast_sum]
          congr 1
          ext u
          simp [SimpleGraph.mem_neighborFinset]

/-- Pairwise degree and neighbor-degree-sum quantity
$\frac{d_u + d_v + \sqrt{(d_u - d_v)^2 + 4 s_u s_v / (d_u d_v)}}{2}$ for vertices $u, v$. -/
noncomputable def signlessMadenPairVal (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℝ :=
  ((G.degree u : ℝ) + (G.degree v : ℝ) +
    Real.sqrt (((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 +
      4 * (neighborDegreeSum G u : ℝ) * (neighborDegreeSum G v : ℝ) /
        ((G.degree u : ℝ) * (G.degree v : ℝ)))) / 2

/-- Definitional unfolding of `signlessMadenPairVal`. -/
theorem signlessMadenPairVal_def (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    signlessMadenPairVal G u v =
      ((G.degree u : ℝ) + (G.degree v : ℝ) +
        Real.sqrt (((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 +
          4 * (neighborDegreeSum G u : ℝ) * (neighborDegreeSum G v : ℝ) /
            ((G.degree u : ℝ) * (G.degree v : ℝ)))) / 2 := by
  rw [signlessMadenPairVal]

/-- Evaluation of `signlessMadenPairVal`. -/
@[simp, grind =]
theorem signlessMadenPairVal_apply (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    signlessMadenPairVal G u v =
      ((G.degree u : ℝ) + (G.degree v : ℝ) +
        Real.sqrt (((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 +
          4 * (neighborDegreeSum G u : ℝ) * (neighborDegreeSum G v : ℝ) /
            ((G.degree u : ℝ) * (G.degree v : ℝ)))) / 2 :=
  signlessMadenPairVal_def G u v

/-- Identification of `signlessMadenPairVal G u v` with `madenPairVal (G.adjMatrix ℝ) u v`. -/
theorem signlessMadenPairVal_eq_madenPairVal (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) :
    signlessMadenPairVal G u v = madenPairVal (G.adjMatrix ℝ) u v := by
  rw [signlessMadenPairVal_def, madenPairVal_def, matrixRowSum_adjMatrix,
    matrixRowSum_adjMatrix, weightedRowSum_adjMatrix, weightedRowSum_adjMatrix]

/-- Symmetry of `signlessMadenPairVal G u v` in `u` and `v`. -/
theorem signlessMadenPairVal_symm (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    signlessMadenPairVal G u v = signlessMadenPairVal G v u := by
  rw [signlessMadenPairVal_eq_madenPairVal, signlessMadenPairVal_eq_madenPairVal,
    madenPairVal_symm]

/-- Graph isomorphisms preserve `signlessMadenPairVal`. -/
theorem signlessMadenPairVal_iso {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (u v : V) :
    signlessMadenPairVal G u v = signlessMadenPairVal H (e u) (e v) := by
  rw [signlessMadenPairVal_def, signlessMadenPairVal_def, e.degree_eq u, e.degree_eq v,
    neighborDegreeSum_iso e u, neighborDegreeSum_iso e v]

/-- Maximum pairwise degree and neighbor-degree-sum upper bound on $q_1(G)$ for `[Nonempty V]`. -/
noncomputable def signlessMadenBound [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : V × V ↦ signlessMadenPairVal G p.1 p.2

/-- Definitional unfolding of `signlessMadenBound`. -/
theorem signlessMadenBound_def [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    signlessMadenBound G =
      Finset.univ.sup' Finset.univ_nonempty fun p : V × V ↦ signlessMadenPairVal G p.1 p.2 := by
  rw [signlessMadenBound]

/-- Identification of `signlessMadenBound G` with `madenBound (G.adjMatrix ℝ)`. -/
theorem signlessMadenBound_eq_madenBound [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    signlessMadenBound G = madenBound (G.adjMatrix ℝ) := by
  rw [signlessMadenBound_def, madenBound_def]
  simp_rw [signlessMadenPairVal_eq_madenPairVal]

/-- Every vertex pair `(u, v)` is bounded above by `signlessMadenBound G`. -/
theorem signlessMadenPairVal_le_signlessMadenBound [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) :
    signlessMadenPairVal G u v ≤ signlessMadenBound G :=
  Finset.le_sup' (fun p : V × V ↦ signlessMadenPairVal G p.1 p.2) (Finset.mem_univ (u, v))

/-- Graph isomorphisms preserve `signlessMadenBound`. -/
theorem signlessMadenBound_iso {W : Type*} [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    signlessMadenBound G = signlessMadenBound H := by
  refine le_antisymm ?_ ?_
  · rw [signlessMadenBound_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ ?_
    rw [signlessMadenPairVal_iso e]
    exact signlessMadenPairVal_le_signlessMadenBound H _ _
  · rw [signlessMadenBound_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun q _ ↦ ?_
    rw [signlessMadenPairVal_iso e.symm]
    exact signlessMadenPairVal_le_signlessMadenBound G _ _

/-- On a singleton vertex type, `signlessMadenBound G = 0`. -/
theorem signlessMadenBound_of_subsingleton [Nonempty V] [Subsingleton V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    signlessMadenBound G = 0 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hpair : ∀ p : V × V, signlessMadenPairVal G p.1 p.2 = 0 := fun p ↦ by
    rw [signlessMadenPairVal_def, SimpleGraph.degree_eq_zero_of_subsingleton,
      SimpleGraph.degree_eq_zero_of_subsingleton]
    simp
  refine le_antisymm ?_
    ((hpair (v₀, v₀)).symm.trans_le (signlessMadenPairVal_le_signlessMadenBound G v₀ v₀))
  rw [signlessMadenBound_def]
  exact Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ (hpair p).le

/-- Pairwise degree and neighbor-degree-sum upper bound on $q_1(G)$ for any connected finite
simple graph on at least two vertices (`[Nontrivial V]`, where all degrees are positive). -/
theorem signlessLapSpectralRadius_le_signlessMadenBound [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    G.signlessLapSpectralRadius ≤ signlessMadenBound G := by
  classical
  rw [G.signlessLapSpectralRadius_def, signlessLapMatrix_eq_add_diagonal,
    signlessMadenBound_eq_madenBound]
  refine realSpectralRadius_add_diagonal_le_madenBound hG.isIrreducible_adjMatrix
    (fun v ↦ by simp) ?_
  rw [← signlessLapMatrix_eq_add_diagonal]
  exact G.posSemidef_signlessLapMatrix

/-- Every regular finite simple graph on `[Nonempty V]` attains `signlessMadenBound`:
`G.signlessLapSpectralRadius = signlessMadenBound G`. -/
theorem signlessLapSpectralRadius_eq_signlessMadenBound_of_isRegular [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegular) :
    G.signlessLapSpectralRadius = signlessMadenBound G := by
  obtain ⟨d, hd⟩ := hreg
  rw [hd.signlessLapSpectralRadius_eq]
  have hs : ∀ u : V, neighborDegreeSum G u = d * d := fun u ↦ by
    rw [neighborDegreeSum_def, Finset.sum_congr rfl fun w _ ↦ hd w, Finset.sum_const,
      G.card_neighborFinset_eq_degree, hd u, smul_eq_mul]
  have hpair : ∀ u v : V, signlessMadenPairVal G u v = 2 * (d : ℝ) := fun u v ↦ by
    rw [signlessMadenPairVal_def, hd u, hd v, hs u, hs v]
    rcases eq_or_ne d 0 with rfl | hd0
    · simp
    · have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
      have hrad : ((d : ℝ) - (d : ℝ)) ^ 2 +
          4 * ((d * d : ℕ) : ℝ) * ((d * d : ℕ) : ℝ) / ((d : ℝ) * (d : ℝ)) =
            (2 * (d : ℝ)) ^ 2 := by
        push_cast
        field_simp
        ring
      rw [hrad, Real.sqrt_sq (by positivity)]
      ring
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine (le_antisymm ?_
    ((hpair v₀ v₀).symm.trans_le (signlessMadenPairVal_le_signlessMadenBound G v₀ v₀))).symm
  rw [signlessMadenBound_def]
  exact Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ (hpair p.1 p.2).le

/-- On `[Nontrivial V]` with `G.Connected`, `G.signlessLapSpectralRadius = signlessMadenBound G`
holds iff $d_u + s_u / d_u$ is constant across all vertices $u \in V$. -/
theorem signlessLapSpectralRadius_eq_signlessMadenBound_iff_const [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    G.signlessLapSpectralRadius = signlessMadenBound G ↔
      ∀ u v : V,
        (G.degree u : ℝ) + (neighborDegreeSum G u : ℝ) / (G.degree u : ℝ) =
          (G.degree v : ℝ) + (neighborDegreeSum G v : ℝ) / (G.degree v : ℝ) := by
  classical
  rw [G.signlessLapSpectralRadius_def, signlessLapMatrix_eq_add_diagonal,
    signlessMadenBound_eq_madenBound,
    realSpectralRadius_add_diagonal_eq_madenBound_iff hG.isIrreducible_adjMatrix]
  simp_rw [matrixRowSum_adjMatrix, weightedRowSum_adjMatrix]

private lemma degree_add_neighborDegreeSum_div_of_part {G : SimpleGraph V} [DecidableRel G.Adj]
    {A B : Set V} {d₁ d₂ : ℕ} (hsr : G.IsSemiRegularBipartiteWith A B d₁ d₂)
    (hd₁ : 0 < d₁) {u : V} (huA : u ∈ A) :
    (G.degree u : ℝ) + (neighborDegreeSum G u : ℝ) / (G.degree u : ℝ) = (d₁ : ℝ) + (d₂ : ℝ) := by
  rcases hsr with ⟨_, _, hdisj, _, hadj, hdegA, hdegB⟩
  have hdu : G.degree u = d₁ := hdegA u huA
  have hsu : neighborDegreeSum G u = d₁ * d₂ := by
    rw [neighborDegreeSum_def]
    have hnbr : ∀ w ∈ G.neighborFinset u, G.degree w = d₂ := fun w hw ↦ by
      have huw : G.Adj u w := (G.mem_neighborFinset u w).mp hw
      have hwB : w ∈ B := (hadj u w huw).elim And.right fun ⟨huB, _⟩ ↦
        absurd huB (Set.disjoint_left.mp hdisj huA)
      exact hdegB w hwB
    rw [Finset.sum_congr rfl hnbr, Finset.sum_const, G.card_neighborFinset_eq_degree, hdu,
      smul_eq_mul]
  have hd₁_ne : (d₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd₁.ne'
  rw [hdu, hsu, Nat.cast_mul, mul_div_cancel_left₀ _ hd₁_ne]

private lemma walk_mem_extremal_union {G : SimpleGraph V} [DecidableRel G.Adj] {Δ δ : ℕ}
    (hmax : ∀ u v : V, G.degree u = Δ → G.Adj u v → G.degree v = δ)
    (hmin : ∀ u v : V, G.degree u = δ → G.Adj u v → G.degree v = Δ) :
    ∀ {x y : V}, G.Walk x y → (G.degree x = Δ ∨ G.degree x = δ) →
      (G.degree y = Δ ∨ G.degree y = δ)
  | _, _, .nil, hx => hx
  | _, _, .cons hab rest, hx =>
    walk_mem_extremal_union hmax hmin rest
      (hx.elim (fun hxΔ ↦ Or.inr (hmax _ _ hxΔ hab)) (fun hxδ ↦ Or.inl (hmin _ _ hxδ hab)))

/-- For a connected finite simple graph `G` on `[Nontrivial V]`, $d_u + s_u / d_u$ is constant
across all vertices iff `G` is regular or semi-regular bipartite. -/
theorem forall_degree_add_neighborDegreeSum_div_eq_iff [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    (∀ u v : V,
      (G.degree u : ℝ) + (neighborDegreeSum G u : ℝ) / (G.degree u : ℝ) =
        (G.degree v : ℝ) + (neighborDegreeSum G v : ℝ) / (G.degree v : ℝ)) ↔
      (G.IsRegular ∨ G.IsSemiRegularBipartite) := by
  refine ⟨fun hconst ↦ ?_, fun h ↦ ?_⟩
  · let Δ : ℕ := G.maxDegree
    let δ : ℕ := G.minDegree
    obtain ⟨u₀, hu₀_eq⟩ := G.exists_maximal_degree_vertex
    obtain ⟨w₀, hw₀_eq⟩ := G.exists_minimal_degree_vertex
    have hu₀ : G.degree u₀ = Δ := hu₀_eq.symm
    have hw₀ : G.degree w₀ = δ := hw₀_eq.symm
    have hδ_pos : 0 < δ := hw₀ ▸ degree_pos_of_connected hG w₀
    have hΔ_pos : 0 < Δ := lt_of_lt_of_le hδ_pos G.minDegree_le_maxDegree
    have hδR_pos : (0 : ℝ) < (δ : ℝ) := Nat.cast_pos.mpr hδ_pos
    have hΔR_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ_pos
    let c : ℝ := (G.degree u₀ : ℝ) + (neighborDegreeSum G u₀ : ℝ) / (G.degree u₀ : ℝ)
    have hc_eq : ∀ v : V,
        (G.degree v : ℝ) + (neighborDegreeSum G v : ℝ) / (G.degree v : ℝ) = c :=
      fun v ↦ hconst v u₀
    have hs_ge_of_max : ∀ u : V, G.degree u = Δ → Δ * δ ≤ neighborDegreeSum G u := fun u hu ↦ by
      rw [neighborDegreeSum_def]
      calc Δ * δ = ∑ _z ∈ G.neighborFinset u, δ := by
            rw [Finset.sum_const, G.card_neighborFinset_eq_degree, hu, smul_eq_mul]
        _ ≤ ∑ z ∈ G.neighborFinset u, G.degree z :=
            Finset.sum_le_sum fun z _ ↦ G.minDegree_le_degree z
    have hs_le_of_min : ∀ w : V, G.degree w = δ → neighborDegreeSum G w ≤ δ * Δ := fun w hw ↦ by
      rw [neighborDegreeSum_def]
      calc ∑ z ∈ G.neighborFinset w, G.degree z
          ≤ ∑ _z ∈ G.neighborFinset w, Δ :=
            Finset.sum_le_sum fun z _ ↦ G.degree_le_maxDegree z
        _ = δ * Δ := by rw [Finset.sum_const, G.card_neighborFinset_eq_degree, hw, smul_eq_mul]
    have hc_ge : (Δ : ℝ) + (δ : ℝ) ≤ c := by
      have hcast : (Δ : ℝ) * (δ : ℝ) ≤ (neighborDegreeSum G u₀ : ℝ) := by
        exact_mod_cast hs_ge_of_max u₀ hu₀
      have hdiv : (δ : ℝ) ≤ (neighborDegreeSum G u₀ : ℝ) / (Δ : ℝ) := by
        rw [le_div_iff₀ hΔR_pos]
        linarith
      have hcu₀ := hc_eq u₀
      rw [hu₀] at hcu₀
      linarith
    have hc_le : c ≤ (Δ : ℝ) + (δ : ℝ) := by
      have hcast : (neighborDegreeSum G w₀ : ℝ) ≤ (δ : ℝ) * (Δ : ℝ) := by
        exact_mod_cast hs_le_of_min w₀ hw₀
      have hdiv : (neighborDegreeSum G w₀ : ℝ) / (δ : ℝ) ≤ (Δ : ℝ) := by
        rw [div_le_iff₀ hδR_pos]
        linarith
      have hcw₀ := hc_eq w₀
      rw [hw₀] at hcw₀
      linarith
    have hc_val : c = (Δ : ℝ) + (δ : ℝ) := le_antisymm hc_le hc_ge
    have hnbr_max : ∀ u v : V, G.degree u = Δ → G.Adj u v → G.degree v = δ := fun u v hu huv ↦ by
      have hcu := (hc_eq u).trans hc_val
      rw [hu] at hcu
      have hdiv : (neighborDegreeSum G u : ℝ) / (Δ : ℝ) = (δ : ℝ) := by linarith
      have hmulR : (neighborDegreeSum G u : ℝ) = ((Δ * δ : ℕ) : ℝ) := by
        rw [Nat.cast_mul, mul_comm (Δ : ℝ), ← (div_eq_iff hΔR_pos.ne').mp hdiv]
      have hsum_eq : ∑ z ∈ G.neighborFinset u, G.degree z = ∑ _z ∈ G.neighborFinset u, δ := by
        rw [← neighborDegreeSum_def, Finset.sum_const, G.card_neighborFinset_eq_degree, hu,
          smul_eq_mul]
        exact Nat.cast_inj.mp hmulR
      exact ((Finset.sum_eq_sum_iff_of_le fun z _ ↦ G.minDegree_le_degree z).mp hsum_eq.symm
        v ((G.mem_neighborFinset u v).mpr huv)).symm
    have hnbr_min : ∀ u v : V, G.degree u = δ → G.Adj u v → G.degree v = Δ := fun u v hu huv ↦ by
      have hcu := (hc_eq u).trans hc_val
      rw [hu] at hcu
      have hdiv : (neighborDegreeSum G u : ℝ) / (δ : ℝ) = (Δ : ℝ) := by linarith
      have hmulR : (neighborDegreeSum G u : ℝ) = ((δ * Δ : ℕ) : ℝ) := by
        rw [Nat.cast_mul, mul_comm (δ : ℝ), ← (div_eq_iff hδR_pos.ne').mp hdiv]
      have hsum_eq : ∑ z ∈ G.neighborFinset u, G.degree z = ∑ _z ∈ G.neighborFinset u, Δ := by
        rw [← neighborDegreeSum_def, Finset.sum_const, G.card_neighborFinset_eq_degree, hu,
          smul_eq_mul]
        exact Nat.cast_inj.mp hmulR
      exact (Finset.sum_eq_sum_iff_of_le fun z _ ↦ G.degree_le_maxDegree z).mp hsum_eq
        v ((G.mem_neighborFinset u v).mpr huv)
    rcases eq_or_lt_of_le G.minDegree_le_maxDegree with hδΔ | hδ_lt_Δ
    · exact Or.inl (G.isRegular_iff_minDegree_eq_maxDegree.mpr hδΔ)
    · right
      let A : Set V := {v | G.degree v = Δ}
      let B : Set V := {v | G.degree v = δ}
      have hcover : ∀ v : V, v ∈ A ∨ v ∈ B := fun v ↦ by
        obtain ⟨wk⟩ := hG u₀ v
        exact walk_mem_extremal_union hnbr_max hnbr_min wk (Or.inl hu₀)
      refine ⟨A, B, Δ, δ, ⟨u₀, hu₀⟩, ⟨w₀, hw₀⟩, ?_, ?_, ?_, fun _ hv ↦ hv, fun _ hv ↦ hv⟩
      · refine Set.disjoint_left.mpr fun v hvA hvB ↦ ?_
        change G.degree v = Δ at hvA
        change G.degree v = δ at hvB
        omega
      · exact Set.ext fun v ↦ ⟨fun _ ↦ trivial, fun _ ↦ hcover v⟩
      · intro u v huv
        rcases hcover u with huA | huB
        · exact Or.inl ⟨huA, hnbr_max u v huA huv⟩
        · exact Or.inr ⟨huB, hnbr_min u v huB huv⟩
  · rcases h with ⟨d, hd⟩ | ⟨A, B, d₁, d₂, hsr⟩
    · have hs : ∀ u : V, neighborDegreeSum G u = d * d := fun u ↦ by
        rw [neighborDegreeSum_def, Finset.sum_congr rfl fun w _ ↦ hd w, Finset.sum_const,
          G.card_neighborFinset_eq_degree, hd u, smul_eq_mul]
      intro u v
      rw [hd u, hd v, hs u, hs v]
    · obtain ⟨a₀, ha₀⟩ := hsr.1
      obtain ⟨b₀, hb₀⟩ := hsr.2.1
      have hd₁_pos : 0 < d₁ := hsr.2.2.2.2.2.1 a₀ ha₀ ▸ degree_pos_of_connected hG a₀
      have hd₂_pos : 0 < d₂ := hsr.2.2.2.2.2.2 b₀ hb₀ ▸ degree_pos_of_connected hG b₀
      have hval : ∀ x : V,
          (G.degree x : ℝ) + (neighborDegreeSum G x : ℝ) / (G.degree x : ℝ) =
            (d₁ : ℝ) + (d₂ : ℝ) := fun x ↦ by
        have hxAB : x ∈ A ∪ B := by rw [hsr.2.2.2.1]; trivial
        rcases hxAB with hxA | hxB
        · exact degree_add_neighborDegreeSum_div_of_part hsr hd₁_pos hxA
        · rw [add_comm (d₁ : ℝ) (d₂ : ℝ)]
          exact degree_add_neighborDegreeSum_div_of_part hsr.symm hd₂_pos hxB
      intro u v
      rw [hval u, hval v]

/-- **Sharp Maden–Das–Çevik equality characterization**: for any connected finite simple graph `G`
on `[Nontrivial V]`, `G.signlessLapSpectralRadius = signlessMadenBound G` holds if and only if
`G` is regular or semi-regular bipartite. -/
theorem signlessLapSpectralRadius_eq_signlessMadenBound_iff [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    G.signlessLapSpectralRadius = signlessMadenBound G ↔
      G.IsRegular ∨ G.IsSemiRegularBipartite :=
  (signlessLapSpectralRadius_eq_signlessMadenBound_iff_const hG).trans
    (forall_degree_add_neighborDegreeSum_div_eq_iff hG)

end SignlessMadenBound

/-! ### 4. Star Graph `SimpleGraph.starGraph (0 : Fin n)` Formulas and Source Counterexamples -/

section StarGraphAndCounterexamples

/-- At the center `0 : Fin n` of `SimpleGraph.starGraph (0 : Fin n)` (`n ≥ 1`),
`neighborDegreeSum` equals `n - 1`. -/
theorem neighborDegreeSum_starGraph_center {n : ℕ} [NeZero n] :
    neighborDegreeSum (SimpleGraph.starGraph (0 : Fin n)) 0 = n - 1 := by
  rw [neighborDegreeSum_def]
  have hnbr : ∀ u ∈ (SimpleGraph.starGraph (0 : Fin n)).neighborFinset 0,
      (SimpleGraph.starGraph (0 : Fin n)).degree u = 1 := fun u hu ↦ by
    have hadj := ((SimpleGraph.starGraph (0 : Fin n)).mem_neighborFinset 0 u).mp hu
    exact SimpleGraph.degree_starGraph_of_ne_center
      (SimpleGraph.starGraph_adj_center_iff.mp hadj).symm
  rw [Finset.sum_congr rfl hnbr, Finset.sum_const,
    SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.degree_starGraph_center,
    Fintype.card_fin, smul_eq_mul, mul_one]

/-- At any leaf `v ≠ 0` of `SimpleGraph.starGraph (0 : Fin n)`, `neighborDegreeSum` equals
`n - 1` (the degree of the unique adjacent center `0`). -/
theorem neighborDegreeSum_starGraph_leaf {n : ℕ} [NeZero n] {v : Fin n} (hv : v ≠ 0) :
    neighborDegreeSum (SimpleGraph.starGraph (0 : Fin n)) v = n - 1 := by
  rw [neighborDegreeSum_def]
  have hfin : (SimpleGraph.starGraph (0 : Fin n)).neighborFinset v = {0} := by
    ext u
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.starGraph_adj, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ ↦ h.resolve_left hv, fun hu ↦ ⟨hu ▸ hv, Or.inr hu⟩⟩
  rw [hfin, Finset.sum_singleton, SimpleGraph.degree_starGraph_center, Fintype.card_fin]

/-- For `n ≥ 3` and any leaf `v ≠ 0` of `SimpleGraph.starGraph (0 : Fin n)`,
`neighborDegreeSum (starGraph 0) v = n - 1 ≠ 2 * n - 3`. -/
theorem neighborDegreeSum_starGraph_leaf_ne_two_mul_sub_three {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {v : Fin n} (hv : v ≠ 0) :
    neighborDegreeSum (SimpleGraph.starGraph (0 : Fin n)) v ≠ 2 * n - 3 := by
  rw [neighborDegreeSum_starGraph_leaf hv]
  omega

/-- For `2 ≤ n`, the star graph `SimpleGraph.starGraph (0 : Fin n)` is semi-regular bipartite
with parts `{0}` (degree `n - 1`) and `{0}ᶜ` (degree `1`). -/
theorem isSemiRegularBipartite_starGraph {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (SimpleGraph.starGraph (0 : Fin n)).IsSemiRegularBipartite := by
  let A : Set (Fin n) := {(0 : Fin n)}
  let B : Set (Fin n) := {(0 : Fin n)}ᶜ
  have h1_ne : (⟨1, by omega⟩ : Fin n) ≠ 0 := fun h ↦ by
    have := congrArg Fin.val h
    simp at this
  refine ⟨A, B, n - 1, 1, ⟨0, rfl⟩, ⟨⟨1, by omega⟩, h1_ne⟩, disjoint_compl_right,
    Set.union_compl_self A, (SimpleGraph.IsBipartiteWith.starGraph (0 : Fin n)).2, ?_, ?_⟩
  · rintro v rfl
    rw [SimpleGraph.degree_starGraph_center, Fintype.card_fin]
  · intro v hv
    exact SimpleGraph.degree_starGraph_of_ne_center hv

/-- For `2 ≤ n`, the signless Laplacian spectral radius of `SimpleGraph.starGraph (0 : Fin n)`
equals `(n : ℝ)`. -/
theorem signlessLapSpectralRadius_starGraph {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (SimpleGraph.starGraph (0 : Fin n)).signlessLapSpectralRadius = (n : ℝ) := by
  let G := SimpleGraph.starGraph (0 : Fin n)
  let v : Fin n → ℝ := fun u ↦ if u = 0 then (n : ℝ) - 1 else 1
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hv_pos : ∀ u : Fin n, 0 < v u := fun u ↦ by
    simp only [v]
    split_ifs <;> linarith
  have heig : G.signlessLapMatrix ℝ *ᵥ v = (n : ℝ) • v := by
    ext u
    rw [G.signlessLapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hu0 : u = 0
    · subst hu0
      have hnbr : ∀ w ∈ G.neighborFinset 0, v w = 1 := fun w hw ↦ by
        have hadj := (G.mem_neighborFinset 0 w).mp hw
        have hw0 : w ≠ 0 := (SimpleGraph.starGraph_adj_center_iff.mp hadj).symm
        simp [v, hw0]
      rw [Finset.sum_congr rfl hnbr, Finset.sum_const, G.card_neighborFinset_eq_degree,
        SimpleGraph.degree_starGraph_center, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Nat.cast_sub (by omega), Nat.cast_one]
      simp only [v, ↓reduceIte]
      ring
    · have hfin : G.neighborFinset u = {0} := by
        ext w
        simp only [G, SimpleGraph.mem_neighborFinset, SimpleGraph.starGraph_adj,
          Finset.mem_singleton]
        exact ⟨fun ⟨_, h⟩ ↦ h.resolve_left hu0, fun hw ↦ ⟨hw ▸ hu0, Or.inr hw⟩⟩
      rw [hfin, Finset.sum_singleton, SimpleGraph.degree_starGraph_of_ne_center hu0, Nat.cast_one]
      simp only [v, hu0, ↓reduceIte]
      ring
  rw [G.signlessLapSpectralRadius_def]
  exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul G.signlessLapMatrix_nonneg hv_pos heig

/-- For `2 ≤ n`, `signlessMadenBound (SimpleGraph.starGraph (0 : Fin n)) = (n : ℝ)`. -/
theorem signlessMadenBound_starGraph {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    signlessMadenBound (SimpleGraph.starGraph (0 : Fin n)) = (n : ℝ) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have heq := (signlessLapSpectralRadius_eq_signlessMadenBound_iff
    (SimpleGraph.connected_starGraph (0 : Fin n))).mpr
      (Or.inr (isSemiRegularBipartite_starGraph hn))
  rw [← heq, signlessLapSpectralRadius_starGraph hn]

/-- Counterexample on $K_3$ (`⊤ : SimpleGraph (Fin 3)`): $K_3$ is connected with nonincreasing
degrees $(2, 2, 2)$ and satisfies $q_1(K_3) = \mathrm{signlessMadenBound}(K_3) = 4$ and
`IsRegular`, yet is not semi-regular bipartite, refuting the literal conjunction
`IsRegular ∧ IsSemiRegularBipartite`. -/
theorem prop_error1_and_counterexample :
    let G : SimpleGraph (Fin 3) := ⊤
    G.Connected ∧ Antitone (G.degree ·) ∧ G.signlessLapSpectralRadius = 4 ∧
      signlessMadenBound G = 4 ∧ G.signlessLapSpectralRadius = signlessMadenBound G ∧
      G.IsRegular ∧ ¬ G.IsSemiRegularBipartite ∧ ¬ (G.IsRegular ∧ G.IsSemiRegularBipartite) := by
  let G : SimpleGraph (Fin 3) := ⊤
  have hconn : G.Connected := SimpleGraph.connected_top
  have hdeg : ∀ v : Fin 3, G.degree v = 2 := fun v ↦ by simp [G]
  have hord : Antitone (G.degree ·) := fun u v _ ↦ by dsimp only; rw [hdeg v, hdeg u]
  have hreg : G.IsRegular := SimpleGraph.isRegular_top
  have hq : G.signlessLapSpectralRadius = 4 := by
    rw [SimpleGraph.signlessLapSpectralRadius_top, Fintype.card_fin]
    norm_num
  have heq : G.signlessLapSpectralRadius = signlessMadenBound G :=
    signlessLapSpectralRadius_eq_signlessMadenBound_of_isRegular hreg
  have hm : signlessMadenBound G = 4 := heq.symm.trans hq
  have hnsr : ¬ G.IsSemiRegularBipartite :=
    SimpleGraph.completeGraph_fin_three_not_isSemiRegularBipartite
  exact ⟨hconn, hord, hq, hm, heq, hreg, hnsr, fun h ↦ hnsr h.2⟩

/-- Counterexample on $S_3$ (`SimpleGraph.starGraph (0 : Fin 3)`): $S_3$ is connected on $3 \ge 2$
vertices with nonincreasing degree sequence `![2, 1, 1]`, attains equality
$q_1(S_3) = \mathrm{signlessMadenBound}(S_3) = 3$, and is semi-regular bipartite, yet is not
regular. -/
theorem cor26_starGraph_three_counterexample :
    let G : SimpleGraph (Fin 3) := SimpleGraph.starGraph (0 : Fin 3)
    G.Connected ∧ (G.degree ·) = ![2, 1, 1] ∧ Antitone (G.degree ·) ∧
      G.signlessLapSpectralRadius = 3 ∧ signlessMadenBound G = 3 ∧
      G.signlessLapSpectralRadius = signlessMadenBound G ∧
      G.IsSemiRegularBipartite ∧ ¬ G.IsRegular := by
  let G : SimpleGraph (Fin 3) := SimpleGraph.starGraph (0 : Fin 3)
  have hconn : G.Connected := SimpleGraph.connected_starGraph 0
  have hdeg : (G.degree ·) = ![2, 1, 1] := by
    ext v
    fin_cases v <;> decide
  have hord : Antitone (G.degree ·) := by
    intro u v huv
    change G.degree v ≤ G.degree u
    rw [congrFun hdeg v, congrFun hdeg u]
    fin_cases u <;> fin_cases v <;> simp_all
  have hq : G.signlessLapSpectralRadius = 3 := by
    simpa [G] using signlessLapSpectralRadius_starGraph (n := 3) (by decide)
  have hm : signlessMadenBound G = 3 := by
    simpa [G] using signlessMadenBound_starGraph (n := 3) (by decide)
  have hsr : G.IsSemiRegularBipartite := isSemiRegularBipartite_starGraph (by decide)
  have hnreg : ¬ G.IsRegular := by
    rintro ⟨d, hd⟩
    have h0 : G.degree 0 = d := hd 0
    have h1 : G.degree 1 = d := hd 1
    rw [congrFun hdeg 0] at h0
    rw [congrFun hdeg 1] at h1
    simp at h0 h1
    omega
  exact ⟨hconn, hdeg, hord, hq, hm, hq.trans hm.symm, hsr, hnreg⟩

end StarGraphAndCounterexamples

/-! ### 5. Parameterized Degree-Sequence Bound on `Fin n` -/

section SignlessHongYouBound

/-- Parameterized degree-sequence upper bound on $q_1(G)$ for a simple graph $G$ on `Fin n`
(`0`-indexed `i : Fin n` corresponds to $1$-indexed $i + 1 \in \{1, \ldots, n\}$):
$$\frac{2 d_i + d_0 - 1 + \sqrt{(2 d_i + 1 - d_0)^2 + 8 i (d_0 - d_i)}}{2}.$$ -/
noncomputable def signlessHongYouBound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i : Fin n) : ℝ :=
  (2 * (G.degree i : ℝ) + (G.degree ⟨0, i.pos⟩ : ℝ) - 1 +
    Real.sqrt ((2 * (G.degree i : ℝ) + 1 - (G.degree ⟨0, i.pos⟩ : ℝ)) ^ 2 +
      8 * (i.1 : ℝ) * ((G.degree ⟨0, i.pos⟩ : ℝ) - (G.degree i : ℝ)))) / 2

/-- Definitional unfolding of `signlessHongYouBound`. -/
theorem signlessHongYouBound_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i : Fin n) :
    signlessHongYouBound G i =
      (2 * (G.degree i : ℝ) + (G.degree ⟨0, i.pos⟩ : ℝ) - 1 +
        Real.sqrt ((2 * (G.degree i : ℝ) + 1 - (G.degree ⟨0, i.pos⟩ : ℝ)) ^ 2 +
          8 * (i.1 : ℝ) * ((G.degree ⟨0, i.pos⟩ : ℝ) - (G.degree i : ℝ)))) / 2 := by
  rw [signlessHongYouBound]

/-- Evaluation of `signlessHongYouBound`. -/
@[simp, grind =]
theorem signlessHongYouBound_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i : Fin n) :
    signlessHongYouBound G i =
      (2 * (G.degree i : ℝ) + (G.degree ⟨0, i.pos⟩ : ℝ) - 1 +
        Real.sqrt ((2 * (G.degree i : ℝ) + 1 - (G.degree ⟨0, i.pos⟩ : ℝ)) ^ 2 +
          8 * (i.1 : ℝ) * ((G.degree ⟨0, i.pos⟩ : ℝ) - (G.degree i : ℝ)))) / 2 :=
  signlessHongYouBound_def G i

/-- When `(G.degree ·)` is antitone on `Fin n` (`0 < n`),
`maxDiag (G.signlessLapMatrix ℝ) = (G.degree ⟨0, hn⟩ : ℝ)`. -/
theorem maxDiag_signlessLapMatrix {n : ℕ} (hn : 0 < n) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hord : Antitone (G.degree ·)) :
    maxDiag (G.signlessLapMatrix ℝ) = (G.degree ⟨0, hn⟩ : ℝ) := by
  refine le_antisymm ?_
    (by simpa using apply_self_le_maxDiag (G.signlessLapMatrix ℝ) ⟨0, hn⟩)
  rw [maxDiag_def]
  split_ifs
  refine Finset.sup'_le _ _ fun l _ ↦ ?_
  rw [G.signlessLapMatrix_apply_eq]
  exact Nat.cast_le.mpr (hord (Fin.le_def.mpr (Nat.zero_le l.1)))

/-- For a connected simple graph `G` on `Fin n` with `2 ≤ n`,
`maxOffDiag (G.signlessLapMatrix ℝ) = 1`. -/
theorem maxOffDiag_signlessLapMatrix {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G.Connected) :
    maxOffDiag (G.signlessLapMatrix ℝ) = 1 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  let u₀ : Fin n := ⟨0, by omega⟩
  have hpos : 0 < G.degree u₀ := degree_pos_of_connected hG u₀
  rw [← G.card_neighborFinset_eq_degree] at hpos
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hpos
  have hadj : G.Adj u₀ v₀ := (G.mem_neighborFinset u₀ v₀).mp hv₀
  have hne : u₀ ≠ v₀ := G.ne_of_adj hadj
  refine le_antisymm ?_ ?_
  · rw [maxOffDiag_def]
    split_ifs
    refine Finset.sup'_le _ _ fun p hp ↦ ?_
    have hp_ne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    rw [G.signlessLapMatrix_apply_ne ℝ hp_ne]
    split_ifs <;> norm_num
  · have hle := apply_le_maxOffDiag_of_ne (G.signlessLapMatrix ℝ) hne
    rwa [G.signlessLapMatrix_apply_ne ℝ hne, ite_eq_left_iff.mpr fun h ↦ absurd hadj h] at hle

/-- For a connected simple graph `G` on `Fin n` with `2 ≤ n` and `Antitone (G.degree ·)`,
`hongYouBound (G.signlessLapMatrix ℝ) i = signlessHongYouBound G i`. -/
theorem hongYouBound_signlessLapMatrix {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G.Connected) (hord : Antitone (G.degree ·)) (i : Fin n) :
    hongYouBound (G.signlessLapMatrix ℝ) i = signlessHongYouBound G i := by
  rw [hongYouBound_def, signlessHongYouBound_def, matrixRowSum_signlessLapMatrix,
    matrixRowSum_signlessLapMatrix, maxDiag_signlessLapMatrix i.pos hord,
    maxOffDiag_signlessLapMatrix hn hG]
  congr 2
  congr 1
  ring

private lemma antitone_matrixRowSum_signlessLapMatrix {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hord : Antitone (G.degree ·)) :
    Antitone (matrixRowSum (G.signlessLapMatrix ℝ)) := fun u v huv ↦ by
  rw [matrixRowSum_signlessLapMatrix, matrixRowSum_signlessLapMatrix]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hord huv)) zero_le_two

private lemma forall_rowSum_signlessLapMatrix_eq_iff_isRegular {n : ℕ} (hn : 0 < n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (∀ u v : Fin n,
      matrixRowSum (G.signlessLapMatrix ℝ) u = matrixRowSum (G.signlessLapMatrix ℝ) v) ↔
      G.IsRegular := by
  simp_rw [matrixRowSum_signlessLapMatrix, mul_eq_mul_left_iff, OfNat.ofNat_ne_zero, or_false,
    Nat.cast_inj]
  exact ⟨fun hall ↦ ⟨G.degree ⟨0, hn⟩, fun u ↦ hall u ⟨0, hn⟩⟩,
    fun ⟨d, hd⟩ u v ↦ (hd u).trans (hd v).symm⟩

/-- For any connected simple graph `G` on `Fin n` with nonincreasing degree sequence `Antitone
(G.degree ·)` and any index `i : Fin n`, `G.signlessLapSpectralRadius ≤ signlessHongYouBound G i`.
-/
theorem signlessLapSpectralRadius_le_signlessHongYouBound {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G.Connected) (hord : Antitone (G.degree ·)) (i : Fin n) :
    G.signlessLapSpectralRadius ≤ signlessHongYouBound G i := by
  rcases Nat.lt_or_ge n 2 with hn1 | hn2
  · have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr (by omega)
    have hbot : G = ⊥ := eq_bot_of_subsingleton G
    subst hbot
    have hi0 : i.1 = 0 := by omega
    rw [SimpleGraph.signlessLapSpectralRadius_bot, signlessHongYouBound_def, hi0]
    simp
  · rw [G.signlessLapSpectralRadius_def, ← hongYouBound_signlessLapMatrix hn2 hG hord i]
    exact realSpectralRadius_le_hongYouBound G.signlessLapMatrix_nonneg
      (antitone_matrixRowSum_signlessLapMatrix hord) i

/-- Equality at `i = ⟨0, hn⟩` ($1$-indexed $i = 1$): for connected `G` with `Antitone (G.degree ·)`,
`G.signlessLapSpectralRadius = signlessHongYouBound G ⟨0, hn⟩` holds iff `G` is regular. -/
theorem signlessLapSpectralRadius_eq_signlessHongYouBound_zero_iff {n : ℕ} (hn : 0 < n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : G.Connected)
    (hord : Antitone (G.degree ·)) :
    G.signlessLapSpectralRadius = signlessHongYouBound G ⟨0, hn⟩ ↔ G.IsRegular := by
  rcases Nat.lt_or_ge n 2 with hn1 | hn2
  · let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr (by omega)
    have hreg : G.IsRegularOfDegree 0 := fun v ↦ G.degree_eq_zero_of_subsingleton v
    rw [hreg.signlessLapSpectralRadius_eq, signlessHongYouBound_def, hreg ⟨0, hn⟩]
    exact ⟨fun _ ↦ hreg.isRegular, fun _ ↦ by simp⟩
  · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn2
    rw [G.signlessLapSpectralRadius_def, ← hongYouBound_signlessLapMatrix hn2 hG hord ⟨0, hn⟩,
      realSpectralRadius_eq_hongYouBound_zero_iff hn (isIrreducible_signlessLapMatrix hG)
        (antitone_matrixRowSum_signlessLapMatrix hord),
      forall_rowSum_signlessLapMatrix_eq_iff_isRegular hn G]

private lemma isHongYouExtremalBlock_signlessLapMatrix_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G.Connected) (hord : Antitone (G.degree ·)) {i : Fin n}
    (hi : 1 ≤ i.1) :
    IsHongYouExtremalBlock (G.signlessLapMatrix ℝ) i ↔
      (∀ l : Fin n, l < i → G.degree l = n - 1) ∧
        (∀ l : Fin n, i ≤ l → G.degree l = G.degree i) := by
  have hn2 : 2 ≤ n := by omega
  have hM := maxDiag_signlessLapMatrix i.pos hord
  have hN := maxOffDiag_signlessLapMatrix hn2 hG
  refine ⟨fun hblk ↦ ⟨fun j hji ↦ ?_, fun l hil ↦ ?_⟩, fun ⟨hdeg_lt, hdeg_ge⟩ ↦ ?_⟩
  · have huniv : G.IsUniversal j := fun k hjk ↦ by
      have hkj : k ≠ j := hjk.symm
      have hQ : G.signlessLapMatrix ℝ k j = 1 := by
        rcases lt_or_ge k i with hki | hik
        · exact (hblk.upper_left_off_diag_eq k j hki hji hkj).trans hN
        · exact (hblk.lower_left_eq k j hik hji).trans hN
      rw [G.signlessLapMatrix_apply_ne ℝ hkj] at hQ
      by_contra hnot
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hnot] at hQ
      exact zero_ne_one hQ
    simpa [Fintype.card_fin] using (G.degree_eq_card_sub_one j).mpr huniv
  · have hrow := hblk.row_sum_ge_eq l hil
    rw [matrixRowSum_signlessLapMatrix, matrixRowSum_signlessLapMatrix] at hrow
    have hcast : (G.degree l : ℝ) = (G.degree i : ℝ) := by linarith
    exact Nat.cast_inj.mp hcast
  · have hi0 : (⟨0, i.pos⟩ : Fin n) < i := Fin.lt_def.mpr hi
    have hd0 : G.degree ⟨0, i.pos⟩ = n - 1 := hdeg_lt ⟨0, i.pos⟩ hi0
    have huniv_of_lt : ∀ {j : Fin n}, j < i → G.IsUniversal j := fun {j} hji ↦
      (G.degree_eq_card_sub_one j).mp (by simpa [Fintype.card_fin] using hdeg_lt j hji)
    refine
      { diag_eq := fun l hli ↦ by
          rw [G.signlessLapMatrix_apply_eq, hM, hdeg_lt l hli, hd0]
        upper_left_off_diag_eq := fun l j _ hji hlj ↦ by
          have hadj : G.Adj l j := (huniv_of_lt hji hlj.symm).symm
          rw [G.signlessLapMatrix_apply_ne ℝ hlj, hN]
          exact ite_eq_left_iff.mpr fun h ↦ absurd hadj h
        lower_left_eq := fun l j hil hji ↦ by
          have hlj : l ≠ j := ne_of_gt (lt_of_lt_of_le hji hil)
          have hadj : G.Adj l j := (huniv_of_lt hji hlj.symm).symm
          rw [G.signlessLapMatrix_apply_ne ℝ hlj, hN]
          exact ite_eq_left_iff.mpr fun h ↦ absurd hadj h
        row_sum_lt_eq := fun l hli ↦ by
          rw [matrixRowSum_signlessLapMatrix, matrixRowSum_signlessLapMatrix, hdeg_lt l hli, hd0]
        row_sum_ge_eq := fun l hil ↦ by
          rw [matrixRowSum_signlessLapMatrix, matrixRowSum_signlessLapMatrix, hdeg_ge l hil] }

/-- Equality for `1 ≤ i.1` ($1$-indexed $2 \le i \le n$): for connected `G` on `Fin n` with
`Antitone (G.degree ·)`, `G.signlessLapSpectralRadius = signlessHongYouBound G i` holds iff `G` is
regular or satisfies $d_l = n - 1$ for all $l < i$ and $d_l = d_i$ for all $l \ge i$. -/
theorem signlessLapSpectralRadius_eq_signlessHongYouBound_of_one_le_iff {n : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : G.Connected)
    (hord : Antitone (G.degree ·)) {i : Fin n} (hi : 1 ≤ i.1) :
    G.signlessLapSpectralRadius = signlessHongYouBound G i ↔
      G.IsRegular ∨
        ((∀ l : Fin n, l < i → G.degree l = n - 1) ∧
          (∀ l : Fin n, i ≤ l → G.degree l = G.degree i)) := by
  have hn2 : 2 ≤ n := by omega
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn2
  rw [G.signlessLapSpectralRadius_def, ← hongYouBound_signlessLapMatrix hn2 hG hord i,
    realSpectralRadius_eq_hongYouBound_of_one_le_iff (isIrreducible_signlessLapMatrix hG)
      (antitone_matrixRowSum_signlessLapMatrix hord) hi,
    forall_rowSum_signlessLapMatrix_eq_iff_isRegular i.pos G,
    isHongYouExtremalBlock_signlessLapMatrix_iff hG hord hi]

end SignlessHongYouBound

/-! ### 6. Concrete Non-Vacuity and Strict-Inequality Witnesses on `Fin 4` -/

section Witnesses

/-- On `Fin 4`, `SimpleGraph.pathGraph 4` ($P_4$) is connected, non-regular, and not semi-regular
bipartite, so both `q_1(P_4) < λ_1(P_4) + Δ(P_4)` and `q_1(P_4) < signlessMadenBound P_4` hold
strictly. -/
theorem pathGraph_four_signlessLapSpectralRadius_lt :
    let G := SimpleGraph.pathGraph 4
    G.Connected ∧ ¬ G.IsRegular ∧ ¬ G.IsSemiRegularBipartite ∧
      G.signlessLapSpectralRadius < G.adjSpectralRadius + (G.maxDegree : ℝ) ∧
      G.signlessLapSpectralRadius < signlessMadenBound G := by
  let G := SimpleGraph.pathGraph 4
  have hconn : G.Connected := SimpleGraph.connected_pathGraph_add_one 3
  have hnreg : ¬ G.IsRegular := by
    rintro ⟨d, hd⟩
    have h0 : G.degree 0 = 1 := by decide
    have h1 : G.degree 1 = 2 := by decide
    have hd0 := hd 0
    have hd1 := hd 1
    omega
  have hnsr : ¬ G.IsSemiRegularBipartite := by
    rintro ⟨A, B, d₁, d₂, _, _, hdisj, _, hadj, hdegA, hdegB⟩
    have hd0 : G.degree 0 = 1 := by decide
    have hd2 : G.degree 2 = 2 := by decide
    rcases hadj 0 1 (by simp [G, SimpleGraph.pathGraph_adj]) with ⟨h0A, h1B⟩ | ⟨h0B, h1A⟩ <;>
      rcases hadj 1 2 (by simp [G, SimpleGraph.pathGraph_adj]) with ⟨h1A', h2B⟩ | ⟨h1B', h2A⟩
    · exact Set.disjoint_left.mp hdisj h1A' h1B
    · have := hdegA 0 h0A
      have := hdegA 2 h2A
      omega
    · have := hdegB 0 h0B
      have := hdegB 2 h2B
      omega
    · exact Set.disjoint_left.mp hdisj h1A h1B'
  have hlt_adj : G.signlessLapSpectralRadius < G.adjSpectralRadius + (G.maxDegree : ℝ) :=
    lt_of_le_of_ne (signlessLapSpectralRadius_le_adjSpectralRadius_add_maxDegree G) fun heq ↦
      hnreg ((signlessLapSpectralRadius_eq_adjSpectralRadius_add_maxDegree_iff hconn).mp heq)
  have hlt_maden : G.signlessLapSpectralRadius < signlessMadenBound G :=
    lt_of_le_of_ne (signlessLapSpectralRadius_le_signlessMadenBound hconn) fun heq ↦
      ((signlessLapSpectralRadius_eq_signlessMadenBound_iff hconn).mp heq).elim hnreg hnsr
  exact ⟨hconn, hnreg, hnsr, hlt_adj, hlt_maden⟩

/-- The paw graph on `Fin 4` (triangle `{0, 1, 2}` plus pendant edge `{0, 3}`), ordered with
strictly nonincreasing degrees `![3, 2, 2, 1]`. -/
def pawGraphFinFour : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ (u = 0 ∨ v = 0 ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rcases h.2 with rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `pawGraphFinFour.Adj`. -/
@[simp, grind =]
theorem pawGraphFinFour_adj (u v : Fin 4) :
    pawGraphFinFour.Adj u v ↔
      u ≠ v ∧ (u = 0 ∨ v = 0 ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)) :=
  Iff.rfl

/-- Decidability of adjacency in `pawGraphFinFour`. -/
instance instDecidableRelPawGraphFinFourAdj : DecidableRel pawGraphFinFour.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ≠ v ∧ (u = 0 ∨ v = 0 ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1))))

/-- On `pawGraphFinFour` (connected with antitone degree sequence `![3, 2, 2, 1]`, neither regular
nor semi-regular bipartite), all three signless Laplacian upper bounds hold with strict inequality
`<` (including every index `i : Fin 4` of `signlessHongYouBound`). -/
theorem pawGraphFinFour_strict_bounds :
    pawGraphFinFour.Connected ∧ (pawGraphFinFour.degree ·) = ![3, 2, 2, 1] ∧
      Antitone (pawGraphFinFour.degree ·) ∧ ¬ pawGraphFinFour.IsRegular ∧
      ¬ pawGraphFinFour.IsSemiRegularBipartite ∧
      pawGraphFinFour.signlessLapSpectralRadius <
        pawGraphFinFour.adjSpectralRadius + (pawGraphFinFour.maxDegree : ℝ) ∧
      pawGraphFinFour.signlessLapSpectralRadius < signlessMadenBound pawGraphFinFour ∧
      ∀ i : Fin 4,
        pawGraphFinFour.signlessLapSpectralRadius < signlessHongYouBound pawGraphFinFour i := by
  have hstar_le : SimpleGraph.starGraph (0 : Fin 4) ≤ pawGraphFinFour := fun u v huv ↦ by
    rw [SimpleGraph.starGraph_adj] at huv
    exact ⟨huv.1, huv.2.elim Or.inl (Or.inr ∘ Or.inl)⟩
  have hconn : pawGraphFinFour.Connected := (SimpleGraph.connected_starGraph 0).mono hstar_le
  have hdeg : (pawGraphFinFour.degree ·) = ![3, 2, 2, 1] := by
    ext v
    fin_cases v <;> decide
  have hord : Antitone (pawGraphFinFour.degree ·) := by
    intro u v huv
    change pawGraphFinFour.degree v ≤ pawGraphFinFour.degree u
    rw [congrFun hdeg v, congrFun hdeg u]
    fin_cases u <;> fin_cases v <;> simp_all
  have hnreg : ¬ pawGraphFinFour.IsRegular := by
    rintro ⟨d, hd⟩
    have h0 := hd 0
    have h3 := hd 3
    rw [congrFun hdeg 0] at h0
    rw [congrFun hdeg 3] at h3
    simp at h0 h3
    omega
  have hnsr : ¬ pawGraphFinFour.IsSemiRegularBipartite := by
    rintro ⟨A, B, _, _, _, _, hdisj, _, hadj, _, _⟩
    rcases hadj 0 1 (by decide) with ⟨h0A, h1B⟩ | ⟨h0B, h1A⟩ <;>
      rcases hadj 1 2 (by decide) with ⟨h1A', h2B⟩ | ⟨h1B', h2A⟩ <;>
      rcases hadj 0 2 (by decide) with ⟨h0A', h2B'⟩ | ⟨h0B', h2A'⟩
    · exact Set.disjoint_left.mp hdisj h1A' h1B
    · exact Set.disjoint_left.mp hdisj h1A' h1B
    · exact Set.disjoint_left.mp hdisj h2A h2B'
    · exact Set.disjoint_left.mp hdisj h0A h0B'
    · exact Set.disjoint_left.mp hdisj h0A' h0B
    · exact Set.disjoint_left.mp hdisj h2A' h2B
    · exact Set.disjoint_left.mp hdisj h1A h1B'
    · exact Set.disjoint_left.mp hdisj h1A h1B'
  have hlt_adj : pawGraphFinFour.signlessLapSpectralRadius <
      pawGraphFinFour.adjSpectralRadius + (pawGraphFinFour.maxDegree : ℝ) :=
    lt_of_le_of_ne (signlessLapSpectralRadius_le_adjSpectralRadius_add_maxDegree pawGraphFinFour)
      fun heq ↦ hnreg
        ((signlessLapSpectralRadius_eq_adjSpectralRadius_add_maxDegree_iff hconn).mp heq)
  have hlt_maden : pawGraphFinFour.signlessLapSpectralRadius < signlessMadenBound pawGraphFinFour :=
    lt_of_le_of_ne (signlessLapSpectralRadius_le_signlessMadenBound hconn) fun heq ↦
      ((signlessLapSpectralRadius_eq_signlessMadenBound_iff hconn).mp heq).elim hnreg hnsr
  have hlt_hy : ∀ i : Fin 4,
      pawGraphFinFour.signlessLapSpectralRadius < signlessHongYouBound pawGraphFinFour i := by
    intro i
    refine lt_of_le_of_ne (signlessLapSpectralRadius_le_signlessHongYouBound hconn hord i)
      fun heq ↦ ?_
    fin_cases i
    · exact hnreg ((signlessLapSpectralRadius_eq_signlessHongYouBound_zero_iff
        (by decide) hconn hord).mp heq)
    · rcases (signlessLapSpectralRadius_eq_signlessHongYouBound_of_one_le_iff
        hconn hord (i := 1) (by decide)).mp heq with hreg | ⟨_, hge⟩
      · exact hnreg hreg
      · have h31 := hge 3 (by decide)
        rw [congrFun hdeg 3, congrFun hdeg 1] at h31
        simp at h31
    · rcases (signlessLapSpectralRadius_eq_signlessHongYouBound_of_one_le_iff
        hconn hord (i := 2) (by decide)).mp heq with hreg | ⟨hlt, _⟩
      · exact hnreg hreg
      · have h12 := hlt 1 (by decide)
        rw [congrFun hdeg 1] at h12
        simp at h12
    · rcases (signlessLapSpectralRadius_eq_signlessHongYouBound_of_one_le_iff
        hconn hord (i := 3) (by decide)).mp heq with hreg | ⟨hlt, _⟩
      · exact hnreg hreg
      · have h13 := hlt 1 (by decide)
        rw [congrFun hdeg 1] at h13
        simp at h13
  exact ⟨hconn, hdeg, hord, hnreg, hnsr, hlt_adj, hlt_maden, hlt_hy⟩

/-- Non-vacuity witness on `SimpleGraph.starGraph (0 : Fin 4)` ($S_4$, degrees `![3, 1, 1, 1]`):
$S_4$ is connected with antitone degrees and non-regular, attains equality
`q_1(S_4) = signlessHongYouBound S_4 1 = 4` via the bidegreed universal-hub branch at `i = 1`,
and satisfies strict inequality `<` at `i = 0, 2, 3`. -/
theorem starGraph_fin_four_hongYou_witness :
    let G := SimpleGraph.starGraph (0 : Fin 4)
    G.Connected ∧ (G.degree ·) = ![3, 1, 1, 1] ∧ Antitone (G.degree ·) ∧ ¬ G.IsRegular ∧
      G.signlessLapSpectralRadius = 4 ∧
      G.signlessLapSpectralRadius = signlessHongYouBound G 1 ∧
      G.signlessLapSpectralRadius < signlessHongYouBound G 0 ∧
      G.signlessLapSpectralRadius < signlessHongYouBound G 2 ∧
      G.signlessLapSpectralRadius < signlessHongYouBound G 3 := by
  let G := SimpleGraph.starGraph (0 : Fin 4)
  have hconn : G.Connected := SimpleGraph.connected_starGraph 0
  have hdeg : (G.degree ·) = ![3, 1, 1, 1] := by
    ext v
    fin_cases v <;> decide
  have hord : Antitone (G.degree ·) := by
    intro u v huv
    change G.degree v ≤ G.degree u
    rw [congrFun hdeg v, congrFun hdeg u]
    fin_cases u <;> fin_cases v <;> simp_all
  have hnreg : ¬ G.IsRegular := by
    rintro ⟨d, hd⟩
    have h0 := hd 0
    have h1 := hd 1
    rw [congrFun hdeg 0] at h0
    rw [congrFun hdeg 1] at h1
    simp at h0 h1
    omega
  have hq : G.signlessLapSpectralRadius = 4 := by
    simpa [G] using signlessLapSpectralRadius_starGraph (n := 4) (by decide)
  have heq1 : G.signlessLapSpectralRadius = signlessHongYouBound G 1 := by
    rw [signlessLapSpectralRadius_eq_signlessHongYouBound_of_one_le_iff hconn hord
      (i := 1) (by decide)]
    refine Or.inr ⟨fun l hl ↦ ?_, fun l hl ↦ ?_⟩
    · have hl0 : l = 0 := by fin_cases l <;> simp_all
      subst hl0
      rw [congrFun hdeg 0]
      rfl
    · rw [congrFun hdeg l, congrFun hdeg 1]
      fin_cases l <;> simp_all
  have hlt0 : G.signlessLapSpectralRadius < signlessHongYouBound G 0 :=
    lt_of_le_of_ne (signlessLapSpectralRadius_le_signlessHongYouBound hconn hord 0) fun heq ↦
      hnreg ((signlessLapSpectralRadius_eq_signlessHongYouBound_zero_iff
        (by decide) hconn hord).mp heq)
  have hlt2 : G.signlessLapSpectralRadius < signlessHongYouBound G 2 :=
    lt_of_le_of_ne (signlessLapSpectralRadius_le_signlessHongYouBound hconn hord 2) fun heq ↦ by
      rcases (signlessLapSpectralRadius_eq_signlessHongYouBound_of_one_le_iff
        hconn hord (i := 2) (by decide)).mp heq with hreg | ⟨hlt, _⟩
      · exact hnreg hreg
      · have h12 := hlt 1 (by decide)
        rw [congrFun hdeg 1] at h12
        simp at h12
  have hlt3 : G.signlessLapSpectralRadius < signlessHongYouBound G 3 :=
    lt_of_le_of_ne (signlessLapSpectralRadius_le_signlessHongYouBound hconn hord 3) fun heq ↦ by
      rcases (signlessLapSpectralRadius_eq_signlessHongYouBound_of_one_le_iff
        hconn hord (i := 3) (by decide)).mp heq with hreg | ⟨hlt, _⟩
      · exact hnreg hreg
      · have h13 := hlt 1 (by decide)
        rw [congrFun hdeg 1] at h13
        simp at h13
  exact ⟨hconn, hdeg, hord, hnreg, hq, heq1, hlt0, hlt2, hlt3⟩

end Witnesses

end Papers.arxiv_1308_3427
