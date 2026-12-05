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

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Matrix.PEquiv
public import Papers.arxiv_1308_3427.DistancePreliminaries
public import Papers.arxiv_1308_3427.NonnegMatrixBounds

/-!
# Sharp Bounds on the Distance Signless Laplacian Spectral Radius of Graphs

This module formalizes the four main bounds and equality characterizations in Section 3 (lines
407–514) of Hong and You, *Some sharp bounds on the distance signless Laplacian spectral radius of
graphs* (`arXiv:1308.3427v1`), under standard Lean axioms.

## Main declarations

- **Matrix bridges and extremal transmission-ratio rigidity**:
  `matrixRowSum_distanceMatrix`, `weightedRowSum_distanceMatrix`,
  `distSignlessLapMatrix_eq_add_diagonal`, `matrixRowSum_distSignlessLapMatrix`,
  `forall_transmission_add_div_eq_iff_isTransmissionRegular`.
- **Pairwise transmission and second-distance-degree bound**:
  `distMadenPairVal`, `distMadenPairVal_def`, `distMadenPairVal_eq_madenPairVal`,
  `distMadenPairVal_symm`, `Iso.distMadenPairVal_eq`, `distMadenBound`, `distMadenBound_def`,
  `distMadenBound_eq_madenBound`, `Iso.distMadenBound_eq`,
  `distSignlessLapSpectralRadius_le_distMadenBound`,
  `distSignlessLapSpectralRadius_eq_distMadenBound_iff`.
- **Parameterized transmission-diameter bound and sharp equality**:
  `distHongYouBound`, `distHongYouBound_def`, `maxDiag_distSignlessLapMatrix`,
  `maxOffDiag_distSignlessLapMatrix`, `hongYouBound_distSignlessLapMatrix`,
  `distSignlessLapSpectralRadius_le_distHongYouBound`,
  `distSignlessLapSpectralRadius_eq_distHongYouBound_zero_iff`,
  `distSignlessLapSpectralRadius_eq_distHongYouBound_of_eq_top`,
  `distSignlessLapSpectralRadius_eq_distHongYouBound_of_iso_completeGraph`,
  `thm38_cycleGraph_four_counterexample`,
  `distSignlessLapSpectralRadius_eq_distHongYouBound_of_one_le_iff`,
  `distSignlessLapSpectralRadius_eq_distHongYouBound_iff`.
- **Diagonal-similarity transmission-ratio enclosure**:
  `transmissionRatioTerm`, `minTransmissionRatioBound`, `maxTransmissionRatioBound`,
  `minTransmissionRatioBound_le_distSignlessLapSpectralRadius`,
  `distSignlessLapSpectralRadius_le_maxTransmissionRatioBound`,
  `distSignlessLapSpectralRadius_transmissionRatio_bounds`,
  `distSignlessLapSpectralRadius_eq_minTransmissionRatioBound_iff`,
  `distSignlessLapSpectralRadius_eq_maxTransmissionRatioBound_iff`,
  `distSignlessLapSpectralRadius_eq_min_or_max_transmissionRatioBound_iff`,
  `distSignlessLapSpectralRadius_eq_min_or_max_transmissionRatioBound_iff_isTransmissionRegular`.
- **Quadratic-transmission squared-matrix enclosure**:
  `quadTransmissionTerm`, `minQuadTransmissionBound`, `maxQuadTransmissionBound`,
  `matrixRowSum_distSignlessLapMatrix_sq`, `realSpectralRadius_sq_of_isSymm_of_nonneg`,
  `minQuadTransmissionBound_le_distSignlessLapSpectralRadius`,
  `distSignlessLapSpectralRadius_le_maxQuadTransmissionBound`,
  `distSignlessLapSpectralRadius_quadTransmission_bounds`,
  `isIrreducible_distSignlessLapMatrix_sq`,
  `forall_secondDistanceDegree_add_sq_eq_iff_isTransmissionRegular`,
  `distSignlessLapSpectralRadius_eq_minQuadTransmissionBound_iff_of_sq_isIrreducible`,
  `distSignlessLapSpectralRadius_eq_maxQuadTransmissionBound_iff_of_sq_isIrreducible`,
  `distSignlessLapSpectralRadius_eq_min_or_max_quadTransmissionBound_iff_of_sq_isIrreducible`,
  `distSignlessLapSpectralRadius_eq_min_or_max_quadTransmissionBound_iff`,
  `distSignlessLapSpectralRadius_eq_min_or_max_quadTransmissionBound_iff_isTransmissionRegular`,
  `not_isIrreducible_distSignlessLapMatrix_sq_fin_one`,
  `distSignlessLapSpectralRadius_eq_min_or_max_quadTransmissionBound_iff_of_not_sq_isIrreducible`.
- **Non-transmission-regular intended-domain benchmark ($P_3$)**:
  `distSignlessLapSpectralRadius_pathGraph_three`, `reorderedPathGraph3`,
  `pathGraph_three_strict_bounds_witness`.

## Source correspondence

Corresponds to `arXiv:1308.3427v1`, Section 3 (lines 407–514) of
`Some_sharp_bounds_on_the_distance_signless_Laplacian_spectral_radius_of_graphs.tex`:
- `\label{thm 3.7}` (Theorem 3.6, lines 408–418): `distMadenPairVal`, `distMadenBound`,
  `distSignlessLapSpectralRadius_le_distMadenBound`,
  `distSignlessLapSpectralRadius_eq_distMadenBound_iff`.
- `\label{thm 3.8}` (Theorem 3.7, lines 420–432): `distHongYouBound`,
  `distSignlessLapSpectralRadius_le_distHongYouBound`,
  `distSignlessLapSpectralRadius_eq_distHongYouBound_zero_iff`,
  `distSignlessLapSpectralRadius_eq_distHongYouBound_of_eq_top`,
  `distSignlessLapSpectralRadius_eq_distHongYouBound_of_iso_completeGraph`,
  `thm38_cycleGraph_four_counterexample`,
  `distSignlessLapSpectralRadius_eq_distHongYouBound_of_one_le_iff`,
  `distSignlessLapSpectralRadius_eq_distHongYouBound_iff`.
- `\label{thm 3.2}` (Theorem 3.8, lines 435–458): `transmissionRatioTerm`,
  `minTransmissionRatioBound`, `maxTransmissionRatioBound`,
  `distSignlessLapSpectralRadius_transmissionRatio_bounds`,
  `distSignlessLapSpectralRadius_eq_min_or_max_transmissionRatioBound_iff`,
  `distSignlessLapSpectralRadius_eq_min_or_max_transmissionRatioBound_iff_isTransmissionRegular`.
- `\label{thm 3.3}` (Theorem 3.9, lines 460–513): `quadTransmissionTerm`,
  `minQuadTransmissionBound`, `maxQuadTransmissionBound`,
  `distSignlessLapSpectralRadius_quadTransmission_bounds`,
  `distSignlessLapSpectralRadius_eq_min_or_max_quadTransmissionBound_iff_of_sq_isIrreducible`,
  `distSignlessLapSpectralRadius_eq_min_or_max_quadTransmissionBound_iff_of_not_sq_isIrreducible`.

## Formalization Notes

1. **`\label{thm 3.8}` (Theorem 3.7, `arXiv:1308.3427v1`, lines 425–426)**: For $2 \le i \le n$
   (`1 ≤ i.1` in `0`-based `Fin n` indexing), the source states that equality holds if and only if
   $G \cong K_n$. Isomorphism to $K_n$ is sufficient
   (`distSignlessLapSpectralRadius_eq_distHongYouBound_of_iso_completeGraph`), and no
   non-transmission-regular connected graph can satisfy the extremal two-block condition, because
   connectivity across $\{0, \ldots, i - 1\} \sqcup \{i, \ldots, n - 1\}$ forces an edge of
   distance $1 = \mathrm{diam}(G)$. However, every transmission-regular connected graph has
   $\mathcal{D}_1 = \mathcal{D}_i$, for which the bound simplifies to $2 \mathcal{D}_1 =
   \delta_1^Q(G)$. In particular, `SimpleGraph.cycleGraph 4` ($C_4$) at $i = 1$ (`1`-indexed
   $i = 2$) attains equality $8 = 8$ while $C_4 \not\cong K_4$
   (`thm38_cycleGraph_four_counterexample`). The sharp necessary and sufficient condition for all
   $i \in \{1, \ldots, n\}$ is `IsTransmissionRegular G`
   (`distSignlessLapSpectralRadius_eq_distHongYouBound_of_one_le_iff`,
   `distSignlessLapSpectralRadius_eq_distHongYouBound_iff`).
-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_1308_3427

/-! ### 1. Matrix Bridges and Extremal Transmission-Ratio Rigidity -/

section MatrixBridgesAndRigidity

variable {V : Type*} [Fintype V]

/-- Each row sum `matrixRowSum (G.distanceMatrix ℝ) u` equals `(G.transmission u : ℝ)`. -/
theorem matrixRowSum_distanceMatrix (G : SimpleGraph V) (u : V) :
    matrixRowSum (G.distanceMatrix ℝ) u = (G.transmission u : ℝ) := by
  rw [matrixRowSum_def, sum_distanceMatrix_row]

/-- Each weighted second-row sum `weightedRowSum (G.distanceMatrix ℝ) u` equals
`(secondDistanceDegree G u : ℝ)`. -/
theorem weightedRowSum_distanceMatrix (G : SimpleGraph V) (u : V) :
    weightedRowSum (G.distanceMatrix ℝ) u = (secondDistanceDegree G u : ℝ) := by
  rw [weightedRowSum_def, secondDistanceDegree_def, Nat.cast_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by
    rw [matrixRowSum_distanceMatrix, SimpleGraph.distanceMatrix_apply, Nat.cast_mul]

/-- The real distance signless Laplacian matrix splits as `D(G) + diag(matrixRowSum D(G))`. -/
theorem distSignlessLapMatrix_eq_add_diagonal [DecidableEq V] (G : SimpleGraph V) :
    G.distSignlessLapMatrix ℝ =
      G.distanceMatrix ℝ + Matrix.diagonal (matrixRowSum (G.distanceMatrix ℝ)) := by
  rw [SimpleGraph.distSignlessLapMatrix_def, add_comm, SimpleGraph.transmissionMatrix_def]
  congr 2; ext u; exact (matrixRowSum_distanceMatrix G u).symm

/-- Each row sum of `G.distSignlessLapMatrix ℝ` equals `2 * (G.transmission u : ℝ)`. -/
theorem matrixRowSum_distSignlessLapMatrix [DecidableEq V] (G : SimpleGraph V) (u : V) :
    matrixRowSum (G.distSignlessLapMatrix ℝ) u = 2 * (G.transmission u : ℝ) := by
  rw [matrixRowSum_def, sum_distSignlessLapMatrix_row]

/-- On a connected finite simple graph `G` with `[Nontrivial V]`, the quantity
`Tr(u) + T(u) / Tr(u)` is constant across all vertices if and only if `G` is
transmission-regular. -/
theorem forall_transmission_add_div_eq_iff_isTransmissionRegular [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    (∀ u v : V,
      (G.transmission u : ℝ) + (secondDistanceDegree G u : ℝ) / (G.transmission u : ℝ) =
        (G.transmission v : ℝ) + (secondDistanceDegree G v : ℝ) / (G.transmission v : ℝ)) ↔
      IsTransmissionRegular G := by
  refine ⟨fun hconst ↦ ?_, fun hreg u v ↦ ?_⟩
  · rw [isTransmissionRegular_iff_minTransmission_eq_maxTransmission]
    by_contra hne
    have hlt : minTransmission G < G.maxTransmission :=
      lt_of_le_of_ne (minTransmission_le_maxTransmission G) hne
    obtain ⟨u, hu⟩ := G.exists_transmission_eq_maxTransmission
    obtain ⟨w, hw⟩ := exists_transmission_eq_minTransmission G
    have hmin_cast_pos : (0 : ℝ) < (minTransmission G : ℝ) :=
      Nat.cast_pos.mpr (hw ▸ hG.transmission_pos w)
    have hmax_cast_pos : (0 : ℝ) < (G.maxTransmission : ℝ) :=
      Nat.cast_pos.mpr (hu ▸ hG.transmission_pos u)
    have hTu_ge_nat : G.maxTransmission * minTransmission G ≤ secondDistanceDegree G u := by
      calc G.maxTransmission * minTransmission G
          = ∑ x : V, G.dist u x * minTransmission G := by
              rw [← hu, SimpleGraph.transmission_def, Finset.sum_mul]
        _ ≤ ∑ x : V, G.dist u x * G.transmission x :=
              Finset.sum_le_sum fun x _ ↦
                Nat.mul_le_mul_left _ (minTransmission_le_transmission G x)
        _ = secondDistanceDegree G u := (secondDistanceDegree_def G u).symm
    have hTw_le_nat : secondDistanceDegree G w ≤ minTransmission G * G.maxTransmission := by
      calc secondDistanceDegree G w
          = ∑ x : V, G.dist w x * G.transmission x := secondDistanceDegree_def G w
        _ ≤ ∑ x : V, G.dist w x * G.maxTransmission :=
              Finset.sum_le_sum fun x _ ↦
                Nat.mul_le_mul_left _ (G.transmission_le_maxTransmission x)
        _ = minTransmission G * G.maxTransmission := by
              rw [← Finset.sum_mul, ← SimpleGraph.transmission_def, hw]
    have hTu_div_ge : (minTransmission G : ℝ) ≤
        (secondDistanceDegree G u : ℝ) / (G.maxTransmission : ℝ) := by
      rw [le_div_iff₀ hmax_cast_pos, mul_comm]; exact_mod_cast hTu_ge_nat
    have hTw_div_le : (secondDistanceDegree G w : ℝ) / (minTransmission G : ℝ) ≤
        (G.maxTransmission : ℝ) := by
      rw [div_le_iff₀ hmin_cast_pos, mul_comm]; exact_mod_cast hTw_le_nat
    have heq_uw := hconst u w
    rw [hu, hw] at heq_uw
    have hTu_div_eq :
        (secondDistanceDegree G u : ℝ) / (G.maxTransmission : ℝ) = (minTransmission G : ℝ) := by
      linarith
    have hTw_div_eq :
        (secondDistanceDegree G w : ℝ) / (minTransmission G : ℝ) = (G.maxTransmission : ℝ) := by
      linarith
    have hTu_eq_nat : secondDistanceDegree G u = G.maxTransmission * minTransmission G := by
      have hreal : (secondDistanceDegree G u : ℝ) =
          (G.maxTransmission : ℝ) * (minTransmission G : ℝ) := by
        rw [div_eq_iff hmax_cast_pos.ne'] at hTu_div_eq; linarith
      exact_mod_cast hreal
    have hTw_eq_nat : secondDistanceDegree G w = minTransmission G * G.maxTransmission := by
      have hreal : (secondDistanceDegree G w : ℝ) =
          (minTransmission G : ℝ) * (G.maxTransmission : ℝ) := by
        rw [div_eq_iff hmin_cast_pos.ne'] at hTw_div_eq; linarith
      exact_mod_cast hreal
    have h_other_u : ∀ x : V, x ≠ u → G.transmission x = minTransmission G := fun x hxu ↦ by
      have hsum_eq : ∑ y : V, G.dist u y * minTransmission G =
          ∑ y : V, G.dist u y * G.transmission y := by
        rw [← Finset.sum_mul, ← SimpleGraph.transmission_def, hu, ← secondDistanceDegree_def,
          hTu_eq_nat]
      have hx_term := (Finset.sum_eq_sum_iff_of_le fun y _ ↦
        Nat.mul_le_mul_left (G.dist u y) (minTransmission_le_transmission G y)).mp
        hsum_eq x (Finset.mem_univ x)
      exact (Nat.eq_of_mul_eq_mul_left (hG.pos_dist_of_ne hxu.symm) hx_term).symm
    have h_other_w : ∀ x : V, x ≠ w → G.transmission x = G.maxTransmission := fun x hxw ↦ by
      have hsum_eq : ∑ y : V, G.dist w y * G.transmission y =
          ∑ y : V, G.dist w y * G.maxTransmission := by
        rw [← secondDistanceDegree_def, hTw_eq_nat, ← hw, SimpleGraph.transmission_def,
          Finset.sum_mul]
      have hx_term := (Finset.sum_eq_sum_iff_of_le fun y _ ↦
        Nat.mul_le_mul_left (G.dist w y) (G.transmission_le_maxTransmission y)).mp
        hsum_eq x (Finset.mem_univ x)
      exact Nat.eq_of_mul_eq_mul_left (hG.pos_dist_of_ne hxw.symm) hx_term
    have huw : u ≠ w := fun h ↦ by subst h; omega
    by_cases hex : ∃ z : V, z ≠ u ∧ z ≠ w
    · obtain ⟨z, hzu, hzw⟩ := hex
      have h1 := h_other_u z hzu
      have h2 := h_other_w z hzw
      omega
    · classical
      push Not at hex
      have huniv : (Finset.univ : Finset V) = {u, w} := by
        ext z
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        by_cases hzu : z = u
        · exact Or.inl hzu
        · exact Or.inr (hex z hzu)
      have htru : G.transmission u = G.dist u w := by
        rw [SimpleGraph.transmission_def, huniv, Finset.sum_pair huw, G.dist_self, zero_add]
      have htrw : G.transmission w = G.dist u w := by
        rw [SimpleGraph.transmission_def, huniv, Finset.sum_pair huw, G.dist_self, add_zero,
          G.dist_comm]
      omega
  · obtain ⟨k, hk⟩ := isTransmissionRegular_iff.mp hreg
    have htr : ∀ x : V, G.transmission x = k := isTransmissionRegularOf_iff.mp hk
    have hT : ∀ x : V, secondDistanceDegree G x = k * k := fun x ↦ by
      rw [secondDistanceDegree_def]
      calc ∑ y : V, G.dist x y * G.transmission y
          = ∑ y : V, G.dist x y * k := Finset.sum_congr rfl fun y _ ↦ by rw [htr y]
        _ = k * k := by rw [← Finset.sum_mul, ← SimpleGraph.transmission_def, htr x]
    rw [htr u, htr v, hT u, hT v]

end MatrixBridgesAndRigidity

/-! ### 2. Pairwise Transmission and Second-Distance-Degree Bound -/

section DistMadenBound

variable {V : Type*} [Fintype V]

/-- Pairwise transmission and second-distance-degree quantity
$\frac{\mathcal{D}_u + \mathcal{D}_v + \sqrt{(\mathcal{D}_u - \mathcal{D}_v)^2 +
4 T_u T_v / (\mathcal{D}_u \mathcal{D}_v)}}{2}$ for vertices `u, v` of `G`. -/
noncomputable def distMadenPairVal (G : SimpleGraph V) (u v : V) : ℝ :=
  ((G.transmission u : ℝ) + (G.transmission v : ℝ) +
    Real.sqrt (((G.transmission u : ℝ) - (G.transmission v : ℝ)) ^ 2 +
      4 * (secondDistanceDegree G u : ℝ) * (secondDistanceDegree G v : ℝ) /
        ((G.transmission u : ℝ) * (G.transmission v : ℝ)))) / 2

/-- Definitional unfolding of `distMadenPairVal`. -/
theorem distMadenPairVal_def (G : SimpleGraph V) (u v : V) :
    distMadenPairVal G u v =
      ((G.transmission u : ℝ) + (G.transmission v : ℝ) +
        Real.sqrt (((G.transmission u : ℝ) - (G.transmission v : ℝ)) ^ 2 +
          4 * (secondDistanceDegree G u : ℝ) * (secondDistanceDegree G v : ℝ) /
            ((G.transmission u : ℝ) * (G.transmission v : ℝ)))) / 2 := by
  rw [distMadenPairVal]

/-- Evaluation of `distMadenPairVal`. -/
@[simp, grind =] theorem distMadenPairVal_apply (G : SimpleGraph V) (u v : V) :
    distMadenPairVal G u v =
      ((G.transmission u : ℝ) + (G.transmission v : ℝ) +
        Real.sqrt (((G.transmission u : ℝ) - (G.transmission v : ℝ)) ^ 2 +
          4 * (secondDistanceDegree G u : ℝ) * (secondDistanceDegree G v : ℝ) /
            ((G.transmission u : ℝ) * (G.transmission v : ℝ)))) / 2 :=
  distMadenPairVal_def G u v

/-- `distMadenPairVal G u v` coincides with `madenPairVal (G.distanceMatrix ℝ) u v`. -/
theorem distMadenPairVal_eq_madenPairVal (G : SimpleGraph V) (u v : V) :
    distMadenPairVal G u v = madenPairVal (G.distanceMatrix ℝ) u v := by
  rw [distMadenPairVal_def, madenPairVal_def, matrixRowSum_distanceMatrix,
    matrixRowSum_distanceMatrix, weightedRowSum_distanceMatrix, weightedRowSum_distanceMatrix]

/-- Symmetry of `distMadenPairVal G u v` in `u` and `v`. -/
theorem distMadenPairVal_symm (G : SimpleGraph V) (u v : V) :
    distMadenPairVal G u v = distMadenPairVal G v u := by
  rw [distMadenPairVal_eq_madenPairVal, distMadenPairVal_eq_madenPairVal, madenPairVal_symm]

/-- Graph isomorphisms preserve `distMadenPairVal`. -/
theorem Iso.distMadenPairVal_eq {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u v : V) :
    distMadenPairVal H (e u) (e v) = distMadenPairVal G u v := by
  rw [distMadenPairVal_def, distMadenPairVal_def, e.transmission_eq u, e.transmission_eq v,
    Iso.secondDistanceDegree_eq e u, Iso.secondDistanceDegree_eq e v]

/-- Maximum pairwise transmission / second-distance-degree upper bound
$\max_{u, v \in V} \mathrm{distMadenPairVal}(G, u, v)$ on `[Nonempty V]`. -/
noncomputable def distMadenBound [Nonempty V] (G : SimpleGraph V) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : V × V ↦ distMadenPairVal G p.1 p.2

/-- Definitional unfolding of `distMadenBound`. -/
theorem distMadenBound_def [Nonempty V] (G : SimpleGraph V) :
    distMadenBound G =
      Finset.univ.sup' Finset.univ_nonempty fun p : V × V ↦ distMadenPairVal G p.1 p.2 := by
  rw [distMadenBound]

/-- Every vertex pair `(u, v)` is bounded above by `distMadenBound G`. -/
theorem distMadenPairVal_le_distMadenBound [Nonempty V] (G : SimpleGraph V) (u v : V) :
    distMadenPairVal G u v ≤ distMadenBound G :=
  Finset.le_sup' (fun p : V × V ↦ distMadenPairVal G p.1 p.2) (Finset.mem_univ (u, v))

/-- `distMadenBound G` coincides with `madenBound (G.distanceMatrix ℝ)`. -/
theorem distMadenBound_eq_madenBound [Nonempty V] (G : SimpleGraph V) :
    distMadenBound G = madenBound (G.distanceMatrix ℝ) := by
  rw [distMadenBound_def, madenBound_def]; simp_rw [distMadenPairVal_eq_madenPairVal]

/-- Graph isomorphisms preserve `distMadenBound`. -/
theorem Iso.distMadenBound_eq {W : Type*} [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    distMadenBound G = distMadenBound H := by
  rw [distMadenBound_eq_madenBound, distMadenBound_eq_madenBound, ← e.reindex_distanceMatrix ℝ]
  exact (madenBound_reindex (e : V ≃ W) (G.distanceMatrix ℝ)).symm

/-- Upper bound $\delta_1^Q(G) \le \mathrm{distMadenBound}(G)$ for any connected finite simple
graph `G` on a nontrivial vertex type `V` (where every vertex transmission is strictly positive). -/
theorem distSignlessLapSpectralRadius_le_distMadenBound [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    G.distSignlessLapSpectralRadius ≤ distMadenBound G := by
  classical
  rw [G.distSignlessLapSpectralRadius_def, distSignlessLapMatrix_eq_add_diagonal,
    distMadenBound_eq_madenBound]
  exact realSpectralRadius_add_diagonal_le_madenBound (isIrreducible_distanceMatrix hG)
    (G.distanceMatrix_self ℝ)
    (distSignlessLapMatrix_eq_add_diagonal G ▸ G.posSemidef_distSignlessLapMatrix)

/-- For a connected finite simple graph `G` on a nontrivial vertex type `V`, equality
`G.distSignlessLapSpectralRadius = distMadenBound G` holds if and only if `G` is
transmission-regular. -/
theorem distSignlessLapSpectralRadius_eq_distMadenBound_iff [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    G.distSignlessLapSpectralRadius = distMadenBound G ↔ IsTransmissionRegular G := by
  classical
  rw [G.distSignlessLapSpectralRadius_def, distSignlessLapMatrix_eq_add_diagonal,
    distMadenBound_eq_madenBound,
    realSpectralRadius_add_diagonal_eq_madenBound_iff (isIrreducible_distanceMatrix hG)]
  simp_rw [matrixRowSum_distanceMatrix, weightedRowSum_distanceMatrix]
  exact forall_transmission_add_div_eq_iff_isTransmissionRegular hG

end DistMadenBound

/-! ### 3. Parameterized Transmission-Diameter Bound and Sharp Equality -/

section DistHongYouBound

/-- Parameterized transmission-diameter upper bound
$\frac{2 \mathcal{D}_i + \mathcal{D}_0 - d + \sqrt{(2 \mathcal{D}_i + d - \mathcal{D}_0)^2 +
8 i (\mathcal{D}_0 - \mathcal{D}_i) d}}{2}$ on `SimpleGraph (Fin n)` (`0`-indexed `i : Fin n`
corresponds to $1$-indexed $i + 1 \in \{1, \ldots, n\}$). -/
noncomputable def distHongYouBound {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) : ℝ :=
  (2 * (G.transmission i : ℝ) + (G.transmission ⟨0, i.pos⟩ : ℝ) - (G.diam : ℝ) +
    Real.sqrt ((2 * (G.transmission i : ℝ) + (G.diam : ℝ) -
      (G.transmission ⟨0, i.pos⟩ : ℝ)) ^ 2 +
      8 * (i.1 : ℝ) * ((G.transmission ⟨0, i.pos⟩ : ℝ) - (G.transmission i : ℝ)) *
        (G.diam : ℝ))) / 2

/-- Definitional unfolding of `distHongYouBound`. -/
theorem distHongYouBound_def {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    distHongYouBound G i =
      (2 * (G.transmission i : ℝ) + (G.transmission ⟨0, i.pos⟩ : ℝ) - (G.diam : ℝ) +
        Real.sqrt ((2 * (G.transmission i : ℝ) + (G.diam : ℝ) -
          (G.transmission ⟨0, i.pos⟩ : ℝ)) ^ 2 +
          8 * (i.1 : ℝ) * ((G.transmission ⟨0, i.pos⟩ : ℝ) - (G.transmission i : ℝ)) *
            (G.diam : ℝ))) / 2 := by
  rw [distHongYouBound]

/-- Evaluation of `distHongYouBound`. -/
@[simp, grind =] theorem distHongYouBound_apply {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    distHongYouBound G i =
      (2 * (G.transmission i : ℝ) + (G.transmission ⟨0, i.pos⟩ : ℝ) - (G.diam : ℝ) +
        Real.sqrt ((2 * (G.transmission i : ℝ) + (G.diam : ℝ) -
          (G.transmission ⟨0, i.pos⟩ : ℝ)) ^ 2 +
          8 * (i.1 : ℝ) * ((G.transmission ⟨0, i.pos⟩ : ℝ) - (G.transmission i : ℝ)) *
            (G.diam : ℝ))) / 2 :=
  distHongYouBound_def G i

/-- When `G.transmission` is antitone on `Fin n`, `maxDiag (G.distSignlessLapMatrix ℝ)` equals
`(G.transmission ⟨0, hn⟩ : ℝ)` when `0 < n` and `0` when `n = 0`. -/
theorem maxDiag_distSignlessLapMatrix {n : ℕ} {G : SimpleGraph (Fin n)}
    (hord : Antitone G.transmission) :
    maxDiag (G.distSignlessLapMatrix ℝ) =
      if hn : 0 < n then (G.transmission ⟨0, hn⟩ : ℝ) else 0 := by
  rw [maxDiag_def]; split_ifs with hn
  · refine le_antisymm (Finset.sup'_le _ _ fun l _ ↦ ?_) ?_
    · rw [SimpleGraph.distSignlessLapMatrix_apply_eq]
      exact Nat.cast_le.mpr (hord (Fin.le_def.mpr (Nat.zero_le l.1)))
    · simpa [SimpleGraph.distSignlessLapMatrix_apply_eq] using
        Finset.le_sup' (fun k : Fin n ↦ G.distSignlessLapMatrix ℝ k k)
          (Finset.mem_univ (⟨0, hn⟩ : Fin n))
  · rfl

/-- For any connected graph `G : SimpleGraph (Fin n)`, `maxOffDiag (G.distSignlessLapMatrix ℝ)`
equals the diameter `(G.diam : ℝ)`. -/
theorem maxOffDiag_distSignlessLapMatrix {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected) :
    maxOffDiag (G.distSignlessLapMatrix ℝ) = (G.diam : ℝ) := by
  rw [maxOffDiag_def]; split_ifs with hn
  · have : Nonempty (Fin n) := hG.nonempty
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    have hediam : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hG
    refine le_antisymm (Finset.sup'_le _ _ fun p hp ↦ ?_) ?_
    · have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      rw [SimpleGraph.distSignlessLapMatrix_apply_ne G ℝ hne]
      exact Nat.cast_le.mpr (G.dist_le_diam hediam)
    · obtain ⟨u, v, huv_eq⟩ := G.exists_dist_eq_diam
      have hdiam_ne : G.diam ≠ 0 := G.diam_ne_zero_of_ediam_ne_top hediam
      have huv : u ≠ v := fun h ↦ by subst h; simp at huv_eq; exact hdiam_ne huv_eq.symm
      have hmem : (u, v) ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ (u, v), huv⟩
      have hle := Finset.le_sup'
        (fun p : Fin n × Fin n ↦ G.distSignlessLapMatrix ℝ p.1 p.2) hmem
      rwa [SimpleGraph.distSignlessLapMatrix_apply_ne G ℝ huv, huv_eq] at hle
  · have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr (by omega)
    rw [SimpleGraph.diam_eq_zero.mpr (Or.inr inferInstance), Nat.cast_zero]

/-- For a connected graph `G : SimpleGraph (Fin n)` with antitone transmissions, `hongYouBound`
applied to `G.distSignlessLapMatrix ℝ` equals `distHongYouBound G i` for every `i : Fin n`. -/
theorem hongYouBound_distSignlessLapMatrix {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    (hord : Antitone G.transmission) (i : Fin n) :
    hongYouBound (G.distSignlessLapMatrix ℝ) i = distHongYouBound G i := by
  have hM : maxDiag (G.distSignlessLapMatrix ℝ) = (G.transmission ⟨0, i.pos⟩ : ℝ) := by
    rw [maxDiag_distSignlessLapMatrix hord]; split_ifs with hn
    · rfl
    · exact False.elim (hn i.pos)
  rw [hongYouBound_def, distHongYouBound_def, matrixRowSum_distSignlessLapMatrix,
    matrixRowSum_distSignlessLapMatrix, hM, maxOffDiag_distSignlessLapMatrix hG]
  congr 2; congr 1; ring

private lemma antitone_matrixRowSum_distSignlessLapMatrix {n : ℕ} {G : SimpleGraph (Fin n)}
    (hord : Antitone G.transmission) :
    Antitone (matrixRowSum (G.distSignlessLapMatrix ℝ)) := fun u v huv ↦ by
  rw [matrixRowSum_distSignlessLapMatrix, matrixRowSum_distSignlessLapMatrix]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hord huv)) zero_le_two

private lemma forall_matrixRowSum_distSignlessLapMatrix_eq_iff {n : ℕ} [Nonempty (Fin n)]
    (G : SimpleGraph (Fin n)) :
    (∀ u v : Fin n,
      matrixRowSum (G.distSignlessLapMatrix ℝ) u =
        matrixRowSum (G.distSignlessLapMatrix ℝ) v) ↔ IsTransmissionRegular G := by
  rw [isTransmissionRegular_iff_forall_eq]
  refine ⟨fun hall u v ↦ ?_, fun hall u v ↦ ?_⟩
  · have h := hall u v
    rw [matrixRowSum_distSignlessLapMatrix, matrixRowSum_distSignlessLapMatrix] at h
    have hcast : (G.transmission u : ℝ) = (G.transmission v : ℝ) := by linarith
    exact_mod_cast hcast
  · rw [matrixRowSum_distSignlessLapMatrix, matrixRowSum_distSignlessLapMatrix, hall u v]

private lemma exists_adj_lt_ge_of_walk {n : ℕ} {G : SimpleGraph (Fin n)} {i : Fin n} :
    ∀ {u v : Fin n}, G.Walk u v → u < i → i ≤ v →
      ∃ j l : Fin n, j < i ∧ i ≤ l ∧ G.Adj j l
  | u, _, .nil, hu, hv => absurd (hu.trans_le hv) (lt_irrefl u)
  | u, _, .cons (v := w) hadj q, hu, hv =>
    if hw : w < i then exists_adj_lt_ge_of_walk q hw hv
    else ⟨u, w, hu, not_lt.mp hw, hadj⟩

/-- Parameterized upper bound $\delta_1^Q(G) \le \mathrm{distHongYouBound}(G, i)$ for any connected
graph `G : SimpleGraph (Fin n)` with antitone transmissions and any index `i : Fin n`. -/
theorem distSignlessLapSpectralRadius_le_distHongYouBound {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.Connected) (hord : Antitone G.transmission) (i : Fin n) :
    G.distSignlessLapSpectralRadius ≤ distHongYouBound G i := by
  rw [G.distSignlessLapSpectralRadius_def, ← hongYouBound_distSignlessLapMatrix hG hord i]
  exact realSpectralRadius_le_hongYouBound G.distSignlessLapMatrix_nonneg
    (antitone_matrixRowSum_distSignlessLapMatrix hord) i

/-- At `i = ⟨0, hn⟩` ($1$-indexed $i = 1$), equality
`G.distSignlessLapSpectralRadius = distHongYouBound G ⟨0, hn⟩` holds if and only if `G` is
transmission-regular. -/
theorem distSignlessLapSpectralRadius_eq_distHongYouBound_zero_iff {n : ℕ} (hn : 0 < n)
    {G : SimpleGraph (Fin n)} (hG : G.Connected) (hord : Antitone G.transmission) :
    G.distSignlessLapSpectralRadius = distHongYouBound G ⟨0, hn⟩ ↔ IsTransmissionRegular G := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rcases le_or_gt 2 n with hn2 | hn1
  · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn2
    rw [G.distSignlessLapSpectralRadius_def,
      ← hongYouBound_distSignlessLapMatrix hG hord ⟨0, hn⟩,
      realSpectralRadius_eq_hongYouBound_zero_iff hn (isIrreducible_distSignlessLapMatrix hG)
        (antitone_matrixRowSum_distSignlessLapMatrix hord),
      forall_matrixRowSum_distSignlessLapMatrix_eq_iff]
  · have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr (by omega)
    refine iff_of_true ?_ (isTransmissionRegular_subsingleton G)
    rw [SimpleGraph.distSignlessLapSpectralRadius_subsingleton,
      ← hongYouBound_distSignlessLapMatrix hG hord ⟨0, hn⟩,
      hongYouBound_zero hn G.distSignlessLapMatrix_nonneg
        (antitone_matrixRowSum_distSignlessLapMatrix hord),
      matrixRowSum_distSignlessLapMatrix, G.transmission_eq_zero_of_subsingleton,
      Nat.cast_zero, mul_zero]

/-- Sharp equality characterization for `1 ≤ i.1` ($2 \le i \le n$ in $1$-indexed notation):
for a connected graph `G : SimpleGraph (Fin n)` with antitone transmissions,
`G.distSignlessLapSpectralRadius = distHongYouBound G i` holds if and only if `G` is
transmission-regular. -/
theorem distSignlessLapSpectralRadius_eq_distHongYouBound_of_one_le_iff {n : ℕ}
    {G : SimpleGraph (Fin n)} (hG : G.Connected) (hord : Antitone G.transmission)
    {i : Fin n} (hi : 1 ≤ i.1) :
    G.distSignlessLapSpectralRadius = distHongYouBound G i ↔ IsTransmissionRegular G := by
  have : Nonempty (Fin n) := ⟨i⟩
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  rw [G.distSignlessLapSpectralRadius_def, ← hongYouBound_distSignlessLapMatrix hG hord i,
    realSpectralRadius_eq_hongYouBound_of_one_le_iff (isIrreducible_distSignlessLapMatrix hG)
      (antitone_matrixRowSum_distSignlessLapMatrix hord) hi,
    forall_matrixRowSum_distSignlessLapMatrix_eq_iff]
  refine ⟨fun h ↦ h.elim id fun hblk ↦ ?_, fun hreg ↦ Or.inl hreg⟩
  let i₀ : Fin n := ⟨0, i.pos⟩
  obtain ⟨p⟩ := hG i₀ i
  obtain ⟨j, l, hj_lt, hl_ge, hadj⟩ := exists_adj_lt_ge_of_walk p (Fin.lt_def.mpr hi) le_rfl
  have hlj_ne : l ≠ j := ne_of_gt (lt_of_lt_of_le hj_lt hl_ge)
  have hentry := hblk.lower_left_eq l j hl_ge hj_lt
  rw [SimpleGraph.distSignlessLapMatrix_apply_ne G ℝ hlj_ne, G.dist_comm,
    SimpleGraph.dist_eq_one_iff_adj.mpr hadj, Nat.cast_one,
    maxOffDiag_distSignlessLapMatrix hG] at hentry
  have hdiam : G.diam = 1 := by exact_mod_cast hentry.symm
  exact (SimpleGraph.diam_eq_one.mp hdiam) ▸ isTransmissionRegular_top

/-- Unified equality characterization across all indices `i : Fin n`: for a connected graph
`G : SimpleGraph (Fin n)` with antitone transmissions,
`G.distSignlessLapSpectralRadius = distHongYouBound G i` holds if and only if `G` is
transmission-regular. -/
theorem distSignlessLapSpectralRadius_eq_distHongYouBound_iff {n : ℕ}
    {G : SimpleGraph (Fin n)} (hG : G.Connected) (hord : Antitone G.transmission) (i : Fin n) :
    G.distSignlessLapSpectralRadius = distHongYouBound G i ↔ IsTransmissionRegular G := by
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hi_pos
  · rw [show i = ⟨0, i.pos⟩ from Fin.ext hi0]
    exact distSignlessLapSpectralRadius_eq_distHongYouBound_zero_iff i.pos hG hord
  · exact distSignlessLapSpectralRadius_eq_distHongYouBound_of_one_le_iff hG hord hi_pos

/-- Sufficiency of `G = ⊤` for equality in `distSignlessLapSpectralRadius_le_distHongYouBound`. -/
theorem distSignlessLapSpectralRadius_eq_distHongYouBound_of_eq_top {n : ℕ}
    {G : SimpleGraph (Fin n)} (htop : G = ⊤) (i : Fin n) :
    G.distSignlessLapSpectralRadius = distHongYouBound G i := by
  subst htop
  have : Nonempty (Fin n) := ⟨i⟩
  have hord : Antitone (⊤ : SimpleGraph (Fin n)).transmission := fun _ _ _ ↦ by
    simp [SimpleGraph.transmission_top]
  exact (distSignlessLapSpectralRadius_eq_distHongYouBound_iff SimpleGraph.connected_top hord
    i).mpr isTransmissionRegular_top

/-- Sufficiency of isomorphism to `SimpleGraph.completeGraph (Fin n)` for equality in
`distSignlessLapSpectralRadius_le_distHongYouBound`. -/
theorem distSignlessLapSpectralRadius_eq_distHongYouBound_of_iso_completeGraph {n : ℕ}
    {G : SimpleGraph (Fin n)} (hiso : Nonempty (G ≃g SimpleGraph.completeGraph (Fin n)))
    (i : Fin n) :
    G.distSignlessLapSpectralRadius = distHongYouBound G i := by
  obtain ⟨e⟩ := hiso
  exact distSignlessLapSpectralRadius_eq_distHongYouBound_of_eq_top
    (SimpleGraph.eq_top_iff_forall_ne_adj.mpr fun a b hab ↦ e.map_adj_iff.mp (e.injective.ne hab))
    i

/-- Counterexample to restricting equality at `1 ≤ i.1` ($2 \le i \le n$) to complete graphs:
`SimpleGraph.cycleGraph 4` ($C_4$) is connected with antitone transmissions (all equal to `4`) and
satisfies `(SimpleGraph.cycleGraph 4).distSignlessLapSpectralRadius =
distHongYouBound (SimpleGraph.cycleGraph 4) 1 = 8`, yet `SimpleGraph.cycleGraph 4 ≠ ⊤` and is not
isomorphic to `SimpleGraph.completeGraph (Fin 4)`. -/
theorem thm38_cycleGraph_four_counterexample :
    (SimpleGraph.cycleGraph 4).Connected ∧
      Antitone (SimpleGraph.cycleGraph 4).transmission ∧
      (SimpleGraph.cycleGraph 4).distSignlessLapSpectralRadius =
        distHongYouBound (SimpleGraph.cycleGraph 4) 1 ∧
      (SimpleGraph.cycleGraph 4).distSignlessLapSpectralRadius = 8 ∧
      SimpleGraph.cycleGraph 4 ≠ ⊤ ∧
      ¬ Nonempty (SimpleGraph.cycleGraph 4 ≃g SimpleGraph.completeGraph (Fin 4)) := by
  have hconn : (SimpleGraph.cycleGraph 4).Connected := SimpleGraph.connected_cycleGraph_add_one
  have hreg4 := isTransmissionRegularOf_cycleGraph 4
  have hord : Antitone (SimpleGraph.cycleGraph 4).transmission := fun u v _ ↦ by
    rw [isTransmissionRegularOf_iff.mp hreg4 u, isTransmissionRegularOf_iff.mp hreg4 v]
  have heq : (SimpleGraph.cycleGraph 4).distSignlessLapSpectralRadius =
      distHongYouBound (SimpleGraph.cycleGraph 4) 1 :=
    (distSignlessLapSpectralRadius_eq_distHongYouBound_iff hconn hord 1).mpr
      (isTransmissionRegular_iff.mpr ⟨4, hreg4⟩)
  have hval : (SimpleGraph.cycleGraph 4).distSignlessLapSpectralRadius = 8 := by
    rw [distSignlessLapSpectralRadius_cycleGraph_even (by decide)]; norm_num
  have hnadj : ¬ (SimpleGraph.cycleGraph 4).Adj 0 2 := by
    rw [SimpleGraph.cycleGraph_adj]; decide
  have hne_top : SimpleGraph.cycleGraph 4 ≠ ⊤ := fun htop ↦
    hnadj (by rw [htop]; decide)
  refine ⟨hconn, hord, heq, hval, hne_top, fun ⟨e⟩ ↦ hne_top ?_⟩
  exact SimpleGraph.eq_top_iff_forall_ne_adj.mpr fun a b hab ↦
    e.map_adj_iff.mp (e.injective.ne hab)

end DistHongYouBound

/-! ### 4. Diagonal-Similarity Transmission-Ratio Enclosure -/

section TransmissionRatioBounds

variable {V : Type*} [Fintype V]

/-- Vertex transmission-ratio term $\mathcal{D}_u + T_u / \mathcal{D}_u$. -/
noncomputable def transmissionRatioTerm (G : SimpleGraph V) (u : V) : ℝ :=
  (G.transmission u : ℝ) + (secondDistanceDegree G u : ℝ) / (G.transmission u : ℝ)

/-- Definitional unfolding of `transmissionRatioTerm`. -/
theorem transmissionRatioTerm_def (G : SimpleGraph V) (u : V) :
    transmissionRatioTerm G u =
      (G.transmission u : ℝ) + (secondDistanceDegree G u : ℝ) / (G.transmission u : ℝ) := by
  rw [transmissionRatioTerm]

/-- Evaluation of `transmissionRatioTerm`. -/
@[simp, grind =] theorem transmissionRatioTerm_apply (G : SimpleGraph V) (u : V) :
    transmissionRatioTerm G u =
      (G.transmission u : ℝ) + (secondDistanceDegree G u : ℝ) / (G.transmission u : ℝ) :=
  transmissionRatioTerm_def G u

/-- Graph isomorphisms preserve `transmissionRatioTerm`. -/
theorem Iso.transmissionRatioTerm_eq {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (u : V) :
    transmissionRatioTerm H (e u) = transmissionRatioTerm G u := by
  rw [transmissionRatioTerm_def, transmissionRatioTerm_def, e.transmission_eq u,
    Iso.secondDistanceDegree_eq e u]

/-- Minimum transmission-ratio bound $\min_{u \in V} (\mathcal{D}_u + T_u / \mathcal{D}_u)$ on
`[Nonempty V]`. -/
noncomputable def minTransmissionRatioBound [Nonempty V] (G : SimpleGraph V) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (transmissionRatioTerm G)

/-- Definitional unfolding of `minTransmissionRatioBound`. -/
theorem minTransmissionRatioBound_def [Nonempty V] (G : SimpleGraph V) :
    minTransmissionRatioBound G =
      Finset.univ.inf' Finset.univ_nonempty (transmissionRatioTerm G) := by
  rw [minTransmissionRatioBound]

/-- `minTransmissionRatioBound G` is bounded above by every `transmissionRatioTerm G u`. -/
theorem minTransmissionRatioBound_le [Nonempty V] (G : SimpleGraph V) (u : V) :
    minTransmissionRatioBound G ≤ transmissionRatioTerm G u :=
  Finset.inf'_le (transmissionRatioTerm G) (Finset.mem_univ u)

/-- Graph isomorphisms preserve `minTransmissionRatioBound`. -/
theorem Iso.minTransmissionRatioBound_eq {W : Type*} [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    minTransmissionRatioBound G = minTransmissionRatioBound H := by
  refine le_antisymm (Finset.le_inf' Finset.univ_nonempty _ fun w _ ↦ ?_)
    (Finset.le_inf' Finset.univ_nonempty _ fun u _ ↦ ?_)
  · have h := Iso.transmissionRatioTerm_eq e (e.symm w)
    rw [e.apply_symm_apply] at h; rw [h]; exact minTransmissionRatioBound_le G (e.symm w)
  · rw [← Iso.transmissionRatioTerm_eq e u]; exact minTransmissionRatioBound_le H (e u)

/-- Maximum transmission-ratio bound $\max_{u \in V} (\mathcal{D}_u + T_u / \mathcal{D}_u)$ on
`[Nonempty V]`. -/
noncomputable def maxTransmissionRatioBound [Nonempty V] (G : SimpleGraph V) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (transmissionRatioTerm G)

/-- Definitional unfolding of `maxTransmissionRatioBound`. -/
theorem maxTransmissionRatioBound_def [Nonempty V] (G : SimpleGraph V) :
    maxTransmissionRatioBound G =
      Finset.univ.sup' Finset.univ_nonempty (transmissionRatioTerm G) := by
  rw [maxTransmissionRatioBound]

/-- Every `transmissionRatioTerm G u` is bounded above by `maxTransmissionRatioBound G`. -/
theorem le_maxTransmissionRatioBound [Nonempty V] (G : SimpleGraph V) (u : V) :
    transmissionRatioTerm G u ≤ maxTransmissionRatioBound G :=
  Finset.le_sup' (transmissionRatioTerm G) (Finset.mem_univ u)

/-- Graph isomorphisms preserve `maxTransmissionRatioBound`. -/
theorem Iso.maxTransmissionRatioBound_eq {W : Type*} [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    maxTransmissionRatioBound G = maxTransmissionRatioBound H := by
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun u _ ↦ ?_)
    (Finset.sup'_le Finset.univ_nonempty _ fun w _ ↦ ?_)
  · rw [← Iso.transmissionRatioTerm_eq e u]; exact le_maxTransmissionRatioBound H (e u)
  · have h := Iso.transmissionRatioTerm_eq e (e.symm w)
    rw [e.apply_symm_apply] at h; rw [h]; exact le_maxTransmissionRatioBound G (e.symm w)

private noncomputable def conjDistSignlessMatrix [DecidableEq V] (G : SimpleGraph V) :
    Matrix V V ℝ :=
  Matrix.diagonal (matrixRowSum (G.distanceMatrix ℝ))⁻¹ * G.distSignlessLapMatrix ℝ *
    Matrix.diagonal (matrixRowSum (G.distanceMatrix ℝ))

private lemma conjDistSignlessMatrix_props [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    (conjDistSignlessMatrix G).IsIrreducible ∧
      (conjDistSignlessMatrix G).realSpectralRadius = G.distSignlessLapSpectralRadius ∧
      matrixRowSum (conjDistSignlessMatrix G) = transmissionRatioTerm G ∧
      minRowSum (conjDistSignlessMatrix G) = minTransmissionRatioBound G ∧
      maxRowSum (conjDistSignlessMatrix G) = maxTransmissionRatioBound G := by
  have hIrrD := isIrreducible_distanceMatrix hG
  have hr_pos : ∀ u : V, 0 < matrixRowSum (G.distanceMatrix ℝ) u :=
    matrixRowSum_pos_of_isIrreducible hIrrD
  have hIrrC : (conjDistSignlessMatrix G).IsIrreducible :=
    isIrreducible_conj_diagonal (isIrreducible_distSignlessLapMatrix hG) hr_pos
  have hradC : (conjDistSignlessMatrix G).realSpectralRadius = G.distSignlessLapSpectralRadius := by
    rw [conjDistSignlessMatrix, realSpectralRadius_conj_diagonal hr_pos,
      ← G.distSignlessLapSpectralRadius_def]
  have hrowC : matrixRowSum (conjDistSignlessMatrix G) = transmissionRatioTerm G := by
    ext u
    rw [conjDistSignlessMatrix, distSignlessLapMatrix_eq_add_diagonal,
      matrixRowSum_conj_add_diagonal hIrrD, matrixRowSum_distanceMatrix,
      weightedRowSum_distanceMatrix, transmissionRatioTerm_def]
  exact ⟨hIrrC, hradC, hrowC,
    by rw [minRowSum_def, minTransmissionRatioBound_def, hrowC],
    by rw [maxRowSum_def, maxTransmissionRatioBound_def, hrowC]⟩

/-- Lower bound $\min_u (\mathcal{D}_u + T_u / \mathcal{D}_u) \le \delta_1^Q(G)$ for a connected
finite simple graph `G` on `[Nontrivial V]`. -/
theorem minTransmissionRatioBound_le_distSignlessLapSpectralRadius [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    minTransmissionRatioBound G ≤ G.distSignlessLapSpectralRadius := by
  classical
  obtain ⟨hIrrC, hradC, -, hminC, -⟩ := conjDistSignlessMatrix_props hG
  rw [← hminC, ← hradC]; exact minRowSum_le_realSpectralRadius hIrrC.nonneg

/-- Upper bound $\delta_1^Q(G) \le \max_u (\mathcal{D}_u + T_u / \mathcal{D}_u)$ for a connected
finite simple graph `G` on `[Nontrivial V]`. -/
theorem distSignlessLapSpectralRadius_le_maxTransmissionRatioBound [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    G.distSignlessLapSpectralRadius ≤ maxTransmissionRatioBound G := by
  classical
  obtain ⟨hIrrC, hradC, -, -, hmaxC⟩ := conjDistSignlessMatrix_props hG
  rw [← hmaxC, ← hradC]; exact realSpectralRadius_le_maxRowSum hIrrC.nonneg

/-- Combined transmission-ratio enclosure
$\min_u (\mathcal{D}_u + T_u / \mathcal{D}_u) \le \delta_1^Q(G) \le
\max_u (\mathcal{D}_u + T_u / \mathcal{D}_u)$ for a connected finite simple graph `G` on
`[Nontrivial V]`. -/
theorem distSignlessLapSpectralRadius_transmissionRatio_bounds [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    minTransmissionRatioBound G ≤ G.distSignlessLapSpectralRadius ∧
      G.distSignlessLapSpectralRadius ≤ maxTransmissionRatioBound G :=
  ⟨minTransmissionRatioBound_le_distSignlessLapSpectralRadius hG,
    distSignlessLapSpectralRadius_le_maxTransmissionRatioBound hG⟩

/-- Lower transmission-ratio equality characterization:
`G.distSignlessLapSpectralRadius = minTransmissionRatioBound G` holds if and only if
`transmissionRatioTerm G` is constant across all vertices. -/
theorem distSignlessLapSpectralRadius_eq_minTransmissionRatioBound_iff [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    G.distSignlessLapSpectralRadius = minTransmissionRatioBound G ↔
      ∀ u v : V, transmissionRatioTerm G u = transmissionRatioTerm G v := by
  classical
  obtain ⟨hIrrC, hradC, hrowC, hminC, -⟩ := conjDistSignlessMatrix_props hG
  rw [← hradC, ← hminC, realSpectralRadius_eq_minRowSum_iff_forall_matrixRowSum_eq hIrrC, hrowC]

/-- Upper transmission-ratio equality characterization:
`G.distSignlessLapSpectralRadius = maxTransmissionRatioBound G` holds if and only if
`transmissionRatioTerm G` is constant across all vertices. -/
theorem distSignlessLapSpectralRadius_eq_maxTransmissionRatioBound_iff [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    G.distSignlessLapSpectralRadius = maxTransmissionRatioBound G ↔
      ∀ u v : V, transmissionRatioTerm G u = transmissionRatioTerm G v := by
  classical
  obtain ⟨hIrrC, hradC, hrowC, -, hmaxC⟩ := conjDistSignlessMatrix_props hG
  rw [← hradC, ← hmaxC, realSpectralRadius_eq_maxRowSum_iff_forall_matrixRowSum_eq hIrrC, hrowC]

/-- Either endpoint of `distSignlessLapSpectralRadius_transmissionRatio_bounds` holds with equality
if and only if `transmissionRatioTerm G` is constant across all vertices. -/
theorem distSignlessLapSpectralRadius_eq_min_or_max_transmissionRatioBound_iff [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    (G.distSignlessLapSpectralRadius = minTransmissionRatioBound G ∨
      G.distSignlessLapSpectralRadius = maxTransmissionRatioBound G) ↔
      ∀ u v : V, transmissionRatioTerm G u = transmissionRatioTerm G v := by
  rw [distSignlessLapSpectralRadius_eq_minTransmissionRatioBound_iff hG,
    distSignlessLapSpectralRadius_eq_maxTransmissionRatioBound_iff hG, or_self]

/-- Lower transmission-ratio bound holds with equality if and only if `G` is
transmission-regular. -/
theorem distSignlessLapSpectralRadius_eq_minTransmissionRatioBound_iff_isTransmissionRegular
    [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    G.distSignlessLapSpectralRadius = minTransmissionRatioBound G ↔ IsTransmissionRegular G :=
  (distSignlessLapSpectralRadius_eq_minTransmissionRatioBound_iff hG).trans
    (forall_transmission_add_div_eq_iff_isTransmissionRegular hG)

/-- Upper transmission-ratio bound holds with equality if and only if `G` is
transmission-regular. -/
theorem distSignlessLapSpectralRadius_eq_maxTransmissionRatioBound_iff_isTransmissionRegular
    [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    G.distSignlessLapSpectralRadius = maxTransmissionRatioBound G ↔ IsTransmissionRegular G :=
  (distSignlessLapSpectralRadius_eq_maxTransmissionRatioBound_iff hG).trans
    (forall_transmission_add_div_eq_iff_isTransmissionRegular hG)

/-- Either transmission-ratio bound holds with equality if and only if `G` is
transmission-regular. -/
theorem distSignlessLapSpectralRadius_eq_min_or_max_transmissionRatioBound_iff_isTransmissionRegular
    [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    (G.distSignlessLapSpectralRadius = minTransmissionRatioBound G ∨
      G.distSignlessLapSpectralRadius = maxTransmissionRatioBound G) ↔ IsTransmissionRegular G :=
  (distSignlessLapSpectralRadius_eq_min_or_max_transmissionRatioBound_iff hG).trans
    (forall_transmission_add_div_eq_iff_isTransmissionRegular hG)

end TransmissionRatioBounds

/-! ### 5. Quadratic-Transmission Squared-Matrix Enclosure -/

section QuadTransmissionBounds

/-- For any entrywise nonnegative real symmetric matrix `B`, the spectral radius of `B ^ 2` equals
`B.realSpectralRadius ^ 2`. -/
theorem realSpectralRadius_sq_of_isSymm_of_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {B : Matrix V V ℝ} (hSymm : B.IsSymm) (hnn : ∀ i j, 0 ≤ B i j) :
    (B ^ 2).realSpectralRadius = B.realSpectralRadius ^ 2 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [Matrix.realSpectralRadius_isEmpty, Matrix.realSpectralRadius_isEmpty, sq, mul_zero]
  · have hB2_symm : (B ^ 2).IsSymm := by
      rw [sq, Matrix.IsSymm, Matrix.transpose_mul, hSymm.eq]
    have hB2_nn : ∀ i j, 0 ≤ (B ^ 2) i j := fun i j ↦ by
      rw [sq, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hnn i k) (hnn k j)
    refine le_antisymm ?_ ?_
    · obtain ⟨w, hw1, hB2w⟩ := hB2_symm.exists_unit_eigenvector_maxEigenvalue
      rw [← hB2_symm.realSpectralRadius_eq_maxEigenvalue_of_nonneg hB2_nn] at hB2w
      have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw1
      let r := (B ^ 2).realSpectralRadius
      have hr0 : 0 ≤ r := (B ^ 2).realSpectralRadius_nonneg
      let s := Real.sqrt r
      have hs0 : 0 ≤ s := Real.sqrt_nonneg r
      have hs_sq : s * s = r := Real.mul_self_sqrt hr0
      let y : V → ℝ := B *ᵥ w + s • w
      have hBy : B *ᵥ y = s • y := by
        change B *ᵥ (B *ᵥ w + s • w) = s • (B *ᵥ w + s • w)
        rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← sq, hB2w, Matrix.mulVec_smul, smul_add,
          smul_smul, hs_sq, add_comm]
      have hs_le : s ≤ B.realSpectralRadius := by
        by_cases hy0 : y = 0
        · have hBw : B *ᵥ w = (-s) • w := by
            ext k
            have hk := congrFun hy0 k
            simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
            simp only [Pi.smul_apply, smul_eq_mul]; linarith
          have habs := Matrix.abs_le_realSpectralRadius_of_mulVec_eq_smul hw_ne hBw
          rwa [abs_neg, abs_of_nonneg hs0] at habs
        · have habs := Matrix.abs_le_realSpectralRadius_of_mulVec_eq_smul hy0 hBy
          rwa [abs_of_nonneg hs0] at habs
      calc (B ^ 2).realSpectralRadius
          = s ^ 2 := (Real.sq_sqrt hr0).symm
        _ ≤ B.realSpectralRadius ^ 2 := pow_le_pow_left₀ hs0 hs_le 2
    · obtain ⟨v, hv1, hBv⟩ := hSymm.exists_unit_eigenvector_maxEigenvalue
      rw [← hSymm.realSpectralRadius_eq_maxEigenvalue_of_nonneg hnn] at hBv
      have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
      have hB2v : (B ^ 2) *ᵥ v = (B.realSpectralRadius ^ 2) • v := by
        rw [sq, ← Matrix.mulVec_mulVec, hBv, Matrix.mulVec_smul, hBv, smul_smul, ← sq]
      have habs := Matrix.abs_le_realSpectralRadius_of_mulVec_eq_smul hv_ne hB2v
      rwa [abs_of_nonneg (sq_nonneg _)] at habs

variable {V : Type*} [Fintype V]

/-- Vertex quadratic-transmission term $\sqrt{2 T_u + 2 \mathcal{D}_u^2}$. -/
noncomputable def quadTransmissionTerm (G : SimpleGraph V) (u : V) : ℝ :=
  Real.sqrt (2 * (secondDistanceDegree G u : ℝ) + 2 * (G.transmission u : ℝ) ^ 2)

/-- Definitional unfolding of `quadTransmissionTerm`. -/
theorem quadTransmissionTerm_def (G : SimpleGraph V) (u : V) :
    quadTransmissionTerm G u =
      Real.sqrt (2 * (secondDistanceDegree G u : ℝ) + 2 * (G.transmission u : ℝ) ^ 2) := by
  rw [quadTransmissionTerm]

/-- Evaluation of `quadTransmissionTerm`. -/
@[simp, grind =] theorem quadTransmissionTerm_apply (G : SimpleGraph V) (u : V) :
    quadTransmissionTerm G u =
      Real.sqrt (2 * (secondDistanceDegree G u : ℝ) + 2 * (G.transmission u : ℝ) ^ 2) :=
  quadTransmissionTerm_def G u

/-- Nonnegativity of `quadTransmissionTerm G u`. -/
theorem quadTransmissionTerm_nonneg (G : SimpleGraph V) (u : V) :
    0 ≤ quadTransmissionTerm G u :=
  Real.sqrt_nonneg _

/-- Graph isomorphisms preserve `quadTransmissionTerm`. -/
theorem Iso.quadTransmissionTerm_eq {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (u : V) :
    quadTransmissionTerm H (e u) = quadTransmissionTerm G u := by
  rw [quadTransmissionTerm_def, quadTransmissionTerm_def, e.transmission_eq u,
    Iso.secondDistanceDegree_eq e u]

/-- Minimum quadratic-transmission bound $\min_{u \in V} \sqrt{2 T_u + 2 \mathcal{D}_u^2}$ on
`[Nonempty V]`. -/
noncomputable def minQuadTransmissionBound [Nonempty V] (G : SimpleGraph V) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (quadTransmissionTerm G)

/-- Definitional unfolding of `minQuadTransmissionBound`. -/
theorem minQuadTransmissionBound_def [Nonempty V] (G : SimpleGraph V) :
    minQuadTransmissionBound G =
      Finset.univ.inf' Finset.univ_nonempty (quadTransmissionTerm G) := by
  rw [minQuadTransmissionBound]

/-- `minQuadTransmissionBound G` is bounded above by every `quadTransmissionTerm G u`. -/
theorem minQuadTransmissionBound_le [Nonempty V] (G : SimpleGraph V) (u : V) :
    minQuadTransmissionBound G ≤ quadTransmissionTerm G u :=
  Finset.inf'_le (quadTransmissionTerm G) (Finset.mem_univ u)

/-- Graph isomorphisms preserve `minQuadTransmissionBound`. -/
theorem Iso.minQuadTransmissionBound_eq {W : Type*} [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    minQuadTransmissionBound G = minQuadTransmissionBound H := by
  refine le_antisymm (Finset.le_inf' Finset.univ_nonempty _ fun w _ ↦ ?_)
    (Finset.le_inf' Finset.univ_nonempty _ fun u _ ↦ ?_)
  · have h := Iso.quadTransmissionTerm_eq e (e.symm w)
    rw [e.apply_symm_apply] at h; rw [h]; exact minQuadTransmissionBound_le G (e.symm w)
  · rw [← Iso.quadTransmissionTerm_eq e u]; exact minQuadTransmissionBound_le H (e u)

/-- Maximum quadratic-transmission bound $\max_{u \in V} \sqrt{2 T_u + 2 \mathcal{D}_u^2}$ on
`[Nonempty V]`. -/
noncomputable def maxQuadTransmissionBound [Nonempty V] (G : SimpleGraph V) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (quadTransmissionTerm G)

/-- Definitional unfolding of `maxQuadTransmissionBound`. -/
theorem maxQuadTransmissionBound_def [Nonempty V] (G : SimpleGraph V) :
    maxQuadTransmissionBound G =
      Finset.univ.sup' Finset.univ_nonempty (quadTransmissionTerm G) := by
  rw [maxQuadTransmissionBound]

/-- Every `quadTransmissionTerm G u` is bounded above by `maxQuadTransmissionBound G`. -/
theorem le_maxQuadTransmissionBound [Nonempty V] (G : SimpleGraph V) (u : V) :
    quadTransmissionTerm G u ≤ maxQuadTransmissionBound G :=
  Finset.le_sup' (quadTransmissionTerm G) (Finset.mem_univ u)

/-- Graph isomorphisms preserve `maxQuadTransmissionBound`. -/
theorem Iso.maxQuadTransmissionBound_eq {W : Type*} [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    maxQuadTransmissionBound G = maxQuadTransmissionBound H := by
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun u _ ↦ ?_)
    (Finset.sup'_le Finset.univ_nonempty _ fun w _ ↦ ?_)
  · rw [← Iso.quadTransmissionTerm_eq e u]; exact le_maxQuadTransmissionBound H (e u)
  · have h := Iso.quadTransmissionTerm_eq e (e.symm w)
    rw [e.apply_symm_apply] at h; rw [h]; exact le_maxQuadTransmissionBound G (e.symm w)

/-- Each row sum of `(G.distSignlessLapMatrix ℝ) ^ 2` equals `2 * T_u + 2 * Tr(u) ^ 2`. -/
theorem matrixRowSum_distSignlessLapMatrix_sq [DecidableEq V] (G : SimpleGraph V) (u : V) :
    matrixRowSum ((G.distSignlessLapMatrix ℝ) ^ 2) u =
      2 * (secondDistanceDegree G u : ℝ) + 2 * (G.transmission u : ℝ) ^ 2 := by
  rw [matrixRowSum_sq]
  have hfactor :
      ∑ k : V, G.distSignlessLapMatrix ℝ u k * matrixRowSum (G.distSignlessLapMatrix ℝ) k =
        2 * ∑ k : V, G.distSignlessLapMatrix ℝ u k * (G.transmission k : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [matrixRowSum_distSignlessLapMatrix]; ring
  rw [hfactor]
  have hsplit :
      ∑ k : V, G.distSignlessLapMatrix ℝ u k * (G.transmission k : ℝ) =
        (G.transmission u : ℝ) ^ 2 + (secondDistanceDegree G u : ℝ) := by
    simp only [SimpleGraph.distSignlessLapMatrix_def, Matrix.add_apply, add_mul,
      Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single u]
      · simp [sq]
      · intro k _ hku; simp [SimpleGraph.transmissionMatrix_apply_ne G ℝ hku.symm]
      · simp
    · rw [secondDistanceDegree_def, Nat.cast_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [SimpleGraph.distanceMatrix_apply, Nat.cast_mul]
  rw [hsplit]; ring

private lemma minQuadTransmissionBound_eq_sqrt_minRowSum [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) :
    minQuadTransmissionBound G = Real.sqrt (minRowSum ((G.distSignlessLapMatrix ℝ) ^ 2)) := by
  have hterm : ∀ u : V, quadTransmissionTerm G u =
      Real.sqrt (matrixRowSum ((G.distSignlessLapMatrix ℝ) ^ 2) u) := fun u ↦ by
    rw [quadTransmissionTerm_def, matrixRowSum_distSignlessLapMatrix_sq]
  obtain ⟨u₀, -, hu₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (matrixRowSum ((G.distSignlessLapMatrix ℝ) ^ 2))
  refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun u _ ↦ ?_)
  · calc minQuadTransmissionBound G
        ≤ quadTransmissionTerm G u₀ := minQuadTransmissionBound_le G u₀
      _ = Real.sqrt (minRowSum ((G.distSignlessLapMatrix ℝ) ^ 2)) := by
          rw [hterm u₀, minRowSum_def, hu₀]
  · rw [hterm u]; exact Real.sqrt_le_sqrt (minRowSum_le _ u)

private lemma maxQuadTransmissionBound_eq_sqrt_maxRowSum [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) :
    maxQuadTransmissionBound G = Real.sqrt (maxRowSum ((G.distSignlessLapMatrix ℝ) ^ 2)) := by
  have hterm : ∀ u : V, quadTransmissionTerm G u =
      Real.sqrt (matrixRowSum ((G.distSignlessLapMatrix ℝ) ^ 2) u) := fun u ↦ by
    rw [quadTransmissionTerm_def, matrixRowSum_distSignlessLapMatrix_sq]
  obtain ⟨u₀, -, hu₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (matrixRowSum ((G.distSignlessLapMatrix ℝ) ^ 2))
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun u _ ↦ ?_) ?_
  · rw [hterm u]; exact Real.sqrt_le_sqrt (le_maxRowSum _ u)
  · calc Real.sqrt (maxRowSum ((G.distSignlessLapMatrix ℝ) ^ 2))
        = quadTransmissionTerm G u₀ := by rw [hterm u₀, maxRowSum_def, hu₀]
      _ ≤ maxQuadTransmissionBound G := le_maxQuadTransmissionBound G u₀

private lemma distSignlessLapMatrix_sq_nonneg [DecidableEq V] (G : SimpleGraph V) (u v : V) :
    0 ≤ ((G.distSignlessLapMatrix ℝ) ^ 2) u v := by
  rw [sq, Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ ↦
    mul_nonneg (G.distSignlessLapMatrix_nonneg u k) (G.distSignlessLapMatrix_nonneg k v)

/-- Lower bound $\min_u \sqrt{2 T_u + 2 \mathcal{D}_u^2} \le \delta_1^Q(G)$ for any finite simple
graph `G` on `[Nonempty V]`. -/
theorem minQuadTransmissionBound_le_distSignlessLapSpectralRadius [Nonempty V]
    (G : SimpleGraph V) :
    minQuadTransmissionBound G ≤ G.distSignlessLapSpectralRadius := by
  classical
  rw [minQuadTransmissionBound_eq_sqrt_minRowSum,
    ← Real.sqrt_sq G.distSignlessLapSpectralRadius_nonneg]
  refine Real.sqrt_le_sqrt ?_
  rw [G.distSignlessLapSpectralRadius_def,
    ← realSpectralRadius_sq_of_isSymm_of_nonneg (G.isSymm_distSignlessLapMatrix ℝ)
      G.distSignlessLapMatrix_nonneg]
  exact minRowSum_le_realSpectralRadius (distSignlessLapMatrix_sq_nonneg G)

/-- Upper bound $\delta_1^Q(G) \le \max_u \sqrt{2 T_u + 2 \mathcal{D}_u^2}$ for any finite simple
graph `G` on `[Nonempty V]`. -/
theorem distSignlessLapSpectralRadius_le_maxQuadTransmissionBound [Nonempty V]
    (G : SimpleGraph V) :
    G.distSignlessLapSpectralRadius ≤ maxQuadTransmissionBound G := by
  classical
  rw [maxQuadTransmissionBound_eq_sqrt_maxRowSum,
    ← Real.sqrt_sq G.distSignlessLapSpectralRadius_nonneg]
  refine Real.sqrt_le_sqrt ?_
  rw [G.distSignlessLapSpectralRadius_def,
    ← realSpectralRadius_sq_of_isSymm_of_nonneg (G.isSymm_distSignlessLapMatrix ℝ)
      G.distSignlessLapMatrix_nonneg]
  exact realSpectralRadius_le_maxRowSum (distSignlessLapMatrix_sq_nonneg G)

/-- Combined quadratic-transmission enclosure
$\min_u \sqrt{2 T_u + 2 \mathcal{D}_u^2} \le \delta_1^Q(G) \le
\max_u \sqrt{2 T_u + 2 \mathcal{D}_u^2}$ for any finite simple graph `G` on `[Nonempty V]`. -/
theorem distSignlessLapSpectralRadius_quadTransmission_bounds [Nonempty V] (G : SimpleGraph V) :
    minQuadTransmissionBound G ≤ G.distSignlessLapSpectralRadius ∧
      G.distSignlessLapSpectralRadius ≤ maxQuadTransmissionBound G :=
  ⟨minQuadTransmissionBound_le_distSignlessLapSpectralRadius G,
    distSignlessLapSpectralRadius_le_maxQuadTransmissionBound G⟩

/-- For any connected finite simple graph `G` on `[Nontrivial V]`, every entry of
`(G.distSignlessLapMatrix ℝ) ^ 2` is strictly positive, so `(G.distSignlessLapMatrix ℝ) ^ 2` is
irreducible. -/
theorem isIrreducible_distSignlessLapMatrix_sq [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    ((G.distSignlessLapMatrix ℝ) ^ 2).IsIrreducible := by
  have hpos : ∀ u v : V, 0 < ((G.distSignlessLapMatrix ℝ) ^ 2) u v := fun u v ↦ by
    rw [sq, Matrix.mul_apply]
    exact Finset.sum_pos
      (fun k _ ↦ mul_pos (hG.distSignlessLapMatrix_pos u k) (hG.distSignlessLapMatrix_pos k v))
      Finset.univ_nonempty
  refine ⟨fun u v ↦ (hpos u v).le, fun u v ↦ ?_⟩
  let _ : Quiver V := ((G.distSignlessLapMatrix ℝ) ^ 2).toQuiver
  refine ⟨Quiver.Hom.toPath (PLift.up (hpos u v)), ?_⟩
  rw [Quiver.Path.length_toPath]; exact Nat.one_pos

/-- For any finite simple graph `G`, `secondDistanceDegree G u + G.transmission u ^ 2` is constant
across all vertices `u : V` if and only if `G` is transmission-regular. -/
theorem forall_secondDistanceDegree_add_sq_eq_iff_isTransmissionRegular (G : SimpleGraph V) :
    (∀ u v : V,
      secondDistanceDegree G u + G.transmission u ^ 2 =
        secondDistanceDegree G v + G.transmission v ^ 2) ↔ IsTransmissionRegular G := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨fun _ ↦ isTransmissionRegular_iff.mpr
        ⟨0, isTransmissionRegularOf_iff.mpr fun v ↦ isEmptyElim v⟩,
      fun _ u ↦ isEmptyElim u⟩
  · refine ⟨fun hconst ↦ ?_, fun hreg u v ↦ ?_⟩
    · rw [isTransmissionRegular_iff_minTransmission_eq_maxTransmission]
      obtain ⟨u, hu⟩ := G.exists_transmission_eq_maxTransmission
      obtain ⟨w, hw⟩ := exists_transmission_eq_minTransmission G
      have hTu_ge : G.maxTransmission * minTransmission G ≤ secondDistanceDegree G u := by
        calc G.maxTransmission * minTransmission G
            = ∑ x : V, G.dist u x * minTransmission G := by
                rw [← hu, SimpleGraph.transmission_def, Finset.sum_mul]
          _ ≤ ∑ x : V, G.dist u x * G.transmission x :=
                Finset.sum_le_sum fun x _ ↦
                  Nat.mul_le_mul_left _ (minTransmission_le_transmission G x)
          _ = secondDistanceDegree G u := (secondDistanceDegree_def G u).symm
      have hTw_le : secondDistanceDegree G w ≤ minTransmission G * G.maxTransmission := by
        calc secondDistanceDegree G w
            = ∑ x : V, G.dist w x * G.transmission x := secondDistanceDegree_def G w
          _ ≤ ∑ x : V, G.dist w x * G.maxTransmission :=
                Finset.sum_le_sum fun x _ ↦
                  Nat.mul_le_mul_left _ (G.transmission_le_maxTransmission x)
          _ = minTransmission G * G.maxTransmission := by
                rw [← Finset.sum_mul, ← SimpleGraph.transmission_def, hw]
      have heq := hconst u w
      rw [hu, hw] at heq
      have hle_min_max : minTransmission G ≤ G.maxTransmission :=
        minTransmission_le_maxTransmission G
      nlinarith
    · obtain ⟨k, hk⟩ := isTransmissionRegular_iff.mp hreg
      have htr : ∀ x : V, G.transmission x = k := isTransmissionRegularOf_iff.mp hk
      have hT : ∀ x : V, secondDistanceDegree G x = k * k := fun x ↦ by
        rw [secondDistanceDegree_def]
        calc ∑ y : V, G.dist x y * G.transmission y
            = ∑ y : V, G.dist x y * k := Finset.sum_congr rfl fun y _ ↦ by rw [htr y]
          _ = k * k := by rw [← Finset.sum_mul, ← SimpleGraph.transmission_def, htr x]
      rw [htr u, htr v, hT u, hT v]

private lemma eq_sqrt_iff_sq_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a = Real.sqrt b ↔ a ^ 2 = b :=
  ⟨fun h ↦ by rw [h, Real.sq_sqrt hb], fun h ↦ by rw [← h, Real.sqrt_sq ha]⟩

private lemma forall_matrixRowSum_distSignlessLapMatrix_sq_eq_iff [DecidableEq V]
    (G : SimpleGraph V) :
    (∀ u v : V,
      matrixRowSum ((G.distSignlessLapMatrix ℝ) ^ 2) u =
        matrixRowSum ((G.distSignlessLapMatrix ℝ) ^ 2) v) ↔
      ∀ u v : V,
        secondDistanceDegree G u + G.transmission u ^ 2 =
          secondDistanceDegree G v + G.transmission v ^ 2 := by
  refine ⟨fun hall u v ↦ ?_, fun hall u v ↦ ?_⟩
  · have h := hall u v
    rw [matrixRowSum_distSignlessLapMatrix_sq, matrixRowSum_distSignlessLapMatrix_sq] at h
    have hreal : (secondDistanceDegree G u : ℝ) + (G.transmission u : ℝ) ^ 2 =
        (secondDistanceDegree G v : ℝ) + (G.transmission v : ℝ) ^ 2 := by linarith
    exact_mod_cast hreal
  · rw [matrixRowSum_distSignlessLapMatrix_sq, matrixRowSum_distSignlessLapMatrix_sq]
    have hreal : (secondDistanceDegree G u : ℝ) + (G.transmission u : ℝ) ^ 2 =
        (secondDistanceDegree G v : ℝ) + (G.transmission v : ℝ) ^ 2 := by exact_mod_cast hall u v
    linarith

/-- When `(G.distSignlessLapMatrix ℝ) ^ 2` is irreducible,
`G.distSignlessLapSpectralRadius = minQuadTransmissionBound G` holds if and only if
`secondDistanceDegree G u + G.transmission u ^ 2` is constant across all vertices. -/
theorem distSignlessLapSpectralRadius_eq_minQuadTransmissionBound_iff_of_sq_isIrreducible
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
    (hIrr : ((G.distSignlessLapMatrix ℝ) ^ 2).IsIrreducible) :
    G.distSignlessLapSpectralRadius = minQuadTransmissionBound G ↔
      ∀ u v : V,
        secondDistanceDegree G u + G.transmission u ^ 2 =
          secondDistanceDegree G v + G.transmission v ^ 2 := by
  rw [minQuadTransmissionBound_eq_sqrt_minRowSum,
    eq_sqrt_iff_sq_eq G.distSignlessLapSpectralRadius_nonneg
      (minRowSum_nonneg (distSignlessLapMatrix_sq_nonneg G)),
    G.distSignlessLapSpectralRadius_def,
    ← realSpectralRadius_sq_of_isSymm_of_nonneg (G.isSymm_distSignlessLapMatrix ℝ)
      G.distSignlessLapMatrix_nonneg,
    realSpectralRadius_eq_minRowSum_iff_forall_matrixRowSum_eq hIrr,
    forall_matrixRowSum_distSignlessLapMatrix_sq_eq_iff]

/-- When `(G.distSignlessLapMatrix ℝ) ^ 2` is irreducible,
`G.distSignlessLapSpectralRadius = maxQuadTransmissionBound G` holds if and only if
`secondDistanceDegree G u + G.transmission u ^ 2` is constant across all vertices. -/
theorem distSignlessLapSpectralRadius_eq_maxQuadTransmissionBound_iff_of_sq_isIrreducible
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
    (hIrr : ((G.distSignlessLapMatrix ℝ) ^ 2).IsIrreducible) :
    G.distSignlessLapSpectralRadius = maxQuadTransmissionBound G ↔
      ∀ u v : V,
        secondDistanceDegree G u + G.transmission u ^ 2 =
          secondDistanceDegree G v + G.transmission v ^ 2 := by
  rw [maxQuadTransmissionBound_eq_sqrt_maxRowSum,
    eq_sqrt_iff_sq_eq G.distSignlessLapSpectralRadius_nonneg
      (maxRowSum_nonneg (distSignlessLapMatrix_sq_nonneg G)),
    G.distSignlessLapSpectralRadius_def,
    ← realSpectralRadius_sq_of_isSymm_of_nonneg (G.isSymm_distSignlessLapMatrix ℝ)
      G.distSignlessLapMatrix_nonneg,
    realSpectralRadius_eq_maxRowSum_iff_forall_matrixRowSum_eq hIrr,
    forall_matrixRowSum_distSignlessLapMatrix_sq_eq_iff]

/-- When `(G.distSignlessLapMatrix ℝ) ^ 2` is irreducible, equality holds at either endpoint of
`distSignlessLapSpectralRadius_quadTransmission_bounds` if and only if
`secondDistanceDegree G u + G.transmission u ^ 2` is constant across all vertices. -/
theorem distSignlessLapSpectralRadius_eq_min_or_max_quadTransmissionBound_iff_of_sq_isIrreducible
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V}
    (hIrr : ((G.distSignlessLapMatrix ℝ) ^ 2).IsIrreducible) :
    (G.distSignlessLapSpectralRadius = minQuadTransmissionBound G ∨
      G.distSignlessLapSpectralRadius = maxQuadTransmissionBound G) ↔
      ∀ u v : V,
        secondDistanceDegree G u + G.transmission u ^ 2 =
          secondDistanceDegree G v + G.transmission v ^ 2 := by
  rw [distSignlessLapSpectralRadius_eq_minQuadTransmissionBound_iff_of_sq_isIrreducible hIrr,
    distSignlessLapSpectralRadius_eq_maxQuadTransmissionBound_iff_of_sq_isIrreducible hIrr,
    or_self]

/-- Unconditional lower quadratic-transmission equality characterization on `[Nontrivial V]`. -/
theorem distSignlessLapSpectralRadius_eq_minQuadTransmissionBound_iff [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    G.distSignlessLapSpectralRadius = minQuadTransmissionBound G ↔
      ∀ u v : V,
        secondDistanceDegree G u + G.transmission u ^ 2 =
          secondDistanceDegree G v + G.transmission v ^ 2 := by
  classical
  exact distSignlessLapSpectralRadius_eq_minQuadTransmissionBound_iff_of_sq_isIrreducible
    (isIrreducible_distSignlessLapMatrix_sq hG)

/-- Unconditional upper quadratic-transmission equality characterization on `[Nontrivial V]`. -/
theorem distSignlessLapSpectralRadius_eq_maxQuadTransmissionBound_iff [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    G.distSignlessLapSpectralRadius = maxQuadTransmissionBound G ↔
      ∀ u v : V,
        secondDistanceDegree G u + G.transmission u ^ 2 =
          secondDistanceDegree G v + G.transmission v ^ 2 := by
  classical
  exact distSignlessLapSpectralRadius_eq_maxQuadTransmissionBound_iff_of_sq_isIrreducible
    (isIrreducible_distSignlessLapMatrix_sq hG)

/-- Unconditional combined quadratic-transmission equality characterization on `[Nontrivial V]`. -/
theorem distSignlessLapSpectralRadius_eq_min_or_max_quadTransmissionBound_iff [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    (G.distSignlessLapSpectralRadius = minQuadTransmissionBound G ∨
      G.distSignlessLapSpectralRadius = maxQuadTransmissionBound G) ↔
      ∀ u v : V,
        secondDistanceDegree G u + G.transmission u ^ 2 =
          secondDistanceDegree G v + G.transmission v ^ 2 := by
  classical
  exact distSignlessLapSpectralRadius_eq_min_or_max_quadTransmissionBound_iff_of_sq_isIrreducible
    (isIrreducible_distSignlessLapMatrix_sq hG)

/-- Lower quadratic-transmission bound holds with equality if and only if `G` is
transmission-regular. -/
theorem distSignlessLapSpectralRadius_eq_minQuadTransmissionBound_iff_isTransmissionRegular
    [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    G.distSignlessLapSpectralRadius = minQuadTransmissionBound G ↔ IsTransmissionRegular G :=
  (distSignlessLapSpectralRadius_eq_minQuadTransmissionBound_iff hG).trans
    (forall_secondDistanceDegree_add_sq_eq_iff_isTransmissionRegular G)

/-- Upper quadratic-transmission bound holds with equality if and only if `G` is
transmission-regular. -/
theorem distSignlessLapSpectralRadius_eq_maxQuadTransmissionBound_iff_isTransmissionRegular
    [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    G.distSignlessLapSpectralRadius = maxQuadTransmissionBound G ↔ IsTransmissionRegular G :=
  (distSignlessLapSpectralRadius_eq_maxQuadTransmissionBound_iff hG).trans
    (forall_secondDistanceDegree_add_sq_eq_iff_isTransmissionRegular G)

/-- Either quadratic-transmission bound holds with equality if and only if `G` is
transmission-regular. -/
theorem distSignlessLapSpectralRadius_eq_min_or_max_quadTransmissionBound_iff_isTransmissionRegular
    [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    (G.distSignlessLapSpectralRadius = minQuadTransmissionBound G ∨
      G.distSignlessLapSpectralRadius = maxQuadTransmissionBound G) ↔ IsTransmissionRegular G :=
  (distSignlessLapSpectralRadius_eq_min_or_max_quadTransmissionBound_iff hG).trans
    (forall_secondDistanceDegree_add_sq_eq_iff_isTransmissionRegular G)

/-- On `Fin 1`, `(G.distSignlessLapMatrix ℝ) ^ 2` is the `1 × 1` zero matrix and is therefore not
irreducible (`IsIrreducible` requires a positive-length quiver path from `0` to `0`). -/
theorem not_isIrreducible_distSignlessLapMatrix_sq_fin_one (G : SimpleGraph (Fin 1)) :
    ¬ ((G.distSignlessLapMatrix ℝ) ^ 2).IsIrreducible := fun hIrr ↦ by
  have hQ0 : G.distSignlessLapMatrix ℝ = 0 := by
    ext a b
    rw [Subsingleton.elim b a, SimpleGraph.distSignlessLapMatrix_apply_eq,
      G.transmission_eq_zero_of_subsingleton a, Nat.cast_zero, Matrix.zero_apply]
  have hsq0 : (G.distSignlessLapMatrix ℝ) ^ 2 = 0 := by rw [hQ0, zero_pow two_ne_zero]
  obtain ⟨p, hp⟩ := hIrr.connected 0 0
  cases p with
  | nil => simp at hp
  | @cons b _ _ e =>
    have hpos : 0 < ((G.distSignlessLapMatrix ℝ) ^ 2) b 0 := e.down
    rw [hsq0, Matrix.zero_apply] at hpos; exact lt_irrefl 0 hpos

/-- Reducible equality characterization for the quadratic-transmission bounds on `Fin n`: when
`¬ ((G.distSignlessLapMatrix ℝ) ^ 2).IsIrreducible` (which for connected `G` on `0 < n` vertices
occurs precisely when `n = 1`), equality holds at either endpoint if and only if there exist a
permutation `σ : Equiv.Perm (Fin n)` and `r ≤ n` whose matrix `P = σ.symm.toPEquiv.toMatrix` places
zero diagonal blocks `O_r` and `O_{n - r}` in `Pᵀ * Q_D(G) * P` and makes `G.transmission ∘ σ`
constant on `{a | a.1 < r}` and on `{a | r ≤ a.1}`. -/
theorem
  distSignlessLapSpectralRadius_eq_min_or_max_quadTransmissionBound_iff_of_not_sq_isIrreducible
    {n : ℕ} (hn : 0 < n) {G : SimpleGraph (Fin n)} (hG : G.Connected)
    (hred : ¬ ((G.distSignlessLapMatrix ℝ) ^ 2).IsIrreducible) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    (G.distSignlessLapSpectralRadius = minQuadTransmissionBound G ∨
      G.distSignlessLapSpectralRadius = maxQuadTransmissionBound G) ↔
      ∃ (σ : Equiv.Perm (Fin n)) (r : ℕ), r ≤ n ∧
        (let P : Matrix (Fin n) (Fin n) ℝ := σ.symm.toPEquiv.toMatrix
         (∀ a b : Fin n, ((a.1 < r ∧ b.1 < r) ∨ (r ≤ a.1 ∧ r ≤ b.1)) →
           (Pᵀ * G.distSignlessLapMatrix ℝ * P) a b = 0) ∧
         (∀ a b : Fin n, a.1 < r → b.1 < r → G.transmission (σ a) = G.transmission (σ b)) ∧
         (∀ a b : Fin n, r ≤ a.1 → r ≤ b.1 → G.transmission (σ a) = G.transmission (σ b))) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rcases le_or_gt 2 n with hn2 | hn1
  · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn2
    exact False.elim (hred (isIrreducible_distSignlessLapMatrix_sq hG))
  · have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr (by omega)
    have hQ0 : G.distSignlessLapMatrix ℝ = 0 := by
      ext a b
      rw [Subsingleton.elim b a, SimpleGraph.distSignlessLapMatrix_apply_eq,
        G.transmission_eq_zero_of_subsingleton a, Nat.cast_zero, Matrix.zero_apply]
    have hlhs : G.distSignlessLapSpectralRadius = minQuadTransmissionBound G := by
      rw [SimpleGraph.distSignlessLapSpectralRadius_subsingleton,
        minQuadTransmissionBound_eq_sqrt_minRowSum, hQ0, zero_pow two_ne_zero, minRowSum_def]
      have h0 : matrixRowSum (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by ext a; simp
      rw [h0]
      have hinf : Finset.univ.inf' Finset.univ_nonempty (0 : Fin n → ℝ) = 0 :=
        le_antisymm (Finset.inf'_le _ (Finset.mem_univ ⟨0, hn⟩))
          (Finset.le_inf' Finset.univ_nonempty _ fun _ _ ↦ le_rfl)
      rw [hinf, Real.sqrt_zero]
    refine iff_of_true (Or.inl hlhs) ⟨1, 1, by omega, ?_, ?_, ?_⟩
    · intro a b _; rw [hQ0, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply]
    · intro a b _ _; rw [Subsingleton.elim a b]
    · intro a b _ _; rw [Subsingleton.elim a b]

end QuadTransmissionBounds

/-! ### 6. Intended-Domain Non-Vacuity and Strict-Inequality Benchmark on $P_3$ -/

section PathGraphThreeBenchmark

private lemma pathGraph_three_dists_and_data :
    (SimpleGraph.pathGraph 3).dist 0 1 = 1 ∧
      (SimpleGraph.pathGraph 3).dist 1 2 = 1 ∧
      (SimpleGraph.pathGraph 3).dist 0 2 = 2 ∧
      (SimpleGraph.pathGraph 3).transmission = ![3, 2, 3] ∧
      secondDistanceDegree (SimpleGraph.pathGraph 3) = ![8, 6, 8] := by
  have h01 : (SimpleGraph.pathGraph 3).Adj 0 1 := by simp [SimpleGraph.pathGraph_adj]
  have h12 : (SimpleGraph.pathGraph 3).Adj 1 2 := by simp [SimpleGraph.pathGraph_adj]
  have hn02 : ¬ (SimpleGraph.pathGraph 3).Adj 0 2 := by simp [SimpleGraph.pathGraph_adj]
  have hd01 : (SimpleGraph.pathGraph 3).dist 0 1 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h01
  have hd12 : (SimpleGraph.pathGraph 3).dist 1 2 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h12
  have hd02 : (SimpleGraph.pathGraph 3).dist 0 2 = 2 := by
    have hle : (SimpleGraph.pathGraph 3).dist 0 2 ≤ 2 := by
      simpa using SimpleGraph.dist_le (.cons h01 (.cons h12 .nil))
    have hgt : 1 < (SimpleGraph.pathGraph 3).dist 0 2 :=
      (SimpleGraph.connected_pathGraph_add_one 2).one_lt_dist_of_ne_of_not_adj (by decide) hn02
    omega
  have hd10 : (SimpleGraph.pathGraph 3).dist 1 0 = 1 := by rw [SimpleGraph.dist_comm, hd01]
  have hd20 : (SimpleGraph.pathGraph 3).dist 2 0 = 2 := by rw [SimpleGraph.dist_comm, hd02]
  have hd21 : (SimpleGraph.pathGraph 3).dist 2 1 = 1 := by rw [SimpleGraph.dist_comm, hd12]
  have htr : (SimpleGraph.pathGraph 3).transmission = ![3, 2, 3] := by
    ext i; fin_cases i <;> rw [SimpleGraph.transmission_def, Fin.sum_univ_three] <;>
      simp [hd01, hd12, hd02, hd10, hd20, hd21]
  refine ⟨hd01, hd12, hd02, htr, ?_⟩
  ext i
  fin_cases i <;> rw [secondDistanceDegree_def, Fin.sum_univ_three, htr] <;>
    simp [hd01, hd12, hd02, hd10, hd20, hd21]

/-- Exact distance signless Laplacian spectral radius of the path graph `SimpleGraph.pathGraph 3`
($P_3$): $\delta_1^Q(P_3) = \frac{7 + \sqrt{17}}{2}$. -/
theorem distSignlessLapSpectralRadius_pathGraph_three :
    (SimpleGraph.pathGraph 3).distSignlessLapSpectralRadius = (7 + Real.sqrt 17) / 2 := by
  obtain ⟨h01, h12, h02, htr, -⟩ := pathGraph_three_dists_and_data
  have h10 : (SimpleGraph.pathGraph 3).dist 1 0 = 1 := by rw [SimpleGraph.dist_comm, h01]
  have h20 : (SimpleGraph.pathGraph 3).dist 2 0 = 2 := by rw [SimpleGraph.dist_comm, h02]
  have h21 : (SimpleGraph.pathGraph 3).dist 2 1 = 1 := by rw [SimpleGraph.dist_comm, h12]
  let v : Fin 3 → ℝ := ![2, Real.sqrt 17 - 3, 2]
  have hsqrt_gt : 3 < Real.sqrt 17 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hv_pos : ∀ i : Fin 3, 0 < v i := fun i ↦ by
    fin_cases i
    exacts [zero_lt_two, sub_pos.mpr hsqrt_gt, zero_lt_two]
  have hsq17 : Real.sqrt 17 * Real.sqrt 17 = 17 := Real.mul_self_sqrt (by norm_num)
  have hQv : (SimpleGraph.pathGraph 3).distSignlessLapMatrix ℝ *ᵥ v =
      ((7 + Real.sqrt 17) / 2) • v := by
    ext i
    rw [SimpleGraph.distSignlessLapMatrix_mulVec_apply_split, Fin.sum_univ_three, htr]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, SimpleGraph.dist_self, h10, h20, v, Pi.smul_apply, smul_eq_mul]
      norm_num; ring
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, SimpleGraph.dist_self, h01, h21, v, Pi.smul_apply, smul_eq_mul]
      norm_num; linear_combination -hsq17 / 2
    · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, SimpleGraph.dist_self, h02, h12, v, Pi.smul_apply, smul_eq_mul]
      norm_num; ring
  rw [SimpleGraph.distSignlessLapSpectralRadius_def]
  exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul
    (SimpleGraph.pathGraph 3).distSignlessLapMatrix_nonneg hv_pos hQv

/-- Copy of `SimpleGraph.pathGraph 3` on `Fin 3` relabeled by `Equiv.swap 1 2` (`0 — 2 — 1`), so
that its vertex transmissions `![3, 3, 2]` are antitone (`3 ≥ 3 ≥ 2`). -/
def reorderedPathGraph3 : SimpleGraph (Fin 3) :=
  SimpleGraph.comap (Equiv.swap (1 : Fin 3) 2) (SimpleGraph.pathGraph 3)

private def reorderedPathGraph3Iso : reorderedPathGraph3 ≃g SimpleGraph.pathGraph 3 where
  toEquiv := Equiv.swap (1 : Fin 3) 2
  map_rel_iff' := Iff.rfl

/-- Strict-inequality benchmark on $P_3$ (`SimpleGraph.pathGraph 3` and its antitone-transmission
relabeling `reorderedPathGraph3`): $P_3$ is connected and non-transmission-regular with
transmissions `![3, 2, 3]` (`![3, 3, 2]` after relabeling) and second distance degrees `![8, 6, 8]`,
and all upper and lower bounds in this module hold as strict inequalities `<`. -/
theorem pathGraph_three_strict_bounds_witness :
    (SimpleGraph.pathGraph 3).Connected ∧
      ¬ IsTransmissionRegular (SimpleGraph.pathGraph 3) ∧
      reorderedPathGraph3.Connected ∧
      Antitone reorderedPathGraph3.transmission ∧
      ¬ IsTransmissionRegular reorderedPathGraph3 ∧
      minTransmissionRatioBound (SimpleGraph.pathGraph 3) = 5 ∧
      maxTransmissionRatioBound (SimpleGraph.pathGraph 3) = 17 / 3 ∧
      (SimpleGraph.pathGraph 3).distSignlessLapSpectralRadius <
        distMadenBound (SimpleGraph.pathGraph 3) ∧
      (∀ i : Fin 3,
        reorderedPathGraph3.distSignlessLapSpectralRadius <
          distHongYouBound reorderedPathGraph3 i) ∧
      minTransmissionRatioBound (SimpleGraph.pathGraph 3) <
        (SimpleGraph.pathGraph 3).distSignlessLapSpectralRadius ∧
      (SimpleGraph.pathGraph 3).distSignlessLapSpectralRadius <
        maxTransmissionRatioBound (SimpleGraph.pathGraph 3) ∧
      minQuadTransmissionBound (SimpleGraph.pathGraph 3) <
        (SimpleGraph.pathGraph 3).distSignlessLapSpectralRadius ∧
      (SimpleGraph.pathGraph 3).distSignlessLapSpectralRadius <
        maxQuadTransmissionBound (SimpleGraph.pathGraph 3) := by
  have hconn : (SimpleGraph.pathGraph 3).Connected := SimpleGraph.connected_pathGraph_add_one 2
  obtain ⟨-, -, -, htr, hT⟩ := pathGraph_three_dists_and_data
  have hnot_reg : ¬ IsTransmissionRegular (SimpleGraph.pathGraph 3) := fun hreg ↦ by
    have h01 := isTransmissionRegular_iff_forall_eq.mp hreg 0 1
    rw [congrFun htr 0, congrFun htr 1] at h01; norm_num at h01
  have hconn_reord : reorderedPathGraph3.Connected :=
    reorderedPathGraph3Iso.symm.connected_iff.mp hconn
  have hnot_reg_reord : ¬ IsTransmissionRegular reorderedPathGraph3 := fun hreg ↦
    hnot_reg ((Iso.isTransmissionRegular_iff reorderedPathGraph3Iso).mp hreg)
  have htr_reord : reorderedPathGraph3.transmission = ![3, 3, 2] := by
    ext i; rw [← reorderedPathGraph3Iso.transmission_eq i, htr]; fin_cases i <;> decide
  have hord_reord : Antitone reorderedPathGraph3.transmission := fun u v huv ↦ by
    rw [congrFun htr_reord u, congrFun htr_reord v]; fin_cases u <;> fin_cases v <;> simp_all
  have hratio : transmissionRatioTerm (SimpleGraph.pathGraph 3) = ![17 / 3, 5, 17 / 3] := by
    ext i; rw [transmissionRatioTerm_def, congrFun htr i, congrFun hT i]
    fin_cases i <;> norm_num
  have hmin_ratio : minTransmissionRatioBound (SimpleGraph.pathGraph 3) = 5 := by
    refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_)
    · exact (minTransmissionRatioBound_le (SimpleGraph.pathGraph 3) 1).trans_eq
        (by rw [congrFun hratio 1]; norm_num)
    · rw [congrFun hratio i]; fin_cases i <;> norm_num
  have hmax_ratio : maxTransmissionRatioBound (SimpleGraph.pathGraph 3) = 17 / 3 := by
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_) ?_
    · rw [congrFun hratio i]; fin_cases i <;> norm_num
    · exact (by rw [congrFun hratio 0]; norm_num : (17 / 3 : ℝ) = _).trans_le
        (le_maxTransmissionRatioBound (SimpleGraph.pathGraph 3) 0)
  have hlt_maden : (SimpleGraph.pathGraph 3).distSignlessLapSpectralRadius <
      distMadenBound (SimpleGraph.pathGraph 3) :=
    lt_of_le_of_ne (distSignlessLapSpectralRadius_le_distMadenBound hconn)
      (mt (distSignlessLapSpectralRadius_eq_distMadenBound_iff hconn).mp hnot_reg)
  have hlt_hy : ∀ i : Fin 3, reorderedPathGraph3.distSignlessLapSpectralRadius <
      distHongYouBound reorderedPathGraph3 i := fun i ↦
    lt_of_le_of_ne (distSignlessLapSpectralRadius_le_distHongYouBound hconn_reord hord_reord i)
      (mt (distSignlessLapSpectralRadius_eq_distHongYouBound_iff hconn_reord hord_reord i).mp
        hnot_reg_reord)
  have hlt_min_ratio : minTransmissionRatioBound (SimpleGraph.pathGraph 3) <
      (SimpleGraph.pathGraph 3).distSignlessLapSpectralRadius :=
    lt_of_le_of_ne (minTransmissionRatioBound_le_distSignlessLapSpectralRadius hconn)
      (Ne.symm (mt
        (distSignlessLapSpectralRadius_eq_minTransmissionRatioBound_iff_isTransmissionRegular
          hconn).mp hnot_reg))
  have hlt_max_ratio : (SimpleGraph.pathGraph 3).distSignlessLapSpectralRadius <
      maxTransmissionRatioBound (SimpleGraph.pathGraph 3) :=
    lt_of_le_of_ne (distSignlessLapSpectralRadius_le_maxTransmissionRatioBound hconn)
      (mt (distSignlessLapSpectralRadius_eq_maxTransmissionRatioBound_iff_isTransmissionRegular
        hconn).mp hnot_reg)
  have hlt_min_quad : minQuadTransmissionBound (SimpleGraph.pathGraph 3) <
      (SimpleGraph.pathGraph 3).distSignlessLapSpectralRadius :=
    lt_of_le_of_ne (minQuadTransmissionBound_le_distSignlessLapSpectralRadius _)
      (Ne.symm (mt
        (distSignlessLapSpectralRadius_eq_minQuadTransmissionBound_iff_isTransmissionRegular
          hconn).mp hnot_reg))
  have hlt_max_quad : (SimpleGraph.pathGraph 3).distSignlessLapSpectralRadius <
      maxQuadTransmissionBound (SimpleGraph.pathGraph 3) :=
    lt_of_le_of_ne (distSignlessLapSpectralRadius_le_maxQuadTransmissionBound _)
      (mt (distSignlessLapSpectralRadius_eq_maxQuadTransmissionBound_iff_isTransmissionRegular
        hconn).mp hnot_reg)
  exact ⟨hconn, hnot_reg, hconn_reord, hord_reord, hnot_reg_reord, hmin_ratio, hmax_ratio,
    hlt_maden, hlt_hy, hlt_min_ratio, hlt_max_ratio, hlt_min_quad, hlt_max_quad⟩

end PathGraphThreeBenchmark

end Papers.arxiv_1308_3427
