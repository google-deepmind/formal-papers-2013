module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Afonso S. Bandeira, Yutong Chen, Dustin G.
   Mixon, "Phase retrieval from power spectra of masked signals", arXiv:1303.4458 (v1),
   https://arxiv.org/abs/1303.4458. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Papers.arxiv_1303_4458.Defs

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Spectral Edge Expansion and Giant Component Connectivity (`Lemma 1`)

This module formalizes the Cheeger-style edge-boundary expansion inequality and the giant
connected component persistence theorem under edge or vertex deletion (`Lemma 1` /
`\label{lemma.spectral gap vs connectivity}`) from Section 2 of Bandeira, Chen, and Mixon
(`arXiv:1303.4458v1`).

## Main declarations

- `edgeBoundary_card_ge_of_spectralGap`: on any $d$-regular finite simple graph $G$ with
  nonnegative normalized spectral gap $\mathrm{spg}(G) \ge 0$, every vertex subset $S$ has at
  least $\mathrm{spg}(G) \cdot d \cdot |S|(|V| - |S|) / |V|$ boundary edges.
- `exists_connectedComponent_natCard_ge_of_deleteEdges`: deleting at most $\varepsilon d n$ edges
  ($0 \le \varepsilon \le \mathrm{spg}(G)/6$) leaves a connected component of size at least
  $(1 - 2\varepsilon / \mathrm{spg}(G)) n$.
- `exists_induce_connectedComponent_natCard_ge_of_card_le`: vertex-deletion corollary for
  deleting at most $\varepsilon n$ vertices.

## Source correspondence

From `FourierMasks.tex` (`arXiv:1303.4458v1`, Section 2):
- `Lemma 1` (`\label{lemma.spectral gap vs connectivity}`, lines 119–123):
  `edgeBoundary_card_ge_of_spectralGap`, `exists_connectedComponent_natCard_ge_of_deleteEdges`,
  `exists_induce_connectedComponent_natCard_ge_of_card_le`.

## Formalization Notes

None.
-/

public section

open Finset Matrix
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_1303_4458

/-! ### 1. Spectral Edge Expansion and Connectivity (`Lemma 1`) -/

section SpectralConnectivity

private noncomputable def cutIndicator {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 fun v : V ↦
    if v ∈ S then ((Fintype.card V - S.card : ℕ) : ℝ) else -(S.card : ℝ)

private lemma sum_cutIndicator_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) : ∑ v : V, cutIndicator S v = 0 := by
  have hsc : (Finset.univ \ S).card = Fintype.card V - S.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  calc ∑ v : V, cutIndicator S v
      = ∑ v ∈ S, ((Fintype.card V - S.card : ℕ) : ℝ) +
          ∑ v ∈ Finset.univ \ S, -(S.card : ℝ) := by
          rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
          exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun v hv ↦ by simp [cutIndicator, hv])
            (Finset.sum_congr rfl fun v hv ↦ by simp [cutIndicator, (Finset.mem_sdiff.mp hv).2])
    _ = (S.card : ℝ) * ((Fintype.card V - S.card : ℕ) : ℝ) +
          ((Fintype.card V - S.card : ℕ) : ℝ) * -(S.card : ℝ) := by simp [hsc, nsmul_eq_mul]
    _ = 0 := by ring

private lemma norm_sq_cutIndicator {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) :
    ‖cutIndicator S‖ ^ 2 =
      (S.card : ℝ) * ((Fintype.card V - S.card : ℕ) : ℝ) * (Fintype.card V : ℝ) := by
  have hsc : (Finset.univ \ S).card = Fintype.card V - S.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ v : V, ‖cutIndicator S v‖ ^ 2
      = ∑ v ∈ S, ((Fintype.card V - S.card : ℕ) : ℝ) ^ 2 +
          ∑ v ∈ Finset.univ \ S, (-(S.card : ℝ)) ^ 2 := by
          rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
          exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun v hv ↦ by simp [cutIndicator, hv])
            (Finset.sum_congr rfl fun v hv ↦ by simp [cutIndicator, (Finset.mem_sdiff.mp hv).2])
    _ = (S.card : ℝ) * ((Fintype.card V - S.card : ℕ) : ℝ) ^ 2 +
          ((Fintype.card V - S.card : ℕ) : ℝ) * (-(S.card : ℝ)) ^ 2 := by simp [hsc, nsmul_eq_mul]
    _ = (S.card : ℝ) * ((Fintype.card V - S.card : ℕ) : ℝ) *
          (((Fintype.card V - S.card : ℕ) : ℝ) + (S.card : ℝ)) := by ring
    _ = (S.card : ℝ) * ((Fintype.card V - S.card : ℕ) : ℝ) * (Fintype.card V : ℝ) := by
          rw [Nat.cast_sub S.card_le_univ]; ring

private lemma adjMatrix_real_inner_symm {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : EuclideanSpace ℝ V) :
    ⟪WithLp.toLp 2 ((G.adjMatrix ℝ) *ᵥ ⇑x), y⟫_ℝ =
      ⟪x, WithLp.toLp 2 ((G.adjMatrix ℝ) *ᵥ ⇑y)⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [SimpleGraph.adjMatrix_apply]
  by_cases huv : G.Adj u v <;> simp [huv, G.adj_comm]

private lemma adjMatrix_real_sum_row {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (v : V) :
    ∑ u : V, G.adjMatrix ℝ v u = (d : ℝ) := by
  rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset v))]
  · have h1 : ∑ u ∈ G.neighborFinset v, G.adjMatrix ℝ v u =
        ∑ _u ∈ G.neighborFinset v, (1 : ℝ) :=
      Finset.sum_congr rfl fun u hu ↦ by
        simp [SimpleGraph.adjMatrix_apply, (SimpleGraph.mem_neighborFinset _ _ _).mp hu]
    rw [h1, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, hreg v,
      nsmul_eq_mul, mul_one]
  · intro u _ hnu
    have hnad : ¬ G.Adj v u := fun h ↦ hnu ((SimpleGraph.mem_neighborFinset _ _ _).mpr h)
    simp [SimpleGraph.adjMatrix_apply, hnad]

private lemma adjMatrix_real_inner_ones_eigvec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (j : V) (hne : G.isHermitian_adjMatrix_real.eigenvalues j ≠ (d : ℝ)) :
    ⟪WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ)),
      G.isHermitian_adjMatrix_real.eigenvectorBasis j⟫_ℝ = 0 := by
  let hH := G.isHermitian_adjMatrix_real
  let b := hH.eigenvectorBasis
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 fun _ : V ↦ (1 : ℝ)
  have hvec : WithLp.toLp 2 ((G.adjMatrix ℝ) *ᵥ ⇑ones) = (d : ℝ) • ones := by
    ext v; simp only [Matrix.mulVec, dotProduct, ones, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, mul_one]; exact adjMatrix_real_sum_row G hreg v
  have h1 : ⟪WithLp.toLp 2 ((G.adjMatrix ℝ) *ᵥ ⇑ones), b j⟫_ℝ = (d : ℝ) * ⟪ones, b j⟫_ℝ := by
    rw [hvec, real_inner_smul_left]
  have hbj : WithLp.toLp 2 ((G.adjMatrix ℝ) *ᵥ ⇑(b j)) = hH.eigenvalues j • b j := by
    ext v; exact congrFun (hH.mulVec_eigenvectorBasis j) v
  have h2 : ⟪WithLp.toLp 2 ((G.adjMatrix ℝ) *ᵥ ⇑ones), b j⟫_ℝ =
      hH.eigenvalues j * ⟪ones, b j⟫_ℝ := by
    rw [adjMatrix_real_inner_symm, hbj, real_inner_smul_right]
  have hdiff : ((d : ℝ) - hH.eigenvalues j) * ⟪ones, b j⟫_ℝ = 0 := by linarith
  exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (Ne.symm hne))

private lemma adjMatrix_real_quad_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : EuclideanSpace ℝ V) :
    ⟪f, WithLp.toLp 2 ((G.adjMatrix ℝ) *ᵥ ⇑f)⟫_ℝ =
      ∑ j : V, G.isHermitian_adjMatrix_real.eigenvalues j *
        ⟪f, G.isHermitian_adjMatrix_real.eigenvectorBasis j⟫_ℝ ^ 2 := by
  let hH := G.isHermitian_adjMatrix_real
  let b := hH.eigenvectorBasis
  have hrepr : ⟪f, WithLp.toLp 2 ((G.adjMatrix ℝ) *ᵥ ⇑f)⟫_ℝ =
      ⟪∑ j : V, b.repr f j • b j, WithLp.toLp 2 ((G.adjMatrix ℝ) *ᵥ ⇑f)⟫_ℝ := by
    rw [b.sum_repr f]
  rw [hrepr, sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hbj : WithLp.toLp 2 ((G.adjMatrix ℝ) *ᵥ ⇑(b j)) = hH.eigenvalues j • b j := by
    ext v; exact congrFun (hH.mulVec_eigenvectorBasis j) v
  have hcomm_adj : ⟪b j, WithLp.toLp 2 ((G.adjMatrix ℝ) *ᵥ ⇑f)⟫_ℝ =
      ⟪WithLp.toLp 2 ((G.adjMatrix ℝ) *ᵥ ⇑f), b j⟫_ℝ := real_inner_comm _ _
  rw [real_inner_smul_left, b.repr_apply_apply, hcomm_adj, adjMatrix_real_inner_symm, hbj,
    real_inner_smul_right, real_inner_comm (b j) f]
  ring

/-- The top adjacency eigenvalue $\lambda_1(G)$ of a nonempty $d$-regular finite simple graph
equals its degree $d$. -/
theorem adjEigenvalues_zero_eq_of_isRegularOfDegree
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) (hV : 1 < Fintype.card V) :
    G.adjEigenvalues ⟨0, lt_trans zero_lt_one hV⟩ = (d : ℝ) := by
  classical
  let hH := G.isHermitian_adjMatrix_real
  let b := hH.eigenvectorBasis
  have hle_all : ∀ j : V, |hH.eigenvalues j| ≤ (d : ℝ) := by
    intro j
    have hex : ∃ v : V, b j v ≠ 0 := by
      by_contra hall; push Not at hall
      exact b.orthonormal.ne_zero j (by ext v; exact hall v)
    obtain ⟨v₀, hv₀⟩ := hex
    obtain ⟨vmax, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun v : V ↦ |b j v|)
      ⟨v₀, Finset.mem_univ v₀⟩
    have hvmax_pos : 0 < |b j vmax| :=
      lt_of_lt_of_le (abs_pos.mpr hv₀) (hmax v₀ (Finset.mem_univ v₀))
    have heig := congrFun (hH.mulVec_eigenvectorBasis j) vmax
    simp only [Pi.smul_apply, smul_eq_mul] at heig
    have habs : |hH.eigenvalues j| * |b j vmax| ≤ (d : ℝ) * |b j vmax| := by
      calc |hH.eigenvalues j| * |b j vmax|
          = |hH.eigenvalues j * b j vmax| := (abs_mul _ _).symm
        _ = |((G.adjMatrix ℝ) *ᵥ ⇑(b j)) vmax| := by rw [heig]
        _ = |∑ u : V, G.adjMatrix ℝ vmax u * b j u| := by simp [Matrix.mulVec, dotProduct]
        _ ≤ ∑ u : V, |G.adjMatrix ℝ vmax u * b j u| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ u ∈ G.neighborFinset vmax, |b j u| := by
            rw [← Finset.sum_subset (Finset.subset_univ (G.neighborFinset vmax))]
            · exact Finset.sum_congr rfl fun u hu ↦ by
                simp [SimpleGraph.adjMatrix_apply, (SimpleGraph.mem_neighborFinset _ _ _).mp hu]
            · intro u _ hnu
              have hnad : ¬ G.Adj vmax u :=
                fun h ↦ hnu ((SimpleGraph.mem_neighborFinset _ _ _).mpr h)
              simp [SimpleGraph.adjMatrix_apply, hnad]
        _ ≤ ∑ _u ∈ G.neighborFinset vmax, |b j vmax| :=
            Finset.sum_le_sum fun u _ ↦ hmax u (Finset.mem_univ u)
        _ = (d : ℝ) * |b j vmax| := by
            rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, hreg vmax,
              nsmul_eq_mul]
    exact le_of_mul_le_mul_right habs hvmax_pos
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 fun _ : V ↦ (1 : ℝ)
  have hones_ne : ones ≠ 0 := by
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp (lt_trans zero_lt_one hV)
    intro h; have hv := congrFun (congrArg WithLp.ofLp h) v; simp [ones] at hv
  have hex_eig : ∃ j : V, hH.eigenvalues j = (d : ℝ) := by
    by_contra hno; push Not at hno; apply hones_ne
    rw [← b.sum_repr ones]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [b.repr_apply_apply, real_inner_comm, adjMatrix_real_inner_ones_eigvec G hreg j (hno j),
      zero_smul]
  obtain ⟨j₀, hj₀⟩ := hex_eig
  have hroots : Multiset.map G.adjEigenvalues Finset.univ.val =
      Multiset.map hH.eigenvalues Finset.univ.val := by
    rw [← G.roots_charpoly_adjMatrix_real]; exact hH.roots_charpoly_eq_eigenvalues
  have hmem0 : G.adjEigenvalues ⟨0, lt_trans zero_lt_one hV⟩ ∈
      Multiset.map hH.eigenvalues Finset.univ.val := by
    rw [← hroots]
    exact Multiset.mem_map.mpr
      ⟨⟨0, lt_trans zero_lt_one hV⟩, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
  obtain ⟨j₁, _, hj₁⟩ := Multiset.mem_map.mp hmem0
  have hle_d : G.adjEigenvalues ⟨0, lt_trans zero_lt_one hV⟩ ≤ (d : ℝ) := by
    rw [← hj₁]; exact le_trans (le_abs_self _) (hle_all j₁)
  have hmem_d : (d : ℝ) ∈ Multiset.map G.adjEigenvalues Finset.univ.val := by
    rw [hroots]; exact Multiset.mem_map.mpr ⟨j₀, Finset.mem_val.mpr (Finset.mem_univ _), hj₀⟩
  obtain ⟨k₀, _, hk₀⟩ := Multiset.mem_map.mp hmem_d
  have hge_d : (d : ℝ) ≤ G.adjEigenvalues ⟨0, lt_trans zero_lt_one hV⟩ := by
    rw [← hk₀]; exact G.adjEigenvalues_antitone (Fin.le_def.mpr (Nat.zero_le k₀.1))
  exact le_antisymm hle_d hge_d

/-- **Lemma 1 (spectral edge-expansion inequality)**: on any `d`-regular finite simple graph `G`
with nonnegative spectral gap $\mathrm{spg}(G) \ge 0$, every vertex subset $S \subseteq V$ has at
least $\mathrm{spg}(G) \cdot d \cdot |S|(|V| - |S|) / |V|$ boundary edges leaving $S$. -/
theorem edgeBoundary_card_ge_of_spectralGap
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) (hspg : 0 ≤ spectralGap G d)
    (S : Finset V) :
    spectralGap G d * (d : ℝ) * (S.card : ℝ) * ((Fintype.card V - S.card : ℕ) : ℝ) /
      (Fintype.card V : ℝ) ≤
      ((Finset.univ.filter fun p : V × V ↦ p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2).card : ℝ) := by
  classical
  by_cases hS0 : S.card = 0; · simp [hS0]
  by_cases hSn : S.card = Fintype.card V; · simp [hSn]
  have hlt_n : S.card < Fintype.card V := lt_of_le_of_ne S.card_le_univ hSn
  have hV : 1 < Fintype.card V := by omega
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (lt_trans zero_lt_one hV)
  by_cases hd0 : d = 0; · subst hd0; simp
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
  let hH := G.isHermitian_adjMatrix_real
  let b := hH.eigenvectorBasis
  let i₀ : Fin (Fintype.card V) := ⟨0, lt_trans zero_lt_one hV⟩
  let M₂ : ℝ := (Finset.univ.erase i₀).sup' (fin_univ_erase_zero_nonempty hV)
    fun i ↦ |G.adjEigenvalues i|
  have hspg_eq : spectralGap G d = (1 / (d : ℝ)) * ((d : ℝ) - M₂) := by
    rw [spectralGap_def hV, adjEigenvalues_zero_eq_of_isRegularOfDegree G hreg hV]
  have hM₂_le_d : M₂ ≤ (d : ℝ) := by
    rw [hspg_eq] at hspg; have hsub : 0 ≤ (d : ℝ) - M₂ := by nlinarith [one_div_pos.mpr hd_pos]
    linarith
  have hroots : Multiset.map G.adjEigenvalues Finset.univ.val =
      Multiset.map hH.eigenvalues Finset.univ.val := by
    rw [← G.roots_charpoly_adjMatrix_real]; exact hH.roots_charpoly_eq_eigenvalues
  let f : EuclideanSpace ℝ V := cutIndicator S
  have hnorm_sq : ‖f‖ ^ 2 = ∑ j : V, ⟪f, b j⟫_ℝ ^ 2 := by
    rw [← b.repr.norm_map f, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Real.norm_eq_abs, sq_abs, b.repr_apply_apply, real_inner_comm]
  have hquad_bound : ⟪f, WithLp.toLp 2 ((G.adjMatrix ℝ) *ᵥ ⇑f)⟫_ℝ ≤ M₂ * ‖f‖ ^ 2 := by
    rw [adjMatrix_real_quad_eq_sum G f, hnorm_sq, Finset.mul_sum]
    by_cases hM₂_eq_d : M₂ = (d : ℝ)
    · rw [hM₂_eq_d]; refine Finset.sum_le_sum fun j _ ↦ ?_
      have hmem : hH.eigenvalues j ∈ Multiset.map G.adjEigenvalues Finset.univ.val := by
        rw [hroots]; exact Multiset.mem_map.mpr ⟨j, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
      obtain ⟨k, _, hk⟩ := Multiset.mem_map.mp hmem
      have hle_d : hH.eigenvalues j ≤ (d : ℝ) := by
        rw [← hk, ← adjEigenvalues_zero_eq_of_isRegularOfDegree G hreg hV]
        exact G.adjEigenvalues_antitone (Fin.le_def.mpr (Nat.zero_le k.1))
      exact mul_le_mul_of_nonneg_right hle_d (sq_nonneg _)
    · have hM₂_lt_d : M₂ < (d : ℝ) := lt_of_le_of_ne hM₂_le_d hM₂_eq_d
      have huniv : Finset.univ.val = i₀ ::ₘ (Finset.univ.erase i₀).val :=
        (Multiset.cons_erase (Finset.mem_val.mpr (Finset.mem_univ i₀))).symm
      have h0eq : G.adjEigenvalues i₀ = (d : ℝ) :=
        adjEigenvalues_zero_eq_of_isRegularOfDegree G hreg hV
      have hmult_one : (Multiset.map hH.eigenvalues Finset.univ.val).count (d : ℝ) = 1 := by
        rw [← hroots, huniv, Multiset.map_cons, Multiset.count_cons, h0eq]; simp only [↓reduceIte]
        have hrest :
            (Multiset.map G.adjEigenvalues (Finset.univ.erase i₀).val).count (d : ℝ) = 0 := by
          rw [Multiset.count_eq_zero]; intro hmem
          obtain ⟨k, hk, hkeq⟩ := Multiset.mem_map.mp hmem
          have hle_M₂ : |G.adjEigenvalues k| ≤ M₂ :=
            Finset.le_sup' (fun i ↦ |G.adjEigenvalues i|) hk
          rw [hkeq, abs_of_pos hd_pos] at hle_M₂; linarith
        omega
      let ones : EuclideanSpace ℝ V := WithLp.toLp 2 fun _ : V ↦ (1 : ℝ)
      have horth_f_ones : ⟪f, ones⟫_ℝ = 0 := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, ones, one_mul]
        exact sum_cutIndicator_eq_zero S
      have hex_jd : ∃! j : V, hH.eigenvalues j = (d : ℝ) := by
        have hpos : 0 < (Multiset.map hH.eigenvalues Finset.univ.val).count (d : ℝ) := by omega
        obtain ⟨j₀, _, hj₀⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp hpos)
        refine ⟨j₀, hj₀, fun j₁ hj₁ ↦ ?_⟩
        by_contra hne
        have hcnt := Multiset.count_le_of_le (d : ℝ)
          (Multiset.map_le_map (f := hH.eigenvalues)
            (Finset.val_le_iff.mpr (Finset.subset_univ ({j₀, j₁} : Finset V))))
        rw [Finset.insert_val_of_notMem (Finset.notMem_singleton.mpr (Ne.symm hne)),
          Finset.singleton_val, Multiset.map_cons, Multiset.map_singleton,
          Multiset.count_cons, Multiset.count_singleton, hj₀, hj₁] at hcnt
        simp at hcnt; omega
      obtain ⟨j_d, hj_d, hj_d_uniq⟩ := hex_jd
      have hones_eq : ones = ⟪ones, b j_d⟫_ℝ • b j_d := by
        have hsum : ones = ∑ j : V, b.repr ones j • b j := (b.sum_repr ones).symm
        conv_lhs => rw [hsum]
        refine (Finset.sum_eq_single j_d
          (fun j _ hne ↦ by
            rw [b.repr_apply_apply, real_inner_comm,
              adjMatrix_real_inner_ones_eigvec G hreg j (fun h ↦ hne (hj_d_uniq j h)), zero_smul])
          (fun hmem ↦ absurd (Finset.mem_univ j_d) hmem)).trans ?_
        rw [b.repr_apply_apply, real_inner_comm]
      have hones_coeff_ne : ⟪ones, b j_d⟫_ℝ ≠ 0 := by
        intro hc; rw [hc, zero_smul] at hones_eq
        obtain ⟨v⟩ := Fintype.card_pos_iff.mp (lt_trans zero_lt_one hV)
        have hv := congrFun (congrArg WithLp.ofLp hones_eq) v; simp [ones] at hv
      have hf_jd : ⟪f, b j_d⟫_ℝ = 0 := by
        have h0 : ⟪f, ⟪ones, b j_d⟫_ℝ • b j_d⟫_ℝ = 0 := by rw [← hones_eq, horth_f_ones]
        rw [real_inner_smul_right] at h0
        exact (mul_eq_zero.mp h0).resolve_left hones_coeff_ne
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hjd_eq : j = j_d
      · subst hjd_eq
        change hH.eigenvalues j * ⟪f, b j⟫_ℝ ^ 2 ≤ M₂ * ⟪f, b j⟫_ℝ ^ 2
        rw [hf_jd]; simp
      · have hne_d : hH.eigenvalues j ≠ (d : ℝ) := fun h ↦ hjd_eq (hj_d_uniq j h)
        have hmem_all : hH.eigenvalues j ∈ Multiset.map G.adjEigenvalues Finset.univ.val := by
          rw [hroots]; exact Multiset.mem_map.mpr ⟨j, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
        rw [huniv, Multiset.map_cons, Multiset.mem_cons, h0eq] at hmem_all
        obtain ⟨k, hk_erase, hkeq⟩ := Multiset.mem_map.mp (hmem_all.resolve_left hne_d)
        have hle_M₂ : hH.eigenvalues j ≤ M₂ := by
          rw [← hkeq]
          exact le_trans (le_abs_self _) (Finset.le_sup' (fun i ↦ |G.adjEigenvalues i|) hk_erase)
        exact mul_le_mul_of_nonneg_right hle_M₂ (sq_nonneg _)
  let E_bdry := Finset.univ.filter fun p : V × V ↦ p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2
  have hlap_id : 2 * (Fintype.card V : ℝ) ^ 2 * (E_bdry.card : ℝ) =
      2 * (d : ℝ) * ‖f‖ ^ 2 - 2 * ⟪f, WithLp.toLp 2 ((G.adjMatrix ℝ) *ᵥ ⇑f)⟫_ℝ := by
    have hsum_diff :
        ∑ p : V × V, G.adjMatrix ℝ p.1 p.2 * (f p.1 - f p.2) ^ 2 =
          2 * (Fintype.card V : ℝ) ^ 2 * (E_bdry.card : ℝ) := by
      let E_ba := Finset.univ.filter fun p : V × V ↦ p.1 ∉ S ∧ p.2 ∈ S ∧ G.Adj p.1 p.2
      have hdisj : Disjoint E_bdry E_ba := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
        simp only [E_bdry, E_ba, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        exact hp2.1 hp1.1
      have hba_card : E_ba.card = E_bdry.card :=
        Finset.card_bij (fun p _ ↦ (p.2, p.1))
          (fun p hp ↦ by
            simp only [E_ba, E_bdry, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩)
          (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
          (fun q hq ↦ by
            simp only [E_bdry, E_ba, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
            exact ⟨(q.2, q.1), ⟨hq.2.1, hq.1, hq.2.2.symm⟩, rfl⟩)
      rw [← Finset.sum_subset (Finset.subset_univ (E_bdry ∪ E_ba)), Finset.sum_union hdisj]
      · have h1 : ∑ p ∈ E_bdry, G.adjMatrix ℝ p.1 p.2 * (f p.1 - f p.2) ^ 2 =
            (E_bdry.card : ℝ) * (Fintype.card V : ℝ) ^ 2 := by
          have hterm : ∀ p ∈ E_bdry,
              G.adjMatrix ℝ p.1 p.2 * (f p.1 - f p.2) ^ 2 = (Fintype.card V : ℝ) ^ 2 := by
            intro p hp
            simp only [E_bdry, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            have hdiff : f p.1 - f p.2 = (Fintype.card V : ℝ) := by
              simp only [f, cutIndicator, hp.1, hp.2.1, ↓reduceIte]
              rw [Nat.cast_sub S.card_le_univ]; ring
            simp [SimpleGraph.adjMatrix_apply, hp.2.2, hdiff]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
        have h2 : ∑ p ∈ E_ba, G.adjMatrix ℝ p.1 p.2 * (f p.1 - f p.2) ^ 2 =
            (E_ba.card : ℝ) * (Fintype.card V : ℝ) ^ 2 := by
          have hterm : ∀ p ∈ E_ba,
              G.adjMatrix ℝ p.1 p.2 * (f p.1 - f p.2) ^ 2 = (Fintype.card V : ℝ) ^ 2 := by
            intro p hp
            simp only [E_ba, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            have hdiff : f p.1 - f p.2 = -(Fintype.card V : ℝ) := by
              simp only [f, cutIndicator, hp.1, hp.2.1, ↓reduceIte]
              rw [Nat.cast_sub S.card_le_univ]; ring
            simp [SimpleGraph.adjMatrix_apply, hp.2.2, hdiff]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
        rw [h1, h2, hba_card]; ring
      · intro p _ hnot
        simp only [E_bdry, E_ba, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and] at hnot
        by_cases hadj : G.Adj p.1 p.2
        · by_cases hp1 : p.1 ∈ S <;> by_cases hp2 : p.2 ∈ S
          · simp [f, cutIndicator, hp1, hp2]
          · exact absurd (Or.inl ⟨hp1, hp2, hadj⟩) hnot
          · exact absurd (Or.inr ⟨hp1, hp2, hadj⟩) hnot
          · simp [f, cutIndicator, hp1, hp2]
        · simp [SimpleGraph.adjMatrix_apply, hadj]
    have hsum_expand :
        ∑ p : V × V, G.adjMatrix ℝ p.1 p.2 * (f p.1 - f p.2) ^ 2 =
          2 * (d : ℝ) * ‖f‖ ^ 2 - 2 * ⟪f, WithLp.toLp 2 ((G.adjMatrix ℝ) *ᵥ ⇑f)⟫_ℝ := by
      have hexp : ∑ p : V × V, G.adjMatrix ℝ p.1 p.2 * (f p.1 - f p.2) ^ 2 =
          (∑ p : V × V, G.adjMatrix ℝ p.1 p.2 * f p.1 ^ 2) +
            (∑ p : V × V, G.adjMatrix ℝ p.1 p.2 * f p.2 ^ 2) -
              2 * ∑ p : V × V, f p.1 * (G.adjMatrix ℝ p.1 p.2 * f p.2) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun p _ ↦ by ring
      rw [hexp, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hterm1 : ∑ u : V, ∑ v : V, G.adjMatrix ℝ u v * f u ^ 2 = (d : ℝ) * ‖f‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.sum_mul, adjMatrix_real_sum_row G hreg u, Real.norm_eq_abs, sq_abs, mul_comm]
      have hterm2 : ∑ u : V, ∑ v : V, G.adjMatrix ℝ u v * f v ^ 2 = (d : ℝ) * ‖f‖ ^ 2 := by
        rw [Finset.sum_comm, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← Finset.sum_mul]
        have hcol : ∑ u : V, G.adjMatrix ℝ u v = (d : ℝ) := by
          have hsym : ∀ u : V, G.adjMatrix ℝ u v = G.adjMatrix ℝ v u := fun u ↦ by
            simp only [SimpleGraph.adjMatrix_apply]
            by_cases huv : G.Adj u v
            · simp [huv, huv.symm]
            · have hvu : ¬ G.Adj v u := fun h ↦ huv h.symm; simp [huv, hvu]
          simp_rw [hsym]; exact adjMatrix_real_sum_row G hreg v
        rw [hcol, Real.norm_eq_abs, sq_abs, mul_comm]
      have hterm3 : ∑ u : V, ∑ v : V, f u * (G.adjMatrix ℝ u v * f v) =
          ⟪f, WithLp.toLp 2 ((G.adjMatrix ℝ) *ᵥ ⇑f)⟫_ℝ := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Matrix.mulVec]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun v _ ↦ by ring
      rw [hterm1, hterm2, hterm3]; ring
    linarith
  have hge : ((d : ℝ) - M₂) * ‖f‖ ^ 2 ≤ (Fintype.card V : ℝ) ^ 2 * (E_bdry.card : ℝ) := by nlinarith
  rw [norm_sq_cutIndicator] at hge; rw [hspg_eq, div_le_iff₀ hn_pos]
  have hcancel : (1 / (d : ℝ)) * ((d : ℝ) - M₂) * (d : ℝ) * (S.card : ℝ) *
      ((Fintype.card V - S.card : ℕ) : ℝ) * (Fintype.card V : ℝ) =
      ((d : ℝ) - M₂) * ((S.card : ℝ) * ((Fintype.card V - S.card : ℕ) : ℝ) *
        (Fintype.card V : ℝ)) := by field_simp [hd_pos.ne']
  have hrhs : (E_bdry.card : ℝ) * (Fintype.card V : ℝ) * (Fintype.card V : ℝ) =
      (Fintype.card V : ℝ) ^ 2 * (E_bdry.card : ℝ) := by ring
  nlinarith

private lemma natCard_connectedComponent_eq_card_filter
    {V : Type*} [Fintype V] (H : SimpleGraph V) (C : H.ConnectedComponent)
    [DecidablePred fun v : V ↦ H.connectedComponentMk v = C] :
    Nat.card C = (Finset.univ.filter fun v : V ↦ H.connectedComponentMk v = C).card := by
  have hsub : C ≃ {v : V // H.connectedComponentMk v = C} :=
    Equiv.subtypeEquivRight fun v ↦ SimpleGraph.ConnectedComponent.mem_supp_iff C v
  rw [Nat.card_congr hsub, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma sum_natCard_connectedComponent
    {V : Type*} [Fintype V] (H : SimpleGraph V) (T : Finset H.ConnectedComponent)
    [DecidablePred fun v : V ↦ H.connectedComponentMk v ∈ T] :
    ∑ C ∈ T, Nat.card C = (Finset.univ.filter fun v : V ↦ H.connectedComponentMk v ∈ T).card := by
  classical
  simp_rw [natCard_connectedComponent_eq_card_filter]
  rw [← Finset.card_biUnion]
  · congr 1; ext v; simp
  · intro C₁ _ C₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]; intro v hv1 hv2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    exact hne (hv1.symm.trans hv2)

private lemma exists_subset_sum_between_of_le_third_aux
    {α : Type*} [DecidableEq α] (U : Finset α) (w : α → ℕ) (n : ℕ) (hn : 0 < n)
    (hsum : n ≤ ∑ x ∈ U, w x) (hw : ∀ x ∈ U, 3 * w x < n) (k : ℕ) :
    ∀ T ⊆ U, (U \ T).card ≤ k → 3 * ∑ x ∈ T, w x < n →
      ∃ T' ⊆ U, n ≤ 3 * ∑ x ∈ T', w x ∧ 3 * ∑ x ∈ T', w x < 2 * n := by
  induction k with
  | zero =>
      intro T hTU hk _
      have hUT : U = T := Finset.Subset.antisymm
        (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)))
        hTU
      subst hUT; omega
  | succ k ih =>
      intro T hTU hk hT3
      have hne_diff : (U \ T).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp
        have hUT : U = T := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hemp) hTU
        subst hUT; omega
      obtain ⟨a, ha⟩ := hne_diff
      obtain ⟨haU, haT⟩ := Finset.mem_sdiff.mp ha
      let T' := insert a T
      have hT'U : T' ⊆ U := Finset.insert_subset haU hTU
      have hsumT' : ∑ x ∈ T', w x = w a + ∑ x ∈ T, w x := Finset.sum_insert haT
      by_cases hreach : n ≤ 3 * ∑ x ∈ T', w x
      · exact ⟨T', hT'U, hreach, by have hwa := hw a haU; omega⟩
      · push Not at hreach
        have hcard_lt : (U \ T').card < (U \ T).card := by
          apply Finset.card_lt_card; rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.sdiff_subset_sdiff (Finset.Subset.refl U) (Finset.subset_insert a T), ?_⟩
          intro heq; exact (Finset.mem_sdiff.mp (heq ▸ ha)).2 (Finset.mem_insert_self a T)
        exact ih T' hT'U (by omega) hreach

private lemma exists_subset_sum_between_of_le_third
    {α : Type*} (U : Finset α) (w : α → ℕ) (n : ℕ) (hn : 0 < n)
    (hsum : n ≤ ∑ x ∈ U, w x) (hw : ∀ x ∈ U, 3 * w x < n) :
    ∃ T ⊆ U, n ≤ 3 * ∑ x ∈ T, w x ∧ 3 * ∑ x ∈ T, w x < 2 * n := by
  classical
  exact exists_subset_sum_between_of_le_third_aux U w n hn hsum hw U.card ∅
    (Finset.empty_subset U) (by simp) (by simpa using hn)

/-- **Lemma 1 (edge deletion)**: on a `d`-regular graph `G` with `n` vertices and spectral gap
$\mathrm{spg}(G) > 0$, for any $\varepsilon \in [0, \mathrm{spg}(G)/6]$, deleting any set `F` of at
most $\varepsilon d n$ edges leaves a connected component of size at least
$(1 - 2\varepsilon / \mathrm{spg}(G)) n$. -/
theorem exists_connectedComponent_natCard_ge_of_deleteEdges
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ spectralGap G d / 6) (hspg : 0 < spectralGap G d)
    (F : Finset (Sym2 V)) (hF : (F.card : ℝ) ≤ ε * (d : ℝ) * (Fintype.card V : ℝ)) :
    ∃ C : (G.deleteEdges (F : Set (Sym2 V))).ConnectedComponent,
      (1 - 2 * ε / spectralGap G d) * (Fintype.card V : ℝ) ≤ (Nat.card C : ℝ) := by
  classical
  have hV : 1 < Fintype.card V := by
    by_contra hle; rw [spectralGap_of_card_le_one (Nat.not_lt.mp hle)] at hspg; linarith
  have hd0 : d ≠ 0 := by intro hd; subst hd; rw [spectralGap_zero] at hspg; linarith
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (lt_trans zero_lt_one hV)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
  have hε_div_nonneg : 0 ≤ ε / spectralGap G d := div_nonneg hε0 (le_of_lt hspg)
  let G' := G.deleteEdges (F : Set (Sym2 V))
  have hcut_le : ∀ T : Finset G'.ConnectedComponent,
      let S := Finset.univ.filter fun v : V ↦ G'.connectedComponentMk v ∈ T
      (S.card : ℝ) * ((Fintype.card V - S.card : ℕ) : ℝ) ≤
        (ε / spectralGap G d) * (Fintype.card V : ℝ) ^ 2 := by
    intro T S
    let E_bdry := Finset.univ.filter fun p : V × V ↦ p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2
    have hbdry_le_F : E_bdry.card ≤ F.card := by
      calc E_bdry.card
          = (E_bdry.image fun p : V × V ↦ s(p.1, p.2)).card := by
              symm; refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ hseq ↦ ?_
              simp only [E_bdry, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
                true_and] at hp₁ hp₂
              rcases Sym2.eq_iff.mp hseq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Prod.ext h1 h2
              · exfalso; rw [h1] at hp₁; exact hp₂.2.1 hp₁.1
        _ ≤ F.card := by
              refine Finset.card_le_card fun e he ↦ ?_
              obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
              simp only [E_bdry, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
              by_contra hnotF
              have hadj' : G'.Adj p.1 p.2 := SimpleGraph.deleteEdges_adj.mpr ⟨hp.2.2, hnotF⟩
              exact hp.2.1 (SimpleGraph.ConnectedComponent.eq.mpr hadj'.reachable ▸ hp.1)
    have hexp := edgeBoundary_card_ge_of_spectralGap G hreg (le_of_lt hspg) S
    have hbdry_real : (E_bdry.card : ℝ) ≤ ε * (d : ℝ) * (Fintype.card V : ℝ) :=
      le_trans (Nat.cast_le.mpr hbdry_le_F) hF
    have hprod_le : spectralGap G d * (d : ℝ) * (S.card : ℝ) *
        ((Fintype.card V - S.card : ℕ) : ℝ) ≤ ε * (d : ℝ) * (Fintype.card V : ℝ) ^ 2 := by
      have h1 := (div_le_iff₀ hn_pos).mp (le_trans hexp hbdry_real); nlinarith
    have hspgd_pos : 0 < spectralGap G d * (d : ℝ) := mul_pos hspg hd_pos
    have hdiv_le : (S.card : ℝ) * ((Fintype.card V - S.card : ℕ) : ℝ) ≤
        ε * (d : ℝ) * (Fintype.card V : ℝ) ^ 2 / (spectralGap G d * (d : ℝ)) := by
      rw [le_div_iff₀' hspgd_pos]; nlinarith
    have hrhs_eq : ε * (d : ℝ) * (Fintype.card V : ℝ) ^ 2 / (spectralGap G d * (d : ℝ)) =
        (ε / spectralGap G d) * (Fintype.card V : ℝ) ^ 2 := by field_simp [hd_pos.ne', hspg.ne']
    linarith
  by_cases hbig : ∃ C₁ : G'.ConnectedComponent, Fintype.card V < 2 * Nat.card C₁
  · obtain ⟨C₁, hC₁⟩ := hbig; refine ⟨C₁, ?_⟩
    let T := Finset.univ.erase C₁
    let S := Finset.univ.filter fun v : V ↦ G'.connectedComponentMk v ∈ T
    have hScard : S.card = Fintype.card V - Nat.card C₁ := by
      have hcomp_eq : S = Finset.univ \
          (Finset.univ.filter fun v : V ↦ G'.connectedComponentMk v = C₁) := by ext v; simp [S, T]
      rw [hcomp_eq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        natCard_connectedComponent_eq_card_filter]
    have hC₁_le : Nat.card C₁ ≤ Fintype.card V := by
      rw [natCard_connectedComponent_eq_card_filter]; exact Finset.card_le_univ _
    have hrem : Fintype.card V - S.card = Nat.card C₁ := by omega
    have hbound := hcut_le T; dsimp only at hbound; rw [hrem] at hbound
    have hhalf : (Fintype.card V : ℝ) / 2 < (Nat.card C₁ : ℝ) := by
      have hC₁r : (Fintype.card V : ℝ) < 2 * (Nat.card C₁ : ℝ) := by exact_mod_cast hC₁
      linarith
    have hS_mul : (S.card : ℝ) * ((Fintype.card V : ℝ) / 2) ≤
        (ε / spectralGap G d) * (Fintype.card V : ℝ) ^ 2 := by
      have h0 : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _; nlinarith
    have hS_le : (S.card : ℝ) ≤ (2 * ε / spectralGap G d) * (Fintype.card V : ℝ) := by
      have h1 : (S.card : ℝ) * (Fintype.card V : ℝ) ≤
          (2 * ε / spectralGap G d) * (Fintype.card V : ℝ) * (Fintype.card V : ℝ) := by
        have h2 : (2 * ε / spectralGap G d) * (Fintype.card V : ℝ) * (Fintype.card V : ℝ) =
            2 * ((ε / spectralGap G d) * (Fintype.card V : ℝ) ^ 2) := by ring
        linarith
      exact le_of_mul_le_mul_right h1 hn_pos
    have hC₁_real : (Nat.card C₁ : ℝ) = (Fintype.card V : ℝ) - (S.card : ℝ) := by
      rw [hScard, Nat.cast_sub hC₁_le]; ring
    linarith [hε_div_nonneg]
  · push Not at hbig; exfalso
    have hsum_univ : ∑ C : G'.ConnectedComponent, Nat.card C = Fintype.card V := by
      rw [sum_natCard_connectedComponent]; simp
    have hex_T : ∃ T : Finset G'.ConnectedComponent,
        Fintype.card V ≤ 3 * ∑ C ∈ T, Nat.card C ∧
          3 * ∑ C ∈ T, Nat.card C ≤ 2 * Fintype.card V := by
      by_cases hex1 : ∃ C : G'.ConnectedComponent, Fintype.card V ≤ 3 * Nat.card C
      · obtain ⟨C, hC⟩ := hex1; refine ⟨{C}, by simpa using hC, ?_⟩
        simp only [Finset.sum_singleton]; have hC2 := hbig C; omega
      · push Not at hex1
        obtain ⟨T, _, hlo, hhi⟩ := exists_subset_sum_between_of_le_third Finset.univ
          (fun C : G'.ConnectedComponent ↦ Nat.card C) (Fintype.card V)
          (lt_trans zero_lt_one hV) (le_of_eq hsum_univ.symm) (fun C _ ↦ hex1 C)
        exact ⟨T, hlo, le_of_lt hhi⟩
    obtain ⟨T, hlo, hhi⟩ := hex_T
    let S := Finset.univ.filter fun v : V ↦ G'.connectedComponentMk v ∈ T
    have hScard : S.card = ∑ C ∈ T, Nat.card C := (sum_natCard_connectedComponent G' T).symm
    have hS_lo : (Fintype.card V : ℝ) / 3 ≤ (S.card : ℝ) := by
      have hlor : (Fintype.card V : ℝ) ≤ 3 * (S.card : ℝ) := by rw [hScard]; exact_mod_cast hlo
      linarith
    have hS_hi : (S.card : ℝ) ≤ 2 * (Fintype.card V : ℝ) / 3 := by
      have hhir : 3 * (S.card : ℝ) ≤ 2 * (Fintype.card V : ℝ) := by rw [hScard]; exact_mod_cast hhi
      linarith
    have hbound := hcut_le T; dsimp only at hbound; rw [Nat.cast_sub S.card_le_univ] at hbound
    have hquad : (2 / 9 : ℝ) * (Fintype.card V : ℝ) ^ 2 ≤
        (S.card : ℝ) * ((Fintype.card V : ℝ) - (S.card : ℝ)) := by nlinarith
    have heps_div : ε / spectralGap G d ≤ 1 / 6 := by rw [div_le_iff₀ hspg]; linarith
    have hn2_pos : 0 < (Fintype.card V : ℝ) ^ 2 := sq_pos_of_pos hn_pos
    nlinarith

/-- **Lemma 1 (vertex-deletion corollary for Theorem 10)**: deleting any vertex set `Z` with
$|Z| \le \varepsilon n$ from a `d`-regular graph `G` with $\mathrm{spg}(G) > 0$ and
$\varepsilon \le \mathrm{spg}(G)/6$ leaves a connected component of size at least
$(1 - 2\varepsilon / \mathrm{spg}(G)) n$ (when that threshold exceeds `1`). -/
theorem exists_induce_connectedComponent_natCard_ge_of_card_le
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ spectralGap G d / 6) (hspg : 0 < spectralGap G d)
    (Z : Finset V) (hZ : (Z.card : ℝ) ≤ ε * (Fintype.card V : ℝ))
    (hgt1 : 1 < (1 - 2 * ε / spectralGap G d) * (Fintype.card V : ℝ)) :
    ∃ C : (G.induce {v : V | v ∉ Z}).ConnectedComponent,
      (1 - 2 * ε / spectralGap G d) * (Fintype.card V : ℝ) ≤ (Nat.card C : ℝ) := by
  classical
  let incPairs := (Z ×ˢ Finset.univ).filter fun p : V × V ↦ G.Adj p.1 p.2
  let F : Finset (Sym2 V) := incPairs.image fun p : V × V ↦ s(p.1, p.2)
  have hF_card : F.card ≤ Z.card * d := by
    calc F.card ≤ incPairs.card := Finset.card_image_le
      _ = ∑ z ∈ Z, (Finset.univ.filter fun u : V ↦ G.Adj z u).card := by
            rw [Finset.card_filter, Finset.sum_product]
            exact Finset.sum_congr rfl fun z _ ↦ (Finset.card_filter _ _).symm
      _ = Z.card * d := by
            have hdeg : ∀ z ∈ Z, (Finset.univ.filter fun u : V ↦ G.Adj z u).card = d := fun z _ ↦ by
              have heq : (Finset.univ.filter fun u : V ↦ G.Adj z u) = G.neighborFinset z := by
                ext u; simp [SimpleGraph.mem_neighborFinset]
              rw [heq, SimpleGraph.card_neighborFinset_eq_degree, hreg z]
            rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul]
  have hF_real : (F.card : ℝ) ≤ ε * (d : ℝ) * (Fintype.card V : ℝ) := by
    calc (F.card : ℝ) ≤ (Z.card * d : ℕ) := Nat.cast_le.mpr hF_card
      _ = (Z.card : ℝ) * (d : ℝ) := by push_cast; ring
      _ ≤ (ε * (Fintype.card V : ℝ)) * (d : ℝ) :=
            mul_le_mul_of_nonneg_right hZ (Nat.cast_nonneg d)
      _ = ε * (d : ℝ) * (Fintype.card V : ℝ) := by ring
  obtain ⟨C₀, hC₀⟩ :=
    exists_connectedComponent_natCard_ge_of_deleteEdges G hreg hε0 hε hspg F hF_real
  let G' := G.deleteEdges (F : Set (Sym2 V))
  have hC₀_gt1 : 1 < Nat.card C₀ := by
    have hlt : (1 : ℝ) < (Nat.card C₀ : ℝ) := lt_of_lt_of_le hgt1 hC₀; exact_mod_cast hlt
  have hnotZ : ∀ v : V, G'.connectedComponentMk v = C₀ → v ∉ Z := by
    intro v hv hvZ
    have hcard_le1 : Nat.card C₀ ≤ 1 := by
      rw [natCard_connectedComponent_eq_card_filter]
      refine Finset.card_le_one.mpr fun u hu w hw ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hw
      have hisol : ∀ x : V, G'.Reachable v x → x = v := by
        rintro x ⟨p⟩; cases p with
        | nil => rfl
        | @cons _ b _ hab _ =>
            exfalso; obtain ⟨hadj, hnotF⟩ := SimpleGraph.deleteEdges_adj.mp hab
            exact hnotF (Finset.mem_image.mpr ⟨(v, b), by simp [incPairs, hvZ, hadj], rfl⟩)
      rw [hisol u (SimpleGraph.ConnectedComponent.eq.mp (hv.trans hu.symm)),
        hisol w (SimpleGraph.ConnectedComponent.eq.mp (hv.trans hw.symm))]
    omega
  have hne_C₀ : ∃ v₀ : V, G'.connectedComponentMk v₀ = C₀ := by
    rw [natCard_connectedComponent_eq_card_filter] at hC₀_gt1
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (lt_trans zero_lt_one hC₀_gt1)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₀; exact ⟨v₀, hv₀⟩
  obtain ⟨v₀, hv₀⟩ := hne_C₀
  let U : Set V := {v : V | v ∉ Z}
  let C : (G.induce U).ConnectedComponent :=
    (G.induce U).connectedComponentMk ⟨v₀, hnotZ v₀ hv₀⟩
  refine ⟨C, le_trans hC₀ (Nat.cast_le.mpr ?_)⟩
  rw [natCard_connectedComponent_eq_card_filter, natCard_connectedComponent_eq_card_filter]
  let fMap : V → U := fun v ↦ if hv : v ∈ U then ⟨v, hv⟩ else ⟨v₀, hnotZ v₀ hv₀⟩
  have hfMap_of_mem : ∀ v : V, ∀ hv : v ∈ U, fMap v = ⟨v, hv⟩ := fun _ hv ↦ dite_eq_left hv
  refine Finset.card_le_card_of_injOn fMap ?_ ?_
  · intro v hv
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    have hvU : v ∈ U := hnotZ v hv; rw [hfMap_of_mem v hvU]
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp (hv₀.trans hv.symm)
    have hwalk_ind : ∀ {a c : V}, G'.Walk a c →
        ∀ ha : G'.connectedComponentMk a = C₀, ∀ hc : c ∈ U,
          (G.induce U).Reachable ⟨a, hnotZ a ha⟩ ⟨c, hc⟩ := by
      intro a c p
      induction p with
      | nil => intro _ _; exact SimpleGraph.Reachable.refl _
      | @cons a b c hab _ ih =>
          intro haC₀ hcU
          have hbC₀ : G'.connectedComponentMk b = C₀ :=
            (SimpleGraph.ConnectedComponent.eq.mpr hab.symm.reachable).trans haC₀
          obtain ⟨hadj, _⟩ := SimpleGraph.deleteEdges_adj.mp hab
          have hadjU : (G.induce U).Adj ⟨a, hnotZ a haC₀⟩ ⟨b, hnotZ b hbC₀⟩ := hadj
          exact hadjU.reachable.trans (ih hbC₀ hcU)
    exact SimpleGraph.ConnectedComponent.eq.mpr (hwalk_ind p hv₀ hvU).symm
  · intro v₁ hv₁ v₂ hv₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    rw [hfMap_of_mem v₁ (hnotZ v₁ hv₁), hfMap_of_mem v₂ (hnotZ v₂ hv₂)] at heq
    exact congrArg Subtype.val heq

end SpectralConnectivity

end Papers.arxiv_1303_4458
