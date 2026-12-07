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

public import Papers.arxiv_1309_6266.WalkMoments

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Sharp Arc-Count Energy Bound and Equality Characterization

This module formalizes the second half of Section 5 (Theorem 5.6 and Remark 5.7) of S. Pirzada and
Mushtaq A. Bhat, *Energy of signed digraphs* (`arXiv:1309.6266v1`), under standard Lean axioms.

## Main declarations

- **Sharp arc-count upper bound and equality characterization**:
  `SignedDigraph.energy_le_arcCount`, `SignedDigraph.energy_eq_arcCount_iff`,
  `SignedDigraph.IsLoopless.even_arcCount_of_energy_eq_arcCount`.
- **Heterogeneous matching counterexamples**:
  `cexMixedMatchingSg`, `cexMixedMatching`, `cexMixedMatching_energy`,
  `cexMixedMatching_isHeterogeneous`, `not_nonempty_iso_cexMixedMatching_posMatching`,
  `not_nonempty_iso_cexMixedMatching_negMatching`, `cexMixedMatchingSg_energy`.
- **Undirected edge-count bound and equality characterization**:
  `SignedSimpleGraph.energy_le_two_mul_edges`, `SignedSimpleGraph.energy_eq_two_mul_edges_iff`.

## Source correspondence

- Section 5 (`arXiv:1309.6266v1`, lines 399–404):
  - Theorem 5.6: `SignedDigraph.energy_le_arcCount` and `SignedDigraph.energy_eq_arcCount_iff`.
  - Remark 5.7: `SignedSimpleGraph.energy_le_two_mul_edges` and
    `SignedSimpleGraph.energy_eq_two_mul_edges_iff`.

## Formalization Notes

- Theorem 5.6 and Remark 5.7 state that `E(S) = a` (respectively `E(Σ) = 2q`) holds if and only
  if all `K_2` components share the same sign (`(a/2 \overleftrightarrow{K_2}, +)` or
  `(a/2 \overleftrightarrow{K_2}, -)` plus isolated vertices). In fact, any vertex-disjoint union
  of positive and negative symmetric `K_2` components plus isolated vertices attains equality:
  `cexMixedMatching` (and `cexMixedMatchingSg`) on `Fin 4` has one positive and one negative
  `K_2` component, `4` arcs (`2` undirected edges), and energy `4`, while being heterogeneous and
  isomorphic to neither `posMatching 2` nor `negMatching 2`. The exact equality characterizations
  are proved in `SignedDigraph.energy_eq_arcCount_iff` and
  `SignedSimpleGraph.energy_eq_two_mul_edges_iff`.
-/

public section

open scoped Polynomial Matrix

namespace Papers.arxiv_1309_6266

private theorem star_mul_self_re_aux (w : ℂ) : (star w * w).re = w.re ^ 2 + w.im ^ 2 := by
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, sq]; ring

/-! ### 3. Theorem 5.6, Heterogeneous Matching Counterexample, and Remark 5.7 -/

namespace SignedDigraph

section ArcCountBound

variable {V : Type*}

/-- Core unitary-trace bound and equality rigidity for `S.adjMatrix ℂ`:
`E(S) ≤ a`, and if `E(S) = a` then every vertex of `S` has out-degree at most `1`. -/
private theorem energy_le_arcCount_and_outDegree_le_one [Fintype V] [DecidableEq V]
    (S : SignedDigraph V) :
    S.energy ≤ (S.arcCount : ℝ) ∧
      (S.energy = (S.arcCount : ℝ) →
        ∀ u v₁ v₂ : V, S.digraph.Adj u v₁ → S.digraph.Adj u v₂ → v₁ = v₂) := by
  have hmain : ∀ {m : ℕ} (em : V ≃ Fin m),
      S.energy ≤ (S.arcCount : ℝ) ∧
        (S.energy = (S.arcCount : ℝ) →
          ∀ u v₁ v₂ : V, S.digraph.Adj u v₁ → S.digraph.Adj u v₂ → v₁ = v₂) := by
    intro m em
    obtain ⟨U, T, hU, _hT, hEq, heig⟩ := S.exists_schur_adjMatrix_equiv em
    let A' : Matrix (Fin m) (Fin m) ℂ := Matrix.reindex em em (S.adjMatrix ℂ)
    let d : Fin m → ℂ := fun i ↦ if 0 ≤ (T i i).re then 1 else -1
    let D : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal d
    have hd_unit : D * star D = 1 := by
      ext i j
      rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, d]
        split_ifs <;> simp
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    have hD : D ∈ Matrix.unitaryGroup (Fin m) ℂ := Matrix.mem_unitaryGroup_iff.mpr hd_unit
    have hU1 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
    have hU2 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    let W : Matrix (Fin m) (Fin m) ℂ := U * D * star U
    have hW : W ∈ Matrix.unitaryGroup (Fin m) ℂ := Matrix.mem_unitaryGroup_iff.mpr <| by
      dsimp only [W]; rw [star_mul, star_mul, star_star]
      calc U * D * star U * (U * (star D * star U))
        _ = U * D * (star U * U) * star D * star U := by simp only [Matrix.mul_assoc]
        _ = U * (D * star D) * star U := by rw [hU2]; simp only [Matrix.mul_assoc, Matrix.mul_one]
        _ = 1 := by rw [hd_unit, Matrix.mul_one, hU1]
    have hW2 : star W * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
    have htr_eq : ((W * A').trace).re = S.energy := by
      have hWA : W * A' = U * (D * T) * star U := by
        change (U * D * star U) * Matrix.reindex em em (S.adjMatrix ℂ) = _
        rw [hEq]
        calc (U * D * star U) * (U * T * star U)
          _ = U * D * (star U * U) * T * star U := by simp only [Matrix.mul_assoc]
          _ = U * (D * T) * star U := by rw [hU2]; simp only [Matrix.mul_assoc, Matrix.mul_one]
      have htrDT : (W * A').trace = (D * T).trace := by
        rw [hWA, Matrix.trace_mul_comm (U * (D * T)) (star U), ← Matrix.mul_assoc, hU2,
          Matrix.one_mul]
      rw [htrDT, Matrix.trace, Complex.re_sum, energy_eq_sum_abs_re, heig, Multiset.map_map]
      change ∑ i : Fin m, ((D * T) i i).re = ∑ i : Fin m, |(T i i).re|
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [D, Matrix.diagonal_mul, d]
      split_ifs with hnn
      · simp [abs_of_nonneg hnn]
      · push Not at hnn; simp [abs_of_neg hnn]
    have hcol_norm : ∀ k : Fin m, ∑ l : Fin m, ((W l k).re ^ 2 + (W l k).im ^ 2) = 1 := fun k ↦ by
      have hkk := congrArg Complex.re (congrFun (congrFun hW2 k) k)
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, Complex.one_re,
        Complex.re_sum] at hkk
      exact (Finset.sum_congr rfl fun l _ ↦ (star_mul_self_re_aux (W l k)).symm).trans hkk
    have hentry_re_sq : ∀ j k : Fin m, (W j k).re ^ 2 ≤ 1 := fun j k ↦ by
      have hle := Finset.single_le_sum (f := fun l : Fin m ↦ (W l k).re ^ 2 + (W l k).im ^ 2)
        (fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ j)
      linarith [hcol_norm k, sq_nonneg (W j k).im]
    let f : V × V → ℝ := fun p ↦ (W (em p.2) (em p.1) * A' (em p.1) (em p.2)).re
    let g : V × V → ℝ := fun p ↦ if (S.arcSign p.1 p.2).isSome then 1 else 0
    have htr_sum : ((W * A').trace).re = ∑ p : V × V, f p := by
      rw [Matrix.trace]; simp only [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      symm; rw [Fintype.sum_prod_type, Finset.sum_comm]
      rw [← em.sum_comp (fun j : Fin m ↦ ∑ k : Fin m, (W j k * A' k j).re)]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← em.sum_comp (fun k : Fin m ↦ (W (em v) k * A' k (em v)).re)]
    have hf_le : ∀ p : V × V, f p ≤ g p := by
      rintro ⟨u, v⟩
      have hAuv : A' (em u) (em v) = (S.sign u v : ℂ) := by simp [A', adjMatrix_apply]
      by_cases h : (S.arcSign u v).isSome
      · have hadj : S.digraph.Adj u v := (S.digraph_adj u v).mpr h
        have hsq := hentry_re_sq (em v) (em u)
        rcases sign_eq_one_or_neg_one hadj with hs | hs
        · have hf1 : f (u, v) = (W (em v) (em u)).re := by dsimp [f]; rw [hAuv, hs]; simp
          have hg1 : g (u, v) = 1 := by simp [g, h]
          rw [hf1, hg1]; nlinarith [sq_nonneg ((W (em v) (em u)).re - 1)]
        · have hf1 : f (u, v) = -(W (em v) (em u)).re := by dsimp [f]; rw [hAuv, hs]; simp
          have hg1 : g (u, v) = 1 := by simp [g, h]
          rw [hf1, hg1]; nlinarith [sq_nonneg ((W (em v) (em u)).re + 1)]
      · have hz : S.sign u v = 0 := sign_eq_zero_iff.mpr (by rwa [digraph_adj])
        have hf0 : f (u, v) = 0 := by dsimp [f]; rw [hAuv, hz]; simp
        have hg0 : g (u, v) = 0 := by simp [g, h]
        rw [hf0, hg0]
    have hsum_g : ∑ p : V × V, g p = (S.arcCount : ℝ) := by
      rw [arcCount_eq_card_filter]; simp [g, Finset.sum_boole]
    have hle_sum : ∑ p : V × V, f p ≤ ∑ p : V × V, g p := Finset.sum_le_sum fun p _ ↦ hf_le p
    refine ⟨by linarith, fun hE u v₁ v₂ hadj₁ hadj₂ ↦ ?_⟩
    have hsum_eq : ∑ p : V × V, f p = ∑ p : V × V, g p := by linarith
    have hall_eq := (Finset.sum_eq_sum_iff_of_le (fun p _ ↦ hf_le p)).mp hsum_eq
    have hw_sq_one : ∀ v : V, S.digraph.Adj u v → (W (em v) (em u)).re ^ 2 = 1 := fun v hadj ↦ by
      have his : (S.arcSign u v).isSome = true := (S.digraph_adj u v).mp hadj
      have hfg := hall_eq (u, v) (Finset.mem_univ _)
      have hg1 : g (u, v) = 1 := by simp [g, his]
      have hAuv : A' (em u) (em v) = (S.sign u v : ℂ) := by simp [A', adjMatrix_apply]
      rcases sign_eq_one_or_neg_one hadj with hs | hs
      · have hf1 : f (u, v) = (W (em v) (em u)).re := by dsimp [f]; rw [hAuv, hs]; simp
        rw [hf1, hg1] at hfg; rw [hfg]; norm_num
      · have hf1 : f (u, v) = -(W (em v) (em u)).re := by dsimp [f]; rw [hAuv, hs]; simp
        rw [hf1, hg1] at hfg; have hre : (W (em v) (em u)).re = -1 := by linarith
        rw [hre]; norm_num
    by_contra hne
    have hne_em : em v₁ ≠ em v₂ := fun h ↦ hne (em.injective h)
    have hpair_le : ∑ l ∈ ({em v₁, em v₂} : Finset (Fin m)),
          ((W l (em u)).re ^ 2 + (W l (em u)).im ^ 2) ≤
        ∑ l : Fin m, ((W l (em u)).re ^ 2 + (W l (em u)).im ^ 2) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [Finset.sum_pair hne_em, hw_sq_one v₁ hadj₁, hw_sq_one v₂ hadj₂, hcol_norm (em u)]
      at hpair_le
    linarith [sq_nonneg (W (em v₁) (em u)).im, sq_nonneg (W (em v₂) (em u)).im]
  exact hmain (Fintype.equivFin V)

/-- Sharp upper bound on the energy of any finite sidigraph in terms of its arc count:
`E(S) ≤ a`. -/
theorem energy_le_arcCount [Fintype V] [DecidableEq V] (S : SignedDigraph V) :
    S.energy ≤ (S.arcCount : ℝ) :=
  (S.energy_le_arcCount_and_outDegree_le_one).1

private theorem energy_induce_of_out_zero [Fintype V] [DecidableEq V] (S : SignedDigraph V)
    (T : Set V) [DecidablePred (· ∈ T)]
    (hzero : ∀ u : V, u ∉ T → ∀ v : V, ¬ S.digraph.Adj u v) :
    S.energy = (S.induce T).energy := by
  let eSum : (↥T ⊕ ↥Tᶜ) ≃ V := Equiv.sumCompl (· ∈ T)
  let M₁₁ : Matrix ↥T ↥T ℝ := (S.induce T).adjMatrix ℝ
  let M₁₂ : Matrix ↥T ↥Tᶜ ℝ := Matrix.of fun u v ↦ S.adjMatrix ℝ u.1 v.1
  have hre : Matrix.reindex eSum.symm eSum.symm (S.adjMatrix ℝ) =
      Matrix.fromBlocks M₁₁ M₁₂ 0 0 := by
    ext x y
    rcases x with u | u <;> rcases y with v | v
    · rfl
    · rfl
    · change S.adjMatrix ℝ u.1 v.1 = 0
      rw [adjMatrix_apply, sign_eq_zero_iff.mpr (hzero u.1 u.2 v.1)]; simp
    · change S.adjMatrix ℝ u.1 v.1 = 0
      rw [adjMatrix_apply, sign_eq_zero_iff.mpr (hzero u.1 u.2 v.1)]; simp
  have hcp : S.charpoly = (S.induce T).charpoly * Polynomial.X ^ Fintype.card ↥Tᶜ := by
    rw [charpoly_def, ← Matrix.charpoly_reindex eSum.symm (S.adjMatrix ℝ), hre,
      Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_zero, ← charpoly_def]
  have hne1 : (S.induce T).charpoly.map (algebraMap ℝ ℂ) ≠ 0 :=
    ((Matrix.charpoly_monic _).map (algebraMap ℝ ℂ)).ne_zero
  have hne2 : (Polynomial.X ^ Fintype.card ↥Tᶜ : ℂ[X]) ≠ 0 :=
    pow_ne_zero _ Polynomial.X_ne_zero
  rw [energy_def, matrixEnergy_def, ← charpoly_def, hcp, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, polyRealPartEnergy_mul hne1 hne2,
    polyRealPartEnergy_X_pow, add_zero, (S.induce T).energy_def, matrixEnergy_def,
    ← (S.induce T).charpoly_def]

private theorem isSymmetric_of_energy_eq_arcCount_eq_card {W : Type*} [Fintype W] [DecidableEq W]
    (S' : SignedDigraph W) (hcard : Fintype.card W = S'.arcCount)
    (hE : S'.energy = (S'.arcCount : ℝ)) : S'.IsSymmetric := by
  let a := S'.arcCount
  by_cases ha0 : a = 0
  · intro x y
    have hemp : (Finset.univ.filter fun p : W × W ↦ (S'.arcSign p.1 p.2).isSome) = ∅ :=
      Finset.card_eq_zero.mp (S'.arcCount_eq_card_filter.symm.trans ha0)
    have hnone : ∀ u v : W, S'.arcSign u v = none := fun u v ↦ by
      by_contra hns
      have hm : (u, v) ∈ (Finset.univ.filter fun p : W × W ↦ (S'.arcSign p.1 p.2).isSome) := by
        simp [Option.isSome_iff_ne_none.mpr hns]
      rw [hemp] at hm; exact Finset.notMem_empty _ hm
    rw [hnone x y, hnone y x]
  · have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha0)
    have hmc := S'.energy_le_mcclelland
    rw [hE, hcard] at hmc
    have hrad_nn : 0 ≤ (1 / 2 : ℝ) * (a : ℝ) *
        ((a : ℝ) + (S'.posClosedWalkCount 2 : ℝ) - (S'.negClosedWalkCount 2 : ℝ)) :=
      mul_nonneg (by positivity) S'.arcCount_add_closedWalkDiff_nonneg
    have hsq_mc : (a : ℝ) ^ 2 ≤ (1 / 2 : ℝ) * (a : ℝ) *
        ((a : ℝ) + (S'.posClosedWalkCount 2 : ℝ) - (S'.negClosedWalkCount 2 : ℝ)) := by
      have hsq := mul_self_le_mul_self (by positivity) hmc
      rwa [← sq, ← sq, Real.sq_sqrt hrad_nn] at hsq
    have hdiff_ge : (a : ℝ) ≤
        (S'.posClosedWalkCount 2 : ℝ) - (S'.negClosedWalkCount 2 : ℝ) := by nlinarith
    have hsum_le : S'.posClosedWalkCount 2 + S'.negClosedWalkCount 2 ≤ a :=
      S'.closedWalkCount_two_add_le_arcCount
    have hc_pos : S'.posClosedWalkCount 2 = a := by
      have hnat : a + S'.negClosedWalkCount 2 ≤ S'.posClosedWalkCount 2 := by
        exact_mod_cast (by linarith : (a : ℝ) + (S'.negClosedWalkCount 2 : ℝ) ≤
          (S'.posClosedWalkCount 2 : ℝ))
      omega
    let P := Finset.univ.filter fun p : W × W ↦ S'.sign p.1 p.2 * S'.sign p.2 p.1 = 1
    let E := Finset.univ.filter fun p : W × W ↦ (S'.arcSign p.1 p.2).isSome
    have hsub : P ⊆ E := fun p hp ↦ by
      simp only [P, E, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact (S'.digraph_adj p.1 p.2).mp
        (sign_ne_zero_iff.mp fun h0 ↦ by rw [h0, zero_mul] at hp; omega)
    have hPE : P = E := Finset.eq_of_subset_of_card_le hsub
      (by rw [← S'.arcCount_eq_card_filter, ← S'.posClosedWalkCount_two_eq_card_filter, hc_pos])
    have hsym_adj : ∀ x y : W, S'.digraph.Adj x y → S'.arcSign x y = S'.arcSign y x := by
      intro x y hadj
      have hm : (x, y) ∈ P := by
        rw [hPE]; simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (S'.digraph_adj x y).mp hadj
      have hm' : S'.sign x y * S'.sign y x = 1 := (Finset.mem_filter.mp hm).2
      rw [sign_def, sign_def] at hm'
      rcases h1 : S'.arcSign x y with _ | (_ | _) <;>
        rcases h2 : S'.arcSign y x with _ | (_ | _) <;> simp_all
    intro x y
    by_cases hxy : S'.digraph.Adj x y
    · exact hsym_adj x y hxy
    · by_cases hyx : S'.digraph.Adj y x
      · exact (hsym_adj y x hyx).symm
      · rw [digraph_adj, Bool.not_eq_true, Option.isSome_eq_false_iff,
          Option.isNone_iff_eq_none] at hxy hyx
        rw [hxy, hyx]

private theorem energy_eq_card_of_adjMatrix_sq_eq_one [Fintype V] [DecidableEq V]
    (S : SignedDigraph V) (hsq : (S.adjMatrix ℝ) ^ 2 = 1) :
    S.energy = (Fintype.card V : ℝ) := by
  have hsqC : (S.adjMatrix ℂ) ^ 2 = 1 := by
    have hmap : S.adjMatrix ℂ = (algebraMap ℝ ℂ).mapMatrix (S.adjMatrix ℝ) := by
      ext u v; change S.adjMatrix ℂ u v = (algebraMap ℝ ℂ) (S.adjMatrix ℝ u v)
      simp [adjMatrix_apply]
    rw [hmap, ← map_pow, hsq, map_one]
  have hroots : ∀ z ∈ S.eigenvalues, |z.re| = 1 := by
    intro z hz
    rw [eigenvalues_def, charpoly_def, ← Matrix.charpoly_map (S.adjMatrix ℝ) (algebraMap ℝ ℂ),
      S.adjMatrix_map (algebraMap ℝ ℂ)] at hz
    have hdet : (Matrix.scalar V z - S.adjMatrix ℂ).det = 0 := by
      rw [← Matrix.eval_charpoly (S.adjMatrix ℂ) z, (Polynomial.isRoot_of_mem_roots hz).eq_zero]
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hv_eig : S.adjMatrix ℂ *ᵥ v = z • v := by
      refine (sub_eq_zero.mp ?_).symm
      ext i
      simpa [Matrix.sub_mulVec, Matrix.scalar_apply, Matrix.diagonal_mulVec_single,
        Pi.sub_apply, smul_eq_mul] using congrFun hv_ker i
    have hv_sq : v = (z ^ 2) • v := by
      calc v = (1 : Matrix V V ℂ) *ᵥ v := (Matrix.one_mulVec v).symm
        _ = ((S.adjMatrix ℂ) ^ 2) *ᵥ v := by rw [hsqC]
        _ = S.adjMatrix ℂ *ᵥ (S.adjMatrix ℂ *ᵥ v) := by rw [sq, Matrix.mulVec_mulVec]
        _ = z • (z • v) := by rw [hv_eig, Matrix.mulVec_smul, hv_eig]
        _ = (z ^ 2) • v := by rw [smul_smul, ← sq]
    obtain ⟨i, hvi⟩ : ∃ i : V, v i ≠ 0 := by
      by_contra hall; push Not at hall; exact hv_ne (funext hall)
    have hi_eq : (z ^ 2 - 1) * v i = 0 := by
      have hi := congrFun hv_sq i
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      linear_combination -hi
    have hz2 : z ^ 2 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hi_eq).resolve_right hvi)
    rcases sq_eq_one_iff.mp hz2 with rfl | rfl <;> simp
  have hrep : S.eigenvalues.map (fun z : ℂ ↦ |z.re|) =
      Multiset.replicate S.eigenvalues.card (1 : ℝ) := by
    refine Multiset.eq_replicate.mpr ⟨by simp, fun r hr ↦ ?_⟩
    rcases Multiset.mem_map.mp hr with ⟨z, hz, rfl⟩
    exact hroots z hz
  rw [energy_eq_sum_abs_re, hrep, Multiset.sum_replicate, S.card_eigenvalues, nsmul_eq_mul,
    mul_one]

/-- Exact characterization of equality `E(S) = a` in the arc-count upper bound:
`S.energy = S.arcCount` if and only if `S` is symmetric and every vertex has out-degree at most
`1` (so in the loopless setting `S` is a vertex-disjoint union of positive and negative
`\overleftrightarrow{K_2}` components plus isolated vertices). -/
theorem energy_eq_arcCount_iff [Fintype V] [DecidableEq V] {S : SignedDigraph V} :
    S.energy = (S.arcCount : ℝ) ↔
      S.IsSymmetric ∧ ∀ u v₁ v₂ : V, S.digraph.Adj u v₁ → S.digraph.Adj u v₂ → v₁ = v₂ := by
  classical
  let Act : Set V := { u : V | ∃ v : V, S.digraph.Adj u v }
  have henergy_act : S.energy = (S.induce Act).energy :=
    S.energy_induce_of_out_zero Act (fun u hu v hadj ↦ hu ⟨v, hadj⟩)
  have hcard_act :
      (∀ u v₁ v₂ : V, S.digraph.Adj u v₁ → S.digraph.Adj u v₂ → v₁ = v₂) →
      Fintype.card ↥Act = S.arcCount := by
    intro hOut
    rw [arcCount_eq_card_filter, ← Finset.card_univ]
    symm
    refine Finset.card_bij
      (fun (e : V × V) (he : e ∈ Finset.univ.filter fun e : V × V ↦ (S.arcSign e.1 e.2).isSome) ↦
        (⟨e.1, ⟨e.2, (S.digraph_adj e.1 e.2).mpr (Finset.mem_filter.mp he).2⟩⟩ : ↥Act))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro e₁ h1 e₂ h2 heq
      have hu : e₁.1 = e₂.1 := congrArg Subtype.val heq
      exact Prod.ext hu (hOut e₁.1 e₁.2 e₂.2
        ((S.digraph_adj e₁.1 e₁.2).mpr (Finset.mem_filter.mp h1).2)
        (hu ▸ (S.digraph_adj e₂.1 e₂.2).mpr (Finset.mem_filter.mp h2).2))
    · rintro ⟨u, ⟨v, huv⟩⟩ _
      refine ⟨(u, v), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (S.digraph_adj u v).mp huv
  constructor
  · intro hE
    have hOut := (S.energy_le_arcCount_and_outDegree_le_one).2 hE
    refine ⟨?_, hOut⟩
    let E_S := (Finset.univ : Finset (V × V)).filter fun e ↦ (S.arcSign e.1 e.2).isSome
    let E_act := (Finset.univ : Finset (↥Act × ↥Act)).filter
      fun p ↦ ((S.induce Act).arcSign p.1 p.2).isSome
    have hinj_emb : Set.InjOn (fun p : ↥Act × ↥Act ↦ (p.1.1, p.2.1))
        (E_act : Set (↥Act × ↥Act)) :=
      fun _ _ _ _ h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h))
        (Subtype.ext (congrArg Prod.snd h))
    have hmaps_emb : Set.MapsTo (fun p : ↥Act × ↥Act ↦ (p.1.1, p.2.1))
        (E_act : Set (↥Act × ↥Act)) (E_S : Set (V × V)) := fun p hp ↦ by
      have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      rw [induce_arcSign] at hp'
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'.2⟩)
    have harc_le : (S.induce Act).arcCount ≤ S.arcCount := by
      rw [(S.induce Act).arcCount_eq_card_filter, S.arcCount_eq_card_filter]
      exact Finset.card_le_card_of_injOn _ hmaps_emb hinj_emb
    have harc_eq : (S.induce Act).arcCount = S.arcCount := by
      have hle1 : (S.arcCount : ℝ) ≤ ((S.induce Act).arcCount : ℝ) := by
        rw [← hE, henergy_act]; exact (S.induce Act).energy_le_arcCount
      exact le_antisymm harc_le (Nat.cast_le.mp hle1)
    have himg_eq : E_act.image (fun p : ↥Act × ↥Act ↦ (p.1.1, p.2.1)) = E_S := by
      refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun p hp ↦ hmaps_emb hp) ?_
      rw [Finset.card_image_of_injOn hinj_emb, ← (S.induce Act).arcCount_eq_card_filter,
        ← S.arcCount_eq_card_filter, harc_eq]
    have hv_in_Act : ∀ u v : V, S.digraph.Adj u v → v ∈ Act := fun u v hadj ↦ by
      have hmem : (u, v) ∈ E_S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (S.digraph_adj u v).mp hadj⟩
      rw [← himg_eq] at hmem; rcases Finset.mem_image.mp hmem with ⟨p, _, hp⟩
      have hv_eq : p.2.1 = v := congrArg Prod.snd hp; exact hv_eq ▸ p.2.2
    have hSym_act : (S.induce Act).IsSymmetric :=
      isSymmetric_of_energy_eq_arcCount_eq_card (S.induce Act)
        ((hcard_act hOut).trans harc_eq.symm)
        (henergy_act.symm.trans (hE.trans (by exact_mod_cast harc_eq.symm)))
    have hsym_adj : ∀ x y : V, S.digraph.Adj x y → S.arcSign x y = S.arcSign y x :=
      fun x y hadj ↦ hSym_act ⟨x, ⟨y, hadj⟩⟩ ⟨y, hv_in_Act x y hadj⟩
    intro u v
    by_cases huv : S.digraph.Adj u v
    · exact hsym_adj u v huv
    · by_cases hvu : S.digraph.Adj v u
      · exact (hsym_adj v u hvu).symm
      · rw [digraph_adj, Bool.not_eq_true, Option.isSome_eq_false_iff,
          Option.isNone_iff_eq_none] at huv hvu
        rw [huv, hvu]
  · rintro ⟨hSym, hOut⟩
    have hsq : ((S.induce Act).adjMatrix ℝ) ^ 2 = 1 := by
      ext u w; rw [sq, Matrix.mul_apply]
      rcases u.2 with ⟨v, huv⟩
      have hvu : S.digraph.Adj v u.1 := by rw [digraph_adj, hSym v u.1, ← digraph_adj]; exact huv
      let v' : ↥Act := ⟨v, ⟨u.1, hvu⟩⟩
      rw [Finset.sum_eq_single v']
      · by_cases huw : u = w
        · subst huw
          rw [Matrix.one_apply_eq, adjMatrix_apply, adjMatrix_apply, induce_sign, induce_sign]
          have hs : S.sign v u.1 = S.sign u.1 v := by rw [sign_def, sign_def, hSym v u.1]
          rw [hs]; exact_mod_cast sign_sq_of_adj huv
        · have hnadj : ¬ S.digraph.Adj v w.1 := fun hvw ↦
            huw (Subtype.ext (hOut v u.1 w.1 hvu hvw))
          rw [Matrix.one_apply_ne huw, adjMatrix_apply, adjMatrix_apply, induce_sign,
            induce_sign, sign_eq_zero_iff.mpr hnadj, Int.cast_zero, mul_zero]
      · intro x _ hxv
        have hnadj : ¬ S.digraph.Adj u.1 x.1 := fun hux ↦
          hxv (Subtype.ext (hOut u.1 x.1 v hux huv))
        rw [adjMatrix_apply, induce_sign, sign_eq_zero_iff.mpr hnadj, Int.cast_zero, zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ v') hnot
    rw [henergy_act, energy_eq_card_of_adjMatrix_sq_eq_one (S.induce Act) hsq, hcard_act hOut]

/-- In a loopless finite sidigraph attaining `E(S) = a`, the arc count `a` is necessarily even
(each symmetric `K_2` component contributes `2` arcs). -/
theorem IsLoopless.even_arcCount_of_energy_eq_arcCount [Fintype V] [DecidableEq V]
    {S : SignedDigraph V} (hL : S.IsLoopless) (hE : S.energy = (S.arcCount : ℝ)) :
    Even S.arcCount := by
  classical
  have hSym : S.IsSymmetric := (energy_eq_arcCount_iff.mp hE).1
  let G : SimpleGraph V :=
    { Adj := fun u v ↦ S.digraph.Adj u v
      symm := ⟨fun u v huv ↦ by rw [digraph_adj, hSym v u, ← digraph_adj]; exact huv⟩
      loopless := ⟨fun v ↦ isLoopless_iff.mp hL v⟩ }
  have harc : S.arcCount = 2 * G.edgeFinset.card := by
    rw [arcCount_def, ← Digraph.sum_outDegree_eq_arcCount,
      ← SimpleGraph.sum_degrees_eq_twice_card_edges G]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Digraph.outDegree_eq_card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext v; rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]; simp [G]
  exact ⟨G.edgeFinset.card, by omega⟩

end ArcCountBound

end SignedDigraph

/-- Undirected signed matching on `Fin 4` with edge `{0, 1}` positive and edge `{2, 3}` negative,
attaining maximal energy `E(Σ) = 2q = 4` while having edges of both signs. -/
@[expose] def cexMixedMatchingSg : SignedSimpleGraph (Fin 4) where
  graph :=
    { Adj := fun i j ↦
        (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
      symm := ⟨fun _ _ h ↦ by tauto⟩
      loopless := ⟨fun i ↦ by fin_cases i <;> decide⟩ }
  sign e := if e = s(0, 1) then .pos else .neg

theorem cexMixedMatchingSg_adj (i j : Fin 4) :
    cexMixedMatchingSg.graph.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) := by rfl

theorem cexMixedMatchingSg_sign (e : Sym2 (Fin 4)) :
    cexMixedMatchingSg.sign e = if e = s(0, 1) then .pos else .neg := by rfl

instance instDecidableRelCexMixedMatchingSgAdj : DecidableRel cexMixedMatchingSg.graph.Adj :=
  fun i j ↦ inferInstanceAs <| Decidable
    ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2))

/-- Symmetric sidigraph on `Fin 4` with positive `K_2` on `{0, 1}` and negative `K_2` on `{2, 3}`,
attaining `E(S) = a = 4` while being heterogeneous (`¬ IsAllPos ∧ ¬ IsAllNeg`). -/
@[expose] def cexMixedMatching : SignedDigraph (Fin 4) where
  arcSign i j :=
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then some .pos
    else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then some .neg
    else none

theorem cexMixedMatching_def :
    cexMixedMatching = ⟨fun i j ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then some .pos
      else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then some .neg else none⟩ := by rfl

@[simp, grind =] theorem cexMixedMatching_arcSign (i j : Fin 4) :
    cexMixedMatching.arcSign i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then some .pos
      else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then some .neg else none := by rfl

theorem cexMixedMatchingSg_toSymmSignedDigraph :
    cexMixedMatchingSg.toSymmSignedDigraph = cexMixedMatching := by
  refine SignedDigraph.ext (funext fun i ↦ funext fun j ↦ ?_)
  rw [SignedSimpleGraph.toSymmSignedDigraph_arcSign, cexMixedMatching_arcSign]
  have hadj : cexMixedMatchingSg.graph.Adj i j ↔
      ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)) := .rfl
  have hsign : cexMixedMatchingSg.sign s(i, j) = if s(i, j) = s(0, 1) then .pos else .neg := rfl
  simp only [hadj, hsign]
  fin_cases i <;> fin_cases j <;> decide

theorem cexMixedMatching_isLoopless : cexMixedMatching.IsLoopless := by
  rw [SignedDigraph.isLoopless_iff]; intro i
  rw [SignedDigraph.digraph_adj, cexMixedMatching_arcSign]; fin_cases i <;> decide

theorem cexMixedMatching_isSymmetric : cexMixedMatching.IsSymmetric := by
  intro i j; rw [cexMixedMatching_arcSign, cexMixedMatching_arcSign]
  fin_cases i <;> fin_cases j <;> decide

theorem cexMixedMatching_arcCount : cexMixedMatching.arcCount = 4 := by
  rw [SignedDigraph.arcCount_eq_card_filter]; decide

theorem cexMixedMatching_energy : cexMixedMatching.energy = 4 := by
  have hE : cexMixedMatching.energy = (cexMixedMatching.arcCount : ℝ) := by
    refine SignedDigraph.energy_eq_arcCount_iff.mpr
      ⟨cexMixedMatching_isSymmetric, fun u v₁ v₂ h1 h2 ↦ ?_⟩
    rw [SignedDigraph.digraph_adj, cexMixedMatching_arcSign] at h1 h2
    fin_cases u <;> fin_cases v₁ <;> fin_cases v₂ <;> simp_all
  rw [hE, cexMixedMatching_arcCount]; norm_num

theorem cexMixedMatching_not_isAllPos : ¬ cexMixedMatching.IsAllPos := fun h ↦ by
  have h23 := h 2 3; rw [cexMixedMatching_arcSign] at h23; exact h23 (by decide)

theorem cexMixedMatching_not_isAllNeg : ¬ cexMixedMatching.IsAllNeg := fun h ↦ by
  have h01 := h 0 1; rw [cexMixedMatching_arcSign] at h01; exact h01 (by decide)

/-- `cexMixedMatching` is heterogeneous (`¬ IsAllPos ∧ ¬ IsAllNeg`) despite attaining maximal
energy equal to its arc count. -/
theorem cexMixedMatching_isHeterogeneous : cexMixedMatching.IsHeterogeneous := by
  rintro (hp | hn)
  · exact cexMixedMatching_not_isAllPos hp
  · exact cexMixedMatching_not_isAllNeg hn

theorem not_nonempty_iso_cexMixedMatching_posMatching :
    ¬ Nonempty (cexMixedMatching.Iso (posMatching 2)) := by
  rintro ⟨φ⟩; have h := φ.2 2 3
  have h23 : cexMixedMatching.arcSign 2 3 = some .neg := by decide
  rw [h23] at h; exact posMatching_isAllPos 2 (φ.1 2) (φ.1 3) h

theorem not_nonempty_iso_cexMixedMatching_negMatching :
    ¬ Nonempty (cexMixedMatching.Iso (negMatching 2)) := by
  rintro ⟨φ⟩; have h := φ.2 0 1
  have h01 : cexMixedMatching.arcSign 0 1 = some .pos := by decide
  rw [h01] at h; exact negMatching_isAllNeg 2 (φ.1 0) (φ.1 1) h

theorem cexMixedMatchingSg_card_edgeFinset : cexMixedMatchingSg.graph.edgeFinset.card = 2 := by
  have h := cexMixedMatchingSg.toSymmSignedDigraph_arcCount
  rw [cexMixedMatchingSg_toSymmSignedDigraph, cexMixedMatching_arcCount] at h; omega

theorem cexMixedMatchingSg_energy :
    cexMixedMatchingSg.energy = 2 * (cexMixedMatchingSg.graph.edgeFinset.card : ℝ) := by
  have he : cexMixedMatchingSg.energy = cexMixedMatchingSg.toSymmSignedDigraph.energy := rfl
  rw [he, cexMixedMatchingSg_toSymmSignedDigraph, cexMixedMatching_energy,
    cexMixedMatchingSg_card_edgeFinset]; norm_num

namespace SignedSimpleGraph

section UndirectedArcBound

variable {V : Type*}

/-- Upper bound on the energy of an undirected signed simple graph in terms of its edge count `q`:
`E(Sg) ≤ 2 q`. -/
theorem energy_le_two_mul_edges [Fintype V] [DecidableEq V] (Sg : SignedSimpleGraph V)
    [DecidableRel Sg.graph.Adj] :
    Sg.energy ≤ 2 * (Sg.graph.edgeFinset.card : ℝ) := by
  have he : Sg.energy = Sg.toSymmSignedDigraph.energy := rfl
  have hle := Sg.toSymmSignedDigraph.energy_le_arcCount
  have harc : (Sg.toSymmSignedDigraph.arcCount : ℝ) = 2 * (Sg.graph.edgeFinset.card : ℝ) := by
    exact_mod_cast Sg.toSymmSignedDigraph_arcCount
  linarith

/-- Exact characterization of equality `E(Sg) = 2 q` for an undirected signed simple graph:
equality holds if and only if every vertex has degree at most `1` (that is, `Sg` is a disjoint
union of positive and negative `K_2` edges plus isolated vertices). -/
theorem energy_eq_two_mul_edges_iff [Fintype V] [DecidableEq V] {Sg : SignedSimpleGraph V}
    [DecidableRel Sg.graph.Adj] :
    Sg.energy = 2 * (Sg.graph.edgeFinset.card : ℝ) ↔ ∀ u : V, Sg.graph.degree u ≤ 1 := by
  have he : Sg.energy = Sg.toSymmSignedDigraph.energy := rfl
  have harc : (Sg.toSymmSignedDigraph.arcCount : ℝ) = 2 * (Sg.graph.edgeFinset.card : ℝ) := by
    exact_mod_cast Sg.toSymmSignedDigraph_arcCount
  rw [he, ← harc, SignedDigraph.energy_eq_arcCount_iff]
  simp only [Sg.isSymmetric_toSymmSignedDigraph, true_and, toSymmSignedDigraph_digraph_adj]
  constructor
  · intro h u
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_le_one]
    intro v₁ hv₁ v₂ hv₂
    exact h u v₁ v₂ (SimpleGraph.mem_neighborFinset _ _ _ |>.mp hv₁)
      (SimpleGraph.mem_neighborFinset _ _ _ |>.mp hv₂)
  · intro h u v₁ v₂ hv₁ hv₂
    have hdeg := h u
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_le_one] at hdeg
    exact hdeg v₁ (SimpleGraph.mem_neighborFinset _ _ _ |>.mpr hv₁)
      v₂ (SimpleGraph.mem_neighborFinset _ _ _ |>.mpr hv₂)

end UndirectedArcBound

end SignedSimpleGraph

end Papers.arxiv_1309_6266
