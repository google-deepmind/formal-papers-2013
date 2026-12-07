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

public import Papers.arxiv_1309_6266.ZeroEnergyExamples

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Strong Component Additivity, Nilpotent Adjacency Matrices, and Zero-Energy Criteria

This module completes the formalization of Section 2 of S. Pirzada and Mushtaq A. Bhat,
*Energy of signed digraphs* (`arXiv:1309.6266v1`), under standard Lean axioms.

## Main declarations

- **General Example 2.6**: `SignedDigraph.charpoly_of_uniqueDirectedCycle`, showing that any
  finite sidigraph with a unique directed cycle `C` of length `l` has characteristic polynomial
  `x^{n - l}(x^l - c(C))` (the corresponding energy formula for `unicyclicTailCycle` is proved
  in `ZeroEnergyExamples.lean`).
- **Theorem 2.7 (Strong component additivity)**: `SignedDigraph.cyclicCore`,
  `SignedDigraph.cyclicCore_arcSign_eq_iff`,
  `SignedDigraph.cyclicCore_isIso_directSumFamily`,
  `SignedDigraph.charpoly_eq_prod_scc`,
  `SignedDigraph.charpoly_eq_charpoly_cyclicCore`,
  `SignedDigraph.energy_eq_sum_scc`, `SignedDigraph.directSum_charpoly`,
  `SignedDigraph.directSum_energy`.
- **Remark 2.8, Lemma 2.9, and Theorem 2.10**: `LinearSubdigraphType`,
  `SignedDigraph.linearSubdigraphType`, `SignedDigraph.skewCharpolyCoeff_eq_type_diff`,
  `SignedDigraph.isNilpotent_iff_isAcyclic_or_typeAB_eq_CD`,
  `SignedDigraph.energy_eq_zero_of_acyclic_or_skew_or_typeEq`,
  `SignedDigraph.energy_eq_zero_iff_forall_roots_re_eq_zero`.
- **Lean counterexamples for Section 2 discrepancies**: `typeAD_eq_BC_not_nilpotent`,
  `cexTypeADNotNilpotent_typeAD_eq_BC`, `nilpotent_not_typeAD_eq_BC`, and
  `zeroEnergy_not_acyclic_skew_or_typeEq`.

## Source correspondence

- Example 2.6, Theorem 2.7, Remark 2.8, Lemma 2.9, Theorem 2.10 of `arXiv:1309.6266v1`.

## Formalization Notes

- Remark 2.8, Lemma 2.9, and Theorem 2.10(III) group linear subdigraphs by `(a, d)` versus
  `(b, c)` instead of `(a, b)` versus `(c, d)`. Here `skewCharpolyCoeff_eq_type_diff` proves
  `c_i = #(a ∪ b) - #(c ∪ d)`, `isNilpotent_iff_isAcyclic_or_typeAB_eq_CD` proves the
  corrected criterion, and `typeAD_eq_BC_not_nilpotent` / `cexTypeADNotNilpotent_typeAD_eq_BC` /
  `nilpotent_not_typeAD_eq_BC` exhibit concrete `4`-vertex counterexamples to the unamended
  `(a, d) = (b, c)` pairing.
- `zeroEnergy_not_acyclic_skew_or_typeEq` exhibits a `3`-vertex sidigraph with `E(S) = 0` that
  is neither acyclic, skew-symmetric, nor satisfies the type-equality condition, showing that
  Theorem 2.10(I)–(III) are sufficient but not necessary for `E(S) = 0`.
-/

public section

open scoped Polynomial Matrix

namespace Papers.arxiv_1309_6266

/-! ### 1. Strong Component Additivity (Theorem 2.7) and Unique-Cycle Formula (Example 2.6) -/

section StrongComponentAdditivity

namespace SignedDigraph

/-- Deleting all arcs of `S` that connect distinct strongly connected components (equivalently,
all arcs that do not lie on any directed cycle of `S`). -/
noncomputable def cyclicCore {V : Type*} (S : SignedDigraph V) : SignedDigraph V where
  arcSign u v := by
    classical
    exact if S.digraph.toSCC u = S.digraph.toSCC v then S.arcSign u v else none

theorem cyclicCore_arcSign_eq_iff {V : Type*} (S : SignedDigraph V) (u v : V) :
    S.cyclicCore.arcSign u v =
      @ite _ (Relation.ReflTransGen S.digraph.Adj v u) (Classical.propDecidable _)
        (S.arcSign u v) none := by
  classical
  dsimp [cyclicCore]
  by_cases huv : S.digraph.Adj u v
  · have hle : S.digraph.toSCC u ≤ S.digraph.toSCC v := S.digraph.toSCC_le_of_adj huv
    have heq : S.digraph.toSCC u = S.digraph.toSCC v ↔ Relation.ReflTransGen S.digraph.Adj v u := by
      rw [Digraph.toSCC_eq_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨Digraph.toSCC_le_iff.mp hle, h⟩⟩
    by_cases hvu : Relation.ReflTransGen S.digraph.Adj v u
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (heq.mpr hvu) h)]
      exact (ite_eq_left_iff.mpr (fun h ↦ absurd hvu h)).symm
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (heq.mp h) hvu)]
      exact (ite_eq_right_iff.mpr (fun h ↦ absurd h hvu)).symm
  · have hnone : S.arcSign u v = none := by
      by_contra hne
      rcases Option.ne_none_iff_exists'.mp hne with ⟨s, hs⟩
      exact huv (by rw [digraph_adj, hs]; rfl)
    split_ifs <;> simp [hnone]

/-- The cyclic core of `S` is isomorphic to the direct sum of the strongly connected
components of `S`. -/
theorem cyclicCore_isIso_directSumFamily {V : Type*} (S : SignedDigraph V)
    [DecidableEq S.digraph.SCC] :
    Nonempty ((directSumFamily fun C : S.digraph.SCC ↦ S.induce C.carrier).Iso
      S.cyclicCore) := by
  classical
  let e : (Σ C : S.digraph.SCC, {v : V // v ∈ C.carrier}) ≃ V :=
    { toFun := fun p ↦ p.2.1
      invFun := fun v ↦ ⟨S.digraph.toSCC v, ⟨v, rfl⟩⟩
      left_inv := fun ⟨C, ⟨v, hv⟩⟩ ↦ by
        have h : S.digraph.toSCC v = C := hv
        subst h; rfl
      right_inv := fun v ↦ rfl }
  refine ⟨⟨e, fun ⟨C₁, ⟨u, hu⟩⟩ ⟨C₂, ⟨v, hv⟩⟩ ↦ ?_⟩⟩
  have hu' : S.digraph.toSCC u = C₁ := hu
  have hv' : S.digraph.toSCC v = C₂ := hv
  dsimp [cyclicCore, directSumFamily, e]
  by_cases hC : C₁ = C₂
  · subst hC
    have hscc : S.digraph.toSCC u = S.digraph.toSCC v := hu'.trans hv'.symm
    simp only [hscc, ↓reduceIte, ↓reduceDIte, SignedDigraph.induce_arcSign]
  · have hne : S.digraph.toSCC u ≠ S.digraph.toSCC v := fun h ↦ hC (hu'.symm.trans (h.trans hv'))
    simp only [hC, hne, ↓reduceIte, ↓reduceDIte]

section Finite

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem charpoly_eq_of_monic_of_skewCharpolyCoeff' (S : SignedDigraph V) {P : ℝ[X]}
    (hmon : P.Monic) (hdegP : P.natDegree = Fintype.card V)
    (hcoeff : ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card V →
      (S.adjMatrix ℝ).skewCharpolyCoeff k = P.coeff (Fintype.card V - k)) :
    S.charpoly = P := by
  have hdegS : S.charpoly.natDegree = Fintype.card V := by
    rw [charpoly_def, Matrix.charpoly_natDegree_eq_dim]
  have hmonS : S.charpoly.Monic := by rw [charpoly_def]; exact Matrix.charpoly_monic _
  ext m
  by_cases hgt : Fintype.card V < m
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdegS ▸ hgt),
      Polynomial.coeff_eq_zero_of_natDegree_lt (hdegP ▸ hgt)]
  · by_cases heq : m = Fintype.card V
    · subst heq
      have h1 : S.charpoly.coeff (Fintype.card V) = 1 := hdegS ▸ hmonS.coeff_natDegree
      have h2 : P.coeff (Fintype.card V) = 1 := hdegP ▸ hmon.coeff_natDegree
      rw [h1, h2]
    · have hlt : m < Fintype.card V := lt_of_le_of_ne (Nat.le_of_not_lt hgt) heq
      let k := Fintype.card V - m
      have hk1 : 1 ≤ k := by omega
      have hkn : k ≤ Fintype.card V := Nat.sub_le _ _
      have hm : m = Fintype.card V - k := by omega
      rw [hm, charpoly_def, ← Matrix.skewCharpolyCoeff_of_le (S.adjMatrix ℝ) hkn,
        hcoeff k hk1 hkn]

private theorem det_charmatrix_toSquareBlock' {α : Type*} [DecidableEq α]
    (M : Matrix V V ℝ) (b : V → α) (a : α) :
    ((Matrix.charmatrix M).toSquareBlock b a).det = (M.toSquareBlock b a).charpoly := by
  classical
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    change (Matrix.charmatrix M) i.1 i.1 = (M.toSquareBlock b a).charmatrix i i
    simp [Matrix.charmatrix_apply_eq]
    rfl
  · have hij' : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
    change (Matrix.charmatrix M) i.1 j.1 = (M.toSquareBlock b a).charmatrix i j
    rw [Matrix.charmatrix_apply_ne _ _ _ hij', Matrix.charmatrix_apply_ne _ _ _ hij]
    rfl

private theorem polyRealPartEnergy_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ[X])
    (hf : ∀ i ∈ s, f i ≠ 0) :
    polyRealPartEnergy (∏ i ∈ s, f i) = ∑ i ∈ s, polyRealPartEnergy (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyRealPartEnergy_def]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, polyRealPartEnergy_mul
      (hf a (Finset.mem_insert_self a s))
      (Finset.prod_ne_zero_iff.mpr fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]
    rw [ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Theorem 2.7 (characteristic polynomial factorization)**: the characteristic polynomial of a
finite sidigraph equals the product of the characteristic polynomials of its strongly connected
components. -/
theorem charpoly_eq_prod_scc (S : SignedDigraph V) [Fintype S.digraph.SCC] :
    S.charpoly = ∏ C : S.digraph.SCC, (S.induce (C.finset : Set V)).charpoly := by
  classical
  obtain ⟨e, _, _, _, hanti⟩ := Digraph.exists_scc_order_sinks_first_fintype (D := S.digraph)
  let b : V → Fin (Fintype.card S.digraph.SCC) := fun v ↦ Fin.rev (e (S.digraph.toSCC v))
  let M : Matrix V V ℝ := S.adjMatrix ℝ
  have hbt : (Matrix.charmatrix M).BlockTriangular b := by
    intro i j hij
    have hne : i ≠ j := fun h ↦ absurd (h ▸ hij) (lt_irrefl _)
    simp only [Matrix.charmatrix_apply_ne _ _ _ hne, neg_eq_zero, Polynomial.C_eq_zero]
    have hno : ¬ S.digraph.Adj i j := by
      intro hadj
      have hle : e (S.digraph.toSCC j) ≤ e (S.digraph.toSCC i) :=
        hanti (S.digraph.toSCC_le_of_adj hadj)
      have hrev : b i ≤ b j := Fin.rev_le_rev.mpr hle
      exact absurd hij (not_lt_of_ge hrev)
    simp [M, adjMatrix_apply, sign_eq_zero_iff.mpr hno]
  rw [charpoly_def, Matrix.charpoly, hbt.det_fintype]
  let equivSCC : Fin (Fintype.card S.digraph.SCC) ≃ S.digraph.SCC :=
    Fin.revPerm.trans e.symm
  refine Fintype.prod_equiv equivSCC _ _ fun k ↦ ?_
  rw [det_charmatrix_toSquareBlock']
  let ek : {v : V // b v = k} ≃ {v : V // v ∈ ((equivSCC k).finset : Set V)} :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨v, by
        have h1 : e (S.digraph.toSCC v) = k.rev := by
          have h2 : Fin.rev (Fin.rev (e (S.digraph.toSCC v))) = k.rev := congrArg Fin.rev hv
          simpa using h2
        simpa [equivSCC] using e.injective (by simpa using h1)⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨v, by
        have hv' : S.digraph.toSCC v = e.symm k.rev := by simpa [equivSCC] using hv
        change Fin.rev (e (S.digraph.toSCC v)) = k
        rw [hv', e.apply_symm_apply, Fin.rev_rev]⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← Matrix.charpoly_reindex ek, charpoly_def]
  congr 1

/-- Removing all arcs between distinct strongly connected components preserves the characteristic
polynomial (**Theorem 2.7**). -/
theorem charpoly_eq_charpoly_cyclicCore (S : SignedDigraph V) :
    S.charpoly = S.cyclicCore.charpoly := by
  classical
  let _ : Fintype S.digraph.SCC := Fintype.ofFinite S.digraph.SCC
  rw [S.charpoly_eq_prod_scc]
  obtain ⟨e, _, _, _, _⟩ := Digraph.exists_scc_order_sinks_first_fintype (D := S.digraph)
  let b : V → Fin (Fintype.card S.digraph.SCC) := fun v ↦ Fin.rev (e (S.digraph.toSCC v))
  let M : Matrix V V ℝ := S.cyclicCore.adjMatrix ℝ
  have hbt : (Matrix.charmatrix M).BlockTriangular b := by
    intro i j hij
    have hne : i ≠ j := fun h ↦ absurd (h ▸ hij) (lt_irrefl _)
    simp only [Matrix.charmatrix_apply_ne _ _ _ hne, neg_eq_zero, Polynomial.C_eq_zero]
    have hneSCC : S.digraph.toSCC i ≠ S.digraph.toSCC j := fun h ↦ by
      have : b i = b j := by simp [b, h]
      exact (ne_of_gt hij) this
    have hnone : S.cyclicCore.arcSign i j = none := by
      dsimp [cyclicCore]
      split_ifs with h
      · exact absurd h hneSCC
      · rfl
    simp [M, adjMatrix_apply, sign_def, hnone]
  symm
  rw [charpoly_def, Matrix.charpoly, hbt.det_fintype]
  let equivSCC : Fin (Fintype.card S.digraph.SCC) ≃ S.digraph.SCC :=
    Fin.revPerm.trans e.symm
  refine Fintype.prod_equiv equivSCC _ _ fun k ↦ ?_
  rw [det_charmatrix_toSquareBlock']
  let ek : {v : V // b v = k} ≃ {v : V // v ∈ ((equivSCC k).finset : Set V)} :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨v, by
        have h1 : e (S.digraph.toSCC v) = k.rev := by
          have h2 : Fin.rev (Fin.rev (e (S.digraph.toSCC v))) = k.rev := congrArg Fin.rev hv
          simpa using h2
        simpa [equivSCC] using e.injective (by simpa using h1)⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨v, by
        have hv' : S.digraph.toSCC v = e.symm k.rev := by simpa [equivSCC] using hv
        change Fin.rev (e (S.digraph.toSCC v)) = k
        rw [hv', e.apply_symm_apply, Fin.rev_rev]⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← Matrix.charpoly_reindex ek, charpoly_def]
  congr 1
  ext ⟨u, hu⟩ ⟨v, hv⟩
  have hu' : S.digraph.toSCC u = equivSCC k := by simpa using hu
  have hv' : S.digraph.toSCC v = equivSCC k := by simpa using hv
  change (S.cyclicCore.sign (ek.symm ⟨u, hu⟩).1 (ek.symm ⟨v, hv⟩).1 : ℝ) =
    (S.sign u v : ℝ)
  congr 1
  rw [sign_def, sign_def]
  dsimp [cyclicCore, ek]
  split_ifs with h
  · rfl
  · exact absurd (hu'.trans hv'.symm) h

/-- **Theorem 2.7 (energy additivity)**: the energy of a finite sidigraph equals the sum of the
energies of its strongly connected components. -/
theorem energy_eq_sum_scc (S : SignedDigraph V) [Fintype S.digraph.SCC] :
    S.energy = ∑ C : S.digraph.SCC, (S.induce (C.finset : Set V)).energy := by
  classical
  rw [energy_def, matrixEnergy_def, ← charpoly_def, S.charpoly_eq_prod_scc,
    Polynomial.map_prod, polyRealPartEnergy_prod]
  · refine Finset.sum_congr rfl fun C _ ↦ rfl
  · intro C _
    have hmon : (S.induce (C.finset : Set V)).charpoly.Monic := by
      rw [charpoly_def]; exact Matrix.charpoly_monic _
    exact (hmon.map (algebraMap ℝ ℂ)).ne_zero

theorem directSum_charpoly {W : Type*} [Fintype W] [DecidableEq W]
    (S₁ : SignedDigraph V) (S₂ : SignedDigraph W) :
    (S₁.directSum S₂).charpoly = S₁.charpoly * S₂.charpoly := by
  classical
  let b : V ⊕ W → Fin 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  let M : Matrix (V ⊕ W) (V ⊕ W) ℝ := (S₁.directSum S₂).adjMatrix ℝ
  have hbt : (Matrix.charmatrix M).BlockTriangular b := by
    rintro (u | u) (v | v) hlt
    · simp [b] at hlt
    · simp [b] at hlt
    · simp only [Matrix.charmatrix_apply_ne _ _ _ Sum.inr_ne_inl, neg_eq_zero,
        Polynomial.C_eq_zero]
      simp [M, adjMatrix_apply, sign_def]
    · simp [b] at hlt
  rw [charpoly_def, Matrix.charpoly, hbt.det_fintype, Fin.prod_univ_two,
    det_charmatrix_toSquareBlock', det_charmatrix_toSquareBlock']
  let e0 : {x : V ⊕ W // b x = 0} ≃ V :=
    { toFun := fun ⟨x, hx⟩ ↦ match x with
        | .inl u => u
        | .inr _ => False.elim (by simp [b] at hx)
      invFun := fun u ↦ ⟨.inl u, rfl⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rcases x with u | _
        · rfl
        · exact False.elim (by simp [b] at hx)
      right_inv := fun _ ↦ rfl }
  let e1 : {x : V ⊕ W // b x = 1} ≃ W :=
    { toFun := fun ⟨x, hx⟩ ↦ match x with
        | .inl _ => False.elim (by simp [b] at hx)
        | .inr w => w
      invFun := fun w ↦ ⟨.inr w, rfl⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rcases x with _ | w
        · exact False.elim (by simp [b] at hx)
        · rfl
      right_inv := fun _ ↦ rfl }
  have h0 : (M.toSquareBlock b 0).charpoly = S₁.charpoly := by
    rw [← Matrix.charpoly_reindex e0, charpoly_def]
    congr 1
  have h1 : (M.toSquareBlock b 1).charpoly = S₂.charpoly := by
    rw [← Matrix.charpoly_reindex e1, charpoly_def]
    congr 1
  rw [h0, h1]

theorem directSum_energy {W : Type*} [Fintype W] [DecidableEq W]
    (S₁ : SignedDigraph V) (S₂ : SignedDigraph W) :
    (S₁.directSum S₂).energy = S₁.energy + S₂.energy := by
  have hm1 : S₁.charpoly.Monic := by rw [charpoly_def]; exact Matrix.charpoly_monic _
  have hm2 : S₂.charpoly.Monic := by rw [charpoly_def]; exact Matrix.charpoly_monic _
  rw [energy_def, matrixEnergy_def, ← charpoly_def, directSum_charpoly, Polynomial.map_mul,
    polyRealPartEnergy_mul (hm1.map (algebraMap ℝ ℂ)).ne_zero (hm2.map (algebraMap ℝ ℂ)).ne_zero]
  rfl

theorem cycle_arcs_of_mem_cycles {S : SignedDigraph V} {k : ℕ} {L : LinearSubdigraph V}
    (hL : S.IsLinearSubdigraph k L) {Z : Finset (V × V)} (hZ : Z ∈ L.cycles) :
    ∃ C : List V, S.IsDirectedCycle' C ∧
      C.length = Z.card ∧ S.cycleSign Z = S.cycleSignList C ∧
      ∃ hpos : 0 < C.length,
        Z = (Finset.univ : Finset (Fin C.length)).image (fun i ↦
          (C[i.1], C[(i.1 + 1) % C.length]'(Nat.mod_lt _ hpos))) := by
  classical
  rcases LinearSubdigraph.mem_cycles_iff.mp hZ with ⟨⟨u₀, v₀⟩, he₀, rfl⟩
  let σ : Equiv.Perm V := L.toPerm
  have hnext : ∀ u v : V, (u, v) ∈ L.arcs → σ u = v := fun u v huv ↦
    LinearSubdigraph.toPerm_eq_of_mem hL.2.1 huv
  have hclosed : ∀ u : V, (∃ w : V, (u, w) ∈ L.arcs) → (σ u, σ (σ u)) ∈ L.arcs := by
    rintro u ⟨w, huw⟩
    have hw_in : w ∈ L.arcs.image Prod.fst := by
      rw [hL.2.1.2.2]; exact Finset.mem_image.mpr ⟨(u, w), huw, rfl⟩
    rcases Finset.mem_image.mp hw_in with ⟨⟨a, w'⟩, haw, ha⟩
    have ha' : a = w := ha
    rw [ha'] at haw
    rw [hnext u w huw, hnext w w' haw]
    exact haw
  have hpow_arc : ∀ m : ℕ, ((σ ^ m) u₀, (σ ^ (m + 1)) u₀) ∈ L.arcs := by
    intro m
    induction m with
    | zero => simpa [hnext u₀ v₀ he₀] using he₀
    | succ m ih =>
      have := hclosed ((σ ^ m) u₀) ⟨(σ ^ (m + 1)) u₀, ih⟩
      simpa [pow_succ', Equiv.Perm.mul_apply] using this
  by_cases hfix : σ u₀ = u₀
  · have hv0 : v₀ = u₀ := (hnext u₀ v₀ he₀).symm.trans hfix
    have hsing : L.cycleOfArc (u₀, v₀) = {(u₀, u₀)} := by
      ext ⟨a, b⟩
      simp only [LinearSubdigraph.mem_cycleOfArc_iff, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hab, ⟨m, hm⟩⟩
        have hm0 : (σ ^ m) u₀ = u₀ := Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfix m
        have ha : a = u₀ := by rw [← hm, hm0]
        rw [ha] at hab ⊢
        exact ⟨rfl, (hnext u₀ b hab).symm.trans hfix⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨hv0 ▸ he₀, Equiv.Perm.SameCycle.rfl⟩
    refine ⟨[u₀], ?_, by simp [hsing], ?_, by simp, ?_⟩
    · rw [isDirectedCycle'_iff_forall]
      refine ⟨List.cons_ne_nil _ _, List.nodup_singleton _, fun i hi ↦ ?_⟩
      simp only [List.length_singleton] at hi
      have hi0 : i = 0 := by omega
      subst hi0
      simpa using hL.1 (u₀, u₀) (hv0 ▸ he₀)
    · rw [cycleSign_def, cycleSignList_def, hsing, Finset.prod_singleton]
      simp
    · simp [hsing]
  · let m := (σ.cycleOf u₀).support.card
    let C := σ.toList u₀
    have hm_len : C.length = m := Equiv.Perm.length_toList σ u₀
    have hnd : C.Nodup := Equiv.Perm.nodup_toList σ u₀
    have hm_pos : 0 < m := by
      have hcyc := Equiv.Perm.isCycle_cycleOf σ hfix
      exact lt_of_lt_of_le (by decide) hcyc.two_le_card_support
    have hCpos : 0 < C.length := hm_len.symm ▸ hm_pos
    have hord' : orderOf (σ.cycleOf u₀) = C.length :=
      (Equiv.Perm.isCycle_cycleOf σ hfix).orderOf.trans hm_len.symm
    have hmod_pow : ∀ idx : ℕ, (σ ^ ((idx + 1) % C.length)) u₀ = (σ ^ (idx + 1)) u₀ := by
      intro idx
      rw [← Equiv.Perm.cycleOf_pow_apply_self σ u₀ ((idx + 1) % C.length),
        ← Equiv.Perm.cycleOf_pow_apply_self σ u₀ (idx + 1), ← hord', pow_mod_orderOf]
    have hZ_eq : L.cycleOfArc (u₀, v₀) =
        (Finset.range m).image (fun i ↦ ((σ ^ i) u₀, (σ ^ (i + 1)) u₀)) := by
      ext ⟨a, b⟩
      simp only [LinearSubdigraph.mem_cycleOfArc_iff, Finset.mem_image, Finset.mem_range,
        Prod.mk.injEq]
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
    have hZ_fin : L.cycleOfArc (u₀, v₀) = (Finset.univ : Finset (Fin C.length)).image (fun i ↦
        (C[i.1], C[(i.1 + 1) % C.length]'(Nat.mod_lt _ hCpos))) := by
      rw [hZ_eq]
      ext ⟨a, b⟩
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨i, hi, rfl, rfl⟩
        have hi' : i < C.length := by omega
        have hmod_lt : (i + 1) % C.length < C.length := Nat.mod_lt _ hCpos
        refine ⟨⟨i, hi'⟩, Equiv.Perm.getElem_toList σ u₀ i hi', ?_⟩
        rw [Equiv.Perm.getElem_toList σ u₀ ((i + 1) % C.length) hmod_lt, hmod_pow i]
      · rintro ⟨i, rfl, rfl⟩
        have hi : i.1 < m := by omega
        have hmod_lt : (i.1 + 1) % C.length < C.length := Nat.mod_lt _ hCpos
        refine ⟨i.1, hi, (Equiv.Perm.getElem_toList σ u₀ i.1 i.2).symm, ?_⟩
        rw [Equiv.Perm.getElem_toList σ u₀ ((i.1 + 1) % C.length) hmod_lt, hmod_pow i.1]
    refine ⟨C, ?_, ?_, ?_, hCpos, hZ_fin⟩
    · rw [isDirectedCycle'_iff_forall]
      refine ⟨List.ne_nil_of_length_pos hCpos, hnd, fun i hi ↦ ?_⟩
      have hmod_lt : (i + 1) % C.length < C.length := Nat.mod_lt _ hCpos
      rw [Equiv.Perm.getElem_toList σ u₀ i hi,
        Equiv.Perm.getElem_toList σ u₀ ((i + 1) % C.length) hmod_lt, hmod_pow i]
      exact hL.1 _ (hpow_arc i)
    · rw [hZ_eq, Finset.card_image_of_injOn hinj, Finset.card_range, hm_len]
    · rw [hZ_eq, cycleSign_def, Finset.prod_image (fun x hx y hy h ↦ hinj hx hy h),
        cycleSignList_eq_prod_fin]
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
          Equiv.Perm.getElem_toList σ u₀ ((j + 1) % C.length) hmod_lt, hmod_pow j]
      refine (hfin.trans ?_).symm
      rw [hm_len]

end Finite

private theorem cycle_arcs_subset_of_isRotated {V : Type*} [DecidableEq V] {A B : List V}
    (hrot : A ~r B) (hA : 0 < A.length) (hB : 0 < B.length) :
    (Finset.univ : Finset (Fin B.length)).image (fun j ↦
        (B[j.1], B[(j.1 + 1) % B.length]'(Nat.mod_lt _ hB))) ⊆
      (Finset.univ : Finset (Fin A.length)).image (fun i ↦
        (A[i.1], A[(i.1 + 1) % A.length]'(Nat.mod_lt _ hA))) := by
  classical
  rcases hrot with ⟨d, rfl⟩
  intro e he
  rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
  let k : ℕ := j.1
  let i : Fin A.length := ⟨(k + d) % A.length, Nat.mod_lt _ hA⟩
  refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
  have hk_rot : k < (A.rotate d).length := j.2
  have h1 : A[i.1]'i.2 = (A.rotate d)[k]'hk_rot := by rw [List.getElem_rotate]
  have hmod : ((k + 1) % (A.rotate d).length + d) % A.length = (i.1 + 1) % A.length := by
    rw [List.length_rotate, Nat.add_mod ((k + 1) % A.length) d, Nat.mod_mod, ← Nat.add_mod]
    dsimp [i]
    rw [Nat.add_mod ((k + d) % A.length) 1, Nat.mod_mod, ← Nat.add_mod,
      show k + 1 + d = k + d + 1 by omega]
  have h2 : A[(i.1 + 1) % A.length]'(Nat.mod_lt _ hA) =
      (A.rotate d)[(k + 1) % (A.rotate d).length]'(Nat.mod_lt _ hB) := by
    rw [List.getElem_rotate]
    simp only [hmod]
  exact Prod.ext h1 h2

private theorem cycle_arcs_eq_of_isRotated {V : Type*} [DecidableEq V] {C₁ C₀ : List V}
    (hrot : C₁ ~r C₀) (h1 : 0 < C₁.length) (h0 : 0 < C₀.length) :
    (Finset.univ : Finset (Fin C₁.length)).image (fun i ↦
        (C₁[i.1], C₁[(i.1 + 1) % C₁.length]'(Nat.mod_lt _ h1))) =
      (Finset.univ : Finset (Fin C₀.length)).image (fun i ↦
        (C₀[i.1], C₀[(i.1 + 1) % C₀.length]'(Nat.mod_lt _ h0))) := by
  classical
  exact Finset.Subset.antisymm
    (cycle_arcs_subset_of_isRotated hrot.symm h0 h1)
    (cycle_arcs_subset_of_isRotated hrot h1 h0)

section Finite

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Any finite sidigraph having a unique directed cycle `C₀` (up to cyclic rotation) of length `l`
has characteristic polynomial `x^{n - l}(x^l - c(C₀))`, where `c(C₀)` is the cycle sign of
`C₀` (**Example 2.6**). -/
theorem charpoly_of_uniqueDirectedCycle (S : SignedDigraph V) (C₀ : List V)
    (hC₀ : S.IsDirectedCycle' C₀)
    (huniq : ∀ C : List V, S.IsDirectedCycle' C → C ~r C₀) :
    S.charpoly =
      Polynomial.X ^ (Fintype.card V - C₀.length) *
        (Polynomial.X ^ C₀.length - Polynomial.C (S.cycleSignList C₀ : ℝ)) := by
  classical
  let l := C₀.length
  let n := Fintype.card V
  have hC₀_props := isDirectedCycle'_iff_forall.mp hC₀
  have hl1 : 1 ≤ l := List.length_pos_iff.mpr hC₀_props.1
  have hln : l ≤ n := by
    simpa [l, n] using hC₀_props.2.1.length_le_card
  obtain ⟨L₀, hL₀_mem, hL₀_comp, hL₀_sign⟩ := exists_linearSubdigraph_of_isDirectedCycle' hC₀
  let P : ℝ[X] :=
    Polynomial.X ^ (n - l) * (Polynomial.X ^ l - Polynomial.C (S.cycleSignList C₀ : ℝ))
  have hmon : P.Monic :=
    (Polynomial.monic_X_pow _).mul (Polynomial.monic_X_pow_sub_C _ (by omega))
  have hdegP : P.natDegree = n := by
    have hl_ne : l ≠ 0 := by omega
    rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero)
      (Polynomial.monic_X_pow_sub_C _ hl_ne).ne_zero, Polynomial.natDegree_X_pow,
      Polynomial.natDegree_X_pow_sub_C]
    omega
  have hP_coeff : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      P.coeff (n - k) = if k = l then -(S.cycleSignList C₀ : ℝ) else 0 := by
    intro k hk1 hkn
    have hexp : P = Polynomial.X ^ n - (S.cycleSignList C₀ : ℝ) • Polynomial.X ^ (n - l) := by
      dsimp [P]
      rw [mul_sub, ← pow_add, show n - l + l = n by omega, mul_comm (Polynomial.X ^ (n - l)),
        Polynomial.smul_eq_C_mul]
    rw [hexp, Polynomial.coeff_sub, Polynomial.coeff_X_pow, AddMonoidAlgebra.coeff_smul_apply,
      Polynomial.coeff_X_pow, smul_eq_mul]
    by_cases hkl : k = l
    · subst hkl; simp [show n - l ≠ n by omega]
    · have hne1 : n - k ≠ n := by omega
      have hne2 : n - k ≠ n - l := by omega
      simp [hkl, hne1, hne2]
  have hL_eq : ∀ {k : ℕ} {L : LinearSubdigraph V}, S.IsLinearSubdigraph k L → 1 ≤ k →
      k = l ∧ L = L₀ := by
    intro k L hL hk1
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (hL.2.2.symm ▸ hk1)
    let Z₀ := L.cycleOfArc e₀
    have hZ₀ : Z₀ ∈ L.cycles := LinearSubdigraph.mem_cycles_iff.mpr ⟨e₀, he₀, rfl⟩
    have hL₀' := mem_linearSubdigraphs_iff.mp hL₀_mem
    have hL₀_pos : 0 < L₀.arcs.card := by rw [hL₀'.2.2]; exact hl1
    obtain ⟨e₀', he₀'⟩ := Finset.card_pos.mp hL₀_pos
    let Z₀' := L₀.cycleOfArc e₀'
    have hZ₀' : Z₀' ∈ L₀.cycles := LinearSubdigraph.mem_cycles_iff.mpr ⟨e₀', he₀', rfl⟩
    have hZ_eq_C₀ : ∀ {L' : LinearSubdigraph V} {k' : ℕ} (hL' : S.IsLinearSubdigraph k' L')
        {Z : Finset (V × V)} (hZ : Z ∈ L'.cycles),
        Z = (Finset.univ : Finset (Fin C₀.length)).image (fun i ↦
          (C₀[i.1], C₀[(i.1 + 1) % C₀.length]'(Nat.mod_lt _ hl1))) := by
      intro L' k' hL' Z hZ
      obtain ⟨C, hC, _, _, hCpos, hZfin⟩ := cycle_arcs_of_mem_cycles hL' hZ
      exact hZfin.trans (cycle_arcs_eq_of_isRotated (huniq C hC) hCpos hl1)
    have hsing : L.cycles = {Z₀} := by
      ext Z
      rw [Finset.mem_singleton]
      refine ⟨fun hZ ↦ (hZ_eq_C₀ hL hZ).trans (hZ_eq_C₀ hL hZ₀).symm, fun h ↦ h ▸ hZ₀⟩
    have hsing0 : L₀.cycles = {Z₀'} := by
      ext Z
      rw [Finset.mem_singleton]
      refine ⟨fun hZ ↦ (hZ_eq_C₀ hL₀' hZ).trans (hZ_eq_C₀ hL₀' hZ₀').symm, fun h ↦ h ▸ hZ₀'⟩
    have harcs_eq : L.arcs = L₀.arcs := by
      have h1 : L.arcs = Z₀ := by
        have hb := L.biUnion_cycles_eq_arcs
        rw [hsing, Finset.singleton_biUnion, id_eq] at hb
        exact hb.symm
      have h2 : L₀.arcs = Z₀' := by
        have hb := L₀.biUnion_cycles_eq_arcs
        rw [hsing0, Finset.singleton_biUnion, id_eq] at hb
        exact hb.symm
      rw [h1, h2, hZ_eq_C₀ hL hZ₀, hZ_eq_C₀ hL₀' hZ₀']
    have hk_eq : k = l := by rw [← hL.2.2, harcs_eq, hL₀'.2.2]
    exact ⟨hk_eq, LinearSubdigraph.ext harcs_eq⟩
  refine charpoly_eq_of_monic_of_skewCharpolyCoeff' (P := P) S hmon
    (by rw [hdegP]) ?_
  intro k hk1 hkn
  rw [hP_coeff k hk1 hkn, S.skewCharpolyCoeff_eq_sum_linearSubdigraphs k]
  by_cases hkl : k = l
  · subst hkl
    simp only [↓reduceIte]
    have hsing : S.linearSubdigraphs l = {L₀} := by
      ext L
      rw [mem_linearSubdigraphs_iff, Finset.mem_singleton]
      exact ⟨fun hL ↦ (hL_eq hL hl1).2, fun h ↦ h ▸ mem_linearSubdigraphs_iff.mp hL₀_mem⟩
    rw [hsing, Finset.sum_singleton, hL₀_comp, pow_one]
    have hls : ∏ Z ∈ L₀.cycles, (S.cycleSign Z : ℝ) = (S.cycleSignList C₀ : ℝ) := by
      have := congrArg (Int.cast (R := ℝ)) hL₀_sign
      rw [linearSign_def] at this
      push_cast at this
      exact this
    rw [hls]; ring
  · simp only [hkl, ↓reduceIte]
    refine Finset.sum_eq_zero fun L hL ↦ ?_
    exact absurd (hL_eq (mem_linearSubdigraphs_iff.mp hL) hk1).1 hkl

end Finite

end SignedDigraph

end StrongComponentAdditivity

/-! ### 2. Remark 2.8, Lemma 2.9, Theorem 2.10, and Section 2 Counterexamples -/

section NilpotentAndZeroEnergy

/-- Four-way classification of linear subdigraphs `L` of `S` (**Remark 2.8**):
- `typeA`: odd number of components and negative linear sign (`(-1)^p s(L) = +1`);
- `typeB`: even number of components and positive linear sign (`(-1)^p s(L) = +1`);
- `typeC`: odd number of components and positive linear sign (`(-1)^p s(L) = -1`);
- `typeD`: even number of components and negative linear sign (`(-1)^p s(L) = -1`). -/
inductive LinearSubdigraphType
  | typeA
  | typeB
  | typeC
  | typeD
  deriving DecidableEq, Repr

namespace SignedDigraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Classification of a linear subdigraph `L` of `S` into types `(a), (b), (c), (d)`. -/
@[expose] noncomputable def linearSubdigraphType (S : SignedDigraph V)
    (L : LinearSubdigraph V) : LinearSubdigraphType :=
  if Even L.componentCount then
    if 0 < S.linearSign L then .typeB else .typeD
  else
    if 0 < S.linearSign L then .typeC else .typeA

theorem linearSubdigraphType_def (S : SignedDigraph V) (L : LinearSubdigraph V) :
    S.linearSubdigraphType L =
      if Even L.componentCount then
        if 0 < S.linearSign L then .typeB else .typeD
      else
        if 0 < S.linearSign L then .typeC else .typeA := by rfl

theorem linearSubdigraphType_term_eq (S : SignedDigraph V) {k : ℕ} {L : LinearSubdigraph V}
    (hL : S.IsLinearSubdigraph k L) :
    (-1 : ℝ) ^ L.componentCount * (S.linearSign L : ℝ) =
      if S.linearSubdigraphType L = .typeA ∨ S.linearSubdigraphType L = .typeB then 1 else -1 := by
  have hs : S.linearSign L = 1 ∨ S.linearSign L = -1 := linearSign_eq_one_or_neg_one hL
  dsimp [linearSubdigraphType]
  by_cases hev : Even L.componentCount
  · rcases hs with h1 | h1
    · simp [hev, h1, hev.neg_one_pow]
    · simp [hev, h1, hev.neg_one_pow]
  · have hodd : Odd L.componentCount := Nat.not_even_iff_odd.mp hev
    rcases hs with h1 | h1
    · simp [hev, h1, hodd.neg_one_pow]
    · simp [hev, h1, hodd.neg_one_pow]

/-- Exact formula for the `k`-th Sachs coefficient in terms of linear subdigraph types
(**Remark 2.8**, corrected pairing `(a, b)` vs `(c, d)`):
`c_k = #(typeA ∪ typeB) - #(typeC ∪ typeD)`. -/
theorem skewCharpolyCoeff_eq_type_diff (S : SignedDigraph V) (k : ℕ) :
    (S.adjMatrix ℝ).skewCharpolyCoeff k =
      ((S.linearSubdigraphs k).filter (fun L ↦
        S.linearSubdigraphType L = .typeA ∨ S.linearSubdigraphType L = .typeB)).card -
      ((S.linearSubdigraphs k).filter (fun L ↦
        S.linearSubdigraphType L = .typeC ∨ S.linearSubdigraphType L = .typeD)).card := by
  classical
  rw [S.skewCharpolyCoeff_eq_sum_linearSubdigraphs k]
  have hterm : ∀ L ∈ S.linearSubdigraphs k,
      (-1 : ℝ) ^ L.componentCount * ∏ Z ∈ L.cycles, (S.cycleSign Z : ℝ) =
        if S.linearSubdigraphType L = .typeA ∨ S.linearSubdigraphType L = .typeB then 1
        else -1 := fun L hL ↦ by
    have hls : ∏ Z ∈ L.cycles, (S.cycleSign Z : ℝ) = (S.linearSign L : ℝ) := by
      rw [linearSign_def]; push_cast; rfl
    rw [hls, linearSubdigraphType_term_eq S (mem_linearSubdigraphs_iff.mp hL)]
  rw [Finset.sum_congr rfl hterm]
  have hsplit : ∀ (s : Finset (LinearSubdigraph V)) (p : LinearSubdigraph V → Prop)
      [DecidablePred p], ∑ x ∈ s, (if p x then (1 : ℝ) else -1) =
        ((s.filter p).card : ℝ) - ((s.filter (fun x ↦ ¬ p x)).card : ℝ) := by
    intro s p _
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one,
      mul_neg_one, sub_eq_add_neg]
  rw [hsplit]
  congr 1
  refine congrArg (Nat.cast (R := ℝ)) (congrArg Finset.card ?_)
  ext L
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro _
  cases S.linearSubdigraphType L <;> simp

theorem isNilpotent_iff_charpoly_eq_X_pow (M : Matrix V V ℝ) :
    IsNilpotent M ↔ M.charpoly = Polynomial.X ^ Fintype.card V := by
  constructor
  · intro hM
    exact sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hM).eq_zero
  · intro hchar
    refine ⟨Fintype.card V, ?_⟩
    have h := Matrix.aeval_self_charpoly M
    rw [hchar, map_pow, Polynomial.aeval_X] at h
    exact h

/-- **Lemma 2.9 (repaired pairing `(a, b)` vs `(c, d)`)**: the adjacency matrix `A(S)` is
nilpotent if and only if either `S` is acyclic or for every `k ∈ {1, …, n}`, the number of
linear subdigraphs of order `k` in `(a) ∪ (b)` equals the number in `(c) ∪ (d)`. -/
theorem isNilpotent_iff_isAcyclic_or_typeAB_eq_CD (S : SignedDigraph V) :
    IsNilpotent (S.adjMatrix ℝ) ↔
      S.IsAcyclic ∨
      ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card V →
        ((S.linearSubdigraphs k).filter (fun L ↦
          S.linearSubdigraphType L = .typeA ∨ S.linearSubdigraphType L = .typeB)).card =
        ((S.linearSubdigraphs k).filter (fun L ↦
          S.linearSubdigraphType L = .typeC ∨ S.linearSubdigraphType L = .typeD)).card := by
  rw [isNilpotent_iff_charpoly_eq_X_pow, ← charpoly_def]
  constructor
  · intro hchar
    right
    intro k hk1 hkn
    have hc : (S.adjMatrix ℝ).skewCharpolyCoeff k = 0 := by
      rw [Matrix.skewCharpolyCoeff_of_le (S.adjMatrix ℝ) hkn, ← charpoly_def, hchar,
        Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ by omega)]
    rw [skewCharpolyCoeff_eq_type_diff, sub_eq_zero] at hc
    exact Nat.cast_injective hc
  · rintro (hacyc | heq)
    · exact hacyc.charpoly_eq_X_pow
    · refine charpoly_eq_of_monic_of_skewCharpolyCoeff' S (Polynomial.monic_X_pow _)
        (Polynomial.natDegree_X_pow _) fun k hk1 hkn ↦ ?_
      rw [skewCharpolyCoeff_eq_type_diff, heq k hk1 hkn, sub_self, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr (fun h ↦ by omega)]

/-- **Theorem 2.10**: A finite sidigraph `S` has zero energy if it is acyclic, skew-symmetric, or
every `k ∈ {1, …, n}` has equally many linear subdigraphs of order `k` in `(a) ∪ (b)` as in
`(c) ∪ (d)`. -/
theorem energy_eq_zero_of_acyclic_or_skew_or_typeEq (S : SignedDigraph V)
    (h : S.IsAcyclic ∨ S.IsSkewSymmetric ∨
      ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card V →
        ((S.linearSubdigraphs k).filter (fun L ↦
          S.linearSubdigraphType L = .typeA ∨ S.linearSubdigraphType L = .typeB)).card =
        ((S.linearSubdigraphs k).filter (fun L ↦
          S.linearSubdigraphType L = .typeC ∨ S.linearSubdigraphType L = .typeD)).card) :
    S.energy = 0 := by
  rcases h with hacyc | hskew | htype
  · exact hacyc.energy_eq_zero
  · exact hskew.energy_eq_zero
  · have hnil : IsNilpotent (S.adjMatrix ℝ) :=
      (isNilpotent_iff_isAcyclic_or_typeAB_eq_CD S).mpr (Or.inr htype)
    have hchar := (isNilpotent_iff_charpoly_eq_X_pow (S.adjMatrix ℝ)).mp hnil
    rw [energy_def, matrixEnergy_def, hchar, Polynomial.map_pow, Polynomial.map_X,
      polyRealPartEnergy_X_pow]

/-- Exact characterization of zero-energy finite sidigraphs: `E(S) = 0` iff every complex
eigenvalue of `S` lies on the imaginary axis (`Re z = 0`). -/
theorem energy_eq_zero_iff_forall_roots_re_eq_zero (S : SignedDigraph V) :
    S.energy = 0 ↔ ∀ z ∈ S.eigenvalues, z.re = 0 := by
  rw [energy_eq_sum_abs_re]
  constructor
  · intro h z hz
    have hnonneg : ∀ r ∈ S.eigenvalues.map (fun w : ℂ ↦ |w.re|), 0 ≤ r := by
      rintro r hr
      rcases Multiset.mem_map.mp hr with ⟨w, _, rfl⟩
      exact abs_nonneg _
    have hle : |z.re| ≤ (S.eigenvalues.map fun w : ℂ ↦ |w.re|).sum :=
      Multiset.single_le_sum hnonneg |z.re| (Multiset.mem_map.mpr ⟨z, hz, rfl⟩)
    rw [h] at hle
    exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
  · intro h
    refine Multiset.sum_eq_zero fun r hr ↦ ?_
    rcases Multiset.mem_map.mp hr with ⟨z, hz, rfl⟩
    rw [h z hz, abs_zero]

end SignedDigraph

/-! ### 3. Counterexamples to Unamended Section 2 Statements -/

section Counterexamples

/-- `4`-vertex sidigraph with `#(a ∪ d) = #(b ∪ c)` for all `k ∈ {1, …, 4}` whose adjacency
matrix is **not** nilpotent (`c_4 = -2 ≠ 0`, `M^4 ≠ 0`). -/
@[expose] def cexTypeADNotNilpotent : SignedDigraph (Fin 4) :=
  SignedDigraph.ofMatrix <| Matrix.of
    ![![ 0,  1,  0,  0],
      ![-1,  0,  1,  0],
      ![ 0,  0,  0,  1],
      ![ 1,  0,  1,  0]]

theorem cexTypeADNotNilpotent_def :
    cexTypeADNotNilpotent = SignedDigraph.ofMatrix (Matrix.of
      ![![ 0,  1,  0,  0],
        ![-1,  0,  1,  0],
        ![ 0,  0,  0,  1],
        ![ 1,  0,  1,  0]]) := by rfl

theorem cexTypeADNotNilpotent_arcSign (i j : Fin 4) :
    cexTypeADNotNilpotent.arcSign i j =
      (SignedDigraph.ofMatrix (Matrix.of
        ![![ 0,  1,  0,  0],
          ![-1,  0,  1,  0],
          ![ 0,  0,  0,  1],
          ![ 1,  0,  1,  0]])).arcSign i j := by rfl

@[simp] theorem cexTypeADNotNilpotent_sign (i j : Fin 4) :
    cexTypeADNotNilpotent.sign i j =
      Matrix.of
        ![![ 0,  1,  0,  0],
          ![-1,  0,  1,  0],
          ![ 0,  0,  0,  1],
          ![ 1,  0,  1,  0]] i j := by
  exact SignedDigraph.ofMatrix_sign (fun a b ↦ by fin_cases a <;> fin_cases b <;> decide) i j

theorem cexTypeADNotNilpotent_isLoopless : cexTypeADNotNilpotent.IsLoopless := by
  rw [SignedDigraph.isLoopless_iff]; intro v
  rw [← SignedDigraph.sign_eq_zero_iff, cexTypeADNotNilpotent_sign]
  fin_cases v <;> decide

/-- `4`-vertex sidigraph whose adjacency matrix **is** nilpotent (`M^4 = 0`) yet
`#(a ∪ d) ≠ #(b ∪ c)` at `k = 4`. -/
@[expose] def cexNilpotentNotTypeAD : SignedDigraph (Fin 4) :=
  SignedDigraph.ofMatrix <| Matrix.of
    ![![ 0,  1,  0,  0],
      ![-1,  0, -1,  0],
      ![ 0,  0,  0,  1],
      ![ 1,  0,  1,  0]]

theorem cexNilpotentNotTypeAD_def :
    cexNilpotentNotTypeAD = SignedDigraph.ofMatrix (Matrix.of
      ![![ 0,  1,  0,  0],
        ![-1,  0, -1,  0],
        ![ 0,  0,  0,  1],
        ![ 1,  0,  1,  0]]) := by rfl

theorem cexNilpotentNotTypeAD_arcSign (i j : Fin 4) :
    cexNilpotentNotTypeAD.arcSign i j =
      (SignedDigraph.ofMatrix (Matrix.of
        ![![ 0,  1,  0,  0],
          ![-1,  0, -1,  0],
          ![ 0,  0,  0,  1],
          ![ 1,  0,  1,  0]])).arcSign i j := by rfl

@[simp] theorem cexNilpotentNotTypeAD_sign (i j : Fin 4) :
    cexNilpotentNotTypeAD.sign i j =
      Matrix.of
        ![![ 0,  1,  0,  0],
          ![-1,  0, -1,  0],
          ![ 0,  0,  0,  1],
          ![ 1,  0,  1,  0]] i j := by
  exact SignedDigraph.ofMatrix_sign (fun a b ↦ by fin_cases a <;> fin_cases b <;> decide) i j

theorem cexNilpotentNotTypeAD_isLoopless : cexNilpotentNotTypeAD.IsLoopless := by
  rw [SignedDigraph.isLoopless_iff]; intro v
  rw [← SignedDigraph.sign_eq_zero_iff, cexNilpotentNotTypeAD_sign]
  fin_cases v <;> decide

/-- `3`-vertex sidigraph with `E(S) = 0` (`φ(x) = x(x^2 + 1)`) that is neither acyclic,
skew-symmetric, nor satisfies the type-equality / nilpotency condition. -/
@[expose] def cexZeroEnergyCounter : SignedDigraph (Fin 3) :=
  SignedDigraph.ofMatrix <| Matrix.of
    ![![ 0,  1,  1],
      ![-1,  0,  0],
      ![ 0,  0,  0]]

theorem cexZeroEnergyCounter_def :
    cexZeroEnergyCounter = SignedDigraph.ofMatrix (Matrix.of
      ![![ 0,  1,  1],
        ![-1,  0,  0],
        ![ 0,  0,  0]]) := by rfl

theorem cexZeroEnergyCounter_arcSign (i j : Fin 3) :
    cexZeroEnergyCounter.arcSign i j =
      (SignedDigraph.ofMatrix (Matrix.of
        ![![ 0,  1,  1],
          ![-1,  0,  0],
          ![ 0,  0,  0]])).arcSign i j := by rfl

@[simp] theorem cexZeroEnergyCounter_sign (i j : Fin 3) :
    cexZeroEnergyCounter.sign i j =
      Matrix.of
        ![![ 0,  1,  1],
          ![-1,  0,  0],
          ![ 0,  0,  0]] i j := by
  exact SignedDigraph.ofMatrix_sign (fun a b ↦ by fin_cases a <;> fin_cases b <;> decide) i j

theorem cexZeroEnergyCounter_isLoopless : cexZeroEnergyCounter.IsLoopless := by
  rw [SignedDigraph.isLoopless_iff]; intro v
  rw [← SignedDigraph.sign_eq_zero_iff, cexZeroEnergyCounter_sign]
  fin_cases v <;> decide

theorem cexTypeADNotNilpotent_charpoly :
    cexTypeADNotNilpotent.charpoly = Polynomial.X ^ 4 - 2 := by
  let P : ℝ[X] := Polynomial.X ^ 4 - 2
  have hC2 : (2 : ℝ[X]) = Polynomial.C (2 : ℝ) := (map_ofNat (Polynomial.C : ℝ →+* ℝ[X]) 2).symm
  have hmon : P.Monic := Polynomial.monic_X_pow_sub_C 2 (by decide)
  have hdegP : P.natDegree = 4 := by
    dsimp [P]; rw [hC2, Polynomial.natDegree_X_pow_sub_C]
  have hM : cexTypeADNotNilpotent.adjMatrix ℝ =
      (cexTypeADNotNilpotent.adjMatrix ℤ).map (Int.castRingHom ℝ) :=
    (cexTypeADNotNilpotent.adjMatrix_map (Int.castRingHom ℝ)).symm
  refine SignedDigraph.charpoly_eq_of_monic_of_skewCharpolyCoeff' (P := P)
    cexTypeADNotNilpotent hmon (by rw [hdegP, Fintype.card_fin]) ?_
  intro k hk1 hkn
  rw [Fintype.card_fin] at hkn ⊢
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  have hP : ∀ m : ℕ, P.coeff m = if m = 4 then 1 else if m = 0 then -2 else 0 := by
    intro m; dsimp only [P]
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, hC2, Polynomial.coeff_C]
    rcases m with _ | _ | _ | _ | _ | m <;> norm_num
  rw [hP (4 - k)]
  have hcoeffZ : (cexTypeADNotNilpotent.adjMatrix ℝ).skewCharpolyCoeff k =
      ((cexTypeADNotNilpotent.adjMatrix ℤ).skewCharpolyCoeff k : ℝ) := by
    have hkn' : k ≤ Fintype.card (Fin 4) := by simpa using hkn
    rw [Matrix.skewCharpolyCoeff_eq_sum_minors _ hkn',
      Matrix.skewCharpolyCoeff_eq_sum_minors _ hkn']
    push_cast
    refine congrArg (fun x : ℝ ↦ (-1 : ℝ) ^ k * x) (Finset.sum_congr rfl fun s _ ↦ ?_)
    have hsub : (cexTypeADNotNilpotent.adjMatrix ℝ).submatrix (fun i : s ↦ i.1) (fun i : s ↦ i.1) =
        ((Int.castRingHom ℝ).mapMatrix
          ((cexTypeADNotNilpotent.adjMatrix ℤ).submatrix (fun i : s ↦ i.1) (fun i : s ↦ i.1))) :=
      by ext i j; simp [hM]
    rw [hsub]
    simp
  rw [hcoeffZ]
  rcases hk_cases with rfl | rfl | rfl | rfl
  · have hz : (cexTypeADNotNilpotent.adjMatrix ℤ).skewCharpolyCoeff 1 = 0 := by
      rw [Matrix.skewCharpolyCoeff_eq_sum_minors _ (by decide)]; decide
    rw [hz]; norm_num
  · have hz : (cexTypeADNotNilpotent.adjMatrix ℤ).skewCharpolyCoeff 2 = 0 := by
      rw [Matrix.skewCharpolyCoeff_eq_sum_minors _ (by decide)]; decide
    rw [hz]; norm_num
  · have hz : (cexTypeADNotNilpotent.adjMatrix ℤ).skewCharpolyCoeff 3 = 0 := by
      rw [Matrix.skewCharpolyCoeff_eq_sum_minors _ (by decide)]; decide
    rw [hz]; norm_num
  · have hz : (cexTypeADNotNilpotent.adjMatrix ℤ).skewCharpolyCoeff 4 = -2 := by
      rw [Matrix.skewCharpolyCoeff_eq_sum_minors _ (by decide)]; decide
    rw [hz]; norm_num

private def isLinearArcSetBool {n : ℕ} (A : Finset (Fin n × Fin n)) : Bool :=
  decide (∀ e₁ ∈ A, ∀ e₂ ∈ A, e₁.1 = e₂.1 → e₁ = e₂) &&
  decide (∀ e₁ ∈ A, ∀ e₂ ∈ A, e₁.2 = e₂.2 → e₁ = e₂) &&
  decide (A.image Prod.fst = A.image Prod.snd)

private theorem isLinearArcSet_iff_bool {n : ℕ} {A : Finset (Fin n × Fin n)} :
    LinearSubdigraph.IsLinearArcSet A ↔ isLinearArcSetBool A = true := by
  rw [LinearSubdigraph.isLinearArcSet_iff]
  simp only [isLinearArcSetBool, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private theorem fin4_arcs_mem_powerset_of_subset {S : SignedDigraph (Fin 4)}
    {arcs : Finset (Fin 4 × Fin 4)}
    (harcs : ∀ e : Fin 4 × Fin 4, (S.arcSign e.1 e.2).isSome = true → e ∈ arcs)
    {k : ℕ} {L : LinearSubdigraph (Fin 4)} (hL : S.IsLinearSubdigraph k L) :
    L.arcs ∈ arcs.powerset.filter (fun A ↦ isLinearArcSetBool A && decide (A.card = k)) := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun e he ↦ ?_, ?_⟩
  · refine harcs e ?_
    simpa [SignedDigraph.digraph_adj] using hL.1 e he
  · simp [isLinearArcSet_iff_bool.mp hL.2.1, hL.2.2]

theorem cexTypeADNotNilpotent_typeAD_eq_BC :
    ∀ k : ℕ, 1 ≤ k → k ≤ 4 →
      ((cexTypeADNotNilpotent.linearSubdigraphs k).filter (fun L ↦
        cexTypeADNotNilpotent.linearSubdigraphType L = .typeA ∨
        cexTypeADNotNilpotent.linearSubdigraphType L = .typeD)).card =
      ((cexTypeADNotNilpotent.linearSubdigraphs k).filter (fun L ↦
        cexTypeADNotNilpotent.linearSubdigraphType L = .typeB ∨
        cexTypeADNotNilpotent.linearSubdigraphType L = .typeC)).card := by
  classical
  let E6 : Finset (Fin 4 × Fin 4) := {(0, 1), (1, 0), (1, 2), (2, 3), (3, 0), (3, 2)}
  have harcs : ∀ e : Fin 4 × Fin 4,
      (cexTypeADNotNilpotent.arcSign e.1 e.2).isSome = true → e ∈ E6 := by decide
  have h1 : ∀ L ∈ cexTypeADNotNilpotent.linearSubdigraphs 1, False := fun L hL ↦ by
    have hm := fin4_arcs_mem_powerset_of_subset harcs
      (SignedDigraph.mem_linearSubdigraphs_iff.mp hL)
    have hemp : E6.powerset.filter (fun A ↦ isLinearArcSetBool A && decide (A.card = 1)) = ∅ := by
      decide
    rw [hemp] at hm; simp at hm
  have h3 : ∀ L ∈ cexTypeADNotNilpotent.linearSubdigraphs 3, False := fun L hL ↦ by
    have hm := fin4_arcs_mem_powerset_of_subset harcs
      (SignedDigraph.mem_linearSubdigraphs_iff.mp hL)
    have hemp : E6.powerset.filter (fun A ↦ isLinearArcSetBool A && decide (A.card = 3)) = ∅ := by
      decide
    rw [hemp] at hm; simp at hm
  let L₁₂ : LinearSubdigraph (Fin 4) := ⟨{(0, 1), (1, 0)}⟩
  let L₃₄ : LinearSubdigraph (Fin 4) := ⟨{(2, 3), (3, 2)}⟩
  let Ldisj : LinearSubdigraph (Fin 4) := ⟨{(0, 1), (1, 0), (2, 3), (3, 2)}⟩
  let Lcyc : LinearSubdigraph (Fin 4) := ⟨{(0, 1), (1, 2), (2, 3), (3, 0)}⟩
  have hL₁₂_mem : L₁₂ ∈ cexTypeADNotNilpotent.linearSubdigraphs 2 := by
    rw [SignedDigraph.mem_linearSubdigraphs_iff]
    refine ⟨fun e he ↦ ?_, isLinearArcSet_iff_bool.mpr (by decide), by decide⟩
    rw [SignedDigraph.digraph_adj]; revert e he; decide
  have hL₃₄_mem : L₃₄ ∈ cexTypeADNotNilpotent.linearSubdigraphs 2 := by
    rw [SignedDigraph.mem_linearSubdigraphs_iff]
    refine ⟨fun e he ↦ ?_, isLinearArcSet_iff_bool.mpr (by decide), by decide⟩
    rw [SignedDigraph.digraph_adj]; revert e he; decide
  have hLdisj_mem : Ldisj ∈ cexTypeADNotNilpotent.linearSubdigraphs 4 := by
    rw [SignedDigraph.mem_linearSubdigraphs_iff]
    refine ⟨fun e he ↦ ?_, isLinearArcSet_iff_bool.mpr (by decide), by decide⟩
    rw [SignedDigraph.digraph_adj]; revert e he; decide
  have hLcyc_mem : Lcyc ∈ cexTypeADNotNilpotent.linearSubdigraphs 4 := by
    rw [SignedDigraph.mem_linearSubdigraphs_iff]
    refine ⟨fun e he ↦ ?_, isLinearArcSet_iff_bool.mpr (by decide), by decide⟩
    rw [SignedDigraph.digraph_adj]; revert e he; decide
  have h2_eq : cexTypeADNotNilpotent.linearSubdigraphs 2 = {L₁₂, L₃₄} := by
    ext L
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hL ↦ ?_, ?_⟩
    · have hm := fin4_arcs_mem_powerset_of_subset harcs
        (SignedDigraph.mem_linearSubdigraphs_iff.mp hL)
      have hlist : E6.powerset.filter (fun A ↦ isLinearArcSetBool A && decide (A.card = 2)) =
          {{(0, 1), (1, 0)}, {(2, 3), (3, 2)}} := by decide
      rw [hlist, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h
      · exact Or.inl (LinearSubdigraph.ext h)
      · exact Or.inr (LinearSubdigraph.ext h)
    · rintro (rfl | rfl); exacts [hL₁₂_mem, hL₃₄_mem]
  have h4_eq : cexTypeADNotNilpotent.linearSubdigraphs 4 = {Ldisj, Lcyc} := by
    ext L
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hL ↦ ?_, ?_⟩
    · have hm := fin4_arcs_mem_powerset_of_subset harcs
        (SignedDigraph.mem_linearSubdigraphs_iff.mp hL)
      have hlist : E6.powerset.filter (fun A ↦ isLinearArcSetBool A && decide (A.card = 4)) =
          {{(0, 1), (1, 0), (2, 3), (3, 2)}, {(0, 1), (1, 2), (2, 3), (3, 0)}} := by decide
      rw [hlist, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h
      · exact Or.inl (LinearSubdigraph.ext h)
      · exact Or.inr (LinearSubdigraph.ext h)
    · rintro (rfl | rfl); exacts [hLdisj_mem, hLcyc_mem]
  have hL₁₂_ne : L₁₂ ≠ L₃₄ := fun h ↦ by
    have : (0, 1) ∈ L₁₂.arcs := by simp [L₁₂]
    rw [h] at this
    exact absurd this (by decide)
  have hLdisj_ne : Ldisj ≠ Lcyc := fun h ↦ by
    have : (1, 0) ∈ Ldisj.arcs := by simp [Ldisj]
    rw [h] at this
    exact absurd this (by decide)
  have h2_c : (cexTypeADNotNilpotent.adjMatrix ℝ).skewCharpolyCoeff 2 = 0 := by
    have hchar := cexTypeADNotNilpotent_charpoly
    rw [Matrix.skewCharpolyCoeff_of_le _ (by decide), ← SignedDigraph.charpoly_def, hchar]
    simp [Polynomial.coeff_X_pow]
  have h4_c : (cexTypeADNotNilpotent.adjMatrix ℝ).skewCharpolyCoeff 4 = -2 := by
    have hchar := cexTypeADNotNilpotent_charpoly
    rw [Matrix.skewCharpolyCoeff_of_le _ (by decide), ← SignedDigraph.charpoly_def, hchar]
    simp [Polynomial.coeff_X_pow]
  have ht₁₂ : cexTypeADNotNilpotent.linearSubdigraphType L₁₂ = .typeA := by
    have hls : cexTypeADNotNilpotent.linearSign L₁₂ = -1 := by
      rw [SignedDigraph.linearSign_eq_prod_arcs]
      have hne1 : (0, 1) ≠ ((1, 0) : Fin 4 × Fin 4) := by decide
      dsimp [L₁₂]
      rw [Finset.prod_pair hne1]
      decide
    have hcomp : L₁₂.componentCount = 1 := by
      have hlin12 : LinearSubdigraph.IsLinearArcSet L₁₂.arcs :=
        isLinearArcSet_iff_bool.mpr (by decide)
      have h01 : (1, 0) ∈ L₁₂.cycleOfArc (0, 1) := by
        rw [LinearSubdigraph.mem_cycleOfArc_iff]
        refine ⟨by simp [L₁₂], ⟨1, ?_⟩⟩
        simpa using LinearSubdigraph.toPerm_eq_of_mem hlin12 (by simp [L₁₂] : (0, 1) ∈ L₁₂.arcs)
      have h10 : (0, 1) ∈ L₁₂.cycleOfArc (1, 0) := by
        rw [LinearSubdigraph.mem_cycleOfArc_iff]
        refine ⟨by simp [L₁₂], ⟨1, ?_⟩⟩
        simpa using LinearSubdigraph.toPerm_eq_of_mem hlin12 (by simp [L₁₂] : (1, 0) ∈ L₁₂.arcs)
      have hc0 : L₁₂.cycles = {L₁₂.arcs} := by
        ext Z
        rw [LinearSubdigraph.mem_cycles_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨e, he, rfl⟩
          have hsub : L₁₂.cycleOfArc e ⊆ L₁₂.arcs := fun _ hx ↦
            (LinearSubdigraph.mem_cycleOfArc_iff.mp hx).1
          have he' : e ∈ L₁₂.cycleOfArc e := LinearSubdigraph.mem_cycleOfArc_self he
          have hcard : 2 ≤ (L₁₂.cycleOfArc e).card := by
            rcases Finset.mem_insert.mp he with rfl | hmem
            · exact Finset.one_lt_card.mpr ⟨(0, 1), he', (1, 0), h01, by decide⟩
            · have hmem' : e = (1, 0) := Finset.mem_singleton.mp hmem
              subst hmem'
              exact Finset.one_lt_card.mpr ⟨(1, 0), he', (0, 1), h10, by decide⟩
          exact Finset.eq_of_subset_of_card_le hsub (by simpa [L₁₂] using hcard)
        · rintro rfl
          refine ⟨(0, 1), by simp [L₁₂], ?_⟩
          refine Finset.eq_of_subset_of_card_le
            (fun _ hx ↦ (LinearSubdigraph.mem_cycleOfArc_iff.mp hx).1) ?_
          have hcard : 2 ≤ (L₁₂.cycleOfArc (0, 1)).card :=
            Finset.one_lt_card.mpr ⟨(0, 1),
              LinearSubdigraph.mem_cycleOfArc_self (by simp [L₁₂] : (0, 1) ∈ L₁₂.arcs),
              (1, 0), h01, by decide⟩
          simpa [L₁₂] using hcard
      rw [LinearSubdigraph.componentCount_def, hc0, Finset.card_singleton]
    simp [SignedDigraph.linearSubdigraphType, hcomp, hls]
  have ht₃₄ : cexTypeADNotNilpotent.linearSubdigraphType L₃₄ = .typeC := by
    have hls : cexTypeADNotNilpotent.linearSign L₃₄ = 1 := by
      rw [SignedDigraph.linearSign_eq_prod_arcs]
      have hne1 : (2, 3) ≠ ((3, 2) : Fin 4 × Fin 4) := by decide
      dsimp [L₃₄]
      rw [Finset.prod_pair hne1]
      decide
    rw [SignedDigraph.skewCharpolyCoeff_eq_type_diff, h2_eq] at h2_c
    have hnat := Nat.cast_injective (R := ℝ) (sub_eq_zero.mp h2_c)
    have hnot : ¬ (cexTypeADNotNilpotent.linearSubdigraphType L₃₄ = .typeA ∨
        cexTypeADNotNilpotent.linearSubdigraphType L₃₄ = .typeB) := by
      intro hab
      have hL : ({L₁₂, L₃₄} : Finset _).filter (fun L ↦
          cexTypeADNotNilpotent.linearSubdigraphType L = .typeA ∨
          cexTypeADNotNilpotent.linearSubdigraphType L = .typeB) = {L₁₂, L₃₄} :=
        Finset.filter_true_of_mem fun L hL ↦ by
          rcases Finset.mem_insert.mp hL with rfl | hL'
          · exact Or.inl ht₁₂
          · rw [Finset.mem_singleton.mp hL']; exact hab
      have hR : ({L₁₂, L₃₄} : Finset _).filter (fun L ↦
          cexTypeADNotNilpotent.linearSubdigraphType L = .typeC ∨
          cexTypeADNotNilpotent.linearSubdigraphType L = .typeD) = ∅ :=
        Finset.filter_false_of_mem fun L hL ↦ by
          rcases Finset.mem_insert.mp hL with rfl | hL'
          · simp [ht₁₂]
          · rw [Finset.mem_singleton.mp hL']
            rcases hab with h | h <;> simp [h]
      rw [hL, hR, Finset.card_pair hL₁₂_ne, Finset.card_empty] at hnat
      exact absurd hnat (by decide)
    rw [SignedDigraph.linearSubdigraphType, hls] at hnot ⊢
    simp only [show (0 : ℤ) < 1 by decide, ↓reduceIte] at hnot ⊢
    by_cases hev : Even L₃₄.componentCount
    · simp only [hev, ↓reduceIte] at hnot
      exfalso; simp at hnot
    · simp only [hev, ↓reduceIte]
  have h4_both : ∀ L ∈ ({Ldisj, Lcyc} : Finset _),
      cexTypeADNotNilpotent.linearSubdigraphType L = .typeC ∨
      cexTypeADNotNilpotent.linearSubdigraphType L = .typeD := by
    rw [SignedDigraph.skewCharpolyCoeff_eq_type_diff, h4_eq] at h4_c
    have hle : (({Ldisj, Lcyc} : Finset _).filter (fun L ↦
        cexTypeADNotNilpotent.linearSubdigraphType L = .typeC ∨
        cexTypeADNotNilpotent.linearSubdigraphType L = .typeD)).card ≤ 2 :=
      (Finset.card_filter_le _ _).trans Finset.card_le_two
    have hcd_eq : (({Ldisj, Lcyc} : Finset _).filter (fun L ↦
        cexTypeADNotNilpotent.linearSubdigraphType L = .typeC ∨
        cexTypeADNotNilpotent.linearSubdigraphType L = .typeD)).card = 2 := by
      have hleR : ((({Ldisj, Lcyc} : Finset _).filter (fun L ↦
          cexTypeADNotNilpotent.linearSubdigraphType L = .typeC ∨
          cexTypeADNotNilpotent.linearSubdigraphType L = .typeD)).card : ℝ) ≤ 2 :=
        Nat.cast_le.mpr hle
      have h0 : ((({Ldisj, Lcyc} : Finset _).filter (fun L ↦
          cexTypeADNotNilpotent.linearSubdigraphType L = .typeA ∨
          cexTypeADNotNilpotent.linearSubdigraphType L = .typeB)).card : ℝ) ≥ 0 :=
        Nat.cast_nonneg _
      have h2R : ((({Ldisj, Lcyc} : Finset _).filter (fun L ↦
          cexTypeADNotNilpotent.linearSubdigraphType L = .typeC ∨
          cexTypeADNotNilpotent.linearSubdigraphType L = .typeD)).card : ℝ) = 2 := by
        linarith
      exact Nat.cast_injective h2R
    have hfull : ({Ldisj, Lcyc} : Finset _).filter (fun L ↦
        cexTypeADNotNilpotent.linearSubdigraphType L = .typeC ∨
        cexTypeADNotNilpotent.linearSubdigraphType L = .typeD) = {Ldisj, Lcyc} :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        (by rw [hcd_eq, Finset.card_pair hLdisj_ne])
    intro L hL
    rw [← hfull] at hL
    exact (Finset.mem_filter.mp hL).2
  have htdisj : cexTypeADNotNilpotent.linearSubdigraphType Ldisj = .typeD := by
    have hls : cexTypeADNotNilpotent.linearSign Ldisj = -1 := by
      rw [SignedDigraph.linearSign_eq_prod_arcs]
      have : Ldisj.arcs = ({(0, 1), (1, 0), (2, 3), (3, 2)} : Finset (Fin 4 × Fin 4)) := rfl
      rw [this, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      decide
    have hcd := h4_both Ldisj (by simp)
    rw [SignedDigraph.linearSubdigraphType, hls] at hcd ⊢
    simp only [show ¬ ((0 : ℤ) < -1) by decide, ↓reduceIte] at hcd ⊢
    by_cases hev : Even Ldisj.componentCount
    · simp only [hev, ↓reduceIte]
    · simp only [hev, ↓reduceIte] at hcd
      rcases hcd with h | h <;> cases h
  have htcyc : cexTypeADNotNilpotent.linearSubdigraphType Lcyc = .typeC := by
    have hls : cexTypeADNotNilpotent.linearSign Lcyc = 1 := by
      rw [SignedDigraph.linearSign_eq_prod_arcs]
      have : Lcyc.arcs = ({(0, 1), (1, 2), (2, 3), (3, 0)} : Finset (Fin 4 × Fin 4)) := rfl
      rw [this, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      decide
    have hcd := h4_both Lcyc (by simp)
    rw [SignedDigraph.linearSubdigraphType, hls] at hcd ⊢
    simp only [show (0 : ℤ) < 1 by decide, ↓reduceIte] at hcd ⊢
    by_cases hev : Even Lcyc.componentCount
    · simp only [hev, ↓reduceIte] at hcd
      rcases hcd with h | h <;> cases h
    · simp only [hev, ↓reduceIte]
  intro k hk1 hk4
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl
  · have hemp : cexTypeADNotNilpotent.linearSubdigraphs 1 = ∅ :=
      Finset.eq_empty_of_forall_notMem h1
    simp [hemp]
  · rw [h2_eq]
    have hL : (Finset.filter (fun L ↦ cexTypeADNotNilpotent.linearSubdigraphType L = .typeA ∨
        cexTypeADNotNilpotent.linearSubdigraphType L = .typeD) {L₁₂, L₃₄}) = {L₁₂} := by
      ext L; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, ht⟩
        · exact rfl
        · simp [ht₃₄] at ht
      · rintro rfl; exact ⟨Or.inl rfl, Or.inl ht₁₂⟩
    have hR : (Finset.filter (fun L ↦ cexTypeADNotNilpotent.linearSubdigraphType L = .typeB ∨
        cexTypeADNotNilpotent.linearSubdigraphType L = .typeC) {L₁₂, L₃₄}) = {L₃₄} := by
      ext L; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, ht⟩
        · simp [ht₁₂] at ht
        · exact rfl
      · rintro rfl; exact ⟨Or.inr rfl, Or.inr ht₃₄⟩
    rw [hL, hR, Finset.card_singleton, Finset.card_singleton]
  · have hemp : cexTypeADNotNilpotent.linearSubdigraphs 3 = ∅ :=
      Finset.eq_empty_of_forall_notMem h3
    simp [hemp]
  · rw [h4_eq]
    have hL : (Finset.filter (fun L ↦ cexTypeADNotNilpotent.linearSubdigraphType L = .typeA ∨
        cexTypeADNotNilpotent.linearSubdigraphType L = .typeD) {Ldisj, Lcyc}) = {Ldisj} := by
      ext L; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, ht⟩
        · exact rfl
        · simp [htcyc] at ht
      · rintro rfl; exact ⟨Or.inl rfl, Or.inr htdisj⟩
    have hR : (Finset.filter (fun L ↦ cexTypeADNotNilpotent.linearSubdigraphType L = .typeB ∨
        cexTypeADNotNilpotent.linearSubdigraphType L = .typeC) {Ldisj, Lcyc}) = {Lcyc} := by
      ext L; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, ht⟩
        · simp [htdisj] at ht
        · exact rfl
      · rintro rfl; exact ⟨Or.inr rfl, Or.inr htcyc⟩
    rw [hL, hR, Finset.card_singleton, Finset.card_singleton]

theorem typeAD_eq_BC_not_nilpotent :
    ¬ IsNilpotent (cexTypeADNotNilpotent.adjMatrix ℝ) ∧
    (cexTypeADNotNilpotent.adjMatrix ℝ).skewCharpolyCoeff 4 ≠ 0 := by
  have hchar := cexTypeADNotNilpotent_charpoly
  have hc4 : (cexTypeADNotNilpotent.adjMatrix ℝ).skewCharpolyCoeff 4 = -2 := by
    rw [Matrix.skewCharpolyCoeff_of_le _ (by decide), ← SignedDigraph.charpoly_def, hchar]
    simp [Polynomial.coeff_X_pow]
  refine ⟨fun hnil ↦ ?_, by rw [hc4]; norm_num⟩
  have hxn := (SignedDigraph.isNilpotent_iff_charpoly_eq_X_pow _).mp hnil
  rw [← SignedDigraph.charpoly_def, hchar] at hxn
  have h0 := congrArg (fun p : ℝ[X] ↦ p.coeff 0) hxn
  simp at h0

theorem cexNilpotentNotTypeAD_isNilpotent :
    IsNilpotent (cexNilpotentNotTypeAD.adjMatrix ℝ) := by
  have hnilZ : (cexNilpotentNotTypeAD.adjMatrix ℤ) ^ 4 = 0 := by decide
  refine ⟨4, ?_⟩
  have hM : cexNilpotentNotTypeAD.adjMatrix ℝ =
      (Int.castRingHom ℝ).mapMatrix (cexNilpotentNotTypeAD.adjMatrix ℤ) := rfl
  rw [hM, ← map_pow (Int.castRingHom ℝ).mapMatrix, hnilZ, map_zero]

theorem nilpotent_not_typeAD_eq_BC :
    IsNilpotent (cexNilpotentNotTypeAD.adjMatrix ℝ) ∧
    ¬ (∀ k : ℕ, 1 ≤ k → k ≤ 4 →
      ((cexNilpotentNotTypeAD.linearSubdigraphs k).filter (fun L ↦
        cexNilpotentNotTypeAD.linearSubdigraphType L = .typeA ∨
        cexNilpotentNotTypeAD.linearSubdigraphType L = .typeD)).card =
      ((cexNilpotentNotTypeAD.linearSubdigraphs k).filter (fun L ↦
        cexNilpotentNotTypeAD.linearSubdigraphType L = .typeB ∨
        cexNilpotentNotTypeAD.linearSubdigraphType L = .typeC)).card) := by
  classical
  refine ⟨cexNilpotentNotTypeAD_isNilpotent, fun h ↦ ?_⟩
  have h4 := h 4 (by decide) (by decide)
  let E6 : Finset (Fin 4 × Fin 4) := {(0, 1), (1, 0), (1, 2), (2, 3), (3, 0), (3, 2)}
  have harcs : ∀ e : Fin 4 × Fin 4,
      (cexNilpotentNotTypeAD.arcSign e.1 e.2).isSome = true → e ∈ E6 := by decide
  let Ldisj : LinearSubdigraph (Fin 4) := ⟨{(0, 1), (1, 0), (2, 3), (3, 2)}⟩
  let Lcyc : LinearSubdigraph (Fin 4) := ⟨{(0, 1), (1, 2), (2, 3), (3, 0)}⟩
  have hLdisj_mem : Ldisj ∈ cexNilpotentNotTypeAD.linearSubdigraphs 4 := by
    rw [SignedDigraph.mem_linearSubdigraphs_iff]
    refine ⟨fun e he ↦ ?_, isLinearArcSet_iff_bool.mpr (by decide), by decide⟩
    rw [SignedDigraph.digraph_adj]; revert e he; decide
  have hLcyc_mem : Lcyc ∈ cexNilpotentNotTypeAD.linearSubdigraphs 4 := by
    rw [SignedDigraph.mem_linearSubdigraphs_iff]
    refine ⟨fun e he ↦ ?_, isLinearArcSet_iff_bool.mpr (by decide), by decide⟩
    rw [SignedDigraph.digraph_adj]; revert e he; decide
  have h4_eq : cexNilpotentNotTypeAD.linearSubdigraphs 4 = {Ldisj, Lcyc} := by
    ext L
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hL ↦ ?_, ?_⟩
    · have hm := fin4_arcs_mem_powerset_of_subset harcs
        (SignedDigraph.mem_linearSubdigraphs_iff.mp hL)
      have hlist : E6.powerset.filter (fun A ↦ isLinearArcSetBool A && decide (A.card = 4)) =
          {{(0, 1), (1, 0), (2, 3), (3, 2)}, {(0, 1), (1, 2), (2, 3), (3, 0)}} := by decide
      rw [hlist, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h
      · exact Or.inl (LinearSubdigraph.ext h)
      · exact Or.inr (LinearSubdigraph.ext h)
    · rintro (rfl | rfl); exacts [hLdisj_mem, hLcyc_mem]
  have hls_disj : cexNilpotentNotTypeAD.linearSign Ldisj = -1 := by
    rw [SignedDigraph.linearSign_eq_prod_arcs]
    have : Ldisj.arcs = ({(0, 1), (1, 0), (2, 3), (3, 2)} : Finset (Fin 4 × Fin 4)) := rfl
    rw [this, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    decide
  have hls_cyc : cexNilpotentNotTypeAD.linearSign Lcyc = -1 := by
    rw [SignedDigraph.linearSign_eq_prod_arcs]
    have : Lcyc.arcs = ({(0, 1), (1, 2), (2, 3), (3, 0)} : Finset (Fin 4 × Fin 4)) := rfl
    rw [this, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    decide
  have had : ∀ L ∈ cexNilpotentNotTypeAD.linearSubdigraphs 4,
      cexNilpotentNotTypeAD.linearSubdigraphType L = .typeA ∨
      cexNilpotentNotTypeAD.linearSubdigraphType L = .typeD := by
    intro L hL
    have hls : cexNilpotentNotTypeAD.linearSign L = -1 := by
      rw [h4_eq, Finset.mem_insert, Finset.mem_singleton] at hL
      rcases hL with rfl | rfl; exacts [hls_disj, hls_cyc]
    dsimp [SignedDigraph.linearSubdigraphType]
    split_ifs with hev hpos
    · omega
    · exact Or.inr rfl
    · omega
    · exact Or.inl rfl
  have hL : (cexNilpotentNotTypeAD.linearSubdigraphs 4).filter (fun L ↦
      cexNilpotentNotTypeAD.linearSubdigraphType L = .typeA ∨
      cexNilpotentNotTypeAD.linearSubdigraphType L = .typeD) =
      cexNilpotentNotTypeAD.linearSubdigraphs 4 :=
    Finset.filter_true_of_mem had
  have hR : (cexNilpotentNotTypeAD.linearSubdigraphs 4).filter (fun L ↦
      cexNilpotentNotTypeAD.linearSubdigraphType L = .typeB ∨
      cexNilpotentNotTypeAD.linearSubdigraphType L = .typeC) = ∅ := by
    refine Finset.filter_false_of_mem fun L hL hbc ↦ ?_
    rcases had L hL with ha | hd <;> rcases hbc with hb | hc <;> simp_all
  rw [hL, hR, Finset.card_empty, h4_eq] at h4
  have hne : Ldisj ≠ Lcyc := fun h' ↦ by
    have : (1, 0) ∈ Ldisj.arcs := by simp [Ldisj]
    rw [h'] at this
    exact absurd this (by decide)
  rw [Finset.card_pair hne] at h4
  exact absurd h4 (by decide)

theorem cexZeroEnergyCounter_charpoly :
    cexZeroEnergyCounter.charpoly = Polynomial.X * (Polynomial.X ^ 2 + 1) := by
  let P : ℝ[X] := Polynomial.X ^ 3 + Polynomial.X
  have hP_eq : P = Polynomial.X * (Polynomial.X ^ 2 + 1) := by dsimp [P]; ring
  have hmon : P.Monic := by
    dsimp [P]
    refine (Polynomial.monic_X_pow 3).add_of_left ?_
    rw [Polynomial.degree_X, Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr (by decide)
  have hdegP : P.natDegree = 3 := by
    dsimp [P]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt, Polynomial.natDegree_X_pow]
    rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; decide
  have hM : cexZeroEnergyCounter.adjMatrix ℝ =
      (cexZeroEnergyCounter.adjMatrix ℤ).map (Int.castRingHom ℝ) :=
    (cexZeroEnergyCounter.adjMatrix_map (Int.castRingHom ℝ)).symm
  rw [← hP_eq]
  refine SignedDigraph.charpoly_eq_of_monic_of_skewCharpolyCoeff' (P := P)
    cexZeroEnergyCounter hmon (by rw [hdegP, Fintype.card_fin]) ?_
  intro k hk1 hkn
  rw [Fintype.card_fin] at hkn ⊢
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  have hP : ∀ m : ℕ, P.coeff m = if m = 3 ∨ m = 1 then 1 else 0 := by
    intro m; dsimp only [P]
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X]
    rcases m with _ | _ | _ | _ | m <;> norm_num
  rw [hP (3 - k)]
  have hcoeffZ : (cexZeroEnergyCounter.adjMatrix ℝ).skewCharpolyCoeff k =
      ((cexZeroEnergyCounter.adjMatrix ℤ).skewCharpolyCoeff k : ℝ) := by
    have hkn' : k ≤ Fintype.card (Fin 3) := by simpa using hkn
    rw [Matrix.skewCharpolyCoeff_eq_sum_minors _ hkn',
      Matrix.skewCharpolyCoeff_eq_sum_minors _ hkn']
    push_cast
    refine congrArg (fun x : ℝ ↦ (-1 : ℝ) ^ k * x) (Finset.sum_congr rfl fun s _ ↦ ?_)
    have hsub : (cexZeroEnergyCounter.adjMatrix ℝ).submatrix (fun i : s ↦ i.1) (fun i : s ↦ i.1) =
        ((Int.castRingHom ℝ).mapMatrix
          ((cexZeroEnergyCounter.adjMatrix ℤ).submatrix (fun i : s ↦ i.1) (fun i : s ↦ i.1))) :=
      by ext i j; simp [hM]
    rw [hsub]
    simp
  rw [hcoeffZ]
  rcases hk_cases with rfl | rfl | rfl
  · have hz : (cexZeroEnergyCounter.adjMatrix ℤ).skewCharpolyCoeff 1 = 0 := by
      rw [Matrix.skewCharpolyCoeff_eq_sum_minors _ (by decide)]; decide
    rw [hz]; norm_num
  · have hz : (cexZeroEnergyCounter.adjMatrix ℤ).skewCharpolyCoeff 2 = 1 := by
      rw [Matrix.skewCharpolyCoeff_eq_sum_minors _ (by decide)]; decide
    rw [hz]; norm_num
  · have hz : (cexZeroEnergyCounter.adjMatrix ℤ).skewCharpolyCoeff 3 = 0 := by
      rw [Matrix.skewCharpolyCoeff_eq_sum_minors _ (by decide)]; decide
    rw [hz]; norm_num

theorem zeroEnergy_not_acyclic_skew_or_typeEq :
    cexZeroEnergyCounter.energy = 0 ∧
    ¬ cexZeroEnergyCounter.IsAcyclic ∧
    ¬ cexZeroEnergyCounter.IsSkewSymmetric ∧
    ¬ (∀ k : ℕ, 1 ≤ k → k ≤ 3 →
        ((cexZeroEnergyCounter.linearSubdigraphs k).filter (fun L ↦
          cexZeroEnergyCounter.linearSubdigraphType L = .typeA ∨
          cexZeroEnergyCounter.linearSubdigraphType L = .typeB)).card =
        ((cexZeroEnergyCounter.linearSubdigraphs k).filter (fun L ↦
          cexZeroEnergyCounter.linearSubdigraphType L = .typeC ∨
          cexZeroEnergyCounter.linearSubdigraphType L = .typeD)).card) := by
  have he : cexZeroEnergyCounter.energy = 0 := by
    have hfac : (Polynomial.X ^ 2 + 1 : ℂ[X]) =
        (Polynomial.X - Polynomial.C Complex.I) * (Polynomial.X - Polynomial.C (-Complex.I)) := by
      rw [map_neg, sub_neg_eq_add]
      have hsq : Polynomial.C Complex.I * Polynomial.C Complex.I = (-1 : ℂ[X]) := by
        rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
      calc (Polynomial.X ^ 2 + 1 : ℂ[X])
        _ = Polynomial.X ^ 2 - Polynomial.C Complex.I * Polynomial.C Complex.I := by
            rw [hsq, sub_neg_eq_add]
        _ = (Polynomial.X - Polynomial.C Complex.I) * (Polynomial.X + Polynomial.C Complex.I) := by
            ring
    have hroots : (Polynomial.X ^ 2 + 1 : ℂ[X]).roots = Complex.I ::ₘ {-Complex.I} := by
      rw [hfac, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
      simp only [Multiset.singleton_add]
    have h1 : Polynomial.map (algebraMap ℝ ℂ) Polynomial.X = Polynomial.X := by simp
    have h2 : Polynomial.map (algebraMap ℝ ℂ) (Polynomial.X ^ 2 + 1) = Polynomial.X ^ 2 + 1 := by
      simp
    have hne : (Polynomial.X ^ 2 + 1 : ℂ[X]) ≠ 0 := by
      simpa using (Polynomial.monic_X_pow_add_C (1 : ℂ) (by decide)).ne_zero
    rw [SignedDigraph.energy_def, matrixEnergy_def, ← SignedDigraph.charpoly_def,
      cexZeroEnergyCounter_charpoly, Polynomial.map_mul, h1, h2,
      polyRealPartEnergy_mul Polynomial.X_ne_zero hne]
    have hx : polyRealPartEnergy Polynomial.X = 0 := by
      simpa using polyRealPartEnergy_X_pow 1
    rw [hx, zero_add, polyRealPartEnergy_def, hroots]
    simp
  have hnacyc : ¬ cexZeroEnergyCounter.IsAcyclic := by
    intro h
    have h1 : cexZeroEnergyCounter.digraph.Adj 0 1 := by
      rw [SignedDigraph.digraph_adj]; decide
    have h2 : cexZeroEnergyCounter.digraph.Adj 1 0 := by
      rw [SignedDigraph.digraph_adj]; decide
    exact h 0 (Relation.TransGen.tail (Relation.TransGen.single h1) h2)
  have hnskew : ¬ cexZeroEnergyCounter.IsSkewSymmetric := by
    intro h
    have hs := congrFun
      (congrFun (SignedDigraph.isSkewSymmetric_iff_transpose_eq_neg_real.mp h) 2) 0
    simp [SignedDigraph.adjMatrix_apply] at hs
  have hntype : ¬ (∀ k : ℕ, 1 ≤ k → k ≤ 3 →
      ((cexZeroEnergyCounter.linearSubdigraphs k).filter (fun L ↦
        cexZeroEnergyCounter.linearSubdigraphType L = .typeA ∨
        cexZeroEnergyCounter.linearSubdigraphType L = .typeB)).card =
      ((cexZeroEnergyCounter.linearSubdigraphs k).filter (fun L ↦
        cexZeroEnergyCounter.linearSubdigraphType L = .typeC ∨
        cexZeroEnergyCounter.linearSubdigraphType L = .typeD)).card) := by
    intro h
    have hnil := (SignedDigraph.isNilpotent_iff_isAcyclic_or_typeAB_eq_CD
      cexZeroEnergyCounter).mpr (Or.inr h)
    have hchar := (SignedDigraph.isNilpotent_iff_charpoly_eq_X_pow
      (cexZeroEnergyCounter.adjMatrix ℝ)).mp hnil
    rw [← SignedDigraph.charpoly_def, cexZeroEnergyCounter_charpoly] at hchar
    have h1 := congrArg (fun p : ℝ[X] ↦ p.coeff 1) hchar
    simp [Polynomial.coeff_X_pow] at h1
  exact ⟨he, hnacyc, hnskew, hntype⟩

end Counterexamples

end NilpotentAndZeroEnergy

end Papers.arxiv_1309_6266
