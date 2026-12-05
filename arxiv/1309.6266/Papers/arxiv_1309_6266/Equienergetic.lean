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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Papers.arxiv_1309_6266.CycleEnergies
public import Papers.arxiv_1309_6266.SchurKronecker

import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Equienergetic Signed Digraphs and Excluded Energy Values

This module formalizes Section 6 of S. Pirzada and Mushtaq A. Bhat, *Energy of signed digraphs*
(`arXiv:1309.6266v1`), under standard Lean axioms.

## Main declarations

- **Spectrum of `\overleftrightarrow{K_2}` and Theorem 6.1**:
  `completeTwo_toSymm_charpoly`, `completeTwo_toSymm_eigenvalues`,
  `SignedDigraph.eigenvalues_cartesianProd_completeTwo`,
  `SignedDigraph.energy_cartesianProd_completeTwo`.
- **Non-cospectral equienergetic families (Corollary 6.2, Example 6.3, Corollary 6.4)**:
  `SignedDigraph.negCycle_posCycle_cartesianProd_completeTwo_equienergetic_noncospectral`,
  `SignedDigraph.negCycle_eigenvalues_eq_map_neg_posCycle`,
  `SignedDigraph.negCycle_posCycle_odd_equienergetic_noncospectral`,
  `SignedDigraph.exists_equienergetic_noncospectral_balanced_nonBalanced`,
  `SignedDigraph.count_one_eigenvalues_unicyclicTailCycle_cartesianProd_completeTwo`,
  `SignedDigraph.unicyclicTailCycle_three_four_equienergetic_noncospectral`.
- **Kronecker–Cartesian energy formula and skew-symmetric scope (Corollary 6.5)**:
  `SignedDigraph.eigenvalues_kroneckerProd_eq_bind`, `SignedDigraph.skewStar_eigenvalues`,
  `SignedDigraph.energy_kronecker_skewSymm_cartesian_completeTwo`,
  `SignedDigraph.energy_kronecker_skewStar_cartesian_completeTwo`,
  `cexCor65Sidigraph`, `cexCor65Sidigraph_kronecker_skewComplete_four_energy_gt`.
- **Excluded energy values (Theorems 6.6 and 6.7)**:
  `exists_isIntegral_int_half_matrixEnergy`,
  `matrixEnergy_int_zero_trace_ne_two_pow_odd_rpow`,
  `matrixEnergy_int_zero_trace_ne_nonintegral_rat_rpow`,
  `SignedDigraph.energy_ne_two_pow_odd_rpow`,
  `SignedDigraph.energy_ne_nonintegral_rat_rpow`.

## Source correspondence

- Section 6 (`arXiv:1309.6266v1`, lines 513–545): Theorem 6.1, Corollary 6.2, Example 6.3,
  Corollary 6.4, Corollary 6.5, Theorem 6.6 `(I)`–`(II)`, and Theorem 6.7 `(I)`–`(II)`.
  (Figure 2 in Section 6 is formalized in `Papers/arxiv-1309.6266/ZeroEnergyExamples.lean`.)

## Formalization Notes

- Corollary 6.5 relies on the eigenvalue list `0^{m-2}, ± i √(m - 1)` of the skew-symmetric star
  `skewStar m` (`{\bf S}_m` from Example 2.4). For an arbitrary skew-symmetric sidigraph `T` of
  order `m`, `energy_kronecker_skewSymm_cartesian_completeTwo` gives `2 n m` under the sharp bound
  `|Im z * Im w| ≤ 1`, whereas `cexCor65Sidigraph` paired with `skewComplete 4` (`n = m = 4`)
  satisfies `|Im z| ≤ 1 / √(4 - 1)` for all eigenvalues `z` of `cexCor65Sidigraph` yet has
  `E((cexCor65Sidigraph ⊗ skewComplete 4) × \overleftrightarrow{K_2}) > 32 = 2 · 4 · 4`.
-/

public section

open scoped Polynomial Matrix

namespace Papers.arxiv_1309_6266

/-! ### 1. Spectrum of `\overleftrightarrow{K_2}` and Theorem 6.1 -/

section CompleteTwoAndTheorem61

private theorem completeTwo_toSymm_sign (i j : Fin 2) :
    SignedSimpleGraph.completeTwo.toSymmSignedDigraph.sign i j = if i = j then 0 else 1 := by
  classical
  rw [SignedSimpleGraph.toSymmSignedDigraph_sign]
  have hgraph : SignedSimpleGraph.completeTwo.graph = ⊤ := rfl
  have hsign : ∀ e : Sym2 (Fin 2), SignedSimpleGraph.completeTwo.sign e = .pos := fun _ ↦ rfl
  have hsint : ∀ e : Sym2 (Fin 2), SignedSimpleGraph.completeTwo.signInt e = 1 := fun e ↦ by
    rw [SignedSimpleGraph.signInt_def, hsign e]
  rw [hsint]
  by_cases hij : i = j
  · subst hij; simp
  · have hadj : SignedSimpleGraph.completeTwo.graph.Adj i j := by rw [hgraph]; simp [hij]
    simp [hij, hadj]

/-- Characteristic polynomial of `\overleftrightarrow{K_2}`: `x^2 - 1`. -/
theorem completeTwo_toSymm_charpoly :
    SignedSimpleGraph.completeTwo.toSymmSignedDigraph.charpoly = Polynomial.X ^ 2 - 1 := by
  rw [SignedDigraph.charpoly_def, Matrix.charpoly, Matrix.det_fin_two]
  have h00 : SignedSimpleGraph.completeTwo.toSymmSignedDigraph.adjMatrix ℝ 0 0 = 0 := by
    rw [SignedDigraph.adjMatrix_apply, completeTwo_toSymm_sign]; norm_num
  have h11 : SignedSimpleGraph.completeTwo.toSymmSignedDigraph.adjMatrix ℝ 1 1 = 0 := by
    rw [SignedDigraph.adjMatrix_apply, completeTwo_toSymm_sign]; norm_num
  have h01 : SignedSimpleGraph.completeTwo.toSymmSignedDigraph.adjMatrix ℝ 0 1 = 1 := by
    rw [SignedDigraph.adjMatrix_apply, completeTwo_toSymm_sign]; norm_num
  have h10 : SignedSimpleGraph.completeTwo.toSymmSignedDigraph.adjMatrix ℝ 1 0 = 1 := by
    rw [SignedDigraph.adjMatrix_apply, completeTwo_toSymm_sign]; norm_num
  have hc00 : Matrix.charmatrix
      (SignedSimpleGraph.completeTwo.toSymmSignedDigraph.adjMatrix ℝ) 0 0 = Polynomial.X := by
    rw [Matrix.charmatrix_apply_eq, h00, map_zero, sub_zero]
  have hc11 : Matrix.charmatrix
      (SignedSimpleGraph.completeTwo.toSymmSignedDigraph.adjMatrix ℝ) 1 1 = Polynomial.X := by
    rw [Matrix.charmatrix_apply_eq, h11, map_zero, sub_zero]
  have hc01 : Matrix.charmatrix
      (SignedSimpleGraph.completeTwo.toSymmSignedDigraph.adjMatrix ℝ) 0 1 = -1 := by
    rw [Matrix.charmatrix_apply_ne _ _ _ (by decide), h01, map_one]
  have hc10 : Matrix.charmatrix
      (SignedSimpleGraph.completeTwo.toSymmSignedDigraph.adjMatrix ℝ) 1 0 = -1 := by
    rw [Matrix.charmatrix_apply_ne _ _ _ (by decide), h10, map_one]
  rw [hc00, hc11, hc01, hc10]
  ring

/-- Eigenvalue multiset of `\overleftrightarrow{K_2}`: `{1, -1}`. -/
theorem completeTwo_toSymm_eigenvalues :
    SignedSimpleGraph.completeTwo.toSymmSignedDigraph.eigenvalues = (1 : ℂ) ::ₘ {-1} := by
  rw [SignedDigraph.eigenvalues_def, completeTwo_toSymm_charpoly, Polynomial.map_sub,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  have hfac : (Polynomial.X ^ 2 - 1 : ℂ[X]) =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C (-1)) := by
    rw [map_one, map_neg, map_one]
    ring
  have hne1 : (Polynomial.X - Polynomial.C (1 : ℂ)) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
  have hne2 : (Polynomial.X - Polynomial.C (-1 : ℂ)) ≠ 0 := Polynomial.X_sub_C_ne_zero (-1)
  rw [hfac, Polynomial.roots_mul (mul_ne_zero hne1 hne2), Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, Multiset.singleton_add]

namespace SignedDigraph

/-- Eigenvalue multiset of `S × \overleftrightarrow{K_2}`: every eigenvalue `z` of `S` contributes
`z + 1` and `z - 1`. -/
theorem eigenvalues_cartesianProd_completeTwo {V : Type*} [Fintype V] [DecidableEq V]
    (S : SignedDigraph V) :
    (S.cartesianProd SignedSimpleGraph.completeTwo.toSymmSignedDigraph).eigenvalues =
      S.eigenvalues.map (· + 1) + S.eigenvalues.map (· - 1) := by
  obtain ⟨z₁, z₂, hz₁, hz₂, hprod⟩ := eigenvalues_cartesianProd_of_isLoopless_right S
    SignedSimpleGraph.completeTwo.isLoopless_toSymmSignedDigraph
  rw [completeTwo_toSymm_eigenvalues] at hz₂
  have huniv : (Finset.univ : Finset (V × Fin 2)).val =
      (Finset.univ : Finset V).val.bind
        (fun x ↦ (Finset.univ : Finset (Fin 2)).val.map (Prod.mk x)) := by
    rw [← Finset.univ_product_univ, Finset.product_val]; rfl
  rw [hprod, huniv, Multiset.map_bind]
  have hinner : ∀ x : V,
      ((Finset.univ : Finset (Fin 2)).val.map (Prod.mk x)).map (fun u ↦ z₁ u.1 + z₂ u.2) =
        {z₁ x + 1} + {z₁ x - 1} := by
    intro x
    calc
      ((Finset.univ : Finset (Fin 2)).val.map (Prod.mk x)).map (fun u ↦ z₁ u.1 + z₂ u.2)
          = ((Finset.univ : Finset (Fin 2)).val.map z₂).map (fun w ↦ z₁ x + w) := by
            rw [Multiset.map_map, Multiset.map_map]; rfl
      _ = ((1 : ℂ) ::ₘ {-1}).map (fun w ↦ z₁ x + w) := by rw [hz₂]
      _ = {z₁ x + 1} + {z₁ x - 1} := by
            simp [sub_eq_add_neg, Multiset.singleton_add]
  have hbind : ((Finset.univ : Finset V).val.bind fun x ↦
      ((Finset.univ : Finset (Fin 2)).val.map (Prod.mk x)).map (fun u ↦ z₁ u.1 + z₂ u.2)) =
      ((Finset.univ : Finset V).val.map z₁).map (· + 1) +
        ((Finset.univ : Finset V).val.map z₁).map (· - 1) := by
    simp_rw [hinner, Multiset.bind_add, Multiset.bind_singleton, Multiset.map_map]
    rfl
  rw [hbind, hz₁]

private theorem energy_cartesianProd_completeTwo_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (S : SignedDigraph V) :
    (S.cartesianProd SignedSimpleGraph.completeTwo.toSymmSignedDigraph).energy =
      (S.eigenvalues.map fun z : ℂ ↦ |z.re + 1| + |z.re - 1|).sum := by
  rw [energy_eq_sum_abs_re, eigenvalues_cartesianProd_completeTwo, Multiset.map_add,
    Multiset.sum_add, Multiset.map_map, Multiset.map_map, ← Multiset.sum_map_add]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun z _ ↦ ?_)
  simp

/-- **Theorem 6.1**: If every eigenvalue `z` of a finite sidigraph `S` of order `n` satisfies
`|Re z| ≤ 1`, then `E(S × \overleftrightarrow{K_2}) = 2 n`. -/
theorem energy_cartesianProd_completeTwo {V : Type*} [Fintype V] [DecidableEq V]
    (S : SignedDigraph V) (hRe : ∀ z ∈ S.eigenvalues, |z.re| ≤ 1) :
    (S.cartesianProd SignedSimpleGraph.completeTwo.toSymmSignedDigraph).energy =
      2 * (Fintype.card V : ℝ) := by
  rw [energy_cartesianProd_completeTwo_eq_sum]
  let posM := S.eigenvalues.filter fun z : ℂ ↦ 0 ≤ z.re
  let negM := S.eigenvalues.filter fun z : ℂ ↦ ¬ 0 ≤ z.re
  have hsplit : posM + negM = S.eigenvalues := Multiset.filter_add_not _ S.eigenvalues
  rw [← hsplit, Multiset.map_add, Multiset.sum_add]
  have hpos : (posM.map fun z : ℂ ↦ |z.re + 1| + |z.re - 1|).sum = 2 * (posM.card : ℝ) := by
    have hcongr : posM.map (fun z : ℂ ↦ |z.re + 1| + |z.re - 1|) =
        Multiset.replicate posM.card (2 : ℝ) := by
      rw [← Multiset.map_const']
      refine Multiset.map_congr rfl fun z hz ↦ ?_
      have hz_mem : z ∈ S.eigenvalues := (Multiset.mem_filter.mp hz).1
      have hz_nn : 0 ≤ z.re := (Multiset.mem_filter.mp hz).2
      have hz_le : z.re ≤ 1 := (abs_le.mp (hRe z hz_mem)).2
      rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
      ring
    rw [hcongr, Multiset.sum_replicate, nsmul_eq_mul, mul_comm]
  have hneg : (negM.map fun z : ℂ ↦ |z.re + 1| + |z.re - 1|).sum = 2 * (negM.card : ℝ) := by
    have hcongr : negM.map (fun z : ℂ ↦ |z.re + 1| + |z.re - 1|) =
        Multiset.replicate negM.card (2 : ℝ) := by
      rw [← Multiset.map_const']
      refine Multiset.map_congr rfl fun z hz ↦ ?_
      have hz_mem : z ∈ S.eigenvalues := (Multiset.mem_filter.mp hz).1
      have hz_lt : z.re < 0 := lt_of_not_ge (Multiset.mem_filter.mp hz).2
      have hz_ge : -1 ≤ z.re := (abs_le.mp (hRe z hz_mem)).1
      rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
      ring
    rw [hcongr, Multiset.sum_replicate, nsmul_eq_mul, mul_comm]
  have hcard : posM.card + negM.card = Fintype.card V := by
    rw [← Multiset.card_add, hsplit, S.card_eigenvalues]
  rw [hpos, hneg, ← mul_add, ← Nat.cast_add, hcard]

/-- General lower bound `2 n ≤ E(S × \overleftrightarrow{K_2})`, valid for every finite sidigraph.
-/
theorem two_mul_card_le_energy_cartesianProd_completeTwo {V : Type*} [Fintype V] [DecidableEq V]
    (S : SignedDigraph V) :
    2 * (Fintype.card V : ℝ) ≤
      (S.cartesianProd SignedSimpleGraph.completeTwo.toSymmSignedDigraph).energy := by
  rw [energy_cartesianProd_completeTwo_eq_sum, ← S.card_eigenvalues]
  have hle : ∀ x ∈ S.eigenvalues.map (fun z : ℂ ↦ |z.re + 1| + |z.re - 1|), (2 : ℝ) ≤ x := by
    intro x hx
    rcases Multiset.mem_map.mp hx with ⟨z, _, rfl⟩
    rcases abs_cases (z.re + 1) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases (z.re - 1) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith
  have hsum := Multiset.card_nsmul_le_sum hle
  simpa [Multiset.card_map, nsmul_eq_mul, mul_comm] using hsum

/-- Strict inequality `2 n < E(S × \overleftrightarrow{K_2})` whenever some eigenvalue `z` of `S`
satisfies `1 < |Re z|`. -/
theorem two_mul_card_lt_energy_cartesianProd_completeTwo_of_exists_one_lt_abs_re
    {V : Type*} [Fintype V] [DecidableEq V] (S : SignedDigraph V)
    (hex : ∃ z ∈ S.eigenvalues, 1 < |z.re|) :
    2 * (Fintype.card V : ℝ) <
      (S.cartesianProd SignedSimpleGraph.completeTwo.toSymmSignedDigraph).energy := by
  rcases hex with ⟨z₀, hz₀, hgt⟩
  obtain ⟨M', hM'⟩ := Multiset.exists_cons_of_mem hz₀
  rw [energy_cartesianProd_completeTwo_eq_sum, ← S.card_eigenvalues, hM', Multiset.card_cons,
    Multiset.map_cons, Multiset.sum_cons, Nat.cast_add, Nat.cast_one]
  have hz₀_gt : 2 < |z₀.re + 1| + |z₀.re - 1| := by
    rcases abs_cases z₀.re with ⟨h0, _⟩ | ⟨h0, _⟩ <;>
      rcases abs_cases (z₀.re + 1) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases (z₀.re - 1) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith
  have hrest_le : ∀ x ∈ M'.map (fun z : ℂ ↦ |z.re + 1| + |z.re - 1|), (2 : ℝ) ≤ x := by
    intro x hx
    rcases Multiset.mem_map.mp hx with ⟨z, _, rfl⟩
    rcases abs_cases (z.re + 1) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases (z.re - 1) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith
  have hsum := Multiset.card_nsmul_le_sum hrest_le
  rw [Multiset.card_map, nsmul_eq_mul] at hsum
  linarith

end SignedDigraph

end CompleteTwoAndTheorem61

/-! ### 2. Equienergetic Families: Corollary 6.2, Example 6.3, and Corollary 6.4 -/

section EquienergeticFamilies

namespace SignedDigraph

private theorem IsCycleBalanced.of_arcSign_comp {V₁ V₂ : Type*}
    {S₁ : SignedDigraph V₁} {S₂ : SignedDigraph V₂} {f : V₁ → V₂}
    (hf : Function.Injective f)
    (harc : ∀ u v : V₁, S₂.arcSign (f u) (f v) = S₁.arcSign u v)
    (hbal : S₂.IsCycleBalanced) : S₁.IsCycleBalanced := by
  rw [isCycleBalanced_def] at hbal ⊢
  intro C hC
  rcases isDirectedCycle'_iff_forall.mp hC with ⟨hne, hnd, hadj⟩
  let C' : List V₂ := C.map f
  have hne' : C' ≠ [] := by simp [C', hne]
  have hnd' : C'.Nodup := hnd.map hf
  have hC' : S₂.IsDirectedCycle' C' := by
    rw [isDirectedCycle'_iff_forall]
    refine ⟨hne', hnd', fun i hi ↦ ?_⟩
    have hiC : i < C.length := by simpa [C'] using hi
    have hlen : C'.length = C.length := List.length_map f
    have h1 : C'[i] = f C[i] := List.getElem_map f
    have h2 : C'[(i + 1) % C'.length]'(Nat.mod_lt _ (by omega)) =
        f (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))) := by
      simp [C', hlen]
    rw [h1, h2, digraph_adj, harc, ← digraph_adj]
    exact hadj i hiC
  have hprod : S₂.cycleSignList C' = S₁.cycleSignList C := by
    rw [cycleSignList_eq_prod_fin, cycleSignList_eq_prod_fin]
    have hlen : C'.length = C.length := List.length_map f
    refine Finset.prod_nbij (fun i : Fin C'.length ↦ ⟨i.1, hlen ▸ i.2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ _ i₂ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j _ ↦ ⟨⟨j.1, hlen.symm ▸ j.2⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ ↦ ?_)
    simp [C', hlen, sign_def, harc]
  exact hprod.symm.trans (hbal C' hC')

private theorem cartesianProd_arcSign_snd_eq_of_isLoopless_right {V W : Type*}
    [DecidableEq V] [DecidableEq W] (S₁ : SignedDigraph V) {S₂ : SignedDigraph W}
    (h₂ : S₂.IsLoopless) (u₁ u₂ : V) (w : W) :
    (S₁.cartesianProd S₂).arcSign (u₁, w) (u₂, w) = S₁.arcSign u₁ u₂ := by
  have hn2 : S₂.arcSign w w = none :=
    arcSignInt_eq_zero_iff.mp (sign_eq_zero_iff.mpr (isLoopless_iff.mp h₂ w))
  let lhs := (if (u₁, w).1 = (u₂, w).1 ∧ (u₁, w).2 = (u₂, w).2 then
    match S₁.arcSign (u₁, w).1 (u₂, w).1, S₂.arcSign (u₁, w).2 (u₂, w).2 with
    | some s, none => some s | none, some s => some s | _, _ => none
    else if (u₁, w).2 = (u₂, w).2 then S₁.arcSign (u₁, w).1 (u₂, w).1
    else if (u₁, w).1 = (u₂, w).1 then S₂.arcSign (u₁, w).2 (u₂, w).2
    else none)
  change lhs = S₁.arcSign u₁ u₂
  dsimp only [lhs]
  by_cases hu : u₁ = u₂
  · subst hu
    simp only [and_self, ↓reduceIte, hn2]
    rcases S₁.arcSign u₁ u₁ with _ | s <;> rfl
  · simp [hu]

/-- Every positive directed cycle `C_n` is cycle balanced. -/
theorem posCycle_isCycleBalanced (n : ℕ) : (posCycle n).IsCycleBalanced := by
  rw [isCycleBalanced_iff_isCospectral_toUnsigned, isCospectral_def]
  have hto : (posCycle n).toUnsigned = posCycle n := SignedDigraph.ext <| funext fun i ↦
    funext fun j ↦ by
      rw [toUnsigned_arcSign, posCycle_arcSign]
      split_ifs <;> rfl
  rw [hto]

/-- For `n ≥ 1`, the negative directed cycle `{\bf C}_n` is not cycle balanced. -/
theorem negCycle_not_isCycleBalanced {n : ℕ} (hn : 1 ≤ n) : ¬ (negCycle n).IsCycleBalanced := by
  rw [isCycleBalanced_iff_isCospectral_toUnsigned, isCospectral_def]
  have hto : (negCycle n).toUnsigned = posCycle n := SignedDigraph.ext <| funext fun i ↦
    funext fun j ↦ by
      rw [toUnsigned_arcSign, negCycle_arcSign, posCycle_arcSign]
      split_ifs <;> rfl
  rw [hto, negCycle_charpoly hn, posCycle_charpoly hn]
  intro hEq
  have h0 := congrArg (Polynomial.eval 0) hEq
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one, zero_pow (by omega : n ≠ 0)] at h0
  norm_num at h0

/-- For `1 ≤ l ≤ n`, `P_n^l` (`unicyclicTailCycle n l`) is not cycle balanced. -/
theorem unicyclicTailCycle_not_isCycleBalanced {n l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n) :
    ¬ (unicyclicTailCycle n l).IsCycleBalanced := by
  intro hbal
  let emb : Fin l → Fin n := fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 hln⟩
  have hemb_inj : Function.Injective emb := fun i j h ↦ Fin.ext (Fin.mk.inj h)
  have harc : ∀ i j : Fin l,
      (unicyclicTailCycle n l).arcSign (emb i) (emb j) = (negCycle l).arcSign i j := by
    intro i j
    rw [unicyclicTailCycle_arcSign, negCycle_arcSign]
    have hi : (emb i).1 < l := i.2
    have hj : (emb j).1 < l := j.2
    have hei : (emb i).1 = i.1 := rfl
    have hej : (emb j).1 = j.1 := rfl
    rw [hei, hej]
    by_cases hmod : (i.1 + 1) % l = j.1
    · simp [i.2, j.2, hmod]
    · simp [hmod, not_le_of_gt i.2]
  exact negCycle_not_isCycleBalanced hl1 (IsCycleBalanced.of_arcSign_comp hemb_inj harc hbal)

private theorem abs_re_le_one_of_posCycle {n : ℕ} (hn : 1 ≤ n) :
    ∀ z ∈ (posCycle n).eigenvalues, |z.re| ≤ 1 := by
  intro z hz
  rw [posCycle_eigenvalues hn] at hz
  rcases Multiset.mem_map.mp hz with ⟨j, _, rfl⟩
  have harg : (2 * (j : ℂ) * Real.pi * Complex.I / n) =
      ((2 * j * Real.pi / n : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
    Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
    mul_one, sub_zero, add_zero]
  exact Real.abs_cos_le_one _

private theorem abs_re_le_one_of_negCycle {n : ℕ} (hn : 1 ≤ n) :
    ∀ z ∈ (negCycle n).eigenvalues, |z.re| ≤ 1 := by
  intro z hz
  rw [negCycle_eigenvalues hn] at hz
  rcases Multiset.mem_map.mp hz with ⟨j, _, rfl⟩
  have harg : ((2 * (j : ℂ) + 1) * Real.pi * Complex.I / n) =
      (((2 * j + 1) * Real.pi / n : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
    Complex.sin_ofReal_re, Complex.I_re, mul_zero, Complex.sin_ofReal_im, Complex.I_im,
    mul_one, sub_zero, add_zero]
  exact Real.abs_cos_le_one _

/-- `(1 : ℂ)` is an eigenvalue of `C_n` (`posCycle n`) for every `n ≥ 1`. -/
theorem one_mem_posCycle_eigenvalues {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℂ) ∈ (posCycle n).eigenvalues := by
  rw [eigenvalues_def, posCycle_charpoly hn, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one, ← Polynomial.C_1,
    Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero (by omega) (1 : ℂ)),
    Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, one_pow, sub_self]

/-- `(1 : ℂ)` is never an eigenvalue of `{\bf C}_n` (`negCycle n`) for `n ≥ 1`. -/
theorem one_notMem_negCycle_eigenvalues {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℂ) ∉ (negCycle n).eigenvalues := by
  rw [eigenvalues_def, negCycle_charpoly hn, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one]
  intro hmem
  have hroot := Polynomial.isRoot_of_mem_roots hmem
  rw [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one, one_pow] at hroot
  norm_num at hroot

/-- **Corollary 6.2 (energy of `{\bf C}_n × \overleftrightarrow{K_2}`)**: for `n ≥ 2` (and `n ≥ 1`),
`E({\bf C}_n × \overleftrightarrow{K_2}) = 2 n`. -/
theorem energy_negCycle_cartesianProd_completeTwo {n : ℕ} (hn : 1 ≤ n) :
    ((negCycle n).cartesianProd SignedSimpleGraph.completeTwo.toSymmSignedDigraph).energy =
      2 * (n : ℝ) := by
  simpa [Fintype.card_fin] using
    energy_cartesianProd_completeTwo (negCycle n) (abs_re_le_one_of_negCycle hn)

/-- **Corollary 6.2 (energy of `C_n × \overleftrightarrow{K_2}`)**: for `n ≥ 2` (and `n ≥ 1`),
`E(C_n × \overleftrightarrow{K_2}) = 2 n`. -/
theorem energy_posCycle_cartesianProd_completeTwo {n : ℕ} (hn : 1 ≤ n) :
    ((posCycle n).cartesianProd SignedSimpleGraph.completeTwo.toSymmSignedDigraph).energy =
      2 * (n : ℝ) := by
  simpa [Fintype.card_fin] using
    energy_cartesianProd_completeTwo (posCycle n) (abs_re_le_one_of_posCycle hn)

/-- `2` belongs to the spectrum of `C_n × \overleftrightarrow{K_2}` for `n ≥ 1`. -/
theorem two_mem_posCycle_cartesianProd_completeTwo_eigenvalues {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℂ) ∈ ((posCycle n).cartesianProd
      SignedSimpleGraph.completeTwo.toSymmSignedDigraph).eigenvalues := by
  rw [eigenvalues_cartesianProd_completeTwo, Multiset.mem_add]
  refine Or.inl (Multiset.mem_map.mpr ⟨1, one_mem_posCycle_eigenvalues hn, by norm_num⟩)

/-- `2` does not belong to the spectrum of `{\bf C}_n × \overleftrightarrow{K_2}` for `n ≥ 1`. -/
theorem two_notMem_negCycle_cartesianProd_completeTwo_eigenvalues {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℂ) ∉ ((negCycle n).cartesianProd
      SignedSimpleGraph.completeTwo.toSymmSignedDigraph).eigenvalues := by
  rw [eigenvalues_cartesianProd_completeTwo, Multiset.mem_add]
  rintro (h1 | h2)
  · rcases Multiset.mem_map.mp h1 with ⟨z, hz, hEq⟩
    have hz1 : z = 1 := by linear_combination hEq
    subst hz1
    exact one_notMem_negCycle_eigenvalues hn hz
  · rcases Multiset.mem_map.mp h2 with ⟨z, hz, hEq⟩
    have hz3 : z = 3 := by linear_combination hEq
    subst hz3
    have hre := abs_re_le_one_of_negCycle hn 3 hz
    norm_num at hre

/-- `C_n × \overleftrightarrow{K_2}` is cycle balanced for every `n : ℕ`. -/
theorem posCycle_cartesianProd_completeTwo_isCycleBalanced (n : ℕ) :
    ((posCycle n).cartesianProd
      SignedSimpleGraph.completeTwo.toSymmSignedDigraph).IsCycleBalanced := by
  rw [isCycleBalanced_iff_isCospectral_toUnsigned, isCospectral_def]
  have hto : ((posCycle n).cartesianProd
      SignedSimpleGraph.completeTwo.toSymmSignedDigraph).toUnsigned =
      (posCycle n).cartesianProd SignedSimpleGraph.completeTwo.toSymmSignedDigraph :=
    SignedDigraph.ext <| funext fun ⟨u₁, v₁⟩ ↦ funext fun ⟨u₂, v₂⟩ ↦ by
      classical
      rw [toUnsigned_arcSign]
      let K₂ := SignedSimpleGraph.completeTwo.toSymmSignedDigraph
      have hn2 : K₂.arcSign v₁ v₁ = none :=
        arcSignInt_eq_zero_iff.mp (sign_eq_zero_iff.mpr (isLoopless_iff.mp
          SignedSimpleGraph.completeTwo.isLoopless_toSymmSignedDigraph v₁))
      have hp : ∀ a b : Fin n,
          ((posCycle n).arcSign a b).map (fun _ ↦ Graph.Sign.pos) = (posCycle n).arcSign a b := by
        intro a b; rw [posCycle_arcSign]; split_ifs <;> rfl
      have hk : ∀ a b : Fin 2,
          (K₂.arcSign a b).map (fun _ ↦ Graph.Sign.pos) = K₂.arcSign a b := by
        intro a b
        dsimp only [K₂]
        rw [SignedSimpleGraph.toSymmSignedDigraph_arcSign]
        have hs : SignedSimpleGraph.completeTwo.sign s(a, b) = .pos := rfl
        split_ifs <;> simp [hs]
      let raw := (if (u₁, v₁).1 = (u₂, v₂).1 ∧ (u₁, v₁).2 = (u₂, v₂).2 then
        match (posCycle n).arcSign (u₁, v₁).1 (u₂, v₂).1, K₂.arcSign (u₁, v₁).2 (u₂, v₂).2 with
        | some s, none => some s | none, some s => some s | _, _ => none
        else if (u₁, v₁).2 = (u₂, v₂).2 then (posCycle n).arcSign (u₁, v₁).1 (u₂, v₂).1
        else if (u₁, v₁).1 = (u₂, v₂).1 then K₂.arcSign (u₁, v₁).2 (u₂, v₂).2
        else none)
      change raw.map (fun _ ↦ Graph.Sign.pos) = raw
      dsimp only [raw]
      by_cases hu : u₁ = u₂ <;> by_cases hv : v₁ = v₂
      · subst hu; subst hv
        simp only [and_self, ↓reduceIte, hn2]
        rcases h1 : (posCycle n).arcSign u₁ u₁ with _ | s
        · rfl
        · have hsome : some .pos = some s := by have := hp u₁ u₁; rwa [h1] at this
          have hpos : s = .pos := (Option.some.inj hsome).symm
          subst hpos; rfl
      · subst hu; simp [hv, hk v₁ v₂]
      · subst hv; simp only [hu, false_and, ↓reduceIte]; exact hp u₁ u₂
      · simp [hu, hv]
  rw [hto]

/-- `{\bf C}_n × \overleftrightarrow{K_2}` is not cycle balanced for `n ≥ 1`. -/
theorem negCycle_cartesianProd_completeTwo_not_isCycleBalanced {n : ℕ} (hn : 1 ≤ n) :
    ¬ ((negCycle n).cartesianProd
      SignedSimpleGraph.completeTwo.toSymmSignedDigraph).IsCycleBalanced := by
  intro hbal
  refine negCycle_not_isCycleBalanced hn
    (IsCycleBalanced.of_arcSign_comp (f := fun u : Fin n ↦ (u, (0 : Fin 2)))
      (fun _ _ h ↦ congrArg Prod.fst h) (fun u v ↦ ?_) hbal)
  exact cartesianProd_arcSign_snd_eq_of_isLoopless_right (negCycle n)
    SignedSimpleGraph.completeTwo.isLoopless_toSymmSignedDigraph u v 0

/-- **Corollary 6.2**: For `n ≥ 2`, `{\bf C}_n × \overleftrightarrow{K_2}` and
`C_n × \overleftrightarrow{K_2}` have order `2 n` and energy `2 n`, hence are equienergetic,
non-cospectral (so non-isomorphic), with the second cycle balanced and the first non-cycle-balanced.
-/
theorem negCycle_posCycle_cartesianProd_completeTwo_equienergetic_noncospectral
    {n : ℕ} (hn : 2 ≤ n) :
    let K₂ := SignedSimpleGraph.completeTwo.toSymmSignedDigraph
    Fintype.card (Fin n × Fin 2) = 2 * n ∧
    ((negCycle n).cartesianProd K₂).energy = 2 * (n : ℝ) ∧
    ((posCycle n).cartesianProd K₂).energy = 2 * (n : ℝ) ∧
    IsEquienergetic ((negCycle n).cartesianProd K₂) ((posCycle n).cartesianProd K₂) ∧
    ¬ IsCospectral ((negCycle n).cartesianProd K₂) ((posCycle n).cartesianProd K₂) ∧
    ¬ Nonempty (((negCycle n).cartesianProd K₂).Iso ((posCycle n).cartesianProd K₂)) ∧
    ((posCycle n).cartesianProd K₂).IsCycleBalanced ∧
    ¬ ((negCycle n).cartesianProd K₂).IsCycleBalanced := by
  have hn1 : 1 ≤ n := by omega
  let K₂ := SignedSimpleGraph.completeTwo.toSymmSignedDigraph
  have hcard : Fintype.card (Fin n × Fin 2) = 2 * n := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have he1 := energy_negCycle_cartesianProd_completeTwo hn1
  have he2 := energy_posCycle_cartesianProd_completeTwo hn1
  have hncosp : ¬ IsCospectral ((negCycle n).cartesianProd K₂)
      ((posCycle n).cartesianProd K₂) := by
    rw [isCospectral_iff_eigenvalues_eq]; intro hEq
    exact two_notMem_negCycle_cartesianProd_completeTwo_eigenvalues hn1
      (hEq ▸ two_mem_posCycle_cartesianProd_completeTwo_eigenvalues hn1)
  have hniso : ¬ Nonempty (((negCycle n).cartesianProd K₂).Iso
      ((posCycle n).cartesianProd K₂)) :=
    fun ⟨φ⟩ ↦ hncosp ((isCospectral_def _ _).mpr φ.charpoly_eq)
  exact ⟨hcard, he1, he2, ⟨rfl, he1.trans he2.symm⟩, hncosp, hniso,
    posCycle_cartesianProd_completeTwo_isCycleBalanced n,
    negCycle_cartesianProd_completeTwo_not_isCycleBalanced hn1⟩

/-- **Example 6.3 (`\mathrm{Spec}({\bf C}_n) = -\mathrm{Spec}(C_n)`)**: for odd `n`, the eigenvalue
multiset of `{\bf C}_n` is the negation of the eigenvalue multiset of `C_n`. -/
theorem negCycle_eigenvalues_eq_map_neg_posCycle {n : ℕ} (hodd : Odd n) :
    (negCycle n).eigenvalues = (posCycle n).eigenvalues.map (- ·) := by
  have hn : 1 ≤ n := by rcases hodd with ⟨k, rfl⟩; omega
  let M := (posCycle n).eigenvalues
  have hcard : M.card = n := by simpa [M, Fintype.card_fin] using (posCycle n).card_eigenvalues
  have hp_eq : (M.map fun a : ℂ ↦ Polynomial.X - Polynomial.C a).prod = Polynomial.X ^ n - 1 := by
    have hmon : ((posCycle n).charpoly.map (algebraMap ℝ ℂ)).Monic :=
      (Matrix.charpoly_monic _).map (algebraMap ℝ ℂ)
    have hsp :=
      (IsAlgClosed.splits ((posCycle n).charpoly.map (algebraMap ℝ ℂ))).eq_prod_roots_of_monic hmon
    rw [← eigenvalues_def] at hsp
    rw [← hsp, posCycle_charpoly hn, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one]
  let r : ℂ[X] := ((M.map (- ·)).map fun a : ℂ ↦ Polynomial.X - Polynomial.C a).prod
  have hprod_comp : ∀ (s : Multiset ℂ[X]) (q : ℂ[X]),
      s.prod.comp q = (s.map fun p ↦ p.comp q).prod := fun s q ↦ by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons p s ih =>
      rw [Multiset.prod_cons, Polynomial.mul_comp, Multiset.map_cons, Multiset.prod_cons, ih]
  have hr_comp : r.comp (-Polynomial.X) = -(Polynomial.X ^ n - 1) := by
    dsimp [r]
    rw [hprod_comp]
    have hmap : (((M.map (- ·)).map fun a : ℂ ↦ Polynomial.X - Polynomial.C a).map
        fun p : ℂ[X] ↦ p.comp (-Polynomial.X)) =
        M.map (fun a : ℂ ↦ -(Polynomial.X - Polynomial.C a)) := by
      rw [Multiset.map_map, Multiset.map_map]
      refine Multiset.map_congr rfl fun a _ ↦ ?_
      dsimp only [Function.comp_apply]
      rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_neg]; ring
    rw [hmap]
    have hneg_prod : ∀ s : Multiset ℂ[X],
        (s.map (- ·)).prod = (-1 : ℂ[X]) ^ s.card * s.prod := fun s ↦ by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons x s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, Multiset.card_cons,
          pow_succ, ih]
        ring
    have h0 := hneg_prod (M.map fun a : ℂ ↦ Polynomial.X - Polynomial.C a)
    rw [Multiset.map_map] at h0
    change (M.map fun a : ℂ ↦ -(Polynomial.X - Polynomial.C a)).prod = _ at h0
    rw [h0, Multiset.card_map, hcard, hodd.neg_one_pow, hp_eq]; ring
  have hr_eq : r = Polynomial.X ^ n + 1 := by
    have hcc : (r.comp (-Polynomial.X)).comp (-Polynomial.X) = r := by
      rw [Polynomial.comp_assoc, Polynomial.neg_comp, Polynomial.X_comp, neg_neg,
        Polynomial.comp_X]
    rw [← hcc, hr_comp, Polynomial.neg_comp, Polynomial.sub_comp, Polynomial.pow_comp,
      Polynomial.X_comp, Polynomial.one_comp, hodd.neg_pow]
    ring
  rw [eigenvalues_def, negCycle_charpoly hn, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one, ← hr_eq]
  exact Polynomial.roots_multiset_prod_X_sub_C (M.map (- ·))

/-- **Example 6.3**: For odd `n`, `{\bf C}_n` and `C_n` form a non-cospectral (hence non-isomorphic)
pair of equienergetic sidigraphs (`1 ∈ \mathrm{Spec}(C_n)`, `1 ∉ \mathrm{Spec}({\bf C}_n)`), with
`C_n` cycle balanced and `{\bf C}_n` non-cycle-balanced. -/
theorem negCycle_posCycle_odd_equienergetic_noncospectral {n : ℕ} (hodd : Odd n) :
    (negCycle n).eigenvalues = (posCycle n).eigenvalues.map (- ·) ∧
    IsEquienergetic (negCycle n) (posCycle n) ∧
    (1 : ℂ) ∈ (posCycle n).eigenvalues ∧
    (1 : ℂ) ∉ (negCycle n).eigenvalues ∧
    ¬ IsCospectral (negCycle n) (posCycle n) ∧
    ¬ Nonempty ((negCycle n).Iso (posCycle n)) ∧
    (posCycle n).IsCycleBalanced ∧
    ¬ (negCycle n).IsCycleBalanced := by
  have hn : 1 ≤ n := by rcases hodd with ⟨k, rfl⟩; omega
  have hspec := negCycle_eigenvalues_eq_map_neg_posCycle hodd
  have henergy : (negCycle n).energy = (posCycle n).energy := by
    rw [energy_eq_sum_abs_re, energy_eq_sum_abs_re, hspec, Multiset.map_map]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun z _ ↦ by simp)
  have h1in := one_mem_posCycle_eigenvalues hn
  have h1out := one_notMem_negCycle_eigenvalues hn
  have hncosp : ¬ IsCospectral (negCycle n) (posCycle n) := by
    rw [isCospectral_iff_eigenvalues_eq]; exact fun hEq ↦ h1out (hEq ▸ h1in)
  have hniso : ¬ Nonempty ((negCycle n).Iso (posCycle n)) :=
    fun ⟨φ⟩ ↦ hncosp ((isCospectral_def _ _).mpr φ.charpoly_eq)
  exact ⟨hspec, ⟨rfl, henergy⟩, h1in, h1out, hncosp, hniso,
    posCycle_isCycleBalanced n, negCycle_not_isCycleBalanced hn⟩

private def reindexSignedDigraph {V W : Type*} (e : V ≃ W) (S : SignedDigraph V) :
    SignedDigraph W where
  arcSign u v := S.arcSign (e.symm u) (e.symm v)

private def reindexSignedDigraphIso {V W : Type*} (e : V ≃ W) (S : SignedDigraph V) :
    S.Iso (reindexSignedDigraph e S) :=
  ⟨e, fun u v ↦ by simp [reindexSignedDigraph]⟩

/-- Consequence of Corollary 6.2 and Example 6.3 (`arXiv:1309.6266`, line 528): for every `n ≥ 3`,
there exists a pair of non-cospectral equienergetic loopless sidigraphs on `Fin n` with one cycle
balanced and the other non-cycle-balanced. -/
theorem exists_equienergetic_noncospectral_balanced_nonBalanced {n : ℕ} (hn : 3 ≤ n) :
    ∃ S₁ S₂ : SignedDigraph (Fin n),
      S₁.IsLoopless ∧ S₂.IsLoopless ∧
      IsEquienergetic S₁ S₂ ∧ ¬ IsCospectral S₁ S₂ ∧
      S₂.IsCycleBalanced ∧ ¬ S₁.IsCycleBalanced := by
  have hloop_pos : ∀ m : ℕ, 2 ≤ m → (posCycle m).IsLoopless := fun m hm ↦ by
    rw [isLoopless_iff]; intro v; rw [digraph_adj, posCycle_arcSign]
    have hne : (v.1 + 1) % m ≠ v.1 := by
      by_cases hlt : v.1 + 1 < m
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · rw [show v.1 + 1 = m by omega, Nat.mod_self]; omega
    simp [hne]
  have hloop_neg : ∀ m : ℕ, 2 ≤ m → (negCycle m).IsLoopless := fun m hm ↦ by
    rw [isLoopless_iff]; intro v; rw [digraph_adj, negCycle_arcSign]
    have hne : (v.1 + 1) % m ≠ v.1 := by
      by_cases hlt : v.1 + 1 < m
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · rw [show v.1 + 1 = m by omega, Nat.mod_self]; omega
    simp [hne]
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | hodd
  · have hm2 : 2 ≤ m := by omega
    have h2m : m * 2 = n := by omega
    let K₂ := SignedSimpleGraph.completeTwo.toSymmSignedDigraph
    let e : (Fin m × Fin 2) ≃ Fin n := finProdFinEquiv.trans (finCongr h2m)
    let P₁ := (negCycle m).cartesianProd K₂
    let P₂ := (posCycle m).cartesianProd K₂
    let S₁ := reindexSignedDigraph e P₁
    let S₂ := reindexSignedDigraph e P₂
    have h62 := negCycle_posCycle_cartesianProd_completeTwo_equienergetic_noncospectral hm2
    have φ₁ : P₁.Iso S₁ := reindexSignedDigraphIso e P₁
    have φ₂ : P₂.Iso S₂ := reindexSignedDigraphIso e P₂
    have hloop_prod : ∀ A : SignedDigraph (Fin m), A.IsLoopless →
        (reindexSignedDigraph e (A.cartesianProd K₂)).IsLoopless := fun A hA ↦ by
      rw [isLoopless_iff]; intro v; rw [digraph_adj]
      have hdiag := cartesianProd_arcSign_snd_eq_of_isLoopless_right A
        SignedSimpleGraph.completeTwo.isLoopless_toSymmSignedDigraph (e.symm v).1 (e.symm v).1
        (e.symm v).2
      have ha : A.arcSign (e.symm v).1 (e.symm v).1 = none :=
        arcSignInt_eq_zero_iff.mp (sign_eq_zero_iff.mpr (isLoopless_iff.mp hA (e.symm v).1))
      change ((A.cartesianProd K₂).arcSign ((e.symm v).1, (e.symm v).2)
        ((e.symm v).1, (e.symm v).2)).isSome ≠ true
      rw [hdiag, ha]; simp
    refine ⟨S₁, S₂, hloop_prod (negCycle m) (hloop_neg m hm2),
      hloop_prod (posCycle m) (hloop_pos m hm2),
      ⟨rfl, φ₁.energy_eq.symm.trans (h62.2.2.2.1.2.trans φ₂.energy_eq)⟩,
      fun hc ↦ h62.2.2.2.2.1 ((isCospectral_def _ _).mpr
        (φ₁.charpoly_eq.trans ((isCospectral_def _ _).mp hc |>.trans φ₂.charpoly_eq.symm))),
      IsCycleBalanced.of_arcSign_comp e.symm.injective (fun _ _ ↦ rfl) h62.2.2.2.2.2.2.1,
      fun hb ↦ h62.2.2.2.2.2.2.2 (IsCycleBalanced.of_arcSign_comp e.injective
        (fun u v ↦ by simp [S₁, reindexSignedDigraph]; rfl) hb)⟩
  · have h63 := negCycle_posCycle_odd_equienergetic_noncospectral hodd
    exact ⟨negCycle n, posCycle n, hloop_neg n (by omega), hloop_pos n (by omega),
      h63.2.1, h63.2.2.2.2.1, h63.2.2.2.2.2.2.1, h63.2.2.2.2.2.2.2⟩

/-- Eigenvalue multiset of `P_n^l`: `n - l` zeros together with the eigenvalues of `{\bf C}_l`. -/
theorem unicyclicTailCycle_eigenvalues {n l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n) :
    (unicyclicTailCycle n l).eigenvalues =
      Multiset.replicate (n - l) 0 + (negCycle l).eigenvalues := by
  rw [eigenvalues_def, unicyclicTailCycle_charpoly hl1 hln, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one]
  have hne1 : (Polynomial.X ^ (n - l) : ℂ[X]) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  have hne2 : (Polynomial.X ^ l + 1 : ℂ[X]) ≠ 0 := by
    simpa using (Polynomial.monic_X_pow_add_C (1 : ℂ) (by omega)).ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero hne1 hne2), Polynomial.roots_pow, Polynomial.roots_X,
    Multiset.nsmul_singleton, eigenvalues_def, negCycle_charpoly hl1, Polynomial.map_add,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]

/-- Multiplicity of `1` as an eigenvalue of `P_n^l × \overleftrightarrow{K_2}` (`1 ≤ l ≤ n`) is
`n - l`. -/
theorem count_one_eigenvalues_unicyclicTailCycle_cartesianProd_completeTwo
    {n l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n) :
    Multiset.count (1 : ℂ)
      (((unicyclicTailCycle n l).cartesianProd
        SignedSimpleGraph.completeTwo.toSymmSignedDigraph).eigenvalues) = n - l := by
  rw [eigenvalues_cartesianProd_completeTwo, Multiset.count_add]
  have hc1 : Multiset.count (1 : ℂ) ((unicyclicTailCycle n l).eigenvalues.map (· + 1)) =
      Multiset.count (0 : ℂ) (unicyclicTailCycle n l).eigenvalues := by
    have h1 : (1 : ℂ) = (0 : ℂ) + 1 := by ring
    nth_rw 1 [h1]
    exact Multiset.count_map_eq_count' (fun z : ℂ ↦ z + 1) _
      (fun _ _ h ↦ add_right_cancel h) (0 : ℂ)
  have hc2 : Multiset.count (1 : ℂ) ((unicyclicTailCycle n l).eigenvalues.map (· - 1)) =
      Multiset.count (2 : ℂ) (unicyclicTailCycle n l).eigenvalues := by
    have h2 : (1 : ℂ) = (2 : ℂ) - 1 := by norm_num
    nth_rw 1 [h2]
    exact Multiset.count_map_eq_count' (fun z : ℂ ↦ z - 1) _
      (fun _ _ h ↦ sub_left_inj.mp h) (2 : ℂ)
  rw [hc1, hc2, unicyclicTailCycle_eigenvalues hl1 hln, Multiset.count_add, Multiset.count_add,
    Multiset.count_replicate_self, Multiset.count_replicate]
  simp only [show (0 : ℂ) ≠ 2 by norm_num, ↓reduceIte, zero_add]
  have h0_not : (0 : ℂ) ∉ (negCycle l).eigenvalues := by
    rw [eigenvalues_def, negCycle_charpoly hl1, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one]
    intro hm
    have hr := Polynomial.isRoot_of_mem_roots hm
    rw [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, zero_pow (by omega)] at hr
    norm_num at hr
  have h2_not : (2 : ℂ) ∉ (negCycle l).eigenvalues := by
    intro hm
    have hre := abs_re_le_one_of_negCycle hl1 2 hm
    norm_num at hre
  rw [Multiset.count_eq_zero_of_notMem h0_not, Multiset.count_eq_zero_of_notMem h2_not]
  omega

/-- **Corollary 6.4**: For `n ≥ 5`, `P_n^3 × \overleftrightarrow{K_2}` and
`P_n^4 × \overleftrightarrow{K_2}` have order `2 n` and energy `2 n`, eigenvalue `1` with
multiplicities `n - 3` and `n - 4` respectively, and hence form a non-cospectral (non-isomorphic)
equienergetic pair with both constituents non-cycle-balanced. -/
theorem unicyclicTailCycle_three_four_equienergetic_noncospectral {n : ℕ} (hn : 5 ≤ n) :
    let K₂ := SignedSimpleGraph.completeTwo.toSymmSignedDigraph
    let P₃ := (unicyclicTailCycle n 3).cartesianProd K₂
    let P₄ := (unicyclicTailCycle n 4).cartesianProd K₂
    Fintype.card (Fin n × Fin 2) = 2 * n ∧
    P₃.energy = 2 * (n : ℝ) ∧
    P₄.energy = 2 * (n : ℝ) ∧
    IsEquienergetic P₃ P₄ ∧
    Multiset.count (1 : ℂ) P₃.eigenvalues = n - 3 ∧
    Multiset.count (1 : ℂ) P₄.eigenvalues = n - 4 ∧
    ¬ IsCospectral P₃ P₄ ∧
    ¬ Nonempty (P₃.Iso P₄) ∧
    ¬ P₃.IsCycleBalanced ∧
    ¬ P₄.IsCycleBalanced := by
  let K₂ := SignedSimpleGraph.completeTwo.toSymmSignedDigraph
  let P₃ := (unicyclicTailCycle n 3).cartesianProd K₂
  let P₄ := (unicyclicTailCycle n 4).cartesianProd K₂
  have hcard : Fintype.card (Fin n × Fin 2) = 2 * n := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hre_tail : ∀ l : ℕ, 1 ≤ l → l ≤ n →
      ∀ z ∈ (unicyclicTailCycle n l).eigenvalues, |z.re| ≤ 1 := by
    intro l hl1 hln z hz
    rw [unicyclicTailCycle_eigenvalues hl1 hln, Multiset.mem_add] at hz
    rcases hz with hz0 | hzc
    · rw [Multiset.mem_replicate.mp hz0 |>.2]; norm_num
    · exact abs_re_le_one_of_negCycle hl1 z hzc
  have he3 : P₃.energy = 2 * (n : ℝ) := by
    simpa [P₃, Fintype.card_fin] using
      energy_cartesianProd_completeTwo (unicyclicTailCycle n 3) (hre_tail 3 (by decide) (by omega))
  have he4 : P₄.energy = 2 * (n : ℝ) := by
    simpa [P₄, Fintype.card_fin] using
      energy_cartesianProd_completeTwo (unicyclicTailCycle n 4) (hre_tail 4 (by decide) (by omega))
  have hc3 := count_one_eigenvalues_unicyclicTailCycle_cartesianProd_completeTwo
    (n := n) (l := 3) (by decide) (by omega)
  have hc4 := count_one_eigenvalues_unicyclicTailCycle_cartesianProd_completeTwo
    (n := n) (l := 4) (by decide) (by omega)
  have hncosp : ¬ IsCospectral P₃ P₄ := by
    rw [isCospectral_iff_eigenvalues_eq]
    intro hEq
    have hc := congrArg (Multiset.count (1 : ℂ)) hEq
    change Multiset.count (1 : ℂ) P₃.eigenvalues = Multiset.count (1 : ℂ) P₄.eigenvalues at hc
    rw [hc3, hc4] at hc
    omega
  have hniso : ¬ Nonempty (P₃.Iso P₄) := by
    rintro ⟨φ⟩
    exact hncosp ((isCospectral_def _ _).mpr φ.charpoly_eq)
  have hnb3 : ¬ P₃.IsCycleBalanced := fun hbal ↦
    unicyclicTailCycle_not_isCycleBalanced (n := n) (l := 3) (by decide) (by omega)
      (IsCycleBalanced.of_arcSign_comp (f := fun u : Fin n ↦ (u, (0 : Fin 2)))
        (fun _ _ h ↦ congrArg Prod.fst h)
        (fun u v ↦ cartesianProd_arcSign_snd_eq_of_isLoopless_right _
          SignedSimpleGraph.completeTwo.isLoopless_toSymmSignedDigraph u v 0) hbal)
  have hnb4 : ¬ P₄.IsCycleBalanced := fun hbal ↦
    unicyclicTailCycle_not_isCycleBalanced (n := n) (l := 4) (by decide) (by omega)
      (IsCycleBalanced.of_arcSign_comp (f := fun u : Fin n ↦ (u, (0 : Fin 2)))
        (fun _ _ h ↦ congrArg Prod.fst h)
        (fun u v ↦ cartesianProd_arcSign_snd_eq_of_isLoopless_right _
          SignedSimpleGraph.completeTwo.isLoopless_toSymmSignedDigraph u v 0) hbal)
  exact ⟨hcard, he3, he4, ⟨rfl, he3.trans he4.symm⟩, hc3, hc4, hncosp, hniso, hnb3, hnb4⟩

end SignedDigraph

end EquienergeticFamilies

/-! ### 3. Kronecker–Cartesian Energy Formula and Skew-Symmetric Scope (Corollary 6.5) -/

section Corollary65

namespace SignedDigraph

/-- Eigenvalue multiset of the Kronecker product `S₁ ⊗ S₂` expressed as the multiset bind of all
pairwise products `z * w`. -/
theorem eigenvalues_kroneckerProd_eq_bind {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (S₁ : SignedDigraph V₁) (S₂ : SignedDigraph V₂) :
    (S₁.kroneckerProd S₂).eigenvalues =
      S₁.eigenvalues.bind (fun z ↦ S₂.eigenvalues.map (fun w ↦ z * w)) := by
  obtain ⟨z₁, z₂, hz₁, hz₂, hprod⟩ := eigenvalues_kroneckerProd S₁ S₂
  have huniv : (Finset.univ : Finset (V₁ × V₂)).val =
      (Finset.univ : Finset V₁).val.bind
        (fun x ↦ (Finset.univ : Finset V₂).val.map (Prod.mk x)) := by
    rw [← Finset.univ_product_univ, Finset.product_val]; rfl
  rw [hprod, huniv, Multiset.map_bind, ← hz₁, ← hz₂, Multiset.bind_map]
  refine Multiset.bind_congr fun x _ ↦ ?_
  rw [Multiset.map_map, Multiset.map_map]
  rfl

/-- Eigenvalue multiset of the skew-symmetric star `{\bf S}_m` (`m ≥ 2`): `0` with multiplicity
`m - 2` together with `± i √(m - 1)`. -/
theorem skewStar_eigenvalues {m : ℕ} (hm : 2 ≤ m) :
    (skewStar m).eigenvalues =
      Multiset.replicate (m - 2) 0 +
        (Complex.I * Real.sqrt ((m : ℝ) - 1)) ::ₘ
          {-(Complex.I * Real.sqrt ((m : ℝ) - 1))} := by
  rw [eigenvalues_def, skewStar_charpoly hm, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  let ω : ℂ := Complex.I * Real.sqrt ((m : ℝ) - 1)
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    linarith
  have hω_sq : ω ^ 2 = -((algebraMap ℝ ℂ) ((m : ℝ) - 1)) := by
    dsimp [ω]
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hm_nn]
    simp
  have hfac : (Polynomial.X ^ 2 + Polynomial.C ((algebraMap ℝ ℂ) ((m : ℝ) - 1)) : ℂ[X]) =
      (Polynomial.X - Polynomial.C ω) * (Polynomial.X - Polynomial.C (-ω)) := by
    calc
      (Polynomial.X ^ 2 + Polynomial.C ((algebraMap ℝ ℂ) ((m : ℝ) - 1)) : ℂ[X])
          = Polynomial.X ^ 2 - Polynomial.C (ω ^ 2) := by
            rw [hω_sq, map_neg, sub_neg_eq_add]
      _ = (Polynomial.X - Polynomial.C ω) * (Polynomial.X - Polynomial.C (-ω)) := by
            rw [map_neg, map_pow]; ring
  have hne1 : (Polynomial.X ^ (m - 2) : ℂ[X]) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  have hne2 : (Polynomial.X - Polynomial.C ω) ≠ 0 := Polynomial.X_sub_C_ne_zero ω
  have hne3 : (Polynomial.X - Polynomial.C (-ω)) ≠ 0 := Polynomial.X_sub_C_ne_zero (-ω)
  rw [hfac, Polynomial.roots_mul (mul_ne_zero hne1 (mul_ne_zero hne2 hne3)),
    Polynomial.roots_pow, Polynomial.roots_X, Multiset.nsmul_singleton,
    Polynomial.roots_mul (mul_ne_zero hne2 hne3), Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, Multiset.singleton_add]

/-- **Corollary 6.5 (general skew-symmetric factor)**: if `T` is skew-symmetric and
`|Im z * Im w| ≤ 1` for all eigenvalues `z` of `S` and `w` of `T`, then
`E((S ⊗ T) × \overleftrightarrow{K_2}) = 2 |V| |W|`. -/
theorem energy_kronecker_skewSymm_cartesian_completeTwo {V W : Type*}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (S : SignedDigraph V) {T : SignedDigraph W} (hT : T.IsSkewSymmetric)
    (hBound : ∀ z ∈ S.eigenvalues, ∀ w ∈ T.eigenvalues, |z.im * w.im| ≤ 1) :
    ((S.kroneckerProd T).cartesianProd
      SignedSimpleGraph.completeTwo.toSymmSignedDigraph).energy =
      2 * (Fintype.card V : ℝ) * (Fintype.card W : ℝ) := by
  have hRe : ∀ u ∈ (S.kroneckerProd T).eigenvalues, |u.re| ≤ 1 := by
    intro u hu
    rw [eigenvalues_kroneckerProd_eq_bind, Multiset.mem_bind] at hu
    rcases hu with ⟨z, hz, hu'⟩
    rcases Multiset.mem_map.mp hu' with ⟨w, hw, rfl⟩
    have hw_re : w.re = 0 := by
      have hTw := isSkewSymmetric_iff_transpose_eq_neg_real.mp hT
      have hw' : w ∈ ((T.adjMatrix ℝ).map (algebraMap ℝ ℂ)).charpoly.roots := by
        rwa [Matrix.charpoly_map, ← charpoly_def, ← eigenvalues_def]
      exact isSkewSymmetric_root_re_eq_zero hTw hw'
    rw [Complex.mul_re, hw_re, mul_zero, zero_sub, abs_neg]
    exact hBound z hz w hw
  rw [energy_cartesianProd_completeTwo (S.kroneckerProd T) hRe, Fintype.card_prod, Nat.cast_mul,
    mul_assoc]

/-- **Corollary 6.5 (`skewStar` version)**: if `S` has order `n`, `2 ≤ m ≤ n`, and every eigenvalue
`z` of `S` satisfies `|Im z| ≤ 1 / √(n - 1)`, then `E((S ⊗ {\bf S}_m) × \overleftrightarrow{K_2}) =
2 n m`, matching the order of `(S ⊗ {\bf S}_m) × \overleftrightarrow{K_2}`. -/
theorem energy_kronecker_skewStar_cartesian_completeTwo {V : Type*}
    [Fintype V] [DecidableEq V] (S : SignedDigraph V) {m : ℕ}
    (hm2 : 2 ≤ m) (hmn : m ≤ Fintype.card V)
    (hIm : ∀ z ∈ S.eigenvalues, |z.im| ≤ 1 / Real.sqrt ((Fintype.card V : ℝ) - 1)) :
    Fintype.card ((V × Fin m) × Fin 2) = 2 * Fintype.card V * m ∧
    ((S.kroneckerProd (skewStar m)).cartesianProd
      SignedSimpleGraph.completeTwo.toSymmSignedDigraph).energy =
      2 * (Fintype.card V : ℝ) * (m : ℝ) := by
  have hcard : Fintype.card ((V × Fin m) × Fin 2) = 2 * Fintype.card V * m := by
    simp only [Fintype.card_prod, Fintype.card_fin]; ring
  refine ⟨hcard, ?_⟩
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 2 ≤ Fintype.card V)
    linarith
  have hsqrt_pos : 0 < Real.sqrt ((Fintype.card V : ℝ) - 1) := Real.sqrt_pos.mpr hn_pos
  have hsqrt_le : Real.sqrt ((m : ℝ) - 1) ≤ Real.sqrt ((Fintype.card V : ℝ) - 1) := by
    refine Real.sqrt_le_sqrt ?_
    have : (m : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hmn
    linarith
  have hw_bound : ∀ w ∈ (skewStar m).eigenvalues, |w.im| ≤ Real.sqrt ((m : ℝ) - 1) := by
    intro w hw
    rw [skewStar_eigenvalues hm2, Multiset.mem_add] at hw
    rcases hw with hw0 | hws
    · rw [Multiset.mem_replicate.mp hw0 |>.2]; simp [Real.sqrt_nonneg]
    · rw [Multiset.mem_cons, Multiset.mem_singleton] at hws
      rcases hws with rfl | rfl <;> simp [abs_of_nonneg (Real.sqrt_nonneg _)]
  have hBound : ∀ z ∈ S.eigenvalues, ∀ w ∈ (skewStar m).eigenvalues, |z.im * w.im| ≤ 1 := by
    intro z hz w hw
    rw [abs_mul]
    calc
      |z.im| * |w.im|
          ≤ (1 / Real.sqrt ((Fintype.card V : ℝ) - 1)) * Real.sqrt ((m : ℝ) - 1) :=
            mul_le_mul (hIm z hz) (hw_bound w hw) (abs_nonneg _) (by positivity)
      _ ≤ (1 / Real.sqrt ((Fintype.card V : ℝ) - 1)) *
            Real.sqrt ((Fintype.card V : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = 1 := one_div_mul_cancel hsqrt_pos.ne'
  simpa [Fintype.card_fin] using
    energy_kronecker_skewSymm_cartesian_completeTwo S (isSkewSymmetric_skewStar m) hBound

end SignedDigraph

private def cexCor65Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![![0, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 0, 0]]

private theorem cexCor65Matrix_entries (i j : Fin 4) :
    cexCor65Matrix i j = -1 ∨ cexCor65Matrix i j = 0 ∨ cexCor65Matrix i j = 1 := by
  fin_cases i <;> fin_cases j <;> decide

/-- `4`-vertex loopless sidigraph witnessing that Corollary 6.5's bound `|Im z| ≤ 1 / √(n - 1)`
does not extend from `skewStar m` to arbitrary skew-symmetric sidigraphs of order `m` (paired with
`skewComplete 4`). -/
def cexCor65Sidigraph : SignedDigraph (Fin 4) :=
  SignedDigraph.ofMatrix <|
    Matrix.of ![![0, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 0, 0]]

theorem cexCor65Sidigraph_def :
    cexCor65Sidigraph = SignedDigraph.ofMatrix
      (Matrix.of ![![0, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 0, 0]]) := by rfl

@[simp] theorem cexCor65Sidigraph_sign (i j : Fin 4) :
    cexCor65Sidigraph.sign i j =
      Matrix.of ![![0, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 0, 0]] i j := by
  exact SignedDigraph.ofMatrix_sign cexCor65Matrix_entries i j

theorem cexCor65Sidigraph_isLoopless : cexCor65Sidigraph.IsLoopless := by
  rw [SignedDigraph.isLoopless_iff]; intro v
  rw [← SignedDigraph.sign_eq_zero_iff, cexCor65Sidigraph_sign]
  fin_cases v <;> decide

/-- Characteristic polynomial of `cexCor65Sidigraph`: `x (x^3 - x - 1)`. -/
theorem cexCor65Sidigraph_charpoly :
    cexCor65Sidigraph.charpoly =
      Polynomial.X * (Polynomial.X ^ 3 - Polynomial.X - 1) := by
  set M : Matrix (Fin 4) (Fin 4) ℝ := cexCor65Sidigraph.adjMatrix ℝ with hM_def
  set N : Matrix (Fin 4) (Fin 4) ℝ[X] := Matrix.charmatrix M with hN_def
  rw [SignedDigraph.charpoly_def, Matrix.charpoly, ← hM_def, ← hN_def, Matrix.det_succ_row N 3]
  have hrow3 : ∀ j : Fin 4, j ≠ 3 → N 3 j = 0 := fun j hj ↦ by
    rw [hN_def, Matrix.charmatrix_apply_ne _ 3 j hj.symm, hM_def,
      SignedDigraph.adjMatrix_apply, cexCor65Sidigraph_sign]
    fin_cases j <;> first | exact absurd rfl hj | norm_num
  rw [Finset.sum_eq_single 3 (fun j _ hj ↦ by rw [hrow3 j hj, mul_zero, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ 3) h)]
  have hN33 : N 3 3 = Polynomial.X := by
    rw [hN_def, Matrix.charmatrix_apply_eq, hM_def, SignedDigraph.adjMatrix_apply,
      cexCor65Sidigraph_sign]
    norm_num
  have hpow : (-1 : ℝ[X]) ^ ((3 : Fin 4).1 + (3 : Fin 4).1) = 1 := by norm_num
  have hsa : (3 : Fin 4).succAbove = Fin.castSucc := Fin.succAbove_last
  rw [hpow, one_mul, hN33, hsa]
  set B : Matrix (Fin 3) (Fin 3) ℝ[X] := N.submatrix Fin.castSucc Fin.castSucc with hB_def
  congr 1
  have hentry : ∀ i j : Fin 3, B i j =
      if i = j then Polynomial.X
      else -Polynomial.C (cexCor65Sidigraph.sign i.castSucc j.castSucc : ℝ) := fun i j ↦ by
    rw [hB_def, Matrix.submatrix_apply, hN_def]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      rw [Matrix.charmatrix_apply_eq, hM_def, SignedDigraph.adjMatrix_apply, cexCor65Sidigraph_sign]
      fin_cases i <;> norm_num
    · have hij' : i.castSucc ≠ j.castSucc := fun h ↦ hij (Fin.castSucc_inj.mp h)
      simp only [hij, ↓reduceIte]
      rw [Matrix.charmatrix_apply_ne _ _ _ hij', hM_def, SignedDigraph.adjMatrix_apply]
  rw [Matrix.det_fin_three]
  simp only [hentry, cexCor65Sidigraph_sign]; norm_num; ring

private theorem cexCor65Sidigraph_roots_aux :
    ∃ (r u v : ℝ),
      132 / 100 ≤ r ∧ r ≤ 133 / 100 ∧ 11 / 20 ≤ v ∧ v ≤ 1 / Real.sqrt 3 ∧
      cexCor65Sidigraph.eigenvalues =
        (0 : ℂ) ::ₘ (r : ℂ) ::ₘ ((u : ℂ) + Complex.I * v) ::ₘ {(u : ℂ) - Complex.I * v} := by
  let f : ℝ → ℝ := fun x ↦ x ^ 3 - x - 1
  have hf_cont : Continuous f := by fun_prop
  have hf_iv : (0 : ℝ) ∈ Set.Icc (f (132 / 100)) (f (133 / 100)) := by
    dsimp [f]; constructor <;> norm_num
  obtain ⟨r, ⟨hr_lo, hr_hi⟩, hr0⟩ :=
    intermediate_value_Icc (by norm_num : (132 / 100 : ℝ) ≤ 133 / 100) hf_cont.continuousOn hf_iv
  have hr_eq : r ^ 3 - r - 1 = 0 := hr0
  let u : ℝ := -r / 2
  let v : ℝ := Real.sqrt ((3 * r ^ 2 - 4) / 4)
  have hv_sq_lo : (11 / 20 : ℝ) ^ 2 ≤ (3 * r ^ 2 - 4) / 4 := by nlinarith
  have hv_sq_hi : (3 * r ^ 2 - 4) / 4 ≤ 1 / 3 := by nlinarith
  have hv_nn : 0 ≤ (3 * r ^ 2 - 4) / 4 := by linarith
  have hv_lo : 11 / 20 ≤ v := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 20)]
    exact Real.sqrt_le_sqrt hv_sq_lo
  have hv_hi : v ≤ 1 / Real.sqrt 3 := by
    dsimp [v]
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 3)]
    refine Real.sqrt_le_sqrt ?_
    rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  let z₁ : ℂ := (u : ℂ) + Complex.I * v
  let z₂ : ℂ := (u : ℂ) - Complex.I * v
  have hfac : (Polynomial.X ^ 3 - Polynomial.X - 1 : ℂ[X]) =
      (Polynomial.X - Polynomial.C (r : ℂ)) *
        ((Polynomial.X - Polynomial.C z₁) * (Polynomial.X - Polynomial.C z₂)) := by
    have hz_sum : z₁ + z₂ = -(r : ℂ) := by dsimp [z₁, z₂, u]; push_cast; ring
    have hz_prod : z₁ * z₂ = ((r ^ 2 - 1 : ℝ) : ℂ) := by
      have hv2 : (v : ℂ) ^ 2 = (((3 * r ^ 2 - 4) / 4 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt hv_nn]
      have hI2 : (Complex.I * (v : ℂ)) ^ 2 = -(((3 * r ^ 2 - 4) / 4 : ℝ) : ℂ) := by
        rw [mul_pow, Complex.I_sq, neg_one_mul, hv2]
      calc
        z₁ * z₂ = (u : ℂ) ^ 2 - (Complex.I * (v : ℂ)) ^ 2 := by dsimp [z₁, z₂]; ring
        _ = ((r ^ 2 - 1 : ℝ) : ℂ) := by rw [hI2]; dsimp [u]; push_cast; ring
    have hq : (Polynomial.X - Polynomial.C z₁) * (Polynomial.X - Polynomial.C z₂) =
        Polynomial.X ^ 2 + Polynomial.C (r : ℂ) * Polynomial.X +
          Polynomial.C ((r ^ 2 - 1 : ℝ) : ℂ) := by
      calc
        (Polynomial.X - Polynomial.C z₁) * (Polynomial.X - Polynomial.C z₂)
            = Polynomial.X ^ 2 - (Polynomial.C z₁ + Polynomial.C z₂) * Polynomial.X +
                Polynomial.C z₁ * Polynomial.C z₂ := by ring
        _ = Polynomial.X ^ 2 - Polynomial.C (z₁ + z₂) * Polynomial.X +
              Polynomial.C (z₁ * z₂) := by rw [← map_add, ← map_mul]
        _ = Polynomial.X ^ 2 + Polynomial.C (r : ℂ) * Polynomial.X +
              Polynomial.C ((r ^ 2 - 1 : ℝ) : ℂ) := by
              rw [hz_sum, hz_prod, Polynomial.C_neg]; ring
    have hrC : (-(r : ℂ) * ((r ^ 2 - 1 : ℝ) : ℂ)) = -1 := by
      have hC := congrArg (Complex.ofReal) hr_eq
      push_cast at hC ⊢; linear_combination -hC
    rw [hq]
    calc
      (Polynomial.X ^ 3 - Polynomial.X - 1 : ℂ[X])
          = Polynomial.X ^ 3 - Polynomial.X + Polynomial.C (-1 : ℂ) := by simp [sub_eq_add_neg]
      _ = Polynomial.X ^ 3 - Polynomial.X +
            Polynomial.C (-(r : ℂ) * ((r ^ 2 - 1 : ℝ) : ℂ)) := by rw [hrC]
      _ = (Polynomial.X - Polynomial.C (r : ℂ)) *
            (Polynomial.X ^ 2 + Polynomial.C (r : ℂ) * Polynomial.X +
              Polynomial.C ((r ^ 2 - 1 : ℝ) : ℂ)) := by
            rw [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one,
              Polynomial.C_mul, Polynomial.C_neg, Polynomial.C_sub, Polynomial.C_pow,
              Polynomial.C_1]
            ring
  refine ⟨r, u, v, hr_lo, hr_hi, hv_lo, hv_hi, ?_⟩
  rw [SignedDigraph.eigenvalues_def, cexCor65Sidigraph_charpoly, Polynomial.map_mul,
    Polynomial.map_X, Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one, hfac]
  have hne0 : (Polynomial.X : ℂ[X]) ≠ 0 := Polynomial.X_ne_zero
  have hne1 : (Polynomial.X - Polynomial.C (r : ℂ)) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have hne2 : (Polynomial.X - Polynomial.C z₁) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have hne3 : (Polynomial.X - Polynomial.C z₂) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  rw [Polynomial.roots_mul (mul_ne_zero hne0 (mul_ne_zero hne1 (mul_ne_zero hne2 hne3))),
    Polynomial.roots_X, Polynomial.roots_mul (mul_ne_zero hne1 (mul_ne_zero hne2 hne3)),
    Polynomial.roots_X_sub_C, Polynomial.roots_mul (mul_ne_zero hne2 hne3),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  simp only [Multiset.singleton_add]; rfl

/-- Every eigenvalue `z` of `cexCor65Sidigraph` satisfies Corollary 6.5's hypothesis
`|Im z| ≤ 1 / √(4 - 1)`. -/
theorem cexCor65Sidigraph_im_eigenvalues_le :
    ∀ z ∈ cexCor65Sidigraph.eigenvalues,
      |z.im| ≤ 1 / Real.sqrt ((Fintype.card (Fin 4) : ℝ) - 1) := by
  obtain ⟨r, u, v, _, _, hv_lo, hv_hi, heig⟩ := cexCor65Sidigraph_roots_aux
  have hv_nn : 0 ≤ v := by linarith
  have hcard : ((Fintype.card (Fin 4) : ℝ) - 1) = 3 := by rw [Fintype.card_fin]; norm_num
  rw [hcard, heig]
  intro z hz
  simp only [Multiset.mem_cons, Multiset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · simp
  · simp
  · simpa [abs_of_nonneg hv_nn] using hv_hi
  · simpa [abs_of_nonneg hv_nn] using hv_hi

/-- Pairing `cexCor65Sidigraph` (`n = 4`) with the skew-symmetric tournament `skewComplete 4`
(`m = 4`) yields `E((S ⊗ T) × \overleftrightarrow{K_2}) > 32 = 2 · 4 · 4`, showing that
Corollary 6.5 is specific to `skewStar m` (`{\bf S}_m`) rather than arbitrary skew-symmetric
sidigraphs of order `m`. -/
theorem cexCor65Sidigraph_kronecker_skewComplete_four_energy_gt :
    (32 : ℝ) < ((cexCor65Sidigraph.kroneckerProd (SignedDigraph.skewComplete 4)).cartesianProd
      SignedSimpleGraph.completeTwo.toSymmSignedDigraph).energy := by
  obtain ⟨r, u, v, _, _, hv_lo, _, heig⟩ := cexCor65Sidigraph_roots_aux
  let z₂ : ℂ := (u : ℂ) - Complex.I * v
  have hz₂ : z₂ ∈ cexCor65Sidigraph.eigenvalues := by rw [heig]; simp [z₂]
  let α : ℝ := Real.sqrt 2 + 1
  let w₀ : ℂ := Complex.I * (α : ℂ)
  have hw₀ : w₀ ∈ (SignedDigraph.skewComplete 4).eigenvalues := by
    rw [SignedDigraph.eigenvalues_def, SignedDigraph.skewComplete_four_charpoly]
    have hmap : Polynomial.map (algebraMap ℝ ℂ)
        (Polynomial.X ^ 4 + 6 * Polynomial.X ^ 2 + 1) =
        Polynomial.X ^ 4 + 6 * Polynomial.X ^ 2 + 1 := by simp
    rw [hmap]
    have hmon : (Polynomial.X ^ 4 + 6 * Polynomial.X ^ 2 + 1 : ℂ[X]).Monic := by
      have h1 : (6 * Polynomial.X ^ 2 : ℂ[X]).degree < (Polynomial.X ^ 4 : ℂ[X]).degree := by
        rw [show (6 : ℂ[X]) = Polynomial.C 6 from (map_ofNat Polynomial.C 6).symm,
          Polynomial.degree_C_mul_X_pow 2 (by norm_num), Polynomial.degree_X_pow]
        exact WithBot.coe_lt_coe.mpr (by decide)
      refine ((Polynomial.monic_X_pow 4).add_of_left h1).add_of_left ?_
      rw [Polynomial.degree_one, Polynomial.degree_add_eq_left_of_degree_lt h1,
        Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.mpr (by decide)
    rw [Polynomial.mem_roots hmon.ne_zero, Polynomial.IsRoot.def]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_ofNat, Polynomial.eval_one]
    have hsq2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hw2 : w₀ ^ 2 = -(((3 + 2 * Real.sqrt 2 : ℝ)) : ℂ) := by
      dsimp [w₀, α]
      rw [mul_pow, Complex.I_sq, neg_one_mul, ← Complex.ofReal_pow]
      congr 2; linear_combination hsq2
    have hw4 : w₀ ^ 4 = (((17 + 12 * Real.sqrt 2 : ℝ)) : ℂ) := by
      calc
        w₀ ^ 4 = (w₀ ^ 2) ^ 2 := by ring
        _ = (((3 + 2 * Real.sqrt 2 : ℝ) ^ 2 : ℝ) : ℂ) := by
              rw [hw2, neg_sq, ← Complex.ofReal_pow]
        _ = (((17 + 12 * Real.sqrt 2 : ℝ)) : ℂ) := by congr 1; linear_combination 4 * hsq2
    rw [hw4, hw2]; push_cast; ring
  have hprod_mem : z₂ * w₀ ∈
      (cexCor65Sidigraph.kroneckerProd (SignedDigraph.skewComplete 4)).eigenvalues := by
    rw [SignedDigraph.eigenvalues_kroneckerProd_eq_bind, Multiset.mem_bind]
    exact ⟨z₂, hz₂, Multiset.mem_map.mpr ⟨w₀, hw₀, rfl⟩⟩
  have hre_gt : 1 < |(z₂ * w₀).re| := by
    have hre : (z₂ * w₀).re = v * α := by dsimp [z₂, w₀]; simp
    have hsqrt2_gt : (14 / 10 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14 / 10)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hα_lo : 24 / 10 ≤ α := by dsimp [α]; linarith
    have hva : 1 < v * α := by nlinarith
    rw [hre]; exact lt_of_lt_of_le hva (le_abs_self _)
  have hlt := SignedDigraph.two_mul_card_lt_energy_cartesianProd_completeTwo_of_exists_one_lt_abs_re
    (cexCor65Sidigraph.kroneckerProd (SignedDigraph.skewComplete 4)) ⟨z₂ * w₀, hprod_mem, hre_gt⟩
  have hcard : 2 * (Fintype.card (Fin 4 × Fin 4) : ℝ) = 32 := by
    rw [Fintype.card_prod, Fintype.card_fin]; norm_num
  rwa [hcard] at hlt

theorem cexCor65Sidigraph_kronecker_skewComplete_four_energy_ne :
    ((cexCor65Sidigraph.kroneckerProd (SignedDigraph.skewComplete 4)).cartesianProd
      SignedSimpleGraph.completeTwo.toSymmSignedDigraph).energy ≠ 32 :=
  cexCor65Sidigraph_kronecker_skewComplete_four_energy_gt.ne'

end Corollary65

/-! ### 4. Excluded Energy Values (Theorem 6.6 and Theorem 6.7) -/

section ExcludedEnergies

private theorem multiset_prod_X_sub_C_coeff_aux (s : Multiset ℂ) :
    (∀ k : ℕ, s.card < k → (s.map fun t : ℂ ↦ Polynomial.X - Polynomial.C t).prod.coeff k = 0) ∧
    (s.map fun t : ℂ ↦ Polynomial.X - Polynomial.C t).prod.coeff s.card = 1 ∧
    (1 ≤ s.card →
      (s.map fun t : ℂ ↦ Polynomial.X - Polynomial.C t).prod.coeff (s.card - 1) = -s.sum) := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨fun k hk ↦ ?_, by simp, fun h ↦ by rw [Multiset.card_zero] at h; omega⟩
    rw [Multiset.card_zero] at hk
    simp [Polynomial.coeff_one, show k ≠ 0 by omega]
  | cons a s ih =>
    rcases ih with ⟨hgt, htop, hsub1⟩
    let P : ℂ[X] := (s.map fun t : ℂ ↦ Polynomial.X - Polynomial.C t).prod
    have hcons : ((a ::ₘ s).map fun t : ℂ ↦ Polynomial.X - Polynomial.C t).prod =
        Polynomial.X * P - Polynomial.C a * P := by
      rw [Multiset.map_cons, Multiset.prod_cons, sub_mul]
    refine ⟨fun k hk ↦ ?_, ?_, fun _ ↦ ?_⟩
    · rw [Multiset.card_cons] at hk
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
      rw [hcons, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
        hgt m (by omega), hgt (m + 1) (by omega), mul_zero, sub_zero]
    · rw [Multiset.card_cons, hcons, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
        Polynomial.coeff_C_mul, htop, hgt (s.card + 1) (by omega), mul_zero, sub_zero]
    · rw [Multiset.card_cons, Nat.add_sub_cancel, Multiset.sum_cons, hcons, Polynomial.coeff_sub,
        Polynomial.coeff_C_mul, htop, mul_one]
      rcases eq_or_lt_of_le (Nat.zero_le s.card) with hc0 | hc_pos
      · have hs0 : s = 0 := Multiset.card_eq_zero.mp hc0.symm
        subst hs0; simp [P]
      · obtain ⟨m, hm⟩ : ∃ m : ℕ, s.card = m + 1 := ⟨s.card - 1, by omega⟩
        have hX : (Polynomial.X * P).coeff s.card = P.coeff (s.card - 1) := by
          rw [hm, Polynomial.coeff_X_mul, Nat.add_sub_cancel]
        rw [hX, hsub1 hc_pos]; ring

private theorem isIntegral_int_multiset_sum {s : Multiset ℂ}
    (hs : ∀ z ∈ s, IsIntegral ℤ z) : IsIntegral ℤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simpa using (isIntegral_zero : IsIntegral ℤ (0 : ℂ))
  | cons z s ih =>
    rw [Multiset.sum_cons]
    exact (hs z (Multiset.mem_cons_self z s)).add
      (ih fun w hw ↦ hs w (Multiset.mem_cons_of_mem hw))

private theorem exists_int_eq_of_isIntegral_rat_cast {q : ℚ} (hq : IsIntegral ℤ (q : ℝ)) :
    ∃ k : ℤ, (k : ℚ) = q := by
  have hq' : IsIntegral ℤ (algebraMap ℚ ℝ q) := by simpa using hq
  have hq_rat : IsIntegral ℤ q := (isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := ℝ)).mp hq'
  simpa using (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp hq_rat

/-- Core algebraic-integer decomposition for **Theorem 6.6**: if `A` is an integral square matrix
with zero trace, then `matrixEnergy (A.map (Int.castRingHom ℝ)) = 2 * z₀` for an algebraic integer
`z₀ : ℝ` (`IsIntegral ℤ z₀`). -/
theorem exists_isIntegral_int_half_matrixEnergy {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℤ) (hTr : A.trace = 0) :
    ∃ z₀ : ℝ, IsIntegral ℤ z₀ ∧
      matrixEnergy (A.map (Int.castRingHom ℝ)) = 2 * z₀ := by
  let P : ℤ[X] := A.charpoly
  have hP_mon : P.Monic := Matrix.charpoly_monic A
  let P_C : ℂ[X] := (A.map (Int.castRingHom ℝ)).charpoly.map (algebraMap ℝ ℂ)
  have hP_C_eq : P_C = P.map (algebraMap ℤ ℂ) := by
    dsimp only [P_C, P]
    rw [Matrix.charpoly_map A (Int.castRingHom ℝ), Polynomial.map_map]
    exact congrArg (fun f ↦ P.map f) (Subsingleton.elim _ _)
  have hP_C_mon : P_C.Monic := hP_C_eq ▸ hP_mon.map (algebraMap ℤ ℂ)
  let M : Multiset ℂ := P_C.roots
  have hP_C_prod : (M.map fun t : ℂ ↦ Polynomial.X - Polynomial.C t).prod = P_C :=
    ((IsAlgClosed.splits P_C).eq_prod_roots_of_monic hP_C_mon).symm
  have hM_card : M.card = Fintype.card V := by
    rw [← (IsAlgClosed.splits P_C).natDegree_eq_card_roots, hP_C_eq,
      Polynomial.natDegree_map_eq_of_injective
        (Int.cast_injective : Function.Injective (algebraMap ℤ ℂ)),
      Matrix.charpoly_natDegree_eq_dim]
  have hM_int : ∀ z ∈ M, IsIntegral ℤ z := fun z hz ↦ by
    refine ⟨P, hP_mon, ?_⟩
    have hr : P_C.eval z = 0 := Polynomial.isRoot_of_mem_roots hz
    rwa [hP_C_eq, Polynomial.eval_map] at hr
  let conj : ℂ →+* ℂ := starRingEnd ℂ
  have hP_C_conj : P_C.map conj = P_C := by
    rw [hP_C_eq, Polynomial.map_map]; congr 1; ext k; simp [conj]
  have hM_conj : M.map conj = M := by
    have hmap_prod : ∀ s : Multiset ℂ,
        ((s.map fun t : ℂ ↦ Polynomial.X - Polynomial.C t).prod).map conj =
          ((s.map conj).map fun t : ℂ ↦ Polynomial.X - Polynomial.C t).prod := fun s ↦ by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.map_mul, ih, Multiset.map_cons,
          Multiset.map_cons, Multiset.prod_cons, Polynomial.map_sub, Polynomial.map_X,
          Polynomial.map_C]
    have h1 := congrArg (Polynomial.map conj) hP_C_prod
    rw [hP_C_conj, hmap_prod M] at h1
    have h2 := congrArg Polynomial.roots h1
    rwa [Polynomial.roots_multiset_prod_X_sub_C] at h2
  let posM : Multiset ℂ := M.filter fun z : ℂ ↦ 0 ≤ z.re
  let negM : Multiset ℂ := M.filter fun z : ℂ ↦ ¬ 0 ≤ z.re
  have hposM_conj : posM.map conj = posM := by
    dsimp only [posM]
    have hf := Multiset.filter_map (fun z : ℂ ↦ 0 ≤ z.re) conj M
    have hfc : M.filter ((fun z : ℂ ↦ 0 ≤ z.re) ∘ conj) = M.filter (fun z : ℂ ↦ 0 ≤ z.re) :=
      Multiset.filter_congr fun z _ ↦ by simp [conj]
    rw [hM_conj, hfc] at hf
    exact hf.symm
  let z_C : ℂ := posM.sum
  have hz_C_conj : conj z_C = z_C := by
    rw [show conj z_C = (posM.map conj).sum from map_multiset_sum conj posM, hposM_conj]
  have hz_C_im : z_C.im = 0 := by
    have him := congrArg Complex.im hz_C_conj
    simp only [conj, Complex.conj_im] at him; linarith
  let z₀ : ℝ := (posM.map Complex.re).sum
  have hz_C_re : z_C.re = z₀ := Complex.reAddGroupHom.map_multiset_sum posM
  have hz_C_eq : (algebraMap ℝ ℂ) z₀ = z_C := Complex.ext (by simp [hz_C_re]) (by simp [hz_C_im])
  have hz_C_int : IsIntegral ℤ z_C :=
    isIntegral_int_multiset_sum fun z hz ↦ hM_int z (Multiset.mem_filter.mp hz).1
  have hz₀_int : IsIntegral ℤ z₀ :=
    (isIntegral_algebraMap_iff (R := ℤ) (A := ℝ) (B := ℂ)).mp (hz_C_eq ▸ hz_C_int)
  have hM_sum : M.sum = 0 := by
    by_cases hne : Nonempty V
    · have hc1 : 1 ≤ M.card := by rw [hM_card]; exact Fintype.card_pos_iff.mpr hne
      have hcoeff := (multiset_prod_X_sub_C_coeff_aux M).2.2 hc1
      rw [hP_C_prod, hM_card, hP_C_eq, Polynomial.coeff_map] at hcoeff
      have htrP : P.coeff (Fintype.card V - 1) = 0 := by
        have ht := Matrix.trace_eq_neg_charpoly_coeff A
        rw [hTr] at ht; change (0 : ℤ) = -P.coeff (Fintype.card V - 1) at ht; omega
      rw [htrP, map_zero] at hcoeff
      exact neg_eq_zero.mp hcoeff.symm
    · rw [not_nonempty_iff] at hne
      have hc0 : M.card = 0 := by rw [hM_card, @Fintype.card_eq_zero V _ hne]
      rw [Multiset.card_eq_zero.mp hc0, Multiset.sum_zero]
  have hre_sum : (M.map Complex.re).sum = 0 := by
    have h := (Complex.reAddGroupHom.map_multiset_sum M).symm
    change (M.map Complex.re).sum = M.sum.re at h
    rw [h, hM_sum, Complex.zero_re]
  have hsplit : posM + negM = M := Multiset.filter_add_not _ M
  have hneg_sum : (negM.map Complex.re).sum = -z₀ := by
    rw [← hsplit, Multiset.map_add, Multiset.sum_add] at hre_sum
    dsimp [z₀] at hre_sum ⊢; linarith
  refine ⟨z₀, hz₀_int, ?_⟩
  rw [matrixEnergy_def, polyRealPartEnergy_def]
  change (M.map fun z : ℂ ↦ |z.re|).sum = 2 * z₀
  rw [← hsplit, Multiset.map_add, Multiset.sum_add]
  have hpos_abs : (posM.map fun z : ℂ ↦ |z.re|).sum = z₀ := by
    rw [Multiset.map_congr rfl fun z hz ↦ abs_of_nonneg (Multiset.mem_filter.mp hz).2]
  have hneg_abs : (negM.map fun z : ℂ ↦ |z.re|).sum = z₀ := by
    have hc : negM.map (fun z : ℂ ↦ |z.re|) = (negM.map Complex.re).map (- ·) := by
      rw [Multiset.map_map]
      exact Multiset.map_congr rfl fun z hz ↦
        abs_of_neg (lt_of_not_ge (Multiset.mem_filter.mp hz).2)
    have hsum_neg : ∀ s : Multiset ℝ, (s.map (- ·)).sum = -s.sum := fun s ↦ by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons x s ih => rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, ih]; ring
    rw [hc, hsum_neg, hneg_sum, neg_neg]
  rw [hpos_abs, hneg_abs]; ring

/-- **Theorem 6.6 `(I)` (power form)**: for an integral square matrix `A` with zero trace, its
real-part spectral energy `α = ∑ |Re z_j|` never satisfies `α^h = 2^t s` with `1 ≤ h`, `t < h`,
and `s` odd. -/
theorem matrixEnergy_int_zero_trace_pow_ne_two_pow_mul_odd {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℤ) (hTr : A.trace = 0) {h t s : ℕ}
    (_hh : 1 ≤ h) (ht : t < h) (hs : Odd s) :
    matrixEnergy (A.map (Int.castRingHom ℝ)) ^ h ≠ (2 : ℝ) ^ t * (s : ℝ) := by
  obtain ⟨z₀, hz₀, hα⟩ := exists_isIntegral_int_half_matrixEnergy A hTr
  intro hEq
  rw [hα, mul_pow] at hEq
  let l := h - t
  have hl1 : 1 ≤ l := by omega
  have hpow2 : (2 : ℝ) ^ h = (2 : ℝ) ^ t * (2 : ℝ) ^ l := by
    rw [← pow_add, show t + l = h by omega]
  have hz_pow : z₀ ^ h = (((s : ℚ) / (2 ^ l : ℚ) : ℚ) : ℝ) := by
    have h2t : (2 : ℝ) ^ t ≠ 0 := by positivity
    have h2l : (2 : ℝ) ^ l ≠ 0 := by positivity
    have h1 : (2 : ℝ) ^ l * z₀ ^ h = (s : ℝ) :=
      mul_left_cancel₀ h2t (by linear_combination -hpow2 * z₀ ^ h + hEq)
    push_cast; exact (eq_div_iff h2l).mpr (by linarith)
  have hz_int : IsIntegral ℤ (z₀ ^ h) := hz₀.pow h
  rw [hz_pow] at hz_int
  obtain ⟨k, hk⟩ := exists_int_eq_of_isIntegral_rat_cast hz_int
  have h2l_q : (2 : ℚ) ^ l ≠ 0 := by positivity
  have hk_mul : (k : ℚ) * (2 : ℚ) ^ l = (s : ℚ) := (eq_div_iff h2l_q).mp hk
  have hk_int : k * (2 : ℤ) ^ l = (s : ℤ) := by exact_mod_cast hk_mul
  have hdvd_l : (2 : ℤ) ∣ (2 : ℤ) ^ l := dvd_pow_self 2 (by omega : l ≠ 0)
  have hdvd_s : (2 : ℤ) ∣ (s : ℤ) := hk_int ▸ dvd_mul_of_dvd_right hdvd_l k
  have hdvd_nat : 2 ∣ s := Int.ofNat_dvd.mp hdvd_s
  rcases hs with ⟨m, rfl⟩; omega

/-- **Theorem 6.6 `(I)` (radical form)**: for an integral square matrix `A` with zero trace,
`matrixEnergy (A.map (Int.castRingHom ℝ)) ≠ (2^t * s) ^ (1 / h)` whenever `1 ≤ h`, `t < h`, and `s`
is odd. -/
theorem matrixEnergy_int_zero_trace_ne_two_pow_odd_rpow {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℤ) (hTr : A.trace = 0) {h t s : ℕ}
    (hh : 1 ≤ h) (ht : t < h) (hs : Odd s) :
    matrixEnergy (A.map (Int.castRingHom ℝ)) ≠
      ((2 : ℝ) ^ t * (s : ℝ)) ^ ((1 : ℝ) / (h : ℝ)) := by
  intro hEq
  have hpow := congrArg (fun x : ℝ ↦ x ^ h) hEq
  have hbase_nn : 0 ≤ (2 : ℝ) ^ t * (s : ℝ) := by positivity
  have hh0 : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast (((2 : ℝ) ^ t * (s : ℝ)) ^ ((1 : ℝ) / (h : ℝ))) h,
    ← Real.rpow_mul hbase_nn, one_div_mul_cancel hh0, Real.rpow_one] at hpow
  exact matrixEnergy_int_zero_trace_pow_ne_two_pow_mul_odd A hTr hh ht hs hpow

/-- **Theorem 6.6 `(II)` (power form)**: for an integral square matrix `A` with zero trace, `r ≥ 1`,
and any non-integral rational `q : ℚ` (`∀ k : ℤ, q ≠ k`), `α^r ≠ q`. -/
theorem matrixEnergy_int_zero_trace_pow_ne_nonintegral_rat {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℤ) (hTr : A.trace = 0) {r : ℕ} (_hr : 1 ≤ r)
    {q : ℚ} (hq : ∀ k : ℤ, q ≠ k) :
    matrixEnergy (A.map (Int.castRingHom ℝ)) ^ r ≠ (q : ℝ) := by
  obtain ⟨z₀, hz₀, hα⟩ := exists_isIntegral_int_half_matrixEnergy A hTr
  have h2_int : IsIntegral ℤ (2 : ℝ) := by
    simpa using (isIntegral_algebraMap (R := ℤ) (A := ℝ) (x := (2 : ℤ)))
  have hα_int : IsIntegral ℤ (matrixEnergy (A.map (Int.castRingHom ℝ))) := hα ▸ h2_int.mul hz₀
  intro hEq
  have hq_int : IsIntegral ℤ (q : ℝ) := hEq ▸ hα_int.pow r
  obtain ⟨k, hk⟩ := exists_int_eq_of_isIntegral_rat_cast hq_int
  exact hq k hk.symm

/-- **Theorem 6.6 `(II)` (radical form)**: for an integral square matrix `A` with zero trace,
`r ≥ 1`, and any nonnegative non-integral rational `q : ℚ` (`0 ≤ q`, `∀ k : ℤ, q ≠ k`),
`matrixEnergy (A.map (Int.castRingHom ℝ)) ≠ q ^ (1 / r)`. -/
theorem matrixEnergy_int_zero_trace_ne_nonintegral_rat_rpow {V : Type*}
    [Fintype V] [DecidableEq V] (A : Matrix V V ℤ) (hTr : A.trace = 0) {r : ℕ} (hr : 1 ≤ r)
    {q : ℚ} (hq0 : 0 ≤ q) (hq : ∀ k : ℤ, q ≠ k) :
    matrixEnergy (A.map (Int.castRingHom ℝ)) ≠ (q : ℝ) ^ ((1 : ℝ) / (r : ℝ)) := by
  intro hEq
  have hpow := congrArg (fun x : ℝ ↦ x ^ r) hEq
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Rat.cast_nonneg.mpr hq0
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast ((q : ℝ) ^ ((1 : ℝ) / (r : ℝ))) r, ← Real.rpow_mul hq_nn,
    one_div_mul_cancel hr0, Real.rpow_one] at hpow
  exact matrixEnergy_int_zero_trace_pow_ne_nonintegral_rat A hTr hr hq hpow

namespace SignedDigraph

private theorem adjMatrix_int_trace_eq_zero {V : Type*} [Fintype V]
    {S : SignedDigraph V} (hS : S.IsLoopless) : (S.adjMatrix ℤ).trace = 0 := by
  rw [Matrix.trace, Finset.sum_eq_zero]
  exact fun v _ ↦ hS.adjMatrix_diag ℤ v

/-- **Theorem 6.7 `(I)` (power form)**: for any loopless finite sidigraph `S`, `E(S)^h ≠ 2^t s`
whenever `1 ≤ h`, `t < h`, and `s` is odd. -/
theorem energy_pow_ne_two_pow_mul_odd {V : Type*} [Fintype V] [DecidableEq V]
    {S : SignedDigraph V} (hS : S.IsLoopless) {h t s : ℕ}
    (hh : 1 ≤ h) (ht : t < h) (hs : Odd s) :
    S.energy ^ h ≠ (2 : ℝ) ^ t * (s : ℝ) := by
  rw [S.energy_def, ← S.adjMatrix_map (Int.castRingHom ℝ)]
  exact matrixEnergy_int_zero_trace_pow_ne_two_pow_mul_odd (S.adjMatrix ℤ)
    (adjMatrix_int_trace_eq_zero hS) hh ht hs

/-- **Theorem 6.7 `(I)` (radical form)**: the energy of a loopless finite sidigraph `S` is never of
the form `(2^t s) ^ (1 / h)` with `1 ≤ h`, `t < h`, and `s` odd. -/
theorem energy_ne_two_pow_odd_rpow {V : Type*} [Fintype V] [DecidableEq V]
    {S : SignedDigraph V} (hS : S.IsLoopless) {h t s : ℕ}
    (hh : 1 ≤ h) (ht : t < h) (hs : Odd s) :
    S.energy ≠ ((2 : ℝ) ^ t * (s : ℝ)) ^ ((1 : ℝ) / (h : ℝ)) := by
  rw [S.energy_def, ← S.adjMatrix_map (Int.castRingHom ℝ)]
  exact matrixEnergy_int_zero_trace_ne_two_pow_odd_rpow (S.adjMatrix ℤ)
    (adjMatrix_int_trace_eq_zero hS) hh ht hs

/-- **Theorem 6.7 `(II)` (power form)**: for any loopless finite sidigraph `S`, `r ≥ 1`, and any
non-integral rational `q : ℚ`, `E(S)^r ≠ q`. -/
theorem energy_pow_ne_nonintegral_rat {V : Type*} [Fintype V] [DecidableEq V]
    {S : SignedDigraph V} (hS : S.IsLoopless) {r : ℕ} (hr : 1 ≤ r)
    {q : ℚ} (hq : ∀ k : ℤ, q ≠ k) :
    S.energy ^ r ≠ (q : ℝ) := by
  rw [S.energy_def, ← S.adjMatrix_map (Int.castRingHom ℝ)]
  exact matrixEnergy_int_zero_trace_pow_ne_nonintegral_rat (S.adjMatrix ℤ)
    (adjMatrix_int_trace_eq_zero hS) hr hq

/-- **Theorem 6.7 `(II)` (radical form)**: the energy of a loopless finite sidigraph `S` is never
of the form `q ^ (1 / r)` for `r ≥ 1` and a nonnegative non-integral rational `q : ℚ`. -/
theorem energy_ne_nonintegral_rat_rpow {V : Type*} [Fintype V] [DecidableEq V]
    {S : SignedDigraph V} (hS : S.IsLoopless) {r : ℕ} (hr : 1 ≤ r)
    {q : ℚ} (hq0 : 0 ≤ q) (hq : ∀ k : ℤ, q ≠ k) :
    S.energy ≠ (q : ℝ) ^ ((1 : ℝ) / (r : ℝ)) := by
  rw [S.energy_def, ← S.adjMatrix_map (Int.castRingHom ℝ)]
  exact matrixEnergy_int_zero_trace_ne_nonintegral_rat_rpow (S.adjMatrix ℤ)
    (adjMatrix_int_trace_eq_zero hS) hr hq0 hq

end SignedDigraph

end ExcludedEnergies

end Papers.arxiv_1309_6266
