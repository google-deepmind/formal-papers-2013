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

public import Papers.arxiv_1309_6266.CycleBalance

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Zero-Energy Sidigraphs and Standard Section 2 Examples

This module formalizes the zero-energy examples and standard families of Section 2 (plus
Figure 2 from Section 6) of S. Pirzada and Mushtaq A. Bhat, *Energy of signed digraphs*
(`arXiv:1309.6266v1`), under standard Lean axioms.

## Main declarations

- **Matrix nilpotency helper**: `matrix_charpoly_eq_X_pow_of_isNilpotent`,
  `matrix_charpoly_eq_X_pow_of_pow_eq_zero`.
- **Section 2 examples (`2.2`–`2.6`, Figure 1, Figure 2)**: `SignedDigraph.fig1Sidigraph`,
  `SignedDigraph.fig1Sidigraph_charpoly`,
  `SignedDigraph.fig1Sidigraph_eigenvalues_neg_one_not_one`,
  `SignedDigraph.fig1Sidigraph_energy`,
  `SignedDigraph.IsAcyclic.charpoly_eq_X_pow`, `SignedDigraph.IsAcyclic.energy_eq_zero`,
  `SignedDigraph.isSkewSymmetric_root_re_eq_zero`,
  `SignedDigraph.IsSkewSymmetric.energy_eq_zero`, `SignedDigraph.skewStar_charpoly`,
  `SignedDigraph.skewStar_energy_eq_zero`, `SignedDigraph.skewComplete_four_charpoly`,
  `SignedDigraph.not_isCospectral_skewComplete_four_skewStar_four`,
  `SignedDigraph.posCycle_charpoly`, `SignedDigraph.negCycle_charpoly`,
  `SignedDigraph.unicyclicTailCycle_charpoly`,
  `SignedDigraph.unicyclicTailCycle_four_three_charpoly_ne_swapped`,
  `SignedDigraph.unicyclicTailCycle_energy`, `SignedDigraph.fig2S1`, `SignedDigraph.fig2S2`,
  `SignedDigraph.fig2S1_charpoly`, `SignedDigraph.fig2S2_charpoly`,
  `SignedDigraph.fig2S1_isCospectral_fig2S2`, `SignedDigraph.fig2S1_energy`,
  `SignedDigraph.fig2S2_energy`, `SignedDigraph.not_nonempty_iso_fig2S1_fig2S2`.

## Source correspondence

- Section 2 (`arXiv:1309.6266v1`): Examples 2.2 (Figure 1), 2.3, 2.4, 2.5, and 2.6 (`P_n^l`
  specialization; general unique-cycle result is in
  `Papers.arxiv_1309_6266.StrongComponents`).
- Section 6 (`arXiv:1309.6266v1`): Figure 2 (`S_1`, `S_2` non-isomorphic cospectral zero-energy
  pair).

## Formalization Notes

- Example 2.2 lists `+1` instead of `-1` among the roots of `x^7 (x^3 + 1)` (`E(S) = 2` holds).
- Example 2.4 attributes `\phi_{S_n}(x) = x^{n-2}(x^2 + (n-1))` to skew-symmetric sidigraphs
  `S_n` and concludes all skew-symmetric sidigraphs are cospectral; this holds for the
  skew-symmetric star `skewStar n`, while `skewComplete 4` has characteristic polynomial
  `x^4 + 6x^2 + 1` and is not cospectral with `skewStar 4`.
- Example 2.6 writes `x^n + (-1)^{[s]} x^r = x^r (x^{n-r} + (-1)^{[s]})`, swapping the exponents
  `r` and `n - r`; the true characteristic polynomial is `x^{n-r} (x^r + (-1)^{[s]})`
  (`unicyclicTailCycle_four_three_charpoly_ne_swapped`).
-/

public section

open scoped Polynomial Matrix

namespace Papers.arxiv_1309_6266

/-! ### 1. Nilpotency, Acyclic Sidigraphs, Skew-Symmetric Sidigraphs, and Cycles -/

section BasicSpectra

theorem matrix_charpoly_eq_X_pow_of_isNilpotent {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] [IsDomain R] {M : Matrix n n R} (hM : IsNilpotent M) :
    M.charpoly = Polynomial.X ^ Fintype.card n :=
  sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hM).eq_zero

theorem matrix_charpoly_eq_X_pow_of_pow_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} {k : ℕ} (hk : M ^ k = 0) :
    M.charpoly = Polynomial.X ^ Fintype.card n :=
  matrix_charpoly_eq_X_pow_of_isNilpotent ⟨k, hk⟩

namespace SignedDigraph

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem charpoly_eq_of_monic_of_skewCharpolyCoeff (S : SignedDigraph V) {P : ℝ[X]}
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

/-- Every acyclic finite sidigraph has characteristic polynomial `x^n`. -/
theorem IsAcyclic.charpoly_eq_X_pow {S : SignedDigraph V} (h : S.IsAcyclic) :
    S.charpoly = Polynomial.X ^ Fintype.card V := by
  classical
  have hzero : ∀ k : ℕ, k ≠ 0 → (S.adjMatrix ℝ).skewCharpolyCoeff k = 0 := by
    intro k hk
    rw [S.skewCharpolyCoeff_eq_sum_linearSubdigraphs k]
    refine Finset.sum_eq_zero fun L hL ↦ ?_
    exfalso
    have hL' := mem_linearSubdigraphs_iff.mp hL
    have hne : L.arcs.Nonempty := Finset.card_pos.mp (hL'.2.2.symm ▸ Nat.pos_of_ne_zero hk)
    rcases hne with ⟨e, he⟩
    have hZ : L.cycleOfArc e ∈ L.cycles := LinearSubdigraph.mem_cycles_iff.mpr ⟨e, he, rfl⟩
    obtain ⟨C, hC, _, _⟩ := cycle_exists_isDirectedCycle'_of_mem_cycles hL' hZ
    rcases isDirectedCycle'_iff_forall.mp hC with ⟨hneC, _, hadj⟩
    have hpos : 0 < C.length := List.length_pos_iff.mpr hneC
    have hreach : Relation.TransGen S.digraph.Adj C[0] C[0] := by
      have hstep : ∀ m : ℕ, 0 < m →
          Relation.TransGen S.digraph.Adj C[0] (C[m % C.length]'(Nat.mod_lt _ hpos)) := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih =>
          by_cases hm0 : m = 0
          · subst hm0
            exact Relation.TransGen.single (by simpa using hadj 0 hpos)
          · have ih' := ih (by omega)
            have ha := hadj (m % C.length) (Nat.mod_lt _ hpos)
            have hmod : ((m % C.length) + 1) % C.length = (m + 1) % C.length := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have ha' : S.digraph.Adj (C[m % C.length]'(Nat.mod_lt _ hpos))
                (C[(m + 1) % C.length]'(Nat.mod_lt _ hpos)) := by
              simpa [hmod] using ha
            exact Relation.TransGen.tail ih' ha'
      simpa using hstep C.length hpos
    exact h C[0] hreach
  rw [charpoly_def, Matrix.charpoly_eq_sum_skewCharpolyCoeff]
  rw [Finset.sum_eq_single 0]
  · simp [Matrix.skewCharpolyCoeff_zero]
  · intro k _ hk
    simp [hzero k hk]
  · simp

/-- Every acyclic finite sidigraph has zero energy. -/
theorem IsAcyclic.energy_eq_zero {S : SignedDigraph V} (h : S.IsAcyclic) : S.energy = 0 := by
  rw [energy_def, matrixEnergy_def, ← charpoly_def, h.charpoly_eq_X_pow, Polynomial.map_pow,
    Polynomial.map_X, polyRealPartEnergy_X_pow]

/-- Every eigenvalue of a skew-symmetric real matrix has real part zero. -/
theorem isSkewSymmetric_root_re_eq_zero {M : Matrix V V ℝ} (hM : Mᵀ = -M)
    {z : ℂ} (hz : z ∈ (M.map (algebraMap ℝ ℂ)).charpoly.roots) : z.re = 0 := by
  have hroot : (M.map (algebraMap ℝ ℂ)).charpoly.IsRoot z := Polynomial.isRoot_of_mem_roots hz
  have hdet : (Matrix.scalar V z - M.map (algebraMap ℝ ℂ)).det = 0 := by
    rw [← Matrix.eval_charpoly (M.map (algebraMap ℝ ℂ)) z, Polynomial.IsRoot.eq_zero hroot]
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hv_eig : M.map (algebraMap ℝ ℂ) *ᵥ v = z • v := by
    have hsub : z • v - M.map (algebraMap ℝ ℂ) *ᵥ v = 0 := by
      ext i
      have hi := congrFun hv_ker i
      simpa [Matrix.sub_mulVec, Matrix.scalar_apply, Matrix.diagonal_mulVec_single, Pi.sub_apply,
        smul_eq_mul] using hi
    exact (sub_eq_zero.mp hsub).symm
  let s : ℂ := star v ⬝ᵥ v
  have hs_ne : s ≠ 0 := by
    intro hs0
    have hsum : ∑ i : V, Complex.normSq (v i) = 0 := by
      have hre := congrArg Complex.re hs0
      simpa [s, dotProduct, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply,
        sub_neg_eq_add] using hre
    have hzero : ∀ i : V, v i = 0 := fun i ↦ Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ Complex.normSq_nonneg (v j)).mp
        hsum i (Finset.mem_univ i))
    exact hv_ne (funext hzero)
  have hstar_s : star s = s := by
    simp only [s, dotProduct, star_sum, star_mul']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  have hzs : star v ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ v) = z * s := by
    rw [hv_eig, dotProduct_smul, smul_eq_mul, mul_comm]
  have hconj : star (star v ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ v)) =
      -(star v ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ v)) := by
    simp only [dotProduct, Matrix.mulVec, star_sum, star_mul', Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hij := congrFun (congrFun hM j) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hij
    have hreal : star ((algebraMap ℝ ℂ) (M i j)) = (algebraMap ℝ ℂ) (M i j) := by
      simp [Complex.conj_ofReal]
    rw [Matrix.map_apply, Matrix.map_apply, hreal, hij]
    have hss : star (star v i) = v i := star_star (v i)
    rw [hss]
    simp only [map_neg, neg_mul, mul_neg, Pi.star_apply]
    ring
  rw [hzs, star_mul, hstar_s, mul_comm s (star z)] at hconj
  have hneg : star z = -z := mul_right_cancel₀ hs_ne (by simpa [mul_comm] using hconj)
  have hre := congrArg Complex.re hneg
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
  linarith

/-- Every skew-symmetric finite sidigraph has zero energy. -/
theorem IsSkewSymmetric.energy_eq_zero {S : SignedDigraph V} (h : S.IsSkewSymmetric) :
    S.energy = 0 := by
  rw [energy_def, matrixEnergy_def, polyRealPartEnergy_def]
  refine Multiset.sum_eq_zero fun r hr ↦ ?_
  rcases Multiset.mem_map.mp hr with ⟨z, hz, rfl⟩
  have hT := isSkewSymmetric_iff_transpose_eq_neg_real.mp h
  rw [← Matrix.charpoly_map (S.adjMatrix ℝ) (algebraMap ℝ ℂ)] at hz
  simp [isSkewSymmetric_root_re_eq_zero hT hz]

/-- Characteristic polynomial of the skew-symmetric star `{\bf S}_n` for `n ≥ 2`:
`\phi_{{\bf S}_n}(x) = x^{n-2}(x^2 + (n-1))`. -/
theorem skewStar_charpoly {n : ℕ} (hn : 2 ≤ n) :
    (skewStar n).charpoly =
      Polynomial.X ^ (n - 2) * (Polynomial.X ^ 2 + Polynomial.C ((n : ℝ) - 1)) := by
  classical
  have : NeZero n := ⟨by omega⟩
  let P : ℝ[X] := Polynomial.X ^ (n - 2) * (Polynomial.X ^ 2 + Polynomial.C ((n : ℝ) - 1))
  have hmon : P.Monic :=
    (Polynomial.monic_X_pow _).mul
      (Polynomial.monic_X_pow_add_C _ (by norm_num : (2 : ℕ) ≠ 0))
  have hdegP : P.natDegree = n := by
    have h2 : (Polynomial.X ^ 2 + Polynomial.C ((n : ℝ) - 1)).natDegree = 2 :=
      Polynomial.natDegree_X_pow_add_C
    rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero)
      (Polynomial.monic_X_pow_add_C _ (by norm_num : (2 : ℕ) ≠ 0)).ne_zero,
      Polynomial.natDegree_X_pow, h2]
    omega
  have hP_coeff : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      P.coeff (n - k) = if k = 2 then (n : ℝ) - 1 else 0 := by
    intro k hk1 hkn
    have hexp : P = Polynomial.X ^ n + ((n : ℝ) - 1) • Polynomial.X ^ (n - 2) := by
      dsimp [P]
      rw [mul_add, ← pow_add, show n - 2 + 2 = n by omega, mul_comm (Polynomial.X ^ (n - 2)),
        Polynomial.smul_eq_C_mul]
    rw [hexp, Polynomial.coeff_add, Polynomial.coeff_X_pow, AddMonoidAlgebra.coeff_smul_apply,
      Polynomial.coeff_X_pow, smul_eq_mul]
    by_cases hk2 : k = 2
    · subst hk2; simp [show n - 2 ≠ n by omega]
    · have hne1 : n - k ≠ n := by omega
      have hne2 : n - k ≠ n - 2 := by omega
      simp [hk2, hne1, hne2]
  have hstar_arcs : ∀ {k : ℕ} {L : LinearSubdigraph (Fin n)},
      (skewStar n).IsLinearSubdigraph k L → 1 ≤ k →
      ∃ j : Fin n, j.1 ≠ 0 ∧ L.arcs = {(0, j), (j, 0)} := by
    intro k L hL hk1
    have hadj_or : ∀ e ∈ L.arcs, (e.1.1 = 0 ∧ e.2.1 ≠ 0) ∨ (e.2.1 = 0 ∧ e.1.1 ≠ 0) := by
      intro e he
      have ha := hL.1 e he
      rw [digraph_adj, skewStar_arcSign] at ha
      by_cases h1 : e.1.1 = 0 ∧ e.2.1 ≠ 0
      · exact Or.inl h1
      · by_cases h2 : e.2.1 = 0 ∧ e.1.1 ≠ 0
        · exact Or.inr h2
        · exfalso
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h2)] at ha
          exact Bool.false_ne_true ha
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (hL.2.2.symm ▸ hk1)
    have h0_fst : (0 : Fin n) ∈ L.arcs.image Prod.fst := by
      rcases hadj_or e₀ he₀ with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact Finset.mem_image.mpr ⟨e₀, he₀, Fin.ext h1⟩
      · rw [hL.2.1.2.2]
        exact Finset.mem_image.mpr ⟨e₀, he₀, Fin.ext h2⟩
    have h0_snd : (0 : Fin n) ∈ L.arcs.image Prod.snd := hL.2.1.2.2 ▸ h0_fst
    rcases Finset.mem_image.mp h0_fst with ⟨⟨a₀, j⟩, haj, ha0⟩
    rcases Finset.mem_image.mp h0_snd with ⟨⟨i, b₀⟩, hib, hb0⟩
    have ha0' : a₀ = 0 := ha0
    have hb0' : b₀ = 0 := hb0
    subst a₀; subst b₀
    have hj_ne : j.1 ≠ 0 := by
      rcases hadj_or (0, j) haj with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact absurd rfl h
    have hj_in : j ∈ L.arcs.image Prod.fst := by
      rw [hL.2.1.2.2]; exact Finset.mem_image.mpr ⟨(0, j), haj, rfl⟩
    rcases Finset.mem_image.mp hj_in with ⟨⟨j', y⟩, hjy, hjj'⟩
    have hjj'' : j' = j := hjj'
    subst j'
    have hy0 : y = 0 := by
      rcases hadj_or (j, y) hjy with ⟨h, _⟩ | ⟨h, _⟩
      · exact absurd h hj_ne
      · exact Fin.ext h
    subst y
    have hij : i = j := congrArg Prod.fst (hL.2.1.2.1 hib hjy rfl)
    subst i
    refine ⟨j, hj_ne, ?_⟩
    ext ⟨u, v⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro huv
      rcases hadj_or (u, v) huv with ⟨h1, _⟩ | ⟨h2, _⟩
      · left
        have hu0 : u = 0 := Fin.ext h1
        subst hu0
        exact ⟨rfl, congrArg Prod.snd (hL.2.1.1 huv haj rfl)⟩
      · right
        have hv0 : v = 0 := Fin.ext h2
        subst hv0
        exact ⟨congrArg Prod.fst (hL.2.1.2.1 huv hjy rfl), rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact haj
      · exact hjy
  refine charpoly_eq_of_monic_of_skewCharpolyCoeff (P := P) (skewStar n) hmon
    (by rw [hdegP, Fintype.card_fin]) ?_
  intro k hk1 hkn
  rw [Fintype.card_fin] at hkn ⊢
  rw [hP_coeff k hk1 hkn, (skewStar n).skewCharpolyCoeff_eq_sum_linearSubdigraphs k]
  by_cases hk2 : k = 2
  · subst hk2
    simp only [↓reduceIte]
    let pairOf : {j : Fin n // j.1 ≠ 0} → LinearSubdigraph (Fin n) :=
      fun j ↦ ⟨{(0, j.1), (j.1, 0)}⟩
    have hpair_lin : ∀ j : {j : Fin n // j.1 ≠ 0},
        LinearSubdigraph.IsLinearArcSet (pairOf j).arcs := by
      intro j
      have hj0 : (0 : Fin n) ≠ j.1 := fun h ↦ j.2 (congrArg Fin.val h).symm
      refine ⟨?_, ?_, ?_⟩
      · intro e₁ h1 e₂ h2 hf
        rw [Finset.mem_coe] at h1 h2
        change e₁ ∈ ({(0, j.1), (j.1, 0)} : Finset (Fin n × Fin n)) at h1
        change e₂ ∈ ({(0, j.1), (j.1, 0)} : Finset (Fin n × Fin n)) at h2
        rw [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
          first | rfl | exact absurd hf hj0 | exact absurd hf.symm hj0
      · intro e₁ h1 e₂ h2 hs
        rw [Finset.mem_coe] at h1 h2
        change e₁ ∈ ({(0, j.1), (j.1, 0)} : Finset (Fin n × Fin n)) at h1
        change e₂ ∈ ({(0, j.1), (j.1, 0)} : Finset (Fin n × Fin n)) at h2
        rw [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
          first | rfl | exact absurd hs hj0.symm | exact absurd hs.symm hj0.symm
      · ext x; simp [pairOf]; tauto
    have hbij : ∑ L ∈ (skewStar n).linearSubdigraphs 2,
          (-1 : ℝ) ^ L.componentCount * ∏ Z ∈ L.cycles, ((skewStar n).cycleSign Z : ℝ) =
        ∑ j : {j : Fin n // j.1 ≠ 0}, (1 : ℝ) := by
      symm
      refine Finset.sum_bij (fun (j : {j : Fin n // j.1 ≠ 0}) _ ↦ pairOf j) ?_ ?_ ?_ ?_
      · intro j _
        have hj0 : (0 : Fin n) ≠ j.1 := fun h ↦ j.2 (congrArg Fin.val h).symm
        refine mem_linearSubdigraphs_iff.mpr ⟨?_, hpair_lin j, ?_⟩
        · rintro ⟨u, v⟩ huv
          change (u, v) ∈ ({(0, j.1), (j.1, 0)} : Finset (Fin n × Fin n)) at huv
          rw [Finset.mem_insert, Finset.mem_singleton] at huv
          rcases huv with huv | huv
          · rw [huv]; simp [digraph_adj, skewStar_arcSign, j.2]
          · rw [huv]; simp [digraph_adj, skewStar_arcSign, j.2]
        · change ({(0, j.1), (j.1, 0)} : Finset (Fin n × Fin n)).card = 2
          rw [Finset.card_pair (fun h ↦ hj0 (congrArg Prod.fst h))]
      · intro j₁ _ j₂ _ hEq
        have hm : (0, j₁.1) ∈ (pairOf j₂).arcs := by
          rw [← hEq]; simp [pairOf]
        change (0, j₁.1) ∈ ({(0, j₂.1), (j₂.1, 0)} : Finset (Fin n × Fin n)) at hm
        rw [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h
        · exact Subtype.ext (congrArg Prod.snd h)
        · exact absurd (congrArg Fin.val (congrArg Prod.fst h)).symm j₂.2
      · intro L hL
        obtain ⟨j, hj, hEq⟩ := hstar_arcs (mem_linearSubdigraphs_iff.mp (Finset.mem_coe.mp hL))
          (by decide)
        exact ⟨⟨j, hj⟩, Finset.mem_coe.mpr (Finset.mem_univ _), LinearSubdigraph.ext hEq.symm⟩
      · intro j _
        have hj0 : (0 : Fin n) ≠ j.1 := fun h ↦ j.2 (congrArg Fin.val h).symm
        have hp0 : (pairOf j).toPerm 0 = j.1 :=
          LinearSubdigraph.toPerm_eq_of_mem (hpair_lin j) (by simp [pairOf])
        have hsc : (pairOf j).toPerm.SameCycle 0 j.1 := ⟨1, by simpa using hp0⟩
        have hcycs : (pairOf j).cycles = {(pairOf j).arcs} := by
          ext Z
          simp only [LinearSubdigraph.mem_cycles_iff, Finset.mem_singleton]
          constructor
          · rintro ⟨e, he, rfl⟩
            ext a
            simp only [LinearSubdigraph.mem_cycleOfArc_iff]
            refine ⟨fun h ↦ h.1, fun ha ↦ ⟨ha, ?_⟩⟩
            change e ∈ ({(0, j.1), (j.1, 0)} : Finset (Fin n × Fin n)) at he
            change a ∈ ({(0, j.1), (j.1, 0)} : Finset (Fin n × Fin n)) at ha
            rw [Finset.mem_insert, Finset.mem_singleton] at he ha
            rcases he with rfl | rfl <;> rcases ha with rfl | rfl
            · exact Equiv.Perm.SameCycle.rfl
            · exact hsc
            · exact hsc.symm
            · exact Equiv.Perm.SameCycle.rfl
          · intro rfl
            refine ⟨(0, j.1), by simp [pairOf], ?_⟩
            ext a
            simp only [LinearSubdigraph.mem_cycleOfArc_iff]
            refine ⟨fun h ↦ h.1, fun ha ↦ ⟨ha, ?_⟩⟩
            change a ∈ ({(0, j.1), (j.1, 0)} : Finset (Fin n × Fin n)) at ha
            rw [Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl
            · exact Equiv.Perm.SameCycle.rfl
            · exact hsc
        have hcomp : (pairOf j).componentCount = 1 := by
          rw [LinearSubdigraph.componentCount_def, hcycs, Finset.card_singleton]
        have hcsign : (skewStar n).cycleSign (pairOf j).arcs = -1 := by
          rw [cycleSign_def]
          have hne_arc : ((0 : Fin n), j.1) ≠ (j.1, 0) := fun h ↦ hj0 (congrArg Prod.fst h)
          rw [Finset.prod_pair hne_arc]
          have hs0 : (skewStar n).sign 0 j.1 = 1 := by simp [sign_def, j.2]
          have hs1 : (skewStar n).sign j.1 0 = -1 := by simp [sign_def, j.2]
          rw [hs0, hs1]; norm_num
        rw [hcomp, hcycs, Finset.prod_singleton, hcsign]
        norm_num
    rw [hbij, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hzero_card : Fintype.card {j : Fin n // j.1 = 0} = 1 := by
      rw [Fintype.card_eq_one_iff]
      exact ⟨⟨0, rfl⟩, fun ⟨x, hx⟩ ↦ Subtype.ext (Fin.ext hx)⟩
    have hcard : Fintype.card {j : Fin n // j.1 ≠ 0} = n - 1 := by
      rw [Fintype.card_subtype_compl (fun j : Fin n ↦ j.1 = 0), hzero_card, Fintype.card_fin]
    rw [hcard, Nat.cast_sub (by omega), Nat.cast_one]
  · simp only [hk2, ↓reduceIte]
    refine Finset.sum_eq_zero fun L hL ↦ ?_
    exfalso
    have hL' := mem_linearSubdigraphs_iff.mp hL
    obtain ⟨j, hj, hEq⟩ := hstar_arcs hL' hk1
    have hj0 : (0 : Fin n) ≠ j := fun h ↦ hj (congrArg Fin.val h).symm
    have hcard : L.arcs.card = 2 := by
      rw [hEq, Finset.card_pair (fun h ↦ hj0 (congrArg Prod.fst h))]
    exact hk2 (hL'.2.2.symm.trans hcard)

/-- Energy of the skew-symmetric star `{\bf S}_n` equals `0`. -/
theorem skewStar_energy_eq_zero (n : ℕ) : (skewStar n).energy = 0 :=
  (isSkewSymmetric_skewStar n).energy_eq_zero

/-- The skew-symmetric complete tournament on `4` vertices has characteristic polynomial
`x^4 + 6 x^2 + 1` (distinct from `x^2 (x^2 + 3)`), showing that not all skew-symmetric
sidigraphs of the same order are cospectral. -/
theorem skewComplete_four_charpoly :
    (skewComplete 4).charpoly =
      Polynomial.X ^ 4 + 6 * Polynomial.X ^ 2 + 1 := by
  let P : ℝ[X] := Polynomial.X ^ 4 + 6 * Polynomial.X ^ 2 + 1
  have hC6 : (6 : ℝ[X]) = Polynomial.C (6 : ℝ) := (map_ofNat (Polynomial.C : ℝ →+* ℝ[X]) 6).symm
  have hdeg2 : (6 * Polynomial.X ^ 2 : ℝ[X]).degree < (Polynomial.X ^ 4 : ℝ[X]).degree := by
    rw [hC6, Polynomial.degree_C_mul_X_pow 2 (by norm_num : (6 : ℝ) ≠ 0), Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr (by decide)
  have hmon : P.Monic := by
    dsimp [P]
    refine ((Polynomial.monic_X_pow 4).add_of_left hdeg2).add_of_left ?_
    rw [Polynomial.degree_one, Polynomial.degree_add_eq_left_of_degree_lt hdeg2,
      Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr (by decide)
  have hdegP : P.natDegree = 4 := by
    dsimp [P]
    have hd1 : (Polynomial.X ^ 4 + 6 * Polynomial.X ^ 2 : ℝ[X]).natDegree = 4 := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow 4
      · rw [hC6, Polynomial.natDegree_C_mul_X_pow 2 (6 : ℝ) (by norm_num),
          Polynomial.natDegree_X_pow]
        decide
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact hd1
    · rw [hd1, Polynomial.natDegree_one]; decide
  have hM : (skewComplete 4).adjMatrix ℝ = ((skewComplete 4).adjMatrix ℤ).map (Int.castRingHom ℝ) :=
    (adjMatrix_map (S := skewComplete 4) (Int.castRingHom ℝ)).symm
  have hS : ((skewComplete 4).adjMatrix ℝ)ᵀ = -(skewComplete 4).adjMatrix ℝ :=
    isSkewSymmetric_iff_transpose_eq_neg_real.mp (isSkewSymmetric_skewComplete 4)
  refine charpoly_eq_of_monic_of_skewCharpolyCoeff (P := P) (skewComplete 4) hmon
    (by rw [hdegP, Fintype.card_fin]) ?_
  intro k hk1 hkn
  rw [Fintype.card_fin] at hkn ⊢
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  have hP : ∀ m : ℕ, P.coeff m =
      if m = 4 then 1 else if m = 2 then 6 else if m = 0 then 1 else 0 := by
    intro m
    dsimp only [P]
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow, hC6,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_one]
    rcases m with _ | _ | _ | _ | _ | m <;> norm_num
  rw [hP (4 - k)]
  rcases hk_cases with rfl | rfl | rfl | rfl
  · rw [Matrix.skewCharpolyCoeff_eq_zero_of_transpose_eq_neg_of_odd (fun _ hx ↦ by linarith) hS
      (by decide)]
    norm_num
  · rw [Matrix.skewCharpolyCoeff_eq_sum_minors _ (by decide)]
    simp only [show ¬ (4 - 2 = 4) by decide, ↓reduceIte, show 4 - 2 = 2 by decide]
    norm_num
    have hmZ : (∑ s ∈ (Finset.univ : Finset (Finset (Fin 4))).filter (·.card = 2),
        (((skewComplete 4).adjMatrix ℤ).submatrix (fun i : s ↦ i.1) (fun i : s ↦ i.1)).det) =
        6 := by decide
    have hcast := congrArg (Int.cast (R := ℝ)) hmZ
    push_cast at hcast
    rw [← hcast]
    have hfilt : (Finset.univ : Finset (Finset (Fin 4))).filter (·.card = 2) =
        Finset.powersetCard 2 Finset.univ := by
      ext s; simp
    rw [← hfilt]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hsub : ((skewComplete 4).adjMatrix ℝ).submatrix (fun i : s ↦ i.1) (fun i : s ↦ i.1) =
        ((Int.castRingHom ℝ).mapMatrix
          (((skewComplete 4).adjMatrix ℤ).submatrix (fun i : s ↦ i.1) (fun i : s ↦ i.1))) := by
      ext i j; simp [hM]
    rw [hsub, ← RingHom.map_det]
    simpa using (RingHom.map_det (Int.castRingHom ℝ)
      (((skewComplete 4).adjMatrix ℤ).submatrix (fun i : s ↦ i.1) (fun i : s ↦ i.1)))
  · rw [Matrix.skewCharpolyCoeff_eq_zero_of_transpose_eq_neg_of_odd (fun _ hx ↦ by linarith) hS
      (by decide)]
    norm_num
  · rw [Matrix.skewCharpolyCoeff_eq_sum_minors _ (by decide)]
    simp only [show ¬ (4 - 4 = 4) by decide, show ¬ (4 - 4 = 2) by decide, ↓reduceIte]
    norm_num
    have hdetZ : ((skewComplete 4).adjMatrix ℤ).det = 1 := by decide
    have hcast := congrArg (Int.cast (R := ℝ)) hdetZ
    have hsing : Finset.powersetCard 4 (Finset.univ : Finset (Fin 4)) = {Finset.univ} := by
      ext s
      rw [Finset.mem_powersetCard, Finset.mem_singleton]
      exact ⟨fun ⟨_, hc⟩ ↦ Finset.eq_univ_of_card s (by simpa using hc),
        fun h ↦ ⟨Finset.subset_univ _, by subst h; simp⟩⟩
    rw [hsing, Finset.sum_singleton]
    let eUniv : (Finset.univ : Finset (Fin 4)) ≃ Fin 4 :=
      { toFun := fun i ↦ i.1
        invFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hsub_eq : (((skewComplete 4).adjMatrix ℝ).submatrix (fun i ↦ i.1) (fun i ↦ i.1)) =
        Matrix.reindex eUniv.symm eUniv.symm ((skewComplete 4).adjMatrix ℝ) := by
      ext i j; rfl
    rw [hsub_eq, Matrix.det_reindex_self, hM]
    have hmap : ((skewComplete 4).adjMatrix ℤ).map (Int.castRingHom ℝ) =
        (Int.castRingHom ℝ).mapMatrix ((skewComplete 4).adjMatrix ℤ) := rfl
    rw [hmap, ← RingHom.map_det]
    simpa using hcast

/-- `skewComplete 4` and `skewStar 4` are not cospectral (**Example 2.4** note):
evaluating both characteristic polynomials at `0` gives `1 ≠ 0`. -/
theorem not_isCospectral_skewComplete_four_skewStar_four :
    ¬ (skewComplete 4).IsCospectral (skewStar 4) := by
  rw [isCospectral_def, skewComplete_four_charpoly, skewStar_charpoly (by decide)]
  intro hEq
  have h0 := congrArg (Polynomial.eval 0) hEq
  norm_num at h0

private theorem cycle_linearSubdigraph_unique {n : ℕ} {S : SignedDigraph (Fin n)} {k : ℕ}
    (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    (hnext : ∀ i j : Fin n, S.digraph.Adj i j ↔ j.1 = (i.1 + 1) % n)
    {L : LinearSubdigraph (Fin n)} (hL : S.IsLinearSubdigraph k L) :
    L.arcs = (Finset.univ : Finset (Fin n)).image
      (fun i ↦ (i, ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)) := by
  let nxt : Fin n → Fin n := fun i ↦ ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
  have hmem_nxt : ∀ i : Fin n, i ∈ L.arcs.image Prod.fst → nxt i ∈ L.arcs.image Prod.fst := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨⟨a, b⟩, hab, ha⟩
    have ha' : a = i := ha
    subst a
    have hbn : b = nxt i := Fin.ext ((hnext i b).mp (hL.1 (i, b) hab))
    subst b
    rw [hL.2.1.2.2]
    exact Finset.mem_image.mpr ⟨(i, nxt i), hab, rfl⟩
  have hpow : ∀ (m : ℕ) (i : Fin n),
      (nxt^[m]) i = ⟨(i.1 + m) % n, Nat.mod_lt _ (by omega)⟩ := by
    intro m i
    induction m generalizing i with
    | zero => simp [Nat.mod_eq_of_lt i.2]
    | succ m ih =>
      rw [Function.iterate_succ_apply, ih (nxt i)]
      ext; dsimp [nxt]
      rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 m, ← Nat.add_assoc]
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (hL.2.2.symm ▸ hk1)
  have he0_in : e₀.1 ∈ L.arcs.image Prod.fst := Finset.mem_image.mpr ⟨e₀, he₀, rfl⟩
  have hall : ∀ j : Fin n, j ∈ L.arcs.image Prod.fst := by
    intro j
    let m := (j.1 + n - e₀.1.1) % n
    have hm_reach : (nxt^[m]) e₀.1 = j := by
      rw [hpow m e₀.1]
      ext
      dsimp [m]
      rw [Nat.add_mod_mod, show e₀.1.1 + (j.1 + n - e₀.1.1) = j.1 + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
    rw [← hm_reach]
    clear hm_reach
    induction m with
    | zero => exact he0_in
    | succ m ih => rw [Function.iterate_succ_apply']; exact hmem_nxt _ ih
  ext ⟨u, v⟩
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · intro huv
    exact ⟨u, rfl, Fin.ext ((hnext u v).mp (hL.1 (u, v) huv)).symm⟩
  · rintro ⟨i, rfl, rfl⟩
    rcases Finset.mem_image.mp (hall i) with ⟨⟨a, b⟩, hab, ha⟩
    have ha' : a = i := ha
    subst a
    have hbn : b = ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ :=
      Fin.ext ((hnext i b).mp (hL.1 (i, b) hab))
    exact hbn ▸ hab

private theorem fullCycle_linearSubdigraph_props {n : ℕ} (hn : 1 ≤ n) :
    let L : LinearSubdigraph (Fin n) :=
      ⟨(Finset.univ : Finset (Fin n)).image
        (fun i ↦ (i, ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩))⟩
    LinearSubdigraph.IsLinearArcSet L.arcs ∧ L.arcs.card = n ∧ L.componentCount = 1 := by
  classical
  let nxt : Fin n → Fin n := fun i ↦ ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
  let L : LinearSubdigraph (Fin n) :=
    ⟨(Finset.univ : Finset (Fin n)).image (fun i ↦ (i, nxt i))⟩
  have hnxt_inj : Function.Injective nxt := by
    intro a b hab
    have hval := congrArg Fin.val hab
    dsimp [nxt] at hval
    have h1 : (a.1 + 1 + (n - 1)) % n = (b.1 + 1 + (n - 1)) % n := by
      rw [Nat.add_mod (a.1 + 1), hval, ← Nat.add_mod (b.1 + 1)]
    have ha1 : a.1 + 1 + (n - 1) = a.1 + n := by omega
    have hb1 : b.1 + 1 + (n - 1) = b.1 + n := by omega
    rw [ha1, hb1, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt a.2,
      Nat.mod_eq_of_lt b.2] at h1
    exact Fin.ext h1
  have hlin : LinearSubdigraph.IsLinearArcSet L.arcs := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 (hu : u₁ = u₂)
      rcases Finset.mem_image.mp h1 with ⟨a, _, ha⟩
      rcases Finset.mem_image.mp h2 with ⟨b, _, hb⟩
      rcases Prod.mk.inj ha with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hb with ⟨rfl, rfl⟩
      subst hu; rfl
    · rintro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 (hv : v₁ = v₂)
      rcases Finset.mem_image.mp h1 with ⟨a, _, ha⟩
      rcases Finset.mem_image.mp h2 with ⟨b, _, hb⟩
      rcases Prod.mk.inj ha with ⟨rfl, rfl⟩
      rcases Prod.mk.inj hb with ⟨rfl, rfl⟩
      have hab : a = b := hnxt_inj hv
      subst hab; rfl
    · ext x
      simp only [L, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        let p : Fin n := ⟨(i.1 + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩
        refine ⟨(p, nxt p), ⟨p, rfl⟩, ?_⟩
        ext; dsimp [nxt, p]
        rw [Nat.mod_add_mod, Nat.add_assoc, Nat.sub_add_cancel hn, Nat.add_mod_right,
          Nat.mod_eq_of_lt i.2]
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨(nxt i, nxt (nxt i)), ⟨nxt i, rfl⟩, rfl⟩
  have hcard : L.arcs.card = n := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ congrArg Prod.fst h), Finset.card_univ,
      Fintype.card_fin]
  have hpow : ∀ m : ℕ, (L.toPerm ^ m) ⟨0, hn⟩ = ⟨m % n, Nat.mod_lt _ (by omega)⟩ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      have hstep := LinearSubdigraph.toPerm_eq_of_mem hlin
        (Finset.mem_image.mpr ⟨⟨m % n, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, rfl⟩)
      rw [hstep]
      ext; simp [nxt]
  have hcycs : L.cycles = {L.arcs} := by
    ext Z
    simp only [LinearSubdigraph.mem_cycles_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨e, he, rfl⟩
      rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      ext ⟨a, b⟩
      simp only [LinearSubdigraph.mem_cycleOfArc_iff]
      refine ⟨fun h ↦ h.1, fun hab ↦ ⟨hab, ?_⟩⟩
      rcases Finset.mem_image.mp hab with ⟨j, _, hj⟩
      rcases Prod.mk.inj hj with ⟨rfl, rfl⟩
      have h1 : L.toPerm.SameCycle ⟨0, hn⟩ i := ⟨(i.1 : ℤ), by
        simpa [Nat.mod_eq_of_lt i.2] using hpow i.1⟩
      have h2 : L.toPerm.SameCycle ⟨0, hn⟩ j := ⟨(j.1 : ℤ), by
        simpa [Nat.mod_eq_of_lt j.2] using hpow j.1⟩
      exact h1.symm.trans h2
    · intro hEq
      subst hEq
      refine ⟨(⟨0, hn⟩, nxt ⟨0, hn⟩), Finset.mem_image.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, rfl⟩, ?_⟩
      ext ⟨a, b⟩
      simp only [LinearSubdigraph.mem_cycleOfArc_iff]
      refine ⟨fun h ↦ h.1, fun hab ↦ ⟨hab, ?_⟩⟩
      rcases Finset.mem_image.mp hab with ⟨j, _, hj⟩
      rcases Prod.mk.inj hj with ⟨rfl, rfl⟩
      exact ⟨(j.1 : ℤ), by simpa [Nat.mod_eq_of_lt j.2] using hpow j.1⟩
  refine ⟨hlin, hcard, by rw [LinearSubdigraph.componentCount_def, hcycs, Finset.card_singleton]⟩

/-- Characteristic polynomial of the positive directed cycle `C_n` for `n ≥ 1`:
`\phi_{C_n}(x) = x^n - 1` (**Example 2.5**). -/
theorem posCycle_charpoly {n : ℕ} (hn : 1 ≤ n) :
    (posCycle n).charpoly = Polynomial.X ^ n - 1 := by
  classical
  let P : ℝ[X] := Polynomial.X ^ n - 1
  have hmon : P.Monic := Polynomial.monic_X_pow_sub_C 1 (by omega)
  have hdegP : P.natDegree = n := by
    dsimp [P]
    rw [show (1 : ℝ[X]) = Polynomial.C 1 from rfl, Polynomial.natDegree_X_pow_sub_C]
  have hnext : ∀ i j : Fin n, (posCycle n).digraph.Adj i j ↔ j.1 = (i.1 + 1) % n := by
    intro i j
    rw [digraph_adj, posCycle_arcSign]
    by_cases h : (i.1 + 1) % n = j.1
    · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd h h')]
      simp [h.symm]
    · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]
      simp [Ne.symm h]
  let L₀ : LinearSubdigraph (Fin n) :=
    ⟨(Finset.univ : Finset (Fin n)).image
      (fun i ↦ (i, ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩))⟩
  obtain ⟨hlin, hcard, hcomp⟩ := fullCycle_linearSubdigraph_props hn
  refine charpoly_eq_of_monic_of_skewCharpolyCoeff (P := P) (posCycle n) hmon
    (by rw [hdegP, Fintype.card_fin]) ?_
  intro k hk1 hkn
  rw [Fintype.card_fin] at hkn ⊢
  have hP : P.coeff (n - k) = if k = n then -1 else 0 := by
    dsimp only [P]
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    have hne1 : n - k ≠ n := by omega
    by_cases hkn' : k = n
    · subst k; simp [show (0 : ℕ) ≠ n by omega]
    · have hne2 : n - k ≠ 0 := by omega
      simp [hkn', hne1, hne2]
  rw [hP, (posCycle n).skewCharpolyCoeff_eq_sum_linearSubdigraphs k]
  by_cases hkn' : k = n
  · subst k
    simp only [↓reduceIte]
    have hL₀_mem : L₀ ∈ (posCycle n).linearSubdigraphs n := by
      refine mem_linearSubdigraphs_iff.mpr ⟨fun e he ↦ ?_, hlin, hcard⟩
      rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      exact (hnext i _).mpr rfl
    have hsing : (posCycle n).linearSubdigraphs n = {L₀} := by
      ext L
      rw [mem_linearSubdigraphs_iff, Finset.mem_singleton]
      refine ⟨fun hL ↦ LinearSubdigraph.ext (cycle_linearSubdigraph_unique hn hk1 hnext hL),
        fun hEq ↦ hEq ▸ mem_linearSubdigraphs_iff.mp hL₀_mem⟩
    rw [hsing, Finset.sum_singleton, hcomp, pow_one]
    have hsign : ∏ Z ∈ L₀.cycles, ((posCycle n).cycleSign Z : ℝ) = 1 := by
      have hl : (posCycle n).linearSign L₀ = 1 := by
        rw [linearSign_eq_prod_arcs]
        refine Finset.prod_eq_one fun e he ↦ ?_
        rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
        rw [sign_def, posCycle_arcSign]
        simp
      have := congrArg (Int.cast (R := ℝ)) hl
      rw [linearSign_def] at this; push_cast at this; exact this
    rw [hsign]; norm_num
  · simp only [hkn', ↓reduceIte]
    refine Finset.sum_eq_zero fun L hL ↦ ?_
    exfalso
    have hL' := mem_linearSubdigraphs_iff.mp hL
    have hEq := cycle_linearSubdigraph_unique hn hk1 hnext hL'
    exact hkn' (hL'.2.2.symm.trans (by rw [hEq]; exact hcard))

/-- Characteristic polynomial of the negative directed cycle `{\bf C}_n` for `n ≥ 1`:
`\phi_{{\bf C}_n}(x) = x^n + 1` (**Example 2.5**). -/
theorem negCycle_charpoly {n : ℕ} (hn : 1 ≤ n) :
    (negCycle n).charpoly = Polynomial.X ^ n + 1 := by
  classical
  let P : ℝ[X] := Polynomial.X ^ n + 1
  have hmon : P.Monic := Polynomial.monic_X_pow_add_C 1 (by omega)
  have hdegP : P.natDegree = n := by
    dsimp [P]
    rw [show (1 : ℝ[X]) = Polynomial.C 1 from rfl, Polynomial.natDegree_X_pow_add_C]
  have hnext : ∀ i j : Fin n, (negCycle n).digraph.Adj i j ↔ j.1 = (i.1 + 1) % n := by
    intro i j
    rw [digraph_adj, negCycle_arcSign]
    by_cases h : (i.1 + 1) % n = j.1
    · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd h h')]
      simp [h.symm]
    · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]
      simp [Ne.symm h]
  let L₀ : LinearSubdigraph (Fin n) :=
    ⟨(Finset.univ : Finset (Fin n)).image
      (fun i ↦ (i, ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩))⟩
  obtain ⟨hlin, hcard, hcomp⟩ := fullCycle_linearSubdigraph_props hn
  refine charpoly_eq_of_monic_of_skewCharpolyCoeff (P := P) (negCycle n) hmon
    (by rw [hdegP, Fintype.card_fin]) ?_
  intro k hk1 hkn
  rw [Fintype.card_fin] at hkn ⊢
  have hP : P.coeff (n - k) = if k = n then 1 else 0 := by
    dsimp only [P]
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    have hne1 : n - k ≠ n := by omega
    by_cases hkn' : k = n
    · subst k; simp [show (0 : ℕ) ≠ n by omega]
    · have hne2 : n - k ≠ 0 := by omega
      simp [hkn', hne1, hne2]
  rw [hP, (negCycle n).skewCharpolyCoeff_eq_sum_linearSubdigraphs k]
  by_cases hkn' : k = n
  · subst k
    simp only [↓reduceIte]
    have hL₀_mem : L₀ ∈ (negCycle n).linearSubdigraphs n := by
      refine mem_linearSubdigraphs_iff.mpr ⟨fun e he ↦ ?_, hlin, hcard⟩
      rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      exact (hnext i _).mpr rfl
    have hsing : (negCycle n).linearSubdigraphs n = {L₀} := by
      ext L
      rw [mem_linearSubdigraphs_iff, Finset.mem_singleton]
      refine ⟨fun hL ↦ LinearSubdigraph.ext (cycle_linearSubdigraph_unique hn hk1 hnext hL),
        fun hEq ↦ hEq ▸ mem_linearSubdigraphs_iff.mp hL₀_mem⟩
    rw [hsing, Finset.sum_singleton, hcomp, pow_one]
    have hsign : ∏ Z ∈ L₀.cycles, ((negCycle n).cycleSign Z : ℝ) = -1 := by
      have hl : (negCycle n).linearSign L₀ = -1 := by
        rw [linearSign_eq_prod_arcs,
          Finset.prod_image (fun a _ b _ h ↦ congrArg Prod.fst h)]
        let last : Fin n := ⟨n - 1, by omega⟩
        have hlast_val : last.1 + 1 = n := Nat.sub_add_cancel hn
        have hother : ∀ i ∈ (Finset.univ : Finset (Fin n)), i ≠ last →
            (negCycle n).sign i ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ = 1 := by
          intro i _ hne
          have hne' : i.1 + 1 ≠ n := fun h ↦ hne (Fin.ext (by omega))
          rw [sign_def, negCycle_arcSign, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hne')]
          rfl
        rw [Finset.prod_eq_single last (fun i hi hne ↦ hother i hi hne)
          (fun h ↦ absurd (Finset.mem_univ last) h)]
        rw [sign_def, negCycle_arcSign, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hlast_val h)]
        rfl
      have := congrArg (Int.cast (R := ℝ)) hl
      rw [linearSign_def] at this; push_cast at this; exact this
    rw [hsign]; norm_num
  · simp only [hkn', ↓reduceIte]
    refine Finset.sum_eq_zero fun L hL ↦ ?_
    exfalso
    have hL' := mem_linearSubdigraphs_iff.mp hL
    have hEq := cycle_linearSubdigraph_unique hn hk1 hnext hL'
    exact hkn' (hL'.2.2.symm.trans (by rw [hEq]; exact hcard))

private theorem det_charmatrix_toSquareBlock {α : Type*}
    [DecidableEq α] (M : Matrix V V ℝ) (b : V → α) (a : α) :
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

/-- Characteristic polynomial of the unicyclic sidigraph `P_n^l` (`1 ≤ l ≤ n`):
`\phi_{P_n^l}(x) = x^{n - l}(x^l + 1)` (**Example 2.6**). -/
theorem unicyclicTailCycle_charpoly {n l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n) :
    (unicyclicTailCycle n l).charpoly = Polynomial.X ^ (n - l) * (Polynomial.X ^ l + 1) := by
  classical
  let b : Fin n → ℕ := fun i ↦ if i.1 < l then n else n - 1 - i.1
  let M : Matrix (Fin n) (Fin n) ℝ := (unicyclicTailCycle n l).adjMatrix ℝ
  have hbt : (Matrix.charmatrix M).BlockTriangular b := by
    intro i j hij
    have hne : i ≠ j := fun h ↦ absurd (h ▸ hij) (lt_irrefl _)
    simp only [Matrix.charmatrix_apply_ne _ _ _ hne, neg_eq_zero, Polynomial.C_eq_zero]
    have hno : ¬ (unicyclicTailCycle n l).digraph.Adj i j := by
      intro hadj
      rw [digraph_adj, unicyclicTailCycle_arcSign] at hadj
      by_cases hi : i.1 < l
      · by_cases hj : j.1 < l
        · simp [b, hi, hj] at hij
        · have h1 : ¬ (i.1 < l ∧ j.1 < l ∧ (i.1 + 1) % l = j.1) := fun h ↦ hj h.2.1
          have h2 : ¬ (l ≤ i.1 ∧ i.1 = j.1 + 1) := fun h ↦ absurd h.1 (not_le_of_gt hi)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h2)] at hadj
          exact Bool.false_ne_true hadj
      · have h1 : ¬ (i.1 < l ∧ j.1 < l ∧ (i.1 + 1) % l = j.1) := fun h ↦ hi h.1
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)] at hadj
        by_cases h2 : l ≤ i.1 ∧ i.1 = j.1 + 1
        · have hbi_lt : b i < b j := by
            dsimp [b]
            split_ifs with hj
            · omega
            · omega
          exact absurd hij (not_lt_of_gt hbi_lt)
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2)] at hadj
          exact Bool.false_ne_true hadj
    simp [M, adjMatrix_apply, sign_eq_zero_iff.mpr hno]
  rw [charpoly_def, Matrix.charpoly, hbt.det]
  have hset : (Finset.univ.image b) = insert n ((Finset.range (n - l))) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      dsimp [b]
      split_ifs with hi
      · exact Or.inl rfl
      · exact Or.inr (by omega)
    · rintro (rfl | hkl)
      · refine ⟨⟨0, by omega⟩, ?_⟩
        dsimp [b]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hl1 (by omega))]
      · refine ⟨⟨n - 1 - k, by omega⟩, ?_⟩
        dsimp [b]
        rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
        omega
  rw [hset, Finset.prod_insert (by simp)]
  have hblockn : (M.toSquareBlock b n).charpoly = Polynomial.X ^ l + 1 := by
    let e : {i : Fin n // b i = n} ≃ Fin l :=
      { toFun := fun ⟨i, hi⟩ ↦ ⟨i.1, by
          dsimp [b] at hi
          split_ifs at hi with h
          · exact h
          · omega⟩
        invFun := fun i ↦ ⟨⟨i.1, by omega⟩, by simp [b, i.2]⟩
        left_inv := fun ⟨i, hi⟩ ↦ Subtype.ext (Fin.ext rfl)
        right_inv := fun i ↦ Fin.ext rfl }
    rw [← Matrix.charpoly_reindex e, ← negCycle_charpoly hl1, charpoly_def]
    congr 1
    ext i j
    change ((unicyclicTailCycle n l).sign (e.symm i).1 (e.symm j).1 : ℝ) =
      ((negCycle l).sign i j : ℝ)
    congr 1
    rw [sign_def, sign_def, unicyclicTailCycle_arcSign, negCycle_arcSign]
    have hi : (e.symm i).1.1 < l := i.2
    have hj : (e.symm j).1.1 < l := j.2
    have hei : (e.symm i).1.1 = i.1 := rfl
    have hej : (e.symm j).1.1 = j.1 := rfl
    rw [hei, hej]
    by_cases hmod : (i.1 + 1) % l = j.1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hi, hj, hmod⟩ h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hmod h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2.2 hmod),
        ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (not_le_of_gt hi)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hmod)]
  have hprod_tail : ∏ k ∈ Finset.range (n - l),
      ((Matrix.charmatrix M).toSquareBlock b k).det = Polynomial.X ^ (n - l) := by
    have heach : ∀ k ∈ Finset.range (n - l),
        ((Matrix.charmatrix M).toSquareBlock b k).det = Polynomial.X := by
      intro k hk
      have hkn' : k < n - l := Finset.mem_range.mp hk
      let v : Fin n := ⟨n - 1 - k, by omega⟩
      have hbv : b v = k := by
        dsimp [b, v]
        rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
        omega
      let ek : {i : Fin n // b i = k} ≃ Fin 1 :=
        { toFun := fun _ ↦ 0
          invFun := fun _ ↦ ⟨v, hbv⟩
          left_inv := fun ⟨i, hi⟩ ↦ by
            apply Subtype.ext; apply Fin.ext
            dsimp [b] at hi
            split_ifs at hi with h <;> dsimp [v] <;> omega
          right_inv := fun i ↦ Fin.ext (by omega) }
      rw [det_charmatrix_toSquareBlock, ← Matrix.charpoly_reindex ek, Matrix.charpoly,
        Matrix.det_fin_one]
      have hdiag0 : (unicyclicTailCycle n l).arcSign v v = none := by
        rw [unicyclicTailCycle_arcSign]
        have h1 : ¬ (v.1 < l ∧ v.1 < l ∧ (v.1 + 1) % l = v.1) := by dsimp [v]; omega
        have h2 : ¬ (l ≤ v.1 ∧ v.1 = v.1 + 1) := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
      have hdiag : (M.toSquareBlock b k) ⟨v, hbv⟩ ⟨v, hbv⟩ = 0 := by
        change ((unicyclicTailCycle n l).sign v v : ℝ) = 0
        rw [sign_def, hdiag0]
        simp
      simp [ek, Matrix.charmatrix_apply_eq, hdiag]
    rw [Finset.prod_congr rfl heach, Finset.prod_const, Finset.card_range]
  rw [det_charmatrix_toSquareBlock, hblockn, hprod_tail, mul_comm]

/-- Energy of `P_n^l` (`1 ≤ l ≤ n`) coincides with the energy of `{\bf C}_l` (**Example 2.6**). -/
theorem unicyclicTailCycle_energy {n l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n) :
    (unicyclicTailCycle n l).energy = (negCycle l).energy := by
  have h1 : Polynomial.map (algebraMap ℝ ℂ) (Polynomial.X ^ (n - l)) = Polynomial.X ^ (n - l) := by
    simp
  have h2 : Polynomial.map (algebraMap ℝ ℂ) (Polynomial.X ^ l + 1) = Polynomial.X ^ l + 1 := by
    simp
  have hpoly : Polynomial.map (algebraMap ℝ ℂ) (Polynomial.X ^ (n - l) * (Polynomial.X ^ l + 1)) =
      Polynomial.X ^ (n - l) * (Polynomial.X ^ l + 1) := by
    rw [Polynomial.map_mul, h1, h2]
  have hne2 : (Polynomial.X ^ l + 1 : ℂ[X]) ≠ 0 := by
    simpa using (Polynomial.monic_X_pow_add_C (1 : ℂ) (by omega)).ne_zero
  rw [energy_def, matrixEnergy_def, ← charpoly_def, unicyclicTailCycle_charpoly hl1 hln, hpoly,
    polyRealPartEnergy_mul (pow_ne_zero _ Polynomial.X_ne_zero) hne2,
    polyRealPartEnergy_X_pow, zero_add, energy_def, matrixEnergy_def, ← charpoly_def,
    negCycle_charpoly hl1]
  simp

/-- Counterexample witnessing the exponent swap in **Example 2.6** (`x^r (x^{n-r} + (-1)^{[s]})`
vs `x^{n-r} (x^r + (-1)^{[s]})`): for `P_4^3` (`n = 4`, unique negative `3`-cycle),
`\phi_{P_4^3}(x) = x(x^3 + 1) ≠ x^3(x + 1)`. -/
theorem unicyclicTailCycle_four_three_charpoly_ne_swapped :
    (unicyclicTailCycle 4 3).charpoly = Polynomial.X * (Polynomial.X ^ 3 + 1) ∧
    (unicyclicTailCycle 4 3).charpoly ≠ Polynomial.X ^ 3 * (Polynomial.X + 1) := by
  have hchar := unicyclicTailCycle_charpoly (n := 4) (l := 3) (by decide) (by decide)
  norm_num at hchar
  refine ⟨hchar, fun hEq ↦ ?_⟩
  rw [hchar] at hEq
  have h1 := congrArg (fun p : ℝ[X] ↦ p.coeff 1) hEq
  have hl : (Polynomial.X * (Polynomial.X ^ 3 + 1) : ℝ[X]) = Polynomial.X ^ 4 + Polynomial.X := by
    ring
  have hr : (Polynomial.X ^ 3 * (Polynomial.X + 1) : ℝ[X]) =
      Polynomial.X ^ 4 + Polynomial.X ^ 3 := by
    ring
  rw [hl, hr] at h1
  simp [Polynomial.coeff_X_pow] at h1

/-- Example 2.2 / Figure 1 sidigraph on `10` vertices (`Fin 10`). -/
@[expose] def fig1Sidigraph : SignedDigraph (Fin 10) :=
  SignedDigraph.ofMatrix <| Matrix.of
    ![![ 0, -1,  0,  0,  0,  0,  0,  0,  0,  0],
      ![ 0,  0,  0,  1,  0,  0,  0,  0,  0,  0],
      ![-1,  0,  0,  0,  0,  0,  0,  0,  0,  0],
      ![ 0,  0, -1,  0,  0,  1,  0, -1,  0,  0],
      ![ 0,  0,  0,  1,  0,  0,  0,  0,  0,  0],
      ![ 0,  0,  0,  0,  0,  0, -1,  0,  0,  0],
      ![ 0,  0,  0,  0, -1,  0,  0,  0,  0,  0],
      ![ 0,  0,  0,  0,  0,  0,  0,  0,  0,  1],
      ![ 0,  0,  0,  0,  0,  0,  0,  1,  0,  0],
      ![ 0,  0,  0,  0,  0,  0,  0,  0, -1,  0]]

theorem fig1Sidigraph_def :
    fig1Sidigraph = SignedDigraph.ofMatrix (Matrix.of
      ![![ 0, -1,  0,  0,  0,  0,  0,  0,  0,  0],
        ![ 0,  0,  0,  1,  0,  0,  0,  0,  0,  0],
        ![-1,  0,  0,  0,  0,  0,  0,  0,  0,  0],
        ![ 0,  0, -1,  0,  0,  1,  0, -1,  0,  0],
        ![ 0,  0,  0,  1,  0,  0,  0,  0,  0,  0],
        ![ 0,  0,  0,  0,  0,  0, -1,  0,  0,  0],
        ![ 0,  0,  0,  0, -1,  0,  0,  0,  0,  0],
        ![ 0,  0,  0,  0,  0,  0,  0,  0,  0,  1],
        ![ 0,  0,  0,  0,  0,  0,  0,  1,  0,  0],
        ![ 0,  0,  0,  0,  0,  0,  0,  0, -1,  0]]) := by rfl

theorem fig1Sidigraph_arcSign (i j : Fin 10) :
    fig1Sidigraph.arcSign i j =
      (SignedDigraph.ofMatrix (Matrix.of
        ![![ 0, -1,  0,  0,  0,  0,  0,  0,  0,  0],
          ![ 0,  0,  0,  1,  0,  0,  0,  0,  0,  0],
          ![-1,  0,  0,  0,  0,  0,  0,  0,  0,  0],
          ![ 0,  0, -1,  0,  0,  1,  0, -1,  0,  0],
          ![ 0,  0,  0,  1,  0,  0,  0,  0,  0,  0],
          ![ 0,  0,  0,  0,  0,  0, -1,  0,  0,  0],
          ![ 0,  0,  0,  0, -1,  0,  0,  0,  0,  0],
          ![ 0,  0,  0,  0,  0,  0,  0,  0,  0,  1],
          ![ 0,  0,  0,  0,  0,  0,  0,  1,  0,  0],
          ![ 0,  0,  0,  0,  0,  0,  0,  0, -1,  0]])).arcSign i j := by rfl

@[simp] theorem fig1Sidigraph_sign (i j : Fin 10) :
    fig1Sidigraph.sign i j =
      Matrix.of
        ![![ 0, -1,  0,  0,  0,  0,  0,  0,  0,  0],
          ![ 0,  0,  0,  1,  0,  0,  0,  0,  0,  0],
          ![-1,  0,  0,  0,  0,  0,  0,  0,  0,  0],
          ![ 0,  0, -1,  0,  0,  1,  0, -1,  0,  0],
          ![ 0,  0,  0,  1,  0,  0,  0,  0,  0,  0],
          ![ 0,  0,  0,  0,  0,  0, -1,  0,  0,  0],
          ![ 0,  0,  0,  0, -1,  0,  0,  0,  0,  0],
          ![ 0,  0,  0,  0,  0,  0,  0,  0,  0,  1],
          ![ 0,  0,  0,  0,  0,  0,  0,  1,  0,  0],
          ![ 0,  0,  0,  0,  0,  0,  0,  0, -1,  0]] i j := by
  exact SignedDigraph.ofMatrix_sign (fun a b ↦ by fin_cases a <;> fin_cases b <;> decide) i j

theorem fig1Sidigraph_isLoopless : fig1Sidigraph.IsLoopless := by
  rw [isLoopless_iff]; intro v
  rw [← sign_eq_zero_iff, fig1Sidigraph_sign]
  fin_cases v <;> decide

/-- Characteristic polynomial of Figure 1's sidigraph: `x^7 (x^3 + 1)` (**Example 2.2**). -/
theorem fig1Sidigraph_charpoly :
    fig1Sidigraph.charpoly = Polynomial.X ^ 7 * (Polynomial.X ^ 3 + 1) := by
  classical
  let b : Fin 10 → ℕ := fun i ↦ if i.1 < 7 then 0 else 1
  let M : Matrix (Fin 10) (Fin 10) ℝ := fig1Sidigraph.adjMatrix ℝ
  have hbt : (Matrix.charmatrix M).BlockTriangular b := by
    intro i j hij
    have hne : i ≠ j := fun h ↦ absurd (h ▸ hij) (lt_irrefl _)
    simp only [Matrix.charmatrix_apply_ne _ _ _ hne, neg_eq_zero, Polynomial.C_eq_zero]
    have h7 : 7 ≤ i.1 ∧ j.1 < 7 := by
      dsimp [b] at hij
      split_ifs at hij with hi hj <;> omega
    have hall : ∀ a b : Fin 10, 7 ≤ a.1 → b.1 < 7 → fig1Sidigraph.sign a b = 0 := by decide
    simp [M, adjMatrix_apply, hall i j h7.1 h7.2]
  rw [charpoly_def, Matrix.charpoly, hbt.det]
  have hset : Finset.univ.image b = {0, 1} := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; dsimp [b]; split_ifs <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, by simp [b]⟩
      · exact ⟨7, by simp [b]⟩
  rw [hset, Finset.prod_pair (by decide)]
  let e7 : {i : Fin 10 // b i = 0} ≃ Fin 7 :=
    { toFun := fun ⟨i, hi⟩ ↦ ⟨i.1, by
        dsimp [b] at hi
        split_ifs at hi with h
        exact h⟩
      invFun := fun i ↦ ⟨⟨i.1, by omega⟩, by simp [b, i.2]⟩
      left_inv := fun ⟨i, hi⟩ ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun i ↦ Fin.ext rfl }
  let e3 : {i : Fin 10 // b i = 1} ≃ Fin 3 :=
    { toFun := fun ⟨i, hi⟩ ↦
        if i.1 = 8 then 0 else if i.1 = 7 then 1 else 2
      invFun := fun i ↦
        if i.1 = 0 then ⟨8, by simp [b]⟩
        else if i.1 = 1 then ⟨7, by simp [b]⟩
        else ⟨9, by simp [b]⟩
      left_inv := fun ⟨i, hi⟩ ↦ by
        have hi7 : 7 ≤ i.1 := by by_contra hlt; simp [b, Nat.lt_of_not_le hlt] at hi
        fin_cases i <;> simp_all
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  let A7Z : Matrix (Fin 7) (Fin 7) ℤ :=
    Matrix.of fun i j ↦ fig1Sidigraph.sign ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
  have hA7_nil : A7Z ^ 7 = 0 := by decide
  have hblock0 : (M.toSquareBlock b 0).charpoly = Polynomial.X ^ 7 := by
    rw [← Matrix.charpoly_reindex e7]
    have hm : Matrix.reindex e7 e7 (M.toSquareBlock b 0) = A7Z.map (Int.castRingHom ℝ) := by
      ext i j
      change M (e7.symm i).1 (e7.symm j).1 = (A7Z i j : ℝ)
      simp [e7, M, A7Z, adjMatrix_apply]
    rw [hm, Matrix.charpoly_map]
    simpa using congrArg (Polynomial.map (Int.castRingHom ℝ))
      (matrix_charpoly_eq_X_pow_of_isNilpotent ⟨7, hA7_nil⟩)
  have hblock1 : (M.toSquareBlock b 1).charpoly = Polynomial.X ^ 3 + 1 := by
    rw [← Matrix.charpoly_reindex e3]
    have hZ : ∀ i j : Fin 3,
        fig1Sidigraph.sign (e3.symm i).1 (e3.symm j).1 = (negCycle 3).sign i j := by
      intro i j
      fin_cases i <;> fin_cases j <;> decide
    have hm : Matrix.reindex e3 e3 (M.toSquareBlock b 1) = (negCycle 3).adjMatrix ℝ := by
      ext i j
      change ((fig1Sidigraph.sign (e3.symm i).1 (e3.symm j).1 : ℤ) : ℝ) =
        ((negCycle 3).sign i j : ℝ)
      exact congrArg (Int.cast (R := ℝ)) (hZ i j)
    rw [hm, ← charpoly_def, negCycle_charpoly (by decide)]
  rw [det_charmatrix_toSquareBlock, det_charmatrix_toSquareBlock, hblock0, hblock1]

/-- `-1` is an eigenvalue of Figure 1's sidigraph whereas `+1` is not, witnessing the root typo
in **Example 2.2** (`0^7, 1, (1 ± √3 i)/2` vs `0^7, -1, (1 ± √3 i)/2`). -/
theorem fig1Sidigraph_eigenvalues_neg_one_not_one :
    (-1 : ℂ) ∈ fig1Sidigraph.eigenvalues ∧ (1 : ℂ) ∉ fig1Sidigraph.eigenvalues := by
  have hpoly : fig1Sidigraph.charpoly.map (algebraMap ℝ ℂ) =
      Polynomial.X ^ 7 * (Polynomial.X ^ 3 + 1) := by
    rw [fig1Sidigraph_charpoly, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  have hne : (Polynomial.X ^ 7 * (Polynomial.X ^ 3 + 1) : ℂ[X]) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) ?_
    simpa using (Polynomial.monic_X_pow_add_C (1 : ℂ) (by decide)).ne_zero
  rw [eigenvalues_def, hpoly, Polynomial.mem_roots hne, Polynomial.mem_roots hne]
  simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_add, Polynomial.eval_one]
  constructor <;> norm_num

/-- Energy of Figure 1's sidigraph equals `2` (**Example 2.2**). -/
theorem fig1Sidigraph_energy : fig1Sidigraph.energy = 2 := by
  let ω₁ : ℂ := (1 + Complex.I * Real.sqrt 3) / 2
  let ω₂ : ℂ := (1 - Complex.I * Real.sqrt 3) / 2
  have hquad : (Polynomial.X - Polynomial.C ω₁) * (Polynomial.X - Polynomial.C ω₂) =
      Polynomial.X ^ 2 - Polynomial.X + 1 := by
    have hsum : ω₁ + ω₂ = 1 := by dsimp [ω₁, ω₂]; ring
    have hprod : ω₁ * ω₂ = 1 := by
      dsimp [ω₁, ω₂]
      have hsq : (Complex.I * (Real.sqrt 3 : ℂ)) ^ 2 = -3 := by
        rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      linear_combination -(1 / 4 : ℂ) * hsq
    calc
      (Polynomial.X - Polynomial.C ω₁) * (Polynomial.X - Polynomial.C ω₂)
          = Polynomial.X ^ 2 - Polynomial.C (ω₁ + ω₂) * Polynomial.X + Polynomial.C (ω₁ * ω₂) := by
            simp only [map_add, map_mul]; ring
      _ = Polynomial.X ^ 2 - Polynomial.X + 1 := by rw [hsum, hprod]; simp
  have hfac : (Polynomial.X ^ 3 + 1 : ℂ[X]) =
      (Polynomial.X - Polynomial.C (-1)) *
        ((Polynomial.X - Polynomial.C ω₁) * (Polynomial.X - Polynomial.C ω₂)) := by
    rw [hquad, map_neg, map_one]
    ring
  have hne1 : Polynomial.X - Polynomial.C ω₁ ≠ 0 := Polynomial.X_sub_C_ne_zero ω₁
  have hne2 : Polynomial.X - Polynomial.C ω₂ ≠ 0 := Polynomial.X_sub_C_ne_zero ω₂
  have hne0 : Polynomial.X - Polynomial.C (-1 : ℂ) ≠ 0 := Polynomial.X_sub_C_ne_zero (-1)
  have hroots : ((Polynomial.X ^ 3 + 1 : ℂ[X])).roots = (-1 : ℂ) ::ₘ ω₁ ::ₘ {ω₂} := by
    rw [hfac, Polynomial.roots_mul (mul_ne_zero hne0 (mul_ne_zero hne1 hne2)),
      Polynomial.roots_mul (mul_ne_zero hne1 hne2), Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    simp only [Multiset.singleton_add]
  have h1 : (Polynomial.map (algebraMap ℝ ℂ) (Polynomial.X ^ 7)) = Polynomial.X ^ 7 := by simp
  have h2 : (Polynomial.map (algebraMap ℝ ℂ) (Polynomial.X ^ 3 + 1)) = Polynomial.X ^ 3 + 1 := by
    simp
  have hpoly_eq : Polynomial.map (algebraMap ℝ ℂ) (Polynomial.X ^ 7 * (Polynomial.X ^ 3 + 1)) =
      Polynomial.X ^ 7 * (Polynomial.X ^ 3 + 1) := by
    rw [Polynomial.map_mul, h1, h2]
  have hne3 : (Polynomial.X ^ 3 + 1 : ℂ[X]) ≠ 0 := by
    simpa using (Polynomial.monic_X_pow_add_C (1 : ℂ) (by decide)).ne_zero
  rw [energy_def, matrixEnergy_def, ← charpoly_def, fig1Sidigraph_charpoly, hpoly_eq,
    polyRealPartEnergy_mul (pow_ne_zero _ Polynomial.X_ne_zero) hne3,
    polyRealPartEnergy_X_pow, zero_add, polyRealPartEnergy_def, hroots]
  simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton]
  have hr1 : ω₁.re = 1 / 2 := by simp [ω₁]
  have hr2 : ω₂.re = 1 / 2 := by simp [ω₂]
  rw [hr1, hr2]
  norm_num

/-- Left sidigraph `S_1` of Figure 2 on `5` vertices (`Fin 5`). -/
@[expose] def fig2S1 : SignedDigraph (Fin 5) :=
  SignedDigraph.ofMatrix <| Matrix.of
    ![![ 0,  1,  0,  0,  0],
      ![ 0,  0,  1,  0,  0],
      ![-1,  0,  0,  1,  0],
      ![ 0,  0,  0,  0, -1],
      ![ 0,  0, -1,  0,  0]]

theorem fig2S1_def :
    fig2S1 = SignedDigraph.ofMatrix (Matrix.of
      ![![ 0,  1,  0,  0,  0],
        ![ 0,  0,  1,  0,  0],
        ![-1,  0,  0,  1,  0],
        ![ 0,  0,  0,  0, -1],
        ![ 0,  0, -1,  0,  0]]) := by rfl

theorem fig2S1_arcSign (i j : Fin 5) :
    fig2S1.arcSign i j =
      (SignedDigraph.ofMatrix (Matrix.of
        ![![ 0,  1,  0,  0,  0],
          ![ 0,  0,  1,  0,  0],
          ![-1,  0,  0,  1,  0],
          ![ 0,  0,  0,  0, -1],
          ![ 0,  0, -1,  0,  0]])).arcSign i j := by rfl

@[simp] theorem fig2S1_sign (i j : Fin 5) :
    fig2S1.sign i j =
      Matrix.of
        ![![ 0,  1,  0,  0,  0],
          ![ 0,  0,  1,  0,  0],
          ![-1,  0,  0,  1,  0],
          ![ 0,  0,  0,  0, -1],
          ![ 0,  0, -1,  0,  0]] i j := by
  exact SignedDigraph.ofMatrix_sign (fun a b ↦ by fin_cases a <;> fin_cases b <;> decide) i j

theorem fig2S1_isLoopless : fig2S1.IsLoopless := by
  rw [isLoopless_iff]; intro v
  rw [← sign_eq_zero_iff, fig2S1_sign]
  fin_cases v <;> decide

/-- Right sidigraph `S_2` of Figure 2 on `5` vertices (`Fin 5`). -/
@[expose] def fig2S2 : SignedDigraph (Fin 5) :=
  SignedDigraph.ofMatrix <| Matrix.of
    ![![ 0,  1,  0, -1,  0],
      ![ 0,  0,  1,  0,  1],
      ![ 0,  0,  0,  1,  0],
      ![ 0,  0,  0,  0,  0],
      ![ 0,  0,  0,  0,  0]]

theorem fig2S2_def :
    fig2S2 = SignedDigraph.ofMatrix (Matrix.of
      ![![ 0,  1,  0, -1,  0],
        ![ 0,  0,  1,  0,  1],
        ![ 0,  0,  0,  1,  0],
        ![ 0,  0,  0,  0,  0],
        ![ 0,  0,  0,  0,  0]]) := by rfl

theorem fig2S2_arcSign (i j : Fin 5) :
    fig2S2.arcSign i j =
      (SignedDigraph.ofMatrix (Matrix.of
        ![![ 0,  1,  0, -1,  0],
          ![ 0,  0,  1,  0,  1],
          ![ 0,  0,  0,  1,  0],
          ![ 0,  0,  0,  0,  0],
          ![ 0,  0,  0,  0,  0]])).arcSign i j := by rfl

@[simp] theorem fig2S2_sign (i j : Fin 5) :
    fig2S2.sign i j =
      Matrix.of
        ![![ 0,  1,  0, -1,  0],
          ![ 0,  0,  1,  0,  1],
          ![ 0,  0,  0,  1,  0],
          ![ 0,  0,  0,  0,  0],
          ![ 0,  0,  0,  0,  0]] i j := by
  exact SignedDigraph.ofMatrix_sign (fun a b ↦ by fin_cases a <;> fin_cases b <;> decide) i j

theorem fig2S2_isLoopless : fig2S2.IsLoopless := by
  rw [isLoopless_iff]; intro v
  rw [← sign_eq_zero_iff, fig2S2_sign]
  fin_cases v <;> decide

theorem fig2S1_charpoly : fig2S1.charpoly = Polynomial.X ^ 5 := by
  have hnil : (fig2S1.adjMatrix ℤ) ^ 5 = 0 := by decide
  rw [charpoly_def, ← adjMatrix_map (S := fig2S1) (Int.castRingHom ℝ), Matrix.charpoly_map]
  simpa using congrArg (Polynomial.map (Int.castRingHom ℝ))
    (matrix_charpoly_eq_X_pow_of_isNilpotent ⟨5, hnil⟩)

theorem fig2S2_charpoly : fig2S2.charpoly = Polynomial.X ^ 5 := by
  have hnil : (fig2S2.adjMatrix ℤ) ^ 5 = 0 := by decide
  rw [charpoly_def, ← adjMatrix_map (S := fig2S2) (Int.castRingHom ℝ), Matrix.charpoly_map]
  simpa using congrArg (Polynomial.map (Int.castRingHom ℝ))
    (matrix_charpoly_eq_X_pow_of_isNilpotent ⟨5, hnil⟩)

theorem fig2S1_isCospectral_fig2S2 : fig2S1.IsCospectral fig2S2 := by
  rw [isCospectral_def, fig2S1_charpoly, fig2S2_charpoly]

theorem fig2S1_energy : fig2S1.energy = 0 := by
  rw [energy_def, matrixEnergy_def, ← charpoly_def, fig2S1_charpoly, Polynomial.map_pow,
    Polynomial.map_X, polyRealPartEnergy_X_pow]

theorem fig2S2_energy : fig2S2.energy = 0 := by
  rw [energy_def, matrixEnergy_def, ← charpoly_def, fig2S2_charpoly, Polynomial.map_pow,
    Polynomial.map_X, polyRealPartEnergy_X_pow]

/-- `fig2S1` and `fig2S2` from Figure 2 are non-isomorphic (`fig2S2` has sink vertices with zero
out-degree while every vertex of `fig2S1` has positive out-degree). -/
theorem not_nonempty_iso_fig2S1_fig2S2 : ¬ Nonempty (fig2S1.Iso fig2S2) := by
  rintro ⟨φ⟩
  have hsink : ∀ u : Fin 5, ∃ v : Fin 5, (fig2S1.arcSign u v).isSome = true := by decide
  obtain ⟨v, hv⟩ := hsink (φ.1.symm 3)
  have hv' : (fig2S2.arcSign 3 (φ.1 v)).isSome = true := by
    have h := φ.2 (φ.1.symm 3) v
    simp only [Equiv.apply_symm_apply] at h
    rwa [h]
  have hno : ∀ w : Fin 5, (fig2S2.arcSign 3 w).isSome = false := by decide
  exact Bool.false_ne_true ((hno (φ.1 v)).symm.trans hv')

end SignedDigraph

end BasicSpectra

end Papers.arxiv_1309_6266
