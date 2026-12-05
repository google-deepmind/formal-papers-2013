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

public import Papers.arxiv_1309_6266.Defs

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Order.PiLex

/-!
# Complex Schur Unitary Triangularization and Kronecker Eigenvalue Formulas

This module proves complex Schur unitary triangularization, multi-factor Kronecker product
algebraic identities, Lemma 4.1, and the two-factor Kronecker and Cartesian eigenvalue multiset
formulas for S. Pirzada and Mushtaq A. Bhat, *Energy of signed digraphs* (`arXiv:1309.6266v1`),
under standard Lean axioms.

## Main declarations

- **Schur unitary triangularization**: `matrix_unitary_conj_charpoly`,
  `exists_unitary_isUpperTriangular_fin`, `exists_unitary_isUpperTriangular`.
- **Multi-factor Kronecker product and Lemma 4.1**: `multiKronecker`,
  `eigenvalues_sum_multiKronecker_pow`, `eigenvalues_multiKronecker_pow`.
- **Two-factor product spectra (Theorem 4.5 `(I)`–`(II)` & Section 6)**:
  `SignedDigraph.eigenvalues_kroneckerProd`,
  `SignedDigraph.eigenvalues_cartesianProd_of_isLoopless_right`,
  `SignedDigraph.eigenvalues_cartesianProd`.

## Source correspondence

- Section 4 (Lemma 4.1 and Theorem 4.5 special cases `(I)` and `(II)`) and Section 5 (Schur
  unitary triangularization) of `arXiv:1309.6266v1`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Polynomial Kronecker InnerProductSpace

namespace Papers.arxiv_1309_6266

/-! ### 1. Complex Schur Unitary Triangularization -/

section SchurTriangularization

/-- Unitary similarity preserves the characteristic polynomial. -/
theorem matrix_unitary_conj_charpoly {V : Type*} [Fintype V] [DecidableEq V]
    {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (A U T : Matrix V V 𝕜) (hU : U ∈ Matrix.unitaryGroup V 𝕜) (hEq : A = U * T * star U) :
    A.charpoly = T.charpoly := by
  have hU2 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hinv : U * (T * star U) = A := by rw [← Matrix.mul_assoc, hEq]
  rw [← hinv, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hU2, Matrix.mul_one]

/-- **Schur unitary triangularization** on `Fin n`: every complex square matrix `A` is
unitarily similar (`A = U * T * star U`) to an upper-triangular complex matrix `T`. -/
theorem exists_unitary_isUpperTriangular_fin (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ, ∃ T : Matrix (Fin n) (Fin n) ℂ,
      U ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ T.IsUpperTriangular ∧ A = U * T * star U := by
  induction n with
  | zero =>
    refine ⟨1, A, OneMemClass.one_mem _, fun i _ _ ↦ Fin.elim0 i, by simp⟩
  | succ n ih =>
    let E := EuclideanSpace ℂ (Fin (n + 1))
    let f : Module.End ℂ E := Matrix.toEuclideanLin A
    have hnt : Nontrivial E := by
      refine ⟨⟨WithLp.toLp 2 (fun _ ↦ 1), WithLp.toLp 2 (fun _ ↦ 0), fun h ↦ ?_⟩⟩
      have h0 := congrArg (fun x : E ↦ x 0) h
      simp at h0
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
    obtain ⟨v₀, hv₀⟩ := hμ.exists_hasEigenvector
    have hv₀_ne : v₀ ≠ 0 := hv₀.right
    have hv₀_eig : f v₀ = μ • v₀ := hv₀.apply_eq_smul
    let c : ℂ := ((‖v₀‖⁻¹ : ℝ) : ℂ)
    have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hv₀_ne))
    have hc_norm : ‖c‖ = ‖v₀‖⁻¹ := by simp [c]
    let v₁ : E := c • v₀
    have hv₁_ne : v₁ ≠ 0 := smul_ne_zero hc_ne hv₀_ne
    have hv₁_norm : ‖v₁‖ = 1 := by
      rw [norm_smul, hc_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀_ne)]
    have hv₁_eig : f v₁ = μ • v₁ := by
      dsimp [v₁]
      rw [f.map_smul, hv₀_eig, smul_comm]
    let W := (ℂ ∙ v₁)ᗮ
    have hW_dim : Module.finrank ℂ W = n :=
      @Submodule.finrank_orthogonal_span_singleton ℂ E _ _ _ n ⟨finrank_euclideanSpace_fin⟩
        v₁ hv₁_ne
    let bW : OrthonormalBasis (Fin n) ℂ W :=
      (stdOrthonormalBasis ℂ W).reindex (finCongr hW_dim)
    let bVec : Fin (n + 1) → E := Fin.cases v₁ (fun i ↦ (bW i : E))
    have hb_ortho : Orthonormal ℂ bVec := by
      rw [orthonormal_iff_ite]
      intro i j
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero =>
          simp only [bVec, Fin.cases_zero, ↓reduceIte, inner_self_eq_norm_sq_to_K, hv₁_norm,
            one_pow, Complex.coe_algebraMap, Complex.ofReal_one]
        | succ j =>
          simp only [bVec, Fin.cases_zero, Fin.cases_succ, (Fin.succ_ne_zero j).symm, ↓reduceIte]
          have hmem : (bW j : E) ∈ W := (bW j).2
          exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hmem
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          simp only [bVec, Fin.cases_succ, Fin.cases_zero, Fin.succ_ne_zero, ↓reduceIte]
          have hmem : (bW i : E) ∈ W := (bW i).2
          exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp hmem
        | succ j =>
          simp only [bVec, Fin.cases_succ, Fin.succ_inj]
          have hij := orthonormal_iff_ite.mp bW.orthonormal i j
          simpa only [Submodule.coe_inner] using hij
    let eStd : OrthonormalBasis (Fin (n + 1)) ℂ E := EuclideanSpace.basisFun (Fin (n + 1)) ℂ
    let bQ : OrthonormalBasis (Fin (n + 1)) ℂ E :=
      OrthonormalBasis.mk hb_ortho (by
        have hcard : Fintype.card (Fin (n + 1)) = Module.finrank ℂ E := by
          rw [Fintype.card_fin, finrank_euclideanSpace_fin]
        rw [hb_ortho.linearIndependent.span_eq_top_of_card_eq_finrank hcard])
    let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := eStd.toBasis.toMatrix bQ.toBasis
    have hQ_unit : Q ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ :=
      eStd.toMatrix_orthonormalBasis_mem_unitary bQ
    let Qinv : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := bQ.toBasis.toMatrix eStd.toBasis
    have hQinv_mul : Qinv * Q = 1 := Module.Basis.toMatrix_mul_toMatrix_flip bQ.toBasis eStd.toBasis
    have hQinv_eq : Qinv = star Q := by
      have hU1 : Q * star Q = 1 := Matrix.mem_unitaryGroup_iff.mp hQ_unit
      calc Qinv = Qinv * 1 := (Matrix.mul_one _).symm
        _ = Qinv * (Q * star Q) := by rw [hU1]
        _ = (Qinv * Q) * star Q := by rw [Matrix.mul_assoc]
        _ = star Q := by rw [hQinv_mul, Matrix.one_mul]
    let A1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := star Q * A * Q
    have hA1_eq : A1 = f.toMatrix bQ.toBasis bQ.toBasis := by
      have hA_std : A = f.toMatrix eStd.toBasis eStd.toBasis := by
        ext i j
        simp [f, Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin, eStd]
      have hid1 : Qinv = (LinearMap.id : E →ₗ[ℂ] E).toMatrix eStd.toBasis bQ.toBasis := by
        rw [LinearMap.toMatrix_eq_basisToMatrix]; rfl
      have hid2 : Q = (LinearMap.id : E →ₗ[ℂ] E).toMatrix bQ.toBasis eStd.toBasis := by
        rw [LinearMap.toMatrix_eq_basisToMatrix]; rfl
      have hc : f.toMatrix bQ.toBasis bQ.toBasis = Qinv * A * Q := by
        calc f.toMatrix bQ.toBasis bQ.toBasis
          _ = ((LinearMap.id.comp (f.comp LinearMap.id))).toMatrix bQ.toBasis bQ.toBasis := rfl
          _ = Qinv * (f.comp LinearMap.id).toMatrix bQ.toBasis eStd.toBasis := by
              rw [LinearMap.toMatrix_comp bQ.toBasis eStd.toBasis bQ.toBasis, ← hid1]
          _ = Qinv * (A * Q) := by
              rw [LinearMap.toMatrix_comp bQ.toBasis eStd.toBasis eStd.toBasis, ← hA_std, ← hid2]
          _ = Qinv * A * Q := (Matrix.mul_assoc _ _ _).symm
      rw [hc, hQinv_eq]
    have hA1_col0 : ∀ i : Fin n, A1 (Fin.succ i) 0 = 0 := by
      intro i
      rw [hA1_eq, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
      have hb0 : bQ 0 = v₁ := by rw [OrthonormalBasis.coe_mk]; simp [bVec]
      have hbi : bQ (Fin.succ i) = (bW i : E) := by rw [OrthonormalBasis.coe_mk]; simp [bVec]
      rw [hb0, hbi, hv₁_eig, inner_smul_right]
      have hzero : ⟪(bW i : E), v₁⟫_ℂ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW i).2
      rw [hzero, mul_zero]
    let B : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ A1 (Fin.succ i) (Fin.succ j)
    obtain ⟨U₀, T₀, hU₀_unit, hT₀_tri, hB_eq⟩ := ih B
    let V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Matrix.of fun i j ↦ Fin.cases (Fin.cases 1 (fun _ ↦ 0) j)
        (fun i' ↦ Fin.cases 0 (fun j' ↦ U₀ i' j') j) i
    have hV_mul_star : V * star V = 1 := by
      have hU₀1 : U₀ * star U₀ = 1 := Matrix.mem_unitaryGroup_iff.mp hU₀_unit
      ext i j
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => simp [V, Matrix.mul_apply, Fin.sum_univ_succ]
        | succ j =>
          simp [V, Matrix.mul_apply, Fin.sum_univ_succ, (Fin.succ_ne_zero j).symm]
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          simp [V, Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero]
        | succ j =>
          have hij := congrFun (congrFun hU₀1 i) j
          simpa [V, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ] using hij
    have hV_unit : V ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ :=
      Matrix.mem_unitaryGroup_iff.mpr hV_mul_star
    let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Q * V
    have hU_unit : U ∈ Matrix.unitaryGroup (Fin (n + 1)) ℂ := Submonoid.mul_mem _ hQ_unit hV_unit
    let T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := star U * A * U
    have hT_eq : T = star V * A1 * V := by
      dsimp [T, U, A1]
      rw [star_mul]
      simp only [Matrix.mul_assoc]
    have hT_tri : T.IsUpperTriangular := by
      intro i j hij
      rw [hT_eq]
      induction i using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero j)
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_succ, V, Matrix.of_apply,
            Fin.cases_zero, Fin.cases_succ, star_zero, mul_zero, zero_mul, zero_add,
            Finset.sum_const_zero, add_zero, mul_one]
          exact Finset.sum_eq_zero fun k _ ↦ by rw [hA1_col0 k, mul_zero]
        | succ j =>
          have hij' : j < i := Fin.succ_lt_succ_iff.mp hij
          have hT0ij : T₀ i j = 0 := hT₀_tri hij'
          have hT0_eq : T₀ = star U₀ * B * U₀ := by
            have h1 : star U₀ * U₀ = 1 := Matrix.mem_unitaryGroup_iff'.mp hU₀_unit
            calc T₀ = 1 * T₀ * 1 := by simp
              _ = (star U₀ * U₀) * T₀ * (star U₀ * U₀) := by rw [h1]
              _ = star U₀ * (U₀ * T₀ * star U₀) * U₀ := by simp only [Matrix.mul_assoc]
              _ = star U₀ * B * U₀ := by rw [← hB_eq]
          have hentry : (star V * A1 * V) i.succ j.succ = (star U₀ * B * U₀) i j := by
            simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_succ, V, B,
              Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, star_zero, zero_mul, mul_zero,
              zero_add]
          rw [hentry, ← hT0_eq, hT0ij]
    refine ⟨U, T, hU_unit, hT_tri, ?_⟩
    have hU1 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU_unit
    dsimp [T]
    calc A = 1 * A * 1 := by simp
      _ = (U * star U) * A * (U * star U) := by rw [hU1]
      _ = U * (star U * A * U) * star U := by simp only [Matrix.mul_assoc]

/-- **Schur unitary triangularization** on any `[Fintype V] [LinearOrder V]` index type. -/
theorem exists_unitary_isUpperTriangular {V : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder V] (A : Matrix V V ℂ) :
    ∃ U : Matrix V V ℂ, ∃ T : Matrix V V ℂ,
      U ∈ Matrix.unitaryGroup V ℂ ∧ T.IsUpperTriangular ∧ A = U * T * star U := by
  let e : V ≃o Fin (Fintype.card V) := (Fintype.orderIsoFinOfCardEq V rfl).symm
  let e' : V ≃ Fin (Fintype.card V) := e.toEquiv
  let A' : Matrix (Fin (Fintype.card V)) (Fin (Fintype.card V)) ℂ := A.reindex e' e'
  obtain ⟨U', T', hU', hT', hEq'⟩ := exists_unitary_isUpperTriangular_fin (Fintype.card V) A'
  let U : Matrix V V ℂ := U'.reindex e'.symm e'.symm
  let T : Matrix V V ℂ := T'.reindex e'.symm e'.symm
  have hstar : star U = (star U').reindex e'.symm e'.symm := by
    ext i j; simp [U]
  have hmul_re : ∀ (M N : Matrix (Fin (Fintype.card V)) (Fin (Fintype.card V)) ℂ),
      M.reindex e'.symm e'.symm * N.reindex e'.symm e'.symm = (M * N).reindex e'.symm e'.symm := by
    intro M N
    ext i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    exact e'.sum_comp (fun k ↦ M (e' i) k * N k (e' j))
  have hU_unit : U ∈ Matrix.unitaryGroup V ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, hstar, hmul_re, Matrix.mem_unitaryGroup_iff.mp hU']
    ext i j
    simp [Matrix.one_apply]
  have hT_tri : T.IsUpperTriangular := by
    intro i j hij
    have hij' : e' j < e' i := e.strictMono hij
    simpa [T, Matrix.reindex_apply] using hT' hij'
  have hEq : A = U * T * star U := by
    rw [hstar]
    change A = U'.reindex e'.symm e'.symm * T'.reindex e'.symm e'.symm *
      (star U').reindex e'.symm e'.symm
    rw [hmul_re, hmul_re, ← hEq']
    ext i j
    simp [A']
  exact ⟨U, T, hU_unit, hT_tri, hEq⟩

end SchurTriangularization

/-! ### 2. Multi-Factor Kronecker Product and Lemma 4.1 -/

section MultiKronecker

/-- Multi-factor Kronecker product `A_0 ⊗ A_1 ⊗ ⋯ ⊗ A_{m-1}` on `∀ i : Fin m, V i`. -/
def multiKronecker {m : ℕ} {V : Fin m → Type*} {R : Type*} [CommSemiring R]
    (A : ∀ i : Fin m, Matrix (V i) (V i) R) :
    Matrix (∀ i : Fin m, V i) (∀ i : Fin m, V i) R :=
  Matrix.of fun u v ↦ ∏ i : Fin m, A i (u i) (v i)

@[simp] theorem multiKronecker_apply {m : ℕ} {V : Fin m → Type*} {R : Type*}
    [CommSemiring R] (A : ∀ i : Fin m, Matrix (V i) (V i) R) (u v : ∀ i : Fin m, V i) :
    multiKronecker A u v = ∏ i : Fin m, A i (u i) (v i) := by rfl

theorem multiKronecker_one {m : ℕ} {V : Fin m → Type*} [∀ i, DecidableEq (V i)]
    {R : Type*} [CommSemiring R] :
    multiKronecker (fun i : Fin m ↦ (1 : Matrix (V i) (V i) R)) = 1 := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp
  · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, u i₀ ≠ v i₀ := by
      by_contra h
      push Not at h
      exact huv (funext h)
    rw [multiKronecker_apply, Matrix.one_apply_ne huv]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [Matrix.one_apply_ne hi₀])

theorem multiKronecker_mul {m : ℕ} {V : Fin m → Type*} [∀ i, Fintype (V i)]
    {R : Type*} [CommSemiring R]
    (A B : ∀ i : Fin m, Matrix (V i) (V i) R) :
    multiKronecker A * multiKronecker B =
      multiKronecker (fun i ↦ A i * B i) := by
  ext u v
  simp only [Matrix.mul_apply, multiKronecker_apply]
  have h1 : (∑ w : ∀ i, V i, (∏ i : Fin m, A i (u i) (w i)) * ∏ i : Fin m, B i (w i) (v i)) =
      ∑ w : ∀ i, V i, ∏ i : Fin m, (A i (u i) (w i) * B i (w i) (v i)) :=
    Finset.sum_congr rfl fun w _ ↦ Finset.prod_mul_distrib.symm
  rw [h1, ← Fintype.prod_sum (fun i w ↦ A i (u i) w * B i w (v i))]

theorem star_multiKronecker {m : ℕ} {V : Fin m → Type*} {R : Type*}
    [CommSemiring R] [StarRing R] (A : ∀ i : Fin m, Matrix (V i) (V i) R) :
    star (multiKronecker A) = multiKronecker (fun i ↦ star (A i)) := by
  ext u v
  simp [Matrix.star_apply, star_prod]

theorem multiKronecker_mem_unitaryGroup {m : ℕ} {V : Fin m → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] {R : Type*} [CommRing R] [StarRing R]
    (U : ∀ i : Fin m, Matrix (V i) (V i) R) (hU : ∀ i, U i ∈ Matrix.unitaryGroup (V i) R) :
    multiKronecker U ∈ Matrix.unitaryGroup (∀ i : Fin m, V i) R := by
  rw [Matrix.mem_unitaryGroup_iff, star_multiKronecker, multiKronecker_mul]
  have h1 : (fun i ↦ U i * star (U i)) = fun i ↦ (1 : Matrix (V i) (V i) R) :=
    funext fun i ↦ Matrix.mem_unitaryGroup_iff.mp (hU i)
  rw [h1, multiKronecker_one]

private theorem isUpperTriangular_mul {V : Type*} [Fintype V] [LinearOrder V] {R : Type*}
    [CommSemiring R] {A B : Matrix V V R} (hA : A.IsUpperTriangular)
    (hB : B.IsUpperTriangular) : (A * B).IsUpperTriangular := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rcases lt_or_ge k i with hki | hik
  · rw [hA hki, zero_mul]
  · have hjk : j < k := lt_of_lt_of_le hij hik
    rw [hB hjk, mul_zero]

private theorem isUpperTriangular_pow {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
    {R : Type*} [CommSemiring R] {A : Matrix V V R} (hA : A.IsUpperTriangular) (k : ℕ) :
    (A ^ k).IsUpperTriangular := by
  induction k with
  | zero =>
    intro i j hij
    exact Matrix.one_apply_ne (ne_of_gt (show j < i from hij))
  | succ k ih =>
    rw [pow_succ]
    exact isUpperTriangular_mul ih hA

private theorem isUpperTriangular_pow_diag {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
    {R : Type*} [CommSemiring R] {A : Matrix V V R} (hA : A.IsUpperTriangular) (k : ℕ) (i : V) :
    (A ^ k) i i = A i i ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [ih, pow_succ]
    · intro b _ hbi
      rcases lt_or_ge b i with hbi_lt | hib_le
      · rw [isUpperTriangular_pow hA k hbi_lt, zero_mul]
      · have hib_lt : i < b := lt_of_le_of_ne hib_le hbi.symm
        rw [hA hib_lt, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot

private theorem isUpperTriangular_multiKronecker_lex {m : ℕ} {V : Fin m → Type*}
    [∀ i, LinearOrder (V i)] {R : Type*} [CommSemiring R]
    (T : ∀ i : Fin m, Matrix (V i) (V i) R) (hT : ∀ i, (T i).IsUpperTriangular) :
    ((multiKronecker T).reindex toLex toLex).IsUpperTriangular := by
  intro u v huv
  have hlex : Pi.Lex (· < ·) (fun {_} ↦ (· < ·)) (ofLex v) (ofLex u) := huv
  rcases hlex with ⟨i₀, _, hlt⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, multiKronecker_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i₀) (hT i₀ hlt)

private theorem matrix_conj_pow {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [CommRing R]
    [StarRing R] (U T : Matrix V V R) (hU : U ∈ Matrix.unitaryGroup V R) (k : ℕ) :
    (U * T * star U) ^ k = U * T ^ k * star U := by
  have hU2 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hU1 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  induction k with
  | zero => simp [hU1]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc (U * T ^ k * star U) * (U * T * star U)
      _ = U * T ^ k * (star U * U) * T * star U := by simp only [Matrix.mul_assoc]
      _ = U * (T ^ k * T) * star U := by rw [hU2]; simp only [Matrix.mul_assoc, Matrix.mul_one]

/-- **Lemma 4.1 (generalized sum of Kronecker powers)**: given square matrices `A_i` over `ℂ`
and exponent vectors `k_p = (k_{p,0}, ..., k_{p,m-1})`, there exists an enumeration of the
eigenvalues of each `A_i` matching `(A_i.charpoly).roots` such that the eigenvalues of
`∑_{p ∈ s} ⊗_i A_i^{k_{p,i}}` are `∑_{p ∈ s} ∏_i z_{i, j_i}^{k_{p,i}}`. -/
theorem eigenvalues_sum_multiKronecker_pow {m : ℕ} {V : Fin m → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (A : ∀ i : Fin m, Matrix (V i) (V i) ℂ) {ι : Type*} (s : Finset ι)
    (k : ι → Fin m → ℕ) :
    ∃ z : ∀ i : Fin m, V i → ℂ,
      (∀ i, Finset.univ.val.map (z i) = (A i).charpoly.roots) ∧
      (∑ p ∈ s, multiKronecker (fun i ↦ A i ^ k p i)).charpoly.roots =
        Finset.univ.val.map (fun u : ∀ i : Fin m, V i ↦
          ∑ p ∈ s, ∏ i : Fin m, z i (u i) ^ k p i) := by
  classical
  let e : ∀ i : Fin m, V i ≃ Fin (Fintype.card (V i)) := fun i ↦ Fintype.equivFin (V i)
  let A' : ∀ i : Fin m, Matrix (Fin (Fintype.card (V i))) (Fin (Fintype.card (V i))) ℂ :=
    fun i ↦ Matrix.reindex (e i) (e i) (A i)
  have hschur : ∀ i : Fin m,
      ∃ U : Matrix (Fin (Fintype.card (V i))) (Fin (Fintype.card (V i))) ℂ,
      ∃ T : Matrix (Fin (Fintype.card (V i))) (Fin (Fintype.card (V i))) ℂ,
      U ∈ Matrix.unitaryGroup (Fin (Fintype.card (V i))) ℂ ∧
      T.IsUpperTriangular ∧ A' i = U * T * star U :=
    fun i ↦ exists_unitary_isUpperTriangular_fin (Fintype.card (V i)) (A' i)
  choose U T hU hT hEq using hschur
  refine ⟨fun i x ↦ T i (e i x) (e i x), fun i ↦ ?_, ?_⟩
  · have hcpA : (A i).charpoly = (A' i).charpoly :=
      (Matrix.charpoly_reindex (e i) (A i)).symm
    have hcp : (A' i).charpoly = (T i).charpoly :=
      matrix_unitary_conj_charpoly (A' i) (U i) (T i) (hU i) (hEq i)
    rw [hcpA, hcp, Matrix.charpoly_of_isUpperTriangular (T i) (hT i),
      Polynomial.roots_prod _ Finset.univ
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    have hmap : (Finset.univ : Finset (Fin (Fintype.card (V i)))).val =
        (Finset.univ : Finset (V i)).val.map (e i) := by
      exact congrArg Finset.val (Finset.map_univ_equiv (e i)).symm
    rw [hmap, Multiset.map_map]
    rfl
  · let ePi : (∀ i, V i) ≃ (∀ i, Fin (Fintype.card (V i))) := Equiv.piCongrRight e
    let Uprod := multiKronecker U
    have hUprod : Uprod ∈ Matrix.unitaryGroup (∀ i, Fin (Fintype.card (V i))) ℂ :=
      multiKronecker_mem_unitaryGroup U hU
    let M : Matrix (∀ i, Fin (Fintype.card (V i))) (∀ i, Fin (Fintype.card (V i))) ℂ :=
      ∑ p ∈ s, multiKronecker (fun i ↦ T i ^ k p i)
    have hpow_re : ∀ (i : Fin m) (d : ℕ),
        Matrix.reindex (e i) (e i) (A i ^ d) = A' i ^ d := by
      intro i d
      induction d with
      | zero =>
        ext x y; simp [Matrix.one_apply]
      | succ d ih =>
        rw [pow_succ, pow_succ, ← ih]
        ext x y
        simp only [A', Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
        exact ((e i).symm.sum_comp
          (fun w ↦ (A i ^ d) ((e i).symm x) w * A i w ((e i).symm y))).symm
    have hsum_re : Matrix.reindex ePi ePi (∑ p ∈ s, multiKronecker (fun i ↦ A i ^ k p i)) =
        ∑ p ∈ s, multiKronecker (fun i ↦ A' i ^ k p i) := by
      ext u v
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply,
        multiKronecker_apply]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
      have h := congrFun (congrFun (hpow_re i (k p i)) (u i)) (v i)
      simpa [ePi] using h
    have hM_conj : ∑ p ∈ s, multiKronecker (fun i ↦ A' i ^ k p i) =
        Uprod * M * star Uprod := by
      dsimp [M, Uprod]
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [star_multiKronecker, multiKronecker_mul, multiKronecker_mul]
      congr 1
      ext i
      rw [hEq i, matrix_conj_pow (U i) (T i) (hU i) (k p i)]
    rw [← Matrix.charpoly_reindex ePi, hsum_re,
      matrix_unitary_conj_charpoly _ Uprod M hUprod hM_conj]
    have hM_re : (M.reindex toLex toLex).IsUpperTriangular := by
      intro u v huv
      simp only [M, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      exact isUpperTriangular_multiKronecker_lex (fun i ↦ T i ^ k p i)
        (fun i ↦ isUpperTriangular_pow (hT i) (k p i)) huv
    rw [← Matrix.charpoly_reindex toLex M, Matrix.charpoly_of_isUpperTriangular _ hM_re,
      Polynomial.roots_prod _ Finset.univ
        (Finset.prod_ne_zero_iff.mpr fun u _ ↦ Polynomial.X_sub_C_ne_zero _)]
    have hdiag : ∀ u : Lex (∀ i, Fin (Fintype.card (V i))),
        (M.reindex toLex toLex) u u =
          ∑ p ∈ s, ∏ i : Fin m, T i (ofLex u i) (ofLex u i) ^ k p i := by
      intro u
      simp only [M, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply,
        multiKronecker_apply]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
      exact isUpperTriangular_pow_diag (hT i) (k p i) (ofLex u i)
    simp_rw [Polynomial.roots_X_sub_C, Multiset.bind_singleton, hdiag]
    have hlex_univ : (Finset.univ : Finset (Lex (∀ i, Fin (Fintype.card (V i))))).val =
        (Finset.univ : Finset (∀ i, Fin (Fintype.card (V i)))).val.map toLex :=
      congrArg Finset.val (Finset.map_univ_equiv toLex).symm
    have hpi_univ : (Finset.univ : Finset (∀ i, Fin (Fintype.card (V i)))).val =
        (Finset.univ : Finset (∀ i, V i)).val.map ePi :=
      congrArg Finset.val (Finset.map_univ_equiv ePi).symm
    rw [hlex_univ, hpi_univ, Multiset.map_map, Multiset.map_map]
    rfl

/-- **Lemma 4.1 (single Kronecker power)**: eigenvalues of `A_0^{k_0} ⊗ ⋯ ⊗ A_{m-1}^{k_{m-1}}`. -/
theorem eigenvalues_multiKronecker_pow {m : ℕ} {V : Fin m → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (A : ∀ i : Fin m, Matrix (V i) (V i) ℂ) (k : Fin m → ℕ) :
    ∃ z : ∀ i : Fin m, V i → ℂ,
      (∀ i, Finset.univ.val.map (z i) = (A i).charpoly.roots) ∧
      (multiKronecker (fun i ↦ A i ^ k i)).charpoly.roots =
        Finset.univ.val.map (fun u : ∀ i : Fin m, V i ↦ ∏ i : Fin m, z i (u i) ^ k i) := by
  simpa using eigenvalues_sum_multiKronecker_pow A ({()} : Finset Unit) (fun _ ↦ k)

end MultiKronecker

/-! ### 3. Two-Factor Kronecker and Cartesian Eigenvalue Multisets -/

section TwoFactorProducts

namespace SignedDigraph

/-- Canonical equivalence between `Fin n₁ × Fin n₂` and
`∀ i : Fin 2, Fin (if i = 0 then n₁ else n₂)`. -/
private def finTwoProdEquiv (n₁ n₂ : ℕ) :
    (Fin n₁ × Fin n₂) ≃ (∀ i : Fin 2, Fin (if i = 0 then n₁ else n₂)) where
  toFun p i := match i with
    | ⟨0, _⟩ => p.1
    | ⟨1, _⟩ => p.2
  invFun u := (u 0, u 1)
  left_inv _ := rfl
  right_inv u := by
    ext i
    fin_cases i <;> rfl

/-- **Theorem 4.5 `(I)` (two-factor Kronecker product eigenvalues)**:
`(S₁.kroneckerProd S₂).eigenvalues` consists of all products `z₁ u.1 * z₂ u.2`. -/
theorem eigenvalues_kroneckerProd {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    [DecidableEq V₂] (S₁ : SignedDigraph V₁) (S₂ : SignedDigraph V₂) :
    ∃ (z₁ : V₁ → ℂ) (z₂ : V₂ → ℂ),
      Finset.univ.val.map z₁ = S₁.eigenvalues ∧
      Finset.univ.val.map z₂ = S₂.eigenvalues ∧
      (S₁.kroneckerProd S₂).eigenvalues =
        Finset.univ.val.map (fun u : V₁ × V₂ ↦ z₁ u.1 * z₂ u.2) := by
  let n₁ := Fintype.card V₁
  let n₂ := Fintype.card V₂
  let e₁ : V₁ ≃ Fin n₁ := Fintype.equivFin V₁
  let e₂ : V₂ ≃ Fin n₂ := Fintype.equivFin V₂
  let V : Fin 2 → Type := fun i ↦ Fin (if i = 0 then n₁ else n₂)
  let A₁ : Matrix (Fin n₁) (Fin n₁) ℂ :=
    Matrix.reindex e₁ e₁ ((S₁.adjMatrix ℝ).map (algebraMap ℝ ℂ))
  let A₂ : Matrix (Fin n₂) (Fin n₂) ℂ :=
    Matrix.reindex e₂ e₂ ((S₂.adjMatrix ℝ).map (algebraMap ℝ ℂ))
  let A : ∀ i : Fin 2, Matrix (V i) (V i) ℂ := fun i ↦ match i with
    | ⟨0, _⟩ => A₁
    | ⟨1, _⟩ => A₂
  obtain ⟨z, hz, hprod⟩ := eigenvalues_multiKronecker_pow A (fun _ ↦ 1)
  refine ⟨fun x ↦ z 0 (e₁ x), fun y ↦ z 1 (e₂ y), ?_, ?_, ?_⟩
  · have h0 : Finset.univ.val.map (z 0) = A₁.charpoly.roots := hz 0
    have he1_univ : (Finset.univ : Finset (Fin n₁)).val =
        (Finset.univ : Finset V₁).val.map e₁ :=
      congrArg Finset.val (Finset.map_univ_equiv e₁).symm
    rw [he1_univ, Multiset.map_map] at h0
    change Finset.univ.val.map (fun x ↦ z 0 (e₁ x)) = A₁.charpoly.roots at h0
    rw [h0, Matrix.charpoly_reindex, eigenvalues_def, charpoly_def, ← Matrix.charpoly_map]
  · have h1 : Finset.univ.val.map (z 1) = A₂.charpoly.roots := hz 1
    have he2_univ : (Finset.univ : Finset (Fin n₂)).val =
        (Finset.univ : Finset V₂).val.map e₂ :=
      congrArg Finset.val (Finset.map_univ_equiv e₂).symm
    rw [he2_univ, Multiset.map_map] at h1
    change Finset.univ.val.map (fun y ↦ z 1 (e₂ y)) = A₂.charpoly.roots at h1
    rw [h1, Matrix.charpoly_reindex, eigenvalues_def, charpoly_def, ← Matrix.charpoly_map]
  · let eTot : (V₁ × V₂) ≃ (∀ i : Fin 2, V i) :=
      (Equiv.prodCongr e₁ e₂).trans (finTwoProdEquiv n₁ n₂)
    rw [eigenvalues_def, charpoly_def, ← Matrix.charpoly_map, kroneckerProd_adjMatrix]
    have hre : Matrix.reindex eTot eTot
        ((S₁.adjMatrix ℝ ⊗ₖ S₂.adjMatrix ℝ).map (algebraMap ℝ ℂ)) =
        multiKronecker (fun i ↦ A i ^ (1 : ℕ)) := by
      ext u v
      simp [eTot, finTwoProdEquiv, A, A₁, A₂, Fin.prod_univ_two]
    rw [← Matrix.charpoly_reindex eTot, hre, hprod]
    have huniv : (Finset.univ : Finset (∀ i : Fin 2, V i)).val =
        (Finset.univ : Finset (V₁ × V₂)).val.map eTot :=
      congrArg Finset.val (Finset.map_univ_equiv eTot).symm
    rw [huniv, Multiset.map_map]
    refine Multiset.map_congr rfl fun p _ ↦ ?_
    simp [eTot, finTwoProdEquiv, Fin.prod_univ_two]

/-- **Theorem 4.5 `(II)` (two-factor Cartesian product eigenvalues, right factor loopless)**:
if `S₂` is loopless, `(S₁.cartesianProd S₂).eigenvalues` consists of all sums `z₁ u.1 + z₂ u.2`. -/
theorem eigenvalues_cartesianProd_of_isLoopless_right {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (S₁ : SignedDigraph V₁) {S₂ : SignedDigraph V₂}
    (h₂ : S₂.IsLoopless) :
    ∃ (z₁ : V₁ → ℂ) (z₂ : V₂ → ℂ),
      Finset.univ.val.map z₁ = S₁.eigenvalues ∧
      Finset.univ.val.map z₂ = S₂.eigenvalues ∧
      (S₁.cartesianProd S₂).eigenvalues =
        Finset.univ.val.map (fun u : V₁ × V₂ ↦ z₁ u.1 + z₂ u.2) := by
  let n₁ := Fintype.card V₁
  let n₂ := Fintype.card V₂
  let e₁ : V₁ ≃ Fin n₁ := Fintype.equivFin V₁
  let e₂ : V₂ ≃ Fin n₂ := Fintype.equivFin V₂
  let V : Fin 2 → Type := fun i ↦ Fin (if i = 0 then n₁ else n₂)
  let A₁ : Matrix (Fin n₁) (Fin n₁) ℂ :=
    Matrix.reindex e₁ e₁ ((S₁.adjMatrix ℝ).map (algebraMap ℝ ℂ))
  let A₂ : Matrix (Fin n₂) (Fin n₂) ℂ :=
    Matrix.reindex e₂ e₂ ((S₂.adjMatrix ℝ).map (algebraMap ℝ ℂ))
  let A : ∀ i : Fin 2, Matrix (V i) (V i) ℂ := fun i ↦ match i with
    | ⟨0, _⟩ => A₁
    | ⟨1, _⟩ => A₂
  let k : Fin 2 → Fin 2 → ℕ := fun p i ↦ if i = p then 1 else 0
  obtain ⟨z, hz, hsum⟩ := eigenvalues_sum_multiKronecker_pow A Finset.univ k
  refine ⟨fun x ↦ z 0 (e₁ x), fun y ↦ z 1 (e₂ y), ?_, ?_, ?_⟩
  · have h0 : Finset.univ.val.map (z 0) = A₁.charpoly.roots := hz 0
    have he1_univ : (Finset.univ : Finset (Fin n₁)).val =
        (Finset.univ : Finset V₁).val.map e₁ :=
      congrArg Finset.val (Finset.map_univ_equiv e₁).symm
    rw [he1_univ, Multiset.map_map] at h0
    change Finset.univ.val.map (fun x ↦ z 0 (e₁ x)) = A₁.charpoly.roots at h0
    rw [h0, Matrix.charpoly_reindex, eigenvalues_def, charpoly_def, ← Matrix.charpoly_map]
  · have h1 : Finset.univ.val.map (z 1) = A₂.charpoly.roots := hz 1
    have he2_univ : (Finset.univ : Finset (Fin n₂)).val =
        (Finset.univ : Finset V₂).val.map e₂ :=
      congrArg Finset.val (Finset.map_univ_equiv e₂).symm
    rw [he2_univ, Multiset.map_map] at h1
    change Finset.univ.val.map (fun y ↦ z 1 (e₂ y)) = A₂.charpoly.roots at h1
    rw [h1, Matrix.charpoly_reindex, eigenvalues_def, charpoly_def, ← Matrix.charpoly_map]
  · let eTot : (V₁ × V₂) ≃ (∀ i : Fin 2, V i) :=
      (Equiv.prodCongr e₁ e₂).trans (finTwoProdEquiv n₁ n₂)
    rw [eigenvalues_def, charpoly_def, ← Matrix.charpoly_map,
      cartesianProd_adjMatrix_of_isLoopless_right S₁ h₂ ℝ]
    have hre : Matrix.reindex eTot eTot
        ((S₁.adjMatrix ℝ ⊗ₖ (1 : Matrix V₂ V₂ ℝ) +
          (1 : Matrix V₁ V₁ ℝ) ⊗ₖ S₂.adjMatrix ℝ).map (algebraMap ℝ ℂ)) =
        ∑ p ∈ (Finset.univ : Finset (Fin 2)), multiKronecker (fun i ↦ A i ^ k p i) := by
      ext u v
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply, Matrix.add_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.sum_apply, multiKronecker_apply,
        eTot, finTwoProdEquiv, A, A₁, A₂, k, Fin.sum_univ_two, Fin.prod_univ_two, Fin.isValue]
      split_ifs <;> simp_all
    rw [← Matrix.charpoly_reindex eTot, hre, hsum]
    have huniv : (Finset.univ : Finset (∀ i : Fin 2, V i)).val =
        (Finset.univ : Finset (V₁ × V₂)).val.map eTot :=
      congrArg Finset.val (Finset.map_univ_equiv eTot).symm
    rw [huniv, Multiset.map_map]
    refine Multiset.map_congr rfl fun p _ ↦ ?_
    simp [eTot, finTwoProdEquiv, k, Fin.sum_univ_two]

/-- **Theorem 4.5 `(II)` (two-factor Cartesian product eigenvalues)**:
for loopless `S₁` and `S₂`, `(S₁.cartesianProd S₂).eigenvalues` consists of all sums
`z₁ u.1 + z₂ u.2`. -/
theorem eigenvalues_cartesianProd {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {S₁ : SignedDigraph V₁} {S₂ : SignedDigraph V₂}
    (_h₁ : S₁.IsLoopless) (h₂ : S₂.IsLoopless) :
    ∃ (z₁ : V₁ → ℂ) (z₂ : V₂ → ℂ),
      Finset.univ.val.map z₁ = S₁.eigenvalues ∧
      Finset.univ.val.map z₂ = S₂.eigenvalues ∧
      (S₁.cartesianProd S₂).eigenvalues =
        Finset.univ.val.map (fun u : V₁ × V₂ ↦ z₁ u.1 + z₂ u.2) :=
  eigenvalues_cartesianProd_of_isLoopless_right S₁ h₂

end SignedDigraph

end TwoFactorProducts

end Papers.arxiv_1309_6266
