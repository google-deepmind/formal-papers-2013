module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Cai Gong, Ju-Li Zhang, Guang-Hui Xu,
   "On the determinant of the distance matrix of a bicyclic graph", arXiv:1308.2281v1,
   https://arxiv.org/abs/1308.2281. Original paper copyright (c) 2013 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DistanceSpectrum.Determinant
public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import PaperLib.Algebra.LinearRecurrence.Lucas
import Mathlib.Tactic.Ring

/-!
# Preliminary Matrix, Recurrence, and Graph Determinant Results

This module formalizes the preliminary algebraic and graph-theoretic lemmas used in the
distance-matrix determinant analysis of bicyclic graphs with disjoint cycles, verified under the
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Auxiliary matrices and quadratic form**: the lower-bidiagonal matrix `matB`, the symmetric
   tridiagonal matrix `matC`, the vector `vecF`, the constant-tridiagonal matrix `matH`, their
   determinants `det_matH` and `det_matC`, unitness `isUnit_det_matC`, and the inverse quadratic
   evaluation `vecF_dotProduct_inv_mulVec_vecF`.
2. **Repeated-root linear recurrence**: explicit closed-form solutions
   `eq_of_recurrence_neg_four` and `eq_of_recurrence_neg_four_bounded` for the second-order
   recurrence `f (m + 2) = -4 * f (m + 1) - 4 * f m`, proved via
   `LinearRecurrence.mul_eq_of_isSolution_orderTwo_sq`.
3. **Pendant-attachment vertex independence**: the canonical isomorphism `attachPendantEdgeIso`
   between `G.wedgeGraph (SimpleGraph.pathGraph 2) u 0` and `G.attachPendantPaths u 1 0`,
   together with `det_distanceMatrix_wedge_pathGraph_two_indep` and
   `det_distanceMatrix_attachPendant_one_indep`.
4. **Bridge-to-pendant contraction**: `det_distanceMatrix_bridgeJoin_eq_wedge_pendant`, reducing
   the distance-matrix determinant of a bridge join to that of a wedge graph with a single pendant
   edge attached at the cut vertex.

## Main declarations

- `matB`, `matB_def`, `matB_apply`
- `matC`, `matC_def`, `matC_apply`, `matC_apply_eq`, `isSymm_matC`
- `vecF`, `vecF_def`, `vecF_apply`, `vecF_apply_eq`
- `matH`, `matH_def`, `matH_apply`, `det_matH`
- `det_matC`, `det_matC_charZero`, `isUnit_det_matC`, `vecF_dotProduct_inv_mulVec_vecF`,
  `vecF_dotProduct_inv_mulVec_vecF_charZero`
- `eq_of_recurrence_neg_four`, `eq_of_recurrence_neg_four_charZero`,
  `eq_of_recurrence_neg_four_bounded`, `eq_of_recurrence_neg_four_bounded_charZero`
- `attachPendantEdgeIso`, `attachPendantEdgeIso_apply_inl`, `attachPendantEdgeIso_apply_inr`,
  `attachPendantEdgeIso_symm_apply_inl`, `attachPendantEdgeIso_symm_apply_inr_inl`
- `det_distanceMatrix_wedge_pathGraph_two_indep`, `det_distanceMatrix_attachPendant_one_indep`
- `det_distanceMatrix_bridgeJoin_eq_wedge_pendant`

## Source correspondence

Corresponds to Section 2 of `main.tex` (`arXiv:1308.2281v1`):
- Lemma 2.1 (`L123`): `matB`, `matC`, `vecF`, `matH`, `det_matH`, `det_matC`,
  `det_matC_charZero`, `isUnit_det_matC`, `vecF_dotProduct_inv_mulVec_vecF`,
  `vecF_dotProduct_inv_mulVec_vecF_charZero`.
- Lemma 2.2 (`L193`): `eq_of_recurrence_neg_four_bounded`,
  `eq_of_recurrence_neg_four_bounded_charZero`, `eq_of_recurrence_neg_four`,
  `eq_of_recurrence_neg_four_charZero`.
- Lemma 2.3 (`L210`): `attachPendantEdgeIso`, `det_distanceMatrix_wedge_pathGraph_two_indep`,
  `det_distanceMatrix_attachPendant_one_indep`.
- Lemma 2.4 (`L245`): `det_distanceMatrix_bridgeJoin_eq_wedge_pendant`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_1308_2281

/-! ### 1. Auxiliary Matrices `B_k`, `C_k`, `F_k`, `H_k` and Inverse Quadratic Form -/

section Matrices

/-- The `k × k` lower-bidiagonal matrix with `-1` on the main diagonal and first subdiagonal
and `0` elsewhere. -/
def matB (R : Type*) [Ring R] (k : ℕ) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j ↦ if i.val = j.val ∨ i.val = j.val + 1 then (-1 : R) else 0

/-- Definitional equation for `matB`. -/
theorem matB_def (R : Type*) [Ring R] (k : ℕ) :
    matB R k = Matrix.of fun i j ↦ if i.val = j.val ∨ i.val = j.val + 1 then (-1 : R) else 0 := by
  rfl

/-- Entrywise evaluation of `matB`. -/
@[simp]
theorem matB_apply {R : Type*} [Ring R] {k : ℕ} (i j : Fin k) :
    matB R k i j = if i.val = j.val ∨ i.val = j.val + 1 then (-1 : R) else 0 := by
  rfl

/-- The `k × k` symmetric tridiagonal matrix `(1/2) * (B_k * B_kᵀ) - 2 * I_k`. -/
def matC (K : Type*) [Field K] (k : ℕ) : Matrix (Fin k) (Fin k) K :=
  (2⁻¹ : K) • (matB K k * (matB K k)ᵀ) - (2 : K) • (1 : Matrix (Fin k) (Fin k) K)

/-- Definitional equation for `matC`. -/
theorem matC_def (K : Type*) [Field K] (k : ℕ) :
    matC K k =
      (2⁻¹ : K) • (matB K k * (matB K k)ᵀ) - (2 : K) • (1 : Matrix (Fin k) (Fin k) K) := by
  rfl

/-- Raw entrywise evaluation of `matC`. -/
theorem matC_apply {K : Type*} [Field K] {k : ℕ} (i j : Fin k) :
    matC K k i j =
      (2⁻¹ : K) * (∑ m : Fin k, matB K k i m * matB K k j m) -
        (2 : K) * (if i = j then 1 else 0) := by
  rw [matC_def]
  simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply, smul_eq_mul]

/-- Tridiagonal entrywise evaluation of `matC`. -/
@[simp]
theorem matC_apply_eq {K : Type*} [Field K] {k : ℕ} (i j : Fin k) :
    matC K k i j =
      (2⁻¹ : K) *
        (if i = j then if i.val = 0 then (-3 : K) else -2
         else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0) := by
  rw [matC_apply]
  have hprod :
      (∑ m : Fin k, matB K k i m * matB K k j m) =
        ((Finset.univ.filter fun m : Fin k ↦
          (i.val = m.val ∨ i.val = m.val + 1) ∧
            (j.val = m.val ∨ j.val = m.val + 1)).card : K) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [matB_apply]
    by_cases hP : i.val = m.val ∨ i.val = m.val + 1 <;>
      by_cases hQ : j.val = m.val ∨ j.val = m.val + 1 <;>
      simp [hP, hQ]
  rw [hprod]
  by_cases hij : i = j
  · subst hij
    by_cases hi0 : i.val = 0
    · have hfilt :
          (Finset.univ.filter fun m : Fin k ↦
            (i.val = m.val ∨ i.val = m.val + 1) ∧
              (i.val = m.val ∨ i.val = m.val + 1)) = {i} := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]
        omega
      rw [hfilt, Finset.card_singleton, Nat.cast_one]
      simp only [↓reduceIte, hi0]
      by_cases h2 : (2 : K) = 0
      · simp [h2]
      · field_simp
        ring
    · let m₀ : Fin k := ⟨i.val - 1, by omega⟩
      have hm₀_ne : m₀ ≠ i := by simp [Fin.ext_iff, m₀]; omega
      have hfilt :
          (Finset.univ.filter fun m : Fin k ↦
            (i.val = m.val ∨ i.val = m.val + 1) ∧
              (i.val = m.val ∨ i.val = m.val + 1)) = {m₀, i} := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff, m₀]
        omega
      rw [hfilt, Finset.card_pair hm₀_ne, Nat.cast_two]
      simp only [↓reduceIte, hi0]
      by_cases h2 : (2 : K) = 0
      · simp [h2]
      · field_simp
        ring
  · simp only [hij, ↓reduceIte]
    by_cases hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val
    · simp only [hadj, ↓reduceIte, mul_zero, sub_zero]
      rcases hadj with h | h
      · have hfilt :
            (Finset.univ.filter fun m : Fin k ↦
              (i.val = m.val ∨ i.val = m.val + 1) ∧
                (j.val = m.val ∨ j.val = m.val + 1)) = {i} := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
          omega
        rw [hfilt, Finset.card_singleton, Nat.cast_one]
      · have hfilt :
            (Finset.univ.filter fun m : Fin k ↦
              (i.val = m.val ∨ i.val = m.val + 1) ∧
                (j.val = m.val ∨ j.val = m.val + 1)) = {j} := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
          omega
        rw [hfilt, Finset.card_singleton, Nat.cast_one]
    · have hfilt :
          (Finset.univ.filter fun m : Fin k ↦
            (i.val = m.val ∨ i.val = m.val + 1) ∧
              (j.val = m.val ∨ j.val = m.val + 1)) = ∅ := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      rw [hfilt, Finset.card_empty, Nat.cast_zero]
      simp [hadj]

/-- `matC K k` is a symmetric matrix. -/
theorem isSymm_matC (K : Type*) [Field K] (k : ℕ) : (matC K k).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, matC_apply_eq]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, Ne.symm hij, or_comm]

/-- The vector `(1/2) * 1 * B_kᵀ + 1` in `Fin k → K`. -/
def vecF (K : Type*) [Field K] (k : ℕ) : Fin k → K :=
  fun j ↦ (2⁻¹ : K) * (∑ i : Fin k, (matB K k)ᵀ i j) + 1

/-- Definitional equation for `vecF`. -/
theorem vecF_def (K : Type*) [Field K] (k : ℕ) :
    vecF K k = fun j ↦ (2⁻¹ : K) * (∑ i : Fin k, (matB K k)ᵀ i j) + 1 := by
  rfl

/-- Raw entrywise evaluation of `vecF`. -/
theorem vecF_apply {K : Type*} [Field K] {k : ℕ} (j : Fin k) :
    vecF K k j = (2⁻¹ : K) * (∑ i : Fin k, (matB K k)ᵀ i j) + 1 := by
  rfl

/-- Entrywise evaluation of `vecF` when `2 ≠ 0` in `K`: `vecF K k` equals `2⁻¹` at index `0`
and `0` elsewhere. -/
@[simp]
theorem vecF_apply_eq {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {k : ℕ} (j : Fin k) :
    vecF K k j = if j.val = 0 then (2⁻¹ : K) else 0 := by
  rw [vecF_apply]
  have hsum :
      (∑ i : Fin k, (matB K k)ᵀ i j) =
        -((Finset.univ.filter fun i : Fin k ↦ j.val = i.val ∨ j.val = i.val + 1).card : K) := by
    rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.transpose_apply, matB_apply]
    split_ifs <;> simp
  rw [hsum]
  by_cases hj0 : j.val = 0
  · have hfilt :
        (Finset.univ.filter fun i : Fin k ↦ j.val = i.val ∨ j.val = i.val + 1) = {j} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hfilt, Finset.card_singleton, Nat.cast_one]
    simp only [hj0, ↓reduceIte]
    field_simp
    ring
  · let i₀ : Fin k := ⟨j.val - 1, by omega⟩
    have hi₀_ne : i₀ ≠ j := by simp [Fin.ext_iff, i₀]; omega
    have hfilt :
        (Finset.univ.filter fun i : Fin k ↦ j.val = i.val ∨ j.val = i.val + 1) = {i₀, j} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff, i₀]
      omega
    rw [hfilt, Finset.card_pair hi₀_ne, Nat.cast_two]
    simp only [hj0, ↓reduceIte]
    field_simp
    ring

/-- The `k × k` tridiagonal matrix with `-2` on the main diagonal and `1` on the first sub- and
superdiagonals. -/
def matH (R : Type*) [Ring R] (k : ℕ) : Matrix (Fin k) (Fin k) R :=
  Matrix.tridiagonalMatrix (fun _ ↦ 1) (fun _ ↦ -2) (fun _ ↦ 1) k

/-- Definitional equation for `matH`. -/
theorem matH_def (R : Type*) [Ring R] (k : ℕ) :
    matH R k = Matrix.tridiagonalMatrix (fun _ ↦ 1) (fun _ ↦ -2) (fun _ ↦ 1) k := by
  rfl

/-- Entrywise evaluation of `matH`. -/
@[simp]
theorem matH_apply {R : Type*} [Ring R] {k : ℕ} (i j : Fin k) :
    matH R k i j =
      if (i : ℕ) = j then (-2 : R)
      else if (i : ℕ) + 1 = j then 1
      else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by
  rfl

/-- Determinant of `matH R k`: `det(H_k) = (-1)^k * (k + 1)`. -/
theorem det_matH {R : Type*} [CommRing R] (k : ℕ) :
    (matH R k).det = (-1 : R) ^ k * ((k : R) + 1) := by
  rw [matH_def]
  refine Matrix.det_tridiagonalMatrix_eq_of_threeTerm
    (u := fun m ↦ (-1 : R) ^ m * ((m : R) + 1)) ?_ ?_ fun m _ ↦ ?_
  · simp
  · intro _
    simp
    ring
  · push_cast
    rw [show (-1 : R) ^ (m + 2) = (-1 : R) ^ m by rw [pow_add]; norm_num]
    rw [show (-1 : R) ^ (m + 1) = -(-1 : R) ^ m by rw [pow_succ]; ring]
    ring

/-- Determinant of `matC K k`: `det(C_k) = (-1)^k * (2k + 1) / 2^k`. -/
theorem det_matC {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (k : ℕ) :
    (matC K k).det = (-1 : K) ^ k * (2 * (k : K) + 1) / (2 : K) ^ k := by
  cases k with
  | zero => simp
  | succ m =>
    have hpow : (2 : K) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) h2
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) K := (2 : K) • matC K (m + 1)
    have hdet_smul : M.det = (2 : K) ^ (m + 1) * (matC K (m + 1)).det := by
      rw [Matrix.det_smul, Fintype.card_fin]
    rw [eq_div_iff hpow, mul_comm, ← hdet_smul]
    let r₁ : Fin (m + 1) → K := matH K (m + 1) 0
    let r₂ : Fin (m + 1) → K := Pi.single 0 (-1 : K)
    have hM_apply :
        ∀ i j : Fin (m + 1),
          M i j =
            if i = j then if i.val = 0 then (-3 : K) else -2
            else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0 := by
      intro i j
      simp only [M, Matrix.smul_apply, matC_apply_eq, smul_eq_mul]
      rw [mul_inv_cancel_left₀ h2]
    have hrow : M 0 = r₁ + r₂ := by
      ext ⟨j, hj⟩
      simp only [Pi.add_apply, hM_apply, r₁, r₂, matH_apply, Pi.single_apply, Fin.ext_iff]
      rcases j with _ | _ | j'
      · simp
        ring
      · simp
      · simp
    have hsplit : M.det = (M.updateRow 0 r₁).det + (M.updateRow 0 r₂).det := by
      have h := Matrix.det_updateRow_add M 0 r₁ r₂
      rw [← hrow, Matrix.updateRow_eq_self] at h
      exact h
    have hupd₁ : M.updateRow 0 r₁ = matH K (m + 1) := by
      ext i j
      by_cases hi0 : i = 0
      · subst hi0
        simp [r₁]
      · have hiv : i.val ≠ 0 := by intro h; exact hi0 (Fin.ext h)
        rw [Matrix.updateRow_ne hi0, hM_apply, matH_apply]
        simp only [hiv, ↓reduceIte]
        by_cases hij : i = j
        · subst hij
          simp
        · have hijv : (i : ℕ) ≠ j := by intro h; exact hij (Fin.ext h)
          simp only [hij, ↓reduceIte, hijv]
          split_ifs <;> first | rfl | omega
    have hD₁ : (M.updateRow 0 r₁).det = (-1 : K) ^ (m + 1) * ((m : K) + 2) := by
      rw [hupd₁, det_matH]
      push_cast
      ring
    let e : Unit ⊕ Fin m ≃ Fin (m + 1) :=
      { toFun := Sum.elim (fun _ ↦ 0) Fin.succ
        invFun := Fin.cases (.inl ()) Sum.inr
        left_inv := by rintro (_ | i) <;> rfl
        right_inv := by
          intro i
          refine Fin.cases rfl (fun _ ↦ rfl) i }
    have hD₂_mat :
        (M.updateRow 0 r₂).reindex e.symm e.symm =
          Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) ↦ (-1 : K)) 0
            (Matrix.of fun (i : Fin m) (_ : Unit) ↦ M i.succ 0) (matH K m) := by
      ext (_ | i₁) (_ | i₂)
      · simp [e, r₂]
      · simp [e, r₂, Fin.succ_ne_zero]
      · simp [e]
      · have he₁ : e.symm.symm (.inr i₁) = i₁.succ := rfl
        have he₂ : e.symm.symm (.inr i₂) = i₂.succ := rfl
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, he₁, he₂,
          Matrix.updateRow_ne (Fin.succ_ne_zero i₁), hM_apply]
        simp only [Matrix.fromBlocks_apply₂₂, matH_apply, Fin.succ_inj, Fin.val_succ,
          Nat.succ_ne_zero, ↓reduceIte, Nat.add_right_cancel_iff]
        by_cases h12 : i₁ = i₂
        · subst h12
          simp
        · have h12v : (i₁ : ℕ) ≠ i₂ := fun h ↦ h12 (Fin.ext h)
          simp only [h12, ↓reduceIte, h12v]
          by_cases hlt : (i₁ : ℕ) + 1 = i₂
          · simp [hlt]
          · by_cases hgt : (i₂ : ℕ) + 1 = i₁
            · simp [hlt, hgt]
            · simp [hlt, hgt, show (i₁ : ℕ) ≠ i₂ + 1 from Ne.symm hgt]
    have hD₂ : (M.updateRow 0 r₂).det = -1 * ((-1 : K) ^ m * ((m : K) + 1)) := by
      rw [← Matrix.det_reindex_self e.symm, hD₂_mat, Matrix.det_fromBlocks_zero₁₂,
        Matrix.det_unique, det_matH]
      rfl
    change M.det = (-1 : K) ^ (m + 1) * (2 * ((m + 1 : ℕ) : K) + 1)
    rw [hsplit, hD₁, hD₂]
    push_cast
    rw [pow_succ (-1 : K) m]
    ring

/-- `det(matC K k)` is a unit in `K` whenever `2 ≠ 0` and `2k + 1 ≠ 0` in `K`. -/
theorem isUnit_det_matC {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {k : ℕ}
    (hodd : (2 * (k : K) + 1) ≠ 0) : IsUnit (matC K k).det := by
  rw [det_matC h2 k]
  refine (div_ne_zero (mul_ne_zero (pow_ne_zero k ?_) hodd) (pow_ne_zero k h2)).isUnit
  exact neg_ne_zero.mpr one_ne_zero

/-- Quadratic form evaluation `F_k C_k⁻¹ F_kᵀ = -k / (2 * (2k + 1))`. -/
theorem vecF_dotProduct_inv_mulVec_vecF {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {k : ℕ}
    (hodd : (2 * (k : K) + 1) ≠ 0) :
    vecF K k ⬝ᵥ ((matC K k)⁻¹ *ᵥ vecF K k) = -((k : K) / (2 * (2 * (k : K) + 1))) := by
  let w : Fin k → K := fun j ↦ -((k - j.val : ℕ) : K) / (2 * (k : K) + 1)
  have hw : matC K k *ᵥ w = vecF K k := by
    ext i
    rw [Matrix.mulVec, dotProduct, vecF_apply_eq h2]
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ matC K k i j * w j) (Finset.mem_univ i)]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte]
      by_cases hi_lt : i.val + 1 < k
      · let i_next : Fin k := ⟨i.val + 1, hi_lt⟩
        have hmem_next : i_next ∈ Finset.univ.erase i := by
          simp [Finset.mem_erase, Fin.ext_iff, i_next, hi0]
        rw [← Finset.add_sum_erase _ _ hmem_next]
        have hrest :
            ∑ j ∈ (Finset.univ.erase i).erase i_next, matC K k i j * w j = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [Finset.mem_erase, Finset.mem_erase] at hj
          have hj1 : j ≠ i_next := hj.1
          have hj2 : j ≠ i := hj.2.1
          have hne : ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
            intro h
            rcases h with h | h
            · exact hj1 (Fin.ext (by simp [i_next, h]))
            · omega
          simp [matC_apply_eq, hj2.symm, hne]
        rw [hrest, add_zero]
        have hc0 : matC K k i i = (2⁻¹ : K) * (-3 : K) := by simp [hi0]
        have hc1 : matC K k i i_next = (2⁻¹ : K) := by
          have hne : i ≠ i_next := by simp [Fin.ext_iff, i_next]
          have hadj : i.val + 1 = i_next.val := rfl
          simp [matC_apply_eq, hne, hadj]
        have hw0 : w i = -((k : K) / (2 * (k : K) + 1)) := by
          dsimp only [w]
          rw [hi0, Nat.sub_zero, neg_div]
        have hw1 : w i_next = -(((k : K) - 1) / (2 * (k : K) + 1)) := by
          have hk1 : 1 ≤ k := by omega
          dsimp only [w]
          have hin : i_next.val = 1 := by simp [i_next, hi0]
          rw [hin, Nat.cast_sub hk1, Nat.cast_one, neg_div]
        rw [hc0, hc1, hw0, hw1]
        field_simp
        ring
      · have hk1 : k = 1 := by omega
        have h3 : (3 : K) ≠ 0 := by
          have hodd' := hodd
          rw [hk1] at hodd'
          norm_num at hodd'
          exact hodd'
        have hrem : ∑ j ∈ Finset.univ.erase i, matC K k i j * w j = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          exfalso; apply hji; apply Fin.ext; omega
        rw [hrem, add_zero]
        have hc0 : matC K k i i = (2⁻¹ : K) * (-3 : K) := by simp [hi0]
        have hw0 : w i = -((k : K) / (2 * (k : K) + 1)) := by
          dsimp only [w]
          rw [hi0, Nat.sub_zero, neg_div]
        have h21 : (2 * (1 : K) + 1) = 3 := by ring
        rw [hc0, hw0, hk1]
        push_cast
        rw [h21, show (2⁻¹ : K) * (-3 : K) * -(1 / 3) = 2⁻¹ * (3 * 3⁻¹) by ring,
          mul_inv_cancel₀ h3, mul_one]
    · simp only [hi0, ↓reduceIte]
      let i_prev : Fin k := ⟨i.val - 1, by omega⟩
      have hmem_prev : i_prev ∈ Finset.univ.erase i := by
        simp [Finset.mem_erase, Fin.ext_iff, i_prev]; omega
      rw [← Finset.add_sum_erase _ _ hmem_prev]
      by_cases hi_lt : i.val + 1 < k
      · let i_next : Fin k := ⟨i.val + 1, hi_lt⟩
        have hmem_next : i_next ∈ (Finset.univ.erase i).erase i_prev := by
          simp [Finset.mem_erase, Fin.ext_iff, i_next, i_prev]; omega
        rw [← Finset.add_sum_erase _ _ hmem_next]
        have hrest :
            ∑ j ∈ ((Finset.univ.erase i).erase i_prev).erase i_next,
              matC K k i j * w j = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase] at hj
          have hj_next : j ≠ i_next := hj.1
          have hj_prev : j ≠ i_prev := hj.2.1
          have hj_i : j ≠ i := hj.2.2.1
          have hne : ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
            intro h
            rcases h with h | h
            · exact hj_next (Fin.ext (by simp [i_next, h]))
            · exact hj_prev (Fin.ext (by simp [i_prev]; omega))
          simp [matC_apply_eq, hj_i.symm, hne]
        rw [hrest, add_zero]
        have hc0 : matC K k i i = (2⁻¹ : K) * (-2 : K) := by simp [hi0]
        have hcp : matC K k i i_prev = (2⁻¹ : K) := by
          have hne : i ≠ i_prev := by simp [Fin.ext_iff, i_prev]; omega
          have hadj : i_prev.val + 1 = i.val := by simp [i_prev]; omega
          simp [matC_apply_eq, hne, hadj]
        have hcn : matC K k i i_next = (2⁻¹ : K) := by
          have hne : i ≠ i_next := by simp [Fin.ext_iff, i_next]
          have hadj : i.val + 1 = i_next.val := rfl
          simp [matC_apply_eq, hne, hadj]
        have hle_i : i.val ≤ k := i.isLt.le
        have hle_p : i_prev.val ≤ k := i_prev.isLt.le
        have hle_n : i_next.val ≤ k := i_next.isLt.le
        have hi_ge : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr hi0
        have hw0 : w i = -(((k : K) - i.val) / (2 * (k : K) + 1)) := by
          dsimp only [w]
          rw [Nat.cast_sub hle_i, neg_div]
        have hwp : w i_prev = -(((k : K) - ((i.val : K) - 1)) / (2 * (k : K) + 1)) := by
          dsimp only [w]
          rw [Nat.cast_sub hle_p, show i_prev.val = i.val - 1 from rfl,
            Nat.cast_sub hi_ge, Nat.cast_one, neg_div]
        have hwn : w i_next = -(((k : K) - ((i.val : K) + 1)) / (2 * (k : K) + 1)) := by
          dsimp only [w]
          rw [Nat.cast_sub hle_n, show i_next.val = i.val + 1 from rfl,
            Nat.cast_add, Nat.cast_one, neg_div]
        rw [hc0, hcp, hcn, hw0, hwp, hwn]
        field_simp
        ring
      · have hrest :
            ∑ j ∈ (Finset.univ.erase i).erase i_prev, matC K k i j * w j = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [Finset.mem_erase, Finset.mem_erase] at hj
          have hj_prev : j ≠ i_prev := hj.1
          have hj_i : j ≠ i := hj.2.1
          have hne : ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
            intro h
            rcases h with h | h
            · omega
            · exact hj_prev (Fin.ext (by simp [i_prev]; omega))
          simp [matC_apply_eq, hj_i.symm, hne]
        rw [hrest, add_zero]
        have hc0 : matC K k i i = (2⁻¹ : K) * (-2 : K) := by simp [hi0]
        have hcp : matC K k i i_prev = (2⁻¹ : K) := by
          have hne : i ≠ i_prev := by simp [Fin.ext_iff, i_prev]; omega
          have hadj : i_prev.val + 1 = i.val := by simp [i_prev]; omega
          simp [matC_apply_eq, hne, hadj]
        have hik : i.val + 1 = k := by omega
        have hsub0 : k - i.val = 1 := by omega
        have hsubp : k - i_prev.val = 2 := by simp [i_prev]; omega
        have hw0 : w i = -((1 : K) / (2 * (k : K) + 1)) := by
          dsimp only [w]
          rw [hsub0, Nat.cast_one, neg_div]
        have hwp : w i_prev = -((2 : K) / (2 * (k : K) + 1)) := by
          dsimp only [w]
          rw [hsubp, Nat.cast_ofNat, neg_div]
        rw [hc0, hcp, hw0, hwp]
        field_simp
        ring
  have hinv : (matC K k)⁻¹ *ᵥ vecF K k = w := by
    rw [← hw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_det_matC h2 hodd),
      Matrix.one_mulVec]
  rw [hinv, dotProduct]
  cases k with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_succ]
    have hrest :
        ∑ j : Fin m, vecF K (m + 1) j.succ * w j.succ = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [vecF_apply_eq h2]
    rw [hrest, add_zero]
    simp only [vecF_apply_eq h2, Fin.val_zero, ↓reduceIte]
    dsimp only [w]
    rw [Fin.val_zero, Nat.sub_zero]
    field_simp

/-- Determinant of `matC K k` over any characteristic-zero field `K`:
`det(C_k) = (-1)^k * (2k + 1) / 2^k`. -/
theorem det_matC_charZero (K : Type*) [Field K] [CharZero K] (k : ℕ) :
    (matC K k).det = (-1 : K) ^ k * (2 * (k : K) + 1) / (2 : K) ^ k :=
  det_matC two_ne_zero k

/-- Quadratic form evaluation `F_k C_k⁻¹ F_kᵀ = -k / (2 * (2k + 1))` over any
characteristic-zero field `K`. -/
theorem vecF_dotProduct_inv_mulVec_vecF_charZero (K : Type*) [Field K] [CharZero K] (k : ℕ) :
    vecF K k ⬝ᵥ ((matC K k)⁻¹ *ᵥ vecF K k) = -((k : K) / (2 * (2 * (k : K) + 1))) :=
  vecF_dotProduct_inv_mulVec_vecF two_ne_zero (by exact_mod_cast (by omega : 2 * k + 1 ≠ 0))

end Matrices

/-! ### 2. Repeated-Root Second-Order Linear Recurrence -/

section LinearRecurrence

private def extendNegFourRec {K : Type*} [Ring K] (f : ℕ → K) (n : ℕ) : ℕ → K
  | 0 => f 0
  | 1 => f 1
  | m + 2 =>
      if m + 2 ≤ n then f (m + 2)
      else -4 * extendNegFourRec f n (m + 1) - 4 * extendNegFourRec f n m

private lemma extendNegFourRec_eq_of_le {K : Type*} [Ring K] (f : ℕ → K) {n k : ℕ}
    (hk : k ≤ n) : extendNegFourRec f n k = f k := by
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ m => exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hk)

private lemma extendNegFourRec_rec {K : Type*} [Ring K] {f : ℕ → K} {n : ℕ}
    (hrec : ∀ m, 2 ≤ m → m ≤ n → f m = -4 * f (m - 1) - 4 * f (m - 2)) (m : ℕ) :
    extendNegFourRec f n (m + 2) =
      -4 * extendNegFourRec f n (m + 1) - 4 * extendNegFourRec f n m := by
  change (if m + 2 ≤ n then f (m + 2)
    else -4 * extendNegFourRec f n (m + 1) - 4 * extendNegFourRec f n m) = _
  by_cases hm : m + 2 ≤ n
  · simp only [hm, ↓reduceIte]
    rw [hrec (m + 2) (by omega) hm,
      extendNegFourRec_eq_of_le f (by omega), extendNegFourRec_eq_of_le f (by omega)]
    rfl
  · simp only [hm, ↓reduceIte]

/-- Closed-form solution for the repeated-root linear recurrence
`f (m + 2) = -4 * f (m + 1) - 4 * f m` over any field of characteristic different from `2`. -/
theorem eq_of_recurrence_neg_four {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {f : ℕ → K}
    (hrec : ∀ m, f (m + 2) = -4 * f (m + 1) - 4 * f m) (n : ℕ) :
    f n = (f 0 - (n : K) / 2 * (f 1 + 2 * f 0)) * (-2 : K) ^ n := by
  have hsol : (LinearRecurrence.orderTwo (2 * (-2 : K)) ((-2 : K) ^ 2)).IsSolution f := by
    rw [LinearRecurrence.isSolution_orderTwo_iff]
    intro m
    calc
      f (m + 2) = -4 * f (m + 1) - 4 * f m := hrec m
      _ = 2 * (-2 : K) * f (m + 1) - (-2 : K) ^ 2 * f m := by ring
  have hmul := LinearRecurrence.mul_eq_of_isSolution_orderTwo_sq hsol n
  have hneg2 : (-2 : K) ≠ 0 := neg_ne_zero.mpr h2
  apply mul_left_cancel₀ hneg2
  rw [hmul, pow_succ]
  field_simp
  ring

/-- Bounded-horizon version of `eq_of_recurrence_neg_four`: if a sequence `f` satisfies the
recurrence `f m = -4 * f (m - 1) - 4 * f (m - 2)` for `2 ≤ m ≤ n`, then
`f n = (f 0 - (n : K) / 2 * (f 1 + 2 * f 0)) * (-2 : K) ^ n`. -/
theorem eq_of_recurrence_neg_four_bounded {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {n : ℕ} {f : ℕ → K}
    (hrec : ∀ m, 2 ≤ m → m ≤ n → f m = -4 * f (m - 1) - 4 * f (m - 2)) :
    f n = (f 0 - (n : K) / 2 * (f 1 + 2 * f 0)) * (-2 : K) ^ n := by
  rw [← extendNegFourRec_eq_of_le f le_rfl]
  simpa [extendNegFourRec] using eq_of_recurrence_neg_four h2 (extendNegFourRec_rec hrec) n

/-- Closed-form solution for the repeated-root linear recurrence
`f (m + 2) = -4 * f (m + 1) - 4 * f m` over any characteristic-zero field `K`. -/
theorem eq_of_recurrence_neg_four_charZero {K : Type*} [Field K] [CharZero K] {f : ℕ → K}
    (hrec : ∀ m, f (m + 2) = -4 * f (m + 1) - 4 * f m) (n : ℕ) :
    f n = (f 0 - (n : K) / 2 * (f 1 + 2 * f 0)) * (-2 : K) ^ n :=
  eq_of_recurrence_neg_four two_ne_zero hrec n

/-- Bounded-horizon version of `eq_of_recurrence_neg_four_charZero` over any characteristic-zero
field `K`. -/
theorem eq_of_recurrence_neg_four_bounded_charZero {K : Type*} [Field K] [CharZero K]
    {n : ℕ} {f : ℕ → K}
    (hrec : ∀ m, 2 ≤ m → m ≤ n → f m = -4 * f (m - 1) - 4 * f (m - 2)) :
    f n = (f 0 - (n : K) / 2 * (f 1 + 2 * f 0)) * (-2 : K) ^ n :=
  eq_of_recurrence_neg_four_bounded two_ne_zero hrec

end LinearRecurrence

/-! ### 3. Pendant-Attachment Vertex Independence -/

section PendantIndependence

/-- Canonical graph isomorphism between wedging `pathGraph 2` at vertex `u` of `G` and
attaching a single pendant path of length `1` at `u`. -/
def attachPendantEdgeIso {V : Type*} (G : SimpleGraph V) (u : V) :
    G.wedgeGraph (SimpleGraph.pathGraph 2) u 0 ≃g G.attachPendantPaths u 1 0 where
  toFun
  | .inl v => .inl v
  | .inr _ => .inr (.inl 0)
  invFun
  | .inl v => .inl v
  | .inr (.inl _) => .inr ⟨1, by decide⟩
  | .inr (.inr j) => Fin.elim0 j
  left_inv := by
    rintro (v | ⟨w, hw⟩)
    · rfl
    · have hne : w.val ≠ 0 := fun h ↦ hw (Fin.ext h)
      have hw1 : w.val = 1 := by omega
      exact congrArg Sum.inr (Subtype.ext (Fin.ext (by simp [hw1])))
  right_inv := by
    rintro (v | ⟨i, hi⟩ | j)
    · rfl
    · have hi0 : i = 0 := by omega
      subst hi0
      rfl
    · exact Fin.elim0 j
  map_rel_iff' := by
    rintro (v₁ | ⟨w₁, hw₁⟩) (v₂ | ⟨w₂, hw₂⟩)
    · simp
    · have hne : w₂.val ≠ 0 := fun h ↦ hw₂ (Fin.ext h)
      have hw2 : w₂.val = 1 := by omega
      simp [SimpleGraph.pathGraph_adj, hw2]
    · have hne : w₁.val ≠ 0 := fun h ↦ hw₁ (Fin.ext h)
      have hw1 : w₁.val = 1 := by omega
      simp [SimpleGraph.pathGraph_adj, hw1]
    · have hne1 : w₁.val ≠ 0 := fun h ↦ hw₁ (Fin.ext h)
      have hne2 : w₂.val ≠ 0 := fun h ↦ hw₂ (Fin.ext h)
      have hw1 : w₁.val = 1 := by omega
      have hw2 : w₂.val = 1 := by omega
      simp [SimpleGraph.pathGraph_adj, hw1, hw2]

/-- Image of a base vertex `.inl v` under `attachPendantEdgeIso`. -/
@[simp]
theorem attachPendantEdgeIso_apply_inl {V : Type*} (G : SimpleGraph V) (u v : V) :
    attachPendantEdgeIso G u (.inl v) = .inl v := by
  rfl

/-- Image of the pendant vertex `.inr b` under `attachPendantEdgeIso`. -/
@[simp]
theorem attachPendantEdgeIso_apply_inr {V : Type*} (G : SimpleGraph V) (u : V)
    (b : {w : Fin 2 // w ≠ 0}) :
    attachPendantEdgeIso G u (.inr b) = .inr (.inl 0) := by
  rfl

/-- Inverse image of a base vertex `.inl v` under `attachPendantEdgeIso`. -/
@[simp]
theorem attachPendantEdgeIso_symm_apply_inl {V : Type*} (G : SimpleGraph V) (u v : V) :
    (attachPendantEdgeIso G u).symm (.inl v) = .inl v := by
  rfl

/-- Inverse image of the pendant vertex `.inr (.inl i)` under `attachPendantEdgeIso`. -/
@[simp]
theorem attachPendantEdgeIso_symm_apply_inr_inl {V : Type*} (G : SimpleGraph V) (u : V)
    (i : Fin 1) :
    (attachPendantEdgeIso G u).symm (.inr (.inl i)) = .inr ⟨1, by decide⟩ := by
  rfl

/-- **Pendant-attachment vertex independence (wedge form)**: wedging a single pendant edge
`pathGraph 2` at any vertex `u₁` or `u₂` of a finite connected graph `G` yields distance matrices
with the same determinant. -/
theorem det_distanceMatrix_wedge_pathGraph_two_indep {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (u₁ u₂ : V) (R : Type*) [CommRing R] :
    ((G.wedgeGraph (SimpleGraph.pathGraph 2) u₁ 0).distanceMatrix R).det =
      ((G.wedgeGraph (SimpleGraph.pathGraph 2) u₂ 0).distanceMatrix R).det := by
  rw [(attachPendantEdgeIso G u₁).det_distanceMatrix_eq R,
    (attachPendantEdgeIso G u₂).det_distanceMatrix_eq R,
    SimpleGraph.det_distanceMatrix_attachPendantPaths_one_indep hG u₁ u₂ R]

/-- **Pendant-attachment vertex independence (pendant-path form)**: attaching a pendant path of
length `1` at any vertex `u₁` or `u₂` of a finite connected graph `G` yields distance matrices
with the same determinant. -/
theorem det_distanceMatrix_attachPendant_one_indep {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (u₁ u₂ : V) (R : Type*) [CommRing R] :
    ((G.attachPendantPaths u₁ 1 0).distanceMatrix R).det =
      ((G.attachPendantPaths u₂ 1 0).distanceMatrix R).det :=
  SimpleGraph.det_distanceMatrix_attachPendantPaths_one_indep hG u₁ u₂ R

end PendantIndependence

/-! ### 4. Bridge-to-Pendant Contraction -/

section BridgeContraction

/-- **Bridge-to-pendant contraction**: joining two finite connected graphs `G₁` and `G₂` by a
bridge edge between `v₁` and `v₂` yields the same distance-matrix determinant as identifying `v₁`
and `v₂` into a cut vertex and attaching a pendant edge `pathGraph 2` at that vertex. -/
theorem det_distanceMatrix_bridgeJoin_eq_wedge_pendant {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : G₁.Connected) (h₂ : G₂.Connected) (v₁ : V₁) (v₂ : V₂) (R : Type*) [CommRing R] :
    ((G₁.bridgeJoin G₂ v₁ v₂).distanceMatrix R).det =
      (((G₁.wedgeGraph G₂ v₁ v₂).wedgeGraph (SimpleGraph.pathGraph 2)
        (.inl v₁) 0).distanceMatrix R).det := by
  rw [SimpleGraph.det_distanceMatrix_bridgeJoin_eq h₁ h₂ v₁ v₂ R,
    (attachPendantEdgeIso (G₁.wedgeGraph G₂ v₁ v₂) (.inl v₁)).det_distanceMatrix_eq R]

end BridgeContraction

end Papers.arxiv_1308_2281
