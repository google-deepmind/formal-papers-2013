module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sian-Jheng Lin, Wei-Ho Chung, "Novel
   Repair-by-Transfer Codes and Systematic Exact-MBR Codes with Lower Complexities and Smaller
   Field Sizes", arXiv:1309.3752 (v1), https://arxiv.org/abs/1309.3752v1. Original paper copyright
   (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_1309_3752.Basic
public import TauCeti.InformationTheory.Coding.Hexacode.Basic

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.Finite.Four

/-!
# Repair-by-Transfer Codes: Construction, Zero-Arithmetic Repair, and Reconstruction

Formalizes the `(n, k, d = n - 1)` repair-by-transfer (RBT) regenerating code framework at the
`β = 1`, `α = n - 1` operating point: skew-symmetric message matrices with zero diagonal,
congruence invariance (including in characteristic `2`), block-triangular encoding matrices
instantiated via Vandermonde and extended Vandermonde matrices, symmetrization, zero-arithmetic
node repair, full-downloading data reconstruction, and the `(5, 3)` example over `GF(4)`.

## Main declarations

- `Papers.arxiv_1309_3752.IsSkewSymmetricZeroDiag`: skew-symmetry `A i j = -A j i` with zero
  diagonal `A i i = 0`.
- `Papers.arxiv_1309_3752.isSkewSymmetricZeroDiag_congruence`: congruence `Ψ * M * Ψᵀ` preserves
  `IsSkewSymmetricZeroDiag` in every characteristic.
- `Papers.arxiv_1309_3752.rbtMessageMatrix`: `n × n` skew-symmetric message matrix
  `[[S, T], [-Tᵀ, 0]]`.
- `Papers.arxiv_1309_3752.rbtEncodingMatrix`: `n × n` encoding matrix `Ψ = [Φ Δ]` with
  `Δ = [0; I_{n-k}]`, invertible whenever the top `k × k` block of `Φ` is invertible.
- `Papers.arxiv_1309_3752.isRBTEncodingMatrix_vandermonde` and
  `Papers.arxiv_1309_3752.isRBTEncodingMatrix_extVandermonde`: instantiations for `n ≤ |F|`
  and `n ≤ |F| + 1`.
- `Papers.arxiv_1309_3752.rbtSymmetrize`: involutive lower-triangular sign flip converting
  skew-symmetric `Ĉ` into symmetric `Č` with zero diagonal.
- `Papers.arxiv_1309_3752.rbtRepairFragment_rbtNodeFragment`: zero-arithmetic single-node
  repair via column lookup.
- `Papers.arxiv_1309_3752.rbtFullReconstruct`: exact recovery of `(T, S)` from `k` nodes.

## Source correspondence

- `arXiv:1309.3752v1`, Section 3 (Eqs. (20)–(25), Example 1).
- `arXiv:1309.3752v1`, Section 3.1 (Node-repairing process, Eq. (26)) and Section 3.2
  (Eqs. (27)–(30)).
-/

namespace Papers.arxiv_1309_3752

open Matrix Finset

private lemma sum_offDiag_pair_zero {ι R : Type*} [Fintype ι] [CommRing R]
    (g : ι → ι → R) (hdiag : ∀ a, g a a = 0) (hsym : ∀ a b, g a b + g b a = 0) :
    ∑ a : ι, ∑ b : ι, g a b = 0 := by
  classical
  let e := Fintype.equivFin ι
  have hreindex : ∑ a : ι, ∑ b : ι, g a b =
      ∑ a : Fin (Fintype.card ι), ∑ b : Fin (Fintype.card ι), g (e.symm a) (e.symm b) := by
    refine Fintype.sum_equiv e _ _ fun a ↦ ?_
    exact Fintype.sum_equiv e _ _ fun b ↦ by simp
  rw [hreindex]
  set f : Fin (Fintype.card ι) → Fin (Fintype.card ι) → R := fun a b ↦ g (e.symm a) (e.symm b)
  have hfdiag : ∀ a, f a a = 0 := fun a ↦ hdiag (e.symm a)
  have hfsym : ∀ a b, f a b + f b a = 0 := fun a b ↦ hsym (e.symm a) (e.symm b)
  have hsplit : ∀ a, ∑ b, f a b =
      f a a + (∑ b ∈ Iio a, f a b) + (∑ b ∈ Ioi a, f a b) := by
    intro a
    have huniv : (univ : Finset (Fin (Fintype.card ι))) = insert a (Iio a ∪ Ioi a) := by
      ext b
      simp only [mem_univ, mem_insert, mem_union, mem_Iio, mem_Ioi, true_iff]
      rcases lt_trichotomy b a with hlt | rfl | hgt
      · exact Or.inr (Or.inl hlt)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hgt)
    have hnotmem : a ∉ Iio a ∪ Ioi a := by
      rw [mem_union, mem_Iio, mem_Ioi]
      omega
    have hdisj : Disjoint (Iio a) (Ioi a) :=
      Finset.disjoint_left.mpr fun b hb1 hb2 ↦ lt_asymm (mem_Iio.mp hb1) (mem_Ioi.mp hb2)
    rw [huniv, sum_insert hnotmem, sum_union hdisj]
    ring
  have hsplit0 : ∀ a, ∑ b, f a b =
      (∑ b ∈ Iio a, f a b) + (∑ b ∈ Ioi a, f a b) :=
    fun a ↦ by rw [hsplit a, hfdiag a, zero_add]
  rw [Finset.sum_congr rfl fun a _ ↦ hsplit0 a, sum_add_distrib]
  have hswap : ∑ a, ∑ b ∈ Ioi a, f a b = ∑ a, ∑ b ∈ Iio a, f b a := by
    have hL : ∑ a, ∑ b ∈ Ioi a, f a b =
        ∑ p ∈ (univ ×ˢ univ).filter (fun p : Fin (Fintype.card ι) × Fin (Fintype.card ι) ↦
          p.1 < p.2), f p.1 p.2 := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_filter]
      congr 1
      ext b
      simp
    have hR : ∑ a, ∑ b ∈ Iio a, f b a =
        ∑ p ∈ (univ ×ˢ univ).filter (fun p : Fin (Fintype.card ι) × Fin (Fintype.card ι) ↦
          p.2 < p.1), f p.2 p.1 := by
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_filter]
      congr 1
      ext b
      simp
    rw [hL, hR]
    refine Finset.sum_bij (fun p _ ↦ Prod.swap p) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_product, mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro p hp
      simp only [mem_filter, mem_product, mem_univ, true_and] at hp
      exact ⟨Prod.swap p, by simp [hp], Prod.swap_swap p⟩
    · intro p _
      rfl
  rw [hswap, ← sum_add_distrib]
  refine sum_eq_zero fun a _ ↦ ?_
  rw [← sum_add_distrib]
  exact sum_eq_zero fun b _ ↦ hfsym a b

public section

/-! ### Skew-Symmetric Matrices and RBT Message Matrix -/

/-- A square matrix `A` is skew-symmetric with zero diagonal if `A i j = -A j i` for all `i, j`
and `A i i = 0` for all `i` (the zero-diagonal condition is essential in characteristic `2`). -/
def IsSkewSymmetricZeroDiag {ι F : Type*} [Neg F] [Zero F] (A : Matrix ι ι F) : Prop :=
  (∀ i j, A i j = -A j i) ∧ (∀ i, A i i = 0)

theorem IsSkewSymmetricZeroDiag.apply_symm {ι F : Type*} [Neg F] [Zero F]
    {A : Matrix ι ι F} (hA : IsSkewSymmetricZeroDiag A) (i j : ι) :
    A i j = -A j i :=
  hA.1 i j

theorem IsSkewSymmetricZeroDiag.diag {ι F : Type*} [Neg F] [Zero F]
    {A : Matrix ι ι F} (hA : IsSkewSymmetricZeroDiag A) (i : ι) :
    A i i = 0 :=
  hA.2 i

theorem IsSkewSymmetricZeroDiag.transpose_eq_neg {ι F : Type*} [Neg F] [Zero F]
    {A : Matrix ι ι F} (hA : IsSkewSymmetricZeroDiag A) :
    Aᵀ = -A := by
  ext i j
  simp [hA.1 j i]

theorem IsSkewSymmetricZeroDiag.submatrix {ι κ F : Type*} [Neg F] [Zero F]
    {A : Matrix ι ι F} (hA : IsSkewSymmetricZeroDiag A) (f : κ → ι) :
    IsSkewSymmetricZeroDiag (A.submatrix f f) :=
  ⟨fun i j ↦ hA.1 (f i) (f j), fun i ↦ hA.2 (f i)⟩

/-- Congruence invariance: if `M` is skew-symmetric with zero diagonal, then `Ψ * M * Ψᵀ` is
also skew-symmetric with zero diagonal, including in characteristic `2`. -/
theorem isSkewSymmetricZeroDiag_congruence {ι κ R : Type*} [Fintype ι] [CommRing R]
    (Ψ : Matrix κ ι R) {M : Matrix ι ι R} (hM : IsSkewSymmetricZeroDiag M) :
    IsSkewSymmetricZeroDiag (Ψ * M * Ψᵀ) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · have h1 : (Ψ * M * Ψᵀ) i j = ∑ a, ∑ b, Ψ i b * M b a * Ψ j a := by
      simp only [Matrix.mul_apply, transpose_apply]
      exact sum_congr rfl fun a _ ↦ sum_mul _ _ _
    have h2 : (Ψ * M * Ψᵀ) j i = ∑ a, ∑ b, Ψ j a * M a b * Ψ i b := by
      simp only [Matrix.mul_apply, transpose_apply]
      rw [Finset.sum_comm]
      exact sum_congr rfl fun a _ ↦ sum_mul _ _ _
    rw [h1, h2, ← Finset.sum_neg_distrib]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [hM.1 b a]
    ring
  · have hexp : (Ψ * M * Ψᵀ) i i = ∑ a, ∑ b, Ψ i b * M b a * Ψ i a := by
      simp only [Matrix.mul_apply, transpose_apply]
      exact sum_congr rfl fun a _ ↦ sum_mul _ _ _
    rw [hexp]
    refine sum_offDiag_pair_zero (fun a b ↦ Ψ i b * M b a * Ψ i a) (fun a ↦ ?_) (fun a b ↦ ?_)
    · simp [hM.2 a]
    · rw [hM.1 b a]
      ring

/-- RBT message matrix `M̂ = [[Ŝ, T̂], [-T̂ᵀ, 0]]` indexed by `Fin k ⊕ Fin (n - k)`
(Eq. (20)). -/
def rbtMessageMatrix {F : Type*} [Neg F] [Zero F] {n k : ℕ}
    (S : Matrix (Fin k) (Fin k) F) (T : Matrix (Fin k) (Fin (n - k)) F) :
    Matrix (Fin k ⊕ Fin (n - k)) (Fin k ⊕ Fin (n - k)) F :=
  fromBlocks S T (-Tᵀ) 0

@[simp]
theorem rbtMessageMatrix_inl_inl {F : Type*} [Neg F] [Zero F] {n k : ℕ}
    (S : Matrix (Fin k) (Fin k) F) (T : Matrix (Fin k) (Fin (n - k)) F) (i j : Fin k) :
    rbtMessageMatrix S T (Sum.inl i) (Sum.inl j) = S i j := by
  unfold rbtMessageMatrix
  simp

@[simp]
theorem rbtMessageMatrix_inl_inr {F : Type*} [Neg F] [Zero F] {n k : ℕ}
    (S : Matrix (Fin k) (Fin k) F) (T : Matrix (Fin k) (Fin (n - k)) F)
    (i : Fin k) (j : Fin (n - k)) :
    rbtMessageMatrix S T (Sum.inl i) (Sum.inr j) = T i j := by
  unfold rbtMessageMatrix
  simp

@[simp]
theorem rbtMessageMatrix_inr_inl {F : Type*} [Neg F] [Zero F] {n k : ℕ}
    (S : Matrix (Fin k) (Fin k) F) (T : Matrix (Fin k) (Fin (n - k)) F)
    (i : Fin (n - k)) (j : Fin k) :
    rbtMessageMatrix S T (Sum.inr i) (Sum.inl j) = -T j i := by
  unfold rbtMessageMatrix
  simp

@[simp]
theorem rbtMessageMatrix_inr_inr {F : Type*} [Neg F] [Zero F] {n k : ℕ}
    (S : Matrix (Fin k) (Fin k) F) (T : Matrix (Fin k) (Fin (n - k)) F)
    (i j : Fin (n - k)) :
    rbtMessageMatrix S T (Sum.inr i) (Sum.inr j) = 0 := by
  unfold rbtMessageMatrix
  rfl

/-- `rbtMessageMatrix S T` is skew-symmetric with zero diagonal whenever `S` is. -/
theorem isSkewSymmetricZeroDiag_rbtMessageMatrix {F : Type*} [AddGroup F] {n k : ℕ}
    {S : Matrix (Fin k) (Fin k) F} (hS : IsSkewSymmetricZeroDiag S)
    (T : Matrix (Fin k) (Fin (n - k)) F) :
    IsSkewSymmetricZeroDiag (rbtMessageMatrix S T) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rcases i with i | i <;> rcases j with j | j
    · rw [rbtMessageMatrix_inl_inl, rbtMessageMatrix_inl_inl, hS.1]
    · rw [rbtMessageMatrix_inl_inr, rbtMessageMatrix_inr_inl, neg_neg]
    · rw [rbtMessageMatrix_inr_inl, rbtMessageMatrix_inl_inr]
    · rw [rbtMessageMatrix_inr_inr, rbtMessageMatrix_inr_inr, neg_zero]
  · rcases i with i | i
    · rw [rbtMessageMatrix_inl_inl, hS.2]
    · rw [rbtMessageMatrix_inr_inr]

/-! ### RBT Encoding Matrix and Vandermonde Instantiations -/

/-- Right block `Δ̂ = [0; I_{n-k}]` of the RBT encoding matrix (Eq. (22)). -/
def rbtRightEncoding (n k : ℕ) (F : Type*) [Zero F] [One F] :
    Matrix (Fin k ⊕ Fin (n - k)) (Fin (n - k)) F :=
  fromRows 0 1

/-- Full RBT encoding matrix `Ψ̂ = [Φ̂ Δ̂]` (Eqs. (21)–(22)). -/
def rbtEncodingMatrix {F : Type*} [Zero F] [One F] {n k : ℕ}
    (Φ : Matrix (Fin k ⊕ Fin (n - k)) (Fin k) F) :
    Matrix (Fin k ⊕ Fin (n - k)) (Fin k ⊕ Fin (n - k)) F :=
  fromCols Φ (rbtRightEncoding n k F)

theorem rbtEncodingMatrix_eq_fromBlocks {F : Type*} [Zero F] [One F] {n k : ℕ}
    (Φ : Matrix (Fin k ⊕ Fin (n - k)) (Fin k) F) :
    rbtEncodingMatrix Φ =
      fromBlocks (Φ.submatrix Sum.inl id) 0 (Φ.submatrix Sum.inr id) 1 := by
  unfold rbtEncodingMatrix rbtRightEncoding
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [fromRows, fromBlocks, Sum.elim]

/-- The determinant of `rbtEncodingMatrix Φ` equals the determinant of its top `k × k` block. -/
theorem det_rbtEncodingMatrix {F : Type*} [CommRing F] {n k : ℕ}
    (Φ : Matrix (Fin k ⊕ Fin (n - k)) (Fin k) F) :
    (rbtEncodingMatrix Φ).det = (Φ.submatrix Sum.inl id).det := by
  rw [rbtEncodingMatrix_eq_fromBlocks, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]

/-- If the top `k × k` block `Φ.submatrix Sum.inl id` is invertible, then `rbtEncodingMatrix Φ`
is invertible. -/
theorem isUnit_rbtEncodingMatrix {F : Type*} [CommRing F] {n k : ℕ}
    {Φ : Matrix (Fin k ⊕ Fin (n - k)) (Fin k) F}
    (hΦ : IsUnit (Φ.submatrix Sum.inl id)) :
    IsUnit (rbtEncodingMatrix Φ) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_rbtEncodingMatrix]
  exact (Matrix.isUnit_iff_isUnit_det _).mp hΦ

/-- RBT encoding conditions: any `k` rows of `Φ̂` are linearly independent, and `Ψ̂ = [Φ̂ Δ̂]`
is nonsingular (Section 3). -/
def IsRBTEncodingMatrix {F : Type*} [CommRing F] {n k : ℕ}
    (Φ : Matrix (Fin k ⊕ Fin (n - k)) (Fin k) F) : Prop :=
  (∀ g : Fin k ↪ Fin k ⊕ Fin (n - k), IsUnit (Φ.submatrix g id)) ∧
  IsUnit (rbtEncodingMatrix Φ)

/-- Any `Φ̂` whose `k × k` row submatrices are all invertible automatically makes `Ψ̂ = [Φ̂ Δ̂]`
invertible. -/
theorem isRBTEncodingMatrix_of_submatrix_isUnit {F : Type*} [CommRing F] {n k : ℕ}
    {Φ : Matrix (Fin k ⊕ Fin (n - k)) (Fin k) F}
    (h : ∀ g : Fin k ↪ Fin k ⊕ Fin (n - k), IsUnit (Φ.submatrix g id)) :
    IsRBTEncodingMatrix Φ :=
  ⟨h, isUnit_rbtEncodingMatrix (h Function.Embedding.inl)⟩

/-- Rectangular `(k + (n - k)) × k` Vandermonde matrix `Φ̂_{i,j} = α_i ^ j`. -/
def vandermondeLeftEncoding {F : Type*} [Semiring F] {n k : ℕ}
    (α : Fin k ⊕ Fin (n - k) → F) :
    Matrix (Fin k ⊕ Fin (n - k)) (Fin k) F :=
  Matrix.of fun i j ↦ α i ^ j.1

@[simp]
theorem vandermondeLeftEncoding_apply {F : Type*} [Semiring F] {n k : ℕ}
    (α : Fin k ⊕ Fin (n - k) → F) (i : Fin k ⊕ Fin (n - k)) (j : Fin k) :
    vandermondeLeftEncoding α i j = α i ^ j.1 := by
  unfold vandermondeLeftEncoding
  simp

/-- Any injective evaluation vector `α` yields a valid RBT encoding matrix via
`vandermondeLeftEncoding α` (feasible whenever `n ≤ Fintype.card F`). -/
theorem isRBTEncodingMatrix_vandermonde {F : Type*} [Field F] {n k : ℕ}
    {α : Fin k ⊕ Fin (n - k) → F} (hα : Function.Injective α) :
    IsRBTEncodingMatrix (vandermondeLeftEncoding α) := by
  refine isRBTEncodingMatrix_of_submatrix_isUnit fun g ↦ ?_
  have hsub : (vandermondeLeftEncoding α).submatrix g id = Matrix.vandermonde (α ∘ g) := by
    ext i j
    simp [Matrix.vandermonde]
  rw [hsub, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
  exact hα.comp g.injective

/-- Existence of a Vandermonde RBT encoding matrix whenever `k ≤ n` and `n ≤ Fintype.card F`. -/
theorem exists_isRBTEncodingMatrix_vandermonde (F : Type*) [Field F] [Fintype F]
    {n k : ℕ} (hkn : k ≤ n) (hnF : n ≤ Fintype.card F) :
    ∃ Φ : Matrix (Fin k ⊕ Fin (n - k)) (Fin k) F, IsRBTEncodingMatrix Φ := by
  have hcard : Fintype.card (Fin k ⊕ Fin (n - k)) ≤ Fintype.card F := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact ⟨vandermondeLeftEncoding e, isRBTEncodingMatrix_vandermonde e.injective⟩

/-- Extended Vandermonde matrix `(k + (n - k)) × k` appending the point at infinity
`[0, ..., 0, 1]` at row `i_inf` to Vandermonde rows on the remaining `n - 1` positions. -/
def extVandermondeLeftEncoding {F : Type*} [Zero F] [One F] [Pow F ℕ] {n k : ℕ}
    (i_inf : Fin k ⊕ Fin (n - k))
    (α : { i : Fin k ⊕ Fin (n - k) // i ≠ i_inf } → F) :
    Matrix (Fin k ⊕ Fin (n - k)) (Fin k) F :=
  Matrix.of fun i j ↦
    if h : i = i_inf then
      if j.1 + 1 = k then 1 else 0
    else
      α ⟨i, h⟩ ^ j.1

/-- Any injective `α` on the `n - 1` finite points yields a valid RBT encoding matrix via
`extVandermondeLeftEncoding` for `1 ≤ k` (feasible up to `n = Fintype.card F + 1`). -/
theorem isRBTEncodingMatrix_extVandermonde {F : Type*} [Field F] {n k : ℕ} (hk : 1 ≤ k)
    (i_inf : Fin k ⊕ Fin (n - k))
    {α : { i : Fin k ⊕ Fin (n - k) // i ≠ i_inf } → F} (hα : Function.Injective α) :
    IsRBTEncodingMatrix (extVandermondeLeftEncoding i_inf α) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  refine isRBTEncodingMatrix_of_submatrix_isUnit fun g ↦ ?_
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  by_cases hmem : ∃ r₀ : Fin (m + 1), g r₀ = i_inf
  · obtain ⟨r₀, hr₀⟩ := hmem
    set M := (extVandermondeLeftEncoding i_inf α).submatrix g id
    set c_last : Fin (m + 1) := Fin.last m
    rw [Matrix.det_succ_row M r₀]
    have hrow : ∀ j : Fin (m + 1), M r₀ j = if j = c_last then 1 else 0 := by
      intro j
      simp only [M, submatrix_apply, id_eq, extVandermondeLeftEncoding, of_apply,
        dite_eq_left_of_eq_true (eq_true hr₀)]
      by_cases hj : j = c_last
      · subst hj
        simp [c_last]
      · have hne : j.1 ≠ m := fun heq ↦ hj (Fin.ext heq)
        simp [hj, c_last, hne]
    rw [Finset.sum_eq_single c_last]
    · simp only [hrow c_last, ↓reduceIte, mul_one]
      have hminor : M.submatrix r₀.succAbove c_last.succAbove =
          Matrix.vandermonde (fun a : Fin m ↦
            α ⟨g (r₀.succAbove a),
              fun h ↦ r₀.succAbove_ne a (g.injective (h.trans hr₀.symm))⟩) := by
        ext a b
        have hne : g (r₀.succAbove a) ≠ i_inf :=
          fun h ↦ r₀.succAbove_ne a (g.injective (h.trans hr₀.symm))
        have hb : c_last.succAbove b = b.castSucc :=
          Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last b)
        simp only [M, submatrix_apply, extVandermondeLeftEncoding, of_apply,
          dite_eq_right_of_eq_false (eq_false hne), Matrix.vandermonde, hb, id_eq,
          Fin.val_castSucc]
      rw [hminor]
      have hne_sign : ((-1 : F) ^ (r₀.1 + c_last.1)) ≠ 0 := pow_ne_zero _ (by norm_num)
      refine mul_ne_zero hne_sign ?_
      rw [Matrix.det_vandermonde_ne_zero_iff]
      intro a₁ a₂ ha
      have h1 := Subtype.ext_iff.mp (hα ha)
      exact Fin.succAbove_right_injective (g.injective h1)
    · intro j _ hj
      simp [hrow j, hj]
    · intro hnot
      exact absurd (mem_univ c_last) hnot
  · push Not at hmem
    have hsub : (extVandermondeLeftEncoding i_inf α).submatrix g id =
        Matrix.vandermonde (fun r ↦ α ⟨g r, hmem r⟩) := by
      ext r j
      simp only [submatrix_apply, id_eq, extVandermondeLeftEncoding, of_apply,
        dite_eq_right_of_eq_false (eq_false (hmem r)), Matrix.vandermonde]
    rw [hsub, Matrix.det_vandermonde_ne_zero_iff]
    intro r₁ r₂ hr
    exact g.injective (Subtype.ext_iff.mp (hα hr))

/-! ### RBT Congruence, Symmetrization, and Zero-Arithmetic Node Repair -/

/-- RBT codeword congruence `Ĉ = Ψ̂ * M̂ * Ψ̂ᵀ`. -/
def rbtCongruence {F : Type*} [CommRing F] {n k : ℕ}
    (Φ : Matrix (Fin k ⊕ Fin (n - k)) (Fin k) F)
    (S : Matrix (Fin k) (Fin k) F) (T : Matrix (Fin k) (Fin (n - k)) F) :
    Matrix (Fin k ⊕ Fin (n - k)) (Fin k ⊕ Fin (n - k)) F :=
  rbtEncodingMatrix Φ * rbtMessageMatrix S T * (rbtEncodingMatrix Φ)ᵀ

theorem rbtCongruence_def {F : Type*} [CommRing F] {n k : ℕ}
    (Φ : Matrix (Fin k ⊕ Fin (n - k)) (Fin k) F)
    (S : Matrix (Fin k) (Fin k) F) (T : Matrix (Fin k) (Fin (n - k)) F) :
    rbtCongruence Φ S T =
      rbtEncodingMatrix Φ * rbtMessageMatrix S T * (rbtEncodingMatrix Φ)ᵀ := by
  unfold rbtCongruence
  rfl

/-- `rbtCongruence Φ S T` is skew-symmetric with zero diagonal whenever `S` is. -/
theorem isSkewSymmetricZeroDiag_rbtCongruence {F : Type*} [CommRing F] {n k : ℕ}
    (Φ : Matrix (Fin k ⊕ Fin (n - k)) (Fin k) F)
    {S : Matrix (Fin k) (Fin k) F} (hS : IsSkewSymmetricZeroDiag S)
    (T : Matrix (Fin k) (Fin (n - k)) F) :
    IsSkewSymmetricZeroDiag (rbtCongruence Φ S T) :=
  isSkewSymmetricZeroDiag_congruence (rbtEncodingMatrix Φ)
    (isSkewSymmetricZeroDiag_rbtMessageMatrix hS T)

/-- Symmetrization operator `Č[j, i] = if j ≤ i then Ĉ[j, i] else -Ĉ[j, i]` (Eq. (23)). -/
def rbtSymmetrize {F : Type*} [Neg F] {n : ℕ}
    (C_hat : Matrix (Fin n) (Fin n) F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun j i ↦ if j.1 ≤ i.1 then C_hat j i else -C_hat j i

@[simp]
theorem rbtSymmetrize_apply {F : Type*} [Neg F] {n : ℕ}
    (C_hat : Matrix (Fin n) (Fin n) F) (j i : Fin n) :
    rbtSymmetrize C_hat j i = if j.1 ≤ i.1 then C_hat j i else -C_hat j i := by
  unfold rbtSymmetrize
  simp

/-- When `Ĉ` is skew-symmetric with zero diagonal, `rbtSymmetrize Ĉ` is symmetric and has zero
diagonal. -/
theorem isSymm_rbtSymmetrize {F : Type*} [AddGroup F] {n : ℕ}
    {C_hat : Matrix (Fin n) (Fin n) F} (hC : IsSkewSymmetricZeroDiag C_hat) :
    (rbtSymmetrize C_hat).IsSymm ∧ ∀ i, rbtSymmetrize C_hat i i = 0 := by
  refine ⟨?_, fun i ↦ by simp [hC.2 i]⟩
  ext i j
  simp only [transpose_apply, rbtSymmetrize_apply]
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · have h1 : i.1 ≤ j.1 := Nat.le_of_lt hlt
    have h2 : ¬ j.1 ≤ i.1 := Nat.not_le_of_gt hlt
    simp [h1, h2, hC.1 i j]
  · have hij : i = j := Fin.ext heq
    subst hij
    simp
  · have h1 : ¬ i.1 ≤ j.1 := Nat.not_le_of_gt hgt
    have h2 : j.1 ≤ i.1 := Nat.le_of_lt hgt
    simp [h1, h2, hC.1 j i]

/-- `rbtSymmetrize` is an involution: applying it twice recovers `Ĉ` from `Č`
(Section 3.2). -/
theorem rbtSymmetrize_involutive {F : Type*} [AddGroup F] {n : ℕ}
    (C_hat : Matrix (Fin n) (Fin n) F) :
    rbtSymmetrize (rbtSymmetrize C_hat) = C_hat := by
  ext j i
  simp only [rbtSymmetrize_apply]
  split_ifs <;> simp

/-- In characteristic `2`, `rbtSymmetrize C_hat = C_hat` without any arithmetic. -/
theorem rbtSymmetrize_eq_self_of_charTwo {F : Type*} [Ring F] [CharP F 2] {n : ℕ}
    (C_hat : Matrix (Fin n) (Fin n) F) :
    rbtSymmetrize C_hat = C_hat := by
  ext j i
  simp only [rbtSymmetrize_apply, CharTwo.neg_eq, ite_self]

/-- The `n - 1` off-diagonal codeword entries stored by storage node `i : Fin n`. -/
def rbtNodeFragment {F : Type*} {n : ℕ}
    (C_check : Matrix (Fin n) (Fin n) F) (i : Fin n) :
    { j : Fin n // j ≠ i } → F :=
  fun j ↦ C_check i j.1

@[simp]
theorem rbtNodeFragment_apply {F : Type*} {n : ℕ}
    (C_check : Matrix (Fin n) (Fin n) F) (i : Fin n) (j : { j : Fin n // j ≠ i }) :
    rbtNodeFragment C_check i j = C_check i j.1 := by
  unfold rbtNodeFragment
  rfl

/-- Each node stores `α = n - 1` symbols. -/
theorem card_rbtNodeFragment_index {n : ℕ} (i : Fin n) :
    Fintype.card { j : Fin n // j ≠ i } = n - 1 := by
  rw [Fintype.card_subtype_compl]
  simp

/-- Zero-arithmetic node-repairing process (Section 3.1): replacement node `h₀` directly copies
`Č[i, h₀]` from each surviving node `i ≠ h₀`. -/
def rbtRepairFragment {F : Type*} {n : ℕ}
    (frags : ∀ i : Fin n, { j : Fin n // j ≠ i } → F) (h₀ : Fin n) :
    { i : Fin n // i ≠ h₀ } → F :=
  fun i ↦ frags i.1 ⟨h₀, i.2.symm⟩

/-- Exact zero-arithmetic node repair: whenever `Č` is symmetric, `rbtRepairFragment` exactly
recovers the failed node's stored vector `rbtNodeFragment C_check h₀`. -/
theorem rbtRepairFragment_rbtNodeFragment {F : Type*} {n : ℕ}
    {C_check : Matrix (Fin n) (Fin n) F} (hC : C_check.IsSymm) (h₀ : Fin n) :
    rbtRepairFragment (rbtNodeFragment C_check) h₀ = rbtNodeFragment C_check h₀ := by
  ext i
  unfold rbtRepairFragment rbtNodeFragment
  exact (hC.apply i.1 h₀).symm

/-! ### Full-Downloading Data Reconstruction (Section 3.2) -/

/-- Full-downloading data reconstruction (Eqs. (27)–(30)): from `k` distinct nodes
`g : Fin k ↪ (Fin k ⊕ Fin (n - k))`, post-multiplying `Ĉ_DC` by `(Ψ̂ᵀ)⁻¹` gives
`D̂_DC = [Φ̂_DC Ŝ - Δ̂_DC T̂ᵀ, Φ̂_DC T̂]`, from which `T̂` and `Ŝ` are recovered algebraically. -/
theorem rbtFullReconstruct {F : Type*} [Field F] {n k : ℕ}
    (Φ : Matrix (Fin k ⊕ Fin (n - k)) (Fin k) F)
    (S : Matrix (Fin k) (Fin k) F) (T : Matrix (Fin k) (Fin (n - k)) F)
    (g : Fin k ↪ Fin k ⊕ Fin (n - k))
    (hΨ : IsUnit (rbtEncodingMatrix Φ))
    (hΦ : IsUnit (Φ.submatrix g id)) :
    let Ψ := rbtEncodingMatrix Φ
    let C_hat_DC := (rbtCongruence Φ S T).submatrix g id
    let D_hat_DC := C_hat_DC * (Ψᵀ)⁻¹
    let Φ_DC := Φ.submatrix g id
    let Δ_DC := (rbtRightEncoding n k F).submatrix g id
    let T_rec := Φ_DC⁻¹ * D_hat_DC.submatrix id Sum.inr
    let S_rec := Φ_DC⁻¹ * (D_hat_DC.submatrix id Sum.inl + Δ_DC * T_recᵀ)
    T_rec = T ∧ S_rec = S := by
  intro Ψ C_hat_DC D_hat_DC Φ_DC Δ_DC T_rec S_rec
  have hΨT_unit : IsUnit Ψᵀ := by
    obtain ⟨u, hu⟩ := hΨ
    refine ⟨⟨u.1ᵀ, u.2ᵀ, ?_, ?_⟩, congrArg transpose hu⟩
    · rw [← transpose_mul, u.inv_val, transpose_one]
    · rw [← transpose_mul, u.val_inv, transpose_one]
  have hΨT_det : IsUnit Ψᵀ.det := (Matrix.isUnit_iff_isUnit_det _).mp hΨT_unit
  have hΦ_det : IsUnit Φ_DC.det := (Matrix.isUnit_iff_isUnit_det _).mp hΦ
  have hCDC : C_hat_DC = (Ψ.submatrix g id) * rbtMessageMatrix S T * Ψᵀ := by
    ext r c
    simp only [C_hat_DC, rbtCongruence, submatrix_apply, id_eq, Matrix.mul_apply]
    rfl
  have hDDC : D_hat_DC = (Ψ.submatrix g id) * rbtMessageMatrix S T := by
    change C_hat_DC * (Ψᵀ)⁻¹ = (Ψ.submatrix g id) * rbtMessageMatrix S T
    rw [hCDC, Matrix.mul_assoc ((Ψ.submatrix g id) * rbtMessageMatrix S T),
      Matrix.mul_nonsing_inv _ hΨT_det, Matrix.mul_one]
  have hDR : D_hat_DC.submatrix id Sum.inr = Φ_DC * T := by
    ext r j
    simp [hDDC, Ψ, Φ_DC, rbtEncodingMatrix, Matrix.mul_apply]
  have hDL : D_hat_DC.submatrix id Sum.inl = Φ_DC * S - Δ_DC * Tᵀ := by
    ext r j
    simp [hDDC, Ψ, Φ_DC, Δ_DC, rbtEncodingMatrix, Matrix.mul_apply, sub_eq_add_neg]
  have hT : T_rec = T := by
    change Φ_DC⁻¹ * D_hat_DC.submatrix id Sum.inr = T
    rw [hDR, Matrix.nonsing_inv_mul_cancel_left (A := Φ_DC) T hΦ_det]
  refine ⟨hT, ?_⟩
  change Φ_DC⁻¹ * (D_hat_DC.submatrix id Sum.inl + Δ_DC * T_recᵀ) = S
  rw [hT, hDL, sub_add_cancel, Matrix.nonsing_inv_mul_cancel_left (A := Φ_DC) S hΦ_det]

/-! ### Example 1: `(n = 5, k = 3)` RBT Code over `GF(4)` -/

section Example1

/-- Primitive element `ω` of `GF(4) = GaloisField 2 2` satisfying `ω^2 + ω + 1 = 0`. -/
noncomputable abbrev gf4Omega : GaloisField 2 2 := TauCeti.Hexacode.omega

theorem gf4Omega_sq_add_omega_add_one : gf4Omega ^ 2 + gf4Omega + 1 = 0 :=
  TauCeti.Hexacode.omega_sq_add_omega_add_one

theorem gf4Omega_pow_three : gf4Omega ^ 3 = 1 :=
  TauCeti.pow_three_eq_one_of_sq_add_self_add_one_eq_zero gf4Omega_sq_add_omega_add_one

theorem gf4Omega_pow_four : gf4Omega ^ 4 = gf4Omega := by
  calc
    gf4Omega ^ 4 = gf4Omega ^ 3 * gf4Omega := by ring
    _ = 1 * gf4Omega := by rw [gf4Omega_pow_three]
    _ = gf4Omega := one_mul _

/-- `5 × 3` extended Vandermonde matrix `Φ̂` over `GF(4)` from Example 1 (`n = 5, k = 3`). -/
noncomputable def example1LeftEncoding : Matrix (Fin 3 ⊕ Fin 2) (Fin 3) (GaloisField 2 2) :=
  extVandermondeLeftEncoding (F := GaloisField 2 2) (n := 5) (k := 3) (Sum.inr 1) fun ⟨i, hi⟩ ↦
    match i with
    | Sum.inl (0 : Fin 3) => 0
    | Sum.inl (1 : Fin 3) => 1
    | Sum.inl (2 : Fin 3) => gf4Omega
    | Sum.inr (0 : Fin 2) => gf4Omega ^ 2
    | Sum.inr (1 : Fin 2) => absurd rfl hi

/-- `example1LeftEncoding` satisfies the RBT encoding conditions over `GF(4)`. -/
theorem isRBTEncodingMatrix_example1 :
    IsRBTEncodingMatrix (n := 5) (k := 3) example1LeftEncoding := by
  refine isRBTEncodingMatrix_extVandermonde (F := GaloisField 2 2) (n := 5) (k := 3)
    (by decide) (Sum.inr 1) ?_
  intro a b hab
  have hω0 : gf4Omega ≠ 0 := by
    intro h0
    have h1 : (1 : GaloisField 2 2) = 0 := by
      have h := gf4Omega_sq_add_omega_add_one
      rw [h0] at h
      simp at h
    exact one_ne_zero h1
  have hω1 : gf4Omega ≠ 1 := by
    intro h1
    have h := gf4Omega_sq_add_omega_add_one
    rw [h1] at h
    have h3 : (1 : GaloisField 2 2) + 1 + 1 = 0 := by simpa using h
    have h2 : (1 : GaloisField 2 2) + 1 = 0 := CharTwo.add_self_eq_zero 1
    rw [h2, zero_add] at h3
    exact one_ne_zero h3
  have hωsq0 : gf4Omega ^ 2 ≠ 0 := pow_ne_zero 2 hω0
  have hωsq1 : gf4Omega ^ 2 ≠ 1 := by
    intro h1
    have h := gf4Omega_sq_add_omega_add_one
    rw [h1] at h
    have hadd : gf4Omega = 0 := by
      have h2 : (1 : GaloisField 2 2) + 1 = 0 := CharTwo.add_self_eq_zero 1
      calc
        gf4Omega = gf4Omega + ((1 : GaloisField 2 2) + 1) := by rw [h2, add_zero]
        _ = 1 + gf4Omega + 1 := by ring
        _ = 0 := h
    exact hω0 hadd
  have hωsq_ne_ω : gf4Omega ^ 2 ≠ gf4Omega := by
    intro heq
    have h := gf4Omega_sq_add_omega_add_one
    rw [heq, CharTwo.add_self_eq_zero, zero_add] at h
    exact one_ne_zero h
  rcases a with ⟨a, ha⟩
  rcases b with ⟨b, hb⟩
  ext
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq,
      not_true_eq_false] at ha hb hab ⊢ <;>
    first
    | exact absurd hab zero_ne_one
    | exact absurd hab one_ne_zero
    | exact absurd hab (Ne.symm hω0)
    | exact absurd hab (Ne.symm hω1)
    | exact absurd hab (Ne.symm hωsq0)
    | exact absurd hab (Ne.symm hωsq1)
    | exact absurd hab (Ne.symm hωsq_ne_ω)
    | exact absurd hab hω0
    | exact absurd hab hω1
    | exact absurd hab hωsq0
    | exact absurd hab hωsq1
    | exact absurd hab hωsq_ne_ω

/-- In Example 1 (`n = 5, k = 3` over `GF(4)`), for any `3 × 3` skew-symmetric zero-diagonal
block `S` and `3 × 2` block `T`, `Č = Ĉ` with zero arithmetic and every node `h₀ : Fin 5` is
repaired directly from the other 4 nodes. -/
theorem example1_symmetrize_and_repair
    (S : Matrix (Fin 3) (Fin 3) (GaloisField 2 2)) (hS : IsSkewSymmetricZeroDiag S)
    (T : Matrix (Fin 3) (Fin 2) (GaloisField 2 2)) :
    let e5 : Fin 5 ≃ Fin 3 ⊕ Fin 2 := (finSumFinEquiv (m := 3) (n := 2)).symm
    let C_hat : Matrix (Fin 5) (Fin 5) (GaloisField 2 2) :=
      (rbtCongruence (n := 5) (k := 3) example1LeftEncoding S T).submatrix e5 e5
    let C_check := rbtSymmetrize C_hat
    C_check = C_hat ∧
    C_check.IsSymm ∧
    ∀ h₀ : Fin 5, rbtRepairFragment (rbtNodeFragment C_check) h₀ = rbtNodeFragment C_check h₀ := by
  intro e5 C_hat C_check
  have hhat : IsSkewSymmetricZeroDiag C_hat :=
    (isSkewSymmetricZeroDiag_rbtCongruence (n := 5) (k := 3) example1LeftEncoding hS T).submatrix e5
  have heq : C_check = C_hat := rbtSymmetrize_eq_self_of_charTwo C_hat
  have hsymm : C_check.IsSymm := (isSymm_rbtSymmetrize hhat).1
  exact ⟨heq, hsymm, fun h₀ ↦ rbtRepairFragment_rbtNodeFragment hsymm h₀⟩

end Example1

end

end Papers.arxiv_1309_3752
