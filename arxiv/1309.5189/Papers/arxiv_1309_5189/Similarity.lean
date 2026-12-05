module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pingzhi Yuan and Lihua You,
   "On the similarity of Tensors", arXiv:1309.5189 (v1), https://arxiv.org/abs/1309.5189v1.
   Original paper copyright (c) 2013 Pingzhi Yuan and Lihua You, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6
   of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.EvenSpectralIndep
public import PaperLib.LinearAlgebra.NonnegativeTensor.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Similarity of Order-`m` Hypermatrices and Monomial-Matrix Characterization (`m ≥ 3`)

Formalization of Sections 1 and 2 of Pingzhi Yuan and Lihua You,
*"On the similarity of Tensors"* (`arXiv:1309.5189v1`).

We connect order-`2` hypermatrices with square matrices via `Hypermatrix.ofMatrix`
(`PaperLib.Combinatorics.Hypergraph.EvenSpectralIndep`) and
`Papers.arxiv_1309_5189.toMatrix`, define Pearson's majorization matrix `M(A)` and
order-preserving left/right matrix-hypermatrix products `P A`, `A Q`, and `P A Q` compatible with
Shao's associative general tensor product, and formalize similarity, permutational similarity, and
diagonal similarity of hypermatrices. For `m ≥ 3`, we prove that every pair of matrices `(P, Q)`
fixing the order-`m` unit hypermatrix under `P I Q = I` factors through a permutation matrix
`R_σ` and an invertible diagonal matrix `D` as `Q = D R_σ` and `P = R_σ^T (D⁻¹)^(m - 1)`, deduce
that both `P` and `Q` lie in the generalized permutation-pattern class `ℙ_n`, prove invertibility
and eigenvalue invariance for `m ≥ 2`, and establish the complete decomposition of tensor
similarity for `m ≥ 3` into diagonal similarity followed by permutational similarity.

## Main declarations

All declarations introduced in this module live in `namespace Papers.arxiv_1309_5189`:

* `Hypermatrix.ofMatrix` (reused from `PaperLib.Combinatorics.Hypergraph.EvenSpectralIndep`),
  `Papers.arxiv_1309_5189.toMatrix`, `Papers.arxiv_1309_5189.majorizationMatrix`:
  bijection between `Matrix V V R` and `Hypermatrix 2 V R`, together with Pearson's majorization
  matrix `(M(A))_{i j} = A_{i j ... j}`.
* `Papers.arxiv_1309_5189.generalMulTensor_assoc`,
  `Papers.arxiv_1309_5189.leftMulMatrix`, `Papers.arxiv_1309_5189.rightMulMatrix`,
  `Papers.arxiv_1309_5189.matrixConj`:
  associativity of Shao's general product and order-preserving matrix-tensor actions `P A`, `A Q`,
  and `P A Q` with contraction, majorization, permutation, and diagonal laws.
* `Papers.arxiv_1309_5189.IsSimilar`, `Papers.arxiv_1309_5189.IsPermSimilar`,
  `Papers.arxiv_1309_5189.IsDiagSimilar`:
  Shao's tensor similarity, permutational similarity, and diagonal similarity predicates, with
  equivalence proofs and eigenvalue invariance
  `Papers.arxiv_1309_5189.IsSimilar.isEigenvalue_iff`.
* `Papers.arxiv_1309_5189.mul_majorizationMatrix_rightMulMatrix_unitTensor`,
  `Papers.arxiv_1309_5189.rightMulMatrix_unitTensor_eq_zero_of_tail_ne`,
  `Papers.arxiv_1309_5189.lemma21_unitTensor_rightMul`,
  `Papers.arxiv_1309_5189.row_subsingleton_of_rightMulMatrix_unitTensor_eq_zero`,
  `Papers.arxiv_1309_5189.card_row_ne_zero_le_one_of_rightMulMatrix_unitTensor_eq_zero`:
  majorization right-inverse identity, off-diagonal tail vanishing of `I Q`, and the at-most-one
  nonzero entry per row property for `m ≥ 3`.
* `Papers.arxiv_1309_5189.exists_perm_and_diag_of_matrixConj_unitTensor_eq`,
  `Papers.arxiv_1309_5189.matrixConj_unitTensor_eq_iff_exists_perm_and_diag`,
  `Papers.arxiv_1309_5189.isUnit_left_and_right_of_matrixConj_unitTensor_eq`:
  monomial-matrix characterization of `P I Q = I` for `m ≥ 3` and invertibility of `P` and `Q`
  for `m ≥ 2`.
* `Papers.arxiv_1309_5189.matZeroPattern`, `Papers.arxiv_1309_5189.permMatrices`,
  `Papers.arxiv_1309_5189.permPatternMatrices`, `Papers.arxiv_1309_5189.permExampleS`,
  `Papers.arxiv_1309_5189.patternExampleT`,
  `Papers.arxiv_1309_5189.mem_permPatternMatrices_of_matrixConj_unitTensor_eq`:
  matrix zero-nonzero pattern, permutation-pattern class `ℙ_n`, concrete `2 × 2` examples, and
  membership `P, Q ∈ ℙ_n` whenever `P I Q = I` (`m ≥ 3`).
* `Papers.arxiv_1309_5189.IsSimilar.exists_isDiagSimilar_and_isPermSimilar`,
  `Papers.arxiv_1309_5189.isSimilar_iff_exists_isDiagSimilar_and_isPermSimilar`:
  complete decomposition of tensor similarity for `m ≥ 3` into diagonal and permutational
  similarity.

## Source correspondence

* Section 1 (`main.tex`, `arXiv:1309.5189v1`, lines 84–125):
  - Pearson majorization matrix & Shao general product associativity (lines 87–98) ->
    `Hypermatrix.ofMatrix`, `Papers.arxiv_1309_5189.toMatrix`,
    `Papers.arxiv_1309_5189.majorizationMatrix`,
    `Papers.arxiv_1309_5189.generalMulTensor_assoc`,
    `Papers.arxiv_1309_5189.leftMulMatrix`, `Papers.arxiv_1309_5189.rightMulMatrix`,
    `Papers.arxiv_1309_5189.matrixConj`.
  - Definition 1.1 -> `Papers.arxiv_1309_5189.IsSimilar`.
  - Definition 1.2 -> `Papers.arxiv_1309_5189.IsPermSimilar`.
  - Definition 1.3 -> `Papers.arxiv_1309_5189.IsDiagSimilar`,
    `Papers.arxiv_1309_5189.isDiagSimilar_iff_exists_diagonal`.
  - Proposition 1.4 ->
    `Papers.arxiv_1309_5189.isUnit_left_and_right_of_matrixConj_unitTensor_eq`,
    `Papers.arxiv_1309_5189.isUnit_left_and_right_of_matrixConj_unitTensor_eq_complex`.
* Section 2 (`main.tex`, `arXiv:1309.5189v1`, lines 128–225):
  - Lemma 2.1 ->
    `Papers.arxiv_1309_5189.rightMulMatrix_unitTensor_eq_zero_of_tail_ne`,
    `Papers.arxiv_1309_5189.mul_majorizationMatrix_rightMulMatrix_unitTensor`,
    `Papers.arxiv_1309_5189.lemma21_unitTensor_rightMul`,
    `Papers.arxiv_1309_5189.lemma21_unitTensor_rightMul_complex`.
  - Lemma 2.2 ->
    `Papers.arxiv_1309_5189.row_subsingleton_of_rightMulMatrix_unitTensor_eq_zero`,
    `Papers.arxiv_1309_5189.card_row_ne_zero_le_one_of_rightMulMatrix_unitTensor_eq_zero`,
  `Papers.arxiv_1309_5189.ncard_row_ne_zero_le_one_of_rightMulMatrix_unitTensor_eq_zero_complex`.
  - Theorem 2.3 & Remark 2.6 ->
    `Papers.arxiv_1309_5189.exists_perm_and_diag_of_matrixConj_unitTensor_eq`,
    `Papers.arxiv_1309_5189.exists_perm_and_diag_of_matrixConj_unitTensor_eq_complex`,
    `Papers.arxiv_1309_5189.matrixConj_unitTensor_eq_iff_exists_perm_and_diag`.
  - Remark 2.4 (lines 187–189) ->
    `Papers.arxiv_1309_5189.right_mul_left_of_perm_and_diag`,
    `Papers.arxiv_1309_5189.left_mul_right_of_perm_and_diag`,
    `Papers.arxiv_1309_5189.isDiag_and_isUnit_right_mul_left_of_perm_and_diag`,
    `Papers.arxiv_1309_5189.isDiag_and_isUnit_left_mul_right_of_perm_and_diag`,
    `Papers.arxiv_1309_5189.matrixConj_unitTensor_two_eq_iff`.
  - Remark 2.5 (lines 191–209) ->
    `Papers.arxiv_1309_5189.matZeroPattern`, `Papers.arxiv_1309_5189.permMatrices`,
    `Papers.arxiv_1309_5189.permPatternMatrices`,
    `Papers.arxiv_1309_5189.permMatrices_subset_permPatternMatrices`,
    `Papers.arxiv_1309_5189.permExampleS`, `Papers.arxiv_1309_5189.patternExampleT`,
    `Papers.arxiv_1309_5189.mem_permPatternMatrices_of_matrixConj_unitTensor_eq`.
  - Theorem 2.7 ->
    `Papers.arxiv_1309_5189.IsSimilar.exists_isDiagSimilar_and_isPermSimilar`,
    `Papers.arxiv_1309_5189.isSimilar_iff_exists_isDiagSimilar_and_isPermSimilar`.

## Formalization notes

* In Definition 1.3 (`arXiv:1309.5189v1`, line 113), the displayed formula writes
  `B = D^{-(m-1)} A Q` with a clerical `Q` on the right in place of `D`; the intended formula
  `B = D^{1-m} A D` used subsequently in lines 222 and 234 is formalized in
  `Papers.arxiv_1309_5189.IsDiagSimilar`.
-/

public section

namespace Papers.arxiv_1309_5189

open Hypermatrix
open scoped Matrix

/-! ### Matrix permutation helpers, zero-nonzero patterns, and `ℙ_n` -/

/-- Entry formula for the permutation matrix associated with `σ : Equiv.Perm V`: the `(i, j)`-entry
equals `1` if `j = σ i` and `0` otherwise. -/
private theorem permMatrix_apply {V R : Type*} [DecidableEq V] [Zero R] [One R]
    (σ : Equiv.Perm V) (i j : V) :
    σ.permMatrix R i j = if j = σ i then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

/-- Multiplying a permutation matrix by its transpose on the right yields the identity matrix. -/
private theorem permMatrix_mul_transpose {V R : Type*} [Fintype V] [DecidableEq V]
    [NonAssocSemiring R] (σ : Equiv.Perm V) :
    σ.permMatrix R * (σ.permMatrix R)ᵀ = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]

/-- Multiplying the transpose of a permutation matrix by the permutation matrix yields the identity
matrix. -/
private theorem transpose_permMatrix_mul {V R : Type*} [Fintype V] [DecidableEq V]
    [NonAssocSemiring R] (σ : Equiv.Perm V) :
    (σ.permMatrix R)ᵀ * σ.permMatrix R = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

/-- The zero-nonzero pattern `Z(M)` of a matrix `M`, obtained by replacing every nonzero entry of
`M` by `1` and keeping zero entries as `0`. -/
noncomputable def matZeroPattern {V₁ V₂ R : Type*} [Zero R] [One R] (M : Matrix V₁ V₂ R) :
    Matrix V₁ V₂ R :=
  Matrix.of fun i j ↦ by classical exact if M i j = 0 then 0 else 1

theorem matZeroPattern_def {V₁ V₂ R : Type*} [Zero R] [One R] (M : Matrix V₁ V₂ R) :
    matZeroPattern M = Matrix.of fun i j ↦ by classical exact if M i j = 0 then 0 else 1 := by
  rfl

@[simp, grind =] theorem matZeroPattern_apply {V₁ V₂ R : Type*} [Zero R] [One R]
    (M : Matrix V₁ V₂ R) (i : V₁) (j : V₂) :
    matZeroPattern M i j = (by classical exact if M i j = 0 then 0 else 1) := by rfl

/-- The set `𝐏_n` of all `n × n` permutation matrices over `R`. -/
def permMatrices (n : ℕ) (R : Type*) [Zero R] [One R] : Set (Matrix (Fin n) (Fin n) R) :=
  Set.range fun σ : Equiv.Perm (Fin n) ↦ σ.permMatrix R

theorem permMatrices_def (n : ℕ) (R : Type*) [Zero R] [One R] :
    permMatrices n R = Set.range fun σ : Equiv.Perm (Fin n) ↦ σ.permMatrix R := by rfl

@[simp, grind =] theorem mem_permMatrices {n : ℕ} {R : Type*} [Zero R] [One R]
    {M : Matrix (Fin n) (Fin n) R} :
    M ∈ permMatrices n R ↔ ∃ σ : Equiv.Perm (Fin n), σ.permMatrix R = M := by rfl

/-- The set `ℙ_n` of all `n × n` matrices over `R` having the same zero pattern as some `n × n`
permutation matrix. -/
def permPatternMatrices (n : ℕ) (R : Type*) [Zero R] [One R] : Set (Matrix (Fin n) (Fin n) R) :=
  {M | ∃ P ∈ permMatrices n R, matZeroPattern M = matZeroPattern P}

theorem permPatternMatrices_def (n : ℕ) (R : Type*) [Zero R] [One R] :
    permPatternMatrices n R =
      {M | ∃ P ∈ permMatrices n R, matZeroPattern M = matZeroPattern P} := by rfl

@[simp, grind =] theorem mem_permPatternMatrices {n : ℕ} {R : Type*} [Zero R] [One R]
    {M : Matrix (Fin n) (Fin n) R} :
    M ∈ permPatternMatrices n R ↔
      ∃ P ∈ permMatrices n R, matZeroPattern M = matZeroPattern P := by rfl

/-- Every permutation matrix belongs to the permutation-pattern class: `𝐏_n ⊆ ℙ_n`. -/
theorem permMatrices_subset_permPatternMatrices (n : ℕ) (R : Type*) [Zero R] [One R] :
    permMatrices n R ⊆ permPatternMatrices n R :=
  fun P hP ↦ ⟨P, hP, rfl⟩

/-- Concrete `2 × 2` swap permutation matrix `S = [[0, 1], [1, 0]]`. -/
def permExampleS : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
theorem permExampleS_def : permExampleS = Matrix.of ![![0, 1], ![1, 0]] := by rfl

/-- Concrete `2 × 2` monomial matrix `T = [[0, 2], [-3, 0]]` sharing the zero pattern of `S`. -/
def patternExampleT : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 2], ![-3, 0]]
theorem patternExampleT_def : patternExampleT = Matrix.of ![![0, 2], ![-3, 0]] := by rfl

/-- The swap matrix `permExampleS` belongs to `permMatrices 2 ℂ`. -/
theorem permExampleS_mem_permMatrices : permExampleS ∈ permMatrices 2 ℂ := by
  refine ⟨Equiv.swap 0 1, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [permExampleS_def]

/-- `patternExampleT` and `permExampleS` have the exact same zero-nonzero pattern. -/
theorem matZeroPattern_patternExampleT_eq :
    matZeroPattern patternExampleT = matZeroPattern permExampleS := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [patternExampleT_def, permExampleS_def]

/-- `patternExampleT` belongs to `permPatternMatrices 2 ℂ`. -/
theorem patternExampleT_mem_permPatternMatrices : patternExampleT ∈ permPatternMatrices 2 ℂ :=
  ⟨permExampleS, permExampleS_mem_permMatrices, matZeroPattern_patternExampleT_eq⟩

/-- `patternExampleT` is not itself a permutation matrix (`patternExampleT ∉ permMatrices 2 ℂ`),
showing that the inclusion `𝐏_2 ⊆ ℙ_2` is strict. -/
theorem patternExampleT_notMem_permMatrices : patternExampleT ∉ permMatrices 2 ℂ := by
  rintro ⟨σ, hσ⟩
  have h01 : σ.permMatrix ℂ 0 1 = patternExampleT 0 1 := congrFun (congrFun hσ 0) 1
  rw [permMatrix_apply, patternExampleT_def] at h01
  split_ifs at h01 <;> norm_num at h01

/-! ### Section 1: Order-`2` matrix equivalence and Pearson's majorization matrix -/

section OrderTwoAndMajorization
variable {V R : Type*}

/-- View an order-`2` hypermatrix `A : Hypermatrix 2 V R` as a square matrix `Matrix V V R`. -/
def toMatrix (A : Hypermatrix 2 V R) : Matrix V V R := Matrix.of fun i j ↦ A ![i, j]
theorem toMatrix_def (A : Hypermatrix 2 V R) :
    toMatrix A = Matrix.of fun i j ↦ A ![i, j] := by rfl
@[simp, grind =] theorem toMatrix_apply (A : Hypermatrix 2 V R) (i j : V) :
    toMatrix A i j = A ![i, j] := by rfl

@[simp, grind =] theorem toMatrix_ofMatrix (M : Matrix V V R) : toMatrix (ofMatrix M) = M := by
  ext i j; simp

@[simp, grind =] theorem ofMatrix_toMatrix (A : Hypermatrix 2 V R) : ofMatrix (toMatrix A) = A := by
  funext idx; simp only [ofMatrix_apply, toMatrix_apply]
  exact congrArg A (funext fun k ↦ by fin_cases k <;> rfl)

/-- The matrix corresponding to the order-`2` unit hypermatrix is the identity matrix. -/
@[simp] theorem toMatrix_unitTensor [DecidableEq V] [Zero R] [One R] :
    toMatrix (unitTensor 2 V : Hypermatrix 2 V R) = 1 := by
  ext i j
  rw [toMatrix_apply, unitTensor_apply_of_pos (by decide), Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp [Fin.forall_fin_two]
  · simp [Fin.forall_fin_two, hij, Ne.symm hij]

/-- Viewing the identity matrix as an order-`2` hypermatrix yields `unitTensor 2 V`. -/
private theorem ofMatrix_one [DecidableEq V] [Zero R] [One R] :
    ofMatrix (1 : Matrix V V R) = unitTensor 2 V := by
  rw [← toMatrix_unitTensor, ofMatrix_toMatrix]

/-- Pearson's majorization matrix `M(A)` of an order-`m` hypermatrix `A`, with `(i, j)`-entry
`A_{i j ... j}` (assigning `i` to mode `0` and `j` to all remaining modes). -/
def majorizationMatrix {m : ℕ} (A : Hypermatrix m V R) : Matrix V V R :=
  Matrix.of fun i j ↦ A (fun k ↦ if (k : ℕ) = 0 then i else j)

theorem majorizationMatrix_def {m : ℕ} (A : Hypermatrix m V R) :
    majorizationMatrix A = Matrix.of fun i j ↦ A (fun k ↦ if (k : ℕ) = 0 then i else j) := by
  rfl

@[simp, grind =] theorem majorizationMatrix_apply {m : ℕ} (A : Hypermatrix m V R) (i j : V) :
    majorizationMatrix A i j = A (fun k ↦ if (k : ℕ) = 0 then i else j) := by rfl

/-- Head-tail form of Pearson's majorization matrix on order `r + 1`. -/
theorem majorizationMatrix_succ_apply {r : ℕ} (A : Hypermatrix (r + 1) V R) (i j : V) :
    majorizationMatrix A i j = A (Fin.cons i (fun _ ↦ j)) := by
  rw [majorizationMatrix_apply]
  exact congrArg A (funext fun k ↦ Fin.cases rfl (fun _ ↦ rfl) k)

/-- On order-`2` hypermatrices coming from a matrix `M`, Pearson's majorization matrix recovers
`M`. -/
@[simp] theorem majorizationMatrix_ofMatrix (M : Matrix V V R) :
    majorizationMatrix (ofMatrix M) = M := by
  ext i j; rw [majorizationMatrix_succ_apply, ofMatrix_apply]; rfl

/-- For order `2 ≤ m`, Pearson's majorization matrix of `unitTensor m V` is the identity matrix. -/
theorem majorizationMatrix_unitTensor [DecidableEq V] [Zero R] [One R] {m : ℕ} (hm : 2 ≤ m) :
    majorizationMatrix (unitTensor m V : Hypermatrix m V R) = 1 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  ext i j
  rw [majorizationMatrix_succ_apply (r := r + 1), unitTensor_apply_of_pos (by omega),
    Matrix.one_apply]
  have h0 : (⟨0, by omega⟩ : Fin (r + 2)) = 0 := rfl
  rw [h0, ← consIdx_def]
  simp only [forall_consIdx_eq_iff]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

end OrderTwoAndMajorization

/-! ### Section 2: Shao's product associativity and order-preserving matrix-tensor products -/

section ShaoAssocAndMatrixProducts
variable {V R : Type*} [Fintype V] [CommSemiring R]

/-- **Associativity of Shao's general tensor product**: for hypermatrices `A`, `B`, `C` of positive
orders `r + 1`, `k + 1`, and `s + 1`, `(A B) C` and `A (B C)` agree at every multi-index under the
canonical order cast `(r * k) * s + 1 = r * (k * s) + 1`. -/
theorem generalMulTensor_assoc {r k s : ℕ} (A : Hypermatrix (r + 1) V R)
    (B : Hypermatrix (k + 1) V R) (C : Hypermatrix (s + 1) V R)
    (idx : Fin (r * (k * s) + 1) → V) :
    generalMulTensor (generalMulTensor A B) C (idx ∘ Fin.cast (by ring)) =
      generalMulTensor A (generalMulTensor B C) idx := by
  have hcast : (r * k) * s + 1 = r * (k * s) + 1 := by ring
  let γ : Fin r → Fin k → Fin s → V :=
    fun a b c ↦ idx (finProdFinEquiv (a, finProdFinEquiv (b, c))).succ
  have hidx (a : Fin r) (b : Fin k) (c : Fin s) :
      (idx ∘ Fin.cast hcast) (finProdFinEquiv (finProdFinEquiv (a, b), c)).succ = γ a b c := by
    refine congrArg idx (Fin.ext ?_)
    simp only [Fin.val_cast, Fin.val_succ]
    change ((c : ℕ) + s * ((b : ℕ) + k * (a : ℕ))) + 1 =
      (((c : ℕ) + s * (b : ℕ)) + (k * s) * (a : ℕ)) + 1
    ring
  have hrhs : generalMulTensor A (generalMulTensor B C) idx =
      ∑ u : Fin r → V, ∑ w : Fin r → Fin k → V,
        A (Fin.cons (idx 0) u) * (∏ a : Fin r, B (Fin.cons (u a) (w a))) *
          ∏ a : Fin r, ∏ b : Fin k, C (Fin.cons (w a b) (γ a b)) := by
    rw [generalMulTensor_apply, generalMul_def]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hBC (a : Fin r) :
        generalMulTensor B C (Fin.cons (u a) (fun l ↦ idx (finProdFinEquiv (a, l)).succ)) =
          ∑ v : Fin k → V, B (Fin.cons (u a) v) * ∏ b : Fin k, C (Fin.cons (v b) (γ a b)) := by
      rw [generalMulTensor_cons, generalMul_def]
    simp_rw [hBC, Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.prod_mul_distrib, mul_assoc]
  rw [hrhs, generalMulTensor_apply, generalMul_def]
  have h0 : (idx ∘ Fin.cast hcast) 0 = idx 0 := rfl
  rw [h0]
  let e : (Fin r → Fin k → V) ≃ (Fin (r * k) → V) :=
    (Equiv.curry (Fin r) (Fin k) V).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl V))
  rw [← Equiv.sum_comp e]
  have hlhs_step :
      (∑ w : Fin r → Fin k → V,
        generalMulTensor A B (Fin.cons (idx 0) (e w)) *
          ∏ p : Fin (r * k), C (Fin.cons (e w p)
            (fun c ↦ (idx ∘ Fin.cast hcast) (finProdFinEquiv (p, c)).succ))) =
      ∑ w : Fin r → Fin k → V, ∑ u : Fin r → V,
        A (Fin.cons (idx 0) u) * (∏ a : Fin r, B (Fin.cons (u a) (w a))) *
          ∏ a : Fin r, ∏ b : Fin k, C (Fin.cons (w a b) (γ a b)) := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have he (a : Fin r) (b : Fin k) : e w (finProdFinEquiv (a, b)) = w a b := by simp [e]
    have hprod :
        (∏ p : Fin (r * k), C (Fin.cons (e w p)
          (fun c ↦ (idx ∘ Fin.cast hcast) (finProdFinEquiv (p, c)).succ))) =
        ∏ a : Fin r, ∏ b : Fin k, C (Fin.cons (w a b) (γ a b)) := by
      rw [← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun a _ ↦ Finset.prod_congr rfl fun b _ ↦ ?_
      simp only [he, hidx]
    rw [generalMulTensor_cons, generalMul_def, hprod, Finset.sum_mul]
    exact Finset.sum_congr rfl fun u _ ↦ by simp only [he]
  change (∑ w : Fin r → Fin k → V,
      generalMulTensor A B (Fin.cons (idx 0) (e w)) *
        ∏ p : Fin (r * k), C (Fin.cons (e w p)
          (fun c ↦ (idx ∘ Fin.cast hcast) (finProdFinEquiv (p, c)).succ))) = _
  rw [hlhs_step, Finset.sum_comm]

/-- Order-preserving left multiplication `P A` of an order-`m` hypermatrix `A` by a matrix `P`
(`0` when `m = 0`). -/
def leftMulMatrix : {m : ℕ} → Matrix V V R → Hypermatrix m V R → Hypermatrix m V R
  | 0, _, _ => 0
  | _ + 1, P, A => fun idx ↦ ∑ j : V, P (idx 0) j * A (Fin.cons j (Fin.tail idx))

theorem leftMulMatrix_def {m : ℕ} (P : Matrix V V R) (A : Hypermatrix m V R) :
    leftMulMatrix P A = match m, A with
      | 0, _ => 0
      | _ + 1, A => fun idx ↦ ∑ j : V, P (idx 0) j * A (Fin.cons j (Fin.tail idx)) := by
  cases m <;> rfl

@[simp, grind =] theorem leftMulMatrix_zero (P : Matrix V V R) (A : Hypermatrix 0 V R) :
    leftMulMatrix P A = 0 := by rfl

@[simp, grind =] theorem leftMulMatrix_succ_apply {r : ℕ} (P : Matrix V V R)
    (A : Hypermatrix (r + 1) V R) (idx : Fin (r + 1) → V) :
    leftMulMatrix P A idx = ∑ j : V, P (idx 0) j * A (Fin.cons j (Fin.tail idx)) := by rfl

/-- Order-preserving right multiplication `A Q` of an order-`m` hypermatrix `A` by a matrix `Q`
(`0` when `m = 0`). -/
def rightMulMatrix : {m : ℕ} → Hypermatrix m V R → Matrix V V R → Hypermatrix m V R
  | 0, _, _ => 0
  | _ + 1, A, Q => fun idx ↦ ∑ m' : Fin _ → V, A (Fin.cons (idx 0) m') * ∏ k, Q (m' k) (idx k.succ)

theorem rightMulMatrix_def {m : ℕ} (A : Hypermatrix m V R) (Q : Matrix V V R) :
    rightMulMatrix A Q = match m, A with
      | 0, _ => 0
      | _ + 1, A =>
        fun idx ↦ ∑ m' : Fin _ → V, A (Fin.cons (idx 0) m') * ∏ k, Q (m' k) (idx k.succ) := by
  cases m <;> rfl

@[simp, grind =] theorem rightMulMatrix_zero (A : Hypermatrix 0 V R) (Q : Matrix V V R) :
    rightMulMatrix A Q = 0 := by rfl

@[simp, grind =] theorem rightMulMatrix_succ_apply {r : ℕ} (A : Hypermatrix (r + 1) V R)
    (Q : Matrix V V R) (idx : Fin (r + 1) → V) :
    rightMulMatrix A Q idx =
      ∑ m' : Fin r → V, A (Fin.cons (idx 0) m') * ∏ k : Fin r, Q (m' k) (idx k.succ) := by rfl

/-- Simultaneous left-and-right matrix action `P A Q := P (A Q)` on an order-`m` hypermatrix `A`. -/
def matrixConj {m : ℕ} (P : Matrix V V R) (A : Hypermatrix m V R) (Q : Matrix V V R) :
    Hypermatrix m V R :=
  leftMulMatrix P (rightMulMatrix A Q)

theorem matrixConj_def {m : ℕ} (P : Matrix V V R) (A : Hypermatrix m V R) (Q : Matrix V V R) :
    matrixConj P A Q = leftMulMatrix P (rightMulMatrix A Q) := by rfl

@[simp, grind =] theorem matrixConj_zero (P : Matrix V V R) (A : Hypermatrix 0 V R)
    (Q : Matrix V V R) : matrixConj P A Q = 0 := by rfl

@[simp, grind =] theorem matrixConj_succ_apply {r : ℕ} (P : Matrix V V R)
    (A : Hypermatrix (r + 1) V R) (Q : Matrix V V R) (idx : Fin (r + 1) → V) :
    matrixConj P A Q idx =
      ∑ j : V, P (idx 0) j *
        ∑ m' : Fin r → V, A (Fin.cons j m') * ∏ k : Fin r, Q (m' k) (idx k.succ) := by rfl

/-- Left multiplication `leftMulMatrix P A` agrees entrywise with Shao's general product
`generalMulTensor (ofMatrix P) A` on order `r + 1`. -/
theorem leftMulMatrix_eq_generalMulTensor {r : ℕ} (P : Matrix V V R)
    (A : Hypermatrix (r + 1) V R) (idx : Fin (r + 1) → V) :
    leftMulMatrix P A idx =
      generalMulTensor (ofMatrix P) A (idx ∘ Fin.cast (by simp)) := by
  simp only [leftMulMatrix_succ_apply, generalMulTensor_apply, generalMul_def]
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) V).symm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Equiv.funUnique_symm_apply, ofMatrix_apply, Fin.cons_zero, Fin.cons_one,
    Fin.prod_univ_one]
  refine congrArg (P _ j * ·) (congrArg A (funext fun k ↦ Fin.cases rfl (fun l ↦ ?_) k))
  simp only [Fin.cons_succ, Fin.tail, Function.comp_apply]
  exact congrArg idx (Fin.ext (by dsimp [finProdFinEquiv]))

/-- Right multiplication `rightMulMatrix A Q` agrees entrywise with Shao's general product
`generalMulTensor A (ofMatrix Q)` on order `r + 1`. -/
theorem rightMulMatrix_eq_generalMulTensor {r : ℕ} (A : Hypermatrix (r + 1) V R)
    (Q : Matrix V V R) (idx : Fin (r + 1) → V) :
    rightMulMatrix A Q idx =
      generalMulTensor A (ofMatrix Q) (idx ∘ Fin.cast (by simp)) := by
  simp only [rightMulMatrix_succ_apply, generalMulTensor_apply, generalMul_def]
  refine Finset.sum_congr rfl fun m' _ ↦ congrArg (A _ * ·) (Finset.prod_congr rfl fun k _ ↦ ?_)
  simp only [ofMatrix_apply, Fin.cons_zero, Fin.cons_one, Function.comp_apply]
  exact congrArg (Q (m' k)) (congrArg idx (Fin.ext (by dsimp [finProdFinEquiv]; simp)))

/-- Left and right matrix actions commute: `P (A Q) = (P A) Q`. -/
theorem leftMulMatrix_rightMulMatrix_comm {m : ℕ} (P : Matrix V V R) (A : Hypermatrix m V R)
    (Q : Matrix V V R) :
    leftMulMatrix P (rightMulMatrix A Q) = rightMulMatrix (leftMulMatrix P A) Q := by
  cases m with
  | zero => rfl
  | succ r =>
    funext idx
    simp only [leftMulMatrix_succ_apply, rightMulMatrix_succ_apply, Fin.cons_zero, Fin.tail_cons,
      Fin.cons_succ, Fin.tail, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Associativity of left matrix multiplication on hypermatrices: `(P₁ * P₂) A = P₁ (P₂ A)`. -/
theorem leftMulMatrix_mul {m : ℕ} (P₁ P₂ : Matrix V V R) (A : Hypermatrix m V R) :
    leftMulMatrix (P₁ * P₂) A = leftMulMatrix P₁ (leftMulMatrix P₂ A) := by
  cases m with
  | zero => rfl
  | succ r =>
    funext idx
    simp only [leftMulMatrix_succ_apply, Matrix.mul_apply, Fin.cons_zero, Fin.tail_cons,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

/-- Associativity of right matrix multiplication on hypermatrices: `A (Q₁ * Q₂) = (A Q₁) Q₂`. -/
theorem rightMulMatrix_mul {m : ℕ} (A : Hypermatrix m V R) (Q₁ Q₂ : Matrix V V R) :
    rightMulMatrix A (Q₁ * Q₂) = rightMulMatrix (rightMulMatrix A Q₁) Q₂ := by
  cases m with
  | zero => rfl
  | succ r =>
    funext idx
    simp only [rightMulMatrix_succ_apply, Matrix.mul_apply, Fin.cons_zero, Fin.cons_succ]
    symm; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.prod_mul_distrib]; congr 1
    simpa using (Fintype.prod_sum fun (k : Fin r) (u : V) ↦ Q₁ (m' k) u * Q₂ u (idx k.succ)).symm

/-- For `1 ≤ m`, left-multiplying an order-`m` hypermatrix by `1` is the identity. -/
theorem leftMulMatrix_one [DecidableEq V] {m : ℕ} (hm : 1 ≤ m) (A : Hypermatrix m V R) :
    leftMulMatrix 1 A = A := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm; funext idx
  rw [leftMulMatrix_succ_apply, Finset.sum_eq_single (idx 0)]
  · simp [Fin.cons_self_tail]
  · intro j _ hj; simp [Ne.symm hj]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- For `1 ≤ m`, right-multiplying an order-`m` hypermatrix by `1` is the identity. -/
theorem rightMulMatrix_one [DecidableEq V] {m : ℕ} (hm : 1 ≤ m) (A : Hypermatrix m V R) :
    rightMulMatrix A 1 = A := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm; funext idx
  rw [rightMulMatrix_succ_apply, Finset.sum_eq_single (Fin.tail idx)]
  · have hprod : (∏ k : Fin r, (1 : Matrix V V R) (Fin.tail idx k) (idx k.succ)) = 1 :=
      Finset.prod_eq_one fun k _ ↦ Matrix.one_apply_eq (idx k.succ)
    rw [hprod, mul_one, Fin.cons_self_tail]
  · intro m' _ hm'
    have hex : ∃ k : Fin r, m' k ≠ idx k.succ := by
      by_contra hall; push Not at hall; exact hm' (funext hall)
    obtain ⟨k₀, hk₀⟩ := hex
    have hzero : (1 : Matrix V V R) (m' k₀) (idx k₀.succ) = 0 := Matrix.one_apply_ne hk₀
    rw [Finset.prod_eq_zero (Finset.mem_univ k₀) hzero, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Composition law for `matrixConj`: `(P₁ * P₂) A (Q₂ * Q₁) = P₁ (P₂ A Q₂) Q₁`. -/
theorem matrixConj_mul {m : ℕ} (P₁ P₂ : Matrix V V R) (A : Hypermatrix m V R)
    (Q₁ Q₂ : Matrix V V R) :
    matrixConj (P₁ * P₂) A (Q₂ * Q₁) = matrixConj P₁ (matrixConj P₂ A Q₂) Q₁ := by
  rw [matrixConj_def, matrixConj_def, matrixConj_def, ← leftMulMatrix_rightMulMatrix_comm,
    ← leftMulMatrix_mul, ← rightMulMatrix_mul]

/-- For `1 ≤ m`, `matrixConj 1 A 1 = A`. -/
theorem matrixConj_one [DecidableEq V] {m : ℕ} (hm : 1 ≤ m) (A : Hypermatrix m V R) :
    matrixConj 1 A 1 = A := by
  rw [matrixConj_def, rightMulMatrix_one hm, leftMulMatrix_one hm]

/-- On order-`2` hypermatrices, `leftMulMatrix P (ofMatrix M)` corresponds to `P * M`. -/
@[simp] theorem toMatrix_leftMulMatrix_ofMatrix (P M : Matrix V V R) :
    toMatrix (leftMulMatrix P (ofMatrix M)) = P * M := by
  ext i j; simp [Matrix.mul_apply]

/-- On order-`2` hypermatrices, `rightMulMatrix (ofMatrix M) Q` corresponds to `M * Q`. -/
@[simp] theorem toMatrix_rightMulMatrix_ofMatrix (M Q : Matrix V V R) :
    toMatrix (rightMulMatrix (ofMatrix M) Q) = M * Q := by
  ext i j
  rw [toMatrix_apply, rightMulMatrix_succ_apply, Matrix.mul_apply,
    ← Equiv.sum_comp (Equiv.funUnique (Fin 1) V).symm]
  simp

/-- On order-`2` hypermatrices, `matrixConj P (ofMatrix M) Q` corresponds to `P * M * Q`. -/
@[simp] theorem toMatrix_matrixConj_ofMatrix (P M Q : Matrix V V R) :
    toMatrix (matrixConj P (ofMatrix M) Q) = P * M * Q := by
  rw [matrixConj_def, ← ofMatrix_toMatrix (rightMulMatrix (ofMatrix M) Q),
    toMatrix_rightMulMatrix_ofMatrix, toMatrix_leftMulMatrix_ofMatrix, Matrix.mul_assoc]

/-- Contracting `leftMulMatrix P A` (`1 ≤ m`) with `x` equals `P *ᵥ contract A x`. -/
theorem contract_leftMulMatrix {m : ℕ} (hm : 1 ≤ m) (P : Matrix V V R) (A : Hypermatrix m V R)
    (x : V → R) :
    contract (leftMulMatrix P A) x = P *ᵥ contract A x := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm; funext i
  have hmv : (P *ᵥ contract A x) i = ∑ j : V, P i j * contract A x j := rfl
  rw [hmv, contract_apply_succ]
  simp_rw [leftMulMatrix_succ_apply, Fin.cons_zero, Fin.tail_cons, contract_apply_succ,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

/-- Contracting `rightMulMatrix A Q` (`1 ≤ m`) with `x` equals `contract A (Q *ᵥ x)`. -/
theorem contract_rightMulMatrix {m : ℕ} (hm : 1 ≤ m) (A : Hypermatrix m V R) (Q : Matrix V V R)
    (x : V → R) :
    contract (rightMulMatrix A Q) x = contract A (Q *ᵥ x) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm; funext i
  simp only [contract_apply_succ, rightMulMatrix_succ_apply, Fin.cons_zero, Fin.cons_succ,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m' _ ↦ ?_
  have hmv (v : V) : (Q *ᵥ x) v = ∑ j : V, Q v j * x j := rfl
  simp_rw [mul_assoc, ← Finset.mul_sum, hmv, ← Finset.prod_mul_distrib]; congr 1
  simpa using (Fintype.prod_sum fun (k : Fin r) (j : V) ↦ Q (m' k) j * x j).symm

/-- Contracting `matrixConj P A Q` (`1 ≤ m`) with `x` equals `P *ᵥ contract A (Q *ᵥ x)`. -/
theorem contract_matrixConj {m : ℕ} (hm : 1 ≤ m) (P : Matrix V V R) (A : Hypermatrix m V R)
    (Q : Matrix V V R) (x : V → R) :
    contract (matrixConj P A Q) x = P *ᵥ contract A (Q *ᵥ x) := by
  rw [matrixConj_def, contract_leftMulMatrix hm, contract_rightMulMatrix hm]

/-- Entry formula for `(I Q)_{i_1 ... i_m}`: right-multiplying `unitTensor (r + 1) V` by `Q` gives
`∏ k : Fin r, Q (idx 0) (idx k.succ)`. -/
theorem rightMulMatrix_unitTensor_succ_apply [DecidableEq V] {r : ℕ} (Q : Matrix V V R)
    (idx : Fin (r + 1) → V) :
    rightMulMatrix (unitTensor (r + 1) V) Q idx = ∏ k : Fin r, Q (idx 0) (idx k.succ) := by
  rw [rightMulMatrix_succ_apply, Finset.sum_eq_single (fun _ ↦ idx 0)]
  · have hconst : (Fin.cons (idx 0) (fun _ : Fin r ↦ idx 0) : Fin (r + 1) → V) = fun _ ↦ idx 0 :=
      funext fun k ↦ Fin.cases rfl (fun _ ↦ rfl) k
    rw [hconst, unitTensor_def, diagonalTensor_const (Nat.succ_pos r), one_mul]
  · intro m' _ hne
    have hnot : ¬ ∀ k : Fin (r + 1), consIdx (idx 0) m' k = consIdx (idx 0) m' 0 := by
      rw [forall_consIdx_eq_iff]; exact fun hall ↦ hne (funext hall)
    rw [← consIdx_def, unitTensor_apply_of_pos (Nat.succ_pos r)]
    split_ifs with hall; exacts [absurd hall hnot, zero_mul _]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- For `1 ≤ m`, the `(i, j)`-entry of `majorizationMatrix (rightMulMatrix (unitTensor m V) Q)` is
`(Q i j) ^ (m - 1)`. -/
theorem majorizationMatrix_rightMulMatrix_unitTensor [DecidableEq V] {m : ℕ} (hm : 1 ≤ m)
    (Q : Matrix V V R) (i j : V) :
    majorizationMatrix (rightMulMatrix (unitTensor m V) Q) i j = (Q i j) ^ (m - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Nat.add_sub_cancel, majorizationMatrix_succ_apply, rightMulMatrix_unitTensor_succ_apply]; simp

/-- For `1 ≤ m`, Pearson's majorization matrix is equivariant under left matrix multiplication:
`M(P A) = P * M(A)`. -/
theorem majorizationMatrix_leftMulMatrix {m : ℕ} (hm : 1 ≤ m) (P : Matrix V V R)
    (A : Hypermatrix m V R) :
    majorizationMatrix (leftMulMatrix P A) = P * majorizationMatrix A := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm; ext i j
  rw [majorizationMatrix_succ_apply, leftMulMatrix_succ_apply, Matrix.mul_apply,
    Fin.cons_zero, Fin.tail_cons]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [majorizationMatrix_succ_apply]

/-- Action of a permutation matrix and its transpose on an order-`m` hypermatrix (`1 ≤ m`):
`(P_σ A P_σ^T)_{i_1 ... i_m} = A_{σ(i_1) ... σ(i_m)}`. -/
theorem matrixConj_permMatrix_apply [DecidableEq V] {m : ℕ} (hm : 1 ≤ m) (σ : Equiv.Perm V)
    (A : Hypermatrix m V R) (idx : Fin m → V) :
    matrixConj (σ.permMatrix R) A (σ.permMatrix R)ᵀ idx = A (σ ∘ idx) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [matrixConj_succ_apply, Finset.sum_eq_single (σ (idx 0))]
  · simp only [permMatrix_apply, ↓reduceIte, one_mul]
    rw [Finset.sum_eq_single (fun k ↦ σ (idx k.succ))]
    · have hprod : (∏ k : Fin r, ((σ.permMatrix R)ᵀ) (σ (idx k.succ)) (idx k.succ)) = 1 :=
        Finset.prod_eq_one fun k _ ↦ by simp [Matrix.transpose_apply]
      rw [hprod, mul_one]; exact congrArg A (funext fun k ↦ Fin.cases rfl (fun _ ↦ rfl) k)
    · intro m' _ hm'
      have hex : ∃ k : Fin r, m' k ≠ σ (idx k.succ) := by
        by_contra hall; push Not at hall; exact hm' (funext hall)
      obtain ⟨k₀, hk₀⟩ := hex
      have hzero : ((σ.permMatrix R)ᵀ) (m' k₀) (idx k₀.succ) = 0 := by
        rw [Matrix.transpose_apply, permMatrix_apply]
        split_ifs with h; exacts [absurd h hk₀, rfl]
      rw [Finset.prod_eq_zero (Finset.mem_univ k₀) hzero, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · intro j _ hj
    rw [permMatrix_apply]; split_ifs with h; exacts [absurd h hj, zero_mul _]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Any permutation matrix `σ.permMatrix R` fixes `unitTensor m V` under `matrixConj` with its
transpose. -/
theorem matrixConj_permMatrix_unitTensor [DecidableEq V] {m : ℕ} (σ : Equiv.Perm V) :
    matrixConj (σ.permMatrix R) (unitTensor m V) (σ.permMatrix R)ᵀ = unitTensor m V := by
  cases m with
  | zero => funext idx; simp [unitTensor_apply]
  | succ r =>
    funext idx; rw [matrixConj_permMatrix_apply (Nat.succ_pos r)]
    simp only [unitTensor_apply_of_pos (Nat.succ_pos r), Function.comp_apply, σ.injective.eq_iff]

/-- Entrywise scaling formula for `matrixConj (Matrix.diagonal d₁) A (Matrix.diagonal d₂)` on order
`r + 1`. -/
theorem matrixConj_diagonal_succ_apply [DecidableEq V] {r : ℕ} (d₁ d₂ : V → R)
    (A : Hypermatrix (r + 1) V R) (idx : Fin (r + 1) → V) :
    matrixConj (Matrix.diagonal d₁) A (Matrix.diagonal d₂) idx =
      A idx * d₁ (idx 0) * ∏ k : Fin r, d₂ (idx k.succ) := by
  rw [matrixConj_succ_apply, Finset.sum_eq_single (idx 0)]
  · rw [Matrix.diagonal_apply_eq, Finset.sum_eq_single (Fin.tail idx)]
    · have hprod : (∏ k : Fin r, Matrix.diagonal d₂ (Fin.tail idx k) (idx k.succ)) =
          ∏ k : Fin r, d₂ (idx k.succ) :=
        Finset.prod_congr rfl fun k _ ↦ Matrix.diagonal_apply_eq d₂ (idx k.succ)
      rw [hprod, Fin.cons_self_tail]; ring
    · intro m' _ hm'
      have hex : ∃ k : Fin r, m' k ≠ idx k.succ := by
        by_contra hall; push Not at hall; exact hm' (funext hall)
      obtain ⟨k₀, hk₀⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ k₀) (Matrix.diagonal_apply_ne d₂ hk₀), mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · intro j _ hj; rw [Matrix.diagonal_apply_ne d₁ (Ne.symm hj), zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

end ShaoAssocAndMatrixProducts

section DiagonalRingLaws
variable {V R : Type*} [Fintype V] [CommRing R]

private lemma commute_of_isDiag {D₁ D₂ : Matrix V V R} (h₁ : D₁.IsDiag) (h₂ : D₂.IsDiag) :
    Commute D₁ D₂ := by
  classical
  change D₁ * D₂ = D₂ * D₁
  rw [← h₁.diagonal_diag, ← h₂.diagonal_diag, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1; funext i; exact mul_comm _ _

variable [DecidableEq V]

private lemma inv_diagonal_eq_of_forall_isUnit {d : V → R} (hd : ∀ i, IsUnit (d i)) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ Ring.inverse (d i)) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := V) (α := R) with i
  exact Ring.mul_inverse_cancel (d i) (hd i)

private lemma isDiag_inv_of_isDiag_of_isUnit {D : Matrix V V R} (hDiag : D.IsDiag)
    (hUnit : IsUnit D) : (D⁻¹).IsDiag := by
  rw [← hDiag.diagonal_diag] at hUnit ⊢
  have hd : ∀ i, IsUnit (Matrix.diag D i) := Pi.isUnit_iff.mp (Matrix.isUnit_diagonal.mp hUnit)
  rw [inv_diagonal_eq_of_forall_isUnit hd]; exact Matrix.isDiag_diagonal _

private lemma isDiag_pow_of_isDiag {D : Matrix V V R} (hDiag : D.IsDiag) (k : ℕ) :
    (D ^ k).IsDiag := by
  rw [← hDiag.diagonal_diag, Matrix.diagonal_pow]; exact Matrix.isDiag_diagonal _

private lemma mul_inv_of_isUnit {A : Matrix V V R} (hA : IsUnit A) : A * A⁻¹ = 1 :=
  A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp hA)

private lemma inv_mul_of_isUnit {A : Matrix V V R} (hA : IsUnit A) : A⁻¹ * A = 1 :=
  A.nonsing_inv_mul (A.isUnit_iff_isUnit_det.mp hA)

private lemma isUnit_inv_of_isUnit {A : Matrix V V R} (hA : IsUnit A) : IsUnit (A⁻¹) :=
  IsUnit.of_mul_eq_one A (inv_mul_of_isUnit hA)

private lemma inv_inv_of_isUnit {A : Matrix V V R} (hA : IsUnit A) : (A⁻¹)⁻¹ = A :=
  Matrix.inv_eq_right_inv (inv_mul_of_isUnit hA)

private lemma mul_nonsing_inv_rev {A B : Matrix V V R} (hA : IsUnit A) (hB : IsUnit B) :
    (A * B)⁻¹ = B⁻¹ * A⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc B B⁻¹, mul_inv_of_isUnit hB, Matrix.one_mul,
    mul_inv_of_isUnit hA]

/-- Entrywise scaling formula for diagonal similarity `(D⁻¹)^r A D` when `D = Matrix.diagonal d`
has unit diagonal entries. -/
theorem matrixConj_diagonal_apply {r : ℕ} {d : V → R} (hd : ∀ i, IsUnit (d i))
    (A : Hypermatrix (r + 1) V R) (idx : Fin (r + 1) → V) :
    matrixConj (((Matrix.diagonal d)⁻¹) ^ r) A (Matrix.diagonal d) idx =
      A idx * (Ring.inverse (d (idx 0))) ^ r * ∏ k : Fin r, d (idx k.succ) := by
  rw [inv_diagonal_eq_of_forall_isUnit hd, Matrix.diagonal_pow, matrixConj_diagonal_succ_apply]
  rfl

/-- Any invertible diagonal matrix `D` fixes `unitTensor m V` under
`matrixConj ((D⁻¹) ^ (m - 1)) · D`. -/
theorem matrixConj_diagonal_unitTensor {m : ℕ} {D : Matrix V V R} (hDiag : D.IsDiag)
    (hUnit : IsUnit D) :
    matrixConj ((D⁻¹) ^ (m - 1)) (unitTensor m V) D = unitTensor m V := by
  cases m with
  | zero => funext idx; simp [unitTensor_apply]
  | succ r =>
    have hD : Matrix.diagonal (Matrix.diag D) = D := hDiag.diagonal_diag
    rw [← hD] at hUnit ⊢
    have hd : ∀ i, IsUnit (Matrix.diag D i) := Pi.isUnit_iff.mp (Matrix.isUnit_diagonal.mp hUnit)
    funext idx
    rw [Nat.add_sub_cancel, matrixConj_diagonal_apply hd, unitTensor_apply_of_pos (Nat.succ_pos r)]
    have h0 : (⟨0, Nat.succ_pos r⟩ : Fin (r + 1)) = 0 := rfl
    rw [h0]
    split_ifs with hall
    · rw [one_mul]
      have hprod : (∏ k : Fin r, Matrix.diag D (idx k.succ)) = Matrix.diag D (idx 0) ^ r := by
        simp_rw [hall]; simp
      rw [hprod, ← mul_pow, Ring.inverse_mul_cancel _ (hd (idx 0)), one_pow]
    · simp

end DiagonalRingLaws

/-! ### Section 3: Similarity, permutational similarity, and diagonal similarity -/

section SimilarityDefs
variable {m : ℕ} {V R : Type*}

/-- Two order-`m` hypermatrices `A` and `B` are **similar** if there exist matrices `P` and `Q`
fixing `unitTensor m V` under `P I Q = I` such that `B = P A Q`. -/
def IsSimilar [Fintype V] [DecidableEq V] [CommSemiring R] (A B : Hypermatrix m V R) : Prop :=
  ∃ P Q : Matrix V V R, matrixConj P (unitTensor m V) Q = unitTensor m V ∧ B = matrixConj P A Q

theorem isSimilar_def [Fintype V] [DecidableEq V] [CommSemiring R] (A B : Hypermatrix m V R) :
    IsSimilar A B =
      ∃ P Q : Matrix V V R,
        matrixConj P (unitTensor m V) Q = unitTensor m V ∧ B = matrixConj P A Q := by rfl

@[simp, grind =] theorem isSimilar_iff [Fintype V] [DecidableEq V] [CommSemiring R]
    (A B : Hypermatrix m V R) :
    IsSimilar A B ↔
      ∃ P Q : Matrix V V R,
        matrixConj P (unitTensor m V) Q = unitTensor m V ∧ B = matrixConj P A Q := by rfl

/-- Two order-`m` hypermatrices `A` and `B` are **permutationally similar** if `B = P_σ A P_σ^T`
for some permutation `σ : Equiv.Perm V`. -/
def IsPermSimilar [Fintype V] [DecidableEq V] [CommSemiring R] (A B : Hypermatrix m V R) : Prop :=
  ∃ σ : Equiv.Perm V, B = matrixConj (σ.permMatrix R) A (σ.permMatrix R)ᵀ

theorem isPermSimilar_def [Fintype V] [DecidableEq V] [CommSemiring R] (A B : Hypermatrix m V R) :
    IsPermSimilar A B = ∃ σ : Equiv.Perm V, B = matrixConj (σ.permMatrix R) A (σ.permMatrix R)ᵀ :=
  by rfl

@[simp, grind =] theorem isPermSimilar_iff [Fintype V] [DecidableEq V] [CommSemiring R]
    (A B : Hypermatrix m V R) :
    IsPermSimilar A B ↔ ∃ σ : Equiv.Perm V, B = matrixConj (σ.permMatrix R) A (σ.permMatrix R)ᵀ :=
  by rfl

/-- Two order-`m` hypermatrices `A` and `B` are **diagonally similar** if
`B = (D⁻¹)^(m - 1) A D` for some invertible diagonal matrix `D`. -/
def IsDiagSimilar [Fintype V] [DecidableEq V] [CommRing R] (A B : Hypermatrix m V R) : Prop :=
  ∃ D : Matrix V V R, D.IsDiag ∧ IsUnit D ∧ B = matrixConj ((D⁻¹) ^ (m - 1)) A D

theorem isDiagSimilar_def [Fintype V] [DecidableEq V] [CommRing R] (A B : Hypermatrix m V R) :
    IsDiagSimilar A B =
      ∃ D : Matrix V V R, D.IsDiag ∧ IsUnit D ∧ B = matrixConj ((D⁻¹) ^ (m - 1)) A D := by rfl

@[simp, grind =] theorem isDiagSimilar_iff [Fintype V] [DecidableEq V] [CommRing R]
    (A B : Hypermatrix m V R) :
    IsDiagSimilar A B ↔
      ∃ D : Matrix V V R, D.IsDiag ∧ IsUnit D ∧ B = matrixConj ((D⁻¹) ^ (m - 1)) A D := by rfl

/-- Diagonal similarity characterized explicitly via `D = Matrix.diagonal d` with unit diagonal
entries `∀ i, IsUnit (d i)`. -/
theorem isDiagSimilar_iff_exists_diagonal [Fintype V] [DecidableEq V] [CommRing R]
    (A B : Hypermatrix m V R) :
    IsDiagSimilar A B ↔
      ∃ d : V → R, (∀ i, IsUnit (d i)) ∧
        B = matrixConj (((Matrix.diagonal d)⁻¹) ^ (m - 1)) A (Matrix.diagonal d) := by
  constructor
  · rintro ⟨D, hDiag, hUnit, rfl⟩
    have hD : Matrix.diagonal (Matrix.diag D) = D := hDiag.diagonal_diag
    rw [← hD] at hUnit ⊢
    exact ⟨Matrix.diag D, Pi.isUnit_iff.mp (Matrix.isUnit_diagonal.mp hUnit), rfl⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨Matrix.diagonal d, Matrix.isDiag_diagonal d,
      Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr hd), rfl⟩

/-- Permutational similarity is a special case of tensor similarity. -/
theorem IsPermSimilar.isSimilar [Fintype V] [DecidableEq V] [CommSemiring R]
    {A B : Hypermatrix m V R} (h : IsPermSimilar A B) : IsSimilar A B := by
  rcases h with ⟨σ, rfl⟩
  exact ⟨σ.permMatrix R, (σ.permMatrix R)ᵀ, matrixConj_permMatrix_unitTensor σ, rfl⟩

/-- Diagonal similarity is a special case of tensor similarity. -/
theorem IsDiagSimilar.isSimilar [Fintype V] [DecidableEq V] [CommRing R]
    {A B : Hypermatrix m V R} (h : IsDiagSimilar A B) : IsSimilar A B := by
  rcases h with ⟨D, hDiag, hUnit, rfl⟩
  exact ⟨(D⁻¹) ^ (m - 1), D, matrixConj_diagonal_unitTensor hDiag hUnit, rfl⟩

/-- For `1 ≤ m`, permutational similarity `IsPermSimilar` is an equivalence relation. -/
theorem isPermSimilar_equivalence [Fintype V] [DecidableEq V] [CommSemiring R] (hm : 1 ≤ m) :
    Equivalence (IsPermSimilar (m := m) (V := V) (R := R)) where
  refl A := ⟨1, by rw [Matrix.permMatrix_one, Matrix.transpose_one, matrixConj_one hm]⟩
  symm := by
    rintro A B ⟨σ, rfl⟩; refine ⟨σ⁻¹, ?_⟩
    rw [← matrixConj_mul, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one,
      ← Matrix.transpose_mul, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one,
      Matrix.transpose_one, matrixConj_one hm]
  trans := by
    rintro A B C ⟨σ₁, rfl⟩ ⟨σ₂, rfl⟩; refine ⟨σ₁ * σ₂, ?_⟩
    rw [← matrixConj_mul, Matrix.permMatrix_mul, ← Matrix.transpose_mul]

/-- For `1 ≤ m`, diagonal similarity `IsDiagSimilar` is an equivalence relation. -/
theorem isDiagSimilar_equivalence [Fintype V] [DecidableEq V] [CommRing R] (hm : 1 ≤ m) :
    Equivalence (IsDiagSimilar (m := m) (V := V) (R := R)) where
  refl A := ⟨1, Matrix.isDiag_one, isUnit_one, by simp [matrixConj_one hm]⟩
  symm := by
    rintro A B ⟨D, hDiag, hUnit, rfl⟩
    refine ⟨D⁻¹, isDiag_inv_of_isDiag_of_isUnit hDiag hUnit, isUnit_inv_of_isUnit hUnit, ?_⟩
    rw [inv_inv_of_isUnit hUnit, ← matrixConj_mul]
    have hcomm : Commute D (D⁻¹) := (mul_inv_of_isUnit hUnit).trans (inv_mul_of_isUnit hUnit).symm
    rw [← hcomm.mul_pow, mul_inv_of_isUnit hUnit, one_pow, matrixConj_one hm]
  trans := by
    rintro A B C ⟨D₁, hDiag₁, hUnit₁, rfl⟩ ⟨D₂, hDiag₂, hUnit₂, rfl⟩
    refine ⟨D₁ * D₂, ?_, hUnit₁.mul hUnit₂, ?_⟩
    · rw [← hDiag₁.diagonal_diag, ← hDiag₂.diagonal_diag, Matrix.diagonal_mul_diagonal]
      exact Matrix.isDiag_diagonal _
    · rw [← matrixConj_mul, mul_nonsing_inv_rev hUnit₁ hUnit₂]
      have hcomm : Commute (D₂⁻¹) (D₁⁻¹) :=
        commute_of_isDiag (isDiag_inv_of_isDiag_of_isUnit hDiag₂ hUnit₂)
          (isDiag_inv_of_isDiag_of_isUnit hDiag₁ hUnit₁)
      rw [hcomm.mul_pow]

end SimilarityDefs

/-! ### Section 4: Majorization inverse, off-diagonal tail vanishing, and row sparsity -/

section MajorizationAndRowSparsity

/-- Majorization identity for stabilizers of the unit hypermatrix (`2 ≤ m`): `P I Q = I` implies
`P * M(I Q) = 1`. -/
theorem mul_majorizationMatrix_rightMulMatrix_unitTensor {m : ℕ} {V R : Type*} [Fintype V]
    [DecidableEq V] [CommSemiring R] (hm : 2 ≤ m) {P Q : Matrix V V R}
    (hI : matrixConj P (unitTensor m V) Q = unitTensor m V) :
    P * majorizationMatrix (rightMulMatrix (unitTensor m V) Q) = 1 := by
  have h := congrArg majorizationMatrix hI
  rwa [matrixConj_def, majorizationMatrix_leftMulMatrix (by omega),
    majorizationMatrix_unitTensor hm] at h

/-- Over a commutative ring (`2 ≤ m`), `P I Q = I` implies `M(I Q) * P = 1`. -/
theorem majorizationMatrix_rightMulMatrix_unitTensor_mul {m : ℕ} {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] (hm : 2 ≤ m) {P Q : Matrix V V R}
    (hI : matrixConj P (unitTensor m V) Q = unitTensor m V) :
    majorizationMatrix (rightMulMatrix (unitTensor m V) Q) * P = 1 :=
  mul_eq_one_comm.mp (mul_majorizationMatrix_rightMulMatrix_unitTensor hm hI)

/-- Over a commutative ring (`2 ≤ m`), `P I Q = I` implies both `IsUnit P` and
`IsUnit (majorizationMatrix (rightMulMatrix (unitTensor m V) Q))`. -/
theorem isUnit_left_and_majorizationMatrix_of_matrixConj_unitTensor_eq {m : ℕ} {V R : Type*}
    [Fintype V] [DecidableEq V] [CommRing R] (hm : 2 ≤ m) {P Q : Matrix V V R}
    (hI : matrixConj P (unitTensor m V) Q = unitTensor m V) :
    IsUnit P ∧ IsUnit (majorizationMatrix (rightMulMatrix (unitTensor m V) Q)) :=
  ⟨IsUnit.of_mul_eq_one _ (mul_majorizationMatrix_rightMulMatrix_unitTensor hm hI),
   IsUnit.of_mul_eq_one P (majorizationMatrix_rightMulMatrix_unitTensor_mul hm hI)⟩

/-- Off-diagonal tail vanishing (`2 ≤ m`): if `P I Q = I`, then `(I Q) idx = 0` whenever two
positive-mode coordinates `k₁, k₂` satisfy `idx k₁ ≠ idx k₂`. -/
theorem rightMulMatrix_unitTensor_eq_zero_of_tail_ne {m : ℕ} {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] (hm : 2 ≤ m) {P Q : Matrix V V R}
    (hI : matrixConj P (unitTensor m V) Q = unitTensor m V) {idx : Fin m → V}
    {k₁ k₂ : Fin m} (hk₁ : 0 < (k₁ : ℕ)) (hk₂ : 0 < (k₂ : ℕ)) (hne : idx k₁ ≠ idx k₂) :
    rightMulMatrix (unitTensor m V) Q idx = 0 := by
  have hMP := majorizationMatrix_rightMulMatrix_unitTensor_mul hm hI
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
  let v : V → R :=
    fun j ↦ rightMulMatrix (unitTensor (r + 1) V) Q (Fin.cons j (Fin.tail idx))
  have hPv : P *ᵥ v = 0 := by
    funext i
    have hi : (P *ᵥ v) i = matrixConj P (unitTensor (r + 1) V) Q (Fin.cons i (Fin.tail idx)) := by
      change (∑ j : V, P i j * v j) =
        leftMulMatrix P (rightMulMatrix (unitTensor (r + 1) V) Q) (Fin.cons i (Fin.tail idx))
      rw [leftMulMatrix_succ_apply, Fin.cons_zero, Fin.tail_cons]
    rw [hi, hI, unitTensor_def]
    have htail (k : Fin (r + 1)) (hk : 0 < (k : ℕ)) : Fin.cons i (Fin.tail idx) k = idx k := by
      have hk0 : k ≠ 0 := Fin.ne_of_gt hk
      rw [← Fin.succ_pred k hk0, Fin.cons_succ, Fin.tail]
    have hne' : Fin.cons i (Fin.tail idx) k₁ ≠ Fin.cons i (Fin.tail idx) k₂ := by
      rw [htail k₁ hk₁, htail k₂ hk₂]; exact hne
    exact diagonalTensor_apply_of_ne _ hne'
  have hv : v = 0 := by
    calc v = 1 *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (majorizationMatrix (rightMulMatrix (unitTensor (r + 1) V) Q) * P) *ᵥ v := by rw [hMP]
      _ = majorizationMatrix (rightMulMatrix (unitTensor (r + 1) V) Q) *ᵥ (P *ᵥ v) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hPv, Matrix.mulVec_zero]
  have hv0 : v (idx 0) = 0 := congrFun hv (idx 0)
  dsimp only [v] at hv0
  rwa [Fin.cons_self_tail] at hv0

/-- Combined majorization and tail-vanishing properties for `2 ≤ m`: `P I Q = I` implies both
off-diagonal tail vanishing of `I Q` and `P * M(I Q) = 1`. -/
theorem lemma21_unitTensor_rightMul {m : ℕ} {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (hm : 2 ≤ m) {P Q : Matrix V V R}
    (hI : matrixConj P (unitTensor m V) Q = unitTensor m V) :
    (∀ (idx : Fin m → V) (k₁ k₂ : Fin m),
      0 < (k₁ : ℕ) → 0 < (k₂ : ℕ) → idx k₁ ≠ idx k₂ →
        rightMulMatrix (unitTensor m V) Q idx = 0) ∧
      P * majorizationMatrix (rightMulMatrix (unitTensor m V) Q) = 1 :=
  ⟨fun _ _ _ hk₁ hk₂ hne ↦ rightMulMatrix_unitTensor_eq_zero_of_tail_ne hm hI hk₁ hk₂ hne,
   mul_majorizationMatrix_rightMulMatrix_unitTensor hm hI⟩

/-- Complex `Fin n` specialization of `lemma21_unitTensor_rightMul` (`2 ≤ m`). -/
theorem lemma21_unitTensor_rightMul_complex {m n : ℕ} (hm : 2 ≤ m)
    {P Q : Matrix (Fin n) (Fin n) ℂ}
    (hI : matrixConj P (unitTensor m (Fin n)) Q = unitTensor m (Fin n)) :
    (∀ (idx : Fin m → Fin n) (k₁ k₂ : Fin m),
      0 < (k₁ : ℕ) → 0 < (k₂ : ℕ) → idx k₁ ≠ idx k₂ →
        rightMulMatrix (unitTensor m (Fin n)) Q idx = 0) ∧
      P * majorizationMatrix (rightMulMatrix (unitTensor m (Fin n)) Q) = 1 :=
  lemma21_unitTensor_rightMul hm hI

/-- Row sparsity of `Q` (`3 ≤ m`): if `(I Q) idx = 0` whenever `idx` has two distinct positive-mode
coordinates, then every row of `Q` contains at most one nonzero entry. -/
theorem row_subsingleton_of_rightMulMatrix_unitTensor_eq_zero {m : ℕ} {V R : Type*} [Fintype V]
    [DecidableEq V] [CommSemiring R] [NoZeroDivisors R] (hm : 3 ≤ m) {Q : Matrix V V R}
    (hQ : ∀ idx : Fin m → V,
      (∃ k₁ k₂ : Fin m, 0 < (k₁ : ℕ) ∧ 0 < (k₂ : ℕ) ∧ idx k₁ ≠ idx k₂) →
        rightMulMatrix (unitTensor m V) Q idx = 0)
    (i j₁ j₂ : V) (hj₁ : Q i j₁ ≠ 0) (hj₂ : Q i j₂ ≠ 0) : j₁ = j₂ := by
  by_contra hne
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  let tailIdx : Fin (r + 2) → V := Fin.cons j₁ (fun _ : Fin (r + 1) ↦ j₂)
  let idx : Fin ((r + 2) + 1) → V := Fin.cons i tailIdx
  let k₁ : Fin ((r + 2) + 1) := (0 : Fin (r + 2)).succ
  let k₂ : Fin ((r + 2) + 1) := ((0 : Fin (r + 1)).succ).succ
  have hk₁_val : idx k₁ = j₁ := rfl
  have hk₂_val : idx k₂ = j₂ := rfl
  have hzero : rightMulMatrix (unitTensor ((r + 2) + 1) V) Q idx = 0 :=
    hQ idx ⟨k₁, k₂, Nat.succ_pos _, Nat.succ_pos _, by rw [hk₁_val, hk₂_val]; exact hne⟩
  rw [rightMulMatrix_unitTensor_succ_apply] at hzero
  simp only [idx, Fin.cons_zero, Fin.cons_succ] at hzero
  rw [Fin.prod_univ_succ] at hzero
  simp only [tailIdx, Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at hzero
  exact mul_ne_zero hj₁ (pow_ne_zero (r + 1) hj₂) hzero

/-- Cardinality form of row sparsity (`3 ≤ m`): under off-diagonal tail vanishing of `I Q`, every
row `i` of `Q` has `(Finset.univ.filter fun j ↦ Q i j ≠ 0).card ≤ 1`. -/
theorem card_row_ne_zero_le_one_of_rightMulMatrix_unitTensor_eq_zero {m : ℕ} {V R : Type*}
    [Fintype V] [DecidableEq V] [CommSemiring R] [NoZeroDivisors R] [DecidableEq R] (hm : 3 ≤ m)
    {Q : Matrix V V R}
    (hQ : ∀ idx : Fin m → V,
      (∃ k₁ k₂ : Fin m, 0 < (k₁ : ℕ) ∧ 0 < (k₂ : ℕ) ∧ idx k₁ ≠ idx k₂) →
        rightMulMatrix (unitTensor m V) Q idx = 0)
    (i : V) :
    (Finset.univ.filter fun j ↦ Q i j ≠ 0).card ≤ 1 :=
  Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦
    row_subsingleton_of_rightMulMatrix_unitTensor_eq_zero hm hQ i j₁ j₂
      (Finset.mem_filter.mp hj₁).2 (Finset.mem_filter.mp hj₂).2

/-- Complex `Fin n` specialization of row sparsity (`3 ≤ m`): every row `i` of `Q` has at most one
nonzero coordinate (`{j : Fin n | Q i j ≠ 0}.ncard ≤ 1`). -/
theorem ncard_row_ne_zero_le_one_of_rightMulMatrix_unitTensor_eq_zero_complex {m n : ℕ}
    (hm : 3 ≤ m) {Q : Matrix (Fin n) (Fin n) ℂ}
    (hQ : ∀ idx : Fin m → Fin n,
      (∃ k₁ k₂ : Fin m, 0 < (k₁ : ℕ) ∧ 0 < (k₂ : ℕ) ∧ idx k₁ ≠ idx k₂) →
        rightMulMatrix (unitTensor m (Fin n)) Q idx = 0)
    (i : Fin n) :
    {j : Fin n | Q i j ≠ 0}.ncard ≤ 1 :=
  Set.ncard_le_one_iff_subsingleton.mpr fun j₁ hj₁ j₂ hj₂ ↦
    row_subsingleton_of_rightMulMatrix_unitTensor_eq_zero hm hQ i j₁ j₂ hj₁ hj₂

end MajorizationAndRowSparsity

/-! ### Section 5: Monomial characterization (`m ≥ 3`), invertibility, remarks, and similarity -/

section MainCharacterization
variable {m : ℕ} {V R : Type*} [Fintype V] [DecidableEq V]

/-- **Monomial-matrix characterization of stabilizers of the unit hypermatrix** (`3 ≤ m`): over a
commutative domain, if `P I Q = I`, then there exist a permutation `σ : Equiv.Perm V` and an
invertible diagonal matrix `D` such that `Q = D * σ.permMatrix R` and
`P = (σ.permMatrix R)ᵀ * (D⁻¹) ^ (m - 1)`. -/
theorem exists_perm_and_diag_of_matrixConj_unitTensor_eq [CommRing R] [NoZeroDivisors R]
    (hm : 3 ≤ m) {P Q : Matrix V V R}
    (hI : matrixConj P (unitTensor m V) Q = unitTensor m V) :
    ∃ (σ : Equiv.Perm V) (D : Matrix V V R),
      D.IsDiag ∧ IsUnit D ∧ Q = D * σ.permMatrix R ∧
        P = (σ.permMatrix R)ᵀ * (D⁻¹) ^ (m - 1) := by
  rcases subsingleton_or_nontrivial R with hsub | hnontriv
  · exact ⟨1, 1, Matrix.isDiag_one, isUnit_one, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · let M := majorizationMatrix (rightMulMatrix (unitTensor m V) Q)
    have hPM : P * M = 1 := mul_majorizationMatrix_rightMulMatrix_unitTensor (by omega) hI
    have hMP : M * P = 1 := mul_eq_one_comm.mp hPM
    have hM_entry (i j : V) : M i j = (Q i j) ^ (m - 1) :=
      majorizationMatrix_rightMulMatrix_unitTensor (by omega) Q i j
    have hrow (i j₁ j₂ : V) : Q i j₁ ≠ 0 → Q i j₂ ≠ 0 → j₁ = j₂ :=
      row_subsingleton_of_rightMulMatrix_unitTensor_eq_zero hm
        (fun idx ⟨k₁, k₂, hk₁, hk₂, hne⟩ ↦
          rightMulMatrix_unitTensor_eq_zero_of_tail_ne (by omega) hI hk₁ hk₂ hne) i j₁ j₂
    have hex (i : V) : ∃ j : V, Q i j ≠ 0 := by
      by_contra hall0; push Not at hall0
      have h1 : (M * P) i i = 1 := by rw [hMP, Matrix.one_apply_eq]
      rw [Matrix.mul_apply] at h1
      have h0 : (∑ j : V, M i j * P j i) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hM_entry, hall0 j, zero_pow (by omega), zero_mul]
      exact zero_ne_one (h0.symm.trans h1)
    let f : V → V := fun i ↦ Classical.choose (hex i)
    have hf (i : V) : Q i (f i) ≠ 0 := Classical.choose_spec (hex i)
    have hQ_off (i j : V) (hj : j ≠ f i) : Q i j = 0 := by
      by_contra hne; exact hj (hrow i j (f i) hne (hf i))
    have hMP_row (i k : V) : (M * P) i k = M i (f i) * P (f i) k := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (f i)]
      · intro j _ hj; rw [hM_entry, hQ_off i j hj, zero_pow (by omega), zero_mul]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    have hMP_diag (i : V) : M i (f i) * P (f i) i = 1 := by
      rw [← hMP_row, hMP, Matrix.one_apply_eq]
    have hd_unit (i : V) : IsUnit (Q i (f i)) := by
      refine IsUnit.of_mul_eq_one ((Q i (f i)) ^ (m - 2) * P (f i) i) ?_
      have hexp : m - 1 = (m - 2) + 1 := by omega
      rw [← mul_assoc, ← pow_succ', ← hexp, ← hM_entry]; exact hMP_diag i
    have hf_inj : Function.Injective f := by
      intro i₁ i₂ hfi; by_contra hne
      have hoff : M i₂ (f i₂) * P (f i₁) i₁ = 0 := by
        have hrow2 := hMP_row i₂ i₁
        rw [hMP, Matrix.one_apply_ne (Ne.symm hne)] at hrow2
        rw [hfi]; exact hrow2.symm
      have hM2_zero : M i₂ (f i₂) = 0 := by
        calc M i₂ (f i₂) = M i₂ (f i₂) * (M i₁ (f i₁) * P (f i₁) i₁) := by rw [hMP_diag, mul_one]
          _ = M i₁ (f i₁) * (M i₂ (f i₂) * P (f i₁) i₁) := by ring
          _ = 0 := by rw [hoff, mul_zero]
      have h1 := hMP_diag i₂
      rw [hM2_zero, zero_mul] at h1; exact zero_ne_one h1
    let σ : Equiv.Perm V := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hσ (i : V) : σ i = f i := rfl
    let d : V → R := fun i ↦ Q i (σ i)
    let D : Matrix V V R := Matrix.diagonal d
    have hD_diag : D.IsDiag := Matrix.isDiag_diagonal d
    have hD_unit : IsUnit D := Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ hd_unit i)
    have hQ_eq : Q = D * σ.permMatrix R := by
      ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp only [D, d, Matrix.diagonal_apply_eq, permMatrix_apply]
        split_ifs with hj
        · subst hj; exact (mul_one _).symm
        · rw [mul_zero, hQ_off i j (by simpa [hσ] using hj)]
      · intro u _ hu; simp only [D]; rw [Matrix.diagonal_apply_ne d (Ne.symm hu), zero_mul]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    have hM_eq : M = D ^ (m - 1) * σ.permMatrix R := by
      ext i j; simp only [D]
      rw [Matrix.diagonal_pow, Matrix.mul_apply, Finset.sum_eq_single i]
      · simp only [Matrix.diagonal_apply_eq, Pi.pow_apply, d, permMatrix_apply, hM_entry]
        split_ifs with hj
        · subst hj; exact (mul_one _).symm
        · rw [mul_zero, hQ_off i j (by simpa [hσ] using hj), zero_pow (by omega)]
      · intro u _ hu; rw [Matrix.diagonal_apply_ne _ (Ne.symm hu), zero_mul]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    have hM_right_inv : M * ((σ.permMatrix R)ᵀ * (D⁻¹) ^ (m - 1)) = 1 := by
      have hcomm : Commute D (D⁻¹) :=
        (mul_inv_of_isUnit hD_unit).trans (inv_mul_of_isUnit hD_unit).symm
      rw [hM_eq, Matrix.mul_assoc, ← Matrix.mul_assoc (σ.permMatrix R),
        permMatrix_mul_transpose, Matrix.one_mul, ← hcomm.mul_pow,
        mul_inv_of_isUnit hD_unit, one_pow]
    have hP_eq : P = (σ.permMatrix R)ᵀ * (D⁻¹) ^ (m - 1) := by
      calc P = P * (M * ((σ.permMatrix R)ᵀ * (D⁻¹) ^ (m - 1))) := by
            rw [hM_right_inv, Matrix.mul_one]
        _ = (P * M) * ((σ.permMatrix R)ᵀ * (D⁻¹) ^ (m - 1)) := (Matrix.mul_assoc _ _ _).symm
        _ = (σ.permMatrix R)ᵀ * (D⁻¹) ^ (m - 1) := by rw [hPM, Matrix.one_mul]
    exact ⟨σ, D, hD_diag, hD_unit, hQ_eq, hP_eq⟩

/-- Complex `Fin n` specialization of `exists_perm_and_diag_of_matrixConj_unitTensor_eq`
(`3 ≤ m`). -/
theorem exists_perm_and_diag_of_matrixConj_unitTensor_eq_complex {n : ℕ} (hm : 3 ≤ m)
    {P Q : Matrix (Fin n) (Fin n) ℂ}
    (hI : matrixConj P (unitTensor m (Fin n)) Q = unitTensor m (Fin n)) :
    ∃ (σ : Equiv.Perm (Fin n)) (D : Matrix (Fin n) (Fin n) ℂ),
      D.IsDiag ∧ IsUnit D ∧ Q = D * σ.permMatrix ℂ ∧
        P = (σ.permMatrix ℂ)ᵀ * (D⁻¹) ^ (m - 1) :=
  exists_perm_and_diag_of_matrixConj_unitTensor_eq hm hI

/-- Converse of the monomial-matrix characterization: for any permutation `σ` and invertible
diagonal matrix `D`, `Q = D * σ.permMatrix R` and `P = (σ.permMatrix R)ᵀ * (D⁻¹)^(m - 1)` satisfy
`P I Q = I`. -/
theorem matrixConj_unitTensor_of_perm_and_diag [CommRing R] {σ : Equiv.Perm V}
    {D P Q : Matrix V V R} (hDiag : D.IsDiag) (hUnit : IsUnit D)
    (hQ : Q = D * σ.permMatrix R) (hP : P = (σ.permMatrix R)ᵀ * (D⁻¹) ^ (m - 1)) :
    matrixConj P (unitTensor m V) Q = unitTensor m V := by
  subst hQ hP
  rw [matrixConj_mul, matrixConj_diagonal_unitTensor hDiag hUnit, Matrix.transpose_permMatrix]
  have htr : ((σ⁻¹).permMatrix R)ᵀ = σ.permMatrix R := by
    rw [Matrix.transpose_permMatrix, inv_inv]
  rw [← htr, matrixConj_permMatrix_unitTensor]

/-- Necessary and sufficient monomial-matrix characterization of `P I Q = I` for `3 ≤ m` over a
commutative domain. -/
theorem matrixConj_unitTensor_eq_iff_exists_perm_and_diag [CommRing R] [NoZeroDivisors R]
    (hm : 3 ≤ m) (P Q : Matrix V V R) :
    matrixConj P (unitTensor m V) Q = unitTensor m V ↔
      ∃ (σ : Equiv.Perm V) (D : Matrix V V R),
        D.IsDiag ∧ IsUnit D ∧ Q = D * σ.permMatrix R ∧
          P = (σ.permMatrix R)ᵀ * (D⁻¹) ^ (m - 1) :=
  ⟨exists_perm_and_diag_of_matrixConj_unitTensor_eq hm,
   fun ⟨_, _, hDiag, hUnit, hQ, hP⟩ ↦ matrixConj_unitTensor_of_perm_and_diag hDiag hUnit hQ hP⟩

/-- For `m = 2` over a commutative ring, `P I Q = I` holds if and only if `P * Q = 1` and
`Q * P = 1`. -/
theorem matrixConj_unitTensor_two_eq_iff [CommRing R] (P Q : Matrix V V R) :
    matrixConj P (unitTensor 2 V) Q = unitTensor 2 V ↔ P * Q = 1 ∧ Q * P = 1 := by
  constructor
  · intro hI
    have hPQ : P * Q = 1 := by
      have h := congrArg toMatrix hI
      rwa [← ofMatrix_one, toMatrix_matrixConj_ofMatrix, Matrix.mul_one, toMatrix_ofMatrix] at h
    exact ⟨hPQ, mul_eq_one_comm.mp hPQ⟩
  · rintro ⟨hPQ, -⟩
    rw [← ofMatrix_one, ← ofMatrix_toMatrix (matrixConj P (ofMatrix 1) Q),
      toMatrix_matrixConj_ofMatrix, Matrix.mul_one, hPQ]

/-- **Invertibility of similarity matrices** (`2 ≤ m`): over a commutative domain, if `P I Q = I`,
then both `P` and `Q` are invertible (`IsUnit P ∧ IsUnit Q`). -/
theorem isUnit_left_and_right_of_matrixConj_unitTensor_eq [CommRing R] [NoZeroDivisors R]
    (hm : 2 ≤ m) {P Q : Matrix V V R}
    (hI : matrixConj P (unitTensor m V) Q = unitTensor m V) :
    IsUnit P ∧ IsUnit Q := by
  obtain rfl | hm3 := eq_or_lt_of_le hm
  · rcases (matrixConj_unitTensor_two_eq_iff P Q).mp hI with ⟨hPQ, hQP⟩
    exact ⟨IsUnit.of_mul_eq_one Q hPQ, IsUnit.of_mul_eq_one P hQP⟩
  · obtain ⟨σ, D, -, hD_unit, rfl, -⟩ :=
      exists_perm_and_diag_of_matrixConj_unitTensor_eq (by omega : 3 ≤ m) hI
    have hperm_unit : IsUnit (σ.permMatrix R) :=
      IsUnit.of_mul_eq_one _ (permMatrix_mul_transpose σ)
    exact ⟨(isUnit_left_and_majorizationMatrix_of_matrixConj_unitTensor_eq hm hI).1,
      hD_unit.mul hperm_unit⟩

/-- Complex `Fin n` specialization of `isUnit_left_and_right_of_matrixConj_unitTensor_eq`
(`2 ≤ m`). -/
theorem isUnit_left_and_right_of_matrixConj_unitTensor_eq_complex {n : ℕ} (hm : 2 ≤ m)
    {P Q : Matrix (Fin n) (Fin n) ℂ}
    (hI : matrixConj P (unitTensor m (Fin n)) Q = unitTensor m (Fin n)) :
    IsUnit P ∧ IsUnit Q :=
  isUnit_left_and_right_of_matrixConj_unitTensor_eq hm hI

/-- For `2 ≤ m` over a commutative domain, tensor similarity `IsSimilar` is an equivalence
relation. -/
theorem isSimilar_equivalence [CommRing R] [NoZeroDivisors R] (hm : 2 ≤ m) :
    Equivalence (IsSimilar (m := m) (V := V) (R := R)) where
  refl A := ⟨1, 1, matrixConj_one (by omega) _, (matrixConj_one (by omega) A).symm⟩
  symm := by
    rintro A B ⟨P, Q, hI, rfl⟩
    obtain ⟨hP, hQ⟩ := isUnit_left_and_right_of_matrixConj_unitTensor_eq hm hI
    refine ⟨P⁻¹, Q⁻¹, ?_, ?_⟩
    · conv_lhs => rw [← hI]
      rw [← matrixConj_mul, inv_mul_of_isUnit hP, mul_inv_of_isUnit hQ, matrixConj_one (by omega)]
    · rw [← matrixConj_mul, inv_mul_of_isUnit hP, mul_inv_of_isUnit hQ, matrixConj_one (by omega)]
  trans := by
    rintro A B C ⟨P₁, Q₁, hI₁, rfl⟩ ⟨P₂, Q₂, hI₂, rfl⟩
    refine ⟨P₂ * P₁, Q₁ * Q₂, ?_, (matrixConj_mul P₂ P₁ A Q₂ Q₁).symm⟩
    rw [matrixConj_mul, hI₁, hI₂]

private lemma isEigenvalue_of_isSimilar_right [CommRing R] [NoZeroDivisors R] (hm : 2 ≤ m)
    {A B : Hypermatrix m V R} (hAB : IsSimilar A B) {μ : R} (hB : B.IsEigenvalue μ) :
    A.IsEigenvalue μ := by
  rcases hAB with ⟨P, Q, hI, rfl⟩
  obtain ⟨hP, hQ⟩ := isUnit_left_and_right_of_matrixConj_unitTensor_eq hm hI
  rcases hB with ⟨x, hx_ne, hx_eq⟩
  have hpow (v : V → R) : powVec (m - 1) v = contract (unitTensor m V) v :=
    funext fun i ↦ (contract_unitTensor_apply (by omega) v i).symm
  refine ⟨Q *ᵥ x, ?_, ?_⟩
  · intro hQx; apply hx_ne
    calc x = 1 *ᵥ x := (Matrix.one_mulVec x).symm
      _ = (Q⁻¹ * Q) *ᵥ x := by rw [inv_mul_of_isUnit hQ]
      _ = Q⁻¹ *ᵥ (Q *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hQx, Matrix.mulVec_zero]
  · rw [contract_matrixConj (by omega), hpow x, ← hI, contract_matrixConj (by omega),
      ← hpow (Q *ᵥ x), ← Matrix.mulVec_smul] at hx_eq
    calc contract A (Q *ᵥ x)
        = 1 *ᵥ contract A (Q *ᵥ x) := (Matrix.one_mulVec _).symm
      _ = (P⁻¹ * P) *ᵥ contract A (Q *ᵥ x) := by rw [inv_mul_of_isUnit hP]
      _ = P⁻¹ *ᵥ (P *ᵥ contract A (Q *ᵥ x)) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = P⁻¹ *ᵥ (P *ᵥ (μ • powVec (m - 1) (Q *ᵥ x))) := by rw [hx_eq]
      _ = (P⁻¹ * P) *ᵥ (μ • powVec (m - 1) (Q *ᵥ x)) := Matrix.mulVec_mulVec _ _ _
      _ = μ • powVec (m - 1) (Q *ᵥ x) := by rw [inv_mul_of_isUnit hP, Matrix.one_mulVec]

/-- **Eigenvalue invariance under tensor similarity** (`2 ≤ m`): over a commutative domain, similar
hypermatrices have the exact same H-eigenvalues. -/
theorem IsSimilar.isEigenvalue_iff [CommRing R] [NoZeroDivisors R] (hm : 2 ≤ m)
    {A B : Hypermatrix m V R} (hAB : IsSimilar A B) (μ : R) :
    A.IsEigenvalue μ ↔ B.IsEigenvalue μ :=
  ⟨isEigenvalue_of_isSimilar_right hm ((isSimilar_equivalence hm).symm hAB),
   isEigenvalue_of_isSimilar_right hm hAB⟩

/-! ### Relations between `P` and `Q` (`Q * P` and `P * Q`) and pattern membership `P, Q ∈ ℙ_n` -/

/-- For `2 ≤ m`, if `D` is invertible and `Q = D * σ.permMatrix R`,
`P = (σ.permMatrix R)ᵀ * (D⁻¹)^(m - 1)`, then `Q * P = (D⁻¹) ^ (m - 2)`. -/
theorem right_mul_left_of_perm_and_diag [CommRing R] (hm : 2 ≤ m) {σ : Equiv.Perm V}
    {D P Q : Matrix V V R} (hUnit : IsUnit D) (hQ : Q = D * σ.permMatrix R)
    (hP : P = (σ.permMatrix R)ᵀ * (D⁻¹) ^ (m - 1)) :
    Q * P = (D⁻¹) ^ (m - 2) := by
  subst hQ hP
  have hexp : m - 1 = (m - 2) + 1 := by omega
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (σ.permMatrix R), permMatrix_mul_transpose,
    Matrix.one_mul, hexp, pow_succ', ← Matrix.mul_assoc, mul_inv_of_isUnit hUnit, Matrix.one_mul]

/-- For `2 ≤ m`, if `D` is invertible and `Q = D * σ.permMatrix R`,
`P = (σ.permMatrix R)ᵀ * (D⁻¹)^(m - 1)`, then
`P * Q = (σ.permMatrix R)ᵀ * ((D⁻¹) ^ (m - 2)) * σ.permMatrix R`. -/
theorem left_mul_right_of_perm_and_diag [CommRing R] (hm : 2 ≤ m) {σ : Equiv.Perm V}
    {D P Q : Matrix V V R} (hUnit : IsUnit D) (hQ : Q = D * σ.permMatrix R)
    (hP : P = (σ.permMatrix R)ᵀ * (D⁻¹) ^ (m - 1)) :
    P * Q = (σ.permMatrix R)ᵀ * ((D⁻¹) ^ (m - 2)) * σ.permMatrix R := by
  subst hQ hP
  have hexp : m - 1 = (m - 2) + 1 := by omega
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((D⁻¹) ^ (m - 1)), hexp, pow_succ,
    Matrix.mul_assoc ((D⁻¹) ^ (m - 2)), inv_mul_of_isUnit hUnit, Matrix.mul_one,
    Matrix.mul_assoc]

/-- Under the monomial factorization for `2 ≤ m`, `Q * P` is an invertible diagonal matrix. -/
theorem isDiag_and_isUnit_right_mul_left_of_perm_and_diag [CommRing R] (hm : 2 ≤ m)
    {σ : Equiv.Perm V} {D P Q : Matrix V V R} (hDiag : D.IsDiag) (hUnit : IsUnit D)
    (hQ : Q = D * σ.permMatrix R) (hP : P = (σ.permMatrix R)ᵀ * (D⁻¹) ^ (m - 1)) :
    (Q * P).IsDiag ∧ IsUnit (Q * P) := by
  rw [right_mul_left_of_perm_and_diag hm hUnit hQ hP]
  exact ⟨isDiag_pow_of_isDiag (isDiag_inv_of_isDiag_of_isUnit hDiag hUnit) (m - 2),
    (isUnit_inv_of_isUnit hUnit).pow (m - 2)⟩

/-- Under the monomial factorization for `2 ≤ m`, `P * Q` is also an invertible diagonal matrix. -/
theorem isDiag_and_isUnit_left_mul_right_of_perm_and_diag [CommRing R] (hm : 2 ≤ m)
    {σ : Equiv.Perm V} {D P Q : Matrix V V R} (hDiag : D.IsDiag) (hUnit : IsUnit D)
    (hQ : Q = D * σ.permMatrix R) (hP : P = (σ.permMatrix R)ᵀ * (D⁻¹) ^ (m - 1)) :
    (P * Q).IsDiag ∧ IsUnit (P * Q) := by
  rw [left_mul_right_of_perm_and_diag hm hUnit hQ hP]
  set L : Matrix V V R := (D⁻¹) ^ (m - 2)
  have hL_diag : L.IsDiag :=
    isDiag_pow_of_isDiag (isDiag_inv_of_isDiag_of_isUnit hDiag hUnit) (m - 2)
  have hL_unit : IsUnit L := (isUnit_inv_of_isUnit hUnit).pow (m - 2)
  refine ⟨?_, ?_⟩
  · have hsub : (σ.permMatrix R)ᵀ * L * σ.permMatrix R = L.submatrix σ.symm σ.symm := by
      rw [Matrix.transpose_permMatrix, Equiv.Perm.permMatrix, Equiv.Perm.permMatrix,
        PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
      rfl
    rw [hsub]; exact hL_diag.submatrix σ.symm.injective
  · have htr_unit : IsUnit ((σ.permMatrix R)ᵀ) :=
      IsUnit.of_mul_eq_one _ (transpose_permMatrix_mul σ)
    have hperm_unit : IsUnit (σ.permMatrix R) :=
      IsUnit.of_mul_eq_one _ (permMatrix_mul_transpose σ)
    exact (htr_unit.mul hL_unit).mul hperm_unit

/-- Over any commutative domain (`3 ≤ m`), if `P I Q = I` on `Fin n`, then both `P` and `Q` have
the zero pattern of a permutation matrix (`P, Q ∈ permPatternMatrices n R`). -/
theorem mem_permPatternMatrices_of_matrixConj_unitTensor_eq_ring {n : ℕ} [CommRing R]
    [NoZeroDivisors R] (hm : 3 ≤ m) {P Q : Matrix (Fin n) (Fin n) R}
    (hI : matrixConj P (unitTensor m (Fin n)) Q = unitTensor m (Fin n)) :
    P ∈ permPatternMatrices n R ∧ Q ∈ permPatternMatrices n R := by
  rcases subsingleton_or_nontrivial R with hsub | hnontriv
  · refine ⟨⟨1, ⟨1, Matrix.permMatrix_one⟩, Subsingleton.elim _ _⟩,
      ⟨1, ⟨1, Matrix.permMatrix_one⟩, Subsingleton.elim _ _⟩⟩
  · obtain ⟨σ, D, hDiag, hUnit, rfl, rfl⟩ :=
      exists_perm_and_diag_of_matrixConj_unitTensor_eq hm hI
    set L : Matrix (Fin n) (Fin n) R := (D⁻¹) ^ (m - 1)
    have hL_diag : L.IsDiag :=
      isDiag_pow_of_isDiag (isDiag_inv_of_isDiag_of_isUnit hDiag hUnit) (m - 1)
    have hL_unit : IsUnit L := (isUnit_inv_of_isUnit hUnit).pow (m - 1)
    have hd_ne (i : Fin n) : Matrix.diag D i ≠ 0 := by
      rw [← hDiag.diagonal_diag] at hUnit
      exact (Pi.isUnit_iff.mp (Matrix.isUnit_diagonal.mp hUnit) i).ne_zero
    have hL_ne (j : Fin n) : Matrix.diag L j ≠ 0 := by
      rw [← hL_diag.diagonal_diag] at hL_unit
      exact (Pi.isUnit_iff.mp (Matrix.isUnit_diagonal.mp hL_unit) j).ne_zero
    refine ⟨⟨(σ⁻¹).permMatrix R, ⟨σ⁻¹, rfl⟩, ?_⟩, ⟨σ.permMatrix R, ⟨σ, rfl⟩, ?_⟩⟩
    · ext i j
      rw [Matrix.transpose_permMatrix, ← hL_diag.diagonal_diag]
      have hmul : (((σ⁻¹).permMatrix R * Matrix.diagonal (Matrix.diag L)) i j) =
          (σ⁻¹).permMatrix R i j * Matrix.diag L j := by
        rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · rw [Matrix.diagonal_apply_eq]
        · intro u _ hu; rw [Matrix.diagonal_apply_ne _ hu, mul_zero]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      have hz : ((σ⁻¹).permMatrix R * Matrix.diagonal (Matrix.diag L)) i j = 0 ↔
          (σ⁻¹).permMatrix R i j = 0 := by
        rw [hmul, mul_eq_zero]; exact or_iff_left (hL_ne j)
      classical
      rw [matZeroPattern_apply, matZeroPattern_apply]; simp only [hz]
    · ext i j
      rw [← hDiag.diagonal_diag]
      have hmul : ((Matrix.diagonal (Matrix.diag D) * σ.permMatrix R) i j) =
          Matrix.diag D i * σ.permMatrix R i j := by
        rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · rw [Matrix.diagonal_apply_eq]
        · intro u _ hu; rw [Matrix.diagonal_apply_ne _ (Ne.symm hu), zero_mul]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      have hz : (Matrix.diagonal (Matrix.diag D) * σ.permMatrix R) i j = 0 ↔
          σ.permMatrix R i j = 0 := by
        rw [hmul, mul_eq_zero]; exact or_iff_right (hd_ne i)
      classical
      rw [matZeroPattern_apply, matZeroPattern_apply]; simp only [hz]

/-- Complex specialization (`3 ≤ m`): if `P I Q = I` on `Fin n` over `ℂ`, then both `P` and `Q`
belong to `permPatternMatrices n ℂ` (`ℙ_n`). -/
theorem mem_permPatternMatrices_of_matrixConj_unitTensor_eq {n : ℕ} (hm : 3 ≤ m)
    {P Q : Matrix (Fin n) (Fin n) ℂ}
    (hI : matrixConj P (unitTensor m (Fin n)) Q = unitTensor m (Fin n)) :
    P ∈ permPatternMatrices n ℂ ∧ Q ∈ permPatternMatrices n ℂ :=
  mem_permPatternMatrices_of_matrixConj_unitTensor_eq_ring hm hI

/-! ### Decomposition of tensor similarity for `m ≥ 3` -/

/-- **Complete decomposition of tensor similarity** (`3 ≤ m`): over a commutative domain, if `A`
and `B` are similar hypermatrices of order `m ≥ 3`, then there exists a hypermatrix `C` such that
`A` is diagonally similar to `C` and `B` is permutationally similar to `C`. -/
theorem IsSimilar.exists_isDiagSimilar_and_isPermSimilar [CommRing R] [NoZeroDivisors R]
    (hm : 3 ≤ m) {A B : Hypermatrix m V R} (hAB : IsSimilar A B) :
    ∃ C : Hypermatrix m V R, IsDiagSimilar A C ∧ IsPermSimilar B C := by
  rcases hAB with ⟨P, Q, hI, rfl⟩
  obtain ⟨σ, D, hDiag, hUnit, rfl, rfl⟩ :=
    exists_perm_and_diag_of_matrixConj_unitTensor_eq hm hI
  refine ⟨matrixConj ((D⁻¹) ^ (m - 1)) A D, ⟨D, hDiag, hUnit, rfl⟩, ?_⟩
  refine (isPermSimilar_equivalence (by omega)).symm ⟨σ⁻¹, ?_⟩
  have htr : ((σ⁻¹).permMatrix R)ᵀ = σ.permMatrix R := by
    rw [Matrix.transpose_permMatrix, inv_inv]
  rw [Matrix.transpose_permMatrix, ← htr, matrixConj_mul]

/-- Necessary and sufficient characterization of tensor similarity for `3 ≤ m` over a commutative
domain: `A` and `B` are similar if and only if there exists `C` with `A` diagonally similar to `C`
and `B` permutationally similar to `C`. -/
theorem isSimilar_iff_exists_isDiagSimilar_and_isPermSimilar [CommRing R] [NoZeroDivisors R]
    (hm : 3 ≤ m) (A B : Hypermatrix m V R) :
    IsSimilar A B ↔ ∃ C : Hypermatrix m V R, IsDiagSimilar A C ∧ IsPermSimilar B C :=
  ⟨fun hAB ↦ hAB.exists_isDiagSimilar_and_isPermSimilar hm,
   fun ⟨_, hAC, hBC⟩ ↦ (isSimilar_equivalence (by omega)).trans hAC.isSimilar
     ((isSimilar_equivalence (by omega)).symm hBC.isSimilar)⟩

end MainCharacterization

end Papers.arxiv_1309_5189
