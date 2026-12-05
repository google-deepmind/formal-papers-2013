module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Normal Flux Decompositions, Cost Functionals, and Abstract Adjoint Calculus

Formalization of Sections 2.1–2.3 (L408–717) of L. C. Wilcox,
G. Stadler, T. Bui-Thanh, and O. Ghattas, *Discretely exact derivatives for hyperbolic
PDE-constrained optimization problems discretized by the discontinuous Galerkin method*
(`arXiv:1311.6900`, `dggradient_clean.tex`; public domain
`http://creativecommons.org/licenses/publicdomain/`) under standard Lean axioms.

## Main declarations

- **§2.1–2.2**: `normalFluxMatrix`, `normalFluxMatrix_def`, `normalFluxMatrix_transpose`,
  `normalFluxMatrix_isSymm`, `charEigenvalues`, `inflowBlock`, `zeroBlock`, `outflowBlock`,
  `inflowColBlock`, `outflowColBlock`, `inflowAdjointBlock`, `outflowAdjointBlock`,
  `inflowAdjointBlock_transpose`, `outflowAdjointBlock_transpose`, `normalFlux_decomp`,
  `normalFlux_decomp_of_left_inv`, `normalFlux_decomp_symm`, `boundary_inner_decomp`,
  `eq_compat1_sign_counterexample`, `inflowAdjointBlockOutflowPos`,
  `outflowAdjointBlockOutflowPos`, `inflowAdjointBlockOutflowPos_transpose`,
  `outflowAdjointBlockOutflowPos_transpose`, `normalFlux_decomp_outflowPos`,
  `boundary_inner_decomp_outflowPos`, `adjointBoundary_eq_neg_of_stationarity_outflowPos`,
  `costFunctional1D`, `costFunctional1DLinearization`.
- **§2.3**: `abstractLagrangian`, `hasFDerivAt_reducedCost_of_adjoint`,
  `hasFDerivAt_reducedCost_of_split_adjoint`, `eq_zero_of_hasFDerivAt_lagrangian_adjoint`,
  `intervalIntegral_dotProduct_mulVec_ibp`, `intervalIntegral_flux_div_ibp`, `hasDerivAt_mulVec`.

## Source correspondence

- `dggradient_clean.tex` (L408–717):
  - §2.1 (Eq. (1), Eq. (2), Eq. (3), L410–503):
    `hasFDerivAt_reducedCost_of_adjoint`, `eq_zero_of_hasFDerivAt_lagrangian_adjoint`.
  - §2.2 (Eq. (4), Eq. (5),
    Eq. (6), Eq. (7), L505–595): `normalFluxMatrix`, `costFunctional1D`,
    `costFunctional1DLinearization`, `inflowBlock`, `zeroBlock`, `outflowBlock`,
    `inflowAdjointBlock`, `outflowAdjointBlock`, `normalFlux_decomp`, `normalFlux_decomp_symm`,
    `boundary_inner_decomp`.
  - §2.3 (Eq. (8), Eq. (9), Eq. (10), Eq. (11),
    L597–717): `abstractLagrangian`, `hasFDerivAt_reducedCost_of_adjoint`,
    `intervalIntegral_dotProduct_mulVec_ibp`, `intervalIntegral_flux_div_ibp`.

## Formalization Notes

In `dggradient_clean.tex`:
1. Section 2.2 (L538–540, Eq. (7) L564) assigns positive eigenvalues to incoming
   characteristics along the outward normal `n` and negative eigenvalues to outgoing
   characteristics, giving `A = \bar C^T B - \bar B^T C` (`boundary_inner_decomp`). Section 2.3
   (Eq. (9), L665–667) states the negated identity
   `(n · F qTilde, W p) = (C qTilde, \bar B W p) - (B qTilde, \bar C W p)` (disproved on a
   `2 × 2` symmetric hyperbolic flux in `eq_compat1_sign_counterexample`). Under the standard
   outward-normal convention (`lamOut > 0`, `lamIn < 0`, `A = \bar B^T C - \bar C^T B`), both
   Eq. (9) and Eq. (10b) (`\bar B W p = -j'_Γ(C q)`) hold identically
   (`boundary_inner_decomp_outflowPos`, `adjointBoundary_eq_neg_of_stationarity_outflowPos`).
2. In Eq. (6) (L534), `L^T` appears on the left even for non-symmetric `A`, whereas
   Eq. (7) (L556) uses `Linv`. Formalized with explicit `Linv` plus `Linv = Lᵀ`.
-/

public section

namespace Papers.arxiv_1311_6900.Hyperbolic

open scoped Matrix

/-! ### Section 2.1–2.2: Normal flux matrices and characteristic block decomposition -/

section NormalFlux

/-- Directional normal flux matrix `A = ∑ i, n_i A_i` for a linear hyperbolic system (`eq:A`). -/
@[expose] def normalFluxMatrix {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℝ)
    (nvec : EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ i : Fin d, nvec i • A i
theorem normalFluxMatrix_def {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℝ)
    (nvec : EuclideanSpace ℝ (Fin d)) :
    normalFluxMatrix A nvec = ∑ i : Fin d, nvec i • A i := rfl
@[simp, grind =] theorem normalFluxMatrix_apply {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℝ)
    (nvec : EuclideanSpace ℝ (Fin d)) (r c : Fin n) :
    normalFluxMatrix A nvec r c = ∑ i : Fin d, nvec i * A i r c := by
  simp [normalFluxMatrix_def, Matrix.sum_apply, Matrix.smul_apply]

@[simp] theorem normalFluxMatrix_zero {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℝ) :
    normalFluxMatrix A 0 = 0 := by simp [normalFluxMatrix_def]
@[simp] theorem normalFluxMatrix_add {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℝ)
    (n₁ n₂ : EuclideanSpace ℝ (Fin d)) :
    normalFluxMatrix A (n₁ + n₂) = normalFluxMatrix A n₁ + normalFluxMatrix A n₂ := by
  ext r c; simp [add_mul, Finset.sum_add_distrib]
@[simp] theorem normalFluxMatrix_smul {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ) (nvec : EuclideanSpace ℝ (Fin d)) :
    normalFluxMatrix A (c • nvec) = c • normalFluxMatrix A nvec := by
  ext r k; simp [mul_assoc, Finset.mul_sum]
@[simp] theorem normalFluxMatrix_neg {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℝ)
    (nvec : EuclideanSpace ℝ (Fin d)) :
    normalFluxMatrix A (-nvec) = -normalFluxMatrix A nvec := by
  ext r k; simp [Finset.sum_neg_distrib]

/-- Transposing `normalFluxMatrix A nvec` transposes each flux coefficient matrix `A i`. -/
theorem normalFluxMatrix_transpose {d n : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) ℝ)
    (nvec : EuclideanSpace ℝ (Fin d)) :
    (normalFluxMatrix A nvec)ᵀ = normalFluxMatrix (fun i ↦ (A i)ᵀ) nvec := by ext r c; simp

/-- If each coefficient matrix `A i` is symmetric, then `normalFluxMatrix A nvec` is symmetric. -/
theorem normalFluxMatrix_isSymm {d n : ℕ} {A : Fin d → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i : Fin d, (A i).IsSymm) (nvec : EuclideanSpace ℝ (Fin d)) :
    (normalFluxMatrix A nvec).IsSymm := by
  rw [Matrix.IsSymm, normalFluxMatrix_transpose]
  ext r c; simp [fun i ↦ (hA i).apply c r]

end NormalFlux

section CharacteristicDecomposition

variable {ι_in ι_zero ι_out : Type*}

/-- Block-diagonal eigenvalue vector `(lamIn, 0, lamOut)` indexed by `ι_in ⊕ ι_zero ⊕ ι_out`. -/
@[expose] def charEigenvalues (lamIn : ι_in → ℝ) (lamOut : ι_out → ℝ) : ι_in ⊕ ι_zero ⊕ ι_out → ℝ
  | Sum.inl i => lamIn i
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr k) => lamOut k
theorem charEigenvalues_def (lamIn : ι_in → ℝ) (lamOut : ι_out → ℝ) :
    charEigenvalues (ι_zero := ι_zero) lamIn lamOut =
      Sum.elim lamIn (Sum.elim (fun _ ↦ 0) lamOut) := by
  ext x; rcases x with i | (r | k) <;> rfl
@[simp, grind =] theorem charEigenvalues_inl (lamIn : ι_in → ℝ) (lamOut : ι_out → ℝ)
    (i : ι_in) : charEigenvalues (ι_zero := ι_zero) lamIn lamOut (Sum.inl i) = lamIn i := rfl
@[simp, grind =] theorem charEigenvalues_inr_inl (lamIn : ι_in → ℝ) (lamOut : ι_out → ℝ)
    (r : ι_zero) : charEigenvalues lamIn lamOut (Sum.inr (Sum.inl r)) = 0 := rfl
@[simp, grind =] theorem charEigenvalues_inr_inr (lamIn : ι_in → ℝ) (lamOut : ι_out → ℝ)
    (k : ι_out) :
    charEigenvalues (ι_zero := ι_zero) lamIn lamOut (Sum.inr (Sum.inr k)) = lamOut k := rfl

/-- Incoming characteristic row block `B` extracted from `L`. -/
@[expose] def inflowBlock {n : ℕ} (L : Matrix (ι_in ⊕ ι_zero ⊕ ι_out) (Fin n) ℝ) :
    Matrix ι_in (Fin n) ℝ := Matrix.of fun i j ↦ L (Sum.inl i) j
theorem inflowBlock_def {n : ℕ} (L : Matrix (ι_in ⊕ ι_zero ⊕ ι_out) (Fin n) ℝ) :
    inflowBlock L = Matrix.of fun i j ↦ L (Sum.inl i) j := rfl
@[simp, grind =] theorem inflowBlock_apply {n : ℕ}
    (L : Matrix (ι_in ⊕ ι_zero ⊕ ι_out) (Fin n) ℝ) (i : ι_in) (j : Fin n) :
    inflowBlock L i j = L (Sum.inl i) j := rfl

/-- Zero-eigenvalue characteristic row block `O` extracted from `L`. -/
@[expose] def zeroBlock {n : ℕ} (L : Matrix (ι_in ⊕ ι_zero ⊕ ι_out) (Fin n) ℝ) :
    Matrix ι_zero (Fin n) ℝ := Matrix.of fun r j ↦ L (Sum.inr (Sum.inl r)) j
theorem zeroBlock_def {n : ℕ} (L : Matrix (ι_in ⊕ ι_zero ⊕ ι_out) (Fin n) ℝ) :
    zeroBlock L = Matrix.of fun r j ↦ L (Sum.inr (Sum.inl r)) j := rfl
@[simp, grind =] theorem zeroBlock_apply {n : ℕ}
    (L : Matrix (ι_in ⊕ ι_zero ⊕ ι_out) (Fin n) ℝ) (r : ι_zero) (j : Fin n) :
    zeroBlock L r j = L (Sum.inr (Sum.inl r)) j := rfl

/-- Outgoing characteristic row block `C` extracted from `L`. -/
@[expose] def outflowBlock {n : ℕ} (L : Matrix (ι_in ⊕ ι_zero ⊕ ι_out) (Fin n) ℝ) :
    Matrix ι_out (Fin n) ℝ := Matrix.of fun k j ↦ L (Sum.inr (Sum.inr k)) j
theorem outflowBlock_def {n : ℕ} (L : Matrix (ι_in ⊕ ι_zero ⊕ ι_out) (Fin n) ℝ) :
    outflowBlock L = Matrix.of fun k j ↦ L (Sum.inr (Sum.inr k)) j := rfl
@[simp, grind =] theorem outflowBlock_apply {n : ℕ}
    (L : Matrix (ι_in ⊕ ι_zero ⊕ ι_out) (Fin n) ℝ) (k : ι_out) (j : Fin n) :
    outflowBlock L k j = L (Sum.inr (Sum.inr k)) j := rfl

/-- Column block `Linv_in` of `Linv` corresponding to `ι_in`. -/
@[expose] def inflowColBlock {n : ℕ} (Linv : Matrix (Fin n) (ι_in ⊕ ι_zero ⊕ ι_out) ℝ) :
    Matrix (Fin n) ι_in ℝ := Matrix.of fun j i ↦ Linv j (Sum.inl i)
theorem inflowColBlock_def {n : ℕ} (Linv : Matrix (Fin n) (ι_in ⊕ ι_zero ⊕ ι_out) ℝ) :
    inflowColBlock Linv = Matrix.of fun j i ↦ Linv j (Sum.inl i) := rfl
@[simp, grind =] theorem inflowColBlock_apply {n : ℕ}
    (Linv : Matrix (Fin n) (ι_in ⊕ ι_zero ⊕ ι_out) ℝ) (j : Fin n) (i : ι_in) :
    inflowColBlock Linv j i = Linv j (Sum.inl i) := rfl

/-- Column block `Linv_out` of `Linv` corresponding to `ι_out`. -/
@[expose] def outflowColBlock {n : ℕ} (Linv : Matrix (Fin n) (ι_in ⊕ ι_zero ⊕ ι_out) ℝ) :
    Matrix (Fin n) ι_out ℝ := Matrix.of fun j k ↦ Linv j (Sum.inr (Sum.inr k))
theorem outflowColBlock_def {n : ℕ} (Linv : Matrix (Fin n) (ι_in ⊕ ι_zero ⊕ ι_out) ℝ) :
    outflowColBlock Linv = Matrix.of fun j k ↦ Linv j (Sum.inr (Sum.inr k)) := rfl
@[simp, grind =] theorem outflowColBlock_apply {n : ℕ}
    (Linv : Matrix (Fin n) (ι_in ⊕ ι_zero ⊕ ι_out) ℝ) (j : Fin n) (k : ι_out) :
    outflowColBlock Linv j k = Linv j (Sum.inr (Sum.inr k)) := rfl

/-- Adjoint inflow block `Cbar` in the convention of `eq:Adecomp`, satisfying
`Cbarᵀ = Linv_in * Matrix.diagonal lamIn`. -/
@[expose] def inflowAdjointBlock {n : ℕ} (Linv : Matrix (Fin n) (ι_in ⊕ ι_zero ⊕ ι_out) ℝ)
    (lamIn : ι_in → ℝ) : Matrix ι_in (Fin n) ℝ :=
  Matrix.of fun i j ↦ lamIn i * Linv j (Sum.inl i)
theorem inflowAdjointBlock_def {n : ℕ} (Linv : Matrix (Fin n) (ι_in ⊕ ι_zero ⊕ ι_out) ℝ)
    (lamIn : ι_in → ℝ) :
    inflowAdjointBlock Linv lamIn = Matrix.of fun i j ↦ lamIn i * Linv j (Sum.inl i) := rfl
@[simp, grind =] theorem inflowAdjointBlock_apply {n : ℕ}
    (Linv : Matrix (Fin n) (ι_in ⊕ ι_zero ⊕ ι_out) ℝ) (lamIn : ι_in → ℝ) (i : ι_in) (j : Fin n) :
    inflowAdjointBlock Linv lamIn i j = lamIn i * Linv j (Sum.inl i) := rfl

/-- Adjoint boundary block `Bbar` in the convention of `eq:Adecomp`, satisfying
`Bbarᵀ = -(Linv_out * Matrix.diagonal lamOut)`. -/
@[expose] def outflowAdjointBlock {n : ℕ} (Linv : Matrix (Fin n) (ι_in ⊕ ι_zero ⊕ ι_out) ℝ)
    (lamOut : ι_out → ℝ) : Matrix ι_out (Fin n) ℝ :=
  Matrix.of fun k j ↦ -lamOut k * Linv j (Sum.inr (Sum.inr k))
theorem outflowAdjointBlock_def {n : ℕ} (Linv : Matrix (Fin n) (ι_in ⊕ ι_zero ⊕ ι_out) ℝ)
    (lamOut : ι_out → ℝ) :
    outflowAdjointBlock Linv lamOut =
      Matrix.of fun k j ↦ -lamOut k * Linv j (Sum.inr (Sum.inr k)) := rfl
@[simp, grind =] theorem outflowAdjointBlock_apply {n : ℕ}
    (Linv : Matrix (Fin n) (ι_in ⊕ ι_zero ⊕ ι_out) ℝ) (lamOut : ι_out → ℝ) (k : ι_out)
    (j : Fin n) :
    outflowAdjointBlock Linv lamOut k j = -lamOut k * Linv j (Sum.inr (Sum.inr k)) := rfl

/-- Matrix form `Cbarᵀ = Linv_in * Matrix.diagonal lamIn`. -/
theorem inflowAdjointBlock_transpose [Fintype ι_in] [DecidableEq ι_in] {n : ℕ}
    (Linv : Matrix (Fin n) (ι_in ⊕ ι_zero ⊕ ι_out) ℝ) (lamIn : ι_in → ℝ) :
    (inflowAdjointBlock Linv lamIn)ᵀ = inflowColBlock Linv * Matrix.diagonal lamIn := by
  ext j i; simp [Matrix.mul_diagonal, mul_comm]

/-- Matrix form `Bbarᵀ = -(Linv_out * Matrix.diagonal lamOut)`. -/
theorem outflowAdjointBlock_transpose [Fintype ι_out] [DecidableEq ι_out] {n : ℕ}
    (Linv : Matrix (Fin n) (ι_in ⊕ ι_zero ⊕ ι_out) ℝ) (lamOut : ι_out → ℝ) :
    (outflowAdjointBlock Linv lamOut)ᵀ = -(outflowColBlock Linv * Matrix.diagonal lamOut) := by
  ext j k; simp [Matrix.mul_diagonal, mul_comm]

/-- Characteristic block decomposition (`eq:Adecomp`):
from `A = Linv * Matrix.diagonal (charEigenvalues lamIn lamOut) * L`,
we obtain `A = Cbarᵀ * B - Bbarᵀ * C`. -/
theorem normalFlux_decomp [Fintype ι_in] [Fintype ι_zero] [Fintype ι_out]
    [DecidableEq ι_in] [DecidableEq ι_zero] [DecidableEq ι_out] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (ι_in ⊕ ι_zero ⊕ ι_out) (Fin n) ℝ}
    {Linv : Matrix (Fin n) (ι_in ⊕ ι_zero ⊕ ι_out) ℝ} {lamIn : ι_in → ℝ} {lamOut : ι_out → ℝ}
    (hA : A = Linv * Matrix.diagonal (charEigenvalues lamIn lamOut) * L) :
    A = (inflowAdjointBlock Linv lamIn)ᵀ * inflowBlock L -
      (outflowAdjointBlock Linv lamOut)ᵀ * outflowBlock L := by
  have hMD : Linv * Matrix.diagonal (charEigenvalues (ι_zero := ι_zero) lamIn lamOut) =
      Matrix.of fun r x ↦ Linv r x * charEigenvalues (ι_zero := ι_zero) lamIn lamOut x := by
    ext r x; simp [Matrix.mul_diagonal]
  rw [hA, hMD]
  ext r c
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
    inflowAdjointBlock_apply, inflowBlock_apply, outflowAdjointBlock_apply, outflowBlock_apply,
    Fintype.sum_sum_type, charEigenvalues_inl, charEigenvalues_inr_inl, charEigenvalues_inr_inr,
    mul_zero, zero_mul, Finset.sum_const_zero, zero_add, neg_mul, Finset.sum_neg_distrib,
    sub_neg_eq_add]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Characteristic block decomposition derived from left-invertibility `Linv * L = 1` and
diagonalization `L * A = diag(lamIn, 0, lamOut) * L`. -/
theorem normalFlux_decomp_of_left_inv [Fintype ι_in] [Fintype ι_zero] [Fintype ι_out]
    [DecidableEq ι_in] [DecidableEq ι_zero] [DecidableEq ι_out] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (ι_in ⊕ ι_zero ⊕ ι_out) (Fin n) ℝ}
    {Linv : Matrix (Fin n) (ι_in ⊕ ι_zero ⊕ ι_out) ℝ} {lamIn : ι_in → ℝ} {lamOut : ι_out → ℝ}
    (hinv : Linv * L = 1)
    (hLA : L * A = Matrix.diagonal (charEigenvalues lamIn lamOut) * L) :
    A = (inflowAdjointBlock Linv lamIn)ᵀ * inflowBlock L -
      (outflowAdjointBlock Linv lamOut)ᵀ * outflowBlock L := by
  refine normalFlux_decomp ?_
  calc A = (Linv * L) * A := by rw [hinv, Matrix.one_mul]
    _ = Linv * (L * A) := Matrix.mul_assoc Linv L A
    _ = Linv * (Matrix.diagonal (charEigenvalues lamIn lamOut) * L) := by rw [hLA]
    _ = Linv * Matrix.diagonal (charEigenvalues lamIn lamOut) * L :=
      (Matrix.mul_assoc Linv _ L).symm

/-- Symmetric specialization (`Linv = Lᵀ`): `Cbarᵀ = Bᵀ * diag lamIn` and
`Bbarᵀ = -(Cᵀ * diag lamOut)` (lines 567–570). -/
theorem normalFlux_decomp_symm [Fintype ι_in] [Fintype ι_out]
    [DecidableEq ι_in] [DecidableEq ι_out] {n : ℕ}
    (L : Matrix (ι_in ⊕ ι_zero ⊕ ι_out) (Fin n) ℝ) (lamIn : ι_in → ℝ) (lamOut : ι_out → ℝ) :
    (inflowAdjointBlock Lᵀ lamIn)ᵀ = (inflowBlock L)ᵀ * Matrix.diagonal lamIn ∧
      (outflowAdjointBlock Lᵀ lamOut)ᵀ = -((outflowBlock L)ᵀ * Matrix.diagonal lamOut) := by
  constructor
  · rw [inflowAdjointBlock_transpose]; congr 1
  · rw [outflowAdjointBlock_transpose]; congr 2

/-- Boundary inner-product factorization following directly from `eq:Adecomp`:
`dotProduct (A *ᵥ qTilde) (W *ᵥ p) = dotProduct (B *ᵥ qTilde) (Cbar *ᵥ (W *ᵥ p)) -
dotProduct (C *ᵥ qTilde) (Bbar *ᵥ (W *ᵥ p))`. -/
theorem boundary_inner_decomp [Fintype ι_in] [Fintype ι_zero] [Fintype ι_out]
    [DecidableEq ι_in] [DecidableEq ι_zero] [DecidableEq ι_out] {n : ℕ}
    {A W : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (ι_in ⊕ ι_zero ⊕ ι_out) (Fin n) ℝ}
    {Linv : Matrix (Fin n) (ι_in ⊕ ι_zero ⊕ ι_out) ℝ} {lamIn : ι_in → ℝ} {lamOut : ι_out → ℝ}
    (hA : A = Linv * Matrix.diagonal (charEigenvalues lamIn lamOut) * L) (qTilde p : Fin n → ℝ) :
    dotProduct (A.mulVec qTilde) (W.mulVec p) =
      dotProduct ((inflowBlock L).mulVec qTilde)
          ((inflowAdjointBlock Linv lamIn).mulVec (W.mulVec p)) -
        dotProduct ((outflowBlock L).mulVec qTilde)
          ((outflowAdjointBlock Linv lamOut).mulVec (W.mulVec p)) := by
  rw [normalFlux_decomp hA, Matrix.sub_mulVec, sub_dotProduct, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, dotProduct_comm ((inflowAdjointBlock Linv lamIn)ᵀ *ᵥ _),
    dotProduct_comm ((outflowAdjointBlock Linv lamOut)ᵀ *ᵥ _),
    Matrix.dotProduct_transpose_mulVec, Matrix.dotProduct_transpose_mulVec]

/-- Adjoint inflow block `Cbar` in the repaired outward-normal convention (`lamIn < 0`,
`lamOut > 0`), satisfying `Cbarᵀ = -(Linv_in * Matrix.diagonal lamIn)`. -/
@[expose] def inflowAdjointBlockOutflowPos {n : ℕ} (Linv : Matrix (Fin n) (ι_in ⊕ ι_zero ⊕ ι_out) ℝ)
    (lamIn : ι_in → ℝ) : Matrix ι_in (Fin n) ℝ :=
  Matrix.of fun i j ↦ -lamIn i * Linv j (Sum.inl i)
theorem inflowAdjointBlockOutflowPos_def {n : ℕ}
    (Linv : Matrix (Fin n) (ι_in ⊕ ι_zero ⊕ ι_out) ℝ) (lamIn : ι_in → ℝ) :
    inflowAdjointBlockOutflowPos Linv lamIn =
      Matrix.of fun i j ↦ -lamIn i * Linv j (Sum.inl i) := rfl
@[simp, grind =] theorem inflowAdjointBlockOutflowPos_apply {n : ℕ}
    (Linv : Matrix (Fin n) (ι_in ⊕ ι_zero ⊕ ι_out) ℝ) (lamIn : ι_in → ℝ) (i : ι_in) (j : Fin n) :
    inflowAdjointBlockOutflowPos Linv lamIn i j = -lamIn i * Linv j (Sum.inl i) := rfl

/-- Adjoint boundary block `Bbar` in the repaired outward-normal convention (`lamIn < 0`,
`lamOut > 0`), satisfying `Bbarᵀ = Linv_out * Matrix.diagonal lamOut`. -/
@[expose]
def outflowAdjointBlockOutflowPos {n : ℕ} (Linv : Matrix (Fin n) (ι_in ⊕ ι_zero ⊕ ι_out) ℝ)
    (lamOut : ι_out → ℝ) : Matrix ι_out (Fin n) ℝ :=
  Matrix.of fun k j ↦ lamOut k * Linv j (Sum.inr (Sum.inr k))
theorem outflowAdjointBlockOutflowPos_def {n : ℕ}
    (Linv : Matrix (Fin n) (ι_in ⊕ ι_zero ⊕ ι_out) ℝ) (lamOut : ι_out → ℝ) :
    outflowAdjointBlockOutflowPos Linv lamOut =
      Matrix.of fun k j ↦ lamOut k * Linv j (Sum.inr (Sum.inr k)) := rfl
@[simp, grind =] theorem outflowAdjointBlockOutflowPos_apply {n : ℕ}
    (Linv : Matrix (Fin n) (ι_in ⊕ ι_zero ⊕ ι_out) ℝ) (lamOut : ι_out → ℝ)
    (k : ι_out) (j : Fin n) :
    outflowAdjointBlockOutflowPos Linv lamOut k j = lamOut k * Linv j (Sum.inr (Sum.inr k)) := rfl

/-- Matrix form `Cbarᵀ = -(Linv_in * Matrix.diagonal lamIn)` in the outflow-positive
convention. -/
theorem inflowAdjointBlockOutflowPos_transpose [Fintype ι_in] [DecidableEq ι_in] {n : ℕ}
    (Linv : Matrix (Fin n) (ι_in ⊕ ι_zero ⊕ ι_out) ℝ) (lamIn : ι_in → ℝ) :
    (inflowAdjointBlockOutflowPos Linv lamIn)ᵀ =
      -(inflowColBlock Linv * Matrix.diagonal lamIn) := by
  ext j i; simp [Matrix.mul_diagonal, mul_comm]

/-- Matrix form `Bbarᵀ = Linv_out * Matrix.diagonal lamOut` in the outflow-positive
convention. -/
theorem outflowAdjointBlockOutflowPos_transpose [Fintype ι_out] [DecidableEq ι_out] {n : ℕ}
    (Linv : Matrix (Fin n) (ι_in ⊕ ι_zero ⊕ ι_out) ℝ) (lamOut : ι_out → ℝ) :
    (outflowAdjointBlockOutflowPos Linv lamOut)ᵀ =
      outflowColBlock Linv * Matrix.diagonal lamOut := by
  ext j k; simp [Matrix.mul_diagonal, mul_comm]

/-- Repaired normal-flux decomposition (`A = Bbarᵀ * C - Cbarᵀ * B`) when outgoing characteristics
`C` correspond to `lamOut > 0` and incoming characteristics `B` correspond to `lamIn < 0` along the
outward normal. -/
theorem normalFlux_decomp_outflowPos [Fintype ι_in] [Fintype ι_zero] [Fintype ι_out]
    [DecidableEq ι_in] [DecidableEq ι_zero] [DecidableEq ι_out] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (ι_in ⊕ ι_zero ⊕ ι_out) (Fin n) ℝ}
    {Linv : Matrix (Fin n) (ι_in ⊕ ι_zero ⊕ ι_out) ℝ} {lamIn : ι_in → ℝ} {lamOut : ι_out → ℝ}
    (hA : A = Linv * Matrix.diagonal (charEigenvalues lamIn lamOut) * L) :
    A = (outflowAdjointBlockOutflowPos Linv lamOut)ᵀ * outflowBlock L -
      (inflowAdjointBlockOutflowPos Linv lamIn)ᵀ * inflowBlock L := by
  have h1 : (outflowAdjointBlockOutflowPos Linv lamOut)ᵀ =
      -(outflowAdjointBlock Linv lamOut)ᵀ := by ext j k; simp
  have h2 : (inflowAdjointBlockOutflowPos Linv lamIn)ᵀ =
      -(inflowAdjointBlock Linv lamIn)ᵀ := by ext j i; simp
  rw [h1, h2, Matrix.neg_mul, Matrix.neg_mul, neg_sub_neg]
  exact normalFlux_decomp hA

/-- Repaired boundary inner-product factorization matching `eq:compat1`:
`(A *ᵥ qTilde) ⬝ᵥ (W *ᵥ p) = (C *ᵥ qTilde) ⬝ᵥ (Bbar *ᵥ (W *ᵥ p)) -
(B *ᵥ qTilde) ⬝ᵥ (Cbar *ᵥ (W *ᵥ p))`. -/
theorem boundary_inner_decomp_outflowPos [Fintype ι_in] [Fintype ι_zero] [Fintype ι_out]
    [DecidableEq ι_in] [DecidableEq ι_zero] [DecidableEq ι_out] {n : ℕ}
    {A W : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (ι_in ⊕ ι_zero ⊕ ι_out) (Fin n) ℝ}
    {Linv : Matrix (Fin n) (ι_in ⊕ ι_zero ⊕ ι_out) ℝ} {lamIn : ι_in → ℝ} {lamOut : ι_out → ℝ}
    (hA : A = Linv * Matrix.diagonal (charEigenvalues lamIn lamOut) * L) (qTilde p : Fin n → ℝ) :
    dotProduct (A.mulVec qTilde) (W.mulVec p) =
      dotProduct ((outflowBlock L).mulVec qTilde)
          ((outflowAdjointBlockOutflowPos Linv lamOut).mulVec (W.mulVec p)) -
        dotProduct ((inflowBlock L).mulVec qTilde)
          ((inflowAdjointBlockOutflowPos Linv lamIn).mulVec (W.mulVec p)) := by
  rw [normalFlux_decomp_outflowPos hA, Matrix.sub_mulVec, sub_dotProduct, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, dotProduct_comm ((outflowAdjointBlockOutflowPos Linv lamOut)ᵀ *ᵥ _),
    dotProduct_comm ((inflowAdjointBlockOutflowPos Linv lamIn)ᵀ *ᵥ _),
    Matrix.dotProduct_transpose_mulVec, Matrix.dotProduct_transpose_mulVec]

/-- Derivation of the adjoint boundary condition `eq:adjhyper2` (`Bbar *ᵥ (W *ᵥ p) = -j'_Γ`) in
the repaired outflow-positive convention whenever `L * Linv = 1` and boundary variations vanish
for all `qTilde` satisfying the homogeneous inflow condition `B *ᵥ qTilde = 0`. -/
theorem adjointBoundary_eq_neg_of_stationarity_outflowPos
    [Fintype ι_in] [Fintype ι_zero] [Fintype ι_out]
    [DecidableEq ι_in] [DecidableEq ι_zero] [DecidableEq ι_out] {n : ℕ}
    {A W : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (ι_in ⊕ ι_zero ⊕ ι_out) (Fin n) ℝ}
    {Linv : Matrix (Fin n) (ι_in ⊕ ι_zero ⊕ ι_out) ℝ} {lamIn : ι_in → ℝ} {lamOut : ι_out → ℝ}
    {p : Fin n → ℝ} {jPrimeGamma : ι_out → ℝ}
    (hinv : L * Linv = 1) (hA : A = Linv * Matrix.diagonal (charEigenvalues lamIn lamOut) * L)
    (hstat : ∀ qTilde : Fin n → ℝ, (inflowBlock L).mulVec qTilde = 0 →
      dotProduct jPrimeGamma ((outflowBlock L).mulVec qTilde) +
        dotProduct (A.mulVec qTilde) (W.mulVec p) = 0) :
    (outflowAdjointBlockOutflowPos Linv lamOut).mulVec (W.mulVec p) = -jPrimeGamma := by
  ext k
  let v : ι_out → ℝ := Pi.single k (1 : ℝ)
  let qTilde : Fin n → ℝ := (outflowColBlock Linv).mulVec v
  have hSumSingle : ∀ (f : ι_out → ℝ), ∑ k' : ι_out, f k' * v k' = f k := fun f ↦ by
    rw [Finset.sum_eq_single k (fun k' _ hne ↦ by simp [v, Pi.single_eq_of_ne hne])
      (fun h ↦ (h (Finset.mem_univ k)).elim)]
    simp [v]
  have hB : (inflowBlock L).mulVec qTilde = 0 := by
    ext i
    have hEntry : (L * Linv) (Sum.inl i) (Sum.inr (Sum.inr k)) = 0 := by rw [hinv]; simp
    simp only [qTilde, Matrix.mulVec, dotProduct, inflowBlock_apply, outflowColBlock_apply,
      Pi.zero_apply]
    simp_rw [hSumSingle]
    simpa [Matrix.mul_apply] using hEntry
  have hC : (outflowBlock L).mulVec qTilde = v := by
    ext k'
    have hEntry : (L * Linv) (Sum.inr (Sum.inr k')) (Sum.inr (Sum.inr k)) =
        if k' = k then 1 else 0 := by rw [hinv]; simp [Matrix.one_apply]
    simp only [qTilde, Matrix.mulVec, dotProduct, outflowBlock_apply, outflowColBlock_apply]
    simp_rw [hSumSingle]
    change (L * Linv) (Sum.inr (Sum.inr k')) (Sum.inr (Sum.inr k)) = v k'
    rw [hEntry]
    simp [v, Pi.single_apply, eq_comm]
  have hs := hstat qTilde hB
  rw [boundary_inner_decomp_outflowPos hA qTilde p, hB, hC, zero_dotProduct, sub_zero] at hs
  have hv1 : dotProduct jPrimeGamma v = jPrimeGamma k := by simpa [dotProduct] using hSumSingle _
  have hv2 : dotProduct v ((outflowAdjointBlockOutflowPos Linv lamOut).mulVec (W.mulVec p)) =
      (outflowAdjointBlockOutflowPos Linv lamOut).mulVec (W.mulVec p) k := by
    rw [dotProduct_comm]; exact hSumSingle _
  rw [hv1, hv2] at hs
  simp only [Pi.neg_apply]
  linarith

private lemma ortho2x2_mul_transpose {L : Matrix (Fin 1 ⊕ Fin 0 ⊕ Fin 1) (Fin 2) ℝ}
    (h00 : L (Sum.inl 0) 0 ^ 2 + L (Sum.inl 0) 1 ^ 2 = 1)
    (h01 : L (Sum.inl 0) 0 * L (Sum.inr (Sum.inr 0)) 0 +
      L (Sum.inl 0) 1 * L (Sum.inr (Sum.inr 0)) 1 = 0)
    (h11 : L (Sum.inr (Sum.inr 0)) 0 ^ 2 + L (Sum.inr (Sum.inr 0)) 1 ^ 2 = 1) :
    L * Lᵀ = 1 := by
  ext i j
  rcases i with i | (e | i) <;> rcases j with j | (e' | j)
  · fin_cases i; fin_cases j; simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using h00
  · exact e'.elim0
  · fin_cases i; fin_cases j; simpa [Matrix.mul_apply, Fin.sum_univ_two] using h01
  · exact e.elim0
  · exact e.elim0
  · exact e.elim0
  · fin_cases i; fin_cases j; simpa [Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using h01
  · exact e'.elim0
  · fin_cases i; fin_cases j; simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using h11

/-- Concrete `2 × 2` symmetric hyperbolic counterexample demonstrating the sign discrepancy
between `eq:Adecomp` (L564) and `eq:compat1` (L665–667): with `A = diag(1, -1)`, `W = I`,
`L = I` (`B = [1, 0]` for `lamIn = 1`, `C = [0, 1]` for `lamOut = -1`), and `qTilde = p = (0, 1)`,
`(A *ᵥ qTilde) ⬝ᵥ (W *ᵥ p) = -1 ≠ 1 =
(C *ᵥ qTilde) ⬝ᵥ (Bbar *ᵥ (W *ᵥ p)) - (B *ᵥ qTilde) ⬝ᵥ (Cbar *ᵥ (W *ᵥ p))`. -/
theorem eq_compat1_sign_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
    let W : Matrix (Fin 2) (Fin 2) ℝ := 1
    let L : Matrix (Fin 1 ⊕ Fin 0 ⊕ Fin 1) (Fin 2) ℝ :=
      Matrix.of fun r c ↦ match r with
        | Sum.inl _ => if c = 0 then 1 else 0
        | Sum.inr (Sum.inl e) => e.elim0
        | Sum.inr (Sum.inr _) => if c = 1 then 1 else 0
    let Linv : Matrix (Fin 2) (Fin 1 ⊕ Fin 0 ⊕ Fin 1) ℝ := Lᵀ
    let lamIn : Fin 1 → ℝ := fun _ ↦ 1
    let lamOut : Fin 1 → ℝ := fun _ ↦ -1
    let qTilde : Fin 2 → ℝ := ![0, 1]
    let p : Fin 2 → ℝ := ![0, 1]
    A.IsSymm ∧ Linv * L = 1 ∧ L * Linv = 1 ∧
      A = Linv * Matrix.diagonal (charEigenvalues lamIn lamOut) * L ∧
      dotProduct (A.mulVec qTilde) (W.mulVec p) = -1 ∧
      dotProduct ((outflowBlock L).mulVec qTilde)
          ((outflowAdjointBlock Linv lamOut).mulVec (W.mulVec p)) -
        dotProduct ((inflowBlock L).mulVec qTilde)
          ((inflowAdjointBlock Linv lamIn).mulVec (W.mulVec p)) = 1 ∧
      dotProduct (A.mulVec qTilde) (W.mulVec p) ≠
        dotProduct ((outflowBlock L).mulVec qTilde)
            ((outflowAdjointBlock Linv lamOut).mulVec (W.mulVec p)) -
          dotProduct ((inflowBlock L).mulVec qTilde)
            ((inflowAdjointBlock Linv lamIn).mulVec (W.mulVec p)) := by
  intro A W L Linv lamIn lamOut qTilde p
  have hSymm : A.IsSymm := Matrix.isSymm_diagonal _
  have hLinvL : Linv * L = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Linv, L, Matrix.mul_apply, Fintype.sum_sum_type]
  have hLLinv : L * Linv = 1 := ortho2x2_mul_transpose (by simp [L]) (by simp [L]) (by simp [L])
  have hDecomp : A = Linv * Matrix.diagonal (charEigenvalues lamIn lamOut) * L := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, L, Linv, lamIn, lamOut, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.diagonal_apply]
  have hLHS : dotProduct (A.mulVec qTilde) (W.mulVec p) = -1 := by
    simp [A, W, qTilde, p, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hRHS : dotProduct ((outflowBlock L).mulVec qTilde)
        ((outflowAdjointBlock Linv lamOut).mulVec (W.mulVec p)) -
      dotProduct ((inflowBlock L).mulVec qTilde)
        ((inflowAdjointBlock Linv lamIn).mulVec (W.mulVec p)) = 1 := by
    simp [L, Linv, lamIn, lamOut, W, qTilde, p, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  refine ⟨hSymm, hLinvL, hLLinv, hDecomp, hLHS, hRHS, ?_⟩
  rw [hLHS, hRHS]; norm_num

end CharacteristicDecomposition

section CostFunctionals

/-- One-dimensional cost functional `Jtilde(c, q)` over spatial domain `(x_l, x_r)` and time
interval `(0, T)` (`eq:Jcost`). -/
@[expose] noncomputable def costFunctional1D {n m_l m_r : ℕ} (x_l x_r T : ℝ)
    (jOmega : (Fin n → ℝ) → ℝ) (jGammaL : (Fin m_l → ℝ) → ℝ) (jGammaR : (Fin m_r → ℝ) → ℝ)
    (jT : (Fin n → ℝ) → ℝ) (C_l : Matrix (Fin m_l) (Fin n) ℝ)
    (C_r : Matrix (Fin m_r) (Fin n) ℝ) (q : ℝ → ℝ → Fin n → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, ∫ x in x_l..x_r, jOmega (q x t)) +
    (∫ t in (0 : ℝ)..T, jGammaL (C_l.mulVec (q x_l t)) + jGammaR (C_r.mulVec (q x_r t))) +
    (∫ x in x_l..x_r, jT (q x T))
theorem costFunctional1D_def {n m_l m_r : ℕ} (x_l x_r T : ℝ)
    (jOmega : (Fin n → ℝ) → ℝ) (jGammaL : (Fin m_l → ℝ) → ℝ) (jGammaR : (Fin m_r → ℝ) → ℝ)
    (jT : (Fin n → ℝ) → ℝ) (C_l : Matrix (Fin m_l) (Fin n) ℝ)
    (C_r : Matrix (Fin m_r) (Fin n) ℝ) (q : ℝ → ℝ → Fin n → ℝ) :
    costFunctional1D x_l x_r T jOmega jGammaL jGammaR jT C_l C_r q =
      (∫ t in (0 : ℝ)..T, ∫ x in x_l..x_r, jOmega (q x t)) +
        (∫ t in (0 : ℝ)..T, jGammaL (C_l.mulVec (q x_l t)) + jGammaR (C_r.mulVec (q x_r t))) +
        (∫ x in x_l..x_r, jT (q x T)) := rfl

/-- Linearization `Jtilde_q(c, q)(qTilde)` of the 1D cost functional in direction `qTilde`
(`eq:Jcostlin`). -/
@[expose] noncomputable def costFunctional1DLinearization {n m_l m_r : ℕ} (x_l x_r T : ℝ)
    (jPrimeOmega : (Fin n → ℝ) → Fin n → ℝ) (jPrimeGammaL : (Fin m_l → ℝ) → Fin m_l → ℝ)
    (jPrimeGammaR : (Fin m_r → ℝ) → Fin m_r → ℝ) (jPrimeT : (Fin n → ℝ) → Fin n → ℝ)
    (C_l : Matrix (Fin m_l) (Fin n) ℝ) (C_r : Matrix (Fin m_r) (Fin n) ℝ)
    (q qTilde : ℝ → ℝ → Fin n → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, ∫ x in x_l..x_r, dotProduct (jPrimeOmega (q x t)) (qTilde x t)) +
    (∫ t in (0 : ℝ)..T,
      dotProduct (jPrimeGammaL (C_l.mulVec (q x_l t))) (C_l.mulVec (qTilde x_l t)) +
        dotProduct (jPrimeGammaR (C_r.mulVec (q x_r t))) (C_r.mulVec (qTilde x_r t))) +
    (∫ x in x_l..x_r, dotProduct (jPrimeT (q x T)) (qTilde x T))
theorem costFunctional1DLinearization_def {n m_l m_r : ℕ} (x_l x_r T : ℝ)
    (jPrimeOmega : (Fin n → ℝ) → Fin n → ℝ) (jPrimeGammaL : (Fin m_l → ℝ) → Fin m_l → ℝ)
    (jPrimeGammaR : (Fin m_r → ℝ) → Fin m_r → ℝ) (jPrimeT : (Fin n → ℝ) → Fin n → ℝ)
    (C_l : Matrix (Fin m_l) (Fin n) ℝ) (C_r : Matrix (Fin m_r) (Fin n) ℝ)
    (q qTilde : ℝ → ℝ → Fin n → ℝ) :
    costFunctional1DLinearization x_l x_r T jPrimeOmega jPrimeGammaL jPrimeGammaR jPrimeT
        C_l C_r q qTilde =
      (∫ t in (0 : ℝ)..T, ∫ x in x_l..x_r, dotProduct (jPrimeOmega (q x t)) (qTilde x t)) +
        (∫ t in (0 : ℝ)..T,
          dotProduct (jPrimeGammaL (C_l.mulVec (q x_l t))) (C_l.mulVec (qTilde x_l t)) +
            dotProduct (jPrimeGammaR (C_r.mulVec (q x_r t))) (C_r.mulVec (qTilde x_r t))) +
        (∫ x in x_l..x_r, dotProduct (jPrimeT (q x T)) (qTilde x T)) := rfl

end CostFunctionals

/-! ### Section 2.3: Formal Lagrangian and Continuous Adjoint Calculus -/

section AbstractLagrangian

/-- Formal Lagrangian `L(c, q, p) = Jtilde(c, q) + R(c, q, p)` (`eq:L`). -/
@[expose] def abstractLagrangian {U Q P : Type*} (Jtilde : U × Q → ℝ)
    (R : U × Q → P → ℝ) (c : U) (q : Q) (p : P) : ℝ := Jtilde (c, q) + R (c, q) p
theorem abstractLagrangian_def {U Q P : Type*} (Jtilde : U × Q → ℝ)
    (R : U × Q → P → ℝ) (c : U) (q : Q) (p : P) :
    abstractLagrangian Jtilde R c q p = Jtilde (c, q) + R (c, q) p := rfl
@[simp, grind =] theorem abstractLagrangian_apply {U Q P : Type*} (Jtilde : U × Q → ℝ)
    (R : U × Q → P → ℝ) (c : U) (q : Q) (p : P) :
    abstractLagrangian Jtilde R c q p = Jtilde (c, q) + R (c, q) p := rfl

/-- Abstract reduced-gradient / Lagrangian adjoint theorem (`eq:P`, `eq:L`, `eq:Jgrad`):
if `S : U → Q` solves `R (c', S c') p' = 0` for all `c', p'`, `S` has Fréchet derivative `S'`
at `c`, `L(·, ·, p)` has Fréchet derivative `(Lc, Lq)` at `(c, S c)`, and the adjoint equation
`Lq = 0` holds, then the reduced cost `c' ↦ Jtilde (c', S c')` has Fréchet derivative `Lc` at
`c`. -/
theorem hasFDerivAt_reducedCost_of_adjoint
    {U Q P : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {Jtilde : U × Q → ℝ} {R : U × Q → P → ℝ} {S : U → Q}
    {c : U} {p : P} {S' : U →L[ℝ] Q} {Lc : U →L[ℝ] ℝ} {Lq : Q →L[ℝ] ℝ}
    (hsol : ∀ c' p', R (c', S c') p' = 0) (hS : HasFDerivAt S S' c)
    (hL : HasFDerivAt (fun x : U × Q ↦ abstractLagrangian Jtilde R x.1 x.2 p)
      (Lc.coprod Lq) (c, S c))
    (hadj : Lq = 0) :
    HasFDerivAt (fun c' ↦ Jtilde (c', S c')) Lc c := by
  have hPair : HasFDerivAt (fun c' : U ↦ (c', S c'))
      ((ContinuousLinearMap.id ℝ U).prod S') c := (hasFDerivAt_id c).prodMk hS
  have hComp : HasFDerivAt ((fun x : U × Q ↦ abstractLagrangian Jtilde R x.1 x.2 p) ∘
        (fun c' : U ↦ (c', S c')))
      ((Lc.coprod Lq).comp ((ContinuousLinearMap.id ℝ U).prod S')) c := hL.comp c hPair
  have hEqFun : ((fun x : U × Q ↦ abstractLagrangian Jtilde R x.1 x.2 p) ∘
        (fun c' : U ↦ (c', S c'))) = (fun c' ↦ Jtilde (c', S c')) := by
    ext c'; simp [abstractLagrangian_apply, hsol c' p]
  have hEqCLM : ((Lc.coprod Lq).comp ((ContinuousLinearMap.id ℝ U).prod S')) = Lc := by
    ext u; simp [hadj]
  rwa [hEqFun, hEqCLM] at hComp

/-- Split-derivative variant of `hasFDerivAt_reducedCost_of_adjoint`: when `Jtilde` has Fréchet
derivative `(Jc, Jq)` and `x ↦ R x p` has Fréchet derivative `(Rc, Rq)` at `(c, S c)`, the
adjoint equation `Jq + Rq = 0` yields `HasFDerivAt (fun c' ↦ Jtilde (c', S c')) (Jc + Rc) c`. -/
theorem hasFDerivAt_reducedCost_of_split_adjoint
    {U Q P : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {Jtilde : U × Q → ℝ} {R : U × Q → P → ℝ} {S : U → Q}
    {c : U} {p : P} {S' : U →L[ℝ] Q} {Jc Rc : U →L[ℝ] ℝ} {Jq Rq : Q →L[ℝ] ℝ}
    (hsol : ∀ c' p', R (c', S c') p' = 0) (hS : HasFDerivAt S S' c)
    (hJ : HasFDerivAt Jtilde (Jc.coprod Jq) (c, S c))
    (hR : HasFDerivAt (fun x : U × Q ↦ R x p) (Rc.coprod Rq) (c, S c))
    (hadj : Jq + Rq = 0) :
    HasFDerivAt (fun c' ↦ Jtilde (c', S c')) (Jc + Rc) c := by
  refine hasFDerivAt_reducedCost_of_adjoint (p := p) hsol hS ?_ hadj
  have hAdd := hJ.add hR
  rw [← ContinuousLinearMap.coprod_add] at hAdd
  exact hAdd

/-- Recovering the state equation from stationarity of `L` with respect to `p` (lines 640–642):
if `p' ↦ R (c, q) p'` is a continuous linear functional and the Fréchet derivative of
`p' ↦ abstractLagrangian Jtilde (fun x p'' ↦ R x p'') c q p'` vanishes at `p`, then
`R (c, q) = 0`. -/
theorem eq_zero_of_hasFDerivAt_lagrangian_adjoint
    {U Q P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {Jtilde : U × Q → ℝ} {R : U × Q → P →L[ℝ] ℝ} {c : U} {q : Q} {p : P}
    (hLp : HasFDerivAt
      (fun p' : P ↦ abstractLagrangian Jtilde (fun x p'' ↦ R x p'') c q p')
      (0 : P →L[ℝ] ℝ) p) :
    R (c, q) = 0 := by
  have hConst : HasFDerivAt (fun _ : P ↦ Jtilde (c, q)) (0 : P →L[ℝ] ℝ) p :=
    hasFDerivAt_const (𝕜 := ℝ) (Jtilde (c, q)) p
  have hDeriv : HasFDerivAt
      (fun p' : P ↦ abstractLagrangian Jtilde (fun x p'' ↦ R x p'') c q p') (R (c, q)) p := by
    simpa [abstractLagrangian_apply] using hConst.fun_add (R (c, q)).hasFDerivAt
  exact hDeriv.unique hLp

end AbstractLagrangian

section VectorIBP

/-- Helper integration by parts for componentwise `dotProduct (u' x) (v x)` on `a..b`. -/
private lemma intervalIntegral_dotProduct_ibp {n : ℕ} {a b : ℝ} {u u' v v' : ℝ → Fin n → ℝ}
    (hu : ∀ x ∈ Set.uIcc a b, ∀ i : Fin n, HasDerivAt (fun y ↦ u y i) (u' x i) x)
    (hv : ∀ x ∈ Set.uIcc a b, ∀ i : Fin n, HasDerivAt (fun y ↦ v y i) (v' x i) x)
    (hu' : ∀ i : Fin n, IntervalIntegrable (fun x ↦ u' x i) MeasureTheory.volume a b)
    (hv' : ∀ i : Fin n, IntervalIntegrable (fun x ↦ v' x i) MeasureTheory.volume a b) :
    ∫ x in a..b, dotProduct (u' x) (v x) =
      dotProduct (u b) (v b) - dotProduct (u a) (v a) -
        ∫ x in a..b, dotProduct (u x) (v' x) := by
  have hContU : ∀ i : Fin n, ContinuousOn (fun x ↦ u x i) (Set.uIcc a b) :=
    fun i x hx ↦ (hu x hx i).continuousAt.continuousWithinAt
  have hContV : ∀ i : Fin n, ContinuousOn (fun x ↦ v x i) (Set.uIcc a b) :=
    fun i x hx ↦ (hv x hx i).continuousAt.continuousWithinAt
  have hLHS : ∫ x in a..b, dotProduct (u' x) (v x) =
      ∑ i : Fin n, ∫ x in a..b, u' x i * v x i := by
    simp only [dotProduct]
    exact intervalIntegral.integral_finsetSum fun i _ ↦ (hu' i).mul_continuousOn (hContV i)
  have hRHS : ∫ x in a..b, dotProduct (u x) (v' x) =
      ∑ i : Fin n, ∫ x in a..b, u x i * v' x i := by
    simp only [dotProduct]
    exact intervalIntegral.integral_finsetSum fun i _ ↦ (hv' i).continuousOn_mul (hContU i)
  rw [hLHS, hRHS]
  have hTerm : ∀ i : Fin n, ∫ x in a..b, u' x i * v x i =
      (u b i * v b i - u a i * v a i) - ∫ x in a..b, u x i * v' x i := fun i ↦ by
    linarith [intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x hx ↦ hu x hx i) (fun x hx ↦ hv x hx i) (hu' i) (hv' i)]
  simp_rw [hTerm, Finset.sum_sub_distrib, dotProduct]

/-- Temporal integration by parts for symmetric matrix-weighted inner products on `[0, T]`:
`∫ t in 0..T, (q' t) ⬝ᵥ (W *ᵥ p t) = (q T) ⬝ᵥ (W *ᵥ p T) - (q 0) ⬝ᵥ (W *ᵥ p 0) -
∫ t in 0..T, (p' t) ⬝ᵥ (W *ᵥ q t)`. -/
theorem intervalIntegral_dotProduct_mulVec_ibp {n : ℕ} {T : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm) {q q' p p' : ℝ → Fin n → ℝ}
    (hq : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i : Fin n, HasDerivAt (fun s ↦ q s i) (q' t i) t)
    (hp : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i : Fin n, HasDerivAt (fun s ↦ p s i) (p' t i) t)
    (hq' : ∀ i : Fin n, IntervalIntegrable (fun t ↦ q' t i) MeasureTheory.volume 0 T)
    (hp' : ∀ i : Fin n, IntervalIntegrable (fun t ↦ p' t i) MeasureTheory.volume 0 T) :
    ∫ t in (0 : ℝ)..T, dotProduct (q' t) (W.mulVec (p t)) =
      dotProduct (q T) (W.mulVec (p T)) - dotProduct (q 0) (W.mulVec (p 0)) -
        ∫ t in (0 : ℝ)..T, dotProduct (p' t) (W.mulVec (q t)) := by
  have hWp : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i : Fin n,
      HasDerivAt (fun s ↦ W.mulVec (p s) i) (W.mulVec (p' t) i) t := fun t ht i ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact HasDerivAt.fun_sum fun j _ ↦ (hp t ht j).const_mul (W i j)
  have hWp' : ∀ i : Fin n,
      IntervalIntegrable (fun t ↦ W.mulVec (p' t) i) MeasureTheory.volume 0 T := fun i ↦ by
    have hEq : (fun t ↦ W.mulVec (p' t) i) = ∑ j : Fin n, fun t ↦ W i j * p' t j := by
      ext t; simp [Matrix.mulVec, dotProduct]
    rw [hEq]
    exact IntervalIntegrable.sum (Finset.univ : Finset (Fin n))
      fun j _ ↦ (hp' j).const_mul (W i j)
  rw [intervalIntegral_dotProduct_ibp hq hWp hq' hWp']
  congr 1
  exact intervalIntegral.integral_congr fun t _ ↦ hW.dotProduct_mulVec_comm

/-- Spatial integration by parts for the 1D hyperbolic flux divergence on `x_l..x_r`:
`∫ x in x_l..x_r, (Aq' x) ⬝ᵥ (W x *ᵥ p x) = (A x_r *ᵥ q x_r) ⬝ᵥ (W x_r *ᵥ p x_r) -
(A x_l *ᵥ q x_l) ⬝ᵥ (W x_l *ᵥ p x_l) - ∫ x in x_l..x_r, (q x) ⬝ᵥ ((A x)ᵀ *ᵥ Wp' x)`,
producing the continuous adjoint flux operator `F⋆ = Aᵀ` (`eq:adjhyper1`). -/
theorem intervalIntegral_flux_div_ibp {n : ℕ} {x_l x_r : ℝ}
    {A W : ℝ → Matrix (Fin n) (Fin n) ℝ} {q Aq' p Wp' : ℝ → Fin n → ℝ}
    (hAq : ∀ x ∈ Set.uIcc x_l x_r, ∀ i : Fin n,
      HasDerivAt (fun y ↦ ((A y).mulVec (q y)) i) (Aq' x i) x)
    (hWp : ∀ x ∈ Set.uIcc x_l x_r, ∀ i : Fin n,
      HasDerivAt (fun y ↦ ((W y).mulVec (p y)) i) (Wp' x i) x)
    (hAq' : ∀ i : Fin n, IntervalIntegrable (fun x ↦ Aq' x i) MeasureTheory.volume x_l x_r)
    (hWp' : ∀ i : Fin n, IntervalIntegrable (fun x ↦ Wp' x i) MeasureTheory.volume x_l x_r) :
    ∫ x in x_l..x_r, dotProduct (Aq' x) ((W x).mulVec (p x)) =
      dotProduct ((A x_r).mulVec (q x_r)) ((W x_r).mulVec (p x_r)) -
        dotProduct ((A x_l).mulVec (q x_l)) ((W x_l).mulVec (p x_l)) -
        ∫ x in x_l..x_r, dotProduct (q x) ((A x)ᵀ.mulVec (Wp' x)) := by
  rw [intervalIntegral_dotProduct_ibp hAq hWp hAq' hWp']
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [dotProduct_comm ((A x).mulVec (q x)) (Wp' x), Matrix.dotProduct_transpose_mulVec]

/-- Product rule helper for `HasDerivAt` of a spatially varying matrix-vector product
`x ↦ ((A x).mulVec (q x)) i`. -/
theorem hasDerivAt_mulVec {n : ℕ} {A A' : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {q q' : ℝ → Fin n → ℝ} {x : ℝ}
    (hA : ∀ i j : Fin n, HasDerivAt (fun y ↦ A y i j) (A' x i j) x)
    (hq : ∀ j : Fin n, HasDerivAt (fun y ↦ q y j) (q' x j) x) (i : Fin n) :
    HasDerivAt (fun y ↦ ((A y).mulVec (q y)) i)
      (((A' x).mulVec (q x) + (A x).mulVec (q' x)) i) x := by
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, ← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  simpa only [add_mul] using (hA i j).fun_mul (hq j)

end VectorIBP

end Papers.arxiv_1311_6900.Hyperbolic
