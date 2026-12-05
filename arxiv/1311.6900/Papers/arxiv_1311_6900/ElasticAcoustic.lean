module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Coupled Elastic-Acoustic Wave Equation: Tensor Algebra, DG Fluxes, and Adjoint Duality

Formalization of the constitutive laws, interface operators, forward upwind fluxes, adjoint
downwind fluxes, interior-face forward-to-adjoint duality, and boundary traction conditions from
Section 3.4 (lines 1670–1884) of Lucas C. Wilcox, Georg Stadler,
Tan Bui-Thanh, and Omar Ghattas, *Discretely exact derivatives for hyperbolic PDE-constrained
optimization problems discretized by the discontinuous Galerkin method* (`arXiv:1311.6900v1`,
`dggradient_clean.tex`; public domain dedication
`http://creativecommons.org/licenses/publicdomain/`).

All results are proven under standard Lean axioms. The discrete wave-speed gradients (`g_p`, `g_s`)
and Section 4 numerical benchmarks are formalized in
`Papers.«arxiv-1311.6900».ElasticAcousticGradient`.

## Main declarations

- **3D tensor algebra & Hooke law (§3.4, L1697–1795)**: `symPart`, `outerVec3`, `matVec3`,
  `frobInner`, `cross3`, `tangentialProj`, `isotropicConstitutive`, `primaryWaveSpeed`,
  `secondaryWaveSpeed`, `lameLambda`, `lameMu`, `waveConstitutive`,
  `frobInner_isotropicConstitutive_symm`, `primaryWaveSpeed_lame`, `secondaryWaveSpeed_lame`,
  `isotropicConstitutive_waveSpeed_deriv_cp`, `isotropicConstitutive_waveSpeed_deriv_cs`.
- **Interface operators, forward/adjoint fluxes, & BCs (L1758–1884)**: `jumpScalar3`,
  `diffScalar`, `jumpVec3`, `diffVec3`, `meanVec3`, `jumpTensor3`, `k0`, `k1`,
  `eaForwardVelFlux`, `eaForwardStressFlux`, `eaForwardBoundaryTerm`, `eaAdjVelFlux`,
  `eaAdjStressFlux`, `eaAdjBoundaryTerm`, `eaAdjVelFluxSub`, `eaAdjStressFluxSub`,
  `eaForwardExteriorTraction`, `eaAdjExteriorTraction`, `ea_interior_face_duality`,
  `ea_adjVelFlux_sub`, `ea_adjVelFlux_sub_frobInner_acoustic`, `ea_adjStressFlux_sub`,
  `eaForwardExteriorTraction_jump_eq_zero`, `eaForwardExteriorTraction_zero_eq_adj`.

## Source correspondence & notes

- `dggradient_clean.tex` (L1670–1884):
  - Line 1801 writes `if μ⁺ = 0` while line 1805 sets `μ⁺ = μ⁻`, making `μ⁺ = 0` and `μ⁻ = 0`
    (`c_s = 0`) identical.
  - Lines 1861–1864 (`sym(n⁻ ⊗ (w_h^† - w_h⁻))`) hold literally on elastic sides (`c_s⁻ ≠ 0`,
    `ea_adjVelFlux_sub`) and upon contraction with `C⁻ Ẽ_h⁻` on acoustic sides (`c_s⁻ = 0`,
    `ea_adjVelFlux_sub_frobInner_acoustic`); the traction counterpart holds on all sides
    (`ea_adjStressFlux_sub`).
  - Line 1832 in Eq. (52) prints a comma and omits the derivative prime on
    `j_Ω(v_h)` (`j'_Ω(v_h)`). -/

public section

namespace Papers.arxiv_1311_6900.ElasticAcoustic

open scoped BigOperators Matrix RealInnerProductSpace

/-! ### 1. Three-Dimensional Tensor Algebra and Isotropic Constitutive Relation -/

section TensorAlgebra

/-- Symmetric part `sym(A) = (1 / 2) • (A + Aᵀ)` of a `3 × 3` real tensor (line 1749). -/
@[expose] noncomputable def symPart (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • (A + Aᵀ)
theorem symPart_def (A : Matrix (Fin 3) (Fin 3) ℝ) : symPart A = (1 / 2 : ℝ) • (A + Aᵀ) := rfl
@[simp, grind =] theorem symPart_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    symPart A i j = (1 / 2 : ℝ) * (A i j + A j i) := by simp [symPart_def]
@[simp] theorem symPart_add (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    symPart (A + B) = symPart A + symPart B := by
  ext i j; simp only [symPart_apply, Matrix.add_apply]; ring
@[simp] theorem symPart_sub (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    symPart (A - B) = symPart A - symPart B := by
  ext i j; simp only [symPart_apply, Matrix.sub_apply]; ring
@[simp] theorem symPart_smul (c : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    symPart (c • A) = c • symPart A := by
  ext i j; simp only [symPart_apply, Matrix.smul_apply, smul_eq_mul]; ring
theorem symPart_eq_self {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.IsSymm) : symPart S = S := by
  ext i j
  have hij : S j i = S i j := by simpa [Matrix.transpose_apply] using congrFun (congrFun hS i) j
  simp [hij]; ring

/-- Dyadic outer product `a ⊗ b` of two vectors in `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] def outerVec3 (a b : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ a i * b j
@[simp, grind =] theorem outerVec3_apply (a b : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    outerVec3 a b i j = a i * b j := rfl
theorem outerVec3_add_right (a b₁ b₂ : EuclideanSpace ℝ (Fin 3)) :
    outerVec3 a (b₁ + b₂) = outerVec3 a b₁ + outerVec3 a b₂ := by ext i j; simp [mul_add]
theorem outerVec3_sub_right (a b₁ b₂ : EuclideanSpace ℝ (Fin 3)) :
    outerVec3 a (b₁ - b₂) = outerVec3 a b₁ - outerVec3 a b₂ := by ext i j; simp [mul_sub]
theorem outerVec3_smul_right (c : ℝ) (a b : EuclideanSpace ℝ (Fin 3)) :
    outerVec3 a (c • b) = c • outerVec3 a b := by
  ext i j; simp only [outerVec3_apply, PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply]; ring
@[simp] theorem outerVec3_transpose (a b : EuclideanSpace ℝ (Fin 3)) :
    (outerVec3 a b)ᵀ = outerVec3 b a := by ext i j; simp [mul_comm]
@[simp] theorem symPart_outerVec3_self (n : EuclideanSpace ℝ (Fin 3)) :
    symPart (outerVec3 n n) = outerVec3 n n := symPart_eq_self (outerVec3_transpose n n)

/-- Embedding of `A *ᵥ v` into `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] def matVec3 (A : Matrix (Fin 3) (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (A.mulVec v.ofLp)
@[simp, grind =] theorem matVec3_apply (A : Matrix (Fin 3) (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : matVec3 A v i = ∑ j : Fin 3, A i j * v j := rfl
@[simp] theorem matVec3_zero_left (v : EuclideanSpace ℝ (Fin 3)) : matVec3 0 v = 0 := by ext i; simp
@[simp] theorem matVec3_one (v : EuclideanSpace ℝ (Fin 3)) : matVec3 1 v = v := by
  ext i; simp [Matrix.one_apply]
@[simp] theorem matVec3_neg_right (A : Matrix (Fin 3) (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    matVec3 A (-v) = -matVec3 A v := by ext i; simp [Finset.sum_neg_distrib]
theorem matVec3_add_left (A B : Matrix (Fin 3) (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    matVec3 (A + B) v = matVec3 A v + matVec3 B v := by
  ext i; simp [add_mul, Finset.sum_add_distrib]
theorem matVec3_sub_left (A B : Matrix (Fin 3) (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    matVec3 (A - B) v = matVec3 A v - matVec3 B v := by
  ext i; simp [sub_mul, Finset.sum_sub_distrib]
theorem matVec3_smul_left (c : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    matVec3 (c • A) v = c • matVec3 A v := by ext i; simp [mul_assoc, Finset.mul_sum]

/-- Frobenius inner product `A : B = ∑ i j, A i j * B i j` (line 1740). -/
@[expose]
def frobInner (A B : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, A i j * B i j
theorem frobInner_def (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    frobInner A B = ∑ i : Fin 3, ∑ j : Fin 3, A i j * B i j := rfl
theorem frobInner_comm (A B : Matrix (Fin 3) (Fin 3) ℝ) : frobInner A B = frobInner B A := by
  simp only [frobInner_def]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
theorem frobInner_add_left (A₁ A₂ B : Matrix (Fin 3) (Fin 3) ℝ) :
    frobInner (A₁ + A₂) B = frobInner A₁ B + frobInner A₂ B := by
  simp only [frobInner_def, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
theorem frobInner_add_right (A B₁ B₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    frobInner A (B₁ + B₂) = frobInner A B₁ + frobInner A B₂ := by
  simp only [frobInner_def, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
theorem frobInner_sub_left (A₁ A₂ B : Matrix (Fin 3) (Fin 3) ℝ) :
    frobInner (A₁ - A₂) B = frobInner A₁ B - frobInner A₂ B := by
  simp only [frobInner_def, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
theorem frobInner_smul_left (c : ℝ) (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    frobInner (c • A) B = c * frobInner A B := by
  simp only [frobInner_def, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
theorem frobInner_smul_right (c : ℝ) (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    frobInner A (c • B) = c * frobInner A B := by
  rw [frobInner_comm, frobInner_smul_left, frobInner_comm]
@[simp] theorem frobInner_one_left (B : Matrix (Fin 3) (Fin 3) ℝ) :
    frobInner 1 B = Matrix.trace B := by simp [frobInner_def, Matrix.one_apply, Matrix.trace]
@[simp] theorem frobInner_one_right (A : Matrix (Fin 3) (Fin 3) ℝ) :
    frobInner A 1 = Matrix.trace A := by rw [frobInner_comm, frobInner_one_left]
theorem frobInner_outerVec3_self (n : EuclideanSpace ℝ (Fin 3)) (S : Matrix (Fin 3) (Fin 3) ℝ) :
    frobInner (outerVec3 n n) S = ⟪n, matVec3 S n⟫ := by
  simp only [frobInner_def, outerVec3_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, matVec3_apply, Fin.sum_univ_three]; ring
theorem frobInner_symPart_outerVec3 {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.IsSymm)
    (n a : EuclideanSpace ℝ (Fin 3)) :
    frobInner (symPart (outerVec3 n a)) S = ⟪matVec3 S n, a⟫ := by
  have h10 : S 1 0 = S 0 1 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hS 0) 1
  have h20 : S 2 0 = S 0 2 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hS 0) 2
  have h21 : S 2 1 = S 1 2 := by simpa [Matrix.transpose_apply] using congrFun (congrFun hS 1) 2
  simp only [frobInner_def, symPart_apply, outerVec3_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, matVec3_apply,
    Fin.sum_univ_three, h10, h20, h21]; ring
theorem frobInner_outerVec3_self_one {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) :
    frobInner (outerVec3 n n) 1 = 1 := by
  rw [frobInner_outerVec3_self, matVec3_one, real_inner_self_eq_norm_sq, hn, one_pow]

/-- Three-dimensional cross product and negated tangential projection `n × (n × u)` (L117). -/
@[expose] def cross3 (a b : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (crossProduct a.ofLp b.ofLp)
theorem cross3_def (a b : EuclideanSpace ℝ (Fin 3)) :
    cross3 a b = WithLp.toLp 2 (crossProduct a.ofLp b.ofLp) := rfl
@[simp] theorem cross3_zero_right (a : EuclideanSpace ℝ (Fin 3)) : cross3 a 0 = 0 := by
  ext i; fin_cases i <;> simp [cross3_def]
@[simp] theorem cross3_self (a : EuclideanSpace ℝ (Fin 3)) : cross3 a a = 0 := by
  ext i; simp [cross3_def]
theorem cross3_add_right (a b c : EuclideanSpace ℝ (Fin 3)) :
    cross3 a (b + c) = cross3 a b + cross3 a c := by
  ext i; fin_cases i <;> simp [cross3_def, cross_apply] <;> ring
theorem cross3_sub_right (a b c : EuclideanSpace ℝ (Fin 3)) :
    cross3 a (b - c) = cross3 a b - cross3 a c := by
  ext i; fin_cases i <;> simp [cross3_def, cross_apply] <;> ring
theorem cross3_smul_right (r : ℝ) (a b : EuclideanSpace ℝ (Fin 3)) :
    cross3 a (r • b) = r • cross3 a b := by ext i; fin_cases i <;> simp [cross3_def]

/-- Tangential projection operator `n × (n × u)` in `ℝ³`. -/
@[expose] def tangentialProj (n u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  cross3 n (cross3 n u)
theorem tangentialProj_def (n u : EuclideanSpace ℝ (Fin 3)) :
    tangentialProj n u = cross3 n (cross3 n u) := rfl
@[simp] theorem tangentialProj_self (n : EuclideanSpace ℝ (Fin 3)) :
    tangentialProj n n = 0 := by simp [tangentialProj_def]
@[simp] theorem tangentialProj_normal_eq_zero (n : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    tangentialProj n (c • n) = 0 := by simp [tangentialProj_def, cross3_smul_right]
@[simp] theorem tangentialProj_neg_normal (n u : EuclideanSpace ℝ (Fin 3)) :
    tangentialProj (-n) u = tangentialProj n u := by
  ext i; simp only [tangentialProj_def, cross3_def, WithLp.ofLp_neg, map_neg,
    LinearMap.neg_apply, WithLp.ofLp_toLp, neg_neg]
@[simp] theorem tangentialProj_neg (n u : EuclideanSpace ℝ (Fin 3)) :
    tangentialProj n (-u) = -tangentialProj n u := by
  ext i; simp only [tangentialProj_def, cross3_def, WithLp.ofLp_neg, map_neg,
    WithLp.ofLp_toLp, Pi.neg_apply]
theorem tangentialProj_add (n u v : EuclideanSpace ℝ (Fin 3)) :
    tangentialProj n (u + v) = tangentialProj n u + tangentialProj n v := by
  simp [tangentialProj_def, cross3_add_right]
theorem tangentialProj_sub (n u v : EuclideanSpace ℝ (Fin 3)) :
    tangentialProj n (u - v) = tangentialProj n u - tangentialProj n v := by
  simp [tangentialProj_def, cross3_sub_right]
theorem tangentialProj_smul (n : EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) : tangentialProj n (c • u) = c • tangentialProj n u := by
  simp [tangentialProj_def, cross3_smul_right]
theorem tangentialProj_eq_inner_smul_sub (n u : EuclideanSpace ℝ (Fin 3)) :
    tangentialProj n u = ⟪n, u⟫ • n - (‖n‖ ^ 2) • u := by
  have hnorm : ‖n‖ ^ 2 = n.ofLp ⬝ᵥ n.ofLp := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
  ext i
  have h := congrFun (cross_cross_eq_smul_sub_smul' n.ofLp n.ofLp u.ofLp) i
  simp only [tangentialProj_def, cross3_def, WithLp.ofLp_toLp]
  rw [h, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm u.ofLp n.ofLp,
    hnorm]; rfl
theorem tangentialProj_eq_of_norm_eq_one {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    (u : EuclideanSpace ℝ (Fin 3)) : tangentialProj n u = ⟪n, u⟫ • n - u := by
  rw [tangentialProj_eq_inner_smul_sub, hn, one_pow, one_smul]
theorem inner_tangentialProj_left (n u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪tangentialProj n u, v⟫ = ⟪u, tangentialProj n v⟫ := by
  simp only [tangentialProj_def, cross3_def, cross_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; ring
@[simp] theorem inner_normal_tangentialProj (n z : EuclideanSpace ℝ (Fin 3)) :
    ⟪n, tangentialProj n z⟫ = 0 := by
  rw [← inner_tangentialProj_left, tangentialProj_self, inner_zero_left]
theorem tangentialProj_dot_tangentialProj {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪tangentialProj n u, tangentialProj n v⟫ = ⟪u, v⟫ - ⟪u, n⟫ * ⟪v, n⟫ := by
  have hnorm : ∑ i : Fin 3, n i ^ 2 = 1 := by
    have h1 : ‖n‖ ^ 2 = 1 := by rw [hn, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq] at h1; simpa using h1
  rw [tangentialProj_eq_of_norm_eq_one hn u, tangentialProj_eq_of_norm_eq_one hn v]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three] at hnorm ⊢
  linear_combination (u 0 * n 0 + u 1 * n 1 + u 2 * n 2) *
    (v 0 * n 0 + v 1 * n 1 + v 2 * n 2) * hnorm
theorem inner_tangentialProj_eq_neg_dot {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪tangentialProj n u, v⟫ = -⟪tangentialProj n u, tangentialProj n v⟫ := by
  rw [tangentialProj_dot_tangentialProj hn u v, tangentialProj_eq_of_norm_eq_one hn u]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring
theorem inner_tangentialProj_right_eq_neg_dot {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, tangentialProj n v⟫ = -⟪tangentialProj n u, tangentialProj n v⟫ := by
  rw [← inner_tangentialProj_left, inner_tangentialProj_eq_neg_dot hn]
theorem symPart_outerVec3_decomp {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    (u : EuclideanSpace ℝ (Fin 3)) :
    symPart (outerVec3 n u) =
      ⟪n, u⟫ • outerVec3 n n - symPart (outerVec3 n (tangentialProj n u)) := by
  have hu : u = ⟪n, u⟫ • n - tangentialProj n u := by
    rw [tangentialProj_eq_of_norm_eq_one hn u]; abel
  conv_lhs => rw [hu]
  rw [outerVec3_sub_right, outerVec3_smul_right, symPart_sub, symPart_smul, symPart_outerVec3_self]

/-- Isotropic Hooke constitutive tensor `C(λ, μ) E = λ tr(E) I + 2 μ E` (line 1715). -/
@[expose]
def isotropicConstitutive (lam mu : ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (lam * Matrix.trace E) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (2 * mu) • E
theorem isotropicConstitutive_def (lam mu : ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) :
    isotropicConstitutive lam mu E =
      (lam * Matrix.trace E) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (2 * mu) • E := rfl
@[simp, grind =] theorem isotropicConstitutive_apply (lam mu : ℝ)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) : isotropicConstitutive lam mu E i j =
      lam * Matrix.trace E * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j + 2 * mu * E i j := by
  simp [isotropicConstitutive_def, mul_assoc]
@[simp] theorem isotropicConstitutive_transpose (lam mu : ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) :
    (isotropicConstitutive lam mu E)ᵀ = isotropicConstitutive lam mu Eᵀ := by
  ext i j; simp [isotropicConstitutive_apply, Matrix.one_apply, eq_comm]
theorem isotropicConstitutive_isSymm (lam mu : ℝ) {E : Matrix (Fin 3) (Fin 3) ℝ}
    (hE : E.IsSymm) : (isotropicConstitutive lam mu E).IsSymm := by
  rw [Matrix.IsSymm, isotropicConstitutive_transpose, hE]
theorem frobInner_isotropicConstitutive_symm (lam mu : ℝ) (E H : Matrix (Fin 3) (Fin 3) ℝ) :
    frobInner (isotropicConstitutive lam mu E) H =
      frobInner E (isotropicConstitutive lam mu H) := by
  simp only [isotropicConstitutive_def, frobInner_add_left, frobInner_add_right,
    frobInner_smul_left, frobInner_smul_right, frobInner_one_left, frobInner_one_right]; ring
theorem tangentialProj_isotropicConstitutive_acoustic (lam : ℝ)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (n v : EuclideanSpace ℝ (Fin 3)) (hv : v = n ∨ v = -n) :
    tangentialProj n (matVec3 (isotropicConstitutive lam 0 E) v) = 0 := by
  have hC : isotropicConstitutive lam 0 E = (lam * Matrix.trace E) • 1 := by
    simp [isotropicConstitutive_def]
  rcases hv with rfl | rfl <;> simp [hC, matVec3_smul_left]

/-- Wave speeds `c_p`, `c_s` and Lamé parameters `λ`, `μ` (lines 1791–1792). -/
@[expose]
noncomputable def primaryWaveSpeed (rho lam mu : ℝ) : ℝ := Real.sqrt ((lam + 2 * mu) / rho)
theorem primaryWaveSpeed_def (rho lam mu : ℝ) :
    primaryWaveSpeed rho lam mu = Real.sqrt ((lam + 2 * mu) / rho) := rfl
/-- Shear (secondary) wave speed `c_s = √(μ / ρ)`. -/
@[expose] noncomputable def secondaryWaveSpeed (rho mu : ℝ) : ℝ := Real.sqrt (mu / rho)
theorem secondaryWaveSpeed_def (rho mu : ℝ) :
    secondaryWaveSpeed rho mu = Real.sqrt (mu / rho) := rfl
/-- First Lamé parameter `λ = ρ (c_p² - 2 c_s²)`. -/
@[expose] def lameLambda (rho cp cs : ℝ) : ℝ := rho * (cp ^ 2 - 2 * cs ^ 2)
theorem lameLambda_def (rho cp cs : ℝ) :
    lameLambda rho cp cs = rho * (cp ^ 2 - 2 * cs ^ 2) := rfl
@[simp, grind =] theorem lameLambda_zero_cs (rho cp : ℝ) :
    lameLambda rho cp 0 = rho * cp ^ 2 := by simp [lameLambda_def]
/-- Second Lamé parameter (shear modulus) `μ = ρ c_s²`. -/
@[expose] def lameMu (rho cs : ℝ) : ℝ := rho * cs ^ 2
theorem lameMu_def (rho cs : ℝ) : lameMu rho cs = rho * cs ^ 2 := rfl
@[simp, grind =] theorem lameMu_zero_cs (rho : ℝ) : lameMu rho 0 = 0 := by simp [lameMu_def]
theorem primaryWaveSpeed_lame {rho cp : ℝ} (hrho : 0 < rho) (hcp : 0 ≤ cp) (cs : ℝ) :
    primaryWaveSpeed rho (lameLambda rho cp cs) (lameMu rho cs) = cp := by
  rw [primaryWaveSpeed_def, lameLambda_def, lameMu_def]
  have h1 : (rho * (cp ^ 2 - 2 * cs ^ 2) + 2 * (rho * cs ^ 2)) / rho = cp ^ 2 := by
    field_simp [hrho.ne']; ring
  rw [h1, Real.sqrt_sq hcp]
theorem secondaryWaveSpeed_lame {rho cs : ℝ} (hrho : 0 < rho) (hcs : 0 ≤ cs) :
    secondaryWaveSpeed rho (lameMu rho cs) = cs := by
  rw [secondaryWaveSpeed_def, lameMu_def, mul_div_cancel_left₀ _ hrho.ne', Real.sqrt_sq hcs]
/-- Isotropic elastic–acoustic stress tensor `C(ρ, c_p, c_s) E`. -/
@[expose]
def waveConstitutive (rho cp cs : ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  isotropicConstitutive (lameLambda rho cp cs) (lameMu rho cs) E
theorem waveConstitutive_def (rho cp cs : ℝ) (E : Matrix (Fin 3) (Fin 3) ℝ) :
    waveConstitutive rho cp cs E =
      isotropicConstitutive (lameLambda rho cp cs) (lameMu rho cs) E := rfl
theorem waveConstitutive_isSymm (rho cp cs : ℝ) {E : Matrix (Fin 3) (Fin 3) ℝ}
    (hE : E.IsSymm) : (waveConstitutive rho cp cs E).IsSymm := isotropicConstitutive_isSymm _ _ hE

/-- Entrywise `HasDerivAt` of `waveConstitutive` w.r.t. `c_p` and `c_s`. -/
theorem isotropicConstitutive_waveSpeed_deriv_cp (rho cp cs : ℝ)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    HasDerivAt (fun p ↦ waveConstitutive rho p cs E i j)
      (((2 * rho * cp * Matrix.trace E) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j) cp := by
  simp only [waveConstitutive_def, isotropicConstitutive_apply, lameLambda_def, lameMu_def,
    Matrix.smul_apply, smul_eq_mul]
  have hp : HasDerivAt (fun p : ℝ ↦ p ^ 2) (2 * cp) cp := by simpa using hasDerivAt_pow 2 cp
  have hfull := (((hp.sub_const (2 * cs ^ 2)).const_mul rho).mul_const
    (Matrix.trace E * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)).add_const (2 * (rho * cs ^ 2) * E i j)
  refine hfull.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ ?_) |>.congr_deriv ?_
  · dsimp only; ring
  · ring
theorem isotropicConstitutive_waveSpeed_deriv_cs (rho cp cs : ℝ)
    (E : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    HasDerivAt (fun s ↦ waveConstitutive rho cp s E i j)
      (((4 * rho * cs) • (E - Matrix.trace E • (1 : Matrix (Fin 3) (Fin 3) ℝ))) i j) cs := by
  simp only [waveConstitutive_def, isotropicConstitutive_apply, lameLambda_def, lameMu_def,
    Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  have hs : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * cs) cs := by simpa using hasDerivAt_pow 2 cs
  have h1 := ((hs.const_mul (-2)).const_add (cp ^ 2)).const_mul rho |>.mul_const
    (Matrix.trace E * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
  have h2 := (hs.const_mul (2 * rho)).mul_const (E i j)
  have hsum : HasDerivAt
      (fun s : ℝ ↦
        rho * (cp ^ 2 + -2 * s ^ 2) * (Matrix.trace E * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) +
          2 * rho * s ^ 2 * E i j)
      (rho * (-2 * (2 * cs)) * (Matrix.trace E * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) +
        2 * rho * (2 * cs) * E i j) cs := h1.add h2
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ ?_) |>.congr_deriv ?_
  · dsimp only; ring
  · ring

end TensorAlgebra

/-! ### 2. Interface Operators, Upwind Forward Fluxes, and Downwind Adjoint Fluxes -/

section InterfaceAndFluxes

/-- Scalar jump vector `u⁻ n⁻ + u⁺ n⁺` across an oriented interface. -/
@[expose] def jumpScalar3 (uMinus uPlus : ℝ) (nMinus nPlus : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := uMinus • nMinus + uPlus • nPlus
theorem jumpScalar3_def (uM uP : ℝ) (nM nP : EuclideanSpace ℝ (Fin 3)) :
    jumpScalar3 uM uP nM nP = uM • nM + uP • nP := rfl
@[simp, grind =] theorem jumpScalar3_opposite (uL uR : ℝ) (n : EuclideanSpace ℝ (Fin 3)) :
    jumpScalar3 uL uR n (-n) = (uL - uR) • n := by
  ext i; simp only [jumpScalar3_def, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
  ring
/-- Scalar difference `u⁻ - u⁺`. -/
@[expose] def diffScalar (uMinus uPlus : ℝ) : ℝ := uMinus - uPlus
@[simp, grind =] theorem diffScalar_apply (uMinus uPlus : ℝ) :
    diffScalar uMinus uPlus = uMinus - uPlus := rfl
/-- Normal velocity jump `⟨v⁻, n⁻⟩ + ⟨v⁺, n⁺⟩`. -/
@[expose] noncomputable def jumpVec3 (vMinus vPlus nMinus nPlus : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ⟪vMinus, nMinus⟫ + ⟪vPlus, nPlus⟫
theorem jumpVec3_def (vM vP nM nP : EuclideanSpace ℝ (Fin 3)) :
    jumpVec3 vM vP nM nP = ⟪vM, nM⟫ + ⟪vP, nP⟫ := rfl
theorem jumpVec3_swap (vMinus vPlus nMinus nPlus : EuclideanSpace ℝ (Fin 3)) :
    jumpVec3 vPlus vMinus nPlus nMinus = jumpVec3 vMinus vPlus nMinus nPlus := add_comm _ _
@[simp, grind =] theorem jumpVec3_opposite (vL vR n : EuclideanSpace ℝ (Fin 3)) :
    jumpVec3 vL vR n (-n) = ⟪vL, n⟫ - ⟪vR, n⟫ := by
  simp [jumpVec3_def, inner_neg_right, sub_eq_add_neg]
@[simp, grind =] theorem jumpVec3_neg_left (vR vL n : EuclideanSpace ℝ (Fin 3)) :
    jumpVec3 vR vL (-n) n = ⟪vL, n⟫ - ⟪vR, n⟫ := by rw [jumpVec3_swap, jumpVec3_opposite]
/-- Vector difference `v⁻ - v⁺` in `ℝ³`. -/
@[expose]
def diffVec3 (vMinus vPlus : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := vMinus - vPlus
theorem diffVec3_def (vM vP : EuclideanSpace ℝ (Fin 3)) : diffVec3 vM vP = vM - vP := rfl
theorem diffVec3_swap (vMinus vPlus : EuclideanSpace ℝ (Fin 3)) :
    diffVec3 vPlus vMinus = -diffVec3 vMinus vPlus := by simp [diffVec3_def]
/-- Arithmetic face mean `(1/2)(v⁻ + v⁺)` in `ℝ³`. -/
@[expose]
noncomputable def meanVec3 (vMinus vPlus : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (1 / 2 : ℝ) • (vMinus + vPlus)
theorem meanVec3_def (vM vP : EuclideanSpace ℝ (Fin 3)) :
    meanVec3 vM vP = (1 / 2 : ℝ) • (vM + vP) := rfl
theorem two_smul_meanVec3 (vMinus vPlus : EuclideanSpace ℝ (Fin 3)) :
    (2 : ℝ) • meanVec3 vMinus vPlus = vMinus + vPlus := by ext i; simp [meanVec3_def]
/-- Traction jump `S⁻ n⁻ + S⁺ n⁺` across an oriented interface. -/
@[expose] def jumpTensor3 (SMinus SPlus : Matrix (Fin 3) (Fin 3) ℝ)
    (nMinus nPlus : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  matVec3 SMinus nMinus + matVec3 SPlus nPlus
theorem jumpTensor3_def (SM SP : Matrix (Fin 3) (Fin 3) ℝ) (nM nP : EuclideanSpace ℝ (Fin 3)) :
    jumpTensor3 SM SP nM nP = matVec3 SM nM + matVec3 SP nP := rfl
theorem jumpTensor3_swap (SMinus SPlus : Matrix (Fin 3) (Fin 3) ℝ)
    (nMinus nPlus : EuclideanSpace ℝ (Fin 3)) :
    jumpTensor3 SPlus SMinus nPlus nMinus = jumpTensor3 SMinus SPlus nMinus nPlus := add_comm _ _
@[simp, grind =] theorem jumpTensor3_opposite (SL SR : Matrix (Fin 3) (Fin 3) ℝ)
    (n : EuclideanSpace ℝ (Fin 3)) :
    jumpTensor3 SL SR n (-n) = matVec3 SL n - matVec3 SR n := by
  simp [jumpTensor3_def, sub_eq_add_neg]
@[simp, grind =] theorem jumpTensor3_neg_left (SR SL : Matrix (Fin 3) (Fin 3) ℝ)
    (n : EuclideanSpace ℝ (Fin 3)) :
    jumpTensor3 SR SL (-n) n = matVec3 SL n - matVec3 SR n := by
  rw [jumpTensor3_swap, jumpTensor3_opposite]

/-- Compressional interface admittance `k₀ = (ρ⁻ c_p⁻ + ρ⁺ c_p⁺)⁻¹` (line 1811). -/
@[expose] noncomputable def k0 (rhoMinus cpMinus rhoPlus cpPlus : ℝ) : ℝ :=
  1 / (rhoMinus * cpMinus + rhoPlus * cpPlus)
theorem k0_def (rhoM cpM rhoP cpP : ℝ) : k0 rhoM cpM rhoP cpP = 1 / (rhoM * cpM + rhoP * cpP) := rfl
theorem k0_swap (rhoMinus cpMinus rhoPlus cpPlus : ℝ) :
    k0 rhoPlus cpPlus rhoMinus cpMinus = k0 rhoMinus cpMinus rhoPlus cpPlus := by
  simp [k0_def, add_comm]
theorem k0_mul_denom {rhoMinus cpMinus rhoPlus cpPlus : ℝ}
    (hdenom : rhoMinus * cpMinus + rhoPlus * cpPlus ≠ 0) :
    k0 rhoMinus cpMinus rhoPlus cpPlus * (rhoMinus * cpMinus + rhoPlus * cpPlus) = 1 :=
  one_div_mul_cancel hdenom
/-- Shear interface admittance `k₁ = (ρ⁻ c_s⁻ + ρ⁺ c_s⁺)⁻¹` (with `k₁ = 0` when `c_s⁻ = 0`). -/
@[expose] noncomputable def k1 (rhoMinus csMinus rhoPlus csPlus : ℝ) : ℝ :=
  if csMinus = 0 then 0 else 1 / (rhoMinus * csMinus + rhoPlus * csPlus)
theorem k1_def (rhoM csM rhoP csP : ℝ) :
    k1 rhoM csM rhoP csP = if csM = 0 then 0 else 1 / (rhoM * csM + rhoP * csP) := rfl
@[simp, grind =] theorem k1_zero_left (rhoMinus rhoPlus csPlus : ℝ) :
    k1 rhoMinus 0 rhoPlus csPlus = 0 := by simp [k1_def]
theorem k1_of_ne_zero {rhoMinus csMinus rhoPlus csPlus : ℝ} (hcs : csMinus ≠ 0) :
    k1 rhoMinus csMinus rhoPlus csPlus = 1 / (rhoMinus * csMinus + rhoPlus * csPlus) := by
  simp [k1_def, hcs]

/-- Forward upwind fluxes (Eq. (50)). -/
@[expose] noncomputable def eaForwardVelFlux (rhoM cpM csM rhoP cpP csP : ℝ)
    (nM nP : EuclideanSpace ℝ (Fin 3)) (EM EP : Matrix (Fin 3) (Fin 3) ℝ)
    (vM vP : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  let jS := jumpTensor3 (waveConstitutive rhoM cpM csM EM) (waveConstitutive rhoP cpP csP EP) nM nP
  (-k0 rhoM cpM rhoP cpP * (⟪nM, jS⟫ + rhoP * cpP * jumpVec3 vM vP nM nP)) • outerVec3 nM nM +
    k1 rhoM csM rhoP csP • symPart (outerVec3 nM (tangentialProj nM jS)) +
    (k1 rhoM csM rhoP csP * rhoP * csP) •
      symPart (outerVec3 nM (tangentialProj nM (diffVec3 vM vP)))
theorem eaForwardVelFlux_def : @eaForwardVelFlux = fun rM cpM csM rP cpP csP nM nP EM EP vM vP ↦
    let jS := jumpTensor3 (waveConstitutive rM cpM csM EM) (waveConstitutive rP cpP csP EP) nM nP
    (-k0 rM cpM rP cpP * (⟪nM, jS⟫ + rP * cpP * jumpVec3 vM vP nM nP)) • outerVec3 nM nM +
      k1 rM csM rP csP • symPart (outerVec3 nM (tangentialProj nM jS)) +
      (k1 rM csM rP csP * rP * csP) •
        symPart (outerVec3 nM (tangentialProj nM (diffVec3 vM vP))) := rfl

/-- Forward upwind stress/momentum numerical flux (Eq. (50)). -/
@[expose] noncomputable def eaForwardStressFlux (rhoM cpM csM rhoP cpP csP : ℝ)
    (nM nP : EuclideanSpace ℝ (Fin 3)) (EM EP : Matrix (Fin 3) (Fin 3) ℝ)
    (vM vP : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let jS := jumpTensor3 (waveConstitutive rhoM cpM csM EM) (waveConstitutive rhoP cpP csP EP) nM nP
  (-k0 rhoM cpM rhoP cpP * (⟪nM, jS⟫ + rhoP * cpP * jumpVec3 vM vP nM nP) * (rhoM * cpM)) • nM +
    (k1 rhoM csM rhoP csP * rhoM * csM) • tangentialProj nM jS +
    (k1 rhoM csM rhoP csP * rhoP * csP * rhoM * csM) • tangentialProj nM (diffVec3 vM vP)
theorem eaForwardStressFlux_def :
    @eaForwardStressFlux = fun rM cpM csM rP cpP csP nM nP EM EP vM vP ↦
      let jS := jumpTensor3 (waveConstitutive rM cpM csM EM) (waveConstitutive rP cpP csP EP) nM nP
      (-k0 rM cpM rP cpP * (⟪nM, jS⟫ + rP * cpP * jumpVec3 vM vP nM nP) * (rM * cpM)) • nM +
        (k1 rM csM rP csP * rM * csM) • tangentialProj nM jS +
        (k1 rM csM rP csP * rP * csP * rM * csM) • tangentialProj nM (diffVec3 vM vP) := rfl

/-- Single-sided forward DG interface pairing `⟨F_E, C H⁻⟩ + ⟨F_σ, w⁻⟩`. -/
@[expose] noncomputable def eaForwardBoundaryTerm (rhoM cpM csM rhoP cpP csP : ℝ)
    (nM nP : EuclideanSpace ℝ (Fin 3)) (EM EP : Matrix (Fin 3) (Fin 3) ℝ)
    (vM vP : EuclideanSpace ℝ (Fin 3)) (HM : Matrix (Fin 3) (Fin 3) ℝ)
    (wM : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  frobInner (eaForwardVelFlux rhoM cpM csM rhoP cpP csP nM nP EM EP vM vP)
    (waveConstitutive rhoM cpM csM HM) +
    ⟪eaForwardStressFlux rhoM cpM csM rhoP cpP csP nM nP EM EP vM vP, wM⟫
theorem eaForwardBoundaryTerm_def :
    @eaForwardBoundaryTerm = fun rM cpM csM rP cpP csP nM nP EM EP vM vP HM wM ↦
      frobInner (eaForwardVelFlux rM cpM csM rP cpP csP nM nP EM EP vM vP)
        (waveConstitutive rM cpM csM HM) +
        ⟪eaForwardStressFlux rM cpM csM rP cpP csP nM nP EM EP vM vP, wM⟫ := rfl

/-- Adjoint downwind fluxes (lines 1836–1856). -/
@[expose] noncomputable def eaAdjVelFlux (rhoM cpM csM rhoP cpP csP : ℝ)
    (nM nP : EuclideanSpace ℝ (Fin 3)) (HM HP : Matrix (Fin 3) (Fin 3) ℝ)
    (wM wP : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  let jCH := jumpTensor3 (waveConstitutive rhoM cpM csM HM) (waveConstitutive rhoP cpP csP HP) nM nP
  let meanZpW := (2 : ℝ) • meanVec3 ((rhoM * cpM) • wM) ((rhoP * cpP) • wP)
  let meanZsW := (2 : ℝ) • meanVec3 ((rhoM * csM) • wM) ((rhoP * csP) • wP)
  (k0 rhoM cpM rhoP cpP * (⟪nM, jCH⟫ + ⟪nM, meanZpW⟫)) • outerVec3 nM nM -
    k1 rhoM csM rhoP csP • symPart (outerVec3 nM (tangentialProj nM jCH)) -
    k1 rhoM csM rhoP csP • symPart (outerVec3 nM (tangentialProj nM meanZsW))
theorem eaAdjVelFlux_def : @eaAdjVelFlux = fun rM cpM csM rP cpP csP nM nP HM HP wM wP ↦
    let jCH := jumpTensor3 (waveConstitutive rM cpM csM HM) (waveConstitutive rP cpP csP HP) nM nP
    let meanZpW := (2 : ℝ) • meanVec3 ((rM * cpM) • wM) ((rP * cpP) • wP)
    let meanZsW := (2 : ℝ) • meanVec3 ((rM * csM) • wM) ((rP * csP) • wP)
    (k0 rM cpM rP cpP * (⟪nM, jCH⟫ + ⟪nM, meanZpW⟫)) • outerVec3 nM nM -
      k1 rM csM rP csP • symPart (outerVec3 nM (tangentialProj nM jCH)) -
      k1 rM csM rP csP • symPart (outerVec3 nM (tangentialProj nM meanZsW)) := rfl

/-- Adjoint downwind stress/momentum numerical flux (lines 1844–1856). -/
@[expose] noncomputable def eaAdjStressFlux (rhoM cpM csM rhoP cpP csP : ℝ)
    (nM nP : EuclideanSpace ℝ (Fin 3)) (HM HP : Matrix (Fin 3) (Fin 3) ℝ)
    (wM wP : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let CHM := waveConstitutive rhoM cpM csM HM
  let CHP := waveConstitutive rhoP cpP csP HP
  let wCombP := matVec3 ((rhoP * cpP) • CHM + (rhoM * cpM) • CHP) nM
  let wCombS := matVec3 ((rhoP * csP) • CHM + (rhoM * csM) • CHP) nM
  (k0 rhoM cpM rhoP cpP * (⟪nM, wCombP⟫ + rhoM * cpM * (rhoP * cpP) * jumpVec3 wM wP nM nP)) •
      nM -
    k1 rhoM csM rhoP csP • tangentialProj nM wCombS -
    (k1 rhoM csM rhoP csP * (rhoM * csM) * (rhoP * csP)) • tangentialProj nM (diffVec3 wM wP)
theorem eaAdjStressFlux_def : @eaAdjStressFlux = fun rM cpM csM rP cpP csP nM nP HM HP wM wP ↦
    let CHM := waveConstitutive rM cpM csM HM
    let CHP := waveConstitutive rP cpP csP HP
    let wCombP := matVec3 ((rP * cpP) • CHM + (rM * cpM) • CHP) nM
    let wCombS := matVec3 ((rP * csP) • CHM + (rM * csM) • CHP) nM
    (k0 rM cpM rP cpP * (⟪nM, wCombP⟫ + rM * cpM * (rP * cpP) * jumpVec3 wM wP nM nP)) • nM -
      k1 rM csM rP csP • tangentialProj nM wCombS -
      (k1 rM csM rP csP * (rM * csM) * (rP * csP)) • tangentialProj nM (diffVec3 wM wP) := rfl

/-- Single-sided adjoint DG interface pairing `⟨F_H, C E⁻⟩ + ⟨F_w, v⁻⟩`. -/
@[expose] noncomputable def eaAdjBoundaryTerm (rhoM cpM csM rhoP cpP csP : ℝ)
    (nM nP : EuclideanSpace ℝ (Fin 3)) (HM HP : Matrix (Fin 3) (Fin 3) ℝ)
    (wM wP : EuclideanSpace ℝ (Fin 3)) (EM : Matrix (Fin 3) (Fin 3) ℝ)
    (vM : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  frobInner (eaAdjVelFlux rhoM cpM csM rhoP cpP csP nM nP HM HP wM wP)
    (waveConstitutive rhoM cpM csM EM) +
    ⟪eaAdjStressFlux rhoM cpM csM rhoP cpP csP nM nP HM HP wM wP, vM⟫
theorem eaAdjBoundaryTerm_def :
    @eaAdjBoundaryTerm = fun rM cpM csM rP cpP csP nM nP HM HP wM wP EM vM ↦
      frobInner (eaAdjVelFlux rM cpM csM rP cpP csP nM nP HM HP wM wP)
        (waveConstitutive rM cpM csM EM) +
        ⟪eaAdjStressFlux rM cpM csM rP cpP csP nM nP HM HP wM wP, vM⟫ := rfl

/-- Rewritten strong-form adjoint fluxes (lines 1861–1868). -/
@[expose] noncomputable def eaAdjVelFluxSub (rhoM cpM csM rhoP cpP csP : ℝ)
    (nM nP : EuclideanSpace ℝ (Fin 3)) (HM HP : Matrix (Fin 3) (Fin 3) ℝ)
    (wM wP : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  let jCH := jumpTensor3 (waveConstitutive rhoM cpM csM HM) (waveConstitutive rhoP cpP csP HP) nM nP
  (k0 rhoM cpM rhoP cpP * (⟪nM, jCH⟫ - rhoP * cpP * jumpVec3 wM wP nM nP)) • outerVec3 nM nM -
    k1 rhoM csM rhoP csP • symPart (outerVec3 nM (tangentialProj nM jCH)) +
    (k1 rhoM csM rhoP csP * rhoP * csP) •
      symPart (outerVec3 nM (tangentialProj nM (diffVec3 wM wP)))
theorem eaAdjVelFluxSub_def : @eaAdjVelFluxSub = fun rM cpM csM rP cpP csP nM nP HM HP wM wP ↦
    let jCH := jumpTensor3 (waveConstitutive rM cpM csM HM) (waveConstitutive rP cpP csP HP) nM nP
    (k0 rM cpM rP cpP * (⟪nM, jCH⟫ - rP * cpP * jumpVec3 wM wP nM nP)) • outerVec3 nM nM -
      k1 rM csM rP csP • symPart (outerVec3 nM (tangentialProj nM jCH)) +
      (k1 rM csM rP csP * rP * csP) •
        symPart (outerVec3 nM (tangentialProj nM (diffVec3 wM wP))) := rfl

/-- Rewritten strong-form adjoint stress/momentum flux (lines 1861–1868). -/
@[expose] noncomputable def eaAdjStressFluxSub (rhoM cpM csM rhoP cpP csP : ℝ)
    (nM nP : EuclideanSpace ℝ (Fin 3)) (HM HP : Matrix (Fin 3) (Fin 3) ℝ)
    (wM wP : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let jCH := jumpTensor3 (waveConstitutive rhoM cpM csM HM) (waveConstitutive rhoP cpP csP HP) nM nP
  (k0 rhoM cpM rhoP cpP * (-⟪nM, jCH⟫ + rhoP * cpP * jumpVec3 wM wP nM nP) * (rhoM * cpM)) •
      nM +
    (k1 rhoM csM rhoP csP * rhoM * csM) • tangentialProj nM jCH -
    (k1 rhoM csM rhoP csP * (rhoM * csM) * (rhoP * csP)) • tangentialProj nM (diffVec3 wM wP)
theorem eaAdjStressFluxSub_def :
    @eaAdjStressFluxSub = fun rM cpM csM rP cpP csP nM nP HM HP wM wP ↦
      let jCH := jumpTensor3 (waveConstitutive rM cpM csM HM) (waveConstitutive rP cpP csP HP) nM nP
      (k0 rM cpM rP cpP * (-⟪nM, jCH⟫ + rP * cpP * jumpVec3 wM wP nM nP) * (rM * cpM)) • nM +
        (k1 rM csM rP csP * rM * csM) • tangentialProj nM jCH -
        (k1 rM csM rP csP * (rM * csM) * (rP * csP)) • tangentialProj nM (diffVec3 wM wP) := rfl

end InterfaceAndFluxes

/-! ### 3. Interior-Face Duality, Rewritten Adjoint Fluxes, and Boundary Conditions -/

section FaceDualityAndBC

/-- Expansion of `eaForwardBoundaryTerm` in terms of normal and tangential projections. -/
theorem eaForwardBoundaryTerm_expand {rhoMinus cpMinus csMinus rhoPlus cpPlus csPlus : ℝ}
    {nMinus nPlus : EuclideanSpace ℝ (Fin 3)}
    {EMinus EPlus HMinus : Matrix (Fin 3) (Fin 3) ℝ} (hHM : HMinus.IsSymm)
    (vMinus vPlus wMinus : EuclideanSpace ℝ (Fin 3)) :
    eaForwardBoundaryTerm rhoMinus cpMinus csMinus rhoPlus cpPlus csPlus nMinus nPlus
        EMinus EPlus vMinus vPlus HMinus wMinus =
      let CHMinus := waveConstitutive rhoMinus cpMinus csMinus HMinus
      let jS := jumpTensor3 (waveConstitutive rhoMinus cpMinus csMinus EMinus)
        (waveConstitutive rhoPlus cpPlus csPlus EPlus) nMinus nPlus
      let jv := jumpVec3 vMinus vPlus nMinus nPlus
      let dv := diffVec3 vMinus vPlus
      let k₀ := k0 rhoMinus cpMinus rhoPlus cpPlus
      let k₁ := k1 rhoMinus csMinus rhoPlus csPlus
      (-k₀ * (⟪nMinus, jS⟫ + rhoPlus * cpPlus * jv)) *
          (⟪nMinus, matVec3 CHMinus nMinus⟫ + rhoMinus * cpMinus * ⟪nMinus, wMinus⟫) +
        k₁ * (⟪matVec3 CHMinus nMinus, tangentialProj nMinus jS⟫ +
          rhoPlus * csPlus * ⟪matVec3 CHMinus nMinus, tangentialProj nMinus dv⟫ +
          rhoMinus * csMinus * ⟪tangentialProj nMinus jS, wMinus⟫ +
          rhoPlus * csPlus * rhoMinus * csMinus * ⟪tangentialProj nMinus dv, wMinus⟫) := by
  have hCHM := waveConstitutive_isSymm rhoMinus cpMinus csMinus hHM
  simp only [eaForwardBoundaryTerm_def, eaForwardVelFlux_def, eaForwardStressFlux_def,
    frobInner_add_left, frobInner_smul_left, frobInner_outerVec3_self,
    frobInner_symPart_outerVec3 hCHM, inner_add_left, inner_smul_left, starRingEnd_apply,
    star_trivial]; ring

private lemma eaAdjBoundaryTerm_expand {rhoMinus cpMinus csMinus rhoPlus cpPlus csPlus : ℝ}
    {nMinus nPlus : EuclideanSpace ℝ (Fin 3)}
    {HMinus HPlus EMinus : Matrix (Fin 3) (Fin 3) ℝ} (hEM : EMinus.IsSymm)
    (wMinus wPlus vMinus : EuclideanSpace ℝ (Fin 3)) :
    eaAdjBoundaryTerm rhoMinus cpMinus csMinus rhoPlus cpPlus csPlus nMinus nPlus
        HMinus HPlus wMinus wPlus EMinus vMinus =
      let SMinus := waveConstitutive rhoMinus cpMinus csMinus EMinus
      let CHMinus := waveConstitutive rhoMinus cpMinus csMinus HMinus
      let CHPlus := waveConstitutive rhoPlus cpPlus csPlus HPlus
      let jCH := jumpTensor3 CHMinus CHPlus nMinus nPlus
      let meanZpW := (2 : ℝ) • meanVec3 ((rhoMinus * cpMinus) • wMinus) ((rhoPlus * cpPlus) • wPlus)
      let meanZsW := (2 : ℝ) • meanVec3 ((rhoMinus * csMinus) • wMinus) ((rhoPlus * csPlus) • wPlus)
      let wCombP := matVec3 ((rhoPlus * cpPlus) • CHMinus + (rhoMinus * cpMinus) • CHPlus) nMinus
      let wCombS := matVec3 ((rhoPlus * csPlus) • CHMinus + (rhoMinus * csMinus) • CHPlus) nMinus
      let jw := jumpVec3 wMinus wPlus nMinus nPlus
      let dw := diffVec3 wMinus wPlus
      let k₀ := k0 rhoMinus cpMinus rhoPlus cpPlus
      let k₁ := k1 rhoMinus csMinus rhoPlus csPlus
      (k₀ * (⟪nMinus, jCH⟫ + ⟪nMinus, meanZpW⟫)) * ⟪nMinus, matVec3 SMinus nMinus⟫ +
        (k₀ * (⟪nMinus, wCombP⟫ + rhoMinus * cpMinus * (rhoPlus * cpPlus) * jw)) *
          ⟪nMinus, vMinus⟫ +
        k₁ * (-⟪matVec3 SMinus nMinus, tangentialProj nMinus jCH⟫ -
          ⟪matVec3 SMinus nMinus, tangentialProj nMinus meanZsW⟫ -
          ⟪tangentialProj nMinus wCombS, vMinus⟫ -
          (rhoMinus * csMinus) * (rhoPlus * csPlus) * ⟪tangentialProj nMinus dw, vMinus⟫) := by
  have hSM := waveConstitutive_isSymm rhoMinus cpMinus csMinus hEM
  simp only [eaAdjBoundaryTerm_def, eaAdjVelFlux_def, eaAdjStressFlux_def,
    frobInner_sub_left, frobInner_smul_left, frobInner_outerVec3_self,
    frobInner_symPart_outerVec3 hSM, inner_sub_left, inner_smul_left, starRingEnd_apply,
    star_trivial]; ring

private lemma ea_tan_cancel_eq {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    (cL cR : ℝ) (AL AR BL BR vL vR wL wR : EuclideanSpace ℝ (Fin 3)) :
    (⟪BL, tangentialProj n AL - tangentialProj n AR⟫ +
        cR * ⟪BL, tangentialProj n vL - tangentialProj n vR⟫ +
        cL * ⟪tangentialProj n AL - tangentialProj n AR, wL⟫ +
        cR * cL * ⟪tangentialProj n vL - tangentialProj n vR, wL⟫) +
      (⟪-BR, tangentialProj n AL - tangentialProj n AR⟫ +
        cL * ⟪-BR, tangentialProj n vR - tangentialProj n vL⟫ +
        cR * ⟪tangentialProj n AL - tangentialProj n AR, wR⟫ +
        cL * cR * ⟪tangentialProj n vR - tangentialProj n vL, wR⟫) =
    -((-⟪AL, tangentialProj n BL - tangentialProj n BR⟫ -
        ⟪AL, cL • tangentialProj n wL + cR • tangentialProj n wR⟫ -
        ⟪cR • tangentialProj n BL + cL • tangentialProj n BR, vL⟫ -
        cL * cR * ⟪tangentialProj n wL - tangentialProj n wR, vL⟫) +
      (-⟪-AR, tangentialProj n BL - tangentialProj n BR⟫ -
        ⟪-AR, cR • tangentialProj n wR + cL • tangentialProj n wL⟫ -
        ⟪-(cL • tangentialProj n BR + cR • tangentialProj n BL), vR⟫ -
        cR * cL * ⟪tangentialProj n wR - tangentialProj n wL, vR⟫)) := by
  simp only [inner_neg_left, inner_add_left, inner_sub_left, inner_smul_left,
    inner_add_right, inner_sub_right, inner_smul_right, starRingEnd_apply, star_trivial]
  have h1 := inner_tangentialProj_right_eq_neg_dot hn
  have h2 := inner_tangentialProj_eq_neg_dot hn
  rw [h1 BL AL, h1 BL AR, h1 BL vL, h1 BL vR, h2 AL wL, h2 AR wL, h2 vL wL, h2 vR wL,
    h1 BR AL, h1 BR AR, h1 BR vR, h1 BR vL, h2 AL wR, h2 AR wR, h2 vR wR, h2 vL wR,
    h1 AL BL, h1 AL BR, h1 AL wL, h1 AL wR, h2 BL vL, h2 BR vL, h2 wL vL, h2 wR vL,
    h1 AR BL, h1 AR BR, h1 AR wR, h1 AR wL, h2 BR vR, h2 BL vR, h2 wR vR, h2 wL vR,
    real_inner_comm (tangentialProj n BL) (tangentialProj n AL),
    real_inner_comm (tangentialProj n BL) (tangentialProj n AR),
    real_inner_comm (tangentialProj n BR) (tangentialProj n AL),
    real_inner_comm (tangentialProj n BR) (tangentialProj n AR),
    real_inner_comm (tangentialProj n wL) (tangentialProj n vL),
    real_inner_comm (tangentialProj n wL) (tangentialProj n vR),
    real_inner_comm (tangentialProj n wR) (tangentialProj n vL),
    real_inner_comm (tangentialProj n wR) (tangentialProj n vR)]; ring

/-- **Interior-face forward-to-adjoint flux duality** (Eq. (50) ↔
Eq. (52), lines 1758–1789 and 1830–1857) across elastic-elastic, acoustic-acoustic,
elastic-acoustic, and acoustic-elastic interfaces simultaneously. -/
theorem ea_interior_face_duality {rhoL cpL csL rhoR cpR csR : ℝ}
    {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    {EL ER HL HR : Matrix (Fin 3) (Fin 3) ℝ}
    (hEL : EL.IsSymm) (hER : ER.IsSymm) (hHL : HL.IsSymm) (hHR : HR.IsSymm)
    (vL vR wL wR : EuclideanSpace ℝ (Fin 3)) :
    eaForwardBoundaryTerm rhoL cpL csL rhoR cpR csR n (-n) EL ER vL vR HL wL +
      eaForwardBoundaryTerm rhoR cpR csR rhoL cpL csL (-n) n ER EL vR vL HR wR =
    -(eaAdjBoundaryTerm rhoL cpL csL rhoR cpR csR n (-n) HL HR wL wR EL vL +
      eaAdjBoundaryTerm rhoR cpR csR rhoL cpL csL (-n) n HR HL wR wL ER vR) := by
  rw [eaForwardBoundaryTerm_expand hHL, eaForwardBoundaryTerm_expand hHR,
    eaAdjBoundaryTerm_expand hEL, eaAdjBoundaryTerm_expand hER]
  dsimp only; rw [k0_swap rhoR cpR rhoL cpL]
  simp only [jumpTensor3_opposite, jumpTensor3_neg_left, jumpVec3_opposite, jumpVec3_neg_left,
    diffVec3_def, two_smul_meanVec3, matVec3_neg_right, matVec3_add_left, matVec3_smul_left,
    inner_neg_left, inner_neg_right, inner_add_right, inner_sub_right, inner_smul_right,
    tangentialProj_neg_normal, tangentialProj_neg, tangentialProj_add, tangentialProj_sub,
    tangentialProj_smul]
  rw [real_inner_comm n vL, real_inner_comm n vR, real_inner_comm n wL, real_inner_comm n wR]
  by_cases hL0 : csL = 0 <;> by_cases hR0 : csR = 0
  · subst hL0; subst hR0; simp only [k1_zero_left, zero_mul]; ring
  · subst hL0
    have hEL_tan : tangentialProj n (matVec3 (waveConstitutive rhoL cpL 0 EL) n) = 0 := by
      rw [waveConstitutive_def, lameMu_zero_cs]
      exact tangentialProj_isotropicConstitutive_acoustic _ EL n n (Or.inl rfl)
    have hHL_tan : tangentialProj n (matVec3 (waveConstitutive rhoL cpL 0 HL) n) = 0 := by
      rw [waveConstitutive_def, lameMu_zero_cs]
      exact tangentialProj_isotropicConstitutive_acoustic _ HL n n (Or.inl rfl)
    simp only [k1_zero_left, zero_mul, mul_zero, add_zero, zero_add, zero_smul, smul_zero,
      sub_zero, zero_sub, hEL_tan, hHL_tan, inner_zero_left, inner_zero_right, inner_neg_left]
    have h1 := inner_tangentialProj_right_eq_neg_dot hn
    have h2 := inner_tangentialProj_eq_neg_dot hn
    rw [h1 (matVec3 (waveConstitutive rhoR cpR csR HR) n)
        (matVec3 (waveConstitutive rhoR cpR csR ER) n),
      h2 (matVec3 (waveConstitutive rhoR cpR csR ER) n) wR,
      h1 (matVec3 (waveConstitutive rhoR cpR csR ER) n)
        (matVec3 (waveConstitutive rhoR cpR csR HR) n),
      h1 (matVec3 (waveConstitutive rhoR cpR csR ER) n) wR,
      real_inner_comm (tangentialProj n (matVec3 (waveConstitutive rhoR cpR csR HR) n))
        (tangentialProj n (matVec3 (waveConstitutive rhoR cpR csR ER) n))]; ring
  · subst hR0
    have hER_tan : tangentialProj n (matVec3 (waveConstitutive rhoR cpR 0 ER) n) = 0 := by
      rw [waveConstitutive_def, lameMu_zero_cs]
      exact tangentialProj_isotropicConstitutive_acoustic _ ER n n (Or.inl rfl)
    have hHR_tan : tangentialProj n (matVec3 (waveConstitutive rhoR cpR 0 HR) n) = 0 := by
      rw [waveConstitutive_def, lameMu_zero_cs]
      exact tangentialProj_isotropicConstitutive_acoustic _ HR n n (Or.inl rfl)
    simp only [k1_zero_left, zero_mul, mul_zero, add_zero, zero_add, zero_smul, smul_zero,
      sub_zero, hER_tan, hHR_tan, inner_zero_left, inner_zero_right]
    have h1 := inner_tangentialProj_right_eq_neg_dot hn
    have h2 := inner_tangentialProj_eq_neg_dot hn
    rw [h1 (matVec3 (waveConstitutive rhoL cpL csL HL) n)
        (matVec3 (waveConstitutive rhoL cpL csL EL) n),
      h2 (matVec3 (waveConstitutive rhoL cpL csL EL) n) wL,
      h1 (matVec3 (waveConstitutive rhoL cpL csL EL) n)
        (matVec3 (waveConstitutive rhoL cpL csL HL) n),
      h1 (matVec3 (waveConstitutive rhoL cpL csL EL) n) wL,
      real_inner_comm (tangentialProj n (matVec3 (waveConstitutive rhoL cpL csL HL) n))
        (tangentialProj n (matVec3 (waveConstitutive rhoL cpL csL EL) n))]; ring
  · have hk1_eq : k1 rhoR csR rhoL csL = k1 rhoL csL rhoR csR := by
      rw [k1_of_ne_zero hR0, k1_of_ne_zero hL0, add_comm]
    have hTan := ea_tan_cancel_eq hn (rhoL * csL) (rhoR * csR)
      (matVec3 (waveConstitutive rhoL cpL csL EL) n)
      (matVec3 (waveConstitutive rhoR cpR csR ER) n)
      (matVec3 (waveConstitutive rhoL cpL csL HL) n)
      (matVec3 (waveConstitutive rhoR cpR csR HR) n) vL vR wL wR
    simp only [inner_neg_left, inner_add_left, inner_sub_left, inner_smul_left,
      inner_add_right, inner_sub_right, inner_smul_right, starRingEnd_apply, star_trivial]
      at hTan ⊢
    rw [hk1_eq]; linear_combination k1 rhoL csL rhoR csR * hTan

/-- **Rewritten adjoint velocity flux identity** (lines 1861–1864) on any elastic side
(`cs⁻ ≠ 0`). -/
theorem ea_adjVelFlux_sub {rhoMinus cpMinus csMinus rhoPlus cpPlus csPlus : ℝ}
    (hp : rhoMinus * cpMinus + rhoPlus * cpPlus ≠ 0)
    (hs : rhoMinus * csMinus + rhoPlus * csPlus ≠ 0) (hcs : csMinus ≠ 0)
    {nMinus : EuclideanSpace ℝ (Fin 3)} (hn : ‖nMinus‖ = 1)
    (HMinus HPlus : Matrix (Fin 3) (Fin 3) ℝ) (wMinus wPlus : EuclideanSpace ℝ (Fin 3)) :
    eaAdjVelFlux rhoMinus cpMinus csMinus rhoPlus cpPlus csPlus nMinus (-nMinus)
        HMinus HPlus wMinus wPlus - symPart (outerVec3 nMinus wMinus) =
      eaAdjVelFluxSub rhoMinus cpMinus csMinus rhoPlus cpPlus csPlus nMinus (-nMinus)
        HMinus HPlus wMinus wPlus := by
  have hk0 := k0_mul_denom hp
  have hk1 : k1 rhoMinus csMinus rhoPlus csPlus * (rhoMinus * csMinus + rhoPlus * csPlus) = 1 := by
    rw [k1_of_ne_zero hcs]; exact one_div_mul_cancel hs
  rw [symPart_outerVec3_decomp hn wMinus, eaAdjVelFlux_def, eaAdjVelFluxSub_def]
  simp only [two_smul_meanVec3, jumpVec3_opposite, diffVec3_def,
    inner_add_right, inner_smul_right, tangentialProj_add, tangentialProj_smul,
    tangentialProj_sub, outerVec3_add_right, outerVec3_sub_right, outerVec3_smul_right,
    symPart_add, symPart_sub, symPart_smul,
    real_inner_comm wMinus nMinus, real_inner_comm wPlus nMinus]
  ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination
    (⟪wMinus, nMinus⟫ * outerVec3 nMinus nMinus i j) * hk0 -
    (symPart (outerVec3 nMinus (tangentialProj nMinus wMinus)) i j) * hk1

/-- Acoustic-side counterpart (`cs⁻ = 0`, lines 1861–1864). -/
theorem ea_adjVelFlux_sub_frobInner_acoustic {rhoMinus cpMinus rhoPlus cpPlus csPlus : ℝ}
    (hp : rhoMinus * cpMinus + rhoPlus * cpPlus ≠ 0)
    {nMinus : EuclideanSpace ℝ (Fin 3)} (hn : ‖nMinus‖ = 1)
    (HMinus HPlus EMinus : Matrix (Fin 3) (Fin 3) ℝ) (wMinus wPlus : EuclideanSpace ℝ (Fin 3)) :
    frobInner (eaAdjVelFlux rhoMinus cpMinus 0 rhoPlus cpPlus csPlus nMinus (-nMinus)
          HMinus HPlus wMinus wPlus - symPart (outerVec3 nMinus wMinus))
        (waveConstitutive rhoMinus cpMinus 0 EMinus) =
      frobInner (eaAdjVelFluxSub rhoMinus cpMinus 0 rhoPlus cpPlus csPlus nMinus (-nMinus)
          HMinus HPlus wMinus wPlus) (waveConstitutive rhoMinus cpMinus 0 EMinus) := by
  have hk0 := k0_mul_denom hp
  have hTanZero : frobInner (symPart (outerVec3 nMinus (tangentialProj nMinus wMinus))) 1 = 0 := by
    rw [frobInner_symPart_outerVec3 Matrix.isSymm_one, matVec3_one, inner_normal_tangentialProj]
  have hWave : waveConstitutive rhoMinus cpMinus 0 EMinus =
      (lameLambda rhoMinus cpMinus 0 * Matrix.trace EMinus) • 1 := by
    simp [waveConstitutive_def, isotropicConstitutive_def]
  rw [hWave, symPart_outerVec3_decomp hn wMinus, eaAdjVelFlux_def, eaAdjVelFluxSub_def]
  simp only [k1_zero_left, zero_mul, zero_smul, sub_zero, add_zero, two_smul_meanVec3,
    jumpVec3_opposite, inner_add_right, inner_smul_right, frobInner_smul_right, frobInner_sub_left,
    frobInner_smul_left, frobInner_outerVec3_self_one hn, hTanZero, mul_one,
    real_inner_comm wMinus nMinus, real_inner_comm wPlus nMinus]
  linear_combination
    (lameLambda rhoMinus cpMinus 0 * Matrix.trace EMinus * ⟪wMinus, nMinus⟫) * hk0

/-- **Rewritten adjoint traction flux identity** (lines 1865–1868) on BOTH elastic and acoustic
sides. -/
theorem ea_adjStressFlux_sub {rhoMinus cpMinus csMinus rhoPlus cpPlus csPlus : ℝ}
    (hp : rhoMinus * cpMinus + rhoPlus * cpPlus ≠ 0)
    (hs : csMinus ≠ 0 → rhoMinus * csMinus + rhoPlus * csPlus ≠ 0)
    {nMinus : EuclideanSpace ℝ (Fin 3)} (hn : ‖nMinus‖ = 1)
    (HMinus HPlus : Matrix (Fin 3) (Fin 3) ℝ) (wMinus wPlus : EuclideanSpace ℝ (Fin 3)) :
    eaAdjStressFlux rhoMinus cpMinus csMinus rhoPlus cpPlus csPlus nMinus (-nMinus)
        HMinus HPlus wMinus wPlus -
      matVec3 (waveConstitutive rhoMinus cpMinus csMinus HMinus) nMinus =
      eaAdjStressFluxSub rhoMinus cpMinus csMinus rhoPlus cpPlus csPlus nMinus (-nMinus)
        HMinus HPlus wMinus wPlus := by
  have hk0 := k0_mul_denom hp
  have hDecomp : ∀ u : EuclideanSpace ℝ (Fin 3),
      u = ⟪nMinus, u⟫ • nMinus - tangentialProj nMinus u := fun u ↦ by
    rw [tangentialProj_eq_of_norm_eq_one hn u]; abel
  conv_lhs => rw [hDecomp (matVec3 (waveConstitutive rhoMinus cpMinus csMinus HMinus) nMinus)]
  rw [eaAdjStressFlux_def, eaAdjStressFluxSub_def]
  simp only [jumpTensor3_opposite, jumpVec3_opposite, diffVec3_def,
    matVec3_add_left, matVec3_smul_left, inner_add_right, inner_sub_right, inner_smul_right,
    tangentialProj_add, tangentialProj_sub, tangentialProj_smul]
  by_cases hcs : csMinus = 0
  · subst hcs
    have hTan0 : tangentialProj nMinus
        (matVec3 (waveConstitutive rhoMinus cpMinus 0 HMinus) nMinus) = 0 := by
      rw [waveConstitutive_def, lameMu_zero_cs]
      exact tangentialProj_isotropicConstitutive_acoustic _ HMinus nMinus nMinus (Or.inl rfl)
    simp only [k1_zero_left, zero_mul, mul_zero, zero_smul, sub_zero, add_zero, hTan0]
    ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination
      (⟪nMinus, matVec3 (waveConstitutive rhoMinus cpMinus 0 HMinus) nMinus⟫ * nMinus i) * hk0
  · have hk1 : k1 rhoMinus csMinus rhoPlus csPlus *
        (rhoMinus * csMinus + rhoPlus * csPlus) = 1 := by
      rw [k1_of_ne_zero hcs]; exact one_div_mul_cancel (hs hcs)
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination
      (⟪nMinus, matVec3 (waveConstitutive rhoMinus cpMinus csMinus HMinus) nMinus⟫ *
        nMinus i) * hk0 -
      (tangentialProj nMinus
        (matVec3 (waveConstitutive rhoMinus cpMinus csMinus HMinus) nMinus) i) * hk1

/-- Exterior forward and adjoint traction states on `Γ` (lines 1796–1805 and 1874–1882). -/
@[expose] noncomputable def eaForwardExteriorTraction (rho cp cs : ℝ)
    (nMinus tBC : EuclideanSpace ℝ (Fin 3)) (EMinus : Matrix (Fin 3) (Fin 3) ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  let trMinus := matVec3 (waveConstitutive rho cp cs EMinus) nMinus
  if cs = 0 then (-2 * ⟪nMinus, tBC - trMinus⟫) • nMinus - trMinus else (-2 : ℝ) • tBC + trMinus
theorem eaForwardExteriorTraction_def :
    @eaForwardExteriorTraction = fun rho cp cs nMinus tBC EMinus ↦
      let trMinus := matVec3 (waveConstitutive rho cp cs EMinus) nMinus
      if cs = 0 then (-2 * ⟪nMinus, tBC - trMinus⟫) • nMinus - trMinus
      else (-2 : ℝ) • tBC + trMinus := rfl

/-- Exterior adjoint traction state on free-surface (`c_s ≠ 0`) or pressure-release (`c_s = 0`). -/
@[expose]
noncomputable def eaAdjExteriorTraction (rho cp cs : ℝ) (nMinus : EuclideanSpace ℝ (Fin 3))
    (HMinus : Matrix (Fin 3) (Fin 3) ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let trMinus := matVec3 (waveConstitutive rho cp cs HMinus) nMinus
  if cs = 0 then -trMinus + (2 * ⟪nMinus, trMinus⟫) • nMinus else trMinus
theorem eaAdjExteriorTraction_def :
    @eaAdjExteriorTraction = fun rho cp cs nMinus HMinus ↦
      let trMinus := matVec3 (waveConstitutive rho cp cs HMinus) nMinus
      if cs = 0 then -trMinus + (2 * ⟪nMinus, trMinus⟫) • nMinus else trMinus := rfl

theorem eaForwardExteriorTraction_jump_eq_zero {rho cp cs : ℝ}
    {nMinus tBC : EuclideanSpace ℝ (Fin 3)} {EMinus : Matrix (Fin 3) (Fin 3) ℝ}
    (hBC_el : cs ≠ 0 → matVec3 (waveConstitutive rho cp cs EMinus) nMinus = tBC)
    (hBC_ac : cs = 0 → ⟪nMinus, matVec3 (waveConstitutive rho cp cs EMinus) nMinus⟫ =
      ⟪nMinus, tBC⟫) :
    matVec3 (waveConstitutive rho cp cs EMinus) nMinus +
      eaForwardExteriorTraction rho cp cs nMinus tBC EMinus = 0 := by
  rw [eaForwardExteriorTraction_def]; dsimp only; split_ifs with hcs
  · have hsub : ⟪nMinus, tBC - matVec3 (waveConstitutive rho cp cs EMinus) nMinus⟫ = 0 := by
      rw [inner_sub_right, hBC_ac hcs, sub_self]
    rw [hsub, mul_zero, zero_smul, zero_sub, add_neg_cancel]
  · rw [hBC_el hcs]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply]; ring

theorem eaForwardExteriorTraction_zero_eq_adj (rho cp cs : ℝ)
    (nMinus : EuclideanSpace ℝ (Fin 3)) (HMinus : Matrix (Fin 3) (Fin 3) ℝ) :
    eaForwardExteriorTraction rho cp cs nMinus 0 HMinus =
      eaAdjExteriorTraction rho cp cs nMinus HMinus := by
  rw [eaForwardExteriorTraction_def, eaAdjExteriorTraction_def]; dsimp only; split_ifs with hcs
  · ext i; simp only [zero_sub, inner_neg_right, PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply,
      PiLp.smul_apply, smul_eq_mul]; ring
  · simp

/-- Explicit constitutive inversion for `c_p`-variation state-equation substitution:
`C(α I) = (2 ρ c_p c̃_p tr(H)) I` when `α = 2 c_p c̃_p tr(H) / (3 c_p² - 4 c_s²)`. -/
theorem waveConstitutive_cp_deriv_inv {rho cp cs : ℝ} (hbulk : 3 * cp ^ 2 - 4 * cs ^ 2 ≠ 0)
    (cTilde : ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    waveConstitutive rho cp cs
        (((2 * cp * cTilde * Matrix.trace H) / (3 * cp ^ 2 - 4 * cs ^ 2)) •
          (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
      (2 * rho * cp * cTilde * Matrix.trace H) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  simp only [waveConstitutive_def, isotropicConstitutive_apply, lameLambda_def, lameMu_def,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, Matrix.smul_apply,
    smul_eq_mul]
  have h1 : rho * (cp ^ 2 - 2 * cs ^ 2) *
        (2 * cp * cTilde * Matrix.trace H / (3 * cp ^ 2 - 4 * cs ^ 2) * 3) *
        (1 : Matrix (Fin 3) (Fin 3) ℝ) i j +
      2 * (rho * cs ^ 2) *
        (2 * cp * cTilde * Matrix.trace H / (3 * cp ^ 2 - 4 * cs ^ 2) *
          (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) =
      (3 * cp ^ 2 - 4 * cs ^ 2) *
        (2 * rho * cp * cTilde * Matrix.trace H * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) /
        (3 * cp ^ 2 - 4 * cs ^ 2) := by ring
  rw [h1, mul_div_cancel_left₀ _ hbulk]

/-- Explicit constitutive inversion for `c_s`-variation state-equation substitution:
`C((2 c̃_s / c_s)(H - (c_p² / (3 c_p² - 4 c_s²)) tr(H) I)) = 4 ρ c_s c̃_s (H - tr(H) I)`. -/
theorem waveConstitutive_cs_deriv_inv {rho cp cs : ℝ} (hcs : cs ≠ 0)
    (hbulk : 3 * cp ^ 2 - 4 * cs ^ 2 ≠ 0) (cTilde : ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    waveConstitutive rho cp cs
        ((2 * cTilde / cs) •
          (H - ((cp ^ 2 / (3 * cp ^ 2 - 4 * cs ^ 2)) * Matrix.trace H) •
            (1 : Matrix (Fin 3) (Fin 3) ℝ))) =
      (4 * rho * cs * cTilde) • (H - Matrix.trace H • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  ext i j
  simp only [waveConstitutive_def, isotropicConstitutive_apply, lameLambda_def, lameMu_def,
    Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat,
    Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  set d := 3 * cp ^ 2 - 4 * cs ^ 2
  have hd : d ≠ 0 := hbulk
  have htr : Matrix.trace H - cp ^ 2 / d * Matrix.trace H * 3 =
      (-4 * cs ^ 2 * Matrix.trace H) / d := by
    apply mul_left_cancel₀ hd
    calc d * (Matrix.trace H - cp ^ 2 / d * Matrix.trace H * 3)
        = d * Matrix.trace H - 3 * (d * (cp ^ 2 / d)) * Matrix.trace H := by ring
      _ = d * Matrix.trace H - 3 * cp ^ 2 * Matrix.trace H := by rw [mul_div_cancel₀ _ hd]
      _ = -4 * cs ^ 2 * Matrix.trace H := by simp only [d]; ring
      _ = d * ((-4 * cs ^ 2 * Matrix.trace H) / d) := (mul_div_cancel₀ _ hd).symm
  rw [htr]
  apply mul_left_cancel₀ hcs
  apply mul_left_cancel₀ hd
  calc d * (cs * (rho * (cp ^ 2 - 2 * cs ^ 2) *
          (2 * cTilde / cs * (-4 * cs ^ 2 * Matrix.trace H / d)) *
          (1 : Matrix (Fin 3) (Fin 3) ℝ) i j +
        2 * (rho * cs ^ 2) *
          (2 * cTilde / cs *
            (H i j - cp ^ 2 / d * Matrix.trace H * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j))))
      = (rho * cp ^ 2 - 2 * (rho * cs ^ 2)) *
          ((cs * (2 * cTilde / cs)) * (d * (-4 * cs ^ 2 * Matrix.trace H / d))) *
          (1 : Matrix (Fin 3) (Fin 3) ℝ) i j +
        2 * (rho * cs ^ 2) * (cs * (2 * cTilde / cs)) *
          (d * H i j - (d * (cp ^ 2 / d)) * Matrix.trace H *
            (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) := by ring
    _ = (rho * cp ^ 2 - 2 * (rho * cs ^ 2)) *
          ((2 * cTilde) * (-4 * cs ^ 2 * Matrix.trace H)) *
          (1 : Matrix (Fin 3) (Fin 3) ℝ) i j +
        2 * (rho * cs ^ 2) * (2 * cTilde) *
          (d * H i j - cp ^ 2 * Matrix.trace H *
            (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) := by
      rw [mul_div_cancel₀ _ hcs, mul_div_cancel₀ _ hd, mul_div_cancel₀ _ hd]
    _ = d * (cs * (4 * rho * cs * cTilde *
          (H i j - Matrix.trace H * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j))) := by
      simp only [d]; ring

/-- Counterexample demonstrating that the strong-form adjoint velocity flux rewrite (lines
1861–1864) fails as a raw `3 × 3` matrix equality on acoustic sides (`c_s⁻ = 0`) whenever `w⁻` has
a nonzero tangential component (while holding after Frobenius contraction with `C⁻ Ẽ⁻` in
`ea_adjVelFlux_sub_frobInner_acoustic`). -/
theorem ea_adjVelFlux_sub_acoustic_counterexample :
    let nz : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
    let wx : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    eaAdjVelFlux 1 2 0 1 2 0 nz (-nz) 0 0 wx 0 - symPart (outerVec3 nz wx) ≠
      eaAdjVelFluxSub 1 2 0 1 2 0 nz (-nz) 0 0 wx 0 := by
  intro nz wx hEq
  have h20 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 2 0) hEq
  simp [eaAdjVelFlux, eaAdjVelFluxSub, symPart_apply, outerVec3_apply, waveConstitutive,
    isotropicConstitutive, jumpTensor3, jumpVec3, meanVec3, k0, k1,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, nz, wx] at h20

/-- Forward upwind velocity flux on an exterior traction boundary face `Γ` (lines 1758–1805),
with continuously extended material parameters and exterior ghost traction
`eaForwardExteriorTraction` (and `v⁺ = v⁻`, so `⟦v⟧ = 0` and `[v] = 0`). -/
@[expose] noncomputable def eaForwardBdyVelFlux (rho cp cs : ℝ)
    (n tBC : EuclideanSpace ℝ (Fin 3)) (EM : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let jS := matVec3 (waveConstitutive rho cp cs EM) n + eaForwardExteriorTraction rho cp cs n tBC EM
  (-k0 rho cp rho cp * ⟪n, jS⟫) • outerVec3 n n +
    k1 rho cs rho cs • symPart (outerVec3 n (tangentialProj n jS))

theorem eaForwardBdyVelFlux_def (rho cp cs : ℝ)
    (n tBC : EuclideanSpace ℝ (Fin 3)) (EM : Matrix (Fin 3) (Fin 3) ℝ) :
    eaForwardBdyVelFlux rho cp cs n tBC EM =
      let jS := matVec3 (waveConstitutive rho cp cs EM) n +
        eaForwardExteriorTraction rho cp cs n tBC EM
      (-k0 rho cp rho cp * ⟪n, jS⟫) • outerVec3 n n +
        k1 rho cs rho cs • symPart (outerVec3 n (tangentialProj n jS)) := rfl

/-- Forward upwind stress/traction flux on an exterior traction boundary face `Γ`. -/
@[expose] noncomputable def eaForwardBdyStressFlux (rho cp cs : ℝ)
    (n tBC : EuclideanSpace ℝ (Fin 3)) (EM : Matrix (Fin 3) (Fin 3) ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  let jS := matVec3 (waveConstitutive rho cp cs EM) n + eaForwardExteriorTraction rho cp cs n tBC EM
  (-k0 rho cp rho cp * ⟪n, jS⟫ * (rho * cp)) • n +
    (k1 rho cs rho cs * rho * cs) • tangentialProj n jS

theorem eaForwardBdyStressFlux_def (rho cp cs : ℝ)
    (n tBC : EuclideanSpace ℝ (Fin 3)) (EM : Matrix (Fin 3) (Fin 3) ℝ) :
    eaForwardBdyStressFlux rho cp cs n tBC EM =
      let jS := matVec3 (waveConstitutive rho cp cs EM) n +
        eaForwardExteriorTraction rho cp cs n tBC EM
      (-k0 rho cp rho cp * ⟪n, jS⟫ * (rho * cp)) • n +
        (k1 rho cs rho cs * rho * cs) • tangentialProj n jS := rfl

/-- Single-sided forward DG exterior boundary-face pairing on `Γ` (Eq. (49) RHS on `Γ`). -/
@[expose] noncomputable def eaForwardExteriorBoundaryTerm (rho cp cs : ℝ)
    (n tBC : EuclideanSpace ℝ (Fin 3)) (EM HM : Matrix (Fin 3) (Fin 3) ℝ)
    (wM : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  frobInner (eaForwardBdyVelFlux rho cp cs n tBC EM) (waveConstitutive rho cp cs HM) +
    ⟪eaForwardBdyStressFlux rho cp cs n tBC EM, wM⟫

theorem eaForwardExteriorBoundaryTerm_def (rho cp cs : ℝ)
    (n tBC : EuclideanSpace ℝ (Fin 3)) (EM HM : Matrix (Fin 3) (Fin 3) ℝ)
    (wM : EuclideanSpace ℝ (Fin 3)) :
    eaForwardExteriorBoundaryTerm rho cp cs n tBC EM HM wM =
      frobInner (eaForwardBdyVelFlux rho cp cs n tBC EM) (waveConstitutive rho cp cs HM) +
        ⟪eaForwardBdyStressFlux rho cp cs n tBC EM, wM⟫ := rfl

/-- Adjoint downwind velocity flux on an exterior traction boundary face `Γ` (lines 1836–1882),
with `w⁺ = w⁻` and exterior adjoint traction `eaAdjExteriorTraction`. -/
@[expose] noncomputable def eaAdjBdyVelFlux (rho cp cs : ℝ)
    (n : EuclideanSpace ℝ (Fin 3)) (HM : Matrix (Fin 3) (Fin 3) ℝ)
    (wM : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  let jCH := matVec3 (waveConstitutive rho cp cs HM) n + eaAdjExteriorTraction rho cp cs n HM
  let meanZpW := (2 : ℝ) • meanVec3 ((rho * cp) • wM) ((rho * cp) • wM)
  let meanZsW := (2 : ℝ) • meanVec3 ((rho * cs) • wM) ((rho * cs) • wM)
  (k0 rho cp rho cp * (⟪n, jCH⟫ + ⟪n, meanZpW⟫)) • outerVec3 n n -
    k1 rho cs rho cs • symPart (outerVec3 n (tangentialProj n jCH)) -
    k1 rho cs rho cs • symPart (outerVec3 n (tangentialProj n meanZsW))

theorem eaAdjBdyVelFlux_def (rho cp cs : ℝ)
    (n : EuclideanSpace ℝ (Fin 3)) (HM : Matrix (Fin 3) (Fin 3) ℝ)
    (wM : EuclideanSpace ℝ (Fin 3)) :
    eaAdjBdyVelFlux rho cp cs n HM wM =
      let jCH := matVec3 (waveConstitutive rho cp cs HM) n + eaAdjExteriorTraction rho cp cs n HM
      let meanZpW := (2 : ℝ) • meanVec3 ((rho * cp) • wM) ((rho * cp) • wM)
      let meanZsW := (2 : ℝ) • meanVec3 ((rho * cs) • wM) ((rho * cs) • wM)
      (k0 rho cp rho cp * (⟪n, jCH⟫ + ⟪n, meanZpW⟫)) • outerVec3 n n -
        k1 rho cs rho cs • symPart (outerVec3 n (tangentialProj n jCH)) -
        k1 rho cs rho cs • symPart (outerVec3 n (tangentialProj n meanZsW)) := rfl

/-- Adjoint downwind stress/traction flux on an exterior traction boundary face `Γ` (lines
1844–1882), using `C⁺ H⁺ n⁻ = -C⁺ H⁺ n⁺ = -eaAdjExteriorTraction`. -/
@[expose] noncomputable def eaAdjBdyStressFlux (rho cp cs : ℝ)
    (n : EuclideanSpace ℝ (Fin 3)) (HM : Matrix (Fin 3) (Fin 3) ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  let trM := matVec3 (waveConstitutive rho cp cs HM) n
  let trP := -eaAdjExteriorTraction rho cp cs n HM
  let wCombP := (rho * cp) • trM + (rho * cp) • trP
  let wCombS := (rho * cs) • trM + (rho * cs) • trP
  (k0 rho cp rho cp * ⟪n, wCombP⟫) • n - k1 rho cs rho cs • tangentialProj n wCombS

theorem eaAdjBdyStressFlux_def (rho cp cs : ℝ)
    (n : EuclideanSpace ℝ (Fin 3)) (HM : Matrix (Fin 3) (Fin 3) ℝ) :
    eaAdjBdyStressFlux rho cp cs n HM =
      let trM := matVec3 (waveConstitutive rho cp cs HM) n
      let trP := -eaAdjExteriorTraction rho cp cs n HM
      let wCombP := (rho * cp) • trM + (rho * cp) • trP
      let wCombS := (rho * cs) • trM + (rho * cs) • trP
      (k0 rho cp rho cp * ⟪n, wCombP⟫) • n - k1 rho cs rho cs • tangentialProj n wCombS := rfl

/-- On a traction boundary `Γ` (`w⁺ = w⁻`, `C⁺ H⁺ n⁺ = eaAdjExteriorTraction`), the adjoint
stress numerical flux `(C H_h)^† n⁻` vanishes identically on both elastic and acoustic sides. -/
theorem eaAdjBdyStressFlux_eq_zero {rho cp cs : ℝ} {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    (HM : Matrix (Fin 3) (Fin 3) ℝ) : eaAdjBdyStressFlux rho cp cs n HM = 0 := by
  have hNormSq : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  unfold eaAdjBdyStressFlux eaAdjExteriorTraction
  by_cases hcs : cs = 0
  · subst hcs
    simp only [↓reduceIte, k1_zero_left, zero_smul, sub_zero, inner_add_right, inner_smul_right,
      inner_neg_right, hNormSq, mul_one]
    have h0 : (rho * cp * ⟪n, matVec3 (waveConstitutive rho cp 0 HM) n⟫ +
        rho * cp * -(-⟪n, matVec3 (waveConstitutive rho cp 0 HM) n⟫ +
          2 * ⟪n, matVec3 (waveConstitutive rho cp 0 HM) n⟫)) = 0 := by ring
    rw [h0, mul_zero, zero_smul]
  · simp only [hcs, ↓reduceIte, smul_neg, add_neg_cancel, inner_zero_right, mul_zero, zero_smul,
      tangentialProj_def, cross3_zero_right, smul_zero, sub_self]

/-- Single-sided adjoint DG exterior boundary-face pairing on `Γ` (Eq. (52) RHS on `Γ`). -/
@[expose] noncomputable def eaAdjExteriorBoundaryTerm (rho cp cs : ℝ)
    (n : EuclideanSpace ℝ (Fin 3)) (HM : Matrix (Fin 3) (Fin 3) ℝ)
    (wM : EuclideanSpace ℝ (Fin 3)) (EM : Matrix (Fin 3) (Fin 3) ℝ)
    (vM : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  frobInner (eaAdjBdyVelFlux rho cp cs n HM wM) (waveConstitutive rho cp cs EM) +
    ⟪eaAdjBdyStressFlux rho cp cs n HM, vM⟫

theorem eaAdjExteriorBoundaryTerm_def (rho cp cs : ℝ)
    (n : EuclideanSpace ℝ (Fin 3)) (HM : Matrix (Fin 3) (Fin 3) ℝ)
    (wM : EuclideanSpace ℝ (Fin 3)) (EM : Matrix (Fin 3) (Fin 3) ℝ)
    (vM : EuclideanSpace ℝ (Fin 3)) :
    eaAdjExteriorBoundaryTerm rho cp cs n HM wM EM vM =
      frobInner (eaAdjBdyVelFlux rho cp cs n HM wM) (waveConstitutive rho cp cs EM) +
        ⟪eaAdjBdyStressFlux rho cp cs n HM, vM⟫ := rfl

/-- **Exterior traction boundary-face duality** linking `eaForwardExteriorTraction` (lines
1796–1805, with homogeneous state variation `tBC = 0`) to `eaAdjExteriorTraction` (lines
1874–1882) on both elastic (`c_s ≠ 0`) and acoustic (`c_s = 0`) boundary faces. -/
theorem ea_exterior_face_duality {rho cp cs : ℝ} {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    {EM HM : Matrix (Fin 3) (Fin 3) ℝ} (hEM : EM.IsSymm) (hHM : HM.IsSymm)
    (vM wM : EuclideanSpace ℝ (Fin 3)) :
    eaForwardExteriorBoundaryTerm rho cp cs n 0 EM HM wM =
      -eaAdjExteriorBoundaryTerm rho cp cs n HM wM EM vM := by
  have hNormSq : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hSE := waveConstitutive_isSymm rho cp cs hEM
  have hSH := waveConstitutive_isSymm rho cp cs hHM
  rw [eaForwardExteriorBoundaryTerm, eaAdjExteriorBoundaryTerm, eaAdjBdyStressFlux_eq_zero hn,
    inner_zero_left, add_zero]
  unfold eaForwardBdyVelFlux eaForwardBdyStressFlux eaAdjBdyVelFlux
    eaForwardExteriorTraction eaAdjExteriorTraction
  by_cases hcs : cs = 0
  · subst hcs
    simp only [↓reduceIte, k1_zero_left, zero_mul, zero_smul, add_zero, sub_zero,
      frobInner_smul_left, frobInner_outerVec3_self, inner_smul_left, starRingEnd_apply,
      star_trivial, two_smul_meanVec3, inner_add_right, inner_sub_right, inner_neg_right,
      inner_smul_right, hNormSq, mul_one, zero_sub]
    ring
  · simp only [hcs, ↓reduceIte, smul_zero, zero_add, frobInner_add_left, frobInner_sub_left,
      frobInner_smul_left, frobInner_outerVec3_self, frobInner_symPart_outerVec3 hSH,
      frobInner_symPart_outerVec3 hSE, inner_add_left, inner_smul_left, starRingEnd_apply,
      star_trivial, two_smul_meanVec3, inner_add_right, inner_smul_right,
      tangentialProj_add, tangentialProj_smul]
    rw [real_inner_comm (tangentialProj n (matVec3 (waveConstitutive rho cp cs EM) n))
        (matVec3 (waveConstitutive rho cp cs HM) n),
      inner_tangentialProj_left n (matVec3 (waveConstitutive rho cp cs EM) n)
        (matVec3 (waveConstitutive rho cp cs HM) n),
      inner_tangentialProj_left n (matVec3 (waveConstitutive rho cp cs EM) n) wM]
    ring

/-- Affine state-variation expansion of `eaForwardExteriorBoundaryTerm` along `EM + s • ET`. -/
theorem eaForwardExteriorBoundaryTerm_add_state (rho cp cs : ℝ)
    (n tBC : EuclideanSpace ℝ (Fin 3)) (EM ET HM : Matrix (Fin 3) (Fin 3) ℝ)
    (wM : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    eaForwardExteriorBoundaryTerm rho cp cs n tBC (EM + s • ET) HM wM =
      eaForwardExteriorBoundaryTerm rho cp cs n tBC EM HM wM +
        s * eaForwardExteriorBoundaryTerm rho cp cs n 0 ET HM wM := by
  have hC : waveConstitutive rho cp cs (EM + s • ET) =
      waveConstitutive rho cp cs EM + s • waveConstitutive rho cp cs ET := by
    ext i j
    simp only [waveConstitutive_def, isotropicConstitutive_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]; ring
  have hmv : matVec3 (waveConstitutive rho cp cs (EM + s • ET)) n =
      matVec3 (waveConstitutive rho cp cs EM) n +
        s • matVec3 (waveConstitutive rho cp cs ET) n := by
    rw [hC, matVec3_add_left, matVec3_smul_left]
  have hjS :
      matVec3 (waveConstitutive rho cp cs (EM + s • ET)) n +
          eaForwardExteriorTraction rho cp cs n tBC (EM + s • ET) =
        (matVec3 (waveConstitutive rho cp cs EM) n +
          eaForwardExteriorTraction rho cp cs n tBC EM) +
        s • (matVec3 (waveConstitutive rho cp cs ET) n +
          eaForwardExteriorTraction rho cp cs n 0 ET) := by
    unfold eaForwardExteriorTraction
    rw [hmv]
    by_cases hcs : cs = 0
    · simp only [hcs, ↓reduceIte, zero_sub, inner_sub_right, inner_add_right, inner_neg_right,
        inner_smul_right]
      ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · simp only [hcs, ↓reduceIte, smul_zero, zero_add]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  unfold eaForwardExteriorBoundaryTerm eaForwardBdyVelFlux eaForwardBdyStressFlux
  dsimp only
  rw [hjS]
  simp only [inner_add_right, inner_smul_right, tangentialProj_add, tangentialProj_smul,
    outerVec3_add_right, outerVec3_smul_right, symPart_add, symPart_smul,
    frobInner_add_left, frobInner_smul_left, inner_add_left, inner_smul_left,
    starRingEnd_apply, star_trivial]
  ring

/-- Linearity of `eaForwardExteriorBoundaryTerm` in adjoint test functions `(HM, wM)`. -/
theorem eaForwardExteriorBoundaryTerm_add_adj (rho cp cs : ℝ)
    (n tBC : EuclideanSpace ℝ (Fin 3)) (EM HM HT : Matrix (Fin 3) (Fin 3) ℝ)
    (wM wT : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    eaForwardExteriorBoundaryTerm rho cp cs n tBC EM (HM + s • HT) (wM + s • wT) =
      eaForwardExteriorBoundaryTerm rho cp cs n tBC EM HM wM +
        s * eaForwardExteriorBoundaryTerm rho cp cs n tBC EM HT wT := by
  have hC : waveConstitutive rho cp cs (HM + s • HT) =
      waveConstitutive rho cp cs HM + s • waveConstitutive rho cp cs HT := by
    ext i j
    simp only [waveConstitutive_def, isotropicConstitutive_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]; ring
  simp only [eaForwardExteriorBoundaryTerm, hC, frobInner_add_right, frobInner_smul_right,
    inner_add_right, inner_smul_right]; ring

/-- Linearity of `eaForwardBoundaryTerm` in state variables `(EM, EP, vM, vP)`. -/
theorem eaForwardBoundaryTerm_add_state (rhoM cpM csM rhoP cpP csP : ℝ)
    (nM nP : EuclideanSpace ℝ (Fin 3)) (EM EP ETM ETP : Matrix (Fin 3) (Fin 3) ℝ)
    (vM vP vTM vTP : EuclideanSpace ℝ (Fin 3)) (HM : Matrix (Fin 3) (Fin 3) ℝ)
    (wM : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    eaForwardBoundaryTerm rhoM cpM csM rhoP cpP csP nM nP (EM + s • ETM) (EP + s • ETP)
        (vM + s • vTM) (vP + s • vTP) HM wM =
      eaForwardBoundaryTerm rhoM cpM csM rhoP cpP csP nM nP EM EP vM vP HM wM +
        s * eaForwardBoundaryTerm rhoM cpM csM rhoP cpP csP nM nP ETM ETP vTM vTP HM wM := by
  have hC : ∀ (r p q : ℝ) (A B : Matrix (Fin 3) (Fin 3) ℝ),
      waveConstitutive r p q (A + s • B) =
        waveConstitutive r p q A + s • waveConstitutive r p q B :=
    fun r p q A B ↦ by
      ext i j; simp only [waveConstitutive_def, isotropicConstitutive_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]; ring
  have hjS : jumpTensor3 (waveConstitutive rhoM cpM csM (EM + s • ETM))
        (waveConstitutive rhoP cpP csP (EP + s • ETP)) nM nP =
      jumpTensor3 (waveConstitutive rhoM cpM csM EM) (waveConstitutive rhoP cpP csP EP) nM nP +
        s • jumpTensor3 (waveConstitutive rhoM cpM csM ETM)
          (waveConstitutive rhoP cpP csP ETP) nM nP := by
    simp only [jumpTensor3_def, hC, matVec3_add_left, matVec3_smul_left]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hjv : jumpVec3 (vM + s • vTM) (vP + s • vTP) nM nP =
      jumpVec3 vM vP nM nP + s * jumpVec3 vTM vTP nM nP := by
    simp only [jumpVec3_def, inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial]; ring
  have hdv : diffVec3 (vM + s • vTM) (vP + s • vTP) =
      diffVec3 vM vP + s • diffVec3 vTM vTP := by
    simp only [diffVec3_def]; ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul]; ring
  unfold eaForwardBoundaryTerm eaForwardVelFlux eaForwardStressFlux
  dsimp only
  rw [hjS, hjv, hdv]
  simp only [inner_add_right, inner_smul_right, tangentialProj_add, tangentialProj_smul,
    outerVec3_add_right, outerVec3_smul_right, symPart_add, symPart_smul,
    frobInner_add_left, frobInner_smul_left, inner_add_left, inner_smul_left,
    starRingEnd_apply, star_trivial]
  ring

/-- Linearity of `eaForwardBoundaryTerm` in adjoint test functions `(HM, wM)`. -/
theorem eaForwardBoundaryTerm_add_adj (rhoM cpM csM rhoP cpP csP : ℝ)
    (nM nP : EuclideanSpace ℝ (Fin 3)) (EM EP : Matrix (Fin 3) (Fin 3) ℝ)
    (vM vP : EuclideanSpace ℝ (Fin 3)) (HM HT : Matrix (Fin 3) (Fin 3) ℝ)
    (wM wT : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    eaForwardBoundaryTerm rhoM cpM csM rhoP cpP csP nM nP EM EP vM vP (HM + s • HT) (wM + s • wT) =
      eaForwardBoundaryTerm rhoM cpM csM rhoP cpP csP nM nP EM EP vM vP HM wM +
        s * eaForwardBoundaryTerm rhoM cpM csM rhoP cpP csP nM nP EM EP vM vP HT wT := by
  have hC : waveConstitutive rhoM cpM csM (HM + s • HT) =
      waveConstitutive rhoM cpM csM HM + s • waveConstitutive rhoM cpM csM HT := by
    ext i j
    simp only [waveConstitutive_def, isotropicConstitutive_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]; ring
  simp only [eaForwardBoundaryTerm, hC, frobInner_add_right, frobInner_smul_right,
    inner_add_right, inner_smul_right]; ring

end FaceDualityAndBC

end Papers.arxiv_1311_6900.ElasticAcoustic
