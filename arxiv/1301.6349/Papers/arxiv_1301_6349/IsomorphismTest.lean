module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Hegazi, H. Abdelwahab, "Construction
   of Nilpotent Jordan Algebras Over any Arbitrary Fields", arXiv:1301.6349v4,
   https://arxiv.org/abs/1301.6349. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.FieldTheory.IsAlgClosed.Nullstellensatz
public import TauCeti.RingTheory.MvPolynomial.Groebner.Reduced
public import PaperLib.Algebra.Jordan.OrbitCriterion
public import Papers.arxiv_1301_6349.ModelsLowDim

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Deciding Isomorphism of Finite-Dimensional Jordan Algebras

Formalization of Section 6 (`main.tex`, `arXiv:1301.6349v4`) of
Hegazi--Abdelwahab, together with the real counterexample demonstrating the scope correction to the
Gr\"obner basis isomorphism algorithm.

## Main declarations

- Invariants: `invariants_eq_of_equiv`, `not_nonempty_equiv_of_invariant_ne`.
- Polynomial system: `structConst`, `IsoVar`, `isoMulPoly`, `isoDetPoly`, `isoEquations`,
  `isoUpperEquations`, `isoIdeal`, `isoIdeal_upper_eq_isoIdeal`.
- Nullstellensatz & Gr\"obner test: `generalized_weak_nullstellensatz`, `baseChangeMul`,
  `baseChangeAlg`, `baseChangeAlgSelfEquiv`, `isoZeroLocusEquiv`,
  `exists_baseChangeAlg_iso_iff_one_notMem_isoIdeal`, `exists_iso_iff_one_notMem_isoIdeal`,
  `isReducedGroebnerBasis_singleton_one`, `isReducedGroebnerBasis_eq_singleton_one_iff_one_mem`,
  `groebner_iso_criterion_baseChange`, `groebner_iso_criterion`.
- Automorphism variety & real counterexample: `autEquivZeroLocus`, `autEquivMatrix`,
  `not_nonempty_j33_real_one_equiv_neg_one`, `baseChangeAlg_j33_real_one_equiv_neg_one`,
  `one_notMem_isoIdeal_j33_real`, `erratum_algorithm_real_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:1301.6349v4`, Section 6): invariants,
  structure-constant ideal, Generalized Weak Nullstellensatz, Gr\"obner isomorphism test, and
  automorphism varieties.

## Formalization Notes

Algorithm in Section 6 asks whether `1 ∈ isoIdeal` (`G = {1}`) over an arbitrary field `k` and
returns `True` iff `G ≠ {1}`; in fact, `1 ∉ isoIdeal` decides isomorphism over
`AlgebraicClosure k`, not over `k` itself (`J33 ℝ 1` vs `J33 ℝ (-1)`).
-/

public section

namespace Papers.arxiv_1301_6349

open CommJordan MvPolynomial
open LinearMap (BilinAlg toBilinAlg ofBilinAlg)

/-! ### 1. Algebraic Invariants Under Isomorphism -/

private lemma rightPower_map {k J₁ J₂ : Type*} [CommSemiring k] [NonUnitalNonAssocSemiring J₁]
    [NonUnitalNonAssocSemiring J₂] [Module k J₁] [Module k J₂] (φ : J₁ ≃ₙₐ[k] J₂) (m : ℕ) :
    (NonAssocAlgebra.rightPower k J₁ m).map (NonAssocAlgebra.toLinearEquiv φ).toLinearMap =
      NonAssocAlgebra.rightPower k J₂ m := by
  induction m with
  | zero =>
    change (⊤ : Submodule k J₁).map (NonAssocAlgebra.toLinearEquiv φ).toLinearMap = ⊤
    rw [Submodule.map_top, LinearEquiv.range]
  | succ m ih =>
    rcases m with _ | m
    · simp [LinearEquiv.range]
    · rw [NonAssocAlgebra.rightPower_succ _ _ (Nat.succ_pos m),
        NonAssocAlgebra.rightPower_succ _ _ (Nat.succ_pos m),
        NonAssocAlgebra.mulSubmodule_map, ih, Submodule.map_top, LinearEquiv.range]

section Invariants

variable {k J₁ J₂ : Type*} [Field k]
  [NonUnitalNonAssocSemiring J₁] [NonUnitalNonAssocSemiring J₂] [Module k J₁] [Module k J₂]
  [IsScalarTower k J₁ J₁] [SMulCommClass k J₁ J₁]
  [IsScalarTower k J₂ J₂] [SMulCommClass k J₂ J₂]

/-- Isomorphic finite-dimensional non-associative `k`-algebras have the same dimension, center
dimension, and lower central / lower power series dimensions. -/
theorem invariants_eq_of_equiv (φ : J₁ ≃ₙₐ[k] J₂) :
    Module.finrank k J₁ = Module.finrank k J₂ ∧
      Module.finrank k (NonAssocAlgebra.annihilator k J₁) =
        Module.finrank k (NonAssocAlgebra.annihilator k J₂) ∧
      (∀ m : ℕ, Module.finrank k (NonAssocAlgebra.rightPower k J₁ m) =
        Module.finrank k (NonAssocAlgebra.rightPower k J₂ m)) ∧
      (∀ m : ℕ, Module.finrank k (NonAssocAlgebra.lowerPower k J₁ m) =
        Module.finrank k (NonAssocAlgebra.lowerPower k J₂ m)) := by
  refine ⟨(NonAssocAlgebra.toLinearEquiv φ).finrank_eq, ?_, fun m ↦ ?_, fun m ↦ ?_⟩
  · rw [← NonAssocAlgebra.annihilator_map φ, (NonAssocAlgebra.toLinearEquiv φ).finrank_map_eq]
  · rw [← rightPower_map φ m, (NonAssocAlgebra.toLinearEquiv φ).finrank_map_eq]
  · rw [← NonAssocAlgebra.lowerPower_map φ m, (NonAssocAlgebra.toLinearEquiv φ).finrank_map_eq]

/-- Non-isomorphism test from dimension, center dimension, or lower central series dimensions. -/
theorem not_nonempty_equiv_of_invariant_ne
    (h : Module.finrank k J₁ ≠ Module.finrank k J₂ ∨
      Module.finrank k (NonAssocAlgebra.annihilator k J₁) ≠
        Module.finrank k (NonAssocAlgebra.annihilator k J₂) ∨
      (∃ m : ℕ, Module.finrank k (NonAssocAlgebra.rightPower k J₁ m) ≠
        Module.finrank k (NonAssocAlgebra.rightPower k J₂ m)) ∨
      (∃ m : ℕ, Module.finrank k (NonAssocAlgebra.lowerPower k J₁ m) ≠
        Module.finrank k (NonAssocAlgebra.lowerPower k J₂ m))) :
    ¬ Nonempty (J₁ ≃ₙₐ[k] J₂) := by
  rintro ⟨φ⟩
  obtain ⟨hd, hz, hr, hc⟩ := invariants_eq_of_equiv φ
  rcases h with h1 | h2 | ⟨m, h3⟩ | ⟨m, h4⟩
  · exact h1 hd
  · exact h2 hz
  · exact h3 (hr m)
  · exact h4 (hc m)

end Invariants

/-! ### 2. Structure Constants, Equations, and Isomorphism Ideal -/

section StructConst

/-- Structure constant `c_{ij}^m` of an algebra `J` with respect to basis `b`, defined by
`b i * b j = ∑ m, structConst b i j m • b m`. -/
noncomputable def structConst {k J : Type*} [CommSemiring k] [AddCommMonoid J] [Module k J]
    [Mul J] {n : ℕ} (b : Module.Basis (Fin n) k J) (i j m : Fin n) : k :=
  b.repr (b i * b j) m

theorem structConst_def {k J : Type*} [CommSemiring k] [AddCommMonoid J] [Module k J]
    [Mul J] {n : ℕ} (b : Module.Basis (Fin n) k J) (i j m : Fin n) :
    structConst b i j m = b.repr (b i * b j) m := by rfl

/-- Expansion of a basis product `b i * b j` in terms of `structConst b`. -/
theorem mul_basis_eq_sum_structConst {k J : Type*} [CommSemiring k] [AddCommMonoid J]
    [Module k J] [Mul J] {n : ℕ} (b : Module.Basis (Fin n) k J) (i j : Fin n) :
    b i * b j = ∑ m : Fin n, structConst b i j m • b m :=
  (b.sum_repr (b i * b j)).symm

/-- Structure constants of a commutative algebra are symmetric in the lower indices. -/
theorem structConst_comm {k J : Type*} [CommSemiring k] [AddCommMonoid J] [Module k J]
    [CommMagma J] {n : ℕ} (b : Module.Basis (Fin n) k J) (i j m : Fin n) :
    structConst b i j m = structConst b j i m := by
  simp only [structConst_def, mul_comm]

/-- Indeterminate type for the isomorphism system in dimension `n`: matrix entries `(i, j)` in
`Sum.inl` and the Rabinowitsch determinant-inverse variable `b` in `Sum.inr ()`. -/
abbrev IsoVar (n : ℕ) : Type := (Fin n × Fin n) ⊕ Unit

/-- Rabinowitsch determinant polynomial `b * det(a_{ij}) - 1` enforcing nonsingularity. -/
noncomputable def isoDetPoly (n : ℕ) (k : Type*) [CommRing k] : MvPolynomial (IsoVar n) k :=
  X (Sum.inr ()) *
    (Matrix.of fun i j : Fin n ↦ (X (Sum.inl (i, j)) : MvPolynomial (IsoVar n) k)).det - 1
theorem isoDetPoly_def (n : ℕ) (k : Type*) [CommRing k] :
    isoDetPoly n k = X (Sum.inr ()) * (Matrix.of fun i j : Fin n ↦
      (X (Sum.inl (i, j)) : MvPolynomial (IsoVar n) k)).det - 1 := by rfl

@[simp] theorem aeval_isoDetPoly {k K : Type*} [CommRing k] [CommRing K] [Algebra k K]
    (n : ℕ) (x : IsoVar n → K) :
    MvPolynomial.aeval x (isoDetPoly n k) =
      x (Sum.inr ()) * (Matrix.of fun i j : Fin n ↦ x (Sum.inl (i, j))).det - 1 := by
  rw [isoDetPoly_def, map_sub, map_mul, map_one, aeval_X, AlgHom.map_det]
  refine congrArg (fun M : Matrix (Fin n) (Fin n) K ↦ x (Sum.inr ()) * M.det - 1) ?_
  ext i j; simp

end StructConst

section IsoPolynomials

variable {k J₁ J₂ : Type*} [CommRing k] [AddCommGroup J₁] [Module k J₁] [Mul J₁]
  [AddCommGroup J₂] [Module k J₂] [Mul J₂] {n : ℕ}
  (b₁ : Module.Basis (Fin n) k J₁) (b₂ : Module.Basis (Fin n) k J₂)

/-- Homomorphism equation polynomial
`∑ r, c_{ij}^r a_{rm} - ∑ r, ∑ l, γ_{rl}^m a_{ir} a_{jl}` in `MvPolynomial (IsoVar n) k`. -/
noncomputable def isoMulPoly (i j m : Fin n) : MvPolynomial (IsoVar n) k :=
  (∑ r : Fin n, C (structConst b₁ i j r) * X (Sum.inl (r, m))) -
    ∑ r : Fin n, ∑ l : Fin n,
      C (structConst b₂ r l m) * X (Sum.inl (i, r)) * X (Sum.inl (j, l))
theorem isoMulPoly_def (i j m : Fin n) :
    isoMulPoly b₁ b₂ i j m =
      (∑ r : Fin n, C (structConst b₁ i j r) * X (Sum.inl (r, m))) -
        ∑ r : Fin n, ∑ l : Fin n,
          C (structConst b₂ r l m) * X (Sum.inl (i, r)) * X (Sum.inl (j, l)) := by rfl

@[simp] theorem aeval_isoMulPoly {K : Type*} [CommRing K] [Algebra k K]
    (i j m : Fin n) (x : IsoVar n → K) :
    MvPolynomial.aeval x (isoMulPoly b₁ b₂ i j m) =
      (∑ r : Fin n, algebraMap k K (structConst b₁ i j r) * x (Sum.inl (r, m))) -
        ∑ r : Fin n, ∑ l : Fin n,
          algebraMap k K (structConst b₂ r l m) * x (Sum.inl (i, r)) * x (Sum.inl (j, l)) := by
  simp [isoMulPoly_def]

/-- Defining polynomial set for `J₁ ≃ₙₐ J₂`: all `isoMulPoly b₁ b₂ i j m` and `isoDetPoly n k`. -/
noncomputable def isoEquations : Set (MvPolynomial (IsoVar n) k) :=
  insert (isoDetPoly n k) { p | ∃ i j m : Fin n, p = isoMulPoly b₁ b₂ i j m }
theorem isoEquations_def :
    isoEquations b₁ b₂ =
      insert (isoDetPoly n k) { p | ∃ i j m : Fin n, p = isoMulPoly b₁ b₂ i j m } := by rfl

/-- Upper-triangular homomorphism equations (`j ≤ i`) together with `isoDetPoly n k`, as stated in
Section 6 of `arXiv:1301.6349v4`. -/
noncomputable def isoUpperEquations : Set (MvPolynomial (IsoVar n) k) :=
  insert (isoDetPoly n k) { p | ∃ i j m : Fin n, j ≤ i ∧ p = isoMulPoly b₁ b₂ i j m }
theorem isoUpperEquations_def :
    isoUpperEquations b₁ b₂ =
      insert (isoDetPoly n k) { p | ∃ i j m : Fin n, j ≤ i ∧ p = isoMulPoly b₁ b₂ i j m } := by
  rfl

/-- Isomorphism ideal generated by `isoEquations b₁ b₂` in `MvPolynomial (IsoVar n) k`. -/
noncomputable def isoIdeal : Ideal (MvPolynomial (IsoVar n) k) := Ideal.span (isoEquations b₁ b₂)
theorem isoIdeal_def : isoIdeal b₁ b₂ = Ideal.span (isoEquations b₁ b₂) := by rfl

private lemma forall_aeval_isoEquations_iff {K : Type*} [CommRing K] [Algebra k K]
    (x : IsoVar n → K) :
    (∀ p ∈ isoEquations b₁ b₂, MvPolynomial.aeval x p = 0) ↔
      (x (Sum.inr ()) * (Matrix.of fun i j : Fin n ↦ x (Sum.inl (i, j))).det - 1 = 0 ∧
        ∀ i j m : Fin n,
          (∑ r : Fin n, algebraMap k K (structConst b₁ i j r) * x (Sum.inl (r, m))) =
            ∑ r : Fin n, ∑ l : Fin n, algebraMap k K (structConst b₂ r l m) *
              x (Sum.inl (i, r)) * x (Sum.inl (j, l))) := by
  simp only [isoEquations_def, Set.mem_insert_iff, Set.mem_ofPred_eq, forall_eq_or_imp,
    aeval_isoDetPoly]
  refine and_congr Iff.rfl ⟨fun h i j m ↦ ?_, fun h p ⟨i, j, m, hp⟩ ↦ ?_⟩
  · exact sub_eq_zero.mp (by simpa using h (isoMulPoly b₁ b₂ i j m) ⟨i, j, m, rfl⟩)
  · simp [hp, h i j m]

end IsoPolynomials

section IsoPolynomialsComm

variable {k J₁ J₂ : Type*} [CommRing k] [AddCommGroup J₁] [Module k J₁] [CommMagma J₁]
  [AddCommGroup J₂] [Module k J₂] [CommMagma J₂] {n : ℕ}
  (b₁ : Module.Basis (Fin n) k J₁) (b₂ : Module.Basis (Fin n) k J₂)

/-- Symmetry of `isoMulPoly` in `(i, j)` for commutative algebras. -/
theorem isoMulPoly_comm (i j m : Fin n) : isoMulPoly b₁ b₂ j i m = isoMulPoly b₁ b₂ i j m := by
  simp only [isoMulPoly_def]
  congr 1
  · refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [structConst_comm]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [structConst_comm b₂ l r m]; ring

/-- For commutative algebras, restricting `isoMulPoly` to `j ≤ i` yields the exact same equation
set as all `(i, j)`. -/
theorem isoUpperEquations_eq_isoEquations : isoUpperEquations b₁ b₂ = isoEquations b₁ b₂ := by
  ext p
  simp only [isoUpperEquations_def, isoEquations_def, Set.mem_insert_iff, Set.mem_ofPred_eq]
  refine or_congr_right ⟨fun ⟨i, j, m, _, hp⟩ ↦ ⟨i, j, m, hp⟩, fun ⟨i, j, m, hp⟩ ↦ ?_⟩
  rcases le_total j i with hji | hij
  · exact ⟨i, j, m, hji, hp⟩
  · exact ⟨j, i, m, hij, hp.trans (isoMulPoly_comm b₁ b₂ i j m).symm⟩

/-- For commutative algebras, the `j ≤ i` upper-triangular equations generate the exact same
ideal as `isoIdeal b₁ b₂`. -/
theorem isoIdeal_upper_eq_isoIdeal : Ideal.span (isoUpperEquations b₁ b₂) = isoIdeal b₁ b₂ := by
  rw [isoUpperEquations_eq_isoEquations, isoIdeal_def]

end IsoPolynomialsComm

theorem mem_zeroLocus_isoIdeal_iff {k K J₁ J₂ : Type*} [Field k] [Field K]
    [Algebra k K] [AddCommGroup J₁] [Module k J₁] [Mul J₁]
    [AddCommGroup J₂] [Module k J₂] [Mul J₂]
    {n : ℕ} (b₁ : Module.Basis (Fin n) k J₁) (b₂ : Module.Basis (Fin n) k J₂)
    (x : IsoVar n → K) :
    x ∈ MvPolynomial.zeroLocus K (isoIdeal b₁ b₂) ↔
      (x (Sum.inr ()) * (Matrix.of fun i j : Fin n ↦ x (Sum.inl (i, j))).det - 1 = 0 ∧
        ∀ i j m : Fin n,
          (∑ r : Fin n, algebraMap k K (structConst b₁ i j r) * x (Sum.inl (r, m))) =
            ∑ r : Fin n, ∑ l : Fin n, algebraMap k K (structConst b₂ r l m) *
              x (Sum.inl (i, r)) * x (Sum.inl (j, l))) := by
  rw [isoIdeal_def, MvPolynomial.zeroLocus_span, Set.mem_ofPred_eq,
    forall_aeval_isoEquations_iff]

/-! ### 3. Generalized Weak Nullstellensatz, Base Change, and Gr\"obner Criterion -/

section BaseChange

/-- **Generalized Weak Nullstellensatz**: over any field `k` and algebraically closed extension
`K / k` (e.g., `K = AlgebraicClosure k`), a polynomial system `S` in finitely many variables has
no common zero over `K` iff `1 ∈ Ideal.span S`. -/
theorem generalized_weak_nullstellensatz {k K σ : Type*} [Field k] [Field K] [Algebra k K]
    [IsAlgClosed K] [Finite σ] (S : Set (MvPolynomial σ k)) :
    (¬ ∃ x : σ → K, ∀ p ∈ S, MvPolynomial.aeval x p = 0) ↔
      (1 : MvPolynomial σ k) ∈ Ideal.span S := by
  rw [MvPolynomial.exists_aeval_eq_zero_iff_one_notMem_span (K := K), not_not]

/-- Scalar-extended bilinear multiplication on `Fin n → K` defined by structure constants of `b`.
-/
noncomputable def baseChangeMul {k J : Type*} [CommRing k] [AddCommGroup J] [Module k J] [Mul J]
    {n : ℕ} (b : Module.Basis (Fin n) k J) (K : Type*) [CommRing K] [Algebra k K] :
    (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K) :=
  LinearMap.mk₂ K
    (fun x y m ↦ ∑ i : Fin n, ∑ j : Fin n, algebraMap k K (structConst b i j m) * x i * y j)
    (fun _ _ _ ↦ funext fun _ ↦ by
      simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ funext fun _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ funext fun _ ↦ by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ funext fun _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)

@[simp] theorem baseChangeMul_apply {k J : Type*} [CommRing k] [AddCommGroup J] [Module k J]
    [Mul J] {n : ℕ} (b : Module.Basis (Fin n) k J) (K : Type*) [CommRing K] [Algebra k K]
    (x y : Fin n → K) (m : Fin n) :
    baseChangeMul b K x y m =
      ∑ i : Fin n, ∑ j : Fin n, algebraMap k K (structConst b i j m) * x i * y j := by rfl

/-- Symmetry of `baseChangeMul b K` when `J` is commutative. -/
theorem baseChangeMul_symm {k J : Type*} [CommRing k] [AddCommGroup J] [Module k J]
    [CommMagma J] {n : ℕ} (b : Module.Basis (Fin n) k J) (K : Type*) [CommRing K] [Algebra k K]
    (x y : Fin n → K) :
    baseChangeMul b K x y = baseChangeMul b K y x := by
  ext m; simp only [baseChangeMul_apply]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [structConst_comm b j i m]; ring

/-- Scalar extension of `(J, b)` to a `k`-algebra `K` via `LinearMap.BilinAlg`. -/
noncomputable abbrev baseChangeAlg {k J : Type*} [CommRing k] [AddCommGroup J] [Module k J]
    [Mul J] {n : ℕ} (b : Module.Basis (Fin n) k J) (K : Type*) [CommRing K] [Algebra k K] :
    Type _ :=
  BilinAlg (baseChangeMul b K)

/-- Commutative non-unital non-associative ring instance on `baseChangeAlg b K`. -/
noncomputable instance instNonUnitalNonAssocCommRingBaseChangeAlg {k J : Type*} [CommRing k]
    [AddCommGroup J] [Module k J] [CommMagma J]
    {n : ℕ} (b : Module.Basis (Fin n) k J) (K : Type*) [CommRing K] [Algebra k K] :
    NonUnitalNonAssocCommRing (baseChangeAlg b K) :=
  bilinAlgCommRingOfSymm (baseChangeMul_symm b K)

/-- `baseChangeAlg b K` is finite over `K`. -/
instance instModuleFiniteBaseChangeAlg {k J : Type*} [CommRing k]
    [AddCommGroup J] [Module k J] [Mul J]
    {n : ℕ} (b : Module.Basis (Fin n) k J) (K : Type*) [CommRing K] [Algebra k K] :
    Module.Finite K (baseChangeAlg b K) :=
  Module.Finite.equiv (toBilinAlg (baseChangeMul b K))

/-- Canonical `k`-algebra isomorphism `baseChangeAlg b k ≃ₙₐ[k] J`. -/
noncomputable def baseChangeAlgSelfEquiv {k J : Type*} [CommRing k]
    [NonUnitalNonAssocCommRing J] [Module k J] [IsScalarTower k J J] [SMulCommClass k J J]
    {n : ℕ} (b : Module.Basis (Fin n) k J) :
    baseChangeAlg b k ≃ₙₐ[k] J :=
  let eLin : baseChangeAlg b k ≃ₗ[k] J :=
    (ofBilinAlg (baseChangeMul b k)).trans b.equivFun.symm
  { toFun := eLin, invFun := eLin.symm
    left_inv := eLin.left_inv, right_inv := eLin.right_inv
    map_add' := map_add eLin, map_smul' := map_smul eLin
    map_mul' := fun x y ↦ by
      have heval : ∀ v : baseChangeAlg b k, eLin v = ∑ i : Fin n, v.val i • b i := fun v ↦
        b.equivFun_symm_apply v.val
      rw [heval (x * y), heval x, heval y]
      simp_rw [BilinAlg.mul_val, baseChangeMul_apply, Algebra.algebraMap_self, RingHom.id_apply]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul,
        mul_basis_eq_sum_structConst b, Finset.smul_sum, smul_smul]
      simp_rw [Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        congr 1; ring }

end BaseChange

section EquivalenceBridge

private lemma baseChangeAlg_map_eq_vecMul {k J₁ J₂ : Type*} [CommRing k]
    [NonUnitalNonAssocCommRing J₁] [Module k J₁] [NonUnitalNonAssocCommRing J₂] [Module k J₂]
    {n : ℕ} (b₁ : Module.Basis (Fin n) k J₁) (b₂ : Module.Basis (Fin n) k J₂)
    (K : Type*) [CommRing K] [Algebra k K]
    (φ : baseChangeAlg b₁ K ≃ₙₐ[K] baseChangeAlg b₂ K) (v : Fin n → K) (m : Fin n) :
    (φ ⟨v⟩).val m = ∑ i : Fin n, v i * (φ ⟨Pi.single i 1⟩).val m := by
  have hv : (⟨v⟩ : baseChangeAlg b₁ K) =
      ∑ i : Fin n, v i • (⟨Pi.single i 1⟩ : baseChangeAlg b₁ K) := by
    apply (ofBilinAlg (baseChangeMul b₁ K)).injective
    rw [map_sum]; simp only [map_smul, LinearMap.ofBilinAlg_apply]
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  change ((ofBilinAlg (baseChangeMul b₂ K))
    (∑ i : Fin n, φ (v i • ⟨Pi.single i 1⟩))) m = _
  rw [map_sum]; simp [map_smul]

private lemma sum4_swap {R : Type*} [AddCommMonoid R] {n : ℕ}
    (F : Fin n → Fin n → Fin n → Fin n → R) :
    (∑ r : Fin n, ∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n, F r l i j) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ l : Fin n, F r l i j := by
  calc (∑ r : Fin n, ∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n, F r l i j)
      = ∑ r : Fin n, ∑ i : Fin n, ∑ l : Fin n, ∑ j : Fin n, F r l i j :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i : Fin n, ∑ r : Fin n, ∑ l : Fin n, ∑ j : Fin n, F r l i j := Finset.sum_comm
    _ = ∑ i : Fin n, ∑ r : Fin n, ∑ j : Fin n, ∑ l : Fin n, F r l i j :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n, ∑ l : Fin n, F r l i j :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma matrix_mul_baseChange_eq {k K J₁ J₂ : Type*} [CommRing k] [CommRing K] [Algebra k K]
    [NonUnitalNonAssocCommRing J₁] [Module k J₁] [NonUnitalNonAssocCommRing J₂] [Module k J₂]
    {n : ℕ} (b₁ : Module.Basis (Fin n) k J₁) (b₂ : Module.Basis (Fin n) k J₂)
    (A : Matrix (Fin n) (Fin n) K)
    (hA : ∀ i j m : Fin n,
      (∑ r : Fin n, algebraMap k K (structConst b₁ i j r) * A r m) =
        ∑ r : Fin n, ∑ l : Fin n, algebraMap k K (structConst b₂ r l m) * A i r * A j l)
    (u v : Fin n → K) (m : Fin n) :
    Matrix.vecMul (baseChangeMul b₁ K u v) A m =
      baseChangeMul b₂ K (Matrix.vecMul u A) (Matrix.vecMul v A) m := by
  simp only [Matrix.vecMul, dotProduct, baseChangeMul_apply]
  have h1 : (∑ r : Fin n, (∑ i : Fin n, ∑ j : Fin n,
      algebraMap k K (structConst b₁ i j r) * u i * v j) * A r m) =
      ∑ i : Fin n, ∑ j : Fin n, (u i * v j) *
        ∑ r : Fin n, algebraMap k K (structConst b₁ i j r) * A r m := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hprod : ∀ (a : K) (f g : Fin n → K),
      a * (∑ i : Fin n, f i) * (∑ j : Fin n, g j) = ∑ i : Fin n, ∑ j : Fin n, a * f i * g j :=
    fun a f g ↦ by
      have ha : a * (∑ i : Fin n, f i) = ∑ i : Fin n, a * f i := Finset.mul_sum _ _ _
      rw [ha, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  have h2 : (∑ r : Fin n, ∑ l : Fin n, algebraMap k K (structConst b₂ r l m) *
      (∑ i : Fin n, u i * A i r) * (∑ j : Fin n, v j * A j l)) =
      ∑ i : Fin n, ∑ j : Fin n, (u i * v j) *
        ∑ r : Fin n, ∑ l : Fin n, algebraMap k K (structConst b₂ r l m) * A i r * A j l := by
    simp_rw [hprod]; rw [sum4_swap]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hA i j m]

variable {k J₁ J₂ : Type*} [CommRing k]
  [NonUnitalNonAssocCommRing J₁] [Module k J₁] [NonUnitalNonAssocCommRing J₂] [Module k J₂]
  {n : ℕ} (b₁ : Module.Basis (Fin n) k J₁) (b₂ : Module.Basis (Fin n) k J₂)
  (K : Type*) [CommRing K] [Algebra k K]

private noncomputable def isoMatrixSolutionsEquiv :
    { x : IsoVar n → K // ∀ p ∈ isoEquations b₁ b₂, MvPolynomial.aeval x p = 0 } ≃
      { A : (Matrix (Fin n) (Fin n) K)ˣ //
        ∀ i j m : Fin n,
          (∑ r : Fin n, algebraMap k K (structConst b₁ i j r) *
            (A : Matrix (Fin n) (Fin n) K) r m) =
            ∑ r : Fin n, ∑ l : Fin n, algebraMap k K (structConst b₂ r l m) *
              (A : Matrix (Fin n) (Fin n) K) i r * (A : Matrix (Fin n) (Fin n) K) j l } where
  toFun x :=
    let A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦ x.1 (Sum.inl (i, j))
    let b₀ : K := x.1 (Sum.inr ())
    have hsol := (forall_aeval_isoEquations_iff b₁ b₂ x.1).mp x.2
    have hdet : b₀ * A.det = 1 := sub_eq_zero.mp hsol.1
    have hdet_unit : IsUnit A.det := ⟨⟨A.det, b₀, mul_comm b₀ A.det ▸ hdet, hdet⟩, rfl⟩
    ⟨⟨A, A⁻¹, Matrix.mul_nonsing_inv A hdet_unit, Matrix.nonsing_inv_mul A hdet_unit⟩, hsol.2⟩
  invFun A :=
    let AM : Matrix (Fin n) (Fin n) K := A.1
    let BM : Matrix (Fin n) (Fin n) K := (A.1⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ)
    let x : IsoVar n → K := Sum.elim (fun p ↦ AM p.1 p.2) (fun _ ↦ BM.det)
    have hdet : BM.det * AM.det - 1 = 0 := by
      have hd := congrArg Matrix.det A.1.inv_mul
      rw [Matrix.det_mul, Matrix.det_one] at hd; exact sub_eq_zero.mpr hd
    ⟨x, (forall_aeval_isoEquations_iff b₁ b₂ x).mpr ⟨hdet, fun i j m ↦ A.2 i j m⟩⟩
  left_inv x := by
    ext v; rcases v with ⟨i, j⟩ | ⟨⟩
    · rfl
    · have hdet : x.1 (Sum.inr ()) *
          (Matrix.of fun i j : Fin n ↦ x.1 (Sum.inl (i, j))).det = 1 :=
        sub_eq_zero.mp ((forall_aeval_isoEquations_iff b₁ b₂ x.1).mp x.2).1
      let A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦ x.1 (Sum.inl (i, j))
      have hdet_unit : IsUnit A.det :=
        ⟨⟨A.det, x.1 (Sum.inr ()), mul_comm _ A.det ▸ hdet, hdet⟩, rfl⟩
      change A⁻¹.det = x.1 (Sum.inr ())
      rw [← one_mul (x.1 (Sum.inr ())), ← Matrix.det_nonsing_inv_mul_det A hdet_unit, mul_assoc,
        mul_comm A.det, hdet, mul_one]
  right_inv A := by ext i j; rfl

private noncomputable def matrixEquivBaseChangeIso :
    { A : (Matrix (Fin n) (Fin n) K)ˣ //
      ∀ i j m : Fin n,
        (∑ r : Fin n, algebraMap k K (structConst b₁ i j r) *
          (A : Matrix (Fin n) (Fin n) K) r m) =
          ∑ r : Fin n, ∑ l : Fin n, algebraMap k K (structConst b₂ r l m) *
            (A : Matrix (Fin n) (Fin n) K) i r * (A : Matrix (Fin n) (Fin n) K) j l } ≃
      (baseChangeAlg b₁ K ≃ₙₐ[K] baseChangeAlg b₂ K) where
  toFun A :=
    { toFun := fun u ↦ ⟨Matrix.vecMul u.val (A.1 : Matrix (Fin n) (Fin n) K)⟩
      invFun := fun w ↦ ⟨Matrix.vecMul w.val (A.1⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ).1⟩
      left_inv := fun u ↦ BilinAlg.ext (by
        dsimp only; rw [Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.vecMul_one])
      right_inv := fun w ↦ BilinAlg.ext (by
        dsimp only; rw [Matrix.vecMul_vecMul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Matrix.vecMul_one])
      map_add' := fun u v ↦ BilinAlg.ext (Matrix.add_vecMul _ u.val v.val)
      map_smul' := fun r u ↦ BilinAlg.ext (Matrix.smul_vecMul r u.val _)
      map_mul' := fun u v ↦ BilinAlg.ext (funext fun m ↦
        matrix_mul_baseChange_eq b₁ b₂ A.1 A.2 u.val v.val m) }
  invFun φ :=
    let A : Matrix (Fin n) (Fin n) K := Matrix.of fun i m ↦ (φ ⟨Pi.single i 1⟩).val m
    let B : Matrix (Fin n) (Fin n) K := Matrix.of fun m i ↦ (φ.symm ⟨Pi.single m 1⟩).val i
    have hAB : A * B = 1 := by
      ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
      have hlin := baseChangeAlg_map_eq_vecMul b₂ b₁ K φ.symm (φ ⟨Pi.single i 1⟩).val j
      change (∑ m : Fin n, (φ ⟨Pi.single i 1⟩).val m * (φ.symm ⟨Pi.single m 1⟩).val j) = _
      rw [← hlin]; change (φ.symm (φ ⟨Pi.single i 1⟩)).val j = _
      rw [φ.symm_apply_apply]; simp [Pi.single_apply, eq_comm]
    have hBA : B * A = 1 := by
      ext m j; rw [Matrix.mul_apply, Matrix.one_apply]
      have hlin := baseChangeAlg_map_eq_vecMul b₁ b₂ K φ (φ.symm ⟨Pi.single m 1⟩).val j
      change (∑ i : Fin n, (φ.symm ⟨Pi.single m 1⟩).val i * (φ ⟨Pi.single i 1⟩).val j) = _
      rw [← hlin]; change (φ (φ.symm ⟨Pi.single m 1⟩)).val j = _
      rw [φ.apply_symm_apply]; simp [Pi.single_apply, eq_comm]
    have hmul : ∀ i j m : Fin n,
        (∑ r : Fin n, algebraMap k K (structConst b₁ i j r) * A r m) =
          ∑ r : Fin n, ∑ l : Fin n, algebraMap k K (structConst b₂ r l m) * A i r * A j l := by
      intro i j m
      have hφ := congrArg (fun u : baseChangeAlg b₂ K ↦ u.val m)
        (φ.map_mul ⟨Pi.single i 1⟩ ⟨Pi.single j 1⟩)
      have hlhs : (φ (⟨Pi.single i 1⟩ * ⟨Pi.single j 1⟩)).val m =
          ∑ r : Fin n, algebraMap k K (structConst b₁ i j r) * A r m := by
        rw [baseChangeAlg_map_eq_vecMul b₁ b₂ K φ _ m]
        exact Finset.sum_congr rfl fun r _ ↦ by
          simp [BilinAlg.mul_val, baseChangeMul_apply, Pi.single_apply, A]
      have hrhs : (φ ⟨Pi.single i 1⟩ * φ ⟨Pi.single j 1⟩).val m =
          ∑ r : Fin n, ∑ l : Fin n, algebraMap k K (structConst b₂ r l m) * A i r * A j l := by
        simp [BilinAlg.mul_val, baseChangeMul_apply, A]
      exact hlhs.symm.trans (hφ.trans hrhs)
    ⟨⟨A, B, hAB, hBA⟩, hmul⟩
  left_inv A := by ext i m; simp
  right_inv φ := by ext v m; exact (baseChangeAlg_map_eq_vecMul b₁ b₂ K φ v.val m).symm

end EquivalenceBridge

section NullstellensatzAndGroebner

/-- Canonical bijection between the `K`-zero locus of `isoIdeal b₁ b₂` and non-unital `K`-algebra
isomorphisms `baseChangeAlg b₁ K ≃ₙₐ[K] baseChangeAlg b₂ K`. -/
noncomputable def isoZeroLocusEquiv {k J₁ J₂ : Type*} [Field k]
    [NonUnitalNonAssocCommRing J₁] [Module k J₁] [NonUnitalNonAssocCommRing J₂] [Module k J₂]
    {n : ℕ} (b₁ : Module.Basis (Fin n) k J₁) (b₂ : Module.Basis (Fin n) k J₂)
    (K : Type*) [Field K] [Algebra k K] :
    MvPolynomial.zeroLocus K (isoIdeal b₁ b₂) ≃ (baseChangeAlg b₁ K ≃ₙₐ[K] baseChangeAlg b₂ K) :=
  (Equiv.subtypeEquivRight fun x ↦ by
    rw [isoIdeal_def, MvPolynomial.zeroLocus_span, Set.mem_ofPred_eq]).trans
    ((isoMatrixSolutionsEquiv b₁ b₂ K).trans (matrixEquivBaseChangeIso b₁ b₂ K))

/-- Over any algebraically closed extension `K / k`, `baseChangeAlg b₁ K ≃ₙₐ[K] baseChangeAlg b₂ K`
exists if and only if `(1 : MvPolynomial (IsoVar n) k) ∉ isoIdeal b₁ b₂`. -/
theorem exists_baseChangeAlg_iso_iff_one_notMem_isoIdeal {k K J₁ J₂ : Type*}
    [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
    [NonUnitalNonAssocCommRing J₁] [Module k J₁] [NonUnitalNonAssocCommRing J₂] [Module k J₂]
    {n : ℕ} (b₁ : Module.Basis (Fin n) k J₁) (b₂ : Module.Basis (Fin n) k J₂) :
    Nonempty (baseChangeAlg b₁ K ≃ₙₐ[K] baseChangeAlg b₂ K) ↔
      (1 : MvPolynomial (IsoVar n) k) ∉ isoIdeal b₁ b₂ := by
  rw [← (isoZeroLocusEquiv b₁ b₂ K).nonempty_congr, Set.nonempty_coe_sort,
    Set.nonempty_iff_ne_empty, ne_eq, MvPolynomial.zeroLocus_eq_empty_iff, Ideal.eq_top_iff_one]

/-- Over an algebraically closed field `k`, `J₁ ≃ₙₐ[k] J₂` exists if and only if
`(1 : MvPolynomial (IsoVar n) k) ∉ isoIdeal b₁ b₂`. -/
theorem exists_iso_iff_one_notMem_isoIdeal {k J₁ J₂ : Type*} [Field k] [IsAlgClosed k]
    [NonUnitalNonAssocCommRing J₁] [Module k J₁] [IsScalarTower k J₁ J₁] [SMulCommClass k J₁ J₁]
    [NonUnitalNonAssocCommRing J₂] [Module k J₂] [IsScalarTower k J₂ J₂] [SMulCommClass k J₂ J₂]
    {n : ℕ} (b₁ : Module.Basis (Fin n) k J₁) (b₂ : Module.Basis (Fin n) k J₂) :
    Nonempty (J₁ ≃ₙₐ[k] J₂) ↔ (1 : MvPolynomial (IsoVar n) k) ∉ isoIdeal b₁ b₂ := by
  rw [← exists_baseChangeAlg_iso_iff_one_notMem_isoIdeal (K := k) b₁ b₂]
  exact ⟨fun ⟨φ⟩ ↦ ⟨(baseChangeAlgSelfEquiv b₁).trans (φ.trans (baseChangeAlgSelfEquiv b₂).symm)⟩,
    fun ⟨ψ⟩ ↦ ⟨(baseChangeAlgSelfEquiv b₁).symm.trans (ψ.trans (baseChangeAlgSelfEquiv b₂))⟩⟩

/-- `{1}` is a reduced Gr\"obner basis for the unit ideal `⊤` with respect to any monomial order.
-/
theorem isReducedGroebnerBasis_singleton_one {σ R : Type*} [CommRing R] [Nontrivial R]
    (m : MonomialOrder σ) :
    m.IsReducedGroebnerBasis ({1} : Set (MvPolynomial σ R)) ⊤ where
  isGroebnerBasis := by
    rw [MonomialOrder.isGroebnerBasis_iff]
    refine ⟨fun _ _ ↦ Submodule.mem_top, ?_⟩
    have h1 : Ideal.span (m.leadingTerm ''
        ((⊤ : Ideal (MvPolynomial σ R)) : Set (MvPolynomial σ R))) = ⊤ :=
      (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span
        ⟨1, SetLike.mem_coe.mpr Submodule.mem_top, MonomialOrder.leadingTerm_one⟩)
    have h2 : Ideal.span (m.leadingTerm '' ({1} : Set (MvPolynomial σ R))) = ⊤ :=
      (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span ⟨1, rfl, MonomialOrder.leadingTerm_one⟩)
    rw [h1, h2]
  ne_zero g hg := by rw [Set.mem_singleton_iff.mp hg]; exact one_ne_zero
  monic g hg := by rw [Set.mem_singleton_iff.mp hg]; exact MonomialOrder.monic_one
  not_degree_le g hg _ _ h hh hne := by
    rw [Set.mem_singleton_iff.mp hg, Set.mem_singleton_iff.mp hh] at hne
    exact False.elim (hne rfl)

/-- For any reduced Gr\"obner basis `G` of an ideal `I`, `1 ∈ I` if and only if `G = {1}`. -/
theorem isReducedGroebnerBasis_eq_singleton_one_iff_one_mem {σ R : Type*}
    [CommRing R] [Nontrivial R] {m : MonomialOrder σ}
    {G : Set (MvPolynomial σ R)} {I : Ideal (MvPolynomial σ R)}
    (hG : m.IsReducedGroebnerBasis G I) :
    (1 : MvPolynomial σ R) ∈ I ↔ G = {1} := by
  refine ⟨fun h1 ↦ ?_, fun hG1 ↦ hG.isGroebnerBasis.subset (hG1 ▸ rfl)⟩
  have htop : I = ⊤ := (Ideal.eq_top_iff_one I).mpr h1
  exact hG.eq (htop ▸ isReducedGroebnerBasis_singleton_one m)

/-- **Gr\"obner isomorphism criterion (base-change form)**: if `G` is the unique reduced Gr\"obner
basis of `isoIdeal b₁ b₂` for a monomial order `m`, then `G ≠ {1}` iff `baseChangeAlg b₁ K` and
`baseChangeAlg b₂ K` are isomorphic over any algebraically closed extension `K / k`. -/
theorem groebner_iso_criterion_baseChange {k K J₁ J₂ : Type*}
    [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
    [NonUnitalNonAssocCommRing J₁] [Module k J₁] [NonUnitalNonAssocCommRing J₂] [Module k J₂]
    {n : ℕ} (b₁ : Module.Basis (Fin n) k J₁) (b₂ : Module.Basis (Fin n) k J₂)
    {m : MonomialOrder (IsoVar n)} {G : Set (MvPolynomial (IsoVar n) k)}
    (hG : m.IsReducedGroebnerBasis G (isoIdeal b₁ b₂)) :
    G ≠ {1} ↔ Nonempty (baseChangeAlg b₁ K ≃ₙₐ[K] baseChangeAlg b₂ K) := by
  rw [ne_eq, ← isReducedGroebnerBasis_eq_singleton_one_iff_one_mem hG,
    exists_baseChangeAlg_iso_iff_one_notMem_isoIdeal]

/-- **Gr\"obner isomorphism criterion over algebraically closed fields**: if `k` is algebraically
closed and `m` is any monomial order on `IsoVar n`, there is a unique reduced Gr\"obner basis `G`
of `isoIdeal b₁ b₂`, and `G ≠ {1}` if and only if `J₁ ≃ₙₐ[k] J₂`. -/
theorem groebner_iso_criterion {k J₁ J₂ : Type*} [Field k] [IsAlgClosed k]
    [NonUnitalNonAssocCommRing J₁] [Module k J₁] [IsScalarTower k J₁ J₁] [SMulCommClass k J₁ J₁]
    [NonUnitalNonAssocCommRing J₂] [Module k J₂] [IsScalarTower k J₂ J₂] [SMulCommClass k J₂ J₂]
    {n : ℕ} (b₁ : Module.Basis (Fin n) k J₁) (b₂ : Module.Basis (Fin n) k J₂)
    (m : MonomialOrder (IsoVar n)) :
    ∃! G : Set (MvPolynomial (IsoVar n) k),
      m.IsReducedGroebnerBasis G (isoIdeal b₁ b₂) ∧ (G ≠ {1} ↔ Nonempty (J₁ ≃ₙₐ[k] J₂)) := by
  obtain ⟨G, hG, huniq⟩ := m.existsUnique_isReducedGroebnerBasis (isoIdeal b₁ b₂)
  have hiff : G ≠ {1} ↔ Nonempty (J₁ ≃ₙₐ[k] J₂) := by
    rw [ne_eq, ← isReducedGroebnerBasis_eq_singleton_one_iff_one_mem hG,
      exists_iso_iff_one_notMem_isoIdeal]
  exact ⟨G, ⟨hG, hiff⟩, fun G' ⟨hG', _⟩ ↦ huniq G' hG'⟩

end NullstellensatzAndGroebner

/-! ### 4. Automorphism Variety Characterization -/

section AutomorphismVariety

private noncomputable def autEquivBaseChangeAut {k J : Type*} [CommRing k]
    [NonUnitalNonAssocCommRing J] [Module k J] [IsScalarTower k J J] [SMulCommClass k J J]
    {n : ℕ} (b : Module.Basis (Fin n) k J) :
    (J ≃ₙₐ[k] J) ≃ (baseChangeAlg b k ≃ₙₐ[k] baseChangeAlg b k) where
  toFun φ := (baseChangeAlgSelfEquiv b).trans (φ.trans (baseChangeAlgSelfEquiv b).symm)
  invFun ψ := (baseChangeAlgSelfEquiv b).symm.trans (ψ.trans (baseChangeAlgSelfEquiv b))
  left_inv φ := by ext y; simp
  right_inv ψ := by ext y i; simp

/-- Bijection between `Aut_k(J)` and the `k`-zero locus of `isoIdeal b b` when `J₁ = J₂ = J`. -/
noncomputable def autEquivZeroLocus {k J : Type*} [Field k]
    [NonUnitalNonAssocCommRing J] [Module k J] [IsScalarTower k J J] [SMulCommClass k J J]
    {n : ℕ} (b : Module.Basis (Fin n) k J) :
    (J ≃ₙₐ[k] J) ≃ MvPolynomial.zeroLocus k (isoIdeal b b) :=
  (autEquivBaseChangeAut b).trans (isoZeroLocusEquiv b b k).symm

/-- Bijection between `Aut_k(J)` and invertible `n × n` matrices over `k` solving the
homomorphism equations `isoMulPoly b b`. -/
noncomputable def autEquivMatrix {k J : Type*} [CommRing k]
    [NonUnitalNonAssocCommRing J] [Module k J] [IsScalarTower k J J] [SMulCommClass k J J]
    {n : ℕ} (b : Module.Basis (Fin n) k J) :
    (J ≃ₙₐ[k] J) ≃
      { A : (Matrix (Fin n) (Fin n) k)ˣ //
        ∀ i j m : Fin n,
          (∑ r : Fin n, structConst b i j r * (A : Matrix (Fin n) (Fin n) k) r m) =
            ∑ r : Fin n, ∑ l : Fin n, structConst b r l m *
              (A : Matrix (Fin n) (Fin n) k) i r * (A : Matrix (Fin n) (Fin n) k) j l } :=
  (autEquivBaseChangeAut b).trans ((matrixEquivBaseChangeIso b b k).symm.trans
    (Equiv.subtypeEquivRight fun _ ↦ by simp [Algebra.algebraMap_self, RingHom.id_apply]))

end AutomorphismVariety

/-! ### 5. Real Counterexample to Section 6 Algorithm (`J33 ℝ 1` vs `J33 ℝ (-1)`) -/

section RealCounterexample

/-- Over `ℝ`, `J33 ℝ 1` and `J33 ℝ (-1)` are not isomorphic: every square-zero element of
`J33 ℝ 1` lies in `Z(J33 ℝ 1)`, whereas `e₀ + e₁ ∈ J33 ℝ (-1)` is square-zero but not central. -/
theorem not_nonempty_j33_real_one_equiv_neg_one :
    ¬ Nonempty (J33 ℝ 1 ≃ₙₐ[ℝ] J33 ℝ (-1)) := by
  rintro ⟨φ⟩
  let w : J33 ℝ (-1) := j33Basis ℝ (-1) 0 + j33Basis ℝ (-1) 1
  let x : J33 ℝ 1 := φ.symm w
  have hw2 : w * w = 0 := by
    apply (j33Basis ℝ (-1)).ext_elem; intro i
    have h0 : w.val 0 = 1 := by simp [w]
    have h1 : w.val 1 = 1 := by simp [w]
    fin_cases i <;> simp [j33Basis_repr, h0, h1]
  have hx2 : x * x = 0 := by
    rw [show x * x = φ.symm (w * w) from (map_mul φ.symm w w).symm, hw2, map_zero]
  have hxsq : x.val 0 ^ 2 + x.val 1 ^ 2 = 0 := by
    simpa [sq] using congrArg (fun u : J33 ℝ 1 ↦ u.val 2) hx2
  have hx0 : x.val 0 = 0 := by nlinarith [sq_nonneg (x.val 0), sq_nonneg (x.val 1)]
  have hx1 : x.val 1 = 0 := by nlinarith [sq_nonneg (x.val 0), sq_nonneg (x.val 1)]
  have hxann : x * φ.symm (j33Basis ℝ (-1) 0) = 0 := by
    apply (j33Basis ℝ 1).ext_elem; intro i; fin_cases i <;> simp [j33Basis_repr, hx0, hx1]
  have hwe0 : w * j33Basis ℝ (-1) 0 = 0 := by
    calc w * j33Basis ℝ (-1) 0 = φ x * φ (φ.symm (j33Basis ℝ (-1) 0)) := by simp [x]
      _ = φ (x * φ.symm (j33Basis ℝ (-1) 0)) := (map_mul φ _ _).symm
      _ = 0 := by rw [hxann, map_zero]
  have h1 : (j33Basis ℝ (-1)).repr (w * j33Basis ℝ (-1) 0) 2 = 0 := by
    rw [hwe0, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  simp [w, j33Basis_repr] at h1

private lemma j33_structConst_apply {K : Type*} [CommRing K] (α : K) (i j m : Fin 3) :
    structConst (j33Basis K α) i j m =
      if m = 2 then (if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then α else 0) else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases m <;> simp [structConst_def, j33Basis_repr]

/-- Over any algebraically closed `ℝ`-algebra `K` (such as `AlgebraicClosure ℝ`), the scalar
extensions of `J33 ℝ 1` and `J33 ℝ (-1)` are isomorphic via `diag(1, i, 1)` where `i ^ 2 = -1`. -/
theorem baseChangeAlg_j33_real_one_equiv_neg_one {K : Type*} [Field K] [Algebra ℝ K]
    [IsAlgClosed K] :
    Nonempty (baseChangeAlg (j33Basis ℝ 1) K ≃ₙₐ[K] baseChangeAlg (j33Basis ℝ (-1)) K) := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 + 1 : Polynomial K) (by
    rw [← Polynomial.C_1, Polynomial.degree_X_pow_add_C (by norm_num)]; simp)
  have hi2 : i * i = -1 := by
    have hev : i ^ 2 + 1 = 0 := by simpa [Polynomial.IsRoot] using hi
    calc i * i = i ^ 2 := (sq i).symm
      _ = -1 := eq_neg_of_add_eq_zero_left hev
  let eLin : baseChangeAlg (j33Basis ℝ 1) K ≃ₗ[K] baseChangeAlg (j33Basis ℝ (-1)) K :=
    { toFun := fun x ↦ ⟨![x.val 0, i * x.val 1, x.val 2]⟩
      invFun := fun y ↦ ⟨![y.val 0, (-i) * y.val 1, y.val 2]⟩
      left_inv := fun x ↦ BilinAlg.ext (funext fun r ↦ by
        fin_cases r <;> try rfl
        change (-i) * (i * x.val 1) = x.val 1
        rw [← mul_assoc, neg_mul, hi2, neg_neg, one_mul])
      right_inv := fun y ↦ BilinAlg.ext (funext fun r ↦ by
        fin_cases r <;> try rfl
        change i * ((-i) * y.val 1) = y.val 1
        rw [← mul_assoc, mul_neg, hi2, neg_neg, one_mul])
      map_add' := fun x y ↦ BilinAlg.ext (funext fun r ↦ by fin_cases r <;> simp [mul_add])
      map_smul' := fun c x ↦ BilinAlg.ext (funext fun r ↦ by
        fin_cases r <;> simp [RingHom.id_apply]; ring) }
  have heval : ∀ z : baseChangeAlg (j33Basis ℝ 1) K,
      (eLin z).val 0 = z.val 0 ∧ (eLin z).val 1 = i * z.val 1 ∧ (eLin z).val 2 = z.val 2 :=
    fun _ ↦ ⟨rfl, rfl, rfl⟩
  refine ⟨{ toFun := eLin, invFun := eLin.symm
            left_inv := eLin.left_inv, right_inv := eLin.right_inv
            map_add' := map_add eLin, map_smul' := map_smul eLin
            map_mul' := fun x y ↦ BilinAlg.ext (funext fun m ↦ by
              fin_cases m
              · simp [heval, j33_structConst_apply]
              · simp [heval, j33_structConst_apply]
              · change (eLin (x * y)).val 2 = (eLin x * eLin y).val 2
                rw [(heval (x * y)).2.2]
                simp only [BilinAlg.mul_val, baseChangeMul_apply, Fin.sum_univ_three,
                  j33_structConst_apply, Fin.isValue, heval]
                norm_num
                calc x.val 1 * y.val 1 = -(i * i) * (x.val 1 * y.val 1) := by
                      rw [hi2, neg_neg, one_mul]
                  _ = -(i * x.val 1 * (i * y.val 1)) := by ring) }⟩

/-- `(1 : MvPolynomial (IsoVar 3) ℝ) ∉ isoIdeal (j33Basis ℝ 1) (j33Basis ℝ (-1))`, even though
`J33 ℝ 1` and `J33 ℝ (-1)` are not isomorphic over `ℝ`. -/
theorem one_notMem_isoIdeal_j33_real :
    (1 : MvPolynomial (IsoVar 3) ℝ) ∉ isoIdeal (j33Basis ℝ 1) (j33Basis ℝ (-1)) :=
  (exists_baseChangeAlg_iso_iff_one_notMem_isoIdeal (K := AlgebraicClosure ℝ)
    (j33Basis ℝ 1) (j33Basis ℝ (-1))).mp baseChangeAlg_j33_real_one_equiv_neg_one

/-- Counterexample over `ℝ` to the Gr\"obner isomorphism test in Section 6 of
`arXiv:1301.6349v4`: `J33 ℝ 1` and `J33 ℝ (-1)` are non-isomorphic over `ℝ`, yet `1 ∉ isoIdeal`
and for every monomial order `m` the reduced Gr\"obner basis `G` satisfies `G ≠ {1}`. -/
theorem erratum_algorithm_real_counterexample :
    ¬ Nonempty (J33 ℝ 1 ≃ₙₐ[ℝ] J33 ℝ (-1)) ∧
      (1 : MvPolynomial (IsoVar 3) ℝ) ∉ isoIdeal (j33Basis ℝ 1) (j33Basis ℝ (-1)) ∧
      ∀ (m : MonomialOrder (IsoVar 3)) (G : Set (MvPolynomial (IsoVar 3) ℝ)),
        m.IsReducedGroebnerBasis G (isoIdeal (j33Basis ℝ 1) (j33Basis ℝ (-1))) → G ≠ {1} := by
  refine ⟨not_nonempty_j33_real_one_equiv_neg_one, one_notMem_isoIdeal_j33_real, fun m G hG h ↦ ?_⟩
  exact one_notMem_isoIdeal_j33_real
    ((isReducedGroebnerBasis_eq_singleton_one_iff_one_mem hG).mpr h)

end RealCounterexample

end Papers.arxiv_1301_6349
