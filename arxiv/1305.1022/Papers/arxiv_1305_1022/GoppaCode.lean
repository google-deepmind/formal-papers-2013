module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Drissi, Ahmed Asimi, "A New Approach
   to Decoding of Rational Irreducible Goppa code", arXiv:1305.1022,
   https://arxiv.org/abs/1305.1022. Original paper copyright (c) 2013 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.AlternantGoppa
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Binary Rational Goppa Codes, Characterizations, Correction Capacity, and Syndromes

This module formalizes Sections II and III of Ahmed Drissi and Ahmed Asimi,
*A New Approach to Decoding of Rational Irreducible Goppa code* (`arXiv:1305.1022`):

* **Section II** (`invLinearMod`, `X_sub_C_mul_invLinearMod`): explicit polynomial representative
  of `(X - α)⁻¹ mod g(X)` of degree `< g.natDegree`.
* **Section III.1** (`rationalGoppaCode`): the rational binary Goppa code `Γ(L, g)` over `𝔽₂`
  defined via the vanishing of the rational syndrome `∑ cᵢ ((X - αᵢ)⁻¹ mod g(X))`.
* **Section III.2** (`goppaControlMatrix`, `codewordLocatorPoly`, `goppaCode_characterization`,
  `rationalGoppaCode_eq_goppaCode`): equivalence between (i) rational syndrome vanishing,
  (ii) parity-check matrix equation `H aᵀ = 0`, and (iii) divisibility `g ∣ σₐ'`, together with
  exact equality with the canonical `PaperLib` carrier `InformationTheory.goppaCode`.
* **Section III.3** (`isUnit_goppaControlMatrix_submatrix`,
  `natDegree_add_one_le_hammingNorm_of_mem_rationalGoppaCode`,
  `rationalGoppaCode_sq_eq_self_of_squarefree`,
  `two_mul_natDegree_add_one_le_hammingNorm_of_squarefree`): invertibility of every `r × r`
  submatrix of `H`, minimum distance `≥ r + 1` (unique decoding up to `⌊r / 2⌋` errors), and the
  doubled bound `Γ(L, g) = Γ(L, g²)` with minimum distance `≥ 2 r + 1` (unique decoding up to `r`
  errors) when `g` is square-free (in particular irreducible), reusing
  `InformationTheory.goppaCode_sq_eq_self_of_binary_squarefree`.
* **Section III.4** (`goppaSyndrome`, `extendedSyndrome`, `goppaSyndrome_add_codeword`,
  `extendedSyndrome_add_period_of_pos`, `extendedSyndrome_add_period_of_ne_zero`,
  `extendedSyndrome_zero_period_counterexample`): syndrome linearity and `(2 ^ m - 1)`-periodicity
  of the extended syndrome sequence, including a concrete counterexample at index `j = 0` when
  `0` lies in the support `L`.
-/

public section

noncomputable section

open Polynomial
open scoped BigOperators Matrix

namespace Papers.arxiv_1305_1022

/-! ### Section II: Explicit inverse of `X - α` modulo `g` -/

section InvLinearMod

/-- Explicit polynomial representative of `(X - α)⁻¹ mod g(X)` from Section II of
`arXiv:1305.1022`:
`-(g.eval α)⁻¹ * ∑_{k=1}^{r} gₖ (∑_{i=0}^{k-1} α^{k - 1 - i} Xⁱ)`. -/
def invLinearMod {E : Type*} [Field E] (g : E[X]) (α : E) : E[X] :=
  -Polynomial.C (g.eval α)⁻¹ *
    ∑ k ∈ Finset.Icc 1 g.natDegree,
      Polynomial.C (g.coeff k) *
        ∑ i ∈ Finset.range k, Polynomial.C (α ^ (k - 1 - i)) * Polynomial.X ^ i

private lemma X_sub_C_mul_geom_sum {E : Type*} [CommRing E] (α : E) (k : ℕ) :
    (Polynomial.X - Polynomial.C α) *
        (∑ i ∈ Finset.range k, Polynomial.C (α ^ (k - 1 - i)) * Polynomial.X ^ i) =
      Polynomial.X ^ k - Polynomial.C (α ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hshift :
        ∑ i ∈ Finset.range k, Polynomial.C (α ^ (k - i)) * Polynomial.X ^ i =
          Polynomial.C α *
            ∑ i ∈ Finset.range k, Polynomial.C (α ^ (k - 1 - i)) * Polynomial.X ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i < k := Finset.mem_range.mp hi
      have hexp : k - i = (k - 1 - i) + 1 := by omega
      rw [hexp, pow_succ', map_mul, mul_assoc]
    have hsum1 :
        (Polynomial.X - Polynomial.C α) *
            ∑ i ∈ Finset.range k, Polynomial.C (α ^ (k + 1 - 1 - i)) * Polynomial.X ^ i =
          Polynomial.C α * (Polynomial.X ^ k - Polynomial.C (α ^ k)) := by
      have hsimp :
          ∑ i ∈ Finset.range k, Polynomial.C (α ^ (k + 1 - 1 - i)) * Polynomial.X ^ i =
            ∑ i ∈ Finset.range k, Polynomial.C (α ^ (k - i)) * Polynomial.X ^ i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp
      rw [hsimp, hshift, mul_left_comm, ih]
    rw [hsum1]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, map_one, one_mul, map_pow]
    ring

/-- Polynomial difference identity from Section II of `arXiv:1305.1022`:
`g(X) - g(α) = (X - α) * ∑_{k=1}^{r} gₖ (∑_{i=0}^{k-1} α^{k-1-i} Xⁱ)`. -/
theorem sub_eval_eq_X_sub_C_mul_sum {E : Type*} [Field E] (g : E[X]) (α : E) :
    g - Polynomial.C (g.eval α) =
      (Polynomial.X - Polynomial.C α) *
        ∑ k ∈ Finset.Icc 1 g.natDegree,
          Polynomial.C (g.coeff k) *
            ∑ i ∈ Finset.range k, Polynomial.C (α ^ (k - 1 - i)) * Polynomial.X ^ i := by
  rw [Finset.mul_sum]
  have hterm : ∀ k ∈ Finset.Icc 1 g.natDegree,
      (Polynomial.X - Polynomial.C α) *
          (Polynomial.C (g.coeff k) *
            ∑ i ∈ Finset.range k, Polynomial.C (α ^ (k - 1 - i)) * Polynomial.X ^ i) =
        Polynomial.C (g.coeff k) * (Polynomial.X ^ k - Polynomial.C (α ^ k)) := by
    intro k _
    rw [mul_left_comm, X_sub_C_mul_geom_sum]
  rw [Finset.sum_congr rfl hterm]
  have hg_sum : g = ∑ k ∈ Finset.range (g.natDegree + 1),
      Polynomial.C (g.coeff k) * Polynomial.X ^ k := g.as_sum_range_C_mul_X_pow
  have hev_sum : Polynomial.C (g.eval α) =
      ∑ k ∈ Finset.range (g.natDegree + 1),
        Polynomial.C (g.coeff k) * Polynomial.C (α ^ k) := by
    rw [Polynomial.eval_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [map_mul]
  conv_lhs => rw [hev_sum]
  conv_lhs => arg 1; rw [hg_sum]
  rw [← Finset.sum_sub_distrib]
  have hsplit : Finset.range (g.natDegree + 1) = insert 0 (Finset.Icc 1 g.natDegree) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp only [pow_zero, map_one, mul_one, sub_self, zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Modular inverse identity from Section II of `arXiv:1305.1022`:
`(X - α) * invLinearMod g α = 1 - C (g.eval α)⁻¹ * g` whenever `g.eval α ≠ 0`. -/
theorem X_sub_C_mul_invLinearMod {E : Type*} [Field E] {g : E[X]} {α : E}
    (hα : g.eval α ≠ 0) :
    (Polynomial.X - Polynomial.C α) * invLinearMod g α =
      1 - Polynomial.C (g.eval α)⁻¹ * g := by
  unfold invLinearMod
  rw [mul_left_comm, ← sub_eval_eq_X_sub_C_mul_sum]
  have hinv : Polynomial.C (g.eval α)⁻¹ * Polynomial.C (g.eval α) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hα, map_one]
  calc -Polynomial.C (g.eval α)⁻¹ * (g - Polynomial.C (g.eval α))
      = Polynomial.C (g.eval α)⁻¹ * Polynomial.C (g.eval α) - Polynomial.C (g.eval α)⁻¹ * g := by
        ring
    _ = 1 - Polynomial.C (g.eval α)⁻¹ * g := by rw [hinv]

/-- Explicit coefficient formula for `invLinearMod g α`: for `t < g.natDegree`, the coefficient
of `X^t` is `-(g.eval α)⁻¹ * ∑_{k = t + 1}^{g.natDegree} gₖ α^{k - 1 - t}`, and for
`t ≥ g.natDegree` it vanishes. -/
theorem coeff_invLinearMod {E : Type*} [Field E] (g : E[X]) (α : E) (t : ℕ) :
    (invLinearMod g α).coeff t =
      -(g.eval α)⁻¹ *
        ∑ k ∈ Finset.Icc (t + 1) g.natDegree, g.coeff k * α ^ (k - 1 - t) := by
  unfold invLinearMod
  rw [neg_mul, Polynomial.coeff_neg, Polynomial.coeff_C_mul, ← neg_mul]
  congr 1
  rw [Polynomial.finsetSum_coeff]
  have hinner : ∀ k ∈ Finset.Icc 1 g.natDegree,
      (Polynomial.C (g.coeff k) *
          ∑ i ∈ Finset.range k, Polynomial.C (α ^ (k - 1 - i)) * Polynomial.X ^ i).coeff t =
        if t < k then g.coeff k * α ^ (k - 1 - t) else 0 := by
    intro k _
    rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    by_cases htk : t < k
    · simp only [htk, ↓reduceIte]
      rw [Finset.sum_eq_single t]
      · rw [Polynomial.coeff_C_mul_X_pow]
        simp
      · intro i _ hit
        rw [Polynomial.coeff_C_mul_X_pow]
        simp [hit.symm]
      · intro htmem
        exact absurd (Finset.mem_range.mpr htk) htmem
    · simp only [htk, ↓reduceIte]
      rw [Finset.sum_eq_zero, mul_zero]
      intro i hi
      have hik : i < k := Finset.mem_range.mp hi
      have hne : t ≠ i := by omega
      rw [Polynomial.coeff_C_mul_X_pow]
      simp [hne]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc]
  omega

/-- Every coefficient of `invLinearMod g α` at degree `t ≥ g.natDegree` vanishes. -/
theorem coeff_invLinearMod_eq_zero_of_ge {E : Type*} [Field E] (g : E[X]) (α : E) {t : ℕ}
    (ht : g.natDegree ≤ t) :
    (invLinearMod g α).coeff t = 0 := by
  rw [coeff_invLinearMod]
  have hemp : Finset.Icc (t + 1) g.natDegree = ∅ := by
    ext k
    simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
    omega
  simp [hemp]

/-- The degree of `invLinearMod g α` is strictly smaller than `g.degree` whenever `g ≠ 0`. -/
theorem degree_invLinearMod_lt {E : Type*} [Field E] {g : E[X]} (hg0 : g ≠ 0) (α : E) :
    (invLinearMod g α).degree < g.degree := by
  rw [Polynomial.degree_eq_natDegree hg0, Polynomial.degree_lt_iff_coeff_zero]
  intro t ht
  exact coeff_invLinearMod_eq_zero_of_ge g α ht

end InvLinearMod

/-! ### Section III.1 & III.2: Rational binary Goppa code and three-way characterization -/

section GoppaCharacterization

/-- The rational syndrome polynomial `∑ i, cᵢ * invLinearMod g (L i)` associated to a binary word
`c : Fin n → ZMod 2` in Section III.1 of `arXiv:1305.1022`. -/
def rationalGoppaSyndrome {E : Type*} [Field E] [Algebra (ZMod 2) E] {n : ℕ}
    (L : Fin n → E) (g : E[X]) (c : Fin n → ZMod 2) : E[X] :=
  ∑ i : Fin n, Polynomial.C (algebraMap (ZMod 2) E (c i)) * invLinearMod g (L i)

/-- The `ZMod 2`-linear map sending a word `c : Fin n → ZMod 2` to its rational syndrome
polynomial `rationalGoppaSyndrome L g c`. -/
def rationalGoppaSyndromeLin {E : Type*} [Field E] [Algebra (ZMod 2) E] {n : ℕ}
    (L : Fin n → E) (g : E[X]) : (Fin n → ZMod 2) →ₗ[ZMod 2] E[X] where
  toFun := rationalGoppaSyndrome L g
  map_add' a b := by
    simp only [rationalGoppaSyndrome, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' r a := by
    simp only [rationalGoppaSyndrome, Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply (ZMod 2) E E[X], Polynomial.algebraMap_eq,
      mul_assoc]

/-- The **rational binary Goppa code** `Γ(L, g)` from Section III.1 of `arXiv:1305.1022`, defined
as the `𝔽₂`-linear code of words `c : Fin n → ZMod 2` whose rational syndrome
`∑ i, cᵢ ((X - L i)⁻¹ mod g(X))` vanishes. -/
def rationalGoppaCode {E : Type*} [Field E] [Algebra (ZMod 2) E] {n : ℕ}
    (L : Fin n → E) (g : E[X]) : TauCeti.LinearCode (ZMod 2) (Fin n) :=
  LinearMap.ker (rationalGoppaSyndromeLin L g)

/-- Membership in `rationalGoppaCode L g` is vanishing of the rational syndrome polynomial. -/
theorem mem_rationalGoppaCode_iff {E : Type*} [Field E] [Algebra (ZMod 2) E] {n : ℕ}
    {L : Fin n → E} {g : E[X]} {c : Fin n → ZMod 2} :
    c ∈ rationalGoppaCode L g ↔ rationalGoppaSyndrome L g c = 0 :=
  Iff.rfl

/-- The control (parity-check) matrix `H` of size `g.natDegree × n` from Section III.2 of
`arXiv:1305.1022`: the product of the `r × n` Vandermonde matrix `(L i ^ j)` and the diagonal
matrix `diag(g(L i)⁻¹)`. -/
def goppaControlMatrix {E : Type*} [Field E] {n : ℕ} (L : Fin n → E) (g : E[X]) :
    Matrix (Fin g.natDegree) (Fin n) E :=
  (Matrix.of fun (j : Fin g.natDegree) (i : Fin n) ↦ L i ^ (j : ℕ)) *
    Matrix.diagonal (fun i : Fin n ↦ (g.eval (L i))⁻¹)

/-- Entrywise formula for `goppaControlMatrix L g`. -/
@[simp]
theorem goppaControlMatrix_apply {E : Type*} [Field E] {n : ℕ} (L : Fin n → E) (g : E[X])
    (j : Fin g.natDegree) (i : Fin n) :
    goppaControlMatrix L g j i = L i ^ (j : ℕ) * (g.eval (L i))⁻¹ := by
  simp [goppaControlMatrix, Matrix.mul_diagonal]

/-- The locator polynomial `σₐ(X) = ∏ i, (X - L i)^{aᵢ}` from Section III.2 of
`arXiv:1305.1022`. -/
def codewordLocatorPoly {E : Type*} [Field E] {n : ℕ} (L : Fin n → E) (a : Fin n → ZMod 2) :
    E[X] :=
  ∏ i : Fin n, (Polynomial.X - Polynomial.C (L i)) ^ (a i).val

private lemma zmod2_val_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Product-over-support formula for `codewordLocatorPoly L a`:
`σₐ(X) = ∏_{i : aᵢ = 1} (X - L i)`. -/
theorem codewordLocatorPoly_eq_prod_filter {E : Type*} [Field E] {n : ℕ}
    (L : Fin n → E) (a : Fin n → ZMod 2) :
    codewordLocatorPoly L a =
      ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ a i = 1),
        (Polynomial.X - Polynomial.C (L i)) := by
  unfold codewordLocatorPoly
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ a i = 1)]
  have h1 :
      ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ a i = 1),
          (Polynomial.X - Polynomial.C (L i)) ^ (a i).val =
        ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ a i = 1),
          (Polynomial.X - Polynomial.C (L i)) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hai : a i = 1 := (Finset.mem_filter.mp hi).2
    rw [hai, ZMod.val_one, pow_one]
  have h0 :
      ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬a i = 1),
          (Polynomial.X - Polynomial.C (L i)) ^ (a i).val = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hne : a i ≠ 1 := (Finset.mem_filter.mp hi).2
    have hai : a i = 0 := (zmod2_val_cases (a i)).resolve_right hne
    rw [hai, ZMod.val_zero, pow_zero]
  rw [h1, h0, mul_one]

private lemma rationalGoppaSyndrome_eq_sum_filter {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {n : ℕ} (L : Fin n → E) (g : E[X]) (a : Fin n → ZMod 2) :
    rationalGoppaSyndrome L g a =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ a i = 1), invLinearMod g (L i) := by
  unfold rationalGoppaSyndrome
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ a i = 1)]
  have h1 :
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ a i = 1),
          Polynomial.C (algebraMap (ZMod 2) E (a i)) * invLinearMod g (L i) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ a i = 1), invLinearMod g (L i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hai : a i = 1 := (Finset.mem_filter.mp hi).2
    rw [hai, map_one, map_one, one_mul]
  have h0 :
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬a i = 1),
          Polynomial.C (algebraMap (ZMod 2) E (a i)) * invLinearMod g (L i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hne : a i ≠ 1 := (Finset.mem_filter.mp hi).2
    have hai : a i = 0 := (zmod2_val_cases (a i)).resolve_right hne
    rw [hai, map_zero, map_zero, zero_mul]
  rw [h1, h0, add_zero]

/-- Coefficient formula for `rationalGoppaSyndrome L g a` in terms of the power-sum moments
`Aⱼ = (goppaControlMatrix L g *ᵥ embed a) j`, matching the proof of Section III.2 of
`arXiv:1305.1022`. -/
theorem coeff_rationalGoppaSyndrome {E : Type*} [Field E] [Algebra (ZMod 2) E] {n : ℕ}
    (L : Fin n → E) (g : E[X]) (a : Fin n → ZMod 2) (t : ℕ) :
    (rationalGoppaSyndrome L g a).coeff t =
      -∑ k ∈ Finset.Icc (t + 1) g.natDegree,
        g.coeff k *
          ∑ i : Fin n, algebraMap (ZMod 2) E (a i) * (g.eval (L i))⁻¹ * L i ^ (k - 1 - t) := by
  unfold rationalGoppaSyndrome
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, coeff_invLinearMod]
  have hrew : ∀ i : Fin n,
      algebraMap (ZMod 2) E (a i) *
          (-(g.eval (L i))⁻¹ *
            ∑ k ∈ Finset.Icc (t + 1) g.natDegree, g.coeff k * L i ^ (k - 1 - t)) =
        -(∑ k ∈ Finset.Icc (t + 1) g.natDegree,
          g.coeff k * (algebraMap (ZMod 2) E (a i) * (g.eval (L i))⁻¹ * L i ^ (k - 1 - t))) := by
    intro i
    rw [neg_mul, mul_neg, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hrew, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]

/-- **Theorem (Section III.2, (i) ↔ (ii))** of `arXiv:1305.1022`:
a binary word `a` belongs to `rationalGoppaCode L g` if and only if
`goppaControlMatrix L g *ᵥ embed a = 0`. -/
theorem mem_rationalGoppaCode_iff_controlMatrix_mulVec {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {n : ℕ} {L : Fin n → E} {g : E[X]} {a : Fin n → ZMod 2} :
    a ∈ rationalGoppaCode L g ↔
      goppaControlMatrix L g *ᵥ (fun i ↦ algebraMap (ZMod 2) E (a i)) = 0 := by
  have hmul : ∀ j : Fin g.natDegree,
      (goppaControlMatrix L g *ᵥ (fun i ↦ algebraMap (ZMod 2) E (a i))) j =
        ∑ i : Fin n, algebraMap (ZMod 2) E (a i) * (g.eval (L i))⁻¹ * L i ^ (j : ℕ) := by
    intro j
    simp only [Matrix.mulVec, dotProduct, goppaControlMatrix_apply]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  constructor
  · intro ha
    rw [mem_rationalGoppaCode_iff] at ha
    by_cases hg0 : g.natDegree = 0
    · ext j
      exact Fin.elim0 (hg0 ▸ j)
    · have hg_ne : g ≠ 0 := by
        intro h
        exact hg0 (by simp [h])
      have hlead : g.coeff g.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
      let A : ℕ → E := fun j ↦
        ∑ i : Fin n, algebraMap (ZMod 2) E (a i) * (g.eval (L i))⁻¹ * L i ^ j
      have hA : ∀ j < g.natDegree, A j = 0 := by
        intro j hj
        induction j using Nat.strong_induction_on with
        | ind j ih =>
          have ht : g.natDegree - 1 - j < g.natDegree := by omega
          have hcoeff : (rationalGoppaSyndrome L g a).coeff (g.natDegree - 1 - j) = 0 := by
            rw [ha, Polynomial.coeff_zero]
          rw [coeff_rationalGoppaSyndrome, neg_eq_zero] at hcoeff
          have hsplit : Finset.Icc (g.natDegree - 1 - j + 1) g.natDegree =
              insert g.natDegree (Finset.Icc (g.natDegree - 1 - j + 1) (g.natDegree - 1)) := by
            ext k
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)] at hcoeff
          have htail :
              ∑ k ∈ Finset.Icc (g.natDegree - 1 - j + 1) (g.natDegree - 1),
                g.coeff k * A (k - 1 - (g.natDegree - 1 - j)) = 0 := by
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            simp only [Finset.mem_Icc] at hk
            have hlt : k - 1 - (g.natDegree - 1 - j) < j := by omega
            rw [ih _ hlt (by omega), mul_zero]
          have htop : g.natDegree - 1 - (g.natDegree - 1 - j) = j := by omega
          change g.coeff g.natDegree * A (g.natDegree - 1 - (g.natDegree - 1 - j)) +
              ∑ k ∈ Finset.Icc (g.natDegree - 1 - j + 1) (g.natDegree - 1),
                g.coeff k * A (k - 1 - (g.natDegree - 1 - j)) = 0 at hcoeff
          rw [htop, htail, add_zero] at hcoeff
          exact (mul_eq_zero.mp hcoeff).resolve_left hlead
      ext j
      rw [hmul j]
      exact hA j.1 j.2
  · intro hH
    rw [mem_rationalGoppaCode_iff]
    ext t
    rw [Polynomial.coeff_zero, coeff_rationalGoppaSyndrome, neg_eq_zero]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk
    have hlt : k - 1 - t < g.natDegree := by omega
    have hzero := congrFun hH ⟨k - 1 - t, hlt⟩
    rw [hmul ⟨k - 1 - t, hlt⟩] at hzero
    simp only [hzero, Pi.zero_apply, mul_zero]

/-- Exact equality between the rational binary Goppa code `rationalGoppaCode L g` and the
canonical `PaperLib` carrier `InformationTheory.goppaCode (ZMod 2) L g hL`. -/
theorem rationalGoppaCode_eq_goppaCode {E : Type*} [Field E] [Algebra (ZMod 2) E] {n : ℕ}
    (L : Fin n → E) (g : E[X]) (hL : ∀ i, g.eval (L i) ≠ 0) :
    rationalGoppaCode L g = InformationTheory.goppaCode (ZMod 2) L g hL := by
  ext a
  rw [mem_rationalGoppaCode_iff_controlMatrix_mulVec, InformationTheory.goppaCode_def,
    InformationTheory.mem_alternantCode_iff_forall_pow]
  constructor
  · intro hH k hk
    have hk0 := congrFun hH ⟨k, hk⟩
    simp only [Matrix.mulVec, dotProduct, goppaControlMatrix_apply, Pi.zero_apply] at hk0
    simpa [InformationTheory.coe_goppaUnit, mul_comm, mul_left_comm, mul_assoc] using hk0
  · intro h
    ext k
    have hk0 := h k.1 k.2
    simp only [Matrix.mulVec, dotProduct, goppaControlMatrix_apply, Pi.zero_apply]
    simpa [InformationTheory.coe_goppaUnit, mul_comm, mul_left_comm, mul_assoc] using hk0

private lemma derivative_finset_prod_X_sub_C {E ι : Type*} [CommRing E] [DecidableEq ι]
    (S : Finset ι) (L : ι → E) :
    Polynomial.derivative (∏ i ∈ S, (Polynomial.X - Polynomial.C (L i))) =
      ∑ i ∈ S, ∏ j ∈ S.erase i, (Polynomial.X - Polynomial.C (L j)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul, ih,
      Finset.sum_insert has, Finset.erase_insert has, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : a ≠ i := fun h ↦ has (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [has])]

/-- **Theorem (Section III.2, (i) ↔ (iii))** of `arXiv:1305.1022`:
a binary word `a` belongs to `rationalGoppaCode L g` if and only if
`g` divides the formal derivative of `codewordLocatorPoly L a`. -/
theorem mem_rationalGoppaCode_iff_dvd_derivative_locatorPoly {E : Type*} [Field E]
    [Algebra (ZMod 2) E] {n : ℕ} {L : Fin n → E} {g : E[X]}
    (hg0 : g ≠ 0) (hL : ∀ i, g.eval (L i) ≠ 0) {a : Fin n → ZMod 2} :
    a ∈ rationalGoppaCode L g ↔ g ∣ Polynomial.derivative (codewordLocatorPoly L a) := by
  classical
  set S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ a i = 1)
  have hσ : codewordLocatorPoly L a = ∏ i ∈ S, (Polynomial.X - Polynomial.C (L i)) :=
    codewordLocatorPoly_eq_prod_filter L a
  have hsyn : rationalGoppaSyndrome L g a = ∑ i ∈ S, invLinearMod g (L i) :=
    rationalGoppaSyndrome_eq_sum_filter L g a
  have hderiv :
      Polynomial.derivative (codewordLocatorPoly L a) =
        ∑ i ∈ S, ∏ j ∈ S.erase i, (Polynomial.X - Polynomial.C (L j)) := by
    rw [hσ]
    exact derivative_finset_prod_X_sub_C S L
  have hkey :
      codewordLocatorPoly L a * rationalGoppaSyndrome L g a =
        Polynomial.derivative (codewordLocatorPoly L a) -
          g * ∑ i ∈ S,
            Polynomial.C (g.eval (L i))⁻¹ *
              ∏ j ∈ S.erase i, (Polynomial.X - Polynomial.C (L j)) := by
    rw [hsyn, Finset.mul_sum, hderiv, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hsplit : codewordLocatorPoly L a =
        (∏ j ∈ S.erase i, (Polynomial.X - Polynomial.C (L j))) *
          (Polynomial.X - Polynomial.C (L i)) := by
      rw [hσ, mul_comm, Finset.mul_prod_erase S (fun j ↦ Polynomial.X - Polynomial.C (L j)) hi]
    rw [hsplit, mul_assoc, X_sub_C_mul_invLinearMod (hL i)]
    ring
  have hcop : IsCoprime g (codewordLocatorPoly L a) := by
    rw [hσ]
    refine IsCoprime.prod_right fun i _ ↦ ?_
    have hirr : Irreducible (Polynomial.X - Polynomial.C (L i)) :=
      Polynomial.irreducible_X_sub_C (L i)
    have hnotdvd : ¬ (Polynomial.X - Polynomial.C (L i)) ∣ g := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      exact hL i
    exact (hirr.coprime_iff_not_dvd.mpr hnotdvd).symm
  have hdeg_lt : (rationalGoppaSyndrome L g a).degree < g.degree := by
    rw [hsyn]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le S _) ?_
    rw [Finset.sup_lt_iff]
    · intro i _
      exact degree_invLinearMod_lt hg0 (L i)
    · rw [Polynomial.degree_eq_natDegree hg0]
      exact WithBot.bot_lt_coe _
  rw [mem_rationalGoppaCode_iff]
  constructor
  · intro ha
    rw [ha, mul_zero] at hkey
    have heq : Polynomial.derivative (codewordLocatorPoly L a) =
        g * ∑ i ∈ S,
          Polynomial.C (g.eval (L i))⁻¹ *
            ∏ j ∈ S.erase i, (Polynomial.X - Polynomial.C (L j)) :=
      sub_eq_zero.mp hkey.symm
    exact ⟨_, heq⟩
  · intro hdvd
    have hdvd_mul : g ∣ codewordLocatorPoly L a * rationalGoppaSyndrome L g a := by
      rw [hkey]
      exact dvd_sub hdvd (dvd_mul_right g _)
    have hdvd_syn : g ∣ rationalGoppaSyndrome L g a := hcop.dvd_of_dvd_mul_left hdvd_mul
    by_contra hne
    have hle : g.degree ≤ (rationalGoppaSyndrome L g a).degree :=
      Polynomial.degree_le_of_dvd hdvd_syn hne
    exact not_lt_of_ge hle hdeg_lt

/-- **Theorem (Section III.2, Full Characterization)** of `arXiv:1305.1022`:
the three conditions (i) rational syndrome vanishing, (ii) `H aᵀ = 0`, and (iii) `g ∣ σₐ'`
are pairwise equivalent. -/
theorem goppaCode_characterization {E : Type*} [Field E] [Algebra (ZMod 2) E] {n : ℕ}
    {L : Fin n → E} {g : E[X]} (hg0 : g ≠ 0) (hL : ∀ i, g.eval (L i) ≠ 0)
    (a : Fin n → ZMod 2) :
    List.TFAE
      [ rationalGoppaSyndrome L g a = 0,
        goppaControlMatrix L g *ᵥ (fun i ↦ algebraMap (ZMod 2) E (a i)) = 0,
        g ∣ Polynomial.derivative (codewordLocatorPoly L a) ] := by
  tfae_have 1 ↔ 2 := mem_rationalGoppaCode_iff_controlMatrix_mulVec
  tfae_have 1 ↔ 3 := mem_rationalGoppaCode_iff_dvd_derivative_locatorPoly hg0 hL
  tfae_finish

end GoppaCharacterization

/-! ### Section III.3: Correction capacity and square-free doubling -/

section CorrectionCapacity

/-- **Section III.3 (Submatrix invertibility)** of `arXiv:1305.1022`:
any `r × r` column submatrix of `goppaControlMatrix L g` is invertible when `L` is injective
and `g` does not vanish on `L`. -/
theorem isUnit_goppaControlMatrix_submatrix {E : Type*} [Field E] {n : ℕ}
    {L : Fin n → E} {g : E[X]} (hLinj : Function.Injective L) (hL : ∀ i, g.eval (L i) ≠ 0)
    (φ : Fin g.natDegree ↪ Fin n) :
    IsUnit ((goppaControlMatrix L g).submatrix id φ) := by
  have hfac :
      (goppaControlMatrix L g).submatrix id φ =
        (Matrix.vandermonde (fun j : Fin g.natDegree ↦ L (φ j)))ᵀ *
          Matrix.diagonal (fun j : Fin g.natDegree ↦ (g.eval (L (φ j)))⁻¹) := by
    ext i j
    simp [Matrix.mul_diagonal, Matrix.vandermonde_apply]
  rw [hfac, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_diagonal, isUnit_iff_ne_zero]
  refine mul_ne_zero ?_ ?_
  · rw [Matrix.det_vandermonde_ne_zero_iff]
    exact hLinj.comp φ.injective
  · exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ inv_ne_zero (hL (φ j))

/-- **Section III.3 (Minimum weight bound)** of `arXiv:1305.1022`:
no nonzero codeword in `rationalGoppaCode L g` has Hamming weight `≤ g.natDegree`; hence every
nonzero codeword has weight at least `g.natDegree + 1`. -/
theorem natDegree_add_one_le_hammingNorm_of_mem_rationalGoppaCode {E : Type*} [Field E]
    [Algebra (ZMod 2) E] {n : ℕ} {L : Fin n → E} {g : E[X]}
    (hLinj : Function.Injective L) (hL : ∀ i, g.eval (L i) ≠ 0)
    {c : Fin n → ZMod 2} (hc : c ∈ rationalGoppaCode L g) (hc0 : c ≠ 0) :
    g.natDegree + 1 ≤ hammingNorm c := by
  classical
  by_contra hlt
  have hle : hammingNorm c ≤ g.natDegree := by omega
  set S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ c i ≠ 0)
  have hcard : S.card = hammingNorm c := by
    simp [S, hammingNorm]
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hc0
    ext i
    by_contra hci
    have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩
    simp [hemp] at hi
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let w : Fin S.card → E := fun j ↦
    algebraMap (ZMod 2) E (c (e j).1) * (g.eval (L (e j).1))⁻¹
  let V : Matrix (Fin S.card) (Fin S.card) E :=
    (Matrix.vandermonde (fun j : Fin S.card ↦ L (e j).1))ᵀ
  have hH : goppaControlMatrix L g *ᵥ (fun i ↦ algebraMap (ZMod 2) E (c i)) = 0 :=
    mem_rationalGoppaCode_iff_controlMatrix_mulVec.mp hc
  have hVw : V *ᵥ w = 0 := by
    ext k
    have hk_lt : (k : ℕ) < g.natDegree := lt_of_lt_of_le k.2 (hcard ▸ hle)
    have hrow := congrFun hH ⟨k.1, hk_lt⟩
    simp only [Matrix.mulVec, dotProduct, goppaControlMatrix_apply, Pi.zero_apply] at hrow
    simp only [Matrix.mulVec, dotProduct, V, Matrix.transpose_apply, Matrix.vandermonde_apply, w,
      Pi.zero_apply]
    have hsum_filter :
        ∑ i : Fin n, L i ^ (k : ℕ) * (g.eval (L i))⁻¹ * algebraMap (ZMod 2) E (c i) =
          ∑ i ∈ S, L i ^ (k : ℕ) * (g.eval (L i))⁻¹ * algebraMap (ZMod 2) E (c i) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ c i ≠ 0)]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬c i ≠ 0),
          L i ^ (k : ℕ) * (g.eval (L i))⁻¹ * algebraMap (ZMod 2) E (c i) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hci : c i = 0 := by simpa using (Finset.mem_filter.mp hi).2
        simp [hci]
      rw [h0, add_zero]
    rw [hsum_filter] at hrow
    have heq :
        ∑ j : Fin S.card, L (e j).1 ^ (k : ℕ) *
            (algebraMap (ZMod 2) E (c (e j).1) * (g.eval (L (e j).1))⁻¹) =
          ∑ i ∈ S, L i ^ (k : ℕ) * (g.eval (L i))⁻¹ * algebraMap (ZMod 2) E (c i) := by
      rw [← Finset.sum_coe_sort S]
      refine Fintype.sum_equiv e _ _ fun j ↦ by ring
    rw [heq, hrow]
  have hVdet : V.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    intro a b hab
    exact e.injective (Subtype.ext (hLinj hab))
  have hw0 : w = 0 := by
    have hVunit : IsUnit V := (Matrix.isUnit_iff_isUnit_det V).mpr (isUnit_iff_ne_zero.mpr hVdet)
    obtain ⟨U, hU⟩ := hVunit
    have hmul : (↑U⁻¹ : Matrix (Fin S.card) (Fin S.card) E) *ᵥ (V *ᵥ w) = 0 := by
      rw [hVw, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, ← hU, Units.inv_mul, Matrix.one_mulVec] at hmul
    exact hmul
  have hpos : 0 < S.card := Finset.card_pos.mpr hne
  have hw0_at := congrFun hw0 ⟨0, hpos⟩
  simp only [w, Pi.zero_apply] at hw0_at
  have hc_ne : c (e ⟨0, hpos⟩).1 ≠ 0 := (Finset.mem_filter.mp (e ⟨0, hpos⟩).2).2
  have hc_eq1 : c (e ⟨0, hpos⟩).1 = 1 := (zmod2_val_cases _).resolve_left hc_ne
  rw [hc_eq1, map_one, one_mul] at hw0_at
  exact inv_ne_zero (hL (e ⟨0, hpos⟩).1) hw0_at

private lemma hammingNorm_sub_eq_hammingDist {ι G : Type*} [Fintype ι] [AddGroup G]
    [DecidableEq G] (x y : ι → G) :
    hammingNorm (x - y) = hammingDist x y := by
  simp [hammingNorm, hammingDist, sub_ne_zero]

/-- **Section III.3 (Minimum distance lower bound)** of `arXiv:1305.1022`:
any nontrivial rational binary Goppa code `Γ(L, g)` has minimum distance at least
`g.natDegree + 1`. -/
theorem natDegree_add_one_le_hammingMinDist {E : Type*} [Field E] [Algebra (ZMod 2) E] {n : ℕ}
    {L : Fin n → E} {g : E[X]} (hLinj : Function.Injective L) (hL : ∀ i, g.eval (L i) ≠ 0)
    (hnt : rationalGoppaCode L g ≠ ⊥) :
    g.natDegree + 1 ≤ Set.hammingMinDist (rationalGoppaCode L g : Set (Fin n → ZMod 2)) := by
  have hntS : (rationalGoppaCode L g : Set (Fin n → ZMod 2)).Nontrivial := by
    obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnt
    exact ⟨c, hc, 0, Submodule.zero_mem _, hc0⟩
  rw [Set.le_hammingMinDist_iff hntS]
  intro c₁ hc₁ c₂ hc₂ hne
  rw [← hammingNorm_sub_eq_hammingDist]
  exact natDegree_add_one_le_hammingNorm_of_mem_rationalGoppaCode hLinj hL
    (Submodule.sub_mem _ hc₁ hc₂) (sub_ne_zero.mpr hne)

/-- **Section III.3 (Unique decoding up to `⌊r / 2⌋` errors)** of `arXiv:1305.1022`:
if two codewords in `rationalGoppaCode L g` both lie within Hamming distance `g.natDegree / 2`
of a received word `y`, then they are equal. -/
theorem unique_decoding_of_le_half_natDegree {E : Type*} [Field E] [Algebra (ZMod 2) E] {n : ℕ}
    {L : Fin n → E} {g : E[X]} (hLinj : Function.Injective L) (hL : ∀ i, g.eval (L i) ≠ 0)
    {y c₁ c₂ : Fin n → ZMod 2}
    (hc₁ : c₁ ∈ rationalGoppaCode L g) (hc₂ : c₂ ∈ rationalGoppaCode L g)
    (h₁ : hammingDist y c₁ ≤ g.natDegree / 2) (h₂ : hammingDist y c₂ ≤ g.natDegree / 2) :
    c₁ = c₂ := by
  by_contra hne
  have hdiff : c₁ - c₂ ∈ rationalGoppaCode L g := Submodule.sub_mem _ hc₁ hc₂
  have hdiff0 : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
  have hlb := natDegree_add_one_le_hammingNorm_of_mem_rationalGoppaCode hLinj hL hdiff hdiff0
  have hdist : hammingNorm (c₁ - c₂) = hammingDist c₁ c₂ := hammingNorm_sub_eq_hammingDist c₁ c₂
  have htri : hammingDist c₁ c₂ ≤ hammingDist c₁ y + hammingDist y c₂ :=
    hammingDist_triangle c₁ y c₂
  rw [hammingDist_comm c₁ y] at htri
  omega

/-- Over a finite field of characteristic `2`, the formal derivative of every polynomial is a
perfect square `f ^ 2`, as used in Section III.3 of `arXiv:1305.1022`. -/
theorem exists_sq_eq_derivative_of_finite_charTwo {E : Type*} [Field E] [Finite E] [CharP E 2]
    (p : E[X]) :
    ∃ f : E[X], Polynomial.derivative p = f ^ 2 := by
  classical
  have hsq : ∀ a : E, ∃ b : E, b ^ 2 = a := fun a ↦ by
    have hrc : ringChar E = 2 := CharP.ringChar_of_prime_eq_zero Nat.prime_two
      (CharP.cast_eq_zero E 2)
    obtain ⟨b, hb⟩ := FiniteField.isSquare_of_char_two hrc a
    exact ⟨b, by simpa [sq] using hb.symm⟩
  choose sqrtE hsqrtE using hsq
  let f : E[X] := ∑ k ∈ Finset.range (p.natDegree + 1),
    Polynomial.C (sqrtE (p.coeff (2 * k + 1))) * Polynomial.X ^ k
  refine ⟨f, ?_⟩
  have hf2 : f ^ 2 = ∑ k ∈ Finset.range (p.natDegree + 1),
      Polynomial.C (p.coeff (2 * k + 1)) * Polynomial.X ^ (2 * k) := by
    have hfro : (f ^ 2 : E[X]) = ∑ k ∈ Finset.range (p.natDegree + 1),
        (Polynomial.C (sqrtE (p.coeff (2 * k + 1))) * Polynomial.X ^ k) ^ 2 := by
      simpa only [f] using
        (frobenius_def (R := E[X]) (p := 2) f).symm.trans
          (by rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ rfl)
    rw [hfro]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, ← map_pow, hsqrtE, ← pow_mul, mul_comm k 2]
  rw [hf2]
  ext m
  rw [Polynomial.coeff_derivative, Polynomial.finsetSum_coeff]
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hodd : ((k + k : ℕ) + 1 : E) = 1 := by
      have h2 : (2 : E) = 0 := CharP.cast_eq_zero E 2
      push_cast
      calc (k : E) + (k : E) + 1 = 2 * (k : E) + 1 := by ring
        _ = 1 := by rw [h2, zero_mul, zero_add]
    rw [hodd, mul_one]
    by_cases hk : k < p.natDegree + 1
    · rw [Finset.sum_eq_single k]
      · simp [two_mul]
      · intro j _ hjk
        have hne : k + k ≠ 2 * j := by omega
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_range.mpr hk) hmem
    · have hzero_lhs : p.coeff (k + k + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hzero_lhs, Finset.sum_eq_zero]
      intro j hj
      have hjlt : j < p.natDegree + 1 := Finset.mem_range.mp hj
      have hne : k + k ≠ 2 * j := by omega
      simp [hne]
  · have heven : ((2 * k + 1 : ℕ) + 1 : E) = 0 := by
      have h2 : (2 : E) = 0 := CharP.cast_eq_zero E 2
      push_cast
      calc (2 : E) * (k : E) + 1 + 1 = 2 * ((k : E) + 1) := by ring
        _ = 0 := by rw [h2, zero_mul]
    rw [heven, mul_zero, Finset.sum_eq_zero]
    intro j _
    have hne : 2 * k + 1 ≠ 2 * j := by omega
    simp [hne]

/-- **Section III.3 (Square-free doubling / Patterson squaring)** of `arXiv:1305.1022`:
when `g` is square-free (no multiple factors),
`rationalGoppaCode L g = rationalGoppaCode L (g ^ 2)`,
reusing `InformationTheory.goppaCode_sq_eq_self_of_binary_squarefree`. -/
theorem rationalGoppaCode_sq_eq_self_of_squarefree {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod 2) E] {n : ℕ} (L : Fin n → E) {g : E[X]}
    (hsq : Squarefree g) (hL : ∀ i, g.eval (L i) ≠ 0) :
    rationalGoppaCode L g = rationalGoppaCode L (g ^ 2) := by
  have hLsq : ∀ i, (g ^ 2).eval (L i) ≠ 0 := fun i ↦ by
    simpa [Polynomial.eval_pow] using pow_ne_zero 2 (hL i)
  rw [rationalGoppaCode_eq_goppaCode L g hL, rationalGoppaCode_eq_goppaCode L (g ^ 2) hLsq]
  exact InformationTheory.goppaCode_sq_eq_self_of_binary_squarefree (ZMod 2) (ZMod.card 2)
    L hsq hL

/-- Specialization of `rationalGoppaCode_sq_eq_self_of_squarefree` to irreducible `g`. -/
theorem rationalGoppaCode_sq_eq_self_of_irreducible {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod 2) E] {n : ℕ} (L : Fin n → E) {g : E[X]}
    (hirr : Irreducible g) (hL : ∀ i, g.eval (L i) ≠ 0) :
    rationalGoppaCode L g = rationalGoppaCode L (g ^ 2) :=
  rationalGoppaCode_sq_eq_self_of_squarefree L hirr.squarefree hL

/-- **Section III.3 (Doubled minimum weight for square-free binary Goppa codes)** of
`arXiv:1305.1022`: when `g` is square-free, every nonzero codeword of `rationalGoppaCode L g`
has Hamming weight at least `2 * g.natDegree + 1`. -/
theorem two_mul_natDegree_add_one_le_hammingNorm_of_squarefree {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod 2) E] {n : ℕ} {L : Fin n → E} {g : E[X]}
    (hLinj : Function.Injective L) (hsq : Squarefree g) (hL : ∀ i, g.eval (L i) ≠ 0)
    {c : Fin n → ZMod 2} (hc : c ∈ rationalGoppaCode L g) (hc0 : c ≠ 0) :
    2 * g.natDegree + 1 ≤ hammingNorm c := by
  have hc2 : c ∈ rationalGoppaCode L (g ^ 2) := by
    rwa [← rationalGoppaCode_sq_eq_self_of_squarefree L hsq hL]
  have hLsq : ∀ i, (g ^ 2).eval (L i) ≠ 0 := fun i ↦ by
    simpa [Polynomial.eval_pow] using pow_ne_zero 2 (hL i)
  have hdeg : (g ^ 2).natDegree = 2 * g.natDegree := by
    rw [sq, Polynomial.natDegree_mul hsq.ne_zero hsq.ne_zero, two_mul]
  simpa [hdeg] using
    natDegree_add_one_le_hammingNorm_of_mem_rationalGoppaCode hLinj hLsq hc2 hc0

/-- **Section III.3 (Doubled minimum distance for square-free binary Goppa codes)** of
`arXiv:1305.1022`: any nontrivial square-free binary Goppa code has minimum distance at least
`2 * g.natDegree + 1`. -/
theorem two_mul_natDegree_add_one_le_hammingMinDist_of_squarefree {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod 2) E] {n : ℕ} {L : Fin n → E} {g : E[X]}
    (hLinj : Function.Injective L) (hsq : Squarefree g) (hL : ∀ i, g.eval (L i) ≠ 0)
    (hnt : rationalGoppaCode L g ≠ ⊥) :
    2 * g.natDegree + 1 ≤ Set.hammingMinDist (rationalGoppaCode L g : Set (Fin n → ZMod 2)) := by
  have hntS : (rationalGoppaCode L g : Set (Fin n → ZMod 2)).Nontrivial := by
    obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnt
    exact ⟨c, hc, 0, Submodule.zero_mem _, hc0⟩
  rw [Set.le_hammingMinDist_iff hntS]
  intro c₁ hc₁ c₂ hc₂ hne
  rw [← hammingNorm_sub_eq_hammingDist]
  exact two_mul_natDegree_add_one_le_hammingNorm_of_squarefree hLinj hsq hL
    (Submodule.sub_mem _ hc₁ hc₂) (sub_ne_zero.mpr hne)

/-- **Section III.3 (Unique decoding up to `r` errors for square-free binary Goppa codes)** of
`arXiv:1305.1022`. -/
theorem unique_decoding_of_le_natDegree_of_squarefree {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod 2) E] {n : ℕ} {L : Fin n → E} {g : E[X]}
    (hLinj : Function.Injective L) (hsq : Squarefree g) (hL : ∀ i, g.eval (L i) ≠ 0)
    {y c₁ c₂ : Fin n → ZMod 2}
    (hc₁ : c₁ ∈ rationalGoppaCode L g) (hc₂ : c₂ ∈ rationalGoppaCode L g)
    (h₁ : hammingDist y c₁ ≤ g.natDegree) (h₂ : hammingDist y c₂ ≤ g.natDegree) :
    c₁ = c₂ := by
  by_contra hne
  have hdiff : c₁ - c₂ ∈ rationalGoppaCode L g := Submodule.sub_mem _ hc₁ hc₂
  have hdiff0 : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
  have hlb := two_mul_natDegree_add_one_le_hammingNorm_of_squarefree hLinj hsq hL hdiff hdiff0
  have hdist : hammingNorm (c₁ - c₂) = hammingDist c₁ c₂ := hammingNorm_sub_eq_hammingDist c₁ c₂
  have htri : hammingDist c₁ c₂ ≤ hammingDist c₁ y + hammingDist y c₂ :=
    hammingDist_triangle c₁ y c₂
  rw [hammingDist_comm c₁ y] at htri
  omega

end CorrectionCapacity

/-! ### Section III.4: Syndromes and extended syndrome periodicity -/

section Syndromes

/-- The syndrome vector `H yᵀ` of a received word `y : Fin n → ZMod 2` in Section III.4 of
`arXiv:1305.1022`. -/
def goppaSyndrome {E : Type*} [Field E] [Algebra (ZMod 2) E] {n : ℕ}
    (L : Fin n → E) (g : E[X]) (y : Fin n → ZMod 2) : Fin g.natDegree → E :=
  goppaControlMatrix L g *ᵥ (fun i ↦ algebraMap (ZMod 2) E (y i))

/-- **Section III.4 (Syndrome linearity)** of `arXiv:1305.1022`:
for a received word `c + e` with `c ∈ rationalGoppaCode L g`, the syndrome equals the syndrome
of the error vector `e`. -/
theorem goppaSyndrome_add_codeword {E : Type*} [Field E] [Algebra (ZMod 2) E] {n : ℕ}
    {L : Fin n → E} {g : E[X]} {c e : Fin n → ZMod 2} (hc : c ∈ rationalGoppaCode L g) :
    goppaSyndrome L g (c + e) = goppaSyndrome L g e := by
  have hHc : goppaControlMatrix L g *ᵥ (fun i ↦ algebraMap (ZMod 2) E (c i)) = 0 :=
    mem_rationalGoppaCode_iff_controlMatrix_mulVec.mp hc
  have hlin : (fun i ↦ algebraMap (ZMod 2) E ((c + e) i)) =
      (fun i ↦ algebraMap (ZMod 2) E (c i)) + (fun i ↦ algebraMap (ZMod 2) E (e i)) := by
    ext i
    simp
  rw [goppaSyndrome, hlin, Matrix.mulVec_add, hHc, zero_add]
  rfl

/-- The extended syndrome sequence `Sⱼ = ∑ i, (eᵢ / g(L i)) * (L i)^j` for `j : ℕ` from
Section III.4 of `arXiv:1305.1022`. -/
def extendedSyndrome {E : Type*} [Field E] [Algebra (ZMod 2) E] {n : ℕ}
    (L : Fin n → E) (g : E[X]) (e : Fin n → ZMod 2) (j : ℕ) : E :=
  ∑ i : Fin n, algebraMap (ZMod 2) E (e i) * (g.eval (L i))⁻¹ * L i ^ j

/-- Explicit sum representation of `extendedSyndrome L g e j`. -/
theorem extendedSyndrome_eq_sum {E : Type*} [Field E] [Algebra (ZMod 2) E] {n : ℕ}
    (L : Fin n → E) (g : E[X]) (e : Fin n → ZMod 2) (j : ℕ) :
    extendedSyndrome L g e j =
      ∑ i : Fin n, algebraMap (ZMod 2) E (e i) * (g.eval (L i))⁻¹ * L i ^ j := by rfl

/-- The first `g.natDegree` extended syndromes coincide with `goppaSyndrome L g e`. -/
theorem goppaSyndrome_eq_extendedSyndrome {E : Type*} [Field E] [Algebra (ZMod 2) E] {n : ℕ}
    (L : Fin n → E) (g : E[X]) (e : Fin n → ZMod 2) (j : Fin g.natDegree) :
    goppaSyndrome L g e j = extendedSyndrome L g e j.1 := by
  simp only [goppaSyndrome, extendedSyndrome, Matrix.mulVec, dotProduct, goppaControlMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Section III.4 (Periodicity for positive indices)**:
over `E` of cardinality `2 ^ m`, `S_{j + (2 ^ m - 1)} = S_j` holds unconditionally for
all `j ≥ 1` (even when `0` belongs to `L`). -/
theorem extendedSyndrome_add_period_of_pos {E : Type*} [Field E] [Fintype E] [Algebra (ZMod 2) E]
    {m n : ℕ} (hcard : Fintype.card E = 2 ^ m)
    (L : Fin n → E) (g : E[X]) (e : Fin n → ZMod 2) {j : ℕ} (hj : 1 ≤ j) :
    extendedSyndrome L g e (j + (2 ^ m - 1)) = extendedSyndrome L g e j := by
  unfold extendedSyndrome
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  have hexp : j + (2 ^ m - 1) = (j - 1) + 2 ^ m := by
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega
  rw [hexp, pow_add, ← hcard, FiniteField.pow_card, ← pow_succ, Nat.sub_add_cancel hj]

/-- **Section III.4 (Full periodicity on nonzero support)**:
when `L i ≠ 0` for all `i`, `S_{j + (2 ^ m - 1)} = S_j` holds for all `j : ℕ`
(including `j = 0`). -/
theorem extendedSyndrome_add_period_of_ne_zero {E : Type*} [Field E] [Fintype E]
    [Algebra (ZMod 2) E] {m n : ℕ} (hcard : Fintype.card E = 2 ^ m)
    {L : Fin n → E} (hL0 : ∀ i, L i ≠ 0) (g : E[X]) (e : Fin n → ZMod 2) (j : ℕ) :
    extendedSyndrome L g e (j + (2 ^ m - 1)) = extendedSyndrome L g e j := by
  unfold extendedSyndrome
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_add, ← hcard, FiniteField.pow_card_sub_one_eq_one (L i) (hL0 i), mul_one]

/-- **Formalization note counterexample (Section III.4, index `j = 0` with `0 ∈ L`)**:
over `GF(8)` with irreducible Goppa polynomial `X ^ 2 + X + 1` of degree `r = 2`, if `0` belongs
to the support `L` of length `n = 8` (`1 ≤ r ≤ n - 1`), then `S_{0 + (2 ^ 3 - 1)} = S_0` fails for
a weight-`1` error at the `0` coordinate because `0 ^ 0 = 1 ≠ 0 = 0 ^ 7`. -/
theorem extendedSyndrome_zero_period_counterexample :
    ∃ (L : Fin 8 → GaloisField 2 3) (e : Fin 8 → ZMod 2),
      Function.Injective L ∧
      (∀ i, (Polynomial.X ^ 2 + Polynomial.X + 1 : (GaloisField 2 3)[X]).eval (L i) ≠ 0) ∧
      hammingNorm e = 1 ∧
      extendedSyndrome L (Polynomial.X ^ 2 + Polynomial.X + 1) e (0 + (2 ^ 3 - 1)) ≠
        extendedSyndrome L (Polynomial.X ^ 2 + Polynomial.X + 1) e 0 := by
  classical
  let E := GaloisField 2 3
  let _ : Fintype E := Fintype.ofFinite E
  have hcard : Fintype.card E = 8 :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 3 (by norm_num))
  let eqv : E ≃ Fin 8 := Fintype.equivFinOfCardEq hcard
  let L : Fin 8 → E := eqv.symm
  let g : E[X] := Polynomial.X ^ 2 + Polynomial.X + 1
  let i0 : Fin 8 := eqv 0
  let e : Fin 8 → ZMod 2 := Pi.single i0 1
  refine ⟨L, e, eqv.symm.injective, fun i ↦ InformationTheory.gf8_goppaPoly_ne_zero (L i), ?_, ?_⟩
  · have hfilter : Finset.univ.filter (fun i : Fin 8 ↦ e i ≠ 0) = {i0} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, e]
      by_cases hi : i = i0
      · subst hi
        simp
      · simp [hi]
    simp [hammingNorm, hfilter]
  · have hLi0 : L i0 = 0 := eqv.symm_apply_apply 0
    have hval : ∀ j : ℕ, extendedSyndrome L g e j = (g.eval 0)⁻¹ * (0 : E) ^ j := by
      intro j
      unfold extendedSyndrome
      rw [Finset.sum_eq_single i0]
      · simp [e, hLi0]
      · intro i _ hi
        simp [e, Pi.single_eq_of_ne hi]
      · intro hmem
        exact absurd (Finset.mem_univ i0) hmem
    rw [hval (0 + (2 ^ 3 - 1)), hval 0]
    simp only [zero_add, pow_zero, mul_one]
    have hpow0 : (0 : E) ^ (2 ^ 3 - 1) = 0 := zero_pow (by decide)
    rw [hpow0, mul_zero]
    exact (inv_ne_zero (InformationTheory.gf8_goppaPoly_ne_zero (0 : E))).symm

end Syndromes

end Papers.arxiv_1305_1022
