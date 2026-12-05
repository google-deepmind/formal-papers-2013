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

public import Papers.arxiv_1305_1022.CirculantNewton
public import Papers.arxiv_1305_1022.GoppaCode

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Solving Binary Vandermonde Systems via Circulant Matrices and Galois-Fourier Transforms

This module formalizes Section VII of Ahmed Drissi and Ahmed Asimi,
*A New Approach to Decoding of Rational Irreducible Goppa code* (`arXiv:1305.1022`):

* **Support characterization** (`binaryVector_eq_one_iff_eval_codewordLocatorPoly_eq_zero`):
  for distinct support points `L : Fin n → E` and a binary vector `v : Fin n → ZMod 2`,
  `v i = 1 ↔ (codewordLocatorPoly L v).eval (L i) = 0`.
* **Section VII, Lemma 1 (Rank of `C_S`)**:
  - `syndromeCirculantMatrix_eq_vandermonde_mul_diag_mul`: factorization
    `C_S = F * diag(v) * F'` on nonzero support `L : Fin n → Eˣ`.
  - `rank_syndromeCirculantMatrix_eq_hammingNorm`: `rg(C_S) = hammingNorm v`.
  - `rank_syndromeCirculantMatrix_zero_support_counterexample`: concrete counterexample when
    `0` lies in the support `L`.
* **Section VII, Lemma 2 (Uniqueness of solution)**:
  - `syndromeHankelMatrix`, `isUnit_syndromeHankelMatrix`: invertibility of the `k × k` Hankel
    submatrix `(S_{r + k - 1 - c})`.
  - `unique_paddedLocatorVec_solution`: uniqueness of `(0, ..., 0, 1, σ₁, ..., σₖ)ᵀ` solving
    `C_S w = 0` for `k < 2 ^ m - 1`.
* **Section VII, Proposition 1** (`syndromeCirculantMatrix_mulVec_eq_zero_iff`,
  `proposition1_drop_zero_index_counterexample`):
  `C_S * paddedLocatorVec u = 0 ↔ ∀ i ∈ Fin (2 ^ m - 1), Q(αⁱ) * σᵤ(αⁱ) = 0`, plus a
  counterexample showing the index `i = 0` (present in the proof of Proposition 1, omitted in the
  statement typo `i = 1, ..., 2 ^ m - 2`) cannot be dropped.
* **Section VII, Proposition 2** (`eval_syndromePoly_ne_zero_iff_eval_codewordLocatorPoly_eq_zero`,
  `filter_eval_codewordLocatorPoly_eq_filter_eval_syndromePoly`,
  `card_filter_eval_syndromePoly_eq_hammingNorm`,
  `binaryVector_eq_one_iff_eval_syndromePoly_ne_zero`):
  `{i | σ(αⁱ) = 0} = {i | Q(αⁱ) ≠ 0}` of cardinality `k = hammingNorm v`, and exact recovery
  `v j = 1 ↔ Q(L j) ≠ 0`, proved via the general Galois-Fourier evaluation identity
  `eval_syndromePoly_of_sum_pow`.
-/

public section

noncomputable section

open Polynomial
open scoped BigOperators Matrix

namespace Papers.arxiv_1305_1022

section BinaryVandermonde

/-- The binary power-sum syndrome `Sᵢ = ∑ j, vⱼ (L j)ⁱ` from Section VII of `arXiv:1305.1022`. -/
def binarySyndrome {E : Type*} [Field E] [Algebra (ZMod 2) E] {n : ℕ}
    (L : Fin n → E) (v : Fin n → ZMod 2) (i : ℕ) : E :=
  ∑ j : Fin n, algebraMap (ZMod 2) E (v j) * L j ^ i

/-- The syndrome polynomial `Q(X) = S_{2^m - 2} + S_{2^m - 3} X + ... + S₀ X^{2^m - 2}`
from Section VII of `arXiv:1305.1022`, equal to `Matrix.circulantPoly` of the first row of
`syndromeCirculantMatrix S`. -/
def syndromePoly {E : Type*} [CommRing E] {m : ℕ} (S : Fin (2 ^ m - 1) → E) : E[X] :=
  Matrix.circulantPoly fun t : Fin (2 ^ m - 1) ↦ S ⟨(2 ^ m - 1) - 1 - t.1, by omega⟩

/-- Presentation of `syndromePoly S` as a `Matrix.circulantPoly`. -/
theorem syndromePoly_eq_circulantPoly {E : Type*} [CommRing E] {m : ℕ}
    (S : Fin (2 ^ m - 1) → E) :
    syndromePoly S =
      Matrix.circulantPoly fun t : Fin (2 ^ m - 1) ↦ S ⟨(2 ^ m - 1) - 1 - t.1, by omega⟩ := by rfl

/-- Evaluation formula for `syndromePoly S`. -/
theorem eval_syndromePoly {E : Type*} [CommRing E] {m : ℕ} (S : Fin (2 ^ m - 1) → E) (z : E) :
    (syndromePoly S).eval z =
      ∑ t : Fin (2 ^ m - 1), S ⟨(2 ^ m - 1) - 1 - t.1, by omega⟩ * z ^ (t : ℕ) := by
  rw [syndromePoly_eq_circulantPoly, Matrix.eval_circulantPoly]

/-- The locator polynomial `σᵤ(X) = ∑_{j=0}^{k} uⱼ X^{k - j}` associated to a coefficient vector
`u : Fin (k + 1) → E`. -/
def locatorPolyOfCoeffs {E : Type*} [CommRing E] {k : ℕ} (u : Fin (k + 1) → E) : E[X] :=
  ∑ j : Fin (k + 1), Polynomial.C (u j) * Polynomial.X ^ (k - j.1)

/-- The `(2 ^ m - 1) × n` left Vandermonde matrix `F_{r, j} = (L j)^r` from Section VII of
`arXiv:1305.1022`. -/
def leftVandermonde {E : Type*} [Field E] (m : ℕ) {n : ℕ} (L : Fin n → E) :
    Matrix (Fin (2 ^ m - 1)) (Fin n) E :=
  Matrix.of fun r j ↦ L j ^ (r : ℕ)

/-- The `n × (2 ^ m - 1)` right Vandermonde matrix `F'_{j, c} = (L j)^{2^m - 2 - c}` from
Section VII of `arXiv:1305.1022`. -/
def rightVandermonde {E : Type*} [Field E] (m : ℕ) {n : ℕ} (L : Fin n → E) :
    Matrix (Fin n) (Fin (2 ^ m - 1)) E :=
  Matrix.of fun j c ↦ L j ^ ((2 ^ m - 1) - 1 - (c : ℕ))

/-- The `k × k` Hankel/Toeplitz syndrome submatrix `(S_{r + k - 1 - c})_{0 ≤ r, c < k}` from
Lemma 2 of Section VII of `arXiv:1305.1022`. -/
def syndromeHankelMatrix {E : Type*} [Field E] [Algebra (ZMod 2) E] {n : ℕ}
    (L : Fin n → E) (v : Fin n → ZMod 2) (k : ℕ) : Matrix (Fin k) (Fin k) E :=
  Matrix.of fun r c ↦ binarySyndrome L v (r.1 + k - 1 - c.1)

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_eq_one_iff_ne_zero (x : ZMod 2) : x = 1 ↔ x ≠ 0 := by
  rcases zmod2_cases x with rfl | rfl
  · constructor
    · intro h; exact absurd h zero_ne_one
    · intro h; exact absurd rfl h
  · constructor
    · intro _; exact one_ne_zero
    · intro _; rfl

private lemma filter_eq_one_card_eq_hammingNorm {n : ℕ} (v : Fin n → ZMod 2) :
    (Finset.univ.filter (fun j : Fin n ↦ v j = 1)).card = hammingNorm v := by
  simp only [hammingNorm]
  congr 1
  ext j
  simp [zmod2_eq_one_iff_ne_zero]

private lemma binarySyndrome_eq_newtonPowerSum {E : Type*} [Field E] [Algebra (ZMod 2) E] {n : ℕ}
    (L : Fin n → E) (v : Fin n → ZMod 2) :
    let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ v j = 1)
    let e : Fin (hammingNorm v) ≃ S :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, filter_eq_one_card_eq_hammingNorm])).symm
    (∀ i : ℕ, binarySyndrome L v i = newtonPowerSum (fun l ↦ L (e l).1) i) ∧
      codewordLocatorPoly L v = rootLocatorPoly (fun l ↦ L (e l).1) := by
  intro S e
  constructor
  · intro i
    rw [binarySyndrome, newtonPowerSum_eq_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ v j = 1)]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬v j = 1),
        algebraMap (ZMod 2) E (v j) * L j ^ i = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne : v j ≠ 1 := (Finset.mem_filter.mp hj).2
      have hv0 : v j = 0 := (zmod2_cases (v j)).resolve_right hne
      simp [hv0]
    rw [h0, add_zero]
    have h1 : ∑ j ∈ S, algebraMap (ZMod 2) E (v j) * L j ^ i = ∑ j ∈ S, L j ^ i := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hv1 : v j = 1 := (Finset.mem_filter.mp hj).2
      rw [hv1, map_one, one_mul]
    rw [h1, ← Finset.sum_coe_sort S]
    exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
  · rw [codewordLocatorPoly_eq_prod_filter, rootLocatorPoly_eq_prod, ← Finset.prod_coe_sort S]
    exact (Fintype.prod_equiv e _ _ fun _ ↦ rfl).symm

/-- **Section VII (Support characterization)** of `arXiv:1305.1022`:
for distinct `L : Fin n → E` and binary `v : Fin n → ZMod 2`,
`v i = 1 ↔ (codewordLocatorPoly L v).eval (L i) = 0`. -/
theorem binaryVector_eq_one_iff_eval_codewordLocatorPoly_eq_zero {E : Type*} [Field E]
    {n : ℕ} {L : Fin n → E} (hLinj : Function.Injective L)
    (v : Fin n → ZMod 2) (i : Fin n) :
    v i = 1 ↔ (codewordLocatorPoly L v).eval (L i) = 0 := by
  rw [codewordLocatorPoly_eq_prod_filter, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  constructor
  · intro hvi
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩, by simp⟩
  · rintro ⟨j, hj, hzero⟩
    have hLij : L i = L j := sub_eq_zero.mp (by simpa using hzero)
    rw [hLinj hLij]
    exact (Finset.mem_filter.mp hj).2

/-- **Section VII, Lemma 1 (Vandermonde factorization of `C_S`)** of `arXiv:1305.1022`:
on nonzero support `L : Fin n → Eˣ`, `C_S = F * diag(v) * F'`. -/
theorem syndromeCirculantMatrix_eq_vandermonde_mul_diag_mul {E : Type*} [Field E] [Fintype E]
    [Algebra (ZMod 2) E] {m n : ℕ} (hcard : Fintype.card E = 2 ^ m)
    {L : Fin n → E} (hL0 : ∀ j, L j ≠ 0) (v : Fin n → ZMod 2) :
    syndromeCirculantMatrix (fun i : Fin (2 ^ m - 1) ↦ binarySyndrome L v i.1) =
      leftVandermonde m L *
        Matrix.diagonal (fun j : Fin n ↦ algebraMap (ZMod 2) E (v j)) *
        rightVandermonde m L := by
  let N := 2 ^ m - 1
  have hmod : ∀ (j : Fin n) (t : ℕ), L j ^ (t % N) = L j ^ t := by
    intro j t
    conv_rhs => rw [← Nat.div_add_mod t N]
    have hLN : L j ^ N = 1 := by
      change L j ^ (2 ^ m - 1) = 1
      rw [← hcard]
      exact FiniteField.pow_card_sub_one_eq_one (L j) (hL0 j)
    rw [pow_add, pow_mul, hLN, one_pow, one_mul]
  ext r c
  rw [syndromeCirculantMatrix_apply, binarySyndrome, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, leftVandermonde, rightVandermonde, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hN : 0 < N := Nat.zero_lt_of_lt r.2
  have hexp : (N - 1 - (c - r).1) % N = (r.1 + (N - 1 - c.1)) % N := by
    have hsub : (c - r).1 = if r.1 ≤ c.1 then c.1 - r.1 else c.1 + N - r.1 := by
      rw [Fin.val_sub]
      by_cases hrc : r.1 ≤ c.1
      · simp only [hrc, ↓reduceIte]
        have h1 : N - r.1 + c.1 = (c.1 - r.1) + N := by omega
        change (N - r.1 + c.1) % N = c.1 - r.1
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · simp only [hrc, ↓reduceIte]
        have h1 : N - r.1 + c.1 = c.1 + N - r.1 := by omega
        change (N - r.1 + c.1) % N = c.1 + N - r.1
        rw [h1, Nat.mod_eq_of_lt (by omega)]
    rw [hsub]
    by_cases hrc : r.1 ≤ c.1
    · simp only [hrc, ↓reduceIte]
      have heq : N - 1 - (c.1 - r.1) = r.1 + (N - 1 - c.1) := by omega
      rw [heq]
    · simp only [hrc, ↓reduceIte]
      have h1 : r.1 + (N - 1 - c.1) = (N - 1 - (c.1 + N - r.1)) + N := by omega
      rw [h1, Nat.add_mod_right]
  have hpow : L j ^ (N - 1 - (c - r).1) = L j ^ r.1 * L j ^ (N - 1 - c.1) := by
    rw [← pow_add, ← hmod j (r.1 + (N - 1 - c.1)), ← hexp, hmod]
  change algebraMap (ZMod 2) E (v j) * L j ^ (N - 1 - (c - r).1) =
    L j ^ r.1 * algebraMap (ZMod 2) E (v j) * L j ^ (N - 1 - c.1)
  rw [hpow]
  ring

/-- **Galois-Fourier / Mattson–Solomon evaluation identity**:
over `E` of cardinality `2 ^ m` (`1 ≤ m`), for any `w : Fin n → E` on nonzero support
`L : Fin n → Eˣ`, the syndrome polynomial `Q(X) = ∑_{t=0}^{2^m - 2} S_{2^m - 2 - t} X^t`
with `Sᵢ = ∑ j, wⱼ (L j)ⁱ` evaluates at any `z ≠ 0` to `∑_{j : L j = z} wⱼ (L j)⁻¹`. -/
theorem eval_syndromePoly_of_sum_pow {E : Type*} [Field E] [DecidableEq E] [Fintype E] [CharP E 2]
    {m n : ℕ} (hcard : Fintype.card E = 2 ^ m) (hm : 1 ≤ m)
    {L : Fin n → E} (hL0 : ∀ j, L j ≠ 0) (w : Fin n → E) {z : E} (hz : z ≠ 0) :
    (syndromePoly (fun i : Fin (2 ^ m - 1) ↦ ∑ j : Fin n, w j * L j ^ i.1)).eval z =
      ∑ j : Fin n, if L j = z then w j * (L j)⁻¹ else 0 := by
  let N := 2 ^ m - 1
  have hN : 0 < N := by
    have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  rw [eval_syndromePoly]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hLN : L j ^ N = 1 := by
    change L j ^ (2 ^ m - 1) = 1
    rw [← hcard]
    exact FiniteField.pow_card_sub_one_eq_one (L j) (hL0 j)
  have hzN : z ^ N = 1 := by
    change z ^ (2 ^ m - 1) = 1
    rw [← hcard]
    exact FiniteField.pow_card_sub_one_eq_one z hz
  have hterm : ∀ t : Fin (2 ^ m - 1),
      w j * L j ^ ((2 ^ m - 1) - 1 - t.1) * z ^ (t : ℕ) =
        (w j * (L j)⁻¹) * (z * (L j)⁻¹) ^ (t : ℕ) := by
    intro t
    have hLpow : L j ^ ((2 ^ m - 1) - 1 - t.1) = (L j)⁻¹ * ((L j)⁻¹) ^ (t : ℕ) := by
      have hmul : L j ^ ((2 ^ m - 1) - 1 - t.1) * L j ^ (t.1 + 1) = 1 := by
        rw [← pow_add]
        have hexp : (2 ^ m - 1) - 1 - t.1 + (t.1 + 1) = 2 ^ m - 1 := by omega
        rw [hexp]
        exact hLN
      have hne : L j ^ (t.1 + 1) ≠ 0 := pow_ne_zero _ (hL0 j)
      calc L j ^ ((2 ^ m - 1) - 1 - t.1)
          = (L j ^ ((2 ^ m - 1) - 1 - t.1) * L j ^ (t.1 + 1)) * (L j ^ (t.1 + 1))⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
        _ = (L j ^ (t.1 + 1))⁻¹ := by rw [hmul, one_mul]
        _ = (L j)⁻¹ * ((L j)⁻¹) ^ (t : ℕ) := by rw [pow_succ', mul_inv, inv_pow]
    rw [hLpow, mul_pow]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  by_cases hLjz : L j = z
  · simp only [hLjz, ↓reduceIte, mul_inv_cancel₀ hz, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hodd : Odd N := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
      refine ⟨2 ^ k - 1, ?_⟩
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have : 2 ^ m = 2 * 2 ^ k := by rw [hk, add_comm, pow_succ']
      omega
    obtain ⟨q, hq⟩ := hodd
    have hN1 : (N : E) = 1 := by
      have h2 : (2 : E) = 0 := CharP.cast_eq_zero E 2
      rw [hq]
      push_cast
      rw [h2, zero_mul, zero_add]
    change w j * z⁻¹ * (N : E) = w j * z⁻¹
    rw [hN1, mul_one]
  · simp only [hLjz, ↓reduceIte]
    have hr1 : z * (L j)⁻¹ ≠ 1 := by
      intro h1
      apply hLjz
      calc L j = 1 * L j := (one_mul _).symm
        _ = (z * (L j)⁻¹) * L j := by rw [h1]
        _ = z := by rw [mul_assoc, inv_mul_cancel₀ (hL0 j), mul_one]
    have hrN : (z * (L j)⁻¹) ^ N = 1 := by
      rw [mul_pow, inv_pow, hzN, hLN, inv_one, mul_one]
    have hgeom : ∑ t : Fin (2 ^ m - 1), (z * (L j)⁻¹) ^ (t : ℕ) = 0 := by
      rw [Fin.sum_univ_eq_sum_range]
      have hmul : (∑ t ∈ Finset.range N, (z * (L j)⁻¹) ^ t) * (z * (L j)⁻¹ - 1) = 0 := by
        rw [geom_sum_mul, hrN, sub_self]
      exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hr1)
    rw [hgeom, mul_zero]

/-- Specialization of `eval_syndromePoly_of_sum_pow` at a support point `L j` when `L` is
injective: `Q(L j) = w j * (L j)⁻¹`. -/
theorem eval_syndromePoly_at_support {E : Type*} [Field E] [Fintype E] [CharP E 2] {m n : ℕ}
    (hcard : Fintype.card E = 2 ^ m) (hm : 1 ≤ m)
    {L : Fin n → E} (hLinj : Function.Injective L) (hL0 : ∀ j, L j ≠ 0)
    (w : Fin n → E) (j : Fin n) :
    (syndromePoly (fun i : Fin (2 ^ m - 1) ↦ ∑ l : Fin n, w l * L l ^ i.1)).eval (L j) =
      w j * (L j)⁻¹ := by
  classical
  rw [eval_syndromePoly_of_sum_pow hcard hm hL0 w (hL0 j)]
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hlj
    have hne : L l ≠ L j := fun h ↦ hlj (hLinj h)
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ j) hmem

/-- **Section VII, Lemma 1 (Rank of `C_S`)** of `arXiv:1305.1022`:
for distinct nonzero `L : Fin n → Eˣ` and binary `v : Fin n → ZMod 2`,
the rank of `syndromeCirculantMatrix (binarySyndrome L v)` equals `k = hammingNorm v`. -/
theorem rank_syndromeCirculantMatrix_eq_hammingNorm {E : Type*} [Field E] [Fintype E] [CharP E 2]
    [Algebra (ZMod 2) E] {m n : ℕ} (hcard : Fintype.card E = 2 ^ m) (hm : 1 ≤ m)
    {L : Fin n → E} (hLinj : Function.Injective L) (hL0 : ∀ j, L j ≠ 0)
    (v : Fin n → ZMod 2) :
    (syndromeCirculantMatrix (fun i : Fin (2 ^ m - 1) ↦ binarySyndrome L v i.1)).rank =
      hammingNorm v := by
  classical
  have hN : 0 < 2 ^ m - 1 := by
    have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  obtain ⟨gU, hgU⟩ := IsCyclic.exists_generator (α := Eˣ)
  let α : E := (gU : E)
  have hcardU : Fintype.card Eˣ = 2 ^ m - 1 := by
    rw [Fintype.card_units, hcard]
  have hord : orderOf gU = 2 ^ m - 1 := by
    rw [← hcardU, ← Nat.card_eq_fintype_card, orderOf_eq_card_of_forall_mem_zpowers hgU]
  have hα : IsPrimitiveRoot α (2 ^ m - 1) := by
    have hαU : IsPrimitiveRoot gU (2 ^ m - 1) := by
      rw [← hord]
      exact IsPrimitiveRoot.orderOf gU
    exact IsPrimitiveRoot.coe_units_iff.mpr hαU
  have hα0 : α ≠ 0 := hα.ne_zero hN.ne'
  rw [syndromeCirculantMatrix_eq_rowCirculant, rank_rowCirculant_eq_card_eval_ne_zero hm hα]
  change (Finset.univ.filter (fun i : Fin (2 ^ m - 1) ↦
    (syndromePoly (fun t : Fin (2 ^ m - 1) ↦ binarySyndrome L v t.1)).eval
      (α ^ (i : ℕ)) ≠ 0)).card = hammingNorm v
  rw [← filter_eq_one_card_eq_hammingNorm v]
  have hsurj : ∀ x : E, x ≠ 0 → ∃ i : Fin (2 ^ m - 1), α ^ (i : ℕ) = x := by
    intro x hx
    have hmem : Units.mk0 x hx ∈ Subgroup.zpowers gU := hgU _
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hmod : ∃ r : ℕ, r < 2 ^ m - 1 ∧ gU ^ r = Units.mk0 x hx := by
      have hpos : (0 : ℤ) < (2 ^ m - 1 : ℕ) := Nat.cast_pos.mpr hN
      refine ⟨(z % (2 ^ m - 1 : ℕ)).toNat, ?_, ?_⟩
      · have hlt := Int.emod_lt_of_pos z hpos
        have hnn := Int.emod_nonneg z hpos.ne'
        omega
      · have hnn := Int.emod_nonneg z hpos.ne'
        have hdiv : z = (2 ^ m - 1 : ℕ) * (z / (2 ^ m - 1 : ℕ)) + z % (2 ^ m - 1 : ℕ) :=
          (Int.mul_ediv_add_emod z (2 ^ m - 1 : ℕ)).symm
        have hz' : gU ^ z = gU ^ (z % (2 ^ m - 1 : ℕ)) := by
          conv_lhs => rw [hdiv]
          rw [zpow_add, zpow_mul, zpow_natCast, ← hord, pow_orderOf_eq_one, one_zpow, one_mul]
        rw [← hz, hz', ← zpow_natCast, Int.toNat_of_nonneg hnn]
    obtain ⟨r, hr, hgr⟩ := hmod
    refine ⟨⟨r, hr⟩, ?_⟩
    have := congrArg Units.val hgr
    simpa [α] using this
  have heval : ∀ i : Fin (2 ^ m - 1),
      (syndromePoly (fun t : Fin (2 ^ m - 1) ↦ binarySyndrome L v t.1)).eval (α ^ (i : ℕ)) ≠ 0 ↔
        ∃ j : Fin n, v j = 1 ∧ L j = α ^ (i : ℕ) := by
    intro i
    have hpow0 : α ^ (i : ℕ) ≠ 0 := pow_ne_zero _ hα0
    have hfe := eval_syndromePoly_of_sum_pow hcard hm hL0
      (fun j ↦ algebraMap (ZMod 2) E (v j)) hpow0
    change (syndromePoly (fun t : Fin (2 ^ m - 1) ↦
        ∑ j : Fin n, algebraMap (ZMod 2) E (v j) * L j ^ t.1)).eval (α ^ (i : ℕ)) ≠ 0 ↔ _
    rw [hfe]
    constructor
    · intro hne
      by_contra hall
      push Not at hall
      apply hne
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hLj : L j = α ^ (i : ℕ)
      · have hvne : v j ≠ 1 := fun hv1 ↦ hall j hv1 hLj
        have hv0 : v j = 0 := (zmod2_cases (v j)).resolve_right hvne
        simp [hLj, hv0]
      · simp [hLj]
    · rintro ⟨j, hv1, hLj⟩
      rw [Finset.sum_eq_single j]
      · simp only [hLj, ↓reduceIte, hv1, map_one, one_mul]
        exact inv_ne_zero hpow0
      · intro l _ hlj
        have hne : L l ≠ α ^ (i : ℕ) := fun h ↦ hlj (hLinj (h.trans hLj.symm))
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ j) hmem
  symm
  refine Finset.card_bij (fun j _ ↦ Classical.choose (hsurj (L j) (hL0 j)))
    (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ ?_) (fun i hi ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [heval]
    exact ⟨j, (Finset.mem_filter.mp hj).2, (Classical.choose_spec (hsurj (L j) (hL0 j))).symm⟩
  · have h1 := Classical.choose_spec (hsurj (L j₁) (hL0 j₁))
    have h2 := Classical.choose_spec (hsurj (L j₂) (hL0 j₂))
    exact hLinj
      (h1.symm.trans ((congrArg (fun idx : Fin (2 ^ m - 1) ↦ α ^ (idx : ℕ)) h).trans h2))
  · have hi' := (heval i).mp (Finset.mem_filter.mp hi).2
    obtain ⟨j, hv1, hLj⟩ := hi'
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hv1⟩, ?_⟩
    have hj_spec := Classical.choose_spec (hsurj (L j) (hL0 j))
    exact Fin.ext (hα.pow_inj (Classical.choose (hsurj (L j) (hL0 j))).2 i.2 (hj_spec.trans hLj))

/-- **Formalization note counterexample (Section VII, Lemma 1 with `0 ∈ L`)**:
over `GF(4)` (`m = 2`, `2 ^ m - 1 = 3`) with `L = (0)` and `v = (1)` (`hammingNorm v = 1`),
`C_S` is a permutation matrix of rank `3 ≠ 1`. -/
theorem rank_syndromeCirculantMatrix_zero_support_counterexample :
    ∃ (L : Fin 1 → GaloisField 2 2) (v : Fin 1 → ZMod 2),
      hammingNorm v = 1 ∧
      (syndromeCirculantMatrix (m := 2) (fun i : Fin 3 ↦ binarySyndrome L v i.1)).rank = 3 := by
  let L : Fin 1 → GaloisField 2 2 := fun _ ↦ 0
  let v : Fin 1 → ZMod 2 := fun _ ↦ 1
  refine ⟨L, v, by simp [hammingNorm, v], ?_⟩
  have hS : (fun i : Fin 3 ↦ binarySyndrome L v i.1) = Pi.single 0 (1 : GaloisField 2 2) := by
    ext i
    fin_cases i <;> simp [binarySyndrome, L, v]
  have hmat : syndromeCirculantMatrix (m := 2) (fun i : Fin 3 ↦ binarySyndrome L v i.1) =
      elemCirculantMatrix (GaloisField 2 2) 3 ^ 2 := by
    rw [hS, syndromeCirculantMatrix_eq_rowCirculant]
    trans Matrix.rowCirculant (Pi.single (2 : Fin 3) (1 : GaloisField 2 2))
    · congr 1
      ext t
      fin_cases t <;> simp
    · change Matrix.rowCirculant (Pi.single (2 : Fin 3) (1 : GaloisField 2 2)) =
        elemCirculantMatrix (GaloisField 2 2) 3 ^ 2
      rw [rowCirculant_eq_sum_smul_elemCirculantMatrix_pow]
      rw [Finset.sum_eq_single (2 : Fin 3)]
      · simp
      · intro k _ hk
        simp [Pi.single_eq_of_ne hk]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
  have hcube : (elemCirculantMatrix (GaloisField 2 2) 3 ^ 2) ^ 3 = 1 := by
    rw [← pow_mul, mul_comm 2 3, pow_mul, elemCirculantMatrix_pow_self, one_pow]
  have hunit : IsUnit (syndromeCirculantMatrix (m := 2)
      (fun i : Fin 3 ↦ binarySyndrome L v i.1)) := by
    rw [hmat]
    refine ⟨⟨elemCirculantMatrix (GaloisField 2 2) 3 ^ 2,
      (elemCirculantMatrix (GaloisField 2 2) 3 ^ 2) ^ 2, ?_, ?_⟩, rfl⟩
    · rw [← pow_succ', hcube]
    · rw [← pow_succ, hcube]
  simpa [Fintype.card_fin] using Matrix.rank_of_isUnit _ hunit

/-- **Section VII, Lemma 2 (Invertibility of the `k × k` Hankel submatrix)** of
`arXiv:1305.1022`: for distinct `L : Fin n → E` and binary `v : Fin n → ZMod 2` with
`k = hammingNorm v`, `syndromeHankelMatrix L v k` is invertible. -/
theorem isUnit_syndromeHankelMatrix {E : Type*} [Field E] [Algebra (ZMod 2) E] {n : ℕ}
    {L : Fin n → E} (hLinj : Function.Injective L) (v : Fin n → ZMod 2) :
    IsUnit (syndromeHankelMatrix L v (hammingNorm v)) := by
  let k := hammingNorm v
  set S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ v j = 1)
  let e : Fin k ≃ S :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, filter_eq_one_card_eq_hammingNorm])).symm
  let x : Fin k → E := fun l ↦ L (e l).1
  have hx_inj : Function.Injective x := fun a b hab ↦ e.injective (Subtype.ext (hLinj hab))
  have hS_eq : ∀ i : ℕ, binarySyndrome L v i = newtonPowerSum x i :=
    (binarySyndrome_eq_newtonPowerSum L v).1
  let V : Matrix (Fin k) (Fin k) E := (Matrix.vandermonde x)ᵀ
  let revPerm : Equiv.Perm (Fin k) := Function.Involutive.toPerm Fin.rev Fin.rev_rev
  let V' : Matrix (Fin k) (Fin k) E := (Matrix.vandermonde x).submatrix id revPerm
  have hfac : syndromeHankelMatrix L v k = V * V' := by
    ext r c
    rw [syndromeHankelMatrix, Matrix.of_apply, hS_eq, newtonPowerSum_eq_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hrev : (revPerm c).1 = k - 1 - c.1 := by
      change (Fin.rev c).1 = k - 1 - c.1
      rw [Fin.val_rev]
      omega
    simp only [V, V', Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.vandermonde_apply, hrev]
    rw [← pow_add]
    congr 1
    omega
  have hVdet : V.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    exact hx_inj
  have hV'det : V'.det ≠ 0 := by
    rw [Matrix.det_permute']
    have hsign : (Equiv.Perm.sign revPerm : E) ≠ 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign revPerm) with hs | hs <;> simp [hs]
    exact mul_ne_zero hsign (Matrix.det_vandermonde_ne_zero_iff.mpr hx_inj)
  rw [hfac, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, isUnit_iff_ne_zero]
  exact mul_ne_zero hVdet hV'det

/-- **Section VII, Lemma 2 (Uniqueness of the locator solution)** of `arXiv:1305.1022`:
for distinct nonzero `L : Fin n → Eˣ`, binary `v : Fin n → ZMod 2` with
`k = hammingNorm v < 2 ^ m - 1`, the monic solution `(0, ..., 0, 1, σ₁, ..., σₖ)ᵀ` of
`C_S w = 0` is unique and coincides with the coefficients of `codewordLocatorPoly L v`. -/
theorem unique_paddedLocatorVec_solution {E : Type*} [Field E] [Fintype E] [CharP E 2]
    [Algebra (ZMod 2) E] {m n : ℕ} (hcard : Fintype.card E = 2 ^ m)
    {L : Fin n → E} (hLinj : Function.Injective L) (hL0 : ∀ j, L j ≠ 0)
    (v : Fin n → ZMod 2) (hk : hammingNorm v < 2 ^ m - 1)
    {u : Fin (hammingNorm v + 1) → E} (hu0 : u 0 = 1)
    (hsol : syndromeCirculantMatrix (fun i : Fin (2 ^ m - 1) ↦ binarySyndrome L v i.1) *ᵥ
        paddedLocatorVec m (hammingNorm v) hk u = 0) :
    ∀ j : Fin (hammingNorm v + 1),
      u j = (codewordLocatorPoly L v).coeff (hammingNorm v - j.1) := by
  let k := hammingNorm v
  set S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ v j = 1)
  let e : Fin k ≃ S :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, filter_eq_one_card_eq_hammingNorm])).symm
  let x : Fin k → E := fun l ↦ L (e l).1
  have hx0 : ∀ l : Fin k, x l ≠ 0 := fun l ↦ hL0 (e l).1
  have hS_eq : ∀ i : ℕ, binarySyndrome L v i = newtonPowerSum x i :=
    (binarySyndrome_eq_newtonPowerSum L v).1
  have hσ_eq : codewordLocatorPoly L v = rootLocatorPoly x :=
    (binarySyndrome_eq_newtonPowerSum L v).2
  let u₀ : Fin (k + 1) → E := fun j ↦ elemSymm x j.1
  have hu₀_coeff : ∀ j : Fin (k + 1), u₀ j = (codewordLocatorPoly L v).coeff (k - j.1) := by
    intro j
    rw [hσ_eq, rootLocatorPoly_eq_sum_elemSymm, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single j.1]
    · simp [u₀]
    · intro l hl hlj
      have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      have hne : k - j.1 ≠ k - l := by omega
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_range.mpr j.2) hmem
  have hsol₀ : syndromeCirculantMatrix (fun i : Fin (2 ^ m - 1) ↦ binarySyndrome L v i.1) *ᵥ
      paddedLocatorVec m k hk u₀ = 0 := by
    have hfun : (fun i : Fin (2 ^ m - 1) ↦ binarySyndrome L v i.1) =
        fun i : Fin (2 ^ m - 1) ↦ newtonPowerSum x i.1 := funext fun i ↦ hS_eq i.1
    rw [hfun]
    exact syndromeCirculantMatrix_mulVec_paddedLocatorVec hcard hk hx0
  have hmod : ∀ t : ℕ, binarySyndrome L v (t % (2 ^ m - 1)) = binarySyndrome L v t := by
    intro t
    rw [hS_eq, hS_eq, newtonPowerSum_eq_sum, newtonPowerSum_eq_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    conv_rhs => rw [← Nat.div_add_mod t (2 ^ m - 1)]
    rw [pow_add, pow_mul, ← hcard, FiniteField.pow_card_sub_one_eq_one (x l) (hx0 l),
      one_pow, one_mul]
  let d : Fin k → E := fun j ↦ u j.succ - u₀ j.succ
  have hMd : syndromeHankelMatrix L v k *ᵥ d = 0 := by
    ext r
    have hr_lt : r.1 < 2 ^ m - 1 := lt_trans r.2 hk
    have hr1 : ∑ j : Fin (k + 1),
        binarySyndrome L v ((r.1 + k - j.1) % (2 ^ m - 1)) * u j = 0 := by
      simpa [syndromeCirculantMatrix_mulVec_paddedLocatorVec_apply] using
        congrFun hsol ⟨r.1, hr_lt⟩
    have hr0 : ∑ j : Fin (k + 1),
        binarySyndrome L v ((r.1 + k - j.1) % (2 ^ m - 1)) * u₀ j = 0 := by
      simpa [syndromeCirculantMatrix_mulVec_paddedLocatorVec_apply] using
        congrFun hsol₀ ⟨r.1, hr_lt⟩
    have hsub : ∑ j : Fin (k + 1),
        binarySyndrome L v ((r.1 + k - j.1) % (2 ^ m - 1)) * (u j - u₀ j) = 0 := by
      calc ∑ j : Fin (k + 1),
              binarySyndrome L v ((r.1 + k - j.1) % (2 ^ m - 1)) * (u j - u₀ j)
          = (∑ j : Fin (k + 1), binarySyndrome L v ((r.1 + k - j.1) % (2 ^ m - 1)) * u j) -
            (∑ j : Fin (k + 1), binarySyndrome L v ((r.1 + k - j.1) % (2 ^ m - 1)) * u₀ j) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 0 - 0 := by rw [hr1, hr0]
        _ = 0 := sub_self 0
    rw [Fin.sum_univ_succ] at hsub
    have hd0 : u 0 - u₀ 0 = 0 := by
      rw [hu0]
      simp [u₀]
    rw [hd0, mul_zero, zero_add] at hsub
    simp only [Matrix.mulVec, dotProduct, syndromeHankelMatrix, Matrix.of_apply, d, Pi.zero_apply]
    rw [← hsub]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hmod]
    have hexp : r.1 + k - c.succ.1 = r.1 + k - 1 - c.1 := by
      simp only [Fin.val_succ]
      omega
    rw [hexp]
  obtain ⟨U, hU⟩ := isUnit_syndromeHankelMatrix hLinj v
  have hd_zero : d = 0 := by
    have hmul : (↑U⁻¹ : Matrix (Fin k) (Fin k) E) *ᵥ (syndromeHankelMatrix L v k *ᵥ d) = 0 := by
      rw [hMd, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, ← hU, Units.inv_mul, Matrix.one_mulVec] at hmul
    exact hmul
  intro j
  rw [← hu₀_coeff j]
  refine Fin.cases ?_ (fun c ↦ ?_) j
  · rw [hu0]
    simp [u₀]
  · have hc : u c.succ - u₀ c.succ = 0 := by simpa [d] using congrFun hd_zero c
    exact sub_eq_zero.mp hc

/-- **Section VII, Proposition 1** of `arXiv:1305.1022`:
for `1 ≤ m`, `k < 2 ^ m - 1`, primitive root `α`, any syndrome sequence `S : Fin (2 ^ m - 1) → E`,
and any coefficient vector `u : Fin (k + 1) → E`,
`C_S * paddedLocatorVec m k hk u = 0 ↔ ∀ i : Fin (2 ^ m - 1), Q(αⁱ) * σᵤ(αⁱ) = 0`. -/
theorem syndromeCirculantMatrix_mulVec_eq_zero_iff {E : Type*} [Field E] [CharP E 2] {m k : ℕ}
    (hm : 1 ≤ m) (hk : k < 2 ^ m - 1) {α : E} (hα : IsPrimitiveRoot α (2 ^ m - 1))
    (S : Fin (2 ^ m - 1) → E) (u : Fin (k + 1) → E) :
    syndromeCirculantMatrix S *ᵥ paddedLocatorVec m k hk u = 0 ↔
      ∀ i : Fin (2 ^ m - 1),
        (syndromePoly S).eval (α ^ (i : ℕ)) * (locatorPolyOfCoeffs u).eval (α ^ (i : ℕ)) = 0 := by
  let N := 2 ^ m - 1
  have hN : 0 < N := Nat.zero_lt_of_lt hk
  have hα0 : α ≠ 0 := hα.ne_zero hN.ne'
  let P := dftMatrix α (2 ^ m - 1)
  let Pinv := dftInvMatrix α (2 ^ m - 1)
  let D := Matrix.diagonal fun i : Fin (2 ^ m - 1) ↦ (syndromePoly S).eval (α ^ (i : ℕ))
  let w := paddedLocatorVec m k hk u
  have hCS : syndromeCirculantMatrix S = P * D * Pinv := by
    rw [syndromeCirculantMatrix_eq_rowCirculant, rowCirculant_eq_dft_diagonal hm hα]
    rfl
  have hPinv_w : ∀ i : Fin (2 ^ m - 1),
      (Pinv *ᵥ w) i = α ^ (i : ℕ) * (locatorPolyOfCoeffs u).eval (α ^ (i : ℕ)) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Pinv, dftInvMatrix_apply]
    let Qp : Fin (2 ^ m - 1) → Prop := fun c ↦ (2 ^ m - 1) - 1 - k ≤ c.1
    have : DecidablePred Qp := fun c ↦ inferInstanceAs (Decidable ((2 ^ m - 1) - 1 - k ≤ c.1))
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ Qp]
    have hzero :
        ∑ c ∈ Finset.univ.filter (fun c : Fin (2 ^ m - 1) ↦ ¬Qp c),
          (α ^ (i.1 * c.1))⁻¹ * w c = 0 := by
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      have hlt : c.1 < (2 ^ m - 1) - 1 - k := by
        have hnot : ¬ ((2 ^ m - 1) - 1 - k ≤ c.1) := (Finset.mem_filter.mp hc).2
        omega
      rw [show w c = 0 from paddedLocatorVec_of_lt hk u hlt, mul_zero]
    rw [hzero, add_zero]
    rw [locatorPolyOfCoeffs, Polynomial.eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_bij
      (fun c hc ↦ ⟨c.1 - ((2 ^ m - 1) - 1 - k), by
        have hge : (2 ^ m - 1) - 1 - k ≤ c.1 := (Finset.mem_filter.mp hc).2
        omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun c₁ hc₁ c₂ hc₂ h ↦ by
        have h1 : (2 ^ m - 1) - 1 - k ≤ c₁.1 := (Finset.mem_filter.mp hc₁).2
        have h2 : (2 ^ m - 1) - 1 - k ≤ c₂.1 := (Finset.mem_filter.mp hc₂).2
        have hval : c₁.1 - ((2 ^ m - 1) - 1 - k) = c₂.1 - ((2 ^ m - 1) - 1 - k) :=
          congrArg Fin.val h
        exact Fin.ext (by omega))
      (fun j _ ↦ ⟨⟨(2 ^ m - 1) - 1 - k + j.1, by omega⟩, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Qp]
        omega, by ext; simp⟩)
      (fun c hc ↦ ?_)
    have hge : (2 ^ m - 1) - 1 - k ≤ c.1 := (Finset.mem_filter.mp hc).2
    rw [show w c = u ⟨c.1 - ((2 ^ m - 1) - 1 - k), by omega⟩ from paddedLocatorVec_of_ge hk u hge]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hpow : (α ^ (i.1 * c.1))⁻¹ = α ^ i.1 * (α ^ i.1) ^ (k - (c.1 - (N - 1 - k))) := by
      have hmul : α ^ (i.1 * c.1) * (α ^ i.1 * (α ^ i.1) ^ (k - (c.1 - (N - 1 - k)))) = 1 := by
        rw [← pow_mul, ← pow_add, ← pow_add]
        have hexp : i.1 * c.1 + (i.1 + i.1 * (k - (c.1 - (N - 1 - k)))) = N * i.1 := by
          have hc_eq : c.1 + (1 + (k - (c.1 - (N - 1 - k)))) = N := by omega
          calc i.1 * c.1 + (i.1 + i.1 * (k - (c.1 - (N - 1 - k))))
              = i.1 * (c.1 + (1 + (k - (c.1 - (N - 1 - k))))) := by ring
            _ = i.1 * N := by rw [hc_eq]
            _ = N * i.1 := mul_comm _ _
        rw [hexp, pow_mul, hα.pow_eq_one, one_pow]
      have hne : α ^ (i.1 * c.1) ≠ 0 := pow_ne_zero _ hα0
      calc (α ^ (i.1 * c.1))⁻¹
          = (α ^ (i.1 * c.1))⁻¹ * (α ^ (i.1 * c.1) *
              (α ^ i.1 * (α ^ i.1) ^ (k - (c.1 - (N - 1 - k))))) := by rw [hmul, mul_one]
        _ = α ^ i.1 * (α ^ i.1) ^ (k - (c.1 - (N - 1 - k))) := by
            rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    rw [hpow]
    ring
  constructor
  · intro h0 i
    have hDw : D *ᵥ (Pinv *ᵥ w) = 0 := by
      have h1 : Pinv *ᵥ (syndromeCirculantMatrix S *ᵥ w) = 0 := by rw [h0, Matrix.mulVec_zero]
      rw [hCS, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        dftInvMatrix_mul_dftMatrix hm hα, Matrix.one_mul, ← Matrix.mulVec_mulVec] at h1
      exact h1
    have hi := congrFun hDw i
    simp only [D, Matrix.mulVec_diagonal, Pi.zero_apply] at hi
    rw [hPinv_w i] at hi
    have hrearr :
        α ^ (i : ℕ) * ((syndromePoly S).eval (α ^ (i : ℕ)) *
          (locatorPolyOfCoeffs u).eval (α ^ (i : ℕ))) = 0 := by
      rw [← hi]
      ring
    exact (mul_eq_zero.mp hrearr).resolve_left (pow_ne_zero _ hα0)
  · intro hall
    have hDw : D *ᵥ (Pinv *ᵥ w) = 0 := by
      ext i
      simp only [D, Matrix.mulVec_diagonal, Pi.zero_apply]
      rw [hPinv_w i]
      calc (syndromePoly S).eval (α ^ (i : ℕ)) *
              (α ^ (i : ℕ) * (locatorPolyOfCoeffs u).eval (α ^ (i : ℕ)))
          = α ^ (i : ℕ) * ((syndromePoly S).eval (α ^ (i : ℕ)) *
              (locatorPolyOfCoeffs u).eval (α ^ (i : ℕ))) := by ring
        _ = 0 := by rw [hall i, mul_zero]
    rw [hCS, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hDw,
      Matrix.mulVec_zero]

/-- **Formalization note counterexample (Section VII, Proposition 1 index `i = 0`)**:
the statement line of Proposition 1 writes `i = 1, ..., 2 ^ m - 2` (corrected to
`i = 0, 1, ..., 2 ^ m - 2` at the end of its proof). Omitting `i = 0` breaks the reverse
implication: over `GF(4)` (`m = 2`) with `S = (1, 1, 1)` (from `L = (1)` and `v = (1)`) and
`σ(X) = X - α`, we have `Q(αⁱ) σ(αⁱ) = 0` for all `i ∈ {1, 2}` yet `C_S w ≠ 0`. -/
theorem proposition1_drop_zero_index_counterexample :
    ∃ (α : GaloisField 2 2) (S : Fin 3 → GaloisField 2 2) (u : Fin 2 → GaloisField 2 2),
      IsPrimitiveRoot α 3 ∧
      u 0 = 1 ∧
      (∀ i : Fin 3, i.1 ≠ 0 →
        (syndromePoly (m := 2) S).eval (α ^ (i : ℕ)) *
          (locatorPolyOfCoeffs u).eval (α ^ (i : ℕ)) = 0) ∧
      syndromeCirculantMatrix (m := 2) S *ᵥ paddedLocatorVec 2 1 (by decide) u ≠ 0 := by
  classical
  let E := GaloisField 2 2
  let _ : Fintype E := Fintype.ofFinite E
  have hcard : Fintype.card E = 4 :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 2 (by norm_num))
  obtain ⟨gU, hgU⟩ := IsCyclic.exists_generator (α := Eˣ)
  let α : E := (gU : E)
  have hcardU : Fintype.card Eˣ = 3 := by rw [Fintype.card_units, hcard]
  have hord : orderOf gU = 3 := by
    rw [← hcardU, ← Nat.card_eq_fintype_card, orderOf_eq_card_of_forall_mem_zpowers hgU]
  have hα : IsPrimitiveRoot α 3 :=
    IsPrimitiveRoot.coe_units_iff.mpr (hord ▸ IsPrimitiveRoot.orderOf gU)
  let S : Fin 3 → E := fun _ ↦ 1
  let u : Fin 2 → E := ![1, α]
  refine ⟨α, S, u, hα, rfl, ?_, ?_⟩
  · intro i hi0
    have hpow_ne1 : α ^ (i : ℕ) ≠ 1 := by
      intro h1
      have := hα.pow_inj i.2 (by decide : 0 < 3) (by simpa using h1)
      exact hi0 this
    have hpow3 : (α ^ (i : ℕ)) ^ 3 = 1 := by
      rw [← pow_mul, mul_comm (i : ℕ) 3, pow_mul, hα.pow_eq_one, one_pow]
    have hQ0 : (syndromePoly (m := 2) S).eval (α ^ (i : ℕ)) = 0 := by
      rw [eval_syndromePoly]
      simp only [S, one_mul]
      rw [Fin.sum_univ_eq_sum_range]
      have hmul : (∑ t ∈ Finset.range 3, (α ^ (i : ℕ)) ^ t) * (α ^ (i : ℕ) - 1) = 0 := by
        rw [geom_sum_mul, hpow3, sub_self]
      exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hpow_ne1)
    rw [hQ0, zero_mul]
  · intro hzero
    have hall := (syndromeCirculantMatrix_mulVec_eq_zero_iff (m := 2) (k := 1) (by decide)
      (by decide) hα S u).mp hzero ⟨0, by decide⟩
    have hQ1 : (syndromePoly (m := 2) S).eval 1 = 1 := by
      rw [eval_syndromePoly]
      simp only [S, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      have h2 : (2 : E) = 0 := CharP.cast_eq_zero E 2
      calc (3 : E) = 2 + 1 := by norm_num
        _ = 1 := by rw [h2, zero_add]
    have hσ1 : (locatorPolyOfCoeffs u).eval 1 = 1 + α := by
      simp [locatorPolyOfCoeffs, Fin.sum_univ_two, u]
    simp only [pow_zero, hQ1, hσ1, one_mul] at hall
    have hα1 : α = 1 := by
      have h2 : (2 : E) = 0 := CharP.cast_eq_zero E 2
      calc α = (1 + α) + 1 := by
            calc α = (2 : E) + α := by rw [h2, zero_add]
              _ = (1 + α) + 1 := by ring
        _ = 1 := by rw [hall, zero_add]
    exact hα.ne_one (by decide) hα1

/-- **Section VII, Proposition 2 (Pointwise equivalence)** of `arXiv:1305.1022`:
for distinct nonzero `L : Fin n → Eˣ`, binary `v : Fin n → ZMod 2`, and primitive root `α`,
`Q(αⁱ) ≠ 0 ↔ σ(αⁱ) = 0` for every `i : Fin (2 ^ m - 1)`. -/
theorem eval_syndromePoly_ne_zero_iff_eval_codewordLocatorPoly_eq_zero {E : Type*} [Field E]
    [Fintype E] [CharP E 2] [Algebra (ZMod 2) E] {m n : ℕ}
    (hcard : Fintype.card E = 2 ^ m) (hm : 1 ≤ m) {α : E} (hα : IsPrimitiveRoot α (2 ^ m - 1))
    {L : Fin n → E} (hLinj : Function.Injective L) (hL0 : ∀ j, L j ≠ 0)
    (v : Fin n → ZMod 2) (i : Fin (2 ^ m - 1)) :
    (syndromePoly (fun t : Fin (2 ^ m - 1) ↦ binarySyndrome L v t.1)).eval (α ^ (i : ℕ)) ≠ 0 ↔
      (codewordLocatorPoly L v).eval (α ^ (i : ℕ)) = 0 := by
  classical
  have hN : 0 < 2 ^ m - 1 := by
    have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  have hpow0 : α ^ (i : ℕ) ≠ 0 := pow_ne_zero _ (hα.ne_zero hN.ne')
  have hfe := eval_syndromePoly_of_sum_pow hcard hm hL0
    (fun j ↦ algebraMap (ZMod 2) E (v j)) hpow0
  change (syndromePoly (fun t : Fin (2 ^ m - 1) ↦
      ∑ j : Fin n, algebraMap (ZMod 2) E (v j) * L j ^ t.1)).eval (α ^ (i : ℕ)) ≠ 0 ↔ _
  rw [hfe, codewordLocatorPoly_eq_prod_filter, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  constructor
  · intro hne
    by_contra hall
    push Not at hall
    apply hne
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hLj : L j = α ^ (i : ℕ)
    · have hvne : v j ≠ 1 := fun hv1 ↦ by
        have := hall j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hv1⟩)
        exact this (by simp [hLj])
      have hv0 : v j = 0 := (zmod2_cases (v j)).resolve_right hvne
      simp [hLj, hv0]
    · simp [hLj]
  · rintro ⟨j, hj, hzero⟩
    have hv1 : v j = 1 := (Finset.mem_filter.mp hj).2
    have hLj : L j = α ^ (i : ℕ) := (sub_eq_zero.mp (by simpa using hzero)).symm
    rw [Finset.sum_eq_single j]
    · simp only [hLj, ↓reduceIte, hv1, map_one, one_mul]
      exact inv_ne_zero hpow0
    · intro l _ hlj
      have hne : L l ≠ α ^ (i : ℕ) := fun h ↦ hlj (hLinj (h.trans hLj.symm))
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ j) hmem

/-- **Section VII, Proposition 2 (Equality of index sets)** of `arXiv:1305.1022`:
`{i | σ(αⁱ) = 0} = {i | Q(αⁱ) ≠ 0}`. -/
theorem filter_eval_codewordLocatorPoly_eq_filter_eval_syndromePoly {E : Type*} [Field E]
    [DecidableEq E] [Fintype E] [CharP E 2] [Algebra (ZMod 2) E] {m n : ℕ}
    (hcard : Fintype.card E = 2 ^ m) (hm : 1 ≤ m) {α : E} (hα : IsPrimitiveRoot α (2 ^ m - 1))
    {L : Fin n → E} (hLinj : Function.Injective L) (hL0 : ∀ j, L j ≠ 0)
    (v : Fin n → ZMod 2) :
    Finset.univ.filter (fun i : Fin (2 ^ m - 1) ↦
        (codewordLocatorPoly L v).eval (α ^ (i : ℕ)) = 0) =
      Finset.univ.filter (fun i : Fin (2 ^ m - 1) ↦
        (syndromePoly (fun t : Fin (2 ^ m - 1) ↦ binarySyndrome L v t.1)).eval
          (α ^ (i : ℕ)) ≠ 0) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (eval_syndromePoly_ne_zero_iff_eval_codewordLocatorPoly_eq_zero hcard hm hα hLinj hL0 v
    i).symm

/-- **Section VII, Proposition 2 (Cardinality equality)** of `arXiv:1305.1022`:
`card {i | Q(αⁱ) ≠ 0} = k = hammingNorm v`. -/
theorem card_filter_eval_syndromePoly_eq_hammingNorm {E : Type*} [Field E] [DecidableEq E]
    [Fintype E] [CharP E 2] [Algebra (ZMod 2) E] {m n : ℕ}
    (hcard : Fintype.card E = 2 ^ m) (hm : 1 ≤ m)
    {α : E} (hα : IsPrimitiveRoot α (2 ^ m - 1))
    {L : Fin n → E} (hLinj : Function.Injective L) (hL0 : ∀ j, L j ≠ 0)
    (v : Fin n → ZMod 2) :
    (Finset.univ.filter (fun i : Fin (2 ^ m - 1) ↦
        (syndromePoly (fun t : Fin (2 ^ m - 1) ↦ binarySyndrome L v t.1)).eval
          (α ^ (i : ℕ)) ≠ 0)).card =
      hammingNorm v := by
  have hrank := rank_syndromeCirculantMatrix_eq_hammingNorm hcard hm hLinj hL0 v
  rw [syndromeCirculantMatrix_eq_rowCirculant,
    rank_rowCirculant_eq_card_eval_ne_zero hm hα] at hrank
  exact hrank

/-- **Section VII, Corollary (Exact binary Vandermonde recovery)** of `arXiv:1305.1022`:
for distinct nonzero `L : Fin n → Eˣ` and binary `v : Fin n → ZMod 2`,
`v j = 1 ↔ Q(L j) ≠ 0` for every coordinate `j : Fin n`. -/
theorem binaryVector_eq_one_iff_eval_syndromePoly_ne_zero {E : Type*} [Field E] [Fintype E]
    [CharP E 2] [Algebra (ZMod 2) E] {m n : ℕ} (hcard : Fintype.card E = 2 ^ m) (hm : 1 ≤ m)
    {L : Fin n → E} (hLinj : Function.Injective L) (hL0 : ∀ j, L j ≠ 0)
    (v : Fin n → ZMod 2) (j : Fin n) :
    v j = 1 ↔
      (syndromePoly (fun t : Fin (2 ^ m - 1) ↦ binarySyndrome L v t.1)).eval (L j) ≠ 0 := by
  have hev := eval_syndromePoly_at_support hcard hm hLinj hL0
    (fun l ↦ algebraMap (ZMod 2) E (v l)) j
  change v j = 1 ↔ (syndromePoly (fun t : Fin (2 ^ m - 1) ↦
      ∑ l : Fin n, algebraMap (ZMod 2) E (v l) * L l ^ t.1)).eval (L j) ≠ 0
  rw [hev]
  constructor
  · intro hv1
    rw [hv1, map_one, one_mul]
    exact inv_ne_zero (hL0 j)
  · intro hne
    by_contra hvne
    have hv0 : v j = 0 := (zmod2_cases (v j)).resolve_right hvne
    rw [hv0, map_zero, zero_mul] at hne
    exact hne rfl

end BinaryVandermonde

end Papers.arxiv_1305_1022
