module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Drissi, Ahmed Asimi, "A New Approach
   to Decoding of Rational Irreducible Goppa code", arXiv:1305.1022v2,
   https://arxiv.org/abs/1305.1022v2. Original paper copyright (c) 2013 Ahmed Drissi,
   Ahmed Asimi, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Newton's Identities in Matrix Form and Circulant Matrix Diagonalization

This module formalizes Sections IV and V of Ahmed Drissi and Ahmed Asimi,
*A New Approach to Decoding of Rational Irreducible Goppa code* (`arXiv:1305.1022`):

* **Section IV (Newton's identities)**:
  - `newtonPowerSum`, `elemSymm`, `rootLocatorPoly`, `rootLocatorPoly_eq_sum_elemSymm`,
    `circular_newton_identity`: the circular Newton identity
    `Sᵢ + ∑_{j=1}^{k} σⱼ S_{i - j} = 0` for `i ≥ k` over a characteristic-`2` ring.
  - `syndromeCirculantMatrix`, `paddedLocatorVec`,
    `syndromeCirculantMatrix_mulVec_paddedLocatorVec`: matrix form `C_S w = 0` of Newton's
    identity for nonzero elements `x₁, ..., xₖ ∈ Eˣ` with `k < 2 ^ m - 1`, together with a
    concrete counterexample `matrix_newton_identity_zero_counterexample` when `0` is included.
* **Section V (Circulant matrices over `𝔽_{2^m}`)**:
  Reusing `Matrix.rowCirculant` and `Matrix.circulantPoly` from
  `PaperLib.LinearAlgebra.Matrix.CirculantSpectral`:
  - **Lemma 1** (`elemCirculantMatrix`, `single_vecMul_elemCirculantMatrix_pow`,
    `elemCirculantMatrix_pow_self`): `Aⁿ = Iₙ` and `Eⱼ Aᵏ = E_{(j + k) mod n}`.
  - **Lemma 2** (`rowCirculant_eq_sum_smul_elemCirculantMatrix_pow`):
    `C = ∑_{k=0}^{n-1} cₖ Aᵏ`.
  - **Lemma 3** (`dftMatrix`, `dftInvMatrix`, `dftMatrix_mul_dftInvMatrix`,
    `dftInvMatrix_mul_dftMatrix`, `isUnit_dftMatrix`, `dftMatrix_inv_eq`):
    invertibility of the Galois-Fourier matrix `P = (α^{ij})` with `P⁻¹ = (α^{-ij})` over `𝔽_{2^m}`.
  - **Lemma 4** (`elemCirculantMatrix_eq_dft_diagonal`, `rowCirculant_eq_dft_diagonal`,
    `rank_rowCirculant_eq_card_eval_ne_zero`): diagonalization `C = P diag(C(αⁱ)) P⁻¹` and
    the rank formula `rg(C) = #{i | C(αⁱ) ≠ 0}`.
-/

public section

noncomputable section

open Polynomial
open scoped BigOperators Matrix

namespace Papers.arxiv_1305_1022

/-! ### Section IV: Circular identity of Newton and matrix form -/

section NewtonIdentities

/-- The `p`-th Newton power sum `Sₚ = ∑_{j=1}^{k} xⱼ^p` of a `k`-tuple `x : Fin k → E`. -/
def newtonPowerSum {E : Type*} [CommRing E] {k : ℕ} (x : Fin k → E) (p : ℕ) : E :=
  ∑ j : Fin k, x j ^ p

/-- Explicit sum representation of `newtonPowerSum x p`. -/
theorem newtonPowerSum_eq_sum {E : Type*} [CommRing E] {k : ℕ} (x : Fin k → E) (p : ℕ) :
    newtonPowerSum x p = ∑ j : Fin k, x j ^ p := by rfl

/-- The `j`-th elementary symmetric function `σⱼ` of `x : Fin k → E`, defined via Mathlib's
canonical `Multiset.esymm`. -/
def elemSymm {E : Type*} [CommRing E] {k : ℕ} (x : Fin k → E) (j : ℕ) : E :=
  (Finset.univ.val.map x).esymm j

/-- `elemSymm x 0 = 1`. -/
@[simp]
theorem elemSymm_zero {E : Type*} [CommRing E] {k : ℕ} (x : Fin k → E) :
    elemSymm x 0 = 1 :=
  Multiset.esymm_zero _

/-- Explicit subset-product formula matching `σⱼ = ∑_{1 ≤ i₁ < ... < iⱼ ≤ k} x_{i₁} ... x_{iⱼ}`. -/
theorem elemSymm_eq_sum_powersetCard {E : Type*} [CommRing E] {k : ℕ} (x : Fin k → E) (j : ℕ) :
    elemSymm x j = ∑ s ∈ Finset.univ.powersetCard j, ∏ i ∈ s, x i :=
  Finset.esymm_map_val x Finset.univ j

/-- The monic polynomial `σ(X) = ∏_{j=1}^{k} (X - xⱼ)` with roots `x₁, ..., xₖ`. -/
def rootLocatorPoly {E : Type*} [CommRing E] {k : ℕ} (x : Fin k → E) : E[X] :=
  ∏ j : Fin k, (Polynomial.X - Polynomial.C (x j))

/-- Explicit product representation of `rootLocatorPoly x`. -/
theorem rootLocatorPoly_eq_prod {E : Type*} [CommRing E] {k : ℕ} (x : Fin k → E) :
    rootLocatorPoly x = ∏ j : Fin k, (Polynomial.X - Polynomial.C (x j)) := by rfl

/-- In characteristic `2`, `σ(X) = ∑_{j=0}^{k} σⱼ X^{k - j}` (signs `(-1)^j` are all `1`). -/
theorem rootLocatorPoly_eq_sum_elemSymm {E : Type*} [CommRing E] [CharP E 2] {k : ℕ}
    (x : Fin k → E) :
    rootLocatorPoly x =
      ∑ j ∈ Finset.range (k + 1), Polynomial.C (elemSymm x j) * Polynomial.X ^ (k - j) := by
  have hneg1 : (-1 : E[X]) = 1 := by
    have h2 : (2 : E[X]) = 0 := CharP.cast_eq_zero E[X] 2
    calc (-1 : E[X]) = -1 + 2 := by rw [h2, add_zero]
      _ = 1 := by ring
  have hprod : rootLocatorPoly x =
      ((Finset.univ.val.map x).map fun t ↦ Polynomial.X - C t).prod := by
    rw [rootLocatorPoly, Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  rw [hprod, Multiset.prod_X_sub_X_eq_sum_esymm]
  have hcard : Multiset.card (Finset.univ.val.map x) = k := by simp
  rw [hcard]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hneg1, one_pow, one_mul, elemSymm]

/-- **Theorem — Circular identity of Newton (Section IV)** of `arXiv:1305.1022`:
over a commutative ring of characteristic `2`, for all `i ≥ k`,
`Sᵢ + ∑_{j=1}^{k} σⱼ S_{i - j} = 0`. -/
theorem circular_newton_identity {E : Type*} [CommRing E] [CharP E 2] {k : ℕ}
    (x : Fin k → E) {i : ℕ} (hi : k ≤ i) :
    newtonPowerSum x i +
        ∑ j ∈ Finset.Icc 1 k, elemSymm x j * newtonPowerSum x (i - j) = 0 := by
  have hroot : ∀ l : Fin k, (rootLocatorPoly x).eval (x l) = 0 := by
    intro l
    unfold rootLocatorPoly
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp)
  have hpt : ∀ l : Fin k,
      ∑ j ∈ Finset.range (k + 1), elemSymm x j * x l ^ (i - j) = 0 := by
    intro l
    have h0 : x l ^ (i - k) * (rootLocatorPoly x).eval (x l) = 0 := by
      rw [hroot l, mul_zero]
    rw [rootLocatorPoly_eq_sum_elemSymm, Polynomial.eval_finsetSum, Finset.mul_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hexp : i - k + (k - j) = i - j := by omega
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [mul_left_comm, ← pow_add, hexp]
  have hsum : ∑ j ∈ Finset.range (k + 1), elemSymm x j * newtonPowerSum x (i - j) = 0 := by
    calc ∑ j ∈ Finset.range (k + 1), elemSymm x j * newtonPowerSum x (i - j)
        = ∑ j ∈ Finset.range (k + 1), ∑ l : Fin k, elemSymm x j * x l ^ (i - j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [newtonPowerSum, Finset.mul_sum]
      _ = ∑ l : Fin k, ∑ j ∈ Finset.range (k + 1), elemSymm x j * x l ^ (i - j) :=
          Finset.sum_comm
      _ = 0 := Finset.sum_eq_zero fun l _ ↦ hpt l
  have hsplit : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp)] at hsum
  simpa using hsum

/-- The `(2 ^ m - 1) × (2 ^ m - 1)` syndrome circulant matrix `C_S` from Sections IV and VII of
`arXiv:1305.1022`, with first row `(S_{2^m - 2}, S_{2^m - 3}, ..., S_0)`, constructed via
`Matrix.rowCirculant` from `PaperLib.LinearAlgebra.Matrix.CirculantSpectral`. -/
def syndromeCirculantMatrix {E : Type*} {m : ℕ} (S : Fin (2 ^ m - 1) → E) :
    Matrix (Fin (2 ^ m - 1)) (Fin (2 ^ m - 1)) E :=
  Matrix.rowCirculant fun t : Fin (2 ^ m - 1) ↦ S ⟨(2 ^ m - 1) - 1 - t.1, by omega⟩

/-- Presentation of `syndromeCirculantMatrix S` as a `Matrix.rowCirculant`. -/
theorem syndromeCirculantMatrix_eq_rowCirculant {E : Type*} {m : ℕ} (S : Fin (2 ^ m - 1) → E) :
    syndromeCirculantMatrix S =
      Matrix.rowCirculant fun t : Fin (2 ^ m - 1) ↦ S ⟨(2 ^ m - 1) - 1 - t.1, by omega⟩ := by rfl

/-- Entrywise formula for `syndromeCirculantMatrix S`. -/
theorem syndromeCirculantMatrix_apply {E : Type*} {m : ℕ} (S : Fin (2 ^ m - 1) → E)
    (r c : Fin (2 ^ m - 1)) :
    syndromeCirculantMatrix S r c = S ⟨(2 ^ m - 1) - 1 - (c - r).1, by omega⟩ := by rfl

/-- The zero-padded locator coefficient vector `(0, ..., 0, u₀, u₁, ..., uₖ)ᵀ` of length `2 ^ m - 1`
from Sections IV and VII of `arXiv:1305.1022` (for `k < 2 ^ m - 1`). -/
def paddedLocatorVec {E : Type*} [Zero E] (m k : ℕ) (hk : k < 2 ^ m - 1)
    (u : Fin (k + 1) → E) : Fin (2 ^ m - 1) → E :=
  fun c ↦ if h : (2 ^ m - 1) - 1 - k ≤ c.1 then u ⟨c.1 - ((2 ^ m - 1) - 1 - k), by omega⟩ else 0

/-- Leading zero entries of `paddedLocatorVec m k hk u`. -/
theorem paddedLocatorVec_of_lt {E : Type*} [Zero E] {m k : ℕ} (hk : k < 2 ^ m - 1)
    (u : Fin (k + 1) → E) {c : Fin (2 ^ m - 1)} (hc : c.1 < (2 ^ m - 1) - 1 - k) :
    paddedLocatorVec m k hk u c = 0 :=
  dite_eq_right (not_le.mpr hc)

/-- Trailing coefficient entries of `paddedLocatorVec m k hk u`. -/
theorem paddedLocatorVec_of_ge {E : Type*} [Zero E] {m k : ℕ} (hk : k < 2 ^ m - 1)
    (u : Fin (k + 1) → E) {c : Fin (2 ^ m - 1)} (hc : (2 ^ m - 1) - 1 - k ≤ c.1) :
    paddedLocatorVec m k hk u c = u ⟨c.1 - ((2 ^ m - 1) - 1 - k), by omega⟩ :=
  dite_eq_left hc

/-- Row-wise formula for `syndromeCirculantMatrix S *ᵥ paddedLocatorVec m k hk u`:
the `r`-th entry is `∑_{j=0}^{k} S_{(r + k - j) mod (2^m - 1)} * uⱼ`. -/
theorem syndromeCirculantMatrix_mulVec_paddedLocatorVec_apply {E : Type*} [CommRing E]
    {m k : ℕ} (hk : k < 2 ^ m - 1) (S : Fin (2 ^ m - 1) → E) (u : Fin (k + 1) → E)
    (r : Fin (2 ^ m - 1)) :
    (syndromeCirculantMatrix S *ᵥ paddedLocatorVec m k hk u) r =
      ∑ j : Fin (k + 1),
        S ⟨(r.1 + k - j.1) % (2 ^ m - 1), Nat.mod_lt _ (by omega)⟩ * u j := by
  let N := 2 ^ m - 1
  have hN : 0 < N := by omega
  simp only [Matrix.mulVec, dotProduct, syndromeCirculantMatrix, Matrix.rowCirculant_apply]
  let P : Fin (2 ^ m - 1) → Prop := fun c ↦ (2 ^ m - 1) - 1 - k ≤ c.1
  have : DecidablePred P := fun c ↦ inferInstanceAs (Decidable ((2 ^ m - 1) - 1 - k ≤ c.1))
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
  have hzero :
      ∑ c ∈ Finset.univ.filter (fun c : Fin (2 ^ m - 1) ↦ ¬P c),
        S ⟨(2 ^ m - 1) - 1 - (c - r).1, by omega⟩ * paddedLocatorVec m k hk u c = 0 := by
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    have hnot : ¬ ((2 ^ m - 1) - 1 - k ≤ c.1) := (Finset.mem_filter.mp hc).2
    rw [paddedLocatorVec, dite_eq_right hnot, mul_zero]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun c hc ↦ ⟨c.1 - ((2 ^ m - 1) - 1 - k), by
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
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
      omega, by ext; simp⟩)
    (fun c hc ↦ ?_)
  have hge : (2 ^ m - 1) - 1 - k ≤ c.1 := (Finset.mem_filter.mp hc).2
  simp only [paddedLocatorVec, dite_eq_left hge]
  congr 2
  ext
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
  change N - 1 - (c - r).1 = (r.1 + k - (c.1 - (N - 1 - k))) % N
  rw [hsub]
  by_cases hrc : r.1 ≤ c.1
  · simp only [hrc, ↓reduceIte]
    have hlt : r.1 + k - (c.1 - (N - 1 - k)) < N := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega
  · simp only [hrc, ↓reduceIte]
    have hgeN : N ≤ r.1 + k - (c.1 - (N - 1 - k)) := by omega
    have hlt2N : r.1 + k - (c.1 - (N - 1 - k)) < 2 * N := by omega
    have hmod : (r.1 + k - (c.1 - (N - 1 - k))) % N =
        r.1 + k - (c.1 - (N - 1 - k)) - N := by
      rw [Nat.mod_eq_sub_mod hgeN, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    omega

/-- **Lemma — Matrix form of Newton's identity (Section IV)** of `arXiv:1305.1022`:
over a finite field `E` of cardinality `2 ^ m`, for nonzero elements `x₁, ..., xₖ ∈ Eˣ` with
`k < 2 ^ m - 1`, `C_S * (0, ..., 0, 1, σ₁, ..., σₖ)ᵀ = 0`. -/
theorem syndromeCirculantMatrix_mulVec_paddedLocatorVec {E : Type*} [Field E] [Fintype E]
    [CharP E 2] {m k : ℕ} (hcard : Fintype.card E = 2 ^ m) (hk : k < 2 ^ m - 1)
    {x : Fin k → E} (hx : ∀ j, x j ≠ 0) :
    syndromeCirculantMatrix (fun i : Fin (2 ^ m - 1) ↦ newtonPowerSum x i.1) *ᵥ
        paddedLocatorVec m k hk (fun j : Fin (k + 1) ↦ elemSymm x j.1) = 0 := by
  have hmod : ∀ t : ℕ, newtonPowerSum x (t % (2 ^ m - 1)) = newtonPowerSum x t := by
    intro t
    unfold newtonPowerSum
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    conv_rhs => rw [← Nat.div_add_mod t (2 ^ m - 1)]
    rw [pow_add, pow_mul, ← hcard, FiniteField.pow_card_sub_one_eq_one (x l) (hx l),
      one_pow, one_mul]
  ext r
  rw [syndromeCirculantMatrix_mulVec_paddedLocatorVec_apply, Pi.zero_apply]
  have hrew :
      ∑ j : Fin (k + 1),
          newtonPowerSum x ((r.1 + k - j.1) % (2 ^ m - 1)) * elemSymm x j.1 =
        newtonPowerSum x (r.1 + k) +
          ∑ j ∈ Finset.Icc 1 k, elemSymm x j * newtonPowerSum x (r.1 + k - j) := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦
      newtonPowerSum x ((r.1 + k - j) % (2 ^ m - 1)) * elemSymm x j)]
    have hsplit : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [Nat.sub_zero, hmod, elemSymm_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]
  rw [hrew]
  exact circular_newton_identity x (by omega)

/-- **Formalization note counterexample (Section IV, Matrix form with `x₁ = 0`)**:
over `GF(4)` (`m = 2`, `2 ^ m - 1 = 3`) with `k = 1` and `x₁ = 0`, we have `S₀ = 1` while
`S₁ = S₂ = 0` and `σ(X) = X`, so `C_S * (0, 1, 0)ᵀ ≠ 0`. -/
theorem matrix_newton_identity_zero_counterexample :
    syndromeCirculantMatrix (m := 2)
        (fun i : Fin (2 ^ 2 - 1) ↦
          newtonPowerSum (fun _ : Fin 1 ↦ (0 : GaloisField 2 2)) i.1) *ᵥ
      paddedLocatorVec 2 1 (by decide)
        (fun j : Fin 2 ↦ elemSymm (fun _ : Fin 1 ↦ (0 : GaloisField 2 2)) j.1) ≠ 0 := by
  intro h
  have h2 := congrFun h ⟨2, by decide⟩
  rw [syndromeCirculantMatrix_mulVec_paddedLocatorVec_apply, Pi.zero_apply] at h2
  rw [Fin.sum_univ_two] at h2
  have hS0 : newtonPowerSum (fun _ : Fin 1 ↦ (0 : GaloisField 2 2)) 0 = 1 := by
    simp [newtonPowerSum]
  have hS2 : newtonPowerSum (fun _ : Fin 1 ↦ (0 : GaloisField 2 2)) 2 = 0 := by
    simp [newtonPowerSum]
  have he1 : elemSymm (fun _ : Fin 1 ↦ (0 : GaloisField 2 2)) 1 = 0 := by
    rw [elemSymm_eq_sum_powersetCard]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hcard : s.card = 1 := (Finset.mem_powersetCard.mp hs).2
    rw [Finset.prod_const, hcard, pow_one]
  have h2' :
      newtonPowerSum (fun _ : Fin 1 ↦ (0 : GaloisField 2 2)) 0 *
          elemSymm (fun _ : Fin 1 ↦ (0 : GaloisField 2 2)) 0 +
        newtonPowerSum (fun _ : Fin 1 ↦ (0 : GaloisField 2 2)) 2 *
          elemSymm (fun _ : Fin 1 ↦ (0 : GaloisField 2 2)) 1 = 0 := by
    simpa using h2
  rw [hS0, hS2, elemSymm_zero, he1] at h2'
  simp at h2'

end NewtonIdentities

/-! ### Section V: Elementary circulant matrices and Galois-Fourier diagonalization -/

section CirculantMatrices

/-- The elementary `n × n` circulant shift matrix `A` from Section V of `arXiv:1305.1022`
(first row `(0, 1, 0, ..., 0)` for `n ≥ 2`, and `I₁` for `n = 1`), constructed via
`Matrix.rowCirculant`. -/
def elemCirculantMatrix (R : Type*) [Semiring R] (n : ℕ) [NeZero n] :
    Matrix (Fin n) (Fin n) R :=
  Matrix.rowCirculant (Pi.single (1 : Fin n) (1 : R))

/-- Entrywise formula for `elemCirculantMatrix R n`: entry `(i, j)` is `1` iff `j = i + 1`. -/
theorem elemCirculantMatrix_apply {R : Type*} [Semiring R] {n : ℕ} [NeZero n] (i j : Fin n) :
    elemCirculantMatrix R n i j = if j = i + 1 then 1 else 0 := by
  simp only [elemCirculantMatrix, Matrix.rowCirculant_apply, Pi.single_apply]
  have hiff : j - i = 1 ↔ j = i + 1 := by
    constructor
    · intro h
      rw [← h, add_sub_cancel]
    · intro h
      rw [h, add_sub_cancel_left]
  by_cases h : j = i + 1
  · simp [h]
  · simp [h, mt hiff.mp h]

/-- **Lemma 1(ii) (Section V)** of `arXiv:1305.1022`:
multiplying the `j`-th row `Eⱼ` of `Iₙ` on the right by `Aᵏ` yields `E_{(j + k) mod n}`. -/
theorem single_vecMul_elemCirculantMatrix_pow {R : Type*} [Semiring R] {n : ℕ} [NeZero n]
    (j : Fin n) (k : ℕ) :
    Pi.single j (1 : R) ᵥ* (elemCirculantMatrix R n ^ k) =
      Pi.single (j + Fin.ofNat n k) (1 : R) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, ih]
    ext l
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_eq_single (j + Fin.ofNat n k)]
    · have hadd : j + Fin.ofNat n (k + 1) = j + Fin.ofNat n k + 1 := by
        rw [add_assoc]
        congr 1
        ext
        simp [Fin.val_add, Nat.add_mod]
      rw [hadd, Pi.single_eq_same, one_mul, elemCirculantMatrix_apply, Pi.single_apply]
    · intro t _ ht
      rw [Pi.single_eq_of_ne ht, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

/-- **Lemma 1(i) (Section V)** of `arXiv:1305.1022`:
the elementary `n × n` circulant matrix satisfies `Aⁿ = Iₙ`. -/
theorem elemCirculantMatrix_pow_self (R : Type*) [Semiring R] (n : ℕ) [NeZero n] :
    elemCirculantMatrix R n ^ n = 1 := by
  ext j l
  have hrow := congrFun (single_vecMul_elemCirculantMatrix_pow (R := R) (n := n) j n) l
  have hnat : Fin.ofNat n n = 0 := by
    ext
    simp
  rw [hnat, add_zero] at hrow
  have hlhs : (Pi.single j (1 : R) ᵥ* elemCirculantMatrix R n ^ n) l =
      (elemCirculantMatrix R n ^ n) j l := by
    simp only [Matrix.vecMul, dotProduct, Pi.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro t _ ht
      simp [ht]
    · intro hmem
      exact absurd (Finset.mem_univ j) hmem
  rw [hlhs] at hrow
  rw [hrow, Matrix.one_apply, Pi.single_apply]
  by_cases h : j = l <;> simp [h, eq_comm]

/-- **Lemma 2 (Section V)** of `arXiv:1305.1022`:
every row-circulant matrix `C` with first row `(c₀, ..., c_{n-1})` decomposes as
`C = ∑_{k=0}^{n-1} cₖ Aᵏ`. -/
theorem rowCirculant_eq_sum_smul_elemCirculantMatrix_pow {R : Type*} [Semiring R] {n : ℕ}
    [NeZero n] (c : Fin n → R) :
    Matrix.rowCirculant c = ∑ k : Fin n, c k • elemCirculantMatrix R n ^ (k : ℕ) := by
  ext j l
  have hlhs : (Matrix.rowCirculant c) j l = c (l - j) := Matrix.rowCirculant_apply c j l
  have hrhs :
      (∑ k : Fin n, c k • elemCirculantMatrix R n ^ (k : ℕ)) j l =
        ∑ k : Fin n, c k * (elemCirculantMatrix R n ^ (k : ℕ)) j l := by
    simp [Matrix.sum_apply]
  have hpow : ∀ k : Fin n,
      (elemCirculantMatrix R n ^ (k : ℕ)) j l = if l = j + k then 1 else 0 := by
    intro k
    have hrow := congrFun (single_vecMul_elemCirculantMatrix_pow (R := R) (n := n) j k.1) l
    have hlhs' : (Pi.single j (1 : R) ᵥ* elemCirculantMatrix R n ^ (k : ℕ)) l =
        (elemCirculantMatrix R n ^ (k : ℕ)) j l := by
      simp only [Matrix.vecMul, dotProduct, Pi.single_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro t _ ht
        simp [ht]
      · intro hmem
        exact absurd (Finset.mem_univ j) hmem
    have hof : Fin.ofNat n k.1 = k := by
      ext
      simp
    rw [hlhs', hof] at hrow
    rw [hrow, Pi.single_apply]
  rw [hlhs, hrhs]
  simp_rw [hpow]
  rw [Finset.sum_eq_single (l - j)]
  · simp
  · intro k _ hk
    have hne : l ≠ j + k := by
      intro h
      apply hk
      rw [h, add_sub_cancel_left]
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- The Galois-Fourier Vandermonde matrix `P = (α^{i j})_{0 ≤ i, j < N}` from Lemma 3 of
Section V of `arXiv:1305.1022`. -/
def dftMatrix {E : Type*} [Field E] (α : E) (N : ℕ) : Matrix (Fin N) (Fin N) E :=
  Matrix.of fun i j ↦ α ^ ((i : ℕ) * (j : ℕ))

/-- Entrywise formula for `dftMatrix α N`. -/
theorem dftMatrix_apply {E : Type*} [Field E] (α : E) (N : ℕ) (i j : Fin N) :
    dftMatrix α N i j = α ^ ((i : ℕ) * (j : ℕ)) := by rfl

/-- The inverse Galois-Fourier matrix `P⁻¹ = (α^{-i j})_{0 ≤ i, j < N}` from Lemma 3 of
Section V of `arXiv:1305.1022`. -/
def dftInvMatrix {E : Type*} [Field E] (α : E) (N : ℕ) : Matrix (Fin N) (Fin N) E :=
  Matrix.of fun i j ↦ (α ^ ((i : ℕ) * (j : ℕ)))⁻¹

/-- Entrywise formula for `dftInvMatrix α N`. -/
theorem dftInvMatrix_apply {E : Type*} [Field E] (α : E) (N : ℕ) (i j : Fin N) :
    dftInvMatrix α N i j = (α ^ ((i : ℕ) * (j : ℕ)))⁻¹ := by rfl

private lemma geom_sum_pow_eq_zero_of_ne_one {E : Type*} [Field E] {r : E} {N : ℕ}
    (hr1 : r ≠ 1) (hrN : r ^ N = 1) :
    ∑ j : Fin N, r ^ (j : ℕ) = 0 := by
  rw [Fin.sum_univ_eq_sum_range]
  have hmul : (∑ j ∈ Finset.range N, r ^ j) * (r - 1) = 0 := by
    rw [geom_sum_mul, hrN, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hr1)

private lemma natCast_two_pow_sub_one_eq_one {E : Type*} [Field E] [CharP E 2] {m : ℕ}
    (hm : 1 ≤ m) :
    ((2 ^ m - 1 : ℕ) : E) = 1 := by
  have hodd : Odd (2 ^ m - 1) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
    refine ⟨2 ^ k - 1, ?_⟩
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have : 2 ^ m = 2 * 2 ^ k := by rw [hk, add_comm, pow_succ']
    omega
  obtain ⟨t, ht⟩ := hodd
  have h2 : (2 : E) = 0 := CharP.cast_eq_zero E 2
  rw [ht]
  push_cast
  rw [h2, zero_mul, zero_add]

/-- **Lemma 3 (Section V, right inverse)** of `arXiv:1305.1022`:
over a characteristic-`2` field `E`, if `α` is a primitive `(2 ^ m - 1)`-th root of unity
(`1 ≤ m`), then `P * P' = I`. -/
theorem dftMatrix_mul_dftInvMatrix {E : Type*} [Field E] [CharP E 2] {m : ℕ} (hm : 1 ≤ m)
    {α : E} (hα : IsPrimitiveRoot α (2 ^ m - 1)) :
    dftMatrix α (2 ^ m - 1) * dftInvMatrix α (2 ^ m - 1) = 1 := by
  set N := 2 ^ m - 1
  have hN : 0 < N := by
    have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  have hα0 : α ≠ 0 := hα.ne_zero hN.ne'
  ext i l
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ j : Fin N,
      dftMatrix α N i j * dftInvMatrix α N j l = (α ^ (i : ℕ) * (α ^ (l : ℕ))⁻¹) ^ (j : ℕ) := by
    intro j
    simp only [dftMatrix, dftInvMatrix, Matrix.of_apply]
    rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm (j : ℕ) (l : ℕ)]
  simp_rw [hterm]
  by_cases hil : i = l
  · subst hil
    simp only [↓reduceIte, mul_inv_cancel₀ (pow_ne_zero _ hα0)]
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact natCast_two_pow_sub_one_eq_one hm
  · simp only [hil, ↓reduceIte]
    have hne1 : α ^ (i : ℕ) * (α ^ (l : ℕ))⁻¹ ≠ 1 := by
      intro h1
      have heq : α ^ (i : ℕ) = α ^ (l : ℕ) := by
        calc α ^ (i : ℕ) = (α ^ (i : ℕ) * (α ^ (l : ℕ))⁻¹) * α ^ (l : ℕ) := by
              rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hα0), mul_one]
          _ = α ^ (l : ℕ) := by rw [h1, one_mul]
      exact hil (Fin.ext (hα.pow_inj i.2 l.2 heq))
    have hpowN : (α ^ (i : ℕ) * (α ^ (l : ℕ))⁻¹) ^ N = 1 := by
      rw [mul_pow, inv_pow, ← pow_mul, mul_comm (i : ℕ) N, pow_mul, hα.pow_eq_one, one_pow,
        ← pow_mul, mul_comm (l : ℕ) N, pow_mul, hα.pow_eq_one, one_pow, inv_one, one_mul]
    exact geom_sum_pow_eq_zero_of_ne_one hne1 hpowN

/-- **Lemma 3 (Section V, left inverse)** of `arXiv:1305.1022`:
`P' * P = I`. -/
theorem dftInvMatrix_mul_dftMatrix {E : Type*} [Field E] [CharP E 2] {m : ℕ} (hm : 1 ≤ m)
    {α : E} (hα : IsPrimitiveRoot α (2 ^ m - 1)) :
    dftInvMatrix α (2 ^ m - 1) * dftMatrix α (2 ^ m - 1) = 1 := by
  have hP_symm : (dftMatrix α (2 ^ m - 1))ᵀ = dftMatrix α (2 ^ m - 1) := by
    ext i j
    simp [dftMatrix, mul_comm]
  have hPinv_symm : (dftInvMatrix α (2 ^ m - 1))ᵀ = dftInvMatrix α (2 ^ m - 1) := by
    ext i j
    simp [dftInvMatrix, mul_comm]
  calc dftInvMatrix α (2 ^ m - 1) * dftMatrix α (2 ^ m - 1)
      = (dftInvMatrix α (2 ^ m - 1))ᵀ * (dftMatrix α (2 ^ m - 1))ᵀ := by
        rw [hP_symm, hPinv_symm]
    _ = (dftMatrix α (2 ^ m - 1) * dftInvMatrix α (2 ^ m - 1))ᵀ :=
        (Matrix.transpose_mul _ _).symm
    _ = 1 := by rw [dftMatrix_mul_dftInvMatrix hm hα, Matrix.transpose_one]

/-- **Lemma 3 (Section V, invertibility)** of `arXiv:1305.1022`:
the Galois-Fourier matrix `P` is invertible with inverse `P⁻¹ = dftInvMatrix α (2 ^ m - 1)`. -/
theorem isUnit_dftMatrix {E : Type*} [Field E] [CharP E 2] {m : ℕ} (hm : 1 ≤ m)
    {α : E} (hα : IsPrimitiveRoot α (2 ^ m - 1)) :
    IsUnit (dftMatrix α (2 ^ m - 1)) := by
  refine ⟨⟨dftMatrix α (2 ^ m - 1), dftInvMatrix α (2 ^ m - 1),
    dftMatrix_mul_dftInvMatrix hm hα, dftInvMatrix_mul_dftMatrix hm hα⟩, rfl⟩

/-- Explicit formula `(dftMatrix α (2 ^ m - 1))⁻¹ = dftInvMatrix α (2 ^ m - 1)`. -/
theorem dftMatrix_inv_eq {E : Type*} [Field E] [CharP E 2] {m : ℕ} (hm : 1 ≤ m)
    {α : E} (hα : IsPrimitiveRoot α (2 ^ m - 1)) :
    (dftMatrix α (2 ^ m - 1))⁻¹ = dftInvMatrix α (2 ^ m - 1) := by
  exact Matrix.inv_eq_right_inv (dftMatrix_mul_dftInvMatrix hm hα)

/-- **Lemma 4 (Section V, diagonalization of `A`)** of `arXiv:1305.1022`:
`A = P * diag(1, α, ..., α^{2^m - 2}) * P⁻¹`. -/
theorem elemCirculantMatrix_eq_dft_diagonal {E : Type*} [Field E] [CharP E 2] {m : ℕ}
    (hm : 1 ≤ m) {α : E} (hα : IsPrimitiveRoot α (2 ^ m - 1)) :
    have : NeZero (2 ^ m - 1) := ⟨by
      have : 2 ≤ 2 ^ m := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      omega⟩
    elemCirculantMatrix E (2 ^ m - 1) =
      dftMatrix α (2 ^ m - 1) *
        Matrix.diagonal (fun i : Fin (2 ^ m - 1) ↦ α ^ (i : ℕ)) *
        dftInvMatrix α (2 ^ m - 1) := by
  let N := 2 ^ m - 1
  have hN : 0 < N := by
    have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  have : NeZero (2 ^ m - 1) := ⟨hN.ne'⟩
  have hAP :
      elemCirculantMatrix E (2 ^ m - 1) * dftMatrix α (2 ^ m - 1) =
        dftMatrix α (2 ^ m - 1) * Matrix.diagonal (fun i : Fin (2 ^ m - 1) ↦ α ^ (i : ℕ)) := by
    ext r j
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    simp only [elemCirculantMatrix_apply, dftMatrix, Matrix.of_apply]
    rw [Finset.sum_eq_single (r + 1)]
    · simp only [↓reduceIte, one_mul]
      have hmod : ∀ t : ℕ, α ^ (t % N) = α ^ t := by
        intro t
        conv_rhs => rw [← Nat.div_add_mod t N]
        rw [pow_add, pow_mul, hα.pow_eq_one, one_pow, one_mul]
      have hval : (r + 1 : Fin (2 ^ m - 1)).1 = (r.1 + 1) % N := by
        rw [Fin.val_add]
        by_cases hgt : 1 < N
        · have h1 : (1 : Fin (2 ^ m - 1)).1 = 1 := Nat.mod_eq_of_lt hgt
          rw [h1]
        · have heq1 : 2 ^ m - 1 = 1 := by omega
          calc (r.1 + (1 : Fin (2 ^ m - 1)).1) % (2 ^ m - 1)
              = (r.1 + (1 : Fin (2 ^ m - 1)).1) % 1 := congrArg _ heq1
            _ = 0 := Nat.mod_one _
            _ = (r.1 + 1) % 1 := (Nat.mod_one _).symm
            _ = (r.1 + 1) % (2 ^ m - 1) := congrArg _ heq1.symm
      rw [hval]
      calc α ^ (((r.1 + 1) % N) * j.1)
          = (α ^ ((r.1 + 1) % N)) ^ j.1 := by rw [pow_mul]
        _ = (α ^ (r.1 + 1)) ^ j.1 := by rw [hmod]
        _ = α ^ ((r.1 + 1) * j.1) := by rw [← pow_mul]
        _ = α ^ (r.1 * j.1) * α ^ j.1 := by rw [add_mul, one_mul, pow_add]
    · intro k _ hk
      simp [hk]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  calc elemCirculantMatrix E (2 ^ m - 1)
      = (elemCirculantMatrix E (2 ^ m - 1) * dftMatrix α (2 ^ m - 1)) *
          dftInvMatrix α (2 ^ m - 1) := by
        rw [Matrix.mul_assoc, dftMatrix_mul_dftInvMatrix hm hα, Matrix.mul_one]
    _ = dftMatrix α (2 ^ m - 1) * Matrix.diagonal (fun i : Fin (2 ^ m - 1) ↦ α ^ (i : ℕ)) *
          dftInvMatrix α (2 ^ m - 1) := by
        rw [hAP]

/-- **Lemma 4 (Section V, diagonalization of a circulant matrix `C`)** of `arXiv:1305.1022`:
`rowCirculant c = P * diag(C(1), C(α), ..., C(α^{2^m - 2})) * P⁻¹`. -/
theorem rowCirculant_eq_dft_diagonal {E : Type*} [Field E] [CharP E 2] {m : ℕ}
    (hm : 1 ≤ m) {α : E} (hα : IsPrimitiveRoot α (2 ^ m - 1)) (c : Fin (2 ^ m - 1) → E) :
    Matrix.rowCirculant c =
      dftMatrix α (2 ^ m - 1) *
        Matrix.diagonal (fun i : Fin (2 ^ m - 1) ↦ (Matrix.circulantPoly c).eval (α ^ (i : ℕ))) *
        dftInvMatrix α (2 ^ m - 1) := by
  have hCP :
      Matrix.rowCirculant c * dftMatrix α (2 ^ m - 1) =
        dftMatrix α (2 ^ m - 1) *
          Matrix.diagonal (fun i : Fin (2 ^ m - 1) ↦
            (Matrix.circulantPoly c).eval (α ^ (i : ℕ))) := by
    ext r j
    have hpowN : (α ^ (j : ℕ)) ^ (2 ^ m - 1) = 1 := by
      rw [← pow_mul, mul_comm (j : ℕ) (2 ^ m - 1), pow_mul, hα.pow_eq_one, one_pow]
    have heig := congrFun (Matrix.rowCirculant_mulVec_pow hpowN c) r
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at heig
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    simp only [dftMatrix, Matrix.of_apply]
    have hpow_mul : ∀ k : Fin (2 ^ m - 1), α ^ (k.1 * j.1) = (α ^ (j : ℕ)) ^ (k : ℕ) := fun k ↦ by
      rw [← pow_mul, mul_comm]
    simp_rw [hpow_mul]
    rw [heig, mul_comm]
  calc Matrix.rowCirculant c
      = (Matrix.rowCirculant c * dftMatrix α (2 ^ m - 1)) * dftInvMatrix α (2 ^ m - 1) := by
        rw [Matrix.mul_assoc, dftMatrix_mul_dftInvMatrix hm hα, Matrix.mul_one]
    _ = dftMatrix α (2 ^ m - 1) *
          Matrix.diagonal (fun i : Fin (2 ^ m - 1) ↦ (Matrix.circulantPoly c).eval (α ^ (i : ℕ))) *
          dftInvMatrix α (2 ^ m - 1) := by
        rw [hCP]

private lemma rank_diagonal_eq_card_ne_zero {E : Type*} [Field E] [DecidableEq E] {n : ℕ}
    (d : Fin n → E) :
    (Matrix.diagonal d).rank = (Finset.univ.filter (fun i : Fin n ↦ d i ≠ 0)).card := by
  set S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ d i ≠ 0)
  have hrange :
      LinearMap.range (Matrix.diagonal d).mulVecLin =
        Submodule.span E (Set.range fun i : S ↦ (Pi.single i.1 (1 : E) : Fin n → E)) := by
    apply le_antisymm
    · rintro y ⟨v, rfl⟩
      have hy : (Matrix.diagonal d).mulVecLin v =
          ∑ i ∈ S, (d i * v i) • (Pi.single i (1 : E) : Fin n → E) := by
        ext j
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hj : d j = 0
        · rw [hj, zero_mul, Finset.sum_eq_zero]
          intro i hi
          have hne : i ≠ j := fun h ↦ (Finset.mem_filter.mp hi).2 (h ▸ hj)
          simp [hne.symm]
        · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij
            simp [hij.symm]
          · intro hmem
            exact absurd hjS hmem
      rw [hy]
      refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨⟨i, hi⟩, rfl⟩
      have hdi : d i ≠ 0 := (Finset.mem_filter.mp hi).2
      refine ⟨Pi.single i (d i)⁻¹, ?_⟩
      ext j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, Pi.single_apply]
      by_cases hij : j = i
      · subst hij
        simp [mul_inv_cancel₀ hdi]
      · simp [hij]
  have hli : LinearIndependent E (fun i : S ↦ (Pi.single i.1 (1 : E) : Fin n → E)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hi := congrFun hc i.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.zero_apply] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa using hi
    · intro j _ hji
      have hne : i.1 ≠ j.1 := fun h ↦ hji (Subtype.ext h.symm)
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem
  rw [Matrix.rank, hrange, finrank_span_eq_card hli, Fintype.card_coe]

/-- **Lemma 4 (Section V, rank formula)** of `arXiv:1305.1022`:
for `c : Fin (2 ^ m - 1) → E` (`1 ≤ m`) and primitive root `α`, the rank of `rowCirculant c`
equals the number of `i ∈ Fin (2 ^ m - 1)` at which `(circulantPoly c).eval (α ^ i) ≠ 0`. -/
theorem rank_rowCirculant_eq_card_eval_ne_zero {E : Type*} [Field E] [DecidableEq E] [CharP E 2]
    {m : ℕ} (hm : 1 ≤ m) {α : E} (hα : IsPrimitiveRoot α (2 ^ m - 1)) (c : Fin (2 ^ m - 1) → E) :
    (Matrix.rowCirculant c).rank =
      (Finset.univ.filter (fun i : Fin (2 ^ m - 1) ↦
        (Matrix.circulantPoly c).eval (α ^ (i : ℕ)) ≠ 0)).card := by
  let P := dftMatrix α (2 ^ m - 1)
  let Pinv := dftInvMatrix α (2 ^ m - 1)
  let D := Matrix.diagonal
    (fun i : Fin (2 ^ m - 1) ↦ (Matrix.circulantPoly c).eval (α ^ (i : ℕ)))
  have hdiag : Matrix.rowCirculant c = P * D * Pinv := rowCirculant_eq_dft_diagonal hm hα c
  have hPP' : Pinv * P = 1 := dftInvMatrix_mul_dftMatrix hm hα
  have hle1 : (Matrix.rowCirculant c).rank ≤ D.rank := by
    rw [hdiag]
    calc (P * D * Pinv).rank ≤ (P * D).rank := Matrix.rank_mul_le_left (P * D) Pinv
      _ ≤ D.rank := Matrix.rank_mul_le_right P D
  have hle2 : D.rank ≤ (Matrix.rowCirculant c).rank := by
    have hD : D = Pinv * Matrix.rowCirculant c * P := by
      rw [hdiag]
      calc D = 1 * D * 1 := by simp
        _ = (Pinv * P) * D * (Pinv * P) := by rw [hPP']
        _ = Pinv * (P * D * Pinv) * P := by simp [Matrix.mul_assoc]
    rw [hD]
    calc (Pinv * Matrix.rowCirculant c * P).rank
        ≤ (Pinv * Matrix.rowCirculant c).rank := Matrix.rank_mul_le_left _ P
      _ ≤ (Matrix.rowCirculant c).rank := Matrix.rank_mul_le_right Pinv _
  rw [le_antisymm hle1 hle2, rank_diagonal_eq_card_ne_zero]

end CirculantMatrices

end Papers.arxiv_1305_1022
