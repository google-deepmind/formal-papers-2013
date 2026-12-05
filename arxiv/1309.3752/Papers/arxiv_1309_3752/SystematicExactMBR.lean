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

public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_1309_3752.Basic
public import Papers.arxiv_1309_3752.PSRS

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Systematic Exact-MBR Encoding Matrix from PSRS Codes

Formalizes Section 4.2 of Lin and Chung (`arXiv:1309.3752v1`): the systematic Exact-MBR encoding
matrix `Ψ = [Φ Δ]` constructed from `(n, k, d)` Partially Systematic Reed-Solomon (PSRS) codes,
its matrix-vector correspondence with `psrsEvalEncode`, systematicity of the first `k` nodes,
both Exact-MBR rank conditions (`isExactMBREncodingMatrix_psrs`), field-size existence for
`n ≤ Fintype.card F` (`exists_isExactMBREncodingMatrix_psrs`), exact single-node repair, full
data reconstruction, and Example 2 over `GF(7)`.

## Main declarations

- `Papers.arxiv_1309_3752.psrsPhiMatrix`: systematic submatrix `Φ` of size `n × k` (Eq. (45)).
- `Papers.arxiv_1309_3752.psrsDeltaMatrix`: non-systematic submatrix `Δ` of size `n × (d - k)`
  (Eq. (46)).
- `Papers.arxiv_1309_3752.sysRowEmbed`: canonical embedding of the first `k` systematic rows.
- `Papers.arxiv_1309_3752.exactMBREncode_psrs_submatrix_sys`: systematicity of the first `k`
  rows of `exactMBREncode Φ Δ S T`.
- `Papers.arxiv_1309_3752.isExactMBREncodingMatrix_psrs`: verification of
  `IsExactMBREncodingMatrix Φ Δ` for any injective evaluation points `x : Fin n → F`.
- `Papers.arxiv_1309_3752.exists_isExactMBREncodingMatrix_psrs`: existence of a systematic
  PSRS Exact-MBR encoding matrix over any finite field `F` with `n ≤ Fintype.card F`.
- `Papers.arxiv_1309_3752.exactMBRRepairRecover_psrs` and
  `Papers.arxiv_1309_3752.exactMBRFullReconstruct_psrs`: node repair and full reconstruction.
- `Papers.arxiv_1309_3752.example2Phi_eq` and `Papers.arxiv_1309_3752.example2Delta_eq`:
  explicit verification of Example 2 (`n = 6, k = 3, d = 4` over `GF(7)`).

## Source correspondence

- `arXiv:1309.3752v1`, Section 4.2 (Eqs. (45)–(46), Example 2).
-/

namespace Papers.arxiv_1309_3752

open Finset Matrix Polynomial

public section

noncomputable section

section SystematicEncoding

variable {F : Type*} [Field F] {n k d : ℕ}

/-- Systematic `n × k` generator submatrix `Φ[l, i] = L_i(x_l)` (Eq. (45)). -/
def psrsPhiMatrix (x : Fin n → F) (hkd : k ≤ d) (hdn : d ≤ n) : Matrix (Fin n) (Fin k) F :=
  Matrix.of fun l i ↦ (Lagrange.basis univ (xSys x hkd hdn) i).eval (x l)

theorem psrsPhiMatrix_def (x : Fin n → F) (hkd : k ≤ d) (hdn : d ≤ n) :
    psrsPhiMatrix x hkd hdn =
      Matrix.of fun l i ↦ (Lagrange.basis univ (xSys x hkd hdn) i).eval (x l) := by
  unfold psrsPhiMatrix
  rfl

@[simp]
theorem psrsPhiMatrix_apply (x : Fin n → F) (hkd : k ≤ d) (hdn : d ≤ n)
    (l : Fin n) (i : Fin k) :
    psrsPhiMatrix x hkd hdn l i = (Lagrange.basis univ (xSys x hkd hdn) i).eval (x l) := by
  unfold psrsPhiMatrix
  rfl

/-- Non-systematic `n × (d - k)` generator submatrix `Δ[l, i] = x_l^i Γ(x_l)` (Eq. (46)). -/
def psrsDeltaMatrix (x : Fin n → F) (hkd : k ≤ d) (hdn : d ≤ n) :
    Matrix (Fin n) (Fin (d - k)) F :=
  Matrix.of fun l i ↦ x l ^ i.1 * (psrsVanishingPoly x hkd hdn).eval (x l)

theorem psrsDeltaMatrix_def (x : Fin n → F) (hkd : k ≤ d) (hdn : d ≤ n) :
    psrsDeltaMatrix x hkd hdn =
      Matrix.of fun l i ↦ x l ^ i.1 * (psrsVanishingPoly x hkd hdn).eval (x l) := by
  unfold psrsDeltaMatrix
  rfl

@[simp]
theorem psrsDeltaMatrix_apply (x : Fin n → F) (hkd : k ≤ d) (hdn : d ≤ n)
    (l : Fin n) (i : Fin (d - k)) :
    psrsDeltaMatrix x hkd hdn l i = x l ^ i.1 * (psrsVanishingPoly x hkd hdn).eval (x l) := by
  unfold psrsDeltaMatrix
  rfl

/-- Canonical embedding of the first `k` systematic node indices into `Fin n`. -/
def sysRowEmbed (hkd : k ≤ d) (hdn : d ≤ n) : Fin k ↪ Fin n :=
  ⟨fun i ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 (le_trans hkd hdn)⟩,
    fun _ _ h ↦ Fin.ext (congr_arg (Fin.val : Fin n → ℕ) h)⟩

@[simp]
theorem sysRowEmbed_apply (hkd : k ≤ d) (hdn : d ≤ n) (i : Fin k) :
    sysRowEmbed hkd hdn i = ⟨i.1, Nat.lt_of_lt_of_le i.2 (le_trans hkd hdn)⟩ := by
  unfold sysRowEmbed
  rfl

/-- Matrix-vector action of `Φ` evaluates the systematic Lagrange polynomial `Φ(x)`. -/
theorem psrsPhiMatrix_mulVec (x : Fin n → F) (hkd : k ≤ d) (hdn : d ≤ n) (a : Fin k → F) :
    psrsPhiMatrix x hkd hdn *ᵥ a = fun l ↦ (psrsSystematicPoly x hkd hdn a).eval (x l) := by
  ext l
  simp only [psrsPhiMatrix_apply, psrsSystematicPoly_def, Lagrange.interpolate_apply, mulVec,
    dotProduct, eval_finsetSum, eval_mul, eval_C]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Matrix-vector action of `Δ` evaluates the non-systematic coding polynomial `Δ(x)`. -/
theorem psrsDeltaMatrix_mulVec (x : Fin n → F) (hkd : k ≤ d) (hdn : d ≤ n)
    (b : Fin (d - k) → F) :
    psrsDeltaMatrix x hkd hdn *ᵥ b = fun l ↦ (psrsNonSysPoly x hkd hdn b).eval (x l) := by
  ext l
  simp only [psrsDeltaMatrix_apply, psrsNonSysPoly_def, psrsNonSysMessagePoly_def, mulVec,
    dotProduct, eval_mul, eval_finsetSum, eval_C, eval_pow, eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Matrix-vector correspondence `[Φ Δ] *ᵥ Sum.elim a b = psrsEvalEncode x hkd hdn a b`
(Eq. (33)). -/
theorem fromCols_psrs_mulVec_elim (x : Fin n → F) (hkd : k ≤ d) (hdn : d ≤ n)
    (a : Fin k → F) (b : Fin (d - k) → F) :
    fromCols (psrsPhiMatrix x hkd hdn) (psrsDeltaMatrix x hkd hdn) *ᵥ Sum.elim a b =
      psrsEvalEncode x hkd hdn a b := by
  ext l
  have h1 := congr_fun (psrsPhiMatrix_mulVec x hkd hdn a) l
  have h2 := congr_fun (psrsDeltaMatrix_mulVec x hkd hdn b) l
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, fromCols_apply_inl, fromCols_apply_inr,
    Sum.elim_inl, Sum.elim_inr] at h1 h2 ⊢
  rw [h1, h2, psrsEvalEncode_apply, psrsCodingPoly_def, eval_add]

/-- The first `k` rows of `Φ` form the `k × k` identity matrix `I_k` (Section 4.2). -/
theorem psrsPhiMatrix_submatrix_sys {x : Fin n → F} (hx : Function.Injective x)
    (hkd : k ≤ d) (hdn : d ≤ n) :
    (psrsPhiMatrix x hkd hdn).submatrix (sysRowEmbed hkd hdn) id = 1 := by
  ext i j
  simp only [submatrix_apply, sysRowEmbed_apply, id_eq, psrsPhiMatrix_apply, Matrix.one_apply]
  rw [← xSys_apply x hkd hdn i]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    exact Lagrange.eval_basis_self (xSys_injective hx hkd hdn).injOn (mem_univ i)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    exact Lagrange.eval_basis_of_ne (Ne.symm hij) (mem_univ i)

/-- The first `k` rows of `Δ` are identically zero (Section 4.2). -/
theorem psrsDeltaMatrix_submatrix_sys (x : Fin n → F) (hkd : k ≤ d) (hdn : d ≤ n) :
    (psrsDeltaMatrix x hkd hdn).submatrix (sysRowEmbed hkd hdn) id = 0 := by
  ext i j
  simp only [submatrix_apply, sysRowEmbed_apply, id_eq, psrsDeltaMatrix_apply,
    Matrix.zero_apply, ← xSys_apply x hkd hdn i, eval_psrsVanishingPoly_xSys, mul_zero]

/-- Systematic Exact-MBR property: the first `k` rows of `C = [Φ Δ] * M` equal `[S T]`,
storing the raw message matrices `S` and `T` uncoded on the first `k` nodes (Section 4.2). -/
theorem exactMBREncode_psrs_submatrix_sys {x : Fin n → F} (hx : Function.Injective x)
    (hkd : k ≤ d) (hdn : d ≤ n)
    (S : Matrix (Fin k) (Fin k) F) (T : Matrix (Fin k) (Fin (d - k)) F) :
    (exactMBREncode (psrsPhiMatrix x hkd hdn) (psrsDeltaMatrix x hkd hdn) S T).submatrix
      (sysRowEmbed hkd hdn) id = fromCols S T := by
  rw [exactMBREncode_submatrix_eq, psrsPhiMatrix_submatrix_sys hx hkd hdn,
    psrsDeltaMatrix_submatrix_sys x hkd hdn, Matrix.one_mul, Matrix.one_mul, Matrix.zero_mul,
    add_zero]

/-- First product-matrix Exact-MBR encoding matrix rank condition (Section 4.2): any `d` rows of
`Ψ = [Φ Δ]` are linearly independent (invertible `d × d` submatrix) whenever `x : Fin n → F` is
injective. -/
theorem isUnit_fromCols_psrs_submatrix {x : Fin n → F} (hx : Function.Injective x)
    (hkd : k ≤ d) (hdn : d ≤ n) (h : (Fin k ⊕ Fin (d - k)) ↪ Fin n) :
    IsUnit ((fromCols (psrsPhiMatrix x hkd hdn) (psrsDeltaMatrix x hkd hdn)).submatrix h id) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let a : Fin k → F := fun i ↦ v (Sum.inl i)
  let b : Fin (d - k) → F := fun j ↦ v (Sum.inr j)
  have hv_elim : v = Sum.elim a b := by
    ext r; rcases r with i | j <;> rfl
  have heval : ∀ r ∈ (univ : Finset (Fin k ⊕ Fin (d - k))),
      (psrsCodingPoly x hkd hdn a b).eval (x (h r)) = 0 := by
    intro r _
    have hr := congr_fun hv r
    have hmul : ((fromCols (psrsPhiMatrix x hkd hdn) (psrsDeltaMatrix x hkd hdn)).submatrix h id *ᵥ
        Sum.elim a b) r = psrsEvalEncode x hkd hdn a b (h r) := by
      have := congr_fun (fromCols_psrs_mulVec_elim x hkd hdn a b) (h r)
      simpa [submatrix, mulVec, dotProduct] using this
    rw [hv_elim, hmul, psrsEvalEncode_apply] at hr
    exact hr
  have hcard : #(univ : Finset (Fin k ⊕ Fin (d - k))) = d := by
    simp only [card_univ, Fintype.card_sum, Fintype.card_fin]
    exact Nat.add_sub_of_le hkd
  have hpoly0 : psrsCodingPoly x hkd hdn a b = 0 := by
    refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero univ
      (hx.comp h.injective).injOn ?_ heval
    rw [hcard]
    exact degree_psrsCodingPoly_lt hx hkd hdn a b
  have ha0 : a = 0 := by
    ext i
    have hmod := psrsCodingPoly_modByMonic hx hkd hdn a b
    rw [hpoly0, zero_modByMonic] at hmod
    have hsys := eval_psrsSystematicPoly_xSys hx hkd hdn a i
    rw [← hmod, eval_zero] at hsys
    exact hsys.symm
  have hb0 : b = 0 := by
    ext j
    have hdiv := psrsCodingPoly_divByMonic hx hkd hdn a b
    rw [hpoly0, zero_divByMonic] at hdiv
    have hcf := coeff_psrsNonSysMessagePoly b j
    rw [← hdiv, coeff_zero] at hcf
    exact hcf.symm
  apply hv0
  rw [hv_elim, ha0, hb0]
  ext r; rcases r with i | j <;> rfl

/-- Second product-matrix Exact-MBR encoding matrix rank condition (Section 4.2): any `k` rows
of `Φ` are linearly independent (invertible `k × k` submatrix) whenever `x : Fin n → F` is
injective. -/
theorem isUnit_psrsPhiMatrix_submatrix {x : Fin n → F} (hx : Function.Injective x)
    (hkd : k ≤ d) (hdn : d ≤ n) (g : Fin k ↪ Fin n) :
    IsUnit ((psrsPhiMatrix x hkd hdn).submatrix g id) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨a, ha0, ha⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have heval : ∀ r ∈ (univ : Finset (Fin k)),
      (psrsSystematicPoly x hkd hdn a).eval (x (g r)) = 0 := by
    intro r _
    have hr := congr_fun ha r
    have hmul : ((psrsPhiMatrix x hkd hdn).submatrix g id *ᵥ a) r =
        (psrsSystematicPoly x hkd hdn a).eval (x (g r)) := by
      have := congr_fun (psrsPhiMatrix_mulVec x hkd hdn a) (g r)
      simpa [submatrix, mulVec, dotProduct] using this
    rwa [hmul] at hr
  have hpoly0 : psrsSystematicPoly x hkd hdn a = 0 := by
    refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero univ
      (hx.comp g.injective).injOn ?_ heval
    rw [card_fin]
    exact degree_psrsSystematicPoly_lt hx hkd hdn a
  apply ha0
  ext i
  have hsys := eval_psrsSystematicPoly_xSys hx hkd hdn a i
  rw [hpoly0, eval_zero] at hsys
  exact hsys.symm

/-- Both product-matrix Exact-MBR encoding matrix conditions hold for `[Φ Δ]` whenever `x` is
injective (Section 4.2). -/
theorem isExactMBREncodingMatrix_psrs {x : Fin n → F} (hx : Function.Injective x)
    (hkd : k ≤ d) (hdn : d ≤ n) :
    IsExactMBREncodingMatrix (psrsPhiMatrix x hkd hdn) (psrsDeltaMatrix x hkd hdn) :=
  (isExactMBREncodingMatrix_iff _ _).mpr
    ⟨isUnit_fromCols_psrs_submatrix hx hkd hdn, isUnit_psrsPhiMatrix_submatrix hx hkd hdn⟩

/-- Exact node repair for the systematic PSRS Exact-MBR code from any `d` helper nodes
(Section 4.2). -/
theorem exactMBRRepairRecover_psrs {x : Fin n → F} (hx : Function.Injective x)
    (hkd : k ≤ d) (hdn : d ≤ n) {S : Matrix (Fin k) (Fin k) F}
    (hS : S.IsSymm) (T : Matrix (Fin k) (Fin (d - k)) F)
    (h : (Fin k ⊕ Fin (d - k)) ↪ Fin n) (f : Fin n) :
    let Φ := psrsPhiMatrix x hkd hdn
    let Δ := psrsDeltaMatrix x hkd hdn
    ((fromCols Φ Δ).submatrix h id)⁻¹ *ᵥ
      exactMBRRepairSymbols (exactMBREncode Φ Δ S T) (fromCols Φ Δ) h f =
      exactMBREncode Φ Δ S T f :=
  exactMBRRepairRecover hS T h (isUnit_fromCols_psrs_submatrix hx hkd hdn h) f

/-- Full data reconstruction for the systematic PSRS Exact-MBR code from any `k` nodes
(Section 4.2). -/
theorem exactMBRFullReconstruct_psrs {x : Fin n → F} (hx : Function.Injective x)
    (hkd : k ≤ d) (hdn : d ≤ n) (S : Matrix (Fin k) (Fin k) F)
    (T : Matrix (Fin k) (Fin (d - k)) F) (g : Fin k ↪ Fin n) :
    let Φ := psrsPhiMatrix x hkd hdn
    let Δ := psrsDeltaMatrix x hkd hdn
    let C_DC := (exactMBREncode Φ Δ S T).submatrix g id
    let T_rec := (Φ.submatrix g id)⁻¹ * C_DC.submatrix id Sum.inr
    let S_rec := (Φ.submatrix g id)⁻¹ *
      (C_DC.submatrix id Sum.inl - Δ.submatrix g id * T_recᵀ)
    T_rec = T ∧ S_rec = S :=
  exactMBRFullReconstruct _ _ S T g (isUnit_psrsPhiMatrix_submatrix hx hkd hdn g)

/-! #### Example 2 (`n = 6, k = 3, d = 4` over `GF(7)`) -/

/-- Evaluation points `x = (1, 2, 3, 4, 5, 6)` in `GF(7)` for Example 2 (Section 4.2). -/
def example2Points : Fin 6 → ZMod 7 := ![1, 2, 3, 4, 5, 6]

theorem example2Points_def : example2Points = ![1, 2, 3, 4, 5, 6] := by
  unfold example2Points
  rfl

theorem example2Points_injective : Function.Injective example2Points := by
  decide

end SystematicEncoding

/-- Over any finite field `F` of size `|F| ≥ n`, there exists a systematic PSRS Exact-MBR
encoding matrix `(Φ, Δ)` satisfying `IsExactMBREncodingMatrix Φ Δ` with `Φ` having `I_k` on
the first `k` rows and `Δ` zero on the first `k` rows (`Section 4.2`, `Section 5.2`). -/
theorem exists_isExactMBREncodingMatrix_psrs (F : Type*) [Field F] [Fintype F]
    {n k d : ℕ} (hkd : k ≤ d) (hdn : d ≤ n) (hnF : n ≤ Fintype.card F) :
    ∃ (Φ : Matrix (Fin n) (Fin k) F) (Δ : Matrix (Fin n) (Fin (d - k)) F),
      IsExactMBREncodingMatrix Φ Δ ∧
      Φ.submatrix (sysRowEmbed hkd hdn) id = 1 ∧
      Δ.submatrix (sysRowEmbed hkd hdn) id = 0 := by
  have hcard : Fintype.card (Fin n) ≤ Fintype.card F := by simpa using hnF
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact ⟨psrsPhiMatrix e hkd hdn, psrsDeltaMatrix e hkd hdn,
    isExactMBREncodingMatrix_psrs e.injective hkd hdn,
    psrsPhiMatrix_submatrix_sys e.injective hkd hdn,
    psrsDeltaMatrix_submatrix_sys e hkd hdn⟩

local instance instFactPrime7_SystematicExactMBR : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Verification of `Φ` in Example 2 (`n = 6, k = 3, d = 4` over `GF(7)`). -/
theorem example2Phi_eq :
    psrsPhiMatrix example2Points (by omega : 3 ≤ 4) (by omega : 4 ≤ 6) =
      !![1, 0, 0; 0, 1, 0; 0, 0, 1; 1, 4, 3; 3, 6, 6; 6, 6, 3] := by
  have he0 : (univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have he1 : (univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have he2 : (univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  have h2 : (2 : ZMod 7)⁻¹ = 4 := inv_eq_of_mul_eq_one_right (by decide)
  ext l i
  fin_cases l <;> fin_cases i <;>
    simp only [psrsPhiMatrix_apply, Lagrange.basis, Lagrange.basisDivisor,
      Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, xSys_apply, example2Points_def, he0, he1, he2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.isValue, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] <;>
    norm_num [h2] <;>
    decide

/-- Verification of `Δ` in Example 2 (`n = 6, k = 3, d = 4` over `GF(7)`). -/
theorem example2Delta_eq :
    psrsDeltaMatrix example2Points (by omega : 3 ≤ 4) (by omega : 4 ≤ 6) =
      !![0; 0; 0; 6; 3; 4] := by
  ext l i
  fin_cases l <;> fin_cases i <;>
    simp only [psrsDeltaMatrix_apply, psrsVanishingPoly_def, Fin.prod_univ_three,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, xSys_apply,
      example2Points_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, Fin.reduceFinMk, Fin.zero_eta,
      Nat.reduceSub] <;>
    decide

end

end

end Papers.arxiv_1309_3752
