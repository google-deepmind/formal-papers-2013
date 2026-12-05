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
public import Papers.arxiv_1309_3752.SystematicExactMBR

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Partial Downloading Schemes for Systematic Exact-MBR Codes

Formalizes Section 4.3 of Lin and Chung (`arXiv:1309.3752v1`):
1. Lower-triangular partial downloading (Section 4.3.1, Eq. (47), Example 3).
2. Upper-triangular partial downloading (Section 4.3.2, Eq. (50)).
3. Two-round time-sharing policy (`Section 4.3.3`) achieving exact per-node download balance
   `2 * d - k + 1` over two rounds (`d - (k - 1)/2` per round on average) and exact per-round
   download volume `exactMBRMessageSize k d`.

## Main declarations

- `Papers.arxiv_1309_3752.lowerStageMatrix`: stage matrix `D_1^l` for lower-triangular partial
  downloading (Eq. (47)).
- `Papers.arxiv_1309_3752.isUnit_lowerStageMatrix`: invertibility of all `D_1^l` under the
  lower-triangular placement condition `∀ r, (g r).1 < k → r.1 ≤ (g r).1`.
- `Papers.arxiv_1309_3752.lowerTriangularDecodeS`: explicit forward-recursive column decoder
  for `S` from the lower triangular part of `D_DC`.
- `Papers.arxiv_1309_3752.lowerTriangularFullReconstruct`: end-to-end recovery of `(T, S)` from
  `C_DC^Δ` and the lower triangular part of `C_DC^Φ`.
- `Papers.arxiv_1309_3752.upperStageMatrix`: stage matrix `D_2^{k-l}` for upper-triangular
  partial downloading (Eq. (50)).
- `Papers.arxiv_1309_3752.upperTriangularDecodeS`: explicit backward-recursive column decoder
  for `S` from the upper triangular part of `D_DC`.
- `Papers.arxiv_1309_3752.upperTriangularFullReconstruct`: end-to-end recovery of `(T, S)` from
  `C_DC^Δ` and the upper triangular part of `C_DC^Φ`.
- `Papers.arxiv_1309_3752.exists_timeSharing_embedding`: existence of a row ordering for any `k`
  connected nodes simultaneously satisfying both triangular placement conditions.
- `Papers.arxiv_1309_3752.two_round_row_bandwidth_balanced`: exact two-round per-node download
  balance `2 * d - k + 1` under time-sharing.

## Source correspondence

- `arXiv:1309.3752v1`, Section 4.3 (Eqs. (47)–(50), Example 3).
-/

namespace Papers.arxiv_1309_3752

open Finset Matrix

public section

noncomputable section

section PartialDownloading

variable {F : Type*} [Field F] {n k d : ℕ}

/-! #### Section 4.3.1: Lower-Triangular Partial Downloading -/

/-- Lower-triangular index pairs `(r, c)` with `c ≤ r`. -/
abbrev LowerTriIdx (k : ℕ) := { p : Fin k × Fin k // p.2 ≤ p.1 }

/-- Stage matrix `D_1^l` in Eq. (47): rows `< l` are standard basis rows `e_rᵀ`
(from already decoded rows of `S`), and rows `≥ l` are `Φ[g r, ·]`. -/
def lowerStageMatrix (Φ : Matrix (Fin n) (Fin k) F) (g : Fin k ↪ Fin n) (l : Fin k) :
    Matrix (Fin k) (Fin k) F :=
  Matrix.of fun r c ↦ if r.1 < l.1 then (1 : Matrix (Fin k) (Fin k) F) r c else Φ (g r) c

/-- Non-singularity of every stage matrix `D_1^l` when any `k` rows of `Φ` are linearly
independent, the first `k` rows of `Φ` equal `I_k`, and the row ordering `g` satisfies the
lower-triangular placement condition `∀ r, (g r).1 < k → r.1 ≤ (g r).1`
(Section 4.3.1). -/
theorem isUnit_lowerStageMatrix {Φ : Matrix (Fin n) (Fin k) F} (hk : k ≤ n)
    (hΦ : ∀ h : Fin k ↪ Fin n, IsUnit (Φ.submatrix h id))
    (hΦ_sys : ∀ i j : Fin k, Φ ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ j =
      (1 : Matrix (Fin k) (Fin k) F) i j)
    {g : Fin k ↪ Fin n} (hg_lower : ∀ r : Fin k, (g r).1 < k → r.1 ≤ (g r).1)
    (l : Fin k) :
    IsUnit (lowerStageMatrix Φ g l) := by
  let hFun : Fin k → Fin n := fun r ↦
    if hr : r.1 < l.1 then ⟨r.1, Nat.lt_of_lt_of_le (Nat.lt_trans hr l.2) hk⟩ else g r
  have hh_inj : Function.Injective hFun := by
    intro r₁ r₂ heq
    dsimp only [hFun] at heq
    split_ifs at heq with hr₁ hr₂ hr₂
    · exact Fin.ext (congr_arg (Fin.val : Fin n → ℕ) heq)
    · exfalso
      have hval : (g r₂).1 = r₁.1 := (congr_arg (Fin.val : Fin n → ℕ) heq).symm
      have hlt : (g r₂).1 < k := hval ▸ Nat.lt_trans hr₁ l.2
      have hle := hg_lower r₂ hlt
      omega
    · exfalso
      have hval : (g r₁).1 = r₂.1 := congr_arg (Fin.val : Fin n → ℕ) heq
      have hlt : (g r₁).1 < k := hval ▸ Nat.lt_trans hr₂ l.2
      have hle := hg_lower r₁ hlt
      omega
    · exact g.injective heq
  let h : Fin k ↪ Fin n := ⟨hFun, hh_inj⟩
  have hmat : lowerStageMatrix Φ g l = Φ.submatrix h id := by
    ext r c
    simp only [lowerStageMatrix, of_apply, submatrix_apply, h, Function.Embedding.coeFn_mk,
      hFun, id_eq]
    split_ifs with hr
    · exact (hΦ_sys r c).symm
    · rfl
  rw [hmat]
  exact hΦ h

/-- Recursive column solver reconstructing the first `m` columns of `S` from the lower-triangular
entries `D_lower` of `D_DC = Φ_DC * S` (Section 4.3.1). -/
def lowerTriangularDecodeCols (Φ : Matrix (Fin n) (Fin k) F) (g : Fin k ↪ Fin n)
    (D_lower : LowerTriIdx k → F) :
    (m : ℕ) → m ≤ k → Fin m → Fin k → F
  | 0, _, j => Fin.elim0 j
  | m + 1, hm, j =>
    let prev := lowerTriangularDecodeCols Φ g D_lower m (Nat.le_of_succ_le hm)
    let l : Fin k := ⟨m, hm⟩
    let rhs : Fin k → F := fun r ↦
      if hr : r.1 < m then prev ⟨r.1, hr⟩ l else D_lower ⟨(r, l), Nat.not_lt.mp hr⟩
    let col_m : Fin k → F := (lowerStageMatrix Φ g l)⁻¹ *ᵥ rhs
    if hj : j.1 < m then prev ⟨j.1, hj⟩ else col_m

/-- Explicit lower-triangular partial-downloading decoder reconstructing the symmetric matrix
`S` from the lower-triangular part of `D_DC` (Section 4.3.1). -/
def lowerTriangularDecodeS (Φ : Matrix (Fin n) (Fin k) F) (g : Fin k ↪ Fin n)
    (D_lower : LowerTriIdx k → F) : Matrix (Fin k) (Fin k) F :=
  Matrix.of fun r c ↦ lowerTriangularDecodeCols Φ g D_lower k le_rfl c r

private theorem lowerTriangularDecodeCols_eq {Φ : Matrix (Fin n) (Fin k) F}
    {g : Fin k ↪ Fin n} {S : Matrix (Fin k) (Fin k) F} (hS : S.IsSymm)
    (hStage : ∀ l : Fin k, IsUnit (lowerStageMatrix Φ g l))
    {D_lower : LowerTriIdx k → F}
    (hD : ∀ p : LowerTriIdx k, D_lower p = (Φ.submatrix g id * S) p.1.1 p.1.2) :
    ∀ (m : ℕ) (hm : m ≤ k) (j : Fin m) (r : Fin k),
      lowerTriangularDecodeCols Φ g D_lower m hm j r = S r ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩
  | 0, _, j, _ => Fin.elim0 j
  | m + 1, hm, j, r => by
    have ih := lowerTriangularDecodeCols_eq hS hStage hD m (Nat.le_of_succ_le hm)
    let l : Fin k := ⟨m, hm⟩
    let prev := lowerTriangularDecodeCols Φ g D_lower m (Nat.le_of_succ_le hm)
    let rhs : Fin k → F := fun row ↦
      if hr : row.1 < m then prev ⟨row.1, hr⟩ l else D_lower ⟨(row, l), Nat.not_lt.mp hr⟩
    have hrhs : rhs = lowerStageMatrix Φ g l *ᵥ (fun row ↦ S row l) := by
      ext row
      dsimp only [rhs, prev]
      split_ifs with hr
      · rw [ih ⟨row.1, hr⟩ l, ← hS.apply l row]
        simp [lowerStageMatrix, l, hr, mulVec, dotProduct, Matrix.one_apply]
      · rw [hD ⟨(row, l), Nat.not_lt.mp hr⟩]
        simp [lowerStageMatrix, l, hr, mulVec, dotProduct, Matrix.mul_apply]
    have hdet : IsUnit (lowerStageMatrix Φ g l).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hStage l)
    have hcol : (lowerStageMatrix Φ g l)⁻¹ *ᵥ rhs = fun row ↦ S row l := by
      rw [hrhs, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    dsimp only [lowerTriangularDecodeCols]
    split_ifs with hj
    · exact ih ⟨j.1, hj⟩ r
    · have hjm : j.1 = m := by omega
      have hfin : (⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩ : Fin k) = l := Fin.ext hjm
      rw [hfin]
      exact congr_fun hcol r

/-- Correctness of `lowerTriangularDecodeS`: given `S.IsSymm`, invertible stage matrices `D_1^l`,
and the lower-triangular entries of `D_DC = Φ_DC * S`, `lowerTriangularDecodeS` recovers `S`
exactly (Section 4.3.1). -/
theorem lowerTriangularDecodeS_eq {Φ : Matrix (Fin n) (Fin k) F}
    {g : Fin k ↪ Fin n} {S : Matrix (Fin k) (Fin k) F} (hS : S.IsSymm)
    (hStage : ∀ l : Fin k, IsUnit (lowerStageMatrix Φ g l))
    {D_lower : LowerTriIdx k → F}
    (hD : ∀ p : LowerTriIdx k, D_lower p = (Φ.submatrix g id * S) p.1.1 p.1.2) :
    lowerTriangularDecodeS Φ g D_lower = S := by
  ext r c
  simpa [lowerTriangularDecodeS] using lowerTriangularDecodeCols_eq hS hStage hD k le_rfl c r

/-- End-to-end lower-triangular partial-downloading reconstruction of `(S, T)` from the full
parity subblock `C_DC^Δ` and only the lower-triangular entries `C_lower` of `C_DC^Φ`
(Section 4.3.1). -/
theorem lowerTriangularFullReconstruct (Φ : Matrix (Fin n) (Fin k) F)
    (Δ : Matrix (Fin n) (Fin (d - k)) F) {S : Matrix (Fin k) (Fin k) F}
    (hS : S.IsSymm) (T : Matrix (Fin k) (Fin (d - k)) F) (g : Fin k ↪ Fin n)
    (hΦ : IsUnit (Φ.submatrix g id))
    (hStage : ∀ l : Fin k, IsUnit (lowerStageMatrix Φ g l))
    (C_lower : LowerTriIdx k → F)
    (hC_lower : ∀ p : LowerTriIdx k,
      C_lower p = (exactMBREncode Φ Δ S T).submatrix g id p.1.1 (Sum.inl p.1.2))
    (C_delta : Matrix (Fin k) (Fin (d - k)) F)
    (hC_delta : C_delta = ((exactMBREncode Φ Δ S T).submatrix g id).submatrix id Sum.inr) :
    let T_rec := (Φ.submatrix g id)⁻¹ * C_delta
    let D_lower : LowerTriIdx k → F := fun p ↦
      C_lower p - (Δ.submatrix g id * T_recᵀ) p.1.1 p.1.2
    T_rec = T ∧ lowerTriangularDecodeS Φ g D_lower = S := by
  intro T_rec D_lower
  have hdet : IsUnit (Φ.submatrix g id).det := (Matrix.isUnit_iff_isUnit_det _).mp hΦ
  have hsub := exactMBREncode_submatrix_eq Φ Δ S T g
  have hR : C_delta = Φ.submatrix g id * T := by
    rw [hC_delta]
    ext i j
    simp [hsub]
  have hT : T_rec = T := by
    change (Φ.submatrix g id)⁻¹ * C_delta = T
    rw [hR, Matrix.nonsing_inv_mul_cancel_left (A := Φ.submatrix g id) T hdet]
  refine ⟨hT, lowerTriangularDecodeS_eq hS hStage fun p ↦ ?_⟩
  have hL := congr_fun (congr_fun hsub p.1.1) (Sum.inl p.1.2)
  change C_lower p - (Δ.submatrix g id * T_recᵀ) p.1.1 p.1.2 = (Φ.submatrix g id * S) p.1.1 p.1.2
  rw [hT, hC_lower p, hL]
  simp

/-! #### Example 3 (`(n = 6, k = 3, d = 4)` over `GF(7)`, nodes `0, 1, 3`) -/

/-- Node selection `g = (0, 1, 3)` (1-indexed nodes `1, 2, 4`) for Example 3
(Section 4.3.1). -/
def example3Embed : Fin 3 ↪ Fin 6 :=
  ⟨![0, 1, 3], by decide⟩

theorem example3Embed_lowerPlacement :
    ∀ r : Fin 3, (example3Embed r).1 < 3 → r.1 ≤ (example3Embed r).1 := by
  decide

local instance instFactPrime7_PartialDownloading : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- End-to-end verification of Example 3 (Section 4.3.1). -/
theorem example3_lowerTriangular_reconstruct
    {S : Matrix (Fin 3) (Fin 3) (ZMod 7)} (hS : S.IsSymm)
    (T : Matrix (Fin 3) (Fin 1) (ZMod 7)) :
    let Φ := psrsPhiMatrix example2Points (by omega : 3 ≤ 4) (by omega : 4 ≤ 6)
    let Δ := psrsDeltaMatrix example2Points (by omega : 3 ≤ 4) (by omega : 4 ≤ 6)
    let C_DC := (exactMBREncode Φ Δ S T).submatrix example3Embed id
    let T_rec := (Φ.submatrix example3Embed id)⁻¹ * C_DC.submatrix id Sum.inr
    let D_lower : LowerTriIdx 3 → ZMod 7 := fun p ↦
      C_DC p.1.1 (Sum.inl p.1.2) - (Δ.submatrix example3Embed id * T_recᵀ) p.1.1 p.1.2
    T_rec = T ∧ lowerTriangularDecodeS Φ example3Embed D_lower = S := by
  intro Φ Δ C_DC T_rec D_lower
  have hΦ_rank := isUnit_psrsPhiMatrix_submatrix example2Points_injective
    (by omega : 3 ≤ 4) (by omega : 4 ≤ 6)
  have hΦ_sys : ∀ i j : Fin 3, Φ ⟨i.1, by omega⟩ j = (1 : Matrix (Fin 3) (Fin 3) (ZMod 7)) i j := by
    intro i j
    have this := congr_fun (congr_fun (psrsPhiMatrix_submatrix_sys example2Points_injective
      (by omega : 3 ≤ 4) (by omega : 4 ≤ 6)) i) j
    simpa only [Matrix.submatrix_apply, sysRowEmbed_apply, id_eq] using this
  have hStage := isUnit_lowerStageMatrix (by omega : 3 ≤ 6) hΦ_rank hΦ_sys
    example3Embed_lowerPlacement
  exact lowerTriangularFullReconstruct Φ Δ hS T example3Embed (hΦ_rank example3Embed) hStage
    (fun p ↦ C_DC p.1.1 (Sum.inl p.1.2)) (fun _ ↦ rfl) (C_DC.submatrix id Sum.inr) rfl

/-! #### Section 4.3.2: Upper-Triangular Partial Downloading -/

/-- Upper-triangular index pairs `(r, c)` with `r ≤ c`. -/
abbrev UpperTriIdx (k : ℕ) := { p : Fin k × Fin k // p.1 ≤ p.2 }

/-- Stage matrix `D_2^{k-l}` in Eq. (50): rows `≤ l` are `Φ[g r, ·]` (from the upper
triangular part of `D_DC`), and rows `> l` are standard basis rows `e_rᵀ`. -/
def upperStageMatrix (Φ : Matrix (Fin n) (Fin k) F) (g : Fin k ↪ Fin n) (l : Fin k) :
    Matrix (Fin k) (Fin k) F :=
  Matrix.of fun r c ↦ if r.1 ≤ l.1 then Φ (g r) c else (1 : Matrix (Fin k) (Fin k) F) r c

/-- Non-singularity of every stage matrix `D_2^{k-l}` under the upper-triangular placement
condition `∀ r, (g r).1 < k → (g r).1 ≤ r.1` (Section 4.3.2). -/
theorem isUnit_upperStageMatrix {Φ : Matrix (Fin n) (Fin k) F} (hk : k ≤ n)
    (hΦ : ∀ h : Fin k ↪ Fin n, IsUnit (Φ.submatrix h id))
    (hΦ_sys : ∀ i j : Fin k, Φ ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ j =
      (1 : Matrix (Fin k) (Fin k) F) i j)
    {g : Fin k ↪ Fin n} (hg_upper : ∀ r : Fin k, (g r).1 < k → (g r).1 ≤ r.1)
    (l : Fin k) :
    IsUnit (upperStageMatrix Φ g l) := by
  let hFun : Fin k → Fin n := fun r ↦
    if hr : r.1 ≤ l.1 then g r else ⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩
  have hh_inj : Function.Injective hFun := by
    intro r₁ r₂ heq
    dsimp only [hFun] at heq
    split_ifs at heq with hr₁ hr₂ hr₂
    · exact g.injective heq
    · exfalso
      have hval : (g r₁).1 = r₂.1 := congr_arg (Fin.val : Fin n → ℕ) heq
      have hlt : (g r₁).1 < k := hval ▸ r₂.2
      have hle := hg_upper r₁ hlt
      omega
    · exfalso
      have hval : (g r₂).1 = r₁.1 := (congr_arg (Fin.val : Fin n → ℕ) heq).symm
      have hlt : (g r₂).1 < k := hval ▸ r₁.2
      have hle := hg_upper r₂ hlt
      omega
    · exact Fin.ext (congr_arg (Fin.val : Fin n → ℕ) heq)
  let h : Fin k ↪ Fin n := ⟨hFun, hh_inj⟩
  have hmat : upperStageMatrix Φ g l = Φ.submatrix h id := by
    ext r c
    simp only [upperStageMatrix, of_apply, submatrix_apply, h, Function.Embedding.coeFn_mk,
      hFun, id_eq]
    split_ifs with hr
    · rfl
    · exact (hΦ_sys r c).symm
  rw [hmat]
  exact hΦ h

/-- Backward-recursive column solver reconstructing the last `s` columns `{k - s, ..., k - 1}` of
`S` from the upper-triangular entries `D_upper` of `D_DC = Φ_DC * S`
(Section 4.3.2). -/
def upperTriangularDecodeCols (Φ : Matrix (Fin n) (Fin k) F) (g : Fin k ↪ Fin n)
    (D_upper : UpperTriIdx k → F) :
    (s : ℕ) → s ≤ k → Fin s → Fin k → F
  | 0, _, j => Fin.elim0 j
  | s + 1, hs, j =>
    let prev := upperTriangularDecodeCols Φ g D_upper s (Nat.le_of_succ_le hs)
    let l : Fin k := ⟨k - (s + 1), by omega⟩
    let rhs : Fin k → F := fun r ↦
      if hr : r.1 ≤ k - (s + 1) then D_upper ⟨(r, l), hr⟩
      else prev ⟨r.1 - (k - s), by omega⟩ l
    let col_l : Fin k → F := (upperStageMatrix Φ g l)⁻¹ *ᵥ rhs
    if hj : j.1 = 0 then col_l else prev ⟨j.1 - 1, by omega⟩

/-- Explicit upper-triangular partial-downloading decoder reconstructing the symmetric matrix
`S` from the upper-triangular part of `D_DC` (Section 4.3.2). -/
def upperTriangularDecodeS (Φ : Matrix (Fin n) (Fin k) F) (g : Fin k ↪ Fin n)
    (D_upper : UpperTriIdx k → F) : Matrix (Fin k) (Fin k) F :=
  Matrix.of fun r c ↦ upperTriangularDecodeCols Φ g D_upper k le_rfl c r

private theorem upperTriangularDecodeCols_eq {Φ : Matrix (Fin n) (Fin k) F}
    {g : Fin k ↪ Fin n} {S : Matrix (Fin k) (Fin k) F} (hS : S.IsSymm)
    (hStage : ∀ l : Fin k, IsUnit (upperStageMatrix Φ g l))
    {D_upper : UpperTriIdx k → F}
    (hD : ∀ p : UpperTriIdx k, D_upper p = (Φ.submatrix g id * S) p.1.1 p.1.2) :
    ∀ (s : ℕ) (hs : s ≤ k) (j : Fin s) (r : Fin k),
      upperTriangularDecodeCols Φ g D_upper s hs j r = S r ⟨k - s + j.1, by omega⟩
  | 0, _, j, _ => Fin.elim0 j
  | s + 1, hs, j, r => by
    have ih := upperTriangularDecodeCols_eq hS hStage hD s (Nat.le_of_succ_le hs)
    let l : Fin k := ⟨k - (s + 1), by omega⟩
    let prev := upperTriangularDecodeCols Φ g D_upper s (Nat.le_of_succ_le hs)
    let rhs : Fin k → F := fun row ↦
      if hr : row.1 ≤ k - (s + 1) then D_upper ⟨(row, l), hr⟩
      else prev ⟨row.1 - (k - s), by omega⟩ l
    have hrhs : rhs = upperStageMatrix Φ g l *ᵥ (fun row ↦ S row l) := by
      ext row
      dsimp only [rhs, prev]
      split_ifs with hr
      · rw [hD ⟨(row, l), hr⟩]
        simp [upperStageMatrix, l, hr, mulVec, dotProduct, Matrix.mul_apply]
      · rw [ih ⟨row.1 - (k - s), by omega⟩ l]
        have hidx : (⟨k - s + (row.1 - (k - s)), by omega⟩ : Fin k) = row := by
          ext; dsimp; omega
        rw [hidx, ← hS.apply l row]
        simp [upperStageMatrix, l, hr, mulVec, dotProduct, Matrix.one_apply]
    have hdet : IsUnit (upperStageMatrix Φ g l).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hStage l)
    have hcol : (upperStageMatrix Φ g l)⁻¹ *ᵥ rhs = fun row ↦ S row l := by
      rw [hrhs, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    dsimp only [upperTriangularDecodeCols]
    split_ifs with hj
    · have hidx : (⟨k - (s + 1) + j.1, by omega⟩ : Fin k) = l := by
        ext; dsimp [l]; omega
      rw [hidx]
      exact congr_fun hcol r
    · rw [ih ⟨j.1 - 1, by omega⟩ r]
      have hidx : (⟨k - s + (j.1 - 1), by omega⟩ : Fin k) =
          ⟨k - (s + 1) + j.1, by omega⟩ := by
        ext; dsimp [l]; omega
      rw [hidx]

/-- Correctness of `upperTriangularDecodeS`: given `S.IsSymm`, invertible stage matrices
`D_2^{k-l}`, and the upper-triangular entries of `D_DC = Φ_DC * S`, `upperTriangularDecodeS`
recovers `S` exactly (Section 4.3.2). -/
theorem upperTriangularDecodeS_eq {Φ : Matrix (Fin n) (Fin k) F}
    {g : Fin k ↪ Fin n} {S : Matrix (Fin k) (Fin k) F} (hS : S.IsSymm)
    (hStage : ∀ l : Fin k, IsUnit (upperStageMatrix Φ g l))
    {D_upper : UpperTriIdx k → F}
    (hD : ∀ p : UpperTriIdx k, D_upper p = (Φ.submatrix g id * S) p.1.1 p.1.2) :
    upperTriangularDecodeS Φ g D_upper = S := by
  ext r c
  have h := upperTriangularDecodeCols_eq hS hStage hD k le_rfl c r
  have hc : (⟨k - k + c.1, by omega⟩ : Fin k) = c := by ext; simp
  rw [hc] at h
  simpa [upperTriangularDecodeS] using h

/-- End-to-end upper-triangular partial-downloading reconstruction of `(S, T)` from the full
parity subblock `C_DC^Δ` and only the upper-triangular entries `C_upper` of `C_DC^Φ`
(Section 4.3.2). -/
theorem upperTriangularFullReconstruct (Φ : Matrix (Fin n) (Fin k) F)
    (Δ : Matrix (Fin n) (Fin (d - k)) F) {S : Matrix (Fin k) (Fin k) F}
    (hS : S.IsSymm) (T : Matrix (Fin k) (Fin (d - k)) F) (g : Fin k ↪ Fin n)
    (hΦ : IsUnit (Φ.submatrix g id))
    (hStage : ∀ l : Fin k, IsUnit (upperStageMatrix Φ g l))
    (C_upper : UpperTriIdx k → F)
    (hC_upper : ∀ p : UpperTriIdx k,
      C_upper p = (exactMBREncode Φ Δ S T).submatrix g id p.1.1 (Sum.inl p.1.2))
    (C_delta : Matrix (Fin k) (Fin (d - k)) F)
    (hC_delta : C_delta = ((exactMBREncode Φ Δ S T).submatrix g id).submatrix id Sum.inr) :
    let T_rec := (Φ.submatrix g id)⁻¹ * C_delta
    let D_upper : UpperTriIdx k → F := fun p ↦
      C_upper p - (Δ.submatrix g id * T_recᵀ) p.1.1 p.1.2
    T_rec = T ∧ upperTriangularDecodeS Φ g D_upper = S := by
  intro T_rec D_upper
  have hdet : IsUnit (Φ.submatrix g id).det := (Matrix.isUnit_iff_isUnit_det _).mp hΦ
  have hsub := exactMBREncode_submatrix_eq Φ Δ S T g
  have hR : C_delta = Φ.submatrix g id * T := by
    rw [hC_delta]
    ext i j
    simp [hsub]
  have hT : T_rec = T := by
    change (Φ.submatrix g id)⁻¹ * C_delta = T
    rw [hR, Matrix.nonsing_inv_mul_cancel_left (A := Φ.submatrix g id) T hdet]
  refine ⟨hT, upperTriangularDecodeS_eq hS hStage fun p ↦ ?_⟩
  have hL := congr_fun (congr_fun hsub p.1.1) (Sum.inl p.1.2)
  change C_upper p - (Δ.submatrix g id * T_recᵀ) p.1.1 p.1.2 = (Φ.submatrix g id * S) p.1.1 p.1.2
  rw [hT, hC_upper p, hL]
  simp

end PartialDownloading

/-! ### Section 4.3.3: Time-Sharing Policy and Bandwidth Balance -/

section TimeSharing

/-- Existence of a row ordering `g : Fin k ↪ Fin n` for any `k`-element subset `I` of `Fin n`
satisfying the combined placement condition `∀ r, (g r).1 < k → (g r).1 = r.1`
(`Section 4.3.3`). -/
theorem exists_timeSharing_embedding {n k : ℕ} (I : Finset (Fin n)) (hI : I.card = k) :
    ∃ g : Fin k ↪ Fin n,
      univ.image g = I ∧ ∀ r : Fin k, (g r).1 < k → (g r).1 = r.1 := by
  classical
  have hkn : k ≤ n := by
    rw [← hI]
    simpa using card_le_univ I
  let embedK : Fin k ↪ Fin n :=
    ⟨fun r ↦ ⟨r.1, Nat.lt_of_lt_of_le r.2 hkn⟩,
      fun _ _ h ↦ Fin.ext (congr_arg (Fin.val : Fin n → ℕ) h)⟩
  let sSys : Finset (Fin k) := univ.filter (fun r : Fin k ↦ embedK r ∈ I)
  let sRem : Finset (Fin k) := univ.filter (fun r : Fin k ↦ embedK r ∉ I)
  let iSys : Finset (Fin n) := I.filter (fun x : Fin n ↦ x.1 < k)
  let iNonSys : Finset (Fin n) := I.filter (fun x : Fin n ↦ ¬(x.1 < k))
  have himg_sys : sSys.image embedK = iSys := by
    ext x
    simp only [mem_image, mem_filter, mem_univ, true_and, sSys, iSys, embedK]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨hr, r.2⟩
    · rintro ⟨hxI, hxk⟩
      refine ⟨⟨x.1, hxk⟩, ?_, Fin.ext rfl⟩
      convert hxI
  have hcard_sys : sSys.card = iSys.card := by
    rw [← himg_sys, card_image_of_injective _ embedK.injective]
  have hcard_k : sSys.card + sRem.card = k := by
    simpa [sSys, sRem] using
      card_filter_add_card_filter_not (s := univ) (p := fun r : Fin k ↦ embedK r ∈ I)
  have hcard_I : iSys.card + iNonSys.card = k := by
    rw [← hI]
    exact card_filter_add_card_filter_not (s := I) (p := fun x : Fin n ↦ x.1 < k)
  have hcard_rem : iNonSys.card = sRem.card := by
    omega
  let eRem : sRem ≃ iNonSys := (sRem.equivFin).trans (iNonSys.equivFinOfCardEq hcard_rem).symm
  let gFun : Fin k → Fin n := fun r ↦
    if hr : embedK r ∈ I then embedK r
    else (eRem ⟨r, mem_filter.mpr ⟨mem_univ r, hr⟩⟩).1
  have hg_inj : Function.Injective gFun := by
    intro r₁ r₂ heq
    dsimp only [gFun] at heq
    split_ifs at heq with hr₁ hr₂ hr₂
    · exact embedK.injective heq
    · exfalso
      have hmem := (eRem ⟨r₂, mem_filter.mpr ⟨mem_univ r₂, hr₂⟩⟩).2
      have hnotlt : ¬((eRem ⟨r₂, mem_filter.mpr ⟨mem_univ r₂, hr₂⟩⟩).1.1 < k) :=
        (mem_filter.mp hmem).2
      rw [← heq] at hnotlt
      exact hnotlt r₁.2
    · exfalso
      have hmem := (eRem ⟨r₁, mem_filter.mpr ⟨mem_univ r₁, hr₁⟩⟩).2
      have hnotlt : ¬((eRem ⟨r₁, mem_filter.mpr ⟨mem_univ r₁, hr₁⟩⟩).1.1 < k) :=
        (mem_filter.mp hmem).2
      rw [heq] at hnotlt
      exact hnotlt r₂.2
    · have hsub : (⟨r₁, mem_filter.mpr ⟨mem_univ r₁, hr₁⟩⟩ : sRem) =
          ⟨r₂, mem_filter.mpr ⟨mem_univ r₂, hr₂⟩⟩ :=
        eRem.injective (Subtype.ext heq)
      exact congr_arg Subtype.val hsub
  let g : Fin k ↪ Fin n := ⟨gFun, hg_inj⟩
  have hsub : univ.image g ⊆ I := by
    intro x hx
    rcases mem_image.mp hx with ⟨r, _, rfl⟩
    dsimp only [g, Function.Embedding.coeFn_mk, gFun]
    split_ifs with hr
    · exact hr
    · exact (mem_filter.mp (eRem ⟨r, mem_filter.mpr ⟨mem_univ r, hr⟩⟩).2).1
  have himg : univ.image g = I := by
    refine eq_of_subset_of_card_le hsub ?_
    rw [card_image_of_injective _ g.injective, card_fin, hI]
  refine ⟨g, himg, fun r hrk ↦ ?_⟩
  dsimp only [g, Function.Embedding.coeFn_mk, gFun] at hrk ⊢
  split_ifs at hrk ⊢ with hr
  · rfl
  · exfalso
    have hmem := (eRem ⟨r, mem_filter.mpr ⟨mem_univ r, hr⟩⟩).2
    exact (mem_filter.mp hmem).2 hrk

/-- The combined time-sharing placement condition implies the lower-triangular placement
condition (`Section 4.3.3`). -/
theorem timeSharing_lower_placement {n k : ℕ} {g : Fin k ↪ Fin n}
    (hg : ∀ r : Fin k, (g r).1 < k → (g r).1 = r.1) :
    ∀ r : Fin k, (g r).1 < k → r.1 ≤ (g r).1 :=
  fun r hr ↦ le_of_eq (hg r hr).symm

/-- The combined time-sharing placement condition implies the upper-triangular placement
condition (`Section 4.3.3`). -/
theorem timeSharing_upper_placement {n k : ℕ} {g : Fin k ↪ Fin n}
    (hg : ∀ r : Fin k, (g r).1 < k → (g r).1 = r.1) :
    ∀ r : Fin k, (g r).1 < k → (g r).1 ≤ r.1 :=
  fun r hr ↦ le_of_eq (hg r hr)

/-- Number of symbols downloaded from connected row `r` in Round 1 (lower-triangular part of
`C_DC^Φ` plus full row of `C_DC^Δ`): `(r + 1) + (d - k)` (`Section 4.3.3`). -/
def lowerTriangularRowBandwidth (k d : ℕ) (r : Fin k) : ℕ :=
  (r.1 + 1) + (d - k)

/-- Number of symbols downloaded from connected row `r` in Round 2 (upper-triangular part of
`C_DC^Φ` plus full row of `C_DC^Δ`): `(k - r) + (d - k)` (`Section 4.3.3`). -/
def upperTriangularRowBandwidth (k d : ℕ) (r : Fin k) : ℕ :=
  (k - r.1) + (d - k)

/-- Exact two-round bandwidth balance (`Section 4.3.3`): across one lower-triangular round and
one upper-triangular round, every connected node transmits `2 * d - k + 1` symbols in total
(`d - (k - 1)/2` per round on average). -/
theorem two_round_row_bandwidth_balanced {k d : ℕ} (hkd : k ≤ d) (r : Fin k) :
    lowerTriangularRowBandwidth k d r + upperTriangularRowBandwidth k d r = 2 * d - k + 1 := by
  unfold lowerTriangularRowBandwidth upperTriangularRowBandwidth
  omega

private theorem sum_fin_add_one (k : ℕ) :
    ∑ r : Fin k, (r.1 + 1) = (k + 1).choose 2 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.choose_succ_succ (m + 1) 1, Nat.choose_one_right, add_comm]

private theorem two_mul_choose_two_succ (k : ℕ) :
    2 * (k + 1).choose 2 = (k + 1) * k := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (k + 1)).two_dvd

/-- Total symbols downloaded across all `k` connected nodes in a lower-triangular round equals
`exactMBRMessageSize k d = choose (k + 1) 2 + k * (d - k)` (`Section 4.3.3`). -/
theorem sum_lowerTriangularRowBandwidth {k d : ℕ} (hkd : k ≤ d) :
    ∑ r : Fin k, lowerTriangularRowBandwidth k d r = exactMBRMessageSize k d := by
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2)
  rw [two_mul_exactMBRMessageSize hkd]
  have hsum : ∑ r : Fin k, lowerTriangularRowBandwidth k d r =
      (k + 1).choose 2 + k * (d - k) := by
    unfold lowerTriangularRowBandwidth
    rw [sum_add_distrib, sum_fin_add_one, sum_const, card_fin, smul_eq_mul]
  rw [hsum, Nat.mul_add, two_mul_choose_two_succ]
  have hd : 2 * d - k + 1 = (k + 1) + 2 * (d - k) := by omega
  rw [hd]
  ring

/-- Total symbols downloaded across all `k` connected nodes in an upper-triangular round equals
`exactMBRMessageSize k d = choose (k + 1) 2 + k * (d - k)` (`Section 4.3.3`). -/
theorem sum_upperTriangularRowBandwidth {k d : ℕ} (hkd : k ≤ d) :
    ∑ r : Fin k, upperTriangularRowBandwidth k d r = exactMBRMessageSize k d := by
  have hrev : ∑ r : Fin k, (k - r.1) = ∑ r : Fin k, (r.1 + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ k - i), Fin.sum_univ_eq_sum_range (fun i ↦ i + 1)]
    rw [← sum_range_reflect (fun i ↦ i + 1) k]
    refine sum_congr rfl fun i hi ↦ ?_
    have hik : i < k := mem_range.mp hi
    omega
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2)
  rw [two_mul_exactMBRMessageSize hkd]
  have hsum : ∑ r : Fin k, upperTriangularRowBandwidth k d r =
      (k + 1).choose 2 + k * (d - k) := by
    unfold upperTriangularRowBandwidth
    rw [sum_add_distrib, hrev, sum_fin_add_one, sum_const, card_fin, smul_eq_mul]
  rw [hsum, Nat.mul_add, two_mul_choose_two_succ]
  have hd : 2 * d - k + 1 = (k + 1) + 2 * (d - k) := by omega
  rw [hd]
  ring

end TimeSharing

end

end

end Papers.arxiv_1309_3752
