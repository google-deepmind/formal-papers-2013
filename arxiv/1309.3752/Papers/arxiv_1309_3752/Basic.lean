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

public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Regenerating Code Parameters and Product-Matrix Exact-MBR Framework

Formalizes the information-theoretic storage-bandwidth trade-off parameters at the Minimum
Bandwidth Regenerating (MBR) and Repair-by-Transfer (RBT) operating points, together with the
product-matrix Exact-MBR encoding, node-repairing, and full data reconstruction framework.

## Main declarations

- `Papers.arxiv_1309_3752.cutSetCapacity`: cut-set storage-bandwidth bound.
- `Papers.arxiv_1309_3752.exactMBRMessageSize`: message size `B = choose (k + 1) 2 + k * (d - k)`
  at the `β = 1` MBR operating point.
- `Papers.arxiv_1309_3752.rbtMessageSize`: message size `B = (n - 1) * k - choose k 2` at the
  `d = n - 1`, `β = 1` repair-by-transfer operating point.
- `Papers.arxiv_1309_3752.exactMBRMessageMatrix`: symmetric `d × d` message matrix `M`.
- `Papers.arxiv_1309_3752.IsExactMBREncodingMatrix`: rank conditions on `Ψ = [Φ Δ]`.
- `Papers.arxiv_1309_3752.exactMBRRepairRecover`: exact regeneration of a failed node from `d`
  helper nodes.
- `Papers.arxiv_1309_3752.exactMBRFullReconstruct`: exact recovery of `(S, T)` from `k` nodes.

## Source correspondence

- `arXiv:1309.3752v1`, Section 1.1 (Eqs. (1)–(4)) and Section 1.2 (Eq. (5)).
- `arXiv:1309.3752v1`, Section 2.2 (Eqs. (6)–(19)).
-/

namespace Papers.arxiv_1309_3752

open Matrix Finset

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd

public section

/-! ### Regenerating Code Parameters -/

/-- Cut-set upper bound `∑_{i=0}^{k-1} min(α, (d - i) * β)` on the reconstructible file size `B`
of an `(n, k, d, α, β)` regenerating code (Eq. (1)). -/
def cutSetCapacity (k d α β : ℕ) : ℕ :=
  ∑ i ∈ range k, min α ((d - i) * β)

/-- Per-node storage `α = B / k` at the Minimum Storage Regenerating (MSR) point
(Eq. (2)). -/
def msrNodeStorage (B k : ℕ) : ℕ := B / k

/-- Per-helper repair bandwidth `β = B / (k * (d - k + 1))` at the MSR point
(Eq. (2)). -/
def msrRepairBandwidth (B k d : ℕ) : ℕ := B / (k * (d - k + 1))

/-- Per-node storage `α = d * β` at the Minimum Bandwidth Regenerating (MBR) point
(Eq. (3)). -/
def mbrNodeStorage (d β : ℕ) : ℕ := d * β

/-- Reconstructible file size `B = k * (2 * d - k + 1) * β / 2` at the MBR point
(Eq. (3)). -/
def mbrExactMessageSize (k d β : ℕ) : ℕ := k * (2 * d - k + 1) * β / 2

/-- File size `B = choose (k + 1) 2 + k * (d - k)` at the `β = 1`, `α = d` Exact-MBR operating
point (Eq. (4)). -/
def exactMBRMessageSize (k d : ℕ) : ℕ := (k + 1).choose 2 + k * (d - k)

/-- File size `B = (n - 1) * k - choose k 2` at the `(n, k, d = n - 1)` repair-by-transfer
operating point with `α = d = n - 1` and `β = 1` (Eq. (5)). -/
def rbtMessageSize (n k : ℕ) : ℕ := (n - 1) * k - k.choose 2

theorem rbtMessageSize_def (n k : ℕ) : rbtMessageSize n k = (n - 1) * k - k.choose 2 := by
  unfold rbtMessageSize
  rfl

/-- Identity `2 * exactMBRMessageSize k d = k * (2 * d - k + 1)` for `k ≤ d`. -/
theorem two_mul_exactMBRMessageSize {k d : ℕ} (hkd : k ≤ d) :
    2 * exactMBRMessageSize k d = k * (2 * d - k + 1) := by
  unfold exactMBRMessageSize
  have h1 : 2 * (k + 1).choose 2 = (k + 1) * k := by
    simpa [Nat.add_sub_cancel] using two_mul_choose_two (k + 1)
  have h2 : 2 * d - k + 1 = (k + 1) + 2 * (d - k) := by omega
  rw [Nat.mul_add, h1, h2]
  ring

/-- Consistency of `mbrExactMessageSize k d 1` (Eq. (3)) with `exactMBRMessageSize k d`
(Eq. (4)) for `k ≤ d`. -/
theorem mbrExactMessageSize_one {k d : ℕ} (hkd : k ≤ d) :
    mbrExactMessageSize k d 1 = exactMBRMessageSize k d := by
  unfold mbrExactMessageSize
  rw [Nat.mul_one, ← two_mul_exactMBRMessageSize hkd]
  exact Nat.mul_div_right _ (by omega)

/-- The `β = 1`, `α = d` MBR operating point achieves equality in the cut-set bound
`cutSetCapacity k d d 1 = exactMBRMessageSize k d` (Eq. (1)). -/
theorem cutSetCapacity_mbr_one {k d : ℕ} (hkd : k ≤ d) :
    cutSetCapacity k d d 1 = exactMBRMessageSize k d := by
  unfold cutSetCapacity exactMBRMessageSize
  have hterm : ∀ i ∈ range k, min d ((d - i) * 1) = d - i := fun i _ ↦ by
    rw [Nat.mul_one]
    exact min_eq_right (Nat.sub_le d i)
  rw [sum_congr rfl hterm]
  have hdouble : ∀ m ≤ d, 2 * ∑ i ∈ range m, (d - i) = (m + 1) * m + 2 * (m * (d - m)) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, Nat.mul_add, ih (Nat.le_of_succ_le hm)]
      have hsub : d - m = (d - (m + 1)) + 1 := by omega
      have hmul : (m + 1) * (d - m) = m * (d - (m + 1)) + (d - (m + 1)) + (m + 1) := by
        rw [hsub]
        ring
      have hd2 : 2 * (d - m) = 2 * ((d - (m + 1)) + 1) := by rw [hsub]
      linarith
  have hchoose : 2 * (k + 1).choose 2 = (k + 1) * k := by
    simpa [Nat.add_sub_cancel] using two_mul_choose_two (k + 1)
  have hd : 2 * (range k).sum (HSub.hSub d) = (k + 1) * k + 2 * (k * (d - k)) := hdouble k hkd
  have hmuladd : 2 * ((k + 1).choose 2 + k * (d - k)) =
      2 * (k + 1).choose 2 + 2 * (k * (d - k)) := Nat.mul_add 2 _ _
  omega

/-- Specializing `exactMBRMessageSize k d` to `d = n - 1` yields the repair-by-transfer
message size `rbtMessageSize n k = (n - 1) * k - choose k 2` (Eq. (5)). -/
theorem rbtMessageSize_eq_exactMBRMessageSize {n k : ℕ} (hk : k ≤ n - 1) :
    rbtMessageSize n k = exactMBRMessageSize k (n - 1) := by
  unfold rbtMessageSize exactMBRMessageSize
  have h1 : 2 * (k + 1).choose 2 = (k + 1) * k := by
    simpa [Nat.add_sub_cancel] using two_mul_choose_two (k + 1)
  have h2 : 2 * k.choose 2 = k * (k - 1) := two_mul_choose_two k
  have h3 : k.choose 2 ≤ (n - 1) * k := by
    have : k * (k - 1) ≤ (n - 1) * k * 2 := by
      have : k - 1 ≤ n - 1 := le_trans (Nat.sub_le k 1) hk
      nlinarith
    omega
  have h4 : k * (k - 1) + 2 * k = (k + 1) * k := by
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring
  have h5 : k * (n - 1 - k) + k * k = (n - 1) * k := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hk, Nat.mul_comm]
  rw [Nat.sub_eq_iff_eq_add h3]
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2)
  have hmul : 2 * ((k + 1).choose 2 + k * (n - 1 - k) + k.choose 2) =
      2 * (k + 1).choose 2 + 2 * (k * (n - 1 - k)) + 2 * k.choose 2 := by ring
  rw [hmul, h1, h2]
  linarith

/-- At the Minimum Storage Regenerating (MSR) point (Eq. (2)), setting `B = k * α` with
`α = (d - k + 1) * β` (`0 < k`, `k ≤ d`) yields `msrNodeStorage B k = α`,
`msrRepairBandwidth B k d = β`, and equality in the cut-set bound `cutSetCapacity k d α β = B`. -/
theorem msr_parameters_cutSetCapacity {k d β : ℕ} (hk : 0 < k) (hkd : k ≤ d) :
    let α := (d - k + 1) * β
    let B := k * α
    msrNodeStorage B k = α ∧
    msrRepairBandwidth B k d = β ∧
    cutSetCapacity k d α β = B := by
  intro α B
  have hden : 0 < k * (d - k + 1) := Nat.mul_pos hk (by omega)
  refine ⟨Nat.mul_div_right _ hk, ?_, ?_⟩
  · unfold msrRepairBandwidth
    have hB : B = (k * (d - k + 1)) * β := by dsimp [B, α]; ring
    rw [hB, Nat.mul_div_right _ hden]
  · unfold cutSetCapacity
    have hterm : ∀ i ∈ range k, min α ((d - i) * β) = α := fun i hi ↦ by
      rw [mem_range] at hi
      refine min_eq_left (Nat.mul_le_mul_right β ?_)
      omega
    rw [sum_congr rfl hterm, sum_const, card_range, smul_eq_mul]

/-- For arbitrary per-helper repair bandwidth `β`, `α = mbrNodeStorage d β = d * β` achieves
equality in the cut-set bound `cutSetCapacity k d α β = mbrExactMessageSize k d β`
(Eq. (3)). -/
theorem cutSetCapacity_mbr {k d β : ℕ} (hkd : k ≤ d) :
    cutSetCapacity k d (mbrNodeStorage d β) β = mbrExactMessageSize k d β := by
  unfold cutSetCapacity mbrNodeStorage mbrExactMessageSize
  have hterm : ∀ i ∈ range k, min (d * β) ((d - i) * β) = (d - i) * β := fun i _ ↦
    min_eq_right (Nat.mul_le_mul_right β (Nat.sub_le d i))
  rw [sum_congr rfl hterm, ← sum_mul]
  have hsum : ∑ i ∈ range k, (d - i) = exactMBRMessageSize k d := by
    simpa [cutSetCapacity] using cutSetCapacity_mbr_one hkd
  rw [hsum, ← two_mul_exactMBRMessageSize hkd]
  have hmul : 2 * exactMBRMessageSize k d * β = 2 * (exactMBRMessageSize k d * β) := by ring
  rw [hmul, Nat.mul_div_right _ (by omega)]

/-! ### Product-Matrix Exact-MBR Framework -/

section ProductMatrix

variable {F : Type*} [Field F] {n k d : ℕ}

/-- Symmetric `d × d` message matrix `M = [[S, T], [Tᵀ, 0]]` indexed by `Fin k ⊕ Fin (d - k)`
(Eq. (8)). -/
def exactMBRMessageMatrix (S : Matrix (Fin k) (Fin k) F)
    (T : Matrix (Fin k) (Fin (d - k)) F) :
    Matrix (Fin k ⊕ Fin (d - k)) (Fin k ⊕ Fin (d - k)) F :=
  fromBlocks S T Tᵀ 0

/-- Symmetry of `exactMBRMessageMatrix S T` whenever `S` is symmetric. -/
theorem isSymm_exactMBRMessageMatrix {S : Matrix (Fin k) (Fin k) F}
    (hS : S.IsSymm) (T : Matrix (Fin k) (Fin (d - k)) F) :
    (exactMBRMessageMatrix S T).IsSymm := by
  unfold exactMBRMessageMatrix
  rw [Matrix.IsSymm, fromBlocks_transpose, transpose_transpose, transpose_zero, hS.eq]

/-- Product-matrix Exact-MBR encoding conditions on `Ψ = [Φ Δ]`: any `d` rows of `Ψ` are
linearly independent (invertible `d × d` row submatrix), and any `k` rows of `Φ` are linearly
independent (invertible `k × k` row submatrix) (Section 2.2). -/
def IsExactMBREncodingMatrix (Φ : Matrix (Fin n) (Fin k) F)
    (Δ : Matrix (Fin n) (Fin (d - k)) F) : Prop :=
  (∀ h : (Fin k ⊕ Fin (d - k)) ↪ Fin n, IsUnit ((fromCols Φ Δ).submatrix h id)) ∧
  (∀ g : Fin k ↪ Fin n, IsUnit (Φ.submatrix g id))

@[simp]
theorem isExactMBREncodingMatrix_iff (Φ : Matrix (Fin n) (Fin k) F)
    (Δ : Matrix (Fin n) (Fin (d - k)) F) :
    IsExactMBREncodingMatrix Φ Δ ↔
      (∀ h : (Fin k ⊕ Fin (d - k)) ↪ Fin n, IsUnit ((fromCols Φ Δ).submatrix h id)) ∧
      (∀ g : Fin k ↪ Fin n, IsUnit (Φ.submatrix g id)) := by
  unfold IsExactMBREncodingMatrix
  rfl

/-- Equivalence between `IsUnit M` and row linear independence for a square matrix over a field. -/
theorem isUnit_iff_linearIndependent_row {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι F) :
    IsUnit M ↔ LinearIndependent F M.row := by
  refine ⟨Matrix.linearIndependent_rows_of_isUnit, fun h ↦ ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  have hdetT : Mᵀ.det = 0 := by rwa [Matrix.det_transpose]
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  have hsum : ∑ i, v i • M.row i = 0 := by
    ext j
    have hj := congr_fun hv j
    simpa [mulVec, dotProduct, mul_comm] using hj
  exact hv0 (funext fun i ↦ Fintype.linearIndependent_iff.mp h v hsum i)

/-- Product-matrix Exact-MBR encoding `C = Ψ * M` where `Ψ = [Φ Δ]` (Eq. (6)). -/
def exactMBREncode (Φ : Matrix (Fin n) (Fin k) F) (Δ : Matrix (Fin n) (Fin (d - k)) F)
    (S : Matrix (Fin k) (Fin k) F) (T : Matrix (Fin k) (Fin (d - k)) F) :
    Matrix (Fin n) (Fin k ⊕ Fin (d - k)) F :=
  fromCols Φ Δ * exactMBRMessageMatrix S T

/-- Helper scalar symbols `υ_{h_j} = c_{h_j}ᵀ * ψ_f` transmitted by `d` helper nodes `h` to
repair failed node `f` (Eq. (10)). -/
def exactMBRRepairSymbols (C : Matrix (Fin n) (Fin k ⊕ Fin (d - k)) F)
    (Ψ : Matrix (Fin n) (Fin k ⊕ Fin (d - k)) F) (h : (Fin k ⊕ Fin (d - k)) ↪ Fin n)
    (f : Fin n) :
    Fin k ⊕ Fin (d - k) → F :=
  fun j ↦ ∑ l, C (h j) l * Ψ f l

/-- Exact node-repairing theorem (Eqs. (11)–(12)): when `S` is symmetric
and the `d × d` helper encoding matrix `Ψ_repair` is invertible, multiplying `Ψ_repair⁻¹` by
the helper responses `Υ_repair` recovers the failed node's row `c_f`. -/
theorem exactMBRRepairRecover {Φ : Matrix (Fin n) (Fin k) F}
    {Δ : Matrix (Fin n) (Fin (d - k)) F} {S : Matrix (Fin k) (Fin k) F}
    (hS : S.IsSymm) (T : Matrix (Fin k) (Fin (d - k)) F)
    (h : (Fin k ⊕ Fin (d - k)) ↪ Fin n)
    (hΨ : IsUnit ((fromCols Φ Δ).submatrix h id)) (f : Fin n) :
    ((fromCols Φ Δ).submatrix h id)⁻¹ *ᵥ
      exactMBRRepairSymbols (exactMBREncode Φ Δ S T) (fromCols Φ Δ) h f =
      exactMBREncode Φ Δ S T f := by
  set Ψ := fromCols Φ Δ
  set M := exactMBRMessageMatrix S T
  have hM : M.IsSymm := isSymm_exactMBRMessageMatrix hS T
  have hdet : IsUnit (Ψ.submatrix h id).det := (Matrix.isUnit_iff_isUnit_det _).mp hΨ
  have hvec : exactMBRRepairSymbols (Ψ * M) Ψ h f = (Ψ.submatrix h id) *ᵥ (M *ᵥ Ψ f) := by
    ext j
    simp only [exactMBRRepairSymbols, mulVec, dotProduct, Matrix.mul_apply, submatrix_apply,
      id_eq]
    calc
      ∑ l, (∑ m, Ψ (h j) m * M m l) * Ψ f l
          = ∑ l, ∑ m, Ψ (h j) m * (M m l * Ψ f l) := by
            refine sum_congr rfl fun l _ ↦ ?_
            rw [sum_mul]
            refine sum_congr rfl fun m _ ↦ mul_assoc _ _ _
      _ = ∑ m, Ψ (h j) m * ∑ l, M m l * Ψ f l := by
            rw [sum_comm]
            refine sum_congr rfl fun m _ ↦ by rw [mul_sum]
  rw [exactMBREncode, hvec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mulVec]
  ext l
  simp only [mulVec, dotProduct, Matrix.mul_apply]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [mul_comm (Ψ f m), hM.apply m l]

/-- Block decomposition `C_DC = [Φ_DC * S + Δ_DC * Tᵀ, Φ_DC * T]` of the `k` rows accessed by
a data collector (Eq. (15)). -/
theorem exactMBREncode_submatrix_eq (Φ : Matrix (Fin n) (Fin k) F)
    (Δ : Matrix (Fin n) (Fin (d - k)) F) (S : Matrix (Fin k) (Fin k) F)
    (T : Matrix (Fin k) (Fin (d - k)) F) (g : Fin k ↪ Fin n) :
    (exactMBREncode Φ Δ S T).submatrix g id =
      fromCols (Φ.submatrix g id * S + Δ.submatrix g id * Tᵀ) (Φ.submatrix g id * T) := by
  ext i j
  rcases j with j | j <;>
    simp [exactMBREncode, exactMBRMessageMatrix, Matrix.mul_apply, fromBlocks]

/-- Full-downloading data reconstruction theorem (Eqs. (16)–(17)): when `Φ_DC` is
invertible, `T = Φ_DC⁻¹ * C_DC^Δ` and `S = Φ_DC⁻¹ * (C_DC^Φ - Δ_DC * Tᵀ)`. -/
theorem exactMBRFullReconstruct (Φ : Matrix (Fin n) (Fin k) F)
    (Δ : Matrix (Fin n) (Fin (d - k)) F) (S : Matrix (Fin k) (Fin k) F)
    (T : Matrix (Fin k) (Fin (d - k)) F) (g : Fin k ↪ Fin n)
    (hΦ : IsUnit (Φ.submatrix g id)) :
    let C_DC := (exactMBREncode Φ Δ S T).submatrix g id
    let T_rec := (Φ.submatrix g id)⁻¹ * C_DC.submatrix id Sum.inr
    let S_rec := (Φ.submatrix g id)⁻¹ *
      (C_DC.submatrix id Sum.inl - Δ.submatrix g id * T_recᵀ)
    T_rec = T ∧ S_rec = S := by
  intro C_DC T_rec S_rec
  have hdet : IsUnit (Φ.submatrix g id).det := (Matrix.isUnit_iff_isUnit_det _).mp hΦ
  have hsub : C_DC =
      fromCols (Φ.submatrix g id * S + Δ.submatrix g id * Tᵀ) (Φ.submatrix g id * T) :=
    exactMBREncode_submatrix_eq Φ Δ S T g
  have hR : C_DC.submatrix id Sum.inr = Φ.submatrix g id * T := by
    ext i j
    simp [hsub]
  have hL : C_DC.submatrix id Sum.inl = Φ.submatrix g id * S + Δ.submatrix g id * Tᵀ := by
    ext i j
    simp [hsub]
  have hT : T_rec = T := by
    change (Φ.submatrix g id)⁻¹ * C_DC.submatrix id Sum.inr = T
    rw [hR, Matrix.nonsing_inv_mul_cancel_left (A := Φ.submatrix g id) T hdet]
  refine ⟨hT, ?_⟩
  change (Φ.submatrix g id)⁻¹ * (C_DC.submatrix id Sum.inl - Δ.submatrix g id * T_recᵀ) = S
  rw [hT, hL, add_sub_cancel_right,
    Matrix.nonsing_inv_mul_cancel_left (A := Φ.submatrix g id) S hdet]

end ProductMatrix

end

end Papers.arxiv_1309_3752
