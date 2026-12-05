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

public import PaperLib.LinearAlgebra.Determinant.Cauchy
public import Papers.arxiv_1309_3752.Basic
public import Papers.arxiv_1309_3752.RepairByTransfer

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Systematic Repair-by-Transfer Codes and Balanced Partial Downloading

Formalizes the systematic `(n, k, d = n - 1)` repair-by-transfer (RBT) code construction via
message-symbol remapping and the balanced partial downloading scheme with decision criterion
`D(j, l)` that achieves exact `B = (n - 1) * k - choose k 2` download bandwidth with balanced
per-node transmission loads.

## Main declarations

- `Papers.arxiv_1309_3752.sysRBTLeftEncoding` and
  `Papers.arxiv_1309_3752.sysRBTEncodingMatrix`: systematic RBT encoding matrix
  `Ψ̂ = [[I_k, 0], [Φ̌, I_{n-k}]]` (Eq. (31)).
- `Papers.arxiv_1309_3752.isUnit_sysRBTEncodingMatrix`: unconditional invertibility of
  `sysRBTEncodingMatrix Φ_check` for any `Φ_check`.
- `Papers.arxiv_1309_3752.isRBTEncodingMatrix_sysRBT_of_systematicRS` and
  `Papers.arxiv_1309_3752.isRBTEncodingMatrix_sysRBT_cauchy`: linear independence of every `k`
  rows for systematic RS and Cauchy parity matrices.
- `Papers.arxiv_1309_3752.rbtCongruence_sysRBT`: systematic codeword block decomposition
  `Ĉ = [[U_L, U_R], [-U_Rᵀ, V]]` under `S = U_L`, `T = U_R - U_L * Φ̌ᵀ`.
- `Papers.arxiv_1309_3752.rbtDecision`: balanced decision criterion
  `D(j, l) = if Even (j + l) then min j l else max j l` (Eq. (32)).
- `Papers.arxiv_1309_3752.rbtPartialReconstructFragment_eq`: lossless zero-arithmetic
  reconstruction of all `k` full node fragments from partially downloaded symbols.
- `Papers.arxiv_1309_3752.card_rbtPartialTransmit_eq`: exact total downloaded symbol count
  `(n - 1) * k - choose k 2`.
- `Papers.arxiv_1309_3752.card_decisionOmitPartners_of_odd`,
  `Papers.arxiv_1309_3752.card_decisionOmitPartners_of_even_even`, and
  `Papers.arxiv_1309_3752.card_decisionOmitPartners_of_even_odd`: exact balanced per-node
  omission counts `(k - 1) / 2`, `k / 2`, and `k / 2 - 1`.

## Source correspondence

- `arXiv:1309.3752v1`, Section 3.3 (Eq. (31)).
- `arXiv:1309.3752v1`, Section 3.4 (Eq. (32), Figure 2).
-/

namespace Papers.arxiv_1309_3752

open Matrix Finset

private def rectCauchySubMatrix {K : Type*} [Field K] {m k : ℕ}
    (x : Fin m → K) (y : Fin k → K) : Matrix (Fin m) (Fin k) K :=
  Matrix.of fun i j ↦ (x i - y j)⁻¹

private lemma cauchySys_submatrix_det_ne_zero {F : Type*} [Field F] :
    ∀ {k m : ℕ} {x : Fin m → F} {y : Fin k → F},
      Function.Injective x → Function.Injective y → (∀ i j, x i ≠ y j) →
      ∀ g : Fin k ↪ Fin k ⊕ Fin m,
        ((fromRows (1 : Matrix (Fin k) (Fin k) F) (rectCauchySubMatrix x y)).submatrix
          g id).det ≠ 0
  | 0, _, _, _, _, _, _, _ => by
    simp
  | k + 1, m, x, y, hx, hy, hxy, g => by
    set M :=
      (fromRows (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) F)
        (rectCauchySubMatrix x y)).submatrix g id
    by_cases htop : ∃ (r₀ : Fin (k + 1)) (c₀ : Fin (k + 1)), g r₀ = Sum.inl c₀
    · obtain ⟨r₀, c₀, hr₀⟩ := htop
      rw [Matrix.det_succ_row M r₀]
      have hrow : ∀ j : Fin (k + 1), M r₀ j = if j = c₀ then 1 else 0 := by
        intro j
        simp only [M, submatrix_apply, id_eq, hr₀, fromRows_apply_inl, Matrix.one_apply]
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd h1.symm h2
        · exact absurd h2.symm h1
        · rfl
      rw [Finset.sum_eq_single c₀]
      · simp only [hrow c₀, ↓reduceIte, mul_one]
        have hne_sign : ((-1 : F) ^ (r₀.1 + c₀.1)) ≠ 0 := pow_ne_zero _ (by norm_num)
        refine mul_ne_zero hne_sign ?_
        have hlift : ∀ a : Fin k, ∃ z : Fin k ⊕ Fin m,
            g (r₀.succAbove a) = Sum.map c₀.succAbove id z := by
          intro a
          have hne_r : g (r₀.succAbove a) ≠ Sum.inl c₀ := by
            rw [← hr₀]
            exact g.injective.ne (r₀.succAbove_ne a)
          rcases hga : g (r₀.succAbove a) with c | i
          · have hc : c ≠ c₀ := fun h ↦ hne_r (h ▸ hga)
            obtain ⟨c', rfl⟩ := Fin.exists_succAbove_eq hc
            exact ⟨Sum.inl c', rfl⟩
          · exact ⟨Sum.inr i, rfl⟩
        choose g_fun hg_fun using hlift
        have hg_inj : Function.Injective g_fun := by
          intro a₁ a₂ ha
          have hmap : Sum.map c₀.succAbove id (g_fun a₁) = Sum.map c₀.succAbove id (g_fun a₂) :=
            congrArg (Sum.map c₀.succAbove id) ha
          rw [← hg_fun a₁, ← hg_fun a₂] at hmap
          exact Fin.succAbove_right_injective (g.injective hmap)
        let g' : Fin k ↪ Fin k ⊕ Fin m := ⟨g_fun, hg_inj⟩
        have hminor : M.submatrix r₀.succAbove c₀.succAbove =
            (fromRows (1 : Matrix (Fin k) (Fin k) F)
              (rectCauchySubMatrix x (y ∘ c₀.succAbove))).submatrix g' id := by
          ext a b
          simp only [M, submatrix_apply, id_eq, hg_fun a, g', Function.Embedding.coeFn_mk]
          rcases g_fun a with c' | i
          · simp [Matrix.one_apply, Fin.succAbove_right_injective.eq_iff]
          · simp [rectCauchySubMatrix]
        rw [hminor]
        exact cauchySys_submatrix_det_ne_zero hx (hy.comp Fin.succAbove_right_injective)
          (fun i j ↦ hxy i (c₀.succAbove j)) g'
      · intro j _ hj
        simp [hrow j, hj]
      · intro hnot
        exact absurd (mem_univ c₀) hnot
    · push Not at htop
      have hbot : ∀ r : Fin (k + 1), ∃ i : Fin m, g r = Sum.inr i := by
        intro r
        rcases hgr : g r with c | i
        · exact absurd hgr (htop r c)
        · exact ⟨i, rfl⟩
      choose f hf using hbot
      have hf_inj : Function.Injective f := by
        intro r₁ r₂ hr
        have h1 : Sum.inr (f r₁) = (Sum.inr (f r₂) : Fin (k + 1) ⊕ Fin m) :=
          congrArg Sum.inr hr
        rw [← hf r₁, ← hf r₂] at h1
        exact g.injective h1
      have hsub : M = Matrix.cauchySubMatrix (x ∘ f) y := by
        ext r j
        simp [M, hf r, rectCauchySubMatrix, Matrix.cauchySubMatrix_apply]
      rw [hsub]
      exact Matrix.det_cauchySubMatrix_ne_zero (fun r j ↦ sub_ne_zero.mpr (hxy (f r) j))
        (hx.comp hf_inj) hy

public section

/-! ### Systematic Version of Repair-by-Transfer Codes (Section 3.3) -/

/-- Left encoding matrix `Φ̂ = [I_k; Φ̌]` of a systematic RBT code (Eq. (31)). -/
def sysRBTLeftEncoding {F : Type*} [Zero F] [One F] {n k : ℕ}
    (Φ_check : Matrix (Fin (n - k)) (Fin k) F) :
    Matrix (Fin k ⊕ Fin (n - k)) (Fin k) F :=
  fromRows (1 : Matrix (Fin k) (Fin k) F) Φ_check

@[simp]
theorem sysRBTLeftEncoding_inl {F : Type*} [Zero F] [One F] {n k : ℕ}
    (Φ_check : Matrix (Fin (n - k)) (Fin k) F) (i j : Fin k) :
    sysRBTLeftEncoding Φ_check (Sum.inl i) j = (1 : Matrix (Fin k) (Fin k) F) i j := by
  unfold sysRBTLeftEncoding
  simp

@[simp]
theorem sysRBTLeftEncoding_inr {F : Type*} [Zero F] [One F] {n k : ℕ}
    (Φ_check : Matrix (Fin (n - k)) (Fin k) F) (i : Fin (n - k)) (j : Fin k) :
    sysRBTLeftEncoding Φ_check (Sum.inr i) j = Φ_check i j := by
  unfold sysRBTLeftEncoding
  simp

/-- Full systematic RBT encoding matrix `Ψ̂ = [[I_k, 0], [Φ̌, I_{n-k}]]` (Section 3.3). -/
def sysRBTEncodingMatrix {F : Type*} [Zero F] [One F] {n k : ℕ}
    (Φ_check : Matrix (Fin (n - k)) (Fin k) F) :
    Matrix (Fin k ⊕ Fin (n - k)) (Fin k ⊕ Fin (n - k)) F :=
  rbtEncodingMatrix (sysRBTLeftEncoding Φ_check)

/-- `sysRBTEncodingMatrix Φ_check` is unconditionally invertible for any parity matrix
`Φ_check` over any commutative ring. -/
theorem isUnit_sysRBTEncodingMatrix {F : Type*} [CommRing F] {n k : ℕ}
    (Φ_check : Matrix (Fin (n - k)) (Fin k) F) :
    IsUnit (sysRBTEncodingMatrix Φ_check) := by
  refine isUnit_rbtEncodingMatrix ?_
  have htop : (sysRBTLeftEncoding Φ_check).submatrix Sum.inl id =
      (1 : Matrix (Fin k) (Fin k) F) := by
    ext i j
    simp
  rw [htop]
  exact isUnit_one

/-- Converting any RBT left encoding matrix `V` (whose `k × k` row submatrices are all
invertible, e.g. Vandermonde or extended Vandermonde) into systematic form `V * V_top⁻¹` yields
a valid systematic RBT encoding matrix where any `k` rows are linearly independent. -/
theorem isRBTEncodingMatrix_sysRBT_of_systematicRS {F : Type*} [Field F] {n k : ℕ}
    {V : Matrix (Fin k ⊕ Fin (n - k)) (Fin k) F}
    (hV : ∀ g : Fin k ↪ Fin k ⊕ Fin (n - k), IsUnit (V.submatrix g id)) :
    let Φ_check := V.submatrix Sum.inr id * (V.submatrix Sum.inl id)⁻¹
    sysRBTLeftEncoding Φ_check = V * (V.submatrix Sum.inl id)⁻¹ ∧
    IsRBTEncodingMatrix (sysRBTLeftEncoding Φ_check) := by
  intro Φ_check
  have htop_unit : IsUnit (V.submatrix Sum.inl id) := hV Function.Embedding.inl
  have htop_det : IsUnit (V.submatrix Sum.inl id).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp htop_unit
  have heq : sysRBTLeftEncoding Φ_check = V * (V.submatrix Sum.inl id)⁻¹ := by
    ext i j
    rcases i with i | i
    · have h1 : (V * (V.submatrix Sum.inl id)⁻¹).submatrix Sum.inl id =
          (V.submatrix Sum.inl id) * (V.submatrix Sum.inl id)⁻¹ := by
        ext r c
        simp [Matrix.mul_apply]
      rw [Matrix.mul_nonsing_inv _ htop_det] at h1
      exact congrFun (congrFun h1.symm i) j
    · simp [Φ_check, Matrix.mul_apply]
  refine ⟨heq, isRBTEncodingMatrix_of_submatrix_isUnit fun g ↦ ?_⟩
  rw [heq]
  have hsub : (V * (V.submatrix Sum.inl id)⁻¹).submatrix g id =
      (V.submatrix g id) * (V.submatrix Sum.inl id)⁻¹ := by
    ext r c
    simp [Matrix.mul_apply]
  rw [hsub]
  exact (hV g).mul (Matrix.isUnit_nonsing_inv_iff.mpr htop_unit)

/-- Any Cauchy parity matrix `Φ̌_{i,j} = (x_i - y_j)⁻¹` with disjoint injective node sets
`x`, `y` makes every `k` rows of `sysRBTLeftEncoding Φ̌` linearly independent. -/
theorem isRBTEncodingMatrix_sysRBT_cauchy {F : Type*} [Field F] {n k : ℕ}
    {x : Fin (n - k) → F} {y : Fin k → F}
    (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j) :
    IsRBTEncodingMatrix (sysRBTLeftEncoding (Matrix.of fun i j ↦ (x i - y j)⁻¹)) := by
  refine isRBTEncodingMatrix_of_submatrix_isUnit fun g ↦ ?_
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact cauchySys_submatrix_det_ne_zero hx hy hxy g

/-- Remapped right message block `T = U_R - U_L * Φ̌ᵀ` achieving systematic placement of
`[U_L, U_R]` in the first `k` rows (Section 3.3). -/
def sysRBTRemappedT {F : Type*} [CommRing F] {n k : ℕ}
    (Φ_check : Matrix (Fin (n - k)) (Fin k) F)
    (U_L : Matrix (Fin k) (Fin k) F) (U_R : Matrix (Fin k) (Fin (n - k)) F) :
    Matrix (Fin k) (Fin (n - k)) F :=
  U_R - U_L * Φ_checkᵀ

/-- Bottom-right `(n - k) × (n - k)` block `V = Φ̌ * U_R - U_Rᵀ * Φ̌ᵀ - Φ̌ * U_L * Φ̌ᵀ` of the
systematic RBT codeword matrix (Section 3.3). -/
def sysRBTBottomRight {F : Type*} [CommRing F] {n k : ℕ}
    (Φ_check : Matrix (Fin (n - k)) (Fin k) F)
    (U_L : Matrix (Fin k) (Fin k) F) (U_R : Matrix (Fin k) (Fin (n - k)) F) :
    Matrix (Fin (n - k)) (Fin (n - k)) F :=
  Φ_check * U_R - U_Rᵀ * Φ_checkᵀ - Φ_check * U_L * Φ_checkᵀ

/-- Exact systematic RBT congruence identity (Section 3.3, line 326): setting `S = U_L` and
`T = U_R - U_L * Φ̌ᵀ` produces `Ĉ = [[U_L, U_R], [-U_Rᵀ, V]]`. -/
theorem rbtCongruence_sysRBT {F : Type*} [CommRing F] {n k : ℕ}
    (Φ_check : Matrix (Fin (n - k)) (Fin k) F)
    {U_L : Matrix (Fin k) (Fin k) F} (hUL : IsSkewSymmetricZeroDiag U_L)
    (U_R : Matrix (Fin k) (Fin (n - k)) F) :
    rbtCongruence (sysRBTLeftEncoding Φ_check) U_L (sysRBTRemappedT Φ_check U_L U_R) =
      fromBlocks U_L U_R (-U_Rᵀ) (sysRBTBottomRight Φ_check U_L U_R) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp [rbtCongruence_def, rbtEncodingMatrix_eq_fromBlocks, sysRBTLeftEncoding,
      Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  · simp [rbtCongruence_def, rbtEncodingMatrix_eq_fromBlocks,
      sysRBTLeftEncoding, sysRBTRemappedT, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.one_apply]
  · suffices ∑ x : Fin k, Φ_check i x * U_L x j +
        (∑ x : Fin k, U_L j x * Φ_check i x - U_R j i) = -U_R j i by
      simpa [rbtCongruence_def, rbtEncodingMatrix_eq_fromBlocks,
        sysRBTLeftEncoding, sysRBTRemappedT, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.one_apply]
    have hsum : ∑ x : Fin k, Φ_check i x * U_L x j =
        ∑ x : Fin k, -(U_L j x * Φ_check i x) :=
      sum_congr rfl fun x _ ↦ by rw [hUL.apply_symm x j]; ring
    rw [hsum, Finset.sum_neg_distrib]
    ring
  · suffices
        ∑ a : Fin k,
            (∑ b : Fin k, Φ_check i b * U_L b a +
              (∑ b : Fin k, U_L a b * Φ_check i b - U_R a i)) * Φ_check j a +
          ∑ x : Fin k, Φ_check i x * (U_R x j - ∑ c : Fin k, U_L x c * Φ_check j c) =
        ∑ b : Fin k, Φ_check i b * U_R b j - ∑ a : Fin k, U_R a i * Φ_check j a -
          ∑ c : Fin k, (∑ b : Fin k, Φ_check i b * U_L b c) * Φ_check j c by
      simpa [rbtCongruence_def, rbtEncodingMatrix_eq_fromBlocks,
        sysRBTLeftEncoding, sysRBTRemappedT, sysRBTBottomRight, Matrix.mul_apply,
        Fintype.sum_sum_type, Matrix.one_apply]
    have hcancel :
        (∑ a : Fin k, (∑ b : Fin k, Φ_check i b * U_L b a) * Φ_check j a) +
          (∑ a : Fin k, (∑ b : Fin k, U_L a b * Φ_check i b) * Φ_check j a) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [← add_mul, ← Finset.sum_add_distrib]
      have hinner : ∑ b : Fin k, (Φ_check i b * U_L b a + U_L a b * Φ_check i b) = 0 := by
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [hUL.apply_symm b a]
        ring
      rw [hinner, zero_mul]
    have hquad :
        ∑ b : Fin k, Φ_check i b * ∑ c : Fin k, U_L b c * Φ_check j c =
          ∑ c : Fin k, (∑ b : Fin k, Φ_check i b * U_L b c) * Φ_check j c := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ (mul_assoc _ _ _).symm
    simp only [add_mul, sub_mul, mul_sub, sum_add_distrib, sum_sub_distrib]
    rw [← add_sub_assoc, ← add_sub_assoc, hcancel, hquad]
    ring

/-- The bottom-right block `V = Φ̌ * U_R - U_Rᵀ * Φ̌ᵀ - Φ̌ * U_L * Φ̌ᵀ` is skew-symmetric with
zero diagonal whenever `U_L` is (Section 3.3). -/
theorem isSkewSymmetricZeroDiag_sysRBTBottomRight {F : Type*} [CommRing F] {n k : ℕ}
    (Φ_check : Matrix (Fin (n - k)) (Fin k) F)
    {U_L : Matrix (Fin k) (Fin k) F} (hUL : IsSkewSymmetricZeroDiag U_L)
    (U_R : Matrix (Fin k) (Fin (n - k)) F) :
    IsSkewSymmetricZeroDiag (sysRBTBottomRight Φ_check U_L U_R) := by
  have hcong : IsSkewSymmetricZeroDiag
      (rbtCongruence (sysRBTLeftEncoding Φ_check) U_L (sysRBTRemappedT Φ_check U_L U_R)) :=
    isSkewSymmetricZeroDiag_rbtCongruence _ hUL _
  rw [rbtCongruence_sysRBT Φ_check hUL U_R] at hcong
  exact hcong.submatrix Sum.inr

/-! ### Balanced Partial Downloading Scheme (Section 3.4) -/

/-- Balanced decision criterion `D(j, l)` (Eq. (32)): returns `min j l` when
`j + l` is even and `max j l` when `j + l` is odd, selecting which of two connected nodes omits
their shared symbol. -/
def rbtDecision (j l : ℕ) : ℕ :=
  if Even (j + l) then min j l else max j l

theorem rbtDecision_comm (j l : ℕ) : rbtDecision j l = rbtDecision l j := by
  simp only [rbtDecision, add_comm j l, min_comm j l, max_comm j l]

theorem rbtDecision_mem_pair (j l : ℕ) : rbtDecision j l ∈ ({j, l} : Set ℕ) := by
  simp only [rbtDecision, Set.mem_insert_iff, Set.mem_singleton_iff]
  split_ifs <;> [exact min_choice j l; exact max_choice j l]

/-- For distinct `j ≠ l`, `D(j, l)` selects `j` if and only if `D(l, j)` does not select `l`. -/
theorem eq_rbtDecision_iff_not_eq {j l : ℕ} (hjl : j ≠ l) :
    (j = rbtDecision j l) ↔ ¬ (l = rbtDecision l j) := by
  rcases rbtDecision_mem_pair j l with h1 | h2
  · have h1' : rbtDecision l j = j := by rw [rbtDecision_comm, h1]
    rw [h1, h1']
    exact ⟨fun _ ↦ hjl.symm, fun _ ↦ rfl⟩
  · have h2' : rbtDecision l j = l := by rw [rbtDecision_comm, h2]
    rw [h2, h2']
    exact ⟨fun h ↦ absurd h hjl, fun h ↦ absurd rfl h⟩

/-- Predicate characterizing the coordinates `coord` transmitted by the `j`-th connected node
`g j` under the balanced partial downloading policy (Eq. (32)): node `g j` omits
`coord` precisely when `coord = g m` for some other connected node `m ≠ j` with
`j + 1 = D(j + 1, m + 1)`. -/
def rbtPartialTransmitPred {n k : ℕ} (g : Fin k ↪ Fin n) (j : Fin k)
    (coord : { c : Fin n // c ≠ g j }) : Prop :=
  ¬ ∃ m : Fin k, m ≠ j ∧ g m = coord.1 ∧ j.1 + 1 = rbtDecision (j.1 + 1) (m.1 + 1)

theorem rbtPartialTransmitPred_def {n k : ℕ} (g : Fin k ↪ Fin n) (j : Fin k)
    (coord : { c : Fin n // c ≠ g j }) :
    rbtPartialTransmitPred g j coord =
      ¬ ∃ m : Fin k, m ≠ j ∧ g m = coord.1 ∧ j.1 + 1 = rbtDecision (j.1 + 1) (m.1 + 1) := by
  unfold rbtPartialTransmitPred
  rfl

instance decidablePred_rbtPartialTransmitPred {n k : ℕ} (g : Fin k ↪ Fin n) (j : Fin k) :
    DecidablePred (rbtPartialTransmitPred g j) := fun coord ↦ by
  rw [rbtPartialTransmitPred_def]
  infer_instance

/-- Partially transmitted symbol vector from the `j`-th connected node `g j`. -/
def rbtPartialTransmit {F : Type*} {n k : ℕ} (g : Fin k ↪ Fin n)
    (frags : ∀ j : Fin k, { c : Fin n // c ≠ g j } → F) (j : Fin k) :
    { coord : { c : Fin n // c ≠ g j } // rbtPartialTransmitPred g j coord } → F :=
  fun x ↦ frags j x.1

/-- Zero-arithmetic reconstruction of all `k` full node fragments from the partially
downloaded symbols: each omitted symbol `Č[g j, g m]` is read directly from `Č[g m, g j]`
transmitted by node `g m`. -/
noncomputable def rbtPartialReconstructFragment {F : Type*} {n k : ℕ} (g : Fin k ↪ Fin n)
    (partialFrags : ∀ j : Fin k,
      { coord : { c : Fin n // c ≠ g j } // rbtPartialTransmitPred g j coord } → F)
    (j : Fin k) (coord : { c : Fin n // c ≠ g j }) : F :=
  if h : rbtPartialTransmitPred g j coord then
    partialFrags j ⟨coord, h⟩
  else
    have hex : ∃ m : Fin k, m ≠ j ∧ g m = coord.1 ∧
        j.1 + 1 = rbtDecision (j.1 + 1) (m.1 + 1) := by
      rw [rbtPartialTransmitPred] at h
      exact not_not.mp h
    let m := Classical.choose hex
    have hm : m ≠ j ∧ g m = coord.1 ∧ j.1 + 1 = rbtDecision (j.1 + 1) (m.1 + 1) :=
      Classical.choose_spec hex
    have hne : g j ≠ g m := fun heq ↦ hm.1 (g.injective heq.symm)
    have hpred : rbtPartialTransmitPred g m ⟨g j, hne⟩ := by
      rintro ⟨m', _, hgm', hdec'⟩
      have hm'j : m' = j := g.injective hgm'
      rw [hm'j] at hdec'
      have hneq : j.1 + 1 ≠ m.1 + 1 := fun h1 ↦ hm.1 (Fin.ext (by omega))
      exact ((eq_rbtDecision_iff_not_eq hneq).mp hm.2.2) hdec'
    partialFrags m ⟨⟨g j, hne⟩, hpred⟩

/-- Exact lossless reconstruction of all `k` full node fragments from the partially transmitted
symbols whenever `Č` is symmetric, using zero field arithmetic. -/
theorem rbtPartialReconstructFragment_eq {F : Type*} {n k : ℕ}
    {C_check : Matrix (Fin n) (Fin n) F} (hC : C_check.IsSymm) (g : Fin k ↪ Fin n) :
    let partialFrags := fun j ↦ rbtPartialTransmit g (fun r ↦ rbtNodeFragment C_check (g r)) j
    ∀ j : Fin k,
      rbtPartialReconstructFragment g partialFrags j = rbtNodeFragment C_check (g j) := by
  intro partialFrags j
  ext coord
  unfold rbtPartialReconstructFragment partialFrags rbtPartialTransmit
  split_ifs with h
  · rfl
  · simp only [rbtNodeFragment_apply]
    set hex : ∃ m : Fin k, m ≠ j ∧ g m = coord.1 ∧
        j.1 + 1 = rbtDecision (j.1 + 1) (m.1 + 1) := by
      rw [rbtPartialTransmitPred] at h
      exact not_not.mp h
    set m := Classical.choose hex
    have hm := Classical.choose_spec hex
    rw [← hm.2.1, hC.apply (g m) (g j)]

/-- Set of partner indices `m ≠ j` in `{0, ..., k - 1}` whose shared symbol with node `j` is
omitted by node `j` under `D(j + 1, m + 1)`. -/
def decisionOmitPartners (k : ℕ) (j : Fin k) : Finset (Fin k) :=
  univ.filter fun m ↦ m ≠ j ∧ j.1 + 1 = rbtDecision (j.1 + 1) (m.1 + 1)

/-- The number of symbols omitted by the `j`-th connected node equals
`(decisionOmitPartners k j).card`. -/
theorem card_not_rbtPartialTransmitPred {n k : ℕ} (g : Fin k ↪ Fin n) (j : Fin k) :
    (univ.filter fun coord : { c : Fin n // c ≠ g j } ↦
      ¬ rbtPartialTransmitPred g j coord).card = (decisionOmitPartners k j).card := by
  symm
  refine Finset.card_bij
    (s := decisionOmitPartners k j)
    (t := univ.filter fun coord : { c : Fin n // c ≠ g j } ↦ ¬ rbtPartialTransmitPred g j coord)
    (fun (m : Fin k) (hm : m ∈ decisionOmitPartners k j) ↦
      (⟨g m, fun h ↦ by
        simp only [decisionOmitPartners, Finset.mem_filter, mem_univ, true_and] at hm
        exact hm.1 (g.injective h)⟩ : { c : Fin n // c ≠ g j })) ?_ ?_ ?_
  · intro m hm
    simp only [decisionOmitPartners, Finset.mem_filter, mem_univ, true_and] at hm
    simp only [Finset.mem_filter, mem_univ, true_and, rbtPartialTransmitPred, not_not]
    exact ⟨m, hm.1, rfl, hm.2⟩
  · intro m₁ _ m₂ _ h
    exact g.injective (Subtype.ext_iff.mp h)
  · intro coord hcoord
    simp only [Finset.mem_filter, mem_univ, true_and, rbtPartialTransmitPred, not_not] at hcoord
    obtain ⟨m, hmj, hgm, hdec⟩ := hcoord
    refine ⟨m, ?_, Subtype.ext hgm⟩
    simp only [decisionOmitPartners, Finset.mem_filter, mem_univ, true_and]
    exact ⟨hmj, hdec⟩

private lemma filter_card_add_not_card {α : Type*} (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x ↦ ¬ p x).card = s.card := by
  classical
  rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_left.mpr fun x h1 h2 ↦ by
        have hp1 := (Finset.mem_filter.mp h1).2
        have hp2 := (Finset.mem_filter.mp h2).2
        exact hp2 hp1)]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  by_cases hp : p x <;> simp [hp]

/-- Across all `k` connected nodes, the total number of omitted symbols is `choose k 2`. -/
theorem sum_card_decisionOmitPartners (k : ℕ) :
    ∑ j : Fin k, (decisionOmitPartners k j).card = k.choose 2 := by
  have hsum : ∑ j : Fin k, (decisionOmitPartners k j).card =
      ((univ : Finset (Fin k)).offDiag.filter
        fun p : Fin k × Fin k ↦ p.1.1 + 1 = rbtDecision (p.1.1 + 1) (p.2.1 + 1)).card := by
    have h1 : ∑ j : Fin k, (decisionOmitPartners k j).card =
        ∑ j : Fin k, ∑ m : Fin k,
          if m ≠ j ∧ j.1 + 1 = rbtDecision (j.1 + 1) (m.1 + 1) then 1 else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [decisionOmitPartners]
    have h2 :
        ((univ : Finset (Fin k)).offDiag.filter
          fun p : Fin k × Fin k ↦ p.1.1 + 1 = rbtDecision (p.1.1 + 1) (p.2.1 + 1)).card =
        ∑ p : Fin k × Fin k,
          if p.2 ≠ p.1 ∧ p.1.1 + 1 = rbtDecision (p.1.1 + 1) (p.2.1 + 1) then 1 else 0 := by
      rw [← Finset.card_filter]
      congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_offDiag, mem_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2⟩⟩
    rw [h1, h2, ← Finset.sum_product']
    have hprod : (univ : Finset (Fin k)) ×ˢ (univ : Finset (Fin k)) =
        (univ : Finset (Fin k × Fin k)) := univ_product_univ
    rw [hprod]
  have hpart :
      ((univ : Finset (Fin k)).offDiag.filter
        fun p : Fin k × Fin k ↦ p.1.1 + 1 = rbtDecision (p.1.1 + 1) (p.2.1 + 1)).card +
      ((univ : Finset (Fin k)).offDiag.filter
        fun p : Fin k × Fin k ↦ ¬ (p.1.1 + 1 = rbtDecision (p.1.1 + 1) (p.2.1 + 1))).card =
      (univ : Finset (Fin k)).offDiag.card :=
    filter_card_add_not_card _ _
  have hswap :
      ((univ : Finset (Fin k)).offDiag.filter
        fun p : Fin k × Fin k ↦ ¬ (p.1.1 + 1 = rbtDecision (p.1.1 + 1) (p.2.1 + 1))).card =
      ((univ : Finset (Fin k)).offDiag.filter
        fun p : Fin k × Fin k ↦ p.1.1 + 1 = rbtDecision (p.1.1 + 1) (p.2.1 + 1)).card := by
    refine Finset.card_bij (fun p _ ↦ Prod.swap p) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, mem_offDiag, mem_univ, true_and] at hp ⊢
      refine ⟨hp.1.symm, ?_⟩
      have hneq : p.2.1 + 1 ≠ p.1.1 + 1 := fun h ↦ hp.1 (Fin.ext (Nat.succ.inj h)).symm
      exact (eq_rbtDecision_iff_not_eq hneq).mpr hp.2
    · intro p₁ _ p₂ _ h
      exact Prod.swap_injective h
    · intro p hp
      simp only [Finset.mem_filter, mem_offDiag, mem_univ, true_and] at hp
      refine ⟨Prod.swap p, ?_, Prod.swap_swap p⟩
      simp only [Finset.mem_filter, mem_offDiag, mem_univ, true_and]
      have hneq : p.2.1 + 1 ≠ p.1.1 + 1 := fun h ↦ hp.1 (Fin.ext (Nat.succ.inj h)).symm
      exact ⟨hp.1.symm, fun h ↦ ((eq_rbtDecision_iff_not_eq hneq).mp h) hp.2⟩
  rw [hswap] at hpart
  have hoff : (univ : Finset (Fin k)).offDiag.card = 2 * k.choose 2 := by
    rw [Finset.offDiag_card, card_univ, Fintype.card_fin, Nat.choose_two_right,
      ← Nat.mul_sub_one]
    exact (Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd).symm
  omega

/-- Exact total downloaded symbol count: across any `k` distinct connected nodes (`k ≤ n`), the
balanced partial downloading scheme downloads exactly `(n - 1) * k - choose k 2` symbols
(Eq. (5)). -/
theorem card_rbtPartialTransmit_eq {n k : ℕ} (hkn : k ≤ n) (g : Fin k ↪ Fin n) :
    ∑ j : Fin k,
      Fintype.card { coord : { c : Fin n // c ≠ g j } // rbtPartialTransmitPred g j coord } =
      (n - 1) * k - k.choose 2 := by
  have hnode : ∀ j : Fin k,
      Fintype.card { coord : { c : Fin n // c ≠ g j } // rbtPartialTransmitPred g j coord } =
        (n - 1) - (decisionOmitPartners k j).card := by
    intro j
    rw [Fintype.card_subtype]
    have hcompl := filter_card_add_not_card (univ : Finset { c : Fin n // c ≠ g j })
      (rbtPartialTransmitPred g j)
    rw [card_univ, card_rbtNodeFragment_index (g j), card_not_rbtPartialTransmitPred g j] at hcompl
    exact Nat.eq_sub_of_add_eq hcompl
  have hle : ∀ j : Fin k, (decisionOmitPartners k j).card ≤ n - 1 := by
    intro j
    have hsub : decisionOmitPartners k j ⊆ univ.erase j := by
      intro m hm
      simp only [decisionOmitPartners, Finset.mem_filter, mem_univ, true_and] at hm
      simp [hm.1]
    have hcard : (decisionOmitPartners k j).card ≤ k - 1 := by
      calc
        (decisionOmitPartners k j).card ≤ (univ.erase j).card := Finset.card_le_card hsub
        _ = k - 1 := by simp
    omega
  simp_rw [hnode]
  have hsum_sub :
      ∑ j : Fin k, ((n - 1) - (decisionOmitPartners k j).card) +
        ∑ j : Fin k, (decisionOmitPartners k j).card =
      ∑ _j : Fin k, (n - 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact Nat.sub_add_cancel (hle j)
  rw [sum_card_decisionOmitPartners, Finset.sum_const, Finset.card_fin, smul_eq_mul,
    Nat.mul_comm] at hsum_sub
  omega

/-- Exact count of omitted symbols at the `j`-th connected node (`1 ≤ j + 1 ≤ k`):
`(decisionOmitPartners k j).card = (k - (j + 1)) / 2 + (j + 1) / 2`. -/
theorem card_decisionOmitPartners_eq (k : ℕ) (j : Fin k) :
    (decisionOmitPartners k j).card = (k - (j.1 + 1)) / 2 + (j.1 + 1) / 2 := by
  have hsplit : decisionOmitPartners k j =
      (univ.filter fun m : Fin k ↦ j.1 < m.1 ∧ Even (j.1 + m.1)) ∪
      (univ.filter fun m : Fin k ↦ m.1 < j.1 ∧ ¬ Even (j.1 + m.1)) := by
    ext m
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    unfold decisionOmitPartners
    rw [Finset.mem_filter]
    simp only [mem_univ, true_and, rbtDecision]
    have hev : Even (j.1 + 1 + (m.1 + 1)) ↔ Even (j.1 + m.1) := by
      constructor <;> rintro ⟨r, hr⟩
      · exact ⟨r - 1, by omega⟩
      · exact ⟨r + 1, by omega⟩
    constructor
    · rintro ⟨hmj, hdec⟩
      have hne : j.1 ≠ m.1 := fun h ↦ hmj (Fin.ext h).symm
      by_cases hp : Even (j.1 + m.1)
      · have hp' : Even (j.1 + 1 + (m.1 + 1)) := hev.mpr hp
        simp only [hp', ↓reduceIte] at hdec
        exact Or.inl ⟨by omega, hp⟩
      · have hp' : ¬ Even (j.1 + 1 + (m.1 + 1)) := fun h ↦ hp (hev.mp h)
        simp only [hp', ↓reduceIte] at hdec
        exact Or.inr ⟨by omega, hp⟩
    · rintro (⟨hlt, hp⟩ | ⟨hgt, hp⟩)
      · have hmj : m ≠ j := fun h ↦ by subst h; omega
        have hp' : Even (j.1 + 1 + (m.1 + 1)) := hev.mpr hp
        refine ⟨hmj, ?_⟩
        simp only [hp', ↓reduceIte]
        omega
      · have hmj : m ≠ j := fun h ↦ by subst h; omega
        have hp' : ¬ Even (j.1 + 1 + (m.1 + 1)) := fun h ↦ hp (hev.mp h)
        refine ⟨hmj, ?_⟩
        simp only [hp', ↓reduceIte]
        omega
  have hdisj : Disjoint
      (univ.filter fun m : Fin k ↦ j.1 < m.1 ∧ Even (j.1 + m.1))
      (univ.filter fun m : Fin k ↦ m.1 < j.1 ∧ ¬ Even (j.1 + m.1)) := by
    refine Finset.disjoint_left.mpr fun m h1 h2 ↦ ?_
    rw [Finset.mem_filter] at h1 h2
    omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  have hupper : (univ.filter fun m : Fin k ↦ j.1 < m.1 ∧ Even (j.1 + m.1)).card =
      (k - (j.1 + 1)) / 2 := by
    symm
    rw [← Finset.card_range ((k - (j.1 + 1)) / 2)]
    refine Finset.card_bij
      (s := range ((k - (j.1 + 1)) / 2))
      (t := univ.filter fun m : Fin k ↦ j.1 < m.1 ∧ Even (j.1 + m.1))
      (fun t ht ↦ (⟨j.1 + 2 * t + 2, by
        rw [Finset.mem_range] at ht
        omega⟩ : Fin k)) ?_ ?_ ?_
    · intro t _
      rw [Finset.mem_filter]
      dsimp only
      exact ⟨mem_univ _, by omega, ⟨j.1 + t + 1, by omega⟩⟩
    · intro t₁ _ t₂ _ h
      have := Fin.ext_iff.mp h
      dsimp only at this
      omega
    · intro m hm
      rw [Finset.mem_filter] at hm
      obtain ⟨_, hlt, ⟨r, hr⟩⟩ := hm
      refine ⟨(m.1 - j.1 - 2) / 2, ?_, ?_⟩
      · rw [Finset.mem_range]
        omega
      · ext
        dsimp only
        omega
  have hlower : (univ.filter fun m : Fin k ↦ m.1 < j.1 ∧ ¬ Even (j.1 + m.1)).card =
      (j.1 + 1) / 2 := by
    symm
    rw [← Finset.card_range ((j.1 + 1) / 2)]
    refine Finset.card_bij
      (s := range ((j.1 + 1) / 2))
      (t := univ.filter fun m : Fin k ↦ m.1 < j.1 ∧ ¬ Even (j.1 + m.1))
      (fun t ht ↦ (⟨j.1 - 1 - 2 * t, by
        rw [Finset.mem_range] at ht
        omega⟩ : Fin k)) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_range] at ht
      rw [Finset.mem_filter]
      dsimp only
      refine ⟨mem_univ _, by omega, ?_⟩
      intro hev
      obtain ⟨r, hr⟩ := hev
      omega
    · intro t₁ ht₁ t₂ ht₂ h
      rw [Finset.mem_range] at ht₁ ht₂
      have := Fin.ext_iff.mp h
      dsimp only at this
      omega
    · intro m hm
      rw [Finset.mem_filter] at hm
      obtain ⟨_, hlt, hodd⟩ := hm
      refine ⟨(j.1 - 1 - m.1) / 2, ?_, ?_⟩
      · rw [Finset.mem_range]
        omega
      · ext
        dsimp only
        have hodd_mod : (j.1 + m.1) % 2 = 1 := by
          by_contra h0
          exact hodd ⟨(j.1 + m.1) / 2, by omega⟩
        omega
  rw [hupper, hlower]

/-- Balanced bandwidth for odd `k`: every connected node omits `(k - 1) / 2` symbols. -/
theorem card_decisionOmitPartners_of_odd {k : ℕ} (hk : Odd k) (j : Fin k) :
    (decisionOmitPartners k j).card = (k - 1) / 2 := by
  rw [card_decisionOmitPartners_eq]
  obtain ⟨r, rfl⟩ := hk
  have hj : j.1 < 2 * r + 1 := j.2
  omega

/-- Balanced bandwidth for even `k`, even 1-based node index `j + 1`: omits `k / 2` symbols. -/
theorem card_decisionOmitPartners_of_even_even {k : ℕ} (hk : Even k) {j : Fin k}
    (hj : Even (j.1 + 1)) :
    (decisionOmitPartners k j).card = k / 2 := by
  rw [card_decisionOmitPartners_eq]
  obtain ⟨r, hr⟩ := hk
  obtain ⟨a, ha⟩ := hj
  have hlt : j.1 < k := j.2
  omega

/-- Balanced bandwidth for even `k`, odd 1-based node index `j + 1`: omits `k / 2 - 1` symbols. -/
theorem card_decisionOmitPartners_of_even_odd {k : ℕ} (hk : Even k) {j : Fin k}
    (hj : Odd (j.1 + 1)) :
    (decisionOmitPartners k j).card = k / 2 - 1 := by
  rw [card_decisionOmitPartners_eq]
  obtain ⟨r, hr⟩ := hk
  obtain ⟨a, ha⟩ := hj
  have hlt : j.1 < k := j.2
  omega

/-! ### Figure 2 Verification (`k = 5` and `k = 6`) -/

/-- Exact verification of Figure 2(a) (`k = 5`) decision table entries `D(j, l)` for `1 ≤ j < l ≤ 5`
and balanced per-node omission count `2` for every node. -/
theorem fig2a_decision_table_k5 :
    (rbtDecision 1 5 = 1 ∧ rbtDecision 1 4 = 4 ∧ rbtDecision 1 3 = 1 ∧ rbtDecision 1 2 = 2) ∧
    (rbtDecision 2 5 = 5 ∧ rbtDecision 2 4 = 2 ∧ rbtDecision 2 3 = 3) ∧
    (rbtDecision 3 5 = 3 ∧ rbtDecision 3 4 = 4) ∧
    (rbtDecision 4 5 = 5) ∧
    (∀ j : Fin 5, (decisionOmitPartners 5 j).card = 2) := by
  decide

/-- Exact verification of Figure 2(b) (`k = 6`) decision table entries `D(j, l)` for `1 ≤ j < l ≤ 6`
and balanced per-node omission counts `2` (for 1-based odd nodes `1, 3, 5`) and `3` (for 1-based
even nodes `2, 4, 6`). -/
theorem fig2b_decision_table_k6 :
    (rbtDecision 1 6 = 6 ∧ rbtDecision 1 5 = 1 ∧ rbtDecision 1 4 = 4 ∧
      rbtDecision 1 3 = 1 ∧ rbtDecision 1 2 = 2) ∧
    (rbtDecision 2 6 = 2 ∧ rbtDecision 2 5 = 5 ∧ rbtDecision 2 4 = 2 ∧ rbtDecision 2 3 = 3) ∧
    (rbtDecision 3 6 = 6 ∧ rbtDecision 3 5 = 3 ∧ rbtDecision 3 4 = 4) ∧
    (rbtDecision 4 6 = 4 ∧ rbtDecision 4 5 = 5) ∧
    (rbtDecision 5 6 = 6) ∧
    ((decisionOmitPartners 6 0).card = 2 ∧ (decisionOmitPartners 6 1).card = 3 ∧
      (decisionOmitPartners 6 2).card = 2 ∧ (decisionOmitPartners 6 3).card = 3 ∧
      (decisionOmitPartners 6 4).card = 2 ∧ (decisionOmitPartners 6 5).card = 3) := by
  decide

end

end Papers.arxiv_1309_3752
