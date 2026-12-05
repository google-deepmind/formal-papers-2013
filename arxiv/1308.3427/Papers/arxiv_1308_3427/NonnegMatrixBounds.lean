module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenxi Hong, Lihua You, "Some sharp bounds
   on the distance signless Laplacian spectral radius of graphs", arXiv:1308.3427 (v1),
   https://arxiv.org/abs/1308.3427v1. Original paper copyright (c) 2013 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.Matrix.UnitaryGroup.SchurHorn

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Spectral Radius Bounds for Nonnegative and Irreducible Matrices

General nonnegative matrix theory in Section 2 of Hong and You, *Some sharp bounds on the distance
signless Laplacian spectral radius of graphs* (`arXiv:1308.3427v1`), under standard Lean axioms.

## Main declarations

- `matrixRowSum`, `minRowSum`, `maxRowSum`, `weightedRowSum`, `maxDiag`, `maxOffDiag`.
- `minRowSum_le_realSpectralRadius`, `realSpectralRadius_le_maxRowSum`,
  `realSpectralRadius_eq_minRowSum_iff_forall_matrixRowSum_eq`,
  `realSpectralRadius_eq_maxRowSum_iff_forall_matrixRowSum_eq`,
  `realSpectralRadius_eq_minRowSum_or_maxRowSum_iff`, `realSpectralRadius_conj_diagonal`,
  `isIrreducible_conj_diagonal`, `realSpectralRadius_reindex`.
- `realSpectralRadius_add_diagonal_rowSum_le`, `realSpectralRadius_add_diagonal_rowSum_eq_iff`,
  `maxEigenvalue_add_diagonal_rowSum_le`, `maxEigenvalue_add_diagonal_rowSum_eq_iff`.
- `SeqMajorizes`, `seqMajorizes_iff_majorizedBy`, `isHermitian_eigenvalues_seqMajorizes_diag`,
  `posSemidef_eigenvalues_seqMajorizes_diag`, `apply_self_le_realSpectralRadius_of_posSemidef`.
- `madenPairVal`, `madenBound`, `realSpectralRadius_add_diagonal_le_madenBound`,
  `realSpectralRadius_add_diagonal_eq_madenBound_of_rowSum_eq`,
  `realSpectralRadius_add_diagonal_eq_madenBound_iff`, `thm34_equality_counterexample`.
- `hongYouBound`, `IsHongYouExtremalBlock`, `IsHongYouPaperCondition`,
  `realSpectralRadius_le_hongYouBound`, `realSpectralRadius_eq_hongYouBound_zero_iff`,
  `realSpectralRadius_eq_hongYouBound_of_one_le_iff`,
  `realSpectralRadius_eq_hongYouBound_of_paperCondition`,
  `thm35_regular_counterexample`, `thm35_bidegreed_counterexample`.

## Source correspondence

Section 2 of `arXiv:1308.3427v1`: `\label{lem 2.2}` (Lemma 2.1), `\label{thm 3.1}` (Theorem 2.2),
`\label{defn 2.2}` (Definition 2.4), `\label{lem 2.4}` (Lemma 2.5), `\label{thm 3.4}`
(Theorem 2.6), and `\label{thm 3.5}` (Theorem 2.9).

## Formalization Notes

1. **`\label{thm 3.4}` (Theorem 2.6)**: Equal row sums are sufficient
   (`realSpectralRadius_add_diagonal_eq_madenBound_of_rowSum_eq`), whereas equality holds iff
   $r_i + s_i / r_i$ is constant (`realSpectralRadius_add_diagonal_eq_madenBound_iff`); $A(S_3)$
   ordered with row sums $(2, 1, 1)$ is a counterexample (`thm34_equality_counterexample`).
2. **`\label{thm 3.5}` (Theorem 2.9)**: Condition (ii) in `arXiv:1308.3427v1` requires
   $a_{lk} = N$ for all $l \ne k$, which fails on $A(C_4)$ when $r_1 = r_2$
   (`thm35_regular_counterexample`) and on $Q(S_4)$ when $r_1 > r_2$
   (`thm35_bidegreed_counterexample`). The sharp condition is proved in
   `realSpectralRadius_eq_hongYouBound_of_one_le_iff`.
-/

public section
open scoped Matrix BigOperators
namespace Papers.arxiv_1308_3427

/-! ### 1. Row Sums, Extremal Row Sums, and Weighted Second-Row Sums -/
section RowSums
variable {V W : Type*} [Fintype V] [Fintype W]

/-- The $i$-th row sum $r_i(A) = \sum_j A_{ij}$ of a finite real square matrix $A$. -/
def matrixRowSum (A : Matrix V V ℝ) (i : V) : ℝ := ∑ j : V, A i j
/-- Definitional unfolding of `matrixRowSum`. -/
theorem matrixRowSum_def (A : Matrix V V ℝ) (i : V) : matrixRowSum A i = ∑ j : V, A i j := by
  rw [matrixRowSum]
/-- Evaluation of `matrixRowSum` as a sum over all columns. -/
@[simp, grind =] theorem matrixRowSum_apply (A : Matrix V V ℝ) (i : V) :
    matrixRowSum A i = ∑ j : V, A i j := matrixRowSum_def A i
/-- Applying `A` to the all-ones vector produces `matrixRowSum A`. -/
theorem mulVec_ones_eq_matrixRowSum (A : Matrix V V ℝ) :
    A *ᵥ (fun _ : V ↦ (1 : ℝ)) = matrixRowSum A := by ext i; simp [Matrix.mulVec, dotProduct]
/-- Nonnegativity of `matrixRowSum` for entrywise nonnegative matrices. -/
theorem matrixRowSum_nonneg {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) (i : V) :
    0 ≤ matrixRowSum A i := by rw [matrixRowSum_def]; exact Finset.sum_nonneg fun j _ ↦ hA i j
/-- Additivity of `matrixRowSum`. -/
theorem matrixRowSum_add (A B : Matrix V V ℝ) (i : V) :
    matrixRowSum (A + B) i = matrixRowSum A i + matrixRowSum B i := by simp [Finset.sum_add_distrib]
/-- Scalar multiplication of `matrixRowSum`. -/
theorem matrixRowSum_smul (c : ℝ) (A : Matrix V V ℝ) (i : V) :
    matrixRowSum (c • A) i = c * matrixRowSum A i := by simp [Finset.mul_sum]
/-- Row sum of `Matrix.diagonal d` at `i`. -/
theorem matrixRowSum_diagonal [DecidableEq V] (d : V → ℝ) (i : V) :
    matrixRowSum (Matrix.diagonal d) i = d i := by
  rw [matrixRowSum_def, Finset.sum_eq_single i]; · simp
  · intro j _ hji; exact Matrix.diagonal_apply_ne _ hji.symm
  · simp
/-- Row sum of `A + Matrix.diagonal (matrixRowSum A)` is `2 * matrixRowSum A i`. -/
theorem matrixRowSum_add_diagonal_rowSum [DecidableEq V] (A : Matrix V V ℝ) (i : V) :
    matrixRowSum (A + Matrix.diagonal (matrixRowSum A)) i = 2 * matrixRowSum A i := by
  rw [matrixRowSum_add, matrixRowSum_diagonal, two_mul]
/-- Compatibility of `matrixRowSum` with `Matrix.reindex`. -/
theorem matrixRowSum_reindex (e : V ≃ W) (A : Matrix V V ℝ) (i : W) :
    matrixRowSum (Matrix.reindex e e A) i = matrixRowSum A (e.symm i) := by
  rw [matrixRowSum_def, matrixRowSum_def]; exact e.symm.sum_comp fun j ↦ A (e.symm i) j
/-- Row sum of $A^2$: $r_i(A^2) = \sum_k A_{ik} r_k(A)$. -/
theorem matrixRowSum_sq [DecidableEq V] (A : Matrix V V ℝ) (i : V) :
    matrixRowSum (A ^ 2) i = ∑ k : V, A i k * matrixRowSum A k := by
  rw [sq, matrixRowSum_def]; simp only [Matrix.mul_apply]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum, matrixRowSum_def]
/-- Maximum row sum $\max_i r_i(A)$ on `[Nonempty V]`. -/
def maxRowSum [Nonempty V] (A : Matrix V V ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (matrixRowSum A)
/-- Definitional unfolding of `maxRowSum`. -/
theorem maxRowSum_def [Nonempty V] (A : Matrix V V ℝ) :
    maxRowSum A = Finset.univ.sup' Finset.univ_nonempty (matrixRowSum A) := by rw [maxRowSum]
/-- Minimum row sum $\min_i r_i(A)$ on `[Nonempty V]`. -/
def minRowSum [Nonempty V] (A : Matrix V V ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (matrixRowSum A)
/-- Definitional unfolding of `minRowSum`. -/
theorem minRowSum_def [Nonempty V] (A : Matrix V V ℝ) :
    minRowSum A = Finset.univ.inf' Finset.univ_nonempty (matrixRowSum A) := by rw [minRowSum]
/-- Every row sum is bounded above by `maxRowSum A`. -/
theorem le_maxRowSum [Nonempty V] (A : Matrix V V ℝ) (i : V) : matrixRowSum A i ≤ maxRowSum A :=
  Finset.le_sup' (matrixRowSum A) (Finset.mem_univ i)
/-- Every row sum is bounded below by `minRowSum A`. -/
theorem minRowSum_le [Nonempty V] (A : Matrix V V ℝ) (i : V) : minRowSum A ≤ matrixRowSum A i :=
  Finset.inf'_le (matrixRowSum A) (Finset.mem_univ i)
/-- `minRowSum A ≤ maxRowSum A` on `[Nonempty V]`. -/
theorem minRowSum_le_maxRowSum [Nonempty V] (A : Matrix V V ℝ) : minRowSum A ≤ maxRowSum A := by
  obtain ⟨i₀⟩ := ‹Nonempty V›; exact (minRowSum_le A i₀).trans (le_maxRowSum A i₀)
/-- Nonnegativity of `minRowSum` for entrywise nonnegative matrices. -/
theorem minRowSum_nonneg [Nonempty V] {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    0 ≤ minRowSum A := Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ matrixRowSum_nonneg hA i
/-- Nonnegativity of `maxRowSum` for entrywise nonnegative matrices. -/
theorem maxRowSum_nonneg [Nonempty V] {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    0 ≤ maxRowSum A := (minRowSum_nonneg hA).trans (minRowSum_le_maxRowSum A)
/-- `minRowSum A = maxRowSum A` iff all row sums of `A` are equal. -/
theorem minRowSum_eq_maxRowSum_iff_forall_eq [Nonempty V] (A : Matrix V V ℝ) :
    minRowSum A = maxRowSum A ↔ ∀ i j : V, matrixRowSum A i = matrixRowSum A j := by
  refine ⟨fun h i j ↦ (le_antisymm (le_maxRowSum A i) (h ▸ minRowSum_le A i)).trans
    (le_antisymm (le_maxRowSum A j) (h ▸ minRowSum_le A j)).symm, fun h ↦ ?_⟩
  obtain ⟨i₀⟩ := ‹Nonempty V›
  exact (le_antisymm (minRowSum_le A i₀)
    (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ (h i₀ i).le)).trans
    (le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ (h i i₀).le)
      (le_maxRowSum A i₀)).symm
/-- Reindexing preserves `maxRowSum`. -/
theorem maxRowSum_reindex [Nonempty V] [Nonempty W] (e : V ≃ W) (A : Matrix V V ℝ) :
    maxRowSum (Matrix.reindex e e A) = maxRowSum A := by
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_)
    (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
  · rw [matrixRowSum_reindex]; exact le_maxRowSum A (e.symm j)
  · have h := le_maxRowSum (Matrix.reindex e e A) (e i)
    rwa [matrixRowSum_reindex, Equiv.symm_apply_apply] at h
/-- Reindexing preserves `minRowSum`. -/
theorem minRowSum_reindex [Nonempty V] [Nonempty W] (e : V ≃ W) (A : Matrix V V ℝ) :
    minRowSum (Matrix.reindex e e A) = minRowSum A := by
  refine le_antisymm (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_)
    (Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_)
  · have h := minRowSum_le (Matrix.reindex e e A) (e i)
    rwa [matrixRowSum_reindex, Equiv.symm_apply_apply] at h
  · rw [matrixRowSum_reindex]; exact minRowSum_le A (e.symm j)
/-- When `matrixRowSum A` is antitone on `Fin n`, `maxRowSum A = matrixRowSum A ⟨0, hn⟩`. -/
theorem maxRowSum_eq_zero_of_antitone {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hord : Antitone (matrixRowSum A)) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    maxRowSum A = matrixRowSum A ⟨0, hn⟩ := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact le_antisymm
    (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ hord (Fin.le_def.mpr (Nat.zero_le _)))
    (le_maxRowSum A ⟨0, hn⟩)
/-- When `matrixRowSum A` is antitone on `Fin n`, `minRowSum A` is the final row sum. -/
theorem minRowSum_eq_last_of_antitone {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hord : Antitone (matrixRowSum A)) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    minRowSum A = matrixRowSum A ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact le_antisymm (minRowSum_le A _) (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦
    hord (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt)))
/-- Weighted second-row sum $s_i(A) = \sum_j A_{ij} r_j(A)$. -/
def weightedRowSum (A : Matrix V V ℝ) (i : V) : ℝ := ∑ j : V, A i j * matrixRowSum A j
/-- Definitional unfolding of `weightedRowSum`. -/
theorem weightedRowSum_def (A : Matrix V V ℝ) (i : V) :
    weightedRowSum A i = ∑ j : V, A i j * matrixRowSum A j := by rw [weightedRowSum]
/-- Evaluation of `weightedRowSum` as a sum. -/
@[simp, grind =] theorem weightedRowSum_apply (A : Matrix V V ℝ) (i : V) :
    weightedRowSum A i = ∑ j : V, A i j * matrixRowSum A j := weightedRowSum_def A i
/-- `weightedRowSum A i` equals `(A *ᵥ matrixRowSum A) i`. -/
theorem weightedRowSum_eq_mulVec (A : Matrix V V ℝ) (i : V) :
    weightedRowSum A i = (A *ᵥ matrixRowSum A) i := by simp [Matrix.mulVec, dotProduct]
/-- Nonnegativity of `weightedRowSum` for entrywise nonnegative matrices. -/
theorem weightedRowSum_nonneg {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) (i : V) :
    0 ≤ weightedRowSum A i := by
  rw [weightedRowSum_def]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (matrixRowSum_nonneg hA j)
/-- Compatibility of `weightedRowSum` with `Matrix.reindex`. -/
theorem weightedRowSum_reindex (e : V ≃ W) (A : Matrix V V ℝ) (i : W) :
    weightedRowSum (Matrix.reindex e e A) i = weightedRowSum A (e.symm i) := by
  rw [weightedRowSum_def, weightedRowSum_def]
  have h1 : ∑ j : W, (Matrix.reindex e e A) i j * matrixRowSum (Matrix.reindex e e A) j =
      ∑ j : W, A (e.symm i) (e.symm j) * matrixRowSum A (e.symm j) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [matrixRowSum_reindex]; rfl
  rw [h1]; exact e.symm.sum_comp fun k ↦ A (e.symm i) k * matrixRowSum A k
end RowSums

/-! ### 2. Minc's Row-Sum Bounds, Irreducible Equality, and Diagonal Similarity -/
section MincBoundsAndSimilarity
/-- Reindexing a square real matrix along an equivalence preserves `Matrix.realSpectralRadius`. -/
theorem realSpectralRadius_reindex {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (A : Matrix V V ℝ) :
    (Matrix.reindex e e A).realSpectralRadius = A.realSpectralRadius := by
  classical
  let φ : Matrix V V ℂ ≃ₐ[ℂ] Matrix W W ℂ := Matrix.reindexAlgEquiv ℂ ℂ e
  have hmap : ((Matrix.reindex e e A).map Complex.ofRealHom : Matrix W W ℂ) =
      φ (A.map Complex.ofRealHom : Matrix V V ℂ) := by ext i j; simp [φ]
  have hspec := hmap ▸ AlgEquiv.spectrum_eq φ (A.map Complex.ofRealHom : Matrix V V ℂ)
  rw [Matrix.realSpectralRadius_def, Matrix.realSpectralRadius_def,
    spectralRadius_eq_of_unital, spectralRadius_eq_of_unital]; simp only [hspec]

/-- Conjugating `B` by a positive diagonal matrix preserves `Matrix.realSpectralRadius`. -/
theorem realSpectralRadius_conj_diagonal {V : Type*} [Fintype V] [DecidableEq V]
    {B : Matrix V V ℝ} {d : V → ℝ} (hd : ∀ i, 0 < d i) :
    (Matrix.diagonal d⁻¹ * B * Matrix.diagonal d).realSpectralRadius = B.realSpectralRadius := by
  let dc : V → ℂ := fun i ↦ (d i : ℂ); let dci : V → ℂ := fun i ↦ ((d i)⁻¹ : ℂ)
  have hmul1 : Matrix.diagonal dci * Matrix.diagonal dc = (1 : Matrix V V ℂ) := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
    simp [dc, dci, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hd i).ne')]
  have hmul2 : Matrix.diagonal dc * Matrix.diagonal dci = (1 : Matrix V V ℂ) := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
    simp [dc, dci, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hd i).ne')]
  let u : (Matrix V V ℂ)ˣ := ⟨Matrix.diagonal dci, Matrix.diagonal dc, hmul1, hmul2⟩
  let ψ : Matrix V V ℂ ≃ₐ[ℂ] Matrix V V ℂ :=
    { toFun := fun M ↦ u.val * M * u.inv, invFun := fun M ↦ u.inv * M * u.val
      left_inv := fun M ↦ by simp [Matrix.mul_assoc, ← Matrix.mul_assoc u.inv u.val, u, hmul2]
      right_inv := fun M ↦ by simp [Matrix.mul_assoc, ← Matrix.mul_assoc u.val u.inv, u, hmul1]
      map_mul' := fun M N ↦ by
        calc u.val * (M * N) * u.inv
            = u.val * M * (u.inv * u.val) * N * u.inv := by simp [u, hmul2, Matrix.mul_assoc]
          _ = (u.val * M * u.inv) * (u.val * N * u.inv) := by simp [Matrix.mul_assoc]
      map_add' := fun M N ↦ by simp [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun c ↦ by
        change u.val * algebraMap ℂ (Matrix V V ℂ) c * u.inv = algebraMap ℂ (Matrix V V ℂ) c
        rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          u.val_inv] }
  have hmap : ((Matrix.diagonal d⁻¹ * B * Matrix.diagonal d).map Complex.ofRealHom :
      Matrix V V ℂ) = ψ (B.map Complex.ofRealHom : Matrix V V ℂ) := by
    ext i j; simp [ψ, u, dc, dci, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hspec := hmap ▸ AlgEquiv.spectrum_eq ψ (B.map Complex.ofRealHom : Matrix V V ℂ)
  rw [Matrix.realSpectralRadius_def, Matrix.realSpectralRadius_def,
    spectralRadius_eq_of_unital, spectralRadius_eq_of_unital]; simp only [hspec]

private noncomputable def quiverPathMono {V : Type*} {A B : Matrix V V ℝ}
    (hpos : ∀ i j, 0 < A i j → 0 < B i j) {u : V} :
    ∀ {v : V}, @Quiver.Path V A.toQuiver u v → @Quiver.Path V B.toQuiver u v := by
  let _ : Quiver V := A.toQuiver; intro v p; induction p with
  | nil => exact @Quiver.Path.nil V B.toQuiver u
  | @cons b c _ e ih => exact @Quiver.Path.cons V B.toQuiver u b c ih (PLift.up (hpos b c e.down))
private lemma quiverPathMono_length {V : Type*} {A B : Matrix V V ℝ}
    (hpos : ∀ i j, 0 < A i j → 0 < B i j) {u : V} :
    ∀ {v : V} (p : @Quiver.Path V A.toQuiver u v),
      @Quiver.Path.length V B.toQuiver u v (quiverPathMono hpos p) =
        @Quiver.Path.length V A.toQuiver u v p := by
  let _ : Quiver V := A.toQuiver; intro v p; induction p with
  | nil => rfl
  | @cons _ _ _ _ ih => exact congrArg Nat.succ ih
/-- Entrywise positivity dominance preserves `Matrix.IsIrreducible`. -/
theorem isIrreducible_of_pos_imp {V : Type*} {A B : Matrix V V ℝ} (hA : A.IsIrreducible)
    (hB_nn : ∀ i j, 0 ≤ B i j) (hpos : ∀ i j, 0 < A i j → 0 < B i j) : B.IsIrreducible := by
  refine ⟨hB_nn, fun i j ↦ ?_⟩; obtain ⟨p, hp⟩ := hA.connected i j
  exact ⟨quiverPathMono hpos p, (quiverPathMono_length hpos p).symm ▸ hp⟩
/-- Adding a nonnegative diagonal matrix to an irreducible matrix preserves irreducibility. -/
theorem isIrreducible_add_diagonal {V : Type*} [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.IsIrreducible) {d : V → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (A + Matrix.diagonal d).IsIrreducible := by
  refine isIrreducible_of_pos_imp hA (fun i j ↦ ?_) (fun i j hij ↦ ?_)
  · simp only [Matrix.add_apply, Matrix.diagonal_apply]
    split_ifs; exacts [add_nonneg (hA.nonneg i j) (hd i), by simpa using hA.nonneg i j]
  · simp only [Matrix.add_apply, Matrix.diagonal_apply]
    split_ifs; exacts [add_pos_of_pos_of_nonneg hij (hd i), by simpa using hij]
/-- Conjugating an irreducible matrix by a positive diagonal matrix preserves irreducibility. -/
theorem isIrreducible_conj_diagonal {V : Type*} [Fintype V] [DecidableEq V] {B : Matrix V V ℝ}
    (hB : B.IsIrreducible) {d : V → ℝ} (hd : ∀ i, 0 < d i) :
    (Matrix.diagonal d⁻¹ * B * Matrix.diagonal d).IsIrreducible := by
  refine isIrreducible_of_pos_imp hB (fun i j ↦ ?_) (fun i j hij ↦ ?_)
  · simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Pi.inv_apply]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (hd i).le) (hB.nonneg i j)) (hd j).le
  · simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Pi.inv_apply]
    exact mul_pos (mul_pos (inv_pos.mpr (hd i)) hij) (hd j)

variable {V : Type*} [Fintype V]
/-- Row sum of `Matrix.diagonal d⁻¹ * B * Matrix.diagonal d` at row `i`. -/
theorem matrixRowSum_conj_diagonal [DecidableEq V] (B : Matrix V V ℝ) (d : V → ℝ) (i : V) :
    matrixRowSum (Matrix.diagonal d⁻¹ * B * Matrix.diagonal d) i =
      (d i)⁻¹ * ∑ j : V, B i j * d j := by
  rw [matrixRowSum_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_assoc]
/-- Lower row-sum bound $\min_i r_i(A) \le \lambda(A)$ for a nonnegative real matrix. -/
theorem minRowSum_le_realSpectralRadius [Nonempty V] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) : minRowSum A ≤ A.realSpectralRadius := by
  let y : V → ℝ := fun _ ↦ 1
  have hy0 : y ≠ 0 := by obtain ⟨i₀⟩ := ‹Nonempty V›; exact Function.ne_iff.mpr ⟨i₀, one_ne_zero⟩
  have hle : minRowSum A • y ≤ A *ᵥ y := fun i ↦ by
    rw [mulVec_ones_eq_matrixRowSum]; simpa [y] using minRowSum_le A i
  have hof : ENNReal.ofReal (minRowSum A) ≤
      spectralRadius ℂ (A.map Complex.ofRealHom : Matrix V V ℂ) :=
    Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hA (fun _ ↦ zero_le_one) hy0 hle
  rw [← A.ofReal_realSpectralRadius_eq] at hof
  exact (ENNReal.ofReal_le_ofReal_iff A.realSpectralRadius_nonneg).mp hof
/-- Upper row-sum bound $\lambda(A) \le \max_i r_i(A)$ for a nonnegative real matrix. -/
theorem realSpectralRadius_le_maxRowSum [Nonempty V] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) : A.realSpectralRadius ≤ maxRowSum A := by
  obtain ⟨r, hr0, hρ, v, hv0, hv_ne, hAv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hA
  have hr_eq : A.realSpectralRadius = r := by
    rw [Matrix.realSpectralRadius_def]
    change (spectralRadius ℂ (A.map (↑) : Matrix V V ℂ)).toReal = r
    rw [hρ, ENNReal.toReal_ofReal hr0]
  rw [hr_eq]
  have hAw : A *ᵥ (fun _ : V ↦ (1 : ℝ)) ≤ maxRowSum A • (fun _ : V ↦ (1 : ℝ)) := fun i ↦ by
    rw [mulVec_ones_eq_matrixRowSum]; simpa using le_maxRowSum A i
  exact Matrix.le_of_smul_le_mulVec hA (fun _ ↦ zero_lt_one) hAw hv0 hv_ne hAv.ge
/-- Combined lower and upper row-sum bounds $\min_i r_i(A) \le \lambda(A) \le \max_i r_i(A)$. -/
theorem minRowSum_le_and_realSpectralRadius_le_maxRowSum [Nonempty V] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) :
    minRowSum A ≤ A.realSpectralRadius ∧ A.realSpectralRadius ≤ maxRowSum A :=
  ⟨minRowSum_le_realSpectralRadius hA, realSpectralRadius_le_maxRowSum hA⟩
/-- Every irreducible real matrix on `[Nonempty V]` has positive spectral radius. -/
theorem realSpectralRadius_pos_of_isIrreducible [Nonempty V] {A : Matrix V V ℝ}
    (hIrr : A.IsIrreducible) : 0 < A.realSpectralRadius := by
  obtain ⟨r, hr_pos, v, hv_pos, hAv⟩ := hIrr.exists_mulVec_eq_smul
  rwa [Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hIrr.nonneg hv_pos hAv]
/-- Every irreducible real matrix has strictly positive row sums. -/
theorem matrixRowSum_pos_of_isIrreducible {A : Matrix V V ℝ}
    (hIrr : A.IsIrreducible) (i : V) : 0 < matrixRowSum A i := by
  let _ : Nonempty V := ⟨i⟩
  obtain ⟨r, hr_pos, v, hv_pos, hAv⟩ := hIrr.exists_mulVec_eq_smul
  refine (matrixRowSum_nonneg hIrr.nonneg i).lt_of_ne' fun hzero ↦ ?_
  rw [matrixRowSum_def] at hzero
  have hrow0 : ∀ j : V, A i j = 0 := fun j ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hIrr.nonneg i k).mp hzero j (Finset.mem_univ j)
  have hi := congrFun hAv i
  simp only [Matrix.mulVec, dotProduct, hrow0, zero_mul, Finset.sum_const_zero, Pi.smul_apply,
    smul_eq_mul] at hi
  exact (mul_pos hr_pos (hv_pos i)).ne' hi.symm
/-- Every irreducible real matrix on `[Nonempty V]` admits a positive right Perron eigenvector. -/
theorem exists_pos_right_eigenvector_of_isIrreducible [Nonempty V] {A : Matrix V V ℝ}
    (hIrr : A.IsIrreducible) : ∃ v : V → ℝ, (∀ i, 0 < v i) ∧ A *ᵥ v = A.realSpectralRadius • v := by
  obtain ⟨r, -, v, hv_pos, hAv⟩ := hIrr.exists_mulVec_eq_smul
  exact ⟨v, hv_pos, (Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hIrr.nonneg hv_pos hAv) ▸ hAv⟩
/-- Every irreducible real matrix on `[Nonempty V]` admits a positive left Perron eigenvector. -/
theorem exists_pos_left_eigenvector_of_isIrreducible [Nonempty V] {A : Matrix V V ℝ}
    (hIrr : A.IsIrreducible) : ∃ u : V → ℝ, (∀ i, 0 < u i) ∧ u ᵥ* A = A.realSpectralRadius • u := by
  obtain ⟨u, hu_pos, hAu⟩ := exists_pos_right_eigenvector_of_isIrreducible hIrr.transpose
  rw [Matrix.mulVec_transpose, A.realSpectralRadius_transpose] at hAu; exact ⟨u, hu_pos, hAu⟩
/-- If all row sums of a nonnegative matrix `A` on `[Nonempty V]` equal `c`, then `λ(A) = c`. -/
theorem realSpectralRadius_eq_of_forall_matrixRowSum_eq [Nonempty V] {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {c : ℝ} (hc : ∀ i, matrixRowSum A i = c) :
    A.realSpectralRadius = c := by
  have hAv : A *ᵥ (fun _ : V ↦ (1 : ℝ)) = c • (fun _ : V ↦ (1 : ℝ)) := by
    rw [mulVec_ones_eq_matrixRowSum]; ext i; exact (hc i).trans (mul_one c).symm
  exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hA (fun _ ↦ zero_lt_one) hAv
/-- For irreducible `A`, `A.realSpectralRadius = minRowSum A` iff all row sums of `A` are equal. -/
theorem realSpectralRadius_eq_minRowSum_iff_forall_matrixRowSum_eq [Nonempty V] {A : Matrix V V ℝ}
    (hIrr : A.IsIrreducible) :
    A.realSpectralRadius = minRowSum A ↔ ∀ i j : V, matrixRowSum A i = matrixRowSum A j := by
  refine ⟨fun heq i j ↦ ?_, fun hall ↦ ?_⟩
  · obtain ⟨u, hu_pos, huA⟩ := exists_pos_left_eigenvector_of_isIrreducible hIrr
    have h1 : u ⬝ᵥ (A *ᵥ (fun _ : V ↦ (1 : ℝ))) = u ⬝ᵥ (minRowSum A • (fun _ : V ↦ (1 : ℝ))) := by
      rw [Matrix.dotProduct_mulVec, huA, ← heq]; simp [dotProduct_smul, smul_dotProduct]
    rw [mulVec_ones_eq_matrixRowSum] at h1
    have hsum : ∑ k : V, u k * (matrixRowSum A k - minRowSum A) = 0 := by
      simpa [dotProduct, Finset.sum_sub_distrib, mul_sub] using sub_eq_zero.mpr h1
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (hu_pos k).le (sub_nonneg.mpr (minRowSum_le A k))).mp hsum
    have h_eq : ∀ k : V, matrixRowSum A k = minRowSum A := fun k ↦
      sub_eq_zero.mp ((mul_eq_zero.mp (hterm k (Finset.mem_univ k))).resolve_left (hu_pos k).ne')
    exact (h_eq i).trans (h_eq j).symm
  · obtain ⟨i₀⟩ := ‹Nonempty V›
    have hmin : minRowSum A = matrixRowSum A i₀ := le_antisymm (minRowSum_le A i₀)
      (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ (hall i₀ i).le)
    rw [hmin]; exact realSpectralRadius_eq_of_forall_matrixRowSum_eq hIrr.nonneg fun i ↦ hall i i₀
/-- For irreducible `A`, `A.realSpectralRadius = maxRowSum A` iff all row sums of `A` are equal. -/
theorem realSpectralRadius_eq_maxRowSum_iff_forall_matrixRowSum_eq [Nonempty V] {A : Matrix V V ℝ}
    (hIrr : A.IsIrreducible) :
    A.realSpectralRadius = maxRowSum A ↔ ∀ i j : V, matrixRowSum A i = matrixRowSum A j := by
  refine ⟨fun heq i j ↦ ?_, fun hall ↦ ?_⟩
  · obtain ⟨u, hu_pos, huA⟩ := exists_pos_left_eigenvector_of_isIrreducible hIrr
    have h1 : u ⬝ᵥ (maxRowSum A • (fun _ : V ↦ (1 : ℝ))) = u ⬝ᵥ (A *ᵥ (fun _ : V ↦ (1 : ℝ))) := by
      rw [Matrix.dotProduct_mulVec, huA, ← heq]; simp [dotProduct_smul, smul_dotProduct]
    rw [mulVec_ones_eq_matrixRowSum] at h1
    have hsum : ∑ k : V, u k * (maxRowSum A - matrixRowSum A k) = 0 := by
      simpa [dotProduct, Finset.sum_sub_distrib, mul_sub] using sub_eq_zero.mpr h1
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (hu_pos k).le (sub_nonneg.mpr (le_maxRowSum A k))).mp hsum
    have h_eq : ∀ k : V, matrixRowSum A k = maxRowSum A := fun k ↦ (sub_eq_zero.mp
      ((mul_eq_zero.mp (hterm k (Finset.mem_univ k))).resolve_left (hu_pos k).ne')).symm
    exact (h_eq i).trans (h_eq j).symm
  · obtain ⟨i₀⟩ := ‹Nonempty V›
    have hmax : maxRowSum A = matrixRowSum A i₀ := le_antisymm
      (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ (hall i i₀).le) (le_maxRowSum A i₀)
    rw [hmax]; exact realSpectralRadius_eq_of_forall_matrixRowSum_eq hIrr.nonneg fun i ↦ hall i i₀
/-- Either row-sum bound holds with equality on irreducible `A` iff all row sums of `A` agree. -/
theorem realSpectralRadius_eq_minRowSum_or_maxRowSum_iff [Nonempty V] {A : Matrix V V ℝ}
    (hIrr : A.IsIrreducible) :
    (A.realSpectralRadius = minRowSum A ∨ A.realSpectralRadius = maxRowSum A) ↔
      ∀ i j : V, matrixRowSum A i = matrixRowSum A j := by
  rw [realSpectralRadius_eq_minRowSum_iff_forall_matrixRowSum_eq hIrr,
    realSpectralRadius_eq_maxRowSum_iff_forall_matrixRowSum_eq hIrr, or_self]
end MincBoundsAndSimilarity

/-! ### 3. Spectral Radius Bound for `A + diag(r)` on Symmetric Irreducible Matrices -/
section AddDiagonalRowSumBound
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
/-- For a symmetric nonnegative matrix `A` on `[Nonempty V]`,
`(A + Matrix.diagonal (matrixRowSum A)).realSpectralRadius ≤ A.realSpectralRadius + maxRowSum A`. -/
theorem realSpectralRadius_add_diagonal_rowSum_le_of_nonneg {A : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hSymm : A.IsSymm) :
    (A + Matrix.diagonal (matrixRowSum A)).realSpectralRadius ≤
      A.realSpectralRadius + maxRowSum A := by
  let B := A + Matrix.diagonal (matrixRowSum A)
  have hB_symm : B.IsSymm := hSymm.add (Matrix.isSymm_diagonal _)
  have hB_nn : ∀ i j, 0 ≤ B i j := fun i j ↦ by
    simp only [B, Matrix.add_apply, Matrix.diagonal_apply]
    split_ifs; exacts [add_nonneg (hA i j) (matrixRowSum_nonneg hA i), by simpa using hA i j]
  obtain ⟨v, hv1, heigB⟩ := hB_symm.exists_unit_eigenvector_maxEigenvalue
  have hrayB : B.realSpectralRadius = v ⬝ᵥ (B *ᵥ v) := by
    rw [hB_symm.realSpectralRadius_eq_maxEigenvalue_of_nonneg hB_nn, heigB, dotProduct_smul,
      smul_eq_mul, hv1, mul_one]
  have hsplit : v ⬝ᵥ (B *ᵥ v) = v ⬝ᵥ (A *ᵥ v) + ∑ i : V, v i ^ 2 * matrixRowSum A i := by
    simp only [B, Matrix.add_mulVec, dotProduct_add]; congr 1
    simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hA_le : v ⬝ᵥ (A *ᵥ v) ≤ A.realSpectralRadius := by
    rw [hSymm.realSpectralRadius_eq_maxEigenvalue_of_nonneg hA]
    simpa [hv1] using hSymm.dotProduct_mulVec_le_maxEigenvalue_mul v
  have hM_le : ∑ i : V, v i ^ 2 * matrixRowSum A i ≤ maxRowSum A :=
    calc ∑ i : V, v i ^ 2 * matrixRowSum A i
        ≤ ∑ i : V, v i ^ 2 * maxRowSum A :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (le_maxRowSum A i) (sq_nonneg _)
      _ = (v ⬝ᵥ v) * maxRowSum A := by rw [← Finset.sum_mul]; simp [dotProduct, sq]
      _ = maxRowSum A := by rw [hv1, one_mul]
  linarith
/-- For an irreducible symmetric real matrix `A`, `λ(A + diag(r)) ≤ λ(A) + maxRowSum A`. -/
theorem realSpectralRadius_add_diagonal_rowSum_le {A : Matrix V V ℝ}
    (hIrr : A.IsIrreducible) (hSymm : A.IsSymm) :
    (A + Matrix.diagonal (matrixRowSum A)).realSpectralRadius ≤
      A.realSpectralRadius + maxRowSum A :=
  realSpectralRadius_add_diagonal_rowSum_le_of_nonneg hIrr.nonneg hSymm
/-- For irreducible symmetric `A`, `λ(A + diag(r)) = λ(A) + maxRowSum A` iff all row sums agree. -/
theorem realSpectralRadius_add_diagonal_rowSum_eq_iff {A : Matrix V V ℝ}
    (hIrr : A.IsIrreducible) (hSymm : A.IsSymm) :
    (A + Matrix.diagonal (matrixRowSum A)).realSpectralRadius =
      A.realSpectralRadius + maxRowSum A ↔ ∀ i j : V, matrixRowSum A i = matrixRowSum A j := by
  let B := A + Matrix.diagonal (matrixRowSum A)
  have hB_irr := isIrreducible_add_diagonal hIrr (matrixRowSum_nonneg hIrr.nonneg)
  refine ⟨fun heq i j ↦ ?_, fun hall ↦ ?_⟩
  · obtain ⟨w, hw_pos, heigB⟩ := exists_pos_right_eigenvector_of_isIrreducible hB_irr
    have hw_sq_pos : 0 < w ⬝ᵥ w :=
      Finset.sum_pos (fun k _ ↦ mul_pos (hw_pos k) (hw_pos k)) Finset.univ_nonempty
    let s : ℝ := (Real.sqrt (w ⬝ᵥ w))⁻¹
    have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hw_sq_pos)
    let x : V → ℝ := s • w
    have hx_pos : ∀ k, 0 < x k := fun k ↦ mul_pos hs_pos (hw_pos k)
    have hx1 : x ⬝ᵥ x = 1 := by
      rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc]
      have hss : s * s = (w ⬝ᵥ w)⁻¹ := by simp only [s, ← mul_inv, Real.mul_self_sqrt hw_sq_pos.le]
      rw [hss, inv_mul_cancel₀ hw_sq_pos.ne']
    have hxB : B *ᵥ x = B.realSpectralRadius • x := by
      change B *ᵥ (s • w) = B.realSpectralRadius • (s • w)
      rw [Matrix.mulVec_smul, heigB, smul_comm]
    have hrayB : B.realSpectralRadius = x ⬝ᵥ (B *ᵥ x) := by
      rw [hxB, dotProduct_smul, smul_eq_mul, hx1, mul_one]
    have hsplit : x ⬝ᵥ (B *ᵥ x) = x ⬝ᵥ (A *ᵥ x) + ∑ k : V, x k ^ 2 * matrixRowSum A k := by
      simp only [B, Matrix.add_mulVec, dotProduct_add]; congr 1
      simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hA_le : x ⬝ᵥ (A *ᵥ x) ≤ A.realSpectralRadius := by
      rw [hSymm.realSpectralRadius_eq_maxEigenvalue_of_nonneg hIrr.nonneg]
      simpa [hx1] using hSymm.dotProduct_mulVec_le_maxEigenvalue_mul x
    have hM_sum : ∑ k : V, x k ^ 2 * maxRowSum A = maxRowSum A := by
      rw [← Finset.sum_mul, show (∑ k : V, x k ^ 2) = x ⬝ᵥ x by simp [dotProduct, sq], hx1, one_mul]
    have hdiff_sum : ∑ k : V, x k ^ 2 * (maxRowSum A - matrixRowSum A k) = 0 := by
      have hsub : ∑ k : V, x k ^ 2 * (maxRowSum A - matrixRowSum A k) =
          maxRowSum A - ∑ k : V, x k ^ 2 * matrixRowSum A k := by
        simp only [mul_sub, Finset.sum_sub_distrib, hM_sum]
      have hle : ∑ k : V, x k ^ 2 * matrixRowSum A k ≤ maxRowSum A := by
        rw [← hM_sum]; exact Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (le_maxRowSum A k) (sq_nonneg _)
      linarith
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (le_maxRowSum A k))).mp hdiff_sum
    have h_eq : ∀ k : V, matrixRowSum A k = maxRowSum A := fun k ↦ (sub_eq_zero.mp
      ((mul_eq_zero.mp (hterm k (Finset.mem_univ k))).resolve_left
        (pow_ne_zero 2 (hx_pos k).ne'))).symm
    exact (h_eq i).trans (h_eq j).symm
  · obtain ⟨i₀⟩ := ‹Nonempty V›
    have hmax : maxRowSum A = matrixRowSum A i₀ := le_antisymm
      (Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ (hall k i₀).le) (le_maxRowSum A i₀)
    have hA_rad := realSpectralRadius_eq_of_forall_matrixRowSum_eq hIrr.nonneg fun k ↦ hall k i₀
    have hB_rad : B.realSpectralRadius = 2 * matrixRowSum A i₀ :=
      realSpectralRadius_eq_of_forall_matrixRowSum_eq hB_irr.nonneg fun k ↦ by
        rw [matrixRowSum_add_diagonal_rowSum, hall k i₀]
    rw [hB_rad, hA_rad, hmax, two_mul]
/-- `IsSymm.maxEigenvalue` form of `realSpectralRadius_add_diagonal_rowSum_le`. -/
theorem maxEigenvalue_add_diagonal_rowSum_le {A : Matrix V V ℝ}
    (hIrr : A.IsIrreducible) (hSymm : A.IsSymm) :
    (hSymm.add (Matrix.isSymm_diagonal (matrixRowSum A))).maxEigenvalue ≤
      hSymm.maxEigenvalue + maxRowSum A := by
  have hB_irr := isIrreducible_add_diagonal hIrr (matrixRowSum_nonneg hIrr.nonneg)
  rw [← (hSymm.add (Matrix.isSymm_diagonal _)).realSpectralRadius_eq_maxEigenvalue_of_nonneg
      hB_irr.nonneg, ← hSymm.realSpectralRadius_eq_maxEigenvalue_of_nonneg hIrr.nonneg]
  exact realSpectralRadius_add_diagonal_rowSum_le hIrr hSymm
/-- `IsSymm.maxEigenvalue` form of `realSpectralRadius_add_diagonal_rowSum_eq_iff`. -/
theorem maxEigenvalue_add_diagonal_rowSum_eq_iff {A : Matrix V V ℝ}
    (hIrr : A.IsIrreducible) (hSymm : A.IsSymm) :
    (hSymm.add (Matrix.isSymm_diagonal (matrixRowSum A))).maxEigenvalue =
      hSymm.maxEigenvalue + maxRowSum A ↔ ∀ i j : V, matrixRowSum A i = matrixRowSum A j := by
  have hB_irr := isIrreducible_add_diagonal hIrr (matrixRowSum_nonneg hIrr.nonneg)
  rw [← (hSymm.add (Matrix.isSymm_diagonal _)).realSpectralRadius_eq_maxEigenvalue_of_nonneg
      hB_irr.nonneg, ← hSymm.realSpectralRadius_eq_maxEigenvalue_of_nonneg hIrr.nonneg]
  exact realSpectralRadius_add_diagonal_rowSum_eq_iff hIrr hSymm
/-- Ordered `Fin n` specialization (`r_1 ≥ … ≥ r_n`): `λ(A + diag(r)) ≤ λ(A) + r_1`. -/
theorem realSpectralRadius_add_diagonal_rowSum_le_of_antitone {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hIrr : A.IsIrreducible) (hSymm : A.IsSymm)
    (hord : Antitone (matrixRowSum A)) :
    (A + Matrix.diagonal (matrixRowSum A)).realSpectralRadius ≤
      A.realSpectralRadius + matrixRowSum A ⟨0, hn⟩ := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [← maxRowSum_eq_zero_of_antitone hn hord]
  exact realSpectralRadius_add_diagonal_rowSum_le hIrr hSymm
/-- Ordered `Fin n` specialization (`r_1 ≥ … ≥ r_n`): equality holds iff all row sums are equal. -/
theorem realSpectralRadius_add_diagonal_rowSum_eq_iff_of_antitone {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hIrr : A.IsIrreducible) (hSymm : A.IsSymm)
    (hord : Antitone (matrixRowSum A)) :
    (A + Matrix.diagonal (matrixRowSum A)).realSpectralRadius =
      A.realSpectralRadius + matrixRowSum A ⟨0, hn⟩ ↔
        ∀ i j : Fin n, matrixRowSum A i = matrixRowSum A j := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [← maxRowSum_eq_zero_of_antitone hn hord]
  exact realSpectralRadius_add_diagonal_rowSum_eq_iff hIrr hSymm
end AddDiagonalRowSumBound

/-! ### 4. Sequence Majorization and Schur's Diagonal-Spectrum Majorization -/
section SchurMajorization
/-- Sequence majorization for finite real sequences `a : Fin r → ℝ` and `b : Fin s → ℝ`. -/
def SeqMajorizes {r s : ℕ} (a : Fin r → ℝ) (b : Fin s → ℝ) : Prop :=
  (∀ (k : ℕ) (hk : k ≤ min r s), 1 ≤ k →
    ∑ i : Fin k, b ⟨i.1, i.2.trans_le (hk.trans (min_le_right r s))⟩ ≤
      ∑ i : Fin k, a ⟨i.1, i.2.trans_le (hk.trans (min_le_left r s))⟩) ∧
    ∑ i : Fin r, a i = ∑ i : Fin s, b i
/-- Definitional unfolding of `SeqMajorizes`. -/
theorem seqMajorizes_def {r s : ℕ} (a : Fin r → ℝ) (b : Fin s → ℝ) :
    SeqMajorizes a b ↔
      (∀ (k : ℕ) (hk : k ≤ min r s), 1 ≤ k →
        ∑ i : Fin k, b ⟨i.1, i.2.trans_le (hk.trans (min_le_right r s))⟩ ≤
          ∑ i : Fin k, a ⟨i.1, i.2.trans_le (hk.trans (min_le_left r s))⟩) ∧
        ∑ i : Fin r, a i = ∑ i : Fin s, b i := by rw [SeqMajorizes]
/-- Logical characterization of `SeqMajorizes`. -/
@[simp, grind =] theorem seqMajorizes_iff {r s : ℕ} (a : Fin r → ℝ) (b : Fin s → ℝ) :
    SeqMajorizes a b ↔
      (∀ (k : ℕ) (hk : k ≤ min r s), 1 ≤ k →
        ∑ i : Fin k, b ⟨i.1, i.2.trans_le (hk.trans (min_le_right r s))⟩ ≤
          ∑ i : Fin k, a ⟨i.1, i.2.trans_le (hk.trans (min_le_left r s))⟩) ∧
        ∑ i : Fin r, a i = ∑ i : Fin s, b i := seqMajorizes_def a b
private lemma sum_fin_eq_prefixSum {n k : ℕ} (hk : k ≤ n) (x : Fin n → ℝ) :
    ∑ i : Fin k, x ⟨i.1, i.2.trans_le hk⟩ = TauCeti.prefixSum k x := by
  rw [TauCeti.prefixSum_def]
  refine Finset.sum_bij (fun (i : Fin k) _ ↦ (⟨i.1, i.2.trans_le hk⟩ : Fin n))
    (fun i _ ↦ by simp [i.2]) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun j hj ↦ ?_)
    (fun _ _ ↦ rfl)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact ⟨⟨j.1, hj⟩, Finset.mem_univ _, rfl⟩
/-- Equivalence between `SeqMajorizes a b` and `TauCeti.MajorizedBy b a` for antitone tuples. -/
theorem seqMajorizes_iff_majorizedBy {n : ℕ} {a b : Fin n → ℝ}
    (ha : Antitone a) (hb : Antitone b) : SeqMajorizes a b ↔ TauCeti.MajorizedBy b a := by
  rw [seqMajorizes_def, TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq,
    TauCeti.weaklySubmajorizedBy_def, TauCeti.decSort_eq_self_of_antitone ha,
    TauCeti.decSort_eq_self_of_antitone hb]
  refine ⟨fun ⟨hpre, hsum⟩ ↦ ⟨fun k ↦ ?_, hsum.symm⟩,
    fun ⟨hpre, hsum⟩ ↦ ⟨fun k hk _ ↦ ?_, hsum.symm⟩⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    · rcases le_or_gt k n with hkn | hnk
      · have h := hpre k (by simpa using hkn) hk0
        rwa [sum_fin_eq_prefixSum hkn, sum_fin_eq_prefixSum hkn] at h
      · rw [TauCeti.prefixSum_of_le hnk.le, TauCeti.prefixSum_of_le hnk.le, hsum]
  · have hkn : k ≤ n := by simpa using hk
    rw [sum_fin_eq_prefixSum hkn, sum_fin_eq_prefixSum hkn]; exact hpre k
/-- **Schur's majorization theorem** (unsorted finite-index form). -/
theorem isHermitian_diag_majorizedBy_eigenvalues {𝕜 V : Type*} [RCLike 𝕜] [Fintype V]
    [DecidableEq V] {A : Matrix V V 𝕜} (hA : A.IsHermitian) :
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    TauCeti.MajorizedBy (fun i ↦ RCLike.re (A (e i) (e i))) hA.eigenvalues₀ := by
  intro e
  have hdiag_mem : (fun k : V ↦ RCLike.re (A k k)) ∈
      convexHull ℝ (Set.range fun σ : Equiv.Perm V ↦ hA.eigenvalues ∘ σ) := by
    rw [← hA.range_re_diag_unitary_mul_mul_star]; exact ⟨1, by ext k; simp⟩
  have hfin_mem : (fun i : Fin (Fintype.card V) ↦ RCLike.re (A (e i) (e i))) ∈
      convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin (Fintype.card V)) ↦
        hA.eigenvalues₀ ∘ σ) := by
    let L : (V → ℝ) →ₗ[ℝ] (Fin (Fintype.card V) → ℝ) := LinearMap.funLeft ℝ ℝ e
    have himg : L '' Set.range (fun σ : Equiv.Perm V ↦ hA.eigenvalues ∘ σ) ⊆
        Set.range (fun σ : Equiv.Perm (Fin (Fintype.card V)) ↦ hA.eigenvalues₀ ∘ σ) := by
      rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩
      exact ⟨(e.trans σ).trans e.symm, by ext i; simp [L, Matrix.IsHermitian.eigenvalues, e]⟩
    refine convexHull_mono himg ?_
    rw [← L.image_convexHull]; exact ⟨fun k ↦ RCLike.re (A k k), hdiag_mem, rfl⟩
  obtain ⟨hpre, hsum⟩ :=
    (TauCeti.mem_convexHull_range_comp_perm_iff hA.eigenvalues₀_antitone).mp hfin_mem
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, TauCeti.weaklySubmajorizedBy_def,
    TauCeti.decSort_eq_self_of_antitone hA.eigenvalues₀_antitone, TauCeti.decSort_eq_comp_sortDesc]
  exact ⟨hpre, hsum⟩
/-- **Schur's majorization theorem** (`Fin n` ordered-diagonal form). -/
theorem isHermitian_eigenvalues_seqMajorizes_diag {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian)
    (hdiag : Antitone fun i : Fin n ↦ RCLike.re (A i i)) :
    SeqMajorizes
      (fun i : Fin n ↦ hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i))
      (fun i : Fin n ↦ RCLike.re (A i i)) := by
  have heig_anti :
      Antitone (fun i : Fin n ↦ hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)) :=
    fun _ _ hij ↦ hA.eigenvalues₀_antitone (by simpa using hij)
  rw [seqMajorizes_iff_majorizedBy heig_anti hdiag]
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  have hmaj : TauCeti.MajorizedBy (fun j ↦ RCLike.re (A (e j) (e j))) hA.eigenvalues₀ :=
    isHermitian_diag_majorizedBy_eigenvalues hA
  let τ : Fin n ≃ Fin (Fintype.card (Fin n)) :=
    (Fin.castOrderIso (Fintype.card_fin n).symm).toEquiv
  let d₀ : Fin (Fintype.card (Fin n)) → ℝ := fun j ↦ RCLike.re (A (e j) (e j))
  have h1 : TauCeti.MajorizedBy (d₀ ∘ τ) (hA.eigenvalues₀ ∘ τ) := by
    rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq] at hmaj ⊢
    rcases hmaj with ⟨hsub, hsum⟩
    refine ⟨TauCeti.weaklySubmajorizedBy_def.mpr fun k ↦ ?_,
      (τ.sum_comp d₀).trans (hsum.trans (τ.sum_comp hA.eigenvalues₀).symm)⟩
    have hcast_ps : ∀ u : Fin (Fintype.card (Fin n)) → ℝ,
        TauCeti.prefixSum k (u ∘ τ) = TauCeti.prefixSum k u := fun u ↦ by
      simp only [TauCeti.prefixSum_def, Function.comp_apply]
      exact Finset.sum_bij (fun (i : Fin n) _ ↦ τ i) (fun _ hi ↦ by simp_all [τ])
        (fun _ _ _ _ h ↦ τ.injective h)
        (fun j hj ↦ ⟨τ.symm j, by simp_all [τ], τ.apply_symm_apply j⟩) (fun _ _ ↦ rfl)
    have hcast_sort : ∀ u : Fin (Fintype.card (Fin n)) → ℝ,
        TauCeti.decSort (u ∘ τ) = TauCeti.decSort u ∘ τ := fun u ↦ by
      have hanti : Antitone (TauCeti.decSort u ∘ τ) := fun _ _ hab ↦
        TauCeti.decSort_antitone u (by simpa [τ] using hab)
      obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort u
      have hperm : TauCeti.decSort u ∘ τ = (u ∘ τ) ∘ ((τ.trans σ).trans τ.symm) := by
        ext i; simp [hσ]
      rw [← TauCeti.decSort_eq_self_of_antitone hanti, hperm, TauCeti.decSort_comp_perm]
    rw [hcast_sort, hcast_sort, hcast_ps, hcast_ps]
    exact TauCeti.weaklySubmajorizedBy_def.mp hsub k
  let ρ : Equiv.Perm (Fin n) := τ.trans e
  have hcomp : (fun i : Fin n ↦ RCLike.re (A i i)) = (d₀ ∘ τ) ∘ ρ.symm := by ext i; simp [d₀, ρ]
  change TauCeti.MajorizedBy (fun i : Fin n ↦ RCLike.re (A i i)) (hA.eigenvalues₀ ∘ τ)
  rw [hcomp]; exact h1.comp_perm_left ρ.symm
/-- **Schur's majorization theorem for positive semidefinite Hermitian matrices**. -/
theorem posSemidef_eigenvalues_seqMajorizes_diag {𝕜 : Type*} [RCLike 𝕜] [PartialOrder 𝕜]
    {n : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜} (hPSD : A.PosSemidef)
    (hdiag : Antitone fun i : Fin n ↦ RCLike.re (A i i)) :
    SeqMajorizes
      (fun i : Fin n ↦ hPSD.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i))
      (fun i : Fin n ↦ RCLike.re (A i i)) :=
  isHermitian_eigenvalues_seqMajorizes_diag hPSD.isHermitian hdiag
/-- Every diagonal entry of a real symmetric matrix is bounded above by `hSymm.maxEigenvalue`. -/
theorem apply_self_le_maxEigenvalue {V : Type*} [Fintype V]
    {B : Matrix V V ℝ} (hSymm : B.IsSymm) (i : V) : B i i ≤ hSymm.maxEigenvalue := by
  classical
  let v : V → ℝ := Pi.single i 1
  have hv_dot : v ⬝ᵥ v = 1 := by
    simp only [v, dotProduct]; rw [Finset.sum_eq_single i]; · simp
    · intro j _ hji; simp [hji]
    · simp
  have hBv : v ⬝ᵥ (B *ᵥ v) = B i i := by
    simp only [v, dotProduct, Matrix.mulVec]; rw [Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same, one_mul]; rw [Finset.sum_eq_single i]; · simp
      · intro j _ hji; simp [hji]
      · simp
    · intro j _ hji; simp [hji]
    · simp
  have hle := hSymm.dotProduct_mulVec_le_maxEigenvalue_mul v; rwa [hBv, hv_dot, mul_one] at hle
/-- Every diagonal entry of a positive semidefinite real matrix `B` is at most `λ(B)`. -/
theorem apply_self_le_realSpectralRadius_of_posSemidef {V : Type*} [Fintype V]
    {B : Matrix V V ℝ} (hPSD : B.PosSemidef) (i : V) : B i i ≤ B.realSpectralRadius := by
  have hSymm : B.IsSymm := Matrix.isHermitian_iff_isSymm.mp hPSD.isHermitian
  exact (apply_self_le_maxEigenvalue hSymm i).trans hSymm.maxEigenvalue_le_realSpectralRadius
end SchurMajorization

/-! ### 5. Pairwise Row-Sum and Weighted-Row-Sum Bound for `A + diag(r)` -/
section MadenTypeBound
/-- An irreducible real matrix on `[Nonempty V]` with zero diagonal forces `Nontrivial V`. -/
theorem nontrivial_of_isIrreducible_of_diag_zero {V : Type*} [Nonempty V] {A : Matrix V V ℝ}
    (hIrr : A.IsIrreducible) (hDiag : ∀ i, A i i = 0) : Nontrivial V := by
  obtain ⟨i₀⟩ := ‹Nonempty V›; by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot; obtain ⟨p, hp⟩ := hIrr.connected i₀ i₀
  cases p with
  | nil => simp at hp
  | @cons b _ _ e =>
    have hpos : 0 < A b i₀ := e.down
    rw [Subsingleton.elim b i₀, hDiag i₀] at hpos; exact lt_irrefl 0 hpos

variable {V : Type*} [Fintype V]
/-- Pairwise bound $\frac{r_i + r_j + \sqrt{(r_i - r_j)^2 + 4 s_i s_j / (r_i r_j)}}{2}$. -/
noncomputable def madenPairVal (A : Matrix V V ℝ) (i j : V) : ℝ :=
  (matrixRowSum A i + matrixRowSum A j +
    Real.sqrt ((matrixRowSum A i - matrixRowSum A j) ^ 2 +
      4 * weightedRowSum A i * weightedRowSum A j / (matrixRowSum A i * matrixRowSum A j))) / 2
/-- Definitional unfolding of `madenPairVal`. -/
theorem madenPairVal_def (A : Matrix V V ℝ) (i j : V) :
    madenPairVal A i j =
      (matrixRowSum A i + matrixRowSum A j +
        Real.sqrt ((matrixRowSum A i - matrixRowSum A j) ^ 2 +
          4 * weightedRowSum A i * weightedRowSum A j / (matrixRowSum A i * matrixRowSum A j))) /
        2 := by rw [madenPairVal]
/-- Evaluation of `madenPairVal`. -/
@[simp, grind =] theorem madenPairVal_apply (A : Matrix V V ℝ) (i j : V) :
    madenPairVal A i j =
      (matrixRowSum A i + matrixRowSum A j +
        Real.sqrt ((matrixRowSum A i - matrixRowSum A j) ^ 2 +
          4 * weightedRowSum A i * weightedRowSum A j / (matrixRowSum A i * matrixRowSum A j))) /
        2 := madenPairVal_def A i j
/-- Symmetry of `madenPairVal A i j` in `i` and `j`. -/
theorem madenPairVal_symm (A : Matrix V V ℝ) (i j : V) :
    madenPairVal A i j = madenPairVal A j i := by
  rw [madenPairVal_def, madenPairVal_def]; congr 2; · ring
  congr 1; ring
/-- Maximum pairwise bound $\max_{i, j} \mathrm{madenPairVal}(A, i, j)$ on `[Nonempty V]`. -/
noncomputable def madenBound [Nonempty V] (A : Matrix V V ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : V × V ↦ madenPairVal A p.1 p.2
/-- Definitional unfolding of `madenBound`. -/
theorem madenBound_def [Nonempty V] (A : Matrix V V ℝ) :
    madenBound A = Finset.univ.sup' Finset.univ_nonempty fun p : V × V ↦ madenPairVal A p.1 p.2 :=
  by rw [madenBound]
/-- Every pair `(i, j)` is bounded above by `madenBound A`. -/
theorem madenPairVal_le_madenBound [Nonempty V] (A : Matrix V V ℝ) (i j : V) :
    madenPairVal A i j ≤ madenBound A :=
  Finset.le_sup' (fun p : V × V ↦ madenPairVal A p.1 p.2) (Finset.mem_univ (i, j))
/-- Reindexing compatibility for `madenPairVal`. -/
theorem madenPairVal_reindex {W : Type*} [Fintype W] (e : V ≃ W) (A : Matrix V V ℝ)
    (i j : W) : madenPairVal (Matrix.reindex e e A) i j = madenPairVal A (e.symm i) (e.symm j) := by
  rw [madenPairVal_def, madenPairVal_def]; simp only [matrixRowSum_reindex, weightedRowSum_reindex]
/-- Reindexing compatibility for `madenBound`. -/
theorem madenBound_reindex {W : Type*} [Fintype W] [Nonempty V] [Nonempty W]
    (e : V ≃ W) (A : Matrix V V ℝ) : madenBound (Matrix.reindex e e A) = madenBound A := by
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ ?_)
    (Finset.sup'_le Finset.univ_nonempty _ fun q _ ↦ ?_)
  · rw [madenPairVal_reindex]; exact madenPairVal_le_madenBound A _ _
  · have h := madenPairVal_le_madenBound (Matrix.reindex e e A) (e q.1) (e q.2)
    rwa [madenPairVal_reindex, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
/-- On the diagonal `i = j`, `madenPairVal A i i = r_i + s_i / r_i`. -/
theorem madenPairVal_self {A : Matrix V V ℝ} {i : V} (hr : 0 < matrixRowSum A i)
    (hs : 0 ≤ weightedRowSum A i) :
    madenPairVal A i i = matrixRowSum A i + weightedRowSum A i / matrixRowSum A i := by
  have hsq : (matrixRowSum A i - matrixRowSum A i) ^ 2 +
      4 * weightedRowSum A i * weightedRowSum A i / (matrixRowSum A i * matrixRowSum A i) =
        (2 * weightedRowSum A i / matrixRowSum A i) ^ 2 := by
    have hne : matrixRowSum A i ≠ 0 := hr.ne'; field_simp; ring
  rw [madenPairVal_def, hsq, Real.sqrt_sq (div_nonneg (mul_nonneg zero_le_two hs) hr.le)]; ring
/-- For an irreducible real matrix, every `weightedRowSum A i` is positive. -/
theorem weightedRowSum_pos_of_isIrreducible {A : Matrix V V ℝ}
    (hIrr : A.IsIrreducible) (i : V) : 0 < weightedRowSum A i := by
  have hr_pos : 0 < matrixRowSum A i := matrixRowSum_pos_of_isIrreducible hIrr i
  rw [matrixRowSum_def] at hr_pos
  obtain ⟨j, _, haj⟩ := (Finset.sum_pos_iff_of_nonneg fun k _ ↦ hIrr.nonneg i k).mp hr_pos
  rw [weightedRowSum_def]
  exact Finset.sum_pos'
    (fun k _ ↦ mul_nonneg (hIrr.nonneg i k) (matrixRowSum_pos_of_isIrreducible hIrr k).le)
    ⟨j, Finset.mem_univ j, mul_pos haj (matrixRowSum_pos_of_isIrreducible hIrr j)⟩
/-- Row sum of `diag(r)⁻¹ * (A + diag(r)) * diag(r)` at vertex `i`. -/
theorem matrixRowSum_conj_add_diagonal [DecidableEq V] {A : Matrix V V ℝ}
    (hIrr : A.IsIrreducible) (i : V) :
    matrixRowSum
      (Matrix.diagonal (matrixRowSum A)⁻¹ * (A + Matrix.diagonal (matrixRowSum A)) *
        Matrix.diagonal (matrixRowSum A)) i =
        matrixRowSum A i + weightedRowSum A i / matrixRowSum A i := by
  have hr_ne : matrixRowSum A i ≠ 0 := (matrixRowSum_pos_of_isIrreducible hIrr i).ne'
  rw [matrixRowSum_conj_diagonal]
  have hsum : ∑ j : V, (A + Matrix.diagonal (matrixRowSum A)) i j * matrixRowSum A j =
      matrixRowSum A i * matrixRowSum A i + weightedRowSum A i := by
    simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
    rw [← weightedRowSum_def, add_comm]; congr 1; rw [Finset.sum_eq_single i]; · simp
    · intro j _ hji; simp [Matrix.diagonal_apply_ne _ hji.symm]
    · simp
  rw [hsum]; field_simp
/-- Pairwise row-sum / weighted-row-sum upper bound on `(A + diag(r)).realSpectralRadius`. -/
theorem realSpectralRadius_add_diagonal_le_madenBound [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℝ} (hIrr : A.IsIrreducible) (hDiag : ∀ i, A i i = 0)
    (hPSD : (A + Matrix.diagonal (matrixRowSum A)).PosSemidef) :
    (A + Matrix.diagonal (matrixRowSum A)).realSpectralRadius ≤ madenBound A := by
  let r := matrixRowSum A; have hr_pos : ∀ k, 0 < r k := matrixRowSum_pos_of_isIrreducible hIrr
  let B := A + Matrix.diagonal r
  have hnt : Nontrivial V := nontrivial_of_isIrreducible_of_diag_zero hIrr hDiag
  let C := Matrix.diagonal r⁻¹ * B * Matrix.diagonal r
  have hC_irr : C.IsIrreducible :=
    isIrreducible_conj_diagonal (isIrreducible_add_diagonal hIrr fun k ↦ (hr_pos k).le) hr_pos
  obtain ⟨y, hy_pos, hy_eig⟩ := exists_pos_right_eigenvector_of_isIrreducible hC_irr
  rw [realSpectralRadius_conj_diagonal hr_pos] at hy_eig
  obtain ⟨i, -, hi_max⟩ := Finset.exists_max_image Finset.univ y Finset.univ_nonempty
  have hyi_pos : 0 < y i := hy_pos i; let x : V → ℝ := (y i)⁻¹ • y
  have hxi : x i = 1 := inv_mul_cancel₀ hyi_pos.ne'
  have hx_le_one : ∀ k, x k ≤ 1 := fun k ↦
    (inv_mul_le_iff₀ hyi_pos).mpr (by linarith [hi_max k (Finset.mem_univ k)])
  have hx_eig : C *ᵥ x = B.realSpectralRadius • x := by
    change C *ᵥ ((y i)⁻¹ • y) = B.realSpectralRadius • ((y i)⁻¹ • y)
    rw [Matrix.mulVec_smul, hy_eig, smul_comm]
  have hne_nonempty : (Finset.univ.erase i).Nonempty := by
    obtain ⟨j₀, hj₀⟩ := exists_ne i; exact ⟨j₀, Finset.mem_erase.mpr ⟨hj₀, Finset.mem_univ j₀⟩⟩
  obtain ⟨j, _, hj_max⟩ := Finset.exists_max_image (Finset.univ.erase i) x hne_nonempty
  have hCx : ∀ u : V,
      (C *ᵥ x) u = r u * x u + (r u)⁻¹ * ∑ k ∈ Finset.univ.erase u, A u k * r k * x k := fun u ↦ by
    simp only [C, Matrix.mulVec, dotProduct, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Pi.inv_apply, B, Matrix.add_apply]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u)]
    have hdiag_u : (r u)⁻¹ * (A u u + Matrix.diagonal r u u) * r u * x u = r u * x u := by
      have hne : r u ≠ 0 := (hr_pos u).ne'; rw [hDiag u, zero_add, Matrix.diagonal_apply_eq]
      field_simp
    have hoff_u : ∑ k ∈ Finset.univ.erase u,
        (r u)⁻¹ * (A u k + Matrix.diagonal r u k) * r k * x k =
          (r u)⁻¹ * ∑ k ∈ Finset.univ.erase u, A u k * r k * x k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Matrix.diagonal_apply_ne _ (Finset.mem_erase.mp hk).1.symm, add_zero]; ring
    rw [add_comm, hdiag_u, hoff_u]
  have hs_erase : ∀ u : V, ∑ k ∈ Finset.univ.erase u, A u k * r k = weightedRowSum A u := fun u ↦ by
    rw [weightedRowSum_def, ← Finset.sum_erase_add _ _ (Finset.mem_univ u), hDiag u, zero_mul,
      add_zero]
  have hineq_i : B.realSpectralRadius - r i ≤ x j * weightedRowSum A i / r i := by
    have hi_eq := congrFun hx_eig i
    rw [hCx i, Pi.smul_apply, smul_eq_mul, hxi, mul_one, mul_one] at hi_eq
    have hsum_le : ∑ k ∈ Finset.univ.erase i, A i k * r k * x k ≤ x j * weightedRowSum A i := by
      rw [← hs_erase i, Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
      calc A i k * r k * x k ≤ A i k * r k * x j :=
            mul_le_mul_of_nonneg_left (hj_max k hk) (mul_nonneg (hIrr.nonneg i k) (hr_pos k).le)
        _ = x j * (A i k * r k) := by ring
    have hinv_le := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (hr_pos i).le)
    have hdiv_eq : (r i)⁻¹ * (x j * weightedRowSum A i) = x j * weightedRowSum A i / r i := by ring
    linarith
  have hineq_j : (B.realSpectralRadius - r j) * x j ≤ weightedRowSum A j / r j := by
    have hj_eq := congrFun hx_eig j; rw [hCx j, Pi.smul_apply, smul_eq_mul] at hj_eq
    have hsum_le : ∑ k ∈ Finset.univ.erase j, A j k * r k * x k ≤ weightedRowSum A j := by
      rw [← hs_erase j]; refine Finset.sum_le_sum fun k _ ↦ ?_
      exact mul_le_of_le_one_right (mul_nonneg (hIrr.nonneg j k) (hr_pos k).le) (hx_le_one k)
    have hinv_le := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (hr_pos j).le)
    have hdiv_eq : (r j)⁻¹ * weightedRowSum A j = weightedRowSum A j / r j := by ring
    linarith
  have hlam_ge : ∀ u : V, 0 ≤ B.realSpectralRadius - r u := fun u ↦ by
    have hBu : B u u = r u := by simp [B, hDiag u]
    linarith [apply_self_le_realSpectralRadius_of_posSemidef hPSD u]
  have hprod : (B.realSpectralRadius - r i) * (B.realSpectralRadius - r j) ≤
      weightedRowSum A i * weightedRowSum A j / (r i * r j) := by
    have h1 := mul_le_mul_of_nonneg_right hineq_i (hlam_ge j)
    have h2 : (x j * weightedRowSum A i / r i) * (B.realSpectralRadius - r j) =
        (weightedRowSum A i / r i) * ((B.realSpectralRadius - r j) * x j) := by ring
    have h3 : 0 ≤ weightedRowSum A i / r i :=
      div_nonneg (weightedRowSum_nonneg hIrr.nonneg i) (hr_pos i).le
    exact (h1.trans (h2 ▸ mul_le_mul_of_nonneg_left hineq_j h3)).trans_eq (div_mul_div_comm _ _ _ _)
  let disc : ℝ := (r i - r j) ^ 2 + 4 * weightedRowSum A i * weightedRowSum A j / (r i * r j)
  have hsq_le : (2 * B.realSpectralRadius - (r i + r j)) ^ 2 ≤ disc := by
    dsimp only [disc]
    have h4_mul : 4 * (weightedRowSum A i * weightedRowSum A j / (r i * r j)) =
        4 * weightedRowSum A i * weightedRowSum A j / (r i * r j) := by ring
    have hid : (2 * B.realSpectralRadius - (r i + r j)) ^ 2 - (r i - r j) ^ 2 =
        4 * ((B.realSpectralRadius - r i) * (B.realSpectralRadius - r j)) := by ring
    linarith
  have htwo_le : 2 * B.realSpectralRadius - (r i + r j) ≤ Real.sqrt disc := by
    rcases le_or_gt (2 * B.realSpectralRadius - (r i + r j)) 0 with hneg | hpos
    · exact hneg.trans (Real.sqrt_nonneg _)
    · rw [← Real.sqrt_sq hpos.le]; exact Real.sqrt_le_sqrt hsq_le
  have hpair_le : B.realSpectralRadius ≤ madenPairVal A i j := by
    rw [madenPairVal_def]; change B.realSpectralRadius ≤ (r i + r j + Real.sqrt disc) / 2; linarith
  exact hpair_le.trans (madenPairVal_le_madenBound A i j)
/-- Sharp equality characterization: `(A + diag(r)).realSpectralRadius = madenBound A` holds iff
`r_i + s_i / r_i` is constant across all `i : V`. -/
theorem realSpectralRadius_add_diagonal_eq_madenBound_iff [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℝ} (hIrr : A.IsIrreducible) :
    (A + Matrix.diagonal (matrixRowSum A)).realSpectralRadius = madenBound A ↔
      ∀ i j : V,
        matrixRowSum A i + weightedRowSum A i / matrixRowSum A i =
          matrixRowSum A j + weightedRowSum A j / matrixRowSum A j := by
  let r := matrixRowSum A; have hr_pos : ∀ k, 0 < r k := matrixRowSum_pos_of_isIrreducible hIrr
  have hs_pos : ∀ k, 0 < weightedRowSum A k := weightedRowSum_pos_of_isIrreducible hIrr
  let B := A + Matrix.diagonal r; let C := Matrix.diagonal r⁻¹ * B * Matrix.diagonal r
  have hC_irr : C.IsIrreducible :=
    isIrreducible_conj_diagonal (isIrreducible_add_diagonal hIrr fun k ↦ (hr_pos k).le) hr_pos
  have hC_rad : C.realSpectralRadius = B.realSpectralRadius :=
    realSpectralRadius_conj_diagonal hr_pos
  have hC_row : ∀ k : V, matrixRowSum C k = r k + weightedRowSum A k / r k :=
    matrixRowSum_conj_add_diagonal hIrr
  have hmaxC_le : maxRowSum C ≤ madenBound A := Finset.sup'_le Finset.univ_nonempty _ fun u _ ↦ by
    rw [hC_row u, ← madenPairVal_self (hr_pos u) (hs_pos u).le]
    exact madenPairVal_le_madenBound A u u
  refine ⟨fun heq i j ↦ ?_, fun hconst ↦ ?_⟩
  · have hC_eq_max : C.realSpectralRadius = maxRowSum C :=
      le_antisymm (realSpectralRadius_le_maxRowSum hC_irr.nonneg)
        (by linarith [hC_rad, heq, hmaxC_le])
    have hall :=
      (realSpectralRadius_eq_maxRowSum_iff_forall_matrixRowSum_eq hC_irr).mp hC_eq_max i j
    rwa [hC_row i, hC_row j] at hall
  · obtain ⟨i₀⟩ := ‹Nonempty V›; set c : ℝ := r i₀ + weightedRowSum A i₀ / r i₀
    have hc_eq : ∀ u : V, r u + weightedRowSum A u / r u = c := fun u ↦ hconst u i₀
    have hB_eq_c : B.realSpectralRadius = c := by
      rw [← hC_rad]; exact realSpectralRadius_eq_of_forall_matrixRowSum_eq hC_irr.nonneg fun u ↦ by
        rw [hC_row u, hc_eq u]
    have hpair_eq_c : ∀ u w : V, madenPairVal A u w = c := fun u w ↦ by
      have hsu : weightedRowSum A u / r u = c - r u := eq_sub_of_add_eq' (hc_eq u)
      have hsw : weightedRowSum A w / r w = c - r w := eq_sub_of_add_eq' (hc_eq w)
      have hcu : 0 < c - r u := hsu ▸ div_pos (hs_pos u) (hr_pos u)
      have hcw : 0 < c - r w := hsw ▸ div_pos (hs_pos w) (hr_pos w)
      have hradicand :
          (r u - r w) ^ 2 + 4 * weightedRowSum A u * weightedRowSum A w / (r u * r w) =
            (2 * c - r u - r w) ^ 2 := by
        have hdiv : 4 * weightedRowSum A u * weightedRowSum A w / (r u * r w) =
            4 * (weightedRowSum A u / r u) * (weightedRowSum A w / r w) := by field_simp
        rw [hdiv, hsu, hsw]; ring
      rw [madenPairVal_def]; change (r u + r w + Real.sqrt _) / 2 = c
      rw [hradicand, Real.sqrt_sq (by linarith)]; ring
    have hmaden_eq_c : madenBound A = c := le_antisymm
      (Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ (hpair_eq_c p.1 p.2).le)
      (by have hle0 := madenPairVal_le_madenBound A i₀ i₀; rwa [hpair_eq_c i₀ i₀] at hle0)
    rw [hB_eq_c, hmaden_eq_c]
/-- Sufficiency of equal row sums for equality in `realSpectralRadius_add_diagonal_le_madenBound`.
-/
theorem realSpectralRadius_add_diagonal_eq_madenBound_of_rowSum_eq [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℝ} (hIrr : A.IsIrreducible)
    (hrow : ∀ i j : V, matrixRowSum A i = matrixRowSum A j) :
    (A + Matrix.diagonal (matrixRowSum A)).realSpectralRadius = madenBound A := by
  rw [realSpectralRadius_add_diagonal_eq_madenBound_iff hIrr]; intro i j
  have hsq : ∀ u : V, weightedRowSum A u = matrixRowSum A u * matrixRowSum A u := fun u ↦
    calc weightedRowSum A u
        = ∑ k : V, A u k * matrixRowSum A k := weightedRowSum_def A u
      _ = ∑ k : V, A u k * matrixRowSum A u := Finset.sum_congr rfl fun k _ ↦ by rw [hrow k u]
      _ = matrixRowSum A u * matrixRowSum A u := by rw [← Finset.sum_mul, ← matrixRowSum_def]
  rw [hsq i, hsq j, mul_div_cancel_right₀ _ (matrixRowSum_pos_of_isIrreducible hIrr i).ne',
    mul_div_cancel_right₀ _ (matrixRowSum_pos_of_isIrreducible hIrr j).ne', hrow i j]
/-- Counterexample showing equal row sums are not necessary for equality in
`realSpectralRadius_add_diagonal_le_madenBound`: $A(S_3)$ ordered with row sums $(2, 1, 1)$. -/
theorem thm34_equality_counterexample :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A.IsIrreducible ∧ (∀ i, A i i = 0) ∧ Antitone (matrixRowSum A) ∧
      (A + Matrix.diagonal (matrixRowSum A)).PosSemidef ∧
      (A + Matrix.diagonal (matrixRowSum A)).realSpectralRadius = madenBound A ∧
      ¬ ∀ i j : Fin 3, matrixRowSum A i = matrixRowSum A j := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 1; 1, 0, 0; 1, 0, 0]
  have hnn : ∀ i j : Fin 3, 0 ≤ A i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A]
  have hIrr : A.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos hnn]; have hA1 : A ^ 1 = A := pow_one A
    have hA2 : A ^ 2 = !![2, 0, 0; 0, 1, 1; 0, 1, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_three, A]
      norm_num
    intro i j; by_cases h : (i = 0) = (j = 0)
    · refine ⟨2, by decide, ?_⟩; rw [hA2]; fin_cases i <;> fin_cases j <;> simp_all
    · exact ⟨1, by decide, by rw [hA1]; fin_cases i <;> fin_cases j <;> simp_all [A]⟩
  have hDiag : ∀ i : Fin 3, A i i = 0 := fun i ↦ by fin_cases i <;> simp [A]
  have hr : matrixRowSum A = ![2, 1, 1] := by
    ext i; fin_cases i <;> simp [Fin.sum_univ_three, A]; norm_num
  have hord : Antitone (matrixRowSum A) := by
    intro i j hij; rw [congrFun hr i, congrFun hr j]; fin_cases i <;> fin_cases j <;> simp_all
  have hs : weightedRowSum A = ![2, 2, 2] := by
    ext i; rw [weightedRowSum_def, hr]; fin_cases i <;> simp [Fin.sum_univ_three, A]; norm_num
  have hPSD : (A + Matrix.diagonal (matrixRowSum A)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨?_, fun x ↦ ?_⟩
    · rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, hr]
    · have hsum : star x ⬝ᵥ ((A + Matrix.diagonal (matrixRowSum A)) *ᵥ x) =
          (x 0 + x 1) ^ 2 + (x 0 + x 2) ^ 2 := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.add_apply,
          hr, A, Matrix.diagonal_apply]
        norm_num; ring
      rw [hsum]; positivity
  have heq : (A + Matrix.diagonal (matrixRowSum A)).realSpectralRadius = madenBound A := by
    rw [realSpectralRadius_add_diagonal_eq_madenBound_iff hIrr]
    intro i j; rw [congrFun hr i, congrFun hr j, congrFun hs i, congrFun hs j]
    fin_cases i <;> fin_cases j <;> norm_num
  have hne : ¬ ∀ i j : Fin 3, matrixRowSum A i = matrixRowSum A j := fun hall ↦ by
    have h01 := hall 0 1; rw [congrFun hr 0, congrFun hr 1] at h01; norm_num at h01
  exact ⟨A, hIrr, hDiag, hord, hPSD, heq, hne⟩
end MadenTypeBound

/-! ### 6. Parameterized Diagonal/Off-Diagonal Bound for Nonnegative Matrices -/
section HongYouBound
/-- Largest diagonal entry $M = \max_l A_{ll}$ (`0` for `n = 0`). -/
def maxDiag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if hn : 0 < n then Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun l : Fin n ↦ A l l else 0
/-- Definitional unfolding of `maxDiag`. -/
theorem maxDiag_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    maxDiag A =
      if hn : 0 < n then Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun l : Fin n ↦ A l l
      else 0 := by rw [maxDiag]
/-- Every diagonal entry `A l l` is bounded above by `maxDiag A`. -/
theorem apply_self_le_maxDiag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (l : Fin n) :
    A l l ≤ maxDiag A := by
  rw [maxDiag_def]; split_ifs with hn
  · exact Finset.le_sup' (fun k : Fin n ↦ A k k) (Finset.mem_univ l)
  · exact False.elim (hn l.pos)
/-- Nonnegativity of `maxDiag` for entrywise nonnegative matrices. -/
theorem maxDiag_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ u v, 0 ≤ A u v) :
    0 ≤ maxDiag A := by
  rw [maxDiag_def]; split_ifs with hn
  · exact (hA ⟨0, hn⟩ ⟨0, hn⟩).trans (Finset.le_sup' (fun k : Fin n ↦ A k k) (Finset.mem_univ _))
  · exact le_rfl
/-- For a nonnegative matrix `A` on `Fin n` (`n > 0`), `maxDiag A ≤ maxRowSum A`. -/
theorem maxDiag_le_maxRowSum {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ u v, 0 ≤ A u v) :
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    maxDiag A ≤ maxRowSum A := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; rw [maxDiag_def]; split_ifs
  refine Finset.sup'_le _ _ fun l _ ↦ ?_
  have hle_row : A l l ≤ matrixRowSum A l := by
    rw [matrixRowSum_def]; exact Finset.single_le_sum (fun j _ ↦ hA l j) (Finset.mem_univ l)
  exact hle_row.trans (le_maxRowSum A l)
/-- Largest off-diagonal entry $N = \max_{l \ne k} A_{lk}$ (`0` when `n ≤ 1`). -/
def maxOffDiag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if hn : 2 ≤ n then
    (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2).sup'
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩ fun p ↦ A p.1 p.2
  else 0
/-- Definitional unfolding of `maxOffDiag`. -/
theorem maxOffDiag_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    maxOffDiag A =
      if hn : 2 ≤ n then
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2).sup'
          ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩ fun p ↦ A p.1 p.2
      else 0 := by rw [maxOffDiag]
/-- Every off-diagonal entry `A l k` (`l ≠ k`) is bounded above by `maxOffDiag A`. -/
theorem apply_le_maxOffDiag_of_ne {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {l k : Fin n}
    (hlk : l ≠ k) : A l k ≤ maxOffDiag A := by
  have hn : 2 ≤ n := by
    by_contra hlt; exact hlk ((Fin.subsingleton_iff_le_one.mpr (by omega)).elim l k)
  rw [maxOffDiag_def]; split_ifs
  exact Finset.le_sup' (fun p : Fin n × Fin n ↦ A p.1 p.2)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (l, k), hlk⟩)
/-- Nonnegativity of `maxOffDiag` for entrywise nonnegative matrices. -/
theorem maxOffDiag_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ u v, 0 ≤ A u v) :
    0 ≤ maxOffDiag A := by
  rw [maxOffDiag_def]; split_ifs with hn
  · let u₀ : Fin n := ⟨0, by omega⟩; let u₁ : Fin n := ⟨1, by omega⟩
    have h01 : u₀ ≠ u₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [u₀, u₁] at this; omega
    exact (hA u₀ u₁).trans (Finset.le_sup' (fun p : Fin n × Fin n ↦ A p.1 p.2)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (u₀, u₁), h01⟩))
  · exact le_rfl
/-- Every irreducible matrix on `Fin n` with `2 ≤ n` has `0 < maxOffDiag A`. -/
theorem maxOffDiag_pos_of_isIrreducible {n : ℕ} (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hIrr : A.IsIrreducible) : 0 < maxOffDiag A := by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  obtain ⟨p, _⟩ := hIrr.connected i₀ i₁; by_contra hle; push Not at hle
  have hoff_zero : ∀ u v : Fin n, u ≠ v → A u v = 0 := fun u v huv ↦
    le_antisymm ((apply_le_maxOffDiag_of_ne A huv).trans hle) (hIrr.nonneg u v)
  have hreach : ∀ {u v : Fin n}, @Quiver.Path (Fin n) A.toQuiver u v → u = v := by
    let _ : Quiver (Fin n) := A.toQuiver; intro u v path; induction path with
    | nil => rfl
    | @cons c d _ edge ih =>
      subst ih; by_contra hcd; have hpos : 0 < A u d := edge.down
      rw [hoff_zero u d hcd] at hpos; exact lt_irrefl 0 hpos
  exact h01 (hreach p)
/-- Parameterized diagonal/off-diagonal upper bound (`0`-indexed `i : Fin n` corresponds to
$1$-indexed $i + 1 \in \{1, \ldots, n\}$). -/
noncomputable def hongYouBound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  (matrixRowSum A i + maxDiag A - maxOffDiag A +
    Real.sqrt ((matrixRowSum A i + maxOffDiag A - maxDiag A) ^ 2 +
      4 * (i.1 : ℝ) * (matrixRowSum A ⟨0, i.pos⟩ - matrixRowSum A i) * maxOffDiag A)) / 2
/-- Definitional unfolding of `hongYouBound`. -/
theorem hongYouBound_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    hongYouBound A i =
      (matrixRowSum A i + maxDiag A - maxOffDiag A +
        Real.sqrt ((matrixRowSum A i + maxOffDiag A - maxDiag A) ^ 2 +
          4 * (i.1 : ℝ) * (matrixRowSum A ⟨0, i.pos⟩ - matrixRowSum A i) * maxOffDiag A)) / 2 := by
  rw [hongYouBound]
/-- Evaluation of `hongYouBound`. -/
@[simp, grind =] theorem hongYouBound_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    hongYouBound A i =
      (matrixRowSum A i + maxDiag A - maxOffDiag A +
        Real.sqrt ((matrixRowSum A i + maxOffDiag A - maxDiag A) ^ 2 +
          4 * (i.1 : ℝ) * (matrixRowSum A ⟨0, i.pos⟩ - matrixRowSum A i) * maxOffDiag A)) / 2 :=
  hongYouBound_def A i
/-- When `matrixRowSum A i = matrixRowSum A ⟨0, i.pos⟩`, `hongYouBound A i` equals `r_0`. -/
theorem hongYouBound_eq_rowSum_zero_of_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ u v, 0 ≤ A u v) (hord : Antitone (matrixRowSum A)) {i : Fin n}
    (hri : matrixRowSum A i = matrixRowSum A ⟨0, i.pos⟩) :
    hongYouBound A i = matrixRowSum A ⟨0, i.pos⟩ := by
  let _ : Nonempty (Fin n) := ⟨⟨0, i.pos⟩⟩
  have hM_le : maxDiag A ≤ matrixRowSum A ⟨0, i.pos⟩ := by
    rw [← maxRowSum_eq_zero_of_antitone i.pos hord]; exact maxDiag_le_maxRowSum i.pos hA
  have hpos : 0 ≤ matrixRowSum A ⟨0, i.pos⟩ + maxOffDiag A - maxDiag A := by
    linarith [maxOffDiag_nonneg hA]
  rw [hongYouBound_def, hri, sub_self, mul_zero, zero_mul, add_zero, Real.sqrt_sq hpos]; ring
/-- Specialization of `hongYouBound_eq_rowSum_zero_of_eq` at `i = ⟨0, hn⟩`. -/
theorem hongYouBound_zero {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ u v, 0 ≤ A u v) (hord : Antitone (matrixRowSum A)) :
    hongYouBound A ⟨0, hn⟩ = matrixRowSum A ⟨0, hn⟩ :=
  hongYouBound_eq_rowSum_zero_of_eq hA hord rfl
/-- Extremal two-block conditions for equality in `realSpectralRadius_le_hongYouBound`. -/
structure IsHongYouExtremalBlock {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : Prop where
  /-- Every diagonal entry in the upper-left block `{l | l < i}` equals `maxDiag A`. -/
  diag_eq : ∀ l : Fin n, l < i → A l l = maxDiag A
  /-- Every off-diagonal entry in the upper-left block `{l | l < i}` equals `maxOffDiag A`. -/
  upper_left_off_diag_eq : ∀ l j : Fin n, l < i → j < i → l ≠ j → A l j = maxOffDiag A
  /-- Every entry in the lower-left block `i ≤ l`, `j < i` equals `maxOffDiag A`. -/
  lower_left_eq : ∀ l j : Fin n, i ≤ l → j < i → A l j = maxOffDiag A
  /-- Every row sum in `{l | l < i}` equals `matrixRowSum A ⟨0, i.pos⟩`. -/
  row_sum_lt_eq : ∀ l : Fin n, l < i → matrixRowSum A l = matrixRowSum A ⟨0, i.pos⟩
  /-- Every row sum in `{l | i ≤ l}` equals `matrixRowSum A i`. -/
  row_sum_ge_eq : ∀ l : Fin n, i ≤ l → matrixRowSum A l = matrixRowSum A i
/-- Stronger condition requiring every off-diagonal entry of `A` to equal `maxOffDiag A`. -/
structure IsHongYouPaperCondition {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : Prop where
  /-- Every diagonal entry in `{l | l < i}` equals `maxDiag A`. -/
  diag_eq : ∀ l : Fin n, l < i → A l l = maxDiag A
  /-- Every off-diagonal entry of `A` equals `maxOffDiag A`. -/
  all_off_diag_eq : ∀ l k : Fin n, l ≠ k → A l k = maxOffDiag A
  /-- Every row sum in `{l | l < i}` equals `matrixRowSum A ⟨0, i.pos⟩`. -/
  row_sum_lt_eq : ∀ l : Fin n, l < i → matrixRowSum A l = matrixRowSum A ⟨0, i.pos⟩
  /-- Every row sum in `{l | i ≤ l}` equals `matrixRowSum A i`. -/
  row_sum_ge_eq : ∀ l : Fin n, i ≤ l → matrixRowSum A l = matrixRowSum A i
/-- `IsHongYouPaperCondition` implies `IsHongYouExtremalBlock`. -/
theorem IsHongYouPaperCondition.toExtremalBlock {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {i : Fin n}
    (h : IsHongYouPaperCondition A i) : IsHongYouExtremalBlock A i :=
  ⟨h.diag_eq, fun l j _ _ hne ↦ h.all_off_diag_eq l j hne,
    fun l j hil hji ↦ h.all_off_diag_eq l j (ne_of_gt (lt_of_lt_of_le hji hil)),
    h.row_sum_lt_eq, h.row_sum_ge_eq⟩

private lemma card_fin_lt {n : ℕ} (i : Fin n) :
    (Finset.univ.filter fun j : Fin n ↦ j < i).card = i.1 := by
  have hbij : (Finset.univ.filter fun j : Fin n ↦ j < i) = Finset.univ.map
      ⟨fun j : Fin i.1 ↦ ⟨j.1, j.2.trans i.2⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.lt_def]
    exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.2⟩
  rw [hbij, Finset.card_map, Finset.card_fin]
private lemma sum_lt_le_and_eq_iff_of_lt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {i l : Fin n}
    (hli : l < i) :
    (∑ j : Fin n with j < i, A l j ≤ maxDiag A + ((i.1 : ℝ) - 1) * maxOffDiag A) ∧
      (∑ j : Fin n with j < i, A l j = maxDiag A + ((i.1 : ℝ) - 1) * maxOffDiag A ↔
        A l l = maxDiag A ∧ ∀ j : Fin n, j < i → l ≠ j → A l j = maxOffDiag A) := by
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j < i
  have hl_mem : l ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ l, hli⟩
  have hi_pos : 1 ≤ i.1 := by have := Fin.lt_def.mp hli; omega
  have hcast : ((S.erase l).card : ℝ) = (i.1 : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hl_mem, card_fin_lt i, Nat.cast_sub hi_pos, Nat.cast_one]
  have hrhs : maxDiag A + ((i.1 : ℝ) - 1) * maxOffDiag A =
      maxDiag A + ∑ _j ∈ S.erase l, maxOffDiag A := by simp [hcast]
  rw [← Finset.sum_erase_add S (fun j ↦ A l j) hl_mem, add_comm, hrhs]
  have h1 : A l l ≤ maxDiag A := apply_self_le_maxDiag A l
  have h2 : ∀ j ∈ S.erase l, A l j ≤ maxOffDiag A := fun j hj ↦
    apply_le_maxOffDiag_of_ne A (Finset.ne_of_mem_erase hj).symm
  have h2_sum : ∑ j ∈ S.erase l, A l j ≤ ∑ _j ∈ S.erase l, maxOffDiag A := Finset.sum_le_sum h2
  refine ⟨by linarith, fun heq ↦ ?_, fun ⟨hd, hoff⟩ ↦ ?_⟩
  · have hd : A l l = maxDiag A := by linarith
    have hs : ∑ j ∈ S.erase l, A l j = ∑ _j ∈ S.erase l, maxOffDiag A := by linarith
    refine ⟨hd, fun j hji hlj ↦ (Finset.sum_eq_sum_iff_of_le h2).mp hs j ?_⟩
    exact Finset.mem_erase.mpr ⟨hlj.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji⟩⟩
  · rw [hd]; congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_mem := Finset.mem_erase.mp hj
    exact hoff j (Finset.mem_filter.mp hj_mem.2).2 hj_mem.1.symm
private lemma sum_lt_le_and_eq_iff_of_ge {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {i l : Fin n}
    (hil : i ≤ l) :
    (∑ j : Fin n with j < i, A l j ≤ (i.1 : ℝ) * maxOffDiag A) ∧
      (∑ j : Fin n with j < i, A l j = (i.1 : ℝ) * maxOffDiag A ↔
        ∀ j : Fin n, j < i → A l j = maxOffDiag A) := by
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j < i
  have hrhs : (i.1 : ℝ) * maxOffDiag A = ∑ _j ∈ S, maxOffDiag A := by simp [S, card_fin_lt i]
  rw [hrhs]
  have hle : ∀ j ∈ S, A l j ≤ maxOffDiag A := fun j hj ↦
    apply_le_maxOffDiag_of_ne A (ne_of_gt (lt_of_lt_of_le (Finset.mem_filter.mp hj).2 hil))
  refine ⟨Finset.sum_le_sum hle, ?_⟩; rw [Finset.sum_eq_sum_iff_of_le hle]
  exact ⟨fun h j hji ↦ h j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji⟩),
    fun h j hj ↦ h j (Finset.mem_filter.mp hj).2⟩
private lemma exists_hongYou_conj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hord : Antitone (matrixRowSum A)) {i : Fin n}
    (hi : 1 ≤ i.1) (hr_lt : matrixRowSum A i < matrixRowSum A ⟨0, i.pos⟩)
    (hN_pos : 0 < maxOffDiag A) :
    ∃ d : Fin n → ℝ, (∀ j, 0 < d j) ∧
      (∀ l : Fin n, matrixRowSum (Matrix.diagonal d⁻¹ * A * Matrix.diagonal d) l ≤
        hongYouBound A i) ∧
      ((∀ l : Fin n, matrixRowSum (Matrix.diagonal d⁻¹ * A * Matrix.diagonal d) l =
        hongYouBound A i) ↔ IsHongYouExtremalBlock A i) := by
  let i₀ : Fin n := ⟨0, i.pos⟩; let r₀ := matrixRowSum A i₀; let rᵢ := matrixRowSum A i
  let M := maxDiag A; let N := maxOffDiag A; let k : ℝ := (i.1 : ℝ)
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one (Nat.one_le_cast.mpr hi)
  let Δ := (rᵢ + N - M) ^ 2 + 4 * k * (r₀ - rᵢ) * N
  have hΔ_gt : (rᵢ + N - M) ^ 2 < Δ := by
    dsimp only [Δ]; have hr_sub : 0 < r₀ - rᵢ := sub_pos.mpr hr_lt
    linarith [show 0 < 4 * k * (r₀ - rᵢ) * N by positivity]
  let S := Real.sqrt Δ
  have hS_sq : S ^ 2 = Δ := Real.sq_sqrt (lt_of_le_of_lt (sq_nonneg _) hΔ_gt).le
  have hS_gt_abs : |rᵢ + N - M| < S := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hΔ_gt
  let x := (M - rᵢ + (2 * k - 1) * N + S) / (2 * k * N)
  have hden_pos : 0 < 2 * k * N := by positivity
  have hx_gt_one : 1 < x := by
    change 1 < (M - rᵢ + (2 * k - 1) * N + S) / (2 * k * N); rw [one_lt_div hden_pos]
    have hgt : rᵢ + N - M < S := (le_abs_self (rᵢ + N - M)).trans_lt hS_gt_abs
    have hexp : M - rᵢ + (2 * k - 1) * N + S - 2 * k * N = S - (rᵢ + N - M) := by ring
    linarith
  have hx_pos : 0 < x := zero_lt_one.trans hx_gt_one
  have hx_ne : x ≠ 0 := hx_pos.ne'; have hN_ne : N ≠ 0 := hN_pos.ne'
  have hk_ne : k ≠ 0 := hk_pos.ne'
  have hlower_eq : rᵢ + (x - 1) * k * N = hongYouBound A i := by
    rw [hongYouBound_def]; change rᵢ + (x - 1) * k * N = (rᵢ + M - N + S) / 2
    dsimp only [x]; field_simp; ring
  have hupper_eq : x⁻¹ * r₀ + (1 - x⁻¹) * (M + (k - 1) * N) = hongYouBound A i := by
    rw [← hlower_eq]
    have hmul_x : r₀ + (x - 1) * (M + (k - 1) * N) = x * (rᵢ + (x - 1) * k * N) := by
      have hS_eq : S = 2 * k * N * x - (M - rᵢ + (2 * k - 1) * N) := by
        dsimp only [x]; field_simp; ring
      have hquad : (2 * k * N * x - (M - rᵢ + (2 * k - 1) * N)) ^ 2 = Δ := by rw [← hS_eq, hS_sq]
      dsimp only [Δ] at hquad
      have hfactor : 4 * k * N * (r₀ + (x - 1) * (M + (k - 1) * N) - x * (rᵢ + (x - 1) * k * N)) =
          (rᵢ + N - M) ^ 2 + 4 * k * (r₀ - rᵢ) * N -
            (2 * k * N * x - (M - rᵢ + (2 * k - 1) * N)) ^ 2 := by ring
      have hzero : 4 * k * N *
          (r₀ + (x - 1) * (M + (k - 1) * N) - x * (rᵢ + (x - 1) * k * N)) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (by positivity))
    calc x⁻¹ * r₀ + (1 - x⁻¹) * (M + (k - 1) * N)
        = x⁻¹ * (r₀ + (x - 1) * (M + (k - 1) * N)) := by field_simp
      _ = x⁻¹ * (x * (rᵢ + (x - 1) * k * N)) := by rw [hmul_x]
      _ = rᵢ + (x - 1) * k * N := inv_mul_cancel_left₀ hx_ne _
  let d : Fin n → ℝ := fun j ↦ if j < i then x else 1
  have hd_pos : ∀ j : Fin n, 0 < d j := fun j ↦ by
    simp only [d]; split_ifs; exacts [hx_pos, zero_lt_one]
  let B := Matrix.diagonal d⁻¹ * A * Matrix.diagonal d
  have hsplit : ∀ l : Fin n, matrixRowSum A l =
      (∑ j : Fin n with j < i, A l j) + (∑ j : Fin n with ¬ j < i, A l j) := fun l ↦ by
    rw [matrixRowSum_def,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j < i)]
  have hsum_d_lt : ∀ l : Fin n, ∑ j : Fin n with j < i, A l j * d j =
      x * ∑ j : Fin n with j < i, A l j := fun l ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦ by
      simp [d, (Finset.mem_filter.mp hj).2, mul_comm]
  have hsum_d_ge : ∀ l : Fin n, ∑ j : Fin n with ¬ j < i, A l j * d j =
      ∑ j : Fin n with ¬ j < i, A l j := fun l ↦
    Finset.sum_congr rfl fun j hj ↦ by simp [d, (Finset.mem_filter.mp hj).2]
  have hrow_lt : ∀ {l : Fin n}, l < i →
      matrixRowSum B l = x⁻¹ * matrixRowSum A l + (1 - x⁻¹) * ∑ j : Fin n with j < i, A l j :=
    fun {l} hli ↦ by
      rw [matrixRowSum_conj_diagonal, show d l = x from ite_eq_left_iff.mpr fun h ↦ absurd hli h,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j < i),
        hsum_d_lt, hsum_d_ge, show ∑ j : Fin n with ¬ j < i, A l j =
          matrixRowSum A l - ∑ j : Fin n with j < i, A l j by linarith [hsplit l]]
      field_simp; ring
  have hrow_ge : ∀ {l : Fin n}, i ≤ l →
      matrixRowSum B l = matrixRowSum A l + (x - 1) * ∑ j : Fin n with j < i, A l j :=
    fun {l} hil ↦ by
      rw [matrixRowSum_conj_diagonal,
        show d l = 1 from ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hil), inv_one, one_mul,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j < i),
        hsum_d_lt, hsum_d_ge]; linarith [hsplit l]
  have hinv_pos : 0 < x⁻¹ := inv_pos.mpr hx_pos
  have h1_sub_inv : 0 < 1 - x⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hx_gt_one)
  have hx_sub_1 : 0 < x - 1 := sub_pos.mpr hx_gt_one
  have hrl_le_r0 : ∀ l : Fin n, matrixRowSum A l ≤ r₀ := fun l ↦
    hord (show i₀ ≤ l from Fin.le_def.mpr (Nat.zero_le l.1))
  have hrow_B_le : ∀ l : Fin n, matrixRowSum B l ≤ hongYouBound A i := fun l ↦ by
    rcases lt_or_ge l i with hli | hil
    · rw [hrow_lt hli]
      have h1 := mul_le_mul_of_nonneg_left (hrl_le_r0 l) hinv_pos.le
      have h2 := mul_le_mul_of_nonneg_left (sum_lt_le_and_eq_iff_of_lt (A := A) hli).1 h1_sub_inv.le
      linarith [hupper_eq]
    · rw [hrow_ge hil]; have h1 : matrixRowSum A l ≤ rᵢ := hord hil
      have h2 := mul_le_mul_of_nonneg_left (sum_lt_le_and_eq_iff_of_ge (A := A) hil).1 hx_sub_1.le
      have hid : rᵢ + (x - 1) * (k * N) = rᵢ + (x - 1) * k * N := by ring
      linarith [hlower_eq]
  have hlt_iff : ∀ {l : Fin n}, l < i →
      (matrixRowSum B l = hongYouBound A i ↔ matrixRowSum A l = r₀ ∧ A l l = maxDiag A ∧
        ∀ j : Fin n, j < i → l ≠ j → A l j = maxOffDiag A) := fun {l} hli ↦ by
    rw [hrow_lt hli]; obtain ⟨hsum_le, hsum_iff⟩ := sum_lt_le_and_eq_iff_of_lt (A := A) hli
    have h1 := mul_le_mul_of_nonneg_left (hrl_le_r0 l) hinv_pos.le
    have h2 := mul_le_mul_of_nonneg_left hsum_le h1_sub_inv.le
    refine ⟨fun hBl ↦ ?_, fun ⟨hrl_eq, hd_eq, hoff_eq⟩ ↦ ?_⟩
    · have hm1 : x⁻¹ * matrixRowSum A l = x⁻¹ * r₀ := by linarith [hupper_eq]
      have hm2 : (1 - x⁻¹) * ∑ j : Fin n with j < i, A l j =
          (1 - x⁻¹) * (M + (k - 1) * N) := by linarith [hupper_eq]
      exact ⟨mul_left_cancel₀ hinv_pos.ne' hm1,
        hsum_iff.mp (mul_left_cancel₀ h1_sub_inv.ne' hm2)⟩
    · rw [hrl_eq, hsum_iff.mpr ⟨hd_eq, hoff_eq⟩]; exact hupper_eq
  have hge_iff : ∀ {l : Fin n}, i ≤ l →
      (matrixRowSum B l = hongYouBound A i ↔
        matrixRowSum A l = rᵢ ∧ ∀ j : Fin n, j < i → A l j = maxOffDiag A) := fun {l} hil ↦ by
    rw [hrow_ge hil]; obtain ⟨hsum_le, hsum_iff⟩ := sum_lt_le_and_eq_iff_of_ge (A := A) hil
    have h1 : matrixRowSum A l ≤ rᵢ := hord hil
    have h2 := mul_le_mul_of_nonneg_left hsum_le hx_sub_1.le
    have hid : rᵢ + (x - 1) * (k * N) = rᵢ + (x - 1) * k * N := by ring
    refine ⟨fun hBl ↦ ?_, fun ⟨hrl_eq, hoff_eq⟩ ↦ ?_⟩
    · have hrl_eq : matrixRowSum A l = rᵢ := by linarith [hlower_eq]
      have hm2 : (x - 1) * ∑ j : Fin n with j < i, A l j = (x - 1) * (k * N) := by
        linarith [hlower_eq]
      exact ⟨hrl_eq, hsum_iff.mp (mul_left_cancel₀ hx_sub_1.ne' hm2)⟩
    · rw [hrl_eq, hsum_iff.mpr hoff_eq, hid]; exact hlower_eq
  refine ⟨d, hd_pos, hrow_B_le, ⟨fun hallB ↦
    { diag_eq := fun l hli ↦ ((hlt_iff hli).mp (hallB l)).2.1
      upper_left_off_diag_eq := fun l j hli hji hlj ↦ ((hlt_iff hli).mp (hallB l)).2.2 j hji hlj
      lower_left_eq := fun l j hil hji ↦ ((hge_iff hil).mp (hallB l)).2 j hji
      row_sum_lt_eq := fun l hli ↦ ((hlt_iff hli).mp (hallB l)).1
      row_sum_ge_eq := fun l hil ↦ ((hge_iff hil).mp (hallB l)).1 },
    fun hblk l ↦ by
      rcases lt_or_ge l i with hli | hil
      · exact (hlt_iff hli).mpr ⟨hblk.row_sum_lt_eq l hli, hblk.diag_eq l hli,
          fun j hji hlj ↦ hblk.upper_left_off_diag_eq l j hli hji hlj⟩
      · exact (hge_iff hil).mpr ⟨hblk.row_sum_ge_eq l hil,
          fun j hji ↦ hblk.lower_left_eq l j hil hji⟩⟩⟩
/-- Parameterized diagonal/off-diagonal upper bound on `A.realSpectralRadius` for any entrywise
nonnegative matrix `A : Matrix (Fin n) (Fin n) ℝ` with nonincreasing row sums. -/
theorem realSpectralRadius_le_hongYouBound {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ u v, 0 ≤ A u v) (hord : Antitone (matrixRowSum A)) (i : Fin n) :
    A.realSpectralRadius ≤ hongYouBound A i := by
  let i₀ : Fin n := ⟨0, i.pos⟩; let _ : Nonempty (Fin n) := ⟨i₀⟩
  let r₀ := matrixRowSum A i₀; let rᵢ := matrixRowSum A i
  have hr_ge : rᵢ ≤ r₀ := hord (show i₀ ≤ i from Fin.le_def.mpr (Nat.zero_le i.1))
  rcases eq_or_lt_of_le hr_ge with hr_eq | hr_lt
  · rw [hongYouBound_eq_rowSum_zero_of_eq hA hord hr_eq,
      ← maxRowSum_eq_zero_of_antitone i.pos hord]
    exact realSpectralRadius_le_maxRowSum hA
  rcases (maxOffDiag_nonneg hA).eq_or_lt with hN0 | hN_pos
  · have hoff0 : ∀ u v : Fin n, u ≠ v → A u v = 0 := fun u v huv ↦
      le_antisymm ((apply_le_maxOffDiag_of_ne A huv).trans hN0.symm.le) (hA u v)
    have hrow_diag : ∀ u : Fin n, matrixRowSum A u = A u u := fun u ↦ by
      rw [matrixRowSum_def, Finset.sum_eq_single u]
      · intro v _ hvu; exact hoff0 u v hvu.symm
      · simp
    have hr0_le_M : r₀ ≤ maxDiag A := by
      change matrixRowSum A i₀ ≤ maxDiag A; rw [hrow_diag]; exact apply_self_le_maxDiag A i₀
    have hM_le_r0 : maxDiag A ≤ r₀ := by
      change maxDiag A ≤ matrixRowSum A i₀
      rw [← maxRowSum_eq_zero_of_antitone i.pos hord]; exact maxDiag_le_maxRowSum i.pos hA
    have hr0_eq_M : r₀ = maxDiag A := le_antisymm hr0_le_M hM_le_r0
    have hbound_eq : hongYouBound A i = maxRowSum A := by
      rw [hongYouBound_def, ← hN0, sub_zero, add_zero, mul_zero, add_zero,
        show (rᵢ - maxDiag A) ^ 2 = (maxDiag A - rᵢ) ^ 2 by ring,
        Real.sqrt_sq (by linarith), ← hr0_eq_M, maxRowSum_eq_zero_of_antitone i.pos hord]
      ring
    rw [hbound_eq]; exact realSpectralRadius_le_maxRowSum hA
  have hi_pos : 1 ≤ i.1 := by
    by_contra hi0
    exact hr_lt.ne (congrArg (matrixRowSum A) (Fin.ext (Nat.eq_zero_of_not_pos hi0)))
  obtain ⟨d, hd_pos, hrow_B_le, _⟩ := exists_hongYou_conj hord hi_pos hr_lt hN_pos
  have hB_nn : ∀ u v : Fin n, 0 ≤ (Matrix.diagonal d⁻¹ * A * Matrix.diagonal d) u v := fun u v ↦ by
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Pi.inv_apply]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (hd_pos u).le) (hA u v)) (hd_pos v).le
  rw [← realSpectralRadius_conj_diagonal (B := A) hd_pos]
  exact (realSpectralRadius_le_maxRowSum hB_nn).trans
    (Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦ hrow_B_le l)
/-- Equality characterization at `i = ⟨0, hn⟩` (`i = 1` in $1$-indexed notation). -/
theorem realSpectralRadius_eq_hongYouBound_zero_iff {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hIrr : A.IsIrreducible) (hord : Antitone (matrixRowSum A)) :
    A.realSpectralRadius = hongYouBound A ⟨0, hn⟩ ↔
      ∀ u v : Fin n, matrixRowSum A u = matrixRowSum A v := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [hongYouBound_zero hn hIrr.nonneg hord, ← maxRowSum_eq_zero_of_antitone hn hord]
  exact realSpectralRadius_eq_maxRowSum_iff_forall_matrixRowSum_eq hIrr
/-- Sharp equality characterization for `1 ≤ i.1` (`2 ≤ i_1 ≤ n` in $1$-indexed notation). -/
theorem realSpectralRadius_eq_hongYouBound_of_one_le_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hIrr : A.IsIrreducible) (hord : Antitone (matrixRowSum A)) {i : Fin n} (hi : 1 ≤ i.1) :
    A.realSpectralRadius = hongYouBound A i ↔
      (∀ u v : Fin n, matrixRowSum A u = matrixRowSum A v) ∨ IsHongYouExtremalBlock A i := by
  let i₀ : Fin n := ⟨0, i.pos⟩; let _ : Nonempty (Fin n) := ⟨i₀⟩
  have hN_pos : 0 < maxOffDiag A := maxOffDiag_pos_of_isIrreducible (by omega) hIrr
  let r₀ := matrixRowSum A i₀; let rᵢ := matrixRowSum A i
  have hr_ge : rᵢ ≤ r₀ := hord (show i₀ ≤ i from Fin.le_def.mpr (Nat.zero_le i.1))
  rcases eq_or_lt_of_le hr_ge with hr_eq | hr_lt
  · have hbound : hongYouBound A i = maxRowSum A := by
      rw [hongYouBound_eq_rowSum_zero_of_eq hIrr.nonneg hord hr_eq,
        maxRowSum_eq_zero_of_antitone i.pos hord]
    rw [hbound, realSpectralRadius_eq_maxRowSum_iff_forall_matrixRowSum_eq hIrr]
    refine ⟨fun hall ↦ Or.inl hall, fun h ↦ ?_⟩
    rcases h with hall | hblk
    · exact hall
    · have hall_r0 : ∀ l : Fin n, matrixRowSum A l = r₀ := fun l ↦ by
        rcases lt_or_ge l i with hli | hil
        · exact hblk.row_sum_lt_eq l hli
        · exact (hblk.row_sum_ge_eq l hil).trans hr_eq
      exact fun u v ↦ (hall_r0 u).trans (hall_r0 v).symm
  · have hnot_all : ¬ ∀ u v : Fin n, matrixRowSum A u = matrixRowSum A v := fun hall ↦
      hr_lt.ne (hall i i₀)
    obtain ⟨d, hd_pos, hrow_B_le, hrow_B_eq_iff⟩ :=
      exists_hongYou_conj hord hi hr_lt hN_pos
    let B := Matrix.diagonal d⁻¹ * A * Matrix.diagonal d
    have hB_irr : B.IsIrreducible := isIrreducible_conj_diagonal hIrr hd_pos
    have hB_rad : B.realSpectralRadius = A.realSpectralRadius :=
      realSpectralRadius_conj_diagonal hd_pos
    refine ⟨fun heq ↦ Or.inr ?_, fun h ↦ ?_⟩
    · rw [← hrow_B_eq_iff]
      have hmaxB_le : maxRowSum B ≤ hongYouBound A i :=
        Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦ hrow_B_le l
      have hB_eq_max : B.realSpectralRadius = maxRowSum B :=
        le_antisymm (realSpectralRadius_le_maxRowSum hB_irr.nonneg)
          (by linarith [hB_rad, heq, hmaxB_le])
      have hall_eq :=
        (realSpectralRadius_eq_maxRowSum_iff_forall_matrixRowSum_eq hB_irr).mp hB_eq_max
      have hmax_eq_bound : maxRowSum B = hongYouBound A i := by linarith [hB_rad, heq, hB_eq_max]
      exact fun l ↦ (le_antisymm (le_maxRowSum B l)
        (Finset.sup'_le Finset.univ_nonempty _ fun u _ ↦ (hall_eq u l).le)).trans hmax_eq_bound
    · rcases h with hall | hblk
      · exact False.elim (hnot_all hall)
      · rw [← hB_rad]
        exact realSpectralRadius_eq_of_forall_matrixRowSum_eq hB_irr.nonneg
          (hrow_B_eq_iff.mpr hblk)
/-- Sufficiency of `IsHongYouPaperCondition` for equality in `realSpectralRadius_le_hongYouBound`.
-/
theorem realSpectralRadius_eq_hongYouBound_of_paperCondition {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hIrr : A.IsIrreducible) (hord : Antitone (matrixRowSum A))
    {i : Fin n} (hi : 1 ≤ i.1) (hcond : IsHongYouPaperCondition A i) :
    A.realSpectralRadius = hongYouBound A i :=
  (realSpectralRadius_eq_hongYouBound_of_one_le_iff hIrr hord hi).mpr (Or.inr hcond.toExtremalBlock)
/-- First counterexample to necessity of `IsHongYouPaperCondition`: $A(C_4)$ at $i = 1$. -/
theorem thm35_regular_counterexample :
    ∃ A : Matrix (Fin 4) (Fin 4) ℝ,
      A.IsIrreducible ∧ Antitone (matrixRowSum A) ∧
      A.realSpectralRadius = hongYouBound A 1 ∧ ¬ IsHongYouPaperCondition A 1 := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, 0, 1; 1, 0, 1, 0; 0, 1, 0, 1; 1, 0, 1, 0]
  have hnn : ∀ u v : Fin 4, 0 ≤ A u v := fun u v ↦ by fin_cases u <;> fin_cases v <;> simp [A]
  have hIrr : A.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos hnn]; have hA1 : A ^ 1 = A := pow_one A
    have hA2 : A ^ 2 = !![2, 0, 2, 0; 0, 2, 0, 2; 2, 0, 2, 0; 0, 2, 0, 2] := by
      ext u v; fin_cases u <;> fin_cases v <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_four, A]
      all_goals norm_num
    intro u v; by_cases hpar : u.1 % 2 = v.1 % 2
    · refine ⟨2, by decide, ?_⟩; rw [hA2]; fin_cases u <;> fin_cases v <;> simp_all
    · exact ⟨1, by decide, by rw [hA1]; fin_cases u <;> fin_cases v <;> simp_all [A]⟩
  have hr : matrixRowSum A = ![2, 2, 2, 2] := by
    ext u; fin_cases u <;> simp [Fin.sum_univ_four, A] <;> norm_num
  have hord : Antitone (matrixRowSum A) := by
    intro u v _; rw [congrFun hr u, congrFun hr v]; fin_cases u <;> fin_cases v <;> simp
  have heq : A.realSpectralRadius = hongYouBound A 1 := by
    rw [realSpectralRadius_eq_hongYouBound_of_one_le_iff hIrr hord (by decide)]
    refine Or.inl fun u v ↦ ?_; rw [congrFun hr u, congrFun hr v]
    fin_cases u <;> fin_cases v <;> rfl
  have hnot : ¬ IsHongYouPaperCondition A 1 := fun hcond ↦ by
    have heq0 := (hcond.all_off_diag_eq 0 1 (by decide)).trans
      (hcond.all_off_diag_eq 0 2 (by decide)).symm
    norm_num [A] at heq0
  exact ⟨A, hIrr, hord, heq, hnot⟩
/-- Second counterexample to necessity of `IsHongYouPaperCondition`, with $r_0 > r_1$: $Q(S_4)$. -/
theorem thm35_bidegreed_counterexample :
    ∃ A : Matrix (Fin 4) (Fin 4) ℝ,
      A.IsIrreducible ∧ Antitone (matrixRowSum A) ∧ matrixRowSum A 1 < matrixRowSum A 0 ∧
      A.realSpectralRadius = hongYouBound A 1 ∧ ¬ IsHongYouPaperCondition A 1 := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := !![3, 1, 1, 1; 1, 1, 0, 0; 1, 0, 1, 0; 1, 0, 0, 1]
  have hnn : ∀ u v : Fin 4, 0 ≤ A u v := fun u v ↦ by fin_cases u <;> fin_cases v <;> simp [A]
  have hIrr : A.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos hnn]
    have hA2 : A ^ 2 = !![12, 4, 4, 4; 4, 2, 1, 1; 4, 1, 2, 1; 4, 1, 1, 2] := by
      ext u v; fin_cases u <;> fin_cases v <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_four, A]
      all_goals norm_num
    exact fun u v ↦ ⟨2, by decide, by rw [hA2]; fin_cases u <;> fin_cases v <;> norm_num⟩
  have hr : matrixRowSum A = ![6, 2, 2, 2] := by
    ext u; fin_cases u <;> simp [Fin.sum_univ_four, A] <;> norm_num
  have hord : Antitone (matrixRowSum A) := by
    intro u v huv; rw [congrFun hr u, congrFun hr v]
    fin_cases u <;> fin_cases v <;> simp_all <;> norm_num
  have hstrict : matrixRowSum A 1 < matrixRowSum A 0 := by
    rw [congrFun hr 0, congrFun hr 1]; norm_num
  have hM : maxDiag A = 3 := by
    refine le_antisymm ?_ (by simpa [A] using apply_self_le_maxDiag A 0)
    rw [maxDiag_def]; split_ifs with h
    · refine Finset.sup'_le _ _ fun l _ ↦ ?_; fin_cases l <;> norm_num [A]
    · omega
  have hN : maxOffDiag A = 1 := by
    refine le_antisymm ?_
      (by simpa [A] using apply_le_maxOffDiag_of_ne A (l := 0) (k := 1) (by decide))
    rw [maxOffDiag_def]; split_ifs with h
    · refine Finset.sup'_le _ _ fun p hp ↦ ?_
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      rcases p with ⟨u, v⟩; fin_cases u <;> fin_cases v <;> simp_all [A]
    · omega
  have heq : A.realSpectralRadius = hongYouBound A 1 := by
    rw [realSpectralRadius_eq_hongYouBound_of_one_le_iff hIrr hord (by decide)]
    refine Or.inr ⟨fun l hl ↦ ?_, fun l j hl hj hne ↦ ?_, fun l j _ hj ↦ ?_,
      fun l hl ↦ ?_, fun l hl ↦ ?_⟩
    · have hl0 : l = 0 := by fin_cases l <;> simp_all
      subst hl0; rw [hM]; norm_num [A]
    · have hl0 : l = 0 := by fin_cases l <;> simp_all
      have hj0 : j = 0 := by fin_cases j <;> simp_all
      exact False.elim (hne (hl0.trans hj0.symm))
    · have hj0 : j = 0 := by fin_cases j <;> simp_all
      subst hj0; rw [hN]; fin_cases l <;> simp_all [A]
    · have hl0 : l = 0 := by fin_cases l <;> simp_all
      subst hl0; rfl
    · rw [congrFun hr l, congrFun hr 1]; fin_cases l <;> simp_all
  have hnot : ¬ IsHongYouPaperCondition A 1 := fun hcond ↦ by
    have h12 := hcond.all_off_diag_eq 1 2 (by decide); rw [hN] at h12; norm_num [A] at h12
  exact ⟨A, hIrr, hord, hstrict, heq, hnot⟩
end HongYouBound
end Papers.arxiv_1308_3427
