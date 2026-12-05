module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pingzhi Yuan, Zilong He, and Lihua You,
   "A conjecture on the primitive degree of Tensors", arXiv:1310.8461 (v1),
   https://arxiv.org/abs/1310.8461. Original paper copyright (c) 2013 Pingzhi Yuan, Zilong He,
   and Lihua You, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode,
   Sections 5-6). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import PaperLib.LinearAlgebra.NonnegativeTensor.Primitivity
public import PaperLib.LinearAlgebra.NonnegativeTensor.WielandtMatrix

/-!
# Zero-Nonzero Pattern Equivalence and Wielandt Tensor Lower Bound

This module establishes the zero-nonzero pattern equivalence between Shao tensor powers and
majorization matrix powers for nonnegative majorization-supported hypermatrices, deduces the
identification of the tensor primitive degree with the matrix primitive index in the
majorization-supported and order-`2` settings, and constructs the order-`m`, dimension-`n`
Wielandt hypermatrix witnessing the lower bound `(n - 1) ^ 2 + 1` on the primitive degree.

## Main declarations

* `Papers.arxiv_1310_8461.majorizationMatrix_zeroPattern`,
  `Papers.arxiv_1310_8461.zeroPattern_majorizationMatrix_shaoPow`,
  `Papers.arxiv_1310_8461.majorizationMatrix_zeroPattern_shaoPow`: compatibility of
  `majorizationMatrix` with `{0, 1}`-valued zero-nonzero patterns and equality of the zero-nonzero
  patterns of `majorizationMatrix (shaoPow A r)` and `(majorizationMatrix A) ^ r` for nonnegative
  majorization-supported hypermatrices of order `2 ≤ m`.
* `Papers.arxiv_1310_8461.isPrimitive_majorizationMatrix_iff`,
  `Papers.arxiv_1310_8461.isPrimitive_majorizationMatrix`,
  `Papers.arxiv_1310_8461.primitiveDegree_eq_primitiveIndex_majorizationMatrix`: equivalence of
  tensor and majorization-matrix primitivity for nonnegative majorization-supported hypermatrices
  (`2 ≤ m`) and equality `A.primitiveDegree = (majorizationMatrix A).primitiveIndex`.
* `Papers.arxiv_1310_8461.isPrimitive_ofMatrix_iff`,
  `Papers.arxiv_1310_8461.primitiveDegree_ofMatrix`: order-`2` identification between
  `Hypermatrix.IsPrimitive` / `Hypermatrix.primitiveDegree` on `ofMatrix M` and
  `Matrix.IsPrimitive` / `Matrix.primitiveIndex` on `M`.
* `Papers.arxiv_1310_8461.wielandtTensor`,
  `Papers.arxiv_1310_8461.isPrimitive_wielandtTensor`,
  `Papers.arxiv_1310_8461.primitiveDegree_wielandtTensor_eq_primitiveIndex`,
  `Papers.arxiv_1310_8461.wielandtBound_le_primitiveDegree_wielandtTensor`,
  `Papers.arxiv_1310_8461.primitiveDegree_wielandtTensor_two`: the order-`m`, dimension-`n`
  Wielandt hypermatrix lifting `Matrix.wielandtMatrix n`, its primitivity for `2 ≤ m` and `2 ≤ n`,
  exact equality of its primitive degree with `(Matrix.wielandtMatrix n).primitiveIndex`, and the
  lower bound `(n - 1) ^ 2 + 1 ≤ (wielandtTensor m n).primitiveDegree`.

## Source correspondence

* `main.tex` (`arXiv:1310.8461v1`, Section 3):
  * Lemma 3.3 (`main.tex:307–335`) -> `majorizationMatrix_zeroPattern`,
    `zeroPattern_majorizationMatrix_shaoPow`, `majorizationMatrix_zeroPattern_shaoPow`
    (generalized to arbitrary `0`-`1` target types `S` and all exponents `r : ℕ`).
  * Corollary 3.4 (`main.tex:337–342`) -> `isPrimitive_majorizationMatrix_iff`,
    `isPrimitive_majorizationMatrix`, `primitiveDegree_eq_primitiveIndex_majorizationMatrix`
    (generalized by deriving primitivity of `majorizationMatrix A` automatically from
    `A.IsPrimitive` and `A.IsMajorizationSupported`).
  * Proof of Theorem 1.2, sharpness construction (`main.tex:379–393`) -> `wielandtTensor`,
    `majorizationMatrix_wielandtTensor`, `isMajorizationSupported_wielandtTensor`,
    `isNonneg_wielandtTensor`, `isPrimitive_wielandtTensor`,
    `primitiveDegree_wielandtTensor_eq_primitiveIndex`,
    `wielandtBound_le_primitiveDegree_wielandtTensor`, `primitiveDegree_wielandtTensor_two`.
  * Remark 3.5 (`main.tex:395–398`, order-`2` matrix coincidence) -> `isPrimitive_ofMatrix_iff`,
    `primitiveDegree_ofMatrix`.
-/

public section

namespace Papers.arxiv_1310_8461

open Hypermatrix

/-! ### Zero-nonzero pattern compatibility and Shao power pattern identity -/

section ZeroPatternEquivalence

/-- Forming the majorization matrix commutes with taking the `{0, 1}`-valued zero-nonzero
pattern. -/
theorem majorizationMatrix_zeroPattern {m : ℕ} {V R S : Type*} [Zero R] [Zero S] [One S]
    (A : Hypermatrix m V R) :
    majorizationMatrix (zeroPattern A : Hypermatrix m V S) =
      (majorizationMatrix A).zeroPattern (S := S) := by
  ext i j
  rw [majorizationMatrix_apply, zeroPattern_apply, Matrix.zeroPattern_apply]
  by_cases h : A (majorizationIdx m i j) = 0 <;> simp [h]

/-- For `2 ≤ m` and an entrywise nonnegative majorization-supported hypermatrix `A`, the
`{0, 1}`-valued zero-nonzero pattern of `majorizationMatrix (shaoPow A r)` equals that of the
matrix power `(majorizationMatrix A) ^ r` for every `r : ℕ`. -/
theorem zeroPattern_majorizationMatrix_shaoPow {m : ℕ} {V S : Type*} [Fintype V] [DecidableEq V]
    [Zero S] [One S] (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsNonneg)
    (hsupp : A.IsMajorizationSupported) (r : ℕ) :
    (majorizationMatrix (shaoPow A r)).zeroPattern (S := S) =
      ((majorizationMatrix A) ^ r).zeroPattern (S := S) := by
  ext i j
  classical
  rw [Matrix.zeroPattern_apply, Matrix.zeroPattern_apply]
  have hMr_nn : 0 ≤ majorizationMatrix (shaoPow A r) i j :=
    majorizationMatrix_nonneg_of_isNonneg (hA.shaoPow r) i j
  have hpow_nn : 0 ≤ ((majorizationMatrix A) ^ r) i j :=
    Matrix.pow_apply_nonneg (majorizationMatrix_nonneg_of_isNonneg hA) r i j
  have hpos_iff := majorizationMatrix_shaoPow_pos_iff_pow_pos hm hA hsupp (r := r) i j
  by_cases h0 : majorizationMatrix (shaoPow A r) i j = 0
  · have hpow0 : ((majorizationMatrix A) ^ r) i j = 0 :=
      le_antisymm (le_of_not_gt fun hp ↦ ne_of_gt (hpos_iff.mpr hp) h0) hpow_nn
    rw [ite_eq_left h0, ite_eq_left hpow0]
  · have hMr_pos : 0 < majorizationMatrix (shaoPow A r) i j :=
      lt_of_le_of_ne hMr_nn (Ne.symm h0)
    have hpow_ne : ((majorizationMatrix A) ^ r) i j ≠ 0 :=
      ne_of_gt (hpos_iff.mp hMr_pos)
    rw [ite_eq_right h0, ite_eq_right hpow_ne]

/-- For `2 ≤ m` and an entrywise nonnegative majorization-supported hypermatrix `A`, the
majorization matrix of `zeroPattern (shaoPow A r)` equals the zero-nonzero pattern of
`(majorizationMatrix A) ^ r` for every `r : ℕ`. -/
theorem majorizationMatrix_zeroPattern_shaoPow {m : ℕ} {V S : Type*} [Fintype V] [DecidableEq V]
    [Zero S] [One S] (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsNonneg)
    (hsupp : A.IsMajorizationSupported) (r : ℕ) :
    majorizationMatrix (zeroPattern (shaoPow A r) : Hypermatrix ((m - 1) ^ r + 1) V S) =
      ((majorizationMatrix A) ^ r).zeroPattern (S := S) := by
  rw [majorizationMatrix_zeroPattern, zeroPattern_majorizationMatrix_shaoPow hm hA hsupp r]

end ZeroPatternEquivalence

/-! ### Primitivity and primitive degree of majorization-supported and order-`2` hypermatrices -/

section MajorizationPrimitivity

/-- For `2 ≤ m` and an entrywise nonnegative majorization-supported hypermatrix `A`, the
majorization matrix `majorizationMatrix A` is primitive if and only if `A` is primitive. -/
theorem isPrimitive_majorizationMatrix_iff {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsNonneg) (hsupp : A.IsMajorizationSupported) :
    (majorizationMatrix A).IsPrimitive ↔ A.IsPrimitive := by
  rw [Matrix.isPrimitive_iff, isPrimitive_iff_exists_majorizationMatrix_pow_pos hm hsupp]
  exact ⟨fun ⟨_, hr⟩ ↦ ⟨hA, hr⟩, fun ⟨_, hr⟩ ↦ ⟨majorizationMatrix_nonneg_of_isNonneg hA, hr⟩⟩

/-- If `2 ≤ m` and `A` is a primitive majorization-supported hypermatrix, then
`majorizationMatrix A` is a primitive matrix. -/
theorem isPrimitive_majorizationMatrix {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsPrimitive)
    (hsupp : A.IsMajorizationSupported) :
    (majorizationMatrix A).IsPrimitive :=
  (isPrimitive_majorizationMatrix_iff hm ((isPrimitive_iff A).mp hA).1 hsupp).mpr hA

/-- For `2 ≤ m` and a primitive majorization-supported hypermatrix `A`, the primitive degree of `A`
equals the primitive index of `majorizationMatrix A`. -/
theorem primitiveDegree_eq_primitiveIndex_majorizationMatrix {m : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsPrimitive)
    (hsupp : A.IsMajorizationSupported) :
    A.primitiveDegree = (majorizationMatrix A).primitiveIndex := by
  rw [primitiveDegree_eq_sInf_majorizationMatrix_pow hm ((isPrimitive_iff A).mp hA).1 hsupp,
    Matrix.primitiveIndex_def]

/-- Viewing a real square matrix `M` as an order-`2` hypermatrix `ofMatrix M` preserves and
reflects primitivity. -/
theorem isPrimitive_ofMatrix_iff {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) :
    (ofMatrix M).IsPrimitive ↔ M.IsPrimitive := by
  rw [isPrimitive_iff_exists_majorizationMatrix_pow_pos (le_refl 2)
      (isMajorizationSupported_two (ofMatrix M)),
    isNonneg_ofMatrix_iff, majorizationMatrix_ofMatrix, Matrix.isPrimitive_iff]

/-- For a primitive real square matrix `M`, the primitive degree of `ofMatrix M` equals the
primitive index of `M`. -/
theorem primitiveDegree_ofMatrix {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    (hM : M.IsPrimitive) :
    (ofMatrix M).primitiveDegree = M.primitiveIndex := by
  simpa [majorizationMatrix_ofMatrix] using
    primitiveDegree_eq_primitiveIndex_majorizationMatrix (le_refl 2)
      ((isPrimitive_ofMatrix_iff M).mpr hM) (isMajorizationSupported_two (ofMatrix M))

end MajorizationPrimitivity

/-! ### Order-`m`, dimension-`n` Wielandt hypermatrix and primitive degree lower bound -/

section WielandtTensor

/-- The order-`m`, dimension-`n` Wielandt hypermatrix over `ℝ`, defined as the canonical
majorization-supported lift `ofMajorizationMatrix m (Matrix.wielandtMatrix n)` of Wielandt's
`n × n` matrix. -/
@[expose] noncomputable def wielandtTensor (m n : ℕ) : Hypermatrix m (Fin n) ℝ :=
  ofMajorizationMatrix m (Matrix.wielandtMatrix n)

/-- Definitional expansion of `wielandtTensor`. -/
theorem wielandtTensor_def (m n : ℕ) :
    wielandtTensor m n = ofMajorizationMatrix m (Matrix.wielandtMatrix n) :=
  rfl

/-- Entrywise evaluation of `wielandtTensor`. -/
@[grind =]
theorem wielandtTensor_apply (m n : ℕ) (idx : Fin m → Fin n) :
    wielandtTensor m n idx = ofMajorizationMatrix m (Matrix.wielandtMatrix n) idx :=
  rfl

/-- For `2 ≤ m`, the majorization matrix of `wielandtTensor m n` is `Matrix.wielandtMatrix n`. -/
@[simp]
theorem majorizationMatrix_wielandtTensor {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    majorizationMatrix (wielandtTensor m n) = Matrix.wielandtMatrix n := by
  rw [wielandtTensor_def, majorizationMatrix_ofMajorizationMatrix hm]

/-- Every Wielandt hypermatrix `wielandtTensor m n` is majorization-supported. -/
theorem isMajorizationSupported_wielandtTensor (m n : ℕ) :
    (wielandtTensor m n).IsMajorizationSupported := by
  rw [wielandtTensor_def]
  exact isMajorizationSupported_ofMajorizationMatrix m (Matrix.wielandtMatrix n)

/-- Every Wielandt hypermatrix `wielandtTensor m n` is entrywise nonnegative. -/
theorem isNonneg_wielandtTensor (m n : ℕ) : (wielandtTensor m n).IsNonneg := by
  rw [wielandtTensor_def, isNonneg_iff]
  intro idx
  classical
  rw [ofMajorizationMatrix_apply]
  split_ifs
  · exact Matrix.wielandtMatrix_nonneg n _ _
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl

/-- For `2 ≤ m` and `2 ≤ n`, the order-`m`, dimension-`n` Wielandt hypermatrix `wielandtTensor m n`
is primitive. -/
theorem isPrimitive_wielandtTensor {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (wielandtTensor m n).IsPrimitive := by
  refine (isPrimitive_majorizationMatrix_iff hm (isNonneg_wielandtTensor m n)
    (isMajorizationSupported_wielandtTensor m n)).mp ?_
  rw [majorizationMatrix_wielandtTensor hm n]
  exact Matrix.isPrimitive_wielandtMatrix hn

/-- For `2 ≤ m` and `2 ≤ n`, the primitive degree of `wielandtTensor m n` equals the primitive
index of `Matrix.wielandtMatrix n`. -/
theorem primitiveDegree_wielandtTensor_eq_primitiveIndex {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (wielandtTensor m n).primitiveDegree = (Matrix.wielandtMatrix n).primitiveIndex := by
  rw [primitiveDegree_eq_primitiveIndex_majorizationMatrix hm (isPrimitive_wielandtTensor hm hn)
    (isMajorizationSupported_wielandtTensor m n), majorizationMatrix_wielandtTensor hm n]

/-- For `2 ≤ m` and `2 ≤ n`, the order-`m`, dimension-`n` Wielandt hypermatrix has primitive degree
at least `(n - 1) ^ 2 + 1`. -/
theorem wielandtBound_le_primitiveDegree_wielandtTensor {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (n - 1) ^ 2 + 1 ≤ (wielandtTensor m n).primitiveDegree := by
  rw [primitiveDegree_wielandtTensor_eq_primitiveIndex hm hn]
  exact Matrix.wielandtBound_le_primitiveIndex_wielandtMatrix hn

/-- For `2 ≤ m`, the order-`m`, dimension-`2` Wielandt hypermatrix has primitive degree equal to
`2`. -/
theorem primitiveDegree_wielandtTensor_two {m : ℕ} (hm : 2 ≤ m) :
    (wielandtTensor m 2).primitiveDegree = 2 := by
  rw [primitiveDegree_wielandtTensor_eq_primitiveIndex hm (le_refl 2),
    Matrix.primitiveIndex_wielandtMatrix_two]

end WielandtTensor

end Papers.arxiv_1310_8461
