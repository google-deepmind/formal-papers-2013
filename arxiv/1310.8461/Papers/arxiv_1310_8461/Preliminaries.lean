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

/-!
# Preliminaries on Majorization Matrices, Walks, and Column Primitivity

Combinatorial and matrix-theoretic preliminaries for the primitive degree bound on nonnegative
order-`m` hypermatrices (`arXiv:1310.8461v1`, Section 2), developing the majorization-matrix
recurrence for Shao tensor powers, structural sparsity exclusions for primitive hypermatrices,
walks, paths, and cycles of the majorization matrix `M(𝒜)`, bounded-length cycle existence, and
column (`j`-th) primitivity together with the column-maximum formula for `γ(𝒜)`.

## Main declarations

* `Papers.arxiv_1310_8461.tfae_essentiallyPositive`,
  `Papers.arxiv_1310_8461.isPrimitive_iff_isPrimitive_shaoPow`:
  three-way characterization of essential positivity via `majorizationMatrix`, basis contractions,
  and nonzero nonnegative contractions, and Shao-power invariance of primitivity.
* `Papers.arxiv_1310_8461.majorizationMatrix_shaoPow_succ_sum`,
  `Papers.arxiv_1310_8461.majorizationMatrix_shaoPow_add_pos`:
  explicit multi-index expansion of `M(𝒜^{k + 1})` and submultiplicative entry positivity across
  `shaoPow A (a + b)`.
* `Papers.arxiv_1310_8461.exists_ne_majorizationMatrix_pos`,
  `Papers.arxiv_1310_8461.exists_col_pair_majorizationMatrix_pos`,
  `Papers.arxiv_1310_8461.exists_col_lt_majorizationMatrix_pos_fin`:
  off-diagonal column positivity and existence of a column with at least two strictly positive
  entries in `majorizationMatrix A` for primitive `A`.
* `Papers.arxiv_1310_8461.exists_slice_pos`, `Papers.arxiv_1310_8461.exists_cons_pos`,
  `Papers.arxiv_1310_8461.majorizationMatrix_shaoPow_pos_of_ge`:
  mode-`0` slice positivity and persistence of strictly positive columns across higher Shao powers.
* `Papers.arxiv_1310_8461.IsMajorizationWalk`, `Papers.arxiv_1310_8461.IsMajorizationPath`,
  `Papers.arxiv_1310_8461.IsMajorizationCycle`, `Papers.arxiv_1310_8461.exists_walk_from`,
  `Papers.arxiv_1310_8461.IsMajorizationCycle.rotate`,
  `Papers.arxiv_1310_8461.IsMajorizationWalk.exists_cycle_le_sub`,
  `Papers.arxiv_1310_8461.IsMajorizationWalk.exists_cycle_of_not_injective`:
  directed walks, paths, and cycles of `majorizationMatrix A`, arbitrary-length off-diagonal walk
  construction, cycle rotation, and minimal closed subwalk extraction.
* `Papers.arxiv_1310_8461.IsMajorizationWalk.majorizationMatrix_shaoPow_pos`,
  `Papers.arxiv_1310_8461.exists_cycle_le_card_sub_one`,
  `Papers.arxiv_1310_8461.exists_diag_shaoPow_pos`:
  positivity of `(M(𝒜^L))_{w_L, w_0}` along a walk of length `L`, existence of a cycle of length at
  most `|V| - 1` with positive diagonal entries in `M(𝒜^t)`, and existence of a positive diagonal
  entry in `M(𝒜^l)` for some `1 ≤ l ≤ |V| - 1`.
* `Papers.arxiv_1310_8461.IsColPrimitive`, `Papers.arxiv_1310_8461.colPrimitiveDegree`,
  `Papers.arxiv_1310_8461.colPrimitiveDegree_le_mul_shaoPow`,
  `Papers.arxiv_1310_8461.primitiveDegree_eq_sup_colPrimitiveDegree`:
  column primitivity, column primitive degree `γ_j(𝒜)`, behavior under Shao tensor powers, and the
  identity `γ(𝒜) = max_j γ_j(𝒜)`.

## Source correspondence

* `main.tex` (`arXiv:1310.8461v1`), Section 2:
  * Proposition 2.1 (`main.tex:105–112`) -> `Papers.arxiv_1310_8461.tfae_essentiallyPositive`;
  * Definitions 2.2 and 2.3 (`main.tex:115–120`) -> `Hypermatrix.IsEssentiallyPositive`,
    `Hypermatrix.isEssentiallyPositive_iff_majorizationMatrix_pos`,
    `Hypermatrix.isEssentiallyPositive_iff_contract_single_pos`
    (in `PaperLib.LinearAlgebra.NonnegativeTensor.Primitivity`);
  * Definition 2.4 (`main.tex:124–125`) -> `Hypermatrix.changMap`, `Hypermatrix.IsPrimitive`,
    `Hypermatrix.primitiveDegree`
    (in `PaperLib.LinearAlgebra.NonnegativeTensor.Primitivity`);
  * Proposition 2.5 (`main.tex:129–132`) ->
    `Hypermatrix.isPrimitive_iff_exists_shaoPow_isEssentiallyPositive`,
    `Hypermatrix.primitiveDegree_eq_sInf_shaoPow`
    (in `PaperLib.LinearAlgebra.NonnegativeTensor.Primitivity`);
  * Remark 2.6 (`main.tex:134–136`) ->
    `Hypermatrix.isPrimitive_iff_exists_majorizationMatrix_shaoPow_pos`,
    `Hypermatrix.primitiveDegree_eq_sInf_majorizationMatrix`
    (in `PaperLib.LinearAlgebra.NonnegativeTensor.Primitivity`);
  * Proposition 2.7 (`main.tex:140–144`) ->
    `Papers.arxiv_1310_8461.exists_ne_majorizationMatrix_pos` (part (i)),
    `Papers.arxiv_1310_8461.exists_col_pair_majorizationMatrix_pos`,
    `Papers.arxiv_1310_8461.exists_col_lt_majorizationMatrix_pos_fin` (part (ii));
  * Equation (2.1) (`main.tex:174`) ->
    `Papers.arxiv_1310_8461.majorizationMatrix_shaoPow_succ_sum`;
  * Corollary 2.8 (`main.tex:179–183`) -> `Papers.arxiv_1310_8461.exists_slice_pos`,
    `Papers.arxiv_1310_8461.exists_cons_pos` (part (i)),
    `Papers.arxiv_1310_8461.majorizationMatrix_shaoPow_pos_of_ge` (part (ii), with
    `Hypermatrix.majorizationMatrix_shaoPow_pos_of_le` in
    `PaperLib.LinearAlgebra.NonnegativeTensor.Primitivity` also covering the non-primitive
    persistence remark preceding Definition 2.14);
  * Proposition 2.9 (`main.tex:185–186`) ->
    `Papers.arxiv_1310_8461.isPrimitive_iff_isPrimitive_shaoPow`;
  * Definition 2.10 (`main.tex:190–196`) -> `Papers.arxiv_1310_8461.IsMajorizationWalk`,
    `Papers.arxiv_1310_8461.IsMajorizationPath`, `Papers.arxiv_1310_8461.IsMajorizationCycle`;
  * Lemma 2.11 (`main.tex:198`) ->
    `Papers.arxiv_1310_8461.IsMajorizationWalk.majorizationMatrix_shaoPow_pos`;
  * Lemma 2.12 (`main.tex:211`) -> `Papers.arxiv_1310_8461.exists_diag_shaoPow_pos`;
  * Remark 2.13 (`main.tex:244–249`) -> `Papers.arxiv_1310_8461.exists_cycle_le_card_sub_one`;
  * Definition 2.14 (`main.tex:253–256`) -> `Papers.arxiv_1310_8461.IsColPrimitive`,
    `Papers.arxiv_1310_8461.colPrimitiveDegree`;
  * Proposition 2.15 (`main.tex:259–261`) ->
    `Papers.arxiv_1310_8461.primitiveDegree_eq_sup_colPrimitiveDegree`.
-/

public section

namespace Papers.arxiv_1310_8461

open Hypermatrix

/-! ### Section 1: Essential positivity, majorization recurrence, and power invariance -/

section EssentialPositivityAndRecurrence

/-- Three-way equivalence for a nonnegative hypermatrix `A` of order `2 ≤ m` between entrywise
positivity of `majorizationMatrix A`, strict positivity of `contract A (Pi.single j 1)` on every
standard basis vector, and strict positivity of `contract A x` on every nonzero nonnegative vector
`x`. -/
theorem tfae_essentiallyPositive {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsNonneg) :
    List.TFAE [
      ∀ i j : V, 0 < majorizationMatrix A i j,
      ∀ j i : V, 0 < contract A (Pi.single j 1) i,
      ∀ x : V → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → ∀ i, 0 < contract A x i] := by
  have h12 : (∀ i j : V, 0 < majorizationMatrix A i j) ↔
      ∀ j i : V, 0 < contract A (Pi.single j 1) i :=
    forall_majorizationMatrix_pos_iff_forall_contract_single_pos hm A
  have h13 : (∀ i j : V, 0 < majorizationMatrix A i j) ↔
      ∀ x : V → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → ∀ i, 0 < contract A x i :=
    ⟨fun hM ↦ ((isEssentiallyPositive_iff A).mp
        ((isEssentiallyPositive_iff_majorizationMatrix_pos hm A).mpr ⟨hA, hM⟩)).2,
      fun hx ↦ ((isEssentiallyPositive_iff_majorizationMatrix_pos hm A).mp
        ((isEssentiallyPositive_iff A).mpr ⟨hA, hx⟩)).2⟩
  intro p hp q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> tauto

private lemma isNonneg_of_isPrimitive {m : ℕ} {V : Type*} [Fintype V] {A : Hypermatrix m V ℝ}
    (hA : A.IsPrimitive) : A.IsNonneg :=
  ((isPrimitive_iff A).mp hA).1

/-- Explicit multi-index expansion of `(M(𝒜^{k + 1}))_{u, j}` in terms of `A` and the `j`-th column
of `M(𝒜^k)`. -/
theorem majorizationMatrix_shaoPow_succ_sum {d : ℕ} {V R : Type*} [Fintype V] [CommSemiring R]
    (A : Hypermatrix (d + 1) V R) (k : ℕ) (u j : V) :
    majorizationMatrix (shaoPow A (k + 1)) u j =
      ∑ idx : Fin d → V,
        A (Fin.cons u idx) * ∏ l : Fin d, majorizationMatrix (shaoPow A k) (idx l) j := by
  rw [majorizationMatrix_shaoPow_succ (Nat.succ_pos d) A k u j, contract_apply_succ]

/-- Submultiplicative positivity for Shao tensor powers: if `A` is nonnegative (`1 ≤ m`),
`0 < majorizationMatrix (shaoPow A a) u i`, and `0 < majorizationMatrix (shaoPow A b) i j`, then
`0 < majorizationMatrix (shaoPow A (a + b)) u j`. -/
theorem majorizationMatrix_shaoPow_add_pos {m : ℕ} {V : Type*} [Fintype V] (hm : 1 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsNonneg) {a b : ℕ} {u i j : V}
    (ha : 0 < majorizationMatrix (shaoPow A a) u i)
    (hb : 0 < majorizationMatrix (shaoPow A b) i j) :
    0 < majorizationMatrix (shaoPow A (a + b)) u j := by
  rw [majorizationMatrix_shaoPow_add hm A a b u j, contract_apply_succ]
  have hAa : (shaoPow A a).IsNonneg := hA.shaoPow a
  have hAb : (shaoPow A b).IsNonneg := hA.shaoPow b
  have hterm : 0 < shaoPow A a (Fin.cons u (fun _ : Fin ((m - 1) ^ a) ↦ i)) *
      ∏ _l : Fin ((m - 1) ^ a), majorizationMatrix (shaoPow A b) i j := by
    rw [← majorizationMatrix_succ_apply (shaoPow A a) u i, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    exact mul_pos ha (pow_pos hb ((m - 1) ^ a))
  exact hterm.trans_le (Finset.single_le_sum
    (fun idx _ ↦ mul_nonneg ((isNonneg_iff _).mp hAa _)
      (Finset.prod_nonneg fun l _ ↦ majorizationMatrix_nonneg_of_isNonneg hAb (idx l) j))
    (Finset.mem_univ (fun _ ↦ i)))

/-- A nonnegative hypermatrix `A` of order `2 ≤ m` is primitive if and only if its `a`-th Shao
tensor power `shaoPow A a` (`0 < a`) is primitive. -/
theorem isPrimitive_iff_isPrimitive_shaoPow {m : ℕ} {V : Type*} [Fintype V] (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsNonneg) {a : ℕ} (ha : 0 < a) :
    A.IsPrimitive ↔ (shaoPow A a).IsPrimitive :=
  (isPrimitive_shaoPow_iff hm hA ha).symm

end EssentialPositivityAndRecurrence

/-! ### Section 2: Necessary column conditions and slice/column corollaries for primitivity -/

section NecessaryConditions

/-- In any primitive hypermatrix `A` of order `2 ≤ m` on a nontrivial finite index type `V`, every
column `j` of `majorizationMatrix A` contains a strictly positive off-diagonal entry `i ≠ j`. -/
theorem exists_ne_majorizationMatrix_pos {m : ℕ} {V : Type*} [Fintype V] [Nontrivial V]
    (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsPrimitive) (j : V) :
    ∃ i : V, i ≠ j ∧ 0 < majorizationMatrix A i j := by
  by_contra hall
  push Not at hall
  have hAnn : A.IsNonneg := isNonneg_of_isPrimitive hA
  have hzero (i : V) (hi : i ≠ j) : majorizationMatrix A i j = 0 :=
    le_antisymm (hall i hi) (majorizationMatrix_nonneg_of_isNonneg hAnn i j)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hind : ∀ (r : ℕ) (u : V), u ≠ j → majorizationMatrix (shaoPow A (r + 1)) u j = 0 := by
    intro r
    induction r with
    | zero =>
      intro u hu
      rw [majorizationMatrix_shaoPow_one (Nat.succ_pos _)]
      exact hzero u hu
    | succ r ih =>
      intro u hu
      rw [majorizationMatrix_shaoPow_succ_sum A (r + 1) u j]
      refine Finset.sum_eq_zero fun idx _ ↦ ?_
      classical
      by_cases hconst : idx = fun _ ↦ j
      · subst hconst
        rw [← majorizationMatrix_succ_apply A u j, hzero u hu, zero_mul]
      · obtain ⟨l, hl⟩ := Function.ne_iff.mp hconst
        rw [Finset.prod_eq_zero (Finset.mem_univ l) (ih (idx l) hl), mul_zero]
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hA.primitiveDegree_pos
  obtain ⟨u, hu⟩ := exists_ne j
  have hpos := hA.majorizationMatrix_shaoPow_primitiveDegree_pos (Nat.le_add_left 2 d) u j
  rw [hr, hind r u hu] at hpos
  exact lt_irrefl 0 hpos

/-- For any primitive hypermatrix `A` of order `2 ≤ m` on a nontrivial finite index type `V`, some
column `j` of `majorizationMatrix A` contains at least two distinct strictly positive entries. -/
theorem exists_col_pair_majorizationMatrix_pos {m : ℕ} {V : Type*} [Fintype V]
    [Nontrivial V] (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsPrimitive) :
    ∃ j u v : V, u ≠ v ∧ 0 < majorizationMatrix A u j ∧ 0 < majorizationMatrix A v j := by
  by_contra hall
  push Not at hall
  have hAnn : A.IsNonneg := isNonneg_of_isPrimitive hA
  have hcol (j : V) : ∃ w : V, ∀ u : V, u ≠ w → majorizationMatrix A u j = 0 := by
    by_cases hex : ∃ w : V, 0 < majorizationMatrix A w j
    · obtain ⟨w, hw⟩ := hex
      exact ⟨w, fun u hu ↦ le_antisymm (hall j w u hu.symm hw)
        (majorizationMatrix_nonneg_of_isNonneg hAnn u j)⟩
    · push Not at hex
      obtain ⟨w⟩ := (inferInstance : Nonempty V)
      exact ⟨w, fun u _ ↦ le_antisymm (hex u)
        (majorizationMatrix_nonneg_of_isNonneg hAnn u j)⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hind : ∀ (r : ℕ) (j : V),
      ∃ w : V, ∀ v : V, v ≠ w → majorizationMatrix (shaoPow A (r + 1)) v j = 0 := by
    intro r
    induction r with
    | zero =>
      intro j
      obtain ⟨w, hw⟩ := hcol j
      refine ⟨w, fun v hv ↦ ?_⟩
      rw [majorizationMatrix_shaoPow_one (Nat.succ_pos _)]
      exact hw v hv
    | succ r ih =>
      intro j
      obtain ⟨w₁, hw₁⟩ := ih j
      obtain ⟨w₂, hw₂⟩ := hcol w₁
      refine ⟨w₂, fun v hv ↦ ?_⟩
      rw [majorizationMatrix_shaoPow_succ_sum A (r + 1) v j]
      refine Finset.sum_eq_zero fun idx _ ↦ ?_
      classical
      by_cases hconst : idx = fun _ ↦ w₁
      · subst hconst
        rw [← majorizationMatrix_succ_apply A v w₁, hw₂ v hv, zero_mul]
      · obtain ⟨l, hl⟩ := Function.ne_iff.mp hconst
        rw [Finset.prod_eq_zero (Finset.mem_univ l) (hw₁ (idx l) hl), mul_zero]
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hA.primitiveDegree_pos
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨w, hw⟩ := hind r u
  by_cases huw : u = w
  · have hvw : v ≠ w := fun h ↦ huv (huw.trans h.symm)
    have hpos := hA.majorizationMatrix_shaoPow_primitiveDegree_pos (Nat.le_add_left 2 d) v u
    rw [hr, hw v hvw] at hpos
    exact lt_irrefl 0 hpos
  · have hpos := hA.majorizationMatrix_shaoPow_primitiveDegree_pos (Nat.le_add_left 2 d) u u
    rw [hr, hw u huw] at hpos
    exact lt_irrefl 0 hpos

/-- Ordered `Fin n` specialization: for any primitive hypermatrix `A : Hypermatrix m (Fin n) ℝ`
with `2 ≤ m` and `2 ≤ n`, there exist `j u v : Fin n` with `u < v`, `0 < majorizationMatrix A u j`,
and `0 < majorizationMatrix A v j`. -/
theorem exists_col_lt_majorizationMatrix_pos_fin {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {A : Hypermatrix m (Fin n) ℝ} (hA : A.IsPrimitive) :
    ∃ j u v : Fin n, u < v ∧ 0 < majorizationMatrix A u j ∧ 0 < majorizationMatrix A v j := by
  have : Nontrivial (Fin n) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  obtain ⟨j, u, v, huv, hu, hv⟩ := exists_col_pair_majorizationMatrix_pos hm hA
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · exact ⟨j, u, v, hlt, hu, hv⟩
  · exact ⟨j, v, u, hgt, hv, hu⟩

/-- Every mode-`0` slice `u : V` of a primitive hypermatrix `A` of order `2 ≤ m` contains at least
one strictly positive entry. -/
theorem exists_slice_pos {m : ℕ} {V : Type*} [Fintype V] (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsPrimitive) (u : V) :
    ∃ idx : Fin m → V, idx ⟨0, by omega⟩ = u ∧ 0 < A idx :=
  exists_pos_of_majorizationMatrix_shaoPow_pos hm (isNonneg_of_isPrimitive hA)
    hA.primitiveDegree_pos (hA.majorizationMatrix_shaoPow_primitiveDegree_pos hm u u)

/-- Successor-order formulation of mode-`0` slice positivity: for a primitive hypermatrix
`A : Hypermatrix (d + 1) V ℝ` with `1 ≤ d` and any `u : V`, there exists `idx : Fin d → V` with
`0 < A (Fin.cons u idx)`. -/
theorem exists_cons_pos {d : ℕ} {V : Type*} [Fintype V] (hd : 1 ≤ d)
    {A : Hypermatrix (d + 1) V ℝ} (hA : A.IsPrimitive) (u : V) :
    ∃ idx : Fin d → V, 0 < A (Fin.cons u idx) := by
  obtain ⟨idx, h0, hpos⟩ := exists_slice_pos (by omega) hA u
  refine ⟨Fin.tail idx, ?_⟩
  have hcons : Fin.cons u (Fin.tail idx) = idx := by
    rw [← h0]
    exact Fin.cons_self_tail idx
  rwa [hcons]

/-- For a primitive hypermatrix `A` of order `2 ≤ m`, if column `k` of
`majorizationMatrix (shaoPow A T)` (`0 < T`) is strictly positive, then column `k` of
`majorizationMatrix (shaoPow A t)` remains strictly positive for every `t ≥ T`. -/
theorem majorizationMatrix_shaoPow_pos_of_ge {m : ℕ} {V : Type*} [Fintype V]
    (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsPrimitive) {k : V} {T : ℕ} (hT : 0 < T)
    (hcol : ∀ u : V, 0 < majorizationMatrix (shaoPow A T) u k) {t : ℕ} (ht : T ≤ t) (u : V) :
    0 < majorizationMatrix (shaoPow A t) u k :=
  majorizationMatrix_shaoPow_pos_of_le hm (isNonneg_of_isPrimitive hA) hT hcol ht u

end NecessaryConditions

/-! ### Section 3: Walks, paths, and cycles of the majorization matrix -/

section WalksAndCycles

/-- A sequence `w : Fin (L + 1) → V` is a walk of length `L` of `majorizationMatrix A` if
`0 < majorizationMatrix A (w k.succ) (w k.castSucc)` for every step `k : Fin L`. -/
@[expose] def IsMajorizationWalk {m : ℕ} {V : Type*} (A : Hypermatrix m V ℝ) {L : ℕ}
    (w : Fin (L + 1) → V) : Prop :=
  ∀ k : Fin L, 0 < majorizationMatrix A (w k.succ) (w k.castSucc)

/-- Definitional expansion of `IsMajorizationWalk`. -/
theorem isMajorizationWalk_def {m : ℕ} {V : Type*} (A : Hypermatrix m V ℝ) {L : ℕ}
    (w : Fin (L + 1) → V) :
    IsMajorizationWalk A w =
      ∀ k : Fin L, 0 < majorizationMatrix A (w k.succ) (w k.castSucc) := rfl

/-- Characterization of `IsMajorizationWalk` in terms of step positivity. -/
@[grind =] theorem isMajorizationWalk_iff {m : ℕ} {V : Type*} (A : Hypermatrix m V ℝ)
    {L : ℕ} (w : Fin (L + 1) → V) :
    IsMajorizationWalk A w ↔
      ∀ k : Fin L, 0 < majorizationMatrix A (w k.succ) (w k.castSucc) := Iff.rfl

/-- A sequence `w : Fin (L + 1) → V` is a path of length `L` of `majorizationMatrix A` if `w` is a
walk of `majorizationMatrix A` with pairwise distinct vertices. -/
@[expose] def IsMajorizationPath {m : ℕ} {V : Type*} (A : Hypermatrix m V ℝ) {L : ℕ}
    (w : Fin (L + 1) → V) : Prop :=
  IsMajorizationWalk A w ∧ Function.Injective w

/-- Definitional expansion of `IsMajorizationPath`. -/
theorem isMajorizationPath_def {m : ℕ} {V : Type*} (A : Hypermatrix m V ℝ) {L : ℕ}
    (w : Fin (L + 1) → V) :
    IsMajorizationPath A w = (IsMajorizationWalk A w ∧ Function.Injective w) := rfl

/-- Characterization of `IsMajorizationPath` as an injective majorization walk. -/
@[grind =] theorem isMajorizationPath_iff {m : ℕ} {V : Type*} (A : Hypermatrix m V ℝ)
    {L : ℕ} (w : Fin (L + 1) → V) :
    IsMajorizationPath A w ↔ IsMajorizationWalk A w ∧ Function.Injective w := Iff.rfl

/-- A sequence `w : Fin (L + 1) → V` is a cycle of length `L` of `majorizationMatrix A` if `1 ≤ L`,
`w` is a walk of `majorizationMatrix A`, the initial `L` vertices `w k.castSucc` are pairwise
distinct, and `w 0 = w (Fin.last L)`. -/
@[expose] def IsMajorizationCycle {m : ℕ} {V : Type*} (A : Hypermatrix m V ℝ) {L : ℕ}
    (w : Fin (L + 1) → V) : Prop :=
  1 ≤ L ∧ IsMajorizationWalk A w ∧
    (∀ i k : Fin L, i ≠ k → w i.castSucc ≠ w k.castSucc) ∧ w 0 = w (Fin.last L)

/-- Definitional expansion of `IsMajorizationCycle`. -/
theorem isMajorizationCycle_def {m : ℕ} {V : Type*} (A : Hypermatrix m V ℝ) {L : ℕ}
    (w : Fin (L + 1) → V) :
    IsMajorizationCycle A w =
      (1 ≤ L ∧ IsMajorizationWalk A w ∧
        (∀ i k : Fin L, i ≠ k → w i.castSucc ≠ w k.castSucc) ∧ w 0 = w (Fin.last L)) := rfl

/-- Characterization of `IsMajorizationCycle`. -/
@[grind =] theorem isMajorizationCycle_iff {m : ℕ} {V : Type*} (A : Hypermatrix m V ℝ)
    {L : ℕ} (w : Fin (L + 1) → V) :
    IsMajorizationCycle A w ↔
      1 ≤ L ∧ IsMajorizationWalk A w ∧
        (∀ i k : Fin L, i ≠ k → w i.castSucc ≠ w k.castSucc) ∧ w 0 = w (Fin.last L) := Iff.rfl

private def cycleShift {L : ℕ} (r k : Fin L) : Fin L :=
  ⟨((k : ℕ) + (r : ℕ)) % L, Nat.mod_lt _ r.pos⟩

private lemma val_cycleShift {L : ℕ} (r k : Fin L) :
    (cycleShift r k : ℕ) =
      if (k : ℕ) + (r : ℕ) < L then (k : ℕ) + (r : ℕ) else (k : ℕ) + (r : ℕ) - L := by
  dsimp [cycleShift]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega)]
    exact Nat.mod_eq_of_lt (by omega)

private lemma cycleShift_injective {L : ℕ} (r : Fin L) : Function.Injective (cycleShift r) := by
  intro i k hik
  have hval : (cycleShift r i : ℕ) = (cycleShift r k : ℕ) := congrArg Fin.val hik
  rw [val_cycleShift, val_cycleShift] at hval
  split_ifs at hval <;> exact Fin.ext (by omega)

private lemma cycleShift_surjective {L : ℕ} (r : Fin L) : Function.Surjective (cycleShift r) :=
  Finite.surjective_of_injective (cycleShift_injective r)

private def rotateCycleWalk {V : Type*} {L : ℕ} (w : Fin (L + 1) → V) (r : Fin L) :
    Fin (L + 1) → V :=
  Fin.lastCases (w r.castSucc) (fun k : Fin L ↦ w (cycleShift r k).castSucc)

private lemma rotateCycleWalk_castSucc {V : Type*} {L : ℕ} (w : Fin (L + 1) → V) (r k : Fin L) :
    rotateCycleWalk w r k.castSucc = w (cycleShift r k).castSucc :=
  Fin.lastCases_castSucc k

private lemma rotateCycleWalk_last {V : Type*} {L : ℕ} (w : Fin (L + 1) → V) (r : Fin L) :
    rotateCycleWalk w r (Fin.last L) = w r.castSucc :=
  Fin.lastCases_last

private lemma isMajorizationCycle_rotateCycleWalk {m : ℕ} {V : Type*} {A : Hypermatrix m V ℝ}
    {L : ℕ} {w : Fin (L + 1) → V} (hw : IsMajorizationCycle A w) (r : Fin L) :
    rotateCycleWalk w r 0 = w r.castSucc ∧ IsMajorizationCycle A (rotateCycleWalk w r) ∧
      { rotateCycleWalk w r k.castSucc | k : Fin L } = { w k.castSucc | k : Fin L } := by
  rcases (isMajorizationCycle_iff A w).mp hw with ⟨hL, hwalk, hdist, hend⟩
  have hw'0 : rotateCycleWalk w r 0 = w r.castSucc := by
    let z : Fin L := ⟨0, r.pos⟩
    have h0 : (0 : Fin (L + 1)) = z.castSucc := rfl
    rw [h0, rotateCycleWalk_castSucc]
    have hz : cycleShift r z = r := by
      apply Fin.ext
      rw [val_cycleShift]
      simp [z, r.isLt]
    rw [hz]
  have hw'_succ (k : Fin L) : rotateCycleWalk w r k.succ = w (cycleShift r k).succ := by
    by_cases hk : (k : ℕ) + 1 = L
    · have hks : k.succ = Fin.last L := Fin.ext (by simp [hk])
      rw [hks, rotateCycleWalk_last]
      by_cases hr0 : (r : ℕ) = 0
      · have hss : (cycleShift r k).succ = Fin.last L := by
          apply Fin.ext
          simp only [Fin.val_succ, Fin.val_last, val_cycleShift]
          split_ifs <;> omega
        have hr_eq : r.castSucc = 0 := Fin.ext (by simp [hr0])
        rw [hss, hr_eq, hend]
      · have hss : (cycleShift r k).succ = r.castSucc := by
          apply Fin.ext
          simp only [Fin.val_succ, Fin.val_castSucc, val_cycleShift]
          split_ifs <;> omega
        rw [hss]
    · have hklt : (k : ℕ) + 1 < L := by omega
      let k₁ : Fin L := ⟨(k : ℕ) + 1, hklt⟩
      have hks : k.succ = k₁.castSucc := rfl
      rw [hks, rotateCycleWalk_castSucc]
      by_cases heqL : (k : ℕ) + 1 + (r : ℕ) = L
      · have h0 : (cycleShift r k₁).castSucc = 0 := by
          apply Fin.ext
          simp only [Fin.val_castSucc, Fin.val_zero, val_cycleShift, k₁]
          split_ifs <;> omega
        have hlast : (cycleShift r k).succ = Fin.last L := by
          apply Fin.ext
          simp only [Fin.val_succ, Fin.val_last, val_cycleShift]
          split_ifs <;> omega
        rw [h0, hlast, hend]
      · have hstep : (cycleShift r k₁).castSucc = (cycleShift r k).succ := by
          apply Fin.ext
          simp only [Fin.val_castSucc, Fin.val_succ, val_cycleShift, k₁]
          split_ifs <;> omega
        rw [hstep]
  refine ⟨hw'0, (isMajorizationCycle_iff A _).mpr ⟨hL, ?_, ?_, ?_⟩, ?_⟩
  · refine (isMajorizationWalk_iff A _).mpr fun k ↦ ?_
    rw [hw'_succ k, rotateCycleWalk_castSucc]
    exact (isMajorizationWalk_iff A w).mp hwalk (cycleShift r k)
  · intro i k hik
    rw [rotateCycleWalk_castSucc, rotateCycleWalk_castSucc]
    exact hdist _ _ fun heq ↦ hik (cycleShift_injective r heq)
  · rw [rotateCycleWalk_last]
    exact hw'0
  · ext v
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · rw [rotateCycleWalk_castSucc] at hk
      exact ⟨cycleShift r k, hk⟩
    · obtain ⟨i, rfl⟩ := cycleShift_surjective r k
      refine ⟨i, ?_⟩
      rw [rotateCycleWalk_castSucc]
      exact hk

/-- Rotating a cycle `w : Fin (L + 1) → V` of `majorizationMatrix A` to start at `w r.castSucc`
(`r : Fin L`) produces another cycle `w'` of length `L` starting at `w r.castSucc` with the same set
of initial cycle vertices `{ w k.castSucc | k : Fin L }`. -/
theorem IsMajorizationCycle.rotate {m : ℕ} {V : Type*} {A : Hypermatrix m V ℝ} {L : ℕ}
    {w : Fin (L + 1) → V} (hw : IsMajorizationCycle A w) (r : Fin L) :
    ∃ w' : Fin (L + 1) → V, w' 0 = w r.castSucc ∧ IsMajorizationCycle A w' ∧
      { w' k.castSucc | k : Fin L } = { w k.castSucc | k : Fin L } :=
  ⟨rotateCycleWalk w r, isMajorizationCycle_rotateCycleWalk hw r⟩

/-- Minimal closed subwalk extraction: if `w : Fin (L + 1) → V` is a walk of `majorizationMatrix A`
and `u < v` satisfy `w u = w v`, then `w` contains a cycle `c : Fin (t + 1) → V` of
`majorizationMatrix A` of length `1 ≤ t ≤ (v : ℕ) - (u : ℕ)` whose vertices lie in `Set.range w`. -/
theorem IsMajorizationWalk.exists_cycle_le_sub {m : ℕ} {V : Type*} {A : Hypermatrix m V ℝ}
    {L : ℕ} {w : Fin (L + 1) → V} (hw : IsMajorizationWalk A w) {u v : Fin (L + 1)}
    (huv : u < v) (heq : w u = w v) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ (v : ℕ) - (u : ℕ) ∧
      ∃ c : Fin (t + 1) → V, IsMajorizationCycle A c ∧ Set.range c ⊆ Set.range w := by
  let S : Set ℕ :=
    { t : ℕ | ∃ a b : Fin (L + 1), a < b ∧ (b : ℕ) - (a : ℕ) = t ∧ w a = w b }
  have hmem₀ : (v : ℕ) - (u : ℕ) ∈ S := ⟨u, v, huv, rfl, heq⟩
  let t : ℕ := sInf S
  obtain ⟨a, b, hab, hba, hwab⟩ := Nat.sInf_mem (⟨_, hmem₀⟩ : S.Nonempty)
  have ht_le : t ≤ (v : ℕ) - (u : ℕ) := Nat.sInf_le hmem₀
  have hab_lt : (a : ℕ) < (b : ℕ) := hab
  have ht_pos : 1 ≤ t := by omega
  have hb_le : (b : ℕ) ≤ L := Nat.le_of_lt_succ b.isLt
  let c : Fin (t + 1) → V := fun x ↦ w ⟨(a : ℕ) + (x : ℕ), by omega⟩
  refine ⟨t, ht_pos, ht_le, c, (isMajorizationCycle_iff A c).mpr ⟨ht_pos, ?_, ?_, ?_⟩, ?_⟩
  · refine (isMajorizationWalk_iff A c).mpr fun k ↦ ?_
    let idx : Fin L := ⟨(a : ℕ) + (k : ℕ), by omega⟩
    have hc0 : c k.castSucc = w idx.castSucc := rfl
    have hc1 : c k.succ = w idx.succ :=
      congrArg w (Fin.ext (by simp [idx, Nat.add_assoc]))
    rw [hc0, hc1]
    exact (isMajorizationWalk_iff A w).mp hw idx
  · intro i k hik hcik
    have hcontra {p q : Fin t} (hpq : p < q) (hcpq : c p.castSucc = c q.castSucc) : False := by
      have hpq_nat : (p : ℕ) < (q : ℕ) := hpq
      let a' : Fin (L + 1) := ⟨(a : ℕ) + (p : ℕ), by omega⟩
      let b' : Fin (L + 1) := ⟨(a : ℕ) + (q : ℕ), by omega⟩
      have hab' : a' < b' := Fin.mk_lt_mk.mpr (by omega)
      have hmem' : (b' : ℕ) - (a' : ℕ) ∈ S := ⟨a', b', hab', rfl, hcpq⟩
      have hle' : t ≤ (b' : ℕ) - (a' : ℕ) := Nat.sInf_le hmem'
      have hsub_lt : (b' : ℕ) - (a' : ℕ) < t := by simp [a', b']; omega
      omega
    rcases lt_or_gt_of_ne hik with hlt | hgt
    · exact hcontra hlt hcik
    · exact hcontra hgt hcik.symm
  · have ha0 : (⟨(a : ℕ) + 0, by omega⟩ : Fin (L + 1)) = a := Fin.ext (Nat.add_zero _)
    have hbt : (⟨(a : ℕ) + t, by omega⟩ : Fin (L + 1)) = b := Fin.ext (by dsimp [t]; omega)
    change w ⟨(a : ℕ) + 0, _⟩ = w ⟨(a : ℕ) + t, _⟩
    rw [ha0, hbt, hwab]
  · rintro _ ⟨x, rfl⟩
    exact ⟨⟨(a : ℕ) + (x : ℕ), by omega⟩, rfl⟩

/-- Any non-injective walk `w : Fin (L + 1) → V` of `majorizationMatrix A` contains a cycle of
length `1 ≤ t ≤ L` whose vertices lie in `Set.range w`. -/
theorem IsMajorizationWalk.exists_cycle_of_not_injective {m : ℕ} {V : Type*} {A : Hypermatrix m V ℝ}
    {L : ℕ} {w : Fin (L + 1) → V} (hw : IsMajorizationWalk A w) (hninj : ¬ Function.Injective w) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ L ∧
      ∃ c : Fin (t + 1) → V, IsMajorizationCycle A c ∧ Set.range c ⊆ Set.range w := by
  have hex : ∃ u v : Fin (L + 1), u ≠ v ∧ w u = w v := by
    by_contra hall
    push Not at hall
    exact hninj fun u v heq ↦ by_contra fun hne ↦ hall u v hne heq
  obtain ⟨u, v, huv, heq⟩ := hex
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · obtain ⟨t, ht1, htv, c, hc, hsub⟩ := hw.exists_cycle_le_sub hlt heq
    exact ⟨t, ht1, htv.trans (by have := v.isLt; omega), c, hc, hsub⟩
  · obtain ⟨t, ht1, htu, c, hc, hsub⟩ := hw.exists_cycle_le_sub hgt heq.symm
    exact ⟨t, ht1, htu.trans (by have := u.isLt; omega), c, hc, hsub⟩

/-- From any starting vertex `j : V` on a nontrivial finite index type `V`, a primitive hypermatrix
`A` of order `2 ≤ m` admits a walk of `majorizationMatrix A` of arbitrary length `L` with no
immediate self-loops `w k.succ = w k.castSucc`. -/
theorem exists_walk_from {m : ℕ} {V : Type*} [Fintype V] [Nontrivial V]
    (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsPrimitive) (j : V) (L : ℕ) :
    ∃ w : Fin (L + 1) → V, w 0 = j ∧ IsMajorizationWalk A w ∧
      ∀ k : Fin L, w k.succ ≠ w k.castSucc := by
  induction L with
  | zero =>
    exact ⟨fun _ ↦ j, rfl, (isMajorizationWalk_iff A _).mpr fun k ↦ Fin.elim0 k,
      fun k ↦ Fin.elim0 k⟩
  | succ L ih =>
    obtain ⟨w, hw0, hwalk, hne⟩ := ih
    obtain ⟨v, hv_ne, hv_pos⟩ := exists_ne_majorizationMatrix_pos hm hA (w (Fin.last L))
    refine ⟨Fin.snoc w v, ?_, (isMajorizationWalk_iff A _).mpr ?_, ?_⟩
    · have h0 : (0 : Fin (L + 2)) = (0 : Fin (L + 1)).castSucc := rfl
      rw [h0, Fin.snoc_castSucc, hw0]
    · intro k
      refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · have hs : (Fin.last L).succ = Fin.last (L + 1) := rfl
        rw [hs, Fin.snoc_last, Fin.snoc_castSucc]
        exact hv_pos
      · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact (isMajorizationWalk_iff A w).mp hwalk i
    · intro k
      refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · have hs : (Fin.last L).succ = Fin.last (L + 1) := rfl
        rw [hs, Fin.snoc_last, Fin.snoc_castSucc]
        exact hv_ne
      · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hne i

/-- Along any walk `w : Fin (L + 1) → V` of positive length `1 ≤ L` of `majorizationMatrix A` for a
nonnegative hypermatrix `A` of order `2 ≤ m`, the `(w (Fin.last L), w 0)`-entry of
`majorizationMatrix (shaoPow A L)` is strictly positive. -/
theorem IsMajorizationWalk.majorizationMatrix_shaoPow_pos {m : ℕ} {V : Type*} [Fintype V]
    (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsNonneg) {L : ℕ} (hL : 1 ≤ L)
    {w : Fin (L + 1) → V} (hw : IsMajorizationWalk A w) :
    0 < majorizationMatrix (shaoPow A L) (w (Fin.last L)) (w 0) := by
  have hm1 : 1 ≤ m := Nat.one_le_of_lt hm
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hL
  clear hL
  induction r with
  | zero =>
    rw [majorizationMatrix_shaoPow_one hm1]
    exact (isMajorizationWalk_iff A w).mp hw 0
  | succ r ih =>
    let w₁ : Fin (r + 2) → V := fun k ↦ w k.succ
    have hw₁ : IsMajorizationWalk A w₁ := (isMajorizationWalk_iff A w₁).mpr fun k ↦ by
      have hs : w₁ k.castSucc = w k.succ.castSucc := congrArg w (Fin.succ_castSucc k).symm
      rw [hs]
      exact (isMajorizationWalk_iff A w).mp hw k.succ
    have htail : 0 < majorizationMatrix (shaoPow A (r + 1)) (w (Fin.last (r + 2))) (w 1) :=
      ih hw₁
    have hfirst : 0 < majorizationMatrix (shaoPow A 1) (w 1) (w 0) := by
      rw [majorizationMatrix_shaoPow_one hm1]
      exact (isMajorizationWalk_iff A w).mp hw 0
    exact majorizationMatrix_shaoPow_add_pos hm1 hA htail hfirst

/-- Along any cycle `w : Fin (L + 1) → V` of `majorizationMatrix A` for a nonnegative hypermatrix
`A` of order `2 ≤ m`, the diagonal `(w 0, w 0)`-entry of `majorizationMatrix (shaoPow A L)` is
strictly positive. -/
theorem IsMajorizationCycle.majorizationMatrix_shaoPow_zero_pos {m : ℕ} {V : Type*} [Fintype V]
    (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsNonneg) {L : ℕ} {w : Fin (L + 1) → V}
    (hw : IsMajorizationCycle A w) :
    0 < majorizationMatrix (shaoPow A L) (w 0) (w 0) := by
  rcases (isMajorizationCycle_iff A w).mp hw with ⟨hL, hwalk, -, hend⟩
  have hpos := hwalk.majorizationMatrix_shaoPow_pos hm hA hL
  rwa [← hend] at hpos

/-- Along any cycle `w : Fin (L + 1) → V` of `majorizationMatrix A` for a nonnegative hypermatrix
`A` of order `2 ≤ m`, every cycle vertex `w k.castSucc` (`k : Fin L`) has strictly positive diagonal
entry in `majorizationMatrix (shaoPow A L)`. -/
theorem IsMajorizationCycle.majorizationMatrix_shaoPow_diag_pos {m : ℕ} {V : Type*} [Fintype V]
    (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsNonneg) {L : ℕ} {w : Fin (L + 1) → V}
    (hw : IsMajorizationCycle A w) (k : Fin L) :
    0 < majorizationMatrix (shaoPow A L) (w k.castSucc) (w k.castSucc) := by
  obtain ⟨w', hw'0, hc', -⟩ := hw.rotate k
  rw [← hw'0]
  exact hc'.majorizationMatrix_shaoPow_zero_pos hm hA

/-- Every primitive hypermatrix `A` of order `2 ≤ m` on a nontrivial finite index type `V` admits a
cycle `w : Fin (t + 1) → V` of `majorizationMatrix A` of length `1 ≤ t ≤ Fintype.card V - 1` such
that `0 < majorizationMatrix (shaoPow A t) (w k.castSucc) (w k.castSucc)` for every `k : Fin t`. -/
theorem exists_cycle_le_card_sub_one {m : ℕ} {V : Type*} [Fintype V] [Nontrivial V]
    (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsPrimitive) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ Fintype.card V - 1 ∧
      ∃ w : Fin (t + 1) → V, IsMajorizationCycle A w ∧
        ∀ k : Fin t, 0 < majorizationMatrix (shaoPow A t) (w k.castSucc) (w k.castSucc) := by
  suffices hcycle : ∃ t : ℕ, 1 ≤ t ∧ t ≤ Fintype.card V - 1 ∧
      ∃ w : Fin (t + 1) → V, IsMajorizationCycle A w by
    obtain ⟨t, ht1, htn, w, hw⟩ := hcycle
    exact ⟨t, ht1, htn, w, hw,
      hw.majorizationMatrix_shaoPow_diag_pos hm (isNonneg_of_isPrimitive hA)⟩
  let n : ℕ := Fintype.card V
  have hn : 2 ≤ n := Fintype.one_lt_card
  obtain ⟨j₀⟩ := (inferInstance : Nonempty V)
  obtain ⟨w, -, hwalk, -⟩ := exists_walk_from hm hA j₀ n
  have hninj : ¬ Function.Injective w := by
    intro hinj
    have hcard := Fintype.card_le_of_injective w hinj
    simp only [Fintype.card_fin] at hcard
    omega
  by_cases hcase1 : ∃ u v : Fin (n + 1), u < v ∧ (u, v) ≠ (0, Fin.last n) ∧ w u = w v
  · obtain ⟨u, v, huv, hne_pair, heq⟩ := hcase1
    have hsub_le : (v : ℕ) - (u : ℕ) ≤ n - 1 := by
      have hv : (v : ℕ) ≤ n := Nat.le_of_lt_succ v.isLt
      by_contra hgt
      have hu0 : u = 0 := Fin.ext (by change (u : ℕ) = 0; omega)
      have hvn : v = Fin.last n := Fin.ext (by change (v : ℕ) = n; omega)
      exact hne_pair (Prod.ext hu0 hvn)
    obtain ⟨t, ht1, htv, c, hc, -⟩ := hwalk.exists_cycle_le_sub huv heq
    exact ⟨t, ht1, htv.trans hsub_le, c, hc⟩
  · push Not at hcase1
    have hex_eq : ∃ u v : Fin (n + 1), u < v ∧ w u = w v := by
      by_contra hall
      push Not at hall
      exact hninj fun u v heq ↦ by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hall u v hlt heq
        · exact hall v u hgt heq.symm
    obtain ⟨u₀, v₀, huv₀, heq₀⟩ := hex_eq
    have hpair₀ : (u₀, v₀) = (0, Fin.last n) :=
      by_contra fun hne ↦ hcase1 u₀ v₀ huv₀ hne heq₀
    have hend : w 0 = w (Fin.last n) := by
      rw [← (Prod.mk.inj hpair₀).1, ← (Prod.mk.inj hpair₀).2]
      exact heq₀
    have hdist : ∀ i k : Fin n, i ≠ k → w i.castSucc ≠ w k.castSucc := by
      intro i k hik heq
      rcases lt_or_gt_of_ne hik with hlt | hgt
      · refine hcase1 i.castSucc k.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hlt) (fun hp ↦ ?_) heq
        exact Nat.ne_of_lt k.isLt (congrArg Fin.val (Prod.mk.inj hp).2)
      · refine hcase1 k.castSucc i.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hgt)
          (fun hp ↦ ?_) heq.symm
        exact Nat.ne_of_lt i.isLt (congrArg Fin.val (Prod.mk.inj hp).2)
    have hwham : IsMajorizationCycle A w :=
      (isMajorizationCycle_iff A w).mpr ⟨by omega, hwalk, hdist, hend⟩
    have hsurj_w : Function.Surjective (fun k : Fin n ↦ w k.castSucc) :=
      ((Fintype.bijective_iff_injective_and_card (fun k : Fin n ↦ w k.castSucc)).mpr
        ⟨fun i k heq ↦ by_contra fun hik ↦ hdist i k hik heq, by simp [n]⟩).2
    obtain ⟨col, p, q, hpq, hp, hq⟩ := exists_col_pair_majorizationMatrix_pos hm hA
    obtain ⟨r, hr⟩ := hsurj_w col
    dsimp only at hr
    have hex_w' : ∃ w' : Fin (n + 1) → V,
        IsMajorizationCycle A w' ∧ w' (⟨n - 1, by omega⟩ : Fin n).castSucc = col := by
      by_cases hrn : (r : ℕ) + 1 = n
      · refine ⟨w, hwham, ?_⟩
        have hr_eq : (⟨n - 1, by omega⟩ : Fin n) = r := Fin.ext (by simp; omega)
        rw [hr_eq, hr]
      · let r₀ : Fin n := ⟨(r : ℕ) + 1, by omega⟩
        refine ⟨rotateCycleWalk w r₀, (isMajorizationCycle_rotateCycleWalk hwham r₀).2.1, ?_⟩
        rw [rotateCycleWalk_castSucc]
        have hsh : cycleShift r₀ ⟨n - 1, by omega⟩ = r := by
          apply Fin.ext
          rw [val_cycleShift]
          simp only [r₀]
          split_ifs <;> omega
        rw [hsh, hr]
    obtain ⟨w', hcw', hcol'⟩ := hex_w'
    rcases (isMajorizationCycle_iff A w').mp hcw' with ⟨-, hwalk', hdist', -⟩
    have hsurj_w' : Function.Surjective (fun k : Fin n ↦ w' k.castSucc) :=
      ((Fintype.bijective_iff_injective_and_card (fun k : Fin n ↦ w' k.castSucc)).mpr
        ⟨fun i k heq ↦ by_contra fun hik ↦ hdist' i k hik heq, by simp [n]⟩).2
    obtain ⟨sp, hsp⟩ := hsurj_w' p
    obtain ⟨sq, hsq⟩ := hsurj_w' q
    dsimp only at hsp hsq
    have hex_s : ∃ s : Fin n, 1 ≤ (s : ℕ) ∧ 0 < majorizationMatrix A (w' s.castSucc) col := by
      by_cases hsp0 : (sp : ℕ) = 0
      · have hsq0 : (sq : ℕ) ≠ 0 := fun h0 ↦ hpq (by
          rw [← hsp, ← hsq]
          exact congrArg (fun x : Fin n ↦ w' x.castSucc) (Fin.ext (hsp0.trans h0.symm)))
        exact ⟨sq, by omega, by rw [hsq]; exact hq⟩
      · exact ⟨sp, by omega, by rw [hsp]; exact hp⟩
    obtain ⟨s, hs1, hs_pos⟩ := hex_s
    let t : ℕ := n - (s : ℕ)
    have ht1 : 1 ≤ t := by omega
    have htn : t ≤ n - 1 := by omega
    let c : Fin (t + 1) → V := Fin.lastCases (w' s.castSucc)
      (fun x : Fin t ↦ w' (⟨(s : ℕ) + (x : ℕ), by omega⟩ : Fin n).castSucc)
    have hc_cast (x : Fin t) :
        c x.castSucc = w' (⟨(s : ℕ) + (x : ℕ), by omega⟩ : Fin n).castSucc :=
      Fin.lastCases_castSucc x
    have hc_last : c (Fin.last t) = w' s.castSucc := Fin.lastCases_last
    refine ⟨t, ht1, htn, c, (isMajorizationCycle_iff A c).mpr ⟨ht1, ?_, ?_, ?_⟩⟩
    · refine (isMajorizationWalk_iff A c).mpr fun x ↦ ?_
      by_cases hx : (x : ℕ) + 1 = t
      · have hxs : x.succ = Fin.last t := Fin.ext (by simp [hx])
        rw [hxs, hc_last, hc_cast]
        have hidx : (⟨(s : ℕ) + (x : ℕ), by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
          Fin.ext (by simp [t] at hx ⊢; omega)
        rw [hidx, hcol']
        exact hs_pos
      · let x₁ : Fin t := ⟨(x : ℕ) + 1, by omega⟩
        have hxs : x.succ = x₁.castSucc := rfl
        let idx : Fin n := ⟨(s : ℕ) + (x : ℕ), by omega⟩
        rw [hxs, hc_cast, hc_cast]
        have hsucc : (⟨(s : ℕ) + (x₁ : ℕ), by omega⟩ : Fin n).castSucc = idx.succ :=
          Fin.ext (by simp [x₁, idx, Nat.add_assoc])
        rw [hsucc]
        exact (isMajorizationWalk_iff A w').mp hwalk' idx
    · intro i k hik
      rw [hc_cast, hc_cast]
      exact hdist' _ _ fun heq ↦ hik (Fin.ext (by
        have := congrArg Fin.val heq
        simp only at this
        omega))
    · let z : Fin t := ⟨0, ht1⟩
      have h0 : (0 : Fin (t + 1)) = z.castSucc := rfl
      rw [h0, hc_cast, hc_last]
      exact congrArg (fun u : Fin n ↦ w' u.castSucc) (Fin.ext (Nat.add_zero _))

/-- Every primitive hypermatrix `A` of order `2 ≤ m` on a nontrivial finite index type `V` admits a
vertex `j : V` and an exponent `1 ≤ l ≤ Fintype.card V - 1` with
`0 < majorizationMatrix (shaoPow A l) j j`. -/
theorem exists_diag_shaoPow_pos {m : ℕ} {V : Type*} [Fintype V] [Nontrivial V]
    (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsPrimitive) :
    ∃ j : V, ∃ l : ℕ, 1 ≤ l ∧ l ≤ Fintype.card V - 1 ∧
      0 < majorizationMatrix (shaoPow A l) j j := by
  obtain ⟨t, ht1, htn, w, -, hdiag⟩ := exists_cycle_le_card_sub_one hm hA
  exact ⟨w (⟨0, ht1⟩ : Fin t).castSucc, t, ht1, htn, hdiag ⟨0, ht1⟩⟩

end WalksAndCycles

/-! ### Section 4: Column (`j`-th) primitivity and the column-maximum formula for `γ(𝒜)` -/

section ColumnPrimitivity
variable {m : ℕ} {V : Type*} [Fintype V]

/-- A real hypermatrix `A` is `j`-primitive (column-primitive at `j : V`) if `A` is entrywise
nonnegative and column `j` of `majorizationMatrix (shaoPow A T)` is strictly positive for some
positive exponent `0 < T`. -/
@[expose] def IsColPrimitive (A : Hypermatrix m V ℝ) (j : V) : Prop :=
  A.IsNonneg ∧ ∃ T : ℕ, 0 < T ∧ ∀ u : V, 0 < majorizationMatrix (shaoPow A T) u j

/-- Definitional expansion of `IsColPrimitive`. -/
theorem isColPrimitive_def (A : Hypermatrix m V ℝ) (j : V) :
    IsColPrimitive A j =
      (A.IsNonneg ∧ ∃ T : ℕ, 0 < T ∧ ∀ u : V, 0 < majorizationMatrix (shaoPow A T) u j) := rfl

/-- Characterization of `IsColPrimitive`. -/
@[grind =] theorem isColPrimitive_iff (A : Hypermatrix m V ℝ) (j : V) :
    IsColPrimitive A j ↔
      A.IsNonneg ∧ ∃ T : ℕ, 0 < T ∧ ∀ u : V, 0 < majorizationMatrix (shaoPow A T) u j := Iff.rfl

/-- The `j`-primitive degree `γ_j(𝒜)` of `A` at column `j : V`, defined as the least positive
exponent `0 < T` for which column `j` of `majorizationMatrix (shaoPow A T)` is strictly positive. -/
@[expose] noncomputable def colPrimitiveDegree (A : Hypermatrix m V ℝ) (j : V) : ℕ :=
  sInf { T : ℕ | 0 < T ∧ ∀ u : V, 0 < majorizationMatrix (shaoPow A T) u j }

/-- Definitional expansion of `colPrimitiveDegree`. -/
theorem colPrimitiveDegree_def (A : Hypermatrix m V ℝ) (j : V) :
    colPrimitiveDegree A j =
      sInf { T : ℕ | 0 < T ∧ ∀ u : V, 0 < majorizationMatrix (shaoPow A T) u j } := rfl

/-- Every `j`-primitive hypermatrix is entrywise nonnegative. -/
theorem IsColPrimitive.isNonneg {A : Hypermatrix m V ℝ} {j : V} (hj : IsColPrimitive A j) :
    A.IsNonneg :=
  ((isColPrimitive_iff A j).mp hj).1

/-- Every primitive hypermatrix of order `2 ≤ m` is `j`-primitive for every column `j : V`. -/
theorem isColPrimitive_of_isPrimitive (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsPrimitive)
    (j : V) : IsColPrimitive A j :=
  (isColPrimitive_iff A j).mpr ⟨isNonneg_of_isPrimitive hA, A.primitiveDegree,
    hA.primitiveDegree_pos, fun u ↦ hA.majorizationMatrix_shaoPow_primitiveDegree_pos hm u j⟩

/-- If `A` is `j`-primitive, its `j`-primitive degree `colPrimitiveDegree A j` is strictly
positive. -/
theorem IsColPrimitive.colPrimitiveDegree_pos {A : Hypermatrix m V ℝ} {j : V}
    (hj : IsColPrimitive A j) : 0 < colPrimitiveDegree A j := by
  rw [colPrimitiveDegree_def]
  exact (Nat.sInf_mem (s := { T : ℕ | 0 < T ∧
    ∀ u : V, 0 < majorizationMatrix (shaoPow A T) u j }) ((isColPrimitive_iff A j).mp hj).2).1

/-- If `A` is `j`-primitive, column `j` of `majorizationMatrix (shaoPow A (colPrimitiveDegree A j))`
is strictly positive. -/
theorem IsColPrimitive.majorizationMatrix_shaoPow_colPrimitiveDegree_pos {A : Hypermatrix m V ℝ}
    {j : V} (hj : IsColPrimitive A j) (u : V) :
    0 < majorizationMatrix (shaoPow A (colPrimitiveDegree A j)) u j := by
  rw [colPrimitiveDegree_def]
  exact (Nat.sInf_mem (s := { T : ℕ | 0 < T ∧
    ∀ u : V, 0 < majorizationMatrix (shaoPow A T) u j }) ((isColPrimitive_iff A j).mp hj).2).2 u

/-- If `A` is `j`-primitive of order `2 ≤ m`, column `j` of `majorizationMatrix (shaoPow A t)` is
strictly positive for every `t ≥ colPrimitiveDegree A j`. -/
theorem IsColPrimitive.majorizationMatrix_shaoPow_pos_of_ge (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    {j : V} (hj : IsColPrimitive A j) {t : ℕ} (ht : colPrimitiveDegree A j ≤ t) (u : V) :
    0 < majorizationMatrix (shaoPow A t) u j :=
  majorizationMatrix_shaoPow_pos_of_le hm hj.isNonneg hj.colPrimitiveDegree_pos
    hj.majorizationMatrix_shaoPow_colPrimitiveDegree_pos ht u

/-- Upper bound on `colPrimitiveDegree A j` from strict positivity of column `j` in
`majorizationMatrix (shaoPow A T)` (`0 < T`). -/
theorem colPrimitiveDegree_le {A : Hypermatrix m V ℝ} {j : V} {T : ℕ} (hT : 0 < T)
    (hcol : ∀ u : V, 0 < majorizationMatrix (shaoPow A T) u j) :
    colPrimitiveDegree A j ≤ T := by
  rw [colPrimitiveDegree_def]
  exact Nat.sInf_le ⟨hT, hcol⟩

/-- For any primitive hypermatrix `A` of order `2 ≤ m` and any `j : V`, `colPrimitiveDegree A j` is
at most `A.primitiveDegree`. -/
theorem colPrimitiveDegree_le_primitiveDegree (hm : 2 ≤ m) {A : Hypermatrix m V ℝ}
    (hA : A.IsPrimitive) (j : V) : colPrimitiveDegree A j ≤ A.primitiveDegree :=
  colPrimitiveDegree_le hA.primitiveDegree_pos
    fun u ↦ hA.majorizationMatrix_shaoPow_primitiveDegree_pos hm u j

/-- Submultiplicative bound on `colPrimitiveDegree` under Shao tensor powers: for `2 ≤ m`, `0 < a`,
and `IsColPrimitive (shaoPow A a) j`, we have
`colPrimitiveDegree A j ≤ a * colPrimitiveDegree (shaoPow A a) j`. -/
theorem colPrimitiveDegree_le_mul_shaoPow (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} {a : ℕ}
    (ha : 0 < a) {j : V} (hj : IsColPrimitive (shaoPow A a) j) :
    colPrimitiveDegree A j ≤ a * colPrimitiveDegree (shaoPow A a) j := by
  refine colPrimitiveDegree_le (Nat.mul_pos ha hj.colPrimitiveDegree_pos) fun u ↦ ?_
  have hu := hj.majorizationMatrix_shaoPow_colPrimitiveDegree_pos u
  rwa [shaoPow_mul (Nat.one_le_of_lt hm), majorizationMatrix_castOrder] at hu

/-- For any primitive hypermatrix `A` of order `2 ≤ m` on a nonempty finite index type `V`, the
primitive degree `A.primitiveDegree` equals the maximum of `colPrimitiveDegree A j` over all
columns `j : V`. -/
theorem primitiveDegree_eq_sup_colPrimitiveDegree [Nonempty V] (hm : 2 ≤ m)
    {A : Hypermatrix m V ℝ} (hA : A.IsPrimitive) :
    A.primitiveDegree = Finset.univ.sup' Finset.univ_nonempty (colPrimitiveDegree A) := by
  refine le_antisymm ?_
    (Finset.sup'_le Finset.univ_nonempty (colPrimitiveDegree A) fun j _ ↦
      colPrimitiveDegree_le_primitiveDegree hm hA j)
  obtain ⟨j₀⟩ := (inferInstance : Nonempty V)
  have hS_pos : 0 < Finset.univ.sup' Finset.univ_nonempty (colPrimitiveDegree A) :=
    lt_of_lt_of_le (isColPrimitive_of_isPrimitive hm hA j₀).colPrimitiveDegree_pos
      (Finset.le_sup' (colPrimitiveDegree A) (Finset.mem_univ j₀))
  refine primitiveDegree_le_of_majorizationMatrix_shaoPow_pos hm (isNonneg_of_isPrimitive hA)
    hS_pos fun i j ↦ ?_
  exact (isColPrimitive_of_isPrimitive hm hA j).majorizationMatrix_shaoPow_pos_of_ge hm
    (Finset.le_sup' (colPrimitiveDegree A) (Finset.mem_univ j)) i

end ColumnPrimitivity

end Papers.arxiv_1310_8461
