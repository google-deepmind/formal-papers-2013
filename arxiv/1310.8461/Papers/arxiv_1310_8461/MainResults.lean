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

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_1310_8461.Preliminaries
public import Papers.arxiv_1310_8461.ZeroPattern

/-!
# Sharp Wielandt Bound on the Primitive Degree of Nonnegative Primitive Tensors

This module proves the main results of `arXiv:1310.8461v1`: every nonnegative primitive order-`m`
hypermatrix (`2 ≤ m`) on a nonempty finite index set of cardinality `n` has primitive degree at
most `(n - 1) ^ 2 + 1`, this upper bound is sharp for every `2 ≤ m` and `1 ≤ n` (attained by
`allOnesTensor` for `n = 1` and `wielandtTensor m n` for `2 ≤ n`), and Shao's polynomial upper
bound conjecture on the primitive degree of nonnegative primitive tensors holds for every fixed
order `2 ≤ m`. As an immediate order-`2` corollary, the classical Wielandt upper bound
`M.primitiveIndex ≤ (Fintype.card V - 1) ^ 2 + 1` and exact evaluation
`(Matrix.wielandtMatrix n).primitiveIndex = (n - 1) ^ 2 + 1` (`2 ≤ n`) follow for primitive
matrices.

## Main declarations

* `Papers.arxiv_1310_8461.colPrimitiveDegree_le_card_sub_one`,
  `Papers.arxiv_1310_8461.colPrimitiveDegree_le_sub_one_fin`: column primitive degree bound
  `colPrimitiveDegree A j ≤ |V| - 1` whenever `A` is primitive (`2 ≤ m`) on a nontrivial finite
  index set and `0 < majorizationMatrix A j j`.
* `Papers.arxiv_1310_8461.shortCycleSet`,
  `Papers.arxiv_1310_8461.IsMajorizationCycle.mem_shortCycleSet`,
  `Papers.arxiv_1310_8461.IsMajorizationCycle.length_le_card_shortCycleSet`,
  `Papers.arxiv_1310_8461.card_shortCycleSet_pos`,
  `Papers.arxiv_1310_8461.exists_mem_shortCycleSet_shaoPow_pos`: the set `H` of vertices lying on
  directed cycles of `majorizationMatrix A` of length at most `|V| - 1`, cycle-length comparison
  `t ≤ (shortCycleSet A).card`, nonemptiness for primitive hypermatrices, and existence of a bounded
  walk into `shortCycleSet A` from any vertex outside `shortCycleSet A`.
* `Papers.arxiv_1310_8461.primitiveDegree_le_wielandtBound`,
  `Papers.arxiv_1310_8461.primitiveDegree_le_wielandtBound_fin`,
  `Papers.arxiv_1310_8461.matrix_primitiveIndex_le_wielandtBound`: Wielandt upper bound
  `(n - 1) ^ 2 + 1` on both tensor primitive degree and matrix primitive index.
* `Papers.arxiv_1310_8461.matrix_primitiveIndex_wielandtMatrix`,
  `Papers.arxiv_1310_8461.primitiveDegree_wielandtTensor`,
  `Papers.arxiv_1310_8461.exists_isPrimitive_primitiveDegree_eq_wielandtBound`,
  `Papers.arxiv_1310_8461.primitiveDegree_wielandtBound_and_sharp`,
  `Papers.arxiv_1310_8461.exists_polynomial_primitiveDegree_bound`: exact primitive index/degree
  of Wielandt matrices and hypermatrices, sharpness for all `2 ≤ m` and `1 ≤ n`, combined main
  theorem, and confirmation of Shao's polynomial primitive-degree conjecture.
* `Papers.arxiv_1310_8461.allOnesTensor_fin_one_boundary_failures`: necessity of the `2 ≤ n`
  (`[Nontrivial V]`) boundary guard on Proposition 2.7, Lemma 2.12 (and Remark 2.13), Theorem 3.1,
  and Lemma 3.2 at `n = 1`.

## Source correspondence

* `main.tex` (`arXiv:1310.8461v1`), Sections 1 and 3:
  * Conjecture 1.1 (`main.tex:88`) ->
    `Papers.arxiv_1310_8461.exists_polynomial_primitiveDegree_bound`;
  * Theorem 1.2 (`main.tex:92`, proof `main.tex:345–393`) ->
    `Papers.arxiv_1310_8461.primitiveDegree_le_wielandtBound`,
    `Papers.arxiv_1310_8461.primitiveDegree_le_wielandtBound_fin`,
    `Papers.arxiv_1310_8461.matrix_primitiveIndex_wielandtMatrix`,
    `Papers.arxiv_1310_8461.primitiveDegree_wielandtTensor`,
    `Papers.arxiv_1310_8461.exists_isPrimitive_primitiveDegree_eq_wielandtBound`,
    `Papers.arxiv_1310_8461.primitiveDegree_wielandtBound_and_sharp`;
  * Theorem 3.1 (`main.tex:267–290`) ->
    `Papers.arxiv_1310_8461.colPrimitiveDegree_le_card_sub_one`,
    `Papers.arxiv_1310_8461.colPrimitiveDegree_le_sub_one_fin`;
  * Lemma 3.2 (`main.tex:295–305`) ->
    `Papers.arxiv_1310_8461.shortCycleSet`,
    `Papers.arxiv_1310_8461.IsMajorizationCycle.mem_shortCycleSet`,
    `Papers.arxiv_1310_8461.IsMajorizationCycle.length_le_card_shortCycleSet`,
    `Papers.arxiv_1310_8461.card_shortCycleSet_pos`,
    `Papers.arxiv_1310_8461.exists_mem_shortCycleSet_shaoPow_pos`;
  * Remark 3.5 (`main.tex:395–398`) ->
    `Papers.arxiv_1310_8461.matrix_primitiveIndex_le_wielandtBound`.
-/

public section

namespace Papers.arxiv_1310_8461

open Hypermatrix

/-! ### Section 1: Column primitive degree bound for positive diagonal entries -/

section ColumnBound

/-- If `A` is a primitive hypermatrix of order `2 ≤ m` on a nontrivial finite index type `V` and
`0 < majorizationMatrix A j j`, then `colPrimitiveDegree A j ≤ Fintype.card V - 1`. -/
theorem colPrimitiveDegree_le_card_sub_one {m : ℕ} {V : Type*} [Fintype V]
    [Nontrivial V] (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsPrimitive) {j : V}
    (hjj : 0 < majorizationMatrix A j j) :
    colPrimitiveDegree A j ≤ Fintype.card V - 1 := by
  classical
  have hm1 : 1 ≤ m := Nat.one_le_of_lt hm
  have hAnn : A.IsNonneg := ((isPrimitive_iff A).mp hA).1
  let S : ℕ → Finset V := fun k ↦
    Finset.univ.filter fun u ↦ 0 < majorizationMatrix (shaoPow A k) u j
  have hmemS (k : ℕ) (u : V) : u ∈ S k ↔ 0 < majorizationMatrix (shaoPow A k) u j := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  have hjj1 : 0 < majorizationMatrix (shaoPow A 1) j j := by
    rw [majorizationMatrix_shaoPow_one hm1]
    exact hjj
  have hjS1 : j ∈ S 1 := (hmemS 1 j).mpr hjj1
  obtain ⟨v, hvj, hvpos⟩ := exists_ne_majorizationMatrix_pos hm hA j
  have hvS1 : v ∈ S 1 := by
    rw [hmemS, majorizationMatrix_shaoPow_one hm1]
    exact hvpos
  have hcard1 : 2 ≤ (S 1).card := Finset.one_lt_card.mpr ⟨v, hvS1, j, hjS1, hvj⟩
  have hmono_step (k : ℕ) : S k ⊆ S (k + 1) := by
    intro u hu
    rw [hmemS] at hu ⊢
    exact majorizationMatrix_shaoPow_add_pos hm1 hAnn hu hjj1
  have hmono : Monotone S := monotone_nat_of_le_succ hmono_step
  have hcongr : ∀ {k₁ k₂ : ℕ}, S k₁ = S k₂ → S (k₁ + 1) = S (k₂ + 1) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm1
    have hstep (k : ℕ) (u : V) :
        u ∈ S (k + 1) ↔ ∃ idx : Fin d → V, 0 < A (Fin.cons u idx) ∧ ∀ r : Fin d, idx r ∈ S k := by
      rw [hmemS, majorizationMatrix_shaoPow_succ_sum A k u j,
        Finset.sum_pos_iff_of_nonneg fun idx _ ↦ mul_nonneg ((isNonneg_iff A).mp hAnn _)
          (Finset.prod_nonneg fun r _ ↦
            majorizationMatrix_nonneg_of_isNonneg (hAnn.shaoPow k) (idx r) j)]
      refine ⟨fun ⟨idx, _, hpos⟩ ↦ ⟨idx, ?_, fun r ↦ (hmemS k (idx r)).mpr ?_⟩,
        fun ⟨idx, hApos, hprod⟩ ↦ ⟨idx, Finset.mem_univ idx,
          mul_pos hApos (Finset.prod_pos fun r _ ↦ (hmemS k (idx r)).mp (hprod r))⟩⟩
      · exact lt_of_le_of_ne ((isNonneg_iff A).mp hAnn _) fun h0 ↦ by
          rw [← h0, zero_mul] at hpos
          exact lt_irrefl 0 hpos
      · exact lt_of_le_of_ne
          (majorizationMatrix_nonneg_of_isNonneg (hAnn.shaoPow k) (idx r) j) fun h0 ↦ by
            rw [Finset.prod_eq_zero (Finset.mem_univ r) h0.symm, mul_zero] at hpos
            exact lt_irrefl 0 hpos
    intro k₁ k₂ hk
    ext u
    rw [hstep, hstep, hk]
  have hstab_ge {l : ℕ} (hl : S l = S (l + 1)) : ∀ {k : ℕ}, l ≤ k → S k = S l := by
    intro k hlk
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hlk
    clear hlk
    induction c with
    | zero => rfl
    | succ c ih =>
      rw [← Nat.add_assoc, hcongr ih, ← hl]
  let n : ℕ := Fintype.card V
  have hn : 2 ≤ n := Fintype.one_lt_card
  have hex_stab : ∃ l : ℕ, 1 ≤ l ∧ l ≤ n - 1 ∧ S l = S (l + 1) := by
    by_contra hall
    push Not at hall
    have hcard_growth : ∀ c : ℕ, c ≤ n - 2 → c + 2 ≤ (S (c + 1)).card := by
      intro c
      induction c with
      | zero => exact fun _ ↦ hcard1
      | succ c ih =>
        intro hc
        have hprev : c + 2 ≤ (S (c + 1)).card := ih (by omega)
        have hlt : (S (c + 1)).card < (S (c + 1 + 1)).card :=
          Finset.card_lt_card
            (ssubset_of_subset_of_ne (hmono_step (c + 1)) (hall (c + 1) (by omega) (by omega)))
        omega
    have hcard_top : n ≤ (S (n - 1)).card := by
      have h := hcard_growth (n - 2) le_rfl
      have h1 : n - 2 + 1 = n - 1 := by omega
      have h2 : n - 2 + 2 = n := by omega
      rwa [h1, h2] at h
    have heq_card : (S (n - 1)).card = Fintype.card V :=
      le_antisymm (Finset.card_le_univ _) hcard_top
    have huniv : S (n - 1) = Finset.univ := Finset.eq_univ_of_card _ heq_card
    have huniv_succ : S (n - 1 + 1) = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun u ↦ hmono_step (n - 1) (huniv ▸ Finset.mem_univ u)
    exact hall (n - 1) (by omega) le_rfl (huniv.trans huniv_succ.symm)
  obtain ⟨l, hl1, hln, hstab⟩ := hex_stab
  let k : ℕ := max l A.primitiveDegree
  have hSk_eq : S k = S l := hstab_ge hstab (le_max_left l A.primitiveDegree)
  have hprim_sub : S A.primitiveDegree ⊆ S k := hmono (le_max_right l A.primitiveDegree)
  have hle_l : colPrimitiveDegree A j ≤ l := by
    refine colPrimitiveDegree_le (by omega) fun u ↦ ?_
    rw [← hmemS l u, ← hSk_eq]
    exact hprim_sub ((hmemS A.primitiveDegree u).mpr
      (hA.majorizationMatrix_shaoPow_primitiveDegree_pos hm u j))
  exact hle_l.trans hln

/-- `Fin n` specialization: if `2 ≤ m`, `2 ≤ n`, `A : Hypermatrix m (Fin n) ℝ` is primitive, and
`0 < majorizationMatrix A j j`, then `colPrimitiveDegree A j ≤ n - 1`. -/
theorem colPrimitiveDegree_le_sub_one_fin {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {A : Hypermatrix m (Fin n) ℝ} (hA : A.IsPrimitive) {j : Fin n}
    (hjj : 0 < majorizationMatrix A j j) :
    colPrimitiveDegree A j ≤ n - 1 := by
  have : Nontrivial (Fin n) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  simpa [Fintype.card_fin] using colPrimitiveDegree_le_card_sub_one hm hA hjj

end ColumnBound

/-! ### Section 2: Short-cycle vertex set and bounded walk into short cycles -/

section ShortCycleSet

/-- The set `H` of vertices `i : V` lying on at least one directed cycle of `majorizationMatrix A`
of length at most `Fintype.card V - 1`. -/
@[expose] noncomputable def shortCycleSet {m : ℕ} {V : Type*} [Fintype V] (A : Hypermatrix m V ℝ) :
    Finset V := by
  classical
  exact Finset.univ.filter fun i ↦
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ Fintype.card V - 1 ∧
      ∃ w : Fin (t + 1) → V, IsMajorizationCycle A w ∧ w 0 = i

/-- Definitional expansion of `shortCycleSet`. -/
theorem shortCycleSet_def {m : ℕ} {V : Type*} [Fintype V] (A : Hypermatrix m V ℝ) :
    shortCycleSet A = (by
      classical
      exact Finset.univ.filter fun i ↦
        ∃ t : ℕ, 1 ≤ t ∧ t ≤ Fintype.card V - 1 ∧
          ∃ w : Fin (t + 1) → V, IsMajorizationCycle A w ∧ w 0 = i) :=
  rfl

/-- Membership characterization for `shortCycleSet`. -/
@[grind =]
theorem mem_shortCycleSet {m : ℕ} {V : Type*} [Fintype V] {A : Hypermatrix m V ℝ} {i : V} :
    i ∈ shortCycleSet A ↔
      ∃ t : ℕ, 1 ≤ t ∧ t ≤ Fintype.card V - 1 ∧
        ∃ w : Fin (t + 1) → V, IsMajorizationCycle A w ∧ w 0 = i := by
  classical
  rw [shortCycleSet_def, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ i)

/-- Every cycle vertex `w k.castSucc` (`k : Fin t`) of a cycle `w : Fin (t + 1) → V` of
`majorizationMatrix A` of length `t ≤ Fintype.card V - 1` belongs to `shortCycleSet A`. -/
theorem IsMajorizationCycle.mem_shortCycleSet {m : ℕ} {V : Type*} [Fintype V]
    {A : Hypermatrix m V ℝ} {t : ℕ} {w : Fin (t + 1) → V} (hw : IsMajorizationCycle A w)
    (ht : t ≤ Fintype.card V - 1) (k : Fin t) :
    w k.castSucc ∈ shortCycleSet A := by
  rcases (isMajorizationCycle_iff A w).mp hw with ⟨ht1, -, -, -⟩
  obtain ⟨w', hw'0, hcw', -⟩ := hw.rotate k
  exact Papers.arxiv_1310_8461.mem_shortCycleSet.mpr ⟨t, ht1, ht, w', hcw', hw'0⟩

/-- Any cycle `w : Fin (t + 1) → V` of `majorizationMatrix A` of length `t ≤ Fintype.card V - 1`
has length at most `(shortCycleSet A).card`. -/
theorem IsMajorizationCycle.length_le_card_shortCycleSet {m : ℕ} {V : Type*} [Fintype V]
    {A : Hypermatrix m V ℝ} {t : ℕ} {w : Fin (t + 1) → V} (hw : IsMajorizationCycle A w)
    (ht : t ≤ Fintype.card V - 1) :
    t ≤ (shortCycleSet A).card := by
  classical
  rcases (isMajorizationCycle_iff A w).mp hw with ⟨-, -, hdist, -⟩
  have hinj : Function.Injective (fun k : Fin t ↦ w k.castSucc) :=
    fun i k heq ↦ by_contra fun hik ↦ hdist i k hik heq
  calc t = (Finset.univ : Finset (Fin t)).card := by simp
    _ = (Finset.univ.image (fun k : Fin t ↦ w k.castSucc)).card :=
      (Finset.card_image_of_injective Finset.univ hinj).symm
    _ ≤ (shortCycleSet A).card := Finset.card_le_card fun v hv ↦ by
      rcases Finset.mem_image.mp hv with ⟨k, -, rfl⟩
      exact hw.mem_shortCycleSet ht k

/-- For any primitive hypermatrix `A` of order `2 ≤ m` on a nontrivial finite index type `V`,
`shortCycleSet A` has cardinality at least `1`. -/
theorem card_shortCycleSet_pos {m : ℕ} {V : Type*} [Fintype V] [Nontrivial V]
    (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsPrimitive) :
    1 ≤ (shortCycleSet A).card := by
  obtain ⟨t, ht1, htn, w, hw, -⟩ := exists_cycle_le_card_sub_one hm hA
  exact ht1.trans (hw.length_le_card_shortCycleSet htn)

/-- For any primitive hypermatrix `A` of order `2 ≤ m` on a nontrivial finite index type `V` and
any vertex `j ∉ shortCycleSet A`, we have `1 ≤ (shortCycleSet A).card ≤ Fintype.card V - 1`, and
there exist `i ∈ shortCycleSet A` and `1 ≤ l ≤ Fintype.card V - (shortCycleSet A).card` such that
`0 < majorizationMatrix (shaoPow A l) i j`. -/
theorem exists_mem_shortCycleSet_shaoPow_pos {m : ℕ} {V : Type*} [Fintype V]
    [Nontrivial V] (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsPrimitive) {j : V}
    (hj : j ∉ shortCycleSet A) :
    1 ≤ (shortCycleSet A).card ∧ (shortCycleSet A).card ≤ Fintype.card V - 1 ∧
      ∃ i ∈ shortCycleSet A, ∃ l : ℕ,
        1 ≤ l ∧ l ≤ Fintype.card V - (shortCycleSet A).card ∧
          0 < majorizationMatrix (shaoPow A l) i j := by
  classical
  let s : ℕ := (shortCycleSet A).card
  have hs1 : 1 ≤ s := card_shortCycleSet_pos hm hA
  have hsn : s ≤ Fintype.card V - 1 := by
    have hsub : shortCycleSet A ⊆ Finset.univ.erase j := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun hxj ↦ hj (hxj ▸ hx), Finset.mem_univ x⟩
    calc s ≤ (Finset.univ.erase j).card := Finset.card_le_card hsub
      _ = Fintype.card V - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ]
  refine ⟨hs1, hsn, ?_⟩
  let L : ℕ := Fintype.card V - s
  obtain ⟨w, hw0, hwalk, -⟩ := exists_walk_from hm hA j L
  by_cases hex : ∃ k : Fin (L + 1), w k ∈ shortCycleSet A
  · obtain ⟨k, hk⟩ := hex
    have hk_ne : (k : ℕ) ≠ 0 := fun hk0 ↦ hj (by
      have hkeq : k = 0 := Fin.ext hk0
      rwa [← hw0, ← hkeq])
    have hk1 : 1 ≤ (k : ℕ) := by omega
    have hkL : (k : ℕ) ≤ L := Nat.le_of_lt_succ k.isLt
    let w' : Fin ((k : ℕ) + 1) → V := fun x ↦ w ⟨(x : ℕ), by omega⟩
    have hw' : IsMajorizationWalk A w' := (isMajorizationWalk_iff A w').mpr fun x ↦ by
      let x' : Fin L := ⟨(x : ℕ), by omega⟩
      exact (isMajorizationWalk_iff A w).mp hwalk x'
    have hpos := hw'.majorizationMatrix_shaoPow_pos hm ((isPrimitive_iff A).mp hA).1 hk1
    have hw'0 : w' 0 = j := hw0
    have hw'last : w' (Fin.last (k : ℕ)) = w k := rfl
    rw [hw'0, hw'last] at hpos
    exact ⟨w k, hk, (k : ℕ), hk1, hkL, hpos⟩
  · push Not at hex
    have hninj : ¬ Function.Injective w := by
      intro hinj
      have hsub : Finset.univ.image w ⊆ (shortCycleSet A)ᶜ := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨k, -, rfl⟩
        exact Finset.mem_compl.mpr (hex k)
      have hcard_im : (Finset.univ.image w).card = L + 1 := by
        rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin]
      have hcard_compl : (shortCycleSet A)ᶜ.card = L := by
        rw [Finset.card_compl]
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨t, ht1, htL, c, hc, hrange⟩ := hwalk.exists_cycle_of_not_injective hninj
    obtain ⟨k, hk_eq⟩ := hrange ⟨0, rfl⟩
    have hc0_mem : c 0 ∈ shortCycleSet A :=
      mem_shortCycleSet.mpr ⟨t, ht1, by omega, c, hc, rfl⟩
    exact False.elim (hex k (hk_eq ▸ hc0_mem))

end ShortCycleSet

/-! ### Section 3: Wielandt upper bound, sharpness, and Shao's polynomial conjecture -/

section MainTheorems

/-- **Wielandt upper bound for nonnegative primitive hypermatrices**: for every primitive
hypermatrix `A` of order `2 ≤ m` on a nonempty finite index type `V`,
`A.primitiveDegree ≤ (Fintype.card V - 1) ^ 2 + 1`. -/
theorem primitiveDegree_le_wielandtBound {m : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    (hm : 2 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsPrimitive) :
    A.primitiveDegree ≤ (Fintype.card V - 1) ^ 2 + 1 := by
  have hAnn : A.IsNonneg := ((isPrimitive_iff A).mp hA).1
  by_cases hn : 2 ≤ Fintype.card V
  · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    let n : ℕ := Fintype.card V
    let H : Finset V := shortCycleSet A
    let s : ℕ := H.card
    have hH_bound : ∀ j ∈ H,
        ∃ t : ℕ, 1 ≤ t ∧ t ≤ n - 1 ∧ t ≤ s ∧ colPrimitiveDegree A j ≤ t * (n - 1) := by
      intro j hj
      rcases mem_shortCycleSet.mp hj with ⟨t, ht1, htn, w, hw, rfl⟩
      have hts : t ≤ s := hw.length_le_card_shortCycleSet htn
      have hdiag : 0 < majorizationMatrix (shaoPow A t) (w 0) (w 0) :=
        hw.majorizationMatrix_shaoPow_zero_pos hm hAnn
      have hAt_prim : (shaoPow A t).IsPrimitive :=
        (isPrimitive_iff_isPrimitive_shaoPow hm hAnn (by omega)).mp hA
      have hord : 2 ≤ (m - 1) ^ t + 1 := by
        have := Nat.one_le_pow t (m - 1) (by omega)
        omega
      have hAt_deg : colPrimitiveDegree (shaoPow A t) (w 0) ≤ n - 1 :=
        colPrimitiveDegree_le_card_sub_one hord hAt_prim hdiag
      have hmul : colPrimitiveDegree A (w 0) ≤ t * (n - 1) :=
        (colPrimitiveDegree_le_mul_shaoPow hm (by omega)
          (isColPrimitive_of_isPrimitive hord hAt_prim (w 0))).trans (Nat.mul_le_mul_left t hAt_deg)
      exact ⟨t, ht1, htn, hts, hmul⟩
    rw [primitiveDegree_eq_sup_colPrimitiveDegree hm hA]
    refine Finset.sup'_le Finset.univ_nonempty (colPrimitiveDegree A) fun j _ ↦ ?_
    by_cases hj : j ∈ H
    · obtain ⟨t, -, htn, -, hdeg⟩ := hH_bound j hj
      calc colPrimitiveDegree A j ≤ t * (n - 1) := hdeg
        _ ≤ (n - 1) * (n - 1) := Nat.mul_le_mul_right (n - 1) htn
        _ = (n - 1) ^ 2 := (sq (n - 1)).symm
        _ ≤ (n - 1) ^ 2 + 1 := Nat.le_succ _
    · obtain ⟨hs1, hsn, i, hiH, l, hl1, hls, hpos_l⟩ :=
        exists_mem_shortCycleSet_shaoPow_pos hm hA hj
      have hH_ne : H.Nonempty := Finset.card_pos.mp hs1
      let T : ℕ := H.sup' hH_ne (colPrimitiveDegree A)
      have hT_le : T ≤ s * (n - 1) := by
        refine Finset.sup'_le hH_ne (colPrimitiveDegree A) fun k hk ↦ ?_
        obtain ⟨t, -, -, hts, hdeg⟩ := hH_bound k hk
        exact hdeg.trans (Nat.mul_le_mul_right (n - 1) hts)
      have hi_le_T : colPrimitiveDegree A i ≤ T := Finset.le_sup' (colPrimitiveDegree A) hiH
      have hcol_T (u : V) : 0 < majorizationMatrix (shaoPow A T) u i :=
        (isColPrimitive_of_isPrimitive hm hA i).majorizationMatrix_shaoPow_pos_of_ge hm hi_le_T u
      have hcol_Tl (u : V) : 0 < majorizationMatrix (shaoPow A (T + l)) u j :=
        majorizationMatrix_shaoPow_add_pos (Nat.one_le_of_lt hm) hAnn (hcol_T u) hpos_l
      have hdeg_Tl : colPrimitiveDegree A j ≤ T + l :=
        colPrimitiveDegree_le (by omega) hcol_Tl
      obtain ⟨c, hcs⟩ : ∃ c : ℕ, s = c + 1 := Nat.exists_eq_add_of_le' hs1
      obtain ⟨r, hnr⟩ : ∃ r : ℕ, n - 1 = s + r := ⟨n - 1 - s, (Nat.add_sub_of_le hsn).symm⟩
      have hns : n - s = r + 1 := by omega
      have hquad : s * (n - 1) + (n - s) ≤ (n - 1) ^ 2 + 1 := by
        rw [hns, hnr, hcs]
        have hid : (c + 1 + r) ^ 2 + 1 =
            (c + 1) * (c + 1 + r) + (r + 1) + r * (c + r) := by ring
        rw [hid]
        exact Nat.le_add_right _ _
      exact hdeg_Tl.trans ((Nat.add_le_add hT_le hls).trans hquad)
  · have hsub : ∀ a b : V, a = b := fun a b ↦ by_contra fun hab ↦ hn (by
      have : Nontrivial V := ⟨a, b, hab⟩
      exact Fintype.one_lt_card)
    obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    obtain ⟨idx, -, hpos⟩ := exists_slice_pos hm hA v₀
    have hMpos (i j : V) : 0 < majorizationMatrix A i j := by
      rw [majorizationMatrix_apply, show majorizationIdx m i j = idx from funext fun _ ↦ hsub _ _]
      exact hpos
    have hAep : A.IsEssentiallyPositive :=
      (isEssentiallyPositive_iff_majorizationMatrix_pos hm A).mpr ⟨hAnn, hMpos⟩
    rw [hAep.primitiveDegree_eq_one hm]
    omega

/-- `Fin n` specialization: for every primitive hypermatrix `A : Hypermatrix m (Fin n) ℝ` with
`2 ≤ m` and `1 ≤ n`, `A.primitiveDegree ≤ (n - 1) ^ 2 + 1`. -/
theorem primitiveDegree_le_wielandtBound_fin {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    {A : Hypermatrix m (Fin n) ℝ} (hA : A.IsPrimitive) :
    A.primitiveDegree ≤ (n - 1) ^ 2 + 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa [Fintype.card_fin] using primitiveDegree_le_wielandtBound hm hA

/-- Order-`2` matrix corollary: every primitive real square matrix `M` on a nonempty finite index
type `V` has primitive index at most `(Fintype.card V - 1) ^ 2 + 1`. -/
theorem matrix_primitiveIndex_le_wielandtBound {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {M : Matrix V V ℝ} (hM : M.IsPrimitive) :
    M.primitiveIndex ≤ (Fintype.card V - 1) ^ 2 + 1 := by
  rw [← primitiveDegree_ofMatrix hM]
  exact primitiveDegree_le_wielandtBound (le_refl 2) ((isPrimitive_ofMatrix_iff M).mpr hM)

/-- For `2 ≤ n`, Wielandt's `n × n` matrix has primitive index equal to `(n - 1) ^ 2 + 1`. -/
theorem matrix_primitiveIndex_wielandtMatrix {n : ℕ} (hn : 2 ≤ n) :
    (Matrix.wielandtMatrix n).primitiveIndex = (n - 1) ^ 2 + 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine le_antisymm ?_ (Matrix.wielandtBound_le_primitiveIndex_wielandtMatrix hn)
  simpa [Fintype.card_fin] using
    matrix_primitiveIndex_le_wielandtBound (Matrix.isPrimitive_wielandtMatrix hn)

/-- For `2 ≤ m` and `2 ≤ n`, the order-`m`, dimension-`n` Wielandt hypermatrix has primitive
degree equal to `(n - 1) ^ 2 + 1`. -/
theorem primitiveDegree_wielandtTensor {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (wielandtTensor m n).primitiveDegree = (n - 1) ^ 2 + 1 := by
  rw [primitiveDegree_wielandtTensor_eq_primitiveIndex hm hn,
    matrix_primitiveIndex_wielandtMatrix hn]

/-- Sharpness of the Wielandt upper bound for every order `2 ≤ m` and dimension `1 ≤ n`: there
exists a primitive hypermatrix `A : Hypermatrix m (Fin n) ℝ` with
`A.primitiveDegree = (n - 1) ^ 2 + 1`. -/
theorem exists_isPrimitive_primitiveDegree_eq_wielandtBound {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    ∃ A : Hypermatrix m (Fin n) ℝ, A.IsPrimitive ∧ A.primitiveDegree = (n - 1) ^ 2 + 1 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · exact ⟨allOnesTensor m (Fin 1), isPrimitive_allOnesTensor hm, by
      simp [primitiveDegree_allOnesTensor hm]⟩
  · exact ⟨wielandtTensor m n, isPrimitive_wielandtTensor hm hn2,
      primitiveDegree_wielandtTensor hm hn2⟩

/-- Main sharp primitive-degree bound: for every order `2 ≤ m` and dimension `1 ≤ n`, every
primitive hypermatrix `A : Hypermatrix m (Fin n) ℝ` satisfies
`A.primitiveDegree ≤ (n - 1) ^ 2 + 1`, and this bound is attained by a primitive hypermatrix of
order `m` and dimension `n`. -/
theorem primitiveDegree_wielandtBound_and_sharp {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    (∀ A : Hypermatrix m (Fin n) ℝ, A.IsPrimitive → A.primitiveDegree ≤ (n - 1) ^ 2 + 1) ∧
      ∃ A : Hypermatrix m (Fin n) ℝ, A.IsPrimitive ∧ A.primitiveDegree = (n - 1) ^ 2 + 1 :=
  ⟨fun _ hA ↦ primitiveDegree_le_wielandtBound_fin hm hn hA,
    exists_isPrimitive_primitiveDegree_eq_wielandtBound hm hn⟩

/-- Confirmation of Shao's polynomial primitive-degree conjecture: for every fixed order `2 ≤ m`,
there exists a real polynomial `f : Polynomial ℝ` such that `(A.primitiveDegree : ℝ) ≤ f.eval n`
for every dimension `1 ≤ n` and every primitive hypermatrix `A : Hypermatrix m (Fin n) ℝ`. -/
theorem exists_polynomial_primitiveDegree_bound {m : ℕ} (hm : 2 ≤ m) :
    ∃ f : Polynomial ℝ, ∀ (n : ℕ), 1 ≤ n →
      ∀ A : Hypermatrix m (Fin n) ℝ, A.IsPrimitive →
        (A.primitiveDegree : ℝ) ≤ f.eval (n : ℝ) := by
  refine ⟨(Polynomial.X - 1) ^ 2 + 1, fun n hn A hA ↦ ?_⟩
  have hbound : (A.primitiveDegree : ℝ) ≤ (((n - 1) ^ 2 + 1 : ℕ) : ℝ) := by
    exact_mod_cast primitiveDegree_le_wielandtBound_fin hm hn hA
  have hn_cast : (((n - 1 : ℕ) : ℝ)) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  simpa [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one, hn_cast] using hbound

/-- Boundary necessity at `n = 1`: for every order `2 ≤ m`, the order-`m`, dimension-`1` all-ones
hypermatrix `allOnesTensor m (Fin 1)` is primitive with primitive degree `1` and strictly positive
`(0, 0)` majorization entry, yet the unguarded `n = 1` statements of Proposition 2.7, Lemma 2.12
(and Remark 2.13), Theorem 3.1, and Lemma 3.2 all fail. -/
theorem allOnesTensor_fin_one_boundary_failures {m : ℕ} (hm : 2 ≤ m) :
    (allOnesTensor m (Fin 1) : Hypermatrix m (Fin 1) ℝ).IsPrimitive ∧
      (allOnesTensor m (Fin 1) : Hypermatrix m (Fin 1) ℝ).primitiveDegree = 1 ∧
      ¬ (∃ i : Fin 1, i ≠ 0 ∧
          0 < majorizationMatrix (allOnesTensor m (Fin 1) : Hypermatrix m (Fin 1) ℝ) i 0) ∧
      ¬ (∃ j u v : Fin 1, u < v ∧
          0 < majorizationMatrix (allOnesTensor m (Fin 1) : Hypermatrix m (Fin 1) ℝ) u j ∧
          0 < majorizationMatrix (allOnesTensor m (Fin 1) : Hypermatrix m (Fin 1) ℝ) v j) ∧
      ¬ (∃ j : Fin 1, ∃ l : ℕ, 1 ≤ l ∧ l ≤ 1 - 1 ∧
          0 < majorizationMatrix
            (shaoPow (allOnesTensor m (Fin 1) : Hypermatrix m (Fin 1) ℝ) l) j j) ∧
      (0 < majorizationMatrix (allOnesTensor m (Fin 1) : Hypermatrix m (Fin 1) ℝ) 0 0 ∧
        ¬ (colPrimitiveDegree (allOnesTensor m (Fin 1) : Hypermatrix m (Fin 1) ℝ) 0 ≤ 1 - 1)) ∧
      (shortCycleSet (allOnesTensor m (Fin 1) : Hypermatrix m (Fin 1) ℝ) = ∅ ∧
        (0 : Fin 1) ∉ shortCycleSet (allOnesTensor m (Fin 1) : Hypermatrix m (Fin 1) ℝ) ∧
        ¬ (1 ≤ (shortCycleSet (allOnesTensor m (Fin 1) : Hypermatrix m (Fin 1) ℝ)).card)) := by
  have hprim : (allOnesTensor m (Fin 1) : Hypermatrix m (Fin 1) ℝ).IsPrimitive :=
    isPrimitive_allOnesTensor hm
  have hH : shortCycleSet (allOnesTensor m (Fin 1) : Hypermatrix m (Fin 1) ℝ) = ∅ := by
    ext i
    simp only [mem_shortCycleSet, Finset.notMem_empty, iff_false, not_exists, not_and]
    intro t ht1 ht0
    simp only [Fintype.card_fin] at ht0
    omega
  refine ⟨hprim, primitiveDegree_allOnesTensor hm,
    fun ⟨i, hi, _⟩ ↦ hi (Subsingleton.elim i 0),
    fun ⟨_, u, v, huv, _, _⟩ ↦ (lt_irrefl u) (Subsingleton.elim v u ▸ huv),
    fun ⟨_, l, hl1, hl0, _⟩ ↦ by omega,
    ⟨by simp [majorizationMatrix_apply, allOnesTensor_apply], fun hle ↦ by
      have hpos := (isColPrimitive_of_isPrimitive hm hprim 0).colPrimitiveDegree_pos
      omega⟩,
    hH, by simp [hH], by simp [hH]⟩

end MainTheorems

/-! ### Section 4: Concrete intended-domain non-vacuity checks (`m = 3, n = 3`) -/

section NonVacuity

private lemma majorizationMatrix_shaoPow_mono {d : ℕ} {V : Type*} [Fintype V]
    {A B : Hypermatrix (d + 1) V ℝ} (hA : A.IsNonneg) (hAB : ∀ idx, A idx ≤ B idx) :
    ∀ (r : ℕ) (u j : V),
      majorizationMatrix (shaoPow A r) u j ≤ majorizationMatrix (shaoPow B r) u j := by
  have hB : B.IsNonneg := fun idx ↦ ((isNonneg_iff A).mp hA idx).trans (hAB idx)
  intro r
  induction r with
  | zero =>
    intro u j
    classical
    change majorizationMatrix (m := 2) (shaoPow A 0) u j ≤
      majorizationMatrix (m := 2) (shaoPow B 0) u j
    rw [shaoPow_zero, shaoPow_zero]
  | succ r ih =>
    intro u j
    rw [majorizationMatrix_shaoPow_succ_sum A r u j, majorizationMatrix_shaoPow_succ_sum B r u j]
    refine Finset.sum_le_sum fun idx _ ↦ mul_le_mul (hAB _) ?_
      (Finset.prod_nonneg fun l _ ↦
        majorizationMatrix_nonneg_of_isNonneg (hA.shaoPow r) (idx l) j)
      ((isNonneg_iff B).mp hB _)
    exact Finset.prod_le_prod₀
      (fun l _ ↦ majorizationMatrix_nonneg_of_isNonneg (hA.shaoPow r) (idx l) j)
      (fun l _ ↦ ih (idx l) j)

example :
    (wielandtTensor 3 3).IsPrimitive ∧
      (wielandtTensor 3 3).IsMajorizationSupported ∧
      (wielandtTensor 3 3).primitiveDegree = 5 ∧
      (2 : Fin 3) ∉ shortCycleSet (wielandtTensor 3 3) := by
  refine ⟨isPrimitive_wielandtTensor (by decide) (by decide),
    isMajorizationSupported_wielandtTensor 3 3,
    by simpa using primitiveDegree_wielandtTensor (m := 3) (n := 3) (by decide) (by decide), ?_⟩
  intro h2
  rcases mem_shortCycleSet.mp h2 with ⟨t, ht1, ht2, w, hw, hw0⟩
  simp only [Fintype.card_fin] at ht2
  rcases (isMajorizationCycle_iff _ w).mp hw with ⟨-, hwalk, -, hend⟩
  have hstep := (isMajorizationWalk_iff _ w).mp hwalk
  rcases (show t = 1 ∨ t = 2 by omega) with rfl | rfl
  · have h0 := hstep 0
    have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
    rw [hlast, hw0] at hend
    rw [majorizationMatrix_wielandtTensor (by decide) 3, Fin.succ_zero_eq_one,
      Fin.castSucc_zero, ← hend, hw0, Matrix.wielandtMatrix_apply] at h0
    norm_num at h0
  · have h0 := hstep 0
    have h1 := hstep 1
    have hlast : (Fin.last 2 : Fin 3) = 2 := rfl
    rw [hlast, hw0] at hend
    rw [majorizationMatrix_wielandtTensor (by decide) 3] at h0 h1
    change 0 < Matrix.wielandtMatrix 3 (w 1) (w 0) at h0
    change 0 < Matrix.wielandtMatrix 3 (w 2) (w 1) at h1
    rw [hw0] at h0
    rw [← hend] at h1
    generalize w 1 = u at h0 h1
    fin_cases u
    · rw [Matrix.wielandtMatrix_apply] at h1
      norm_num at h1
    · rw [Matrix.wielandtMatrix_apply] at h0
      norm_num at h0
    · rw [Matrix.wielandtMatrix_apply] at h0
      norm_num at h0

private noncomputable def nonMajorizationPrimitiveWitness : Hypermatrix 3 (Fin 3) ℝ :=
  wielandtTensor 3 3 + fun idx ↦ if idx = ![0, 1, 2] ∨ idx = ![0, 0, 0] then 1 else 0

private lemma nonMajorizationPrimitiveWitness_apply (idx : Fin 3 → Fin 3) :
    nonMajorizationPrimitiveWitness idx =
      wielandtTensor 3 3 idx + (if idx = ![0, 1, 2] ∨ idx = ![0, 0, 0] then 1 else 0) :=
  rfl

private lemma isPrimitive_nonMajorizationPrimitiveWitness :
    nonMajorizationPrimitiveWitness.IsPrimitive := by
  have hW : (wielandtTensor 3 3).IsPrimitive :=
    isPrimitive_wielandtTensor (by decide) (by decide)
  rcases (isPrimitive_iff_exists_majorizationMatrix_shaoPow_pos (by decide)
    (wielandtTensor 3 3)).mp hW with ⟨hW_nn, r, hr, hW_pos⟩
  have hle (idx : Fin 3 → Fin 3) :
      wielandtTensor 3 3 idx ≤ nonMajorizationPrimitiveWitness idx := by
    rw [nonMajorizationPrimitiveWitness_apply]
    split_ifs <;> linarith
  have hB_nn : nonMajorizationPrimitiveWitness.IsNonneg :=
    (isNonneg_iff _).mpr fun idx ↦ ((isNonneg_iff _).mp hW_nn idx).trans (hle idx)
  refine (isPrimitive_iff_exists_majorizationMatrix_shaoPow_pos (by decide) _).mpr
    ⟨hB_nn, r, hr, fun i j ↦ ?_⟩
  exact (hW_pos i j).trans_le (majorizationMatrix_shaoPow_mono hW_nn hle r i j)

private lemma not_isMajorizationSupported_nonMajorizationPrimitiveWitness :
    ¬ nonMajorizationPrimitiveWitness.IsMajorizationSupported := by
  intro hsupp
  have hzero : nonMajorizationPrimitiveWitness ![0, 1, 2] = 0 :=
    (isMajorizationSupported_iff _).mp hsupp ![0, 1, 2]
      ⟨1, 2, by decide, by decide, by decide⟩
  have hnn : 0 ≤ wielandtTensor 3 3 ![0, 1, 2] :=
    (isNonneg_iff _).mp (isNonneg_wielandtTensor 3 3) ![0, 1, 2]
  rw [nonMajorizationPrimitiveWitness_apply, ite_eq_left (Or.inl rfl)] at hzero
  linarith

private lemma majorizationMatrix_nonMajorizationPrimitiveWitness_zero_pos :
    0 < majorizationMatrix nonMajorizationPrimitiveWitness 0 0 := by
  rw [majorizationMatrix_apply, nonMajorizationPrimitiveWitness_apply]
  have hidx : majorizationIdx 3 (0 : Fin 3) 0 = ![0, 0, 0] := by
    funext k
    fin_cases k <;> rfl
  have hnn : 0 ≤ wielandtTensor 3 3 ![0, 0, 0] :=
    (isNonneg_iff _).mp (isNonneg_wielandtTensor 3 3) ![0, 0, 0]
  rw [hidx, ite_eq_left (Or.inr rfl)]
  linarith

example :
    nonMajorizationPrimitiveWitness.IsPrimitive ∧
      ¬ nonMajorizationPrimitiveWitness.IsMajorizationSupported ∧
      0 < majorizationMatrix nonMajorizationPrimitiveWitness 0 0 ∧
      colPrimitiveDegree nonMajorizationPrimitiveWitness 0 ≤ 2 ∧
      nonMajorizationPrimitiveWitness.primitiveDegree ≤ 5 :=
  ⟨isPrimitive_nonMajorizationPrimitiveWitness,
    not_isMajorizationSupported_nonMajorizationPrimitiveWitness,
    majorizationMatrix_nonMajorizationPrimitiveWitness_zero_pos,
    colPrimitiveDegree_le_sub_one_fin (by decide) (by decide)
      isPrimitive_nonMajorizationPrimitiveWitness
      majorizationMatrix_nonMajorizationPrimitiveWitness_zero_pos,
    primitiveDegree_le_wielandtBound_fin (by decide) (by decide)
      isPrimitive_nonMajorizationPrimitiveWitness⟩

end NonVacuity

end Papers.arxiv_1310_8461
