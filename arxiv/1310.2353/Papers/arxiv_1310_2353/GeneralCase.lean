module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tingting Liu, Yumei Hu, "A note on the
   3-rainbow index of $K_{2,t}$", arXiv:1310.2353v1, https://arxiv.org/abs/1310.2353v1. Original
   paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1310_2353.ColorCodes

import Mathlib.Tactic.NormNum

/-!
# General-Regime $3$-Rainbow Index of $K_{2,t}$ and Triangular Chessboard Codes

Formalization of the general quadratic regime ($k \ge 6$, and uniformly $k \ge 5$) and exact
$\beta_B$ capacity evaluation for Tingting Liu and Yumei Hu, *"A note on the $3$-rainbow index of
$K_{2,t}$"*, `arXiv:1310.2353v1`:

1. **Chessboard triangular enumeration**: partitions the off-diagonal squares
   `offDiagCodesFinset k` of the $k \times k$ board into `upperTriangleFinset k` and
   `lowerTriangleFinset k`, each of cardinality $k(k - 1) / 2$, and constructs the canonical
   enumeration `chessboardCode k : Fin (k * (k - 1)) → Fin k × Fin k` placing all pairs `a < b` in
   the first $k(k - 1) / 2$ positions.
2. **Upper-bound construction ($k \ge 5$)**: proves that any injective off-diagonal code map on
   `Fin t` realizing every pair `a < b` yields a $3$-rainbow coloring of $K_{2,t}$ via the $5$-edge
   helper criterion (`isRainbowColoring_three_of_upperTriangle_subset`), and instantiates this on
   `figFourBCodes k t ht` for $k(k - 1) / 2 \le t \le k(k - 1)$.
3. **Lower bounds, Lemma 2.6, $\beta_B = |B|(|B| - 1)$, and interval partition**: derives the exact
   value $\mathrm{rx}_3(K_{2,t}) = k$ for $(k - 1)(k - 2) + 1 \le t \le k(k - 1)$ ($k \ge 6$, as
   well as $k \ge 5$), evaluates `betaB B` and `maxAcceptableCount B` for $|B| \ge 5$, and proves
   existence and uniqueness of the interval index $k \ge 6$ covering every $t \ge 21$.

## Main declarations

- `Papers.arxiv_1310_2353.upperTriangleFinset`,
  `Papers.arxiv_1310_2353.lowerTriangleFinset`,
  `Papers.arxiv_1310_2353.offDiagCodesFinset`.
- `Papers.arxiv_1310_2353.chessboardCode`, `Papers.arxiv_1310_2353.chessboardCodeEmb`,
  `Papers.arxiv_1310_2353.exists_upperTriangle_chessboardCode`.
- `Papers.arxiv_1310_2353.figFourBCodes`,
  `Papers.arxiv_1310_2353.isRainbowColoring_three_of_upperTriangle_subset`,
  `Papers.arxiv_1310_2353.isRainbowColoring_three_figFourBCodes`,
  `Papers.arxiv_1310_2353.rainbowIndex_completeBipartite_three_le_of_half_le`.
- `Papers.arxiv_1310_2353.rainbowIndex_completeBipartite_ge_succ_of_gt_mul_pred`,
  `Papers.arxiv_1310_2353.rainbowIndex_completeBipartite_ge_of_gt_pred_mul`,
  `Papers.arxiv_1310_2353.rainbowIndex_completeBipartite_three_eq_of_five_le`,
  `Papers.arxiv_1310_2353.lemma_2_6`.
- `Papers.arxiv_1310_2353.betaB_eq_mul_pred`,
  `Papers.arxiv_1310_2353.maxAcceptableCount_eq_mul_pred`,
  `Papers.arxiv_1310_2353.exists_unique_k_of_twenty_one_le`,
  `Papers.arxiv_1310_2353.exists_k_rainbowIndex_completeBipartite_three_of_twenty_one_le`.

## Source correspondence

Corresponds to `bipartite_graph_.tex`:
- Figure 4(b) (`lines 273–278, 287–289`): `upperTriangleFinset`, `lowerTriangleFinset`,
  `offDiagCodesFinset`, `chessboardCode`, `figFourBCodes`.
- Lemma 2.6 lower bounds (`line 285`):
  `rainbowIndex_completeBipartite_ge_succ_of_gt_mul_pred`,
  `rainbowIndex_completeBipartite_ge_of_gt_pred_mul`.
- Lemma 2.6 (`lines 280–292`): `half_mul_pred_lt_pred_mul_add_one`,
  `isRainbowColoring_three_figFourBCodes`, `lemma_2_6`.
- Section 2 $\beta_B$ upper/exact bound (`lines 135–139, 285–292`): `betaB_eq_mul_pred`,
  `maxAcceptableCount_eq_mul_pred`.
- Theorem 1 (`line 122`): `exists_unique_k_of_twenty_one_le`,
  `exists_k_rainbowIndex_completeBipartite_three_of_twenty_one_le`.
-/

@[expose] public section

namespace Papers.arxiv_1310_2353

open SimpleGraph

/-! ### Chessboard Triangular Finsets and Off-Diagonal Enumeration -/

section Chessboard

/-- Upper-triangular strict pairs `p.1 < p.2` in `Fin k × Fin k`. -/
def upperTriangleFinset (k : ℕ) : Finset (Fin k × Fin k) :=
  Finset.univ.filter fun p ↦ p.1 < p.2

/-- Definitional formula for `upperTriangleFinset`. -/
lemma upperTriangleFinset_def (k : ℕ) :
    upperTriangleFinset k = Finset.univ.filter fun p ↦ p.1 < p.2 := rfl

/-- Membership characterization for `upperTriangleFinset`. -/
@[simp] theorem mem_upperTriangleFinset {k : ℕ} {p : Fin k × Fin k} :
    p ∈ upperTriangleFinset k ↔ p.1 < p.2 := by
  simp [upperTriangleFinset]

/-- Lower-triangular strict pairs `p.2 < p.1` in `Fin k × Fin k`. -/
def lowerTriangleFinset (k : ℕ) : Finset (Fin k × Fin k) :=
  Finset.univ.filter fun p ↦ p.2 < p.1

/-- Definitional formula for `lowerTriangleFinset`. -/
lemma lowerTriangleFinset_def (k : ℕ) :
    lowerTriangleFinset k = Finset.univ.filter fun p ↦ p.2 < p.1 := rfl

/-- Membership characterization for `lowerTriangleFinset`. -/
@[simp] theorem mem_lowerTriangleFinset {k : ℕ} {p : Fin k × Fin k} :
    p ∈ lowerTriangleFinset k ↔ p.2 < p.1 := by
  simp [lowerTriangleFinset]

/-- Off-diagonal pairs `p.1 ≠ p.2` in `Fin k × Fin k`. -/
def offDiagCodesFinset (k : ℕ) : Finset (Fin k × Fin k) :=
  Finset.univ.filter fun p ↦ p.1 ≠ p.2

/-- Definitional formula for `offDiagCodesFinset`. -/
lemma offDiagCodesFinset_def (k : ℕ) :
    offDiagCodesFinset k = Finset.univ.filter fun p ↦ p.1 ≠ p.2 := rfl

/-- Membership characterization for `offDiagCodesFinset`. -/
@[simp] theorem mem_offDiagCodesFinset {k : ℕ} {p : Fin k × Fin k} :
    p ∈ offDiagCodesFinset k ↔ p.1 ≠ p.2 := by
  simp [offDiagCodesFinset]

/-- The upper and lower triangles of `Fin k × Fin k` are disjoint. -/
theorem disjoint_upperTriangleFinset_lowerTriangleFinset (k : ℕ) :
    Disjoint (upperTriangleFinset k) (lowerTriangleFinset k) :=
  Finset.disjoint_left.mpr fun _ hp₁ hp₂ ↦
    lt_asymm (mem_upperTriangleFinset.mp hp₁) (mem_lowerTriangleFinset.mp hp₂)

/-- The union of the upper and lower triangles is the set of all off-diagonal pairs. -/
theorem upperTriangleFinset_union_lowerTriangleFinset (k : ℕ) :
    upperTriangleFinset k ∪ lowerTriangleFinset k = offDiagCodesFinset k := by
  ext p
  simp only [Finset.mem_union, mem_upperTriangleFinset, mem_lowerTriangleFinset,
    mem_offDiagCodesFinset]
  rcases lt_trichotomy p.1 p.2 with h | h | h
  · simp [h, ne_of_lt h]
  · simp [h]
  · simp [h, ne_of_gt h]

/-- There are `k * (k - 1)` off-diagonal pairs in `Fin k × Fin k`. -/
@[simp] theorem card_offDiagCodesFinset (k : ℕ) :
    (offDiagCodesFinset k).card = k * (k - 1) := by
  classical
  let diag : Finset (Fin k × Fin k) := Finset.univ.filter fun p ↦ p.1 = p.2
  have hdisj : Disjoint diag (offDiagCodesFinset k) :=
    Finset.disjoint_left.mpr fun p h₁ h₂ ↦
      (mem_offDiagCodesFinset.mp h₂) (Finset.mem_filter.mp h₁).2
  have hunion : diag ∪ offDiagCodesFinset k = Finset.univ := by
    ext p
    simp only [diag, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_offDiagCodesFinset, iff_true]
    exact eq_or_ne p.1 p.2
  have hdiag_eq : diag = Finset.univ.image (fun x : Fin k ↦ (x, x)) := by
    ext p
    simp only [diag, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun h ↦ ⟨p.1, Prod.ext rfl h⟩, fun ⟨x, hx⟩ ↦ by subst hx; rfl⟩
  have hdiag_card : diag.card = k := by
    rw [hdiag_eq, Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h)]
    simp
  have hsum : diag.card + (offDiagCodesFinset k).card = k * k := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    simp
  have hkk : k * k = k * (k - 1) + k := by
    cases k with
    | zero => simp
    | succ m => rw [Nat.succ_sub_one, Nat.mul_succ, add_comm]
  omega

/-- Coordinate swap induces an equinumerosity between upper and lower triangles. -/
theorem card_upperTriangleFinset_eq_card_lowerTriangleFinset (k : ℕ) :
    (upperTriangleFinset k).card = (lowerTriangleFinset k).card := by
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ ?_)
    (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    (fun q hq ↦ ⟨(q.2, q.1), mem_upperTriangleFinset.mpr (mem_lowerTriangleFinset.mp hq), rfl⟩)
  exact mem_lowerTriangleFinset.mpr (mem_upperTriangleFinset.mp hp)

/-- Twice the cardinality of `upperTriangleFinset k` equals `k * (k - 1)`. -/
theorem two_mul_card_upperTriangleFinset (k : ℕ) :
    2 * (upperTriangleFinset k).card = k * (k - 1) := by
  have h := Finset.card_union_of_disjoint (disjoint_upperTriangleFinset_lowerTriangleFinset k)
  rw [upperTriangleFinset_union_lowerTriangleFinset, card_offDiagCodesFinset,
    ← card_upperTriangleFinset_eq_card_lowerTriangleFinset] at h
  omega

/-- The upper triangle of `Fin k × Fin k` has cardinality `k * (k - 1) / 2`. -/
@[simp] theorem card_upperTriangleFinset (k : ℕ) :
    (upperTriangleFinset k).card = k * (k - 1) / 2 := by
  have h := two_mul_card_upperTriangleFinset k
  omega

/-- The lower triangle of `Fin k × Fin k` has cardinality `k * (k - 1) / 2`. -/
@[simp] theorem card_lowerTriangleFinset (k : ℕ) :
    (lowerTriangleFinset k).card = k * (k - 1) / 2 := by
  rw [← card_upperTriangleFinset_eq_card_lowerTriangleFinset, card_upperTriangleFinset]

/-- Since `k * (k - 1)` is even, `2 * (k * (k - 1) / 2) = k * (k - 1)`. -/
theorem two_mul_half_mul_pred (k : ℕ) : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
  have h := two_mul_card_upperTriangleFinset k
  rw [card_upperTriangleFinset] at h
  exact h

/-- Enumeration equivalence between `upperTriangleFinset k` and `Fin (k * (k - 1) / 2)`. -/
noncomputable def upperTriangleEquivFin (k : ℕ) :
    upperTriangleFinset k ≃ Fin (k * (k - 1) / 2) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, card_upperTriangleFinset])

/-- Enumeration equivalence between `lowerTriangleFinset k` and `Fin (k * (k - 1) / 2)`. -/
noncomputable def lowerTriangleEquivFin (k : ℕ) :
    lowerTriangleFinset k ≃ Fin (k * (k - 1) / 2) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, card_lowerTriangleFinset])

/-- Canonical chessboard enumeration of all `k * (k - 1)` off-diagonal color codes in
`Fin k × Fin k`, placing all upper-triangular pairs `a < b` in the first `k * (k - 1) / 2`
positions and all lower-triangular pairs `b < a` in the remaining positions. -/
noncomputable def chessboardCode (k : ℕ) (i : Fin (k * (k - 1))) : Fin k × Fin k :=
  if h : i.val < k * (k - 1) / 2 then
    ((upperTriangleEquivFin k).symm ⟨i.val, h⟩).1
  else
    ((lowerTriangleEquivFin k).symm
      ⟨i.val - k * (k - 1) / 2, by have := two_mul_half_mul_pred k; omega⟩).1

/-- Definitional formula for `chessboardCode`. -/
lemma chessboardCode_def (k : ℕ) (i : Fin (k * (k - 1))) :
    chessboardCode k i =
      if h : i.val < k * (k - 1) / 2 then
        ((upperTriangleEquivFin k).symm ⟨i.val, h⟩).1
      else
        ((lowerTriangleEquivFin k).symm
          ⟨i.val - k * (k - 1) / 2, by have := two_mul_half_mul_pred k; omega⟩).1 := rfl

/-- Value of `chessboardCode k` on indices strictly below `k * (k - 1) / 2`. -/
theorem chessboardCode_of_lt {k : ℕ} {i : Fin (k * (k - 1))} (hi : i.val < k * (k - 1) / 2) :
    chessboardCode k i = ((upperTriangleEquivFin k).symm ⟨i.val, hi⟩).1 := by
  rw [chessboardCode]
  split_ifs
  rfl

/-- Value of `chessboardCode k` on indices at least `k * (k - 1) / 2`. -/
theorem chessboardCode_of_le {k : ℕ} {i : Fin (k * (k - 1))} (hi : k * (k - 1) / 2 ≤ i.val) :
    chessboardCode k i = ((lowerTriangleEquivFin k).symm
      ⟨i.val - k * (k - 1) / 2, by have := two_mul_half_mul_pred k; omega⟩).1 := by
  rw [chessboardCode]
  split_ifs
  · exfalso; omega
  · rfl

/-- Indices below `k * (k - 1) / 2` map into the upper triangle (`fst < snd`). -/
theorem chessboardCode_lt_of_lt {k : ℕ} {i : Fin (k * (k - 1))} (hi : i.val < k * (k - 1) / 2) :
    (chessboardCode k i).1 < (chessboardCode k i).2 := by
  rw [chessboardCode_of_lt hi]
  exact mem_upperTriangleFinset.mp ((upperTriangleEquivFin k).symm ⟨i.val, hi⟩).2

/-- Indices at least `k * (k - 1) / 2` map into the lower triangle (`snd < fst`). -/
theorem chessboardCode_gt_of_le {k : ℕ} {i : Fin (k * (k - 1))} (hi : k * (k - 1) / 2 ≤ i.val) :
    (chessboardCode k i).2 < (chessboardCode k i).1 := by
  rw [chessboardCode_of_le hi]
  exact mem_lowerTriangleFinset.mp ((lowerTriangleEquivFin k).symm _).2

/-- Every code produced by `chessboardCode k` is off-diagonal. -/
theorem chessboardCode_offDiag (k : ℕ) (i : Fin (k * (k - 1))) :
    (chessboardCode k i).1 ≠ (chessboardCode k i).2 := by
  by_cases h : i.val < k * (k - 1) / 2
  · exact ne_of_lt (chessboardCode_lt_of_lt h)
  · exact ne_of_gt (chessboardCode_gt_of_le (not_lt.mp h))

/-- Every code produced by `chessboardCode k` belongs to `offDiagCodesFinset k`. -/
theorem chessboardCode_mem_offDiagCodesFinset (k : ℕ) (i : Fin (k * (k - 1))) :
    chessboardCode k i ∈ offDiagCodesFinset k :=
  mem_offDiagCodesFinset.mpr (chessboardCode_offDiag k i)

/-- The chessboard code enumeration `chessboardCode k` is injective. -/
theorem chessboardCode_injective (k : ℕ) : Function.Injective (chessboardCode k) := by
  intro i j hij
  by_cases hi : i.val < k * (k - 1) / 2 <;> by_cases hj : j.val < k * (k - 1) / 2
  · rw [chessboardCode_of_lt hi, chessboardCode_of_lt hj] at hij
    have hfin := (upperTriangleEquivFin k).symm.injective (Subtype.ext hij)
    exact Fin.ext (Fin.mk.inj hfin)
  · exfalso
    have h1 := chessboardCode_lt_of_lt hi
    have h2 := chessboardCode_gt_of_le (not_lt.mp hj)
    rw [hij] at h1
    exact lt_asymm h1 h2
  · exfalso
    have h1 := chessboardCode_gt_of_le (not_lt.mp hi)
    have h2 := chessboardCode_lt_of_lt hj
    rw [hij] at h1
    exact lt_asymm h1 h2
  · rw [chessboardCode_of_le (not_lt.mp hi), chessboardCode_of_le (not_lt.mp hj)] at hij
    have hfin := (lowerTriangleEquivFin k).symm.injective (Subtype.ext hij)
    have hval := congrArg Fin.val hfin
    dsimp only at hval
    exact Fin.ext (by omega)

/-- Embedding form of the chessboard code enumeration. -/
noncomputable def chessboardCodeEmb (k : ℕ) : Fin (k * (k - 1)) ↪ Fin k × Fin k :=
  ⟨chessboardCode k, chessboardCode_injective k⟩

/-- Every upper-triangular pair `(a, b)` with `a < b` appears in the first `k * (k - 1) / 2`
positions of `chessboardCode k`. -/
theorem exists_upperTriangle_chessboardCode {k : ℕ} {a b : Fin k} (hab : a < b) :
    ∃ idx : Fin (k * (k - 1) / 2),
      chessboardCode k ⟨idx.val, lt_of_lt_of_le idx.isLt (Nat.div_le_self _ 2)⟩ = (a, b) := by
  let p : upperTriangleFinset k := ⟨(a, b), mem_upperTriangleFinset.mpr hab⟩
  refine ⟨upperTriangleEquivFin k p, ?_⟩
  rw [chessboardCode_of_lt (upperTriangleEquivFin k p).isLt]
  simp [p]

/-- Surjectivity of `chessboardCode k` onto all off-diagonal pairs in `Fin k × Fin k`. -/
theorem chessboardCode_surjective_offDiag {k : ℕ} {p : Fin k × Fin k} (hp : p.1 ≠ p.2) :
    ∃ i : Fin (k * (k - 1)), chessboardCode k i = p := by
  rcases lt_or_gt_of_ne hp with hlt | hgt
  · obtain ⟨idx, hidx⟩ := exists_upperTriangle_chessboardCode hlt
    exact ⟨⟨idx.val, lt_of_lt_of_le idx.isLt (Nat.div_le_self _ 2)⟩, hidx⟩
  · let q : lowerTriangleFinset k := ⟨p, mem_lowerTriangleFinset.mpr hgt⟩
    let idx := lowerTriangleEquivFin k q
    have hlt : k * (k - 1) / 2 + idx.val < k * (k - 1) := by
      have := two_mul_half_mul_pred k
      omega
    refine ⟨⟨k * (k - 1) / 2 + idx.val, hlt⟩, ?_⟩
    rw [chessboardCode_of_le (by simp)]
    have hsub : (⟨(k * (k - 1) / 2 + idx.val) - k * (k - 1) / 2,
        by have := two_mul_half_mul_pred k; omega⟩ : Fin (k * (k - 1) / 2)) = idx :=
      Fin.ext (by simp)
    rw [hsub]
    exact congrArg Subtype.val ((lowerTriangleEquivFin k).symm_apply_apply q)

end Chessboard

/-! ### General Upper-Bound Construction ($k \ge 5$) -/

section UpperBoundConstruction

/-- Prefix of length `t ≤ k * (k - 1)` of the chessboard code enumeration. -/
noncomputable def figFourBCodes (k t : ℕ) (ht : t ≤ k * (k - 1)) : Fin t → Fin k × Fin k :=
  fun i ↦ chessboardCode k (Fin.castLE ht i)

/-- Definitional formula for `figFourBCodes`. -/
lemma figFourBCodes_def (k t : ℕ) (ht : t ≤ k * (k - 1)) :
    figFourBCodes k t ht = fun i ↦ chessboardCode k (Fin.castLE ht i) := rfl

/-- Evaluation formula for `figFourBCodes`. -/
@[simp, grind =] lemma figFourBCodes_apply (k t : ℕ) (ht : t ≤ k * (k - 1)) (i : Fin t) :
    figFourBCodes k t ht i = chessboardCode k (Fin.castLE ht i) := rfl

/-- Every code in `figFourBCodes k t ht` is off-diagonal. -/
theorem figFourBCodes_offDiag (k t : ℕ) (ht : t ≤ k * (k - 1)) (i : Fin t) :
    (figFourBCodes k t ht i).1 ≠ (figFourBCodes k t ht i).2 :=
  chessboardCode_offDiag k (Fin.castLE ht i)

/-- The code assignment `figFourBCodes k t ht` is injective. -/
theorem figFourBCodes_injective (k t : ℕ) (ht : t ≤ k * (k - 1)) :
    Function.Injective (figFourBCodes k t ht) :=
  (chessboardCode_injective k).comp (Fin.castLE_injective ht)

/-- For every `k ≥ 4`, `k * (k - 1) / 2 ≤ (k - 1) * (k - 2)`. -/
theorem half_mul_pred_le_pred_mul {k : ℕ} (hk : 4 ≤ k) :
    k * (k - 1) / 2 ≤ (k - 1) * (k - 2) := by
  have hk2 : k ≤ (k - 2) * 2 := by omega
  have hmul : k * (k - 1) ≤ 2 * ((k - 1) * (k - 2)) := by
    calc k * (k - 1) ≤ (k - 2) * 2 * (k - 1) := Nat.mul_le_mul_right (k - 1) hk2
      _ = 2 * ((k - 1) * (k - 2)) := by ac_rfl
  omega

/-- For every `k ≥ 4`, `k * (k - 1) / 2 < (k - 1) * (k - 2) + 1`. -/
theorem half_mul_pred_lt_pred_mul_add_one {k : ℕ} (hk : 4 ≤ k) :
    k * (k - 1) / 2 < (k - 1) * (k - 2) + 1 :=
  Nat.lt_succ_of_le (half_mul_pred_le_pred_mul hk)

/-- General helper-vertex $3$-rainbow criterion on `Fin k`: if `k ≥ 5` and an injective
off-diagonal code map `f : W → Fin k × Fin k` realizes every ordered pair `(a, b)` with `a < b`,
then `coloringOfCode f` is a $3$-rainbow coloring of `completeBipartiteGraph (Fin 2) W`. -/
theorem isRainbowColoring_three_of_upperTriangle_subset {W : Type*} {k : ℕ} (hk : 5 ≤ k)
    {f : W → Fin k × Fin k} (hdiag : ∀ w : W, (f w).1 ≠ (f w).2)
    (hinj : Function.Injective f)
    (hupper : ∀ a b : Fin k, a < b → ∃ w : W, f w = (a, b)) :
    (completeBipartiteGraph (Fin 2) W).IsRainbowColoring 3 (coloringOfCode f) := by
  classical
  refine isRainbowColoring_three_of_codes_of_exists_helper hdiag hinj
    fun v₁ v₂ v₃ _ _ _ hcard3 ↦ ?_
  left
  let Cf : Finset (Fin k) :=
    {(f v₁).1, (f v₁).2, (f v₂).1, (f v₂).2, (f v₃).1, (f v₃).2}
  have hCf_coe : (Cf : Set (Fin k)) =
      {(f v₁).1, (f v₁).2, (f v₂).1, (f v₂).2, (f v₃).1, (f v₃).2} := by
    simp [Cf]
  have hCf_card : Cf.card = 3 := by
    rwa [← Set.ncard_coe_finset, hCf_coe]
  have hcompl_card : 2 ≤ (Finset.univ \ Cf).card := by
    have hsub : Cf ⊆ Finset.univ := Finset.subset_univ Cf
    rw [Finset.card_sdiff_of_subset hsub]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ Cf).card)
  rw [Finset.mem_sdiff] at hx hy
  have exist_ab : ∃ a b : Fin k, a < b ∧ a ∉ Cf ∧ b ∉ Cf := by
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact ⟨x, y, hlt, hx.2, hy.2⟩
    · exact ⟨y, x, hgt, hy.2, hx.2⟩
  obtain ⟨a, b, hab, ha, hb⟩ := exist_ab
  obtain ⟨w_h, hw_h⟩ := hupper a b hab
  refine ⟨w_h, hdiag w_h, fun z hz ↦ ?_⟩
  have hzCf : z ∈ Cf := by
    rw [← hCf_coe] at hz
    exact hz
  rw [hw_h]
  dsimp only
  exact ⟨fun hza ↦ ha (hza ▸ hzCf), fun hzb ↦ hb (hzb ▸ hzCf)⟩

/-- Whenever `5 ≤ k` and `k * (k - 1) / 2 ≤ t ≤ k * (k - 1)`, the chessboard prefix coloring
`coloringOfCode (figFourBCodes k t ht)` is a $3$-rainbow coloring of `K_{2,t}`. -/
theorem isRainbowColoring_three_figFourBCodes {k t : ℕ} (hk : 5 ≤ k)
    (h_half : k * (k - 1) / 2 ≤ t) (ht : t ≤ k * (k - 1)) :
    (completeBipartiteGraph (Fin 2) (Fin t)).IsRainbowColoring 3
      (coloringOfCode (figFourBCodes k t ht)) := by
  refine isRainbowColoring_three_of_upperTriangle_subset hk (figFourBCodes_offDiag k t ht)
    (figFourBCodes_injective k t ht) fun a b hab ↦ ?_
  obtain ⟨idx, hidx⟩ := exists_upperTriangle_chessboardCode hab
  refine ⟨⟨idx.val, lt_of_lt_of_le idx.isLt h_half⟩, ?_⟩
  simpa [figFourBCodes, Fin.castLE] using hidx

/-- General upper bound: for `5 ≤ k` and `k * (k - 1) / 2 ≤ t ≤ k * (k - 1)`,
`(completeBipartiteGraph (Fin 2) (Fin t)).rainbowIndex 3 ≤ k`. -/
theorem rainbowIndex_completeBipartite_three_le_of_half_le {k t : ℕ} (hk : 5 ≤ k)
    (h_half : k * (k - 1) / 2 ≤ t) (ht : t ≤ k * (k - 1)) :
    (completeBipartiteGraph (Fin 2) (Fin t)).rainbowIndex 3 ≤ k :=
  rainbowIndex_completeBipartite_three_le_of_codes
    (isRainbowColoring_three_figFourBCodes hk h_half ht)

end UpperBoundConstruction

/-! ### Lower Bounds, General Exact Evaluation, $\beta_B$, and Interval Covering -/

section GeneralTheorem

/-- Lower bound $\mathrm{rx}_3(K_{2,t}) \ge k + 1$ for `2 ≤ k` and `k * (k - 1) + 1 ≤ t`. -/
theorem rainbowIndex_completeBipartite_ge_succ_of_gt_mul_pred {k t : ℕ} (hk : 2 ≤ k)
    (ht : k * (k - 1) + 1 ≤ t) :
    ((k + 1 : ℕ) : ℕ∞) ≤ (completeBipartiteGraph (Fin 2) (Fin t)).rainbowIndex 3 :=
  rainbowIndex_three_ge_of_mul_pred_lt (k := k + 1) (by omega) (by
    simpa [Nat.succ_sub_one, show k + 1 - 2 = k - 1 by omega] using ht)

/-- Lower bound $\mathrm{rx}_3(K_{2,t}) \ge k$ for `3 ≤ k` and `(k - 1) * (k - 2) + 1 ≤ t`. -/
theorem rainbowIndex_completeBipartite_ge_of_gt_pred_mul {k t : ℕ} (hk : 3 ≤ k)
    (ht : (k - 1) * (k - 2) + 1 ≤ t) :
    (k : ℕ∞) ≤ (completeBipartiteGraph (Fin 2) (Fin t)).rainbowIndex 3 :=
  rainbowIndex_three_ge_of_mul_pred_lt (by omega) (by omega)

/-- Exact evaluation $\mathrm{rx}_3(K_{2,t}) = k$ for every `k ≥ 5` and
`(k - 1) * (k - 2) + 1 ≤ t ≤ k * (k - 1)`. -/
theorem rainbowIndex_completeBipartite_three_eq_of_five_le {k t : ℕ} (hk : 5 ≤ k)
    (hlow : (k - 1) * (k - 2) + 1 ≤ t) (hhigh : t ≤ k * (k - 1)) :
    (completeBipartiteGraph (Fin 2) (Fin t)).rainbowIndex 3 = k := by
  have h_half : k * (k - 1) / 2 ≤ t :=
    le_trans (half_mul_pred_le_pred_mul (by omega)) (by omega)
  exact rainbowIndex_completeBipartite_three_eq_of_codes (by omega) (by omega)
    (isRainbowColoring_three_figFourBCodes hk h_half hhigh)

/-- Exact evaluation $\mathrm{rx}_3(K_{2,t}) = k$ for every `k ≥ 6` and
`(k - 1) * (k - 2) + 1 ≤ t ≤ k * (k - 1)`. -/
theorem lemma_2_6 {k t : ℕ} (hk : 6 ≤ k)
    (hlow : (k - 1) * (k - 2) + 1 ≤ t) (hhigh : t ≤ k * (k - 1)) :
    (completeBipartiteGraph (Fin 2) (Fin t)).rainbowIndex 3 = k :=
  rainbowIndex_completeBipartite_three_eq_of_five_le (by omega) hlow hhigh

private lemma coloringOfCode_comp_prodMap {W α β : Type*} (φ : α → β) (f : W → α × α) :
    coloringOfCode (fun w ↦ (φ (f w).1, φ (f w).2)) = (coloringOfCode f).compRight φ := by
  funext ⟨e, he⟩
  induction e using Sym2.ind with | _ x y =>
  rcases x with i | w₁ <;> rcases y with j | w₂
  · exact False.elim (by simp at he)
  · have hadj : (completeBipartiteGraph (Fin 2) W).Adj (.inl i) (.inr w₂) := he
    have hl := coloringOfCode_inl_inr (fun w ↦ (φ (f w).1, φ (f w).2)) i w₂ hadj
    have hr := congrArg φ (coloringOfCode_inl_inr f i w₂ hadj)
    change coloringOfCode (fun w ↦ (φ (f w).1, φ (f w).2)) ⟨s(.inl i, .inr w₂), hadj⟩ =
      φ (coloringOfCode f ⟨s(.inl i, .inr w₂), hadj⟩)
    rw [hl, hr]
    split_ifs <;> rfl
  · have hadj : (completeBipartiteGraph (Fin 2) W).Adj (.inr w₁) (.inl j) := he
    have hl := coloringOfCode_inr_inl (fun w ↦ (φ (f w).1, φ (f w).2)) w₁ j hadj
    have hr := congrArg φ (coloringOfCode_inr_inl f w₁ j hadj)
    change coloringOfCode (fun w ↦ (φ (f w).1, φ (f w).2)) ⟨s(.inr w₁, .inl j), hadj⟩ =
      φ (coloringOfCode f ⟨s(.inr w₁, .inl j), hadj⟩)
    rw [hl, hr]
    split_ifs <;> rfl
  · exact False.elim (by simp at he)

/-- Exact evaluation of `betaB B` for every finite color set `B` with `5 ≤ B.ncard`:
`betaB B = ((B.ncard * (B.ncard - 1) : ℕ) : ℕ∞)`. -/
theorem betaB_eq_mul_pred {α : Type*} {B : Set α} (hBfin : B.Finite) (hBcard : 5 ≤ B.ncard) :
    betaB B = ((B.ncard * (B.ncard - 1) : ℕ) : ℕ∞) := by
  refine le_antisymm (betaB_le_mul_pred hBfin) ?_
  let k := B.ncard
  let Bf : Finset α := hBfin.toFinset
  have hk_eq : Bf.card = k := (Set.ncard_eq_toFinset_card B hBfin).symm
  let e : Fin k ≃ Bf := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hk_eq])).symm
  let φ : Fin k → α := fun x ↦ (e x).1
  have hφ_inj : Function.Injective φ := Subtype.val_injective.comp e.injective
  have hφ_mem : ∀ x : Fin k, φ x ∈ B := fun x ↦ hBfin.mem_toFinset.mp (e x).2
  let f₀ : Fin (k * (k - 1)) → Fin k × Fin k := figFourBCodes k (k * (k - 1)) le_rfl
  let f : Fin (k * (k - 1)) → α × α := fun i ↦ (φ (f₀ i).1, φ (f₀ i).2)
  refine le_betaB_of_exists ⟨f, fun i _ ↦ ⟨hφ_mem (f₀ i).1, hφ_mem (f₀ i).2⟩, ?_⟩
  rw [isAcceptable_univ_iff]
  have hrain0 := isRainbowColoring_three_figFourBCodes hBcard (Nat.div_le_self _ 2) le_rfl
  have hcomp : coloringOfCode f = (coloringOfCode f₀).compRight φ :=
    coloringOfCode_comp_prodMap φ f₀
  rw [hcomp]
  exact hrain0.compRight_of_injective hφ_inj

/-- Exact evaluation `maxAcceptableCount B = B.card * (B.card - 1)` for every finite color set
`B : Finset α` with `5 ≤ B.card`. -/
theorem maxAcceptableCount_eq_mul_pred {α : Type*} (B : Finset α) (hBcard : 5 ≤ B.card) :
    maxAcceptableCount B = B.card * (B.card - 1) := by
  have h := betaB_eq_mul_pred B.finite_toSet (by simpa using hBcard)
  rw [betaB_eq_coe_maxAcceptableCount, Set.ncard_coe_finset] at h
  exact_mod_cast h

/-- Existence and uniqueness of the parameter `k ≥ 6` whose interval
`[(k - 1) * (k - 2) + 1, k * (k - 1)]` contains `t`, for every `t ≥ 21`. -/
theorem exists_unique_k_of_twenty_one_le {t : ℕ} (ht : 21 ≤ t) :
    ∃! k : ℕ, 6 ≤ k ∧ (k - 1) * (k - 2) + 1 ≤ t ∧ t ≤ k * (k - 1) := by
  have hex : ∃ k : ℕ, 6 ≤ k ∧ (k - 1) * (k - 2) + 1 ≤ t ∧ t ≤ k * (k - 1) := by
    induction t, ht using Nat.le_induction with
    | base => exact ⟨6, le_rfl, by norm_num, by norm_num⟩
    | succ m hm ih =>
      obtain ⟨k, hk6, hlow, hhigh⟩ := ih
      by_cases hnext : m + 1 ≤ k * (k - 1)
      · exact ⟨k, hk6, le_trans hlow (Nat.le_succ m), hnext⟩
      · have hmeq : m = k * (k - 1) := by omega
        refine ⟨k + 1, by omega, ?_, ?_⟩
        · rw [Nat.succ_sub_one, show k + 1 - 2 = k - 1 by omega, hmeq]
        · have hle : k * (k - 1) + 1 ≤ (k + 1) * k := by
            have h1 : k * (k - 1) ≤ k * k := Nat.mul_le_mul_left k (Nat.sub_le k 1)
            rw [Nat.succ_mul]
            omega
          rw [Nat.succ_sub_one]
          omega
  obtain ⟨k, hk⟩ := hex
  refine ⟨k, hk, fun k' hk' ↦ ?_⟩
  rcases lt_trichotomy k' k with hlt | rfl | hgt
  · exfalso
    have hmul : k' * (k' - 1) ≤ (k - 1) * (k - 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  · rfl
  · exfalso
    have hmul : k * (k - 1) ≤ (k' - 1) * (k' - 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega

/-- Combined interval existence and evaluation for `21 ≤ t`: there exists `k ≥ 6` with
`(k - 1) * (k - 2) + 1 ≤ t ≤ k * (k - 1)` and
`(completeBipartiteGraph (Fin 2) (Fin t)).rainbowIndex 3 = k`. -/
theorem exists_k_rainbowIndex_completeBipartite_three_of_twenty_one_le {t : ℕ} (ht : 21 ≤ t) :
    ∃ k : ℕ, 6 ≤ k ∧ (k - 1) * (k - 2) + 1 ≤ t ∧ t ≤ k * (k - 1) ∧
      (completeBipartiteGraph (Fin 2) (Fin t)).rainbowIndex 3 = k := by
  obtain ⟨k, ⟨hk6, hlow, hhigh⟩, -⟩ := exists_unique_k_of_twenty_one_le ht
  exact ⟨k, hk6, hlow, hhigh, lemma_2_6 hk6 hlow hhigh⟩

end GeneralTheorem

end Papers.arxiv_1310_2353
