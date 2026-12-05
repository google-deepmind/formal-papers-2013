module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dr. Mohammed Otair, "Approximate k-nearest
   neighbour based spatial clustering using k-d tree", arXiv:1303.1951,
   https://arxiv.org/abs/1303.1951. Original paper copyright (c) 2013 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1303_1951.Defs
public import Mathlib.Data.Nat.Log

import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Median Partitioning and Balanced k-d Tree Construction

Recursive median-based construction of balanced k-d trees (`KDTree` and `KDNodeTree`) with cyclic
axis rotation, exact point-multiset preservation, bounding-box invariants, linear space, and exact
logarithmic height, formalizing Sections 1, 2.1, 2.3, and 3.2 of Dr. Mohammed Otair,
*"Approximate k-nearest neighbour based spatial clustering using k-d tree"* (`arXiv:1303.1951`).

## Main definitions

- `Papers.arxiv_1303_1951.sortByCoord`: sorts points along coordinate `axis`.
- `Papers.arxiv_1303_1951.medianCoord`: median coordinate value along `axis` (Section 2.1).
- `Papers.arxiv_1303_1951.nextAxis`: cyclic coordinate increment `(i + 1) mod d` (Section 2.1).
- `Papers.arxiv_1303_1951.buildKDTree`: recursive median-splitting leaf-bucket k-d tree
  construction (Sections 2.1 and 2.3).
- `Papers.arxiv_1303_1951.buildKDNodeTree`: recursive median point-per-node k-d tree
  construction (Section 3.2).
- `Papers.arxiv_1303_1951.KDTree.IsBalanced`: height-balance predicate (`|hL - hR| ≤ 1`).

## Main results

- `medianCoord_count_le_half` and `medianCoord_count_ge_half`: at least 50% of points satisfy
  `p axis ≤ M` and at least 50% satisfy `p axis ≥ M` (Section 2.1).
- `buildKDTree_points_perm`, `buildKDTree_isValid`, `buildKDTree_boundedBy`: exact point
  preservation, hyperplane-partitioning invariant, and bounding-box consistency.
- `buildKDTree_leafCount_one` and `buildKDTree_nodeCount_one`: exact linear space (`2n - 1`
  nodes for `n` points with unit leaf capacity; Sections 1 and 2.1).
- `buildKDTree_height_one` and `buildKDTree_isBalanced`: exact height `⌈log₂ n⌉` and height
  balance (Section 2.3).
- `buildKDNodeTree_points_perm`, `buildKDNodeTree_isValid`, `buildKDNodeTree_size`,
  `buildKDNodeTree_height`: exact point preservation, validity, linear space `n`, and exact height
  `⌊log₂ n⌋ + 1` for the point-per-node tree (Section 3.2).
-/

public section

namespace Papers.arxiv_1303_1951

/-! ### Coordinate sorting, medians, and cyclic axis selection -/

/-- Sort a list of spatial points in non-decreasing order of coordinate `axis`. -/
noncomputable def sortByCoord {d : ℕ} (axis : Fin d)
    (ps : List (EuclideanSpace ℝ (Fin d))) : List (EuclideanSpace ℝ (Fin d)) :=
  ps.mergeSort (fun x y ↦ decide (x axis ≤ y axis))

/-- `sortByCoord` preserves the point multiset. -/
theorem sortByCoord_perm {d : ℕ} (axis : Fin d) (ps : List (EuclideanSpace ℝ (Fin d))) :
    (sortByCoord axis ps).Perm ps := by
  rw [sortByCoord]
  exact List.mergeSort_perm ps _

/-- `sortByCoord` preserves list length. -/
@[simp]
theorem sortByCoord_length {d : ℕ} (axis : Fin d) (ps : List (EuclideanSpace ℝ (Fin d))) :
    (sortByCoord axis ps).length = ps.length :=
  (sortByCoord_perm axis ps).length_eq

/-- `sortByCoord` produces a list sorted non-decreasingly along coordinate `axis`. -/
theorem sortByCoord_pairwise {d : ℕ} (axis : Fin d) (ps : List (EuclideanSpace ℝ (Fin d))) :
    (sortByCoord axis ps).Pairwise (fun x y ↦ x axis ≤ y axis) := by
  rw [sortByCoord]
  have h := List.pairwise_mergeSort (l := ps) (le := fun x y ↦ decide (x axis ≤ y axis))
    (by
      intro a b c hab hbc
      simp only [decide_eq_true_eq] at hab hbc ⊢
      exact hab.trans hbc)
    (by
      intro a b
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact le_total (a axis) (b axis))
  exact h.imp fun hab ↦ of_decide_eq_true hab

/-- Membership in `sortByCoord` coincides with membership in `ps`. -/
theorem mem_sortByCoord {d : ℕ} {axis : Fin d} {ps : List (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d)} :
    p ∈ sortByCoord axis ps ↔ p ∈ ps :=
  (sortByCoord_perm axis ps).mem_iff

/-- Monotonicity of coordinates at indexed positions of `sortByCoord`. -/
theorem sortByCoord_getElem_le {d : ℕ} (axis : Fin d) (ps : List (EuclideanSpace ℝ (Fin d)))
    {i j : ℕ} (hi : i < (sortByCoord axis ps).length)
    (hj : j < (sortByCoord axis ps).length) (hij : i ≤ j) :
    (sortByCoord axis ps)[i] axis ≤ (sortByCoord axis ps)[j] axis := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp (sortByCoord_pairwise axis ps) i j hi hj hlt

/-- The median point of a nonempty list `ps` along coordinate `axis` (index `⌊n/2⌋` after sorting).
-/
noncomputable def medianPoint {d : ℕ} (axis : Fin d)
    (ps : List (EuclideanSpace ℝ (Fin d))) (hne : ps ≠ []) : EuclideanSpace ℝ (Fin d) :=
  (sortByCoord axis ps)[ps.length / 2]'(by
    rw [sortByCoord_length]
    exact Nat.div_lt_self (List.length_pos_of_ne_nil hne) (by omega))

/-- The median coordinate `M` of a nonempty point list along `axis` (Section 2.1). -/
noncomputable def medianCoord {d : ℕ} (axis : Fin d)
    (ps : List (EuclideanSpace ℝ (Fin d))) (hne : ps ≠ []) : ℝ :=
  medianPoint axis ps hne axis

/-- `medianPoint` belongs to the input point list `ps`. -/
theorem medianPoint_mem {d : ℕ} (axis : Fin d) (ps : List (EuclideanSpace ℝ (Fin d)))
    (hne : ps ≠ []) : medianPoint axis ps hne ∈ ps := by
  rw [← mem_sortByCoord (axis := axis), medianPoint]
  exact List.getElem_mem _

/-- Every point in the left half `(sortByCoord axis ps).take (ps.length / 2)` has `axis`-coordinate
at most `medianCoord axis ps hne` (Section 2.1). -/
theorem take_median_le {d : ℕ} (axis : Fin d) (ps : List (EuclideanSpace ℝ (Fin d)))
    (hne : ps ≠ []) {p : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ (sortByCoord axis ps).take (ps.length / 2)) :
    p axis ≤ medianCoord axis ps hne := by
  rw [List.mem_iff_getElem] at hp
  rcases hp with ⟨i, hi, rfl⟩
  rw [List.length_take, sortByCoord_length] at hi
  have hi' : i < (sortByCoord axis ps).length := by
    rw [sortByCoord_length]
    omega
  have hmid : ps.length / 2 < (sortByCoord axis ps).length := by
    rw [sortByCoord_length]
    exact Nat.div_lt_self (List.length_pos_of_ne_nil hne) (by omega)
  rw [List.getElem_take, medianCoord, medianPoint]
  exact sortByCoord_getElem_le axis ps hi' hmid (by omega)

/-- Every point in the right half `(sortByCoord axis ps).drop (ps.length / 2)` has
`axis`-coordinate at least `medianCoord axis ps hne` (Section 2.1). -/
theorem median_le_drop {d : ℕ} (axis : Fin d) (ps : List (EuclideanSpace ℝ (Fin d)))
    (hne : ps ≠ []) {p : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ (sortByCoord axis ps).drop (ps.length / 2)) :
    medianCoord axis ps hne ≤ p axis := by
  rw [List.mem_iff_getElem] at hp
  rcases hp with ⟨i, hi, rfl⟩
  rw [List.length_drop, sortByCoord_length] at hi
  have hidx : ps.length / 2 + i < (sortByCoord axis ps).length := by
    rw [sortByCoord_length]
    omega
  have hmid : ps.length / 2 < (sortByCoord axis ps).length := by
    rw [sortByCoord_length]
    exact Nat.div_lt_self (List.length_pos_of_ne_nil hne) (by omega)
  rw [List.getElem_drop, medianCoord, medianPoint]
  exact sortByCoord_getElem_le axis ps hmid hidx (by omega)

/-- Every point in `(sortByCoord axis ps).drop (ps.length / 2 + 1)` has `axis`-coordinate at
least `medianCoord axis ps hne`. -/
theorem median_le_drop_succ {d : ℕ} (axis : Fin d) (ps : List (EuclideanSpace ℝ (Fin d)))
    (hne : ps ≠ []) {p : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ (sortByCoord axis ps).drop (ps.length / 2 + 1)) :
    medianCoord axis ps hne ≤ p axis := by
  rw [List.mem_iff_getElem] at hp
  rcases hp with ⟨i, hi, rfl⟩
  rw [List.length_drop, sortByCoord_length] at hi
  have hidx : ps.length / 2 + 1 + i < (sortByCoord axis ps).length := by
    rw [sortByCoord_length]
    omega
  have hmid : ps.length / 2 < (sortByCoord axis ps).length := by
    rw [sortByCoord_length]
    exact Nat.div_lt_self (List.length_pos_of_ne_nil hne) (by omega)
  rw [List.getElem_drop, medianCoord, medianPoint]
  exact sortByCoord_getElem_le axis ps hmid hidx (by omega)

/-- At least 50% of points in `ps` have `axis`-coordinate `≤ medianCoord axis ps hne`
(Section 2.1). -/
theorem medianCoord_count_le_half {d : ℕ} (axis : Fin d)
    (ps : List (EuclideanSpace ℝ (Fin d))) (hne : ps ≠ []) :
    ps.length ≤ 2 * ps.countP (fun p ↦ decide (p axis ≤ medianCoord axis ps hne)) := by
  have hperm := sortByCoord_perm axis ps
  rw [← hperm.countP_eq]
  set s := sortByCoord axis ps
  set m := ps.length / 2
  have hs_len : s.length = ps.length := sortByCoord_length axis ps
  have hsplit : s.take (m + 1) ++ s.drop (m + 1) = s := List.take_append_drop (m + 1) s
  rw [← hsplit, List.countP_append]
  have hall :
      ∀ p ∈ s.take (m + 1), decide (p axis ≤ medianCoord axis ps hne) = true := by
    intro p hp
    rw [decide_eq_true_eq]
    rw [List.mem_iff_getElem] at hp
    rcases hp with ⟨i, hi, rfl⟩
    rw [List.length_take, hs_len] at hi
    have hi' : i < s.length := by omega
    have hm : m < s.length := by
      rw [hs_len]
      exact Nat.div_lt_self (List.length_pos_of_ne_nil hne) (by omega)
    rw [List.getElem_take, medianCoord, medianPoint]
    exact sortByCoord_getElem_le axis ps hi' hm (by omega)
  have hcnt :
      (s.take (m + 1)).countP (fun p ↦ decide (p axis ≤ medianCoord axis ps hne)) =
        (s.take (m + 1)).length :=
    List.countP_eq_length.mpr hall
  rw [hcnt, List.length_take, hs_len]
  omega

/-- At least 50% of points in `ps` have `axis`-coordinate `≥ medianCoord axis ps hne`
(Section 2.1). -/
theorem medianCoord_count_ge_half {d : ℕ} (axis : Fin d)
    (ps : List (EuclideanSpace ℝ (Fin d))) (hne : ps ≠ []) :
    ps.length ≤ 2 * ps.countP (fun p ↦ decide (medianCoord axis ps hne ≤ p axis)) := by
  have hperm := sortByCoord_perm axis ps
  rw [← hperm.countP_eq]
  set s := sortByCoord axis ps
  set m := ps.length / 2
  have hs_len : s.length = ps.length := sortByCoord_length axis ps
  have hsplit : s.take m ++ s.drop m = s := List.take_append_drop m s
  rw [← hsplit, List.countP_append]
  have hall :
      ∀ p ∈ s.drop m, decide (medianCoord axis ps hne ≤ p axis) = true := by
    intro p hp
    rw [decide_eq_true_eq]
    exact median_le_drop axis ps hne hp
  have hcnt :
      (s.drop m).countP (fun p ↦ decide (medianCoord axis ps hne ≤ p axis)) =
        (s.drop m).length :=
    List.countP_eq_length.mpr hall
  rw [hcnt, List.length_drop, hs_len]
  omega

/-- Balance of the median partition `PL = sorted.take (n/2)`, `PR = sorted.drop (n/2)`:
`|PL| ≤ |PR| ≤ |PL| + 1` (Section 2.1: `|PR| = |PL| ± 1`). -/
theorem median_partition_balanced {d : ℕ} (axis : Fin d)
    (ps : List (EuclideanSpace ℝ (Fin d))) :
    let pL := (sortByCoord axis ps).take (ps.length / 2)
    let pR := (sortByCoord axis ps).drop (ps.length / 2)
    pL.length ≤ pR.length ∧ pR.length ≤ pL.length + 1 := by
  simp only [List.length_take, List.length_drop, sortByCoord_length]
  omega

/-- Cyclic coordinate axis increment `(i + 1) mod d` (Section 2.1: replace `i` by `i + 1`, or `1`
if `i = d`). -/
def nextAxis {d : ℕ} (axis : Fin d) : Fin d :=
  ⟨(axis.val + 1) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt axis.isLt)⟩

/-! ### Recursive leaf-bucket k-d tree construction (Sections 2.1 and 2.3) -/

/-- Recursively builds a balanced leaf-bucket `KDTree` by cycling splitting axes and partitioning
at the coordinate median until each leaf bucket has at most `b` points (Sections 2.1 and 2.3). -/
noncomputable def buildKDTree {d : ℕ} (b : ℕ) (hb : 1 ≤ b) (axis : Fin d)
    (ps : List (EuclideanSpace ℝ (Fin d))) : KDTree d :=
  if hle : ps.length ≤ b then
    .leaf ps
  else
    let hne : ps ≠ [] := by
      intro h
      subst h
      simp at hle
    let s := sortByCoord axis ps
    let m := ps.length / 2
    let cut := medianCoord axis ps hne
    let pL := s.take m
    let pR := s.drop m
    .split axis cut
      (buildKDTree b hb (nextAxis axis) pL)
      (buildKDTree b hb (nextAxis axis) pR)
termination_by ps.length
decreasing_by
  · simp only [List.length_take, sortByCoord_length]
    omega
  · simp only [List.length_drop, sortByCoord_length]
    omega

/-- Height-balance predicate for a `KDTree`: at every split node, the left and right subtree
heights differ by at most `1` (Section 2.3: "Produce perfectly balanced tree"). -/
def KDTree.IsBalanced {d : ℕ} : KDTree d → Prop
  | .leaf _ => True
  | .split _ _ l r =>
      l.height ≤ r.height + 1 ∧ r.height ≤ l.height + 1 ∧ l.IsBalanced ∧ r.IsBalanced

/-- Every leaf `KDTree` is balanced. -/
@[simp]
theorem KDTree.isBalanced_leaf {d : ℕ} (bucket : List (EuclideanSpace ℝ (Fin d))) :
    (KDTree.leaf bucket).IsBalanced :=
  trivial

/-- Structural characterization of `KDTree.IsBalanced` at a split node. -/
theorem KDTree.isBalanced_split_iff {d : ℕ} {axis : Fin d} {cut : ℝ} {l r : KDTree d} :
    (KDTree.split axis cut l r).IsBalanced ↔
      l.height ≤ r.height + 1 ∧ r.height ≤ l.height + 1 ∧ l.IsBalanced ∧ r.IsBalanced :=
  Iff.rfl

/-- `buildKDTree` preserves the exact multiset of input points. -/
theorem buildKDTree_points_perm {d : ℕ} (b : ℕ) (hb : 1 ≤ b) :
    ∀ (ps : List (EuclideanSpace ℝ (Fin d))) (axis : Fin d),
      (buildKDTree b hb axis ps).points.Perm ps := by
  intro ps
  induction hlen : ps.length using Nat.strong_induction_on generalizing ps with
  | ind n ih =>
    intro axis
    rw [buildKDTree]
    split_ifs with hle
    · simp only [KDTree.points_leaf]
      exact List.Perm.refl _
    · simp only [KDTree.points_split]
      set s := sortByCoord axis ps
      set m := ps.length / 2
      have hLlen : (s.take m).length < n := by
        simp only [List.length_take, s, sortByCoord_length]
        omega
      have hRlen : (s.drop m).length < n := by
        simp only [List.length_drop, s, sortByCoord_length]
        omega
      have hL := ih (s.take m).length hLlen (s.take m) rfl (nextAxis axis)
      have hR := ih (s.drop m).length hRlen (s.drop m) rfl (nextAxis axis)
      have happ := hL.append hR
      rw [List.take_append_drop] at happ
      exact happ.trans (sortByCoord_perm axis ps)

/-- Every leaf bucket of `buildKDTree b hb axis ps` has size at most `b` (Section 2.3). -/
theorem buildKDTree_maxBucketSize_le {d : ℕ} (b : ℕ) (hb : 1 ≤ b) :
    ∀ (ps : List (EuclideanSpace ℝ (Fin d))) (axis : Fin d),
      (buildKDTree b hb axis ps).maxBucketSize ≤ b := by
  intro ps
  induction hlen : ps.length using Nat.strong_induction_on generalizing ps with
  | ind n ih =>
    intro axis
    rw [buildKDTree]
    split_ifs with hle
    · simpa only [KDTree.maxBucketSize_leaf] using hle
    · simp only [KDTree.maxBucketSize_split]
      set s := sortByCoord axis ps
      set m := ps.length / 2
      have hLlen : (s.take m).length < n := by
        simp only [List.length_take, s, sortByCoord_length]
        omega
      have hRlen : (s.drop m).length < n := by
        simp only [List.length_drop, s, sortByCoord_length]
        omega
      exact max_le
        (ih (s.take m).length hLlen (s.take m) rfl (nextAxis axis))
        (ih (s.drop m).length hRlen (s.drop m) rfl (nextAxis axis))

/-- `buildKDTree` satisfies the recursive bounding-box consistency invariant `BoundedBy B`
whenever every input point lies in `B` (Sections 2.3 and 3.3). -/
theorem buildKDTree_boundedBy {d : ℕ} (b : ℕ) (hb : 1 ≤ b) :
    ∀ (ps : List (EuclideanSpace ℝ (Fin d))) (axis : Fin d) (B : BoundingBox d),
      (∀ p ∈ ps, p ∈ B) → (buildKDTree b hb axis ps).BoundedBy B := by
  intro ps
  induction hlen : ps.length using Nat.strong_induction_on generalizing ps with
  | ind n ih =>
    intro axis B hB
    rw [buildKDTree]
    split_ifs with hle
    · exact KDTree.boundedBy_leaf_iff.mpr hB
    · have hne : ps ≠ [] := by
        intro h
        subst h
        simp at hle
      set s := sortByCoord axis ps
      set m := ps.length / 2
      set cut := medianCoord axis ps hne
      have hmed_mem : medianPoint axis ps hne ∈ B := hB _ (medianPoint_mem axis ps hne)
      have hlo : B.lo axis ≤ cut := BoundingBox.lo_le_of_mem hmed_mem axis
      have hhi : cut ≤ B.hi axis := BoundingBox.le_hi_of_mem hmed_mem axis
      have hLlen : (s.take m).length < n := by
        simp only [List.length_take, s, sortByCoord_length]
        omega
      have hRlen : (s.drop m).length < n := by
        simp only [List.length_drop, s, sortByCoord_length]
        omega
      rw [KDTree.boundedBy_split_iff]
      refine ⟨hlo, hhi, ?_, ?_⟩
      · refine ih (s.take m).length hLlen (s.take m) rfl (nextAxis axis)
          (B.splitLeft axis cut hlo hhi) fun p hp ↦ ?_
        have hp_in_ps : p ∈ ps := (mem_sortByCoord (axis := axis)).mp (List.mem_of_mem_take hp)
        exact BoundingBox.mem_splitLeft_of_mem (hB p hp_in_ps) (take_median_le axis ps hne hp)
      · refine ih (s.drop m).length hRlen (s.drop m) rfl (nextAxis axis)
          (B.splitRight axis cut hlo hhi) fun p hp ↦ ?_
        have hp_in_ps : p ∈ ps := (mem_sortByCoord (axis := axis)).mp (List.mem_of_mem_drop hp)
        exact BoundingBox.mem_splitRight_of_mem (hB p hp_in_ps) (median_le_drop axis ps hne hp)

/-- `buildKDTree` satisfies `BoundedBy (BoundingBox.ofPoints ps hne)` for any nonempty point list.
-/
theorem buildKDTree_boundedBy_ofPoints {d : ℕ} (b : ℕ) (hb : 1 ≤ b) (axis : Fin d)
    (ps : List (EuclideanSpace ℝ (Fin d))) (hne : ps ≠ []) :
    (buildKDTree b hb axis ps).BoundedBy (BoundingBox.ofPoints ps hne) :=
  buildKDTree_boundedBy b hb ps axis (BoundingBox.ofPoints ps hne) fun _ hp ↦
    BoundingBox.mem_ofPoints hne hp

/-- `buildKDTree` always satisfies the axis-aligned hyperplane partitioning invariant `IsValid`
(Sections 2.1 and 2.3). -/
theorem buildKDTree_isValid {d : ℕ} (b : ℕ) (hb : 1 ≤ b) (axis : Fin d)
    (ps : List (EuclideanSpace ℝ (Fin d))) :
    (buildKDTree b hb axis ps).IsValid := by
  by_cases hne : ps = []
  · subst hne
    rw [buildKDTree]
    split_ifs with hle
    · exact KDTree.isValid_leaf []
    · simp at hle
  · exact KDTree.isValid_of_boundedBy (buildKDTree_boundedBy_ofPoints b hb axis ps hne)

/-- Length and nonemptiness facts for the two median halves when `2 ≤ ps.length`. -/
private theorem median_halves_spec {d : ℕ} (axis : Fin d)
    (ps : List (EuclideanSpace ℝ (Fin d))) (h2 : 2 ≤ ps.length) :
    ((sortByCoord axis ps).take (ps.length / 2)).length = ps.length / 2 ∧
    ((sortByCoord axis ps).drop (ps.length / 2)).length = ps.length - ps.length / 2 ∧
    (sortByCoord axis ps).take (ps.length / 2) ≠ [] ∧
    (sortByCoord axis ps).drop (ps.length / 2) ≠ [] ∧
    ((sortByCoord axis ps).take (ps.length / 2)).length < ps.length ∧
    ((sortByCoord axis ps).drop (ps.length / 2)).length < ps.length := by
  have hLlen : ((sortByCoord axis ps).take (ps.length / 2)).length = ps.length / 2 := by
    rw [List.length_take, sortByCoord_length]
    omega
  have hRlen : ((sortByCoord axis ps).drop (ps.length / 2)).length = ps.length - ps.length / 2 := by
    rw [List.length_drop, sortByCoord_length]
  have hLne : (sortByCoord axis ps).take (ps.length / 2) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [hLlen, List.length_nil] at this
    omega
  have hRne : (sortByCoord axis ps).drop (ps.length / 2) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [hRlen, List.length_nil] at this
    omega
  exact ⟨hLlen, hRlen, hLne, hRne, by omega, by omega⟩

/-- Structural induction principle for `buildKDTree` on nonempty point lists. -/
private theorem buildKDTree_ind_nonempty {d : ℕ} (b : ℕ) (hb : 1 ≤ b)
    (P : Fin d → List (EuclideanSpace ℝ (Fin d)) → KDTree d → Prop)
    (hleaf : ∀ axis ps, ps ≠ [] → ps.length ≤ b → P axis ps (.leaf ps))
    (hsplit : ∀ axis ps (hne : ps ≠ []), b < ps.length →
      P (nextAxis axis) ((sortByCoord axis ps).take (ps.length / 2))
        (buildKDTree b hb (nextAxis axis) ((sortByCoord axis ps).take (ps.length / 2))) →
      P (nextAxis axis) ((sortByCoord axis ps).drop (ps.length / 2))
        (buildKDTree b hb (nextAxis axis) ((sortByCoord axis ps).drop (ps.length / 2))) →
      P axis ps (.split axis (medianCoord axis ps hne)
        (buildKDTree b hb (nextAxis axis) ((sortByCoord axis ps).take (ps.length / 2)))
        (buildKDTree b hb (nextAxis axis) ((sortByCoord axis ps).drop (ps.length / 2))))) :
    ∀ (ps : List (EuclideanSpace ℝ (Fin d))) (_hne : ps ≠ []) (axis : Fin d),
      P axis ps (buildKDTree b hb axis ps) := by
  intro ps
  induction hlen : ps.length using Nat.strong_induction_on generalizing ps with
  | ind n ih =>
    intro hne axis
    rw [buildKDTree]
    split_ifs with hle
    · exact hleaf axis ps hne hle
    · rcases median_halves_spec axis ps (by omega) with ⟨_, _, hLne, hRne, hLlt, hRlt⟩
      exact hsplit axis ps hne (by omega)
        (ih _ (hlen ▸ hLlt) _ rfl hLne (nextAxis axis))
        (ih _ (hlen ▸ hRlt) _ rfl hRne (nextAxis axis))

/-- With unit leaf capacity (`b = 1`), `buildKDTree` produces exactly `ps.length` leaves (one
point per leaf cell, Sections 2.1 and 2.3). -/
theorem buildKDTree_leafCount_one {d : ℕ}
    (ps : List (EuclideanSpace ℝ (Fin d))) (hne : ps ≠ []) (axis : Fin d) :
    (buildKDTree 1 le_rfl axis ps).leafCount = ps.length := by
  refine buildKDTree_ind_nonempty 1 le_rfl (fun _ l t ↦ t.leafCount = l.length) ?_ ?_ ps hne axis
  · intro _ l hlne hle
    rw [KDTree.leafCount_leaf]
    have hpos := List.length_pos_of_ne_nil hlne
    omega
  · intro ax l _ hgt ihL ihR
    rw [KDTree.leafCount_split, ihL, ihR]
    rcases median_halves_spec ax l (by omega) with ⟨hLlen, hRlen, _, _, _, _⟩
    rw [hLlen, hRlen]
    omega

/-- Exact linear space (Section 1): with unit leaf capacity on `n ≥ 1` points, `buildKDTree` has
exactly `2 * n - 1` total nodes. -/
theorem buildKDTree_nodeCount_one {d : ℕ} (axis : Fin d)
    (ps : List (EuclideanSpace ℝ (Fin d))) (hne : ps ≠ []) :
    (buildKDTree 1 le_rfl axis ps).nodeCount = 2 * ps.length - 1 := by
  rw [KDTree.nodeCount_eq_two_mul_leafCount_sub_one, buildKDTree_leafCount_one ps hne axis]

/-- Linear-space upper bound for any bucket capacity `b ≥ 1`: `nodeCount ≤ 2 * ps.length - 1`. -/
theorem buildKDTree_nodeCount_le {d : ℕ} (b : ℕ) (hb : 1 ≤ b)
    (ps : List (EuclideanSpace ℝ (Fin d))) (hne : ps ≠ []) (axis : Fin d) :
    (buildKDTree b hb axis ps).nodeCount ≤ 2 * ps.length - 1 := by
  refine buildKDTree_ind_nonempty b hb (fun _ l t ↦ t.nodeCount ≤ 2 * l.length - 1)
    ?_ ?_ ps hne axis
  · intro _ l hlne _
    rw [KDTree.nodeCount_leaf]
    have hpos := List.length_pos_of_ne_nil hlne
    omega
  · intro ax l _ hgt ihL ihR
    rw [KDTree.nodeCount_split]
    rcases median_halves_spec ax l (by omega) with ⟨hLlen, hRlen, _, _, _, _⟩
    rw [hLlen] at ihL
    rw [hRlen] at ihR
    omega

/-- Exact logarithmic height (Section 2.3): with unit leaf capacity on `n ≥ 1` points,
`buildKDTree` stops after exactly `⌈log₂ n⌉ = Nat.clog 2 n` partitioning levels. -/
theorem buildKDTree_height_one {d : ℕ}
    (ps : List (EuclideanSpace ℝ (Fin d))) (hne : ps ≠ []) (axis : Fin d) :
    (buildKDTree 1 le_rfl axis ps).height = Nat.clog 2 ps.length := by
  refine buildKDTree_ind_nonempty 1 le_rfl (fun _ l t ↦ t.height = Nat.clog 2 l.length)
    ?_ ?_ ps hne axis
  · intro _ l hlne hle
    rw [KDTree.height_leaf]
    have hpos := List.length_pos_of_ne_nil hlne
    have h1 : l.length = 1 := by omega
    rw [h1, Nat.clog_one_right]
  · intro ax l _ hgt ihL ihR
    rw [KDTree.height_split, ihL, ihR]
    rcases median_halves_spec ax l (by omega) with ⟨hLlen, hRlen, _, _, _, _⟩
    rw [hLlen, hRlen]
    have hmono : Nat.clog 2 (l.length / 2) ≤ Nat.clog 2 (l.length - l.length / 2) :=
      Nat.clog_mono_right 2 (by omega)
    rw [max_eq_right hmono, Nat.clog_of_one_lt (by omega) hgt]
    have hdiv : (l.length + 2 - 1) / 2 = l.length - l.length / 2 := by omega
    rw [hdiv]
    omega

/-- Logarithmic height upper bound for any bucket capacity `b ≥ 1`:
`height ≤ Nat.clog 2 ps.length`. -/
theorem buildKDTree_height_le_clog {d : ℕ} (b : ℕ) (hb : 1 ≤ b)
    (ps : List (EuclideanSpace ℝ (Fin d))) (hne : ps ≠ []) (axis : Fin d) :
    (buildKDTree b hb axis ps).height ≤ Nat.clog 2 ps.length := by
  refine buildKDTree_ind_nonempty b hb (fun _ l t ↦ t.height ≤ Nat.clog 2 l.length)
    ?_ ?_ ps hne axis
  · intro _ _ _ _
    rw [KDTree.height_leaf]
    exact Nat.zero_le _
  · intro ax l _ hgt ihL ihR
    rw [KDTree.height_split]
    rcases median_halves_spec ax l (by omega) with ⟨hLlen, hRlen, _, _, _, _⟩
    rw [hLlen] at ihL
    rw [hRlen] at ihR
    have hmono : Nat.clog 2 (l.length / 2) ≤ Nat.clog 2 (l.length - l.length / 2) :=
      Nat.clog_mono_right 2 (by omega)
    have hmax : max (buildKDTree b hb (nextAxis ax)
          ((sortByCoord ax l).take (l.length / 2))).height
        (buildKDTree b hb (nextAxis ax)
          ((sortByCoord ax l).drop (l.length / 2))).height ≤
        Nat.clog 2 (l.length - l.length / 2) :=
      max_le (ihL.trans hmono) ihR
    rw [Nat.clog_of_one_lt (by omega) (by omega : 1 < l.length)]
    have hdiv : (l.length + 2 - 1) / 2 = l.length - l.length / 2 := by omega
    rw [hdiv]
    omega

/-- With unit leaf capacity, `buildKDTree` produces a height-balanced tree (Section 2.3). -/
theorem buildKDTree_isBalanced_one {d : ℕ}
    (ps : List (EuclideanSpace ℝ (Fin d))) (axis : Fin d) :
    (buildKDTree 1 le_rfl axis ps).IsBalanced := by
  by_cases hne : ps = []
  · subst hne
    rw [buildKDTree]
    simp
  · refine buildKDTree_ind_nonempty 1 le_rfl (fun _ _ t ↦ t.IsBalanced) ?_ ?_ ps hne axis
    · intro _ l _ _
      exact KDTree.isBalanced_leaf l
    · intro ax l _ hgt ihL ihR
      rw [KDTree.isBalanced_split_iff]
      rcases median_halves_spec ax l (by omega) with ⟨hLlen, hRlen, hLne, hRne, _, _⟩
      have hLh := buildKDTree_height_one _ hLne (nextAxis ax)
      have hRh := buildKDTree_height_one _ hRne (nextAxis ax)
      rw [hLh, hRh, hLlen, hRlen]
      have hle_clog : Nat.clog 2 (l.length / 2) ≤ Nat.clog 2 (l.length - l.length / 2) :=
        Nat.clog_mono_right 2 (by omega)
      have hbound : Nat.clog 2 (l.length - l.length / 2) ≤ Nat.clog 2 (l.length / 2) + 1 := by
        rw [Nat.clog_le_iff_le_pow (by omega)]
        have hpow : l.length / 2 ≤ 2 ^ Nat.clog 2 (l.length / 2) :=
          Nat.le_pow_clog (by omega) (l.length / 2)
        have h2pow : 2 ^ (Nat.clog 2 (l.length / 2) + 1) =
            2 * 2 ^ Nat.clog 2 (l.length / 2) := by
          rw [Nat.pow_succ, mul_comm]
        omega
      exact ⟨by omega, hbound, ihL, ihR⟩

/-! ### Recursive point-per-node k-d tree construction (Section 3.2) -/

/-- Recursively builds a balanced point-per-node `KDNodeTree` storing the median point at each
internal node and cycling splitting axes across levels (Section 3.2). -/
noncomputable def buildKDNodeTree {d : ℕ} (axis : Fin d)
    (ps : List (EuclideanSpace ℝ (Fin d))) : KDNodeTree d :=
  if hne : ps = [] then
    .empty
  else
    let s := sortByCoord axis ps
    let m := ps.length / 2
    let pt := medianPoint axis ps hne
    let pL := s.take m
    let pR := s.drop (m + 1)
    .node pt axis
      (buildKDNodeTree (nextAxis axis) pL)
      (buildKDNodeTree (nextAxis axis) pR)
termination_by ps.length
decreasing_by
  · simp only [List.length_take, sortByCoord_length]
    have hpos := List.length_pos_of_ne_nil hne
    omega
  · simp only [List.length_drop, sortByCoord_length]
    have hpos := List.length_pos_of_ne_nil hne
    omega

/-- `buildKDNodeTree` preserves the exact multiset of input points. -/
theorem buildKDNodeTree_points_perm {d : ℕ} :
    ∀ (ps : List (EuclideanSpace ℝ (Fin d))) (axis : Fin d),
      (buildKDNodeTree axis ps).points.Perm ps := by
  intro ps
  induction hlen : ps.length using Nat.strong_induction_on generalizing ps with
  | ind n ih =>
    intro axis
    rw [buildKDNodeTree]
    split_ifs with hne
    · subst hne
      simp only [KDNodeTree.points_empty]
      exact List.Perm.refl []
    · simp only [KDNodeTree.points_node]
      set s := sortByCoord axis ps
      set m := ps.length / 2
      have hpos := List.length_pos_of_ne_nil hne
      have hm : m < s.length := by
        rw [sortByCoord_length]
        omega
      have hL := ih (s.take m).length (by
        rw [List.length_take, sortByCoord_length]; omega) (s.take m) rfl (nextAxis axis)
      have hR := ih (s.drop (m + 1)).length (by
        rw [List.length_drop, sortByCoord_length]; omega) (s.drop (m + 1)) rfl (nextAxis axis)
      have hsplit : s.take m ++ (s[m]'hm :: s.drop (m + 1)) = s := by
        rw [← List.drop_eq_getElem_cons hm, List.take_append_drop]
      have hperm1 :
          (s[m]'hm :: ((buildKDNodeTree (nextAxis axis) (s.take m)).points ++
            (buildKDNodeTree (nextAxis axis) (s.drop (m + 1))).points)).Perm
          (s[m]'hm :: (s.take m ++ s.drop (m + 1))) :=
        (hL.append hR).cons _
      have hperm2 : (s[m]'hm :: (s.take m ++ s.drop (m + 1))).Perm s := by
        conv_rhs => rw [← hsplit]
        exact List.perm_middle.symm
      exact (hperm1.trans hperm2).trans (sortByCoord_perm axis ps)

/-- `buildKDNodeTree` satisfies the axis-aligned splitting invariant `KDNodeTree.IsValid`
(Section 3.2). -/
theorem buildKDNodeTree_isValid {d : ℕ} :
    ∀ (ps : List (EuclideanSpace ℝ (Fin d))) (axis : Fin d),
      (buildKDNodeTree axis ps).IsValid := by
  intro ps
  induction hlen : ps.length using Nat.strong_induction_on generalizing ps with
  | ind n ih =>
    intro axis
    rw [buildKDNodeTree]
    split_ifs with hne
    · exact KDNodeTree.isValid_empty
    · rw [KDNodeTree.isValid_node_iff]
      set s := sortByCoord axis ps
      set m := ps.length / 2
      have hpos := List.length_pos_of_ne_nil hne
      have hLperm := buildKDNodeTree_points_perm (s.take m) (nextAxis axis)
      have hRperm := buildKDNodeTree_points_perm (s.drop (m + 1)) (nextAxis axis)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x hx
        exact take_median_le axis ps hne (hLperm.subset hx)
      · intro x hx
        exact median_le_drop_succ axis ps hne (hRperm.subset hx)
      · exact ih (s.take m).length (by
          rw [List.length_take, sortByCoord_length]; omega) (s.take m) rfl (nextAxis axis)
      · exact ih (s.drop (m + 1)).length (by
          rw [List.length_drop, sortByCoord_length]; omega) (s.drop (m + 1)) rfl (nextAxis axis)

/-- Exact linear space for `buildKDNodeTree`: number of tree nodes equals `ps.length`. -/
theorem buildKDNodeTree_size {d : ℕ} (axis : Fin d) (ps : List (EuclideanSpace ℝ (Fin d))) :
    (buildKDNodeTree axis ps).size = ps.length := by
  rw [KDNodeTree.size_eq_points_length, (buildKDNodeTree_points_perm ps axis).length_eq]

/-- Exact logarithmic height for `buildKDNodeTree` on `n ≥ 1` points:
`height = ⌊log₂ n⌋ + 1`. -/
theorem buildKDNodeTree_height {d : ℕ} :
    ∀ (ps : List (EuclideanSpace ℝ (Fin d))) (_hne : ps ≠ []) (axis : Fin d),
      (buildKDNodeTree axis ps).height = Nat.log 2 ps.length + 1 := by
  intro ps
  induction hlen : ps.length using Nat.strong_induction_on generalizing ps with
  | ind n ih =>
    intro hne axis
    rw [buildKDNodeTree]
    split_ifs with hnil
    · exact (hne hnil).elim
    · rw [KDNodeTree.height_node]
      set s := sortByCoord axis ps
      set m := ps.length / 2
      have hpos := List.length_pos_of_ne_nil hne
      have hLlen : (s.take m).length = m := by
        rw [List.length_take, sortByCoord_length]
        omega
      have hRlen : (s.drop (m + 1)).length = ps.length - (m + 1) := by
        rw [List.length_drop, sortByCoord_length]
      by_cases h1 : ps.length = 1
      · have hLnil : s.take m = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hRnil : s.drop (m + 1) = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hLempty : buildKDNodeTree (nextAxis axis) [] = .empty := by
          rw [buildKDNodeTree]
          simp
        rw [hLnil, hRnil, hLempty, KDNodeTree.height_empty, max_self, ← hlen, h1,
          Nat.log_one_right]
      · have h2 : 2 ≤ ps.length := by omega
        have hLne : s.take m ≠ [] := by
          intro h
          have := congrArg List.length h
          simp only [hLlen, List.length_nil] at this
          omega
        have hL := ih (s.take m).length (by omega) (s.take m) rfl hLne (nextAxis axis)
        rw [hL, hLlen]
        have hR_le : (buildKDNodeTree (nextAxis axis) (s.drop (m + 1))).height ≤
            Nat.log 2 m + 1 := by
          by_cases hRnil : s.drop (m + 1) = []
          · have hRempty : buildKDNodeTree (nextAxis axis) [] = .empty := by
              rw [buildKDNodeTree]
              simp
            rw [hRnil, hRempty, KDNodeTree.height_empty]
            exact Nat.zero_le _
          · have hR := ih (s.drop (m + 1)).length (by omega) (s.drop (m + 1)) rfl hRnil
              (nextAxis axis)
            rw [hR, hRlen]
            have hmono : Nat.log 2 (ps.length - (m + 1)) ≤ Nat.log 2 m :=
              Nat.log_mono_right (by omega)
            omega
        rw [max_eq_left hR_le, ← hlen, Nat.log_of_one_lt_of_le (by omega) h2]
        change 1 + (Nat.log 2 (ps.length / 2) + 1) = Nat.log 2 (ps.length / 2) + 1 + 1
        omega

end Papers.arxiv_1303_1951
