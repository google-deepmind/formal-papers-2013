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

import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Brute-Force $k$-Nearest Neighbour Algorithm and Exact / Approximate $k$-NN Specifications

Formalization of the brute-force $k$-NN algorithm (Sections 2.1 and 3.1) and the canonical exact
and $(1 + \varepsilon)$-approximate $k$-NN output specifications (Section 3.3) for Dr. Mohammed
Otair, *"Approximate k-nearest neighbour based spatial clustering using k-d tree"*
(`arXiv:1303.1951`).

## Main definitions

- `Papers.arxiv_1303_1951.sortedByDist`: sorts reference points by non-decreasing squared
  Euclidean distance to a query point `q`.
- `Papers.arxiv_1303_1951.bruteForceKNN`: computes all squared distances, sorts, and returns the
  `k` closest reference points (Section 3.1, Steps 1–3).
- `Papers.arxiv_1303_1951.bruteForce1NN`: returns the closest reference point when nonempty.
- `Papers.arxiv_1303_1951.IsExactKNN`: exact $k$-nearest neighbour specification.
- `Papers.arxiv_1303_1951.IsApproxKNN`: $(1 + \varepsilon)$-approximate $k$-nearest neighbour
  specification (Section 3.3).
- `Papers.arxiv_1303_1951.bruteForceDistEvaluations`: distance-evaluation count for batch
  brute-force $k$-NN across `qs.length` queries against `ps.length` reference points (Section 3.1,
  Step 5).

## Main results

- `sortedByDist_map_dist_perm`: sorted distance profile depends only on the multiset of reference
  points.
- `dist_sortedByDist_le_of_subperm`: rank monotonicity for any sorted sub-multiset of `ps`.
- `isExactKNN_iff_isApproxKNN_zero`: `IsApproxKNN 0` coincides identically with `IsExactKNN`.
- `isExactKNN_iff_partition`: exact $k$-NN equals selecting `min k n` sorted points whose distances
  do not exceed any remaining point in `ps`.
- `bruteForceKNN_isExactKNN` and `bruteForce1NN_optimal`: exactness of brute-force $k$-NN and
  1-NN (Section 3.1).
-/

public section

namespace Papers.arxiv_1303_1951

/-! ### Distance-sorted reference list -/

/-- Sorts a reference point list `ps` in non-decreasing order of squared Euclidean distance to
query point `q` (Section 3.1, Steps 1–2; Section 3.2, Step 4). -/
noncomputable def sortedByDist {d : ℕ} (q : EuclideanSpace ℝ (Fin d))
    (ps : List (EuclideanSpace ℝ (Fin d))) : List (EuclideanSpace ℝ (Fin d)) :=
  ps.mergeSort (fun x y ↦ decide (sqDist q x ≤ sqDist q y))

/-- `sortedByDist` preserves the reference point multiset. -/
theorem sortedByDist_perm {d : ℕ} (q : EuclideanSpace ℝ (Fin d))
    (ps : List (EuclideanSpace ℝ (Fin d))) :
    (sortedByDist q ps).Perm ps := by
  rw [sortedByDist]
  exact List.mergeSort_perm ps _

/-- `sortedByDist` preserves list length. -/
@[simp]
theorem sortedByDist_length {d : ℕ} (q : EuclideanSpace ℝ (Fin d))
    (ps : List (EuclideanSpace ℝ (Fin d))) :
    (sortedByDist q ps).length = ps.length :=
  (sortedByDist_perm q ps).length_eq

/-- `sortedByDist` is sorted in non-decreasing order of Euclidean distance to `q`. -/
theorem sortedByDist_pairwise {d : ℕ} (q : EuclideanSpace ℝ (Fin d))
    (ps : List (EuclideanSpace ℝ (Fin d))) :
    (sortedByDist q ps).Pairwise (fun x y ↦ dist q x ≤ dist q y) := by
  rw [sortedByDist]
  have h := List.pairwise_mergeSort (l := ps) (le := fun x y ↦ decide (sqDist q x ≤ sqDist q y))
    (by
      intro a b c hab hbc
      simp only [decide_eq_true_eq] at hab hbc ⊢
      exact hab.trans hbc)
    (by
      intro a b
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact le_total (sqDist q a) (sqDist q b))
  exact h.imp fun hab ↦ (sqDist_le_iff_dist_le q _ _).mp (of_decide_eq_true hab)

/-- Permuting the reference point list leaves the sorted sequence of distances to `q` unchanged. -/
theorem sortedByDist_map_dist_perm {d : ℕ} (q : EuclideanSpace ℝ (Fin d))
    {ps₁ ps₂ : List (EuclideanSpace ℝ (Fin d))} (hperm : ps₁.Perm ps₂) :
    (sortedByDist q ps₁).map (dist q) = (sortedByDist q ps₂).map (dist q) := by
  have hp : ((sortedByDist q ps₁).map (dist q)).Perm ((sortedByDist q ps₂).map (dist q)) :=
    ((sortedByDist_perm q ps₁).trans (hperm.trans (sortedByDist_perm q ps₂).symm)).map (dist q)
  have hs₁ : ((sortedByDist q ps₁).map (dist q)).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr (sortedByDist_pairwise q ps₁)
  have hs₂ : ((sortedByDist q ps₂).map (dist q)).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr (sortedByDist_pairwise q ps₂)
  exact hp.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) hs₁ hs₂

/-- Indexing invariance of the `j`-th smallest distance under permutations of `ps`. -/
theorem dist_sortedByDist_getElem_perm {d : ℕ} (q : EuclideanSpace ℝ (Fin d))
    {ps₁ ps₂ : List (EuclideanSpace ℝ (Fin d))} (hperm : ps₁.Perm ps₂)
    {j : ℕ} (hj₁ : j < (sortedByDist q ps₁).length)
    (hj₂ : j < (sortedByDist q ps₂).length) :
    dist q (sortedByDist q ps₁)[j] = dist q (sortedByDist q ps₂)[j] := by
  have heq := sortedByDist_map_dist_perm q hperm
  have hget : ((sortedByDist q ps₁).map (dist q))[j]'(by simpa using hj₁) =
      ((sortedByDist q ps₂).map (dist q))[j]'(by simpa using hj₂) := by
    simp [heq]
  simpa only [List.getElem_map] using hget

/-- Rank-monotonicity helper: for any sublist `List.Sublist a b` of a sorted real list `b`,
`b[j] ≤ a[j]`. -/
private theorem getElem_le_of_sublist_pairwise :
    ∀ {a b : List ℝ}, List.Sublist a b → b.Pairwise (· ≤ ·) →
      ∀ (j : ℕ) (hja : j < a.length) (hjb : j < b.length), b[j] ≤ a[j]
  | [], _, _, _, _, hja, _ => by simp at hja
  | _ :: _, [], hsub, _, _, _, _ => by cases hsub
  | x :: xs, y :: ys, hsub, hpw, j, hja, hjb => by
      rw [List.pairwise_cons] at hpw
      cases hsub with
      | cons _ hsub' =>
        have hlen : (x :: xs).length ≤ ys.length := hsub'.length_le
        simp only [List.length_cons] at hlen hja hjb
        cases j with
        | zero =>
          have hx_mem : x ∈ ys := hsub'.subset List.mem_cons_self
          exact hpw.1 x hx_mem
        | succ k =>
          have hk1 : k + 1 < ys.length := by omega
          have hk : k < ys.length := by omega
          have h1 : ys[k]'hk ≤ xs[k]'(by omega) := by
            have hrec := getElem_le_of_sublist_pairwise hsub' hpw.2 (k + 1)
              (by simp; omega) hk1
            have hstep : ys[k]'hk ≤ ys[k + 1]'hk1 :=
              List.pairwise_iff_getElem.mp hpw.2 k (k + 1) hk hk1 (by omega)
            exact hstep.trans hrec
          simpa only [List.getElem_cons_succ] using h1
      | cons_cons _ hsub' =>
        cases j with
        | zero => exact le_rfl
        | succ k =>
          simpa only [List.getElem_cons_succ] using
            getElem_le_of_sublist_pairwise hsub' hpw.2 k (by simp at hja; omega)
              (by simp at hjb; omega)

/-- Rank monotonicity: for any distance-sorted sub-multiset `res.Subperm ps`, the `j`-th smallest
distance in `ps` is at most the `j`-th distance in `res`. -/
theorem dist_sortedByDist_le_of_subperm {d : ℕ} (q : EuclideanSpace ℝ (Fin d))
    {ps res : List (EuclideanSpace ℝ (Fin d))}
    (hsub : res.Subperm ps)
    (hpw : res.Pairwise (fun x y ↦ dist q x ≤ dist q y))
    {j : ℕ} (hj : j < res.length) (hjs : j < (sortedByDist q ps).length) :
    dist q (sortedByDist q ps)[j] ≤ dist q res[j] := by
  have hsub' : (res.map (dist q)).Subperm ((sortedByDist q ps).map (dist q)) := by
    rcases List.subperm_iff.mp (hsub.trans (sortedByDist_perm q ps).symm.subperm) with
      ⟨l, hlp, hsubl⟩
    exact List.subperm_iff.mpr ⟨l.map (dist q), hlp.map (dist q), hsubl.map (dist q)⟩
  have hsorted₁ : (res.map (dist q)).SortedLE :=
    List.sortedLE_iff_pairwise.mpr (List.pairwise_map.mpr hpw)
  have hsorted₂ : ((sortedByDist q ps).map (dist q)).SortedLE :=
    List.sortedLE_iff_pairwise.mpr (List.pairwise_map.mpr (sortedByDist_pairwise q ps))
  have hsublist : List.Sublist (res.map (dist q)) ((sortedByDist q ps).map (dist q)) :=
    List.sublist_of_subperm_of_sortedLE hsub' hsorted₁ hsorted₂
  have hpw₂ : ((sortedByDist q ps).map (dist q)).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr (sortedByDist_pairwise q ps)
  have hget := getElem_le_of_sublist_pairwise hsublist hpw₂ j (by simpa using hj)
    (by simpa using hjs)
  simpa only [List.getElem_map] using hget

/-! ### Exact and $(1 + \varepsilon)$-approximate $k$-NN specifications -/

/-- Exact $k$-nearest neighbour specification (Sections 2.1 and 3.1): `res` is a distance-sorted
sub-multiset of `ps` of length `min k ps.length` achieving the exact `min k ps.length` smallest
distances to `q`. -/
def IsExactKNN {d : ℕ} (q : EuclideanSpace ℝ (Fin d))
    (ps res : List (EuclideanSpace ℝ (Fin d))) (k : ℕ) : Prop :=
  res.length = min k ps.length ∧
  res.Subperm ps ∧
  res.Pairwise (fun x y ↦ dist q x ≤ dist q y) ∧
  ∀ (j : ℕ) (hj : j < res.length) (hjs : j < (sortedByDist q ps).length),
    dist q res[j] = dist q (sortedByDist q ps)[j]

/-- $(1 + \varepsilon)$-approximate $k$-nearest neighbour specification (Section 3.3): `res` is a
distance-sorted sub-multiset of `ps` of length `min k ps.length` whose `j`-th neighbor is within
factor `1 + ε` of the true `j`-th nearest neighbor distance in `ps`. -/
def IsApproxKNN {d : ℕ} (ε : ℝ) (q : EuclideanSpace ℝ (Fin d))
    (ps res : List (EuclideanSpace ℝ (Fin d))) (k : ℕ) : Prop :=
  res.length = min k ps.length ∧
  res.Subperm ps ∧
  res.Pairwise (fun x y ↦ dist q x ≤ dist q y) ∧
  ∀ (j : ℕ) (hj : j < res.length) (hjs : j < (sortedByDist q ps).length),
    dist q res[j] ≤ (1 + ε) * dist q (sortedByDist q ps)[j]

/-- Unpacking characterization of `IsExactKNN`. -/
theorem isExactKNN_iff {d : ℕ} {q : EuclideanSpace ℝ (Fin d)}
    {ps res : List (EuclideanSpace ℝ (Fin d))} {k : ℕ} :
    IsExactKNN q ps res k ↔
      res.length = min k ps.length ∧
      res.Subperm ps ∧
      res.Pairwise (fun x y ↦ dist q x ≤ dist q y) ∧
      ∀ (j : ℕ) (hj : j < res.length) (hjs : j < (sortedByDist q ps).length),
        dist q res[j] = dist q (sortedByDist q ps)[j] :=
  Iff.rfl

/-- Unpacking characterization of `IsApproxKNN`. -/
theorem isApproxKNN_iff {d : ℕ} {ε : ℝ} {q : EuclideanSpace ℝ (Fin d)}
    {ps res : List (EuclideanSpace ℝ (Fin d))} {k : ℕ} :
    IsApproxKNN ε q ps res k ↔
      res.length = min k ps.length ∧
      res.Subperm ps ∧
      res.Pairwise (fun x y ↦ dist q x ≤ dist q y) ∧
      ∀ (j : ℕ) (hj : j < res.length) (hjs : j < (sortedByDist q ps).length),
        dist q res[j] ≤ (1 + ε) * dist q (sortedByDist q ps)[j] :=
  Iff.rfl

/-- `IsExactKNN` is invariant under permutations of the reference dataset `ps`. -/
theorem IsExactKNN.of_perm {d : ℕ} {q : EuclideanSpace ℝ (Fin d)}
    {ps₁ ps₂ res : List (EuclideanSpace ℝ (Fin d))} {k : ℕ}
    (h : IsExactKNN q ps₁ res k) (hperm : ps₁.Perm ps₂) :
    IsExactKNN q ps₂ res k := by
  rcases h with ⟨hlen, hsub, hpw, hdist⟩
  refine ⟨?_, hsub.trans hperm.subperm, hpw, ?_⟩
  · rw [hlen, hperm.length_eq]
  · intro j hj hjs₂
    have hjs₁ : j < (sortedByDist q ps₁).length := by
      rw [sortedByDist_length, hperm.length_eq, ← sortedByDist_length q ps₂]
      exact hjs₂
    rw [hdist j hj hjs₁]
    exact dist_sortedByDist_getElem_perm q hperm hjs₁ hjs₂

/-- `IsApproxKNN` is invariant under permutations of the reference dataset `ps`. -/
theorem IsApproxKNN.of_perm {d : ℕ} {ε : ℝ} {q : EuclideanSpace ℝ (Fin d)}
    {ps₁ ps₂ res : List (EuclideanSpace ℝ (Fin d))} {k : ℕ}
    (h : IsApproxKNN ε q ps₁ res k) (hperm : ps₁.Perm ps₂) :
    IsApproxKNN ε q ps₂ res k := by
  rcases h with ⟨hlen, hsub, hpw, hdist⟩
  refine ⟨?_, hsub.trans hperm.subperm, hpw, ?_⟩
  · rw [hlen, hperm.length_eq]
  · intro j hj hjs₂
    have hjs₁ : j < (sortedByDist q ps₁).length := by
      rw [sortedByDist_length, hperm.length_eq, ← sortedByDist_length q ps₂]
      exact hjs₂
    have h1 := hdist j hj hjs₁
    rw [dist_sortedByDist_getElem_perm q hperm hjs₁ hjs₂] at h1
    exact h1

/-- Monotonicity of `IsApproxKNN` in the approximation parameter `ε`. -/
theorem IsApproxKNN.mono {d : ℕ} {ε₁ ε₂ : ℝ} {q : EuclideanSpace ℝ (Fin d)}
    {ps res : List (EuclideanSpace ℝ (Fin d))} {k : ℕ}
    (h : IsApproxKNN ε₁ q ps res k) (hε : ε₁ ≤ ε₂) :
    IsApproxKNN ε₂ q ps res k := by
  rcases h with ⟨hlen, hsub, hpw, hdist⟩
  refine ⟨hlen, hsub, hpw, fun j hj hjs ↦ ?_⟩
  exact (hdist j hj hjs).trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)

/-- Setting `ε = 0` in `IsApproxKNN` recovers exact $k$-NN (`IsExactKNN`) identically
(Section 3.3). -/
theorem isExactKNN_iff_isApproxKNN_zero {d : ℕ} {q : EuclideanSpace ℝ (Fin d)}
    {ps res : List (EuclideanSpace ℝ (Fin d))} {k : ℕ} :
    IsApproxKNN 0 q ps res k ↔ IsExactKNN q ps res k := by
  constructor
  · rintro ⟨hlen, hsub, hpw, hdist⟩
    refine ⟨hlen, hsub, hpw, fun j hj hjs ↦ ?_⟩
    have hle := hdist j hj hjs
    rw [add_zero, one_mul] at hle
    exact le_antisymm hle (dist_sortedByDist_le_of_subperm q hsub hpw hj hjs)
  · rintro ⟨hlen, hsub, hpw, hdist⟩
    refine ⟨hlen, hsub, hpw, fun j hj hjs ↦ ?_⟩
    rw [add_zero, one_mul, hdist j hj hjs]

/-- Partition characterization of exact $k$-NN: `IsExactKNN q ps res k` holds iff `res` has length
`min k ps.length`, is sorted by distance to `q`, and admits a complementary list `rem` with
`(res ++ rem).Perm ps` such that every point in `res` is at least as close to `q` as every point
in `rem`. -/
theorem isExactKNN_iff_partition {d : ℕ} {q : EuclideanSpace ℝ (Fin d)}
    {ps res : List (EuclideanSpace ℝ (Fin d))} {k : ℕ} :
    IsExactKNN q ps res k ↔
      res.length = min k ps.length ∧
      res.Pairwise (fun x y ↦ dist q x ≤ dist q y) ∧
      ∃ rem : List (EuclideanSpace ℝ (Fin d)),
        (res ++ rem).Perm ps ∧ ∀ x ∈ res, ∀ y ∈ rem, dist q x ≤ dist q y := by
  constructor
  · rintro ⟨hlen, hsub, hpw, hdist⟩
    refine ⟨hlen, hpw, ?_⟩
    set s := sortedByDist q ps
    have hs_len : s.length = ps.length := sortedByDist_length q ps
    have hmap_eq : res.map (dist q) = (s.take k).map (dist q) := by
      refine List.ext_getElem ?_ fun j hj₁ hj₂ ↦ ?_
      · simp only [List.length_map, List.length_take, hs_len, hlen]
      · simp only [List.getElem_map, List.getElem_take]
        have hj_res : j < res.length := by simpa using hj₁
        have hj_s : j < s.length := by
          rw [hs_len]
          have := min_le_right k ps.length
          omega
        exact hdist j hj_res hj_s
    rcases List.subperm_iff.mp hsub with ⟨l, hlp, hsubl⟩
    have hsub_perm : ∃ rem, (res ++ rem).Perm l := by
      clear hmap_eq hdist hlen hpw hlp hsub
      induction hsubl with
      | slnil => exact ⟨[], List.Perm.refl []⟩
      | cons a _ ih =>
        rcases ih with ⟨rem, hrem⟩
        exact ⟨a :: rem, List.perm_middle.trans (hrem.cons a)⟩
      | cons_cons a _ ih =>
        rcases ih with ⟨rem, hrem⟩
        exact ⟨rem, hrem.cons a⟩
    rcases hsub_perm with ⟨rem, hrem⟩
    refine ⟨rem, hrem.trans hlp, fun x hx y hy ↦ ?_⟩
    have hperm_all : (res ++ rem).Perm ps := hrem.trans hlp
    have hmap_all : ((res ++ rem).map (dist q)).Perm (s.map (dist q)) :=
      (hperm_all.trans (sortedByDist_perm q ps).symm).map (dist q)
    rw [List.map_append, hmap_eq] at hmap_all
    have htake : s = s.take k ++ s.drop k := (List.take_append_drop k s).symm
    conv_rhs at hmap_all => rw [htake, List.map_append]
    have hmap_rem : (rem.map (dist q)).Perm ((s.drop k).map (dist q)) :=
      (List.perm_append_left_iff _).mp hmap_all
    have hx' : dist q x ∈ (s.take k).map (dist q) := by
      rw [← hmap_eq]
      exact List.mem_map_of_mem hx
    have hy' : dist q y ∈ (s.drop k).map (dist q) :=
      hmap_rem.subset (List.mem_map_of_mem hy)
    rw [List.mem_map] at hx' hy'
    rcases hx' with ⟨x', hx'_mem, hx'_eq⟩
    rcases hy' with ⟨y', hy'_mem, hy'_eq⟩
    rw [← hx'_eq, ← hy'_eq]
    rw [List.mem_iff_getElem] at hx'_mem hy'_mem
    rcases hx'_mem with ⟨i, hi, rfl⟩
    rcases hy'_mem with ⟨j, hj, rfl⟩
    rw [List.length_take] at hi
    rw [List.length_drop] at hj
    simp only [List.getElem_take, List.getElem_drop]
    have hi_s : i < (sortedByDist q ps).length := by
      have : i < s.length := by omega
      exact this
    have hkj_s : k + j < (sortedByDist q ps).length := by
      have : k + j < s.length := by omega
      exact this
    exact List.pairwise_iff_getElem.mp (sortedByDist_pairwise q ps) i (k + j)
      hi_s hkj_s (by omega)
  · rintro ⟨hlen, hpw, rem, hperm, hdom⟩
    refine ⟨hlen, (List.sublist_append_left res rem).subperm.trans hperm.subperm, hpw, ?_⟩
    set remS := sortedByDist q rem
    have hcat_perm : (res ++ remS).Perm ps :=
      ((List.Perm.refl res).append (sortedByDist_perm q rem)).trans hperm
    have hcat_pw : (res ++ remS).Pairwise (fun x y ↦ dist q x ≤ dist q y) := by
      rw [List.pairwise_append]
      refine ⟨hpw, sortedByDist_pairwise q rem, fun x hx y hy ↦ ?_⟩
      exact hdom x hx y ((sortedByDist_perm q rem).subset hy)
    have hmap_eq : (res ++ remS).map (dist q) = (sortedByDist q ps).map (dist q) := by
      have hp : ((res ++ remS).map (dist q)).Perm ((sortedByDist q ps).map (dist q)) :=
        (hcat_perm.trans (sortedByDist_perm q ps).symm).map (dist q)
      exact hp.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
        (List.pairwise_map.mpr hcat_pw)
        (List.pairwise_map.mpr (sortedByDist_pairwise q ps))
    intro j hj hjs
    have hget : ((res ++ remS).map (dist q))[j]'(by simp; omega) =
        ((sortedByDist q ps).map (dist q))[j]'(by simpa using hjs) := by
      simp [hmap_eq]
    simpa only [List.getElem_map, List.getElem_append_left hj] using hget

/-! ### Brute-force $k$-NN algorithm (Sections 2.1 and 3.1) -/

/-- Brute-force $k$-nearest neighbour algorithm (Section 3.1, Steps 1–3): compute all squared
distances to `q`, sort the reference points, and return the `k` closest points. -/
noncomputable def bruteForceKNN {d : ℕ} (q : EuclideanSpace ℝ (Fin d))
    (ps : List (EuclideanSpace ℝ (Fin d))) (k : ℕ) : List (EuclideanSpace ℝ (Fin d)) :=
  (sortedByDist q ps).take k

/-- Brute-force 1-nearest neighbour query returning `none` iff `ps` is empty. -/
noncomputable def bruteForce1NN {d : ℕ} (q : EuclideanSpace ℝ (Fin d))
    (ps : List (EuclideanSpace ℝ (Fin d))) : Option (EuclideanSpace ℝ (Fin d)) :=
  (bruteForceKNN q ps 1).head?

/-- Exactness of the brute-force $k$-NN algorithm (Section 3.1). -/
theorem bruteForceKNN_isExactKNN {d : ℕ} (q : EuclideanSpace ℝ (Fin d))
    (ps : List (EuclideanSpace ℝ (Fin d))) (k : ℕ) :
    IsExactKNN q ps (bruteForceKNN q ps k) k := by
  rw [bruteForceKNN]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.length_take, sortedByDist_length]
  · exact (List.take_sublist k _).subperm.trans (sortedByDist_perm q ps).subperm
  · exact (sortedByDist_pairwise q ps).sublist (List.take_sublist k _)
  · intro j hj _
    simp only [List.getElem_take]

/-- Brute-force 1-NN returns an exact global minimizer of distance to `q` on any nonempty dataset
(Section 3.1). -/
theorem bruteForce1NN_optimal {d : ℕ} (q : EuclideanSpace ℝ (Fin d))
    (ps : List (EuclideanSpace ℝ (Fin d))) (hne : ps ≠ []) :
    ∃ p ∈ ps, bruteForce1NN q ps = some p ∧ ∀ x ∈ ps, dist q p ≤ dist q x := by
  have hex := bruteForceKNN_isExactKNN q ps 1
  rcases isExactKNN_iff_partition.mp hex with ⟨hlen, _, rem, hperm, hdom⟩
  have hpos : 0 < ps.length := List.length_pos_of_ne_nil hne
  have hlen1 : (bruteForceKNN q ps 1).length = 1 := by
    rw [hlen]
    omega
  cases hbf : bruteForceKNN q ps 1 with
  | nil =>
    rw [hbf] at hlen1
    simp at hlen1
  | cons p rest =>
    rw [hbf] at hlen1 hperm hdom
    have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen1)
    subst hrest
    refine ⟨p, hperm.subset List.mem_cons_self, ?_, fun x hx ↦ ?_⟩
    · rw [bruteForce1NN, hbf]
      rfl
    · have hx' : x ∈ [p] ++ rem := hperm.symm.subset hx
      simp only [List.singleton_append, List.mem_cons] at hx'
      rcases hx' with rfl | hxrem
      · exact le_rfl
      · exact hdom p List.mem_cons_self x hxrem

/-- Exact number of pairwise distance computations performed by brute-force $k$-NN over a batch of
query points `qs` against reference points `ps` (Section 3.1, Steps 1 and 5). -/
def bruteForceDistEvaluations {d : ℕ} (qs ps : List (EuclideanSpace ℝ (Fin d))) : ℕ :=
  qs.length * ps.length

/-- Single-query brute-force $k$-NN performs `ps.length` distance evaluations. -/
@[simp]
theorem bruteForceDistEvaluations_singleton {d : ℕ} (q : EuclideanSpace ℝ (Fin d))
    (ps : List (EuclideanSpace ℝ (Fin d))) :
    bruteForceDistEvaluations [q] ps = ps.length := by
  rw [bruteForceDistEvaluations]
  simp

end Papers.arxiv_1303_1951
