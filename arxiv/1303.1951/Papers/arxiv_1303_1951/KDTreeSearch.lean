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

public import Papers.arxiv_1303_1951.Construction
public import Papers.arxiv_1303_1951.BruteForce

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact and Approximate $(1 + \varepsilon)$ k-d Tree Nearest-Neighbour Search

Formalization of both nearest-neighbour k-d tree search algorithms from Dr. Mohammed Otair,
*"Approximate k-nearest neighbour based spatial clustering using k-d tree"* (`arXiv:1303.1951`):

1. **Exact k-d tree nearest-neighbour search (Section 3.2)** on point-per-node `KDNodeTree`
   using squared-distance comparison and axis-aligned hyperplane–hypersphere pruning.
2. **Approximate $(1 + \varepsilon)$ $k$-NN k-d tree search (Section 3.3)** on leaf-bucket
   `KDTree` using Arya–Mount $O(1)$ incremental squared box-distance updates and the
   $1 / (1 + \varepsilon)$ box-distance pruning rule.

## Main definitions

- `Papers.arxiv_1303_1951.kdNodeNNSearch`: exact 1-NN recursive search on `KDNodeTree`
  (Section 3.2).
- `Papers.arxiv_1303_1951.insertTopK` and `insertBucketTopK`: sorted top-$k$ candidate buffer
  updates.
- `Papers.arxiv_1303_1951.annKDTreeSearch`: recursive $(1 + \varepsilon)$-approximate $k$-NN
  search with incremental box-distance updates (Section 3.3).
- `Papers.arxiv_1303_1951.annKDTreeVisitedLeaves`: number of leaf cells evaluated during
  `annKDTreeSearch`.

## Main results

- `kdNodeNNSearch_spec` and `kdNodeNNSearch_build_exact`: exact optimality of Section 3.2 k-d
  tree nearest-neighbour search, matching `bruteForce1NN` distance.
- `annKDTreeSearch_isApproxKNN`: for every box-bounded `KDTree` and `0 ≤ ε`, `annKDTreeSearch`
  returns a $(1 + \varepsilon)$-approximate $k$-NN list (`IsApproxKNN ε q t.points _ k`,
  Section 3.3).
- `annKDTreeSearch_zero_isExactKNN`: exactness at `ε = 0`.
- `annKDTreeSearch_built_isApproxKNN`: end-to-end $(1 + \varepsilon)$-approximation theorem for
  the full `buildKDTree` + `BoundingBox.ofPoints` + `annKDTreeSearch` pipeline.
- `annKDTreeVisitedLeaves_le_leafCount`: pruning never visits more leaves than total leaf count.
-/

public section

namespace Papers.arxiv_1303_1951

/-! ### Part A: Exact k-d tree 1-NN search on `KDNodeTree` (Section 3.2) -/

/-- Updates the running best candidate point using squared-distance comparison (Section 3.2,
Steps 2, 3.1, and 4). -/
noncomputable def updateBest {d : ℕ} (q p : EuclideanSpace ℝ (Fin d)) :
    Option (EuclideanSpace ℝ (Fin d)) → Option (EuclideanSpace ℝ (Fin d))
  | none => some p
  | some b => if sqDist q p < sqDist q b then some p else some b

/-- Hyperplane–hypersphere intersection test (Section 3.2, Steps 3.2 and 4): checks whether the
squared coordinate distance `(q axis - pt axis)^2` is strictly less than the current best squared
distance. -/
noncomputable def shouldSearchFarPlane {d : ℕ} (q pt : EuclideanSpace ℝ (Fin d)) (axis : Fin d) :
    Option (EuclideanSpace ℝ (Fin d)) → Bool
  | none => true
  | some b => decide ((q axis - pt axis) ^ 2 < sqDist q b)

/-- Recursive exact nearest-neighbour search on a point-per-node `KDNodeTree` (Section 3.2,
Steps 1–4): descends into the closer child first, updates the current best on unwinding, and
explores the opposite child only when the hypersphere intersects the splitting hyperplane. -/
noncomputable def kdNodeNNSearch {d : ℕ} (q : EuclideanSpace ℝ (Fin d)) :
    KDNodeTree d → Option (EuclideanSpace ℝ (Fin d)) → Option (EuclideanSpace ℝ (Fin d))
  | .empty, best => best
  | .node pt axis l r, best =>
    if q axis ≤ pt axis then
      let best₁ := kdNodeNNSearch q l best
      let best₂ := updateBest q pt best₁
      if shouldSearchFarPlane q pt axis best₂ then
        kdNodeNNSearch q r best₂
      else
        best₂
    else
      let best₁ := kdNodeNNSearch q r best
      let best₂ := updateBest q pt best₁
      if shouldSearchFarPlane q pt axis best₂ then
        kdNodeNNSearch q l best₂
      else
        best₂

private theorem updateBest_spec {d : ℕ} (q p : EuclideanSpace ℝ (Fin d))
    (best : Option (EuclideanSpace ℝ (Fin d))) :
    ∃ b, updateBest q p best = some b ∧
      (b = p ∨ best = some b) ∧
      dist q b ≤ dist q p ∧
      (∀ b₀, best = some b₀ → dist q b ≤ dist q b₀) := by
  cases best with
  | none =>
    refine ⟨p, rfl, Or.inl rfl, le_rfl, fun _ h ↦ by cases h⟩
  | some b₀ =>
    rw [updateBest]
    split_ifs with hlt
    · refine ⟨p, rfl, Or.inl rfl, le_rfl, fun b₁ hb₁ ↦ ?_⟩
      cases hb₁
      exact ((sqDist_lt_iff_dist_lt q p b₀).mp hlt).le
    · refine ⟨b₀, rfl, Or.inr rfl, ?_, fun b₁ hb₁ ↦ ?_⟩
      · push Not at hlt
        exact (sqDist_le_iff_dist_le q b₀ p).mp hlt
      · cases hb₁
        exact le_rfl

/-- `kdNodeNNSearch` returns `some _` whenever the tree is nonempty or an initial `best` is
supplied. -/
theorem kdNodeNNSearch_isSome_iff {d : ℕ} (q : EuclideanSpace ℝ (Fin d)) :
    ∀ (t : KDNodeTree d) (best : Option (EuclideanSpace ℝ (Fin d))),
      (kdNodeNNSearch q t best).isSome ↔ t.points ≠ [] ∨ best.isSome
  | .empty, best => by
      rw [kdNodeNNSearch, KDNodeTree.points_empty]
      simp
  | .node pt axis l r, best => by
      rw [kdNodeNNSearch, KDNodeTree.points_node]
      have hne : pt :: (l.points ++ r.points) ≠ [] := List.cons_ne_nil _ _
      simp only [hne, ne_eq, not_false_eq_true, true_or, iff_true]
      split_ifs with hle hfar hfar'
      · rcases updateBest_spec q pt (kdNodeNNSearch q l best) with ⟨b₂, hb₂, _, _, _⟩
        rw [hb₂]
        exact (kdNodeNNSearch_isSome_iff q r (some b₂)).mpr (Or.inr rfl)
      · rcases updateBest_spec q pt (kdNodeNNSearch q l best) with ⟨b₂, hb₂, _, _, _⟩
        rw [hb₂]
        rfl
      · rcases updateBest_spec q pt (kdNodeNNSearch q r best) with ⟨b₂, hb₂, _, _, _⟩
        rw [hb₂]
        exact (kdNodeNNSearch_isSome_iff q l (some b₂)).mpr (Or.inr rfl)
      · rcases updateBest_spec q pt (kdNodeNNSearch q r best) with ⟨b₂, hb₂, _, _, _⟩
        rw [hb₂]
        rfl

/-- Exactness of Section 3.2 k-d tree nearest-neighbour search: for every valid `KDNodeTree`,
any returned point `p` belongs to `t.points` (or the initial `best`) and minimizes Euclidean
distance to `q` over both `best` and every point stored in `t`. -/
theorem kdNodeNNSearch_spec {d : ℕ} (q : EuclideanSpace ℝ (Fin d)) :
    ∀ {t : KDNodeTree d} (_ht : t.IsValid) {best : Option (EuclideanSpace ℝ (Fin d))}
      {p : EuclideanSpace ℝ (Fin d)},
      kdNodeNNSearch q t best = some p →
        (p ∈ t.points ∨ best = some p) ∧
        (∀ b₀, best = some b₀ → dist q p ≤ dist q b₀) ∧
        (∀ x ∈ t.points, dist q p ≤ dist q x)
  | .empty, _, best, p, hres => by
      rw [kdNodeNNSearch] at hres
      refine ⟨Or.inr hres, fun b₀ hb₀ ↦ ?_, fun _ hx ↦ by simp at hx⟩
      rw [hres] at hb₀
      cases hb₀
      exact le_rfl
  | .node pt axis l r, ht, best, p, hres => by
      rcases KDNodeTree.isValid_node_iff.mp ht with ⟨hl_le, hr_ge, hl_val, hr_val⟩
      rw [kdNodeNNSearch] at hres
      by_cases hle : q axis ≤ pt axis
      · simp only [hle, ↓reduceIte] at hres
        rcases updateBest_spec q pt (kdNodeNNSearch q l best) with ⟨b₂, hb₂, hb₂_mem, hb₂_pt, hb₂_l⟩
        rw [hb₂] at hres
        have h_b₂_dom : (b₂ ∈ pt :: l.points ∨ best = some b₂) ∧
            (∀ b₀, best = some b₀ → dist q b₂ ≤ dist q b₀) ∧
            (∀ x ∈ l.points, dist q b₂ ≤ dist q x) := by
          rcases hb₂_mem with rfl | hb₂_eq
          · refine ⟨Or.inl List.mem_cons_self, fun b₀ hb₀ ↦ ?_, fun x hx ↦ ?_⟩
            · have hne : (kdNodeNNSearch q l best).isSome :=
                (kdNodeNNSearch_isSome_iff q l best).mpr (Or.inr (by rw [hb₀]; rfl))
              cases h1 : kdNodeNNSearch q l best with
              | none => simp [h1] at hne
              | some b₁ =>
                rcases kdNodeNNSearch_spec q hl_val h1 with ⟨_, h1_b₀, _⟩
                exact (hb₂_l b₁ h1).trans (h1_b₀ b₀ hb₀)
            · have hne : (kdNodeNNSearch q l best).isSome :=
                (kdNodeNNSearch_isSome_iff q l best).mpr
                  (Or.inl (List.ne_nil_of_mem hx))
              cases h1 : kdNodeNNSearch q l best with
              | none => simp [h1] at hne
              | some b₁ =>
                rcases kdNodeNNSearch_spec q hl_val h1 with ⟨_, _, h1_l⟩
                exact (hb₂_l b₁ h1).trans (h1_l x hx)
          · rcases kdNodeNNSearch_spec q hl_val hb₂_eq with ⟨h1_mem, h1_b₀, h1_l⟩
            refine ⟨?_, h1_b₀, h1_l⟩
            rcases h1_mem with hxL | hbest
            · exact Or.inl (List.mem_cons_of_mem _ hxL)
            · exact Or.inr hbest
        by_cases hfar : shouldSearchFarPlane q pt axis (some b₂) = true
        · simp only [hfar, ↓reduceIte] at hres
          rcases kdNodeNNSearch_spec q hr_val hres with ⟨hp_mem, hp_b₂, hp_r⟩
          have hp_le_b₂ : dist q p ≤ dist q b₂ := hp_b₂ b₂ rfl
          refine ⟨?_, fun b₀ hb₀ ↦ hp_le_b₂.trans (h_b₂_dom.2.1 b₀ hb₀), fun x hx ↦ ?_⟩
          · rcases hp_mem with hxR | hpb₂
            · exact Or.inl (by simp [hxR])
            · cases hpb₂
              rcases h_b₂_dom.1 with hptL | hbest
              · simp only [List.mem_cons] at hptL
                rcases hptL with rfl | hxL
                · exact Or.inl (by simp)
                · exact Or.inl (by simp [hxL])
              · exact Or.inr hbest
          · simp only [KDNodeTree.points_node, List.mem_cons, List.mem_append] at hx
            rcases hx with rfl | hxL | hxR
            · exact hp_le_b₂.trans hb₂_pt
            · exact hp_le_b₂.trans (h_b₂_dom.2.2 x hxL)
            · exact hp_r x hxR
        · simp only [hfar] at hres
          cases hres
          rw [shouldSearchFarPlane, decide_eq_true_eq] at hfar
          push Not at hfar
          refine ⟨?_, h_b₂_dom.2.1, fun x hx ↦ ?_⟩
          · rcases h_b₂_dom.1 with hptL | hbest
            · simp only [List.mem_cons] at hptL
              rcases hptL with rfl | hxL
              · exact Or.inl (by simp)
              · exact Or.inl (by simp [hxL])
            · exact Or.inr hbest
          · simp only [KDNodeTree.points_node, List.mem_cons, List.mem_append] at hx
            rcases hx with rfl | hxL | hxR
            · exact hb₂_pt
            · exact h_b₂_dom.2.2 x hxL
            · have hsep := sqDist_ge_of_ge_split hle (hr_ge x hxR)
              have hsq : sqDist q p ≤ sqDist q x := by
                have heq : (q axis - pt axis) ^ 2 = (pt axis - q axis) ^ 2 := by ring
                linarith
              exact (sqDist_le_iff_dist_le q p x).mp hsq
      · simp only [hle, ↓reduceIte] at hres
        push Not at hle
        rcases updateBest_spec q pt (kdNodeNNSearch q r best) with ⟨b₂, hb₂, hb₂_mem, hb₂_pt, hb₂_r⟩
        rw [hb₂] at hres
        have h_b₂_dom : (b₂ ∈ pt :: r.points ∨ best = some b₂) ∧
            (∀ b₀, best = some b₀ → dist q b₂ ≤ dist q b₀) ∧
            (∀ x ∈ r.points, dist q b₂ ≤ dist q x) := by
          rcases hb₂_mem with rfl | hb₂_eq
          · refine ⟨Or.inl List.mem_cons_self, fun b₀ hb₀ ↦ ?_, fun x hx ↦ ?_⟩
            · have hne : (kdNodeNNSearch q r best).isSome :=
                (kdNodeNNSearch_isSome_iff q r best).mpr (Or.inr (by rw [hb₀]; rfl))
              cases h1 : kdNodeNNSearch q r best with
              | none => simp [h1] at hne
              | some b₁ =>
                rcases kdNodeNNSearch_spec q hr_val h1 with ⟨_, h1_b₀, _⟩
                exact (hb₂_r b₁ h1).trans (h1_b₀ b₀ hb₀)
            · have hne : (kdNodeNNSearch q r best).isSome :=
                (kdNodeNNSearch_isSome_iff q r best).mpr
                  (Or.inl (List.ne_nil_of_mem hx))
              cases h1 : kdNodeNNSearch q r best with
              | none => simp [h1] at hne
              | some b₁ =>
                rcases kdNodeNNSearch_spec q hr_val h1 with ⟨_, _, h1_r⟩
                exact (hb₂_r b₁ h1).trans (h1_r x hx)
          · rcases kdNodeNNSearch_spec q hr_val hb₂_eq with ⟨h1_mem, h1_b₀, h1_r⟩
            refine ⟨?_, h1_b₀, h1_r⟩
            rcases h1_mem with hxR | hbest
            · exact Or.inl (List.mem_cons_of_mem _ hxR)
            · exact Or.inr hbest
        by_cases hfar : shouldSearchFarPlane q pt axis (some b₂) = true
        · simp only [hfar, ↓reduceIte] at hres
          rcases kdNodeNNSearch_spec q hl_val hres with ⟨hp_mem, hp_b₂, hp_l⟩
          have hp_le_b₂ : dist q p ≤ dist q b₂ := hp_b₂ b₂ rfl
          refine ⟨?_, fun b₀ hb₀ ↦ hp_le_b₂.trans (h_b₂_dom.2.1 b₀ hb₀), fun x hx ↦ ?_⟩
          · rcases hp_mem with hxL | hpb₂
            · exact Or.inl (by simp [hxL])
            · cases hpb₂
              rcases h_b₂_dom.1 with hptR | hbest
              · simp only [List.mem_cons] at hptR
                rcases hptR with rfl | hxR
                · exact Or.inl (by simp)
                · exact Or.inl (by simp [hxR])
              · exact Or.inr hbest
          · simp only [KDNodeTree.points_node, List.mem_cons, List.mem_append] at hx
            rcases hx with rfl | hxL | hxR
            · exact hp_le_b₂.trans hb₂_pt
            · exact hp_l x hxL
            · exact hp_le_b₂.trans (h_b₂_dom.2.2 x hxR)
        · simp only [hfar] at hres
          cases hres
          rw [shouldSearchFarPlane, decide_eq_true_eq] at hfar
          push Not at hfar
          refine ⟨?_, h_b₂_dom.2.1, fun x hx ↦ ?_⟩
          · rcases h_b₂_dom.1 with hptR | hbest
            · simp only [List.mem_cons] at hptR
              rcases hptR with rfl | hxR
              · exact Or.inl (by simp)
              · exact Or.inl (by simp [hxR])
            · exact Or.inr hbest
          · simp only [KDNodeTree.points_node, List.mem_cons, List.mem_append] at hx
            rcases hx with rfl | hxL | hxR
            · exact hb₂_pt
            · have hsep := sqDist_ge_of_le_split hle.le (hl_le x hxL)
              exact (sqDist_le_iff_dist_le q p x).mp (hfar.trans hsep)
            · exact h_b₂_dom.2.2 x hxR

/-- End-to-end exactness of Section 3.2 k-d tree 1-NN search on a `buildKDNodeTree` tree:
for every nonempty point list `ps`, it finds a point in `ps` achieving the exact global minimum
distance to `q`. -/
theorem kdNodeNNSearch_build_exact {d : ℕ} (axis : Fin d) (q : EuclideanSpace ℝ (Fin d))
    (ps : List (EuclideanSpace ℝ (Fin d))) (hne : ps ≠ []) :
    ∃ p ∈ ps, kdNodeNNSearch q (buildKDNodeTree axis ps) none = some p ∧
      ∀ x ∈ ps, dist q p ≤ dist q x := by
  have hperm := buildKDNodeTree_points_perm ps axis
  have htne : (buildKDNodeTree axis ps).points ≠ [] := by
    intro h
    have hlen := hperm.length_eq
    rw [h, List.length_nil] at hlen
    exact hne (List.eq_nil_of_length_eq_zero hlen.symm)
  have hsome : (kdNodeNNSearch q (buildKDNodeTree axis ps) none).isSome :=
    (kdNodeNNSearch_isSome_iff q (buildKDNodeTree axis ps) none).mpr (Or.inl htne)
  cases hres : kdNodeNNSearch q (buildKDNodeTree axis ps) none with
  | none => simp [hres] at hsome
  | some p =>
    rcases kdNodeNNSearch_spec q (buildKDNodeTree_isValid ps axis) hres with ⟨hmem, _, hmin⟩
    have hp_t : p ∈ (buildKDNodeTree axis ps).points := by
      rcases hmem with hp | hnone
      · exact hp
      · cases hnone
    exact ⟨p, hperm.subset hp_t, rfl, fun x hx ↦ hmin x (hperm.symm.subset hx)⟩

/-- Section 3.2 k-d tree nearest-neighbour search achieves the exact same optimal distance as
Section 3.1 brute-force 1-NN search. -/
theorem kdNodeNNSearch_build_eq_bruteForce1NN_dist {d : ℕ} (axis : Fin d)
    (q : EuclideanSpace ℝ (Fin d)) (ps : List (EuclideanSpace ℝ (Fin d))) (hne : ps ≠ []) :
    ∃ pKd pBf,
      kdNodeNNSearch q (buildKDNodeTree axis ps) none = some pKd ∧
      bruteForce1NN q ps = some pBf ∧
      dist q pKd = dist q pBf := by
  rcases kdNodeNNSearch_build_exact axis q ps hne with ⟨pKd, hpKd_mem, hkd, hkd_min⟩
  rcases bruteForce1NN_optimal q ps hne with ⟨pBf, hpBf_mem, hbf, hbf_min⟩
  exact ⟨pKd, pBf, hkd, hbf, le_antisymm (hkd_min pBf hpBf_mem) (hbf_min pKd hpKd_mem)⟩

/-! ### Part B: Bounded top-$k$ candidate buffer -/

/-- Inserts a point `p` into a list sorted by non-decreasing squared distance to `q`. -/
noncomputable def insertSortedByDist {d : ℕ} (q p : EuclideanSpace ℝ (Fin d)) :
    List (EuclideanSpace ℝ (Fin d)) → List (EuclideanSpace ℝ (Fin d))
  | [] => [p]
  | x :: xs =>
    if sqDist q p ≤ sqDist q x then
      p :: x :: xs
    else
      x :: insertSortedByDist q p xs

/-- Inserts `p` into the sorted candidate buffer `buf` and keeps at most the `k` closest points.
-/
noncomputable def insertTopK {d : ℕ} (q : EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (p : EuclideanSpace ℝ (Fin d)) (buf : List (EuclideanSpace ℝ (Fin d))) :
    List (EuclideanSpace ℝ (Fin d)) :=
  (insertSortedByDist q p buf).take k

/-- Processes an entire leaf bucket by inserting each point into the top-$k$ candidate buffer
(Section 3.3). -/
noncomputable def insertBucketTopK {d : ℕ} (q : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    List (EuclideanSpace ℝ (Fin d)) → List (EuclideanSpace ℝ (Fin d)) →
    List (EuclideanSpace ℝ (Fin d))
  | [], buf => buf
  | p :: ps, buf => insertBucketTopK q k ps (insertTopK q k p buf)

private theorem insertSortedByDist_perm {d : ℕ} (q p : EuclideanSpace ℝ (Fin d)) :
    ∀ xs : List (EuclideanSpace ℝ (Fin d)), (insertSortedByDist q p xs).Perm (p :: xs)
  | [] => List.Perm.refl [p]
  | x :: xs => by
      rw [insertSortedByDist]
      split_ifs
      · exact List.Perm.refl _
      · exact ((insertSortedByDist_perm q p xs).cons x).trans (List.Perm.swap p x xs)

private theorem insertSortedByDist_pairwise {d : ℕ} (q p : EuclideanSpace ℝ (Fin d)) :
    ∀ {xs : List (EuclideanSpace ℝ (Fin d))},
      xs.Pairwise (fun a b ↦ dist q a ≤ dist q b) →
      (insertSortedByDist q p xs).Pairwise (fun a b ↦ dist q a ≤ dist q b)
  | [], _ => by
      rw [insertSortedByDist]
      exact List.pairwise_singleton _ _
  | x :: xs, hpw => by
      rw [List.pairwise_cons] at hpw
      rw [insertSortedByDist]
      split_ifs with hle
      · have hp_le_x : dist q p ≤ dist q x := (sqDist_le_iff_dist_le q p x).mp hle
        rw [List.pairwise_cons, List.pairwise_cons]
        refine ⟨fun y hy ↦ ?_, hpw.1, hpw.2⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hp_le_x
        · exact hp_le_x.trans (hpw.1 y hy')
      · push Not at hle
        have hx_le_p : dist q x ≤ dist q p := ((sqDist_lt_iff_dist_lt q x p).mp hle).le
        rw [List.pairwise_cons]
        refine ⟨fun y hy ↦ ?_, insertSortedByDist_pairwise q p hpw.2⟩
        have hy' : y ∈ p :: xs := (insertSortedByDist_perm q p xs).subset hy
        rcases List.mem_cons.mp hy' with rfl | hy''
        · exact hx_le_p
        · exact hpw.1 y hy''

private theorem insertSortedByDist_eq_append_of_gt {d : ℕ} (q p : EuclideanSpace ℝ (Fin d)) :
    ∀ {xs : List (EuclideanSpace ℝ (Fin d))},
      (∀ x ∈ xs, dist q x < dist q p) →
      insertSortedByDist q p xs = xs ++ [p]
  | [], _ => by rw [insertSortedByDist]; rfl
  | x :: xs, hgt => by
      rw [insertSortedByDist]
      have hx : ¬ sqDist q p ≤ sqDist q x := by
        rw [sqDist_le_iff_dist_le]
        exact not_le.mpr (hgt x List.mem_cons_self)
      simp only [hx, ↓reduceIte,
        insertSortedByDist_eq_append_of_gt q p (fun y hy ↦ hgt y (List.mem_cons_of_mem _ hy))]
      rfl

/-- Key upper-bound stability lemma for `insertTopK`: if `buf` has length `k` and every element
of `buf` is within distance `R` of `q`, then every element of `insertTopK q k p buf` is also
within distance `R` of `q`. -/
private theorem insertTopK_le_of_all_le {d : ℕ} (q p : EuclideanSpace ℝ (Fin d)) {k : ℕ}
    {buf : List (EuclideanSpace ℝ (Fin d))} {R : ℝ}
    (hlen : buf.length = k) (hall : ∀ b ∈ buf, dist q b ≤ R) :
    ∀ b' ∈ insertTopK q k p buf, dist q b' ≤ R := by
  rw [insertTopK]
  by_cases hp : dist q p ≤ R
  · intro b' hb'
    have hmem : b' ∈ p :: buf :=
      (insertSortedByDist_perm q p buf).subset (List.mem_of_mem_take hb')
    rcases List.mem_cons.mp hmem with rfl | hbuf
    · exact hp
    · exact hall b' hbuf
  · push Not at hp
    have hgt : ∀ x ∈ buf, dist q x < dist q p := fun x hx ↦ lt_of_le_of_lt (hall x hx) hp
    rw [insertSortedByDist_eq_append_of_gt q p hgt, List.take_append_of_le_length (by omega),
      List.take_of_length_le (by omega)]
    exact hall

/-- `insertTopK` maintains the exact $k$-NN invariant when a new visited point `p` is added. -/
private theorem insertTopK_isExactKNN {d : ℕ} (q p : EuclideanSpace ℝ (Fin d)) {k : ℕ}
    {V buf : List (EuclideanSpace ℝ (Fin d))} (h : IsExactKNN q V buf k) :
    IsExactKNN q (p :: V) (insertTopK q k p buf) k := by
  rcases isExactKNN_iff_partition.mp h with ⟨hlen, hpw, rem, hperm, hdom⟩
  rw [isExactKNN_iff_partition]
  set ins := insertSortedByDist q p buf
  have hins_perm : ins.Perm (p :: buf) := insertSortedByDist_perm q p buf
  have hins_pw : ins.Pairwise (fun a b ↦ dist q a ≤ dist q b) :=
    insertSortedByDist_pairwise q p hpw
  have hins_len : ins.length = buf.length + 1 := by
    rw [hins_perm.length_eq, List.length_cons]
  refine ⟨?_, hins_pw.sublist (List.take_sublist k ins), ins.drop k ++ rem, ?_, ?_⟩
  · rw [insertTopK, List.length_take, hins_len, hlen, List.length_cons]
    omega
  · rw [insertTopK, ← List.append_assoc, List.take_append_drop]
    have h1 : (ins ++ rem).Perm ((p :: buf) ++ rem) := hins_perm.append (List.Perm.refl rem)
    exact h1.trans (hperm.cons p)
  · intro x hx y hy
    rw [insertTopK] at hx
    rcases List.mem_append.mp hy with hy_drop | hy_rem
    · rw [List.mem_iff_getElem] at hx hy_drop
      rcases hx with ⟨i, hi, rfl⟩
      rcases hy_drop with ⟨j, hj, rfl⟩
      rw [List.length_take] at hi
      rw [List.length_drop] at hj
      simp only [List.getElem_take, List.getElem_drop]
      exact List.pairwise_iff_getElem.mp hins_pw i (k + j) (by omega) (by omega) (by omega)
    · -- `y ∈ rem`: every `b ∈ buf` satisfies `dist q b ≤ dist q y`.
      have hbuf_le_y : ∀ b ∈ buf, dist q b ≤ dist q y := fun b hb ↦ hdom b hb y hy_rem
      by_cases hfull : buf.length = k
      · exact insertTopK_le_of_all_le q p hfull hbuf_le_y x hx
      · -- When `buf.length < k`, `buf.length = V.length`, so `rem = []`!
        have hrem_len : buf.length + rem.length = V.length := by
          rw [← List.length_append, hperm.length_eq]
        have hrem_nil : rem = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hrem_nil
        simp at hy_rem

/-! ### Part C: Incremental box-distance $(1 + \varepsilon)$-ANN search on `KDTree` (Section 3.3) -/

/-- ANN box-pruning decision (Section 3.3): skip the opposite child box if the buffer already
holds `k` candidates and the box's distance exceeds `1 / (1 + ε)` times the current `k`-th best
distance (equivalently `(1 + ε)^2 * farBoxSqDist ≥ sqDist q worst`). -/
noncomputable def shouldVisitFarBox {d : ℕ} (ε : ℝ) (q : EuclideanSpace ℝ (Fin d))
    (k : ℕ) (farBoxSqDist : ℝ) (buf : List (EuclideanSpace ℝ (Fin d))) : Bool :=
  if k = 0 then
    false
  else if buf.length < k then
    true
  else
    match buf.getLast? with
    | none => true
    | some worst => decide ((1 + ε) ^ 2 * farBoxSqDist < sqDist q worst)

/-- Recursive $(1 + \varepsilon)$-approximate $k$-NN k-d tree search using Arya–Mount $O(1)$
incremental squared box-distance updates (Section 3.3). -/
noncomputable def annKDTreeSearchAux {d : ℕ} (ε : ℝ) (q : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    KDTree d → BoundingBox d → ℝ → List (EuclideanSpace ℝ (Fin d)) →
    List (EuclideanSpace ℝ (Fin d))
  | .leaf bucket, _, _, buf => insertBucketTopK q k bucket buf
  | .split axis cut l r, box, boxSqDist, buf =>
    if hlo : box.lo axis ≤ cut then
      if hhi : cut ≤ box.hi axis then
        let bL := box.splitLeft axis cut hlo hhi
        let bR := box.splitRight axis cut hlo hhi
        let oldCoordSq := intervalDist (q axis) (box.lo axis) (box.hi axis) ^ 2
        if q axis ≤ cut then
          let buf₁ := annKDTreeSearchAux ε q k l bL boxSqDist buf
          let farSqDist := boxSqDist - oldCoordSq + (cut - q axis) ^ 2
          if shouldVisitFarBox ε q k farSqDist buf₁ then
            annKDTreeSearchAux ε q k r bR farSqDist buf₁
          else
            buf₁
        else
          let buf₁ := annKDTreeSearchAux ε q k r bR boxSqDist buf
          let farSqDist := boxSqDist - oldCoordSq + (q axis - cut) ^ 2
          if shouldVisitFarBox ε q k farSqDist buf₁ then
            annKDTreeSearchAux ε q k l bL farSqDist buf₁
          else
            buf₁
      else
        let buf₁ := annKDTreeSearchAux ε q k l box boxSqDist buf
        annKDTreeSearchAux ε q k r box boxSqDist buf₁
    else
      let buf₁ := annKDTreeSearchAux ε q k l box boxSqDist buf
      annKDTreeSearchAux ε q k r box boxSqDist buf₁

/-- Top-level $(1 + \varepsilon)$-approximate $k$-NN search on a `KDTree` enclosed in `box`
(Section 3.3). -/
noncomputable def annKDTreeSearch {d : ℕ} (ε : ℝ) (q : EuclideanSpace ℝ (Fin d))
    (k : ℕ) (t : KDTree d) (box : BoundingBox d) : List (EuclideanSpace ℝ (Fin d)) :=
  annKDTreeSearchAux ε q k t box (box.sqDistTo q) []

/-- Exact count of leaf buckets visited by `annKDTreeSearchAux`, together with the updated
candidate buffer. -/
noncomputable def annKDTreeSearchWithCount {d : ℕ} (ε : ℝ) (q : EuclideanSpace ℝ (Fin d))
    (k : ℕ) :
    KDTree d → BoundingBox d → ℝ → List (EuclideanSpace ℝ (Fin d)) →
    List (EuclideanSpace ℝ (Fin d)) × ℕ
  | .leaf bucket, _, _, buf => (insertBucketTopK q k bucket buf, 1)
  | .split axis cut l r, box, boxSqDist, buf =>
    if hlo : box.lo axis ≤ cut then
      if hhi : cut ≤ box.hi axis then
        let bL := box.splitLeft axis cut hlo hhi
        let bR := box.splitRight axis cut hlo hhi
        let oldCoordSq := intervalDist (q axis) (box.lo axis) (box.hi axis) ^ 2
        if q axis ≤ cut then
          let (buf₁, c₁) := annKDTreeSearchWithCount ε q k l bL boxSqDist buf
          let farSqDist := boxSqDist - oldCoordSq + (cut - q axis) ^ 2
          if shouldVisitFarBox ε q k farSqDist buf₁ then
            let (buf₂, c₂) := annKDTreeSearchWithCount ε q k r bR farSqDist buf₁
            (buf₂, c₁ + c₂)
          else
            (buf₁, c₁)
        else
          let (buf₁, c₁) := annKDTreeSearchWithCount ε q k r bR boxSqDist buf
          let farSqDist := boxSqDist - oldCoordSq + (q axis - cut) ^ 2
          if shouldVisitFarBox ε q k farSqDist buf₁ then
            let (buf₂, c₂) := annKDTreeSearchWithCount ε q k l bL farSqDist buf₁
            (buf₂, c₁ + c₂)
          else
            (buf₁, c₁)
      else
        let (buf₁, c₁) := annKDTreeSearchWithCount ε q k l box boxSqDist buf
        let (buf₂, c₂) := annKDTreeSearchWithCount ε q k r box boxSqDist buf₁
        (buf₂, c₁ + c₂)
    else
      let (buf₁, c₁) := annKDTreeSearchWithCount ε q k l box boxSqDist buf
      let (buf₂, c₂) := annKDTreeSearchWithCount ε q k r box boxSqDist buf₁
      (buf₂, c₁ + c₂)

/-- Number of leaf cells visited during `annKDTreeSearch`. -/
noncomputable def annKDTreeVisitedLeaves {d : ℕ} (ε : ℝ) (q : EuclideanSpace ℝ (Fin d))
    (k : ℕ) (t : KDTree d) (box : BoundingBox d) : ℕ :=
  (annKDTreeSearchWithCount ε q k t box (box.sqDistTo q) []).2

private theorem annKDTreeSearchWithCount_fst {d : ℕ} (ε : ℝ) (q : EuclideanSpace ℝ (Fin d))
    (k : ℕ) :
    ∀ (t : KDTree d) (box : BoundingBox d) (sq : ℝ) (buf : List (EuclideanSpace ℝ (Fin d))),
      (annKDTreeSearchWithCount ε q k t box sq buf).1 =
        annKDTreeSearchAux ε q k t box sq buf
  | .leaf bucket, _, _, buf => by
      rw [annKDTreeSearchWithCount, annKDTreeSearchAux]
  | .split axis cut l r, box, sq, buf => by
      rw [annKDTreeSearchWithCount, annKDTreeSearchAux]
      by_cases hlo : box.lo axis ≤ cut
      · simp only [hlo, ↓reduceDIte]
        by_cases hhi : cut ≤ box.hi axis
        · simp only [hhi, ↓reduceDIte]
          by_cases hle : q axis ≤ cut
          · simp only [hle, ↓reduceIte]
            have h1 := annKDTreeSearchWithCount_fst ε q k l
              (box.splitLeft axis cut hlo hhi) sq buf
            rw [h1]
            split_ifs
            · exact annKDTreeSearchWithCount_fst ε q k r _ _ _
            · rfl
          · simp only [hle, ↓reduceIte]
            have h1 := annKDTreeSearchWithCount_fst ε q k r
              (box.splitRight axis cut hlo hhi) sq buf
            rw [h1]
            split_ifs
            · exact annKDTreeSearchWithCount_fst ε q k l _ _ _
            · rfl
        · simp only [hhi, ↓reduceDIte]
          have h1 := annKDTreeSearchWithCount_fst ε q k l box sq buf
          rw [h1]
          exact annKDTreeSearchWithCount_fst ε q k r box sq _
      · simp only [hlo, ↓reduceDIte]
        have h1 := annKDTreeSearchWithCount_fst ε q k l box sq buf
        rw [h1]
        exact annKDTreeSearchWithCount_fst ε q k r box sq _

private theorem annKDTreeSearchWithCount_snd_le {d : ℕ} (ε : ℝ) (q : EuclideanSpace ℝ (Fin d))
    (k : ℕ) :
    ∀ (t : KDTree d) (box : BoundingBox d) (sq : ℝ) (buf : List (EuclideanSpace ℝ (Fin d))),
      (annKDTreeSearchWithCount ε q k t box sq buf).2 ≤ t.leafCount
  | .leaf bucket, _, _, _ => by
      rw [annKDTreeSearchWithCount, KDTree.leafCount_leaf]
  | .split axis cut l r, box, sq, buf => by
      rw [annKDTreeSearchWithCount, KDTree.leafCount_split]
      by_cases hlo : box.lo axis ≤ cut
      · simp only [hlo, ↓reduceDIte]
        by_cases hhi : cut ≤ box.hi axis
        · simp only [hhi, ↓reduceDIte]
          by_cases hle : q axis ≤ cut
          · simp only [hle, ↓reduceIte]
            have h1 := annKDTreeSearchWithCount_snd_le ε q k l
              (box.splitLeft axis cut hlo hhi) sq buf
            split_ifs
            · have h2 := annKDTreeSearchWithCount_snd_le ε q k r
                (box.splitRight axis cut hlo hhi)
                (sq - intervalDist (q axis) (box.lo axis) (box.hi axis) ^ 2 + (cut - q axis) ^ 2)
                (annKDTreeSearchWithCount ε q k l (box.splitLeft axis cut hlo hhi) sq buf).1
              omega
            · omega
          · simp only [hle, ↓reduceIte]
            have h1 := annKDTreeSearchWithCount_snd_le ε q k r
              (box.splitRight axis cut hlo hhi) sq buf
            split_ifs
            · have h2 := annKDTreeSearchWithCount_snd_le ε q k l
                (box.splitLeft axis cut hlo hhi)
                (sq - intervalDist (q axis) (box.lo axis) (box.hi axis) ^ 2 + (q axis - cut) ^ 2)
                (annKDTreeSearchWithCount ε q k r (box.splitRight axis cut hlo hhi) sq buf).1
              omega
            · omega
        · simp only [hhi, ↓reduceDIte]
          have h1 := annKDTreeSearchWithCount_snd_le ε q k l box sq buf
          have h2 := annKDTreeSearchWithCount_snd_le ε q k r box sq
            (annKDTreeSearchWithCount ε q k l box sq buf).1
          omega
      · simp only [hlo, ↓reduceDIte]
        have h1 := annKDTreeSearchWithCount_snd_le ε q k l box sq buf
        have h2 := annKDTreeSearchWithCount_snd_le ε q k r box sq
          (annKDTreeSearchWithCount ε q k l box sq buf).1
        omega

/-- Pruning never visits more leaf cells than the total number of leaves in the k-d tree. -/
theorem annKDTreeVisitedLeaves_le_leafCount {d : ℕ} (ε : ℝ) (q : EuclideanSpace ℝ (Fin d))
    (k : ℕ) (t : KDTree d) (box : BoundingBox d) :
    annKDTreeVisitedLeaves ε q k t box ≤ t.leafCount :=
  annKDTreeSearchWithCount_snd_le ε q k t box (box.sqDistTo q) []

/-! ### Main $(1 + \varepsilon)$-approximation invariant and proof (Section 3.3) -/

/-- Loop invariant for `annKDTreeSearchAux`: the processed points `seen` split into visited points
`V` and pruned points `U` such that `buf` is an exact `k`-NN of `V`, and every pruned point
`u ∈ U` satisfies `buf.length = k` and `∀ b ∈ buf, dist q b ≤ (1 + ε) * dist q u`. -/
private def SearchInv {d : ℕ} (ε : ℝ) (q : EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (seen buf : List (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ V U : List (EuclideanSpace ℝ (Fin d)),
    (V ++ U).Perm seen ∧
    IsExactKNN q V buf k ∧
    ∀ u ∈ U, buf.length = k ∧ ∀ b ∈ buf, dist q b ≤ (1 + ε) * dist q u

private theorem searchInv_nil {d : ℕ} (ε : ℝ) (q : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    SearchInv ε q k [] [] := by
  refine ⟨[], [], List.Perm.refl [], ?_, fun _ hu ↦ by simp at hu⟩
  exact isExactKNN_iff.mpr
    ⟨by simp, (List.Perm.refl []).subperm, List.Pairwise.nil, fun _ hj _ ↦ by simp at hj⟩

private theorem searchInv_insertTopK {d : ℕ} {ε : ℝ} {q : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    {seen buf : List (EuclideanSpace ℝ (Fin d))} (p : EuclideanSpace ℝ (Fin d))
    (h : SearchInv ε q k seen buf) :
    SearchInv ε q k (p :: seen) (insertTopK q k p buf) := by
  rcases h with ⟨V, U, hperm, hex, hpruned⟩
  refine ⟨p :: V, U, hperm.cons p, insertTopK_isExactKNN q p hex, fun u hu ↦ ?_⟩
  rcases hpruned u hu with ⟨hfull, hdom⟩
  refine ⟨?_, insertTopK_le_of_all_le q p hfull hdom⟩
  rw [insertTopK, List.length_take, (insertSortedByDist_perm q p buf).length_eq,
    List.length_cons, hfull]
  omega

private theorem searchInv_insertBucketTopK {d : ℕ} {ε : ℝ} {q : EuclideanSpace ℝ (Fin d)} {k : ℕ} :
    ∀ (bucket seen buf : List (EuclideanSpace ℝ (Fin d))),
      SearchInv ε q k seen buf →
      SearchInv ε q k (bucket ++ seen) (insertBucketTopK q k bucket buf)
  | [], seen, buf, h => by
      simpa only [List.nil_append, insertBucketTopK] using h
  | p :: ps, seen, buf, h => by
      rw [insertBucketTopK]
      have h1 := searchInv_insertTopK p h
      have h2 := searchInv_insertBucketTopK ps (p :: seen) (insertTopK q k p buf) h1
      rcases h2 with ⟨V, U, hperm, hex, hpruned⟩
      have hperm' : (ps ++ p :: seen).Perm ((p :: ps) ++ seen) := by
        simpa only [List.cons_append] using List.perm_middle
      exact ⟨V, U, hperm.trans hperm', hex, hpruned⟩

private theorem searchInv_perm_seen {d : ℕ} {ε : ℝ} {q : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    {seen₁ seen₂ buf : List (EuclideanSpace ℝ (Fin d))}
    (h : SearchInv ε q k seen₁ buf) (hperm : seen₁.Perm seen₂) :
    SearchInv ε q k seen₂ buf := by
  rcases h with ⟨V, U, hp, hex, hpruned⟩
  exact ⟨V, U, hp.trans hperm, hex, hpruned⟩

private theorem searchInv_prune {d : ℕ} {ε : ℝ} {q : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    {seen buf : List (EuclideanSpace ℝ (Fin d))} {t : KDTree d} {box : BoundingBox d}
    (hε : 0 ≤ ε) (hB : t.BoundedBy box)
    (hinv : SearchInv ε q k seen buf)
    (hskip : shouldVisitFarBox ε q k (box.sqDistTo q) buf = false) :
    SearchInv ε q k (t.points ++ seen) buf := by
  rcases hinv with ⟨V, U, hperm, hex, hpruned⟩
  refine ⟨V, t.points ++ U, ?_, hex, fun u hu ↦ ?_⟩
  · have h1 : (V ++ (t.points ++ U)).Perm (t.points ++ (V ++ U)) := by
      have h2 : (V ++ t.points).Perm (t.points ++ V) := List.perm_append_comm
      rw [← List.append_assoc, ← List.append_assoc]
      exact h2.append (List.Perm.refl U)
    exact h1.trans ((List.Perm.refl t.points).append hperm)
  · rcases List.mem_append.mp hu with hu_t | hu_U
    · -- `u ∈ t.points`, which was pruned because `shouldVisitFarBox = false`.
      rw [shouldVisitFarBox] at hskip
      by_cases hk0 : k = 0
      · subst hk0
        rcases isExactKNN_iff.mp hex with ⟨hlen, _, _, _⟩
        have hnil : buf = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
        refine ⟨by simp [hnil], fun b hb ↦ by simp [hnil] at hb⟩
      · simp only [hk0, ↓reduceIte] at hskip
        by_cases hlt : buf.length < k
        · simp only [hlt, ↓reduceIte] at hskip
          simp at hskip
        · simp only [hlt, ↓reduceIte] at hskip
          have hbuf_len : buf.length = k := by
            rcases isExactKNN_iff.mp hex with ⟨hlen, _, _, _⟩
            have := min_le_left k V.length
            omega
          have hbuf_ne : buf ≠ [] := by
            intro hnil
            subst hnil
            simp at hbuf_len
            omega
          cases hlast : buf.getLast? with
          | none =>
            rw [List.getLast?_eq_none_iff] at hlast
            exact (hbuf_ne hlast).elim
          | some worst =>
            rw [hlast, decide_eq_false_iff_not, not_lt] at hskip
            have hu_box : u ∈ box := KDTree.mem_box_of_boundedBy hB u hu_t
            have hbox_le : box.sqDistTo q ≤ sqDist q u :=
              BoundingBox.sqDistTo_le_sqDist_of_mem hu_box
            have h1 : sqDist q worst ≤ (1 + ε) ^ 2 * sqDist q u :=
              hskip.trans (mul_le_mul_of_nonneg_left hbox_le (sq_nonneg _))
            have h1_dist : dist q worst ≤ (1 + ε) * dist q u := by
              rw [sqDist_eq_dist_sq, sqDist_eq_dist_sq, ← mul_pow] at h1
              have hsqrt := Real.sqrt_le_sqrt h1
              rw [Real.sqrt_sq dist_nonneg,
                Real.sqrt_sq (mul_nonneg (by linarith) dist_nonneg)] at hsqrt
              exact hsqrt
            refine ⟨hbuf_len, fun b hb ↦ ?_⟩
            -- Since `buf` is sorted and `worst` is its last element, `dist q b ≤ dist q worst`.
            have hb_le_worst : dist q b ≤ dist q worst := by
              rcases isExactKNN_iff.mp hex with ⟨_, _, hpw, _⟩
              rw [List.mem_iff_getElem] at hb
              rcases hb with ⟨i, hi, rfl⟩
              have hlast_eq : buf[buf.length - 1]'(by omega) = worst := by
                have hgl := List.getLast?_eq_some_getLast hbuf_ne
                rw [hlast] at hgl
                cases hgl
                rw [List.getLast_eq_getElem]
              rw [← hlast_eq]
              rcases eq_or_lt_of_le (show i ≤ buf.length - 1 by omega) with heq | hlt_i
              · simp [heq]
              · exact List.pairwise_iff_getElem.mp hpw i (buf.length - 1) hi (by omega) hlt_i
            exact hb_le_worst.trans h1_dist
    · exact hpruned u hu_U

private theorem annKDTreeSearchAux_inv {d : ℕ} {ε : ℝ} {q : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (hε : 0 ≤ ε) :
    ∀ {t : KDTree d} {box : BoundingBox d} (_hB : t.BoundedBy box)
      {sq : ℝ} (_hsq : sq = box.sqDistTo q)
      {seen buf : List (EuclideanSpace ℝ (Fin d))},
      SearchInv ε q k seen buf →
      SearchInv ε q k (t.points ++ seen) (annKDTreeSearchAux ε q k t box sq buf)
  | .leaf bucket, _, _, _, _, _, _, hinv => by
      rw [KDTree.points_leaf, annKDTreeSearchAux]
      exact searchInv_insertBucketTopK bucket _ _ hinv
  | .split axis cut l r, box, hB, sq, hsq, seen, buf, hinv => by
      rcases KDTree.boundedBy_split_iff.mp hB with ⟨hlo, hhi, hBL, hBR⟩
      rw [KDTree.points_split, annKDTreeSearchAux]
      simp only [hlo, hhi, ↓reduceDIte]
      split_ifs with hle hfar hfar'
      · -- `q axis ≤ cut`, visit left then right!
        have hsqL : sq = (box.splitLeft axis cut hlo hhi).sqDistTo q := by
          rw [hsq, BoundingBox.sqDistTo_splitLeft_of_le box axis cut hlo hhi hle]
        have hsqR :
            sq - intervalDist (q axis) (box.lo axis) (box.hi axis) ^ 2 + (cut - q axis) ^ 2 =
              (box.splitRight axis cut hlo hhi).sqDistTo q := by
          rw [hsq, BoundingBox.sqDistTo_splitRight_of_le box axis cut hlo hhi hle]
        have h1 := annKDTreeSearchAux_inv hε hBL hsqL hinv
        have h2 := annKDTreeSearchAux_inv hε hBR hsqR h1
        refine searchInv_perm_seen h2 ?_
        have hc : (r.points ++ l.points).Perm (l.points ++ r.points) := List.perm_append_comm
        rw [← List.append_assoc, List.append_assoc]
        simpa only [List.append_assoc] using hc.append (List.Perm.refl seen)
      · -- `q axis ≤ cut`, visit left and prune right!
        have hsqL : sq = (box.splitLeft axis cut hlo hhi).sqDistTo q := by
          rw [hsq, BoundingBox.sqDistTo_splitLeft_of_le box axis cut hlo hhi hle]
        have hsqR :
            sq - intervalDist (q axis) (box.lo axis) (box.hi axis) ^ 2 + (cut - q axis) ^ 2 =
              (box.splitRight axis cut hlo hhi).sqDistTo q := by
          rw [hsq, BoundingBox.sqDistTo_splitRight_of_le box axis cut hlo hhi hle]
        have h1 := annKDTreeSearchAux_inv hε hBL hsqL hinv
        rw [hsqR] at hfar
        have hfar_false : shouldVisitFarBox ε q k ((box.splitRight axis cut hlo hhi).sqDistTo q)
            (annKDTreeSearchAux ε q k l (box.splitLeft axis cut hlo hhi) sq buf) = false := by
          cases hval : shouldVisitFarBox ε q k ((box.splitRight axis cut hlo hhi).sqDistTo q)
            (annKDTreeSearchAux ε q k l (box.splitLeft axis cut hlo hhi) sq buf)
          · rfl
          · exact (hfar hval).elim
        have h2 := searchInv_prune hε hBR h1 hfar_false
        refine searchInv_perm_seen h2 ?_
        have hc : (r.points ++ l.points).Perm (l.points ++ r.points) := List.perm_append_comm
        rw [← List.append_assoc, List.append_assoc]
        simpa only [List.append_assoc] using hc.append (List.Perm.refl seen)
      · -- `cut < q axis`, visit right then left!
        push Not at hle
        have hsqR : sq = (box.splitRight axis cut hlo hhi).sqDistTo q := by
          rw [hsq, BoundingBox.sqDistTo_splitRight_of_ge box axis cut hlo hhi hle.le]
        have hsqL :
            sq - intervalDist (q axis) (box.lo axis) (box.hi axis) ^ 2 + (q axis - cut) ^ 2 =
              (box.splitLeft axis cut hlo hhi).sqDistTo q := by
          rw [hsq, BoundingBox.sqDistTo_splitLeft_of_ge box axis cut hlo hhi hle.le]
        have h1 := annKDTreeSearchAux_inv hε hBR hsqR hinv
        have h2 := annKDTreeSearchAux_inv hε hBL hsqL h1
        simpa only [List.append_assoc] using h2
      · -- `cut < q axis`, visit right and prune left!
        push Not at hle
        have hsqR : sq = (box.splitRight axis cut hlo hhi).sqDistTo q := by
          rw [hsq, BoundingBox.sqDistTo_splitRight_of_ge box axis cut hlo hhi hle.le]
        have hsqL :
            sq - intervalDist (q axis) (box.lo axis) (box.hi axis) ^ 2 + (q axis - cut) ^ 2 =
              (box.splitLeft axis cut hlo hhi).sqDistTo q := by
          rw [hsq, BoundingBox.sqDistTo_splitLeft_of_ge box axis cut hlo hhi hle.le]
        have h1 := annKDTreeSearchAux_inv hε hBR hsqR hinv
        rw [hsqL] at hfar'
        have hfar_false : shouldVisitFarBox ε q k ((box.splitLeft axis cut hlo hhi).sqDistTo q)
            (annKDTreeSearchAux ε q k r (box.splitRight axis cut hlo hhi) sq buf) = false := by
          cases hval : shouldVisitFarBox ε q k ((box.splitLeft axis cut hlo hhi).sqDistTo q)
            (annKDTreeSearchAux ε q k r (box.splitRight axis cut hlo hhi) sq buf)
          · rfl
          · exact (hfar' hval).elim
        have h2 := searchInv_prune hε hBL h1 hfar_false
        simpa only [List.append_assoc] using h2

private theorem searchInv_implies_isApproxKNN {d : ℕ} {ε : ℝ} {q : EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {ps buf : List (EuclideanSpace ℝ (Fin d))}
    (hε : 0 ≤ ε) (h : SearchInv ε q k ps buf) :
    IsApproxKNN ε q ps buf k := by
  rcases h with ⟨V, U, hperm, hex, hpruned⟩
  rcases isExactKNN_iff.mp hex with ⟨hVlen, hVsub, hVpw, hVdist⟩
  have hlen_ps : V.length + U.length = ps.length := by
    rw [← List.length_append, hperm.length_eq]
  have hbuf_len : buf.length = min k ps.length := by
    cases U with
    | nil =>
      rw [List.length_nil, add_zero] at hlen_ps
      rw [hVlen, hlen_ps]
    | cons u rest =>
      have hk := (hpruned u List.mem_cons_self).1
      have hmin : buf.length ≤ V.length := by
        rw [hVlen]
        exact min_le_right k V.length
      omega
  rw [isApproxKNN_iff]
  refine ⟨hbuf_len, hVsub.trans ((List.sublist_append_left V U).subperm.trans hperm.subperm),
    hVpw, fun j hj hjs ↦ ?_⟩
  set s := sortedByDist q ps
  set r := dist q s[j]
  -- Count how many points of `ps` (and `V`, `U`) have distance `≤ r` from `q`.
  have hps_cnt : j + 1 ≤ ps.countP (fun x ↦ decide (dist q x ≤ r)) := by
    rw [← (sortedByDist_perm q ps).countP_eq]
    change j + 1 ≤ s.countP (fun x ↦ decide (dist q x ≤ r))
    have hsplit : s.take (j + 1) ++ s.drop (j + 1) = s := List.take_append_drop (j + 1) s
    rw [← hsplit, List.countP_append]
    have hall : ∀ x ∈ s.take (j + 1), decide (dist q x ≤ r) = true := by
      intro x hx
      rw [decide_eq_true_eq]
      rw [List.mem_iff_getElem] at hx
      rcases hx with ⟨i, hi, rfl⟩
      rw [List.length_take] at hi
      rw [List.getElem_take]
      rcases eq_or_lt_of_le (show i ≤ j by omega) with rfl | hlt_ij
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp (sortedByDist_pairwise q ps) i j
          (by omega) hjs hlt_ij
    have hcnt := List.countP_eq_length.mpr hall
    rw [hcnt, List.length_take]
    omega
  rw [← hperm.countP_eq, List.countP_append] at hps_cnt
  by_cases hU : 0 < U.countP (fun x ↦ decide (dist q x ≤ r))
  · -- At least one of the `j + 1` closest points was pruned in `U`!
    rw [List.countP_pos_iff] at hU
    rcases hU with ⟨u, hu_mem, hu_le⟩
    rw [decide_eq_true_eq] at hu_le
    have hbuf_u := (hpruned u hu_mem).2 buf[j] (List.getElem_mem hj)
    exact hbuf_u.trans (mul_le_mul_of_nonneg_left hu_le (by linarith))
  · -- All `j + 1` closest points of `ps` were visited in `V`!
    have hV_cnt : j + 1 ≤ V.countP (fun x ↦ decide (dist q x ≤ r)) := by omega
    rw [← (sortedByDist_perm q V).countP_eq] at hV_cnt
    have hjV : j < (sortedByDist q V).length := by
      rw [sortedByDist_length]
      have := min_le_right k V.length
      omega
    -- Therefore `(sortedByDist q V)[j]` must have distance `≤ r`!
    have hVj_le : dist q (sortedByDist q V)[j] ≤ r := by
      by_contra hgt
      push Not at hgt
      set sV := sortedByDist q V
      have hsplitV : sV.take j ++ sV.drop j = sV := List.take_append_drop j sV
      rw [← hsplitV, List.countP_append] at hV_cnt
      have hdrop_zero : (sV.drop j).countP (fun x ↦ decide (dist q x ≤ r)) = 0 := by
        rw [List.countP_eq_zero]
        intro x hx
        rw [decide_eq_true_eq, not_le]
        rw [List.mem_iff_getElem] at hx
        rcases hx with ⟨t, ht, rfl⟩
        rw [List.length_drop] at ht
        rw [List.getElem_drop]
        have hstep : dist q sV[j] ≤ dist q (sV[j + t]'(by omega)) := by
          cases t with
          | zero => exact le_rfl
          | succ t' =>
            have hjt : j + (t' + 1) < (sortedByDist q V).length := by
              change j + (t' + 1) < sV.length
              omega
            exact List.pairwise_iff_getElem.mp (sortedByDist_pairwise q V) j (j + (t' + 1))
              hjV hjt (by omega)
        exact lt_of_lt_of_le hgt hstep
      have htake_le : (sV.take j).countP (fun x ↦ decide (dist q x ≤ r)) ≤ j :=
        (List.countP_le_length).trans (List.length_take_le j sV)
      omega
    have hdist_eq := hVdist j hj hjV
    have hr_nonneg : 0 ≤ r := dist_nonneg
    calc
      dist q buf[j] = dist q (sortedByDist q V)[j] := hdist_eq
      _ ≤ r := hVj_le
      _ ≤ (1 + ε) * r := by nlinarith

/-- Main theorem of Section 3.3: for any box-bounded `KDTree` and any error tolerance `ε ≥ 0`,
`annKDTreeSearch` returns a `(1 + ε)`-approximate `k`-nearest neighbour list. -/
theorem annKDTreeSearch_isApproxKNN {d : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (q : EuclideanSpace ℝ (Fin d)) (k : ℕ) {t : KDTree d} {box : BoundingBox d}
    (hB : t.BoundedBy box) :
    IsApproxKNN ε q t.points (annKDTreeSearch ε q k t box) k := by
  rw [annKDTreeSearch]
  have hinv := annKDTreeSearchAux_inv hε hB rfl (searchInv_nil ε q k)
  rw [List.append_nil] at hinv
  exact searchInv_implies_isApproxKNN hε hinv

/-- Exactness at `ε = 0` (Section 3.3): setting `ε = 0` turns `annKDTreeSearch` into an exact
`k`-nearest neighbour search on `t.points`. -/
theorem annKDTreeSearch_zero_isExactKNN {d : ℕ} (q : EuclideanSpace ℝ (Fin d)) (k : ℕ)
    {t : KDTree d} {box : BoundingBox d} (hB : t.BoundedBy box) :
    IsExactKNN q t.points (annKDTreeSearch 0 q k t box) k :=
  isExactKNN_iff_isApproxKNN_zero.mp (annKDTreeSearch_isApproxKNN le_rfl q k hB)

/-- Specialization of Section 3.3 ANN search to `k = 1`: returns a single point `p ∈ t.points`
whose distance to `q` is at most `(1 + ε)` times the distance to every point in `t`. -/
theorem annKDTreeSearch_one_approx {d : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (q : EuclideanSpace ℝ (Fin d)) {t : KDTree d} {box : BoundingBox d}
    (hB : t.BoundedBy box) (hne : t.points ≠ []) :
    ∃ p ∈ t.points, annKDTreeSearch ε q 1 t box = [p] ∧
      ∀ x ∈ t.points, dist q p ≤ (1 + ε) * dist q x := by
  have happ := annKDTreeSearch_isApproxKNN hε q 1 hB
  rcases isApproxKNN_iff.mp happ with ⟨hlen, hsub, _, hdist⟩
  have hpos : 0 < t.points.length := List.length_pos_of_ne_nil hne
  have hlen1 : (annKDTreeSearch ε q 1 t box).length = 1 := by
    rw [hlen]
    omega
  cases hres : annKDTreeSearch ε q 1 t box with
  | nil =>
    rw [hres] at hlen1
    simp at hlen1
  | cons p rest =>
    rw [hres] at hlen1 hsub hdist
    have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen1)
    subst hrest
    refine ⟨p, hsub.subset List.mem_cons_self, rfl, fun x hx ↦ ?_⟩
    have h0 := hdist 0 (by simp) (by rw [sortedByDist_length]; exact hpos)
    simp only [List.getElem_cons_zero] at h0
    have hmin_le : dist q ((sortedByDist q t.points)[0]'(by rw [sortedByDist_length]; exact hpos)) ≤
        dist q x := by
      have hx' : x ∈ sortedByDist q t.points := (sortedByDist_perm q t.points).symm.subset hx
      rw [List.mem_iff_getElem] at hx'
      rcases hx' with ⟨i, hi, rfl⟩
      cases i with
      | zero => exact le_rfl
      | succ i' =>
        exact List.pairwise_iff_getElem.mp (sortedByDist_pairwise q t.points) 0 (i' + 1)
          (by rw [sortedByDist_length]; exact hpos) hi (by omega)
    exact h0.trans (mul_le_mul_of_nonneg_left hmin_le (by linarith))

/-- End-to-end pipeline theorem (Sections 2.1, 2.3, and 3.3): building a balanced k-d tree via
`buildKDTree` enclosed in `BoundingBox.ofPoints` and querying with `annKDTreeSearch` yields a
`(1 + ε)`-approximate `k`-NN result for the original dataset `ps`. -/
theorem annKDTreeSearch_built_isApproxKNN {d : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (b : ℕ) (hb : 1 ≤ b) (axis : Fin d) (q : EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (ps : List (EuclideanSpace ℝ (Fin d))) (hne : ps ≠ []) :
    IsApproxKNN ε q ps
      (annKDTreeSearch ε q k (buildKDTree b hb axis ps) (BoundingBox.ofPoints ps hne)) k := by
  have hB := buildKDTree_boundedBy_ofPoints b hb axis ps hne
  have happrox := annKDTreeSearch_isApproxKNN hε q k hB
  exact happrox.of_perm (buildKDTree_points_perm b hb ps axis)

/-- End-to-end exactness at `ε = 0`: the built k-d tree returns an exact `k`-NN list matching
`bruteForceKNN` distances. -/
theorem annKDTreeSearch_built_zero_isExactKNN {d : ℕ}
    (b : ℕ) (hb : 1 ≤ b) (axis : Fin d) (q : EuclideanSpace ℝ (Fin d)) (k : ℕ)
    (ps : List (EuclideanSpace ℝ (Fin d))) (hne : ps ≠ []) :
    IsExactKNN q ps
      (annKDTreeSearch 0 q k (buildKDTree b hb axis ps) (BoundingBox.ofPoints ps hne)) k :=
  isExactKNN_iff_isApproxKNN_zero.mp
    (annKDTreeSearch_built_isApproxKNN le_rfl b hb axis q k ps hne)

/-- Exact subtree-pruning theorem (Section 3.3): at a split node `(axis, cut, l, r)` enclosed in
`box`, when `q axis ≤ cut`, `l` is box-bounded with at least `k ≥ 1` points all within squared
distance `R` of `q`, and the right child box satisfies `R ≤ (1 + ε)^2 * bR.sqDistTo q`,
`annKDTreeSearch` prunes the entire right subtree `r` and visits only the leaves visited inside
`l` (`≤ l.leafCount`). -/
theorem annKDTreeVisitedLeaves_split_prune_right {d : ℕ} {ε R : ℝ} (hε : 0 ≤ ε)
    {q : EuclideanSpace ℝ (Fin d)} {k : ℕ} (hk : 1 ≤ k)
    {axis : Fin d} {cut : ℝ} {l r : KDTree d} {box : BoundingBox d}
    (hlo : box.lo axis ≤ cut) (hhi : cut ≤ box.hi axis)
    (hq : q axis ≤ cut)
    (hBL : l.BoundedBy (box.splitLeft axis cut hlo hhi))
    (hl_card : k ≤ l.points.length)
    (hl_rad : ∀ x ∈ l.points, sqDist q x ≤ R)
    (hfar_ge : R ≤ (1 + ε) ^ 2 * (box.splitRight axis cut hlo hhi).sqDistTo q) :
    annKDTreeVisitedLeaves ε q k (.split axis cut l r) box =
      annKDTreeVisitedLeaves ε q k l (box.splitLeft axis cut hlo hhi) ∧
    annKDTreeVisitedLeaves ε q k (.split axis cut l r) box ≤ l.leafCount := by
  have hsqL : box.sqDistTo q = (box.splitLeft axis cut hlo hhi).sqDistTo q :=
    (BoundingBox.sqDistTo_splitLeft_of_le box axis cut hlo hhi hq).symm
  have hsqR :
      box.sqDistTo q - intervalDist (q axis) (box.lo axis) (box.hi axis) ^ 2 +
          (cut - q axis) ^ 2 =
        (box.splitRight axis cut hlo hhi).sqDistTo q :=
    (BoundingBox.sqDistTo_splitRight_of_le box axis cut hlo hhi hq).symm
  have hbuf₁_eq :
      (annKDTreeSearchWithCount ε q k l (box.splitLeft axis cut hlo hhi) (box.sqDistTo q) []).1 =
        annKDTreeSearch ε q k l (box.splitLeft axis cut hlo hhi) := by
    rw [annKDTreeSearchWithCount_fst, hsqL, annKDTreeSearch]
  have happroxL := annKDTreeSearch_isApproxKNN hε q k hBL
  rcases isApproxKNN_iff.mp happroxL with ⟨hlenL, hsubL, _, _⟩
  have hbuf₁_len : (annKDTreeSearch ε q k l (box.splitLeft axis cut hlo hhi)).length = k := by
    rw [hlenL]
    omega
  have hskip :
      shouldVisitFarBox ε q k ((box.splitRight axis cut hlo hhi).sqDistTo q)
        (annKDTreeSearch ε q k l (box.splitLeft axis cut hlo hhi)) = false := by
    rw [shouldVisitFarBox]
    have hk0 : k ≠ 0 := by omega
    have hnotlt : ¬ (annKDTreeSearch ε q k l (box.splitLeft axis cut hlo hhi)).length < k := by
      omega
    simp only [hk0, hnotlt, ↓reduceIte]
    have hneL : annKDTreeSearch ε q k l (box.splitLeft axis cut hlo hhi) ≠ [] := by
      intro hnil
      rw [hnil, List.length_nil] at hbuf₁_len
      omega
    cases hlast : (annKDTreeSearch ε q k l (box.splitLeft axis cut hlo hhi)).getLast? with
    | none =>
      rw [List.getLast?_eq_none_iff] at hlast
      exact (hneL hlast).elim
    | some worst =>
      rw [decide_eq_false_iff_not, not_lt]
      have hworst_mem : worst ∈ annKDTreeSearch ε q k l (box.splitLeft axis cut hlo hhi) :=
        List.mem_of_getLast? hlast
      have hworst_l : worst ∈ l.points := hsubL.subset hworst_mem
      exact (hl_rad worst hworst_l).trans hfar_ge
  have heq :
      annKDTreeVisitedLeaves ε q k (.split axis cut l r) box =
        annKDTreeVisitedLeaves ε q k l (box.splitLeft axis cut hlo hhi) := by
    rw [annKDTreeVisitedLeaves, annKDTreeSearchWithCount]
    simp only [hlo, hhi, hq, ↓reduceDIte, ↓reduceIte]
    rw [hbuf₁_eq, hsqR, hskip]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [annKDTreeVisitedLeaves, hsqL]
  exact ⟨heq, heq ▸ annKDTreeVisitedLeaves_le_leafCount ε q k l (box.splitLeft axis cut hlo hhi)⟩

end Papers.arxiv_1303_1951
