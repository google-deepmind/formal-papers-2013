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

public import Papers.arxiv_1303_1951.KDTreeSearch
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# $k$-NN Classification Vote, Approximate $k$-NN Spatial Clustering, and 2D/3D Witnesses

Formalization of $k$-NN majority-vote classification (Sections 2.1 and 3.1, Step 4), symmetric
$k$-NN spatial clustering via Mathlib's `SimpleGraph.ConnectedComponent` (Sections 1, 2.4, and 3),
exact cluster-recovery theorems under geometric separation for $(1 + \varepsilon)$-ANN k-d tree
search, and unconditional non-degenerate 2D and 3D witnesses demonstrating strict leaf pruning
over brute force (Sections 1, 3.3, and 4) for Dr. Mohammed Otair,
*"Approximate k-nearest neighbour based spatial clustering using k-d tree"* (`arXiv:1303.1951`).

## Main definitions

- `Papers.arxiv_1303_1951.knnMajorityVote`: majority-vote classifier over the returned $k$
  nearest neighbours (Section 3.1, Step 4).
- `Papers.arxiv_1303_1951.knnGraph`: symmetric $k$-NN proximity `SimpleGraph (Fin n)` whose
  connected components form spatial clusters (Sections 1 and 3).
- `Papers.arxiv_1303_1951.points2D`, `tree2D`, `box2D`, `points3D`: concrete non-degenerate 2D
  and 3D spatial datasets.

## Main results

- `knnMajorityVote_maximal` and `knnMajorityVote_unanimous`: optimality and unanimity of $k$-NN
  majority voting.
- `annKNN_mem_cluster_of_separated` and `annKDTree_vote_eq_bruteForce_of_separated`: on
  well-separated clusters, $(1 + \varepsilon)$-ANN k-d tree search retrieves only in-cluster
  neighbours and matches the brute-force classification vote.
- `knnGraph_ann_no_cross_cluster_edges`, `knnGraph_ann_reachable_same_cluster`, and
  `knnGraph_ann_exact_recovery`: exact recovery of ground-truth spatial clusters via
  `SimpleGraph.ConnectedComponent` of the $(1 + \varepsilon)$-ANN $k$-NN graph.
- `witness2D_pruning_strict_speedup`: unconditional 2D witness proving `annKDTreeVisitedLeaves`
  visits strictly fewer leaves (`2 < 4`) than brute-force distance evaluation.
- `witness2D_exact_cluster_recovery` and `witness3D_exact_cluster_recovery`: unconditional
  joint-hypothesis non-vacuity witnesses on non-degenerate 2D and 3D Euclidean datasets.
-/

public section

namespace Papers.arxiv_1303_1951

/-! ### Majority-vote $k$-NN classification (Sections 2.1 and 3.1, Step 4) -/

/-- Selects a label from `candidates` maximizing multiplicity inside `labels`. -/
private def argmaxVote {α : Type*} [DecidableEq α] (labels : List α) : List α → Option α
  | [] => none
  | [c] => some c
  | c :: rest =>
    match argmaxVote labels rest with
    | none => some c
    | some best => if labels.count best ≤ labels.count c then some c else some best

/-- Majority-vote classification among the returned $k$ nearest neighbours (Section 3.1, Step 4).
-/
def knnMajorityVote {d : ℕ} {α : Type*} [DecidableEq α]
    (label : EuclideanSpace ℝ (Fin d) → α)
    (nbrs : List (EuclideanSpace ℝ (Fin d))) : Option α :=
  argmaxVote (nbrs.map label) (nbrs.map label)

private theorem argmaxVote_spec {α : Type*} [DecidableEq α] (labels : List α) :
    ∀ cs : List α, cs ≠ [] →
      ∃ c ∈ cs, argmaxVote labels cs = some c ∧ ∀ c' ∈ cs, labels.count c' ≤ labels.count c
  | [], hne => (hne rfl).elim
  | [c], _ => ⟨c, List.mem_cons_self, rfl, fun c' hc' ↦ by
      simp only [List.mem_singleton] at hc'
      subst hc'
      exact le_rfl⟩
  | c :: d :: rest, _ => by
      have ih := argmaxVote_spec labels (d :: rest) (List.cons_ne_nil _ _)
      rcases ih with ⟨best, hbest_mem, hbest_eq, hbest_max⟩
      have hstep :
          argmaxVote labels (c :: d :: rest) =
            if labels.count best ≤ labels.count c then some c else some best := by
        simp only [argmaxVote, hbest_eq]
      rw [hstep]
      by_cases hle : labels.count best ≤ labels.count c
      · simp only [hle, ↓reduceIte]
        refine ⟨c, List.mem_cons_self, rfl, fun c' hc' ↦ ?_⟩
        rcases List.mem_cons.mp hc' with rfl | hrest
        · exact le_rfl
        · exact (hbest_max c' hrest).trans hle
      · simp only [hle, ↓reduceIte]
        push Not at hle
        refine ⟨best, List.mem_cons_of_mem _ hbest_mem, rfl, fun c' hc' ↦ ?_⟩
        rcases List.mem_cons.mp hc' with rfl | hrest
        · exact hle.le
        · exact hbest_max c' hrest

/-- On any nonempty neighbour list, `knnMajorityVote` returns a label occurring among the
neighbours whose vote count is maximal over all labels (Section 3.1, Step 4). -/
theorem knnMajorityVote_maximal {d : ℕ} {α : Type*} [DecidableEq α]
    (label : EuclideanSpace ℝ (Fin d) → α)
    {nbrs : List (EuclideanSpace ℝ (Fin d))} (hne : nbrs ≠ []) :
    ∃ c ∈ nbrs.map label, knnMajorityVote label nbrs = some c ∧
      ∀ c' : α, (nbrs.map label).count c' ≤ (nbrs.map label).count c := by
  have hmap_ne : nbrs.map label ≠ [] := by simp [hne]
  rcases argmaxVote_spec (nbrs.map label) (nbrs.map label) hmap_ne with ⟨c, hmem, heq, hmax⟩
  refine ⟨c, hmem, heq, fun c' ↦ ?_⟩
  by_cases hc' : c' ∈ nbrs.map label
  · exact hmax c' hc'
  · rw [List.count_eq_zero.mpr hc']
    exact Nat.zero_le _

/-- Unanimity of $k$-NN majority voting: if all returned neighbours belong to class `c`, then
`knnMajorityVote` outputs `some c`. -/
theorem knnMajorityVote_unanimous {d : ℕ} {α : Type*} [DecidableEq α]
    (label : EuclideanSpace ℝ (Fin d) → α)
    {nbrs : List (EuclideanSpace ℝ (Fin d))} (hne : nbrs ≠ []) {c : α}
    (huniv : ∀ p ∈ nbrs, label p = c) :
    knnMajorityVote label nbrs = some c := by
  rcases knnMajorityVote_maximal label hne with ⟨c₀, hc₀_mem, heq, _⟩
  rw [List.mem_map] at hc₀_mem
  rcases hc₀_mem with ⟨p, hp, rfl⟩
  rwa [huniv p hp] at heq

/-! ### Stability of $(1 + \varepsilon)$-ANN under geometric cluster separation -/

/-- Cluster-separation invariance for $(1 + \varepsilon)$-ANN: if at least `k` reference points
lie within distance `r` of `q`, and every reference point outside cluster `c` lies strictly
farther than `(1 + ε) * r` from `q`, then every point returned by a `(1 + ε)`-approximate `k`-NN
query belongs to cluster `c`. -/
theorem annKNN_mem_cluster_of_separated {d : ℕ} {α : Type*} {ε r : ℝ} (hε : 0 ≤ ε)
    {q : EuclideanSpace ℝ (Fin d)} {ps res S : List (EuclideanSpace ℝ (Fin d))} {k : ℕ}
    {cluster : EuclideanSpace ℝ (Fin d) → α} {c : α}
    (happrox : IsApproxKNN ε q ps res k)
    (hS_sub : S.Subperm ps) (hS_len : k ≤ S.length)
    (hS_rad : ∀ x ∈ S, dist q x ≤ r)
    (hsep : ∀ x ∈ ps, cluster x ≠ c → (1 + ε) * r < dist q x) :
    ∀ p ∈ res, cluster p = c := by
  rcases isApproxKNN_iff.mp happrox with ⟨hlen, hsub, _, hdist⟩
  intro p hp
  have hp_ps : p ∈ ps := hsub.subset hp
  rw [List.mem_iff_getElem] at hp
  rcases hp with ⟨j, hj, rfl⟩
  have hjk : j < k := by
    have := min_le_left k ps.length
    omega
  have hjS : j < (sortedByDist q S).length := by
    rw [sortedByDist_length]
    omega
  have hjs : j < (sortedByDist q ps).length := by
    rw [sortedByDist_length]
    exact lt_of_lt_of_le (lt_of_lt_of_le hjk hS_len) hS_sub.length_le
  have hS_subperm : (sortedByDist q S).Subperm ps :=
    (sortedByDist_perm q S).subperm.trans hS_sub
  have hrank : dist q (sortedByDist q ps)[j] ≤ dist q (sortedByDist q S)[j] :=
    dist_sortedByDist_le_of_subperm q hS_subperm (sortedByDist_pairwise q S) hjS hjs
  have hSj_le : dist q (sortedByDist q S)[j] ≤ r :=
    hS_rad _ ((sortedByDist_perm q S).subset (List.getElem_mem hjS))
  have hp_bound : dist q res[j] ≤ (1 + ε) * r :=
    (hdist j hj hjs).trans (mul_le_mul_of_nonneg_left (hrank.trans hSj_le) (by linarith))
  by_contra hne
  linarith [hsep res[j] hp_ps hne]

/-- Under geometric cluster separation (`k ≥ 1`), the $(1 + \varepsilon)$-ANN k-d tree $k$-NN
classification vote matches the exact brute-force $k$-NN vote identically (Sections 3.1 and 3.3).
-/
theorem annKDTree_vote_eq_bruteForce_of_separated {d : ℕ} {α : Type*} [DecidableEq α]
    {ε r : ℝ} (hε : 0 ≤ ε)
    (b : ℕ) (hb : 1 ≤ b) (axis : Fin d) (q : EuclideanSpace ℝ (Fin d))
    {k : ℕ} (hk : 1 ≤ k) {ps S : List (EuclideanSpace ℝ (Fin d))} (hne : ps ≠ [])
    {cluster : EuclideanSpace ℝ (Fin d) → α} {c : α}
    (hS_sub : S.Subperm ps) (hS_len : k ≤ S.length)
    (hS_rad : ∀ x ∈ S, dist q x ≤ r)
    (hsep : ∀ x ∈ ps, cluster x ≠ c → (1 + ε) * r < dist q x) :
    knnMajorityVote cluster
      (annKDTreeSearch ε q k (buildKDTree b hb axis ps) (BoundingBox.ofPoints ps hne)) =
      some c ∧
    knnMajorityVote cluster (bruteForceKNN q ps k) = some c := by
  have hann := annKDTreeSearch_built_isApproxKNN hε b hb axis q k ps hne
  have hbf : IsApproxKNN ε q ps (bruteForceKNN q ps k) k :=
    (isExactKNN_iff_isApproxKNN_zero.mpr (bruteForceKNN_isExactKNN q ps k)).mono hε
  have hps_len : k ≤ ps.length := hS_len.trans hS_sub.length_le
  have hann_ne :
      annKDTreeSearch ε q k (buildKDTree b hb axis ps) (BoundingBox.ofPoints ps hne) ≠ [] := by
    intro hnil
    rcases isApproxKNN_iff.mp hann with ⟨hlen, _, _, _⟩
    rw [hnil, List.length_nil] at hlen
    omega
  have hbf_ne : bruteForceKNN q ps k ≠ [] := by
    intro hnil
    rcases isApproxKNN_iff.mp hbf with ⟨hlen, _, _, _⟩
    rw [hnil, List.length_nil] at hlen
    omega
  exact ⟨knnMajorityVote_unanimous cluster hann_ne
      (annKNN_mem_cluster_of_separated hε hann hS_sub hS_len hS_rad hsep),
    knnMajorityVote_unanimous cluster hbf_ne
      (annKNN_mem_cluster_of_separated hε hbf hS_sub hS_len hS_rad hsep)⟩

/-! ### Symmetric $k$-NN spatial clustering graph (Sections 1, 2.4, and 3) -/

/-- Symmetric $k$-nearest-neighbour spatial proximity graph on `n` indexed points in
`EuclideanSpace ℝ (Fin d)` (Sections 1 and 3): two distinct points `i` and `j` are adjacent iff
one appears among the other's returned neighbours. Connected components
(`SimpleGraph.ConnectedComponent`) form the induced spatial clusters. -/
def knnGraph {d n : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin d))
    (nbrs : Fin n → List (EuclideanSpace ℝ (Fin d))) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (P j ∈ nbrs i ∨ P i ∈ nbrs j)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization of `knnGraph`. -/
theorem knnGraph_adj_iff {d n : ℕ} {P : Fin n → EuclideanSpace ℝ (Fin d)}
    {nbrs : Fin n → List (EuclideanSpace ℝ (Fin d))} {i j : Fin n} :
    (knnGraph P nbrs).Adj i j ↔ i ≠ j ∧ (P j ∈ nbrs i ∨ P i ∈ nbrs j) :=
  Iff.rfl

/-- Every vertex belongs to a unique connected component of `knnGraph` (partition property of
spatial clustering, Section 1 and Section 2.4). -/
theorem knnGraph_clusters_partition {d n : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin d))
    (nbrs : Fin n → List (EuclideanSpace ℝ (Fin d))) :
    ∀ i : Fin n, ∃! C : (knnGraph P nbrs).ConnectedComponent, i ∈ C.supp := by
  intro i
  refine ⟨(knnGraph P nbrs).connectedComponentMk i, rfl, fun C hC ↦ ?_⟩
  exact (SimpleGraph.ConnectedComponent.mem_supp_iff C i).mp hC |>.symm

/-- Helper converting a subset of `Fin n` into a `Subperm` of `List.ofFn P`. -/
private theorem finset_image_subperm_ofFn {d n : ℕ}
    (P : Fin n → EuclideanSpace ℝ (Fin d)) (s : Finset (Fin n)) :
    ∃ S : List (EuclideanSpace ℝ (Fin d)),
      S.Subperm (List.ofFn P) ∧ S.length = s.card ∧
      ∀ x ∈ S, ∃ j ∈ s, P j = x := by
  have hnd : s.toList.Nodup := Finset.nodup_toList s
  have hsub_idx : s.toList.Subperm (List.finRange n) := by
    rw [List.subperm_iff_count]
    intro i
    by_cases hi : i ∈ s
    · rw [List.count_eq_one_of_mem hnd (Finset.mem_toList.mpr hi),
        List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange i)]
    · rw [List.count_eq_zero.mpr (by simpa using hi)]
      exact Nat.zero_le _
  rcases List.subperm_iff.mp hsub_idx with ⟨l, hlp, hsubl⟩
  refine ⟨s.toList.map P, ?_, ?_, ?_⟩
  · have hofFn : List.ofFn P = (List.finRange n).map P := (List.ofFn_eq_map (f := P))
    rw [hofFn]
    exact List.subperm_iff.mpr ⟨l.map P, hlp.map P, hsubl.map P⟩
  · rw [List.length_map, Finset.length_toList]
  · intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨j, hj, rfl⟩
    exact ⟨j, Finset.mem_toList.mp hj, rfl⟩

/-- No cross-cluster edges under $(1 + \varepsilon)$-ANN (Section 3): if every ground-truth cluster
has at least `k` points, intra-cluster distances are at most `D`, and inter-cluster distances
exceed `(1 + ε) * D`, then no edge of `knnGraph P nbrs` crosses between distinct clusters. -/
theorem knnGraph_ann_no_cross_cluster_edges {d n : ℕ} {α : Type*} [DecidableEq α]
    {ε D : ℝ} (hε : 0 ≤ ε)
    {P : Fin n → EuclideanSpace ℝ (Fin d)} (hP : Function.Injective P)
    {C : Fin n → α} {nbrs : Fin n → List (EuclideanSpace ℝ (Fin d))} {k : ℕ}
    (hann : ∀ i, IsApproxKNN ε (P i) (List.ofFn P) (nbrs i) k)
    (hcard : ∀ i, k ≤ (Finset.univ.filter (fun j ↦ C j = C i)).card)
    (hdiam : ∀ i j, C i = C j → dist (P i) (P j) ≤ D)
    (hsep : ∀ i j, C i ≠ C j → (1 + ε) * D < dist (P i) (P j)) :
    ∀ i j, (knnGraph P nbrs).Adj i j → C i = C j := by
  -- Define a point-level cluster function matching `C` on `range P`.
  have hmem_same : ∀ i j, P j ∈ nbrs i → C j = C i := by
    intro i j hmem
    classical
    let clusterOf : EuclideanSpace ℝ (Fin d) → α :=
      fun x ↦ if h : ∃ m : Fin n, P m = x then C h.choose else C i
    have hcl : ∀ m : Fin n, clusterOf (P m) = C m := by
      intro m
      have hex : ∃ m' : Fin n, P m' = P m := ⟨m, rfl⟩
      simp only [clusterOf, hex, ↓reduceDIte]
      have hchoose := hP hex.choose_spec
      rw [hchoose]
    rcases finset_image_subperm_ofFn P (Finset.univ.filter (fun m ↦ C m = C i)) with
      ⟨S, hS_sub, hS_len, hS_mem⟩
    have hS_rad : ∀ x ∈ S, dist (P i) x ≤ D := by
      intro x hx
      rcases hS_mem x hx with ⟨m, hm, rfl⟩
      rw [Finset.mem_filter] at hm
      exact hdiam i m hm.2.symm
    have hsep_pt : ∀ x ∈ List.ofFn P, clusterOf x ≠ C i → (1 + ε) * D < dist (P i) x := by
      intro x hx hne
      rw [List.mem_ofFn] at hx
      rcases hx with ⟨m, rfl⟩
      rw [hcl m] at hne
      exact hsep i m (Ne.symm hne)
    have hres := annKNN_mem_cluster_of_separated hε (hann i) hS_sub
      (by rw [hS_len]; exact hcard i) hS_rad hsep_pt (P j) hmem
    rwa [hcl j] at hres
  intro i j hadj
  rcases hadj with ⟨_, hji | hij⟩
  · exact (hmem_same i j hji).symm
  · exact hmem_same j i hij

/-- Connected-component purity: under the cluster-separation hypotheses of
`knnGraph_ann_no_cross_cluster_edges`, every connected component of the $(1 + \varepsilon)$-ANN
$k$-NN graph is contained within a single ground-truth cluster. -/
theorem knnGraph_ann_reachable_same_cluster {d n : ℕ} {α : Type*} [DecidableEq α]
    {ε D : ℝ} (hε : 0 ≤ ε)
    {P : Fin n → EuclideanSpace ℝ (Fin d)} (hP : Function.Injective P)
    {C : Fin n → α} {nbrs : Fin n → List (EuclideanSpace ℝ (Fin d))} {k : ℕ}
    (hann : ∀ i, IsApproxKNN ε (P i) (List.ofFn P) (nbrs i) k)
    (hcard : ∀ i, k ≤ (Finset.univ.filter (fun j ↦ C j = C i)).card)
    (hdiam : ∀ i j, C i = C j → dist (P i) (P j) ≤ D)
    (hsep : ∀ i j, C i ≠ C j → (1 + ε) * D < dist (P i) (P j))
    {i j : Fin n} (hreach : (knnGraph P nbrs).Reachable i j) :
    C i = C j := by
  have hno := knnGraph_ann_no_cross_cluster_edges hε hP hann hcard hdiam hsep
  rcases hreach with ⟨w⟩
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (hno _ _ hadj).trans ih

/-- Exact spatial cluster recovery theorem (Sections 1, 2.4, and 3): when each well-separated
ground-truth cluster has size `k`, the connected components of the $(1 + \varepsilon)$-ANN $k$-NN
graph recover the exact ground-truth clusters (`Reachable i j ↔ C i = C j`). -/
theorem knnGraph_ann_exact_recovery {d n : ℕ} {α : Type*} [DecidableEq α]
    {ε D : ℝ} (hε : 0 ≤ ε)
    {P : Fin n → EuclideanSpace ℝ (Fin d)} (hP : Function.Injective P)
    {C : Fin n → α} {nbrs : Fin n → List (EuclideanSpace ℝ (Fin d))} {k : ℕ}
    (hann : ∀ i, IsApproxKNN ε (P i) (List.ofFn P) (nbrs i) k)
    (hcard : ∀ i, (Finset.univ.filter (fun j ↦ C j = C i)).card = k)
    (hdiam : ∀ i j, C i = C j → dist (P i) (P j) ≤ D)
    (hsep : ∀ i j, C i ≠ C j → (1 + ε) * D < dist (P i) (P j))
    (i j : Fin n) :
    (knnGraph P nbrs).Reachable i j ↔ C i = C j := by
  constructor
  · exact knnGraph_ann_reachable_same_cluster hε hP hann (fun m ↦ (hcard m).ge) hdiam hsep
  · intro hC
    by_cases hij : i = j
    · subst hij
      exact SimpleGraph.Reachable.refl i
    · refine SimpleGraph.Adj.reachable ⟨hij, Or.inl ?_⟩
      -- Every element of `nbrs i` has cluster `C i`, `nbrs i` is `Nodup` of length `k`,
      -- and the cluster of `i` has cardinality `k`, so `P j ∈ nbrs i`!
      have hno := knnGraph_ann_no_cross_cluster_edges hε hP hann (fun m ↦ (hcard m).ge) hdiam hsep
      rcases isApproxKNN_iff.mp (hann i) with ⟨hlen, hsub, _, _⟩
      have hofFn_nd : (List.ofFn P).Nodup := by
        rw [List.ofFn_eq_map]
        exact (List.nodup_finRange n).map hP
      have hnbrs_nd : (nbrs i).Nodup := by
        rcases List.subperm_iff.mp hsub with ⟨l, hlp, hsubl⟩
        exact (hlp.nodup_iff.mpr hofFn_nd).sublist hsubl
      have hk_le_n : k ≤ n := by
        calc
          k = (Finset.univ.filter (fun m ↦ C m = C i)).card := (hcard i).symm
          _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
          _ = n := by simp
      have hnbrs_len : (nbrs i).length = k := by
        rw [hlen, List.length_ofFn]
        omega
      -- Map `nbrs i` into the cluster finset and compare cardinalities!
      classical
      let imgSet : Finset (EuclideanSpace ℝ (Fin d)) := (nbrs i).toFinset
      let clusSet : Finset (EuclideanSpace ℝ (Fin d)) :=
        (Finset.univ.filter (fun m ↦ C m = C i)).image P
      have hsub_fin : imgSet ⊆ clusSet := by
        intro x hx
        have hx_nbr : x ∈ nbrs i := List.mem_toFinset.mp hx
        have hx_ofFn : x ∈ List.ofFn P := hsub.subset hx_nbr
        rw [List.mem_ofFn] at hx_ofFn
        rcases hx_ofFn with ⟨m, rfl⟩
        refine Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, ?_⟩, rfl⟩
        by_cases him : i = m
        · rw [him]
        · exact (hno i m ⟨him, Or.inl hx_nbr⟩).symm
      have hcard_img : imgSet.card = k := by
        rw [List.toFinset_card_of_nodup hnbrs_nd, hnbrs_len]
      have hcard_clus : clusSet.card = k := by
        rw [Finset.card_image_of_injective _ hP, hcard i]
      have heq_set : imgSet = clusSet := Finset.eq_of_subset_of_card_le hsub_fin (by omega)
      have hPj_clus : P j ∈ clusSet :=
        Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hC.symm⟩, rfl⟩
      rw [← heq_set] at hPj_clus
      exact List.mem_toFinset.mp hPj_clus

/-! ### Unconditional non-degenerate 2D and 3D witnesses (Sections 1, 3.3, and 4) -/

/-- Helper constructing a 2D point in `EuclideanSpace ℝ (Fin 2)`. -/
def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

/-- Helper constructing a 3D point in `EuclideanSpace ℝ (Fin 3)`. -/
def pt3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x, y, z]

private theorem sqDist_pt2 (x₁ y₁ x₂ y₂ : ℝ) :
    sqDist (pt2 x₁ y₁) (pt2 x₂ y₂) = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [sqDist_eq_dist_sq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [pt2, Real.dist_eq]

private theorem sqDist_pt3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    sqDist (pt3 x₁ y₁ z₁) (pt3 x₂ y₂ z₂) =
      (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 + (z₁ - z₂) ^ 2 := by
  rw [sqDist_eq_dist_sq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  simp [pt3, Real.dist_eq]

/-- Concrete non-degenerate 2D spatial dataset with two well-separated clusters:
`{(0, 0), (1, 1)}` and `{(10, 0), (11, 1)}`. -/
def dataset2D : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => pt2 0 0
  | ⟨1, _⟩ => pt2 1 1
  | ⟨2, _⟩ => pt2 10 0
  | ⟨3, _⟩ => pt2 11 1

/-- Ground-truth binary cluster assignment on `dataset2D`. -/
def cluster2D : Fin 4 → Fin 2
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 1

/-- Explicit 2D bounding box `[0, 11] × [0, 1]` enclosing `dataset2D`. -/
def box2D : BoundingBox 2 where
  lo := ![0, 0]
  hi := ![11, 1]
  le_bounds i := by
    fin_cases i <;> norm_num

/-- Explicit balanced 4-leaf 2D k-d tree on `dataset2D`: splits along `x = 5`, then along
`y = 1/2` in each half. -/
noncomputable def tree2D : KDTree 2 :=
  .split 0 5
    (.split 1 (1 / 2) (.leaf [pt2 0 0]) (.leaf [pt2 1 1]))
    (.split 1 (1 / 2) (.leaf [pt2 10 0]) (.leaf [pt2 11 1]))

/-- `tree2D` is box-bounded by `box2D`. -/
theorem tree2D_boundedBy : tree2D.BoundedBy box2D := by
  rw [tree2D, KDTree.boundedBy_split_iff]
  refine ⟨by simp [box2D], by simp [box2D]; norm_num, ?_, ?_⟩
  · rw [KDTree.boundedBy_split_iff]
    refine ⟨by simp [box2D], by simp [box2D]; norm_num, ?_, ?_⟩
    · rw [KDTree.boundedBy_leaf_iff]
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      rw [BoundingBox.mem_iff]
      intro i
      fin_cases i <;> simp [box2D, pt2]
    · rw [KDTree.boundedBy_leaf_iff]
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      rw [BoundingBox.mem_iff]
      intro i
      fin_cases i <;> simp [box2D, pt2]
      norm_num
  · rw [KDTree.boundedBy_split_iff]
    refine ⟨by simp [box2D], by simp [box2D]; norm_num, ?_, ?_⟩
    · rw [KDTree.boundedBy_leaf_iff]
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      rw [BoundingBox.mem_iff]
      intro i
      fin_cases i <;> simp [box2D, pt2]
      norm_num
    · rw [KDTree.boundedBy_leaf_iff]
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      rw [BoundingBox.mem_iff]
      intro i
      fin_cases i <;> simp [box2D, pt2] <;> norm_num

/-- Strict pruning speedup witness in 2D (Sections 3.3 and 4): querying `tree2D` at `(0, 0)` for
`k = 2` with `ε = 1/2` prunes the distant cluster's entire subtree and visits at most `2` leaves
compared to `4` brute-force distance evaluations. -/
theorem witness2D_pruning_strict_speedup :
    annKDTreeVisitedLeaves (1 / 2) (pt2 0 0) 2 tree2D box2D ≤ 2 ∧
    2 < bruteForceDistEvaluations [pt2 0 0] tree2D.points := by
  constructor
  · rcases KDTree.boundedBy_split_iff.mp tree2D_boundedBy with ⟨hlo0, hhi0, hBL, _⟩
    have hq0 : pt2 0 0 0 ≤ (5 : ℝ) := by simp [pt2]
    have hfar_ge : (2 : ℝ) ≤
        (1 + (1 / 2 : ℝ)) ^ 2 * (box2D.splitRight 0 5 hlo0 hhi0).sqDistTo (pt2 0 0) := by
      have hbox0 : box2D.sqDistTo (pt2 0 0) = 0 := by
        have hmem : pt2 0 0 ∈ box2D := by
          rw [BoundingBox.mem_iff]
          intro i
          fin_cases i <;> simp [box2D, pt2]
        have hle := BoundingBox.sqDistTo_le_sqDist_of_mem (q := pt2 0 0) hmem
        rw [sqDist_self] at hle
        exact le_antisymm hle (box2D.sqDistTo_nonneg _)
      have hint0 : intervalDist (pt2 0 0 0) (box2D.lo 0) (box2D.hi 0) = 0 :=
        intervalDist_eq_zero_of_mem (by simp [pt2, box2D]) (by simp [pt2, box2D])
      rw [BoundingBox.sqDistTo_splitRight_of_le box2D 0 5 hlo0 hhi0 hq0, hbox0, hint0]
      simp only [pt2, Matrix.cons_val_zero]
      norm_num
    have hprune := annKDTreeVisitedLeaves_split_prune_right (ε := 1 / 2) (R := 2)
      (r := .split 1 (1 / 2) (.leaf [pt2 10 0]) (.leaf [pt2 11 1]))
      (by norm_num) (k := 2) (by omega) hlo0 hhi0 hq0 hBL
      (by simp)
      (by
        intro x hx
        simp only [KDTree.points_split, KDTree.points_leaf, List.mem_append,
          List.mem_singleton] at hx
        rcases hx with rfl | rfl <;> rw [sqDist_pt2] <;> norm_num)
      hfar_ge
    simpa only [tree2D, KDTree.leafCount_split, KDTree.leafCount_leaf] using hprune.2
  · rw [bruteForceDistEvaluations_singleton, tree2D]
    simp

/-- Unconditional 2D joint-hypothesis non-vacuity and exact cluster recovery witness for
`knnGraph_ann_exact_recovery` using `annKDTreeSearch` on `buildKDTree` (`k = 2`, `ε = 1/2`). -/
theorem witness2D_exact_cluster_recovery :
    let ps := List.ofFn dataset2D
    have hne : ps ≠ [] := by simp [ps]
    let t := buildKDTree 1 le_rfl 0 ps
    let box := BoundingBox.ofPoints ps hne
    let nbrs := fun i : Fin 4 ↦ annKDTreeSearch (1 / 2) (dataset2D i) 2 t box
    t.height = 2 ∧ t.nodeCount = 7 ∧
    ∀ i j : Fin 4, (knnGraph dataset2D nbrs).Reachable i j ↔ cluster2D i = cluster2D j := by
  intro ps hne t box nbrs
  have hlen : ps.length = 4 := by simp [ps]
  have hh : t.height = 2 := by
    rw [buildKDTree_height_one ps hne 0, hlen]
    decide
  have hn : t.nodeCount = 7 := by
    rw [buildKDTree_nodeCount_one 0 ps hne, hlen]
  refine ⟨hh, hn, ?_⟩
  have hP : Function.Injective dataset2D := by
    intro i j hij
    have h0 : dataset2D i 0 = dataset2D j 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
    fin_cases i <;> fin_cases j <;> simp [dataset2D, pt2] at h0 ⊢
  have hann : ∀ i : Fin 4, IsApproxKNN (1 / 2) (dataset2D i) ps (nbrs i) 2 := fun i ↦
    annKDTreeSearch_built_isApproxKNN (by norm_num) 1 le_rfl 0 (dataset2D i) 2 ps hne
  have hcard : ∀ i : Fin 4, (Finset.univ.filter (fun j ↦ cluster2D j = cluster2D i)).card = 2 := by
    intro i
    fin_cases i <;> decide
  have hdiam : ∀ i j : Fin 4, cluster2D i = cluster2D j → dist (dataset2D i) (dataset2D j) ≤ 2 := by
    intro i j hC
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num), ← sqrt_sqDist]
    apply Real.sqrt_le_sqrt
    fin_cases i <;> fin_cases j <;> simp [cluster2D, dataset2D, sqDist_pt2] at hC ⊢ <;> norm_num
  have hsep : ∀ i j : Fin 4, cluster2D i ≠ cluster2D j →
      (1 + (1 / 2 : ℝ)) * 2 < dist (dataset2D i) (dataset2D j) := by
    intro i j hC
    have h3 : (1 + (1 / 2 : ℝ)) * 2 = Real.sqrt 9 := by
      have : (9 : ℝ) = 3 ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
      norm_num
    rw [h3, ← sqrt_sqDist]
    apply Real.sqrt_lt_sqrt (by norm_num)
    fin_cases i <;> fin_cases j <;> simp [cluster2D, dataset2D, sqDist_pt2] at hC ⊢ <;> norm_num
  exact knnGraph_ann_exact_recovery (by norm_num) hP hann hcard hdiam hsep

/-- Concrete non-degenerate 3D spatial dataset with two well-separated clusters of size 3:
`{(0,0,0), (1,0,0), (0,1,1)}` and `{(20,0,0), (21,0,0), (20,1,1)}`. -/
def dataset3D : Fin 6 → EuclideanSpace ℝ (Fin 3)
  | ⟨0, _⟩ => pt3 0 0 0
  | ⟨1, _⟩ => pt3 1 0 0
  | ⟨2, _⟩ => pt3 0 1 1
  | ⟨3, _⟩ => pt3 20 0 0
  | ⟨4, _⟩ => pt3 21 0 0
  | ⟨5, _⟩ => pt3 20 1 1

/-- Ground-truth binary cluster assignment on `dataset3D`. -/
def cluster3D : Fin 6 → Fin 2
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => 1

/-- Unconditional 3D joint-hypothesis non-vacuity and exact cluster recovery witness (Sections 1
and 4): on `dataset3D` (6 points in `ℝ³`), `buildKDTree` achieves exact height `3 = ⌈log₂ 6⌉` and
exact linear size `11 = 2*6 - 1`, and the `(1 + 1/2)`-ANN `3`-NN graph recovers the exact 3D
clusters. -/
theorem witness3D_exact_cluster_recovery :
    let ps := List.ofFn dataset3D
    have hne : ps ≠ [] := by simp [ps]
    let t := buildKDTree 1 le_rfl 0 ps
    let box := BoundingBox.ofPoints ps hne
    let nbrs := fun i : Fin 6 ↦ annKDTreeSearch (1 / 2) (dataset3D i) 3 t box
    t.height = 3 ∧ t.nodeCount = 11 ∧
    ∀ i j : Fin 6, (knnGraph dataset3D nbrs).Reachable i j ↔ cluster3D i = cluster3D j := by
  intro ps hne t box nbrs
  have hlen : ps.length = 6 := by simp [ps]
  have hh : t.height = 3 := by
    rw [buildKDTree_height_one ps hne 0, hlen]
    decide
  have hn : t.nodeCount = 11 := by
    rw [buildKDTree_nodeCount_one 0 ps hne, hlen]
  refine ⟨hh, hn, ?_⟩
  have hP : Function.Injective dataset3D := by
    intro i j hij
    have h0 : dataset3D i 0 = dataset3D j 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hij
    have h1 : dataset3D i 1 = dataset3D j 1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hij
    fin_cases i <;> fin_cases j <;> simp [dataset3D, pt3] at h0 h1 ⊢
  have hann : ∀ i : Fin 6, IsApproxKNN (1 / 2) (dataset3D i) ps (nbrs i) 3 := fun i ↦
    annKDTreeSearch_built_isApproxKNN (by norm_num) 1 le_rfl 0 (dataset3D i) 3 ps hne
  have hcard : ∀ i : Fin 6, (Finset.univ.filter (fun j ↦ cluster3D j = cluster3D i)).card = 3 := by
    intro i
    fin_cases i <;> decide
  have hdiam : ∀ i j : Fin 6, cluster3D i = cluster3D j → dist (dataset3D i) (dataset3D j) ≤ 2 := by
    intro i j hC
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num), ← sqrt_sqDist]
    apply Real.sqrt_le_sqrt
    fin_cases i <;> fin_cases j <;> simp [cluster3D, dataset3D, sqDist_pt3] at hC ⊢ <;> norm_num
  have hsep : ∀ i j : Fin 6, cluster3D i ≠ cluster3D j →
      (1 + (1 / 2 : ℝ)) * 2 < dist (dataset3D i) (dataset3D j) := by
    intro i j hC
    have h3 : (1 + (1 / 2 : ℝ)) * 2 = Real.sqrt 9 := by
      have : (9 : ℝ) = 3 ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
      norm_num
    rw [h3, ← sqrt_sqDist]
    apply Real.sqrt_lt_sqrt (by norm_num)
    fin_cases i <;> fin_cases j <;> simp [cluster3D, dataset3D, sqDist_pt3] at hC ⊢ <;> norm_num
  exact knnGraph_ann_exact_recovery (by norm_num) hP hann hcard hdiam hsep

end Papers.arxiv_1303_1951
