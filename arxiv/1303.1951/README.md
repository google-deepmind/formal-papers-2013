# Lean 4 Formalization of `arXiv:1303.1951`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical and algorithmic results in Dr. Mohammed Otair,
*"Approximate k-nearest neighbour based spatial clustering using k-d tree"* (`arXiv:1303.1951`),
proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry` and zero megatheorems.

## Source & Attribution

- **Title**: *Approximate k-nearest neighbour based spatial clustering using k-d tree*
- **Author(s)**: Dr. Mohammed Otair
- **Copyright**: Copyright © 2013 Dr. Mohammed Otair (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1303.1951 (`arXiv:1303.1951v1`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all algorithmic constructions, geometric invariants, and correctness
properties described in Sections 1–3 of `arXiv:1303.1951` on Mathlib's canonical Euclidean carrier
`EuclideanSpace ℝ (Fin d)`:

- **Squared Euclidean geometry and axis-aligned bounding boxes** (`Defs.lean`): order equivalence
  between Euclidean distance and squared Euclidean distance, hyperplane–hypersphere lower bounds,
  exact box-to-query distance equality against `Metric.infDist`, and Arya–Mount $O(1)$ incremental
  squared box-distance updates across child box splits.
- **Median partitioning and balanced k-d tree construction** (`Construction.lean`): 50% coordinate
  median split guarantees, balanced recursive construction with cyclic axis selection for both
  leaf-bucket (`KDTree`) and point-per-node (`KDNodeTree`) variants, exact linear node counts
  (`2n - 1` and `n`), height balance, and exact logarithmic heights (`⌈log₂ n⌉` and `⌊log₂ n⌋ + 1`).
- **Brute-force $k$-NN and exact/approximate specifications** (`BruteForce.lean`): brute-force
  $k$-NN search via distance sorting, exactness and $(1 + \varepsilon)$-approximation
  specifications (`IsExactKNN`, `IsApproxKNN`), equivalence at `ε = 0`, partition characterization,
  and batch distance-evaluation counts.
- **Exact and $(1 + \varepsilon)$-approximate k-d tree search** (`KDTreeSearch.lean`): exact
  Section 3.2 `KDNodeTree` nearest-neighbour search with hyperplane pruning (matching brute-force
  1-NN distance), Section 3.3 `KDTree` $(1 + \varepsilon)$-approximate $k$-NN search using
  incremental box-distance updates and $1 / (1 + \varepsilon)$ pruning, exactness at `ε = 0`,
  end-to-end correctness on `buildKDTree`, and a general subtree-pruning leaf-visit theorem.
- **$k$-NN voting, spatial clustering, and 2D/3D witnesses** (`Clustering.lean`): majority-vote
  classification optimality and stability under geometric separation, symmetric $k$-NN proximity
  clustering via Mathlib's `SimpleGraph.ConnectedComponent`, exact ground-truth cluster recovery
  under $(1 + \varepsilon)$-separation, and unconditional non-degenerate 2D and 3D witnesses
  demonstrating strict leaf-pruning speedup (`≤ 2 < 4`) and exact cluster recovery.

Section 4's empirical timing plots (Figures 4.1–4.4, measured on a Pentium 4 workstation using a
modified Visual C++ .NET 2003 ANN implementation) are hardware benchmarks outside pure-math
formalization scope; see `## Formalization Notes` below.

## Module and Result Map

| Source section (`paper.md`) | Lean module | Main declarations (`Papers.arxiv_1303_1951.*`) |
| :--- | :--- | :--- |
| §3.2 (`paper.md:120–126`) Squared distance & hyperplane pruning | `Defs.lean` | `sqDist`, `sqDist_le_iff_dist_le`, `sqDist_lt_iff_dist_lt`, `sqDist_ge_of_le_split`, `sqDist_ge_of_ge_split`, `abs_sub_split_le_dist` |
| §2.3, §3.3 (`paper.md:57, 134–137`) Exact box distance & incremental updates | `Defs.lean` | `BoundingBox`, `BoundingBox.distTo_eq_infDist`, `BoundingBox.sqDistTo_splitLeft`, `BoundingBox.sqDistTo_splitRight`, `BoundingBox.sqDistTo_splitLeft_of_le`, `BoundingBox.sqDistTo_splitRight_of_le`, `BoundingBox.ofPoints` |
| §1, §2.1, §2.3 (`paper.md:26, 39, 57, 64–67`) Median partition, linear space & log height | `Construction.lean` | `medianCoord`, `medianCoord_count_le_half`, `medianCoord_count_ge_half`, `median_partition_balanced`, `buildKDTree`, `buildKDTree_points_perm`, `buildKDTree_boundedBy_ofPoints`, `buildKDTree_nodeCount_one`, `buildKDTree_height_one`, `buildKDTree_isBalanced_one`, `buildKDNodeTree`, `buildKDNodeTree_size`, `buildKDNodeTree_height` |
| §2.1, §3.1 (`paper.md:41, 99–106`) Brute-force $k$-NN & specifications | `BruteForce.lean` | `sortedByDist`, `bruteForceKNN`, `bruteForce1NN`, `IsExactKNN`, `IsApproxKNN`, `isExactKNN_iff_isApproxKNN_zero`, `isExactKNN_iff_partition`, `bruteForceKNN_isExactKNN`, `bruteForce1NN_optimal`, `bruteForceDistEvaluations` |
| §3.2 (`paper.md:110–126`) Exact k-d tree nearest-neighbour search | `KDTreeSearch.lean` | `kdNodeNNSearch`, `kdNodeNNSearch_spec`, `kdNodeNNSearch_build_exact`, `kdNodeNNSearch_build_eq_bruteForce1NN_dist` |
| §3.3 (`paper.md:130–145`) $(1 + \varepsilon)$-ANN k-d tree $k$-NN search & pruning | `KDTreeSearch.lean` | `annKDTreeSearch`, `annKDTreeSearch_isApproxKNN`, `annKDTreeSearch_zero_isExactKNN`, `annKDTreeSearch_one_approx`, `annKDTreeSearch_built_isApproxKNN`, `annKDTreeSearch_built_zero_isExactKNN`, `annKDTreeVisitedLeaves`, `annKDTreeVisitedLeaves_le_leafCount`, `annKDTreeVisitedLeaves_split_prune_right` |
| §1, §2.4, §3, §3.1, §4 (`paper.md:21, 95, 104, 151`) Voting, spatial clustering & 2D/3D witnesses | `Clustering.lean` | `knnMajorityVote`, `knnMajorityVote_maximal`, `annKNN_mem_cluster_of_separated`, `annKDTree_vote_eq_bruteForce_of_separated`, `knnGraph`, `knnGraph_clusters_partition`, `knnGraph_ann_no_cross_cluster_edges`, `knnGraph_ann_reachable_same_cluster`, `knnGraph_ann_exact_recovery`, `witness2D_pruning_strict_speedup`, `witness2D_exact_cluster_recovery`, `witness3D_exact_cluster_recovery` |

## Formalization Notes

- **Empirical evaluation plots (Section 4, `paper.md:147–184`)**: Figures 4.1–4.4 report wall-clock
  execution times in seconds for a C++ ANN implementation on 0.5 MB and 1 MB 2D/3D datasets. Those
  hardware-specific timings are not mathematical theorems and are not formalized. Instead, the
  formalization models exact leaf-visit counts (`annKDTreeVisitedLeaves`), proves that k-d tree
  pruning never visits more leaves than total leaf count (`annKDTreeVisitedLeaves_le_leafCount`),
  establishes a general subtree-pruning condition (`annKDTreeVisitedLeaves_split_prune_right`), and
  gives an unconditional 2D witness (`witness2D_pruning_strict_speedup`) where pruning reduces leaf
  visits strictly below brute-force evaluations (`≤ 2 < 4`).
- **Median partitioning with duplicate coordinates (Section 2.1 `paper.md:39` and Section 3.2
  `paper.md:110`)**: Section 2.1 specifies non-strict coordinate inequalities (`≤ M` / `≥ M`) so
  that the partition satisfies `|PR| = |PL| ± 1`, while Section 3.2 informally speaks of points
  with "smaller" or "larger" coordinate values. The formalization uses non-strict inequalities
  (`x axis ≤ cut` and `cut ≤ x axis`) uniformly in `KDNodeTree.IsValid` and `KDTree.IsValid`,
  guaranteeing balanced splits even when multiple points share a coordinate value without weakening
  hyperplane or bounding-box pruning soundness.
- **Coordinate distance in hyperplane intersection test (Section 3.2, `paper.md:120, 126`)**:
  Section 3.2 informally describes comparing "the difference between the splitting coordinate of
  the search point and current node" with the current best distance, and Step 4 notes that
  implementations compare squared distances. The formalization uses the sign-independent squared
  coordinate difference `(q axis - pt axis) ^ 2 < sqDist q b` (equivalent to
  `|q axis - pt axis| < dist q b`), which is sound on both sides of the splitting hyperplane.
- **Spatial clustering formulation (Sections 1, 2.4, and 3, `paper.md:93–106`)**: Because Section 3
  presents approximate $k$-NN spatial clustering and voting conceptually without fixing a single
  clustering tie-breaking rule, the formalization models both $k$-NN majority-vote classification
  (`knnMajorityVote`) and symmetric $k$-NN spatial clustering via the connected components
  (`SimpleGraph.ConnectedComponent`) of `knnGraph`, proving exact recovery of well-separated
  clusters (`knnGraph_ann_exact_recovery`) instantiated on concrete 2D and 3D datasets
  (`witness2D_exact_cluster_recovery`, `witness3D_exact_cluster_recovery`).
