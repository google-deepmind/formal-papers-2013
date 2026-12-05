module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elias Gonzalez, Laszlo B. Kish, Robert S.
   Balog, Prasad Enjeti, "Information theoretically secure, enhanced Johnson noise based key
   distribution over the smart grid with switched filters", arXiv:1303.3262,
   https://arxiv.org/abs/1303.3262, DOI: https://doi.org/10.1371/journal.pone.0070206. Original
   paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_1303_3262.SwitchedFilter

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# All-to-All Non-Overlapping Key Exchange Protocol and Exact Optimality

Formalizes Section 2.2 of Gonzalez–Kish–Balog–Enjeti (`arXiv:1303.3262`):
host pairs and loop wire segments on the 1D chain `SimpleGraph.pathGraph (N + 1)`, the
overlap conflict graph `overlapGraph N` and fixed-distance induced subgraph `distOverlapGraph N d`,
the nearest-neighbor-first scheduling protocol as an explicit `SimpleGraph.Coloring`, exact
switched-filter realization of every protocol round via `SwitchedFilter.chainGridGraph`, the
midpoint single-loop barrier (`d > N / 2`), and exact per-distance and global optimality
(`chromaticNumber`) via wire-segment congestion cliques.

## Main definitions

- `Papers.arxiv_1303_3262.HostPair`: ordered host pair `(left, right)` with `left < right` on a
  chain of size `N` (`N + 1` hosts).
- `Papers.arxiv_1303_3262.HostPair.loopEdges`, `Papers.arxiv_1303_3262.NonOverlapping`:
  wire segments traversed by a KLJN loop and edge-disjointness of two loops.
- `Papers.arxiv_1303_3262.overlapGraph`, `Papers.arxiv_1303_3262.distOverlapGraph`:
  conflict graphs on all pairs and on distance-`d` pairs.
- `Papers.arxiv_1303_3262.stepKE`, `Papers.arxiv_1303_3262.totalKE`,
  `Papers.arxiv_1303_3262.protocolColoring`, `Papers.arxiv_1303_3262.distProtocolColoring`:
  the paper's distance-by-distance protocol expressed as canonical `SimpleGraph.Coloring`s.
- `Papers.arxiv_1303_3262.roundConfig`: switched-filter box state assignment realizing round
  `(d, r)` on `chainGridGraph`.

## Main results

- `Papers.arxiv_1303_3262.card_hostPair`: a chain of size `N` has `Nat.choose (N + 1) 2`
  unordered pairs of distinct hosts.
- `Papers.arxiv_1303_3262.nonOverlapping_iff`: two loops are edge-disjoint iff one ends at or
  before the other begins (`p.right ≤ q.left ∨ q.right ≤ p.left`).
- `Papers.arxiv_1303_3262.edge_mem_walk_edges_of_mem_loopEdges`: every walk in
  `SimpleGraph.pathGraph (N + 1)` from `p.left` to `p.right` traverses every wire segment in
  `p.loopEdges`.
- `Papers.arxiv_1303_3262.pastMidpoint_single_loop`,
  `Papers.arxiv_1303_3262.pastMidpoint_roundPairs_card`: beyond the midpoint (`2 * d > N`),
  any two distance-`d` loops overlap and at most one loop per KE is possible.
- `Papers.arxiv_1303_3262.roundConfig_realizes_roundPairs`: `roundConfig N d r` realizes
  precisely the pairs scheduled in round `(d, r)` in `chainGridGraph N _ .kljn` while delivering
  power to every host.
- `Papers.arxiv_1303_3262.distOverlapGraph_chromaticNumber`,
  `Papers.arxiv_1303_3262.overlapGraph_chromaticNumber`,
  `Papers.arxiv_1303_3262.totalKE_le_of_coloring`: the protocol achieves the exact minimum
  number of KEs both per distance (`min d (N + 1 - d)`) and globally across all possible
  non-overlapping all-to-all schedules (`((N + 1) / 2) * ((N + 2) / 2)`).
-/

public section

namespace Papers.arxiv_1303_3262

open SimpleGraph

/-- An unordered pair of distinct hosts `{left, right}` on a 1D chain network of size `N`
(`N + 1` hosts indexed `0, …, N`), canonically oriented with `left < right`. -/
@[ext]
structure HostPair (N : ℕ) where
  /-- Left endpoint host index. -/
  left : Fin (N + 1)
  /-- Right endpoint host index. -/
  right : Fin (N + 1)
  /-- Canonical orientation `left < right`. -/
  lt : left < right
  deriving DecidableEq

/-- Equivalence between `HostPair N` and strictly ordered pairs in `Fin (N + 1) × Fin (N + 1)`. -/
def hostPairEquivSubtype (N : ℕ) :
    HostPair N ≃ { x : Fin (N + 1) × Fin (N + 1) // x.1 < x.2 } where
  toFun p := ⟨(p.left, p.right), p.lt⟩
  invFun x := ⟨x.1.1, x.1.2, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeHostPair (N : ℕ) : Fintype (HostPair N) :=
  Fintype.ofEquiv _ (hostPairEquivSubtype N).symm

/-- A chain of size `0` (`1` host) has no distinct host pairs. -/
theorem isEmpty_hostPair_zero : IsEmpty (HostPair 0) :=
  ⟨fun p ↦ by
    have h := p.lt
    have h1 := p.left.isLt
    have h2 := p.right.isLt
    change p.left.val < p.right.val at h
    omega⟩

private def hostPairSuccEquiv (N : ℕ) :
    HostPair (N + 1) ≃ HostPair N ⊕ Fin (N + 1) where
  toFun p :=
    if h : p.right.val < N + 1 then
      Sum.inl ⟨⟨p.left.val, by have := p.lt; change p.left.val < p.right.val at this; omega⟩,
        ⟨p.right.val, h⟩, by change p.left.val < p.right.val; exact p.lt⟩
    else
      Sum.inr ⟨p.left.val, by
        have hlt := p.lt; change p.left.val < p.right.val at hlt
        have hr := p.right.isLt; omega⟩
  invFun
    | Sum.inl p => ⟨p.left.castSucc, p.right.castSucc, by
        change p.left.val < p.right.val; exact p.lt⟩
    | Sum.inr i => ⟨i.castSucc, Fin.last (N + 1), by
        change i.val < N + 1; exact i.isLt⟩
  left_inv p := by
    by_cases h : p.right.val < N + 1
    · simp only [h, ↓reduceDIte]
      ext <;> rfl
    · simp only [h, ↓reduceDIte]
      have hr := p.right.isLt
      ext
      · rfl
      · change N + 1 = p.right.val
        omega
  right_inv x := by
    cases x with
    | inl p =>
      have hp : p.right.val < N + 1 := p.right.isLt
      simp only [Fin.val_castSucc, hp, ↓reduceDIte]
    | inr i =>
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, Fin.val_castSucc, Fin.eta]

/-- Number of unordered pairs of distinct hosts in a chain of size `N` (`N + 1` hosts):
`Nat.choose (N + 1) 2`. -/
theorem card_hostPair (N : ℕ) : Fintype.card (HostPair N) = (N + 1).choose 2 := by
  induction N with
  | zero =>
    have : IsEmpty (HostPair 0) := isEmpty_hostPair_zero
    simp
  | succ N ih =>
    rw [Fintype.card_congr (hostPairSuccEquiv N), Fintype.card_sum, ih, Fintype.card_fin]
    have hch : (N + 1 + 1).choose 2 = (N + 1).choose 1 + (N + 1).choose 2 :=
      Nat.choose_succ_succ (N + 1) 1
    rw [hch, Nat.choose_one_right, add_comm]

namespace HostPair

/-- Distance `right - left` (number of intermediate wire segments) between the two hosts of `p`. -/
def dist {N : ℕ} (p : HostPair N) : ℕ := p.right.val - p.left.val

/-- Explicit formula for `HostPair.dist`. -/
theorem dist_eq_sub {N : ℕ} (p : HostPair N) : p.dist = p.right.val - p.left.val := by rfl

/-- Every host pair has distance at least `1`. -/
theorem dist_pos {N : ℕ} (p : HostPair N) : 1 ≤ p.dist := by
  unfold dist
  have h : p.left.val < p.right.val := p.lt
  omega

/-- Every host pair has distance at most `N`. -/
theorem dist_le {N : ℕ} (p : HostPair N) : p.dist ≤ N := by
  unfold dist
  have hr := p.right.isLt
  omega

/-- Adding `p.dist` to `p.left.val` recovers `p.right.val`. -/
theorem left_add_dist {N : ℕ} (p : HostPair N) : p.left.val + p.dist = p.right.val := by
  unfold dist
  have h : p.left.val < p.right.val := p.lt
  omega

/-- The set of chain wire segments `e : Fin N` (connecting host `e` to host `e + 1`) traversed by
the KLJN loop between `p.left` and `p.right`. -/
def loopEdges {N : ℕ} (p : HostPair N) : Finset (Fin N) :=
  Finset.univ.filter fun e ↦ p.left.val ≤ e.val ∧ e.val < p.right.val

/-- Membership characterization for `p.loopEdges`. -/
theorem mem_loopEdges_iff {N : ℕ} (p : HostPair N) (e : Fin N) :
    e ∈ p.loopEdges ↔ p.left.val ≤ e.val ∧ e.val < p.right.val := by
  simp [loopEdges]

/-- Every KLJN loop traverses at least one wire segment. -/
theorem loopEdges_nonempty {N : ℕ} (p : HostPair N) : p.loopEdges.Nonempty := by
  have hlt : p.left.val < p.right.val := p.lt
  have hr : p.right.val < N + 1 := p.right.isLt
  refine ⟨⟨p.left.val, by omega⟩, ?_⟩
  rw [mem_loopEdges_iff]
  exact ⟨le_rfl, hlt⟩

/-- The number of wire segments traversed by `p` equals `p.dist`. -/
theorem loopEdges_card {N : ℕ} (p : HostPair N) : p.loopEdges.card = p.dist := by
  have hbij : p.loopEdges.card = (Finset.Ico p.left.val p.right.val).card := by
    refine Finset.card_bij (fun e _ ↦ e.val) ?_ ?_ ?_
    · intro e he
      rw [mem_loopEdges_iff] at he
      exact Finset.mem_Ico.mpr he
    · intro e₁ _ e₂ _ h
      exact Fin.ext h
    · intro m hm
      rw [Finset.mem_Ico] at hm
      have hr : p.right.val < N + 1 := p.right.isLt
      refine ⟨⟨m, by omega⟩, ?_, rfl⟩
      rw [mem_loopEdges_iff]
      exact hm
  rw [hbij, Nat.card_Ico, dist]

end HostPair

/-- Every walk in `SimpleGraph.pathGraph (N + 1)` from `p.left` to `p.right` traverses every wire
segment `e ∈ p.loopEdges` as an edge `s(e.castSucc, e.succ)`. -/
theorem edge_mem_walk_edges_of_mem_loopEdges {N : ℕ} (p : HostPair N)
    (w : (pathGraph (N + 1)).Walk p.left p.right) {e : Fin N} (he : e ∈ p.loopEdges) :
    s(e.castSucc, e.succ) ∈ w.edges := by
  rw [HostPair.mem_loopEdges_iff] at he
  have haux : ∀ {u v : Fin (N + 1)} (w : (pathGraph (N + 1)).Walk u v),
      u.val ≤ e.val → e.val < v.val → s(e.castSucc, e.succ) ∈ w.edges := by
    intro u v w
    induction w with
    | nil =>
      intro h1 h2
      omega
    | @cons a b c hadj tail ih =>
      intro ha hc
      rw [pathGraph_adj] at hadj
      rw [Walk.edges_cons]
      by_cases hb : b.val ≤ e.val
      · exact List.mem_cons_of_mem _ (ih hb hc)
      · rw [List.mem_cons]
        left
        have ha_eq : a = e.castSucc := Fin.ext (by change a.val = e.val; omega)
        have hb_eq : b = e.succ := Fin.ext (by change b.val = e.val + 1; omega)
        rw [ha_eq, hb_eq]
  exact haux w he.1 he.2

/-- Two KLJN loops on the 1D chain are non-overlapping iff their wire-segment sets are disjoint
(sharing a common endpoint host is allowed via its separate Left and Right KLJN units). -/
def NonOverlapping {N : ℕ} (p q : HostPair N) : Prop :=
  Disjoint p.loopEdges q.loopEdges

/-- Two KLJN loops are non-overlapping iff one ends at or before the other begins. -/
theorem nonOverlapping_iff {N : ℕ} (p q : HostPair N) :
    NonOverlapping p q ↔ p.right ≤ q.left ∨ q.right ≤ p.left := by
  unfold NonOverlapping
  rw [Finset.disjoint_left]
  constructor
  · intro hdisj
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hqlt, hplt⟩
    change q.left.val < p.right.val at hqlt
    change p.left.val < q.right.val at hplt
    let m := max p.left.val q.left.val
    have hm_lt_N : m < N := by
      have hp := p.right.isLt
      have hq := q.right.isLt
      have hpl : p.left.val < p.right.val := p.lt
      have hql : q.left.val < q.right.val := q.lt
      omega
    let e : Fin N := ⟨m, hm_lt_N⟩
    have hep : e ∈ p.loopEdges := by
      rw [HostPair.mem_loopEdges_iff]
      have hpl : p.left.val < p.right.val := p.lt
      change p.left.val ≤ m ∧ m < p.right.val
      omega
    have heq : e ∈ q.loopEdges := by
      rw [HostPair.mem_loopEdges_iff]
      have hql : q.left.val < q.right.val := q.lt
      change q.left.val ≤ m ∧ m < q.right.val
      omega
    exact hdisj hep heq
  · rintro (h | h) e hep heq
    · rw [HostPair.mem_loopEdges_iff] at hep heq
      change p.right.val ≤ q.left.val at h
      omega
    · rw [HostPair.mem_loopEdges_iff] at hep heq
      change q.right.val ≤ p.left.val at h
      omega

/-- The overlap conflict graph on `HostPair N`: two distinct host pairs are adjacent iff their
KLJN loops share at least one wire segment and thus cannot run in the same KE period. -/
def overlapGraph (N : ℕ) : SimpleGraph (HostPair N) where
  Adj p q := p ≠ q ∧ ¬ NonOverlapping p q
  symm := ⟨fun _ _ ⟨hne, hnov⟩ ↦ ⟨hne.symm, fun h ↦ hnov h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Explicit inequality characterization of adjacency in `overlapGraph N`. -/
theorem overlapGraph_adj_iff {N : ℕ} (p q : HostPair N) :
    (overlapGraph N).Adj p q ↔ p ≠ q ∧ p.left < q.right ∧ q.left < p.right := by
  change (p ≠ q ∧ ¬ NonOverlapping p q) ↔ _
  rw [nonOverlapping_iff]
  push Not
  tauto

/-- The overlap conflict graph restricted to host pairs at distance `d` (`d`-th nearest
neighbors). -/
def distOverlapGraph (N d : ℕ) : SimpleGraph { p : HostPair N // p.dist = d } :=
  (overlapGraph N).induce { p : HostPair N | p.dist = d }

/-- Number of KE periods required for step `d` (`d`-th nearest neighbors) in a chain of size `N`:
`min d (N + 1 - d)` (`arXiv:1303.3262`, Section 2.2). -/
def stepKE (N d : ℕ) : ℕ := min d (N + 1 - d)

/-- Explicit formula for `stepKE N d`. -/
theorem stepKE_eq_min (N d : ℕ) : stepKE N d = min d (N + 1 - d) := by rfl

/-- Cumulative KE round offset prior to step `d`. -/
def stepOffset (N d : ℕ) : ℕ := ∑ k ∈ Finset.Ico 1 d, stepKE N k

/-- Total number of KE periods required by the protocol on a chain of size `N`
(`arXiv:1303.3262`, Section 2.2). -/
def totalKE (N : ℕ) : ℕ := ∑ d ∈ Finset.Icc 1 N, stepKE N d

/-- Symmetry of per-step KE counts: `stepKE N (N + 1 - d) = stepKE N d` for `1 ≤ d ≤ N`. -/
theorem stepKE_symm {N d : ℕ} (hd1 : 1 ≤ d) (hdN : d ≤ N) :
    stepKE N (N + 1 - d) = stepKE N d := by
  unfold stepKE
  omega

/-- Every distance `1 ≤ d ≤ N` requires at least `1` KE period. -/
theorem stepKE_pos {N d : ℕ} (hd1 : 1 ≤ d) (hdN : d ≤ N) : 1 ≤ stepKE N d := by
  unfold stepKE
  omega

/-- For any host pair `p`, `p.left.val % p.dist` lies strictly below `stepKE N p.dist`. -/
theorem mod_dist_lt_stepKE {N : ℕ} (p : HostPair N) :
    p.left.val % p.dist < stepKE N p.dist := by
  unfold stepKE
  have hd_pos : 0 < p.dist := p.dist_pos
  have hmod_lt : p.left.val % p.dist < p.dist := Nat.mod_lt _ hd_pos
  have hmod_le : p.left.val % p.dist ≤ p.left.val := Nat.mod_le _ _
  have hadd : p.left.val + p.dist = p.right.val := p.left_add_dist
  have hr : p.right.val < N + 1 := p.right.isLt
  omega

/-- Monotonicity bound: `stepOffset N d + stepKE N d ≤ stepOffset N d'` whenever `1 ≤ d < d'`. -/
theorem stepOffset_add_stepKE_le (N : ℕ) {d d' : ℕ} (hd1 : 1 ≤ d) (hdd' : d < d') :
    stepOffset N d + stepKE N d ≤ stepOffset N d' := by
  unfold stepOffset
  have hsplit : (∑ k ∈ Finset.Ico 1 d, stepKE N k) + stepKE N d =
      ∑ k ∈ Finset.Ico 1 (d + 1), stepKE N k :=
    (Finset.sum_Ico_succ_top hd1 (stepKE N)).symm
  rw [hsplit, ← Finset.sum_Ico_consecutive (stepKE N) (by omega : 1 ≤ d + 1) hdd']
  exact Nat.le_add_right _ _

/-- Bound relating `stepOffset N d + stepKE N d` to `totalKE N` for `1 ≤ d ≤ N`. -/
theorem stepOffset_add_stepKE_le_totalKE {N d : ℕ} (hd1 : 1 ≤ d) (hdN : d ≤ N) :
    stepOffset N d + stepKE N d ≤ totalKE N := by
  have htot : totalKE N = stepOffset N (N + 1) := by
    unfold totalKE stepOffset
    rfl
  rw [htot]
  exact stepOffset_add_stepKE_le N hd1 (Nat.lt_succ_of_le hdN)

/-- KE round assigned to host pair `p` by the Section 2.2 protocol:
step offset for `p.dist` plus within-step residue class `p.left.val % p.dist`. -/
def protocolRound (N : ℕ) (p : HostPair N) : Fin (totalKE N) :=
  ⟨stepOffset N p.dist + p.left.val % p.dist,
    lt_of_lt_of_le (Nat.add_lt_add_left (mod_dist_lt_stepKE p) _)
      (stepOffset_add_stepKE_le_totalKE p.dist_pos p.dist_le)⟩

/-- Two host pairs assigned the same protocol round have the same distance and the same
left-endpoint residue modulo that distance. -/
theorem dist_and_mod_eq_of_protocolRound_eq {N : ℕ} {p q : HostPair N}
    (h : protocolRound N p = protocolRound N q) :
    p.dist = q.dist ∧ p.left.val % p.dist = q.left.val % q.dist := by
  have hval : stepOffset N p.dist + p.left.val % p.dist =
      stepOffset N q.dist + q.left.val % q.dist := congrArg Fin.val h
  have hdist : p.dist = q.dist := by
    rcases lt_trichotomy p.dist q.dist with hlt | heq | hgt
    · have h1 := mod_dist_lt_stepKE p
      have h2 := stepOffset_add_stepKE_le N p.dist_pos hlt
      omega
    · exact heq
    · have h1 := mod_dist_lt_stepKE q
      have h2 := stepOffset_add_stepKE_le N q.dist_pos hgt
      omega
  refine ⟨hdist, ?_⟩
  rw [hdist] at hval ⊢
  omega

/-- Pairs of equal distance and equal residue modulo that distance are non-overlapping. -/
theorem nonOverlapping_of_dist_eq_mod_eq {N : ℕ} {p q : HostPair N}
    (hdist : p.dist = q.dist) (hmod : p.left.val % p.dist = q.left.val % q.dist)
    (hne : p ≠ q) : NonOverlapping p q := by
  rw [nonOverlapping_iff]
  have hp_add := p.left_add_dist
  have hq_add := q.left_add_dist
  have hne_left : p.left.val ≠ q.left.val := by
    intro hl
    apply hne
    ext
    · exact hl
    · omega
  have hp_div : p.dist * (p.left.val / p.dist) + p.left.val % p.dist = p.left.val :=
    Nat.div_add_mod p.left.val p.dist
  have hq_div : q.dist * (q.left.val / q.dist) + q.left.val % q.dist = q.left.val :=
    Nat.div_add_mod q.left.val q.dist
  rw [← hdist] at hq_div hq_add hmod
  rcases lt_or_gt_of_ne hne_left with hlt | hgt
  · left
    change p.right.val ≤ q.left.val
    have hq_gt : p.left.val / p.dist < q.left.val / p.dist := by nlinarith
    have hq_ge : p.left.val / p.dist + 1 ≤ q.left.val / p.dist := hq_gt
    nlinarith
  · right
    change q.right.val ≤ p.left.val
    have hp_gt : q.left.val / p.dist < p.left.val / p.dist := by nlinarith
    have hp_ge : q.left.val / p.dist + 1 ≤ p.left.val / p.dist := hp_gt
    nlinarith

/-- The Section 2.2 protocol as a valid `SimpleGraph.Coloring` of `overlapGraph N` using
`totalKE N` rounds: every pair of hosts executes in exactly one round, and all loops scheduled in
the same round are pairwise non-overlapping. -/
def protocolColoring (N : ℕ) : (overlapGraph N).Coloring (Fin (totalKE N)) :=
  Coloring.mk (protocolRound N) fun {p q} hadj hcol ↦ by
    have ⟨hdist, hmod⟩ := dist_and_mod_eq_of_protocolRound_eq hcol
    exact hadj.2 (nonOverlapping_of_dist_eq_mod_eq hdist hmod hadj.1)

/-- The step-`d` sub-protocol as a valid `SimpleGraph.Coloring` of `distOverlapGraph N d` using
`stepKE N d` rounds. -/
def distProtocolColoring (N d : ℕ) : (distOverlapGraph N d).Coloring (Fin (stepKE N d)) :=
  Coloring.mk
    (fun p ↦ ⟨p.1.left.val % d, by
      have h := mod_dist_lt_stepKE p.1
      rwa [p.2] at h⟩)
    fun {p q} hadj hcol ↦ by
      have hne : p.1 ≠ q.1 := hadj.1
      have hdist : p.1.dist = q.1.dist := p.2.trans q.2.symm
      have hmod : p.1.left.val % p.1.dist = q.1.left.val % q.1.dist := by
        have hv : p.1.left.val % d = q.1.left.val % d := congrArg Fin.val hcol
        simpa only [p.2, q.2] using hv
      exact hadj.2 (nonOverlapping_of_dist_eq_mod_eq hdist hmod hne)

/-- The set of host pairs scheduled simultaneously in round `(d, r)` of the protocol. -/
def roundPairs (N d r : ℕ) : Finset (HostPair N) :=
  Finset.univ.filter fun p ↦ p.dist = d ∧ p.left.val % d = r

/-- Membership characterization for `roundPairs N d r`. -/
theorem mem_roundPairs_iff {N d r : ℕ} (p : HostPair N) :
    p ∈ roundPairs N d r ↔ p.dist = d ∧ p.left.val % d = r := by
  simp [roundPairs]

/-- Exact count of simultaneous non-overlapping KLJN loops executed in round `(d, r)`:
`(N - r) / d` (`arXiv:1303.3262`, Section 2.2). -/
theorem roundPairs_card {N d r : ℕ} (hd1 : 1 ≤ d) (hdN : d ≤ N) (hr : r < stepKE N d) :
    (roundPairs N d r).card = (N - r) / d := by
  have hr_lt_d : r < d := lt_of_lt_of_le hr (min_le_left _ _)
  have hr_le : r + d ≤ N := by
    have : r < N + 1 - d := lt_of_lt_of_le hr (min_le_right _ _)
    omega
  rw [← Finset.card_range ((N - r) / d)]
  refine Finset.card_bij (fun p _ ↦ p.left.val / d) ?_ ?_ ?_
  · intro p hp
    simp only [roundPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [Finset.mem_range]
    have hadd : p.left.val + d = p.right.val := by rw [← hp.1]; exact p.left_add_dist
    have hdiv : d * (p.left.val / d) + r = p.left.val := by
      rw [← hp.2]; exact Nat.div_add_mod p.left.val d
    have hr_bound : p.right.val ≤ N := Nat.lt_succ_iff.mp p.right.isLt
    have hmul : (p.left.val / d + 1) * d ≤ N - r := by
      rw [Nat.add_mul, one_mul, mul_comm]
      omega
    have hlt_q : p.left.val / d + 1 ≤ (N - r) / d := (Nat.le_div_iff_mul_le hd1).mpr hmul
    omega
  · intro p₁ hp₁ p₂ hp₂ hdiv
    simp only [roundPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    have h1 := Nat.div_add_mod p₁.left.val d
    have h2 := Nat.div_add_mod p₂.left.val d
    rw [hdiv] at h1
    have hleft : p₁.left.val = p₂.left.val := by omega
    have ha1 := p₁.left_add_dist
    have ha2 := p₂.left_add_dist
    ext
    · exact hleft
    · omega
  · intro k hk
    rw [Finset.mem_range] at hk
    have hmul : (k + 1) * d ≤ N - r := (Nat.le_div_iff_mul_le hd1).mp hk
    have hright_le : r + k * d + d ≤ N := by
      rw [Nat.add_mul, one_mul] at hmul
      omega
    let p : HostPair N :=
      ⟨⟨r + k * d, by omega⟩, ⟨r + k * d + d, by omega⟩,
        by change r + k * d < r + k * d + d; omega⟩
    refine ⟨p, ?_, ?_⟩
    · simp only [roundPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · unfold HostPair.dist
        dsimp only [p]
        omega
      · dsimp only [p]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt_d]
    · dsimp only [p]
      rw [Nat.add_mul_div_right _ _ hd1, Nat.div_eq_of_lt hr_lt_d, zero_add]

/-- Step 1 (`d = 1`, nearest neighbors, Figure 7) achieves `N` simultaneous non-overlapping loops
in a single KE period. -/
theorem nearestNeighbor_simultaneous_loops {N : ℕ} (hN : 1 ≤ N) :
    (roundPairs N 1 0).card = N := by
  have hr : 0 < stepKE N 1 := by unfold stepKE; omega
  rw [roundPairs_card le_rfl hN hr]
  simp

/-- Beyond the midpoint (`d > N / 2`, i.e., `N < 2 * d`), any two distinct distance-`d` host pairs
overlap (`arXiv:1303.3262`, Section 2.2: only one loop per KE is possible). -/
theorem pastMidpoint_single_loop {N d : ℕ} (hd : N < 2 * d) {p q : HostPair N}
    (hp : p.dist = d) (hq : q.dist = d) (hne : p ≠ q) :
    (overlapGraph N).Adj p q := by
  rw [overlapGraph_adj_iff]
  have hp_add := p.left_add_dist
  have hq_add := q.left_add_dist
  have hpr := p.right.isLt
  have hqr := q.right.isLt
  refine ⟨hne, ?_, ?_⟩
  · change p.left.val < q.right.val
    omega
  · change q.left.val < p.right.val
    omega

/-- Beyond the midpoint (`N < 2 * d`), every protocol round executes exactly `1` KLJN loop. -/
theorem pastMidpoint_roundPairs_card {N d r : ℕ} (hd : N < 2 * d) (hdN : d ≤ N)
    (hr : r < stepKE N d) : (roundPairs N d r).card = 1 := by
  have hd1 : 1 ≤ d := by omega
  have hr_le : r < N + 1 - d := lt_of_lt_of_le hr (min_le_right _ _)
  rw [roundPairs_card hd1 hdN hr]
  have hge : d ≤ N - r := by omega
  have hlt : N - r < 2 * d := by omega
  have h1 : 1 ≤ (N - r) / d := (Nat.le_div_iff_mul_le hd1).mpr (by omega)
  have h2 : (N - r) / d < 2 := (Nat.div_lt_iff_lt_mul hd1).mpr (by omega)
  omega

/-- Switched-filter box configuration realizing protocol round `(d, r)`: hosts `i` with
`r ≤ i` and `d ∣ (i - r)` are set to `State 2` (active), and all other hosts to `State 1`. -/
def roundConfig (N d r : ℕ) (i : Fin (N + 1)) : HostState :=
  if r ≤ i.val ∧ (i.val - r) % d = 0 then .state2 else .state1

/-- Exact switched-filter realization of every protocol round `(d, r)` (`arXiv:1303.3262`,
Sections 2.1 and 2.2): under `roundConfig N d r`, `(i, rightKLJN)` connects to `(j, leftKLJN)` in
the KLJN band iff `(i, j)` is a host pair scheduled in `roundPairs N d r`. -/
theorem roundConfig_realizes_roundPairs {N d r : ℕ} (hd1 : 1 ≤ d)
    (hr : r < stepKE N d) (i j : Fin (N + 1)) :
    (chainGridGraph N (roundConfig N d r) .kljn).Reachable (i, .rightKLJN) (j, .leftKLJN) ↔
      ∃ h : i < j, HostPair.mk i j h ∈ roundPairs N d r := by
  have hr_lt_d : r < d := lt_of_lt_of_le hr (min_le_left _ _)
  rw [kljn_right_left_reachable_iff]
  have hst2 : ∀ k : Fin (N + 1),
      roundConfig N d r k = .state2 ↔ r ≤ k.val ∧ (k.val - r) % d = 0 := by
    intro k
    unfold roundConfig
    split_ifs with h
    · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
    · constructor
      · intro hc; cases hc
      · intro hk; exact False.elim (h hk)
  have hst1 : ∀ k : Fin (N + 1),
      roundConfig N d r k = .state1 ↔ ¬ (r ≤ k.val ∧ (k.val - r) % d = 0) := by
    intro k
    unfold roundConfig
    split_ifs with h
    · constructor
      · intro hc; cases hc
      · intro hk; exact False.elim (hk h)
    · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  constructor
  · rintro ⟨hij, hci, hcj, hmid⟩
    rw [hst2] at hci hcj
    refine ⟨hij, ?_⟩
    simp only [roundPairs, Finset.mem_filter, Finset.mem_univ, true_and]
    have hlt_val : i.val < j.val := hij
    have hsub_mod : (j.val - i.val) % d = 0 := by
      have hi_div := Nat.div_add_mod (i.val - r) d
      have hj_div := Nat.div_add_mod (j.val - r) d
      have hjeq : j.val - i.val = d * ((j.val - r) / d - (i.val - r) / d) := by
        rw [Nat.mul_sub_left_distrib]
        omega
      rw [hjeq, Nat.mul_mod_right]
    have hge_d : i.val + d ≤ j.val := by
      by_contra hlt_d
      have hpos : 0 < j.val - i.val := by omega
      have hsmall : j.val - i.val < d := by omega
      rw [Nat.mod_eq_of_lt hsmall] at hsub_mod
      omega
    have hdist_eq : j.val - i.val = d := by
      by_contra hne_d
      have hgt_d : i.val + d < j.val := by omega
      let k : Fin (N + 1) := ⟨i.val + d, by have := j.isLt; omega⟩
      have hik : i < k := by change i.val < i.val + d; omega
      have hkj : k < j := by change i.val + d < j.val; exact hgt_d
      have hk1 := (hst1 k).mp (hmid k hik hkj)
      apply hk1
      refine ⟨by dsimp only [k]; omega, ?_⟩
      dsimp only [k]
      rw [show i.val + d - r = (i.val - r) + d by omega, Nat.add_mod_right, hci.2]
    refine ⟨hdist_eq, ?_⟩
    have hi_div := Nat.div_add_mod (i.val - r) d
    have hieq : i.val = r + d * ((i.val - r) / d) := by omega
    rw [hieq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt_d]
  · rintro ⟨hij, hmem⟩
    simp only [roundPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rcases hmem with ⟨hdist, hmod⟩
    unfold HostPair.dist at hdist
    dsimp only at hdist hmod
    have hlt_val : i.val < j.val := hij
    have hi_ge_r : r ≤ i.val := by
      have := Nat.mod_le i.val d
      omega
    have hi_sub : (i.val - r) % d = 0 := by
      have hi_div := Nat.div_add_mod i.val d
      have hieq : i.val - r = d * (i.val / d) := by omega
      rw [hieq, Nat.mul_mod_right]
    have hj_sub : (j.val - r) % d = 0 := by
      rw [show j.val - r = (i.val - r) + d by omega, Nat.add_mod_right, hi_sub]
    refine ⟨hij, (hst2 i).mpr ⟨hi_ge_r, hi_sub⟩, (hst2 j).mpr ⟨by omega, hj_sub⟩, ?_⟩
    intro k hik hkj
    rw [hst1]
    rintro ⟨_, hkmod⟩
    have hki : i.val < k.val := hik
    have hkj' : k.val < j.val := hkj
    have hi_div := Nat.div_add_mod (i.val - r) d
    have hk_div := Nat.div_add_mod (k.val - r) d
    have hdiff : k.val - i.val = d * ((k.val - r) / d - (i.val - r) / d) := by
      rw [Nat.mul_sub_left_distrib]
      omega
    have hq_pos : 1 ≤ (k.val - r) / d - (i.val - r) / d := by
      by_contra h0
      have hzero : (k.val - r) / d - (i.val - r) / d = 0 := by omega
      rw [hzero, mul_zero] at hdiff
      omega
    have hge : d ≤ k.val - i.val := by
      calc
        d = d * 1 := (mul_one d).symm
        _ ≤ d * ((k.val - r) / d - (i.val - r) / d) := Nat.mul_le_mul_left d hq_pos
        _ = k.val - i.val := hdiff.symm
    omega

/-- In every protocol round `(d, r)`, electrical power (`f_p`) connects all `N + 1` hosts
uninterrupted. -/
theorem roundConfig_delivers_power (N d r : ℕ) (i j : Fin (N + 1)) :
    (chainGridGraph N (roundConfig N d r) .power).Reachable (i, .hostPower) (j, .hostPower) :=
  power_connected_between_hosts N (roundConfig N d r) i j

/-- All host pairs whose KLJN loop traverses wire segment `e : Fin N`. -/
def crossingPairs (N : ℕ) (e : Fin N) : Finset (HostPair N) :=
  Finset.univ.filter fun p ↦ e ∈ p.loopEdges

/-- Every set of loops crossing a common wire segment `e` forms a clique in `overlapGraph N`. -/
theorem crossingPairs_isClique (N : ℕ) (e : Fin N) :
    (overlapGraph N).IsClique (crossingPairs N e : Set (HostPair N)) := by
  intro p hp q hq hne
  simp only [Finset.mem_coe, crossingPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
  exact ⟨hne, fun hdisj ↦ Finset.disjoint_left.mp hdisj hp hq⟩

/-- Exact edge-congestion count: `(e + 1) * (N - e)` distinct host pairs cross wire segment
`e : Fin N`. -/
theorem crossingPairs_card (N : ℕ) (e : Fin N) :
    (crossingPairs N e).card = (e.val + 1) * (N - e.val) := by
  have hbij :
      (crossingPairs N e).card =
        (Finset.univ : Finset (Fin (e.val + 1) × Fin (N - e.val))).card := by
    refine Finset.card_bij
      (fun p hp ↦ by
        simp only [crossingPairs, Finset.mem_filter, Finset.mem_univ, true_and,
          HostPair.mem_loopEdges_iff] at hp
        exact (⟨p.left.val, Nat.lt_succ_of_le hp.1⟩,
          ⟨p.right.val - (e.val + 1), by have hr := p.right.isLt; omega⟩))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [crossingPairs, Finset.mem_filter, Finset.mem_univ, true_and,
        HostPair.mem_loopEdges_iff] at hp₁ hp₂
      have h1 : p₁.left.val = p₂.left.val := congrArg (fun x ↦ x.1.val) h
      have h2 : p₁.right.val - (e.val + 1) = p₂.right.val - (e.val + 1) :=
        congrArg (fun x ↦ x.2.val) h
      ext
      · exact h1
      · omega
    · intro ab _
      let a := ab.1
      let b := ab.2
      have ha : a.val ≤ e.val := Nat.lt_succ_iff.mp a.isLt
      have hb : b.val < N - e.val := b.isLt
      have heN : e.val < N := e.isLt
      let p : HostPair N :=
        ⟨⟨a.val, by omega⟩, ⟨e.val + 1 + b.val, by omega⟩, by
          change a.val < e.val + 1 + b.val; omega⟩
      refine ⟨p, ?_, ?_⟩
      · simp only [crossingPairs, Finset.mem_filter, Finset.mem_univ, true_and,
          HostPair.mem_loopEdges_iff]
        dsimp only [p]
        omega
      · ext
        · rfl
        · change e.val + 1 + b.val - (e.val + 1) = b.val
          omega
  rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Exact per-distance optimality: for every `1 ≤ d ≤ N`, the chromatic number of
`distOverlapGraph N d` equals `stepKE N d = min d (N + 1 - d)`. -/
theorem distOverlapGraph_chromaticNumber {N d : ℕ} (hd1 : 1 ≤ d) (hdN : d ≤ N) :
    (distOverlapGraph N d).chromaticNumber = (stepKE N d : ℕ∞) := by
  apply le_antisymm
  · simpa only [Fintype.card_fin] using (distProtocolColoring N d).colorable.chromaticNumber_le
  · let eVal : ℕ := min (d - 1) (N - d)
    have he_lt : eVal < N := by omega
    let e : Fin N := ⟨eVal, he_lt⟩
    let clq : Finset { p : HostPair N // p.dist = d } :=
      Finset.univ.filter fun p ↦ e ∈ p.1.loopEdges
    have hclq : (distOverlapGraph N d).IsClique (clq : Set { p : HostPair N // p.dist = d }) := by
      intro p hp q hq hne
      simp only [Finset.mem_coe, clq, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      have hne' : p.1 ≠ q.1 := fun h ↦ hne (Subtype.ext h)
      exact ⟨hne', fun hdisj ↦ Finset.disjoint_left.mp hdisj hp hq⟩
    have hcard : clq.card = stepKE N d := by
      rw [← Finset.card_range (stepKE N d)]
      refine Finset.card_bij (fun p _ ↦ p.1.left.val) ?_ ?_ ?_
      · intro p hp
        simp only [clq, Finset.mem_filter, Finset.mem_univ, true_and,
          HostPair.mem_loopEdges_iff] at hp
        rw [Finset.mem_range]
        unfold stepKE
        have hadd := p.1.left_add_dist
        have hr := p.1.right.isLt
        dsimp only [e, eVal] at hp
        omega
      · intro p₁ _ p₂ _ hl
        apply Subtype.ext
        have ha1 := p₁.1.left_add_dist
        have ha2 := p₂.1.left_add_dist
        ext
        · exact hl
        · omega
      · intro m hm
        rw [Finset.mem_range] at hm
        unfold stepKE at hm
        let p : HostPair N :=
          ⟨⟨m, by omega⟩, ⟨m + d, by omega⟩, by change m < m + d; omega⟩
        have hpdist : p.dist = d := by unfold HostPair.dist; dsimp only [p]; omega
        refine ⟨⟨p, hpdist⟩, ?_, rfl⟩
        simp only [clq, Finset.mem_filter, Finset.mem_univ, true_and, HostPair.mem_loopEdges_iff]
        dsimp only [p, e, eVal]
        omega
    rw [← hcard]
    exact hclq.card_le_chromaticNumber

/-- Lower bound for step `d`: any valid non-overlapping schedule of all distance-`d` pairs requires
at least `stepKE N d` KE periods. -/
theorem stepKE_le_of_distColoring {N d T : ℕ} (hd1 : 1 ≤ d) (hdN : d ≤ N)
    (c : (distOverlapGraph N d).Coloring (Fin T)) : stepKE N d ≤ T := by
  have hle : (stepKE N d : ℕ∞) ≤ (T : ℕ∞) := by
    rw [← distOverlapGraph_chromaticNumber hd1 hdN]
    simpa only [Fintype.card_fin] using c.colorable.chromaticNumber_le
  exact Nat.cast_le.mp hle

/-- Exact step recurrence for the protocol's total KE count:
`totalKE (N + 1) = totalKE N + (N + 2) / 2`. -/
theorem totalKE_succ (N : ℕ) : totalKE (N + 1) = totalKE N + (N + 2) / 2 := by
  unfold totalKE
  rw [Finset.sum_Icc_succ_top (show 1 ≤ N + 1 by omega)]
  have hpoint : ∀ d ∈ Finset.Icc 1 N,
      stepKE (N + 1) d = stepKE N d + if (N + 1) / 2 < d then 1 else 0 := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    unfold stepKE
    split_ifs <;> omega
  rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib]
  have hcount : (∑ d ∈ Finset.Icc 1 N, if (N + 1) / 2 < d then 1 else 0) = N - (N + 1) / 2 := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one]
    have hfilt : (Finset.Icc 1 N).filter (fun d ↦ (N + 1) / 2 < d) =
        Finset.Icc ((N + 1) / 2 + 1) N := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hfilt, Nat.card_Icc]
    omega
  rw [hcount]
  have hlast : stepKE (N + 1) (N + 1) = 1 := by unfold stepKE; omega
  rw [hlast]
  omega

/-- Unified exact closed form for the total number of KEs across all `N : ℕ`:
`totalKE N = ((N + 1) / 2) * ((N + 2) / 2)`. -/
theorem totalKE_eq_mid_mul (N : ℕ) : totalKE N = ((N + 1) / 2) * ((N + 2) / 2) := by
  induction N with
  | zero =>
    unfold totalKE
    simp
  | succ N ih =>
    rw [totalKE_succ, ih]
    have hstep : (N + 1) / 2 + 1 = (N + 3) / 2 := by omega
    calc
      (N + 1) / 2 * ((N + 2) / 2) + (N + 2) / 2
          = ((N + 1) / 2 + 1) * ((N + 2) / 2) := by ring
      _ = (N + 3) / 2 * ((N + 2) / 2) := by rw [hstep]
      _ = (N + 2) / 2 * ((N + 3) / 2) := mul_comm _ _

/-- Global optimality theorem: for every network size `N : ℕ`, the chromatic number of the full
overlap graph `overlapGraph N` equals `totalKE N`. Even allowing arbitrary mixing of different
distances in the same KE period, no non-overlapping all-to-all schedule can use fewer KEs than
the Section 2.2 protocol. -/
theorem overlapGraph_chromaticNumber (N : ℕ) :
    (overlapGraph N).chromaticNumber = (totalKE N : ℕ∞) := by
  cases N with
  | zero =>
    have : IsEmpty (HostPair 0) := isEmpty_hostPair_zero
    rw [chromaticNumber_eq_zero_of_isEmpty]
    unfold totalKE
    simp
  | succ N =>
    apply le_antisymm
    · simpa only [Fintype.card_fin] using (protocolColoring (N + 1)).colorable.chromaticNumber_le
    · let e : Fin (N + 1) := ⟨(N + 1) / 2, by omega⟩
      have hclq := crossingPairs_isClique (N + 1) e
      have hcard : (crossingPairs (N + 1) e).card = totalKE (N + 1) := by
        rw [crossingPairs_card, totalKE_eq_mid_mul]
        dsimp only [e]
        have h1 : (N + 1) / 2 + 1 = (N + 3) / 2 := by omega
        have h2 : N + 1 - (N + 1) / 2 = (N + 2) / 2 := by omega
        rw [h1, h2, mul_comm]
      rw [← hcard]
      exact hclq.card_le_chromaticNumber

/-- Global lower bound: any valid `T`-KE non-overlapping all-to-all schedule (modeled as a
coloring of `overlapGraph N` by `Fin T`) requires at least `totalKE N` KE periods. -/
theorem totalKE_le_of_coloring {N T : ℕ} (c : (overlapGraph N).Coloring (Fin T)) :
    totalKE N ≤ T := by
  have hle : (totalKE N : ℕ∞) ≤ (T : ℕ∞) := by
    rw [← overlapGraph_chromaticNumber N]
    simpa only [Fintype.card_fin] using c.colorable.chromaticNumber_le
  exact Nat.cast_le.mp hle

end Papers.arxiv_1303_3262
