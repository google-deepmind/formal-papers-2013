module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songjian Lu, Xinghua Lu, "An exact
   algorithm with the time complexity of $O^*(1.299^m)$ for the weighed mutually exclusive set
   cover problem", arXiv:1302.5820, https://arxiv.org/abs/1302.5820. Original paper copyright
   (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1302_5820.Algorithm
public import Papers.arxiv_1302_5820.StackAlg
import CslibFrontier.Foundations.Data.List.EraseDupsBy

/-!
# Evaluation Correspondence Between `wmescScheme` and `IsAlg1Tree` (Section 3)

Establishes the semantic correspondence between the executable stack-recursion scheme
`wmescScheme` (`StackAlg.lean`) and the combinatorial search-tree specification `IsAlg1Tree`
(`Algorithm.lean`), proving that `wmescScheme` terminates on every reachable valid subproblem with
a solution matching `SearchTree.bestCover (rootWeight W)`, node count `N ≤ t.nodes`, and stack
depth `H ≤ t.depth`.

## Main definitions

* `Papers.arxiv_1302_5820.nodeGround`, `nodeFamily`, `ValidNode`: combinatorial interpretation
  and well-formedness invariant for list-represented `AlgNode` states.
* `Papers.arxiv_1302_5820.rootWeight`: weight function induced by the minimum-weight
  representatives in `rootNode W`.
* `Papers.arxiv_1302_5820.wmescInv`, `MatchesVal`: stack-machine invariant and value
  correspondence predicate.

## Main results

* `Papers.arxiv_1302_5820.validNode_rootNode`, `rootNode_entry_spec`,
  `rootNode_covers_nonempty`: preprocessing `rootNode W` produces a valid node preserving exact
  coverability and minimum cover weight.
* `Papers.arxiv_1302_5820.wmescScheme_eval`: every reachable valid node evaluates via
  `wmescScheme.Eval` to a solution matching an `IsAlg1Tree` search tree within `t.nodes` nodes and
  `t.depth` stack depth.
-/

public section

namespace Papers.arxiv_1302_5820

open Cslib.Complexity Cslib.Algorithms.StackRecursion
open scoped NNReal

/-! ### Semantic Correspondence for `AlgNode` -/

/-- Ground set `Finset ℕ` represented by an `AlgNode`. -/
@[expose] def nodeGround (x : AlgNode) : Finset ℕ := x.1.toFinset

/-- Subset family `Finset (Finset ℕ)` represented by an `AlgNode`. -/
@[expose] def nodeFamily (x : AlgNode) : Finset (Finset ℕ) :=
  (x.2.map fun e => e.1.2.toFinset).toFinset

/-- Well-formedness invariant on a list-represented subproblem `x : AlgNode`. -/
@[expose] def ValidNode (x : AlgNode) : Prop :=
  x.1.Nodup ∧
    (∀ e ∈ x.2, e.1.2.Nodup ∧ e.1.2 ≠ [] ∧ ∀ u ∈ e.1.2, u ∈ x.1) ∧
    (x.2.map fun e => e.1.2.toFinset).Nodup ∧
    (x.2.map fun e => e.1.1).Nodup

/-- For a valid node, `nodeFamily x` has cardinality `x.2.length`. -/
theorem nodeFamily_card {x : AlgNode} (hx : ValidNode x) :
    (nodeFamily x).card = x.2.length := by
  unfold nodeFamily
  rw [List.toFinset_card_of_nodup hx.2.2.1, List.length_map]

/-- Every subset in `nodeFamily x` is a subset of `nodeGround x`. -/
theorem nodeFamily_subset_ground {x : AlgNode} (hx : ValidNode x) :
    ∀ T ∈ nodeFamily x, T ⊆ nodeGround x := by
  intro T hT u hu
  rw [nodeFamily, List.mem_toFinset, List.mem_map] at hT
  obtain ⟨e, he, rfl⟩ := hT
  exact List.mem_toFinset.mpr ((hx.2.1 e he).2.2 u (List.mem_toFinset.mp hu))

/-- Entries in a valid node are uniquely determined by their element `Finset`. -/
theorem node_entry_unique {x : AlgNode} (hx : ValidNode x) {e₁ e₂ : AlgEntry}
    (h1 : e₁ ∈ x.2) (h2 : e₂ ∈ x.2) (heq : e₁.1.2.toFinset = e₂.1.2.toFinset) : e₁ = e₂ := by
  obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp h1
  obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp h2
  have hnd := hx.2.2.1
  rw [List.nodup_iff_injective_getElem] at hnd
  have hiEq : (⟨i₁, by simpa using hi₁⟩ : Fin (x.2.map fun e => e.1.2.toFinset).length) =
      ⟨i₂, by simpa using hi₂⟩ := hnd (by simpa using heq)
  have hval : i₁ = i₂ := congrArg Fin.val hiEq
  subst hval; rfl

private theorem listDisjoint_eq_true_iff (A B : List ℕ) :
    listDisjoint A B = true ↔ Disjoint A.toFinset B.toFinset := by
  rw [listDisjoint_eq_true, Finset.disjoint_left]
  simp only [List.mem_toFinset]

private theorem listSubset_eq_true_iff (A B : List ℕ) :
    listSubset A B = true ↔ A.toFinset ⊆ B.toFinset := by
  rw [listSubset_eq_true, Finset.subset_iff]
  simp only [List.mem_toFinset]

private theorem listSetEq_eq_true_iff (A B : List ℕ) :
    listSetEq A B = true ↔ A.toFinset = B.toFinset := by
  rw [listSetEq_eq_true, Finset.Subset.antisymm_iff, Finset.subset_iff, Finset.subset_iff]
  simp only [List.mem_toFinset]

private theorem validNode_filter {x : AlgNode} (hx : ValidNode x) (p : AlgEntry → Bool) :
    ValidNode (x.1, x.2.filter p) := by
  have hsub : (x.2.filter p).Sublist x.2 := List.filter_sublist
  exact ⟨hx.1, fun e he => hx.2.1 e (hsub.subset he),
    hx.2.2.1.sublist (hsub.map _), hx.2.2.2.sublist (hsub.map _)⟩

private theorem validNode_remove {x : AlgNode} (hx : ValidNode x) (S : List ℕ) :
    ValidNode (listRemoveGround x.1 S, listRemoveFamily x.2 S) := by
  have hsubX := listRemoveGround_sublist x.1 S
  have hsubF := listRemoveFamily_sublist x.2 S
  refine ⟨hx.1.sublist hsubX, fun e he => ?_,
    hx.2.2.1.sublist (hsubF.map _), hx.2.2.2.sublist (hsubF.map _)⟩
  have he' := mem_listRemoveFamily.mp he
  have hbase := hx.2.1 e he'.1
  refine ⟨hbase.1, hbase.2.1, fun u hu => ?_⟩
  rw [mem_listRemoveGround]
  have hdisj := (listDisjoint_eq_true_iff e.1.2 S).mp he'.2
  exact ⟨hbase.2.2 u hu, fun huS =>
    Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hu) (List.mem_toFinset.mpr huS)⟩

private theorem sublist_toFinset_card_eq {F l : List AlgEntry}
    (hnd : (F.map fun e => e.1.2.toFinset).Nodup) (hl : l.Sublist F) :
    (l.map fun e => e.1.2.toFinset).toFinset.card = l.length := by
  have hnd' : (l.map fun e => e.1.2.toFinset).Nodup := hnd.sublist (hl.map _)
  rw [List.toFinset_card_of_nodup hnd', List.length_map]

private theorem listNeighbor_toFinset (x : AlgNode) (u : ℕ) :
    ((listNeighbor x.2 u).map fun e => e.1.2.toFinset).toFinset = neighbor (nodeFamily x) u := by
  ext S
  simp only [nodeFamily, mem_neighbor, List.mem_toFinset, List.mem_map, mem_listNeighbor]
  constructor
  · rintro ⟨e, ⟨he, hu⟩, rfl⟩
    exact ⟨⟨e, he, rfl⟩, List.mem_toFinset.mpr hu⟩
  · rintro ⟨⟨e, he, rfl⟩, hu⟩
    exact ⟨e, ⟨he, List.mem_toFinset.mp hu⟩, rfl⟩

private theorem listDegree_eq {x : AlgNode} (hx : ValidNode x) (u : ℕ) :
    listDegree x.2 u = degree (nodeFamily x) u := by
  rw [listDegree_eq_length, ← card_neighbor, ← listNeighbor_toFinset x u]
  exact (sublist_toFinset_card_eq hx.2.2.1 (listNeighbor_sublist x.2 u)).symm

private theorem listPartner_toFinset (x : AlgNode) (u : ℕ) :
    (listPartner x.2 u).toFinset = partner (nodeFamily x) u := by
  ext y
  simp only [List.mem_toFinset, mem_listPartner, mem_partner, nodeFamily, List.mem_map]
  constructor
  · rintro ⟨e, he, hu, hy⟩
    exact ⟨e.1.2.toFinset, ⟨e, he, rfl⟩, List.mem_toFinset.mpr hu, List.mem_toFinset.mpr hy⟩
  · rintro ⟨S, ⟨e, he, rfl⟩, hu, hy⟩
    exact ⟨e, he, List.mem_toFinset.mp hu, List.mem_toFinset.mp hy⟩

private theorem listNeighborOut_toFinset (x : AlgNode) (u y : ℕ) :
    ((listNeighborOut x.2 u y).map fun e => e.1.2.toFinset).toFinset =
      neighborOut (nodeFamily x) u y := by
  ext S
  simp only [nodeFamily, mem_neighborOut, List.mem_toFinset, List.mem_map, mem_listNeighborOut]
  constructor
  · rintro ⟨e, ⟨he, hy, hu⟩, rfl⟩
    exact ⟨⟨e, he, rfl⟩, List.mem_toFinset.mpr hy, by simpa using hu⟩
  · rintro ⟨⟨e, he, rfl⟩, hy, hu⟩
    exact ⟨e, ⟨he, List.mem_toFinset.mp hy, by simpa using hu⟩, rfl⟩

private theorem listDegreeOut_eq {x : AlgNode} (hx : ValidNode x) (u y : ℕ) :
    listDegreeOut x.2 u y = degreeOut (nodeFamily x) u y := by
  rw [listDegreeOut_eq_length, ← card_neighborOut, ← listNeighborOut_toFinset x u y]
  exact (sublist_toFinset_card_eq hx.2.2.1 (listNeighborOut_sublist x.2 u y)).symm

private theorem listNeighborIn_toFinset (x : AlgNode) (u y : ℕ) :
    ((listNeighborIn x.2 u y).map fun e => e.1.2.toFinset).toFinset =
      neighborIn (nodeFamily x) u y := by
  ext S
  simp only [nodeFamily, mem_neighborIn, List.mem_toFinset, List.mem_map, mem_listNeighborIn]
  constructor
  · rintro ⟨e, ⟨he, hu, hy⟩, rfl⟩
    exact ⟨⟨e, he, rfl⟩, List.mem_toFinset.mpr hu, List.mem_toFinset.mpr hy⟩
  · rintro ⟨⟨e, he, rfl⟩, hu, hy⟩
    exact ⟨e, ⟨he, List.mem_toFinset.mp hu, List.mem_toFinset.mp hy⟩, rfl⟩

private theorem listRemoveGround_toFinset (X S : List ℕ) :
    (listRemoveGround X S).toFinset = X.toFinset \ S.toFinset := by
  ext u
  simp only [Finset.mem_sdiff, List.mem_toFinset, mem_listRemoveGround]

private theorem listRemoveFamily_toFinset (x : AlgNode) (S : List ℕ) :
    ((listRemoveFamily x.2 S).map fun e => e.1.2.toFinset).toFinset =
      removeSetFamily (nodeFamily x) S.toFinset := by
  ext T
  simp only [nodeFamily, mem_removeSetFamily, List.mem_toFinset, List.mem_map,
    mem_listRemoveFamily, listDisjoint_eq_true_iff]
  constructor
  · rintro ⟨e, ⟨he, hdisj⟩, rfl⟩
    exact ⟨⟨e, he, rfl⟩, hdisj.symm⟩
  · rintro ⟨⟨e, he, rfl⟩, hdisj⟩
    exact ⟨e, ⟨he, hdisj.symm⟩, rfl⟩

private theorem find?_argmin_some {α : Type*} {L : List α} (hL : L ≠ [])
    (f : α → ℕ) :
    ∃ a, (L.find? fun u => L.all fun v => decide (f u ≤ f v)) = some a ∧
      a ∈ L ∧ ∀ v ∈ L, f a ≤ f v := by
  classical
  have hne : L.toFinset.Nonempty := by
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil L hL
    exact ⟨u, List.mem_toFinset.mpr hu⟩
  obtain ⟨u₀, hu₀, hmin⟩ := Finset.exists_min_image L.toFinset f hne
  have hex : ∃ u ∈ L, (L.all fun v => decide (f u ≤ f v)) = true := by
    refine ⟨u₀, List.mem_toFinset.mp hu₀, List.all_eq_true.mpr fun v hv => ?_⟩
    exact decide_eq_true (hmin v (List.mem_toFinset.mpr hv))
  cases hfind : L.find? fun u => L.all fun v => decide (f u ≤ f v) with
  | none =>
    obtain ⟨u, hu, hall⟩ := hex
    exact absurd (List.find?_eq_none.mp hfind u hu) (by simp [hall])
  | some a =>
    have ha := List.mem_of_find?_eq_some hfind
    have hall := List.find?_some hfind
    refine ⟨a, rfl, ha, fun v hv => of_decide_eq_true (List.all_eq_true.mp hall v hv)⟩

private theorem find?_argmax_some {α : Type*} {L : List α} (hL : L ≠ [])
    (f : α → ℕ) :
    ∃ a, (L.find? fun u => L.all fun v => decide (f v ≤ f u)) = some a ∧
      a ∈ L ∧ ∀ v ∈ L, f v ≤ f a := by
  classical
  have hne : L.toFinset.Nonempty := by
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil L hL
    exact ⟨u, List.mem_toFinset.mpr hu⟩
  obtain ⟨u₀, hu₀, hmax⟩ := Finset.exists_max_image L.toFinset f hne
  have hex : ∃ u ∈ L, (L.all fun v => decide (f v ≤ f u)) = true := by
    refine ⟨u₀, List.mem_toFinset.mp hu₀, List.all_eq_true.mpr fun v hv => ?_⟩
    exact decide_eq_true (hmax v (List.mem_toFinset.mpr hv))
  cases hfind : L.find? fun u => L.all fun v => decide (f v ≤ f u) with
  | none =>
    obtain ⟨u, hu, hall⟩ := hex
    exact absurd (List.find?_eq_none.mp hfind u hu) (by simp [hall])
  | some a =>
    have ha := List.mem_of_find?_eq_some hfind
    have hall := List.find?_some hfind
    refine ⟨a, rfl, ha, fun v hv => of_decide_eq_true (List.all_eq_true.mp hall v hv)⟩

/-! ### Exact Correspondence Between `WeightedSetSystem` and `rootNode` -/

/-- Root weight function on `Finset ℕ` induced by the minimum-weight representatives in
`rootNode W`. -/
@[expose] noncomputable def rootWeight (W : WeightedSetSystem) (S : Finset ℕ) : ℝ≥0 :=
  ((rootNode W).2.find? fun e => decide (e.1.2.toFinset = S)).elim 0 fun e => (e.2 : ℝ≥0)

/-- Membership in `(rootNode W).1` agrees with membership in `W.ground`. -/
theorem rootNode_ground_mem (W : WeightedSetSystem) (u : ℕ) :
    u ∈ (rootNode W).1 ↔ u ∈ W.ground :=
  List.mem_eraseDupsBy_eq

/-- The ground set of `rootNode W` equals `W.ground.toFinset`. -/
theorem rootNode_ground_toFinset (W : WeightedSetSystem) :
    nodeGround (rootNode W) = W.ground.toFinset := by
  ext u; simp [nodeGround, rootNode_ground_mem]

private theorem zipIdx_map_snd_nodup {α : Type*} (l : List α) :
    (l.zipIdx.map Prod.snd).Nodup := by
  have h : l.zipIdx.map Prod.snd = List.range l.length := by
    have hgen : ∀ (k : ℕ) (xs : List α), (xs.zipIdx k).map Prod.snd = List.range' k xs.length := by
      intro k xs
      induction xs generalizing k with
      | nil => simp
      | cons a t ih => simp [List.zipIdx_cons, List.range'_succ, ih]
    simpa only [List.range_eq_range'] using hgen 0 l
  rw [h]
  exact List.nodup_range

private def rootRaw (W : WeightedSetSystem) : List AlgEntry :=
  (W.sets.zipIdx.filter fun p =>
    !p.1.elements.isEmpty && p.1.elements.all fun u => decide (u ∈ W.ground)).map
      fun p => ((p.2, p.1.elements.eraseDupsBy fun a b => decide (a = b)), p.1.weight)

private def rootBest (W : WeightedSetSystem) : List AlgEntry :=
  (rootRaw W).filter fun e =>
    (rootRaw W).all fun e' => !listSetEq e.1.2 e'.1.2 || decide (e.2 ≤ e'.2)

private theorem mem_rootRaw_of_valid (W : WeightedSetSystem) (i : Fin W.sets.length)
    (hne : W.sets[i].elements ≠ []) (hsub : ∀ u ∈ W.sets[i].elements, u ∈ W.ground) :
    ((i.1, W.sets[i].elements.eraseDupsBy fun a b => decide (a = b)),
      W.sets[i].weight) ∈ rootRaw W := by
  refine List.mem_map.mpr ⟨(W.sets[i], i.1), List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
  · rw [List.mem_zipIdx_iff_getElem?]; simp
  · simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true, decide_eq_true_eq]
    exact ⟨hne, hsub⟩

/-- Preprocessing `rootNode W` always produces a `ValidNode`. -/
theorem validNode_rootNode (W : WeightedSetSystem) : ValidNode (rootNode W) := by
  have hsub1 : (rootNode W).2.Sublist (rootBest W) := List.eraseDupsBy_sublist (rootBest W)
  have hsub2 : (rootBest W).Sublist (rootRaw W) := List.filter_sublist
  have hsub : (rootNode W).2.Sublist (rootRaw W) := hsub1.trans hsub2
  refine ⟨List.nodup_eraseDupsBy_eq W.ground, ?_, ?_, ?_⟩
  · intro e he
    have heraw := hsub.subset he
    rw [rootRaw, List.mem_map] at heraw
    obtain ⟨⟨s, i⟩, hfilt, rfl⟩ := heraw
    rw [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hfilt
    refine ⟨List.nodup_eraseDupsBy_eq s.elements, ?_, fun u hu => ?_⟩
    · intro hemp
      have hne : s.elements ≠ [] := by
        intro h; simp [h] at hfilt
      obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
      have hv' : v ∈ s.elements.eraseDupsBy fun a b => decide (a = b) :=
        List.mem_eraseDupsBy_eq.mpr hv
      dsimp only at hemp
      rw [hemp] at hv'; simp at hv'
    · rw [rootNode_ground_mem]
      exact of_decide_eq_true (hfilt.2.2 u (List.mem_eraseDupsBy_eq.mp hu))
  · have hpw :=
      List.pairwise_eraseDupsBy (r := fun e₁ e₂ : AlgEntry => listSetEq e₁.1.2 e₂.1.2)
        (rootBest W)
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine hpw.imp fun h heq => ?_
    have ht : listSetEq _ _ = true := (listSetEq_eq_true_iff _ _).mpr heq.symm
    rw [ht] at h; cases h
  · have hnd_raw : ((rootRaw W).map fun e => e.1.1).Nodup := by
      have hmap : (rootRaw W).map (fun e => e.1.1) =
          (W.sets.zipIdx.filter fun p =>
            !p.1.elements.isEmpty && p.1.elements.all fun u => decide (u ∈ W.ground)).map
              Prod.snd := by
        simp [rootRaw, List.map_map]
      rw [hmap]
      exact (zipIdx_map_snd_nodup W.sets).sublist (List.filter_sublist.map _)
    exact hnd_raw.sublist (hsub.map _)

/-- `rootNode W` has at most `W.sets.length` sets. -/
theorem rootNode_length_le (W : WeightedSetSystem) :
    (rootNode W).2.length ≤ W.sets.length := by
  have h1 : (rootNode W).2.length ≤ (rootBest W).length :=
    (List.eraseDupsBy_sublist (rootBest W)).length_le
  have h2 : (rootBest W).length ≤ (rootRaw W).length := List.length_filter_le _ _
  have h3 : (rootRaw W).length ≤ W.sets.length := by
    simp only [rootRaw, List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  omega

/-- Every entry in `rootNode W` corresponds to a minimum-weight set in `W`. -/
theorem rootNode_entry_spec (W : WeightedSetSystem) {e : AlgEntry}
    (he : e ∈ (rootNode W).2) :
    ∃ hi : e.1.1 < W.sets.length,
      e.1.2.toFinset = (W.sets[e.1.1]'hi).elements.toFinset ∧
      e.2 = (W.sets[e.1.1]'hi).weight ∧
      ∀ i : Fin W.sets.length,
        W.sets[i].elements.toFinset = e.1.2.toFinset → e.2 ≤ W.sets[i].weight := by
  have hebest : e ∈ rootBest W := (List.eraseDupsBy_sublist (rootBest W)).subset he
  have hbf := List.mem_filter.mp hebest
  have heraw := hbf.1
  rw [rootRaw, List.mem_map] at heraw
  obtain ⟨⟨s, idx⟩, hfilt, rfl⟩ := heraw
  have hmem_zip := (List.mem_filter.mp hfilt).1
  rw [List.mem_zipIdx_iff_getElem?] at hmem_zip
  have hidx_lt : idx < W.sets.length := by
    by_contra hge
    simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hmem_zip
  have hs_eq : W.sets[idx]'hidx_lt = s := by
    rw [List.getElem?_eq_getElem hidx_lt] at hmem_zip
    exact Option.some.inj hmem_zip
  have hfin : (s.elements.eraseDupsBy fun a b => decide (a = b)).toFinset =
      (W.sets[idx]'hidx_lt).elements.toFinset := by
    ext u; simp [hs_eq, List.mem_eraseDupsBy_eq]
  refine ⟨hidx_lt, hfin, by simp [hs_eq], fun i hiEq => ?_⟩
  dsimp only at hiEq
  have hne : W.sets[i].elements ≠ [] := by
    have hne_s : (W.sets[idx]'hidx_lt).elements ≠ [] := by
      have hf := (List.mem_filter.mp hfilt).2
      rw [Bool.and_eq_true, Bool.not_eq_true'] at hf
      intro hemp; rw [hs_eq] at hemp; simp [hemp] at hf
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ hne_s
    have hu' : u ∈ W.sets[i].elements :=
      List.mem_toFinset.mp (hiEq.symm ▸ hfin ▸ List.mem_toFinset.mpr (hs_eq ▸ hu))
    intro hemp; rw [hemp] at hu'; simp at hu'
  have hsub : ∀ u ∈ W.sets[i].elements, u ∈ W.ground := by
    intro u hu
    have hu' : u ∈ (W.sets[idx]'hidx_lt).elements :=
      List.mem_toFinset.mp (hfin ▸ hiEq ▸ List.mem_toFinset.mpr hu)
    have hf := (List.mem_filter.mp hfilt).2
    rw [Bool.and_eq_true, List.all_eq_true] at hf
    exact of_decide_eq_true (hf.2 u (hs_eq ▸ hu'))
  have he'_mem := mem_rootRaw_of_valid W i hne hsub
  have hall := List.all_eq_true.mp hbf.2 _ he'_mem
  rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hall
  rcases hall with hneq | hle
  · have heq : listSetEq (s.elements.eraseDupsBy fun a b => decide (a = b))
        (W.sets[i].elements.eraseDupsBy fun a b => decide (a = b)) = true := by
      rw [listSetEq_eq_true_iff, ← hiEq]
      ext u; simp [List.mem_eraseDupsBy_eq]
    rw [heq] at hneq; cases hneq
  · exact hle

/-- Every nonempty subset of `W.ground` in `W.sets` has a representative in `rootNode W` of at
most its weight. -/
theorem rootNode_covers_nonempty (W : WeightedSetSystem) (i : Fin W.sets.length)
    (hne : W.sets[i].elements ≠ []) (hsub : ∀ u ∈ W.sets[i].elements, u ∈ W.ground) :
    ∃ e ∈ (rootNode W).2,
      e.1.2.toFinset = W.sets[i].elements.toFinset ∧ e.2 ≤ W.sets[i].weight := by
  have he0_mem := mem_rootRaw_of_valid W i hne hsub
  let S := W.sets[i].elements.toFinset
  let grp := (rootRaw W).filter fun e => decide (e.1.2.toFinset = S)
  have hgrp_ne : grp ≠ [] := by
    intro h
    have hmem : ((i.1, W.sets[i].elements.eraseDupsBy fun a b => decide (a = b)),
        W.sets[i].weight) ∈ grp := by
      refine List.mem_filter.mpr ⟨he0_mem, decide_eq_true ?_⟩
      ext u; simp [S, List.mem_eraseDupsBy_eq]
    rw [h] at hmem; simp at hmem
  obtain ⟨e_min, -, hmin_mem, hmin_le⟩ := find?_argmin_some hgrp_ne Prod.snd
  have hmin_f := List.mem_filter.mp hmin_mem
  have hmin_S : e_min.1.2.toFinset = S := of_decide_eq_true hmin_f.2
  have hmin_best : e_min ∈ rootBest W := by
    refine List.mem_filter.mpr ⟨hmin_f.1, List.all_eq_true.mpr fun e' he' => ?_⟩
    rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    by_cases hEq : listSetEq e_min.1.2 e'.1.2 = true
    · right
      have he'S : e'.1.2.toFinset = S := ((listSetEq_eq_true_iff _ _).mp hEq).symm.trans hmin_S
      exact hmin_le e' (List.mem_filter.mpr ⟨he', decide_eq_true he'S⟩)
    · left; cases h : listSetEq e_min.1.2 e'.1.2 <;> simp_all
  obtain ⟨e, he_root, rfl | hrel⟩ :=
    List.exists_mem_eraseDupsBy (r := fun e₁ e₂ : AlgEntry => listSetEq e₁.1.2 e₂.1.2) hmin_best
  · exact ⟨e_min, he_root, hmin_S, hmin_le _ (List.mem_filter.mpr ⟨he0_mem, decide_eq_true (by
      ext u; simp [S, List.mem_eraseDupsBy_eq])⟩)⟩
  · have heS : e.1.2.toFinset = S := ((listSetEq_eq_true_iff _ _).mp hrel).symm.trans hmin_S
    obtain ⟨_, _, _, hle⟩ := rootNode_entry_spec W he_root
    exact ⟨e, he_root, heS, hle i heS.symm⟩

/-- `rootWeight W` recovers the weight of each entry in `rootNode W`. -/
theorem rootWeight_of_mem (W : WeightedSetSystem) {e : AlgEntry}
    (he : e ∈ (rootNode W).2) :
    rootWeight W e.1.2.toFinset = (e.2 : ℝ≥0) := by
  unfold rootWeight
  cases hfind : (rootNode W).2.find? fun e' => decide (e'.1.2.toFinset = e.1.2.toFinset) with
  | none =>
    exact absurd (List.find?_eq_none.mp hfind e he) (by simp)
  | some e' =>
    have he' := List.mem_of_find?_eq_some hfind
    have hfs := List.find?_some hfind
    have hEq := of_decide_eq_true hfs
    have huniq := node_entry_unique (validNode_rootNode W) he' he hEq
    subst huniq; rfl

/-! ### Stack-Machine Evaluation Matches `IsAlg1Tree` and `SearchTree.bestCover` -/

/-- Stack-machine invariant for `wmescScheme` on input `W`. -/
@[expose] def wmescInv (W : WeightedSetSystem) : Invariant AlgNode AlgAcc AlgVal where
  node x := x.1.Sublist (rootNode W).1 ∧ x.2.Sublist (rootNode W).2
  value y := match y with
    | none => True
    | some (idxs, wt) =>
      idxs.length ≤ (rootNode W).2.length ∧
        (∀ i ∈ idxs, i < W.sets.length) ∧
        wt ≤ ((rootNode W).2.map Prod.snd).sum
  frame x a := (x.1.Sublist (rootNode W).1 ∧ x.2.Sublist (rootNode W).2) ∧ a.1 ≤ 2 ∧
    match a.2 with
    | none => True
    | some (idxs, wt) =>
      idxs.length ≤ (rootNode W).2.length ∧
        (∀ i ∈ idxs, i < W.sets.length) ∧
        wt ≤ ((rootNode W).2.map Prod.snd).sum

/-- Correspondence between a concrete `AlgVal` computed by `wmescScheme` at node `x` and the
abstract `Option (Finset (Finset ℕ))` cover produced by `SearchTree.bestCover`. -/
@[expose] def MatchesVal (x : AlgNode) (y : AlgVal) (opt : Option (Finset (Finset ℕ))) : Prop :=
  (y = none ∧ opt = none) ∨
    ∃ (idxs : List ℕ) (wt : ℕ) (C : Finset (Finset ℕ)) (sub : List AlgEntry),
      y = some (idxs, wt) ∧ opt = some C ∧
      sub.Sublist x.2 ∧
      idxs.Perm (sub.map fun e => e.1.1) ∧
      wt = (sub.map Prod.snd).sum ∧
      (sub.map fun e => e.1.2.toFinset).toFinset = C

private theorem list_sum_sublist_le {l₁ l₂ : List ℕ} (h : l₁.Sublist l₂) : l₁.sum ≤ l₂.sum := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih => simp only [List.sum_cons]; omega
  | cons_cons a _ ih => simp only [List.sum_cons]; omega

private theorem matchesVal_value {W : WeightedSetSystem} {x : AlgNode}
    (hxsub : x.2.Sublist (rootNode W).2) {y : AlgVal} {opt : Option (Finset (Finset ℕ))}
    (hm : MatchesVal x y opt) :
    (wmescInv W).value y := by
  rcases hm with ⟨rfl, -⟩ | ⟨idxs, wt, C, sub, rfl, -, hsub, hperm, rfl, -⟩
  · trivial
  · have hsubR : sub.Sublist (rootNode W).2 := hsub.trans hxsub
    refine ⟨?_, ?_, ?_⟩
    · rw [hperm.length_eq, List.length_map]; exact hsubR.length_le
    · intro i hi
      have him := hperm.mem_iff.mp hi
      rw [List.mem_map] at him
      obtain ⟨e, he, rfl⟩ := him
      exact (rootNode_entry_spec W (hsubR.subset he)).1
    · exact list_sum_sublist_le (hsubR.map Prod.snd)

/-- A `MatchesVal` cover has `coverWeight (rootWeight W)` equal to its integer weight. -/
theorem matchesVal_weight_eq {W : WeightedSetSystem} {x : AlgNode}
    (hxsub : x.2.Sublist (rootNode W).2) {wt : ℕ} {C : Finset (Finset ℕ)}
    {sub : List AlgEntry} (hsub : sub.Sublist x.2) (hwt : wt = (sub.map Prod.snd).sum)
    (hC : (sub.map fun e => e.1.2.toFinset).toFinset = C) :
    coverWeight (rootWeight W) C = (wt : ℝ≥0) := by
  have hsubR : sub.Sublist (rootNode W).2 := hsub.trans hxsub
  have hnd : (sub.map fun e => e.1.2.toFinset).Nodup :=
    (validNode_rootNode W).2.2.1.sublist (hsubR.map _)
  rw [← hC, coverWeight_toFinset_of_nodup _ hnd, List.map_map, hwt]
  have hcongr : (sub.map fun e => rootWeight W e.1.2.toFinset) =
      (sub.map fun e => (e.2 : ℝ≥0)) :=
    List.map_congr_left fun e he => rootWeight_of_mem W (hsubR.subset he)
  simp only [Function.comp_def]
  rw [hcongr]
  clear hcongr hC hwt hnd hsub hsubR
  induction sub with
  | nil => simp
  | cons a t ih => simp [ih]

private theorem exists_sublist_perm_of_nodup_subset {α : Type*} {l xs : List α}
    (hnd : l.Nodup) (hsub : ∀ a ∈ l, a ∈ xs) :
    ∃ s : List α, s.Sublist xs ∧ l.Perm s := by
  classical
  induction xs generalizing l with
  | nil =>
    have hl : l = [] := by
      cases l with
      | nil => rfl
      | cons a _ => exact absurd (hsub a (List.mem_cons_self ..)) List.not_mem_nil
    subst hl; exact ⟨[], .slnil, .nil⟩
  | cons x t ih =>
    by_cases hx : x ∈ l
    · obtain ⟨l', hl'perm, hxnl'⟩ : ∃ l', l.Perm (x :: l') ∧ x ∉ l' := by
        have hp : l.Perm (x :: l.erase x) := List.perm_cons_erase hx
        have hnd' := hp.nodup_iff.mp hnd
        exact ⟨l.erase x, hp, (List.nodup_cons.mp hnd').1⟩
      have hnd' : l'.Nodup := (List.nodup_cons.mp (hl'perm.nodup_iff.mp hnd)).2
      have hsub' : ∀ a ∈ l', a ∈ t := fun a ha => by
        have ha' : a ∈ x :: t := hsub a (hl'perm.symm.subset (List.mem_cons_of_mem _ ha))
        rcases List.mem_cons.mp ha' with rfl | hat
        · exact absurd ha hxnl'
        · exact hat
      obtain ⟨s, hs, hp⟩ := ih hnd' hsub'
      exact ⟨x :: s, hs.cons_cons x, hl'perm.trans (hp.cons x)⟩
    · have hsub' : ∀ a ∈ l, a ∈ t := fun a ha => by
        rcases List.mem_cons.mp (hsub a ha) with rfl | hat
        · exact absurd ha hx
        · exact hat
      obtain ⟨s, hs, hp⟩ := ih hnd hsub'
      exact ⟨s, hs.cons x, hp⟩

private theorem matchesVal_addChosen {x child : AlgNode} (hvalid : ValidNode x)
    (hchildSub : child.2.Sublist x.2) {chosen : List AlgEntry} (hchNodup : chosen.Nodup)
    (hchMem : ∀ e ∈ chosen, e ∈ x.2) (hchDisj : ∀ e ∈ chosen, e ∉ child.2)
    {y : AlgVal} {opt : Option (Finset (Finset ℕ))} (hm : MatchesVal child y opt) :
    MatchesVal x (addChosenVal chosen y)
      (opt.map ((chosen.map fun e => e.1.2.toFinset).toFinset ∪ ·)) := by
  rcases hm with ⟨rfl, rfl⟩ | ⟨idxs, wt, C, sub, rfl, rfl, hsub, hperm, rfl, hC⟩
  · left; exact ⟨addChosenVal_none chosen, rfl⟩
  · right
    have hnd_x : x.2.Nodup := List.Nodup.of_map (fun e : AlgEntry => e.1.1) hvalid.2.2.2
    have hnd_sub : sub.Nodup := hnd_x.sublist (hsub.trans hchildSub)
    have hnd_app : (chosen ++ sub).Nodup := by
      rw [List.nodup_append]
      exact ⟨hchNodup, hnd_sub, fun a ha b hb hab => by
        subst hab; exact hchDisj a ha (hsub.subset hb)⟩
    have hmem_app : ∀ e ∈ chosen ++ sub, e ∈ x.2 := fun e he => by
      rcases List.mem_append.mp he with h1 | h2
      · exact hchMem e h1
      · exact hchildSub.subset (hsub.subset h2)
    obtain ⟨sub', hsub'Sub, hsub'Perm⟩ := exists_sublist_perm_of_nodup_subset hnd_app hmem_app
    refine ⟨(chosen.map fun e => e.1.1) ++ idxs, (chosen.map Prod.snd).sum + (sub.map Prod.snd).sum,
      (chosen.map fun e => e.1.2.toFinset).toFinset ∪ C, sub', rfl, rfl, hsub'Sub, ?_, ?_, ?_⟩
    · have hp1 : ((chosen.map fun e => e.1.1) ++ idxs).Perm
          ((chosen ++ sub).map fun e => e.1.1) := by
        rw [List.map_append]; exact List.Perm.append_left _ hperm
      exact hp1.trans (hsub'Perm.map _)
    · rw [← List.sum_append, ← List.map_append]
      exact (hsub'Perm.map Prod.snd).sum_eq
    · ext S
      rw [Finset.mem_union, ← hC, List.mem_toFinset, List.mem_toFinset, List.mem_toFinset,
        ← List.mem_append, ← List.map_append]
      exact (hsub'Perm.symm.map _).mem_iff

private theorem matchesVal_minAlgVal {W : WeightedSetSystem} {x : AlgNode}
    (hxsub : x.2.Sublist (rootNode W).2) {v₁ v₂ : AlgVal} {o₁ o₂ : Option (Finset (Finset ℕ))}
    (h1 : MatchesVal x v₁ o₁) (h2 : MatchesVal x v₂ o₂) :
    MatchesVal x (minAlgVal v₁ v₂) (SearchTree.minOptionCover (rootWeight W) o₁ o₂) := by
  rcases h1 with ⟨rfl, rfl⟩ | ⟨i₁, w₁, C₁, s₁, rfl, rfl, hs₁, hp₁, hw₁, hC₁⟩
  · simpa using h2
  · rcases h2 with ⟨rfl, rfl⟩ | ⟨i₂, w₂, C₂, s₂, rfl, rfl, hs₂, hp₂, hw₂, hC₂⟩
    · right; exact ⟨i₁, w₁, C₁, s₁, rfl, rfl, hs₁, hp₁, hw₁, hC₁⟩
    · have hcw1 := matchesVal_weight_eq hxsub hs₁ hw₁ hC₁
      have hcw2 := matchesVal_weight_eq hxsub hs₂ hw₂ hC₂
      rw [minAlgVal_some_some, SearchTree.minOptionCover_some_some, hcw1, hcw2]
      by_cases hle : w₁ ≤ w₂
      · have hleR : (w₁ : ℝ≥0) ≤ (w₂ : ℝ≥0) := by exact_mod_cast hle
        simp only [hle, decide_true, ↓reduceIte, hleR]
        right; exact ⟨i₁, w₁, C₁, s₁, rfl, rfl, hs₁, hp₁, hw₁, hC₁⟩
      · have hleR : ¬ ((w₁ : ℝ≥0) ≤ (w₂ : ℝ≥0)) := by exact_mod_cast hle
        simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, hleR]
        right; exact ⟨i₂, w₂, C₂, s₂, rfl, rfl, hs₂, hp₂, hw₂, hC₂⟩

private theorem eval_one_child {W : WeightedSetSystem} {x child : AlgNode}
    {chosen : List AlgEntry} {y_c : AlgVal} {N_c H_c : ℕ}
    (hxsub : x.1.Sublist (rootNode W).1 ∧ x.2.Sublist (rootNode W).2)
    (hch : algChildren x = [(chosen, child)])
    (he : wmescScheme.Eval (wmescInv W) child y_c N_c H_c)
    (hv : (wmescInv W).value (addChosenVal chosen y_c)) :
    wmescScheme.Eval (wmescInv W) x (addChosenVal chosen y_c) (N_c + 1) (H_c + 1) := by
  have hisLeaf := wmescScheme_isLeaf_of_cons hch
  have hnext0 := wmescScheme_next_zero hch none
  have habs0 : wmescScheme.absorb x (0, none) y_c = (1, addChosenVal chosen y_c) := by
    rw [wmescScheme_absorb_zero hch, minAlgVal_none_left]
  have hnext1 := wmescScheme_next_one_singleton hch (addChosenVal chosen y_c)
  have hf0 : (wmescInv W).frame x (0, none) := ⟨hxsub, by omega, trivial⟩
  have hloop1 : wmescScheme.Loop (wmescInv W) x (1, addChosenVal chosen y_c)
      (1, addChosenVal chosen y_c) 0 0 := .done hnext1
  have hloop0 : wmescScheme.Loop (wmescInv W) x (0, none)
      (1, addChosenVal chosen y_c) (N_c + 0) (max H_c 0) :=
    .child hf0 hnext0 he (habs0 ▸ hloop1)
  simpa only [wmescScheme_start, wmescScheme_finish, Nat.add_zero, Nat.max_zero] using
    Scheme.Eval.call (R := wmescScheme) (I := wmescInv W) hxsub hisLeaf hloop0 hv

private theorem eval_two_children {W : WeightedSetSystem} {x c₁ c₂ : AlgNode}
    {ch₁ ch₂ : List AlgEntry} {y₁ y₂ : AlgVal} {N₁ H₁ N₂ H₂ : ℕ}
    (hxsub : x.1.Sublist (rootNode W).1 ∧ x.2.Sublist (rootNode W).2)
    (hch : algChildren x = [(ch₁, c₁), (ch₂, c₂)])
    (he₁ : wmescScheme.Eval (wmescInv W) c₁ y₁ N₁ H₁)
    (he₂ : wmescScheme.Eval (wmescInv W) c₂ y₂ N₂ H₂)
    (hv₁ : (wmescInv W).value (addChosenVal ch₁ y₁))
    (hv₂ : (wmescInv W).value (minAlgVal (addChosenVal ch₁ y₁) (addChosenVal ch₂ y₂))) :
    wmescScheme.Eval (wmescInv W) x (minAlgVal (addChosenVal ch₁ y₁) (addChosenVal ch₂ y₂))
      (N₁ + N₂ + 1) (max H₁ H₂ + 1) := by
  let v₁ := addChosenVal ch₁ y₁
  let v₂ := minAlgVal v₁ (addChosenVal ch₂ y₂)
  have hisLeaf := wmescScheme_isLeaf_of_cons hch
  have hnext0 := wmescScheme_next_zero hch none
  have habs0 : wmescScheme.absorb x (0, none) y₁ = (1, v₁) := by
    rw [wmescScheme_absorb_zero hch, minAlgVal_none_left]
  have hnext1 := wmescScheme_next_one_pair hch v₁
  have habs1 : wmescScheme.absorb x (1, v₁) y₂ = (2, v₂) :=
    wmescScheme_absorb_one hch v₁ y₂
  have hnext2 := wmescScheme_next_two x v₂
  have hf0 : (wmescInv W).frame x (0, none) := ⟨hxsub, by omega, trivial⟩
  have hf1 : (wmescInv W).frame x (1, v₁) := ⟨hxsub, by omega, hv₁⟩
  have hloop2 : wmescScheme.Loop (wmescInv W) x (2, v₂) (2, v₂) 0 0 := .done hnext2
  have hloop1 : wmescScheme.Loop (wmescInv W) x (1, v₁) (2, v₂) (N₂ + 0) (max H₂ 0) :=
    .child hf1 hnext1 he₂ (habs1 ▸ hloop2)
  have hloop0 : wmescScheme.Loop (wmescInv W) x (0, none) (2, v₂) (N₁ + (N₂ + 0))
      (max H₁ (max H₂ 0)) := .child hf0 hnext0 he₁ (habs0 ▸ hloop1)
  simpa only [wmescScheme_start, wmescScheme_finish, Nat.add_zero, Nat.max_zero, v₂] using
    Scheme.Eval.call (R := wmescScheme) (I := wmescInv W) hxsub hisLeaf hloop0 hv₂

private theorem length_filter_lt_of_mem {α : Type*} {l : List α} {p : α → Bool} {a : α}
    (ha : a ∈ l) (hp : p a = false) : (l.filter p).length < l.length := by
  induction l with
  | nil => simp at ha
  | cons x t ih =>
    rcases List.mem_cons.mp ha with rfl | hat
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le p t)
    · have hlt := ih hat
      simp only [List.filter_cons, List.length_cons]
      cases h : p x
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte, List.length_cons]; omega

private theorem list_eq_singleton_of_length_one {α : Type*} {l : List α} (h : l.length = 1) :
    ∃ a, l = [a] := by
  cases l with
  | nil => simp at h
  | cons a t =>
    cases t with
    | nil => exact ⟨a, rfl⟩
    | cons _ _ => simp at h

private theorem list_eq_pair_of_length_two {α : Type*} {l : List α} (h : l.length = 2) :
    ∃ a b, l = [a, b] := by
  cases l with
  | nil => simp at h
  | cons a t =>
    cases t with
    | nil => simp at h
    | cons b r =>
      cases r with
      | nil => exact ⟨a, b, rfl⟩
      | cons _ _ => simp at h

/-- **Main evaluation correspondence**: on every valid subproblem `x` reachable from `rootNode W`,
`wmescScheme` terminates with an evaluation witnessing a valid `IsAlg1Tree` search tree `t`,
producing a solution matching `t.bestCover (rootWeight W)`, with `N ≤ t.nodes` and `H ≤ t.depth`. -/
theorem wmescScheme_eval (W : WeightedSetSystem) (x : AlgNode)
    (hxsub : x.1.Sublist (rootNode W).1 ∧ x.2.Sublist (rootNode W).2)
    (hvalid : ValidNode x) :
    ∃ (t : SearchTree ℕ) (y : AlgVal) (N H : ℕ),
      IsAlg1Tree (nodeGround x) (nodeFamily x) t ∧
      wmescScheme.Eval (wmescInv W) x y N H ∧
      MatchesVal x y (t.bestCover (rootWeight W)) ∧
      N ≤ t.nodes ∧ H ≤ t.depth := by
  induction hn : x.2.length using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    subst hn
    by_cases hX : x.1.isEmpty = true
    · have hXnil : x.1 = [] := List.isEmpty_iff.mp hX
      have hch := algChildren_of_empty hX
      have hleaf := wmescScheme_isLeaf_of_nil hch
      have hval := wmescScheme_leaf_of_empty hXnil
      have hG : nodeGround x = ∅ := by simp [nodeGround, hXnil]
      refine ⟨.emptyGround, some ([], 0), 1, 0, hG ▸ .step1, ?_, ?_, le_rfl, le_rfl⟩
      · rw [← hval]
        exact Scheme.Eval.leaf (R := wmescScheme) (I := wmescInv W) hxsub hleaf
          (by simp [wmescInv, hval])
      · right; exact ⟨[], 0, ∅, [], rfl, rfl, List.nil_sublist _, .nil, rfl, rfl⟩
    · have hXne : x.1 ≠ [] := by intro h; simp [h] at hX
      have hXfalse : x.1.isEmpty = false := by cases h : x.1.isEmpty <;> simp_all
      obtain ⟨u, hminFind, huX, hminDeg⟩ := listMinDegElem_exists_of_ne_nil hXne x.2
      have huG : u ∈ nodeGround x := List.mem_toFinset.mpr huX
      have hminG : ∀ v ∈ nodeGround x, degree (nodeFamily x) u ≤ degree (nodeFamily x) v := by
        intro v hv
        rw [← listDegree_eq hvalid u, ← listDegree_eq hvalid v]
        exact hminDeg v (List.mem_toFinset.mp hv)
      by_cases hd0 : listDegree x.2 u = 0
      · have hch := algChildren_of_deg_zero hXfalse hminFind hd0
        have hleaf := wmescScheme_isLeaf_of_nil hch
        have hval := wmescScheme_leaf_of_ne_nil hXne
        refine ⟨.noSolution, none, 1, 0, .step3 huG hminG (by rwa [← listDegree_eq hvalid u]),
          ?_, Or.inl ⟨rfl, rfl⟩, le_rfl, le_rfl⟩
        rw [← hval]
        exact Scheme.Eval.leaf (R := wmescScheme) (I := wmescInv W) hxsub hleaf
          (by simp [wmescInv, hval])
      · by_cases hd1 : listDegree x.2 u = 1
        · obtain ⟨e, heN⟩ := list_eq_singleton_of_length_one hd1
          have heNmem : e ∈ listNeighbor x.2 u := heN ▸ List.mem_cons_self ..
          have heMem : e ∈ x.2 := (List.mem_filter.mp heNmem).1
          have huE : u ∈ e.1.2 := by
            have hf := (List.mem_filter.mp heNmem).2
            exact of_decide_eq_true hf
          have hNx : neighbor (nodeFamily x) u = {e.1.2.toFinset} := by
            rw [← listNeighbor_toFinset x u, heN]; simp
          let child : AlgNode := (listRemoveGround x.1 e.1.2, listRemoveFamily x.2 e.1.2)
          have hch : algChildren x = [([e], child)] :=
            algChildren_of_deg_one hXfalse hminFind hd1 heN
          have hdisjE : listDisjoint e.1.2 e.1.2 = false := by
            cases h : listDisjoint e.1.2 e.1.2
            · rfl
            · have := (listDisjoint_eq_true_iff e.1.2 e.1.2).mp h
              exact absurd (List.mem_toFinset.mpr huE)
                (Finset.disjoint_left.mp this (List.mem_toFinset.mpr huE))
          have hlt : child.2.length < x.2.length := length_filter_lt_of_mem heMem hdisjE
          have hsubC : child.1.Sublist (rootNode W).1 ∧ child.2.Sublist (rootNode W).2 :=
            ⟨List.filter_sublist.trans hxsub.1, List.filter_sublist.trans hxsub.2⟩
          obtain ⟨tc, yc, Nc, Hc, htc, hec, hmc, hNc, hHc⟩ :=
            ih _ hlt child hsubC (validNode_remove hvalid e.1.2) rfl
          have hG' : nodeGround child = nodeGround x \ e.1.2.toFinset :=
            listRemoveGround_toFinset x.1 e.1.2
          have hF' : nodeFamily child = removeSetFamily (nodeFamily x) e.1.2.toFinset :=
            listRemoveFamily_toFinset x e.1.2
          have htree : IsAlg1Tree (nodeGround x) (nodeFamily x) (.unary {e.1.2.toFinset} tc) :=
            .step4 huG hminG hNx (hG' ▸ hF' ▸ htc)
          have hm : MatchesVal x (addChosenVal [e] yc)
              ((SearchTree.unary {e.1.2.toFinset} tc).bestCover (rootWeight W)) := by
            have h := matchesVal_addChosen hvalid List.filter_sublist
              (List.nodup_singleton e) (fun a ha => by simpa [List.mem_singleton.mp ha] using heMem)
              (fun a ha hmem => by
                have := List.mem_singleton.mp ha; subst this
                have hf := (List.mem_filter.mp hmem).2
                rw [hdisjE] at hf; cases hf) hmc
            simpa using h
          exact ⟨_, _, Nc + 1, Hc + 1, htree,
            eval_one_child hxsub hch hec (matchesVal_value hxsub.2 hm), hm,
            by rw [SearchTree.nodes_unary]; omega, by rw [SearchTree.depth_unary]; omega⟩
        · have hd2 : 2 ≤ degree (nodeFamily x) u := by rw [← listDegree_eq hvalid u]; omega
          by_cases hall0 : ((listPartner x.2 u).all fun y =>
              decide (listDegreeOut x.2 u y = 0)) = true
          · have hout0 : ∀ y ∈ partner (nodeFamily x) u, degreeOut (nodeFamily x) u y = 0 := by
              intro y hy
              rw [← listDegreeOut_eq hvalid u y]
              exact of_decide_eq_true (List.all_eq_true.mp hall0 y
                (List.mem_toFinset.mp (listPartner_toFinset x u ▸ hy)))
            cases hfind5 : (listNeighbor x.2 u).find? fun e =>
                listSetEq e.1.2 (listPartner x.2 u) with
            | none =>
              have hch := algChildren_of_step5_none hXfalse hminFind hd0 hd1 hall0 hfind5
              have hleaf := wmescScheme_isLeaf_of_nil hch
              have hval := wmescScheme_leaf_of_ne_nil hXne
              have hnone : ∀ S ∈ neighbor (nodeFamily x) u, S ≠ partner (nodeFamily x) u := by
                intro S hS hEq
                rw [← listNeighbor_toFinset x u, List.mem_toFinset, List.mem_map] at hS
                obtain ⟨e, he, rfl⟩ := hS
                have ht : listSetEq e.1.2 (listPartner x.2 u) = true :=
                  (listSetEq_eq_true_iff _ _).mpr (hEq.trans (listPartner_toFinset x u).symm)
                exact absurd (List.find?_eq_none.mp hfind5 e he) (by simp [ht])
              refine ⟨.noSolution, none, 1, 0, .step5_none huG hminG hd2 hout0 hnone, ?_,
                Or.inl ⟨rfl, rfl⟩, le_rfl, le_rfl⟩
              rw [← hval]
              exact Scheme.Eval.leaf (R := wmescScheme) (I := wmescInv W) hxsub hleaf
                (by simp [wmescInv, hval])
            | some e =>
              have heN : e ∈ listNeighbor x.2 u := List.mem_of_find?_eq_some hfind5
              have heMem : e ∈ x.2 := (List.mem_filter.mp heN).1
              have huE : u ∈ e.1.2 := by
                have hf := (List.mem_filter.mp heN).2; exact of_decide_eq_true hf
              have heEq : e.1.2.toFinset = partner (nodeFamily x) u := by
                have hfs := List.find?_some hfind5
                exact ((listSetEq_eq_true_iff _ _).mp hfs).trans (listPartner_toFinset x u)
              have heSN : e.1.2.toFinset ∈ neighbor (nodeFamily x) u := by
                rw [← listNeighbor_toFinset x u, List.mem_toFinset, List.mem_map]
                exact ⟨e, heN, rfl⟩
              let child : AlgNode := (listRemoveGround x.1 e.1.2,
                x.2.filter fun f => decide (u ∉ f.1.2))
              have hch : algChildren x = [([e], child)] :=
                algChildren_of_step5_some hXfalse hminFind hd0 hd1 hall0 hfind5
              have hlt : child.2.length < x.2.length :=
                length_filter_lt_of_mem heMem (by simp [huE])
              have hsubC : child.1.Sublist (rootNode W).1 ∧ child.2.Sublist (rootNode W).2 :=
                ⟨List.filter_sublist.trans hxsub.1, List.filter_sublist.trans hxsub.2⟩
              have hvalidC : ValidNode child := by
                refine ⟨hvalid.1.sublist List.filter_sublist, fun f hf => ?_,
                  hvalid.2.2.1.sublist (List.filter_sublist.map _),
                  hvalid.2.2.2.sublist (List.filter_sublist.map _)⟩
                have hf' := List.mem_filter.mp hf
                have hbase := hvalid.2.1 f hf'.1
                have hunf : u ∉ f.1.2 := of_decide_eq_true hf'.2
                refine ⟨hbase.1, hbase.2.1, fun v hv => ?_⟩
                change v ∈ listRemoveGround x.1 e.1.2
                rw [mem_listRemoveGround]
                refine ⟨hbase.2.2 v hv, fun hve => ?_⟩
                have hvP : v ∈ partner (nodeFamily x) u := heEq ▸ List.mem_toFinset.mpr hve
                have hpos : 0 < listDegreeOut x.2 u v := by
                  have hmemOut : f ∈ listNeighborOut x.2 u v :=
                    List.mem_filter.mpr ⟨hf'.1, by simp [hv, hunf]⟩
                  exact List.length_pos_of_mem hmemOut
                have hz := hout0 v hvP
                rw [← listDegreeOut_eq hvalid u v] at hz; omega
              obtain ⟨tc, yc, Nc, Hc, htc, hec, hmc, hNc, hHc⟩ :=
                ih _ hlt child hsubC hvalidC rfl
              have hG' : nodeGround child = nodeGround x \ e.1.2.toFinset :=
                listRemoveGround_toFinset x.1 e.1.2
              have hF' : nodeFamily child = nodeFamily x \ neighbor (nodeFamily x) u := by
                ext S
                simp only [child, nodeFamily, Finset.mem_sdiff, mem_neighbor, List.mem_toFinset,
                  List.mem_map, List.mem_filter, decide_eq_true_eq]
                constructor
                · rintro ⟨f, ⟨hf, hunf⟩, rfl⟩
                  exact ⟨⟨f, hf, rfl⟩, fun h => hunf (List.mem_toFinset.mp h.2)⟩
                · rintro ⟨⟨f, hf, rfl⟩, hnot⟩
                  exact ⟨f, ⟨hf, fun hu' => hnot ⟨⟨f, hf, rfl⟩, List.mem_toFinset.mpr hu'⟩⟩, rfl⟩
              have htree : IsAlg1Tree (nodeGround x) (nodeFamily x) (.unary {e.1.2.toFinset} tc) :=
                .step5_some huG hminG hd2 hout0 heSN heEq (hG' ▸ hF' ▸ htc)
              have hm : MatchesVal x (addChosenVal [e] yc)
                  ((SearchTree.unary {e.1.2.toFinset} tc).bestCover (rootWeight W)) := by
                have h := matchesVal_addChosen hvalid List.filter_sublist
                  (List.nodup_singleton e)
                  (fun a ha => by simpa [List.mem_singleton.mp ha] using heMem)
                  (fun a ha hmem => by
                    have := List.mem_singleton.mp ha; subst this
                    have hf := of_decide_eq_true (List.mem_filter.mp hmem).2
                    exact hf huE) hmc
                simpa using h
              exact ⟨_, _, Nc + 1, Hc + 1, htree,
                eval_one_child hxsub hch hec (matchesVal_value hxsub.2 hm), hm,
                by rw [SearchTree.nodes_unary]; omega, by rw [SearchTree.depth_unary]; omega⟩
          · have hall0F : ((listPartner x.2 u).all fun y =>
                decide (listDegreeOut x.2 u y = 0)) = false := by
              cases h : (listPartner x.2 u).all fun y => decide (listDegreeOut x.2 u y = 0) <;>
                simp_all
            have hexPos : ∃ y₀ ∈ partner (nodeFamily x) u, 0 < degreeOut (nodeFamily x) u y₀ := by
              have hnot : ¬ ∀ y ∈ listPartner x.2 u, listDegreeOut x.2 u y = 0 := by
                intro h
                have : ((listPartner x.2 u).all fun y => decide (listDegreeOut x.2 u y = 0)) =
                    true := List.all_eq_true.mpr fun y hy => decide_eq_true (h y hy)
                rw [this] at hall0F; cases hall0F
              push Not at hnot
              obtain ⟨y₀, hy₀P, hy₀ne⟩ := hnot
              exact ⟨y₀, listPartner_toFinset x u ▸ List.mem_toFinset.mpr hy₀P, by
                rw [← listDegreeOut_eq hvalid u y₀]; omega⟩
            by_cases hd2eq : listDegree x.2 u = 2
            · obtain ⟨e₁, e₂, heN⟩ := list_eq_pair_of_length_two hd2eq
              have hndN : ((listNeighbor x.2 u).map fun e => e.1.2.toFinset).Nodup :=
                hvalid.2.2.1.sublist (List.filter_sublist.map _)
              rw [heN] at hndN
              have hne12 : e₁.1.2.toFinset ≠ e₂.1.2.toFinset := by
                simpa using (List.nodup_cons.mp hndN).1
              have hNx : neighbor (nodeFamily x) u = {e₁.1.2.toFinset, e₂.1.2.toFinset} := by
                rw [← listNeighbor_toFinset x u, heN]; simp
              have he₁N : e₁ ∈ listNeighbor x.2 u := heN ▸ List.mem_cons_self ..
              have he₂N : e₂ ∈ listNeighbor x.2 u :=
                heN ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..)
              have he₁Mem : e₁ ∈ x.2 := (List.mem_filter.mp he₁N).1
              have hu₁ : u ∈ e₁.1.2 := by
                have hf := (List.mem_filter.mp he₁N).2; exact of_decide_eq_true hf
              have he₂Mem : e₂ ∈ x.2 := (List.mem_filter.mp he₂N).1
              have hu₂ : u ∈ e₂.1.2 := by
                have hf := (List.mem_filter.mp he₂N).2; exact of_decide_eq_true hf
              let c₁ : AlgNode := (listRemoveGround x.1 e₁.1.2, listRemoveFamily x.2 e₁.1.2)
              let c₂ : AlgNode := (listRemoveGround x.1 e₂.1.2, listRemoveFamily x.2 e₂.1.2)
              have hch : algChildren x = [([e₁], c₁), ([e₂], c₂)] :=
                algChildren_of_deg_two hXfalse hminFind hall0F hd2eq heN
              have hdisj₁ : listDisjoint e₁.1.2 e₁.1.2 = false := by
                cases h : listDisjoint e₁.1.2 e₁.1.2
                · rfl
                · exact absurd (List.mem_toFinset.mpr hu₁)
                    (Finset.disjoint_left.mp ((listDisjoint_eq_true_iff _ _).mp h)
                      (List.mem_toFinset.mpr hu₁))
              have hdisj₂ : listDisjoint e₂.1.2 e₂.1.2 = false := by
                cases h : listDisjoint e₂.1.2 e₂.1.2
                · rfl
                · exact absurd (List.mem_toFinset.mpr hu₂)
                    (Finset.disjoint_left.mp ((listDisjoint_eq_true_iff _ _).mp h)
                      (List.mem_toFinset.mpr hu₂))
              have hlt₁ : c₁.2.length < x.2.length := length_filter_lt_of_mem he₁Mem hdisj₁
              have hlt₂ : c₂.2.length < x.2.length := length_filter_lt_of_mem he₂Mem hdisj₂
              obtain ⟨t₁, y₁, N₁, H₁, ht₁, he₁, hm₁, hN₁, hH₁⟩ := ih _ hlt₁ c₁
                ⟨List.filter_sublist.trans hxsub.1, List.filter_sublist.trans hxsub.2⟩
                (validNode_remove hvalid e₁.1.2) rfl
              obtain ⟨t₂, y₂, N₂, H₂, ht₂, he₂, hm₂, hN₂, hH₂⟩ := ih _ hlt₂ c₂
                ⟨List.filter_sublist.trans hxsub.1, List.filter_sublist.trans hxsub.2⟩
                (validNode_remove hvalid e₂.1.2) rfl
              have htree : IsAlg1Tree (nodeGround x) (nodeFamily x)
                  (.branch 2 {e₁.1.2.toFinset} t₁ {e₂.1.2.toFinset} t₂) :=
                .step6_deg2 huG hminG hNx hne12 hexPos
                  ((listRemoveGround_toFinset x.1 e₁.1.2) ▸
                    (listRemoveFamily_toFinset x e₁.1.2) ▸ ht₁)
                  ((listRemoveGround_toFinset x.1 e₂.1.2) ▸
                    (listRemoveFamily_toFinset x e₂.1.2) ▸ ht₂)
              have hmL : MatchesVal x (addChosenVal [e₁] y₁)
                  ((t₁.bestCover (rootWeight W)).map ({e₁.1.2.toFinset} ∪ ·)) := by
                have h := matchesVal_addChosen hvalid List.filter_sublist
                  (List.nodup_singleton e₁)
                  (fun a ha => by simpa [List.mem_singleton.mp ha] using he₁Mem)
                  (fun a ha hmem => by
                    have := List.mem_singleton.mp ha; subst this
                    have hf := (List.mem_filter.mp hmem).2; rw [hdisj₁] at hf; cases hf) hm₁
                simpa using h
              have hmR : MatchesVal x (addChosenVal [e₂] y₂)
                  ((t₂.bestCover (rootWeight W)).map ({e₂.1.2.toFinset} ∪ ·)) := by
                have h := matchesVal_addChosen hvalid List.filter_sublist
                  (List.nodup_singleton e₂)
                  (fun a ha => by simpa [List.mem_singleton.mp ha] using he₂Mem)
                  (fun a ha hmem => by
                    have := List.mem_singleton.mp ha; subst this
                    have hf := (List.mem_filter.mp hmem).2; rw [hdisj₂] at hf; cases hf) hm₂
                simpa using h
              have hm : MatchesVal x (minAlgVal (addChosenVal [e₁] y₁) (addChosenVal [e₂] y₂))
                  ((SearchTree.branch 2 {e₁.1.2.toFinset} t₁ {e₂.1.2.toFinset} t₂).bestCover
                    (rootWeight W)) :=
                matchesVal_minAlgVal hxsub.2 hmL hmR
              exact ⟨_, _, N₁ + N₂ + 1, max H₁ H₂ + 1, htree,
                eval_two_children hxsub hch he₁ he₂ (matchesVal_value hxsub.2 hmL)
                  (matchesVal_value hxsub.2 hm), hm,
                by rw [SearchTree.nodes_branch]; omega, by rw [SearchTree.depth_branch]; omega⟩
            · have hdgt2 : 2 < degree (nodeFamily x) u := by
                rw [← listDegree_eq hvalid u]; omega
              cases hfind1 : (listPartner x.2 u).find? fun y =>
                  decide (listDegreeOut x.2 u y = 1) with
              | some y =>
                have hyP : y ∈ partner (nodeFamily x) u :=
                  listPartner_toFinset x u ▸
                    List.mem_toFinset.mpr (List.mem_of_find?_eq_some hfind1)
                have hdy1 : listDegreeOut x.2 u y = 1 := by
                  have hfs := List.find?_some hfind1; exact of_decide_eq_true hfs
                obtain ⟨eW', hOutEq⟩ := list_eq_singleton_of_length_one hdy1
                have heW'Out : eW' ∈ listNeighborOut x.2 u y := hOutEq ▸ List.mem_cons_self ..
                have heW'Mem : eW' ∈ x.2 := (List.mem_filter.mp heW'Out).1
                have hyW' : y ∈ eW'.1.2 := by
                  have hf := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp heW'Out).2).1
                  exact of_decide_eq_true hf
                have hOutFin : neighborOut (nodeFamily x) u y = {eW'.1.2.toFinset} := by
                  rw [← listNeighborOut_toFinset x u y, hOutEq]; simp
                cases hfindW : (listNeighbor x.2 u).find? fun eW => decide (y ∉ eW.1.2) with
                | some eW =>
                  have heWN : eW ∈ listNeighbor x.2 u := List.mem_of_find?_eq_some hfindW
                  have heWMem : eW ∈ x.2 := (List.mem_filter.mp heWN).1
                  have huW : u ∈ eW.1.2 := by
                    have hf := (List.mem_filter.mp heWN).2; exact of_decide_eq_true hf
                  have hynW : y ∉ eW.1.2 := by
                    have hfs := List.find?_some hfindW; exact of_decide_eq_true hfs
                  have hWdiff : eW.1.2.toFinset ∈
                      neighbor (nodeFamily x) u \ neighbor (nodeFamily x) y := by
                    rw [Finset.mem_sdiff, ← listNeighbor_toFinset x u, mem_neighbor]
                    refine ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨eW, heWN, rfl⟩),
                      fun h => hynW (List.mem_toFinset.mp h.2)⟩
                  let rChild : AlgNode := (x.1, x.2.filter fun f =>
                    !listSetEq f.1.2 eW'.1.2 && !listSetEq f.1.2 eW.1.2)
                  have hFr : nodeFamily rChild =
                      nodeFamily x \ {eW'.1.2.toFinset, eW.1.2.toFinset} := by
                    ext S
                    simp only [rChild, nodeFamily, Finset.mem_sdiff, Finset.mem_insert,
                      Finset.mem_singleton, List.mem_toFinset, List.mem_map, List.mem_filter,
                      Bool.and_eq_true, Bool.not_eq_true']
                    constructor
                    · rintro ⟨f, ⟨hf, h1, h2⟩, rfl⟩
                      refine ⟨⟨f, hf, rfl⟩, fun h => ?_⟩
                      rcases h with heq | heq
                      · have := (listSetEq_eq_true_iff f.1.2 eW'.1.2).mpr heq
                        rw [this] at h1; cases h1
                      · have := (listSetEq_eq_true_iff f.1.2 eW.1.2).mpr heq
                        rw [this] at h2; cases h2
                    · rintro ⟨⟨f, hf, rfl⟩, hnot⟩
                      refine ⟨f, ⟨hf, ?_, ?_⟩, rfl⟩
                      · cases h : listSetEq f.1.2 eW'.1.2
                        · rfl
                        · exact absurd (Or.inl ((listSetEq_eq_true_iff _ _).mp h)) hnot
                      · cases h : listSetEq f.1.2 eW.1.2
                        · rfl
                        · exact absurd (Or.inr ((listSetEq_eq_true_iff _ _).mp h)) hnot
                  have hltR : rChild.2.length < x.2.length := by
                    refine length_filter_lt_of_mem heW'Mem ?_
                    have hself : listSetEq eW'.1.2 eW'.1.2 = true :=
                      (listSetEq_eq_true_iff _ _).mpr rfl
                    simp [hself]
                  obtain ⟨tr, yr, Nr, Hr, htr, her, hmr, hNr, hHr⟩ := ih _ hltR rChild
                    ⟨hxsub.1, List.filter_sublist.trans hxsub.2⟩
                    (validNode_filter hvalid _) rfl
                  by_cases hdisjB : listDisjoint eW.1.2 eW'.1.2 = true
                  · have hdisj : Disjoint eW.1.2.toFinset eW'.1.2.toFinset :=
                      (listDisjoint_eq_true_iff _ _).mp hdisjB
                    let U := eW'.1.2 ++ eW.1.2
                    let lChild : AlgNode := (listRemoveGround x.1 U, listRemoveFamily x.2 U)
                    have hch : algChildren x = [([eW', eW], lChild), ([], rChild)] :=
                      algChildren_of_step6_3_2_disj hXfalse hminFind hd0 hd1 hd2eq hall0F hfind1
                        hOutEq hfindW hdisjB
                    have hUfin : U.toFinset = eW'.1.2.toFinset ∪ eW.1.2.toFinset := by
                      ext v; simp [U]
                    have hdisjW' : listDisjoint eW'.1.2 U = false := by
                      cases h : listDisjoint eW'.1.2 U
                      · rfl
                      · exact absurd (List.mem_toFinset.mpr (List.mem_append_left _ hyW'))
                          (Finset.disjoint_left.mp ((listDisjoint_eq_true_iff _ _).mp h)
                            (List.mem_toFinset.mpr hyW'))
                    have hdisjW : listDisjoint eW.1.2 U = false := by
                      cases h : listDisjoint eW.1.2 U
                      · rfl
                      · exact absurd (List.mem_toFinset.mpr (List.mem_append_right _ huW))
                          (Finset.disjoint_left.mp ((listDisjoint_eq_true_iff _ _).mp h)
                            (List.mem_toFinset.mpr huW))
                    have hltL : lChild.2.length < x.2.length :=
                      length_filter_lt_of_mem heW'Mem hdisjW'
                    obtain ⟨tl, yl, Nl, Hl, htl, hel, hml, hNl, hHl⟩ := ih _ hltL lChild
                      ⟨List.filter_sublist.trans hxsub.1, List.filter_sublist.trans hxsub.2⟩
                      (validNode_remove hvalid U) rfl
                    have htree : IsAlg1Tree (nodeGround x) (nodeFamily x)
                        (.branch (degree (nodeFamily x) u)
                          {eW'.1.2.toFinset, eW.1.2.toFinset} tl ∅ tr) :=
                      .step6_3_2_disj huG hminG hdgt2 hyP hOutFin hWdiff hdisj
                        ((hUfin ▸ listRemoveGround_toFinset x.1 U) ▸
                          (hUfin ▸ listRemoveFamily_toFinset x U) ▸ htl)
                        (hFr ▸ htr)
                    have hneW'W : eW' ≠ eW := fun h => hynW (h ▸ hyW')
                    have hmL : MatchesVal x (addChosenVal [eW', eW] yl)
                        ((tl.bestCover (rootWeight W)).map
                          ({eW'.1.2.toFinset, eW.1.2.toFinset} ∪ ·)) := by
                      have h := matchesVal_addChosen (chosen := [eW', eW]) hvalid
                        List.filter_sublist
                        (by simp [hneW'W])
                        (fun a ha => by
                          rcases List.mem_cons.mp ha with rfl | h2
                          · exact heW'Mem
                          · rw [List.mem_singleton.mp h2]; exact heWMem)
                        (fun a ha hmem => by
                          rcases List.mem_cons.mp ha with rfl | h2
                          · have hf := (List.mem_filter.mp hmem).2; rw [hdisjW'] at hf; cases hf
                          · have := List.mem_singleton.mp h2; subst this
                            have hf := (List.mem_filter.mp hmem).2; rw [hdisjW] at hf; cases hf)
                        hml
                      simpa using h
                    have hmR : MatchesVal x (addChosenVal [] yr)
                        ((tr.bestCover (rootWeight W)).map (∅ ∪ ·)) := by
                      have h := matchesVal_addChosen hvalid List.filter_sublist
                        List.nodup_nil (fun _ h => absurd h List.not_mem_nil)
                        (fun _ h => absurd h List.not_mem_nil) hmr
                      simpa using h
                    have hm : MatchesVal x
                        (minAlgVal (addChosenVal [eW', eW] yl) (addChosenVal [] yr))
                        ((SearchTree.branch (degree (nodeFamily x) u)
                          {eW'.1.2.toFinset, eW.1.2.toFinset} tl ∅ tr).bestCover (rootWeight W)) :=
                      matchesVal_minAlgVal hxsub.2 hmL hmR
                    exact ⟨_, _, Nl + Nr + 1, max Hl Hr + 1, htree,
                      eval_two_children hxsub hch hel her (matchesVal_value hxsub.2 hmL)
                        (matchesVal_value hxsub.2 hm), hm,
                      by rw [SearchTree.nodes_branch]; omega,
                      by rw [SearchTree.depth_branch]; omega⟩
                  · have hdisjF : listDisjoint eW.1.2 eW'.1.2 = false := by
                      cases h : listDisjoint eW.1.2 eW'.1.2 <;> simp_all
                    have hndisj : ¬ Disjoint eW.1.2.toFinset eW'.1.2.toFinset := fun h => by
                      have := (listDisjoint_eq_true_iff _ _).mpr h
                      rw [this] at hdisjF; cases hdisjF
                    have hch : algChildren x = [([], rChild)] :=
                      algChildren_of_step6_3_2_overlap hXfalse hminFind hd0 hd1 hd2eq hall0F hfind1
                        hOutEq hfindW hdisjF
                    have htree : IsAlg1Tree (nodeGround x) (nodeFamily x)
                        (.branch (degree (nodeFamily x) u) ∅ .noSolution ∅ tr) :=
                      .step6_3_2_overlap huG hminG hdgt2 hyP hOutFin hWdiff hndisj (hFr ▸ htr)
                    have hm : MatchesVal x (addChosenVal [] yr)
                        ((SearchTree.branch (degree (nodeFamily x) u) ∅ .noSolution ∅ tr).bestCover
                          (rootWeight W)) := by
                      have h := matchesVal_addChosen hvalid List.filter_sublist
                        List.nodup_nil (fun _ h => absurd h List.not_mem_nil)
                        (fun _ h => absurd h List.not_mem_nil) hmr
                      simpa using h
                    exact ⟨_, _, Nr + 1, Hr + 1, htree,
                      eval_one_child hxsub hch her (matchesVal_value hxsub.2 hm), hm,
                      by rw [SearchTree.nodes_branch, SearchTree.nodes_noSolution]; omega,
                      by rw [SearchTree.depth_branch, SearchTree.depth_noSolution]; omega⟩
                | none =>
                  have hdiffEmpty : neighbor (nodeFamily x) u \ neighbor (nodeFamily x) y = ∅ := by
                    rw [Finset.sdiff_eq_empty_iff_subset]
                    intro S hS
                    rw [← listNeighbor_toFinset x u, List.mem_toFinset, List.mem_map] at hS
                    obtain ⟨e, he, rfl⟩ := hS
                    have hny := List.find?_eq_none.mp hfindW e he
                    have hyE : y ∈ e.1.2 := by
                      by_contra hnot; exact hny (by simp [hnot])
                    exact mem_neighbor.mpr
                      ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, (List.mem_filter.mp he).1, rfl⟩),
                        List.mem_toFinset.mpr hyE⟩
                  have hNne : listNeighbor x.2 u ≠ [] := by
                    intro h; have : listDegree x.2 u = 0 := by rw [listDegree_eq_length, h]; rfl
                    exact hd0 this
                  obtain ⟨eW, tailN, hNeq⟩ := List.exists_cons_of_ne_nil hNne
                  have heWN : eW ∈ listNeighbor x.2 u := hNeq ▸ List.mem_cons_self ..
                  have heWMem : eW ∈ x.2 := (List.mem_filter.mp heWN).1
                  have huW : u ∈ eW.1.2 := by
                    have hf := (List.mem_filter.mp heWN).2; exact of_decide_eq_true hf
                  have hWNfin : eW.1.2.toFinset ∈ neighbor (nodeFamily x) u := by
                    rw [← listNeighbor_toFinset x u, List.mem_toFinset, List.mem_map]
                    exact ⟨eW, heWN, rfl⟩
                  let lChild : AlgNode := (listRemoveGround x.1 eW.1.2, listRemoveFamily x.2 eW.1.2)
                  let rChild : AlgNode := (x.1, x.2.filter fun f =>
                    !listSetEq f.1.2 eW'.1.2 && !listSetEq f.1.2 eW.1.2)
                  have hch : algChildren x = [([eW], lChild), ([], rChild)] :=
                    algChildren_of_step6_3_2_all hXfalse hminFind hd0 hd1 hd2eq hall0F hfind1
                      hOutEq hfindW hNeq
                  have hdisjW : listDisjoint eW.1.2 eW.1.2 = false := by
                    cases h : listDisjoint eW.1.2 eW.1.2
                    · rfl
                    · exact absurd (List.mem_toFinset.mpr huW)
                        (Finset.disjoint_left.mp ((listDisjoint_eq_true_iff _ _).mp h)
                          (List.mem_toFinset.mpr huW))
                  have hltL : lChild.2.length < x.2.length :=
                    length_filter_lt_of_mem heWMem hdisjW
                  have hltR : rChild.2.length < x.2.length := by
                    refine length_filter_lt_of_mem heW'Mem ?_
                    have hself : listSetEq eW'.1.2 eW'.1.2 = true :=
                      (listSetEq_eq_true_iff _ _).mpr rfl
                    simp [hself]
                  obtain ⟨tl, yl, Nl, Hl, htl, hel, hml, hNl, hHl⟩ := ih _ hltL lChild
                    ⟨List.filter_sublist.trans hxsub.1, List.filter_sublist.trans hxsub.2⟩
                    (validNode_remove hvalid eW.1.2) rfl
                  obtain ⟨tr, yr, Nr, Hr, htr, her, hmr, hNr, hHr⟩ := ih _ hltR rChild
                    ⟨hxsub.1, List.filter_sublist.trans hxsub.2⟩
                    (validNode_filter hvalid _) rfl
                  have hFr : nodeFamily rChild =
                      nodeFamily x \ {eW'.1.2.toFinset, eW.1.2.toFinset} := by
                    ext S
                    simp only [rChild, nodeFamily, Finset.mem_sdiff, Finset.mem_insert,
                      Finset.mem_singleton, List.mem_toFinset, List.mem_map, List.mem_filter,
                      Bool.and_eq_true, Bool.not_eq_true']
                    constructor
                    · rintro ⟨f, ⟨hf, h1, h2⟩, rfl⟩
                      refine ⟨⟨f, hf, rfl⟩, fun h => ?_⟩
                      rcases h with heq | heq
                      · have := (listSetEq_eq_true_iff f.1.2 eW'.1.2).mpr heq
                        rw [this] at h1; cases h1
                      · have := (listSetEq_eq_true_iff f.1.2 eW.1.2).mpr heq
                        rw [this] at h2; cases h2
                    · rintro ⟨⟨f, hf, rfl⟩, hnot⟩
                      refine ⟨f, ⟨hf, ?_, ?_⟩, rfl⟩
                      · cases h : listSetEq f.1.2 eW'.1.2
                        · rfl
                        · exact absurd (Or.inl ((listSetEq_eq_true_iff _ _).mp h)) hnot
                      · cases h : listSetEq f.1.2 eW.1.2
                        · rfl
                        · exact absurd (Or.inr ((listSetEq_eq_true_iff _ _).mp h)) hnot
                  have htree : IsAlg1Tree (nodeGround x) (nodeFamily x)
                      (.branch (degree (nodeFamily x) u) {eW.1.2.toFinset} tl ∅ tr) :=
                    .step6_3_2_all huG hminG hdgt2 hyP hOutFin hdiffEmpty hWNfin
                      ((listRemoveGround_toFinset x.1 eW.1.2) ▸
                        (listRemoveFamily_toFinset x eW.1.2) ▸ htl) (hFr ▸ htr)
                  have hmL : MatchesVal x (addChosenVal [eW] yl)
                      ((tl.bestCover (rootWeight W)).map ({eW.1.2.toFinset} ∪ ·)) := by
                    have h := matchesVal_addChosen hvalid List.filter_sublist
                      (List.nodup_singleton eW)
                      (fun a ha => by simpa [List.mem_singleton.mp ha] using heWMem)
                      (fun a ha hmem => by
                        have := List.mem_singleton.mp ha; subst this
                        have hf := (List.mem_filter.mp hmem).2; rw [hdisjW] at hf; cases hf) hml
                    simpa using h
                  have hmR : MatchesVal x (addChosenVal [] yr)
                      ((tr.bestCover (rootWeight W)).map (∅ ∪ ·)) := by
                    have h := matchesVal_addChosen hvalid List.filter_sublist
                      List.nodup_nil (fun _ h => absurd h List.not_mem_nil)
                      (fun _ h => absurd h List.not_mem_nil) hmr
                    simpa using h
                  have hm : MatchesVal x (minAlgVal (addChosenVal [eW] yl) (addChosenVal [] yr))
                      ((SearchTree.branch (degree (nodeFamily x) u) {eW.1.2.toFinset} tl ∅
                        tr).bestCover (rootWeight W)) :=
                    matchesVal_minAlgVal hxsub.2 hmL hmR
                  exact ⟨_, _, Nl + Nr + 1, max Hl Hr + 1, htree,
                    eval_two_children hxsub hch hel her (matchesVal_value hxsub.2 hmL)
                      (matchesVal_value hxsub.2 hm), hm,
                    by rw [SearchTree.nodes_branch]; omega,
                    by rw [SearchTree.depth_branch]; omega⟩
              | none =>
                have hno1 : ∀ y' ∈ partner (nodeFamily x) u, degreeOut (nodeFamily x) u y' ≠ 1 := by
                  intro y' hy' hEq
                  rw [← listDegreeOut_eq hvalid u y'] at hEq
                  have hy'L : y' ∈ listPartner x.2 u :=
                    List.mem_toFinset.mp (listPartner_toFinset x u ▸ hy')
                  exact absurd (List.find?_eq_none.mp hfind1 y' hy'L) (by simp [hEq])
                have hPne : listPartner x.2 u ≠ [] := by
                  obtain ⟨y₀, hy₀P, -⟩ := hexPos
                  have hy₀L : y₀ ∈ listPartner x.2 u :=
                    List.mem_toFinset.mp (listPartner_toFinset x u ▸ hy₀P)
                  intro h; rw [h] at hy₀L; simp at hy₀L
                obtain ⟨y, hmaxFind, hyPL, hymaxL⟩ := find?_argmax_some hPne (listDegreeOut x.2 u)
                have hyP : y ∈ partner (nodeFamily x) u :=
                  listPartner_toFinset x u ▸ List.mem_toFinset.mpr hyPL
                have hymax : ∀ y' ∈ partner (nodeFamily x) u,
                    degreeOut (nodeFamily x) u y' ≤ degreeOut (nodeFamily x) u y := by
                  intro y' hy'
                  rw [← listDegreeOut_eq hvalid u y', ← listDegreeOut_eq hvalid u y]
                  exact hymaxL y' (List.mem_toFinset.mp (listPartner_toFinset x u ▸ hy'))
                have hInNe : listNeighborIn x.2 u y ≠ [] := by
                  obtain ⟨Z, hZ⟩ := neighborIn_nonempty_of_mem_partner hyP
                  rw [← listNeighborIn_toFinset x u y, List.mem_toFinset, List.mem_map] at hZ
                  obtain ⟨e, he, -⟩ := hZ
                  intro h; rw [h] at he; simp at he
                obtain ⟨eZ, tailZ, hInEq⟩ := List.exists_cons_of_ne_nil hInNe
                have heZIn : eZ ∈ listNeighborIn x.2 u y := hInEq ▸ List.mem_cons_self ..
                have heZMem : eZ ∈ x.2 := (List.mem_filter.mp heZIn).1
                have huZ : u ∈ eZ.1.2 := by
                  have hf := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp heZIn).2).1
                  exact of_decide_eq_true hf
                have hZInFin : eZ.1.2.toFinset ∈ neighborIn (nodeFamily x) u y := by
                  rw [← listNeighborIn_toFinset x u y, List.mem_toFinset, List.mem_map]
                  exact ⟨eZ, heZIn, rfl⟩
                let lChild : AlgNode := (listRemoveGround x.1 eZ.1.2, listRemoveFamily x.2 eZ.1.2)
                let rChild : AlgNode := (x.1, x.2.filter fun f => !listSetEq f.1.2 eZ.1.2)
                have hch : algChildren x = [([eZ], lChild), ([], rChild)] :=
                  algChildren_of_step6_3_3 hXfalse hminFind hd0 hd1 hd2eq hall0F hfind1 hmaxFind
                    hInEq
                have hdisjZ : listDisjoint eZ.1.2 eZ.1.2 = false := by
                  cases h : listDisjoint eZ.1.2 eZ.1.2
                  · rfl
                  · exact absurd (List.mem_toFinset.mpr huZ)
                      (Finset.disjoint_left.mp ((listDisjoint_eq_true_iff _ _).mp h)
                        (List.mem_toFinset.mpr huZ))
                have hltL : lChild.2.length < x.2.length :=
                  length_filter_lt_of_mem heZMem hdisjZ
                have hltR : rChild.2.length < x.2.length := by
                  refine length_filter_lt_of_mem heZMem ?_
                  have hself : listSetEq eZ.1.2 eZ.1.2 = true :=
                    (listSetEq_eq_true_iff _ _).mpr rfl
                  simp [hself]
                obtain ⟨tl, yl, Nl, Hl, htl, hel, hml, hNl, hHl⟩ := ih _ hltL lChild
                  ⟨List.filter_sublist.trans hxsub.1, List.filter_sublist.trans hxsub.2⟩
                  (validNode_remove hvalid eZ.1.2) rfl
                obtain ⟨tr, yr, Nr, Hr, htr, her, hmr, hNr, hHr⟩ := ih _ hltR rChild
                  ⟨hxsub.1, List.filter_sublist.trans hxsub.2⟩
                  (validNode_filter hvalid _) rfl
                have hFr : nodeFamily rChild = (nodeFamily x).erase eZ.1.2.toFinset := by
                  ext S
                  simp only [rChild, nodeFamily, Finset.mem_erase, List.mem_toFinset, List.mem_map,
                    List.mem_filter, Bool.not_eq_true']
                  constructor
                  · rintro ⟨f, ⟨hf, hneq⟩, rfl⟩
                    refine ⟨fun heq => ?_, ⟨f, hf, rfl⟩⟩
                    have := (listSetEq_eq_true_iff f.1.2 eZ.1.2).mpr heq
                    rw [this] at hneq; cases hneq
                  · rintro ⟨hne, ⟨f, hf, rfl⟩⟩
                    refine ⟨f, ⟨hf, ?_⟩, rfl⟩
                    cases h : listSetEq f.1.2 eZ.1.2
                    · rfl
                    · exact absurd ((listSetEq_eq_true_iff _ _).mp h) hne
                have htree : IsAlg1Tree (nodeGround x) (nodeFamily x)
                    (.branch (degree (nodeFamily x) u) {eZ.1.2.toFinset} tl ∅ tr) :=
                  .step6_3_3 huG hminG hdgt2 hexPos hno1 hyP hymax hZInFin
                    ((listRemoveGround_toFinset x.1 eZ.1.2) ▸
                      (listRemoveFamily_toFinset x eZ.1.2) ▸ htl) (hFr ▸ htr)
                have hmL : MatchesVal x (addChosenVal [eZ] yl)
                    ((tl.bestCover (rootWeight W)).map ({eZ.1.2.toFinset} ∪ ·)) := by
                  have h := matchesVal_addChosen hvalid List.filter_sublist
                    (List.nodup_singleton eZ)
                    (fun a ha => by simpa [List.mem_singleton.mp ha] using heZMem)
                    (fun a ha hmem => by
                      have := List.mem_singleton.mp ha; subst this
                      have hf := (List.mem_filter.mp hmem).2; rw [hdisjZ] at hf; cases hf) hml
                  simpa using h
                have hmR : MatchesVal x (addChosenVal [] yr)
                    ((tr.bestCover (rootWeight W)).map (∅ ∪ ·)) := by
                  have h := matchesVal_addChosen hvalid List.filter_sublist
                    List.nodup_nil (fun _ h => absurd h List.not_mem_nil)
                    (fun _ h => absurd h List.not_mem_nil) hmr
                  simpa using h
                have hm : MatchesVal x (minAlgVal (addChosenVal [eZ] yl) (addChosenVal [] yr))
                    ((SearchTree.branch (degree (nodeFamily x) u) {eZ.1.2.toFinset} tl ∅
                      tr).bestCover (rootWeight W)) :=
                  matchesVal_minAlgVal hxsub.2 hmL hmR
                exact ⟨_, _, Nl + Nr + 1, max Hl Hr + 1, htree,
                  eval_two_children hxsub hch hel her (matchesVal_value hxsub.2 hmL)
                    (matchesVal_value hxsub.2 hm), hm,
                  by rw [SearchTree.nodes_branch]; omega,
                  by rw [SearchTree.depth_branch]; omega⟩


end Papers.arxiv_1302_5820
