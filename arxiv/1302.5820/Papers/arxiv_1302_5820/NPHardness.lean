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

public import CslibFrontier.Computability.Complexity.Problems.IndependentSet
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_1302_5820.Defs
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Complexity-Theoretic NP-Hardness and NP-Completeness (Section 2)

Formalizes the complexity-theoretic statements of Section 2 (Theorem 2.1, `main.tex:188-241`,
and its weighted corollary, `main.tex:174-178`) over `Cslib.Complexity` (`NPHard`, `NPComplete`,
`PolyTimeReducible`):

1. `polyTimeReducible_independentSet_maxSetPacking` and `maximumSetPacking_npHard`:
   `Cslib.Complexity.IndependentSet` reduces in polynomial time to `MaximumSetPacking`.
2. `polyTimeReducible_maxSetPacking_mesc` and `mutuallyExclusiveSetCover_npHard`:
   Lu and Lu's gadget (`luBuildSystem`, `maxSetPackingToMESC`) reduces `MaximumSetPacking` in
   polynomial time to `MutuallyExclusiveSetCover` (Theorem 2.1).
3. `polyTimeReducible_mesc_wmesc` and `weightedMutuallyExclusiveSetCover_npHard`:
   unit-weight embedding gives NP-hardness of `WeightedMutuallyExclusiveSetCover`.
4. `mutuallyExclusiveSetCover_npComplete` and `weightedMutuallyExclusiveSetCover_npComplete`:
   both decision problems belong to `NP` and are therefore NP-complete.

For the set-level combinatorial optimization form of Theorem 2.1 (`main.tex:191-240`), see
`Papers.arxiv_1302_5820.OptimizationReduction`.
-/

public section

namespace Papers.arxiv_1302_5820

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Reduction 1: `IndependentSet` $\le_P$ `MaximumSetPacking` -/

/-- For a vertex `v` of `G`, the set `{2 * v} ∪ {2 * i + 1 | edge i is incident to v}`
(guaranteed nonempty, and disjoint for two distinct vertices iff they are non-adjacent). -/
@[expose] def vertexPackingSet (G : Cslib.Complexity.Graph) (v : ℕ) : List ℕ :=
  (2 * v) :: ((G.edges.zipIdx.filter fun p =>
    decide (p.1.1 ≠ p.1.2 ∧ (p.1.1 = v ∨ p.1.2 = v))).map fun p => 2 * p.2 + 1)

/-- Polynomial-time reduction from `Cslib.Complexity.IndependentSet` to `MaximumSetPacking`. -/
@[expose] def indepSetToMaxSetPacking (x : IndependentSetInstance) : List (List ℕ) × ℕ :=
  (x.graph.distinctVertices.map (vertexPackingSet x.graph), x.m)

private theorem computableInPolyTime_vertexPackingSet :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => vertexPackingSet p.1 p.2)
      (encPair encGraph encNat) (encList encNat) := by
  have h1 : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => 2 * p.2)
      (encPair encGraph encNat) encNat :=
    ComputableInPolyTime.binary_mul' (const 2) (snd encGraph encNat)
  have he : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.1.edges)
      (encPair encGraph encNat) (encList (encPair encNat encNat)) := by fun_prop
  have hedges : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ => p.1.edges.zipIdx)
      (encPair encGraph encNat) (encList (encPair (encPair encNat encNat) encUnary)) :=
    (ComputableInPolyTime.zipIdx (encPair encNat encNat)).comp he
  have htest : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × ((ℕ × ℕ) × ℕ) =>
        decide (q.2.1.1 ≠ q.2.1.2 ∧ (q.2.1.1 = q.1.2 ∨ q.2.1.2 = q.1.2)))
      (encPair (encPair encGraph encNat) (encPair (encPair encNat encNat) encUnary)) encBool := by
    fun_prop
  have hfilt : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ =>
        p.1.edges.zipIdx.filter fun e => decide (e.1.1 ≠ e.1.2 ∧ (e.1.1 = p.2 ∨ e.1.2 = p.2)))
      (encPair encGraph encNat) (encList (encPair (encPair encNat encNat) encUnary)) :=
    ComputableInPolyTime.filterWithInput hedges htest
  have hmap : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × ℕ =>
        (p.1.edges.zipIdx.filter fun e =>
          decide (e.1.1 ≠ e.1.2 ∧ (e.1.1 = p.2 ∨ e.1.2 = p.2))).map fun e => 2 * e.2 + 1)
      (encPair encGraph encNat) (encList encNat) := by
    have hstep : ComputableInPolyTime (fun e : (ℕ × ℕ) × ℕ => 2 * e.2 + 1)
        (encPair (encPair encNat encNat) encUnary) encNat := by
      have hidx : ComputableInPolyTime (fun e : (ℕ × ℕ) × ℕ => e.2)
          (encPair (encPair encNat encNat) encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (snd (encPair encNat encNat) encUnary)
      exact ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' (const 2) hidx)
        (const 1)
    exact (ComputableInPolyTime.map hstep).comp hfilt
  exact ComputableInPolyTime.cons' h1 hmap

private theorem computableInPolyTime_indepSetToMaxSetPacking :
    ComputableInPolyTime indepSetToMaxSetPacking encIndependentSetInstance encMaxSetPacking := by
  have hG : ComputableInPolyTime (fun x : IndependentSetInstance => x.graph)
      encIndependentSetInstance encGraph := by fun_prop
  have hV : ComputableInPolyTime (fun x : IndependentSetInstance => x.graph.distinctVertices)
      encIndependentSetInstance (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hG
  have hsets : ComputableInPolyTime
      (fun x : IndependentSetInstance => x.graph.distinctVertices.map (vertexPackingSet x.graph))
      encIndependentSetInstance encNatSetList :=
    ComputableInPolyTime.mapWithInput hV
      (computableInPolyTime_vertexPackingSet.comp
        ((hG.comp (fst encIndependentSetInstance encNat)).prod
          (snd encIndependentSetInstance encNat)))
  exact hsets.prod (by fun_prop)

private theorem vertexPackingSet_disjoint_iff (G : Cslib.Complexity.Graph) {u v : ℕ} (huv : u ≠ v) :
    (∀ a, a ∈ vertexPackingSet G u → a ∉ vertexPackingSet G v) ↔ ¬ G.toSimpleGraph.Adj u v := by
  constructor
  · intro hdisj hadj
    rw [Graph.toSimpleGraph_adj] at hadj
    obtain ⟨hne, he | he⟩ := hadj
    · obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp he
      have hzip : ((u, v), i) ∈ G.edges.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?]
        simp [List.getElem?_eq_getElem hi, hget]
      have hu : 2 * i + 1 ∈ vertexPackingSet G u :=
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨((u, v), i),
          List.mem_filter.mpr ⟨hzip, by simp [hne]⟩, rfl⟩)
      have hv : 2 * i + 1 ∈ vertexPackingSet G v :=
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨((u, v), i),
          List.mem_filter.mpr ⟨hzip, by simp [hne]⟩, rfl⟩)
      exact hdisj (2 * i + 1) hu hv
    · obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp he
      have hzip : ((v, u), i) ∈ G.edges.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?]
        simp [List.getElem?_eq_getElem hi, hget]
      have hu : 2 * i + 1 ∈ vertexPackingSet G u :=
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨((v, u), i),
          List.mem_filter.mpr ⟨hzip, by simp [hne.symm]⟩, rfl⟩)
      have hv : 2 * i + 1 ∈ vertexPackingSet G v :=
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨((v, u), i),
          List.mem_filter.mpr ⟨hzip, by simp [hne.symm]⟩, rfl⟩)
      exact hdisj (2 * i + 1) hu hv
  · intro hnadj a hau hav
    rw [vertexPackingSet, List.mem_cons] at hau hav
    rcases hau with rfl | hau <;> rcases hav with hEq | hav
    · exact huv (by omega)
    · obtain ⟨p, _, hp⟩ := List.mem_map.mp hav; omega
    · obtain ⟨p, _, hp⟩ := List.mem_map.mp hau; omega
    · obtain ⟨p₁, hp₁, ha₁⟩ := List.mem_map.mp hau
      obtain ⟨p₂, hp₂, ha₂⟩ := List.mem_map.mp hav
      have hidx : p₁.2 = p₂.2 := by omega
      rw [List.mem_filter] at hp₁ hp₂
      have hget₁ : G.edges[p₁.2]? = some p₁.1 := by
        simpa using (List.mem_zipIdx_iff_getElem?.mp hp₁.1)
      have hget₂ : G.edges[p₂.2]? = some p₂.1 := by
        simpa using (List.mem_zipIdx_iff_getElem?.mp hp₂.1)
      rw [hidx] at hget₁
      have hpEq : p₁.1 = p₂.1 := Option.some.inj (hget₁.symm.trans hget₂)
      have h1 := of_decide_eq_true hp₁.2
      have h2 := of_decide_eq_true hp₂.2
      rw [hpEq] at h1
      have hmem : p₂.1 ∈ G.edges := List.mem_of_getElem? hget₂
      apply hnadj
      rw [Graph.toSimpleGraph_adj]
      refine ⟨huv, ?_⟩
      rcases h1.2 with h1a | h1b <;> rcases h2.2 with h2a | h2b
      · exact absurd (h1a.symm.trans h2a) huv
      · exact Or.inl (by rwa [← h1a, ← h2b])
      · exact Or.inr (by rwa [← h2a, ← h1b])
      · exact absurd (h1b.symm.trans h2b) huv

private theorem indepSetToMaxSetPacking_mem_iff (x : IndependentSetInstance) :
    x ∈ IndependentSet ↔ indepSetToMaxSetPacking x ∈ MaximumSetPacking := by
  rw [mem_IndependentSet_iff, indepSetToMaxSetPacking, mem_MaximumSetPacking_iff]
  set V := x.graph.distinctVertices
  have hnd : V.Nodup := x.graph.nodup_distinctVertices
  constructor
  · rintro ⟨S, hSV, hS⟩
    have hS' : ∀ v ∈ S, v ∈ V := fun v hv => Graph.mem_distinctVertices.mpr (hSV v hv)
    let toIdx : {v // v ∈ S} → Fin (V.map (vertexPackingSet x.graph)).length := fun p =>
      ⟨V.idxOf p.1, by rw [List.length_map]; exact List.idxOf_lt_length_of_mem (hS' p.1 p.2)⟩
    have hinj : Function.Injective toIdx := by
      intro p₁ p₂ hEq
      apply Subtype.ext
      have hidx : V.idxOf p₁.1 = V.idxOf p₂.1 := congrArg Fin.val hEq
      have h1 := List.getElem_idxOf (xs := V) (x := p₁.1)
        (List.idxOf_lt_length_of_mem (hS' p₁.1 p₁.2))
      have h2 := List.getElem_idxOf (xs := V) (x := p₂.1)
        (List.idxOf_lt_length_of_mem (hS' p₂.1 p₂.2))
      rw [← h1, ← h2]
      congr 1
    let P : Finset (Fin (V.map (vertexPackingSet x.graph)).length) := S.attach.image toIdx
    refine ⟨P, ?_, ?_⟩
    · intro i hi j hj hij
      obtain ⟨p₁, -, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨p₂, -, rfl⟩ := Finset.mem_image.mp hj
      have huv : p₁.1 ≠ p₂.1 := fun h => hij (congrArg toIdx (Subtype.ext h))
      have hget₁ : (V.map (vertexPackingSet x.graph))[toIdx p₁] =
          vertexPackingSet x.graph p₁.1 := by
        change (V.map (vertexPackingSet x.graph))[V.idxOf p₁.1]'(by
          rw [List.length_map]; exact List.idxOf_lt_length_of_mem (hS' p₁.1 p₁.2)) = _
        rw [List.getElem_map, List.getElem_idxOf]
      have hget₂ : (V.map (vertexPackingSet x.graph))[toIdx p₂] =
          vertexPackingSet x.graph p₂.1 := by
        change (V.map (vertexPackingSet x.graph))[V.idxOf p₂.1]'(by
          rw [List.length_map]; exact List.idxOf_lt_length_of_mem (hS' p₂.1 p₂.2)) = _
        rw [List.getElem_map, List.getElem_idxOf]
      rw [hget₁, hget₂]
      exact (vertexPackingSet_disjoint_iff x.graph huv).mpr (hS.isIndepSet p₁.2 p₂.2 huv)
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hS.card_eq]
  · rintro ⟨P, hP, hcard⟩
    let S : Finset ℕ := P.image fun i => V[i.1]'(by simpa using i.isLt)
    have hinj : Function.Injective (fun i : Fin (V.map (vertexPackingSet x.graph)).length =>
        V[i.1]'(by simpa using i.isLt)) := by
      intro i j hEq
      apply Fin.ext
      exact (List.Nodup.getElem_inj_iff hnd).mp hEq
    have hSV : ∀ v ∈ S, v ∈ x.graph.vertices := by
      intro v hv
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
      exact Graph.mem_distinctVertices.mp (List.getElem_mem _)
    have hScard : x.m ≤ S.card := by
      rwa [Finset.card_image_of_injective _ hinj]
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hScard
    refine ⟨T, fun v hv => hSV v (hTS hv), ?_, hTcard⟩
    intro u hu v hv huv
    obtain ⟨i, hiP, rfl⟩ := Finset.mem_image.mp (hTS hu)
    obtain ⟨j, hjP, rfl⟩ := Finset.mem_image.mp (hTS hv)
    have hij : i ≠ j := fun h => huv (by subst h; rfl)
    have hdisj : ∀ u ∈ (V.map (vertexPackingSet x.graph))[i],
        u ∉ (V.map (vertexPackingSet x.graph))[j] := hP hiP hjP hij
    have hgi : (V.map (vertexPackingSet x.graph))[i] =
        vertexPackingSet x.graph (V[i.1]'(by simpa using i.isLt)) := by
      change (V.map (vertexPackingSet x.graph))[i.1]'i.isLt = _
      exact List.getElem_map _
    have hgj : (V.map (vertexPackingSet x.graph))[j] =
        vertexPackingSet x.graph (V[j.1]'(by simpa using j.isLt)) := by
      change (V.map (vertexPackingSet x.graph))[j.1]'j.isLt = _
      exact List.getElem_map _
    rw [hgi, hgj] at hdisj
    exact (vertexPackingSet_disjoint_iff x.graph huv).mp hdisj

/-- `Cslib.Complexity.IndependentSet` reduces in polynomial time to `MaximumSetPacking`. -/
theorem polyTimeReducible_independentSet_maxSetPacking :
    PolyTimeReducible encIndependentSetInstance encMaxSetPacking
      IndependentSet MaximumSetPacking :=
  ⟨indepSetToMaxSetPacking, computableInPolyTime_indepSetToMaxSetPacking,
    indepSetToMaxSetPacking_mem_iff⟩

/-- **Maximum Set Packing is NP-hard** (`arXiv:1302.5820`, Section 2). -/
theorem maximumSetPacking_npHard : NPHard encMaxSetPacking MaximumSetPacking :=
  IndependentSet_npHard.trans polyTimeReducible_independentSet_maxSetPacking

/-! ### Reduction 2: `MaximumSetPacking` $\le_P$ `MutuallyExclusiveSetCover` (Theorem 2.1) -/

/-- Auxiliary builder for the nonempty-sets case of Lu and Lu's reduction (`main.tex:191-204`):
given nonempty sets `Spos` with deduplicated ground elements `X'` of length `n ≥ 1`, produces the
`SetSystem` `(X, F' ∪ F'' ∪ F''')` and target bound `(m - kpos) * n + m + (n - 1)`. -/
@[expose] def luBuildSystem (Spos : List (List ℕ)) (X' : List ℕ) (kpos : ℕ) : SetSystem × ℕ :=
  let m := Spos.length
  let n := X'.length
  let groundX : List ℕ :=
    (X'.map (2 * ·)) ++
      ((List.range m).flatMap fun i =>
        (List.range (n + 1)).map fun j => 2 * (i * (n + 1) + j) + 1)
  let f1 : List (List ℕ) := X'.map fun x => [2 * x]
  let f2 : List (List ℕ) := Spos.zipIdx.map fun p =>
    (p.1.map (2 * ·)) ++ ((List.range (n + 1)).map fun j => 2 * (p.2 * (n + 1) + j) + 1)
  let f3 : List (List ℕ) := (List.range m).flatMap fun i =>
    (List.range (n + 1)).map fun j => [2 * (i * (n + 1) + j) + 1]
  (⟨groundX, f1 ++ f2 ++ f3⟩, (m - kpos) * n + m + (n - 1))

/-- Polynomial-time Karp reduction from `MaximumSetPacking` to `MutuallyExclusiveSetCover`,
implementing Lu and Lu's construction (`main.tex:191-240`) on the nonempty sets after accounting
for any empty sets. -/
@[expose] def maxSetPackingToMESC (p : List (List ℕ) × ℕ) : SetSystem × ℕ :=
  let e := p.1.countP List.isEmpty
  let Spos := p.1.filter fun A => !A.isEmpty
  if p.2 ≤ e then (⟨[], []⟩, 0)
  else if Spos.length < p.2 - e then (⟨[0], []⟩, 0)
  else
    let X' := Spos.flatten.eraseDupsBy fun a b => decide (a = b)
    luBuildSystem Spos X' (p.2 - e)

private theorem computableInPolyTime_luBuildSystem :
    ComputableInPolyTime
      (fun q : (List (List ℕ) × List ℕ) × ℕ => luBuildSystem q.1.1 q.1.2 q.2)
      (encPair (encPair encNatSetList (encList encNat)) encNat) encSetCover := by
  let encQ := encPair (encPair encNatSetList (encList encNat)) encNat
  have hSpos : ComputableInPolyTime (fun q : (List (List ℕ) × List ℕ) × ℕ => q.1.1)
      encQ encNatSetList := (fst _ _).comp (fst _ _)
  have hX' : ComputableInPolyTime (fun q : (List (List ℕ) × List ℕ) × ℕ => q.1.2)
      encQ (encList encNat) := (snd _ _).comp (fst _ _)
  have hkpos : ComputableInPolyTime (fun q : (List (List ℕ) × List ℕ) × ℕ => q.2)
      encQ encNat := snd _ _
  have hmU : ComputableInPolyTime (fun q : (List (List ℕ) × List ℕ) × ℕ => q.1.1.length)
      encQ encUnary := (ComputableInPolyTime.length_list (encList encNat)).comp hSpos
  have hnU : ComputableInPolyTime (fun q : (List (List ℕ) × List ℕ) × ℕ => q.1.2.length)
      encQ encUnary := (ComputableInPolyTime.length_list encNat).comp hX'
  have hmB : ComputableInPolyTime (fun q : (List (List ℕ) × List ℕ) × ℕ => q.1.1.length)
      encQ encNat := ComputableInPolyTime.unary_to_binary.comp hmU
  have hnB : ComputableInPolyTime (fun q : (List (List ℕ) × List ℕ) × ℕ => q.1.2.length)
      encQ encNat := ComputableInPolyTime.unary_to_binary.comp hnU
  have hn1U : ComputableInPolyTime (fun q : (List (List ℕ) × List ℕ) × ℕ => q.1.2.length + 1)
      encQ encUnary := ComputableInPolyTime.unary_add.comp (hnU.prod (const 1))
  have hn1B : ComputableInPolyTime (fun q : (List (List ℕ) × List ℕ) × ℕ => q.1.2.length + 1)
      encQ encNat := ComputableInPolyTime.binary_add' hnB (const 1)
  have hrow : ComputableInPolyTime
      (fun r : ((List (List ℕ) × List ℕ) × ℕ) × ℕ =>
        (List.range (r.1.1.2.length + 1)).map fun j =>
          2 * (r.2 * (r.1.1.2.length + 1) + j) + 1)
      (encPair encQ encUnary) (encList encNat) := by
    have hrng : ComputableInPolyTime
        (fun r : ((List (List ℕ) × List ℕ) × ℕ) × ℕ => List.range (r.1.1.2.length + 1))
        (encPair encQ encUnary) (encList encUnary) :=
      ComputableInPolyTime.range.comp (hn1U.comp (fst encQ encUnary))
    have hbody : ComputableInPolyTime
        (fun s : (((List (List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ =>
          2 * (s.1.2 * (s.1.1.1.2.length + 1) + s.2) + 1)
        (encPair (encPair encQ encUnary) encUnary) encNat := by
      have hiB : ComputableInPolyTime
          (fun s : (((List (List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => s.1.2)
          (encPair (encPair encQ encUnary) encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp
          ((snd encQ encUnary).comp (fst (encPair encQ encUnary) encUnary))
      have hjB : ComputableInPolyTime
          (fun s : (((List (List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => s.2)
          (encPair (encPair encQ encUnary) encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (snd (encPair encQ encUnary) encUnary)
      have hn1B' : ComputableInPolyTime
          (fun s : (((List (List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => s.1.1.1.2.length + 1)
          (encPair (encPair encQ encUnary) encUnary) encNat :=
        hn1B.comp ((fst encQ encUnary).comp (fst (encPair encQ encUnary) encUnary))
      exact ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul' (const 2)
          (ComputableInPolyTime.binary_add'
            (ComputableInPolyTime.binary_mul' hiB hn1B') hjB))
        (const 1)
    exact ComputableInPolyTime.mapWithInput hrng hbody
  have hXmap : ComputableInPolyTime (fun q : (List (List ℕ) × List ℕ) × ℕ => q.1.2.map (2 * ·))
      encQ (encList encNat) :=
    (ComputableInPolyTime.map (ComputableInPolyTime.binary_mul' (const 2) id')).comp hX'
  have hTflat : ComputableInPolyTime
      (fun q : (List (List ℕ) × List ℕ) × ℕ =>
        (List.range q.1.1.length).flatMap fun i =>
          (List.range (q.1.2.length + 1)).map fun j =>
            2 * (i * (q.1.2.length + 1) + j) + 1)
      encQ (encList encNat) :=
    ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hmU) hrow
  have hground : ComputableInPolyTime
      (fun q : (List (List ℕ) × List ℕ) × ℕ =>
        q.1.2.map (2 * ·) ++ (List.range q.1.1.length).flatMap fun i =>
          (List.range (q.1.2.length + 1)).map fun j =>
            2 * (i * (q.1.2.length + 1) + j) + 1)
      encQ (encList encNat) :=
    ComputableInPolyTime.listAppend' hXmap hTflat
  have hf1 : ComputableInPolyTime
      (fun q : (List (List ℕ) × List ℕ) × ℕ => q.1.2.map fun x => [2 * x])
      encQ encNatSetList :=
    (ComputableInPolyTime.map (ComputableInPolyTime.cons'
      (ComputableInPolyTime.binary_mul' (const 2) id') (const []))).comp hX'
  have hf2 : ComputableInPolyTime
      (fun q : (List (List ℕ) × List ℕ) × ℕ =>
        q.1.1.zipIdx.map fun p =>
          p.1.map (2 * ·) ++ (List.range (q.1.2.length + 1)).map fun j =>
            2 * (p.2 * (q.1.2.length + 1) + j) + 1)
      encQ encNatSetList := by
    have hzip : ComputableInPolyTime
        (fun q : (List (List ℕ) × List ℕ) × ℕ => q.1.1.zipIdx)
        encQ (encList (encPair (encList encNat) encUnary)) :=
      (ComputableInPolyTime.zipIdx (encList encNat)).comp hSpos
    have hbody : ComputableInPolyTime
        (fun s : ((List (List ℕ) × List ℕ) × ℕ) × (List ℕ × ℕ) =>
          s.2.1.map (2 * ·) ++ (List.range (s.1.1.2.length + 1)).map fun j =>
            2 * (s.2.2 * (s.1.1.2.length + 1) + j) + 1)
        (encPair encQ (encPair (encList encNat) encUnary)) (encList encNat) := by
      have hleft : ComputableInPolyTime
          (fun s : ((List (List ℕ) × List ℕ) × ℕ) × (List ℕ × ℕ) => s.2.1.map (2 * ·))
          (encPair encQ (encPair (encList encNat) encUnary)) (encList encNat) :=
        (ComputableInPolyTime.map (ComputableInPolyTime.binary_mul' (const 2) id')).comp
          ((fst (encList encNat) encUnary).comp (snd encQ (encPair (encList encNat) encUnary)))
      have hright : ComputableInPolyTime
          (fun s : ((List (List ℕ) × List ℕ) × ℕ) × (List ℕ × ℕ) =>
            (List.range (s.1.1.2.length + 1)).map fun j =>
              2 * (s.2.2 * (s.1.1.2.length + 1) + j) + 1)
          (encPair encQ (encPair (encList encNat) encUnary)) (encList encNat) :=
        hrow.comp ((fst encQ _).prod ((snd (encList encNat) encUnary).comp (snd encQ _)))
      exact ComputableInPolyTime.listAppend' hleft hright
    exact ComputableInPolyTime.mapWithInput hzip hbody
  have hf3 : ComputableInPolyTime
      (fun q : (List (List ℕ) × List ℕ) × ℕ =>
        (List.range q.1.1.length).flatMap fun i =>
          (List.range (q.1.2.length + 1)).map fun j =>
            [2 * (i * (q.1.2.length + 1) + j) + 1])
      encQ encNatSetList := by
    have hrow3 : ComputableInPolyTime
        (fun r : ((List (List ℕ) × List ℕ) × ℕ) × ℕ =>
          (List.range (r.1.1.2.length + 1)).map fun j =>
            [2 * (r.2 * (r.1.1.2.length + 1) + j) + 1])
        (encPair encQ encUnary) encNatSetList := by
      have hmapSing : ComputableInPolyTime (fun l : List ℕ => l.map fun v => [v])
          (encList encNat) encNatSetList :=
        ComputableInPolyTime.map (ComputableInPolyTime.cons' id' (const []))
      have heq : (fun r : ((List (List ℕ) × List ℕ) × ℕ) × ℕ =>
          (List.range (r.1.1.2.length + 1)).map fun j =>
            [2 * (r.2 * (r.1.1.2.length + 1) + j) + 1]) =
          (fun l : List ℕ => l.map fun v => [v]) ∘
            (fun r : ((List (List ℕ) × List ℕ) × ℕ) × ℕ =>
              (List.range (r.1.1.2.length + 1)).map fun j =>
                2 * (r.2 * (r.1.1.2.length + 1) + j) + 1) := by
        funext r; simp [Function.comp_def]
      rw [heq]
      exact hmapSing.comp hrow
    exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hmU) hrow3
  have hsets : ComputableInPolyTime
      (fun q : (List (List ℕ) × List ℕ) × ℕ => (luBuildSystem q.1.1 q.1.2 q.2).1.sets)
      encQ encNatSetList :=
    ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hf1 hf2) hf3
  have hsys : ComputableInPolyTime
      (fun q : (List (List ℕ) × List ℕ) × ℕ => (luBuildSystem q.1.1 q.1.2 q.2).1)
      encQ encSetSystem :=
    computableInPolyTime_setSystemMk hground hsets
  have hbound : ComputableInPolyTime
      (fun q : (List (List ℕ) × List ℕ) × ℕ =>
        (q.1.1.length - q.2) * q.1.2.length + q.1.1.length + (q.1.2.length - 1))
      encQ encNat :=
    ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_sub' hmB hkpos) hnB)
        hmB)
      (ComputableInPolyTime.binary_sub' hnB (const 1))
  exact hsys.prod hbound

private theorem computableInPolyTime_mspSpos :
    ComputableInPolyTime (fun p : List (List ℕ) × ℕ => p.1.filter fun A => !A.isEmpty)
      encMaxSetPacking encNatSetList :=
  ComputableInPolyTime.filterWithInput (fst _ _)
    (ComputableInPolyTime.bool_not.comp
      ((ComputableInPolyTime.listIsEmpty (encA := encNat)).comp (snd _ _)))

private theorem computableInPolyTime_mspX' :
    ComputableInPolyTime
      (fun p : List (List ℕ) × ℕ =>
        (p.1.filter fun A => !A.isEmpty).flatten.eraseDupsBy fun a b => decide (a = b))
      encMaxSetPacking (encList encNat) :=
  ComputableInPolyTime.eraseDupsByWithInput
    ((ComputableInPolyTime.flatten encNat).comp computableInPolyTime_mspSpos)
    (ComputableInPolyTime.decide_eq'
      ((snd encMaxSetPacking encNat).comp (fst _ _)) (snd _ _))

private theorem computableInPolyTime_mspCountEmpty :
    ComputableInPolyTime (fun p : List (List ℕ) × ℕ => p.1.countP List.isEmpty)
      encMaxSetPacking encNat :=
  ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.countPWithInput (fst _ _)
      ((ComputableInPolyTime.listIsEmpty (encA := encNat)).comp (snd _ _)))

private theorem computableInPolyTime_mspCond1 :
    ComputableInPolyTime (fun p : List (List ℕ) × ℕ => decide (p.2 ≤ p.1.countP List.isEmpty))
      encMaxSetPacking encBool :=
  ComputableInPolyTime.binary_le' (snd encNatSetList encNat) computableInPolyTime_mspCountEmpty

private theorem computableInPolyTime_mspCond2 :
    ComputableInPolyTime
      (fun p : List (List ℕ) × ℕ =>
        decide ((p.1.filter fun A => !A.isEmpty).length < p.2 - p.1.countP List.isEmpty))
      encMaxSetPacking encBool :=
  ComputableInPolyTime.binary_lt'
    (ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list (encList encNat)).comp computableInPolyTime_mspSpos))
    (ComputableInPolyTime.binary_sub' (snd encNatSetList encNat) computableInPolyTime_mspCountEmpty)

private theorem computableInPolyTime_mspBuild :
    ComputableInPolyTime
      (fun p : List (List ℕ) × ℕ =>
        luBuildSystem (p.1.filter fun A => !A.isEmpty)
          ((p.1.filter fun A => !A.isEmpty).flatten.eraseDupsBy fun a b => decide (a = b))
          (p.2 - p.1.countP List.isEmpty))
      encMaxSetPacking encSetCover := by
  have hkpos : ComputableInPolyTime (fun p : List (List ℕ) × ℕ => p.2 - p.1.countP List.isEmpty)
      encMaxSetPacking encNat :=
    ComputableInPolyTime.binary_sub' (snd encNatSetList encNat) computableInPolyTime_mspCountEmpty
  have hcomp := computableInPolyTime_luBuildSystem.comp'
    ((computableInPolyTime_mspSpos.prod computableInPolyTime_mspX').prod hkpos)
  convert hcomp using 1

private theorem computableInPolyTime_maxSetPackingToMESC :
    ComputableInPolyTime maxSetPackingToMESC encMaxSetPacking encSetCover := by
  have hc1 : ComputableInPolyTime (fun _ : List (List ℕ) × ℕ => ((⟨[], []⟩ : SetSystem), 0))
      encMaxSetPacking encSetCover := const ((⟨[], []⟩ : SetSystem), 0)
  have hc2 : ComputableInPolyTime (fun _ : List (List ℕ) × ℕ => ((⟨[0], []⟩ : SetSystem), 0))
      encMaxSetPacking encSetCover := const ((⟨[0], []⟩ : SetSystem), 0)
  have hite : ComputableInPolyTime
      (fun p : List (List ℕ) × ℕ =>
        if decide (p.2 ≤ p.1.countP List.isEmpty) then (⟨[], []⟩, 0)
        else if decide ((p.1.filter fun A => !A.isEmpty).length < p.2 - p.1.countP List.isEmpty)
          then (⟨[0], []⟩, 0)
        else luBuildSystem (p.1.filter fun A => !A.isEmpty)
          ((p.1.filter fun A => !A.isEmpty).flatten.eraseDupsBy fun a b => decide (a = b))
          (p.2 - p.1.countP List.isEmpty))
      encMaxSetPacking encSetCover :=
    ComputableInPolyTime.ite' computableInPolyTime_mspCond1 hc1
      (ComputableInPolyTime.ite' computableInPolyTime_mspCond2 hc2 computableInPolyTime_mspBuild)
  have hfn : maxSetPackingToMESC = fun p : List (List ℕ) × ℕ =>
      if decide (p.2 ≤ p.1.countP List.isEmpty) then (⟨[], []⟩, 0)
      else if decide ((p.1.filter fun A => !A.isEmpty).length < p.2 - p.1.countP List.isEmpty)
        then (⟨[0], []⟩, 0)
      else luBuildSystem (p.1.filter fun A => !A.isEmpty)
        ((p.1.filter fun A => !A.isEmpty).flatten.eraseDupsBy fun a b => decide (a = b))
        (p.2 - p.1.countP List.isEmpty) := by
    funext p
    dsimp only [maxSetPackingToMESC]
    by_cases h1 : p.2 ≤ p.1.countP List.isEmpty
    · simp only [h1, ↓reduceIte, decide_true]
    · by_cases h2 : (p.1.filter fun A => !A.isEmpty).length < p.2 - p.1.countP List.isEmpty
      · simp only [h1, h2, ↓reduceIte, decide_false, Bool.false_eq_true, decide_true]
      · simp only [h1, h2, ↓reduceIte, decide_false, Bool.false_eq_true]
  rwa [hfn]

private theorem div_eq_of_mul_add_lt {i j k : ℕ} (hj : j < k) :
    (i * k + j) / k = i := by
  have hk : 0 < k := Nat.zero_lt_of_lt hj
  rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt hj, Nat.add_zero]

private theorem flatMap_range_eq_map (m k : ℕ) :
    ((List.range m).flatMap fun i =>
      (List.range k).map fun j => [2 * (i * k + j) + 1]) =
    (List.range (m * k)).map fun t => [2 * t + 1] := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih,
      Nat.succ_mul, List.range_add, List.map_append, List.map_map]
    rfl

private theorem luBuildSystem_correct {Spos : List (List ℕ)} {X' : List ℕ} {kpos : ℕ}
    (hnonempty : ∀ A ∈ Spos, A ≠ []) (hndX : X'.Nodup)
    (hX'_mem : ∀ x, x ∈ X' ↔ x ∈ Spos.flatten)
    (hk1 : 1 ≤ kpos) (hkm : kpos ≤ Spos.length) :
    (Spos, kpos) ∈ MaximumSetPacking ↔ luBuildSystem Spos X' kpos ∈ MutuallyExclusiveSetCover := by
  classical
  let m := Spos.length
  let n := X'.length
  have hSpos_ne : Spos ≠ [] := by intro h; simp [h] at hkm; omega
  have hn : 1 ≤ n := by
    obtain ⟨A, hAS⟩ := List.exists_mem_of_ne_nil Spos hSpos_ne
    obtain ⟨x, hxA⟩ := List.exists_mem_of_ne_nil A (hnonempty A hAS)
    exact List.length_pos_of_mem ((hX'_mem x).mpr (List.mem_flatten.mpr ⟨A, hAS, hxA⟩))
  let sys := (luBuildSystem Spos X' kpos).1
  let f1 : List (List ℕ) := X'.map fun x => [2 * x]
  let f2 : List (List ℕ) := Spos.zipIdx.map fun p =>
    (p.1.map (2 * ·)) ++ ((List.range (n + 1)).map fun j => 2 * (p.2 * (n + 1) + j) + 1)
  let f3 : List (List ℕ) := (List.range m).flatMap fun i =>
    (List.range (n + 1)).map fun j => [2 * (i * (n + 1) + j) + 1]
  have hf3_eq : f3 = (List.range (m * (n + 1))).map fun t => [2 * t + 1] :=
    flatMap_range_eq_map m (n + 1)
  have hlen1 : f1.length = n := by simp [f1, n]
  have hlen2 : f2.length = m := by simp [f2, m]
  have hlen3 : f3.length = m * (n + 1) := by rw [hf3_eq]; simp
  have hsys_len : sys.sets.length = n + m + m * (n + 1) := by
    change (f1 ++ f2 ++ f3).length = _
    simp only [List.length_append, hlen1, hlen2, hlen3]
  have hlt_prod : ∀ i j, i < m → j < n + 1 → i * (n + 1) + j < m * (n + 1) := by
    intro i j hi hj
    calc i * (n + 1) + j < i * (n + 1) + (n + 1) := by omega
      _ = (i + 1) * (n + 1) := by ring
      _ ≤ m * (n + 1) := Nat.mul_le_mul_right _ hi
  have hget_f1 : ∀ idx (h : idx < n),
      sys.sets[idx]'(by omega) = [2 * X'[idx]'h] := by
    intro idx h
    have h1 : idx < (f1 ++ f2).length := by simp [hlen1, hlen2]; omega
    change (f1 ++ f2 ++ f3)[idx]'(by simp [hlen1, hlen2, hlen3]; omega) = _
    rw [List.getElem_append_left h1, List.getElem_append_left (by omega)]
    simp [f1]
  have hget_f2 : ∀ i (hi : i < m),
      sys.sets[n + i]'(by omega) =
        (Spos[i]'hi).map (2 * ·) ++
          ((List.range (n + 1)).map fun j => 2 * (i * (n + 1) + j) + 1) := by
    intro i hi
    have h1 : n + i < (f1 ++ f2).length := by simp [hlen1, hlen2]; omega
    change (f1 ++ f2 ++ f3)[n + i]'(by simp [hlen1, hlen2, hlen3]; omega) = _
    rw [List.getElem_append_left h1, List.getElem_append_right (by omega)]
    have hsub : n + i - f1.length = i := by omega
    simp [f2, hsub]
  have hget_f3 : ∀ i (hi : i < m) j (hj : j < n + 1),
      sys.sets[n + m + (i * (n + 1) + j)]'(by have := hlt_prod i j hi hj; omega) =
        [2 * (i * (n + 1) + j) + 1] := by
    intro i hi j hj
    have hp := hlt_prod i j hi hj
    change (f1 ++ f2 ++ f3)[n + m + (i * (n + 1) + j)]'(by simp [hlen1, hlen2, hlen3]; omega) = _
    rw [List.getElem_append_right (by simp [hlen1, hlen2])]
    have hsub : n + m + (i * (n + 1) + j) - (f1 ++ f2).length = i * (n + 1) + j := by
      simp [hlen1, hlen2]
    have hflat : f3[i * (n + 1) + j]'(by rw [hlen3]; exact hp) =
        [2 * (i * (n + 1) + j) + 1] := by
      simp [hf3_eq]
    simpa only [hsub] using hflat
  rw [mem_MaximumSetPacking_iff, mem_MutuallyExclusiveSetCover_iff]
  change (∃ P : Finset (Fin m), IsSetPackingIdx Spos P ∧ kpos ≤ P.card) ↔
    ∃ C : Finset (Fin sys.sets.length), IsSetSystemMESC sys C ∧
      C.card ≤ (m - kpos) * n + m + (n - 1)
  constructor
  · rintro ⟨P, hP, hPcard⟩
    let C2 : Finset (Fin sys.sets.length) := P.image fun i => ⟨n + i.1, by omega⟩
    let C3 : Finset (Fin sys.sets.length) :=
      ((Finset.univ \ P) ×ˢ (Finset.univ : Finset (Fin (n + 1)))).image fun p =>
        ⟨n + m + (p.1.1 * (n + 1) + p.2.1), by
          have := hlt_prod p.1.1 p.2.1 p.1.isLt p.2.isLt; omega⟩
    let uncov : Finset (Fin n) :=
      Finset.univ.filter fun idx => ∀ i ∈ P, X'[idx.1]'idx.isLt ∉ Spos[i.1]'i.isLt
    let C1 : Finset (Fin sys.sets.length) := uncov.image fun idx => ⟨idx.1, by omega⟩
    let C : Finset (Fin sys.sets.length) := C1 ∪ C2 ∪ C3
    refine ⟨C, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro u hu
      change u ∈ (X'.map (2 * ·)) ++ ((List.range m).flatMap fun i =>
        (List.range (n + 1)).map fun j => 2 * (i * (n + 1) + j) + 1) at hu
      rw [List.mem_append] at hu
      rcases hu with hL | hR
      · obtain ⟨x, hxX, rfl⟩ := List.mem_map.mp hL
        by_cases hcov : ∃ i ∈ P, x ∈ Spos[i.1]'i.isLt
        · obtain ⟨i, hiP, hxi⟩ := hcov
          refine ⟨⟨n + i.1, by omega⟩,
            Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hiP)), ?_⟩
          change 2 * x ∈ sys.sets[n + i.1]'(by omega)
          rw [hget_f2 i.1 i.isLt]
          exact List.mem_append_left _ (List.mem_map.mpr ⟨x, hxi, rfl⟩)
        · obtain ⟨idx, hidx, hgetx⟩ := List.mem_iff_getElem.mp hxX
          have huncov : (⟨idx, hidx⟩ : Fin n) ∈ uncov :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hiP hmem =>
              hcov ⟨i, hiP, hgetx ▸ hmem⟩⟩
          refine ⟨⟨idx, by omega⟩, Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_image_of_mem _ huncov)), ?_⟩
          change 2 * x ∈ sys.sets[idx]'(by omega)
          rw [hget_f1 idx hidx, hgetx]
          exact List.mem_singleton_self _
      · obtain ⟨i, hi, hrow⟩ := List.mem_flatMap.mp hR
        rw [List.mem_range] at hi
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hrow
        rw [List.mem_range] at hj
        by_cases hiP : (⟨i, hi⟩ : Fin m) ∈ P
        · refine ⟨⟨n + i, by omega⟩,
            Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hiP)), ?_⟩
          change _ ∈ sys.sets[n + i]'(by omega)
          rw [hget_f2 i hi]
          exact List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
        · have hmem3 : (⟨i, hi⟩, ⟨j, hj⟩) ∈
              (Finset.univ \ P) ×ˢ (Finset.univ : Finset (Fin (n + 1))) :=
            Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiP⟩,
              Finset.mem_univ _⟩
          have hp := hlt_prod i j hi hj
          refine ⟨⟨n + m + (i * (n + 1) + j), by omega⟩,
            Finset.mem_union_right _ (Finset.mem_image_of_mem _ hmem3), ?_⟩
          change _ ∈ sys.sets[n + m + (i * (n + 1) + j)]'(by omega)
          rw [hget_f3 i hi j hj]
          exact List.mem_singleton_self _
    · intro idx hidx u hu
      change idx ∈ C1 ∪ C2 ∪ C3 at hidx
      rw [Finset.mem_union, Finset.mem_union] at hidx
      change u ∈ (X'.map (2 * ·)) ++ ((List.range m).flatMap fun i =>
        (List.range (n + 1)).map fun j => 2 * (i * (n + 1) + j) + 1)
      rcases hidx with (h1 | h2) | h3
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h1
        change u ∈ sys.sets[k.1]'(by omega) at hu
        rw [hget_f1 k.1 k.isLt, List.mem_singleton] at hu
        subst hu
        exact List.mem_append_left _
          (List.mem_map.mpr ⟨X'[k.1]'k.isLt, List.getElem_mem k.isLt, rfl⟩)
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h2
        change u ∈ sys.sets[n + i.1]'(by omega) at hu
        rw [hget_f2 i.1 i.isLt, List.mem_append] at hu
        rcases hu with hL | hR
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hL
          have hxX : x ∈ X' :=
            (hX'_mem x).mpr (List.mem_flatten.mpr ⟨Spos[i.1]'i.isLt, List.getElem_mem i.isLt, hx⟩)
          exact List.mem_append_left _ (List.mem_map.mpr ⟨x, hxX, rfl⟩)
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hR
          exact List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨i.1, List.mem_range.mpr i.isLt, List.mem_map.mpr ⟨j, hj, rfl⟩⟩)
      · obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp h3
        change u ∈ sys.sets[n + m + (i.1 * (n + 1) + j.1)]'(by
          have := hlt_prod i.1 j.1 i.isLt j.isLt; omega) at hu
        rw [hget_f3 i.1 i.isLt j.1 j.isLt, List.mem_singleton] at hu
        subst hu
        exact List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨i.1, List.mem_range.mpr i.isLt,
            List.mem_map.mpr ⟨j.1, List.mem_range.mpr j.isLt, rfl⟩⟩)
    · intro a ha b hb hab u hua hub
      have ha' : a ∈ C1 ∪ C2 ∪ C3 := Finset.mem_coe.mp ha
      have hb' : b ∈ C1 ∪ C2 ∪ C3 := Finset.mem_coe.mp hb
      rw [Finset.mem_union, Finset.mem_union] at ha' hb'
      rcases ha' with (ha1 | ha2) | ha3 <;> rcases hb' with (hb1 | hb2) | hb3
      · obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp ha1
        obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp hb1
        change u ∈ sys.sets[k₁.1]'(by omega) at hua
        change u ∈ sys.sets[k₂.1]'(by omega) at hub
        rw [hget_f1 k₁.1 k₁.isLt, List.mem_singleton] at hua
        rw [hget_f1 k₂.1 k₂.isLt, List.mem_singleton] at hub
        have hkEq : k₁.1 = k₂.1 := (List.Nodup.getElem_inj_iff hndX).mp (by omega)
        exact hab (Fin.ext hkEq)
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha1
        obtain ⟨i, hiP, rfl⟩ := Finset.mem_image.mp hb2
        change u ∈ sys.sets[k.1]'(by omega) at hua
        change u ∈ sys.sets[n + i.1]'(by omega) at hub
        rw [hget_f1 k.1 k.isLt, List.mem_singleton] at hua
        rw [hget_f2 i.1 i.isLt, List.mem_append] at hub
        rcases hub with hL | hR
        · obtain ⟨x, hxi, hxEq⟩ := List.mem_map.mp hL
          have : x = X'[k.1]'k.isLt := by omega
          subst this
          exact (Finset.mem_filter.mp hk).2 i hiP hxi
        · obtain ⟨j, _, hjEq⟩ := List.mem_map.mp hR; omega
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha1
        obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hb3
        change u ∈ sys.sets[k.1]'(by omega) at hua
        change u ∈ sys.sets[n + m + (i.1 * (n + 1) + j.1)]'(by
          have := hlt_prod i.1 j.1 i.isLt j.isLt; omega) at hub
        rw [hget_f1 k.1 k.isLt, List.mem_singleton] at hua
        rw [hget_f3 i.1 i.isLt j.1 j.isLt, List.mem_singleton] at hub
        omega
      · obtain ⟨i, hiP, rfl⟩ := Finset.mem_image.mp ha2
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hb1
        change u ∈ sys.sets[n + i.1]'(by omega) at hua
        change u ∈ sys.sets[k.1]'(by omega) at hub
        rw [hget_f2 i.1 i.isLt, List.mem_append] at hua
        rw [hget_f1 k.1 k.isLt, List.mem_singleton] at hub
        rcases hua with hL | hR
        · obtain ⟨x, hxi, hxEq⟩ := List.mem_map.mp hL
          have : x = X'[k.1]'k.isLt := by omega
          subst this
          exact (Finset.mem_filter.mp hk).2 i hiP hxi
        · obtain ⟨j, _, hjEq⟩ := List.mem_map.mp hR; omega
      · obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp ha2
        obtain ⟨i₂, hi₂, rfl⟩ := Finset.mem_image.mp hb2
        have hne : i₁ ≠ i₂ := fun h => hab (by subst h; rfl)
        change u ∈ sys.sets[n + i₁.1]'(by omega) at hua
        change u ∈ sys.sets[n + i₂.1]'(by omega) at hub
        rw [hget_f2 i₁.1 i₁.isLt, List.mem_append] at hua
        rw [hget_f2 i₂.1 i₂.isLt, List.mem_append] at hub
        rcases hua with hL₁ | hR₁ <;> rcases hub with hL₂ | hR₂
        · obtain ⟨x₁, hx₁, hu₁⟩ := List.mem_map.mp hL₁
          obtain ⟨x₂, hx₂, hu₂⟩ := List.mem_map.mp hL₂
          have : x₁ = x₂ := by omega
          subst this
          exact hP hi₁ hi₂ hne x₁ hx₁ hx₂
        · obtain ⟨_, _, hu₁⟩ := List.mem_map.mp hL₁
          obtain ⟨_, _, hu₂⟩ := List.mem_map.mp hR₂; omega
        · obtain ⟨_, _, hu₁⟩ := List.mem_map.mp hR₁
          obtain ⟨_, _, hu₂⟩ := List.mem_map.mp hL₂; omega
        · obtain ⟨j₁, hj₁, hu₁⟩ := List.mem_map.mp hR₁
          obtain ⟨j₂, hj₂, hu₂⟩ := List.mem_map.mp hR₂
          rw [List.mem_range] at hj₁ hj₂
          have hEq : i₁.1 * (n + 1) + j₁ = i₂.1 * (n + 1) + j₂ := by omega
          have hiEq : i₁.1 = i₂.1 := by
            rw [← div_eq_of_mul_add_lt (i := i₁.1) hj₁, ← div_eq_of_mul_add_lt (i := i₂.1) hj₂, hEq]
          exact hne (Fin.ext hiEq)
      · obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp ha2
        obtain ⟨⟨i₂, j₂⟩, hp₂, rfl⟩ := Finset.mem_image.mp hb3
        change u ∈ sys.sets[n + i₁.1]'(by omega) at hua
        change u ∈ sys.sets[n + m + (i₂.1 * (n + 1) + j₂.1)]'(by
          have := hlt_prod i₂.1 j₂.1 i₂.isLt j₂.isLt; omega) at hub
        rw [hget_f2 i₁.1 i₁.isLt, List.mem_append] at hua
        rw [hget_f3 i₂.1 i₂.isLt j₂.1 j₂.isLt, List.mem_singleton] at hub
        rcases hua with hL | hR
        · obtain ⟨_, _, hu₁⟩ := List.mem_map.mp hL; omega
        · obtain ⟨j₁, hj₁, hu₁⟩ := List.mem_map.mp hR
          rw [List.mem_range] at hj₁
          have hEq : i₁.1 * (n + 1) + j₁ = i₂.1 * (n + 1) + j₂.1 := by omega
          have hiEq : i₁ = i₂ := Fin.ext (by
            rw [← div_eq_of_mul_add_lt (i := i₁.1) hj₁,
              ← div_eq_of_mul_add_lt (i := i₂.1) j₂.isLt, hEq])
          subst hiEq
          exact (Finset.mem_sdiff.mp (Finset.mem_product.mp hp₂).1).2 hi₁
      · obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp ha3
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hb1
        change u ∈ sys.sets[n + m + (i.1 * (n + 1) + j.1)]'(by
          have := hlt_prod i.1 j.1 i.isLt j.isLt; omega) at hua
        change u ∈ sys.sets[k.1]'(by omega) at hub
        rw [hget_f3 i.1 i.isLt j.1 j.isLt, List.mem_singleton] at hua
        rw [hget_f1 k.1 k.isLt, List.mem_singleton] at hub
        omega
      · obtain ⟨⟨i₂, j₂⟩, hp₂, rfl⟩ := Finset.mem_image.mp ha3
        obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp hb2
        change u ∈ sys.sets[n + m + (i₂.1 * (n + 1) + j₂.1)]'(by
          have := hlt_prod i₂.1 j₂.1 i₂.isLt j₂.isLt; omega) at hua
        change u ∈ sys.sets[n + i₁.1]'(by omega) at hub
        rw [hget_f3 i₂.1 i₂.isLt j₂.1 j₂.isLt, List.mem_singleton] at hua
        rw [hget_f2 i₁.1 i₁.isLt, List.mem_append] at hub
        rcases hub with hL | hR
        · obtain ⟨_, _, hu₂⟩ := List.mem_map.mp hL; omega
        · obtain ⟨j₁, hj₁, hu₂⟩ := List.mem_map.mp hR
          rw [List.mem_range] at hj₁
          have hEq : i₁.1 * (n + 1) + j₁ = i₂.1 * (n + 1) + j₂.1 := by omega
          have hiEq : i₁ = i₂ := Fin.ext (by
            rw [← div_eq_of_mul_add_lt (i := i₁.1) hj₁,
              ← div_eq_of_mul_add_lt (i := i₂.1) j₂.isLt, hEq])
          subst hiEq
          exact (Finset.mem_sdiff.mp (Finset.mem_product.mp hp₂).1).2 hi₁
      · obtain ⟨⟨i₁, j₁⟩, _, rfl⟩ := Finset.mem_image.mp ha3
        obtain ⟨⟨i₂, j₂⟩, _, rfl⟩ := Finset.mem_image.mp hb3
        change u ∈ sys.sets[n + m + (i₁.1 * (n + 1) + j₁.1)]'(by
          have := hlt_prod i₁.1 j₁.1 i₁.isLt j₁.isLt; omega) at hua
        change u ∈ sys.sets[n + m + (i₂.1 * (n + 1) + j₂.1)]'(by
          have := hlt_prod i₂.1 j₂.1 i₂.isLt j₂.isLt; omega) at hub
        rw [hget_f3 i₁.1 i₁.isLt j₁.1 j₁.isLt, List.mem_singleton] at hua
        rw [hget_f3 i₂.1 i₂.isLt j₂.1 j₂.isLt, List.mem_singleton] at hub
        exact hab (Fin.ext (by dsimp only; omega))
    · have hC_le : C.card ≤ C1.card + C2.card + C3.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      have hC1_le : C1.card ≤ uncov.card := Finset.card_image_le
      have hC2_le : C2.card ≤ P.card := Finset.card_image_le
      have hC3_le : C3.card ≤ (m - P.card) * (n + 1) := by
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_product, Finset.card_sdiff_of_subset (Finset.subset_univ P),
          Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
      have huncov_lt : uncov.card < n := by
        obtain ⟨i, hiP⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
        obtain ⟨x, hxi⟩ := List.exists_mem_of_ne_nil _ (hnonempty _ (List.getElem_mem i.isLt))
        have hxX : x ∈ X' := (hX'_mem x).mpr (List.mem_flatten.mpr
          ⟨Spos[i.1]'i.isLt, List.getElem_mem i.isLt, hxi⟩)
        obtain ⟨idx, hidx, hgetx⟩ := List.mem_iff_getElem.mp hxX
        have hnot : (⟨idx, hidx⟩ : Fin n) ∉ uncov := fun h =>
          (Finset.mem_filter.mp h).2 i hiP (hgetx.symm ▸ hxi)
        have hsub : uncov ⊂ Finset.univ :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq =>
            hnot (heq.symm ▸ Finset.mem_univ _)⟩
        simpa [Fintype.card_fin] using Finset.card_lt_card hsub
      have hPm : P.card ≤ m := by
        simpa [Fintype.card_fin] using Finset.card_le_univ P
      have hmul : (m - P.card) * (n + 1) = (m - P.card) * n + (m - P.card) := by ring
      have hcmp : (m - P.card) * n ≤ (m - kpos) * n := Nat.mul_le_mul_right n (by omega)
      omega
  · rintro ⟨C, ⟨hcov, -, hpd⟩, hCcard⟩
    let P : Finset (Fin m) :=
      Finset.univ.filter fun i => (⟨n + i.1, by omega⟩ : Fin sys.sets.length) ∈ C
    refine ⟨P, ?_, ?_⟩
    · intro i hi j hj hij x hxi hxj
      have hiC : (⟨n + i.1, by omega⟩ : Fin sys.sets.length) ∈ C :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
      have hjC : (⟨n + j.1, by omega⟩ : Fin sys.sets.length) ∈ C :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
      have hne : (⟨n + i.1, by omega⟩ : Fin sys.sets.length) ≠ ⟨n + j.1, by omega⟩ := fun h =>
        hij (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
      have h1 : 2 * x ∈ sys.sets[(⟨n + i.1, by omega⟩ : Fin sys.sets.length)] := by
        change 2 * x ∈ sys.sets[n + i.1]'(by omega)
        rw [hget_f2 i.1 i.isLt]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨x, hxi, rfl⟩)
      have h2 : 2 * x ∈ sys.sets[(⟨n + j.1, by omega⟩ : Fin sys.sets.length)] := by
        change 2 * x ∈ sys.sets[n + j.1]'(by omega)
        rw [hget_f2 j.1 j.isLt]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨x, hxj, rfl⟩)
      exact hpd hiC hjC hne (2 * x) h1 h2
    · let C2 : Finset (Fin sys.sets.length) := P.image fun i => ⟨n + i.1, by omega⟩
      let C3 : Finset (Fin sys.sets.length) :=
        ((Finset.univ \ P) ×ˢ (Finset.univ : Finset (Fin (n + 1)))).image fun p =>
          ⟨n + m + (p.1.1 * (n + 1) + p.2.1), by
            have := hlt_prod p.1.1 p.2.1 p.1.isLt p.2.isLt; omega⟩
      have hC2_sub : C2 ⊆ C := by
        intro idx hidx
        obtain ⟨i, hiP, rfl⟩ := Finset.mem_image.mp hidx
        exact (Finset.mem_filter.mp hiP).2
      have hC3_sub : C3 ⊆ C := by
        intro idx hidx
        obtain ⟨⟨i, j⟩, hp, rfl⟩ := Finset.mem_image.mp hidx
        have hiNotP : i ∉ P := (Finset.mem_sdiff.mp (Finset.mem_product.mp hp).1).2
        have hground : 2 * (i.1 * (n + 1) + j.1) + 1 ∈ sys.ground :=
          List.mem_append_right _ (List.mem_flatMap.mpr
            ⟨i.1, List.mem_range.mpr i.isLt,
              List.mem_map.mpr ⟨j.1, List.mem_range.mpr j.isLt, rfl⟩⟩)
        obtain ⟨q, hqC, hmemq⟩ := hcov _ hground
        by_cases hq1 : q.1 < n
        · have hmemq' : 2 * (i.1 * (n + 1) + j.1) + 1 ∈ sys.sets[q.1]'(by omega) := hmemq
          rw [hget_f1 q.1 hq1, List.mem_singleton] at hmemq'
          omega
        · by_cases hq2 : q.1 < n + m
          · let i' := q.1 - n
            have hi' : i' < m := by omega
            have hqEq : q = ⟨n + i', by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hqEq] at hqC hmemq
            have hmemq' : 2 * (i.1 * (n + 1) + j.1) + 1 ∈ sys.sets[n + i']'(by omega) := hmemq
            rw [hget_f2 i' hi', List.mem_append] at hmemq'
            rcases hmemq' with hL | hR
            · obtain ⟨_, _, hEq⟩ := List.mem_map.mp hL; omega
            · obtain ⟨j', hj', hEq⟩ := List.mem_map.mp hR
              rw [List.mem_range] at hj'
              have hEq' : i' * (n + 1) + j' = i.1 * (n + 1) + j.1 := by omega
              have hiEq : i' = i.1 := by
                rw [← div_eq_of_mul_add_lt (i := i') hj',
                  ← div_eq_of_mul_add_lt (i := i.1) j.isLt, hEq']
              have : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have hfin : (⟨n + i.1, by omega⟩ : Fin sys.sets.length) = ⟨n + i', by omega⟩ :=
                  Fin.ext (by dsimp only; omega)
                rw [hfin]; exact hqC⟩
              exact absurd this hiNotP
          · let t := q.1 - (n + m)
            have ht : t < m * (n + 1) := by have := q.isLt; omega
            let i' := t / (n + 1)
            let j' := t % (n + 1)
            have hi' : i' < m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at ht)
            have hj' : j' < n + 1 := Nat.mod_lt t (by omega)
            have ht_eq : i' * (n + 1) + j' = t := by
              rw [Nat.mul_comm]; exact Nat.div_add_mod t (n + 1)
            have hqEq : q = ⟨n + m + (i' * (n + 1) + j'), by
                have := hlt_prod i' j' hi' hj'; omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hqEq] at hqC hmemq
            have hmemq' : 2 * (i.1 * (n + 1) + j.1) + 1 ∈
                sys.sets[n + m + (i' * (n + 1) + j')]'(by
                  have := hlt_prod i' j' hi' hj'; omega) := hmemq
            rw [hget_f3 i' hi' j' hj', List.mem_singleton] at hmemq'
            have hfinEq : (⟨n + m + (i.1 * (n + 1) + j.1), by
                have := hlt_prod i.1 j.1 i.isLt j.isLt; omega⟩ : Fin sys.sets.length) =
                ⟨n + m + (i' * (n + 1) + j'), by have := hlt_prod i' j' hi' hj'; omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hfinEq]; exact hqC
      have hdisj23 : Disjoint C2 C3 := by
        rw [Finset.disjoint_left]
        intro idx h2 h3
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h2
        obtain ⟨⟨i', j'⟩, _, hEq⟩ := Finset.mem_image.mp h3
        have := congrArg Fin.val hEq; dsimp only at this; have := i.isLt; omega
      have hC2_card : C2.card = P.card := by
        rw [Finset.card_image_of_injective]
        intro a b h; exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
      have hC3_card : C3.card = (m - P.card) * (n + 1) := by
        rw [Finset.card_image_of_injective, Finset.card_product,
          Finset.card_sdiff_of_subset (Finset.subset_univ P), Finset.card_univ, Finset.card_univ,
          Fintype.card_fin, Fintype.card_fin]
        rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
        have hEq : i₁.1 * (n + 1) + j₁.1 = i₂.1 * (n + 1) + j₂.1 := by
          have := congrArg Fin.val h; dsimp only at this; omega
        have hiEq : i₁.1 = i₂.1 := by
          rw [← div_eq_of_mul_add_lt (i := i₁.1) j₁.isLt,
            ← div_eq_of_mul_add_lt (i := i₂.1) j₂.isLt, hEq]
        exact Prod.ext (Fin.ext hiEq) (Fin.ext (by nlinarith))
      have hlow : P.card + (m - P.card) * (n + 1) ≤ C.card := by
        have hu := Finset.card_le_card (Finset.union_subset hC2_sub hC3_sub)
        rw [Finset.card_union_of_disjoint hdisj23, hC2_card, hC3_card] at hu
        exact hu
      have hPm : P.card ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ P
      by_contra hlt
      push Not at hlt
      have hmul1 : (m - P.card) * (n + 1) = (m - P.card) * n + (m - P.card) := by ring
      have hmul2 : (m - kpos + 1) * n ≤ (m - P.card) * n := Nat.mul_le_mul_right n (by omega)
      have hmul3 : (m - kpos + 1) * n = (m - kpos) * n + n := by ring
      omega

private theorem card_filter_isEmpty (S : List (List ℕ)) :
    (Finset.univ.filter fun i : Fin S.length => (S[i.1]'i.isLt).isEmpty).card =
      S.countP List.isEmpty := by
  induction S with
  | nil => simp
  | cons a l ih =>
    rw [Finset.card_filter]
    have hsum : (∑ i : Fin (a :: l).length, if ((a :: l)[i.1]'i.isLt).isEmpty then 1 else 0) =
        (if a.isEmpty then 1 else 0) +
          ∑ i : Fin l.length, if (l[i.1]'i.isLt).isEmpty then 1 else 0 :=
      Fin.sum_univ_succ fun i : Fin (l.length + 1) =>
        if ((a :: l)[i.1]'i.isLt).isEmpty then 1 else 0
    rw [hsum, ← Finset.card_filter, ih, List.countP_cons]
    cases a.isEmpty <;> simp [Nat.add_comm]

private theorem exists_filter_emb (S : List (List ℕ)) :
    ∃ f : Fin (S.filter fun A => !A.isEmpty).length → Fin S.length,
      Function.Injective f ∧ ∀ j, S[f j] = (S.filter fun A => !A.isEmpty)[j] := by
  induction S with
  | nil => exact ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  | cons a t ih =>
    obtain ⟨f, hfinj, hfeq⟩ := ih
    cases ha : !a.isEmpty
    · refine ⟨fun j => (f ⟨j.1, by simpa [List.filter_cons, ha] using j.isLt⟩).succ, ?_, ?_⟩
      · intro j₁ j₂ h
        exact Fin.ext (by simpa using congrArg Fin.val (hfinj (Fin.succ_inj.mp h)))
      · intro j
        simpa [List.filter_cons, ha] using hfeq ⟨j.1, by simpa [List.filter_cons, ha] using j.isLt⟩
    · have hlen : ((a :: t).filter fun A => !A.isEmpty).length =
          (t.filter fun A => !A.isEmpty).length + 1 := by simp [ha]
      refine ⟨fun j =>
        if hj : j.1 = 0 then ⟨0, Nat.zero_lt_succ _⟩
        else (f ⟨j.1 - 1, by omega⟩).succ, ?_, ?_⟩
      · intro j₁ j₂ h
        by_cases h1 : j₁.1 = 0 <;> by_cases h2 : j₂.1 = 0
        · exact Fin.ext (by omega)
        · simp only [h1, h2, ↓reduceDIte] at h; exact absurd h.symm (Fin.succ_ne_zero _)
        · simp only [h1, h2, ↓reduceDIte] at h; exact absurd h (Fin.succ_ne_zero _)
        · simp only [h1, h2, ↓reduceDIte] at h
          have hv := congrArg Fin.val (hfinj (Fin.succ_inj.mp h))
          dsimp only at hv; exact Fin.ext (by omega)
      · intro j
        by_cases h1 : j.1 = 0
        · simp only [h1, ↓reduceDIte]
          have hget : ((a :: t).filter fun A => !A.isEmpty)[j.1]'j.isLt = a := by simp [ha, h1]
          simpa using hget.symm
        · simp only [h1, ↓reduceDIte]
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h1
          have hget := hfeq ⟨j.1 - 1, by omega⟩
          have hget2 : ((a :: t).filter fun A => !A.isEmpty)[j.1]'j.isLt =
              (t.filter fun A => !A.isEmpty)[j.1 - 1]'(by omega) := by
            simp [ha, hm]
          change t[(f ⟨j.1 - 1, by omega⟩).1]'_ = ((a :: t).filter fun A => !A.isEmpty)[j.1]'j.isLt
          rw [hget2]; exact hget

private theorem packing_split_empty (S : List (List ℕ)) (k : ℕ) :
    (S, k) ∈ MaximumSetPacking ↔
      (S.filter fun A => !A.isEmpty, k - S.countP List.isEmpty) ∈ MaximumSetPacking := by
  let e := S.countP List.isEmpty
  let Spos := S.filter fun A => !A.isEmpty
  rw [mem_MaximumSetPacking_iff, mem_MaximumSetPacking_iff]
  change (∃ P : Finset (Fin S.length), IsSetPackingIdx S P ∧ k ≤ P.card) ↔
    ∃ Q : Finset (Fin Spos.length), IsSetPackingIdx Spos Q ∧ k - e ≤ Q.card
  constructor
  · rintro ⟨P, hP, hPcard⟩
    let Pemp := P.filter fun i => (S[i.1]'i.isLt).isEmpty = true
    let Pne := P.filter fun i => (!(S[i.1]'i.isLt).isEmpty) = true
    have hPemp_le : Pemp.card ≤ e := by
      calc Pemp.card
          ≤ (Finset.univ.filter fun i : Fin S.length => (S[i.1]'i.isLt).isEmpty).card :=
            Finset.card_le_card fun i hi =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
        _ = e := card_filter_isEmpty S
    have hP_sum : P.card = Pemp.card + Pne.card := by
      have h1 : Pemp ∪ Pne = P := by
        ext i; simp only [Pemp, Pne, Finset.mem_union, Finset.mem_filter]
        cases (S[i.1]'i.isLt).isEmpty <;> simp
      have h2 : Disjoint Pemp Pne := by
        rw [Finset.disjoint_left]; intro i h1 h2
        rw [Finset.mem_filter] at h1 h2; simp [h1.2] at h2
      rw [← h1, Finset.card_union_of_disjoint h2]
    let posOf : Fin S.length → ℕ := fun i => (S.take i.1).countP fun A => !A.isEmpty
    have hpos_spec : ∀ i : Fin S.length, (!(S[i.1]'i.isLt).isEmpty) = true →
        ∃ h : posOf i < Spos.length, Spos[posOf i]'h = S[i.1]'i.isLt := by
      intro i hi
      have hgen : ∀ (l : List (List ℕ)) (idx : ℕ) (hidx : idx < l.length),
          (!(l[idx]'hidx).isEmpty) = true →
          ∃ h : (l.take idx).countP (fun A => !A.isEmpty) < (l.filter fun A => !A.isEmpty).length,
            (l.filter fun A => !A.isEmpty)[(l.take idx).countP fun A => !A.isEmpty]'h =
              l[idx]'hidx := by
        intro l
        induction l with
        | nil => intro _ h; exact absurd h (Nat.not_lt_zero _)
        | cons a t ih =>
          intro idx hidx hne
          cases idx with
          | zero =>
            simp only [List.getElem_cons_zero] at hne ⊢
            rw [List.filter_cons, hne]
            exact ⟨by simp, by simp⟩
          | succ m =>
            simp only [List.getElem_cons_succ] at hne ⊢
            obtain ⟨h1, h2⟩ := ih m (Nat.lt_of_succ_lt_succ hidx) hne
            cases ha : !a.isEmpty
            · refine ⟨by simpa [List.filter_cons, ha] using h1, ?_⟩
              simpa [List.filter_cons, ha] using h2
            · refine ⟨by simpa [List.filter_cons, ha] using Nat.succ_lt_succ h1, ?_⟩
              simpa [List.filter_cons, ha, List.countP_cons] using h2
      exact hgen S i.1 i.isLt hi
    have hpos_inj : ∀ i j : Fin S.length, (!(S[i.1]'i.isLt).isEmpty) = true →
        (!(S[j.1]'j.isLt).isEmpty) = true → posOf i = posOf j → i = j := by
      have hmono : ∀ (l : List (List ℕ)) (a b : ℕ) (ha : a < b) (hb : b < l.length),
          (!(l[a]'(Nat.lt_trans ha hb)).isEmpty) = true →
          (l.take a).countP (fun A => !A.isEmpty) < (l.take b).countP (fun A => !A.isEmpty) := by
        intro l
        induction l with
        | nil => intro _ _ _ hb; exact absurd hb (Nat.not_lt_zero _)
        | cons x t ih =>
          intro a b hab hb ha
          cases b with
          | zero => omega
          | succ b' =>
            cases a with
            | zero =>
              simp only [List.getElem_cons_zero] at ha
              rw [List.take_zero, List.countP_nil, List.take_succ_cons, List.countP_cons, ha]
              simp
            | succ a' =>
              simp only [List.getElem_cons_succ] at ha
              have hrec := ih a' b' (Nat.lt_of_succ_lt_succ hab) (Nat.lt_of_succ_lt_succ hb) ha
              simp only [List.take_succ_cons, List.countP_cons]
              cases !x.isEmpty <;> omega
      intro i j hi hj hEq
      rcases Nat.lt_trichotomy i.1 j.1 with hlt | heq | hgt
      · exact absurd hEq (Nat.ne_of_lt (hmono S i.1 j.1 hlt j.isLt hi))
      · exact Fin.ext heq
      · exact absurd hEq.symm (Nat.ne_of_lt (hmono S j.1 i.1 hgt i.isLt hj))
    have hPne_mem : ∀ i ∈ Pne, i ∈ P ∧ (!(S[i.1]'i.isLt).isEmpty) = true := fun i hi =>
      Finset.mem_filter.mp hi
    let Q : Finset (Fin Spos.length) :=
      Pne.attach.image fun p => ⟨posOf p.1, (hpos_spec p.1 (hPne_mem p.1 p.2).2).1⟩
    refine ⟨Q, ?_, ?_⟩
    · intro a ha b hb hab u hua hub
      obtain ⟨p₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
      obtain ⟨p₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
      have hij : p₁.1 ≠ p₂.1 := fun h => hab (by have hp : p₁ = p₂ := Subtype.ext h; subst hp; rfl)
      have h1 := (hpos_spec p₁.1 (hPne_mem p₁.1 p₁.2).2).2
      have h2 := (hpos_spec p₂.1 (hPne_mem p₂.1 p₂.2).2).2
      change u ∈ Spos[posOf p₁.1]'(hpos_spec p₁.1 (hPne_mem p₁.1 p₁.2).2).1 at hua
      change u ∈ Spos[posOf p₂.1]'(hpos_spec p₂.1 (hPne_mem p₂.1 p₂.2).2).1 at hub
      rw [h1] at hua; rw [h2] at hub
      exact hP (hPne_mem p₁.1 p₁.2).1 (hPne_mem p₂.1 p₂.2).1 hij u hua hub
    · have hQcard : Q.card = Pne.card := by
        rw [Finset.card_image_of_injective, Finset.card_attach]
        intro p₁ p₂ hEq
        exact Subtype.ext (hpos_inj p₁.1 p₂.1 (hPne_mem p₁.1 p₁.2).2
          (hPne_mem p₂.1 p₂.2).2 (congrArg Fin.val hEq))
      omega
  · rintro ⟨Q, hQ, hQcard⟩
    obtain ⟨f, hfinj, hfeq⟩ := exists_filter_emb S
    let Pne : Finset (Fin S.length) := Q.image f
    let Pemp : Finset (Fin S.length) := Finset.univ.filter fun i => (S[i.1]'i.isLt).isEmpty
    have hdisj : Disjoint Pne Pemp := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h1
      have hemp : (S[f j]).isEmpty = true := (Finset.mem_filter.mp h2).2
      rw [hfeq j, List.isEmpty_iff] at hemp
      have hne := (List.mem_filter.mp (List.getElem_mem j.isLt)).2
      change (Spos[j.1]'j.isLt) = [] at hemp
      rw [hemp] at hne; simp at hne
    refine ⟨Pne ∪ Pemp, ?_, ?_⟩
    · intro a ha b hb hab u hua hub
      have ha' : a ∈ Pne ∪ Pemp := Finset.mem_coe.mp ha
      have hb' : b ∈ Pne ∪ Pemp := Finset.mem_coe.mp hb
      rw [Finset.mem_union] at ha' hb'
      rcases ha' with ha | ha
      · rcases hb' with hb | hb
        · obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_image.mp hb
          rw [hfeq j₁] at hua; rw [hfeq j₂] at hub
          exact hQ hj₁ hj₂ (fun h => hab (congrArg f h)) u hua hub
        · have hemp : S[b.1]'b.isLt = [] := List.isEmpty_iff.mp (Finset.mem_filter.mp hb).2
          change u ∈ S[b.1]'b.isLt at hub
          rw [hemp] at hub; simp at hub
      · have hemp : S[a.1]'a.isLt = [] := List.isEmpty_iff.mp (Finset.mem_filter.mp ha).2
        change u ∈ S[a.1]'a.isLt at hua
        rw [hemp] at hua; simp at hua
    · rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hfinj,
        card_filter_isEmpty S]
      omega

private theorem maxSetPackingToMESC_mem_iff (p : List (List ℕ) × ℕ) :
    p ∈ MaximumSetPacking ↔ maxSetPackingToMESC p ∈ MutuallyExclusiveSetCover := by
  rcases p with ⟨S, k⟩
  rw [packing_split_empty S k]
  let e := S.countP List.isEmpty
  let Spos := S.filter fun A => !A.isEmpty
  simp only [maxSetPackingToMESC]
  split_ifs with h1 h2
  · have hke : k - e = 0 := by omega
    rw [mem_MaximumSetPacking_iff, mem_MutuallyExclusiveSetCover_iff]
    constructor
    · intro _
      refine ⟨∅, ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h (Finset.notMem_empty _),
        by simp⟩, by simp⟩
    · intro _; exact ⟨∅, isSetPackingIdx_empty Spos, by omega⟩
  · rw [mem_MaximumSetPacking_iff, mem_MutuallyExclusiveSetCover_iff]
    constructor
    · rintro ⟨P, -, hPcard⟩
      have hle : P.card ≤ Spos.length := by simpa [Fintype.card_fin] using Finset.card_le_univ P
      change Spos.length < k - e at h2
      omega
    · rintro ⟨C, ⟨hcov, -, -⟩, -⟩
      obtain ⟨i, -, -⟩ := hcov 0 (List.mem_singleton_self 0)
      exact Fin.elim0 i
  · have hnonempty : ∀ A ∈ Spos, A ≠ [] := fun A hA => by
      have := (List.mem_filter.mp hA).2
      simpa using this
    let X' := Spos.flatten.eraseDupsBy fun a b => decide (a = b)
    have hndX : X'.Nodup := List.nodup_eraseDupsBy_eq _
    have hX'_mem : ∀ x, x ∈ X' ↔ x ∈ Spos.flatten := fun x => List.mem_eraseDupsBy_eq
    exact luBuildSystem_correct hnonempty hndX hX'_mem (by omega) (by omega)

/-- **Lu and Lu's polynomial-time reduction (`main.tex:191-240`)**: `MaximumSetPacking` reduces
in polynomial time to `MutuallyExclusiveSetCover`. -/
theorem polyTimeReducible_maxSetPacking_mesc :
    PolyTimeReducible encMaxSetPacking encSetCover MaximumSetPacking MutuallyExclusiveSetCover :=
  ⟨maxSetPackingToMESC, computableInPolyTime_maxSetPackingToMESC, maxSetPackingToMESC_mem_iff⟩

/-- **Theorem 2.1 (`arXiv:1302.5820`, `main.tex:188-241`)**:
The *mutually exclusive set cover* problem is NP-hard. -/
theorem mutuallyExclusiveSetCover_npHard :
    NPHard encSetCover MutuallyExclusiveSetCover :=
  maximumSetPacking_npHard.trans polyTimeReducible_maxSetPacking_mesc

/-! ### Reduction 3: `MutuallyExclusiveSetCover` $\le_P$ `WeightedMutuallyExclusiveSetCover` -/

/-- Unit-weight embedding of an unweighted `SetSystem` into `WeightedSetSystem`. -/
@[expose] def unitWeightMESC (p : SetSystem × ℕ) : WeightedSetSystem × ℕ :=
  (⟨p.1.ground, p.1.sets.map fun A => ⟨A, 1⟩⟩, p.2)

private theorem computableInPolyTime_unitWeightMESC :
    ComputableInPolyTime unitWeightMESC encSetCover encWeightedSetCover := by
  have hground : ComputableInPolyTime (fun p : SetSystem × ℕ => p.1.ground)
      encSetCover (encList encNat) :=
    computableInPolyTime_setSystemGround.comp (fst encSetSystem encNat)
  have hsets : ComputableInPolyTime
      (fun p : SetSystem × ℕ => p.1.sets.map fun A => WeightedSet.mk A 1)
      encSetCover (encList encWeightedSet) :=
    (ComputableInPolyTime.map (computableInPolyTime_weightedSetMk id' (const 1))).comp
      (computableInPolyTime_setSystemSets.comp (fst encSetSystem encNat))
  exact (computableInPolyTime_weightedSetSystemMk hground hsets).prod (snd encSetSystem encNat)

private theorem unitWeightMESC_mem_iff (p : SetSystem × ℕ) :
    p ∈ MutuallyExclusiveSetCover ↔ unitWeightMESC p ∈ WeightedMutuallyExclusiveSetCover := by
  rcases p with ⟨S, k⟩
  rw [mem_MutuallyExclusiveSetCover_iff, unitWeightMESC, mem_WeightedMutuallyExclusiveSetCover_iff]
  let W : WeightedSetSystem := ⟨S.ground, S.sets.map fun A => ⟨A, 1⟩⟩
  let e : Fin S.sets.length ≃ Fin W.sets.length :=
    { toFun := fun i => ⟨i.1, by simp [W]⟩
      invFun := fun i => ⟨i.1, by simpa [W] using i.isLt⟩
      left_inv := fun i => Fin.ext rfl
      right_inv := fun i => Fin.ext rfl }
  have helem : ∀ i : Fin S.sets.length, W.sets[e i].elements = S.sets[i] := fun i => by
    simp [W, e]
  have helem' : ∀ j : Fin W.sets.length, W.sets[j].elements = S.sets[e.symm j] := fun j => by
    simpa using helem (e.symm j)
  have hwt : ∀ j : Fin W.sets.length, W.sets[j].weight = 1 := fun j => by
    change ((S.sets.map fun A => WeightedSet.mk A 1)[j.1]'j.isLt).weight = 1
    rw [List.getElem_map]
  constructor
  · rintro ⟨C, ⟨hcov, hsub, hpd⟩, hcard⟩
    refine ⟨C.map e.toEmbedding, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro u hu
      obtain ⟨i, hiC, hui⟩ := hcov u hu
      exact ⟨e i, Finset.mem_map_of_mem _ hiC, by rwa [helem i]⟩
    · intro j hj u hu
      obtain ⟨i, hiC, rfl⟩ := Finset.mem_map.mp hj
      change u ∈ W.sets[e i].elements at hu
      rw [helem i] at hu
      exact hsub i hiC u hu
    · intro j₁ hj₁ j₂ hj₂ hne u hu₁ hu₂
      obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hj₁)
      obtain ⟨i₂, hi₂, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hj₂)
      change u ∈ W.sets[e i₁].elements at hu₁
      change u ∈ W.sets[e i₂].elements at hu₂
      rw [helem i₁] at hu₁; rw [helem i₂] at hu₂
      exact hpd hi₁ hi₂ (fun h => hne (congrArg e h)) u hu₁ hu₂
    · rw [WeightedSetSystem.coverWeight]
      have : ∑ j ∈ C.map e.toEmbedding, W.sets[j].weight = C.card := by
        rw [Finset.sum_congr rfl (fun j _ => hwt j), Finset.sum_const, Finset.card_map,
          smul_eq_mul, mul_one]
      exact this.le.trans hcard
  · rintro ⟨C, ⟨hcov, hsub, hpd⟩, hcard⟩
    refine ⟨C.map e.symm.toEmbedding, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro u hu
      obtain ⟨j, hjC, huj⟩ := hcov u hu
      exact ⟨e.symm j, Finset.mem_map_of_mem _ hjC, by rwa [← helem' j]⟩
    · intro i hi u hu
      obtain ⟨j, hjC, rfl⟩ := Finset.mem_map.mp hi
      exact hsub j hjC u (by rwa [helem' j])
    · intro i₁ hi₁ i₂ hi₂ hne u hu₁ hu₂
      obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hi₁)
      obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hi₂)
      exact hpd hj₁ hj₂ (fun h => hne (congrArg e.symm h)) u
        (by rwa [helem' j₁]) (by rwa [helem' j₂])
    · rw [Finset.card_map]
      have hcard' : W.coverWeight C ≤ k := hcard
      have : W.coverWeight C = C.card := by
        rw [WeightedSetSystem.coverWeight, Finset.sum_congr rfl (fun j _ => hwt j),
          Finset.sum_const, smul_eq_mul, mul_one]
      omega

/-- `MutuallyExclusiveSetCover` reduces in polynomial time to
`WeightedMutuallyExclusiveSetCover`. -/
theorem polyTimeReducible_mesc_wmesc :
    PolyTimeReducible encSetCover encWeightedSetCover
      MutuallyExclusiveSetCover WeightedMutuallyExclusiveSetCover :=
  ⟨unitWeightMESC, computableInPolyTime_unitWeightMESC, unitWeightMESC_mem_iff⟩

/-- **Section 2 Corollary (`arXiv:1302.5820`, `main.tex:174-178`)**:
The *weighted mutually exclusive set cover* problem is NP-hard. -/
theorem weightedMutuallyExclusiveSetCover_npHard :
    NPHard encWeightedSetCover WeightedMutuallyExclusiveSetCover :=
  mutuallyExclusiveSetCover_npHard.trans polyTimeReducible_mesc_wmesc

/-! ### Membership in NP and NP-Completeness -/

/-- Boolean verifier checking that a list `I` of indices forms a mutually exclusive set cover of
`S`. -/
@[expose] def isSetSystemMESCList (S : SetSystem) (I : List ℕ) : Bool :=
  S.isCoverList I &&
    I.all (fun i => (S.sets.getD i []).all fun u => decide (u ∈ S.ground)) &&
    I.all fun i => I.all fun j =>
      decide (i = j) || (S.sets.getD i []).all fun u => decide (u ∉ S.sets.getD j [])

private theorem computableInPolyTime_isSetSystemMESCList :
    ComputableInPolyTime (fun p : SetSystem × List ℕ => isSetSystemMESCList p.1 p.2)
      (encPair encSetSystem (encList encUnary)) encBool := by
  fun_prop [isSetSystemMESCList]

private theorem isSetSystemMESCList_toFinset_iff (S : SetSystem) {I : List ℕ}
    (hlt : ∀ i ∈ I, i < S.sets.length) :
    isSetSystemMESCList S I = true ↔
      IsSetSystemMESC S (Finset.univ.filter fun i : Fin S.sets.length => (i : ℕ) ∈ I.toFinset) := by
  simp only [isSetSystemMESCList, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    decide_eq_true_eq, SetSystem.isCoverList_eq_true_iff]
  constructor
  · rintro ⟨⟨⟨_, hcov⟩, hsub⟩, hdisj⟩
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      obtain ⟨i, hiI, hi, hui⟩ := hcov u hu
      exact ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_toFinset.mpr hiI⟩, hui⟩
    · intro i hi u hu
      have hiI : (i : ℕ) ∈ I := List.mem_toFinset.mp (Finset.mem_filter.mp hi).2
      have h := hsub i hiI u
      rw [List.getD_eq_getElem _ _ i.isLt] at h
      exact h hu
    · intro i hi j hj hij u hui huj
      have hiI : (i : ℕ) ∈ I := List.mem_toFinset.mp (Finset.mem_filter.mp hi).2
      have hjI : (j : ℕ) ∈ I := List.mem_toFinset.mp (Finset.mem_filter.mp hj).2
      rcases hdisj i hiI j hjI with hEq | hall
      · exact hij (Fin.ext hEq)
      · have h := hall u
        rw [List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ j.isLt] at h
        exact h hui huj
  · rintro ⟨hcov, hsub, hpd⟩
    refine ⟨⟨⟨hlt, fun u hu => ?_⟩, fun i hiI u hu => ?_⟩, fun i hiI j hjI => ?_⟩
    · obtain ⟨i, hiC, hui⟩ := hcov u hu
      exact ⟨i.1, List.mem_toFinset.mp (Finset.mem_filter.mp hiC).2, i.isLt, hui⟩
    · have hi := hlt i hiI
      rw [List.getD_eq_getElem _ _ hi] at hu
      exact hsub ⟨i, hi⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_toFinset.mpr hiI⟩) u hu
    · by_cases hij : i = j
      · exact Or.inl hij
      · right
        intro u hu
        have hi := hlt i hiI
        have hj := hlt j hjI
        rw [List.getD_eq_getElem _ _ hi] at hu
        rw [List.getD_eq_getElem _ _ hj]
        have hiC : (⟨i, hi⟩ : Fin S.sets.length) ∈
            Finset.univ.filter fun k : Fin S.sets.length => (k : ℕ) ∈ I.toFinset :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_toFinset.mpr hiI⟩
        have hjC : (⟨j, hj⟩ : Fin S.sets.length) ∈
            Finset.univ.filter fun k : Fin S.sets.length => (k : ℕ) ∈ I.toFinset :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_toFinset.mpr hjI⟩
        exact hpd hiC hjC (fun h => hij (congrArg Fin.val h)) u hu

private theorem filter_image_val_eq_self {n : ℕ} (C : Finset (Fin n)) :
    Finset.univ.filter (fun i : Fin n => (i : ℕ) ∈ C.image Fin.val) = C := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_image, true_and]
  exact ⟨fun ⟨j, hj, hij⟩ => Fin.ext hij ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩

/-- `MutuallyExclusiveSetCover` belongs to `NP`. -/
theorem mutuallyExclusiveSetCover_mem_NP :
    MutuallyExclusiveSetCover ∈ NP encSetCover := by
  let vs : SetSystem × ℕ → List ℕ := fun p => List.range p.1.sets.length
  let check : (SetSystem × ℕ) × List ℕ → Bool := fun q =>
    decide (q.2.length ≤ q.1.2) && isSetSystemMESCList q.1.1 q.2
  have hvs : ComputableInPolyTime vs encSetCover (encList encUnary) := by fun_prop
  have hcheck : ComputableInPolyTime check (encPair encSetCover (encList encUnary)) encBool := by
    have hlen : ComputableInPolyTime (fun q : (SetSystem × ℕ) × List ℕ => q.2.length)
        (encPair encSetCover (encList encUnary)) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list encUnary).comp (snd encSetCover (encList encUnary)))
    have hmesc : ComputableInPolyTime
        (fun q : (SetSystem × ℕ) × List ℕ => isSetSystemMESCList q.1.1 q.2)
        (encPair encSetCover (encList encUnary)) encBool :=
      computableInPolyTime_isSetSystemMESCList.comp
        (((fst encSetSystem encNat).comp (fst _ _)).prod (snd _ _))
    exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.binary_le' hlen (by fun_prop)) hmesc
  let P : (SetSystem × ℕ) → Finset ℕ → Prop := fun p I =>
    IsSetSystemMESC p.1 (Finset.univ.filter fun i : Fin p.1.sets.length => (i : ℕ) ∈ I) ∧
      I.card ≤ p.2
  have hP : ∀ (p : SetSystem × ℕ) (l : List ℕ), l.Nodup → (∀ i ∈ l, i ∈ vs p) →
      (check (p, l) = true ↔ P p l.toFinset) := by
    intro p l hnd hmem
    have hlt : ∀ i ∈ l, i < p.1.sets.length := fun i hi => List.mem_range.mp (hmem i hi)
    simp only [check, P, Bool.and_eq_true, decide_eq_true_eq,
      isSetSystemMESCList_toFinset_iff p.1 hlt, List.toFinset_card_of_nodup hnd, and_comm]
  have hmem := mem_NP_of_subsetWitness (encγ := encUnary) (P := P) hvs hcheck hP
  have hEq : MutuallyExclusiveSetCover =
      {p | ∃ I : Finset ℕ, (∀ v ∈ I, v ∈ vs p) ∧ P p I} := by
    ext ⟨S, k⟩
    rw [mem_MutuallyExclusiveSetCover_iff]
    constructor
    · rintro ⟨C, hC, hcard⟩
      refine ⟨C.image Fin.val, fun x hx => ?_, ?_, Finset.card_image_le.trans hcard⟩
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
        exact List.mem_range.mpr i.isLt
      · rwa [filter_image_val_eq_self]
    · rintro ⟨I, -, hC, hcard⟩
      exact ⟨_, hC, (card_filter_mem_le_card I).trans hcard⟩
  rwa [hEq]

/-- **NP-completeness of Mutually Exclusive Set Cover** (`arXiv:1302.5820`, Section 2). -/
theorem mutuallyExclusiveSetCover_npComplete :
    NPComplete encSetCover MutuallyExclusiveSetCover :=
  ⟨mutuallyExclusiveSetCover_mem_NP, mutuallyExclusiveSetCover_npHard⟩

private theorem isWeightedSetSystemMESC_iff_toSetSystem (W : WeightedSetSystem) (I : Finset ℕ) :
    IsSetSystemMESC W.toSetSystem
        (Finset.univ.filter fun i : Fin W.toSetSystem.sets.length => (i : ℕ) ∈ I) ↔
      IsWeightedSetSystemMESC W
        (Finset.univ.filter fun i : Fin W.sets.length => (i : ℕ) ∈ I) := by
  have hlen : W.toSetSystem.sets.length = W.sets.length := by simp [WeightedSetSystem.toSetSystem]
  let e : Fin W.sets.length ≃ Fin W.toSetSystem.sets.length :=
    ⟨fun i => ⟨i.1, hlen.symm ▸ i.isLt⟩, fun j => ⟨j.1, hlen ▸ j.isLt⟩,
      fun _ => Fin.ext rfl, fun _ => Fin.ext rfl⟩
  have helem : ∀ i : Fin W.sets.length, W.toSetSystem.sets[e i] = W.sets[i].elements := fun i => by
    change ((W.sets.map WeightedSet.elements)[i.1]'(by simp)) = W.sets[i.1].elements
    rw [List.getElem_map]
  have helem' : ∀ j : Fin W.toSetSystem.sets.length,
      W.toSetSystem.sets[j] = W.sets[e.symm j].elements := fun j => by simpa using helem (e.symm j)
  have hmem_e : ∀ i : Fin W.sets.length,
      e i ∈ Finset.univ.filter (fun k : Fin W.toSetSystem.sets.length => (k : ℕ) ∈ I) ↔
        i ∈ Finset.univ.filter (fun k : Fin W.sets.length => (k : ℕ) ∈ I) := fun i => by
    simp [e]
  constructor
  · rintro ⟨hcov, hsub, hpd⟩
    refine ⟨fun u hu => ?_, fun i hi u hu => ?_, fun i hi j hj hij u hui huj => ?_⟩
    · obtain ⟨j, hj, huj⟩ := hcov u hu
      exact ⟨e.symm j, (hmem_e (e.symm j)).mp (by simpa using hj), by rwa [← helem' j]⟩
    · exact hsub (e i) ((hmem_e i).mpr hi) u (by rwa [helem i])
    · exact hpd ((hmem_e i).mpr hi) ((hmem_e j).mpr hj) (fun h => hij (e.injective h)) u
        (by rwa [helem i]) (by rwa [helem j])
  · rintro ⟨hcov, hsub, hpd⟩
    refine ⟨fun u hu => ?_, fun j hj u hu => ?_, fun i hi j hj hij u hui huj => ?_⟩
    · obtain ⟨i, hi, hui⟩ := hcov u hu
      exact ⟨e i, (hmem_e i).mpr hi, by rwa [helem i]⟩
    · exact hsub (e.symm j) ((hmem_e (e.symm j)).mp (by simpa using hj)) u (by rwa [← helem' j])
    · exact hpd ((hmem_e (e.symm i)).mp (by simpa using hi))
        ((hmem_e (e.symm j)).mp (by simpa using hj)) (fun h => hij (e.symm.injective h)) u
        (by rwa [← helem' i]) (by rwa [← helem' j])

private theorem sum_weight_eq_coverWeight_local (W : WeightedSetSystem) {l : List ℕ} (hnd : l.Nodup)
    (hlt : ∀ i ∈ l, i < W.sets.length) :
    (l.map fun i => (W.sets.getD i ⟨[], 0⟩).weight).sum =
      W.coverWeight (Finset.univ.filter fun i : Fin W.sets.length => (i : ℕ) ∈ l.toFinset) := by
  rw [WeightedSetSystem.coverWeight, ← List.sum_toFinset _ hnd]
  symm
  refine Finset.sum_bij (fun i _ => (i : ℕ))
    (fun i hi => by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hi)
    (fun i _ j _ hij => Fin.ext hij)
    (fun x hx => ⟨⟨x, hlt x (List.mem_toFinset.mp hx)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
    (fun i _ => by simp only [List.getD_eq_getElem _ _ i.isLt]; rfl)

/-- `WeightedMutuallyExclusiveSetCover` belongs to `NP`. -/
theorem weightedMutuallyExclusiveSetCover_mem_NP :
    WeightedMutuallyExclusiveSetCover ∈ NP encWeightedSetCover := by
  let vs : WeightedSetSystem × ℕ → List ℕ := fun p => List.range p.1.sets.length
  let check : (WeightedSetSystem × ℕ) × List ℕ → Bool := fun q =>
    decide ((q.2.map fun i => (q.1.1.sets.getD i ⟨[], 0⟩).weight).sum ≤ q.1.2) &&
      isSetSystemMESCList q.1.1.toSetSystem q.2
  have hvs : ComputableInPolyTime vs encWeightedSetCover (encList encUnary) := by fun_prop
  have hcheck : ComputableInPolyTime check
      (encPair encWeightedSetCover (encList encUnary)) encBool := by
    have hwt : ComputableInPolyTime
        (fun q : (WeightedSetSystem × ℕ) × List ℕ =>
          decide ((q.2.map fun i => (q.1.1.sets.getD i ⟨[], 0⟩).weight).sum ≤ q.1.2))
        (encPair encWeightedSetCover (encList encUnary)) encBool := by fun_prop
    have hmesc : ComputableInPolyTime
        (fun q : (WeightedSetSystem × ℕ) × List ℕ => isSetSystemMESCList q.1.1.toSetSystem q.2)
        (encPair encWeightedSetCover (encList encUnary)) encBool :=
      computableInPolyTime_isSetSystemMESCList.comp
        ((WeightedSetSystem.computableInPolyTime_toSetSystem.comp
          ((fst encWeightedSetSystem encNat).comp (fst _ _))).prod (snd _ _))
    exact ComputableInPolyTime.bool_and' hwt hmesc
  let P : (WeightedSetSystem × ℕ) → Finset ℕ → Prop := fun p I =>
    IsWeightedSetSystemMESC p.1 (Finset.univ.filter fun i : Fin p.1.sets.length => (i : ℕ) ∈ I) ∧
      p.1.coverWeight (Finset.univ.filter fun i : Fin p.1.sets.length => (i : ℕ) ∈ I) ≤ p.2
  have hP : ∀ (p : WeightedSetSystem × ℕ) (l : List ℕ), l.Nodup → (∀ i ∈ l, i ∈ vs p) →
      (check (p, l) = true ↔ P p l.toFinset) := by
    intro p l hnd hmem
    have hlt : ∀ i ∈ l, i < p.1.sets.length := fun i hi => List.mem_range.mp (hmem i hi)
    have hlt' : ∀ i ∈ l, i < p.1.toSetSystem.sets.length := fun i hi => by
      simpa [WeightedSetSystem.toSetSystem] using hlt i hi
    simp only [check, P, Bool.and_eq_true, decide_eq_true_eq,
      isSetSystemMESCList_toFinset_iff p.1.toSetSystem hlt',
      sum_weight_eq_coverWeight_local p.1 hnd hlt]
    rw [and_comm]
    exact and_congr (isWeightedSetSystemMESC_iff_toSetSystem p.1 l.toFinset) Iff.rfl
  have hmem := mem_NP_of_subsetWitness (encγ := encUnary) (P := P) hvs hcheck hP
  have hEq : WeightedMutuallyExclusiveSetCover =
      {p | ∃ I : Finset ℕ, (∀ v ∈ I, v ∈ vs p) ∧ P p I} := by
    ext ⟨W, k⟩
    rw [mem_WeightedMutuallyExclusiveSetCover_iff]
    constructor
    · rintro ⟨C, hC, hwt⟩
      refine ⟨C.image Fin.val, fun x hx => ?_, ?_, ?_⟩
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
        exact List.mem_range.mpr i.isLt
      · rwa [filter_image_val_eq_self]
      · rwa [filter_image_val_eq_self]
    · rintro ⟨I, -, hC, hwt⟩
      exact ⟨_, hC, hwt⟩
  rwa [hEq]

/-- **NP-completeness of Weighted Mutually Exclusive Set Cover** (`arXiv:1302.5820`, Section 2). -/
theorem weightedMutuallyExclusiveSetCover_npComplete :
    NPComplete encWeightedSetCover WeightedMutuallyExclusiveSetCover :=
  ⟨weightedMutuallyExclusiveSetCover_mem_NP, weightedMutuallyExclusiveSetCover_npHard⟩

end Papers.arxiv_1302_5820
