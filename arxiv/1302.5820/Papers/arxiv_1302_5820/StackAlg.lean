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

public import CslibFrontier.Algorithms.Recursion.StackScheme
public import CslibFrontier.Computability.GenericRAM.Native.StackRecursion
public import Papers.arxiv_1302_5820.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends

/-!
# Executable Stack-Recursion Implementation of Algorithm-1 (Section 3)

Implements Algorithm-1 (`WMES-Cover`, Figure 2, `main.tex:275-346`) as an explicit
`Cslib.Algorithms.StackRecursion.Scheme` over list-represented weighted set systems, together with
polynomial-time certificates for preprocessing (`rootNode`), step transitions (`wmescScheme`),
and the exponential fuel bound (`wmescFuel`).

## Main definitions

* `Papers.arxiv_1302_5820.AlgEntry`, `AlgNode`, `AlgVal`, `AlgAcc`: concrete data
  representations and framed binary encodings (`encAlgEntry`, `encAlgNode`, `encAlgVal`,
  `encAlgAcc`).
* `Papers.arxiv_1302_5820.rootNode`: polynomial-time preprocessing deduplicating the ground set,
  filtering to nonempty subsets of the ground set, and keeping a minimum-weight representative for
  each distinct subset.
* `Papers.arxiv_1302_5820.wmescScheme`: explicit `StackRecursion.Scheme` for Algorithm-1.
* `Papers.arxiv_1302_5820.wmescFuel`, `wmescRun`, `wmescSolve`, `wmescDecide`: clocked
  stack-machine solver and decision procedure.

## Main results

* `Papers.arxiv_1302_5820.wmescScheme_polyTime`: every component of `wmescScheme` is computable
  in polynomial time (`Scheme.PolyTime`).
* `Papers.arxiv_1302_5820.computableInPolyTime_wmescLeaf`,
  `Papers.arxiv_1302_5820.computableInPolyTime_rootNode`,
  `Papers.arxiv_1302_5820.computableInPolyTime_wmescFuel`: polynomial-time certificates for the
  leaf evaluator, root preprocessor, and fuel function.
-/

public section

namespace Papers.arxiv_1302_5820

open Cslib.Complexity Cslib.Algorithms.StackRecursion Turing.MultiTapeTM ComputableInPolyTime

/-! ### Concrete Types and Framed Binary Encodings -/

/-- An indexed, deduplicated weighted set entry `((origIdx, elements), weight)`. -/
abbrev AlgEntry : Type := (ℕ × List ℕ) × ℕ

/-- A subproblem state `(ground, family)` in the Algorithm-1 search tree. -/
abbrev AlgNode : Type := List ℕ × List AlgEntry

/-- Optional solution `some (chosenOrigIdxs, totalWeight)` or `none` (infeasible). -/
abbrev AlgVal : Type := Option (List ℕ × ℕ)

/-- Open-frame accumulator `(nextChildIndex, bestSolutionSoFar)`. -/
abbrev AlgAcc : Type := ℕ × AlgVal

/-- Framed encoding of `AlgEntry`. -/
abbrev encAlgEntry : AlgEntry ↪ List Bool :=
  encPair (encPair encNat (encList encNat)) encNat

/-- Framed encoding of `AlgNode`. -/
abbrev encAlgNode : AlgNode ↪ List Bool :=
  encPair (encList encNat) (encList encAlgEntry)

/-- Framed encoding of `AlgVal`. -/
abbrev encAlgVal : AlgVal ↪ List Bool :=
  encOption (encPair (encList encNat) encNat)

/-- Framed encoding of `AlgAcc` (child index in unary, best cover in binary). -/
abbrev encAlgAcc : AlgAcc ↪ List Bool :=
  encPair encUnary encAlgVal

/-- Framed encoding of a single branch `(chosenEntries, childNode)`. -/
abbrev encAlgBranch : (List AlgEntry × AlgNode) ↪ List Bool :=
  encPair (encList encAlgEntry) encAlgNode

/-! ### List-Level Combinatorial Primitives -/

/-- Boolean disjointness test for two lists of natural numbers. -/
@[expose] def listDisjoint (A B : List ℕ) : Bool :=
  A.all fun u => decide (u ∉ B)

/-- Boolean subset test for two lists of natural numbers. -/
@[expose] def listSubset (A B : List ℕ) : Bool :=
  A.all fun u => decide (u ∈ B)

/-- Boolean set-equality test for two lists of natural numbers. -/
@[expose] def listSetEq (A B : List ℕ) : Bool :=
  listSubset A B && listSubset B A

/-- Entries in `F` containing element `u`. -/
@[expose] def listNeighbor (F : List AlgEntry) (u : ℕ) : List AlgEntry :=
  F.filter fun e => decide (u ∈ e.1.2)

/-- Number of entries in `F` containing `u`. -/
@[expose] def listDegree (F : List AlgEntry) (u : ℕ) : ℕ :=
  (listNeighbor F u).length

/-- Elements appearing in at least one entry of `listNeighbor F u` (representing `partner`). -/
@[expose] def listPartner (F : List AlgEntry) (u : ℕ) : List ℕ :=
  (listNeighbor F u).flatMap fun e => e.1.2

/-- Entries in `F` containing `y` and not containing `u` (representing `neighborOut`). -/
@[expose] def listNeighborOut (F : List AlgEntry) (u y : ℕ) : List AlgEntry :=
  F.filter fun e => decide (y ∈ e.1.2) && decide (u ∉ e.1.2)

/-- Number of entries in `F` containing `y` and not `u` (representing `degreeOut`). -/
@[expose] def listDegreeOut (F : List AlgEntry) (u y : ℕ) : ℕ :=
  (listNeighborOut F u y).length

/-- Entries in `F` containing both `u` and `y` (representing `neighborIn`). -/
@[expose] def listNeighborIn (F : List AlgEntry) (u y : ℕ) : List AlgEntry :=
  F.filter fun e => decide (u ∈ e.1.2) && decide (y ∈ e.1.2)

/-- First element `u ∈ X` minimizing `listDegree F u`. -/
@[expose] def listMinDegElem (X : List ℕ) (F : List AlgEntry) : Option ℕ :=
  X.find? fun u => X.all fun v => decide (listDegree F u ≤ listDegree F v)

/-- Remove elements of `S` from ground list `X`. -/
@[expose] def listRemoveGround (X S : List ℕ) : List ℕ :=
  X.filter fun u => decide (u ∉ S)

/-- Remove all entries intersecting `S` from family list `F`. -/
@[expose] def listRemoveFamily (F : List AlgEntry) (S : List ℕ) : List AlgEntry :=
  F.filter fun e => listDisjoint e.1.2 S

/-! ### Polynomial-Time Certificates for List Primitives -/

private theorem computableInPolyTime_listDisjoint :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => listDisjoint p.1 p.2)
      (encPair (encList encNat) (encList encNat)) encBool := by
  unfold listDisjoint
  exact allWithInput (fst _ _)
    (decide_not (decide_mem ((snd _ _).comp (fst _ _)) (snd _ _)))

private theorem computableInPolyTime_listSubset :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => listSubset p.1 p.2)
      (encPair (encList encNat) (encList encNat)) encBool := by
  unfold listSubset
  exact allWithInput (fst _ _)
    (decide_mem ((snd _ _).comp (fst _ _)) (snd _ _))

private theorem computableInPolyTime_listSetEq :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => listSetEq p.1 p.2)
      (encPair (encList encNat) (encList encNat)) encBool := by
  unfold listSetEq
  exact bool_and' computableInPolyTime_listSubset
    (computableInPolyTime_listSubset.comp ((snd _ _).prod (fst _ _)))

private theorem computableInPolyTime_listNeighbor :
    ComputableInPolyTime (fun p : List AlgEntry × ℕ => listNeighbor p.1 p.2)
      (encPair (encList encAlgEntry) encNat) (encList encAlgEntry) := by
  unfold listNeighbor
  exact filterWithInput (fst _ _)
    (decide_mem ((snd encNat (encList encNat)).comp ((fst _ encNat).comp (snd _ _)))
      ((snd _ _).comp (fst _ _)))

private theorem computableInPolyTime_listDegree :
    ComputableInPolyTime (fun p : List AlgEntry × ℕ => listDegree p.1 p.2)
      (encPair (encList encAlgEntry) encNat) encUnary :=
  (length_list encAlgEntry).comp computableInPolyTime_listNeighbor

private theorem computableInPolyTime_listPartner :
    ComputableInPolyTime (fun p : List AlgEntry × ℕ => listPartner p.1 p.2)
      (encPair (encList encAlgEntry) encNat) (encList encNat) := by
  unfold listPartner
  exact flatMapWithInput computableInPolyTime_listNeighbor
    ((snd encNat (encList encNat)).comp ((fst _ encNat).comp (snd _ _)))

private theorem computableInPolyTime_listNeighborOut :
    ComputableInPolyTime (fun p : (List AlgEntry × ℕ) × ℕ => listNeighborOut p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encAlgEntry) encNat) encNat) (encList encAlgEntry) := by
  unfold listNeighborOut
  have hF : ComputableInPolyTime
      (fun p : (List AlgEntry × ℕ) × ℕ => p.1.1)
      (encPair (encPair (encList encAlgEntry) encNat) encNat) (encList encAlgEntry) :=
    (fst _ _).comp (fst _ _)
  have heElems : ComputableInPolyTime
      (fun q : ((List AlgEntry × ℕ) × ℕ) × AlgEntry => q.2.1.2)
      (encPair (encPair (encPair (encList encAlgEntry) encNat) encNat) encAlgEntry)
      (encList encNat) :=
    (snd encNat (encList encNat)).comp ((fst _ encNat).comp (snd _ _))
  have hy : ComputableInPolyTime
      (fun q : ((List AlgEntry × ℕ) × ℕ) × AlgEntry => q.1.2)
      (encPair (encPair (encPair (encList encAlgEntry) encNat) encNat) encAlgEntry) encNat :=
    (snd _ _).comp (fst _ _)
  have hu : ComputableInPolyTime
      (fun q : ((List AlgEntry × ℕ) × ℕ) × AlgEntry => q.1.1.2)
      (encPair (encPair (encPair (encList encAlgEntry) encNat) encNat) encAlgEntry) encNat :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  exact filterWithInput hF
    (bool_and' (decide_mem heElems hy) (decide_not (decide_mem heElems hu)))

private theorem computableInPolyTime_listDegreeOut :
    ComputableInPolyTime (fun p : (List AlgEntry × ℕ) × ℕ => listDegreeOut p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encAlgEntry) encNat) encNat) encUnary :=
  (length_list encAlgEntry).comp computableInPolyTime_listNeighborOut

private theorem computableInPolyTime_listNeighborIn :
    ComputableInPolyTime (fun p : (List AlgEntry × ℕ) × ℕ => listNeighborIn p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encAlgEntry) encNat) encNat) (encList encAlgEntry) := by
  unfold listNeighborIn
  have hF : ComputableInPolyTime
      (fun p : (List AlgEntry × ℕ) × ℕ => p.1.1)
      (encPair (encPair (encList encAlgEntry) encNat) encNat) (encList encAlgEntry) :=
    (fst _ _).comp (fst _ _)
  have heElems : ComputableInPolyTime
      (fun q : ((List AlgEntry × ℕ) × ℕ) × AlgEntry => q.2.1.2)
      (encPair (encPair (encPair (encList encAlgEntry) encNat) encNat) encAlgEntry)
      (encList encNat) :=
    (snd encNat (encList encNat)).comp ((fst _ encNat).comp (snd _ _))
  have hy : ComputableInPolyTime
      (fun q : ((List AlgEntry × ℕ) × ℕ) × AlgEntry => q.1.2)
      (encPair (encPair (encPair (encList encAlgEntry) encNat) encNat) encAlgEntry) encNat :=
    (snd _ _).comp (fst _ _)
  have hu : ComputableInPolyTime
      (fun q : ((List AlgEntry × ℕ) × ℕ) × AlgEntry => q.1.1.2)
      (encPair (encPair (encPair (encList encAlgEntry) encNat) encNat) encAlgEntry) encNat :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  exact filterWithInput hF
    (bool_and' (decide_mem heElems hu) (decide_mem heElems hy))

private theorem computableInPolyTime_listMinDegElem :
    ComputableInPolyTime (fun x : AlgNode => listMinDegElem x.1 x.2)
      encAlgNode (encOption encNat) := by
  unfold listMinDegElem
  have hinner : ComputableInPolyTime
      (fun q : (AlgNode × ℕ) × ℕ => decide (listDegree q.1.1.2 q.1.2 ≤ listDegree q.1.1.2 q.2))
      (encPair (encPair encAlgNode encNat) encNat) encBool := by
    have hF : ComputableInPolyTime (fun q : (AlgNode × ℕ) × ℕ => q.1.1.2)
        (encPair (encPair encAlgNode encNat) encNat) (encList encAlgEntry) :=
      (snd _ _).comp ((fst _ _).comp (fst _ _))
    have hu : ComputableInPolyTime (fun q : (AlgNode × ℕ) × ℕ => q.1.2)
        (encPair (encPair encAlgNode encNat) encNat) encNat :=
      (snd _ _).comp (fst _ _)
    have hv : ComputableInPolyTime (fun q : (AlgNode × ℕ) × ℕ => q.2)
        (encPair (encPair encAlgNode encNat) encNat) encNat :=
      snd _ _
    exact unary_le' (computableInPolyTime_listDegree.comp (hF.prod hu))
      (computableInPolyTime_listDegree.comp (hF.prod hv))
  have hall : ComputableInPolyTime
      (fun p : AlgNode × ℕ => p.1.1.all fun v => decide (listDegree p.1.2 p.2 ≤ listDegree p.1.2 v))
      (encPair encAlgNode encNat) encBool :=
    allWithInput ((fst _ _).comp (fst _ _)) hinner
  exact findWithInput (fst _ _) hall

private theorem computableInPolyTime_listRemoveGround :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => listRemoveGround p.1 p.2)
      (encPair (encList encNat) (encList encNat)) (encList encNat) := by
  unfold listRemoveGround
  exact filterWithInput (fst _ _)
    (decide_not (decide_mem ((snd _ _).comp (fst _ _)) (snd _ _)))

private theorem computableInPolyTime_listRemoveFamily :
    ComputableInPolyTime (fun p : List AlgEntry × List ℕ => listRemoveFamily p.1 p.2)
      (encPair (encList encAlgEntry) (encList encNat)) (encList encAlgEntry) := by
  unfold listRemoveFamily
  exact filterWithInput (fst _ _)
    (computableInPolyTime_listDisjoint.comp
      (((snd encNat (encList encNat)).comp ((fst _ encNat).comp (snd _ _))).prod
        ((snd _ _).comp (fst _ _))))

/-! ### Branching Rules of Algorithm-1 -/

/-- Step 5 (`main.tex:295-301`): when every partner element `y` of `u` has `degreeOut = 0`, pick
a neighbor matching `partner` if one exists, otherwise terminate as infeasible. -/
@[expose] def algStep5 (x : AlgNode) (u : ℕ) : List (List AlgEntry × AlgNode) :=
  ((listNeighbor x.2 u).find? fun e => listSetEq e.1.2 (listPartner x.2 u)).elim [] fun e =>
    [([e], (listRemoveGround x.1 e.1.2, x.2.filter fun f => decide (u ∉ f.1.2)))]

/-- Steps 6.1–6.2 (`main.tex:303-307`): `2`-branch on the two neighbors of `u`. -/
@[expose] def algStep6Deg2 (x : AlgNode) (u : ℕ) : List (List AlgEntry × AlgNode) :=
  (listNeighbor x.2 u).head?.elim [] fun e₁ =>
    (listNeighbor x.2 u).tail.head?.elim [] fun e₂ =>
      [([e₁], (listRemoveGround x.1 e₁.1.2, listRemoveFamily x.2 e₁.1.2)),
        ([e₂], (listRemoveGround x.1 e₂.1.2, listRemoveFamily x.2 e₂.1.2))]

/-- Steps 6.3.2.2–6.3.2.6 (`main.tex:314-331`, with repaired `Disjoint W W'` guard):
branch when `y ∈ partner(u)` has `degreeOut(y) = 1`. -/
@[expose] def algStep6_3_2 (x : AlgNode) (u y : ℕ) : List (List AlgEntry × AlgNode) :=
  (listNeighborOut x.2 u y).head?.elim [] fun eW' =>
    ((listNeighbor x.2 u).find? fun eW => decide (y ∉ eW.1.2)).elim
      ((listNeighbor x.2 u).head?.elim [] fun eW =>
        [([eW], (listRemoveGround x.1 eW.1.2, listRemoveFamily x.2 eW.1.2)),
          ([], (x.1, x.2.filter fun f =>
            !listSetEq f.1.2 eW'.1.2 && !listSetEq f.1.2 eW.1.2))])
      (fun eW =>
        if listDisjoint eW.1.2 eW'.1.2 then
          [([eW', eW], (listRemoveGround x.1 (eW'.1.2 ++ eW.1.2),
              listRemoveFamily x.2 (eW'.1.2 ++ eW.1.2))),
            ([], (x.1, x.2.filter fun f =>
              !listSetEq f.1.2 eW'.1.2 && !listSetEq f.1.2 eW.1.2))]
        else
          [([], (x.1, x.2.filter fun f =>
            !listSetEq f.1.2 eW'.1.2 && !listSetEq f.1.2 eW.1.2))])

/-- Steps 6.3.3–6.3.6 (`main.tex:332-340`): choose `y ∈ partner(u)` maximizing `degreeOut`, pick
`Z ∈ neighborIn(u, y)`, and branch on including or excluding `Z`. -/
@[expose] def algStep6_3_3 (x : AlgNode) (u : ℕ) : List (List AlgEntry × AlgNode) :=
  ((listPartner x.2 u).find? fun y =>
    (listPartner x.2 u).all fun y' =>
      decide (listDegreeOut x.2 u y' ≤ listDegreeOut x.2 u y)).elim [] fun y =>
    (listNeighborIn x.2 u y).head?.elim [] fun eZ =>
      [([eZ], (listRemoveGround x.1 eZ.1.2, listRemoveFamily x.2 eZ.1.2)),
        ([], (x.1, x.2.filter fun f => !listSetEq f.1.2 eZ.1.2))]

/-- Step 4 (`main.tex:292-294`, repaired): unique neighbor `e` of `u` is forced. -/
@[expose] def algStep4 (x : AlgNode) (u : ℕ) : List (List AlgEntry × AlgNode) :=
  (listNeighbor x.2 u).head?.elim [] fun e =>
    [([e], (listRemoveGround x.1 e.1.2, listRemoveFamily x.2 e.1.2))]

/-- Full branch generator for Algorithm-1 (`WMES-Cover`, Figure 2, `main.tex:275-346`).
Returns `[]` on leaves (Step 1, Step 3, Step 5.1.2) and `1` or `2` `(chosen, child)` pairs
otherwise. -/
@[expose] def algChildren (x : AlgNode) : List (List AlgEntry × AlgNode) :=
  if x.1.isEmpty then []
  else (listMinDegElem x.1 x.2).elim [] fun u =>
    if decide (listDegree x.2 u = 0) then []
    else if decide (listDegree x.2 u = 1) then algStep4 x u
    else if (listPartner x.2 u).all fun y => decide (listDegreeOut x.2 u y = 0) then algStep5 x u
    else if decide (listDegree x.2 u = 2) then algStep6Deg2 x u
    else
      ((listPartner x.2 u).find? fun y => decide (listDegreeOut x.2 u y = 1)).elim
        (algStep6_3_3 x u) (fun y => algStep6_3_2 x u y)

private theorem computableInPolyTime_cons {α β : Type} {encIn : α ↪ List Bool}
    {encA : β ↪ List Bool} {hd : α → β} {tl : α → List β}
    (hhd : ComputableInPolyTime hd encIn encA)
    (htl : ComputableInPolyTime tl encIn (encList encA)) :
    ComputableInPolyTime (fun x => hd x :: tl x) encIn (encList encA) :=
  cons' hhd htl

private theorem computableInPolyTime_singleton {α β : Type} {encIn : α ↪ List Bool}
    {encA : β ↪ List Bool} {f : α → β} (hf : ComputableInPolyTime f encIn encA) :
    ComputableInPolyTime (fun x => [f x]) encIn (encList encA) :=
  computableInPolyTime_cons hf (const [])

private theorem computableInPolyTime_pairList {α β : Type} {encIn : α ↪ List Bool}
    {encA : β ↪ List Bool} {f g : α → β}
    (hf : ComputableInPolyTime f encIn encA) (hg : ComputableInPolyTime g encIn encA) :
    ComputableInPolyTime (fun x => [f x, g x]) encIn (encList encA) :=
  computableInPolyTime_cons hf (computableInPolyTime_singleton hg)

private theorem computableInPolyTime_removeBranch {α : Type} {encIn : α ↪ List Bool}
    {fx : α → AlgNode} {fchosen : α → List AlgEntry} {fS : α → List ℕ}
    (hx : ComputableInPolyTime fx encIn encAlgNode)
    (hc : ComputableInPolyTime fchosen encIn (encList encAlgEntry))
    (hS : ComputableInPolyTime fS encIn (encList encNat)) :
    ComputableInPolyTime
      (fun a => (fchosen a, (listRemoveGround (fx a).1 (fS a),
        listRemoveFamily (fx a).2 (fS a))))
      encIn encAlgBranch :=
  hc.prod
    ((computableInPolyTime_listRemoveGround.comp (((fst _ _).comp hx).prod hS)).prod
      (computableInPolyTime_listRemoveFamily.comp (((snd _ _).comp hx).prod hS)))

private theorem computableInPolyTime_algStep4 :
    ComputableInPolyTime (fun p : AlgNode × ℕ => algStep4 p.1 p.2)
      (encPair encAlgNode encNat) (encList encAlgBranch) := by
  unfold algStep4
  have hN : ComputableInPolyTime (fun p : AlgNode × ℕ => (listNeighbor p.1.2 p.2).head?)
      (encPair encAlgNode encNat) (encOption encAlgEntry) :=
    (head? encAlgEntry).comp
      (computableInPolyTime_listNeighbor.comp (((snd _ _).comp (fst _ _)).prod (snd _ _)))
  have hbody : ComputableInPolyTime
      (fun q : (AlgNode × ℕ) × AlgEntry =>
        [([q.2], (listRemoveGround q.1.1.1 q.2.1.2, listRemoveFamily q.1.1.2 q.2.1.2))])
      (encPair (encPair encAlgNode encNat) encAlgEntry) (encList encAlgBranch) :=
    computableInPolyTime_singleton
      (computableInPolyTime_removeBranch ((fst _ _).comp (fst _ _))
        (computableInPolyTime_singleton (snd _ _))
        ((snd encNat (encList encNat)).comp ((fst _ encNat).comp (snd _ _))))
  exact optionElimWithInput hN (const []) hbody

private theorem computableInPolyTime_algStep5 :
    ComputableInPolyTime (fun p : AlgNode × ℕ => algStep5 p.1 p.2)
      (encPair encAlgNode encNat) (encList encAlgBranch) := by
  unfold algStep5
  have hN : ComputableInPolyTime (fun p : AlgNode × ℕ => listNeighbor p.1.2 p.2)
      (encPair encAlgNode encNat) (encList encAlgEntry) :=
    computableInPolyTime_listNeighbor.comp (((snd _ _).comp (fst _ _)).prod (snd _ _))
  have hP : ComputableInPolyTime (fun p : AlgNode × ℕ => listPartner p.1.2 p.2)
      (encPair encAlgNode encNat) (encList encNat) :=
    computableInPolyTime_listPartner.comp (((snd _ _).comp (fst _ _)).prod (snd _ _))
  have hfind : ComputableInPolyTime
      (fun p : AlgNode × ℕ =>
        (listNeighbor p.1.2 p.2).find? fun e => listSetEq e.1.2 (listPartner p.1.2 p.2))
      (encPair encAlgNode encNat) (encOption encAlgEntry) :=
    findWithInput hN
      (computableInPolyTime_listSetEq.comp
        (((snd encNat (encList encNat)).comp ((fst _ encNat).comp (snd _ _))).prod
          (hP.comp (fst _ _))))
  have hbody : ComputableInPolyTime
      (fun q : (AlgNode × ℕ) × AlgEntry =>
        [([q.2], (listRemoveGround q.1.1.1 q.2.1.2,
          q.1.1.2.filter fun f => decide (q.1.2 ∉ f.1.2)))])
      (encPair (encPair encAlgNode encNat) encAlgEntry) (encList encAlgBranch) := by
    have hX' : ComputableInPolyTime
        (fun q : (AlgNode × ℕ) × AlgEntry => listRemoveGround q.1.1.1 q.2.1.2)
        (encPair (encPair encAlgNode encNat) encAlgEntry) (encList encNat) :=
      computableInPolyTime_listRemoveGround.comp
        (((fst _ _).comp ((fst _ _).comp (fst _ _))).prod
          ((snd encNat (encList encNat)).comp ((fst _ encNat).comp (snd _ _))))
    have hF' : ComputableInPolyTime
        (fun q : (AlgNode × ℕ) × AlgEntry => q.1.1.2.filter fun f => decide (q.1.2 ∉ f.1.2))
        (encPair (encPair encAlgNode encNat) encAlgEntry) (encList encAlgEntry) :=
      filterWithInput ((snd _ _).comp ((fst _ _).comp (fst _ _)))
        (decide_not (decide_mem
          ((snd encNat (encList encNat)).comp ((fst _ encNat).comp (snd _ _)))
          ((snd _ _).comp ((fst _ _).comp (fst _ _)))))
    exact computableInPolyTime_singleton
      ((computableInPolyTime_singleton (snd _ _)).prod (hX'.prod hF'))
  exact optionElimWithInput hfind (const []) hbody

private theorem computableInPolyTime_algStep6Deg2 :
    ComputableInPolyTime (fun p : AlgNode × ℕ => algStep6Deg2 p.1 p.2)
      (encPair encAlgNode encNat) (encList encAlgBranch) := by
  unfold algStep6Deg2
  have hN : ComputableInPolyTime (fun p : AlgNode × ℕ => listNeighbor p.1.2 p.2)
      (encPair encAlgNode encNat) (encList encAlgEntry) :=
    computableInPolyTime_listNeighbor.comp (((snd _ _).comp (fst _ _)).prod (snd _ _))
  have hhead1 := (head? encAlgEntry).comp hN
  have hhead2 : ComputableInPolyTime
      (fun q : (AlgNode × ℕ) × AlgEntry => (listNeighbor q.1.1.2 q.1.2).tail.head?)
      (encPair (encPair encAlgNode encNat) encAlgEntry) (encOption encAlgEntry) :=
    (head? encAlgEntry).comp ((tail (encA := encAlgEntry)).comp (hN.comp (fst _ _)))
  have hbody2 : ComputableInPolyTime
      (fun r : ((AlgNode × ℕ) × AlgEntry) × AlgEntry =>
        [([r.1.2], (listRemoveGround r.1.1.1.1 r.1.2.1.2, listRemoveFamily r.1.1.1.2 r.1.2.1.2)),
          ([r.2], (listRemoveGround r.1.1.1.1 r.2.1.2, listRemoveFamily r.1.1.1.2 r.2.1.2))])
      (encPair (encPair (encPair encAlgNode encNat) encAlgEntry) encAlgEntry)
      (encList encAlgBranch) := by
    have hx : ComputableInPolyTime
        (fun r : ((AlgNode × ℕ) × AlgEntry) × AlgEntry => r.1.1.1)
        (encPair (encPair (encPair encAlgNode encNat) encAlgEntry) encAlgEntry) encAlgNode :=
      (fst _ _).comp ((fst _ _).comp (fst _ _))
    have he1 : ComputableInPolyTime
        (fun r : ((AlgNode × ℕ) × AlgEntry) × AlgEntry => r.1.2)
        (encPair (encPair (encPair encAlgNode encNat) encAlgEntry) encAlgEntry) encAlgEntry :=
      (snd _ _).comp (fst _ _)
    have he2 : ComputableInPolyTime
        (fun r : ((AlgNode × ℕ) × AlgEntry) × AlgEntry => r.2)
        (encPair (encPair (encPair encAlgNode encNat) encAlgEntry) encAlgEntry) encAlgEntry :=
      snd _ _
    exact computableInPolyTime_pairList
      (computableInPolyTime_removeBranch hx (computableInPolyTime_singleton he1)
        ((snd encNat (encList encNat)).comp ((fst _ encNat).comp he1)))
      (computableInPolyTime_removeBranch hx (computableInPolyTime_singleton he2)
        ((snd encNat (encList encNat)).comp ((fst _ encNat).comp he2)))
  exact optionElimWithInput hhead1 (const []) (optionElimWithInput hhead2 (const []) hbody2)

private theorem computableInPolyTime_eraseTwoBranch {α : Type} {encIn : α ↪ List Bool}
    {fx : α → AlgNode} {fe1 fe2 : α → AlgEntry}
    (hx : ComputableInPolyTime fx encIn encAlgNode)
    (h1 : ComputableInPolyTime fe1 encIn encAlgEntry)
    (h2 : ComputableInPolyTime fe2 encIn encAlgEntry) :
    ComputableInPolyTime
      (fun a => (([] : List AlgEntry), ((fx a).1, (fx a).2.filter fun f =>
        !listSetEq f.1.2 (fe1 a).1.2 && !listSetEq f.1.2 (fe2 a).1.2)))
      encIn encAlgBranch := by
  have hF' : ComputableInPolyTime
      (fun a => (fx a).2.filter fun f =>
        !listSetEq f.1.2 (fe1 a).1.2 && !listSetEq f.1.2 (fe2 a).1.2)
      encIn (encList encAlgEntry) := by
    have hfElems : ComputableInPolyTime (fun p : α × AlgEntry => p.2.1.2)
        (encPair encIn encAlgEntry) (encList encNat) :=
      (snd encNat (encList encNat)).comp ((fst _ encNat).comp (snd _ _))
    have h1Elems : ComputableInPolyTime (fun p : α × AlgEntry => (fe1 p.1).1.2)
        (encPair encIn encAlgEntry) (encList encNat) :=
      (snd encNat (encList encNat)).comp ((fst _ encNat).comp (h1.comp (fst _ _)))
    have h2Elems : ComputableInPolyTime (fun p : α × AlgEntry => (fe2 p.1).1.2)
        (encPair encIn encAlgEntry) (encList encNat) :=
      (snd encNat (encList encNat)).comp ((fst _ encNat).comp (h2.comp (fst _ _)))
    exact filterWithInput ((snd _ _).comp hx)
      (bool_and'
        (bool_not.comp (computableInPolyTime_listSetEq.comp (hfElems.prod h1Elems)))
        (bool_not.comp (computableInPolyTime_listSetEq.comp (hfElems.prod h2Elems))))
  exact (const []).prod (((fst _ _).comp hx).prod hF')

private theorem computableInPolyTime_algStep6_3_2 :
    ComputableInPolyTime (fun p : (AlgNode × ℕ) × ℕ => algStep6_3_2 p.1.1 p.1.2 p.2)
      (encPair (encPair encAlgNode encNat) encNat) (encList encAlgBranch) := by
  unfold algStep6_3_2
  let encP := encPair (encPair encAlgNode encNat) encNat
  let encQ := encPair encP encAlgEntry
  let encR := encPair encQ encAlgEntry
  have hOut : ComputableInPolyTime
      (fun p : (AlgNode × ℕ) × ℕ => (listNeighborOut p.1.1.2 p.1.2 p.2).head?)
      encP (encOption encAlgEntry) :=
    (head? encAlgEntry).comp
      (computableInPolyTime_listNeighborOut.comp
        ((((snd _ _).comp ((fst _ _).comp (fst _ _))).prod ((snd _ _).comp (fst _ _))).prod
          (snd _ _)))
  have hN_q : ComputableInPolyTime
      (fun q : ((AlgNode × ℕ) × ℕ) × AlgEntry => listNeighbor q.1.1.1.2 q.1.1.2)
      encQ (encList encAlgEntry) :=
    computableInPolyTime_listNeighbor.comp
      (((snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))).prod
        ((snd _ _).comp ((fst _ _).comp (fst _ _))))
  have hfindW : ComputableInPolyTime
      (fun q : ((AlgNode × ℕ) × ℕ) × AlgEntry =>
        (listNeighbor q.1.1.1.2 q.1.1.2).find? fun eW => decide (q.1.2 ∉ eW.1.2))
      encQ (encOption encAlgEntry) :=
    findWithInput hN_q
      (decide_not (decide_mem
        ((snd encNat (encList encNat)).comp ((fst _ encNat).comp (snd _ _)))
        ((snd _ _).comp ((fst _ _).comp (fst _ _)))))
  have hx_r : ComputableInPolyTime
      (fun r : (((AlgNode × ℕ) × ℕ) × AlgEntry) × AlgEntry => r.1.1.1.1) encR encAlgNode :=
    (fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
  have heW'_r : ComputableInPolyTime
      (fun r : (((AlgNode × ℕ) × ℕ) × AlgEntry) × AlgEntry => r.1.2) encR encAlgEntry :=
    (snd _ _).comp (fst _ _)
  have heW_r : ComputableInPolyTime
      (fun r : (((AlgNode × ℕ) × ℕ) × AlgEntry) × AlgEntry => r.2) encR encAlgEntry :=
    snd _ _
  have hright_r := computableInPolyTime_eraseTwoBranch hx_r heW'_r heW_r
  have hnoneBody : ComputableInPolyTime
      (fun r : (((AlgNode × ℕ) × ℕ) × AlgEntry) × AlgEntry =>
        [([r.2], (listRemoveGround r.1.1.1.1.1 r.2.1.2, listRemoveFamily r.1.1.1.1.2 r.2.1.2)),
          ([], (r.1.1.1.1.1, r.1.1.1.1.2.filter fun f =>
            !listSetEq f.1.2 r.1.2.1.2 && !listSetEq f.1.2 r.2.1.2))])
      encR (encList encAlgBranch) :=
    computableInPolyTime_pairList
      (computableInPolyTime_removeBranch hx_r (computableInPolyTime_singleton heW_r)
        ((snd encNat (encList encNat)).comp ((fst _ encNat).comp heW_r)))
      hright_r
  have hnone : ComputableInPolyTime
      (fun q : ((AlgNode × ℕ) × ℕ) × AlgEntry =>
        (listNeighbor q.1.1.1.2 q.1.1.2).head?.elim [] fun eW =>
          [([eW], (listRemoveGround q.1.1.1.1 eW.1.2, listRemoveFamily q.1.1.1.2 eW.1.2)),
            ([], (q.1.1.1.1, q.1.1.1.2.filter fun f =>
              !listSetEq f.1.2 q.2.1.2 && !listSetEq f.1.2 eW.1.2))])
      encQ (encList encAlgBranch) :=
    optionElimWithInput ((head? encAlgEntry).comp hN_q) (const []) hnoneBody
  have hsome : ComputableInPolyTime
      (fun r : (((AlgNode × ℕ) × ℕ) × AlgEntry) × AlgEntry =>
        if listDisjoint r.2.1.2 r.1.2.1.2 then
          [([r.1.2, r.2], (listRemoveGround r.1.1.1.1.1 (r.1.2.1.2 ++ r.2.1.2),
              listRemoveFamily r.1.1.1.1.2 (r.1.2.1.2 ++ r.2.1.2))),
            ([], (r.1.1.1.1.1, r.1.1.1.1.2.filter fun f =>
              !listSetEq f.1.2 r.1.2.1.2 && !listSetEq f.1.2 r.2.1.2))]
        else
          [([], (r.1.1.1.1.1, r.1.1.1.1.2.filter fun f =>
            !listSetEq f.1.2 r.1.2.1.2 && !listSetEq f.1.2 r.2.1.2))])
      encR (encList encAlgBranch) := by
    have hdisj : ComputableInPolyTime
        (fun r : (((AlgNode × ℕ) × ℕ) × AlgEntry) × AlgEntry =>
          listDisjoint r.2.1.2 r.1.2.1.2) encR encBool :=
      computableInPolyTime_listDisjoint.comp
        (((snd encNat (encList encNat)).comp ((fst _ encNat).comp heW_r)).prod
          ((snd encNat (encList encNat)).comp ((fst _ encNat).comp heW'_r)))
    have hU : ComputableInPolyTime
        (fun r : (((AlgNode × ℕ) × ℕ) × AlgEntry) × AlgEntry => r.1.2.1.2 ++ r.2.1.2)
        encR (encList encNat) :=
      listAppend'
        ((snd encNat (encList encNat)).comp ((fst _ encNat).comp heW'_r))
        ((snd encNat (encList encNat)).comp ((fst _ encNat).comp heW_r))
    exact ite' hdisj
      (computableInPolyTime_pairList
        (computableInPolyTime_removeBranch hx_r (computableInPolyTime_pairList heW'_r heW_r) hU)
        hright_r)
      (computableInPolyTime_singleton hright_r)
  exact optionElimWithInput hOut (const []) (optionElimWithInput hfindW hnone hsome)

private theorem computableInPolyTime_algStep6_3_3 :
    ComputableInPolyTime (fun p : AlgNode × ℕ => algStep6_3_3 p.1 p.2)
      (encPair encAlgNode encNat) (encList encAlgBranch) := by
  unfold algStep6_3_3
  let encP := encPair encAlgNode encNat
  let encQ := encPair encP encNat
  let encR := encPair encQ encAlgEntry
  have hP : ComputableInPolyTime (fun p : AlgNode × ℕ => listPartner p.1.2 p.2)
      encP (encList encNat) :=
    computableInPolyTime_listPartner.comp (((snd _ _).comp (fst _ _)).prod (snd _ _))
  have hcmp : ComputableInPolyTime
      (fun q : ((AlgNode × ℕ) × ℕ) × ℕ =>
        decide (listDegreeOut q.1.1.1.2 q.1.1.2 q.2 ≤ listDegreeOut q.1.1.1.2 q.1.1.2 q.1.2))
      (encPair encQ encNat) encBool := by
    have hFu : ComputableInPolyTime
        (fun q : ((AlgNode × ℕ) × ℕ) × ℕ => (q.1.1.1.2, q.1.1.2))
        (encPair encQ encNat) (encPair (encList encAlgEntry) encNat) :=
      ((snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))).prod
        ((snd _ _).comp ((fst _ _).comp (fst _ _)))
    exact unary_le'
      (computableInPolyTime_listDegreeOut.comp (hFu.prod (snd _ _)))
      (computableInPolyTime_listDegreeOut.comp (hFu.prod ((snd _ _).comp (fst _ _))))
  have hfindY : ComputableInPolyTime
      (fun p : AlgNode × ℕ =>
        (listPartner p.1.2 p.2).find? fun y =>
          (listPartner p.1.2 p.2).all fun y' =>
            decide (listDegreeOut p.1.2 p.2 y' ≤ listDegreeOut p.1.2 p.2 y))
      encP (encOption encNat) :=
    findWithInput hP (allWithInput (hP.comp (fst _ _)) hcmp)
  have hZ : ComputableInPolyTime
      (fun q : (AlgNode × ℕ) × ℕ => (listNeighborIn q.1.1.2 q.1.2 q.2).head?)
      encQ (encOption encAlgEntry) :=
    (head? encAlgEntry).comp
      (computableInPolyTime_listNeighborIn.comp
        ((((snd _ _).comp ((fst _ _).comp (fst _ _))).prod ((snd _ _).comp (fst _ _))).prod
          (snd _ _)))
  have hbodyZ : ComputableInPolyTime
      (fun r : ((AlgNode × ℕ) × ℕ) × AlgEntry =>
        [([r.2], (listRemoveGround r.1.1.1.1 r.2.1.2, listRemoveFamily r.1.1.1.2 r.2.1.2)),
          ([], (r.1.1.1.1, r.1.1.1.2.filter fun f => !listSetEq f.1.2 r.2.1.2))])
      encR (encList encAlgBranch) := by
    have hx : ComputableInPolyTime (fun r : ((AlgNode × ℕ) × ℕ) × AlgEntry => r.1.1.1)
        encR encAlgNode := (fst _ _).comp ((fst _ _).comp (fst _ _))
    have heZ : ComputableInPolyTime (fun r : ((AlgNode × ℕ) × ℕ) × AlgEntry => r.2)
        encR encAlgEntry := snd _ _
    have hF' : ComputableInPolyTime
        (fun r : ((AlgNode × ℕ) × ℕ) × AlgEntry =>
          r.1.1.1.2.filter fun f => !listSetEq f.1.2 r.2.1.2)
        encR (encList encAlgEntry) :=
      filterWithInput ((snd _ _).comp hx)
        (bool_not.comp (computableInPolyTime_listSetEq.comp
          (((snd encNat (encList encNat)).comp ((fst _ encNat).comp (snd _ _))).prod
            ((snd encNat (encList encNat)).comp ((fst _ encNat).comp (heZ.comp (fst _ _)))))))
    exact computableInPolyTime_pairList
      (computableInPolyTime_removeBranch hx (computableInPolyTime_singleton heZ)
        ((snd encNat (encList encNat)).comp ((fst _ encNat).comp heZ)))
      ((const []).prod (((fst _ _).comp hx).prod hF'))
  exact optionElimWithInput hfindY (const []) (optionElimWithInput hZ (const []) hbodyZ)

private theorem computableInPolyTime_algChildren :
    ComputableInPolyTime algChildren encAlgNode (encList encAlgBranch) := by
  unfold algChildren
  have hempty : ComputableInPolyTime (fun x : AlgNode => x.1.isEmpty) encAlgNode encBool :=
    (listIsEmpty (encA := encNat)).comp (fst _ _)
  have hbody : ComputableInPolyTime
      (fun p : AlgNode × ℕ =>
        if decide (listDegree p.1.2 p.2 = 0) then []
        else if decide (listDegree p.1.2 p.2 = 1) then algStep4 p.1 p.2
        else if (listPartner p.1.2 p.2).all fun y => decide (listDegreeOut p.1.2 p.2 y = 0)
          then algStep5 p.1 p.2
        else if decide (listDegree p.1.2 p.2 = 2) then algStep6Deg2 p.1 p.2
        else
          ((listPartner p.1.2 p.2).find? fun y => decide (listDegreeOut p.1.2 p.2 y = 1)).elim
            (algStep6_3_3 p.1 p.2) (fun y => algStep6_3_2 p.1 p.2 y))
      (encPair encAlgNode encNat) (encList encAlgBranch) := by
    have hd : ComputableInPolyTime (fun p : AlgNode × ℕ => listDegree p.1.2 p.2)
        (encPair encAlgNode encNat) encUnary :=
      computableInPolyTime_listDegree.comp (((snd _ _).comp (fst _ _)).prod (snd _ _))
    have hP : ComputableInPolyTime (fun p : AlgNode × ℕ => listPartner p.1.2 p.2)
        (encPair encAlgNode encNat) (encList encNat) :=
      computableInPolyTime_listPartner.comp (((snd _ _).comp (fst _ _)).prod (snd _ _))
    have hdOut : ComputableInPolyTime
        (fun q : (AlgNode × ℕ) × ℕ => listDegreeOut q.1.1.2 q.1.2 q.2)
        (encPair (encPair encAlgNode encNat) encNat) encUnary :=
      computableInPolyTime_listDegreeOut.comp
        ((((snd _ _).comp ((fst _ _).comp (fst _ _))).prod ((snd _ _).comp (fst _ _))).prod
          (snd _ _))
    have hc0 := unary_eq' hd (const 0)
    have hc1 := unary_eq' hd (const 1)
    have hc2 := unary_eq' hd (const 2)
    have hall0 : ComputableInPolyTime
        (fun p : AlgNode × ℕ =>
          (listPartner p.1.2 p.2).all fun y => decide (listDegreeOut p.1.2 p.2 y = 0))
        (encPair encAlgNode encNat) encBool :=
      allWithInput hP (unary_eq' hdOut (const 0))
    have hfind1 : ComputableInPolyTime
        (fun p : AlgNode × ℕ =>
          (listPartner p.1.2 p.2).find? fun y => decide (listDegreeOut p.1.2 p.2 y = 1))
        (encPair encAlgNode encNat) (encOption encNat) :=
      findWithInput hP (unary_eq' hdOut (const 1))
    have h63 := optionElimWithInput
      (body := fun (p : AlgNode × ℕ) (y : ℕ) => algStep6_3_2 p.1 p.2 y)
      hfind1 computableInPolyTime_algStep6_3_3 computableInPolyTime_algStep6_3_2
    exact ite' hc0 (const [])
      (ite' hc1 computableInPolyTime_algStep4
        (ite' hall0 computableInPolyTime_algStep5
          (ite' hc2 computableInPolyTime_algStep6Deg2 h63)))
  exact ite' hempty (const [])
    (optionElimWithInput computableInPolyTime_listMinDegElem (const []) hbody)

/-! ### Stack-Recursion Scheme for Algorithm-1 -/

/-- Pick the minimum-weight optional cover among two `AlgVal` values. -/
@[expose] def minAlgVal (v₁ v₂ : AlgVal) : AlgVal :=
  v₁.elim v₂ fun p₁ =>
    v₂.elim (some p₁) fun p₂ =>
      if decide (p₁.2 ≤ p₂.2) then some p₁ else some p₂

/-- Prepend chosen entries' indices and add their total weight to a child solution. -/
@[expose] def addChosenVal (chosen : List AlgEntry) (y : AlgVal) : AlgVal :=
  y.map fun p => ((chosen.map fun e => e.1.1) ++ p.1, (chosen.map Prod.snd).sum + p.2)

/-- The `chosen` list for child `i ∈ {0, 1}` of `algChildren x`. -/
@[expose] def chosenOf (x : AlgNode) (i : ℕ) : List AlgEntry :=
  if decide (i = 0) then (algChildren x).head?.elim [] Prod.fst
  else if decide (i = 1) then (algChildren x).tail.head?.elim [] Prod.fst
  else []

/-- Explicit `Cslib.Algorithms.StackRecursion.Scheme` implementing Algorithm-1 (`WMES-Cover`). -/
@[expose] def wmescScheme : Scheme AlgNode AlgAcc AlgVal where
  isLeaf x := (algChildren x).isEmpty
  leaf x := if x.1.isEmpty then some ([], 0) else none
  start _ := (0, none)
  next x a :=
    if decide (a.1 = 0) then (algChildren x).head?.map Prod.snd
    else if decide (a.1 = 1) then (algChildren x).tail.head?.map Prod.snd
    else none
  absorb x a y := (a.1 + 1, minAlgVal a.2 (addChosenVal (chosenOf x a.1) y))
  finish _ a := a.2

private theorem computableInPolyTime_minAlgVal :
    ComputableInPolyTime (fun p : AlgVal × AlgVal => minAlgVal p.1 p.2)
      (encPair encAlgVal encAlgVal) encAlgVal := by
  unfold minAlgVal
  have hinner : ComputableInPolyTime
      (fun q : ((AlgVal × AlgVal) × (List ℕ × ℕ)) × (List ℕ × ℕ) =>
        if decide (q.1.2.2 ≤ q.2.2) then some q.1.2 else some q.2)
      (encPair (encPair (encPair encAlgVal encAlgVal) (encPair (encList encNat) encNat))
        (encPair (encList encNat) encNat)) encAlgVal :=
    ite' (binary_le' ((snd _ _).comp ((snd _ _).comp (fst _ _))) ((snd _ _).comp (snd _ _)))
      ((optionSome _).comp ((snd _ _).comp (fst _ _)))
      ((optionSome _).comp (snd _ _))
  have hbody : ComputableInPolyTime
      (fun p : (AlgVal × AlgVal) × (List ℕ × ℕ) =>
        p.1.2.elim (some p.2) fun p₂ => if decide (p.2.2 ≤ p₂.2) then some p.2 else some p₂)
      (encPair (encPair encAlgVal encAlgVal) (encPair (encList encNat) encNat)) encAlgVal :=
    optionElimWithInput ((snd _ _).comp (fst _ _)) ((optionSome _).comp (snd _ _)) hinner
  exact optionElimWithInput (fst _ _) (snd _ _) hbody

private theorem computableInPolyTime_addChosenVal :
    ComputableInPolyTime (fun p : List AlgEntry × AlgVal => addChosenVal p.1 p.2)
      (encPair (encList encAlgEntry) encAlgVal) encAlgVal := by
  unfold addChosenVal
  have hidxs : ComputableInPolyTime
      (fun q : (List AlgEntry × AlgVal) × (List ℕ × ℕ) =>
        (q.1.1.map fun e => e.1.1) ++ q.2.1)
      (encPair (encPair (encList encAlgEntry) encAlgVal) (encPair (encList encNat) encNat))
      (encList encNat) :=
    listAppend'
      ((map ((fst encNat (encList encNat)).comp (fst _ encNat))).comp
        ((fst _ _).comp (fst _ _)))
      ((fst _ _).comp (snd _ _))
  have hwt : ComputableInPolyTime
      (fun q : (List AlgEntry × AlgVal) × (List ℕ × ℕ) =>
        (q.1.1.map Prod.snd).sum + q.2.2)
      (encPair (encPair (encList encAlgEntry) encAlgVal) (encPair (encList encNat) encNat))
      encNat :=
    binary_add'
      (binary_sum.comp ((map (snd (encPair encNat (encList encNat)) encNat)).comp
        ((fst _ _).comp (fst _ _))))
      ((snd _ _).comp (snd _ _))
  exact optionMapWithInput (snd _ _) (hidxs.prod hwt)

private theorem computableInPolyTime_chosenOf :
    ComputableInPolyTime (fun p : AlgNode × ℕ => chosenOf p.1 p.2)
      (encPair encAlgNode encUnary) (encList encAlgEntry) := by
  unfold chosenOf
  have hch := computableInPolyTime_algChildren.comp (fst encAlgNode encUnary)
  have h0 : ComputableInPolyTime
      (fun p : AlgNode × ℕ => (algChildren p.1).head?.elim [] Prod.fst)
      (encPair encAlgNode encUnary) (encList encAlgEntry) :=
    optionElimWithInput ((head? encAlgBranch).comp hch) (const [])
      ((fst _ _).comp (snd _ _))
  have h1 : ComputableInPolyTime
      (fun p : AlgNode × ℕ => (algChildren p.1).tail.head?.elim [] Prod.fst)
      (encPair encAlgNode encUnary) (encList encAlgEntry) :=
    optionElimWithInput ((head? encAlgBranch).comp ((tail (encA := encAlgBranch)).comp hch))
      (const []) ((fst _ _).comp (snd _ _))
  exact ite' (unary_eq' (snd _ _) (const 0)) h0
    (ite' (unary_eq' (snd _ _) (const 1)) h1 (const []))

/-- All non-leaf transitions of `wmescScheme` are computable in polynomial time. -/
theorem wmescScheme_polyTime :
    wmescScheme.PolyTime encAlgNode encAlgAcc encAlgVal where
  isLeaf := (listIsEmpty (encA := encAlgBranch)).comp computableInPolyTime_algChildren
  start := const (0, none)
  next := by
    have hch := computableInPolyTime_algChildren.comp (fst encAlgNode encAlgAcc)
    have hi : ComputableInPolyTime (fun p : AlgNode × AlgAcc => p.2.1)
        (encPair encAlgNode encAlgAcc) encUnary :=
      (fst _ _).comp (snd _ _)
    have h0 : ComputableInPolyTime
        (fun p : AlgNode × AlgAcc => (algChildren p.1).head?.map Prod.snd)
        (encPair encAlgNode encAlgAcc) (encOption encAlgNode) :=
      optionMapWithInput ((head? encAlgBranch).comp hch) ((snd _ _).comp (snd _ _))
    have h1 : ComputableInPolyTime
        (fun p : AlgNode × AlgAcc => (algChildren p.1).tail.head?.map Prod.snd)
        (encPair encAlgNode encAlgAcc) (encOption encAlgNode) :=
      optionMapWithInput ((head? encAlgBranch).comp ((tail (encA := encAlgBranch)).comp hch))
        ((snd _ _).comp (snd _ _))
    exact ite' (unary_eq' hi (const 0)) h0 (ite' (unary_eq' hi (const 1)) h1 (const none))
  absorb := by
    have hi : ComputableInPolyTime (fun p : (AlgNode × AlgAcc) × AlgVal => p.1.2.1 + 1)
        (encPair (encPair encAlgNode encAlgAcc) encAlgVal) encUnary :=
      unary_add' ((fst _ _).comp ((snd _ _).comp (fst _ _))) (const 1)
    have hchosen : ComputableInPolyTime
        (fun p : (AlgNode × AlgAcc) × AlgVal => chosenOf p.1.1 p.1.2.1)
        (encPair (encPair encAlgNode encAlgAcc) encAlgVal) (encList encAlgEntry) :=
      computableInPolyTime_chosenOf.comp
        (((fst _ _).comp (fst _ _)).prod ((fst _ _).comp ((snd _ _).comp (fst _ _))))
    have hadded : ComputableInPolyTime
        (fun p : (AlgNode × AlgAcc) × AlgVal => addChosenVal (chosenOf p.1.1 p.1.2.1) p.2)
        (encPair (encPair encAlgNode encAlgAcc) encAlgVal) encAlgVal :=
      computableInPolyTime_addChosenVal.comp (hchosen.prod (snd _ _))
    have hbest : ComputableInPolyTime
        (fun p : (AlgNode × AlgAcc) × AlgVal =>
          minAlgVal p.1.2.2 (addChosenVal (chosenOf p.1.1 p.1.2.1) p.2))
        (encPair (encPair encAlgNode encAlgAcc) encAlgVal) encAlgVal :=
      computableInPolyTime_minAlgVal.comp
        (((snd _ _).comp ((snd _ _).comp (fst _ _))).prod hadded)
    exact hi.prod hbest
  finish := (snd _ _).comp (snd _ _)

/-- The leaf evaluator of `wmescScheme` is computable in polynomial time. -/
theorem computableInPolyTime_wmescLeaf :
    ComputableInPolyTime wmescScheme.leaf encAlgNode encAlgVal :=
  ite' ((listIsEmpty (encA := encNat)).comp (fst _ _)) (const (some ([], 0))) (const none)

/-! ### Preprocessing (`rootNode`), Fuel, and Top-Level Solver -/

/-- Preprocessing a `WeightedSetSystem` into the root `AlgNode`:
1. Deduplicate `W.ground`.
2. Filter `W.sets.zipIdx` to nonempty sets contained in `W.ground`, deduplicating each set's
   element list.
3. Retain a minimum-weight representative for each distinct subset (as a `Finset ℕ`). -/
@[expose] def rootNode (W : WeightedSetSystem) : AlgNode :=
  let ground := W.ground.eraseDupsBy fun a b => decide (a = b)
  let raw : List AlgEntry :=
    (W.sets.zipIdx.filter fun p =>
      !p.1.elements.isEmpty && p.1.elements.all fun u => decide (u ∈ W.ground)).map
        fun p => ((p.2, p.1.elements.eraseDupsBy fun a b => decide (a = b)), p.1.weight)
  let best : List AlgEntry :=
    raw.filter fun e => raw.all fun e' => !listSetEq e.1.2 e'.1.2 || decide (e.2 ≤ e'.2)
  let sets := best.eraseDupsBy fun e₁ e₂ => listSetEq e₁.1.2 e₂.1.2
  (ground, sets)

private theorem computableInPolyTime_rootRaw :
    ComputableInPolyTime
      (fun W : WeightedSetSystem =>
        (W.sets.zipIdx.filter fun p =>
          !p.1.elements.isEmpty && p.1.elements.all fun u => decide (u ∈ W.ground)).map
            fun p => ((p.2, p.1.elements.eraseDupsBy fun a b => decide (a = b)), p.1.weight))
      encWeightedSetSystem (encList encAlgEntry) := by
  have hground : ComputableInPolyTime (fun W : WeightedSetSystem => W.ground)
      encWeightedSetSystem (encList encNat) := by fun_prop
  have hsets : ComputableInPolyTime (fun W : WeightedSetSystem => W.sets)
      encWeightedSetSystem (encList encWeightedSet) := by fun_prop
  have hzipU : ComputableInPolyTime (fun W : WeightedSetSystem => W.sets.zipIdx)
      encWeightedSetSystem (encList (encPair encWeightedSet encUnary)) :=
    (zipIdx encWeightedSet).comp hsets
  have hzipB : ComputableInPolyTime (fun W : WeightedSetSystem => W.sets.zipIdx)
      encWeightedSetSystem (encList (encPair encWeightedSet encNat)) := by
    convert (map ((fst encWeightedSet encUnary).prod
      (unary_to_binary.comp (snd encWeightedSet encUnary)))).comp hzipU using 1
    funext W; simp
  have hfilt : ComputableInPolyTime
      (fun W : WeightedSetSystem =>
        W.sets.zipIdx.filter fun p =>
          !p.1.elements.isEmpty && p.1.elements.all fun u => decide (u ∈ W.ground))
      encWeightedSetSystem (encList (encPair encWeightedSet encNat)) := by
    have helems : ComputableInPolyTime
        (fun q : WeightedSetSystem × (WeightedSet × ℕ) => q.2.1.elements)
        (encPair encWeightedSetSystem (encPair encWeightedSet encNat)) (encList encNat) := by
      fun_prop
    have hne : ComputableInPolyTime
        (fun q : WeightedSetSystem × (WeightedSet × ℕ) => !q.2.1.elements.isEmpty)
        (encPair encWeightedSetSystem (encPair encWeightedSet encNat)) encBool :=
      bool_not.comp ((listIsEmpty (encA := encNat)).comp helems)
    have hsub : ComputableInPolyTime
        (fun q : WeightedSetSystem × (WeightedSet × ℕ) =>
          q.2.1.elements.all fun u => decide (u ∈ q.1.ground))
        (encPair encWeightedSetSystem (encPair encWeightedSet encNat)) encBool :=
      allWithInput helems (decide_mem (hground.comp ((fst _ _).comp (fst _ _))) (snd _ _))
    exact filterWithInput hzipB (bool_and' hne hsub)
  have hmapBody : ComputableInPolyTime
      (fun p : WeightedSet × ℕ =>
        ((p.2, p.1.elements.eraseDupsBy fun a b => decide (a = b)), p.1.weight))
      (encPair encWeightedSet encNat) encAlgEntry := by
    have helems : ComputableInPolyTime (fun p : WeightedSet × ℕ => p.1.elements)
        (encPair encWeightedSet encNat) (encList encNat) := by fun_prop
    have hdedup : ComputableInPolyTime
        (fun p : WeightedSet × ℕ => p.1.elements.eraseDupsBy fun a b => decide (a = b))
        (encPair encWeightedSet encNat) (encList encNat) :=
      eraseDupsByWithInput helems
        (decide_eq' ((snd (encPair encWeightedSet encNat) encNat).comp (fst _ _)) (snd _ _))
    have hwt : ComputableInPolyTime (fun p : WeightedSet × ℕ => p.1.weight)
        (encPair encWeightedSet encNat) encNat := by fun_prop
    exact ((snd encWeightedSet encNat).prod hdedup).prod hwt
  exact (map hmapBody).comp hfilt

/-- Preprocessing `rootNode` is computable in polynomial time. -/
theorem computableInPolyTime_rootNode :
    ComputableInPolyTime rootNode encWeightedSetSystem encAlgNode := by
  unfold rootNode
  have hground0 : ComputableInPolyTime (fun W : WeightedSetSystem => W.ground)
      encWeightedSetSystem (encList encNat) := by fun_prop
  have hground : ComputableInPolyTime
      (fun W : WeightedSetSystem => W.ground.eraseDupsBy fun a b => decide (a = b))
      encWeightedSetSystem (encList encNat) :=
    eraseDupsByWithInput hground0
      (decide_eq' ((snd encWeightedSetSystem encNat).comp (fst _ _)) (snd _ _))
  have hbest : ComputableInPolyTime
      (fun r : List AlgEntry =>
        r.filter fun e => r.all fun e' => !listSetEq e.1.2 e'.1.2 || decide (e.2 ≤ e'.2))
      (encList encAlgEntry) (encList encAlgEntry) := by
    have hcmp : ComputableInPolyTime
        (fun q : (List AlgEntry × AlgEntry) × AlgEntry =>
          !listSetEq q.1.2.1.2 q.2.1.2 || decide (q.1.2.2 ≤ q.2.2))
        (encPair (encPair (encList encAlgEntry) encAlgEntry) encAlgEntry) encBool :=
      bool_or'
        (bool_not.comp (computableInPolyTime_listSetEq.comp
          (((snd encNat (encList encNat)).comp ((fst _ encNat).comp
              ((snd _ _).comp (fst _ _)))).prod
            ((snd encNat (encList encNat)).comp ((fst _ encNat).comp (snd _ _))))))
        (binary_le' ((snd _ _).comp ((snd _ _).comp (fst _ _))) ((snd _ _).comp (snd _ _)))
    exact filterWithInput id' (allWithInput (fst _ _) hcmp)
  have hdedup : ComputableInPolyTime
      (fun b : List AlgEntry => b.eraseDupsBy fun e₁ e₂ => listSetEq e₁.1.2 e₂.1.2)
      (encList encAlgEntry) (encList encAlgEntry) :=
    eraseDupsByWithInput id'
      (computableInPolyTime_listSetEq.comp
        (((snd encNat (encList encNat)).comp ((fst _ encNat).comp
            ((snd _ _).comp (fst _ _)))).prod
          ((snd encNat (encList encNat)).comp ((fst _ encNat).comp (snd _ _)))))
  exact hground.prod ((hdedup.comp hbest).comp computableInPolyTime_rootRaw)

/-- Explicit step-clock fuel sufficient for Algorithm-1 on any `WeightedSetSystem` with `m` sets:
`2 * (m + 1) * (1299 ^ m / 1000 ^ m + 1)`. -/
@[expose] def wmescFuel (W : WeightedSetSystem) : ℕ :=
  2 * (W.sets.length + 1) * (1299 ^ W.sets.length / 1000 ^ W.sets.length + 1)

/-- The binary step-clock fuel `wmescFuel` is computable in polynomial time. -/
theorem computableInPolyTime_wmescFuel :
    ComputableInPolyTime wmescFuel encWeightedSetSystem encNat := by
  unfold wmescFuel
  have hmU : ComputableInPolyTime (fun W : WeightedSetSystem => W.sets.length)
      encWeightedSetSystem encUnary :=
    (length_list encWeightedSet).comp (by fun_prop)
  have hmB : ComputableInPolyTime (fun W : WeightedSetSystem => W.sets.length)
      encWeightedSetSystem encNat :=
    unary_to_binary.comp hmU
  have hnum : ComputableInPolyTime (fun W : WeightedSetSystem => 1299 ^ W.sets.length)
      encWeightedSetSystem encNat :=
    binary_pow' (const 1299) hmU
  have hden : ComputableInPolyTime (fun W : WeightedSetSystem => 1000 ^ W.sets.length)
      encWeightedSetSystem encNat :=
    binary_pow' (const 1000) hmU
  exact binary_mul' (binary_mul' (const 2) (binary_add' hmB (const 1)))
    (binary_add' (binary_div' hnum hden) (const 1))

/-- Raw clocked stack-machine run of Algorithm-1 on `W`. -/
@[expose] def wmescRun (W : WeightedSetSystem) : Option AlgVal :=
  wmescScheme.run wmescFuel rootNode W

/-- Exact Algorithm-1 optimization solver for weighted mutually exclusive set cover: returns
`some idxs` containing the indices of a minimum-weight mutually exclusive set cover of `W`, or
`none` if no mutually exclusive set cover exists. -/
@[expose] def wmescSolve (W : WeightedSetSystem) : Option (List ℕ) :=
  (wmescRun W).elim none fun v => v.map Prod.fst

/-- Exact Algorithm-1 decision procedure for `WeightedMutuallyExclusiveSetCover`. -/
@[expose] def wmescDecide (p : WeightedSetSystem × ℕ) : Bool :=
  (wmescRun p.1).elim false fun v => v.elim false fun q => decide (q.2 ≤ p.2)

/-! ### Semantic API Lemmas -/

theorem listDisjoint_eq_true {A B : List ℕ} :
    listDisjoint A B = true ↔ ∀ u ∈ A, u ∉ B := by
  simp only [listDisjoint, List.all_eq_true, decide_eq_true_eq]

theorem listSubset_eq_true {A B : List ℕ} :
    listSubset A B = true ↔ ∀ u ∈ A, u ∈ B := by
  simp only [listSubset, List.all_eq_true, decide_eq_true_eq]

theorem listSetEq_eq_true {A B : List ℕ} :
    listSetEq A B = true ↔ (∀ u ∈ A, u ∈ B) ∧ (∀ u ∈ B, u ∈ A) := by
  simp only [listSetEq, Bool.and_eq_true, listSubset_eq_true]

theorem mem_listNeighbor {F : List AlgEntry} {u : ℕ} {e : AlgEntry} :
    e ∈ listNeighbor F u ↔ e ∈ F ∧ u ∈ e.1.2 := by
  simp only [listNeighbor, List.mem_filter, decide_eq_true_eq]

theorem listNeighbor_sublist (F : List AlgEntry) (u : ℕ) :
    (listNeighbor F u).Sublist F :=
  List.filter_sublist

theorem listDegree_eq_length (F : List AlgEntry) (u : ℕ) :
    listDegree F u = (listNeighbor F u).length :=
  rfl

theorem mem_listPartner {F : List AlgEntry} {u y : ℕ} :
    y ∈ listPartner F u ↔ ∃ e ∈ F, u ∈ e.1.2 ∧ y ∈ e.1.2 := by
  simp only [listPartner, List.mem_flatMap, mem_listNeighbor]
  exact ⟨fun ⟨e, ⟨he, hu⟩, hy⟩ => ⟨e, he, hu, hy⟩,
    fun ⟨e, he, hu, hy⟩ => ⟨e, ⟨he, hu⟩, hy⟩⟩

theorem mem_listNeighborOut {F : List AlgEntry} {u y : ℕ} {e : AlgEntry} :
    e ∈ listNeighborOut F u y ↔ e ∈ F ∧ y ∈ e.1.2 ∧ u ∉ e.1.2 := by
  simp only [listNeighborOut, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]

theorem listNeighborOut_sublist (F : List AlgEntry) (u y : ℕ) :
    (listNeighborOut F u y).Sublist F :=
  List.filter_sublist

theorem listDegreeOut_eq_length (F : List AlgEntry) (u y : ℕ) :
    listDegreeOut F u y = (listNeighborOut F u y).length :=
  rfl

theorem mem_listNeighborIn {F : List AlgEntry} {u y : ℕ} {e : AlgEntry} :
    e ∈ listNeighborIn F u y ↔ e ∈ F ∧ u ∈ e.1.2 ∧ y ∈ e.1.2 := by
  simp only [listNeighborIn, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]

theorem mem_listRemoveGround {X S : List ℕ} {u : ℕ} :
    u ∈ listRemoveGround X S ↔ u ∈ X ∧ u ∉ S := by
  simp only [listRemoveGround, List.mem_filter, decide_eq_true_eq]

theorem listRemoveGround_sublist (X S : List ℕ) :
    (listRemoveGround X S).Sublist X :=
  List.filter_sublist

theorem mem_listRemoveFamily {F : List AlgEntry} {S : List ℕ} {e : AlgEntry} :
    e ∈ listRemoveFamily F S ↔ e ∈ F ∧ listDisjoint e.1.2 S = true := by
  simp only [listRemoveFamily, List.mem_filter]

theorem listRemoveFamily_sublist (F : List AlgEntry) (S : List ℕ) :
    (listRemoveFamily F S).Sublist F :=
  List.filter_sublist

theorem listMinDegElem_exists_of_ne_nil {X : List ℕ} (hX : X ≠ []) (F : List AlgEntry) :
    ∃ u, listMinDegElem X F = some u ∧ u ∈ X ∧ ∀ v ∈ X, listDegree F u ≤ listDegree F v := by
  have hex : ∃ a ∈ X, ∀ v ∈ X, listDegree F a ≤ listDegree F v := by
    induction X with
    | nil => exact absurd rfl hX
    | cons a t ih =>
      cases t with
      | nil => exact ⟨a, List.mem_cons_self .., fun v hv => by rw [List.mem_singleton.mp hv]⟩
      | cons b t' =>
        obtain ⟨m, hm, hmin⟩ := ih (List.cons_ne_nil b t')
        by_cases h : listDegree F a ≤ listDegree F m
        · refine ⟨a, List.mem_cons_self .., fun v hv => ?_⟩
          rcases List.mem_cons.mp hv with rfl | hvt
          · exact le_rfl
          · exact h.trans (hmin v hvt)
        · refine ⟨m, List.mem_cons_of_mem a hm, fun v hv => ?_⟩
          rcases List.mem_cons.mp hv with rfl | hvt
          · omega
          · exact hmin v hvt
  obtain ⟨a, ha, hmin⟩ := hex
  have hpred : (X.all fun v => decide (listDegree F a ≤ listDegree F v)) = true :=
    List.all_eq_true.mpr fun v hv => decide_eq_true (hmin v hv)
  cases hf : listMinDegElem X F with
  | none =>
    have hnone := List.find?_eq_none.mp hf a ha
    simp [hpred] at hnone
  | some u =>
    refine ⟨u, rfl, List.mem_of_find?_eq_some hf, fun v hv => ?_⟩
    have hfs := List.find?_some hf
    exact of_decide_eq_true (List.all_eq_true.mp hfs v hv)

@[simp] theorem addChosenVal_none (chosen : List AlgEntry) :
    addChosenVal chosen none = none := rfl

theorem addChosenVal_some (chosen : List AlgEntry) (idxs : List ℕ) (wt : ℕ) :
    addChosenVal chosen (some (idxs, wt)) =
      some ((chosen.map fun e => e.1.1) ++ idxs, (chosen.map Prod.snd).sum + wt) := rfl

@[simp] theorem minAlgVal_none_left (v : AlgVal) : minAlgVal none v = v := rfl
@[simp] theorem minAlgVal_none_right (p : List ℕ × ℕ) :
    minAlgVal (some p) none = some p := rfl

theorem minAlgVal_some_some (p₁ p₂ : List ℕ × ℕ) :
    minAlgVal (some p₁) (some p₂) =
      if decide (p₁.2 ≤ p₂.2) then some p₁ else some p₂ := rfl

theorem wmescScheme_isLeaf_of_nil {x : AlgNode} (h : algChildren x = []) :
    wmescScheme.isLeaf x = true := by
  simp [wmescScheme, h]

theorem wmescScheme_isLeaf_of_cons {x : AlgNode} {b : List AlgEntry × AlgNode}
    {bs : List (List AlgEntry × AlgNode)} (h : algChildren x = b :: bs) :
    wmescScheme.isLeaf x = false := by
  simp [wmescScheme, h]

theorem wmescScheme_leaf_of_empty {x : AlgNode} (h : x.1 = []) :
    wmescScheme.leaf x = some ([], 0) := by
  simp [wmescScheme, h]

theorem wmescScheme_leaf_of_ne_nil {x : AlgNode} (h : x.1 ≠ []) :
    wmescScheme.leaf x = none := by
  simp [wmescScheme, h]

theorem wmescScheme_start (x : AlgNode) : wmescScheme.start x = (0, none) := rfl
theorem wmescScheme_finish (x : AlgNode) (a : AlgAcc) : wmescScheme.finish x a = a.2 := rfl

theorem wmescScheme_next_zero {x : AlgNode} {ch : List AlgEntry} {c : AlgNode}
    {bs : List (List AlgEntry × AlgNode)} (h : algChildren x = (ch, c) :: bs) (v : AlgVal) :
    wmescScheme.next x (0, v) = some c := by
  simp [wmescScheme, h]

theorem wmescScheme_next_one_singleton {x : AlgNode} {b : List AlgEntry × AlgNode}
    (h : algChildren x = [b]) (v : AlgVal) :
    wmescScheme.next x (1, v) = none := by
  simp [wmescScheme, h]

theorem wmescScheme_next_one_pair {x : AlgNode} {b₁ : List AlgEntry × AlgNode}
    {ch₂ : List AlgEntry} {c₂ : AlgNode} (h : algChildren x = [b₁, (ch₂, c₂)]) (v : AlgVal) :
    wmescScheme.next x (1, v) = some c₂ := by
  simp [wmescScheme, h]

theorem wmescScheme_next_two (x : AlgNode) (v : AlgVal) :
    wmescScheme.next x (2, v) = none := by
  simp [wmescScheme]

theorem wmescScheme_absorb_zero {x : AlgNode} {ch : List AlgEntry} {c : AlgNode}
    {bs : List (List AlgEntry × AlgNode)} (h : algChildren x = (ch, c) :: bs) (v y : AlgVal) :
    wmescScheme.absorb x (0, v) y = (1, minAlgVal v (addChosenVal ch y)) := by
  simp [wmescScheme, chosenOf, h]

theorem wmescScheme_absorb_one {x : AlgNode} {b₁ : List AlgEntry × AlgNode}
    {ch₂ : List AlgEntry} {c₂ : AlgNode} (h : algChildren x = [b₁, (ch₂, c₂)]) (v y : AlgVal) :
    wmescScheme.absorb x (1, v) y = (2, minAlgVal v (addChosenVal ch₂ y)) := by
  simp [wmescScheme, chosenOf, h]

theorem algChildren_of_empty {x : AlgNode} (h : x.1.isEmpty = true) :
    algChildren x = [] := by
  simp [algChildren, h]

theorem algChildren_of_deg_zero {x : AlgNode} {u : ℕ} (hX : x.1.isEmpty = false)
    (hmin : listMinDegElem x.1 x.2 = some u) (hd : listDegree x.2 u = 0) :
    algChildren x = [] := by
  simp [algChildren, hX, hmin, hd]

theorem algChildren_of_deg_one {x : AlgNode} {u : ℕ} {e : AlgEntry} (hX : x.1.isEmpty = false)
    (hmin : listMinDegElem x.1 x.2 = some u) (hd : listDegree x.2 u = 1)
    (hN : listNeighbor x.2 u = [e]) :
    algChildren x = [([e], (listRemoveGround x.1 e.1.2, listRemoveFamily x.2 e.1.2))] := by
  simp [algChildren, algStep4, hX, hmin, hd, hN]

theorem algChildren_of_step5_none {x : AlgNode} {u : ℕ} (hX : x.1.isEmpty = false)
    (hmin : listMinDegElem x.1 x.2 = some u) (hd0 : listDegree x.2 u ≠ 0)
    (hd1 : listDegree x.2 u ≠ 1)
    (hall0 : ((listPartner x.2 u).all fun y => decide (listDegreeOut x.2 u y = 0)) = true)
    (hfind : ((listNeighbor x.2 u).find? fun e =>
      listSetEq e.1.2 (listPartner x.2 u)) = none) :
    algChildren x = [] := by
  simp only [algChildren, algStep5, hX, Bool.false_eq_true, ↓reduceIte, hmin, Option.elim_some,
    hd0, hd1, decide_false, hall0, hfind, Option.elim_none]

theorem algChildren_of_step5_some {x : AlgNode} {u : ℕ} {e : AlgEntry} (hX : x.1.isEmpty = false)
    (hmin : listMinDegElem x.1 x.2 = some u) (hd0 : listDegree x.2 u ≠ 0)
    (hd1 : listDegree x.2 u ≠ 1)
    (hall0 : ((listPartner x.2 u).all fun y => decide (listDegreeOut x.2 u y = 0)) = true)
    (hfind : ((listNeighbor x.2 u).find? fun e =>
      listSetEq e.1.2 (listPartner x.2 u)) = some e) :
    algChildren x =
      [([e], (listRemoveGround x.1 e.1.2, x.2.filter fun f => decide (u ∉ f.1.2)))] := by
  simp only [algChildren, algStep5, hX, Bool.false_eq_true, ↓reduceIte, hmin, Option.elim_some,
    hd0, hd1, decide_false, hall0, hfind, Option.elim_some]

theorem algChildren_of_deg_two {x : AlgNode} {u : ℕ} {e₁ e₂ : AlgEntry}
    (hX : x.1.isEmpty = false) (hmin : listMinDegElem x.1 x.2 = some u)
    (hall0 : ((listPartner x.2 u).all fun y => decide (listDegreeOut x.2 u y = 0)) = false)
    (hd2 : listDegree x.2 u = 2) (hN : listNeighbor x.2 u = [e₁, e₂]) :
    algChildren x =
      [([e₁], (listRemoveGround x.1 e₁.1.2, listRemoveFamily x.2 e₁.1.2)),
        ([e₂], (listRemoveGround x.1 e₂.1.2, listRemoveFamily x.2 e₂.1.2))] := by
  simp only [algChildren, algStep6Deg2, hX, Bool.false_eq_true, ↓reduceIte, hmin, Option.elim_some,
    hall0, hd2, decide_true, hN, List.head?_cons, List.tail_cons]
  rfl

theorem algChildren_of_step6_3_2_disj {x : AlgNode} {u y : ℕ} {eW' eW : AlgEntry}
    (hX : x.1.isEmpty = false) (hmin : listMinDegElem x.1 x.2 = some u)
    (hd0 : listDegree x.2 u ≠ 0) (hd1 : listDegree x.2 u ≠ 1) (hd2 : listDegree x.2 u ≠ 2)
    (hall0 : ((listPartner x.2 u).all fun y => decide (listDegreeOut x.2 u y = 0)) = false)
    (hfind1 : ((listPartner x.2 u).find? fun y => decide (listDegreeOut x.2 u y = 1)) = some y)
    (hOut : listNeighborOut x.2 u y = [eW'])
    (hfindW : ((listNeighbor x.2 u).find? fun eW => decide (y ∉ eW.1.2)) = some eW)
    (hdisj : listDisjoint eW.1.2 eW'.1.2 = true) :
    algChildren x =
      [([eW', eW], (listRemoveGround x.1 (eW'.1.2 ++ eW.1.2),
          listRemoveFamily x.2 (eW'.1.2 ++ eW.1.2))),
        ([], (x.1, x.2.filter fun f =>
          !listSetEq f.1.2 eW'.1.2 && !listSetEq f.1.2 eW.1.2))] := by
  simp only [algChildren, algStep6_3_2, hX, Bool.false_eq_true, ↓reduceIte, hmin, Option.elim_some,
    hd0, hd1, hd2, decide_false, hall0, hfind1, hOut, List.head?_cons, hfindW, hdisj]

theorem algChildren_of_step6_3_2_overlap {x : AlgNode} {u y : ℕ} {eW' eW : AlgEntry}
    (hX : x.1.isEmpty = false) (hmin : listMinDegElem x.1 x.2 = some u)
    (hd0 : listDegree x.2 u ≠ 0) (hd1 : listDegree x.2 u ≠ 1) (hd2 : listDegree x.2 u ≠ 2)
    (hall0 : ((listPartner x.2 u).all fun y => decide (listDegreeOut x.2 u y = 0)) = false)
    (hfind1 : ((listPartner x.2 u).find? fun y => decide (listDegreeOut x.2 u y = 1)) = some y)
    (hOut : listNeighborOut x.2 u y = [eW'])
    (hfindW : ((listNeighbor x.2 u).find? fun eW => decide (y ∉ eW.1.2)) = some eW)
    (hdisj : listDisjoint eW.1.2 eW'.1.2 = false) :
    algChildren x =
      [([], (x.1, x.2.filter fun f =>
        !listSetEq f.1.2 eW'.1.2 && !listSetEq f.1.2 eW.1.2))] := by
  simp only [algChildren, algStep6_3_2, hX, Bool.false_eq_true, ↓reduceIte, hmin, Option.elim_some,
    hd0, hd1, hd2, decide_false, hall0, hfind1, hOut, List.head?_cons, hfindW, hdisj]

theorem algChildren_of_step6_3_2_all {x : AlgNode} {u y : ℕ} {eW' eW : AlgEntry}
    {tailN : List AlgEntry} (hX : x.1.isEmpty = false)
    (hmin : listMinDegElem x.1 x.2 = some u)
    (hd0 : listDegree x.2 u ≠ 0) (hd1 : listDegree x.2 u ≠ 1) (hd2 : listDegree x.2 u ≠ 2)
    (hall0 : ((listPartner x.2 u).all fun y => decide (listDegreeOut x.2 u y = 0)) = false)
    (hfind1 : ((listPartner x.2 u).find? fun y => decide (listDegreeOut x.2 u y = 1)) = some y)
    (hOut : listNeighborOut x.2 u y = [eW'])
    (hfindW : ((listNeighbor x.2 u).find? fun eW => decide (y ∉ eW.1.2)) = none)
    (hN : listNeighbor x.2 u = eW :: tailN) :
    algChildren x =
      [([eW], (listRemoveGround x.1 eW.1.2, listRemoveFamily x.2 eW.1.2)),
        ([], (x.1, x.2.filter fun f =>
          !listSetEq f.1.2 eW'.1.2 && !listSetEq f.1.2 eW.1.2))] := by
  simp only [algChildren, algStep6_3_2, hX, Bool.false_eq_true, ↓reduceIte, hmin, Option.elim_some,
    hd0, hd1, hd2, decide_false, hall0, hfind1, hOut, List.head?_cons, hfindW, Option.elim_none]
  rw [hN]
  rfl

theorem algChildren_of_step6_3_3 {x : AlgNode} {u y : ℕ} {eZ : AlgEntry}
    {tailZ : List AlgEntry} (hX : x.1.isEmpty = false)
    (hmin : listMinDegElem x.1 x.2 = some u)
    (hd0 : listDegree x.2 u ≠ 0) (hd1 : listDegree x.2 u ≠ 1) (hd2 : listDegree x.2 u ≠ 2)
    (hall0 : ((listPartner x.2 u).all fun y => decide (listDegreeOut x.2 u y = 0)) = false)
    (hfind1 : ((listPartner x.2 u).find? fun y => decide (listDegreeOut x.2 u y = 1)) = none)
    (hmax : ((listPartner x.2 u).find? fun y =>
      (listPartner x.2 u).all fun y' =>
        decide (listDegreeOut x.2 u y' ≤ listDegreeOut x.2 u y)) = some y)
    (hIn : listNeighborIn x.2 u y = eZ :: tailZ) :
    algChildren x =
      [([eZ], (listRemoveGround x.1 eZ.1.2, listRemoveFamily x.2 eZ.1.2)),
        ([], (x.1, x.2.filter fun f => !listSetEq f.1.2 eZ.1.2))] := by
  simp only [algChildren, algStep6_3_3, hX, Bool.false_eq_true, ↓reduceIte, hmin, Option.elim_some,
    hd0, hd1, hd2, decide_false, hall0, hfind1, Option.elim_none, hmax, hIn, List.head?_cons]

theorem length_encAlgAcc (a : AlgAcc) :
    (encAlgAcc a).length = 2 * (encUnary a.1).length + 1 + (encAlgVal a.2).length :=
  length_encPair a

theorem le_wmescFuel_of_le (W : WeightedSetSystem) {N : ℕ}
    (h : N ≤ (W.sets.length + 1) * (1299 ^ W.sets.length / 1000 ^ W.sets.length)) :
    2 * N - 1 ≤ wmescFuel W := by
  unfold wmescFuel
  have h2 : N ≤ (W.sets.length + 1) * (1299 ^ W.sets.length / 1000 ^ W.sets.length + 1) :=
    h.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
  have h3 : 2 * N ≤ 2 * ((W.sets.length + 1) *
      (1299 ^ W.sets.length / 1000 ^ W.sets.length + 1)) := Nat.mul_le_mul_left 2 h2
  rw [← Nat.mul_assoc] at h3
  omega

theorem wmescFuel_succ_le (W : WeightedSetSystem) {L : ℕ} (hL : W.sets.length ≤ L) :
    wmescFuel W + 1 ≤
      (1299 ^ W.sets.length / 1000 ^ W.sets.length + 1) * (2 * (L + 1) + 1) := by
  unfold wmescFuel
  set K := 1299 ^ W.sets.length / 1000 ^ W.sets.length + 1
  have hK1 : 1 ≤ K := Nat.succ_pos _
  have h1 : 2 * (W.sets.length + 1) * K ≤ 2 * (L + 1) * K :=
    Nat.mul_le_mul_right K (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hL 1))
  have h2 : 2 * (L + 1) * K + K = K * (2 * (L + 1) + 1) := by
    calc 2 * (L + 1) * K + K
        = K * (2 * (L + 1)) + K * 1 := by rw [Nat.mul_comm (2 * (L + 1)) K, Nat.mul_one]
      _ = K * (2 * (L + 1) + 1) := (Nat.mul_add K _ 1).symm
  omega

theorem wmescSolve_eq_of_run {W : WeightedSetSystem} {y : AlgVal} (h : wmescRun W = some y) :
    wmescSolve W = y.map Prod.fst := by
  simp [wmescSolve, h]

theorem wmescDecide_eq_of_run {W : WeightedSetSystem} {B : ℕ} {y : AlgVal}
    (h : wmescRun W = some y) :
    wmescDecide (W, B) = y.elim false fun q => decide (q.2 ≤ B) := by
  simp [wmescDecide, h]

end Papers.arxiv_1302_5820
