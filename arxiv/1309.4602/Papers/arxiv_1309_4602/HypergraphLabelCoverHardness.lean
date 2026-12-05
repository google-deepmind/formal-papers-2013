module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bhattacharya, Parinya Chalermsook,
   Kurt Mehlhorn, Adrian Neumann, "New Approximability Results for the Robust k-Median Problem",
   arXiv:1309.4602, https://arxiv.org/abs/1309.4602. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1309_4602.HadamardHypergraph
public import CslibFrontier.Computability.PCP.Encoded.GapTheorem
public import CslibFrontier.Computability.PCP.Encoded.DegreeReduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.RotationMap.Family
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.PCP.Encoded.Amplification.Arithmetic
import CslibFrontier.Computability.PCP.Encoded.Size
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.IrreducibleDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional `r`-Hypergraph Label Cover Hardness (Theorem 3)

This module proves **Theorem 3** (`th:labelcover`) of `arXiv:1309.4602` unconditionally under
standard Lean axioms, combining `Papers.arxiv_1309_4602.HadamardHypergraph` (Appendix A) with
`CslibFrontier`'s Dinur PCP (`Cslib.PCP.Encoded.gapGraph`), arithmetic-expander degree reduction
(`Cslib.PCP.Encoded.Graph.degreeReduce`), and Holenstein parallel repetition
(`Cslib.PCP.TwoProverGame.value_pow_le_of_value_le`).

## Main definitions

* `Papers.arxiv_1309_4602.BaseGameData`, `Papers.arxiv_1309_4602.baseGameDataOfCNF`,
  `Papers.arxiv_1309_4602.baseGameOfCNF`: executable polynomial-time biregular 2-prover
  projection game from any `CNF ℕ` formula via Dinur PCP + degree reduction + diagonal-safe
  incidence repair.
* `Papers.arxiv_1309_4602.hypergraphLabelCoverOfCNF`: the concrete `r`-Hypergraph Label Cover
  instance of Theorem 3 (`th:labelcover`).

## Main results

* `Papers.arxiv_1309_4602.computableInPolyTime_baseGameDataOfCNF`,
  `Papers.arxiv_1309_4602.exists_poly_size_baseGameDataOfCNF`: polynomial-time computability
  and polynomial size bound of the base biregular game.
* `Papers.arxiv_1309_4602.theorem3_hypergraphLabelCover`: **Theorem 3 (`th:labelcover`)** —
  regularity (`|V_j|` equal, uniform vertex degree `r |E| / |V|`), exact completeness `1`, weak
  soundness `≤ 2 ^ (-r)` (`γ = 1`), and explicit `|V|, |E| = N ^ O(r)` and `|L_j|, |C| = 2 ^ O(r)`
  size bounds.
-/

public section

namespace Papers.arxiv_1309_4602

open Finset Cslib Cslib.Logic.PL Cslib.PCP Cslib.PCP.Encoded
open Cslib.PCP.ConstraintGraph.Amplification.Arithmetic
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Section 1: Executable Biregular Base Game from Dinur PCP + Degree Reduction -/

/-- Fixed label type of the concrete arithmetic expander family. -/
abbrev ExpanderLabel : Type := RotationMap.AffinePlaneFamilyLabel (ZMod 257) 257

/-- Degree `1 + 2 * 257 ^ 12` of the degree-reduced expander graph (kept irreducible so elaboration
never evaluates `257 ^ 12`). -/
irreducible_def expanderDeg : ℕ := 1 + 2 * 257 ^ 12

theorem expanderDeg_pos : 0 < expanderDeg := by
  rw [expanderDeg_def]
  positivity

section ExpanderEnum

/-- Concrete enumeration of `ZMod 257` for `RotationMap.arithmeticExpander`. -/
local instance instFinEnumZMod257Local : FinEnum (ZMod 257) :=
  FinEnum.ofEquiv (Fin 257) (ZMod.finEquiv 257).toEquiv.symm

/-- Exhaustive duplicate-free list of arithmetic-expander labels (kept irreducible so elaboration
never enumerates all `2 * 257^12` labels). -/
@[irreducible]
def expanderLabels : List ExpanderLabel := FinEnum.toList ExpanderLabel

private theorem nodup_expanderLabels : expanderLabels.Nodup := by
  unfold expanderLabels
  exact FinEnum.nodup_toList

private theorem mem_expanderLabels (d : ExpanderLabel) : d ∈ expanderLabels := by
  unfold expanderLabels
  exact FinEnum.mem_toList d

end ExpanderEnum

/-- Exhaustive list of all Boolean vectors `Fin n → Bool`. -/
private def allBoolVecs : ∀ n : ℕ, List (Fin n → Bool)
  | 0 => [Fin.elim0]
  | n + 1 => (allBoolVecs n).flatMap fun v => [Fin.cons false v, Fin.cons true v]

private theorem mem_allBoolVecs : ∀ (n : ℕ) (v : Fin n → Bool), v ∈ allBoolVecs n
  | 0, v => by simp [allBoolVecs, Subsingleton.elim v Fin.elim0]
  | n + 1, v => by
    refine List.mem_flatMap.mpr ⟨Fin.tail v, mem_allBoolVecs n (Fin.tail v), ?_⟩
    cases hv0 : v 0 <;> simp [← hv0, Fin.cons_self_tail]

/-- Exhaustive list of all `128` symbols in Dinur's `SelectedAlphabet`. -/
irreducible_def selectedAlphabetList : List SelectedAlphabet :=
  (allBoolVecs 6).flatMap fun w => [(false, w), (true, w)]

private theorem mem_selectedAlphabetList (a : SelectedAlphabet) : a ∈ selectedAlphabetList := by
  rw [selectedAlphabetList_def]
  rcases a with ⟨b, w⟩
  refine List.mem_flatMap.mpr ⟨w, mem_allBoolVecs 6 w, ?_⟩
  cases b <;> simp

/-- Exhaustive list of all `128²` pairs in `SelectedAlphabet × SelectedAlphabet`. -/
irreducible_def selectedPairList : List (SelectedAlphabet × SelectedAlphabet) :=
  selectedAlphabetList.flatMap fun a => selectedAlphabetList.map fun b => (a, b)

private theorem mem_selectedPairList (p : SelectedAlphabet × SelectedAlphabet) :
    p ∈ selectedPairList := by
  rw [selectedPairList_def]
  exact List.mem_flatMap.mpr ⟨p.1, mem_selectedAlphabetList p.1,
    List.mem_map.mpr ⟨p.2, mem_selectedAlphabetList p.2, rfl⟩⟩

/-- First default symbol in `SelectedAlphabet`. -/
def sym0 : SelectedAlphabet := (false, fun _ => false)
/-- Second default symbol in `SelectedAlphabet` (distinct from `sym0`). -/
def sym1 : SelectedAlphabet := (true, fun _ => false)

theorem sym0_ne_sym1 : sym0 ≠ sym1 := fun h => Bool.false_ne_true (congrArg Prod.fst h)

/-- Nonempty Dinur gap graph for `φ : CNF ℕ`: uses `gapGraph φ` when nonempty, and a trivial
1-edge satisfiable graph otherwise (which can only occur when `φ` is satisfiable). -/
@[irreducible]
def nonEmptyGapGraph (φ : CNF ℕ) : Graph (SelectedAlphabet → SelectedAlphabet → Bool) :=
  let g := gapGraph φ
  if g.edges.isEmpty then ⟨1, [⟨0, 0, fun _ _ => true⟩]⟩ else g

theorem edges_pos_nonEmptyGapGraph (φ : CNF ℕ) : 0 < (nonEmptyGapGraph φ).edges.length := by
  unfold nonEmptyGapGraph
  generalize gapGraph φ = g
  dsimp only
  split_ifs with h
  · simp
  · exact List.length_pos_iff_ne_nil.mpr (by simpa [List.isEmpty_iff] using h)

theorem wellFormed_nonEmptyGapGraph (φ : CNF ℕ) : (nonEmptyGapGraph φ).WellFormed := by
  unfold nonEmptyGapGraph
  have hwf := wellFormed_gapGraph φ
  generalize gapGraph φ = g at hwf ⊢
  dsimp only
  split_ifs with h
  · intro e he
    simp only [List.mem_singleton] at he
    subst he
    simp
  · exact hwf

theorem satisfiable_nonEmptyGapGraph_iff (φ : CNF ℕ) :
    ((nonEmptyGapGraph φ).toGraph id).Satisfiable ↔ φ.Satisfiable := by
  unfold nonEmptyGapGraph
  have hsat := satisfiable_gapGraph_iff φ
  generalize gapGraph φ = g at hsat ⊢
  dsimp only
  by_cases h : g.edges.isEmpty = true
  · rw [ite_eq_left h]
    have hempty : g.edges = [] := List.isEmpty_iff.mp h
    have hlen : g.edges.length = 0 := by rw [hempty]; rfl
    have hsat_gap : (g.toGraph id).Satisfiable := by
      refine ⟨fun _ => sym0, fun e => False.elim ?_⟩
      have he := e.2
      omega
    have hsat_triv :
        ((Graph.mk 1 [⟨0, 0, fun (_ _ : SelectedAlphabet) => true⟩]).toGraph id).Satisfiable :=
      ⟨fun _ => sym0, fun e => by
        fin_cases e
        simp [Graph.toGraph, ConstraintGraph.Satisfies]⟩
    exact ⟨fun _ => hsat.mp hsat_gap, fun _ => hsat_triv⟩
  · rw [ite_eq_right h]
    exact hsat

theorem gap_le_unsatVal_nonEmptyGapGraph (φ : CNF ℕ) (hφ : ¬ φ.Satisfiable) :
    gap ≤ ((nonEmptyGapGraph φ).toGraph id).unsatVal := by
  unfold nonEmptyGapGraph
  have hsat := satisfiable_gapGraph_iff φ
  have hgap := gap_le_unsatVal_gapGraph φ hφ
  generalize gapGraph φ = g at hsat hgap ⊢
  dsimp only
  by_cases h : g.edges.isEmpty = true
  · rw [ite_eq_left h]
    have hempty : g.edges = [] := List.isEmpty_iff.mp h
    have hlen : g.edges.length = 0 := by rw [hempty]; rfl
    have hsat_gap : (g.toGraph id).Satisfiable := by
      refine ⟨fun _ => sym0, fun e => False.elim ?_⟩
      have he := e.2
      omega
    exact absurd (hsat.mp hsat_gap) hφ
  · rw [ite_eq_right h]
    exact hgap

/-- Degree-reduced constraint graph obtained from `nonEmptyGapGraph φ` via `arithmeticExpander`. -/
@[irreducible]
def degRedGapGraph (φ : CNF ℕ) :
    Graph (Option (Bool × (SelectedAlphabet → SelectedAlphabet → Bool))) :=
  (nonEmptyGapGraph φ).degreeReduce (fun _ _ => true)
    RotationMap.arithmeticExpanderRotate expanderLabels

/-- Check if an edge constraint (on a self-loop if `isLoop = true`) has a valid witness. -/
@[irreducible]
def hasEdgeWitness (isLoop : Bool)
    (c : Option (Bool × (SelectedAlphabet → SelectedAlphabet → Bool))) : Bool :=
  if isLoop then
    selectedAlphabetList.any fun a => Graph.degreeReduceEval id c a a
  else
    selectedPairList.any fun p => Graph.degreeReduceEval id c p.1 p.2

/-- Diagonal-safe repair of a pair `p : SelectedAlphabet × SelectedAlphabet` for an edge:
when `isLoop = true`, always repairs to a diagonal satisfying pair `(a, a)` so both projections
agree identically on self-loops. -/
@[irreducible]
def repairEdgePair (isLoop : Bool)
    (c : Option (Bool × (SelectedAlphabet → SelectedAlphabet → Bool)))
    (p : SelectedAlphabet × SelectedAlphabet) : SelectedAlphabet × SelectedAlphabet :=
  if isLoop then
    if p.1 == p.2 && Graph.degreeReduceEval id c p.1 p.1 then p
    else
      let a := (selectedAlphabetList.find? fun a => Graph.degreeReduceEval id c a a).getD sym0
      (a, a)
  else
    if Graph.degreeReduceEval id c p.1 p.2 then p
    else (selectedPairList.find? fun q => Graph.degreeReduceEval id c q.1 q.2).getD (sym0, sym0)

/-- Projection type `SelectedAlphabet × SelectedAlphabet → SelectedAlphabet`. -/
abbrev BaseProj : Type := SelectedAlphabet × SelectedAlphabet → SelectedAlphabet

/-- Plain executable representation of the biregular 2-prover projection game for `φ`. -/
@[ext]
structure BaseGameData where
  /-- Number of left vertices `nL`. -/
  nL : ℕ
  /-- Number of right vertices `nR`. -/
  nR : ℕ
  /-- List of incidence edges `(u, v, π)` with `u < nL`, `v < nR`. -/
  edges : List (ℕ × ℕ × BaseProj)

/-- Fixed biregular contradictory game (`nL = 2`, `nR = 2`, `dL = 2`, `dR = 2`, value `1 / 2`). -/
def contraBaseGameData : BaseGameData where
  nL := 2
  nR := 2
  edges := [(0, 0, fun _ => sym0), (0, 1, fun _ => sym0),
            (1, 0, fun _ => sym1), (1, 1, fun _ => sym1)]

/-- Executable reduction `φ ↦ BaseGameData` from `CNF ℕ` to a biregular 2-prover projection game. -/
def baseGameDataOfCNF (φ : CNF ℕ) : BaseGameData :=
  let g := degRedGapGraph φ
  if g.edges.any (fun d => !(hasEdgeWitness (decide (d.src = d.dst)) d.constraint)) then
    contraBaseGameData
  else
    { nL := g.edges.length
      nR := g.vertices
      edges := (List.range g.edges.length).flatMap fun i =>
        let d := g.edges.getD i ⟨0, 0, none⟩
        let isLoop := decide (d.src = d.dst)
        [(i, d.src, fun p => (repairEdgePair isLoop d.constraint p).1),
         (i, d.dst, fun p => (repairEdgePair isLoop d.constraint p).2)] }

/-- Canonical encoding of a projection `BaseProj`. -/
@[expose] noncomputable def encBaseProj : BaseProj ↪ List Bool :=
  encPi (encPair encBool (encPi encBool))

/-- Framed encoding of `BaseGameData` using unary vertex/endpoint counts. -/
noncomputable def encBaseGameData : BaseGameData ↪ List Bool where
  toFun G := encPair encUnary (encPair encUnary
    (encList (encPair encUnary (encPair encUnary encBaseProj))))
    (G.nL, G.nR, G.edges)
  inj' a b h := by
    have h' := (encPair encUnary (encPair encUnary
      (encList (encPair encUnary (encPair encUnary encBaseProj))))).injective h
    cases a; cases b
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl, rfl⟩ := h'
    rfl

theorem encBaseGameData_apply (G : BaseGameData) :
    encBaseGameData G = encPair encUnary (encPair encUnary
      (encList (encPair encUnary (encPair encUnary encBaseProj))))
      (G.nL, G.nR, G.edges) := by rfl

/-- Polynomial-time certificate for `degRedGapGraph`. -/
theorem computableInPolyTime_degRedGapGraph :
    ComputableInPolyTime degRedGapGraph (encCNFOver encNat)
      (Graph.encoding (Graph.encDegreeReduceConstraint encConstraintTable)) := by
  let _ : FinEnum (ZMod 257) := FinEnum.ofEquiv (Fin 257) (ZMod.finEquiv 257).toEquiv.symm
  have hgap : ComputableInPolyTime (fun φ : CNF ℕ => gapGraph φ) (encCNFOver encNat)
      (Graph.encoding encConstraintTable) :=
    isPolyTime_gapGraph ComputableInPolyTime.id'
  have hne : ComputableInPolyTime nonEmptyGapGraph (encCNFOver encNat)
      (Graph.encoding encConstraintTable) := by
    unfold nonEmptyGapGraph
    have his : ComputableInPolyTime (fun φ : CNF ℕ => (gapGraph φ).edges.isEmpty)
        (encCNFOver encNat) encBool := by fun_prop
    exact his.ite (ComputableInPolyTime.const _) hgap
  have hrot := RotationMap.polytime_arithmeticExpanderRotate (encFinEnum ExpanderLabel)
  have hdeg := Graph.isPolyTime_degreeReduce (enc := encConstraintTable (α := SelectedAlphabet))
    (labelEncoding := encFinEnum ExpanderLabel) (fun _ _ => true) expanderLabels
    RotationMap.arithmeticExpanderRotate hrot
  unfold degRedGapGraph
  exact hdeg.comp hne

private def repairProj1 (p : Bool × Option (Bool × (SelectedAlphabet → SelectedAlphabet → Bool))) :
    BaseProj :=
  fun q => (repairEdgePair p.1 p.2 q).1

private def repairProj2 (p : Bool × Option (Bool × (SelectedAlphabet → SelectedAlphabet → Bool))) :
    BaseProj :=
  fun q => (repairEdgePair p.1 p.2 q).2

/-- Polynomial-time certificate for `baseGameDataOfCNF`. -/
theorem computableInPolyTime_baseGameDataOfCNF :
    ComputableInPolyTime baseGameDataOfCNF (encCNFOver encNat) encBaseGameData := by
  let encC := Graph.encDegreeReduceConstraint (enc := encConstraintTable (α := SelectedAlphabet))
  have hbad_edge : ComputableInPolyTime
      (fun d : Edge (Option (Bool × (SelectedAlphabet → SelectedAlphabet → Bool))) =>
        !(hasEdgeWitness (decide (d.src = d.dst)) d.constraint))
      (Edge.encoding encC) encBool := by
    have hfin : ComputableInPolyTime
        (fun p : Bool × Option (Bool × (SelectedAlphabet → SelectedAlphabet → Bool)) =>
          !(hasEdgeWitness p.1 p.2))
        (encPair encBool encC) encBool := .of_finite _
    have hloop : ComputableInPolyTime
        (fun d : Edge (Option (Bool × (SelectedAlphabet → SelectedAlphabet → Bool))) =>
          decide (d.src = d.dst)) (Edge.encoding encC) encBool := by fun_prop
    have hc : ComputableInPolyTime
        (fun d : Edge (Option (Bool × (SelectedAlphabet → SelectedAlphabet → Bool))) =>
          d.constraint) (Edge.encoding encC) encC := by fun_prop
    exact hfin.comp (hloop.prod hc)
  have hany : ComputableInPolyTime
      (fun g : Graph (Option (Bool × (SelectedAlphabet → SelectedAlphabet → Bool))) =>
        g.edges.any fun d => !(hasEdgeWitness (decide (d.src = d.dst)) d.constraint))
      (Graph.encoding encC) encBool := by
    have hedges : ComputableInPolyTime
        (fun g : Graph (Option (Bool × (SelectedAlphabet → SelectedAlphabet → Bool))) => g.edges)
        (Graph.encoding encC) (encList (Edge.encoding encC)) := by fun_prop
    exact ComputableInPolyTime.anyWithInput hedges (hbad_edge.comp (ComputableInPolyTime.snd _ _))
  have hproj1 : ComputableInPolyTime repairProj1 (encPair encBool encC) encBaseProj := .of_finite _
  have hproj2 : ComputableInPolyTime repairProj2 (encPair encBool encC) encBaseProj := .of_finite _
  let encE : (ℕ × ℕ × BaseProj) ↪ List Bool := encPair encUnary (encPair encUnary encBaseProj)
  have hd : ComputableInPolyTime
      (fun p : Graph (Option (Bool × (SelectedAlphabet → SelectedAlphabet → Bool))) × ℕ =>
        p.1.edges.getD p.2 ⟨0, 0, none⟩)
      (encPair (Graph.encoding encC) encUnary) (Edge.encoding encC) := by
    have hedges : ComputableInPolyTime
        (fun p : Graph (Option (Bool × (SelectedAlphabet → SelectedAlphabet → Bool))) × ℕ =>
          p.1.edges) (encPair (Graph.encoding encC) encUnary) (encList (Edge.encoding encC)) := by
      fun_prop
    exact ComputableInPolyTime.listGetDWithInput hedges (ComputableInPolyTime.snd _ _) ⟨0, 0, none⟩
  have hsrc := Edge.isPolyTime_src hd
  have hdst := Edge.isPolyTime_dst hd
  have hcon := Edge.isPolyTime_constraint hd
  have hloop := ComputableInPolyTime.decide_eq' hsrc hdst
  have he1 := (ComputableInPolyTime.snd (Graph.encoding encC) encUnary).prod
    (hsrc.prod (hproj1.comp (hloop.prod hcon)))
  have he2 := (ComputableInPolyTime.snd (Graph.encoding encC) encUnary).prod
    (hdst.prod (hproj2.comp (hloop.prod hcon)))
  have htail := (ComputableInPolyTime.cons (enc := encE)).comp
    (he2.prod (ComputableInPolyTime.const (encIn := encPair (Graph.encoding encC) encUnary)
      (encOut := encList encE) []))
  have hmk_raw := (ComputableInPolyTime.cons (enc := encE)).comp (he1.prod htail)
  have hmkEdge : ComputableInPolyTime
      (fun p : Graph (Option (Bool × (SelectedAlphabet → SelectedAlphabet → Bool))) × ℕ =>
        let d := p.1.edges.getD p.2 ⟨0, 0, none⟩
        let isLoop := decide (d.src = d.dst)
        [(p.2, d.src, fun q => (repairEdgePair isLoop d.constraint q).1),
         (p.2, d.dst, fun q => (repairEdgePair isLoop d.constraint q).2)])
      (encPair (Graph.encoding encC) encUnary) (encList encE) := by
    convert hmk_raw using 1
    funext p
    simp only [Function.comp_apply]
    unfold repairProj1 repairProj2
    rfl
  have hnL : ComputableInPolyTime
      (fun g : Graph (Option (Bool × (SelectedAlphabet → SelectedAlphabet → Bool))) =>
        g.edges.length) (Graph.encoding encC) encUnary := by fun_prop
  have hnR : ComputableInPolyTime
      (fun g : Graph (Option (Bool × (SelectedAlphabet → SelectedAlphabet → Bool))) =>
        g.vertices) (Graph.encoding encC) encUnary := by fun_prop
  have hedges : ComputableInPolyTime
      (fun g : Graph (Option (Bool × (SelectedAlphabet → SelectedAlphabet → Bool))) =>
        (List.range g.edges.length).flatMap fun i =>
          let d := g.edges.getD i ⟨0, 0, none⟩
          let isLoop := decide (d.src = d.dst)
          [(i, d.src, fun q => (repairEdgePair isLoop d.constraint q).1),
           (i, d.dst, fun q => (repairEdgePair isLoop d.constraint q).2)])
      (Graph.encoding encC) (encList encE) :=
    ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hnL) hmkEdge
  have hbuild : ComputableInPolyTime
      (fun g : Graph (Option (Bool × (SelectedAlphabet → SelectedAlphabet → Bool))) =>
        BaseGameData.mk g.edges.length g.vertices
          ((List.range g.edges.length).flatMap fun i =>
            let d := g.edges.getD i ⟨0, 0, none⟩
            let isLoop := decide (d.src = d.dst)
            [(i, d.src, fun q => (repairEdgePair isLoop d.constraint q).1),
             (i, d.dst, fun q => (repairEdgePair isLoop d.constraint q).2)]))
      (Graph.encoding encC) encBaseGameData :=
    (hnL.prod (hnR.prod hedges)).of_enc_eq fun _ => encBaseGameData_apply _
  have hif : ComputableInPolyTime
      (fun g : Graph (Option (Bool × (SelectedAlphabet → SelectedAlphabet → Bool))) =>
        if g.edges.any (fun d => !(hasEdgeWitness (decide (d.src = d.dst)) d.constraint)) then
          contraBaseGameData
        else
          BaseGameData.mk g.edges.length g.vertices
            ((List.range g.edges.length).flatMap fun i =>
              let d := g.edges.getD i ⟨0, 0, none⟩
              let isLoop := decide (d.src = d.dst)
              [(i, d.src, fun q => (repairEdgePair isLoop d.constraint q).1),
               (i, d.dst, fun q => (repairEdgePair isLoop d.constraint q).2)]))
      (Graph.encoding encC) encBaseGameData :=
    hany.ite (ComputableInPolyTime.const contraBaseGameData) hbuild
  have hcomp := hif.comp computableInPolyTime_degRedGapGraph
  convert hcomp using 1
  funext φ
  rfl

/-- Polynomial size bound on `baseGameDataOfCNF φ` derived directly from its polynomial-time
certificate. -/
theorem exists_poly_size_baseGameDataOfCNF :
    ∃ C d : ℕ, 1 ≤ C ∧ ∀ φ : CNF ℕ,
      (baseGameDataOfCNF φ).nL ≤ C * ((encCNFOver encNat φ).length + 1) ^ d ∧
      (baseGameDataOfCNF φ).nR ≤ C * ((encCNFOver encNat φ).length + 1) ^ d ∧
      (baseGameDataOfCNF φ).edges.length ≤ C * ((encCNFOver encNat φ).length + 1) ^ d := by
  obtain ⟨t, s, ht, -, htm⟩ := computableInPolyTime_baseGameDataOfCNF
  obtain ⟨c, d, hbound⟩ := Cslib.polynomiallyBounded_iff_le.mp ht
  refine ⟨max 1 c, d, le_max_left _ _, fun φ => ?_⟩
  have hlen : (encBaseGameData (baseGameDataOfCNF φ)).length ≤
      max 1 c * ((encCNFOver encNat φ).length + 1) ^ d :=
    ((htm.length_le φ).trans (hbound _)).trans (Nat.mul_le_mul_right _ (le_max_right _ _))
  -- Unpack `encBaseGameData` length lower bounds for `nL`, `nR`, and `edges.length`.
  have hlow : (baseGameDataOfCNF φ).nL ≤ (encBaseGameData (baseGameDataOfCNF φ)).length ∧
      (baseGameDataOfCNF φ).nR ≤ (encBaseGameData (baseGameDataOfCNF φ)).length ∧
      (baseGameDataOfCNF φ).edges.length ≤ (encBaseGameData (baseGameDataOfCNF φ)).length := by
    rw [encBaseGameData_apply]
    simp only [encPair_apply, List.length_append, length_frame, encUnary_apply,
      List.length_replicate]
    have hed : (baseGameDataOfCNF φ).edges.length ≤
        (encList (encPair encUnary (encPair encUnary encBaseProj))
          (baseGameDataOfCNF φ).edges).length :=
      length_le_length_encList _ _
    omega
  exact ⟨hlow.1.trans hlen, hlow.2.1.trans hlen, hlow.2.2.trans hlen⟩

/-! ### Section 4: Semantics, Exact Biregularity, Completeness & Soundness of `baseGameOfCNF` -/

private theorem toGraph_src_eq {C α : Type} (G : Graph C) (eval : C → α → α → Bool)
    (i : Fin G.edges.length) : (G.toGraph eval).src i = (G.edges.get i).src := by
  simp [Graph.toGraph]

private theorem toGraph_dst_eq {C α : Type} (G : Graph C) (eval : C → α → α → Bool)
    (i : Fin G.edges.length) : (G.toGraph eval).dst i = (G.edges.get i).dst := by
  simp [Graph.toGraph]

private theorem comap_map_toConstraintGraph_src {V D F α W : Type*}
    (R : RegularConstraintGraph V D α) (f : V → W) (e : F ≃ V × D) (i : F) :
    ((R.toConstraintGraph.map f).comap e).src i = f (e i).1 := rfl

private theorem comap_map_toConstraintGraph_dst {V D F α W : Type*}
    (R : RegularConstraintGraph V D α) (f : V → W) (e : F ≃ V × D) (i : F) :
    ((R.toConstraintGraph.map f).comap e).dst i = f (R.graph.neighbor (e i).1 (e i).2) := rfl

/-- Exact degree regularity of `degRedGapGraph φ`: every vertex `v < g.vertices` has out-degree
and in-degree both equal to `expanderDeg = 1 + 2 * 257 ^ 12`. -/
theorem degRedGapGraph_degrees (φ : CNF ℕ) :
    (degRedGapGraph φ).WellFormed ∧
    0 < (degRedGapGraph φ).vertices ∧
    0 < (degRedGapGraph φ).edges.length ∧
    (∀ v : Fin (degRedGapGraph φ).vertices,
      (Finset.univ.filter fun i : Fin (degRedGapGraph φ).edges.length =>
        ((degRedGapGraph φ).edges.get i).src = v.1).card = expanderDeg) ∧
    (∀ v : Fin (degRedGapGraph φ).vertices,
      (Finset.univ.filter fun i : Fin (degRedGapGraph φ).edges.length =>
        ((degRedGapGraph φ).edges.get i).dst = v.1).card = expanderDeg) := by
  unfold degRedGapGraph
  let g₀ := nonEmptyGapGraph φ
  let g := g₀.degreeReduce (fun _ _ => true) RotationMap.arithmeticExpanderRotate expanderLabels
  have hlabels_nodup : expanderLabels.Nodup := nodup_expanderLabels
  have hlabels_mem : ∀ d : ExpanderLabel, d ∈ expanderLabels := mem_expanderLabels
  have hD_card : Fintype.card ExpanderLabel = 2 * 257 ^ 12 := by
    rw [Fintype.card_eq_nat_card]
    simpa only [Fintype.card_eq_nat_card] using
      RotationMap.card_affinePlaneFamilyLabel (ZMod.finEquiv 257).toEquiv.symm
  have hwf : g.WellFormed :=
    Graph.wellFormed_degreeReduce g₀ (fun _ _ => true) RotationMap.arithmeticExpander
      RotationMap.arithmeticExpanderRotate RotationMap.arithmeticExpanderRotate_eq expanderLabels
  have hpos0 : 0 < g₀.edges.length := edges_pos_nonEmptyGapGraph φ
  have hV_pos : 0 < g.vertices := by
    change 0 < 2 * g₀.edges.length
    omega
  have hE_pos : 0 < g.edges.length := by
    change 0 < (g₀.degreeReduce (fun _ _ => true) RotationMap.arithmeticExpanderRotate
      expanderLabels).edges.length
    rw [Graph.length_edges_degreeReduce]
    positivity
  have htoGraph := Graph.toGraph_degreeReduce g₀ id (fun _ _ => true)
    RotationMap.arithmeticExpander RotationMap.arithmeticExpanderRotate
    RotationMap.arithmeticExpanderRotate_eq expanderLabels hlabels_nodup hlabels_mem
  let enum := g₀.degreeReduceEnumeration (fun _ _ => true) RotationMap.arithmeticExpanderRotate
    expanderLabels hlabels_nodup hlabels_mem
  let R := (g₀.toGraph id).degreeReduce
    (g₀.cloudFamily id (fun _ _ => true) RotationMap.arithmeticExpander)
  have hsrc_eq : ∀ i : Fin g.edges.length,
      (g.edges.get i).src = Graph.halfEdgeNumber ((enum.equiv i).1.1.val, (enum.equiv i).1.2) := by
    intro i
    have h1 := congrArg (fun C : ConstraintGraph ℕ (Fin g.edges.length) SelectedAlphabet => C.src i)
      htoGraph
    rw [toGraph_src_eq, comap_map_toConstraintGraph_src] at h1
    exact h1
  have hdst_eq : ∀ i : Fin g.edges.length,
      (g.edges.get i).dst =
        Graph.halfEdgeNumber
          ((R.graph.neighbor (enum.equiv i).1 (enum.equiv i).2).1.val,
           (R.graph.neighbor (enum.equiv i).1 (enum.equiv i).2).2) := by
    intro i
    have h1 := congrArg (fun C : ConstraintGraph ℕ (Fin g.edges.length) SelectedAlphabet => C.dst i)
      htoGraph
    rw [toGraph_dst_eq, comap_map_toConstraintGraph_dst] at h1
    exact h1
  let eHE : Fin g₀.edges.length × Bool ≃ Fin g.vertices :=
    { toFun := fun p => ⟨Graph.halfEdgeNumber (p.1.val, p.2), Graph.halfEdgeNumber_lt p.1.2⟩
      invFun := fun v =>
        (⟨v.1 / 2, by have hv : v.1 < 2 * g₀.edges.length := v.2; omega⟩, decide (v.1 % 2 = 1))
      left_inv := fun ⟨⟨i, hi⟩, b⟩ => by
        cases b
        · ext <;> simp [Graph.halfEdgeNumber]
        · ext
          · simp [Graph.halfEdgeNumber]; omega
          · simp [Graph.halfEdgeNumber]
      right_inv := fun ⟨v, hv⟩ => by
        ext
        by_cases hmod : v % 2 = 1 <;> simp [Graph.halfEdgeNumber, hmod] <;> omega }
  refine ⟨hwf, hV_pos, hE_pos, ?_, ?_⟩
  · intro v
    let u := eHE.symm v
    have huv : Graph.halfEdgeNumber (u.1.val, u.2) = v.1 :=
      congrArg Fin.val (eHE.apply_symm_apply v)
    have hcard : (Finset.univ.filter fun i : Fin g.edges.length => (g.edges.get i).src = v.1).card =
        Fintype.card (Unit ⊕ ExpanderLabel) := by
      rw [← Fintype.card_subtype]
      refine Fintype.card_congr
        { toFun := fun i => (enum.equiv i.1).2
          invFun := fun tag => ⟨enum.equiv.symm (u, tag), by
            rw [hsrc_eq, enum.equiv.apply_symm_apply]
            exact huv⟩
          left_inv := fun ⟨i, hi⟩ => Subtype.ext (by
            have hs : (g.edges.get i).src = v.1 := hi
            rw [hsrc_eq] at hs
            have h1 : (enum.equiv i).1 = u :=
              Graph.halfEdgeNumber_fin_injective g₀.edges.length (hs.trans huv.symm)
            exact enum.equiv.symm_apply_eq.mpr (Prod.ext h1.symm rfl))
          right_inv := fun tag => by simp }
    rw [hcard, Fintype.card_sum, Fintype.card_unit, hD_card, expanderDeg_def]
  · intro v
    let u := eHE.symm v
    have huv : Graph.halfEdgeNumber (u.1.val, u.2) = v.1 :=
      congrArg Fin.val (eHE.apply_symm_apply v)
    have hcard : (Finset.univ.filter fun i : Fin g.edges.length => (g.edges.get i).dst = v.1).card =
        Fintype.card (Unit ⊕ ExpanderLabel) := by
      rw [← Fintype.card_subtype]
      refine Fintype.card_congr
        { toFun := fun i => (R.graph.rot (enum.equiv i.1)).2
          invFun := fun tag => ⟨enum.equiv.symm (R.graph.rot (u, tag)), by
            rw [hdst_eq, enum.equiv.apply_symm_apply]
            have hnb : R.graph.neighbor (R.graph.rot (u, tag)).1 (R.graph.rot (u, tag)).2 = u := by
              rw [RotationMap.neighbor_def]
              change (R.graph.rot (R.graph.rot (u, tag))).1 = u
              rw [R.graph.rot_rot]
            rw [hnb]
            exact huv⟩
          left_inv := fun ⟨i, hi⟩ => Subtype.ext (by
            have hd : (g.edges.get i).dst = v.1 := hi
            rw [hdst_eq] at hd
            have h1 : (R.graph.rot (enum.equiv i)).1 = u := by
              have := Graph.halfEdgeNumber_fin_injective g₀.edges.length (hd.trans huv.symm)
              simpa [RotationMap.neighbor_def] using this
            have hrot : R.graph.rot (enum.equiv i) = (u, (R.graph.rot (enum.equiv i)).2) :=
              Prod.ext h1 rfl
            have hsym := congrArg R.graph.rot hrot
            rw [R.graph.rot_rot] at hsym
            exact enum.equiv.symm_apply_eq.mpr hsym.symm)
          right_inv := fun tag => by simp [R.graph.rot_rot] }
    rw [hcard, Fintype.card_sum, Fintype.card_unit, hD_card, expanderDeg_def]

/-- Fixed biregular contradictory 2-prover projection game (`nL = nR = dL = dR = 2`, `m = 4`). -/
def contraBaseGame : BiregularProjGame (SelectedAlphabet × SelectedAlphabet) SelectedAlphabet where
  nL := 2
  nR := 2
  dL := 2
  dR := 2
  m := 4
  hnL := by decide
  hnR := by decide
  hm := by decide
  edgeL := fun e => ⟨e.1 / 2, by omega⟩
  edgeR := fun e => ⟨e.1 % 2, by omega⟩
  degL := fun u => by fin_cases u <;> decide
  degR := fun v => by fin_cases v <;> decide
  proj := fun e _ => if e.1 < 2 then sym0 else sym1
  proj_unique := fun e₁ e₂ hL _ => by
    fin_cases e₁ <;> fin_cases e₂ <;> simp_all

/-- Degree-regularity invariant for a degree-reduced constraint graph. -/
private abbrev HasExpanderDegrees
    (g : Graph (Option (Bool × (SelectedAlphabet → SelectedAlphabet → Bool)))) : Prop :=
  g.WellFormed ∧ 0 < g.vertices ∧ 0 < g.edges.length ∧
    (∀ v : Fin g.vertices,
      (Finset.univ.filter fun i : Fin g.edges.length =>
        (g.edges.get i).src = v.1).card = expanderDeg) ∧
    (∀ v : Fin g.vertices,
      (Finset.univ.filter fun i : Fin g.edges.length =>
        (g.edges.get i).dst = v.1).card = expanderDeg)

/-- Incidence biregular 2-prover projection game constructed from a regular constraint graph `g`. -/
private def incidenceBaseGameOf
    (g : Graph (Option (Bool × (SelectedAlphabet → SelectedAlphabet → Bool))))
    (hdeg : HasExpanderDegrees g) :
    BiregularProjGame (SelectedAlphabet × SelectedAlphabet) SelectedAlphabet where
  nL := g.edges.length
  nR := g.vertices
  dL := 2
  dR := 2 * expanderDeg
  m := 2 * g.edges.length
  hnL := hdeg.2.2.1
  hnR := hdeg.2.1
  hm := by have := hdeg.2.2.1; omega
  edgeL := fun e => ⟨e.1 / 2, by omega⟩
  edgeR := fun e =>
    let d := g.edges.get ⟨e.1 / 2, by omega⟩
    if e.1 % 2 = 0 then ⟨d.src, (hdeg.1 d (List.get_mem _ _)).1⟩
    else ⟨d.dst, (hdeg.1 d (List.get_mem _ _)).2⟩
  degL := fun u => by
    have hfilt : (Finset.univ.filter fun e : Fin (2 * g.edges.length) =>
        (⟨e.1 / 2, by omega⟩ : Fin g.edges.length) = u) =
        {⟨2 * u.1, by omega⟩, ⟨2 * u.1 + 1, by omega⟩} := by
      ext ⟨e, he⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hfilt, Finset.card_pair (by
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)]
  degR := fun v => by
    let S0 := Finset.univ.filter fun e : Fin (2 * g.edges.length) =>
      e.1 % 2 = 0 ∧ (g.edges.get ⟨e.1 / 2, by omega⟩).src = v.1
    let S1 := Finset.univ.filter fun e : Fin (2 * g.edges.length) =>
      e.1 % 2 ≠ 0 ∧ (g.edges.get ⟨e.1 / 2, by omega⟩).dst = v.1
    have hunion : (Finset.univ.filter fun e : Fin (2 * g.edges.length) =>
        (if e.1 % 2 = 0 then (⟨(g.edges.get ⟨e.1 / 2, by omega⟩).src,
            (hdeg.1 _ (List.get_mem _ _)).1⟩ : Fin g.vertices)
          else ⟨(g.edges.get ⟨e.1 / 2, by omega⟩).dst,
            (hdeg.1 _ (List.get_mem _ _)).2⟩) = v) = S0 ∪ S1 := by
      ext e
      simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hmod : e.1 % 2 = 0 <;> simp [hmod, Fin.ext_iff]
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]
      intro e h0 h1
      exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h0).2.1
    have hS : ∀ (rem : ℕ) (hrem : rem < 2) (P : Fin g.edges.length → Prop)
        [DecidablePred P],
        (Finset.univ.filter fun e : Fin (2 * g.edges.length) =>
          e.1 % 2 = rem ∧ P ⟨e.1 / 2, by omega⟩).card =
        (Finset.univ.filter P).card := by
      intro rem hrem P _
      refine Finset.card_bij (fun e _ => ⟨e.1 / 2, by omega⟩) ?_ ?_ ?_
      · intro e he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.2⟩
      · intro e₁ h₁ e₂ h₂ heq
        have hm1 := (Finset.mem_filter.mp h₁).2.1
        have hm2 := (Finset.mem_filter.mp h₂).2.1
        have hv : e₁.1 / 2 = e₂.1 / 2 := congrArg Fin.val heq
        exact Fin.ext (by omega)
      · intro i hi
        refine ⟨⟨2 * i.1 + rem, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, ?_⟩
        have hidx : (⟨(2 * i.1 + rem) / 2, by omega⟩ : Fin g.edges.length) = i :=
          Fin.ext (by dsimp only; omega)
        rw [hidx]
        exact (Finset.mem_filter.mp hi).2
    have hS0 : S0.card = expanderDeg :=
      (hS 0 (by omega) (fun i => (g.edges.get i).src = v.1)).trans (hdeg.2.2.2.1 v)
    have hS1 : S1.card = expanderDeg := by
      have hS1_eq : S1 = Finset.univ.filter fun e : Fin (2 * g.edges.length) =>
          e.1 % 2 = 1 ∧ (g.edges.get ⟨e.1 / 2, by omega⟩).dst = v.1 := by
        ext e; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hS1_eq]
      exact (hS 1 (by omega) (fun i => (g.edges.get i).dst = v.1)).trans (hdeg.2.2.2.2 v)
    rw [hunion, Finset.card_union_of_disjoint hdisj, hS0, hS1]
    ring
  proj := fun e p =>
    let d := g.edges.get ⟨e.1 / 2, by omega⟩
    let isLoop := decide (d.src = d.dst)
    if e.1 % 2 = 0 then (repairEdgePair isLoop d.constraint p).1
    else (repairEdgePair isLoop d.constraint p).2
  proj_unique := fun e₁ e₂ hL hR => by
    have hdiv : e₁.1 / 2 = e₂.1 / 2 := congrArg Fin.val hL
    by_cases hm1 : e₁.1 % 2 = 0 <;> by_cases hm2 : e₂.1 % 2 = 0
    · have heq : e₁ = e₂ := Fin.ext (by omega)
      rw [heq]
    · have hidx : (⟨e₁.1 / 2, by omega⟩ : Fin g.edges.length) = ⟨e₂.1 / 2, by omega⟩ :=
        Fin.ext hdiv
      have hloop : (g.edges.get ⟨e₁.1 / 2, by omega⟩).src =
          (g.edges.get ⟨e₁.1 / 2, by omega⟩).dst := by
        have hval := congrArg Fin.val hR
        dsimp only at hval
        rw [ite_eq_left hm1, ite_eq_right hm2, ← hidx] at hval
        exact hval
      funext p
      dsimp only
      rw [ite_eq_left hm1, ite_eq_right hm2, ← hidx, decide_eq_true hloop]
      unfold repairEdgePair
      simp only [↓reduceIte]
      split_ifs with hp
      · have h12 : (p.1 == p.2) = true := (Bool.and_eq_true _ _).mp hp |>.1
        exact beq_iff_eq.mp h12
      · rfl
    · have hidx : (⟨e₁.1 / 2, by omega⟩ : Fin g.edges.length) = ⟨e₂.1 / 2, by omega⟩ :=
        Fin.ext hdiv
      have hloop : (g.edges.get ⟨e₁.1 / 2, by omega⟩).src =
          (g.edges.get ⟨e₁.1 / 2, by omega⟩).dst := by
        have hval := congrArg Fin.val hR
        dsimp only at hval
        rw [ite_eq_right hm1, ite_eq_left hm2, ← hidx] at hval
        exact hval.symm
      funext p
      dsimp only
      rw [ite_eq_right hm1, ite_eq_left hm2, ← hidx, decide_eq_true hloop]
      unfold repairEdgePair
      simp only [↓reduceIte]
      split_ifs with hp
      · have h12 : (p.1 == p.2) = true := (Bool.and_eq_true _ _).mp hp |>.1
        exact (beq_iff_eq.mp h12).symm
      · rfl
    · have heq : e₁ = e₂ := Fin.ext (by omega)
      rw [heq]

/-- Incidence biregular 2-prover projection game constructed from `degRedGapGraph φ`. -/
def incidenceBaseGame (φ : CNF ℕ) :
    BiregularProjGame (SelectedAlphabet × SelectedAlphabet) SelectedAlphabet :=
  incidenceBaseGameOf (degRedGapGraph φ) (degRedGapGraph_degrees φ)

/-- Concrete `BiregularProjGame` built directly from `baseGameDataOfCNF φ`. -/
def baseGameOfCNF (φ : CNF ℕ) :
    BiregularProjGame (SelectedAlphabet × SelectedAlphabet) SelectedAlphabet :=
  if (degRedGapGraph φ).edges.any
      (fun d => !(hasEdgeWitness (decide (d.src = d.dst)) d.constraint)) then
    contraBaseGame
  else
    incidenceBaseGame φ

/-- `baseGameOfCNF φ` always has at least two base edges (`m = 4` or `m = 2 * |E| ≥ 2`). -/
theorem two_le_baseGameOfCNF_m (φ : CNF ℕ) : 2 ≤ (baseGameOfCNF φ).m := by
  unfold baseGameOfCNF
  split_ifs
  · decide
  · have hpos : 0 < (degRedGapGraph φ).edges.length := (degRedGapGraph_degrees φ).2.2.1
    change 2 ≤ 2 * (degRedGapGraph φ).edges.length
    omega

/-- Exact structural correspondence between `baseGameOfCNF φ` and `baseGameDataOfCNF φ`. -/
theorem baseGameDataOfCNF_spec (φ : CNF ℕ) :
    (baseGameDataOfCNF φ).nL = (baseGameOfCNF φ).nL ∧
    (baseGameDataOfCNF φ).nR = (baseGameOfCNF φ).nR ∧
    (baseGameDataOfCNF φ).edges.length = (baseGameOfCNF φ).m ∧
    ∀ e : Fin (baseGameOfCNF φ).m,
      (baseGameDataOfCNF φ).edges.getD e.1 (0, 0, fun _ => sym0) =
        (((baseGameOfCNF φ).edgeL e).1, ((baseGameOfCNF φ).edgeR e).1,
          (baseGameOfCNF φ).proj e) := by
  unfold baseGameDataOfCNF baseGameOfCNF
  dsimp only
  by_cases hbad : (degRedGapGraph φ).edges.any
      (fun d => !(hasEdgeWitness (decide (d.src = d.dst)) d.constraint)) = true
  · rw [ite_eq_left hbad, ite_eq_left hbad]
    refine ⟨rfl, rfl, rfl, fun e => ?_⟩
    fin_cases e <;> rfl
  · rw [ite_eq_right hbad, ite_eq_right hbad]
    refine ⟨rfl, rfl, ?_, ?_⟩
    · simp [incidenceBaseGame, incidenceBaseGameOf, List.length_flatMap, List.map_const',
        List.sum_replicate, Nat.mul_comm]
    · intro e
      have hlen_flat : ∀ (k : ℕ) (f : ℕ → List (ℕ × ℕ × BaseProj)),
          (∀ j, (f j).length = 2) →
          ∀ idx < 2 * k, ((List.range k).flatMap f).getD idx (0, 0, fun _ => sym0) =
            (f (idx / 2)).getD (idx % 2) (0, 0, fun _ => sym0) := by
        intro k f hf
        induction k with
        | zero => intro idx h; omega
        | succ k ih =>
          intro idx hidx
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
          have hpref : ((List.range k).flatMap f).length = 2 * k := by
            rw [List.length_flatMap]
            have hmap : (List.range k).map (fun j => (f j).length) = List.replicate k 2 := by
              refine List.ext_getElem (by simp) fun j hj _ => by simp [hf]
            rw [hmap, List.sum_replicate, smul_eq_mul, Nat.mul_comm]
          by_cases hlt : idx < 2 * k
          · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
            rw [← List.getD_eq_getElem?_getD]
            exact ih idx hlt
          · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hpref]
            have hdiv : idx / 2 = k := by omega
            have hmod : idx - 2 * k = idx % 2 := by omega
            rw [hdiv, hmod, ← List.getD_eq_getElem?_getD]
      have hget := hlen_flat (degRedGapGraph φ).edges.length
        (fun i =>
          let d := (degRedGapGraph φ).edges.getD i ⟨0, 0, none⟩
          let isLoop := decide (d.src = d.dst)
          [(i, d.src, fun p => (repairEdgePair isLoop d.constraint p).1),
           (i, d.dst, fun p => (repairEdgePair isLoop d.constraint p).2)])
        (fun _ => rfl) e.1 e.2
      rw [hget]
      have hd_eq : (degRedGapGraph φ).edges.getD (e.1 / 2) ⟨0, 0, none⟩ =
          (degRedGapGraph φ).edges.get
            ⟨e.1 / 2, by have := e.2; change e.1 < 2 * _ at this; omega⟩ := by
        simp [List.getD_eq_getElem?_getD,
          show e.1 / 2 < (degRedGapGraph φ).edges.length by
            have := e.2; change e.1 < 2 * _ at this; omega]
      rw [hd_eq]
      dsimp only [incidenceBaseGame, incidenceBaseGameOf]
      by_cases hmod : e.1 % 2 = 0
      · simp [hmod]
      · have hmod1 : e.1 % 2 = 1 := by omega
        simp [hmod1]

/-- Completeness of `baseGameOfCNF`: if `φ` is satisfiable, then `baseGameOfCNF φ` is satisfiable.
-/
theorem baseGameOfCNF_completeness (φ : CNF ℕ) (hφ : φ.Satisfiable) :
    (baseGameOfCNF φ).Satisfiable := by
  have hsat0 : ((nonEmptyGapGraph φ).toGraph id).Satisfiable :=
    (satisfiable_nonEmptyGapGraph_iff φ).mpr hφ
  have hsat1 : ((degRedGapGraph φ).toGraph (Graph.degreeReduceEval id)).Satisfiable := by
    rw [degRedGapGraph, Graph.satisfiable_degreeReduce_iff (nonEmptyGapGraph φ) id (fun _ _ => true)
      RotationMap.arithmeticExpander RotationMap.arithmeticExpanderRotate
      RotationMap.arithmeticExpanderRotate_eq expanderLabels nodup_expanderLabels
      mem_expanderLabels]
    exact ((nonEmptyGapGraph φ).toGraph id).satisfiable_degreeReduce
      ((nonEmptyGapGraph φ).cloudFamily id (fun _ _ => true) RotationMap.arithmeticExpander) hsat0
  obtain ⟨σ, hσ⟩ := hsat1
  have hgood : ∀ d ∈ (degRedGapGraph φ).edges,
      hasEdgeWitness (decide (d.src = d.dst)) d.constraint = true := by
    intro d hd
    obtain ⟨i, rfl⟩ := List.get_of_mem hd
    have hi : Graph.degreeReduceEval id ((degRedGapGraph φ).edges.get i).constraint
        (σ ((degRedGapGraph φ).edges.get i).src) (σ ((degRedGapGraph φ).edges.get i).dst) = true :=
      hσ i
    unfold hasEdgeWitness
    split_ifs with hloop
    · have heq : ((degRedGapGraph φ).edges.get i).src = ((degRedGapGraph φ).edges.get i).dst :=
        of_decide_eq_true hloop
      rw [heq] at hi
      exact List.any_eq_true.mpr ⟨σ ((degRedGapGraph φ).edges.get i).dst,
        mem_selectedAlphabetList _, hi⟩
    · exact List.any_eq_true.mpr ⟨(σ ((degRedGapGraph φ).edges.get i).src,
        σ ((degRedGapGraph φ).edges.get i).dst), mem_selectedPairList _, hi⟩
  have hnotbad : (degRedGapGraph φ).edges.any
      (fun d => !(hasEdgeWitness (decide (d.src = d.dst)) d.constraint)) ≠ true := by
    rw [ne_eq, List.any_eq_true]
    rintro ⟨d, hd, hnd⟩
    simp [hgood d hd] at hnd
  rw [baseGameOfCNF, ite_eq_right hnotbad, (incidenceBaseGame φ).satisfiable_iff]
  refine ⟨fun i => (σ ((degRedGapGraph φ).edges.get i).src,
      σ ((degRedGapGraph φ).edges.get i).dst),
    fun v => σ v.1, fun e => ?_⟩
  have hi_lt : e.1 / 2 < (degRedGapGraph φ).edges.length := by
    have := e.2; change e.1 < 2 * _ at this; omega
  have hi : Graph.degreeReduceEval id ((degRedGapGraph φ).edges.get ⟨e.1 / 2, hi_lt⟩).constraint
      (σ ((degRedGapGraph φ).edges.get ⟨e.1 / 2, hi_lt⟩).src)
      (σ ((degRedGapGraph φ).edges.get ⟨e.1 / 2, hi_lt⟩).dst) = true :=
    hσ ⟨e.1 / 2, hi_lt⟩
  have hrep : repairEdgePair
      (decide (((degRedGapGraph φ).edges.get ⟨e.1 / 2, hi_lt⟩).src =
        ((degRedGapGraph φ).edges.get ⟨e.1 / 2, hi_lt⟩).dst))
      ((degRedGapGraph φ).edges.get ⟨e.1 / 2, hi_lt⟩).constraint
      (σ ((degRedGapGraph φ).edges.get ⟨e.1 / 2, hi_lt⟩).src,
        σ ((degRedGapGraph φ).edges.get ⟨e.1 / 2, hi_lt⟩).dst) =
      (σ ((degRedGapGraph φ).edges.get ⟨e.1 / 2, hi_lt⟩).src,
        σ ((degRedGapGraph φ).edges.get ⟨e.1 / 2, hi_lt⟩).dst) := by
    unfold repairEdgePair
    by_cases hloop : decide (((degRedGapGraph φ).edges.get ⟨e.1 / 2, hi_lt⟩).src =
        ((degRedGapGraph φ).edges.get ⟨e.1 / 2, hi_lt⟩).dst) = true
    · rw [ite_eq_left hloop]
      have heq := of_decide_eq_true hloop
      have hcond : ((σ ((degRedGapGraph φ).edges.get ⟨e.1 / 2, hi_lt⟩).src ==
          σ ((degRedGapGraph φ).edges.get ⟨e.1 / 2, hi_lt⟩).dst) &&
          Graph.degreeReduceEval id ((degRedGapGraph φ).edges.get ⟨e.1 / 2, hi_lt⟩).constraint
            (σ ((degRedGapGraph φ).edges.get ⟨e.1 / 2, hi_lt⟩).src)
            (σ ((degRedGapGraph φ).edges.get ⟨e.1 / 2, hi_lt⟩).src)) = true := by
        rw [heq] at hi ⊢
        simp only [beq_self_eq_true, Bool.true_and]
        exact hi
      exact ite_eq_left hcond
    · rw [ite_eq_right hloop]
      exact ite_eq_left hi
  dsimp only [incidenceBaseGame, incidenceBaseGameOf]
  by_cases hmod : e.1 % 2 = 0
  · simp only [hmod, ↓reduceIte, hrep]
  · simp only [hmod, ↓reduceIte, hrep]

private theorem incidenceBaseGameOf_even_eq
    (g : Graph (Option (Bool × (SelectedAlphabet → SelectedAlphabet → Bool))))
    (hdeg : HasExpanderDegrees g) (i : Fin g.edges.length)
    (e : Fin (incidenceBaseGameOf g hdeg).m) (he : e.1 = 2 * i.1)
    (p : SelectedAlphabet × SelectedAlphabet) :
    (incidenceBaseGameOf g hdeg).edgeL e = i ∧
    ((incidenceBaseGameOf g hdeg).edgeR e).1 = (g.edges.get i).src ∧
    (incidenceBaseGameOf g hdeg).proj e p =
      (repairEdgePair (decide ((g.edges.get i).src = (g.edges.get i).dst))
        (g.edges.get i).constraint p).1 := by
  have hidx : (⟨e.1 / 2, by have := i.2; omega⟩ : Fin g.edges.length) = i :=
    Fin.ext (by dsimp only; omega)
  have hmod : e.1 % 2 = 0 := by omega
  refine ⟨hidx, ?_, ?_⟩
  · dsimp only [incidenceBaseGameOf]
    rw [ite_eq_left hmod]
    dsimp only
    rw [hidx]
  · dsimp only [incidenceBaseGameOf]
    rw [ite_eq_left hmod, hidx]

private theorem incidenceBaseGameOf_odd_eq
    (g : Graph (Option (Bool × (SelectedAlphabet → SelectedAlphabet → Bool))))
    (hdeg : HasExpanderDegrees g) (i : Fin g.edges.length)
    (e : Fin (incidenceBaseGameOf g hdeg).m) (he : e.1 = 2 * i.1 + 1)
    (p : SelectedAlphabet × SelectedAlphabet) :
    (incidenceBaseGameOf g hdeg).edgeL e = i ∧
    ((incidenceBaseGameOf g hdeg).edgeR e).1 = (g.edges.get i).dst ∧
    (incidenceBaseGameOf g hdeg).proj e p =
      (repairEdgePair (decide ((g.edges.get i).src = (g.edges.get i).dst))
        (g.edges.get i).constraint p).2 := by
  have hidx : (⟨e.1 / 2, by have := i.2; omega⟩ : Fin g.edges.length) = i :=
    Fin.ext (by dsimp only; omega)
  have hmod : e.1 % 2 ≠ 0 := by omega
  refine ⟨hidx, ?_, ?_⟩
  · dsimp only [incidenceBaseGameOf]
    rw [ite_eq_right hmod]
    dsimp only
    rw [hidx]
  · dsimp only [incidenceBaseGameOf]
    rw [ite_eq_right hmod, hidx]

/-- Numeric lower bound for the degree-reduced Dinur gap constant (`≥ 2 / 2 ^ 217`), proved
symbolically via `257 ≤ 2 ^ 9` without evaluating large powers. -/
private theorem baseGame_soundness_const :
    (2 : ℝ) / (2 ^ 217 : ℝ) ≤
      min 1 ((1 - (1 - 9 / (400 * (257 : ℝ) ^ 16))) * (2 * (257 : ℝ) ^ 12)) /
        (2 * (1 + 2 * (257 : ℝ) ^ 12)) * gap := by
  set a : ℝ := (257 : ℝ) ^ 4
  have ha_pos : (0 : ℝ) < a := by positivity
  have ha_ge1 : (1 : ℝ) ≤ a := one_le_pow₀ (by norm_num)
  have h12 : (257 : ℝ) ^ 12 = a ^ 3 := by dsimp only [a]; rw [← pow_mul]
  have h16 : (257 : ℝ) ^ 16 = a ^ 4 := by dsimp only [a]; rw [← pow_mul]
  have hterm : (1 - (1 - 9 / (400 * (257 : ℝ) ^ 16))) * (2 * (257 : ℝ) ^ 12) = 9 / (200 * a) := by
    rw [h12, h16]
    field_simp [ha_pos.ne']
    ring
  have hle1 : 9 / (200 * a) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  rw [hterm, min_eq_right hle1, h12, gap]
  have hden : 2 * (1 + 2 * a ^ 3) ≤ 6 * a ^ 3 := by
    have ha3 : 1 ≤ a ^ 3 := one_le_pow₀ ha_ge1
    linarith
  have hfrac : 1 / (200 * a ^ 4) ≤ 9 / (200 * a) / (2 * (1 + 2 * a ^ 3)) := by
    have hstep1 : 9 / (200 * a) / (6 * a ^ 3) ≤ 9 / (200 * a) / (2 * (1 + 2 * a ^ 3)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    have hstep2 : 1 / (200 * a ^ 4) ≤ 9 / (200 * a) / (6 * a ^ 3) := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hpos4 : (0 : ℝ) < a ^ 4 := by positivity
      nlinarith
    exact hstep2.trans hstep1
  have ha4_le : a ^ 4 ≤ (2 : ℝ) ^ 144 := by
    rw [← h16]
    calc (257 : ℝ) ^ 16 ≤ ((2 : ℝ) ^ 9) ^ 16 := pow_le_pow_left₀ (by norm_num) (by norm_num) 16
      _ = (2 : ℝ) ^ 144 := by rw [← pow_mul]
  have h200 : 200 * a ^ 4 ≤ (2 : ℝ) ^ 152 := by
    calc 200 * a ^ 4 ≤ (2 : ℝ) ^ 8 * (2 : ℝ) ^ 144 :=
          mul_le_mul (by norm_num) ha4_le (by positivity) (by positivity)
      _ = (2 : ℝ) ^ 152 := by rw [← pow_add]
  have hinv : 1 / (2 : ℝ) ^ 152 ≤ 1 / (200 * a ^ 4) :=
    one_div_le_one_div_of_le (by positivity) h200
  have hmul : (1 / (2 : ℝ) ^ 152) * (1 / (2 : ℝ) ^ 61) ≤
      9 / (200 * a) / (2 * (1 + 2 * a ^ 3)) * (1 / (2 : ℝ) ^ 61) :=
    mul_le_mul_of_nonneg_right (hinv.trans hfrac) (by positivity)
  have hlhs : (2 : ℝ) / (2 ^ 217 : ℝ) ≤ (1 / (2 : ℝ) ^ 152) * (1 / (2 : ℝ) ^ 61) := by
    rw [one_div_mul_one_div, ← pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
    have h213 : (2 : ℝ) * (2 : ℝ) ^ (152 + 61) = (2 : ℝ) ^ 214 := by
      rw [← pow_succ']
    rw [h213]
    calc (2 : ℝ) ^ 214 ≤ (2 : ℝ) ^ 217 :=
          pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 1 * (2 : ℝ) ^ 217 := (one_mul _).symm
  exact hlhs.trans hmul

/-- Abstract strategy-level upper bound on `G.toTwoProverGame.value` keeping `ha`, `hb` typed over
`Fin G.nL` and `Fin G.nR` directly. -/
private theorem value_le_of_forall_strategies {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B]
    (G : BiregularProjGame A B) (c : ℝ)
    (h : ∀ (ha : Fin G.nL → A) (hb : Fin G.nR → B),
      ((Finset.univ.filter fun e : Fin G.m => G.proj e (ha (G.edgeL e)) = hb (G.edgeR e)).card :
        ℝ) / (G.m : ℝ) ≤ c) :
    G.toTwoProverGame.value ≤ c :=
  ciSup_le fun ha => ciSup_le fun hb => by
    rw [G.winProb_toTwoProverGame ha hb]
    exact h ha hb

/-- Soundness of `incidenceBaseGameOf g hdeg` when every edge of `g` has a witness. -/
private theorem incidenceBaseGameOf_value_le
    (g : Graph (Option (Bool × (SelectedAlphabet → SelectedAlphabet → Bool))))
    (hdeg : HasExpanderDegrees g)
    (hrep_sat : ∀ d ∈ g.edges, ∀ p,
      Graph.degreeReduceEval id d.constraint
        (repairEdgePair (decide (d.src = d.dst)) d.constraint p).1
        (repairEdgePair (decide (d.src = d.dst)) d.constraint p).2 = true) :
    (incidenceBaseGameOf g hdeg).toTwoProverGame.value ≤
      1 - (g.toGraph (Graph.degreeReduceEval id)).unsatVal / 2 := by
  refine value_le_of_forall_strategies (incidenceBaseGameOf g hdeg) _ fun ha hb => ?_
  let τ : ℕ → SelectedAlphabet := fun v =>
    if hv : v < (incidenceBaseGameOf g hdeg).nR then hb ⟨v, hv⟩ else sym0
  have hm_eq : (incidenceBaseGameOf g hdeg).m = 2 * g.edges.length := rfl
  set S_sat := Finset.univ.filter fun e : Fin (incidenceBaseGameOf g hdeg).m =>
    (incidenceBaseGameOf g hdeg).proj e (ha ((incidenceBaseGameOf g hdeg).edgeL e)) =
      hb ((incidenceBaseGameOf g hdeg).edgeR e)
  set S_fail := Finset.univ.filter fun e : Fin (incidenceBaseGameOf g hdeg).m =>
    ¬ ((incidenceBaseGameOf g hdeg).proj e (ha ((incidenceBaseGameOf g hdeg).edgeL e)) =
      hb ((incidenceBaseGameOf g hdeg).edgeR e))
  set U_edges := (g.toGraph (Graph.degreeReduceEval id)).unsatEdges τ
  let eOf : Fin g.edges.length → Bool → Fin (incidenceBaseGameOf g hdeg).m := fun i b =>
    ⟨2 * i.1 + b.toNat, by rw [hm_eq]; have := i.2; have := Bool.toNat_le b; omega⟩
  have hviol_le : U_edges.card ≤ S_fail.card := by
    have hex_fail : ∀ i ∈ U_edges, ∃ b : Bool,
        ¬ ((incidenceBaseGameOf g hdeg).proj (eOf i b)
            (ha ((incidenceBaseGameOf g hdeg).edgeL (eOf i b))) =
          hb ((incidenceBaseGameOf g hdeg).edgeR (eOf i b))) := by
      intro i hi
      have hnsat : Graph.degreeReduceEval id (g.edges.get i).constraint
          (τ (g.edges.get i).src) (τ (g.edges.get i).dst) ≠ true := by
        simpa [U_edges, ConstraintGraph.unsatEdges, ConstraintGraph.Satisfies, Graph.toGraph]
          using hi
      by_contra hboth
      push Not at hboth
      have h0 := hboth false
      have h1 := hboth true
      have hev := incidenceBaseGameOf_even_eq g hdeg i (eOf i false) rfl (ha i)
      have hod := incidenceBaseGameOf_odd_eq g hdeg i (eOf i true) rfl (ha i)
      have hτ_eq : ∀ v : Fin (incidenceBaseGameOf g hdeg).nR, hb v = τ v.1 := fun v => by
        dsimp only [τ]
        rw [dite_eq_left v.2]
      have h0' : (repairEdgePair (decide ((g.edges.get i).src = (g.edges.get i).dst))
          (g.edges.get i).constraint (ha i)).1 = τ (g.edges.get i).src :=
        calc _ = (incidenceBaseGameOf g hdeg).proj (eOf i false) (ha i) := hev.2.2.symm
          _ = (incidenceBaseGameOf g hdeg).proj (eOf i false)
                (ha ((incidenceBaseGameOf g hdeg).edgeL (eOf i false))) :=
                congrArg (fun u => (incidenceBaseGameOf g hdeg).proj (eOf i false) (ha u))
                  hev.1.symm
          _ = hb ((incidenceBaseGameOf g hdeg).edgeR (eOf i false)) := h0
          _ = τ ((incidenceBaseGameOf g hdeg).edgeR (eOf i false)).1 :=
                hτ_eq ((incidenceBaseGameOf g hdeg).edgeR (eOf i false))
          _ = τ (g.edges.get i).src := congrArg τ hev.2.1
      have h1' : (repairEdgePair (decide ((g.edges.get i).src = (g.edges.get i).dst))
          (g.edges.get i).constraint (ha i)).2 = τ (g.edges.get i).dst :=
        calc _ = (incidenceBaseGameOf g hdeg).proj (eOf i true) (ha i) := hod.2.2.symm
          _ = (incidenceBaseGameOf g hdeg).proj (eOf i true)
                (ha ((incidenceBaseGameOf g hdeg).edgeL (eOf i true))) :=
                congrArg (fun u => (incidenceBaseGameOf g hdeg).proj (eOf i true) (ha u))
                  hod.1.symm
          _ = hb ((incidenceBaseGameOf g hdeg).edgeR (eOf i true)) := h1
          _ = τ ((incidenceBaseGameOf g hdeg).edgeR (eOf i true)).1 :=
                hτ_eq ((incidenceBaseGameOf g hdeg).edgeR (eOf i true))
          _ = τ (g.edges.get i).dst := congrArg τ hod.2.1
      have hsat := hrep_sat (g.edges.get i) (List.get_mem _ _) (ha i)
      have hcon := congrArg₂
        (Graph.degreeReduceEval id (g.edges.get i).constraint) h0' h1'
      exact hnsat (hcon.symm.trans hsat)
    let pick : (i : Fin g.edges.length) → i ∈ U_edges → Fin (incidenceBaseGameOf g hdeg).m :=
      fun i hi => eOf i (Classical.choose (hex_fail i hi))
    refine Finset.card_le_card_of_injOn
      (fun i => if hi : i ∈ U_edges then pick i hi else ⟨0, (incidenceBaseGameOf g hdeg).hm⟩)
      (fun i hi => by
        have hi' : i ∈ U_edges := Finset.mem_coe.mp hi
        dsimp only
        rw [dite_eq_left hi', Finset.mem_coe]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Classical.choose_spec (hex_fail i hi')⟩)
      (fun i₁ hi₁ i₂ hi₂ heq => by
        have hi₁' : i₁ ∈ U_edges := Finset.mem_coe.mp hi₁
        have hi₂' : i₂ ∈ U_edges := Finset.mem_coe.mp hi₂
        dsimp only at heq
        rw [dite_eq_left hi₁', dite_eq_left hi₂'] at heq
        have hv := congrArg Fin.val heq
        dsimp only [pick, eOf] at hv
        generalize Classical.choose (hex_fail i₁ hi₁') = b₁ at hv
        generalize Classical.choose (hex_fail i₂ hi₂') = b₂ at hv
        exact Fin.ext (by cases b₁ <;> cases b₂ <;> simp at hv <;> omega))
  have htot : S_sat.card + S_fail.card = 2 * g.edges.length := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin, hm_eq]
  have huf : (g.toGraph (Graph.degreeReduceEval id)).unsatVal ≤
      (U_edges.card : ℝ) / (g.edges.length : ℝ) := by
    simpa [U_edges, ConstraintGraph.unsatFrac, Graph.toGraph, Fintype.card_fin] using
      (g.toGraph (Graph.degreeReduceEval id)).unsatVal_le τ
  have hg_pos : (0 : ℝ) < g.edges.length := by exact_mod_cast hdeg.2.2.1
  have htotR : (S_sat.card : ℝ) + (S_fail.card : ℝ) = 2 * (g.edges.length : ℝ) := by
    exact_mod_cast htot
  have hviolR : (U_edges.card : ℝ) ≤ (S_fail.card : ℝ) := by exact_mod_cast hviol_le
  have hmR : ((incidenceBaseGameOf g hdeg).m : ℝ) = 2 * (g.edges.length : ℝ) := by
    exact_mod_cast hm_eq
  rw [hmR]
  have hdiv : (S_sat.card : ℝ) / (2 * (g.edges.length : ℝ)) =
      1 - (S_fail.card : ℝ) / (2 * (g.edges.length : ℝ)) := by
    field_simp [hg_pos.ne']
    linarith
  rw [hdiv]
  have hstep : (g.toGraph (Graph.degreeReduceEval id)).unsatVal / 2 ≤
      (S_fail.card : ℝ) / (2 * (g.edges.length : ℝ)) := by
    calc (g.toGraph (Graph.degreeReduceEval id)).unsatVal / 2
        ≤ ((U_edges.card : ℝ) / (g.edges.length : ℝ)) / 2 :=
          div_le_div_of_nonneg_right huf (by norm_num)
      _ ≤ ((S_fail.card : ℝ) / (g.edges.length : ℝ)) / 2 :=
          div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hviolR hg_pos.le) (by norm_num)
      _ = _ := by ring
  linarith

/-- Soundness of `baseGameOfCNF`: if `φ` is unsatisfiable, then `(baseGameOfCNF φ).toTwoProverGame`
has value at most `1 - 1 / 2 ^ 217`. -/
theorem baseGameOfCNF_soundness (φ : CNF ℕ) (hφ : ¬ φ.Satisfiable) :
    (baseGameOfCNF φ).toTwoProverGame.value ≤ 1 - 1 / (2 ^ 217 : ℝ) := by
  by_cases hbad : (degRedGapGraph φ).edges.any
      (fun d => !(hasEdgeWitness (decide (d.src = d.dst)) d.constraint)) = true
  · rw [baseGameOfCNF, ite_eq_left hbad]
    have hval_half : contraBaseGame.toTwoProverGame.value ≤ 1 / 2 := by
      refine ciSup_le fun ha => ciSup_le fun hb => ?_
      rw [contraBaseGame.winProb_toTwoProverGame ha hb]
      have hcard_le2 : (Finset.univ.filter fun e : Fin contraBaseGame.m =>
          contraBaseGame.proj e (ha (contraBaseGame.edgeL e)) =
            hb (contraBaseGame.edgeR e)).card ≤ 2 := by
        have hpair : ∀ (x y : Fin 4), x.1 < 2 → ¬ y.1 < 2 →
            contraBaseGame.edgeR x = contraBaseGame.edgeR y →
            (({x, y} : Finset (Fin 4)).filter fun e : Fin 4 =>
              contraBaseGame.proj e (ha (contraBaseGame.edgeL e)) =
                hb (contraBaseGame.edgeR e)).card ≤ 1 := by
          intro x y hx hy hR
          refine Finset.card_le_one.mpr fun (a : Fin 4) ha' (b : Fin 4) hb' => ?_
          have ha_mem := Finset.mem_filter.mp ha'
          have hb_mem := Finset.mem_filter.mp hb'
          rcases (by simpa using ha_mem.1 : a = x ∨ a = y) with hax | hay <;>
            rcases (by simpa using hb_mem.1 : b = x ∨ b = y) with hbx | hby
          · exact hax.trans hbx.symm
          · have h1 : sym0 = hb (contraBaseGame.edgeR x) := by
              simpa [contraBaseGame, hax, hx] using ha_mem.2
            have h2 : sym1 = hb (contraBaseGame.edgeR x) := by
              have h2' := hb_mem.2
              rw [hby] at h2'
              rw [← hR] at h2'
              simpa [contraBaseGame, hy] using h2'
            exact absurd (h1.trans h2.symm) sym0_ne_sym1
          · have h1 : sym1 = hb (contraBaseGame.edgeR x) := by
              have h1' := ha_mem.2
              rw [hay] at h1'
              rw [← hR] at h1'
              simpa [contraBaseGame, hy] using h1'
            have h2 : sym0 = hb (contraBaseGame.edgeR x) := by
              simpa [contraBaseGame, hbx, hx] using hb_mem.2
            exact absurd (h2.trans h1.symm) sym0_ne_sym1
          · exact hay.trans hby.symm
        have h02 := hpair 0 2 (by decide) (by decide) rfl
        have h13 := hpair 1 3 (by decide) (by decide) rfl
        have huniv : (Finset.univ : Finset (Fin 4)) = {0, 2} ∪ {1, 3} := by decide
        change (Finset.univ.filter fun e : Fin 4 =>
          contraBaseGame.proj e (ha (contraBaseGame.edgeL e)) =
            hb (contraBaseGame.edgeR e)).card ≤ 2
        rw [huniv, Finset.filter_union]
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add h02 h13)
      have hreal : ((Finset.univ.filter fun e : Fin contraBaseGame.m =>
          contraBaseGame.proj e (ha (contraBaseGame.edgeL e)) =
            hb (contraBaseGame.edgeR e)).card : ℝ) ≤ 2 := by
        exact_mod_cast hcard_le2
      have hm4 : (contraBaseGame.m : ℝ) = 4 := by norm_num [contraBaseGame]
      rw [hm4]
      linarith
    have hpow2 : (1 : ℝ) / (2 ^ 217 : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num)
        (by simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ 217)))
    linarith
  · rw [baseGameOfCNF, ite_eq_right hbad]
    have hunsat0 : gap ≤ ((nonEmptyGapGraph φ).toGraph id).unsatVal :=
      gap_le_unsatVal_nonEmptyGapGraph φ hφ
    have hunsat1 : min 1 ((1 - (1 - 9 / (400 * (257 : ℝ) ^ 16))) * Fintype.card ExpanderLabel) /
        (2 * (1 + Fintype.card ExpanderLabel)) * ((nonEmptyGapGraph φ).toGraph id).unsatVal ≤
        ((degRedGapGraph φ).toGraph (Graph.degreeReduceEval id)).unsatVal := by
      rw [degRedGapGraph]
      exact Graph.le_unsatVal_degreeReduce (nonEmptyGapGraph φ) id (fun _ _ => true)
        RotationMap.arithmeticExpander RotationMap.arithmeticExpanderRotate
        RotationMap.arithmeticExpanderRotate_eq expanderLabels nodup_expanderLabels
        mem_expanderLabels (1 - 9 / (400 * (257 : ℝ) ^ 16))
        RotationMap.spectralExpansion_arithmeticExpander_le
    have hD_card : (Fintype.card ExpanderLabel : ℝ) = 2 * (257 : ℝ) ^ 12 := by
      exact_mod_cast RotationMap.card_affinePlaneFamilyLabel (ZMod.finEquiv 257).toEquiv.symm
    have hconst : (2 : ℝ) / (2 ^ 217 : ℝ) ≤
        min 1 ((1 - (1 - 9 / (400 * (257 : ℝ) ^ 16))) * (Fintype.card ExpanderLabel : ℝ)) /
          (2 * (1 + (Fintype.card ExpanderLabel : ℝ))) * gap := by
      rw [hD_card]
      exact baseGame_soundness_const
    have hcoeff_nonneg : 0 ≤ min 1 ((1 - (1 - 9 / (400 * (257 : ℝ) ^ 16))) *
        (Fintype.card ExpanderLabel : ℝ)) / (2 * (1 + (Fintype.card ExpanderLabel : ℝ))) := by
      apply div_nonneg _ (by positivity)
      refine le_min (by norm_num) ?_
      have hpos : 0 ≤ 1 - (1 - 9 / (400 * (257 : ℝ) ^ 16)) := by
        ring_nf; positivity
      exact mul_nonneg hpos (by positivity)
    have hg_unsat : (2 : ℝ) / (2 ^ 217 : ℝ) ≤
        ((degRedGapGraph φ).toGraph (Graph.degreeReduceEval id)).unsatVal :=
      hconst.trans ((mul_le_mul_of_nonneg_left hunsat0 hcoeff_nonneg).trans hunsat1)
    have hwit : ∀ d ∈ (degRedGapGraph φ).edges,
        hasEdgeWitness (decide (d.src = d.dst)) d.constraint = true := by
      intro d hd
      have hfalse := List.any_eq_false.mp (Bool.eq_false_iff.mpr hbad) d hd
      simpa using hfalse
    have hrep_sat : ∀ d ∈ (degRedGapGraph φ).edges, ∀ p,
        Graph.degreeReduceEval id d.constraint
          (repairEdgePair (decide (d.src = d.dst)) d.constraint p).1
          (repairEdgePair (decide (d.src = d.dst)) d.constraint p).2 = true := by
      intro d hd p
      have hw := hwit d hd
      unfold hasEdgeWitness at hw
      unfold repairEdgePair
      by_cases hloop : decide (d.src = d.dst) = true
      · rw [ite_eq_left hloop] at hw ⊢
        by_cases hok : (p.1 == p.2 && Graph.degreeReduceEval id d.constraint p.1 p.1) = true
        · rw [ite_eq_left hok]
          have h12 := (Bool.and_eq_true _ _).mp hok
          rw [← beq_iff_eq.mp h12.1]
          exact h12.2
        · rw [ite_eq_right hok]
          cases hfind :
              selectedAlphabetList.find? (fun a => Graph.degreeReduceEval id d.constraint a a) with
          | none =>
            obtain ⟨a, ha, hsat⟩ := List.any_eq_true.mp hw
            exact absurd hsat (List.find?_eq_none.mp hfind a ha)
          | some a => simpa using List.find?_some hfind
      · rw [ite_eq_right hloop] at hw ⊢
        by_cases hok : Graph.degreeReduceEval id d.constraint p.1 p.2 = true
        · rw [ite_eq_left hok]
          exact hok
        · rw [ite_eq_right hok]
          cases hfind :
              selectedPairList.find? (fun q => Graph.degreeReduceEval id d.constraint q.1 q.2) with
          | none =>
            obtain ⟨q, hq, hsat⟩ := List.any_eq_true.mp hw
            exact absurd hsat (List.find?_eq_none.mp hfind q hq)
          | some q => simpa using List.find?_some hfind
    have hval_le : (incidenceBaseGame φ).toTwoProverGame.value ≤
        1 - ((degRedGapGraph φ).toGraph (Graph.degreeReduceEval id)).unsatVal / 2 :=
      incidenceBaseGameOf_value_le (degRedGapGraph φ) (degRedGapGraph_degrees φ) hrep_sat
    linarith

/-! ### Section 5: Theorem 3 (`th:labelcover`) — Unconditional `r`-Hypergraph Label Cover -/

/-- The concrete `r`-Hypergraph Label Cover instance constructed from `φ : CNF ℕ` for Theorem 3. -/
@[expose] def hypergraphLabelCoverOfCNF (φ : CNF ℕ) (r : ℕ) : HypergraphLabelCover r :=
  (baseGameOfCNF φ).hadamardHypergraph hadamardBlockMult r

/-- Helper: `r ^ 2 ≤ 4 ^ r` for every `r : ℕ`. -/
private theorem sq_le_four_pow (r : ℕ) : r ^ 2 ≤ 4 ^ r := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    cases r with
    | zero => norm_num
    | succ r =>
      have h1 : (r + 1 + 1) ^ 2 ≤ 4 * (r + 1) ^ 2 := by
        have hdiff : (r + 1 + 1) ^ 2 + (3 * r ^ 2 + 4 * r) = 4 * (r + 1) ^ 2 := by ring
        omega
      calc (r + 1 + 1) ^ 2 ≤ 4 * (r + 1) ^ 2 := h1
        _ ≤ 4 * 4 ^ (r + 1) := Nat.mul_le_mul_left 4 ih
        _ = 4 ^ (r + 1 + 1) := (pow_succ' 4 (r + 1)).symm

/-- Helper: `(1 - 1 / (6000 * 2^651)) ^ (hadamardBlockMult / 21) ≤ 1 / 8`. -/
private theorem holenstein_block_decay :
    (1 - (1 / (2 ^ 217 : ℝ)) ^ 3 / 6000) ^ ((hadamardBlockMult : ℝ) / 21) ≤ 1 / 8 := by
  set x : ℝ := (1 / (2 ^ 217 : ℝ)) ^ 3 / 6000
  have hx_ge : 1 / (2 ^ 664 : ℝ) ≤ x := by
    dsimp only [x]
    rw [one_div_pow, div_div, one_div_le_one_div (by positivity) (by positivity)]
    calc ((2 : ℝ) ^ 217) ^ 3 * 6000
        = (2 : ℝ) ^ 651 * 6000 := by rw [← pow_mul]
      _ ≤ (2 : ℝ) ^ 651 * (2 : ℝ) ^ 13 :=
          mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = (2 : ℝ) ^ 664 := by rw [← pow_add]
  have hx_lt1 : x < 1 := by
    dsimp only [x]
    have h1 : (1 : ℝ) / (2 ^ 217 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ (by norm_num)
    have h2 : ((1 : ℝ) / (2 ^ 217 : ℝ)) ^ 3 ≤ 1 := pow_le_one₀ (by positivity) h1
    linarith
  have h1mx_nonneg : 0 ≤ 1 - x := by linarith
  have hexp_eq : (hadamardBlockMult : ℝ) / 21 = ((3 * 2 ^ 664 : ℕ) : ℝ) := by
    rw [hadamardBlockMult_def]
    set M : ℕ := 2 ^ 664
    push_cast
    ring
  rw [hexp_eq, Real.rpow_natCast]
  have hbase : 1 - x ≤ Real.exp (-x) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-x)
  have hpow : (1 - x) ^ (3 * 2 ^ 664) ≤ Real.exp (-((3 * 2 ^ 664 : ℕ) * x)) := by
    calc (1 - x) ^ (3 * 2 ^ 664)
        ≤ (Real.exp (-x)) ^ (3 * 2 ^ 664) := pow_le_pow_left₀ h1mx_nonneg hbase _
      _ = Real.exp ((3 * 2 ^ 664 : ℕ) * (-x)) := (Real.exp_nat_mul (-x) _).symm
      _ = Real.exp (-((3 * 2 ^ 664 : ℕ) * x)) := by rw [mul_neg]
  have harg : (3 : ℝ) ≤ (3 * 2 ^ 664 : ℕ) * x := by
    set K : ℝ := (2 : ℝ) ^ 664
    have hK_pos : (0 : ℝ) < K := pow_pos (by norm_num) 664
    have hcast : ((3 * 2 ^ 664 : ℕ) : ℝ) = 3 * K := by
      rw [Nat.cast_mul, Nat.cast_pow]; norm_num [K]
    rw [hcast]
    have hmul := mul_le_mul_of_nonneg_left hx_ge (show (0 : ℝ) ≤ 3 * K by positivity)
    calc (3 : ℝ) = 3 * K * (1 / K) := by field_simp [hK_pos.ne']
      _ ≤ 3 * K * x := hmul
  have he3 : (8 : ℝ) ≤ Real.exp 3 := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he1 3
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  calc (1 - x) ^ (3 * 2 ^ 664)
      ≤ Real.exp (-((3 * 2 ^ 664 : ℕ) * x)) := hpow
    _ ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp 3)⁻¹ := Real.exp_neg 3
    _ ≤ 1 / 8 := by rw [one_div]; exact inv_anti₀ (by norm_num) he3

/-- Exact card of `SelectedAlphabet = Bool × (Fin 6 → Bool)` is `128 = 2 ^ 7`. -/
private theorem card_selectedAlphabet : Fintype.card SelectedAlphabet = 128 := by
  simp [SelectedAlphabet]

/-- **Theorem 3 (`th:labelcover`, `main.tex` L207–215)**:
for every `φ : CNF ℕ` and every `r ≥ 2`, `H = hypergraphLabelCoverOfCNF φ r` satisfies:
1. Regularity: all parts `V_j` have equal size and every vertex has uniform positive degree `d₀`
   (automatically equal to `r * |E| / |V|`).
2. Completeness (`φ.Satisfiable`): some labeling strongly satisfies every hyperedge.
3. Soundness (`¬ φ.Satisfiable`): every labeling weakly satisfies at most a `2 ^ (-r)` fraction
   of hyperedges (universal constant `γ = 1`).
4. Size & alphabet bounds: `|L_j| = 128 ^ (3 * L / 2) = 2 ^ (21 * L / 2)` (`≥ 2`),
   `|C| = 128 ^ L = 2 ^ (7 * L)`, `|E| = m₀ ^ L ≥ 2 ^ L`, and `L ≤ 8 * hadamardBlockMult * r`. -/
theorem theorem3_hypergraphLabelCover (φ : CNF ℕ) {r : ℕ} (hr : 2 ≤ r) :
    let H := hypergraphLabelCoverOfCNF φ r
    let G := baseGameOfCNF φ
    let L := hadamardLen hadamardBlockMult r
    let Lh := hadamardHalfLen hadamardBlockMult r
    H.IsRegular (G.dL ^ Lh * G.dR ^ Lh) ∧
    0 < G.dL ^ Lh * G.dR ^ Lh ∧
    0 < Fintype.card H.E ∧
    0 < Fintype.card H.Vertex ∧
    (∀ j : Fin r, Fintype.card (H.L j) = 2 ^ (21 * Lh)) ∧
    Fintype.card H.C = 2 ^ (7 * L) ∧
    Fintype.card H.E = G.m ^ L ∧
    L ≤ 8 * hadamardBlockMult * r ∧
    (φ.Satisfiable → ∃ σ : H.Labeling, H.StronglySatisfiesAll σ) ∧
    (¬ φ.Satisfiable → ∀ σ : H.Labeling, H.weaklySatisfiedFrac σ ≤ (1 / 2 : ℝ) ^ r) := by
  intro H G L Lh
  have hreg : H.IsRegular (G.dL ^ Lh * G.dR ^ Lh) :=
    G.hadamardHypergraph_isRegular hadamardBlockMult hr
  have hdL_pos : 0 < G.dL := by
    unfold G baseGameOfCNF
    split_ifs <;> simp [contraBaseGame, incidenceBaseGame, incidenceBaseGameOf]
  have hdR_pos : 0 < G.dR := by
    unfold G baseGameOfCNF; split_ifs
    · simp [contraBaseGame]
    · simp [incidenceBaseGame, incidenceBaseGameOf, expanderDeg_pos]
  have hdeg_pos : 0 < G.dL ^ Lh * G.dR ^ Lh := by positivity
  have hE_card : Fintype.card H.E = G.m ^ L := G.card_hadamardHypergraph_E hadamardBlockMult r
  have hE_pos : 0 < Fintype.card H.E := by
    rw [hE_card]
    exact Nat.pow_pos G.hm
  have hV_pos : 0 < Fintype.card H.Vertex := by
    have hcard : Fintype.card H.Vertex = ∑ j : Fin r, Fintype.card (H.V j) :=
      Fintype.card_sigma
    rw [hcard]
    let j0 : Fin r := ⟨0, by omega⟩
    have h0 : 0 < Fintype.card (H.V j0) := by
      change 0 < Fintype.card ((G.hadamardHypergraph hadamardBlockMult r).V j0)
      rw [G.card_hadamardHypergraph_V hadamardBlockMult hr j0]
      exact Nat.mul_pos (Nat.pow_pos G.hnL) (Nat.pow_pos G.hnR)
    exact lt_of_lt_of_le h0
      (Finset.single_le_sum (f := fun j : Fin r => Fintype.card (H.V j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j0))
  have hL_card : ∀ j : Fin r, Fintype.card (H.L j) = 2 ^ (21 * Lh) := fun j => by
    change Fintype.card ((G.hadamardHypergraph hadamardBlockMult r).L j) = _
    rw [G.card_hadamardHypergraph_L hadamardBlockMult hr j, Fintype.card_prod,
      card_selectedAlphabet]
    have h128 : (128 : ℕ) = 2 ^ 7 := by norm_num
    rw [h128, ← pow_add, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  have hC_card : Fintype.card H.C = 2 ^ (7 * L) := by
    change Fintype.card ((G.hadamardHypergraph hadamardBlockMult r).C) = _
    rw [G.card_hadamardHypergraph_C hadamardBlockMult r, card_selectedAlphabet,
      show (128 : ℕ) = 2 ^ 7 by norm_num, ← pow_mul]
  have hL_le : L ≤ 8 * hadamardBlockMult * r := hadamardLen_le hadamardBlockMult hr
  refine ⟨hreg, hdeg_pos, hE_pos, hV_pos, hL_card, hC_card, hE_card, hL_le,
    fun hsat => G.hadamardHypergraph_completeness hadamardBlockMult r
      (baseGameOfCNF_completeness φ hsat),
    fun hunsat σ => ?_⟩
  set n := hadamardBlockMult * 2 ^ hadamardBits r
  have hfeige := G.hadamardHypergraph_soundness hadamardBlockMult hr σ
  have hAB_ge2 : 2 ≤ Fintype.card (SelectedAlphabet × SelectedAlphabet) *
      Fintype.card SelectedAlphabet := by
    rw [Fintype.card_prod, card_selectedAlphabet]; norm_num
  have hlog21 : Real.logb 2 (Fintype.card (SelectedAlphabet × SelectedAlphabet) *
      Fintype.card SelectedAlphabet) = 21 := by
    rw [Fintype.card_prod, card_selectedAlphabet]
    have hmul : ((128 * 128 : ℕ) : ℝ) * (128 : ℕ) = (2 : ℝ) ^ (21 : ℕ) := by norm_num
    rw [hmul, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    norm_num
  have hhol := TwoProverGame.value_pow_le_of_value_le (G := G.toTwoProverGame) hAB_ge2
    (baseGameOfCNF_soundness φ hunsat) n
  rw [hlog21] at hhol
  have hn_ge : hadamardBlockMult * r ≤ n :=
    Nat.mul_le_mul_left hadamardBlockMult (by have := r_lt_two_pow_hadamardBits r; omega)
  have hbase_le1 : 1 - (1 / (2 ^ 217 : ℝ)) ^ 3 / 6000 ≤ 1 := by norm_num
  have hbase_pos : 0 < 1 - (1 / (2 ^ 217 : ℝ)) ^ 3 / 6000 := by
    have h1 : (1 : ℝ) / (2 ^ 217 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have h2 : ((1 : ℝ) / (2 ^ 217 : ℝ)) ^ 3 ≤ 1 := pow_le_one₀ (by positivity) h1
    linarith
  have hdecay : (1 - (1 / (2 ^ 217 : ℝ)) ^ 3 / 6000) ^ ((n : ℝ) / 21) ≤ (1 / 8 : ℝ) ^ r := by
    have hexp_ge : ((hadamardBlockMult : ℝ) / 21) * (r : ℝ) ≤ (n : ℝ) / 21 := by
      have hnr : ((hadamardBlockMult * r : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
      rw [Nat.cast_mul] at hnr
      linarith
    calc (1 - (1 / (2 ^ 217 : ℝ)) ^ 3 / 6000) ^ ((n : ℝ) / 21)
        ≤ (1 - (1 / (2 ^ 217 : ℝ)) ^ 3 / 6000) ^ (((hadamardBlockMult : ℝ) / 21) * (r : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le1 hexp_ge
      _ = ((1 - (1 / (2 ^ 217 : ℝ)) ^ 3 / 6000) ^ ((hadamardBlockMult : ℝ) / 21)) ^ (r : ℝ) :=
          Real.rpow_mul hbase_pos.le _ _
      _ = ((1 - (1 / (2 ^ 217 : ℝ)) ^ 3 / 6000) ^ ((hadamardBlockMult : ℝ) / 21)) ^ r :=
          Real.rpow_natCast _ r
      _ ≤ (1 / 8 : ℝ) ^ r := pow_le_pow_left₀ (by positivity) holenstein_block_decay r
  have hsq : (r : ℝ) ^ 2 ≤ (4 : ℝ) ^ r := by exact_mod_cast sq_le_four_pow r
  calc H.weaklySatisfiedFrac σ
      ≤ (r : ℝ) ^ 2 * (G.toTwoProverGame.pow n).value := hfeige
    _ ≤ (r : ℝ) ^ 2 * (1 / 8 : ℝ) ^ r :=
        mul_le_mul_of_nonneg_left (hhol.trans hdecay) (by positivity)
    _ ≤ (4 : ℝ) ^ r * (1 / 8 : ℝ) ^ r := mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = (1 / 2 : ℝ) ^ r := by rw [← mul_pow]; norm_num

/-- Threshold helper for Lemma 9: for every `r ≥ 37`, `r⁷ * (1 / 2)^r < 1`. -/
theorem r_pow_seven_mul_half_pow_lt_one {r : ℕ} (hr : 37 ≤ r) :
    (r : ℝ) ^ 7 * (1 / 2 : ℝ) ^ r < 1 := by
  have hnat : ∀ k ≥ 37, k ^ 7 < 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have hstep : (m + 1) ^ 7 ≤ 2 * m ^ 7 := by
        have h1 : (m + 1) ^ 7 * 1 ≤ 2 * m ^ 7 := by
          -- `37 * (m + 1) ≤ 38 * m`, and `38^7 < 2 * 37^7`.
          have hlin : 37 * (m + 1) ≤ 38 * m := by omega
          have hpow7 : (37 * (m + 1)) ^ 7 ≤ (38 * m) ^ 7 := Nat.pow_le_pow_left hlin 7
          rw [mul_pow, mul_pow] at hpow7
          have hnum : 38 ^ 7 ≤ 2 * 37 ^ 7 := by norm_num
          have h2 : 37 ^ 7 * (m + 1) ^ 7 ≤ 37 ^ 7 * (2 * m ^ 7) := by
            calc 37 ^ 7 * (m + 1) ^ 7 ≤ 38 ^ 7 * m ^ 7 := hpow7
              _ ≤ (2 * 37 ^ 7) * m ^ 7 := Nat.mul_le_mul_right _ hnum
              _ = 37 ^ 7 * (2 * m ^ 7) := by ring
          have h3 := Nat.le_of_mul_le_mul_left h2 (by norm_num : 0 < 37 ^ 7)
          simpa using h3
        simpa using h1
      calc (m + 1) ^ 7 ≤ 2 * m ^ 7 := hstep
        _ < 2 * 2 ^ m := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
        _ = 2 ^ (m + 1) := by rw [pow_succ, Nat.mul_comm]
  have hlt : ((r ^ 7 : ℕ) : ℝ) < ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast hnat r hr
  push_cast at hlt
  rw [one_div, inv_pow, ← div_eq_mul_inv]
  exact (div_lt_one (by positivity)).mpr hlt

end Papers.arxiv_1309_4602
