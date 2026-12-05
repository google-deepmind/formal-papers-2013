module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João F. C. Mota, "Communication-Efficient
   Algorithms For Distributed Optimization", arXiv:1312.0263 (v1), https://arxiv.org/abs/1312.0263.
   Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Network Setup, Variable Classification, and Incidence Decomposition (`arXiv:1312.0263v1`)

Formalization of the graph-theoretic setup, variable classification scheme, oriented node-arc
incidence and color-block Laplacian decompositions, network summation identities, and Steiner-tree
enlargement from João F. C. Mota's thesis *Communication-Efficient Algorithms For Distributed
Optimization* (`arXiv:1312.0263v1`), proved under standard Lean axioms.

## Main declarations

- **Communication network and variable classification (`Sec:ClassificationScheme`)**:
  - `IsWellFormulated` (`Ass:PPWellForm`)
  - `varNodes`, `varSubgraph`,
    `varNeighbors`, `varDegree`
  - `IsConnectedComponent`, `IsGlobalComponent`,
    `IsStarShapedComponent`
  - `IsConnectedVariable`,
    `IsNonConnectedVariable`, `IsGlobalVariable`,
    `IsMixedVariable`, `IsStarShapedVariable`
  - Structural partition, implication, and universal-vertex theorems:
    `isConnectedVariable_or_isNonConnectedVariable`,
    `not_isConnectedVariable_iff_isNonConnectedVariable`,
    `IsGlobalComponent.isConnectedComponent`, `IsGlobalVariable.isConnectedVariable`,
    `IsStarShapedComponent.isConnectedComponent`, `IsStarShapedVariable.isConnectedVariable`,
    `IsGlobalVariable.not_isMixedVariable`, `isGlobalVariable_and_isStarShapedVariable_iff`.
- **Oriented node-arc incidence and color-block decomposition**:
  - `OrientedEdge`, `incidenceMatrix`,
    `incidenceMatrix_transpose_mulVec_apply`,
    `incidenceMatrix_transpose_mulVec_eq_zero_iff`
  - `colorClass`, `colorIncidence`,
    `colorIncidence_transpose_mul_self`,
    `colorIncidence_transpose_mul_of_ne`,
    `colorIncidence_mulVec_injective`,
    `colorIncidence_mulVec_injective_of_connected`,
    `opNorm_sq_toEuclideanLin_colorIncidence`
  - `varColoring`, `varColorClass`,
    `varColorIncidence`,
    `varColorIncidence_transpose_mul_self`,
    `varColorIncidence_transpose_mul_of_ne`,
    `varColorIncidence_mulVec_injective`,
    `opNorm_sq_toEuclideanLin_varColorIncidence`.
- **Appendix network identities and discrepancy counterexample (`lem:AppNetworkIdentities`)**:
  - `sum_neighborFinset_comm` (`Eq:AppNetworkIdentity3`)
  - `two_mul_sum_orientedEdge_eq`,
    `two_mul_sum_orientedEdge_eq_of_symm`
    (repaired forms of `Eq:AppNetworkIdentity1` and `Eq:AppNetworkIdentity2`)
  - `lemmaA1_part_a_counterexample`.
- **Steiner-tree enlargement (`SubSec:DerivationNonConnected`, `Eq:NonConnectedManip`)**:
  - `IsSteinerTree`,
    `exists_isSteinerTree_of_connected`,
    `enlargedVarSubgraph`,
    `enlargedVarSubgraph_connected`
  - `IsEnlargedConsensus`, `enlargedCopy`,
    `enlargedConsensusEquiv`,
    `primalObjective`, `enlargedObjective`,
    `enlargedObjective_enlargedCopy`,
    `image_enlargedObjective_eq_range_primalObjective`,
    `isMinOn_primalObjective_iff_isMinOn_enlargedObjective`,
    `iInf_primalObjective_eq_iInf_enlargedObjective`.

## Source correspondence

- `02-MainMatter/introduction.tex`: Section `Sec:ClassificationScheme`, problem `Eq:IntroProb`.
- `02-MainMatter/globalClass.tex`: Section `Sec:GC:Derivation` (oriented incidence matrix and
  color-block Gram/norm properties).
- `02-MainMatter/partialClass.tex`: Assumption `Ass:PPWellForm`, Section
  `Sec:PartialAlgorithmDerivation` (induced-subgraph color-block incidence), and Subsection
  `SubSec:DerivationNonConnected` / equation `Eq:NonConnectedManip` (Steiner-tree enlargement).
- `03-BackMatter/derivationRelatedWork.tex`: Appendix Lemma `lem:AppNetworkIdentities`
  (`Eq:AppNetworkIdentity1`, `Eq:AppNetworkIdentity2`, `Eq:AppNetworkIdentity3`).

## Formalization notes

In `03-BackMatter/derivationRelatedWork.tex`, Lemma A.1(a) states
`\sum_{(i,j) \in \mathcal{E}} a_{ij}` equals the full vertex-sum without the factor of `2` in
Eqs. (A.1) and (A.2). Because each undirected edge `{i, j}` with `i < j` is visited twice when
summing over all `p`, the LHS must be multiplied by `2`. The repaired statements
`two_mul_sum_orientedEdge_eq` and `two_mul_sum_orientedEdge_eq_of_symm` include this factor `2`,
and `lemmaA1_part_a_counterexample` refutes the unscaled identities on `⊤ : SimpleGraph (Fin 2)`
with `a _ _ = 1`.
-/

@[expose] public section

namespace Papers.arxiv_1312_0263

open Finset Matrix SimpleGraph

/-! ### 1. Communication Network and Variable Classification Scheme -/

section ClassificationScheme

variable {V ι : Type*}

/-- Well-formulatedness of variable dependency sets: every component index `l : ι` belongs to the
dependency set `S p` of at least one network node `p : V`. -/
def IsWellFormulated (S : V → Finset ι) : Prop :=
  ∀ l : ι, ∃ p : V, l ∈ S p

/-- Definitional expansion of `IsWellFormulated`. -/
lemma isWellFormulated_def (S : V → Finset ι) :
    IsWellFormulated S ↔ ∀ l : ι, ∃ p : V, l ∈ S p := Iff.rfl

@[simp, grind =]
lemma isWellFormulated_iff (S : V → Finset ι) :
    IsWellFormulated S ↔ ∀ l : ι, ∃ p : V, l ∈ S p := Iff.rfl

/-- Component `l` is *global* if every node depends on `l`. -/
def IsGlobalComponent (S : V → Finset ι) (l : ι) : Prop :=
  ∀ p : V, l ∈ S p

/-- Definitional expansion of `IsGlobalComponent`. -/
lemma isGlobalComponent_def (S : V → Finset ι) (l : ι) :
    IsGlobalComponent S l ↔ ∀ p : V, l ∈ S p := Iff.rfl

@[simp, grind =]
lemma isGlobalComponent_iff (S : V → Finset ι) (l : ι) :
    IsGlobalComponent S l ↔ ∀ p : V, l ∈ S p := Iff.rfl

/-- The optimization variable is *global* if every component is global. -/
def IsGlobalVariable (S : V → Finset ι) : Prop :=
  ∀ l : ι, IsGlobalComponent S l

/-- Definitional expansion of `IsGlobalVariable`. -/
lemma isGlobalVariable_def (S : V → Finset ι) :
    IsGlobalVariable S ↔ ∀ l : ι, IsGlobalComponent S l := Iff.rfl

@[simp, grind =]
lemma isGlobalVariable_iff (S : V → Finset ι) :
    IsGlobalVariable S ↔ ∀ l : ι, ∀ p : V, l ∈ S p := Iff.rfl

/-- The optimization variable is *mixed* if it has at least one global component and at least one
non-global component. -/
def IsMixedVariable (S : V → Finset ι) : Prop :=
  (∃ l : ι, IsGlobalComponent S l) ∧ (∃ l : ι, ¬ IsGlobalComponent S l)

/-- Definitional expansion of `IsMixedVariable`. -/
lemma isMixedVariable_def (S : V → Finset ι) :
    IsMixedVariable S ↔
      (∃ l : ι, IsGlobalComponent S l) ∧ (∃ l : ι, ¬ IsGlobalComponent S l) := Iff.rfl

@[simp, grind =]
lemma isMixedVariable_iff (S : V → Finset ι) :
    IsMixedVariable S ↔
      (∃ l : ι, ∀ p : V, l ∈ S p) ∧ (∃ l : ι, ∃ p : V, l ∉ S p) := by
  simp [IsMixedVariable]

/-- No global variable is mixed. -/
theorem IsGlobalVariable.not_isMixedVariable {S : V → Finset ι} (hS : IsGlobalVariable S) :
    ¬ IsMixedVariable S := by
  rintro ⟨_, l, hl⟩
  exact hl (hS l)

section InducedObjects

variable [Fintype V]

/-- Vertex subset $\mathcal{V}_l = \{p \in V \mid l \in S_p\}$ induced by variable component `l`. -/
noncomputable def varNodes (S : V → Finset ι) (l : ι) : Finset V := by
  classical
  exact Finset.univ.filter (fun p ↦ l ∈ S p)

/-- Definitional expansion of `varNodes` with decidable index equality. -/
lemma varNodes_def [DecidableEq ι] (S : V → Finset ι) (l : ι) :
    varNodes S l = Finset.univ.filter (fun p ↦ l ∈ S p) := by
  classical
  ext p
  simp [varNodes]

@[simp, grind =]
lemma mem_varNodes {S : V → Finset ι} {l : ι} {p : V} :
    p ∈ varNodes S l ↔ l ∈ S p := by
  classical
  simp [varNodes]

@[simp]
lemma coe_varNodes (S : V → Finset ι) (l : ι) :
    (varNodes S l : Set V) = {p : V | l ∈ S p} := by
  ext p
  simp

/-- Subgraph $\mathcal{G}_l$ of `G` induced by the nodes depending on component `l`. -/
noncomputable def varSubgraph (G : SimpleGraph V) (S : V → Finset ι) (l : ι) :
    SimpleGraph (varNodes S l) :=
  G.induce (varNodes S l : Set V)

/-- Definitional expansion of `varSubgraph`. -/
lemma varSubgraph_def (G : SimpleGraph V) (S : V → Finset ι) (l : ι) :
    varSubgraph G S l = G.induce (varNodes S l : Set V) :=
  rfl

@[simp, grind =]
lemma varSubgraph_adj (G : SimpleGraph V) (S : V → Finset ι) (l : ι)
    (u v : varNodes S l) :
    (varSubgraph G S l).Adj u v ↔ G.Adj u.1 v.1 :=
  Iff.rfl

/-- Decidable adjacency instance for `varSubgraph G S l` inherited from `G`. -/
noncomputable instance instDecidableRelVarSubgraphAdj (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : V → Finset ι) (l : ι) : DecidableRel (varSubgraph G S l).Adj :=
  fun u v ↦ ‹DecidableRel G.Adj› u.1 v.1

/-- Neighbors $\mathcal{N}_p \cap \mathcal{V}_l$ of node `p` in `G` that also depend on `l`. -/
noncomputable def varNeighbors (G : SimpleGraph V) (S : V → Finset ι) (p : V) (l : ι) :
    Finset V := by
  classical
  exact (G.neighborFinset p).filter (fun j ↦ l ∈ S j)

/-- Definitional expansion of `varNeighbors` with decidable adjacency
and index equality. -/
lemma varNeighbors_def (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq ι]
    (S : V → Finset ι) (p : V) (l : ι) :
    varNeighbors G S p l = (G.neighborFinset p).filter (fun j ↦ l ∈ S j) := by
  classical
  ext j
  simp [varNeighbors]

@[simp, grind =]
lemma mem_varNeighbors {G : SimpleGraph V} {S : V → Finset ι} {p j : V} {l : ι} :
    j ∈ varNeighbors G S p l ↔ G.Adj p j ∧ l ∈ S j := by
  classical
  simp [varNeighbors]

/-- `varNeighbors G S p l` equals `G.neighborFinset p ∩ varNodes S l`. -/
lemma varNeighbors_eq_neighborFinset_inter_varNodes (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] (S : V → Finset ι) (p : V) (l : ι) :
    varNeighbors G S p l = G.neighborFinset p ∩ varNodes S l := by
  ext j
  simp

/-- Induced degree $D_{p,l} = |\mathcal{N}_p \cap \mathcal{V}_l|$ of node `p` in $\mathcal{G}_l$. -/
noncomputable def varDegree (G : SimpleGraph V) (S : V → Finset ι) (p : V) (l : ι) : ℕ :=
  (varNeighbors G S p l).card

/-- Definitional expansion of `varDegree`. -/
lemma varDegree_def (G : SimpleGraph V) (S : V → Finset ι) (p : V) (l : ι) :
    varDegree G S p l = (varNeighbors G S p l).card :=
  rfl

/-- The degree of `p : varNodes S l` inside the induced subgraph `varSubgraph G S l` equals
`varDegree G S p.1 l`. -/
lemma degree_varSubgraph_eq_varDegree (G : SimpleGraph V) (S : V → Finset ι) (l : ι)
    (p : varNodes S l) [Fintype ((varSubgraph G S l).neighborSet p)] :
    (varSubgraph G S l).degree p = varDegree G S p.1 l := by
  rw [varDegree_def, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun q _ ↦ q.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · intro q hq
    rw [SimpleGraph.mem_neighborFinset, varSubgraph_adj] at hq
    exact mem_varNeighbors.mpr ⟨hq, mem_varNodes.mp q.2⟩
  · intro j hj
    rw [mem_varNeighbors] at hj
    exact ⟨⟨j, mem_varNodes.mpr hj.2⟩,
      (SimpleGraph.mem_neighborFinset _ _ _).mpr hj.1, rfl⟩

lemma varDegree_pos_iff {G : SimpleGraph V} {S : V → Finset ι} {p : V} {l : ι} :
    0 < varDegree G S p l ↔ ∃ j : V, G.Adj p j ∧ l ∈ S j := by
  rw [varDegree_def, Finset.card_pos]
  simp [Finset.Nonempty]

end InducedObjects

section ComponentAndVariableClassification

variable [Fintype V]

/-- Component `l` is *connected* if its induced subgraph `varSubgraph G S l` is connected. -/
def IsConnectedComponent (G : SimpleGraph V) (S : V → Finset ι) (l : ι) : Prop :=
  (varSubgraph G S l).Connected

/-- Definitional expansion of `IsConnectedComponent`. -/
lemma isConnectedComponent_def (G : SimpleGraph V) (S : V → Finset ι) (l : ι) :
    IsConnectedComponent G S l ↔ (varSubgraph G S l).Connected := Iff.rfl

@[simp, grind =]
lemma isConnectedComponent_iff (G : SimpleGraph V) (S : V → Finset ι) (l : ι) :
    IsConnectedComponent G S l ↔ (varSubgraph G S l).Connected := Iff.rfl

/-- Component `l` is *star-shaped* if `varNodes S l` contains a vertex adjacent in `G` to all
other vertices of `varNodes S l`. -/
def IsStarShapedComponent (G : SimpleGraph V) (S : V → Finset ι) (l : ι) : Prop :=
  ∃ c ∈ varNodes S l, ∀ v ∈ varNodes S l, v ≠ c → G.Adj c v

/-- Definitional expansion of `IsStarShapedComponent`. -/
lemma isStarShapedComponent_def (G : SimpleGraph V) (S : V → Finset ι) (l : ι) :
    IsStarShapedComponent G S l ↔
      ∃ c ∈ varNodes S l, ∀ v ∈ varNodes S l, v ≠ c → G.Adj c v := Iff.rfl

@[simp, grind =]
lemma isStarShapedComponent_iff (G : SimpleGraph V) (S : V → Finset ι) (l : ι) :
    IsStarShapedComponent G S l ↔
      ∃ c : V, l ∈ S c ∧ ∀ v : V, l ∈ S v → v ≠ c → G.Adj c v := by
  simp [IsStarShapedComponent]

/-- Connected components induce nonempty vertex sets. -/
lemma IsConnectedComponent.nonempty_varNodes {G : SimpleGraph V} {S : V → Finset ι} {l : ι}
    (h : IsConnectedComponent G S l) : (varNodes S l).Nonempty := by
  obtain ⟨⟨v, hv⟩⟩ := h.nonempty
  exact ⟨v, hv⟩

/-- When `G` is connected, every global component is connected. -/
theorem IsGlobalComponent.isConnectedComponent {G : SimpleGraph V} (hG : G.Connected)
    {S : V → Finset ι} {l : ι} (hl : IsGlobalComponent S l) :
    IsConnectedComponent G S l := by
  let iso : varSubgraph G S l ≃g G :=
    { toFun := Subtype.val
      invFun := fun p ↦ ⟨p, mem_varNodes.mpr (hl p)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact iso.connected_iff.mpr hG

/-- Every star-shaped component is connected. -/
theorem IsStarShapedComponent.isConnectedComponent {G : SimpleGraph V} {S : V → Finset ι} {l : ι}
    (hl : IsStarShapedComponent G S l) : IsConnectedComponent G S l := by
  obtain ⟨c, hc, hstar⟩ := hl
  rw [isConnectedComponent_def]
  refine SimpleGraph.Connected.of_isUniversal (v := ⟨c, hc⟩) ?_
  intro ⟨v, hv⟩ hne
  exact hstar v hv (fun h ↦ hne (Subtype.ext h).symm)

/-- The optimization variable is *connected* if every component induces a connected subgraph. -/
def IsConnectedVariable (G : SimpleGraph V) (S : V → Finset ι) : Prop :=
  ∀ l : ι, IsConnectedComponent G S l

/-- Definitional expansion of `IsConnectedVariable`. -/
lemma isConnectedVariable_def (G : SimpleGraph V) (S : V → Finset ι) :
    IsConnectedVariable G S ↔ ∀ l : ι, IsConnectedComponent G S l := Iff.rfl

@[simp, grind =]
lemma isConnectedVariable_iff (G : SimpleGraph V) (S : V → Finset ι) :
    IsConnectedVariable G S ↔ ∀ l : ι, (varSubgraph G S l).Connected := Iff.rfl

/-- The optimization variable is *non-connected* if it is not connected. -/
def IsNonConnectedVariable (G : SimpleGraph V) (S : V → Finset ι) : Prop :=
  ¬ IsConnectedVariable G S

/-- Definitional expansion of `IsNonConnectedVariable`. -/
lemma isNonConnectedVariable_def (G : SimpleGraph V) (S : V → Finset ι) :
    IsNonConnectedVariable G S ↔ ¬ IsConnectedVariable G S := Iff.rfl

@[simp, grind =]
lemma isNonConnectedVariable_iff (G : SimpleGraph V) (S : V → Finset ι) :
    IsNonConnectedVariable G S ↔ ∃ l : ι, ¬ (varSubgraph G S l).Connected := by
  simp [IsNonConnectedVariable]

/-- The optimization variable is *star-shaped* if every component is star-shaped. -/
def IsStarShapedVariable (G : SimpleGraph V) (S : V → Finset ι) : Prop :=
  ∀ l : ι, IsStarShapedComponent G S l

/-- Definitional expansion of `IsStarShapedVariable`. -/
lemma isStarShapedVariable_def (G : SimpleGraph V) (S : V → Finset ι) :
    IsStarShapedVariable G S ↔ ∀ l : ι, IsStarShapedComponent G S l := Iff.rfl

@[simp, grind =]
lemma isStarShapedVariable_iff (G : SimpleGraph V) (S : V → Finset ι) :
    IsStarShapedVariable G S ↔
      ∀ l : ι, ∃ c : V, l ∈ S c ∧ ∀ v : V, l ∈ S v → v ≠ c → G.Adj c v := by
  simp [IsStarShapedVariable]

/-- Connected and non-connected variables partition all variable instances. -/
theorem isConnectedVariable_or_isNonConnectedVariable (G : SimpleGraph V) (S : V → Finset ι) :
    IsConnectedVariable G S ∨ IsNonConnectedVariable G S :=
  em (IsConnectedVariable G S)

/-- Characterization of `IsNonConnectedVariable` as the negation of `IsConnectedVariable`. -/
theorem not_isConnectedVariable_iff_isNonConnectedVariable (G : SimpleGraph V)
    (S : V → Finset ι) :
    ¬ IsConnectedVariable G S ↔ IsNonConnectedVariable G S :=
  Iff.rfl

/-- Every connected variable satisfies well-formulatedness. -/
theorem IsConnectedVariable.isWellFormulated {G : SimpleGraph V} {S : V → Finset ι}
    (h : IsConnectedVariable G S) : IsWellFormulated S := fun l ↦ by
  obtain ⟨p, hp⟩ := (h l).nonempty_varNodes
  exact ⟨p, mem_varNodes.mp hp⟩

/-- On a connected communication network, every global variable is connected. -/
theorem IsGlobalVariable.isConnectedVariable {G : SimpleGraph V} (hG : G.Connected)
    {S : V → Finset ι} (hS : IsGlobalVariable S) : IsConnectedVariable G S :=
  fun l ↦ (hS l).isConnectedComponent hG

/-- Every star-shaped variable is connected. -/
theorem IsStarShapedVariable.isConnectedVariable {G : SimpleGraph V} {S : V → Finset ι}
    (hS : IsStarShapedVariable G S) : IsConnectedVariable G S :=
  fun l ↦ (hS l).isConnectedComponent

/-- Provided `ι` is nonempty, a variable is simultaneously global and star-shaped if and only if
it is global and the communication network `G` possesses a universal vertex. -/
theorem isGlobalVariable_and_isStarShapedVariable_iff [Nonempty ι]
    (G : SimpleGraph V) (S : V → Finset ι) :
    IsGlobalVariable S ∧ IsStarShapedVariable G S ↔
      IsGlobalVariable S ∧ ∃ c : V, ∀ v : V, v ≠ c → G.Adj c v := by
  constructor
  · rintro ⟨hglob, hstar⟩
    refine ⟨hglob, ?_⟩
    obtain ⟨l₀⟩ := ‹Nonempty ι›
    obtain ⟨c, _, hcenter⟩ := hstar l₀
    exact ⟨c, fun v hv ↦ hcenter v (mem_varNodes.mpr (hglob l₀ v)) hv⟩
  · rintro ⟨hglob, c, hc⟩
    refine ⟨hglob, fun l ↦ ⟨c, mem_varNodes.mpr (hglob l c), fun v _ hv ↦ hc v hv⟩⟩

end ComponentAndVariableClassification

end ClassificationScheme

/-! ### 2. Oriented Node-Arc Incidence Matrix and Color-Block Decomposition -/

section IncidenceAndColorBlocks

/-- Oriented edges of a simple graph `G` under a linear vertex order, adopting the convention
`(i, j)` with `i < j`. -/
abbrev OrientedEdge {V : Type*} [LinearOrder V] (G : SimpleGraph V) : Type _ :=
  { e : V × V // e.1 < e.2 ∧ G.Adj e.1 e.2 }

/-- Strict order between endpoints of an oriented edge. -/
lemma OrientedEdge.lt {V : Type*} [LinearOrder V] {G : SimpleGraph V} (e : OrientedEdge G) :
    e.1.1 < e.1.2 := e.2.1

/-- Adjacency of endpoints of an oriented edge. -/
lemma OrientedEdge.adj {V : Type*} [LinearOrder V] {G : SimpleGraph V} (e : OrientedEdge G) :
    G.Adj e.1.1 e.1.2 := e.2.2

/-- Endpoints of an oriented edge are distinct. -/
lemma OrientedEdge.ne {V : Type*} [LinearOrder V] {G : SimpleGraph V} (e : OrientedEdge G) :
    e.1.1 ≠ e.1.2 := ne_of_lt e.lt

section IncidenceMatrix

variable {V : Type*}

/-- Oriented node-arc incidence matrix $B \in \mathbb{R}^{V \times \mathcal{E}}$ of `G`, having
`1` at `e.1.1`, `-1` at `e.1.2`, and `0` elsewhere for each `e : OrientedEdge G`. -/
def incidenceMatrix [LinearOrder V] (G : SimpleGraph V) :
    Matrix V (OrientedEdge G) ℝ :=
  Matrix.of fun i e ↦ if i = e.1.1 then 1 else if i = e.1.2 then -1 else 0

/-- Definitional expansion of `incidenceMatrix`. -/
lemma incidenceMatrix_def [LinearOrder V] (G : SimpleGraph V) :
    incidenceMatrix G =
      Matrix.of fun i e ↦ if i = e.1.1 then 1 else if i = e.1.2 then -1 else 0 := rfl

@[simp, grind =]
lemma incidenceMatrix_apply [LinearOrder V] (G : SimpleGraph V) (i : V) (e : OrientedEdge G) :
    incidenceMatrix G i e = if i = e.1.1 then 1 else if i = e.1.2 then -1 else 0 := rfl

/-- Value of `incidenceMatrix G` at the tail vertex `e.1.1` of edge `e`. -/
lemma incidenceMatrix_apply_fst [LinearOrder V] (G : SimpleGraph V) (e : OrientedEdge G) :
    incidenceMatrix G e.1.1 e = 1 := by simp

/-- Value of `incidenceMatrix G` at the head vertex `e.1.2` of edge `e`. -/
lemma incidenceMatrix_apply_snd [LinearOrder V] (G : SimpleGraph V) (e : OrientedEdge G) :
    incidenceMatrix G e.1.2 e = -1 := by simp [e.ne.symm]

/-- Value of `incidenceMatrix G` at a vertex non-incident to edge `e`. -/
lemma incidenceMatrix_apply_of_ne [LinearOrder V] (G : SimpleGraph V) {i : V}
    {e : OrientedEdge G} (h₁ : i ≠ e.1.1) (h₂ : i ≠ e.1.2) :
    incidenceMatrix G i e = 0 := by simp [h₁, h₂]

/-- Multiplying a vertex vector `x` on the left by `(incidenceMatrix G)ᵀ` evaluates the edge
differences `x e.1.1 - x e.1.2`. -/
theorem incidenceMatrix_transpose_mulVec_apply [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (x : V → ℝ) (e : OrientedEdge G) :
    ((incidenceMatrix G)ᵀ *ᵥ x) e = x e.1.1 - x e.1.2 := by
  simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, incidenceMatrix_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e.1.1),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨e.ne.symm, Finset.mem_univ e.1.2⟩)]
  have hzero : ∀ i ∈ (Finset.univ.erase e.1.1).erase e.1.2,
      (if i = e.1.1 then (1 : ℝ) else if i = e.1.2 then -1 else 0) * x i = 0 := by
    intro i hi
    simp [(Finset.mem_erase.mp hi).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1]
  rw [Finset.sum_eq_zero hzero]
  simp [e.ne.symm]
  ring

/-- On a connected communication network, `(incidenceMatrix G)ᵀ *ᵥ x = 0` holds if and only if
`x` is constant across all vertices. -/
theorem incidenceMatrix_transpose_mulVec_eq_zero_iff [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} (hG : G.Connected) (x : V → ℝ) :
    (incidenceMatrix G)ᵀ *ᵥ x = 0 ↔ ∀ i j : V, x i = x j := by
  constructor
  · intro hx
    have hadj : ∀ u v : V, G.Adj u v → x u = x v := fun u v huv ↦ by
      rcases lt_or_gt_of_ne huv.ne with hlt | hlt
      · have he := congrFun hx ⟨(u, v), hlt, huv⟩
        rw [Pi.zero_apply, incidenceMatrix_transpose_mulVec_apply] at he
        exact sub_eq_zero.mp he
      · have he := congrFun hx ⟨(v, u), hlt, huv.symm⟩
        rw [Pi.zero_apply, incidenceMatrix_transpose_mulVec_apply] at he
        exact (sub_eq_zero.mp he).symm
    intro i j
    obtain ⟨w⟩ := hG i j
    induction w with
    | nil => rfl
    | cons hA _ ih => exact (hadj _ _ hA).trans ih
  · intro hconst
    ext e
    rw [Pi.zero_apply, incidenceMatrix_transpose_mulVec_apply, hconst e.1.1 e.1.2, sub_self]

end IncidenceMatrix

section ColorBlock

variable {V α : Type*}

/-- Color class $\mathcal{C}_c = \{p \in V \mid \mathrm{col}(p) = c\}$ of vertices assigned
color `c`. -/
def colorClass [Fintype V] [DecidableEq α] {G : SimpleGraph V} (col : G.Coloring α)
    (c : α) : Finset V :=
  Finset.univ.filter (fun p ↦ col p = c)

/-- Definitional expansion of `colorClass`. -/
lemma colorClass_def [Fintype V] [DecidableEq α] {G : SimpleGraph V} (col : G.Coloring α)
    (c : α) :
    colorClass col c = Finset.univ.filter (fun p ↦ col p = c) :=
  rfl

@[simp, grind =]
lemma mem_colorClass [Fintype V] [DecidableEq α] {G : SimpleGraph V} {col : G.Coloring α}
    {c : α} {p : V} :
    p ∈ colorClass col c ↔ col p = c := by
  simp [colorClass]

/-- Color-block transposed incidence matrix $B_c^\top$, whose columns correspond to vertices in
`colorClass col c` and whose rows correspond to oriented edges of `G`. -/
def colorIncidence [Fintype V] [LinearOrder V] [DecidableEq α] (G : SimpleGraph V)
    (col : G.Coloring α) (c : α) :
    Matrix (OrientedEdge G) (colorClass col c) ℝ :=
  Matrix.of fun e p ↦ incidenceMatrix G p.1 e

/-- Definitional expansion of `colorIncidence`. -/
lemma colorIncidence_def [Fintype V] [LinearOrder V] [DecidableEq α]
    (G : SimpleGraph V) (col : G.Coloring α) (c : α) :
    colorIncidence G col c = Matrix.of fun e p ↦ incidenceMatrix G p.1 e :=
  rfl

/-- Entrywise formula for `colorIncidence`. -/
lemma colorIncidence_apply [Fintype V] [LinearOrder V] [DecidableEq α]
    (G : SimpleGraph V) (col : G.Coloring α) (c : α) (e : OrientedEdge G)
    (p : colorClass col c) :
    colorIncidence G col c e p = incidenceMatrix G p.1 e := rfl

private lemma sum_orientedEdge_sq_eq_degree [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) :
    ∑ e : OrientedEdge G, incidenceMatrix G u e * incidenceMatrix G u e = (G.degree u : ℝ) := by
  have hterm : ∀ e : OrientedEdge G,
      incidenceMatrix G u e * incidenceMatrix G u e =
        if u = e.1.1 ∨ u = e.1.2 then (1 : ℝ) else 0 := fun e ↦ by
    by_cases h₁ : u = e.1.1
    · simp [h₁]
    · by_cases h₂ : u = e.1.2
      · simp [h₂, e.ne.symm]
      · simp [h₁, h₂]
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj,
    ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun e _ ↦ if e.1.1 = u then e.1.2 else e.1.1) ?_ ?_ ?_
  · intro e he
    have hmem : u = e.1.1 ∨ u = e.1.2 := (Finset.mem_filter.mp he).2
    rw [SimpleGraph.mem_neighborFinset]
    split_ifs with h
    · subst h; exact e.adj
    · have h₂ : u = e.1.2 := hmem.resolve_left (Ne.symm h)
      subst h₂; exact e.adj.symm
  · intro e₁ he₁ e₂ he₂ hval
    have hsym2 : ∀ e : OrientedEdge G, u = e.1.1 ∨ u = e.1.2 →
        s(e.1.1, e.1.2) = s(u, if e.1.1 = u then e.1.2 else e.1.1) := fun e he ↦ by
      rcases he with h | h
      · rw [← h]; simp
      · have hne : e.1.1 ≠ u := h ▸ e.ne
        rw [← h]; simp [hne, Sym2.eq_swap]
    have hs : s(e₁.1.1, e₁.1.2) = s(e₂.1.1, e₂.1.2) := by
      rw [hsym2 e₁ (Finset.mem_filter.mp he₁).2, hsym2 e₂ (Finset.mem_filter.mp he₂).2, hval]
    rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext (Prod.ext h1 h2)
    · exfalso
      exact lt_irrefl e₁.1.1 (by
        calc e₁.1.1 < e₁.1.2 := e₁.lt
        _ = e₂.1.1 := h2
        _ < e₂.1.2 := e₂.lt
        _ = e₁.1.1 := h1.symm)
  · intro j hj
    rw [SimpleGraph.mem_neighborFinset] at hj
    rcases lt_or_gt_of_ne hj.ne with hlt | hlt
    · exact ⟨⟨(u, j), hlt, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩,
        by simp⟩
    · exact ⟨⟨(j, u), hlt, hj.symm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩,
        by simp [hlt.ne]⟩

private lemma sum_orientedEdge_mul_of_ne [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (huv : u ≠ v) :
    ∑ e : OrientedEdge G, incidenceMatrix G u e * incidenceMatrix G v e =
      if G.Adj u v then (-1 : ℝ) else 0 := by
  by_cases hadj : G.Adj u v
  · simp only [hadj, ↓reduceIte]
    rcases lt_or_gt_of_ne huv with hlt | hlt
    · let e₀ : OrientedEdge G := ⟨(u, v), hlt, hadj⟩
      rw [Finset.sum_eq_single e₀]
      · simp [e₀, huv.symm]
      · intro e _ hne
        by_cases h₁ : u = e.1.1
        · have hv₂ : v ≠ e.1.2 := fun heq ↦ hne (Subtype.ext (Prod.ext h₁.symm heq.symm))
          simp [h₁, h₁ ▸ huv.symm, hv₂]
        · by_cases h₂ : u = e.1.2
          · by_cases hv₁ : v = e.1.1
            · exfalso; exact lt_irrefl u (by
                calc u < v := hlt
                _ = e.1.1 := hv₁
                _ < e.1.2 := e.lt
                _ = u := h₂.symm)
            · simp [h₂, hv₁, h₂ ▸ huv.symm]
          · simp [h₁, h₂]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    · let e₀ : OrientedEdge G := ⟨(v, u), hlt, hadj.symm⟩
      rw [Finset.sum_eq_single e₀]
      · simp [e₀, huv]
      · intro e _ hne
        by_cases h₁ : u = e.1.1
        · by_cases hv₂ : v = e.1.2
          · exfalso; exact lt_irrefl u (by
              calc u = e.1.1 := h₁
              _ < e.1.2 := e.lt
              _ = v := hv₂.symm
              _ < u := hlt)
          · simp [h₁, h₁ ▸ huv.symm, hv₂]
        · by_cases h₂ : u = e.1.2
          · have hv₁ : v ≠ e.1.1 := fun heq ↦ hne (Subtype.ext (Prod.ext heq.symm h₂.symm))
            simp [h₂, hv₁, h₂ ▸ huv.symm]
          · simp [h₁, h₂]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · simp only [hadj, ↓reduceIte]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    by_cases h₁ : u = e.1.1
    · have hv₂ : v ≠ e.1.2 := fun heq ↦ hadj (by simpa [h₁, heq] using e.adj)
      simp [h₁, h₁ ▸ huv.symm, hv₂]
    · by_cases h₂ : u = e.1.2
      · have hv₁ : v ≠ e.1.1 := fun heq ↦ hadj (by simpa [h₂, heq] using e.adj.symm)
        simp [h₂, hv₁, h₂ ▸ huv.symm]
      · simp [h₁, h₂]

/-- The Gram matrix `(colorIncidence G col c)ᵀ * (colorIncidence G col c)` of a single color block
is the diagonal matrix of vertex degrees in `colorClass col c`. -/
theorem colorIncidence_transpose_mul_self [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableEq α] (col : G.Coloring α) (c : α) :
    (colorIncidence G col c)ᵀ * colorIncidence G col c =
      Matrix.diagonal (fun p : colorClass col c ↦ (G.degree p.1 : ℝ)) := by
  ext p q
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, colorIncidence_apply]
  by_cases hpq : p = q
  · subst hpq
    rw [Matrix.diagonal_apply_eq, sum_orientedEdge_sq_eq_degree]
  · have hne : p.1 ≠ q.1 := fun h ↦ hpq (Subtype.ext h)
    have hnot : ¬ G.Adj p.1 q.1 :=
      col.not_adj_of_mem_colorClass (mem_colorClass.mp p.2) (mem_colorClass.mp q.2)
    rw [Matrix.diagonal_apply_ne _ hpq, sum_orientedEdge_mul_of_ne G hne]
    simp [hnot]

/-- Off-diagonal Gram blocks `(colorIncidence G col c₁)ᵀ * (colorIncidence G col c₂)` for
`c₁ ≠ c₂` have entry `-1` when the vertices are adjacent and `0` otherwise. -/
theorem colorIncidence_transpose_mul_of_ne [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableEq α] (col : G.Coloring α) {c₁ c₂ : α} (hc : c₁ ≠ c₂)
    (p : colorClass col c₁) (q : colorClass col c₂) :
    ((colorIncidence G col c₁)ᵀ * colorIncidence G col c₂) p q =
      if G.Adj p.1 q.1 then -1 else 0 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, colorIncidence_apply]
  have hne : p.1 ≠ q.1 := fun h ↦ by
    have hcol : col p.1 = col q.1 := congrArg col h
    rw [mem_colorClass.mp p.2, mem_colorClass.mp q.2] at hcol
    exact hc hcol
  exact sum_orientedEdge_mul_of_ne G hne

/-- `colorIncidence G col c` has full column rank whenever every vertex in `colorClass col c`
has positive degree. -/
theorem colorIncidence_mulVec_injective [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableEq α] (col : G.Coloring α) (c : α)
    (hdeg : ∀ p ∈ colorClass col c, 0 < G.degree p) :
    Function.Injective (colorIncidence G col c).mulVec := by
  have hker : ∀ x : colorClass col c → ℝ, colorIncidence G col c *ᵥ x = 0 → x = 0 := by
    intro x hx
    have hmul : ((colorIncidence G col c)ᵀ * colorIncidence G col c) *ᵥ x = 0 := by
      rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
    rw [colorIncidence_transpose_mul_self] at hmul
    ext p
    have hp := congrFun hmul p
    rw [Matrix.mulVec_diagonal, Pi.zero_apply, mul_eq_zero] at hp
    exact hp.resolve_left (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hdeg p.1 p.2)))
  intro x y hxy
  have hsub : colorIncidence G col c *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  exact sub_eq_zero.mp (hker (x - y) hsub)

/-- On a connected network with at least two vertices, every color-block incidence matrix
`colorIncidence G col c` has full column rank. -/
theorem colorIncidence_mulVec_injective_of_connected [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} (hG : G.Connected) (hcard : 2 ≤ Fintype.card V)
    [DecidableEq α] (col : G.Coloring α) (c : α) :
    Function.Injective (colorIncidence G col c).mulVec := by
  classical
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (lt_of_lt_of_le one_lt_two hcard)
  exact colorIncidence_mulVec_injective G col c fun p _ ↦
    hG.preconnected.degree_pos_of_nontrivial p

private lemma pi_norm_natCast_eq_sup {V : Type*} (s : Finset V) (f : V → ℕ) :
    ‖fun p : s ↦ (f p.1 : ℝ)‖ = ((s.sup f : ℕ) : ℝ) := by
  by_cases hs : s.Nonempty
  · refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)]
      intro p
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.mpr (Finset.le_sup p.2)
    · obtain ⟨p, hp, hpf⟩ := Finset.sup_mem_of_nonempty (f := f) hs
      have hsup : ((s.sup f : ℕ) : ℝ) = (f p : ℝ) := by exact_mod_cast hpf.symm
      rw [hsup, ← Real.norm_of_nonneg (Nat.cast_nonneg (f p))]
      exact norm_le_pi_norm (fun q : s ↦ (f q.1 : ℝ)) ⟨p, hp⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    subst hs
    have hempty : IsEmpty (∅ : Finset V) := ⟨fun p ↦ Finset.notMem_empty p.1 p.2⟩
    have hzero : (fun p : (∅ : Finset V) ↦ (f p.1 : ℝ)) = 0 := Subsingleton.elim _ _
    simp [hzero]

/-- The squared Euclidean operator norm of `colorIncidence G col c` equals the maximum degree of
vertices in `colorClass col c` (and `0` when `colorClass col c` is empty). -/
theorem opNorm_sq_toEuclideanLin_colorIncidence [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableEq α] (col : G.Coloring α) (c : α) :
    ‖(colorIncidence G col c).toEuclideanLin.toContinuousLinearMap‖ ^ 2 =
      (((colorClass col c).sup (fun p ↦ G.degree p) : ℕ) : ℝ) := by
  let := Matrix.instL2OpNormedAddCommGroup
      (𝕜 := ℝ) (m := OrientedEdge G) (n := colorClass col c)
  let := Matrix.instL2OpNormedAddCommGroup
      (𝕜 := ℝ) (m := colorClass col c) (n := colorClass col c)
  let B := colorIncidence G col c
  have hdef : ‖B.toEuclideanLin.toContinuousLinearMap‖ = ‖B‖ :=
    (Matrix.l2_opNorm_def B).symm
  have hsq : ‖B‖ ^ 2 = ‖Bᴴ * B‖ := by
    rw [sq, Matrix.l2_opNorm_conjTranspose_mul_self]
  have hgram : Bᴴ * B = Matrix.diagonal (fun p : colorClass col c ↦ (G.degree p.1 : ℝ)) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact colorIncidence_transpose_mul_self G col c
  rw [hdef, hsq, hgram, Matrix.l2_opNorm_diagonal]
  exact pi_norm_natCast_eq_sup (colorClass col c) (fun p ↦ G.degree p)

end ColorBlock

section VarColorBlock

variable {V ι α : Type*}

/-- Restriction of a proper coloring `col` of `G` to the induced subgraph `varSubgraph G S l`. -/
noncomputable def varColoring [Fintype V] (G : SimpleGraph V) (S : V → Finset ι)
    (col : G.Coloring α) (l : ι) : (varSubgraph G S l).Coloring α :=
  col.comap (SimpleGraph.Embedding.induce (varNodes S l : Set V)).toHom

@[simp, grind =]
lemma varColoring_apply [Fintype V] (G : SimpleGraph V) (S : V → Finset ι)
    (col : G.Coloring α) (l : ι) (p : varNodes S l) :
    varColoring G S col l p = col p.1 :=
  rfl

/-- Color class $\mathcal{V}_l \cap \mathcal{C}_c$ inside the induced vertex set `varNodes S l`. -/
noncomputable abbrev varColorClass [Fintype V] [DecidableEq α] {G : SimpleGraph V}
    (S : V → Finset ι) (col : G.Coloring α) (l : ι) (c : α) : Finset (varNodes S l) :=
  colorClass (varColoring G S col l) c

/-- Definitional expansion of `varColorClass`. -/
lemma varColorClass_def [Fintype V] [DecidableEq α] {G : SimpleGraph V}
    (S : V → Finset ι) (col : G.Coloring α) (l : ι) (c : α) :
    varColorClass S col l c = Finset.univ.filter (fun p : varNodes S l ↦ col p.1 = c) :=
  rfl

/-- Membership characterization for `varColorClass`. -/
lemma mem_varColorClass [Fintype V] [DecidableEq α] {G : SimpleGraph V} {S : V → Finset ι}
    {col : G.Coloring α} {l : ι} {c : α} {p : varNodes S l} :
    p ∈ varColorClass S col l c ↔ col p.1 = c :=
  mem_colorClass

/-- Color-block transposed incidence matrix $(\bar{A}_l^c)^\top$ of the induced subgraph
`varSubgraph G S l` at color `c`. -/
noncomputable def varColorIncidence [Fintype V] [LinearOrder V] [DecidableEq α]
    (G : SimpleGraph V) (S : V → Finset ι) (col : G.Coloring α) (l : ι) (c : α) :
    Matrix (OrientedEdge (varSubgraph G S l)) (varColorClass S col l c) ℝ :=
  colorIncidence (varSubgraph G S l) (varColoring G S col l) c

/-- Definitional expansion of `varColorIncidence`. -/
lemma varColorIncidence_def [Fintype V] [LinearOrder V] [DecidableEq α]
    (G : SimpleGraph V) (S : V → Finset ι) (col : G.Coloring α) (l : ι) (c : α) :
    varColorIncidence G S col l c =
      colorIncidence (varSubgraph G S l) (varColoring G S col l) c :=
  rfl

/-- Entrywise formula for `varColorIncidence`. -/
lemma varColorIncidence_apply [Fintype V] [LinearOrder V] [DecidableEq α]
    (G : SimpleGraph V) (S : V → Finset ι) (col : G.Coloring α) (l : ι) (c : α)
    (e : OrientedEdge (varSubgraph G S l)) (p : varColorClass S col l c) :
    varColorIncidence G S col l c e p = incidenceMatrix (varSubgraph G S l) p.1 e := rfl

/-- The Gram matrix `(varColorIncidence G S col l c)ᵀ * (varColorIncidence G S col l c)` is
diagonal with entries given by the induced degrees `varDegree G S p.1.1 l`. -/
theorem varColorIncidence_transpose_mul_self [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableEq α] (S : V → Finset ι) (col : G.Coloring α)
    (l : ι) (c : α) :
    (varColorIncidence G S col l c)ᵀ * varColorIncidence G S col l c =
      Matrix.diagonal (fun p : varColorClass S col l c ↦ (varDegree G S p.1.1 l : ℝ)) := by
  simp_rw [varColorIncidence_def]
  rw [colorIncidence_transpose_mul_self]
  ext p q
  by_cases hpq : p = q
  · subst hpq
    simp [degree_varSubgraph_eq_varDegree]
  · simp [hpq]

/-- Off-diagonal Gram blocks `(varColorIncidence G S col l c₁)ᵀ * (varColorIncidence G S col l c₂)`
for `c₁ ≠ c₂` have entry `-1` on edges of `varSubgraph G S l` and `0` otherwise. -/
theorem varColorIncidence_transpose_mul_of_ne [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableEq α] (S : V → Finset ι) (col : G.Coloring α) (l : ι)
    {c₁ c₂ : α} (hc : c₁ ≠ c₂)
    (p : varColorClass S col l c₁) (q : varColorClass S col l c₂) :
    ((varColorIncidence G S col l c₁)ᵀ * varColorIncidence G S col l c₂) p q =
      if G.Adj p.1.1 q.1.1 then -1 else 0 := by
  simp_rw [varColorIncidence_def]
  rw [colorIncidence_transpose_mul_of_ne _ _ hc p q]
  by_cases hadj : G.Adj p.1.1 q.1.1 <;> simp [hadj]

/-- Whenever `IsConnectedComponent G S l` and `2 ≤ (varNodes S l).card`, `varColorIncidence`
has full column rank. -/
theorem varColorIncidence_mulVec_injective [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    {S : V → Finset ι} {l : ι}
    (hl : IsConnectedComponent G S l) (hcard : 2 ≤ (varNodes S l).card)
    [DecidableEq α] (col : G.Coloring α) (c : α) :
    Function.Injective (varColorIncidence G S col l c).mulVec := by
  rw [varColorIncidence_def]
  refine colorIncidence_mulVec_injective_of_connected hl ?_ (varColoring G S col l) c
  simpa [Fintype.card_coe] using hcard

/-- The squared Euclidean operator norm of `varColorIncidence G S col l c` equals the maximum
induced degree `varDegree G S p.1 l` over `p ∈ varColorClass S col l c` (and `0` when empty). -/
theorem opNorm_sq_toEuclideanLin_varColorIncidence [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq α] (S : V → Finset ι)
    (col : G.Coloring α) (l : ι) (c : α) :
    ‖(varColorIncidence G S col l c).toEuclideanLin.toContinuousLinearMap‖ ^ 2 =
      (((varColorClass S col l c).sup (fun p ↦ varDegree G S p.1 l) : ℕ) : ℝ) := by
  have h := opNorm_sq_toEuclideanLin_colorIncidence (varSubgraph G S l) (varColoring G S col l) c
  refine Eq.trans ?_ (h.trans ?_)
  · rw [varColorIncidence_def]
    congr!
  · congr 1
    exact Finset.sup_congr rfl fun p _ ↦ degree_varSubgraph_eq_varDegree G S l p

end VarColorBlock

end IncidenceAndColorBlocks

/-! ### 3. Appendix A.1 Network Identities and Discrepancy Counterexample -/

section NetworkIdentities

private lemma sum_neighborFinset_eq_sum_ite {V M : Type*} [Fintype V] [AddCommMonoid M]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V) (g : V → M) :
    ∑ j ∈ G.neighborFinset p, g j = ∑ j : V, if G.Adj p j then g j else 0 := by
  symm
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl

/-- Summing edge quantities over all directed neighbor pairs commutes the node indices. -/
theorem sum_neighborFinset_comm {V M : Type*} [Fintype V] [AddCommMonoid M]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → M) :
    ∑ p : V, ∑ j ∈ G.neighborFinset p, a p j =
      ∑ p : V, ∑ j ∈ G.neighborFinset p, a j p := by
  simp_rw [sum_neighborFinset_eq_sum_ite]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  simp [G.adj_comm]

/-- Twice the sum of `a i j` over oriented edges `(i, j)` with `i < j` equals the node-wise split
sum over upper and lower neighbors. -/
theorem two_mul_sum_orientedEdge_eq {V R : Type*} [Fintype V] [LinearOrder V]
    [NonAssocSemiring R] (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → R) :
    2 * ∑ e : OrientedEdge G, a e.1.1 e.1.2 =
      ∑ p : V,
        ((∑ j ∈ (G.neighborFinset p).filter (fun j ↦ p < j), a p j) +
          (∑ j ∈ (G.neighborFinset p).filter (fun j ↦ j < p), a j p)) := by
  have hprod :
      ∑ e : OrientedEdge G, a e.1.1 e.1.2 =
        ∑ p : V, ∑ j : V, if p < j ∧ G.Adj p j then a p j else 0 := by
    rw [← Fintype.sum_prod_type']
    calc
      ∑ e : OrientedEdge G, a e.1.1 e.1.2
          = ∑ x ∈ (Finset.univ : Finset (V × V)).filter (fun x ↦ x.1 < x.2 ∧ G.Adj x.1 x.2),
              a x.1 x.2 := by
            refine Finset.sum_bij (fun e _ ↦ e.1)
              (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
              (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ ↦ rfl)
      _ = ∑ x : V × V, if x.1 < x.2 ∧ G.Adj x.1 x.2 then a x.1 x.2 else 0 :=
            Finset.sum_filter _ _
  have h1 :
      ∑ p : V, ∑ j ∈ (G.neighborFinset p).filter (fun j ↦ p < j), a p j =
        ∑ e : OrientedEdge G, a e.1.1 e.1.2 := by
    rw [hprod]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_filter, sum_neighborFinset_eq_sum_ite]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hadj : G.Adj p j <;> by_cases hlt : p < j <;> simp [hadj, hlt]
  have h2 :
      ∑ p : V, ∑ j ∈ (G.neighborFinset p).filter (fun j ↦ j < p), a j p =
        ∑ e : OrientedEdge G, a e.1.1 e.1.2 := by
    rw [hprod, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_filter, sum_neighborFinset_eq_sum_ite]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hadj : G.Adj p j <;> by_cases hlt : j < p <;> simp [hadj, hlt, G.adj_comm]
  rw [Finset.sum_add_distrib, h1, h2, two_mul]

/-- When `a i j = a j i` along all edges of `G`, twice the sum of `a` over oriented edges equals
the full directed neighbor sum. -/
theorem two_mul_sum_orientedEdge_eq_of_symm {V R : Type*} [Fintype V] [LinearOrder V]
    [NonAssocSemiring R] (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → R)
    (hsym : ∀ i j : V, G.Adj i j → a i j = a j i) :
    2 * ∑ e : OrientedEdge G, a e.1.1 e.1.2 =
      ∑ p : V, ∑ j ∈ G.neighborFinset p, a p j := by
  rw [two_mul_sum_orientedEdge_eq G a]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hfilt :
      (G.neighborFinset p).filter (fun j ↦ j < p) =
        (G.neighborFinset p).filter (fun j ↦ ¬ p < j) := by
    ext j
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, not_lt]
    exact ⟨fun ⟨h, hlt⟩ ↦ ⟨h, le_of_lt hlt⟩, fun ⟨h, hle⟩ ↦ ⟨h, lt_of_le_of_ne hle h.ne.symm⟩⟩
  have hsym' :
      ∑ j ∈ (G.neighborFinset p).filter (fun j ↦ j < p), a j p =
        ∑ j ∈ (G.neighborFinset p).filter (fun j ↦ ¬ p < j), a p j := by
    rw [hfilt]
    refine Finset.sum_congr rfl fun j hj ↦ hsym j p ?_
    exact ((SimpleGraph.mem_neighborFinset G p j).mp (Finset.mem_filter.mp hj).1).symm
  rw [hsym', Finset.sum_filter_add_sum_filter_not]

/-- On the connected two-vertex complete graph `⊤ : SimpleGraph (Fin 2)` with constant symmetric
weights `a _ _ = 1`, the oriented edge sum equals `1` whereas both unscaled node-wise neighbor sums
equal `2`, witnessing the factor-of-`2` discrepancy between oriented and directed edge sums. -/
theorem lemmaA1_part_a_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let a : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    G.Connected ∧
      (∀ i j : Fin 2, G.Adj i j → a i j = a j i) ∧
      (∑ e : OrientedEdge G, a e.1.1 e.1.2) = 1 ∧
      (∑ p : Fin 2,
        ((∑ j ∈ (G.neighborFinset p).filter (fun j ↦ p < j), a p j) +
          (∑ j ∈ (G.neighborFinset p).filter (fun j ↦ j < p), a j p))) = 2 ∧
      (∑ p : Fin 2, ∑ j ∈ G.neighborFinset p, a p j) = 2 ∧
      (1 : ℝ) ≠ 2 := by
  have huniq : Unique (OrientedEdge (⊤ : SimpleGraph (Fin 2))) :=
    ⟨⟨⟨(0, 1), by decide, by decide⟩⟩, fun e ↦ by
      rcases e with ⟨⟨i, j⟩, hij, _⟩
      fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩
  have hsum1 : (∑ e : OrientedEdge (⊤ : SimpleGraph (Fin 2)), (1 : ℝ)) = 1 := by simp
  have h2a := two_mul_sum_orientedEdge_eq (⊤ : SimpleGraph (Fin 2)) (fun _ _ ↦ (1 : ℝ))
  have h2b := two_mul_sum_orientedEdge_eq_of_symm (⊤ : SimpleGraph (Fin 2))
    (fun _ _ ↦ (1 : ℝ)) (fun _ _ _ ↦ rfl)
  exact ⟨SimpleGraph.connected_top, fun _ _ _ ↦ rfl, hsum1,
    by linarith, by linarith, by norm_num⟩

end NetworkIdentities

/-! ### 4. Steiner Tree Enlargement for Non-Connected Variables -/

section SteinerEnlargement

variable {V ι : Type*}

/-- A subgraph `T` of `G` is a *Steiner tree* for terminal set `R : Finset V` if `T` contains
every vertex in `R` and `T.coe` is a tree. -/
def IsSteinerTree (G : SimpleGraph V) (R : Finset V) (T : G.Subgraph) : Prop :=
  (∀ v ∈ R, v ∈ T.verts) ∧ T.coe.IsTree

/-- Definitional expansion of `IsSteinerTree`. -/
lemma isSteinerTree_def (G : SimpleGraph V) (R : Finset V) (T : G.Subgraph) :
    IsSteinerTree G R T ↔ (∀ v ∈ R, v ∈ T.verts) ∧ T.coe.IsTree := Iff.rfl

@[simp, grind =]
lemma isSteinerTree_iff (G : SimpleGraph V) (R : Finset V) (T : G.Subgraph) :
    IsSteinerTree G R T ↔ (∀ v ∈ R, v ∈ T.verts) ∧ T.coe.IsTree := Iff.rfl

/-- Every connected graph admits a Steiner tree for any finite terminal set `R`, constructed via
a spanning tree of `G`. -/
theorem exists_isSteinerTree_of_connected {G : SimpleGraph V} (hG : G.Connected)
    (R : Finset V) :
    ∃ T : G.Subgraph, IsSteinerTree G R T := by
  obtain ⟨T₀, hle, htree⟩ := hG.exists_isTree_le
  refine ⟨G.toSubgraph T₀ hle, fun _ _ ↦ Set.mem_univ _, ?_⟩
  have hiso : (G.toSubgraph T₀ hle).coe ≃g T₀ :=
    (Subgraph.spanningCoeEquivCoeOfSpanning (G.toSubgraph T₀ hle)
      (SimpleGraph.toSubgraph.isSpanning T₀ hle)).symm
  exact hiso.isTree_iff.mpr htree

section EnlargedSubgraph

variable [Fintype V]

/-- Enlarged subgraph $\mathcal{G}_l' \subseteq \mathcal{G}$ for component `l`: if `l` is
connected, this is the induced subgraph `(⊤ : G.Subgraph).induce (varNodes S l : Set V)`;
otherwise, it is the union of that induced subgraph with the Steiner tree `T l`. -/
noncomputable def enlargedVarSubgraph (G : SimpleGraph V) (S : V → Finset ι)
    (T : ι → G.Subgraph) (l : ι) : G.Subgraph :=
  @ite _ (IsConnectedComponent G S l) (Classical.propDecidable _)
    ((⊤ : G.Subgraph).induce (varNodes S l : Set V))
    (((⊤ : G.Subgraph).induce (varNodes S l : Set V)) ⊔ T l)

/-- Definitional expansion of `enlargedVarSubgraph`. -/
lemma enlargedVarSubgraph_def (G : SimpleGraph V) (S : V → Finset ι)
    (T : ι → G.Subgraph) (l : ι) [Decidable (IsConnectedComponent G S l)] :
    enlargedVarSubgraph G S T l =
      if IsConnectedComponent G S l then
        (⊤ : G.Subgraph).induce (varNodes S l : Set V)
      else
        ((⊤ : G.Subgraph).induce (varNodes S l : Set V)) ⊔ T l := by
  unfold enlargedVarSubgraph
  by_cases hl : IsConnectedComponent G S l
  · rw [(@ite_eq_left_iff _ (IsConnectedComponent G S l)
      (Classical.propDecidable _) _ _).mpr fun h ↦ absurd hl h,
      ite_eq_left_iff.mpr fun h ↦ absurd hl h]
  · rw [(@ite_eq_right_iff _ (IsConnectedComponent G S l)
      (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h hl,
      ite_eq_right_iff.mpr fun h ↦ absurd h hl]

/-- On a connected component `l`, `enlargedVarSubgraph` equals the original induced subgraph. -/
lemma enlargedVarSubgraph_of_isConnectedComponent (G : SimpleGraph V) (S : V → Finset ι)
    (T : ι → G.Subgraph) {l : ι} (hl : IsConnectedComponent G S l) :
    enlargedVarSubgraph G S T l = (⊤ : G.Subgraph).induce (varNodes S l : Set V) := by
  unfold enlargedVarSubgraph
  exact (@ite_eq_left_iff _ (IsConnectedComponent G S l)
    (Classical.propDecidable _) _ _).mpr fun h ↦ absurd hl h

/-- On a non-connected component `l`, `enlargedVarSubgraph` joins `varNodes S l` with `T l`. -/
lemma enlargedVarSubgraph_of_not_isConnectedComponent (G : SimpleGraph V) (S : V → Finset ι)
    (T : ι → G.Subgraph) {l : ι} (hl : ¬ IsConnectedComponent G S l) :
    enlargedVarSubgraph G S T l =
      ((⊤ : G.Subgraph).induce (varNodes S l : Set V)) ⊔ T l := by
  unfold enlargedVarSubgraph
  exact (@ite_eq_right_iff _ (IsConnectedComponent G S l)
    (Classical.propDecidable _) _ _).mpr fun h ↦ absurd h hl

/-- For every component `l`, `(enlargedVarSubgraph G S T l).verts` contains `varNodes S l`. -/
lemma subset_enlargedVarSubgraph_verts (G : SimpleGraph V) (S : V → Finset ι)
    (T : ι → G.Subgraph) (l : ι) :
    (varNodes S l : Set V) ⊆ (enlargedVarSubgraph G S T l).verts := by
  by_cases hl : IsConnectedComponent G S l
  · rw [enlargedVarSubgraph_of_isConnectedComponent G S T hl]
    exact subset_rfl
  · rw [enlargedVarSubgraph_of_not_isConnectedComponent G S T hl]
    simp

/-- Every node `p` depending on component `l` lies in `(enlargedVarSubgraph G S T l).verts`. -/
lemma mem_enlargedVarSubgraph_verts_of_mem (G : SimpleGraph V) (S : V → Finset ι)
    (T : ι → G.Subgraph) {p : V} {l : ι} (hp : l ∈ S p) :
    p ∈ (enlargedVarSubgraph G S T l).verts :=
  subset_enlargedVarSubgraph_verts G S T l (mem_varNodes.mpr hp)

/-- When component `l` is connected, `(enlargedVarSubgraph G S T l).coe` is isomorphic to
`varSubgraph G S l`. -/
noncomputable def coeEnlargedVarSubgraphIsoOfConnected (G : SimpleGraph V) (S : V → Finset ι)
    (T : ι → G.Subgraph) {l : ι} (hl : IsConnectedComponent G S l) :
    (enlargedVarSubgraph G S T l).coe ≃g varSubgraph G S l :=
  have hverts : (enlargedVarSubgraph G S T l).verts = (varNodes S l : Set V) := by
    rw [enlargedVarSubgraph_of_isConnectedComponent G S T hl]
    rfl
  have hadj : ∀ u v : V,
      (enlargedVarSubgraph G S T l).Adj u v ↔
        u ∈ (varNodes S l : Set V) ∧ v ∈ (varNodes S l : Set V) ∧ G.Adj u v := fun u v ↦ by
    rw [enlargedVarSubgraph_of_isConnectedComponent G S T hl, Subgraph.induce_adj]
    rfl
  { toFun := fun p ↦ ⟨p.1, Set.mem_of_mem_of_subset p.2 hverts.le⟩
    invFun := fun p ↦ ⟨p.1, Set.mem_of_mem_of_subset p.2 hverts.symm.le⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_rel_iff' := by
      intro a b
      rw [varSubgraph_adj, Subgraph.coe_adj, hadj]
      have ha : a.1 ∈ varNodes S l := Set.mem_of_mem_of_subset a.2 hverts.le
      have hb : b.1 ∈ varNodes S l := Set.mem_of_mem_of_subset b.2 hverts.le
      exact ⟨fun h ↦ ⟨ha, hb, h⟩, fun h ↦ h.2.2⟩ }

/-- When `T l` is a Steiner tree for `varNodes S l` on every non-connected component `l`, the
enlarged subgraph `enlargedVarSubgraph G S T l` is connected for every `l : ι`. -/
theorem enlargedVarSubgraph_connected (G : SimpleGraph V) (S : V → Finset ι)
    (T : ι → G.Subgraph)
    (hT : ∀ l : ι, ¬ IsConnectedComponent G S l → IsSteinerTree G (varNodes S l) (T l))
    (l : ι) :
    (enlargedVarSubgraph G S T l).Connected := by
  by_cases hl : IsConnectedComponent G S l
  · rw [Subgraph.connected_iff']
    exact (coeEnlargedVarSubgraphIsoOfConnected G S T hl).connected_iff.mpr hl
  · rw [enlargedVarSubgraph_of_not_isConnectedComponent G S T hl]
    obtain ⟨hverts, htree⟩ := hT l hl
    have hconnT : (T l).Connected := ⟨htree.connected⟩
    have hv : (T l).verts =
        (((⊤ : G.Subgraph).induce (varNodes S l : Set V)) ⊔ T l).verts := by
      ext v
      simp only [Subgraph.verts_sup, Subgraph.induce_verts, Finset.mem_coe, Set.mem_union]
      exact ⟨Or.inr, fun h ↦ h.elim (fun hv' ↦ hverts v hv') id⟩
    exact hconnT.mono le_sup_right hv

/-- Edge-consensus predicate for local copies `y l : (enlargedVarSubgraph G S T l).verts → ℝ` on
the enlarged component subgraphs. -/
def IsEnlargedConsensus (G : SimpleGraph V) (S : V → Finset ι) (T : ι → G.Subgraph)
    (y : ∀ l : ι, (enlargedVarSubgraph G S T l).verts → ℝ) : Prop :=
  ∀ l : ι, ∀ u v : (enlargedVarSubgraph G S T l).verts,
    (enlargedVarSubgraph G S T l).Adj u v → y l u = y l v

/-- Definitional expansion of `IsEnlargedConsensus`. -/
lemma isEnlargedConsensus_def (G : SimpleGraph V) (S : V → Finset ι) (T : ι → G.Subgraph)
    (y : ∀ l : ι, (enlargedVarSubgraph G S T l).verts → ℝ) :
    IsEnlargedConsensus G S T y ↔
      ∀ l : ι, ∀ u v : (enlargedVarSubgraph G S T l).verts,
        (enlargedVarSubgraph G S T l).Adj u v → y l u = y l v := Iff.rfl

@[simp, grind =]
lemma isEnlargedConsensus_iff (G : SimpleGraph V) (S : V → Finset ι) (T : ι → G.Subgraph)
    (y : ∀ l : ι, (enlargedVarSubgraph G S T l).verts → ℝ) :
    IsEnlargedConsensus G S T y ↔
      ∀ l : ι, ∀ u v : (enlargedVarSubgraph G S T l).verts,
        (enlargedVarSubgraph G S T l).Adj u v → y l u = y l v := Iff.rfl

/-- Along any connected enlarged subgraph, an edge-consensus family is constant on each
component. -/
lemma IsEnlargedConsensus.eq_of_connected {G : SimpleGraph V} {S : V → Finset ι}
    {T : ι → G.Subgraph} {y : ∀ l : ι, (enlargedVarSubgraph G S T l).verts → ℝ}
    (hy : IsEnlargedConsensus G S T y) {l : ι}
    (hl : (enlargedVarSubgraph G S T l).Connected)
    (u v : (enlargedVarSubgraph G S T l).verts) : y l u = y l v := by
  obtain ⟨w⟩ := hl u v
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (hy l _ _ hadj).trans ih

/-- Replicated copy vector associated to a global vector `x : ι → ℝ`. -/
def enlargedCopy (G : SimpleGraph V) (S : V → Finset ι) (T : ι → G.Subgraph)
    (x : ι → ℝ) : ∀ l : ι, (enlargedVarSubgraph G S T l).verts → ℝ :=
  fun l _ ↦ x l

/-- Definitional expansion of `enlargedCopy`. -/
lemma enlargedCopy_def (G : SimpleGraph V) (S : V → Finset ι) (T : ι → G.Subgraph)
    (x : ι → ℝ) : enlargedCopy G S T x = fun l _ ↦ x l := rfl

@[simp, grind =]
lemma enlargedCopy_apply (G : SimpleGraph V) (S : V → Finset ι) (T : ι → G.Subgraph)
    (x : ι → ℝ) (l : ι) (u : (enlargedVarSubgraph G S T l).verts) :
    enlargedCopy G S T x l u = x l := rfl

/-- Every replicated copy vector satisfies edge consensus. -/
lemma isEnlargedConsensus_enlargedCopy (G : SimpleGraph V) (S : V → Finset ι)
    (T : ι → G.Subgraph) (x : ι → ℝ) :
    IsEnlargedConsensus G S T (enlargedCopy G S T x) := fun _ _ _ _ ↦ rfl

/-- Bijection between global vectors `x : ι → ℝ` and edge-consensus vectors on the enlarged
subgraphs `enlargedVarSubgraph G S T`. -/
noncomputable def enlargedConsensusEquiv (G : SimpleGraph V) (S : V → Finset ι)
    (T : ι → G.Subgraph)
    (hT : ∀ l : ι, ¬ IsConnectedComponent G S l → IsSteinerTree G (varNodes S l) (T l)) :
    (ι → ℝ) ≃
      { y : ∀ l : ι, (enlargedVarSubgraph G S T l).verts → ℝ // IsEnlargedConsensus G S T y } where
  toFun x := ⟨enlargedCopy G S T x, isEnlargedConsensus_enlargedCopy G S T x⟩
  invFun y l :=
    let hne := (enlargedVarSubgraph_connected G S T hT l).nonempty
    y.1 l ⟨hne.some, hne.some_mem⟩
  left_inv x := rfl
  right_inv y := by
    apply Subtype.ext
    funext l u
    exact y.2.eq_of_connected (enlargedVarSubgraph_connected G S T hT l) _ u

@[simp, grind =]
lemma coe_enlargedConsensusEquiv_apply (G : SimpleGraph V) (S : V → Finset ι)
    (T : ι → G.Subgraph)
    (hT : ∀ l : ι, ¬ IsConnectedComponent G S l → IsSteinerTree G (varNodes S l) (T l))
    (x : ι → ℝ) : (enlargedConsensusEquiv G S T hT x).1 = enlargedCopy G S T x := rfl

/-- Any coordinate of `(enlargedConsensusEquiv G S T hT).symm y` recovers the consensus value
`y.1 l u` at every vertex `u` of `enlargedVarSubgraph G S T l`. -/
lemma enlargedConsensusEquiv_symm_apply_eq (G : SimpleGraph V) (S : V → Finset ι)
    (T : ι → G.Subgraph)
    (hT : ∀ l : ι, ¬ IsConnectedComponent G S l → IsSteinerTree G (varNodes S l) (T l))
    (y : { y : ∀ l : ι, (enlargedVarSubgraph G S T l).verts → ℝ //
      IsEnlargedConsensus G S T y })
    (l : ι) (u : (enlargedVarSubgraph G S T l).verts) :
    (enlargedConsensusEquiv G S T hT).symm y l = y.1 l u :=
  y.2.eq_of_connected (enlargedVarSubgraph_connected G S T hT l) _ u

/-- Sum-of-node-costs objective of the primal distributed optimization problem. -/
def primalObjective {β : Type*} [AddCommMonoid β] (S : V → Finset ι)
    (f : ∀ p : V, (S p → ℝ) → β) (x : ι → ℝ) : β :=
  ∑ p : V, f p (fun l ↦ x l.1)

/-- Definitional expansion of `primalObjective`. -/
lemma primalObjective_def {β : Type*} [AddCommMonoid β] (S : V → Finset ι)
    (f : ∀ p : V, (S p → ℝ) → β) (x : ι → ℝ) :
    primalObjective S f x = ∑ p : V, f p (fun l ↦ x l.1) := rfl

/-- Sum-of-node-costs objective of the Steiner-enlarged distributed optimization problem. -/
noncomputable def enlargedObjective {β : Type*} [AddCommMonoid β] (G : SimpleGraph V)
    (S : V → Finset ι) (T : ι → G.Subgraph) (f : ∀ p : V, (S p → ℝ) → β)
    (y : ∀ l : ι, (enlargedVarSubgraph G S T l).verts → ℝ) : β :=
  ∑ p : V, f p (fun l ↦ y l.1 ⟨p, mem_enlargedVarSubgraph_verts_of_mem G S T l.2⟩)

/-- Definitional expansion of `enlargedObjective`. -/
lemma enlargedObjective_def {β : Type*} [AddCommMonoid β] (G : SimpleGraph V)
    (S : V → Finset ι) (T : ι → G.Subgraph) (f : ∀ p : V, (S p → ℝ) → β)
    (y : ∀ l : ι, (enlargedVarSubgraph G S T l).verts → ℝ) :
    enlargedObjective G S T f y =
      ∑ p : V, f p (fun l ↦ y l.1 ⟨p, mem_enlargedVarSubgraph_verts_of_mem G S T l.2⟩) := rfl

/-- Evaluating `enlargedObjective` on the consensus copy of `x` equals `primalObjective S f x`. -/
@[simp]
theorem enlargedObjective_enlargedCopy {β : Type*} [AddCommMonoid β] (G : SimpleGraph V)
    (S : V → Finset ι) (T : ι → G.Subgraph) (f : ∀ p : V, (S p → ℝ) → β) (x : ι → ℝ) :
    enlargedObjective G S T f (enlargedCopy G S T x) = primalObjective S f x := rfl

/-- Evaluating `enlargedObjective` on any consensus vector equals `primalObjective` on the
corresponding global vector. -/
theorem enlargedObjective_eq_primalObjective_symm {β : Type*} [AddCommMonoid β]
    (G : SimpleGraph V) (S : V → Finset ι) (T : ι → G.Subgraph)
    (hT : ∀ l : ι, ¬ IsConnectedComponent G S l → IsSteinerTree G (varNodes S l) (T l))
    (f : ∀ p : V, (S p → ℝ) → β)
    (y : { y : ∀ l : ι, (enlargedVarSubgraph G S T l).verts → ℝ //
      IsEnlargedConsensus G S T y }) :
    enlargedObjective G S T f y.1 =
      primalObjective S f ((enlargedConsensusEquiv G S T hT).symm y) := by
  rw [enlargedObjective_def, primalObjective_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1
  ext l
  exact (enlargedConsensusEquiv_symm_apply_eq G S T hT y l.1
    ⟨p, mem_enlargedVarSubgraph_verts_of_mem G S T l.2⟩).symm

/-- The image of `enlargedObjective G S T f` over the consensus constraint set coincides with the
range of `primalObjective S f`. -/
theorem image_enlargedObjective_eq_range_primalObjective {β : Type*} [AddCommMonoid β]
    (G : SimpleGraph V) (S : V → Finset ι) (T : ι → G.Subgraph)
    (hT : ∀ l : ι, ¬ IsConnectedComponent G S l → IsSteinerTree G (varNodes S l) (T l))
    (f : ∀ p : V, (S p → ℝ) → β) :
    enlargedObjective G S T f '' { y | IsEnlargedConsensus G S T y } =
      Set.range (primalObjective S f) := by
  ext v
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(enlargedConsensusEquiv G S T hT).symm ⟨y, hy⟩,
      (enlargedObjective_eq_primalObjective_symm G S T hT f ⟨y, hy⟩).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨enlargedCopy G S T x, isEnlargedConsensus_enlargedCopy G S T x,
      enlargedObjective_enlargedCopy G S T f x⟩

/-- Equivalence of minimizers between `primalObjective` on global vectors and `enlargedObjective`
on the Steiner-enlarged edge-consensus set. -/
theorem isMinOn_primalObjective_iff_isMinOn_enlargedObjective {β : Type*} [AddCommMonoid β]
    [Preorder β] (G : SimpleGraph V) (S : V → Finset ι) (T : ι → G.Subgraph)
    (hT : ∀ l : ι, ¬ IsConnectedComponent G S l → IsSteinerTree G (varNodes S l) (T l))
    (f : ∀ p : V, (S p → ℝ) → β) (x : ι → ℝ) :
    IsMinOn (primalObjective S f) Set.univ x ↔
      IsMinOn (enlargedObjective G S T f) { y | IsEnlargedConsensus G S T y }
        (enlargedCopy G S T x) := by
  constructor
  · intro hx y hy
    change enlargedObjective G S T f (enlargedCopy G S T x) ≤ enlargedObjective G S T f y
    rw [enlargedObjective_enlargedCopy,
      enlargedObjective_eq_primalObjective_symm G S T hT f ⟨y, hy⟩]
    exact hx (Set.mem_univ _)
  · intro hy x' _
    have hmin := hy (isEnlargedConsensus_enlargedCopy G S T x')
    simpa [enlargedObjective_enlargedCopy] using hmin

/-- Equality of infimal values between `primalObjective` on global vectors and `enlargedObjective`
over the Steiner-enlarged edge-consensus set in any complete lattice. -/
theorem iInf_primalObjective_eq_iInf_enlargedObjective {β : Type*} [AddCommMonoid β]
    [CompleteLattice β] (G : SimpleGraph V) (S : V → Finset ι) (T : ι → G.Subgraph)
    (hT : ∀ l : ι, ¬ IsConnectedComponent G S l → IsSteinerTree G (varNodes S l) (T l))
    (f : ∀ p : V, (S p → ℝ) → β) :
    (⨅ x : ι → ℝ, primalObjective S f x) =
      ⨅ (y : ∀ l : ι, (enlargedVarSubgraph G S T l).verts → ℝ)
        (_ : IsEnlargedConsensus G S T y), enlargedObjective G S T f y := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun y ↦ le_iInf fun hy ↦ ?_
    rw [enlargedObjective_eq_primalObjective_symm G S T hT f ⟨y, hy⟩]
    exact iInf_le _ _
  · refine le_iInf fun x ↦ ?_
    rw [← enlargedObjective_enlargedCopy G S T f x]
    exact iInf₂_le (enlargedCopy G S T x) (isEnlargedConsensus_enlargedCopy G S T x)

end EnlargedSubgraph

end SteinerEnlargement

/-! ### 5. Concrete Intended-Domain Witnesses -/

section Witnesses

/-- On the 3-node path graph `0 - 1 - 2` with dependency sets `S 0 = {0, 1}`, `S 1 = {1}`,
`S 2 = {0, 1}`, component `0` is non-connected (`{0, 2}` has no edge), component `1` is global,
so `S` is both non-connected and mixed while remaining well-formulated. Enlarging with the full
path tree restores connectivity. -/
theorem path3_nonConnected_mixed_witness :
    let G : SimpleGraph (Fin 3) := pathGraph 3
    let S : Fin 3 → Finset (Fin 2) := ![({0, 1} : Finset (Fin 2)), {1}, {0, 1}]
    let T : Fin 2 → G.Subgraph := fun _ ↦ G.toSubgraph G le_rfl
    IsWellFormulated S ∧
      IsMixedVariable S ∧
      IsNonConnectedVariable G S ∧
      (∀ l : Fin 2, IsSteinerTree G (varNodes S l) (T l)) ∧
      (∀ l : Fin 2, (enlargedVarSubgraph G S T l).Connected) := by
  intro G S T
  have hT : ∀ l : Fin 2, IsSteinerTree G (varNodes S l) (T l) := fun l ↦
    ⟨fun _ _ ↦ Set.mem_univ _,
      (Subgraph.spanningCoeEquivCoeOfSpanning (T l)
        (SimpleGraph.toSubgraph.isSpanning G le_rfl)).symm.isTree_iff.mpr
        (isTree_pathGraph.mpr (by decide))⟩
  refine ⟨?_, ?_, ?_, hT, enlargedVarSubgraph_connected G S T fun l _ ↦ hT l⟩
  · intro l; fin_cases l <;> exact ⟨0, by decide⟩
  · refine ⟨⟨1, fun p ↦ by fin_cases p <;> decide⟩, ⟨0, fun h ↦ ?_⟩⟩
    have h1 : (0 : Fin 2) ∈ S 1 := h 1
    simp [S] at h1
  · rw [isNonConnectedVariable_iff]
    refine ⟨0, fun hconn ↦ ?_⟩
    obtain ⟨w⟩ := hconn ⟨0, mem_varNodes.mpr (by decide)⟩ ⟨2, mem_varNodes.mpr (by decide)⟩
    cases w with
    | cons hadj _ =>
      rename_i u _
      rcases u with ⟨u, hu⟩
      fin_cases u
      · exact G.loopless.irrefl 0 hadj
      · simp [S] at hu
      · simp [G, pathGraph_adj] at hadj

end Witnesses

end Papers.arxiv_1312_0263
