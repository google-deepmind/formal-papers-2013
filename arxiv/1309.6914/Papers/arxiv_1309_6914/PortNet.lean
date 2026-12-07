module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Buliga, "Chemical concrete machine",
   arXiv:1309.6914 (v1), https://arxiv.org/abs/1309.6914. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1309_6914.NestedTrace

/-!
# Locally Planar Port Graphs and Elementary Molecules of the Chemical Concrete Machine

This module formalizes the core graph carrier and elementary molecules of Definition 2.1
of Marius Buliga, *Chemical concrete machine* (`arXiv:1309.6914v1`), under standard Lean axioms:

1. **Node kinds and cyclic port arities (`NodeKind`)**:
   The five essential molecules (`app`, `fanOut`, `fanIn`, `abs`, `terminal`) together with
   user-specified `"other molecules"` `atom label i o` of arbitrary incoming valence `i` and
   outgoing valence `o`, with fixed cyclic port indexing matching `convention_1.jpg` and
   `ess_101.jpg`.
2. **Locally planar port-graph molecules and isomorphism (`Mol`, `MolIso`)**:
   Finite directed port graphs with `m` free incoming arrows, `n` free outgoing arrows, `numNodes`
   typed nodes, an orientation-preserving bijection `wire` from boundary inputs and node outgoing
   ports to boundary outputs and node incoming ports, and `loops` closed `0`-node loops, together
   with node-relabeling isomorphism `MolIso`.
3. **Elementary and essential molecules**:
   Empty, loop, free-arrow, permutation, and single-node essential molecules (`ess_101.jpg`,
   `convention_1.jpg`), together with purity (`Mol.IsPure`) and node-counting (`Mol.countNodes`)
   invariants under `MolIso`.

## Main declarations

- `Papers.«arxiv-1309.6914».NodeKind`, `Papers.«arxiv-1309.6914».Mol`,
  `Papers.«arxiv-1309.6914».MolIso`, `Papers.«arxiv-1309.6914».molIsoSetoid`:
  node kinds, locally planar port-graph molecules, and port-preserving graph isomorphism.
- `Papers.«arxiv-1309.6914».Mol.countNodes`, `Papers.«arxiv-1309.6914».Mol.IsPure`,
  `Papers.«arxiv-1309.6914».MolIso.countNodes_eq`, `Papers.«arxiv-1309.6914».MolIso.isPure_iff`:
  isomorphism-invariant node-type counts and pure-CCM predicate.
- `Papers.«arxiv-1309.6914».emptyMol`, `Papers.«arxiv-1309.6914».loopMol`,
  `Papers.«arxiv-1309.6914».idWire`, `Papers.«arxiv-1309.6914».appNode`,
  `Papers.«arxiv-1309.6914».fanOutNode`, `Papers.«arxiv-1309.6914».fanInNode`,
  `Papers.«arxiv-1309.6914».absNode`, `Papers.«arxiv-1309.6914».terminalNode`,
  `Papers.«arxiv-1309.6914».atomNode`: elementary and essential molecules (`ess_101.jpg`,
  `convention_1.jpg`).

## Source correspondence

- `concrete_machine.tex` (Definition 2.1, `ess_101.jpg`,
  `convention_1.jpg`, `ess_2.jpg`): set `MOLECULES` of locally planar directed port graphs built
  from essential nodes, user-specified nodes, free arrows, disconnected components, and loops
  (`arXiv:1309.6914v1`).
-/

namespace Papers.arxiv_1309_6914

public section

universe u v

section NodesAndMolecules

/-- Node kinds of a Chemical Concrete Machine molecule (Definition 2.1, `ess_101.jpg`,
`convention_1.jpg`), parameterized by a type `α` of labels for user-specified `"other molecules"`
with arbitrary incoming and outgoing valences. -/
inductive NodeKind (α : Type u) : Type u
  /-- Green application node (`[α]` gate): `2` incoming (`0 = fun`, `1 = arg`), `1` outgoing. -/
  | app : NodeKind α
  /-- Green fan-out node (`[Y]` gate): `1` incoming, `2` outgoing (`0 = left`, `1 = right`). -/
  | fanOut : NodeKind α
  /-- Red fan-in node (`ε` replacement): `2` incoming (`0 = left`, `1 = right`), `1` outgoing. -/
  | fanIn : NodeKind α
  /-- Red abstraction node (`[λ]` gate): `1` incoming (`0 = body`), `2` outgoing
  (`0 = main`, `1 = bound var`). -/
  | abs : NodeKind α
  /-- Univalent termination node (`⊥` gate): `1` incoming, `0` outgoing. -/
  | terminal : NodeKind α
  /-- User-specified `"other molecule"` node with `inPorts` incoming and `outPorts` outgoing
  ports. -/
  | atom (label : α) (inPorts outPorts : ℕ) : NodeKind α
  deriving DecidableEq, Repr

namespace NodeKind

/-- Number of incoming arrow ports of a node kind. -/
@[expose] def inArity {α : Type u} : NodeKind α → ℕ
  | .app => 2
  | .fanOut => 1
  | .fanIn => 2
  | .abs => 1
  | .terminal => 1
  | .atom _ i _ => i

/-- Number of outgoing arrow ports of a node kind. -/
@[expose] def outArity {α : Type u} : NodeKind α → ℕ
  | .app => 1
  | .fanOut => 2
  | .fanIn => 1
  | .abs => 2
  | .terminal => 0
  | .atom _ _ o => o

/-- Returns `true` iff the node kind is one of the five pure CCM essential node kinds. -/
@[expose] def isPure {α : Type u} : NodeKind α → Bool
  | .atom _ _ _ => false
  | _ => true

/-- Functorial relabeling of user-specified `"other molecule"` labels. -/
@[expose] def map {α : Type u} {β : Type v} (f : α → β) : NodeKind α → NodeKind β
  | .app => .app
  | .fanOut => .fanOut
  | .fanIn => .fanIn
  | .abs => .abs
  | .terminal => .terminal
  | .atom a i o => .atom (f a) i o

@[simp] lemma inArity_app {α : Type u} : (app : NodeKind α).inArity = 2 := rfl
@[simp] lemma inArity_fanOut {α : Type u} : (fanOut : NodeKind α).inArity = 1 := rfl
@[simp] lemma inArity_fanIn {α : Type u} : (fanIn : NodeKind α).inArity = 2 := rfl
@[simp] lemma inArity_abs {α : Type u} : (abs : NodeKind α).inArity = 1 := rfl
@[simp] lemma inArity_terminal {α : Type u} : (terminal : NodeKind α).inArity = 1 := rfl
@[simp] lemma inArity_atom {α : Type u} (a : α) (i o : ℕ) : (atom a i o).inArity = i := rfl

@[simp] lemma outArity_app {α : Type u} : (app : NodeKind α).outArity = 1 := rfl
@[simp] lemma outArity_fanOut {α : Type u} : (fanOut : NodeKind α).outArity = 2 := rfl
@[simp] lemma outArity_fanIn {α : Type u} : (fanIn : NodeKind α).outArity = 1 := rfl
@[simp] lemma outArity_abs {α : Type u} : (abs : NodeKind α).outArity = 2 := rfl
@[simp] lemma outArity_terminal {α : Type u} : (terminal : NodeKind α).outArity = 0 := rfl
@[simp] lemma outArity_atom {α : Type u} (a : α) (i o : ℕ) : (atom a i o).outArity = o := rfl

@[simp] lemma isPure_app {α : Type u} : (app : NodeKind α).isPure = true := rfl
@[simp] lemma isPure_fanOut {α : Type u} : (fanOut : NodeKind α).isPure = true := rfl
@[simp] lemma isPure_fanIn {α : Type u} : (fanIn : NodeKind α).isPure = true := rfl
@[simp] lemma isPure_abs {α : Type u} : (abs : NodeKind α).isPure = true := rfl
@[simp] lemma isPure_terminal {α : Type u} : (terminal : NodeKind α).isPure = true := rfl
@[simp] lemma isPure_atom {α : Type u} (a : α) (i o : ℕ) : (atom a i o).isPure = false := rfl

@[simp]
lemma inArity_map {α : Type u} {β : Type v} (f : α → β) (k : NodeKind α) :
    (k.map f).inArity = k.inArity := by
  cases k <;> rfl

@[simp]
lemma outArity_map {α : Type u} {β : Type v} (f : α → β) (k : NodeKind α) :
    (k.map f).outArity = k.outArity := by
  cases k <;> rfl

end NodeKind

/-- Dependent sum of outgoing node ports `(v, p)` for a node family `node : Fin k → NodeKind α`. -/
abbrev NodeOutPort {α : Type u} {k : ℕ} (node : Fin k → NodeKind α) : Type :=
  Σ v : Fin k, Fin (node v).outArity

/-- Dependent sum of incoming node ports `(v, p)` for a node family `node : Fin k → NodeKind α`. -/
abbrev NodeInPort {α : Type u} {k : ℕ} (node : Fin k → NodeKind α) : Type :=
  Σ v : Fin k, Fin (node v).inArity

/-- Extensionality helper for `Σ v : Fin k, Fin (f v)` via index and `Fin.val` equality. -/
theorem sigma_fin_ext {k : ℕ} {f : Fin k → ℕ} {p q : Σ v : Fin k, Fin (f v)}
    (h₁ : p.1 = q.1) (h₂ : p.2.1 = q.2.1) : p = q := by
  rcases p with ⟨v₁, j₁⟩
  rcases q with ⟨v₂, j₂⟩
  dsimp at h₁ h₂
  subst h₁
  exact congrArg (Sigma.mk v₁) (Fin.ext h₂)

/-- Definition 2.1 (label: `defmol`, `concrete_machine.tex:332-334`): Chemical Concrete Machine
molecule with `m` free incoming arrows and `n` free outgoing arrows over user-atom alphabet `α`.
Each directed arrow connects a free incoming boundary port (`Fin m`) or node outgoing port
(`NodeOutPort node`) bijectively to a free outgoing boundary port (`Fin n`) or node incoming port
(`NodeInPort node`), supplemented by `loops` closed `0`-node directed loops. -/
structure Mol (α : Type u) (m n : ℕ) : Type u where
  /-- Number of nodes in the molecule. -/
  numNodes : ℕ
  /-- Node kind of each node `v : Fin numNodes`. -/
  node : Fin numNodes → NodeKind α
  /-- Orientation-preserving port-wiring bijection. -/
  wire : (Fin m ⊕ NodeOutPort node) ≃ (Fin n ⊕ NodeInPort node)
  /-- Count of nodeless closed directed loops. -/
  loops : ℕ

/-- Bijection between outgoing node ports induced by a node bijection `σ` preserving `NodeKind`. -/
@[expose] def nodeOutEquiv {α : Type u} {k₁ k₂ : ℕ}
    {n₁ : Fin k₁ → NodeKind α} {n₂ : Fin k₂ → NodeKind α}
    (σ : Fin k₁ ≃ Fin k₂) (hnode : ∀ v, n₂ (σ v) = n₁ v) :
    NodeOutPort n₁ ≃ NodeOutPort n₂ where
  toFun p := ⟨σ p.1, Fin.cast (congrArg NodeKind.outArity (hnode p.1).symm) p.2⟩
  invFun q :=
    ⟨σ.symm q.1,
      Fin.cast (by rw [← hnode (σ.symm q.1), σ.apply_symm_apply]) q.2⟩
  left_inv p := sigma_fin_ext (σ.symm_apply_apply p.1) rfl
  right_inv q := sigma_fin_ext (σ.apply_symm_apply q.1) rfl

/-- Bijection between incoming node ports induced by a node bijection `σ` preserving `NodeKind`. -/
@[expose] def nodeInEquiv {α : Type u} {k₁ k₂ : ℕ}
    {n₁ : Fin k₁ → NodeKind α} {n₂ : Fin k₂ → NodeKind α}
    (σ : Fin k₁ ≃ Fin k₂) (hnode : ∀ v, n₂ (σ v) = n₁ v) :
    NodeInPort n₁ ≃ NodeInPort n₂ where
  toFun p := ⟨σ p.1, Fin.cast (congrArg NodeKind.inArity (hnode p.1).symm) p.2⟩
  invFun q :=
    ⟨σ.symm q.1,
      Fin.cast (by rw [← hnode (σ.symm q.1), σ.apply_symm_apply]) q.2⟩
  left_inv p := sigma_fin_ext (σ.symm_apply_apply p.1) rfl
  right_inv q := sigma_fin_ext (σ.apply_symm_apply q.1) rfl

@[simp]
lemma nodeOutEquiv_fst {α : Type u} {k₁ k₂ : ℕ}
    {n₁ : Fin k₁ → NodeKind α} {n₂ : Fin k₂ → NodeKind α}
    (σ : Fin k₁ ≃ Fin k₂) (hnode : ∀ v, n₂ (σ v) = n₁ v) (p : NodeOutPort n₁) :
    (nodeOutEquiv σ hnode p).1 = σ p.1 := rfl

@[simp]
lemma nodeInEquiv_fst {α : Type u} {k₁ k₂ : ℕ}
    {n₁ : Fin k₁ → NodeKind α} {n₂ : Fin k₂ → NodeKind α}
    (σ : Fin k₁ ≃ Fin k₂) (hnode : ∀ v, n₂ (σ v) = n₁ v) (p : NodeInPort n₁) :
    (nodeInEquiv σ hnode p).1 = σ p.1 := rfl

/-- Port-preserving isomorphism between two molecules `M₁, M₂ : Mol α m n` fixing boundary ports:
equal counts of closed `0`-node loops together with a `NodeKind`-preserving node bijection
intertwining `M₁.wire` and `M₂.wire`. -/
@[expose] def MolIso {α : Type u} {m n : ℕ} (M₁ M₂ : Mol α m n) : Prop :=
  M₁.loops = M₂.loops ∧
  ∃ (σ : Fin M₁.numNodes ≃ Fin M₂.numNodes) (hnode : ∀ v, M₂.node (σ v) = M₁.node v),
    ∀ x, ((Equiv.refl (Fin n)).sumCongr (nodeInEquiv σ hnode)) (M₁.wire x) =
      M₂.wire (((Equiv.refl (Fin m)).sumCongr (nodeOutEquiv σ hnode)) x)

/-- Definitional expansion of `MolIso`. -/
lemma molIso_def {α : Type u} {m n : ℕ} (M₁ M₂ : Mol α m n) :
    MolIso M₁ M₂ =
      (M₁.loops = M₂.loops ∧
      ∃ (σ : Fin M₁.numNodes ≃ Fin M₂.numNodes) (hnode : ∀ v, M₂.node (σ v) = M₁.node v),
        ∀ x, ((Equiv.refl (Fin n)).sumCongr (nodeInEquiv σ hnode)) (M₁.wire x) =
          M₂.wire (((Equiv.refl (Fin m)).sumCongr (nodeOutEquiv σ hnode)) x)) := rfl

/-- Characterization of `MolIso`. -/
lemma molIso_iff {α : Type u} {m n : ℕ} {M₁ M₂ : Mol α m n} :
    MolIso M₁ M₂ ↔
      M₁.loops = M₂.loops ∧
      ∃ (σ : Fin M₁.numNodes ≃ Fin M₂.numNodes) (hnode : ∀ v, M₂.node (σ v) = M₁.node v),
        ∀ x, ((Equiv.refl (Fin n)).sumCongr (nodeInEquiv σ hnode)) (M₁.wire x) =
          M₂.wire (((Equiv.refl (Fin m)).sumCongr (nodeOutEquiv σ hnode)) x) := Iff.rfl

namespace MolIso

/-- Reflexivity of `MolIso`. -/
theorem refl {α : Type u} {m n : ℕ} (M : Mol α m n) : MolIso M M := by
  have hnode : ∀ v : Fin M.numNodes, M.node (Equiv.refl (Fin M.numNodes) v) = M.node v :=
    fun _ ↦ rfl
  refine ⟨rfl, Equiv.refl (Fin M.numNodes), hnode, fun x ↦ ?_⟩
  have hout : nodeOutEquiv (Equiv.refl (Fin M.numNodes)) hnode =
      Equiv.refl (NodeOutPort M.node) := by
    ext p : 1
    exact sigma_fin_ext rfl rfl
  have hin : nodeInEquiv (Equiv.refl (Fin M.numNodes)) hnode =
      Equiv.refl (NodeInPort M.node) := by
    ext p : 1
    exact sigma_fin_ext rfl rfl
  simp [hout, hin]

/-- Symmetry of `MolIso`. -/
theorem symm {α : Type u} {m n : ℕ} {M₁ M₂ : Mol α m n} (h : MolIso M₁ M₂) : MolIso M₂ M₁ := by
  rcases h with ⟨hloops, σ, hnode, hwire⟩
  have hnode' : ∀ v, M₁.node (σ.symm v) = M₂.node v := fun v ↦ by
    have := hnode (σ.symm v)
    simpa using this.symm
  refine ⟨hloops.symm, σ.symm, hnode', fun y ↦ ?_⟩
  have hout : nodeOutEquiv σ.symm hnode' = (nodeOutEquiv σ hnode).symm := by
    ext p : 1
    exact sigma_fin_ext rfl rfl
  have hin : nodeInEquiv σ.symm hnode' = (nodeInEquiv σ hnode).symm := by
    ext p : 1
    exact sigma_fin_ext rfl rfl
  rw [hout, hin]
  let eOut := (Equiv.refl (Fin m)).sumCongr (nodeOutEquiv σ hnode)
  let eIn := (Equiv.refl (Fin n)).sumCongr (nodeInEquiv σ hnode)
  change eIn.symm (M₂.wire y) = M₁.wire (eOut.symm y)
  have hy := hwire (eOut.symm y)
  change eIn (M₁.wire (eOut.symm y)) = M₂.wire (eOut (eOut.symm y)) at hy
  rw [eOut.apply_symm_apply] at hy
  exact eIn.symm_apply_eq.mpr hy.symm

/-- Transitivity of `MolIso`. -/
theorem trans {α : Type u} {m n : ℕ} {M₁ M₂ M₃ : Mol α m n}
    (h₁₂ : MolIso M₁ M₂) (h₂₃ : MolIso M₂ M₃) : MolIso M₁ M₃ := by
  rcases h₁₂ with ⟨hl₁₂, σ₁₂, hn₁₂, hw₁₂⟩
  rcases h₂₃ with ⟨hl₂₃, σ₂₃, hn₂₃, hw₂₃⟩
  have hn₁₃ : ∀ v, M₃.node ((σ₁₂.trans σ₂₃) v) = M₁.node v := fun v ↦
    (hn₂₃ (σ₁₂ v)).trans (hn₁₂ v)
  refine ⟨hl₁₂.trans hl₂₃, σ₁₂.trans σ₂₃, hn₁₃, fun x ↦ ?_⟩
  have hout : nodeOutEquiv (σ₁₂.trans σ₂₃) hn₁₃ =
      (nodeOutEquiv σ₁₂ hn₁₂).trans (nodeOutEquiv σ₂₃ hn₂₃) := by
    ext p : 1
    exact sigma_fin_ext rfl rfl
  have hin : nodeInEquiv (σ₁₂.trans σ₂₃) hn₁₃ =
      (nodeInEquiv σ₁₂ hn₁₂).trans (nodeInEquiv σ₂₃ hn₂₃) := by
    ext p : 1
    exact sigma_fin_ext rfl rfl
  rw [hout, hin]
  have h1 := hw₁₂ x
  have h2 := hw₂₃ (((Equiv.refl (Fin m)).sumCongr (nodeOutEquiv σ₁₂ hn₁₂)) x)
  calc
    ((Equiv.refl (Fin n)).sumCongr ((nodeInEquiv σ₁₂ hn₁₂).trans (nodeInEquiv σ₂₃ hn₂₃)))
        (M₁.wire x)
      = ((Equiv.refl (Fin n)).sumCongr (nodeInEquiv σ₂₃ hn₂₃))
          (((Equiv.refl (Fin n)).sumCongr (nodeInEquiv σ₁₂ hn₁₂)) (M₁.wire x)) := by
          cases h : M₁.wire x <;> rfl
    _ = ((Equiv.refl (Fin n)).sumCongr (nodeInEquiv σ₂₃ hn₂₃))
          (M₂.wire (((Equiv.refl (Fin m)).sumCongr (nodeOutEquiv σ₁₂ hn₁₂)) x)) := by rw [h1]
    _ = M₃.wire (((Equiv.refl (Fin m)).sumCongr (nodeOutEquiv σ₂₃ hn₂₃))
          (((Equiv.refl (Fin m)).sumCongr (nodeOutEquiv σ₁₂ hn₁₂)) x)) := h2
    _ = M₃.wire (((Equiv.refl (Fin m)).sumCongr
          ((nodeOutEquiv σ₁₂ hn₁₂).trans (nodeOutEquiv σ₂₃ hn₂₃))) x) := by
          cases x <;> rfl

/-- Isomorphic molecules have equal closed `0`-node loop counts. -/
theorem loops_eq {α : Type u} {m n : ℕ} {M₁ M₂ : Mol α m n} (h : MolIso M₁ M₂) :
    M₁.loops = M₂.loops := h.1

/-- Isomorphic molecules have equal total node counts. -/
theorem numNodes_eq {α : Type u} {m n : ℕ} {M₁ M₂ : Mol α m n} (h : MolIso M₁ M₂) :
    M₁.numNodes = M₂.numNodes := by
  rcases h with ⟨_, σ, _, _⟩
  simpa using Fintype.card_congr σ

end MolIso

/-- Setoid of molecules up to port-preserving isomorphism `MolIso`. -/
@[expose, instance_reducible]
def molIsoSetoid (α : Type u) (m n : ℕ) : Setoid (Mol α m n) where
  r := MolIso
  iseqv := ⟨MolIso.refl, MolIso.symm, MolIso.trans⟩

/-- Count of nodes in `M` satisfying a boolean predicate `pred : NodeKind α → Bool`. -/
@[expose] def Mol.countNodes {α : Type u} {m n : ℕ}
    (pred : NodeKind α → Bool) (M : Mol α m n) : ℕ :=
  (Finset.univ.filter fun v : Fin M.numNodes ↦ pred (M.node v)).card

/-- Definitional expansion of `Mol.countNodes`. -/
lemma Mol.countNodes_def {α : Type u} {m n : ℕ} (pred : NodeKind α → Bool) (M : Mol α m n) :
    M.countNodes pred = (Finset.univ.filter fun v : Fin M.numNodes ↦ pred (M.node v)).card := rfl

/-- Invariance of `Mol.countNodes` under `MolIso`. -/
theorem MolIso.countNodes_eq {α : Type u} {m n : ℕ} (pred : NodeKind α → Bool)
    {M₁ M₂ : Mol α m n} (h : MolIso M₁ M₂) :
    M₁.countNodes pred = M₂.countNodes pred := by
  rcases h with ⟨_, σ, hnode, _⟩
  rw [Mol.countNodes_def, Mol.countNodes_def]
  refine Finset.card_bij (fun v _ ↦ σ v) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rwa [hnode v]
  · intro a _ b _ hab
    exact σ.injective hab
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨σ.symm w, ?_, σ.apply_symm_apply w⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hn := hnode (σ.symm w)
    rw [σ.apply_symm_apply] at hn
    rwa [← hn]

/-- Predicate stating that a molecule uses only the five essential CCM node kinds (zero `atom`
nodes). -/
@[expose] def Mol.IsPure {α : Type u} {m n : ℕ} (M : Mol α m n) : Prop :=
  ∀ v : Fin M.numNodes, (M.node v).isPure = true

/-- Characterization of `Mol.IsPure`. -/
lemma Mol.isPure_iff {α : Type u} {m n : ℕ} {M : Mol α m n} :
    M.IsPure ↔ ∀ v : Fin M.numNodes, (M.node v).isPure = true := Iff.rfl

/-- Invariance of `Mol.IsPure` under `MolIso`. -/
theorem MolIso.isPure_iff {α : Type u} {m n : ℕ} {M₁ M₂ : Mol α m n} (h : MolIso M₁ M₂) :
    M₁.IsPure ↔ M₂.IsPure := by
  rcases h with ⟨_, σ, hnode, _⟩
  constructor
  · intro hp w
    have hw := hp (σ.symm w)
    have hn := hnode (σ.symm w)
    rw [σ.apply_symm_apply] at hn
    rwa [hn]
  · intro hp v
    have hw := hp (σ v)
    rwa [hnode v] at hw

end NodesAndMolecules

section ElementaryMolecules

/-- Pure wire-permutation molecule with `0` nodes and `0` loops induced by `e : Fin m ≃ Fin n`. -/
@[expose] def permMol {α : Type u} {m n : ℕ} (e : Fin m ≃ Fin n) : Mol α m n where
  numNodes := 0
  node := Fin.elim0
  wire := e.sumCongr
    { toFun := fun p ↦ Fin.elim0 p.1
      invFun := fun p ↦ Fin.elim0 p.1
      left_inv := fun p ↦ Fin.elim0 p.1
      right_inv := fun p ↦ Fin.elim0 p.1 }
  loops := 0

/-- Empty `0 → 0` molecule with `0` nodes and `0` loops. -/
@[expose] def emptyMol {α : Type u} : Mol α 0 0 :=
  permMol (Equiv.refl (Fin 0))

/-- Closed `0 → 0` molecule consisting of `c` nodeless loops (`ess_101.jpg` row 2). -/
@[expose] def loopsMol {α : Type u} (c : ℕ) : Mol α 0 0 :=
  { emptyMol with loops := c }

/-- Single nodeless closed loop (`ess_101.jpg` row 2, `convention_5.jpg`). -/
@[expose] def loopMol {α : Type u} : Mol α 0 0 :=
  loopsMol 1

/-- Identity molecule consisting of `m` parallel free arrows (`0` nodes, `0` loops). -/
@[expose] def idMol {α : Type u} (m : ℕ) : Mol α m m :=
  permMol (Equiv.refl (Fin m))

/-- Single free arrow `1 → 1` (`ess_101.jpg` row 2). -/
@[expose] def idWire {α : Type u} : Mol α 1 1 :=
  idMol 1

/-- Crossing / transposition of two free arrows `2 → 2`. -/
@[expose] def swapMol {α : Type u} : Mol α 2 2 :=
  permMol (Equiv.swap (0 : Fin 2) (1 : Fin 2))

/-- Single-node molecule wrapping `k : NodeKind α` with its boundary arrows in canonical port
order. -/
@[expose] def singleNodeMol {α : Type u} (k : NodeKind α) : Mol α k.inArity k.outArity where
  numNodes := 1
  node := fun _ ↦ k
  wire :=
    { toFun := fun x ↦ match x with
        | .inl i => .inr ⟨0, i⟩
        | .inr ⟨_, j⟩ => .inl j
      invFun := fun y ↦ match y with
        | .inl j => .inr ⟨0, j⟩
        | .inr ⟨_, i⟩ => .inl i
      left_inv := fun x ↦ by
        rcases x with i | ⟨v, j⟩
        · rfl
        · have hv : v = 0 := Fin.ext (by omega)
          subst hv
          rfl
      right_inv := fun y ↦ by
        rcases y with j | ⟨v, i⟩
        · rfl
        · have hv : v = 0 := Fin.ext (by omega)
          subst hv
          rfl }
  loops := 0

/-- Essential green `application` molecule (`2 → 1`, `convention_1.jpg` row 1). -/
@[expose] def appNode {α : Type u} : Mol α 2 1 := singleNodeMol .app

/-- Essential green `fan-out` molecule (`1 → 2`, `convention_1.jpg` row 2). -/
@[expose] def fanOutNode {α : Type u} : Mol α 1 2 := singleNodeMol .fanOut

/-- Essential red `fan-in` molecule (`2 → 1`, `convention_1.jpg` row 3). -/
@[expose] def fanInNode {α : Type u} : Mol α 2 1 := singleNodeMol .fanIn

/-- Essential red `abstraction` molecule (`1 → 2`, `convention_1.jpg` row 4). -/
@[expose] def absNode {α : Type u} : Mol α 1 2 := singleNodeMol .abs

/-- Essential `terminal` molecule (`1 → 0`, `convention_1.jpg` row 5). -/
@[expose] def terminalNode {α : Type u} : Mol α 1 0 := singleNodeMol .terminal

/-- Single user-specified `"other molecule"` node (`i → o`, Definition 2.1). -/
@[expose] def atomNode {α : Type u} (a : α) (i o : ℕ) : Mol α i o :=
  singleNodeMol (.atom a i o)

@[simp]
lemma permMol_isPure {α : Type u} {m n : ℕ} (e : Fin m ≃ Fin n) :
    (permMol (α := α) e).IsPure :=
  fun v ↦ Fin.elim0 v

@[simp] lemma emptyMol_isPure {α : Type u} : (emptyMol (α := α)).IsPure := fun v ↦ Fin.elim0 v
@[simp] lemma loopsMol_isPure {α : Type u} (c : ℕ) : (loopsMol (α := α) c).IsPure :=
  fun v ↦ Fin.elim0 v
@[simp] lemma loopMol_isPure {α : Type u} : (loopMol (α := α)).IsPure := fun v ↦ Fin.elim0 v
@[simp] lemma idMol_isPure {α : Type u} (m : ℕ) : (idMol (α := α) m).IsPure := fun v ↦ Fin.elim0 v
@[simp] lemma idWire_isPure {α : Type u} : (idWire (α := α)).IsPure := fun v ↦ Fin.elim0 v
@[simp] lemma swapMol_isPure {α : Type u} : (swapMol (α := α)).IsPure := fun v ↦ Fin.elim0 v

@[simp] lemma appNode_isPure {α : Type u} : (appNode (α := α)).IsPure := fun _ ↦ rfl
@[simp] lemma fanOutNode_isPure {α : Type u} : (fanOutNode (α := α)).IsPure := fun _ ↦ rfl
@[simp] lemma fanInNode_isPure {α : Type u} : (fanInNode (α := α)).IsPure := fun _ ↦ rfl
@[simp] lemma absNode_isPure {α : Type u} : (absNode (α := α)).IsPure := fun _ ↦ rfl
@[simp] lemma terminalNode_isPure {α : Type u} : (terminalNode (α := α)).IsPure := fun _ ↦ rfl

end ElementaryMolecules

end

end Papers.arxiv_1309_6914
