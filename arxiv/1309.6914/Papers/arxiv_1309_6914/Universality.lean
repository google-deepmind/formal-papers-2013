module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Buliga, "Chemical concrete machine",
   arXiv:1309.6914 (v1), https://arxiv.org/abs/1309.6914. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1309_6914.BCKWReductions
public import Papers.arxiv_1309_6914.GarbMultiplier

import Papers.arxiv_1309_6914.ZipperRedex

/-!
# Turing Universality, `GLOBAL FAN-OUT` Elimination, and $W'$ vs. $W$

This module completes the core Turing universality formalization of Section 4
(*"Using the chemical concrete machine (II). Turing universality"*,
`concrete_machine.tex:585–755`, `global_fanout.jpg`, `ad_1.jpg`, `bckw_2.jpg`–`bckw_8.jpg`,
`bckw_1111.jpg`) of Marius Buliga, *Chemical concrete machine* (`arXiv:1309.6914v1`), under standard
Lean axioms (see `Conditionals.lean` for the `UniqueBetaRedex` analysis of `IFTHENELSE`):

1. **Atom preservation and pure CCM combinator classes (`isAtomKind`,
   `countNodes_isAtomKind_of_forwardReduces`, `not_isMultiplier_atomNode`, `IsSyntacticCombinator`,
   `IsCombinatorMol`, `bGarb`, `not_isMultiplier_bGarb`,
   `exists_isCombinatorMol_not_isMultiplier`)**:
   Local CCM enzymes preserve user `"other molecule"` (`atom`) node counts, so `atomNode` molecules
   are not multipliers, whereas every syntactic combinator is pure and a multiplier, and every
   combinator molecule (Definition 4.1) reduces via `ForwardGarbReduces` from a syntactic
   combinator (while reduced combinator molecules retaining `GARB` such as `bGarb` need not be
   literal multipliers).
2. **Elimination of `GLOBAL FAN-OUT` (`globalFanOut_eliminated_of_isMultiplier`,
   `globalFanOut_cospan_of_isCombinatorMol`)**:
   Replaces `GLOBAL FAN-OUT` (`global_fanout.jpg`) on any multiplier inside an arbitrary context
   `plug C ·` by finite local forward CCM moves, and gives an explicit local `ForwardGarbReduces`
   cospan for every `IsCombinatorMol`.
3. **Simulation of Curry's $B, C, K, W$ system and non-collapse (`ofBCKWTerm`,
   `forwardGarbReduces_of_bckwReduces`, `bckwQuotAlgebra`, `nontrivial_quot_bckwStep`,
   `not_joinable_ofBCKWTerm_k_b`, `ccm_bckw_universality`)**:
   Establishes Theorem 4.2 faithfully on `BCKWTerm` and `BCKWAlgebra`.
4. **`wPrimeMol` vs. `wMol` separation**:
   Separates the self-application combinator `wPrimeMol` drawn in `bckw_2.jpg` row 3 from Curry's
   `wMol` both dynamically on CCM molecules (`falseMol_not_joinable_trace_absNode`) and
   algebraically in every nontrivial `BCKWAlgebra` (`wPrime_ne_wComb_bckwAlgebra`).

## Source correspondence

- `concrete_machine.tex` (Section 4, lines 585–755,
  Definition 4.1, Theorem 4.2, `global_fanout.jpg`, `bckw_2.jpg`, `ad.jpg`, `bckw_1111.jpg`):
  Turing universality via $B, C, K, W$ and `GLOBAL FAN-OUT` elimination (`arXiv:1309.6914v1`).

## Formalization notes

- **Definition 4.1 (`IsSyntacticCombinator` vs. `IsCombinatorMol`,
  `concrete_machine.tex:600-614`)**:
  Literal `IsMultiplier` (`IsSyntacticCombinator.isMultiplier`) and direct local `GLOBAL FAN-OUT`
  elimination (`globalFanOut_eliminated_of_syntactic`) hold for syntactic combinators
  (`IsSyntacticCombinator`, clauses 1–2), whereas Definition 4.1's reduction-closed class
  `IsCombinatorMol` (clause 3) contains reduced molecules such as
  `bGarb := tensor kMol (comp kMol terminalNode)` that fail literal `IsMultiplier`
  (`not_isMultiplier_bGarb`, `exists_isCombinatorMol_not_isMultiplier`) and instead admit the local
  `ForwardGarbReduces` cospan `globalFanOut_cospan_of_isCombinatorMol`.
- **`W'` vs. Curry's `W` (`bckw_2.jpg` row 3, `concrete_machine.tex:596`)**:
  `wPrimeMol_eval_k_i_forwardReduces`, `wMol_eval_k_i_forwardGarbReduces`,
  `falseMol_not_joinable_trace_absNode`, and `wPrime_ne_wComb_bckwAlgebra` prove that `wPrimeMol`
  ($W' f x = f (x x)$) is strictly distinct from Curry's $W$ combinator `wMol` ($W f x = f x x$).

## Main declarations

- `Papers.«arxiv-1309.6914».isAtomKind`, `Papers.«arxiv-1309.6914».not_isMultiplier_atomNode`,
  `Papers.«arxiv-1309.6914».Mol.IsPure.of_forwardGarbReduces`:
  atom preservation and non-multiplier proof for user-defined `"other molecules"`.
- `Papers.«arxiv-1309.6914».IsSyntacticCombinator`, `Papers.«arxiv-1309.6914».IsCombinatorMol`,
  `Papers.«arxiv-1309.6914».bGarb`, `Papers.«arxiv-1309.6914».not_isMultiplier_bGarb`,
  `Papers.«arxiv-1309.6914».exists_isCombinatorMol_not_isMultiplier`,
  `Papers.«arxiv-1309.6914».globalFanOut_eliminated_of_isMultiplier`,
  `Papers.«arxiv-1309.6914».globalFanOut_cospan_of_isCombinatorMol`:
  combinator molecule classes (Definition 4.1), reduced non-multiplier witness, and
  `GLOBAL FAN-OUT` (`global_fanout.jpg`) elimination.
- `Papers.«arxiv-1309.6914».ofBCKWTerm`,
  `Papers.«arxiv-1309.6914».forwardGarbReduces_of_bckwReduces`,
  `Papers.«arxiv-1309.6914».bckwQuotAlgebra`, `Papers.«arxiv-1309.6914».nontrivial_quot_bckwStep`,
  `Papers.«arxiv-1309.6914».isCombinatorilyComplete_quot_bckwStep`,
  `Papers.«arxiv-1309.6914».not_joinable_ofBCKWTerm_k_b`,
  `Papers.«arxiv-1309.6914».ccm_bckw_universality`:
  Turing universality via $B, C, K, W$ simulation and non-collapse (Theorem 4.2).
- `Papers.«arxiv-1309.6914».wPrimeMol_eval_k_i_forwardReduces`,
  `Papers.«arxiv-1309.6914».wMol_eval_k_i_forwardGarbReduces`,
  `Papers.«arxiv-1309.6914».falseMol_not_joinable_trace_absNode`,
  `Papers.«arxiv-1309.6914».wPrime_ne_wComb_bckwAlgebra`:
  dynamical and algebraic separation of `wPrimeMol` ($W'$) and Curry's `wMol` ($W$).
-/

namespace Papers.arxiv_1309_6914

public section

universe u

section AtomAndPurityPreservation

/-- Boolean indicator detecting user-specified `"other molecule"` (`atom`) nodes. -/
@[expose] def isAtomKind {α : Type u} : NodeKind α → Bool
  | .atom _ _ _ => true
  | _ => false

@[simp] lemma isAtomKind_app {α : Type u} : isAtomKind (.app : NodeKind α) = false := rfl
@[simp] lemma isAtomKind_fanOut {α : Type u} : isAtomKind (.fanOut : NodeKind α) = false := rfl
@[simp] lemma isAtomKind_fanIn {α : Type u} : isAtomKind (.fanIn : NodeKind α) = false := rfl
@[simp] lemma isAtomKind_abs {α : Type u} : isAtomKind (.abs : NodeKind α) = false := rfl
@[simp] lemma isAtomKind_terminal {α : Type u} : isAtomKind (.terminal : NodeKind α) = false := rfl
@[simp] lemma isAtomKind_atom {α : Type u} (a : α) (i o : ℕ) :
    isAtomKind (.atom a i o : NodeKind α) = true := rfl

lemma isAtomKind_eq_not_isPure {α : Type u} (k : NodeKind α) :
    isAtomKind k = !k.isPure := by
  cases k <;> rfl

/-- Node count of a `relabelMol` is unchanged. -/
@[simp]
theorem countNodes_relabelMol {α : Type u} {m₁ m₂ n₁ n₂ : ℕ} (pred : NodeKind α → Bool)
    (eIn : Fin m₁ ≃ Fin m₂) (eOut : Fin n₁ ≃ Fin n₂) (M : Mol α m₁ n₁) :
    (relabelMol eIn eOut M).countNodes pred = M.countNodes pred := rfl

/-- Node count of a `trace k` is unchanged. -/
@[simp]
theorem countNodes_trace {α : Type u} {m n : ℕ} (pred : NodeKind α → Bool) (k : ℕ)
    (M : Mol α (m + k) (n + k)) :
    (trace k M).countNodes pred = M.countNodes pred := rfl

/-- Node count decomposes additively across sequential composition `comp`. -/
theorem countNodes_comp {α : Type u} {m n p : ℕ} (pred : NodeKind α → Bool)
    (M₁ : Mol α m n) (M₂ : Mol α n p) :
    (comp M₁ M₂).countNodes pred = M₁.countNodes pred + M₂.countNodes pred :=
  countNodes_tensor pred M₁ M₂

/-- Node count decomposes additively across context plugging `plug`. -/
theorem countNodes_plug {α : Type u} {m n a b : ℕ} (pred : NodeKind α → Bool)
    (C : Mol α (m + b) (n + a)) (X : Mol α a b) :
    (plug C X).countNodes pred = C.countNodes pred + X.countNodes pred :=
  countNodes_tensor pred C X

/-- A molecule is pure iff it contains zero `atom` nodes. -/
theorem isPure_iff_countNodes_isAtomKind {α : Type u} {m n : ℕ} (M : Mol α m n) :
    M.IsPure ↔ M.countNodes isAtomKind = 0 := by
  rw [Mol.isPure_iff (M := M), Mol.countNodes_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro hp v _
    simp [isAtomKind_eq_not_isPure, hp v]
  · intro hc v
    have hv := hc (Finset.mem_univ v)
    simp only [isAtomKind_eq_not_isPure, Bool.not_eq_true'] at hv
    exact Bool.eq_true_of_not_eq_false (by simpa using hv)

private lemma baseRule_lhs_isPure {α : Type u} (r : BaseRule) : (r.lhs (α := α)).IsPure := by
  cases r with
  | beta =>
    exact comp_isPure ((relabelMol_isPure _ _ _).mpr (tensor_isPure absNode_isPure idWire_isPure))
      (tensor_isPure appNode_isPure idWire_isPure)
  | phi => exact comp_isPure fanInNode_isPure fanOutNode_isPure
  | coComm => exact comp_isPure fanOutNode_isPure swapMol_isPure
  | coAssoc =>
    exact comp_isPure fanOutNode_isPure (tensor_isPure fanOutNode_isPure idWire_isPure)
  | distApp => exact comp_isPure appNode_isPure fanOutNode_isPure
  | distAbs =>
    exact comp_isPure absNode_isPure (tensor_isPure fanOutNode_isPure idWire_isPure)
  | pruneApp => exact comp_isPure appNode_isPure terminalNode_isPure
  | pruneFanIn => exact comp_isPure fanInNode_isPure terminalNode_isPure
  | pruneFanOutLeft =>
    exact comp_isPure fanOutNode_isPure (tensor_isPure terminalNode_isPure idWire_isPure)
  | pruneFanOutRight =>
    exact comp_isPure fanOutNode_isPure (tensor_isPure idWire_isPure terminalNode_isPure)
  | pruneAbs =>
    exact comp_isPure absNode_isPure (tensor_isPure terminalNode_isPure terminalNode_isPure)
  | loopElim => exact loopMol_isPure

private lemma baseRule_rhs_isPure {α : Type u} (r : BaseRule) : (r.rhs (α := α)).IsPure := by
  cases r with
  | beta => exact idMol_isPure 2
  | phi => exact swapMol_isPure
  | coComm => exact fanOutNode_isPure
  | coAssoc =>
    exact comp_isPure fanOutNode_isPure (tensor_isPure idWire_isPure fanOutNode_isPure)
  | distApp =>
    exact comp_isPure (tensor_isPure fanOutNode_isPure fanOutNode_isPure)
      (comp_isPure swapMiddleFour_isPure (tensor_isPure appNode_isPure appNode_isPure))
  | distAbs =>
    exact comp_isPure fanOutNode_isPure
      (comp_isPure (tensor_isPure absNode_isPure absNode_isPure)
        (comp_isPure swapMiddleFour_isPure
          (tensor_isPure (idMol_isPure 2) (comp_isPure swapMol_isPure fanInNode_isPure))))
  | pruneApp => exact tensor_isPure terminalNode_isPure terminalNode_isPure
  | pruneFanIn => exact tensor_isPure terminalNode_isPure terminalNode_isPure
  | pruneFanOutLeft => exact idWire_isPure
  | pruneFanOutRight => exact idWire_isPure
  | pruneAbs => exact terminalNode_isPure
  | loopElim => exact emptyMol_isPure

/-- Every CCM enzyme reaction site preserves `isAtomKind` node counts (`0` atoms on both sides).
-/
theorem enzyme_countNodes_isAtomKind {α : Type u} (e : Enzyme) :
    (e.lhs (α := α)).countNodes isAtomKind = 0 ∧
      (e.rhs (α := α)).countNodes isAtomKind = 0 := by
  rcases e with ⟨r, _ | _⟩
  · exact ⟨(isPure_iff_countNodes_isAtomKind _).mp (baseRule_lhs_isPure r),
      (isPure_iff_countNodes_isAtomKind _).mp (baseRule_rhs_isPure r)⟩
  · exact ⟨(isPure_iff_countNodes_isAtomKind _).mp (baseRule_rhs_isPure r),
      (isPure_iff_countNodes_isAtomKind _).mp (baseRule_lhs_isPure r)⟩

/-- Every single CCM enzyme step preserves the count of `atom` nodes. -/
theorem countNodes_isAtomKind_of_enzymeStep {α : Type u} {m n : ℕ} {e : Enzyme}
    {M₁ M₂ : Mol α m n} (h : EnzymeStep e M₁ M₂) :
    M₁.countNodes isAtomKind = M₂.countNodes isAtomKind := by
  rcases h with ⟨C, h₁, h₂⟩
  have h1 := (MolIso.countNodes_eq isAtomKind h₁).trans (countNodes_plug isAtomKind C e.lhs)
  have h2 := (MolIso.countNodes_eq isAtomKind h₂).trans (countNodes_plug isAtomKind C e.rhs)
  rcases enzyme_countNodes_isAtomKind (α := α) e with ⟨hl, hr⟩
  omega

/-- Every `ForwardReduces` sequence preserves the count of `atom` nodes. -/
theorem countNodes_isAtomKind_of_forwardReduces {α : Type u} {m n : ℕ} {M₁ M₂ : Mol α m n}
    (h : ForwardReduces M₁ M₂) : M₁.countNodes isAtomKind = M₂.countNodes isAtomKind := by
  induction h with
  | iso hi => exact MolIso.countNodes_eq isAtomKind hi
  | step hm _ ih =>
    rcases hm with ⟨_, _, hs⟩
    exact (countNodes_isAtomKind_of_enzymeStep hs).trans ih

/-- `ForwardGarbReduces` can never increase the count of `atom` nodes. -/
theorem countNodes_isAtomKind_le_of_forwardGarbReduces {α : Type u} {m n : ℕ}
    {M₁ M₂ : Mol α m n} (h : ForwardGarbReduces M₁ M₂) :
    M₂.countNodes isAtomKind ≤ M₁.countNodes isAtomKind := by
  induction h with
  | iso hi => exact le_of_eq (MolIso.countNodes_eq isAtomKind hi).symm
  | step hs _ ih =>
    cases hs with
    | move hm =>
      rcases hm with ⟨_, _, hs'⟩
      exact ih.trans (le_of_eq (countNodes_isAtomKind_of_enzymeStep hs').symm)
    | shedGarb G hg =>
      have h1 := (MolIso.countNodes_eq isAtomKind hg).trans (countNodes_tensor isAtomKind _ G)
      omega

/-- Purity (`Mol.IsPure`) is preserved by arbitrary `ForwardGarbReduces` paths. -/
theorem Mol.IsPure.of_forwardGarbReduces {α : Type u} {m n : ℕ} {M₁ M₂ : Mol α m n}
    (hp : M₁.IsPure) (h : ForwardGarbReduces M₁ M₂) : M₂.IsPure := by
  rw [isPure_iff_countNodes_isAtomKind] at hp ⊢
  have hle := countNodes_isAtomKind_le_of_forwardGarbReduces h
  omega

/-- Any `0 → 1` molecule containing at least one `"other molecule"` (`atom`) node cannot be a
multiplier under local forward CCM moves. -/
theorem not_isMultiplier_of_atom_pos {α : Type u} {A : Mol α 0 1}
    (hpos : 0 < A.countNodes isAtomKind) : ¬ IsMultiplier A := by
  intro hm
  have hc := countNodes_isAtomKind_of_forwardReduces hm
  have hf : (fanOutNode (α := α)).countNodes isAtomKind = 0 :=
    (isPure_iff_countNodes_isAtomKind fanOutNode).mp fanOutNode_isPure
  rw [countNodes_comp, countNodes_tensor, hf] at hc
  omega

/-- No user-specified `0 → 1` `"other molecule"` (`atomNode a 0 1`) is a multiplier under local
forward CCM moves. -/
theorem not_isMultiplier_atomNode {α : Type u} (a : α) : ¬ IsMultiplier (atomNode a 0 1) := by
  refine not_isMultiplier_of_atom_pos ?_
  have hc := countNodes_single (α := α) isAtomKind (rfl : (atomNode a 0 1).numNodes = 1)
    (.atom a 0 1) rfl
  simp [hc]

end AtomAndPurityPreservation

section CombinatorMoleculesAndGlobalFanOut

/-- Syntactic combinator molecules built from `bMol`, `cMol`, `kMol`, `wPrimeMol`, `wMol` via
application `appMol`, up to port-preserving isomorphism `MolIso`. -/
inductive IsSyntacticCombinator {α : Type u} : Mol α 0 1 → Prop
  | b : IsSyntacticCombinator bMol
  | c : IsSyntacticCombinator cMol
  | k : IsSyntacticCombinator kMol
  | wPrime : IsSyntacticCombinator wPrimeMol
  | w : IsSyntacticCombinator wMol
  | app {A D : Mol α 0 1} (hA : IsSyntacticCombinator A) (hD : IsSyntacticCombinator D) :
      IsSyntacticCombinator (appMol A D)
  | iso {A B : Mol α 0 1} (hA : IsSyntacticCombinator A) (h : MolIso A B) :
      IsSyntacticCombinator B

/-- Every syntactic combinator molecule is a multiplier (`bckw_3.jpg`, `bckw_4.jpg`, `bckw_6.jpg`,
`ad_1.jpg`). -/
theorem IsSyntacticCombinator.isMultiplier {α : Type u} {A : Mol α 0 1}
    (h : IsSyntacticCombinator A) : IsMultiplier A := by
  induction h with
  | b => exact bMol_isMultiplier
  | c => exact cMol_isMultiplier
  | k => exact kMol_isMultiplier
  | wPrime => exact wPrimeMol_isMultiplier
  | w => exact wMol_isMultiplier
  | app _ _ ihA ihD => exact ihA.appMol ihD
  | iso _ hi ih => exact ih.of_molIso hi

/-- Every syntactic combinator molecule is pure (contains zero `atom` nodes). -/
theorem IsSyntacticCombinator.isPure {α : Type u} {A : Mol α 0 1}
    (h : IsSyntacticCombinator A) : A.IsPure := by
  induction h with
  | b => exact bMol_isPure
  | c => exact cMol_isPure
  | k => exact kMol_isPure
  | wPrime => exact wPrimeMol_isPure
  | w => exact wMol_isPure
  | app _ _ ihA ihD => exact appMol_isPure ihA ihD
  | iso _ hi ih => exact hi.isPure_iff.mp ih

/-- Definition 4.1 (label: `defcomb`, `concrete_machine.tex:600-614`, `bckw_2.jpg`, `ad.jpg`): full
class of combinator molecules generated by `bMol`, `cMol`, `kMol`, `wPrimeMol`, `wMol`, application
`appMol`, and directed CCM reduction `ForwardGarbReduces`. -/
inductive IsCombinatorMol {α : Type u} : Mol α 0 1 → Prop
  | b : IsCombinatorMol bMol
  | c : IsCombinatorMol cMol
  | k : IsCombinatorMol kMol
  | wPrime : IsCombinatorMol wPrimeMol
  | w : IsCombinatorMol wMol
  | app {A D : Mol α 0 1} (hA : IsCombinatorMol A) (hD : IsCombinatorMol D) :
      IsCombinatorMol (appMol A D)
  | step {A B : Mol α 0 1} (hA : IsCombinatorMol A) (h : ForwardGarbReduces A B) :
      IsCombinatorMol B

/-- Every syntactic combinator molecule belongs to `IsCombinatorMol`. -/
theorem IsCombinatorMol.of_syntactic {α : Type u} {A : Mol α 0 1}
    (h : IsSyntacticCombinator A) : IsCombinatorMol A := by
  induction h with
  | b => exact .b
  | c => exact .c
  | k => exact .k
  | wPrime => exact .wPrime
  | w => exact .w
  | app _ _ ihA ihD => exact .app ihA ihD
  | iso _ hi ih => exact .step ih (.iso hi)

/-- Every `IsCombinatorMol` reduces via `ForwardGarbReduces` from a syntactic combinator molecule.
-/
theorem IsCombinatorMol.exists_syntactic_ancestor {α : Type u} {A : Mol α 0 1}
    (h : IsCombinatorMol A) :
    ∃ A₀ : Mol α 0 1, IsSyntacticCombinator A₀ ∧ ForwardGarbReduces A₀ A := by
  induction h with
  | b => exact ⟨bMol, .b, .refl _⟩
  | c => exact ⟨cMol, .c, .refl _⟩
  | k => exact ⟨kMol, .k, .refl _⟩
  | wPrime => exact ⟨wPrimeMol, .wPrime, .refl _⟩
  | w => exact ⟨wMol, .w, .refl _⟩
  | app _ _ ihA ihD =>
    rcases ihA with ⟨A₀, hA₀, rA⟩
    rcases ihD with ⟨D₀, hD₀, rD⟩
    exact ⟨appMol A₀ D₀, .app hA₀ hD₀, rA.appMol rD⟩
  | step _ hred ih =>
    rcases ih with ⟨A₀, hA₀, rA⟩
    exact ⟨A₀, hA₀, rA.trans hred⟩

/-- Every combinator molecule (Definition 4.1) is pure (contains zero `atom` nodes). -/
theorem IsCombinatorMol.isPure {α : Type u} {A : Mol α 0 1} (h : IsCombinatorMol A) : A.IsPure :=
  let ⟨_, h₀, hred⟩ := h.exists_syntactic_ancestor
  h₀.isPure.of_forwardGarbReduces hred

/-- Elimination of `GLOBAL FAN-OUT` (`global_fanout.jpg`, Theorem 4.2) inside an arbitrary
ambient context `C` whenever the duplicated `0 → 1` molecule `A` is a multiplier. -/
theorem globalFanOut_eliminated_of_isMultiplier {α : Type u} {m n : ℕ}
    (C : Mol α (m + 2) (n + 0)) {A : Mol α 0 1} (hA : IsMultiplier A) :
    ForwardReduces (plug C (comp A fanOutNode)) (plug C (tensor A A)) :=
  ForwardReduces.plug_ctx C hA

/-- Elimination of `GLOBAL FAN-OUT` (`global_fanout.jpg`, Theorem 4.2) inside an arbitrary
ambient context `C` for every syntactic combinator molecule `A`. -/
theorem globalFanOut_eliminated_of_syntactic {α : Type u} {m n : ℕ}
    (C : Mol α (m + 2) (n + 0)) {A : Mol α 0 1} (hA : IsSyntacticCombinator A) :
    ForwardReduces (plug C (comp A fanOutNode)) (plug C (tensor A A)) :=
  globalFanOut_eliminated_of_isMultiplier C hA.isMultiplier

/-- Every `IsCombinatorMol` inside any ambient context `C` admits a syntactic `GLOBAL FAN-OUT`
ancestor `M₀` reducing via `ForwardGarbReduces` to both `plug C (comp A fanOutNode)` and
`plug C (tensor A A)` (`global_fanout.jpg`, Theorem 4.2). -/
theorem globalFanOut_cospan_of_isCombinatorMol {α : Type u} {m n : ℕ}
    (C : Mol α (m + 2) (n + 0)) {A : Mol α 0 1} (hA : IsCombinatorMol A) :
    ∃ M₀ : Mol α m n,
      ForwardGarbReduces M₀ (plug C (comp A fanOutNode)) ∧
      ForwardGarbReduces M₀ (plug C (tensor A A)) := by
  rcases hA.exists_syntactic_ancestor with ⟨A₀, hA₀, hred⟩
  refine ⟨plug C (comp A₀ fanOutNode), ?_, ?_⟩
  · exact ForwardGarbReduces.plug_ctx C (hred.comp_left fanOutNode)
  · exact (ForwardGarbReduces.of_forwardReduces
      (globalFanOut_eliminated_of_syntactic C hA₀)).trans
      (ForwardGarbReduces.plug_ctx C (hred.tensor_both hred))

/-- `bGarb` belongs to Definition 4.1's `IsCombinatorMol` via `K K K ↠ bGarb`. -/
theorem isCombinatorMol_bGarb {α : Type u} : IsCombinatorMol (bGarb (α := α)) :=
  .step (.app (.app .k .k) .k)
    (ForwardGarbReduces.of_forwardReduces (kMol_forwardReduces_garb kMol kMol))

/-- Definition 4.1 counterexample: closing combinator molecules under reduction (`IsCombinatorMol`)
strictly exceeds the syntactic multiplier subclass (`IsSyntacticCombinator`), since reduced
molecules retaining `GARB` need not satisfy literal `IsMultiplier`. -/
theorem exists_isCombinatorMol_not_isMultiplier {α : Type u} :
    ∃ A : Mol α 0 1, IsCombinatorMol A ∧ ¬ IsMultiplier A :=
  ⟨bGarb, isCombinatorMol_bGarb, not_isMultiplier_bGarb⟩

end CombinatorMoleculesAndGlobalFanOut

section BCKWSimulationAndUniversality

/-- Denotation of closed `BCKWTerm` expressions into `0 → 1` Chemical Concrete Machine combinator
molecules (Definition 4.1, Theorem 4.2). -/
@[expose] def ofBCKWTerm {α : Type u} : BCKWTerm → Mol α 0 1
  | .b => bMol
  | .c => cMol
  | .k => kMol
  | .w => wMol
  | .app t₁ t₂ => appMol (ofBCKWTerm t₁) (ofBCKWTerm t₂)

@[simp] lemma ofBCKWTerm_b {α : Type u} : ofBCKWTerm (α := α) .b = bMol := rfl
@[simp] lemma ofBCKWTerm_c {α : Type u} : ofBCKWTerm (α := α) .c = cMol := rfl
@[simp] lemma ofBCKWTerm_k {α : Type u} : ofBCKWTerm (α := α) .k = kMol := rfl
@[simp] lemma ofBCKWTerm_w {α : Type u} : ofBCKWTerm (α := α) .w = wMol := rfl
@[simp] lemma ofBCKWTerm_app {α : Type u} (t₁ t₂ : BCKWTerm) :
    ofBCKWTerm (α := α) (.app t₁ t₂) = appMol (ofBCKWTerm t₁) (ofBCKWTerm t₂) := rfl

/-- Every molecule denoted by a `BCKWTerm` is pure. -/
@[simp]
theorem ofBCKWTerm_isPure {α : Type u} (t : BCKWTerm) : (ofBCKWTerm (α := α) t).IsPure := by
  induction t with
  | b => exact bMol_isPure
  | c => exact cMol_isPure
  | k => exact kMol_isPure
  | w => exact wMol_isPure
  | app _ _ ih₁ ih₂ => exact appMol_isPure ih₁ ih₂

/-- Every molecule denoted by a `BCKWTerm` is a syntactic combinator molecule. -/
theorem isSyntacticCombinator_ofBCKWTerm {α : Type u} (t : BCKWTerm) :
    IsSyntacticCombinator (ofBCKWTerm (α := α) t) := by
  induction t with
  | b => exact .b
  | c => exact .c
  | k => exact .k
  | w => exact .w
  | app _ _ ih₁ ih₂ => exact .app ih₁ ih₂

/-- Every molecule denoted by a `BCKWTerm` is a multiplier. -/
theorem isMultiplier_ofBCKWTerm {α : Type u} (t : BCKWTerm) :
    IsMultiplier (ofBCKWTerm (α := α) t) :=
  (isSyntacticCombinator_ofBCKWTerm t).isMultiplier

/-- Every molecule denoted by a `BCKWTerm` belongs to `IsCombinatorMol`. -/
theorem isCombinatorMol_ofBCKWTerm {α : Type u} (t : BCKWTerm) :
    IsCombinatorMol (ofBCKWTerm (α := α) t) :=
  .of_syntactic (isSyntacticCombinator_ofBCKWTerm t)

/-- `ofBCKWTerm .trueTerm` agrees with `trueMol` (`bckw_1111.jpg`). -/
theorem ofBCKWTerm_trueTerm {α : Type u} : ofBCKWTerm (α := α) .trueTerm = trueMol := rfl

/-- `ofBCKWTerm .iTerm` agrees with `iMol`. -/
theorem ofBCKWTerm_iTerm {α : Type u} : ofBCKWTerm (α := α) .iTerm = iMol := rfl

/-- `ofBCKWTerm .falseTerm` reduces forward to `comp iMol absTerm`, simulating Church false
on any two `0 → 1` arguments (`bckw_1111.jpg`). -/
theorem ofBCKWTerm_falseTerm_eval {α : Type u} (x y : Mol α 0 1) :
    ForwardReduces (ofBCKWTerm (α := α) .falseTerm) (comp iMol absTerm) ∧
    ForwardGarbReduces (appMol (appMol (ofBCKWTerm (α := α) .falseTerm) x) y) y :=
  ⟨beta_abs_trace_zero absTerm iMol,
    ((kMol_forwardGarbReduces iMol x).appMol (.refl y)).trans (iMol_forwardGarbReduces y)⟩

/-- Sound simulation of single-step `BCKWTerm.Step` reduction in `ForwardGarbReduces`
(Theorem 4.2). -/
theorem forwardGarbReduces_of_bckwStep {α : Type u} {t₁ t₂ : BCKWTerm}
    (h : BCKWTerm.Step t₁ t₂) :
    ForwardGarbReduces (ofBCKWTerm (α := α) t₁) (ofBCKWTerm t₂) := by
  induction h with
  | betaB f g x => exact .of_forwardReduces (bMol_forwardReduces _ _ _)
  | betaC f x y => exact .of_forwardReduces (cMol_forwardReduces _ _ _)
  | betaK x y => exact kMol_forwardGarbReduces _ _
  | betaW f x => exact wMol_forwardGarbReduces (isMultiplier_ofBCKWTerm x)
  | appLeft _ _ ih => exact ih.appMol (.refl _)
  | appRight _ _ ih => exact (ForwardGarbReduces.refl _).appMol ih

/-- Sound simulation of multi-step `BCKWTerm.Reduces` reduction in `ForwardGarbReduces`
(Theorem 4.2). -/
theorem forwardGarbReduces_of_bckwReduces {α : Type u} {t₁ t₂ : BCKWTerm}
    (h : BCKWTerm.Reduces t₁ t₂) :
    ForwardGarbReduces (ofBCKWTerm (α := α) t₁) (ofBCKWTerm t₂) := by
  induction h with
  | refl => exact .refl _
  | tail _ hs ih => exact ih.trans (forwardGarbReduces_of_bckwStep hs)

/-- Applicative multiplication on the syntactic term quotient `Quot BCKWTerm.Step`. -/
@[expose] def mulQuotBCKW :
    Quot BCKWTerm.Step → Quot BCKWTerm.Step → Quot BCKWTerm.Step :=
  Quot.lift₂ (fun t₁ t₂ ↦ Quot.mk BCKWTerm.Step (.app t₁ t₂))
    (fun t₁ _ _ h ↦ Quot.sound (.appRight t₁ h))
    (fun _ _ t₂ h ↦ Quot.sound (.appLeft t₂ h))

@[simp] lemma mulQuotBCKW_mk (t₁ t₂ : BCKWTerm) :
    mulQuotBCKW (Quot.mk BCKWTerm.Step t₁) (Quot.mk BCKWTerm.Step t₂) =
      Quot.mk BCKWTerm.Step (.app t₁ t₂) := rfl

/-- Canonical `BCKWAlgebra` structure on the reduction quotient `Quot BCKWTerm.Step` (kept as a
`def` to avoid orphan instances on `Quot`). -/
@[expose, instance_reducible]
def bckwQuotAlgebra : BCKWAlgebra (Quot BCKWTerm.Step) where
  mul := mulQuotBCKW
  bComb := Quot.mk BCKWTerm.Step .b
  cComb := Quot.mk BCKWTerm.Step .c
  kComb := Quot.mk BCKWTerm.Step .k
  wComb := Quot.mk BCKWTerm.Step .w
  mul_bComb f g x :=
    Quot.induction_on f fun t₁ ↦ Quot.induction_on g fun t₂ ↦ Quot.induction_on x fun t₃ ↦
      Quot.sound (.betaB t₁ t₂ t₃)
  mul_cComb f x y :=
    Quot.induction_on f fun t₁ ↦ Quot.induction_on x fun t₂ ↦ Quot.induction_on y fun t₃ ↦
      Quot.sound (.betaC t₁ t₂ t₃)
  mul_kComb x y :=
    Quot.induction_on x fun t₁ ↦ Quot.induction_on y fun t₂ ↦ Quot.sound (.betaK t₁ t₂)
  mul_wComb f x :=
    Quot.induction_on f fun t₁ ↦ Quot.induction_on x fun t₂ ↦ Quot.sound (.betaW t₁ t₂)

/-- `bComb` and `kComb` are distinct in any nontrivial `BCKWAlgebra`. -/
theorem bComb_ne_kComb_of_nontrivial {A : Type*} [BCKWAlgebra A] [Nontrivial A] :
    (BCKWAlgebra.bComb : A) ≠ BCKWAlgebra.kComb := by
  intro hbk
  have hcollapse : ∀ y z : A, y = z := fun y z ↦ by
    have h1 : BCKWAlgebra.bComb * BCKWAlgebra.iComb * (BCKWAlgebra.kComb * y) * z =
        BCKWAlgebra.kComb * BCKWAlgebra.iComb * (BCKWAlgebra.kComb * y) * z := by
      rw [hbk]
    rw [BCKWAlgebra.bComb_mul, BCKWAlgebra.kComb_mul, BCKWAlgebra.iComb_mul,
      BCKWAlgebra.kComb_mul, BCKWAlgebra.iComb_mul] at h1
    exact h1
  rcases exists_pair_ne A with ⟨y, z, hyz⟩
  exact hyz (hcollapse y z)

/-- `BCKWTerm.k` and `BCKWTerm.b` are not equivalent under `BCKWTerm.Step` conversion. -/
theorem not_eqvGen_bckwStep_k_b : ¬ Relation.EqvGen BCKWTerm.Step .k .b := by
  intro h
  rcases BCKWAlgebra.exists_nontrivial_bckwAlgebra with ⟨A, inst, hnt, _⟩
  let _instA : BCKWAlgebra A := inst
  have hev : ∀ {t₁ t₂ : BCKWTerm}, Relation.EqvGen BCKWTerm.Step t₁ t₂ →
      (t₁.eval : A) = t₂.eval := fun hrel ↦ by
    induction hrel with
    | rel _ _ hs => exact BCKWTerm.eval_eq_of_step hs
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (@bComb_ne_kComb_of_nontrivial A inst hnt).symm (hev h)

/-- The `BCKWTerm` reduction quotient `Quot BCKWTerm.Step` is nontrivial (`K ≠ B`). -/
theorem nontrivial_quot_bckwStep : Nontrivial (Quot BCKWTerm.Step) := by
  refine ⟨⟨Quot.mk BCKWTerm.Step .k, Quot.mk BCKWTerm.Step .b, ?_⟩⟩
  intro h
  exact not_eqvGen_bckwStep_k_b (Quot.eqvGen_exact h)

/-- The `BCKWTerm` reduction quotient `Quot BCKWTerm.Step` is combinatorily complete
(Theorem 4.2). -/
theorem isCombinatorilyComplete_quot_bckwStep :
    @CombinatoryAlgebra.IsCombinatorilyComplete (Quot BCKWTerm.Step) bckwQuotAlgebra.toMul := by
  let inst := bckwQuotAlgebra
  exact (@CombinatoryAlgebra.isCombinatorilyComplete_iff_exists_bckw
    (Quot BCKWTerm.Step) inst.toMul).mpr
    ⟨inst.bComb, inst.cComb, inst.kComb, inst.wComb,
      inst.mul_bComb, inst.mul_cComb, inst.mul_kComb, inst.mul_wComb⟩

/-- Non-collapse of combinator representations: `ofBCKWTerm .k` and `ofBCKWTerm .b` are
non-joinable under `ForwardGarbReduces`. -/
theorem not_joinable_ofBCKWTerm_k_b {α : Type u} :
    ¬ Relation.Joinable (ForwardGarbReduces (α := α) (m := 0) (n := 1))
      (ofBCKWTerm .k) (ofBCKWTerm .b) :=
  kMol_not_joinable_bMol

/-- `ofBCKWTerm .k` cannot forward-reduce (even with `GARB`) to `ofBCKWTerm .b`. -/
theorem not_forwardGarbReduces_ofBCKWTerm_k_b {α : Type u} :
    ¬ ForwardGarbReduces (ofBCKWTerm (α := α) .k) (ofBCKWTerm .b) := fun h ↦
  not_joinable_ofBCKWTerm_k_b ⟨ofBCKWTerm .b, .single h, .refl⟩

/-- Non-collapse of Church booleans: `trueMol` and `falseMol` are non-joinable under
`ForwardGarbReduces`. -/
theorem not_joinable_trueMol_falseMol {α : Type u} :
    ¬ Relation.Joinable (ForwardGarbReduces (α := α) (m := 0) (n := 1)) trueMol falseMol :=
  kMol_not_joinable_falseMol

/-- Theorem 4.2 (label: `th1`, `concrete_machine.tex:618-621`, Section 4): main Turing universality
theorem of the Chemical Concrete Machine:
1. Every `BCKWTerm` reduction is simulated by `ForwardGarbReduces` on `ofBCKWTerm`;
2. Every `ofBCKWTerm t` is a pure multiplier, so `GLOBAL FAN-OUT` on `ofBCKWTerm t` reduces via
   local forward moves inside any context;
3. The syntactic reduction quotient `Quot BCKWTerm.Step` is a nontrivial combinatorily complete
   `BCKWAlgebra`;
4. `K` vs. `B` and `TRUE` vs. `FALSE` remain non-joinable under `ForwardGarbReduces`. -/
theorem ccm_bckw_universality {α : Type u} :
    (∀ t₁ t₂ : BCKWTerm, BCKWTerm.Reduces t₁ t₂ →
      ForwardGarbReduces (ofBCKWTerm (α := α) t₁) (ofBCKWTerm t₂)) ∧
    (∀ t : BCKWTerm, (ofBCKWTerm (α := α) t).IsPure ∧
      IsMultiplier (ofBCKWTerm (α := α) t)) ∧
    (Nontrivial (Quot BCKWTerm.Step) ∧
      @CombinatoryAlgebra.IsCombinatorilyComplete (Quot BCKWTerm.Step) bckwQuotAlgebra.toMul) ∧
    (¬ Relation.Joinable (ForwardGarbReduces (α := α) (m := 0) (n := 1))
        (ofBCKWTerm .k) (ofBCKWTerm .b) ∧
      ¬ Relation.Joinable (ForwardGarbReduces (α := α) (m := 0) (n := 1))
        trueMol falseMol) :=
  ⟨fun _ _ h ↦ forwardGarbReduces_of_bckwReduces h,
    fun t ↦ ⟨ofBCKWTerm_isPure t, isMultiplier_ofBCKWTerm t⟩,
    ⟨nontrivial_quot_bckwStep, isCombinatorilyComplete_quot_bckwStep⟩,
    ⟨not_joinable_ofBCKWTerm_k_b, not_joinable_trueMol_falseMol⟩⟩

end BCKWSimulationAndUniversality

section WPrimeVsWSeparation

private lemma forwardGarbReduces_of_reflTrans {α : Type u} {m n : ℕ} {M₁ M₂ : Mol α m n}
    (h : Relation.ReflTransGen ForwardGarbReduces M₁ M₂) : ForwardGarbReduces M₁ M₂ := by
  induction h with
  | refl => exact .refl _
  | tail _ hs ih => exact ih.trans hs

/-- Evaluation of `W'` (`bckw_2.jpg` row 3, `bckw_4.jpg`) on `K` and `I_abs := trace 1 absNode`
reduces forward (with zero `GARB` shedding) to `falseMol`. -/
theorem wPrimeMol_eval_k_i_forwardReduces {α : Type u} :
    ForwardReduces (appMol (appMol (wPrimeMol (α := α)) kMol) (trace 1 absNode)) falseMol := by
  have h1 : ForwardReduces (appMol (appMol (wPrimeMol (α := α)) kMol) (trace 1 absNode))
      (appMol kMol (appMol (trace 1 absNode) (trace 1 absNode))) :=
    wPrimeMol_forwardReduces trace_absNode_isMultiplier
  have hid : ForwardReduces (appMol (trace 1 (absNode (α := α))) (trace 1 absNode))
      (trace 1 absNode) :=
    ((beta_abs_trace_zero idWire (trace 1 (absNode (α := α)))).congr_left
      (appMol_congr (trace_congr 1 (comp_id_left absNode).symm) (.refl _))).congr_right
      (comp_id_right _)
  have h2 : ForwardReduces
      (appMol (kMol (α := α)) (appMol (trace 1 absNode) (trace 1 absNode)))
      (appMol kMol (trace 1 absNode)) :=
    (ForwardReduces.refl kMol).appMol hid
  have h3 : ForwardReduces (appMol (kMol (α := α)) (trace 1 absNode)) falseMol :=
    beta_abs_trace_zero absTerm (trace 1 absNode)
  exact h1.trans (h2.trans h3)

/-- Evaluation of Curry's derived `W` (`wMol`) on `K` and `I_abs := trace 1 absNode` reduces via
`ForwardGarbReduces` to `trace 1 absNode`. -/
theorem wMol_eval_k_i_forwardGarbReduces {α : Type u} :
    ForwardGarbReduces (appMol (appMol (wMol (α := α)) kMol) (trace 1 absNode))
      (trace 1 absNode) :=
  (wMol_forwardGarbReduces trace_absNode_isMultiplier).trans
    (kMol_forwardGarbReduces (trace 1 absNode) (trace 1 absNode))

/-- The two normal-form results `falseMol` and `trace 1 absNode` (reached by `W' K I_abs` and
`W K I_abs` respectively) are non-joinable under `ForwardGarbReduces` (`3 ≠ 1` nodes). -/
theorem falseMol_not_joinable_trace_absNode {α : Type u} :
    ¬ Relation.Joinable (ForwardGarbReduces (α := α) (m := 0) (n := 1))
      falseMol (trace 1 absNode) := by
  rintro ⟨N, h₁, h₂⟩
  have hF := ForwardGarbReduces.eq_molIso_of_normal falseMol_isNormalForm.2
    (forwardGarbReduces_of_reflTrans h₁)
  have hI := ForwardGarbReduces.eq_molIso_of_normal trace_absNode_isNormalForm.2
    (forwardGarbReduces_of_reflTrans h₂)
  have hnum := (hF.trans hI.symm).numNodes_eq
  change (3 : ℕ) = 1 at hnum
  omega

/-- Algebraic separation (`bckw_2.jpg` row 3): in any nontrivial `BCKWAlgebra A`,
no self-application combinator `w'` satisfying `w' * f * x = f * (x * x)` can equal
`BCKWAlgebra.wComb` (`W * f * x = f * x * x`). -/
theorem wPrime_ne_wComb_bckwAlgebra {A : Type u} [BCKWAlgebra A] [Nontrivial A] (w' : A)
    (hw' : ∀ f x : A, w' * f * x = f * (x * x)) : w' ≠ BCKWAlgebra.wComb := by
  intro heq
  have hcollapse : ∀ a b : A, a = b := fun a b ↦ by
    have ha : BCKWAlgebra.wComb * BCKWAlgebra.kComb * BCKWAlgebra.iComb * a = a := by
      rw [BCKWAlgebra.wComb_mul, BCKWAlgebra.kComb_mul, BCKWAlgebra.iComb_mul]
    have hb : BCKWAlgebra.wComb * BCKWAlgebra.kComb * BCKWAlgebra.iComb * b = b := by
      rw [BCKWAlgebra.wComb_mul, BCKWAlgebra.kComb_mul, BCKWAlgebra.iComb_mul]
    have hw1 : w' * BCKWAlgebra.kComb * BCKWAlgebra.iComb =
        BCKWAlgebra.kComb * BCKWAlgebra.iComb := by
      rw [hw', BCKWAlgebra.iComb_mul]
    have ha' : BCKWAlgebra.kComb * BCKWAlgebra.iComb * a = BCKWAlgebra.iComb :=
      BCKWAlgebra.kComb_mul BCKWAlgebra.iComb a
    have hb' : BCKWAlgebra.kComb * BCKWAlgebra.iComb * b = BCKWAlgebra.iComb :=
      BCKWAlgebra.kComb_mul BCKWAlgebra.iComb b
    rw [← heq, hw1] at ha hb
    exact ((ha.symm.trans ha').trans hb'.symm).trans hb
  rcases exists_pair_ne A with ⟨a, b, hab⟩
  exact hab (hcollapse a b)

end WPrimeVsWSeparation

end

end Papers.arxiv_1309_6914
