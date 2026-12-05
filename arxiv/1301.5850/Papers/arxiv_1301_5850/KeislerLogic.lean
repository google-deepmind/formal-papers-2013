module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tarek Sayed Ahmed, "Atomic polyadic
   algebras of infinite dimension are completely representable", arXiv:1301.5850,
   https://arxiv.org/abs/1301.5850. Original paper copyright (c) 2013 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1301_5850.Counterexample

/-!
# Keisler's Infinitary Logic, Tarski–Lindenbaum Algebras, and Refutation of Theorem 2.2

Formalizes Section 2 (*A metalogical reading; an extension of a theorem of Vaught*) of
Tarek Sayed Ahmed, *Atomic polyadic algebras of infinite dimension are completely representable*
(`arXiv:1301.5850v1`, `completereppolyadic2.tex:540-624`):

- Syntax and semantics of Keisler's equality-free logic $\mathfrak{L}$ on $\alpha$ variables with
  infinitary predicates, finite Boolean connectives, arbitrary variable substitutions, and
  set-indexed existential quantifiers.
- Complete formulas, completable formulas, atomic theories, and atomic models
  (`completereppolyadic2.tex:554-564`).
- The Tarski–Lindenbaum polyadic algebra $\mathfrak{Fm}_T \in \mathbf{PA}_\alpha$ of an
  $\mathfrak{L}$-theory $T$ (`completereppolyadic2.tex:565-567, 570-571`), together with the exact
  correspondence between complete formulas in $T$ and atoms of $\mathfrak{Fm}_T$, and between
  atomicity of $T$ and atomicity of $\mathfrak{Fm}_T$.
- Formal refutation of Theorem 2.2 (`completereppolyadic2.tex:567-569`) under standard Lean axioms
  via the canonical Keisler theory of `BoundedRangePA α`: for every infinite dimension `α`, there
  exists an atomic $\mathfrak{L}$-theory $T$ and a formula consistent with $T$ (`⊤`) such that $T$
  has **no** atomic model in which `⊤` is satisfiable.

## Main declarations

- `Papers.arxiv_1301_5850.KeislerSignature`, `Papers.arxiv_1301_5850.KeislerFormula`,
  `Papers.arxiv_1301_5850.KeislerStructure`, `Papers.arxiv_1301_5850.Satisfies`: syntax and
  semantics of Keisler's logic $\mathfrak{L}$.
- `Papers.arxiv_1301_5850.IsCompleteFormula`, `Papers.arxiv_1301_5850.IsCompletableFormula`,
  `Papers.arxiv_1301_5850.IsAtomicTheory`, `Papers.arxiv_1301_5850.IsAtomicModel`:
  Definition 2.1 (1)–(4).
- `Papers.arxiv_1301_5850.LindenbaumAlgebra` and
  `Papers.arxiv_1301_5850.isAtomicTheory_iff_isAtomic_lindenbaumAlgebra`: Tarski–Lindenbaum
  polyadic algebra $\mathfrak{Fm}_T$ and atomicity bridge.
- `Papers.arxiv_1301_5850.theorem_2_2_hypotheses_nonvacuous` and
  `Papers.arxiv_1301_5850.not_theorem_2_2`: joint non-vacuity witness and refutation of
  Theorem 2.2 (`completereppolyadic2.tex:567-569`).

## Source correspondence

- Definition 2.1 (`completereppolyadic2.tex:554-564`): `IsCompleteFormula`,
  `IsCompletableFormula`, `IsAtomicTheory`, `IsAtomicModel`.
- Tarski–Lindenbaum quotient (`completereppolyadic2.tex:565-567, 570-571`): `LindenbaumAlgebra`,
  `LindenbaumAlgebra.instPolyadicAlgebra`, `isConsistentWith_iff_ofFormula_ne_bot`,
  `isCompleteFormula_iff_isAtom_ofFormula`, `isAtomicTheory_iff_isAtomic_lindenbaumAlgebra`.
- Theorem 2.2 (`completereppolyadic2.tex:567-569`): refuted by `not_theorem_2_2` and
  `not_exists_atomicModel_boundedRangeTheory` (non-vacuity: `theorem_2_2_hypotheses_nonvacuous`).

## Formalization Notes

Theorem 2.2 (`completereppolyadic2.tex:567-569`) relies directly on the refuted Theorem 1.5 and is
false for Keisler's logic with infinitary predicates; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_1301_5850

open Cardinal Ordinal

universe u v w m

/-! ### Syntax and semantics of Keisler's logic $\mathfrak{L}$ -/

/-- A relational signature for Keisler's equality-free infinitary logic, allowing predicate symbols
`R : Rel` of arbitrary index arity `arity R`. -/
structure KeislerSignature where
  /-- Type of relation symbols. -/
  Rel : Type u
  /-- Arity index type of each relation symbol. -/
  arity : Rel → Type v

/-- Formulas of Keisler's equality-free logic $\mathfrak{L}$ over variable index type `α`, closed
under atomic predicates, finite Boolean connectives, set-indexed existential quantification
`existsSet Γ`, and variable substitutions `subst τ`. -/
inductive KeislerFormula (Sig : KeislerSignature.{u, v}) (α : Type w) : Type (max u v w) where
  /-- Atomic relational formula $R(\mathrm{args})$. -/
  | atom (R : Sig.Rel) (args : Sig.arity R → α) : KeislerFormula Sig α
  /-- Falsum $\bot$. -/
  | bot : KeislerFormula Sig α
  /-- Negation $\neg \varphi$. -/
  | neg (φ : KeislerFormula Sig α) : KeislerFormula Sig α
  /-- Conjunction $\varphi \land \psi$. -/
  | conj (φ ψ : KeislerFormula Sig α) : KeislerFormula Sig α
  /-- Generalized existential quantification $(\exists \Gamma)\,\varphi$ along `Γ ⊆ α`. -/
  | existsSet (Γ : Set α) (φ : KeislerFormula Sig α) : KeislerFormula Sig α
  /-- Variable substitution $\mathsf{s}_\tau \varphi$ along `τ : α → α`. -/
  | subst (τ : α → α) (φ : KeislerFormula Sig α) : KeislerFormula Sig α

namespace KeislerFormula

variable {Sig : KeislerSignature.{u, v}} {α : Type w}

/-- Verum $\top := \neg \bot$. -/
def top : KeislerFormula Sig α := .neg .bot

/-- Disjunction $\varphi \lor \psi := \neg(\neg \varphi \land \neg \psi)$. -/
def disj (φ ψ : KeislerFormula Sig α) : KeislerFormula Sig α :=
  .neg (.conj (.neg φ) (.neg ψ))

/-- Material implication $\varphi \to \psi := \neg(\varphi \land \neg \psi)$. -/
def imp (φ ψ : KeislerFormula Sig α) : KeislerFormula Sig α :=
  .neg (.conj φ (.neg ψ))

/-- Bi-implication $\varphi \leftrightarrow \psi := (\varphi \to \psi) \land (\psi \to \varphi)$. -/
def iff (φ ψ : KeislerFormula Sig α) : KeislerFormula Sig α :=
  .conj (φ.imp ψ) (ψ.imp φ)

end KeislerFormula

/-- Semantic structure $\mathfrak{M}$ for a `KeislerSignature`. -/
structure KeislerStructure (Sig : KeislerSignature.{u, v}) : Type (max u v (m + 1)) where
  /-- Underlying domain of $\mathfrak{M}$. -/
  Carrier : Type m
  /-- Interpretation of each relation symbol `R` on tuples `Sig.arity R → Carrier`. -/
  interp : ∀ R : Sig.Rel, (Sig.arity R → Carrier) → Prop

/-- Satisfaction relation $\mathfrak{M} \models \varphi[s]$ in Keisler's logic for an assignment
`s : α → M.Carrier`. -/
def Satisfies {Sig : KeislerSignature.{u, v}} {α : Type w}
    (M : KeislerStructure.{u, v, m} Sig) (s : α → M.Carrier) :
    KeislerFormula Sig α → Prop
  | .atom R args => M.interp R (s ∘ args)
  | .bot => False
  | .neg φ => ¬ Satisfies M s φ
  | .conj φ ψ => Satisfies M s φ ∧ Satisfies M s ψ
  | .existsSet Γ φ => ∃ t : α → M.Carrier, (∀ j, j ∉ Γ → t j = s j) ∧ Satisfies M t φ
  | .subst τ φ => Satisfies M (s ∘ τ) φ

section SatisfactionAPI

variable {Sig : KeislerSignature.{u, v}} {α : Type w}
  (M : KeislerStructure.{u, v, m} Sig) (s : α → M.Carrier)

@[simp] lemma satisfies_atom (R : Sig.Rel) (args : Sig.arity R → α) :
    Satisfies M s (.atom R args) ↔ M.interp R (s ∘ args) := by rfl

@[simp] lemma satisfies_bot : Satisfies M s (.bot : KeislerFormula Sig α) ↔ False := by rfl

@[simp] lemma satisfies_neg (φ : KeislerFormula Sig α) :
    Satisfies M s (.neg φ) ↔ ¬ Satisfies M s φ := by rfl

@[simp] lemma satisfies_conj (φ ψ : KeislerFormula Sig α) :
    Satisfies M s (.conj φ ψ) ↔ Satisfies M s φ ∧ Satisfies M s ψ := by rfl

@[simp] lemma satisfies_existsSet (Γ : Set α) (φ : KeislerFormula Sig α) :
    Satisfies M s (.existsSet Γ φ) ↔
      ∃ t : α → M.Carrier, (∀ j, j ∉ Γ → t j = s j) ∧ Satisfies M t φ := by rfl

@[simp] lemma satisfies_subst (τ : α → α) (φ : KeislerFormula Sig α) :
    Satisfies M s (.subst τ φ) ↔ Satisfies M (s ∘ τ) φ := by rfl

@[simp] lemma satisfies_top : Satisfies M s (.top : KeislerFormula Sig α) ↔ True := by
  simp [KeislerFormula.top]

@[simp] lemma satisfies_disj (φ ψ : KeislerFormula Sig α) :
    Satisfies M s (φ.disj ψ) ↔ Satisfies M s φ ∨ Satisfies M s ψ := by
  classical
  simp only [KeislerFormula.disj, satisfies_neg, satisfies_conj]
  tauto

@[simp] lemma satisfies_imp (φ ψ : KeislerFormula Sig α) :
    Satisfies M s (φ.imp ψ) ↔ (Satisfies M s φ → Satisfies M s ψ) := by
  classical
  simp [KeislerFormula.imp]

@[simp] lemma satisfies_iff (φ ψ : KeislerFormula Sig α) :
    Satisfies M s (φ.iff ψ) ↔ (Satisfies M s φ ↔ Satisfies M s ψ) := by
  simp [KeislerFormula.iff, iff_iff_implies_and_implies]

/-- Set of satisfying assignments
$\varphi^{\mathfrak{M}} = \{s \in {}^\alpha M : \mathfrak{M} \models \varphi[s]\}$. -/
def truthSet (φ : KeislerFormula Sig α) : Set (α → M.Carrier) :=
  {t | Satisfies M t φ}

@[simp] lemma mem_truthSet {φ : KeislerFormula Sig α} :
    s ∈ truthSet M φ ↔ Satisfies M s φ := by
  rfl

@[simp] lemma truthSet_bot : truthSet M (.bot : KeislerFormula Sig α) = ∅ := by
  ext t; simp

@[simp] lemma truthSet_top : truthSet M (.top : KeislerFormula Sig α) = Set.univ := by
  ext t; simp

@[simp] lemma truthSet_neg (φ : KeislerFormula Sig α) :
    truthSet M (.neg φ) = (truthSet M φ)ᶜ := by
  ext t; simp

@[simp] lemma truthSet_conj (φ ψ : KeislerFormula Sig α) :
    truthSet M (.conj φ ψ) = truthSet M φ ∩ truthSet M ψ := by
  ext t; simp

@[simp] lemma truthSet_disj (φ ψ : KeislerFormula Sig α) :
    truthSet M (φ.disj ψ) = truthSet M φ ∪ truthSet M ψ := by
  ext t; simp

@[simp] lemma truthSet_existsSet (Γ : Set α) (φ : KeislerFormula Sig α) :
    truthSet M (.existsSet Γ φ) = setCyl Γ (truthSet M φ) := by
  ext t
  simp only [mem_truthSet, satisfies_existsSet, mem_setCyl]
  exact ⟨fun ⟨r, h1, h2⟩ ↦ ⟨r, h2, h1⟩, fun ⟨r, h2, h1⟩ ↦ ⟨r, h1, h2⟩⟩

@[simp] lemma truthSet_subst (τ : α → α) (φ : KeislerFormula Sig α) :
    truthSet M (.subst τ φ) = setSub τ (truthSet M φ) := by
  ext t; simp [mem_setSub]

end SatisfactionAPI

/-! ### Theories, entailment, and Definition 2.1 -/

/-- An $\mathfrak{L}$-theory is a set of formulas of `KeislerFormula Sig α`. -/
abbrev KeislerTheory (Sig : KeislerSignature.{u, v}) (α : Type w) : Type (max u v w) :=
  Set (KeislerFormula Sig α)

/-- A structure `M` models an $\mathfrak{L}$-theory `T` if every formula `θ ∈ T` is satisfied by
all variable assignments in `M`. -/
def ModelsTheory {Sig : KeislerSignature.{u, v}} {α : Type w}
    (M : KeislerStructure.{u, v, m} Sig) (T : KeislerTheory Sig α) : Prop :=
  ∀ θ ∈ T, ∀ s : α → M.Carrier, Satisfies M s θ

/-- Semantic consequence $T \models \varphi$ in Keisler's logic across structures at universe
`m`. -/
def Entails {Sig : KeislerSignature.{u, v}} {α : Type w}
    (T : KeislerTheory Sig α) (φ : KeislerFormula Sig α) : Prop :=
  ∀ (M : KeislerStructure.{u, v, m} Sig), ModelsTheory M T →
    ∀ s : α → M.Carrier, Satisfies M s φ

/-- A formula `φ` is consistent with `T` if $T \not\models \neg \varphi$ (equivalently, `φ` is
satisfiable in some model of `T`). -/
def IsConsistentWith {Sig : KeislerSignature.{u, v}} {α : Type w}
    (T : KeislerTheory Sig α) (φ : KeislerFormula Sig α) : Prop :=
  ¬ Entails.{u, v, w, m} T (.neg φ)

theorem isConsistentWith_iff_exists_model {Sig : KeislerSignature.{u, v}} {α : Type w}
    {T : KeislerTheory Sig α} {φ : KeislerFormula Sig α} :
    IsConsistentWith.{u, v, w, m} T φ ↔
      ∃ (M : KeislerStructure.{u, v, m} Sig) (s : α → M.Carrier),
        ModelsTheory M T ∧ Satisfies M s φ := by
  unfold IsConsistentWith Entails
  push Not
  simp only [satisfies_neg, not_not]
  exact ⟨fun ⟨M, hM, s, hs⟩ ↦ ⟨M, s, hM, hs⟩, fun ⟨M, s, hM, hs⟩ ↦ ⟨M, hM, s, hs⟩⟩

/-- Definition 2.1 (1): `φ` is complete in `T` iff for every formula `ψ`, exactly one of
`T ⊨ φ → ψ` and `T ⊨ φ → ¬ψ` holds. -/
def IsCompleteFormula {Sig : KeislerSignature.{u, v}} {α : Type w}
    (T : KeislerTheory Sig α) (φ : KeislerFormula Sig α) : Prop :=
  ∀ ψ : KeislerFormula Sig α,
    Xor (Entails.{u, v, w, m} T (φ.imp ψ)) (Entails.{u, v, w, m} T (φ.imp (.neg ψ)))

/-- Definition 2.1 (2): `θ` is completable in `T` iff there is a complete formula `φ` in `T` with
`T ⊨ φ → θ`. -/
def IsCompletableFormula {Sig : KeislerSignature.{u, v}} {α : Type w}
    (T : KeislerTheory Sig α) (θ : KeislerFormula Sig α) : Prop :=
  ∃ φ : KeislerFormula Sig α,
    IsCompleteFormula.{u, v, w, m} T φ ∧ Entails.{u, v, w, m} T (φ.imp θ)

/-- Definition 2.1 (3): `T` is atomic iff every formula consistent with `T` is completable in
`T`. -/
def IsAtomicTheory {Sig : KeislerSignature.{u, v}} {α : Type w}
    (T : KeislerTheory Sig α) : Prop :=
  ∀ θ : KeislerFormula Sig α,
    IsConsistentWith.{u, v, w, m} T θ → IsCompletableFormula.{u, v, w, m} T θ

/-- Definition 2.1 (4): a model `M` of `T` is atomic if for every assignment `s : α → M.Carrier`,
there is a complete formula `φ` in `T` such that `M ⊨ φ[s]`. -/
def IsAtomicModel {Sig : KeislerSignature.{u, v}} {α : Type w}
    (T : KeislerTheory Sig α) (M : KeislerStructure.{u, v, m} Sig) : Prop :=
  ModelsTheory M T ∧
    ∀ s : α → M.Carrier, ∃ φ : KeislerFormula Sig α,
      IsCompleteFormula.{u, v, w, m} T φ ∧ Satisfies M s φ

/-! ### Tarski–Lindenbaum polyadic algebra $\mathfrak{Fm}_T$ -/

/-- Semantic equivalence setoid on `KeislerFormula Sig α` modulo a theory `T`. -/
def theorySetoid {Sig : KeislerSignature.{u, v}} {α : Type w}
    (T : KeislerTheory Sig α) : Setoid (KeislerFormula Sig α) where
  r φ ψ := ∀ (M : KeislerStructure.{u, v, m} Sig), ModelsTheory M T →
    truthSet M φ = truthSet M ψ
  iseqv :=
    { refl := fun _ _ _ ↦ rfl
      symm := fun h M hM ↦ (h M hM).symm
      trans := fun h1 h2 M hM ↦ (h1 M hM).trans (h2 M hM) }

/-- The Tarski–Lindenbaum algebra $\mathfrak{Fm}_T$ of `KeislerFormula Sig α` modulo semantic
equivalence in `T`. -/
@[ext]
structure LindenbaumAlgebra {Sig : KeislerSignature.{u, v}} {α : Type w}
    (T : KeislerTheory Sig α) : Type (max u v w) where
  /-- Underlying quotient class of formulas modulo `theorySetoid T`. -/
  toQuot : Quotient (theorySetoid.{u, v, w, m} T)

namespace LindenbaumAlgebra

variable {Sig : KeislerSignature.{u, v}} {α : Type w} {T : KeislerTheory Sig α}

/-- Quotient projection $\varphi \mapsto \varphi / T$ into `LindenbaumAlgebra T`. -/
def ofFormula (T : KeislerTheory Sig α) (φ : KeislerFormula Sig α) :
    LindenbaumAlgebra.{u, v, w, m} T :=
  ⟨Quotient.mk (theorySetoid.{u, v, w, m} T) φ⟩

lemma ofFormula_eq_ofFormula_iff {φ ψ : KeislerFormula Sig α} :
    ofFormula.{u, v, w, m} T φ = ofFormula.{u, v, w, m} T ψ ↔
      ∀ (M : KeislerStructure.{u, v, m} Sig), ModelsTheory M T →
        truthSet M φ = truthSet M ψ := by
  constructor
  · intro h
    exact Quotient.exact (congrArg toQuot h)
  · intro h
    exact LindenbaumAlgebra.ext (Quotient.sound h)

instance instBooleanAlgebra : BooleanAlgebra (LindenbaumAlgebra.{u, v, w, m} T) where
  sup a b := ⟨Quotient.liftOn₂ a.toQuot b.toQuot
    (fun φ ψ ↦ Quotient.mk (theorySetoid.{u, v, w, m} T) (φ.disj ψ))
    (by
      intro _ _ _ _ h1 h2
      exact Quotient.sound fun M hM ↦ by simp [h1 M hM, h2 M hM])⟩
  le a b := Quotient.liftOn₂ a.toQuot b.toQuot
    (fun φ ψ ↦ ∀ (M : KeislerStructure.{u, v, m} Sig), ModelsTheory M T →
      truthSet M φ ⊆ truthSet M ψ)
    (by
      intro _ _ _ _ h1 h2
      exact propext ⟨fun h M hM ↦ by rw [← h1 M hM, ← h2 M hM]; exact h M hM,
        fun h M hM ↦ by rw [h1 M hM, h2 M hM]; exact h M hM⟩)
  lt a b := (Quotient.liftOn₂ a.toQuot b.toQuot
    (fun φ ψ ↦ ∀ (M : KeislerStructure.{u, v, m} Sig), ModelsTheory M T →
      truthSet M φ ⊆ truthSet M ψ)
    (by
      intro _ _ _ _ h1 h2
      exact propext ⟨fun h M hM ↦ by rw [← h1 M hM, ← h2 M hM]; exact h M hM,
        fun h M hM ↦ by rw [h1 M hM, h2 M hM]; exact h M hM⟩)) ∧
    ¬ (Quotient.liftOn₂ b.toQuot a.toQuot
    (fun φ ψ ↦ ∀ (M : KeislerStructure.{u, v, m} Sig), ModelsTheory M T →
      truthSet M φ ⊆ truthSet M ψ)
    (by
      intro _ _ _ _ h1 h2
      exact propext ⟨fun h M hM ↦ by rw [← h1 M hM, ← h2 M hM]; exact h M hM,
        fun h M hM ↦ by rw [h1 M hM, h2 M hM]; exact h M hM⟩))
  le_refl a := by
    rcases a with ⟨q⟩
    induction q using Quotient.inductionOn
    intro _ _
    exact Set.Subset.rfl
  le_trans a b c := by
    rcases a with ⟨qa⟩; rcases b with ⟨qb⟩; rcases c with ⟨qc⟩
    induction qa using Quotient.inductionOn
    induction qb using Quotient.inductionOn
    induction qc using Quotient.inductionOn
    intro h1 h2 M hM
    exact (h1 M hM).trans (h2 M hM)
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm a b := by
    rcases a with ⟨qa⟩; rcases b with ⟨qb⟩
    induction qa using Quotient.inductionOn
    induction qb using Quotient.inductionOn
    intro h1 h2
    exact LindenbaumAlgebra.ext
      (Quotient.sound fun M hM ↦ Set.Subset.antisymm (h1 M hM) (h2 M hM))
  le_sup_left a b := by
    rcases a with ⟨qa⟩; rcases b with ⟨qb⟩
    induction qa using Quotient.inductionOn
    induction qb using Quotient.inductionOn
    intro M hM
    simp
  le_sup_right a b := by
    rcases a with ⟨qa⟩; rcases b with ⟨qb⟩
    induction qa using Quotient.inductionOn
    induction qb using Quotient.inductionOn
    intro M hM
    simp
  sup_le a b c := by
    rcases a with ⟨qa⟩; rcases b with ⟨qb⟩; rcases c with ⟨qc⟩
    induction qa using Quotient.inductionOn
    induction qb using Quotient.inductionOn
    induction qc using Quotient.inductionOn
    intro h1 h2 M hM
    simpa using Set.union_subset (h1 M hM) (h2 M hM)
  inf a b := ⟨Quotient.liftOn₂ a.toQuot b.toQuot
    (fun φ ψ ↦ Quotient.mk (theorySetoid.{u, v, w, m} T) (.conj φ ψ))
    (by
      intro _ _ _ _ h1 h2
      exact Quotient.sound fun M hM ↦ by simp [h1 M hM, h2 M hM])⟩
  inf_le_left a b := by
    rcases a with ⟨qa⟩; rcases b with ⟨qb⟩
    induction qa using Quotient.inductionOn
    induction qb using Quotient.inductionOn
    intro M hM
    simp
  inf_le_right a b := by
    rcases a with ⟨qa⟩; rcases b with ⟨qb⟩
    induction qa using Quotient.inductionOn
    induction qb using Quotient.inductionOn
    intro M hM
    simp
  le_inf a b c := by
    rcases a with ⟨qa⟩; rcases b with ⟨qb⟩; rcases c with ⟨qc⟩
    induction qa using Quotient.inductionOn
    induction qb using Quotient.inductionOn
    induction qc using Quotient.inductionOn
    intro h1 h2 M hM
    simpa using Set.subset_inter (h1 M hM) (h2 M hM)
  le_sup_inf a b c := by
    rcases a with ⟨qa⟩; rcases b with ⟨qb⟩; rcases c with ⟨qc⟩
    induction qa using Quotient.inductionOn
    induction qb using Quotient.inductionOn
    induction qc using Quotient.inductionOn
    intro M hM
    simpa using le_sup_inf (α := Set (α → M.Carrier))
  top := ofFormula.{u, v, w, m} T .top
  le_top a := by
    rcases a with ⟨qa⟩
    induction qa using Quotient.inductionOn
    intro M hM
    simp
  bot := ofFormula.{u, v, w, m} T .bot
  bot_le a := by
    rcases a with ⟨qa⟩
    induction qa using Quotient.inductionOn
    intro M hM
    simp
  compl a := ⟨Quotient.liftOn a.toQuot
    (fun φ ↦ Quotient.mk (theorySetoid.{u, v, w, m} T) (.neg φ))
    (by
      intro _ _ h
      exact Quotient.sound fun M hM ↦ by simp [h M hM])⟩
  sdiff a b := ⟨Quotient.liftOn₂ a.toQuot b.toQuot
    (fun φ ψ ↦ Quotient.mk (theorySetoid.{u, v, w, m} T) (.conj φ (.neg ψ)))
    (by
      intro _ _ _ _ h1 h2
      exact Quotient.sound fun M hM ↦ by simp [h1 M hM, h2 M hM])⟩
  himp a b := ⟨Quotient.liftOn₂ a.toQuot b.toQuot
    (fun φ ψ ↦ Quotient.mk (theorySetoid.{u, v, w, m} T) (φ.imp ψ))
    (by
      intro _ _ _ _ h1 h2
      exact Quotient.sound fun M hM ↦ by simp [KeislerFormula.imp, h1 M hM, h2 M hM])⟩
  inf_compl_le_bot a := by
    rcases a with ⟨qa⟩
    induction qa using Quotient.inductionOn
    intro M hM
    simp
  top_le_sup_compl a := by
    rcases a with ⟨qa⟩
    induction qa using Quotient.inductionOn
    intro M hM
    simp
  sdiff_eq a b := by
    rcases a with ⟨qa⟩; rcases b with ⟨qb⟩
    induction qa using Quotient.inductionOn
    induction qb using Quotient.inductionOn
    rfl
  himp_eq a b := by
    rcases a with ⟨qa⟩; rcases b with ⟨qb⟩
    induction qa using Quotient.inductionOn
    induction qb using Quotient.inductionOn
    apply LindenbaumAlgebra.ext
    apply Quotient.sound
    intro M hM
    ext s
    classical
    simp only [mem_truthSet, satisfies_imp, truthSet_disj, truthSet_neg,
      Set.mem_union, Set.mem_compl_iff]
    tauto

@[simp] lemma ofFormula_bot : ofFormula.{u, v, w, m} T .bot = ⊥ := by rfl
@[simp] lemma ofFormula_top : ofFormula.{u, v, w, m} T .top = ⊤ := by rfl
@[simp] lemma ofFormula_neg (φ : KeislerFormula Sig α) :
    ofFormula.{u, v, w, m} T (.neg φ) = (ofFormula.{u, v, w, m} T φ)ᶜ := by rfl
@[simp] lemma ofFormula_conj (φ ψ : KeislerFormula Sig α) :
    ofFormula.{u, v, w, m} T (.conj φ ψ) =
      ofFormula.{u, v, w, m} T φ ⊓ ofFormula.{u, v, w, m} T ψ := by rfl
@[simp] lemma ofFormula_disj (φ ψ : KeislerFormula Sig α) :
    ofFormula.{u, v, w, m} T (φ.disj ψ) =
      ofFormula.{u, v, w, m} T φ ⊔ ofFormula.{u, v, w, m} T ψ := by rfl

lemma ofFormula_le_ofFormula_iff {φ ψ : KeislerFormula Sig α} :
    ofFormula.{u, v, w, m} T φ ≤ ofFormula.{u, v, w, m} T ψ ↔
      Entails.{u, v, w, m} T (φ.imp ψ) := by
  change (∀ (M : KeislerStructure.{u, v, m} Sig), ModelsTheory M T →
    truthSet M φ ⊆ truthSet M ψ) ↔ Entails.{u, v, w, m} T (φ.imp ψ)
  constructor
  · intro h M hM s
    rw [satisfies_imp]
    exact fun hs ↦ h M hM hs
  · intro h M hM s hs
    have himp := h M hM s
    rw [satisfies_imp] at himp
    exact himp hs

/-- The Tarski–Lindenbaum algebra $\mathfrak{Fm}_T$ is a polyadic algebra of dimension `α`. -/
instance instPolyadicAlgebra : PolyadicAlgebra α (LindenbaumAlgebra.{u, v, w, m} T) where
  cyl Γ a := ⟨Quotient.liftOn a.toQuot
    (fun φ ↦ Quotient.mk (theorySetoid.{u, v, w, m} T) (.existsSet Γ φ))
    (by
      intro _ _ h
      exact Quotient.sound fun M hM ↦ by simp [h M hM])⟩
  sub τ a := ⟨Quotient.liftOn a.toQuot
    (fun φ ↦ Quotient.mk (theorySetoid.{u, v, w, m} T) (.subst τ φ))
    (by
      intro _ _ h
      exact Quotient.sound fun M hM ↦ by simp [h M hM])⟩
  cyl_bot Γ := by
    apply LindenbaumAlgebra.ext; apply Quotient.sound; intro M _
    ext s; simp
  le_cyl Γ a := by
    rcases a with ⟨qa⟩; induction qa using Quotient.inductionOn
    change ∀ (M : KeislerStructure.{u, v, m} Sig), ModelsTheory M T →
      truthSet M _ ⊆ truthSet M (.existsSet Γ _)
    intro M _
    simpa using PolyadicAlgebra.le_cyl (α := α) (A := Set (α → M.Carrier)) Γ _
  cyl_inf_cyl Γ a b := by
    rcases a with ⟨qa⟩; rcases b with ⟨qb⟩
    induction qa using Quotient.inductionOn
    induction qb using Quotient.inductionOn
    apply LindenbaumAlgebra.ext; apply Quotient.sound; intro M _
    simpa using PolyadicAlgebra.cyl_inf_cyl (α := α) (A := Set (α → M.Carrier)) Γ _ _
  cyl_cyl Γ Δ a := by
    rcases a with ⟨qa⟩; induction qa using Quotient.inductionOn
    apply LindenbaumAlgebra.ext; apply Quotient.sound; intro M _
    simpa using PolyadicAlgebra.cyl_cyl (α := α) (A := Set (α → M.Carrier)) Γ Δ _
  sub_sup τ a b := by
    rcases a with ⟨qa⟩; rcases b with ⟨qb⟩
    induction qa using Quotient.inductionOn
    induction qb using Quotient.inductionOn
    apply LindenbaumAlgebra.ext; apply Quotient.sound; intro M _
    simpa using PolyadicAlgebra.sub_sup (α := α) (A := Set (α → M.Carrier)) τ _ _
  sub_compl τ a := by
    rcases a with ⟨qa⟩; induction qa using Quotient.inductionOn
    apply LindenbaumAlgebra.ext; apply Quotient.sound; intro M _
    simpa using PolyadicAlgebra.sub_compl (α := α) (A := Set (α → M.Carrier)) τ _
  sub_id a := by
    rcases a with ⟨qa⟩; induction qa using Quotient.inductionOn
    apply LindenbaumAlgebra.ext; apply Quotient.sound; intro M _
    ext s; simp
  sub_comp σ τ a := by
    rcases a with ⟨qa⟩; induction qa using Quotient.inductionOn
    apply LindenbaumAlgebra.ext; apply Quotient.sound; intro M _
    simpa using PolyadicAlgebra.sub_comp (α := α) (A := Set (α → M.Carrier)) σ τ _
  sub_cyl_of_eqOn_compl a hστ := by
    rcases a with ⟨qa⟩; induction qa using Quotient.inductionOn
    apply LindenbaumAlgebra.ext; apply Quotient.sound; intro M _
    simpa using PolyadicAlgebra.sub_cyl_of_eqOn_compl (α := α) (A := Set (α → M.Carrier)) _ hστ
  cyl_sub_of_injOn a hpre hinj := by
    rcases a with ⟨qa⟩; induction qa using Quotient.inductionOn
    apply LindenbaumAlgebra.ext; apply Quotient.sound; intro M _
    simpa using PolyadicAlgebra.cyl_sub_of_injOn (α := α) (A := Set (α → M.Carrier)) _ hpre hinj

@[simp] lemma ofFormula_existsSet (Γ : Set α) (φ : KeislerFormula Sig α) :
    PolyadicAlgebra.cyl Γ (ofFormula.{u, v, w, m} T φ) =
      ofFormula.{u, v, w, m} T (.existsSet Γ φ) := by rfl

@[simp] lemma ofFormula_subst (τ : α → α) (φ : KeislerFormula Sig α) :
    PolyadicAlgebra.sub τ (ofFormula.{u, v, w, m} T φ) =
      ofFormula.{u, v, w, m} T (.subst τ φ) := by rfl

end LindenbaumAlgebra

/-- Consistency of `φ` with `T` is equivalent to `φ / T ≠ ⊥` in `LindenbaumAlgebra T`. -/
theorem isConsistentWith_iff_ofFormula_ne_bot {Sig : KeislerSignature.{u, v}} {α : Type w}
    {T : KeislerTheory Sig α} {φ : KeislerFormula Sig α} :
    IsConsistentWith.{u, v, w, m} T φ ↔ LindenbaumAlgebra.ofFormula.{u, v, w, m} T φ ≠ ⊥ := by
  rw [isConsistentWith_iff_exists_model]
  constructor
  · rintro ⟨M, s, hM, hs⟩ hbot
    rw [← LindenbaumAlgebra.ofFormula_bot] at hbot
    have heq := (LindenbaumAlgebra.ofFormula_eq_ofFormula_iff.mp hbot) M hM
    have hmem : s ∈ truthSet M (.bot : KeislerFormula Sig α) := heq ▸ hs
    simp at hmem
  · intro hne
    by_contra hno
    push Not at hno
    apply hne
    rw [← LindenbaumAlgebra.ofFormula_bot, LindenbaumAlgebra.ofFormula_eq_ofFormula_iff]
    intro M hM
    ext s
    simp [hno M s hM]

/-- A formula `φ` is complete in `T` (Definition 2.1(1)) if and only if its Tarski–Lindenbaum class
`φ / T` is an atom of `LindenbaumAlgebra T`. -/
theorem isCompleteFormula_iff_isAtom_ofFormula {Sig : KeislerSignature.{u, v}} {α : Type w}
    {T : KeislerTheory Sig α} {φ : KeislerFormula Sig α} :
    IsCompleteFormula.{u, v, w, m} T φ ↔
      IsAtom (LindenbaumAlgebra.ofFormula.{u, v, w, m} T φ) := by
  set a := LindenbaumAlgebra.ofFormula.{u, v, w, m} T φ
  constructor
  · intro hcomp
    have hbot_xor := hcomp .bot
    rw [← LindenbaumAlgebra.ofFormula_le_ofFormula_iff,
      ← LindenbaumAlgebra.ofFormula_le_ofFormula_iff,
      LindenbaumAlgebra.ofFormula_neg, LindenbaumAlgebra.ofFormula_bot, compl_bot] at hbot_xor
    have ha_ne : a ≠ ⊥ := by
      intro ha0
      rcases hbot_xor with ⟨_, hnot⟩ | ⟨_, hnot⟩
      · exact hnot le_top
      · exact hnot ha0.le
    refine ⟨ha_ne, fun b hba ↦ ?_⟩
    rcases b with ⟨qb⟩
    induction qb using Quotient.inductionOn with
    | h ψ =>
      change LindenbaumAlgebra.ofFormula T ψ < a at hba
      have hψ := hcomp ψ
      rw [← LindenbaumAlgebra.ofFormula_le_ofFormula_iff,
        ← LindenbaumAlgebra.ofFormula_le_ofFormula_iff,
        LindenbaumAlgebra.ofFormula_neg] at hψ
      rcases hψ with ⟨hle, _⟩ | ⟨hle_compl, _⟩
      · exact False.elim (hba.not_ge hle)
      · have hle_bot : LindenbaumAlgebra.ofFormula.{u, v, w, m} T ψ ≤ ⊥ := by
          calc
            LindenbaumAlgebra.ofFormula.{u, v, w, m} T ψ
                = LindenbaumAlgebra.ofFormula.{u, v, w, m} T ψ ⊓ a :=
                  (inf_eq_left.mpr hba.le).symm
            _ ≤ LindenbaumAlgebra.ofFormula.{u, v, w, m} T ψ ⊓
                  (LindenbaumAlgebra.ofFormula.{u, v, w, m} T ψ)ᶜ :=
                  inf_le_inf_left _ hle_compl
            _ = ⊥ := inf_compl_eq_bot
        exact le_bot_iff.mp hle_bot
  · intro hat ψ
    rw [← LindenbaumAlgebra.ofFormula_le_ofFormula_iff,
      ← LindenbaumAlgebra.ofFormula_le_ofFormula_iff,
      LindenbaumAlgebra.ofFormula_neg]
    set b := LindenbaumAlgebra.ofFormula.{u, v, w, m} T ψ
    have hnot_both : ¬ (a ≤ b ∧ a ≤ bᶜ) := by
      rintro ⟨h1, h2⟩
      have : a ≤ ⊥ := (le_inf h1 h2).trans inf_compl_eq_bot.le
      exact hat.ne_bot (le_bot_iff.mp this)
    by_cases hab : a ⊓ b = ⊥
    · right
      exact ⟨le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr hab),
        fun h ↦ hnot_both ⟨h, le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr hab)⟩⟩
    · left
      have heq : a ⊓ b = a := (hat.le_iff_eq hab).mp inf_le_left
      have hleb : a ≤ b := inf_eq_left.mp heq
      exact ⟨hleb, fun h ↦ hnot_both ⟨hleb, h⟩⟩

/-- An $\mathfrak{L}$-theory `T` is atomic (Definition 2.1(3)) if and only if its
Tarski–Lindenbaum polyadic algebra `LindenbaumAlgebra T` is atomic. -/
theorem isAtomicTheory_iff_isAtomic_lindenbaumAlgebra {Sig : KeislerSignature.{u, v}}
    {α : Type w} {T : KeislerTheory Sig α} :
    IsAtomicTheory.{u, v, w, m} T ↔ IsAtomic (LindenbaumAlgebra.{u, v, w, m} T) := by
  constructor
  · intro hat
    refine ⟨fun b ↦ ?_⟩
    rcases b with ⟨qb⟩
    induction qb using Quotient.inductionOn with
    | h θ =>
      change LindenbaumAlgebra.ofFormula T θ = ⊥ ∨
        ∃ x, IsAtom x ∧ x ≤ LindenbaumAlgebra.ofFormula T θ
      by_cases hθ : LindenbaumAlgebra.ofFormula.{u, v, w, m} T θ = ⊥
      · left; exact hθ
      · right
        rcases hat θ (isConsistentWith_iff_ofFormula_ne_bot.mpr hθ) with ⟨φ, hcomp, himp⟩
        exact ⟨LindenbaumAlgebra.ofFormula T φ,
          isCompleteFormula_iff_isAtom_ofFormula.mp hcomp,
          LindenbaumAlgebra.ofFormula_le_ofFormula_iff.mpr himp⟩
  · intro hat θ hcons
    have hne : LindenbaumAlgebra.ofFormula.{u, v, w, m} T θ ≠ ⊥ :=
      isConsistentWith_iff_ofFormula_ne_bot.mp hcons
    rcases (hat.eq_bot_or_exists_atom_le
      (LindenbaumAlgebra.ofFormula.{u, v, w, m} T θ)).resolve_left hne with ⟨x, hxatom, hle⟩
    rcases x with ⟨qx⟩
    induction qx using Quotient.inductionOn with
    | h φ =>
      exact ⟨φ, isCompleteFormula_iff_isAtom_ofFormula.mpr hxatom,
        LindenbaumAlgebra.ofFormula_le_ofFormula_iff.mp hle⟩

/-! ### Canonical Keisler theory of `BoundedRangePA α` and refutation of Theorem 2.2 -/

section RefutationOfTheorem22

/-- Keisler signature with one `α`-ary predicate symbol for each element of `BoundedRangePA α`. -/
abbrev boundedRangeSig (α : Type u) : KeislerSignature.{u, u} where
  Rel := BoundedRangePA α
  arity _ := α

/-- Algebraic evaluation of formulas over `boundedRangeSig α` into `BoundedRangePA α`. -/
def evalBoundedFormula {α : Type u} :
    KeislerFormula (boundedRangeSig α) α → BoundedRangePA α
  | .atom x args => PolyadicAlgebra.sub args x
  | .bot => ⊥
  | .neg φ => (evalBoundedFormula φ)ᶜ
  | .conj φ ψ => evalBoundedFormula φ ⊓ evalBoundedFormula ψ
  | .existsSet Γ φ => PolyadicAlgebra.cyl Γ (evalBoundedFormula φ)
  | .subst τ φ => PolyadicAlgebra.sub τ (evalBoundedFormula φ)

/-- Canonical `ULift ℕ`-valued structure for `boundedRangeSig α`. -/
abbrev boundedRangeCanonicalModel (α : Type u) :
    KeislerStructure.{u, u, m} (boundedRangeSig α) where
  Carrier := ULift.{m} ℕ
  interp x s := (fun i ↦ (s i).down) ∈ x.carrier

private lemma satisfies_boundedRangeCanonicalModel_iff {α : Type u}
    (φ : KeislerFormula (boundedRangeSig α) α) (s : α → ULift.{m} ℕ) :
    Satisfies (boundedRangeCanonicalModel.{u, m} α) s φ ↔
      (fun i ↦ (s i).down) ∈ (evalBoundedFormula φ).carrier := by
  induction φ generalizing s with
  | atom x args =>
    simp [evalBoundedFormula, boundedRangeCanonicalModel]
    rfl
  | bot =>
    simp [evalBoundedFormula]
  | neg φ ih =>
    simp [evalBoundedFormula, ih]
  | conj φ ψ ihφ ihψ =>
    simp [evalBoundedFormula, ihφ, ihψ]
  | existsSet Γ φ ih =>
    simp only [satisfies_existsSet, evalBoundedFormula, BoundedRangePA.carrier_cyl, mem_setCyl]
    constructor
    · rintro ⟨t, hts, ht⟩
      exact ⟨fun i ↦ (t i).down, (ih t).mp ht, fun j hj ↦ congrArg ULift.down (hts j hj)⟩
    · rintro ⟨t, ht, hts⟩
      refine ⟨fun i ↦ ULift.up (t i), fun j hj ↦ ULift.ext (hts j hj), ?_⟩
      exact (ih (fun i ↦ ULift.up (t i))).mpr ht
  | subst τ φ ih =>
    rw [satisfies_subst, evalBoundedFormula, BoundedRangePA.carrier_sub, mem_setSub]
    exact ih (s ∘ τ)

@[simp]
private lemma evalBoundedFormula_top {α : Type u} :
    evalBoundedFormula (.top : KeislerFormula (boundedRangeSig α) α) = ⊤ := by
  simp [KeislerFormula.top, evalBoundedFormula]

@[simp]
private lemma evalBoundedFormula_imp {α : Type u}
    (φ ψ : KeislerFormula (boundedRangeSig α) α) :
    evalBoundedFormula (φ.imp ψ) = (evalBoundedFormula φ)ᶜ ⊔ evalBoundedFormula ψ := by
  apply BoundedRangePA.ext
  ext s
  classical
  simp [KeislerFormula.imp, evalBoundedFormula]

@[simp]
private lemma evalBoundedFormula_iff {α : Type u}
    (φ ψ : KeislerFormula (boundedRangeSig α) α) :
    evalBoundedFormula (φ.iff ψ) =
      ((evalBoundedFormula φ)ᶜ ⊔ evalBoundedFormula ψ) ⊓
        ((evalBoundedFormula ψ)ᶜ ⊔ evalBoundedFormula φ) := by
  simp [KeislerFormula.iff, evalBoundedFormula]

/-- Complete Keisler theory of `boundedRangeCanonicalModel α`, consisting of all formulas whose
algebraic evaluation in `BoundedRangePA α` equals `⊤`. -/
def boundedRangeTheory (α : Type u) : KeislerTheory (boundedRangeSig α) α :=
  {θ | evalBoundedFormula θ = ⊤}

private lemma modelsTheory_boundedRangeCanonicalModel (α : Type u) :
    ModelsTheory (boundedRangeCanonicalModel.{u, m} α) (boundedRangeTheory α) := by
  intro θ hθ s
  rw [satisfies_boundedRangeCanonicalModel_iff]
  have hθ' : evalBoundedFormula θ = ⊤ := hθ
  rw [hθ']
  simp

private lemma formula_iff_atom_mem_boundedRangeTheory {α : Type u}
    (φ : KeislerFormula (boundedRangeSig α) α) :
    φ.iff (.atom (evalBoundedFormula φ) id) ∈ boundedRangeTheory α := by
  change evalBoundedFormula (φ.iff (.atom (evalBoundedFormula φ) id)) = ⊤
  rw [evalBoundedFormula_iff]
  simp [evalBoundedFormula]

/-- Exact characterization of semantic consequence over `boundedRangeTheory α` at every structure
universe `m`: `boundedRangeTheory α ⊨ φ` iff `evalBoundedFormula φ = ⊤`. -/
theorem entails_boundedRangeTheory_iff {α : Type u}
    (φ : KeislerFormula (boundedRangeSig α) α) :
    Entails.{u, u, u, m} (boundedRangeTheory α) φ ↔ evalBoundedFormula φ = ⊤ := by
  constructor
  · intro hent
    apply BoundedRangePA.ext
    ext s
    simp only [BoundedRangePA.carrier_top, Set.mem_univ, iff_true]
    have hs := hent (boundedRangeCanonicalModel.{u, m} α)
      (modelsTheory_boundedRangeCanonicalModel.{u, m} α) (fun i ↦ ULift.up (s i))
    exact (satisfies_boundedRangeCanonicalModel_iff φ (fun i ↦ ULift.up (s i))).mp hs
  · intro heval M hM s
    exact hM φ heval s

/-- Every formula `φ` is complete in `boundedRangeTheory α` if and only if `evalBoundedFormula φ`
is an atom of `BoundedRangePA α`. -/
theorem isCompleteFormula_boundedRangeTheory_iff {α : Type u}
    (φ : KeislerFormula (boundedRangeSig α) α) :
    IsCompleteFormula.{u, u, u, m} (boundedRangeTheory α) φ ↔
      IsAtom (evalBoundedFormula φ) := by
  constructor
  · intro hcomp
    have hbot := hcomp .bot
    simp only [entails_boundedRangeTheory_iff, evalBoundedFormula_imp, evalBoundedFormula,
      sup_bot_eq, compl_bot, sup_top_eq] at hbot
    have hne : evalBoundedFormula φ ≠ ⊥ := by
      intro h0
      rcases hbot with ⟨_, hnot⟩ | ⟨_, hnot⟩
      · exact hnot trivial
      · apply hnot
        simp [h0]
    refine ⟨hne, fun b hba ↦ ?_⟩
    have hb := hcomp (.atom b id)
    simp only [entails_boundedRangeTheory_iff, evalBoundedFormula_imp, evalBoundedFormula,
      PolyadicAlgebra.sub_id] at hb
    rcases hb with ⟨h1, _⟩ | ⟨h2, _⟩
    · have hle : evalBoundedFormula φ ≤ b := by
        have hc : evalBoundedFormula φ ⊓ bᶜ = ⊥ := by
          have h := congrArg compl h1
          simpa [compl_sup] using h
        have hle' : evalBoundedFormula φ ≤ bᶜᶜ :=
          le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr hc)
        rwa [compl_compl] at hle'
      exact False.elim (hba.not_ge hle)
    · have hdisj : evalBoundedFormula φ ⊓ b = ⊥ := by
        have hc := congrArg compl h2
        simpa [compl_sup] using hc
      have hb_eq : evalBoundedFormula φ ⊓ b = b := inf_eq_right.mpr hba.le
      exact hb_eq.symm.trans hdisj
  · intro hat ψ
    simp only [entails_boundedRangeTheory_iff, evalBoundedFormula_imp]
    set a := evalBoundedFormula φ
    set b := evalBoundedFormula ψ
    have hnot_both : ¬ (aᶜ ⊔ b = ⊤ ∧ aᶜ ⊔ bᶜ = ⊤) := by
      rintro ⟨h1, h2⟩
      have hinf : (aᶜ ⊔ b) ⊓ (aᶜ ⊔ bᶜ) = ⊤ := by rw [h1, h2, top_inf_eq]
      rw [← sup_inf_left, inf_compl_eq_bot, sup_bot_eq] at hinf
      exact hat.ne_bot (compl_eq_top.mp hinf)
    by_cases hab : a ⊓ b = ⊥
    · right
      have htop : aᶜ ⊔ bᶜ = ⊤ := by
        rw [← compl_inf, hab, compl_bot]
      exact ⟨htop, fun h ↦ hnot_both ⟨h, htop⟩⟩
    · left
      have hle : a ≤ b := inf_eq_left.mp ((hat.le_iff_eq hab).mp inf_le_left)
      have htop : aᶜ ⊔ b = ⊤ := by
        apply top_unique
        calc
          ⊤ = aᶜ ⊔ a := compl_sup_eq_top.symm
          _ ≤ aᶜ ⊔ b := sup_le_sup_left hle aᶜ
      exact ⟨htop, fun h ↦ hnot_both ⟨htop, h⟩⟩

/-- `boundedRangeTheory α` is an atomic theory in Keisler's logic $\mathfrak{L}$, and `.top` is
consistent with `boundedRangeTheory α`. -/
theorem isAtomicTheory_boundedRangeTheory (α : Type u) :
    IsAtomicTheory.{u, u, u, m} (boundedRangeTheory α) ∧
      IsConsistentWith.{u, u, u, m} (boundedRangeTheory α) .top := by
  refine ⟨fun θ hcons ↦ ?_, ?_⟩
  · have hne : evalBoundedFormula θ ≠ ⊥ := by
      intro h0
      apply hcons
      rw [entails_boundedRangeTheory_iff]
      simp [evalBoundedFormula, h0]
    rcases BoundedRangePA.exists_boundedSingleton_le_of_ne_bot hne with ⟨q, hq, hle⟩
    let x := BoundedRangePA.boundedSingleton q hq
    refine ⟨.atom x id, ?_, ?_⟩
    · rw [isCompleteFormula_boundedRangeTheory_iff]
      simpa [evalBoundedFormula] using BoundedRangePA.isAtom_boundedSingleton q hq
    · rw [entails_boundedRangeTheory_iff, evalBoundedFormula_imp]
      have hx : evalBoundedFormula (.atom x id) = x := by simp [evalBoundedFormula]
      rw [hx]
      apply top_unique
      calc
        ⊤ = xᶜ ⊔ x := compl_sup_eq_top.symm
        _ ≤ xᶜ ⊔ evalBoundedFormula θ := sup_le_sup_left hle xᶜ
  · rw [IsConsistentWith, entails_boundedRangeTheory_iff]
    simp [evalBoundedFormula]

/-- Joint non-vacuity witness for the hypotheses of Theorem 2.2
(`completereppolyadic2.tex:567-569`): on infinite dimension `ULift ℕ`, `boundedRangeTheory` is an
atomic $\mathfrak{L}$-theory and `.top` is consistent with `boundedRangeTheory`. -/
theorem theorem_2_2_hypotheses_nonvacuous :
    ∃ (α : Type u) (_ : Infinite α) (Sig : KeislerSignature.{u, u})
      (T : KeislerTheory Sig α) (φ : KeislerFormula Sig α),
      IsAtomicTheory.{u, u, u, m} T ∧ IsConsistentWith.{u, u, u, m} T φ :=
  ⟨ULift.{u} ℕ, inferInstance, boundedRangeSig (ULift.{u} ℕ),
    boundedRangeTheory (ULift.{u} ℕ), .top, isAtomicTheory_boundedRangeTheory (ULift.{u} ℕ)⟩

/-- For infinite dimension `α`, `boundedRangeTheory α` admits **no** atomic model in which `.top`
is satisfiable. -/
theorem not_exists_atomicModel_boundedRangeTheory (α : Type u) [Infinite α] :
    ¬ ∃ (M : KeislerStructure.{u, u, m} (boundedRangeSig α)),
        IsAtomicModel.{u, u, u, m} (boundedRangeTheory α) M ∧
          ∃ s : α → M.Carrier, Satisfies M s .top := by
  rintro ⟨M, ⟨hM, hatModel⟩, ⟨s₀, _⟩⟩
  have hCarrier : Nonempty M.Carrier := ⟨s₀ (Infinite.natEmbedding α 0)⟩
  let atF (z : BoundedRangePA α) : KeislerFormula (boundedRangeSig α) α := .atom z id
  let f : PolyadicHom α (BoundedRangePA α) (Set (α → M.Carrier)) :=
    { toFun := fun x ↦ truthSet M (atF x)
      map_sup' := fun x y ↦ by
        have hmem : (atF (x ⊔ y)).iff ((atF x).disj (atF y)) ∈ boundedRangeTheory α := by
          change evalBoundedFormula _ = ⊤
          rw [evalBoundedFormula_iff]
          apply BoundedRangePA.ext
          ext r
          classical
          simp [atF, KeislerFormula.disj, evalBoundedFormula]
          tauto
        ext s
        simpa using hM _ hmem s
      map_inf' := fun x y ↦ by
        have hmem : (atF (x ⊓ y)).iff (.conj (atF x) (atF y)) ∈ boundedRangeTheory α := by
          change evalBoundedFormula _ = ⊤
          rw [evalBoundedFormula_iff]
          apply BoundedRangePA.ext
          ext r
          classical
          simp [atF, evalBoundedFormula]
          tauto
        ext s
        simpa using hM _ hmem s
      map_top' := by
        have hmem : (atF ⊤).iff .top ∈ boundedRangeTheory α := by
          change evalBoundedFormula _ = ⊤
          rw [evalBoundedFormula_iff]
          simp [atF, evalBoundedFormula]
        ext s
        simpa using hM _ hmem s
      map_bot' := by
        have hmem : (atF ⊥).iff .bot ∈ boundedRangeTheory α := by
          change evalBoundedFormula _ = ⊤
          rw [evalBoundedFormula_iff]
          simp [atF, evalBoundedFormula]
        ext s
        simpa using hM _ hmem s
      map_compl' := fun x ↦ by
        have hmem : (atF xᶜ).iff (.neg (atF x)) ∈ boundedRangeTheory α := by
          change evalBoundedFormula _ = ⊤
          rw [evalBoundedFormula_iff]
          apply BoundedRangePA.ext
          ext r
          classical
          simp [atF, evalBoundedFormula]
        ext s
        simpa using hM _ hmem s
      map_cyl' := fun Γ x ↦ by
        have hmem : (atF (PolyadicAlgebra.cyl Γ x)).iff
            (.existsSet Γ (atF x)) ∈ boundedRangeTheory α := by
          change evalBoundedFormula _ = ⊤
          rw [evalBoundedFormula_iff]
          apply BoundedRangePA.ext
          ext r
          classical
          simp [atF, evalBoundedFormula]
        ext s
        have hs := hM _ hmem s
        rw [satisfies_iff] at hs
        change s ∈ truthSet M (atF (PolyadicAlgebra.cyl Γ x)) ↔
          s ∈ PolyadicAlgebra.cyl Γ (truthSet M (atF x))
        rw [cyl_setFun_eq, ← truthSet_existsSet, mem_truthSet, mem_truthSet]
        exact hs
      map_sub' := fun τ x ↦ by
        have hmem : (atF (PolyadicAlgebra.sub τ x)).iff
            (.subst τ (atF x)) ∈ boundedRangeTheory α := by
          change evalBoundedFormula _ = ⊤
          rw [evalBoundedFormula_iff]
          apply BoundedRangePA.ext
          ext r
          classical
          simp [atF, evalBoundedFormula]
        ext s
        have hs := hM _ hmem s
        rw [satisfies_iff] at hs
        change s ∈ truthSet M (atF (PolyadicAlgebra.sub τ x)) ↔
          s ∈ PolyadicAlgebra.sub τ (truthSet M (atF x))
        rw [sub_setFun_eq, ← truthSet_subst, mem_truthSet, mem_truthSet]
        exact hs }
  apply not_isAtomicSingleHom_boundedRangePA f
  rw [isAtomicSingleHom_iff]
  intro s
  rcases hatModel s with ⟨φ, hφcomp, hsφ⟩
  have hφatom : IsAtom (evalBoundedFormula φ) :=
    (isCompleteFormula_boundedRangeTheory_iff φ).mp hφcomp
  have hiff := hM _ (formula_iff_atom_mem_boundedRangeTheory φ) s
  rw [satisfies_iff] at hiff
  refine ⟨evalBoundedFormula φ, hφatom, ?_⟩
  exact hiff.mp hsφ

/-- Formal refutation of Theorem 2.2 (`completereppolyadic2.tex:567-569`) under all standing and
local hypotheses: for infinite dimension `α`, it is not the case that every atomic theory `T` in
Keisler's logic $\mathfrak{L}$ and every formula `φ` consistent with `T` admit an atomic model of
`T` in which `φ` is satisfiable. -/
theorem not_theorem_2_2 (α : Type u) [Infinite α] :
    ¬ (∀ (Sig : KeislerSignature.{u, u}) (T : KeislerTheory Sig α) (φ : KeislerFormula Sig α),
        IsAtomicTheory.{u, u, u, m} T → IsConsistentWith.{u, u, u, m} T φ →
          ∃ (M : KeislerStructure.{u, u, m} Sig),
            IsAtomicModel.{u, u, u, m} T M ∧ ∃ s : α → M.Carrier, Satisfies M s φ) := by
  intro hthm
  have ⟨hat, hcons⟩ := isAtomicTheory_boundedRangeTheory.{u, m} α
  exact not_exists_atomicModel_boundedRangeTheory.{u, m} α
    (hthm (boundedRangeSig α) (boundedRangeTheory α) .top hat hcons)

end RefutationOfTheorem22

end Papers.arxiv_1301_5850
