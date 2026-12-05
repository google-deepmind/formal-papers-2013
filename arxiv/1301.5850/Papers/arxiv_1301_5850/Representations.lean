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

public import PaperLib.Order.BooleanAlgebra.StoneDuality
public import Mathlib.Order.Atoms
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.Topology.GDelta.Basic
public import Papers.arxiv_1301_5850.Defs

/-!
# Representations, Neat Reducts, Degree Invariants, and Stone Topology

Formalizes the representation-theoretic definitions and sound upstream results of Section 1 of
Tarek Sayed Ahmed, *Atomic polyadic algebras of infinite dimension are completely representable*
(`arXiv:1301.5850v1`, `completereppolyadic2.tex`):

- Atomic and complete representations of polyadic algebras and Hirsch–Hodkinson's equivalence
  and atomicity criterion (`completereppolyadic2.tex:311-327`).
- Compressions and neat reducts $\mathfrak{Nr}_J \mathfrak{B}$ and
  $\mathfrak{Nr}_\alpha \mathfrak{B} \in \mathbf{PA}_\alpha$
  (`completereppolyadic2.tex:333-343`).
- Independence, support, effective degree, local degree, and effective cardinality
  (`completereppolyadic2.tex:348-361`).
- Nowhere-density of supremum defect sets in the Stone space `StoneSpectrum B` and avoidance of
  nowhere dense sets by isolated points (`completereppolyadic2.tex:364-374`).

## Main declarations

- `Papers.arxiv_1301_5850.pointUltrafilter`: the ultrafilter $f^{-1}(v) = \{a \in A : v \in f a\}$
  as a point of `StoneSpectrum A`.
- `Papers.arxiv_1301_5850.IsAtomicPolyadicHom`, `Papers.arxiv_1301_5850.IsCompletePolyadicHom`,
  `Papers.arxiv_1301_5850.HasCompleteRepresentation`,
  `Papers.arxiv_1301_5850.HasPointwiseCompleteRepresentation`: atomic and complete
  representations into generalized and single-base polyadic set algebras.
- `Papers.arxiv_1301_5850.isAtomicPolyadicHom_iff_isCompletePolyadicHom` and
  `Papers.arxiv_1301_5850.isAtomic_of_hasCompleteRepresentation`: Lemma 1.2.
- `Papers.arxiv_1301_5850.NeatReduct` and `Papers.arxiv_1301_5850.OrdinalNeatReduct`:
  $J$-compression and neat $\alpha$-reduct polyadic algebras.
- `Papers.arxiv_1301_5850.IsIndependentOf`, `Papers.arxiv_1301_5850.Supports`,
  `Papers.arxiv_1301_5850.effectiveDegree`, `Papers.arxiv_1301_5850.localDegree`,
  `Papers.arxiv_1301_5850.effectiveCardinality`: polyadic support and degree invariants.
- `Papers.arxiv_1301_5850.stoneSpectrum_isNowhereDense_sdiff_biUnion_of_isLUB` and
  `Papers.arxiv_1301_5850.notMem_of_isIsolated_of_isNowhereDense`: Stone-space topological
  facts.

## Source correspondence

- Lemma 1.2 (`completereppolyadic2.tex:323-325`):
  `isAtomicPolyadicHom_iff_isCompletePolyadicHom`, `isAtomicSingleHom_iff_isCompleteSingleHom`,
  `isAtomic_of_hasCompleteRepresentation`.
- Definition 1.3 (`completereppolyadic2.tex:333-343`): `NeatReduct`,
  `NeatReduct.instPolyadicAlgebra`, `OrdinalNeatReduct`,
  `OrdinalNeatReduct.instPolyadicAlgebra`.
- Definition 1.4 (`completereppolyadic2.tex:348-361`): `IsIndependentOf`, `Supports`,
  `effectiveDegree`, `localDegree`, `effectiveCardinality`, `card_neatReduct_eq_of_card_eq`.
- Topological facts (1)–(2) (`completereppolyadic2.tex:364-374`):
  `stoneSpectrum_isNowhereDense_sdiff_biUnion_of_isLUB`,
  `stoneSpectrum_isNowhereDense_compl_biUnion_of_isLUB_top`,
  `notMem_of_isIsolated_of_isNowhereDense`.

## Formalization Notes

None in the results of this module; all items formalized here are mathematically valid.
-/

public section

namespace Papers.arxiv_1301_5850

open Cardinal Ordinal

universe u v w

/-! ### Point ultrafilters, atomic representations, complete representations, and Lemma 1.2 -/

section Representations

variable {I α A : Type*} {U : I → Type*} [BooleanAlgebra A] [PolyadicAlgebra α A]

/-- Two-valued lattice homomorphism `a ↦ decide (v ∈ f a)` evaluating a polyadic set-algebra
homomorphism `f` at a point `v`. -/
noncomputable def evalPointBoolHom (f : PolyadicHom α A (Set (Σ i : I, α → U i)))
    (v : Σ i : I, α → U i) : BoundedLatticeHom A Bool where
  toFun a := @decide (v ∈ f a) (Classical.propDecidable (v ∈ f a))
  map_sup' a b := by
    classical
    change decide (v ∈ f (a ⊔ b)) = (decide (v ∈ f a) || decide (v ∈ f b))
    simp
  map_inf' a b := by
    classical
    change decide (v ∈ f (a ⊓ b)) = (decide (v ∈ f a) && decide (v ∈ f b))
    simp
  map_top' := by
    classical
    change decide (v ∈ f ⊤) = true
    simp
  map_bot' := by
    classical
    change decide (v ∈ f ⊥) = false
    simp

/-- The Boolean ultrafilter $f^{-1}(v) = \{a \in A : v \in f a\}$ induced by a point `v` in the
unit of a generalized polyadic set algebra, viewed as a point of `StoneSpectrum A`. -/
noncomputable def pointUltrafilter (f : PolyadicHom α A (Set (Σ i : I, α → U i)))
    (v : Σ i : I, α → U i) : StoneSpectrum A :=
  (StoneSpectrum.equivSubtype A).symm
    ((BooleanAlgebra.primePFilterEquivBoolHom A).symm (evalPointBoolHom f v))

@[simp]
lemma mem_pointUltrafilter {f : PolyadicHom α A (Set (Σ i : I, α → U i))}
    {v : Σ i : I, α → U i} {a : A} :
    a ∈ pointUltrafilter f v ↔ v ∈ f a := by
  change a ∈ ((BooleanAlgebra.primePFilterEquivBoolHom A).symm (evalPointBoolHom f v)).1 ↔ v ∈ f a
  rw [BooleanAlgebra.mem_primePFilterEquivBoolHom_symm_apply]
  change @decide (v ∈ f a) (Classical.propDecidable (v ∈ f a)) = true ↔ v ∈ f a
  exact @decide_eq_true_iff (v ∈ f a) (Classical.propDecidable (v ∈ f a))

/-- A polyadic homomorphism `f : A → Set (Σ i : I, α → U i)` is atomic if for every point `v` in
the unit `Σ i : I, α → U i`, the point ultrafilter `f⁻¹(v)` is principal. -/
def IsAtomicPolyadicHom (f : PolyadicHom α A (Set (Σ i : I, α → U i))) : Prop :=
  ∀ v : Σ i : I, α → U i, ∃ x : A, (pointUltrafilter f v).toPFilter = Order.PFilter.principal x

/-- Characterization of `IsAtomicPolyadicHom`: every point ultrafilter `f⁻¹(v)` is principal if
and only if every point `v` belongs to `f x` for some atom `x` of `A`. -/
theorem isAtomicPolyadicHom_iff (f : PolyadicHom α A (Set (Σ i : I, α → U i))) :
    IsAtomicPolyadicHom f ↔ ∀ v : Σ i : I, α → U i, ∃ x : A, IsAtom x ∧ v ∈ f x := by
  constructor
  · intro hat v
    rcases hat v with ⟨x, hx⟩
    have hmem : ∀ a : A, v ∈ f a ↔ x ≤ a := by
      intro a
      rw [← mem_pointUltrafilter, ← StoneSpectrum.mem_toPFilter, hx, Order.PFilter.mem_principal]
    have hxv : v ∈ f x := (hmem x).mpr le_rfl
    refine ⟨x, ⟨?_, fun b hbx ↦ ?_⟩, hxv⟩
    · rintro rfl
      simp at hxv
    · by_contra hb0
      have hbv : v ∉ f b := fun hbv ↦ hbx.not_ge ((hmem b).mp hbv)
      have hbcv : v ∈ f bᶜ := by simp [hbv]
      have hxbc : x ≤ bᶜ := (hmem bᶜ).mp hbcv
      have hb_bot : b ≤ ⊥ := by
        calc
          b = b ⊓ x := (inf_eq_left.mpr hbx.le).symm
          _ ≤ b ⊓ bᶜ := inf_le_inf_left b hxbc
          _ = ⊥ := inf_compl_eq_bot
      exact hb0 (le_bot_iff.mp hb_bot)
  · intro hat v
    rcases hat v with ⟨x, hxatom, hxv⟩
    refine ⟨x, ?_⟩
    ext a
    simp only [SetLike.mem_coe, StoneSpectrum.mem_toPFilter, mem_pointUltrafilter,
      Order.PFilter.mem_principal]
    constructor
    · intro hav
      have hxinf : v ∈ f (x ⊓ a) := by simp [hxv, hav]
      have hne : x ⊓ a ≠ ⊥ := by
        intro h0
        rw [h0] at hxinf
        simp at hxinf
      have hxa_eq : x ⊓ a = x := (hxatom.le_iff_eq hne).mp inf_le_left
      exact inf_eq_left.mp hxa_eq
    · intro hxa
      exact f.monotone hxa hxv

/-- A polyadic homomorphism `f : A → Set (Σ i : I, α → U i)` is complete if it turns every
existing greatest lower bound $\prod X$ in `A` into the set-theoretic intersection
$\bigcap_{x \in X} f x$. -/
def IsCompletePolyadicHom (f : PolyadicHom α A (Set (Σ i : I, α → U i))) : Prop :=
  ∀ (X : Set A) (m : A), IsGLB X m → f m = ⋂ x ∈ X, f x

theorem isCompletePolyadicHom_iff (f : PolyadicHom α A (Set (Σ i : I, α → U i))) :
    IsCompletePolyadicHom f ↔ ∀ (X : Set A) (m : A), IsGLB X m → f m = ⋂ x ∈ X, f x := by
  rfl

private lemma isGLB_compl_of_isLUB {B : Type*} [BooleanAlgebra B] {X : Set B} {m : B}
    (hm : IsLUB X m) : IsGLB (compl '' X) mᶜ := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact compl_le_compl (hm.1 hx)
  · intro b hb
    have hmc : m ≤ bᶜ := hm.2 fun x hx ↦ le_compl_iff_le_compl.mp (hb ⟨x, hx, rfl⟩)
    exact le_compl_iff_le_compl.mpr hmc

private lemma isLUB_compl_of_isGLB {B : Type*} [BooleanAlgebra B] {X : Set B} {m : B}
    (hm : IsGLB X m) : IsLUB (compl '' X) mᶜ := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact compl_le_compl (hm.1 hx)
  · intro b hb
    have hmc : bᶜ ≤ m := hm.2 fun x hx ↦ compl_le_iff_compl_le.mp (hb ⟨x, hx, rfl⟩)
    exact compl_le_iff_compl_le.mpr hmc

/-- Preservation of arbitrary existing infima is equivalent to preservation of arbitrary existing
suprema by Boolean duality. -/
theorem isCompletePolyadicHom_iff_isLUB (f : PolyadicHom α A (Set (Σ i : I, α → U i))) :
    IsCompletePolyadicHom f ↔ ∀ (X : Set A) (m : A), IsLUB X m → f m = ⋃ x ∈ X, f x := by
  constructor
  · intro hcomp X m hm
    have h := congrArg compl (hcomp (compl '' X) mᶜ (isGLB_compl_of_isLUB hm))
    ext v
    have hv := congrArg (v ∈ ·) h
    simpa [f.map_compl] using hv
  · intro hlub X m hm
    have h := congrArg compl (hlub (compl '' X) mᶜ (isLUB_compl_of_isGLB hm))
    ext v
    have hv := congrArg (v ∈ ·) h
    simpa [f.map_compl] using hv

/-- Hirsch–Hodkinson equivalence for polyadic algebras: a set-algebra homomorphism (representation)
is atomic if and only if it is complete. -/
theorem isAtomicPolyadicHom_iff_isCompletePolyadicHom
    (f : PolyadicHom α A (Set (Σ i : I, α → U i))) :
    IsAtomicPolyadicHom f ↔ IsCompletePolyadicHom f := by
  constructor
  · intro hat X m hm
    ext v
    simp only [Set.mem_iInter]
    constructor
    · intro hvm x hxX
      exact f.monotone (hm.1 hxX) hvm
    · intro hvX
      rcases hat v with ⟨a, ha⟩
      have hmem : ∀ b : A, v ∈ f b ↔ a ≤ b := by
        intro b
        rw [← mem_pointUltrafilter, ← StoneSpectrum.mem_toPFilter, ha,
          Order.PFilter.mem_principal]
      have hlow : a ∈ lowerBounds X := fun x hxX ↦ (hmem x).mp (hvX x hxX)
      exact (hmem m).mpr (hm.2 hlow)
  · intro hcomp v
    let F : Set A := {a : A | v ∈ f a}
    have hvF : v ∈ ⋂ a ∈ F, f a := Set.mem_iInter₂.mpr fun _ ha ↦ ha
    have hex_lb : ∃ b : A, b ≠ ⊥ ∧ b ∈ lowerBounds F := by
      by_contra hno
      push Not at hno
      have hglb : IsGLB F ⊥ := ⟨fun _ _ ↦ bot_le, fun b hb ↦ by
        by_cases hb0 : b = ⊥
        · simp [hb0]
        · exact False.elim (hno b hb0 hb)⟩
      have hfbot : f ⊥ = ⋂ a ∈ F, f a := hcomp F ⊥ hglb
      rw [← hfbot, f.map_bot] at hvF
      exact hvF
    rcases hex_lb with ⟨b, hb0, hblow⟩
    have hbF : b ∈ F := by
      by_contra hbnot
      have hbcF : bᶜ ∈ F := by
        change v ∈ f bᶜ
        rw [f.map_compl]
        exact hbnot
      have hbbc : b ≤ bᶜ := hblow hbcF
      have : b ≤ ⊥ := by
        calc
          b = b ⊓ b := (inf_idem b).symm
          _ ≤ b ⊓ bᶜ := inf_le_inf_left b hbbc
          _ = ⊥ := inf_compl_eq_bot
      exact hb0 (le_bot_iff.mp this)
    refine ⟨b, ?_⟩
    ext a
    simp only [SetLike.mem_coe, StoneSpectrum.mem_toPFilter, mem_pointUltrafilter,
      Order.PFilter.mem_principal]
    exact ⟨fun ha ↦ hblow ha, fun hba ↦ f.monotone hba hbF⟩

/-- Single-base specialization of `IsAtomicPolyadicHom` for `f : A → Set (α → V)`. -/
def IsAtomicSingleHom {V : Type*} (f : PolyadicHom α A (Set (α → V))) : Prop :=
  IsAtomicPolyadicHom ((singleToGenSetHom α V).comp f)

theorem isAtomicSingleHom_iff {V : Type*} (f : PolyadicHom α A (Set (α → V))) :
    IsAtomicSingleHom f ↔ ∀ s : α → V, ∃ x : A, IsAtom x ∧ s ∈ f x := by
  rw [IsAtomicSingleHom, isAtomicPolyadicHom_iff]
  constructor
  · intro h s
    rcases h ⟨PUnit.unit, s⟩ with ⟨x, hx, hs⟩
    exact ⟨x, hx, by simpa using hs⟩
  · rintro h ⟨_, s⟩
    rcases h s with ⟨x, hx, hs⟩
    exact ⟨x, hx, by simpa using hs⟩

/-- Single-base specialization of `IsCompletePolyadicHom` for `f : A → Set (α → V)`. -/
def IsCompleteSingleHom {V : Type*} (f : PolyadicHom α A (Set (α → V))) : Prop :=
  ∀ (X : Set A) (m : A), IsGLB X m → f m = ⋂ x ∈ X, f x

theorem isCompleteSingleHom_iff {V : Type*} (f : PolyadicHom α A (Set (α → V))) :
    IsCompleteSingleHom f ↔ ∀ (X : Set A) (m : A), IsGLB X m → f m = ⋂ x ∈ X, f x := by
  rfl

/-- Single-base specialization of Lemma 1.2: `f : A → Set (α → V)` is atomic if and only if it is
complete. -/
theorem isAtomicSingleHom_iff_isCompleteSingleHom {V : Type*}
    (f : PolyadicHom α A (Set (α → V))) :
    IsAtomicSingleHom f ↔ IsCompleteSingleHom f := by
  rw [IsAtomicSingleHom, isAtomicPolyadicHom_iff_isCompletePolyadicHom]
  constructor
  · intro h X m hm
    have h' := h X m hm
    ext s
    have hs := congrArg ((⟨PUnit.unit, s⟩ : Σ _ : PUnit.{1}, α → V) ∈ ·) h'
    simpa using hs
  · intro h X m hm
    have h' := h X m hm
    ext ⟨_, s⟩
    have hs := congrArg (s ∈ ·) h'
    simpa using hs

end Representations

/-- A polyadic algebra `A` of dimension `α` has a complete representation (at universe `w`) if
there exists an injective complete polyadic homomorphism from `A` into a generalized polyadic set
algebra `Set (Σ i : I, α → U i)`. -/
def HasCompleteRepresentation (α : Type*) (A : Type*)
    [BooleanAlgebra A] [PolyadicAlgebra α A] : Prop :=
  ∃ (I : Type w) (U : I → Type w) (f : PolyadicHom α A (Set (Σ i : I, α → U i))),
    Function.Injective f ∧ IsCompletePolyadicHom f

/-- Pointwise single-base formulation of complete representability (as used in the proof of the
main claim of Section 1): for every nonzero `c : A`, there exists a base `U` and a supremum-
preserving polyadic homomorphism `f : A → Set (α → U)` with `(f c).Nonempty`. -/
def HasPointwiseCompleteRepresentation (α : Type*) (A : Type*)
    [BooleanAlgebra A] [PolyadicAlgebra α A] : Prop :=
  ∀ c : A, c ≠ ⊥ →
    ∃ (U : Type w) (f : PolyadicHom α A (Set (α → U))),
      (f c).Nonempty ∧ ∀ (X : Set A) (m : A), IsLUB X m → f m = ⋃ x ∈ X, f x

theorem hasPointwiseCompleteRepresentation_iff (α : Type*) (A : Type*)
    [BooleanAlgebra A] [PolyadicAlgebra α A] :
    HasPointwiseCompleteRepresentation.{w} α A ↔
      ∀ c : A, c ≠ ⊥ →
        ∃ (U : Type w) (f : PolyadicHom α A (Set (α → U))),
          (f c).Nonempty ∧ ∀ (X : Set A) (m : A), IsLUB X m → f m = ⋃ x ∈ X, f x := by
  rfl

/-- Every complete representation yields pointwise single-base complete homomorphisms separating
nonzero elements. -/
theorem HasCompleteRepresentation.toPointwise {α A : Type*}
    [BooleanAlgebra A] [PolyadicAlgebra α A]
    (hrep : HasCompleteRepresentation.{w} α A) :
    HasPointwiseCompleteRepresentation.{w} α A := by
  rcases hrep with ⟨I, U, f, hfinj, hfcomp⟩
  have hflub := (isCompletePolyadicHom_iff_isLUB f).mp hfcomp
  intro c hc
  have hfc_ne : f c ≠ ∅ := by
    intro h0
    apply hc
    apply hfinj
    rw [h0, f.map_bot]
    rfl
  rcases Set.nonempty_iff_ne_empty.mpr hfc_ne with ⟨⟨i, s⟩, his⟩
  refine ⟨U i, (genSetProj i).comp f, ⟨s, ?_⟩, fun X m hm ↦ ?_⟩
  · simpa using his
  · have h := hflub X m hm
    ext t
    have ht := congrArg ((⟨i, t⟩ : Σ k : I, α → U k) ∈ ·) h
    simpa using ht

/-- Conversely, pointwise single-base complete homomorphisms separating nonzero elements assemble
via a subdirect product into a global injective complete representation. -/
theorem HasPointwiseCompleteRepresentation.toHasCompleteRepresentation
    {α : Type*} {A : Type u} [BooleanAlgebra A] [PolyadicAlgebra α A]
    (hpw : HasPointwiseCompleteRepresentation.{w} α A) :
    HasCompleteRepresentation.{max u w} α A := by
  classical
  let I : Type (max u w) := ULift.{w} {c : A // c ≠ ⊥}
  choose U f hne hlub using fun c : {c : A // c ≠ ⊥} ↦ hpw c.1 c.2
  let U' : I → Type (max u w) := fun idx ↦ ULift.{u} (U idx.down)
  let liftSeq : ∀ idx : I, (α → U' idx) → (α → U idx.down) :=
    fun _ s j ↦ (s j).down
  let upSeq : ∀ idx : I, (α → U idx.down) → (α → U' idx) :=
    fun _ t j ↦ ULift.up (t j)
  let F : PolyadicHom α A (Set (Σ idx : I, α → U' idx)) :=
    { toFun := fun a ↦ {v | liftSeq v.1 v.2 ∈ f v.1.down a}
      map_sup' := fun a b ↦ by ext v; simp
      map_inf' := fun a b ↦ by ext v; simp
      map_top' := by ext v; simp
      map_bot' := by ext v; simp
      map_compl' := fun a ↦ by ext v; simp
      map_cyl' := fun Γ a ↦ by
        ext ⟨idx, s⟩
        simp only [PolyadicAlgebra.cyl, mem_genSetCyl, Set.mem_ofPred_eq]
        have hf_cyl : f idx.down (PolyadicAlgebra.cyl Γ a) = setCyl Γ (f idx.down a) :=
          (f idx.down).map_cyl Γ a
        rw [hf_cyl, mem_setCyl]
        constructor
        · rintro ⟨t, ht, hts⟩
          exact ⟨upSeq idx t, ht, fun j hj ↦ ULift.ext (hts j hj)⟩
        · rintro ⟨t, ht, hts⟩
          exact ⟨liftSeq idx t, ht, fun j hj ↦ congrArg ULift.down (hts j hj)⟩
      map_sub' := fun τ a ↦ by
        ext ⟨idx, s⟩
        simp only [PolyadicAlgebra.sub, mem_genSetSub, Set.mem_ofPred_eq]
        have hf_sub : f idx.down (PolyadicAlgebra.sub τ a) = setSub τ (f idx.down a) :=
          (f idx.down).map_sub τ a
        rw [hf_sub, mem_setSub]
        rfl }
  refine ⟨I, U', F, ?_, ?_⟩
  · intro a b hab
    by_contra hne_ab
    have hdiff : a ≠ b := hne_ab
    have hnot_both : ¬ (a ≤ b ∧ b ≤ a) := fun ⟨h1, h2⟩ ↦ hdiff (le_antisymm h1 h2)
    have hc_ne : (a \ b) ⊔ (b \ a) ≠ ⊥ := by
      intro h0
      have h1 : a \ b = ⊥ := le_bot_iff.mp (le_sup_left.trans h0.le)
      have h2 : b \ a = ⊥ := le_bot_iff.mp (le_sup_right.trans h0.le)
      exact hnot_both ⟨sdiff_eq_bot_iff.mp h1, sdiff_eq_bot_iff.mp h2⟩
    let c : {c : A // c ≠ ⊥} := ⟨(a \ b) ⊔ (b \ a), hc_ne⟩
    rcases hne c with ⟨t, ht⟩
    have hmemF : (⟨ULift.up c, upSeq (ULift.up c) t⟩ : Σ idx : I, α → U' idx) ∈
        F ((a \ b) ⊔ (b \ a)) := ht
    have hsymm_eq : F ((a \ b) ⊔ (b \ a)) = ∅ := by
      rw [F.map_sup, F.map_sdiff, F.map_sdiff, hab]
      simp
    rw [hsymm_eq] at hmemF
    exact Set.notMem_empty _ hmemF
  · rw [isCompletePolyadicHom_iff_isLUB]
    intro X m hm
    ext ⟨idx, s⟩
    change liftSeq idx s ∈ f idx.down m ↔ ⟨idx, s⟩ ∈ ⋃ x ∈ X, F x
    rw [hlub idx.down X m hm]
    simp only [Set.mem_iUnion]
    rfl

/-- Second clause of Lemma 1.2: every polyadic algebra admitting a complete representation is
atomic. -/
theorem isAtomic_of_hasCompleteRepresentation {α A : Type*}
    [BooleanAlgebra A] [PolyadicAlgebra α A]
    (hrep : HasCompleteRepresentation.{w} α A) : IsAtomic A := by
  rcases hrep with ⟨I, U, f, hfinj, hfcomp⟩
  have hfat : ∀ v : Σ i : I, α → U i, ∃ x : A, IsAtom x ∧ v ∈ f x :=
    (isAtomicPolyadicHom_iff f).mp
      ((isAtomicPolyadicHom_iff_isCompletePolyadicHom f).mpr hfcomp)
  refine ⟨fun b ↦ ?_⟩
  by_cases hb : b = ⊥
  · left; exact hb
  · right
    have hfb : (f b).Nonempty := Set.nonempty_iff_ne_empty.mpr fun h0 ↦
      hb (hfinj (by rw [h0, f.map_bot]; rfl))
    rcases hfb with ⟨v, hvb⟩
    rcases hfat v with ⟨x, hxatom, hxv⟩
    refine ⟨x, hxatom, ?_⟩
    have hvinf : v ∈ f (x ⊓ b) := by simp [hxv, hvb]
    have hne : x ⊓ b ≠ ⊥ := fun h0 ↦ by simp [h0] at hvinf
    exact inf_eq_left.mp ((hxatom.le_iff_eq hne).mp inf_le_left)

/-! ### Compressions and neat reducts (Definition 1.3) -/

section NeatReducts

/-- The $J$-compression (or neat $J$-reduct)
$\mathfrak{Nr}_J B = \{a \in B : \mathsf{c}_{(J^c)} a = a\}$ of a polyadic algebra `B` of
dimension `β`. -/
@[ext]
structure NeatReduct {β : Type*} (B : Type*) [BooleanAlgebra B] [PolyadicAlgebra β B]
    (J : Set β) where
  /-- Underlying element of `B`. -/
  val : B
  /-- Invariance under cylindrification outside `J`. -/
  cyl_compl_eq : PolyadicAlgebra.cyl Jᶜ val = val

namespace NeatReduct

variable {β : Type*} {B : Type*} [BooleanAlgebra B] [PolyadicAlgebra β B] {J : Set β}

instance instBooleanAlgebra : BooleanAlgebra (NeatReduct B J) where
  sup x y := ⟨x.val ⊔ y.val, PolyadicAlgebra.cyl_sup_eq_of_cyl_eq x.cyl_compl_eq y.cyl_compl_eq⟩
  le x y := x.val ≤ y.val
  lt x y := x.val < y.val
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h1 h2 := NeatReduct.ext (le_antisymm h1 h2)
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf x y := ⟨x.val ⊓ y.val, PolyadicAlgebra.cyl_inf_eq_of_cyl_eq x.cyl_compl_eq y.cyl_compl_eq⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf
  le_sup_inf _ _ _ := le_sup_inf
  top := ⟨⊤, PolyadicAlgebra.cyl_top Jᶜ⟩
  le_top _ := le_top
  bot := ⟨⊥, PolyadicAlgebra.cyl_bot Jᶜ⟩
  bot_le _ := bot_le
  compl x := ⟨x.valᶜ, PolyadicAlgebra.cyl_compl_eq_of_cyl_eq x.cyl_compl_eq⟩
  sdiff x y := ⟨x.val \ y.val, by
    rw [sdiff_eq]
    exact PolyadicAlgebra.cyl_inf_eq_of_cyl_eq x.cyl_compl_eq
      (PolyadicAlgebra.cyl_compl_eq_of_cyl_eq y.cyl_compl_eq)⟩
  himp x y := ⟨x.val ⇨ y.val, by
    rw [himp_eq]
    exact PolyadicAlgebra.cyl_sup_eq_of_cyl_eq y.cyl_compl_eq
      (PolyadicAlgebra.cyl_compl_eq_of_cyl_eq x.cyl_compl_eq)⟩
  inf_compl_le_bot x := by
    change x.val ⊓ x.valᶜ ≤ ⊥
    simp
  top_le_sup_compl x := by
    change ⊤ ≤ x.val ⊔ x.valᶜ
    simp
  sdiff_eq _ _ := NeatReduct.ext sdiff_eq
  himp_eq _ _ := NeatReduct.ext himp_eq

@[simp] lemma val_bot : (⊥ : NeatReduct B J).val = ⊥ := rfl
@[simp] lemma val_top : (⊤ : NeatReduct B J).val = ⊤ := rfl
@[simp] lemma val_sup (x y : NeatReduct B J) : (x ⊔ y).val = x.val ⊔ y.val := rfl
@[simp] lemma val_inf (x y : NeatReduct B J) : (x ⊓ y).val = x.val ⊓ y.val := rfl
@[simp] lemma val_compl (x : NeatReduct B J) : xᶜ.val = x.valᶜ := rfl
@[simp] lemma val_le_val {x y : NeatReduct B J} : x.val ≤ y.val ↔ x ≤ y := Iff.rfl

/-- Extension $\bar{\tau} = \tau \cup \mathrm{Id}_{\beta \setminus J}$ of a transformation
`τ : J → J` by the identity outside `J`. -/
noncomputable def extendSub {β : Type*} {J : Set β} (τ : J → J) : β → β :=
  fun b ↦ by
    classical
    exact if hb : b ∈ J then (τ ⟨b, hb⟩).1 else b

@[simp]
lemma extendSub_of_mem {β : Type*} {J : Set β} (τ : J → J) {b : β} (hb : b ∈ J) :
    extendSub τ b = (τ ⟨b, hb⟩).1 := by
  unfold extendSub
  split_ifs
  rfl

@[simp]
lemma extendSub_of_notMem {β : Type*} {J : Set β} (τ : J → J) {b : β} (hb : b ∉ J) :
    extendSub τ b = b := by
  unfold extendSub
  split_ifs
  rfl

private lemma extendSub_id {β : Type*} (J : Set β) : extendSub (id : J → J) = id := by
  ext b
  by_cases hb : b ∈ J <;> simp [hb]

private lemma extendSub_comp {β : Type*} {J : Set β} (σ τ : J → J) :
    extendSub (σ ∘ τ) = extendSub σ ∘ extendSub τ := by
  ext b
  by_cases hb : b ∈ J
  · have hτ : (τ ⟨b, hb⟩).1 ∈ J := (τ ⟨b, hb⟩).2
    simp [hb, hτ]
  · simp [hb]

private lemma preimage_extendSub_compl {β : Type*} {J : Set β} (τ : J → J) :
    extendSub τ ⁻¹' Jᶜ = Jᶜ := by
  ext b
  by_cases hb : b ∈ J
  · simp [hb, (τ ⟨b, hb⟩).2]
  · simp [hb]

private lemma injOn_extendSub_compl {β : Type*} {J : Set β} (τ : J → J) :
    Set.InjOn (extendSub τ) Jᶜ := by
  intro b₁ hb₁ b₂ hb₂ h
  rwa [extendSub_of_notMem τ hb₁, extendSub_of_notMem τ hb₂] at h

/-- The $J$-compression $\mathfrak{Nr}_J B$ carries a canonical `PolyadicAlgebra J` structure. -/
noncomputable instance instPolyadicAlgebra : PolyadicAlgebra J (NeatReduct B J) where
  cyl Γ x := ⟨PolyadicAlgebra.cyl (Subtype.val '' Γ) x.val, by
    rw [PolyadicAlgebra.cyl_cyl, Set.union_comm, ← PolyadicAlgebra.cyl_cyl, x.cyl_compl_eq]⟩
  sub τ x := ⟨PolyadicAlgebra.sub (extendSub τ) x.val, by
    rw [PolyadicAlgebra.cyl_sub_of_injOn x.val (preimage_extendSub_compl τ)
      (injOn_extendSub_compl τ), x.cyl_compl_eq]⟩
  cyl_bot Γ := by ext; simp
  le_cyl Γ x := PolyadicAlgebra.le_cyl (Subtype.val '' Γ) x.val
  cyl_inf_cyl Γ x y := NeatReduct.ext (PolyadicAlgebra.cyl_inf_cyl (Subtype.val '' Γ) x.val y.val)
  cyl_cyl Γ Δ x := by
    ext
    change PolyadicAlgebra.cyl (Subtype.val '' Γ)
        (PolyadicAlgebra.cyl (Subtype.val '' Δ) x.val) =
      PolyadicAlgebra.cyl (Subtype.val '' (Γ ∪ Δ)) x.val
    rw [PolyadicAlgebra.cyl_cyl, Set.image_union]
  sub_sup τ x y := NeatReduct.ext (PolyadicAlgebra.sub_sup (extendSub τ) x.val y.val)
  sub_compl τ x := NeatReduct.ext (PolyadicAlgebra.sub_compl (extendSub τ) x.val)
  sub_id x := by
    ext
    change PolyadicAlgebra.sub (extendSub id) x.val = x.val
    rw [extendSub_id, PolyadicAlgebra.sub_id]
  sub_comp σ τ x := by
    ext
    change PolyadicAlgebra.sub (extendSub (σ ∘ τ)) x.val =
      PolyadicAlgebra.sub (extendSub σ) (PolyadicAlgebra.sub (extendSub τ) x.val)
    rw [extendSub_comp, PolyadicAlgebra.sub_comp]
  sub_cyl_of_eqOn_compl {σ τ Γ} x hστ := by
    ext
    apply PolyadicAlgebra.sub_cyl_of_eqOn_compl x.val
    intro b hb
    by_cases hJ : b ∈ J
    · have hbΓ : (⟨b, hJ⟩ : J) ∉ Γ := fun hmem ↦ hb ⟨⟨b, hJ⟩, hmem, rfl⟩
      simp [hJ, hστ hbΓ]
    · simp [hJ]
  cyl_sub_of_injOn {τ Γ Δ} x hpre hinj := by
    ext
    have hpre' : extendSub τ ⁻¹' (Subtype.val '' Γ) = Subtype.val '' Δ := by
      ext b
      by_cases hJ : b ∈ J
      · simp only [Set.mem_preimage, extendSub_of_mem τ hJ, Set.mem_image, Subtype.exists]
        constructor
        · rintro ⟨a, haJ, haΓ, hval⟩
          have hτeq : τ ⟨b, hJ⟩ = ⟨a, haJ⟩ := Subtype.ext hval.symm
          have hbΔ : (⟨b, hJ⟩ : J) ∈ Δ := by
            rw [← hpre]
            change τ ⟨b, hJ⟩ ∈ Γ
            rwa [hτeq]
          exact ⟨b, hJ, hbΔ, rfl⟩
        · rintro ⟨a, haJ, haΔ, rfl⟩
          have hτΓ : τ ⟨a, haJ⟩ ∈ Γ := by
            have : (⟨a, haJ⟩ : J) ∈ τ ⁻¹' Γ := hpre ▸ haΔ
            exact this
          exact ⟨(τ ⟨a, haJ⟩).1, (τ ⟨a, haJ⟩).2, hτΓ, rfl⟩
      · simp only [Set.mem_preimage, extendSub_of_notMem τ hJ, Set.mem_image, Subtype.exists]
        exact ⟨fun ⟨a, haJ, _, hval⟩ ↦ False.elim (hJ (hval ▸ haJ)),
          fun ⟨a, haJ, _, hval⟩ ↦ False.elim (hJ (hval ▸ haJ))⟩
    have hinj' : Set.InjOn (extendSub τ) (Subtype.val '' Δ) := by
      rintro _ ⟨j₁, hj₁, rfl⟩ _ ⟨j₂, hj₂, rfl⟩ hval
      rw [extendSub_of_mem τ j₁.2, extendSub_of_mem τ j₂.2] at hval
      exact congrArg Subtype.val (hinj hj₁ hj₂ (Subtype.ext hval))
    exact PolyadicAlgebra.cyl_sub_of_injOn x.val hpre' hinj'

end NeatReduct

/-- Transport of a `PolyadicAlgebra` structure along a bijection of dimension index types. -/
@[instance_reducible]
def PolyadicAlgebra.reindex {α γ A : Type*} [BooleanAlgebra A] [PolyadicAlgebra γ A]
    (e : α ≃ γ) : PolyadicAlgebra α A where
  cyl Γ := PolyadicAlgebra.cyl (e '' Γ)
  sub τ := PolyadicAlgebra.sub (e ∘ τ ∘ e.symm)
  cyl_bot Γ := PolyadicAlgebra.cyl_bot (e '' Γ)
  le_cyl Γ := PolyadicAlgebra.le_cyl (e '' Γ)
  cyl_inf_cyl Γ := PolyadicAlgebra.cyl_inf_cyl (e '' Γ)
  cyl_cyl Γ Δ x := by
    rw [PolyadicAlgebra.cyl_cyl, Set.image_union]
  sub_sup τ := PolyadicAlgebra.sub_sup (e ∘ τ ∘ e.symm)
  sub_compl τ := PolyadicAlgebra.sub_compl (e ∘ τ ∘ e.symm)
  sub_id x := by
    have hid : e ∘ id ∘ e.symm = (id : γ → γ) := by ext y; simp
    rw [hid, PolyadicAlgebra.sub_id]
  sub_comp σ τ x := by
    have hcomp : e ∘ (σ ∘ τ) ∘ e.symm = (e ∘ σ ∘ e.symm) ∘ (e ∘ τ ∘ e.symm) := by
      ext y; simp
    rw [hcomp, PolyadicAlgebra.sub_comp]
  sub_cyl_of_eqOn_compl {σ τ Γ} x hστ := by
    apply PolyadicAlgebra.sub_cyl_of_eqOn_compl x
    intro y hy
    have hy' : e.symm y ∉ Γ := fun h ↦ hy ⟨e.symm y, h, e.apply_symm_apply y⟩
    simp [hστ hy']
  cyl_sub_of_injOn {τ Γ Δ} x hpre hinj := by
    subst hpre
    have hpre' : (e ∘ τ ∘ e.symm) ⁻¹' (e '' Γ) = e '' (τ ⁻¹' Γ) := by
      ext y
      simp only [Set.mem_preimage, Function.comp_apply, Set.mem_image,
        EmbeddingLike.apply_eq_iff_eq]
      constructor
      · rintro ⟨a, ha, ha_eq⟩
        subst ha_eq
        exact ⟨e.symm y, ha, e.apply_symm_apply y⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨τ a, by simpa using ha, by simp⟩
    have hinj' : Set.InjOn (e ∘ τ ∘ e.symm) (e '' (τ ⁻¹' Γ)) := by
      rintro _ ⟨a₁, ha₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩ h
      simp only [Function.comp_apply, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq] at h
      exact congrArg e (hinj ha₁ ha₂ h)
    exact PolyadicAlgebra.cyl_sub_of_injOn x hpre' hinj'

/-- Canonical initial-segment embedding `α.ToType ↪ β.ToType` for ordinals `α ≤ β`. -/
noncomputable def ordinalDimEmbedding {α β : Ordinal.{u}} (hαβ : α ≤ β) :
    α.ToType ↪ β.ToType where
  toFun i := Ordinal.ToType.mk ⟨(i.toOrd : Ordinal.{u}), i.toOrd.2.trans_le hαβ⟩
  inj' i₁ i₂ h := by
    have h1 : (⟨(i₁.toOrd : Ordinal.{u}), i₁.toOrd.2.trans_le hαβ⟩ : Set.Iio β) =
        ⟨(i₂.toOrd : Ordinal.{u}), i₂.toOrd.2.trans_le hαβ⟩ :=
      Ordinal.ToType.mk.injective h
    have h2 : (i₁.toOrd : Ordinal.{u}) = (i₂.toOrd : Ordinal.{u}) :=
      congrArg (Subtype.val : Set.Iio β → Ordinal.{u}) h1
    exact Ordinal.ToType.mk.symm.injective (Subtype.ext h2)

/-- The neat $\alpha$-reduct $\mathfrak{Nr}_\alpha \mathfrak{B}$ of a $\beta$-dimensional polyadic
algebra `B` for ordinals `α ≤ β`, yielding an $\alpha$-dimensional polyadic algebra. -/
abbrev OrdinalNeatReduct {α β : Ordinal.{u}} (hαβ : α ≤ β) (B : Type*)
    [BooleanAlgebra B] [PolyadicAlgebra β.ToType B] : Type _ :=
  NeatReduct B (Set.range (ordinalDimEmbedding hαβ))

/-- For ordinals `α ≤ β`, $\mathfrak{Nr}_\alpha \mathfrak{B} \in \mathbf{PA}_\alpha$. -/
noncomputable instance OrdinalNeatReduct.instPolyadicAlgebra {α β : Ordinal.{u}} (hαβ : α ≤ β)
    (B : Type*) [BooleanAlgebra B] [PolyadicAlgebra β.ToType B] :
    PolyadicAlgebra α.ToType (OrdinalNeatReduct hαβ B) :=
  PolyadicAlgebra.reindex (Equiv.ofInjective (ordinalDimEmbedding hαβ)
    (ordinalDimEmbedding hαβ).injective)

end NeatReducts

/-! ### Independence, support, effective degree, local degree, and effective cardinality -/

section DegreeInvariants

/-- An element `a : A` is independent of `J ⊆ α` if `cyl J a = a`. -/
def IsIndependentOf {α A : Type*} [BooleanAlgebra A] [PolyadicAlgebra α A]
    (J : Set α) (a : A) : Prop :=
  PolyadicAlgebra.cyl J a = a

@[simp]
lemma isIndependentOf_iff {α A : Type*} [BooleanAlgebra A] [PolyadicAlgebra α A]
    {J : Set α} {a : A} :
    IsIndependentOf J a ↔ PolyadicAlgebra.cyl J a = a := by
  rfl

/-- A subset `J ⊆ α` supports `a : A` if `a` is independent of `Jᶜ` (`cyl Jᶜ a = a`). -/
def Supports {α A : Type*} [BooleanAlgebra A] [PolyadicAlgebra α A]
    (J : Set α) (a : A) : Prop :=
  IsIndependentOf Jᶜ a

@[simp]
lemma supports_iff {α A : Type*} [BooleanAlgebra A] [PolyadicAlgebra α A]
    {J : Set α} {a : A} :
    Supports J a ↔ PolyadicAlgebra.cyl Jᶜ a = a := by
  rfl

/-- The effective degree $\mathfrak{e}$ of a polyadic algebra `A` of dimension `α`: the smallest
cardinal `κ` such that every element of `A` admits a support of cardinality at most `κ`. -/
noncomputable def effectiveDegree (α : Type u) (A : Type v)
    [BooleanAlgebra A] [PolyadicAlgebra α A] : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∀ a : A, ∃ J : Set α, Supports J a ∧ #J ≤ κ}

/-- On any normalized polyadic algebra (`∀ a, cyl ∅ a = a`), `Set.univ` supports every element, so
the set defining `effectiveDegree α A` is nonempty and bounded above by `#α`. -/
theorem effectiveDegree_le_mk (α : Type u) (A : Type v)
    [BooleanAlgebra A] [PolyadicAlgebra α A]
    (hc₀ : ∀ a : A, PolyadicAlgebra.cyl (∅ : Set α) a = a) :
    effectiveDegree α A ≤ #α := by
  apply csInf_le (OrderBot.bddBelow _)
  intro a
  refine ⟨Set.univ, ?_, by simp⟩
  simp [hc₀ a]

/-- The local degree $\mathfrak{m}$ of a polyadic algebra `A` of dimension `α`: the smallest
cardinal `μ` such that every element of `A` admits a support of cardinality strictly less than
`μ`. -/
noncomputable def localDegree (α : Type u) (A : Type v)
    [BooleanAlgebra A] [PolyadicAlgebra α A] : Cardinal.{u} :=
  sInf {μ : Cardinal.{u} | ∀ a : A, ∃ J : Set α, Supports J a ∧ #J < μ}

/-- On any normalized polyadic algebra (`∀ a, cyl ∅ a = a`), the set defining `localDegree α A` is
nonempty (witnessed by `Order.succ #α`). -/
theorem localDegree_le_succ_mk (α : Type u) (A : Type v)
    [BooleanAlgebra A] [PolyadicAlgebra α A]
    (hc₀ : ∀ a : A, PolyadicAlgebra.cyl (∅ : Set α) a = a) :
    localDegree α A ≤ Order.succ #α := by
  apply csInf_le (OrderBot.bddBelow _)
  intro a
  refine ⟨Set.univ, by simp [hc₀ a], ?_⟩
  rw [Cardinal.mk_univ]
  exact Order.lt_succ #α

/-- When `cyl ∅ a = a` holds for every `a : A`, any bijection `J₁ ≃ J₂` between subsets of `α`
induces an order isomorphism (Boolean isomorphism) `NeatReduct A J₁ ≃o NeatReduct A J₂`, proving
that `#(NeatReduct A J)` depends only on `#J`. -/
noncomputable def neatReductOrderIsoOfEquiv {α A : Type*} [BooleanAlgebra A] [PolyadicAlgebra α A]
    (hc₀ : ∀ a : A, PolyadicAlgebra.cyl (∅ : Set α) a = a)
    {J₁ J₂ : Set α} (e : J₁ ≃ J₂) :
    NeatReduct A J₁ ≃o NeatReduct A J₂ := by
  classical
  by_cases hJ₁ : Nonempty J₁
  · have hJ₂ : Nonempty J₂ := ⟨e hJ₁.some⟩
    let j₁₀ : J₁ := hJ₁.some
    let j₂₀ : J₂ := hJ₂.some
    let σ : α → α := fun i ↦ if hi : i ∈ J₂ then (e.symm ⟨i, hi⟩).1 else j₁₀.1
    let τ : α → α := fun i ↦ if hi : i ∈ J₁ then (e ⟨i, hi⟩).1 else j₂₀.1
    have hτ_pre : τ ⁻¹' J₂ᶜ = ∅ := by
      ext i
      by_cases hi : i ∈ J₁
      · simp [τ, hi, (e ⟨i, hi⟩).2]
      · simp [τ, hi, j₂₀.2]
    have hσ_pre : σ ⁻¹' J₁ᶜ = ∅ := by
      ext i
      by_cases hi : i ∈ J₂
      · simp [σ, hi, (e.symm ⟨i, hi⟩).2]
      · simp [σ, hi, j₁₀.2]
    let toF : NeatReduct A J₁ → NeatReduct A J₂ := fun x ↦
      ⟨PolyadicAlgebra.sub τ x.val, by
        rw [PolyadicAlgebra.cyl_sub_of_injOn x.val hτ_pre (Set.injOn_empty τ), hc₀]⟩
    let invF : NeatReduct A J₂ → NeatReduct A J₁ := fun y ↦
      ⟨PolyadicAlgebra.sub σ y.val, by
        rw [PolyadicAlgebra.cyl_sub_of_injOn y.val hσ_pre (Set.injOn_empty σ), hc₀]⟩
    have hleft : Function.LeftInverse invF toF := fun x ↦ by
      ext
      change PolyadicAlgebra.sub σ (PolyadicAlgebra.sub τ x.val) = x.val
      rw [← PolyadicAlgebra.sub_comp, ← x.cyl_compl_eq]
      have heq : Set.EqOn (σ ∘ τ) id J₁ᶜᶜ := by
        intro i hi
        have hiJ₁ : i ∈ J₁ := not_not.mp hi
        have hemem : (e ⟨i, hiJ₁⟩).1 ∈ J₂ := (e ⟨i, hiJ₁⟩).2
        simp [Function.comp_apply, τ, σ, hiJ₁, hemem]
      rw [PolyadicAlgebra.sub_cyl_of_eqOn_compl x.val heq, PolyadicAlgebra.sub_id,
        x.cyl_compl_eq]
    have hright : Function.RightInverse invF toF := fun y ↦ by
      ext
      change PolyadicAlgebra.sub τ (PolyadicAlgebra.sub σ y.val) = y.val
      rw [← PolyadicAlgebra.sub_comp, ← y.cyl_compl_eq]
      have heq : Set.EqOn (τ ∘ σ) id J₂ᶜᶜ := by
        intro i hi
        have hiJ₂ : i ∈ J₂ := not_not.mp hi
        have hemem : (e.symm ⟨i, hiJ₂⟩).1 ∈ J₁ := (e.symm ⟨i, hiJ₂⟩).2
        simp [Function.comp_apply, τ, σ, hiJ₂, hemem]
      rw [PolyadicAlgebra.sub_cyl_of_eqOn_compl y.val heq, PolyadicAlgebra.sub_id,
        y.cyl_compl_eq]
    exact
      { toFun := toF
        invFun := invF
        left_inv := hleft
        right_inv := hright
        map_rel_iff' := fun {x y} ↦ by
          constructor
          · intro h
            have hval : (toF x).val ≤ (toF y).val := h
            have h' : (invF (toF x)).val ≤ (invF (toF y)).val :=
              PolyadicAlgebra.sub_mono σ hval
            rw [hleft x, hleft y] at h'
            exact h'
          · intro h
            exact PolyadicAlgebra.sub_mono τ h }
  · have hJ₁_empty : J₁ = ∅ := Set.not_nonempty_iff_eq_empty'.mp hJ₁
    have hJ₂ : ¬ Nonempty J₂ := fun ⟨y⟩ ↦ hJ₁ ⟨e.symm y⟩
    have hJ₂_empty : J₂ = ∅ := Set.not_nonempty_iff_eq_empty'.mp hJ₂
    subst hJ₁_empty hJ₂_empty
    exact OrderIso.refl (NeatReduct A ∅)

/-- Independence of $|Nr_J A|$ from the choice of $J \subseteq \alpha$ of given cardinality
(under normalized empty cylindrification `∀ a, cyl ∅ a = a`). -/
theorem card_neatReduct_eq_of_card_eq {α : Type u} {A : Type v}
    [BooleanAlgebra A] [PolyadicAlgebra α A]
    (hc₀ : ∀ a : A, PolyadicAlgebra.cyl (∅ : Set α) a = a)
    {J₁ J₂ : Set α} (hcard : #J₁ = #J₂) :
    #(NeatReduct A J₁) = #(NeatReduct A J₂) := by
  rcases Cardinal.eq.mp hcard with ⟨e⟩
  exact Cardinal.mk_congr (neatReductOrderIsoOfEquiv hc₀ e).toEquiv

/-- The effective cardinality $\mathfrak{c}$ of a polyadic algebra `A` of dimension `α`:
$|Nr_J A|$ for subsets $J \subseteq \alpha$ with $|J| = \mathfrak{e}$. -/
noncomputable def effectiveCardinality (α : Type u) (A : Type v)
    [BooleanAlgebra A] [PolyadicAlgebra α A] : Cardinal.{v} :=
  sInf ({c : Cardinal.{v} |
    ∃ J : Set α, #J = effectiveDegree α A ∧ c = #(NeatReduct A J)})

/-- On any normalized polyadic algebra (`∀ a, cyl ∅ a = a`), there exists `J ⊆ α` with
`#J = effectiveDegree α A`, and `effectiveCardinality α A = #(NeatReduct A J)`. -/
theorem effectiveCardinality_eq_card_neatReduct {α : Type u} {A : Type v}
    [BooleanAlgebra A] [PolyadicAlgebra α A]
    (hc₀ : ∀ a : A, PolyadicAlgebra.cyl (∅ : Set α) a = a)
    {J : Set α} (hJ : #J = effectiveDegree α A) :
    effectiveCardinality α A = #(NeatReduct A J) := by
  have hset : {c : Cardinal.{v} |
      ∃ K : Set α, #K = effectiveDegree α A ∧ c = #(NeatReduct A K)} =
      {#(NeatReduct A J)} := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨K, hK, rfl⟩
      exact card_neatReduct_eq_of_card_eq hc₀ (hK.trans hJ.symm)
    · rintro rfl
      exact ⟨J, hJ, rfl⟩
  rw [effectiveCardinality, hset, csInf_singleton]

end DegreeInvariants

/-! ### Stone-space nowhere-density and isolated-point lemmas -/

section StoneTopology

/-- Topological Fact (1): in the Stone space `StoneSpectrum B` of a Boolean algebra `B`, if `c` is
the supremum (`IsLUB X c`) of `X ⊆ B`, then the defect set
`N_c \ ⋃_{x ∈ X} N_x` is nowhere dense. -/
theorem stoneSpectrum_isNowhereDense_sdiff_biUnion_of_isLUB {B : Type*} [BooleanAlgebra B]
    {X : Set B} {c : B} (hc : IsLUB X c) :
    IsNowhereDense (StoneSpectrum.basicSet c \ ⋃ x ∈ X, StoneSpectrum.basicSet x) := by
  set T : Set (StoneSpectrum B) :=
    StoneSpectrum.basicSet c \ ⋃ x ∈ X, StoneSpectrum.basicSet x
  have hclosed : IsClosed T :=
    (StoneSpectrum.isClosed_basicSet c).sdiff
      (isOpen_biUnion fun x _ ↦ StoneSpectrum.isOpen_basicSet x)
  rw [hclosed.isNowhereDense_iff]
  ext U
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hU
  obtain ⟨_, ⟨d, rfl⟩, hUd, hdT⟩ :=
    StoneSpectrum.isTopologicalBasis_range_basicSet.exists_subset_of_mem_open hU isOpen_interior
  have hd_sub : StoneSpectrum.basicSet d ⊆ T := hdT.trans interior_subset
  have hd_ne_bot : d ≠ ⊥ := by
    rintro rfl
    simp at hUd
  have hdc : d ≤ c :=
    StoneSpectrum.basicSet_subset_iff.mp (hd_sub.trans Set.sdiff_subset)
  have hub : c \ d ∈ upperBounds X := by
    intro x hxX
    have hdisj_set : StoneSpectrum.basicSet (d ⊓ x) = ∅ := by
      rw [StoneSpectrum.basicSet_inf]
      ext V
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hVd hVx
      exact (hd_sub hVd).2 (Set.mem_biUnion hxX hVx)
    have hdx_bot : d ⊓ x = ⊥ :=
      StoneSpectrum.basicSet_injective (hdisj_set.trans StoneSpectrum.basicSet_bot.symm)
    have hx_compl : x ≤ dᶜ :=
      le_compl_iff_disjoint_left.mpr (disjoint_iff.mpr hdx_bot)
    rw [sdiff_eq]
    exact le_inf (hc.1 hxX) hx_compl
  have hcle : c ≤ c \ d := hc.2 hub
  have hd_bot : d ≤ ⊥ := by
    calc
      d = d ⊓ c := (inf_eq_left.mpr hdc).symm
      _ ≤ d ⊓ (c \ d) := inf_le_inf_left d hcle
      _ = d ⊓ (c ⊓ dᶜ) := by rw [sdiff_eq]
      _ = (d ⊓ dᶜ) ⊓ c := by ac_rfl
      _ = ⊥ := by simp
  exact hd_ne_bot (le_bot_iff.mp hd_bot)

/-- Special case of Topological Fact (1) for `c = ⊤`: if `IsLUB X ⊤` in a Boolean algebra `B`,
then `(⋃_{x ∈ X} N_x)ᶜ` is nowhere dense in `StoneSpectrum B`. -/
theorem stoneSpectrum_isNowhereDense_compl_biUnion_of_isLUB_top {B : Type*} [BooleanAlgebra B]
    {X : Set B} (hX : IsLUB X ⊤) :
    IsNowhereDense ((⋃ x ∈ X, StoneSpectrum.basicSet x)ᶜ) := by
  have h := stoneSpectrum_isNowhereDense_sdiff_biUnion_of_isLUB hX
  have hset : (Set.univ \ ⋃ x ∈ X, StoneSpectrum.basicSet x) =
      (⋃ x ∈ X, StoneSpectrum.basicSet x)ᶜ := by
    ext
    simp
  rwa [StoneSpectrum.basicSet_top, hset] at h

/-- Topological Fact (2): if `x` is an isolated point of a topological space `X` (contained in an
open singleton `{x}`), then `x` cannot belong to any nowhere dense subset of `X`. -/
theorem notMem_of_isIsolated_of_isNowhereDense {X : Type*} [TopologicalSpace X]
    {x : X} (hiso : ∃ G : Set X, IsOpen G ∧ x ∈ G ∧ G = {x})
    {T : Set X} (hT : IsNowhereDense T) : x ∉ T := by
  rcases hiso with ⟨G, hGopen, hxG, hGeq⟩
  intro hxT
  have hGsub : G ⊆ closure T := by
    rw [hGeq, Set.singleton_subset_iff]
    exact subset_closure hxT
  have hxint : x ∈ interior (closure T) := mem_interior.mpr ⟨G, hGsub, hGopen, hxG⟩
  rw [IsNowhereDense] at hT
  exact Set.notMem_empty x (hT ▸ hxint)

end StoneTopology

end Papers.arxiv_1301_5850
