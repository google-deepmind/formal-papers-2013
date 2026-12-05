module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan Rupel, David I. Spivak, "The operad
   of temporal wiring diagrams: formalizing a graphical language for discrete-time processes",
   arXiv:1307.6894v1, https://arxiv.org/abs/1307.6894v1. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Operad.Basic
public import PaperLib.CategoryTheory.Operad.Multicategory
public import PaperLib.CategoryTheory.Operad.Algebra
public import PaperLib.CategoryTheory.Operad.Commutative

/-!
# Operad and Algebra Background Bridges

Formalizes the Section 2.1 and Section 3.1 operad-theory bridges for
`Papers.arxiv_1307_6894` directly on top of the canonical carriers
`CategoryTheory.SymmetricMulticategory`, `CategoryTheory.Multifunctor`,
`CategoryTheory.instSymmetricMulticategoryType`, `CategoryTheory.Operad`,
`CategoryTheory.Operad.comm`, `CategoryTheory.Operad.commAlgEquivCommMonCat`, and
`CategoryTheory.Operad.algMultifunctorEquiv`.

## Main declarations

- `Papers.arxiv_1307_6894.Fiber`, `Papers.arxiv_1307_6894.fiberSigmaEquiv`,
  `Papers.arxiv_1307_6894.operadCompAlong`, `Papers.arxiv_1307_6894.operadCompAlong_id_right`,
  `Papers.arxiv_1307_6894.operadCompAlong_id_left`,
  `Papers.arxiv_1307_6894.operadCompAlong_assoc`,
  `Papers.arxiv_1307_6894.multifunctor_map_compAlong`: map-indexed composition along finite-set
  maps `s : M → N`, its identity and associativity laws, and preservation by multifunctors.
- `Papers.arxiv_1307_6894.fiberEquivPUnit`, `Papers.arxiv_1307_6894.fiberId`,
  `Papers.arxiv_1307_6894.operadCompAlong_equiv_id`,
  `Papers.arxiv_1307_6894.operadCompAlong_perm_const`: induced bijection and symmetric-group
  action via composition with unary identities.
- `Papers.arxiv_1307_6894.SetsObj`, `Papers.arxiv_1307_6894.setsOperad_multihom_eq`,
  `Papers.arxiv_1307_6894.setsOperad_comp_apply`,
  `Papers.arxiv_1307_6894.setsOperad_compAlong`: operad of sets `SetsObj` (`Type v`) and its
  evaluation formulas.
- `Papers.arxiv_1307_6894.OperadAlgebra`, `Papers.arxiv_1307_6894.commutativeOperad`,
  `Papers.arxiv_1307_6894.commutativeOperad_unique`,
  `Papers.arxiv_1307_6894.commAlgebraEquivCommMonCat`,
  `Papers.arxiv_1307_6894.commMultifunctorEquivCommMonCat`: algebras over an operad as
  multifunctors into `Type`, the commutative operad, and equivalence of its algebras with
  `CommMonCat`.
-/

@[expose] public section

namespace Papers.arxiv_1307_6894

open CategoryTheory
open SymmetricMulticategory

universe v v₁ v₂ u u₁ u₂

section MapIndexedComposition

/-- The fiber `{ m : M // s m = i }` of a function `s : M → N` over an element `i : N`. -/
abbrev Fiber {M N : Type*} (s : M → N) (i : N) : Type _ :=
  { m : M // s m = i }

/-- Definitional expansion of `Fiber`. -/
lemma fiber_def {M N : Type*} (s : M → N) (i : N) :
    Fiber s i = { m : M // s m = i } := rfl

/-- Canonical bijection identifying `M` with the disjoint union of the fibers of `s : M → N`. -/
def fiberSigmaEquiv {M N : Type*} (s : M → N) : M ≃ Σ i : N, { m : M // s m = i } :=
  (Equiv.sigmaFiberEquiv s).symm

/-- `fiberSigmaEquiv s` is the inverse of Mathlib's `Equiv.sigmaFiberEquiv s`. -/
lemma fiberSigmaEquiv_eq_symm_sigmaFiberEquiv {M N : Type*} (s : M → N) :
    fiberSigmaEquiv s = (Equiv.sigmaFiberEquiv s).symm := rfl

/-- Forward evaluation of `fiberSigmaEquiv s`. -/
@[simp, grind =]
lemma fiberSigmaEquiv_apply {M N : Type*} (s : M → N) (m : M) :
    fiberSigmaEquiv s m = ⟨s m, ⟨m, rfl⟩⟩ := rfl

/-- Inverse evaluation of `fiberSigmaEquiv s`. -/
@[simp, grind =]
lemma fiberSigmaEquiv_symm_apply {M N : Type*} (s : M → N) (p : Σ i : N, { m : M // s m = i }) :
    (fiberSigmaEquiv s).symm p = p.2.1 := rfl

lemma fiberSigmaEquiv_snd_fst {M N : Type*} (s : M → N) (m : M) :
    (fiberSigmaEquiv s m).2.1 = m := rfl

/-- Singleton fiber equivalence over `PUnit` for the constant map `fun _ : M ↦ PUnit.unit`. -/
def fiberPUnitEquiv (M : Type*) :
    { m : M // (fun _ : M ↦ PUnit.unit) m = PUnit.unit } ≃ M where
  toFun m := m.1
  invFun m := ⟨m, rfl⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv _ := rfl

/-- Forward evaluation of `fiberPUnitEquiv M`. -/
@[simp, grind =]
lemma fiberPUnitEquiv_apply {M : Type*}
    (m : { m : M // (fun _ : M ↦ PUnit.unit) m = PUnit.unit }) :
    fiberPUnitEquiv M m = m.1 := rfl

/-- Inverse evaluation of `fiberPUnitEquiv M`. -/
@[simp, grind =]
lemma fiberPUnitEquiv_symm_apply {M : Type*} (m : M) :
    (fiberPUnitEquiv M).symm m = ⟨m, rfl⟩ := rfl

/-- For a bijection `σ : I' ≃ I`, every fiber `{ i' : I' // σ i' = i }` is canonically equivalent
to `PUnit`. -/
def fiberEquivPUnit {I I' : Type*} (σ : I' ≃ I) (i : I) :
    { i' : I' // σ i' = i } ≃ PUnit where
  toFun _ := PUnit.unit
  invFun _ := ⟨σ.symm i, σ.apply_symm_apply i⟩
  left_inv := fun ⟨i', hi'⟩ ↦ Subtype.ext (by subst hi'; exact σ.symm_apply_apply i')
  right_inv := fun ⟨⟩ ↦ rfl

/-- Forward evaluation of `fiberEquivPUnit σ i`. -/
@[simp, grind =]
lemma fiberEquivPUnit_apply {I I' : Type*} (σ : I' ≃ I) (i : I) (m : { i' : I' // σ i' = i }) :
    fiberEquivPUnit σ i m = PUnit.unit := rfl

/-- Inverse evaluation of `fiberEquivPUnit σ i`. -/
@[simp, grind =]
lemma fiberEquivPUnit_symm_apply {I I' : Type*} (σ : I' ≃ I) (i : I) (u : PUnit) :
    (fiberEquivPUnit σ i).symm u = ⟨σ.symm i, σ.apply_symm_apply i⟩ := rfl

/-- Restriction of `s : M → N` to the fibers over a fixed `i : P` along `t : N → P`. -/
def sFiber {M N P : Type*} (t : N → P) (s : M → N) (i : P)
    (m : { m : M // t (s m) = i }) : { j : N // t j = i } :=
  ⟨s m.1, m.2⟩

/-- Evaluation of `sFiber t s i`. -/
@[simp, grind =]
lemma sFiber_apply {M N P : Type*} (t : N → P) (s : M → N) (i : P)
    (m : { m : M // t (s m) = i }) :
    (sFiber t s i m).1 = s m.1 := rfl

/-- Canonical bijection identifying the double fiber `{ m // sFiber t s i m = j }` with the fiber
`{ m : M // s m = j.1 }`. -/
def doubleFiberEquiv {M N P : Type*} (t : N → P) (s : M → N) (i : P) (j : { j : N // t j = i }) :
    { m : { m : M // t (s m) = i } // sFiber t s i m = j } ≃ { m : M // s m = j.1 } where
  toFun m := ⟨m.1.1, congrArg Subtype.val m.2⟩
  invFun m := ⟨⟨m.1, m.2.symm ▸ j.2⟩, Subtype.ext m.2⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

/-- Forward evaluation of `doubleFiberEquiv t s i j`. -/
@[simp, grind =]
lemma doubleFiberEquiv_apply {M N P : Type*} (t : N → P) (s : M → N) (i : P)
    (j : { j : N // t j = i }) (m : { m : { m : M // t (s m) = i } // sFiber t s i m = j }) :
    (doubleFiberEquiv t s i j m).1 = m.1.1 := rfl

/-- Inverse evaluation of `doubleFiberEquiv t s i j`. -/
@[simp, grind =]
lemma doubleFiberEquiv_symm_apply {M N P : Type*} (t : N → P) (s : M → N) (i : P)
    (j : { j : N // t j = i }) (m : { m : M // s m = j.1 }) :
    ((doubleFiberEquiv t s i j).symm m).1.1 = m.1 := rfl

private lemma comp_congrProfile {C : Type u} [SymmetricMulticategory.{v, u} C]
    {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    {Y : I → C} {Z : C} {X₁ X₂ : (i : I) → J i → C}
    (h : ∀ i, X₁ i = X₂ i) (ψ : Multihom Y Z) (φ : (i : I) → Multihom (X₁ i) (Y i)) :
    SymmetricMulticategory.comp ψ (fun i ↦ congrProfile (h i) (φ i)) =
      congrProfile (funext fun p : Σ i, J i ↦ congrFun (h p.1) p.2)
        (SymmetricMulticategory.comp ψ φ) := by
  obtain rfl : X₁ = X₂ := funext h
  have h1 : (fun i ↦ congrProfile (h i) (φ i)) = φ :=
    funext fun i ↦ congrProfile_apply_self (h i) (φ i)
  rw [h1, congrProfile_apply_self]

/-- Map-indexed operadic composition along a function `s : M → N` between finite sets: composes
`ψ : Multihom Y Z` with fiberwise multimorphisms `φ i` over `s⁻¹(i)` into `Multihom X Z`. -/
def operadCompAlong {C : Type u} [SymmetricMulticategory.{v, u} C]
    {M N : Type} [Finite M] [Finite N] (s : M → N) {Z : C} {Y : N → C} {X : M → C}
    (ψ : Multihom Y Z)
    (φ : ∀ i : N, Multihom (fun m : { m : M // s m = i } ↦ X m.1) (Y i)) : Multihom X Z :=
  congrProfile (funext fun m ↦ congrArg X (fiberSigmaEquiv_snd_fst s m))
    (reindex (fiberSigmaEquiv s) (SymmetricMulticategory.comp ψ φ))

/-- Definitional expansion of `operadCompAlong`. -/
lemma operadCompAlong_def {C : Type u} [SymmetricMulticategory.{v, u} C]
    {M N : Type} [Finite M] [Finite N] (s : M → N) {Z : C} {Y : N → C} {X : M → C}
    (ψ : Multihom Y Z)
    (φ : ∀ i : N, Multihom (fun m : { m : M // s m = i } ↦ X m.1) (Y i)) :
    operadCompAlong s ψ φ =
      congrProfile (funext fun m ↦ congrArg X (fiberSigmaEquiv_snd_fst s m))
        (reindex (fiberSigmaEquiv s) (SymmetricMulticategory.comp ψ φ)) := rfl

private lemma operadCompAlong_eq_reindex {C : Type u} [SymmetricMulticategory.{v, u} C]
    {M N : Type} [Finite M] [Finite N] (s : M → N) {Z : C} {Y : N → C} {X : M → C}
    (ψ : Multihom Y Z)
    (φ : ∀ i : N, Multihom (fun m : { m : M // s m = i } ↦ X m.1) (Y i)) :
    operadCompAlong s ψ φ = reindex (fiberSigmaEquiv s) (SymmetricMulticategory.comp ψ φ) :=
  congrProfile_apply_self _ _

/-- Unary identity on `Y i` transported to the singleton fiber `{ i' : I' // σ i' = i }` along
a bijection `σ : I' ≃ I`. -/
def fiberId {C : Type u} [SymmetricMulticategory.{v, u} C] {I I' : Type} [Finite I']
    (σ : I' ≃ I) (Y : I → C) (i : I) :
    Multihom (fun i' : { i' : I' // σ i' = i } ↦ Y (σ i'.1)) (Y i) :=
  congrProfile (funext fun i' ↦ congrArg Y i'.2.symm)
    (reindex (fiberEquivPUnit σ i) (SymmetricMulticategory.id (Y i)))

/-- Definitional expansion of `fiberId`. -/
lemma fiberId_def {C : Type u} [SymmetricMulticategory.{v, u} C] {I I' : Type} [Finite I']
    (σ : I' ≃ I) (Y : I → C) (i : I) :
    fiberId σ Y i = congrProfile (funext fun i' ↦ congrArg Y i'.2.symm)
      (reindex (fiberEquivPUnit σ i) (SymmetricMulticategory.id (Y i))) := rfl

/-- Left identity law for map-indexed composition: composing `SymmetricMulticategory.id Z` along
`fun _ : M ↦ PUnit.unit` with `φ` recovers `φ`. -/
theorem operadCompAlong_id_left {C : Type u} [SymmetricMulticategory.{v, u} C]
    {M : Type} [Finite M] {X : M → C} {Z : C} (φ : Multihom X Z) :
    operadCompAlong (fun _ : M ↦ PUnit.unit) (SymmetricMulticategory.id Z)
      (fun _ ↦ congrProfile (funext fun m ↦ congrArg X (fiberPUnitEquiv_apply m))
        (reindex (fiberPUnitEquiv M) φ)) = φ := by
  let s : M → PUnit := fun _ ↦ PUnit.unit
  let φ' : ∀ _ : PUnit, Multihom (fun m : { m : M // s m = PUnit.unit } ↦ X m.1) Z :=
    fun _ ↦ congrProfile (funext fun m ↦ congrArg X (fiberPUnitEquiv_apply m))
      (reindex (fiberPUnitEquiv M) φ)
  refine (operadCompAlong_eq_reindex (X := X) s (SymmetricMulticategory.id Z) φ').trans ?_
  have hcomp :
      SymmetricMulticategory.comp (SymmetricMulticategory.id Z) φ' =
        congrProfile (funext fun p : Σ _ : PUnit, { m : M // s m = PUnit.unit } ↦
          congrArg X (fiberPUnitEquiv_apply p.2))
          (SymmetricMulticategory.comp (SymmetricMulticategory.id Z)
            (fun _ ↦ reindex (fiberPUnitEquiv M) φ)) :=
    comp_congrProfile _ (SymmetricMulticategory.id Z) (fun _ ↦ reindex (fiberPUnitEquiv M) φ)
  refine (congrArg (reindex (fiberSigmaEquiv s)) hcomp).trans ?_
  refine (reindex_congrProfile (fiberSigmaEquiv s) _ _).trans ?_
  refine (congrArg (congrProfile _)
    ((congrArg (reindex (fiberSigmaEquiv s))
      (comp_reindex (fun _ ↦ fiberPUnitEquiv M) (SymmetricMulticategory.id Z) (fun _ ↦ φ))).trans
      (reindex_trans (fiberSigmaEquiv s) (Equiv.sigmaCongrRight (fun _ ↦ fiberPUnitEquiv M))
        _).symm)).trans ?_
  have hre :
      reindex ((fiberSigmaEquiv s).trans (Equiv.sigmaCongrRight (fun _ ↦ fiberPUnitEquiv M)))
        (SymmetricMulticategory.comp (SymmetricMulticategory.id Z) (fun _ ↦ φ)) =
      reindex (Equiv.uniqueSigma (α := PUnit) (fun _ ↦ M)).symm
        (SymmetricMulticategory.comp (SymmetricMulticategory.id Z) (fun _ ↦ φ)) :=
    reindex_eq_of_eq (Equiv.ext fun _ ↦ rfl) rfl rfl _
  rw [hre, SymmetricMulticategory.id_comp φ]
  exact congrProfile_apply_self _ φ

/-- Composing `ψ` along a bijection `σ : I' ≃ I` with fiberwise identities `fiberId σ Y` recovers
`SymmetricMulticategory.reindex σ ψ`. -/
theorem operadCompAlong_equiv_id {C : Type u} [SymmetricMulticategory.{v, u} C]
    {I I' : Type} [Finite I] [Finite I'] (σ : I' ≃ I)
    {Y : I → C} {Z : C} (ψ : Multihom Y Z) :
    operadCompAlong (σ : I' → I) ψ (fiberId σ Y) = reindex σ ψ := by
  refine (operadCompAlong_eq_reindex (X := fun i' ↦ Y (σ i')) (σ : I' → I) ψ (fiberId σ Y)).trans
    ?_
  have hfib : fiberId σ Y = fun i ↦ congrProfile (funext fun i' ↦ congrArg Y i'.2.symm)
      (reindex (fiberEquivPUnit σ i) (SymmetricMulticategory.id (Y i))) := rfl
  refine (congrArg (fun f ↦ reindex (fiberSigmaEquiv (σ : I' → I))
    (SymmetricMulticategory.comp ψ f)) hfib).trans ?_
  refine (congrArg (reindex (fiberSigmaEquiv (σ : I' → I)))
    (comp_congrProfile _ ψ
      (fun i ↦ reindex (fiberEquivPUnit σ i) (SymmetricMulticategory.id (Y i))))).trans ?_
  refine (reindex_congrProfile (fiberSigmaEquiv (σ : I' → I)) _ _).trans ?_
  refine (congrArg (congrProfile _)
    ((congrArg (reindex (fiberSigmaEquiv (σ : I' → I)))
      (comp_reindex (fiberEquivPUnit σ) ψ (fun i ↦ SymmetricMulticategory.id (Y i)))).trans
      (reindex_trans (fiberSigmaEquiv (σ : I' → I))
        (Equiv.sigmaCongrRight (fiberEquivPUnit σ)) _).symm)).trans ?_
  refine (congrArg (congrProfile _)
    ((reindex_eq_of_eq (Equiv.ext fun _ ↦ rfl) rfl rfl
      (SymmetricMulticategory.comp ψ (fun i ↦ SymmetricMulticategory.id (Y i)))).trans
      ((reindex_trans σ (Equiv.sigmaPUnit I).symm _).trans
        (congrArg (reindex σ) (SymmetricMulticategory.comp_id ψ))))).trans ?_
  exact congrProfile_apply_self _ (reindex σ ψ)

/-- Right identity law for map-indexed composition: composing `ψ : Multihom Y Z` along
`_root_.id : N → N` with fiberwise identities recovers `ψ`. -/
@[simp]
theorem operadCompAlong_id_right {C : Type u} [SymmetricMulticategory.{v, u} C]
    {N : Type} [Finite N] {Y : N → C} {Z : C} (ψ : Multihom Y Z) :
    operadCompAlong (_root_.id : N → N) ψ (fiberId (Equiv.refl N) Y) = ψ :=
  (operadCompAlong_equiv_id (Equiv.refl N) ψ).trans (reindex_refl ψ)

private lemma reindex_congr_equiv {C : Type u} [SymmetricMulticategory.{v, u} C]
    {I I' : Type} [Finite I] [Finite I'] {X : I → C} {Y : C}
    (e₁ e₂ : I' ≃ I) (he : e₁ = e₂) (θ : Multihom X Y) :
    reindex e₁ θ =
      congrProfile (funext fun i' ↦ congrArg X (congrArg (fun e : I' ≃ I ↦ e i') he.symm))
        (reindex e₂ θ) := by
  subst he; rfl

/-- Associativity law for map-indexed operadic composition along composable maps `M → N → P`. -/
theorem operadCompAlong_assoc {C : Type u} [SymmetricMulticategory.{v, u} C]
    {M N P : Type} [Finite M] [Finite N] [Finite P]
    (s : M → N) (t : N → P) {Z : C} {Y : P → C} {X : N → C} {W : M → C}
    (θ : Multihom Y Z)
    (φ : ∀ i : P, Multihom (fun j : { j : N // t j = i } ↦ X j.1) (Y i))
    (ψ : ∀ k : N, Multihom (fun m : { m : M // s m = k } ↦ W m.1) (X k)) :
    operadCompAlong s (operadCompAlong t θ φ) ψ =
      operadCompAlong (t ∘ s) θ fun i ↦
        operadCompAlong (sFiber t s i) (φ i) fun j ↦
          reindex (doubleFiberEquiv t s i j) (ψ j.1) := by
  let σ_t := fiberSigmaEquiv t
  let β_s : (Σ i : P, { j : N // t j = i }) → Type := fun p ↦ { m : M // s m = p.2.1 }
  let e₁ := ((fiberSigmaEquiv s).trans (Equiv.sigmaCongrLeft (β := β_s) σ_t)).trans
    (Equiv.sigmaAssoc (fun (_ : P) (j : { j : N // t j = _ }) ↦ { m : M // s m = j.1 }))
  let e₂ := (fiberSigmaEquiv (t ∘ s)).trans (Equiv.sigmaCongrRight fun i ↦
    (fiberSigmaEquiv (sFiber t s i)).trans (Equiv.sigmaCongrRight (doubleFiberEquiv t s i)))
  have hLHS : operadCompAlong s (operadCompAlong t θ φ) ψ =
      reindex ((fiberSigmaEquiv s).trans (Equiv.sigmaCongrLeft (β := β_s) σ_t))
        (SymmetricMulticategory.comp (SymmetricMulticategory.comp θ φ)
          (fun p : Σ i : P, { j : N // t j = i } ↦ ψ p.2.1)) := by
    refine (operadCompAlong_eq_reindex (X := W) s (operadCompAlong (X := X) t θ φ) ψ).trans ?_
    have ht : operadCompAlong (X := X) t θ φ =
        reindex σ_t (SymmetricMulticategory.comp θ φ) :=
      operadCompAlong_eq_reindex (X := X) t θ φ
    refine (congrArg (fun u ↦ reindex (fiberSigmaEquiv s)
      (SymmetricMulticategory.comp u ψ)) ht).trans ?_
    have hrc := reindex_comp (J := β_s) σ_t (SymmetricMulticategory.comp θ φ)
      (fun p : Σ i : P, { j : N // t j = i } ↦ ψ p.2.1)
    exact (congrArg (reindex (fiberSigmaEquiv s)) hrc).trans
      (reindex_trans (fiberSigmaEquiv s) (Equiv.sigmaCongrLeft (β := β_s) σ_t) _).symm
  have hmid :
      SymmetricMulticategory.comp (SymmetricMulticategory.comp θ φ)
        (fun p : Σ i : P, { j : N // t j = i } ↦ ψ p.2.1) =
      reindex (Equiv.sigmaAssoc (fun i j ↦ { m : M // s m = j.1 }))
        (SymmetricMulticategory.comp θ
          (fun i ↦ SymmetricMulticategory.comp (φ i) (fun j ↦ ψ j.1))) :=
    SymmetricMulticategory.comp_assoc θ φ (fun _ j ↦ ψ j.1)
  have hRHS :
      operadCompAlong (t ∘ s) θ (fun i ↦
        operadCompAlong (sFiber t s i) (φ i) fun j ↦
          reindex (doubleFiberEquiv t s i j) (ψ j.1)) =
      reindex e₂ (SymmetricMulticategory.comp θ
          (fun i ↦ SymmetricMulticategory.comp (φ i) (fun j ↦ ψ j.1))) := by
    refine (operadCompAlong_eq_reindex (X := W) (t ∘ s) θ _).trans ?_
    have hinner :
        (fun i : P ↦ operadCompAlong (X := fun m : { m : M // t (s m) = i } ↦ W m.1)
          (sFiber t s i) (φ i) fun j ↦ reindex (doubleFiberEquiv t s i j) (ψ j.1)) =
        fun i : P ↦ reindex ((fiberSigmaEquiv (sFiber t s i)).trans
          (Equiv.sigmaCongrRight (doubleFiberEquiv t s i)))
          (SymmetricMulticategory.comp (φ i) (fun j ↦ ψ j.1)) := by
      funext i
      refine (operadCompAlong_eq_reindex (X := fun m : { m : M // t (s m) = i } ↦ W m.1)
        (sFiber t s i) (φ i) _).trans ?_
      exact (congrArg (reindex (fiberSigmaEquiv (sFiber t s i)))
        (comp_reindex (doubleFiberEquiv t s i) (φ i) (fun j ↦ ψ j.1))).trans
        (reindex_trans (fiberSigmaEquiv (sFiber t s i))
          (Equiv.sigmaCongrRight (doubleFiberEquiv t s i)) _).symm
    refine (congrArg (fun f ↦ reindex (fiberSigmaEquiv (t ∘ s))
      (SymmetricMulticategory.comp θ f)) hinner).trans ?_
    exact (congrArg (reindex (fiberSigmaEquiv (t ∘ s)))
      (comp_reindex (fun i ↦ (fiberSigmaEquiv (sFiber t s i)).trans
        (Equiv.sigmaCongrRight (doubleFiberEquiv t s i))) θ _)).trans
      (reindex_trans (fiberSigmaEquiv (t ∘ s)) _ _).symm
  refine hLHS.trans ((congrArg (reindex _) hmid).trans ?_)
  refine (reindex_trans ((fiberSigmaEquiv s).trans (Equiv.sigmaCongrLeft (β := β_s) σ_t))
    (Equiv.sigmaAssoc (fun (_ : P) (j : { j : N // t j = _ }) ↦ { m : M // s m = j.1 }))
    _).symm.trans ?_
  have heq :
      reindex e₁ (SymmetricMulticategory.comp θ
        (fun i ↦ SymmetricMulticategory.comp (φ i) (fun j ↦ ψ j.1))) =
      reindex e₂ (SymmetricMulticategory.comp θ
        (fun i ↦ SymmetricMulticategory.comp (φ i) (fun j ↦ ψ j.1))) := by
    refine (reindex_congr_equiv e₁ e₂ (Equiv.ext fun _ ↦ rfl) _).trans ?_
    exact congrProfile_apply_self (X := W) _ _
  exact heq.trans hRHS.symm

/-- Every multifunctor `F : Multifunctor C D` preserves map-indexed operadic composition. -/
@[simp]
theorem multifunctor_map_compAlong {C : Type u₁} [SymmetricMulticategory.{v₁, u₁} C]
    {D : Type u₂} [SymmetricMulticategory.{v₂, u₂} D] (F : Multifunctor C D)
    {M N : Type} [Finite M] [Finite N] (s : M → N) {Z : C} {Y : N → C} {X : M → C}
    (ψ : Multihom Y Z)
    (φ : ∀ i : N, Multihom (fun m : { m : M // s m = i } ↦ X m.1) (Y i)) :
    F.map (operadCompAlong s ψ φ) = operadCompAlong s (F.map ψ) (fun i ↦ F.map (φ i)) := by
  refine (congrArg F.map (operadCompAlong_eq_reindex (X := X) s ψ φ)).trans ?_
  refine (F.map_reindex (fiberSigmaEquiv s) (SymmetricMulticategory.comp ψ φ)).trans ?_
  refine (congrArg (reindex (fiberSigmaEquiv s)) (F.map_comp ψ φ)).trans ?_
  exact (operadCompAlong_eq_reindex (X := fun m ↦ F.obj (X m)) s (F.map ψ)
    (fun i ↦ F.map (φ i))).symm

end MapIndexedComposition

section SymmetricAction

/-- Composing `ψ` on a constant profile along a permutation `σ : Equiv.Perm I` with fiberwise
identities realizes the right symmetric-group action `MulOpposite.op σ • ψ`. -/
theorem operadCompAlong_perm_const {C : Type u} [SymmetricMulticategory.{v, u} C]
    {I : Type} [Finite I] (σ : Equiv.Perm I) {X Z : C}
    (ψ : Multihom (fun _ : I ↦ X) Z) :
    operadCompAlong (σ : I → I) ψ (fiberId σ (fun _ : I ↦ X)) = MulOpposite.op σ • ψ :=
  (operadCompAlong_equiv_id σ ψ).trans (SymmetricMulticategory.op_smul_eq_reindex σ ψ).symm

/-- Repeated composition with fiberwise identities along permutations `τ` and `σ` matches the
product action `(MulOpposite.op σ * MulOpposite.op τ) • ψ`. -/
theorem operadCompAlong_perm_mul {C : Type u} [SymmetricMulticategory.{v, u} C]
    {I : Type} [Finite I] (σ τ : Equiv.Perm I) {X Z : C}
    (ψ : Multihom (fun _ : I ↦ X) Z) :
    operadCompAlong (σ : I → I)
      (operadCompAlong (τ : I → I) ψ (fiberId τ (fun _ : I ↦ X)))
      (fiberId σ (fun _ : I ↦ X)) =
      (MulOpposite.op σ * MulOpposite.op τ) • ψ := by
  rw [operadCompAlong_perm_const, operadCompAlong_perm_const, mul_smul]

/-- Composing with fiberwise identities along any bijection `σ : I' ≃ I` induces a bijection on
multimorphism sets. -/
theorem operadCompAlong_equiv_bijective {C : Type u} [SymmetricMulticategory.{v, u} C]
    {I I' : Type} [Finite I] [Finite I'] (σ : I' ≃ I) (Y : I → C) (Z : C) :
    Function.Bijective
      (fun ψ : Multihom Y Z ↦
        operadCompAlong (X := fun i' ↦ Y (σ i')) (σ : I' → I) ψ (fiberId σ Y)) := by
  have heq : (fun ψ : Multihom Y Z ↦
      operadCompAlong (X := fun i' ↦ Y (σ i')) (σ : I' → I) ψ (fiberId σ Y)) =
      reindex (X := Y) (Y := Z) σ :=
    funext fun ψ ↦ operadCompAlong_equiv_id σ ψ
  rw [heq]
  exact SymmetricMulticategory.reindex_bijective σ

end SymmetricAction

section OperadOfSets

/-- Carrier of the operad of sets `Sets`, realized via
`CategoryTheory.instSymmetricMulticategoryType`. -/
abbrev SetsObj : Type (v + 1) :=
  Type v

/-- Unfolding of `SetsObj.{v}` as `Type v`. -/
lemma setsObj_def : SetsObj.{v} = Type v := rfl

/-- Multimorphisms in `SetsObj.{v}` are functions out of the dependent product `∀ i : I, X i`. -/
lemma setsOperad_multihom_eq {I : Type} [Finite I] (X : I → SetsObj.{v}) (Y : SetsObj.{v}) :
    Multihom X Y = ((∀ i : I, X i) → Y) := rfl

/-- The unary identity multimorphism in `SetsObj.{v}` evaluates at `PUnit.unit`. -/
lemma setsOperad_id_apply (X : SetsObj.{v}) (x : PUnit → X) :
    SymmetricMulticategory.id X x = x PUnit.unit := rfl

/-- Under `CategoryTheory.underlyingTypeEquiv`, the unary identity in `SetsObj.{v}` is the
identity function `_root_.id : X → X`. -/
lemma setsOperad_underlying_id (X : SetsObj.{v}) :
    CategoryTheory.underlyingTypeEquiv.{v}.functor.map
      (𝟙 (⟨X⟩ : CategoryTheory.UnderlyingCat SetsObj.{v})) = ↾(_root_.id : X → X) := rfl

/-- Evaluation of simultaneous operadic composition in `SetsObj.{v}`. -/
lemma setsOperad_comp_apply {I : Type} [Finite I] {J : I → Type} [∀ i, Finite (J i)]
    {Y : I → SetsObj.{v}} {Z : SetsObj.{v}} {X : (i : I) → J i → SetsObj.{v}}
    (g : Multihom Y Z) (f : ∀ i, Multihom (X i) (Y i)) (x : (p : Σ i, J i) → X p.1 p.2) :
    SymmetricMulticategory.comp g f x = g (fun i ↦ f i (fun j ↦ x ⟨i, j⟩)) := rfl

/-- Map-indexed operadic composition in `SetsObj.{v}` evaluates fiberwise as
`g (fun i ↦ f i (fun m ↦ x m.1))`. -/
@[simp, grind =]
theorem setsOperad_compAlong {M N : Type} [Finite M] [Finite N] (s : M → N)
    {Z : SetsObj.{v}} {Y : N → SetsObj.{v}} {X : M → SetsObj.{v}}
    (g : Multihom Y Z)
    (f : ∀ i : N, Multihom (fun m : { m : M // s m = i } ↦ X m.1) (Y i))
    (x : ∀ m : M, X m) :
    operadCompAlong s g f x = g (fun i ↦ f i (fun m ↦ x m.1)) := by
  have h1 := congrFun (operadCompAlong_eq_reindex (X := X) s g f) x
  refine h1.trans ?_
  change g (fun i ↦ f i (fun m ↦
    ((fiberSigmaEquiv s).piCongrLeft (fun p ↦ X p.2.1) x) ⟨i, m⟩)) = _
  congr 1
  funext i
  congr 1
  funext m
  rcases m with ⟨m₀, hm₀⟩
  subst hm₀
  exact Equiv.piCongrLeft_apply_apply (fun p ↦ X p.2.1) (fiberSigmaEquiv s) x m₀

end OperadOfSets

section AlgebrasAndCommutativeOperad

/-- An algebra over a symmetric multicategory (operad) `C` is a multifunctor `C → Sets`. -/
abbrev OperadAlgebra.{w, u', v'} (C : Type u') [SymmetricMulticategory.{v', u'} C] :
    Type (max u' v' (w + 1)) :=
  CategoryTheory.Multifunctor C (Type w)

/-- Definitional expansion of `OperadAlgebra C`. -/
lemma operadAlgebra_def (C : Type u₁) [SymmetricMulticategory.{v₁, u₁} C] :
    OperadAlgebra.{v₂, u₁, v₁} C = CategoryTheory.Multifunctor C (Type v₂) := rfl

/-- An `OperadAlgebra` sends each unary identity morphism in `C` to the unary identity on `F.obj X`
in `Type v₂`. -/
theorem operadAlgebra_map_id {C : Type u₁} [SymmetricMulticategory.{v₁, u₁} C]
    (F : OperadAlgebra.{v₂} C) (X : C) (x : PUnit → F.obj X) :
    F.map (SymmetricMulticategory.id X) x = x PUnit.unit := by
  rw [F.map_id]
  rfl

/-- An `OperadAlgebra` sends map-indexed composition in `C` to fiberwise function composition in
`Type v₂`. -/
theorem operadAlgebra_map_compAlong {C : Type u₁} [SymmetricMulticategory.{v₁, u₁} C]
    (F : OperadAlgebra.{v₂} C) {M N : Type} [Finite M] [Finite N] (s : M → N)
    {Z : C} {Y : N → C} {X : M → C} (ψ : Multihom Y Z)
    (φ : ∀ i : N, Multihom (fun m : { m : M // s m = i } ↦ X m.1) (Y i))
    (x : ∀ m : M, F.obj (X m)) :
    F.map (operadCompAlong s ψ φ) x = F.map ψ (fun i ↦ F.map (φ i) (fun m ↦ x m.1)) := by
  rw [multifunctor_map_compAlong]
  exact setsOperad_compAlong s (F.map ψ) (fun i ↦ F.map (φ i)) x

/-- The commutative operad `CategoryTheory.Operad.comm.{v}` having a unique operation in every
finite arity. -/
abbrev commutativeOperad : Operad.{v} :=
  CategoryTheory.Operad.comm.{v}

/-- Definitional expansion of `commutativeOperad`. -/
lemma commutativeOperad_def : commutativeOperad.{v} = CategoryTheory.Operad.comm.{v} := rfl

/-- For every finite index set `I`, `commutativeOperad.{v}.Op I` has a unique operation. -/
@[instance_reducible]
def commutativeOperad_unique (I : Type) [Finite I] :
    Unique (commutativeOperad.{v}.Op I) :=
  Operad.instUniqueCommOp I

/-- The single-object delooping of `commutativeOperad.{v}` has a unique object. -/
@[instance_reducible]
def commutativeOperad_obj_unique :
    Unique (OperadSingleObj commutativeOperad.{v}) :=
  OperadSingleObj.instUnique commutativeOperad.{v}

/-- Every multimorphism type in `OperadSingleObj commutativeOperad.{v}` has a unique element. -/
@[instance_reducible]
def commutativeOperad_multihom_unique {I : Type} [Finite I]
    (X : I → OperadSingleObj commutativeOperad.{v}) (Y : OperadSingleObj commutativeOperad.{v}) :
    Unique (Multihom X Y) :=
  Operad.instUniqueCommOp I

/-- Every finite arity of `commutativeOperad.{v}` contains a unique operation. -/
theorem commutativeOperad_existsUnique (I : Type) [Finite I] :
    ∃! _ : commutativeOperad.{v}.Op I, True := by
  let _ := commutativeOperad_unique.{v} I
  exact ⟨default, trivial, fun θ _ ↦ Unique.uniq _ θ⟩

/-- Every object of `OperadSingleObj commutativeOperad.{v}` equals `OperadSingleObj.star`. -/
theorem commutativeOperad_obj_eq_star (x : OperadSingleObj commutativeOperad.{v}) :
    x = OperadSingleObj.star commutativeOperad.{v} :=
  (commutativeOperad_obj_unique.uniq x).trans (commutativeOperad_obj_unique.uniq _).symm

/-- Every two `I`-ary multimorphisms in `OperadSingleObj commutativeOperad.{v}` coincide. -/
theorem commutativeOperad_multihom_eq {I : Type} [Finite I]
    {X : I → OperadSingleObj commutativeOperad.{v}} {Y : OperadSingleObj commutativeOperad.{v}}
    (θ₁ θ₂ : Multihom X Y) : θ₁ = θ₂ :=
  ((commutativeOperad_multihom_unique X Y).uniq θ₁).trans
    ((commutativeOperad_multihom_unique X Y).uniq θ₂).symm

/-- Equivalence of categories between algebras over the commutative operad in `Type v` and
commutative monoids `CommMonCat.{v}`. -/
noncomputable def commAlgebraEquivCommMonCat :
    Operad.Alg CategoryTheory.Operad.comm.{v} (Type v) ≌ CommMonCat.{v} :=
  Operad.commAlgEquivCommMonCat.{v}

/-- Definitional expansion of `commAlgebraEquivCommMonCat`. -/
lemma commAlgebraEquivCommMonCat_def :
    commAlgebraEquivCommMonCat.{v} = Operad.commAlgEquivCommMonCat.{v} := rfl

/-- Equivalence of categories between `OperadAlgebra`s (multifunctors into `Type v`) on
`OperadSingleObj Operad.comm.{v}` and `CommMonCat.{v}`. -/
noncomputable def commMultifunctorEquivCommMonCat :
    OperadAlgebra.{v} (OperadSingleObj CategoryTheory.Operad.comm.{v}) ≌ CommMonCat.{v} :=
  (Operad.algMultifunctorEquiv CategoryTheory.Operad.comm.{v} (Type v)).symm.trans
    Operad.commAlgEquivCommMonCat.{v}

/-- Definitional expansion of `commMultifunctorEquivCommMonCat`. -/
lemma commMultifunctorEquivCommMonCat_def :
    commMultifunctorEquivCommMonCat.{v} =
      (Operad.algMultifunctorEquiv CategoryTheory.Operad.comm.{v} (Type v)).symm.trans
        Operad.commAlgEquivCommMonCat.{v} := rfl

/-- The identity element of the commutative monoid associated to
`F : OperadAlgebra.{v} (OperadSingleObj commutativeOperad.{v})` is the image of the nullary
operation. -/
lemma commMultifunctorEquivCommMonCat_obj_one
    (F : OperadAlgebra.{v} (OperadSingleObj commutativeOperad.{v})) :
    (1 : commMultifunctorEquivCommMonCat.functor.obj F) =
      F.map (X := fun _ : Fin 0 ↦ OperadSingleObj.star commutativeOperad.{v})
        (Y := OperadSingleObj.star commutativeOperad.{v})
        (PUnit.unit : commutativeOperad.{v}.Op (Fin 0)) Fin.elim0 :=
  rfl

/-- Multiplication in the commutative monoid associated to
`F : OperadAlgebra.{v} (OperadSingleObj commutativeOperad.{v})` is the image of the binary
operation. -/
lemma commMultifunctorEquivCommMonCat_obj_mul
    (F : OperadAlgebra.{v} (OperadSingleObj commutativeOperad.{v}))
    (a b : commMultifunctorEquivCommMonCat.functor.obj F) :
    a * b =
      F.map (X := fun _ : Fin 2 ↦ OperadSingleObj.star commutativeOperad.{v})
        (Y := OperadSingleObj.star commutativeOperad.{v})
        (PUnit.unit : commutativeOperad.{v}.Op (Fin 2)) (fun i : Fin 2 ↦ if i = 0 then a else b) :=
  rfl

/-- Direct verification via `operadCompAlong` along `Equiv.swap (0 : Fin 2) 1` that the binary
operation of `F : OperadAlgebra.{v} (OperadSingleObj commutativeOperad.{v})` is commutative. -/
theorem commMultifunctorEquivCommMonCat_obj_mul_comm
    (F : OperadAlgebra.{v} (OperadSingleObj commutativeOperad.{v}))
    (a b : commMultifunctorEquivCommMonCat.functor.obj F) :
    a * b = b * a := by
  let τ : Equiv.Perm (Fin 2) := Equiv.swap (0 : Fin 2) 1
  let μ₂ : Multihom (fun _ : Fin 2 ↦ OperadSingleObj.star commutativeOperad.{v})
      (OperadSingleObj.star commutativeOperad.{v}) :=
    (PUnit.unit : commutativeOperad.{v}.Op (Fin 2))
  have hswap : operadCompAlong (τ : Fin 2 → Fin 2) μ₂
      (fiberId τ (fun _ : Fin 2 ↦ OperadSingleObj.star commutativeOperad.{v})) = μ₂ := by
    rw [operadCompAlong_equiv_id τ μ₂, OperadSingleObj.multihom_reindex, Operad.comm_reindex]
  have hfun := congrArg (fun θ ↦ F.map θ (fun i : Fin 2 ↦ if i = 0 then a else b)) hswap
  rw [operadAlgebra_map_compAlong] at hfun
  have h01 :
      (fun i : Fin 2 ↦ F.map (fiberId τ (fun _ ↦ OperadSingleObj.star commutativeOperad.{v}) i)
        (fun m ↦ if m.1 = 0 then a else b)) = (fun i : Fin 2 ↦ if i = 0 then b else a) := by
    funext i
    have hconst : fiberId τ (fun _ ↦ OperadSingleObj.star commutativeOperad.{v}) i =
        SymmetricMulticategory.reindex (fiberEquivPUnit τ i)
          (SymmetricMulticategory.id (OperadSingleObj.star commutativeOperad.{v})) := by
      rw [fiberId_def, congrProfile_apply_self]
    rw [hconst, F.map_reindex, F.map_id]
    fin_cases i <;> rfl
  rw [h01] at hfun
  exact hfun.symm

end AlgebrasAndCommutativeOperad

end Papers.arxiv_1307_6894
