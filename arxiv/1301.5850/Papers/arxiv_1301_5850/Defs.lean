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

public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.Hom.BoundedLattice

/-!
# Polyadic Algebras and Set Algebras

Formalizes the foundational algebraic definitions from Section 1 of Tarek Sayed Ahmed,
*Atomic polyadic algebras of infinite dimension are completely representable*
(`arXiv:1301.5850v1`, `completereppolyadic2.tex`).

## Main declarations

- `Papers.arxiv_1301_5850.PolyadicAlgebra`: Halmos polyadic algebra of dimension `α` over a
  `BooleanAlgebra` carrier `A`, equipped with generalized cylindrifications `cyl Γ` (`Γ ⊆ α`)
  and substitutions `sub τ` (`τ : α → α`) satisfying postulates (1)–(10).
- `Papers.arxiv_1301_5850.PolyadicHom`: homomorphisms of polyadic algebras of dimension `α`.
- `Papers.arxiv_1301_5850.setCyl`, `Papers.arxiv_1301_5850.setSub`: concrete set-theoretic
  cylindrifications and substitutions on `Set (α → U)` and generalized Cartesian spaces
  `Set (Σ i : I, α → U i)`.
- `Papers.arxiv_1301_5850.IsRepresentablePolyadicAlgebra` and
  `Papers.arxiv_1301_5850.IsRepresentablePolyadicAlgebra.cyl_empty`: representable polyadic
  algebras (`RPA_α`) as subdirect embeddings into products of full set algebras.

## Source correspondence

- Definition 1.1 (`completereppolyadic2.tex:243-280`): `PolyadicAlgebra`.
- Set algebra operations and `RPA_α ⊆ PA_α` (`completereppolyadic2.tex:282-295`): `setCyl`,
  `setSub`, `genSetCyl`, `genSetSub`, `instPolyadicAlgebraSetFun`,
  `instPolyadicAlgebraGenSet`, `IsRepresentablePolyadicAlgebra`.
-/

public section

namespace Papers.arxiv_1301_5850

/-! ### Polyadic algebras -/

/-- A polyadic algebra of dimension `α` on a Boolean algebra `A`, equipped with unary
generalized cylindrifications `cyl Γ` for `Γ : Set α` and unary substitutions `sub τ` for
`τ : α → α` satisfying the ten polyadic postulates. -/
class PolyadicAlgebra (α : Type*) (A : Type*) [BooleanAlgebra A] where
  /-- Generalized cylindrification $\mathsf{c}_{(\Gamma)}$ along a subset `Γ ⊆ α`. -/
  cyl : Set α → A → A
  /-- Polyadic substitution $\mathsf{s}_{\tau}$ along a transformation `τ : α → α`. -/
  sub : (α → α) → A → A
  /-- Cylindrification preserves the bottom element (`c_(Γ) 0 = 0`). -/
  cyl_bot : ∀ Γ : Set α, cyl Γ ⊥ = ⊥
  /-- Cylindrification is extensive (`x ≤ c_(Γ) x`). -/
  le_cyl : ∀ (Γ : Set α) (x : A), x ≤ cyl Γ x
  /-- Cylindrification satisfies the averaging law `c_(Γ) (x ⊓ c_(Γ) y) = c_(Γ) x ⊓ c_(Γ) y`. -/
  cyl_inf_cyl : ∀ (Γ : Set α) (x y : A), cyl Γ (x ⊓ cyl Γ y) = cyl Γ x ⊓ cyl Γ y
  /-- Iterated cylindrifications merge supports (`c_(Γ) (c_(Δ) x) = c_(Γ ∪ Δ) x`). -/
  cyl_cyl : ∀ (Γ Δ : Set α) (x : A), cyl Γ (cyl Δ x) = cyl (Γ ∪ Δ) x
  /-- Substitution preserves binary joins (`s_τ (x ⊔ y) = s_τ x ⊔ s_τ y`). -/
  sub_sup : ∀ (τ : α → α) (x y : A), sub τ (x ⊔ y) = sub τ x ⊔ sub τ y
  /-- Substitution preserves Boolean complements (`s_τ xᶜ = (s_τ x)ᶜ`). -/
  sub_compl : ∀ (τ : α → α) (x : A), sub τ xᶜ = (sub τ x)ᶜ
  /-- Substitution by the identity map acts as the identity (`s_id x = x`). -/
  sub_id : ∀ x : A, sub id x = x
  /-- Substitution is functorial under composition (`s_(σ ∘ τ) x = s_σ (s_τ x)`). -/
  sub_comp : ∀ (σ τ : α → α) (x : A), sub (σ ∘ τ) x = sub σ (sub τ x)
  /-- Substitutions agreeing outside `Γ` act identically on `c_(Γ) x`. -/
  sub_cyl_of_eqOn_compl :
    ∀ {σ τ : α → α} {Γ : Set α} (x : A), Set.EqOn σ τ Γᶜ → sub σ (cyl Γ x) = sub τ (cyl Γ x)
  /-- Cylindrification commutes with substitution when `τ` is injective on `Δ = τ ⁻¹' Γ`. -/
  cyl_sub_of_injOn :
    ∀ {τ : α → α} {Γ Δ : Set α} (x : A),
      τ ⁻¹' Γ = Δ → Set.InjOn τ Δ → cyl Γ (sub τ x) = sub τ (cyl Δ x)

namespace PolyadicAlgebra

section BasicLaws

variable {α : Type*} {A : Type*} [BooleanAlgebra A] [PolyadicAlgebra α A]

attribute [simp] cyl_bot sub_id

@[simp]
lemma cyl_top (Γ : Set α) : cyl Γ (⊤ : A) = ⊤ :=
  top_unique (le_cyl Γ ⊤)

@[simp]
lemma sub_bot (τ : α → α) : sub τ (⊥ : A) = ⊥ := by
  have hcompl : sub τ (⊥ : A) ⊔ (sub τ (⊥ : A))ᶜ = ⊤ := sup_compl_eq_top
  have htop : sub τ (⊤ : A) = ⊤ := by
    calc
      sub τ (⊤ : A) = sub τ ((⊥ : A) ⊔ ⊥ᶜ) := by simp
      _ = sub τ (⊥ : A) ⊔ (sub τ (⊥ : A))ᶜ := by rw [sub_sup, sub_compl]
      _ = ⊤ := hcompl
  calc
    sub τ (⊥ : A) = (sub τ (⊤ : A))ᶜ := by rw [← sub_compl, compl_top]
    _ = ⊤ᶜ := by rw [htop]
    _ = ⊥ := compl_top

@[simp]
lemma sub_top (τ : α → α) : sub τ (⊤ : A) = ⊤ := by
  rw [← compl_bot, sub_compl, sub_bot, compl_bot]

@[simp]
lemma sub_inf (τ : α → α) (x y : A) : sub τ (x ⊓ y) = sub τ x ⊓ sub τ y := by
  calc
    sub τ (x ⊓ y) = sub τ (xᶜ ⊔ yᶜ)ᶜ := by rw [compl_sup, compl_compl, compl_compl]
    _ = (sub τ xᶜ ⊔ sub τ yᶜ)ᶜ := by rw [sub_compl, sub_sup]
    _ = ((sub τ x)ᶜ ⊔ (sub τ y)ᶜ)ᶜ := by rw [sub_compl, sub_compl]
    _ = sub τ x ⊓ sub τ y := by rw [compl_sup, compl_compl, compl_compl]

@[simp]
lemma sub_sdiff (τ : α → α) (x y : A) : sub τ (x \ y) = sub τ x \ sub τ y := by
  rw [sdiff_eq, sdiff_eq, sub_inf, sub_compl]

/-- Substitution $\mathsf{s}_{\tau}$ bundled as a `BoundedLatticeHom`. -/
def subBoundedLatticeHom (τ : α → α) : BoundedLatticeHom A A where
  toFun := sub τ
  map_sup' := sub_sup τ
  map_inf' := sub_inf τ
  map_top' := sub_top τ
  map_bot' := sub_bot τ

@[simp]
lemma coe_subBoundedLatticeHom (τ : α → α) :
    (subBoundedLatticeHom τ : A → A) = sub τ := by
  rfl

/-- Substitution is monotone with respect to the Boolean order. -/
lemma sub_mono (τ : α → α) : Monotone (sub τ : A → A) := by
  intro x y hxy
  have hsup : x ⊔ y = y := sup_eq_right.mpr hxy
  calc
    sub τ x ≤ sub τ x ⊔ sub τ y := le_sup_left
    _ = sub τ (x ⊔ y) := (sub_sup τ x y).symm
    _ = sub τ y := by rw [hsup]

/-- Fixed points of `cyl Γ` are closed under Boolean complementation. -/
lemma cyl_compl_eq_of_cyl_eq {Γ : Set α} {x : A} (hx : cyl Γ x = x) : cyl Γ xᶜ = xᶜ := by
  apply le_antisymm
  · apply le_compl_iff_disjoint_right.mpr
    rw [disjoint_iff, ← hx, ← cyl_inf_cyl, hx, compl_inf_self, cyl_bot]
  · exact le_cyl Γ xᶜ

/-- Fixed points of `cyl Γ` are closed under binary meets. -/
lemma cyl_inf_eq_of_cyl_eq {Γ : Set α} {x y : A} (hx : cyl Γ x = x) (hy : cyl Γ y = y) :
    cyl Γ (x ⊓ y) = x ⊓ y := by
  calc
    cyl Γ (x ⊓ y) = cyl Γ (x ⊓ cyl Γ y) := by rw [hy]
    _ = cyl Γ x ⊓ cyl Γ y := cyl_inf_cyl Γ x y
    _ = x ⊓ y := by rw [hx, hy]

/-- Generalized cylindrification is idempotent (`c_(Γ) (c_(Γ) x) = c_(Γ) x`). -/
@[simp]
lemma cyl_idem (Γ : Set α) (x : A) : cyl Γ (cyl Γ x) = cyl Γ x := by
  rw [cyl_cyl, Set.union_self]

/-- Generalized cylindrification is monotone. -/
lemma cyl_mono (Γ : Set α) : Monotone (cyl Γ : A → A) := by
  intro x y hxy
  have hc : cyl Γ (cyl Γ y)ᶜ = (cyl Γ y)ᶜ := cyl_compl_eq_of_cyl_eq (cyl_idem Γ y)
  have hdisj : x ⊓ (cyl Γ y)ᶜ = ⊥ :=
    disjoint_iff.mp (disjoint_compl_right.mono_left (hxy.trans (le_cyl Γ y)))
  have h2 : cyl Γ x ⊓ (cyl Γ y)ᶜ = ⊥ := by
    rw [← hc, ← cyl_inf_cyl, hc, hdisj, cyl_bot]
  have hle : cyl Γ x ≤ (cyl Γ y)ᶜᶜ :=
    le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr h2)
  rwa [compl_compl] at hle

/-- Generalized cylindrification distributes over binary joins. -/
@[simp]
lemma cyl_sup (Γ : Set α) (x y : A) : cyl Γ (x ⊔ y) = cyl Γ x ⊔ cyl Γ y := by
  apply le_antisymm
  · have hxy : x ⊔ y ≤ cyl Γ x ⊔ cyl Γ y := sup_le_sup (le_cyl Γ x) (le_cyl Γ y)
    have hdisj : (x ⊔ y) ⊓ (cyl Γ x ⊔ cyl Γ y)ᶜ = ⊥ :=
      disjoint_iff.mp (disjoint_compl_right.mono_left hxy)
    have hcompl_fixed : cyl Γ (cyl Γ x ⊔ cyl Γ y)ᶜ = (cyl Γ x ⊔ cyl Γ y)ᶜ := by
      have hsub : cyl Γ (cyl Γ x ⊔ cyl Γ y)ᶜ ⊓ (cyl Γ x ⊔ cyl Γ y) = ⊥ := by
        rw [inf_sup_left]
        have hx : cyl Γ (cyl Γ x ⊔ cyl Γ y)ᶜ ⊓ cyl Γ x = ⊥ := by
          rw [← cyl_inf_cyl]
          have h0 : (cyl Γ x ⊔ cyl Γ y)ᶜ ⊓ cyl Γ x = ⊥ :=
            disjoint_iff.mp (disjoint_compl_left.mono_right le_sup_left)
          rw [h0, cyl_bot]
        have hy : cyl Γ (cyl Γ x ⊔ cyl Γ y)ᶜ ⊓ cyl Γ y = ⊥ := by
          rw [← cyl_inf_cyl]
          have h0 : (cyl Γ x ⊔ cyl Γ y)ᶜ ⊓ cyl Γ y = ⊥ :=
            disjoint_iff.mp (disjoint_compl_left.mono_right le_sup_right)
          rw [h0, cyl_bot]
        rw [hx, hy, bot_sup_eq]
      exact le_antisymm (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr hsub))
        (le_cyl Γ _)
    have h0 : cyl Γ (x ⊔ y) ⊓ (cyl Γ x ⊔ cyl Γ y)ᶜ = ⊥ := by
      rw [← hcompl_fixed, ← cyl_inf_cyl, hcompl_fixed, hdisj, cyl_bot]
    have hle : cyl Γ (x ⊔ y) ≤ (cyl Γ x ⊔ cyl Γ y)ᶜᶜ :=
      le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr h0)
    rwa [compl_compl] at hle
  · exact sup_le (cyl_mono Γ le_sup_left) (cyl_mono Γ le_sup_right)

/-- Fixed points of `cyl Γ` are closed under binary joins. -/
lemma cyl_sup_eq_of_cyl_eq {Γ : Set α} {x y : A} (hx : cyl Γ x = x) (hy : cyl Γ y = y) :
    cyl Γ (x ⊔ y) = x ⊔ y := by
  rw [cyl_sup, hx, hy]

end BasicLaws

end PolyadicAlgebra

/-! ### Polyadic homomorphisms -/

/-- A homomorphism of polyadic algebras of dimension `α`, preserving Boolean operations,
all generalized cylindrifications, and all substitutions. -/
@[ext]
structure PolyadicHom (α : Type*) (A B : Type*) [BooleanAlgebra A] [BooleanAlgebra B]
    [PolyadicAlgebra α A] [PolyadicAlgebra α B] extends BoundedLatticeHom A B where
  /-- Preservation of Boolean complements. -/
  map_compl' : ∀ x : A, toFun xᶜ = (toFun x)ᶜ
  /-- Preservation of generalized cylindrifications. -/
  map_cyl' : ∀ (Γ : Set α) (x : A), toFun (PolyadicAlgebra.cyl Γ x) =
    PolyadicAlgebra.cyl Γ (toFun x)
  /-- Preservation of substitutions. -/
  map_sub' : ∀ (τ : α → α) (x : A), toFun (PolyadicAlgebra.sub τ x) =
    PolyadicAlgebra.sub τ (toFun x)

namespace PolyadicHom

section HomAPI

variable {α : Type*} {A B C : Type*} [BooleanAlgebra A] [BooleanAlgebra B] [BooleanAlgebra C]
  [PolyadicAlgebra α A] [PolyadicAlgebra α B] [PolyadicAlgebra α C]

instance instFunLike : FunLike (PolyadicHom α A B) A B where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact DFunLike.coe_injective h

@[simp]
lemma coe_toBoundedLatticeHom (f : PolyadicHom α A B) :
    (f.toBoundedLatticeHom : A → B) = f := by
  rfl

@[simp]
lemma map_bot (f : PolyadicHom α A B) : f ⊥ = ⊥ :=
  f.toBoundedLatticeHom.map_bot'

@[simp]
lemma map_top (f : PolyadicHom α A B) : f ⊤ = ⊤ :=
  f.toBoundedLatticeHom.map_top'

@[simp]
lemma map_sup (f : PolyadicHom α A B) (x y : A) : f (x ⊔ y) = f x ⊔ f y :=
  f.toBoundedLatticeHom.map_sup' x y

@[simp]
lemma map_inf (f : PolyadicHom α A B) (x y : A) : f (x ⊓ y) = f x ⊓ f y :=
  f.toBoundedLatticeHom.map_inf' x y

@[simp]
lemma map_compl (f : PolyadicHom α A B) (x : A) : f xᶜ = (f x)ᶜ :=
  f.map_compl' x

@[simp]
lemma map_sdiff (f : PolyadicHom α A B) (x y : A) : f (x \ y) = f x \ f y := by
  rw [sdiff_eq, sdiff_eq, map_inf, map_compl]

@[simp]
lemma map_cyl (f : PolyadicHom α A B) (Γ : Set α) (x : A) :
    f (PolyadicAlgebra.cyl Γ x) = PolyadicAlgebra.cyl Γ (f x) :=
  f.map_cyl' Γ x

@[simp]
lemma map_sub (f : PolyadicHom α A B) (τ : α → α) (x : A) :
    f (PolyadicAlgebra.sub τ x) = PolyadicAlgebra.sub τ (f x) :=
  f.map_sub' τ x

/-- Polyadic homomorphisms are monotone. -/
lemma monotone (f : PolyadicHom α A B) : Monotone f :=
  OrderHomClass.mono f.toBoundedLatticeHom

variable (α A) in
/-- Identity polyadic homomorphism. -/
protected def id : PolyadicHom α A A where
  toBoundedLatticeHom := BoundedLatticeHom.id A
  map_compl' _ := rfl
  map_cyl' _ _ := rfl
  map_sub' _ _ := rfl

@[simp]
lemma id_apply (x : A) : PolyadicHom.id α A x = x := by
  rfl

/-- Composition of polyadic homomorphisms. -/
def comp (g : PolyadicHom α B C) (f : PolyadicHom α A B) : PolyadicHom α A C where
  toBoundedLatticeHom := g.toBoundedLatticeHom.comp f.toBoundedLatticeHom
  map_compl' x := by simp
  map_cyl' Γ x := by simp
  map_sub' τ x := by simp

@[simp]
lemma comp_apply (g : PolyadicHom α B C) (f : PolyadicHom α A B) (x : A) :
    g.comp f x = g (f x) := by
  rfl

end HomAPI

end PolyadicHom

/-! ### Concrete full and generalized polyadic set algebras -/

/-- Concrete generalized cylindrification on `Set (α → U)`:
`setCyl Γ X = {s | ∃ t ∈ X, ∀ j ∉ Γ, t j = s j}`. -/
def setCyl {α U : Type*} (Γ : Set α) (X : Set (α → U)) : Set (α → U) :=
  {s | ∃ t ∈ X, ∀ j, j ∉ Γ → t j = s j}

lemma setCyl_def {α U : Type*} (Γ : Set α) (X : Set (α → U)) :
    setCyl Γ X = {s | ∃ t ∈ X, ∀ j, j ∉ Γ → t j = s j} := by
  rfl

@[simp]
lemma mem_setCyl {α U : Type*} {Γ : Set α} {X : Set (α → U)} {s : α → U} :
    s ∈ setCyl Γ X ↔ ∃ t ∈ X, ∀ j, j ∉ Γ → t j = s j := by
  rfl

/-- Concrete polyadic substitution on `Set (α → U)`:
`setSub τ X = {s | s ∘ τ ∈ X}`. -/
def setSub {α U : Type*} (τ : α → α) (X : Set (α → U)) : Set (α → U) :=
  {s | (s ∘ τ) ∈ X}

lemma setSub_def {α U : Type*} (τ : α → α) (X : Set (α → U)) :
    setSub τ X = {s | (s ∘ τ) ∈ X} := by
  rfl

@[simp]
lemma mem_setSub {α U : Type*} {τ : α → α} {X : Set (α → U)} {s : α → U} :
    s ∈ setSub τ X ↔ (s ∘ τ) ∈ X := by
  rfl

@[simp]
lemma setCyl_empty {α U : Type*} (X : Set (α → U)) : setCyl (∅ : Set α) X = X := by
  ext s
  simp only [mem_setCyl, Set.mem_empty_iff_false, not_false_eq_true, forall_const]
  exact ⟨fun ⟨t, ht, hts⟩ ↦ by rwa [← funext hts], fun hs ↦ ⟨s, hs, fun _ ↦ rfl⟩⟩

/-- The full Boolean set algebra `Set (α → U)` equipped with `setCyl` and `setSub` is a
polyadic algebra of dimension `α`. -/
instance instPolyadicAlgebraSetFun (α U : Type*) : PolyadicAlgebra α (Set (α → U)) where
  cyl := setCyl
  sub := setSub
  cyl_bot Γ := by ext s; simp
  le_cyl Γ X := by
    intro s hs
    exact ⟨s, hs, fun _ _ ↦ rfl⟩
  cyl_inf_cyl Γ X Y := by
    ext s
    constructor
    · rintro ⟨t, ⟨htX, u, huY, hut⟩, hts⟩
      refine ⟨⟨t, htX, hts⟩, u, huY, fun j hj ↦ ?_⟩
      rw [hut j hj, hts j hj]
    · rintro ⟨⟨t, htX, hts⟩, u, huY, hus⟩
      refine ⟨t, ⟨htX, u, huY, fun j hj ↦ ?_⟩, hts⟩
      rw [hus j hj, ← hts j hj]
  cyl_cyl Γ Δ X := by
    ext s
    constructor
    · rintro ⟨t, ⟨u, huX, hut⟩, hts⟩
      refine ⟨u, huX, fun j hj ↦ ?_⟩
      have hjΓ : j ∉ Γ := fun h ↦ hj (Or.inl h)
      have hjΔ : j ∉ Δ := fun h ↦ hj (Or.inr h)
      rw [hut j hjΔ, hts j hjΓ]
    · rintro ⟨u, huX, hus⟩
      classical
      let t : α → U := fun j ↦ if j ∈ Γ then u j else s j
      refine ⟨t, ⟨u, huX, fun j hjΔ ↦ ?_⟩, fun j hjΓ ↦ ?_⟩
      · by_cases hjΓ : j ∈ Γ
        · simp [t, hjΓ]
        · simp [t, hjΓ, hus j (by simp [hjΓ, hjΔ])]
      · simp [t, hjΓ]
  sub_sup τ X Y := by ext s; simp
  sub_compl τ X := by ext s; simp
  sub_id X := by ext s; simp
  sub_comp σ τ X := by ext s; rfl
  sub_cyl_of_eqOn_compl {σ τ Γ} X hστ := by
    ext s
    simp only [mem_setSub, mem_setCyl]
    constructor
    · rintro ⟨t, htX, hts⟩
      refine ⟨t, htX, fun j hj ↦ ?_⟩
      rw [hts j hj]
      exact congrArg s (hστ hj)
    · rintro ⟨t, htX, hts⟩
      refine ⟨t, htX, fun j hj ↦ ?_⟩
      rw [hts j hj]
      exact congrArg s (hστ hj).symm
  cyl_sub_of_injOn {τ Γ Δ} X hpre hinj := by
    subst hpre
    ext s
    simp only [mem_setCyl, mem_setSub]
    constructor
    · rintro ⟨t, htX, hts⟩
      classical
      let u : α → U := fun i ↦ if τ i ∈ Γ then t (τ i) else s (τ i)
      refine ⟨u, ?_, fun i hi ↦ ?_⟩
      · have hu_eq : u = t ∘ τ := by
          ext i
          by_cases hi : τ i ∈ Γ
          · simp [u, hi]
          · simp only [u, hi, ↓reduceIte, Function.comp_apply]
            exact (hts (τ i) hi).symm
        rwa [hu_eq]
      · have hi' : τ i ∉ Γ := hi
        simp [u, hi']
    · rintro ⟨u, huX, hus⟩
      classical
      let t : α → U := fun j ↦
        if h : ∃ i ∈ τ ⁻¹' Γ, τ i = j then u h.choose else s j
      refine ⟨t, ?_, fun j hj ↦ ?_⟩
      · have ht_eq : t ∘ τ = u := by
          ext i
          simp only [Function.comp_apply, t]
          split_ifs with hex
          · have hchoose := hex.choose_spec
            have hi : i ∈ τ ⁻¹' Γ := by
              change τ i ∈ Γ
              rw [← hchoose.2]
              exact hchoose.1
            have hi_eq : hex.choose = i := hinj hchoose.1 hi hchoose.2
            rw [hi_eq]
          · have hi : i ∉ τ ⁻¹' Γ := fun hi ↦ hex ⟨i, hi, rfl⟩
            exact (hus i hi).symm
        rwa [ht_eq]
      · simp only [t]
        split_ifs with hex
        · rcases hex with ⟨i, hi, rfl⟩
          exact False.elim (hj hi)
        · rfl

@[simp]
lemma cyl_setFun_eq {α U : Type*} (Γ : Set α) (X : Set (α → U)) :
    PolyadicAlgebra.cyl Γ X = setCyl Γ X := by
  rfl

@[simp]
lemma sub_setFun_eq {α U : Type*} (τ : α → α) (X : Set (α → U)) :
    PolyadicAlgebra.sub τ X = setSub τ X := by
  rfl

/-- Generalized cylindrification on a disjoint union of Cartesian spaces `Σ i : I, α → U i`
(corresponding to the direct product $\prod_{i \in I} \wp({}^{\alpha} U_i)$). -/
def genSetCyl {I α : Type*} {U : I → Type*} (Γ : Set α)
    (X : Set (Σ i : I, α → U i)) : Set (Σ i : I, α → U i) :=
  {v | ∃ t : α → U v.1, (⟨v.1, t⟩ : Σ i : I, α → U i) ∈ X ∧ ∀ j, j ∉ Γ → t j = v.2 j}

@[simp]
lemma mem_genSetCyl {I α : Type*} {U : I → Type*} {Γ : Set α}
    {X : Set (Σ i : I, α → U i)} {v : Σ i : I, α → U i} :
    v ∈ genSetCyl Γ X ↔
      ∃ t : α → U v.1, (⟨v.1, t⟩ : Σ i : I, α → U i) ∈ X ∧ ∀ j, j ∉ Γ → t j = v.2 j := by
  rfl

/-- Polyadic substitution on a disjoint union of Cartesian spaces `Σ i : I, α → U i`. -/
def genSetSub {I α : Type*} {U : I → Type*} (τ : α → α)
    (X : Set (Σ i : I, α → U i)) : Set (Σ i : I, α → U i) :=
  {v | (⟨v.1, v.2 ∘ τ⟩ : Σ i : I, α → U i) ∈ X}

@[simp]
lemma mem_genSetSub {I α : Type*} {U : I → Type*} {τ : α → α}
    {X : Set (Σ i : I, α → U i)} {v : Σ i : I, α → U i} :
    v ∈ genSetSub τ X ↔ (⟨v.1, v.2 ∘ τ⟩ : Σ i : I, α → U i) ∈ X := by
  rfl

@[simp]
lemma genSetCyl_empty {I α : Type*} {U : I → Type*} (X : Set (Σ i : I, α → U i)) :
    genSetCyl (∅ : Set α) X = X := by
  ext ⟨i, s⟩
  simp only [mem_genSetCyl, Set.mem_empty_iff_false, not_false_eq_true, forall_const]
  exact ⟨fun ⟨t, ht, hts⟩ ↦ by rwa [← funext hts], fun hs ↦ ⟨s, hs, fun _ ↦ rfl⟩⟩

/-- Generalized polyadic set algebras `Set (Σ i : I, α → U i)` form polyadic algebras of
dimension `α`. -/
instance instPolyadicAlgebraGenSet {I : Type*} (α : Type*) (U : I → Type*) :
    PolyadicAlgebra α (Set (Σ i : I, α → U i)) where
  cyl := genSetCyl
  sub := genSetSub
  cyl_bot Γ := by ext ⟨i, s⟩; simp
  le_cyl Γ X := by
    rintro ⟨i, s⟩ hs
    exact ⟨s, hs, fun _ _ ↦ rfl⟩
  cyl_inf_cyl Γ X Y := by
    ext ⟨i, s⟩
    constructor
    · rintro ⟨t, ⟨htX, u, huY, hut⟩, hts⟩
      exact ⟨⟨t, htX, hts⟩, u, huY, fun j hj ↦ (hut j hj).trans (hts j hj)⟩
    · rintro ⟨⟨t, htX, hts⟩, u, huY, hus⟩
      exact ⟨t, ⟨htX, u, huY, fun j hj ↦ (hus j hj).trans (hts j hj).symm⟩, hts⟩
  cyl_cyl Γ Δ X := by
    ext ⟨i, s⟩
    constructor
    · rintro ⟨t, ⟨u, huX, hut⟩, hts⟩
      refine ⟨u, huX, fun j hj ↦ ?_⟩
      exact (hut j (fun h ↦ hj (Or.inr h))).trans (hts j (fun h ↦ hj (Or.inl h)))
    · rintro ⟨u, huX, hus⟩
      classical
      let t : α → U i := fun j ↦ if j ∈ Γ then u j else s j
      refine ⟨t, ⟨u, huX, fun j hjΔ ↦ ?_⟩, fun j hjΓ ↦ ?_⟩
      · by_cases hjΓ : j ∈ Γ
        · simp [t, hjΓ]
        · simp [t, hjΓ, hus j (by simp [hjΓ, hjΔ])]
      · simp [t, hjΓ]
  sub_sup τ X Y := by ext ⟨i, s⟩; simp
  sub_compl τ X := by ext ⟨i, s⟩; simp
  sub_id X := by ext ⟨i, s⟩; simp
  sub_comp σ τ X := by ext ⟨i, s⟩; rfl
  sub_cyl_of_eqOn_compl {σ τ Γ} X hστ := by
    ext ⟨i, s⟩
    simp only [mem_genSetSub, mem_genSetCyl]
    constructor
    · rintro ⟨t, htX, hts⟩
      exact ⟨t, htX, fun j hj ↦ (hts j hj).trans (congrArg s (hστ hj))⟩
    · rintro ⟨t, htX, hts⟩
      exact ⟨t, htX, fun j hj ↦ (hts j hj).trans (congrArg s (hστ hj).symm)⟩
  cyl_sub_of_injOn {τ Γ Δ} X hpre hinj := by
    subst hpre
    ext ⟨k, s⟩
    simp only [mem_genSetCyl, mem_genSetSub]
    constructor
    · rintro ⟨t, htX, hts⟩
      classical
      let u : α → U k := fun i ↦ if τ i ∈ Γ then t (τ i) else s (τ i)
      refine ⟨u, ?_, fun i hi ↦ ?_⟩
      · have hu_eq : u = t ∘ τ := by
          ext i
          by_cases hi : τ i ∈ Γ
          · simp [u, hi]
          · simp only [u, hi, ↓reduceIte, Function.comp_apply]
            exact (hts (τ i) hi).symm
        rwa [hu_eq]
      · have hi' : τ i ∉ Γ := hi
        simp [u, hi']
    · rintro ⟨u, huX, hus⟩
      classical
      let t : α → U k := fun j ↦
        if h : ∃ i ∈ τ ⁻¹' Γ, τ i = j then u h.choose else s j
      refine ⟨t, ?_, fun j hj ↦ ?_⟩
      · have ht_eq : t ∘ τ = u := by
          ext i
          simp only [Function.comp_apply, t]
          split_ifs with hex
          · have hchoose := hex.choose_spec
            have hi : i ∈ τ ⁻¹' Γ := by
              change τ i ∈ Γ
              rw [← hchoose.2]
              exact hchoose.1
            have hi_eq : hex.choose = i := hinj hchoose.1 hi hchoose.2
            rw [hi_eq]
          · have hi : i ∉ τ ⁻¹' Γ := fun hi ↦ hex ⟨i, hi, rfl⟩
            exact (hus i hi).symm
        rwa [ht_eq]
      · simp only [t]
        split_ifs with hex
        · rcases hex with ⟨i, hi, rfl⟩
          exact False.elim (hj hi)
        · rfl

@[simp]
lemma cyl_genSet_eq {I α : Type*} {U : I → Type*} (Γ : Set α)
    (X : Set (Σ i : I, α → U i)) :
    PolyadicAlgebra.cyl Γ X = genSetCyl Γ X := by
  rfl

@[simp]
lemma sub_genSet_eq {I α : Type*} {U : I → Type*} (τ : α → α)
    (X : Set (Σ i : I, α → U i)) :
    PolyadicAlgebra.sub τ X = genSetSub τ X := by
  rfl

/-- Projection from a generalized polyadic set algebra `Set (Σ i : I, α → U i)` onto its `i`-th
full Cartesian factor `Set (α → U i)`. -/
def genSetProj {I α : Type*} {U : I → Type*} (i : I) :
    PolyadicHom α (Set (Σ k : I, α → U k)) (Set (α → U i)) where
  toFun X := {s | (⟨i, s⟩ : Σ k : I, α → U k) ∈ X}
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl
  map_compl' _ := rfl
  map_cyl' _ _ := rfl
  map_sub' _ _ := rfl

@[simp]
lemma mem_genSetProj {I α : Type*} {U : I → Type*} {i : I}
    {X : Set (Σ k : I, α → U k)} {s : α → U i} :
    s ∈ genSetProj i X ↔ (⟨i, s⟩ : Σ k : I, α → U k) ∈ X := by
  rfl

/-- Equivalence identifying a single full set algebra `Set (α → U)` with a one-fiber generalized
set algebra over `PUnit`. -/
def singleToGenSetHom (α U : Type*) :
    PolyadicHom α (Set (α → U)) (Set (Σ _ : PUnit.{1}, α → U)) where
  toFun X := {v | v.2 ∈ X}
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl
  map_compl' _ := rfl
  map_cyl' _ _ := rfl
  map_sub' _ _ := rfl

@[simp]
lemma mem_singleToGenSetHom {α U : Type*} {X : Set (α → U)} {v : Σ _ : PUnit.{1}, α → U} :
    v ∈ singleToGenSetHom α U X ↔ v.2 ∈ X := by
  rfl

/-- A polyadic algebra `A` of dimension `α` is representable (`A ∈ RPA_α`) if it embeds via an
injective polyadic homomorphism into a product of full polyadic set algebras
`Set (Σ i : I, α → U i)`. -/
def IsRepresentablePolyadicAlgebra.{w} (α : Type*) (A : Type*)
    [BooleanAlgebra A] [PolyadicAlgebra α A] : Prop :=
  ∃ (I : Type w) (U : I → Type w) (f : PolyadicHom α A (Set (Σ i : I, α → U i))),
    Function.Injective f

theorem isRepresentablePolyadicAlgebra_iff.{w} (α : Type*) (A : Type*)
    [BooleanAlgebra A] [PolyadicAlgebra α A] :
    IsRepresentablePolyadicAlgebra.{w} α A ↔
      ∃ (I : Type w) (U : I → Type w) (f : PolyadicHom α A (Set (Σ i : I, α → U i))),
        Function.Injective f := by
  rfl

/-- Every representable polyadic algebra satisfies the normalized empty-cylindrification law
`cyl ∅ x = x`. -/
theorem IsRepresentablePolyadicAlgebra.cyl_empty.{w} {α A : Type*}
    [BooleanAlgebra A] [PolyadicAlgebra α A]
    (hrep : IsRepresentablePolyadicAlgebra.{w} α A) (x : A) :
    PolyadicAlgebra.cyl (∅ : Set α) x = x := by
  rcases hrep with ⟨I, U, f, hfinj⟩
  apply hfinj
  rw [f.map_cyl, PolyadicAlgebra.cyl]
  exact genSetCyl_empty (f x)

end Papers.arxiv_1301_5850
