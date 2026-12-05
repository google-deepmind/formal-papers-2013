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

public import Mathlib.Data.Fintype.EquivFin
public import Papers.arxiv_1301_5850.Representations

/-!
# Counterexample to Complete Representability of Infinite-Dimensional Atomic Polyadic Algebras

Constructs an explicit, elementary, `0`-`sorry` polyadic set algebra `BoundedRangePA α` of any
infinite dimension `α` that is nontrivial, simple, representable, normalized (`cyl ∅ x = x`), and
atomic, yet admits **no** complete (or atomic) representation into any full or generalized polyadic
set algebra. This formally refutes the main claim of Section 1 (`completereppolyadic2.tex:380-382`)
as well as the algebraic omitting-types claim `OTT` (`completereppolyadic2.tex:608-618`) under
standard Lean axioms only.

## Mathematical idea

Let `α` be an infinite dimension index type and consider subsets of `${}^\alpha \mathbb{N}$`. For
each threshold `N : ℕ`, let `IsBoundedRangeSet α N X` say that membership of `s : α → ℕ` in `X`
depends only on the truncated sequence `i ↦ min (s i) N`. Because `min (min x N') N = min x N` for
`N ≤ N'`, these subsets form an increasing chain of polyadic subalgebras of `Set (α → ℕ)` whose
directed union `BoundedRangePA α` is a polyadic subalgebra of `Set (α → ℕ)`:

1. **Atomicity**: Every nonempty `X ∈ BoundedRangePA α` at level `N` contains the truncated
   bounded sequence `q i = min (s₀ i) N ≤ N`, whose singleton `{q}` belongs to level `N + 1` and is
   therefore an atom of `BoundedRangePA α`. Conversely, every atom of `BoundedRangePA α` is `{q}`
   for some bounded sequence `q : α → ℕ`.
2. **No complete representation**: In any complete (hence atomic) polyadic homomorphism
   `f : BoundedRangePA α → Set (α → U)` on a nonempty base `U`, the coordinate predicates
   `coordEq i₀ n = {s | s i₀ = n}` satisfy `cyl univ (coordEq i₀ n) = ⊤`, so `f (coordEq i₀ n)` is
   nonempty for every `n : ℕ`. Choosing `w_n ∈ f (coordEq i₀ n)` and assembling `t : α → U` along
   an injection `ι : ℕ ↪ α` so that `t (ι n) = w_n i₀` forces `t ∈ f (coordEq (ι n) n)` for all
   `n : ℕ`, whereas every atom `{q}` of `BoundedRangePA α` is disjoint from
   `coordEq (ι (N + 1)) (N + 1)` once `q` is bounded by `N`.

## Main declarations

- `Papers.arxiv_1301_5850.BoundedRangePA`: the bounded-range polyadic subalgebra of
  `Set (α → ℕ)`.
- `Papers.arxiv_1301_5850.BoundedRangePA.instIsAtomic`: proof that `BoundedRangePA α` is atomic.
- `Papers.arxiv_1301_5850.not_hasCompleteRepresentation_boundedRangePA`: disproof of complete
  representability for `BoundedRangePA α` whenever `[Infinite α]`.
- `Papers.arxiv_1301_5850.theorem_1_5_hypotheses_nonvacuous`: public joint non-vacuity witness
  for all standing and local hypotheses of Theorem 1.5 (`completereppolyadic2.tex:380-382`).
- `Papers.arxiv_1301_5850.not_theorem_1_5`: public refutation of Theorem 1.5 under all standing
  and local hypotheses (`completereppolyadic2.tex:380-382`).
- `Papers.arxiv_1301_5850.not_omitting_types_theorem`: public refutation of `OTT` and its
  substitution-invariant variant (`completereppolyadic2.tex:608-618`).

## Source correspondence

- Theorem 1.5 (`completereppolyadic2.tex:380-382`): refuted by `not_theorem_1_5`,
  `exists_atomic_not_completelyRepresentable_of_omega0_le`, and
  `not_hasCompleteRepresentation_boundedRangePA` (non-vacuity:
  `theorem_1_5_hypotheses_nonvacuous`).
- Statement `OTT` (`completereppolyadic2.tex:608-618`): refuted by `not_omitting_types_theorem`.
-/

public section

namespace Papers.arxiv_1301_5850

open Cardinal Ordinal

/-! ### Bounded-range polyadic subalgebra of `Set (α → ℕ)` -/

/-- A subset `X ⊆ (α → ℕ)` is `N`-bounded-range invariant if membership of `s` in `X` depends only
on the truncated values `i ↦ min (s i) N`. -/
def IsBoundedRangeSet (α : Type*) (N : ℕ) (X : Set (α → ℕ)) : Prop :=
  ∀ ⦃s t : α → ℕ⦄, (∀ i : α, min (s i) N = min (t i) N) → (s ∈ X ↔ t ∈ X)

section ClosureLemmas

variable {α : Type*}

private lemma isBoundedRangeSet_mono {M N : ℕ} (hMN : M ≤ N) {X : Set (α → ℕ)}
    (hX : IsBoundedRangeSet α M X) : IsBoundedRangeSet α N X := by
  intro s t hst
  apply hX
  intro i
  have h1 : min (min (s i) N) M = min (s i) M := by
    rw [min_assoc, min_eq_right hMN]
  have h2 : min (min (t i) N) M = min (t i) M := by
    rw [min_assoc, min_eq_right hMN]
  rw [← h1, ← h2, hst i]

private lemma isBoundedRangeSet_empty : IsBoundedRangeSet α 0 ∅ := by
  intro _ _ _
  rfl

private lemma isBoundedRangeSet_univ : IsBoundedRangeSet α 0 Set.univ := by
  intro _ _ _
  rfl

private lemma isBoundedRangeSet_compl {N : ℕ} {X : Set (α → ℕ)}
    (hX : IsBoundedRangeSet α N X) : IsBoundedRangeSet α N Xᶜ := by
  intro s t hst
  exact not_congr (hX hst)

private lemma isBoundedRangeSet_union {N₁ N₂ : ℕ} {X Y : Set (α → ℕ)}
    (hX : IsBoundedRangeSet α N₁ X) (hY : IsBoundedRangeSet α N₂ Y) :
    IsBoundedRangeSet α (max N₁ N₂) (X ∪ Y) := by
  have hX' := isBoundedRangeSet_mono (le_max_left N₁ N₂) hX
  have hY' := isBoundedRangeSet_mono (le_max_right N₁ N₂) hY
  intro s t hst
  exact or_congr (hX' hst) (hY' hst)

private lemma isBoundedRangeSet_inter {N₁ N₂ : ℕ} {X Y : Set (α → ℕ)}
    (hX : IsBoundedRangeSet α N₁ X) (hY : IsBoundedRangeSet α N₂ Y) :
    IsBoundedRangeSet α (max N₁ N₂) (X ∩ Y) := by
  have hX' := isBoundedRangeSet_mono (le_max_left N₁ N₂) hX
  have hY' := isBoundedRangeSet_mono (le_max_right N₁ N₂) hY
  intro s t hst
  exact and_congr (hX' hst) (hY' hst)

private lemma isBoundedRangeSet_setCyl {N : ℕ} (Γ : Set α) {X : Set (α → ℕ)}
    (hX : IsBoundedRangeSet α N X) : IsBoundedRangeSet α N (setCyl Γ X) := by
  intro s t hst
  simp only [mem_setCyl]
  constructor
  · rintro ⟨s', hs'X, hs's⟩
    classical
    let t' : α → ℕ := fun j ↦ if j ∈ Γ then s' j else t j
    have hmin : ∀ j : α, min (s' j) N = min (t' j) N := by
      intro j
      by_cases hj : j ∈ Γ
      · simp [t', hj]
      · simp only [t', hj, ↓reduceIte]
        rw [hs's j hj, hst j]
    exact ⟨t', (hX hmin).mp hs'X, fun j hj ↦ by simp [t', hj]⟩
  · rintro ⟨t', ht'X, ht't⟩
    classical
    let s' : α → ℕ := fun j ↦ if j ∈ Γ then t' j else s j
    have hmin : ∀ j : α, min (t' j) N = min (s' j) N := by
      intro j
      by_cases hj : j ∈ Γ
      · simp [s', hj]
      · simp only [s', hj, ↓reduceIte]
        rw [ht't j hj, (hst j).symm]
    exact ⟨s', (hX hmin).mp ht'X, fun j hj ↦ by simp [s', hj]⟩

private lemma isBoundedRangeSet_setSub {N : ℕ} (τ : α → α) {X : Set (α → ℕ)}
    (hX : IsBoundedRangeSet α N X) : IsBoundedRangeSet α N (setSub τ X) := by
  intro s t hst
  simp only [mem_setSub]
  exact hX (fun i ↦ hst (τ i))

end ClosureLemmas

/-- The polyadic subalgebra of `Set (α → ℕ)` consisting of all sets invariant under coordinatewise
truncation at some finite level `N : ℕ`. -/
@[ext]
structure BoundedRangePA (α : Type*) where
  /-- Underlying subset of `α → ℕ`. -/
  carrier : Set (α → ℕ)
  /-- Existence of a finite truncation threshold `N : ℕ` preserving membership in `carrier`. -/
  isBounded : ∃ N : ℕ, IsBoundedRangeSet α N carrier

namespace BoundedRangePA

variable {α : Type*}

instance instBooleanAlgebra : BooleanAlgebra (BoundedRangePA α) where
  sup x y := ⟨x.carrier ∪ y.carrier, by
    rcases x.isBounded with ⟨N₁, h₁⟩
    rcases y.isBounded with ⟨N₂, h₂⟩
    exact ⟨max N₁ N₂, isBoundedRangeSet_union h₁ h₂⟩⟩
  le x y := x.carrier ⊆ y.carrier
  lt x y := x.carrier ⊆ y.carrier ∧ ¬ y.carrier ⊆ x.carrier
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ h1 h2 := BoundedRangePA.ext (Set.Subset.antisymm h1 h2)
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ := Set.union_subset
  inf x y := ⟨x.carrier ∩ y.carrier, by
    rcases x.isBounded with ⟨N₁, h₁⟩
    rcases y.isBounded with ⟨N₂, h₂⟩
    exact ⟨max N₁ N₂, isBoundedRangeSet_inter h₁ h₂⟩⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  le_sup_inf _ _ _ := le_sup_inf
  top := ⟨Set.univ, by exact ⟨0, isBoundedRangeSet_univ⟩⟩
  le_top _ := Set.subset_univ _
  bot := ⟨∅, by exact ⟨0, isBoundedRangeSet_empty⟩⟩
  bot_le _ := Set.empty_subset _
  compl x := ⟨x.carrierᶜ, by
    rcases x.isBounded with ⟨N, h⟩
    exact ⟨N, isBoundedRangeSet_compl h⟩⟩
  sdiff x y := ⟨x.carrier \ y.carrier, by
    rcases x.isBounded with ⟨N₁, h₁⟩
    rcases y.isBounded with ⟨N₂, h₂⟩
    exact ⟨max N₁ N₂, isBoundedRangeSet_inter h₁ (isBoundedRangeSet_compl h₂)⟩⟩
  himp x y := ⟨x.carrierᶜ ∪ y.carrier, by
    rcases x.isBounded with ⟨N₁, h₁⟩
    rcases y.isBounded with ⟨N₂, h₂⟩
    exact ⟨max N₁ N₂, isBoundedRangeSet_union (isBoundedRangeSet_compl h₁) h₂⟩⟩
  inf_compl_le_bot x := by
    change x.carrier ∩ x.carrierᶜ ⊆ ∅
    simp
  top_le_sup_compl x := by
    change Set.univ ⊆ x.carrier ∪ x.carrierᶜ
    simp
  sdiff_eq _ _ := BoundedRangePA.ext rfl
  himp_eq x y := BoundedRangePA.ext (Set.union_comm x.carrierᶜ y.carrier)

@[simp] lemma carrier_bot : (⊥ : BoundedRangePA α).carrier = ∅ := by rfl
@[simp] lemma carrier_top : (⊤ : BoundedRangePA α).carrier = Set.univ := by rfl
@[simp] lemma carrier_sup (x y : BoundedRangePA α) :
    (x ⊔ y).carrier = x.carrier ∪ y.carrier := by rfl
@[simp] lemma carrier_inf (x y : BoundedRangePA α) :
    (x ⊓ y).carrier = x.carrier ∩ y.carrier := by rfl
@[simp] lemma carrier_compl (x : BoundedRangePA α) : xᶜ.carrier = x.carrierᶜ := by rfl
@[simp] lemma carrier_le_carrier {x y : BoundedRangePA α} :
    x.carrier ⊆ y.carrier ↔ x ≤ y := by rfl

instance instNontrivial : Nontrivial (BoundedRangePA α) :=
  ⟨⟨⊥, ⊤, fun h ↦ by
    have hmem : (fun _ : α ↦ (0 : ℕ)) ∈ (⊤ : BoundedRangePA α).carrier := trivial
    rw [← h] at hmem
    exact Set.notMem_empty _ hmem⟩⟩

/-- `BoundedRangePA α` inherits a canonical `PolyadicAlgebra α` structure from `Set (α → ℕ)`. -/
instance instPolyadicAlgebra : PolyadicAlgebra α (BoundedRangePA α) where
  cyl Γ x := ⟨setCyl Γ x.carrier, by
    rcases x.isBounded with ⟨N, h⟩
    exact ⟨N, isBoundedRangeSet_setCyl Γ h⟩⟩
  sub τ x := ⟨setSub τ x.carrier, by
    rcases x.isBounded with ⟨N, h⟩
    exact ⟨N, isBoundedRangeSet_setSub τ h⟩⟩
  cyl_bot Γ := BoundedRangePA.ext (by ext s; simp)
  le_cyl Γ x := PolyadicAlgebra.le_cyl (α := α) (A := Set (α → ℕ)) Γ x.carrier
  cyl_inf_cyl Γ x y := BoundedRangePA.ext (by
    simpa using PolyadicAlgebra.cyl_inf_cyl (α := α) (A := Set (α → ℕ)) Γ x.carrier y.carrier)
  cyl_cyl Γ Δ x := BoundedRangePA.ext (by
    simpa using PolyadicAlgebra.cyl_cyl (α := α) (A := Set (α → ℕ)) Γ Δ x.carrier)
  sub_sup τ x y := BoundedRangePA.ext (by
    simpa using PolyadicAlgebra.sub_sup (α := α) (A := Set (α → ℕ)) τ x.carrier y.carrier)
  sub_compl τ x := BoundedRangePA.ext (by
    simpa using PolyadicAlgebra.sub_compl (α := α) (A := Set (α → ℕ)) τ x.carrier)
  sub_id x := BoundedRangePA.ext (by ext s; simp)
  sub_comp σ τ x := BoundedRangePA.ext (by
    simpa using PolyadicAlgebra.sub_comp (α := α) (A := Set (α → ℕ)) σ τ x.carrier)
  sub_cyl_of_eqOn_compl x hστ := BoundedRangePA.ext (by
    simpa using PolyadicAlgebra.sub_cyl_of_eqOn_compl (α := α) (A := Set (α → ℕ)) x.carrier hστ)
  cyl_sub_of_injOn x hpre hinj := BoundedRangePA.ext (by
    simpa using PolyadicAlgebra.cyl_sub_of_injOn (α := α) (A := Set (α → ℕ)) x.carrier hpre hinj)

@[simp]
lemma carrier_cyl (Γ : Set α) (x : BoundedRangePA α) :
    (PolyadicAlgebra.cyl Γ x).carrier = setCyl Γ x.carrier := by rfl

@[simp]
lemma carrier_sub (τ : α → α) (x : BoundedRangePA α) :
    (PolyadicAlgebra.sub τ x).carrier = setSub τ x.carrier := by rfl

/-- `BoundedRangePA α` satisfies HMT2's normalized empty-cylindrification postulate
`cyl ∅ x = x`. -/
@[simp]
theorem cyl_empty (x : BoundedRangePA α) : PolyadicAlgebra.cyl (∅ : Set α) x = x := by
  apply BoundedRangePA.ext
  rw [carrier_cyl, setCyl_empty]

/-- Canonical injective polyadic homomorphism embedding `BoundedRangePA α` into the full polyadic
set algebra `Set (α → ℕ)`. -/
def inclusionHom (α : Type*) : PolyadicHom α (BoundedRangePA α) (Set (α → ℕ)) where
  toFun x := x.carrier
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl
  map_compl' _ := rfl
  map_cyl' Γ x := by simp
  map_sub' τ x := by simp

lemma inclusionHom_injective (α : Type*) : Function.Injective (inclusionHom α) :=
  fun _ _ h ↦ BoundedRangePA.ext h

/-- `BoundedRangePA α` is a representable polyadic algebra (`BoundedRangePA α ∈ RPA_α`) at every
universe level `w`. -/
theorem isRepresentable.{w} (α : Type*) :
    IsRepresentablePolyadicAlgebra.{w} α (BoundedRangePA α) := by
  let I : Type w := PUnit.{w + 1}
  let U : I → Type w := fun _ ↦ ULift.{w} ℕ
  let f : PolyadicHom α (BoundedRangePA α) (Set (Σ i : I, α → U i)) :=
    { toFun := fun x ↦ {v | (fun j ↦ (v.2 j).down) ∈ x.carrier}
      map_sup' := fun _ _ ↦ rfl
      map_inf' := fun _ _ ↦ rfl
      map_top' := rfl
      map_bot' := rfl
      map_compl' := fun _ ↦ rfl
      map_cyl' := fun Γ x ↦ by
        ext ⟨_, s⟩
        simp only [cyl_genSet_eq, mem_genSetCyl, carrier_cyl, mem_setCyl, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨t, htx, hts⟩
          exact ⟨fun j ↦ ULift.up (t j), htx, fun j hj ↦ ULift.ext (hts j hj)⟩
        · rintro ⟨t, htx, hts⟩
          exact ⟨fun j ↦ (t j).down, htx, fun j hj ↦ congrArg ULift.down (hts j hj)⟩
      map_sub' := fun τ x ↦ by
        ext ⟨_, s⟩
        simp only [sub_genSet_eq, mem_genSetSub, Set.mem_ofPred_eq, carrier_sub, mem_setSub]
        rfl }
  rw [isRepresentablePolyadicAlgebra_iff]
  refine ⟨I, U, f, fun x y hxy ↦ BoundedRangePA.ext ?_⟩
  ext s
  exact eq_iff_iff.mp
    (congrArg ((⟨PUnit.unit, fun j ↦ ULift.up (s j)⟩ : Σ i : I, α → U i) ∈ ·) hxy)

/-- `BoundedRangePA α` is simple: `cyl Set.univ x = ⊤` for every nonzero `x`. -/
theorem cyl_univ_of_ne_bot {x : BoundedRangePA α} (hx : x ≠ ⊥) :
    PolyadicAlgebra.cyl (Set.univ : Set α) x = ⊤ := by
  have hxne : x.carrier.Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h ↦ hx (BoundedRangePA.ext h)
  rcases hxne with ⟨t, ht⟩
  apply BoundedRangePA.ext
  ext s
  simp only [carrier_cyl, mem_setCyl, Set.mem_univ, not_true_eq_false, IsEmpty.forall_iff,
    implies_true, and_true, carrier_top, iff_true]
  exact ⟨t, ht⟩

/-! ### Atoms and atomicity of `BoundedRangePA α` -/

/-- Singleton `{q}` of a uniformly bounded sequence `q : α → ℕ` as an element of
`BoundedRangePA α`. -/
def boundedSingleton (q : α → ℕ) (hq : ∃ N : ℕ, ∀ i : α, q i ≤ N) : BoundedRangePA α :=
  ⟨{q}, by
    rcases hq with ⟨N, hN⟩
    refine ⟨N + 1, fun s t hst ↦ ?_⟩
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hsq
      subst s
      ext i
      have hbi : q i ≤ N := hN i
      have hqi : min (q i) (N + 1) = q i := min_eq_left (by omega)
      have hti : min (t i) (N + 1) = q i := hst i ▸ hqi
      omega
    · intro htq
      subst t
      ext i
      have hbi : q i ≤ N := hN i
      have hqi : min (q i) (N + 1) = q i := min_eq_left (by omega)
      have hsi : min (s i) (N + 1) = q i := (hst i).trans hqi
      omega⟩

@[simp]
lemma carrier_boundedSingleton (q : α → ℕ) (hq : ∃ N : ℕ, ∀ i : α, q i ≤ N) :
    (boundedSingleton q hq).carrier = {q} := by rfl

/-- Every `boundedSingleton q hq` is an atom of `BoundedRangePA α`. -/
theorem isAtom_boundedSingleton (q : α → ℕ) (hq : ∃ N : ℕ, ∀ i : α, q i ≤ N) :
    IsAtom (boundedSingleton q hq) := by
  refine ⟨fun h ↦ Set.singleton_ne_empty q (by simpa using congrArg carrier h), fun b hbq ↦ ?_⟩
  apply BoundedRangePA.ext
  ext s
  simp only [carrier_bot, Set.mem_empty_iff_false, iff_false]
  intro hsb
  have hsub : b.carrier ⊆ {q} := by
    rw [← carrier_boundedSingleton q hq, carrier_le_carrier]
    exact hbq.le
  have hsq : s = q := hsub hsb
  subst s
  exact hbq.not_ge (by
    rw [← carrier_le_carrier, carrier_boundedSingleton]
    exact Set.singleton_subset_iff.mpr hsb)

/-- Every nonzero element of `BoundedRangePA α` lies above `boundedSingleton q hq` for a bounded
sequence `q : α → ℕ`. -/
theorem exists_boundedSingleton_le_of_ne_bot {x : BoundedRangePA α} (hx : x ≠ ⊥) :
    ∃ (q : α → ℕ) (hq : ∃ N : ℕ, ∀ i : α, q i ≤ N), boundedSingleton q hq ≤ x := by
  have hxne : x.carrier.Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h ↦ hx (BoundedRangePA.ext h)
  rcases hxne with ⟨s₀, hs₀⟩
  rcases x.isBounded with ⟨N, hN⟩
  let q : α → ℕ := fun i ↦ min (s₀ i) N
  have hq : ∃ M : ℕ, ∀ i : α, q i ≤ M := ⟨N, fun i ↦ min_le_right (s₀ i) N⟩
  have hqx : q ∈ x.carrier := by
    apply (hN (s := s₀) (t := q) _).mp hs₀
    intro i
    simp [q]
  refine ⟨q, hq, ?_⟩
  rw [← carrier_le_carrier, carrier_boundedSingleton, Set.singleton_subset_iff]
  exact hqx

/-- `BoundedRangePA α` is an atomic Boolean algebra. -/
instance instIsAtomic (α : Type*) : IsAtomic (BoundedRangePA α) where
  eq_bot_or_exists_atom_le x := by
    by_cases hx : x = ⊥
    · left; exact hx
    · right
      rcases exists_boundedSingleton_le_of_ne_bot hx with ⟨q, hq, hle⟩
      exact ⟨boundedSingleton q hq, isAtom_boundedSingleton q hq, hle⟩

/-- Complete classification of atoms in `BoundedRangePA α`: an element is an atom if and only if
it equals `boundedSingleton q hq` for some uniformly bounded sequence `q : α → ℕ`. -/
theorem isAtom_iff_exists_boundedSingleton {x : BoundedRangePA α} :
    IsAtom x ↔ ∃ (q : α → ℕ) (hq : ∃ N : ℕ, ∀ i : α, q i ≤ N), x = boundedSingleton q hq := by
  constructor
  · intro hx
    rcases exists_boundedSingleton_le_of_ne_bot hx.ne_bot with ⟨q, hq, hle⟩
    have hne : boundedSingleton q hq ≠ ⊥ := (isAtom_boundedSingleton q hq).ne_bot
    exact ⟨q, hq, ((hx.le_iff_eq hne).mp hle).symm⟩
  · rintro ⟨q, hq, rfl⟩
    exact isAtom_boundedSingleton q hq

/-! ### Coordinate value predicates -/

/-- Element `{s : α → ℕ | s i = n}` of `BoundedRangePA α` asserting that coordinate `i` takes
value `n`. -/
def coordEq (i : α) (n : ℕ) : BoundedRangePA α :=
  ⟨{s : α → ℕ | s i = n}, ⟨n + 1, fun s t hst ↦ by
    simp only [Set.mem_ofPred_eq]
    have h := hst i
    omega⟩⟩

@[simp]
lemma mem_coordEq {i : α} {n : ℕ} {s : α → ℕ} :
    s ∈ (coordEq i n).carrier ↔ s i = n := by rfl

lemma coordEq_ne_bot (i : α) (n : ℕ) : coordEq i n ≠ ⊥ := by
  intro h
  have hmem : (fun _ : α ↦ n) ∈ (coordEq i n).carrier := by simp
  rw [h] at hmem
  simp at hmem

@[simp]
lemma cyl_compl_singleton_coordEq (i : α) (n : ℕ) :
    PolyadicAlgebra.cyl ({i} : Set α)ᶜ (coordEq i n) = coordEq i n := by
  apply BoundedRangePA.ext
  ext s
  rw [carrier_cyl, mem_setCyl, mem_coordEq]
  constructor
  · rintro ⟨t, hti, hts⟩
    have hti' : t i = n := hti
    have htsi : t i = s i := hts i (by simp)
    exact htsi.symm.trans hti'
  · intro hs
    exact ⟨s, hs, fun _ _ ↦ rfl⟩

@[simp]
lemma sub_coordEq (τ : α → α) (i : α) (n : ℕ) :
    PolyadicAlgebra.sub τ (coordEq i n) = coordEq (τ i) n := by
  apply BoundedRangePA.ext
  ext s
  simp

lemma boundedSingleton_inf_coordEq_eq_bot {q : α → ℕ} (hq : ∃ N : ℕ, ∀ i : α, q i ≤ N)
    {i : α} {n : ℕ} (hne : q i ≠ n) :
    boundedSingleton q hq ⊓ coordEq i n = ⊥ := by
  apply BoundedRangePA.ext
  ext s
  simp only [carrier_inf, carrier_boundedSingleton, Set.mem_inter_iff, Set.mem_singleton_iff,
    mem_coordEq, carrier_bot, Set.mem_empty_iff_false, iff_false, not_and]
  rintro rfl
  exact hne

end BoundedRangePA

/-! ### Disproof of complete representability and refutation of Theorem 1.5 and OTT -/

section Disproof

/-- For infinite dimension `α`, no polyadic homomorphism from `BoundedRangePA α` into a full set
algebra `Set (α → U)` over a nonempty base `U` can be atomic (or complete). -/
theorem not_isAtomicSingleHom_boundedRangePA {α : Type*} [Infinite α] {U : Type*} [Nonempty U]
    (f : PolyadicHom α (BoundedRangePA α) (Set (α → U))) :
    ¬ IsAtomicSingleHom f := by
  intro hat
  classical
  let ι : ℕ ↪ α := Infinite.natEmbedding α
  let i₀ : α := ι 0
  let u₀ : U := Classical.arbitrary U
  have hne : ∀ n : ℕ, ∃ w : α → U, w ∈ f (BoundedRangePA.coordEq i₀ n) := by
    intro n
    have hcyl : PolyadicAlgebra.cyl (Set.univ : Set α) (BoundedRangePA.coordEq i₀ n) = ⊤ :=
      BoundedRangePA.cyl_univ_of_ne_bot (BoundedRangePA.coordEq_ne_bot i₀ n)
    have hf_cyl : setCyl (Set.univ : Set α) (f (BoundedRangePA.coordEq i₀ n)) = Set.univ := by
      have h := congrArg f hcyl
      rwa [f.map_cyl, cyl_setFun_eq, f.map_top] at h
    have hmem : (fun _ : α ↦ u₀) ∈ setCyl Set.univ (f (BoundedRangePA.coordEq i₀ n)) := by
      rw [hf_cyl]; trivial
    rw [mem_setCyl] at hmem
    rcases hmem with ⟨w, hw, _⟩
    exact ⟨w, hw⟩
  choose w hw using hne
  let t : α → U := fun j ↦
    if h : ∃ n : ℕ, ι n = j then w h.choose i₀ else u₀
  have ht_apply : ∀ n : ℕ, t (ι n) = w n i₀ := by
    intro n
    have hex : ∃ m : ℕ, ι m = ι n := ⟨n, rfl⟩
    simp only [t, hex, ↓reduceDIte]
    have hchoose : ι hex.choose = ι n := hex.choose_spec
    rw [ι.injective hchoose]
  have ht_mem : ∀ n : ℕ, t ∈ f (BoundedRangePA.coordEq (ι n) n) := by
    intro n
    let τ : α → α := fun _ ↦ ι n
    have hsub_eq : BoundedRangePA.coordEq (ι n) n =
        PolyadicAlgebra.sub τ (BoundedRangePA.coordEq i₀ n) := by
      simp [τ]
    rw [hsub_eq, f.map_sub, sub_setFun_eq, mem_setSub]
    have hcyl_fix : f (BoundedRangePA.coordEq i₀ n) =
        setCyl ({i₀} : Set α)ᶜ (f (BoundedRangePA.coordEq i₀ n)) := by
      have h := congrArg f (BoundedRangePA.cyl_compl_singleton_coordEq i₀ n)
      rw [f.map_cyl, cyl_setFun_eq] at h
      exact h.symm
    rw [hcyl_fix, mem_setCyl]
    refine ⟨w n, hw n, fun j hj ↦ ?_⟩
    have hji₀ : j = i₀ := not_not.mp hj
    subst hji₀
    exact (ht_apply n).symm
  rcases (isAtomicSingleHom_iff f).mp hat t with ⟨x, hxatom, htx'⟩
  rcases BoundedRangePA.isAtom_iff_exists_boundedSingleton.mp hxatom with ⟨q, ⟨N, hqN⟩, rfl⟩
  have hdisj : BoundedRangePA.boundedSingleton q ⟨N, hqN⟩ ⊓
      BoundedRangePA.coordEq (ι (N + 1)) (N + 1) = ⊥ := by
    apply BoundedRangePA.boundedSingleton_inf_coordEq_eq_bot
    have hle : q (ι (N + 1)) ≤ N := hqN (ι (N + 1))
    omega
  have hmem_bot : t ∈ f ⊥ := by
    rw [← hdisj, f.map_inf]
    exact ⟨htx', ht_mem (N + 1)⟩
  rw [f.map_bot] at hmem_bot
  exact Set.notMem_empty t hmem_bot

/-- For infinite dimension `α`, `BoundedRangePA α` admits no pointwise single-base complete
representation at any base universe `w`. -/
theorem not_hasPointwiseCompleteRepresentation_boundedRangePA.{w} (α : Type*) [Infinite α] :
    ¬ HasPointwiseCompleteRepresentation.{w} α (BoundedRangePA α) := by
  intro hpw
  have hpw' := (hasPointwiseCompleteRepresentation_iff.{w} α (BoundedRangePA α)).mp hpw
  rcases hpw' ⊤ top_ne_bot with ⟨U, f, ⟨s₀, _⟩, hlub⟩
  have hU : Nonempty U := ⟨s₀ (Infinite.natEmbedding α 0)⟩
  let g := (singleToGenSetHom α U).comp f
  have hg_comp : IsCompletePolyadicHom g := by
    rw [isCompletePolyadicHom_iff_isLUB]
    intro X m hm
    ext ⟨_, s⟩
    have hs := congrArg (s ∈ ·) (hlub X m hm)
    simpa [g] using hs
  have hcs : IsCompleteSingleHom f := by
    rw [isCompleteSingleHom_iff]
    intro X m hm
    ext s
    have hs := congrArg ((⟨PUnit.unit, s⟩ : Σ _ : PUnit.{1}, α → U) ∈ ·)
      ((isCompletePolyadicHom_iff g).mp hg_comp X m hm)
    simpa [g] using hs
  exact not_isAtomicSingleHom_boundedRangePA f
    ((isAtomicSingleHom_iff_isCompleteSingleHom f).mpr hcs)

/-- For infinite dimension `α`, `BoundedRangePA α` admits no complete representation into any
generalized polyadic set algebra at any universe `w`. -/
theorem not_hasCompleteRepresentation_boundedRangePA.{w} (α : Type*) [Infinite α] :
    ¬ HasCompleteRepresentation.{w} α (BoundedRangePA α) :=
  fun hrep ↦ not_hasPointwiseCompleteRepresentation_boundedRangePA.{w} α hrep.toPointwise

/-- Every infinite ordinal `α` (`ω ≤ α`) has an infinite carrier type `α.ToType`. -/
theorem infinite_toType_of_omega0_le.{u} {α : Ordinal.{u}} (hα : ω ≤ α) : Infinite α.ToType := by
  apply Cardinal.infinite_iff.mpr
  rw [Cardinal.mk_toType, ← Ordinal.card_omega0]
  exact Ordinal.card_le_card hα

/-- Joint non-vacuity witness for the hypotheses of Theorem 1.5
(`completereppolyadic2.tex:380-382`): for `α = ω` (and every `α ≥ ω`), there exists a nontrivial,
representable, normalized, atomic polyadic algebra of dimension `α`. -/
theorem theorem_1_5_hypotheses_nonvacuous.{u} :
    ∃ (α : Ordinal.{u}) (A : Type u) (_ : BooleanAlgebra A) (_ : PolyadicAlgebra α.ToType A),
      ω ≤ α ∧ Nontrivial A ∧ IsAtomic A ∧
        (∀ x : A, PolyadicAlgebra.cyl (∅ : Set α.ToType) x = x) ∧
        IsRepresentablePolyadicAlgebra.{u} α.ToType A :=
  ⟨ω, BoundedRangePA Ordinal.omega0.{u}.ToType, inferInstance, inferInstance, le_rfl,
    inferInstance, inferInstance, BoundedRangePA.cyl_empty,
    BoundedRangePA.isRepresentable.{u} Ordinal.omega0.{u}.ToType⟩

/-- For every infinite ordinal `α` (`ω ≤ α`), there exists a nontrivial, representable, normalized,
atomic polyadic algebra of dimension `α` having no complete representation. -/
theorem exists_atomic_not_completelyRepresentable_of_omega0_le.{u, w} {α : Ordinal.{u}}
    (hα : ω ≤ α) :
    ∃ (A : Type u) (_ : BooleanAlgebra A) (_ : PolyadicAlgebra α.ToType A),
      Nontrivial A ∧ IsAtomic A ∧
        (∀ x : A, PolyadicAlgebra.cyl (∅ : Set α.ToType) x = x) ∧
        IsRepresentablePolyadicAlgebra.{u} α.ToType A ∧
        ¬ HasCompleteRepresentation.{w} α.ToType A ∧
        ¬ HasPointwiseCompleteRepresentation.{w} α.ToType A := by
  have hinf : Infinite α.ToType := infinite_toType_of_omega0_le hα
  exact ⟨BoundedRangePA α.ToType, inferInstance, inferInstance, inferInstance, inferInstance,
    BoundedRangePA.cyl_empty, BoundedRangePA.isRepresentable.{u} α.ToType,
    not_hasCompleteRepresentation_boundedRangePA.{w} α.ToType,
    not_hasPointwiseCompleteRepresentation_boundedRangePA.{w} α.ToType⟩

/-- Formal refutation of Theorem 1.5 (`completereppolyadic2.tex:380-382`) under all standing and
local hypotheses: it is not the case that for every infinite ordinal `α`, every atomic polyadic
algebra of dimension `α` has a complete representation. -/
theorem not_theorem_1_5.{u, w} :
    ¬ (∀ (α : Ordinal.{u}), ω ≤ α →
        ∀ (A : Type u) [BooleanAlgebra A] [PolyadicAlgebra α.ToType A],
          IsAtomic A → HasCompleteRepresentation.{w} α.ToType A) := by
  intro hthm
  have hinf : Infinite Ordinal.omega0.{u}.ToType := infinite_toType_of_omega0_le le_rfl
  exact not_hasCompleteRepresentation_boundedRangePA.{w} Ordinal.omega0.{u}.ToType
    (hthm ω le_rfl (BoundedRangePA Ordinal.omega0.{u}.ToType) inferInstance)

/-- In `BoundedRangePA α`, the family of coatoms `X⁻ = {xᶜ | IsAtom x}` satisfies
`∏_{y ∈ X⁻} s_τ y = ⊥` for **every** transformation `τ : α → α`. -/
theorem isGLB_sub_coatomSet_boundedRangePA (α : Type*) (τ : α → α) :
    IsGLB (PolyadicAlgebra.sub τ '' {y : BoundedRangePA α | ∃ x, IsAtom x ∧ y = xᶜ}) ⊥ := by
  refine ⟨fun _ _ ↦ bot_le, fun b hb ↦ ?_⟩
  apply le_bot_iff.mpr
  by_contra hbne
  have hb_nonempty : b.carrier.Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h ↦
      hbne (BoundedRangePA.ext (h.trans BoundedRangePA.carrier_bot.symm))
  rcases hb_nonempty with ⟨s₀, hs₀⟩
  rcases b.isBounded with ⟨N, hN⟩
  let q₀ : α → ℕ := fun j ↦ min (s₀ j) N
  have hq₀_mem : q₀ ∈ b.carrier := by
    apply (hN (s := s₀) (t := q₀) _).mp hs₀
    intro j
    simp [q₀]
  let q : α → ℕ := q₀ ∘ τ
  have hq_bdd : ∃ M : ℕ, ∀ i : α, q i ≤ M := ⟨N, fun i ↦ min_le_right (s₀ (τ i)) N⟩
  let x : BoundedRangePA α := BoundedRangePA.boundedSingleton q hq_bdd
  have hx_atom : IsAtom x := BoundedRangePA.isAtom_boundedSingleton q hq_bdd
  have hmem_img : PolyadicAlgebra.sub τ xᶜ ∈
      PolyadicAlgebra.sub τ '' {y : BoundedRangePA α | ∃ z, IsAtom z ∧ y = zᶜ} :=
    ⟨xᶜ, ⟨x, hx_atom, rfl⟩, rfl⟩
  have hble : b ≤ PolyadicAlgebra.sub τ xᶜ := hb hmem_img
  have hq₀_compl : q₀ ∈ (PolyadicAlgebra.sub τ xᶜ).carrier := hble hq₀_mem
  rw [PolyadicAlgebra.sub_compl, BoundedRangePA.carrier_compl, Set.mem_compl_iff,
    BoundedRangePA.carrier_sub, mem_setSub, BoundedRangePA.carrier_boundedSingleton,
    Set.mem_singleton_iff] at hq₀_compl
  exact hq₀_compl rfl

/-- Formal refutation of the algebraic omitting-types statement `OTT` and its
substitution-invariant special case (`completereppolyadic2.tex:608-618`): on `BoundedRangePA α`
(`[Infinite α]`), the set `X⁻ = {xᶜ | IsAtom x}` satisfies `∏ X⁻ = ⊥` and `∀ τ, ∏ s_τ X⁻ = ⊥`,
yet no polyadic homomorphism `f : BoundedRangePA α → Set (α → U)` with `(f ⊤).Nonempty` can omit
`X⁻` (`⋂_{y ∈ X⁻} f y = ∅`). -/
theorem not_omitting_types_theorem.{u, w} (α : Type u) [Infinite α] :
    ∃ (A : Type u) (_ : BooleanAlgebra A) (_ : PolyadicAlgebra α A) (a : A) (X : Set A),
      a ≠ ⊥ ∧ IsGLB X ⊥ ∧ (∀ τ : α → α, IsGLB (PolyadicAlgebra.sub τ '' X) ⊥) ∧
        ¬ ∃ (U : Type w) (f : PolyadicHom α A (Set (α → U))),
            (f a).Nonempty ∧ (⋂ y ∈ X, f y) = ∅ := by
  let X : Set (BoundedRangePA α) := {y | ∃ x : BoundedRangePA α, IsAtom x ∧ y = xᶜ}
  have hX_id : PolyadicAlgebra.sub (id : α → α) '' X = X := by
    ext y
    simp
  have hglb : IsGLB X ⊥ := by
    rw [← hX_id]
    exact isGLB_sub_coatomSet_boundedRangePA α id
  refine ⟨BoundedRangePA α, inferInstance, inferInstance, ⊤, X, top_ne_bot, hglb,
    isGLB_sub_coatomSet_boundedRangePA α, ?_⟩
  rintro ⟨U, f, ⟨s₀, _⟩, homit⟩
  have hU : Nonempty U := ⟨s₀ (Infinite.natEmbedding α 0)⟩
  apply not_isAtomicSingleHom_boundedRangePA f
  rw [isAtomicSingleHom_iff]
  intro t
  by_contra hno
  push Not at hno
  have ht_inter : t ∈ ⋂ y ∈ X, f y := by
    refine Set.mem_iInter₂.mpr fun y hy ↦ ?_
    rcases hy with ⟨x, hxatom, rfl⟩
    rw [f.map_compl, Set.mem_compl_iff]
    exact hno x hxatom
  rw [homit] at ht_inter
  exact Set.notMem_empty t ht_inter

end Disproof

end Papers.arxiv_1301_5850
