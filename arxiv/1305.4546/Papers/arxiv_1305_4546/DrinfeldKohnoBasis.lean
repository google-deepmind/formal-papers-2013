module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqun Chen, Yu Li, Qingyan Tang,
   "Gr\"obner-Shirshov bases for some Lie algebras", arXiv:1305.4546,
   https://arxiv.org/abs/1305.4546. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.Lie.LyndonShirshov.CompositionDiamond
public import Papers.arxiv_1305_4546.DrinfeldKohnoGSB

/-!
# Free-Module Basis of the Drinfeld–Kohno Lie Algebra (`First Corollary`)

Proof of the first Corollary `cor1` from Section 4 of Yuqun Chen, Yu Li, and Qingyan Tang,
"Gr\"obner-Shirshov bases for some Lie algebras" (`arXiv:1305.4546`): the `drinfeldKohnoGSBSet`-
irreducible associative Lyndon–Shirshov words (`DKIrrIdx n`) are precisely those ALSWs whose
letters share a constant first index `i ∈ {1, ..., n - 2}`, yielding a `K`-module basis
`drinfeldKohnoBasis K n` and freeness `Module.Free K (DrinfeldKohnoLie K n)` over any commutative
ring `K` (and in particular over `ℤ`).

## Main declarations

- `DKIrrIdx`, `mem_shirshovIrreducibles_drinfeldKohno_iff`, `mem_lieIrrIdx_drinfeldKohno_iff`,
  `lieIrrIdxDrinfeldKohnoEquiv`, `drinfeldKohnoBasis`, `drinfeldKohnoBasis_apply`,
  `drinfeldKohnoBasisInt`, `instModuleFreeDrinfeldKohnoLie`, `moduleFree_drinfeldKohnoLie`.

## Source correspondence

`main.tex`, first Corollary `\label{cor1}` (lines 561–567).
-/

public section

namespace Papers.arxiv_1305_4546

open scoped FreeMonoid.DegLex

/-! ### Irreducible words and free-module basis (`First Corollary`) -/

section IrreducibleBasis

/-- Index subtype of irreducible Lyndon–Shirshov words for `L_n`: associative Lyndon–Shirshov
words `u` over `DKGen n` whose letters all share a single first index `i`. -/
@[expose] def DKIrrIdx (n : ℕ) : Type :=
  { u : FreeMonoid (DKGen n) // FreeMonoid.IsALSW u ∧ ∃ i : ℕ, ∀ t ∈ u.toList, t.1.1 = i }

private lemma exists_adjacent_first_lt_of_not_const {n : ℕ} {u : FreeMonoid (DKGen n)}
    (hu : FreeMonoid.IsALSW u) (hnc : ¬ ∃ i : ℕ, ∀ t ∈ u.toList, t.1.1 = i) :
    ∃ a b : FreeMonoid (DKGen n), ∃ x y : DKGen n,
      y.1.1 < x.1.1 ∧ u = a * (FreeMonoid.of x * FreeMonoid.of y) * b := by
  cases hl : u.toList with
  | nil => exact False.elim (hu.ne_one (FreeMonoid.ext hl))
  | cons x₀ t =>
    have hu_eq : u = FreeMonoid.of x₀ * FreeMonoid.ofList t := FreeMonoid.ext (by simp [hl])
    have hge : ∀ c ∈ t, c.1.1 ≤ x₀.1.1 := fun c hc ↦ by
      rcases lt_or_eq_of_le ((hu_eq ▸ hu).head_ge_of_mem (by simpa using hc)) with hlt | rfl
      · rcases dkGen_lt_iff.mp hlt with h1 | ⟨h1, _⟩ <;> omega
      · exact le_rfl
    have hex_lt : ∃ c ∈ t, c.1.1 < x₀.1.1 := by
      by_contra hnone; push Not at hnone
      refine hnc ⟨x₀.1.1, fun y hy ↦ ?_⟩
      rcases List.mem_cons.mp (hl ▸ hy) with rfl | hyt
      · rfl
      · exact le_antisymm (hge y hyt) (hnone y hyt)
    have hstep : ∀ (prev : DKGen n) (l : List (DKGen n)),
        (∀ c ∈ l, c.1.1 ≤ prev.1.1) → (∃ c ∈ l, c.1.1 < prev.1.1) →
        ∃ p q : List (DKGen n), ∃ x y' : DKGen n,
          y'.1.1 < x.1.1 ∧ prev :: l = p ++ [x, y'] ++ q := by
      intro prev l hle ⟨c, hc, hclt⟩
      induction l generalizing prev with
      | nil => simp at hc
      | cons a l' ih =>
        by_cases hlt : a.1.1 < prev.1.1
        · exact ⟨[], l', prev, a, hlt, by simp⟩
        · have haeq : a.1.1 = prev.1.1 := le_antisymm (hle a (by simp)) (not_lt.mp hlt)
          have hc' : c ∈ l' := (List.mem_cons.mp hc).resolve_left fun h ↦ by rw [h] at hclt; omega
          obtain ⟨p, q, x, y', hyx, hpq⟩ :=
            ih a (fun z hz ↦ by rw [haeq]; exact hle z (by simp [hz])) hc' (haeq ▸ hclt)
          exact ⟨prev :: p, q, x, y', hyx, by simp [hpq]⟩
    obtain ⟨p, q, x, y', hyx, hpq⟩ := hstep x₀ t hge hex_lt
    refine ⟨FreeMonoid.ofList p, FreeMonoid.ofList q, x, y', hyx, FreeMonoid.ext ?_⟩
    simpa [hl, FreeMonoid.toList_mul] using hpq

/-- Over any nontrivial commutative ring `K`, an ALSW `u : FreeMonoid (DKGen n)` is
`drinfeldKohnoGSBSet K n`-irreducible iff all letters in `u` share one first index
`1 ≤ i ≤ n - 2`. -/
theorem mem_shirshovIrreducibles_drinfeldKohno_iff {K : Type*} [CommRing K] [Nontrivial K] {n : ℕ}
    {u : FreeMonoid (DKGen n)} (hu : FreeMonoid.IsALSW u) :
    u ∈ MonoidAlgebra.shirshovIrreducibles
        (FreeLieAlgebra.toMonoidAlgebra K '' drinfeldKohnoGSBSet K n) ↔
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ n - 2 ∧ ∀ t ∈ u.toList, t.1.1 = i := by
  rw [FreeLieAlgebra.mem_shirshovIrreducibles_image_toMonoidAlgebra_iff]
  constructor
  · intro hirr
    have hconst : ∃ i : ℕ, ∀ t ∈ u.toList, t.1.1 = i := by
      by_contra hnc
      obtain ⟨a, b, x, y, hyx, rfl⟩ := exists_adjacent_first_lt_of_not_const hu hnc
      by_cases h1 : y.1.2 = x.1.1
      · obtain ⟨_, hs, hlw⟩ := dkRelTwo_monic (K := K) y.2.1 (by have := y.2; omega)
          x.2.2.1 x.2.2.2
        have hx_eq : x = dkGen x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2 := Subtype.ext rfl
        have hy_eq : y = dkGen y.1.1 x.1.1 y.2.1 (by have := y.2; omega)
            (by have := x.2; omega) := Subtype.ext (Prod.ext rfl h1)
        exact hirr _ (dkRelTwo_mem_drinfeldKohnoGSBSet y.2.1 (by have := y.2; omega)
          x.2.2.1 x.2.2.2) hs a b (by rw [hlw, ← hx_eq, ← hy_eq])
      · by_cases h2 : y.1.2 = x.1.2
        · obtain ⟨_, hs, hlw⟩ := dkRelThree_monic (K := K) y.2.1 hyx x.2.2.1 x.2.2.2
          have hx_eq : x = dkGen x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2 := Subtype.ext rfl
          have hy_eq : y = dkGen y.1.1 x.1.2 y.2.1 (by have := y.2; omega) x.2.2.2 :=
            Subtype.ext (Prod.ext rfl h2)
          exact hirr _ (dkRelThree_mem_drinfeldKohnoGSBSet y.2.1 hyx x.2.2.1 x.2.2.2)
            hs a b (by rw [hlw, ← hx_eq, ← hy_eq])
        · obtain ⟨_, hs, hlw⟩ := dkRelOne_monic (K := K) x.2.1 x.2.2.1 x.2.2.2
            y.2.1 y.2.2.1 y.2.2.2 hyx
          exact hirr _ (dkRelOne_mem_drinfeldKohnoGSBSet x.2.1 x.2.2.1 x.2.2.2
            y.2.1 y.2.2.1 y.2.2.2 hyx h1 h2) hs a b (by rw [hlw]; rfl)
    rcases hconst with ⟨i, hi⟩
    cases hl : u.toList with
    | nil => exact False.elim (hu.ne_one (FreeMonoid.ext hl))
    | cons t₀ ts =>
      have ht₀ := hi t₀ (by simp [hl]); have hb := t₀.2
      exact ⟨i, by omega, by omega, hl ▸ hi⟩
  · rintro ⟨i, _, _, hi⟩ s hsS hs a b heq
    obtain ⟨x, y, _, hyx1, hlw, _⟩ := leadingWord_of_mem_drinfeldKohnoGSBSet hsS hs
    have hx_mem := hi x (by simp [heq, hlw]); have hy_mem := hi y (by simp [heq, hlw]); omega

/-- Exact characterization of `lieIrrIdx` membership for `drinfeldKohnoGSBSet K n`. -/
theorem mem_lieIrrIdx_drinfeldKohno_iff {K : Type*} [CommRing K] [Nontrivial K] {n : ℕ}
    {u : FreeMonoid (DKGen n)} :
    (FreeMonoid.IsALSW u ∧
        u ∈ MonoidAlgebra.shirshovIrreducibles
          (FreeLieAlgebra.toMonoidAlgebra K '' drinfeldKohnoGSBSet K n)) ↔
      FreeMonoid.IsALSW u ∧ ∃ i : ℕ, 1 ≤ i ∧ i ≤ n - 2 ∧ ∀ t ∈ u.toList, t.1.1 = i :=
  ⟨fun ⟨hu, hirr⟩ ↦ ⟨hu, (mem_shirshovIrreducibles_drinfeldKohno_iff hu).mp hirr⟩,
   fun ⟨hu, hirr⟩ ↦ ⟨hu, (mem_shirshovIrreducibles_drinfeldKohno_iff hu).mpr hirr⟩⟩

/-- Equivalence between `FreeLieAlgebra.lieIrrIdx K (drinfeldKohnoGSBSet K n)` and `DKIrrIdx n`. -/
def lieIrrIdxDrinfeldKohnoEquiv (K : Type*) [CommRing K] [Nontrivial K] (n : ℕ) :
    FreeLieAlgebra.lieIrrIdx K (drinfeldKohnoGSBSet K n) ≃ DKIrrIdx n :=
  Equiv.subtypeEquivRight fun u ↦ by
    constructor
    · rintro ⟨hu, hirr⟩
      obtain ⟨i, _, _, hi⟩ := (mem_shirshovIrreducibles_drinfeldKohno_iff (K := K) hu).mp hirr
      exact ⟨hu, i, hi⟩
    · rintro ⟨hu, i, hi⟩
      refine ⟨hu, (mem_shirshovIrreducibles_drinfeldKohno_iff (K := K) hu).mpr ?_⟩
      cases hl : u.toList with
      | nil => exact False.elim (hu.ne_one (FreeMonoid.ext hl))
      | cons t₀ _ =>
        have ht₀ := hi t₀ (by simp [hl]); have hb := t₀.2
        exact ⟨i, by omega, by omega, hl ▸ hi⟩

/-- Canonical `K`-module basis of `DrinfeldKohnoLie K n` indexed by `DKIrrIdx n`. -/
noncomputable def drinfeldKohnoBasis (K : Type*) [CommRing K] [Nontrivial K] (n : ℕ) :
    Module.Basis (DKIrrIdx n) K (DrinfeldKohnoLie K n) :=
  ((isLieGrobnerShirshovBasis_drinfeldKohnoGSBSet K n).basisQuotient.reindex
    (lieIrrIdxDrinfeldKohnoEquiv K n)).map (drinfeldKohnoEquiv K n).symm.toLinearEquiv

@[simp] lemma drinfeldKohnoBasis_apply (K : Type*) [CommRing K] [Nontrivial K] (n : ℕ)
    (u : DKIrrIdx n) :
    drinfeldKohnoBasis K n u =
      (drinfeldKohnoEquiv K n).symm
        (LieIdeal.mkQ (LieSubmodule.lieSpan K (FreeLieAlgebra K (DKGen n))
          (drinfeldKohnoGSBSet K n))
          (FreeLieAlgebra.lyndonShirshovWord K u.1 u.2.1.ne_one)) := by
  rw [drinfeldKohnoBasis, Module.Basis.map_apply, Module.Basis.reindex_apply,
    FreeLieAlgebra.IsLieGrobnerShirshovBasis.basisQuotient_apply, FreeLieAlgebra.lieIrrElem_def]
  rfl

/-- Canonical `ℤ`-module basis of `DrinfeldKohnoLie ℤ n` indexed by `DKIrrIdx n`. -/
noncomputable def drinfeldKohnoBasisInt (n : ℕ) :
    Module.Basis (DKIrrIdx n) ℤ (DrinfeldKohnoLie ℤ n) := drinfeldKohnoBasis ℤ n

/-- Over any commutative ring `K` (including `ℤ`), `DrinfeldKohnoLie K n` is a free `K`-module. -/
instance instModuleFreeDrinfeldKohnoLie (K : Type*) [CommRing K] (n : ℕ) :
    Module.Free K (DrinfeldKohnoLie K n) := by
  rcases subsingleton_or_nontrivial K with _ | _
  · exact Module.Free.of_subsingleton' K _
  · exact Module.Free.of_basis (drinfeldKohnoBasis K n)

theorem moduleFree_drinfeldKohnoLie (K : Type*) [CommRing K] (n : ℕ) :
    Module.Free K (DrinfeldKohnoLie K n) := inferInstance

end IrreducibleBasis

end Papers.arxiv_1305_4546

end
