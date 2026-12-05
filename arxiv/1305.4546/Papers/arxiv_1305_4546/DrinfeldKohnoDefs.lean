module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqun Chen, Yu Li, Qingyan Tang,
   "Gr\"obner-Shirshov bases for some Lie algebras", arXiv:1305.4546,
   https://arxiv.org/abs/1305.4546. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.Lie.LyndonShirshov.LieContexts
public import TauCeti.Algebra.Lie.Quotient

import Mathlib.Tactic.Abel

/-!
# Drinfeld–Kohno Lie Algebra: Presentations and Ordered Equivalence

Generators, defining relations, lexicographic order, upper-triangular Gröbner–Shirshov relation
set, and the canonical Lie algebra isomorphism `drinfeldKohnoEquiv` between `DrinfeldKohnoLie K n`
and `DrinfeldKohnoGSBLie K n` from Section 4 of Yuqun Chen, Yu Li, and Qingyan Tang,
"Gr\"obner-Shirshov bases for some Lie algebras" (`arXiv:1305.4546`).

## Main declarations

- `DKFullGen`, `dkFullGen`, `drinfeldKohnoRelSet`, `DrinfeldKohnoLie`,
  `instLieRingDrinfeldKohnoLieInt`, `instLieAlgebraDrinfeldKohnoLieInt`.
- `DKGen`, `dkGen`, `dkGenToLex`, `instLinearOrderDKGen`, `instFiniteDKGen`,
  `instWellFoundedLTDKGen`, `dkRelOne`, `dkRelTwo`, `dkRelThree`, `drinfeldKohnoGSBSet`,
  `DrinfeldKohnoGSBLie`.
- `dkFullToGen`, `dkGenToFull`, `drinfeldKohnoEquiv`, `drinfeldKohnoEquiv_mkQ_of`,
  `drinfeldKohnoEquiv_symm_mkQ_of`.

## Source correspondence

`main.tex`, Section 4 (lines 389–415).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_1305_4546

/-! ### Generators, presentations, and equivalence of `L_n` -/

section GeneratorsAndPresentation

/-- Ordered pairs `(i, j)` with `1 ≤ i, j ≤ n - 1` and `i ≠ j`, indexing symmetric generators
`t_{ij} = t_{ji}` of `L_n`. -/
@[expose] def DKFullGen (n : ℕ) : Type :=
  { p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ n - 1 ∧ 1 ≤ p.2 ∧ p.2 ≤ n - 1 ∧ p.1 ≠ p.2 }

/-- Construct an element of `DKFullGen n` from indices `1 ≤ i, j ≤ n - 1` with `i ≠ j`. -/
@[expose] def dkFullGen {n : ℕ} (i j : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1)
    (hj1 : 1 ≤ j) (hjn : j ≤ n - 1) (hij : i ≠ j) : DKFullGen n :=
  ⟨(i, j), hi1, hin, hj1, hjn, hij⟩

@[simp] lemma dkFullGen_fst {n i j : ℕ} {hi1 : 1 ≤ i} {hin : i ≤ n - 1}
    {hj1 : 1 ≤ j} {hjn : j ≤ n - 1} {hij : i ≠ j} :
    (dkFullGen i j hi1 hin hj1 hjn hij).1 = (i, j) := rfl

lemma dkFullGen_ext {n : ℕ} {x y : DKFullGen n} (h1 : x.1.1 = y.1.1) (h2 : x.1.2 = y.1.2) :
    x = y := Subtype.ext (Prod.ext h1 h2)

/-- Defining relation set of `L_n` over `K`: symmetry, disjoint commutation, and infinitesimal
braid relations. -/
@[expose] noncomputable def drinfeldKohnoRelSet (K : Type*) [CommRing K] (n : ℕ) :
    Set (FreeLieAlgebra K (DKFullGen n)) :=
  { p |
    (∃ (i j : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1) (hj1 : 1 ≤ j) (hjn : j ≤ n - 1)
      (hij : i ≠ j), p = FreeLieAlgebra.of K (dkFullGen i j hi1 hin hj1 hjn hij) -
        FreeLieAlgebra.of K (dkFullGen j i hj1 hjn hi1 hin hij.symm)) ∨
    (∃ (i j k l : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1) (hj1 : 1 ≤ j) (hjn : j ≤ n - 1)
      (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) (hl1 : 1 ≤ l) (hln : l ≤ n - 1)
      (hij : i ≠ j) (_hik : i ≠ k) (_hil : i ≠ l) (_hjk : j ≠ k) (_hjl : j ≠ l) (hkl : k ≠ l),
      p = ⁅FreeLieAlgebra.of K (dkFullGen i j hi1 hin hj1 hjn hij),
        FreeLieAlgebra.of K (dkFullGen k l hk1 hkn hl1 hln hkl)⁆) ∨
    (∃ (i j k : ℕ) (hi1 : 1 ≤ i) (hin : i ≤ n - 1) (hj1 : 1 ≤ j) (hjn : j ≤ n - 1)
      (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k),
      p = ⁅FreeLieAlgebra.of K (dkFullGen i j hi1 hin hj1 hjn hij),
        FreeLieAlgebra.of K (dkFullGen i k hi1 hin hk1 hkn hik) +
          FreeLieAlgebra.of K (dkFullGen j k hj1 hjn hk1 hkn hjk)⁆) }

/-- The Drinfeld–Kohno Lie algebra `L_n` over a commutative ring `K`. -/
abbrev DrinfeldKohnoLie (K : Type*) [CommRing K] (n : ℕ) : Type _ :=
  FreeLieAlgebra K (DKFullGen n) ⧸
    LieSubmodule.lieSpan K (FreeLieAlgebra K (DKFullGen n)) (drinfeldKohnoRelSet K n)

/-- Canonical `LieRing` instance on `DrinfeldKohnoLie ℤ n`. -/
instance instLieRingDrinfeldKohnoLieInt (n : ℕ) : LieRing (DrinfeldKohnoLie ℤ n) :=
  LieSubmodule.Quotient.lieQuotientLieRing
    (LieSubmodule.lieSpan ℤ (FreeLieAlgebra ℤ (DKFullGen n)) (drinfeldKohnoRelSet ℤ n))

/-- Canonical `LieAlgebra ℤ` instance on `DrinfeldKohnoLie ℤ n`. -/
instance instLieAlgebraDrinfeldKohnoLieInt (n : ℕ) : LieAlgebra ℤ (DrinfeldKohnoLie ℤ n) :=
  LieSubmodule.Quotient.lieQuotientLieAlgebra
    (LieSubmodule.lieSpan ℤ (FreeLieAlgebra ℤ (DKFullGen n)) (drinfeldKohnoRelSet ℤ n))

/-- Ordered upper-triangular generators `t_{ij}` (`1 ≤ i < j ≤ n - 1`) of `L_n`. -/
@[expose] def DKGen (n : ℕ) : Type :=
  { p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ n - 1 }

/-- Construct an element of `DKGen n` from indices `1 ≤ i < j ≤ n - 1`. -/
@[expose] def dkGen {n : ℕ} (i j : ℕ) (hi1 : 1 ≤ i) (hij : i < j) (hjn : j ≤ n - 1) : DKGen n :=
  ⟨(i, j), hi1, hij, hjn⟩

@[simp] lemma dkGen_fst {n i j : ℕ} {hi1 : 1 ≤ i} {hij : i < j} {hjn : j ≤ n - 1} :
    (dkGen i j hi1 hij hjn).1 = (i, j) := rfl

lemma dkGen_ext {n : ℕ} {x y : DKGen n} (h1 : x.1.1 = y.1.1) (h2 : x.1.2 = y.1.2) : x = y :=
  Subtype.ext (Prod.ext h1 h2)

/-- Lexicographic map embedding `DKGen n` into `ℕ ×ₗ ℕ`. -/
@[expose] def dkGenToLex {n : ℕ} (t : DKGen n) : ℕ ×ₗ ℕ := toLex t.1

lemma dkGenToLex_injective {n : ℕ} : Function.Injective (dkGenToLex (n := n)) :=
  fun _ _ h ↦ Subtype.ext (ofLex.injective h)

/-- Lexicographic `LinearOrder` on `DKGen n`: `t_{ij} < t_{kl}` iff `i < k` or `i = k ∧ j < l`. -/
instance instLinearOrderDKGen (n : ℕ) : LinearOrder (DKGen n) :=
  LinearOrder.lift' (dkGenToLex (n := n)) dkGenToLex_injective

lemma dkGen_lt_iff {n : ℕ} {t₁ t₂ : DKGen n} :
    t₁ < t₂ ↔ t₁.1.1 < t₂.1.1 ∨ (t₁.1.1 = t₂.1.1 ∧ t₁.1.2 < t₂.1.2) := by
  change dkGenToLex t₁ < dkGenToLex t₂ ↔ _; exact Prod.Lex.toLex_lt_toLex

/-- `DKGen n` is finite for every `n : ℕ`. -/
instance instFiniteDKGen (n : ℕ) : Finite (DKGen n) :=
  Finite.of_injective
    (fun t : DKGen n ↦ (⟨t.1.1, by have := t.2; omega⟩, ⟨t.1.2, by have := t.2; omega⟩) :
      DKGen n → Fin n × Fin n)
    (fun _ _ h ↦ by
      rcases Prod.ext_iff.mp h with ⟨h1, h2⟩
      exact dkGen_ext (congrArg Fin.val h1) (congrArg Fin.val h2))

/-- The lexicographic order on `DKGen n` is well-founded. -/
instance instWellFoundedLTDKGen (n : ℕ) : WellFoundedLT (DKGen n) :=
  ⟨(InvImage.wf (dkGenToLex (n := n)) wellFounded_lt).apply⟩

/-- Relation `(1)` in `FreeLieAlgebra K (DKGen n)`: `⁅t_{ij}, t_{kl}⁆`. -/
@[expose] noncomputable def dkRelOne (K : Type*) [CommRing K] {n : ℕ} (i j k l : ℕ)
    (hi1 : 1 ≤ i) (hij : i < j) (hjn : j ≤ n - 1)
    (hk1 : 1 ≤ k) (hkl : k < l) (hln : l ≤ n - 1) : FreeLieAlgebra K (DKGen n) :=
  ⁅FreeLieAlgebra.of K (dkGen i j hi1 hij hjn), FreeLieAlgebra.of K (dkGen k l hk1 hkl hln)⁆

/-- Definitional unfolding of `dkRelOne`. -/
lemma dkRelOne_def (K : Type*) [CommRing K] {n : ℕ} (i j k l : ℕ)
    (hi1 : 1 ≤ i) (hij : i < j) (hjn : j ≤ n - 1)
    (hk1 : 1 ≤ k) (hkl : k < l) (hln : l ≤ n - 1) :
    dkRelOne K i j k l hi1 hij hjn hk1 hkl hln =
      ⁅FreeLieAlgebra.of K (dkGen i j hi1 hij hjn),
        FreeLieAlgebra.of K (dkGen k l hk1 hkl hln)⁆ := rfl

/-- Relation `(2)` in `FreeLieAlgebra K (DKGen n)`: `⁅t_{jk}, t_{ij}⁆ + ⁅t_{ik}, t_{ij}⁆`. -/
@[expose] noncomputable def dkRelTwo (K : Type*) [CommRing K] {n : ℕ} (i j k : ℕ)
    (hi1 : 1 ≤ i) (hij : i < j) (hjk : j < k) (hkn : k ≤ n - 1) : FreeLieAlgebra K (DKGen n) :=
  ⁅FreeLieAlgebra.of K (dkGen j k (by omega) hjk hkn),
    FreeLieAlgebra.of K (dkGen i j hi1 hij (by omega))⁆ +
  ⁅FreeLieAlgebra.of K (dkGen i k hi1 (hij.trans hjk) hkn),
    FreeLieAlgebra.of K (dkGen i j hi1 hij (by omega))⁆

/-- Definitional unfolding of `dkRelTwo`. -/
lemma dkRelTwo_def (K : Type*) [CommRing K] {n : ℕ} (i j k : ℕ)
    (hi1 : 1 ≤ i) (hij : i < j) (hjk : j < k) (hkn : k ≤ n - 1) :
    dkRelTwo K i j k hi1 hij hjk hkn =
      ⁅FreeLieAlgebra.of K (dkGen j k (by omega) hjk hkn),
        FreeLieAlgebra.of K (dkGen i j hi1 hij (by omega))⁆ +
      ⁅FreeLieAlgebra.of K (dkGen i k hi1 (hij.trans hjk) hkn),
        FreeLieAlgebra.of K (dkGen i j hi1 hij (by omega))⁆ := rfl

/-- Relation `(3)` in `FreeLieAlgebra K (DKGen n)`: `⁅t_{jk}, t_{ik}⁆ - ⁅t_{ik}, t_{ij}⁆`. -/
@[expose] noncomputable def dkRelThree (K : Type*) [CommRing K] {n : ℕ} (i j k : ℕ)
    (hi1 : 1 ≤ i) (hij : i < j) (hjk : j < k) (hkn : k ≤ n - 1) : FreeLieAlgebra K (DKGen n) :=
  ⁅FreeLieAlgebra.of K (dkGen j k (by omega) hjk hkn),
    FreeLieAlgebra.of K (dkGen i k hi1 (hij.trans hjk) hkn)⁆ -
  ⁅FreeLieAlgebra.of K (dkGen i k hi1 (hij.trans hjk) hkn),
    FreeLieAlgebra.of K (dkGen i j hi1 hij (by omega))⁆

/-- Definitional unfolding of `dkRelThree`. -/
lemma dkRelThree_def (K : Type*) [CommRing K] {n : ℕ} (i j k : ℕ)
    (hi1 : 1 ≤ i) (hij : i < j) (hjk : j < k) (hkn : k ≤ n - 1) :
    dkRelThree K i j k hi1 hij hjk hkn =
      ⁅FreeLieAlgebra.of K (dkGen j k (by omega) hjk hkn),
        FreeLieAlgebra.of K (dkGen i k hi1 (hij.trans hjk) hkn)⁆ -
      ⁅FreeLieAlgebra.of K (dkGen i k hi1 (hij.trans hjk) hkn),
        FreeLieAlgebra.of K (dkGen i j hi1 hij (by omega))⁆ := rfl

/-- Reduced Gröbner–Shirshov relation set `S` in `FreeLieAlgebra K (DKGen n)`. -/
@[expose] noncomputable def drinfeldKohnoGSBSet (K : Type*) [CommRing K] (n : ℕ) :
    Set (FreeLieAlgebra K (DKGen n)) :=
  { p |
    (∃ (i j k l : ℕ) (hi1 : 1 ≤ i) (hij : i < j) (hjn : j ≤ n - 1)
      (hk1 : 1 ≤ k) (hkl : k < l) (hln : l ≤ n - 1),
      k < i ∧ l ≠ i ∧ l ≠ j ∧ p = dkRelOne K i j k l hi1 hij hjn hk1 hkl hln) ∨
    (∃ (i j k : ℕ) (hi1 : 1 ≤ i) (hij : i < j) (hjk : j < k) (hkn : k ≤ n - 1),
      p = dkRelTwo K i j k hi1 hij hjk hkn) ∨
    (∃ (i j k : ℕ) (hi1 : 1 ≤ i) (hij : i < j) (hjk : j < k) (hkn : k ≤ n - 1),
      p = dkRelThree K i j k hi1 hij hjk hkn) }

lemma dkRelOne_mem_drinfeldKohnoGSBSet {K : Type*} [CommRing K] {n i j k l : ℕ}
    (hi1 : 1 ≤ i) (hij : i < j) (hjn : j ≤ n - 1) (hk1 : 1 ≤ k) (hkl : k < l)
    (hln : l ≤ n - 1) (hki : k < i) (hli : l ≠ i) (hlj : l ≠ j) :
    dkRelOne K i j k l hi1 hij hjn hk1 hkl hln ∈ drinfeldKohnoGSBSet K n :=
  Or.inl ⟨i, j, k, l, hi1, hij, hjn, hk1, hkl, hln, hki, hli, hlj, rfl⟩

lemma dkRelTwo_mem_drinfeldKohnoGSBSet {K : Type*} [CommRing K] {n i j k : ℕ}
    (hi1 : 1 ≤ i) (hij : i < j) (hjk : j < k) (hkn : k ≤ n - 1) :
    dkRelTwo K i j k hi1 hij hjk hkn ∈ drinfeldKohnoGSBSet K n :=
  Or.inr (Or.inl ⟨i, j, k, hi1, hij, hjk, hkn, rfl⟩)

lemma dkRelThree_mem_drinfeldKohnoGSBSet {K : Type*} [CommRing K] {n i j k : ℕ}
    (hi1 : 1 ≤ i) (hij : i < j) (hjk : j < k) (hkn : k ≤ n - 1) :
    dkRelThree K i j k hi1 hij hjk hkn ∈ drinfeldKohnoGSBSet K n :=
  Or.inr (Or.inr ⟨i, j, k, hi1, hij, hjk, hkn, rfl⟩)

/-- The ordered quotient presentation `Lie_K(DKGen n | drinfeldKohnoGSBSet K n)`. -/
abbrev DrinfeldKohnoGSBLie (K : Type*) [CommRing K] (n : ℕ) : Type _ :=
  FreeLieAlgebra K (DKGen n) ⧸
    LieSubmodule.lieSpan K (FreeLieAlgebra K (DKGen n)) (drinfeldKohnoGSBSet K n)

/-- Map sending `t_{ij}` (`i ≠ j`) to `t_{min i j, max i j}` in `DKGen n`. -/
@[expose] def dkFullToGen {n : ℕ} (t : DKFullGen n) : DKGen n :=
  if h : t.1.1 < t.1.2 then dkGen t.1.1 t.1.2 t.2.1 h t.2.2.2.2.1
  else dkGen t.1.2 t.1.1 t.2.2.2.1 (lt_of_le_of_ne (not_lt.mp h) t.2.2.2.2.2.symm) t.2.2.1

/-- Definitional unfolding of `dkFullToGen`. -/
lemma dkFullToGen_def {n : ℕ} (t : DKFullGen n) :
    dkFullToGen t =
      if h : t.1.1 < t.1.2 then dkGen t.1.1 t.1.2 t.2.1 h t.2.2.2.2.1
      else dkGen t.1.2 t.1.1 t.2.2.2.1 (lt_of_le_of_ne (not_lt.mp h) t.2.2.2.2.2.symm)
        t.2.2.1 := rfl

/-- Inclusion sending `t_{ij}` (`i < j`) to `DKFullGen n`. -/
@[expose] def dkGenToFull {n : ℕ} (t : DKGen n) : DKFullGen n :=
  dkFullGen t.1.1 t.1.2 t.2.1 (by have := t.2; omega) (by have := t.2; omega) t.2.2.2
    t.2.2.1.ne

private lemma dkFullToGen_swap {n i j : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n - 1)
    (hj1 : 1 ≤ j) (hjn : j ≤ n - 1) (hij : i ≠ j) :
    dkFullToGen (dkFullGen i j hi1 hin hj1 hjn hij) =
      dkFullToGen (dkFullGen j i hj1 hjn hi1 hin hij.symm) := by
  apply Subtype.ext
  by_cases h : i < j
  · have h' : ¬ j < i := by omega
    simp [dkFullToGen, dkGen, h, h']
  · have h' : j < i := by omega
    simp [dkFullToGen, dkGen, h, h']

private lemma dkFullToGen_dkGenToFull {n : ℕ} (t : DKGen n) :
    dkFullToGen (dkGenToFull t) = t := by
  apply Subtype.ext
  simp [dkFullToGen, dkGenToFull, dkGen, t.2.2.1]

private lemma lieSpan_mkQ_eq_zero {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    (S : Set L) {x : L} (hx : x ∈ LieSubmodule.lieSpan K L S) :
    LieIdeal.mkQ (LieSubmodule.lieSpan K L S) x = 0 := by
  rw [LieIdeal.mkQ_eq_zero]; exact hx

lemma dkFull_symm_mkQ (K : Type*) [CommRing K] {n a b : ℕ}
    (ha1 : 1 ≤ a) (han : a ≤ n - 1) (hb1 : 1 ≤ b) (hbn : b ≤ n - 1) (hab : a ≠ b) :
    let q := LieIdeal.mkQ (LieSubmodule.lieSpan K (FreeLieAlgebra K (DKFullGen n))
      (drinfeldKohnoRelSet K n))
    q (FreeLieAlgebra.of K (dkFullGen a b ha1 han hb1 hbn hab)) =
      q (FreeLieAlgebra.of K (dkFullGen b a hb1 hbn ha1 han hab.symm)) := by
  rw [← sub_eq_zero, ← map_sub]
  exact lieSpan_mkQ_eq_zero _ (LieSubmodule.subset_lieSpan
    (Or.inl ⟨a, b, ha1, han, hb1, hbn, hab, rfl⟩))

lemma dkFull_disj_mkQ (K : Type*) [CommRing K] {n a b c d : ℕ}
    (ha1 : 1 ≤ a) (han : a ≤ n - 1) (hb1 : 1 ≤ b) (hbn : b ≤ n - 1)
    (hc1 : 1 ≤ c) (hcn : c ≤ n - 1) (hd1 : 1 ≤ d) (hdn : d ≤ n - 1)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    let q := LieIdeal.mkQ (LieSubmodule.lieSpan K (FreeLieAlgebra K (DKFullGen n))
      (drinfeldKohnoRelSet K n))
    q ⁅FreeLieAlgebra.of K (dkFullGen a b ha1 han hb1 hbn hab),
      FreeLieAlgebra.of K (dkFullGen c d hc1 hcn hd1 hdn hcd)⁆ = 0 :=
  lieSpan_mkQ_eq_zero _ (LieSubmodule.subset_lieSpan (Or.inr (Or.inl
    ⟨a, b, c, d, ha1, han, hb1, hbn, hc1, hcn, hd1, hdn, hab, hac, had, hbc, hbd, hcd, rfl⟩)))

lemma dkFull_braid_mkQ (K : Type*) [CommRing K] {n a b c : ℕ}
    (ha1 : 1 ≤ a) (han : a ≤ n - 1) (hb1 : 1 ≤ b) (hbn : b ≤ n - 1)
    (hc1 : 1 ≤ c) (hcn : c ≤ n - 1) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let q := LieIdeal.mkQ (LieSubmodule.lieSpan K (FreeLieAlgebra K (DKFullGen n))
      (drinfeldKohnoRelSet K n))
    q ⁅FreeLieAlgebra.of K (dkFullGen a b ha1 han hb1 hbn hab),
      FreeLieAlgebra.of K (dkFullGen a c ha1 han hc1 hcn hac) +
        FreeLieAlgebra.of K (dkFullGen b c hb1 hbn hc1 hcn hbc)⁆ = 0 :=
  lieSpan_mkQ_eq_zero _ (LieSubmodule.subset_lieSpan (Or.inr (Or.inr
    ⟨a, b, c, ha1, han, hb1, hbn, hc1, hcn, hab, hac, hbc, rfl⟩)))

private lemma gsb_disjoint_comm_mkQ (K : Type*) [CommRing K] {n a b c d : ℕ}
    (ha1 : 1 ≤ a) (hab : a < b) (hbn : b ≤ n - 1)
    (hc1 : 1 ≤ c) (hcd : c < d) (hdn : d ≤ n - 1)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    LieIdeal.mkQ (LieSubmodule.lieSpan K (FreeLieAlgebra K (DKGen n)) (drinfeldKohnoGSBSet K n))
      ⁅FreeLieAlgebra.of K (dkGen a b ha1 hab hbn),
        FreeLieAlgebra.of K (dkGen c d hc1 hcd hdn)⁆ = 0 := by
  rcases lt_or_gt_of_ne hac with hlt | hgt
  · have hmem : dkRelOne K c d a b hc1 hcd hdn ha1 hab hbn ∈ drinfeldKohnoGSBSet K n :=
      dkRelOne_mem_drinfeldKohnoGSBSet hc1 hcd hdn ha1 hab hbn hlt hbc hbd
    have h0 := lieSpan_mkQ_eq_zero (drinfeldKohnoGSBSet K n)
      (LieSubmodule.subset_lieSpan (R := K) hmem)
    rw [dkRelOne, LieHom.map_lie] at h0
    rw [LieHom.map_lie, ← lie_skew, h0, neg_zero]
  · have hmem : dkRelOne K a b c d ha1 hab hbn hc1 hcd hdn ∈ drinfeldKohnoGSBSet K n :=
      dkRelOne_mem_drinfeldKohnoGSBSet ha1 hab hbn hc1 hcd hdn hgt had.symm hbd.symm
    exact lieSpan_mkQ_eq_zero (drinfeldKohnoGSBSet K n)
      (LieSubmodule.subset_lieSpan (R := K) hmem)

private lemma gsb_inf_braid_sorted (K : Type*) [CommRing K] {n a b c : ℕ}
    (ha1 : 1 ≤ a) (hab : a < b) (hbc : b < c) (hcn : c ≤ n - 1) :
    let q := LieIdeal.mkQ (LieSubmodule.lieSpan K (FreeLieAlgebra K (DKGen n))
      (drinfeldKohnoGSBSet K n))
    let tab := q (FreeLieAlgebra.of K (dkGen a b ha1 hab (by omega)))
    let tac := q (FreeLieAlgebra.of K (dkGen a c ha1 (hab.trans hbc) hcn))
    let tbc := q (FreeLieAlgebra.of K (dkGen b c (by omega) hbc hcn))
    ⁅tab, tac + tbc⁆ = 0 ∧ ⁅tac, tab + tbc⁆ = 0 ∧ ⁅tbc, tab + tac⁆ = 0 := by
  intro q tab tac tbc
  have hmem2 : dkRelTwo K a b c ha1 hab hbc hcn ∈ drinfeldKohnoGSBSet K n :=
    dkRelTwo_mem_drinfeldKohnoGSBSet ha1 hab hbc hcn
  have hmem3 : dkRelThree K a b c ha1 hab hbc hcn ∈ drinfeldKohnoGSBSet K n :=
    dkRelThree_mem_drinfeldKohnoGSBSet ha1 hab hbc hcn
  have h2 := lieSpan_mkQ_eq_zero (drinfeldKohnoGSBSet K n)
    (LieSubmodule.subset_lieSpan (R := K) hmem2)
  have h3 := lieSpan_mkQ_eq_zero (drinfeldKohnoGSBSet K n)
    (LieSubmodule.subset_lieSpan (R := K) hmem3)
  simp only [dkRelTwo, dkRelThree, map_add, map_sub, LieHom.map_lie] at h2 h3
  have e2 : ⁅tbc, tab⁆ + ⁅tac, tab⁆ = 0 := h2
  have e3 : ⁅tbc, tac⁆ - ⁅tac, tab⁆ = 0 := h3
  refine ⟨?_, ?_, ?_⟩
  · rw [lie_add, ← lie_skew tab tac, ← lie_skew tab tbc, ← neg_add, add_comm ⁅tac, tab⁆, e2,
      neg_zero]
  · rw [lie_add, ← lie_skew tac tbc, ← sub_eq_add_neg, ← neg_sub, e3, neg_zero]
  · rw [lie_add, show ⁅tbc, tab⁆ + ⁅tbc, tac⁆ =
      (⁅tbc, tab⁆ + ⁅tac, tab⁆) + (⁅tbc, tac⁆ - ⁅tac, tab⁆) by abel, e2, e3, add_zero]

private lemma dkFull_rel_mkQ (K : Type*) [CommRing K] {n : ℕ} (p : FreeLieAlgebra K (DKFullGen n))
    (hp : p ∈ drinfeldKohnoRelSet K n) :
    LieIdeal.mkQ (LieSubmodule.lieSpan K (FreeLieAlgebra K (DKGen n)) (drinfeldKohnoGSBSet K n))
      (FreeLieAlgebra.lift K (fun t ↦ FreeLieAlgebra.of K (dkFullToGen t)) p) = 0 := by
  let J : LieIdeal K (FreeLieAlgebra K (DKGen n)) :=
    LieSubmodule.lieSpan K (FreeLieAlgebra K (DKGen n)) (drinfeldKohnoGSBSet K n)
  let F : FreeLieAlgebra K (DKFullGen n) →ₗ⁅K⁆ DrinfeldKohnoGSBLie K n :=
    LieHom.comp J.mkQ (FreeLieAlgebra.lift K fun t ↦ FreeLieAlgebra.of K (dkFullToGen t))
  change F p = 0
  have hF (t : DKFullGen n) : F (FreeLieAlgebra.of K t) =
      J.mkQ (FreeLieAlgebra.of K (dkFullToGen t)) := by simp [F]
  rcases hp with ⟨i, j, hi1, hin, hj1, hjn, hij, rfl⟩ |
      ⟨i, j, k, l, hi1, hin, hj1, hjn, hk1, hkn, hl1, hln, hij, hik, hil, hjk, hjl, hkl, rfl⟩ |
      ⟨i, j, k, hi1, hin, hj1, hjn, hk1, hkn, hij, hik, hjk, rfl⟩
  · rw [map_sub, hF, hF, dkFullToGen_swap hi1 hin hj1 hjn hij, sub_self]
  · rw [LieHom.map_lie, hF, hF, ← LieHom.map_lie]
    have hgen (a b : ℕ) (ha1 : 1 ≤ a) (han : a ≤ n - 1) (hb1 : 1 ≤ b) (hbn : b ≤ n - 1)
        (hab : a ≠ b) : dkFullToGen (dkFullGen a b ha1 han hb1 hbn hab) =
          dkGen (min a b) (max a b) (le_min ha1 hb1) (min_lt_max.mpr hab) (max_le han hbn) := by
      apply Subtype.ext
      by_cases h : a < b
      · simp [dkFullToGen, dkGen, h, Nat.min_eq_left h.le, Nat.max_eq_right h.le]
      · have h' : b ≤ a := by omega
        simp [dkFullToGen, dkGen, h, Nat.min_eq_right h', Nat.max_eq_left h']
    rw [hgen i j hi1 hin hj1 hjn hij, hgen k l hk1 hkn hl1 hln hkl]
    exact gsb_disjoint_comm_mkQ K (le_min hi1 hj1) (min_lt_max.mpr hij) (max_le hin hjn)
      (le_min hk1 hl1) (min_lt_max.mpr hkl) (max_le hkn hln)
      (by simp only [min_def]; split_ifs <;> omega)
      (by simp only [min_def, max_def]; split_ifs <;> omega)
      (by simp only [min_def, max_def]; split_ifs <;> omega)
      (by simp only [max_def]; split_ifs <;> omega)
  · rw [LieHom.map_lie, map_add, hF, hF, hF]
    have hcase (a b c : ℕ) (ha1 : 1 ≤ a) (han : a ≤ n - 1) (hb1 : 1 ≤ b) (hbn : b ≤ n - 1)
        (hc1 : 1 ≤ c) (hcn : c ≤ n - 1) (hab : a < b) (hac : a ≠ c) (hbc : b ≠ c) :
        ⁅J.mkQ (FreeLieAlgebra.of K (dkFullToGen (dkFullGen a b ha1 han hb1 hbn hab.ne))),
          J.mkQ (FreeLieAlgebra.of K (dkFullToGen (dkFullGen a c ha1 han hc1 hcn hac))) +
          J.mkQ (FreeLieAlgebra.of K (dkFullToGen (dkFullGen b c hb1 hbn hc1 hcn hbc)))⁆ = 0 := by
      have hab_eq : dkFullToGen (dkFullGen a b ha1 han hb1 hbn hab.ne) =
          dkGen a b ha1 hab hbn := Subtype.ext (by simp [dkFullToGen, hab])
      rcases lt_or_gt_of_ne hac with hac_lt | hca_lt
      · rcases lt_or_gt_of_ne hbc with hbc_lt | hcb_lt
        · rw [hab_eq, Subtype.ext (by simp [dkFullToGen, hac_lt] :
            (dkFullToGen (dkFullGen a c ha1 han hc1 hcn hac)).1 = (dkGen a c ha1 hac_lt hcn).1),
            Subtype.ext (by simp [dkFullToGen, hbc_lt] :
              (dkFullToGen (dkFullGen b c hb1 hbn hc1 hcn hbc)).1 = (dkGen b c hb1 hbc_lt hcn).1)]
          exact (gsb_inf_braid_sorted K ha1 hab hbc_lt hcn).1
        · rw [hab_eq, Subtype.ext (by simp [dkFullToGen, hac_lt] :
            (dkFullToGen (dkFullGen a c ha1 han hc1 hcn hac)).1 = (dkGen a c ha1 hac_lt hcn).1),
            Subtype.ext (by simp [dkFullToGen, show ¬ b < c by omega] :
              (dkFullToGen (dkFullGen b c hb1 hbn hc1 hcn hbc)).1 = (dkGen c b hc1 hcb_lt hbn).1)]
          exact (gsb_inf_braid_sorted K ha1 hac_lt hcb_lt hbn).2.1
      · have hca_lt' : c < a := hca_lt
        rw [hab_eq, Subtype.ext (by simp [dkFullToGen, show ¬ a < c by omega] :
          (dkFullToGen (dkFullGen a c ha1 han hc1 hcn hac)).1 = (dkGen c a hc1 hca_lt' han).1),
          Subtype.ext (by simp [dkFullToGen, show ¬ b < c by omega] :
            (dkFullToGen (dkFullGen b c hb1 hbn hc1 hcn hbc)).1 =
              (dkGen c b hc1 (hca_lt'.trans hab) hbn).1)]
        exact (gsb_inf_braid_sorted K hc1 hca_lt' hab hbn).2.2
    rcases lt_or_gt_of_ne hij with hij_lt | hji_lt
    · exact hcase i j k hi1 hin hj1 hjn hk1 hkn hij_lt hik hjk
    · rw [dkFullToGen_swap hi1 hin hj1 hjn hij, add_comm]
      exact hcase j i k hj1 hjn hi1 hin hk1 hkn hji_lt hjk hik

private lemma dkGSB_rel_mkQ (K : Type*) [CommRing K] {n : ℕ} (p : FreeLieAlgebra K (DKGen n))
    (hp : p ∈ drinfeldKohnoGSBSet K n) :
    LieIdeal.mkQ (LieSubmodule.lieSpan K (FreeLieAlgebra K (DKFullGen n)) (drinfeldKohnoRelSet K n))
      (FreeLieAlgebra.lift K (fun t ↦ FreeLieAlgebra.of K (dkGenToFull t)) p) = 0 := by
  let I : LieIdeal K (FreeLieAlgebra K (DKFullGen n)) :=
    LieSubmodule.lieSpan K (FreeLieAlgebra K (DKFullGen n)) (drinfeldKohnoRelSet K n)
  let G : FreeLieAlgebra K (DKGen n) →ₗ⁅K⁆ DrinfeldKohnoLie K n :=
    LieHom.comp I.mkQ (FreeLieAlgebra.lift K fun t ↦ FreeLieAlgebra.of K (dkGenToFull t))
  change G p = 0
  have hG (t : DKGen n) :
      G (FreeLieAlgebra.of K t) = I.mkQ (FreeLieAlgebra.of K (dkGenToFull t)) := by simp [G]
  rcases hp with ⟨i, j, k, l, hi1, hij, hjn, hk1, hkl, hln, hki, hli, hlj, rfl⟩ |
      ⟨i, j, k, hi1, hij, hjk, hkn, rfl⟩ | ⟨i, j, k, hi1, hij, hjk, hkn, rfl⟩
  · rw [dkRelOne, LieHom.map_lie, hG, hG, ← LieHom.map_lie]
    exact dkFull_disj_mkQ K hi1 (by omega) (by omega) hjn hk1 (by omega) (by omega) hln
      hij.ne hki.ne' hli.symm (by omega) hlj.symm hkl.ne
  · rw [dkRelTwo, map_add, LieHom.map_lie, LieHom.map_lie, hG, hG, hG]
    set tij := I.mkQ (FreeLieAlgebra.of K
      (dkFullGen i j hi1 (by omega) (by omega) (by omega) hij.ne))
    set tik := I.mkQ (FreeLieAlgebra.of K
      (dkFullGen i k hi1 (by omega) (by omega) hkn (hij.trans hjk).ne))
    set tjk := I.mkQ (FreeLieAlgebra.of K
      (dkFullGen j k (by omega) (by omega) (by omega) hkn hjk.ne))
    have hb : ⁅tij, tik + tjk⁆ = 0 := dkFull_braid_mkQ K hi1 (by omega) (by omega)
      (by omega) (by omega) hkn hij.ne (hij.trans hjk).ne hjk.ne
    rw [lie_add, ← lie_skew tij tjk, ← lie_skew tij tik] at hb
    change ⁅tjk, tij⁆ + ⁅tik, tij⁆ = 0
    rw [← neg_eq_zero]; convert hb using 1; abel
  · rw [dkRelThree, map_sub, LieHom.map_lie, LieHom.map_lie, hG, hG, hG]
    set tij := I.mkQ (FreeLieAlgebra.of K
      (dkFullGen i j hi1 (by omega) (by omega) (by omega) hij.ne))
    set tik := I.mkQ (FreeLieAlgebra.of K
      (dkFullGen i k hi1 (by omega) (by omega) hkn (hij.trans hjk).ne))
    set tjk := I.mkQ (FreeLieAlgebra.of K
      (dkFullGen j k (by omega) (by omega) (by omega) hkn hjk.ne))
    have hb : ⁅tik, tij + I.mkQ (FreeLieAlgebra.of K (dkFullGen k j (by omega) hkn
        (by omega) (by omega) hjk.ne.symm))⁆ = 0 := dkFull_braid_mkQ K hi1 (by omega)
      (by omega) hkn (by omega) (by omega) (hij.trans hjk).ne hij.ne hjk.ne.symm
    have hkj : I.mkQ (FreeLieAlgebra.of K (dkFullGen k j (by omega) hkn (by omega) (by omega)
        hjk.ne.symm)) = tjk := dkFull_symm_mkQ K (by omega) hkn (by omega) (by omega) hjk.ne.symm
    rw [hkj, lie_add, ← lie_skew tik tjk] at hb
    change ⁅tjk, tik⁆ - ⁅tik, tij⁆ = 0
    rw [← neg_eq_zero, neg_sub, sub_eq_add_neg, add_comm]
    rwa [add_comm] at hb

/-- Canonical Lie algebra isomorphism between `DrinfeldKohnoLie K n` and `DrinfeldKohnoGSBLie K n`,
valid over every commutative ring `K` and for every `n : ℕ`. -/
noncomputable def drinfeldKohnoEquiv (K : Type*) [CommRing K] (n : ℕ) :
    DrinfeldKohnoLie K n ≃ₗ⁅K⁆ DrinfeldKohnoGSBLie K n :=
  let I : LieIdeal K (FreeLieAlgebra K (DKFullGen n)) :=
    LieSubmodule.lieSpan K (FreeLieAlgebra K (DKFullGen n)) (drinfeldKohnoRelSet K n)
  let J : LieIdeal K (FreeLieAlgebra K (DKGen n)) :=
    LieSubmodule.lieSpan K (FreeLieAlgebra K (DKGen n)) (drinfeldKohnoGSBSet K n)
  let fwdRaw : FreeLieAlgebra K (DKFullGen n) →ₗ⁅K⁆ DrinfeldKohnoGSBLie K n :=
    LieHom.comp J.mkQ (FreeLieAlgebra.lift K fun t ↦ FreeLieAlgebra.of K (dkFullToGen t))
  let bwdRaw : FreeLieAlgebra K (DKGen n) →ₗ⁅K⁆ DrinfeldKohnoLie K n :=
    LieHom.comp I.mkQ (FreeLieAlgebra.lift K fun t ↦ FreeLieAlgebra.of K (dkGenToFull t))
  let fwd : DrinfeldKohnoLie K n →ₗ⁅K⁆ DrinfeldKohnoGSBLie K n :=
    I.liftQ fwdRaw (LieSubmodule.lieSpan_le.mpr fun p hp ↦ dkFull_rel_mkQ K p hp)
  let bwd : DrinfeldKohnoGSBLie K n →ₗ⁅K⁆ DrinfeldKohnoLie K n :=
    J.liftQ bwdRaw (LieSubmodule.lieSpan_le.mpr fun p hp ↦ dkGSB_rel_mkQ K p hp)
  have h1 : ∀ x, bwd (fwd x) = x := by
    intro x
    induction x using Submodule.Quotient.induction_on with | _ p =>
    have hid : bwd.comp (fwd.comp I.mkQ) = I.mkQ := by
      apply FreeLieAlgebra.hom_ext; intro t
      simp only [LieHom.comp_apply, LieIdeal.mkQ_apply]
      change bwd (fwd (I.mkQ (FreeLieAlgebra.of K t))) = I.mkQ (FreeLieAlgebra.of K t)
      simp only [fwd, bwd, fwdRaw, bwdRaw, LieIdeal.liftQ_apply, LieIdeal.mkQ_apply,
        LieHom.comp_apply, FreeLieAlgebra.lift_of_apply]
      rcases lt_or_gt_of_ne t.2.2.2.2.2 with hlt | hgt
      · rw [Subtype.ext (by simp [dkGenToFull, dkFullToGen, hlt] :
          (dkGenToFull (dkFullToGen t)).1 = t.1)]
      · have hswap : dkGenToFull (dkFullToGen t) =
            dkFullGen t.1.2 t.1.1 t.2.2.2.1 t.2.2.2.2.1 t.2.1 t.2.2.1 t.2.2.2.2.2.symm :=
          Subtype.ext (by simp [dkGenToFull, dkFullToGen, show ¬ t.1.1 < t.1.2 by omega])
        rw [hswap]
        exact (dkFull_symm_mkQ K t.2.2.2.1 t.2.2.2.2.1 t.2.1 t.2.2.1 t.2.2.2.2.2.symm).trans rfl
    exact LieHom.congr_fun hid p
  have h2 : ∀ y, fwd (bwd y) = y := by
    intro y
    induction y using Submodule.Quotient.induction_on with | _ p =>
    have hid : fwd.comp (bwd.comp J.mkQ) = J.mkQ := by
      apply FreeLieAlgebra.hom_ext; intro t
      simp only [LieHom.comp_apply, LieIdeal.mkQ_apply]
      change fwd (bwd (J.mkQ (FreeLieAlgebra.of K t))) = J.mkQ (FreeLieAlgebra.of K t)
      simp only [fwd, bwd, fwdRaw, bwdRaw, LieIdeal.liftQ_apply, LieIdeal.mkQ_apply,
        LieHom.comp_apply, FreeLieAlgebra.lift_of_apply, dkFullToGen_dkGenToFull]
    exact LieHom.congr_fun hid p
  { fwd with invFun := bwd, left_inv := h1, right_inv := h2 }

lemma drinfeldKohnoEquiv_mkQ_of {K : Type*} [CommRing K] {n : ℕ} (t : DKFullGen n) :
    drinfeldKohnoEquiv K n
      (LieIdeal.mkQ (LieSubmodule.lieSpan K (FreeLieAlgebra K (DKFullGen n))
        (drinfeldKohnoRelSet K n)) (FreeLieAlgebra.of K t)) =
      LieIdeal.mkQ (LieSubmodule.lieSpan K (FreeLieAlgebra K (DKGen n))
        (drinfeldKohnoGSBSet K n)) (FreeLieAlgebra.of K (dkFullToGen t)) := by
  dsimp only [drinfeldKohnoEquiv]
  change (LieIdeal.liftQ _ _ _) (LieIdeal.mkQ _ _) = _
  simp only [LieIdeal.liftQ_apply, LieIdeal.mkQ_apply, LieHom.comp_apply,
    FreeLieAlgebra.lift_of_apply]

lemma drinfeldKohnoEquiv_symm_mkQ_of {K : Type*} [CommRing K] {n : ℕ} (t : DKGen n) :
    (drinfeldKohnoEquiv K n).symm
      (LieIdeal.mkQ (LieSubmodule.lieSpan K (FreeLieAlgebra K (DKGen n))
        (drinfeldKohnoGSBSet K n)) (FreeLieAlgebra.of K t)) =
      LieIdeal.mkQ (LieSubmodule.lieSpan K (FreeLieAlgebra K (DKFullGen n))
        (drinfeldKohnoRelSet K n)) (FreeLieAlgebra.of K (dkGenToFull t)) := by
  dsimp only [drinfeldKohnoEquiv]
  change (LieIdeal.liftQ _ _ _) (LieIdeal.mkQ _ _) = _
  simp only [LieIdeal.liftQ_apply, LieIdeal.mkQ_apply, LieHom.comp_apply,
    FreeLieAlgebra.lift_of_apply]

end GeneratorsAndPresentation

end Papers.arxiv_1305_4546

end
