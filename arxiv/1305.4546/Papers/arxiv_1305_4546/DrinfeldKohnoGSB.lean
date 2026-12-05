module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqun Chen, Yu Li, Qingyan Tang,
   "Gr\"obner-Shirshov bases for some Lie algebras", arXiv:1305.4546,
   https://arxiv.org/abs/1305.4546. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.Lie.LyndonShirshov.SingletonReduction
public import Papers.arxiv_1305_4546.DrinfeldKohnoDefs

import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Tactic.NoncommRing

/-!
# Gröbner–Shirshov Basis for the Drinfeld–Kohno Lie Algebra (`Theorem t1`)

Proof of Theorem `t1` from Section 4 of Yuqun Chen, Yu Li, and Qingyan Tang,
"Gr\"obner-Shirshov bases for some Lie algebras" (`arXiv:1305.4546`): over any nontrivial
commutative ring `K` (and in particular over `ℤ`), `drinfeldKohnoGSBSet K n` is a Lie
Gröbner–Shirshov basis in `FreeLieAlgebra K (DKGen n)` with respect to `DegLex`, verifying all
inclusion compositions and all nine intersection compositions `(1..3) ∧ (1..3)`.

## Main declarations

- `isLieMonicSet_drinfeldKohnoGSBSet`, `isLieGrobnerShirshovBasis_drinfeldKohnoGSBSet`,
  `isLieGrobnerShirshovBasis_drinfeldKohnoGSBSet_int`.

## Source correspondence

`main.tex`, Theorem `\label{t1}` (lines 418–548).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1305_4546

open scoped FreeMonoid.DegLex

/-! ### Gröbner–Shirshov basis theorem (`Theorem t1`) -/

section GrobnerShirshovBasis

private lemma two_letter_degLex_lt {X : Type*} [LinearOrder X] {a b c d : X}
    (h : a < c ∨ (a = c ∧ b < d)) :
    FreeMonoid.of a * FreeMonoid.of b < FreeMonoid.of c * FreeMonoid.of d := by
  rw [FreeLieAlgebra.degLex_lt_iff_toDegLex_lt, FreeMonoid.DegLex.lt_iff]
  refine Or.inr ⟨by simp, ?_⟩
  simp only [FreeMonoid.ofDegLex_toDegLex, FreeMonoid.toList_mul, FreeMonoid.toList_of,
    List.singleton_append]
  rcases h with hac | ⟨rfl, hbd⟩
  · exact List.Lex.rel hac
  · exact List.Lex.cons (List.Lex.rel hbd)

private lemma three_letter_degLex_lt {X : Type*} [LinearOrder X] {a b c x y z : X} :
    FreeMonoid.of a * FreeMonoid.of b * FreeMonoid.of c <
      FreeMonoid.of x * FreeMonoid.of y * FreeMonoid.of z ↔
      a < x ∨ (a = x ∧ (b < y ∨ (b = y ∧ c < z))) := by
  rw [FreeLieAlgebra.degLex_lt_iff_toDegLex_lt, FreeMonoid.DegLex.lt_iff]
  simp only [FreeMonoid.ofDegLex_toDegLex, FreeMonoid.toList_mul, FreeMonoid.toList_of,
    List.cons_append, List.nil_append, List.length_cons, lt_self_iff_false, true_and, false_or]
  constructor
  · intro h
    cases h with
    | rel hax => exact Or.inl hax
    | cons h1 => cases h1 with
      | rel hby => exact Or.inr ⟨rfl, Or.inl hby⟩
      | cons h2 => cases h2 with
        | rel hcz => exact Or.inr ⟨rfl, Or.inr ⟨rfl, hcz⟩⟩
        | cons h3 => cases h3
  · rintro (hax | ⟨rfl, hby | ⟨rfl, hcz⟩⟩)
    · exact List.Lex.rel hax
    · exact List.Lex.cons (List.Lex.rel hby)
    · exact List.Lex.cons (List.Lex.cons (List.Lex.rel hcz))

private lemma isLexDescending_of_lt {X : Type*} [LinearOrder X] {a b : X} (hba : b < a) :
    (FreeMagma.of a * FreeMagma.of b).IsLexDescending :=
  (FreeMagma.isLexDescending_mul _ _).mpr ⟨trivial, trivial, FreeMonoid.isALSW_of a,
    FreeMonoid.isALSW_of b, by
      rw [FreeMagma.yield_of, FreeMagma.yield_of]
      simpa only [mul_one] using
        FreeMonoid.toShirshovLex_of_mul_lt_of_mul_iff (u := 1) (v := 1).mpr (Or.inl hba)⟩

private lemma leadingWord_bracket_add_smul {K X : Type*} [CommRing K] [Nontrivial K]
    [LinearOrder X] {a b d e : X} (hba : b < a) (_hed : e < d) (hda : d < a) (hea : e < a)
    (c : K) :
    let f := ⁅FreeLieAlgebra.of K a, FreeLieAlgebra.of K b⁆ +
      c • ⁅FreeLieAlgebra.of K d, FreeLieAlgebra.of K e⁆
    (FreeLieAlgebra.toMonoidAlgebra K f).IsMonicPoly ∧
      ∃ hf : FreeLieAlgebra.toMonoidAlgebra K f ≠ 0,
        (FreeLieAlgebra.toMonoidAlgebra K f).leadingWord hf =
          FreeMonoid.of a * FreeMonoid.of b := by
  intro f
  set t₁ := FreeMagma.of a * FreeMagma.of b; set t₂ := FreeMagma.of d * FreeMagma.of e
  have hlex₁ := isLexDescending_of_lt hba
  have hf₁ : TauCeti.FreeLieAlgebra.word K t₁ = ⁅FreeLieAlgebra.of K a, FreeLieAlgebra.of K b⁆ := by
    simp [t₁, TauCeti.FreeLieAlgebra.word_mul, TauCeti.FreeLieAlgebra.word_of]
  have hf₂ : TauCeti.FreeLieAlgebra.word K t₂ = ⁅FreeLieAlgebra.of K d, FreeLieAlgebra.of K e⁆ := by
    simp [t₂, TauCeti.FreeLieAlgebra.word_mul, TauCeti.FreeLieAlgebra.word_of]
  have hsup₂ : ∀ z ∈ (FreeLieAlgebra.toMonoidAlgebra K (c •
      ⁅FreeLieAlgebra.of K d, FreeLieAlgebra.of K e⁆)).coeff.support,
      z < FreeMonoid.of a * FreeMonoid.of b := by
    intro z hz; rw [map_smul, MonoidAlgebra.coeff_smul] at hz
    have hz' := Finsupp.support_smul hz
    rw [← hf₂, FreeLieAlgebra.toMonoidAlgebra_word, FreeMagma.commutatorEval_mul,
      FreeMagma.commutatorEval_of, FreeMagma.commutatorEval_of,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single] at hz'
    rcases Finset.mem_union.mp (Finsupp.support_sub hz') with hz₁ | hz₂
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hz₁)]
      exact two_letter_degLex_lt (Or.inl hda)
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hz₂)]
      exact two_letter_degLex_lt (Or.inl hea)
  have hczero : (FreeLieAlgebra.toMonoidAlgebra K (c •
      ⁅FreeLieAlgebra.of K d, FreeLieAlgebra.of K e⁆)).coeff
      (FreeMonoid.of a * FreeMonoid.of b) = 0 := by
    by_contra hne; exact lt_irrefl _ (hsup₂ _ (Finsupp.mem_support_iff.mpr hne))
  have hcf : (FreeLieAlgebra.toMonoidAlgebra K f).coeff
      (FreeMonoid.of a * FreeMonoid.of b) = 1 := by
    simp only [f, map_add, MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, hczero,
      add_zero, ← hf₁]
    simpa [t₁] using FreeLieAlgebra.coeff_toMonoidAlgebra_word_self K hlex₁
  have hne : FreeLieAlgebra.toMonoidAlgebra K f ≠ 0 := fun h0 ↦ by
    rw [h0, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcf; exact one_ne_zero hcf.symm
  have hlw : (FreeLieAlgebra.toMonoidAlgebra K f).leadingWord hne =
      FreeMonoid.of a * FreeMonoid.of b := by
    rw [MonoidAlgebra.leadingWord_eq_iff]
    refine ⟨Finsupp.mem_support_iff.mpr (hcf ▸ one_ne_zero), fun z hz ↦ ?_⟩
    rw [map_add] at hz
    rcases Finset.mem_union.mp (Finsupp.support_add hz) with hz₁ | hz₂
    · rw [← hf₁] at hz₁
      have hle := FreeLieAlgebra.toDegLex_le_of_mem_support_toMonoidAlgebra_word K hlex₁ hz₁
      rw [← not_lt, FreeLieAlgebra.degLex_lt_iff_toDegLex_lt]; simpa [t₁] using hle.not_gt
    · exact (hsup₂ z hz₂).le
  refine ⟨MonoidAlgebra.isMonicPoly_iff.mpr ⟨hne, ?_⟩, hne, hlw⟩
  rw [MonoidAlgebra.leadingCoeff_def, hlw, hcf]

lemma dkRelOne_monic {K : Type*} [CommRing K] [Nontrivial K] {n i j k l : ℕ}
    (hi1 : 1 ≤ i) (hij : i < j) (hjn : j ≤ n - 1) (hk1 : 1 ≤ k) (hkl : k < l)
    (hln : l ≤ n - 1) (hki : k < i) :
    let f := dkRelOne K i j k l hi1 hij hjn hk1 hkl hln
    (FreeLieAlgebra.toMonoidAlgebra K f).IsMonicPoly ∧
      ∃ hf : FreeLieAlgebra.toMonoidAlgebra K f ≠ 0,
        (FreeLieAlgebra.toMonoidAlgebra K f).leadingWord hf =
          FreeMonoid.of (dkGen i j hi1 hij hjn) * FreeMonoid.of (dkGen k l hk1 hkl hln) := by
  intro f
  have hlt : dkGen k l hk1 hkl hln < dkGen i j hi1 hij hjn := dkGen_lt_iff.mpr (Or.inl hki)
  have hlex := isLexDescending_of_lt hlt
  have hf_eq : TauCeti.FreeLieAlgebra.word K
      (FreeMagma.of (dkGen i j hi1 hij hjn) * FreeMagma.of (dkGen k l hk1 hkl hln)) = f := by
    simp [f, dkRelOne_def, TauCeti.FreeLieAlgebra.word_mul, TauCeti.FreeLieAlgebra.word_of]
  have hne : FreeLieAlgebra.toMonoidAlgebra K f ≠ 0 := by
    rw [← hf_eq]; exact FreeLieAlgebra.toMonoidAlgebra_word_ne_zero (R := K) hlex
  refine ⟨?_, hne, ?_⟩
  · rw [← hf_eq]; exact FreeLieAlgebra.isMonicPoly_toMonoidAlgebra_word (R := K) hlex
  · have hne' : FreeLieAlgebra.toMonoidAlgebra K (TauCeti.FreeLieAlgebra.word K
        (FreeMagma.of (dkGen i j hi1 hij hjn) * FreeMagma.of (dkGen k l hk1 hkl hln))) ≠ 0 := by
      rwa [hf_eq]
    simpa [hf_eq] using FreeLieAlgebra.leadingWord_toMonoidAlgebra_word (R := K) hlex hne'

lemma dkRelTwo_monic {K : Type*} [CommRing K] [Nontrivial K] {n i j k : ℕ}
    (hi1 : 1 ≤ i) (hij : i < j) (hjk : j < k) (hkn : k ≤ n - 1) :
    let f := dkRelTwo K i j k hi1 hij hjk hkn
    (FreeLieAlgebra.toMonoidAlgebra K f).IsMonicPoly ∧
      ∃ hf : FreeLieAlgebra.toMonoidAlgebra K f ≠ 0,
        (FreeLieAlgebra.toMonoidAlgebra K f).leadingWord hf =
          FreeMonoid.of (dkGen j k (by omega) hjk hkn) *
            FreeMonoid.of (dkGen i j hi1 hij (by omega)) := by
  have h1 : dkGen i j hi1 hij (by omega) < dkGen j k (by omega) hjk hkn :=
    dkGen_lt_iff.mpr (Or.inl hij)
  have h2 : dkGen i j hi1 hij (by omega) < dkGen i k hi1 (hij.trans hjk) hkn :=
    dkGen_lt_iff.mpr (Or.inr ⟨rfl, hjk⟩)
  have h3 : dkGen i k hi1 (hij.trans hjk) hkn < dkGen j k (by omega) hjk hkn :=
    dkGen_lt_iff.mpr (Or.inl hij)
  simpa only [dkRelTwo_def, one_smul] using leadingWord_bracket_add_smul h1 h2 h3 h1 (1 : K)

lemma dkRelThree_monic {K : Type*} [CommRing K] [Nontrivial K] {n i j k : ℕ}
    (hi1 : 1 ≤ i) (hij : i < j) (hjk : j < k) (hkn : k ≤ n - 1) :
    let f := dkRelThree K i j k hi1 hij hjk hkn
    (FreeLieAlgebra.toMonoidAlgebra K f).IsMonicPoly ∧
      ∃ hf : FreeLieAlgebra.toMonoidAlgebra K f ≠ 0,
        (FreeLieAlgebra.toMonoidAlgebra K f).leadingWord hf =
          FreeMonoid.of (dkGen j k (by omega) hjk hkn) *
            FreeMonoid.of (dkGen i k hi1 (hij.trans hjk) hkn) := by
  have h1 : dkGen i k hi1 (hij.trans hjk) hkn < dkGen j k (by omega) hjk hkn :=
    dkGen_lt_iff.mpr (Or.inl hij)
  have h2 : dkGen i j hi1 hij (by omega) < dkGen i k hi1 (hij.trans hjk) hkn :=
    dkGen_lt_iff.mpr (Or.inr ⟨rfl, hjk⟩)
  have h3 : dkGen i j hi1 hij (by omega) < dkGen j k (by omega) hjk hkn :=
    dkGen_lt_iff.mpr (Or.inl hij)
  simpa only [dkRelThree_def, neg_one_smul, ← sub_eq_add_neg] using
    leadingWord_bracket_add_smul h1 h2 h1 h3 (-1 : K)

/-- Over any nontrivial commutative ring `K`, every relation in `drinfeldKohnoGSBSet K n` is
`DegLex`-monic. -/
theorem isLieMonicSet_drinfeldKohnoGSBSet (K : Type*) [CommRing K] [Nontrivial K] (n : ℕ) :
    FreeLieAlgebra.IsLieMonicSet K (drinfeldKohnoGSBSet K n) := by
  rintro _ (⟨i, j, k, l, hi1, hij, hjn, hk1, hkl, hln, hki, _, _, rfl⟩ |
      ⟨i, j, k, hi1, hij, hjk, hkn, rfl⟩ | ⟨i, j, k, hi1, hij, hjk, hkn, rfl⟩)
  · exact (dkRelOne_monic hi1 hij hjn hk1 hkl hln hki).1
  · exact (dkRelTwo_monic hi1 hij hjk hkn).1
  · exact (dkRelThree_monic hi1 hij hjk hkn).1

lemma leadingWord_of_mem_drinfeldKohnoGSBSet {K : Type*} [CommRing K] [Nontrivial K]
    {n : ℕ} {s : FreeLieAlgebra K (DKGen n)} (hsS : s ∈ drinfeldKohnoGSBSet K n)
    (hs : FreeLieAlgebra.toMonoidAlgebra K s ≠ 0) :
    ∃ (x y : DKGen n) (_hyx : y < x) (hyx1 : y.1.1 < x.1.1),
      (FreeLieAlgebra.toMonoidAlgebra K s).leadingWord hs = FreeMonoid.of x * FreeMonoid.of y ∧
      ((y.1.2 ≠ x.1.1 ∧ y.1.2 ≠ x.1.2 ∧
        s = ⁅FreeLieAlgebra.of K x, FreeLieAlgebra.of K y⁆) ∨
       (y.1.2 = x.1.1 ∧
        s = dkRelTwo K y.1.1 x.1.1 x.1.2 y.2.1 (by have := y.2; have := x.2; omega)
          x.2.2.1 x.2.2.2) ∨
       (y.1.2 = x.1.2 ∧
        s = dkRelThree K y.1.1 x.1.1 x.1.2 y.2.1 (by have := y.2; have := x.2; omega)
          x.2.2.1 x.2.2.2)) := by
  rcases hsS with ⟨i, j, k, l, hi1, hij, hjn, hk1, hkl, hln, hki, hli, hlj, rfl⟩ |
      ⟨i, j, k, hi1, hij, hjk, hkn, rfl⟩ | ⟨i, j, k, hi1, hij, hjk, hkn, rfl⟩
  · obtain ⟨_, _, hlw⟩ := dkRelOne_monic (K := K) hi1 hij hjn hk1 hkl hln hki
    exact ⟨dkGen i j hi1 hij hjn, dkGen k l hk1 hkl hln, dkGen_lt_iff.mpr (Or.inl hki), hki,
      hlw, Or.inl ⟨hli, hlj, rfl⟩⟩
  · obtain ⟨_, _, hlw⟩ := dkRelTwo_monic (K := K) hi1 hij hjk hkn
    exact ⟨dkGen j k (by omega) hjk hkn, dkGen i j hi1 hij (by omega),
      dkGen_lt_iff.mpr (Or.inl hij), hij, hlw, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · obtain ⟨_, _, hlw⟩ := dkRelThree_monic (K := K) hi1 hij hjk hkn
    exact ⟨dkGen j k (by omega) hjk hkn, dkGen i k hi1 (hij.trans hjk) hkn,
      dkGen_lt_iff.mpr (Or.inl hij), hij, hlw, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

private lemma eq_of_leadingWord_eq_drinfeldKohnoGSBSet {K : Type*} [CommRing K] [Nontrivial K]
    {n : ℕ} {f g : FreeLieAlgebra K (DKGen n)} (hfS : f ∈ drinfeldKohnoGSBSet K n)
    (hf : FreeLieAlgebra.toMonoidAlgebra K f ≠ 0) (hgS : g ∈ drinfeldKohnoGSBSet K n)
    (hg : FreeLieAlgebra.toMonoidAlgebra K g ≠ 0)
    (heq : (FreeLieAlgebra.toMonoidAlgebra K f).leadingWord hf =
      (FreeLieAlgebra.toMonoidAlgebra K g).leadingWord hg) : f = g := by
  obtain ⟨x₁, y₁, _, _, hlw₁, hc₁⟩ := leadingWord_of_mem_drinfeldKohnoGSBSet hfS hf
  obtain ⟨x₂, y₂, _, _, hlw₂, hc₂⟩ := leadingWord_of_mem_drinfeldKohnoGSBSet hgS hg
  have hlist := congrArg FreeMonoid.toList (hlw₁.symm.trans (heq.trans hlw₂))
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
    List.cons.injEq, and_true] at hlist
  rcases hlist with ⟨rfl, rfl⟩
  have hyx : y₁.1.1 < y₁.1.2 := y₁.2.2.1; have hxx : x₁.1.1 < x₁.1.2 := x₁.2.2.1
  rcases hc₁ with ⟨h1, h2, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
    rcases hc₂ with ⟨g1, g2, rfl⟩ | ⟨g1, rfl⟩ | ⟨g1, rfl⟩
  · rfl
  · exact False.elim (h1 g1)
  · exact False.elim (h2 g1)
  · exact False.elim (g1 h1)
  · rfl
  · exact False.elim (by omega)
  · exact False.elim (g2 h1)
  · exact False.elim (by omega)
  · rfl

private lemma gsb_rel_triv {K : Type*} [CommRing K] {n : ℕ}
    {s : FreeLieAlgebra K (DKGen n)} (hsS : s ∈ drinfeldKohnoGSBSet K n)
    (hm : (FreeLieAlgebra.toMonoidAlgebra K s).IsMonicPoly) {u v c x y z : DKGen n}
    (hlw : (FreeLieAlgebra.toMonoidAlgebra K s).leadingWord hm.ne_zero =
      FreeMonoid.of u * FreeMonoid.of v)
    (h1 : u.1.1 < x.1.1 ∨ (u = x ∧ v.1.1 < y.1.1)) (h2 : c.1.1 < x.1.1) :
    ⁅s, FreeLieAlgebra.of K c⁆ ∈ FreeLieAlgebra.lieTrivialMod K (drinfeldKohnoGSBSet K n)
      (FreeMonoid.of x * FreeMonoid.of y * FreeMonoid.of z) := by
  let w := FreeMonoid.of x * FreeMonoid.of y * FreeMonoid.of z
  have hw1 : (FreeLieAlgebra.toMonoidAlgebra K s).leadingWord hm.ne_zero * FreeMonoid.of c < w := by
    rw [hlw, three_letter_degLex_lt]
    rcases h1 with hx | ⟨rfl, hy⟩
    · exact Or.inl (dkGen_lt_iff.mpr (Or.inl hx))
    · exact Or.inr ⟨rfl, Or.inl (dkGen_lt_iff.mpr (Or.inl hy))⟩
  have hw2 : FreeMonoid.of c * (FreeLieAlgebra.toMonoidAlgebra K s).leadingWord hm.ne_zero < w := by
    rw [hlw, ← mul_assoc, three_letter_degLex_lt]; exact Or.inl (dkGen_lt_iff.mpr (Or.inl h2))
  have hs_mem : ⁅s, FreeLieAlgebra.of K c⁆ ∈
      LieSubmodule.lieSpan K (FreeLieAlgebra K (DKGen n)) {s} := by
    rw [← lie_skew]
    exact (LieSubmodule.lieSpan K (FreeLieAlgebra K (DKGen n)) {s}).neg_mem
      (LieSubmodule.lie_mem _ (LieSubmodule.subset_lieSpan rfl))
  have hlt : ⁅s, FreeLieAlgebra.of K c⁆ = 0 ∨
      ∃ hne : FreeLieAlgebra.toMonoidAlgebra K ⁅s, FreeLieAlgebra.of K c⁆ ≠ 0,
        (FreeLieAlgebra.toMonoidAlgebra K ⁅s, FreeLieAlgebra.of K c⁆).leadingWord hne < w := by
    by_cases hp0 : ⁅s, FreeLieAlgebra.of K c⁆ = 0
    · exact Or.inl hp0
    · refine Or.inr ⟨FreeLieAlgebra.toMonoidAlgebra_ne_zero hp0,
          (MonoidAlgebra.leadingWord_lt_iff _).mpr fun p hz ↦ ?_⟩
      rw [FreeLieAlgebra.toMonoidAlgebra_lie, FreeLieAlgebra.toMonoidAlgebra_of] at hz
      rcases Finset.mem_union.mp (Finsupp.support_sub hz) with hz₁ | hz₂
      · obtain ⟨a, ha, b, hb, rfl⟩ :=
          Finset.mem_mul.mp (MonoidAlgebra.support_coeff_mul_subset _ _ hz₁)
        rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hb)]
        rcases ((FreeLieAlgebra.toMonoidAlgebra K s).le_leadingWord_of_mem_support
            hm.ne_zero ha).eq_or_lt with rfl | halt
        · exact hw1
        · exact (FreeLieAlgebra.degLex_lt_iff_toDegLex_lt.mpr (by
            simpa only [map_mul] using FreeMonoid.DegLex.mul_lt_mul_right
              (FreeLieAlgebra.degLex_lt_iff_toDegLex_lt.mp halt)
              (FreeMonoid.toDegLex (FreeMonoid.of c)))).trans hw1
      · obtain ⟨b, hb, a, ha, rfl⟩ :=
          Finset.mem_mul.mp (MonoidAlgebra.support_coeff_mul_subset _ _ hz₂)
        rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hb)]
        rcases ((FreeLieAlgebra.toMonoidAlgebra K s).le_leadingWord_of_mem_support
            hm.ne_zero ha).eq_or_lt with rfl | halt
        · exact hw2
        · exact (FreeLieAlgebra.degLex_lt_iff_toDegLex_lt.mpr (by
            simpa only [map_mul] using FreeMonoid.DegLex.mul_lt_mul_left
              (FreeLieAlgebra.degLex_lt_iff_toDegLex_lt.mp halt)
              (FreeMonoid.toDegLex (FreeMonoid.of c)))).trans hw2
  exact FreeLieAlgebra.lieTrivialMod_mono (Set.singleton_subset_iff.mpr hsS) le_rfl
    (FreeLieAlgebra.mem_lieTrivialMod_singleton_of_leadingWord_lt hm hs_mem hlt)

private lemma rel1_triv {K : Type*} [CommRing K] [Nontrivial K] {n i j k l : ℕ}
    (hi1 : 1 ≤ i) (hij : i < j) (hjn : j ≤ n - 1) (hk1 : 1 ≤ k) (hkl : k < l)
    (hln : l ≤ n - 1) (hki : k < i) (hli : l ≠ i) (hlj : l ≠ j) (c : DKGen n) {x y z : DKGen n}
    (h1 : i < x.1.1 ∨ (dkGen i j hi1 hij hjn = x ∧ k < y.1.1)) (h2 : c.1.1 < x.1.1) :
    ⁅dkRelOne K i j k l hi1 hij hjn hk1 hkl hln, FreeLieAlgebra.of K c⁆ ∈
      FreeLieAlgebra.lieTrivialMod K (drinfeldKohnoGSBSet K n)
        (FreeMonoid.of x * FreeMonoid.of y * FreeMonoid.of z) :=
  let ⟨hm, _, hlw⟩ := dkRelOne_monic (K := K) hi1 hij hjn hk1 hkl hln hki
  gsb_rel_triv (dkRelOne_mem_drinfeldKohnoGSBSet hi1 hij hjn hk1 hkl hln hki hli hlj) hm hlw h1 h2

private lemma rel2_triv {K : Type*} [CommRing K] [Nontrivial K] {n i j k : ℕ}
    (hi1 : 1 ≤ i) (hij : i < j) (hjk : j < k) (hkn : k ≤ n - 1) (c : DKGen n) {x y z : DKGen n}
    (h1 : j < x.1.1 ∨ (dkGen j k (by omega) hjk hkn = x ∧ i < y.1.1)) (h2 : c.1.1 < x.1.1) :
    ⁅dkRelTwo K i j k hi1 hij hjk hkn, FreeLieAlgebra.of K c⁆ ∈
      FreeLieAlgebra.lieTrivialMod K (drinfeldKohnoGSBSet K n)
        (FreeMonoid.of x * FreeMonoid.of y * FreeMonoid.of z) :=
  let ⟨hm, _, hlw⟩ := dkRelTwo_monic (K := K) hi1 hij hjk hkn
  gsb_rel_triv (dkRelTwo_mem_drinfeldKohnoGSBSet hi1 hij hjk hkn) hm hlw h1 h2

private lemma rel3_triv {K : Type*} [CommRing K] [Nontrivial K] {n i j k : ℕ}
    (hi1 : 1 ≤ i) (hij : i < j) (hjk : j < k) (hkn : k ≤ n - 1) (c : DKGen n) {x y z : DKGen n}
    (h1 : j < x.1.1 ∨ (dkGen j k (by omega) hjk hkn = x ∧ i < y.1.1)) (h2 : c.1.1 < x.1.1) :
    ⁅dkRelThree K i j k hi1 hij hjk hkn, FreeLieAlgebra.of K c⁆ ∈
      FreeLieAlgebra.lieTrivialMod K (drinfeldKohnoGSBSet K n)
        (FreeMonoid.of x * FreeMonoid.of y * FreeMonoid.of z) :=
  let ⟨hm, _, hlw⟩ := dkRelThree_monic (K := K) hi1 hij hjk hkn
  gsb_rel_triv (dkRelThree_mem_drinfeldKohnoGSBSet hi1 hij hjk hkn) hm hlw h1 h2

section JacobiIdentities

private lemma jac_1_1_ne {K X : Type*} [CommRing K] (tij tkl tmr : FreeLieAlgebra K X) :
    ⁅⁅tij, tkl⁆, tmr⁆ - ⁅tij, ⁅tkl, tmr⁆⁆ = ⁅⁅tij, tmr⁆, tkl⁆ := by
  apply FreeLieAlgebra.toMonoidAlgebra_injective K
  simp only [FreeLieAlgebra.toMonoidAlgebra_lie, map_sub]
  noncomm_ring

private lemma jac_1_1_ri {K X : Type*} [CommRing K] (tij tkl tmi tmj : FreeLieAlgebra K X) :
    ⁅⁅tij, tkl⁆, tmi⁆ - ⁅tij, ⁅tkl, tmi⁆⁆ =
      ⁅⁅tij, tmi⁆ + ⁅tmj, tmi⁆, tkl⁆ + ⁅⁅tkl, tmj⁆, tmi⁆ - ⁅⁅tkl, tmi⁆, tmj⁆ := by
  apply FreeLieAlgebra.toMonoidAlgebra_injective K
  simp only [FreeLieAlgebra.toMonoidAlgebra_lie, map_add, map_sub]
  noncomm_ring

private lemma jac_1_1_rj {K X : Type*} [CommRing K] (tij tkl tmj tmi : FreeLieAlgebra K X) :
    ⁅⁅tij, tkl⁆, tmj⁆ - ⁅tij, ⁅tkl, tmj⁆⁆ =
      ⁅⁅tij, tmj⁆ - ⁅tmj, tmi⁆, tkl⁆ - ⁅⁅tkl, tmj⁆, tmi⁆ + ⁅⁅tkl, tmi⁆, tmj⁆ := by
  apply FreeLieAlgebra.toMonoidAlgebra_injective K
  simp only [FreeLieAlgebra.toMonoidAlgebra_lie, map_add, map_sub]
  noncomm_ring

private lemma jac_1_2 {K X : Type*} [CommRing K] (tij tkl tmk tml : FreeLieAlgebra K X) :
    ⁅⁅tij, tkl⁆, tmk⁆ - ⁅tij, ⁅tkl, tmk⁆ + ⁅tml, tmk⁆⁆ =
      ⁅⁅tij, tmk⁆, tkl⁆ - ⁅⁅tij, tml⁆, tmk⁆ + ⁅⁅tij, tmk⁆, tml⁆ := by
  apply FreeLieAlgebra.toMonoidAlgebra_injective K
  simp only [FreeLieAlgebra.toMonoidAlgebra_lie, map_add, map_sub]
  noncomm_ring

private lemma jac_1_3 {K X : Type*} [CommRing K] (tij tkl tml tmk : FreeLieAlgebra K X) :
    ⁅⁅tij, tkl⁆, tml⁆ - ⁅tij, ⁅tkl, tml⁆ - ⁅tml, tmk⁆⁆ =
      ⁅⁅tij, tml⁆, tkl⁆ + ⁅⁅tij, tml⁆, tmk⁆ - ⁅⁅tij, tmk⁆, tml⁆ := by
  apply FreeLieAlgebra.toMonoidAlgebra_injective K
  simp only [FreeLieAlgebra.toMonoidAlgebra_lie, map_add, map_sub]
  noncomm_ring

private lemma jac_2_1_ne {K X : Type*} [CommRing K] (tjk tij tik tmr : FreeLieAlgebra K X) :
    ⁅⁅tjk, tij⁆ + ⁅tik, tij⁆, tmr⁆ - ⁅tjk, ⁅tij, tmr⁆⁆ =
      -⁅⁅tij, tmr⁆, tik⁆ + ⁅⁅tjk, tmr⁆, tij⁆ + ⁅⁅tik, tmr⁆, tij⁆ := by
  apply FreeLieAlgebra.toMonoidAlgebra_injective K
  simp only [FreeLieAlgebra.toMonoidAlgebra_lie, map_add, map_sub, map_neg]
  noncomm_ring

private lemma jac_2_1_rk {K X : Type*} [CommRing K]
    (tjk tij tik tmk tmj tmi : FreeLieAlgebra K X) :
    ⁅⁅tjk, tij⁆ + ⁅tik, tij⁆, tmk⁆ - ⁅tjk, ⁅tij, tmk⁆⁆ =
      -⁅⁅tij, tmk⁆, tik⁆ + ⁅⁅tjk, tmk⁆ - ⁅tmk, tmj⁆, tij⁆ +
      ⁅⁅tik, tmk⁆ - ⁅tmk, tmi⁆, tij⁆ - ⁅⁅tij, tmk⁆, tmj⁆ - ⁅⁅tij, tmk⁆, tmi⁆ +
      ⁅⁅tij, tmj⁆ - ⁅tmj, tmi⁆, tmk⁆ + ⁅⁅tij, tmi⁆ + ⁅tmj, tmi⁆, tmk⁆ := by
  apply FreeLieAlgebra.toMonoidAlgebra_injective K
  simp only [FreeLieAlgebra.toMonoidAlgebra_lie, map_add, map_sub, map_neg]
  noncomm_ring

private lemma jac_2_2 {K X : Type*} [CommRing K]
    (tjk tij tik tmi tmj tmk : FreeLieAlgebra K X) :
    ⁅⁅tjk, tij⁆ + ⁅tik, tij⁆, tmi⁆ - ⁅tjk, ⁅tij, tmi⁆ + ⁅tmj, tmi⁆⁆ =
      ⁅⁅tjk, tmi⁆, tij⁆ + ⁅⁅tik, tmi⁆ + ⁅tmk, tmi⁆, tij⁆ -
      ⁅⁅tij, tmi⁆ + ⁅tmj, tmi⁆, tik⁆ + ⁅⁅tij, tmk⁆, tmi⁆ -
      ⁅⁅tij, tmi⁆ + ⁅tmj, tmi⁆, tmk⁆ - ⁅⁅tik, tmj⁆, tmi⁆ +
      ⁅⁅tik, tmi⁆ + ⁅tmk, tmi⁆, tmj⁆ + ⁅⁅tjk, tmi⁆, tmj⁆ -
      ⁅⁅tjk, tmj⁆ + ⁅tmk, tmj⁆, tmi⁆ := by
  apply FreeLieAlgebra.toMonoidAlgebra_injective K
  simp only [FreeLieAlgebra.toMonoidAlgebra_lie, map_add, map_sub]
  noncomm_ring

private lemma jac_2_3 {K X : Type*} [CommRing K]
    (tjk tij tik tmj tmi tmk : FreeLieAlgebra K X) :
    ⁅⁅tjk, tij⁆ + ⁅tik, tij⁆, tmj⁆ - ⁅tjk, ⁅tij, tmj⁆ - ⁅tmj, tmi⁆⁆ =
      ⁅⁅tjk, tmj⁆ + ⁅tmk, tmj⁆, tij⁆ + ⁅⁅tik, tmj⁆, tij⁆ -
      ⁅⁅tij, tmj⁆ - ⁅tmj, tmi⁆, tik⁆ + ⁅⁅tij, tmk⁆, tmj⁆ -
      ⁅⁅tij, tmj⁆ - ⁅tmj, tmi⁆, tmk⁆ + ⁅⁅tik, tmj⁆, tmi⁆ -
      ⁅⁅tik, tmi⁆ + ⁅tmk, tmi⁆, tmj⁆ - ⁅⁅tjk, tmi⁆, tmj⁆ +
      ⁅⁅tjk, tmj⁆ + ⁅tmk, tmj⁆, tmi⁆ := by
  apply FreeLieAlgebra.toMonoidAlgebra_injective K
  simp only [FreeLieAlgebra.toMonoidAlgebra_lie, map_add, map_sub]
  noncomm_ring

private lemma jac_3_1_ne {K X : Type*} [CommRing K] (tjk tik tij tmr : FreeLieAlgebra K X) :
    ⁅⁅tjk, tik⁆ - ⁅tik, tij⁆, tmr⁆ - ⁅tjk, ⁅tik, tmr⁆⁆ =
      ⁅⁅tjk, tmr⁆, tik⁆ + ⁅⁅tij, tmr⁆, tik⁆ - ⁅⁅tik, tmr⁆, tij⁆ := by
  apply FreeLieAlgebra.toMonoidAlgebra_injective K
  simp only [FreeLieAlgebra.toMonoidAlgebra_lie, map_add, map_sub]
  noncomm_ring

private lemma jac_3_1_rj {K X : Type*} [CommRing K]
    (tjk tik tij tmj tmk tmi : FreeLieAlgebra K X) :
    ⁅⁅tjk, tik⁆ - ⁅tik, tij⁆, tmj⁆ - ⁅tjk, ⁅tik, tmj⁆⁆ =
      ⁅⁅tjk, tmj⁆ + ⁅tmk, tmj⁆, tik⁆ + ⁅⁅tij, tmj⁆ - ⁅tmj, tmi⁆, tik⁆ -
      ⁅⁅tik, tmj⁆, tij⁆ + ⁅⁅tik, tmk⁆ - ⁅tmk, tmi⁆, tmj⁆ - ⁅⁅tik, tmj⁆, tmk⁆ -
      ⁅⁅tik, tmj⁆, tmi⁆ + ⁅⁅tik, tmi⁆ + ⁅tmk, tmi⁆, tmj⁆ := by
  apply FreeLieAlgebra.toMonoidAlgebra_injective K
  simp only [FreeLieAlgebra.toMonoidAlgebra_lie, map_add, map_sub]
  noncomm_ring

private lemma jac_3_2 {K X : Type*} [CommRing K]
    (tjk tik tij tmi tmj tmk : FreeLieAlgebra K X) :
    ⁅⁅tjk, tik⁆ - ⁅tik, tij⁆, tmi⁆ - ⁅tjk, ⁅tik, tmi⁆ + ⁅tmk, tmi⁆⁆ =
      ⁅⁅tjk, tmi⁆, tik⁆ + ⁅⁅tij, tmi⁆ + ⁅tmj, tmi⁆, tik⁆ -
      ⁅⁅tik, tmi⁆ + ⁅tmk, tmi⁆, tij⁆ + ⁅⁅tik, tmj⁆, tmi⁆ -
      ⁅⁅tik, tmi⁆ + ⁅tmk, tmi⁆, tmj⁆ - ⁅⁅tij, tmk⁆, tmi⁆ +
      ⁅⁅tij, tmi⁆ + ⁅tmj, tmi⁆, tmk⁆ - ⁅⁅tjk, tmk⁆ - ⁅tmk, tmj⁆, tmi⁆ +
      ⁅⁅tjk, tmi⁆, tmk⁆ := by
  apply FreeLieAlgebra.toMonoidAlgebra_injective K
  simp only [FreeLieAlgebra.toMonoidAlgebra_lie, map_add, map_sub]
  noncomm_ring

private lemma jac_3_3 {K X : Type*} [CommRing K]
    (tjk tik tij tmk tmj tmi : FreeLieAlgebra K X) :
    ⁅⁅tjk, tik⁆ - ⁅tik, tij⁆, tmk⁆ - ⁅tjk, ⁅tik, tmk⁆ - ⁅tmk, tmi⁆⁆ =
      ⁅⁅tjk, tmk⁆ - ⁅tmk, tmj⁆, tik⁆ + ⁅⁅tij, tmk⁆, tik⁆ -
      ⁅⁅tik, tmk⁆ - ⁅tmk, tmi⁆, tij⁆ - ⁅⁅tik, tmk⁆ - ⁅tmk, tmi⁆, tmj⁆ +
      ⁅⁅tik, tmj⁆, tmk⁆ + ⁅⁅tij, tmk⁆, tmi⁆ -
      ⁅⁅tij, tmi⁆ + ⁅tmj, tmi⁆, tmk⁆ + ⁅⁅tjk, tmk⁆ - ⁅tmk, tmj⁆, tmi⁆ -
      ⁅⁅tjk, tmi⁆, tmk⁆ := by
  apply FreeLieAlgebra.toMonoidAlgebra_injective K
  simp only [FreeLieAlgebra.toMonoidAlgebra_lie, map_add, map_sub]
  noncomm_ring

end JacobiIdentities

private lemma inter_1_1 {K : Type*} [CommRing K] [Nontrivial K] {n : ℕ}
    {x y z : DKGen n} (hyx1 : y.1.1 < x.1.1) (hzy1' : z.1.1 < y.1.1)
    (hf1 : y.1.2 ≠ x.1.1) (hf2 : y.1.2 ≠ x.1.2)
    (hx_eq : x = dkGen x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2) :
    ⁅⁅FreeLieAlgebra.of K x, FreeLieAlgebra.of K y⁆, FreeLieAlgebra.of K z⁆ -
      ⁅FreeLieAlgebra.of K x, ⁅FreeLieAlgebra.of K y, FreeLieAlgebra.of K z⁆⁆ ∈
      FreeLieAlgebra.lieTrivialMod K (drinfeldKohnoGSBSet K n)
        (FreeMonoid.of x * FreeMonoid.of y * FreeMonoid.of z) := by
  by_cases hri : z.1.2 = x.1.1
  · have hm1 := z.2.1; have hmi : z.1.1 < x.1.1 := hri ▸ z.2.2.1
    rw [show z = dkGen z.1.1 x.1.1 hm1 hmi (by have := x.2; omega) from dkGen_ext rfl hri]
    change ⁅⁅_, _⁆, _⁆ - ⁅_, ⁅_, _⁆⁆ ∈ _
    rw [jac_1_1_ri _ _ _
      (FreeLieAlgebra.of K (dkGen z.1.1 x.1.2 hm1 (hmi.trans x.2.2.1) x.2.2.2))]
    exact sub_mem (add_mem
      (rel2_triv hm1 hmi x.2.2.1 x.2.2.2 y (Or.inr ⟨hx_eq.symm, hzy1'⟩) hyx1)
      (rel1_triv y.2.1 y.2.2.1 y.2.2.2 hm1 (hmi.trans x.2.2.1) x.2.2.2 hzy1'
        (hyx1.trans x.2.2.1).ne.symm hf2.symm _ (Or.inl hyx1) hmi))
      (rel1_triv y.2.1 y.2.2.1 y.2.2.2 hm1 hmi (by have := x.2; omega) hzy1'
        hyx1.ne.symm hf1.symm _ (Or.inl hyx1) hmi)
  · by_cases hrj : z.1.2 = x.1.2
    · have hm1 := z.2.1; have hmj : z.1.1 < x.1.2 := hrj ▸ z.2.2.1
      have hmi : z.1.1 < x.1.1 := hzy1'.trans hyx1
      rw [show z = dkGen z.1.1 x.1.2 hm1 hmj x.2.2.2 from dkGen_ext rfl hrj]
      change ⁅⁅_, _⁆, _⁆ - ⁅_, ⁅_, _⁆⁆ ∈ _
      rw [jac_1_1_rj _ _ _
        (FreeLieAlgebra.of K (dkGen z.1.1 x.1.1 hm1 hmi (by have := x.2; omega)))]
      exact add_mem (sub_mem
        (rel3_triv hm1 hmi x.2.2.1 x.2.2.2 y (Or.inr ⟨hx_eq.symm, hzy1'⟩) hyx1)
        (rel1_triv y.2.1 y.2.2.1 y.2.2.2 hm1 hmj x.2.2.2 hzy1'
          (hyx1.trans x.2.2.1).ne.symm hf2.symm _ (Or.inl hyx1) hmi))
        (rel1_triv y.2.1 y.2.2.1 y.2.2.2 hm1 hmi (by have := x.2; omega) hzy1'
          hyx1.ne.symm hf1.symm _ (Or.inl hyx1) hmi)
    · rw [jac_1_1_ne]
      exact rel1_triv x.2.1 x.2.2.1 x.2.2.2 z.2.1 z.2.2.1 z.2.2.2 (hzy1'.trans hyx1) hri hrj y
        (Or.inr ⟨hx_eq.symm, hzy1'⟩) hyx1

private lemma inter_1_2 {K : Type*} [CommRing K] [Nontrivial K] {n : ℕ}
    {x y z : DKGen n} (hyx1 : y.1.1 < x.1.1) (hzy1' : z.1.1 < y.1.1)
    (hf1 : y.1.2 ≠ x.1.1) (hf2 : y.1.2 ≠ x.1.2) (hg1 : z.1.2 = y.1.1)
    (hx_eq : x = dkGen x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2)
    (hy_eq : y = dkGen y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2) :
    ⁅⁅FreeLieAlgebra.of K x, FreeLieAlgebra.of K y⁆, FreeLieAlgebra.of K z⁆ -
      ⁅FreeLieAlgebra.of K x,
        dkRelTwo K z.1.1 y.1.1 y.1.2 z.2.1 hzy1' y.2.2.1 y.2.2.2⁆ ∈
      FreeLieAlgebra.lieTrivialMod K (drinfeldKohnoGSBSet K n)
        (FreeMonoid.of x * FreeMonoid.of y * FreeMonoid.of z) := by
  have hy1n : y.1.1 ≤ n - 1 := by have := y.2.2.1; have := y.2.2.2; omega
  have hz1 : z = dkGen z.1.1 y.1.1 z.2.1 hzy1' hy1n := dkGen_ext rfl hg1
  change ⁅⁅_, _⁆, _⁆ - ⁅_, dkRelTwo _ _ _ _ _ _ _ _⁆ ∈ _
  rw [dkRelTwo_def, congrArg (FreeLieAlgebra.of K) hy_eq,
    congrArg (FreeLieAlgebra.of K) hz1, jac_1_2]
  have hmi : z.1.1 < x.1.1 := hzy1'.trans hyx1
  exact add_mem (sub_mem
    (rel1_triv x.2.1 x.2.2.1 x.2.2.2 z.2.1 hzy1' hy1n hmi hyx1.ne (hyx1.trans x.2.2.1).ne _
      (Or.inr ⟨hx_eq.symm, hzy1'⟩) hyx1)
    (rel1_triv x.2.1 x.2.2.1 x.2.2.2 z.2.1 (hzy1'.trans y.2.2.1) y.2.2.2 hmi hf1 hf2 _
      (Or.inr ⟨hx_eq.symm, hzy1'⟩) hmi))
    (rel1_triv x.2.1 x.2.2.1 x.2.2.2 z.2.1 hzy1' hy1n hmi hyx1.ne (hyx1.trans x.2.2.1).ne _
      (Or.inr ⟨hx_eq.symm, hzy1'⟩) hmi)

private lemma inter_1_3 {K : Type*} [CommRing K] [Nontrivial K] {n : ℕ}
    {x y z : DKGen n} (hyx1 : y.1.1 < x.1.1) (hzy1' : z.1.1 < y.1.1)
    (hf1 : y.1.2 ≠ x.1.1) (hf2 : y.1.2 ≠ x.1.2) (hg1 : z.1.2 = y.1.2)
    (hx_eq : x = dkGen x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2)
    (hy_eq : y = dkGen y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2) :
    ⁅⁅FreeLieAlgebra.of K x, FreeLieAlgebra.of K y⁆, FreeLieAlgebra.of K z⁆ -
      ⁅FreeLieAlgebra.of K x,
        dkRelThree K z.1.1 y.1.1 y.1.2 z.2.1 hzy1' y.2.2.1 y.2.2.2⁆ ∈
      FreeLieAlgebra.lieTrivialMod K (drinfeldKohnoGSBSet K n)
        (FreeMonoid.of x * FreeMonoid.of y * FreeMonoid.of z) := by
  have hy1n : y.1.1 ≤ n - 1 := by have := y.2.2.1; have := y.2.2.2; omega
  have hz1 : z = dkGen z.1.1 y.1.2 z.2.1 (hg1 ▸ z.2.2.1) y.2.2.2 := dkGen_ext rfl hg1
  change ⁅⁅_, _⁆, _⁆ - ⁅_, dkRelThree _ _ _ _ _ _ _ _⁆ ∈ _
  rw [dkRelThree_def, congrArg (FreeLieAlgebra.of K) hy_eq,
    congrArg (FreeLieAlgebra.of K) hz1, jac_1_3]
  have hmi : z.1.1 < x.1.1 := hzy1'.trans hyx1
  exact sub_mem (add_mem
    (rel1_triv x.2.1 x.2.2.1 x.2.2.2 z.2.1 (hzy1'.trans y.2.2.1) y.2.2.2 hmi hf1 hf2 _
      (Or.inr ⟨hx_eq.symm, hzy1'⟩) hyx1)
    (rel1_triv x.2.1 x.2.2.1 x.2.2.2 z.2.1 (hzy1'.trans y.2.2.1) y.2.2.2 hmi hf1 hf2 _
      (Or.inr ⟨hx_eq.symm, hzy1'⟩) hmi))
    (rel1_triv x.2.1 x.2.2.1 x.2.2.2 z.2.1 hzy1' hy1n hmi hyx1.ne
      (hyx1.trans x.2.2.1).ne _ (Or.inr ⟨hx_eq.symm, hzy1'⟩) hmi)

private lemma inter_2_1 {K : Type*} [CommRing K] [Nontrivial K] {n : ℕ}
    {x y z : DKGen n} (hyx1 : y.1.1 < x.1.1) (hzy1' : z.1.1 < y.1.1)
    (hf1 : y.1.2 = x.1.1) (hg1 : z.1.2 ≠ y.1.1) (hg2 : z.1.2 ≠ y.1.2)
    (hx_eq : x = dkGen x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2)
    (hofx : FreeLieAlgebra.of K x =
      FreeLieAlgebra.of K (dkGen x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2)) :
    ⁅dkRelTwo K y.1.1 x.1.1 x.1.2 y.2.1 hyx1 x.2.2.1 x.2.2.2, FreeLieAlgebra.of K z⁆ -
      ⁅FreeLieAlgebra.of K x, ⁅FreeLieAlgebra.of K y, FreeLieAlgebra.of K z⁆⁆ ∈
      FreeLieAlgebra.lieTrivialMod K (drinfeldKohnoGSBSet K n)
        (FreeMonoid.of x * FreeMonoid.of y * FreeMonoid.of z) := by
  have hij : y.1.1 < x.1.1 := hyx1; have hjk : x.1.1 < x.1.2 := x.2.2.1
  have hx1n : x.1.1 ≤ n - 1 := by have := x.2.2.1; have := x.2.2.2; omega
  have hy1n : y.1.1 ≤ n - 1 := by have := y.2.2.1; have := y.2.2.2; omega
  have hy_eq2 : y = dkGen y.1.1 x.1.1 y.2.1 hij hx1n := dkGen_ext rfl hf1
  by_cases hrk : z.1.2 = x.1.2
  · have hmk : z.1.1 < x.1.2 := hrk ▸ z.2.2.1
    rw [show z = dkGen z.1.1 x.1.2 z.2.1 hmk x.2.2.2 from dkGen_ext rfl hrk]
    change ⁅dkRelTwo _ _ _ _ _ _ _ _, _⁆ - ⁅_, ⁅_, _⁆⁆ ∈ _
    rw [dkRelTwo_def, hofx, congrArg (FreeLieAlgebra.of K) hy_eq2, jac_2_1_rk _ _ _ _
      (FreeLieAlgebra.of K (dkGen z.1.1 x.1.1 z.2.1 (hzy1'.trans hij) hx1n))
      (FreeLieAlgebra.of K (dkGen z.1.1 y.1.1 z.2.1 hzy1' hy1n))]
    exact add_mem (add_mem (sub_mem (sub_mem (add_mem (add_mem
      (neg_mem (rel1_triv y.2.1 hij hx1n z.2.1 hmk x.2.2.2 hzy1'
        (hij.trans hjk).ne.symm hjk.ne.symm _ (Or.inl hij) hij))
      (rel3_triv z.2.1 (hzy1'.trans hij) hjk x.2.2.2 _ (Or.inr ⟨hx_eq.symm, hzy1'⟩) hij))
      (rel3_triv z.2.1 hzy1' (hij.trans hjk) x.2.2.2 _ (Or.inl hij) hij))
      (rel1_triv y.2.1 hij hx1n z.2.1 hmk x.2.2.2 hzy1'
        (hij.trans hjk).ne.symm hjk.ne.symm _ (Or.inl hij) (hzy1'.trans hij)))
      (rel1_triv y.2.1 hij hx1n z.2.1 hmk x.2.2.2 hzy1'
        (hij.trans hjk).ne.symm hjk.ne.symm _ (Or.inl hij) (by simpa using hzy1'.trans hij)))
      (rel3_triv z.2.1 hzy1' hij hx1n _ (Or.inl hij) (by simpa using hzy1'.trans hij)))
      (rel2_triv z.2.1 hzy1' hij hx1n _ (Or.inl hij) (by simpa using hzy1'.trans hij))
  · change ⁅dkRelTwo _ _ _ _ _ _ _ _, _⁆ - ⁅_, ⁅_, _⁆⁆ ∈ _
    rw [dkRelTwo_def, hofx, congrArg (FreeLieAlgebra.of K) hy_eq2, jac_2_1_ne]
    exact add_mem (add_mem
      (neg_mem (rel1_triv y.2.1 hij hx1n z.2.1 z.2.2.1 z.2.2.2 hzy1'
        hg1 (hf1 ▸ hg2) _ (Or.inl hij) hij))
      (rel1_triv x.2.1 hjk x.2.2.2 z.2.1 z.2.2.1 z.2.2.2 (hzy1'.trans hij)
        (hf1 ▸ hg2) hrk _ (Or.inr ⟨hx_eq.symm, hzy1'⟩) hij))
      (rel1_triv y.2.1 (hij.trans hjk) x.2.2.2 z.2.1 z.2.2.1 z.2.2.2 hzy1' hg1 hrk _
        (Or.inl hij) hij)

private lemma inter_2_2_core {K X : Type*} [CommRing K] [LinearOrder X]
    (S : Set (FreeLieAlgebra K X)) (w : FreeMonoid X)
    (tjk tij tik tmi tmj tmk : FreeLieAlgebra K X)
    (h1 : ⁅⁅tjk, tmi⁆, tij⁆ ∈ FreeLieAlgebra.lieTrivialMod K S w)
    (h2 : ⁅⁅tik, tmi⁆ + ⁅tmk, tmi⁆, tij⁆ ∈ FreeLieAlgebra.lieTrivialMod K S w)
    (h3 : ⁅⁅tij, tmi⁆ + ⁅tmj, tmi⁆, tik⁆ ∈ FreeLieAlgebra.lieTrivialMod K S w)
    (h4 : ⁅⁅tij, tmk⁆, tmi⁆ ∈ FreeLieAlgebra.lieTrivialMod K S w)
    (h5 : ⁅⁅tij, tmi⁆ + ⁅tmj, tmi⁆, tmk⁆ ∈ FreeLieAlgebra.lieTrivialMod K S w)
    (h6 : ⁅⁅tik, tmj⁆, tmi⁆ ∈ FreeLieAlgebra.lieTrivialMod K S w)
    (h7 : ⁅⁅tik, tmi⁆ + ⁅tmk, tmi⁆, tmj⁆ ∈ FreeLieAlgebra.lieTrivialMod K S w)
    (h8 : ⁅⁅tjk, tmi⁆, tmj⁆ ∈ FreeLieAlgebra.lieTrivialMod K S w)
    (h9 : ⁅⁅tjk, tmj⁆ + ⁅tmk, tmj⁆, tmi⁆ ∈ FreeLieAlgebra.lieTrivialMod K S w) :
    ⁅⁅tjk, tij⁆ + ⁅tik, tij⁆, tmi⁆ - ⁅tjk, ⁅tij, tmi⁆ + ⁅tmj, tmi⁆⁆ ∈
      FreeLieAlgebra.lieTrivialMod K S w := by
  rw [jac_2_2 tjk tij tik tmi tmj tmk]
  exact sub_mem (add_mem (add_mem (sub_mem (sub_mem (add_mem (sub_mem (add_mem
    h1 h2) h3) h4) h5) h6) h7) h8) h9

private lemma dkGen_chain {n : ℕ} {x y z : DKGen n} (hyx1 : y.1.1 < x.1.1)
    (hzy1' : z.1.1 < y.1.1) :
    y.1.1 < x.1.1 ∧ x.1.1 < x.1.2 ∧ z.1.1 < y.1.1 ∧ z.1.1 < x.1.1 ∧
      z.1.1 < x.1.2 ∧ x.1.1 ≤ n - 1 ∧ y.1.1 ≤ n - 1 :=
  ⟨hyx1, x.2.2.1, hzy1', hzy1'.trans hyx1, (hzy1'.trans hyx1).trans x.2.2.1,
    by have := x.2.2.1; have := x.2.2.2; omega,
    by have := y.2.2.1; have := y.2.2.2; omega⟩

private lemma inter_2_2 {K : Type*} [CommRing K] [Nontrivial K] {n : ℕ}
    {x y z : DKGen n} (hyx1 : y.1.1 < x.1.1) (hzy1' : z.1.1 < y.1.1)
    (hf1 : y.1.2 = x.1.1) (hg1 : z.1.2 = y.1.1)
    (hx_eq : x = dkGen x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2)
    (hofx : FreeLieAlgebra.of K x =
      FreeLieAlgebra.of K (dkGen x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2)) :
    ⁅dkRelTwo K y.1.1 x.1.1 x.1.2 y.2.1 hyx1 x.2.2.1 x.2.2.2, FreeLieAlgebra.of K z⁆ -
      ⁅FreeLieAlgebra.of K x,
        dkRelTwo K z.1.1 y.1.1 y.1.2 z.2.1 hzy1' y.2.2.1 y.2.2.2⁆ ∈
      FreeLieAlgebra.lieTrivialMod K (drinfeldKohnoGSBSet K n)
        (FreeMonoid.of x * FreeMonoid.of y * FreeMonoid.of z) := by
  obtain ⟨hij, hjk, hmi, hmj, hmk, hx1n, hy1n⟩ := dkGen_chain hyx1 hzy1'
  have hy2 : dkGen y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2 =
      dkGen y.1.1 x.1.1 y.2.1 hij hx1n := dkGen_ext rfl hf1
  have hz1 : z = dkGen z.1.1 y.1.1 z.2.1 hmi hy1n := dkGen_ext rfl hg1
  have hz2 : dkGen z.1.1 y.1.2 z.2.1 (hmi.trans y.2.2.1) y.2.2.2 =
      dkGen z.1.1 x.1.1 z.2.1 hmj hx1n := dkGen_ext rfl hf1
  change ⁅dkRelTwo _ _ _ _ _ _ _ _, _⁆ - ⁅_, dkRelTwo _ _ _ _ _ _ _ _⁆ ∈ _
  rw [dkRelTwo_def, dkRelTwo_def, hofx, hy2, hz2, congrArg (FreeLieAlgebra.of K) hz1]
  exact inter_2_2_core (drinfeldKohnoGSBSet K n)
    (FreeMonoid.of x * FreeMonoid.of y * FreeMonoid.of z)
    (FreeLieAlgebra.of K (dkGen x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2))
    (FreeLieAlgebra.of K (dkGen y.1.1 x.1.1 y.2.1 hij hx1n))
    (FreeLieAlgebra.of K (dkGen y.1.1 x.1.2 y.2.1 (hij.trans hjk) x.2.2.2))
    (FreeLieAlgebra.of K (dkGen z.1.1 y.1.1 z.2.1 hmi hy1n))
    (FreeLieAlgebra.of K (dkGen z.1.1 x.1.1 z.2.1 hmj hx1n))
    (FreeLieAlgebra.of K (dkGen z.1.1 x.1.2 z.2.1 hmk x.2.2.2))
    (rel1_triv x.2.1 hjk x.2.2.2 z.2.1 hmi hy1n hmj hij.ne
      (hij.trans hjk).ne _ (Or.inr ⟨hx_eq.symm, hmi⟩) hij)
    (rel2_triv z.2.1 hmi (hij.trans hjk) x.2.2.2 _ (Or.inl hij) hij)
    (rel2_triv z.2.1 hmi hij hx1n _ (Or.inl hij) hij)
    (rel1_triv y.2.1 hij hx1n z.2.1 hmk x.2.2.2 hmi
      (hij.trans hjk).ne.symm hjk.ne.symm _ (Or.inl hij) (by simpa using hmj))
    (rel2_triv z.2.1 hmi hij hx1n _ (Or.inl hij) (by simpa using hmj))
    (rel1_triv y.2.1 (hij.trans hjk) x.2.2.2 z.2.1 hmj hx1n hmi
      hij.ne.symm hjk.ne _ (Or.inl hij) (by simpa using hmj))
    (rel2_triv z.2.1 hmi (hij.trans hjk) x.2.2.2 _ (Or.inl hij) hmj)
    (rel1_triv x.2.1 hjk x.2.2.2 z.2.1 hmi hy1n hmj hij.ne
      (hij.trans hjk).ne _ (Or.inr ⟨hx_eq.symm, hmi⟩) hmj)
    (rel2_triv z.2.1 hmj hjk x.2.2.2 _ (Or.inr ⟨hx_eq.symm, hmi⟩) (by simpa using hmj))

private lemma inter_2_3 {K : Type*} [CommRing K] [Nontrivial K] {n : ℕ}
    {x y z : DKGen n} (hyx1 : y.1.1 < x.1.1) (hzy1' : z.1.1 < y.1.1)
    (hf1 : y.1.2 = x.1.1) (hg1 : z.1.2 = y.1.2)
    (hx_eq : x = dkGen x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2)
    (hofx : FreeLieAlgebra.of K x =
      FreeLieAlgebra.of K (dkGen x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2)) :
    ⁅dkRelTwo K y.1.1 x.1.1 x.1.2 y.2.1 hyx1 x.2.2.1 x.2.2.2, FreeLieAlgebra.of K z⁆ -
      ⁅FreeLieAlgebra.of K x,
        dkRelThree K z.1.1 y.1.1 y.1.2 z.2.1 hzy1' y.2.2.1 y.2.2.2⁆ ∈
      FreeLieAlgebra.lieTrivialMod K (drinfeldKohnoGSBSet K n)
        (FreeMonoid.of x * FreeMonoid.of y * FreeMonoid.of z) := by
  obtain ⟨hij, hjk, hmi, hmj, hmk, hx1n, hy1n⟩ := dkGen_chain hyx1 hzy1'
  have hy2 : dkGen y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2 =
      dkGen y.1.1 x.1.1 y.2.1 hij hx1n := dkGen_ext rfl hf1
  have hz1 : z = dkGen z.1.1 x.1.1 z.2.1 hmj hx1n := dkGen_ext rfl (hg1.trans hf1)
  have hz2 : dkGen z.1.1 y.1.2 z.2.1 (hmi.trans y.2.2.1) y.2.2.2 =
      dkGen z.1.1 x.1.1 z.2.1 hmj hx1n := dkGen_ext rfl hf1
  change ⁅dkRelTwo _ _ _ _ _ _ _ _, _⁆ - ⁅_, dkRelThree _ _ _ _ _ _ _ _⁆ ∈ _
  rw [dkRelTwo_def, dkRelThree_def, hofx, hy2,
    congrArg (FreeLieAlgebra.of K) hz1, hz2, jac_2_3 _ _ _ _ _
    (FreeLieAlgebra.of K (dkGen z.1.1 x.1.2 z.2.1 hmk x.2.2.2))]
  exact add_mem (sub_mem (sub_mem (add_mem (sub_mem (add_mem (sub_mem (add_mem
    (rel2_triv z.2.1 hmj hjk x.2.2.2 _ (Or.inr ⟨hx_eq.symm, hmi⟩) hij)
    (rel1_triv y.2.1 (hij.trans hjk) x.2.2.2 z.2.1 hmj hx1n hmi
      hij.ne.symm hjk.ne _ (Or.inl hij) hij))
    (rel3_triv z.2.1 hmi hij hx1n _ (Or.inl hij) hij))
    (rel1_triv y.2.1 hij hx1n z.2.1 hmk x.2.2.2 hmi
      (hij.trans hjk).ne.symm hjk.ne.symm _ (Or.inl hij) (by simpa using hmj)))
    (rel3_triv z.2.1 hmi hij hx1n _ (Or.inl hij) (by simpa using hmj)))
    (rel1_triv y.2.1 (hij.trans hjk) x.2.2.2 z.2.1 hmj hx1n hmi
      hij.ne.symm hjk.ne _ (Or.inl hij) (by simpa using hmj)))
    (rel2_triv z.2.1 hmi (hij.trans hjk) x.2.2.2 _ (Or.inl hij) hmj))
    (rel1_triv x.2.1 hjk x.2.2.2 z.2.1 hmi hy1n hmj hij.ne
      (hij.trans hjk).ne _ (Or.inr ⟨hx_eq.symm, hmi⟩) hmj))
    (rel2_triv z.2.1 hmj hjk x.2.2.2 _ (Or.inr ⟨hx_eq.symm, hmi⟩) (by simpa using hmj))

private lemma inter_3_1 {K : Type*} [CommRing K] [Nontrivial K] {n : ℕ}
    {x y z : DKGen n} (hyx1 : y.1.1 < x.1.1) (hzy1' : z.1.1 < y.1.1)
    (hf1 : y.1.2 = x.1.2) (hg1 : z.1.2 ≠ y.1.1) (hg2 : z.1.2 ≠ y.1.2)
    (hx_eq : x = dkGen x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2)
    (hofx : FreeLieAlgebra.of K x =
      FreeLieAlgebra.of K (dkGen x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2)) :
    ⁅dkRelThree K y.1.1 x.1.1 x.1.2 y.2.1 hyx1 x.2.2.1 x.2.2.2, FreeLieAlgebra.of K z⁆ -
      ⁅FreeLieAlgebra.of K x, ⁅FreeLieAlgebra.of K y, FreeLieAlgebra.of K z⁆⁆ ∈
      FreeLieAlgebra.lieTrivialMod K (drinfeldKohnoGSBSet K n)
        (FreeMonoid.of x * FreeMonoid.of y * FreeMonoid.of z) := by
  have hij : y.1.1 < x.1.1 := hyx1; have hjk : x.1.1 < x.1.2 := x.2.2.1
  have hx1n : x.1.1 ≤ n - 1 := by have := x.2.2.1; have := x.2.2.2; omega
  have hy1n : y.1.1 ≤ n - 1 := by have := y.2.2.1; have := y.2.2.2; omega
  have hy3 : y = dkGen y.1.1 x.1.2 y.2.1 (hij.trans hjk) x.2.2.2 := dkGen_ext rfl hf1
  by_cases hrj : z.1.2 = x.1.1
  · have hmj : z.1.1 < x.1.1 := hrj ▸ z.2.2.1
    rw [show z = dkGen z.1.1 x.1.1 z.2.1 hmj hx1n from dkGen_ext rfl hrj]
    change ⁅dkRelThree _ _ _ _ _ _ _ _, _⁆ - ⁅_, ⁅_, _⁆⁆ ∈ _
    rw [dkRelThree_def, hofx, congrArg (FreeLieAlgebra.of K) hy3, jac_3_1_rj _ _ _ _
      (FreeLieAlgebra.of K (dkGen z.1.1 x.1.2 z.2.1 (hmj.trans hjk) x.2.2.2))
      (FreeLieAlgebra.of K (dkGen z.1.1 y.1.1 z.2.1 hzy1' hy1n))]
    exact add_mem (sub_mem (sub_mem (add_mem (sub_mem (add_mem
      (rel2_triv z.2.1 hmj hjk x.2.2.2 _ (Or.inr ⟨hx_eq.symm, hzy1'⟩) hij)
      (rel3_triv z.2.1 hzy1' hij hx1n _ (Or.inl hij) hij))
      (rel1_triv y.2.1 (hij.trans hjk) x.2.2.2 z.2.1 hmj hx1n hzy1'
        hij.ne.symm hjk.ne _ (Or.inl hij) hij))
      (rel3_triv z.2.1 hzy1' (hij.trans hjk) x.2.2.2 _ (Or.inl hij) hmj))
      (rel1_triv y.2.1 (hij.trans hjk) x.2.2.2 z.2.1 hmj hx1n hzy1'
        hij.ne.symm hjk.ne _ (Or.inl hij) (by simpa using hzy1'.trans hij)))
      (rel1_triv y.2.1 (hij.trans hjk) x.2.2.2 z.2.1 hmj hx1n hzy1'
        hij.ne.symm hjk.ne _ (Or.inl hij) (by simpa using hzy1'.trans hij)))
      (rel2_triv z.2.1 hzy1' (hij.trans hjk) x.2.2.2 _ (Or.inl hij) hmj)
  · change ⁅dkRelThree _ _ _ _ _ _ _ _, _⁆ - ⁅_, ⁅_, _⁆⁆ ∈ _
    rw [dkRelThree_def, hofx, congrArg (FreeLieAlgebra.of K) hy3, jac_3_1_ne]
    exact sub_mem (add_mem
      (rel1_triv x.2.1 hjk x.2.2.2 z.2.1 z.2.2.1 z.2.2.2 (hzy1'.trans hij) hrj (hf1 ▸ hg2) _
        (Or.inr ⟨hx_eq.symm, hzy1'⟩) hij)
      (rel1_triv y.2.1 hij hx1n z.2.1 z.2.2.1 z.2.2.2 hzy1' hg1 hrj _
        (Or.inl hij) hij))
      (rel1_triv y.2.1 (hij.trans hjk) x.2.2.2 z.2.1 z.2.2.1 z.2.2.2 hzy1' hg1 (hf1 ▸ hg2) _
        (Or.inl hij) hij)

private lemma inter_3_2 {K : Type*} [CommRing K] [Nontrivial K] {n : ℕ}
    {x y z : DKGen n} (hyx1 : y.1.1 < x.1.1) (hzy1' : z.1.1 < y.1.1)
    (hf1 : y.1.2 = x.1.2) (hg1 : z.1.2 = y.1.1)
    (hx_eq : x = dkGen x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2)
    (hofx : FreeLieAlgebra.of K x =
      FreeLieAlgebra.of K (dkGen x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2)) :
    ⁅dkRelThree K y.1.1 x.1.1 x.1.2 y.2.1 hyx1 x.2.2.1 x.2.2.2, FreeLieAlgebra.of K z⁆ -
      ⁅FreeLieAlgebra.of K x,
        dkRelTwo K z.1.1 y.1.1 y.1.2 z.2.1 hzy1' y.2.2.1 y.2.2.2⁆ ∈
      FreeLieAlgebra.lieTrivialMod K (drinfeldKohnoGSBSet K n)
        (FreeMonoid.of x * FreeMonoid.of y * FreeMonoid.of z) := by
  obtain ⟨hij, hjk, hmi, hmj, hmk, hx1n, hy1n⟩ := dkGen_chain hyx1 hzy1'
  have hy2 : dkGen y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2 =
      dkGen y.1.1 x.1.2 y.2.1 (hij.trans hjk) x.2.2.2 := dkGen_ext rfl hf1
  have hz1 : z = dkGen z.1.1 y.1.1 z.2.1 hmi hy1n := dkGen_ext rfl hg1
  have hz2 : dkGen z.1.1 y.1.2 z.2.1 (hmi.trans y.2.2.1) y.2.2.2 =
      dkGen z.1.1 x.1.2 z.2.1 hmk x.2.2.2 := dkGen_ext rfl hf1
  change ⁅dkRelThree _ _ _ _ _ _ _ _, _⁆ - ⁅_, dkRelTwo _ _ _ _ _ _ _ _⁆ ∈ _
  rw [dkRelThree_def, dkRelTwo_def, hofx, hy2,
    congrArg (FreeLieAlgebra.of K) hz1, hz2, jac_3_2 _ _ _ _
    (FreeLieAlgebra.of K (dkGen z.1.1 x.1.1 z.2.1 hmj hx1n))
    (FreeLieAlgebra.of K (dkGen z.1.1 x.1.2 z.2.1 hmk x.2.2.2))]
  exact add_mem (sub_mem (add_mem (sub_mem (sub_mem (add_mem (sub_mem (add_mem
    (rel1_triv x.2.1 hjk x.2.2.2 z.2.1 hmi hy1n hmj hij.ne
      (hij.trans hjk).ne _ (Or.inr ⟨hx_eq.symm, hmi⟩) hij)
    (rel2_triv z.2.1 hmi hij hx1n _ (Or.inl hij) hij))
    (rel2_triv z.2.1 hmi (hij.trans hjk) x.2.2.2 _ (Or.inl hij) hij))
    (rel1_triv y.2.1 (hij.trans hjk) x.2.2.2 z.2.1 hmj hx1n hmi
      hij.ne.symm hjk.ne _ (Or.inl hij) (by simpa using hmj)))
    (rel2_triv z.2.1 hmi (hij.trans hjk) x.2.2.2 _ (Or.inl hij) hmj))
    (rel1_triv y.2.1 hij hx1n z.2.1 hmk x.2.2.2 hmi
      (hij.trans hjk).ne.symm hjk.ne.symm _ (Or.inl hij) (by simpa using hmj)))
    (rel2_triv z.2.1 hmi hij hx1n _ (Or.inl hij) (by simpa using hmj)))
    (rel3_triv z.2.1 hmj hjk x.2.2.2 _ (Or.inr ⟨hx_eq.symm, hmi⟩) (by simpa using hmj)))
    (rel1_triv x.2.1 hjk x.2.2.2 z.2.1 hmi hy1n hmj hij.ne
      (hij.trans hjk).ne _ (Or.inr ⟨hx_eq.symm, hmi⟩) hmj)

private lemma inter_3_3 {K : Type*} [CommRing K] [Nontrivial K] {n : ℕ}
    {x y z : DKGen n} (hyx1 : y.1.1 < x.1.1) (hzy1' : z.1.1 < y.1.1)
    (hf1 : y.1.2 = x.1.2) (hg1 : z.1.2 = y.1.2)
    (hx_eq : x = dkGen x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2)
    (hofx : FreeLieAlgebra.of K x =
      FreeLieAlgebra.of K (dkGen x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2)) :
    ⁅dkRelThree K y.1.1 x.1.1 x.1.2 y.2.1 hyx1 x.2.2.1 x.2.2.2, FreeLieAlgebra.of K z⁆ -
      ⁅FreeLieAlgebra.of K x,
        dkRelThree K z.1.1 y.1.1 y.1.2 z.2.1 hzy1' y.2.2.1 y.2.2.2⁆ ∈
      FreeLieAlgebra.lieTrivialMod K (drinfeldKohnoGSBSet K n)
        (FreeMonoid.of x * FreeMonoid.of y * FreeMonoid.of z) := by
  obtain ⟨hij, hjk, hmi, hmj, hmk, hx1n, hy1n⟩ := dkGen_chain hyx1 hzy1'
  have hy2 : dkGen y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2 =
      dkGen y.1.1 x.1.2 y.2.1 (hij.trans hjk) x.2.2.2 := dkGen_ext rfl hf1
  have hz1 : z = dkGen z.1.1 x.1.2 z.2.1 hmk x.2.2.2 := dkGen_ext rfl (hg1.trans hf1)
  have hz2 : dkGen z.1.1 y.1.2 z.2.1 (hmi.trans y.2.2.1) y.2.2.2 =
      dkGen z.1.1 x.1.2 z.2.1 hmk x.2.2.2 := dkGen_ext rfl hf1
  change ⁅dkRelThree _ _ _ _ _ _ _ _, _⁆ - ⁅_, dkRelThree _ _ _ _ _ _ _ _⁆ ∈ _
  rw [dkRelThree_def, dkRelThree_def, hofx, hy2,
    congrArg (FreeLieAlgebra.of K) hz1, hz2, jac_3_3 _ _ _ _
    (FreeLieAlgebra.of K (dkGen z.1.1 x.1.1 z.2.1 hmj hx1n))
    (FreeLieAlgebra.of K (dkGen z.1.1 y.1.1 z.2.1 hmi hy1n))]
  exact sub_mem (add_mem (sub_mem (add_mem (add_mem (sub_mem (sub_mem (add_mem
    (rel3_triv z.2.1 hmj hjk x.2.2.2 _ (Or.inr ⟨hx_eq.symm, hmi⟩) hij)
    (rel1_triv y.2.1 hij hx1n z.2.1 hmk x.2.2.2 hmi
      (hij.trans hjk).ne.symm hjk.ne.symm _ (Or.inl hij) hij))
    (rel3_triv z.2.1 hmi (hij.trans hjk) x.2.2.2 _ (Or.inl hij) hij))
    (rel3_triv z.2.1 hmi (hij.trans hjk) x.2.2.2 _ (Or.inl hij) hmj))
    (rel1_triv y.2.1 (hij.trans hjk) x.2.2.2 z.2.1 hmj hx1n hmi
      hij.ne.symm hjk.ne _ (Or.inl hij) (by simpa using hmj)))
    (rel1_triv y.2.1 hij hx1n z.2.1 hmk x.2.2.2 hmi
      (hij.trans hjk).ne.symm hjk.ne.symm _ (Or.inl hij) (by simpa using hmj)))
    (rel2_triv z.2.1 hmi hij hx1n _ (Or.inl hij) hmj))
    (rel3_triv z.2.1 hmj hjk x.2.2.2 _ (Or.inr ⟨hx_eq.symm, hmi⟩) (by simpa using hmj)))
    (rel1_triv x.2.1 hjk x.2.2.2 z.2.1 hmi hy1n hmj hij.ne
      (hij.trans hjk).ne _ (Or.inr ⟨hx_eq.symm, hmi⟩) hmj)

/-- Over any nontrivial commutative ring `K`, `drinfeldKohnoGSBSet K n` is a Lie
Gröbner–Shirshov basis in `FreeLieAlgebra K (DKGen n)` with respect to `DegLex`. -/
theorem isLieGrobnerShirshovBasis_drinfeldKohnoGSBSet (K : Type*) [CommRing K] [Nontrivial K]
    (n : ℕ) : FreeLieAlgebra.IsLieGrobnerShirshovBasis K (drinfeldKohnoGSBSet K n) := by
  refine ⟨isLieMonicSet_drinfeldKohnoGSBSet K n, ?_, ?_⟩
  · intro f hfS hf g hgS hg w a b ha hb hw₁ hw₂ hlen
    obtain ⟨x, y, hyx, hyx1, hlf, hf_cases⟩ := leadingWord_of_mem_drinfeldKohnoGSBSet hfS hf
    obtain ⟨y', z, hzy', hzy1', hlg, hg_cases⟩ := leadingWord_of_mem_drinfeldKohnoGSBSet hgS hg
    have ha_pos := FreeMonoid.ne_one_iff_length_pos.mp ha
    have hb_pos := FreeMonoid.ne_one_iff_length_pos.mp hb
    have hweq := congrArg (fun u : FreeMonoid (DKGen n) ↦ u.toList.length) (hw₁.symm.trans hw₂)
    have hlen' : w.toList.length < 4 := by
      simpa [hlf, hlg, FreeMonoid.toList_mul, List.length_append] using hlen
    have hwl : w.toList.length = 2 + b.toList.length := by
      simp [hw₁, hlf, FreeMonoid.toList_mul]; omega
    have hwr : w.toList.length = a.toList.length + 2 := by
      simp [hw₂, hlg, FreeMonoid.toList_mul]
    obtain ⟨c₁, hc₁⟩ := List.length_eq_one_iff.mp (by omega : a.toList.length = 1)
    obtain ⟨c₂, hc₂⟩ := List.length_eq_one_iff.mp (by omega : b.toList.length = 1)
    have hlist := congrArg FreeMonoid.toList (hw₁.symm.trans hw₂); rw [hlf, hlg] at hlist
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, hc₁, hc₂,
      List.cons_append, List.nil_append, List.cons.injEq, and_true] at hlist
    rcases hlist with ⟨hc1_eq, rfl, hc2_eq⟩
    obtain rfl : a = FreeMonoid.of x := FreeMonoid.ext (by simp [hc₁, hc1_eq])
    obtain rfl : b = FreeMonoid.of z := FreeMonoid.ext (by simp [hc₂, hc2_eq])
    rw [FreeLieAlgebra.isLieTrivialMod_iff, FreeLieAlgebra.lieIntersectionComp_def,
      FreeLieAlgebra.specialNormalWord_one_of_gt_gt K hyx hzy' _ hf hlf,
      FreeLieAlgebra.specialNormalWord_of_one_gt_gt K hyx hzy' _ hg hlg, hw₁, hlf]
    have hx_eq : x = dkGen x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2 := Subtype.ext rfl
    have hy_eq : y = dkGen y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2 := Subtype.ext rfl
    have hofx : FreeLieAlgebra.of K x =
        FreeLieAlgebra.of K (dkGen x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2) :=
      congrArg (FreeLieAlgebra.of K) hx_eq
    rcases hf_cases with ⟨hf1, hf2, rfl⟩ | ⟨hf1, rfl⟩ | ⟨hf1, rfl⟩ <;>
      rcases hg_cases with ⟨hg1, hg2, rfl⟩ | ⟨hg1, rfl⟩ | ⟨hg1, rfl⟩
    · exact inter_1_1 hyx1 hzy1' hf1 hf2 hx_eq
    · exact inter_1_2 hyx1 hzy1' hf1 hf2 hg1 hx_eq hy_eq
    · exact inter_1_3 hyx1 hzy1' hf1 hf2 hg1 hx_eq hy_eq
    · exact inter_2_1 hyx1 hzy1' hf1 hg1 hg2 hx_eq hofx
    · exact inter_2_2 hyx1 hzy1' hf1 hg1 hx_eq hofx
    · exact inter_2_3 hyx1 hzy1' hf1 hg1 hx_eq hofx
    · exact inter_3_1 hyx1 hzy1' hf1 hg1 hg2 hx_eq hofx
    · exact inter_3_2 hyx1 hzy1' hf1 hg1 hx_eq hofx
    · exact inter_3_3 hyx1 hzy1' hf1 hg1 hx_eq hofx
  · intro f hfS hf g hgS hg w a b hw₁ hw₂
    obtain ⟨_, _, _, _, hlf, _⟩ := leadingWord_of_mem_drinfeldKohnoGSBSet hfS hf
    obtain ⟨_, _, _, _, hlg, _⟩ := leadingWord_of_mem_drinfeldKohnoGSBSet hgS hg
    have hlen := congrArg (fun u : FreeMonoid (DKGen n) ↦ u.toList.length) (hw₁.symm.trans hw₂)
    rw [hlf, hlg] at hlen
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
      List.length_singleton] at hlen
    obtain rfl : a = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
    obtain rfl : b = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
    obtain rfl : f = g := eq_of_leadingWord_eq_drinfeldKohnoGSBSet hfS hf hgS hg
      (by simpa using hw₁.symm.trans hw₂)
    simp [FreeLieAlgebra.isLieTrivialMod_iff, FreeLieAlgebra.lieInclusionComp_def]

/-- Over `ℤ`, `drinfeldKohnoGSBSet ℤ n` is a Lie Gröbner–Shirshov basis. -/
theorem isLieGrobnerShirshovBasis_drinfeldKohnoGSBSet_int (n : ℕ) :
    FreeLieAlgebra.IsLieGrobnerShirshovBasis ℤ (drinfeldKohnoGSBSet ℤ n) :=
  isLieGrobnerShirshovBasis_drinfeldKohnoGSBSet ℤ n

end GrobnerShirshovBasis

end Papers.arxiv_1305_4546

end
