module
/- Source paper attribution (adapted work):
   Adapted from: Eszter Gselmann, "Notes on the characterization of derivations",
   arXiv:1307.0633 (v1), https://arxiv.org/abs/1307.0633 (to appear in Acta Sci. Math. (Szeged)).
   Copyright (c) 2013 Eszter Gselmann, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/,
   https://creativecommons.org/licenses/by/3.0/legalcode), provided without warranties (see
   Section 5 of CC BY 3.0). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original author is implied.
-/

public import Papers.arxiv_1307_0633.CocycleBase
import Mathlib.RingTheory.Ideal.Maps

/-!
# Positive-Cone Cocycle Equations, Homogeneous Cauchy Cocycles, and Counterexamples

This module builds on `Papers.arxiv_1307_0633.CocycleBase` (re-exporting all of its public
declarations via `public import`) and formalizes:

1. **Ebanks's cocycle theorem on positive cones of ordered integral domains**: over an ordered
   integral domain `A` and a uniquely `A`-divisible unitary `A`-module `X`, a pair `(F, G)` on
   `{a : A // 0 < a} × {a : A // 0 < a}` satisfies $(\alpha)$–$(\varepsilon)$ if and only if it is
   represented by a map on `{a : A // 0 < a}` (and indeed extends to a global map `A → X`), proved
   via the Grothendieck ring of the nonnegative twisted extension semiring.
2. **Homogeneous Cauchy cocycles and Leibniz maps (`\label{T1.2}`)**: forward properties for Cauchy
   differences of Leibniz maps, positive-characteristic counterexamples over `ZMod 3` and `ZMod 2`
   when condition $(\zeta)$ is omitted, and sharp characterizations both in arbitrary characteristic
   (retaining $(\zeta)$) and in characteristic zero or on `{a : A // 0 < a}`.

## Main declarations

- `Derivation.ebanks_cocycle_pos_iff`, `Derivation.ebanks_cocycle_pos_iff_exists_global`
- `Derivation.cauchyDiff_of_isLeibnizMap`, `Derivation.charThreeCounterexample`,
  `Derivation.not_exists_cauchyDiff_charThreeCounterexample`, `Derivation.charTwoCounterexample`,
  `Derivation.not_exists_cauchyDiff_charTwoCounterexample`
- `Derivation.exists_isLeibnizMap_cauchyDiff_iff`,
  `Derivation.exists_isLeibnizMap_cauchyDiff_iff_of_charZero`,
  `Derivation.exists_isLeibnizMap_pos_cauchyDiff_iff`,
  `Derivation.exists_global_isLeibnizMap_pos_cauchyDiff_iff`

## Source correspondence

From `arXiv:1307.0633v1` (`main.tex`, Section 1, lines 190–299):
- `\label{T1.1}` on positive cones: `Derivation.ebanks_cocycle_pos_iff` and
  `Derivation.ebanks_cocycle_pos_iff_exists_global`.
- Equation $(\eta)$ and `\label{T1.2}` (lines 274–297): `Derivation.cauchyDiff_of_isLeibnizMap`,
  `Derivation.exists_isLeibnizMap_cauchyDiff_iff`,
  `Derivation.exists_isLeibnizMap_cauchyDiff_iff_of_charZero`,
  `Derivation.exists_isLeibnizMap_pos_cauchyDiff_iff`, and
  `Derivation.exists_global_isLeibnizMap_pos_cauchyDiff_iff`.

-/

@[expose] public section

namespace Papers.arxiv_1307_0633

namespace Derivation

/-! ### 1. Ebanks's Theorem on Positive Cones of Ordered Integral Domains -/

section OrderedPositiveCone

private structure NonnegExt {A X : Type*} [Semiring A] [PartialOrder A]
    (F₀ G₀ : {a : A // 0 ≤ a} × {a : A // 0 ≤ a} → X) where
  x : X
  a : {a : A // 0 ≤ a}

@[ext]
private lemma NonnegExt.ext {A X : Type*} [Semiring A] [PartialOrder A]
    {F₀ G₀ : {a : A // 0 ≤ a} × {a : A // 0 ≤ a} → X}
    {p q : NonnegExt F₀ G₀} (hx : p.x = q.x) (ha : p.a = q.a) : p = q := by
  cases p; cases q; cases hx; cases ha; rfl

@[instance_reducible]
private def nonnegExtCommSemiring {A X : Type*} [CommRing A] [LinearOrder A]
    [IsStrictOrderedRing A] [AddCommGroup X] [Module A X]
    {F₀ G₀ : {a : A // 0 ≤ a} × {a : A // 0 ≤ a} → X}
    (hα : ∀ a b, F₀ (a, b) = F₀ (b, a))
    (hβ : ∀ a b c : {a : A // 0 ≤ a},
      F₀ (⟨a.1 + b.1, add_nonneg a.2 b.2⟩, c) + F₀ (a, b) =
        F₀ (a, ⟨b.1 + c.1, add_nonneg b.2 c.2⟩) + F₀ (b, c))
    (hγ : ∀ a b, G₀ (a, b) = G₀ (b, a))
    (hδ : ∀ a b c : {a : A // 0 ≤ a},
      c.1 • G₀ (a, b) + G₀ (⟨a.1 * b.1, mul_nonneg a.2 b.2⟩, c) =
        a.1 • G₀ (b, c) + G₀ (a, ⟨b.1 * c.1, mul_nonneg b.2 c.2⟩))
    (hε : ∀ a b c : {a : A // 0 ≤ a},
      F₀ (⟨a.1 * c.1, mul_nonneg a.2 c.2⟩, ⟨b.1 * c.1, mul_nonneg b.2 c.2⟩) - c.1 • F₀ (a, b) =
        G₀ (⟨a.1 + b.1, add_nonneg a.2 b.2⟩, c) - G₀ (a, c) - G₀ (b, c))
    (hF0R : ∀ a, F₀ (a, ⟨0, le_rfl⟩) = 0)
    (hG0R : ∀ a, G₀ (a, ⟨0, le_rfl⟩) = 0)
    (hG1R : ∀ a, G₀ (a, ⟨1, zero_le_one⟩) = 0) :
    CommSemiring (NonnegExt F₀ G₀) := by
  have hF0L : ∀ a, F₀ (⟨0, le_rfl⟩, a) = 0 := fun a ↦ (hα _ a).trans (hF0R a)
  have hG0L : ∀ a, G₀ (⟨0, le_rfl⟩, a) = 0 := fun a ↦ (hγ _ a).trans (hG0R a)
  have hG1L : ∀ a, G₀ (⟨1, zero_le_one⟩, a) = 0 := fun a ↦ (hγ _ a).trans (hG1R a)
  let zeroE : NonnegExt F₀ G₀ := ⟨0, ⟨0, le_rfl⟩⟩
  let oneE : NonnegExt F₀ G₀ := ⟨0, ⟨1, zero_le_one⟩⟩
  let addE : NonnegExt F₀ G₀ → NonnegExt F₀ G₀ → NonnegExt F₀ G₀ :=
    fun p q ↦ ⟨p.x + q.x + F₀ (p.a, q.a), ⟨p.a.1 + q.a.1, add_nonneg p.a.2 q.a.2⟩⟩
  let mulE : NonnegExt F₀ G₀ → NonnegExt F₀ G₀ → NonnegExt F₀ G₀ :=
    fun p q ↦ ⟨q.a.1 • p.x + p.a.1 • q.x + G₀ (p.a, q.a),
      ⟨p.a.1 * q.a.1, mul_nonneg p.a.2 q.a.2⟩⟩
  have hmul_comm : ∀ p q : NonnegExt F₀ G₀, mulE p q = mulE q p := fun p q ↦ by
    refine NonnegExt.ext ?_ (Subtype.ext (mul_comm p.a.1 q.a.1))
    dsimp [mulE]
    rw [hγ p.a q.a]
    abel
  have hright_distrib : ∀ p q r : NonnegExt F₀ G₀,
      mulE (addE p q) r = addE (mulE p r) (mulE q r) := fun p q r ↦ by
    refine NonnegExt.ext ?_ (Subtype.ext (add_mul p.a.1 q.a.1 r.a.1))
    dsimp [mulE, addE]
    simp only [smul_add, add_smul]
    have hε' := sub_eq_iff_eq_add.mp (hε p.a q.a r.a)
    rw [hε']
    have h1 : p.a.1 • r.x + q.a.1 • r.x = (p.a.1 + q.a.1) • r.x := (add_smul _ _ _).symm
    change r.a.1 • p.x + r.a.1 • q.x + r.a.1 • F₀ (p.a, q.a) + (p.a.1 • r.x + q.a.1 • r.x) +
        G₀ (⟨p.a.1 + q.a.1, add_nonneg p.a.2 q.a.2⟩, r.a) =
      r.a.1 • p.x + p.a.1 • r.x + G₀ (p.a, r.a) + (r.a.1 • q.x + q.a.1 • r.x + G₀ (q.a, r.a)) +
        (G₀ (⟨p.a.1 + q.a.1, add_nonneg p.a.2 q.a.2⟩, r.a) - G₀ (p.a, r.a) - G₀ (q.a, r.a) +
          r.a.1 • F₀ (p.a, q.a))
    rw [h1, add_smul]
    abel
  let _ : Zero (NonnegExt F₀ G₀) := ⟨zeroE⟩
  let _ : One (NonnegExt F₀ G₀) := ⟨oneE⟩
  let _ : Add (NonnegExt F₀ G₀) := ⟨addE⟩
  let _ : Mul (NonnegExt F₀ G₀) := ⟨mulE⟩
  let _ : AddCommMonoid (NonnegExt F₀ G₀) :=
    { zero := zeroE
      add := addE
      nsmul := nsmulRec
      nsmul_zero := fun _ ↦ rfl
      nsmul_succ := fun _ _ ↦ rfl
      add_assoc := fun p q r ↦ by
        refine NonnegExt.ext ?_ (Subtype.ext (add_assoc p.a.1 q.a.1 r.a.1))
        change p.x + q.x + F₀ (p.a, q.a) + r.x +
              F₀ (⟨p.a.1 + q.a.1, add_nonneg p.a.2 q.a.2⟩, r.a) =
          p.x + (q.x + r.x + F₀ (q.a, r.a)) +
              F₀ (p.a, ⟨q.a.1 + r.a.1, add_nonneg q.a.2 r.a.2⟩)
        have hβ' := hβ p.a q.a r.a
        calc p.x + q.x + F₀ (p.a, q.a) + r.x +
              F₀ (⟨p.a.1 + q.a.1, add_nonneg p.a.2 q.a.2⟩, r.a)
            = p.x + q.x + r.x +
                (F₀ (⟨p.a.1 + q.a.1, add_nonneg p.a.2 q.a.2⟩, r.a) + F₀ (p.a, q.a)) := by abel
          _ = p.x + q.x + r.x +
                (F₀ (p.a, ⟨q.a.1 + r.a.1, add_nonneg q.a.2 r.a.2⟩) + F₀ (q.a, r.a)) := by
              rw [hβ']
          _ = p.x + (q.x + r.x + F₀ (q.a, r.a)) +
                F₀ (p.a, ⟨q.a.1 + r.a.1, add_nonneg q.a.2 r.a.2⟩) := by abel
      zero_add := fun p ↦ by
        refine NonnegExt.ext ?_ (Subtype.ext (zero_add p.a.1))
        change 0 + p.x + F₀ (⟨0, le_rfl⟩, p.a) = p.x
        rw [hF0L p.a, zero_add, add_zero]
      add_zero := fun p ↦ by
        refine NonnegExt.ext ?_ (Subtype.ext (add_zero p.a.1))
        change p.x + 0 + F₀ (p.a, ⟨0, le_rfl⟩) = p.x
        rw [hF0R p.a, add_zero, add_zero]
      add_comm := fun p q ↦ by
        refine NonnegExt.ext ?_ (Subtype.ext (add_comm p.a.1 q.a.1))
        change p.x + q.x + F₀ (p.a, q.a) = q.x + p.x + F₀ (q.a, p.a)
        rw [hα p.a q.a]
        abel }
  exact
    { mul := mulE
      npow := npowRec
      npow_zero := fun _ ↦ rfl
      npow_succ := fun _ _ ↦ rfl
      zero_mul := fun p ↦ by
        refine NonnegExt.ext ?_ (Subtype.ext (zero_mul p.a.1))
        change p.a.1 • 0 + 0 • p.x + G₀ (⟨0, le_rfl⟩, p.a) = 0
        rw [smul_zero, zero_smul, hG0L p.a, zero_add, add_zero]
      mul_zero := fun p ↦ by
        refine NonnegExt.ext ?_ (Subtype.ext (mul_zero p.a.1))
        change 0 • p.x + p.a.1 • 0 + G₀ (p.a, ⟨0, le_rfl⟩) = 0
        rw [zero_smul, smul_zero, hG0R p.a, add_zero, add_zero]
      mul_assoc := fun p q r ↦ by
        refine NonnegExt.ext ?_ (Subtype.ext (mul_assoc p.a.1 q.a.1 r.a.1))
        change r.a.1 • (q.a.1 • p.x + p.a.1 • q.x + G₀ (p.a, q.a)) + (p.a.1 * q.a.1) • r.x +
            G₀ (⟨p.a.1 * q.a.1, mul_nonneg p.a.2 q.a.2⟩, r.a) =
          (q.a.1 * r.a.1) • p.x + p.a.1 • (r.a.1 • q.x + q.a.1 • r.x + G₀ (q.a, r.a)) +
            G₀ (p.a, ⟨q.a.1 * r.a.1, mul_nonneg q.a.2 r.a.2⟩)
        simp only [smul_add, smul_smul]
        have hδ' := hδ p.a q.a r.a
        rw [mul_comm r.a.1 q.a.1, mul_comm r.a.1 p.a.1]
        calc (q.a.1 * r.a.1) • p.x + (p.a.1 * r.a.1) • q.x + r.a.1 • G₀ (p.a, q.a) +
              (p.a.1 * q.a.1) • r.x + G₀ (⟨p.a.1 * q.a.1, mul_nonneg p.a.2 q.a.2⟩, r.a)
            = (q.a.1 * r.a.1) • p.x + (p.a.1 * r.a.1) • q.x + (p.a.1 * q.a.1) • r.x +
                (r.a.1 • G₀ (p.a, q.a) +
                  G₀ (⟨p.a.1 * q.a.1, mul_nonneg p.a.2 q.a.2⟩, r.a)) := by abel
          _ = (q.a.1 * r.a.1) • p.x + (p.a.1 * r.a.1) • q.x + (p.a.1 * q.a.1) • r.x +
                (p.a.1 • G₀ (q.a, r.a) +
                  G₀ (p.a, ⟨q.a.1 * r.a.1, mul_nonneg q.a.2 r.a.2⟩)) := by rw [hδ']
          _ = (q.a.1 * r.a.1) • p.x +
                ((p.a.1 * r.a.1) • q.x + (p.a.1 * q.a.1) • r.x + p.a.1 • G₀ (q.a, r.a)) +
                G₀ (p.a, ⟨q.a.1 * r.a.1, mul_nonneg q.a.2 r.a.2⟩) := by
              abel
      one_mul := fun p ↦ by
        refine NonnegExt.ext ?_ (Subtype.ext (one_mul p.a.1))
        change p.a.1 • 0 + 1 • p.x + G₀ (⟨1, zero_le_one⟩, p.a) = p.x
        rw [smul_zero, one_smul, hG1L p.a, zero_add, add_zero]
      mul_one := fun p ↦ by
        refine NonnegExt.ext ?_ (Subtype.ext (mul_one p.a.1))
        change 1 • p.x + p.a.1 • 0 + G₀ (p.a, ⟨1, zero_le_one⟩) = p.x
        rw [one_smul, smul_zero, hG1R p.a, add_zero, add_zero]
      mul_comm := hmul_comm
      right_distrib := hright_distrib
      left_distrib := fun p q r ↦ by
        change mulE p (addE q r) = addE (mulE p q) (mulE p r)
        rw [hmul_comm p (addE q r), hright_distrib q r p, hmul_comm q p, hmul_comm r p] }

private def grothSetoid (S : Type*) [CommSemiring S] : Setoid (S × S) where
  r u v := ∃ c : S, u.1 + v.2 + c = v.1 + u.2 + c
  iseqv :=
    { refl := fun _ ↦ ⟨0, rfl⟩
      symm := fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩
      trans := fun {u v w} ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦
        ⟨v.1 + v.2 + c₁ + c₂, by
          calc u.1 + w.2 + (v.1 + v.2 + c₁ + c₂)
              = (u.1 + v.2 + c₁) + (v.1 + w.2 + c₂) := by abel
            _ = (v.1 + u.2 + c₁) + (w.1 + v.2 + c₂) := by rw [h₁, h₂]
            _ = w.1 + u.2 + (v.1 + v.2 + c₁ + c₂) := by abel⟩ }

private def GrothRing (S : Type*) [CommSemiring S] : Type _ :=
  Quotient (grothSetoid S)

@[instance_reducible]
private instance instCommRingGrothRing (S : Type*) [CommSemiring S] :
    CommRing (GrothRing S) := by
  let s := grothSetoid S
  let zeroG : GrothRing S := Quotient.mk s (0, 0)
  let oneG : GrothRing S := Quotient.mk s (1, 0)
  let addG : GrothRing S → GrothRing S → GrothRing S :=
    Quotient.map₂ (fun u v ↦ (u.1 + v.1, u.2 + v.2))
      (fun u₁ u₂ (hu : ∃ c : S, u₁.1 + u₂.2 + c = u₂.1 + u₁.2 + c)
          v₁ v₂ (hv : ∃ c : S, v₁.1 + v₂.2 + c = v₂.1 + v₁.2 + c) ↦ by
        rcases hu with ⟨c₁, hu⟩
        rcases hv with ⟨c₂, hv⟩
        refine ⟨c₁ + c₂, ?_⟩
        change u₁.1 + v₁.1 + (u₂.2 + v₂.2) + (c₁ + c₂) =
          u₂.1 + v₂.1 + (u₁.2 + v₁.2) + (c₁ + c₂)
        calc u₁.1 + v₁.1 + (u₂.2 + v₂.2) + (c₁ + c₂)
            = (u₁.1 + u₂.2 + c₁) + (v₁.1 + v₂.2 + c₂) := by abel
          _ = (u₂.1 + u₁.2 + c₁) + (v₂.1 + v₁.2 + c₂) := by rw [hu, hv]
          _ = u₂.1 + v₂.1 + (u₁.2 + v₁.2) + (c₁ + c₂) := by abel)
  let negG : GrothRing S → GrothRing S :=
    Quotient.map (fun u ↦ (u.2, u.1))
      (fun u₁ u₂ (hu : ∃ c : S, u₁.1 + u₂.2 + c = u₂.1 + u₁.2 + c) ↦ by
        rcases hu with ⟨c, hu⟩
        refine ⟨c, ?_⟩
        change u₁.2 + u₂.1 + c = u₂.2 + u₁.1 + c
        calc u₁.2 + u₂.1 + c = u₂.1 + u₁.2 + c := by abel
          _ = u₁.1 + u₂.2 + c := hu.symm
          _ = u₂.2 + u₁.1 + c := by abel)
  let mulG : GrothRing S → GrothRing S → GrothRing S :=
    Quotient.map₂ (fun u v ↦ (u.1 * v.1 + u.2 * v.2, u.1 * v.2 + u.2 * v.1))
      (fun u₁ u₂ (hu : ∃ c : S, u₁.1 + u₂.2 + c = u₂.1 + u₁.2 + c)
          v₁ v₂ (hv : ∃ c : S, v₁.1 + v₂.2 + c = v₂.1 + v₁.2 + c) ↦ by
        rcases hu with ⟨c₁, hu⟩
        rcases hv with ⟨c₂, hv⟩
        refine ⟨u₁.1 * v₂.2 + u₁.2 * v₂.1 + u₂.1 * v₁.2 + u₂.2 * v₁.1 +
          c₁ * v₁.1 + c₁ * v₁.2 + u₂.1 * c₂ + u₂.2 * c₂, ?_⟩
        change (u₁.1 * v₁.1 + u₁.2 * v₁.2) + (u₂.1 * v₂.2 + u₂.2 * v₂.1) +
            (u₁.1 * v₂.2 + u₁.2 * v₂.1 + u₂.1 * v₁.2 + u₂.2 * v₁.1 +
              c₁ * v₁.1 + c₁ * v₁.2 + u₂.1 * c₂ + u₂.2 * c₂) =
          (u₂.1 * v₂.1 + u₂.2 * v₂.2) + (u₁.1 * v₁.2 + u₁.2 * v₁.1) +
            (u₁.1 * v₂.2 + u₁.2 * v₂.1 + u₂.1 * v₁.2 + u₂.2 * v₁.1 +
              c₁ * v₁.1 + c₁ * v₁.2 + u₂.1 * c₂ + u₂.2 * c₂)
        have hL1 : (u₁.1 + u₂.2 + c₁) * v₁.1 = (u₂.1 + u₁.2 + c₁) * v₁.1 := by rw [hu]
        have hL2 : (u₂.1 + u₁.2 + c₁) * v₁.2 = (u₁.1 + u₂.2 + c₁) * v₁.2 := by rw [hu]
        have hR1 : u₂.1 * (v₁.1 + v₂.2 + c₂) = u₂.1 * (v₂.1 + v₁.2 + c₂) := by rw [hv]
        have hR2 : u₂.2 * (v₂.1 + v₁.2 + c₂) = u₂.2 * (v₁.1 + v₂.2 + c₂) := by rw [hv]
        calc (u₁.1 * v₁.1 + u₁.2 * v₁.2) + (u₂.1 * v₂.2 + u₂.2 * v₂.1) +
              (u₁.1 * v₂.2 + u₁.2 * v₂.1 + u₂.1 * v₁.2 + u₂.2 * v₁.1 +
                c₁ * v₁.1 + c₁ * v₁.2 + u₂.1 * c₂ + u₂.2 * c₂)
            = (u₁.1 + u₂.2 + c₁) * v₁.1 + (u₂.1 + u₁.2 + c₁) * v₁.2 +
                (u₁.1 * v₂.2 + u₁.2 * v₂.1 + u₂.1 * v₂.2 + u₂.2 * v₂.1 +
                  u₂.1 * c₂ + u₂.2 * c₂) := by ring
          _ = (u₂.1 + u₁.2 + c₁) * v₁.1 + (u₁.1 + u₂.2 + c₁) * v₁.2 +
                (u₁.1 * v₂.2 + u₁.2 * v₂.1 + u₂.1 * v₂.2 + u₂.2 * v₂.1 +
                  u₂.1 * c₂ + u₂.2 * c₂) := by rw [hL1, hL2]
          _ = u₂.1 * (v₁.1 + v₂.2 + c₂) + u₂.2 * (v₂.1 + v₁.2 + c₂) +
                (u₁.2 * v₁.1 + u₁.1 * v₁.2 + c₁ * v₁.1 + c₁ * v₁.2 +
                  u₁.1 * v₂.2 + u₁.2 * v₂.1) := by ring
          _ = u₂.1 * (v₂.1 + v₁.2 + c₂) + u₂.2 * (v₁.1 + v₂.2 + c₂) +
                (u₁.2 * v₁.1 + u₁.1 * v₁.2 + c₁ * v₁.1 + c₁ * v₁.2 +
                  u₁.1 * v₂.2 + u₁.2 * v₂.1) := by rw [hR1, hR2]
          _ = (u₂.1 * v₂.1 + u₂.2 * v₂.2) + (u₁.1 * v₁.2 + u₁.2 * v₁.1) +
                (u₁.1 * v₂.2 + u₁.2 * v₂.1 + u₂.1 * v₁.2 + u₂.2 * v₁.1 +
                  c₁ * v₁.1 + c₁ * v₁.2 + u₂.1 * c₂ + u₂.2 * c₂) := by ring)
  let _ : Zero (GrothRing S) := ⟨zeroG⟩
  let _ : One (GrothRing S) := ⟨oneG⟩
  let _ : Add (GrothRing S) := ⟨addG⟩
  let _ : Neg (GrothRing S) := ⟨negG⟩
  let _ : Mul (GrothRing S) := ⟨mulG⟩
  let _ : Sub (GrothRing S) := ⟨fun x y ↦ addG x (negG y)⟩
  let _ : AddCommGroup (GrothRing S) :=
    { zero := zeroG
      add := addG
      neg := negG
      sub := fun x y ↦ addG x (negG y)
      nsmul := nsmulRec
      zsmul := zsmulRec
      nsmul_zero := fun _ ↦ rfl
      nsmul_succ := fun _ _ ↦ rfl
      zsmul_zero' := fun _ ↦ rfl
      zsmul_succ' := fun _ _ ↦ rfl
      zsmul_neg' := fun _ _ ↦ rfl
      add_assoc := fun x y z ↦ by
        refine Quotient.inductionOn₃ x y z fun a b c ↦ Quotient.sound ?_
        refine ⟨0, ?_⟩
        change (a.1 + b.1 + c.1) + (a.2 + (b.2 + c.2)) + 0 =
          (a.1 + (b.1 + c.1)) + (a.2 + b.2 + c.2) + 0
        ring
      zero_add := fun x ↦ by
        refine Quotient.inductionOn x fun a ↦ Quotient.sound ?_
        refine ⟨0, ?_⟩
        change (0 + a.1) + a.2 + 0 = a.1 + (0 + a.2) + 0
        ring
      add_zero := fun x ↦ by
        refine Quotient.inductionOn x fun a ↦ Quotient.sound ?_
        refine ⟨0, ?_⟩
        change (a.1 + 0) + a.2 + 0 = a.1 + (a.2 + 0) + 0
        ring
      neg_add_cancel := fun x ↦ by
        refine Quotient.inductionOn x fun a ↦ Quotient.sound ?_
        refine ⟨0, ?_⟩
        change (a.2 + a.1) + 0 + 0 = 0 + (a.1 + a.2) + 0
        ring
      add_comm := fun x y ↦ by
        refine Quotient.inductionOn₂ x y fun a b ↦ Quotient.sound ?_
        refine ⟨0, ?_⟩
        change (a.1 + b.1) + (b.2 + a.2) + 0 = (b.1 + a.1) + (a.2 + b.2) + 0
        ring
      sub_eq_add_neg := fun _ _ ↦ rfl }
  exact
    { mul := mulG
      npow := npowRec
      npow_zero := fun _ ↦ rfl
      npow_succ := fun _ _ ↦ rfl
      zero_mul := fun x ↦ by
        refine Quotient.inductionOn x fun a ↦ Quotient.sound ?_
        refine ⟨0, ?_⟩
        change (0 * a.1 + 0 * a.2) + 0 + 0 = 0 + (0 * a.2 + 0 * a.1) + 0
        ring
      mul_zero := fun x ↦ by
        refine Quotient.inductionOn x fun a ↦ Quotient.sound ?_
        refine ⟨0, ?_⟩
        change (a.1 * 0 + a.2 * 0) + 0 + 0 = 0 + (a.1 * 0 + a.2 * 0) + 0
        ring
      mul_assoc := fun x y z ↦ by
        refine Quotient.inductionOn₃ x y z fun a b c ↦ Quotient.sound ?_
        refine ⟨0, ?_⟩
        change ((a.1 * b.1 + a.2 * b.2) * c.1 + (a.1 * b.2 + a.2 * b.1) * c.2) +
            (a.1 * (b.1 * c.2 + b.2 * c.1) + a.2 * (b.1 * c.1 + b.2 * c.2)) + 0 =
          (a.1 * (b.1 * c.1 + b.2 * c.2) + a.2 * (b.1 * c.2 + b.2 * c.1)) +
            ((a.1 * b.1 + a.2 * b.2) * c.2 + (a.1 * b.2 + a.2 * b.1) * c.1) + 0
        ring
      one_mul := fun x ↦ by
        refine Quotient.inductionOn x fun a ↦ Quotient.sound ?_
        refine ⟨0, ?_⟩
        change (1 * a.1 + 0 * a.2) + a.2 + 0 = a.1 + (1 * a.2 + 0 * a.1) + 0
        ring
      mul_one := fun x ↦ by
        refine Quotient.inductionOn x fun a ↦ Quotient.sound ?_
        refine ⟨0, ?_⟩
        change (a.1 * 1 + a.2 * 0) + a.2 + 0 = a.1 + (a.1 * 0 + a.2 * 1) + 0
        ring
      mul_comm := fun x y ↦ by
        refine Quotient.inductionOn₂ x y fun a b ↦ Quotient.sound ?_
        refine ⟨0, ?_⟩
        change (a.1 * b.1 + a.2 * b.2) + (b.1 * a.2 + b.2 * a.1) + 0 =
          (b.1 * a.1 + b.2 * a.2) + (a.1 * b.2 + a.2 * b.1) + 0
        ring
      left_distrib := fun x y z ↦ by
        refine Quotient.inductionOn₃ x y z fun a b c ↦ Quotient.sound ?_
        refine ⟨0, ?_⟩
        change (a.1 * (b.1 + c.1) + a.2 * (b.2 + c.2)) +
            ((a.1 * b.2 + a.2 * b.1) + (a.1 * c.2 + a.2 * c.1)) + 0 =
          ((a.1 * b.1 + a.2 * b.2) + (a.1 * c.1 + a.2 * c.2)) +
            (a.1 * (b.2 + c.2) + a.2 * (b.1 + c.1)) + 0
        ring
      right_distrib := fun x y z ↦ by
        refine Quotient.inductionOn₃ x y z fun a b c ↦ Quotient.sound ?_
        refine ⟨0, ?_⟩
        change ((a.1 + b.1) * c.1 + (a.2 + b.2) * c.2) +
            ((a.1 * c.2 + a.2 * c.1) + (b.1 * c.2 + b.2 * c.1)) + 0 =
          ((a.1 * c.1 + a.2 * c.2) + (b.1 * c.1 + b.2 * c.2)) +
            ((a.1 + b.1) * c.2 + (a.2 + b.2) * c.1) + 0
        ring }

/-- Over an ordered integral domain `A` and a uniquely `A`-divisible unitary `A`-module `X`, a pair
of functions `F, G` on pairs of positive elements `A_+ = {a : A // 0 < a}` satisfies the five
cocycle equations $(\alpha)$–$(\varepsilon)$ on `A_+` if and only if there exists a global map
`f : A → X` representing `F` and `G` on `A_+`. -/
theorem ebanks_cocycle_pos_iff_exists_global {A X : Type*} [CommRing A] [LinearOrder A]
    [IsStrictOrderedRing A] [AddCommGroup X] [Module A X] [Module.IsUniquelyDivisible A X]
    {F G : {a : A // 0 < a} × {a : A // 0 < a} → X} :
    ((∀ a b : {a : A // 0 < a}, F (a, b) = F (b, a)) ∧
      (∀ a b c : {a : A // 0 < a},
        F (⟨a.1 + b.1, add_pos a.2 b.2⟩, c) + F (a, b) =
          F (a, ⟨b.1 + c.1, add_pos b.2 c.2⟩) + F (b, c)) ∧
      (∀ a b : {a : A // 0 < a}, G (a, b) = G (b, a)) ∧
      (∀ a b c : {a : A // 0 < a},
        c.1 • G (a, b) + G (⟨a.1 * b.1, mul_pos a.2 b.2⟩, c) =
          a.1 • G (b, c) + G (a, ⟨b.1 * c.1, mul_pos b.2 c.2⟩)) ∧
      ∀ a b c : {a : A // 0 < a},
        F (⟨a.1 * c.1, mul_pos a.2 c.2⟩, ⟨b.1 * c.1, mul_pos b.2 c.2⟩) - c.1 • F (a, b) =
          G (⟨a.1 + b.1, add_pos a.2 b.2⟩, c) - G (a, c) - G (b, c)) ↔
      ∃ f : A → X,
        (∀ a b : {a : A // 0 < a}, F (a, b) = f (a.1 + b.1) - f a.1 - f b.1) ∧
        ∀ a b : {a : A // 0 < a}, G (a, b) = f (a.1 * b.1) - a.1 • f b.1 - b.1 • f a.1 := by
  constructor
  · rintro ⟨hα, hβ, hγ, hδ, hε⟩
    classical
    let oneP : {a : A // 0 < a} := ⟨1, one_pos⟩
    let f₀ : A → X := fun a ↦ -(a • G (oneP, oneP))
    let G' : {a : A // 0 < a} × {a : A // 0 < a} → X := fun p ↦
      G p - (f₀ (p.1.1 * p.2.1) - p.1.1 • f₀ p.2.1 - p.2.1 • f₀ p.1.1)
    have hG'eq : ∀ a b : {a : A // 0 < a},
        G' (a, b) = G (a, b) - (a.1 * b.1) • G (oneP, oneP) := fun a b ↦ by
      dsimp [G', f₀]
      simp only [smul_neg, mul_smul]
      have hcomm : b.1 • (a.1 • G (oneP, oneP)) = a.1 • (b.1 • G (oneP, oneP)) := by
        rw [← mul_smul, mul_comm b.1 a.1, mul_smul]
      rw [hcomm]
      abel
    have hγ' : ∀ a b, G' (a, b) = G' (b, a) := fun a b ↦ by
      rw [hG'eq, hG'eq, hγ a b, mul_comm a.1 b.1]
    have hδ' : ∀ a b c : {a : A // 0 < a},
        c.1 • G' (a, b) + G' (⟨a.1 * b.1, mul_pos a.2 b.2⟩, c) =
          a.1 • G' (b, c) + G' (a, ⟨b.1 * c.1, mul_pos b.2 c.2⟩) := fun a b c ↦ by
      rw [hG'eq, hG'eq, hG'eq, hG'eq]
      simp only [smul_sub, smul_smul]
      have h1 := hδ a b c
      rw [mul_comm c.1 (a.1 * b.1)]
      calc c.1 • G (a, b) - (a.1 * b.1 * c.1) • G (oneP, oneP) +
            (G (⟨a.1 * b.1, mul_pos a.2 b.2⟩, c) -
              (a.1 * b.1 * c.1) • G (oneP, oneP))
          = (c.1 • G (a, b) + G (⟨a.1 * b.1, mul_pos a.2 b.2⟩, c)) -
              (a.1 * b.1 * c.1) • G (oneP, oneP) -
              (a.1 * b.1 * c.1) • G (oneP, oneP) := by abel
        _ = (a.1 • G (b, c) + G (a, ⟨b.1 * c.1, mul_pos b.2 c.2⟩)) -
              (a.1 * b.1 * c.1) • G (oneP, oneP) -
              (a.1 * b.1 * c.1) • G (oneP, oneP) := by rw [h1]
        _ = a.1 • G (b, c) - (a.1 * (b.1 * c.1)) • G (oneP, oneP) +
              (G (a, ⟨b.1 * c.1, mul_pos b.2 c.2⟩) -
                (a.1 * (b.1 * c.1)) • G (oneP, oneP)) := by
            simp only [mul_assoc]
            abel
    have hε' : ∀ a b c : {a : A // 0 < a},
        F (⟨a.1 * c.1, mul_pos a.2 c.2⟩, ⟨b.1 * c.1, mul_pos b.2 c.2⟩) - c.1 • F (a, b) =
          G' (⟨a.1 + b.1, add_pos a.2 b.2⟩, c) - G' (a, c) - G' (b, c) := fun a b c ↦ by
      rw [hG'eq, hG'eq, hG'eq, add_mul, add_smul]
      rw [hε a b c]
      abel
    have hG'11 : G' (oneP, oneP) = 0 := by
      rw [hG'eq]
      simp [oneP]
    have hG'1R : ∀ a : {a : A // 0 < a}, G' (a, oneP) = 0 := fun a ↦ by
      have h := hδ' a oneP oneP
      have h1 : (⟨a.1 * 1, mul_pos a.2 one_pos⟩ : {a : A // 0 < a}) = a := Subtype.ext (mul_one a.1)
      have h2 : (⟨(1 : A) * 1, mul_pos one_pos one_pos⟩ : {a : A // 0 < a}) = oneP :=
        Subtype.ext (mul_one 1)
      rw [h1, h2, hG'11, one_smul, smul_zero, zero_add] at h
      have hsub := congr_arg (fun z ↦ z - G' (a, oneP)) h
      simpa using hsub
    let F₀ : {a : A // 0 ≤ a} × {a : A // 0 ≤ a} → X := fun p ↦
      if h : 0 < p.1.1 ∧ 0 < p.2.1 then F (⟨p.1.1, h.1⟩, ⟨p.2.1, h.2⟩) else 0
    let G₀ : {a : A // 0 ≤ a} × {a : A // 0 ≤ a} → X := fun p ↦
      if h : 0 < p.1.1 ∧ 0 < p.2.1 then G' (⟨p.1.1, h.1⟩, ⟨p.2.1, h.2⟩) else 0
    have hF₀_pos : ∀ {a b : {a : A // 0 ≤ a}} (ha : 0 < a.1) (hb : 0 < b.1),
        F₀ (a, b) = F (⟨a.1, ha⟩, ⟨b.1, hb⟩) := fun ha hb ↦
      dite_eq_left ⟨ha, hb⟩
    have hG₀_pos : ∀ {a b : {a : A // 0 ≤ a}} (ha : 0 < a.1) (hb : 0 < b.1),
        G₀ (a, b) = G' (⟨a.1, ha⟩, ⟨b.1, hb⟩) := fun ha hb ↦
      dite_eq_left ⟨ha, hb⟩
    have hF₀_zeroL : ∀ a : {a : A // 0 ≤ a}, F₀ (⟨0, le_rfl⟩, a) = 0 := fun _ ↦
      dite_eq_right fun h ↦ lt_irrefl (0 : A) h.1
    have hF₀_zeroR : ∀ a : {a : A // 0 ≤ a}, F₀ (a, ⟨0, le_rfl⟩) = 0 := fun _ ↦
      dite_eq_right fun h ↦ lt_irrefl (0 : A) h.2
    have hG₀_zeroL : ∀ a : {a : A // 0 ≤ a}, G₀ (⟨0, le_rfl⟩, a) = 0 := fun _ ↦
      dite_eq_right fun h ↦ lt_irrefl (0 : A) h.1
    have hG₀_zeroR : ∀ a : {a : A // 0 ≤ a}, G₀ (a, ⟨0, le_rfl⟩) = 0 := fun _ ↦
      dite_eq_right fun h ↦ lt_irrefl (0 : A) h.2
    have hG₀_oneR : ∀ a : {a : A // 0 ≤ a}, G₀ (a, ⟨1, zero_le_one⟩) = 0 := fun a ↦ by
      rcases eq_or_lt_of_le a.2 with ha0 | ha_pos
      · have ha' : a = ⟨0, le_rfl⟩ := Subtype.ext ha0.symm
        rw [ha', hG₀_zeroL]
      · rw [hG₀_pos ha_pos one_pos]
        exact hG'1R ⟨a.1, ha_pos⟩
    have hα₀ : ∀ a b, F₀ (a, b) = F₀ (b, a) := fun a b ↦ by
      rcases eq_or_lt_of_le a.2 with ha0 | ha_pos
      · have ha' : a = ⟨0, le_rfl⟩ := Subtype.ext ha0.symm
        rw [ha', hF₀_zeroL, hF₀_zeroR]
      · rcases eq_or_lt_of_le b.2 with hb0 | hb_pos
        · have hb' : b = ⟨0, le_rfl⟩ := Subtype.ext hb0.symm
          rw [hb', hF₀_zeroR, hF₀_zeroL]
        · rw [hF₀_pos ha_pos hb_pos, hF₀_pos hb_pos ha_pos]
          exact hα ⟨a.1, ha_pos⟩ ⟨b.1, hb_pos⟩
    have hγ₀ : ∀ a b, G₀ (a, b) = G₀ (b, a) := fun a b ↦ by
      rcases eq_or_lt_of_le a.2 with ha0 | ha_pos
      · have ha' : a = ⟨0, le_rfl⟩ := Subtype.ext ha0.symm
        rw [ha', hG₀_zeroL, hG₀_zeroR]
      · rcases eq_or_lt_of_le b.2 with hb0 | hb_pos
        · have hb' : b = ⟨0, le_rfl⟩ := Subtype.ext hb0.symm
          rw [hb', hG₀_zeroR, hG₀_zeroL]
        · rw [hG₀_pos ha_pos hb_pos, hG₀_pos hb_pos ha_pos]
          exact hγ' ⟨a.1, ha_pos⟩ ⟨b.1, hb_pos⟩
    have hβ₀ : ∀ a b c : {a : A // 0 ≤ a},
        F₀ (⟨a.1 + b.1, add_nonneg a.2 b.2⟩, c) + F₀ (a, b) =
          F₀ (a, ⟨b.1 + c.1, add_nonneg b.2 c.2⟩) + F₀ (b, c) := fun a b c ↦ by
      rcases eq_or_lt_of_le a.2 with ha0 | ha_pos
      · have hzero_ab : (⟨a.1 + b.1, add_nonneg a.2 b.2⟩ : {x : A // 0 ≤ x}) = b :=
          Subtype.ext (by change a.1 + b.1 = b.1; rw [← ha0, zero_add])
        have ha' : a = ⟨0, le_rfl⟩ := Subtype.ext ha0.symm
        rw [hzero_ab, ha', hF₀_zeroL, hF₀_zeroL, add_zero, zero_add]
      · rcases eq_or_lt_of_le b.2 with hb0 | hb_pos
        · have h1 : (⟨a.1 + b.1, add_nonneg a.2 b.2⟩ : {x : A // 0 ≤ x}) = a :=
            Subtype.ext (by change a.1 + b.1 = a.1; rw [← hb0, add_zero])
          have h2 : (⟨b.1 + c.1, add_nonneg b.2 c.2⟩ : {x : A // 0 ≤ x}) = c :=
            Subtype.ext (by change b.1 + c.1 = c.1; rw [← hb0, zero_add])
          have hb' : b = ⟨0, le_rfl⟩ := Subtype.ext hb0.symm
          rw [h1, h2, hb', hF₀_zeroR, hF₀_zeroL, add_zero]
        · rcases eq_or_lt_of_le c.2 with hc0 | hc_pos
          · have hzero_bc : (⟨b.1 + c.1, add_nonneg b.2 c.2⟩ : {x : A // 0 ≤ x}) = b :=
              Subtype.ext (by change b.1 + c.1 = b.1; rw [← hc0, add_zero])
            have hc' : c = ⟨0, le_rfl⟩ := Subtype.ext hc0.symm
            rw [hzero_bc, hc', hF₀_zeroR, hF₀_zeroR, zero_add, add_zero]
          · rw [hF₀_pos (add_pos ha_pos hb_pos) hc_pos, hF₀_pos ha_pos hb_pos,
              hF₀_pos ha_pos (add_pos hb_pos hc_pos), hF₀_pos hb_pos hc_pos]
            exact hβ ⟨a.1, ha_pos⟩ ⟨b.1, hb_pos⟩ ⟨c.1, hc_pos⟩
    have hδ₀ : ∀ a b c : {a : A // 0 ≤ a},
        c.1 • G₀ (a, b) + G₀ (⟨a.1 * b.1, mul_nonneg a.2 b.2⟩, c) =
          a.1 • G₀ (b, c) + G₀ (a, ⟨b.1 * c.1, mul_nonneg b.2 c.2⟩) := fun a b c ↦ by
      rcases eq_or_lt_of_le a.2 with ha0 | ha_pos
      · have hzero : (⟨a.1 * b.1, mul_nonneg a.2 b.2⟩ : {x : A // 0 ≤ x}) = ⟨0, le_rfl⟩ :=
          Subtype.ext (by change a.1 * b.1 = 0; rw [← ha0, zero_mul])
        have ha' : a = ⟨0, le_rfl⟩ := Subtype.ext ha0.symm
        rw [hzero, ha', hG₀_zeroL, hG₀_zeroL]
        change c.1 • (0 : X) + 0 = (0 : A) • G₀ (b, c) + G₀ (⟨0, le_rfl⟩, _)
        rw [hG₀_zeroL]
        simp
      · rcases eq_or_lt_of_le b.2 with hb0 | hb_pos
        · have h1 : (⟨a.1 * b.1, mul_nonneg a.2 b.2⟩ : {x : A // 0 ≤ x}) = ⟨0, le_rfl⟩ :=
            Subtype.ext (by change a.1 * b.1 = 0; rw [← hb0, mul_zero])
          have h2 : (⟨b.1 * c.1, mul_nonneg b.2 c.2⟩ : {x : A // 0 ≤ x}) = ⟨0, le_rfl⟩ :=
            Subtype.ext (by change b.1 * c.1 = 0; rw [← hb0, zero_mul])
          have hb' : b = ⟨0, le_rfl⟩ := Subtype.ext hb0.symm
          rw [h1, h2, hb', hG₀_zeroR, hG₀_zeroL, smul_zero, smul_zero, add_zero]
        · rcases eq_or_lt_of_le c.2 with hc0 | hc_pos
          · have h1 : (⟨b.1 * c.1, mul_nonneg b.2 c.2⟩ : {x : A // 0 ≤ x}) = ⟨0, le_rfl⟩ :=
              Subtype.ext (by change b.1 * c.1 = 0; rw [← hc0, mul_zero])
            have hc' : c = ⟨0, le_rfl⟩ := Subtype.ext hc0.symm
            rw [h1, hc', hG₀_zeroR, hG₀_zeroR, hG₀_zeroR]
            simp only [smul_zero, add_zero]
            change (0 : A) • G₀ (a, b) = 0
            simp
          · rw [hG₀_pos ha_pos hb_pos, hG₀_pos (mul_pos ha_pos hb_pos) hc_pos,
              hG₀_pos hb_pos hc_pos, hG₀_pos ha_pos (mul_pos hb_pos hc_pos)]
            exact hδ' ⟨a.1, ha_pos⟩ ⟨b.1, hb_pos⟩ ⟨c.1, hc_pos⟩
    have hε₀ : ∀ a b c : {a : A // 0 ≤ a},
        F₀ (⟨a.1 * c.1, mul_nonneg a.2 c.2⟩, ⟨b.1 * c.1, mul_nonneg b.2 c.2⟩) - c.1 • F₀ (a, b) =
          G₀ (⟨a.1 + b.1, add_nonneg a.2 b.2⟩, c) - G₀ (a, c) - G₀ (b, c) := fun a b c ↦ by
      rcases eq_or_lt_of_le c.2 with hc0 | hc_pos
      · have h1 : (⟨a.1 * c.1, mul_nonneg a.2 c.2⟩ : {x : A // 0 ≤ x}) = ⟨0, le_rfl⟩ :=
          Subtype.ext (by change a.1 * c.1 = 0; rw [← hc0, mul_zero])
        have h2 : (⟨b.1 * c.1, mul_nonneg b.2 c.2⟩ : {x : A // 0 ≤ x}) = ⟨0, le_rfl⟩ :=
          Subtype.ext (by change b.1 * c.1 = 0; rw [← hc0, mul_zero])
        have hc' : c = ⟨0, le_rfl⟩ := Subtype.ext hc0.symm
        rw [h1, h2, hc', hF₀_zeroL, hG₀_zeroR, hG₀_zeroR, hG₀_zeroR]
        simp
      · rcases eq_or_lt_of_le a.2 with ha0 | ha_pos
        · have h1 : (⟨a.1 * c.1, mul_nonneg a.2 c.2⟩ : {x : A // 0 ≤ x}) = ⟨0, le_rfl⟩ :=
            Subtype.ext (by change a.1 * c.1 = 0; rw [← ha0, zero_mul])
          have h2 : (⟨a.1 + b.1, add_nonneg a.2 b.2⟩ : {x : A // 0 ≤ x}) = b :=
            Subtype.ext (by change a.1 + b.1 = b.1; rw [← ha0, zero_add])
          have ha' : a = ⟨0, le_rfl⟩ := Subtype.ext ha0.symm
          rw [h1, h2, ha', hF₀_zeroL, hF₀_zeroL, hG₀_zeroL]
          simp
        · rcases eq_or_lt_of_le b.2 with hb0 | hb_pos
          · have h1 : (⟨b.1 * c.1, mul_nonneg b.2 c.2⟩ : {x : A // 0 ≤ x}) = ⟨0, le_rfl⟩ :=
              Subtype.ext (by change b.1 * c.1 = 0; rw [← hb0, zero_mul])
            have h2 : (⟨a.1 + b.1, add_nonneg a.2 b.2⟩ : {x : A // 0 ≤ x}) = a :=
              Subtype.ext (by change a.1 + b.1 = a.1; rw [← hb0, add_zero])
            have hb' : b = ⟨0, le_rfl⟩ := Subtype.ext hb0.symm
            rw [h1, h2, hb', hF₀_zeroR, hF₀_zeroR, hG₀_zeroL]
            simp
          · rw [hF₀_pos (mul_pos ha_pos hc_pos) (mul_pos hb_pos hc_pos), hF₀_pos ha_pos hb_pos,
              hG₀_pos (add_pos ha_pos hb_pos) hc_pos, hG₀_pos ha_pos hc_pos,
              hG₀_pos hb_pos hc_pos]
            exact hε' ⟨a.1, ha_pos⟩ ⟨b.1, hb_pos⟩ ⟨c.1, hc_pos⟩
    let _ : CommSemiring (NonnegExt F₀ G₀) :=
      nonnegExtCommSemiring hα₀ hβ₀ hγ₀ hδ₀ hε₀ hF₀_zeroR hG₀_zeroR hG₀_oneR
    have hE₀_zero : (0 : NonnegExt F₀ G₀) = ⟨0, ⟨0, le_rfl⟩⟩ := rfl
    have hE₀_one : (1 : NonnegExt F₀ G₀) = ⟨0, ⟨1, zero_le_one⟩⟩ := rfl
    have hE₀_add : ∀ p q : NonnegExt F₀ G₀,
        p + q = ⟨p.x + q.x + F₀ (p.a, q.a), ⟨p.a.1 + q.a.1, add_nonneg p.a.2 q.a.2⟩⟩ :=
      fun _ _ ↦ rfl
    have hE₀_mul : ∀ p q : NonnegExt F₀ G₀,
        p * q = ⟨q.a.1 • p.x + p.a.1 • q.x + G₀ (p.a, q.a),
          ⟨p.a.1 * q.a.1, mul_nonneg p.a.2 q.a.2⟩⟩ :=
      fun _ _ ↦ rfl
    let R := GrothRing (NonnegExt F₀ G₀)
    let ι : NonnegExt F₀ G₀ → R := fun u ↦ Quotient.mk (grothSetoid (NonnegExt F₀ G₀)) (u, 0)
    have hE₀_cancel : ∀ p q r : NonnegExt F₀ G₀, p + q = p + r → q = r := fun p q r h ↦ by
      have ha : p.a.1 + q.a.1 = p.a.1 + r.a.1 := congr_arg (fun z ↦ z.a.1) h
      have hqa : q.a = r.a := Subtype.ext (add_left_cancel ha)
      have hx : p.x + q.x + F₀ (p.a, q.a) = p.x + r.x + F₀ (p.a, r.a) :=
        congr_arg NonnegExt.x h
      rw [hqa] at hx
      have hqx : q.x = r.x := add_left_cancel (add_right_cancel hx)
      exact NonnegExt.ext hqx hqa
    have hι_inj : Function.Injective ι := fun u v huv ↦ by
      obtain ⟨c, hc⟩ := Quotient.exact huv
      rw [add_zero, add_zero] at hc
      rw [add_comm u c, add_comm v c] at hc
      exact hE₀_cancel c u v hc
    have hι_add : ∀ u v : NonnegExt F₀ G₀, ι (u + v) = ι u + ι v := fun u v ↦
      Quotient.sound ⟨0, by change (u + v) + (0 + 0) + 0 = (u + v) + 0 + 0; simp⟩
    have hι_mul : ∀ u v : NonnegExt F₀ G₀, ι (u * v) = ι u * ι v := fun u v ↦
      Quotient.sound ⟨0, by
        change u * v + (u * 0 + 0 * v) + 0 = (u * v + 0 * 0) + 0 + 0
        simp⟩
    let π_E₀ : NonnegExt F₀ G₀ → A := fun p ↦ p.a.1
    have hπ_E₀_add : ∀ p q : NonnegExt F₀ G₀, π_E₀ (p + q) = π_E₀ p + π_E₀ q := fun _ _ ↦ rfl
    have hπ_E₀_mul : ∀ p q : NonnegExt F₀ G₀, π_E₀ (p * q) = π_E₀ p * π_E₀ q := fun _ _ ↦ rfl
    let π_R : R →+* A :=
      { toFun := Quotient.lift (fun u ↦ π_E₀ u.1 - π_E₀ u.2) (fun u v ⟨c, hc⟩ ↦ by
          have hc' := congr_arg π_E₀ hc
          simp only [hπ_E₀_add] at hc'
          have hsub : π_E₀ u.1 + π_E₀ v.2 = π_E₀ v.1 + π_E₀ u.2 := add_right_cancel hc'
          exact sub_eq_sub_iff_add_eq_add.mpr hsub)
        map_one' := by change π_E₀ 1 - π_E₀ 0 = 1; simp [π_E₀, hE₀_one, hE₀_zero]
        map_mul' := fun x y ↦ by
          refine Quotient.inductionOn₂ x y fun u v ↦ ?_
          change π_E₀ (u.1 * v.1 + u.2 * v.2) - π_E₀ (u.1 * v.2 + u.2 * v.1) =
            (π_E₀ u.1 - π_E₀ u.2) * (π_E₀ v.1 - π_E₀ v.2)
          simp only [hπ_E₀_add, hπ_E₀_mul]
          ring
        map_zero' := by change π_E₀ 0 - π_E₀ 0 = 0; simp
        map_add' := fun x y ↦ by
          refine Quotient.inductionOn₂ x y fun u v ↦ ?_
          change π_E₀ (u.1 + v.1) - π_E₀ (u.2 + v.2) =
            (π_E₀ u.1 - π_E₀ u.2) + (π_E₀ v.1 - π_E₀ v.2)
          simp only [hπ_E₀_add]
          ring }
    have hker_repr : ∀ z ∈ RingHom.ker π_R, ∃ x : X, z = ι ⟨x, ⟨0, le_rfl⟩⟩ := by
      intro z hz
      refine Quotient.inductionOn z (fun u hz' ↦ ?_) hz
      have hπz : π_E₀ u.1 - π_E₀ u.2 = 0 := hz'
      have ha_eq : u.1.a = u.2.a := Subtype.ext (sub_eq_zero.mp hπz)
      refine ⟨u.1.x - u.2.x, Quotient.sound ⟨0, ?_⟩⟩
      change u.1 + 0 + 0 = ⟨u.1.x - u.2.x, ⟨0, le_rfl⟩⟩ + u.2 + 0
      rw [add_zero, add_zero, add_zero, hE₀_add]
      refine NonnegExt.ext ?_ (Subtype.ext (by simp [ha_eq]))
      dsimp
      rw [hF₀_zeroL, add_zero, sub_add_cancel]
    have hι_zero_inj : ∀ x y : X, ι ⟨x, ⟨0, le_rfl⟩⟩ = ι ⟨y, ⟨0, le_rfl⟩⟩ → x = y := by
      intro x y hxy
      exact congr_arg NonnegExt.x (hι_inj hxy)
    have hι_zero_add : ∀ x y : X,
        ι ⟨x + y, ⟨0, le_rfl⟩⟩ = ι ⟨x, ⟨0, le_rfl⟩⟩ + ι ⟨y, ⟨0, le_rfl⟩⟩ := fun x y ↦ by
      rw [← hι_add]
      congr 1
      refine NonnegExt.ext ?_ (Subtype.ext (add_zero 0).symm)
      rw [hE₀_add]
      dsimp
      rw [hF₀_zeroR, add_zero]
    have hι_zero_smul : ∀ (a : {x : A // 0 ≤ x}) (x : X),
        ι ⟨0, a⟩ * ι ⟨x, ⟨0, le_rfl⟩⟩ = ι ⟨a.1 • x, ⟨0, le_rfl⟩⟩ := fun a x ↦ by
      rw [← hι_mul]
      congr 1
      refine NonnegExt.ext ?_ (Subtype.ext (mul_zero a.1))
      rw [hE₀_mul]
      dsimp
      rw [zero_smul, zero_add, hG₀_zeroR, add_zero]
    let s : A → R := fun a ↦
      if ha : 0 ≤ a then ι ⟨0, ⟨a, ha⟩⟩ else -ι ⟨0, ⟨-a, neg_nonneg.mpr (le_of_not_ge ha)⟩⟩
    have hπ_s : ∀ a : A, π_R (s a) = a := fun a ↦ by
      dsimp [s]
      split_ifs with ha
      · change π_E₀ ⟨0, ⟨a, ha⟩⟩ - π_E₀ 0 = a
        simp [π_E₀, hE₀_zero]
      · rw [map_neg]
        change -(π_E₀ ⟨0, ⟨-a, neg_nonneg.mpr (le_of_not_ge ha)⟩⟩ - π_E₀ 0) = a
        simp [π_E₀, hE₀_zero]
    have hs_pos : ∀ a : {a : A // 0 < a}, s a.1 = ι ⟨0, ⟨a.1, a.2.le⟩⟩ := fun a ↦
      dite_eq_left a.2.le
    have hFA_exists : ∀ a b : A,
        ∃ z : X, s a + s b - s (a + b) = ι ⟨z, ⟨0, le_rfl⟩⟩ := fun a b ↦ by
      apply hker_repr
      rw [RingHom.mem_ker, map_sub, map_add, hπ_s, hπ_s, hπ_s]
      abel
    have hGA_exists : ∀ a b : A,
        ∃ z : X, s a * s b - s (a * b) = ι ⟨z, ⟨0, le_rfl⟩⟩ := fun a b ↦ by
      apply hker_repr
      rw [RingHom.mem_ker, map_sub, map_mul, hπ_s, hπ_s, hπ_s]
      abel
    choose F_A hF_A using hFA_exists
    choose G_A hG_A using hGA_exists
    have hF_A_pos : ∀ a b : {a : A // 0 < a}, F_A a.1 b.1 = F (a, b) := fun a b ↦ by
      apply hι_zero_inj
      rw [← hF_A a.1 b.1, hs_pos ⟨a.1 + b.1, add_pos a.2 b.2⟩, hs_pos a, hs_pos b]
      have hsum : (⟨0, ⟨a.1, a.2.le⟩⟩ : NonnegExt F₀ G₀) + ⟨0, ⟨b.1, b.2.le⟩⟩ =
          ⟨F (a, b), ⟨a.1 + b.1, (add_pos a.2 b.2).le⟩⟩ := by
        refine NonnegExt.ext ?_ (Subtype.ext rfl)
        rw [hE₀_add]
        dsimp
        rw [zero_add, hF₀_pos a.2 b.2]
        exact zero_add _
      have hsum2 : (⟨F (a, b), ⟨a.1 + b.1, (add_pos a.2 b.2).le⟩⟩ : NonnegExt F₀ G₀) =
          ⟨F (a, b), ⟨0, le_rfl⟩⟩ + ⟨0, ⟨a.1 + b.1, (add_pos a.2 b.2).le⟩⟩ := by
        refine NonnegExt.ext ?_ (Subtype.ext (zero_add _).symm)
        rw [hE₀_add]
        dsimp
        rw [add_zero, hF₀_zeroL, add_zero]
      have hca : (⟨a.1 + b.1, (add_pos a.2 b.2).le⟩ : {x : A // 0 ≤ x}) =
          ⟨(⟨a.1 + b.1, add_pos a.2 b.2⟩ : {x : A // 0 < x}).1,
            (⟨a.1 + b.1, add_pos a.2 b.2⟩ : {x : A // 0 < x}).2.le⟩ := rfl
      rw [← hca, ← hι_add, hsum, hsum2, hι_add]
      abel
    have hG_A_pos : ∀ a b : {a : A // 0 < a}, G_A a.1 b.1 = G' (a, b) := fun a b ↦ by
      apply hι_zero_inj
      rw [← hG_A a.1 b.1, hs_pos ⟨a.1 * b.1, mul_pos a.2 b.2⟩, hs_pos a, hs_pos b]
      have hprod : (⟨0, ⟨a.1, a.2.le⟩⟩ : NonnegExt F₀ G₀) * ⟨0, ⟨b.1, b.2.le⟩⟩ =
          ⟨G' (a, b), ⟨a.1 * b.1, (mul_pos a.2 b.2).le⟩⟩ := by
        refine NonnegExt.ext ?_ (Subtype.ext rfl)
        rw [hE₀_mul]
        dsimp
        rw [smul_zero, smul_zero, zero_add, zero_add, hG₀_pos a.2 b.2]
      have hprod2 : (⟨G' (a, b), ⟨a.1 * b.1, (mul_pos a.2 b.2).le⟩⟩ : NonnegExt F₀ G₀) =
          ⟨G' (a, b), ⟨0, le_rfl⟩⟩ + ⟨0, ⟨a.1 * b.1, (mul_pos a.2 b.2).le⟩⟩ := by
        refine NonnegExt.ext ?_ (Subtype.ext (zero_add _).symm)
        rw [hE₀_add]
        dsimp
        rw [add_zero, hF₀_zeroL, add_zero]
      have hca : (⟨a.1 * b.1, (mul_pos a.2 b.2).le⟩ : {x : A // 0 ≤ x}) =
          ⟨(⟨a.1 * b.1, mul_pos a.2 b.2⟩ : {x : A // 0 < x}).1,
            (⟨a.1 * b.1, mul_pos a.2 b.2⟩ : {x : A // 0 < x}).2.le⟩ := rfl
      rw [← hca, ← hι_mul, hprod, hprod2, hι_add]
      exact add_sub_cancel_right _ _
    have hmul_ι_zero : ∀ (a : A) (x : X),
        s a * ι ⟨x, ⟨0, le_rfl⟩⟩ = ι ⟨a • x, ⟨0, le_rfl⟩⟩ := fun a x ↦ by
      dsimp [s]
      split_ifs with ha
      · exact hι_zero_smul ⟨a, ha⟩ x
      · rw [neg_mul, hι_zero_smul ⟨-a, neg_nonneg.mpr (le_of_not_ge ha)⟩ x, neg_smul]
        rw [neg_eq_iff_add_eq_zero, ← hι_zero_add, neg_add_cancel]
        exact Quotient.sound ⟨0, by simp [hE₀_zero]⟩
    have hα_A : ∀ a b : A, F_A a b = F_A b a := fun a b ↦ by
      apply hι_zero_inj
      rw [← hF_A a b, ← hF_A b a, add_comm a b]
      abel
    have hβ_A : ∀ a b c : A, F_A (a + b) c + F_A a b = F_A a (b + c) + F_A b c := fun a b c ↦ by
      apply hι_zero_inj
      rw [hι_zero_add, hι_zero_add, ← hF_A (a + b) c, ← hF_A a b, ← hF_A a (b + c), ← hF_A b c,
        add_assoc a b c]
      abel
    have hγ_A : ∀ a b : A, G_A a b = G_A b a := fun a b ↦ by
      apply hι_zero_inj
      rw [← hG_A a b, ← hG_A b a, mul_comm a b, mul_comm (s a) (s b)]
    have hδ_A : ∀ a b c : A,
        c • G_A a b + G_A (a * b) c = a • G_A b c + G_A a (b * c) := fun a b c ↦ by
      apply hι_zero_inj
      rw [hι_zero_add, hι_zero_add, ← hmul_ι_zero c (G_A a b), ← hmul_ι_zero a (G_A b c),
        ← hG_A a b, ← hG_A (a * b) c, ← hG_A b c, ← hG_A a (b * c)]
      have hsplit1 : s c * (s a * s b - s (a * b)) + (s (a * b) * s c - s (a * b * c)) =
          s a * s b * s c - s (a * b * c) := by
        calc s c * (s a * s b - s (a * b)) + (s (a * b) * s c - s (a * b * c))
            = s c * (s a * s b) - s c * s (a * b) + s (a * b) * s c - s (a * b * c) := by ring
          _ = s a * s b * s c - s (a * b * c) := by ring
      have hsplit2 : s a * (s b * s c - s (b * c)) + (s a * s (b * c) - s (a * (b * c))) =
          s a * s b * s c - s (a * (b * c)) := by
        ring
      rw [hsplit1, hsplit2, mul_assoc a b c]
    have hε_A : ∀ a b c : A,
        F_A (a * c) (b * c) - c • F_A a b = G_A (a + b) c - G_A a c - G_A b c := fun a b c ↦ by
      apply hι_zero_inj
      have h1 : ι ⟨F_A (a * c) (b * c) - c • F_A a b, ⟨0, le_rfl⟩⟩ +
          ι ⟨c • F_A a b, ⟨0, le_rfl⟩⟩ = ι ⟨F_A (a * c) (b * c), ⟨0, le_rfl⟩⟩ := by
        rw [← hι_zero_add, sub_add_cancel]
      have h2 : ι ⟨G_A (a + b) c - G_A a c - G_A b c, ⟨0, le_rfl⟩⟩ +
          ι ⟨G_A b c, ⟨0, le_rfl⟩⟩ + ι ⟨G_A a c, ⟨0, le_rfl⟩⟩ =
          ι ⟨G_A (a + b) c, ⟨0, le_rfl⟩⟩ := by
        rw [← hι_zero_add, ← hι_zero_add, sub_add_cancel, sub_add_cancel]
      have h3 : ι ⟨F_A (a * c) (b * c), ⟨0, le_rfl⟩⟩ + ι ⟨G_A a c, ⟨0, le_rfl⟩⟩ +
          ι ⟨G_A b c, ⟨0, le_rfl⟩⟩ =
          ι ⟨G_A (a + b) c, ⟨0, le_rfl⟩⟩ + ι ⟨c • F_A a b, ⟨0, le_rfl⟩⟩ := by
        rw [← hF_A (a * c) (b * c), ← hG_A a c, ← hG_A b c, ← hG_A (a + b) c,
          ← hmul_ι_zero c (F_A a b), ← hF_A a b, ← add_mul a b c]
        ring
      have hsum :
          ι ⟨F_A (a * c) (b * c) - c • F_A a b, ⟨0, le_rfl⟩⟩ +
            (ι ⟨c • F_A a b, ⟨0, le_rfl⟩⟩ + ι ⟨G_A a c, ⟨0, le_rfl⟩⟩ +
              ι ⟨G_A b c, ⟨0, le_rfl⟩⟩) =
          ι ⟨G_A (a + b) c - G_A a c - G_A b c, ⟨0, le_rfl⟩⟩ +
            (ι ⟨c • F_A a b, ⟨0, le_rfl⟩⟩ + ι ⟨G_A a c, ⟨0, le_rfl⟩⟩ +
              ι ⟨G_A b c, ⟨0, le_rfl⟩⟩) := by
        calc ι ⟨F_A (a * c) (b * c) - c • F_A a b, ⟨0, le_rfl⟩⟩ +
              (ι ⟨c • F_A a b, ⟨0, le_rfl⟩⟩ + ι ⟨G_A a c, ⟨0, le_rfl⟩⟩ +
                ι ⟨G_A b c, ⟨0, le_rfl⟩⟩)
            = (ι ⟨F_A (a * c) (b * c) - c • F_A a b, ⟨0, le_rfl⟩⟩ +
                ι ⟨c • F_A a b, ⟨0, le_rfl⟩⟩) +
                ι ⟨G_A a c, ⟨0, le_rfl⟩⟩ + ι ⟨G_A b c, ⟨0, le_rfl⟩⟩ := by abel
          _ = ι ⟨F_A (a * c) (b * c), ⟨0, le_rfl⟩⟩ + ι ⟨G_A a c, ⟨0, le_rfl⟩⟩ +
                ι ⟨G_A b c, ⟨0, le_rfl⟩⟩ := by rw [h1]
          _ = ι ⟨G_A (a + b) c, ⟨0, le_rfl⟩⟩ + ι ⟨c • F_A a b, ⟨0, le_rfl⟩⟩ := h3
          _ = (ι ⟨G_A (a + b) c - G_A a c - G_A b c, ⟨0, le_rfl⟩⟩ +
                ι ⟨G_A b c, ⟨0, le_rfl⟩⟩ + ι ⟨G_A a c, ⟨0, le_rfl⟩⟩) +
                ι ⟨c • F_A a b, ⟨0, le_rfl⟩⟩ := by rw [h2]
          _ = ι ⟨G_A (a + b) c - G_A a c - G_A b c, ⟨0, le_rfl⟩⟩ +
                (ι ⟨c • F_A a b, ⟨0, le_rfl⟩⟩ + ι ⟨G_A a c, ⟨0, le_rfl⟩⟩ +
                  ι ⟨G_A b c, ⟨0, le_rfl⟩⟩) := by abel
      exact add_right_cancel hsum
    have hexists_A := (ebanks_cocycle_charZero_iff (F := fun p : A × A ↦ F_A p.1 p.2)
      (G := fun p : A × A ↦ G_A p.1 p.2)).mp ⟨hα_A, hβ_A, hγ_A, hδ_A, hε_A⟩
    obtain ⟨f_A, hf_A_add, hf_A_mul⟩ := hexists_A
    refine ⟨f_A + f₀, fun a b ↦ ?_, fun a b ↦ ?_⟩
    · have h1 := hf_A_add a.1 b.1
      rw [hF_A_pos a b] at h1
      dsimp [f₀]
      rw [h1]
      simp only [add_smul]
      abel
    · have h1 := hf_A_mul a.1 b.1
      rw [hG_A_pos a b] at h1
      have h2 : G (a, b) = G' (a, b) + (f₀ (a.1 * b.1) - a.1 • f₀ b.1 - b.1 • f₀ a.1) := by
        dsimp [G']
        abel
      rw [h2, h1]
      simp only [Pi.add_apply, smul_add]
      abel
  · rintro ⟨f, hF, hG⟩
    refine ⟨fun a b ↦ ?_, fun a b c ↦ ?_, fun a b ↦ ?_, fun a b c ↦ ?_, fun a b c ↦ ?_⟩
    · rw [hF a b, hF b a, add_comm a.1 b.1]
      abel
    · rw [hF ⟨a.1 + b.1, add_pos a.2 b.2⟩ c, hF a b, hF a ⟨b.1 + c.1, add_pos b.2 c.2⟩, hF b c,
        add_assoc a.1 b.1 c.1]
      abel
    · rw [hG a b, hG b a, mul_comm a.1 b.1]
      abel
    · rw [hG a b, hG ⟨a.1 * b.1, mul_pos a.2 b.2⟩ c, hG b c, hG a ⟨b.1 * c.1, mul_pos b.2 c.2⟩,
        mul_assoc a.1 b.1 c.1]
      simp only [smul_sub, smul_smul]
      rw [mul_comm c.1 a.1, mul_comm c.1 b.1]
      abel
    · rw [hF ⟨a.1 * c.1, mul_pos a.2 c.2⟩ ⟨b.1 * c.1, mul_pos b.2 c.2⟩, hF a b,
        hG ⟨a.1 + b.1, add_pos a.2 b.2⟩ c, hG a c, hG b c, ← add_mul a.1 b.1 c.1]
      simp only [smul_sub, add_smul]
      abel

/-- Over an ordered integral domain `A` and a uniquely `A`-divisible unitary `A`-module `X`, a pair
of functions `F, G` on pairs of positive elements `A_+ = {a : A // 0 < a}` satisfies the five
cocycle equations $(\alpha)$–$(\varepsilon)$ on `A_+` if and only if there exists
`f : A_+ → X` representing `F` and `G` on `A_+`. -/
theorem ebanks_cocycle_pos_iff {A X : Type*} [CommRing A] [LinearOrder A] [IsStrictOrderedRing A]
    [AddCommGroup X] [Module A X] [Module.IsUniquelyDivisible A X]
    {F G : {a : A // 0 < a} × {a : A // 0 < a} → X} :
    ((∀ a b : {a : A // 0 < a}, F (a, b) = F (b, a)) ∧
      (∀ a b c : {a : A // 0 < a},
        F (⟨a.1 + b.1, add_pos a.2 b.2⟩, c) + F (a, b) =
          F (a, ⟨b.1 + c.1, add_pos b.2 c.2⟩) + F (b, c)) ∧
      (∀ a b : {a : A // 0 < a}, G (a, b) = G (b, a)) ∧
      (∀ a b c : {a : A // 0 < a},
        c.1 • G (a, b) + G (⟨a.1 * b.1, mul_pos a.2 b.2⟩, c) =
          a.1 • G (b, c) + G (a, ⟨b.1 * c.1, mul_pos b.2 c.2⟩)) ∧
      ∀ a b c : {a : A // 0 < a},
        F (⟨a.1 * c.1, mul_pos a.2 c.2⟩, ⟨b.1 * c.1, mul_pos b.2 c.2⟩) - c.1 • F (a, b) =
          G (⟨a.1 + b.1, add_pos a.2 b.2⟩, c) - G (a, c) - G (b, c)) ↔
      ∃ f : {a : A // 0 < a} → X,
        (∀ a b : {a : A // 0 < a},
          F (a, b) = f ⟨a.1 + b.1, add_pos a.2 b.2⟩ - f a - f b) ∧
        ∀ a b : {a : A // 0 < a},
          G (a, b) = f ⟨a.1 * b.1, mul_pos a.2 b.2⟩ - a.1 • f b - b.1 • f a := by
  constructor
  · intro h
    obtain ⟨f_ext, hfF, hfG⟩ := ebanks_cocycle_pos_iff_exists_global.mp h
    exact ⟨fun a ↦ f_ext a.1, hfF, hfG⟩
  · rintro ⟨f, hF, hG⟩
    refine ⟨fun a b ↦ ?_, fun a b c ↦ ?_, fun a b ↦ ?_, fun a b c ↦ ?_, fun a b c ↦ ?_⟩
    · rw [hF a b, hF b a, show (⟨a.1 + b.1, add_pos a.2 b.2⟩ : {x : A // 0 < x}) =
        ⟨b.1 + a.1, add_pos b.2 a.2⟩ from Subtype.ext (add_comm a.1 b.1)]
      abel
    · rw [hF ⟨a.1 + b.1, add_pos a.2 b.2⟩ c, hF a b, hF a ⟨b.1 + c.1, add_pos b.2 c.2⟩, hF b c,
        show (⟨(a.1 + b.1) + c.1, add_pos (add_pos a.2 b.2) c.2⟩ : {x : A // 0 < x}) =
          ⟨a.1 + (b.1 + c.1), add_pos a.2 (add_pos b.2 c.2)⟩ from Subtype.ext (add_assoc _ _ _)]
      abel
    · rw [hG a b, hG b a, show (⟨a.1 * b.1, mul_pos a.2 b.2⟩ : {x : A // 0 < x}) =
        ⟨b.1 * a.1, mul_pos b.2 a.2⟩ from Subtype.ext (mul_comm a.1 b.1)]
      abel
    · rw [hG a b, hG ⟨a.1 * b.1, mul_pos a.2 b.2⟩ c, hG b c, hG a ⟨b.1 * c.1, mul_pos b.2 c.2⟩,
        show (⟨(a.1 * b.1) * c.1, mul_pos (mul_pos a.2 b.2) c.2⟩ : {x : A // 0 < x}) =
          ⟨a.1 * (b.1 * c.1), mul_pos a.2 (mul_pos b.2 c.2)⟩ from Subtype.ext (mul_assoc _ _ _)]
      simp only [smul_sub, smul_smul]
      rw [mul_comm c.1 a.1, mul_comm c.1 b.1]
      abel
    · rw [hF ⟨a.1 * c.1, mul_pos a.2 c.2⟩ ⟨b.1 * c.1, mul_pos b.2 c.2⟩, hF a b,
        hG ⟨a.1 + b.1, add_pos a.2 b.2⟩ c, hG a c, hG b c,
        show (⟨a.1 * c.1 + b.1 * c.1, add_pos (mul_pos a.2 c.2) (mul_pos b.2 c.2)⟩ :
          {x : A // 0 < x}) = ⟨(a.1 + b.1) * c.1, mul_pos (add_pos a.2 b.2) c.2⟩ from
            Subtype.ext (add_mul _ _ _).symm]
      simp only [smul_sub, add_smul]
      abel

end OrderedPositiveCone

/-! ### 2. Homogeneous Cauchy Cocycles, Leibniz Maps, and Positive-Characteristic Counterexamples -/

section LeibnizCocycleCharacterization

/-- Forward part: for any commutative ring `A`, unitary `A`-module `X`, and Leibniz map
`f : A → X`, the Cauchy difference `cauchyDiff f` satisfies symmetry $(\alpha)$, the additive
cocycle equation $(\beta)$, right-homogeneity $(\eta)$, and the characteristic sum condition
$(\zeta)$. -/
theorem cauchyDiff_of_isLeibnizMap {A X : Type*} [CommRing A] [AddCommGroup X] [Module A X]
    {f : A → X} (hf : IsLeibnizMap f) :
    (∀ a b : A, cauchyDiff f (a, b) = cauchyDiff f (b, a)) ∧
      (∀ a b c : A,
        cauchyDiff f (a + b, c) + cauchyDiff f (a, b) =
          cauchyDiff f (a, b + c) + cauchyDiff f (b, c)) ∧
      (∀ a b c : A, cauchyDiff f (a * c, b * c) = c • cauchyDiff f (a, b)) ∧
      ∑ i ∈ Finset.Icc 1 (ringChar A), cauchyDiff f (1, (i : A)) = 0 := by
  refine ⟨cauchyDiff_symm f, cauchyDiff_cocycle f, fun a b c ↦ ?_,
    sum_Icc_ringChar_cauchyDiff_one f⟩
  have hε := cauchyDiff_leibnizDiff_distributive f a b c
  have hl : leibnizDiff f = 0 := leibnizDiff_eq_zero_iff_isLeibnizMap.mpr hf
  rw [hl] at hε
  simp only [Pi.zero_apply, sub_self] at hε
  exact sub_eq_zero.mp hε

/-- Explicit kernel `F (a, b) = a ^ 2 * b + a * b ^ 2` over `ZMod 3` witnessing that $(\alpha)$,
$(\beta)$, and $(\eta)$ do not imply $(\zeta)$ or representability as a Cauchy difference in
characteristic `3`. -/
def charThreeCounterexample (p : ZMod 3 × ZMod 3) : ZMod 3 :=
  p.1 ^ 2 * p.2 + p.1 * p.2 ^ 2

/-- Definitional unfolding of `Derivation.charThreeCounterexample`. -/
theorem charThreeCounterexample_def :
    charThreeCounterexample = fun p : ZMod 3 × ZMod 3 ↦ p.1 ^ 2 * p.2 + p.1 * p.2 ^ 2 :=
  rfl

@[simp, grind =]
theorem charThreeCounterexample_apply (a b : ZMod 3) :
    charThreeCounterexample (a, b) = a ^ 2 * b + a * b ^ 2 :=
  rfl

/-- `Derivation.charThreeCounterexample` satisfies $(\alpha)$, $(\beta)$, and $(\eta)$ over
`ZMod 3`, yet fails $(\zeta)$ and cannot be written as `cauchyDiff f` for any `f : ZMod 3 → ZMod 3`
(in particular, for any Leibniz map `f`). -/
theorem not_exists_cauchyDiff_charThreeCounterexample :
    (∀ a b : ZMod 3, charThreeCounterexample (a, b) = charThreeCounterexample (b, a)) ∧
      (∀ a b c : ZMod 3,
        charThreeCounterexample (a + b, c) + charThreeCounterexample (a, b) =
          charThreeCounterexample (a, b + c) + charThreeCounterexample (b, c)) ∧
      (∀ a b c : ZMod 3,
        charThreeCounterexample (a * c, b * c) = c • charThreeCounterexample (a, b)) ∧
      (∑ i ∈ Finset.Icc 1 (ringChar (ZMod 3)),
        charThreeCounterexample (1, (i : ZMod 3))) ≠ 0 ∧
      ¬ ∃ f : ZMod 3 → ZMod 3, ∀ a b : ZMod 3,
        charThreeCounterexample (a, b) = f (a + b) - f a - f b := by
  refine ⟨fun a b ↦ by simp [charThreeCounterexample]; ring,
    fun a b c ↦ by simp [charThreeCounterexample]; ring,
    fun a b c ↦ by
      simp only [charThreeCounterexample_apply, smul_eq_mul]
      have hc3 : c ^ 3 = c := by fin_cases c <;> rfl
      calc (a * c) ^ 2 * (b * c) + (a * c) * (b * c) ^ 2
          = (a ^ 2 * b + a * b ^ 2) * c ^ 3 := by ring
        _ = (a ^ 2 * b + a * b ^ 2) * c := by rw [hc3]
        _ = c * (a ^ 2 * b + a * b ^ 2) := by ring,
    ?_, ?_⟩
  · rw [ZMod.ringChar_zmod_n 3]
    decide
  · rintro ⟨f, hf⟩
    have hsum := sum_Icc_ringChar_cauchyDiff_one f
    have heq : charThreeCounterexample = cauchyDiff f := by
      ext ⟨a, b⟩
      exact hf a b
    rw [← heq, ZMod.ringChar_zmod_n 3] at hsum
    exact absurd hsum (by decide)

/-- Explicit kernel `F (a, b) = a * b` over `ZMod 2` witnessing that $(\alpha)$, $(\beta)$, and
$(\eta)$ do not imply $(\zeta)$ or representability as a Cauchy difference in characteristic `2`. -/
def charTwoCounterexample (p : ZMod 2 × ZMod 2) : ZMod 2 :=
  p.1 * p.2

/-- Definitional unfolding of `Derivation.charTwoCounterexample`. -/
theorem charTwoCounterexample_def :
    charTwoCounterexample = fun p : ZMod 2 × ZMod 2 ↦ p.1 * p.2 :=
  rfl

@[simp, grind =]
theorem charTwoCounterexample_apply (a b : ZMod 2) :
    charTwoCounterexample (a, b) = a * b :=
  rfl

/-- `Derivation.charTwoCounterexample` satisfies $(\alpha)$, $(\beta)$, and $(\eta)$ over `ZMod 2`,
yet fails $(\zeta)$ and cannot be written as `cauchyDiff f` for any `f : ZMod 2 → ZMod 2`. -/
theorem not_exists_cauchyDiff_charTwoCounterexample :
    (∀ a b : ZMod 2, charTwoCounterexample (a, b) = charTwoCounterexample (b, a)) ∧
      (∀ a b c : ZMod 2,
        charTwoCounterexample (a + b, c) + charTwoCounterexample (a, b) =
          charTwoCounterexample (a, b + c) + charTwoCounterexample (b, c)) ∧
      (∀ a b c : ZMod 2,
        charTwoCounterexample (a * c, b * c) = c • charTwoCounterexample (a, b)) ∧
      (∑ i ∈ Finset.Icc 1 (ringChar (ZMod 2)),
        charTwoCounterexample (1, (i : ZMod 2))) ≠ 0 ∧
      ¬ ∃ f : ZMod 2 → ZMod 2, ∀ a b : ZMod 2,
        charTwoCounterexample (a, b) = f (a + b) - f a - f b := by
  refine ⟨fun a b ↦ by simp [charTwoCounterexample]; ring,
    fun a b c ↦ by simp [charTwoCounterexample]; ring,
    fun a b c ↦ by
      simp only [charTwoCounterexample_apply, smul_eq_mul]
      have hc2 : c ^ 2 = c := by fin_cases c <;> rfl
      calc (a * c) * (b * c) = (a * b) * c ^ 2 := by ring
        _ = (a * b) * c := by rw [hc2]
        _ = c * (a * b) := by ring,
    ?_, ?_⟩
  · rw [ZMod.ringChar_zmod_n 2]
    decide
  · rintro ⟨f, hf⟩
    have hsum := sum_Icc_ringChar_cauchyDiff_one f
    have heq : charTwoCounterexample = cauchyDiff f := by
      ext ⟨a, b⟩
      exact hf a b
    rw [← heq, ZMod.ringChar_zmod_n 2] at hsum
    exact absurd hsum (by decide)

/-- Sharp characterization of Cauchy differences of Leibniz maps over an arbitrary integral domain
`A` and a uniquely `A`-divisible unitary `A`-module `X`: `F : A × A → X` equals `cauchyDiff f` for
some Leibniz map `f : A → X` if and only if `F` satisfies $(\alpha)$, $(\beta)$, $(\eta)$, and
$(\zeta)$. -/
theorem exists_isLeibnizMap_cauchyDiff_iff {A X : Type*} [CommRing A] [IsDomain A] [AddCommGroup X]
    [Module A X] [Module.IsUniquelyDivisible A X] {F : A × A → X} :
    (∃ f : A → X, IsLeibnizMap f ∧ ∀ a b : A, F (a, b) = f (a + b) - f a - f b) ↔
      (∀ a b : A, F (a, b) = F (b, a)) ∧
        (∀ a b c : A, F (a + b, c) + F (a, b) = F (a, b + c) + F (b, c)) ∧
        (∀ a b c : A, F (a * c, b * c) = c • F (a, b)) ∧
        ∑ i ∈ Finset.Icc 1 (ringChar A), F (1, (i : A)) = 0 := by
  constructor
  · rintro ⟨f, hfL, hF⟩
    have hFc : F = cauchyDiff f := by ext ⟨a, b⟩; exact hF a b
    rw [hFc]
    exact cauchyDiff_of_isLeibnizMap hfL
  · rintro ⟨hα, hβ, hη, hζ⟩
    have h := (ebanks_cocycle_iff (F := F) (G := 0)).mp
      ⟨hα, hβ, fun _ _ ↦ rfl, fun _ _ _ ↦ by simp,
        fun a b c ↦ by simp [hη a b c], hζ⟩
    obtain ⟨f, hF, hG⟩ := h
    refine ⟨f, fun a b ↦ ?_, hF⟩
    have h0 := hG a b
    dsimp at h0
    have h0' : f (a * b) - (a • f b + b • f a) = 0 := by
      rw [sub_sub] at h0
      exact h0.symm
    exact sub_eq_zero.mp h0'

/-- Characteristic-zero specialization: over a characteristic-zero integral domain `A` and a
uniquely `A`-divisible unitary `A`-module `X`, `F : A × A → X` is the Cauchy difference of a
Leibniz map if and only if `F` satisfies $(\alpha)$, $(\beta)$, and $(\eta)$. -/
theorem exists_isLeibnizMap_cauchyDiff_iff_of_charZero {A X : Type*} [CommRing A] [IsDomain A]
    [CharZero A] [AddCommGroup X] [Module A X] [Module.IsUniquelyDivisible A X] {F : A × A → X} :
    (∃ f : A → X, IsLeibnizMap f ∧ ∀ a b : A, F (a, b) = f (a + b) - f a - f b) ↔
      (∀ a b : A, F (a, b) = F (b, a)) ∧
        (∀ a b c : A, F (a + b, c) + F (a, b) = F (a, b + c) + F (b, c)) ∧
        ∀ a b c : A, F (a * c, b * c) = c • F (a, b) := by
  rw [exists_isLeibnizMap_cauchyDiff_iff]
  have hζ : ∑ i ∈ Finset.Icc 1 (ringChar A), F (1, (i : A)) = 0 :=
    hasZeroCharCocycleSum_of_charZero F
  tauto

/-- Ordered positive-cone specialization (global Leibniz extension): over an ordered integral domain
`A` and a uniquely `A`-divisible unitary `A`-module `X`, a map `F` on `A_+ × A_+` satisfies
$(\alpha)$, $(\beta)$, and $(\eta)$ on `A_+ = {a : A // 0 < a}` if and only if `F` is represented
on `A_+` by the Cauchy difference of a global Leibniz map `f : A → X`. -/
theorem exists_global_isLeibnizMap_pos_cauchyDiff_iff {A X : Type*} [CommRing A] [LinearOrder A]
    [IsStrictOrderedRing A] [AddCommGroup X] [Module A X] [Module.IsUniquelyDivisible A X]
    {F : {a : A // 0 < a} × {a : A // 0 < a} → X} :
    (∃ f : A → X, IsLeibnizMap f ∧
        ∀ a b : {a : A // 0 < a}, F (a, b) = f (a.1 + b.1) - f a.1 - f b.1) ↔
      (∀ a b : {a : A // 0 < a}, F (a, b) = F (b, a)) ∧
        (∀ a b c : {a : A // 0 < a},
          F (⟨a.1 + b.1, add_pos a.2 b.2⟩, c) + F (a, b) =
            F (a, ⟨b.1 + c.1, add_pos b.2 c.2⟩) + F (b, c)) ∧
        ∀ a b c : {a : A // 0 < a},
          F (⟨a.1 * c.1, mul_pos a.2 c.2⟩, ⟨b.1 * c.1, mul_pos b.2 c.2⟩) = c.1 • F (a, b) := by
  constructor
  · rintro ⟨f, hfL, hF⟩
    refine ⟨fun a b ↦ ?_, fun a b c ↦ ?_, fun a b c ↦ ?_⟩
    · rw [hF a b, hF b a, add_comm a.1 b.1]
      abel
    · rw [hF ⟨a.1 + b.1, add_pos a.2 b.2⟩ c, hF a b, hF a ⟨b.1 + c.1, add_pos b.2 c.2⟩, hF b c,
        add_assoc a.1 b.1 c.1]
      abel
    · have h1 := hF ⟨a.1 * c.1, mul_pos a.2 c.2⟩ ⟨b.1 * c.1, mul_pos b.2 c.2⟩
      have h2 := hF a b
      rw [h1, h2]
      dsimp
      rw [← add_mul, hfL (a.1 + b.1) c.1, hfL a.1 c.1, hfL b.1 c.1, add_smul, smul_sub, smul_sub]
      abel
  · rintro ⟨hα, hβ, hη⟩
    classical
    have h := (ebanks_cocycle_pos_iff_exists_global (F := F) (G := 0)).mp
      ⟨hα, hβ, fun _ _ ↦ rfl, fun _ _ _ ↦ by simp,
        fun a b c ↦ by simp [hη a b c]⟩
    obtain ⟨g, hgF, hgG⟩ := h
    have hg_pos : ∀ a b : {a : A // 0 < a}, g (a.1 * b.1) = a.1 • g b.1 + b.1 • g a.1 :=
      fun a b ↦ by
        have h0 := hgG a b
        dsimp at h0
        rw [sub_sub] at h0
        exact sub_eq_zero.mp h0.symm
    let f : A → X := fun a ↦
      if ha : 0 < a then g a else if ha' : a < 0 then -g (-a) else 0
    have hf_pos : ∀ {a : A} (ha : 0 < a), f a = g a := fun ha ↦
      dite_eq_left ha
    have hf_zero : f 0 = 0 := by simp [f]
    have hf_neg : ∀ a : A, f (-a) = -f a := fun a ↦ by
      rcases lt_trichotomy a 0 with ha | rfl | ha
      · have hna : 0 < -a := neg_pos.mpr ha
        rw [hf_pos hna]
        have hfa : f a = -g (-a) := by
          change (if ha' : 0 < a then g a else if ha'' : a < 0 then -g (-a) else 0) = -g (-a)
          rw [dite_eq_right (not_lt.mpr ha.le), dite_eq_left ha]
        rw [hfa, neg_neg]
      · simp [f]
      · have hna : -a < 0 := neg_lt_zero.mpr ha
        rw [hf_pos ha]
        change (if h1 : 0 < -a then g (-a) else if h2 : -a < 0 then -g (-(-a)) else 0) = -g a
        rw [dite_eq_right (not_lt.mpr hna.le), dite_eq_left hna, neg_neg]
    have hf_leib : IsLeibnizMap f := fun a b ↦ by
      rcases lt_trichotomy a 0 with ha | rfl | ha
      · rcases lt_trichotomy b 0 with hb | rfl | hb
        · have hab : 0 < a * b := mul_pos_of_neg_of_neg ha hb
          have h1 := hg_pos ⟨-a, neg_pos.mpr ha⟩ ⟨-b, neg_pos.mpr hb⟩
          dsimp at h1
          rw [neg_mul_neg] at h1
          have hfa : g (-a) = -f a := by rw [← hf_pos (neg_pos.mpr ha), hf_neg]
          have hfb : g (-b) = -f b := by rw [← hf_pos (neg_pos.mpr hb), hf_neg]
          rw [hf_pos hab, h1, hfa, hfb]
          simp only [neg_smul, smul_neg]
          abel
        · simp [hf_zero]
        · have hab : a * b < 0 := mul_neg_of_neg_of_pos ha hb
          have hneg : -(a * b) = (-a) * b := neg_mul_eq_neg_mul a b
          have h1 := hg_pos ⟨-a, neg_pos.mpr ha⟩ ⟨b, hb⟩
          dsimp at h1
          have hfa : g (-a) = -f a := by rw [← hf_pos (neg_pos.mpr ha), hf_neg]
          have hfab : g (-(a * b)) = -f (a * b) := by rw [← hf_pos (neg_pos.mpr hab), hf_neg]
          rw [← neg_neg (f (a * b)), ← neg_eq_iff_eq_neg.mpr hfab, hneg, h1, hf_pos hb, hfa]
          simp only [neg_smul, smul_neg]
          abel
      · simp [hf_zero]
      · rcases lt_trichotomy b 0 with hb | rfl | hb
        · have hab : a * b < 0 := mul_neg_of_pos_of_neg ha hb
          have hneg : -(a * b) = a * (-b) := (mul_neg a b).symm
          have h1 := hg_pos ⟨a, ha⟩ ⟨-b, neg_pos.mpr hb⟩
          dsimp at h1
          have hfb : g (-b) = -f b := by rw [← hf_pos (neg_pos.mpr hb), hf_neg]
          have hfab : g (-(a * b)) = -f (a * b) := by rw [← hf_pos (neg_pos.mpr hab), hf_neg]
          rw [← neg_neg (f (a * b)), ← neg_eq_iff_eq_neg.mpr hfab, hneg, h1, hf_pos ha, hfb]
          simp only [neg_smul, smul_neg]
          abel
        · simp [hf_zero]
        · have hab : 0 < a * b := mul_pos ha hb
          have h1 := hg_pos ⟨a, ha⟩ ⟨b, hb⟩
          dsimp at h1
          rw [hf_pos hab, hf_pos ha, hf_pos hb, h1]
    refine ⟨f, hf_leib, fun a b ↦ ?_⟩
    rw [hf_pos (add_pos a.2 b.2), hf_pos a.2, hf_pos b.2]
    exact hgF a b

/-- Ordered positive-cone specialization (intrinsic `A_+` form): over an ordered integral domain
`A` and a uniquely `A`-divisible unitary `A`-module `X`, `F : A_+ × A_+ → X` satisfies
$(\alpha)$, $(\beta)$, and $(\eta)$ on `A_+ = {a : A // 0 < a}` if and only if there exists
`f : A_+ → X` satisfying `f (a * b) = a • f b + b • f a` and
`F (a, b) = f (a + b) - f a - f b` on `A_+`. -/
theorem exists_isLeibnizMap_pos_cauchyDiff_iff {A X : Type*} [CommRing A] [LinearOrder A]
    [IsStrictOrderedRing A] [AddCommGroup X] [Module A X] [Module.IsUniquelyDivisible A X]
    {F : {a : A // 0 < a} × {a : A // 0 < a} → X} :
    (∃ f : {a : A // 0 < a} → X,
        (∀ a b : {a : A // 0 < a},
          f ⟨a.1 * b.1, mul_pos a.2 b.2⟩ = a.1 • f b + b.1 • f a) ∧
        ∀ a b : {a : A // 0 < a},
          F (a, b) = f ⟨a.1 + b.1, add_pos a.2 b.2⟩ - f a - f b) ↔
      (∀ a b : {a : A // 0 < a}, F (a, b) = F (b, a)) ∧
        (∀ a b c : {a : A // 0 < a},
          F (⟨a.1 + b.1, add_pos a.2 b.2⟩, c) + F (a, b) =
            F (a, ⟨b.1 + c.1, add_pos b.2 c.2⟩) + F (b, c)) ∧
        ∀ a b c : {a : A // 0 < a},
          F (⟨a.1 * c.1, mul_pos a.2 c.2⟩, ⟨b.1 * c.1, mul_pos b.2 c.2⟩) = c.1 • F (a, b) := by
  constructor
  · rintro ⟨f, hfL, hF⟩
    refine ⟨fun a b ↦ ?_, fun a b c ↦ ?_, fun a b c ↦ ?_⟩
    · rw [hF a b, hF b a, show (⟨a.1 + b.1, add_pos a.2 b.2⟩ : {x : A // 0 < x}) =
        ⟨b.1 + a.1, add_pos b.2 a.2⟩ from Subtype.ext (add_comm a.1 b.1)]
      abel
    · rw [hF ⟨a.1 + b.1, add_pos a.2 b.2⟩ c, hF a b, hF a ⟨b.1 + c.1, add_pos b.2 c.2⟩, hF b c,
        show (⟨(a.1 + b.1) + c.1, add_pos (add_pos a.2 b.2) c.2⟩ : {x : A // 0 < x}) =
          ⟨a.1 + (b.1 + c.1), add_pos a.2 (add_pos b.2 c.2)⟩ from Subtype.ext (add_assoc _ _ _)]
      abel
    · have h1 := hF ⟨a.1 * c.1, mul_pos a.2 c.2⟩ ⟨b.1 * c.1, mul_pos b.2 c.2⟩
      have h2 := hF a b
      rw [h1, h2, show (⟨a.1 * c.1 + b.1 * c.1, add_pos (mul_pos a.2 c.2) (mul_pos b.2 c.2)⟩ :
          {x : A // 0 < x}) = ⟨(a.1 + b.1) * c.1, mul_pos (add_pos a.2 b.2) c.2⟩ from
            Subtype.ext (add_mul _ _ _).symm,
        hfL ⟨a.1 + b.1, add_pos a.2 b.2⟩ c, hfL a c, hfL b c, add_smul, smul_sub, smul_sub]
      abel
  · rintro ⟨hα, hβ, hη⟩
    have h := (ebanks_cocycle_pos_iff (F := F) (G := 0)).mp
      ⟨hα, hβ, fun _ _ ↦ rfl, fun _ _ _ ↦ by simp,
        fun a b c ↦ by simp [hη a b c]⟩
    obtain ⟨f, hF, hG⟩ := h
    refine ⟨f, fun a b ↦ ?_, hF⟩
    have h0 := hG a b
    dsimp at h0
    rw [sub_sub] at h0
    exact sub_eq_zero.mp h0.symm

end LeibnizCocycleCharacterization

end Derivation

end Papers.arxiv_1307_0633
