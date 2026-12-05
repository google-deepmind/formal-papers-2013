module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaogang Liu, Yuan Luo, "The weight
   distributions of some cyclic codes with three or four nonzeros over F3", arXiv:1302.0394
   (v1), https://arxiv.org/abs/1302.0394v1. Original paper copyright (c) 2013 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1302_0394.Moments

/-!
# Fourth Moment of the Three-Nonzero Exponential Sum over $\mathbb{F}_{3^m}$

This module formalizes under standard Lean axioms the fourth-moment point counts and multiplicity
identity (`arXivcyclic.tex`, Section 3.2) for the three-nonzero
ternary exponential sum
\[
  S(\alpha, \beta, \gamma) = \sum_{x \in \mathbb{F}_{3^m}}
    \zeta_3^{\mathrm{Tr}(\alpha x^2 + \beta x^4 + \gamma x^{10})}.
\]

1. **Inhomogeneous and homogeneous four-variable point counts (`T_4`, `CM001`, `M_4`, `CM01`)**:
   over $\mathbb{F}_{3^m}$ we prove $T_4 = 4(2 \cdot 3^m - 3)$ by fiberwise algebraic reduction to
   $y = \pm x \pm 1$ and $z^2 = (x \mp 1)^2$, and deduce $M_4 = 8(3^m - 1)^2 + 1$ for odd $m$ with
   $3 \nmid m$.
2. **Fourth moment and multiplicity relation (`S04`, `C02`)**: we evaluate
   $\sum_{\alpha,\beta,\gamma} S(\alpha,\beta,\gamma)^4 = (8(3^m - 1)^2 + 1) \cdot 3^{3m}$ and
   derive the fourth-moment linear equation in $\mathbb{Z}$ for the value-set multiplicities
   `nExpSumEven` and `nExpSum`.
3. **Concrete non-vacuity witness**: `moments_galoisField_three_five` verifies all point counts
   explicitly on `GaloisField 3 5`.

## Main declarations

* `inhomSolCountFour`, `solCountFour`, `cm001_inhomSolCountFour_eq`, `cm01_solCountFour_eq`.
* `s04_fourth_moment`, `c02_eq`.
* `moments_galoisField_three_five`.

## Source correspondence

* `arXivcyclic.tex` (`arXiv:1302.0394v1`): Section 3.2 (`E02`,
  `CM001`, `E03`, `E0301`, `E0302`, `E03001`, `E0303`, `E0304`, `E01`, `CM01`, `S04`, `C02`).

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_1302_0394

private lemma one_le_of_card_eq_pow {p : ℕ} {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (hF : Fintype.card F = p ^ m) : 1 ≤ m := by
  by_contra hm
  have hm0 : m = 0 := by omega
  rw [hm0, pow_zero] at hF
  exact (Fintype.one_lt_card (α := F)).ne' hF

/-! ### 1. Section 3.2: Fourth moment over `𝔽_{3^m}` (`CM001`, `CM01`, `S04`, `C02`) -/

section FourthMoment

local instance instFactPrimeThreeFourth : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Inhomogeneous three-variable point count over `𝔽_{3^m}`:
`T_4 = #{(x, y, z) ∈ F³ | x²+y²+z²+1 = 0 ∧ x⁴+y⁴+z⁴+1 = 0 ∧ x¹⁰+y¹⁰+z¹⁰+1 = 0}`. -/
noncomputable def inhomSolCountFour (F : Type*) [Field F] [Fintype F] : ℕ :=
  let _ := Classical.decEq F
  #{t : F × F × F | t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 + 1 = 0 ∧
    t.1 ^ 4 + t.2.1 ^ 4 + t.2.2 ^ 4 + 1 = 0 ∧
    t.1 ^ 10 + t.2.1 ^ 10 + t.2.2 ^ 10 + 1 = 0}

/-- Defining equation for `inhomSolCountFour`. -/
theorem inhomSolCountFour_def (F : Type*) [Field F] [Fintype F] :
    inhomSolCountFour F =
      let _ := Classical.decEq F
      #{t : F × F × F | t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 + 1 = 0 ∧
        t.1 ^ 4 + t.2.1 ^ 4 + t.2.2 ^ 4 + 1 = 0 ∧
        t.1 ^ 10 + t.2.1 ^ 10 + t.2.2 ^ 10 + 1 = 0} :=
  rfl

/-- Homogeneous four-variable point count over `𝔽_{3^m}`:
`M_4 = #{(x, y, z, w) ∈ F⁴ | x²+y²+z²+w² = 0 ∧ x⁴+y⁴+z⁴+w⁴ = 0 ∧ x¹⁰+y¹⁰+z¹⁰+w¹⁰ = 0}`. -/
noncomputable def solCountFour (F : Type*) [Field F] [Fintype F] : ℕ :=
  let _ := Classical.decEq F
  #{t : F × F × F × F | t.1 ^ 2 + t.2.1 ^ 2 + t.2.2.1 ^ 2 + t.2.2.2 ^ 2 = 0 ∧
    t.1 ^ 4 + t.2.1 ^ 4 + t.2.2.1 ^ 4 + t.2.2.2 ^ 4 = 0 ∧
    t.1 ^ 10 + t.2.1 ^ 10 + t.2.2.1 ^ 10 + t.2.2.2 ^ 10 = 0}

/-- Defining equation for `solCountFour`. -/
theorem solCountFour_def (F : Type*) [Field F] [Fintype F] :
    solCountFour F =
      let _ := Classical.decEq F
      #{t : F × F × F × F | t.1 ^ 2 + t.2.1 ^ 2 + t.2.2.1 ^ 2 + t.2.2.2 ^ 2 = 0 ∧
        t.1 ^ 4 + t.2.1 ^ 4 + t.2.2.1 ^ 4 + t.2.2.2 ^ 4 = 0 ∧
        t.1 ^ 10 + t.2.1 ^ 10 + t.2.2.1 ^ 10 + t.2.2.2 ^ 10 = 0} :=
  rfl

private lemma char_three_casts {F : Type*} [Field F] [Algebra (ZMod 3) F] :
    (3 : F) = 0 ∧ (2 : F) ≠ 0 := by
  have : CharP F 3 := (Algebra.charP_iff (ZMod 3) F 3).mp inferInstance
  have h3 : (3 : F) = 0 := CharP.cast_eq_zero F 3
  have h2 : (2 : F) ≠ 0 := fun h2z ↦ one_ne_zero (α := F) (by linear_combination h3 - h2z)
  exact ⟨h3, h2⟩

private lemma inhomSolFour_iff {F : Type*} [Field F] [Algebra (ZMod 3) F] (x y z : F) :
    (x ^ 2 + y ^ 2 + z ^ 2 + 1 = 0 ∧ x ^ 4 + y ^ 4 + z ^ 4 + 1 = 0 ∧
      x ^ 10 + y ^ 10 + z ^ 10 + 1 = 0) ↔
    ((y = x + 1 ∨ y = x - 1 ∨ y = -x + 1 ∨ y = -x - 1) ∧ x ^ 2 + y ^ 2 + z ^ 2 + 1 = 0) := by
  obtain ⟨h3, h2⟩ := char_three_casts (F := F)
  constructor
  · rintro ⟨h1, h2eq, _⟩
    have hz2 : z ^ 2 = -(x ^ 2 + y ^ 2 + 1) := by linear_combination h1
    have hpoly : 2 * ((y - (x + 1)) * (y + (x + 1)) * (y - (x - 1)) * (y + (x - 1))) = 0 := by
      have hid : 2 * ((y - (x + 1)) * (y + (x + 1)) * (y - (x - 1)) * (y + (x - 1))) +
          (3 : F) * (2 * x ^ 2 * y ^ 2 + 2 * x ^ 2 + 2 * y ^ 2) =
          x ^ 4 + y ^ 4 + (z ^ 2) ^ 2 + 1 := by
        rw [hz2]; ring
      rw [h3, zero_mul, add_zero] at hid
      rw [hid, show (z ^ 2) ^ 2 = z ^ 4 by ring]
      exact h2eq
    have hprod : (y - (x + 1)) * (y + (x + 1)) * (y - (x - 1)) * (y + (x - 1)) = 0 :=
      (mul_eq_zero.mp hpoly).resolve_left h2
    simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at hprod
    refine ⟨?_, h1⟩
    rcases hprod with ((h | h) | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (by rw [h]; ring)))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl (by rw [h]; ring)))
  · rintro ⟨hy, h1⟩
    have h3pow (a b : F) : (a + b) ^ 3 = a ^ 3 + b ^ 3 := by
      rw [show (a + b) ^ 3 = a ^ 3 + b ^ 3 + (3 : F) * (a ^ 2 * b + a * b ^ 2) by ring,
        h3, zero_mul, add_zero]
    have hverify (u v w : F) (hv : v ^ 2 = (u + 1) ^ 2) (hw : w ^ 2 = (u - 1) ^ 2) :
        u ^ 4 + v ^ 4 + w ^ 4 + 1 = 0 ∧ u ^ 10 + v ^ 10 + w ^ 10 + 1 = 0 := by
      have hv4 : v ^ 4 = (u + 1) ^ 4 := by
        calc v ^ 4 = (v ^ 2) ^ 2 := by ring
          _ = ((u + 1) ^ 2) ^ 2 := by rw [hv]
          _ = (u + 1) ^ 4 := by ring
      have hw4 : w ^ 4 = (u - 1) ^ 4 := by
        calc w ^ 4 = (w ^ 2) ^ 2 := by ring
          _ = ((u - 1) ^ 2) ^ 2 := by rw [hw]
          _ = (u - 1) ^ 4 := by ring
      have hv10 : v ^ 10 = (u + 1) ^ 10 := by
        calc v ^ 10 = (v ^ 2) ^ 5 := by ring
          _ = ((u + 1) ^ 2) ^ 5 := by rw [hv]
          _ = (u + 1) ^ 10 := by ring
      have hw10 : w ^ 10 = (u - 1) ^ 10 := by
        calc w ^ 10 = (w ^ 2) ^ 5 := by ring
          _ = ((u - 1) ^ 2) ^ 5 := by rw [hw]
          _ = (u - 1) ^ 10 := by ring
      have h4_eq : u ^ 4 + (u + 1) ^ 4 + (u - 1) ^ 4 + 1 = (3 : F) * (u ^ 4 + 4 * u ^ 2 + 1) := by
        ring
      have h10_eq : u ^ 10 + (u + 1) ^ 10 + (u - 1) ^ 10 + 1 = (3 : F) * (u ^ 10 + 1) := by
        have hp1 : (u + 1) ^ 9 = u ^ 9 + 1 := by
          calc (u + 1) ^ 9 = ((u + 1) ^ 3) ^ 3 := by ring
            _ = (u ^ 3 + 1 ^ 3) ^ 3 := by rw [h3pow]
            _ = (u ^ 3) ^ 3 + (1 ^ 3) ^ 3 := by rw [h3pow]
            _ = u ^ 9 + 1 := by ring
        have hp2 : (u - 1) ^ 9 = u ^ 9 - 1 := by
          calc (u - 1) ^ 9 = ((u + -1) ^ 3) ^ 3 := by ring
            _ = (u ^ 3 + (-1) ^ 3) ^ 3 := by rw [h3pow]
            _ = (u ^ 3) ^ 3 + ((-1) ^ 3) ^ 3 := by rw [h3pow]
            _ = u ^ 9 - 1 := by ring
        calc u ^ 10 + (u + 1) ^ 10 + (u - 1) ^ 10 + 1
            = u ^ 10 + (u + 1) ^ 9 * (u + 1) + (u - 1) ^ 9 * (u - 1) + 1 := by ring
          _ = u ^ 10 + (u ^ 9 + 1) * (u + 1) + (u ^ 9 - 1) * (u - 1) + 1 := by rw [hp1, hp2]
          _ = (3 : F) * (u ^ 10 + 1) := by ring
      rw [h3, zero_mul] at h4_eq h10_eq
      exact ⟨by rw [hv4, hw4, h4_eq], by rw [hv10, hw10, h10_eq]⟩
    refine ⟨h1, ?_⟩
    rcases hy with rfl | rfl | rfl | rfl
    · have hz2 : z ^ 2 = (x - 1) ^ 2 := by
        have hsum : z ^ 2 - (x - 1) ^ 2 = (x ^ 2 + (x + 1) ^ 2 + z ^ 2 + 1) -
            (3 : F) * (x ^ 2 + 1) := by ring
        rw [h1, h3, zero_mul, sub_zero] at hsum
        exact sub_eq_zero.mp hsum
      exact hverify x (x + 1) z rfl hz2
    · have hz2 : z ^ 2 = (x + 1) ^ 2 := by
        have hsum : z ^ 2 - (x + 1) ^ 2 = (x ^ 2 + (x - 1) ^ 2 + z ^ 2 + 1) -
            (3 : F) * (x ^ 2 + 1) := by ring
        rw [h1, h3, zero_mul, sub_zero] at hsum
        exact sub_eq_zero.mp hsum
      have hcomm := hverify x z (x - 1) hz2 rfl
      exact ⟨by linear_combination hcomm.1, by linear_combination hcomm.2⟩
    · have hy2 : (-x + 1) ^ 2 = (x - 1) ^ 2 := by ring
      have hz2 : z ^ 2 = (x + 1) ^ 2 := by
        have hsum : z ^ 2 - (x + 1) ^ 2 = (x ^ 2 + (-x + 1) ^ 2 + z ^ 2 + 1) -
            (3 : F) * (x ^ 2 + 1) := by ring
        rw [h1, h3, zero_mul, sub_zero] at hsum
        exact sub_eq_zero.mp hsum
      have hcomm := hverify x z (-x + 1) hz2 hy2
      exact ⟨by linear_combination hcomm.1, by linear_combination hcomm.2⟩
    · have hy2 : (-x - 1) ^ 2 = (x + 1) ^ 2 := by ring
      have hz2 : z ^ 2 = (x - 1) ^ 2 := by
        have hsum : z ^ 2 - (x - 1) ^ 2 = (x ^ 2 + (-x - 1) ^ 2 + z ^ 2 + 1) -
            (3 : F) * (x ^ 2 + 1) := by ring
        rw [h1, h3, zero_mul, sub_zero] at hsum
        exact sub_eq_zero.mp hsum
      exact hverify x (-x - 1) z hy2 hz2

/-- Exact inhomogeneous three-variable point count over `𝔽_{3^m}`:
`T_4 = 4 * (2 * 3 ^ m - 3)`. -/
theorem cm001_inhomSolCountFour_eq {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F]
    {m : ℕ} (hF : Fintype.card F = 3 ^ m) :
    inhomSolCountFour F = 4 * (2 * 3 ^ m - 3) := by
  classical
  obtain ⟨h3, h2⟩ := char_three_casts (F := F)
  have hm1 : 1 ≤ m := one_le_of_card_eq_pow hF
  have h3le : 3 ≤ 3 ^ m := by
    calc 3 = 3 ^ 1 := (pow_one 3).symm
      _ ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm1
  let P (x : F) (yz : F × F) : Prop :=
    (yz.1 = x + 1 ∨ yz.1 = x - 1 ∨ yz.1 = -x + 1 ∨ yz.1 = -x - 1) ∧
      x ^ 2 + yz.1 ^ 2 + yz.2 ^ 2 + 1 = 0
  have hfib : inhomSolCountFour F = ∑ x : F, #{yz : F × F | P x yz} := by
    rw [inhomSolCountFour_def]
    dsimp only
    simp_rw [Finset.card_filter]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun ⟨y, z⟩ _ ↦ ?_
    simp only [inhomSolFour_iff, P]
  have h0_ne_1 : (0 : F) ≠ 1 := zero_ne_one
  have h0_ne_m1 : (0 : F) ≠ -1 := fun h ↦ one_ne_zero (α := F) (neg_eq_zero.mp h.symm)
  have h1_ne_m1 : (1 : F) ≠ -1 := fun h ↦ h2 (by linear_combination h)
  have hcard_0 : #{yz : F × F | P 0 yz} = 4 := by
    have hset : (Finset.univ.filter (P 0)) = {(1, 1), (1, -1), (-1, 1), (-1, -1)} := by
      ext ⟨y, z⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, P]
      constructor
      · rintro ⟨hy, hz⟩
        have hy' : y = 1 ∨ y = -1 := by
          rcases hy with h | h | h | h <;> [left; right; left; right] <;>
            linear_combination h
        have hz' : z ^ 2 = 1 := by
          rcases hy' with rfl | rfl <;> linear_combination hz - h3
        have hz'' : z = 1 ∨ z = -1 := sq_eq_one_iff.mp hz'
        rcases hy' with rfl | rfl <;> rcases hz'' with rfl | rfl <;> simp
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          exact ⟨by simp, by linear_combination h3⟩
    rw [hset]
    simp [h1_ne_m1]
  have hcard_1 : #{yz : F × F | P 1 yz} = 4 := by
    have hset : (Finset.univ.filter (P 1)) = {(0, 1), (0, -1), (1, 0), (-1, 0)} := by
      ext ⟨y, z⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, P]
      constructor
      · rintro ⟨hy, hz⟩
        have hy' : y = 0 ∨ y = 1 ∨ y = -1 := by
          rcases hy with h | h | h | h
          · right; right; linear_combination h + h3
          · left; linear_combination h
          · left; linear_combination h
          · right; left; linear_combination h - h3
        rcases hy' with rfl | rfl | rfl
        · have hz2 : z ^ 2 = 1 := by linear_combination hz - h3
          rcases sq_eq_one_iff.mp hz2 with rfl | rfl <;> simp
        · have hz2 : z ^ 2 = 0 := by linear_combination hz - h3
          rw [sq_eq_zero_iff.mp hz2]; simp
        · have hz2 : z ^ 2 = 0 := by linear_combination hz - h3
          rw [sq_eq_zero_iff.mp hz2]; simp
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨Or.inr (Or.inl (by ring)), by linear_combination h3⟩
        · exact ⟨Or.inr (Or.inl (by ring)), by linear_combination h3⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (by linear_combination h3))), by linear_combination h3⟩
        · exact ⟨Or.inl (by linear_combination -h3), by linear_combination h3⟩
    rw [hset]
    simp [h0_ne_1, h0_ne_m1, h1_ne_m1]
  have hcard_m1 : #{yz : F × F | P (-1) yz} = 4 := by
    have hset : (Finset.univ.filter (P (-1))) = {(0, 1), (0, -1), (1, 0), (-1, 0)} := by
      ext ⟨y, z⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, P]
      constructor
      · rintro ⟨hy, hz⟩
        have hy' : y = 0 ∨ y = 1 ∨ y = -1 := by
          rcases hy with h | h | h | h
          · left; linear_combination h
          · right; left; linear_combination h - h3
          · right; right; linear_combination h + h3
          · left; linear_combination h
        rcases hy' with rfl | rfl | rfl
        · have hz2 : z ^ 2 = 1 := by linear_combination hz - h3
          rcases sq_eq_one_iff.mp hz2 with rfl | rfl <;> simp
        · have hz2 : z ^ 2 = 0 := by linear_combination hz - h3
          rw [sq_eq_zero_iff.mp hz2]; simp
        · have hz2 : z ^ 2 = 0 := by linear_combination hz - h3
          rw [sq_eq_zero_iff.mp hz2]; simp
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨Or.inl (by ring), by linear_combination h3⟩
        · exact ⟨Or.inl (by ring), by linear_combination h3⟩
        · exact ⟨Or.inr (Or.inl (by linear_combination h3)), by linear_combination h3⟩
        · exact ⟨Or.inr (Or.inr (Or.inl (by linear_combination -h3))), by linear_combination h3⟩
    rw [hset]
    simp [h0_ne_1, h0_ne_m1, h1_ne_m1]
  have hcard_gen (x : F) (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hxm1 : x ≠ -1) :
      #{yz : F × F | P x yz} = 8 := by
    have hset : (Finset.univ.filter (P x)) =
        {(x + 1, x - 1), (x + 1, -(x - 1)), (x - 1, x + 1), (x - 1, -(x + 1)),
          (-x + 1, x + 1), (-x + 1, -(x + 1)), (-x - 1, x - 1), (-x - 1, -(x - 1))} := by
      ext ⟨y, z⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, P]
      constructor
      · rintro ⟨hy, hz⟩
        rcases hy with rfl | rfl | rfl | rfl
        · have hz2 : z ^ 2 = (x - 1) ^ 2 := by
            have hd : z ^ 2 - (x - 1) ^ 2 = (x ^ 2 + (x + 1) ^ 2 + z ^ 2 + 1) -
                (3 : F) * (x ^ 2 + 1) := by ring
            rw [hz, h3, zero_mul, sub_zero] at hd
            exact sub_eq_zero.mp hd
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz2 with rfl | rfl <;> simp
        · have hz2 : z ^ 2 = (x + 1) ^ 2 := by
            have hd : z ^ 2 - (x + 1) ^ 2 = (x ^ 2 + (x - 1) ^ 2 + z ^ 2 + 1) -
                (3 : F) * (x ^ 2 + 1) := by ring
            rw [hz, h3, zero_mul, sub_zero] at hd
            exact sub_eq_zero.mp hd
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz2 with rfl | rfl <;> simp
        · have hz2 : z ^ 2 = (x + 1) ^ 2 := by
            have hd : z ^ 2 - (x + 1) ^ 2 = (x ^ 2 + (-x + 1) ^ 2 + z ^ 2 + 1) -
                (3 : F) * (x ^ 2 + 1) := by ring
            rw [hz, h3, zero_mul, sub_zero] at hd
            exact sub_eq_zero.mp hd
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz2 with rfl | rfl <;> simp
        · have hz2 : z ^ 2 = (x - 1) ^ 2 := by
            have hd : z ^ 2 - (x - 1) ^ 2 = (x ^ 2 + (-x - 1) ^ 2 + z ^ 2 + 1) -
                (3 : F) * (x ^ 2 + 1) := by ring
            rw [hz, h3, zero_mul, sub_zero] at hd
            exact sub_eq_zero.mp hd
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz2 with rfl | rfl <;> simp
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨Or.inl rfl, by
            rw [show x ^ 2 + (x + 1) ^ 2 + (x - 1) ^ 2 + 1 = (3 : F) * (x ^ 2 + 1) by ring,
              h3, zero_mul]⟩
        · exact ⟨Or.inl rfl, by
            rw [show x ^ 2 + (x + 1) ^ 2 + (-(x - 1)) ^ 2 + 1 = (3 : F) * (x ^ 2 + 1) by ring,
              h3, zero_mul]⟩
        · exact ⟨Or.inr (Or.inl rfl), by
            rw [show x ^ 2 + (x - 1) ^ 2 + (x + 1) ^ 2 + 1 = (3 : F) * (x ^ 2 + 1) by ring,
              h3, zero_mul]⟩
        · exact ⟨Or.inr (Or.inl rfl), by
            rw [show x ^ 2 + (x - 1) ^ 2 + (-(x + 1)) ^ 2 + 1 = (3 : F) * (x ^ 2 + 1) by ring,
              h3, zero_mul]⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by
            rw [show x ^ 2 + (-x + 1) ^ 2 + (x + 1) ^ 2 + 1 = (3 : F) * (x ^ 2 + 1) by ring,
              h3, zero_mul]⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by
            rw [show x ^ 2 + (-x + 1) ^ 2 + (-(x + 1)) ^ 2 + 1 = (3 : F) * (x ^ 2 + 1) by ring,
              h3, zero_mul]⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by
            rw [show x ^ 2 + (-x - 1) ^ 2 + (x - 1) ^ 2 + 1 = (3 : F) * (x ^ 2 + 1) by ring,
              h3, zero_mul]⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by
            rw [show x ^ 2 + (-x - 1) ^ 2 + (-(x - 1)) ^ 2 + 1 = (3 : F) * (x ^ 2 + 1) by ring,
              h3, zero_mul]⟩
    have hx_sub : x - 1 ≠ -(x - 1) := fun h ↦ hx1 (by
      have : 2 * (x - 1) = 0 := by linear_combination h
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2))
    have hx_add : x + 1 ≠ -(x + 1) := fun h ↦ hxm1 (by
      have : 2 * (x + 1) = 0 := by linear_combination h
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_left h2))
    have hy12 : x + 1 ≠ x - 1 := fun h ↦ h2 (by linear_combination h)
    have hy13 : x + 1 ≠ -x + 1 := fun h ↦ hx0 (by
      have : 2 * x = 0 := by linear_combination h
      exact (mul_eq_zero.mp this).resolve_left h2)
    have hy14 : x + 1 ≠ -x - 1 := fun h ↦ hxm1 (by
      have : 2 * (x + 1) = 0 := by linear_combination h
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_left h2))
    have hy23 : x - 1 ≠ -x + 1 := fun h ↦ hx1 (by
      have : 2 * (x - 1) = 0 := by linear_combination h
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2))
    have hy24 : x - 1 ≠ -x - 1 := fun h ↦ hx0 (by
      have : 2 * x = 0 := by linear_combination h
      exact (mul_eq_zero.mp this).resolve_left h2)
    have hy34 : -x + 1 ≠ -x - 1 := fun h ↦ h2 (by linear_combination h)
    rw [hset]
    repeat rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      tauto)]
    rfl
  let S3 : Finset F := {0, 1, -1}
  have hS3_card : S3.card = 3 := by simp [S3, h0_ne_1, h0_ne_m1, h1_ne_m1]
  have hsplit : (∑ x : F, #{yz : F × F | P x yz}) =
      (∑ x ∈ S3, #{yz : F × F | P x yz}) + ∑ x ∈ Finset.univ \ S3, #{yz : F × F | P x yz} :=
    ((Finset.sum_sdiff (Finset.subset_univ S3)).symm).trans (add_comm _ _)
  have hsum_S3 : ∑ x ∈ S3, #{yz : F × F | P x yz} = 12 := by
    dsimp only [S3]
    rw [Finset.sum_insert (by simp [h0_ne_1, h0_ne_m1]),
      Finset.sum_insert (by simp [h1_ne_m1]), Finset.sum_singleton, hcard_0, hcard_1, hcard_m1]
    rfl
  have hsum_compl : ∑ x ∈ Finset.univ \ S3, #{yz : F × F | P x yz} = 8 * (3 ^ m - 3) := by
    have hcongr : ∑ x ∈ Finset.univ \ S3, #{yz : F × F | P x yz} =
        ∑ _x ∈ Finset.univ \ S3, 8 := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or, S3] at hx
      exact hcard_gen x hx.1 hx.2.1 hx.2.2
    rw [hcongr, Finset.sum_const, smul_eq_mul, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, hF, hS3_card, mul_comm]
  rw [hfib, hsplit, hsum_S3, hsum_compl]
  zify [h3le, show 3 ≤ 2 * 3 ^ m by omega]
  ring

/-- Exact homogeneous four-variable point count over `𝔽_{3^m}` (`Odd m`, `¬ 3 ∣ m`):
`M_4 = 8 * (3 ^ m - 1) ^ 2 + 1`. -/
theorem cm01_solCountFour_eq {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F] {m : ℕ}
    (hm : Odd m) (hm3 : ¬ 3 ∣ m) (hF : Fintype.card F = 3 ^ m) :
    solCountFour F = 8 * (3 ^ m - 1) ^ 2 + 1 := by
  classical
  have hm1 : 1 ≤ m := one_le_of_card_eq_pow hF
  have h1le : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
  have h3le : 3 ≤ 3 ^ m := by
    calc 3 = 3 ^ 1 := (pow_one 3).symm
      _ ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm1
  rw [solCountFour_def]
  dsimp only
  let P : F × F × F × F → Prop := fun t ↦
    t.1 ^ 2 + t.2.1 ^ 2 + t.2.2.1 ^ 2 + t.2.2.2 ^ 2 = 0 ∧
    t.1 ^ 4 + t.2.1 ^ 4 + t.2.2.1 ^ 4 + t.2.2.2 ^ 4 = 0 ∧
    t.1 ^ 10 + t.2.1 ^ 10 + t.2.2.1 ^ 10 + t.2.2.2 ^ 10 = 0
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter P) (p := fun t : F × F × F × F ↦ t.2.2.2 = 0)
  have h0 : #{t ∈ Finset.univ.filter P | t.2.2.2 = 0} = solCountThree 3 F := by
    rw [solCountThree_def]
    dsimp only
    refine Finset.card_bij (fun t _ ↦ (t.1, t.2.1, t.2.2.1)) (fun t ht ↦ ?_)
      (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_) (fun ⟨x, y, z⟩ hxyz ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at ht ⊢
      rcases ht with ⟨⟨h1, h2, h3⟩, hw⟩
      simp only [hw, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 4 ≠ 0),
        zero_pow (by decide : 10 ≠ 0), add_zero] at h1 h2 h3
      exact ⟨h1, h2, h3⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.1 (Prod.ext heq.2.1 (Prod.ext heq.2.2 (ht₁.2.trans ht₂.2.symm)))
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxyz
      refine ⟨(x, y, z, 0), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
      refine ⟨⟨?_, ?_, ?_⟩, trivial⟩
      · simpa using hxyz.1
      · simpa using hxyz.2.1
      · simpa using hxyz.2.2
  have hnz : #{t ∈ Finset.univ.filter P | ¬ t.2.2.2 = 0} =
      inhomSolCountFour F * (Fintype.card F - 1) := by
    rw [inhomSolCountFour_def]
    dsimp only
    rw [← Finset.card_univ (α := F), ← Finset.card_erase_of_mem (Finset.mem_univ (0 : F)),
      ← Finset.card_product]
    refine Finset.card_bij
      (fun t _ ↦ ((t.1 / t.2.2.2, t.2.1 / t.2.2.2, t.2.2.1 / t.2.2.2), t.2.2.2))
      (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_) (fun ⟨⟨u, v, s⟩, w⟩ huvsw ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_erase, and_true, P] at ht ⊢
      rcases ht with ⟨⟨h1, h2, h3⟩, hw⟩
      refine ⟨⟨?_, ?_, ?_⟩, hw⟩
      · rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, div_add_one (pow_ne_zero _ hw), h1,
          zero_div]
      · rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, div_add_one (pow_ne_zero _ hw), h2,
          zero_div]
      · rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, div_add_one (pow_ne_zero _ hw), h3,
          zero_div]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      rcases Prod.mk.injEq _ _ _ _ |>.mp heq with ⟨huvs, h4⟩
      rcases Prod.mk.injEq _ _ _ _ |>.mp huvs with ⟨h1, hvs⟩
      rcases Prod.mk.injEq _ _ _ _ |>.mp hvs with ⟨h2, h3⟩
      rw [h4] at h1 h2 h3
      have hc {a b : F} (hab : a / t₂.2.2.2 = b / t₂.2.2.2) : a = b := by
        rw [← div_mul_cancel₀ a ht₂.2, hab, div_mul_cancel₀ b ht₂.2]
      exact Prod.ext (hc h1) (Prod.ext (hc h2) (Prod.ext (hc h3) h4))
    · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true] at huvsw
      rcases huvsw with ⟨⟨h1, h2, h3⟩, hw⟩
      refine ⟨(u * w, v * w, s * w, w), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
        refine ⟨⟨?_, ?_, ?_⟩, hw⟩
        · calc (u * w) ^ 2 + (v * w) ^ 2 + (s * w) ^ 2 + w ^ 2
              = (u ^ 2 + v ^ 2 + s ^ 2 + 1) * w ^ 2 := by ring
            _ = 0 := by rw [h1, zero_mul]
        · calc (u * w) ^ 4 + (v * w) ^ 4 + (s * w) ^ 4 + w ^ 4
              = (u ^ 4 + v ^ 4 + s ^ 4 + 1) * w ^ 4 := by ring
            _ = 0 := by rw [h2, zero_mul]
        · calc (u * w) ^ 10 + (v * w) ^ 10 + (s * w) ^ 10 + w ^ 10
              = (u ^ 10 + v ^ 10 + s ^ 10 + 1) * w ^ 10 := by ring
            _ = 0 := by rw [h3, zero_mul]
      · simp [mul_div_cancel_right₀ _ hw]
  change (Finset.univ.filter P).card = _
  rw [← hsplit, h0, hnz, solCountThree_eq (by decide) hm hm3 hF,
    cm001_inhomSolCountFour_eq hF, hF]
  zify [h1le, h3le, show 3 ≤ 2 * 3 ^ m by omega]
  ring

/-- Fourth moment of the three-nonzero exponential sum over `𝔽_{3^m}` (`Odd m`, `¬ 3 ∣ m`):
`∑ α β γ, S(α, β, γ) ^ 4 = (8 * (3 ^ m - 1) ^ 2 + 1) * 3 ^ (3 * m)`. -/
theorem s04_fourth_moment {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F] {m : ℕ}
    (hm : Odd m) (hm3 : ¬ 3 ∣ m) (hF : Fintype.card F = 3 ^ m) :
    ∑ α : F, ∑ β : F, ∑ γ : F, expSumTuple 3 F ![2, 4, 10] ![α, β, γ] ^ 4 =
      ((8 * (3 ^ m - 1) ^ 2 + 1 : ℕ) : ℂ) * (3 : ℂ) ^ (3 * m) := by
  classical
  have h := sum_expSumTuple_pow (p := 3) (F := F) 4
  have hs : (![2, 3 + 1, 3 ^ 2 + 1] : Fin 3 → ℕ) = ![2, 4, 10] := by
    ext i; fin_cases i <;> decide
  have hcard : #{x : Fin 4 → F | (∑ i, x i ^ 2) = 0 ∧ (∑ i, x i ^ (3 + 1)) = 0 ∧
      (∑ i, x i ^ (3 ^ 2 + 1)) = 0} = solCountFour F := by
    rw [solCountFour_def]
    dsimp only
    refine Finset.card_bij (fun x _ ↦ (x 0, x 1, x 2, x 3))
      (fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_four] at hx ⊢
        exact hx)
      (fun x₁ _ x₂ _ heq ↦ by
        simp only [Prod.mk.injEq] at heq
        ext i; fin_cases i <;> [exact heq.1; exact heq.2.1; exact heq.2.2.1; exact heq.2.2.2])
      (fun ⟨a, b, c, d⟩ habcd ↦ by
        refine ⟨![a, b, c, d], ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_four] at habcd ⊢
        exact habcd)
  rw [hs] at h
  rw [hcard, cm01_solCountFour_eq hm hm3 hF, hF, Nat.cast_pow, ← pow_mul, mul_comm m 3] at h
  exact h

/-- Fourth-moment multiplicity equation over `𝔽_{3^m}` in `ℤ`:
`2 n_0 + 3^2 (n_{-1,1} + n_{1,1}) + 3^4 (2 n_2) + 3^6 (n_{-1,3} + n_{1,3}) + 3^8 (2 n_4) =
  (8 (3^m - 1)^2 - 3^m + 1) * 3^m`. -/
theorem c02_eq {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 3) F] {m : ℕ}
    (hm : Odd m) (hm3 : ¬ 3 ∣ m) (hF : Fintype.card F = 3 ^ m) :
    (2 : ℤ) * (nExpSumEven 3 F 0 : ℤ) +
        (3 : ℤ) ^ 2 * ((nExpSum 3 F (-1) 1 : ℤ) + (nExpSum 3 F 1 1 : ℤ)) +
        (3 : ℤ) ^ 4 * ((2 : ℤ) * (nExpSumEven 3 F 2 : ℤ)) +
        (3 : ℤ) ^ 6 * ((nExpSum 3 F (-1) 3 : ℤ) + (nExpSum 3 F 1 3 : ℤ)) +
        (3 : ℤ) ^ 8 * ((2 : ℤ) * (nExpSumEven 3 F 4 : ℤ)) =
      (8 * ((3 : ℤ) ^ m - 1) ^ 2 - (3 : ℤ) ^ m + 1) * (3 : ℤ) ^ m := by
  have hm4 := s04_fourth_moment hm hm3 hF
  have hs : (![2, 3 + 1, 3 ^ 2 + 1] : Fin 3 → ℕ) = ![2, 4, 10] := by
    ext i; fin_cases i <;> decide
  have hsum : ∑ α : Fin 3 → F, expSumQuadPoly 3 F 2 α ^ 4 =
      ((8 * (3 ^ m - 1) ^ 2 + 1 : ℕ) : ℂ) * (3 : ℂ) ^ (3 * m) := by
    rw [sum_fin_three_eq]
    simpa only [expSumQuadPoly_two_eq_expSumTuple, hs] using hm4
  have hexp := sum_expSumQuadPoly_pow_eq (p := 3) (by decide) hm hm3 hF 4
  rw [hexp,
    sum_signs_js_expand (fun ε j ↦ (nExpSum 3 F ε j : ℂ) * expSumTripleVal 3 F ε j ^ 4)] at hsum
  have hev_term (j : ℕ) (hj : Even j) :
      (nExpSum 3 F 1 j : ℂ) * expSumTripleVal 3 F 1 j ^ 4 +
        (nExpSum 3 F (-1) j : ℂ) * expSumTripleVal 3 F (-1) j ^ 4 =
      2 * (nExpSumEven 3 F j : ℂ) * (3 : ℂ) ^ (2 * m + 2 * j) := by
    have hsq1 := expSumTripleVal_even_sq (p := 3) (by decide) hm hF (Or.inl rfl) hj
    have hsqm1 := expSumTripleVal_even_sq (p := 3) (by decide) hm hF (Or.inr rfl) hj
    simp only [Nat.cast_ofNat] at hsq1 hsqm1
    have h4_1 : expSumTripleVal 3 F 1 j ^ 4 = (3 : ℂ) ^ (2 * m + 2 * j) := by
      calc expSumTripleVal 3 F 1 j ^ 4 = (expSumTripleVal 3 F 1 j ^ 2) ^ 2 := by ring
        _ = (-((3 : ℂ) ^ (m + j))) ^ 2 := by rw [hsq1]
        _ = (3 : ℂ) ^ (2 * (m + j)) := by rw [neg_sq, ← pow_mul, mul_comm (m + j) 2]
        _ = (3 : ℂ) ^ (2 * m + 2 * j) := by ring_nf
    have h4_m1 : expSumTripleVal 3 F (-1) j ^ 4 = (3 : ℂ) ^ (2 * m + 2 * j) := by
      calc expSumTripleVal 3 F (-1) j ^ 4 = (expSumTripleVal 3 F (-1) j ^ 2) ^ 2 := by ring
        _ = (-((3 : ℂ) ^ (m + j))) ^ 2 := by rw [hsqm1]
        _ = (3 : ℂ) ^ (2 * (m + j)) := by rw [neg_sq, ← pow_mul, mul_comm (m + j) 2]
        _ = (3 : ℂ) ^ (2 * m + 2 * j) := by ring_nf
    rw [h4_1, h4_m1, ← nExpSum_one_eq_neg_one (by decide) hm hF hj, ← nExpSumEven_def]
    ring
  have hodd_term (j : ℕ) (hj : Odd j) :
      (nExpSum 3 F 1 j : ℂ) * expSumTripleVal 3 F 1 j ^ 4 +
        (nExpSum 3 F (-1) j : ℂ) * expSumTripleVal 3 F (-1) j ^ 4 =
      ((nExpSum 3 F (-1) j : ℂ) + (nExpSum 3 F 1 j : ℂ)) * (3 : ℂ) ^ (2 * m + 2 * j) := by
    rw [expSumTripleVal_odd_eq hF 1 hj, expSumTripleVal_odd_eq hF (-1) hj]
    have h4 : 4 * ((m + j) / 2) = 2 * m + 2 * j := by obtain ⟨k, hk⟩ := hm.add_odd hj; omega
    calc (nExpSum 3 F 1 j : ℂ) * (((1 : ℤ) : ℂ) * (3 : ℂ) ^ ((m + j) / 2)) ^ 4 +
          (nExpSum 3 F (-1) j : ℂ) * (((-1 : ℤ) : ℂ) * (3 : ℂ) ^ ((m + j) / 2)) ^ 4
        = ((nExpSum 3 F (-1) j : ℂ) + (nExpSum 3 F 1 j : ℂ)) *
            ((3 : ℂ) ^ ((m + j) / 2)) ^ 4 := by push_cast; ring
      _ = ((nExpSum 3 F (-1) j : ℂ) + (nExpSum 3 F 1 j : ℂ)) *
            (3 : ℂ) ^ (2 * m + 2 * j) := by rw [← pow_mul, mul_comm ((m + j) / 2) 4, h4]
  rw [hev_term 0 (by decide), hev_term 2 (by decide), hev_term 4 (by decide),
    hodd_term 1 (by decide), hodd_term 3 (by decide)] at hsum
  have h1le : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_sub h1le] at hsum
  let lhsZ : ℤ := ((3 : ℤ) ^ m) ^ 4 + 2 * (nExpSumEven 3 F 0 : ℤ) * (3 : ℤ) ^ (2 * m) +
      ((nExpSum 3 F (-1) 1 : ℤ) + (nExpSum 3 F 1 1 : ℤ)) * (3 : ℤ) ^ (2 * m + 2) +
      2 * (nExpSumEven 3 F 2 : ℤ) * (3 : ℤ) ^ (2 * m + 4) +
      ((nExpSum 3 F (-1) 3 : ℤ) + (nExpSum 3 F 1 3 : ℤ)) * (3 : ℤ) ^ (2 * m + 6) +
      2 * (nExpSumEven 3 F 4 : ℤ) * (3 : ℤ) ^ (2 * m + 8)
  let rhsZ : ℤ := (8 * ((3 : ℤ) ^ m - 1) ^ 2 + 1) * (3 : ℤ) ^ (3 * m)
  have hZ : (lhsZ : ℂ) = (rhsZ : ℂ) := by
    dsimp only [lhsZ, rhsZ]; push_cast; linear_combination hsum
  have hZ' : lhsZ = rhsZ := Int.cast_injective hZ
  dsimp only [lhsZ, rhsZ] at hZ'
  have hfac : (3 : ℤ) ^ (2 * m) * ((2 : ℤ) * (nExpSumEven 3 F 0 : ℤ) +
        (3 : ℤ) ^ 2 * ((nExpSum 3 F (-1) 1 : ℤ) + (nExpSum 3 F 1 1 : ℤ)) +
        (3 : ℤ) ^ 4 * ((2 : ℤ) * (nExpSumEven 3 F 2 : ℤ)) +
        (3 : ℤ) ^ 6 * ((nExpSum 3 F (-1) 3 : ℤ) + (nExpSum 3 F 1 3 : ℤ)) +
        (3 : ℤ) ^ 8 * ((2 : ℤ) * (nExpSumEven 3 F 4 : ℤ))) =
      (3 : ℤ) ^ (2 * m) * ((8 * ((3 : ℤ) ^ m - 1) ^ 2 - (3 : ℤ) ^ m + 1) * (3 : ℤ) ^ m) := by
    have hp4m : ((3 : ℤ) ^ m) ^ 4 = (3 : ℤ) ^ (2 * m) * (3 : ℤ) ^ (2 * m) := by
      rw [← pow_mul, ← pow_add, show 2 * m + 2 * m = m * 4 by omega]
    have hp2 : (3 : ℤ) ^ (2 * m + 2) = (3 : ℤ) ^ (2 * m) * (3 : ℤ) ^ 2 := pow_add _ _ _
    have hp4 : (3 : ℤ) ^ (2 * m + 4) = (3 : ℤ) ^ (2 * m) * (3 : ℤ) ^ 4 := pow_add _ _ _
    have hp6 : (3 : ℤ) ^ (2 * m + 6) = (3 : ℤ) ^ (2 * m) * (3 : ℤ) ^ 6 := pow_add _ _ _
    have hp8 : (3 : ℤ) ^ (2 * m + 8) = (3 : ℤ) ^ (2 * m) * (3 : ℤ) ^ 8 := pow_add _ _ _
    have hp3m : (3 : ℤ) ^ (3 * m) = (3 : ℤ) ^ (2 * m) * (3 : ℤ) ^ m := by
      rw [← pow_add, show 2 * m + m = 3 * m by omega]
    have hp2m_eq : (3 : ℤ) ^ (2 * m) = (3 : ℤ) ^ m * (3 : ℤ) ^ m := by
      rw [← pow_add, show m + m = 2 * m by omega]
    linear_combination hZ' - hp4m -
      ((nExpSum 3 F (-1) 1 : ℤ) + (nExpSum 3 F 1 1 : ℤ)) * hp2 -
      2 * (nExpSumEven 3 F 2 : ℤ) * hp4 -
      ((nExpSum 3 F (-1) 3 : ℤ) + (nExpSum 3 F 1 3 : ℤ)) * hp6 -
      2 * (nExpSumEven 3 F 4 : ℤ) * hp8 +
      (8 * ((3 : ℤ) ^ m - 1) ^ 2 + 1) * hp3m - (3 : ℤ) ^ (2 * m) * hp2m_eq
  exact mul_left_cancel₀ (pow_ne_zero _ (by decide : (3 : ℤ) ≠ 0)) hfac

end FourthMoment

/-! ### 2. Concrete non-vacuity witness over `𝔽_{3^5}` -/

section Witness

local instance instFactPrimeThreeWitness : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Non-vacuity witness verifying that all moment, point-count, and multiplicity hypotheses are
jointly satisfied on `GaloisField 3 5`. -/
theorem moments_galoisField_three_five :
    let _ : Fintype (GaloisField 3 5) := Fintype.ofFinite (GaloisField 3 5)
    solCountTwo 3 (GaloisField 3 5) = 1 ∧
      inhomSolCountThree 3 (GaloisField 3 5) = 4 ∧
      solCountThree 3 (GaloisField 3 5) = 969 ∧
      inhomSolCountFour (GaloisField 3 5) = 1932 ∧
      solCountFour (GaloisField 3 5) = 468513 := by
  intro _
  have hcard : Fintype.card (GaloisField 3 5) = 3 ^ 5 := by
    rw [← Nat.card_eq_fintype_card]; simpa using GaloisField.card 3 (n := 5) (by decide)
  have hm : Odd 5 := ⟨2, rfl⟩
  have hm3 : ¬ 3 ∣ 5 := by decide
  refine ⟨solCountTwo_eq_one (by decide) hm hcard, ?_, ?_, ?_, ?_⟩
  · simpa using inhomSolCountThree_eq (by decide) hm3 hcard
  · simpa using solCountThree_eq (by decide) hm hm3 hcard
  · simpa using cm001_inhomSolCountFour_eq hcard
  · simpa using cm01_solCountFour_eq hm hm3 hcard

end Witness

end Papers.arxiv_1302_0394
