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

public import Papers.arxiv_1302_0394.Basic

import Mathlib.FieldTheory.Finite.Trace
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# First Three Moments and Value-Set Equations for Ternary Cyclic Codes

This module formalizes under standard Lean axioms the first three exponential-sum moments and the
value-set multiplicity equations (`arXivcyclic.tex`, Section 3.1)
for the three-nonzero exponential sum
\[
  S(\alpha, \beta, \gamma) = \sum_{x \in \mathbb{F}_q}
    \zeta_p^{\mathrm{Tr}(\alpha x^2 + \beta x^{p+1} + \gamma x^{p^2+1})}.
\]

1. **First three moments and point counts (`M_2`, `T_3`, `M_3`, `ES001`)**: for primes
   $p \equiv 3 \pmod 4$, odd $m$, and $3 \nmid m$ over $\mathbb{F}_{p^m}$, we prove $M_2 = 1$,
   $T_3 = p + 1$, $M_3 = (p + 1)(p^m - 1) + 1$, establish the general $k$-th moment power formula
   `sum_expSumTuple_pow` / `sum_expSumQuadPoly_pow_eq_solCount`, and evaluate
   $\sum S(\alpha,\beta,\gamma)^k$ for $k \in \{1, 2, 3\}$.
2. **Value sets `N_{ε,j}` and linear equations (`ES002`)**: we define `expSumTripleVal`,
   `expSumTriplesSet`, `nExpSum`, and `nExpSumEven`, establish odd-rank sign symmetry
   `nExpSum_one_eq_neg_one`, prove the disjoint 10-class partition of all nonzero triples for
   every odd $m$ with $3 \nmid m$ (covering both $m = 1$ and $m \ge 5$), prove the reusable
   $k$-th moment expansion `sum_expSumQuadPoly_pow_eq`, and derive all four equations of `ES002`
   in $\mathbb{Z}$.

## Main declarations

* `solCountTwo`, `inhomSolCountThree`, `solCountThree`, `solCountTwo_eq_one`,
  `inhomSolCountThree_eq`, `solCountThree_eq`.
* `sum_fin_three_eq`, `sum_expSumTuple_pow`, `sum_expSumQuadPoly_pow_eq_solCount`,
  `es001_first_moment`, `es001_second_moment`, `es001_third_moment`, `es001`.
* `expSumTripleVal`, `expSumTriplesSet`, `nExpSum`, `nExpSumEven`, `nExpSum_one_eq_neg_one`,
  `disjoint_expSumTriplesSet`, `mem_expSumTriplesSet_of_ne_zero`,
  `erase_zero_eq_biUnion_expSumTriplesSet`, `expSumTripleVal_even_sq`, `expSumTripleVal_even_neg`,
  `expSumTripleVal_odd_eq`, `sum_expSumQuadPoly_pow_eq`, `sum_signs_js_expand`.
* `es002_eq_card`, `es002_eq_first`, `es002_eq_second`, `es002_eq_third`, `es002`.

## Source correspondence

* `arXivcyclic.tex` (`arXiv:1302.0394v1`): Section 3.1 (`ES001`,
  `CM02`, `ES01`, `ES0002`, `CM022`, `0001`, `0002`, `ES002`).

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_1302_0394

private lemma finrank_zmod_eq {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] {m : ℕ} (hF : Fintype.card F = p ^ m) :
    Module.finrank (ZMod p) F = m := by
  have hpow := Module.natCard_eq_pow_finrank (K := ZMod p) (V := F)
  rw [Nat.card_eq_fintype_card, Nat.card_zmod, hF] at hpow
  exact (Nat.pow_right_injective (Fact.out : p.Prime).one_lt hpow).symm

/-! ### 1. Section 3.1: Solution counts `M_2`, `T_3`, `M_3` and first three moments (`ES001`) -/

section MomentsOneToThree

/-- Homogeneous two-variable point count
`M_2 = #{(x, y) ∈ F² | x² + y² = 0 ∧ x^(p+1) + y^(p+1) = 0 ∧ x^(p²+1) + y^(p²+1) = 0}`. -/
noncomputable def solCountTwo (p : ℕ) (F : Type*) [Field F] [Fintype F] : ℕ :=
  let _ := Classical.decEq F
  #{t : F × F | t.1 ^ 2 + t.2 ^ 2 = 0 ∧ t.1 ^ (p + 1) + t.2 ^ (p + 1) = 0 ∧
    t.1 ^ (p ^ 2 + 1) + t.2 ^ (p ^ 2 + 1) = 0}

/-- Defining equation for `solCountTwo`. -/
theorem solCountTwo_def (p : ℕ) (F : Type*) [Field F] [Fintype F] :
    solCountTwo p F =
      let _ := Classical.decEq F
      #{t : F × F | t.1 ^ 2 + t.2 ^ 2 = 0 ∧ t.1 ^ (p + 1) + t.2 ^ (p + 1) = 0 ∧
        t.1 ^ (p ^ 2 + 1) + t.2 ^ (p ^ 2 + 1) = 0} :=
  rfl

/-- Inhomogeneous two-variable point count
`T_3 = #{(x, y) ∈ F² | x² + y² + 1 = 0 ∧ x^(p+1) + y^(p+1) + 1 = 0 ∧ x^(p²+1) + y^(p²+1) + 1 = 0}`.
-/
noncomputable def inhomSolCountThree (p : ℕ) (F : Type*) [Field F] [Fintype F] : ℕ :=
  let _ := Classical.decEq F
  #{t : F × F | t.1 ^ 2 + t.2 ^ 2 + 1 = 0 ∧ t.1 ^ (p + 1) + t.2 ^ (p + 1) + 1 = 0 ∧
    t.1 ^ (p ^ 2 + 1) + t.2 ^ (p ^ 2 + 1) + 1 = 0}

/-- Defining equation for `inhomSolCountThree`. -/
theorem inhomSolCountThree_def (p : ℕ) (F : Type*) [Field F] [Fintype F] :
    inhomSolCountThree p F =
      let _ := Classical.decEq F
      #{t : F × F | t.1 ^ 2 + t.2 ^ 2 + 1 = 0 ∧ t.1 ^ (p + 1) + t.2 ^ (p + 1) + 1 = 0 ∧
        t.1 ^ (p ^ 2 + 1) + t.2 ^ (p ^ 2 + 1) + 1 = 0} :=
  rfl

/-- Homogeneous three-variable point count `M_3` of triples `(x, y, z) ∈ F³` satisfying
`x² + y² + z² = 0`, `x^(p+1) + y^(p+1) + z^(p+1) = 0`, and `x^(p²+1) + y^(p²+1) + z^(p²+1) = 0`. -/
noncomputable def solCountThree (p : ℕ) (F : Type*) [Field F] [Fintype F] : ℕ :=
  let _ := Classical.decEq F
  #{t : F × F × F | t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = 0 ∧
    t.1 ^ (p + 1) + t.2.1 ^ (p + 1) + t.2.2 ^ (p + 1) = 0 ∧
    t.1 ^ (p ^ 2 + 1) + t.2.1 ^ (p ^ 2 + 1) + t.2.2 ^ (p ^ 2 + 1) = 0}

/-- Defining equation for `solCountThree`. -/
theorem solCountThree_def (p : ℕ) (F : Type*) [Field F] [Fintype F] :
    solCountThree p F =
      let _ := Classical.decEq F
      #{t : F × F × F | t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = 0 ∧
        t.1 ^ (p + 1) + t.2.1 ^ (p + 1) + t.2.2 ^ (p + 1) = 0 ∧
        t.1 ^ (p ^ 2 + 1) + t.2.1 ^ (p ^ 2 + 1) + t.2.2 ^ (p ^ 2 + 1) = 0} :=
  rfl

private lemma pow_odd_mod_four_eq_three {p : ℕ} (hp4 : p % 4 = 3) {m : ℕ} (hm : Odd m) :
    p ^ m % 4 = 3 := by
  obtain ⟨k, rfl⟩ := hm
  induction k with
  | zero => simpa using hp4
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, sq, Nat.mul_mod, ih,
      Nat.mul_mod p p, hp4]

private lemma two_ne_zero_of_card_eq_pow {p : ℕ} (hp2 : p % 2 = 1) {F : Type*} [Field F]
    [Fintype F] {m : ℕ} (hF : Fintype.card F = p ^ m) : (2 : F) ≠ 0 := by
  intro h2
  have hdvd2 : addOrderOf (1 : F) ∣ 2 :=
    addOrderOf_dvd_of_nsmul_eq_zero (by simpa [nsmul_eq_mul] using h2)
  have hdvdF : addOrderOf (1 : F) ∣ p ^ m := by
    rw [← hF]; exact addOrderOf_dvd_of_nsmul_eq_zero card_nsmul_eq_zero
  have hcop : Nat.Coprime (p ^ m) 2 :=
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hp2)).pow_left m
  have hdvd1 : addOrderOf (1 : F) ∣ 1 := by
    simpa [hcop.gcd_eq_one] using Nat.dvd_gcd hdvdF hdvd2
  have hord1 : addOrderOf (1 : F) = 1 := Nat.dvd_one.mp hdvd1
  exact one_ne_zero (α := F) (by simpa [hord1] using addOrderOf_nsmul_eq_zero (1 : F))

private lemma not_exists_sq_eq_neg_one {p : ℕ} (hp4 : p % 4 = 3) {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (hm : Odd m) (hF : Fintype.card F = p ^ m) : ¬ ∃ t : F, t ^ 2 = -1 := by
  rintro ⟨t, ht⟩
  have htwo_ne : (2 : F) ≠ 0 := two_ne_zero_of_card_eq_pow (by omega) hF
  have ht0 : t ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero, eq_comm] at ht
    exact neg_ne_zero.mpr (one_ne_zero (α := F)) ht
  have hpow : t ^ (Fintype.card F - 1) = 1 := FiniteField.pow_card_sub_one_eq_one t ht0
  have hmod : (p ^ m) % 4 = 3 := pow_odd_mod_four_eq_three hp4 hm
  have hq_odd : Odd ((p ^ m - 1) / 2) := Nat.odd_iff.mpr (by omega)
  have hexp : Fintype.card F - 1 = 2 * ((p ^ m - 1) / 2) := by rw [hF]; omega
  rw [hexp, pow_mul, ht, hq_odd.neg_one_pow] at hpow
  exact htwo_ne (by linear_combination -hpow)

/-- When `p % 4 = 3`, `Odd m`, and `|F| = p ^ m`, the homogeneous two-variable system has unique
solution `(0, 0)`, i.e. `solCountTwo p F = 1`. -/
theorem solCountTwo_eq_one {p : ℕ} (hp4 : p % 4 = 3) {F : Type*} [Field F]
    [Fintype F] {m : ℕ} (hm : Odd m) (hF : Fintype.card F = p ^ m) :
    solCountTwo p F = 1 := by
  classical
  have hnosq := not_exists_sq_eq_neg_one hp4 hm hF
  rw [solCountTwo_def]
  have hset : (Finset.univ.filter fun t : F × F ↦
      t.1 ^ 2 + t.2 ^ 2 = 0 ∧ t.1 ^ (p + 1) + t.2 ^ (p + 1) = 0 ∧
        t.1 ^ (p ^ 2 + 1) + t.2 ^ (p ^ 2 + 1) = 0) = {(0, 0)} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hxy, _, _⟩
      by_cases hy : y = 0
      · subst hy
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
          sq_eq_zero_iff] at hxy
        exact ⟨hxy, rfl⟩
      · refine False.elim (hnosq ⟨x / y, ?_⟩)
        rw [div_pow, div_eq_iff (pow_ne_zero 2 hy), neg_one_mul]
        exact eq_neg_of_add_eq_zero_left hxy
    · rintro ⟨rfl, rfl⟩
      simp [zero_pow (by positivity : p + 1 ≠ 0), zero_pow (by positivity : p ^ 2 + 1 ≠ 0)]
  convert congrArg Finset.card hset
  simp

private lemma pow_three_mul_eq_self {F : Type*} [Monoid F] {x : F} {p : ℕ} (hx : x ^ (p ^ 3) = x)
    (k : ℕ) : x ^ (p ^ (3 * k)) = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [show 3 * (k + 1) = 3 * k + 3 by omega, pow_add, pow_mul, ih, hx]

private lemma pow_prime_eq_self_of_pow_cube_eq {F : Type*} [Field F] [Fintype F] {p m : ℕ}
    (hm3 : ¬ 3 ∣ m) (hF : Fintype.card F = p ^ m) {x : F} (hx : x ^ (p ^ 3) = x) :
    x ^ p = x := by
  have hxcard : x ^ (p ^ m) = x := by rw [← hF]; exact FiniteField.pow_card x
  rcases (by omega : m % 3 = 1 ∨ m % 3 = 2) with h1 | h2
  · rw [show m = 3 * (m / 3) + 1 by omega, pow_add, pow_one, pow_mul,
      pow_three_mul_eq_self hx] at hxcard
    exact hxcard
  · rw [show m = 3 * (m / 3) + 2 by omega, pow_add, pow_mul,
      pow_three_mul_eq_self hx] at hxcard
    have hx3 : (x ^ (p ^ 2)) ^ p = x ^ p := by rw [hxcard]
    rw [← pow_mul, ← pow_succ] at hx3
    exact (hx.symm.trans hx3).symm

private lemma pow_prime_eq_self_iff_mem_range {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] (x : F) :
    x ^ p = x ↔ ∃ a : ZMod p, algebraMap (ZMod p) F a = x := by
  classical
  constructor
  · intro hx
    let P : Polynomial F := Polynomial.X ^ p - Polynomial.X
    have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
    have hP0 : P ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hp1
    have hPdeg : P.natDegree = p := by
      dsimp only [P]
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simp [hp1]),
        Polynomial.natDegree_X_pow]
    let S : Finset F := Finset.univ.image (algebraMap (ZMod p) F)
    have hScard : S.card = p := by
      dsimp only [S]
      rw [Finset.card_image_of_injective _ (algebraMap (ZMod p) F).injective,
        Finset.card_univ, ZMod.card]
    have hSsub : S ⊆ P.roots.toFinset := by
      intro y hy
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← map_pow,
        ZMod.pow_card, sub_self]
    have hcard_le : P.roots.toFinset.card ≤ p :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hPdeg.le)
    have heq : S = P.roots.toFinset :=
      Finset.eq_of_subset_of_card_le hSsub (hScard.symm ▸ hcard_le)
    have hx_root : x ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
      simp [P, hx]
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (heq ▸ hx_root)
    exact ⟨a, ha⟩
  · rintro ⟨a, rfl⟩
    rw [← map_pow, ZMod.pow_card]

/-- When `p % 4 = 3`, `¬ 3 ∣ m`, and `|F| = p ^ m`, the inhomogeneous two-variable system has
`p + 1` solutions: `inhomSolCountThree p F = p + 1`. -/
theorem inhomSolCountThree_eq {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) {F : Type*} [Field F]
    [Fintype F] [Algebra (ZMod p) F] {m : ℕ} (hm3 : ¬ 3 ∣ m)
    (hF : Fintype.card F = p ^ m) :
    inhomSolCountThree p F = p + 1 := by
  classical
  have : CharP F p := (Algebra.charP_iff (ZMod p) F p).mp inferInstance
  have : ExpChar F p := .prime Fact.out
  have hp_odd : p % 2 = 1 := by omega
  have hp_even1 : Even (p + 1) := by
    obtain ⟨k, hk⟩ := Nat.odd_iff.mpr hp_odd; exact ⟨k + 1, by omega⟩
  have hp_even2 : Even (p ^ 2 + 1) := by
    obtain ⟨k, hk⟩ := (Nat.odd_iff.mpr hp_odd).pow (n := 2); exact ⟨k + 1, by omega⟩
  have hsol_iff (x y : F) :
      (x ^ 2 + y ^ 2 + 1 = 0 ∧ x ^ (p + 1) + y ^ (p + 1) + 1 = 0 ∧
        x ^ (p ^ 2 + 1) + y ^ (p ^ 2 + 1) + 1 = 0) ↔
      ∃ a b : ZMod p, algebraMap (ZMod p) F a = x ∧ algebraMap (ZMod p) F b = y ∧
        a ^ 2 + b ^ 2 = -1 := by
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hcoord : ∀ u v : F,
          u ^ (p + 1) + v ^ (p + 1) + 1 = 0 → u ^ (p ^ 2 + 1) + v ^ (p ^ 2 + 1) + 1 = 0 →
            u ^ p = u := by
        intro u v hu2 hu3
        have hv2 : v ^ (p + 1) = -(u ^ (p + 1) + 1) := by linear_combination hu2
        have hv3 : v ^ (p ^ 2 + 1) = -(u ^ (p ^ 2 + 1) + 1) := by linear_combination hu3
        have hpow_eq : (u ^ (p + 1) + 1) ^ (p ^ 2 + 1) = (u ^ (p ^ 2 + 1) + 1) ^ (p + 1) := by
          calc (u ^ (p + 1) + 1) ^ (p ^ 2 + 1)
              = (-(u ^ (p + 1) + 1)) ^ (p ^ 2 + 1) := (hp_even2.neg_pow _).symm
            _ = (v ^ (p + 1)) ^ (p ^ 2 + 1) := by rw [hv2]
            _ = (v ^ (p ^ 2 + 1)) ^ (p + 1) := by rw [← pow_mul, mul_comm, pow_mul]
            _ = (-(u ^ (p ^ 2 + 1) + 1)) ^ (p + 1) := by rw [hv3]
            _ = (u ^ (p ^ 2 + 1) + 1) ^ (p + 1) := hp_even1.neg_pow _
        have hfact : (u ^ p - u) ^ p * (u ^ (p ^ 3) - u) = 0 := by
          have hlhs : (u ^ (p + 1) + 1) ^ (p ^ 2 + 1) =
              (u ^ (p ^ 3) * u ^ (p ^ 2) + 1) * (u ^ p * u + 1) := by
            rw [pow_succ _ (p ^ 2), add_pow_char_pow, one_pow, ← pow_mul,
              show (p + 1) * p ^ 2 = p ^ 3 + p ^ 2 by ring, pow_add, pow_succ u p]
          have hrhs : (u ^ (p ^ 2 + 1) + 1) ^ (p + 1) =
              (u ^ (p ^ 3) * u ^ p + 1) * (u ^ (p ^ 2) * u + 1) := by
            rw [pow_succ _ p, add_pow_char, one_pow, ← pow_mul,
              show (p ^ 2 + 1) * p = p ^ 3 + p by ring, pow_add, pow_succ u (p ^ 2)]
          have hsub : (u ^ p - u) ^ p = u ^ (p ^ 2) - u ^ p := by
            rw [sub_pow_char, ← pow_mul, ← sq]
          have hdiff := sub_eq_zero.mpr hpow_eq
          rw [hlhs, hrhs] at hdiff
          rw [hsub]; linear_combination hdiff
        rcases mul_eq_zero.mp hfact with h | h
        · exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)
        · exact pow_prime_eq_self_of_pow_cube_eq hm3 hF (sub_eq_zero.mp h)
      obtain ⟨a, ha⟩ := (pow_prime_eq_self_iff_mem_range x).mp (hcoord x y h2 h3)
      obtain ⟨b, hb⟩ := (pow_prime_eq_self_iff_mem_range y).mp
        (hcoord y x (by linear_combination h2) (by linear_combination h3))
      refine ⟨a, b, ha, hb, (algebraMap (ZMod p) F).injective ?_⟩
      rw [map_add, map_pow, map_pow, map_neg, map_one, ha, hb]
      linear_combination h1
    · rintro ⟨a, b, rfl, rfl, hab⟩
      have ha_p : algebraMap (ZMod p) F a ^ p = algebraMap (ZMod p) F a := by
        rw [← map_pow, ZMod.pow_card]
      have hb_p : algebraMap (ZMod p) F b ^ p = algebraMap (ZMod p) F b := by
        rw [← map_pow, ZMod.pow_card]
      have ha_p2 : algebraMap (ZMod p) F a ^ (p ^ 2) = algebraMap (ZMod p) F a := by
        rw [pow_two, pow_mul, ha_p, ha_p]
      have hb_p2 : algebraMap (ZMod p) F b ^ (p ^ 2) = algebraMap (ZMod p) F b := by
        rw [pow_two, pow_mul, hb_p, hb_p]
      have hsq : algebraMap (ZMod p) F a ^ 2 + algebraMap (ZMod p) F b ^ 2 + 1 = 0 := by
        rw [← map_pow, ← map_pow, ← map_one (algebraMap (ZMod p) F), ← map_add, ← map_add, hab,
          neg_add_cancel, map_zero]
      refine ⟨hsq, ?_, ?_⟩
      · rw [pow_add _ p 1, pow_add _ p 1, pow_one, pow_one, ha_p, hb_p, ← sq, ← sq]; exact hsq
      · rw [pow_add _ (p ^ 2) 1, pow_add _ (p ^ 2) 1, pow_one, pow_one, ha_p2, hb_p2, ← sq, ← sq]
        exact hsq
  have hse : #{v : Fin 2 → ZMod p | ∑ i : Fin 2, (1 : ZMod p) * v i ^ 2 = -1} = p + 1 := by
    have hF2 : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
    have h := se01_diagonal hF2 (ι := Fin 2) (n := 2) (by decide) (by decide)
      (Fintype.card_fin 2) (d := ![1, 1]) (fun i ↦ by fin_cases i <;> exact one_ne_zero) (-1)
    have hsum : ∀ v : Fin 2 → ZMod p,
        (∑ i : Fin 2, (![1, 1] : Fin 2 → ZMod p) i * v i ^ 2) =
          ∑ i : Fin 2, (1 : ZMod p) * v i ^ 2 := fun v ↦
      Finset.sum_congr rfl fun i _ ↦ by fin_cases i <;> rfl
    simp_rw [hsum] at h
    have hu : upsilon (-1 : ZMod p) = -1 := by
      have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
      exact upsilon_of_ne_zero (neg_ne_zero.mpr one_ne_zero)
    have hprod : (∏ i : Fin 2, (![1, 1] : Fin 2 → ZMod p) i) = 1 := by
      rw [Fin.prod_univ_two]; simp
    have hneg1 : quadraticChar (ZMod p) ((-1 : ZMod p) ^ (2 / 2) * 1) = -1 := by
      rw [show 2 / 2 = 1 by decide, pow_one, mul_one]
      refine quadraticChar_neg_one_iff_not_isSquare.mpr ?_
      rintro ⟨t, ht⟩
      exact not_exists_sq_eq_neg_one hp4 odd_one (by rw [ZMod.card, pow_one])
        ⟨t, by rw [sq, ← ht]⟩
    rw [ZMod.card, hu, hprod, hneg1] at h
    have hZ : (#{v : Fin 2 → ZMod p | ∑ i : Fin 2, (1 : ZMod p) * v i ^ 2 = -1} : ℤ) =
        ((p + 1 : ℕ) : ℤ) := by push_cast; linear_combination h
    exact Int.ofNat_inj.mp hZ
  have hbij : inhomSolCountThree p F =
      #{v : Fin 2 → ZMod p | ∑ i : Fin 2, (1 : ZMod p) * v i ^ 2 = -1} := by
    rw [inhomSolCountThree_def]
    dsimp only
    refine (Finset.card_bij (fun (v : Fin 2 → ZMod p) _ ↦
        (algebraMap (ZMod p) F (v 0), algebraMap (ZMod p) F (v 1)))
      (fun v hv ↦ ?_) (fun v₁ _ v₂ _ heq ↦ ?_) (fun ⟨x, y⟩ hxy ↦ ?_)).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_two, one_mul] at hv ⊢
      exact (hsol_iff _ _).mpr ⟨v 0, v 1, rfl, rfl, hv⟩
    · simp only [Prod.mk.injEq] at heq
      ext i; fin_cases i
      · exact (algebraMap (ZMod p) F).injective heq.1
      · exact (algebraMap (ZMod p) F).injective heq.2
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy
      obtain ⟨a, b, rfl, rfl, hab⟩ := (hsol_iff x y).mp hxy
      refine ⟨![a, b], ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_two, one_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      exact hab
  exact hbij.trans hse

/-- When `p % 4 = 3`, `Odd m`, `¬ 3 ∣ m`, and `|F| = p ^ m`, the homogeneous three-variable
system has `(p + 1) * (p ^ m - 1) + 1` solutions. -/
theorem solCountThree_eq {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) {F : Type*} [Field F]
    [Fintype F] [Algebra (ZMod p) F] {m : ℕ} (hm : Odd m) (hm3 : ¬ 3 ∣ m)
    (hF : Fintype.card F = p ^ m) :
    solCountThree p F = (p + 1) * (p ^ m - 1) + 1 := by
  classical
  rw [solCountThree_def]
  dsimp only
  let P : F × F × F → Prop := fun t ↦
    t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = 0 ∧
    t.1 ^ (p + 1) + t.2.1 ^ (p + 1) + t.2.2 ^ (p + 1) = 0 ∧
    t.1 ^ (p ^ 2 + 1) + t.2.1 ^ (p ^ 2 + 1) + t.2.2 ^ (p ^ 2 + 1) = 0
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter P) (p := fun t : F × F × F ↦ t.2.2 = 0)
  have h0 : #{t ∈ Finset.univ.filter P | t.2.2 = 0} = solCountTwo p F := by
    rw [solCountTwo_def]
    dsimp only
    refine Finset.card_bij (fun t _ ↦ (t.1, t.2.1)) (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_)
      (fun ⟨x, y⟩ hxy ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at ht ⊢
      rcases ht with ⟨⟨h1, h2, h3⟩, hz⟩
      simp only [hz, zero_pow two_ne_zero, zero_pow (by positivity : p + 1 ≠ 0),
        zero_pow (by positivity : p ^ 2 + 1 ≠ 0), add_zero] at h1 h2 h3
      exact ⟨h1, h2, h3⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.1 (Prod.ext heq.2 (ht₁.2.trans ht₂.2.symm))
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy
      refine ⟨(x, y, 0), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
      refine ⟨⟨by simpa using hxy.1, ?_, ?_⟩, trivial⟩
      · simpa [zero_pow (by positivity : p + 1 ≠ 0)] using hxy.2.1
      · simpa [zero_pow (by positivity : p ^ 2 + 1 ≠ 0)] using hxy.2.2
  have hnz : #{t ∈ Finset.univ.filter P | ¬ t.2.2 = 0} =
      inhomSolCountThree p F * (Fintype.card F - 1) := by
    rw [inhomSolCountThree_def]
    dsimp only
    rw [← Finset.card_univ (α := F), ← Finset.card_erase_of_mem (Finset.mem_univ (0 : F)),
      ← Finset.card_product]
    refine Finset.card_bij (fun t _ ↦ ((t.1 / t.2.2, t.2.1 / t.2.2), t.2.2))
      (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_) (fun ⟨⟨u, v⟩, z⟩ huvz ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_erase, and_true, P] at ht ⊢
      rcases ht with ⟨⟨h1, h2, h3⟩, hz⟩
      refine ⟨⟨?_, ?_, ?_⟩, hz⟩
      · rw [div_pow, div_pow, ← add_div, div_add_one (pow_ne_zero _ hz), h1, zero_div]
      · rw [div_pow, div_pow, ← add_div, div_add_one (pow_ne_zero _ hz), h2, zero_div]
      · rw [div_pow, div_pow, ← add_div, div_add_one (pow_ne_zero _ hz), h3, zero_div]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
      rcases Prod.mk.injEq _ _ _ _ |>.mp heq with ⟨huv, h3⟩
      rcases Prod.mk.injEq _ _ _ _ |>.mp huv with ⟨h1, h2⟩
      rw [h3] at h1 h2
      have hc {a b : F} (hab : a / t₂.2.2 = b / t₂.2.2) : a = b := by
        rw [← div_mul_cancel₀ a ht₂.2, hab, div_mul_cancel₀ b ht₂.2]
      exact Prod.ext (hc h1) (Prod.ext (hc h2) h3)
    · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true] at huvz
      rcases huvz with ⟨⟨h1, h2, h3⟩, hz⟩
      refine ⟨(u * z, v * z, z), ?_, by simp [mul_div_cancel_right₀ _ hz]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
      refine ⟨⟨?_, ?_, ?_⟩, hz⟩
      · rw [show (u * z) ^ 2 + (v * z) ^ 2 + z ^ 2 = (u ^ 2 + v ^ 2 + 1) * z ^ 2 by ring,
          h1, zero_mul]
      · rw [show (u * z) ^ (p + 1) + (v * z) ^ (p + 1) + z ^ (p + 1) =
          (u ^ (p + 1) + v ^ (p + 1) + 1) * z ^ (p + 1) by ring, h2, zero_mul]
      · rw [show (u * z) ^ (p ^ 2 + 1) + (v * z) ^ (p ^ 2 + 1) + z ^ (p ^ 2 + 1) =
          (u ^ (p ^ 2 + 1) + v ^ (p ^ 2 + 1) + 1) * z ^ (p ^ 2 + 1) by ring, h3, zero_mul]
  change (Finset.univ.filter P).card = _
  rw [← hsplit, h0, hnz, solCountTwo_eq_one hp4 hm hF, inhomSolCountThree_eq hp4 hm3 hF, hF]
  ring

private lemma sum_stdAddChar_trace_mul {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod p) F] (u : F) :
    ∑ α : F, ZMod.stdAddChar (Algebra.trace (ZMod p) F (α * u)) =
      if u = 0 then (Fintype.card F : ℂ) else 0 := by
  let ψ : AddChar F ℂ := ZMod.stdAddChar.compAddMonoidHom (Algebra.trace (ZMod p) F).toAddMonoidHom
  have hψ : ψ.IsPrimitive := by
    intro a ha
    have hnondeg := (traceForm_nondegenerate (ZMod p) F).1 a
    have hex : ∃ v : F, Algebra.trace (ZMod p) F (a * v) ≠ 0 := by
      by_contra! hall
      exact ha (hnondeg fun v ↦ by simpa [Algebra.traceForm_apply] using hall v)
    obtain ⟨v, hv⟩ := hex
    rw [AddChar.ne_one_iff]
    refine ⟨v, ?_⟩
    rw [AddChar.mulShift_apply]
    change ZMod.stdAddChar (Algebra.trace (ZMod p) F (a * v)) ≠ 1
    intro heq
    exact hv (ZMod.injective_stdAddChar (heq.trans ZMod.stdAddChar.map_zero_eq_one.symm))
  simpa [ψ, mul_comm u] using AddChar.sum_mulShift u hψ

private lemma addChar_prod_eq {ι A M : Type*} [AddCommMonoid A] [CommMonoid M]
    (ψ : AddChar A M) (s : Finset ι) (f : ι → A) :
    ∏ i ∈ s, ψ (f i) = ψ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, ψ.map_add_eq_mul, ih]

/-- Reindexes a sum over `Fin 3 → F` as a triple sum over `F`. -/
theorem sum_fin_three_eq {F : Type*} [Fintype F] {M : Type*} [AddCommMonoid M]
    (f : (Fin 3 → F) → M) :
    ∑ α : Fin 3 → F, f α = ∑ α : F, ∑ β : F, ∑ γ : F, f ![α, β, γ] := by
  let e : F × F × F ≃ (Fin 3 → F) :=
    { toFun := fun t ↦ ![t.1, t.2.1, t.2.2]
      invFun := fun α ↦ (α 0, α 1, α 2)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun α ↦ by ext i; fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e (fun t ↦ f (e t)) f (fun _ ↦ rfl)]
  simp_rw [Fintype.sum_prod_type]
  rfl

/-- General `k`-th moment identity expressing the triple sum of `S(α, β, γ) ^ k` as `|F| ^ 3`
times the `k`-variable homogeneous point count. -/
theorem sum_expSumTuple_pow {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod p) F] (k : ℕ) :
    ∑ α : F, ∑ β : F, ∑ γ : F, expSumTuple p F ![2, p + 1, p ^ 2 + 1] ![α, β, γ] ^ k =
      (#{x : Fin k → F | (∑ i, x i ^ 2) = 0 ∧ (∑ i, x i ^ (p + 1)) = 0 ∧
        (∑ i, x i ^ (p ^ 2 + 1)) = 0} : ℂ) * (Fintype.card F : ℂ) ^ 3 := by
  have hpow (α β γ : F) : expSumTuple p F ![2, p + 1, p ^ 2 + 1] ![α, β, γ] ^ k =
      ∑ x : Fin k → F,
        ZMod.stdAddChar (Algebra.trace (ZMod p) F (α * ∑ i, x i ^ 2)) *
        ZMod.stdAddChar (Algebra.trace (ZMod p) F (β * ∑ i, x i ^ (p + 1))) *
        ZMod.stdAddChar (Algebra.trace (ZMod p) F (γ * ∑ i, x i ^ (p ^ 2 + 1))) := by
    rw [expSumTuple_def, Fintype.sum_pow]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hterm (i : Fin k) : ∑ j : Fin 3, ![α, β, γ] j * x i ^
          (![2, p + 1, p ^ 2 + 1] : Fin 3 → ℕ) j =
        α * x i ^ 2 + β * x i ^ (p + 1) + γ * x i ^ (p ^ 2 + 1) := by
      rw [Fin.sum_univ_three]; rfl
    simp_rw [hterm]
    rw [addChar_prod_eq, ← map_sum (Algebra.trace (ZMod p) F)]
    have hsum_eq : ∑ i : Fin k, (α * x i ^ 2 + β * x i ^ (p + 1) + γ * x i ^ (p ^ 2 + 1)) =
        α * (∑ i, x i ^ 2) + β * (∑ i, x i ^ (p + 1)) + γ * (∑ i, x i ^ (p ^ 2 + 1)) := by
      simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsum_eq, (Algebra.trace (ZMod p) F).map_add, (Algebra.trace (ZMod p) F).map_add,
      ZMod.stdAddChar.map_add_eq_mul, ZMod.stdAddChar.map_add_eq_mul]
  simp_rw [hpow]
  have hinner (x : Fin k → F) :
      (∑ α : F, ∑ β : F, ∑ γ : F,
        ZMod.stdAddChar (Algebra.trace (ZMod p) F (α * ∑ i, x i ^ 2)) *
        ZMod.stdAddChar (Algebra.trace (ZMod p) F (β * ∑ i, x i ^ (p + 1))) *
        ZMod.stdAddChar (Algebra.trace (ZMod p) F (γ * ∑ i, x i ^ (p ^ 2 + 1)))) =
      if (∑ i, x i ^ 2) = 0 ∧ (∑ i, x i ^ (p + 1)) = 0 ∧ (∑ i, x i ^ (p ^ 2 + 1)) = 0
      then (Fintype.card F : ℂ) ^ 3 else 0 := by
    have hγ (α β : F) :
        (∑ γ : F,
          ZMod.stdAddChar (Algebra.trace (ZMod p) F (α * ∑ i, x i ^ 2)) *
          ZMod.stdAddChar (Algebra.trace (ZMod p) F (β * ∑ i, x i ^ (p + 1))) *
          ZMod.stdAddChar (Algebra.trace (ZMod p) F (γ * ∑ i, x i ^ (p ^ 2 + 1)))) =
        ZMod.stdAddChar (Algebra.trace (ZMod p) F (α * ∑ i, x i ^ 2)) *
        ZMod.stdAddChar (Algebra.trace (ZMod p) F (β * ∑ i, x i ^ (p + 1))) *
        (∑ γ : F, ZMod.stdAddChar (Algebra.trace (ZMod p) F (γ * ∑ i, x i ^ (p ^ 2 + 1)))) :=
      (Finset.mul_sum _ _ _).symm
    simp_rw [hγ, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, sum_stdAddChar_trace_mul]
    by_cases h1 : (∑ i, x i ^ 2) = 0 <;>
      by_cases h2 : (∑ i, x i ^ (p + 1)) = 0 <;>
      by_cases h3 : (∑ i, x i ^ (p ^ 2 + 1)) = 0 <;>
      simp [h1, h2, h3]; ring
  have hswap :
      (∑ α : F, ∑ β : F, ∑ γ : F, ∑ x : Fin k → F,
        ZMod.stdAddChar (Algebra.trace (ZMod p) F (α * ∑ i, x i ^ 2)) *
        ZMod.stdAddChar (Algebra.trace (ZMod p) F (β * ∑ i, x i ^ (p + 1))) *
        ZMod.stdAddChar (Algebra.trace (ZMod p) F (γ * ∑ i, x i ^ (p ^ 2 + 1)))) =
      ∑ x : Fin k → F, ∑ α : F, ∑ β : F, ∑ γ : F,
        ZMod.stdAddChar (Algebra.trace (ZMod p) F (α * ∑ i, x i ^ 2)) *
        ZMod.stdAddChar (Algebra.trace (ZMod p) F (β * ∑ i, x i ^ (p + 1))) *
        ZMod.stdAddChar (Algebra.trace (ZMod p) F (γ * ∑ i, x i ^ (p ^ 2 + 1))) := by
    have hs1 (α β : F) := Finset.sum_comm (s := (Finset.univ : Finset F))
      (t := (Finset.univ : Finset (Fin k → F)))
      (f := fun γ x ↦
        ZMod.stdAddChar (Algebra.trace (ZMod p) F (α * ∑ i, x i ^ 2)) *
        ZMod.stdAddChar (Algebra.trace (ZMod p) F (β * ∑ i, x i ^ (p + 1))) *
        ZMod.stdAddChar (Algebra.trace (ZMod p) F (γ * ∑ i, x i ^ (p ^ 2 + 1))))
    simp_rw [hs1]
    have hs2 (α : F) := Finset.sum_comm (s := (Finset.univ : Finset F))
      (t := (Finset.univ : Finset (Fin k → F)))
      (f := fun β x ↦ ∑ γ : F,
        ZMod.stdAddChar (Algebra.trace (ZMod p) F (α * ∑ i, x i ^ 2)) *
        ZMod.stdAddChar (Algebra.trace (ZMod p) F (β * ∑ i, x i ^ (p + 1))) *
        ZMod.stdAddChar (Algebra.trace (ZMod p) F (γ * ∑ i, x i ^ (p ^ 2 + 1))))
    simp_rw [hs2]
    exact Finset.sum_comm
  rw [hswap, Finset.sum_congr rfl fun x _ ↦ hinner x, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul]

/-- General `k`-th moment identity for `expSumQuadPoly p F 2 α` over `α : Fin 3 → F` in terms of
the `k`-variable homogeneous point count. -/
theorem sum_expSumQuadPoly_pow_eq_solCount {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] [Algebra (ZMod p) F] (k : ℕ) :
    ∑ α : Fin 3 → F, expSumQuadPoly p F 2 α ^ k =
      (#{x : Fin k → F | (∑ i, x i ^ 2) = 0 ∧ (∑ i, x i ^ (p + 1)) = 0 ∧
        (∑ i, x i ^ (p ^ 2 + 1)) = 0} : ℂ) * (Fintype.card F : ℂ) ^ 3 := by
  rw [sum_fin_three_eq]
  simp_rw [expSumQuadPoly_two_eq_expSumTuple]
  exact sum_expSumTuple_pow k

/-- First moment of the three-nonzero exponential sum:
`∑ α β γ, S(α, β, γ) = p ^ (3 * m)`. -/
theorem es001_first_moment {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] {m : ℕ} (hF : Fintype.card F = p ^ m) :
    ∑ α : F, ∑ β : F, ∑ γ : F, expSumTuple p F ![2, p + 1, p ^ 2 + 1] ![α, β, γ] =
      (p : ℂ) ^ (3 * m) := by
  classical
  have h := sum_expSumTuple_pow (p := p) (F := F) 1
  simp only [pow_one] at h
  have hfilt : (Finset.univ.filter fun x : Fin 1 → F ↦
      (∑ i, x i ^ 2) = 0 ∧ (∑ i, x i ^ (p + 1)) = 0 ∧ (∑ i, x i ^ (p ^ 2 + 1)) = 0) =
      {0} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_one,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hx2, _, _⟩
      ext i; fin_cases i; exact sq_eq_zero_iff.mp hx2
    · rintro rfl
      simp [zero_pow (by positivity : p + 1 ≠ 0), zero_pow (by positivity : p ^ 2 + 1 ≠ 0)]
  rw [hfilt, Finset.card_singleton, Nat.cast_one, one_mul, hF, Nat.cast_pow, ← pow_mul,
    mul_comm m 3] at h
  exact h

/-- Second moment of the three-nonzero exponential sum:
`∑ α β γ, S(α, β, γ) ^ 2 = p ^ (3 * m)`. -/
theorem es001_second_moment {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) {F : Type*} [Field F]
    [Fintype F] [Algebra (ZMod p) F] {m : ℕ} (hm : Odd m) (hF : Fintype.card F = p ^ m) :
    ∑ α : F, ∑ β : F, ∑ γ : F, expSumTuple p F ![2, p + 1, p ^ 2 + 1] ![α, β, γ] ^ 2 =
      (p : ℂ) ^ (3 * m) := by
  classical
  have h := sum_expSumTuple_pow (p := p) (F := F) 2
  have hcard : #{x : Fin 2 → F | (∑ i, x i ^ 2) = 0 ∧ (∑ i, x i ^ (p + 1)) = 0 ∧
      (∑ i, x i ^ (p ^ 2 + 1)) = 0} = solCountTwo p F := by
    rw [solCountTwo_def]
    dsimp only
    refine Finset.card_bij (fun x _ ↦ (x 0, x 1))
      (fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_two] at hx ⊢
        exact hx)
      (fun x₁ _ x₂ _ heq ↦ by
        simp only [Prod.mk.injEq] at heq
        ext i; fin_cases i <;> [exact heq.1; exact heq.2])
      (fun ⟨a, b⟩ hab ↦ by
        refine ⟨![a, b], ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_two] at hab ⊢
        exact hab)
  rw [hcard, solCountTwo_eq_one hp4 hm hF, Nat.cast_one, one_mul, hF, Nat.cast_pow, ← pow_mul,
    mul_comm m 3] at h
  exact h

/-- Third moment of the three-nonzero exponential sum:
`∑ α β γ, S(α, β, γ) ^ 3 = ((p + 1) * (p ^ m - 1) + 1) * p ^ (3 * m)`. -/
theorem es001_third_moment {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) {F : Type*} [Field F]
    [Fintype F] [Algebra (ZMod p) F] {m : ℕ} (hm : Odd m) (hm3 : ¬ 3 ∣ m)
    (hF : Fintype.card F = p ^ m) :
    ∑ α : F, ∑ β : F, ∑ γ : F, expSumTuple p F ![2, p + 1, p ^ 2 + 1] ![α, β, γ] ^ 3 =
      (((p + 1) * (p ^ m - 1) + 1 : ℕ) : ℂ) * (p : ℂ) ^ (3 * m) := by
  classical
  have h := sum_expSumTuple_pow (p := p) (F := F) 3
  have hcard : #{x : Fin 3 → F | (∑ i, x i ^ 2) = 0 ∧ (∑ i, x i ^ (p + 1)) = 0 ∧
      (∑ i, x i ^ (p ^ 2 + 1)) = 0} = solCountThree p F := by
    rw [solCountThree_def]
    dsimp only
    refine Finset.card_bij (fun x _ ↦ (x 0, x 1, x 2))
      (fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_three] at hx ⊢
        exact hx)
      (fun x₁ _ x₂ _ heq ↦ by
        simp only [Prod.mk.injEq] at heq
        ext i; fin_cases i <;> [exact heq.1; exact heq.2.1; exact heq.2.2])
      (fun ⟨a, b, c⟩ habc ↦ by
        refine ⟨![a, b, c], ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_three] at habc ⊢
        exact habc)
  rw [hcard, solCountThree_eq hp4 hm hm3 hF, hF, Nat.cast_pow, ← pow_mul, mul_comm m 3] at h
  exact h

/-- Combined first three moments of `S(α, β, γ)` when `p % 4 = 3`, `Odd m`, and `¬ 3 ∣ m`. -/
theorem es001 {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] {m : ℕ} (hm : Odd m) (hm3 : ¬ 3 ∣ m)
    (hF : Fintype.card F = p ^ m) :
    (∑ α : F, ∑ β : F, ∑ γ : F, expSumTuple p F ![2, p + 1, p ^ 2 + 1] ![α, β, γ] =
        (p : ℂ) ^ (3 * m)) ∧
      (∑ α : F, ∑ β : F, ∑ γ : F, expSumTuple p F ![2, p + 1, p ^ 2 + 1] ![α, β, γ] ^ 2 =
        (p : ℂ) ^ (3 * m)) ∧
      (∑ α : F, ∑ β : F, ∑ γ : F, expSumTuple p F ![2, p + 1, p ^ 2 + 1] ![α, β, γ] ^ 3 =
        (((p + 1) * (p ^ m - 1) + 1 : ℕ) : ℂ) * (p : ℂ) ^ (3 * m)) :=
  ⟨es001_first_moment hF, es001_second_moment hp4 hm hF, es001_third_moment hp4 hm hm3 hF⟩

end MomentsOneToThree

/-! ### 2. Value sets `N_{ε,j}`, counts `n_{ε,j}`, `n_j`, and equations (`ES002`) -/

section ValueSetsAndES002

/-- Canonical target exponential-sum value for sign `ε` and rank-codimension `j`. -/
noncomputable def expSumTripleVal (p : ℕ) (F : Type*) [Field F] [Algebra (ZMod p) F] (ε : ℤ)
    (j : ℕ) : ℂ :=
  if Even j then
    (ε : ℂ) * Complex.I *
      (((p : ℝ) ^ (((Module.finrank (ZMod p) F : ℝ) + (j : ℝ)) / 2) : ℝ) : ℂ)
  else
    (ε : ℂ) * (p : ℂ) ^ ((Module.finrank (ZMod p) F + j) / 2)

/-- Defining equation for `expSumTripleVal`. -/
theorem expSumTripleVal_def (p : ℕ) (F : Type*) [Field F] [Algebra (ZMod p) F] (ε : ℤ)
    (j : ℕ) :
    expSumTripleVal p F ε j =
      if Even j then
        (ε : ℂ) * Complex.I *
          (((p : ℝ) ^ (((Module.finrank (ZMod p) F : ℝ) + (j : ℝ)) / 2) : ℝ) : ℂ)
      else
        (ε : ℂ) * (p : ℂ) ^ ((Module.finrank (ZMod p) F + j) / 2) :=
  rfl

/-- The set `N_{ε, j}` of nonzero triples `α : Fin 3 → F` whose exponential sum equals
`ε * p^((m + j)/2)` (`j` odd) or `ε * i * p^((m + j)/2)` (`j` even). -/
noncomputable def expSumTriplesSet (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod p) F] (ε : ℤ) (j : ℕ) : Finset (Fin 3 → F) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun α : Fin 3 → F ↦
    α ≠ 0 ∧ expSumQuadPoly p F 2 α = expSumTripleVal p F ε j

/-- Defining equation for `expSumTriplesSet`. -/
theorem expSumTriplesSet_def (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod p) F] (ε : ℤ) (j : ℕ) :
    expSumTriplesSet p F ε j =
      let _ := Classical.propDecidable
      Finset.univ.filter fun α : Fin 3 → F ↦
        α ≠ 0 ∧ expSumQuadPoly p F 2 α = expSumTripleVal p F ε j :=
  rfl

/-- Membership characterization for `expSumTriplesSet`. -/
@[simp, grind =]
theorem mem_expSumTriplesSet_iff {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] {ε : ℤ} {j : ℕ} {α : Fin 3 → F} :
    α ∈ expSumTriplesSet p F ε j ↔ α ≠ 0 ∧ expSumQuadPoly p F 2 α = expSumTripleVal p F ε j := by
  classical
  simp [expSumTriplesSet_def]

/-- Even-`j` membership characterization for `expSumTriplesSet`. -/
theorem mem_expSumTriplesSet_even_iff {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] {ε : ℤ} {j : ℕ} (hj : Even j) {α : Fin 3 → F} :
    α ∈ expSumTriplesSet p F ε j ↔
      α ≠ 0 ∧ expSumQuadPoly p F 2 α = (ε : ℂ) * Complex.I *
        (((p : ℝ) ^ (((Module.finrank (ZMod p) F : ℝ) + (j : ℝ)) / 2) : ℝ) : ℂ) := by
  rw [mem_expSumTriplesSet_iff, expSumTripleVal_def, ite_eq_left_iff.mpr fun h ↦ absurd hj h]

/-- Odd-`j` membership characterization for `expSumTriplesSet`. -/
theorem mem_expSumTriplesSet_odd_iff {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] {ε : ℤ} {j : ℕ} (hj : Odd j) {α : Fin 3 → F} :
    α ∈ expSumTriplesSet p F ε j ↔
      α ≠ 0 ∧ expSumQuadPoly p F 2 α =
        (ε : ℂ) * (p : ℂ) ^ ((Module.finrank (ZMod p) F + j) / 2) := by
  rw [mem_expSumTriplesSet_iff, expSumTripleVal_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hj)]

/-- Multiplicity `n_{ε, j} = |N_{ε, j}|`. -/
noncomputable def nExpSum (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod p) F] (ε : ℤ) (j : ℕ) : ℕ :=
  (expSumTriplesSet p F ε j).card

/-- Defining equation for `nExpSum`. -/
theorem nExpSum_def (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod p) F] (ε : ℤ) (j : ℕ) :
    nExpSum p F ε j = (expSumTriplesSet p F ε j).card :=
  rfl

/-- Common even-`j` multiplicity `n_j := n_{1, j}`. -/
noncomputable def nExpSumEven (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod p) F] (j : ℕ) : ℕ :=
  nExpSum p F 1 j

/-- Defining equation for `nExpSumEven`. -/
theorem nExpSumEven_def (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F]
    [Algebra (ZMod p) F] (j : ℕ) :
    nExpSumEven p F j = nExpSum p F 1 j :=
  rfl

private lemma expSumTripleVal_even_eq_sqrtPStar {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F] {m : ℕ} (hm : Odd m)
    (hF : Fintype.card F = p ^ m) (ε : ℤ) {j : ℕ} (hj : Even j) :
    expSumTripleVal p F ε j =
      (ε : ℂ) * (sqrtPStar p * (p : ℂ) ^ ((m + j - 1) / 2)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hfin : Module.finrank (ZMod p) F = m := finrank_zmod_eq hF
  have hm_odd : Odd (m + j) := hm.add_even hj
  have hmj : m + j = 2 * ((m + j - 1) / 2) + 1 := by obtain ⟨k, hk⟩ := hm_odd; omega
  have hrpow : (p : ℝ) ^ (((m : ℝ) + (j : ℝ)) / 2) =
      Real.sqrt p * (p : ℝ) ^ ((m + j - 1) / 2) := by
    have hexp : ((m : ℝ) + (j : ℝ)) / 2 = (((m + j - 1) / 2 : ℕ) : ℝ) + 1 / 2 := by
      have : (m : ℝ) + (j : ℝ) = ((2 * ((m + j - 1) / 2) + 1 : ℕ) : ℝ) := by exact_mod_cast hmj
      rw [this]; push_cast; ring
    rw [hexp, Real.rpow_add hp_pos, Real.rpow_natCast, ← Real.sqrt_eq_rpow, mul_comm]
  have hsqrt : sqrtPStar p = Complex.I * (Real.sqrt p : ℂ) := by
    rw [sqrtPStar_eq_I_pow_mul_sqrt (by omega), show (p - 1) / 2 % 2 = 1 by omega, pow_one]
  rw [expSumTripleVal_def, ite_eq_left_iff.mpr fun h ↦ absurd hj h, hfin, hrpow]
  push_cast
  rw [hsqrt]
  ring

/-- Odd-rank sign symmetry for the value-set counts: when `p % 4 = 3`, `Odd m`, `|F| = p ^ m`, and
`Even j`, `n_{1, j} = n_{-1, j}`. -/
theorem nExpSum_one_eq_neg_one {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) {F : Type*} [Field F]
    [Fintype F] [Algebra (ZMod p) F] {m : ℕ} (hm : Odd m) (hF : Fintype.card F = p ^ m)
    {j : ℕ} (hj : Even j) :
    nExpSum p F 1 j = nExpSum p F (-1) j := by
  have hfin : Module.finrank (ZMod p) F = m := finrank_zmod_eq hF
  let b : Module.Basis (Fin m) (ZMod p) F := Module.finBasisOfFinrankEq (ZMod p) F hfin
  let s : ℕ := (m + j - 1) / 2
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hzero_im : (expSumQuadPoly p F 2 (0 : Fin 3 → F)).im = 0 := by
    have h0 : expSumQuadPoly p F 2 (0 : Fin 3 → F) = (Fintype.card F : ℂ) := by
      rw [expSumQuadPoly_def]
      have hz (x : F) : traceQuadPoly p 2 (0 : Fin 3 → F) x = 0 := by simp [traceQuadPoly_def]
      simp [hz]
    rw [h0]; simp
  have him_ne (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
      ((ε : ℂ) * (sqrtPStar p * (p : ℂ) ^ s)).im ≠ 0 := by
    have hval := expSumTripleVal_even_eq_sqrtPStar hp4 hm hF ε hj
    rw [← hval, expSumTripleVal_def, ite_eq_left_iff.mpr fun h ↦ absurd hj h]
    have him : ((ε : ℂ) * Complex.I *
        (((p : ℝ) ^ (((Module.finrank (ZMod p) F : ℝ) + (j : ℝ)) / 2) : ℝ) : ℂ)).im =
        (ε : ℝ) * (p : ℝ) ^ (((Module.finrank (ZMod p) F : ℝ) + (j : ℝ)) / 2) := by
      simp [Complex.mul_im]
    rw [him]
    refine mul_ne_zero ?_ (Real.rpow_pos_of_pos hp_pos _).ne'
    rcases hε with rfl | rfl <;> norm_num
  classical
  have hfilt (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
      expSumTriplesSet p F ε j =
        Finset.univ.filter fun α : Fin 3 → F ↦
          expSumQuadPoly p F 2 α = (ε : ℂ) * (sqrtPStar p * (p : ℂ) ^ s) := by
    ext α
    simp only [mem_expSumTriplesSet_iff, Finset.mem_filter, Finset.mem_univ, true_and,
      expSumTripleVal_even_eq_sqrtPStar hp4 hm hF ε hj]
    refine ⟨And.right, fun hα ↦ ⟨?_, hα⟩⟩
    rintro rfl
    exact him_ne ε hε (by rw [← hα, hzero_im])
  rw [nExpSum_def, nExpSum_def, hfilt 1 (Or.inl rfl), hfilt (-1) (Or.inr rfl)]
  simp only [Int.cast_one, one_mul, Int.cast_neg, neg_one_mul]
  exact ro01_card_eq_neg (by omega) b 2 s

/-- Disjointness of distinct `N_{ε, j}` sets for `ε₁, ε₂ ∈ {1, -1}` and `Odd m`. -/
theorem disjoint_expSumTriplesSet {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] {m : ℕ} (hm : Odd m) (hF : Fintype.card F = p ^ m)
    {ε₁ ε₂ : ℤ} (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) {j₁ j₂ : ℕ}
    (hne : ε₁ ≠ ε₂ ∨ j₁ ≠ j₂) :
    Disjoint (expSumTriplesSet p F ε₁ j₁) (expSumTriplesSet p F ε₂ j₂) := by
  rw [Finset.disjoint_left]
  intro α hα₁ hα₂
  rw [mem_expSumTriplesSet_iff] at hα₁ hα₂
  have hval : expSumTripleVal p F ε₁ j₁ = expSumTripleVal p F ε₂ j₂ :=
    hα₁.2.symm.trans hα₂.2
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp_pos : (0 : ℝ) < p := by linarith
  have hfin : Module.finrank (ZMod p) F = m := finrank_zmod_eq hF
  have hoddc (ε : ℤ) (k : ℕ) : (ε : ℂ) * (p : ℂ) ^ k = (((ε : ℝ) * (p : ℝ) ^ k : ℝ) : ℂ) := by
    push_cast; rfl
  rw [expSumTripleVal_def, expSumTripleVal_def] at hval
  rcases Nat.even_or_odd j₁ with hj₁ | hj₁ <;> rcases Nat.even_or_odd j₂ with hj₂ | hj₂
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj₁ h,
      ite_eq_left_iff.mpr fun h ↦ absurd hj₂ h, hfin] at hval
    have him := congrArg Complex.im hval
    simp only [Complex.mul_im, Complex.intCast_re, Complex.I_im, mul_one, Complex.intCast_im,
      Complex.I_re, mul_zero, add_zero, zero_add, Complex.ofReal_re, Complex.ofReal_im] at him
    have hsq : ((p : ℝ) ^ (((m : ℝ) + (j₁ : ℝ)) / 2)) ^ 2 =
        ((p : ℝ) ^ (((m : ℝ) + (j₂ : ℝ)) / 2)) ^ 2 := by
      have h1 : ((ε₁ : ℝ) * (p : ℝ) ^ (((m : ℝ) + (j₁ : ℝ)) / 2)) ^ 2 =
          ((p : ℝ) ^ (((m : ℝ) + (j₁ : ℝ)) / 2)) ^ 2 := by rcases hε₁ with rfl | rfl <;> ring
      have h2 : ((ε₂ : ℝ) * (p : ℝ) ^ (((m : ℝ) + (j₂ : ℝ)) / 2)) ^ 2 =
          ((p : ℝ) ^ (((m : ℝ) + (j₂ : ℝ)) / 2)) ^ 2 := by rcases hε₂ with rfl | rfl <;> ring
      rw [← h1, ← h2, him]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hp_pos.le,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul hp_pos.le] at hsq
    have hexp : (((m : ℝ) + (j₁ : ℝ)) / 2) * 2 = (((m : ℝ) + (j₂ : ℝ)) / 2) * 2 :=
      (Real.strictMono_rpow_of_base_gt_one hp1).injective hsq
    have hj_eq : j₁ = j₂ := Nat.cast_injective (R := ℝ) (by linarith)
    subst hj_eq
    have hε_eq : (ε₁ : ℝ) = (ε₂ : ℝ) :=
      mul_right_cancel₀ (Real.rpow_pos_of_pos hp_pos _).ne' him
    exact hne.elim (fun h ↦ h (Int.cast_injective hε_eq)) (fun h ↦ h rfl)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj₁ h,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hj₂), hoddc] at hval
    have hre := congrArg Complex.re hval
    simp only [Complex.mul_re, Complex.intCast_re, Complex.I_re, mul_zero, Complex.intCast_im,
      Complex.I_im, zero_mul, sub_self, Complex.ofReal_re, Complex.ofReal_im] at hre
    have hne0 : (ε₂ : ℝ) * (p : ℝ) ^ ((Module.finrank (ZMod p) F + j₂) / 2) ≠ 0 :=
      mul_ne_zero (by rcases hε₂ with rfl | rfl <;> norm_num) (pow_ne_zero _ hp_pos.ne')
    exact hne0 hre.symm
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hj₁),
      ite_eq_left_iff.mpr fun h ↦ absurd hj₂ h, hoddc] at hval
    have hre := congrArg Complex.re hval
    simp only [Complex.mul_re, Complex.intCast_re, Complex.I_re, mul_zero, Complex.intCast_im,
      Complex.I_im, zero_mul, sub_self, Complex.ofReal_re, Complex.ofReal_im] at hre
    have hne0 : (ε₁ : ℝ) * (p : ℝ) ^ ((Module.finrank (ZMod p) F + j₁) / 2) ≠ 0 :=
      mul_ne_zero (by rcases hε₁ with rfl | rfl <;> norm_num) (pow_ne_zero _ hp_pos.ne')
    exact hne0 hre
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hj₁),
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hj₂),
      hfin, hoddc, hoddc] at hval
    have hre := congrArg Complex.re hval
    simp only [Complex.ofReal_re] at hre
    have hsq : ((p : ℝ) ^ ((m + j₁) / 2)) ^ 2 = ((p : ℝ) ^ ((m + j₂) / 2)) ^ 2 := by
      have h1 : ((ε₁ : ℝ) * (p : ℝ) ^ ((m + j₁) / 2)) ^ 2 = ((p : ℝ) ^ ((m + j₁) / 2)) ^ 2 := by
        rcases hε₁ with rfl | rfl <;> ring
      have h2 : ((ε₂ : ℝ) * (p : ℝ) ^ ((m + j₂) / 2)) ^ 2 = ((p : ℝ) ^ ((m + j₂) / 2)) ^ 2 := by
        rcases hε₂ with rfl | rfl <;> ring
      rw [← h1, ← h2, hre]
    rw [← pow_mul, ← pow_mul] at hsq
    have hexp : (m + j₁) / 2 * 2 = (m + j₂) / 2 * 2 :=
      (pow_right_strictMono₀ hp1).injective hsq
    obtain ⟨k₁, hk₁⟩ := hm.add_odd hj₁
    obtain ⟨k₂, hk₂⟩ := hm.add_odd hj₂
    have hj_eq : j₁ = j₂ := by omega
    subst hj_eq
    have hε_eq : (ε₁ : ℝ) = (ε₂ : ℝ) :=
      mul_right_cancel₀ (pow_ne_zero _ hp_pos.ne') hre
    exact hne.elim (fun h ↦ h (Int.cast_injective hε_eq)) (fun h ↦ h rfl)

/-- Every nonzero triple `α ≠ 0` lies in `expSumTriplesSet p F ε j` for some `ε ∈ {1, -1}` and
`j ∈ {0, 1, 2, 3, 4}`, for all `Odd m` with `¬ 3 ∣ m` (including `m = 1`). -/
theorem mem_expSumTriplesSet_of_ne_zero {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) {F : Type*}
    [Field F] [Fintype F] [Algebra (ZMod p) F] {m : ℕ} (hm : Odd m) (hm3 : ¬ 3 ∣ m)
    (hF : Fintype.card F = p ^ m) {α : Fin 3 → F} (hα : α ≠ 0) :
    ∃ ε ∈ ({1, -1} : Finset ℤ), ∃ j ∈ ({0, 1, 2, 3, 4} : Finset ℕ),
      α ∈ expSumTriplesSet p F ε j := by
  have hfin : Module.finrank (ZMod p) F = m := finrank_zmod_eq hF
  let b : Module.Basis (Fin m) (ZMod p) F := Module.finBasisOfFinrankEq (ZMod p) F hfin
  have hα_eq : α = ![α 0, α 1, α 2] := by ext i; fin_cases i <;> rfl
  have hα_prod : (α 0, α 1, α 2) ≠ (0, 0, 0) := fun h0 ↦ hα <| by
    ext i
    have h0' := congrArg Prod.fst h0
    have h1' := congrArg (fun t : F × F × F ↦ t.2.1) h0
    have h2' := congrArg (fun t : F × F × F ↦ t.2.2) h0
    fin_cases i <;> assumption
  let r : ℕ := (FiniteField.traceQuadMatrix p 2 α b).rank
  have hr_le : r ≤ m := by
    dsimp only [r]; simpa only [hfin] using FiniteField.rank_traceQuadMatrix_le_finrank p 2 α b
  have hr_mem : r ∈ ({m, m - 1, m - 2, m - 3, m - 4} : Set ℕ) := by
    rcases Nat.lt_or_ge m 5 with hm_lt | hm5
    · have hm1 : m = 1 := by
        rcases hm with ⟨k, rfl⟩
        by_contra h
        have hk : k = 1 := by omega
        subst hk; exact hm3 (by decide)
      rw [hm1] at hr_le ⊢
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
    · simpa only [← hα_eq] using rq02_rank_mem (p := p) (by omega) (by omega) b hα_prod
  have hj_le : m - r ≤ 4 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr_mem; omega
  have hj_mem : m - r ∈ ({0, 1, 2, 3, 4} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  rcases Nat.even_or_odd r with hr_even | hr_odd
  · obtain ⟨ε, hε, hS, _⟩ := es02_quadPoly_even_rank (p := p) (by omega) b 2 α hr_even
    have hj_odd : Odd (m - r) := by
      rcases hm with ⟨k, hk⟩; rcases hr_even with ⟨l, hl⟩; exact ⟨k - l, by omega⟩
    have h_exp : m - r / 2 = (m + (m - r)) / 2 := by
      rcases hr_even with ⟨l, hl⟩; omega
    refine ⟨ε, by simpa using hε, m - r, hj_mem, ?_⟩
    rw [mem_expSumTriplesSet_odd_iff hj_odd, hfin, ← h_exp]
    exact ⟨hα, hS⟩
  · obtain ⟨ε, hε, hS, _⟩ := es02_quadPoly_odd_rank (p := p) (by omega) b 2 α hr_odd
    have hj_even : Even (m - r) := by
      rcases hm with ⟨k, hk⟩; rcases hr_odd with ⟨l, hl⟩; exact ⟨k - l, by omega⟩
    have h_exp : m - (r + 1) / 2 = (m + (m - r) - 1) / 2 := by
      rcases hr_odd with ⟨l, hl⟩; omega
    refine ⟨ε, by simpa using hε, m - r, hj_mem, ?_⟩
    rw [mem_expSumTriplesSet_iff]
    refine ⟨hα, ?_⟩
    rw [expSumTripleVal_even_eq_sqrtPStar hp4 hm hF ε hj_even, ← h_exp, ← mul_assoc]
    exact hS

/-- Partition of all nonzero triples `Finset.univ.erase 0` into the 10 disjoint value sets
`expSumTriplesSet p F ε j` for `(ε, j) ∈ {1, -1} × {0, 1, 2, 3, 4}`. -/
theorem erase_zero_eq_biUnion_expSumTriplesSet {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F] {m : ℕ} (hm : Odd m)
    (hm3 : ¬ 3 ∣ m) (hF : Fintype.card F = p ^ m) :
    Finset.univ.erase (0 : Fin 3 → F) =
      (({1, -1} : Finset ℤ) ×ˢ ({0, 1, 2, 3, 4} : Finset ℕ)).biUnion
        (fun x ↦ expSumTriplesSet p F x.1 x.2) := by
  ext α
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_biUnion, Finset.mem_product]
  constructor
  · intro hα
    obtain ⟨ε, hε, j, hj, hmem⟩ := mem_expSumTriplesSet_of_ne_zero hp4 hm hm3 hF hα
    exact ⟨(ε, j), ⟨hε, hj⟩, hmem⟩
  · rintro ⟨⟨ε, j⟩, _, hmem⟩
    exact (mem_expSumTriplesSet_iff.mp hmem).1

private lemma pairwiseDisjoint_expSumTriplesSet {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Fintype F] [Algebra (ZMod p) F] {m : ℕ} (hm : Odd m) (hF : Fintype.card F = p ^ m) :
    ((({1, -1} : Finset ℤ) ×ˢ ({0, 1, 2, 3, 4} : Finset ℕ) : Finset (ℤ × ℕ)) :
      Set (ℤ × ℕ)).PairwiseDisjoint (fun x ↦ expSumTriplesSet p F x.1 x.2) := by
  rintro ⟨ε₁, j₁⟩ hx₁ ⟨ε₂, j₂⟩ hx₂ hne
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_insert,
    Finset.mem_singleton] at hx₁ hx₂
  have hne' : ε₁ ≠ ε₂ ∨ j₁ ≠ j₂ := by
    by_contra h; apply hne; ext <;> omega
  exact disjoint_expSumTriplesSet hm hF hx₁.1 hx₂.1 hne'

/-- Expansion of the `k`-th moment `∑ α, expSumQuadPoly p F 2 α ^ k` over the 10-class value-set
partition together with `α = 0`. -/
theorem sum_expSumQuadPoly_pow_eq {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) {F : Type*}
    [Field F] [Fintype F] [Algebra (ZMod p) F] {m : ℕ} (hm : Odd m) (hm3 : ¬ 3 ∣ m)
    (hF : Fintype.card F = p ^ m) (k : ℕ) :
    ∑ α : Fin 3 → F, expSumQuadPoly p F 2 α ^ k =
      ((p : ℂ) ^ m) ^ k +
        ∑ x ∈ ({1, -1} : Finset ℤ) ×ˢ ({0, 1, 2, 3, 4} : Finset ℕ),
          (nExpSum p F x.1 x.2 : ℂ) * expSumTripleVal p F x.1 x.2 ^ k := by
  classical
  have h0 : expSumQuadPoly p F 2 (0 : Fin 3 → F) = (p : ℂ) ^ m := by
    rw [expSumQuadPoly_def]
    have hz (x : F) : traceQuadPoly p 2 (0 : Fin 3 → F) x = 0 := by simp [traceQuadPoly_def]
    simp [hz, hF]
  have hdisj := pairwiseDisjoint_expSumTriplesSet hm hF
  have hpart := erase_zero_eq_biUnion_expSumTriplesSet hp4 hm hm3 hF
  have hunion :
      (∑ α ∈ Finset.univ.erase (0 : Fin 3 → F), expSumQuadPoly p F 2 α ^ k) =
        ∑ x ∈ ({1, -1} : Finset ℤ) ×ˢ ({0, 1, 2, 3, 4} : Finset ℕ),
          ∑ α ∈ expSumTriplesSet p F x.1 x.2, expSumQuadPoly p F 2 α ^ k := by
    rw [hpart, Finset.sum_biUnion hdisj]
  have hterm (x : ℤ × ℕ) :
      (∑ α ∈ expSumTriplesSet p F x.1 x.2, expSumQuadPoly p F 2 α ^ k) =
        (nExpSum p F x.1 x.2 : ℂ) * expSumTripleVal p F x.1 x.2 ^ k := by
    have hcongr : ∑ α ∈ expSumTriplesSet p F x.1 x.2, expSumQuadPoly p F 2 α ^ k =
        ∑ _α ∈ expSumTriplesSet p F x.1 x.2, expSumTripleVal p F x.1 x.2 ^ k :=
      Finset.sum_congr rfl fun α hα ↦ by rw [(mem_expSumTriplesSet_iff.mp hα).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, nExpSum_def]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 3 → F)), h0, hunion]
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦ hterm x

/-- Explicit 10-term expansion of a sum over `({1, -1} : Finset ℤ) ×ˢ {0, 1, 2, 3, 4}`. -/
theorem sum_signs_js_expand (g : ℤ → ℕ → ℂ) :
    (∑ x ∈ ({1, -1} : Finset ℤ) ×ˢ ({0, 1, 2, 3, 4} : Finset ℕ), g x.1 x.2) =
      (g 1 0 + g (-1) 0) + (g 1 1 + g (-1) 1) + (g 1 2 + g (-1) 2) +
        (g 1 3 + g (-1) 3) + (g 1 4 + g (-1) 4) := by
  rw [Finset.sum_product]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_singleton, Finset.mem_insert,
    OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true,
    show (1 : ℤ) ≠ -1 by decide]
  ring

/-- Square of `expSumTripleVal` for even `j` when `p % 4 = 3` and `Odd m`. -/
theorem expSumTripleVal_even_sq {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) {F : Type*}
    [Field F] [Fintype F] [Algebra (ZMod p) F] {m : ℕ} (hm : Odd m)
    (hF : Fintype.card F = p ^ m) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {j : ℕ} (hj : Even j) :
    expSumTripleVal p F ε j ^ 2 = -((p : ℂ) ^ (m + j)) := by
  rw [expSumTripleVal_even_eq_sqrtPStar hp4 hm hF ε hj]
  have hε2 : (ε : ℂ) ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hsq : sqrtPStar p ^ 2 = -(p : ℂ) := by
    rw [sqrtPStar_sq (by omega), pStar_def]
    have hneg : legendreSym p (-1) = -1 := by
      have hp_mod2 : p % 2 = 1 := by omega
      have hp_odd_div : Odd (p / 2) := Nat.odd_iff.mpr (by omega)
      rw [legendreSym.at_neg_one (by omega), ZMod.χ₄_eq_neg_one_pow hp_mod2,
        hp_odd_div.neg_one_pow]
    rw [hneg]; push_cast; ring
  have hmj : 2 * ((m + j - 1) / 2) + 1 = m + j := by obtain ⟨k, hk⟩ := hm.add_even hj; omega
  calc ((ε : ℂ) * (sqrtPStar p * (p : ℂ) ^ ((m + j - 1) / 2))) ^ 2
      = (ε : ℂ) ^ 2 * (sqrtPStar p ^ 2 * ((p : ℂ) ^ ((m + j - 1) / 2)) ^ 2) := by ring
    _ = 1 * (-(p : ℂ) * (p : ℂ) ^ (2 * ((m + j - 1) / 2))) := by
          rw [hε2, hsq, ← pow_mul, mul_comm ((m + j - 1) / 2) 2]
    _ = -((p : ℂ) ^ (2 * ((m + j - 1) / 2) + 1)) := by rw [one_mul, neg_mul, ← pow_succ']
    _ = -((p : ℂ) ^ (m + j)) := by rw [hmj]

/-- Sign negation of `expSumTripleVal` for even `j`. -/
theorem expSumTripleVal_even_neg {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] (j : ℕ) (hj : Even j) :
    expSumTripleVal p F (-1) j = -expSumTripleVal p F 1 j := by
  simp only [expSumTripleVal_def, ite_eq_left_iff.mpr fun h ↦ absurd hj h]
  push_cast
  ring

/-- Explicit power evaluation of `expSumTripleVal` for odd `j` when `|F| = p ^ m`. -/
theorem expSumTripleVal_odd_eq {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] {m : ℕ} (hF : Fintype.card F = p ^ m) (ε : ℤ) {j : ℕ} (hj : Odd j) :
    expSumTripleVal p F ε j = (ε : ℂ) * (p : ℂ) ^ ((m + j) / 2) := by
  rw [expSumTripleVal_def, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hj),
    finrank_zmod_eq hF]

/-- Cardinality partition identity for the nonzero-triple multiplicities `n_j` and `n_{ε, j}`. -/
theorem es002_eq_card {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] {m : ℕ} (hm : Odd m) (hm3 : ¬ 3 ∣ m)
    (hF : Fintype.card F = p ^ m) :
    (2 : ℤ) * ((nExpSumEven p F 0 : ℤ) + (nExpSumEven p F 2 : ℤ) + (nExpSumEven p F 4 : ℤ)) +
        (nExpSum p F (-1) 1 : ℤ) + (nExpSum p F 1 1 : ℤ) +
        (nExpSum p F (-1) 3 : ℤ) + (nExpSum p F 1 3 : ℤ) =
      (p : ℤ) ^ (3 * m) - 1 := by
  classical
  have hpart := erase_zero_eq_biUnion_expSumTriplesSet hp4 hm hm3 hF
  have hdisj := pairwiseDisjoint_expSumTriplesSet hm hF
  have hcard_er : (Finset.univ.erase (0 : Fin 3 → F)).card = p ^ (3 * m) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, hF, ← pow_mul, mul_comm m 3]
  have hnat : (Finset.univ.erase (0 : Fin 3 → F)).card =
      ∑ x ∈ ({1, -1} : Finset ℤ) ×ˢ ({0, 1, 2, 3, 4} : Finset ℕ), nExpSum p F x.1 x.2 := by
    rw [hpart, Finset.card_biUnion hdisj]; rfl
  have hsum : (∑ x ∈ ({1, -1} : Finset ℤ) ×ˢ ({0, 1, 2, 3, 4} : Finset ℕ), nExpSum p F x.1 x.2) =
      2 * (nExpSumEven p F 0 + nExpSumEven p F 2 + nExpSumEven p F 4) +
        nExpSum p F (-1) 1 + nExpSum p F 1 1 + nExpSum p F (-1) 3 + nExpSum p F 1 3 := by
    rw [Finset.sum_product]
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_singleton, Finset.mem_insert,
      OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true,
      show (1 : ℤ) ≠ -1 by decide]
    rw [← nExpSum_one_eq_neg_one hp4 hm hF (by decide : Even 0), ← nExpSumEven_def p F 0,
      ← nExpSum_one_eq_neg_one hp4 hm hF (by decide : Even 2), ← nExpSumEven_def p F 2,
      ← nExpSum_one_eq_neg_one hp4 hm hF (by decide : Even 4), ← nExpSumEven_def p F 4]
    ring
  rw [hcard_er, hsum] at hnat
  have h1le : 1 ≤ p ^ (3 * m) := Nat.one_le_pow _ p (Fact.out : p.Prime).pos
  zify [h1le] at hnat
  exact hnat.symm

/-- First-moment linear relation for `n_{1, 1} - n_{-1, 1}` and `n_{1, 3} - n_{-1, 3}`. -/
theorem es002_eq_first {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] {m : ℕ} (hm : Odd m) (hm3 : ¬ 3 ∣ m)
    (hF : Fintype.card F = p ^ m) :
    (nExpSum p F 1 1 : ℤ) - (nExpSum p F (-1) 1 : ℤ) +
        (p : ℤ) * ((nExpSum p F 1 3 : ℤ) - (nExpSum p F (-1) 3 : ℤ)) =
      (p : ℤ) ^ ((m - 1) / 2) * ((p : ℤ) ^ (2 * m) - 1) := by
  have hm1 := es001_first_moment hF
  have hsum : ∑ α : Fin 3 → F, expSumQuadPoly p F 2 α = (p : ℂ) ^ (3 * m) := by
    rw [sum_fin_three_eq]; simpa only [expSumQuadPoly_two_eq_expSumTuple] using hm1
  have hexp := sum_expSumQuadPoly_pow_eq hp4 hm hm3 hF 1
  simp only [pow_one] at hexp
  rw [hexp,
    sum_signs_js_expand (fun ε j ↦ (nExpSum p F ε j : ℂ) * expSumTripleVal p F ε j)] at hsum
  have hev (j : ℕ) (hj : Even j) :
      (nExpSum p F 1 j : ℂ) * expSumTripleVal p F 1 j +
        (nExpSum p F (-1) j : ℂ) * expSumTripleVal p F (-1) j = 0 := by
    rw [← nExpSum_one_eq_neg_one hp4 hm hF hj, expSumTripleVal_even_neg j hj]; ring
  rw [hev 0 (by decide), hev 2 (by decide), hev 4 (by decide)] at hsum
  have h1p : expSumTripleVal p F 1 1 = (p : ℂ) ^ ((m + 1) / 2) := by
    simpa using expSumTripleVal_odd_eq hF 1 (by decide : Odd 1)
  have h1m : expSumTripleVal p F (-1) 1 = -((p : ℂ) ^ ((m + 1) / 2)) := by
    simpa using expSumTripleVal_odd_eq hF (-1) (by decide : Odd 1)
  have h3p : expSumTripleVal p F 1 3 = (p : ℂ) ^ ((m + 3) / 2) := by
    simpa using expSumTripleVal_odd_eq hF 1 (by decide : Odd 3)
  have h3m : expSumTripleVal p F (-1) 3 = -((p : ℂ) ^ ((m + 3) / 2)) := by
    simpa using expSumTripleVal_odd_eq hF (-1) (by decide : Odd 3)
  rw [h1p, h1m, h3p, h3m] at hsum
  obtain ⟨h, hh⟩ := hm
  have hh_eq : (m - 1) / 2 = h := by omega
  have hm1_eq : (m + 1) / 2 = h + 1 := by omega
  have hm3_eq : (m + 3) / 2 = h + 2 := by omega
  let lhsZ : ℤ := (p : ℤ) ^ m + ((nExpSum p F 1 1 : ℤ) - (nExpSum p F (-1) 1 : ℤ)) *
      (p : ℤ) ^ (h + 1) + ((nExpSum p F 1 3 : ℤ) - (nExpSum p F (-1) 3 : ℤ)) *
      (p : ℤ) ^ (h + 2)
  let rhsZ : ℤ := (p : ℤ) ^ (3 * m)
  have hZ : (lhsZ : ℂ) = (rhsZ : ℂ) := by
    dsimp only [lhsZ, rhsZ]; push_cast; rw [← hm1_eq, ← hm3_eq]; linear_combination hsum
  have hZ' : lhsZ = rhsZ := Int.cast_injective hZ
  dsimp only [lhsZ, rhsZ] at hZ'
  have hfac : (p : ℤ) ^ (h + 1) * ((nExpSum p F 1 1 : ℤ) - (nExpSum p F (-1) 1 : ℤ) +
      (p : ℤ) * ((nExpSum p F 1 3 : ℤ) - (nExpSum p F (-1) 3 : ℤ))) =
      (p : ℤ) ^ (h + 1) * ((p : ℤ) ^ h * ((p : ℤ) ^ (2 * m) - 1)) := by
    have hpow1 : (p : ℤ) ^ (h + 2) = (p : ℤ) ^ (h + 1) * (p : ℤ) := pow_succ _ _
    have hpow2 : (p : ℤ) ^ m = (p : ℤ) ^ (h + 1) * (p : ℤ) ^ h := by
      rw [← pow_add, show h + 1 + h = m by omega]
    have hpow3 : (p : ℤ) ^ (3 * m) = (p : ℤ) ^ (h + 1) * (p : ℤ) ^ h * (p : ℤ) ^ (2 * m) := by
      rw [← pow_add, ← pow_add, show h + 1 + h + 2 * m = 3 * m by omega]
    linear_combination hZ' - hpow2 + hpow3 -
      ((nExpSum p F 1 3 : ℤ) - (nExpSum p F (-1) 3 : ℤ)) * hpow1
  rw [hh_eq]
  exact mul_left_cancel₀
    (pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) hfac

/-- Second-moment linear relation for `n_0`, `n_2`, `n_4`, and `n_{±1, 1}`, `n_{±1, 3}`. -/
theorem es002_eq_second {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] {m : ℕ} (hm : Odd m) (hm3 : ¬ 3 ∣ m)
    (hF : Fintype.card F = p ^ m) :
    -(2 : ℤ) * ((nExpSumEven p F 0 : ℤ) + (p : ℤ) ^ 2 * (nExpSumEven p F 2 : ℤ) +
          (p : ℤ) ^ 4 * (nExpSumEven p F 4 : ℤ)) +
        (p : ℤ) * ((nExpSum p F 1 1 : ℤ) + (nExpSum p F (-1) 1 : ℤ)) +
        (p : ℤ) ^ 3 * ((nExpSum p F 1 3 : ℤ) + (nExpSum p F (-1) 3 : ℤ)) =
      (p : ℤ) ^ m * ((p : ℤ) ^ m - 1) := by
  have hm2 := es001_second_moment hp4 hm hF
  have hsum : ∑ α : Fin 3 → F, expSumQuadPoly p F 2 α ^ 2 = (p : ℂ) ^ (3 * m) := by
    rw [sum_fin_three_eq]; simpa only [expSumQuadPoly_two_eq_expSumTuple] using hm2
  have hexp := sum_expSumQuadPoly_pow_eq hp4 hm hm3 hF 2
  rw [hexp,
    sum_signs_js_expand (fun ε j ↦ (nExpSum p F ε j : ℂ) * expSumTripleVal p F ε j ^ 2)] at hsum
  have hev_term (j : ℕ) (hj : Even j) :
      (nExpSum p F 1 j : ℂ) * expSumTripleVal p F 1 j ^ 2 +
        (nExpSum p F (-1) j : ℂ) * expSumTripleVal p F (-1) j ^ 2 =
      -2 * (nExpSumEven p F j : ℂ) * (p : ℂ) ^ (m + j) := by
    rw [expSumTripleVal_even_sq hp4 hm hF (Or.inl rfl) hj,
      expSumTripleVal_even_sq hp4 hm hF (Or.inr rfl) hj,
      ← nExpSum_one_eq_neg_one hp4 hm hF hj, ← nExpSumEven_def]
    ring
  have hodd_term (j : ℕ) (hj : Odd j) :
      (nExpSum p F 1 j : ℂ) * expSumTripleVal p F 1 j ^ 2 +
        (nExpSum p F (-1) j : ℂ) * expSumTripleVal p F (-1) j ^ 2 =
      ((nExpSum p F 1 j : ℂ) + (nExpSum p F (-1) j : ℂ)) * (p : ℂ) ^ (m + j) := by
    rw [expSumTripleVal_odd_eq hF 1 hj, expSumTripleVal_odd_eq hF (-1) hj]
    have h2 : 2 * ((m + j) / 2) = m + j := by obtain ⟨k, hk⟩ := hm.add_odd hj; omega
    calc (nExpSum p F 1 j : ℂ) * (((1 : ℤ) : ℂ) * (p : ℂ) ^ ((m + j) / 2)) ^ 2 +
          (nExpSum p F (-1) j : ℂ) * (((-1 : ℤ) : ℂ) * (p : ℂ) ^ ((m + j) / 2)) ^ 2
        = ((nExpSum p F 1 j : ℂ) + (nExpSum p F (-1) j : ℂ)) *
            ((p : ℂ) ^ ((m + j) / 2)) ^ 2 := by push_cast; ring
      _ = ((nExpSum p F 1 j : ℂ) + (nExpSum p F (-1) j : ℂ)) * (p : ℂ) ^ (m + j) := by
          rw [← pow_mul, mul_comm ((m + j) / 2) 2, h2]
  rw [hev_term 0 (by decide), hev_term 2 (by decide), hev_term 4 (by decide),
    hodd_term 1 (by decide), hodd_term 3 (by decide)] at hsum
  let lhsZ : ℤ := ((p : ℤ) ^ m) ^ 2 + (-2 * (nExpSumEven p F 0 : ℤ) * (p : ℤ) ^ m -
      2 * (nExpSumEven p F 2 : ℤ) * (p : ℤ) ^ (m + 2) -
      2 * (nExpSumEven p F 4 : ℤ) * (p : ℤ) ^ (m + 4)) +
      ((nExpSum p F 1 1 : ℤ) + (nExpSum p F (-1) 1 : ℤ)) * (p : ℤ) ^ (m + 1) +
      ((nExpSum p F 1 3 : ℤ) + (nExpSum p F (-1) 3 : ℤ)) * (p : ℤ) ^ (m + 3)
  let rhsZ : ℤ := (p : ℤ) ^ (3 * m)
  have hZ : (lhsZ : ℂ) = (rhsZ : ℂ) := by
    dsimp only [lhsZ, rhsZ]; push_cast; linear_combination hsum
  have hZ' : lhsZ = rhsZ := Int.cast_injective hZ
  dsimp only [lhsZ, rhsZ] at hZ'
  have hfac : (p : ℤ) ^ m * (-(2 : ℤ) * ((nExpSumEven p F 0 : ℤ) +
        (p : ℤ) ^ 2 * (nExpSumEven p F 2 : ℤ) + (p : ℤ) ^ 4 * (nExpSumEven p F 4 : ℤ)) +
      (p : ℤ) * ((nExpSum p F 1 1 : ℤ) + (nExpSum p F (-1) 1 : ℤ)) +
      (p : ℤ) ^ 3 * ((nExpSum p F 1 3 : ℤ) + (nExpSum p F (-1) 3 : ℤ))) =
      (p : ℤ) ^ m * ((p : ℤ) ^ m * ((p : ℤ) ^ m - 1)) := by
    have hp_m2 : (p : ℤ) ^ (m + 2) = (p : ℤ) ^ m * (p : ℤ) ^ 2 := pow_add _ _ _
    have hp_m4 : (p : ℤ) ^ (m + 4) = (p : ℤ) ^ m * (p : ℤ) ^ 4 := pow_add _ _ _
    have hp_m1 : (p : ℤ) ^ (m + 1) = (p : ℤ) ^ m * (p : ℤ) := pow_succ _ _
    have hp_m3 : (p : ℤ) ^ (m + 3) = (p : ℤ) ^ m * (p : ℤ) ^ 3 := pow_add _ _ _
    have hp_3m : (p : ℤ) ^ (3 * m) = (p : ℤ) ^ m * ((p : ℤ) ^ m * (p : ℤ) ^ m) := by
      rw [← pow_add, ← pow_add, show m + (m + m) = 3 * m by omega]
    linear_combination hZ' - 2 * (nExpSumEven p F 2 : ℤ) * hp_m2 -
      2 * (nExpSumEven p F 4 : ℤ) * hp_m4 +
      ((nExpSum p F 1 1 : ℤ) + (nExpSum p F (-1) 1 : ℤ)) * hp_m1 +
      ((nExpSum p F 1 3 : ℤ) + (nExpSum p F (-1) 3 : ℤ)) * hp_m3 + hp_3m
  exact mul_left_cancel₀
    (pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) hfac

/-- Third-moment linear relation for `n_{1, 1} - n_{-1, 1}` and `n_{1, 3} - n_{-1, 3}`. -/
theorem es002_eq_third {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] {m : ℕ} (hm : Odd m) (hm3 : ¬ 3 ∣ m)
    (hF : Fintype.card F = p ^ m) :
    (nExpSum p F 1 1 : ℤ) - (nExpSum p F (-1) 1 : ℤ) +
        (p : ℤ) ^ 3 * ((nExpSum p F 1 3 : ℤ) - (nExpSum p F (-1) 3 : ℤ)) =
      ((p : ℤ) + 1) * (p : ℤ) ^ (3 * ((m - 1) / 2)) * ((p : ℤ) ^ m - 1) := by
  have hm3' := es001_third_moment hp4 hm hm3 hF
  have hsum : ∑ α : Fin 3 → F, expSumQuadPoly p F 2 α ^ 3 =
      (((p + 1) * (p ^ m - 1) + 1 : ℕ) : ℂ) * (p : ℂ) ^ (3 * m) := by
    rw [sum_fin_three_eq]; simpa only [expSumQuadPoly_two_eq_expSumTuple] using hm3'
  have hexp := sum_expSumQuadPoly_pow_eq hp4 hm hm3 hF 3
  rw [hexp,
    sum_signs_js_expand (fun ε j ↦ (nExpSum p F ε j : ℂ) * expSumTripleVal p F ε j ^ 3)] at hsum
  have hev (j : ℕ) (hj : Even j) :
      (nExpSum p F 1 j : ℂ) * expSumTripleVal p F 1 j ^ 3 +
        (nExpSum p F (-1) j : ℂ) * expSumTripleVal p F (-1) j ^ 3 = 0 := by
    rw [← nExpSum_one_eq_neg_one hp4 hm hF hj, expSumTripleVal_even_neg j hj]; ring
  rw [hev 0 (by decide), hev 2 (by decide), hev 4 (by decide)] at hsum
  have h1p : expSumTripleVal p F 1 1 = (p : ℂ) ^ ((m + 1) / 2) := by
    simpa using expSumTripleVal_odd_eq hF 1 (by decide : Odd 1)
  have h1m : expSumTripleVal p F (-1) 1 = -((p : ℂ) ^ ((m + 1) / 2)) := by
    simpa using expSumTripleVal_odd_eq hF (-1) (by decide : Odd 1)
  have h3p : expSumTripleVal p F 1 3 = (p : ℂ) ^ ((m + 3) / 2) := by
    simpa using expSumTripleVal_odd_eq hF 1 (by decide : Odd 3)
  have h3m : expSumTripleVal p F (-1) 3 = -((p : ℂ) ^ ((m + 3) / 2)) := by
    simpa using expSumTripleVal_odd_eq hF (-1) (by decide : Odd 3)
  rw [h1p, h1m, h3p, h3m] at hsum
  obtain ⟨h, hh⟩ := hm
  have hh_eq : (m - 1) / 2 = h := by omega
  have hm1_eq : (m + 1) / 2 = h + 1 := by omega
  have hm3_eq : (m + 3) / 2 = h + 2 := by omega
  have h1pm : 1 ≤ p ^ m := Nat.one_le_pow m p (Fact.out : p.Prime).pos
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_sub h1pm] at hsum
  let lhsZ : ℤ := ((p : ℤ) ^ m) ^ 3 + ((nExpSum p F 1 1 : ℤ) - (nExpSum p F (-1) 1 : ℤ)) *
      (p : ℤ) ^ (3 * (h + 1)) + ((nExpSum p F 1 3 : ℤ) - (nExpSum p F (-1) 3 : ℤ)) *
      (p : ℤ) ^ (3 * (h + 2))
  let rhsZ : ℤ := (((p : ℤ) + 1) * ((p : ℤ) ^ m - 1) + 1) * (p : ℤ) ^ (3 * m)
  have hZ : (lhsZ : ℂ) = (rhsZ : ℂ) := by
    dsimp only [lhsZ, rhsZ]; push_cast
    rw [← hm1_eq, ← hm3_eq]
    have hp3_1 : ((p : ℂ) ^ ((m + 1) / 2)) ^ 3 = (p : ℂ) ^ (3 * ((m + 1) / 2)) := by
      rw [← pow_mul, mul_comm _ 3]
    have hp3_3 : ((p : ℂ) ^ ((m + 3) / 2)) ^ 3 = (p : ℂ) ^ (3 * ((m + 3) / 2)) := by
      rw [← pow_mul, mul_comm _ 3]
    rw [← hp3_1, ← hp3_3]; linear_combination hsum
  have hZ' : lhsZ = rhsZ := Int.cast_injective hZ
  dsimp only [lhsZ, rhsZ] at hZ'
  have hfac : (p : ℤ) ^ (3 * h + 3) * ((nExpSum p F 1 1 : ℤ) - (nExpSum p F (-1) 1 : ℤ) +
      (p : ℤ) ^ 3 * ((nExpSum p F 1 3 : ℤ) - (nExpSum p F (-1) 3 : ℤ))) =
      (p : ℤ) ^ (3 * h + 3) * (((p : ℤ) + 1) * (p : ℤ) ^ (3 * h) * ((p : ℤ) ^ m - 1)) := by
    have hpow1 : (p : ℤ) ^ (3 * (h + 1)) = (p : ℤ) ^ (3 * h + 3) := by ring_nf
    have hpow2 : (p : ℤ) ^ (3 * (h + 2)) = (p : ℤ) ^ (3 * h + 3) * (p : ℤ) ^ 3 := by
      rw [← pow_add, show 3 * h + 3 + 3 = 3 * (h + 2) by omega]
    have hpow3 : ((p : ℤ) ^ m) ^ 3 = (p : ℤ) ^ (3 * m) := by rw [← pow_mul, mul_comm m 3]
    have hpow4 : (p : ℤ) ^ (3 * m) = (p : ℤ) ^ (3 * h + 3) * (p : ℤ) ^ (3 * h) := by
      rw [← pow_add, show 3 * h + 3 + 3 * h = 3 * m by omega]
    linear_combination hZ' -
      ((nExpSum p F 1 1 : ℤ) - (nExpSum p F (-1) 1 : ℤ)) * hpow1 -
      ((nExpSum p F 1 3 : ℤ) - (nExpSum p F (-1) 3 : ℤ)) * hpow2 - hpow3 +
      ((p : ℤ) + 1) * ((p : ℤ) ^ m - 1) * hpow4
  rw [hh_eq]
  exact mul_left_cancel₀
    (pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) hfac

/-- Combined four-equation multiplicity system in `ℤ` for all `Odd m` with `¬ 3 ∣ m`. -/
theorem es002 {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod p) F] {m : ℕ} (hm : Odd m) (hm3 : ¬ 3 ∣ m)
    (hF : Fintype.card F = p ^ m) :
    ((2 : ℤ) * ((nExpSumEven p F 0 : ℤ) + (nExpSumEven p F 2 : ℤ) + (nExpSumEven p F 4 : ℤ)) +
        (nExpSum p F (-1) 1 : ℤ) + (nExpSum p F 1 1 : ℤ) +
        (nExpSum p F (-1) 3 : ℤ) + (nExpSum p F 1 3 : ℤ) = (p : ℤ) ^ (3 * m) - 1) ∧
      ((nExpSum p F 1 1 : ℤ) - (nExpSum p F (-1) 1 : ℤ) +
          (p : ℤ) * ((nExpSum p F 1 3 : ℤ) - (nExpSum p F (-1) 3 : ℤ)) =
        (p : ℤ) ^ ((m - 1) / 2) * ((p : ℤ) ^ (2 * m) - 1)) ∧
      (-(2 : ℤ) * ((nExpSumEven p F 0 : ℤ) + (p : ℤ) ^ 2 * (nExpSumEven p F 2 : ℤ) +
            (p : ℤ) ^ 4 * (nExpSumEven p F 4 : ℤ)) +
          (p : ℤ) * ((nExpSum p F 1 1 : ℤ) + (nExpSum p F (-1) 1 : ℤ)) +
          (p : ℤ) ^ 3 * ((nExpSum p F 1 3 : ℤ) + (nExpSum p F (-1) 3 : ℤ)) =
        (p : ℤ) ^ m * ((p : ℤ) ^ m - 1)) ∧
      ((nExpSum p F 1 1 : ℤ) - (nExpSum p F (-1) 1 : ℤ) +
          (p : ℤ) ^ 3 * ((nExpSum p F 1 3 : ℤ) - (nExpSum p F (-1) 3 : ℤ)) =
        ((p : ℤ) + 1) * (p : ℤ) ^ (3 * ((m - 1) / 2)) * ((p : ℤ) ^ m - 1)) :=
  ⟨es002_eq_card hp4 hm hm3 hF, es002_eq_first hp4 hm hm3 hF,
    es002_eq_second hp4 hm hm3 hF, es002_eq_third hp4 hm hm3 hF⟩

end ValueSetsAndES002

end Papers.arxiv_1302_0394
