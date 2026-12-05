module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. A. Rather, Suhail Gulzar, "On annulus
   containing all the zeros of a polynomial", arXiv:1312.0135v1, https://arxiv.org/abs/1312.0135.
   Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1312_0135.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binomial Identity for Bi-Periodic Generalized Fibonacci Numbers

This module proves Lemma 2.1 (Equation (2.1) of `arXiv:1312.0135v1`), the binomial identity for
`PaperLib.LinearRecurrence.biPeriodicFib`, together with the two normalized unit-weight sum
corollaries used in the proof of the Rather--Gulzar polynomial zero-location theorem (Theorem 1.1).
All results are proved under standard Lean axioms.

## Main declarations

* `biPeriodicFib_binomial_identity`: binomial identity expressing
  `PaperLib.LinearRecurrence.biPeriodicFib a b c (4 * n)` as a weighted sum over
  `k ∈ Finset.Icc 1 n`.
* `biPeriodicFib_weight_sum_eq_one`: normalized unit-sum form of the binomial identity for `1 ≤ n`.
* `biPeriodicFib_abc_weight_sum_eq_one`: factored `(a * b * c + c ^ 2)` unit-sum form matching
  `annulusUpper`.
-/

public section

namespace Papers.arxiv_1312_0135

open LinearRecurrence

/-- Binomial identity for generalized bi-periodic Fibonacci numbers (Lemma 2.1): for positive
parameters `a, b, c : ℝ` and any `n : ℕ`, the weighted binomial sum over `1 ≤ k ≤ n` equals
`PaperLib.LinearRecurrence.biPeriodicFib a b c (4 * n)`. -/
theorem biPeriodicFib_binomial_identity {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n,
      (a * b + c) ^ (n - k) * (a * b + 2 * c) ^ k * a ^ xi k * (a * b) ^ (k / 2) *
        c ^ (n - k) * biPeriodicFib a b c k * (n.choose k : ℝ) =
      biPeriodicFib a b c (4 * n) := by
  set α : ℝ := LinearRecurrence.horadamRootPlus (a * b) (a * b * c)
  set β : ℝ := LinearRecurrence.horadamRootMinus (a * b) (a * b * c)
  have hΔ : 0 < (a * b) ^ 2 + 4 * (a * b * c) := by positivity
  have hsum : α + β = a * b := LinearRecurrence.horadamRootPlus_add_horadamRootMinus _ _
  have hprod : α * β = -(a * b * c) :=
    LinearRecurrence.horadamRootPlus_mul_horadamRootMinus hΔ.le
  have hab2n : (a * b) ^ (2 * n) ≠ 0 := by positivity
  have habc : a * b * c = -(α * β) := by linarith
  have hquad : (a * b) ^ 2 + a * b * c = α ^ 2 + α * β + β ^ 2 := by
    rw [habc, ← hsum]
    ring
  have hcub : (a * b) ^ 3 + 2 * (a * b) ^ 2 * c = α ^ 3 + α ^ 2 * β + α * β ^ 2 + β ^ 3 := by
    calc
      (a * b) ^ 3 + 2 * (a * b) ^ 2 * c = (a * b) ^ 3 + 2 * (a * b) * (a * b * c) := by ring
      _ = (α + β) ^ 3 + 2 * (α + β) * (-(α * β)) := by rw [hsum, habc]
      _ = α ^ 3 + α ^ 2 * β + α * β ^ 2 + β ^ 3 := by ring
  have hfib : ∀ k : ℕ,
      a ^ xi k * (a * b) ^ (k / 2) * biPeriodicFib a b c k =
        a * ((α ^ k - β ^ k) / (α - β)) := by
    intro k
    rw [biPeriodicFib_eq_binet ha hb hc k, xi_eq_mod]
    have hden : (a * b) ^ (k / 2) ≠ 0 := by positivity
    have hexp : k % 2 + (1 - k % 2) = 1 := by omega
    calc
      a ^ (k % 2) * (a * b) ^ (k / 2) *
          ((a ^ (1 - k % 2) / (a * b) ^ (k / 2)) * ((α ^ k - β ^ k) / (α - β)))
        = (a ^ (k % 2) * a ^ (1 - k % 2)) * ((a * b) ^ (k / 2) / (a * b) ^ (k / 2)) *
            ((α ^ k - β ^ k) / (α - β)) := by ring
      _ = a ^ (k % 2 + (1 - k % 2)) * 1 * ((α ^ k - β ^ k) / (α - β)) := by
            rw [← pow_add, div_self hden]
      _ = a * ((α ^ k - β ^ k) / (α - β)) := by rw [hexp, pow_one, mul_one]
  have hrhs : (a * b) ^ (2 * n) * biPeriodicFib a b c (4 * n) =
      a * ((α ^ (4 * n) - β ^ (4 * n)) / (α - β)) := by
    have h4n := hfib (4 * n)
    have hxi4 : xi (4 * n) = 0 := by rw [xi_eq_mod]; omega
    have hdiv4 : (4 * n) / 2 = 2 * n := by omega
    rwa [hxi4, pow_zero, one_mul, hdiv4] at h4n
  set S : ℝ := α ^ 3 + α ^ 2 * β + α * β ^ 2 + β ^ 3
  set P : ℝ := α ^ 2 * β + α * β ^ 2 + β ^ 3
  set Q : ℝ := α ^ 3 + α ^ 2 * β + α * β ^ 2
  let g : ℕ → ℝ := fun k ↦
    (a / (α - β)) *
      (α ^ n * (S ^ k * (-P) ^ (n - k) * (n.choose k : ℝ)) -
        β ^ n * (S ^ k * (-Q) ^ (n - k) * (n.choose k : ℝ)))
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      (a * b) ^ (2 * n) *
        ((a * b + c) ^ (n - k) * (a * b + 2 * c) ^ k * a ^ xi k * (a * b) ^ (k / 2) *
          c ^ (n - k) * biPeriodicFib a b c k * (n.choose k : ℝ)) =
        g k := by
    intro k hk
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have h2n : 2 * n = (n - k) + (n - k) + 2 * k := by omega
    have hp1 : (a * b) ^ (n - k) * c ^ (n - k) = (a * b * c) ^ (n - k) := by rw [← mul_pow]
    have hp2 : (a * b) ^ (n - k) * (a * b + c) ^ (n - k) =
        ((a * b) ^ 2 + a * b * c) ^ (n - k) := by
      rw [← mul_pow]
      congr 1
      ring
    have hp3 : (a * b) ^ (2 * k) * (a * b + 2 * c) ^ k =
        ((a * b) ^ 3 + 2 * (a * b) ^ 2 * c) ^ k := by
      rw [pow_mul, ← mul_pow]
      congr 1
      ring
    have hpow_a : α ^ k * (-(α * β * (α ^ 2 + α * β + β ^ 2))) ^ (n - k) =
        α ^ n * (-P) ^ (n - k) := by
      calc
        α ^ k * (-(α * β * (α ^ 2 + α * β + β ^ 2))) ^ (n - k)
          = α ^ k * (α * (-P)) ^ (n - k) := by congr 2; dsimp [P]; ring
        _ = (α ^ k * α ^ (n - k)) * (-P) ^ (n - k) := by rw [mul_pow]; ring
        _ = α ^ n * (-P) ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le hkn]
    have hpow_b : β ^ k * (-(α * β * (α ^ 2 + α * β + β ^ 2))) ^ (n - k) =
        β ^ n * (-Q) ^ (n - k) := by
      calc
        β ^ k * (-(α * β * (α ^ 2 + α * β + β ^ 2))) ^ (n - k)
          = β ^ k * (β * (-Q)) ^ (n - k) := by congr 2; dsimp [Q]; ring
        _ = (β ^ k * β ^ (n - k)) * (-Q) ^ (n - k) := by rw [mul_pow]; ring
        _ = β ^ n * (-Q) ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le hkn]
    calc
      (a * b) ^ (2 * n) *
          ((a * b + c) ^ (n - k) * (a * b + 2 * c) ^ k * a ^ xi k * (a * b) ^ (k / 2) *
            c ^ (n - k) * biPeriodicFib a b c k * (n.choose k : ℝ))
        = ((a * b) ^ (n - k) * c ^ (n - k)) * ((a * b) ^ (n - k) * (a * b + c) ^ (n - k)) *
            ((a * b) ^ (2 * k) * (a * b + 2 * c) ^ k) *
            (a ^ xi k * (a * b) ^ (k / 2) * biPeriodicFib a b c k) *
            (n.choose k : ℝ) := by
              rw [h2n, pow_add, pow_add]
              ring
      _ = (a * b * c) ^ (n - k) * ((a * b) ^ 2 + a * b * c) ^ (n - k) *
            ((a * b) ^ 3 + 2 * (a * b) ^ 2 * c) ^ k *
            (a * ((α ^ k - β ^ k) / (α - β))) * (n.choose k : ℝ) := by
              rw [hp1, hp2, hp3, hfib k]
      _ = (-(α * β)) ^ (n - k) * (α ^ 2 + α * β + β ^ 2) ^ (n - k) * S ^ k *
            (a * ((α ^ k - β ^ k) / (α - β))) * (n.choose k : ℝ) := by
              rw [hquad, hcub, habc]
      _ = (a / (α - β)) *
            ((α ^ k * (-(α * β * (α ^ 2 + α * β + β ^ 2))) ^ (n - k) -
              β ^ k * (-(α * β * (α ^ 2 + α * β + β ^ 2))) ^ (n - k)) *
              S ^ k * (n.choose k : ℝ)) := by
              rw [← mul_pow]
              ring
      _ = g k := by
              rw [hpow_a, hpow_b]
              dsimp [g]
              ring
  have hg0 : g 0 = 0 := by
    have hPQ : α * (-P) = β * (-Q) := by dsimp [P, Q]; ring
    dsimp [g]
    simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one]
    rw [← mul_pow, ← mul_pow, hPQ, sub_self, mul_zero]
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hsum_eq : ∑ k ∈ Finset.Icc 1 n, g k = ∑ k ∈ Finset.range (n + 1), g k := by
    rw [hrange, Finset.sum_insert (by simp), hg0, zero_add]
  have hS_P : S + (-P) = α ^ 3 := by dsimp [S, P]; ring
  have hS_Q : S + (-Q) = β ^ 3 := by dsimp [S, Q]; ring
  have hsum_eval : ∑ k ∈ Finset.range (n + 1), g k =
      a * ((α ^ (4 * n) - β ^ (4 * n)) / (α - β)) := by
    have hg_split : ∀ k : ℕ, g k =
        (a / (α - β)) * α ^ n * (S ^ k * (-P) ^ (n - k) * (n.choose k : ℝ)) -
          (a / (α - β)) * β ^ n * (S ^ k * (-Q) ^ (n - k) * (n.choose k : ℝ)) := by
      intro k
      dsimp [g]
      ring
    simp_rw [hg_split, Finset.sum_sub_distrib, ← Finset.mul_sum, ← add_pow, hS_P, hS_Q]
    have hα4 : α ^ n * (α ^ 3) ^ n = α ^ (4 * n) := by
      rw [← pow_mul, ← pow_add, show n + 3 * n = 4 * n by ring]
    have hβ4 : β ^ n * (β ^ 3) ^ n = β ^ (4 * n) := by
      rw [← pow_mul, ← pow_add, show n + 3 * n = 4 * n by ring]
    calc
      (a / (α - β)) * α ^ n * (α ^ 3) ^ n - (a / (α - β)) * β ^ n * (β ^ 3) ^ n
        = (a / (α - β)) * (α ^ n * (α ^ 3) ^ n - β ^ n * (β ^ 3) ^ n) := by ring
      _ = (a / (α - β)) * (α ^ (4 * n) - β ^ (4 * n)) := by rw [hα4, hβ4]
      _ = a * ((α ^ (4 * n) - β ^ (4 * n)) / (α - β)) := by ring
  apply mul_left_cancel₀ hab2n
  rw [Finset.mul_sum, Finset.sum_congr rfl hterm, hsum_eq, hsum_eval, hrhs]

/-- Normalized unit-sum form of the generalized bi-periodic Fibonacci binomial identity for
`1 ≤ n`. -/
theorem biPeriodicFib_weight_sum_eq_one {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n,
      ((a * b + c) ^ n * (a * b + 2 * c) ^ k * a ^ xi k * (a * b) ^ (k / 2) * c ^ n *
        biPeriodicFib a b c k * (n.choose k : ℝ)) /
      ((a * b + c) ^ k * c ^ k * biPeriodicFib a b c (4 * n))) = 1 := by
  have hfib4 : 0 < biPeriodicFib a b c (4 * n) :=
    biPeriodicFib_pos ha hb hc.le (by omega)
  have habc_pos : 0 < a * b + c := by positivity
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      ((a * b + c) ^ n * (a * b + 2 * c) ^ k * a ^ xi k * (a * b) ^ (k / 2) * c ^ n *
        biPeriodicFib a b c k * (n.choose k : ℝ)) /
      ((a * b + c) ^ k * c ^ k * biPeriodicFib a b c (4 * n)) =
      ((a * b + c) ^ (n - k) * (a * b + 2 * c) ^ k * a ^ xi k * (a * b) ^ (k / 2) *
        c ^ (n - k) * biPeriodicFib a b c k * (n.choose k : ℝ)) *
      (biPeriodicFib a b c (4 * n))⁻¹ := by
    intro k hk
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hpow1 : (a * b + c) ^ n = (a * b + c) ^ (n - k) * (a * b + c) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkn]
    have hpow2 : c ^ n = c ^ (n - k) * c ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkn]
    rw [hpow1, hpow2]
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul,
    biPeriodicFib_binomial_identity ha hb hc n, mul_inv_cancel₀ hfib4.ne']

/-- Factored unit-sum form of the generalized bi-periodic Fibonacci binomial identity matching
`annulusUpper` for `1 ≤ n`. -/
theorem biPeriodicFib_abc_weight_sum_eq_one {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n,
      ((a * b + 2 * c) / (a * b * c + c ^ 2)) ^ k *
        ((a * b * c + c ^ 2) ^ n * a ^ xi k * (a * b) ^ (k / 2) *
          biPeriodicFib a b c k * (n.choose k : ℝ)) /
        biPeriodicFib a b c (4 * n)) = 1 := by
  have hfib4 : 0 < biPeriodicFib a b c (4 * n) :=
    biPeriodicFib_pos ha hb hc.le (by omega)
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      ((a * b + 2 * c) / (a * b * c + c ^ 2)) ^ k *
        ((a * b * c + c ^ 2) ^ n * a ^ xi k * (a * b) ^ (k / 2) *
          biPeriodicFib a b c k * (n.choose k : ℝ)) /
        biPeriodicFib a b c (4 * n) =
      ((a * b + c) ^ n * (a * b + 2 * c) ^ k * a ^ xi k * (a * b) ^ (k / 2) * c ^ n *
        biPeriodicFib a b c k * (n.choose k : ℝ)) /
      ((a * b + c) ^ k * c ^ k * biPeriodicFib a b c (4 * n)) := by
    intro k _
    have hfac : a * b * c + c ^ 2 = (a * b + c) * c := by ring
    rw [hfac, div_pow, mul_pow, mul_pow]
    field_simp
  rw [Finset.sum_congr rfl hterm]
  exact biPeriodicFib_weight_sum_eq_one ha hb hc hn

end Papers.arxiv_1312_0135
