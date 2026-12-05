module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. A. Rather, Suhail Gulzar, "On annulus
   containing all the zeros of a polynomial", arXiv:1312.0135v1, https://arxiv.org/abs/1312.0135.
   Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.Polynomial.CauchyRootRadius
public import Papers.arxiv_1312_0135.BinomialIdentity

import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Bi-Periodic Fibonacci Annulus Bounds for Polynomial Zeros

This module formalizes the Rather--Gulzar generalized bi-periodic Fibonacci annulus containing all
complex zeros of a nonconstant polynomial (`arXiv:1312.0135v1`), its specializations to the
Fibonacci annulus of Díaz-Barrero and the `t`-Fibonacci annulus of Bidkham et al., Cauchy's
comparison-polynomial root disk theorem (under the clarified nonzero lower-coefficient assumption),
and a non-degenerate quadratic witness. All results are proved under standard Lean axioms.

## Main declarations

* `theorem_1_1_upper`, `theorem_1_1_lower`, `theorem_1_1`: generalized bi-periodic Fibonacci upper,
  lower, and combined annulus bounds on all complex roots of a nonconstant polynomial
  (Theorem 1.1).
* `diazBarrero_annulus`: classical Fibonacci annulus specialization (Theorem B).
* `bidkham_annulus`: `t`-Fibonacci annulus specialization (Theorem C).
* `remark_1_2_specializations`: parameter-specialization identities for `(1, 1, 1)` and
  `(t, t, 1)` (Remark 1.2).
* `cauchy_root_disk`, `cauchy_root_disk_cauchyRootRadius`: Cauchy comparison-polynomial root disk
  bound and root-radius characterization for monic nonconstant polynomials (Theorem A).
* `theorem_1_1_witness`: explicit non-degenerate quadratic witness certifying positivity and
  nonemptiness of the generalized annulus.

## Source correspondence

`main.tex` (`arXiv:1312.0135v1`):
* Theorem A (`main.tex:42-45`): `cauchy_root_disk`, `cauchy_root_disk_cauchyRootRadius` (with
  the clarified nonzero lower-coefficient hypothesis; see `Errata.lean` for the monomial
  counterexample).
* Theorem B (`main.tex:49-53`): `diazBarrero_annulus`.
* Theorem C (`main.tex:57-62`): `bidkham_annulus`.
* Theorem 1.1 (`main.tex:76-80`): `theorem_1_1_upper`, `theorem_1_1_lower`, `theorem_1_1`.
* Remark 1.2 (`main.tex:82-84`): `remark_1_2_specializations`.
-/

public section

namespace Papers.arxiv_1312_0135

open scoped Polynomial
open LinearRecurrence
open Polynomial (cauchyComparisonPoly cauchyRootRadius cauchyComparisonPoly_eval_monic
  existsUnique_pos_isRoot_cauchyComparisonPoly cauchyRootRadius_eq_of_isRoot
  cauchyComparisonPoly_eval_pos_of_lt)

/-! ### Generalized Bi-Periodic Fibonacci Annulus Bounds -/

private lemma eval_eq_leading_add_Icc (P : ℂ[X]) (z : ℂ) :
    P.eval z = P.leadingCoeff * z ^ P.natDegree +
      ∑ k ∈ Finset.Icc 1 P.natDegree, P.coeff (P.natDegree - k) * z ^ (P.natDegree - k) := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree, add_comm]
  congr 1
  refine Finset.sum_bij (fun j _ ↦ P.natDegree - j) ?_ ?_ ?_ ?_
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j₁ hj₁ j₂ hj₂ heq
    have h₁ := Finset.mem_range.mp hj₁
    have h₂ := Finset.mem_range.mp hj₂
    omega
  · intro k hk
    have hk' := Finset.mem_Icc.mp hk
    refine ⟨P.natDegree - k, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [Nat.sub_sub_self hj'.le]

private lemma term_div_annulusUpper_pow_le {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {P : ℂ[X]} (hr₂ : 0 < annulusUpper a b c P)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 P.natDegree) :
    (‖P.coeff (P.natDegree - k)‖ / ‖P.leadingCoeff‖) / annulusUpper a b c P ^ k ≤
      ((a * b + 2 * c) / (a * b * c + c ^ 2)) ^ k *
        ((a * b * c + c ^ 2) ^ P.natDegree * a ^ xi k * (a * b) ^ (k / 2) *
          biPeriodicFib a b c k * (P.natDegree.choose k : ℝ)) /
        biPeriodicFib a b c (4 * P.natDegree) := by
  have hk' := Finset.mem_Icc.mp hk
  have hterm : annulusUpperTerm a b c P k ≤
      ((a * b + 2 * c) / (a * b * c + c ^ 2)) * annulusUpper a b c P :=
    annulusUpperTerm_le_mul_annulusUpper ha hb hc hk'.1 hk'.2
  have hpow_le : annulusUpperTerm a b c P k ^ k ≤
      ((a * b + 2 * c) / (a * b * c + c ^ 2)) ^ k * annulusUpper a b c P ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (annulusUpperTerm_nonneg ha.le hb.le hc.le P k) hterm k
  rw [annulusUpperTerm_pow ha.le hb.le hc.le P hk'.1] at hpow_le
  have hfibk := biPeriodicFib_pos ha hb hc.le hk'.1
  have hfib4 := biPeriodicFib_pos ha hb hc.le (n := 4 * P.natDegree) (by omega)
  have hch : (0 : ℝ) < (P.natDegree.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk'.2)
  have hden : 0 < (a * b * c + c ^ 2) ^ P.natDegree * a ^ xi k * (a * b) ^ (k / 2) *
      biPeriodicFib a b c k * (P.natDegree.choose k : ℝ) := by positivity
  rw [div_le_div_iff₀ (pow_pos hr₂ k) hfib4]
  have hmul := mul_le_mul_of_nonneg_right hpow_le hden.le
  have hmul_eq :
      (biPeriodicFib a b c (4 * P.natDegree) /
        ((a * b * c + c ^ 2) ^ P.natDegree * a ^ xi k * (a * b) ^ (k / 2) *
          biPeriodicFib a b c k * (P.natDegree.choose k : ℝ)) *
        (‖P.coeff (P.natDegree - k)‖ / ‖P.leadingCoeff‖)) *
        ((a * b * c + c ^ 2) ^ P.natDegree * a ^ xi k * (a * b) ^ (k / 2) *
          biPeriodicFib a b c k * (P.natDegree.choose k : ℝ)) =
      (‖P.coeff (P.natDegree - k)‖ / ‖P.leadingCoeff‖) *
        biPeriodicFib a b c (4 * P.natDegree) := by
    field_simp
  rw [hmul_eq] at hmul
  linarith [show (((a * b + 2 * c) / (a * b * c + c ^ 2)) ^ k * annulusUpper a b c P ^ k) *
      ((a * b * c + c ^ 2) ^ P.natDegree * a ^ xi k * (a * b) ^ (k / 2) *
        biPeriodicFib a b c k * (P.natDegree.choose k : ℝ)) =
      ((a * b + 2 * c) / (a * b * c + c ^ 2)) ^ k *
        ((a * b * c + c ^ 2) ^ P.natDegree * a ^ xi k * (a * b) ^ (k / 2) *
          biPeriodicFib a b c k * (P.natDegree.choose k : ℝ)) *
        annulusUpper a b c P ^ k by ring]

/-- Upper modulus bound for every zero of a nonconstant complex polynomial in terms of the
generalized bi-periodic Fibonacci outer radius `annulusUpper a b c P`. -/
theorem theorem_1_1_upper {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {P : ℂ[X]} (hP : 1 ≤ P.natDegree) {z : ℂ} (hz : P.IsRoot z) :
    ‖z‖ ≤ annulusUpper a b c P := by
  have hP0 : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt hP
  have hlead_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hlead_pos : 0 < ‖P.leadingCoeff‖ := norm_pos_iff.mpr hlead_ne
  by_cases hj : ∃ j < P.natDegree, P.coeff j ≠ 0
  · by_contra! hlt
    have hr₂ : 0 < annulusUpper a b c P := annulusUpper_pos ha hb hc hP hj
    have hz_pos : 0 < ‖z‖ := hr₂.trans hlt
    rcases hj with ⟨j₀, hj₀, hcj₀⟩
    set k₀ : ℕ := P.natDegree - j₀
    have hk₀_mem : k₀ ∈ Finset.Icc 1 P.natDegree := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hcoeff_k₀ : P.coeff (P.natDegree - k₀) ≠ 0 := by
      rwa [show P.natDegree - k₀ = j₀ by omega]
    have hnum_k₀ : 0 < ‖P.coeff (P.natDegree - k₀)‖ / ‖P.leadingCoeff‖ :=
      div_pos (norm_pos_iff.mpr hcoeff_k₀) hlead_pos
    have hterm_le : ∀ k ∈ Finset.Icc 1 P.natDegree,
        (‖P.coeff (P.natDegree - k)‖ / ‖P.leadingCoeff‖) / ‖z‖ ^ k ≤
          ((a * b + 2 * c) / (a * b * c + c ^ 2)) ^ k *
            ((a * b * c + c ^ 2) ^ P.natDegree * a ^ xi k * (a * b) ^ (k / 2) *
              biPeriodicFib a b c k * (P.natDegree.choose k : ℝ)) /
            biPeriodicFib a b c (4 * P.natDegree) := by
      intro k hk
      have hk' := Finset.mem_Icc.mp hk
      have hpow_le : annulusUpper a b c P ^ k ≤ ‖z‖ ^ k :=
        (pow_lt_pow_left₀ hlt hr₂.le (by omega)).le
      exact (div_le_div_of_nonneg_left (by positivity) (pow_pos hr₂ k) hpow_le).trans
        (term_div_annulusUpper_pow_le ha hb hc hr₂ hk)
    have hstrict_k₀ :
        (‖P.coeff (P.natDegree - k₀)‖ / ‖P.leadingCoeff‖) / ‖z‖ ^ k₀ <
          ((a * b + 2 * c) / (a * b * c + c ^ 2)) ^ k₀ *
            ((a * b * c + c ^ 2) ^ P.natDegree * a ^ xi k₀ * (a * b) ^ (k₀ / 2) *
              biPeriodicFib a b c k₀ * (P.natDegree.choose k₀ : ℝ)) /
            biPeriodicFib a b c (4 * P.natDegree) := by
      have hpow_lt : annulusUpper a b c P ^ k₀ < ‖z‖ ^ k₀ :=
        pow_lt_pow_left₀ hlt hr₂.le (by omega)
      exact (div_lt_div_of_pos_left hnum_k₀ (pow_pos hr₂ k₀) hpow_lt).trans_le
        (term_div_annulusUpper_pow_le ha hb hc hr₂ hk₀_mem)
    have hsum_lt :
        ∑ k ∈ Finset.Icc 1 P.natDegree,
          (‖P.coeff (P.natDegree - k)‖ / ‖P.leadingCoeff‖) / ‖z‖ ^ k < 1 := by
      calc
        ∑ k ∈ Finset.Icc 1 P.natDegree,
            (‖P.coeff (P.natDegree - k)‖ / ‖P.leadingCoeff‖) / ‖z‖ ^ k
          < ∑ k ∈ Finset.Icc 1 P.natDegree,
              ((a * b + 2 * c) / (a * b * c + c ^ 2)) ^ k *
                ((a * b * c + c ^ 2) ^ P.natDegree * a ^ xi k * (a * b) ^ (k / 2) *
                  biPeriodicFib a b c k * (P.natDegree.choose k : ℝ)) /
                biPeriodicFib a b c (4 * P.natDegree) :=
            Finset.sum_lt_sum hterm_le ⟨k₀, hk₀_mem, hstrict_k₀⟩
        _ = 1 := biPeriodicFib_abc_weight_sum_eq_one ha hb hc hP
    set R : ℂ :=
      ∑ k ∈ Finset.Icc 1 P.natDegree, P.coeff (P.natDegree - k) * z ^ (P.natDegree - k)
    have hR_le :
        ‖R‖ ≤ (‖P.leadingCoeff‖ * ‖z‖ ^ P.natDegree) *
          ∑ k ∈ Finset.Icc 1 P.natDegree,
            (‖P.coeff (P.natDegree - k)‖ / ‖P.leadingCoeff‖) / ‖z‖ ^ k := by
      calc
        ‖R‖ ≤ ∑ k ∈ Finset.Icc 1 P.natDegree,
              ‖P.coeff (P.natDegree - k) * z ^ (P.natDegree - k)‖ :=
            norm_sum_le _ _
        _ = ∑ k ∈ Finset.Icc 1 P.natDegree,
              (‖P.leadingCoeff‖ * ‖z‖ ^ P.natDegree) *
                ((‖P.coeff (P.natDegree - k)‖ / ‖P.leadingCoeff‖) / ‖z‖ ^ k) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk' := Finset.mem_Icc.mp hk
            have hpow : ‖z‖ ^ P.natDegree = ‖z‖ ^ (P.natDegree - k) * ‖z‖ ^ k := by
              rw [← pow_add, Nat.sub_add_cancel hk'.2]
            rw [norm_mul, norm_pow, hpow]
            field_simp
        _ = (‖P.leadingCoeff‖ * ‖z‖ ^ P.natDegree) *
              ∑ k ∈ Finset.Icc 1 P.natDegree,
                (‖P.coeff (P.natDegree - k)‖ / ‖P.leadingCoeff‖) / ‖z‖ ^ k := by
            rw [← Finset.mul_sum]
    have hlead_z_pos : 0 < ‖P.leadingCoeff‖ * ‖z‖ ^ P.natDegree := by positivity
    have hR_lt : ‖R‖ < ‖P.leadingCoeff‖ * ‖z‖ ^ P.natDegree :=
      hR_le.trans_lt (by simpa using mul_lt_mul_of_pos_left hsum_lt hlead_z_pos)
    have htri : ‖P.leadingCoeff‖ * ‖z‖ ^ P.natDegree - ‖R‖ ≤ ‖P.eval z‖ := by
      have h1 : ‖P.leadingCoeff * z ^ P.natDegree‖ ≤ ‖P.eval z‖ + ‖R‖ := by
        have heq : P.leadingCoeff * z ^ P.natDegree = P.eval z + (-R) := by
          rw [eval_eq_leading_add_Icc P z]; ring
        calc
          ‖P.leadingCoeff * z ^ P.natDegree‖ = ‖P.eval z + (-R)‖ := by rw [heq]
          _ ≤ ‖P.eval z‖ + ‖-R‖ := norm_add_le _ _
          _ = ‖P.eval z‖ + ‖R‖ := by rw [norm_neg]
      rw [norm_mul, norm_pow] at h1
      linarith
    rw [hz.eq_zero, norm_zero] at htri
    linarith
  · push Not at hj
    have heval : P.eval z = P.leadingCoeff * z ^ P.natDegree := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree]
      have hsum0 : ∑ j ∈ Finset.range P.natDegree, P.coeff j * z ^ j = 0 :=
        Finset.sum_eq_zero fun j hjn ↦ by rw [hj j (Finset.mem_range.mp hjn), zero_mul]
      rw [hsum0, zero_add]
    rw [hz.eq_zero] at heval
    have hpow0 : z ^ P.natDegree = 0 :=
      (mul_eq_zero.mp heval.symm).resolve_left hlead_ne
    have hz0 : z = 0 := (pow_eq_zero_iff (by omega)).mp hpow0
    rw [hz0, norm_zero]
    exact annulusUpper_nonneg ha.le hb.le hc.le P

/-- Lower modulus bound for every zero of a nonconstant complex polynomial in terms of the
generalized bi-periodic Fibonacci inner radius `annulusLower u v w P`. -/
theorem theorem_1_1_lower {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    {P : ℂ[X]} (hP : 1 ≤ P.natDegree) {z : ℂ} (hz : P.IsRoot z) :
    annulusLower u v w P ≤ ‖z‖ := by
  by_cases h0 : P.coeff 0 = 0
  · rw [annulusLower_coeff_zero u v w h0]
    exact norm_nonneg z
  · have hz0 : z ≠ 0 := by
      intro hzeq
      apply h0
      have hev := hz.eq_zero
      rw [hzeq, ← Polynomial.coeff_zero_eq_eval_zero] at hev
      exact hev
    have hdeg_rev : 1 ≤ P.reverse.natDegree := by
      rw [Polynomial.reverse_natDegree, Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr h0),
        tsub_zero]
      exact hP
    have hz_rev : P.reverse.IsRoot z⁻¹ := by
      let _ : Invertible z := invertibleOfNonzero hz0
      rw [Polynomial.IsRoot, ← Polynomial.eval₂_id, ← invOf_eq_inv z,
        Polynomial.eval₂_reverse_eq_zero_iff]
      exact hz.eq_zero
    have hup := theorem_1_1_upper hu hv hw hdeg_rev hz_rev
    have hup_pos : 0 < annulusUpper u v w P.reverse := annulusUpper_reverse_pos hu hv hw hP h0
    have hzinv_pos : 0 < ‖z⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hz0)
    have hinv_le : (annulusUpper u v w P.reverse)⁻¹ ≤ ‖z‖ := by
      have h1 := (inv_le_inv₀ hup_pos hzinv_pos).mpr hup
      rwa [norm_inv, inv_inv] at h1
    rwa [annulusLower_eq_inv_annulusUpper_reverse hu hv hw hP h0]

/-- Combined annulus containment for all complex zeros of a nonconstant polynomial with positive
bi-periodic Fibonacci parameters `a, b, c` and `u, v, w`. -/
theorem theorem_1_1 {a b c u v w : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) {P : ℂ[X]} (hP : 1 ≤ P.natDegree)
    {z : ℂ} (hz : P.IsRoot z) :
    annulusLower u v w P ≤ ‖z‖ ∧ ‖z‖ ≤ annulusUpper a b c P :=
  ⟨theorem_1_1_lower hu hv hw hP hz, theorem_1_1_upper ha hb hc hP hz⟩

/-! ### Classical Fibonacci and t-Fibonacci Specializations -/

/-- Parameter-specialization identities identifying the generalized bi-periodic Fibonacci annulus
radii at `(1, 1, 1)` with the classical Fibonacci radii and at `(t, t, 1)` with the
`t`-Fibonacci radii. -/
theorem remark_1_2_specializations (P : ℂ[X]) {t : ℝ} (ht : 0 < t) :
    (annulusLower 1 1 1 P = diazBarreroLower P ∧ annulusUpper 1 1 1 P = diazBarreroUpper P) ∧
      (annulusLower t t 1 P = bidkhamLower t P ∧ annulusUpper t t 1 P = bidkhamUpper t P) :=
  ⟨⟨annulusLower_one_one_one P, annulusUpper_one_one_one P⟩,
    ⟨annulusLower_self_one ht P, annulusUpper_self_one ht P⟩⟩

/-- Classical Fibonacci annulus bound for all complex zeros of a nonconstant polynomial. -/
theorem diazBarrero_annulus {P : ℂ[X]} (hP : 1 ≤ P.natDegree) {z : ℂ} (hz : P.IsRoot z) :
    diazBarreroLower P ≤ ‖z‖ ∧ ‖z‖ ≤ diazBarreroUpper P := by
  have h := theorem_1_1 zero_lt_one zero_lt_one zero_lt_one
    zero_lt_one zero_lt_one zero_lt_one hP hz
  rwa [annulusLower_one_one_one, annulusUpper_one_one_one] at h

/-- `t`-Fibonacci annulus bound for all complex zeros of a nonconstant polynomial and any positive
parameter `t`. -/
theorem bidkham_annulus {t : ℝ} (ht : 0 < t) {P : ℂ[X]} (hP : 1 ≤ P.natDegree)
    {z : ℂ} (hz : P.IsRoot z) :
    bidkhamLower t P ≤ ‖z‖ ∧ ‖z‖ ≤ bidkhamUpper t P := by
  have h := theorem_1_1 ht ht zero_lt_one ht ht zero_lt_one hP hz
  rwa [annulusLower_self_one ht, annulusUpper_self_one ht] at h

/-! ### Cauchy's Comparison-Polynomial Root Disk -/

private lemma cauchyComparisonPoly_eval_norm_nonpos_of_monic {P : ℂ[X]} (hM : P.Monic)
    {z : ℂ} (hz : P.IsRoot z) :
    (cauchyComparisonPoly P).eval ‖z‖ ≤ 0 := by
  have heval : P.eval z = 0 := hz.eq_zero
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree,
    hM.leadingCoeff, one_mul] at heval
  have hlead : z ^ P.natDegree = -∑ j ∈ Finset.range P.natDegree, P.coeff j * z ^ j :=
    eq_neg_of_add_eq_zero_right heval
  have hnorm :
      ‖z‖ ^ P.natDegree ≤ ∑ j ∈ Finset.range P.natDegree, ‖P.coeff j‖ * ‖z‖ ^ j := by
    calc
      ‖z‖ ^ P.natDegree = ‖z ^ P.natDegree‖ := (norm_pow z P.natDegree).symm
      _ = ‖∑ j ∈ Finset.range P.natDegree, P.coeff j * z ^ j‖ := by rw [hlead, norm_neg]
      _ ≤ ∑ j ∈ Finset.range P.natDegree, ‖P.coeff j * z ^ j‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.range P.natDegree, ‖P.coeff j‖ * ‖z‖ ^ j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [norm_mul, norm_pow]
  rw [cauchyComparisonPoly_eval_monic hM]
  linarith

/-- Cauchy's comparison-polynomial root disk theorem for a monic nonconstant complex polynomial
having at least one nonzero lower-degree coefficient: `PaperLib.Polynomial.cauchyComparisonPoly P`
admits a unique strictly positive root `r`, and every complex root `z` of `P` satisfies
`‖z‖ ≤ r`. -/
theorem cauchy_root_disk {P : ℂ[X]} (hM : P.Monic) (hdeg : 1 ≤ P.natDegree)
    (hj : ∃ j < P.natDegree, P.coeff j ≠ 0) :
    (∃! r : ℝ, 0 < r ∧ (cauchyComparisonPoly P).IsRoot r) ∧
      ∀ r : ℝ, 0 < r → (cauchyComparisonPoly P).IsRoot r →
        ∀ z : ℂ, P.IsRoot z → ‖z‖ ≤ r := by
  refine ⟨existsUnique_pos_isRoot_cauchyComparisonPoly hdeg hj, ?_⟩
  intro r hr0 hr z hz
  by_contra! hlt
  rw [← cauchyRootRadius_eq_of_isRoot hdeg hr0 hr] at hlt
  linarith [cauchyComparisonPoly_eval_pos_of_lt hdeg hlt,
    cauchyComparisonPoly_eval_norm_nonpos_of_monic hM hz]

/-- Every complex zero `z` of a monic nonconstant complex polynomial `P` satisfies
`‖z‖ ≤ PaperLib.Polynomial.cauchyRootRadius P`. -/
theorem cauchy_root_disk_cauchyRootRadius {P : ℂ[X]} (hM : P.Monic)
    (hdeg : 1 ≤ P.natDegree) {z : ℂ} (hz : P.IsRoot z) :
    ‖z‖ ≤ cauchyRootRadius P := by
  by_contra! hlt
  linarith [cauchyComparisonPoly_eval_pos_of_lt hdeg hlt,
    cauchyComparisonPoly_eval_norm_nonpos_of_monic hM hz]

/-! ### Non-Degenerate Intended-Domain Witness -/

/-- Non-degenerate quadratic witness showing that `P = X ^ 2 + X + 1` has degree at least `1`,
admits a complex root, has strictly positive lower radius `annulusLower (1 / 2) 1 (3 / 8) P`, and
has every root contained in the nonempty annulus between `annulusLower (1 / 2) 1 (3 / 8) P` and
`annulusUpper (1 / 2) 1 (3 / 8) P`. -/
theorem theorem_1_1_witness :
    let P : ℂ[X] := Polynomial.X ^ 2 + Polynomial.X + 1
    1 ≤ P.natDegree ∧ (∃ z : ℂ, P.IsRoot z) ∧
      0 < annulusLower (1 / 2) 1 (3 / 8) P ∧
      annulusLower (1 / 2) 1 (3 / 8) P ≤ annulusUpper (1 / 2) 1 (3 / 8) P ∧
      ∀ z : ℂ, P.IsRoot z →
        annulusLower (1 / 2) 1 (3 / 8) P ≤ ‖z‖ ∧ ‖z‖ ≤ annulusUpper (1 / 2) 1 (3 / 8) P := by
  intro P
  have hdeg : P.natDegree = 2 := by
    simp only [P]
    compute_degree!
  have hP1 : 1 ≤ P.natDegree := by omega
  have h0 : P.coeff 0 ≠ 0 := by simp [P]
  have hlow_pos : 0 < annulusLower (1 / 2) 1 (3 / 8) P :=
    annulusLower_pos (by norm_num) (by norm_num) (by norm_num) hP1 h0
  let z₀ : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩
  have hz₀ : P.IsRoot z₀ := by
    rw [Polynomial.IsRoot]
    simp only [P, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [Complex.ext_iff]
    simp [z₀, sq]
    constructor <;> nlinarith [hsq]
  have hall : ∀ z : ℂ, P.IsRoot z →
      annulusLower (1 / 2) 1 (3 / 8) P ≤ ‖z‖ ∧ ‖z‖ ≤ annulusUpper (1 / 2) 1 (3 / 8) P :=
    fun z hz ↦ theorem_1_1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hP1 hz
  have hz₀_bounds := hall z₀ hz₀
  exact ⟨hP1, ⟨z₀, hz₀⟩, hlow_pos, hz₀_bounds.1.trans hz₀_bounds.2, hall⟩

end Papers.arxiv_1312_0135
