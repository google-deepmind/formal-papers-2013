module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae San Kim, Taekyun Kim, Takao Komatsu,
   "Barnes' multiple Bernoulli and poly-Bernoulli mixed-type polynomials", arXiv:1312.7171 (v1),
   https://arxiv.org/abs/1312.7171. Original paper copyright (c) 2013 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1312_7171.Defs

/-!
# Recurrence Relations for Barnes' Multiple Bernoulli and Poly-Bernoulli Mixed-Type Polynomials

This module formalizes the two recurrence relations for Barnes' multiple Bernoulli and
poly-Bernoulli mixed-type polynomials $S_n^{(r, k)}(X \mid a_1, \dots, a_r)$ over an arbitrary
field $K$ of characteristic zero (`[Field K] [Algebra ℚ K]`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-1312.7171».barnesPolyBernoulli_succ`,
  `Papers.«arxiv-1312.7171».eval_barnesPolyBernoulli_succ`,
  `Papers.«arxiv-1312.7171».barnesPolyBernoulliNum_succ`: recurrence expressing
  $S_{n+1}^{(r, k)}(X \mid a_1, \dots, a_r)$ via $S_l^{(r, k)}(X \mid a_1, \dots, a_r)$ for
  $l \le n$ and the $(r + 1)$-parameter polynomials $S_{n+1}^{(r+1, k)}$ and
  $S_{n+1}^{(r+1, k-1)}$ appended with $a_{r+1} = 1$, derived via the Sheffer
  logarithmic-derivative recurrence `PowerSeries.Umbral.IsShefferSeq.succ_eq_sub_logDeriv_appell`.
- `Papers.«arxiv-1312.7171».barnesPolyBernoulli_eq_rec_of_pos`,
  `Papers.«arxiv-1312.7171».eval_barnesPolyBernoulli_eq_rec_of_pos`,
  `Papers.«arxiv-1312.7171».barnesPolyBernoulliNum_eq_rec_of_pos`: equivalent positive-index
  recurrence ($n \ge 1$) indexed over $m \in \{1, \dots, n\}$ in terms of power sums
  $\sum_{j=1}^r a_j^m$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1312.7171v1`), Subsection 3.3
(Theorem 3, Eq. (26)) and Subsection 3.4 (Theorem 4, Eq. (27), and the following Remark
establishing equivalence of the two recurrences upon shifting $n \mapsto n - 1$).

## Formalization notes

Theorem 4 (`barnesPolyBernoulli_eq_rec_of_pos`) makes explicit the proof's standing domain
restriction $n \ge 1$ (`main.tex:436`).
-/

public section

open Finset PowerSeries PaperLib.PowerSeries PaperLib.PowerSeries.Umbral
open scoped Polynomial

namespace Papers.arxiv_1312_7171

section BasicPowerSeriesHelpers

private lemma cast_add_one_ne_zero (K : Type*) [Field K] [Algebra ℚ K] (n : ℕ) :
    (n + 1 : K) ≠ 0 := by
  have h : ((n : ℚ) + 1) ≠ 0 := by positivity
  have h' := (map_ne_zero (algebraMap ℚ K)).mpr h
  simp only [map_add, map_natCast, map_one] at h'
  exact h'

private lemma cast_factorial_ne_zero (K : Type*) [Field K] [Algebra ℚ K] (m : ℕ) :
    (m.factorial : K) ≠ 0 := by
  have h : (m.factorial : ℚ) ≠ 0 := by positivity
  have h' := (map_ne_zero (algebraMap ℚ K)).mpr h
  simp only [map_natCast] at h'
  exact h'

private lemma rescale_X_eq {K : Type*} [CommRing K] (c : K) :
    rescale c (PowerSeries.X : K⟦X⟧) = PowerSeries.C c * PowerSeries.X := by
  ext n
  cases n with
  | zero => simp
  | succ m => cases m <;> simp

private lemma prod_inv_mul_derivative_prod {K ι : Type*} [CommRing K] (s : Finset ι)
    (g f : ι → K⟦X⟧) (hgf : ∀ j ∈ s, g j * f j = 1) :
    (∏ i ∈ s, g i) * d⁄dX (∏ i ∈ s, f i) = ∑ j ∈ s, g j * d⁄dX (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hgf_s : ∀ i ∈ s, g i * f i = 1 := fun i hi ↦ hgf i (mem_insert_of_mem hi)
    have hprod_gf : (∏ i ∈ s, g i) * (∏ i ∈ s, f i) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one hgf_s
    have hgj : g j * f j = 1 := hgf j (mem_insert_self j s)
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul]
    calc
      (g j * ∏ i ∈ s, g i) * (f j * d⁄dX (∏ i ∈ s, f i) + (∏ i ∈ s, f i) * d⁄dX (f j))
          = (g j * d⁄dX (f j)) * ((∏ i ∈ s, g i) * (∏ i ∈ s, f i)) +
              (g j * f j) * ((∏ i ∈ s, g i) * d⁄dX (∏ i ∈ s, f i)) := by ring
      _ = g j * d⁄dX (f j) + ∑ i ∈ s, g i * d⁄dX (f i) := by
            rw [hprod_gf, mul_one, hgj, one_mul, ih hgf_s]

end BasicPowerSeriesHelpers

section LogarithmicDerivativeHelpers

variable {K : Type*} [Field K] [Algebra ℚ K]

private lemma umbralOp_X_pow_eq_inv_smul_X_mul (h : K⟦X⟧) (n : ℕ) :
    umbralOp K h (Polynomial.X ^ n) =
      (n + 1 : K)⁻¹ • umbralOp K (PowerSeries.X * h) (Polynomial.X ^ (n + 1)) := by
  have hmul :
      umbralOp K (PowerSeries.X * h) (Polynomial.X ^ (n + 1)) =
        (n + 1 : K) • umbralOp K h (Polynomial.X ^ n) := by
    rw [mul_comm PowerSeries.X h, map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply,
      umbralOp_X, Polynomial.derivative_X_pow, ← Polynomial.smul_eq_C_mul, map_smul,
      Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  rw [hmul, smul_smul, inv_mul_cancel₀ (cast_add_one_ne_zero K n), one_smul]

/-- Todd series identity
`bernoulliPowerSeries K * exp K = rescale (-1 : K) (bernoulliPowerSeries K)`. -/
theorem bernoulliPowerSeries_mul_exp :
    bernoulliPowerSeries K * exp K = rescale (-1 : K) (bernoulliPowerSeries K) := by
  have hprod : bernoulliPowerSeries K * exp K = bernoulli'PowerSeries K := by
    calc
      bernoulliPowerSeries K * exp K
          = bernoulliPowerSeries K * (bernoulli'PowerSeries K * dividedExp K) := by
            rw [bernoulli'PowerSeries_mul_dividedExp]
      _ = bernoulli'PowerSeries K * (bernoulliPowerSeries K * dividedExp K) := by ring
      _ = bernoulli'PowerSeries K := by
            rw [bernoulliPowerSeries_mul_dividedExp, mul_one]
  rw [hprod]
  ext m
  rw [coeff_rescale, bernoulliPowerSeries, bernoulli'PowerSeries, coeff_mk, coeff_mk,
    bernoulli'_eq_bernoulli, mul_div_assoc, map_mul, map_pow, map_neg, map_one]

/-- Single-factor logarithmic derivative for the Barnes dual product:
`X * ((C c⁻¹ * rescale c (bernoulliPowerSeries K)) * d⁄dX (C c * rescale c (dividedExp K))) =
  rescale (-c) (bernoulliPowerSeries K) - 1`. -/
theorem X_mul_barnesFactor_mul_derivative_dual (c : K) (hc : c ≠ 0) :
    PowerSeries.X *
        ((PowerSeries.C c⁻¹ * rescale c (bernoulliPowerSeries K)) *
          d⁄dX (PowerSeries.C c * rescale c (dividedExp K))) =
      rescale (-c) (bernoulliPowerSeries K) - 1 := by
  let b : K⟦X⟧ := PowerSeries.C c * rescale c (dividedExp K)
  let B : K⟦X⟧ := PowerSeries.C c⁻¹ * rescale c (bernoulliPowerSeries K)
  have hBb : B * b = 1 := by
    dsimp [B, b]
    calc
      (PowerSeries.C c⁻¹ * rescale c (bernoulliPowerSeries K)) *
          (PowerSeries.C c * rescale c (dividedExp K))
          = PowerSeries.C (c⁻¹ * c) *
              rescale c (bernoulliPowerSeries K * dividedExp K) := by
            rw [map_mul, map_mul]
            ring
      _ = 1 := by
            rw [inv_mul_cancel₀ hc, bernoulliPowerSeries_mul_dividedExp, map_one, map_one,
              mul_one]
  have hXb : PowerSeries.X * b = rescale c (exp K) - 1 := by
    dsimp [b]
    calc
      PowerSeries.X * (PowerSeries.C c * rescale c (dividedExp K))
          = (PowerSeries.C c * PowerSeries.X) * rescale c (dividedExp K) := by ring
      _ = rescale c PowerSeries.X * rescale c (dividedExp K) := by rw [rescale_X_eq]
      _ = rescale c (PowerSeries.X * dividedExp K) := by rw [← map_mul]
      _ = rescale c (exp K) - 1 := by
            rw [X_mul_dividedExp_eq_exp_sub_one, map_sub, map_one]
  have hdXb := congrArg (fun φ : K⟦X⟧ ↦ d⁄dX φ) hXb
  rw [Derivation.leibniz, derivative_X, smul_eq_mul, smul_eq_mul, mul_one, map_sub,
    derivative_one, sub_zero, derivative_rescale, derivative_exp] at hdXb
  have hXdb : PowerSeries.X * d⁄dX b = PowerSeries.C c * rescale c (exp K) - b :=
    eq_sub_of_add_eq hdXb
  calc
    PowerSeries.X * (B * d⁄dX b)
        = B * (PowerSeries.X * d⁄dX b) := by ring
    _ = B * (PowerSeries.C c * rescale c (exp K) - b) := by rw [hXdb]
    _ = B * PowerSeries.C c * rescale c (exp K) - B * b := by ring
    _ = (PowerSeries.C (c⁻¹ * c) * rescale c (bernoulliPowerSeries K)) *
          rescale c (exp K) - 1 := by
          dsimp [B]
          rw [hBb, map_mul]
          ring
    _ = rescale c (bernoulliPowerSeries K * exp K) - 1 := by
          rw [inv_mul_cancel₀ hc, map_one, one_mul, map_mul]
    _ = rescale (-c) (bernoulliPowerSeries K) - 1 := by
          rw [bernoulliPowerSeries_mul_exp, rescale_rescale, neg_one_mul]

/-- Logarithmic derivative identity for Barnes' multiple Bernoulli generating series:
`X * (barnesSeries a ha * d⁄dX (barnesDualSeries a)) =
  ∑ j : Fin r, (rescale (-a j) (bernoulliPowerSeries K) - 1)`. -/
theorem X_mul_barnesSeries_mul_derivative_barnesDualSeries {r : ℕ} {a : Fin r → K}
    (ha : ∀ j, a j ≠ 0) :
    PowerSeries.X * (barnesSeries a ha * d⁄dX (barnesDualSeries a)) =
      ∑ j : Fin r, (rescale (-a j) (bernoulliPowerSeries K) - 1) := by
  rw [barnesSeries_def, barnesDualSeries_def]
  have hlog := prod_inv_mul_derivative_prod Finset.univ
    (fun j ↦ PowerSeries.C (a j)⁻¹ * rescale (a j) (bernoulliPowerSeries K))
    (fun j ↦ PowerSeries.C (a j) * rescale (a j) (dividedExp K))
    fun j _ ↦ by
      calc
        (PowerSeries.C (a j)⁻¹ * rescale (a j) (bernoulliPowerSeries K)) *
            (PowerSeries.C (a j) * rescale (a j) (dividedExp K))
            = PowerSeries.C ((a j)⁻¹ * a j) *
                rescale (a j) (bernoulliPowerSeries K * dividedExp K) := by
              rw [map_mul, map_mul]
              ring
        _ = 1 := by
              rw [inv_mul_cancel₀ (ha j), bernoulliPowerSeries_mul_dividedExp, map_one, map_one,
                mul_one]
  rw [hlog, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact X_mul_barnesFactor_mul_derivative_dual (a j) (ha j)

/-- Derivative identity for Barnes' multiple Bernoulli generating series:
`X * d⁄dX (barnesSeries a ha) =
  barnesSeries a ha * ∑ j : Fin r, (1 - rescale (-a j) (bernoulliPowerSeries K))`. -/
theorem X_mul_derivative_barnesSeries {r : ℕ} {a : Fin r → K} (ha : ∀ j, a j ≠ 0) :
    PowerSeries.X * d⁄dX (barnesSeries a ha) =
      barnesSeries a ha *
        ∑ j : Fin r, (1 - rescale (-a j) (bernoulliPowerSeries K)) := by
  have hd := congrArg (fun φ : K⟦X⟧ ↦ d⁄dX φ) (barnesDualSeries_mul_barnesSeries a ha)
  rw [Derivation.leibniz, derivative_one, smul_eq_mul, smul_eq_mul, add_comm] at hd
  have hlog :
      d⁄dX (barnesSeries a ha) =
        -(barnesSeries a ha * (barnesSeries a ha * d⁄dX (barnesDualSeries a))) := by
    have hmul := congrArg (fun φ : K⟦X⟧ ↦ barnesSeries a ha * φ)
      (eq_neg_of_add_eq_zero_left hd)
    simp only [← mul_assoc, barnesSeries_mul_barnesDualSeries, one_mul, mul_neg] at hmul
    rw [← mul_assoc, hmul, neg_neg]
  rw [hlog]
  calc
    PowerSeries.X * -(barnesSeries a ha * (barnesSeries a ha * d⁄dX (barnesDualSeries a)))
        = barnesSeries a ha *
            -(PowerSeries.X * (barnesSeries a ha * d⁄dX (barnesDualSeries a))) := by ring
    _ = barnesSeries a ha * ∑ j : Fin r, (1 - rescale (-a j) (bernoulliPowerSeries K)) := by
          rw [X_mul_barnesSeries_mul_derivative_barnesDualSeries, ← Finset.sum_neg_distrib]
          simp_rw [neg_sub]

/-- Differential recurrence for the shifted polylogarithm factor in `polyBernoulliSeries K k`:
`X * d⁄dX (polyBernoulliSeries K k) =
  bernoulliPowerSeries K * (polyBernoulliSeries K (k - 1) - polyBernoulliSeries K k)`. -/
theorem X_mul_derivative_polyBernoulliSeries (k : ℤ) :
    PowerSeries.X * d⁄dX (polyBernoulliSeries K k) =
      bernoulliPowerSeries K * (polyBernoulliSeries K (k - 1) - polyBernoulliSeries K k) := by
  rw [polyBernoulliSeries_def, polyBernoulliSeries_def, ← bernoulliPowerSeries_mul_exp_sub_one K,
    mul_assoc, exp_sub_one_mul_derivative_polylogDivX_subst]

/-- Logarithmic derivative of the poly-Bernoulli factor multiplied by `barnesPolyBernoulliSeries`:
`X * (barnesPolyBernoulliSeries a ha k *
  (polyBernoulliSeries K k * d⁄dX (polyBernoulliDualSeries K k))) =
  barnesPolyBernoulliSeries (Fin.snoc a 1) (ne_zero_snoc_one ha) k -
    barnesPolyBernoulliSeries (Fin.snoc a 1) (ne_zero_snoc_one ha) (k - 1)`. -/
theorem X_mul_barnesPolyBernoulliSeries_mul_polyBernoulli_logDeriv {r : ℕ} {a : Fin r → K}
    (ha : ∀ j, a j ≠ 0) (k : ℤ) :
    PowerSeries.X *
        (barnesPolyBernoulliSeries a ha k *
          (polyBernoulliSeries K k * d⁄dX (polyBernoulliDualSeries K k))) =
      barnesPolyBernoulliSeries (Fin.snoc a (1 : K)) (ne_zero_snoc_one ha) k -
        barnesPolyBernoulliSeries (Fin.snoc a (1 : K)) (ne_zero_snoc_one ha) (k - 1) := by
  have hd := congrArg (fun φ : K⟦X⟧ ↦ d⁄dX φ)
    (polyBernoulliDualSeries_mul_polyBernoulliSeries (K := K) k)
  rw [Derivation.leibniz, derivative_one, smul_eq_mul, smul_eq_mul, add_comm] at hd
  have hlog :
      polyBernoulliSeries K k * d⁄dX (polyBernoulliDualSeries K k) =
        -(polyBernoulliDualSeries K k * d⁄dX (polyBernoulliSeries K k)) :=
    eq_neg_of_add_eq_zero_left hd
  rw [hlog, barnesPolyBernoulliSeries_def]
  calc
    PowerSeries.X *
        ((barnesSeries a ha * polyBernoulliSeries K k) *
          -(polyBernoulliDualSeries K k * d⁄dX (polyBernoulliSeries K k)))
        = -(barnesSeries a ha *
            (polyBernoulliSeries K k * polyBernoulliDualSeries K k) *
            (PowerSeries.X * d⁄dX (polyBernoulliSeries K k))) := by ring
    _ = -(barnesSeries a ha *
          (bernoulliPowerSeries K *
            (polyBernoulliSeries K (k - 1) - polyBernoulliSeries K k))) := by
          rw [polyBernoulliSeries_mul_polyBernoulliDualSeries, mul_one,
            X_mul_derivative_polyBernoulliSeries]
    _ = (barnesSeries a ha * bernoulliPowerSeries K) * polyBernoulliSeries K k -
          (barnesSeries a ha * bernoulliPowerSeries K) * polyBernoulliSeries K (k - 1) := by
          ring
    _ = barnesPolyBernoulliSeries (Fin.snoc a (1 : K)) (ne_zero_snoc_one ha) k -
          barnesPolyBernoulliSeries (Fin.snoc a (1 : K)) (ne_zero_snoc_one ha) (k - 1) := by
          rw [← barnesSeries_snoc_one a ha, ← barnesPolyBernoulliSeries_def,
            ← barnesPolyBernoulliSeries_def]

private lemma X_mul_mixedSeries_logDeriv {r : ℕ} {a : Fin r → K} (ha : ∀ j, a j ≠ 0) (k : ℤ) :
    PowerSeries.X *
        (barnesPolyBernoulliSeries a ha k *
          (barnesPolyBernoulliSeries a ha k *
            d⁄dX (barnesPolyBernoulliDualSeries a k))) =
      (∑ j : Fin r,
          (rescale (-a j) (bernoulliPowerSeries K) - 1) *
            barnesPolyBernoulliSeries a ha k) +
        (barnesPolyBernoulliSeries (Fin.snoc a (1 : K)) (ne_zero_snoc_one ha) k -
          barnesPolyBernoulliSeries (Fin.snoc a (1 : K)) (ne_zero_snoc_one ha) (k - 1)) := by
  have hlog :
      barnesPolyBernoulliSeries a ha k * d⁄dX (barnesPolyBernoulliDualSeries a k) =
        barnesSeries a ha * d⁄dX (barnesDualSeries a) +
          polyBernoulliSeries K k * d⁄dX (polyBernoulliDualSeries K k) := by
    rw [barnesPolyBernoulliSeries_def, barnesPolyBernoulliDualSeries_def, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul]
    calc
      (barnesSeries a ha * polyBernoulliSeries K k) *
          (barnesDualSeries a * d⁄dX (polyBernoulliDualSeries K k) +
            polyBernoulliDualSeries K k * d⁄dX (barnesDualSeries a))
          = (barnesSeries a ha * d⁄dX (barnesDualSeries a)) *
              (polyBernoulliSeries K k * polyBernoulliDualSeries K k) +
            (barnesSeries a ha * barnesDualSeries a) *
              (polyBernoulliSeries K k * d⁄dX (polyBernoulliDualSeries K k)) := by ring
      _ = barnesSeries a ha * d⁄dX (barnesDualSeries a) +
            polyBernoulliSeries K k * d⁄dX (polyBernoulliDualSeries K k) := by
            rw [polyBernoulliSeries_mul_polyBernoulliDualSeries, mul_one,
              barnesSeries_mul_barnesDualSeries, one_mul]
  rw [hlog, mul_add, mul_add]
  congr 1
  · calc
      PowerSeries.X *
          (barnesPolyBernoulliSeries a ha k *
            (barnesSeries a ha * d⁄dX (barnesDualSeries a)))
          = (PowerSeries.X * (barnesSeries a ha * d⁄dX (barnesDualSeries a))) *
              barnesPolyBernoulliSeries a ha k := by ring
      _ = ∑ j : Fin r,
            (rescale (-a j) (bernoulliPowerSeries K) - 1) *
              barnesPolyBernoulliSeries a ha k := by
            rw [X_mul_barnesSeries_mul_derivative_barnesDualSeries, Finset.sum_mul]
  · exact X_mul_barnesPolyBernoulliSeries_mul_polyBernoulli_logDeriv ha k

private lemma eval_appellSeq_rescale_bernoulli (c : K) (m : ℕ) :
    (appellSeq (rescale c (bernoulliPowerSeries K)) m).eval 0 =
      c ^ m * algebraMap ℚ K (_root_.bernoulli m) := by
  rw [eval_appellSeq_zero, coeff_rescale, bernoulliPowerSeries, coeff_mk, map_div₀, map_natCast,
    mul_left_comm, mul_div_cancel₀ _ (cast_factorial_ne_zero K m)]

private lemma umbralOp_rescale_bernoulli_sub_one_mul {r : ℕ} {a : Fin r → K}
    (ha : ∀ j, a j ≠ 0) (k : ℤ) (n : ℕ) (c : K) :
    umbralOp K
        ((rescale (-c) (bernoulliPowerSeries K) - 1) * barnesPolyBernoulliSeries a ha k)
        (Polynomial.X ^ (n + 1)) =
      ∑ l ∈ Finset.range (n + 1),
        (((n + 1).choose l : K) * (-c) ^ (n + 1 - l) *
          algebraMap ℚ K (_root_.bernoulli (n + 1 - l))) •
          barnesPolyBernoulli a ha k l := by
  rw [sub_mul, one_mul, map_sub, LinearMap.sub_apply, ← appellSeq_eq_umbralOp,
    ← appellSeq_eq_umbralOp, appellSeq_mul, Finset.sum_range_succ]
  have htop :
      (((n + 1).choose (n + 1) : K) *
          (appellSeq (rescale (-c) (bernoulliPowerSeries K)) (n + 1 - (n + 1))).eval 0) •
          appellSeq (barnesPolyBernoulliSeries a ha k) (n + 1) =
        appellSeq (barnesPolyBernoulliSeries a ha k) (n + 1) := by
    rw [Nat.sub_self, Nat.choose_self, Nat.cast_one, one_mul,
      eval_appellSeq_rescale_bernoulli, pow_zero, bernoulli_zero, map_one, one_mul, one_smul]
  rw [htop, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [eval_appellSeq_rescale_bernoulli, barnesPolyBernoulli_def, mul_assoc]

end LogarithmicDerivativeHelpers

section RecurrenceRelations

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- Successor recurrence relation for Barnes' multiple Bernoulli and poly-Bernoulli mixed-type
polynomials: expresses $S_{n+1}^{(r, k)}(X \mid a_1, \dots, a_r)$ in terms of lower-degree
polynomials $S_l^{(r, k)}$ ($l \le n$) and the $(r + 1)$-parameter polynomials
$S_{n+1}^{(r+1, k)}$ and $S_{n+1}^{(r+1, k-1)}$ with $a_{r+1} = 1$. -/
theorem barnesPolyBernoulli_succ {r : ℕ} {a : Fin r → K} (ha : ∀ j, a j ≠ 0)
    (k : ℤ) (n : ℕ) :
    barnesPolyBernoulli a ha k (n + 1) =
      Polynomial.X * barnesPolyBernoulli a ha k n -
        (n + 1 : K)⁻¹ •
          ∑ j : Fin r,
            ∑ l ∈ Finset.range (n + 1),
              (((n + 1).choose l : K) * (-a j) ^ (n + 1 - l) *
                algebraMap ℚ K (_root_.bernoulli (n + 1 - l))) •
                barnesPolyBernoulli a ha k l -
        (n + 1 : K)⁻¹ •
          (barnesPolyBernoulli (Fin.snoc a (1 : K)) (ne_zero_snoc_one ha) k (n + 1) -
            barnesPolyBernoulli (Fin.snoc a (1 : K)) (ne_zero_snoc_one ha) (k - 1) (n + 1)) := by
  have hrec := (isShefferSeq_barnesPolyBernoulli a ha k).succ_eq_sub_logDeriv_appell
    (barnesPolyBernoulliDualSeries_mul_barnesPolyBernoulliSeries a ha k) n
  have hop :
      umbralOp K
          (barnesPolyBernoulliSeries a ha k * d⁄dX (barnesPolyBernoulliDualSeries a k))
          (barnesPolyBernoulli a ha k n) =
        (n + 1 : K)⁻¹ •
          ∑ j : Fin r,
            ∑ l ∈ Finset.range (n + 1),
              (((n + 1).choose l : K) * (-a j) ^ (n + 1 - l) *
                algebraMap ℚ K (_root_.bernoulli (n + 1 - l))) •
                barnesPolyBernoulli a ha k l +
          (n + 1 : K)⁻¹ •
            (barnesPolyBernoulli (Fin.snoc a (1 : K)) (ne_zero_snoc_one ha) k (n + 1) -
              barnesPolyBernoulli (Fin.snoc a (1 : K)) (ne_zero_snoc_one ha) (k - 1)
                (n + 1)) := by
    rw [barnesPolyBernoulli_def a ha k n, appellSeq_eq_umbralOp, ← LinearMap.comp_apply,
      ← Module.End.mul_eq_comp, ← map_mul, mul_comm _ (barnesPolyBernoulliSeries a ha k),
      umbralOp_X_pow_eq_inv_smul_X_mul, X_mul_mixedSeries_logDeriv ha k, map_add,
      LinearMap.add_apply, map_sum, LinearMap.sum_apply, smul_add]
    congr 2
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact umbralOp_rescale_bernoulli_sub_one_mul ha k n (a j)
    · rw [map_sub, LinearMap.sub_apply, ← appellSeq_eq_umbralOp, ← appellSeq_eq_umbralOp,
        ← barnesPolyBernoulli_def, ← barnesPolyBernoulli_def]
  rw [hrec, hop, sub_add_eq_sub_sub]

/-- Scalar evaluation form of `barnesPolyBernoulli_succ` at an arbitrary element `x : K`. -/
theorem eval_barnesPolyBernoulli_succ {r : ℕ} {a : Fin r → K} (ha : ∀ j, a j ≠ 0)
    (k : ℤ) (n : ℕ) (x : K) :
    (barnesPolyBernoulli a ha k (n + 1)).eval x =
      x * (barnesPolyBernoulli a ha k n).eval x -
        (n + 1 : K)⁻¹ *
          ∑ j : Fin r,
            ∑ l ∈ Finset.range (n + 1),
              ((n + 1).choose l : K) * (-a j) ^ (n + 1 - l) *
                algebraMap ℚ K (_root_.bernoulli (n + 1 - l)) *
                (barnesPolyBernoulli a ha k l).eval x -
        (n + 1 : K)⁻¹ *
          ((barnesPolyBernoulli (Fin.snoc a (1 : K)) (ne_zero_snoc_one ha) k (n + 1)).eval x -
            (barnesPolyBernoulli (Fin.snoc a (1 : K)) (ne_zero_snoc_one ha) (k - 1)
              (n + 1)).eval x) := by
  have h := congrArg (Polynomial.eval x) (barnesPolyBernoulli_succ ha k n)
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_smul,
    Polynomial.eval_finsetSum, smul_eq_mul] at h
  exact h

/-- Successor recurrence relation for Barnes' multiple Bernoulli and poly-Bernoulli mixed-type
numbers $S_n^{(r, k)}(a_1, \dots, a_r) = S_n^{(r, k)}(0 \mid a_1, \dots, a_r)$. -/
theorem barnesPolyBernoulliNum_succ {r : ℕ} {a : Fin r → K} (ha : ∀ j, a j ≠ 0)
    (k : ℤ) (n : ℕ) :
    barnesPolyBernoulliNum a ha k (n + 1) =
      -(n + 1 : K)⁻¹ *
          ∑ j : Fin r,
            ∑ l ∈ Finset.range (n + 1),
              ((n + 1).choose l : K) * (-a j) ^ (n + 1 - l) *
                algebraMap ℚ K (_root_.bernoulli (n + 1 - l)) *
                barnesPolyBernoulliNum a ha k l -
        (n + 1 : K)⁻¹ *
          (barnesPolyBernoulliNum (Fin.snoc a (1 : K)) (ne_zero_snoc_one ha) k (n + 1) -
            barnesPolyBernoulliNum (Fin.snoc a (1 : K)) (ne_zero_snoc_one ha) (k - 1)
              (n + 1)) := by
  have h := eval_barnesPolyBernoulli_succ ha k n (0 : K)
  simp only [← barnesPolyBernoulliNum_def, zero_mul, zero_sub, ← neg_mul] at h
  exact h

/-- Positive-index recurrence relation (`1 ≤ n`) for Barnes' multiple Bernoulli and poly-Bernoulli
mixed-type polynomials, grouped by power sums $\sum_{j=1}^r a_j^m$ for $1 \le m \le n$. -/
theorem barnesPolyBernoulli_eq_rec_of_pos {r : ℕ} {a : Fin r → K} (ha : ∀ j, a j ≠ 0)
    (k : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    barnesPolyBernoulli a ha k n =
      Polynomial.X * barnesPolyBernoulli a ha k (n - 1) +
        ∑ m ∈ Finset.Icc 1 n,
          ((-1 : K) ^ (m - 1) * ((n - 1).choose (m - 1) : K) *
            algebraMap ℚ K (_root_.bernoulli m) / (m : K) *
            ∑ j : Fin r, (a j) ^ m) •
            barnesPolyBernoulli a ha k (n - m) +
        (n : K)⁻¹ •
          barnesPolyBernoulli (Fin.snoc a (1 : K)) (ne_zero_snoc_one ha) (k - 1) n -
        (n : K)⁻¹ •
          barnesPolyBernoulli (Fin.snoc a (1 : K)) (ne_zero_snoc_one ha) k n := by
  cases n with
  | zero => exact absurd hn (by omega)
  | succ n' =>
    rw [Nat.add_sub_cancel, barnesPolyBernoulli_succ ha k n']
    have hsum :
        -(n' + 1 : K)⁻¹ •
            ∑ j : Fin r,
              ∑ l ∈ Finset.range (n' + 1),
                (((n' + 1).choose l : K) * (-a j) ^ (n' + 1 - l) *
                  algebraMap ℚ K (_root_.bernoulli (n' + 1 - l))) •
                  barnesPolyBernoulli a ha k l =
          ∑ m ∈ Finset.Icc 1 (n' + 1),
            ((-1 : K) ^ (m - 1) * (n'.choose (m - 1) : K) *
              algebraMap ℚ K (_root_.bernoulli m) / (m : K) *
              ∑ j : Fin r, (a j) ^ m) •
              barnesPolyBernoulli a ha k (n' + 1 - m) := by
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_bij (fun l _ ↦ n' + 1 - l)
        (fun l hl ↦ by rw [Finset.mem_range] at hl; rw [Finset.mem_Icc]; omega)
        (fun l₁ hl₁ l₂ hl₂ h ↦ by
          rw [Finset.mem_range] at hl₁ hl₂
          omega)
        (fun m hm ↦ by
          rw [Finset.mem_Icc] at hm
          exact ⟨n' + 1 - m, Finset.mem_range.mpr (by omega), by omega⟩)
        (fun l hl ↦ ?_)
      have hln : l < n' + 1 := Finset.mem_range.mp hl
      let m := n' + 1 - l
      have hm1 : 1 ≤ m := by omega
      have hmn : m ≤ n' + 1 := by omega
      have hl_eq : n' + 1 - m = l := by omega
      rw [hl_eq, ← Finset.sum_smul]
      congr 1
      have hchoose :
          (n' + 1 : K)⁻¹ * ((n' + 1).choose l : K) =
            (n'.choose (m - 1) : K) / (m : K) := by
        rw [show l = n' + 1 - m from hl_eq.symm, Nat.choose_symm hmn]
        obtain ⟨m', hm_eq⟩ := Nat.exists_eq_add_of_le' hm1
        have hnat : (n' + 1) * n'.choose m' = (n' + 1).choose (m' + 1) * (m' + 1) :=
          Nat.add_one_mul_choose_eq n' m'
        have hcast : (n' + 1 : K) * (n'.choose m' : K) =
            ((n' + 1).choose (m' + 1) : K) * (m' + 1 : K) := by
          simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using
            congrArg (Nat.cast : ℕ → K) hnat
        have hn1 : (n' + 1 : K) ≠ 0 := cast_add_one_ne_zero K n'
        have hm0 : (m' + 1 : K) ≠ 0 := cast_add_one_ne_zero K m'
        rw [hm_eq, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, inv_mul_eq_div,
          div_eq_div_iff hn1 hm0, mul_comm (n'.choose m' : K)]
        exact hcast.symm
      have hneg : (-1 : K) ^ m = -(-1 : K) ^ (m - 1) := by
        obtain ⟨m', hm_eq⟩ := Nat.exists_eq_add_of_le' hm1
        rw [hm_eq, Nat.add_sub_cancel, pow_succ', neg_one_mul]
      calc
        ∑ j : Fin r,
            -(n' + 1 : K)⁻¹ *
              (((n' + 1).choose l : K) * (-a j) ^ (n' + 1 - l) *
                algebraMap ℚ K (_root_.bernoulli (n' + 1 - l)))
            = ∑ j : Fin r,
                (-((n' + 1 : K)⁻¹ * ((n' + 1).choose l : K)) * (-1 : K) ^ m *
                  algebraMap ℚ K (_root_.bernoulli m)) * (a j) ^ m := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                change -(n' + 1 : K)⁻¹ *
                    (((n' + 1).choose l : K) * (-a j) ^ m *
                      algebraMap ℚ K (_root_.bernoulli m)) = _
                rw [neg_pow]
                ring
        _ = (-((n' + 1 : K)⁻¹ * ((n' + 1).choose l : K)) * (-1 : K) ^ m *
              algebraMap ℚ K (_root_.bernoulli m)) * ∑ j : Fin r, (a j) ^ m := by
              rw [← Finset.mul_sum]
        _ = (-1 : K) ^ (m - 1) * (n'.choose (m - 1) : K) *
              algebraMap ℚ K (_root_.bernoulli m) / (m : K) *
              ∑ j : Fin r, (a j) ^ m := by
              rw [hchoose, hneg]
              ring
    rw [sub_eq_add_neg (Polynomial.X * barnesPolyBernoulli a ha k n'), ← neg_smul, hsum,
      smul_sub, sub_sub_eq_add_sub, Nat.cast_add, Nat.cast_one]

/-- Scalar evaluation form of `barnesPolyBernoulli_eq_rec_of_pos` at an arbitrary element
`x : K`. -/
theorem eval_barnesPolyBernoulli_eq_rec_of_pos {r : ℕ} {a : Fin r → K} (ha : ∀ j, a j ≠ 0)
    (k : ℤ) {n : ℕ} (hn : 1 ≤ n) (x : K) :
    (barnesPolyBernoulli a ha k n).eval x =
      x * (barnesPolyBernoulli a ha k (n - 1)).eval x +
        ∑ m ∈ Finset.Icc 1 n,
          ((-1 : K) ^ (m - 1) * ((n - 1).choose (m - 1) : K) *
            algebraMap ℚ K (_root_.bernoulli m) / (m : K) *
            ∑ j : Fin r, (a j) ^ m) *
            (barnesPolyBernoulli a ha k (n - m)).eval x +
        (n : K)⁻¹ *
          (barnesPolyBernoulli (Fin.snoc a (1 : K)) (ne_zero_snoc_one ha) (k - 1) n).eval x -
        (n : K)⁻¹ *
          (barnesPolyBernoulli (Fin.snoc a (1 : K)) (ne_zero_snoc_one ha) k n).eval x := by
  have h := congrArg (Polynomial.eval x) (barnesPolyBernoulli_eq_rec_of_pos ha k hn)
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_smul, Polynomial.eval_finsetSum, smul_eq_mul] at h
  exact h

/-- Positive-index recurrence relation (`1 ≤ n`) for Barnes' multiple Bernoulli and poly-Bernoulli
mixed-type numbers $S_n^{(r, k)}(a_1, \dots, a_r) = S_n^{(r, k)}(0 \mid a_1, \dots, a_r)$. -/
theorem barnesPolyBernoulliNum_eq_rec_of_pos {r : ℕ} {a : Fin r → K} (ha : ∀ j, a j ≠ 0)
    (k : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    barnesPolyBernoulliNum a ha k n =
      ∑ m ∈ Finset.Icc 1 n,
          ((-1 : K) ^ (m - 1) * ((n - 1).choose (m - 1) : K) *
            algebraMap ℚ K (_root_.bernoulli m) / (m : K) *
            ∑ j : Fin r, (a j) ^ m) *
            barnesPolyBernoulliNum a ha k (n - m) +
        (n : K)⁻¹ *
          barnesPolyBernoulliNum (Fin.snoc a (1 : K)) (ne_zero_snoc_one ha) (k - 1) n -
        (n : K)⁻¹ *
          barnesPolyBernoulliNum (Fin.snoc a (1 : K)) (ne_zero_snoc_one ha) k n := by
  have h := eval_barnesPolyBernoulli_eq_rec_of_pos ha k hn (0 : K)
  simp only [← barnesPolyBernoulliNum_def, zero_mul, zero_add] at h
  exact h

end RecurrenceRelations

end Papers.arxiv_1312_7171
