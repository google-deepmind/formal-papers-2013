module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jacopo D'Aurizio, "A generalization of the Shafer-Fink inequality", arXiv:1304.0753v1 (April 2013;
manuscript dated 02-03-2013), https://arxiv.org/abs/1304.0753. Original paper copyright (c) 2013
Jacopo D'Aurizio, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Papers.arxiv_1304_0753.ShaferFink

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues

/-!
# Arbitrary-Order Generalized Shafer--Fink Inequality (`arXiv:1304.0753`)

Formalization of the arbitrary-order generalization of the Shafer--Fink double inequality for
`Real.arctan` via Romberg-style linear combinations of scaled cotangent functions and iterated
half-angle bisection from Jacopo D'Aurizio's preprint *A generalization of the Shafer-Fink
inequality* (`main.tex`, lines 121--149, `arXiv:1304.0753`).

## Main declarations

* `Papers.arxiv_1304_0753.masterNormFactor`, `Papers.arxiv_1304_0753.masterPoly`:
  normalization product `∏_{k=1}^n (4^k - 1)` and coefficient-generating polynomial
  `p_n(X) = ∏_{k=1}^n (4^k - 1)⁻¹ (4^k X - 1)`, together with `masterPoly_eval`,
  `masterPoly_eval_one`, `masterPoly_eval_inv_four_pow`, `masterPoly_natDegree_le`,
  `sign_masterPoly_eval_inv_four_pow`, `abs_masterPoly_eval_inv_four_pow_lt_one`, and the
  elementary symmetric polynomial coefficient identity `masterNormFactor_mul_masterPoly_coeff`.
* `Papers.arxiv_1304_0753.mulCot`, `Papers.arxiv_1304_0753.cotBisectG`:
  continuous extension of `x / tan x` at `0` and the order-`n` cotangent combination `g_n(x)`,
  with `cotBisectG_one_eq_deg1Comb`, `cotBisectG_two_eq_deg2Comb`, Maclaurin tail expansion
  `hasSum_one_sub_cotBisectG`, and parity-alternating strict monotonicity on `[0, π / 2]`
  (`strictAntiOn_cotBisectG_of_even`, `strictMonoOn_cotBisectG_of_odd`).
* `Papers.arxiv_1304_0753.masterKLow`, `Papers.arxiv_1304_0753.masterKHigh`:
  endpoint constants `min (g_n(0)) (g_n(π / 2))` and `max (g_n(0)) (g_n(π / 2))`, with
  `abs_cotBisectG_pi_div_two_sub_zero_le`, `masterKHigh_sub_masterKLow_lt`
  (`K_high - K_low < 1 / 4^n`), `one_sub_inv_four_pow_lt_masterKLow`, and `masterKLow_pos`.
* `Papers.arxiv_1304_0753.cotBisectL`, `Papers.arxiv_1304_0753.masterApproxUnscaled`,
  `Papers.arxiv_1304_0753.masterApprox`:
  bisection sequence `L_j(x)`, unscaled rational-radical expression `a_n(x)`, properly normalized
  approximant `∏_{k=1}^n (4^k - 1) · a_n(x)`, half-angle evaluation `cotBisectL_eq_mul_cot`,
  bridge identity `arctan_eq_cotBisectG_mul_masterApprox`, degree-2 compatibility
  `masterApprox_two_eq_mul_deg2Kernel`, and the arbitrary-order double inequality
  `daurizio_master_lt`.
* `Papers.arxiv_1304_0753.cotBisect_sum_eq_mul_cotBisectG`,
  `Papers.arxiv_1304_0753.cotBisect_sum_le_masterNormFactor_of_even`,
  `Papers.arxiv_1304_0753.masterNormFactor_le_cotBisect_sum_of_odd`,
  `Papers.arxiv_1304_0753.not_daurizio_master_unscaled_at_one`,
  `Papers.arxiv_1304_0753.not_cotBisect_sum_le_masterNormFactor_at_one`:
  parity-repaired cotangent sum bounds and concrete counterexamples at `n = 1` to the literal
  unscaled formula and odd-order inequality direction in `arXiv:1304.0753` (see `README.md`,
  `## Formalization Notes`).

## Source correspondence

References `main.tex` (`arXiv:1304.0753v1`, lines 121--149):
* Theorem 3 (lines 123--135):
  `mulCot`, `masterNormFactor`, `masterPoly`, `cotBisectG`, `masterKLow`, `masterKHigh`,
  `cotBisectL`, `masterApproxUnscaled`, `masterApprox`, `daurizio_master_lt`,
  `masterKHigh_sub_masterKLow_lt`, `not_daurizio_master_unscaled_at_one`.
* Proof of Theorem 3 (lines 136--149):
  `masterPoly_eval_one`, `masterPoly_eval_inv_four_pow`, `masterNormFactor_mul_masterPoly_coeff`,
  `hasSum_one_sub_cotBisectG`, `strictAntiOn_cotBisectG_of_even`,
  `strictMonoOn_cotBisectG_of_odd`, `cotBisectL_eq_mul_cot`,
  `arctan_eq_cotBisectG_mul_masterApprox`, `cotBisect_sum_le_masterNormFactor_of_even`,
  `masterNormFactor_le_cotBisect_sum_of_odd`, `not_cotBisect_sum_le_masterNormFactor_at_one`,
  `abs_masterPoly_eval_inv_four_pow_lt_one`, `abs_cotBisectG_pi_div_two_sub_zero_le`.
-/

public section

open Filter Set
open scoped BigOperators Real Topology

namespace Papers.arxiv_1304_0753

/-! ### Normalization product `masterNormFactor` and coefficient polynomial `masterPoly` -/

/-- Normalization product `∏_{k=1}^n (4^k - 1)` clearing the denominators of `masterPoly n`. -/
@[expose] noncomputable def masterNormFactor (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.Icc 1 n, ((4 : ℝ) ^ k - 1)

/-- Definitional unfolding of `masterNormFactor`. -/
theorem masterNormFactor_def (n : ℕ) :
    masterNormFactor n = ∏ k ∈ Finset.Icc 1 n, ((4 : ℝ) ^ k - 1) := rfl

@[simp, grind =]
theorem masterNormFactor_zero : masterNormFactor 0 = 1 := by simp [masterNormFactor_def]

/-- Step recurrence `masterNormFactor (n + 1) = masterNormFactor n * (4 ^ (n + 1) - 1)`. -/
theorem masterNormFactor_succ (n : ℕ) :
    masterNormFactor (n + 1) = masterNormFactor n * ((4 : ℝ) ^ (n + 1) - 1) := by
  rw [masterNormFactor_def, masterNormFactor_def, Finset.prod_Icc_succ_top (Nat.succ_pos n)]

private lemma four_pow_sub_one_pos {k : ℕ} (hk : 1 ≤ k) : 0 < (4 : ℝ) ^ k - 1 := by
  linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hk]

/-- `masterNormFactor n` is strictly positive for every `n : ℕ`. -/
theorem masterNormFactor_pos (n : ℕ) : 0 < masterNormFactor n :=
  Finset.prod_pos fun _ hk ↦ four_pow_sub_one_pos (Finset.mem_Icc.mp hk).1

/-- `masterNormFactor n` is nonzero for every `n : ℕ`. -/
theorem masterNormFactor_ne_zero (n : ℕ) : masterNormFactor n ≠ 0 := (masterNormFactor_pos n).ne'

/-- Coefficient-generating polynomial `p_n(X) = ∏_{k=1}^n (4^k - 1)⁻¹ (4^k X - 1)` annihilating
the first `n` even-zeta powers `4^{-1}, ..., 4^{-n}` while normalized by `p_n(1) = 1`. -/
@[expose] noncomputable def masterPoly (n : ℕ) : Polynomial ℝ :=
  ∏ k ∈ Finset.Icc 1 n,
    Polynomial.C (((4 : ℝ) ^ k - 1)⁻¹) * (Polynomial.C ((4 : ℝ) ^ k) * Polynomial.X - 1)

/-- Definitional unfolding of `masterPoly`. -/
theorem masterPoly_def (n : ℕ) :
    masterPoly n = ∏ k ∈ Finset.Icc 1 n,
      Polynomial.C (((4 : ℝ) ^ k - 1)⁻¹) * (Polynomial.C ((4 : ℝ) ^ k) * Polynomial.X - 1) := rfl

@[simp, grind =]
theorem masterPoly_zero : masterPoly 0 = 1 := by simp [masterPoly_def]

/-- Step recurrence for `masterPoly (n + 1)`. -/
theorem masterPoly_succ (n : ℕ) :
    masterPoly (n + 1) = masterPoly n * (Polynomial.C (((4 : ℝ) ^ (n + 1) - 1)⁻¹) *
      (Polynomial.C ((4 : ℝ) ^ (n + 1)) * Polynomial.X - 1)) := by
  rw [masterPoly_def, masterPoly_def, Finset.prod_Icc_succ_top (Nat.succ_pos n)]

/-- Pointwise evaluation formula `(masterPoly n).eval x = ∏_{k=1}^n ((4^k - 1)⁻¹ * (4^k x - 1))`. -/
theorem masterPoly_eval (n : ℕ) (x : ℝ) :
    (masterPoly n).eval x =
      ∏ k ∈ Finset.Icc 1 n, (((4 : ℝ) ^ k - 1)⁻¹ * ((4 : ℝ) ^ k * x - 1)) := by
  simp [masterPoly_def, Polynomial.eval_prod]

/-- Normalization `(masterPoly n).eval 1 = 1`. -/
@[simp, grind =]
theorem masterPoly_eval_one (n : ℕ) : (masterPoly n).eval 1 = 1 := by
  rw [masterPoly_eval]
  refine Finset.prod_eq_one fun k hk ↦ ?_
  have hne : (4 : ℝ) ^ k - 1 ≠ 0 := (four_pow_sub_one_pos (Finset.mem_Icc.mp hk).1).ne'
  rw [mul_one]
  exact inv_mul_cancel₀ hne

/-- Vanishing `(masterPoly n).eval (4^j)⁻¹ = 0` at `4^{-j}` for `1 ≤ j ≤ n`. -/
theorem masterPoly_eval_inv_four_pow {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    (masterPoly n).eval (((4 : ℝ) ^ j)⁻¹) = 0 := by
  rw [masterPoly_eval]
  refine Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hj1, hjn⟩) ?_
  have h4 : (4 : ℝ) ^ j ≠ 0 := by positivity
  rw [mul_inv_cancel₀ h4, sub_self, mul_zero]

/-- Degree bound `(masterPoly n).natDegree ≤ n`. -/
theorem masterPoly_natDegree_le (n : ℕ) : (masterPoly n).natDegree ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [masterPoly_succ]
      refine Polynomial.natDegree_mul_le.trans ?_
      have hlin : (Polynomial.C (((4 : ℝ) ^ (n + 1) - 1)⁻¹) *
          (Polynomial.C ((4 : ℝ) ^ (n + 1)) * Polynomial.X - 1)).natDegree ≤ 1 :=
        (Polynomial.natDegree_C_mul_le _ _).trans
          ((Polynomial.natDegree_sub_le _ _).trans (by simp))
      omega

private lemma masterPoly_factor_inv_four_pow {k m : ℕ} (hk : 1 ≤ k) (hkm : k < m) :
    (((4 : ℝ) ^ k - 1)⁻¹ * ((4 : ℝ) ^ k * ((4 : ℝ) ^ m)⁻¹ - 1) =
        -((1 - (4 : ℝ) ^ k / (4 : ℝ) ^ m) / ((4 : ℝ) ^ k - 1))) ∧
      0 < (1 - (4 : ℝ) ^ k / (4 : ℝ) ^ m) / ((4 : ℝ) ^ k - 1) ∧
      (1 - (4 : ℝ) ^ k / (4 : ℝ) ^ m) / ((4 : ℝ) ^ k - 1) ≤ 1 / 3 := by
  have hden : 0 < (4 : ℝ) ^ k - 1 := four_pow_sub_one_pos hk
  have hden3 : 3 ≤ (4 : ℝ) ^ k - 1 := by
    have : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
    linarith
  have hpow_lt : (4 : ℝ) ^ k < (4 : ℝ) ^ m := pow_lt_pow_right₀ (by norm_num) hkm
  have hm_pos : 0 < (4 : ℝ) ^ m := by positivity
  have hdiv_pos : 0 < (4 : ℝ) ^ k / (4 : ℝ) ^ m := div_pos (by positivity) hm_pos
  have hdiv_lt : (4 : ℝ) ^ k / (4 : ℝ) ^ m < 1 := (div_lt_one hm_pos).mpr hpow_lt
  refine ⟨by rw [div_eq_mul_inv]; ring, div_pos (by linarith) hden, ?_⟩
  rw [div_le_iff₀ hden]
  linarith

private lemma masterPoly_eval_inv_four_pow_eq_neg_one_pow {n m : ℕ} (hnm : n < m) :
    (masterPoly n).eval (((4 : ℝ) ^ m)⁻¹) =
      (-1 : ℝ) ^ n *
        ∏ k ∈ Finset.Icc 1 n, (1 - (4 : ℝ) ^ k / (4 : ℝ) ^ m) / ((4 : ℝ) ^ k - 1) := by
  rw [masterPoly_eval]
  have hcongr :
      ∏ k ∈ Finset.Icc 1 n, (((4 : ℝ) ^ k - 1)⁻¹ * ((4 : ℝ) ^ k * ((4 : ℝ) ^ m)⁻¹ - 1)) =
        ∏ k ∈ Finset.Icc 1 n, -((1 - (4 : ℝ) ^ k / (4 : ℝ) ^ m) / ((4 : ℝ) ^ k - 1)) := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    exact (masterPoly_factor_inv_four_pow hk1 (lt_of_le_of_lt hkn hnm)).1
  rw [hcongr, Finset.prod_neg, Nat.card_Icc, Nat.add_sub_cancel]

/-- Sign of `(masterPoly n).eval (4^m)⁻¹` for `n < m`: strictly positive when `n` is even and
strictly negative when `n` is odd. -/
theorem sign_masterPoly_eval_inv_four_pow {n m : ℕ} (hnm : n < m) :
    (Even n → 0 < (masterPoly n).eval (((4 : ℝ) ^ m)⁻¹)) ∧
      (Odd n → (masterPoly n).eval (((4 : ℝ) ^ m)⁻¹) < 0) := by
  rw [masterPoly_eval_inv_four_pow_eq_neg_one_pow hnm]
  have hprod : 0 < ∏ k ∈ Finset.Icc 1 n, (1 - (4 : ℝ) ^ k / (4 : ℝ) ^ m) / ((4 : ℝ) ^ k - 1) := by
    refine Finset.prod_pos fun k hk ↦ ?_
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    exact (masterPoly_factor_inv_four_pow hk1 (lt_of_le_of_lt hkn hnm)).2.1
  refine ⟨fun he ↦ ?_, fun ho ↦ ?_⟩
  · rw [he.neg_one_pow, one_mul]
    exact hprod
  · rw [ho.neg_one_pow, neg_one_mul, neg_lt_zero]
    exact hprod

private lemma abs_masterPoly_eval_inv_four_pow_le_third {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m) :
    |(masterPoly n).eval (((4 : ℝ) ^ m)⁻¹)| ≤ 1 / 3 := by
  rw [masterPoly_eval_inv_four_pow_eq_neg_one_pow hnm, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul]
  have hprod_nn :
      0 ≤ ∏ k ∈ Finset.Icc 1 n, (1 - (4 : ℝ) ^ k / (4 : ℝ) ^ m) / ((4 : ℝ) ^ k - 1) := by
    refine Finset.prod_nonneg fun k hk ↦ ?_
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    exact (masterPoly_factor_inv_four_pow hk1 (lt_of_le_of_lt hkn hnm)).2.1.le
  rw [abs_of_nonneg hprod_nn]
  have hmem1 : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
  rw [← Finset.mul_prod_erase _ _ hmem1]
  have hf1 : (1 - (4 : ℝ) ^ 1 / (4 : ℝ) ^ m) / ((4 : ℝ) ^ 1 - 1) ≤ 1 / 3 :=
    (masterPoly_factor_inv_four_pow le_rfl (lt_of_le_of_lt hn hnm)).2.2
  have hrest :
      ∏ k ∈ (Finset.Icc 1 n).erase 1, (1 - (4 : ℝ) ^ k / (4 : ℝ) ^ m) / ((4 : ℝ) ^ k - 1) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun k hk ↦ ?_) (fun k hk ↦ ?_)
    · obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hk)
      exact (masterPoly_factor_inv_four_pow hk1 (lt_of_le_of_lt hkn hnm)).2.1.le
    · obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hk)
      exact (masterPoly_factor_inv_four_pow hk1 (lt_of_le_of_lt hkn hnm)).2.2.trans (by norm_num)
  have hf1_nn : 0 ≤ (1 - (4 : ℝ) ^ 1 / (4 : ℝ) ^ m) / ((4 : ℝ) ^ 1 - 1) :=
    (masterPoly_factor_inv_four_pow le_rfl (lt_of_le_of_lt hn hnm)).2.1.le
  nlinarith

/-- Strict bound `|(masterPoly n).eval (4^m)⁻¹| < 1` for `1 ≤ n` and `n < m`. -/
theorem abs_masterPoly_eval_inv_four_pow_lt_one {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m) :
    |(masterPoly n).eval (((4 : ℝ) ^ m)⁻¹)| < 1 :=
  (abs_masterPoly_eval_inv_four_pow_le_third hn hnm).trans_lt (by norm_num)

private lemma masterNormFactor_mul_masterPoly_eq_prod_fin (n : ℕ) :
    Polynomial.C (masterNormFactor n) * masterPoly n =
      ∏ i : Fin n, (Polynomial.C (4 * (4 : ℝ) ^ (i : ℕ)) * Polynomial.X + (-1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [masterNormFactor_succ, masterPoly_succ, map_mul, Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hne : (4 : ℝ) ^ (n + 1) - 1 ≠ 0 := (four_pow_sub_one_pos (Nat.succ_pos n)).ne'
      have hcancel :
          Polynomial.C ((4 : ℝ) ^ (n + 1) - 1) * Polynomial.C (((4 : ℝ) ^ (n + 1) - 1)⁻¹) = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hne, map_one]
      calc (Polynomial.C (masterNormFactor n) * Polynomial.C ((4 : ℝ) ^ (n + 1) - 1)) *
            (masterPoly n * (Polynomial.C (((4 : ℝ) ^ (n + 1) - 1)⁻¹) *
              (Polynomial.C ((4 : ℝ) ^ (n + 1)) * Polynomial.X - 1)))
          = (Polynomial.C (masterNormFactor n) * masterPoly n) *
              ((Polynomial.C ((4 : ℝ) ^ (n + 1) - 1) *
                Polynomial.C (((4 : ℝ) ^ (n + 1) - 1)⁻¹)) *
                (Polynomial.C ((4 : ℝ) ^ (n + 1)) * Polynomial.X - 1)) := by ring
        _ = (∏ i : Fin n, (Polynomial.C (4 * (4 : ℝ) ^ (i : ℕ)) * Polynomial.X + (-1))) *
              (Polynomial.C (4 * (4 : ℝ) ^ n) * Polynomial.X + (-1)) := by
              rw [ih, hcancel, one_mul, pow_succ' 4 n, sub_eq_add_neg]

/-- Exact Vieta / elementary symmetric polynomial formula for the coefficients of `masterPoly n`:
`(∏_{k=1}^n (4^k - 1)) * [X^j] p_n(X) = (-1)^{n-j} * 4^j * e_j(1, 4, ..., 4^{n-1})`. -/
theorem masterNormFactor_mul_masterPoly_coeff (n j : ℕ) :
    masterNormFactor n * (masterPoly n).coeff j = (-1 : ℝ) ^ (n - j) * (4 : ℝ) ^ j *
      MvPolynomial.eval (fun k : Fin n ↦ (4 : ℝ) ^ (k : ℕ)) (MvPolynomial.esymm (Fin n) ℝ j) := by
  have hpoly := congr_arg (fun p : Polynomial ℝ ↦ p.coeff j)
    (masterNormFactor_mul_masterPoly_eq_prod_fin n)
  rw [Polynomial.coeff_C_mul] at hpoly
  rw [hpoly, Finset.prod_add, Polynomial.finsetSum_coeff]
  have hterm : ∀ t ∈ (Finset.univ : Finset (Fin n)).powerset,
      ((∏ i ∈ t, (Polynomial.C (4 * (4 : ℝ) ^ (i : ℕ)) * Polynomial.X)) *
          ∏ i ∈ (Finset.univ : Finset (Fin n)) \ t, (-1 : Polynomial ℝ)).coeff j =
        if t.card = j then
          (-1 : ℝ) ^ (n - j) * (4 : ℝ) ^ j * ∏ i ∈ t, (4 : ℝ) ^ (i : ℕ)
        else 0 := by
    intro t _
    have h1 :
        ∏ i ∈ t, (Polynomial.C (4 * (4 : ℝ) ^ (i : ℕ)) * Polynomial.X) =
          Polynomial.C ((4 : ℝ) ^ t.card * ∏ i ∈ t, (4 : ℝ) ^ (i : ℕ)) *
            Polynomial.X ^ t.card := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, Finset.prod_mul_distrib,
        Finset.prod_const]
    have hcard : ((Finset.univ : Finset (Fin n)) \ t).card = n - t.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ t), Finset.card_fin]
    have h2 : ∏ _i ∈ (Finset.univ : Finset (Fin n)) \ t, (-1 : Polynomial ℝ) =
        Polynomial.C ((-1 : ℝ) ^ (n - t.card)) := by
      rw [Finset.prod_const, hcard]; simp
    have hcomb : (Polynomial.C ((4 : ℝ) ^ t.card * ∏ i ∈ t, (4 : ℝ) ^ (i : ℕ)) *
          Polynomial.X ^ t.card) * Polynomial.C ((-1 : ℝ) ^ (n - t.card)) =
        Polynomial.C ((-1 : ℝ) ^ (n - t.card) * (4 : ℝ) ^ t.card *
          ∏ i ∈ t, (4 : ℝ) ^ (i : ℕ)) * Polynomial.X ^ t.card := by
      rw [mul_right_comm, ← map_mul]; ring_nf
    rw [h1, h2, hcomb, Polynomial.coeff_C_mul_X_pow]
    split_ifs <;> grind
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.powersetCard_eq_filter]
  simp_rw [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.eval_X, Finset.mul_sum]

/-! ### Continuous cotangent kernel `mulCot`, `cotBisectG`, and Maclaurin tail series -/

/-- Continuous extension of `x / tan x` (equivalently `x * cot x`) across `x = 0` with value `1`. -/
@[expose] noncomputable def mulCot (x : ℝ) : ℝ :=
  if x = 0 then 1 else x / Real.tan x

/-- Definitional unfolding of `mulCot`. -/
theorem mulCot_def (x : ℝ) : mulCot x = if x = 0 then 1 else x / Real.tan x :=
  rfl

@[simp, grind =]
theorem mulCot_zero : mulCot 0 = 1 := by
  simp [mulCot_def]

/-- Away from `0`, `mulCot x = x / tan x`. -/
theorem mulCot_of_ne_zero {x : ℝ} (hx : x ≠ 0) : mulCot x = x / Real.tan x := by
  simp [mulCot_def, hx]

/-- Away from `0`, `mulCot x = x * cot x`. -/
theorem mulCot_eq_mul_cot {x : ℝ} (hx : x ≠ 0) : mulCot x = x * Real.cot x := by
  rw [mulCot_of_ne_zero hx, div_eq_mul_inv, Real.tan_inv_eq_cot]

@[simp, grind =]
theorem mulCot_neg (x : ℝ) : mulCot (-x) = mulCot x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [mulCot_of_ne_zero (neg_ne_zero.mpr hx), mulCot_of_ne_zero hx, Real.tan_neg, neg_div_neg_eq]

/-- Maclaurin expansion of `1 - mulCot x` on the full disk `(-π, π)` including `x = 0`. -/
theorem hasSum_one_sub_mulCot {x : ℝ} (hx : |x| < π) :
    HasSum (fun k : ℕ ↦
        2 * (∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℝ) ^ (2 * (k + 1)))) / π ^ (2 * (k + 1)) *
          x ^ (2 * (k + 1)))
      (1 - mulCot x) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · convert hasSum_zero with k <;> simp
  · rw [mulCot_of_ne_zero hx0]
    exact hasSum_mul_cot hx0 hx

/-- Order-`n` Romberg-style cotangent combination
`g_n(x) = ∑_{k=0}^n ([X^k] p_n(X)) * mulCot (x / 2^k)`. -/
@[expose] noncomputable def cotBisectG (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (masterPoly n).coeff k * mulCot (x / (2 : ℝ) ^ k)

/-- Definitional unfolding of `cotBisectG`. -/
theorem cotBisectG_def (n : ℕ) (x : ℝ) :
    cotBisectG n x =
      ∑ k ∈ Finset.range (n + 1), (masterPoly n).coeff k * mulCot (x / (2 : ℝ) ^ k) := rfl

/-- Endpoint evaluation `cotBisectG n 0 = 1`. -/
@[simp, grind =]
theorem cotBisectG_zero (n : ℕ) : cotBisectG n 0 = 1 := by
  rw [cotBisectG_def]
  simp only [zero_div, mulCot_zero, mul_one]
  have heval :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (masterPoly_natDegree_le n)) (1 : ℝ)
  simpa using heval.symm.trans (masterPoly_eval_one n)

/-- Evenness `cotBisectG n (-x) = cotBisectG n x`. -/
@[simp, grind =]
theorem cotBisectG_neg (n : ℕ) (x : ℝ) : cotBisectG n (-x) = cotBisectG n x := by
  simp [cotBisectG_def, neg_div]

/-- Evaluation of `cotBisectG` away from `0` in terms of `(x / 2^k) / tan (x / 2^k)`. -/
theorem cotBisectG_of_ne_zero (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    cotBisectG n x = ∑ k ∈ Finset.range (n + 1),
      (masterPoly n).coeff k * ((x / (2 : ℝ) ^ k) / Real.tan (x / (2 : ℝ) ^ k)) :=
  Finset.sum_congr rfl fun k _ ↦ by rw [mulCot_of_ne_zero (div_ne_zero hx (by positivity))]

/-- Piecewise representation of `cotBisectG`. -/
theorem cotBisectG_eq_if (n : ℕ) (x : ℝ) :
    cotBisectG n x = if x = 0 then 1 else ∑ k ∈ Finset.range (n + 1),
      (masterPoly n).coeff k * ((x / (2 : ℝ) ^ k) / Real.tan (x / (2 : ℝ) ^ k)) := by
  rcases eq_or_ne x 0 with rfl | hx <;> simp [*, cotBisectG_of_ne_zero]

/-- Cotangent form `g_n(x) = x * ∑_{k=0}^n (A_k / 2^k) cot (x / 2^k)` away from `0`. -/
theorem cotBisectG_eq_mul_sum_cot (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    cotBisectG n x = x * ∑ k ∈ Finset.range (n + 1),
      ((masterPoly n).coeff k / (2 : ℝ) ^ k) * Real.cot (x / (2 : ℝ) ^ k) := by
  rw [cotBisectG_of_ne_zero n hx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [div_eq_mul_inv (x / (2 : ℝ) ^ k), Real.tan_inv_eq_cot]; ring

/-- Away from `0`, `cotBisectG 1` agrees with the degree-1 combination `deg1Comb`. -/
theorem cotBisectG_one_eq_deg1Comb {x : ℝ} (hx : x ≠ 0) : cotBisectG 1 x = deg1Comb x := by
  have hnorm : masterNormFactor 1 = 3 := by
    rw [masterNormFactor_succ, masterNormFactor_zero]; norm_num
  have hc0 : (masterPoly 1).coeff 0 = -1 / 3 := by
    have h := masterNormFactor_mul_masterPoly_coeff 1 0
    simp only [hnorm, Nat.sub_zero, pow_one, pow_zero, MvPolynomial.esymm_zero, map_one] at h
    linarith
  have hc1 : (masterPoly 1).coeff 1 = 4 / 3 := by
    have h := cotBisectG_zero 1
    rw [cotBisectG_def, Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [zero_div, mulCot_zero, mul_one, hc0] at h; linarith
  rw [cotBisectG_of_ne_zero 1 hx, Finset.sum_range_succ, Finset.sum_range_one, hc0, hc1,
    deg1Comb_def]
  simp only [pow_zero, pow_one, div_one]

/-- Away from `0`, `cotBisectG 2` agrees with the degree-2 combination `deg2Comb`. -/
theorem cotBisectG_two_eq_deg2Comb {x : ℝ} (hx : x ≠ 0) : cotBisectG 2 x = deg2Comb x := by
  have hnorm : masterNormFactor 2 = 45 := by
    rw [masterNormFactor_succ, masterNormFactor_succ, masterNormFactor_zero]; norm_num
  have hc0 : (masterPoly 2).coeff 0 = 1 / 45 := by
    have h := masterNormFactor_mul_masterPoly_coeff 2 0
    simp only [hnorm, Nat.sub_zero, MvPolynomial.esymm_zero, map_one] at h
    norm_num at h; linarith
  have hc1 : (masterPoly 2).coeff 1 = -20 / 45 := by
    have h := masterNormFactor_mul_masterPoly_coeff 2 1
    simp only [hnorm, MvPolynomial.esymm_one, Fin.sum_univ_two, map_add, MvPolynomial.eval_X,
      Fin.val_zero, Fin.val_one] at h
    norm_num at h; linarith
  have hc2 : (masterPoly 2).coeff 2 = 64 / 45 := by
    have h := cotBisectG_zero 2
    rw [cotBisectG_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [zero_div, mulCot_zero, mul_one, hc0, hc1] at h; linarith
  rw [cotBisectG_of_ne_zero 2 hx, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, hc0, hc1, hc2, deg2Comb_def]
  simp only [pow_zero, pow_one, div_one, show (2 : ℝ) ^ 2 = 4 by norm_num]; ring

private noncomputable def evenZeta (k : ℕ) : ℝ :=
  ∑' m : ℕ, (1 : ℝ) / ((m + 1 : ℝ) ^ (2 * (k + 1)))

private lemma summable_inv_nat_add_one_pow_even (k : ℕ) :
    Summable (fun m : ℕ ↦ (1 : ℝ) / ((m + 1 : ℝ) ^ (2 * (k + 1)))) := by
  have h : Summable (fun m : ℕ ↦ ((m : ℝ) ^ (2 * (k + 1)))⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by omega)
  exact ((summable_nat_add_iff 1).mpr h).congr fun m ↦ by
    push_cast
    rw [one_div]

private lemma evenZeta_pos (k : ℕ) : 0 < evenZeta k := by
  have hs := summable_inv_nat_add_one_pow_even k
  have h1 : (1 : ℝ) ≤ evenZeta k := by
    simpa [evenZeta] using hs.le_tsum 0 fun m _ ↦ by positivity
  linarith

private lemma hasSum_one_sub_cotBisectG_unshifted (n : ℕ) {x : ℝ} (hx : |x| < π) :
    HasSum (fun k : ℕ ↦ 2 * evenZeta k * (masterPoly n).eval (((4 : ℝ) ^ (k + 1))⁻¹) /
      π ^ (2 * (k + 1)) * x ^ (2 * (k + 1))) (1 - cotBisectG n x) := by
  have hscaled : ∀ j ∈ Finset.range (n + 1), HasSum (fun k : ℕ ↦ (masterPoly n).coeff j *
      (2 * evenZeta k / π ^ (2 * (k + 1)) * (((4 : ℝ) ^ (k + 1))⁻¹) ^ j * x ^ (2 * (k + 1))))
      ((masterPoly n).coeff j * (1 - mulCot (x / (2 : ℝ) ^ j))) := by
    intro j _
    have hxj : |x / (2 : ℝ) ^ j| < π := by
      rw [abs_div, abs_of_pos (by positivity : 0 < (2 : ℝ) ^ j)]
      exact (div_le_self (abs_nonneg x) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans_lt hx
    refine ((hasSum_one_sub_mulCot hxj).mul_left ((masterPoly n).coeff j)).congr_fun fun k ↦ ?_
    have hpow : ((2 : ℝ) ^ j) ^ (2 * (k + 1)) = ((4 : ℝ) ^ (k + 1)) ^ j := by
      rw [← pow_mul, mul_comm j, pow_mul, pow_mul]; norm_num
    rw [evenZeta, div_pow, hpow, div_eq_mul_inv (x ^ (2 * (k + 1))), inv_pow]; ring
  have hsum := hasSum_sum hscaled
  have hlim : ∑ j ∈ Finset.range (n + 1),
      (masterPoly n).coeff j * (1 - mulCot (x / (2 : ℝ) ^ j)) = 1 - cotBisectG n x := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, ← cotBisectG_def]
    have heval :=
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (masterPoly_natDegree_le n)) (1 : ℝ)
    rw [show ∑ j ∈ Finset.range (n + 1), (masterPoly n).coeff j = 1 by
      simpa using heval.symm.trans (masterPoly_eval_one n)]
  rw [hlim] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  have heval := Polynomial.eval_eq_sum_range'
    (Nat.lt_succ_of_le (masterPoly_natDegree_le n)) (((4 : ℝ) ^ (k + 1))⁻¹)
  symm
  calc ∑ j ∈ Finset.range (n + 1), (masterPoly n).coeff j *
          (2 * evenZeta k / π ^ (2 * (k + 1)) * (((4 : ℝ) ^ (k + 1))⁻¹) ^ j * x ^ (2 * (k + 1)))
      = (∑ j ∈ Finset.range (n + 1), (masterPoly n).coeff j * (((4 : ℝ) ^ (k + 1))⁻¹) ^ j) *
          (2 * evenZeta k / π ^ (2 * (k + 1)) * x ^ (2 * (k + 1))) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = 2 * evenZeta k * (masterPoly n).eval (((4 : ℝ) ^ (k + 1))⁻¹) /
          π ^ (2 * (k + 1)) * x ^ (2 * (k + 1)) := by rw [← heval]; ring

/-- Maclaurin tail series representation of `1 - cotBisectG n x` on `[0, π / 2]`: all terms of
degree `≤ 2n` vanish because `p_n(4^{-(k+1)}) = 0` for `k < n`, leaving only exponents
`2 * (n + k + 1)`. -/
theorem hasSum_one_sub_cotBisectG (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 (π / 2)) :
    HasSum (fun k : ℕ ↦ 2 * (∑' m : ℕ, (1 : ℝ) / ((m + 1 : ℝ) ^ (2 * (n + k + 1)))) *
      (masterPoly n).eval (((4 : ℝ) ^ (n + k + 1))⁻¹) /
        π ^ (2 * (n + k + 1)) * x ^ (2 * (n + k + 1))) (1 - cotBisectG n x) := by
  have hx_abs : |x| < π :=
    (abs_of_nonneg hx.1).trans_lt (hx.2.trans_lt (half_lt_self Real.pi_pos))
  have hzero : ∑ k ∈ Finset.range n, 2 * evenZeta k *
      (masterPoly n).eval (((4 : ℝ) ^ (k + 1))⁻¹) / π ^ (2 * (k + 1)) * x ^ (2 * (k + 1)) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [masterPoly_eval_inv_four_pow (Nat.succ_pos k) (Finset.mem_range.mp hk)]; ring
  have hshift := (hasSum_nat_add_iff' n).mpr (hasSum_one_sub_cotBisectG_unshifted n hx_abs)
  rw [hzero, sub_zero] at hshift
  exact hshift.congr_fun fun k ↦ by rw [add_comm k n, evenZeta]

/-! ### Parity-alternating strict monotonicity and endpoint bounds -/

/-- When `n` is even, `cotBisectG n` is strictly decreasing on `[0, π / 2]`. -/
theorem strictAntiOn_cotBisectG_of_even {n : ℕ} (hn : Even n) :
    StrictAntiOn (cotBisectG n) (Set.Icc 0 (π / 2)) := by
  intro x hx y hy hxy
  have hsx := hasSum_one_sub_cotBisectG n hx
  have hsy := hasSum_one_sub_cotBisectG n hy
  have hc_pos : ∀ k : ℕ,
      0 < 2 * (∑' m : ℕ, (1 : ℝ) / ((m + 1 : ℝ) ^ (2 * (n + k + 1)))) *
            (masterPoly n).eval (((4 : ℝ) ^ (n + k + 1))⁻¹) / π ^ (2 * (n + k + 1)) := by
    intro k
    have hp := (sign_masterPoly_eval_inv_four_pow (by omega : n < n + k + 1)).1 hn
    have hz : 0 < ∑' m : ℕ, (1 : ℝ) / ((m + 1 : ℝ) ^ (2 * (n + k + 1))) := evenZeta_pos (n + k)
    have hpi : 0 < π ^ (2 * (n + k + 1)) := pow_pos Real.pi_pos _
    exact div_pos (mul_pos (mul_pos two_pos hz) hp) hpi
  have hlt : 1 - cotBisectG n x < 1 - cotBisectG n y := by
    rw [← hsx.tsum_eq, ← hsy.tsum_eq]
    refine hsy.summable.tsum_lt_tsum_of_nonneg (i := 0)
      (fun k ↦ mul_nonneg (hc_pos k).le (pow_nonneg hx.1 _))
      (fun k ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hxy.le _) (hc_pos k).le)
      (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx.1 (by positivity)) (hc_pos 0))
  linarith

/-- When `n` is odd, `cotBisectG n` is strictly increasing on `[0, π / 2]`. -/
theorem strictMonoOn_cotBisectG_of_odd {n : ℕ} (hn : Odd n) :
    StrictMonoOn (cotBisectG n) (Set.Icc 0 (π / 2)) := by
  intro x hx y hy hxy
  have hsx := (hasSum_one_sub_cotBisectG n hx).neg
  have hsy := (hasSum_one_sub_cotBisectG n hy).neg
  have hc_pos : ∀ k : ℕ,
      0 < -(2 * (∑' m : ℕ, (1 : ℝ) / ((m + 1 : ℝ) ^ (2 * (n + k + 1)))) *
            (masterPoly n).eval (((4 : ℝ) ^ (n + k + 1))⁻¹) / π ^ (2 * (n + k + 1))) := by
    intro k
    have hp := (sign_masterPoly_eval_inv_four_pow (by omega : n < n + k + 1)).2 hn
    have hz : 0 < ∑' m : ℕ, (1 : ℝ) / ((m + 1 : ℝ) ^ (2 * (n + k + 1))) := evenZeta_pos (n + k)
    have hpi : 0 < π ^ (2 * (n + k + 1)) := pow_pos Real.pi_pos _
    rw [neg_pos]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos two_pos hz) hp) hpi
  have hlt : -(1 - cotBisectG n x) < -(1 - cotBisectG n y) := by
    rw [← hsx.tsum_eq, ← hsy.tsum_eq]
    refine hsy.summable.tsum_lt_tsum_of_nonneg (i := 0)
      (fun k ↦ by rw [← neg_mul]; exact mul_nonneg (hc_pos k).le (pow_nonneg hx.1 _))
      (fun k ↦ by
        rw [← neg_mul, ← neg_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hxy.le _) (hc_pos k).le)
      (by
        rw [← neg_mul, ← neg_mul]
        exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx.1 (by positivity)) (hc_pos 0))
  linarith

/-- Lower endpoint constant `K_low = min (g_n(0)) (g_n(π / 2))`. -/
@[expose] noncomputable def masterKLow (n : ℕ) : ℝ := min (cotBisectG n 0) (cotBisectG n (π / 2))

/-- Definitional unfolding of `masterKLow`. -/
theorem masterKLow_def (n : ℕ) : masterKLow n = min (cotBisectG n 0) (cotBisectG n (π / 2)) := rfl

/-- Upper endpoint constant `K_high = max (g_n(0)) (g_n(π / 2))`. -/
@[expose] noncomputable def masterKHigh (n : ℕ) : ℝ := max (cotBisectG n 0) (cotBisectG n (π / 2))

/-- Definitional unfolding of `masterKHigh`. -/
theorem masterKHigh_def (n : ℕ) : masterKHigh n = max (cotBisectG n 0) (cotBisectG n (π / 2)) :=
  rfl

/-- For even `n`, `masterKLow n = cotBisectG n (π / 2)` and `masterKHigh n = 1`. -/
theorem masterKLow_and_masterKHigh_of_even {n : ℕ} (hn : Even n) :
    masterKLow n = cotBisectG n (π / 2) ∧ masterKHigh n = 1 := by
  have hlt := strictAntiOn_cotBisectG_of_even hn
    (left_mem_Icc.mpr Real.pi_div_two_pos.le) (right_mem_Icc.mpr Real.pi_div_two_pos.le)
    Real.pi_div_two_pos
  rw [masterKLow_def, masterKHigh_def, min_eq_right hlt.le, max_eq_left hlt.le, cotBisectG_zero]
  exact ⟨rfl, rfl⟩

/-- For odd `n`, `masterKLow n = 1` and `masterKHigh n = cotBisectG n (π / 2)`. -/
theorem masterKLow_and_masterKHigh_of_odd {n : ℕ} (hn : Odd n) :
    masterKLow n = 1 ∧ masterKHigh n = cotBisectG n (π / 2) := by
  have hlt := strictMonoOn_cotBisectG_of_odd hn
    (left_mem_Icc.mpr Real.pi_div_two_pos.le) (right_mem_Icc.mpr Real.pi_div_two_pos.le)
    Real.pi_div_two_pos
  rw [masterKLow_def, masterKHigh_def, min_eq_left hlt.le, max_eq_right hlt.le, cotBisectG_zero]
  exact ⟨rfl, rfl⟩

/-- Strict interior enclosure `masterKLow n < cotBisectG n θ < masterKHigh n` on `(0, π / 2)`. -/
theorem masterKLow_lt_cotBisectG_and_lt_masterKHigh (n : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (π / 2)) :
    masterKLow n < cotBisectG n θ ∧ cotBisectG n θ < masterKHigh n := by
  have hm0 : (0 : ℝ) ∈ Set.Icc 0 (π / 2) := left_mem_Icc.mpr Real.pi_div_two_pos.le
  have hmθ : θ ∈ Set.Icc 0 (π / 2) := ⟨hθ.1.le, hθ.2.le⟩
  have hmpi : π / 2 ∈ Set.Icc 0 (π / 2) := right_mem_Icc.mpr Real.pi_div_two_pos.le
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨hlow, hhigh⟩ := masterKLow_and_masterKHigh_of_even hn
    rw [hlow, hhigh, ← cotBisectG_zero n]
    exact ⟨strictAntiOn_cotBisectG_of_even hn hmθ hmpi hθ.2,
      strictAntiOn_cotBisectG_of_even hn hm0 hmθ hθ.1⟩
  · obtain ⟨hlow, hhigh⟩ := masterKLow_and_masterKHigh_of_odd hn
    rw [hlow, hhigh, ← cotBisectG_zero n]
    exact ⟨strictMonoOn_cotBisectG_of_odd hn hm0 hmθ hθ.1,
      strictMonoOn_cotBisectG_of_odd hn hmθ hmpi hθ.2⟩

private lemma hasSum_masterKHigh_sub_masterKLow (n : ℕ) :
    HasSum (fun k : ℕ ↦ 2 * evenZeta (n + k) * |(masterPoly n).eval (((4 : ℝ) ^ (n + k + 1))⁻¹)| /
      (4 : ℝ) ^ (n + k + 1)) (masterKHigh n - masterKLow n) := by
  have hs := hasSum_one_sub_cotBisectG n (right_mem_Icc.mpr Real.pi_div_two_pos.le)
  have hterm_eq : ∀ (m : ℕ) (a : ℝ), a / (4 : ℝ) ^ m = a / π ^ (2 * m) * (π / 2) ^ (2 * m) := by
    intro m a
    have hpow : (π / 2) ^ (2 * m) / π ^ (2 * m) = 1 / (4 : ℝ) ^ m := by
      rw [← div_pow, show (π / 2) / π = (1 / 2 : ℝ) by field_simp [Real.pi_ne_zero], pow_mul,
        show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, one_div_pow]
    calc a / (4 : ℝ) ^ m = a * (1 / (4 : ℝ) ^ m) := by ring
      _ = a * ((π / 2) ^ (2 * m) / π ^ (2 * m)) := by rw [hpow]
      _ = _ := by ring
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨hlow, hhigh⟩ := masterKLow_and_masterKHigh_of_even hn
    rw [hlow, hhigh]
    refine hs.congr_fun fun k ↦ ?_
    rw [abs_of_pos ((sign_masterPoly_eval_inv_four_pow (by omega)).1 hn), evenZeta, Nat.add_assoc]
    exact hterm_eq _ _
  · obtain ⟨hlow, hhigh⟩ := masterKLow_and_masterKHigh_of_odd hn
    rw [hlow, hhigh]
    have hs' := hs.neg; rw [neg_sub] at hs'
    refine hs'.congr_fun fun k ↦ ?_
    rw [abs_of_neg ((sign_masterPoly_eval_inv_four_pow (by omega)).2 hn), evenZeta, Nat.add_assoc]
    linear_combination hterm_eq (n + (k + 1))
      (-2 * (∑' m : ℕ, (1 : ℝ) / ((m + 1 : ℝ) ^ (2 * (n + (k + 1))))) *
        (masterPoly n).eval (((4 : ℝ) ^ (n + (k + 1)))⁻¹))

private lemma evenZeta_le_pi_pow_four_div_ninety {r : ℕ} (hr : 1 ≤ r) :
    evenZeta r ≤ π ^ 4 / 90 := by
  have hz4 : HasSum (fun m : ℕ ↦ (1 : ℝ) / ((m + 1 : ℝ) ^ 4)) (π ^ 4 / 90) := by
    have hshift := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_four
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by omega : 4 ≠ 0), div_zero,
      sub_zero] at hshift
    refine hshift.congr_fun fun m ↦ ?_
    push_cast; rfl
  rw [evenZeta, ← hz4.tsum_eq]
  refine (summable_inv_nat_add_one_pow_even r).tsum_le_tsum (fun m ↦ ?_) hz4.summable
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hpow : ((m : ℝ) + 1) ^ 4 ≤ ((m : ℝ) + 1) ^ (2 * (r + 1)) :=
    pow_le_pow_right₀ hm1 (by omega)
  exact one_div_le_one_div_of_le (by positivity) hpow

private lemma hasSum_evenZeta_div_four_pow {n : ℕ} (hn : 1 ≤ n) :
    Summable (fun k : ℕ ↦
      (∑' m : ℕ, (1 : ℝ) / ((m + 1 : ℝ) ^ (2 * (n + k + 1)))) / (4 : ℝ) ^ (n + k + 1)) ∧
      (∑' k : ℕ,
          (∑' m : ℕ, (1 : ℝ) / ((m + 1 : ℝ) ^ (2 * (n + k + 1)))) / (4 : ℝ) ^ (n + k + 1)) ≤
        (π ^ 4 / 270) * (1 / (4 : ℝ) ^ n) := by
  have hgeom :
      HasSum (fun k : ℕ ↦ (π ^ 4 / 90) / (4 : ℝ) ^ (n + k + 1))
        ((π ^ 4 / 270) * (1 / (4 : ℝ) ^ n)) := by
    have hg := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)).mul_left ((π ^ 4 / 90) / (4 : ℝ) ^ (n + 1))
    convert hg using 1
    · ext k
      rw [show n + k + 1 = (n + 1) + k by omega, pow_add, one_div_pow]
      ring
    · rw [pow_succ]
      ring
  have hterm_le : ∀ k : ℕ,
      (∑' m : ℕ, (1 : ℝ) / ((m + 1 : ℝ) ^ (2 * (n + k + 1)))) / (4 : ℝ) ^ (n + k + 1) ≤
        (π ^ 4 / 90) / (4 : ℝ) ^ (n + k + 1) := by
    intro k
    have hz : evenZeta (n + k) ≤ π ^ 4 / 90 := evenZeta_le_pi_pow_four_div_ninety (by omega)
    rw [evenZeta, Nat.add_assoc] at hz
    exact div_le_div_of_nonneg_right hz (by positivity)
  have hsumm : Summable (fun k : ℕ ↦
      (∑' m : ℕ, (1 : ℝ) / ((m + 1 : ℝ) ^ (2 * (n + k + 1)))) / (4 : ℝ) ^ (n + k + 1)) := by
    refine hgeom.summable.of_nonneg_of_le (fun k ↦ ?_) hterm_le
    have hz : 0 ≤ evenZeta (n + k) := (evenZeta_pos (n + k)).le
    rw [evenZeta, Nat.add_assoc] at hz
    exact div_nonneg hz (by positivity)
  refine ⟨hsumm, ?_⟩
  rw [← hgeom.tsum_eq]
  exact hsumm.tsum_le_tsum hterm_le hgeom.summable

private lemma abs_cotBisectG_pi_div_two_sub_zero_eq (n : ℕ) :
    |cotBisectG n (π / 2) - cotBisectG n 0| = masterKHigh n - masterKLow n := by
  have hm0 : (0 : ℝ) ∈ Set.Icc 0 (π / 2) := left_mem_Icc.mpr Real.pi_div_two_pos.le
  have hmpi : π / 2 ∈ Set.Icc 0 (π / 2) := right_mem_Icc.mpr Real.pi_div_two_pos.le
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨hlow, hhigh⟩ := masterKLow_and_masterKHigh_of_even he
    have hlt := strictAntiOn_cotBisectG_of_even he hm0 hmpi Real.pi_div_two_pos
    rw [cotBisectG_zero] at hlt
    rw [hlow, hhigh, cotBisectG_zero, abs_of_nonpos (by linarith)]; ring
  · obtain ⟨hlow, hhigh⟩ := masterKLow_and_masterKHigh_of_odd ho
    have hlt := strictMonoOn_cotBisectG_of_odd ho hm0 hmpi Real.pi_div_two_pos
    rw [cotBisectG_zero] at hlt
    rw [hlow, hhigh, cotBisectG_zero, abs_of_nonneg (by linarith)]

/-- Endpoint difference bound `|g_n(π / 2) - g_n(0)| ≤ ∑_{k > n} ζ(2k) / 4^k` for `1 ≤ n`. -/
theorem abs_cotBisectG_pi_div_two_sub_zero_le {n : ℕ} (hn : 1 ≤ n) :
    |cotBisectG n (π / 2) - cotBisectG n 0| ≤
      ∑' k : ℕ,
        (∑' m : ℕ, (1 : ℝ) / ((m + 1 : ℝ) ^ (2 * (n + k + 1)))) / (4 : ℝ) ^ (n + k + 1) := by
  rw [abs_cotBisectG_pi_div_two_sub_zero_eq, ← (hasSum_masterKHigh_sub_masterKLow n).tsum_eq]
  refine (hasSum_masterKHigh_sub_masterKLow n).summable.tsum_le_tsum (fun k ↦ ?_)
    (hasSum_evenZeta_div_four_pow hn).1
  have hp := abs_masterPoly_eval_inv_four_pow_le_third hn (by omega : n < n + k + 1)
  have hnum : 2 * evenZeta (n + k) * |(masterPoly n).eval (((4 : ℝ) ^ (n + k + 1))⁻¹)| ≤
      evenZeta (n + k) := by nlinarith [evenZeta_pos (n + k)]
  simpa only [evenZeta, Nat.add_assoc] using
    div_le_div_of_nonneg_right hnum (by positivity : 0 ≤ (4 : ℝ) ^ (n + k + 1))

/-- Gap bound `masterKHigh n - masterKLow n < 1 / 4^n` for `1 ≤ n`. -/
theorem masterKHigh_sub_masterKLow_lt {n : ℕ} (hn : 1 ≤ n) :
    masterKHigh n - masterKLow n < 1 / (4 : ℝ) ^ n := by
  have hle : masterKHigh n - masterKLow n ≤ (π ^ 4 / 270) * (1 / (4 : ℝ) ^ n) := by
    rw [← abs_cotBisectG_pi_div_two_sub_zero_eq]
    exact (abs_cotBisectG_pi_div_two_sub_zero_le hn).trans (hasSum_evenZeta_div_four_pow hn).2
  have hpi4 : π ^ 4 / 270 < 1 := by
    have hp4 : π ^ 4 < (3.15 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by positivity)
    linarith [show (3.15 : ℝ) ^ 4 < 270 by norm_num]
  exact hle.trans_lt (by simpa only [one_mul] using
    mul_lt_mul_of_pos_right hpi4 (by positivity : 0 < 1 / (4 : ℝ) ^ n))

/-- Lower bound `1 - 1 / 4^n < masterKLow n` for `1 ≤ n`. -/
theorem one_sub_inv_four_pow_lt_masterKLow {n : ℕ} (hn : 1 ≤ n) :
    1 - 1 / (4 : ℝ) ^ n < masterKLow n := by
  have h1 : 1 ≤ masterKHigh n := by rw [masterKHigh_def, cotBisectG_zero]; exact le_max_left _ _
  linarith [masterKHigh_sub_masterKLow_lt hn]

/-- Strict positivity `0 < masterKLow n` for `1 ≤ n`. -/
theorem masterKLow_pos {n : ℕ} (hn : 1 ≤ n) : 0 < masterKLow n := by
  have hpow : (4 : ℝ) ≤ (4 : ℝ) ^ n := by simpa using pow_le_pow_right₀ (by norm_num) hn
  have hinv : 1 / (4 : ℝ) ^ n ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hpow
  linarith [one_sub_inv_four_pow_lt_masterKLow hn]

/-! ### Bisection sequence `cotBisectL`, `masterApprox`, and the generalized inequality -/

/-- Iterated half-angle cotangent bisection sequence `L_0(x) = 1`,
`L_{j+1}(x) = L_j(x) + √(x^2 + L_j(x)^2)`. -/
@[expose] noncomputable def cotBisectL : ℕ → ℝ → ℝ
  | 0, _ => 1
  | j + 1, x => cotBisectL j x + √(x ^ 2 + cotBisectL j x ^ 2)

/-- Definitional unfolding of `cotBisectL`. -/
theorem cotBisectL_def (j : ℕ) (x : ℝ) :
    cotBisectL j x =
      match j with
      | 0 => 1
      | j' + 1 => cotBisectL j' x + √(x ^ 2 + cotBisectL j' x ^ 2) := by
  cases j <;> rfl

@[simp, grind =]
theorem cotBisectL_zero (x : ℝ) : cotBisectL 0 x = 1 := rfl

@[simp, grind =]
theorem cotBisectL_succ (j : ℕ) (x : ℝ) :
    cotBisectL (j + 1) x = cotBisectL j x + √(x ^ 2 + cotBisectL j x ^ 2) := rfl

/-- `cotBisectL j x` is strictly positive (`1 ≤ cotBisectL j x`). -/
theorem cotBisectL_pos (j : ℕ) (x : ℝ) : 0 < cotBisectL j x := by
  induction j with
  | zero => simp
  | succ j ih => rw [cotBisectL_succ]; linarith [Real.sqrt_nonneg (x ^ 2 + cotBisectL j x ^ 2)]

@[simp, grind =]
theorem cotBisectL_neg (j : ℕ) (x : ℝ) : cotBisectL j (-x) = cotBisectL j x := by
  induction j with
  | zero => simp
  | succ j ih => simp [ih]

/-- Closed-form trigonometric evaluation `cotBisectL j x = x / tan (arctan x / 2^j)` for `0 < x`. -/
theorem cotBisectL_eq_mul_cot {x : ℝ} (hx : 0 < x) (j : ℕ) :
    cotBisectL j x = x / Real.tan (Real.arctan x / (2 : ℝ) ^ j) := by
  induction j with
  | zero => simp [Real.tan_arctan, div_self hx.ne']
  | succ j ih =>
      set θ : ℝ := Real.arctan x / (2 : ℝ) ^ j
      have hθ0 : 0 < θ := div_pos (Real.arctan_pos.mpr hx) (by positivity)
      have hθpi : θ < π :=
        (div_le_self (Real.arctan_pos.mpr hx).le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans_lt
          ((Real.arctan_lt_pi_div_two x).trans (half_lt_self Real.pi_pos))
      have hhalf : Real.arctan x / (2 : ℝ) ^ (j + 1) = θ / 2 := by simp only [θ, pow_succ, div_div]
      rw [cotBisectL_succ, ih, hhalf]
      have hx_mul := congr_arg (x * ·) (cot_half_eq hθ0 hθpi)
      simp only [mul_add, ← mul_div_assoc, mul_one] at hx_mul
      rw [hx_mul]; congr 1
      calc √(x ^ 2 + (x / Real.tan θ) ^ 2) = √(x ^ 2 * (1 + (1 / Real.tan θ) ^ 2)) := by
              congr 1; ring
        _ = x * √(1 + (1 / Real.tan θ) ^ 2) := by
              rw [Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]

/-- Unscaled rational-radical expression
`a_n(x) = x * (∑_{j=0}^n (-1)^{n-j} * L_j(x) * 2^j * e_j(1, 4, ..., 4^{n-1}))⁻¹`. -/
@[expose] noncomputable def masterApproxUnscaled (n : ℕ) (x : ℝ) : ℝ :=
  x * (∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - j) * cotBisectL j x * (2 : ℝ) ^ j *
    MvPolynomial.eval (fun k : Fin n ↦ (4 : ℝ) ^ (k : ℕ)) (MvPolynomial.esymm (Fin n) ℝ j))⁻¹

/-- Definitional unfolding of `masterApproxUnscaled`. -/
theorem masterApproxUnscaled_def (n : ℕ) (x : ℝ) :
    masterApproxUnscaled n x = x * (∑ j ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ (n - j) * cotBisectL j x * (2 : ℝ) ^ j *
        MvPolynomial.eval (fun k : Fin n ↦ (4 : ℝ) ^ (k : ℕ))
          (MvPolynomial.esymm (Fin n) ℝ j))⁻¹ := rfl

@[simp, grind =]
theorem masterApproxUnscaled_zero (n : ℕ) : masterApproxUnscaled n 0 = 0 := by
  simp [masterApproxUnscaled_def]

@[simp, grind =]
theorem masterApproxUnscaled_neg (n : ℕ) (x : ℝ) :
    masterApproxUnscaled n (-x) = -masterApproxUnscaled n x := by
  simp [masterApproxUnscaled_def, neg_mul]

/-- Normalized order-`n` rational-radical arctangent approximant
`(∏_{k=1}^n (4^k - 1)) * masterApproxUnscaled n x`. -/
@[expose] noncomputable def masterApprox (n : ℕ) (x : ℝ) : ℝ :=
  masterNormFactor n * masterApproxUnscaled n x

/-- Definitional unfolding of `masterApprox`. -/
theorem masterApprox_def (n : ℕ) (x : ℝ) :
    masterApprox n x = masterNormFactor n * masterApproxUnscaled n x := rfl

@[simp, grind =]
theorem masterApprox_zero (n : ℕ) : masterApprox n 0 = 0 := by simp [masterApprox_def]

@[simp, grind =]
theorem masterApprox_neg (n : ℕ) (x : ℝ) : masterApprox n (-x) = -masterApprox n x := by
  simp [masterApprox_def]

private lemma masterApprox_denom_eq (n : ℕ) {x : ℝ} (hx : 0 < x) :
    ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - j) * cotBisectL j x * (2 : ℝ) ^ j *
        MvPolynomial.eval (fun k : Fin n ↦ (4 : ℝ) ^ (k : ℕ)) (MvPolynomial.esymm (Fin n) ℝ j) =
      (x / Real.arctan x) * masterNormFactor n * cotBisectG n (Real.arctan x) := by
  set θ : ℝ := Real.arctan x
  have hθ0 : 0 < θ := Real.arctan_pos.mpr hx
  rw [cotBisectG_of_ne_zero n hθ0.ne', Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [cotBisectL_eq_mul_cot hx j]
  have h4 : (4 : ℝ) ^ j = (2 : ℝ) ^ j * (2 : ℝ) ^ j := by rw [← mul_pow]; norm_num
  have h2ne : (2 : ℝ) ^ j ≠ 0 := by positivity
  calc (-1 : ℝ) ^ (n - j) * (x / Real.tan (θ / (2 : ℝ) ^ j)) * (2 : ℝ) ^ j *
        MvPolynomial.eval (fun k : Fin n ↦ (4 : ℝ) ^ (k : ℕ)) (MvPolynomial.esymm (Fin n) ℝ j)
      = ((-1 : ℝ) ^ (n - j) * (4 : ℝ) ^ j *
          MvPolynomial.eval (fun k : Fin n ↦ (4 : ℝ) ^ (k : ℕ)) (MvPolynomial.esymm (Fin n) ℝ j)) *
          ((x / θ) * ((θ / (2 : ℝ) ^ j) / Real.tan (θ / (2 : ℝ) ^ j))) := by
            rw [h4]; field_simp [hθ0.ne', h2ne]
    _ = x / θ * masterNormFactor n *
          ((masterPoly n).coeff j * ((θ / (2 : ℝ) ^ j) / Real.tan (θ / (2 : ℝ) ^ j))) := by
            rw [← masterNormFactor_mul_masterPoly_coeff n j]; ring

private lemma cotBisectG_pos_of_mem_Ioo (n : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (π / 2)) :
    0 < cotBisectG n θ := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [cotBisectG_of_ne_zero 0 hθ.1.ne', Finset.sum_range_one, masterPoly_zero]
    simp only [AddMonoidAlgebra.coeff_one_zero, one_mul, pow_zero, div_one]
    exact div_pos hθ.1 (Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2)
  · exact (masterKLow_pos (Nat.one_le_iff_ne_zero.mpr hn0)).trans
      (masterKLow_lt_cotBisectG_and_lt_masterKHigh n hθ).1

/-- Strict positivity `0 < masterApprox n x` for every `n : ℕ` and `0 < x`. -/
theorem masterApprox_pos (n : ℕ) {x : ℝ} (hx : 0 < x) : 0 < masterApprox n x := by
  have hθ : Real.arctan x ∈ Set.Ioo 0 (π / 2) :=
    ⟨Real.arctan_pos.mpr hx, Real.arctan_lt_pi_div_two x⟩
  have hg : 0 < cotBisectG n (Real.arctan x) := cotBisectG_pos_of_mem_Ioo n hθ
  have hnorm : 0 < masterNormFactor n := masterNormFactor_pos n
  rw [masterApprox_def, masterApproxUnscaled_def, masterApprox_denom_eq n hx]
  positivity

/-- Exact bridge identity `arctan x = cotBisectG n (arctan x) * masterApprox n x` for `0 < x`. -/
theorem arctan_eq_cotBisectG_mul_masterApprox (n : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.arctan x = cotBisectG n (Real.arctan x) * masterApprox n x := by
  have hθ : Real.arctan x ∈ Set.Ioo 0 (π / 2) :=
    ⟨Real.arctan_pos.mpr hx, Real.arctan_lt_pi_div_two x⟩
  have hg : cotBisectG n (Real.arctan x) ≠ 0 := (cotBisectG_pos_of_mem_Ioo n hθ).ne'
  have hnorm : masterNormFactor n ≠ 0 := masterNormFactor_ne_zero n
  rw [masterApprox_def, masterApproxUnscaled_def, masterApprox_denom_eq n hx]
  field_simp [hx.ne', hθ.1.ne', hnorm, hg]

/-- At order `n = 2`, `masterApprox 2 x = 45 * deg2Kernel x` for `0 < x`. -/
theorem masterApprox_two_eq_mul_deg2Kernel {x : ℝ} (hx : 0 < x) :
    masterApprox 2 x = 45 * deg2Kernel x := by
  have hθ : Real.arctan x ∈ Set.Ioo 0 (π / 2) :=
    ⟨Real.arctan_pos.mpr hx, Real.arctan_lt_pi_div_two x⟩
  have hg_pos : 0 < cotBisectG 2 (Real.arctan x) := cotBisectG_pos_of_mem_Ioo 2 hθ
  have h1 := arctan_eq_cotBisectG_mul_masterApprox 2 hx
  have h2 := deg2Comb_arctan_eq hx
  rw [← cotBisectG_two_eq_deg2Comb hθ.1.ne'] at h2
  have hk_ne : 45 * deg2Kernel x ≠ 0 := (mul_pos (by norm_num) (deg2Kernel_pos hx)).ne'
  exact mul_left_cancel₀ hg_pos.ne' (h1.symm.trans ((eq_div_iff hk_ne).mp h2).symm)

/-- **Theorem 3** (`main.tex:123-135`, label: `master`, arbitrary-order generalized Shafer--Fink
double inequality): for every `1 ≤ n` and `0 < x`,
`masterKLow n * masterApprox n x < arctan x < masterKHigh n * masterApprox n x` with gap
`masterKHigh n - masterKLow n < 1 / 4^n`. -/
theorem daurizio_master_lt {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    masterKLow n * masterApprox n x < Real.arctan x ∧
      Real.arctan x < masterKHigh n * masterApprox n x ∧
        masterKHigh n - masterKLow n < 1 / (4 : ℝ) ^ n := by
  have hθ : Real.arctan x ∈ Set.Ioo 0 (π / 2) :=
    ⟨Real.arctan_pos.mpr hx, Real.arctan_lt_pi_div_two x⟩
  obtain ⟨hlow, hhigh⟩ := masterKLow_lt_cotBisectG_and_lt_masterKHigh n hθ
  have hapos : 0 < masterApprox n x := masterApprox_pos n hx
  rw [arctan_eq_cotBisectG_mul_masterApprox n hx]
  exact ⟨mul_lt_mul_of_pos_right hlow hapos, mul_lt_mul_of_pos_right hhigh hapos,
    masterKHigh_sub_masterKLow_lt hn⟩

/-! ### Cotangent sum identity, parity-repaired bounds, and `n = 1` counterexamples -/

/-- Away from `0`, the elementary symmetric cotangent sum equals
`masterNormFactor n * cotBisectG n x`. -/
theorem cotBisect_sum_eq_mul_cotBisectG (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    x * ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - j) * Real.cot (x / (2 : ℝ) ^ j) * (2 : ℝ) ^ j *
        MvPolynomial.eval (fun k : Fin n ↦ (4 : ℝ) ^ (k : ℕ)) (MvPolynomial.esymm (Fin n) ℝ j) =
      masterNormFactor n * cotBisectG n x := by
  rw [cotBisectG_eq_mul_sum_cot n hx, Finset.mul_sum, ← mul_assoc, mul_comm (masterNormFactor n),
    mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h4 : (4 : ℝ) ^ j = (2 : ℝ) ^ j * (2 : ℝ) ^ j := by rw [← mul_pow]; norm_num
  have h2ne : (2 : ℝ) ^ j ≠ 0 := by positivity
  calc x * ((-1 : ℝ) ^ (n - j) * Real.cot (x / (2 : ℝ) ^ j) * (2 : ℝ) ^ j *
          MvPolynomial.eval (fun k : Fin n ↦ (4 : ℝ) ^ (k : ℕ)) (MvPolynomial.esymm (Fin n) ℝ j))
      = ((-1 : ℝ) ^ (n - j) * (4 : ℝ) ^ j *
          MvPolynomial.eval (fun k : Fin n ↦ (4 : ℝ) ^ (k : ℕ)) (MvPolynomial.esymm (Fin n) ℝ j)) *
          (x * Real.cot (x / (2 : ℝ) ^ j) / (2 : ℝ) ^ j) := by rw [h4]; field_simp [h2ne]
    _ = x * (masterNormFactor n * ((masterPoly n).coeff j / (2 : ℝ) ^ j *
          Real.cot (x / (2 : ℝ) ^ j))) := by
            rw [← masterNormFactor_mul_masterPoly_coeff n j]; ring

/-- For even `n` and `x ∈ (0, π / 2]`, the elementary symmetric cotangent sum is bounded above by
`masterNormFactor n = ∏_{k=1}^n (4^k - 1)`. -/
theorem cotBisect_sum_le_masterNormFactor_of_even {n : ℕ} (hn : Even n) {x : ℝ}
    (hx : x ∈ Set.Ioc 0 (π / 2)) :
    x * ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - j) * Real.cot (x / (2 : ℝ) ^ j) * (2 : ℝ) ^ j *
        MvPolynomial.eval (fun k : Fin n ↦ (4 : ℝ) ^ (k : ℕ)) (MvPolynomial.esymm (Fin n) ℝ j) ≤
      masterNormFactor n := by
  rw [cotBisect_sum_eq_mul_cotBisectG n hx.1.ne']
  have hlt := strictAntiOn_cotBisectG_of_even hn
    (left_mem_Icc.mpr Real.pi_div_two_pos.le) ⟨hx.1.le, hx.2⟩ hx.1
  rw [cotBisectG_zero] at hlt
  nlinarith [masterNormFactor_pos n]

/-- For odd `n` and `x ∈ (0, π / 2]`, the elementary symmetric cotangent sum is bounded below by
`masterNormFactor n = ∏_{k=1}^n (4^k - 1)`. -/
theorem masterNormFactor_le_cotBisect_sum_of_odd {n : ℕ} (hn : Odd n) {x : ℝ}
    (hx : x ∈ Set.Ioc 0 (π / 2)) :
    masterNormFactor n ≤
      x * ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - j) * Real.cot (x / (2 : ℝ) ^ j) *
        (2 : ℝ) ^ j * MvPolynomial.eval (fun k : Fin n ↦ (4 : ℝ) ^ (k : ℕ))
          (MvPolynomial.esymm (Fin n) ℝ j) := by
  rw [cotBisect_sum_eq_mul_cotBisectG n hx.1.ne']
  have hlt := strictMonoOn_cotBisectG_of_odd hn
    (left_mem_Icc.mpr Real.pi_div_two_pos.le) ⟨hx.1.le, hx.2⟩ hx.1
  rw [cotBisectG_zero] at hlt
  nlinarith [masterNormFactor_pos n]

/-- Counterexample at `n = 1, x = 1` showing that the unscaled expression `masterApproxUnscaled`
does not satisfy the double inequality without the factor `masterNormFactor n`. -/
theorem not_daurizio_master_unscaled_at_one :
    ¬ (masterKLow 1 * masterApproxUnscaled 1 1 < Real.arctan 1 ∧
        Real.arctan 1 < masterKHigh 1 * masterApproxUnscaled 1 1) := by
  rintro ⟨_, hhigh⟩
  have hkh : masterKHigh 1 = π / 3 := by
    rw [(masterKLow_and_masterKHigh_of_odd odd_one).2,
      cotBisectG_one_eq_deg1Comb Real.pi_div_two_pos.ne', deg1Comb_pi_div_two]
  have hu : masterApproxUnscaled 1 1 = 1 / (1 + 2 * √2) := by
    rw [masterApproxUnscaled_def, Finset.sum_range_succ, Finset.sum_range_one, one_mul, ← one_div]
    simp only [Nat.sub_self, Nat.sub_zero, pow_one, pow_zero, MvPolynomial.esymm_zero, map_one,
      MvPolynomial.esymm_one, Fin.sum_univ_one, MvPolynomial.eval_X, cotBisectL_zero,
      cotBisectL_succ]
    congr 1; norm_num; ring
  rw [Real.arctan_one, hkh, hu] at hhigh
  have hsqrt2 : (1 : ℝ) < √2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have hinv : 1 / (1 + 2 * √2) < 1 / 3 := one_div_lt_one_div_of_lt zero_lt_three (by linarith)
  have hlt : π / 3 * (1 / (1 + 2 * √2)) < π / 9 := by
    linarith [mul_lt_mul_of_pos_left hinv (by positivity : 0 < π / 3)]
  linarith [Real.pi_pos]

/-- Counterexample at `n = 1, x = π / 2` showing that the elementary symmetric cotangent sum
exceeds `masterNormFactor 1 = 3` (`π > 3`), refuting the `≤` direction for odd `n`. -/
theorem not_cotBisect_sum_le_masterNormFactor_at_one :
    ¬ ((π / 2) * ∑ j ∈ Finset.range (1 + 1),
        (-1 : ℝ) ^ (1 - j) * Real.cot ((π / 2) / (2 : ℝ) ^ j) * (2 : ℝ) ^ j *
          MvPolynomial.eval (fun k : Fin 1 ↦ (4 : ℝ) ^ (k : ℕ))
            (MvPolynomial.esymm (Fin 1) ℝ j) ≤ masterNormFactor 1) := by
  rw [cotBisect_sum_eq_mul_cotBisectG 1 Real.pi_div_two_pos.ne',
    cotBisectG_one_eq_deg1Comb Real.pi_div_two_pos.ne', deg1Comb_pi_div_two]
  have hnorm1 : masterNormFactor 1 = 3 := by
    rw [masterNormFactor_succ, masterNormFactor_zero]; norm_num
  rw [hnorm1]
  linarith [Real.pi_gt_three]

end Papers.arxiv_1304_0753
