module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dae San Kim and Taekyun Kim, "A Note on Symmetric properties of the multiple q-Euler zeta
functions and higher-order q-Euler polynomials", arXiv:1312.6977v1,
https://arxiv.org/abs/1312.6977v1.
Original paper copyright (c) 2013 Dae San Kim and Taekyun Kim, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6 of
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_1312_6977.Symmetry

/-!
# Source Statement Counterexamples for `arXiv:1312.6977v1`

Compiling counterexamples on $\mathbb{C}$ and $\mathbb{R}$ verifying the exact discrepancies
documented in `Papers/arxiv_1312_6977/README.md` (`## Formalization Notes`) under the paper's own
standing assumptions ($\lVert q \rVert < 1$, odd $a, b \in \mathbb{N}$, and $x \in \mathbb{R}
\setminus \mathbb{Z}_{\le 0}$):

1. **Eq. (4) line 84 (`eq4_literal_false`)**: Replacing $\binom{m + r - 1}{m}$ by the
   $q$-binomial coefficient $\binom{m + r - 1}{m}_q$ fails at $r = 2$, $q = 1/2$, $s = 0$, $x = 1$.
2. **Eqs. (6)–(8) lines 118, 126, 135 (`eq6_eq7_eq8_literal_false`)**: The denominator
   $\sum_{l=1}^r (x + n_l)$ inserts an extra factor $r$ on $x$ relative to
   $x + \sum_{l=1}^r n_l$, failing at $r = 2$, $a = 1$, $b = 1$, $q = 1/2$, $s = -1$, $x = 1$.
3. **Unrestricted complex-branch symmetry (`thm1_unrestricted_q_false`,
   `thm2_unrestricted_q_false`, `thm3_unrestricted_q_false`)**: Under unrestricted
   $\lVert q \rVert < 1$ without the principal-branch sector restriction
   $-\pi / \max(a, b) < \arg(q) \le \pi / \max(a, b)$, the power identity
   $(q^a)^w = q^{a w}$ fails for negative/non-sector complex $q$ (witnessed at $q = -1/2$,
   $a = 3$, $b = 1$, $r = 1$, $n = 1$, $s = -1$, $x = 1$ for Theorems 1–2, and $x = 1/2$ for the
   binomial-power-sum symmetry identity).
4. **Literal Eq. (11) base $q$ in Eqs. (12)–(13) and Theorem 3 (`eq12_literal_S_false`,
   `thm3_literal_S_false`)**: Using the literal right-hand side of Eq. (11) with base $q$ instead
   of $q^b$ / $q^a$ yields false values in Eq. (12) at $n = 0, r = 1, a = 3, b = 3, q = 1/2$ and
   in the binomial-power-sum symmetry identity at $n = 1, r = 1, a = 3, b = 5, q = 1/2, x = 1$.

## Main declarations

* `Papers.arxiv_1312_6977.eq4_literal_false`
* `Papers.arxiv_1312_6977.eq6_eq7_eq8_literal_false`
* `Papers.arxiv_1312_6977.thm1_unrestricted_q_false`
* `Papers.arxiv_1312_6977.thm2_unrestricted_q_false`
* `Papers.arxiv_1312_6977.thm3_unrestricted_q_false`
* `Papers.arxiv_1312_6977.eq12_literal_S_false`
* `Papers.arxiv_1312_6977.thm3_literal_S_false`

## Source correspondence

* `main.tex` (`arXiv:1312.6977v1`, `2013-12-25`):
  - Section 1, Eq. (4) (line 84): `Papers.arxiv_1312_6977.eq4_literal_false`.
  - Section 2, Eqs. (6)–(8) (lines 118, 126, 135):
    `Papers.arxiv_1312_6977.eq6_eq7_eq8_literal_false`.
  - Section 2, Theorem 1 (lines 141–149): `Papers.arxiv_1312_6977.thm1_unrestricted_q_false`.
  - Section 2, Theorem 2 (lines 154–163): `Papers.arxiv_1312_6977.thm2_unrestricted_q_false`.
  - Section 2, Eqs. (11)–(13) and Theorem 3 (lines 182–212):
    `Papers.arxiv_1312_6977.eq12_literal_S_false`,
    `Papers.arxiv_1312_6977.thm3_literal_S_false`,
    `Papers.arxiv_1312_6977.thm3_unrestricted_q_false`.

## Formalization notes

All items here are compiling formal counterexamples matching `Papers/arxiv_1312_6977/README.md`
(`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1312_6977

open Finset
open scoped BigOperators

/-! ### Helper exact formulas and equivalences -/

private lemma qNumber_two_eq (q : ℂ) (hq : ‖q‖ < 1) :
    QCalculus.qNumber q 2 = 1 + q := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hq
  rw [QCalculus.qNumber_def, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
    show 1 - q ^ 2 = (1 - q) * (1 + q) by ring, mul_div_cancel_left₀ _ h1q]

private lemma sum_fin_one_fin {M : Type*} [AddCommMonoid M] (a : ℕ) (f : Fin a → M) :
    (∑ j : Fin 1 → Fin a, f (j 0)) = ∑ k : Fin a, f k := by
  let e : (Fin 1 → Fin a) ≃ Fin a :=
    ⟨fun j ↦ j 0, fun k _ ↦ k, fun j ↦ funext fun l ↦ by fin_cases l; rfl, fun _ ↦ rfl⟩
  exact Fintype.sum_equiv e _ f fun _ ↦ rfl

private lemma tsum_qNumber_neg_one_pow {q : ℂ} (hq : ‖q‖ < 1) (x : ℂ) :
    (∑' m : ℕ, (-q) ^ m * QCalculus.qNumber q ((m : ℂ) + x)) =
      1 / (1 - q) * ((1 + q)⁻¹ - q ^ x * (1 + q ^ 2)⁻¹) := by
  have hnorm1 : ‖-q‖ < 1 := by simpa using hq
  have hnorm2 : ‖-(q ^ 2)‖ < 1 := by
    rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hs1 : Summable fun m : ℕ ↦ (-q) ^ m := summable_geometric_of_norm_lt_one hnorm1
  have hs2 : Summable fun m : ℕ ↦ q ^ x * (-(q ^ 2)) ^ m :=
    (summable_geometric_of_norm_lt_one hnorm2).mul_left _
  have ht : ∀ m : ℕ, (-q) ^ m * QCalculus.qNumber q ((m : ℂ) + x) =
      (1 - q)⁻¹ * ((-q) ^ m - q ^ x * (-(q ^ 2)) ^ m) := by
    intro m
    by_cases hq0 : q = 0
    · subst hq0
      cases m with
      | zero =>
        by_cases hx : x = 0 <;> simp [QCalculus.qNumber_def, hx]
      | succ m => simp
    · rw [QCalculus.qNumber_def, Complex.cpow_add _ _ hq0, Complex.cpow_natCast,
        show (-q) ^ m * ((1 - q ^ m * q ^ x) / (1 - q)) =
          (1 - q)⁻¹ * ((-q) ^ m - q ^ x * ((-q) ^ m * q ^ m)) by ring,
        ← mul_pow, show -q * q = -(q ^ 2) by ring]
  simp_rw [ht, tsum_mul_left, hs1.tsum_sub hs2, tsum_mul_left, tsum_geometric_of_norm_lt_one hnorm1,
    tsum_geometric_of_norm_lt_one hnorm2]
  have h2 : (1 : ℂ) - -q = 1 + q := by ring
  have h3 : (1 : ℂ) - -(q ^ 2) = 1 + q ^ 2 := by ring
  rw [h2, h3, one_div]

private lemma qEulerPoly_one_one_eq {q : ℂ} (hq : ‖q‖ < 1) (x : ℂ) :
    qEulerPoly 1 1 q x = (1 - ((1 + q) / (1 + q ^ 2)) * q ^ x) / (1 - q) := by
  rw [qEulerPoly_eq_tsum 1 1 hq x, qNumber_two_eq q hq, pow_one]
  have hsimp : (∑' m : ℕ, (Nat.choose (m + 1 - 1) m : ℂ) * (-q) ^ m *
      QCalculus.qNumber q ((m : ℂ) + x) ^ 1) =
      ∑' m : ℕ, (-q) ^ m * QCalculus.qNumber q ((m : ℂ) + x) := by
    refine tsum_congr fun m ↦ ?_
    simp
  rw [hsimp, tsum_qNumber_neg_one_pow hq x]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hq
  have h1pq : 1 + q ≠ 0 := fun h ↦ by
    have hqn : q = -1 := eq_neg_of_add_eq_zero_right h
    rw [hqn, norm_neg, norm_one] at hq
    exact lt_irrefl 1 hq
  have h1pq2 : 1 + q ^ 2 ≠ 0 := fun h ↦ by
    have hqn : q ^ 2 = -1 := eq_neg_of_add_eq_zero_right h
    have hn : ‖q ^ 2‖ = 1 := by rw [hqn, norm_neg, norm_one]
    rw [norm_pow] at hn
    have hlt : ‖q‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
    linarith
  field_simp [h1q, h1pq, h1pq2]

private lemma neg_eighth_cpow_neg_im {w : ℝ} (hw1 : 1 < w) (hw2 : w < 2) :
    (((-1 / 2 : ℂ) ^ 3) ^ (w : ℂ)).im < 0 := by
  have hval : ((-1 / 2 : ℂ) ^ 3) = (((-1 / 8 : ℝ) : ℂ)) := by push_cast; ring
  have h0 : (((-1 / 8 : ℝ) : ℂ)) ≠ 0 := by norm_num
  have harg : (((-1 / 8 : ℝ) : ℂ)).arg = Real.pi := Complex.arg_ofReal_of_neg (by norm_num)
  rw [hval, Complex.cpow_def_of_ne_zero h0, Complex.exp_im]
  have him : (Complex.log (((-1 / 8 : ℝ) : ℂ)) * (w : ℂ)).im = Real.pi * w := by
    simp only [Complex.mul_im, Complex.log_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_add, harg]
  rw [him]
  have hsin : Real.sin (Real.pi * w) < 0 := by
    have h1 : Real.pi < Real.pi * w := lt_mul_of_one_lt_right Real.pi_pos hw1
    have h2 : Real.pi * w < Real.pi * 2 := mul_lt_mul_of_pos_left hw2 Real.pi_pos
    have hpos : 0 < Real.sin (Real.pi * w - Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at hpos
    linarith
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) hsin

private lemma neg_eighth_cpow_one_half_eq :
    ((-1 / 2 : ℂ) ^ 3) ^ (1 / 2 : ℂ) = (Real.sqrt (1 / 8) : ℂ) * Complex.I := by
  have hval : ((-1 / 2 : ℂ) ^ 3) = (((-1 / 8 : ℝ) : ℂ)) := by push_cast; ring
  have h0 : (((-1 / 8 : ℝ) : ℂ)) ≠ 0 := by norm_num
  have harg : (((-1 / 8 : ℝ) : ℂ)).arg = Real.pi := Complex.arg_ofReal_of_neg (by norm_num)
  rw [hval, Complex.cpow_def_of_ne_zero h0, Complex.exp_eq_exp_re_mul_sin_add_cos]
  have hre : (Complex.log (((-1 / 8 : ℝ) : ℂ)) * (1 / 2 : ℂ)).re = Real.log (1 / 8) / 2 := by
    rw [Complex.mul_re]
    simp only [Complex.log_re, Complex.norm_real, Real.norm_eq_abs,
      Complex.div_ofNat_re, Complex.one_re, Complex.log_im,
      Complex.div_ofNat_im, Complex.one_im]
    norm_num
    ring
  have him : (Complex.log (((-1 / 8 : ℝ) : ℂ)) * (1 / 2 : ℂ)).im = Real.pi / 2 := by
    rw [Complex.mul_im]
    simp only [Complex.log_re, Complex.norm_real, Real.norm_eq_abs,
      Complex.div_ofNat_im, Complex.one_im, Complex.log_im, harg,
      Complex.div_ofNat_re, Complex.one_re]
    norm_num
    ring
  rw [hre, him, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hexp : Real.exp (Real.log (1 / 8) / 2) = Real.sqrt (1 / 8) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num), mul_one_div]
  rw [← Complex.ofReal_exp, hexp]
  push_cast
  ring

private lemma neg_half_cpow_three_halves_eq :
    (-1 / 2 : ℂ) ^ (3 / 2 : ℂ) = -(Real.sqrt (1 / 8) : ℂ) * Complex.I := by
  have hval : (-1 / 2 : ℂ) = (((-1 / 2 : ℝ) : ℂ)) := by push_cast; rfl
  have h0 : (((-1 / 2 : ℝ) : ℂ)) ≠ 0 := by norm_num
  have harg : (((-1 / 2 : ℝ) : ℂ)).arg = Real.pi := Complex.arg_ofReal_of_neg (by norm_num)
  rw [hval, Complex.cpow_def_of_ne_zero h0, Complex.exp_eq_exp_re_mul_sin_add_cos]
  have hre : (Complex.log (((-1 / 2 : ℝ) : ℂ)) * (3 / 2 : ℂ)).re =
      3 / 2 * Real.log (1 / 2) := by
    rw [Complex.mul_re]
    simp only [Complex.log_re, Complex.norm_real, Real.norm_eq_abs,
      Complex.div_ofNat_re, Complex.log_im, Complex.div_ofNat_im]
    norm_num
    ring
  have him : (Complex.log (((-1 / 2 : ℝ) : ℂ)) * (3 / 2 : ℂ)).im = Real.pi + Real.pi / 2 := by
    rw [Complex.mul_im]
    simp only [Complex.log_re, Complex.norm_real, Real.norm_eq_abs,
      Complex.div_ofNat_im, Complex.log_im, harg, Complex.div_ofNat_re]
    norm_num
    ring
  rw [hre, him, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.sin_pi, Real.cos_pi]
  have hexp : Real.exp (3 / 2 * Real.log (1 / 2)) = Real.sqrt (1 / 8) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num)]
    congr 1
    rw [show (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  rw [← Complex.ofReal_exp, hexp]
  push_cast
  ring

private lemma neg_half_thm1_lhs_eq :
    (QCalculus.qNumber ((-1 / 2 : ℂ) ^ 1) 2) ^ 1 *
        (QCalculus.qNumber (-1 / 2 : ℂ) (1 : ℂ)) ^ (-1 : ℂ) *
        ∑ j : Fin 1 → Fin 3, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * (-1 / 2 : ℂ) ^ (1 * ∑ l, (j l : ℕ)) *
          qEulerZeta 1 ((-1 / 2 : ℂ) ^ 3) (-1 : ℂ) ((1 : ℝ) * 1 + (1 : ℝ) / 3 * ∑ l, (j l : ℝ)) =
      (1 / 2 : ℂ) *
        (qEulerPoly 1 1 ((-1 / 2 : ℂ) ^ 3) 1 +
          (1 / 2 : ℂ) * qEulerPoly 1 1 ((-1 / 2 : ℂ) ^ 3) ((4 / 3 : ℝ) : ℂ) +
          (1 / 4 : ℂ) * qEulerPoly 1 1 ((-1 / 2 : ℂ) ^ 3) ((5 / 3 : ℝ) : ℂ)) := by
  have hnorm : ‖(-1 / 2 : ℂ)‖ < 1 := by norm_num
  rw [pow_one, pow_one, QCalculus.qNumber_one (by norm_num), Complex.cpow_neg_one, inv_one,
    mul_one, qNumber_two_eq (-1 / 2 : ℂ) hnorm]
  have hsum : (∑ j : Fin 1 → Fin 3, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) *
      (-1 / 2 : ℂ) ^ (1 * ∑ l, (j l : ℕ)) *
      qEulerZeta 1 ((-1 / 2 : ℂ) ^ 3) (-1 : ℂ)
        ((1 : ℝ) * 1 + (1 : ℝ) / 3 * ∑ l, (j l : ℝ))) =
      ∑ k : Fin 3, (-1 : ℂ) ^ (k : ℕ) * (-1 / 2 : ℂ) ^ (k : ℕ) *
        qEulerPoly 1 1 ((-1 / 2 : ℂ) ^ 3) (((1 + (k : ℝ) / 3 : ℝ) : ℂ)) := by
    rw [← sum_fin_one_fin 3]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul]
    rw [show (-1 : ℂ) = -((1 : ℕ) : ℂ) by norm_num, qEulerZeta_neg_nat]
    push_cast
    ring_nf
  rw [hsum, Fin.sum_univ_three]
  norm_num

/-! ### Compiled source counterexamples -/

/-- Counterexample to the literal $q$-binomial weight in the collapsed 1D zeta series:
at $r = 2$, $q = 1/2$ ($\lVert q \rVert < 1$), $s = 0$, $x = 1 \in \mathbb{R} \setminus
\mathbb{Z}_{\le 0}$, the multiple $q$-Euler zeta function equals $1$, whereas the 1D series
with `QAnalogue.qBinom q (m + r - 1) m` equals $6/5 \ne 1$. -/
theorem eq4_literal_false :
    qEulerZeta 2 (1 / 2 : ℂ) 0 1 ≠
      (QCalculus.qNumber (1 / 2 : ℂ) 2) ^ 2 *
        ∑' m : ℕ, QAnalogue.qBinom (1 / 2 : ℂ) (m + 2 - 1) m * (-1 / 2 : ℂ) ^ m /
          (QCalculus.qNumber (1 / 2 : ℂ) ((m : ℂ) + 1)) ^ (0 : ℂ) := by
  have hnorm : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hL : qEulerZeta 2 (1 / 2 : ℂ) 0 1 = 1 := by
    rw [show (0 : ℂ) = -((0 : ℕ) : ℂ) by norm_num, qEulerZeta_neg_nat 0 2 (1 / 2 : ℂ) 1,
      qEulerPoly_zero_deg 2 hnorm]
  have hq2 : QCalculus.qNumber (1 / 2 : ℂ) 2 = 3 / 2 := by
    rw [qNumber_two_eq (1 / 2 : ℂ) hnorm]; norm_num
  have hterm : ∀ m : ℕ, QAnalogue.qBinom (1 / 2 : ℂ) (m + 2 - 1) m * (-1 / 2 : ℂ) ^ m /
      (QCalculus.qNumber (1 / 2 : ℂ) ((m : ℂ) + 1)) ^ (0 : ℂ) =
      2 * ((-1 / 2 : ℂ) ^ m - (1 / 2 : ℂ) * (-1 / 4 : ℂ) ^ m) := by
    intro m
    have hidx : m + 2 - 1 = m + 1 := by omega
    rw [hidx, Complex.cpow_zero, div_one]
    have h1 : QAnalogue.qBinom (1 / 2 : ℂ) (m + 1) m = QAnalogue.qInt (1 / 2 : ℂ) (m + 1) := by
      rw [← QAnalogue.qBinom_sub_self (1 / 2 : ℂ) (Nat.le_succ m), show m + 1 - m = 1 by omega,
        QAnalogue.qBinom_one_right]
    rw [h1, QCalculus.qInt_eq_one_sub_pow_div (by norm_num : (1 / 2 : ℂ) ≠ 1)]
    rw [show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num, pow_succ]
    have hpow : (1 / 2 : ℂ) ^ m * (-1 / 2 : ℂ) ^ m = (-1 / 4 : ℂ) ^ m := by
      rw [← mul_pow]; norm_num
    rw [show (1 - (1 / 2 : ℂ) ^ m * (1 / 2 : ℂ)) / (1 / 2 : ℂ) * (-1 / 2 : ℂ) ^ m =
      2 * ((-1 / 2 : ℂ) ^ m - (1 / 2 : ℂ) * ((1 / 2 : ℂ) ^ m * (-1 / 2 : ℂ) ^ m)) by ring, hpow]
  have hs1 : HasSum (fun m : ℕ ↦ (-1 / 2 : ℂ) ^ m) (2 / 3 : ℂ) := by
    convert hasSum_geometric_of_norm_lt_one (by norm_num : ‖(-1 / 2 : ℂ)‖ < 1) using 1
    norm_num
  have hs2 : HasSum (fun m : ℕ ↦ (1 / 2 : ℂ) * (-1 / 4 : ℂ) ^ m) (2 / 5 : ℂ) := by
    convert (hasSum_geometric_of_norm_lt_one (by norm_num : ‖(-1 / 4 : ℂ)‖ < 1)).mul_left
      (1 / 2 : ℂ) using 1
    norm_num
  have hsum_val : (∑' m : ℕ, (2 : ℂ) * ((-1 / 2 : ℂ) ^ m - (1 / 2 : ℂ) * (-1 / 4 : ℂ) ^ m)) =
      8 / 15 := by
    convert ((hs1.sub hs2).mul_left (2 : ℂ)).tsum_eq using 1
    norm_num
  have hsum : (∑' m : ℕ, QAnalogue.qBinom (1 / 2 : ℂ) (m + 2 - 1) m * (-1 / 2 : ℂ) ^ m /
      (QCalculus.qNumber (1 / 2 : ℂ) ((m : ℂ) + 1)) ^ (0 : ℂ)) = 8 / 15 :=
    (tsum_congr hterm).trans hsum_val
  rw [hL, hq2, hsum]
  norm_num

/-- Counterexample to the literal denominator $\sum_{l=1}^r (x + n_l)$ (which inserts an extra
factor $r$ on $x$ relative to $x + \sum_{l=1}^r n_l$): for $r = 2$, $a = 1$, $b = 1$, $q = 1/2$,
$s = -1$, $x = 1$, and $j = 0$, the LHS equals $56/225$, whereas the literal RHS with
$r x + \sum_{l=1}^r n_l = 2 + n_1 + n_2$ equals $128/225$. -/
theorem eq6_eq7_eq8_literal_false :
    (1 / (QCalculus.qNumber ((1 / 2 : ℂ) ^ 1) 2) ^ 2) *
        qEulerZeta 2 ((1 / 2 : ℂ) ^ 1) (-1 : ℂ)
          ((1 : ℝ) * 1 + (1 : ℝ) / 1 * ∑ _ : Fin 2, ((0 : Fin 1) : ℝ)) ≠
      (QCalculus.qNumber (1 / 2 : ℂ) (1 : ℂ)) ^ (-1 : ℂ) *
        ∑' n : Fin 2 → ℕ, ∑ i : Fin 2 → Fin 1,
          (-1 : ℂ) ^ (∑ l, ((i l : ℕ) + 1 * n l)) *
            (1 / 2 : ℂ) ^ (1 * ∑ l, ((i l : ℕ) + 1 * n l)) /
            (QCalculus.qNumber (1 / 2 : ℂ)
              ((1 : ℂ) * (1 : ℂ) * (∑ l : Fin 2, ((1 : ℂ) + (n l : ℕ))) +
                (1 : ℂ) * (∑ _ : Fin 2, ((0 : Fin 1) : ℕ) : ℕ) +
                (1 : ℂ) * (∑ l, (i l : ℕ) : ℕ))) ^ (-1 : ℂ) := by
  have hnorm : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hL : (1 / (QCalculus.qNumber ((1 / 2 : ℂ) ^ 1) 2) ^ 2) *
      qEulerZeta 2 ((1 / 2 : ℂ) ^ 1) (-1 : ℂ)
        ((1 : ℝ) * 1 + (1 : ℝ) / 1 * ∑ _ : Fin 2, ((0 : Fin 1) : ℝ)) =
      ∑' n : Fin 2 → ℕ, (-1 / 2 : ℂ) ^ (∑ l, n l) *
        QCalculus.qNumber (1 / 2 : ℂ) ((∑ l, n l : ℕ) + 1) := by
    have hsum0 : (1 : ℝ) * 1 + (1 : ℝ) / 1 * ∑ _ : Fin 2, ((0 : Fin 1) : ℝ) = 1 := by simp
    have h2 : QCalculus.qNumber (1 / 2 : ℂ) 2 ≠ 0 := qNumber_two_ne_zero hnorm
    rw [hsum0, pow_one, qEulerZeta_def, ← mul_assoc, one_div_mul_cancel (pow_ne_zero 2 h2),
      one_mul]
    refine tsum_congr fun n ↦ ?_
    rw [Complex.cpow_neg_one, div_inv_eq_mul, neg_div]
    push_cast
    ring_nf
  have hR : (QCalculus.qNumber (1 / 2 : ℂ) (1 : ℂ)) ^ (-1 : ℂ) *
      ∑' n : Fin 2 → ℕ, ∑ i : Fin 2 → Fin 1,
        (-1 : ℂ) ^ (∑ l, ((i l : ℕ) + 1 * n l)) *
          (1 / 2 : ℂ) ^ (1 * ∑ l, ((i l : ℕ) + 1 * n l)) /
          (QCalculus.qNumber (1 / 2 : ℂ)
            ((1 : ℂ) * (1 : ℂ) * (∑ l : Fin 2, ((1 : ℂ) + (n l : ℕ))) +
              (1 : ℂ) * (∑ _ : Fin 2, ((0 : Fin 1) : ℕ) : ℕ) +
              (1 : ℂ) * (∑ l, (i l : ℕ) : ℕ))) ^ (-1 : ℂ) =
      ∑' n : Fin 2 → ℕ, (-1 / 2 : ℂ) ^ (∑ l, n l) *
        QCalculus.qNumber (1 / 2 : ℂ) ((∑ l, n l : ℕ) + 2) := by
    rw [QCalculus.qNumber_one (by norm_num), Complex.one_cpow, one_mul]
    refine tsum_congr fun n ↦ ?_
    have hi0 : ∀ i : Fin 2 → Fin 1, i = 0 := fun i ↦ funext fun l ↦ Fin.eq_zero (i l)
    rw [Fintype.sum_unique]
    have h1 : ((-1 : ℂ) ^ (∑ l : Fin 2, (((default : Fin 2 → Fin 1) l : ℕ) + 1 * n l)) *
        (1 / 2 : ℂ) ^ (1 * ∑ l, (((default : Fin 2 → Fin 1) l : ℕ) + 1 * n l))) =
        (-1 / 2 : ℂ) ^ (∑ l, n l) := by
      rw [hi0 default]
      simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_add, one_mul, Pi.zero_apply]
      rw [← mul_pow]
      norm_num
    have harg : (1 : ℂ) * (1 : ℂ) * (∑ l : Fin 2, ((1 : ℂ) + (n l : ℕ))) +
        (1 : ℂ) * (∑ _ : Fin 2, ((0 : Fin 1) : ℕ) : ℕ) +
        (1 : ℂ) * (∑ l : Fin 2, ((default : Fin 2 → Fin 1) l : ℕ) : ℕ) =
        ((∑ l, n l : ℕ) : ℂ) + 2 := by
      rw [hi0 default]
      simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Finset.sum_const_zero, Nat.cast_zero,
        mul_zero, add_zero, Pi.zero_apply, Finset.sum_add_distrib, mul_one, one_mul]
      push_cast
      ring
    rw [h1, harg, Complex.cpow_neg_one, div_inv_eq_mul]
  have hval : ∀ c : ℂ,
      (∑' n : Fin 2 → ℕ, (-1 / 2 : ℂ) ^ (∑ l, n l) *
        QCalculus.qNumber (1 / 2 : ℂ) ((∑ l, n l : ℕ) + c)) =
      2 * ((1 / (3 / 2 : ℂ)) ^ 2 - (1 / 2 : ℂ) ^ c * (1 / (5 / 4 : ℂ)) ^ 2) := by
    intro c
    have hpow : ∀ n : Fin 2 → ℕ, (-1 / 2 : ℂ) ^ (∑ l, n l) *
        QCalculus.qNumber (1 / 2 : ℂ) ((∑ l, n l : ℕ) + c) =
        2 * ((-1 / 2 : ℂ) ^ (∑ l, n l) - (1 / 2 : ℂ) ^ c * (-1 / 4 : ℂ) ^ (∑ l, n l)) := by
      intro n
      rw [QCalculus.qNumber_def, Complex.cpow_add _ _ (by norm_num), Complex.cpow_natCast,
        show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num]
      have h14 : (-1 / 2 : ℂ) ^ (∑ l, n l) * (1 / 2 : ℂ) ^ (∑ l, n l) =
          (-1 / 4 : ℂ) ^ (∑ l, n l) := by rw [← mul_pow]; norm_num
      calc
        (-1 / 2 : ℂ) ^ (∑ l, n l) * ((1 - (1 / 2 : ℂ) ^ (∑ l, n l) * (1 / 2 : ℂ) ^ c) / (1 / 2))
            = 2 * ((-1 / 2 : ℂ) ^ (∑ l, n l) -
                (1 / 2 : ℂ) ^ c * ((-1 / 2 : ℂ) ^ (∑ l, n l) * (1 / 2 : ℂ) ^ (∑ l, n l))) := by
              ring
        _ = 2 * ((-1 / 2 : ℂ) ^ (∑ l, n l) - (1 / 2 : ℂ) ^ c * (-1 / 4 : ℂ) ^ (∑ l, n l)) := by
              rw [h14]
    have hs1 : Summable fun n : Fin 2 → ℕ ↦ (-1 / 2 : ℂ) ^ (∑ l, n l) :=
      summable_pow_sum_fin (by norm_num) 2
    have hs2 : Summable fun n : Fin 2 → ℕ ↦ (1 / 2 : ℂ) ^ c * (-1 / 4 : ℂ) ^ (∑ l, n l) :=
      (summable_pow_sum_fin (by norm_num) 2).mul_left _
    simp_rw [hpow, tsum_mul_left, hs1.tsum_sub hs2, tsum_mul_left,
      tsum_pow_sum_fin (by norm_num : ‖(-1 / 2 : ℂ)‖ < 1) 2,
      tsum_pow_sum_fin (by norm_num : ‖(-1 / 4 : ℂ)‖ < 1) 2]
    norm_num
  rw [hL, hR, hval 1, hval 2]
  norm_num

/-- Counterexample showing that the literal multiple $q$-Euler zeta symmetry identity fails under
the unrestricted condition $\lVert q \rVert < 1$ without a principal-branch sector restriction: for
$r = 1$, $a = 3$, $b = 1$, $q = -1/2$, $s = -1$, and $x = 1$, the RHS is real while the LHS has
strictly positive imaginary part. -/
theorem thm1_unrestricted_q_false :
    (QCalculus.qNumber ((-1 / 2 : ℂ) ^ 1) 2) ^ 1 *
        (QCalculus.qNumber (-1 / 2 : ℂ) (1 : ℂ)) ^ (-1 : ℂ) *
        ∑ j : Fin 1 → Fin 3, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * (-1 / 2 : ℂ) ^ (1 * ∑ l, (j l : ℕ)) *
          qEulerZeta 1 ((-1 / 2 : ℂ) ^ 3) (-1 : ℂ) ((1 : ℝ) * 1 + (1 : ℝ) / 3 * ∑ l, (j l : ℝ)) ≠
      (QCalculus.qNumber ((-1 / 2 : ℂ) ^ 3) 2) ^ 1 *
        (QCalculus.qNumber (-1 / 2 : ℂ) (3 : ℂ)) ^ (-1 : ℂ) *
        ∑ j : Fin 1 → Fin 1, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * (-1 / 2 : ℂ) ^ (3 * ∑ l, (j l : ℕ)) *
          qEulerZeta 1 ((-1 / 2 : ℂ) ^ 1) (-1 : ℂ)
            ((3 : ℝ) * 1 + (3 : ℝ) / 1 * ∑ l, (j l : ℝ)) := by
  have hnorm : ‖(-1 / 2 : ℂ)‖ < 1 := by norm_num
  have hnorm3 : ‖(-1 / 2 : ℂ) ^ 3‖ < 1 := by norm_num
  have hR_im : ((QCalculus.qNumber ((-1 / 2 : ℂ) ^ 3) 2) ^ 1 *
      (QCalculus.qNumber (-1 / 2 : ℂ) (3 : ℂ)) ^ (-1 : ℂ) *
      ∑ j : Fin 1 → Fin 1, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * (-1 / 2 : ℂ) ^ (3 * ∑ l, (j l : ℕ)) *
        qEulerZeta 1 ((-1 / 2 : ℂ) ^ 1) (-1 : ℂ)
          ((3 : ℝ) * 1 + (3 : ℝ) / 1 * ∑ l, (j l : ℝ))).im = 0 := by
    have hsum1 : (∑ j : Fin 1 → Fin 1, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) *
        (-1 / 2 : ℂ) ^ (3 * ∑ l, (j l : ℕ)) *
        qEulerZeta 1 ((-1 / 2 : ℂ) ^ 1) (-1 : ℂ)
          ((3 : ℝ) * 1 + (3 : ℝ) / 1 * ∑ l, (j l : ℝ))) = qEulerPoly 1 1 (-1 / 2 : ℂ) 3 := by
      rw [Fintype.sum_unique]
      have h0 : (default : Fin 1 → Fin 1) = 0 := funext fun _ ↦ Fin.eq_zero _
      rw [h0]
      simp only [Pi.zero_apply, Finset.univ_unique, Finset.sum_singleton, Fin.coe_ofNat_eq_mod,
        Nat.zero_mod, pow_zero, mul_zero, one_mul, Nat.cast_zero, div_one, add_zero, pow_one]
      rw [show (-1 : ℂ) = -((1 : ℕ) : ℂ) by norm_num, qEulerZeta_neg_nat]
      norm_num
    rw [hsum1, pow_one, qEulerPoly_one_one_eq hnorm, qNumber_two_eq ((-1 / 2 : ℂ) ^ 3) hnorm3,
      QCalculus.qNumber_def, Complex.cpow_neg_one,
      show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    have hrat : (1 + (-1 / 2 : ℂ) ^ 3) * ((1 - (-1 / 2 : ℂ) ^ 3) / (1 - (-1 / 2 : ℂ)))⁻¹ *
        ((1 - (1 + -1 / 2) / (1 + (-1 / 2) ^ 2) * (-1 / 2) ^ 3) /
          (1 - -1 / 2)) = (((49 / 60 : ℝ) : ℂ)) := by push_cast; norm_num
    rw [hrat, Complex.ofReal_im]
  have hL_im : 0 < ((QCalculus.qNumber ((-1 / 2 : ℂ) ^ 1) 2) ^ 1 *
      (QCalculus.qNumber (-1 / 2 : ℂ) (1 : ℂ)) ^ (-1 : ℂ) *
      ∑ j : Fin 1 → Fin 3, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * (-1 / 2 : ℂ) ^ (1 * ∑ l, (j l : ℕ)) *
        qEulerZeta 1 ((-1 / 2 : ℂ) ^ 3) (-1 : ℂ)
          ((1 : ℝ) * 1 + (1 : ℝ) / 3 * ∑ l, (j l : ℝ))).im := by
    rw [neg_half_thm1_lhs_eq]
    have hcoeff : ∀ z : ℂ, qEulerPoly 1 1 ((-1 / 2 : ℂ) ^ 3) z =
        (((8 / 9 : ℝ) : ℂ)) - (((448 / 585 : ℝ) : ℂ)) * ((-1 / 2 : ℂ) ^ 3) ^ z := by
      intro z
      rw [qEulerPoly_one_one_eq hnorm3]
      push_cast; ring
    rw [hcoeff 1, hcoeff ((4 / 3 : ℝ) : ℂ), hcoeff ((5 / 3 : ℝ) : ℂ), Complex.cpow_one,
      show (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) by norm_num,
      show (1 / 4 : ℂ) = (((1 / 4 : ℝ) : ℂ)) by norm_num,
      show ((-1 / 2 : ℂ) ^ 3) = (((-1 / 8 : ℝ) : ℂ)) by push_cast; ring]
    simp only [Complex.mul_im, Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.ofReal_re,
      zero_mul, add_zero, zero_sub]
    have him43 : (((-1 / 2 : ℂ) ^ 3) ^ ((4 / 3 : ℝ) : ℂ)).im < 0 :=
      neg_eighth_cpow_neg_im (by norm_num) (by norm_num)
    have him53 : (((-1 / 2 : ℂ) ^ 3) ^ ((5 / 3 : ℝ) : ℂ)).im < 0 :=
      neg_eighth_cpow_neg_im (by norm_num) (by norm_num)
    rw [show ((-1 / 8 : ℝ) : ℂ) = (-1 / 2 : ℂ) ^ 3 by push_cast; ring]
    nlinarith
  intro heq
  have him := congrArg Complex.im heq
  rw [hR_im] at him
  exact hL_im.ne' him

/-- Counterexample showing that the literal $q$-Euler polynomial symmetry identity fails under
unrestricted $\lVert q \rVert < 1$ without a principal-branch sector restriction: witnessed at
$n = 1$, $r = 1$, $a = 3$, $b = 1$, $q = -1/2$, $x = 1$. -/
theorem thm2_unrestricted_q_false :
    (QCalculus.qNumber ((-1 / 2 : ℂ) ^ 1) 2) ^ 1 * (QCalculus.qNumber (-1 / 2 : ℂ) (3 : ℂ)) ^ 1 *
        ∑ j : Fin 1 → Fin 3, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * (-1 / 2 : ℂ) ^ (1 * ∑ l, (j l : ℕ)) *
          qEulerPoly 1 1 ((-1 / 2 : ℂ) ^ 3)
            ((1 : ℂ) * 1 + (1 : ℂ) / 3 * (∑ l, (j l : ℕ) : ℕ)) ≠
      (QCalculus.qNumber ((-1 / 2 : ℂ) ^ 3) 2) ^ 1 *
        (QCalculus.qNumber (-1 / 2 : ℂ) (1 : ℂ)) ^ 1 *
        ∑ j : Fin 1 → Fin 1, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * (-1 / 2 : ℂ) ^ (3 * ∑ l, (j l : ℕ)) *
          qEulerPoly 1 1 ((-1 / 2 : ℂ) ^ 1)
            ((3 : ℂ) * 1 + (3 : ℂ) / 1 * (∑ l, (j l : ℕ) : ℕ)) := by
  have hnorm : ‖(-1 / 2 : ℂ)‖ < 1 := by norm_num
  have hnorm3 : ‖(-1 / 2 : ℂ) ^ 3‖ < 1 := by norm_num
  have ha3 : QCalculus.qNumber (-1 / 2 : ℂ) (3 : ℂ) = (((3 / 4 : ℝ) : ℂ)) := by
    rw [QCalculus.qNumber_def, show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    push_cast; norm_num
  have hb1 : QCalculus.qNumber (-1 / 2 : ℂ) (1 : ℂ) = 1 :=
    QCalculus.qNumber_one (by norm_num)
  have hrel : (QCalculus.qNumber ((-1 / 2 : ℂ) ^ 1) 2) ^ 1 *
      (QCalculus.qNumber (-1 / 2 : ℂ) (3 : ℂ)) ^ 1 *
      ∑ j : Fin 1 → Fin 3, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * (-1 / 2 : ℂ) ^ (1 * ∑ l, (j l : ℕ)) *
        qEulerPoly 1 1 ((-1 / 2 : ℂ) ^ 3)
          ((1 : ℂ) * 1 + (1 : ℂ) / 3 * (∑ l, (j l : ℕ) : ℕ)) =
      (3 / 4 : ℂ) * ((1 / 2 : ℂ) *
        (qEulerPoly 1 1 ((-1 / 2 : ℂ) ^ 3) 1 +
          (1 / 2 : ℂ) * qEulerPoly 1 1 ((-1 / 2 : ℂ) ^ 3) ((4 / 3 : ℝ) : ℂ) +
          (1 / 4 : ℂ) * qEulerPoly 1 1 ((-1 / 2 : ℂ) ^ 3) ((5 / 3 : ℝ) : ℂ))) := by
    rw [pow_one, ha3, pow_one, qNumber_two_eq (-1 / 2 : ℂ) hnorm]
    have hsum : (∑ j : Fin 1 → Fin 3, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) *
        (-1 / 2 : ℂ) ^ (1 * ∑ l, (j l : ℕ)) *
        qEulerPoly 1 1 ((-1 / 2 : ℂ) ^ 3)
          ((1 : ℂ) * 1 + (1 : ℂ) / 3 * (∑ l, (j l : ℕ) : ℕ))) =
        ∑ k : Fin 3, (-1 : ℂ) ^ (k : ℕ) * (-1 / 2 : ℂ) ^ (k : ℕ) *
          qEulerPoly 1 1 ((-1 / 2 : ℂ) ^ 3) (((1 + (k : ℝ) / 3 : ℝ) : ℂ)) := by
      rw [← sum_fin_one_fin 3]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul]
      push_cast; ring_nf
    rw [hsum, Fin.sum_univ_three]
    push_cast
    norm_num
    ring
  have hR_real : (QCalculus.qNumber ((-1 / 2 : ℂ) ^ 3) 2) ^ 1 *
      (QCalculus.qNumber (-1 / 2 : ℂ) (1 : ℂ)) ^ 1 *
      ∑ j : Fin 1 → Fin 1, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * (-1 / 2 : ℂ) ^ (3 * ∑ l, (j l : ℕ)) *
        qEulerPoly 1 1 ((-1 / 2 : ℂ) ^ 1)
          ((3 : ℂ) * 1 + (3 : ℂ) / 1 * (∑ l, (j l : ℕ) : ℕ)) = (((49 / 80 : ℝ) : ℂ)) := by
    rw [Fintype.sum_unique]
    have h0 : (default : Fin 1 → Fin 1) = 0 := funext fun _ ↦ Fin.eq_zero _
    rw [h0]
    simp only [Pi.zero_apply, Finset.univ_unique, Finset.sum_singleton, Fin.coe_ofNat_eq_mod,
      Nat.zero_mod, pow_zero, mul_zero, one_mul, Nat.cast_zero, add_zero, pow_one, hb1,
      qNumber_two_eq ((-1 / 2 : ℂ) ^ 3) hnorm3, qEulerPoly_one_one_eq hnorm]
    rw [show ((3 : ℂ) * 1) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    norm_num
  have hL_im : 0 < ((QCalculus.qNumber ((-1 / 2 : ℂ) ^ 1) 2) ^ 1 *
      (QCalculus.qNumber (-1 / 2 : ℂ) (3 : ℂ)) ^ 1 *
      ∑ j : Fin 1 → Fin 3, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * (-1 / 2 : ℂ) ^ (1 * ∑ l, (j l : ℕ)) *
        qEulerPoly 1 1 ((-1 / 2 : ℂ) ^ 3)
          ((1 : ℂ) * 1 + (1 : ℂ) / 3 * (∑ l, (j l : ℕ) : ℕ))).im := by
    rw [hrel]
    have hcoeff : ∀ z : ℂ, qEulerPoly 1 1 ((-1 / 2 : ℂ) ^ 3) z =
        (((8 / 9 : ℝ) : ℂ)) - (((448 / 585 : ℝ) : ℂ)) * ((-1 / 2 : ℂ) ^ 3) ^ z := by
      intro z
      rw [qEulerPoly_one_one_eq hnorm3]
      push_cast; ring
    rw [hcoeff 1, hcoeff ((4 / 3 : ℝ) : ℂ), hcoeff ((5 / 3 : ℝ) : ℂ), Complex.cpow_one,
      show (3 / 4 : ℂ) = (((3 / 4 : ℝ) : ℂ)) by norm_num,
      show (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) by norm_num,
      show (1 / 4 : ℂ) = (((1 / 4 : ℝ) : ℂ)) by norm_num,
      show ((-1 / 2 : ℂ) ^ 3) = (((-1 / 8 : ℝ) : ℂ)) by push_cast; ring]
    simp only [Complex.mul_im, Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.ofReal_re,
      zero_mul, add_zero, zero_sub]
    have him43 : (((-1 / 2 : ℂ) ^ 3) ^ ((4 / 3 : ℝ) : ℂ)).im < 0 :=
      neg_eighth_cpow_neg_im (by norm_num) (by norm_num)
    have him53 : (((-1 / 2 : ℂ) ^ 3) ^ ((5 / 3 : ℝ) : ℂ)).im < 0 :=
      neg_eighth_cpow_neg_im (by norm_num) (by norm_num)
    rw [show ((-1 / 8 : ℝ) : ℂ) = (-1 / 2 : ℂ) ^ 3 by push_cast; ring]
    nlinarith
  intro heq
  have him := congrArg Complex.im heq
  rw [hR_real, Complex.ofReal_im] at him
  exact hL_im.ne' him

/-- Counterexample showing that the polynomial-power-sum symmetry identity fails under unrestricted
$\lVert q \rVert < 1$ even with the consistent base `qEulerPowerSum` ($q^b$ on LHS and $q^a$ on
RHS): for $n = 1$, $r = 1$, $a = 3$, $b = 1$, $q = -1/2$, and $x = 1/2$, the two sides are nonreal
complex conjugates of one another. -/
theorem thm3_unrestricted_q_false :
    (QCalculus.qNumber ((-1 / 2 : ℂ) ^ 1) 2) ^ 1 * ∑ i ∈ Finset.range 2,
        (Nat.choose 1 i : ℂ) * (QCalculus.qNumber (-1 / 2 : ℂ) (3 : ℂ)) ^ (1 - i) *
          (QCalculus.qNumber (-1 / 2 : ℂ) (1 : ℂ)) ^ i *
          qEulerPoly (1 - i) 1 ((-1 / 2 : ℂ) ^ 3) ((1 : ℂ) * (1 / 2 : ℂ)) *
          qEulerPowerSum 1 i 1 ((-1 / 2 : ℂ) ^ 1) 3 ≠
      (QCalculus.qNumber ((-1 / 2 : ℂ) ^ 3) 2) ^ 1 * ∑ i ∈ Finset.range 2,
        (Nat.choose 1 i : ℂ) * (QCalculus.qNumber (-1 / 2 : ℂ) (1 : ℂ)) ^ (1 - i) *
          (QCalculus.qNumber (-1 / 2 : ℂ) (3 : ℂ)) ^ i *
          qEulerPoly (1 - i) 1 ((-1 / 2 : ℂ) ^ 1) ((3 : ℂ) * (1 / 2 : ℂ)) *
          qEulerPowerSum 1 i 1 ((-1 / 2 : ℂ) ^ 3) 1 := by
  have hnorm : ‖(-1 / 2 : ℂ)‖ < 1 := by norm_num
  have hnorm3 : ‖(-1 / 2 : ℂ) ^ 3‖ < 1 := by norm_num
  have hS30 : qEulerPowerSum 1 0 1 (-1 / 2 : ℂ) 3 = 1 - 1 / 4 + 1 / 16 := by
    rw [qEulerPowerSum_def]
    have hs : (∑ j : Fin 1 → Fin 3, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) *
        (-1 / 2 : ℂ) ^ ((1 - 0 + 1) * ∑ l, (j l : ℕ)) *
        QCalculus.qNumber (-1 / 2 : ℂ) (∑ l, (j l : ℕ) : ℕ) ^ 0) =
        ∑ k : Fin 3, (-1 : ℂ) ^ (k : ℕ) * (-1 / 2 : ℂ) ^ (2 * (k : ℕ)) := by
      rw [← sum_fin_one_fin 3]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp
    rw [hs, Fin.sum_univ_three]
    norm_num
  have hS31 : qEulerPowerSum 1 1 1 (-1 / 2 : ℂ) 3 = 1 / 2 + 1 / 8 := by
    rw [qEulerPowerSum_def]
    have hs : (∑ j : Fin 1 → Fin 3, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) *
        (-1 / 2 : ℂ) ^ ((1 - 1 + 1) * ∑ l, (j l : ℕ)) *
        QCalculus.qNumber (-1 / 2 : ℂ) (∑ l, (j l : ℕ) : ℕ) ^ 1) =
        ∑ k : Fin 3, (-1 : ℂ) ^ (k : ℕ) * (-1 / 2 : ℂ) ^ (k : ℕ) *
          QCalculus.qNumber (-1 / 2 : ℂ) (k : ℕ) := by
      rw [← sum_fin_one_fin 3]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp
    rw [hs, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      QCalculus.qNumber_zero, QCalculus.qNumber_one (by norm_num : (-1 / 2 : ℂ) ≠ 1),
      qNumber_two_eq (-1 / 2 : ℂ) hnorm]
    norm_num
  have hS10 : qEulerPowerSum 1 0 1 ((-1 / 2 : ℂ) ^ 3) 1 = 1 := by
    rw [qEulerPowerSum_def, Fintype.sum_unique]
    simp
  have hS11 : qEulerPowerSum 1 1 1 ((-1 / 2 : ℂ) ^ 3) 1 = 0 := by
    rw [qEulerPowerSum_def, Fintype.sum_unique]
    simp
  rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one,
    pow_zero, mul_one, one_mul, qEulerPoly_zero_deg _ hnorm3,
    qNumber_two_eq ((-1 / 2 : ℂ) ^ 3) hnorm3,
    QCalculus.qNumber_one (by norm_num : (-1 / 2 : ℂ) ≠ 1)]
  rw [pow_one, pow_one, pow_one, qEulerPoly_zero_deg 1 hnorm, qNumber_two_eq (-1 / 2 : ℂ) hnorm,
    hS30, hS31, hS10, hS11]
  have ha3 : QCalculus.qNumber (-1 / 2 : ℂ) (3 : ℂ) = 3 / 4 := by
    rw [QCalculus.qNumber_def, show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    norm_num
  rw [ha3, qEulerPoly_one_one_eq hnorm3, qEulerPoly_one_one_eq hnorm]
  rw [show (3 : ℂ) * (1 / 2 : ℂ) = (3 / 2 : ℂ) by norm_num,
    neg_eighth_cpow_one_half_eq, neg_half_cpow_three_halves_eq]
  intro heq
  have him := congrArg Complex.im heq
  simp only [Complex.mul_im, Complex.add_im, Complex.sub_im, Complex.div_im,
    Complex.ofReal_im, Complex.ofReal_re, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat] at him
  have hsqrt8_pos : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hinv_pos : 0 < (Real.sqrt 8)⁻¹ := inv_pos.mpr hsqrt8_pos
  norm_num at him
  linarith

/-- Counterexample showing that the literal shifted power-sum expansion fails with unscaled base
$q$ in `qEulerPowerSum` at $n = 0$, $r = 1$, $a = 3$, $b = 3$, $q = 1/2$, $x = 1$. -/
theorem eq12_literal_S_false :
    (QCalculus.qNumber ((1 / 2 : ℂ) ^ 3) 2) ^ 1 * (QCalculus.qNumber (1 / 2 : ℂ) (3 : ℂ)) ^ 0 *
        ∑ j : Fin 1 → Fin 3, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * (1 / 2 : ℂ) ^ (3 * ∑ l, (j l : ℕ)) *
          qEulerPoly 0 1 ((1 / 2 : ℂ) ^ 3)
            ((3 : ℂ) * 1 + (3 : ℂ) / 3 * (∑ l, (j l : ℕ) : ℕ)) ≠
      (QCalculus.qNumber ((1 / 2 : ℂ) ^ 3) 2) ^ 1 * ∑ i ∈ Finset.range 1,
        (Nat.choose 0 i : ℂ) * (QCalculus.qNumber (1 / 2 : ℂ) (3 : ℂ)) ^ (0 - i) *
          (QCalculus.qNumber (1 / 2 : ℂ) (3 : ℂ)) ^ i *
          qEulerPoly (0 - i) 1 ((1 / 2 : ℂ) ^ 3) ((3 : ℂ) * 1) *
          qEulerPowerSum 0 i 1 (1 / 2 : ℂ) 3 := by
  have hnorm3 : ‖(1 / 2 : ℂ) ^ 3‖ < 1 := by norm_num
  have hL : (QCalculus.qNumber ((1 / 2 : ℂ) ^ 3) 2) ^ 1 *
      (QCalculus.qNumber (1 / 2 : ℂ) (3 : ℂ)) ^ 0 *
      ∑ j : Fin 1 → Fin 3, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * (1 / 2 : ℂ) ^ (3 * ∑ l, (j l : ℕ)) *
        qEulerPoly 0 1 ((1 / 2 : ℂ) ^ 3)
          ((3 : ℂ) * 1 + (3 : ℂ) / 3 * (∑ l, (j l : ℕ) : ℕ)) =
      (9 / 8 : ℂ) * (1 - 1 / 8 + 1 / 64) := by
    rw [pow_one, pow_zero, mul_one, qNumber_two_eq ((1 / 2 : ℂ) ^ 3) hnorm3]
    have hs : (∑ j : Fin 1 → Fin 3, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) *
        (1 / 2 : ℂ) ^ (3 * ∑ l, (j l : ℕ)) *
        qEulerPoly 0 1 ((1 / 2 : ℂ) ^ 3)
          ((3 : ℂ) * 1 + (3 : ℂ) / 3 * (∑ l, (j l : ℕ) : ℕ))) =
        ∑ k : Fin 3, (-1 : ℂ) ^ (k : ℕ) * (1 / 2 : ℂ) ^ (3 * (k : ℕ)) := by
      rw [← sum_fin_one_fin 3]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [qEulerPoly_zero_deg _ hnorm3]
      simp
    rw [hs, Fin.sum_univ_three]
    norm_num
  have hR : (QCalculus.qNumber ((1 / 2 : ℂ) ^ 3) 2) ^ 1 * ∑ i ∈ Finset.range 1,
      (Nat.choose 0 i : ℂ) * (QCalculus.qNumber (1 / 2 : ℂ) (3 : ℂ)) ^ (0 - i) *
        (QCalculus.qNumber (1 / 2 : ℂ) (3 : ℂ)) ^ i *
        qEulerPoly (0 - i) 1 ((1 / 2 : ℂ) ^ 3) ((3 : ℂ) * 1) *
        qEulerPowerSum 0 i 1 (1 / 2 : ℂ) 3 =
      (9 / 8 : ℂ) * (1 - 1 / 2 + 1 / 4) := by
    rw [Finset.sum_range_one, pow_one, qNumber_two_eq ((1 / 2 : ℂ) ^ 3) hnorm3]
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, pow_zero, mul_one, one_mul,
      qEulerPoly_zero_deg _ hnorm3, qEulerPowerSum_def]
    have hs : (∑ j : Fin 1 → Fin 3, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) *
        (1 / 2 : ℂ) ^ ((0 + 1) * ∑ l, (j l : ℕ))) =
        ∑ k : Fin 3, (-1 : ℂ) ^ (k : ℕ) * (1 / 2 : ℂ) ^ (k : ℕ) := by
      rw [← sum_fin_one_fin 3]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp
    rw [hs, Fin.sum_univ_three]
    norm_num
  rw [hL, hR]
  norm_num

/-- Counterexample showing that the binomial-power-sum symmetry identity fails with the unscaled
base-$q$ definition of `qEulerPowerSum`: at $n = 1$, $r = 1$, $a = 3$, $b = 5$, $q = 1/2$,
$x = 1$, the two sides differ by $9/128 \ne 0$. -/
theorem thm3_literal_S_false :
    (QCalculus.qNumber ((1 / 2 : ℂ) ^ 5) 2) ^ 1 * ∑ i ∈ Finset.range 2,
        (Nat.choose 1 i : ℂ) * (QCalculus.qNumber (1 / 2 : ℂ) (3 : ℂ)) ^ (1 - i) *
          (QCalculus.qNumber (1 / 2 : ℂ) (5 : ℂ)) ^ i *
          qEulerPoly (1 - i) 1 ((1 / 2 : ℂ) ^ 3) ((5 : ℂ) * 1) *
          qEulerPowerSum 1 i 1 (1 / 2 : ℂ) 3 ≠
      (QCalculus.qNumber ((1 / 2 : ℂ) ^ 3) 2) ^ 1 * ∑ i ∈ Finset.range 2,
        (Nat.choose 1 i : ℂ) * (QCalculus.qNumber (1 / 2 : ℂ) (5 : ℂ)) ^ (1 - i) *
          (QCalculus.qNumber (1 / 2 : ℂ) (3 : ℂ)) ^ i *
          qEulerPoly (1 - i) 1 ((1 / 2 : ℂ) ^ 5) ((3 : ℂ) * 1) *
          qEulerPowerSum 1 i 1 (1 / 2 : ℂ) 5 := by
  have hnorm : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hnorm3 : ‖(1 / 2 : ℂ) ^ 3‖ < 1 := by norm_num
  have hnorm5 : ‖(1 / 2 : ℂ) ^ 5‖ < 1 := by norm_num
  have hS30 : qEulerPowerSum 1 0 1 (1 / 2 : ℂ) 3 = 1 - 1 / 4 + 1 / 16 := by
    rw [qEulerPowerSum_def]
    have hs : (∑ j : Fin 1 → Fin 3, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) *
        (1 / 2 : ℂ) ^ ((1 - 0 + 1) * ∑ l, (j l : ℕ)) *
        QCalculus.qNumber (1 / 2 : ℂ) (∑ l, (j l : ℕ) : ℕ) ^ 0) =
        ∑ k : Fin 3, (-1 : ℂ) ^ (k : ℕ) * (1 / 2 : ℂ) ^ (2 * (k : ℕ)) := by
      rw [← sum_fin_one_fin 3]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp
    rw [hs, Fin.sum_univ_three]
    norm_num
  have hS31 : qEulerPowerSum 1 1 1 (1 / 2 : ℂ) 3 = -1 / 2 + 1 / 4 * (3 / 2) := by
    rw [qEulerPowerSum_def]
    have hs : (∑ j : Fin 1 → Fin 3, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) *
        (1 / 2 : ℂ) ^ ((1 - 1 + 1) * ∑ l, (j l : ℕ)) *
        QCalculus.qNumber (1 / 2 : ℂ) (∑ l, (j l : ℕ) : ℕ) ^ 1) =
        ∑ k : Fin 3, (-1 : ℂ) ^ (k : ℕ) * (1 / 2 : ℂ) ^ (k : ℕ) *
          QCalculus.qNumber (1 / 2 : ℂ) (k : ℕ) := by
      rw [← sum_fin_one_fin 3]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp
    rw [hs, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      QCalculus.qNumber_zero, QCalculus.qNumber_one (by norm_num : (1 / 2 : ℂ) ≠ 1),
      qNumber_two_eq (1 / 2 : ℂ) hnorm]
    norm_num
  have hS50 : qEulerPowerSum 1 0 1 (1 / 2 : ℂ) 5 = 1 - 1 / 4 + 1 / 16 - 1 / 64 + 1 / 256 := by
    rw [qEulerPowerSum_def]
    have hs : (∑ j : Fin 1 → Fin 5, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) *
        (1 / 2 : ℂ) ^ ((1 - 0 + 1) * ∑ l, (j l : ℕ)) *
        QCalculus.qNumber (1 / 2 : ℂ) (∑ l, (j l : ℕ) : ℕ) ^ 0) =
        ∑ k : Fin 5, (-1 : ℂ) ^ (k : ℕ) * (1 / 2 : ℂ) ^ (2 * (k : ℕ)) := by
      rw [← sum_fin_one_fin 5]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp
    rw [hs, Fin.sum_univ_five]
    norm_num
  have hS51 : qEulerPowerSum 1 1 1 (1 / 2 : ℂ) 5 =
      ∑ k : Fin 5, (-1 : ℂ) ^ (k : ℕ) * (1 / 2 : ℂ) ^ (k : ℕ) *
        ((1 - (1 / 2 : ℂ) ^ (k : ℕ)) / (1 / 2 : ℂ)) := by
    rw [qEulerPowerSum_def, ← sum_fin_one_fin 5]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [QCalculus.qNumber_def, Complex.cpow_natCast]
    ring
  rw [Fin.sum_univ_five] at hS51
  rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one,
    pow_zero, pow_one, mul_one, one_mul, qEulerPoly_zero_deg _ hnorm3,
    qEulerPoly_zero_deg _ hnorm5, qNumber_two_eq ((1 / 2 : ℂ) ^ 3) hnorm3,
    qNumber_two_eq ((1 / 2 : ℂ) ^ 5) hnorm5]
  rw [hS30, hS31, hS50, hS51, qEulerPoly_one_one_eq hnorm3, qEulerPoly_one_one_eq hnorm5]
  have hq3 : QCalculus.qNumber (1 / 2 : ℂ) (3 : ℂ) = 7 / 4 := by
    rw [QCalculus.qNumber_def, show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    norm_num
  have hq5 : QCalculus.qNumber (1 / 2 : ℂ) (5 : ℂ) = 31 / 16 := by
    rw [QCalculus.qNumber_def, show (5 : ℂ) = ((5 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    norm_num
  rw [hq3, hq5]
  norm_num

end Papers.arxiv_1312_6977
