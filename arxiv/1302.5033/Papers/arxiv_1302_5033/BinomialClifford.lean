module

/- Source paper attribution (adapted work):
George T. Diderrich, "A Weyl Creation Algebra Approach to the Riemann Hypothesis",
arXiv:1302.5033 (v2), https://arxiv.org/abs/1302.5033.
Copyright © 2013 George T. Diderrich.
Licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/;
legal code: https://creativecommons.org/licenses/by/3.0/legalcode), provided without warranties
(see Section 5 of CC BY 3.0).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the original author is implied. -/

public import PaperLib.RingTheory.WeylAlgebra.Presentation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.PowerSeries.Basic

import PaperLib.Analysis.SpecialFunctions.LogSineBinomial
import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Complex Binomial Power Series, Clifford Domains, and Coherence Functional

This module formalizes Section 8 (Definition 9, Theorem 5, and the algebraic identities for
complex binomial coefficients and operator powers) and the explicit algebraic computation in
Section 10.1 (the truncated quadratic equilibrium calculation modulo $\Psi b + a \Psi$) of
George T. Diderrich's preprint
*A Weyl Creation Algebra Approach to the Riemann Hypothesis* (`arXiv:1302.5033v2`).

In Section 8, Diderrich injects $a$ into formal power series in $a' = a - 1$ via
$a^s = (1 + a')^s = \sum_{k=0}^\infty \binom{s}{k} (a')^k$, defines the "quantum coherence"
functional
$$\left|\sum_{k=0}^\infty (a')^k \binom{s}{k}\right|_q
  = \left|\sum_{k=0}^\infty \binom{s}{k}\right|$$
via the scalar series $\pi_{\mathrm{bin}}(s) = \sum_{k=0}^\infty \binom{s}{k}$, and states
**Theorem 5**: the series converges on the Clifford domain
$$F_a = \left\{s = \sigma + it \in \mathbb{C} \;\middle|\;
  (\sigma - 1)^2 + t^2 < 1,\; \frac{1}{4} \le \sigma \le \frac{3}{4},\;
  0 \le t \le \frac{1}{2}\right\}.$$

We formalize:
- The formal power series `complexBinomialSeries s` $\in \mathbb{C}\llbracket X \rrbracket$
  whose $k$-th coefficient is $\binom{s}{k} = \mathrm{Ring.choose}\;s\;k$, along with the exact
  multiplicative law `complexBinomialSeries_add`:
  $(1 + X)^{s_1} (1 + X)^{s_2} = (1 + X)^{s_1 + s_2}$ and the factorization identity
  $\binom{s}{k} = (-1)^{k-1} \frac{s}{k} \prod_{m=1}^{k-1} \left(1 - \frac{s}{m}\right)$
  (Section 8, lines 1175 and 1223), together with the repaired step-factor identity
  $a_{(m)} a_{(n)} = a_{(n)} + a_{(m)} - a_{(mn)} + (s^2 - s)/(mn)$ for $a_{(m)} = 1 - s/m$
  and a counterexample `one_sub_div_mul_ne_of_half` refuting the missing-term formula on line 1224.
- **Definition 9 (`quantumCoherenceNorm`)**: the coherence functional evaluating
  $\left\|\sum'_{k=0}^\infty c_k\right\|$ on formal power series with summable coefficients.
- **Theorem 5 (generalized and sharp)**: we prove **absolute summability** of
  $k \mapsto \binom{s}{k}$ for *every* complex number $s$ with $\mathrm{Re}(s) > 0$ (which
  strictly contains the Clifford domain $F_a$, where $\mathrm{Re}(s) \ge 1/4 > 0$), prove the
  exact closed-form boundary evaluation
  $$\sum_{k=0}^\infty \binom{s}{k} = 2^s \qquad (\mathrm{Re}(s) > 0),$$
  and verify the modulus inequality $|1 - s/m| < 1$ on the disk $(\sigma - 1)^2 + t^2 < 1$
  used in the paper's proof sketch (line 1209).
- **Section 10.1 (lines 1294–1307)**: the exact quadratic truncation identity in
  `WeylAlgebra ℂ Unit` modulo the observer subspace $\ominus_0 = \Psi b + a \Psi$:
  $(1 + s(b - 1))(1 + s(a - 1)) \equiv 1 + 2 s (s - 1) \pmod{\Psi b + a \Psi}$
  (recording in `README.md#formalization-notes` the typographical `b - 1` vs `a - 1` and `a(b - 1)`
  vs `s(a - 1)`
  misprints in lines 1296–1297, which the author's own line 1298 corrects).

## Main declarations

- `cliffordDomain`: the Clifford domain $F_a \subseteq \mathbb{C}$ (Theorem 5).
- `complexBinomialSeries`: the formal power series $\sum_{k=0}^\infty \binom{s}{k} X^k$.
- `quantumCoherenceNorm`: the coherence functional $|\cdot|_q$ (Definition 9).
- `ringChoose_eq_prod_one_sub_div`: the factorization
  $\binom{s}{k} = (-1)^{k-1} \frac{s}{k} \prod_{m=1}^{k-1} (1 - s/m)$ (line 1175).
- `one_sub_div_mul_identity`, `one_sub_div_mul_ne_of_half`: repaired step-factor identity
  $a_{(m)} a_{(n)} = a_{(n)} + a_{(m)} - a_{(mn)} + (s^2 - s)/(mn)$ and counterexample to
  line 1224.
- `norm_one_sub_div_lt_one_of_mem_cliffordDomain`: $|1 - s/m| < 1$ for $m \ge 1$ on $F_a$.
- `summable_norm_ringChoose_of_re_pos`, `hasSum_ringChoose_of_re_pos`: absolute convergence
  and exact evaluation $\sum_{k=0}^\infty \binom{s}{k} = 2^s$ for $\mathrm{Re}(s) > 0$.
- `hasSum_ringChoose_of_mem_cliffordDomain`: **Theorem 5** on the Clifford domain $F_a$.
- `observerSubmodule`, `quadratic_truncation_mod_observer`: Section 10.1 equilibrium identity
  modulo $\Psi b + a \Psi$.

## Source correspondence (`main.tex`)

- Section 8 (lines 1164–1182): `complexBinomialSeries`, `complexBinomialSeries_add`,
  `ringChoose_eq_prod_one_sub_div`.
- Section 8, Definition 9 (lines 1183–1190): `quantumCoherenceNorm`,
  `quantumCoherenceNorm_complexBinomialSeries`.
- Section 8, Theorem 5 (lines 1192–1226): `cliffordDomain`,
  `norm_one_sub_div_lt_one_of_mem_cliffordDomain`, `summable_norm_ringChoose_of_re_pos`,
  `hasSum_ringChoose_of_re_pos`, `hasSum_ringChoose_of_mem_cliffordDomain`,
  `one_sub_div_mul_identity`, `one_sub_div_mul_ne_of_half`.
- Section 10.1 (lines 1294–1307): `observerSubmodule`, `quadratic_truncation_mod_observer`.
-/

@[expose] public section

namespace Papers.arxiv_1302_5033

open Complex Filter Finset PowerSeries WeylAlgebra
open scoped BigOperators Nat Topology

/-! ### Formal binomial power series $(1 + X)^s$ and algebraic coefficient identities -/

/-- The formal binomial power series
$\sum_{k=0}^\infty \binom{s}{k} X^k \in \mathbb{C}\llbracket X \rrbracket$,
modeling the formal expansion $a^s = (1 + a')^s = \sum_{k=0}^\infty \binom{s}{k} (a')^k$ in
$a' = a - 1$ (Section 8, line 1166). -/
noncomputable def complexBinomialSeries (s : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k ↦ Ring.choose s k

/-- Definitional unfolding of `complexBinomialSeries`. -/
theorem complexBinomialSeries_def (s : ℂ) :
    complexBinomialSeries s = PowerSeries.mk fun k ↦ Ring.choose s k := rfl

/-- The $k$-th coefficient of `complexBinomialSeries s` is `Ring.choose s k`. -/
@[simp, grind =]
theorem coeff_complexBinomialSeries (s : ℂ) (k : ℕ) :
    PowerSeries.coeff k (complexBinomialSeries s) = Ring.choose s k := by
  simp [complexBinomialSeries]

/-- Multiplicative exponent law $(1 + X)^{s_1} (1 + X)^{s_2} = (1 + X)^{s_1 + s_2}$ in
$\mathbb{C}\llbracket X \rrbracket$ (via Vandermonde's identity for `Ring.choose`). -/
theorem complexBinomialSeries_add (s₁ s₂ : ℂ) :
    complexBinomialSeries (s₁ + s₂) =
      complexBinomialSeries s₁ * complexBinomialSeries s₂ := by
  ext k
  rw [coeff_complexBinomialSeries, PowerSeries.coeff_mul,
    Ring.add_choose_eq (r := s₁) (s := s₂) k (Commute.all s₁ s₂)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [coeff_complexBinomialSeries, coeff_complexBinomialSeries]

/-- **Section 8 (line 1175)**: Recurrence for complex binomial coefficients:
$\binom{s}{k + 1} = \frac{s - k}{k + 1} \binom{s}{k}$. -/
theorem ringChoose_succ (s : ℂ) (k : ℕ) :
    Ring.choose s (k + 1) = (s - (k : ℂ)) / ((k : ℂ) + 1) * Ring.choose s k := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose s (k + 1)
  have h2 := Ring.descPochhammer_eq_factorial_smul_choose s k
  rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
    Polynomial.smeval_X, ← Polynomial.C_eq_natCast, Polynomial.smeval_C, h2, Nat.factorial_succ,
    nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h1
  simp only [pow_one, pow_zero] at h1
  have hfac : ((k ! : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : ((k : ℂ) + 1) ≠ 0 := by
    rw [← Nat.cast_add_one]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  field_simp [hk1]
  exact mul_left_cancel₀ hfac (by linear_combination -h1)

/-- **Section 8 (lines 1175 & 1223)**: Product factorization of $\binom{s}{k}$ for $k \ge 1$:
$$\binom{s}{k} = (-1)^{k - 1} \frac{s}{k} \prod_{m = 1}^{k - 1} \left(1 - \frac{s}{m}\right).$$ -/
theorem ringChoose_eq_prod_one_sub_div (s : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    Ring.choose s k =
      (-1 : ℂ) ^ (k - 1) * (s / (k : ℂ)) *
        ∏ m ∈ Finset.Icc 1 (k - 1), (1 - s / (m : ℂ)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
    rw [ringChoose_succ, ih hn1]
    simp only [Nat.add_sub_cancel]
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp)]
    have hn1_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hn2_ne : ((n + 1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n + 1))
    have hcast2 : ((n + 1 : ℕ) : ℂ) + 1 = ((n + 1 + 1 : ℕ) : ℂ) := by push_cast; ring
    have hneg_pow : (-1 : ℂ) ^ (n + 1) = -((-1 : ℂ) ^ n) := by rw [pow_succ]; ring
    rw [hcast2, hneg_pow]
    field_simp [hn1_ne, hn2_ne]
    ring

/-- **Section 8 (line 1224)**: Exact identity for the step factors $a_{(m)} = 1 - s / m$:
$$a_{(m)} a_{(n)} = a_{(n)} + a_{(m)} - a_{(mn)} + \frac{s^2 - s}{mn}.$$ -/
theorem one_sub_div_mul_identity (s : ℂ) {m n : ℂ} (hm : m ≠ 0) (hn : n ≠ 0) :
    (1 - s / m) * (1 - s / n) =
      (1 - s / n) + (1 - s / m) - (1 - s / (m * n)) + (s ^ 2 - s) / (m * n) := by
  field_simp [hm, hn]
  ring

/-- Counterexample showing that the exact form $a_{(m)} a_{(n)} = a_{(n)} + a_{(m)} - a_{(mn)}$
stated on line 1224 fails for generic $s$ (e.g. $s = 1/2$, $m = 2$, $n = 2$), differing by
$\frac{s^2 - s}{mn} = -\frac{1}{16} \neq 0$. -/
theorem one_sub_div_mul_ne_of_half :
    (1 - (1 / 2 : ℂ) / 2) * (1 - (1 / 2 : ℂ) / 2) ≠
      (1 - (1 / 2 : ℂ) / 2) + (1 - (1 / 2 : ℂ) / 2) - (1 - (1 / 2 : ℂ) / (2 * 2)) := by
  norm_num

/-! ### Section 8, Definition 9: Quantum coherence functional $|\cdot|_q$ -/

/-- **Section 8, Definition 9 (line 1186)**: The "quantum coherence" functional on formal power
series $F = \sum_{k=0}^\infty c_k X^k \in \mathbb{C}\llbracket X \rrbracket$, defined as the
complex modulus of the scalar coefficient sum:
$$|F|_q = \left\|\sum'_{k=0}^\infty c_k\right\|.$$ -/
noncomputable def quantumCoherenceNorm (F : PowerSeries ℂ) : ℝ :=
  ‖∑' k : ℕ, PowerSeries.coeff k F‖

/-- Definitional unfolding of `quantumCoherenceNorm`. -/
theorem quantumCoherenceNorm_def (F : PowerSeries ℂ) :
    quantumCoherenceNorm F = ‖∑' k : ℕ, PowerSeries.coeff k F‖ := rfl

/-- On `complexBinomialSeries s`, the coherence functional equals `‖∑' k, Ring.choose s k‖`. -/
theorem quantumCoherenceNorm_complexBinomialSeries (s : ℂ) :
    quantumCoherenceNorm (complexBinomialSeries s) = ‖∑' k : ℕ, Ring.choose s k‖ := by
  simp [quantumCoherenceNorm_def]

/-! ### Section 8, Theorem 5: Clifford domain $F_a$ and convergence of $\sum \binom{s}{k} = 2^s$ -/

/-- **Section 8, Theorem 5 (lines 1199–1204)**: The Clifford domain $F_a \subseteq \mathbb{C}$:
$$F_a = \left\{s = \sigma + it \in \mathbb{C} \;\middle|\;
  (\sigma - 1)^2 + t^2 < 1,\; \frac{1}{4} \le \sigma \le \frac{3}{4},\;
  0 \le t \le \frac{1}{2}\right\}.$$ -/
def cliffordDomain : Set ℂ :=
  {s : ℂ | (s.re - 1) ^ 2 + s.im ^ 2 < 1 ∧
    (1 / 4 : ℝ) ≤ s.re ∧ s.re ≤ 3 / 4 ∧ 0 ≤ s.im ∧ s.im ≤ 1 / 2}

/-- Definitional unfolding of `cliffordDomain`. -/
theorem cliffordDomain_def :
    cliffordDomain = {s : ℂ | (s.re - 1) ^ 2 + s.im ^ 2 < 1 ∧
      (1 / 4 : ℝ) ≤ s.re ∧ s.re ≤ 3 / 4 ∧ 0 ≤ s.im ∧ s.im ≤ 1 / 2} := rfl

/-- Membership characterization for `cliffordDomain`. -/
@[simp, grind =]
theorem mem_cliffordDomain_iff {s : ℂ} :
    s ∈ cliffordDomain ↔
      (s.re - 1) ^ 2 + s.im ^ 2 < 1 ∧
      (1 / 4 : ℝ) ≤ s.re ∧ s.re ≤ 3 / 4 ∧ 0 ≤ s.im ∧ s.im ≤ 1 / 2 := Iff.rfl

/-- Intended-domain witness: $s = \frac{1}{2} + \frac{1}{4} i \in F_a$. -/
theorem half_add_quarter_I_mem_cliffordDomain :
    ((1 / 2 : ℂ) + (1 / 4 : ℂ) * I) ∈ cliffordDomain := by
  rw [mem_cliffordDomain_iff]
  simp only [add_re, mul_re, I_re, I_im, mul_zero, add_im, mul_im, mul_one]
  norm_num

/-- Every point of the Clifford domain $F_a$ satisfies $\mathrm{Re}(s) > 0$. -/
theorem re_pos_of_mem_cliffordDomain {s : ℂ} (hs : s ∈ cliffordDomain) : 0 < s.re := by
  linarith [hs.2.1]

/-- **Section 8, Theorem 5 proof step (line 1209)**: on the disk
$(s.\mathrm{re} - 1)^2 + s.\mathrm{im}^2 < 1$ (and in particular on `cliffordDomain`),
$|1 - s / m| < 1$ for every positive integer $m \ge 1$. -/
theorem norm_one_sub_div_lt_one_of_disk {s : ℂ}
    (hdisk : (s.re - 1) ^ 2 + s.im ^ 2 < 1) {m : ℕ} (hm : 1 ≤ m) :
    ‖(1 : ℂ) - s / (m : ℂ)‖ < 1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hsq : ‖(1 : ℂ) - s / (m : ℂ)‖ ^ 2 < 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : ((1 : ℂ) - s / (m : ℂ)).re = 1 - s.re / m := by simp
    have him : ((1 : ℂ) - s / (m : ℂ)).im = -(s.im / m) := by simp
    rw [hre, him]
    have hdisk' : s.re ^ 2 + s.im ^ 2 < 2 * s.re := by nlinarith
    have hmul : (s.re ^ 2 + s.im ^ 2) / (m : ℝ) < 2 * s.re := by
      calc (s.re ^ 2 + s.im ^ 2) / (m : ℝ)
          ≤ (s.re ^ 2 + s.im ^ 2) / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one hm_ge1
        _ = s.re ^ 2 + s.im ^ 2 := div_one _
        _ < 2 * s.re := hdisk'
    have hdiv : ((s.re ^ 2 + s.im ^ 2) / (m : ℝ) - 2 * s.re) / (m : ℝ) < 0 :=
      div_neg_of_neg_of_pos (by linarith) hm_pos
    have hexpand : (1 - s.re / m) * (1 - s.re / m) + -(s.im / m) * -(s.im / m) =
        1 + ((s.re ^ 2 + s.im ^ 2) / m - 2 * s.re) / m := by
      field_simp [hm_pos.ne']; ring
    rw [hexpand]
    linarith
  nlinarith [norm_nonneg ((1 : ℂ) - s / (m : ℂ))]

/-- Corollary on the Clifford domain $F_a$: $\|1 - s / m\| < 1$ for every $m \ge 1$. -/
theorem norm_one_sub_div_lt_one_of_mem_cliffordDomain {s : ℂ} (hs : s ∈ cliffordDomain)
    {m : ℕ} (hm : 1 ≤ m) :
    ‖(1 : ℂ) - s / (m : ℂ)‖ < 1 :=
  norm_one_sub_div_lt_one_of_disk hs.1 hm

/-- **Theorem 5 (sharp absolute summability)**: for every complex $s$ with $\mathrm{Re}(s) > 0$,
the generalized binomial coefficients $\binom{s}{k}$ are absolutely summable:
$\sum_{k=0}^\infty \|\binom{s}{k}\| < \infty$. -/
theorem summable_norm_ringChoose_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    Summable fun k : ℕ ↦ ‖Ring.choose s k‖ := by
  set σ : ℝ := s.re with hσ_def
  -- Choose N large enough so that for all k ≥ N, ‖s - k‖ / (k + 1) * ((k + 1) / k)^(1 + σ / 2) ≤ 1
  -- Specifically: ‖s - k‖^2 = (k - σ)^2 + t^2 = k^2 - 2σk + (σ^2 + t^2)
  -- and (k + 1)^2 * (1 - (1 + 3σ/4)/(k + 1))^2 ≈ k^2 - (3σ/2) k + ...
  -- Use the clean exponential bound: ‖1 - (s + 1)/(k + 1)‖ ≤ exp(-(1 + 3σ/4)/(k + 1)) for k large.
  -- Check: ‖(k - s)/(k + 1)‖^2 = ((k - σ)^2 + s.im^2)/(k + 1)^2
  --   = 1 - (2(σ + 1)k + (1 - σ^2 - s.im^2)) / (k + 1)^2.
  -- Meanwhile (1 - (1 + 3σ/4)/(k + 1))^2 = 1 - (2 + 3σ/2)/(k + 1) + (1 + 3σ/4)^2/(k + 1)^2.
  -- Compare numerators: 2(σ + 1)k + (1 - σ^2 - s.im^2) vs (2 + 3σ/2)(k + 1) - (1 + 3σ/4)^2
  -- Difference in k-coefficient is (2σ + 2) - (2 + 3σ/2) = σ/2 > 0!
  let M : ℝ := (2 + 3 * σ / 2) + (σ ^ 2 + s.im ^ 2) + 1
  let N₁ : ℕ := Nat.ceil (2 * M / σ) + 1
  let N₂ : ℕ := Nat.ceil (4 * (1 + σ / 2) / σ) + 1
  let N₃ : ℕ := Nat.ceil (1 + 3 * σ / 4) + 1
  let N : ℕ := max (max N₁ N₂) (max N₃ 2)
  have hN_pos : 0 < (N : ℝ) := by
    have : 2 ≤ N := le_trans (le_max_right N₃ 2) (le_max_right _ _)
    exact_mod_cast (by omega : 0 < N)
  let a : ℕ → ℝ := fun k ↦ ‖Ring.choose s k‖ * (k : ℝ) ^ (1 + σ / 2)
  have hanti : ∀ k : ℕ, N ≤ k → a (k + 1) ≤ a k := by
    intro k hk
    have hk_ge_N : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
    have hk_pos : 0 < (k : ℝ) := lt_of_lt_of_le hN_pos hk_ge_N
    have hk1_pos : 0 < (k : ℝ) + 1 := by linarith
    have hk_ge_N1 : 2 * M / σ ≤ k := by
      have h1 : 2 * M / σ ≤ (Nat.ceil (2 * M / σ) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (2 * M / σ) ≤ N₁ := Nat.le_succ _
      have h3 : N₁ ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
      exact h1.trans (by exact_mod_cast h2.trans (h3.trans hk))
    have hk_ge_N2 : 4 * (1 + σ / 2) / σ ≤ k := by
      have h1 : 4 * (1 + σ / 2) / σ ≤ (Nat.ceil (4 * (1 + σ / 2) / σ) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (4 * (1 + σ / 2) / σ) ≤ N₂ := Nat.le_succ _
      have h3 : N₂ ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
      exact h1.trans (by exact_mod_cast h2.trans (h3.trans hk))
    have hk_ge_N3 : 1 + 3 * σ / 4 ≤ k := by
      have h1 : 1 + 3 * σ / 4 ≤ (Nat.ceil (1 + 3 * σ / 4) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (1 + 3 * σ / 4) ≤ N₃ := Nat.le_succ _
      have h3 : N₃ ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
      exact h1.trans (by exact_mod_cast h2.trans (h3.trans hk))
    -- Bound ‖(s - k) / (k + 1)‖ ≤ 1 - (1 + 3σ/4) / (k + 1) ≤ exp(-(1 + 3σ/4) / (k + 1))
    have hstep_le : ‖(s - (k : ℂ)) / ((k : ℂ) + 1)‖ ≤ Real.exp (-(1 + 3 * σ / 4) / (k + 1)) := by
      have hrhs_nonneg : 0 ≤ 1 - (1 + 3 * σ / 4) / (k + 1) := by
        rw [sub_nonneg, div_le_one hk1_pos]
        linarith
      have hsq_le : ‖(s - (k : ℂ)) / ((k : ℂ) + 1)‖ ^ 2 ≤
          (1 - (1 + 3 * σ / 4) / (k + 1)) ^ 2 := by
        rw [norm_div, div_pow, Complex.sq_norm, Complex.normSq_apply]
        have hre : (s - (k : ℂ)).re = σ - k := by simp [hσ_def]
        have him : (s - (k : ℂ)).im = s.im := by simp
        have hden : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
          rw [show (k : ℂ) + 1 = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg hk1_pos.le]
        rw [hre, him, hden]
        have hσk : 2 * M ≤ σ * k := by
          have := mul_le_mul_of_nonneg_left hk_ge_N1 hs.le
          rwa [mul_div_cancel₀ _ hs.ne'] at this
        have hnum_le : (σ - k) * (σ - k) + s.im * s.im ≤
            ((k + 1) - (1 + 3 * σ / 4)) ^ 2 := by
          have h1 : ((k + 1) - (1 + 3 * σ / 4)) ^ 2 - ((σ - k) * (σ - k) + s.im * s.im) =
              (σ / 2) * k + (9 / 16 * σ ^ 2 - σ ^ 2 - s.im ^ 2) := by ring
          have hM_bound : σ ^ 2 + s.im ^ 2 ≤ M := by
            dsimp only [M]; linarith
          nlinarith [h1, hσk, hM_bound, sq_nonneg σ]
        rw [show (1 - (1 + 3 * σ / 4) / (k + 1)) ^ 2 =
            ((k + 1 - (1 + 3 * σ / 4)) / (k + 1)) ^ 2 by
          congr 1; field_simp [hk1_pos.ne']]
        rw [div_pow]
        exact div_le_div_of_nonneg_right hnum_le (sq_nonneg _)
      have h1 : ‖(s - (k : ℂ)) / ((k : ℂ) + 1)‖ ≤ 1 - (1 + 3 * σ / 4) / (k + 1) := by
        nlinarith [norm_nonneg ((s - (k : ℂ)) / ((k : ℂ) + 1)), hrhs_nonneg, hsq_le]
      have h2 : 1 - (1 + 3 * σ / 4) / (k + 1) ≤ Real.exp (-(1 + 3 * σ / 4) / (k + 1)) := by
        rw [show 1 - (1 + 3 * σ / 4) / (k + 1) = -(1 + 3 * σ / 4) / (k + 1) + 1 by ring]
        exact Real.add_one_le_exp _
      exact h1.trans h2
    have hpow_le : (((k : ℝ) + 1) / k) ^ (1 + σ / 2) ≤ Real.exp ((1 + σ / 2) / k) := by
      calc (((k : ℝ) + 1) / k) ^ (1 + σ / 2)
          = (1 + 1 / (k : ℝ)) ^ (1 + σ / 2) := by congr 1; field_simp [hk_pos.ne']
        _ ≤ (Real.exp (1 / (k : ℝ))) ^ (1 + σ / 2) :=
            Real.rpow_le_rpow (by positivity) (by linarith [Real.add_one_le_exp (1 / (k : ℝ))])
              (by linarith)
        _ = Real.exp ((1 + σ / 2) / k) := by rw [← Real.exp_mul]; congr 1; ring
    have hexp_le : -(1 + 3 * σ / 4) / (k + 1) + (1 + σ / 2) / k ≤ 0 := by
      have hσk2 : 4 * (1 + σ / 2) ≤ σ * k := by
        have := mul_le_mul_of_nonneg_left hk_ge_N2 hs.le
        rwa [mul_div_cancel₀ _ hs.ne'] at this
      rw [div_add_div _ _ hk1_pos.ne' hk_pos.ne']
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
    have hratio : ‖(s - (k : ℂ)) / ((k : ℂ) + 1)‖ * (((k : ℝ) + 1) / k) ^ (1 + σ / 2) ≤ 1 := by
      calc ‖(s - (k : ℂ)) / ((k : ℂ) + 1)‖ * (((k : ℝ) + 1) / k) ^ (1 + σ / 2)
          ≤ Real.exp (-(1 + 3 * σ / 4) / (k + 1)) * Real.exp ((1 + σ / 2) / k) :=
            mul_le_mul hstep_le hpow_le (by positivity) (Real.exp_pos _).le
        _ = Real.exp (-(1 + 3 * σ / 4) / (k + 1) + (1 + σ / 2) / k) := (Real.exp_add _ _).symm
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr hexp_le
        _ = 1 := Real.exp_zero
    dsimp only [a]
    rw [ringChoose_succ, norm_mul, Nat.cast_add, Nat.cast_one]
    have hrp : ((k : ℝ) + 1) ^ (1 + σ / 2) =
        (((k : ℝ) + 1) / k) ^ (1 + σ / 2) * (k : ℝ) ^ (1 + σ / 2) := by
      rw [← Real.mul_rpow (by positivity) hk_pos.le, div_mul_cancel₀ _ hk_pos.ne']
    rw [hrp]
    calc ‖(s - (k : ℂ)) / ((k : ℂ) + 1)‖ * ‖Ring.choose s k‖ *
          ((((k : ℝ) + 1) / k) ^ (1 + σ / 2) * (k : ℝ) ^ (1 + σ / 2))
        = (‖(s - (k : ℂ)) / ((k : ℂ) + 1)‖ * (((k : ℝ) + 1) / k) ^ (1 + σ / 2)) *
            (‖Ring.choose s k‖ * (k : ℝ) ^ (1 + σ / 2)) := by ring
      _ ≤ 1 * (‖Ring.choose s k‖ * (k : ℝ) ^ (1 + σ / 2)) :=
          mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = _ := one_mul _
  have hle_aN : ∀ k : ℕ, a (N + k) ≤ a N := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => exact (hanti (N + k) (Nat.le_add_right N k)).trans ih
  rw [← summable_nat_add_iff N]
  have hp : Summable fun k : ℕ ↦ a N * ((N + k : ℕ) : ℝ) ^ (-(1 + σ / 2)) := by
    refine ((Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + σ / 2)).comp_injective
      (add_right_injective N)).mul_left (a N) |>.congr fun k ↦ ?_
    rw [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg _), inv_eq_one_div]
  refine hp.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  have hN_nat : 0 < N := by exact_mod_cast hN_pos
  have hpos : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by exact_mod_cast Nat.add_pos_left hN_nat k
  have hle := hle_aN k
  dsimp only [a] at hle
  rw [add_comm k N, Real.rpow_neg hpos.le, ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos hpos _)]
  exact hle

/-- **Theorem 5 (exact closed-form boundary binomial sum)**: for every complex number $s$ with
$\mathrm{Re}(s) > 0$,
$$\sum_{k=0}^\infty \binom{s}{k} = 2^s.$$ -/
theorem hasSum_ringChoose_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun k : ℕ ↦ Ring.choose s k) ((2 : ℂ) ^ s) := by
  have hsum_norm := summable_norm_ringChoose_of_re_pos hs
  have hsum : Summable fun k : ℕ ↦ Ring.choose s k := Summable.of_norm hsum_norm
  have h1 : Tendsto (fun r : ℝ ↦ ∑' k : ℕ, Ring.choose s k * (r : ℂ) ^ k) (𝓝[<] 1)
      (𝓝 (∑' k : ℕ, Ring.choose s k)) := by
    refine tendsto_tsum_of_dominated_convergence hsum_norm (fun k ↦ ?_) ?_
    · have hc : Continuous fun r : ℝ ↦ Ring.choose s k * (r : ℂ) ^ k := by fun_prop
      simpa using (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr k
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr.1.le hr.2.le)
  have h2 : Tendsto (fun r : ℝ ↦ ((1 : ℂ) + (r : ℂ)) ^ s) (𝓝[<] 1) (𝓝 ((2 : ℂ) ^ s)) := by
    have hre : 0 < (2 : ℂ).re := by norm_num
    have hc : ContinuousAt (fun w : ℂ ↦ w ^ s) 2 :=
      Complex.continuousAt_cpow_const_of_re_pos (Or.inl hre.le) hs
    have ht : Tendsto (fun r : ℝ ↦ (1 : ℂ) + (r : ℂ)) (𝓝[<] 1) (𝓝 (2 : ℂ)) := by
      have hcont : Continuous fun r : ℝ ↦ (1 : ℂ) + (r : ℂ) := by fun_prop
      simpa [one_add_one_eq_two] using
        (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact hc.tendsto.comp ht
  have hev : (fun r : ℝ ↦ ∑' k : ℕ, Ring.choose s k * (r : ℂ) ^ k) =ᶠ[𝓝[<] 1]
      fun r : ℝ ↦ ((1 : ℂ) + (r : ℂ)) ^ s := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hrnorm : ‖(r : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.2
    exact (Complex.hasSum_choose_mul_pow s hrnorm).tsum_eq
  have heq : (∑' k : ℕ, Ring.choose s k) = (2 : ℂ) ^ s :=
    tendsto_nhds_unique (h1.congr' hev) h2
  rw [← heq]
  exact hsum.hasSum

/-- **Section 8, Theorem 5 (on the Clifford domain $F_a$)**: for every $s \in F_a$, the complex
binomial series $\sum_{k=0}^\infty \binom{s}{k}$ converges absolutely to $2^s$, and the
quantum coherence norm (Definition 9) of `complexBinomialSeries s` equals $2^{\mathrm{Re}(s)}$. -/
theorem hasSum_ringChoose_of_mem_cliffordDomain {s : ℂ} (hs : s ∈ cliffordDomain) :
    HasSum (fun k : ℕ ↦ Ring.choose s k) ((2 : ℂ) ^ s) ∧
      quantumCoherenceNorm (complexBinomialSeries s) = (2 : ℝ) ^ s.re := by
  have hre : 0 < s.re := re_pos_of_mem_cliffordDomain hs
  have hhs := hasSum_ringChoose_of_re_pos hre
  refine ⟨hhs, ?_⟩
  rw [quantumCoherenceNorm_complexBinomialSeries, hhs.tsum_eq,
    show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two]

/-! ### Section 10.1: Quadratic truncation modulo $\Psi b + a \Psi$ -/

/-- The observer $\mathbb{C}$-subspace $M = \ominus_0 = \Psi b + a \Psi \subseteq A_1(\mathbb{C})$
from Section 10.1 (lines 1277 & 1294), formed as the sum of the left ideal $\Psi b$ and the right
ideal $a \Psi$ inside `WeylAlgebra ℂ Unit`. -/
def observerSubmodule : Submodule ℂ (WeylAlgebra ℂ Unit) :=
  (Submodule.span (WeylAlgebra ℂ Unit) {WeylAlgebra.D ℂ ()}).restrictScalars ℂ ⊔
    Submodule.span ℂ {x : WeylAlgebra ℂ Unit | ∃ ψ : WeylAlgebra ℂ Unit, x = WeylAlgebra.X ℂ () * ψ}

/-- Definitional unfolding of `observerSubmodule`. -/
theorem observerSubmodule_def :
    observerSubmodule =
      (Submodule.span (WeylAlgebra ℂ Unit) {WeylAlgebra.D ℂ ()}).restrictScalars ℂ ⊔
        Submodule.span ℂ
          {x : WeylAlgebra ℂ Unit | ∃ ψ : WeylAlgebra ℂ Unit, x = WeylAlgebra.X ℂ () * ψ} := rfl

/-- Every left multiple $\psi b$ lies in `observerSubmodule`. -/
theorem mul_D_mem_observerSubmodule (ψ : WeylAlgebra ℂ Unit) :
    ψ * WeylAlgebra.D ℂ () ∈ observerSubmodule := by
  rw [observerSubmodule_def]
  exact Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨ψ, rfl⟩)

/-- Every right multiple $a \psi$ lies in `observerSubmodule`. -/
theorem X_mul_mem_observerSubmodule (ψ : WeylAlgebra ℂ Unit) :
    WeylAlgebra.X ℂ () * ψ ∈ observerSubmodule := by
  rw [observerSubmodule_def]
  exact Submodule.mem_sup_right (Submodule.subset_span ⟨ψ, rfl⟩)

/-- **Section 10.1 (lines 1295–1307)**: Quadratic truncation equilibrium identity in
`WeylAlgebra ℂ Unit` modulo the observer subspace $\ominus_0 = \Psi b + a \Psi$:
$$(1 + s(b - 1))(1 + s(a - 1)) - (1 + 2s(s - 1)) \in \Psi b + a \Psi.$$ -/
theorem quadratic_truncation_mod_observer (s : ℂ) :
    ((1 : WeylAlgebra ℂ Unit) + s • (WeylAlgebra.D ℂ () - 1)) *
      ((1 : WeylAlgebra ℂ Unit) + s • (WeylAlgebra.X ℂ () - 1)) -
      algebraMap ℂ (WeylAlgebra ℂ Unit) (1 + 2 * s * (s - 1)) ∈ observerSubmodule := by
  set a : WeylAlgebra ℂ Unit := WeylAlgebra.X ℂ ()
  set b : WeylAlgebra ℂ Unit := WeylAlgebra.D ℂ ()
  have hba : b * a = a * b + 1 := WeylAlgebra.D_mul_X_self ()
  have hexpand :
      ((1 : WeylAlgebra ℂ Unit) + s • (b - 1)) * (1 + s • (a - 1)) -
        algebraMap ℂ (WeylAlgebra ℂ Unit) (1 + 2 * s * (s - 1)) =
      (s - s ^ 2) • b + (s - s ^ 2) • a + (s ^ 2) • (a * b) := by
    rw [Algebra.algebraMap_eq_smul_one]
    have h1 : ((1 : WeylAlgebra ℂ Unit) + s • (b - 1)) * (1 + s • (a - 1)) =
        1 + s • (b - 1) + s • (a - 1) + (s ^ 2) • ((b - 1) * (a - 1)) := by
      rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_smul, ← sq]
      abel
    have h2 : (b - 1) * (a - 1) = a * b - a - b + (2 : ℂ) • (1 : WeylAlgebra ℂ Unit) := by
      have hsub : (b - 1) * (a - 1) = b * a - b - a + 1 := by noncomm_ring
      rw [hsub, hba, two_smul]
      abel
    rw [h1, h2, smul_sub, smul_sub, smul_add, smul_sub, smul_sub, smul_smul]
    have hscal : (1 : WeylAlgebra ℂ Unit) - s • (1 : WeylAlgebra ℂ Unit) -
        s • (1 : WeylAlgebra ℂ Unit) + (s ^ 2 * 2) • (1 : WeylAlgebra ℂ Unit) =
        (1 + 2 * s * (s - 1)) • (1 : WeylAlgebra ℂ Unit) := by
      have h1' : (1 : WeylAlgebra ℂ Unit) - s • 1 - s • 1 + (s ^ 2 * 2) • 1 =
          (1 : ℂ) • (1 : WeylAlgebra ℂ Unit) - s • 1 - s • 1 + (s ^ 2 * 2) • 1 := by
        rw [one_smul]
      rw [h1', ← sub_smul, ← sub_smul, ← add_smul]
      congr 1; ring
    rw [sub_smul, sub_smul]
    have hrearr :
        (1 : WeylAlgebra ℂ Unit) + (s • b - s • 1) + (s • a - s • 1) +
            (s ^ 2 • (a * b) - s ^ 2 • a - s ^ 2 • b + (s ^ 2 * 2) • 1) -
          (1 + 2 * s * (s - 1)) • 1 =
        ((1 : WeylAlgebra ℂ Unit) - s • 1 - s • 1 + (s ^ 2 * 2) • 1 -
          (1 + 2 * s * (s - 1)) • 1) +
        (s • b - s ^ 2 • b) + (s • a - s ^ 2 • a) + s ^ 2 • (a * b) := by
      abel
    rw [hrearr, hscal, sub_self, zero_add]
  rw [hexpand]
  have hb_mem : b ∈ observerSubmodule := by
    simpa [one_mul] using mul_D_mem_observerSubmodule 1
  have ha_mem : a ∈ observerSubmodule := by
    simpa [mul_one] using X_mul_mem_observerSubmodule 1
  have hab_mem : a * b ∈ observerSubmodule := X_mul_mem_observerSubmodule b
  exact observerSubmodule.add_mem
    (observerSubmodule.add_mem (observerSubmodule.smul_mem _ hb_mem)
      (observerSubmodule.smul_mem _ ha_mem))
    (observerSubmodule.smul_mem _ hab_mem)

end Papers.arxiv_1302_5033
