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

public import PaperLib.Analysis.QCalculus.QBinomial
public import PaperLib.NumberTheory.BernoulliPolynomial.EulerGenerating

/-!
# Foundations for Higher-Order $q$-Euler Polynomials and Multiple $q$-Euler Zeta Functions

Foundational definitions and analytic lemmas for the higher-order $q$-Euler polynomials,
generating functions, and multiple $q$-Euler zeta functions:

1. **Complex $q$-number algebra and sector scaling**: additive and negation laws for
   `QCalculus.qNumber`, multiplicative rescaling $[a w]_q = [a]_q [w]_{q^a}$ on principal-branch
   sectors $-\pi/a < \arg(q) \le \pi/a$, nonvanishing of $[x]_q$ for $\lVert q \rVert < 1$ and
   nonzero real $x$, uniform norm bounds along $\mathbb{N}$-shifts, and the complex $q \to 1$ limit.
2. **Multi-index geometric sums**: absolute summability of $c^{\sum_{i=1}^r m_i}$ over
   `Fin r → ℕ` for $\lVert c \rVert < 1$, evaluation to $(1 - c)^{-r}$, and binomial collapsing by
   `Fin r → ℕ` fiber cardinality $\binom{m + r - 1}{m}$.
3. **Classical higher-order Euler polynomials and numbers**: `higherOrderEulerSeries`,
   `higherOrderEulerPoly` ($E_n^{(r)}(x)$), and `higherOrderEulerNumber` ($E_n^{(r)}$) defined via
   the generating series $(2 / (e^t + 1))^r e^{xt}$, agreeing with `Polynomial.euler` at $r = 1$.

## Main declarations

* `Papers.arxiv_1312_6977.qNumber_add`, `Papers.arxiv_1312_6977.qNumber_neg`,
  `Papers.arxiv_1312_6977.cpow_nat_mul_eq_pow_cpow`,
  `Papers.arxiv_1312_6977.qNumber_mul_nat`, `Papers.arxiv_1312_6977.qNumber_mul_ofReal`,
  `Papers.arxiv_1312_6977.qNumber_ne_zero_of_norm_lt_one`,
  `Papers.arxiv_1312_6977.qNumber_two_ne_zero`,
  `Papers.arxiv_1312_6977.qNumber_pos_of_pos`, `Papers.arxiv_1312_6977.qNumber_ofReal`,
  `Papers.arxiv_1312_6977.tendsto_qNumber_nhdsNE_one`,
  `Papers.arxiv_1312_6977.norm_qNumber_add_nat_le`.
* `Papers.arxiv_1312_6977.finSuccNatEquiv`,
  `Papers.arxiv_1312_6977.hasSum_pow_sum_fin`,
  `Papers.arxiv_1312_6977.summable_pow_sum_fin`,
  `Papers.arxiv_1312_6977.summable_norm_pow_sum_fin`,
  `Papers.arxiv_1312_6977.tsum_pow_sum_fin`,
  `Papers.arxiv_1312_6977.hasSum_fin_eq_tsum_choose`,
  `Papers.arxiv_1312_6977.tsum_fin_eq_tsum_choose`.
* `Papers.arxiv_1312_6977.higherOrderEulerSeries`,
  `Papers.arxiv_1312_6977.higherOrderEulerPoly`,
  `Papers.arxiv_1312_6977.higherOrderEulerNumber`,
  `Papers.arxiv_1312_6977.higherOrderEulerPoly_one`,
  `Papers.arxiv_1312_6977.summable_norm_higherOrderEulerPoly`,
  `Papers.arxiv_1312_6977.hasSum_higherOrderEulerPoly`.

## Source correspondence

* `main.tex` (`arXiv:1312.6977v1`, `2013-12-25`), Section 1:
  - Line 43 (`[x]_q` and $\lim_{q \to 1} [x]_q = x$): `QCalculus.qNumber`,
    `Papers.arxiv_1312_6977.tendsto_qNumber_nhdsNE_one`.
  - Eq. (1) (lines 47–53): `Papers.arxiv_1312_6977.higherOrderEulerPoly`,
    `Papers.arxiv_1312_6977.higherOrderEulerNumber`,
    `Papers.arxiv_1312_6977.hasSum_higherOrderEulerPoly`.

## Formalization notes

None in the foundational definitions covered here (see `Papers/arxiv_1312_6977/README.md`
(`## Formalization Notes`) for notes on subsequent equations and theorems).
-/

@[expose] public section

namespace Papers.arxiv_1312_6977

open Finset Filter
open scoped Topology BigOperators PowerSeries

/-! ### Complex $q$-number identities, bounds, and limits -/

section QNumberIdentities

/-- Addition law $[x + y]_q = [x]_q + q^x [y]_q$ for `QCalculus.qNumber` when $q \ne 0$. -/
theorem qNumber_add {q : ℂ} (hq : q ≠ 0) (x y : ℂ) :
    QCalculus.qNumber q (x + y) =
      QCalculus.qNumber q x + q ^ x * QCalculus.qNumber q y := by
  by_cases hq1 : q = 1
  · subst hq1; simp [QCalculus.qNumber_def]
  · have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
    rw [QCalculus.qNumber_def, QCalculus.qNumber_def, QCalculus.qNumber_def,
      Complex.cpow_add _ _ hq]
    field_simp [h1q]
    ring

/-- Negation scaling law $q^x [-x]_q = -[x]_q$ for `QCalculus.qNumber` when $q \ne 0$. -/
theorem qNumber_neg {q : ℂ} (hq : q ≠ 0) (x : ℂ) :
    q ^ x * QCalculus.qNumber q (-x) = -QCalculus.qNumber q x := by
  have h := qNumber_add hq x (-x)
  rw [add_neg_cancel, QCalculus.qNumber_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- Principal-branch power law $(q^a)^w = q^{a w}$ when $q \ne 0$, $a > 0$, and
$-\pi/a < \arg(q) \le \pi/a$. -/
theorem cpow_nat_mul_eq_pow_cpow {q : ℂ} (hq : q ≠ 0) {a : ℕ} (ha : 0 < a)
    (harg_lo : -(Real.pi / a) < q.arg) (harg_hi : q.arg ≤ Real.pi / a) (w : ℂ) :
    (q ^ a) ^ w = q ^ ((a : ℂ) * w) := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hlog : Complex.log (q ^ a) = (a : ℂ) * Complex.log q := by
    have hpow : q ^ a = Complex.exp ((a : ℂ) * Complex.log q) := by
      rw [Complex.exp_nat_mul, Complex.exp_log hq]
    have him : -Real.pi < ((a : ℂ) * Complex.log q).im ∧
        ((a : ℂ) * Complex.log q).im ≤ Real.pi := by
      simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero,
        Complex.log_im]
      constructor
      · have h1 : -Real.pi / (a : ℝ) < q.arg := by rw [neg_div]; exact harg_lo
        have h2 : -Real.pi < q.arg * (a : ℝ) := (div_lt_iff₀ ha_pos).mp h1
        linarith
      · rw [mul_comm (a : ℝ) q.arg, ← le_div_iff₀ ha_pos]
        exact harg_hi
    rw [hpow, Complex.log_exp him.1 him.2]
  rw [Complex.cpow_def_of_ne_zero (pow_ne_zero a hq), Complex.cpow_def_of_ne_zero hq, hlog]
  ring_nf

/-- Rescaling identity $[a w]_q = [a]_q [w]_{q^a}$ for $a > 0$, $\lVert q \rVert < 1$, and
$-\pi/a < \arg(q) \le \pi/a$. -/
theorem qNumber_mul_nat {q : ℂ} (hq_norm : ‖q‖ < 1) {a : ℕ} (ha : 0 < a)
    (harg_lo : -(Real.pi / a) < q.arg) (harg_hi : q.arg ≤ Real.pi / a) (w : ℂ) :
    QCalculus.qNumber q ((a : ℂ) * w) =
      QCalculus.qNumber q (a : ℂ) * QCalculus.qNumber (q ^ a) w := by
  have hq1 : q ≠ 1 := fun h ↦ by simp [h] at hq_norm
  have hqa1 : q ^ a ≠ 1 := fun h ↦ by
    have hlt : ‖q ^ a‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq_norm ha.ne'
    rw [h, norm_one] at hlt; exact lt_irrefl 1 hlt
  by_cases hq0 : q = 0
  · subst hq0
    by_cases hw : w = 0
    · subst hw; simp [QCalculus.qNumber_zero]
    · have haw : (a : ℂ) * w ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr ha.ne') hw
      rw [QCalculus.qNumber_def, QCalculus.qNumber_def, QCalculus.qNumber_def,
        Complex.zero_cpow haw, Complex.zero_cpow (Nat.cast_ne_zero.mpr ha.ne'),
        zero_pow ha.ne', Complex.zero_cpow hw]
      norm_num
  · have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
    have h1qa : 1 - q ^ a ≠ 0 := sub_ne_zero.mpr (Ne.symm hqa1)
    rw [QCalculus.qNumber_def, QCalculus.qNumber_def, QCalculus.qNumber_def,
      cpow_nat_mul_eq_pow_cpow hq0 ha harg_lo harg_hi w, Complex.cpow_natCast]
    field_simp [h1q, h1qa]

/-- Rescaling identity $[a w]_q = [a]_q [w]_{q^a}$ for positive real $q \in (0, 1)$ and $a > 0$. -/
theorem qNumber_mul_ofReal {q : ℝ} (hq_pos : 0 < q) (hq_lt : q < 1) {a : ℕ} (ha : 0 < a)
    (w : ℂ) :
    QCalculus.qNumber (q : ℂ) ((a : ℂ) * w) =
      QCalculus.qNumber (q : ℂ) (a : ℂ) * QCalculus.qNumber ((q : ℂ) ^ a) w := by
  have hnorm : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hq_pos] using hq_lt
  have harg : (q : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg hq_pos.le
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  exact qNumber_mul_nat hnorm ha (by rw [harg, neg_lt_zero]; exact div_pos Real.pi_pos ha_pos)
    (by rw [harg]; exact (div_pos Real.pi_pos ha_pos).le) w

/-- Nonvanishing of $[x]_q$ when $\lVert q \rVert < 1$ and $x \in \mathbb{R}$ is nonzero. -/
theorem qNumber_ne_zero_of_norm_lt_one {q : ℂ} (hq : ‖q‖ < 1) {x : ℝ} (hx : x ≠ 0) :
    QCalculus.qNumber q (x : ℂ) ≠ 0 := by
  have hq1 : q ≠ 1 := fun h ↦ by simp [h] at hq
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
  rw [QCalculus.qNumber_def]
  refine div_ne_zero ?_ h1q
  by_cases hq0 : q = 0
  · subst hq0
    rw [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hx), sub_zero]
    exact one_ne_zero
  · intro hsub
    have hpow1 : q ^ (x : ℂ) = 1 := (sub_eq_zero.mp hsub).symm
    have hnorm_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
    have hnorm_eq : ‖q‖ ^ x = 1 := by
      calc
        ‖q‖ ^ x = Real.exp (Real.log ‖q‖ * x) := Real.rpow_def_of_pos hnorm_pos x
        _ = ‖Complex.exp ((x : ℂ) * Complex.log q)‖ := by
            rw [Complex.norm_exp]; simp [Complex.log_re, mul_comm]
        _ = ‖q ^ (x : ℂ)‖ := by rw [mul_comm (x : ℂ), ← Complex.cpow_def_of_ne_zero hq0]
        _ = 1 := by rw [hpow1, norm_one]
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · have hgt : 1 < ‖q‖ ^ x := by
        rw [← neg_neg x, Real.rpow_neg hnorm_pos.le, ← Real.inv_rpow hnorm_pos.le]
        exact Real.one_lt_rpow ((one_lt_inv₀ hnorm_pos).mpr hq) (neg_pos.mpr hneg)
      linarith
    · have hlt : ‖q‖ ^ x < 1 := Real.rpow_lt_one hnorm_pos.le hq hpos
      linarith

/-- Nonvanishing of $[2]_q$ when $\lVert q \rVert < 1$. -/
theorem qNumber_two_ne_zero {q : ℂ} (hq : ‖q‖ < 1) :
    QCalculus.qNumber q 2 ≠ 0 := by
  simpa using qNumber_ne_zero_of_norm_lt_one hq (by norm_num : (2 : ℝ) ≠ 0)

/-- Strict positivity of $[x]_q$ for $0 < q < 1$ and $x > 0$, in real form. -/
theorem qNumber_pos_of_pos {q : ℝ} (hq_pos : 0 < q) (hq_lt : q < 1) {x : ℝ} (hx : 0 < x) :
    0 < (1 - q ^ x) / (1 - q) :=
  div_pos (sub_pos.mpr (Real.rpow_lt_one hq_pos.le hq_lt hx)) (sub_pos.mpr hq_lt)

/-- Complex `QCalculus.qNumber` agrees with the real formula when $q > 0$ and $x \in \mathbb{R}$. -/
theorem qNumber_ofReal {q : ℝ} (hq_pos : 0 < q) (x : ℝ) :
    QCalculus.qNumber (q : ℂ) (x : ℂ) = (((1 - q ^ x) / (1 - q) : ℝ) : ℂ) := by
  rw [QCalculus.qNumber_def, ← Complex.ofReal_cpow hq_pos.le]
  push_cast; rfl

/-- Complex classical limit $\lim_{q \to 1,\, q \ne 1} [x]_q = x$ for every $x \in \mathbb{C}$. -/
theorem tendsto_qNumber_nhdsNE_one (x : ℂ) :
    Tendsto (fun q : ℂ ↦ QCalculus.qNumber q x) (𝓝[≠] (1 : ℂ)) (𝓝 x) := by
  have hderiv : HasDerivAt (fun q : ℂ ↦ q ^ x) x 1 := by
    simpa using (Complex.hasStrictDerivAt_cpow_const (c := x) Complex.one_mem_slitPlane).hasDerivAt
  have hslope : Tendsto (fun q : ℂ ↦ (q ^ x - 1) / (q - 1)) (𝓝[≠] (1 : ℂ)) (𝓝 x) :=
    (hasDerivAt_iff_tendsto_slope.mp hderiv).congr fun _ ↦ by simp [slope_def_field]
  refine hslope.congr fun q ↦ ?_
  rw [QCalculus.qNumber_def]
  have hneg : (1 - q ^ x) / (1 - q) = (q ^ x - 1) / (q - 1) := by
    rw [← neg_div_neg_eq, neg_sub, neg_sub]
  exact hneg.symm

/-- Uniform norm bound on $\lVert [m + x]_q \rVert$ across $m \in \mathbb{N}$ for
$\lVert q \rVert < 1$ and $x \in \mathbb{C}$. -/
theorem norm_qNumber_add_nat_le {q : ℂ} (hq : ‖q‖ < 1) (x : ℂ) (m : ℕ) :
    ‖QCalculus.qNumber q ((m : ℂ) + x)‖ ≤ (1 + ‖q ^ x‖) / ‖1 - q‖ := by
  rw [QCalculus.qNumber_def, norm_div]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  by_cases hq0 : q = 0
  · subst hq0
    by_cases hmx : (m : ℂ) + x = 0
    · rw [hmx, Complex.cpow_zero, sub_self, norm_zero]; positivity
    · rw [Complex.zero_cpow hmx, sub_zero, norm_one]
      exact le_add_of_nonneg_right (norm_nonneg _)
  · rw [Complex.cpow_add _ _ hq0, Complex.cpow_natCast]
    calc
      ‖1 - q ^ m * q ^ x‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ m * q ^ x‖ := norm_sub_le _ _
      _ = 1 + ‖q‖ ^ m * ‖q ^ x‖ := by rw [norm_one, norm_mul, norm_pow]
      _ ≤ 1 + 1 * ‖q ^ x‖ := by
        gcongr
        exact pow_le_one₀ (norm_nonneg q) hq.le
      _ = 1 + ‖q ^ x‖ := by rw [one_mul]

end QNumberIdentities

/-! ### Multi-index geometric sums and binomial collapsing -/

section MultiIndexSums

/-- Equivalence decomposing `Fin (r + 1) → ℕ` into head `m 0` and tail `Fin.tail m`. -/
def finSuccNatEquiv (r : ℕ) : (Fin (r + 1) → ℕ) ≃ ℕ × (Fin r → ℕ) where
  toFun m := (m 0, Fin.tail m)
  invFun p := Fin.cons p.1 p.2
  left_inv m := Fin.cons_self_tail m
  right_inv p := by ext <;> simp

@[simp]
theorem finSuccNatEquiv_apply (r : ℕ) (m : Fin (r + 1) → ℕ) :
    finSuccNatEquiv r m = (m 0, Fin.tail m) := rfl

@[simp]
theorem finSuccNatEquiv_symm_apply (r : ℕ) (p : ℕ × (Fin r → ℕ)) :
    (finSuccNatEquiv r).symm p = Fin.cons p.1 p.2 := rfl

private lemma hasSum_norm_pow_sum_fin {c : ℂ} (hc : ‖c‖ < 1) (r : ℕ) :
    HasSum (fun m : Fin r → ℕ ↦ ‖c‖ ^ (∑ i, m i)) ((1 - ‖c‖)⁻¹ ^ r) := by
  induction r with
  | zero =>
    have hfun : (fun m : Fin 0 → ℕ ↦ ‖c‖ ^ (∑ i, m i)) = fun _ ↦ (1 : ℝ) :=
      funext fun _ ↦ by simp
    rw [hfun, pow_zero]
    exact hasSum_unique _
  | succ r ih =>
    have h1 : HasSum (fun k : ℕ ↦ ‖c‖ ^ k) (1 - ‖c‖)⁻¹ :=
      hasSum_geometric_of_lt_one (norm_nonneg c) hc
    have h1s : Summable (fun k : ℕ ↦ ‖c‖ ^ k) :=
      summable_geometric_of_lt_one (norm_nonneg c) hc
    have hprod_s : Summable (fun p : ℕ × (Fin r → ℕ) ↦ ‖c‖ ^ p.1 * ‖c‖ ^ ∑ i, p.2 i) :=
      Summable.mul_of_nonneg (f := fun k : ℕ ↦ ‖c‖ ^ k) (g := fun m : Fin r → ℕ ↦ ‖c‖ ^ ∑ i, m i)
        h1s ih.summable (fun _ ↦ pow_nonneg (norm_nonneg c) _)
        (fun _ ↦ pow_nonneg (norm_nonneg c) _)
    have hprod_t : (∑' p : ℕ × (Fin r → ℕ), ‖c‖ ^ p.1 * ‖c‖ ^ ∑ i, p.2 i) =
        (1 - ‖c‖)⁻¹ ^ (r + 1) := by
      rw [← tsum_mul_tsum_of_summable_norm h1s.norm ih.summable.norm, h1.tsum_eq, ih.tsum_eq,
        pow_succ']
    have hprod : HasSum (fun p : ℕ × (Fin r → ℕ) ↦ ‖c‖ ^ p.1 * ‖c‖ ^ ∑ i, p.2 i)
        ((1 - ‖c‖)⁻¹ ^ (r + 1)) := hprod_t ▸ hprod_s.hasSum
    have heqv := ((finSuccNatEquiv r).hasSum_iff
      (f := fun p : ℕ × (Fin r → ℕ) ↦ ‖c‖ ^ p.1 * ‖c‖ ^ ∑ i, p.2 i)).mpr hprod
    refine heqv.congr_fun fun m ↦ ?_
    dsimp only [Function.comp_apply, finSuccNatEquiv, Equiv.coe_fn_mk]
    rw [Fin.sum_univ_succ, pow_add]; rfl

/-- Absolute summability of $c^{\sum_{i=1}^r m_i}$ over `Fin r → ℕ` when $\lVert c \rVert < 1$. -/
theorem summable_norm_pow_sum_fin {c : ℂ} (hc : ‖c‖ < 1) (r : ℕ) :
    Summable (fun m : Fin r → ℕ ↦ ‖c ^ (∑ i, m i)‖) :=
  (hasSum_norm_pow_sum_fin hc r).summable.congr fun _ ↦ (norm_pow c _).symm

/-- Summability of $c^{\sum_{i=1}^r m_i}$ over `Fin r → ℕ` when $\lVert c \rVert < 1$. -/
theorem summable_pow_sum_fin {c : ℂ} (hc : ‖c‖ < 1) (r : ℕ) :
    Summable (fun m : Fin r → ℕ ↦ c ^ (∑ i, m i)) :=
  (summable_norm_pow_sum_fin hc r).of_norm

/-- Multi-index geometric series identity
$\sum_{m_1,\dots,m_r=0}^\infty c^{m_1 + \cdots + m_r} = (1 - c)^{-r}$ for $\lVert c \rVert < 1$. -/
theorem hasSum_pow_sum_fin {c : ℂ} (hc : ‖c‖ < 1) (r : ℕ) :
    HasSum (fun m : Fin r → ℕ ↦ c ^ (∑ i, m i)) ((1 - c)⁻¹ ^ r) := by
  induction r with
  | zero =>
    have hfun : (fun m : Fin 0 → ℕ ↦ c ^ (∑ i, m i)) = fun _ ↦ (1 : ℂ) :=
      funext fun _ ↦ by simp
    rw [hfun, pow_zero]
    exact hasSum_unique _
  | succ r ih =>
    have h1 : HasSum (fun k : ℕ ↦ c ^ k) (1 - c)⁻¹ :=
      hasSum_geometric_of_norm_lt_one hc
    have h1n : Summable (fun k : ℕ ↦ ‖c ^ k‖) :=
      (summable_geometric_of_lt_one (norm_nonneg c) hc).congr fun k ↦ (norm_pow c k).symm
    have hprod_s : Summable (fun p : ℕ × (Fin r → ℕ) ↦ c ^ p.1 * c ^ ∑ i, p.2 i) :=
      summable_mul_of_summable_norm (f := fun k : ℕ ↦ c ^ k)
        (g := fun m : Fin r → ℕ ↦ c ^ ∑ i, m i) h1n (summable_norm_pow_sum_fin hc r)
    have hprod_t : (∑' p : ℕ × (Fin r → ℕ), c ^ p.1 * c ^ ∑ i, p.2 i) =
        (1 - c)⁻¹ ^ (r + 1) := by
      rw [← tsum_mul_tsum_of_summable_norm h1n (summable_norm_pow_sum_fin hc r),
        h1.tsum_eq, ih.tsum_eq, pow_succ']
    have hprod : HasSum (fun p : ℕ × (Fin r → ℕ) ↦ c ^ p.1 * c ^ ∑ i, p.2 i)
        ((1 - c)⁻¹ ^ (r + 1)) := hprod_t ▸ hprod_s.hasSum
    have heqv := ((finSuccNatEquiv r).hasSum_iff
      (f := fun p : ℕ × (Fin r → ℕ) ↦ c ^ p.1 * c ^ ∑ i, p.2 i)).mpr hprod
    refine heqv.congr_fun fun m ↦ ?_
    dsimp only [Function.comp_apply, finSuccNatEquiv, Equiv.coe_fn_mk]
    rw [Fin.sum_univ_succ, pow_add]; rfl

/-- `tsum` form of `Papers.arxiv_1312_6977.hasSum_pow_sum_fin`. -/
theorem tsum_pow_sum_fin {c : ℂ} (hc : ‖c‖ < 1) (r : ℕ) :
    (∑' m : Fin r → ℕ, c ^ (∑ i, m i)) = (1 - c)⁻¹ ^ r :=
  (hasSum_pow_sum_fin hc r).tsum_eq

private def finSumSet (r n : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun _ : Fin r ↦ Finset.range (n + 1)).filter fun m ↦ ∑ i, m i = n

private lemma mem_finSumSet_iff {r n : ℕ} {m : Fin r → ℕ} :
    m ∈ finSumSet r n ↔ ∑ i, m i = n := by
  simp only [finSumSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum i
  have hle : m i ≤ ∑ j, m j :=
    Finset.single_le_sum (fun j _ ↦ Nat.zero_le (m j)) (Finset.mem_univ i)
  omega

private lemma sum_range_choose_add (s n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), Nat.choose (k + s) k = Nat.choose (n + s + 1) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : n + 1 + s = n + s + 1 := by omega
    rw [h1, Nat.choose_succ_succ (n + s + 1) n]

private lemma card_finSumSet_eq (r n : ℕ) :
    (finSumSet r n).card = Nat.choose (n + r - 1) n := by
  induction r generalizing n with
  | zero =>
    cases n with
    | zero =>
      have h1 : finSumSet 0 0 = {fun _ ↦ 0} := by
        ext m; simp [mem_finSumSet_iff, Subsingleton.elim m (fun _ ↦ 0)]
      rw [h1, Finset.card_singleton]; rfl
    | succ n =>
      have h0 : finSumSet 0 (n + 1) = ∅ := by
        ext m; simp [mem_finSumSet_iff]
      rw [h0, Finset.card_empty]
      simp
  | succ r ih =>
    let emb : ℕ → (Fin r → ℕ) ↪ (Fin (r + 1) → ℕ) := fun k ↦
      ⟨fun t ↦ Fin.cons k t, fun t₁ t₂ h ↦ funext fun i ↦ by
        simpa using congr_fun h i.succ⟩
    have hbij : finSumSet (r + 1) n =
        (Finset.range (n + 1)).biUnion fun k ↦ (finSumSet r (n - k)).map (emb k) := by
      ext m
      simp only [mem_finSumSet_iff, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map]
      constructor
      · intro hsum
        rw [Fin.sum_univ_succ] at hsum
        have hm0 : m 0 ≤ n := by omega
        refine ⟨m 0, Nat.lt_succ_of_le hm0, Fin.tail m, ?_, Fin.cons_self_tail m⟩
        change ∑ i : Fin r, m i.succ = n - m 0
        omega
      · rintro ⟨k, hk, t, ht, rfl⟩
        rw [Fin.sum_univ_succ]
        change k + ∑ i : Fin r, t i = n
        omega
    rw [hbij, Finset.card_biUnion]
    · simp only [Finset.card_map, ih]
      cases r with
      | zero =>
        have h1 : ∑ x ∈ Finset.range (n + 1), Nat.choose (n - x + 0 - 1) (n - x) = 1 := by
          rw [Finset.sum_eq_single n]
          · simp
          · intro b hb hbn
            rw [Finset.mem_range] at hb
            have hpos : 0 < n - b := by omega
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
            rw [hm]; simp
          · intro hn; simp at hn
        rw [h1]; simp
      | succ s =>
        have hsum : ∑ x ∈ Finset.range (n + 1), Nat.choose (n - x + (s + 1) - 1) (n - x) =
            ∑ k ∈ Finset.range (n + 1), Nat.choose (k + s) k := by
          rw [← Finset.sum_range_reflect (fun k ↦ Nat.choose (k + s) k) (n + 1)]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [Finset.mem_range] at hx
          have hsub1 : n + 1 - 1 - x = n - x := by omega
          have hsub2 : n - x + (s + 1) - 1 = n - x + s := by omega
          rw [hsub1, hsub2]
        have hidx : n + s + 1 = n + (s + 1 + 1) - 1 := by omega
        rw [hsum, sum_range_choose_add s n, hidx]
    · intro k₁ _ k₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro s hs₁ hs₂
      rw [Finset.mem_map] at hs₁ hs₂
      rcases hs₁ with ⟨t₁, _, ht₁⟩
      rcases hs₂ with ⟨t₂, _, ht₂⟩
      have h0 : emb k₁ t₁ 0 = emb k₂ t₂ 0 := congr_fun (ht₁.trans ht₂.symm) 0
      simp only [emb] at h0
      exact hne h0

/-- Collapsing a convergent series over `Fin r → ℕ` depending only on $\sum_{i=1}^r m_i$ into a
1D series weighted by $\binom{m + r - 1}{m}$. -/
theorem hasSum_fin_eq_tsum_choose {f : ℕ → ℂ} {L : ℂ} (r : ℕ)
    (hf : HasSum (fun m : Fin r → ℕ ↦ f (∑ i, m i)) L) :
    HasSum (fun m : ℕ ↦ (Nat.choose (m + r - 1) m : ℂ) * f m) L := by
  let g : (Fin r → ℕ) → ℕ := fun m ↦ ∑ i, m i
  have hfib : HasSum (fun p : Σ n : ℕ, {m : Fin r → ℕ // g m = n} ↦ f p.1) L := by
    have h0 := ((Equiv.sigmaFiberEquiv g).hasSum_iff (f := fun m : Fin r → ℕ ↦ f (g m))).mpr hf
    exact h0.congr_fun fun ⟨_, m⟩ ↦ congrArg f m.2.symm
  exact hfib.sigma fun n ↦ by
    have heqv : {m : Fin r → ℕ // g m = n} ≃ finSumSet r n :=
      ⟨fun m ↦ ⟨m.1, mem_finSumSet_iff.mpr m.2⟩,
       fun m ↦ ⟨m.1, mem_finSumSet_iff.mp m.2⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hs : HasSum (fun _ : finSumSet r n ↦ f n) (((finSumSet r n).card : ℂ) * f n) := by
      simpa [nsmul_eq_mul] using hasSum_fintype (fun _ : finSumSet r n ↦ f n)
    rw [card_finSumSet_eq] at hs
    exact heqv.hasSum_iff.mpr hs

/-- `tsum` form of `Papers.arxiv_1312_6977.hasSum_fin_eq_tsum_choose`. -/
theorem tsum_fin_eq_tsum_choose {f : ℕ → ℂ} (r : ℕ)
    (hf : Summable (fun m : Fin r → ℕ ↦ f (∑ i, m i))) :
    (∑' m : Fin r → ℕ, f (∑ i, m i)) = ∑' m : ℕ, (Nat.choose (m + r - 1) m : ℂ) * f m :=
  ((hasSum_fin_eq_tsum_choose r hf.hasSum).tsum_eq).symm

end MultiIndexSums

/-! ### Classical higher-order Euler polynomials and numbers Eq. (1) -/

section ClassicalHigherOrderEuler

/-- Formal exponential generating power series
$\left(\frac{2}{e^t + 1}\right)^r e^{x t} = \sum_{n=0}^\infty E_n^{(r)}(x) \frac{t^n}{n!}$. -/
noncomputable def higherOrderEulerSeries (r : ℕ) (x : ℂ) : ℂ⟦X⟧ :=
  (PowerSeries.eulerPoly (0 : ℂ)) ^ r * PowerSeries.rescale x (PowerSeries.exp ℂ)

/-- Unfolding of `higherOrderEulerSeries`. -/
theorem higherOrderEulerSeries_def (r : ℕ) (x : ℂ) :
    higherOrderEulerSeries r x =
      (PowerSeries.eulerPoly (0 : ℂ)) ^ r * PowerSeries.rescale x (PowerSeries.exp ℂ) :=
  rfl

/-- Classical Euler polynomial of order $r$, $E_n^{(r)}(x)$. -/
noncomputable def higherOrderEulerPoly (n r : ℕ) (x : ℂ) : ℂ :=
  (n.factorial : ℂ) * PowerSeries.coeff n (higherOrderEulerSeries r x)

/-- Unfolding of `higherOrderEulerPoly`. -/
theorem higherOrderEulerPoly_def (n r : ℕ) (x : ℂ) :
    higherOrderEulerPoly n r x =
      (n.factorial : ℂ) * PowerSeries.coeff n (higherOrderEulerSeries r x) :=
  rfl

/-- Classical Euler number of order $r$, $E_n^{(r)} = E_n^{(r)}(0)$. -/
noncomputable def higherOrderEulerNumber (n r : ℕ) : ℂ :=
  higherOrderEulerPoly n r 0

/-- Unfolding of `higherOrderEulerNumber`. -/
theorem higherOrderEulerNumber_def (n r : ℕ) :
    higherOrderEulerNumber n r = higherOrderEulerPoly n r 0 :=
  rfl

/-- At order $r = 1$, `higherOrderEulerPoly n 1 x` coincides with `Polynomial.euler n` evaluated
at $x$. -/
@[simp, grind =]
theorem higherOrderEulerPoly_one (n : ℕ) (x : ℂ) :
    higherOrderEulerPoly n 1 x = Polynomial.aeval x (Polynomial.euler n) := by
  rw [higherOrderEulerPoly_def, higherOrderEulerSeries_def, pow_one,
    ← PowerSeries.eulerPoly_eq_eulerPoly_zero_mul_rescale_exp, PowerSeries.coeff_eulerPoly,
    Algebra.smul_def, map_inv₀, map_natCast]
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hfac]

private lemma hasSum_higherOrderEulerSeries_zero (r : ℕ) {t : ℂ} (ht : ‖t‖ < Real.pi) :
    HasSum (fun n : ℕ ↦ PowerSeries.coeff n ((PowerSeries.eulerPoly (0 : ℂ)) ^ r) * t ^ n)
      ((eulerGenKernel 0 t) ^ r) ∧
      Summable
        (fun n : ℕ ↦ ‖PowerSeries.coeff n ((PowerSeries.eulerPoly (0 : ℂ)) ^ r) * t ^ n‖) := by
  induction r with
  | zero =>
    rw [pow_zero]
    have h0 : ∀ n : ℕ, PowerSeries.coeff n (1 : ℂ⟦X⟧) * t ^ n =
        if n = 0 then (1 : ℂ) else 0 := by
      intro n; cases n <;> simp
    refine ⟨?_, ?_⟩
    · exact (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun n ↦ h0 n
    · exact (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).summable.congr fun n ↦ by
        rw [h0 n]; split_ifs <;> simp
  | succ r ih =>
    have h1 := hasSum_aeval_euler_mul_pow_div_factorial (0 : ℂ) ht
    have h1n := summable_norm_aeval_euler_mul_pow_div_factorial (0 : ℂ) ht
    have hcoeff1 : ∀ k : ℕ,
        PowerSeries.coeff k (PowerSeries.eulerPoly (0 : ℂ)) * t ^ k =
          Polynomial.aeval (0 : ℂ) (Polynomial.euler k) * t ^ k / (k.factorial : ℂ) := by
      intro k
      rw [PowerSeries.coeff_eulerPoly, Algebra.smul_def, map_inv₀, map_natCast]
      ring
    have h1' : HasSum (fun k : ℕ ↦ PowerSeries.coeff k (PowerSeries.eulerPoly (0 : ℂ)) * t ^ k)
        (eulerGenKernel 0 t) := h1.congr_fun fun k ↦ hcoeff1 k
    have h1n' : Summable
        (fun k : ℕ ↦ ‖PowerSeries.coeff k (PowerSeries.eulerPoly (0 : ℂ)) * t ^ k‖) :=
      h1n.congr fun k ↦ by rw [hcoeff1 k]
    have hanti : ∀ n : ℕ,
        (∑ kl ∈ antidiagonal n,
          (PowerSeries.coeff kl.1 ((PowerSeries.eulerPoly (0 : ℂ)) ^ r) * t ^ kl.1) *
          (PowerSeries.coeff kl.2 (PowerSeries.eulerPoly (0 : ℂ)) * t ^ kl.2)) =
        PowerSeries.coeff n ((PowerSeries.eulerPoly (0 : ℂ)) ^ (r + 1)) * t ^ n := by
      intro n
      rw [pow_succ, PowerSeries.coeff_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun kl hkl ↦ ?_
      rw [mem_antidiagonal] at hkl
      calc
        (PowerSeries.coeff kl.1 ((PowerSeries.eulerPoly (0 : ℂ)) ^ r) * t ^ kl.1) *
            (PowerSeries.coeff kl.2 (PowerSeries.eulerPoly (0 : ℂ)) * t ^ kl.2)
            = PowerSeries.coeff kl.1 ((PowerSeries.eulerPoly (0 : ℂ)) ^ r) *
                PowerSeries.coeff kl.2 (PowerSeries.eulerPoly (0 : ℂ)) *
                (t ^ kl.1 * t ^ kl.2) := by ring
        _ = PowerSeries.coeff kl.1 ((PowerSeries.eulerPoly (0 : ℂ)) ^ r) *
              PowerSeries.coeff kl.2 (PowerSeries.eulerPoly (0 : ℂ)) * t ^ n := by
            rw [← pow_add, hkl]
    have hsum_anti : Summable (fun n : ℕ ↦
        ‖PowerSeries.coeff n ((PowerSeries.eulerPoly (0 : ℂ)) ^ (r + 1)) * t ^ n‖) := by
      refine (summable_norm_sum_mul_antidiagonal_of_summable_norm ih.2 h1n').congr fun n ↦ ?_
      rw [hanti n]
    have htsum := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ih.2 h1n'
    rw [ih.1.tsum_eq, h1'.tsum_eq, ← pow_succ, tsum_congr hanti] at htsum
    refine ⟨?_, hsum_anti⟩
    have hs := hsum_anti.of_norm.hasSum
    rw [← htsum] at hs
    exact hs

/-- Absolute summability of the exponential generating series for classical Euler polynomials of
order $r$ on $\lVert t \rVert < \pi$. -/
theorem summable_norm_higherOrderEulerPoly (r : ℕ) (x : ℂ) {t : ℂ} (ht : ‖t‖ < Real.pi) :
    Summable (fun n : ℕ ↦ ‖higherOrderEulerPoly n r x * t ^ n / (n.factorial : ℂ)‖) := by
  have hz := hasSum_higherOrderEulerSeries_zero r ht
  have hexp_term : ∀ k : ℕ,
      PowerSeries.coeff k (PowerSeries.rescale x (PowerSeries.exp ℂ)) * t ^ k =
        (x * t) ^ k / (k.factorial : ℂ) := by
    intro k
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, map_div₀, map_one, map_natCast, mul_pow]
    ring
  have hexpn : Summable
      (fun k : ℕ ↦ ‖PowerSeries.coeff k (PowerSeries.rescale x (PowerSeries.exp ℂ)) * t ^ k‖) := by
    have hpow : Summable (fun k : ℕ ↦ ‖x * t‖ ^ k / (k.factorial : ℝ)) :=
      Real.summable_pow_div_factorial ‖x * t‖
    refine hpow.congr fun k ↦ ?_
    rw [hexp_term k, norm_div, norm_pow, Complex.norm_natCast]
  have hanti : ∀ n : ℕ,
      (∑ kl ∈ antidiagonal n,
        (PowerSeries.coeff kl.1 ((PowerSeries.eulerPoly (0 : ℂ)) ^ r) * t ^ kl.1) *
        (PowerSeries.coeff kl.2 (PowerSeries.rescale x (PowerSeries.exp ℂ)) * t ^ kl.2)) =
      higherOrderEulerPoly n r x * t ^ n / (n.factorial : ℂ) := by
    intro n
    rw [higherOrderEulerPoly_def, higherOrderEulerSeries_def, PowerSeries.coeff_mul]
    have hmul : (∑ kl ∈ antidiagonal n,
        (PowerSeries.coeff kl.1 ((PowerSeries.eulerPoly (0 : ℂ)) ^ r) * t ^ kl.1) *
        (PowerSeries.coeff kl.2 (PowerSeries.rescale x (PowerSeries.exp ℂ)) * t ^ kl.2)) =
        (∑ kl ∈ antidiagonal n,
          PowerSeries.coeff kl.1 ((PowerSeries.eulerPoly (0 : ℂ)) ^ r) *
          PowerSeries.coeff kl.2 (PowerSeries.rescale x (PowerSeries.exp ℂ))) * t ^ n := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun kl hkl ↦ ?_
      rw [mem_antidiagonal] at hkl
      calc
        (PowerSeries.coeff kl.1 ((PowerSeries.eulerPoly (0 : ℂ)) ^ r) * t ^ kl.1) *
            (PowerSeries.coeff kl.2 (PowerSeries.rescale x (PowerSeries.exp ℂ)) * t ^ kl.2)
            = PowerSeries.coeff kl.1 ((PowerSeries.eulerPoly (0 : ℂ)) ^ r) *
                PowerSeries.coeff kl.2 (PowerSeries.rescale x (PowerSeries.exp ℂ)) *
                (t ^ kl.1 * t ^ kl.2) := by ring
        _ = PowerSeries.coeff kl.1 ((PowerSeries.eulerPoly (0 : ℂ)) ^ r) *
              PowerSeries.coeff kl.2 (PowerSeries.rescale x (PowerSeries.exp ℂ)) * t ^ n := by
            rw [← pow_add, hkl]
    rw [hmul]
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hfac]
  exact (summable_norm_sum_mul_antidiagonal_of_summable_norm hz.2 hexpn).congr fun n ↦ by
    rw [hanti n]

/-- Convergent exponential generating series for classical Euler polynomials of order $r$:
for $\lVert t \rVert < \pi$,
$\sum_{n=0}^\infty E_n^{(r)}(x) \frac{t^n}{n!} = \left(\frac{2}{e^t + 1}\right)^r e^{x t}$. -/
theorem hasSum_higherOrderEulerPoly (r : ℕ) (x : ℂ) {t : ℂ} (ht : ‖t‖ < Real.pi) :
    HasSum (fun n : ℕ ↦ higherOrderEulerPoly n r x * t ^ n / (n.factorial : ℂ))
      ((2 / (Complex.exp t + 1)) ^ r * Complex.exp (x * t)) := by
  have hz := hasSum_higherOrderEulerSeries_zero r ht
  have hexp_term : ∀ k : ℕ,
      PowerSeries.coeff k (PowerSeries.rescale x (PowerSeries.exp ℂ)) * t ^ k =
        (x * t) ^ k / (k.factorial : ℂ) := by
    intro k
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, map_div₀, map_one, map_natCast, mul_pow]
    ring
  have hexp : HasSum
      (fun k : ℕ ↦ PowerSeries.coeff k (PowerSeries.rescale x (PowerSeries.exp ℂ)) * t ^ k)
      (Complex.exp (x * t)) := by
    have hser := (NormedSpace.expSeries_summable (𝕂 := ℂ) (𝔸 := ℂ) (x * t)).hasSum
    have hexp_eq : Complex.exp (x * t) = ∑' n : ℕ, (x * t) ^ n / (n.factorial : ℂ) := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    have hdiv : Summable (fun n : ℕ ↦ (x * t) ^ n / (n.factorial : ℂ)) := by
      refine hser.summable.congr fun n ↦ ?_
      rw [NormedSpace.expSeries_apply_eq, smul_eq_mul, div_eq_inv_mul]
    have hs := hdiv.hasSum
    rw [← hexp_eq] at hs
    exact hs.congr_fun fun k ↦ hexp_term k
  have hexpn : Summable
      (fun k : ℕ ↦ ‖PowerSeries.coeff k (PowerSeries.rescale x (PowerSeries.exp ℂ)) * t ^ k‖) := by
    have hpow : Summable (fun k : ℕ ↦ ‖x * t‖ ^ k / (k.factorial : ℝ)) :=
      Real.summable_pow_div_factorial ‖x * t‖
    refine hpow.congr fun k ↦ ?_
    rw [hexp_term k, norm_div, norm_pow, Complex.norm_natCast]
  have hanti : ∀ n : ℕ,
      (∑ kl ∈ antidiagonal n,
        (PowerSeries.coeff kl.1 ((PowerSeries.eulerPoly (0 : ℂ)) ^ r) * t ^ kl.1) *
        (PowerSeries.coeff kl.2 (PowerSeries.rescale x (PowerSeries.exp ℂ)) * t ^ kl.2)) =
      higherOrderEulerPoly n r x * t ^ n / (n.factorial : ℂ) := by
    intro n
    rw [higherOrderEulerPoly_def, higherOrderEulerSeries_def, PowerSeries.coeff_mul]
    have hmul : (∑ kl ∈ antidiagonal n,
        (PowerSeries.coeff kl.1 ((PowerSeries.eulerPoly (0 : ℂ)) ^ r) * t ^ kl.1) *
        (PowerSeries.coeff kl.2 (PowerSeries.rescale x (PowerSeries.exp ℂ)) * t ^ kl.2)) =
        (∑ kl ∈ antidiagonal n,
          PowerSeries.coeff kl.1 ((PowerSeries.eulerPoly (0 : ℂ)) ^ r) *
          PowerSeries.coeff kl.2 (PowerSeries.rescale x (PowerSeries.exp ℂ))) * t ^ n := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun kl hkl ↦ ?_
      rw [mem_antidiagonal] at hkl
      calc
        (PowerSeries.coeff kl.1 ((PowerSeries.eulerPoly (0 : ℂ)) ^ r) * t ^ kl.1) *
            (PowerSeries.coeff kl.2 (PowerSeries.rescale x (PowerSeries.exp ℂ)) * t ^ kl.2)
            = PowerSeries.coeff kl.1 ((PowerSeries.eulerPoly (0 : ℂ)) ^ r) *
                PowerSeries.coeff kl.2 (PowerSeries.rescale x (PowerSeries.exp ℂ)) *
                (t ^ kl.1 * t ^ kl.2) := by ring
        _ = PowerSeries.coeff kl.1 ((PowerSeries.eulerPoly (0 : ℂ)) ^ r) *
              PowerSeries.coeff kl.2 (PowerSeries.rescale x (PowerSeries.exp ℂ)) * t ^ n := by
            rw [← pow_add, hkl]
    rw [hmul]
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hfac]
  have hsum_anti : Summable (fun n : ℕ ↦ higherOrderEulerPoly n r x * t ^ n / (n.factorial : ℂ)) :=
    (summable_norm_higherOrderEulerPoly r x ht).of_norm
  have htsum := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hz.2 hexpn
  have hker : eulerGenKernel 0 t = 2 / (Complex.exp t + 1) := by
    rw [eulerGenKernel_def, zero_mul, Complex.exp_zero, mul_one]
  rw [hz.1.tsum_eq, hexp.tsum_eq, hker, tsum_congr hanti] at htsum
  have hhas := hsum_anti.hasSum
  rw [← htsum] at hhas
  exact hhas

end ClassicalHigherOrderEuler

end Papers.arxiv_1312_6977
