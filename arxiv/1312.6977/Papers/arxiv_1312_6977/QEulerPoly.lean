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

public import Papers.arxiv_1312_6977.Basic

/-!
# Higher-Order $q$-Euler Polynomials and Analytic Generating Functions

Formalization of the higher-order $q$-Euler polynomials $E_{n,q}^{(r)}(x)$, higher-order
$q$-Euler numbers $E_{n,q}^{(r)}$, their exponential generating function $F_q^{(r)}(t, x)$, and
the finite-difference and binomial addition identities Eqs. (3), (9), (14), (15), and (16) from
Section 1 and Section 2 of `arXiv:1312.6977v1` (`2013-12-25`):

1. **Generating function and polynomial coefficients Eq. (2)**:
   `qEulerGenFun` ($F_q^{(r)}(t, x)$), `qEulerPoly` ($E_{n,q}^{(r)}(x)$), and `qEulerNumber`
   ($E_{n,q}^{(r)} = E_{n,q}^{(r)}(0)$), proved to satisfy the convergent expansion
   `hasSum_qEulerGenFun` on all $t \in \mathbb{C}$, the closed evaluation
   `qEulerPoly_eq_sum_choose`, and the multiplicative shift identity `qEulerGenFun_add_eq`.
2. **Polynomial binomial law Eq. (3) and generalized addition law Eq. (9)**:
   $E_{n,q}^{(r)}(x) = \sum_{l=0}^n \binom{n}{l} q^{lx} E_{l,q}^{(r)} [x]_q^{n-l}$ and
   $E_{n,q}^{(r)}(x + y) = \sum_{i=0}^n \binom{n}{i} q^{xi} E_{i,q}^{(r)}(y) [x]_q^{n-i}$.
3. **Symmetric generating and binomial convolution identities Eqs. (14)–(16)**:
   For $\lVert q \rVert < 1$, Eq. (3) holds unconditionally (with `q ≠ 0` required in Eq. (9) and
   Eqs. (14)–(16)), and the symmetric identities hold for all $x, y \in \mathbb{C}$ and
   $m, n, r \in \mathbb{N}$.

## Main declarations

* `Papers.arxiv_1312_6977.qEulerGenFun`, `Papers.arxiv_1312_6977.qEulerPoly`,
  `Papers.arxiv_1312_6977.qEulerNumber`.
* `Papers.arxiv_1312_6977.summable_qEulerGenFun_term`,
  `Papers.arxiv_1312_6977.hasSum_qEulerGenFun`,
  `Papers.arxiv_1312_6977.qEulerGenFun_add_eq`,
  `Papers.arxiv_1312_6977.qEulerGenFun_zero_order`.
* `Papers.arxiv_1312_6977.qEulerPoly_eq_tsum`,
  `Papers.arxiv_1312_6977.qEulerPoly_eq_sum_choose`,
  `Papers.arxiv_1312_6977.qEulerNumber_recurrence`.
* `Papers.arxiv_1312_6977.qEulerPoly_eq_sum_binomial`,
  `Papers.arxiv_1312_6977.qEulerPoly_add`.
* `Papers.arxiv_1312_6977.qEulerGenFun_symm_eq`,
  `Papers.arxiv_1312_6977.sum_choose_qEulerPoly_symm_aux`,
  `Papers.arxiv_1312_6977.sum_choose_qEulerPoly_symm`.

## Source correspondence

* `main.tex` (`arXiv:1312.6977v1`, `2013-12-25`):
  - Section 1, Eq. (2) (lines 57–60, 65–66): `Papers.arxiv_1312_6977.qEulerGenFun`,
    `Papers.arxiv_1312_6977.qEulerPoly`, `Papers.arxiv_1312_6977.qEulerNumber`,
    `Papers.arxiv_1312_6977.hasSum_qEulerGenFun`.
  - Section 1, Eq. (3) (lines 72–77): `Papers.arxiv_1312_6977.qEulerPoly_eq_sum_binomial`.
  - Section 2, Eq. (9) (lines 167–169): `Papers.arxiv_1312_6977.qEulerPoly_add`.
  - Section 2, Eq. (14) (lines 216–219): `Papers.arxiv_1312_6977.qEulerGenFun_symm_eq`.
  - Section 2, Eq. (15) (lines 223–227): `Papers.arxiv_1312_6977.sum_choose_qEulerPoly_symm_aux`.
  - Section 2, Eq. (16) (lines 230–234): `Papers.arxiv_1312_6977.sum_choose_qEulerPoly_symm`.

## Formalization notes

None for the declarations in this file when $q \ne 0$ and $\lVert q \rVert < 1$ (see
`Papers/arxiv_1312_6977/README.md` (`## Formalization Notes`) for branch-cut and misprint notes on
Eqs. (4)–(13) and Theorems 1–3).
-/

@[expose] public section

namespace Papers.arxiv_1312_6977

open Finset Filter Complex
open scoped Topology BigOperators Nat

/-! ### Higher-order $q$-Euler generating function and polynomials Eq. (2) -/

section QEulerDefinitions

/-- Exponential generating function
$F_q^{(r)}(t, x) = [2]_q^r \sum_{m_1, \dots, m_r = 0}^\infty (-q)^{m_1 + \dots + m_r}
e^{[m_1 + \dots + m_r + x]_q t}$. -/
noncomputable def qEulerGenFun (r : ℕ) (q t x : ℂ) : ℂ :=
  (QCalculus.qNumber q 2) ^ r *
    ∑' m : Fin r → ℕ, (-q) ^ (∑ i, m i) * Complex.exp (QCalculus.qNumber q ((∑ i, m i : ℕ) + x) * t)

/-- Unfolding of `qEulerGenFun`. -/
theorem qEulerGenFun_def (r : ℕ) (q t x : ℂ) :
    qEulerGenFun r q t x = (QCalculus.qNumber q 2) ^ r *
      ∑' m : Fin r → ℕ, (-q) ^ (∑ i, m i) *
        Complex.exp (QCalculus.qNumber q ((∑ i, m i : ℕ) + x) * t) :=
  rfl

/-- Higher-order $q$-Euler polynomial $E_{n,q}^{(r)}(x)$ defined directly by its multi-index
moment series $[2]_q^r \sum_{m_1, \dots, m_r = 0}^\infty (-q)^{m_1 + \dots + m_r}
[m_1 + \dots + m_r + x]_q^n$, matching the Taylor coefficient of $t^n / n!$ in `qEulerGenFun`. -/
noncomputable def qEulerPoly (n r : ℕ) (q x : ℂ) : ℂ :=
  (QCalculus.qNumber q 2) ^ r *
    ∑' m : Fin r → ℕ, (-q) ^ (∑ i, m i) * (QCalculus.qNumber q ((∑ i, m i : ℕ) + x)) ^ n

/-- Unfolding of `qEulerPoly`. -/
theorem qEulerPoly_def (n r : ℕ) (q x : ℂ) :
    qEulerPoly n r q x = (QCalculus.qNumber q 2) ^ r *
      ∑' m : Fin r → ℕ, (-q) ^ (∑ i, m i) * (QCalculus.qNumber q ((∑ i, m i : ℕ) + x)) ^ n :=
  rfl

/-- Higher-order $q$-Euler number $E_{n,q}^{(r)} = E_{n,q}^{(r)}(0)$. -/
noncomputable def qEulerNumber (n r : ℕ) (q : ℂ) : ℂ :=
  qEulerPoly n r q 0

/-- Unfolding of `qEulerNumber`. -/
theorem qEulerNumber_def (n r : ℕ) (q : ℂ) :
    qEulerNumber n r q = qEulerPoly n r q 0 :=
  rfl

/-- At order $r = 0$, $F_q^{(0)}(t, x) = e^{[x]_q t}$. -/
@[simp, grind =]
theorem qEulerGenFun_zero_order (q t x : ℂ) :
    qEulerGenFun 0 q t x = Complex.exp (QCalculus.qNumber q x * t) := by
  simp [qEulerGenFun_def]

/-- At order $r = 0$, $E_{n,q}^{(0)}(x) = [x]_q^n$. -/
@[simp, grind =]
theorem qEulerPoly_zero_order (n : ℕ) (q x : ℂ) :
    qEulerPoly n 0 q x = (QCalculus.qNumber q x) ^ n := by
  simp [qEulerPoly_def]

/-- At order $r = 0$ and $x = 0$, $E_{0,q}^{(0)} = 1$ and $E_{n,q}^{(0)} = 0$ for $n \ge 1$. -/
@[simp, grind =]
theorem qEulerNumber_zero_order (n : ℕ) (q : ℂ) :
    qEulerNumber n 0 q = if n = 0 then 1 else 0 := by
  rw [qEulerNumber_def, qEulerPoly_zero_order, QCalculus.qNumber_zero]
  cases n <;> simp

/-- At degree $n = 0$ and $\lVert q \rVert < 1$, $E_{0,q}^{(r)}(x) = ([2]_q / (1 + q))^r = 1$. -/
@[simp, grind =]
theorem qEulerPoly_zero_deg (r : ℕ) {q : ℂ} (hq : ‖q‖ < 1) (x : ℂ) :
    qEulerPoly 0 r q x = 1 := by
  rw [qEulerPoly_def]
  have hnorm : ‖-q‖ < 1 := by simpa using hq
  have hts : (∑' m : Fin r → ℕ, (-q) ^ (∑ i, m i) *
      (QCalculus.qNumber q ((∑ i, m i : ℕ) + x)) ^ 0) = (1 - (-q))⁻¹ ^ r := by
    simp only [pow_zero, mul_one]
    exact tsum_pow_sum_fin hnorm r
  rw [hts, ← mul_pow]
  have hq1 : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hq
  have h2q : QCalculus.qNumber q 2 = 1 + q := by
    rw [QCalculus.qNumber_def]
    have hsq : (1 : ℂ) - q ^ (2 : ℂ) = (1 - q) * (1 + q) := by
      rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; ring
    rw [hsq, mul_div_cancel_left₀ _ hq1]
  have h1q : (1 : ℂ) - (-q) = 1 + q := by ring
  have h1pq : (1 : ℂ) + q ≠ 0 := fun h ↦ by
    have hqn : q = -1 := eq_neg_of_add_eq_zero_right h
    rw [hqn, norm_neg, norm_one] at hq
    exact lt_irrefl 1 hq
  rw [h2q, h1q, mul_inv_cancel₀ h1pq, one_pow]

/-- Absolute summability of the multi-index series defining `qEulerGenFun` for
$\lVert q \rVert < 1$. -/
theorem summable_norm_qEulerGenFun_term (r : ℕ) {q : ℂ} (hq : ‖q‖ < 1) (t x : ℂ) :
    Summable fun m : Fin r → ℕ ↦
      ‖(-q) ^ (∑ i, m i) * Complex.exp (QCalculus.qNumber q ((∑ i, m i : ℕ) + x) * t)‖ := by
  have hnorm : ‖-q‖ < 1 := by simpa using hq
  set B : ℝ := Real.exp (((1 + ‖q ^ x‖) / ‖1 - q‖) * ‖t‖)
  refine ((summable_norm_pow_sum_fin hnorm r).mul_right B).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  rw [norm_mul, Complex.norm_exp]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  calc
    (QCalculus.qNumber q ((∑ i, m i : ℕ) + x) * t).re
        ≤ ‖QCalculus.qNumber q ((∑ i, m i : ℕ) + x) * t‖ := Complex.re_le_norm _
    _ = ‖QCalculus.qNumber q ((∑ i, m i : ℕ) + x)‖ * ‖t‖ := norm_mul _ _
    _ ≤ ((1 + ‖q ^ x‖) / ‖1 - q‖) * ‖t‖ :=
        mul_le_mul_of_nonneg_right (norm_qNumber_add_nat_le hq x _) (norm_nonneg t)

/-- Summability of the multi-index series defining `qEulerGenFun` for $\lVert q \rVert < 1$. -/
theorem summable_qEulerGenFun_term (r : ℕ) {q : ℂ} (hq : ‖q‖ < 1) (t x : ℂ) :
    Summable fun m : Fin r → ℕ ↦
      (-q) ^ (∑ i, m i) * Complex.exp (QCalculus.qNumber q ((∑ i, m i : ℕ) + x) * t) :=
  (summable_norm_qEulerGenFun_term r hq t x).of_norm

/-- Absolute summability of the multi-index series defining `qEulerPoly` for
$\lVert q \rVert < 1$. -/
theorem summable_norm_qEulerPoly_term (n r : ℕ) {q : ℂ} (hq : ‖q‖ < 1) (x : ℂ) :
    Summable fun m : Fin r → ℕ ↦
      ‖(-q) ^ (∑ i, m i) * (QCalculus.qNumber q ((∑ i, m i : ℕ) + x)) ^ n‖ := by
  have hnorm : ‖-q‖ < 1 := by simpa using hq
  set B : ℝ := ((1 + ‖q ^ x‖) / ‖1 - q‖) ^ n
  refine ((summable_norm_pow_sum_fin hnorm r).mul_right B).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  rw [norm_mul, norm_pow, norm_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_qNumber_add_nat_le hq x _) n) (by positivity)

/-- Summability of the multi-index series defining `qEulerPoly` for $\lVert q \rVert < 1$. -/
theorem summable_qEulerPoly_term (n r : ℕ) {q : ℂ} (hq : ‖q‖ < 1) (x : ℂ) :
    Summable fun m : Fin r → ℕ ↦
      (-q) ^ (∑ i, m i) * (QCalculus.qNumber q ((∑ i, m i : ℕ) + x)) ^ n :=
  (summable_norm_qEulerPoly_term n r hq x).of_norm

private lemma summable_norm_qEulerGenFun_double (r : ℕ) {q : ℂ} (hq : ‖q‖ < 1) (t x : ℂ) :
    Summable fun p : (Fin r → ℕ) × ℕ ↦
      ‖(QCalculus.qNumber q 2) ^ r *
        ((-q) ^ (∑ i, p.1 i) *
          ((QCalculus.qNumber q ((∑ i, p.1 i : ℕ) + x) * t) ^ p.2 / (p.2.factorial : ℂ)))‖ := by
  have hnorm : ‖-q‖ < 1 := by simpa using hq
  set M : ℝ := (1 + ‖q ^ x‖) / ‖1 - q‖
  set C : ℝ := ‖(QCalculus.qNumber q 2) ^ r‖
  have hexp : Summable fun n : ℕ ↦ (M * ‖t‖) ^ n / (n.factorial : ℝ) :=
    Real.summable_pow_div_factorial (M * ‖t‖)
  have hprod : Summable fun p : (Fin r → ℕ) × ℕ ↦
      C * (‖(-q) ^ (∑ i, p.1 i)‖ * ((M * ‖t‖) ^ p.2 / (p.2.factorial : ℝ))) :=
    (Summable.mul_of_nonneg (f := fun m : Fin r → ℕ ↦ ‖(-q) ^ (∑ i, m i)‖)
      (g := fun n : ℕ ↦ (M * ‖t‖) ^ n / (n.factorial : ℝ))
      (summable_norm_pow_sum_fin hnorm r) hexp
      (fun _ ↦ norm_nonneg _) (fun _ ↦ by positivity)).mul_left C
  refine hprod.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨m, n⟩ ↦ ?_
  rw [norm_mul, norm_mul, norm_div, Complex.norm_natCast, norm_pow, norm_pow, norm_pow, norm_mul]
  dsimp only [C]
  rw [norm_pow]
  gcongr
  exact norm_qNumber_add_nat_le hq x _

/-- Exponential generating series for the higher-order $q$-Euler polynomials:
for $\lVert q \rVert < 1$ and all $r \in \mathbb{N}$, $t, x \in \mathbb{C}$,
$\sum_{n=0}^\infty E_{n,q}^{(r)}(x) \frac{t^n}{n!} = F_q^{(r)}(t, x)$. -/
theorem hasSum_qEulerGenFun (r : ℕ) {q : ℂ} (hq : ‖q‖ < 1) (t x : ℂ) :
    HasSum (fun n : ℕ ↦ qEulerPoly n r q x * t ^ n / (n.factorial : ℂ))
      (qEulerGenFun r q t x) := by
  let g : (Fin r → ℕ) → ℕ → ℂ := fun m n ↦
    (QCalculus.qNumber q 2) ^ r *
      ((-q) ^ (∑ i, m i) *
        ((QCalculus.qNumber q ((∑ i, m i : ℕ) + x) * t) ^ n / (n.factorial : ℂ)))
  have hdouble_n : Summable (Function.uncurry g) :=
    (summable_norm_qEulerGenFun_double r hq t x).of_norm
  have hrow : ∀ m : Fin r → ℕ,
      HasSum (fun n : ℕ ↦ g m n)
        ((QCalculus.qNumber q 2) ^ r *
          ((-q) ^ (∑ i, m i) * Complex.exp (QCalculus.qNumber q ((∑ i, m i : ℕ) + x) * t))) := by
    intro m
    have hexp_has : HasSum (fun n : ℕ ↦
        (QCalculus.qNumber q ((∑ i, m i : ℕ) + x) * t) ^ n / (n.factorial : ℂ))
        (Complex.exp (QCalculus.qNumber q ((∑ i, m i : ℕ) + x) * t)) := by
      have hser := (NormedSpace.expSeries_summable (𝕂 := ℂ) (𝔸 := ℂ)
        (QCalculus.qNumber q ((∑ i, m i : ℕ) + x) * t)).hasSum
      have heq : Complex.exp (QCalculus.qNumber q ((∑ i, m i : ℕ) + x) * t) =
          ∑' n : ℕ, (QCalculus.qNumber q ((∑ i, m i : ℕ) + x) * t) ^ n / (n.factorial : ℂ) := by
        rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
      rw [heq]
      refine (hser.summable.congr fun n ↦ ?_).hasSum
      rw [NormedSpace.expSeries_apply_eq, smul_eq_mul, div_eq_inv_mul]
    exact (hexp_has.mul_left _).mul_left _
  have hcol : ∀ n : ℕ,
      HasSum (fun m : Fin r → ℕ ↦ g m n)
        (qEulerPoly n r q x * t ^ n / (n.factorial : ℂ)) := by
    intro n
    have hs := ((summable_qEulerPoly_term n r hq x).hasSum.mul_left
      ((QCalculus.qNumber q 2) ^ r)).mul_right (t ^ n / (n.factorial : ℂ))
    rw [← qEulerPoly_def, ← mul_div_assoc] at hs
    refine hs.congr_fun fun m ↦ ?_
    dsimp only [g]
    rw [mul_pow]
    ring
  have hF : HasSum (fun m : Fin r → ℕ ↦ ∑' n : ℕ, g m n) (qEulerGenFun r q t x) := by
    have h0 := (summable_qEulerGenFun_term r hq t x).hasSum.mul_left ((QCalculus.qNumber q 2) ^ r)
    rw [← qEulerGenFun_def] at h0
    exact h0.congr_fun fun m ↦ (hrow m).tsum_eq
  have htot : HasSum (Function.uncurry g) (qEulerGenFun r q t x) := by
    have ht := hdouble_n.hasSum
    have hsum1 : (∑' p : (Fin r → ℕ) × ℕ, g p.1 p.2) = ∑' m, ∑' n, g m n :=
      hdouble_n.tsum_prod
    have hsum2 : (∑' m : Fin r → ℕ, ∑' n : ℕ, g m n) = qEulerGenFun r q t x := hF.tsum_eq
    rw [← hsum2, ← hsum1]
    exact ht
  have hcol_sum : HasSum (fun n : ℕ ↦ ∑' m : Fin r → ℕ, g m n) (qEulerGenFun r q t x) := by
    have hswap : HasSum (Function.uncurry (fun n m ↦ g m n)) (qEulerGenFun r q t x) :=
      ((Equiv.prodComm ℕ (Fin r → ℕ)).hasSum_iff).mpr htot
    exact hswap.prod_fiberwise fun n ↦ (hcol n).summable.hasSum
  exact hcol_sum.congr_fun fun n ↦ (hcol n).tsum_eq.symm

/-- Collapsing the multi-index series for `qEulerPoly` into a 1D sum weighted by
$\binom{m + r - 1}{m}$. -/
theorem qEulerPoly_eq_tsum (n r : ℕ) {q : ℂ} (hq : ‖q‖ < 1) (x : ℂ) :
    qEulerPoly n r q x = (QCalculus.qNumber q 2) ^ r *
      ∑' m : ℕ, (Nat.choose (m + r - 1) m : ℂ) * (-q) ^ m *
        (QCalculus.qNumber q ((m : ℂ) + x)) ^ n := by
  rw [qEulerPoly_def]
  let f : ℕ → ℂ := fun k ↦ (-q) ^ k * (QCalculus.qNumber q ((k : ℂ) + x)) ^ n
  have hs : Summable (fun m : Fin r → ℕ ↦ f (∑ i, m i)) := by
    refine (summable_qEulerPoly_term n r hq x).congr fun m ↦ ?_
    simp [f]
  have hts : (∑' m : Fin r → ℕ, f (∑ i, m i)) =
      ∑' m : ℕ, (Nat.choose (m + r - 1) m : ℂ) * f m :=
    tsum_fin_eq_tsum_choose r hs
  have hleft : (∑' m : Fin r → ℕ,
      (-q) ^ (∑ i, m i) * (QCalculus.qNumber q ((∑ i, m i : ℕ) + x)) ^ n) =
      ∑' m : Fin r → ℕ, f (∑ i, m i) := tsum_congr fun m ↦ by simp [f]
  rw [hleft, hts]
  congr 1
  exact tsum_congr fun m ↦ by dsimp only [f]; ring

/-- Closed finite evaluation of `qEulerPoly`:
$E_{n,q}^{(r)}(x) = \frac{[2]_q^r}{(1 - q)^n} \sum_{k=0}^n (-1)^k \binom{n}{k}
\frac{q^{k x}}{(1 + q^{k + 1})^r}$ for $\lVert q \rVert < 1$. -/
theorem qEulerPoly_eq_sum_choose (n r : ℕ) {q : ℂ} (hq : ‖q‖ < 1) (x : ℂ) :
    qEulerPoly n r q x = (QCalculus.qNumber q 2) ^ r / (1 - q) ^ n *
      ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * (Nat.choose n k : ℂ) * q ^ ((k : ℂ) * x) /
        (1 + q ^ (k + 1)) ^ r := by
  by_cases hq0 : q = 0
  · subst hq0
    have h2 : (QCalculus.qNumber (0 : ℂ) 2) ^ r = 1 := by
      rw [QCalculus.qNumber_def, Complex.zero_cpow (by norm_num)]; norm_num
    have hL : qEulerPoly n r 0 x = (QCalculus.qNumber 0 x) ^ n := by
      rw [qEulerPoly_def, h2, one_mul]
      have hf : ∀ m : Fin r → ℕ,
          (-0 : ℂ) ^ (∑ i, m i) * (QCalculus.qNumber 0 ((∑ i, m i : ℕ) + x)) ^ n =
            if m = 0 then (QCalculus.qNumber 0 x) ^ n else 0 := by
        intro m
        by_cases hm : m = 0
        · subst hm; simp
        · have hne : ∑ i, m i ≠ 0 := fun hs ↦ hm <| funext fun i ↦
            Finset.sum_eq_zero_iff.mp hs i (Finset.mem_univ i)
          simp [hm, hne]
      simp_rw [hf, tsum_ite_eq]
    rw [hL, h2, sub_zero, one_pow, div_one, one_mul]
    have hden : ∀ k : ℕ, (1 + (0 : ℂ) ^ (k + 1)) ^ r = 1 := fun k ↦ by
      rw [zero_pow (Nat.succ_ne_zero k), add_zero, one_pow]
    by_cases hx : x = 0
    · subst hx
      rw [QCalculus.qNumber_zero]
      have hsum : (∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ k * (Nat.choose n k : ℂ) * (0 : ℂ) ^ ((k : ℂ) * 0) /
            (1 + (0 : ℂ) ^ (k + 1)) ^ r) =
          ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * (1 : ℂ) ^ (n - k) * (Nat.choose n k : ℂ) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hden k, div_one, mul_zero, Complex.cpow_zero, one_pow]; ring
      rw [hsum, ← add_pow (-1 : ℂ) 1 n]
      cases n <;> simp
    · rw [Finset.sum_eq_single 0]
      · simp [QCalculus.qNumber_def, Complex.zero_cpow hx]
      · intro k _ hk0
        have hkx : (k : ℂ) * x ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hk0) hx
        simp [Complex.zero_cpow hkx]
      · intro h; simp at h
  rw [qEulerPoly_def]
  have hpow : ∀ m : Fin r → ℕ,
      (-q) ^ (∑ i, m i) * (QCalculus.qNumber q ((∑ i, m i : ℕ) + x)) ^ n =
        (1 - q)⁻¹ ^ n * ∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ k * (Nat.choose n k : ℂ) * q ^ ((k : ℂ) * x) *
            (-(q ^ (k + 1))) ^ (∑ i, m i) := by
    intro m
    rw [QCalculus.qNumber_def, div_pow, Complex.cpow_add _ _ hq0, Complex.cpow_natCast,
      sub_eq_add_neg (1 : ℂ), add_pow]
    have hbin : (∑ k ∈ Finset.range (n + 1),
        (1 : ℂ) ^ k * (-(q ^ (∑ i, m i) * q ^ x)) ^ (n - k) * (Nat.choose n k : ℂ)) =
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ k * (Nat.choose n k : ℂ) * q ^ ((k : ℂ) * x) *
            (q ^ k) ^ (∑ i, m i) := by
      rw [← Finset.sum_range_reflect (fun k ↦
        (-1 : ℂ) ^ k * (Nat.choose n k : ℂ) * q ^ ((k : ℂ) * x) * (q ^ k) ^ (∑ i, m i)) (n + 1)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp hk
      have hsub : n + 1 - 1 - k = n - k := by omega
      rw [hsub, Nat.choose_symm hkn, one_pow, one_mul, neg_eq_neg_one_mul, mul_pow, mul_pow,
        ← Complex.cpow_nat_mul, ← pow_mul, mul_comm (∑ i, m i) (n - k), pow_mul]
      ring
    rw [hbin, div_eq_mul_inv]
    calc
      (-q) ^ (∑ i, m i) * ((∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ k * (Nat.choose n k : ℂ) * q ^ ((k : ℂ) * x) * (q ^ k) ^ (∑ i, m i)) *
          ((1 - q) ^ n)⁻¹)
          = (1 - q)⁻¹ ^ n * ((-q) ^ (∑ i, m i) * ∑ k ∈ Finset.range (n + 1),
              (-1 : ℂ) ^ k * (Nat.choose n k : ℂ) * q ^ ((k : ℂ) * x) * (q ^ k) ^ (∑ i, m i)) := by
            rw [inv_pow]; ring
      _ = (1 - q)⁻¹ ^ n * ∑ k ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ k * (Nat.choose n k : ℂ) * q ^ ((k : ℂ) * x) *
              (-(q ^ (k + 1))) ^ (∑ i, m i) := by
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hneg_pow : (-(q ^ (k + 1))) ^ (∑ i, m i) =
                (-q) ^ (∑ i, m i) * (q ^ k) ^ (∑ i, m i) := by
              rw [pow_succ, show -(q ^ k * q) = (-q) * q ^ k by ring, mul_pow]
            rw [hneg_pow]
            ring
  simp_rw [hpow, tsum_mul_left]
  have hsumk : ∀ k ∈ Finset.range (n + 1),
      Summable fun m : Fin r → ℕ ↦
        (-1 : ℂ) ^ k * (Nat.choose n k : ℂ) * q ^ ((k : ℂ) * x) *
          (-(q ^ (k + 1))) ^ (∑ i, m i) := by
    intro k _
    have hk_norm : ‖-(q ^ (k + 1))‖ < 1 := by
      rw [norm_neg, norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
    exact (summable_pow_sum_fin hk_norm r).mul_left _
  rw [Summable.tsum_finsetSum hsumk]
  have hswap : (∑ k ∈ Finset.range (n + 1),
      ∑' m : Fin r → ℕ, (-1 : ℂ) ^ k * (Nat.choose n k : ℂ) * q ^ ((k : ℂ) * x) *
        (-(q ^ (k + 1))) ^ (∑ i, m i)) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * (Nat.choose n k : ℂ) * q ^ ((k : ℂ) * x) / (1 + q ^ (k + 1)) ^ r := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_norm : ‖-(q ^ (k + 1))‖ < 1 := by
      rw [norm_neg, norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
    rw [tsum_mul_left, tsum_pow_sum_fin hk_norm r, inv_pow]
    have h1qpow : (1 : ℂ) - -(q ^ (k + 1)) = 1 + q ^ (k + 1) := by ring
    rw [h1qpow, div_eq_mul_inv]
  rw [hswap, div_eq_mul_inv]
  ring

/-- Additive shift identity $F_q^{(r)}(t, x + y) = e^{[x]_q t} F_q^{(r)}(q^x t, y)$ when
$q \ne 0$ and $\lVert q \rVert < 1$. -/
theorem qEulerGenFun_add_eq (r : ℕ) {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (t x y : ℂ) :
    qEulerGenFun r q t (x + y) =
      Complex.exp (QCalculus.qNumber q x * t) * qEulerGenFun r q (q ^ x * t) y := by
  rw [qEulerGenFun_def, qEulerGenFun_def]
  have hsL : Summable fun m : Fin r → ℕ ↦
      (-q) ^ (∑ i, m i) *
        Complex.exp (QCalculus.qNumber q ((∑ i, m i : ℕ) + (x + y)) * t) :=
    summable_qEulerGenFun_term r hq t (x + y)
  have hsR : Summable fun m : Fin r → ℕ ↦
      (-q) ^ (∑ i, m i) *
        Complex.exp (QCalculus.qNumber q ((∑ i, m i : ℕ) + y) * (q ^ x * t)) :=
    summable_qEulerGenFun_term r hq (q ^ x * t) y
  have hterm : ∀ m : Fin r → ℕ,
      (-q) ^ (∑ i, m i) *
        Complex.exp (QCalculus.qNumber q ((∑ i, m i : ℕ) + (x + y)) * t) =
      Complex.exp (QCalculus.qNumber q x * t) *
        ((-q) ^ (∑ i, m i) *
          Complex.exp (QCalculus.qNumber q ((∑ i, m i : ℕ) + y) * (q ^ x * t))) := by
    intro m
    have hadd : ((∑ i, m i : ℕ) : ℂ) + (x + y) = x + (((∑ i, m i : ℕ) : ℂ) + y) := by ring
    rw [hadd, qNumber_add hq0 x _, add_mul, Complex.exp_add]
    rw [show q ^ x * QCalculus.qNumber q ((∑ i, m i : ℕ) + y) * t =
      QCalculus.qNumber q ((∑ i, m i : ℕ) + y) * (q ^ x * t) by ring]
    ring
  have heq : (∑' m : Fin r → ℕ,
      (-q) ^ (∑ i, m i) * Complex.exp (QCalculus.qNumber q ((∑ i, m i : ℕ) + (x + y)) * t)) =
      Complex.exp (QCalculus.qNumber q x * t) *
        ∑' m : Fin r → ℕ, (-q) ^ (∑ i, m i) *
          Complex.exp (QCalculus.qNumber q ((∑ i, m i : ℕ) + y) * (q ^ x * t)) :=
    (hsR.hasSum.mul_left _).unique (hsL.hasSum.congr_fun fun m ↦ (hterm m).symm) |>.symm
  rw [heq]
  ring

/-- Recurrence relating `qEulerNumber n (r + 1) q` and `qEulerNumber n r q`:
$(1 + q^{n + 1}) E_{n,q}^{(r+1)} = [2]_q E_{n,q}^{(r)} - \sum_{l=0}^{n-1} \binom{n}{l} q^{l + 1}
E_{l,q}^{(r+1)}$ for all $\lVert q \rVert < 1$, $n, r \in \mathbb{N}$. -/
theorem qEulerNumber_recurrence (n r : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (1 + q ^ (n + 1)) * qEulerNumber n (r + 1) q =
      QCalculus.qNumber q 2 * qEulerNumber n r q -
        ∑ l ∈ Finset.range n, (Nat.choose n l : ℂ) * q ^ (l + 1) * qEulerNumber l (r + 1) q := by
  rw [qEulerNumber_def, qEulerNumber_def, qEulerPoly_eq_tsum n (r + 1) hq 0,
    qEulerPoly_eq_tsum n r hq 0]
  have hsum_l : ∀ l ∈ Finset.range n, qEulerNumber l (r + 1) q =
      (QCalculus.qNumber q 2) ^ (r + 1) *
        ∑' m : ℕ, (Nat.choose (m + (r + 1) - 1) m : ℂ) * (-q) ^ m *
          (QCalculus.qNumber q (m : ℂ)) ^ l := by
    intro l _
    rw [qEulerNumber_def, qEulerPoly_eq_tsum l (r + 1) hq 0]
    simp only [add_zero]
  have hs_r : Summable fun m : ℕ ↦
      (Nat.choose (m + r - 1) m : ℂ) * (-q) ^ m * (QCalculus.qNumber q (m : ℂ)) ^ n := by
    let f : ℕ → ℂ := fun k ↦ (-q) ^ k * (QCalculus.qNumber q (k : ℂ)) ^ n
    have hs : Summable fun m : Fin r → ℕ ↦ f (∑ i, m i) := by
      refine (summable_qEulerPoly_term n r hq 0).congr fun m ↦ ?_
      simp [f]
    have hc := (hasSum_fin_eq_tsum_choose r hs.hasSum).summable
    exact hc.congr fun m ↦ by dsimp only [f]; ring
  have hs_shift : ∀ l : ℕ, Summable fun m : ℕ ↦
      (Nat.choose (m + r) m : ℂ) * (-q) ^ m * (QCalculus.qNumber q (m : ℂ)) ^ l := by
    intro l
    let f : ℕ → ℂ := fun k ↦ (-q) ^ k * (QCalculus.qNumber q (k : ℂ)) ^ l
    have hs : Summable fun m : Fin (r + 1) → ℕ ↦ f (∑ i, m i) := by
      refine (summable_qEulerPoly_term l (r + 1) hq 0).congr fun m ↦ ?_
      simp [f]
    have hc := (hasSum_fin_eq_tsum_choose (r + 1) hs.hasSum).summable
    exact hc.congr fun m ↦ by
      have hidx : m + (r + 1) - 1 = m + r := by omega
      dsimp only [f]
      rw [hidx]; ring
  have hs_succ : Summable fun m : ℕ ↦ (Nat.choose (m + r) m : ℂ) * (-q) ^ (m + 1) *
      (QCalculus.qNumber q ((m + 1 : ℕ) : ℂ)) ^ n := by
    have hnorm : Summable fun m : ℕ ↦ ‖(Nat.choose (m + r) m : ℂ) * (-q) ^ (m + 1) *
        (QCalculus.qNumber q ((m + 1 : ℕ) : ℂ)) ^ n‖ := by
      have hmaj := summable_norm_pow_sum_fin (c := -q) (by simpa using hq) (r + 1)
      let g : ℕ → ℂ := fun k ↦ (‖-q‖ ^ k : ℂ)
      have hmajC : HasSum (fun m : Fin (r + 1) → ℕ ↦ g (∑ i, m i))
          ((∑' m : Fin (r + 1) → ℕ, ‖-q‖ ^ (∑ i, m i) : ℝ) : ℂ) := by
        have hr : HasSum (fun m : Fin (r + 1) → ℕ ↦ ‖-q‖ ^ (∑ i, m i))
            (∑' m : Fin (r + 1) → ℕ, ‖-q‖ ^ (∑ i, m i)) :=
          (hmaj.congr fun m ↦ norm_pow _ _).hasSum
        exact (Complex.ofRealCLM.hasSum hr).congr_fun fun m ↦ by simp [g]
      have hch := (hasSum_fin_eq_tsum_choose (r + 1) hmajC).summable
      have hch' : Summable fun m : ℕ ↦ (Nat.choose (m + r) m : ℝ) * ‖-q‖ ^ m := by
        have hre := Complex.reCLM.summable hch
        refine hre.congr fun m ↦ ?_
        have hidx : m + (r + 1) - 1 = m + r := by omega
        simp only [Complex.reCLM_apply, g, hidx]
        norm_cast
      set B : ℝ := ((1 + ‖q ^ (0 : ℂ)‖) / ‖1 - q‖) ^ n
      refine (hch'.mul_right (‖-q‖ * B)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, pow_succ, norm_pow]
      have hqn := norm_qNumber_add_nat_le hq 0 (m + 1)
      simp only [Nat.cast_add, Nat.cast_one, add_zero] at hqn ⊢
      have hle : ‖QCalculus.qNumber q ((m : ℂ) + 1)‖ ^ n ≤ B :=
        pow_le_pow_left₀ (norm_nonneg _) hqn n
      calc
        (Nat.choose (m + r) m : ℝ) * (‖-q‖ ^ m * ‖-q‖) * ‖QCalculus.qNumber q ((m : ℂ) + 1)‖ ^ n
            ≤ (Nat.choose (m + r) m : ℝ) * (‖-q‖ ^ m * ‖-q‖) * B := by gcongr
        _ = (Nat.choose (m + r) m : ℝ) * ‖-q‖ ^ m * (‖-q‖ * B) := by ring
    exact hnorm.of_norm
  have hpascal_sum :
      (∑' m : ℕ, (Nat.choose (m + r) m : ℂ) * (-q) ^ m * (QCalculus.qNumber q (m : ℂ)) ^ n) =
        (∑' m : ℕ, (Nat.choose (m + r - 1) m : ℂ) * (-q) ^ m * (QCalculus.qNumber q (m : ℂ)) ^ n) +
          ∑' m : ℕ, (Nat.choose (m + r) m : ℂ) * (-q) ^ (m + 1) *
            (QCalculus.qNumber q ((m + 1 : ℕ) : ℂ)) ^ n := by
    have h1 := (hs_shift n).tsum_eq_zero_add
    have hsplit : (∑' m : ℕ, (Nat.choose (m + 1 + r) (m + 1) : ℂ) * (-q) ^ (m + 1) *
        (QCalculus.qNumber q ((m + 1 : ℕ) : ℂ)) ^ n) =
        (∑' m : ℕ, (Nat.choose (m + r) (m + 1) : ℂ) * (-q) ^ (m + 1) *
          (QCalculus.qNumber q ((m + 1 : ℕ) : ℂ)) ^ n) +
        (∑' m : ℕ, (Nat.choose (m + r) m : ℂ) * (-q) ^ (m + 1) *
          (QCalculus.qNumber q ((m + 1 : ℕ) : ℂ)) ^ n) := by
      have hs_a : Summable fun m : ℕ ↦
          (Nat.choose (m + r) (m + 1) : ℂ) * (-q) ^ (m + 1) *
            (QCalculus.qNumber q ((m + 1 : ℕ) : ℂ)) ^ n := by
        refine (hs_r.comp_injective Nat.succ_injective).congr fun m ↦ ?_
        simp only [Function.comp_apply]
        have hidx : m + 1 + r - 1 = m + r := by omega
        rw [hidx]
      rw [← hs_a.tsum_add hs_succ]
      refine tsum_congr fun m ↦ ?_
      have hc : Nat.choose (m + 1 + r) (m + 1) =
          Nat.choose (m + r) (m + 1) + Nat.choose (m + r) m := by
        have h1' : m + 1 + r = (m + r) + 1 := by omega
        rw [h1', Nat.choose_succ_succ (m + r) m, add_comm]
      rw [hc]; push_cast; ring
    have hr0 := hs_r.tsum_eq_zero_add
    simp only [Nat.cast_zero] at hr0
    have hr_tail : (∑' m : ℕ, (Nat.choose (m + r) (m + 1) : ℂ) * (-q) ^ (m + 1) *
        (QCalculus.qNumber q ((m + 1 : ℕ) : ℂ)) ^ n) =
        (∑' m : ℕ, (Nat.choose (m + r - 1) m : ℂ) * (-q) ^ m * (QCalculus.qNumber q (m : ℂ)) ^ n) -
          (Nat.choose (0 + r - 1) 0 : ℂ) * (-q) ^ 0 * (QCalculus.qNumber q (0 : ℂ)) ^ n := by
      have hcong : (∑' m : ℕ, (Nat.choose (m + 1 + r - 1) (m + 1) : ℂ) * (-q) ^ (m + 1) *
          (QCalculus.qNumber q ((m + 1 : ℕ) : ℂ)) ^ n) =
          ∑' m : ℕ, (Nat.choose (m + r) (m + 1) : ℂ) * (-q) ^ (m + 1) *
            (QCalculus.qNumber q ((m + 1 : ℕ) : ℂ)) ^ n := by
        refine tsum_congr fun m ↦ ?_
        have hidx : m + 1 + r - 1 = m + r := by omega
        rw [hidx]
      rw [← hcong, eq_sub_iff_add_eq, add_comm, ← hr0]
    rw [h1, hsplit, hr_tail]
    simp only [zero_add, Nat.choose_zero_right, Nat.cast_zero, Nat.cast_one, pow_zero, one_mul,
      mul_one, QCalculus.qNumber_zero]
    cases n with
    | zero => simp only [pow_zero]; ring
    | succ n =>
      simp only [ne_eq, Nat.succ_ne_zero, not_false_eq_true, zero_pow, sub_zero]
      ring
  have hshift_expand :
      (∑' m : ℕ, (Nat.choose (m + r) m : ℂ) * (-q) ^ (m + 1) *
        (QCalculus.qNumber q ((m + 1 : ℕ) : ℂ)) ^ n) =
        -∑ l ∈ Finset.range (n + 1), (Nat.choose n l : ℂ) * q ^ (l + 1) *
          (∑' m : ℕ, (Nat.choose (m + r) m : ℂ) * (-q) ^ m *
            (QCalculus.qNumber q (m : ℂ)) ^ l) := by
    have hterm : ∀ m : ℕ,
        (Nat.choose (m + r) m : ℂ) * (-q) ^ (m + 1) * (QCalculus.qNumber q ((m + 1 : ℕ) : ℂ)) ^ n =
          ∑ l ∈ Finset.range (n + 1), -(Nat.choose n l : ℂ) * q ^ (l + 1) *
            ((Nat.choose (m + r) m : ℂ) * (-q) ^ m * (QCalculus.qNumber q (m : ℂ)) ^ l) := by
      intro m
      have hqm1 : QCalculus.qNumber q ((m + 1 : ℕ) : ℂ) = 1 + q * QCalculus.qNumber q (m : ℂ) := by
        by_cases hq0 : q = 0
        · subst hq0
          have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
          simp [QCalculus.qNumber_def, hm1]
        · rw [Nat.cast_add, Nat.cast_one, add_comm (m : ℂ) 1, qNumber_add hq0 1 (m : ℂ),
            QCalculus.qNumber_one (fun h ↦ by simp [h] at hq), Complex.cpow_one]
      rw [hqm1, add_comm 1 (q * QCalculus.qNumber q (m : ℂ)), add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [one_pow, mul_one, mul_pow, pow_succ (-q) m, pow_succ q l]
      ring
    simp_rw [hterm]
    rw [Summable.tsum_finsetSum (fun l _ ↦ (hs_shift l).mul_left _), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [tsum_mul_left]
    ring
  rw [hshift_expand] at hpascal_sum
  have hrhs_n :
      (∑' m : ℕ, (Nat.choose (m + r) m : ℂ) * (-q) ^ m * (QCalculus.qNumber q (m : ℂ)) ^ n) =
        (∑' m : ℕ, (Nat.choose (m + r - 1) m : ℂ) * (-q) ^ m * (QCalculus.qNumber q (m : ℂ)) ^ n) -
          (q ^ (n + 1) *
            (∑' m : ℕ, (Nat.choose (m + r) m : ℂ) * (-q) ^ m * (QCalculus.qNumber q (m : ℂ)) ^ n) +
            ∑ l ∈ Finset.range n, (Nat.choose n l : ℂ) * q ^ (l + 1) *
              (∑' m : ℕ, (Nat.choose (m + r) m : ℂ) * (-q) ^ m *
                (QCalculus.qNumber q (m : ℂ)) ^ l)) := by
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul] at hpascal_sum
    linear_combination hpascal_sum
  simp only [add_zero] at *
  have h1q_sum : (1 + q ^ (n + 1)) *
      (∑' m : ℕ, (Nat.choose (m + r) m : ℂ) * (-q) ^ m * (QCalculus.qNumber q (m : ℂ)) ^ n) =
      (∑' m : ℕ, (Nat.choose (m + r - 1) m : ℂ) * (-q) ^ m * (QCalculus.qNumber q (m : ℂ)) ^ n) -
        ∑ l ∈ Finset.range n, (Nat.choose n l : ℂ) * q ^ (l + 1) *
          (∑' m : ℕ, (Nat.choose (m + r) m : ℂ) * (-q) ^ m *
            (QCalculus.qNumber q (m : ℂ)) ^ l) := by
    linear_combination hrhs_n
  have hmul_2r := congrArg ((QCalculus.qNumber q 2) ^ (r + 1) * ·) h1q_sum
  simp only [mul_sub, Finset.mul_sum] at hmul_2r
  have hlhs_eq : (QCalculus.qNumber q 2) ^ (r + 1) *
      ∑' m : ℕ, (Nat.choose (m + (r + 1) - 1) m : ℂ) * (-q) ^ m *
        (QCalculus.qNumber q (m : ℂ)) ^ n =
      (QCalculus.qNumber q 2) ^ (r + 1) *
        ∑' m : ℕ, (Nat.choose (m + r) m : ℂ) * (-q) ^ m * (QCalculus.qNumber q (m : ℂ)) ^ n := by
    have ht : (∑' m : ℕ, (Nat.choose (m + (r + 1) - 1) m : ℂ) * (-q) ^ m *
        (QCalculus.qNumber q (m : ℂ)) ^ n) =
        ∑' m : ℕ, (Nat.choose (m + r) m : ℂ) * (-q) ^ m * (QCalculus.qNumber q (m : ℂ)) ^ n :=
      tsum_congr fun m ↦ by
        have hidx : m + (r + 1) - 1 = m + r := by omega
        rw [hidx]
    rw [ht]
  rw [hlhs_eq]
  have hsum_congr : (∑ l ∈ Finset.range n,
      (Nat.choose n l : ℂ) * q ^ (l + 1) * qEulerNumber l (r + 1) q) =
      ∑ l ∈ Finset.range n, (QCalculus.qNumber q 2) ^ (r + 1) *
        ((Nat.choose n l : ℂ) * q ^ (l + 1) *
          (∑' m : ℕ, (Nat.choose (m + r) m : ℂ) * (-q) ^ m *
            (QCalculus.qNumber q (m : ℂ)) ^ l)) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [hsum_l l hl]
    have hcon : (∑' m : ℕ, (Nat.choose (m + (r + 1) - 1) m : ℂ) * (-q) ^ m *
        (QCalculus.qNumber q (m : ℂ)) ^ l) =
        ∑' m : ℕ, (Nat.choose (m + r) m : ℂ) * (-q) ^ m * (QCalculus.qNumber q (m : ℂ)) ^ l := by
      refine tsum_congr fun m ↦ ?_
      have hidx : m + (r + 1) - 1 = m + r := by omega
      rw [hidx]
    rw [hcon]; ring
  rw [hsum_congr]
  have hpow2 : (QCalculus.qNumber q 2) ^ (r + 1) *
      (∑' m : ℕ, (Nat.choose (m + r - 1) m : ℂ) * (-q) ^ m * (QCalculus.qNumber q (m : ℂ)) ^ n) =
      QCalculus.qNumber q 2 * ((QCalculus.qNumber q 2) ^ r *
        ∑' m : ℕ, (Nat.choose (m + r - 1) m : ℂ) * (-q) ^ m *
          (QCalculus.qNumber q (m : ℂ)) ^ n) := by
    rw [pow_succ']; ring
  rw [← hpow2]
  linear_combination hmul_2r

end QEulerDefinitions

/-! ### Polynomial binomial laws Eqs. (3) and (9) -/

section PolynomialIdentities

/-- Polynomial binomial expansion:
$E_{n,q}^{(r)}(x) = \sum_{l=0}^n \binom{n}{l} q^{l x} E_{l,q}^{(r)} [x]_q^{n-l}$ for
$\lVert q \rVert < 1$. -/
theorem qEulerPoly_eq_sum_binomial (n r : ℕ) {q : ℂ} (hq : ‖q‖ < 1) (x : ℂ) :
    qEulerPoly n r q x = ∑ l ∈ Finset.range (n + 1),
      (Nat.choose n l : ℂ) * q ^ ((l : ℂ) * x) * qEulerNumber l r q *
        (QCalculus.qNumber q x) ^ (n - l) := by
  by_cases hq0 : q = 0
  · subst hq0
    have h2 : (QCalculus.qNumber (0 : ℂ) 2) ^ r = 1 := by
      rw [QCalculus.qNumber_def, Complex.zero_cpow (by norm_num)]; norm_num
    have h0 : ∀ l : ℕ, qEulerNumber l r 0 = if l = 0 then 1 else 0 := by
      intro l
      rw [qEulerNumber_def, qEulerPoly_def, h2, one_mul]
      have hf : ∀ m : Fin r → ℕ,
          (-0 : ℂ) ^ (∑ i, m i) * (QCalculus.qNumber 0 ((∑ i, m i : ℕ) + (0 : ℂ))) ^ l =
            if m = 0 then (if l = 0 then 1 else 0) else 0 := by
        intro m
        by_cases hm : m = 0
        · subst hm; simp [QCalculus.qNumber_zero]; cases l <;> simp
        · have hne : ∑ i, m i ≠ 0 := fun hs ↦ hm <| funext fun i ↦
            Finset.sum_eq_zero_iff.mp hs i (Finset.mem_univ i)
          simp [hm, hne]
      simp_rw [hf, tsum_ite_eq]
    have hL : qEulerPoly n r 0 x = (QCalculus.qNumber 0 x) ^ n := by
      rw [qEulerPoly_def, h2, one_mul]
      have hf : ∀ m : Fin r → ℕ,
          (-0 : ℂ) ^ (∑ i, m i) * (QCalculus.qNumber 0 ((∑ i, m i : ℕ) + x)) ^ n =
            if m = 0 then (QCalculus.qNumber 0 x) ^ n else 0 := by
        intro m
        by_cases hm : m = 0
        · subst hm; simp
        · have hne : ∑ i, m i ≠ 0 := fun hs ↦ hm <| funext fun i ↦
            Finset.sum_eq_zero_iff.mp hs i (Finset.mem_univ i)
          simp [hm, hne]
      simp_rw [hf, tsum_ite_eq]
    rw [hL, Finset.sum_eq_single 0]
    · simp [h0]
    · intro l _ hl0; simp [h0 l, hl0]
    · intro h; simp at h
  rw [qEulerPoly_def]
  have hterm : ∀ m : Fin r → ℕ,
      (-q) ^ (∑ i, m i) * (QCalculus.qNumber q ((∑ i, m i : ℕ) + x)) ^ n =
        ∑ l ∈ Finset.range (n + 1),
          (Nat.choose n l : ℂ) * q ^ ((l : ℂ) * x) * (QCalculus.qNumber q x) ^ (n - l) *
            ((-q) ^ (∑ i, m i) * (QCalculus.qNumber q (∑ i, m i : ℕ)) ^ l) := by
    intro m
    rw [add_comm ((∑ i, m i : ℕ) : ℂ) x, qNumber_add hq0 x ((∑ i, m i : ℕ) : ℂ),
      add_comm (QCalculus.qNumber q x), add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_pow, ← Complex.cpow_nat_mul]
    ring
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum (fun l _ ↦
    ((summable_qEulerPoly_term l r hq 0).congr fun m ↦ by simp).mul_left _)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [qEulerNumber_def, qEulerPoly_def, tsum_mul_left]
  simp only [add_zero]
  ring

/-- Generalized binomial shift identity:
$E_{n,q}^{(r)}(x + y) = \sum_{i=0}^n \binom{n}{i} q^{x i} E_{i,q}^{(r)}(y) [x]_q^{n-i}$ for
$q \ne 0$ and $\lVert q \rVert < 1$. -/
theorem qEulerPoly_add (n r : ℕ) {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (x y : ℂ) :
    qEulerPoly n r q (x + y) = ∑ i ∈ Finset.range (n + 1),
      (Nat.choose n i : ℂ) * q ^ (x * (i : ℂ)) * qEulerPoly i r q y *
        (QCalculus.qNumber q x) ^ (n - i) := by
  rw [qEulerPoly_def]
  have hterm : ∀ m : Fin r → ℕ,
      (-q) ^ (∑ j, m j) * (QCalculus.qNumber q ((∑ j, m j : ℕ) + (x + y))) ^ n =
        ∑ i ∈ Finset.range (n + 1),
          (Nat.choose n i : ℂ) * q ^ (x * (i : ℂ)) * (QCalculus.qNumber q x) ^ (n - i) *
            ((-q) ^ (∑ j, m j) * (QCalculus.qNumber q ((∑ j, m j : ℕ) + y)) ^ i) := by
    intro m
    have hadd : ((∑ j, m j : ℕ) : ℂ) + (x + y) = x + (((∑ j, m j : ℕ) : ℂ) + y) := by ring
    rw [hadd, qNumber_add hq0 x _, add_comm (QCalculus.qNumber q x), add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, ← Complex.cpow_nat_mul, mul_comm (i : ℂ) x]
    ring
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum (fun i _ ↦ (summable_qEulerPoly_term i r hq y).mul_left _)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [qEulerPoly_def, tsum_mul_left]
  ring

end PolynomialIdentities

/-! ### Symmetric generating and binomial identities Eqs. (14)–(16) -/

section SymmetricGeneratingAndBinomial

/-- Symmetric generating-function identity: for $q \ne 0$ and $\lVert q \rVert < 1$,
$e^{[x]_q u} \sum_{m_1, \dots, m_r = 0}^\infty (-q)^{m_1 + \dots + m_r}
e^{[y + m_1 + \dots + m_r]_q q^x (u + v)} =
e^{-[x]_q v} \sum_{m_1, \dots, m_r = 0}^\infty (-q)^{m_1 + \dots + m_r}
e^{[x + y + m_1 + \dots + m_r]_q (u + v)}$. -/
theorem qEulerGenFun_symm_eq (r : ℕ) {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (u v x y : ℂ) :
    Complex.exp (QCalculus.qNumber q x * u) *
        (∑' m : Fin r → ℕ, (-q) ^ (∑ i, m i) *
          Complex.exp (QCalculus.qNumber q (y + (∑ i, m i : ℕ)) * (q ^ x * (u + v)))) =
      Complex.exp (-QCalculus.qNumber q x * v) *
        (∑' m : Fin r → ℕ, (-q) ^ (∑ i, m i) *
          Complex.exp (QCalculus.qNumber q (x + y + (∑ i, m i : ℕ)) * (u + v))) := by
  have hsL : Summable fun m : Fin r → ℕ ↦
      (-q) ^ (∑ i, m i) *
        Complex.exp (QCalculus.qNumber q (y + (∑ i, m i : ℕ)) * (q ^ x * (u + v))) := by
    refine (summable_qEulerGenFun_term r hq (q ^ x * (u + v)) y).congr fun m ↦ ?_
    rw [add_comm ((∑ i, m i : ℕ) : ℂ) y]
  have hsR : Summable fun m : Fin r → ℕ ↦
      (-q) ^ (∑ i, m i) *
        Complex.exp (QCalculus.qNumber q (x + y + (∑ i, m i : ℕ)) * (u + v)) := by
    refine (summable_qEulerGenFun_term r hq (u + v) (x + y)).congr fun m ↦ ?_
    rw [add_comm ((∑ i, m i : ℕ) : ℂ) (x + y)]
  have hterm : ∀ m : Fin r → ℕ,
      Complex.exp (QCalculus.qNumber q x * u) *
          ((-q) ^ (∑ i, m i) *
            Complex.exp (QCalculus.qNumber q (y + (∑ i, m i : ℕ)) * (q ^ x * (u + v)))) =
        Complex.exp (-QCalculus.qNumber q x * v) *
          ((-q) ^ (∑ i, m i) *
            Complex.exp (QCalculus.qNumber q (x + y + (∑ i, m i : ℕ)) * (u + v))) := by
    intro m
    have hqadd : QCalculus.qNumber q (x + y + (∑ i, m i : ℕ)) =
        QCalculus.qNumber q x + q ^ x * QCalculus.qNumber q (y + (∑ i, m i : ℕ)) := by
      rw [add_assoc, qNumber_add hq0 x _]
    rw [hqadd, add_mul, Complex.exp_add]
    have hexp_x : Complex.exp (QCalculus.qNumber q x * u) =
        Complex.exp (-QCalculus.qNumber q x * v) *
          Complex.exp (QCalculus.qNumber q x * (u + v)) := by
      rw [← Complex.exp_add]
      congr 1; ring
    rw [hexp_x]
    rw [show q ^ x * QCalculus.qNumber q (y + (∑ i, m i : ℕ)) * (u + v) =
      QCalculus.qNumber q (y + (∑ i, m i : ℕ)) * (q ^ x * (u + v)) by ring]
    ring
  exact (hsL.hasSum.mul_left _).unique ((hsR.hasSum.mul_left _).congr_fun hterm)

/-- Symmetric binomial identity: for $q \ne 0$, $\lVert q \rVert < 1$,
$m, n, r \in \mathbb{N}$, and all $x, y \in \mathbb{C}$,
$\sum_{k=0}^m \binom{m}{k} q^{(k + n) x} E_{k + n, q}^{(r)}(y) [x]_q^{m - k} =
\sum_{k=0}^n \binom{n}{k} E_{m + k, q}^{(r)}(x + y) q^{(n - k) x} [-x]_q^{n - k}$. -/
theorem sum_choose_qEulerPoly_symm_aux (m n r : ℕ) {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (x y : ℂ) :
    ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℂ) * q ^ (((k + n : ℕ) : ℂ) * x) *
        qEulerPoly (k + n) r q y * (QCalculus.qNumber q x) ^ (m - k) =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℂ) * qEulerPoly (m + k) r q (x + y) *
        q ^ (((n - k : ℕ) : ℂ) * x) * (QCalculus.qNumber q (-x)) ^ (n - k) := by
  have hterm : ∀ j : Fin r → ℕ,
      ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℂ) * q ^ (((k + n : ℕ) : ℂ) * x) *
          ((-q) ^ (∑ i, j i) * (QCalculus.qNumber q ((∑ i, j i : ℕ) + y)) ^ (k + n)) *
          (QCalculus.qNumber q x) ^ (m - k) =
        ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℂ) *
          ((-q) ^ (∑ i, j i) * (QCalculus.qNumber q ((∑ i, j i : ℕ) + (x + y))) ^ (m + k)) *
          q ^ (((n - k : ℕ) : ℂ) * x) * (QCalculus.qNumber q (-x)) ^ (n - k) := by
    intro j
    have hq_xy : q ^ x * QCalculus.qNumber q ((∑ i, j i : ℕ) + y) =
        QCalculus.qNumber q ((∑ i, j i : ℕ) + (x + y)) - QCalculus.qNumber q x := by
      have h1 : ((∑ i, j i : ℕ) : ℂ) + (x + y) = x + (((∑ i, j i : ℕ) : ℂ) + y) := by ring
      rw [h1, qNumber_add hq0 x _]; ring
    have hlhs :
        (∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℂ) * q ^ (((k + n : ℕ) : ℂ) * x) *
          ((-q) ^ (∑ i, j i) * (QCalculus.qNumber q ((∑ i, j i : ℕ) + y)) ^ (k + n)) *
          (QCalculus.qNumber q x) ^ (m - k)) =
        (-q) ^ (∑ i, j i) * (q ^ x * QCalculus.qNumber q ((∑ i, j i : ℕ) + y)) ^ n *
          (QCalculus.qNumber q ((∑ i, j i : ℕ) + (x + y))) ^ m := by
      have hbin : (QCalculus.qNumber q x + q ^ x * QCalculus.qNumber q ((∑ i, j i : ℕ) + y)) ^ m =
          ∑ k ∈ Finset.range (m + 1),
            (q ^ x * QCalculus.qNumber q ((∑ i, j i : ℕ) + y)) ^ k *
              (QCalculus.qNumber q x) ^ (m - k) * (Nat.choose m k : ℂ) := by
        rw [add_comm, add_pow]
      have hadd_eq : QCalculus.qNumber q x + q ^ x * QCalculus.qNumber q ((∑ i, j i : ℕ) + y) =
          QCalculus.qNumber q ((∑ i, j i : ℕ) + (x + y)) := by
        have h2 : ((∑ i, j i : ℕ) : ℂ) + (x + y) = x + (((∑ i, j i : ℕ) : ℂ) + y) := by ring
        rw [h2, qNumber_add hq0 x _]
      rw [← hadd_eq, hbin, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_add, mul_pow (q ^ x) _ k, mul_pow (q ^ x) _ n, ← Complex.cpow_nat_mul,
        ← Complex.cpow_nat_mul, Nat.cast_add, add_mul, Complex.cpow_add _ _ hq0]
      ring
    have hrhs :
        (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℂ) *
          ((-q) ^ (∑ i, j i) * (QCalculus.qNumber q ((∑ i, j i : ℕ) + (x + y))) ^ (m + k)) *
          q ^ (((n - k : ℕ) : ℂ) * x) * (QCalculus.qNumber q (-x)) ^ (n - k)) =
        (-q) ^ (∑ i, j i) * (QCalculus.qNumber q ((∑ i, j i : ℕ) + (x + y))) ^ m *
          (q ^ x * QCalculus.qNumber q ((∑ i, j i : ℕ) + y)) ^ n := by
      have hbin : (QCalculus.qNumber q ((∑ i, j i : ℕ) + (x + y)) +
            q ^ x * QCalculus.qNumber q (-x)) ^ n =
          ∑ k ∈ Finset.range (n + 1),
            (QCalculus.qNumber q ((∑ i, j i : ℕ) + (x + y))) ^ k *
              (q ^ x * QCalculus.qNumber q (-x)) ^ (n - k) * (Nat.choose n k : ℂ) := by
        rw [add_pow]
      have hadd_eq : QCalculus.qNumber q ((∑ i, j i : ℕ) + (x + y)) +
          q ^ x * QCalculus.qNumber q (-x) = q ^ x * QCalculus.qNumber q ((∑ i, j i : ℕ) + y) := by
        rw [qNumber_neg hq0 x, ← sub_eq_add_neg, ← hq_xy]
      rw [← hadd_eq, hbin, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_add, mul_pow, ← Complex.cpow_nat_mul]
      ring
    rw [hlhs, hrhs]; ring
  have hsum_L :
      (∑' j : Fin r → ℕ, ∑ k ∈ Finset.range (m + 1),
        (Nat.choose m k : ℂ) * q ^ (((k + n : ℕ) : ℂ) * x) *
          ((-q) ^ (∑ i, j i) * (QCalculus.qNumber q ((∑ i, j i : ℕ) + y)) ^ (k + n)) *
          (QCalculus.qNumber q x) ^ (m - k)) =
        ∑' j : Fin r → ℕ, ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℂ) *
            ((-q) ^ (∑ i, j i) * (QCalculus.qNumber q ((∑ i, j i : ℕ) + (x + y))) ^ (m + k)) *
            q ^ (((n - k : ℕ) : ℂ) * x) * (QCalculus.qNumber q (-x)) ^ (n - k) :=
    tsum_congr hterm
  have hL_swap :
      (∑' j : Fin r → ℕ, ∑ k ∈ Finset.range (m + 1),
        (Nat.choose m k : ℂ) * q ^ (((k + n : ℕ) : ℂ) * x) *
          ((-q) ^ (∑ i, j i) * (QCalculus.qNumber q ((∑ i, j i : ℕ) + y)) ^ (k + n)) *
          (QCalculus.qNumber q x) ^ (m - k)) =
        ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℂ) * q ^ (((k + n : ℕ) : ℂ) * x) *
          (∑' j : Fin r → ℕ, (-q) ^ (∑ i, j i) *
            (QCalculus.qNumber q ((∑ i, j i : ℕ) + y)) ^ (k + n)) *
          (QCalculus.qNumber q x) ^ (m - k) := by
    rw [Summable.tsum_finsetSum (fun k _ ↦
      ((summable_qEulerPoly_term (k + n) r hq y).mul_left _).mul_right _)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [tsum_mul_right, tsum_mul_left]
  have hR_swap :
      (∑' j : Fin r → ℕ, ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℂ) *
          ((-q) ^ (∑ i, j i) * (QCalculus.qNumber q ((∑ i, j i : ℕ) + (x + y))) ^ (m + k)) *
          q ^ (((n - k : ℕ) : ℂ) * x) * (QCalculus.qNumber q (-x)) ^ (n - k)) =
        ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℂ) *
          (∑' j : Fin r → ℕ, (-q) ^ (∑ i, j i) *
            (QCalculus.qNumber q ((∑ i, j i : ℕ) + (x + y))) ^ (m + k)) *
          q ^ (((n - k : ℕ) : ℂ) * x) * (QCalculus.qNumber q (-x)) ^ (n - k) := by
    rw [Summable.tsum_finsetSum (fun k _ ↦
      (((summable_qEulerPoly_term (m + k) r hq (x + y)).mul_left _).mul_right _).mul_right _)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [tsum_mul_right, tsum_mul_right, tsum_mul_left]
  have hmul :=
    congrArg ((QCalculus.qNumber q 2) ^ r * ·) (hL_swap.symm.trans (hsum_L.trans hR_swap))
  simp only [Finset.mul_sum] at hmul
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans (hmul.trans (Finset.sum_congr rfl fun k _ ↦ ?_))
  · rw [qEulerPoly_def]; ring
  · rw [qEulerPoly_def]; ring

/-- Main symmetric binomial identity: for $q \ne 0$, $\lVert q \rVert < 1$,
$m, n, r \in \mathbb{N}$, and all $x, y \in \mathbb{C}$,
$\sum_{k=0}^m \binom{m}{k} q^{k x} E_{k + n, q}^{(r)}(y) [x]_q^{m - k} =
\sum_{k=0}^n \binom{n}{k} q^{-k x} E_{m + k, q}^{(r)}(x + y) [-x]_q^{n - k}$. -/
theorem sum_choose_qEulerPoly_symm (m n r : ℕ) {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (x y : ℂ) :
    ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℂ) * q ^ ((k : ℂ) * x) *
        qEulerPoly (k + n) r q y * (QCalculus.qNumber q x) ^ (m - k) =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℂ) * q ^ (-((k : ℂ) * x)) *
        qEulerPoly (m + k) r q (x + y) * (QCalculus.qNumber q (-x)) ^ (n - k) := by
  have haux := congrArg (q ^ (-((n : ℂ) * x)) * ·)
    (sum_choose_qEulerPoly_symm_aux m n r hq0 hq x y)
  simp only [Finset.mul_sum] at haux
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans (haux.trans (Finset.sum_congr rfl fun k hk ↦ ?_))
  · have hexp : q ^ (-((n : ℂ) * x)) * q ^ (((k + n : ℕ) : ℂ) * x) = q ^ ((k : ℂ) * x) := by
      rw [← Complex.cpow_add _ _ hq0]
      congr 1; push_cast; ring
    rw [← hexp]; ring
  · rw [Finset.mem_range] at hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp hk
    have hexp : q ^ (-((n : ℂ) * x)) * q ^ (((n - k : ℕ) : ℂ) * x) = q ^ (-((k : ℂ) * x)) := by
      rw [← Complex.cpow_add _ _ hq0, Nat.cast_sub hkn]
      congr 1; ring
    rw [← hexp]; ring

end SymmetricGeneratingAndBinomial

end Papers.arxiv_1312_6977
