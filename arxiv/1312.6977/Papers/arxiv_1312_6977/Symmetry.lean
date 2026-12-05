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

public import Papers.arxiv_1312_6977.QEulerZeta

/-!
# Symmetric Identities for Higher-Order $q$-Euler Polynomials (Theorems 2–3)

Formalization of Theorem 2, the alternating higher-order $q$-power sum `qEulerPowerSum`
($S_{n,i,q}^{(r)}(a)$), Eqs. (10)–(13), and Theorem 3 from Section 2 of `arXiv:1312.6977v1`
(`2013-12-25`):

1. **Theorem 2 (`qEulerPoly_symm` and `qEulerPoly_symm_ofReal`)**:
   For odd $a, b \in \mathbb{N}$ and all $n, r \in \mathbb{N}$, $x \in \mathbb{C}$,
   $$[2]_{q^b}^r [a]_q^n \sum_{j_1,\dots,j_r=0}^{a-1} (-1)^{\sum j_l} q^{b \sum j_l}
     E_{n,q^a}^{(r)}\!\left(bx + \frac{b}{a}\sum j_l\right) =
   [2]_{q^a}^r [b]_q^n \sum_{j_1,\dots,j_r=0}^{b-1} (-1)^{\sum j_l} q^{a \sum j_l}
     E_{n,q^b}^{(r)}\!\left(ax + \frac{a}{b}\sum j_l\right)$$
   proved directly on the complex sector $-\pi / \max(a, b) < \arg(q) \le \pi / \max(a, b)$
   with $\lVert q \rVert < 1$, and for positive real $q \in (0, 1)$. Notice that for polynomials
   ($s = -n$), no $x > 0$ restriction is needed.
2. **Alternating $q$-power sums Eq. (11) (repaired)**:
   `qEulerPowerSum n i r q a` ($S_{n,i,q}^{(r)}(a)$) matches Eqs. (10), (12), (13), and
   Theorem 3 (where Eq. (11) line 183 is written for base $q^b$ on the LHS and base $q$ on the
   RHS).
3. **Expansions Eqs. (10), (12), (13) and Theorem 3**:
   `sum_choose_qEulerPoly_eq_sum_qEulerPowerSum`, `qEulerPoly_symm_lhs_eq`,
   `qEulerPoly_symm_rhs_eq`, and `qEulerPoly_symm_powerSum` (plus `_ofReal` variants).

## Main declarations

* `Papers.arxiv_1312_6977.qEulerPoly_symm` (Theorem 2, complex sector),
  `Papers.arxiv_1312_6977.qEulerPoly_symm_ofReal` (Theorem 2, positive real $q$).
* `Papers.arxiv_1312_6977.qEulerPowerSum`, `Papers.arxiv_1312_6977.qEulerPowerSum_def`.
* `Papers.arxiv_1312_6977.sum_choose_qEulerPoly_eq_sum_qEulerPowerSum` (Eq. (10)),
  `Papers.arxiv_1312_6977.qEulerPoly_symm_lhs_eq` (Eq. (12)),
  `Papers.arxiv_1312_6977.qEulerPoly_symm_rhs_eq` (Eq. (13)).
* `Papers.arxiv_1312_6977.qEulerPoly_symm_powerSum` (Theorem 3, complex sector),
  `Papers.arxiv_1312_6977.qEulerPoly_symm_powerSum_ofReal` (Theorem 3, positive real $q$).

## Source correspondence

* `main.tex` (`arXiv:1312.6977v1`, `2013-12-25`), Section 2:
  - Theorem 2 (lines 154–163): `Papers.arxiv_1312_6977.qEulerPoly_symm`,
    `Papers.arxiv_1312_6977.qEulerPoly_symm_ofReal`.
  - Eq. (10) (lines 173–180) and Eq. (11) (lines 182–184):
    `Papers.arxiv_1312_6977.qEulerPowerSum`,
    `Papers.arxiv_1312_6977.sum_choose_qEulerPoly_eq_sum_qEulerPowerSum`.
  - Eq. (12) (lines 188–191): `Papers.arxiv_1312_6977.qEulerPoly_symm_lhs_eq`.
  - Eq. (13) (lines 195–198): `Papers.arxiv_1312_6977.qEulerPoly_symm_rhs_eq`.
  - Theorem 3 (lines 203–212): `Papers.arxiv_1312_6977.qEulerPoly_symm_powerSum`,
    `Papers.arxiv_1312_6977.qEulerPoly_symm_powerSum_ofReal`.

## Formalization notes

See `Papers/arxiv_1312_6977/README.md` (`## Formalization Notes`) and
`Papers/arxiv_1312_6977/Errata.lean` for compiling counterexamples to Eqs. (12)–(13) and the
polynomial power-sum symmetry identity under the literal Eq. (11) base $q$ (instead of $q^b$ /
$q^a$), and to the polynomial symmetry identities under unrestricted $\lVert q \rVert < 1$ at
$q = -1/2$.
-/

@[expose] public section

namespace Papers.arxiv_1312_6977

open Finset Filter Complex
open scoped Topology BigOperators

/-! ### Alternating higher-order $q$-power sums Eq. (11) -/

section PowerSumDef

/-- Alternating higher-order $q$-power sum $S_{n,i,q}^{(r)}(a) =
\sum_{j_1,\dots,j_r=0}^{a-1} (-1)^{\sum j_l} q^{\sum (n - i + 1) j_l} [j_1 + \dots + j_r]_q^i$,
defined with consistent base $q$ so that $S_{n,i,q^b}^{(r)}(a)$ matches the shifted polynomial
power-sum expansions and symmetry identities. -/
noncomputable def qEulerPowerSum (n i r : ℕ) (q : ℂ) (a : ℕ) : ℂ :=
  ∑ j : Fin r → Fin a,
    (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * q ^ ((n - i + 1) * ∑ l, (j l : ℕ)) *
      (QCalculus.qNumber q (∑ l, (j l : ℕ) : ℕ)) ^ i

/-- Unfolding of `qEulerPowerSum`. -/
theorem qEulerPowerSum_def (n i r : ℕ) (q : ℂ) (a : ℕ) :
    qEulerPowerSum n i r q a = ∑ j : Fin r → Fin a,
      (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * q ^ ((n - i + 1) * ∑ l, (j l : ℕ)) *
        (QCalculus.qNumber q (∑ l, (j l : ℕ) : ℕ)) ^ i :=
  rfl

end PowerSumDef

/-! ### Theorem 2: symmetric polynomial identity -/

section TheoremTwo

private lemma fin_sum_mod_eq' {r b : ℕ} (n : Fin r → ℕ) (i : Fin r → Fin b) :
    (∑ l, ((i l : ℕ) + b * n l) : ℕ) = ∑ l, (i l : ℕ) + b * ∑ l, n l := by
  simp [Finset.sum_add_distrib, Finset.mul_sum]

private lemma neg_one_pow_add_odd_mul' (b : ℕ) (hb : b % 2 = 1) (u v : ℕ) :
    (-1 : ℂ) ^ (u + b * v) = (-1 : ℂ) ^ (u + v) := by
  have hodd : Odd b := Nat.odd_iff.mpr hb
  rw [pow_add, pow_add, pow_mul, hodd.neg_one_pow]

private lemma arg_q_div_lt_of_max_lt' {q : ℂ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (harg_lo : -(Real.pi / max a b) < q.arg) (harg_hi : q.arg ≤ Real.pi / max a b) :
    (-(Real.pi / a) < q.arg ∧ q.arg ≤ Real.pi / a) ∧
      (-(Real.pi / b) < q.arg ∧ q.arg ≤ Real.pi / b) := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have harg_lo' : -(Real.pi / max (a : ℝ) (b : ℝ)) < q.arg := by
    simpa [Nat.cast_max] using harg_lo
  have harg_hi' : q.arg ≤ Real.pi / max (a : ℝ) (b : ℝ) := by
    simpa [Nat.cast_max] using harg_hi
  have hdiv_a : Real.pi / max (a : ℝ) (b : ℝ) ≤ Real.pi / a :=
    div_le_div_of_nonneg_left Real.pi_pos.le ha_pos (le_max_left _ _)
  have hdiv_b : Real.pi / max (a : ℝ) (b : ℝ) ≤ Real.pi / b :=
    div_le_div_of_nonneg_left Real.pi_pos.le hb_pos (le_max_right _ _)
  exact ⟨⟨lt_of_le_of_lt (neg_le_neg hdiv_a) harg_lo', harg_hi'.trans hdiv_a⟩,
    ⟨lt_of_le_of_lt (neg_le_neg hdiv_b) harg_lo', harg_hi'.trans hdiv_b⟩⟩

private lemma summable_finMod_poly_left {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (n r : ℕ)
    {q : ℂ} (hq : ‖q‖ < 1) (x : ℂ) (j : Fin r → Fin a) :
    Summable fun p : (Fin r → Fin b) × (Fin r → ℕ) ↦
      (-1 : ℂ) ^ (∑ l, ((p.1 l : ℕ) + b * p.2 l)) *
        q ^ (a * ∑ l, ((p.1 l : ℕ) + b * p.2 l)) *
        (QCalculus.qNumber q
          ((a : ℂ) * (b : ℂ) * (x + (∑ l, p.2 l : ℕ)) +
            (b : ℂ) * (∑ l, (j l : ℕ) : ℕ) + (a : ℂ) * (∑ l, (p.1 l : ℕ) : ℕ))) ^ n := by
  have hnorm : ‖-q ^ a‖ < 1 := by
    rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq ha.ne'
  set M : ℝ := (1 + ‖q ^ ((a : ℂ) * (b : ℂ) * x + (b : ℂ) * (∑ l, (j l : ℕ) : ℕ))‖) / ‖1 - q‖
  have hsum_m : Summable fun m : Fin r → ℕ ↦ ‖(-q ^ a) ^ (∑ l, m l)‖ * M ^ n :=
    (summable_norm_pow_sum_fin hnorm r).mul_right (M ^ n)
  have hsum_p : Summable fun p : (Fin r → Fin b) × (Fin r → ℕ) ↦
      ‖(-q ^ a) ^ (∑ l, ((p.1 l : ℕ) + b * p.2 l))‖ * M ^ n :=
    ((finModEquiv r b hb).symm.summable_iff).mpr hsum_m
  have hpoly : Summable fun p : (Fin r → Fin b) × (Fin r → ℕ) ↦
      (-q ^ a) ^ (∑ l, ((p.1 l : ℕ) + b * p.2 l)) *
        (QCalculus.qNumber q
          ((a : ℂ) * (b : ℂ) * (x + (∑ l, p.2 l : ℕ)) +
            (b : ℂ) * (∑ l, (j l : ℕ) : ℕ) + (a : ℂ) * (∑ l, (p.1 l : ℕ) : ℕ))) ^ n := by
    refine (hsum_p.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨i, m⟩ ↦ ?_).of_norm
    rw [norm_mul, norm_pow, norm_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ n) (by positivity)
    have hnat :
        (a : ℂ) * (b : ℂ) * (x + (∑ l, m l : ℕ)) +
          (b : ℂ) * (∑ l, (j l : ℕ) : ℕ) + (a : ℂ) * (∑ l, (i l : ℕ) : ℕ) =
          (((a * b * ∑ l, m l + a * ∑ l, (i l : ℕ) : ℕ) : ℂ)) +
            ((a : ℂ) * (b : ℂ) * x + (b : ℂ) * (∑ l, (j l : ℕ) : ℕ)) := by
      push_cast; ring
    rw [hnat]
    exact norm_qNumber_add_nat_le hq _ _
  refine hpoly.congr fun ⟨i, m⟩ ↦ ?_
  have hpow : (-q ^ a) ^ (∑ l, ((i l : ℕ) + b * m l)) =
      (-1 : ℂ) ^ (∑ l, ((i l : ℕ) + b * m l)) * q ^ (a * ∑ l, ((i l : ℕ) + b * m l)) := by
    rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
  rw [hpow]

private lemma qEulerPoly_symm_left_core {a b : ℕ} (ha : 0 < a) (hb : b % 2 = 1) (n r : ℕ)
    {q : ℂ} (hq : ‖q‖ < 1) (x : ℂ)
    (hmul_split : ∀ (j : Fin r → Fin a) (m : Fin r → ℕ),
      QCalculus.qNumber q
          ((a : ℂ) * (((∑ l, m l : ℕ) : ℂ) +
            ((b : ℂ) * x + (b : ℂ) / a * (∑ l, (j l : ℕ) : ℕ)))) =
        QCalculus.qNumber q (a : ℂ) *
          QCalculus.qNumber (q ^ a) (((∑ l, m l : ℕ) : ℂ) +
            ((b : ℂ) * x + (b : ℂ) / a * (∑ l, (j l : ℕ) : ℕ)))) :
    (QCalculus.qNumber (q ^ b) 2) ^ r * (QCalculus.qNumber q (a : ℂ)) ^ n *
        ∑ j : Fin r → Fin a, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * q ^ (b * ∑ l, (j l : ℕ)) *
          qEulerPoly n r (q ^ a) ((b : ℂ) * x + (b : ℂ) / a * (∑ l, (j l : ℕ) : ℕ)) =
      (QCalculus.qNumber (q ^ a) 2) ^ r * (QCalculus.qNumber (q ^ b) 2) ^ r *
        ∑ j : Fin r → Fin a, ∑ i : Fin r → Fin b, ∑' m : Fin r → ℕ,
          (-1 : ℂ) ^ (∑ l, ((i l : ℕ) + (j l : ℕ) + m l)) *
            q ^ (∑ l, (b * (j l : ℕ) + a * (i l : ℕ) + a * b * m l)) *
            (QCalculus.qNumber q
              ((a : ℂ) * (b : ℂ) * (x + (∑ l, m l : ℕ)) +
                (b : ℂ) * (∑ l, (j l : ℕ) : ℕ) + (a : ℂ) * (∑ l, (i l : ℕ) : ℕ))) ^ n := by
  have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hb
  have ha0 : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  let f : (Fin r → Fin a) → (Fin r → Fin b) → (Fin r → ℕ) → ℂ := fun j i m ↦
    (-1 : ℂ) ^ (∑ l, ((i l : ℕ) + b * m l)) * q ^ (a * ∑ l, ((i l : ℕ) + b * m l)) *
      (QCalculus.qNumber q
        ((a : ℂ) * (b : ℂ) * (x + (∑ l, m l : ℕ)) +
          (b : ℂ) * (∑ l, (j l : ℕ) : ℕ) + (a : ℂ) * (∑ l, (i l : ℕ) : ℕ))) ^ n
  have hinner : ∀ j : Fin r → Fin a,
      (QCalculus.qNumber q (a : ℂ)) ^ n *
          qEulerPoly n r (q ^ a) ((b : ℂ) * x + (b : ℂ) / a * (∑ l, (j l : ℕ) : ℕ)) =
        (QCalculus.qNumber (q ^ a) 2) ^ r *
          ∑ i : Fin r → Fin b, ∑' m : Fin r → ℕ, f j i m := by
    intro j
    rw [qEulerPoly_def]
    have hsum_p : Summable fun p : (Fin r → Fin b) × (Fin r → ℕ) ↦ f j p.1 p.2 :=
      summable_finMod_poly_left ha hb_pos n r hq x j
    have heqv_tsum :
        (QCalculus.qNumber q (a : ℂ)) ^ n *
          (∑' k : Fin r → ℕ, (-q ^ a) ^ (∑ l, k l) *
            (QCalculus.qNumber (q ^ a)
              ((∑ l, k l : ℕ) + ((b : ℂ) * x + (b : ℂ) / a * (∑ l, (j l : ℕ) : ℕ)))) ^ n) =
          ∑' p : (Fin r → Fin b) × (Fin r → ℕ), f j p.1 p.2 := by
      rw [← tsum_mul_left, ← (finModEquiv r b hb_pos).symm.tsum_eq]
      refine tsum_congr fun ⟨i, m⟩ ↦ ?_
      dsimp only [finModEquiv_symm_apply, f]
      have hw : (a : ℂ) * (((∑ l, ((i l : ℕ) + b * m l) : ℕ) : ℂ) +
          ((b : ℂ) * x + (b : ℂ) / a * (∑ l, (j l : ℕ) : ℕ))) =
          (a : ℂ) * (b : ℂ) * (x + (∑ l, m l : ℕ)) +
            (b : ℂ) * (∑ l, (j l : ℕ) : ℕ) + (a : ℂ) * (∑ l, (i l : ℕ) : ℕ) := by
        rw [fin_sum_mod_eq' m i]
        push_cast
        field_simp [ha0]
        ring
      have hpow : (-q ^ a) ^ (∑ l, ((i l : ℕ) + b * m l)) =
          (-1 : ℂ) ^ (∑ l, ((i l : ℕ) + b * m l)) * q ^ (a * ∑ l, ((i l : ℕ) + b * m l)) := by
        rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
      have hmul' : QCalculus.qNumber (q ^ a)
          (((∑ l, ((i l : ℕ) + b * m l) : ℕ) : ℂ) +
            ((b : ℂ) * x + (b : ℂ) / a * (∑ l, (j l : ℕ) : ℕ))) *
          QCalculus.qNumber q (a : ℂ) =
          QCalculus.qNumber q ((a : ℂ) * (b : ℂ) * (x + (∑ l, m l : ℕ)) +
            (b : ℂ) * (∑ l, (j l : ℕ) : ℕ) + (a : ℂ) * (∑ l, (i l : ℕ) : ℕ)) := by
        rw [mul_comm, ← hmul_split j (fun l ↦ (i l : ℕ) + b * m l), hw]
      calc
        (QCalculus.qNumber q (a : ℂ)) ^ n * ((-q ^ a) ^ (∑ l, ((i l : ℕ) + b * m l)) *
            (QCalculus.qNumber (q ^ a) (((∑ l, ((i l : ℕ) + b * m l) : ℕ) : ℂ) +
              ((b : ℂ) * x + (b : ℂ) / a * (∑ l, (j l : ℕ) : ℕ)))) ^ n)
            = (-q ^ a) ^ (∑ l, ((i l : ℕ) + b * m l)) *
                (QCalculus.qNumber (q ^ a) (((∑ l, ((i l : ℕ) + b * m l) : ℕ) : ℂ) +
                  ((b : ℂ) * x + (b : ℂ) / a * (∑ l, (j l : ℕ) : ℕ))) *
                  QCalculus.qNumber q (a : ℂ)) ^ n := by rw [mul_pow]; ring
        _ = (-1 : ℂ) ^ (∑ l, ((i l : ℕ) + b * m l)) * q ^ (a * ∑ l, ((i l : ℕ) + b * m l)) *
              (QCalculus.qNumber q ((a : ℂ) * (b : ℂ) * (x + (∑ l, m l : ℕ)) +
                (b : ℂ) * (∑ l, (j l : ℕ) : ℕ) + (a : ℂ) * (∑ l, (i l : ℕ) : ℕ))) ^ n := by
              rw [hmul', hpow]
    have hts_swap : (∑' p : (Fin r → Fin b) × (Fin r → ℕ), f j p.1 p.2) =
        ∑ i : Fin r → Fin b, ∑' m : Fin r → ℕ, f j i m := by
      calc
        (∑' p : (Fin r → Fin b) × (Fin r → ℕ), f j p.1 p.2)
            = ∑' i : Fin r → Fin b, ∑' m : Fin r → ℕ, f j i m := hsum_p.tsum_prod
        _ = ∑ i : Fin r → Fin b, ∑' m : Fin r → ℕ, f j i m := tsum_fintype _
    calc
      (QCalculus.qNumber q (a : ℂ)) ^ n *
          ((QCalculus.qNumber (q ^ a) 2) ^ r *
            ∑' k : Fin r → ℕ, (-q ^ a) ^ (∑ l, k l) *
              (QCalculus.qNumber (q ^ a)
                ((∑ l, k l : ℕ) + ((b : ℂ) * x + (b : ℂ) / a * (∑ l, (j l : ℕ) : ℕ)))) ^ n)
          = (QCalculus.qNumber (q ^ a) 2) ^ r *
              ((QCalculus.qNumber q (a : ℂ)) ^ n *
                ∑' k : Fin r → ℕ, (-q ^ a) ^ (∑ l, k l) *
                  (QCalculus.qNumber (q ^ a)
                    ((∑ l, k l : ℕ) +
                      ((b : ℂ) * x + (b : ℂ) / a * (∑ l, (j l : ℕ) : ℕ)))) ^ n) := by ring
      _ = (QCalculus.qNumber (q ^ a) 2) ^ r *
            ∑' p : (Fin r → Fin b) × (Fin r → ℕ), f j p.1 p.2 := by rw [heqv_tsum]
      _ = (QCalculus.qNumber (q ^ a) 2) ^ r *
            ∑ i : Fin r → Fin b, ∑' m : Fin r → ℕ, f j i m := by rw [hts_swap]
  have hsum_step :
      (QCalculus.qNumber (q ^ b) 2) ^ r * (QCalculus.qNumber q (a : ℂ)) ^ n *
          ∑ j : Fin r → Fin a, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * q ^ (b * ∑ l, (j l : ℕ)) *
            qEulerPoly n r (q ^ a) ((b : ℂ) * x + (b : ℂ) / a * (∑ l, (j l : ℕ) : ℕ)) =
        (QCalculus.qNumber (q ^ a) 2) ^ r * (QCalculus.qNumber (q ^ b) 2) ^ r *
          ∑ j : Fin r → Fin a, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * q ^ (b * ∑ l, (j l : ℕ)) *
            ∑ i : Fin r → Fin b, ∑' m : Fin r → ℕ, f j i m := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := hinner j
    calc
      (QCalculus.qNumber (q ^ b) 2) ^ r * (QCalculus.qNumber q (a : ℂ)) ^ n *
          ((-1 : ℂ) ^ (∑ l, (j l : ℕ)) * q ^ (b * ∑ l, (j l : ℕ)) *
            qEulerPoly n r (q ^ a) ((b : ℂ) * x + (b : ℂ) / a * (∑ l, (j l : ℕ) : ℕ)))
          = (QCalculus.qNumber (q ^ b) 2) ^ r *
              ((-1 : ℂ) ^ (∑ l, (j l : ℕ)) * q ^ (b * ∑ l, (j l : ℕ))) *
              ((QCalculus.qNumber q (a : ℂ)) ^ n *
                qEulerPoly n r (q ^ a) ((b : ℂ) * x + (b : ℂ) / a * (∑ l, (j l : ℕ) : ℕ))) := by
            ring
      _ = (QCalculus.qNumber (q ^ b) 2) ^ r *
            ((-1 : ℂ) ^ (∑ l, (j l : ℕ)) * q ^ (b * ∑ l, (j l : ℕ))) *
            ((QCalculus.qNumber (q ^ a) 2) ^ r *
              ∑ i : Fin r → Fin b, ∑' m : Fin r → ℕ, f j i m) := by rw [hj]
      _ = (QCalculus.qNumber (q ^ a) 2) ^ r * (QCalculus.qNumber (q ^ b) 2) ^ r *
            ((-1 : ℂ) ^ (∑ l, (j l : ℕ)) * q ^ (b * ∑ l, (j l : ℕ)) *
              ∑ i : Fin r → Fin b, ∑' m : Fin r → ℕ, f j i m) := by ring
  rw [hsum_step]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have hneg : (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * (-1 : ℂ) ^ (∑ l, ((i l : ℕ) + b * m l)) =
      (-1 : ℂ) ^ (∑ l, ((i l : ℕ) + (j l : ℕ) + m l)) := by
    rw [fin_sum_mod_eq' m i, ← pow_add,
      show (∑ l, (j l : ℕ)) + (∑ l, (i l : ℕ) + b * ∑ l, m l) =
        (∑ l, ((i l : ℕ) + (j l : ℕ))) + b * ∑ l, m l by
        simp [Finset.sum_add_distrib]; ring,
      neg_one_pow_add_odd_mul' b hb, ← Finset.sum_add_distrib]
  have hqpow : q ^ (b * ∑ l, (j l : ℕ)) * q ^ (a * ∑ l, ((i l : ℕ) + b * m l)) =
      q ^ (∑ l, (b * (j l : ℕ) + a * (i l : ℕ) + a * b * m l)) := by
    rw [← pow_add]
    congr 1
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  dsimp only [f]
  calc
    (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * q ^ (b * ∑ l, (j l : ℕ)) *
        ((-1 : ℂ) ^ (∑ l, ((i l : ℕ) + b * m l)) * q ^ (a * ∑ l, ((i l : ℕ) + b * m l)) *
          (QCalculus.qNumber q
            ((a : ℂ) * (b : ℂ) * (x + (∑ l, m l : ℕ)) +
              (b : ℂ) * (∑ l, (j l : ℕ) : ℕ) + (a : ℂ) * (∑ l, (i l : ℕ) : ℕ))) ^ n)
        = ((-1 : ℂ) ^ (∑ l, (j l : ℕ)) * (-1 : ℂ) ^ (∑ l, ((i l : ℕ) + b * m l))) *
            (q ^ (b * ∑ l, (j l : ℕ)) * q ^ (a * ∑ l, ((i l : ℕ) + b * m l))) *
            (QCalculus.qNumber q
              ((a : ℂ) * (b : ℂ) * (x + (∑ l, m l : ℕ)) +
                (b : ℂ) * (∑ l, (j l : ℕ) : ℕ) + (a : ℂ) * (∑ l, (i l : ℕ) : ℕ))) ^ n := by ring
    _ = (-1 : ℂ) ^ (∑ l, ((i l : ℕ) + (j l : ℕ) + m l)) *
          q ^ (∑ l, (b * (j l : ℕ) + a * (i l : ℕ) + a * b * m l)) *
          (QCalculus.qNumber q
            ((a : ℂ) * (b : ℂ) * (x + (∑ l, m l : ℕ)) +
              (b : ℂ) * (∑ l, (j l : ℕ) : ℕ) + (a : ℂ) * (∑ l, (i l : ℕ) : ℕ))) ^ n := by
          rw [hneg, hqpow]

private lemma poly_symm_double_sum_comm {a b n r : ℕ} (q x : ℂ) :
    (∑ j : Fin r → Fin a, ∑ i : Fin r → Fin b, ∑' m : Fin r → ℕ,
      (-1 : ℂ) ^ (∑ l, ((i l : ℕ) + (j l : ℕ) + m l)) *
        q ^ (∑ l, (b * (j l : ℕ) + a * (i l : ℕ) + a * b * m l)) *
        (QCalculus.qNumber q
          ((a : ℂ) * (b : ℂ) * (x + (∑ l, m l : ℕ)) +
            (b : ℂ) * (∑ l, (j l : ℕ) : ℕ) + (a : ℂ) * (∑ l, (i l : ℕ) : ℕ))) ^ n) =
      ∑ j : Fin r → Fin b, ∑ i : Fin r → Fin a, ∑' m : Fin r → ℕ,
        (-1 : ℂ) ^ (∑ l, ((i l : ℕ) + (j l : ℕ) + m l)) *
          q ^ (∑ l, (a * (j l : ℕ) + b * (i l : ℕ) + b * a * m l)) *
          (QCalculus.qNumber q
            ((b : ℂ) * (a : ℂ) * (x + (∑ l, m l : ℕ)) +
              (a : ℂ) * (∑ l, (j l : ℕ) : ℕ) + (b : ℂ) * (∑ l, (i l : ℕ) : ℕ))) ^ n := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ tsum_congr fun m ↦ ?_
  have hneg : (∑ l, ((j l : ℕ) + (i l : ℕ) + m l)) = ∑ l, ((i l : ℕ) + (j l : ℕ) + m l) :=
    Finset.sum_congr rfl fun l _ ↦ by ring
  have hpow : (∑ l, (b * (i l : ℕ) + a * (j l : ℕ) + a * b * m l)) =
      ∑ l, (a * (j l : ℕ) + b * (i l : ℕ) + b * a * m l) :=
    Finset.sum_congr rfl fun l _ ↦ by ring
  have hden : (a : ℂ) * (b : ℂ) * (x + (∑ l, m l : ℕ)) +
      (b : ℂ) * (∑ l, (i l : ℕ) : ℕ) + (a : ℂ) * (∑ l, (j l : ℕ) : ℕ) =
      (b : ℂ) * (a : ℂ) * (x + (∑ l, m l : ℕ)) +
        (a : ℂ) * (∑ l, (j l : ℕ) : ℕ) + (b : ℂ) * (∑ l, (i l : ℕ) : ℕ) := by ring
  rw [hneg, hpow, hden]

/-- Symmetric identity for the higher-order $q$-Euler polynomials for odd $a, b \in \mathbb{N}$
on the complex sector $-\pi / \max(a, b) < \arg(q) \le \pi / \max(a, b)$ with $\lVert q \rVert < 1$,
for all $n, r \in \mathbb{N}$ and all $x \in \mathbb{C}$. -/
theorem qEulerPoly_symm {a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) (n r : ℕ)
    {q : ℂ} (hq : ‖q‖ < 1) (harg_lo : -(Real.pi / max a b) < q.arg)
    (harg_hi : q.arg ≤ Real.pi / max a b) (x : ℂ) :
    (QCalculus.qNumber (q ^ b) 2) ^ r * (QCalculus.qNumber q (a : ℂ)) ^ n *
        ∑ j : Fin r → Fin a, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * q ^ (b * ∑ l, (j l : ℕ)) *
          qEulerPoly n r (q ^ a) ((b : ℂ) * x + (b : ℂ) / a * (∑ l, (j l : ℕ) : ℕ)) =
      (QCalculus.qNumber (q ^ a) 2) ^ r * (QCalculus.qNumber q (b : ℂ)) ^ n *
        ∑ j : Fin r → Fin b, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * q ^ (a * ∑ l, (j l : ℕ)) *
          qEulerPoly n r (q ^ b) ((a : ℂ) * x + (a : ℂ) / b * (∑ l, (j l : ℕ) : ℕ)) := by
  have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h ↦ by simp [h] at ha
  have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hb
  obtain ⟨⟨harg_a_lo, harg_a_hi⟩, ⟨harg_b_lo, harg_b_hi⟩⟩ :=
    arg_q_div_lt_of_max_lt' ha_pos hb_pos harg_lo harg_hi
  have hL := qEulerPoly_symm_left_core ha_pos hb n r hq x
    (fun _ _ ↦ qNumber_mul_nat hq ha_pos harg_a_lo harg_a_hi _)
  have hR := qEulerPoly_symm_left_core hb_pos ha n r hq x
    (fun _ _ ↦ qNumber_mul_nat hq hb_pos harg_b_lo harg_b_hi _)
  rw [hL, hR, poly_symm_double_sum_comm, mul_comm ((QCalculus.qNumber (q ^ b) 2) ^ r)]

/-- Real specialization of the higher-order $q$-Euler polynomial symmetry identity for odd
$a, b \in \mathbb{N}$, $q \in (0, 1)$, and all $n, r \in \mathbb{N}$, $x \in \mathbb{C}$. -/
theorem qEulerPoly_symm_ofReal {a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) (n r : ℕ)
    {q : ℝ} (hq_pos : 0 < q) (hq_lt : q < 1) (x : ℂ) :
    (QCalculus.qNumber ((q : ℂ) ^ b) 2) ^ r * (QCalculus.qNumber (q : ℂ) (a : ℂ)) ^ n *
        ∑ j : Fin r → Fin a, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * (q : ℂ) ^ (b * ∑ l, (j l : ℕ)) *
          qEulerPoly n r ((q : ℂ) ^ a) ((b : ℂ) * x + (b : ℂ) / a * (∑ l, (j l : ℕ) : ℕ)) =
      (QCalculus.qNumber ((q : ℂ) ^ a) 2) ^ r * (QCalculus.qNumber (q : ℂ) (b : ℂ)) ^ n *
        ∑ j : Fin r → Fin b, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * (q : ℂ) ^ (a * ∑ l, (j l : ℕ)) *
          qEulerPoly n r ((q : ℂ) ^ b) ((a : ℂ) * x + (a : ℂ) / b * (∑ l, (j l : ℕ) : ℕ)) := by
  have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h ↦ by simp [h] at ha
  have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hb
  have hq_norm : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hq_pos] using hq_lt
  have hL := qEulerPoly_symm_left_core ha_pos hb n r hq_norm x
    (fun _ _ ↦ qNumber_mul_ofReal hq_pos hq_lt ha_pos _)
  have hR := qEulerPoly_symm_left_core hb_pos ha n r hq_norm x
    (fun _ _ ↦ qNumber_mul_ofReal hq_pos hq_lt hb_pos _)
  rw [hL, hR, poly_symm_double_sum_comm, mul_comm ((QCalculus.qNumber ((q : ℂ) ^ b) 2) ^ r)]

end TheoremTwo

/-! ### Eqs. (10), (12), (13) and Theorem 3 -/

section TheoremThree

private lemma qEulerPoly_at_zero (n r : ℕ) (x : ℂ) :
    qEulerPoly n r 0 x = (QCalculus.qNumber 0 x) ^ n := by
  rw [qEulerPoly_def]
  have h1 : (QCalculus.qNumber (0 : ℂ) 2) ^ r = 1 := by
    rw [QCalculus.qNumber_def, Complex.zero_cpow (by norm_num)]
    norm_num
  rw [h1, one_mul]
  have hf : ∀ m : Fin r → ℕ,
      (-0 : ℂ) ^ (∑ i, m i) * (QCalculus.qNumber 0 ((∑ i, m i : ℕ) + x)) ^ n =
        if m = 0 then (QCalculus.qNumber 0 x) ^ n else 0 := by
    intro m
    by_cases hm : m = 0
    · subst hm; simp
    · have hne : ∑ i, m i ≠ 0 := by
        intro hs
        apply hm
        ext i
        exact Finset.sum_eq_zero_iff.mp hs i (Finset.mem_univ i)
      simp [hm, hne]
  simp_rw [hf, tsum_ite_eq]

private lemma sum_choose_qEulerPoly_core {a b : ℕ} (ha : 0 < a) (n r : ℕ) {q : ℂ} (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) (x : ℂ)
    (hmul_split : ∀ (j : Fin r → Fin a),
      QCalculus.qNumber q ((b : ℂ) * (∑ l, (j l : ℕ) : ℕ)) =
        QCalculus.qNumber q (a : ℂ) *
          QCalculus.qNumber (q ^ a) ((b : ℂ) / a * (∑ l, (j l : ℕ) : ℕ)))
    (hmul_b : ∀ (j : Fin r → Fin a),
      QCalculus.qNumber q ((b : ℂ) * (∑ l, (j l : ℕ) : ℕ)) =
        QCalculus.qNumber q (b : ℂ) * QCalculus.qNumber (q ^ b) (∑ l, (j l : ℕ) : ℕ))
    (hpow_ab : ∀ (i : ℕ) (j : Fin r → Fin a),
      (q ^ a) ^ (((n - i : ℕ) : ℂ) * ((b : ℂ) / a * (∑ l, (j l : ℕ) : ℕ))) =
        q ^ ((n - i) * b * ∑ l, (j l : ℕ))) :
    ∑ j : Fin r → Fin a, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * q ^ (b * ∑ l, (j l : ℕ)) *
        qEulerPoly n r (q ^ a) ((b : ℂ) * x + (b : ℂ) / a * (∑ l, (j l : ℕ) : ℕ)) =
      ∑ i ∈ Finset.range (n + 1),
        (Nat.choose n i : ℂ) * (QCalculus.qNumber q (b : ℂ) / QCalculus.qNumber q (a : ℂ)) ^ i *
          qEulerPoly (n - i) r (q ^ a) ((b : ℂ) * x) * qEulerPowerSum n i r (q ^ b) a := by
  have ha0 : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hqa0 : q ^ a ≠ 0 := pow_ne_zero a hq0
  have hqa_norm : ‖q ^ a‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq ha.ne'
  have hqa_ne0 : QCalculus.qNumber q (a : ℂ) ≠ 0 :=
    qNumber_ne_zero_of_norm_lt_one hq (Nat.cast_ne_zero.mpr ha.ne')
  have hterm : ∀ j : Fin r → Fin a,
      (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * q ^ (b * ∑ l, (j l : ℕ)) *
          qEulerPoly n r (q ^ a) ((b : ℂ) * x + (b : ℂ) / a * (∑ l, (j l : ℕ) : ℕ)) =
        ∑ i ∈ Finset.range (n + 1),
          (Nat.choose n i : ℂ) * (QCalculus.qNumber q (b : ℂ) / QCalculus.qNumber q (a : ℂ)) ^ i *
            qEulerPoly (n - i) r (q ^ a) ((b : ℂ) * x) *
            ((-1 : ℂ) ^ (∑ l, (j l : ℕ)) * (q ^ b) ^ ((n - i + 1) * ∑ l, (j l : ℕ)) *
              (QCalculus.qNumber (q ^ b) (∑ l, (j l : ℕ) : ℕ)) ^ i) := by
    intro j
    rw [add_comm ((b : ℂ) * x), qEulerPoly_add n r hqa0 hqa_norm]
    rw [← Finset.sum_range_reflect (fun k ↦ (Nat.choose n k : ℂ) *
      (q ^ a) ^ (((b : ℂ) / a * (∑ l, (j l : ℕ) : ℕ)) * (k : ℂ)) *
      qEulerPoly k r (q ^ a) ((b : ℂ) * x) *
      (QCalculus.qNumber (q ^ a) ((b : ℂ) / a * (∑ l, (j l : ℕ) : ℕ))) ^ (n - k)) (n + 1)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub1 : n + 1 - 1 - i = n - i := by omega
    have hsub2 : n - (n - i) = i := by omega
    rw [hsub1, hsub2, Nat.choose_symm hin]
    have hratio : QCalculus.qNumber (q ^ a) ((b : ℂ) / a * (∑ l, (j l : ℕ) : ℕ)) =
        (QCalculus.qNumber q (b : ℂ) / QCalculus.qNumber q (a : ℂ)) *
          QCalculus.qNumber (q ^ b) (∑ l, (j l : ℕ) : ℕ) := by
      have h1 : QCalculus.qNumber (q ^ a) ((b : ℂ) / a * (∑ l, (j l : ℕ) : ℕ)) *
          QCalculus.qNumber q (a : ℂ) =
          QCalculus.qNumber q (b : ℂ) * QCalculus.qNumber (q ^ b) (∑ l, (j l : ℕ) : ℕ) := by
        rw [mul_comm _ (QCalculus.qNumber q (a : ℂ)), ← hmul_split j, hmul_b j]
      rw [eq_div_of_mul_eq hqa_ne0 h1]
      ring
    have hp : (q ^ a) ^ (((b : ℂ) / a * (∑ l, (j l : ℕ) : ℕ)) * ((n - i : ℕ) : ℂ)) =
        q ^ ((n - i) * b * ∑ l, (j l : ℕ)) := by
      rw [mul_comm, hpow_ab i j]
    have hqb : (q ^ b) ^ ((n - i + 1) * ∑ l, (j l : ℕ)) =
        q ^ (b * ∑ l, (j l : ℕ)) * q ^ ((n - i) * b * ∑ l, (j l : ℕ)) := by
      rw [← pow_mul, ← pow_add]
      congr 1; ring
    rw [hp, hratio, mul_pow]
    calc
      (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * q ^ (b * ∑ l, (j l : ℕ)) *
          ((Nat.choose n i : ℂ) * q ^ ((n - i) * b * ∑ l, (j l : ℕ)) *
            qEulerPoly (n - i) r (q ^ a) ((b : ℂ) * x) *
            ((QCalculus.qNumber q (b : ℂ) / QCalculus.qNumber q (a : ℂ)) ^ i *
              QCalculus.qNumber (q ^ b) (∑ l, (j l : ℕ) : ℕ) ^ i))
          = (Nat.choose n i : ℂ) * (QCalculus.qNumber q (b : ℂ) / QCalculus.qNumber q (a : ℂ)) ^ i *
              qEulerPoly (n - i) r (q ^ a) ((b : ℂ) * x) *
              ((-1 : ℂ) ^ (∑ l, (j l : ℕ)) *
                (q ^ (b * ∑ l, (j l : ℕ)) * q ^ ((n - i) * b * ∑ l, (j l : ℕ))) *
                QCalculus.qNumber (q ^ b) (∑ l, (j l : ℕ) : ℕ) ^ i) := by ring
      _ = (Nat.choose n i : ℂ) * (QCalculus.qNumber q (b : ℂ) / QCalculus.qNumber q (a : ℂ)) ^ i *
            qEulerPoly (n - i) r (q ^ a) ((b : ℂ) * x) *
            ((-1 : ℂ) ^ (∑ l, (j l : ℕ)) * (q ^ b) ^ ((n - i + 1) * ∑ l, (j l : ℕ)) *
              QCalculus.qNumber (q ^ b) (∑ l, (j l : ℕ) : ℕ) ^ i) := by rw [hqb]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [qEulerPowerSum_def, Finset.mul_sum]

/-- Alternating $q$-power sum expansion of the shifted polynomial sum on the complex sector
$-\pi / a < \arg(q) \le \pi / a$ with $\lVert q \rVert < 1$, for all $n, r \in \mathbb{N}$,
$a, b > 0$, and $x \in \mathbb{C}$. -/
theorem sum_choose_qEulerPoly_eq_sum_qEulerPowerSum {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (n r : ℕ) {q : ℂ} (hq : ‖q‖ < 1) (harg_lo : -(Real.pi / a) < q.arg)
    (harg_hi : q.arg ≤ Real.pi / a) (x : ℂ) :
    ∑ j : Fin r → Fin a, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * q ^ (b * ∑ l, (j l : ℕ)) *
        qEulerPoly n r (q ^ a) ((b : ℂ) * x + (b : ℂ) / a * (∑ l, (j l : ℕ) : ℕ)) =
      ∑ i ∈ Finset.range (n + 1),
        (Nat.choose n i : ℂ) * (QCalculus.qNumber q (b : ℂ) / QCalculus.qNumber q (a : ℂ)) ^ i *
          qEulerPoly (n - i) r (q ^ a) ((b : ℂ) * x) * qEulerPowerSum n i r (q ^ b) a := by
  by_cases hq0 : q = 0
  · subst hq0
    have hqa : (0 : ℂ) ^ a = 0 := zero_pow ha.ne'
    have hqb : (0 : ℂ) ^ b = 0 := zero_pow hb.ne'
    have hqba : QCalculus.qNumber (0 : ℂ) (b : ℂ) / QCalculus.qNumber (0 : ℂ) (a : ℂ) = 1 := by
      rw [QCalculus.qNumber_def, QCalculus.qNumber_def,
        Complex.zero_cpow (Nat.cast_ne_zero.mpr hb.ne'),
        Complex.zero_cpow (Nat.cast_ne_zero.mpr ha.ne')]
      norm_num
    have hlhs :
        (∑ j : Fin r → Fin a, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * (0 : ℂ) ^ (b * ∑ l, (j l : ℕ)) *
          qEulerPoly n r ((0 : ℂ) ^ a) ((b : ℂ) * x + (b : ℂ) / a * (∑ l, (j l : ℕ) : ℕ))) =
          (QCalculus.qNumber 0 ((b : ℂ) * x)) ^ n := by
      rw [hqa, Finset.sum_eq_single (fun _ ↦ ⟨0, ha⟩)]
      · simp [qEulerPoly_at_zero]
      · intro j _ hj0
        have hne : ∑ l, (j l : ℕ) ≠ 0 := fun hs ↦ hj0 <| funext fun l ↦
          Fin.ext (Finset.sum_eq_zero_iff.mp hs l (Finset.mem_univ l))
        simp [mul_ne_zero hb.ne' hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hrhs :
        (∑ i ∈ Finset.range (n + 1),
          (Nat.choose n i : ℂ) *
            (QCalculus.qNumber (0 : ℂ) (b : ℂ) / QCalculus.qNumber (0 : ℂ) (a : ℂ)) ^ i *
            qEulerPoly (n - i) r ((0 : ℂ) ^ a) ((b : ℂ) * x) *
            qEulerPowerSum n i r ((0 : ℂ) ^ b) a) =
          (QCalculus.qNumber 0 ((b : ℂ) * x)) ^ n := by
      rw [hqba, hqa, hqb, Finset.sum_eq_single 0]
      · simp only [mul_one, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero,
          qEulerPoly_at_zero, pow_zero, qEulerPowerSum_def]
        rw [Finset.sum_eq_single (fun _ ↦ ⟨0, ha⟩)]
        · simp
        · intro j _ hj0
          have hne : ∑ l, (j l : ℕ) ≠ 0 := fun hs ↦ hj0 <| funext fun l ↦
            Fin.ext (Finset.sum_eq_zero_iff.mp hs l (Finset.mem_univ l))
          simp [mul_ne_zero (Nat.succ_ne_zero n) hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro i _ hi0
        have hS0 : qEulerPowerSum n i r 0 a = 0 := by
          rw [qEulerPowerSum_def]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hj : ∑ l, (j l : ℕ) = 0
          · simp [hj, hi0]
          · simp [mul_ne_zero (Nat.succ_ne_zero (n - i)) hj]
        rw [hS0, mul_zero]
      · intro h; simp at h
    exact hlhs.trans hrhs.symm
  · have ha0 : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
    have hq1 : q ≠ 1 := fun h ↦ by simp [h] at hq
    have hqb1 : q ^ b ≠ 1 := fun h ↦ by
      have hlt : ‖q ^ b‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hb.ne'
      rw [h, norm_one] at hlt; exact lt_irrefl 1 hlt
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
    have h1qb : 1 - q ^ b ≠ 0 := sub_ne_zero.mpr (Ne.symm hqb1)
    refine sum_choose_qEulerPoly_core ha n r hq0 hq x ?_ ?_ ?_
    · intro j
      have heq : (b : ℂ) * (∑ l, (j l : ℕ) : ℕ) =
          (a : ℂ) * ((b : ℂ) / a * (∑ l, (j l : ℕ) : ℕ)) := by field_simp [ha0]
      rw [heq]
      exact qNumber_mul_nat hq ha harg_lo harg_hi _
    · intro j
      set m : ℕ := ∑ l, (j l : ℕ)
      rw [QCalculus.qNumber_def, QCalculus.qNumber_def, QCalculus.qNumber_def,
        show (b : ℂ) * (m : ℂ) = ((b * m : ℕ) : ℂ) by push_cast; ring,
        Complex.cpow_natCast, Complex.cpow_natCast, Complex.cpow_natCast, pow_mul]
      field_simp [h1q, h1qb]
    · intro i j
      rw [cpow_nat_mul_eq_pow_cpow hq0 ha harg_lo harg_hi]
      have hexp : (a : ℂ) * (((n - i : ℕ) : ℂ) * ((b : ℂ) / a * (∑ l, (j l : ℕ) : ℕ))) =
          (((n - i) * b * ∑ l, (j l : ℕ) : ℕ) : ℂ) := by
        push_cast; field_simp [ha0]
      rw [hexp, Complex.cpow_natCast]

/-- Real specialization of `sum_choose_qEulerPoly_eq_sum_qEulerPowerSum` for $q \in (0, 1)$. -/
theorem sum_choose_qEulerPoly_eq_sum_qEulerPowerSum_ofReal {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (n r : ℕ) {q : ℝ} (hq_pos : 0 < q) (hq_lt : q < 1) (x : ℂ) :
    ∑ j : Fin r → Fin a, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * (q : ℂ) ^ (b * ∑ l, (j l : ℕ)) *
        qEulerPoly n r ((q : ℂ) ^ a) ((b : ℂ) * x + (b : ℂ) / a * (∑ l, (j l : ℕ) : ℕ)) =
      ∑ i ∈ Finset.range (n + 1),
        (Nat.choose n i : ℂ) *
          (QCalculus.qNumber (q : ℂ) (b : ℂ) / QCalculus.qNumber (q : ℂ) (a : ℂ)) ^ i *
          qEulerPoly (n - i) r ((q : ℂ) ^ a) ((b : ℂ) * x) *
          qEulerPowerSum n i r ((q : ℂ) ^ b) a := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hq_pos] using hq_lt
  have harg : (q : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg hq_pos.le
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  refine sum_choose_qEulerPoly_eq_sum_qEulerPowerSum ha hb n r hq_norm ?_ ?_ x
  · rw [harg, neg_lt_zero]; exact div_pos Real.pi_pos ha_pos
  · rw [harg]; exact (div_pos Real.pi_pos ha_pos).le

/-- Normalized alternating $q$-power sum expansion (left side) on the complex sector
$-\pi / a < \arg(q) \le \pi / a$ with $\lVert q \rVert < 1$, for all $n, r \in \mathbb{N}$,
$a, b > 0$, and $x \in \mathbb{C}$. -/
theorem qEulerPoly_symm_lhs_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (n r : ℕ) {q : ℂ}
    (hq : ‖q‖ < 1) (harg_lo : -(Real.pi / a) < q.arg)
    (harg_hi : q.arg ≤ Real.pi / a) (x : ℂ) :
    (QCalculus.qNumber (q ^ b) 2) ^ r * (QCalculus.qNumber q (a : ℂ)) ^ n *
        ∑ j : Fin r → Fin a, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * q ^ (b * ∑ l, (j l : ℕ)) *
          qEulerPoly n r (q ^ a) ((b : ℂ) * x + (b : ℂ) / a * (∑ l, (j l : ℕ) : ℕ)) =
      (QCalculus.qNumber (q ^ b) 2) ^ r * ∑ i ∈ Finset.range (n + 1),
        (Nat.choose n i : ℂ) * (QCalculus.qNumber q (a : ℂ)) ^ (n - i) *
          (QCalculus.qNumber q (b : ℂ)) ^ i *
          qEulerPoly (n - i) r (q ^ a) ((b : ℂ) * x) * qEulerPowerSum n i r (q ^ b) a := by
  rw [sum_choose_qEulerPoly_eq_sum_qEulerPowerSum ha hb n r hq harg_lo harg_hi x, mul_assoc,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hqa0 : QCalculus.qNumber q (a : ℂ) ≠ 0 :=
    qNumber_ne_zero_of_norm_lt_one hq (Nat.cast_ne_zero.mpr ha.ne')
  have hsplit : (QCalculus.qNumber q (a : ℂ)) ^ n =
      (QCalculus.qNumber q (a : ℂ)) ^ (n - i) * (QCalculus.qNumber q (a : ℂ)) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hin]
  rw [hsplit, div_pow]
  field_simp [pow_ne_zero i hqa0]

/-- Real specialization of `qEulerPoly_symm_lhs_eq` for $q \in (0, 1)$. -/
theorem qEulerPoly_symm_lhs_eq_ofReal {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (n r : ℕ) {q : ℝ}
    (hq_pos : 0 < q) (hq_lt : q < 1) (x : ℂ) :
    (QCalculus.qNumber ((q : ℂ) ^ b) 2) ^ r * (QCalculus.qNumber (q : ℂ) (a : ℂ)) ^ n *
        ∑ j : Fin r → Fin a, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * (q : ℂ) ^ (b * ∑ l, (j l : ℕ)) *
          qEulerPoly n r ((q : ℂ) ^ a) ((b : ℂ) * x + (b : ℂ) / a * (∑ l, (j l : ℕ) : ℕ)) =
      (QCalculus.qNumber ((q : ℂ) ^ b) 2) ^ r * ∑ i ∈ Finset.range (n + 1),
        (Nat.choose n i : ℂ) * (QCalculus.qNumber (q : ℂ) (a : ℂ)) ^ (n - i) *
          (QCalculus.qNumber (q : ℂ) (b : ℂ)) ^ i *
          qEulerPoly (n - i) r ((q : ℂ) ^ a) ((b : ℂ) * x) *
          qEulerPowerSum n i r ((q : ℂ) ^ b) a := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hq_pos] using hq_lt
  have harg : (q : ℂ).arg = 0 := Complex.arg_ofReal_of_nonneg hq_pos.le
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  refine qEulerPoly_symm_lhs_eq ha hb n r hq_norm ?_ ?_ x
  · rw [harg, neg_lt_zero]; exact div_pos Real.pi_pos ha_pos
  · rw [harg]; exact (div_pos Real.pi_pos ha_pos).le

/-- Normalized alternating $q$-power sum expansion (right side) on the complex sector
$-\pi / b < \arg(q) \le \pi / b$ with $\lVert q \rVert < 1$, for all $n, r \in \mathbb{N}$,
$a, b > 0$, and $x \in \mathbb{C}$. -/
theorem qEulerPoly_symm_rhs_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (n r : ℕ) {q : ℂ}
    (hq : ‖q‖ < 1) (harg_lo : -(Real.pi / b) < q.arg)
    (harg_hi : q.arg ≤ Real.pi / b) (x : ℂ) :
    (QCalculus.qNumber (q ^ a) 2) ^ r * (QCalculus.qNumber q (b : ℂ)) ^ n *
        ∑ j : Fin r → Fin b, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * q ^ (a * ∑ l, (j l : ℕ)) *
          qEulerPoly n r (q ^ b) ((a : ℂ) * x + (a : ℂ) / b * (∑ l, (j l : ℕ) : ℕ)) =
      (QCalculus.qNumber (q ^ a) 2) ^ r * ∑ i ∈ Finset.range (n + 1),
        (Nat.choose n i : ℂ) * (QCalculus.qNumber q (b : ℂ)) ^ (n - i) *
          (QCalculus.qNumber q (a : ℂ)) ^ i *
          qEulerPoly (n - i) r (q ^ b) ((a : ℂ) * x) * qEulerPowerSum n i r (q ^ a) b :=
  qEulerPoly_symm_lhs_eq hb ha n r hq harg_lo harg_hi x

/-- Real specialization of `qEulerPoly_symm_rhs_eq` for $q \in (0, 1)$. -/
theorem qEulerPoly_symm_rhs_eq_ofReal {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (n r : ℕ) {q : ℝ}
    (hq_pos : 0 < q) (hq_lt : q < 1) (x : ℂ) :
    (QCalculus.qNumber ((q : ℂ) ^ a) 2) ^ r * (QCalculus.qNumber (q : ℂ) (b : ℂ)) ^ n *
        ∑ j : Fin r → Fin b, (-1 : ℂ) ^ (∑ l, (j l : ℕ)) * (q : ℂ) ^ (a * ∑ l, (j l : ℕ)) *
          qEulerPoly n r ((q : ℂ) ^ b) ((a : ℂ) * x + (a : ℂ) / b * (∑ l, (j l : ℕ) : ℕ)) =
      (QCalculus.qNumber ((q : ℂ) ^ a) 2) ^ r * ∑ i ∈ Finset.range (n + 1),
        (Nat.choose n i : ℂ) * (QCalculus.qNumber (q : ℂ) (b : ℂ)) ^ (n - i) *
          (QCalculus.qNumber (q : ℂ) (a : ℂ)) ^ i *
          qEulerPoly (n - i) r ((q : ℂ) ^ b) ((a : ℂ) * x) *
          qEulerPowerSum n i r ((q : ℂ) ^ a) b :=
  qEulerPoly_symm_lhs_eq_ofReal hb ha n r hq_pos hq_lt x

/-- Binomial-power-sum symmetry identity for higher-order $q$-Euler polynomials (with
consistent base $q^b$ on LHS and $q^a$ on RHS) on the complex sector
$-\pi / \max(a, b) < \arg(q) \le \pi / \max(a, b)$ with $\lVert q \rVert < 1$, for all
$n, r \in \mathbb{N}$ and $x \in \mathbb{C}$. -/
theorem qEulerPoly_symm_powerSum {a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) (n r : ℕ)
    {q : ℂ} (hq : ‖q‖ < 1) (harg_lo : -(Real.pi / max a b) < q.arg)
    (harg_hi : q.arg ≤ Real.pi / max a b) (x : ℂ) :
    (QCalculus.qNumber (q ^ b) 2) ^ r * ∑ i ∈ Finset.range (n + 1),
        (Nat.choose n i : ℂ) * (QCalculus.qNumber q (a : ℂ)) ^ (n - i) *
          (QCalculus.qNumber q (b : ℂ)) ^ i *
          qEulerPoly (n - i) r (q ^ a) ((b : ℂ) * x) * qEulerPowerSum n i r (q ^ b) a =
      (QCalculus.qNumber (q ^ a) 2) ^ r * ∑ i ∈ Finset.range (n + 1),
        (Nat.choose n i : ℂ) * (QCalculus.qNumber q (b : ℂ)) ^ (n - i) *
          (QCalculus.qNumber q (a : ℂ)) ^ i *
          qEulerPoly (n - i) r (q ^ b) ((a : ℂ) * x) * qEulerPowerSum n i r (q ^ a) b := by
  have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h ↦ by simp [h] at ha
  have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hb
  obtain ⟨⟨harg_a_lo, harg_a_hi⟩, ⟨harg_b_lo, harg_b_hi⟩⟩ :=
    arg_q_div_lt_of_max_lt' ha_pos hb_pos harg_lo harg_hi
  rw [← qEulerPoly_symm_lhs_eq ha_pos hb_pos n r hq harg_a_lo harg_a_hi x,
    ← qEulerPoly_symm_rhs_eq ha_pos hb_pos n r hq harg_b_lo harg_b_hi x]
  exact qEulerPoly_symm ha hb n r hq harg_lo harg_hi x

/-- Real specialization of the binomial-power-sum symmetry identity for odd $a, b \in \mathbb{N}$,
$q \in (0, 1)$, and all $n, r \in \mathbb{N}$, $x \in \mathbb{C}$. -/
theorem qEulerPoly_symm_powerSum_ofReal {a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) (n r : ℕ)
    {q : ℝ} (hq_pos : 0 < q) (hq_lt : q < 1) (x : ℂ) :
    (QCalculus.qNumber ((q : ℂ) ^ b) 2) ^ r * ∑ i ∈ Finset.range (n + 1),
        (Nat.choose n i : ℂ) * (QCalculus.qNumber (q : ℂ) (a : ℂ)) ^ (n - i) *
          (QCalculus.qNumber (q : ℂ) (b : ℂ)) ^ i *
          qEulerPoly (n - i) r ((q : ℂ) ^ a) ((b : ℂ) * x) *
          qEulerPowerSum n i r ((q : ℂ) ^ b) a =
      (QCalculus.qNumber ((q : ℂ) ^ a) 2) ^ r * ∑ i ∈ Finset.range (n + 1),
        (Nat.choose n i : ℂ) * (QCalculus.qNumber (q : ℂ) (b : ℂ)) ^ (n - i) *
          (QCalculus.qNumber (q : ℂ) (a : ℂ)) ^ i *
          qEulerPoly (n - i) r ((q : ℂ) ^ b) ((a : ℂ) * x) *
          qEulerPowerSum n i r ((q : ℂ) ^ a) b := by
  have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h ↦ by simp [h] at ha
  have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hb
  rw [← qEulerPoly_symm_lhs_eq_ofReal ha_pos hb_pos n r hq_pos hq_lt x,
    ← qEulerPoly_symm_rhs_eq_ofReal ha_pos hb_pos n r hq_pos hq_lt x]
  exact qEulerPoly_symm_ofReal ha hb n r hq_pos hq_lt x

end TheoremThree

end Papers.arxiv_1312_6977
