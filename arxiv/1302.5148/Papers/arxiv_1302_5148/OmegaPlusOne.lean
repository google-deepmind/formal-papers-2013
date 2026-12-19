module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Morrison, "An obstruction to
   subfactor principal graphs from the graph planar algebra embedding theorem", arXiv:1302.5148
   (v2), https://arxiv.org/abs/1302.5148. Original paper copyright (c) 2013 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1302_5148.Preliminaries

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_1302_5148.LopsidedReductions

/-!
# Section 3 of arXiv:1302.5148v2: The Case `ω = +1`

This module formalizes Section 3 of arXiv:1302.5148v2, proving Lemmas 3.1, 3.2, 3.3, 3.4, and
3.5, and concluding that no lowest-weight rotational eigenvector with `ω = +1` and
`r = ([5] + 1) / ([5] - 1)` can exist for `q > 1`.

## A sign in Lemma 3.2

In Lemma 3.2 (`lem:stage21`), v2 prints the first of the two possible values of
`S_{2323P, 23P3P}` without a leading minus sign. The two roots of the quadratic are
`-q (q^8 + q^6 + q^2 + 1) / (√2 √(q^4 + 1) (q^4 + q^2 + 1)^2)` and
`q √(q^4 + 1) / (√2 (q^4 + q^2 + 1))`, and it is the negative first root that leads to the
equation displayed in Lemma 3.3. `lemma11_omega_pos_one` is stated with the minus sign.

## Main results

* `lemma10_kappa_neg_r_eq`, `lemma10_root_of_unity`, `lemma10_kappa_ne_neg_r`: Lemma 3.1.
* `lemma11_omega_pos_one`, `lemma11_case1_ne_printed`: Lemma 3.2 (`lem:stage21`).
* `lemma12_case1_eq`, `lemma12_case1_impossible`: Lemma 3.3.
* `lemma13_case2_S_23P3P`: Lemma 3.4.
* `lemma14_case2_eq`, `lemma14_case2_impossible`: Lemma 3.5.
* `omega_pos_one_impossible`: full Section 3 impossibility theorem.
-/

public section

namespace Papers.arxiv_1302_5148

section DimsOmegaPosOne

variable {V : Type*} {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]

private lemma q4_sub_q2_add_one_pos (q : ℝ) : 0 < q ^ 4 - q ^ 2 + 1 := by
  nlinarith [sq_nonneg (q ^ 2 - 1 / 2)]

/-- Monomial-denominator expressions for all 8 initial vertex dimensions and `r` when
`r = ([5] + 1) / ([5] - 1)` (the `ω = +1` case from Lemma 1.2). -/
private lemma dims_r_omega_pos_one (B : BeginsLikeGamma G) {q r : ℝ} (hq : 1 < q)
    (E : PositiveEigenvector G (q + q⁻¹)) (hdim0 : E.dim B.v0 = 1)
    (hr : E.dim B.vP = r * E.dim B.vQ)
    (hr_eq : r = (qFive q + 1) / (qFive q - 1)) :
    E.dim B.v0 = 1 ∧
    E.dim B.v1 = (q ^ 2 + 1) / q ∧
    E.dim B.v2 = (q ^ 4 + q ^ 2 + 1) / q ^ 2 ∧
    E.dim B.v3 = (q ^ 6 + q ^ 4 + q ^ 2 + 1) / q ^ 3 ∧
    E.dim B.vP = (q ^ 4 + 1) * (q ^ 4 + q ^ 2 + 1) / (2 * q ^ 4) ∧
    E.dim B.vQ = (q ^ 2 + 1) ^ 2 * (q ^ 4 - q ^ 2 + 1) / (2 * q ^ 4) ∧
    E.dim B.vP' = (q ^ 10 + q ^ 6 + q ^ 4 + 1) / (2 * q ^ 5) ∧
    E.dim B.vQ' = (q ^ 10 - q ^ 6 - q ^ 4 + 1) / (2 * q ^ 5) ∧
    r = (q ^ 4 + 1) * (q ^ 4 + q ^ 2 + 1) / ((q ^ 2 + 1) ^ 2 * (q ^ 4 - q ^ 2 + 1)) := by
  have hq0 : q ≠ 0 := by linarith
  have hqpos : 0 < q := by linarith
  have h1 := lemma1_dimensions B hq0 E hdim0 hr
  rcases h1 with ⟨hd0, hd1, hd2, hd3, _, _, _, _⟩
  have h2 := lemma2_omega_pos_one B hq E hdim0 (by rwa [← hr_eq])
  rcases h2 with ⟨hr_raw, hdP, hdQ, hdP', hdQ'⟩
  have hr_rat : r = (q ^ 4 + 1) * (q ^ 4 + q ^ 2 + 1) /
      ((q ^ 2 + 1) ^ 2 * (q ^ 4 - q ^ 2 + 1)) := by
    rw [hr_eq, hr_raw]
    set d4 : ℝ := q ^ 4 - q ^ 2 + 1
    have hd4 : d4 ≠ 0 := ne_of_gt (q4_sub_q2_add_one_pos q)
    field_simp
    dsimp only [d4]
    ring
  refine ⟨hd0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hr_rat⟩
  · rw [hd1]; field_simp [hq0]
  · rw [hd2]
    simp only [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]
    field_simp [hq0]
  · rw [hd3]
    simp only [zpow_neg, show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast]
    field_simp [hq0]
  · rw [hdP]
    simp only [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, show (4 : ℤ) = (4 : ℕ) from rfl,
      zpow_natCast]
    field_simp [hq0]; ring
  · rw [hdQ]
    simp only [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, show (4 : ℤ) = (4 : ℕ) from rfl,
      zpow_natCast]
    field_simp [hq0]; ring
  · rw [hdP']
    simp only [zpow_neg, show (5 : ℤ) = (5 : ℕ) from rfl, zpow_natCast]
    field_simp [hq0]
  · rw [hdQ']
    simp only [zpow_neg, show (5 : ℤ) = (5 : ℕ) from rfl, zpow_natCast]
    field_simp [hq0]

/-- Explicit closed form for `√(dim(2) * dim(P))` in the `ω = +1` case. -/
private lemma sqrt_dim2_dimP_omega_pos_one (B : BeginsLikeGamma G) {q r : ℝ} (hq : 1 < q)
    (E : PositiveEigenvector G (q + q⁻¹)) (hdim0 : E.dim B.v0 = 1)
    (hr : E.dim B.vP = r * E.dim B.vQ)
    (hr_eq : r = (qFive q + 1) / (qFive q - 1)) :
    Real.sqrt (E.dim B.v2 * E.dim B.vP) =
      (q ^ 4 + q ^ 2 + 1) * Real.sqrt (q ^ 4 + 1) / (Real.sqrt 2 * q ^ 3) := by
  rcases dims_r_omega_pos_one B hq E hdim0 hr hr_eq with ⟨_, _, hd2, _, hdP, _, _, _, _⟩
  have hqpos : 0 < q := by linarith
  have hprod : E.dim B.v2 * E.dim B.vP =
      ((q ^ 4 + q ^ 2 + 1) / q ^ 3) ^ 2 * ((q ^ 4 + 1) / 2) := by
    rw [hd2, hdP]; field_simp [ne_of_gt hqpos]
  rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
    Real.sqrt_div (by positivity)]
  field_simp [ne_of_gt hqpos, ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]

end DimsOmegaPosOne

section Lemma10

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]

/-- **Lemma 3.1 (equation)** of arXiv:1302.5148v2:
if `ω = +1`, `r = ([5] + 1) / ([5] - 1)`, and `κ = -r`, the `(0123Q, 0123Q)` component of
Eq. (0.1) yields the exact rational expression equal to `0`. -/
theorem lemma10_kappa_neg_r_eq (B : BeginsLikeGamma G) {q r : ℝ} (hq : 1 < q)
    (E : PositiveEigenvector G (q + q⁻¹)) (hdim0 : E.dim B.v0 = 1)
    (hr : E.dim B.vP = r * E.dim B.vQ)
    (hr_eq : r = (qFive q + 1) / (qFive q - 1)) {S : GPA4 G}
    (hrot : S.IsRotationalEigenvector E.dim 1) (hlw : S.IsLowestWeight E.dim)
    (hκ : S (Loop8.ofPath4 B.p0123P B.p0123P) = -(r : ℂ))
    (hS2_0Q : SatisfiesS2Block E r S B.v0 B.vQ) :
    8 * q ^ 4 * (q ^ 8 + q ^ 6 + q ^ 4 + q ^ 2 + 1) ^ 2 *
        (q ^ 8 + q ^ 6 + 2 * q ^ 4 + q ^ 2 + 1) /
      ((q ^ 2 + 1) ^ 8 * (q ^ 4 - q ^ 2 + 1) ^ 4) = 0 := by
  have hω : ((1 : ℂ) ^ 2) = 1 := by norm_num
  rcases dims_r_omega_pos_one B hq E hdim0 hr hr_eq with
    ⟨hd0, hd1, hd2, hd3, hdP, hdQ, _, _, hr_rat⟩
  have hq0 : q ≠ 0 := by linarith
  have hqpos : 0 < q := by linarith
  have h0Q := eq_0123Q_0123Q B hq E hω hrot hlw hS2_0Q
  dsimp only at h0Q
  let D : ℝ := E.dim B.v0 * E.dim B.vQ * E.dim B.v1 * E.dim B.v2 * E.dim B.v3
  have hu0 : S.toLopsided E.dim (Loop8.ofPath4 B.p0123P B.p0123P) =
      ((-r ^ 2 * D : ℝ) : ℂ) := by
    rw [u0_eq B E S, hκ, hr]
    dsimp only [D]
    push_cast; ring
  rw [hu0] at h0Q
  have hreal : (-r ^ 2 * D) ^ 2 / D = (1 - r) * -(-r ^ 2 * D) + r * D := by
    apply Complex.ofReal_injective
    dsimp only [D] at h0Q ⊢
    push_cast at h0Q ⊢
    exact h0Q
  have hDpos : 0 < D := by
    have := E.pos B.v0; have := E.pos B.vQ; have := E.pos B.v1; have := E.pos B.v2
    have := E.pos B.v3; dsimp only [D]; positivity
  have hpoly : r ^ 4 - (1 - r) * r ^ 2 - r = 0 := by
    have hDne : D ≠ 0 := ne_of_gt hDpos
    have hdiv := congrArg (fun x ↦ (x - ((1 - r) * -(-r ^ 2 * D) + r * D)) / D) hreal
    rw [sub_self, zero_div] at hdiv
    rw [← hdiv]
    field_simp [hDne]; ring
  rw [← hpoly, hr_rat]
  set d4 : ℝ := q ^ 4 - q ^ 2 + 1
  have hd4 : d4 ≠ 0 := ne_of_gt (q4_sub_q2_add_one_pos q)
  field_simp
  dsimp only [d4]
  ring

/-- **Lemma 3.1 (root-of-unity remark)**: over `ℂ`, the numerator of Lemma 3.1 vanishes for `z ≠ 0`
only when `z` is a root of unity (specifically `z^120 = 1`). -/
theorem lemma10_root_of_unity {z : ℂ} (hz : z ≠ 0)
    (h : 8 * z ^ 4 * (z ^ 8 + z ^ 6 + z ^ 4 + z ^ 2 + 1) ^ 2 *
      (z ^ 8 + z ^ 6 + 2 * z ^ 4 + z ^ 2 + 1) = 0) :
    z ^ 120 = 1 := by
  have h8z : (8 : ℂ) * z ^ 4 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 4 hz)
  have hsplit : (z ^ 8 + z ^ 6 + z ^ 4 + z ^ 2 + 1) ^ 2 *
      ((z ^ 4 + 1) * (z ^ 4 + z ^ 2 + 1)) = 0 := by
    have hfac : 8 * z ^ 4 * ((z ^ 8 + z ^ 6 + z ^ 4 + z ^ 2 + 1) ^ 2 *
        ((z ^ 4 + 1) * (z ^ 4 + z ^ 2 + 1))) = 0 := by
      linear_combination h
    exact (mul_eq_zero.mp hfac).resolve_left h8z
  rcases mul_eq_zero.mp hsplit with h1 | h2
  · have h10 : z ^ 10 = 1 := by
      have h0 : z ^ 8 + z ^ 6 + z ^ 4 + z ^ 2 + 1 = 0 := eq_zero_of_pow_eq_zero h1
      have : z ^ 10 - 1 = (z ^ 2 - 1) * (z ^ 8 + z ^ 6 + z ^ 4 + z ^ 2 + 1) := by ring
      rw [h0, mul_zero] at this
      exact sub_eq_zero.mp this
    rw [show (120 : ℕ) = 10 * 12 by norm_num, pow_mul, h10, one_pow]
  · rcases mul_eq_zero.mp h2 with h4 | h6
    · have h8 : z ^ 8 = 1 := by
        have : z ^ 8 - 1 = (z ^ 4 - 1) * (z ^ 4 + 1) := by ring
        rw [h4, mul_zero] at this
        exact sub_eq_zero.mp this
      rw [show (120 : ℕ) = 8 * 15 by norm_num, pow_mul, h8, one_pow]
    · have h6' : z ^ 6 = 1 := by
        have : z ^ 6 - 1 = (z ^ 2 - 1) * (z ^ 4 + z ^ 2 + 1) := by ring
        rw [h6, mul_zero] at this
        exact sub_eq_zero.mp this
      rw [show (120 : ℕ) = 6 * 20 by norm_num, pow_mul, h6', one_pow]

/-- **Lemma 3.1 (conclusion)** of arXiv:1302.5148v2:
when `ω = +1`, `r = ([5] + 1) / ([5] - 1)`, and `q > 1`, we cannot have
`S_{0123P, 0123P} = -r`. -/
theorem lemma10_kappa_ne_neg_r (B : BeginsLikeGamma G) {q r : ℝ} (hq : 1 < q)
    (E : PositiveEigenvector G (q + q⁻¹)) (hdim0 : E.dim B.v0 = 1)
    (hr : E.dim B.vP = r * E.dim B.vQ)
    (hr_eq : r = (qFive q + 1) / (qFive q - 1)) {S : GPA4 G}
    (hrot : S.IsRotationalEigenvector E.dim 1) (hlw : S.IsLowestWeight E.dim)
    (hS2_0Q : SatisfiesS2Block E r S B.v0 B.vQ) :
    S (Loop8.ofPath4 B.p0123P B.p0123P) ≠ -(r : ℂ) := by
  intro hκ
  have heq := lemma10_kappa_neg_r_eq B hq E hdim0 hr hr_eq hrot hlw hκ hS2_0Q
  have hqpos : 0 < q := by linarith
  have hpos_den : 0 < (q ^ 2 + 1) ^ 8 * (q ^ 4 - q ^ 2 + 1) ^ 4 := by
    have := q4_sub_q2_add_one_pos q
    positivity
  have hpos_num : 0 < 8 * q ^ 4 * (q ^ 8 + q ^ 6 + q ^ 4 + q ^ 2 + 1) ^ 2 *
      (q ^ 8 + q ^ 6 + 2 * q ^ 4 + q ^ 2 + 1) := by positivity
  have hpos : 0 < 8 * q ^ 4 * (q ^ 8 + q ^ 6 + q ^ 4 + q ^ 2 + 1) ^ 2 *
      (q ^ 8 + q ^ 6 + 2 * q ^ 4 + q ^ 2 + 1) /
      ((q ^ 2 + 1) ^ 8 * (q ^ 4 - q ^ 2 + 1) ^ 4) := div_pos hpos_num hpos_den
  linarith

end Lemma10

section Lemma11

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]

/-- First part of Lemma 3.2: the `(23232, 23P32)` block forces `S_{23P32, 23P32} = 0`. -/
private lemma lemma11_S_23P32_eq_zero (B : BeginsLikeGamma G) {q r : ℝ} (hq : 1 < q)
    (E : PositiveEigenvector G (q + q⁻¹)) (hdim0 : E.dim B.v0 = 1)
    (hr : E.dim B.vP = r * E.dim B.vQ)
    (hr_eq : r = (qFive q + 1) / (qFive q - 1)) {S : GPA4 G}
    (hrot : S.IsRotationalEigenvector E.dim 1) (hlw : S.IsLowestWeight E.dim)
    (hκ : S (Loop8.ofPath4 B.p0123P B.p0123P) = 1)
    (hS2_22 : SatisfiesS2Block E r S B.v2 B.v2) :
    S (Loop8.ofPath4 B.p23P32 B.p23P32) = 0 := by
  have hω : ((1 : ℂ) ^ 2) = 1 := by norm_num
  rcases dims_r_omega_pos_one B hq E hdim0 hr hr_eq with
    ⟨hd0, hd1, hd2, hd3, hdP, hdQ, _, _, hr_rat⟩
  have hqpos : 0 < q := by linarith
  let u0R : ℝ := E.dim B.v0 * E.dim B.vP * E.dim B.v1 * E.dim B.v2 * E.dim B.v3
  have hu0 : S.toLopsided E.dim (Loop8.ofPath4 B.p0123P B.p0123P) = (u0R : ℂ) := by
    rw [u0_eq B E S, hκ, mul_one]
  have h22 := eq_23232_23P32 B hq E hdim0 hω hrot hlw hS2_22
  dsimp only at h22
  set u1 : ℂ := S.toLopsided E.dim (Loop8.ofPath4 B.p23P32 B.p23P32)
  rw [hu0] at h22
  let C1 : ℝ := u0R / (E.dim B.v2 ^ 2 * E.dim B.v3 ^ 2 * E.dim B.vP) +
    u0R / (E.dim B.v2 ^ 2 * E.dim B.v3 ^ 2 * E.dim B.vQ)
  let D1 : ℝ := u0R ^ 2 / (E.dim B.v2 ^ 2 * E.dim B.v3 ^ 2 * E.dim B.vQ)
  let R1 : ℝ := (1 - r) * (-u0R) +
    r * (-E.dim B.v2 ^ 2 * E.dim B.v3 ^ 2 * E.dim B.vP *
      q ^ 8 / ((1 + q ^ 4) ^ 2 * (1 + q ^ 2 + q ^ 4) ^ 2))
  have hlin : -(C1 : ℂ) * u1 + (D1 : ℂ) = (R1 : ℂ) := by
    dsimp only [C1, D1, R1]
    push_cast at h22 ⊢
    linear_combination h22
  have hD1R1 : D1 = R1 := by
    dsimp only [D1, R1, u0R]
    rw [hd0, hd1, hd2, hd3, hdP, hdQ, hr_rat]
    set d4 : ℝ := q ^ 4 - q ^ 2 + 1
    have hd4 : d4 ≠ 0 := ne_of_gt (q4_sub_q2_add_one_pos q)
    field_simp
    dsimp only [d4]
    ring
  have hu1_zero : u1 = 0 := by
    have hC1pos : 0 < C1 := by
      have := E.pos B.v0; have := E.pos B.v1; have := E.pos B.v2; have := E.pos B.v3
      have := E.pos B.vP; have := E.pos B.vQ; dsimp only [C1, u0R]; positivity
    have hprod : (C1 : ℂ) * u1 = 0 := by
      have hDR := congrArg (fun x : ℝ ↦ (x : ℂ)) hD1R1
      linear_combination hDR - hlin
    exact (mul_eq_zero.mp hprod).resolve_left
      (Complex.ofReal_ne_zero.mpr (ne_of_gt hC1pos))
  have hu1' := u1_eq B E S
  -- Fold the abbreviation `u1`.
  change u1 = _ * S (Loop8.ofPath4 B.p23P32 B.p23P32) at hu1'
  rw [hu1_zero] at hu1'
  have hW1 : ((E.dim B.v2 ^ 2 * E.dim B.v3 ^ 2 * E.dim B.vP : ℝ) : ℂ) ≠ 0 := by
    have := E.pos B.v2; have := E.pos B.v3; have := E.pos B.vP
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  exact (mul_eq_zero.mp hu1'.symm).resolve_left hW1

/-- Lopsided quadratic for Lemma 3.2: the `(2323P, 2323P)` block forces the lopsided coordinate
`u2 = U(2323P, 23P3P)` to equal one of two exact real values. -/
private lemma lemma11_u2_roots (B : BeginsLikeGamma G) {q r : ℝ} (hq : 1 < q)
    (E : PositiveEigenvector G (q + q⁻¹)) (hdim0 : E.dim B.v0 = 1)
    (hr : E.dim B.vP = r * E.dim B.vQ)
    (hr_eq : r = (qFive q + 1) / (qFive q - 1)) {S : GPA4 G}
    (hrot : S.IsRotationalEigenvector E.dim 1) (hlw : S.IsLowestWeight E.dim)
    (hκ : S (Loop8.ofPath4 B.p0123P B.p0123P) = 1)
    (hS2_2P : SatisfiesS2Block E r S B.v2 B.vP) :
    S.toLopsided E.dim (Loop8.ofPath4 B.p2323P B.p23P3P) =
      ((E.dim B.v2 * E.dim B.vP * E.dim B.v3 ^ 2 *
        (-(q ^ 8 + q ^ 6 + q ^ 2 + 1) / (2 * q ^ 2 * (q ^ 4 + q ^ 2 + 1))) : ℝ) : ℂ) ∨
    S.toLopsided E.dim (Loop8.ofPath4 B.p2323P B.p23P3P) =
      ((E.dim B.vP ^ 2 * E.dim B.v3 ^ 2 : ℝ) : ℂ) := by
  have hω : ((1 : ℂ) ^ 2) = 1 := by norm_num
  rcases dims_r_omega_pos_one B hq E hdim0 hr hr_eq with
    ⟨hd0, hd1, hd2, hd3, hdP, hdQ, hdP', _, hr_rat⟩
  have hqpos : 0 < q := by linarith
  let u0R : ℝ := E.dim B.v0 * E.dim B.vP * E.dim B.v1 * E.dim B.v2 * E.dim B.v3
  have hu0 : S.toLopsided E.dim (Loop8.ofPath4 B.p0123P B.p0123P) = (u0R : ℂ) := by
    rw [u0_eq B E S, hκ, mul_one]
  have h2P := eq_2323P_2323P B hq E hdim0 hω hrot hlw hS2_2P
  dsimp only at h2P
  set u2 : ℂ := S.toLopsided E.dim (Loop8.ofPath4 B.p2323P B.p23P3P)
  rw [hu0] at h2P
  let A : ℝ := 1 / (E.dim B.v2 * E.dim B.vP ^ 2 * E.dim B.v3 ^ 2) +
    1 / (E.dim B.v2 * E.dim B.vP * E.dim B.vQ * E.dim B.v3 ^ 2) +
    1 / (E.dim B.v2 * E.dim B.vP ^ 2 * E.dim B.v3 * E.dim B.vP')
  let B' : ℝ := -2 * u0R / (E.dim B.v2 * E.dim B.vP * E.dim B.vQ * E.dim B.v3 ^ 2)
  let C' : ℝ := u0R ^ 2 / (E.dim B.v2 * E.dim B.vP * E.dim B.v1 * E.dim B.v2 * E.dim B.v3) +
    u0R ^ 2 / (E.dim B.v2 ^ 2 * E.dim B.vP * E.dim B.v3 ^ 2) +
    u0R ^ 2 / (E.dim B.v2 * E.dim B.vP * E.dim B.vQ * E.dim B.v3 ^ 2)
  let R' : ℝ := (1 - r) * (-u0R) + r * (E.dim B.v2 ^ 2 * E.dim B.vP * E.dim B.v3 ^ 2 *
    ((q ^ 2 - 1 + q ^ (-2 : ℤ)) / (q ^ 4 + 2 + q ^ (-4 : ℤ))))
  have hquad : (A : ℂ) * u2 ^ 2 + (B' : ℂ) * u2 + (C' : ℂ) = (R' : ℂ) := by
    dsimp only [A, B', C', R']
    push_cast at h2P ⊢
    linear_combination h2P
  let u2_1 : ℝ := E.dim B.v2 * E.dim B.vP * E.dim B.v3 ^ 2 *
    (-(q ^ 8 + q ^ 6 + q ^ 2 + 1) / (2 * q ^ 2 * (q ^ 4 + q ^ 2 + 1)))
  let u2_2 : ℝ := E.dim B.vP ^ 2 * E.dim B.v3 ^ 2
  have hvieta1 : A * (u2_1 + u2_2) = -B' := by
    dsimp only [A, B', u2_1, u2_2, u0R]
    rw [hd0, hd1, hd2, hd3, hdP, hdQ, hdP']
    set d4 : ℝ := q ^ 4 - q ^ 2 + 1
    have hd4 : d4 ≠ 0 := ne_of_gt (q4_sub_q2_add_one_pos q)
    field_simp
    dsimp only [d4]
    ring
  have hvieta2 : A * (u2_1 * u2_2) = C' - R' := by
    dsimp only [A, C', R', u2_1, u2_2, u0R]
    rw [hd0, hd1, hd2, hd3, hdP, hdQ, hdP', hr_rat]
    simp only [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, show (4 : ℤ) = (4 : ℕ) from rfl,
      zpow_natCast]
    set d4 : ℝ := q ^ 4 - q ^ 2 + 1
    have hd4 : d4 ≠ 0 := ne_of_gt (q4_sub_q2_add_one_pos q)
    field_simp
    dsimp only [d4]
    ring
  have hfac : (A : ℂ) * ((u2 - (u2_1 : ℂ)) * (u2 - (u2_2 : ℂ))) = 0 := by
    have hv1 := congrArg (fun x : ℝ ↦ (x : ℂ)) hvieta1
    have hv2 := congrArg (fun x : ℝ ↦ (x : ℂ)) hvieta2
    push_cast at hv1 hv2
    linear_combination hquad - u2 * hv1 + hv2
  have hApos : 0 < A := by
    have := E.pos B.v2; have := E.pos B.vP; have := E.pos B.vQ; have := E.pos B.v3
    have := E.pos B.vP'; dsimp only [A]; positivity
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
      (Complex.ofReal_ne_zero.mpr (ne_of_gt hApos))) with h1 | h2
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (sub_eq_zero.mp h2)

/-- Second part of Lemma 3.2: convert the two lopsided roots for `u2` back to `S_{2323P, 23P3P}`. -/
private lemma lemma11_S_2323P_23P3P_cases (B : BeginsLikeGamma G) {q r : ℝ} (hq : 1 < q)
    (E : PositiveEigenvector G (q + q⁻¹)) (hdim0 : E.dim B.v0 = 1)
    (hr : E.dim B.vP = r * E.dim B.vQ)
    (hr_eq : r = (qFive q + 1) / (qFive q - 1)) {S : GPA4 G}
    (hrot : S.IsRotationalEigenvector E.dim 1) (hlw : S.IsLowestWeight E.dim)
    (hκ : S (Loop8.ofPath4 B.p0123P B.p0123P) = 1)
    (hS2_2P : SatisfiesS2Block E r S B.v2 B.vP) :
    S (Loop8.ofPath4 B.p2323P B.p23P3P) =
      ((-q * (q ^ 8 + q ^ 6 + q ^ 2 + 1) /
        (Real.sqrt 2 * Real.sqrt (q ^ 4 + 1) * (q ^ 4 + q ^ 2 + 1) ^ 2) : ℝ) : ℂ) ∨
    S (Loop8.ofPath4 B.p2323P B.p23P3P) =
      ((q * Real.sqrt (q ^ 4 + 1) /
        (Real.sqrt 2 * (q ^ 4 + q ^ 2 + 1)) : ℝ) : ℂ) := by
  rcases dims_r_omega_pos_one B hq E hdim0 hr hr_eq with ⟨_, _, hd2, _, hdP, _, _, _, _⟩
  have hq0 : q ≠ 0 := by linarith
  have hqpos : 0 < q := by linarith
  have hsq2P := sqrt_dim2_dimP_omega_pos_one B hq E hdim0 hr hr_eq
  have hu2' := u2_eq B E S
  have hW2C : ((E.dim B.v2 * E.dim B.vP * E.dim B.v3 ^ 2 *
      Real.sqrt (E.dim B.v2 * E.dim B.vP) : ℝ) : ℂ) ≠ 0 := by
    have := E.pos B.v2; have := E.pos B.vP; have := E.pos B.v3
    have := Real.sqrt_pos.mpr (mul_pos (E.pos B.v2) (E.pos B.vP))
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hs2ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsq4ne : Real.sqrt (q ^ 4 + 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hq421 : q ^ 4 + q ^ 2 + 1 ≠ 0 := by positivity
  rcases lemma11_u2_roots B hq E hdim0 hr hr_eq hrot hlw hκ hS2_2P with hu | hu
  · left
    apply mul_left_cancel₀ hW2C
    rw [← hu2', hu, ← Complex.ofReal_mul]
    congr 1
    rw [hsq2P]
    field_simp [hq0, hs2ne, hsq4ne, hq421]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · right
    apply mul_left_cancel₀ hW2C
    rw [← hu2', hu, ← Complex.ofReal_mul]
    congr 1
    rw [hsq2P, hd2, hdP]
    field_simp [hq0, hs2ne, hsq4ne, hq421]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ q ^ 4 + 1)]
    ring

/-- **Lemma 3.2** (`lem:stage21`, with a leading minus sign on the first root) of arXiv:1302.5148v2:
when `ω = +1`, `r = ([5] + 1) / ([5] - 1)`, and `S_{0123P, 0123P} = 1`, the `(23232, 23P32)` and
`(2323P, 2323P)` components of Eq. (0.1) give `S_{23P32, 23P32} = 0` and two exact real roots for
`S_{2323P, 23P3P}`. -/
theorem lemma11_omega_pos_one (B : BeginsLikeGamma G) {q r : ℝ} (hq : 1 < q)
    (E : PositiveEigenvector G (q + q⁻¹)) (hdim0 : E.dim B.v0 = 1)
    (hr : E.dim B.vP = r * E.dim B.vQ)
    (hr_eq : r = (qFive q + 1) / (qFive q - 1)) {S : GPA4 G}
    (hrot : S.IsRotationalEigenvector E.dim 1) (hlw : S.IsLowestWeight E.dim)
    (hκ : S (Loop8.ofPath4 B.p0123P B.p0123P) = 1)
    (hS2_22 : SatisfiesS2Block E r S B.v2 B.v2)
    (hS2_2P : SatisfiesS2Block E r S B.v2 B.vP) :
    S (Loop8.ofPath4 B.p23P32 B.p23P32) = 0 ∧
    (S (Loop8.ofPath4 B.p2323P B.p23P3P) =
      ((-q * (q ^ 8 + q ^ 6 + q ^ 2 + 1) /
        (Real.sqrt 2 * Real.sqrt (q ^ 4 + 1) * (q ^ 4 + q ^ 2 + 1) ^ 2) : ℝ) : ℂ) ∨
     S (Loop8.ofPath4 B.p2323P B.p23P3P) =
      ((q * Real.sqrt (q ^ 4 + 1) /
        (Real.sqrt 2 * (q ^ 4 + q ^ 2 + 1)) : ℝ) : ℂ)) :=
  ⟨lemma11_S_23P32_eq_zero B hq E hdim0 hr hr_eq hrot hlw hκ hS2_22,
   lemma11_S_2323P_23P3P_cases B hq E hdim0 hr hr_eq hrot hlw hκ hS2_2P⟩

/-- For `q > 1`, the first root in `lemma11_omega_pos_one` is negative, so it differs from the
positive expression displayed in Lemma 3.2 (`lem:stage21`) of v2. -/
theorem lemma11_case1_ne_printed {q : ℝ} (hq : 1 < q) :
    -q * (q ^ 8 + q ^ 6 + q ^ 2 + 1) /
      (Real.sqrt 2 * Real.sqrt (q ^ 4 + 1) * (q ^ 4 + q ^ 2 + 1) ^ 2) ≠
    q * (q ^ 8 + q ^ 6 + q ^ 2 + 1) /
      (Real.sqrt 2 * Real.sqrt (q ^ 4 + 1) * (q ^ 4 + q ^ 2 + 1) ^ 2) := by
  have hqpos : 0 < q := by linarith
  have hpos : 0 < q * (q ^ 8 + q ^ 6 + q ^ 2 + 1) /
      (Real.sqrt 2 * Real.sqrt (q ^ 4 + 1) * (q ^ 4 + q ^ 2 + 1) ^ 2) := by
    have := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)
    have := Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < q ^ 4 + 1)
    positivity
  have hneg : -q * (q ^ 8 + q ^ 6 + q ^ 2 + 1) /
      (Real.sqrt 2 * Real.sqrt (q ^ 4 + 1) * (q ^ 4 + q ^ 2 + 1) ^ 2) =
      -(q * (q ^ 8 + q ^ 6 + q ^ 2 + 1) /
        (Real.sqrt 2 * Real.sqrt (q ^ 4 + 1) * (q ^ 4 + q ^ 2 + 1) ^ 2)) := by ring
  linarith

end Lemma11

section Lemmas121314

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]

/-- **Lemma 3.3 (equation)** of arXiv:1302.5148v2:
in Case 1 of Lemma 3.2, the `(2323Q, 2323Q)` component of Eq. (0.1) yields the exact rational
expression equal to `0`. -/
theorem lemma12_case1_eq (B : BeginsLikeGamma G) {q r : ℝ} (hq : 1 < q)
    (E : PositiveEigenvector G (q + q⁻¹)) (hdim0 : E.dim B.v0 = 1)
    (hr : E.dim B.vP = r * E.dim B.vQ)
    (hr_eq : r = (qFive q + 1) / (qFive q - 1)) {S : GPA4 G}
    (hrot : S.IsRotationalEigenvector E.dim 1) (hlw : S.IsLowestWeight E.dim)
    (hκ : S (Loop8.ofPath4 B.p0123P B.p0123P) = 1)
    (hcase1 : S (Loop8.ofPath4 B.p2323P B.p23P3P) =
      ((-q * (q ^ 8 + q ^ 6 + q ^ 2 + 1) /
        (Real.sqrt 2 * Real.sqrt (q ^ 4 + 1) * (q ^ 4 + q ^ 2 + 1) ^ 2) : ℝ) : ℂ))
    (hS2_2Q : SatisfiesS2Block E r S B.v2 B.vQ) :
    8 * q ^ 6 * (q ^ 4 - q ^ 3 + q ^ 2 - q + 1) ^ 2 *
        (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) ^ 2 /
      ((q - 1) ^ 2 * (q + 1) ^ 2 * (q ^ 2 + 1) ^ 4 * (q ^ 2 - q + 1) ^ 2 *
        (q ^ 2 + q + 1) ^ 2 * (q ^ 4 - q ^ 2 + 1) ^ 2) = 0 := by
  have hω : ((1 : ℂ) ^ 2) = 1 := by norm_num
  rcases dims_r_omega_pos_one B hq E hdim0 hr hr_eq with
    ⟨hd0, hd1, hd2, hd3, hdP, hdQ, _, hdQ', hr_rat⟩
  have hsq2P := sqrt_dim2_dimP_omega_pos_one B hq E hdim0 hr hr_eq
  have hq0 : q ≠ 0 := by linarith
  have hqpos : 0 < q := by linarith
  let u0R : ℝ := E.dim B.v0 * E.dim B.vP * E.dim B.v1 * E.dim B.v2 * E.dim B.v3
  let u2_1 : ℝ := E.dim B.v2 * E.dim B.vP * E.dim B.v3 ^ 2 *
    (-(q ^ 8 + q ^ 6 + q ^ 2 + 1) / (2 * q ^ 2 * (q ^ 4 + q ^ 2 + 1)))
  have hu0 : S.toLopsided E.dim (Loop8.ofPath4 B.p0123P B.p0123P) = (u0R : ℂ) := by
    rw [u0_eq B E S, hκ, mul_one]
  have hu2 : S.toLopsided E.dim (Loop8.ofPath4 B.p2323P B.p23P3P) = (u2_1 : ℂ) := by
    rw [u2_eq B E S, hcase1, ← Complex.ofReal_mul]
    congr 1
    dsimp only [u2_1]
    rw [hsq2P]
    have hs2ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hsq4ne : Real.sqrt (q ^ 4 + 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    have hq421 : q ^ 4 + q ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hq0, hs2ne, hsq4ne, hq421]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h2Q := eq_2323Q_2323Q B hq E hdim0 hω hrot hlw hS2_2Q
  dsimp only at h2Q
  rw [hu0, hu2] at h2Q
  have hreal :
      u0R ^ 2 / (E.dim B.v2 * E.dim B.vQ * E.dim B.v1 * E.dim B.v2 * E.dim B.v3) +
        u0R ^ 2 / (E.dim B.v2 ^ 2 * E.dim B.vQ * E.dim B.v3 ^ 2) +
        (u0R - u2_1) ^ 2 / (E.dim B.v2 * E.dim B.vQ * E.dim B.vP * E.dim B.v3 ^ 2) +
        (-2 * u0R + u2_1) ^ 2 / (E.dim B.v2 * E.dim B.vQ ^ 2 * E.dim B.v3 ^ 2) +
        (2 * u0R - u2_1) ^ 2 / (E.dim B.v2 * E.dim B.vQ ^ 2 * E.dim B.v3 * E.dim B.vQ') =
      (1 - r) * u0R + r * (E.dim B.v2 ^ 2 * E.dim B.vQ * E.dim B.v3 ^ 2 *
        ((q ^ 2 - 1 + q ^ (-2 : ℤ)) / (q ^ 4 + 2 + q ^ (-4 : ℤ)))) := by
    apply Complex.ofReal_injective
    push_cast at h2Q ⊢
    linear_combination h2Q
  -- Divide out the common scale factor d2^2 * dQ * d3^2
  have hscale :
      (u0R ^ 2 / (E.dim B.v2 * E.dim B.vQ * E.dim B.v1 * E.dim B.v2 * E.dim B.v3) +
        u0R ^ 2 / (E.dim B.v2 ^ 2 * E.dim B.vQ * E.dim B.v3 ^ 2) +
        (u0R - u2_1) ^ 2 / (E.dim B.v2 * E.dim B.vQ * E.dim B.vP * E.dim B.v3 ^ 2) +
        (-2 * u0R + u2_1) ^ 2 / (E.dim B.v2 * E.dim B.vQ ^ 2 * E.dim B.v3 ^ 2) +
        (2 * u0R - u2_1) ^ 2 / (E.dim B.v2 * E.dim B.vQ ^ 2 * E.dim B.v3 * E.dim B.vQ') -
        ((1 - r) * u0R + r * (E.dim B.v2 ^ 2 * E.dim B.vQ * E.dim B.v3 ^ 2 *
          ((q ^ 2 - 1 + q ^ (-2 : ℤ)) / (q ^ 4 + 2 + q ^ (-4 : ℤ)))))) /
      (E.dim B.v2 ^ 2 * E.dim B.vQ * E.dim B.v3 ^ 2) = 0 := by
    rw [sub_eq_zero.mpr hreal, zero_div]
  rw [← hscale]
  dsimp only [u0R, u2_1]
  rw [hd0, hd1, hd2, hd3, hdP, hdQ, hdQ', hr_rat]
  simp only [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, show (4 : ℤ) = (4 : ℕ) from rfl,
    zpow_natCast]
  set dm : ℝ := q - 1
  set d2 : ℝ := q ^ 2 - q + 1
  set d4 : ℝ := q ^ 4 - q ^ 2 + 1
  set d10 : ℝ := q ^ 10 - q ^ 6 - q ^ 4 + 1
  have hdm : dm ≠ 0 := ne_of_gt (sub_pos.mpr hq)
  have hd2' : d2 ≠ 0 := ne_of_gt (by
    have : 0 < q * (q - 1) + 1 := add_pos (mul_pos hqpos (sub_pos.mpr hq)) one_pos
    dsimp only [d2]; linarith)
  have hd4' : d4 ≠ 0 := ne_of_gt (q4_sub_q2_add_one_pos q)
  have hd10' : d10 ≠ 0 := ne_of_gt (by
    have : q ^ 10 - q ^ 6 - q ^ 4 + 1 = (q ^ 4 - 1) * (q ^ 6 - 1) := by ring
    have hq4 : 1 < q ^ 4 := one_lt_pow₀ hq (by norm_num)
    have hq6 : 1 < q ^ 6 := one_lt_pow₀ hq (by norm_num)
    dsimp only [d10]; rw [this]; exact mul_pos (by linarith) (by linarith))
  field_simp
  dsimp only [dm, d2, d4, d10]
  ring

/-- **Lemma 3.3 (conclusion)** of arXiv:1302.5148v2:
Case 1 of Lemma 3.2 is impossible for `q > 1`. -/
theorem lemma12_case1_impossible (B : BeginsLikeGamma G) {q r : ℝ} (hq : 1 < q)
    (E : PositiveEigenvector G (q + q⁻¹)) (hdim0 : E.dim B.v0 = 1)
    (hr : E.dim B.vP = r * E.dim B.vQ)
    (hr_eq : r = (qFive q + 1) / (qFive q - 1)) {S : GPA4 G}
    (hrot : S.IsRotationalEigenvector E.dim 1) (hlw : S.IsLowestWeight E.dim)
    (hκ : S (Loop8.ofPath4 B.p0123P B.p0123P) = 1)
    (hcase1 : S (Loop8.ofPath4 B.p2323P B.p23P3P) =
      ((-q * (q ^ 8 + q ^ 6 + q ^ 2 + 1) /
        (Real.sqrt 2 * Real.sqrt (q ^ 4 + 1) * (q ^ 4 + q ^ 2 + 1) ^ 2) : ℝ) : ℂ))
    (hS2_2Q : SatisfiesS2Block E r S B.v2 B.vQ) : False := by
  have heq := lemma12_case1_eq B hq E hdim0 hr hr_eq hrot hlw hκ hcase1 hS2_2Q
  have hqpos : 0 < q := by linarith
  have hp1 : 0 < q ^ 4 - q ^ 3 + q ^ 2 - q + 1 := by
    have : 0 < q ^ 3 * (q - 1) + q * (q - 1) + 1 := by nlinarith [pow_pos hqpos 3]
    linarith
  have hp2 : 0 < q ^ 2 - q + 1 := by nlinarith
  have hp3 : 0 < q ^ 4 - q ^ 2 + 1 := q4_sub_q2_add_one_pos q
  have hp4 : 0 < q - 1 := by linarith
  have hpos : 0 < 8 * q ^ 6 * (q ^ 4 - q ^ 3 + q ^ 2 - q + 1) ^ 2 *
      (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) ^ 2 /
      ((q - 1) ^ 2 * (q + 1) ^ 2 * (q ^ 2 + 1) ^ 4 * (q ^ 2 - q + 1) ^ 2 *
        (q ^ 2 + q + 1) ^ 2 * (q ^ 4 - q ^ 2 + 1) ^ 2) := by positivity
  linarith

/-- **Lemma 3.4** of arXiv:1302.5148v2:
in Case 2 of Lemma 3.2, the `(2323P, 23P3P)` component of Eq. (0.1) yields
`S_{23P3P, 23P3P} = -q^2 / (2 (q^4 + q^2 + 1))`. -/
theorem lemma13_case2_S_23P3P (B : BeginsLikeGamma G) {q r : ℝ} (hq : 1 < q)
    (E : PositiveEigenvector G (q + q⁻¹)) (hdim0 : E.dim B.v0 = 1)
    (hr : E.dim B.vP = r * E.dim B.vQ)
    (hr_eq : r = (qFive q + 1) / (qFive q - 1)) {S : GPA4 G}
    (hrot : S.IsRotationalEigenvector E.dim 1) (hlw : S.IsLowestWeight E.dim)
    (hκ : S (Loop8.ofPath4 B.p0123P B.p0123P) = 1)
    (hcase2 : S (Loop8.ofPath4 B.p2323P B.p23P3P) =
      ((q * Real.sqrt (q ^ 4 + 1) / (Real.sqrt 2 * (q ^ 4 + q ^ 2 + 1)) : ℝ) : ℂ))
    (hS2_2P : SatisfiesS2Block E r S B.v2 B.vP) :
    S (Loop8.ofPath4 B.p23P3P B.p23P3P) =
      ((-q ^ 2 / (2 * (q ^ 4 + q ^ 2 + 1)) : ℝ) : ℂ) := by
  have hω : ((1 : ℂ) ^ 2) = 1 := by norm_num
  rcases dims_r_omega_pos_one B hq E hdim0 hr hr_eq with
    ⟨hd0, hd1, hd2, hd3, hdP, hdQ, hdP', _, hr_rat⟩
  have hsq2P := sqrt_dim2_dimP_omega_pos_one B hq E hdim0 hr hr_eq
  have hq0 : q ≠ 0 := by linarith
  have hqpos : 0 < q := by linarith
  let u0R : ℝ := E.dim B.v0 * E.dim B.vP * E.dim B.v1 * E.dim B.v2 * E.dim B.v3
  let u2R : ℝ := E.dim B.vP ^ 2 * E.dim B.v3 ^ 2
  let W3 : ℝ := E.dim B.v2 * E.dim B.vP ^ 2 * E.dim B.v3 ^ 2
  let s3 : ℝ := -q ^ 2 / (2 * (q ^ 4 + q ^ 2 + 1))
  set S3 : ℂ := S (Loop8.ofPath4 B.p23P3P B.p23P3P)
  have hu0 : S.toLopsided E.dim (Loop8.ofPath4 B.p0123P B.p0123P) = (u0R : ℂ) := by
    rw [u0_eq B E S, hκ, mul_one]
  have hu2 : S.toLopsided E.dim (Loop8.ofPath4 B.p2323P B.p23P3P) = (u2R : ℂ) := by
    rw [u2_eq B E S, hcase2, ← Complex.ofReal_mul]
    congr 1
    dsimp only [u2R]
    rw [hsq2P, hd2, hdP]
    have hs2ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hq421 : q ^ 4 + q ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hq0, hs2ne, hq421]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ q ^ 4 + 1)]
    ring
  have hu3 : S.toLopsided E.dim (Loop8.ofPath4 B.p23P3P B.p23P3P) = (W3 : ℂ) * S3 :=
    u3_eq B E S
  have h5 := eq_2323P_23P3P B hq E hdim0 hr hω hrot hlw hS2_2P
  dsimp only at h5
  rw [hu0, hu2, hu3] at h5
  let C3 : ℝ := W3 * (u2R / (E.dim B.v2 * E.dim B.vP ^ 2 * E.dim B.v3 ^ 2) +
    (u2R - u0R) / (E.dim B.v2 * E.dim B.vP * E.dim B.vQ * E.dim B.v3 ^ 2) +
    u2R / (E.dim B.v2 * E.dim B.vP ^ 2 * E.dim B.v3 * E.dim B.vP'))
  let D3 : ℝ := -(u0R * u2R) / (E.dim B.v2 * E.dim B.vP * E.dim B.v1 * E.dim B.v2 * E.dim B.v3) -
    u0R * u2R / (E.dim B.v2 ^ 2 * E.dim B.vP * E.dim B.v3 ^ 2) -
    (u0R - u2R) * u2R / (E.dim B.v2 * E.dim B.vP * E.dim B.vQ * E.dim B.v3 ^ 2)
  let R3 : ℝ := (1 - r) * u2R + r * (E.dim B.v2 * E.dim B.vP * E.dim B.v3 ^ 2 * (1 / (1 + r)) *
    (((q ^ 2 + q ^ 6) - r * (1 + q ^ 4 + q ^ 8)) / (1 + q ^ 4) ^ 2))
  have hlin : (C3 : ℂ) * S3 + (D3 : ℂ) = (R3 : ℂ) := by
    dsimp only [C3, D3, R3]
    push_cast at h5 ⊢
    linear_combination h5
  have hvalR : C3 * s3 + D3 = R3 := by
    dsimp only [C3, D3, R3, W3, u0R, u2R, s3]
    have hr1 : 1 + r = 2 * (q ^ 8 + q ^ 6 + q ^ 4 + q ^ 2 + 1) /
        ((q ^ 2 + 1) ^ 2 * (q ^ 4 - q ^ 2 + 1)) := by
      rw [hr_rat]
      set d4 : ℝ := q ^ 4 - q ^ 2 + 1
      have hd4 : d4 ≠ 0 := ne_of_gt (q4_sub_q2_add_one_pos q)
      field_simp; dsimp only [d4]; ring
    rw [hr1, hd0, hd1, hd2, hd3, hdP, hdQ, hdP', hr_rat]
    set d4 : ℝ := q ^ 4 - q ^ 2 + 1
    have hd4 : d4 ≠ 0 := ne_of_gt (q4_sub_q2_add_one_pos q)
    field_simp
    dsimp only [d4]
    ring
  have hdiff : (C3 : ℂ) * (S3 - (s3 : ℂ)) = 0 := by
    have hv := congrArg (fun x : ℝ ↦ (x : ℂ)) hvalR
    push_cast at hv
    linear_combination hlin - hv
  have hu2_gt_u0 : 0 < u2R - u0R := by
    dsimp only [u2R, u0R]
    rw [hd0, hd1, hd2, hd3, hdP]
    have heq : ((q ^ 4 + 1) * (q ^ 4 + q ^ 2 + 1) / (2 * q ^ 4)) ^ 2 *
          ((q ^ 6 + q ^ 4 + q ^ 2 + 1) / q ^ 3) ^ 2 -
        1 * ((q ^ 4 + 1) * (q ^ 4 + q ^ 2 + 1) / (2 * q ^ 4)) * ((q ^ 2 + 1) / q) *
          ((q ^ 4 + q ^ 2 + 1) / q ^ 2) * ((q ^ 6 + q ^ 4 + q ^ 2 + 1) / q ^ 3) =
        (q ^ 2 + 1) * (q ^ 4 + 1) * (q ^ 4 + q ^ 2 + 1) ^ 2 * (q ^ 6 + q ^ 4 + q ^ 2 + 1) *
          (q ^ 8 + 1) / (4 * q ^ 14) := by
      field_simp [hq0]; ring
    rw [heq]; positivity
  have hC3pos : 0 < C3 := by
    have := E.pos B.v2; have := E.pos B.vP; have := E.pos B.vQ; have := E.pos B.v3
    have := E.pos B.vP'
    have hu2pos : 0 < u2R := by dsimp only [u2R]; positivity
    have hW3pos : 0 < W3 := by dsimp only [W3]; positivity
    dsimp only [C3]; positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left
    (Complex.ofReal_ne_zero.mpr (ne_of_gt hC3pos)))

/-- **Lemma 3.5 (equation)** of arXiv:1302.5148v2:
in Case 2 of Lemma 3.2, using Lemma 3.4, the `(P323Q, P323Q)` component of Eq. (0.1) yields
`(-q^20 + 2 q^10 - 1) / ((q^2 + 1)^4 (q^4 - q^2 + 1)^3) = 0`. -/
theorem lemma14_case2_eq (B : BeginsLikeGamma G) {q r : ℝ} (hq : 1 < q)
    (E : PositiveEigenvector G (q + q⁻¹)) (hdim0 : E.dim B.v0 = 1)
    (hr : E.dim B.vP = r * E.dim B.vQ)
    (hr_eq : r = (qFive q + 1) / (qFive q - 1)) {S : GPA4 G}
    (hrot : S.IsRotationalEigenvector E.dim 1) (hlw : S.IsLowestWeight E.dim)
    (hκ : S (Loop8.ofPath4 B.p0123P B.p0123P) = 1)
    (hcase2 : S (Loop8.ofPath4 B.p2323P B.p23P3P) =
      ((q * Real.sqrt (q ^ 4 + 1) / (Real.sqrt 2 * (q ^ 4 + q ^ 2 + 1)) : ℝ) : ℂ))
    (hS2_22 : SatisfiesS2Block E r S B.v2 B.v2)
    (hS2_2P : SatisfiesS2Block E r S B.v2 B.vP)
    (hS2_PQ : SatisfiesS2Block E r S B.vP B.vQ) :
    (-q ^ 20 + 2 * q ^ 10 - 1) / ((q ^ 2 + 1) ^ 4 * (q ^ 4 - q ^ 2 + 1) ^ 3) = 0 := by
  have hω : ((1 : ℂ) ^ 2) = 1 := by norm_num
  have h11 := lemma11_omega_pos_one B hq E hdim0 hr hr_eq hrot hlw hκ hS2_22 hS2_2P
  have h13 := lemma13_case2_S_23P3P B hq E hdim0 hr hr_eq hrot hlw hκ hcase2 hS2_2P
  rcases dims_r_omega_pos_one B hq E hdim0 hr hr_eq with
    ⟨hd0, hd1, hd2, hd3, hdP, hdQ, hdP', hdQ', hr_rat⟩
  have hsq2P := sqrt_dim2_dimP_omega_pos_one B hq E hdim0 hr hr_eq
  have hq0 : q ≠ 0 := by linarith
  have hqpos : 0 < q := by linarith
  let u0R : ℝ := E.dim B.v0 * E.dim B.vP * E.dim B.v1 * E.dim B.v2 * E.dim B.v3
  let u2R : ℝ := E.dim B.vP ^ 2 * E.dim B.v3 ^ 2
  let u3R : ℝ := -(1 / 2) * E.dim B.vP ^ 2 * E.dim B.v3 ^ 2
  have hu0 : S.toLopsided E.dim (Loop8.ofPath4 B.p0123P B.p0123P) = (u0R : ℂ) := by
    rw [u0_eq B E S, hκ, mul_one]
  have hu1 : S.toLopsided E.dim (Loop8.ofPath4 B.p23P32 B.p23P32) = 0 := by
    rw [u1_eq B E S, h11.left, mul_zero]
  have hu2 : S.toLopsided E.dim (Loop8.ofPath4 B.p2323P B.p23P3P) = (u2R : ℂ) := by
    rw [u2_eq B E S, hcase2, ← Complex.ofReal_mul]
    congr 1; dsimp only [u2R]; rw [hsq2P, hd2, hdP]
    have hs2ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hq421 : q ^ 4 + q ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hq0, hs2ne, hq421]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ q ^ 4 + 1)]
    ring
  have hu3 : S.toLopsided E.dim (Loop8.ofPath4 B.p23P3P B.p23P3P) = (u3R : ℂ) := by
    rw [u3_eq B E S, h13, ← Complex.ofReal_mul]
    congr 1; dsimp only [u3R]; rw [hd2]
    have hq421 : q ^ 4 + q ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hq0, hq421]
  have hPQ := eq_P323Q_P323Q B hq E hdim0 hω hrot hlw hS2_PQ
  dsimp only at hPQ
  rw [hu0, hu1, hu2, hu3] at hPQ
  have hreal :
      u0R ^ 2 / (E.dim B.vP * E.dim B.vQ * E.dim B.v2 * E.dim B.v3 ^ 2) +
        (u2R + u3R) ^ 2 / (E.dim B.vP ^ 2 * E.dim B.vQ * E.dim B.v3 ^ 2) +
        (-u0R + u2R + u3R) ^ 2 / (E.dim B.vP * E.dim B.vQ ^ 2 * E.dim B.v3 ^ 2) +
        (u2R + u3R) ^ 2 / (E.dim B.vP ^ 2 * E.dim B.vQ * E.dim B.vP' * E.dim B.v3) +
        (u0R - u2R - u3R) ^ 2 / (E.dim B.vP * E.dim B.vQ ^ 2 * E.dim B.v3 * E.dim B.vQ') =
      (1 - r) * u0R + r * (E.dim B.vP * E.dim B.vQ * E.dim B.v2 * E.dim B.v3 ^ 2 *
        ((1 - q ^ 2 + q ^ 4 - q ^ 6 + q ^ 8) / (1 + q ^ 4) ^ 2)) := by
    apply Complex.ofReal_injective
    push_cast at hPQ ⊢
    linear_combination hPQ
  have hscale :
      (u0R ^ 2 / (E.dim B.vP * E.dim B.vQ * E.dim B.v2 * E.dim B.v3 ^ 2) +
        (u2R + u3R) ^ 2 / (E.dim B.vP ^ 2 * E.dim B.vQ * E.dim B.v3 ^ 2) +
        (-u0R + u2R + u3R) ^ 2 / (E.dim B.vP * E.dim B.vQ ^ 2 * E.dim B.v3 ^ 2) +
        (u2R + u3R) ^ 2 / (E.dim B.vP ^ 2 * E.dim B.vQ * E.dim B.vP' * E.dim B.v3) +
        (u0R - u2R - u3R) ^ 2 / (E.dim B.vP * E.dim B.vQ ^ 2 * E.dim B.v3 * E.dim B.vQ') -
        ((1 - r) * u0R + r * (E.dim B.vP * E.dim B.vQ * E.dim B.v2 * E.dim B.v3 ^ 2 *
          ((1 - q ^ 2 + q ^ 4 - q ^ 6 + q ^ 8) / (1 + q ^ 4) ^ 2)))) /
      (E.dim B.vP * E.dim B.vQ * E.dim B.v2 * E.dim B.v3 ^ 2) = 0 := by
    rw [sub_eq_zero.mpr hreal, zero_div]
  rw [← hscale]
  dsimp only [u0R, u2R, u3R]
  rw [hd0, hd1, hd2, hd3, hdP, hdQ, hdP', hdQ', hr_rat]
  set d4 : ℝ := q ^ 4 - q ^ 2 + 1
  set d10 : ℝ := q ^ 10 - q ^ 6 - q ^ 4 + 1
  have hd4 : d4 ≠ 0 := ne_of_gt (q4_sub_q2_add_one_pos q)
  have hd10 : d10 ≠ 0 := ne_of_gt (by
    have : q ^ 10 - q ^ 6 - q ^ 4 + 1 = (q ^ 4 - 1) * (q ^ 6 - 1) := by ring
    have hq4 : 1 < q ^ 4 := one_lt_pow₀ hq (by norm_num)
    have hq6 : 1 < q ^ 6 := one_lt_pow₀ hq (by norm_num)
    dsimp only [d10]; rw [this]; exact mul_pos (by linarith) (by linarith))
  field_simp
  dsimp only [d4, d10]
  ring

/-- **Lemma 3.5 (conclusion)** of arXiv:1302.5148v2:
Case 2 of Lemma 3.2 is impossible for `q > 1`. -/
theorem lemma14_case2_impossible (B : BeginsLikeGamma G) {q r : ℝ} (hq : 1 < q)
    (E : PositiveEigenvector G (q + q⁻¹)) (hdim0 : E.dim B.v0 = 1)
    (hr : E.dim B.vP = r * E.dim B.vQ)
    (hr_eq : r = (qFive q + 1) / (qFive q - 1)) {S : GPA4 G}
    (hrot : S.IsRotationalEigenvector E.dim 1) (hlw : S.IsLowestWeight E.dim)
    (hκ : S (Loop8.ofPath4 B.p0123P B.p0123P) = 1)
    (hcase2 : S (Loop8.ofPath4 B.p2323P B.p23P3P) =
      ((q * Real.sqrt (q ^ 4 + 1) / (Real.sqrt 2 * (q ^ 4 + q ^ 2 + 1)) : ℝ) : ℂ))
    (hS2_22 : SatisfiesS2Block E r S B.v2 B.v2)
    (hS2_2P : SatisfiesS2Block E r S B.v2 B.vP)
    (hS2_PQ : SatisfiesS2Block E r S B.vP B.vQ) : False := by
  have heq := lemma14_case2_eq B hq E hdim0 hr hr_eq hrot hlw hκ hcase2 hS2_22 hS2_2P hS2_PQ
  have hden : 0 < (q ^ 2 + 1) ^ 4 * (q ^ 4 - q ^ 2 + 1) ^ 3 := by
    have := q4_sub_q2_add_one_pos q
    positivity
  have hnum := (div_eq_zero_iff.mp heq).resolve_right (ne_of_gt hden)
  have hsq : (q ^ 10 - 1) ^ 2 = 0 := by linarith
  have hq10 : q ^ 10 = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq)
  have hgt : 1 < q ^ 10 := one_lt_pow₀ hq (by norm_num)
  linarith

/-- **Section 3 conclusion** of arXiv:1302.5148v2:
combining Lemma 1.5 and Lemmas 3.1 through 3.5, the rotational eigenvalue `ω = +1` is impossible
when `q > 1` and `r = ([5] + 1) / ([5] - 1)`. -/
theorem omega_pos_one_impossible (B : BeginsLikeGamma G) {q r : ℝ} (hq : 1 < q)
    (E : PositiveEigenvector G (q + q⁻¹)) (hdim0 : E.dim B.v0 = 1)
    (hr : E.dim B.vP = r * E.dim B.vQ)
    (hr_eq : r = (qFive q + 1) / (qFive q - 1)) {S : GPA4 G}
    (hrot : S.IsRotationalEigenvector E.dim 1) (hlw : S.IsLowestWeight E.dim)
    (hS2_0P : SatisfiesS2Block E r S B.v0 B.vP)
    (hS2_0Q : SatisfiesS2Block E r S B.v0 B.vQ)
    (hS2_22 : SatisfiesS2Block E r S B.v2 B.v2)
    (hS2_2P : SatisfiesS2Block E r S B.v2 B.vP)
    (hS2_2Q : SatisfiesS2Block E r S B.v2 B.vQ)
    (hS2_PQ : SatisfiesS2Block E r S B.vP B.vQ) : False := by
  rcases lemma5_S_0123P B hq E hS2_0P with hκ | hκ
  · rcases (lemma11_omega_pos_one B hq E hdim0 hr hr_eq hrot hlw hκ hS2_22 hS2_2P).right with
      hc1 | hc2
    · exact lemma12_case1_impossible B hq E hdim0 hr hr_eq hrot hlw hκ hc1 hS2_2Q
    · exact lemma14_case2_impossible B hq E hdim0 hr hr_eq hrot hlw hκ hc2 hS2_22 hS2_2P hS2_PQ
  · exact lemma10_kappa_ne_neg_r B hq E hdim0 hr hr_eq hrot hlw hS2_0Q hκ

end Lemmas121314

end Papers.arxiv_1302_5148
