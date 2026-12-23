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
# Section 2 of arXiv:1302.5148v2: The Case `ω = -1` and `r = 1`

This module formalizes Section 2 of arXiv:1302.5148v2, proving Lemmas 2.1, 2.2, 2.3
(Equation (2.2)), and 2.4, and combining them via the `S ↦ -S` symmetry at `r = 1` to show that
any lowest-weight rotational eigenvector with `ω = -1` forces `q^8 - q^6 - q^4 - q^2 + 1 = 0`
and index `δ^2 = (5 + √13) / 2` (the Haagerup subfactor index).

## Main results

* `lemma6_omega_neg_one`: Lemma 2.1 (`lem:stage11`), evaluating `S_{23P32, 23P32}` and
  `S_{2323P, 23P3P}^2` (Equation (2.1)).
* `lemma7_omega_neg_one`: Lemma 2.2, evaluating `S_{23P3P, 23P3P}`.
* `lemma8_omega_neg_one`: Lemma 2.3 (Equation (2.2), `eq:q-identity1`).
* `lemma9_other_factors_pos`, `lemma9_haagerup_poly_eq_zero`, `lemma9_index_eq`,
  `lemma9_four_real_roots`: Lemma 2.4, positivity of all other factors, the four real roots
  `± q₀^{± 1}` with `1.31228 < q₀ < 1.31229`, and the Haagerup index `(5 + √13) / 2`.
* `omega_neg_one_forces_haagerup`: full Section 2 conclusion without assuming `κ = 1`.
-/

public section

namespace Papers.arxiv_1302_5148

section DimsROne

variable {V : Type*} {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]

/-- Monomial-denominator expressions for all 8 initial vertex dimensions when `r = 1`
(i.e. `E.dim B.vP = E.dim B.vQ`). -/
private lemma dims_r_eq_one (B : BeginsLikeGamma G) {q : ℝ} (hq : 1 < q)
    (E : PositiveEigenvector G (q + q⁻¹)) (hdim0 : E.dim B.v0 = 1)
    (hr : E.dim B.vP = E.dim B.vQ) :
    E.dim B.v0 = 1 ∧
    E.dim B.v1 = (q ^ 2 + 1) / q ∧
    E.dim B.v2 = (q ^ 4 + q ^ 2 + 1) / q ^ 2 ∧
    E.dim B.v3 = (q ^ 6 + q ^ 4 + q ^ 2 + 1) / q ^ 3 ∧
    E.dim B.vP = (q ^ 8 + q ^ 6 + q ^ 4 + q ^ 2 + 1) / (2 * q ^ 4) ∧
    E.dim B.vQ = (q ^ 8 + q ^ 6 + q ^ 4 + q ^ 2 + 1) / (2 * q ^ 4) ∧
    E.dim B.vP' = (q ^ 10 + 1) / (2 * q ^ 5) ∧
    E.dim B.vQ' = (q ^ 10 + 1) / (2 * q ^ 5) := by
  have hq0 : q ≠ 0 := by linarith
  have h1 := lemma1_dimensions B hq0 E hdim0 (r := 1) (by simpa using hr)
  rcases h1 with ⟨hd0, hd1, hd2, hd3, hdP, hdQ, hdP', hdQ'⟩
  refine ⟨hd0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    simp only [zpow_neg, show (3 : ℤ) = (3 : ℕ) from rfl, show (5 : ℤ) = (5 : ℕ) from rfl,
      zpow_natCast]
    field_simp [hq0]; ring
  · rw [hdQ']
    simp only [zpow_neg, show (3 : ℤ) = (3 : ℕ) from rfl, show (5 : ℤ) = (5 : ℕ) from rfl,
      zpow_natCast]
    field_simp [hq0]; ring

end DimsROne

section Lemmas678

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]

/-- If `z ^ 2` is a negative real number, then `a * z + b ≠ 0` for all real `a ≠ 0` and `b`. -/
private lemma linear_ne_zero_of_sq_neg_real {a b c : ℝ} (ha : a ≠ 0) (hc : c < 0) {z : ℂ}
    (hzsq : z ^ 2 = (c : ℂ)) : (a : ℂ) * z + (b : ℂ) ≠ 0 := by
  intro h
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hz : z = ((-b / a : ℝ) : ℂ) := by
    apply mul_left_cancel₀ haC
    rw [← Complex.ofReal_mul, show a * (-b / a) = -b by field_simp [ha], Complex.ofReal_neg]
    linear_combination h
  rw [hz, ← Complex.ofReal_pow] at hzsq
  have hreal : (-b / a) ^ 2 = c := Complex.ofReal_injective hzsq
  have hnn : 0 ≤ (-b / a) ^ 2 := sq_nonneg _
  linarith

/-- First part of Lemma 2.1: evaluate `S_{23P32, 23P32}` from the `(23232, 23P32)` block. -/
private lemma lemma6_S_23P32 (B : BeginsLikeGamma G) {q : ℝ} (hq : 1 < q)
    (E : PositiveEigenvector G (q + q⁻¹)) (hdim0 : E.dim B.v0 = 1)
    (hr : E.dim B.vP = E.dim B.vQ) {S : GPA4 G}
    (hrot : S.IsRotationalEigenvector E.dim (-1)) (hlw : S.IsLowestWeight E.dim)
    (hκ : S (Loop8.ofPath4 B.p0123P B.p0123P) = 1)
    (hS2_22 : SatisfiesS2Block E 1 S B.v2 B.v2) :
    S (Loop8.ofPath4 B.p23P32 B.p23P32) =
      ((-q ^ 4 / (1 + q ^ 2 + 2 * q ^ 4 + q ^ 6 + q ^ 8) : ℝ) : ℂ) := by
  have hω : ((-1 : ℂ) ^ 2) = 1 := by norm_num
  rcases dims_r_eq_one B hq E hdim0 hr with ⟨hd0, hd1, hd2, hd3, hdP, _, _, _⟩
  have hqpos : 0 < q := by linarith
  have hq0 : q ≠ 0 := by linarith
  let u0R : ℝ := E.dim B.v0 * E.dim B.vP * E.dim B.v1 * E.dim B.v2 * E.dim B.v3
  have hu0 : S.toLopsided E.dim (Loop8.ofPath4 B.p0123P B.p0123P) = (u0R : ℂ) := by
    rw [u0_eq B E S, hκ, mul_one]
  have h22 := eq_23232_23P32 B hq E hdim0 hω hrot hlw hS2_22
  dsimp only at h22
  set S1 : ℂ := S (Loop8.ofPath4 B.p23P32 B.p23P32)
  let D1 : ℝ := E.dim B.v2 ^ 2 * E.dim B.v3 ^ 2 * E.dim B.vP
  have hu1 : S.toLopsided E.dim (Loop8.ofPath4 B.p23P32 B.p23P32) = (D1 : ℂ) * S1 :=
    u1_eq B E S
  rw [hu0, hu1, ← hr] at h22
  have hD1pos : 0 < D1 := by
    have := E.pos B.v2; have := E.pos B.v3; have := E.pos B.vP; positivity
  have hD1C : (D1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hD1pos)
  let s1 : ℝ := -q ^ 4 / (1 + q ^ 2 + 2 * q ^ 4 + q ^ 6 + q ^ 8)
  have hlin : (2 * u0R : ℂ) * S1 =
      ((-D1 * q ^ 8 / ((1 + q ^ 4) ^ 2 * (1 + q ^ 2 + q ^ 4) ^ 2) -
        u0R ^ 2 / D1 : ℝ) : ℂ) := by
    have h1 : -(-1 : ℂ) * (u0R : ℂ) * ((D1 : ℂ) * S1) / (D1 : ℂ) +
        (-1 : ℂ) * (u0R : ℂ) * (-1 * (u0R : ℂ) - (D1 : ℂ) * S1) / (D1 : ℂ) =
        (2 * (u0R : ℂ)) * S1 + (u0R : ℂ) ^ 2 / (D1 : ℂ) := by
      field_simp [hD1C]; ring
    rw [h1] at h22
    simp only [sub_self, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one, one_mul]
      at h22
    dsimp only [D1] at h22 ⊢
    push_cast at h22 ⊢
    linear_combination h22
  have hvalR : 2 * u0R * s1 =
      -D1 * q ^ 8 / ((1 + q ^ 4) ^ 2 * (1 + q ^ 2 + q ^ 4) ^ 2) - u0R ^ 2 / D1 := by
    dsimp only [u0R, D1, s1]
    rw [hd0, hd1, hd2, hd3, hdP]
    have h1 : 1 + q ^ 2 + 2 * q ^ 4 + q ^ 6 + q ^ 8 ≠ 0 := by positivity
    have h2 : (1 + q ^ 4) ^ 2 * (1 + q ^ 2 + q ^ 4) ^ 2 ≠ 0 := by positivity
    have h3 : q ^ 4 + q ^ 2 + 1 ≠ 0 := by positivity
    have h4 : q ^ 6 + q ^ 4 + q ^ 2 + 1 ≠ 0 := by positivity
    have h5 : q ^ 8 + q ^ 6 + q ^ 4 + q ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hq0, h1, h2, h3, h4, h5]
    ring
  have hdiff : ((2 * u0R : ℝ) : ℂ) * (S1 - (s1 : ℂ)) = 0 := by
    have hvalC := congrArg (fun x : ℝ ↦ (x : ℂ)) hvalR
    push_cast at hvalC hlin ⊢
    linear_combination hlin - hvalC
  have hu0pos : 0 < 2 * u0R := by
    have := E.pos B.v0; have := E.pos B.vP; have := E.pos B.v1; have := E.pos B.v2
    have := E.pos B.v3; positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left
    (Complex.ofReal_ne_zero.mpr (ne_of_gt hu0pos)))

/-- Second part of Lemma 2.1 (Equation (2.1)): evaluate `S_{2323P, 23P3P}^2` from the
`(2323P, 2323P)` block. -/
private lemma lemma6_S_2323P_23P3P_sq (B : BeginsLikeGamma G) {q : ℝ} (hq : 1 < q)
    (E : PositiveEigenvector G (q + q⁻¹)) (hdim0 : E.dim B.v0 = 1)
    (hr : E.dim B.vP = E.dim B.vQ) {S : GPA4 G}
    (hrot : S.IsRotationalEigenvector E.dim (-1)) (hlw : S.IsLowestWeight E.dim)
    (hκ : S (Loop8.ofPath4 B.p0123P B.p0123P) = 1)
    (hS2_2P : SatisfiesS2Block E 1 S B.v2 B.vP) :
    S (Loop8.ofPath4 B.p2323P B.p23P3P) ^ 2 =
      ((-(q ^ 11 + q) ^ 2 /
        (2 * (q ^ 4 + 1) * (q ^ 4 + q ^ 2 + 1) ^ 2 *
          (q ^ 12 + q ^ 8 + q ^ 6 + q ^ 4 + 1)) : ℝ) : ℂ) := by
  have hω : ((-1 : ℂ) ^ 2) = 1 := by norm_num
  rcases dims_r_eq_one B hq E hdim0 hr with ⟨hd0, hd1, hd2, hd3, hdP, _, hdP', _⟩
  have hqpos : 0 < q := by linarith
  have hq0 : q ≠ 0 := by linarith
  let u0R : ℝ := E.dim B.v0 * E.dim B.vP * E.dim B.v1 * E.dim B.v2 * E.dim B.v3
  have hu0 : S.toLopsided E.dim (Loop8.ofPath4 B.p0123P B.p0123P) = (u0R : ℂ) := by
    rw [u0_eq B E S, hκ, mul_one]
  have h2P := eq_2323P_2323P B hq E hdim0 hω hrot hlw hS2_2P
  dsimp only at h2P
  set u0 := S.toLopsided E.dim (Loop8.ofPath4 B.p0123P B.p0123P)
  set u2 := S.toLopsided E.dim (Loop8.ofPath4 B.p2323P B.p23P3P)
  set S2 := S (Loop8.ofPath4 B.p2323P B.p23P3P)
  have hprod : (u0 - u2) * (u0 - -1 * u2) = u0 ^ 2 - u2 ^ 2 := by ring
  rw [hprod] at h2P
  let W2sq : ℝ := E.dim B.v2 ^ 3 * E.dim B.vP ^ 3 * E.dim B.v3 ^ 4
  have hu2sq : u2 ^ 2 = (W2sq : ℂ) * S2 ^ 2 := by
    have h := u2_eq B E S
    -- Fold the abbreviations `u2` and `S2`.
    change u2 = _ * S2 at h
    rw [h, mul_pow, ← Complex.ofReal_pow]
    congr 1; congr 1
    have h2Ppos : 0 ≤ E.dim B.v2 * E.dim B.vP := le_of_lt (mul_pos (E.pos B.v2) (E.pos B.vP))
    rw [mul_pow, Real.sq_sqrt h2Ppos]
    ring
  rw [hu0, hu2sq, ← hr] at h2P
  let A : ℝ := W2sq * (1 / (E.dim B.v2 * E.dim B.vP ^ 2 * E.dim B.v3 ^ 2) +
    1 / (E.dim B.v2 * E.dim B.vP ^ 2 * E.dim B.v3 ^ 2) +
    1 / (E.dim B.v2 * E.dim B.vP ^ 2 * E.dim B.v3 * E.dim B.vP'))
  let Bconst : ℝ := u0R ^ 2 / (E.dim B.v2 * E.dim B.vP * E.dim B.v1 * E.dim B.v2 * E.dim B.v3) +
    u0R ^ 2 / (E.dim B.v2 ^ 2 * E.dim B.vP * E.dim B.v3 ^ 2) +
    u0R ^ 2 / (E.dim B.v2 * E.dim B.vP ^ 2 * E.dim B.v3 ^ 2)
  let Rconst : ℝ := E.dim B.v2 ^ 2 * E.dim B.vP * E.dim B.v3 ^ 2 *
    ((q ^ 2 - 1 + q ^ (-2 : ℤ)) / (q ^ 4 + 2 + q ^ (-4 : ℤ)))
  let s2sq : ℝ := -(q ^ 11 + q) ^ 2 /
    (2 * (q ^ 4 + 1) * (q ^ 4 + q ^ 2 + 1) ^ 2 * (q ^ 12 + q ^ 8 + q ^ 6 + q ^ 4 + 1))
  have hlin : (Bconst : ℂ) - (A : ℂ) * S2 ^ 2 = (Rconst : ℂ) := by
    have hdP_sq : E.dim B.v2 * E.dim B.vP * E.dim B.vP * E.dim B.v3 ^ 2 =
        E.dim B.v2 * E.dim B.vP ^ 2 * E.dim B.v3 ^ 2 := by ring
    rw [hdP_sq] at h2P
    simp only [sub_self, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one, one_mul]
      at h2P
    dsimp only [A, Bconst, Rconst]
    push_cast at h2P ⊢
    linear_combination h2P
  have hvalR : Bconst - A * s2sq = Rconst := by
    dsimp only [A, Bconst, Rconst, W2sq, u0R, s2sq]
    rw [hd0, hd1, hd2, hd3, hdP, hdP']
    simp only [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, show (4 : ℤ) = (4 : ℕ) from rfl,
      zpow_natCast]
    have h1 : q ^ 2 + 1 ≠ 0 := by positivity
    have h2 : q ^ 4 + 1 ≠ 0 := by positivity
    have h3 : q ^ 4 + q ^ 2 + 1 ≠ 0 := by positivity
    have h4 : q ^ 6 + q ^ 4 + q ^ 2 + 1 ≠ 0 := by positivity
    have h5 : q ^ 8 + q ^ 6 + q ^ 4 + q ^ 2 + 1 ≠ 0 := by positivity
    have h6 : q ^ 10 + 1 ≠ 0 := by positivity
    have h7 : q ^ 12 + q ^ 8 + q ^ 6 + q ^ 4 + 1 ≠ 0 := by positivity
    have h8 : q ^ 4 + 2 + (q ^ 4)⁻¹ ≠ 0 := by positivity
    field_simp [hq0, h1, h2, h3, h4, h5, h6, h7, h8]
    ring
  have hdiff : (A : ℂ) * (S2 ^ 2 - (s2sq : ℂ)) = 0 := by
    have hvalC := congrArg (fun x : ℝ ↦ (x : ℂ)) hvalR
    push_cast at hvalC
    linear_combination hvalC - hlin
  have hApos : 0 < A := by
    have := E.pos B.v2; have := E.pos B.vP; have := E.pos B.v3; have := E.pos B.vP'
    dsimp only [A, W2sq]; positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left
    (Complex.ofReal_ne_zero.mpr (ne_of_gt hApos)))

/-- **Lemma 2.1** (`lem:stage11`, including Equation (2.1) `eq:stage11b`) of arXiv:1302.5148v2:
when `ω = -1`, `r = 1`, and `S_{0123P, 0123P} = 1`, the `(23232, 23P32)` and `(2323P, 2323P)`
components of Eq. (0.1) give exact rational formulas for `S_{23P32, 23P32}` and
`S_{2323P, 23P3P}^2`. -/
theorem lemma6_omega_neg_one (B : BeginsLikeGamma G) {q : ℝ} (hq : 1 < q)
    (E : PositiveEigenvector G (q + q⁻¹)) (hdim0 : E.dim B.v0 = 1)
    (hr : E.dim B.vP = E.dim B.vQ) {S : GPA4 G}
    (hrot : S.IsRotationalEigenvector E.dim (-1)) (hlw : S.IsLowestWeight E.dim)
    (hκ : S (Loop8.ofPath4 B.p0123P B.p0123P) = 1)
    (hS2_22 : SatisfiesS2Block E 1 S B.v2 B.v2)
    (hS2_2P : SatisfiesS2Block E 1 S B.v2 B.vP) :
    S (Loop8.ofPath4 B.p23P32 B.p23P32) =
      ((-q ^ 4 / (1 + q ^ 2 + 2 * q ^ 4 + q ^ 6 + q ^ 8) : ℝ) : ℂ) ∧
    S (Loop8.ofPath4 B.p2323P B.p23P3P) ^ 2 =
      ((-(q ^ 11 + q) ^ 2 /
        (2 * (q ^ 4 + 1) * (q ^ 4 + q ^ 2 + 1) ^ 2 *
          (q ^ 12 + q ^ 8 + q ^ 6 + q ^ 4 + 1)) : ℝ) : ℂ) :=
  ⟨lemma6_S_23P32 B hq E hdim0 hr hrot hlw hκ hS2_22,
   lemma6_S_2323P_23P3P_sq B hq E hdim0 hr hrot hlw hκ hS2_2P⟩

/-- **Lemma 2.2** of arXiv:1302.5148v2:
when `ω = -1`, `r = 1`, and `S_{0123P, 0123P} = 1`, the `(2323P, 23P3P)` component of Eq. (0.1)
uniquely determines `S_{23P3P, 23P3P}`. -/
theorem lemma7_omega_neg_one (B : BeginsLikeGamma G) {q : ℝ} (hq : 1 < q)
    (E : PositiveEigenvector G (q + q⁻¹)) (hdim0 : E.dim B.v0 = 1)
    (hr : E.dim B.vP = E.dim B.vQ) {S : GPA4 G}
    (hrot : S.IsRotationalEigenvector E.dim (-1)) (hlw : S.IsLowestWeight E.dim)
    (hκ : S (Loop8.ofPath4 B.p0123P B.p0123P) = 1)
    (hS2_22 : SatisfiesS2Block E 1 S B.v2 B.v2)
    (hS2_2P : SatisfiesS2Block E 1 S B.v2 B.vP) :
    S (Loop8.ofPath4 B.p23P3P B.p23P3P) =
      (((q ^ 18 + 3 * q ^ 14 - 2 * q ^ 12 + 3 * q ^ 10 - 2 * q ^ 8 + 3 * q ^ 6 + q ^ 2) /
        (2 * (q ^ 8 + q ^ 6 + q ^ 4 + q ^ 2 + 1) *
          (q ^ 12 + 2 * q ^ 8 + 2 * q ^ 4 + 1)) : ℝ) : ℂ) := by
  have hω : ((-1 : ℂ) ^ 2) = 1 := by norm_num
  have h6 := lemma6_omega_neg_one B hq E hdim0 hr hrot hlw hκ hS2_22 hS2_2P
  rcases dims_r_eq_one B hq E hdim0 hr with ⟨hd0, hd1, hd2, hd3, hdP, hdQ, hdP', _⟩
  have hqpos : 0 < q := by linarith
  have hq0 : q ≠ 0 := by linarith
  let u0R : ℝ := E.dim B.v0 * E.dim B.vP * E.dim B.v1 * E.dim B.v2 * E.dim B.v3
  let W2sq : ℝ := E.dim B.v2 ^ 3 * E.dim B.vP ^ 3 * E.dim B.v3 ^ 4
  let W3 : ℝ := E.dim B.v2 * E.dim B.vP ^ 2 * E.dim B.v3 ^ 2
  let s2sq : ℝ := -(q ^ 11 + q) ^ 2 /
    (2 * (q ^ 4 + 1) * (q ^ 4 + q ^ 2 + 1) ^ 2 * (q ^ 12 + q ^ 8 + q ^ 6 + q ^ 4 + 1))
  let s3 : ℝ := (q ^ 18 + 3 * q ^ 14 - 2 * q ^ 12 + 3 * q ^ 10 - 2 * q ^ 8 + 3 * q ^ 6 + q ^ 2) /
    (2 * (q ^ 8 + q ^ 6 + q ^ 4 + q ^ 2 + 1) * (q ^ 12 + 2 * q ^ 8 + 2 * q ^ 4 + 1))
  set u2 : ℂ := S.toLopsided E.dim (Loop8.ofPath4 B.p2323P B.p23P3P)
  set S3 : ℂ := S (Loop8.ofPath4 B.p23P3P B.p23P3P)
  have hu0 : S.toLopsided E.dim (Loop8.ofPath4 B.p0123P B.p0123P) = (u0R : ℂ) := by
    rw [u0_eq B E S, hκ, mul_one]
  have hu3 : S.toLopsided E.dim (Loop8.ofPath4 B.p23P3P B.p23P3P) = (W3 : ℂ) * S3 :=
    u3_eq B E S
  have hu2sq : u2 ^ 2 = ((W2sq * s2sq : ℝ) : ℂ) := by
    have h := u2_eq B E S
    -- Fold the abbreviation `u2`.
    change u2 = _ * S (Loop8.ofPath4 B.p2323P B.p23P3P) at h
    rw [h, mul_pow, h6.right, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    congr 1; congr 1
    have h2Ppos : 0 ≤ E.dim B.v2 * E.dim B.vP := le_of_lt (mul_pos (E.pos B.v2) (E.pos B.vP))
    rw [mul_pow, Real.sq_sqrt h2Ppos]; ring
  have h5 := eq_2323P_23P3P B hq E hdim0 (by simpa using hr) hω hrot hlw hS2_2P
  dsimp only at h5
  rw [hu0, hu3, ← hr] at h5
  -- Group h5 as (A * u2 + B') * S3 + (C * u2 + D') = R
  let A : ℝ := W3 * (1 / (E.dim B.v2 * E.dim B.vP ^ 2 * E.dim B.v3 ^ 2) +
    1 / (E.dim B.v2 * E.dim B.vP ^ 2 * E.dim B.v3 ^ 2) +
    1 / (E.dim B.v2 * E.dim B.vP ^ 2 * E.dim B.v3 * E.dim B.vP'))
  let B' : ℝ := -u0R * W3 / (E.dim B.v2 * E.dim B.vP ^ 2 * E.dim B.v3 ^ 2)
  let C : ℝ := -(u0R / (E.dim B.v2 * E.dim B.vP * E.dim B.v1 * E.dim B.v2 * E.dim B.v3)) -
    u0R / (E.dim B.v2 ^ 2 * E.dim B.vP * E.dim B.v3 ^ 2) -
    u0R / (E.dim B.v2 * E.dim B.vP ^ 2 * E.dim B.v3 ^ 2)
  let D' : ℝ := W2sq * s2sq / (E.dim B.v2 * E.dim B.vP ^ 2 * E.dim B.v3 ^ 2)
  let R : ℝ := E.dim B.v2 * E.dim B.vP * E.dim B.v3 ^ 2 * (1 / (1 + 1)) *
    (((q ^ 2 + q ^ 6) - 1 * (1 + q ^ 4 + q ^ 8)) / (1 + q ^ 4) ^ 2)
  have hgroup : ((A : ℂ) * u2 + (B' : ℂ)) * S3 + ((C : ℂ) * u2 + (D' : ℂ)) = (R : ℂ) := by
    have hdP_sq : E.dim B.v2 * E.dim B.vP * E.dim B.vP * E.dim B.v3 ^ 2 =
        E.dim B.v2 * E.dim B.vP ^ 2 * E.dim B.v3 ^ 2 := by ring
    rw [hdP_sq] at h5
    simp only [sub_self, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one, one_mul] at h5
    have hsplit : ((u0R : ℂ) - u2) * (-u2 - (W3 : ℂ) * S3) =
        u2 ^ 2 - (u0R : ℂ) * u2 - (u0R : ℂ) * (W3 : ℂ) * S3 + (W3 : ℂ) * u2 * S3 := by ring
    rw [hsplit, hu2sq] at h5
    dsimp only [A, B', C, D', R]
    push_cast at h5 ⊢
    linear_combination h5
  have hcoeff1 : A * s3 + C = 0 := by
    dsimp only [A, C, W3, u0R, s3]
    rw [hd0, hd1, hd2, hd3, hdP, hdP']
    have h1 : q ^ 2 + 1 ≠ 0 := by positivity
    have h2 : q ^ 4 + q ^ 2 + 1 ≠ 0 := by positivity
    have h3 : q ^ 6 + q ^ 4 + q ^ 2 + 1 ≠ 0 := by positivity
    have h4 : q ^ 8 + q ^ 6 + q ^ 4 + q ^ 2 + 1 ≠ 0 := by positivity
    have h5' : q ^ 10 + 1 ≠ 0 := by positivity
    have h6' : q ^ 12 + 2 * q ^ 8 + 2 * q ^ 4 + 1 ≠ 0 := by positivity
    field_simp [hq0, h1, h2, h3, h4, h5', h6']
    ring
  have hcoeff2 : B' * s3 + D' = R := by
    dsimp only [B', D', R, W2sq, W3, u0R, s2sq, s3]
    rw [hd0, hd1, hd2, hd3, hdP]
    have h1 : q ^ 2 + 1 ≠ 0 := by positivity
    have h2 : q ^ 4 + 1 ≠ 0 := by positivity
    have h3 : q ^ 4 + q ^ 2 + 1 ≠ 0 := by positivity
    have h4 : q ^ 6 + q ^ 4 + q ^ 2 + 1 ≠ 0 := by positivity
    have h5' : q ^ 8 + q ^ 6 + q ^ 4 + q ^ 2 + 1 ≠ 0 := by positivity
    have h6' : q ^ 12 + q ^ 8 + q ^ 6 + q ^ 4 + 1 ≠ 0 := by positivity
    have h7' : q ^ 12 + 2 * q ^ 8 + 2 * q ^ 4 + 1 ≠ 0 := by positivity
    have h8' : (1 + q ^ 4) ^ 2 ≠ 0 := by positivity
    field_simp [hq0, h1, h2, h3, h4, h5', h6', h7', h8']
    ring
  have hfac : ((A : ℂ) * u2 + (B' : ℂ)) * (S3 - (s3 : ℂ)) = 0 := by
    have hc1 := congrArg (fun x : ℝ ↦ (x : ℂ)) hcoeff1
    have hc2 := congrArg (fun x : ℝ ↦ (x : ℂ)) hcoeff2
    push_cast at hc1 hc2
    linear_combination hgroup - u2 * hc1 - hc2
  have hApos : 0 < A := by
    have := E.pos B.v2; have := E.pos B.vP; have := E.pos B.v3; have := E.pos B.vP'
    dsimp only [A, W3]; positivity
  have hcneg : W2sq * s2sq < 0 := by
    have hWpos : 0 < W2sq := by
      have := E.pos B.v2; have := E.pos B.vP; have := E.pos B.v3; dsimp only [W2sq]; positivity
    have hsneg : s2sq < 0 := by
      dsimp only [s2sq]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by positivity)
    exact mul_neg_of_pos_of_neg hWpos hsneg
  have hne : (A : ℂ) * u2 + (B' : ℂ) ≠ 0 :=
    linear_ne_zero_of_sq_neg_real (ne_of_gt hApos) hcneg hu2sq
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne)

/-- Rational simplification for Lemma 2.3: simplifies the reduced `(P323Q, P323Q)` expression
into the factored left-hand side of Equation (2.2). -/
private lemma lemma8_rat_identity {q d2 d3 dP dP' : ℝ} (hq : 1 < q)
    (hd2 : d2 = (q ^ 4 + q ^ 2 + 1) / q ^ 2)
    (hd3 : d3 = (q ^ 6 + q ^ 4 + q ^ 2 + 1) / q ^ 3)
    (hdP : dP = (q ^ 8 + q ^ 6 + q ^ 4 + q ^ 2 + 1) / (2 * q ^ 4))
    (hdP' : dP' = (q ^ 10 + 1) / (2 * q ^ 5)) :
    let s2sq : ℝ := -(q ^ 11 + q) ^ 2 /
      (2 * (q ^ 4 + 1) * (q ^ 4 + q ^ 2 + 1) ^ 2 * (q ^ 12 + q ^ 8 + q ^ 6 + q ^ 4 + 1))
    let s3 : ℝ := (q ^ 18 + 3 * q ^ 14 - 2 * q ^ 12 + 3 * q ^ 10 - 2 * q ^ 8 + 3 * q ^ 6 + q ^ 2) /
      (2 * (q ^ 8 + q ^ 6 + q ^ 4 + q ^ 2 + 1) * (q ^ 12 + 2 * q ^ 8 + 2 * q ^ 4 + 1))
    2 * (d2 * dP * s3 ^ 2 - d2 ^ 2 * s2sq) * (d3 + dP') / (dP ^ 2 * dP') -
      (1 - q ^ 2 + q ^ 4 - q ^ 6 + q ^ 8) / (1 + q ^ 4) ^ 2 =
    -((q ^ 8 - q ^ 6 - q ^ 4 - q ^ 2 + 1) * (q ^ 8 - q ^ 6 + q ^ 4 - q ^ 2 + 1) *
        (q ^ 8 + q ^ 6 + 3 * q ^ 4 + q ^ 2 + 1)) /
      ((q ^ 2 - q + 1) * (q ^ 2 + q + 1) * (q ^ 4 + 1) * (q ^ 4 - q ^ 2 + 1) ^ 2 *
        (q ^ 4 - q ^ 3 + q ^ 2 - q + 1) * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1)) := by
  intro s2sq s3
  have hqpos : 0 < q := by linarith
  set d1 : ℝ := q ^ 2 - q + 1
  set d4 : ℝ := q ^ 4 - q ^ 2 + 1
  set d5 : ℝ := q ^ 4 - q ^ 3 + q ^ 2 - q + 1
  set d8 : ℝ := q ^ 8 - q ^ 6 + q ^ 4 - q ^ 2 + 1
  have hd1_ne : d1 ≠ 0 := ne_of_gt (by
    have : 0 < q * (q - 1) + 1 := add_pos (mul_pos hqpos (sub_pos.mpr hq)) one_pos
    dsimp only [d1]; linarith)
  have hd4_ne : d4 ≠ 0 := ne_of_gt (by
    have hq2 : 1 < q ^ 2 := one_lt_pow₀ hq (by norm_num)
    have : 0 < q ^ 2 * (q ^ 2 - 1) + 1 :=
      add_pos (mul_pos (by positivity) (sub_pos.mpr hq2)) one_pos
    dsimp only [d4]; linarith)
  have hd5_ne : d5 ≠ 0 := ne_of_gt (by
    have : 0 < q ^ 3 * (q - 1) + q * (q - 1) + 1 :=
      add_pos (add_pos (mul_pos (pow_pos hqpos 3) (sub_pos.mpr hq))
        (mul_pos hqpos (sub_pos.mpr hq))) one_pos
    dsimp only [d5]; linarith)
  have hd8_ne : d8 ≠ 0 := ne_of_gt (by
    have hq2 : 1 < q ^ 2 := one_lt_pow₀ hq (by norm_num)
    have : 0 < q ^ 6 * (q ^ 2 - 1) + q ^ 2 * (q ^ 2 - 1) + 1 :=
      add_pos (add_pos (mul_pos (pow_pos hqpos 6) (sub_pos.mpr hq2))
        (mul_pos (pow_pos hqpos 2) (sub_pos.mpr hq2))) one_pos
    dsimp only [d8]; linarith)
  have hf1 : q ^ 12 + 2 * q ^ 8 + 2 * q ^ 4 + 1 =
      (q ^ 4 + 1) * d4 * (q ^ 4 + q ^ 2 + 1) := by dsimp only [d4]; ring
  have hf2 : q ^ 12 + q ^ 8 + q ^ 6 + q ^ 4 + 1 =
      d4 * (q ^ 8 + q ^ 6 + q ^ 4 + q ^ 2 + 1) := by dsimp only [d4]; ring
  have hdiff : d2 * dP * s3 ^ 2 - d2 ^ 2 * s2sq =
      d8 * (5 * q ^ 16 + 9 * q ^ 12 - 4 * q ^ 10 + 9 * q ^ 8 - 4 * q ^ 6 + 9 * q ^ 4 + 5) /
      (8 * q ^ 2 * (q ^ 4 + 1) ^ 2 * d4 ^ 2 * (q ^ 4 + q ^ 2 + 1)) := by
    dsimp only [s2sq, s3]
    rw [hd2, hdP, hf1, hf2]
    field_simp
    dsimp only [d4, d8]
    ring
  have hf3 : q ^ 10 + 1 = (q ^ 2 + 1) * d8 := by dsimp only [d8]; ring
  rw [hdiff, hd3, hdP, hdP', hf3]
  field_simp
  dsimp only [d1, d4, d5, d8]
  ring

/-- **Lemma 2.3 (Equation (2.2), `eq:q-identity1`)** of arXiv:1302.5148v2:
when `ω = -1`, `r = 1`, and `S_{0123P, 0123P} = 1`, the `(P323Q, P323Q)` component of Eq. (0.1)
simplifies to the exact rational identity Eq. (2.2). -/
theorem lemma8_omega_neg_one (B : BeginsLikeGamma G) {q : ℝ} (hq : 1 < q)
    (E : PositiveEigenvector G (q + q⁻¹)) (hdim0 : E.dim B.v0 = 1)
    (hr : E.dim B.vP = E.dim B.vQ) {S : GPA4 G}
    (hrot : S.IsRotationalEigenvector E.dim (-1)) (hlw : S.IsLowestWeight E.dim)
    (hκ : S (Loop8.ofPath4 B.p0123P B.p0123P) = 1)
    (hS2_22 : SatisfiesS2Block E 1 S B.v2 B.v2)
    (hS2_2P : SatisfiesS2Block E 1 S B.v2 B.vP)
    (hS2_PQ : SatisfiesS2Block E 1 S B.vP B.vQ) :
    -((q ^ 8 - q ^ 6 - q ^ 4 - q ^ 2 + 1) * (q ^ 8 - q ^ 6 + q ^ 4 - q ^ 2 + 1) *
        (q ^ 8 + q ^ 6 + 3 * q ^ 4 + q ^ 2 + 1)) /
      ((q ^ 2 - q + 1) * (q ^ 2 + q + 1) * (q ^ 4 + 1) * (q ^ 4 - q ^ 2 + 1) ^ 2 *
        (q ^ 4 - q ^ 3 + q ^ 2 - q + 1) * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1)) = 0 := by
  have hω : ((-1 : ℂ) ^ 2) = 1 := by norm_num
  have h6 := lemma6_omega_neg_one B hq E hdim0 hr hrot hlw hκ hS2_22 hS2_2P
  have h7 := lemma7_omega_neg_one B hq E hdim0 hr hrot hlw hκ hS2_22 hS2_2P
  rcases dims_r_eq_one B hq E hdim0 hr with ⟨hd0, hd1, hd2, hd3, hdP, _, hdP', hdQ'⟩
  have hq0 : q ≠ 0 := by linarith
  let u0R : ℝ := E.dim B.v0 * E.dim B.vP * E.dim B.v1 * E.dim B.v2 * E.dim B.v3
  let s1 : ℝ := -q ^ 4 / (1 + q ^ 2 + 2 * q ^ 4 + q ^ 6 + q ^ 8)
  let s2sq : ℝ := -(q ^ 11 + q) ^ 2 /
    (2 * (q ^ 4 + 1) * (q ^ 4 + q ^ 2 + 1) ^ 2 * (q ^ 12 + q ^ 8 + q ^ 6 + q ^ 4 + 1))
  let s3 : ℝ := (q ^ 18 + 3 * q ^ 14 - 2 * q ^ 12 + 3 * q ^ 10 - 2 * q ^ 8 + 3 * q ^ 6 + q ^ 2) /
    (2 * (q ^ 8 + q ^ 6 + q ^ 4 + q ^ 2 + 1) * (q ^ 12 + 2 * q ^ 8 + 2 * q ^ 4 + 1))
  let u1R : ℝ := E.dim B.v2 ^ 2 * E.dim B.v3 ^ 2 * E.dim B.vP * s1
  let u2sqR : ℝ := E.dim B.v2 ^ 3 * E.dim B.vP ^ 3 * E.dim B.v3 ^ 4 * s2sq
  let u3R : ℝ := E.dim B.v2 * E.dim B.vP ^ 2 * E.dim B.v3 ^ 2 * s3
  have hu0 : S.toLopsided E.dim (Loop8.ofPath4 B.p0123P B.p0123P) = (u0R : ℂ) := by
    rw [u0_eq B E S, hκ, mul_one]
  have hu1 : S.toLopsided E.dim (Loop8.ofPath4 B.p23P32 B.p23P32) = (u1R : ℂ) := by
    rw [u1_eq B E S, h6.left, ← Complex.ofReal_mul]
  have hu3 : S.toLopsided E.dim (Loop8.ofPath4 B.p23P3P B.p23P3P) = (u3R : ℂ) := by
    rw [u3_eq B E S, h7, ← Complex.ofReal_mul]
  have hu2sq : S.toLopsided E.dim (Loop8.ofPath4 B.p2323P B.p23P3P) ^ 2 = (u2sqR : ℂ) := by
    rw [u2_eq B E S, mul_pow, h6.right, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    congr 1; congr 1
    have h2Ppos : 0 ≤ E.dim B.v2 * E.dim B.vP := le_of_lt (mul_pos (E.pos B.v2) (E.pos B.vP))
    rw [mul_pow, Real.sq_sqrt h2Ppos]; ring
  have hPQ := eq_P323Q_P323Q B hq E hdim0 hω hrot hlw hS2_PQ
  dsimp only at hPQ
  set u2 : ℂ := S.toLopsided E.dim (Loop8.ofPath4 B.p2323P B.p23P3P)
  rw [hu0, hu1, hu3] at hPQ
  have hp1 : (-(-1 : ℂ) * u2 - -1 * (u3R : ℂ)) * (-u2 - -1 * (u3R : ℂ)) =
      (u3R : ℂ) ^ 2 - u2 ^ 2 := by ring
  have hp2 : (-(u0R : ℂ) + -1 * (u1R : ℂ) + -1 * u2 + -1 * (u3R : ℂ)) *
      (-(u0R : ℂ) + -1 * (u1R : ℂ) + u2 + -1 * (u3R : ℂ)) =
      ((u0R : ℂ) + (u1R : ℂ) + (u3R : ℂ)) ^ 2 - u2 ^ 2 := by ring
  have hp3 : ((-1 : ℂ) * u2 + -1 * (u3R : ℂ)) * (u2 + -1 * (u3R : ℂ)) =
      (u3R : ℂ) ^ 2 - u2 ^ 2 := by ring
  have hp4 : ((u0R : ℂ) - -1 * (u1R : ℂ) - -1 * u2 - -1 * (u3R : ℂ)) *
      ((u0R : ℂ) - -1 * (u1R : ℂ) - u2 - -1 * (u3R : ℂ)) =
      ((u0R : ℂ) + (u1R : ℂ) + (u3R : ℂ)) ^ 2 - u2 ^ 2 := by ring
  have hp0 : ((u0R : ℂ) - -1 * (u1R : ℂ)) ^ 2 = ((u0R : ℂ) + (u1R : ℂ)) ^ 2 := by ring
  rw [hp0, hp1, hp2, hp3, hp4, hu2sq] at hPQ
  simp only [sub_self, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one, one_mul] at hPQ
  have hreal :
      (u0R + u1R) ^ 2 / (E.dim B.vP * E.dim B.vQ * E.dim B.v2 * E.dim B.v3 ^ 2) +
        (u3R ^ 2 - u2sqR) / (E.dim B.vP ^ 2 * E.dim B.vQ * E.dim B.v3 ^ 2) +
        ((u0R + u1R + u3R) ^ 2 - u2sqR) / (E.dim B.vP * E.dim B.vQ ^ 2 * E.dim B.v3 ^ 2) +
        (u3R ^ 2 - u2sqR) / (E.dim B.vP ^ 2 * E.dim B.vQ * E.dim B.vP' * E.dim B.v3) +
        ((u0R + u1R + u3R) ^ 2 - u2sqR) /
          (E.dim B.vP * E.dim B.vQ ^ 2 * E.dim B.v3 * E.dim B.vQ') =
      E.dim B.vP * E.dim B.vQ * E.dim B.v2 * E.dim B.v3 ^ 2 *
        ((1 - q ^ 2 + q ^ 4 - q ^ 6 + q ^ 8) / (1 + q ^ 4) ^ 2) := by
    apply Complex.ofReal_injective
    push_cast at hPQ ⊢
    exact hPQ
  have hu01 : u0R + u1R = 0 := by
    dsimp only [u0R, u1R, s1]
    rw [hd0, hd1, hd2, hd3, hdP]
    have hqpos : 0 < q := by linarith
    have h1 : 1 + q ^ 2 + 2 * q ^ 4 + q ^ 6 + q ^ 8 ≠ 0 := by positivity
    field_simp [hq0, h1]
    ring
  have hred :
      2 * (E.dim B.v2 * E.dim B.vP * s3 ^ 2 - E.dim B.v2 ^ 2 * s2sq) *
        (E.dim B.v3 + E.dim B.vP') / (E.dim B.vP ^ 2 * E.dim B.vP') -
      (1 - q ^ 2 + q ^ 4 - q ^ 6 + q ^ 8) / (1 + q ^ 4) ^ 2 = 0 := by
    have hQeq : E.dim B.vQ = E.dim B.vP := hr.symm
    have hQ'eq : E.dim B.vQ' = E.dim B.vP' := by rw [hdQ', hdP']
    rw [hu01, zero_add, zero_pow two_ne_zero, zero_div, zero_add, hQeq, hQ'eq] at hreal
    have hdiv := congrArg (fun x ↦ (x - E.dim B.vP * E.dim B.vP * E.dim B.v2 * E.dim B.v3 ^ 2 *
      ((1 - q ^ 2 + q ^ 4 - q ^ 6 + q ^ 8) / (1 + q ^ 4) ^ 2)) /
      (E.dim B.vP * E.dim B.vP * E.dim B.v2 * E.dim B.v3 ^ 2)) hreal
    rw [sub_self, zero_div] at hdiv
    rw [← hdiv]
    dsimp only [u2sqR, u3R]
    field_simp [ne_of_gt (E.pos B.vP), ne_of_gt (E.pos B.v2), ne_of_gt (E.pos B.v3),
      ne_of_gt (E.pos B.vP')]
    ring
  rw [← lemma8_rat_identity hq hd2 hd3 hdP hdP']
  exact hred

end Lemmas678

section Lemma9

/-- **Lemma 2.4 (part 1)** of arXiv:1302.5148v2:
every factor in Equation (2.2) other than `q^8 - q^6 - q^4 - q^2 + 1` is strictly positive for
`q > 1`. -/
theorem lemma9_other_factors_pos {q : ℝ} (hq : 1 < q) :
    0 < q ^ 8 - q ^ 6 + q ^ 4 - q ^ 2 + 1 ∧
    0 < q ^ 8 + q ^ 6 + 3 * q ^ 4 + q ^ 2 + 1 ∧
    0 < q ^ 2 - q + 1 ∧
    0 < q ^ 2 + q + 1 ∧
    0 < q ^ 4 + 1 ∧
    0 < q ^ 4 - q ^ 2 + 1 ∧
    0 < q ^ 4 - q ^ 3 + q ^ 2 - q + 1 ∧
    0 < q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by
  have hqpos : 0 < q := by linarith
  have hq2 : 1 < q ^ 2 := by nlinarith
  refine ⟨?_, by positivity, by nlinarith, by positivity, by positivity, by nlinarith, ?_,
    by positivity⟩
  · have : 0 < q ^ 6 * (q ^ 2 - 1) + q ^ 2 * (q ^ 2 - 1) + 1 := by
      have h6 : 0 < q ^ 6 := by positivity
      have h2' : 0 < q ^ 2 := by positivity
      nlinarith
    linarith
  · have : 0 < q ^ 3 * (q - 1) + q * (q - 1) + 1 := by
      have h3 : 0 < q ^ 3 := by positivity
      nlinarith
    linarith

/-- **Lemma 2.4 (part 2)**: Equation (2.2) for `q > 1` implies `q^8 - q^6 - q^4 - q^2 + 1 = 0`. -/
theorem lemma9_haagerup_poly_eq_zero {q : ℝ} (hq : 1 < q)
    (heq : -((q ^ 8 - q ^ 6 - q ^ 4 - q ^ 2 + 1) * (q ^ 8 - q ^ 6 + q ^ 4 - q ^ 2 + 1) *
        (q ^ 8 + q ^ 6 + 3 * q ^ 4 + q ^ 2 + 1)) /
      ((q ^ 2 - q + 1) * (q ^ 2 + q + 1) * (q ^ 4 + 1) * (q ^ 4 - q ^ 2 + 1) ^ 2 *
        (q ^ 4 - q ^ 3 + q ^ 2 - q + 1) * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1)) = 0) :
    q ^ 8 - q ^ 6 - q ^ 4 - q ^ 2 + 1 = 0 := by
  rcases lemma9_other_factors_pos hq with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hden : (q ^ 2 - q + 1) * (q ^ 2 + q + 1) * (q ^ 4 + 1) * (q ^ 4 - q ^ 2 + 1) ^ 2 *
      (q ^ 4 - q ^ 3 + q ^ 2 - q + 1) * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) ≠ 0 := by positivity
  have hnum := (div_eq_zero_iff.mp heq).resolve_right hden
  have hnum' : (q ^ 8 - q ^ 6 - q ^ 4 - q ^ 2 + 1) * (q ^ 8 - q ^ 6 + q ^ 4 - q ^ 2 + 1) *
      (q ^ 8 + q ^ 6 + 3 * q ^ 4 + q ^ 2 + 1) = 0 := by linarith
  have hrest : (q ^ 8 - q ^ 6 + q ^ 4 - q ^ 2 + 1) *
      (q ^ 8 + q ^ 6 + 3 * q ^ 4 + q ^ 2 + 1) ≠ 0 := ne_of_gt (mul_pos h1 h2)
  rw [mul_assoc] at hnum'
  exact (mul_eq_zero.mp hnum').resolve_right hrest

/-- **Lemma 2.4 (part 3)**: any `q > 1` with `q^8 - q^6 - q^4 - q^2 + 1 = 0` has Haagerup index
`q^2 + 2 + q^(-2) = (q + q⁻¹)^2 = (5 + √13) / 2`. -/
theorem lemma9_index_eq {q : ℝ} (hq : 1 < q) (hpoly : q ^ 8 - q ^ 6 - q ^ 4 - q ^ 2 + 1 = 0) :
    q ^ 2 + 2 + q ^ (-2 : ℤ) = (5 + Real.sqrt 13) / 2 ∧
    (q + q⁻¹) ^ 2 = (5 + Real.sqrt 13) / 2 := by
  have hq0 : q ≠ 0 := by linarith
  have hqpos : 0 < q := by linarith
  let x : ℝ := q ^ 2 + (q ^ 2)⁻¹
  have hx_gt : 2 < x := by
    have hsq : 0 < (q ^ 2 - 1) ^ 2 := by nlinarith
    have hq2pos : 0 < q ^ 2 := by positivity
    have hmul : (q ^ 2 - 1) ^ 2 = q ^ 2 * (x - 2) := by
      dsimp only [x]; field_simp [hq0]; ring
    nlinarith
  have hx_eq : x ^ 2 - x - 3 = 0 := by
    have hmul : q ^ 4 * (x ^ 2 - x - 3) = q ^ 8 - q ^ 6 - q ^ 4 - q ^ 2 + 1 := by
      dsimp only [x]; field_simp [hq0]; ring
    rw [hpoly] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 4 hq0)
  have hsq13 : (2 * x - 1) ^ 2 = 13 := by nlinarith
  have h2x_pos : 0 ≤ 2 * x - 1 := by linarith
  have hsqrt : 2 * x - 1 = Real.sqrt 13 := by
    rw [← hsq13, Real.sqrt_sq h2x_pos]
  have hx_val : x = (1 + Real.sqrt 13) / 2 := by linarith
  have h1 : q ^ 2 + 2 + q ^ (-2 : ℤ) = (5 + Real.sqrt 13) / 2 := by
    rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]
    dsimp only [x] at hx_val
    linarith
  have h2 : (q + q⁻¹) ^ 2 = (5 + Real.sqrt 13) / 2 := by
    have : (q + q⁻¹) ^ 2 = x + 2 := by dsimp only [x]; field_simp [hq0]; ring
    linarith
  exact ⟨h1, h2⟩

/-- Construct the real root `q₀ > 1` of `q^8 - q^6 - q^4 - q^2 + 1` with
`q₀^2 + q₀^(-2) = (1 + √13) / 2`. -/
private lemma haagerup_root_exists :
    ∃ q₀ : ℝ, 1 < q₀ ∧ q₀ ^ 8 - q₀ ^ 6 - q₀ ^ 4 - q₀ ^ 2 + 1 = 0 ∧
      q₀ ^ 2 + (q₀ ^ 2)⁻¹ = (1 + Real.sqrt 13) / 2 := by
  let y₀ : ℝ := (1 + Real.sqrt 13) / 2
  have hsq13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have h3lt : (3 : ℝ) < Real.sqrt 13 := by
    rw [show (3 : ℝ) = Real.sqrt 9 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hy₀_gt2 : 2 < y₀ := by dsimp only [y₀]; linarith
  have hy₀_eq : y₀ ^ 2 - y₀ - 3 = 0 := by dsimp only [y₀]; nlinarith [hsq13]
  have hdisc_pos : 0 < y₀ ^ 2 - 4 := by nlinarith
  let t₀ : ℝ := (y₀ + Real.sqrt (y₀ ^ 2 - 4)) / 2
  have ht₀_gt1 : 1 < t₀ := by
    have : 0 < Real.sqrt (y₀ ^ 2 - 4) := Real.sqrt_pos.mpr hdisc_pos
    dsimp only [t₀]; linarith
  have ht₀_eq : t₀ ^ 2 - y₀ * t₀ + 1 = 0 := by
    have hsq : Real.sqrt (y₀ ^ 2 - 4) ^ 2 = y₀ ^ 2 - 4 := Real.sq_sqrt (le_of_lt hdisc_pos)
    dsimp only [t₀]; nlinarith [hsq]
  let q₀ : ℝ := Real.sqrt t₀
  have hq₀_sq : q₀ ^ 2 = t₀ := Real.sq_sqrt (by linarith)
  have hq₀_gt1 : 1 < q₀ := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) ht₀_gt1
  have hq₀_poly : q₀ ^ 8 - q₀ ^ 6 - q₀ ^ 4 - q₀ ^ 2 + 1 = 0 := by
    have h1 : q₀ ^ 4 - y₀ * q₀ ^ 2 + 1 = 0 := by
      rw [show q₀ ^ 4 = (q₀ ^ 2) ^ 2 by ring, hq₀_sq]; exact ht₀_eq
    have h2 : q₀ ^ 8 - q₀ ^ 6 - q₀ ^ 4 - q₀ ^ 2 + 1 =
        (q₀ ^ 4 - y₀ * q₀ ^ 2 + 1) * (q₀ ^ 4 + (y₀ - 1) * q₀ ^ 2 + 1) +
        (y₀ ^ 2 - y₀ - 3) * q₀ ^ 4 := by ring
    rw [h2, h1, hy₀_eq]; ring
  have hq₀_y : q₀ ^ 2 + (q₀ ^ 2)⁻¹ = y₀ := by
    have htne : t₀ ≠ 0 := by linarith
    rw [hq₀_sq]; field_simp [htne]; linarith [ht₀_eq]
  exact ⟨q₀, hq₀_gt1, hq₀_poly, hq₀_y⟩

/-- Exact characterization of the four real roots `{± q₀, ± q₀⁻¹}` of
`q^8 - q^6 - q^4 - q^2 + 1`. -/
private lemma haagerup_poly_roots_iff {q₀ : ℝ} (hq₀_gt1 : 1 < q₀)
    (hq₀_poly : q₀ ^ 8 - q₀ ^ 6 - q₀ ^ 4 - q₀ ^ 2 + 1 = 0)
    (hq₀_y : q₀ ^ 2 + (q₀ ^ 2)⁻¹ = (1 + Real.sqrt 13) / 2) (q : ℝ) :
    q ^ 8 - q ^ 6 - q ^ 4 - q ^ 2 + 1 = 0 ↔
      q = q₀ ∨ q = -q₀ ∨ q = q₀⁻¹ ∨ q = -q₀⁻¹ := by
  have hq₀_ne : q₀ ≠ 0 := by linarith
  let y₀ : ℝ := (1 + Real.sqrt 13) / 2
  have hsq13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hy₀_eq : y₀ ^ 2 - y₀ - 3 = 0 := by dsimp only [y₀]; nlinarith [hsq13]
  have hy₀_gt2 : 2 < y₀ := by
    have hq2pos : 0 < q₀ ^ 2 := by positivity
    have hsq : 0 < (q₀ ^ 2 - 1) ^ 2 := by nlinarith
    have hmul : (q₀ ^ 2 - 1) ^ 2 = q₀ ^ 2 * (y₀ - 2) := by
      dsimp only [y₀]; rw [← hq₀_y]; field_simp [hq₀_ne]; ring
    nlinarith
  constructor
  · intro hp
    have hqne : q ≠ 0 := by intro h0; subst h0; norm_num at hp
    let y : ℝ := q ^ 2 + (q ^ 2)⁻¹
    have hy_ge2 : 2 ≤ y := by
      have hq2pos : 0 < q ^ 2 := by positivity
      have : (q ^ 2 - 1) ^ 2 = q ^ 2 * (y - 2) := by dsimp only [y]; field_simp [hqne]; ring
      nlinarith [sq_nonneg (q ^ 2 - 1)]
    have hy_eq : y ^ 2 - y - 3 = 0 := by
      have hmul : q ^ 4 * (y ^ 2 - y - 3) = q ^ 8 - q ^ 6 - q ^ 4 - q ^ 2 + 1 := by
        dsimp only [y]; field_simp [hqne]; ring
      rw [hp] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 4 hqne)
    have hy_val : y = y₀ := by
      have hfac : (y - y₀) * (y + y₀ - 1) = 0 := by linarith [hy_eq, hy₀_eq]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (by linarith))
    have ht_eq : (q ^ 2 - q₀ ^ 2) * (q ^ 2 - (q₀ ^ 2)⁻¹) = 0 := by
      have hmul : q ^ 2 * ((q ^ 2 - q₀ ^ 2) * (q ^ 2 - (q₀ ^ 2)⁻¹)) =
          q ^ 2 * (q ^ 2 * (y - y₀)) := by
        dsimp only [y, y₀]; rw [← hq₀_y]; field_simp [hqne, hq₀_ne]; ring
      rw [hy_val, sub_self, mul_zero, mul_zero] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hqne)
    rcases mul_eq_zero.mp ht_eq with h1 | h2
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h1) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · have hsq : q ^ 2 = (q₀⁻¹) ^ 2 := by rw [inv_pow]; linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact hq₀_poly
    · calc (-q₀) ^ 8 - (-q₀) ^ 6 - (-q₀) ^ 4 - (-q₀) ^ 2 + 1
          = q₀ ^ 8 - q₀ ^ 6 - q₀ ^ 4 - q₀ ^ 2 + 1 := by ring
        _ = 0 := hq₀_poly
    · have : q₀ ^ 8 * ((q₀⁻¹) ^ 8 - (q₀⁻¹) ^ 6 - (q₀⁻¹) ^ 4 - (q₀⁻¹) ^ 2 + 1) =
          q₀ ^ 8 - q₀ ^ 6 - q₀ ^ 4 - q₀ ^ 2 + 1 := by field_simp [hq₀_ne]; ring
      rw [hq₀_poly] at this
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 8 hq₀_ne)
    · have : q₀ ^ 8 * ((-q₀⁻¹) ^ 8 - (-q₀⁻¹) ^ 6 - (-q₀⁻¹) ^ 4 - (-q₀⁻¹) ^ 2 + 1) =
          q₀ ^ 8 - q₀ ^ 6 - q₀ ^ 4 - q₀ ^ 2 + 1 := by field_simp [hq₀_ne]; ring
      rw [hq₀_poly] at this
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 8 hq₀_ne)

/-- Numerical bracket `1.31228 < q₀ < 1.31229` from monotonicity of `a ↦ a^2 + a^(-2)` on
`(1, ∞)`. -/
private lemma haagerup_root_bounds {q₀ : ℝ} (hq₀_gt1 : 1 < q₀)
    (hq₀_y : q₀ ^ 2 + (q₀ ^ 2)⁻¹ = (1 + Real.sqrt 13) / 2) :
    1.31228 < q₀ ∧ q₀ < 1.31229 := by
  let y₀ : ℝ := (1 + Real.sqrt 13) / 2
  have hsq13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hy₀_eq : y₀ ^ 2 - y₀ - 3 = 0 := by dsimp only [y₀]; nlinarith [hsq13]
  have hy₀_gt2 : 2 < y₀ := by
    have h3lt : (3 : ℝ) < Real.sqrt 13 := by
      rw [show (3 : ℝ) = Real.sqrt 9 by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    dsimp only [y₀]; linarith
  have hy_mono : ∀ {a b : ℝ}, 1 < a → a < b → a ^ 2 + (a ^ 2)⁻¹ < b ^ 2 + (b ^ 2)⁻¹ := by
    intro a b ha hab
    have ha0 : a ≠ 0 := by linarith
    have hb0 : b ≠ 0 := by linarith
    have hdiff : (b ^ 2 + (b ^ 2)⁻¹) - (a ^ 2 + (a ^ 2)⁻¹) =
        (b ^ 2 - a ^ 2) * (a ^ 2 * b ^ 2 - 1) / (a ^ 2 * b ^ 2) := by
      field_simp [ha0, hb0]; ring
    have h1 : 0 < b ^ 2 - a ^ 2 := by nlinarith
    have ha2 : 1 < a ^ 2 := by nlinarith
    have hb2 : 1 < b ^ 2 := by nlinarith
    have h2 : 0 < a ^ 2 * b ^ 2 - 1 := by nlinarith
    have h3 : 0 < a ^ 2 * b ^ 2 := by positivity
    have : 0 < (b ^ 2 - a ^ 2) * (a ^ 2 * b ^ 2 - 1) / (a ^ 2 * b ^ 2) := by positivity
    linarith
  constructor
  · by_contra hle
    push Not at hle
    have hyle : y₀ ≤ (1.31228 : ℝ) ^ 2 + ((1.31228 : ℝ) ^ 2)⁻¹ := by
      dsimp only [y₀]
      rcases eq_or_lt_of_le hle with h | hlt
      · rw [← hq₀_y, h]
      · rw [← hq₀_y]; exact le_of_lt (hy_mono hq₀_gt1 hlt)
    have hval : ((1.31228 : ℝ) ^ 2 + ((1.31228 : ℝ) ^ 2)⁻¹) ^ 2 -
        ((1.31228 : ℝ) ^ 2 + ((1.31228 : ℝ) ^ 2)⁻¹) - 3 < 0 := by norm_num
    nlinarith [hy₀_eq, hy₀_gt2]
  · by_contra hge
    push Not at hge
    have hyge : (1.31229 : ℝ) ^ 2 + ((1.31229 : ℝ) ^ 2)⁻¹ ≤ y₀ := by
      dsimp only [y₀]
      rcases eq_or_lt_of_le hge with h | hlt
      · rw [← hq₀_y, h]
      · rw [← hq₀_y]; exact le_of_lt (hy_mono (by norm_num) hlt)
    have hval : 0 < ((1.31229 : ℝ) ^ 2 + ((1.31229 : ℝ) ^ 2)⁻¹) ^ 2 -
        ((1.31229 : ℝ) ^ 2 + ((1.31229 : ℝ) ^ 2)⁻¹) - 3 := by norm_num
    nlinarith [hy₀_eq, hy₀_gt2]

/-- **Lemma 2.4 (part 4)**: `q^8 - q^6 - q^4 - q^2 + 1` has a unique real root `q₀ > 1`, satisfying
`1.31228 < q₀ < 1.31229`, and its exact set of real roots is `{± q₀, ± q₀⁻¹}`. -/
theorem lemma9_four_real_roots :
    ∃! q₀ : ℝ, 1 < q₀ ∧ q₀ ^ 8 - q₀ ^ 6 - q₀ ^ 4 - q₀ ^ 2 + 1 = 0 ∧
      1.31228 < q₀ ∧ q₀ < 1.31229 ∧
      ∀ q : ℝ, q ^ 8 - q ^ 6 - q ^ 4 - q ^ 2 + 1 = 0 ↔
        q = q₀ ∨ q = -q₀ ∨ q = q₀⁻¹ ∨ q = -q₀⁻¹ := by
  rcases haagerup_root_exists with ⟨q₀, hq₀_gt1, hq₀_poly, hq₀_y⟩
  have hroots := haagerup_poly_roots_iff hq₀_gt1 hq₀_poly hq₀_y
  rcases haagerup_root_bounds hq₀_gt1 hq₀_y with ⟨hlo, hhi⟩
  refine ⟨q₀, ⟨hq₀_gt1, hq₀_poly, hlo, hhi, hroots⟩, ?_⟩
  intro q' ⟨hq'1, hq'p, _, _, _⟩
  rcases (hroots q').mp hq'p with rfl | rfl | rfl | rfl
  · rfl
  · linarith
  · have : q₀⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq₀_gt1
    linarith
  · have : 0 < q₀⁻¹ := inv_pos.mpr (by linarith)
    linarith

end Lemma9

section Section2Summary

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]

/-- Negating a 4-box preserves rotational eigenvectors, lowest weight, and Eq. (0.1) when
`r = 1`. -/
private lemma neg_GPA4_preserves {δ : ℝ} (E : PositiveEigenvector G δ) {ω : ℂ} {S : GPA4 G}
    (hrot : S.IsRotationalEigenvector E.dim ω) (hlw : S.IsLowestWeight E.dim) :
    ((-S : GPA4 G).IsRotationalEigenvector E.dim ω) ∧
    ((-S : GPA4 G).IsLowestWeight E.dim) ∧
    (∀ a b, SatisfiesS2Block E 1 S a b → SatisfiesS2Block E 1 (-S : GPA4 G) a b) := by
  refine ⟨hrot.neg, hlw.neg, ?_⟩
  intro a b hS2
  have hmat : (-S : GPA4 G).toMatrix a b = -(S.toMatrix a b) := by
    ext p q; simp [GPA4.toMatrix_apply]
  -- Unfold `SatisfiesS2Block` at `-S` with `r = 1`.
  change (-S : GPA4 G).toMatrix a b * (-S : GPA4 G).toMatrix a b =
    ((1 - (1 : ℝ) : ℝ) : ℂ) • (-S : GPA4 G).toMatrix a b + ((1 : ℝ) : ℂ) • jw4Matrix E a b
  rw [hmat, neg_mul_neg]
  have hS2' : S.toMatrix a b * S.toMatrix a b =
      ((1 - (1 : ℝ) : ℝ) : ℂ) • S.toMatrix a b + ((1 : ℝ) : ℂ) • jw4Matrix E a b := hS2
  simpa [sub_self] using hS2'

/-- **Section 2 conclusion** of arXiv:1302.5148v2 (without assuming `κ = 1`):
when `ω = -1` and `r = 1`, Lemma 1.5 and Lemmas 2.1 through 2.4 force
`q^8 - q^6 - q^4 - q^2 + 1 = 0` and `(q + q⁻¹)^2 = (5 + √13) / 2`. -/
theorem omega_neg_one_forces_haagerup (B : BeginsLikeGamma G) {q : ℝ} (hq : 1 < q)
    (E : PositiveEigenvector G (q + q⁻¹)) (hdim0 : E.dim B.v0 = 1)
    (hr : E.dim B.vP = E.dim B.vQ) {S : GPA4 G}
    (hrot : S.IsRotationalEigenvector E.dim (-1)) (hlw : S.IsLowestWeight E.dim)
    (hS2_0P : SatisfiesS2Block E 1 S B.v0 B.vP)
    (hS2_22 : SatisfiesS2Block E 1 S B.v2 B.v2)
    (hS2_2P : SatisfiesS2Block E 1 S B.v2 B.vP)
    (hS2_PQ : SatisfiesS2Block E 1 S B.vP B.vQ) :
    q ^ 8 - q ^ 6 - q ^ 4 - q ^ 2 + 1 = 0 ∧
    (q + q⁻¹) ^ 2 = (5 + Real.sqrt 13) / 2 := by
  have hpoly : q ^ 8 - q ^ 6 - q ^ 4 - q ^ 2 + 1 = 0 := by
    rcases lemma5_S_0123P B hq E hS2_0P with hκ | hκ
    · exact lemma9_haagerup_poly_eq_zero hq
        (lemma8_omega_neg_one B hq E hdim0 hr hrot hlw hκ hS2_22 hS2_2P hS2_PQ)
    · rcases neg_GPA4_preserves E hrot hlw with ⟨hrot', hlw', hS2'⟩
      have hκ' : (-S : GPA4 G) (Loop8.ofPath4 B.p0123P B.p0123P) = 1 := by
        -- Negation of a 4-box is pointwise.
        change -(S (Loop8.ofPath4 B.p0123P B.p0123P)) = 1
        rw [hκ]; norm_num
      exact lemma9_haagerup_poly_eq_zero hq
        (lemma8_omega_neg_one B hq E hdim0 hr hrot' hlw' hκ'
          (hS2' _ _ hS2_22) (hS2' _ _ hS2_2P) (hS2' _ _ hS2_PQ))
  exact ⟨hpoly, (lemma9_index_eq hq hpoly).right⟩

end Section2Summary

end Papers.arxiv_1302_5148
