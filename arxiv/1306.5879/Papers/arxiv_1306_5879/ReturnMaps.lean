module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Pourbarat, "Stable intersection of
   middle-$\alpha$ Cantor sets", arXiv:1306.5879 (v2), https://arxiv.org/abs/1306.5879. Original
   paper copyright (c) 2013 M. Pourbarat, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.RealVectorSpace
public import Mathlib.Topology.Order.Real
import Mathlib.Tactic

/-!
# Return Maps, Parameter Bounds, and Vertical Slices

This module formalizes the parameters, rational enclosures, transferred renormalization
operators, return maps, compact region $\mathcal{L}$, and vertical slices from Section 4 of
M. Pourbarat, *Stable intersection of middle-$\alpha$ Cantor sets* (`arXiv:1306.5879v2`),
in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_1306_5879.gammaParam`, `pParam`, `qParam`, `alphaParam`, `betaParam`,
  `s1Param`, `s2Param`, `sCritParam`, `sStar`, `delta1Param`, `delta2Param`: concrete Cantor and
  renormalization parameters.
* `Papers.arxiv_1306_5879.pParam_bounds`, `qParam_bounds`, `one_div_qParam_pow_39_bounds`,
  `thickness_denom_bounds`, `sParam_chain_bounds`: rational enclosures by binary squaring.
* `Papers.arxiv_1306_5879.renormLeft`, `renormRight`, `returnShift`, `returnMap`,
  `renormRightWord_renormLeftWord_eq`, `returnMap_eq_proj`: transferred operators $(*)$ and
  vertical-line return maps $(**)$.
* `Papers.arxiv_1306_5879.deltaBox`, `deltaTri1`, `deltaTri2`, `recurrentSetL`,
  `isCompact_recurrentSetL`, `sliceIMinus`, `sliceIPlus`, `openSliceTarget`,
  `mem_interior_recurrentSetL_and_slice_of_mem_openSliceTarget`,
  `sCritParam_zero_mem_interior_recurrentSetL`: $\mathcal{L}$ and vertical slices.

## Source correspondence

* Section 4 (`H.tex`, lines 428–452): parameters $\gamma, p, q, s_1, s_2$, thickness product, and
  bounds.
* Section 4 (`H.tex`, lines 438–503, Proposition 2): operators $T_0, T_1, T'_0, T'_1$, relations
  (i)–(ii), and return maps $T_s(t) = p^{31} t + a_s$.
* Section 4 (`H.tex`, lines 446–465, 513–524): $\mathcal{L}$, recurrence, and vertical slices
  $I_s^\pm$.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_1306_5879

/-! ### Concrete parameters, algebraic identities, and rational bounds -/

/-- Base ratio $\gamma = 10321 / 10000$. -/
noncomputable def gammaParam : ℝ := 10321 / 10000
/-- Left Cantor expansion rate $p = \gamma^{40}$. -/
noncomputable def pParam : ℝ := gammaParam ^ 40
/-- Right Cantor expansion rate $q = \gamma^{31}$. -/
noncomputable def qParam : ℝ := gammaParam ^ 31
/-- Central gap ratio $\alpha = 1 - 2 / p$. -/
noncomputable def alphaParam : ℝ := 1 - 2 / pParam
/-- Central gap ratio $\beta = 1 - 2 / q$. -/
noncomputable def betaParam : ℝ := 1 - 2 / qParam
/-- Lower transition slope $s_1$. -/
noncomputable def s1Param : ℝ :=
  (1 / pParam) / (1 - 2 / qParam + 2 * (1 - 1 / qParam) / qParam ^ 39)
/-- Upper transition slope $s_2$. -/
noncomputable def s2Param : ℝ :=
  (1 - 2 / pParam) / (1 / qParam - 2 * (1 - 1 / qParam) / qParam ^ 39)
/-- Critical slope $s_{\mathrm{crit}} = \frac{q(p - 1)}{p(q - 1)}$. -/
noncomputable def sCritParam : ℝ := qParam * (pParam - 1) / (pParam * (qParam - 1))
/-- Rescaled slope coordinate $s^* = \frac{p(q - 1)}{q(p - 1)} s$. -/
noncomputable def sStar (s : ℝ) : ℝ := pParam * (qParam - 1) / (qParam * (pParam - 1)) * s
/-- Lower rescaled slope bound $\delta_1 = s_1^*$. -/
noncomputable def delta1Param : ℝ := sStar s1Param
/-- Upper rescaled slope bound $\delta_2 = s_2^*$. -/
noncomputable def delta2Param : ℝ := sStar s2Param

theorem gammaParam_def : gammaParam = 10321 / 10000 := rfl
theorem pParam_def : pParam = gammaParam ^ 40 := rfl
theorem qParam_def : qParam = gammaParam ^ 31 := rfl
theorem alphaParam_def : alphaParam = 1 - 2 / pParam := rfl
theorem betaParam_def : betaParam = 1 - 2 / qParam := rfl
theorem s1Param_def :
    s1Param = (1 / pParam) / (1 - 2 / qParam + 2 * (1 - 1 / qParam) / qParam ^ 39) := rfl
theorem s2Param_def :
    s2Param = (1 - 2 / pParam) / (1 / qParam - 2 * (1 - 1 / qParam) / qParam ^ 39) := rfl
theorem sCritParam_def : sCritParam = qParam * (pParam - 1) / (pParam * (qParam - 1)) := rfl
theorem sStar_def (s : ℝ) : sStar s = pParam * (qParam - 1) / (qParam * (pParam - 1)) * s := rfl
theorem delta1Param_def : delta1Param = sStar s1Param := rfl
theorem delta2Param_def : delta2Param = sStar s2Param := rfl

@[simp, grind =] theorem sStar_zero : sStar 0 = 0 := by simp [sStar]
theorem gammaParam_pos : 0 < gammaParam := by rw [gammaParam_def]; norm_num
theorem one_lt_gammaParam : 1 < gammaParam := by rw [gammaParam_def]; norm_num
theorem gammaParam_ne_zero : gammaParam ≠ 0 := gammaParam_pos.ne'

/-- Exact commensurability relation $p^{31} = q^{40}$. -/
theorem pParam_pow_31_eq_qParam_pow_40 : pParam ^ 31 = qParam ^ 40 := by
  rw [pParam_def, qParam_def, ← pow_mul, ← pow_mul]

/-- Exact ratio identity $p^7 / q^9 = \gamma$. -/
theorem pParam_pow_7_div_qParam_pow_9 : pParam ^ 7 / qParam ^ 9 = gammaParam := by
  rw [pParam_def, qParam_def, ← pow_mul, ← pow_mul, show (40 : ℕ) * 7 = 31 * 9 + 1 by norm_num,
    pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero _ gammaParam_ne_zero)]

/-- Exact ratio identity $p^{24} / q^{31} = \gamma^{-1}$. -/
theorem pParam_pow_24_div_qParam_pow_31 : pParam ^ 24 / qParam ^ 31 = gammaParam⁻¹ := by
  rw [pParam_def, qParam_def, ← pow_mul, ← pow_mul]
  have h1 : gammaParam ^ (40 * 24) * gammaParam = gammaParam ^ (31 * 31) := by
    rw [← pow_succ]
  have h2 : gammaParam ^ (31 * 31) ≠ 0 := pow_ne_zero _ gammaParam_ne_zero
  calc gammaParam ^ (40 * 24) / gammaParam ^ (31 * 31)
      = (gammaParam ^ (40 * 24) * gammaParam) / (gammaParam ^ (31 * 31) * gammaParam) :=
        (mul_div_mul_right _ _ gammaParam_ne_zero).symm
    _ = gammaParam ^ (31 * 31) / (gammaParam ^ (31 * 31) * gammaParam) := by rw [h1]
    _ = gammaParam⁻¹ := by
        rw [div_mul_eq_div_div, div_self h2, one_div]

/-- Exact ratio identity $p^{28} / q^{36} = \gamma^4$. -/
theorem pParam_pow_28_div_qParam_pow_36 : pParam ^ 28 / qParam ^ 36 = gammaParam ^ 4 := by
  rw [pParam_def, qParam_def, ← pow_mul, ← pow_mul, show (40 : ℕ) * 28 = 31 * 36 + 4 by norm_num,
    pow_add, mul_div_cancel_left₀ _ (pow_ne_zero _ gammaParam_ne_zero)]

theorem gammaParam_pow_two_bounds :
    665769 / 625000 < gammaParam ^ 2 ∧ gammaParam ^ 2 < 53261521 / 50000000 := by
  rw [gammaParam_def]; norm_num

private theorem pow_two_enclosure {x a b c d : ℝ} (ha : 0 < a) (hlo : a < x) (hhi : x < b)
    (hc : c < a ^ 2) (hd : b ^ 2 < d) : c < x ^ 2 ∧ x ^ 2 < d :=
  ⟨hc.trans (sq_lt_sq' (by linarith) hlo), (sq_lt_sq' (by linarith) hhi).trans hd⟩

theorem gammaParam_pow_four_bounds :
    113471579 / 100000000 < gammaParam ^ 4 ∧ gammaParam ^ 4 < 56735793 / 50000000 := by
  rw [show gammaParam ^ 4 = (gammaParam ^ 2) ^ 2 by ring]
  exact pow_two_enclosure (by norm_num) gammaParam_pow_two_bounds.1 gammaParam_pow_two_bounds.2
    (by norm_num) (by norm_num)

theorem gammaParam_pow_eight_bounds :
    128757991 / 100000000 < gammaParam ^ 8 ∧ gammaParam ^ 8 < 12875801 / 10000000 := by
  rw [show gammaParam ^ 8 = (gammaParam ^ 4) ^ 2 by ring]
  exact pow_two_enclosure (by norm_num) gammaParam_pow_four_bounds.1 gammaParam_pow_four_bounds.2
    (by norm_num) (by norm_num)

theorem gammaParam_pow_sixteen_bounds :
    165786201 / 100000000 < gammaParam ^ 16 ∧ gammaParam ^ 16 < 165786253 / 100000000 := by
  rw [show gammaParam ^ 16 = (gammaParam ^ 8) ^ 2 by ring]
  exact pow_two_enclosure (by norm_num) gammaParam_pow_eight_bounds.1 gammaParam_pow_eight_bounds.2
    (by norm_num) (by norm_num)

theorem gammaParam_pow_thirty_two_bounds :
    274850643 / 100000000 < gammaParam ^ 32 ∧ gammaParam ^ 32 < 137425409 / 50000000 := by
  rw [show gammaParam ^ 32 = (gammaParam ^ 16) ^ 2 by ring]
  exact pow_two_enclosure (by norm_num) gammaParam_pow_sixteen_bounds.1
    gammaParam_pow_sixteen_bounds.2 (by norm_num) (by norm_num)

private theorem pParam_tight_bounds :
    70778433 / 20000000 < pParam ∧ pParam < 70778489 / 20000000 := by
  obtain ⟨h8l, h8u⟩ := gammaParam_pow_eight_bounds
  obtain ⟨h32l, h32u⟩ := gammaParam_pow_thirty_two_bounds
  rw [show pParam = gammaParam ^ 32 * gammaParam ^ 8 by rw [pParam_def, ← pow_add]]
  exact ⟨lt_trans (by norm_num) (mul_lt_mul'' h32l h8l (by norm_num) (by norm_num)),
    lt_trans (mul_lt_mul'' h32u h8u (by linarith) (by linarith)) (by norm_num)⟩

/-- Six-digit rational enclosure for $p = \gamma^{40}$. -/
theorem pParam_bounds : 353892 / 100000 < pParam ∧ pParam < 353893 / 100000 :=
  ⟨by linarith [pParam_tight_bounds.1], by linarith [pParam_tight_bounds.2]⟩

/-- Six-digit rational enclosure for $q = \gamma^{31}$. -/
theorem qParam_bounds : 266302 / 100000 < qParam ∧ qParam < 266303 / 100000 := by
  obtain ⟨hpl, hpu⟩ := pParam_tight_bounds
  obtain ⟨h8l, h8u⟩ := gammaParam_pow_eight_bounds
  have hq : qParam = pParam / (gammaParam ^ 8 * gammaParam) := by
    rw [pParam_def, qParam_def]
    have hmul : gammaParam ^ 31 * (gammaParam ^ 8 * gammaParam) = gammaParam ^ 40 := by
      rw [← pow_succ, ← pow_add]
    exact eq_div_of_mul_eq (mul_ne_zero (pow_ne_zero _ gammaParam_ne_zero) gammaParam_ne_zero) hmul
  rw [hq, gammaParam_def]
  have hdu : gammaParam ^ 8 * (10321 / 10000 : ℝ) <
      (12875801 / 10000000) * (10321 / 10000) := mul_lt_mul_of_pos_right h8u (by norm_num)
  have hdl : (128757991 / 100000000 : ℝ) * (10321 / 10000) <
      gammaParam ^ 8 * (10321 / 10000) := mul_lt_mul_of_pos_right h8l (by norm_num)
  exact ⟨lt_trans (by norm_num)
      (div_lt_div₀ hpl hdu.le (by linarith) (mul_pos (by linarith) (by norm_num))),
    lt_trans (div_lt_div₀ hpu hdl.le (by linarith) (by norm_num)) (by norm_num)⟩

theorem two_lt_pParam : 2 < pParam := by linarith [pParam_bounds.1]
theorem pParam_lt_four : pParam < 4 := by linarith [pParam_bounds.2]
theorem pParam_pos : 0 < pParam := by linarith [two_lt_pParam]
theorem pParam_ne_zero : pParam ≠ 0 := pParam_pos.ne'
theorem two_lt_qParam : 2 < qParam := by linarith [qParam_bounds.1]
theorem qParam_lt_four : qParam < 4 := by linarith [qParam_bounds.2]
theorem qParam_pos : 0 < qParam := by linarith [two_lt_qParam]
theorem qParam_ne_zero : qParam ≠ 0 := qParam_pos.ne'

/-- Positivity and $2 \times 10^{-6}$ upper bound for $1 / q^{39}$. -/
theorem one_div_qParam_pow_39_bounds :
    0 < 1 / qParam ^ 39 ∧ 1 / qParam ^ 39 < 1 / 2000000 := by
  have hq : (5 / 2 : ℝ) < qParam := by linarith [qParam_bounds.1]
  have hbig : (2000000 : ℝ) < qParam ^ 39 :=
    (by norm_num : (2000000 : ℝ) < (5 / 2 : ℝ) ^ 16).trans
      ((by gcongr : (5 / 2 : ℝ) ^ 16 < qParam ^ 16).trans_le
        (pow_le_pow_right₀ (by linarith) (by norm_num)))
  exact ⟨by positivity, one_div_lt_one_div_of_lt (by norm_num) hbig⟩

/-- Enclosure $1 < (p - 2)(q - 2) < \gamma$ for the reciprocal Newhouse thickness product. -/
theorem thickness_denom_bounds :
    1 < (pParam - 2) * (qParam - 2) ∧ (pParam - 2) * (qParam - 2) < gammaParam := by
  obtain ⟨hpl, hpu⟩ := pParam_bounds
  obtain ⟨hql, hqu⟩ := qParam_bounds
  rw [gammaParam_def]
  have hlo : (353892 / 100000 - 2 : ℝ) * (266302 / 100000 - 2) < (pParam - 2) * (qParam - 2) :=
    mul_lt_mul'' (by linarith) (by linarith) (by norm_num) (by norm_num)
  have hhi : (pParam - 2) * (qParam - 2) <
      (353893 / 100000 - 2 : ℝ) * (266303 / 100000 - 2) :=
    mul_lt_mul'' (by linarith) (by linarith) (by linarith) (by linarith)
  have h1 : (1 : ℝ) < (353892 / 100000 - 2) * (266302 / 100000 - 2) := by norm_num
  have h2 : (353893 / 100000 - 2 : ℝ) * (266303 / 100000 - 2) < 10321 / 10000 := by norm_num
  exact ⟨by linarith, by linarith⟩

/-- The Newhouse thickness product $\frac{1}{(p - 2)(q - 2)}$ is strictly less than $1$. -/
theorem thickness_prod_lt_one : 1 / ((pParam - 2) * (qParam - 2)) < 1 :=
  (div_lt_one (by linarith [thickness_denom_bounds.1])).mpr thickness_denom_bounds.1

theorem sStar_factor_pos : 0 < pParam * (qParam - 1) / (qParam * (pParam - 1)) := by
  have hp1 : 0 < pParam - 1 := by linarith [two_lt_pParam]
  have hq1 : 0 < qParam - 1 := by linarith [two_lt_qParam]
  have hp : 0 < pParam := pParam_pos
  have hq : 0 < qParam := qParam_pos
  positivity

theorem sCritParam_pos : 0 < sCritParam := by
  rw [sCritParam_def]
  have hp1 : 0 < pParam - 1 := by linarith [two_lt_pParam]
  have hq1 : 0 < qParam - 1 := by linarith [two_lt_qParam]
  have hp : 0 < pParam := pParam_pos
  have hq : 0 < qParam := qParam_pos
  positivity

@[simp, grind =]
theorem sStar_sCritParam : sStar sCritParam = 1 := by
  rw [sStar_def, sCritParam_def]
  have hp : pParam ≠ 0 := pParam_ne_zero
  have hq : qParam ≠ 0 := qParam_ne_zero
  have hp1 : pParam - 1 ≠ 0 := by linarith [two_lt_pParam]
  have hq1 : qParam - 1 ≠ 0 := by linarith [two_lt_qParam]
  field_simp

@[simp, grind =]
theorem sCritParam_mul_sStar (s : ℝ) : sCritParam * sStar s = s := by
  rw [sStar_def, sCritParam_def]
  have hp : pParam ≠ 0 := pParam_ne_zero
  have hq : qParam ≠ 0 := qParam_ne_zero
  have hp1 : pParam - 1 ≠ 0 := by linarith [two_lt_pParam]
  have hq1 : qParam - 1 ≠ 0 := by linarith [two_lt_qParam]
  field_simp

theorem sStar_strictMono : StrictMono sStar := fun _ _ h =>
  mul_lt_mul_of_pos_left h sStar_factor_pos

theorem sStar_mono : Monotone sStar := sStar_strictMono.monotone

private theorem s1Param_rational_bounds :
    113493 / 100000 < s1Param ∧ s1Param < 113496 / 100000 := by
  obtain ⟨hpl, hpu⟩ := pParam_bounds
  obtain ⟨hql, hqu⟩ := qParam_bounds
  obtain ⟨he0, heu⟩ := one_div_qParam_pow_39_bounds
  rw [s1Param_def]
  have hppos : 0 < pParam := pParam_pos
  have hqpos : 0 < qParam := qParam_pos
  have h1q : 0 < 1 - 1 / qParam := by rw [sub_pos, div_lt_one hqpos]; linarith
  have h2q_lo : 1 - 2 / (266302 / 100000 : ℝ) < 1 - 2 / qParam := by
    have : 2 / qParam < 2 / (266302 / 100000 : ℝ) := by gcongr
    linarith
  have h2q_hi : 1 - 2 / qParam < 1 - 2 / (266303 / 100000 : ℝ) := by
    have : 2 / (266303 / 100000 : ℝ) < 2 / qParam := by gcongr
    linarith
  have hrem_pos : 0 < 2 * (1 - 1 / qParam) / qParam ^ 39 := by positivity
  have hrem_hi : 2 * (1 - 1 / qParam) / qParam ^ 39 <
      2 * (1 - 1 / (266303 / 100000 : ℝ)) * (1 / 2000000) := by
    rw [div_eq_mul_one_div]
    have : 1 - 1 / qParam < 1 - 1 / (266303 / 100000 : ℝ) := by
      have : 1 / (266303 / 100000 : ℝ) < 1 / qParam := by gcongr
      linarith
    exact mul_lt_mul'' (by linarith) heu (by linarith) (by positivity)
  have hnum_l : 1 / (353893 / 100000 : ℝ) < 1 / pParam := by gcongr
  have hnum_u : 1 / pParam < 1 / (353892 / 100000 : ℝ) := by gcongr
  have hden_pos : 0 < 1 - 2 / qParam + 2 * (1 - 1 / qParam) / qParam ^ 39 := by linarith
  have hden_u : 1 - 2 / qParam + 2 * (1 - 1 / qParam) / qParam ^ 39 <
      1 - 2 / (266303 / 100000 : ℝ) +
        2 * (1 - 1 / (266303 / 100000 : ℝ)) * (1 / 2000000) := by linarith
  have hden_l : 1 - 2 / (266302 / 100000 : ℝ) <
      1 - 2 / qParam + 2 * (1 - 1 / qParam) / qParam ^ 39 := by linarith
  exact ⟨lt_trans (by norm_num) (div_lt_div₀ hnum_l hden_u.le (by positivity) hden_pos),
    lt_trans (div_lt_div₀ hnum_u hden_l.le (by norm_num) (by norm_num)) (by norm_num)⟩

private theorem s2Param_rational_bounds :
    115802 / 100000 < s2Param ∧ s2Param < 115805 / 100000 := by
  obtain ⟨hpl, hpu⟩ := pParam_bounds
  obtain ⟨hql, hqu⟩ := qParam_bounds
  obtain ⟨he0, heu⟩ := one_div_qParam_pow_39_bounds
  rw [s2Param_def]
  have hppos : 0 < pParam := pParam_pos
  have hqpos : 0 < qParam := qParam_pos
  have hnum_lo : 1 - 2 / (353892 / 100000 : ℝ) < 1 - 2 / pParam := by
    have : 2 / pParam < 2 / (353892 / 100000 : ℝ) := by gcongr
    linarith
  have hnum_hi : 1 - 2 / pParam < 1 - 2 / (353893 / 100000 : ℝ) := by
    have : 2 / (353893 / 100000 : ℝ) < 2 / pParam := by gcongr
    linarith
  have h1q : 0 < 1 - 1 / qParam := by rw [sub_pos, div_lt_one hqpos]; linarith
  have hrem_pos : 0 < 2 * (1 - 1 / qParam) / qParam ^ 39 := by positivity
  have hrem_hi : 2 * (1 - 1 / qParam) / qParam ^ 39 <
      2 * (1 - 1 / (266303 / 100000 : ℝ)) * (1 / 2000000) := by
    rw [div_eq_mul_one_div]
    have : 1 - 1 / qParam < 1 - 1 / (266303 / 100000 : ℝ) := by
      have : 1 / (266303 / 100000 : ℝ) < 1 / qParam := by gcongr
      linarith
    exact mul_lt_mul'' (by linarith) heu (by linarith) (by positivity)
  have h1q_lo : 1 / (266303 / 100000 : ℝ) < 1 / qParam := by gcongr
  have h1q_hi : 1 / qParam < 1 / (266302 / 100000 : ℝ) := by gcongr
  have hden_pos : 0 < 1 / qParam - 2 * (1 - 1 / qParam) / qParam ^ 39 := by linarith
  have hden_u : 1 / qParam - 2 * (1 - 1 / qParam) / qParam ^ 39 < 1 / (266302 / 100000 : ℝ) := by
    linarith
  have hden_l : 1 / (266303 / 100000 : ℝ) -
        2 * (1 - 1 / (266303 / 100000 : ℝ)) * (1 / 2000000) <
      1 / qParam - 2 * (1 - 1 / qParam) / qParam ^ 39 := by linarith
  exact ⟨lt_trans (by norm_num) (div_lt_div₀ hnum_lo hden_u.le (by linarith) hden_pos),
    lt_trans (div_lt_div₀ hnum_hi hden_l.le (by norm_num) (by norm_num)) (by norm_num)⟩

private theorem sCritParam_rational_bounds :
    114881 / 100000 < sCritParam ∧ sCritParam < 114884 / 100000 := by
  obtain ⟨hpl, hpu⟩ := pParam_bounds
  obtain ⟨hql, hqu⟩ := qParam_bounds
  rw [sCritParam_def]
  have hnum_lo : (266302 / 100000 : ℝ) * (353892 / 100000 - 1) < qParam * (pParam - 1) :=
    mul_lt_mul'' hql (by linarith) (by norm_num) (by norm_num)
  have hnum_hi : qParam * (pParam - 1) < (266303 / 100000 : ℝ) * (353893 / 100000 - 1) :=
    mul_lt_mul'' hqu (by linarith) (by linarith) (by linarith)
  have hden_lo : (353892 / 100000 : ℝ) * (266302 / 100000 - 1) < pParam * (qParam - 1) :=
    mul_lt_mul'' hpl (by linarith) (by norm_num) (by norm_num)
  have hden_hi : pParam * (qParam - 1) < (353893 / 100000 : ℝ) * (266303 / 100000 - 1) :=
    mul_lt_mul'' hpu (by linarith) (by linarith) (by linarith)
  exact ⟨lt_trans (by norm_num)
      (div_lt_div₀ hnum_lo hden_hi.le (by linarith) (mul_pos (by linarith) (by linarith))),
    lt_trans (div_lt_div₀ hnum_hi hden_lo.le (by norm_num) (by norm_num)) (by norm_num)⟩

/-- Complete ordering of $\gamma^{-1} s_2$, $\gamma^4$, $s_1$, $s_{\mathrm{crit}}$, $s_2$, and
$\gamma s_1$. -/
theorem sParam_chain_bounds :
    gammaParam⁻¹ * s2Param < gammaParam ^ 4 ∧
      gammaParam ^ 4 < s1Param ∧
      s1Param < sCritParam ∧
      sCritParam < s2Param ∧
      s2Param < gammaParam * s1Param := by
  obtain ⟨_, _⟩ := gammaParam_pow_four_bounds
  obtain ⟨_, _⟩ := s1Param_rational_bounds
  obtain ⟨_, _⟩ := s2Param_rational_bounds
  obtain ⟨_, _⟩ := sCritParam_rational_bounds
  refine ⟨?_, by linarith, by linarith, by linarith, ?_⟩ <;> rw [gammaParam_def] <;> linarith

theorem s2Param_lt_gammaParam_mul_s1Param : s2Param < gammaParam * s1Param :=
  sParam_chain_bounds.2.2.2.2
theorem s1Param_pos : 0 < s1Param := by linarith [s1Param_rational_bounds.1]
theorem s2Param_pos : 0 < s2Param := by linarith [s2Param_rational_bounds.1]

/-- The outer slope endpoint ratio $(\gamma s_1) / (\gamma^{-1} s_2)$ strictly exceeds $\gamma$. -/
theorem gammaParam_lt_wing_ratio :
    gammaParam < (gammaParam * s1Param) / (gammaParam⁻¹ * s2Param) := by
  have hs2 : 0 < s2Param := s2Param_pos
  have hg : 0 < gammaParam := gammaParam_pos
  rw [lt_div_iff₀ (by positivity)]
  calc gammaParam * (gammaParam⁻¹ * s2Param)
      = (gammaParam * gammaParam⁻¹) * s2Param := by ring
    _ = s2Param := by rw [mul_inv_cancel₀ gammaParam_ne_zero, one_mul]
    _ < gammaParam * s1Param := s2Param_lt_gammaParam_mul_s1Param

/-- Rational bounds on $\delta_1 = s_1^*$ and $\delta_2 = s_2^*$. -/
theorem deltaParam_bounds :
    9878 / 10000 < delta1Param ∧ delta1Param < 1 ∧
      1 < delta2Param ∧ delta2Param < 10081 / 10000 := by
  obtain ⟨hs1l, _⟩ := s1Param_rational_bounds
  obtain ⟨_, hs2u⟩ := s2Param_rational_bounds
  obtain ⟨hscl, hscu⟩ := sCritParam_rational_bounds
  have hd1 : delta1Param = s1Param / sCritParam := by
    rw [delta1Param_def]
    exact eq_div_of_mul_eq sCritParam_pos.ne' (by rw [mul_comm, sCritParam_mul_sStar])
  have hd2 : delta2Param = s2Param / sCritParam := by
    rw [delta2Param_def]
    exact eq_div_of_mul_eq sCritParam_pos.ne' (by rw [mul_comm, sCritParam_mul_sStar])
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hd1]; exact lt_trans (by norm_num) (div_lt_div₀ hs1l hscu.le s1Param_pos.le sCritParam_pos)
  · rw [delta1Param_def, ← sStar_sCritParam]; exact sStar_strictMono sParam_chain_bounds.2.2.1
  · rw [delta2Param_def, ← sStar_sCritParam]; exact sStar_strictMono sParam_chain_bounds.2.2.2.1
  · rw [hd2]; exact lt_trans (div_lt_div₀ hs2u hscl.le (by norm_num) (by norm_num)) (by norm_num)

theorem sStar_mem_Icc_delta {s : ℝ} (hs : s ∈ Set.Icc s1Param s2Param) :
    delta1Param ≤ sStar s ∧ sStar s ≤ delta2Param :=
  ⟨sStar_mono hs.1, sStar_mono hs.2⟩

/-! ### Transferred renormalization operators and vertical-line return maps -/

/-- Left planar renormalization operator $T_a(s, t) = (p s, p t - (p - 1) a)$. -/
noncomputable def renormLeft (a : ℝ) (st : ℝ × ℝ) : ℝ × ℝ :=
  (pParam * st.1, pParam * st.2 - (pParam - 1) * a)
/-- Left zero-digit planar renormalization operator $T_0$. -/
noncomputable def renormT0 : ℝ × ℝ → ℝ × ℝ := renormLeft 0
/-- Left one-digit planar renormalization operator $T_1$. -/
noncomputable def renormT1 : ℝ × ℝ → ℝ × ℝ := renormLeft 1
/-- Right planar renormalization operator $T'_b(s, t) = (s / q, t + \frac{q - 1}{q} b s)$. -/
noncomputable def renormRight (b : ℝ) (st : ℝ × ℝ) : ℝ × ℝ :=
  (st.1 / qParam, st.2 + (qParam - 1) / qParam * b * st.1)
/-- Right zero-digit planar renormalization operator $T'_0$. -/
noncomputable def renormT'0 : ℝ × ℝ → ℝ × ℝ := renormRight 0
/-- Right one-digit planar renormalization operator $T'_1$. -/
noncomputable def renormT'1 : ℝ × ℝ → ℝ × ℝ := renormRight 1

theorem renormLeft_def (a : ℝ) (st : ℝ × ℝ) :
    renormLeft a st = (pParam * st.1, pParam * st.2 - (pParam - 1) * a) := rfl
theorem renormRight_def (b : ℝ) (st : ℝ × ℝ) :
    renormRight b st = (st.1 / qParam, st.2 + (qParam - 1) / qParam * b * st.1) := rfl
theorem renormT0_def : renormT0 = renormLeft 0 := rfl
theorem renormT1_def : renormT1 = renormLeft 1 := rfl
theorem renormT'0_def : renormT'0 = renormRight 0 := rfl
theorem renormT'1_def : renormT'1 = renormRight 1 := rfl
@[simp, grind =]
theorem renormLeft_fst (a : ℝ) (st : ℝ × ℝ) : (renormLeft a st).1 = pParam * st.1 := rfl
@[simp, grind =]
theorem renormLeft_snd (a : ℝ) (st : ℝ × ℝ) :
    (renormLeft a st).2 = pParam * st.2 - (pParam - 1) * a := rfl
@[simp, grind =]
theorem renormRight_fst (b : ℝ) (st : ℝ × ℝ) : (renormRight b st).1 = st.1 / qParam := rfl
@[simp, grind =]
theorem renormRight_snd (b : ℝ) (st : ℝ × ℝ) :
    (renormRight b st).2 = st.2 + (qParam - 1) / qParam * b * st.1 := rfl
@[simp, grind =]
theorem renormT0_apply (st : ℝ × ℝ) : renormT0 st = (pParam * st.1, pParam * st.2) := by
  ext <;> simp [renormT0]
@[simp, grind =]
theorem renormT1_apply (st : ℝ × ℝ) :
    renormT1 st = (pParam * st.1, pParam * st.2 - pParam + 1) := by ext <;> simp [renormT1]; ring
@[simp, grind =]
theorem renormT'0_apply (st : ℝ × ℝ) : renormT'0 st = (st.1 / qParam, st.2) := by
  ext <;> simp [renormT'0]
@[simp, grind =]
theorem renormT'1_apply (st : ℝ × ℝ) :
    renormT'1 st = (st.1 / qParam, st.2 + (qParam - 1) / qParam * st.1) := by
  ext <;> simp [renormT'1]

@[grind =]
theorem renormLeft_fst_ne_zero (a : ℝ) (st : ℝ × ℝ) : (renormLeft a st).1 ≠ 0 ↔ st.1 ≠ 0 := by
  rw [renormLeft_fst]; exact mul_ne_zero_iff_left pParam_ne_zero

@[grind =]
theorem renormRight_fst_ne_zero (b : ℝ) (st : ℝ × ℝ) : (renormRight b st).1 ≠ 0 ↔ st.1 ≠ 0 :=
  div_ne_zero_iff.trans (and_iff_left qParam_ne_zero)

/-- Iterated composition $T_{a_{m - 1}} \circ \dots \circ T_{a_0}$. -/
noncomputable def renormLeftSeq (a : ℕ → ℝ) : ℕ → ℝ × ℝ → ℝ × ℝ
  | 0 => id
  | m + 1 => renormLeft (a m) ∘ renormLeftSeq a m

/-- Iterated composition $T'_{b_{n - 1}} \circ \dots \circ T'_{b_0}$. -/
noncomputable def renormRightSeq (b : ℕ → ℝ) : ℕ → ℝ × ℝ → ℝ × ℝ
  | 0 => id
  | n + 1 => renormRight (b n) ∘ renormRightSeq b n

@[simp, grind =]
theorem renormLeftSeq_zero (a : ℕ → ℝ) (st : ℝ × ℝ) : renormLeftSeq a 0 st = st := rfl
@[simp, grind =]
theorem renormLeftSeq_succ (a : ℕ → ℝ) (m : ℕ) (st : ℝ × ℝ) :
    renormLeftSeq a (m + 1) st = renormLeft (a m) (renormLeftSeq a m st) := rfl
@[simp, grind =]
theorem renormRightSeq_zero (b : ℕ → ℝ) (st : ℝ × ℝ) : renormRightSeq b 0 st = st := rfl
@[simp, grind =]
theorem renormRightSeq_succ (b : ℕ → ℝ) (n : ℕ) (st : ℝ × ℝ) :
    renormRightSeq b (n + 1) st = renormRight (b n) (renormRightSeq b n st) := rfl

/-- Closed-form induction formula (i) for $m$-fold composition of left operators. -/
theorem renormLeftSeq_apply (a : ℕ → ℝ) (m : ℕ) (s t : ℝ) :
    renormLeftSeq a m (s, t) =
      (pParam ^ m * s,
        pParam ^ m * t - (pParam - 1) * ∑ k ∈ Finset.range m, a k * pParam ^ (m - 1 - k)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [renormLeftSeq_succ, ih, renormLeft_def]
    ext
    · dsimp; ring
    · dsimp
      have hsum : ∑ k ∈ Finset.range (m + 1), a k * pParam ^ (m - k) =
          pParam * (∑ k ∈ Finset.range m, a k * pParam ^ (m - 1 - k)) + a m := by
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkm : k < m := Finset.mem_range.mp hk
        rw [show m - k = (m - 1 - k) + 1 by omega, pow_succ]; ring
      rw [hsum]; ring

/-- Closed-form induction formula (ii) for $n$-fold composition of right operators. -/
theorem renormRightSeq_apply (b : ℕ → ℝ) (n : ℕ) (s t : ℝ) :
    renormRightSeq b n (s, t) =
      (s / qParam ^ n,
        t + s / qParam ^ n * (qParam - 1) *
          ∑ k ∈ Finset.range n, b k * qParam ^ (n - 1 - k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [renormRightSeq_succ, ih, renormRight_def]
    ext
    · dsimp; rw [div_div, ← pow_succ]
    · dsimp
      have hsum : ∑ k ∈ Finset.range (n + 1), b k * qParam ^ (n - k) =
          qParam * (∑ k ∈ Finset.range n, b k * qParam ^ (n - 1 - k)) + b n := by
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkn : k < n := Finset.mem_range.mp hk
        rw [show n - k = (n - 1 - k) + 1 by omega, pow_succ]; ring
      rw [hsum, pow_succ]
      have hq : qParam ≠ 0 := qParam_ne_zero
      have hqn : qParam ^ n ≠ 0 := pow_ne_zero n hq
      field_simp; ring

/-- Finite-word composition $T_{a_{m - 1}} \circ \dots \circ T_{a_0}$. -/
noncomputable def renormLeftWord {m : ℕ} (a : Fin m → ℝ) (st : ℝ × ℝ) : ℝ × ℝ :=
  Fin.foldl m (fun acc k => renormLeft (a k) acc) st

/-- Finite-word composition $T'_{b_{n - 1}} \circ \dots \circ T'_{b_0}$. -/
noncomputable def renormRightWord {n : ℕ} (b : Fin n → ℝ) (st : ℝ × ℝ) : ℝ × ℝ :=
  Fin.foldl n (fun acc k => renormRight (b k) acc) st

theorem renormLeftWord_eq_seq {m : ℕ} (a : Fin m → ℝ) (st : ℝ × ℝ) :
    renormLeftWord a st =
      renormLeftSeq (fun k => if h : k < m then a ⟨k, h⟩ else 0) m st := by
  induction m with
  | zero => simp [renormLeftWord]
  | succ m ih =>
    rw [renormLeftWord, Fin.foldl_succ_last, renormLeftSeq_succ]
    simp only [lt_add_iff_pos_right, zero_lt_one, dite_true, Fin.last]
    congr 1
    rw [← renormLeftWord, ih]
    have hcongr : ∀ j ≤ m,
        renormLeftSeq (fun k => if h : k < m then a ⟨k, Nat.lt_succ_of_lt h⟩ else 0) j st =
          renormLeftSeq (fun k => if h : k < m + 1 then a ⟨k, h⟩ else 0) j st := by
      intro j hjm
      induction j with
      | zero => rfl
      | succ j ihj =>
        have hltm : j < m := Nat.lt_of_succ_le hjm
        simp only [renormLeftSeq_succ, ihj hltm.le, hltm, Nat.lt_succ_of_lt hltm, dite_true]
    exact hcongr m le_rfl

theorem renormRightWord_eq_seq {n : ℕ} (b : Fin n → ℝ) (st : ℝ × ℝ) :
    renormRightWord b st =
      renormRightSeq (fun k => if h : k < n then b ⟨k, h⟩ else 0) n st := by
  induction n with
  | zero => simp [renormRightWord]
  | succ n ih =>
    rw [renormRightWord, Fin.foldl_succ_last, renormRightSeq_succ]
    simp only [lt_add_iff_pos_right, zero_lt_one, dite_true, Fin.last]
    congr 1
    rw [← renormRightWord, ih]
    have hcongr : ∀ j ≤ n,
        renormRightSeq (fun k => if h : k < n then b ⟨k, Nat.lt_succ_of_lt h⟩ else 0) j st =
          renormRightSeq (fun k => if h : k < n + 1 then b ⟨k, h⟩ else 0) j st := by
      intro j hjn
      induction j with
      | zero => rfl
      | succ j ihj =>
        have hltn : j < n := Nat.lt_of_succ_le hjn
        simp only [renormRightSeq_succ, ihj hltn.le, hltn, Nat.lt_succ_of_lt hltn, dite_true]
    exact hcongr n le_rfl

/-- Translation constant $a_s$ of a vertical-line return map. -/
noncomputable def returnShift (s : ℝ) (a : Fin 31 → ℝ) (b : Fin 40 → ℝ) : ℝ :=
  -(pParam - 1) * pParam ^ 30 *
    ((∑ k : Fin 31, a k / pParam ^ (k : ℕ)) -
      sStar s * (∑ k : Fin 40, b k / qParam ^ (k : ℕ)))

/-- Vertical-line affine return map $T_s(t) = p^{31} t + a_s$. -/
noncomputable def returnMap (s : ℝ) (a : Fin 31 → ℝ) (b : Fin 40 → ℝ) (t : ℝ) : ℝ :=
  pParam ^ 31 * t + returnShift s a b

theorem returnShift_def (s : ℝ) (a : Fin 31 → ℝ) (b : Fin 40 → ℝ) :
    returnShift s a b =
      -(pParam - 1) * pParam ^ 30 *
        ((∑ k : Fin 31, a k / pParam ^ (k : ℕ)) -
          sStar s * (∑ k : Fin 40, b k / qParam ^ (k : ℕ))) := rfl
@[simp, grind =] theorem returnMap_def (s : ℝ) (a : Fin 31 → ℝ) (b : Fin 40 → ℝ) (t : ℝ) :
    returnMap s a b t = pParam ^ 31 * t + returnShift s a b := rfl

/-- Composing 31 left operators for $a$ followed by 40 right operators for $b$ returns $(s, t)$
to the same vertical line with second coordinate `returnMap s a b t`. -/
theorem renormRightWord_renormLeftWord_eq (s t : ℝ) (a : Fin 31 → ℝ) (b : Fin 40 → ℝ) :
    renormRightWord b (renormLeftWord a (s, t)) = (s, returnMap s a b t) := by
  rw [renormLeftWord_eq_seq, renormLeftSeq_apply, renormRightWord_eq_seq, renormRightSeq_apply]
  have hp : pParam ≠ 0 := pParam_ne_zero
  have hq : qParam ≠ 0 := qParam_ne_zero
  have hpq : pParam ^ 31 = qParam ^ 40 := pParam_pow_31_eq_qParam_pow_40
  have hq40 : qParam ^ 40 ≠ 0 := pow_ne_zero 40 hq
  ext
  · dsimp; rw [hpq, mul_div_cancel_left₀ _ hq40]
  · dsimp
    rw [returnShift_def, sStar_def]
    have hsumA :
        (∑ k ∈ Finset.range 31,
            (if h : k < 31 then a ⟨k, h⟩ else 0) * pParam ^ (31 - 1 - k)) =
          pParam ^ 30 * ∑ k : Fin 31, a k / pParam ^ (k : ℕ) := by
      rw [← Fin.sum_univ_eq_sum_range
        (fun k => (if h : k < 31 then a ⟨k, h⟩ else 0) * pParam ^ (30 - k)) 31, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [k.isLt, dite_true]
      have hk : (30 : ℕ) = (30 - (k : ℕ)) + (k : ℕ) := by omega
      have hpk : pParam ^ (k : ℕ) ≠ 0 := pow_ne_zero _ hp
      conv_rhs => rw [hk, pow_add]
      field_simp
    have hsumB :
        (∑ k ∈ Finset.range 40,
            (if h : k < 40 then b ⟨k, h⟩ else 0) * qParam ^ (40 - 1 - k)) =
          qParam ^ 39 * ∑ k : Fin 40, b k / qParam ^ (k : ℕ) := by
      rw [← Fin.sum_univ_eq_sum_range
        (fun k => (if h : k < 40 then b ⟨k, h⟩ else 0) * qParam ^ (39 - k)) 40, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [k.isLt, dite_true]
      have hk : (39 : ℕ) = (39 - (k : ℕ)) + (k : ℕ) := by omega
      have hqk : qParam ^ (k : ℕ) ≠ 0 := pow_ne_zero _ hq
      conv_rhs => rw [hk, pow_add]
      field_simp
    rw [hsumA, hsumB, hpq, mul_div_cancel_left₀ _ hq40]
    have hp31_split : pParam ^ 31 = pParam ^ 30 * pParam := by ring
    have hq40_split : qParam ^ 40 = qParam ^ 39 * qParam := by ring
    have hp1 : pParam - 1 ≠ 0 := by linarith [two_lt_pParam]
    have hb_eq : s * (qParam - 1) * (qParam ^ 39 * ∑ k : Fin 40, b k / qParam ^ (k : ℕ)) =
        (pParam - 1) * pParam ^ 30 *
          (pParam * (qParam - 1) / (qParam * (pParam - 1)) * s *
            ∑ k : Fin 40, b k / qParam ^ (k : ℕ)) := by
      calc s * (qParam - 1) * (qParam ^ 39 * ∑ k : Fin 40, b k / qParam ^ (k : ℕ))
          = (qParam ^ 39 * qParam) * (s * (qParam - 1) / qParam *
              ∑ k : Fin 40, b k / qParam ^ (k : ℕ)) := by field_simp
        _ = (pParam ^ 30 * pParam) * (s * (qParam - 1) / qParam *
              ∑ k : Fin 40, b k / qParam ^ (k : ℕ)) := by rw [← hq40_split, ← hpq, hp31_split]
        _ = (pParam - 1) * pParam ^ 30 *
              (pParam * (qParam - 1) / (qParam * (pParam - 1)) * s *
                ∑ k : Fin 40, b k / qParam ^ (k : ℕ)) := by field_simp
    linarith [hb_eq]

/-- Geometric projection formula for `returnMap` in terms of $x_a$ and $y_b$. -/
theorem returnMap_eq_proj (s t : ℝ) (a : Fin 31 → ℝ) (b : Fin 40 → ℝ) :
    returnMap s a b t =
      pParam ^ 31 *
        (t - ((1 - 1 / pParam) * (∑ k : Fin 31, a k / pParam ^ (k : ℕ)) -
          s * ((1 - 1 / qParam) * (∑ k : Fin 40, b k / qParam ^ (k : ℕ))))) := by
  rw [returnMap_def, returnShift_def, sStar_def]
  have hp : pParam ≠ 0 := pParam_ne_zero
  have hq : qParam ≠ 0 := qParam_ne_zero
  have hp1 : pParam - 1 ≠ 0 := by linarith [two_lt_pParam]
  rw [show pParam ^ 31 = pParam ^ 30 * pParam by ring]; field_simp; ring

/-- Composites of one or more vertical-line return maps with binary digits in $\{0, 1\}$. -/
inductive IsBinaryReturnMap (s : ℝ) : (ℝ → ℝ) → Prop
  | single {a : Fin 31 → ℝ} {b : Fin 40 → ℝ}
      (ha : ∀ k, a k = 0 ∨ a k = 1) (hb : ∀ k, b k = 0 ∨ b k = 1) :
      IsBinaryReturnMap s (returnMap s a b)
  | comp {f g : ℝ → ℝ} (hf : IsBinaryReturnMap s f) (hg : IsBinaryReturnMap s g) :
      IsBinaryReturnMap s (f ∘ g)

/-- One-dimensional recurrence of $R \subseteq \mathbb{R}$ under binary return maps at $s$. -/
def IsRecurrentForReturnMaps (s : ℝ) (R : Set ℝ) : Prop :=
  ∀ t ∈ R, ∃ f, IsBinaryReturnMap s f ∧ f t ∈ interior R

theorem isRecurrentForReturnMaps_def (s : ℝ) (R : Set ℝ) :
    IsRecurrentForReturnMaps s R = (∀ t ∈ R, ∃ f, IsBinaryReturnMap s f ∧ f t ∈ interior R) := rfl
@[simp, grind =] theorem isRecurrentForReturnMaps_iff (s : ℝ) (R : Set ℝ) :
    IsRecurrentForReturnMaps s R ↔ ∀ t ∈ R, ∃ f, IsBinaryReturnMap s f ∧ f t ∈ interior R :=
  Iff.rfl

/-! ### Compact region $\mathcal{L} = \Delta \setminus (\Delta_1 \cup \Delta_2)$ and slices -/

/-- Outer bounding box $\Delta \subseteq \mathbb{R}^2$ containing $\mathcal{L}$. -/
def deltaBox : Set (ℝ × ℝ) :=
  {st | gammaParam⁻¹ * s2Param ≤ st.1 ∧ st.1 ≤ gammaParam * s1Param ∧
    -st.1 + (1 - 1 / qParam) * st.1 / qParam ^ 39 ≤ st.2 ∧
    st.2 ≤ 1 - (1 - 1 / qParam) * st.1 / qParam ^ 39}

/-- Upper excised open triangle $\Delta_1 \subseteq \mathbb{R}^2$. -/
def deltaTri1 : Set (ℝ × ℝ) :=
  {st | 1 < st.2 + (1 - 1 / qParam) * (1 + 1 / qParam ^ 39) * st.1 ∧
    1 / pParam < st.2 + (1 - 1 / qParam) * st.1 / qParam ^ 39 ∧
    st.2 + (1 / qParam - (1 - 1 / qParam) / qParam ^ 39) * st.1 < 1 - 1 / pParam}

/-- Lower excised open triangle $\Delta_2 \subseteq \mathbb{R}^2$. -/
def deltaTri2 : Set (ℝ × ℝ) :=
  {st | st.2 + (1 - (1 - 1 / qParam) / qParam ^ 39) * st.1 < 1 - 1 / pParam ∧
    st.2 + (1 / qParam - (1 - 1 / qParam) / qParam ^ 39) * st.1 < 0 ∧
    1 / pParam < st.2 + (1 - 1 / qParam) * (1 + 1 / qParam ^ 39) * st.1}

/-- Compact planar recurrent region $\mathcal{L} := \Delta \setminus (\Delta_1 \cup \Delta_2)$. -/
def recurrentSetL : Set (ℝ × ℝ) := deltaBox \ (deltaTri1 ∪ deltaTri2)

theorem deltaBox_def : deltaBox = {st | gammaParam⁻¹ * s2Param ≤ st.1 ∧
    st.1 ≤ gammaParam * s1Param ∧ -st.1 + (1 - 1 / qParam) * st.1 / qParam ^ 39 ≤ st.2 ∧
    st.2 ≤ 1 - (1 - 1 / qParam) * st.1 / qParam ^ 39} := rfl
theorem deltaTri1_def : deltaTri1 = {st | 1 < st.2 + (1 - 1 / qParam) * (1 + 1 / qParam ^ 39) *
    st.1 ∧ 1 / pParam < st.2 + (1 - 1 / qParam) * st.1 / qParam ^ 39 ∧
    st.2 + (1 / qParam - (1 - 1 / qParam) / qParam ^ 39) * st.1 < 1 - 1 / pParam} := rfl
theorem deltaTri2_def : deltaTri2 = {st | st.2 + (1 - (1 - 1 / qParam) / qParam ^ 39) * st.1 <
    1 - 1 / pParam ∧ st.2 + (1 / qParam - (1 - 1 / qParam) / qParam ^ 39) * st.1 < 0 ∧
    1 / pParam < st.2 + (1 - 1 / qParam) * (1 + 1 / qParam ^ 39) * st.1} := rfl
theorem recurrentSetL_def : recurrentSetL = deltaBox \ (deltaTri1 ∪ deltaTri2) := rfl
@[simp, grind =] theorem mem_recurrentSetL_iff (st : ℝ × ℝ) :
    st ∈ recurrentSetL ↔ st ∈ deltaBox ∧ st ∉ deltaTri1 ∧ st ∉ deltaTri2 := by
  simp [recurrentSetL, not_or]

theorem isOpen_deltaTri1 : IsOpen deltaTri1 := by
  have h1 : Continuous fun st : ℝ × ℝ =>
      st.2 + (1 - 1 / qParam) * (1 + 1 / qParam ^ 39) * st.1 := by fun_prop
  have h2 : Continuous fun st : ℝ × ℝ =>
      st.2 + (1 - 1 / qParam) * st.1 / qParam ^ 39 := by fun_prop
  have h3 : Continuous fun st : ℝ × ℝ =>
      st.2 + (1 / qParam - (1 - 1 / qParam) / qParam ^ 39) * st.1 := by fun_prop
  exact (isOpen_lt continuous_const h1).inter
    ((isOpen_lt continuous_const h2).inter (isOpen_lt h3 continuous_const))

theorem isOpen_deltaTri2 : IsOpen deltaTri2 := by
  have h1 : Continuous fun st : ℝ × ℝ =>
      st.2 + (1 - (1 - 1 / qParam) / qParam ^ 39) * st.1 := by fun_prop
  have h2 : Continuous fun st : ℝ × ℝ =>
      st.2 + (1 / qParam - (1 - 1 / qParam) / qParam ^ 39) * st.1 := by fun_prop
  have h3 : Continuous fun st : ℝ × ℝ =>
      st.2 + (1 - 1 / qParam) * (1 + 1 / qParam ^ 39) * st.1 := by fun_prop
  exact (isOpen_lt h1 continuous_const).inter
    ((isOpen_lt h2 continuous_const).inter (isOpen_lt continuous_const h3))

theorem isCompact_deltaBox : IsCompact deltaBox := by
  have hclosed : IsClosed deltaBox :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
        ((isClosed_le (by fun_prop) continuous_snd).inter
          (isClosed_le continuous_snd (by fun_prop))))
  have hbox : IsCompact (Set.Icc (gammaParam⁻¹ * s2Param) (gammaParam * s1Param) ×ˢ
      Set.Icc (-gammaParam * s1Param) 1) := isCompact_Icc.prod isCompact_Icc
  refine hbox.of_isClosed_subset hclosed fun st ⟨hs1, hs2, ht1, ht2⟩ => ?_
  have hq : 0 < 1 - 1 / qParam := by
    rw [sub_pos, div_lt_one qParam_pos]; exact one_lt_two.trans two_lt_qParam
  have hs_pos : 0 < st.1 := by
    have : 0 < gammaParam⁻¹ * s2Param := mul_pos (inv_pos.mpr gammaParam_pos) s2Param_pos
    linarith
  have hq39 : 0 < qParam ^ 39 := pow_pos qParam_pos 39
  have hterm : 0 < (1 - 1 / qParam) * st.1 / qParam ^ 39 := by positivity
  exact ⟨⟨hs1, hs2⟩, ⟨by linarith, by linarith⟩⟩

/-- Compactness of $\mathcal{L} = \Delta \setminus (\Delta_1 \cup \Delta_2)$. -/
theorem isCompact_recurrentSetL : IsCompact recurrentSetL :=
  isCompact_deltaBox.diff (isOpen_deltaTri1.union isOpen_deltaTri2)

/-- Lower endpoint $a_1(s)$ of the first interval of $I_s^\pm$. -/
noncomputable def sliceA1 (s : ℝ) : ℝ :=
  -(qParam * (pParam - 1) / (pParam * (qParam - 1))) * sStar s +
    (1 - 1 / pParam) * sStar s / qParam ^ 39
/-- Upper endpoint $b_1(s)$ of the first interval of $I_s^\pm$. -/
noncomputable def sliceB1 (s : ℝ) : ℝ :=
  1 / pParam - (1 - 1 / pParam) * (1 + 1 / qParam ^ 39) * sStar s
/-- Lower endpoint $a_2^-(s)$ of the middle interval of $I_s^-$. -/
noncomputable def sliceA2Minus (s : ℝ) : ℝ :=
  -((pParam - 1) / (pParam * (qParam - 1))) * sStar s +
    (1 - 1 / pParam) * sStar s / qParam ^ 39
/-- Upper endpoint $b_2^-(s)$ of the middle interval of $I_s^-$. -/
noncomputable def sliceB2Minus (s : ℝ) : ℝ :=
  1 - (1 - 1 / pParam) * (1 + 1 / qParam ^ 39) * sStar s
/-- Lower endpoint $a_2^+(s)$ of the middle interval of $I_s^+$. -/
noncomputable def sliceA2Plus (s : ℝ) : ℝ :=
  1 - 1 / pParam - (qParam * (pParam - 1) / (pParam * (qParam - 1))) * sStar s +
    (1 - 1 / pParam) * sStar s / qParam ^ 39
/-- Upper endpoint $b_2^+(s)$ of the middle interval of $I_s^+$. -/
noncomputable def sliceB2Plus (s : ℝ) : ℝ :=
  1 / pParam - (1 - 1 / pParam) * sStar s / qParam ^ 39
/-- Lower endpoint $a_3(s)$ of the third interval of $I_s^\pm$. -/
noncomputable def sliceA3 (s : ℝ) : ℝ :=
  1 - 1 / pParam - ((pParam - 1) / (pParam * (qParam - 1))) * sStar s +
    (1 - 1 / pParam) * sStar s / qParam ^ 39
/-- Upper endpoint $b_3(s)$ of the third interval of $I_s^\pm$. -/
noncomputable def sliceB3 (s : ℝ) : ℝ := 1 - (1 - 1 / pParam) * sStar s / qParam ^ 39

/-- Three-interval slice $I_s^-$ for $s \in [s_1, s_{\mathrm{crit}}]$. -/
noncomputable def sliceIMinus (s : ℝ) : Set ℝ :=
  Set.Icc (sliceA1 s) (sliceB1 s) ∪ Set.Icc (sliceA2Minus s) (sliceB2Minus s) ∪
    Set.Icc (sliceA3 s) (sliceB3 s)
/-- Three-interval slice $I_s^+$ for $s \in (s_{\mathrm{crit}}, s_2]$. -/
noncomputable def sliceIPlus (s : ℝ) : Set ℝ :=
  Set.Icc (sliceA1 s) (sliceB1 s) ∪ Set.Icc (sliceA2Plus s) (sliceB2Plus s) ∪
    Set.Icc (sliceA3 s) (sliceB3 s)
/-- Open target union $(a_1, b_1) \cup (a_2^\pm, b_2^\pm) \cup (a_3, b_3)$ inside
$\mathrm{int}(I_s^\pm)$. -/
noncomputable def openSliceTarget (s : ℝ) : Set ℝ :=
  Set.Ioo (sliceA1 s) (sliceB1 s) ∪
    (if s ≤ sCritParam then Set.Ioo (sliceA2Minus s) (sliceB2Minus s)
      else Set.Ioo (sliceA2Plus s) (sliceB2Plus s)) ∪
    Set.Ioo (sliceA3 s) (sliceB3 s)

theorem sliceIMinus_def (s : ℝ) : sliceIMinus s = Set.Icc (sliceA1 s) (sliceB1 s) ∪
    Set.Icc (sliceA2Minus s) (sliceB2Minus s) ∪ Set.Icc (sliceA3 s) (sliceB3 s) := rfl
theorem sliceIPlus_def (s : ℝ) : sliceIPlus s = Set.Icc (sliceA1 s) (sliceB1 s) ∪
    Set.Icc (sliceA2Plus s) (sliceB2Plus s) ∪ Set.Icc (sliceA3 s) (sliceB3 s) := rfl
theorem openSliceTarget_def (s : ℝ) : openSliceTarget s = Set.Ioo (sliceA1 s) (sliceB1 s) ∪
    (if s ≤ sCritParam then Set.Ioo (sliceA2Minus s) (sliceB2Minus s)
      else Set.Ioo (sliceA2Plus s) (sliceB2Plus s)) ∪ Set.Ioo (sliceA3 s) (sliceB3 s) := rfl

theorem sliceA1_eq (s : ℝ) : sliceA1 s = -s + (1 - 1 / qParam) * s / qParam ^ 39 := by
  rw [sliceA1, sStar_def]
  have hp : pParam ≠ 0 := pParam_ne_zero; have hq : qParam ≠ 0 := qParam_ne_zero
  have hp1 : pParam - 1 ≠ 0 := by linarith [two_lt_pParam]
  have hq1 : qParam - 1 ≠ 0 := by linarith [two_lt_qParam]
  field_simp

theorem sliceB1_eq (s : ℝ) :
    sliceB1 s = 1 / pParam - (1 - 1 / qParam) * (1 + 1 / qParam ^ 39) * s := by
  rw [sliceB1, sStar_def]
  have hp : pParam ≠ 0 := pParam_ne_zero; have hq : qParam ≠ 0 := qParam_ne_zero
  have hp1 : pParam - 1 ≠ 0 := by linarith [two_lt_pParam]
  field_simp

theorem sliceA2Minus_eq (s : ℝ) :
    sliceA2Minus s = -(1 / qParam - (1 - 1 / qParam) / qParam ^ 39) * s := by
  rw [sliceA2Minus, sStar_def]
  have hp : pParam ≠ 0 := pParam_ne_zero; have hq : qParam ≠ 0 := qParam_ne_zero
  have hp1 : pParam - 1 ≠ 0 := by linarith [two_lt_pParam]
  have hq1 : qParam - 1 ≠ 0 := by linarith [two_lt_qParam]
  field_simp; ring

theorem sliceB2Minus_eq (s : ℝ) :
    sliceB2Minus s = 1 - (1 - 1 / qParam) * (1 + 1 / qParam ^ 39) * s := by
  rw [sliceB2Minus, sStar_def]
  have hp : pParam ≠ 0 := pParam_ne_zero; have hq : qParam ≠ 0 := qParam_ne_zero
  have hp1 : pParam - 1 ≠ 0 := by linarith [two_lt_pParam]
  field_simp

theorem sliceA2Plus_eq (s : ℝ) :
    sliceA2Plus s = 1 - 1 / pParam - (1 - (1 - 1 / qParam) / qParam ^ 39) * s := by
  rw [sliceA2Plus, sStar_def]
  have hp : pParam ≠ 0 := pParam_ne_zero; have hq : qParam ≠ 0 := qParam_ne_zero
  have hp1 : pParam - 1 ≠ 0 := by linarith [two_lt_pParam]
  have hq1 : qParam - 1 ≠ 0 := by linarith [two_lt_qParam]
  field_simp; ring

theorem sliceB2Plus_eq (s : ℝ) :
    sliceB2Plus s = 1 / pParam - (1 - 1 / qParam) * s / qParam ^ 39 := by
  rw [sliceB2Plus, sStar_def]
  have hp : pParam ≠ 0 := pParam_ne_zero; have hq : qParam ≠ 0 := qParam_ne_zero
  have hp1 : pParam - 1 ≠ 0 := by linarith [two_lt_pParam]
  field_simp

theorem sliceA3_eq (s : ℝ) :
    sliceA3 s = 1 - 1 / pParam - (1 / qParam - (1 - 1 / qParam) / qParam ^ 39) * s := by
  rw [sliceA3, sStar_def]
  have hp : pParam ≠ 0 := pParam_ne_zero; have hq : qParam ≠ 0 := qParam_ne_zero
  have hp1 : pParam - 1 ≠ 0 := by linarith [two_lt_pParam]
  have hq1 : qParam - 1 ≠ 0 := by linarith [two_lt_qParam]
  field_simp; ring

theorem sliceB3_eq (s : ℝ) : sliceB3 s = 1 - (1 - 1 / qParam) * s / qParam ^ 39 := by
  rw [sliceB3, sStar_def]
  have hp : pParam ≠ 0 := pParam_ne_zero; have hq : qParam ≠ 0 := qParam_ne_zero
  have hp1 : pParam - 1 ≠ 0 := by linarith [two_lt_pParam]
  field_simp

private theorem mem_deltaBox_iff_slices (s t : ℝ) :
    (s, t) ∈ deltaBox ↔
      gammaParam⁻¹ * s2Param ≤ s ∧ s ≤ gammaParam * s1Param ∧ sliceA1 s ≤ t ∧ t ≤ sliceB3 s := by
  rw [deltaBox_def, sliceA1_eq, sliceB3_eq]; rfl

private theorem mem_deltaTri1_iff_slices (s t : ℝ) :
    (s, t) ∈ deltaTri1 ↔ max (sliceB2Minus s) (sliceB2Plus s) < t ∧ t < sliceA3 s := by
  rw [deltaTri1_def, sliceB2Minus_eq, sliceB2Plus_eq, sliceA3_eq, max_lt_iff]; dsimp
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨by linarith, by linarith⟩, by linarith⟩,
    fun ⟨⟨h1, h2⟩, h3⟩ => ⟨by linarith, by linarith, by linarith⟩⟩

private theorem mem_deltaTri2_iff_slices (s t : ℝ) :
    (s, t) ∈ deltaTri2 ↔ sliceB1 s < t ∧ t < min (sliceA2Minus s) (sliceA2Plus s) := by
  rw [deltaTri2_def, sliceB1_eq, sliceA2Minus_eq, sliceA2Plus_eq, lt_min_iff]; dsimp
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨by linarith, by linarith, by linarith⟩,
    fun ⟨h1, h2, h3⟩ => ⟨by linarith, by linarith, by linarith⟩⟩

private theorem slice_plus_sub_minus_eq (s : ℝ) :
    sliceA2Plus s - sliceA2Minus s = (1 - 1 / pParam) - (1 - 1 / qParam) * s ∧
      sliceB2Minus s - sliceB2Plus s = (1 - 1 / pParam) - (1 - 1 / qParam) * s := by
  rw [sliceA2Plus_eq, sliceA2Minus_eq, sliceB2Minus_eq, sliceB2Plus_eq]; exact ⟨by ring, by ring⟩

private theorem slice_plus_minus_cmp (s : ℝ) :
    (s ≤ sCritParam ↔ sliceA2Minus s ≤ sliceA2Plus s) ∧
      (s ≤ sCritParam ↔ sliceB2Plus s ≤ sliceB2Minus s) ∧
      (sCritParam ≤ s ↔ sliceA2Plus s ≤ sliceA2Minus s) ∧
      (sCritParam ≤ s ↔ sliceB2Minus s ≤ sliceB2Plus s) := by
  obtain ⟨ha, hb⟩ := slice_plus_sub_minus_eq s
  have hq1 : 0 < 1 - 1 / qParam := by
    rw [sub_pos, div_lt_one qParam_pos]; exact one_lt_two.trans two_lt_qParam
  have hcrit : (1 - 1 / pParam) / (1 - 1 / qParam) = sCritParam := by
    rw [sCritParam_def]
    have hp0 : pParam ≠ 0 := pParam_ne_zero; have hq0 : qParam ≠ 0 := qParam_ne_zero
    have hq10 : qParam - 1 ≠ 0 := by linarith [two_lt_qParam]
    field_simp
  have hle : s ≤ sCritParam ↔ 0 ≤ (1 - 1 / pParam) - (1 - 1 / qParam) * s := by
    rw [← hcrit, le_div_iff₀ hq1, mul_comm, sub_nonneg]
  have hge : sCritParam ≤ s ↔ (1 - 1 / pParam) - (1 - 1 / qParam) * s ≤ 0 := by
    rw [← hcrit, div_le_iff₀ hq1, mul_comm, sub_nonpos]
  exact ⟨hle.trans ⟨fun h => by linarith, fun h => by linarith⟩,
    hle.trans ⟨fun h => by linarith, fun h => by linarith⟩,
    hge.trans ⟨fun h => by linarith, fun h => by linarith⟩,
    hge.trans ⟨fun h => by linarith, fun h => by linarith⟩⟩

private theorem slice_gap_minus_cmp (s : ℝ) :
    sliceA3 s - sliceB2Minus s = sliceA2Minus s - sliceB1 s ∧
      (s ≤ s1Param ↔ sliceA2Minus s ≤ sliceB1 s) ∧
      (s < s1Param ↔ sliceA2Minus s < sliceB1 s) ∧
      (s1Param ≤ s ↔ sliceB1 s ≤ sliceA2Minus s) := by
  have heq : sliceA3 s - sliceB2Minus s = sliceA2Minus s - sliceB1 s := by
    rw [sliceA3_eq, sliceB2Minus_eq, sliceA2Minus_eq, sliceB1_eq]; ring
  have hdiff : sliceA2Minus s - sliceB1 s =
      (1 - 2 / qParam + 2 * (1 - 1 / qParam) / qParam ^ 39) * s - 1 / pParam := by
    rw [sliceA2Minus_eq, sliceB1_eq]; ring
  have hden_pos : 0 < 1 - 2 / qParam + 2 * (1 - 1 / qParam) / qParam ^ 39 := by
    obtain ⟨hql, _⟩ := qParam_bounds
    have hq0 : 0 < qParam := qParam_pos
    have h2q : 2 / qParam < 2 / (266302 / 100000 : ℝ) := by gcongr
    have h1q : 0 < 1 - 1 / qParam := by rw [sub_pos, div_lt_one hq0]; linarith
    have hrem : 0 < 2 * (1 - 1 / qParam) / qParam ^ 39 := by positivity
    linarith [show (2 / (266302 / 100000 : ℝ)) < 1 by norm_num]
  refine ⟨heq, ?_, ?_, ?_⟩
  · rw [s1Param_def, le_div_iff₀ hden_pos, mul_comm]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  · rw [s1Param_def, lt_div_iff₀ hden_pos, mul_comm]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  · rw [s1Param_def, div_le_iff₀ hden_pos, mul_comm]
    exact ⟨fun h => by linarith, fun h => by linarith⟩

private theorem slice_gap_plus_cmp (s : ℝ) :
    sliceA3 s - sliceB2Plus s = sliceA2Plus s - sliceB1 s ∧
      (s2Param ≤ s ↔ sliceA2Plus s ≤ sliceB1 s) ∧
      (s2Param < s ↔ sliceA2Plus s < sliceB1 s) ∧
      (s ≤ s2Param ↔ sliceB1 s ≤ sliceA2Plus s) := by
  have heq : sliceA3 s - sliceB2Plus s = sliceA2Plus s - sliceB1 s := by
    rw [sliceA3_eq, sliceB2Plus_eq, sliceA2Plus_eq, sliceB1_eq]; ring
  have hdiff : sliceA2Plus s - sliceB1 s =
      (1 - 2 / pParam) - (1 / qParam - 2 * (1 - 1 / qParam) / qParam ^ 39) * s := by
    rw [sliceA2Plus_eq, sliceB1_eq]; ring
  have hden_pos : 0 < 1 / qParam - 2 * (1 - 1 / qParam) / qParam ^ 39 := by
    obtain ⟨_, hqu⟩ := qParam_bounds
    obtain ⟨he0, heu⟩ := one_div_qParam_pow_39_bounds
    have hq0 : 0 < qParam := qParam_pos
    have h1q : 1 / (266303 / 100000 : ℝ) < 1 / qParam := by gcongr
    have h1q_sub : 0 ≤ 1 - 1 / qParam ∧ 1 - 1 / qParam ≤ 1 := by
      have : 0 < 1 / qParam ∧ 1 / qParam < 1 :=
        ⟨by positivity, (div_lt_one hq0).mpr (one_lt_two.trans two_lt_qParam)⟩
      exact ⟨by linarith, by linarith⟩
    have hrem : 2 * (1 - 1 / qParam) / qParam ^ 39 < 2 * 1 * (1 / 2000000) := by
      rw [div_eq_mul_one_div]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h1q_sub.2 (by norm_num)) he0.le) (by linarith)
    linarith
  refine ⟨heq, ?_, ?_, ?_⟩
  · rw [s2Param_def, div_le_iff₀ hden_pos, mul_comm]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  · rw [s2Param_def, div_lt_iff₀ hden_pos, mul_comm]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  · rw [s2Param_def, le_div_iff₀ hden_pos, mul_comm]
    exact ⟨fun h => by linarith, fun h => by linarith⟩

/-- Uniform lower bound $> 7 / 10$ on component lengths and upper bound $< 1 / 100$ on internal
gaps of `openSliceTarget s` for $s \in [s_1, s_2]$. -/
theorem slice_lengths_and_gaps_bounds {s : ℝ} (hs : s ∈ Set.Icc s1Param s2Param) :
    7 / 10 < sliceB1 s - sliceA1 s ∧
      7 / 10 < sliceB2Minus s - sliceA2Minus s ∧
      7 / 10 < sliceB2Plus s - sliceA2Plus s ∧
      sliceB3 s - sliceA3 s = sliceB1 s - sliceA1 s ∧
      sliceA2Minus s - sliceB1 s < 1 / 100 ∧
      sliceA2Plus s - sliceB1 s < 1 / 100 ∧
      sliceB3 s - sliceB1 s < 145 / 100 ∧
      213 / 100 < sliceB3 s - sliceA1 s := by
  obtain ⟨hpl, hpu⟩ := pParam_bounds
  obtain ⟨hql, hqu⟩ := qParam_bounds
  obtain ⟨he0, heu⟩ := one_div_qParam_pow_39_bounds
  have hs1 : 113493 / 100000 < s := lt_of_lt_of_le s1Param_rational_bounds.1 hs.1
  have hs2 : s < 115805 / 100000 := lt_of_le_of_lt hs.2 s2Param_rational_bounds.2
  have hp_pos : 0 < pParam := pParam_pos; have hq_pos : 0 < qParam := qParam_pos
  have h1p_lo : 1 / (353893 / 100000 : ℝ) < 1 / pParam := by gcongr
  have h1p_hi : 1 / pParam < 1 / (353892 / 100000 : ℝ) := by gcongr
  have h1q_lo : 1 / (266303 / 100000 : ℝ) < 1 / qParam := by gcongr
  have h1q_hi : 1 / qParam < 1 / (266302 / 100000 : ℝ) := by gcongr
  have h1q_sub : 0 < 1 - 1 / qParam ∧ 1 - 1 / qParam < 1 := by
    have : 0 < 1 / qParam ∧ 1 / qParam < 1 :=
      ⟨by positivity, (div_lt_one hq_pos).mpr (one_lt_two.trans two_lt_qParam)⟩
    exact ⟨by linarith, by linarith⟩
  have hrem_pos : 0 < (1 - 1 / qParam) / qParam ^ 39 := by
    rw [div_eq_mul_one_div]; exact mul_pos h1q_sub.1 he0
  have hrem_hi : (1 - 1 / qParam) / qParam ^ 39 < 1 / 2000000 := by
    rw [div_eq_mul_one_div]
    exact lt_of_le_of_lt (mul_le_of_le_one_left he0.le h1q_sub.2.le) heu
  have hrem_s_hi : (1 - 1 / qParam) * s / qParam ^ 39 < (115805 / 100000) * (1 / 2000000) := by
    rw [show (1 - 1 / qParam) * s / qParam ^ 39 = s * ((1 - 1 / qParam) / qParam ^ 39) by ring]
    exact mul_lt_mul'' hs2 hrem_hi (by linarith) hrem_pos.le
  have hrem_s_nn : 0 ≤ (1 - 1 / qParam) * s / qParam ^ 39 :=
    div_nonneg (mul_nonneg h1q_sub.1.le (by linarith)) (by positivity)
  have hqs_lo : (1 / (266303 / 100000 : ℝ)) * (113493 / 100000) < (1 / qParam) * s :=
    mul_lt_mul'' h1q_lo hs1 (by norm_num) (by norm_num)
  have h1q_s_hi : (1 - 1 / qParam) * s < (1 - 1 / (266303 / 100000 : ℝ)) * (115805 / 100000) :=
    mul_lt_mul'' (by linarith) hs2 h1q_sub.1.le (by linarith)
  have h1_2q_pos : 0 < 1 - 2 / qParam := by
    have : 2 / qParam < 2 / (266302 / 100000 : ℝ) := by gcongr
    linarith [show (2 / (266302 / 100000 : ℝ)) < 1 by norm_num]
  have h1_2q_hi : 1 - 2 / qParam < 1 - 2 / (266303 / 100000 : ℝ) := by
    have : 2 / (266303 / 100000 : ℝ) < 2 / qParam := by gcongr
    linarith
  have h1_2q_s_hi : (1 - 2 / qParam) * s < (1 - 2 / (266303 / 100000 : ℝ)) * (115805 / 100000) :=
    mul_lt_mul'' h1_2q_hi hs2 h1_2q_pos.le (by linarith)
  refine ⟨?_, ?_, ?_, by rw [sliceB3_eq, sliceA3_eq, sliceB1_eq, sliceA1_eq]; ring,
    ?_, ?_, ?_, ?_⟩
  · rw [sliceB1_eq, sliceA1_eq, show 1 / pParam - (1 - 1 / qParam) * (1 + 1 / qParam ^ 39) * s -
        (-s + (1 - 1 / qParam) * s / qParam ^ 39) =
        1 / pParam + (1 / qParam) * s - 2 * ((1 - 1 / qParam) * s / qParam ^ 39) by ring]
    linarith [show (7 / 10 : ℝ) < 1 / (353893 / 100000) +
      (1 / (266303 / 100000)) * (113493 / 100000) -
      2 * ((115805 / 100000) * (1 / 2000000)) by norm_num]
  · rw [sliceB2Minus_eq, sliceA2Minus_eq, show 1 - (1 - 1 / qParam) * (1 + 1 / qParam ^ 39) * s -
        (-(1 / qParam - (1 - 1 / qParam) / qParam ^ 39) * s) =
        1 - (1 - 2 / qParam) * s - 2 * ((1 - 1 / qParam) * s / qParam ^ 39) by ring]
    linarith [show (7 / 10 : ℝ) < 1 - (1 - 2 / (266303 / 100000)) * (115805 / 100000) -
      2 * ((115805 / 100000) * (1 / 2000000)) by norm_num]
  · rw [sliceB2Plus_eq, sliceA2Plus_eq, show 1 / pParam - (1 - 1 / qParam) * s / qParam ^ 39 -
        (1 - 1 / pParam - (1 - (1 - 1 / qParam) / qParam ^ 39) * s) =
        2 * (1 / pParam) - 1 + s - 2 * ((1 - 1 / qParam) * s / qParam ^ 39) by ring]
    linarith [show (7 / 10 : ℝ) < 2 * (1 / (353893 / 100000)) - 1 + 113493 / 100000 -
      2 * ((115805 / 100000) * (1 / 2000000)) by norm_num]
  · rw [sliceA2Minus_eq, sliceB1_eq, show -(1 / qParam - (1 - 1 / qParam) / qParam ^ 39) * s -
        (1 / pParam - (1 - 1 / qParam) * (1 + 1 / qParam ^ 39) * s) =
        -(1 / pParam) + (1 - 2 / qParam) * s + 2 * ((1 - 1 / qParam) * s / qParam ^ 39) by ring]
    have hnum_lt : -(1 / (353893 / 100000 : ℝ)) +
        (1 - 2 / (266303 / 100000)) * (115805 / 100000) +
        2 * ((115805 / 100000) * (1 / 2000000)) < 1 / 100 := by norm_num
    linarith
  · rw [sliceA2Plus_eq, sliceB1_eq, show 1 - 1 / pParam - (1 - (1 - 1 / qParam) / qParam ^ 39) * s -
        (1 / pParam - (1 - 1 / qParam) * (1 + 1 / qParam ^ 39) * s) =
        1 - 2 * (1 / pParam) - (1 / qParam) * s + 2 * ((1 - 1 / qParam) * s / qParam ^ 39) by
      ring]
    linarith [show 1 - 2 * (1 / (353893 / 100000 : ℝ)) -
      (1 / (266303 / 100000)) * (113493 / 100000) +
      2 * ((115805 / 100000) * (1 / 2000000)) < 1 / 100 by norm_num]
  · rw [sliceB3_eq, sliceB1_eq, show 1 - (1 - 1 / qParam) * s / qParam ^ 39 -
        (1 / pParam - (1 - 1 / qParam) * (1 + 1 / qParam ^ 39) * s) =
        1 - 1 / pParam + (1 - 1 / qParam) * s by ring]
    linarith [show 1 - 1 / (353892 / 100000 : ℝ) +
      (1 - 1 / (266303 / 100000)) * (115805 / 100000) < 145 / 100 by norm_num]
  · rw [sliceB3_eq, sliceA1_eq, show 1 - (1 - 1 / qParam) * s / qParam ^ 39 -
        (-s + (1 - 1 / qParam) * s / qParam ^ 39) =
        1 + s - 2 * ((1 - 1 / qParam) * s / qParam ^ 39) by ring]
    linarith [show (213 / 100 : ℝ) <
      1 + 113493 / 100000 - 2 * ((115805 / 100000) * (1 / 2000000)) by norm_num]

theorem sliceA1_lt_sliceB3 {s : ℝ}
    (hs : gammaParam⁻¹ * s2Param ≤ s ∧ s ≤ gammaParam * s1Param) : sliceA1 s < sliceB3 s := by
  rw [sliceA1_eq, sliceB3_eq]
  obtain ⟨he0, heu⟩ := one_div_qParam_pow_39_bounds
  have hs_pos : 0 < s := by
    have : 0 < gammaParam⁻¹ * s2Param := mul_pos (inv_pos.mpr gammaParam_pos) s2Param_pos
    linarith
  have h1q : 0 ≤ 1 - 1 / qParam ∧ 1 - 1 / qParam ≤ 1 := by
    have : 0 < 1 / qParam ∧ 1 / qParam < 1 :=
      ⟨one_div_pos.mpr qParam_pos, (div_lt_one qParam_pos).mpr (one_lt_two.trans two_lt_qParam)⟩
    exact ⟨by linarith, by linarith⟩
  have hs_hi : s < 2 := by rw [gammaParam_def] at hs; linarith [s1Param_rational_bounds.2]
  have hrem : (1 - 1 / qParam) * s / qParam ^ 39 < 1 / 1000000 := by
    rw [div_eq_mul_one_div]
    calc (1 - 1 / qParam) * s * (1 / qParam ^ 39)
        ≤ 1 * 2 * (1 / qParam ^ 39) := mul_le_mul_of_nonneg_right
          (mul_le_mul h1q.2 hs_hi.le hs_pos.le (by norm_num)) he0.le
      _ < 1 * 2 * (1 / 2000000) := by gcongr
      _ = 1 / 1000000 := by norm_num
  linarith

/-- Exact vertical slice of $\mathcal{L}$ for $s \in [s_1, s_{\mathrm{crit}}]$. -/
theorem recurrentSetL_slice_eq_sliceIMinus {s : ℝ} (hs : s ∈ Set.Icc s1Param sCritParam) :
    {t | (s, t) ∈ recurrentSetL} = sliceIMinus s := by
  obtain ⟨hc1, _, _, _, hc5⟩ := sParam_chain_bounds
  have hmin : min (sliceA2Minus s) (sliceA2Plus s) = sliceA2Minus s :=
    min_eq_left ((slice_plus_minus_cmp s).1.mp hs.2)
  have hmax : max (sliceB2Minus s) (sliceB2Plus s) = sliceB2Minus s :=
    max_eq_left ((slice_plus_minus_cmp s).2.1.mp hs.2)
  have hbnds := slice_lengths_and_gaps_bounds ⟨hs.1, by linarith [hs.2]⟩
  have hb1_a2 : sliceB1 s ≤ sliceA2Minus s := (slice_gap_minus_cmp s).2.2.2.mp hs.1
  have hb2_a3 : sliceB2Minus s ≤ sliceA3 s := by
    linarith [(slice_gap_minus_cmp s).1, hbnds.1, hbnds.2.1]
  ext t
  simp only [Set.mem_ofPred_eq, mem_recurrentSetL_iff, mem_deltaBox_iff_slices,
    mem_deltaTri1_iff_slices, mem_deltaTri2_iff_slices, hmin, hmax,
    show gammaParam⁻¹ * s2Param ≤ s by linarith [hs.1],
    show s ≤ gammaParam * s1Param by linarith [hs.2], true_and, sliceIMinus_def, Set.mem_union,
    Set.mem_Icc]
  constructor
  · rintro ⟨⟨ha1, hb3⟩, hnot1, hnot2⟩
    by_cases ht1 : t ≤ sliceB1 s
    · exact Or.inl (Or.inl ⟨ha1, ht1⟩)
    · push Not at ht1
      have ha2 : sliceA2Minus s ≤ t := by
        by_contra hlt; push Not at hlt; exact hnot2 ⟨ht1, hlt⟩
      by_cases ht2 : t ≤ sliceB2Minus s
      · exact Or.inl (Or.inr ⟨ha2, ht2⟩)
      · push Not at ht2
        have ha3 : sliceA3 s ≤ t := by
          by_contra hlt; push Not at hlt; exact hnot1 ⟨ht2, hlt⟩
        exact Or.inr ⟨ha3, hb3⟩
  · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
    · exact ⟨⟨h1, by linarith⟩, fun ⟨h, _⟩ => by linarith, fun ⟨h, _⟩ => by linarith⟩
    · exact ⟨⟨by linarith, by linarith⟩, fun ⟨h, _⟩ => by linarith, fun ⟨_, h⟩ => by linarith⟩
    · exact ⟨⟨by linarith, h2⟩, fun ⟨_, h⟩ => by linarith, fun ⟨_, h⟩ => by linarith⟩

/-- Exact vertical slice of $\mathcal{L}$ for $s \in (s_{\mathrm{crit}}, s_2]$. -/
theorem recurrentSetL_slice_eq_sliceIPlus {s : ℝ} (hs : s ∈ Set.Ioc sCritParam s2Param) :
    {t | (s, t) ∈ recurrentSetL} = sliceIPlus s := by
  obtain ⟨hc1, _, hc3, _, hc5⟩ := sParam_chain_bounds
  have hmin : min (sliceA2Minus s) (sliceA2Plus s) = sliceA2Plus s :=
    min_eq_right ((slice_plus_minus_cmp s).2.2.1.mp hs.1.le)
  have hmax : max (sliceB2Minus s) (sliceB2Plus s) = sliceB2Plus s :=
    max_eq_right ((slice_plus_minus_cmp s).2.2.2.mp hs.1.le)
  have hbnds := slice_lengths_and_gaps_bounds ⟨by linarith [hs.1], hs.2⟩
  have hb1_a2 : sliceB1 s ≤ sliceA2Plus s := (slice_gap_plus_cmp s).2.2.2.mp hs.2
  have hb2_a3 : sliceB2Plus s ≤ sliceA3 s := by
    linarith [(slice_gap_plus_cmp s).1, hbnds.1, hbnds.2.2.1]
  ext t
  simp only [Set.mem_ofPred_eq, mem_recurrentSetL_iff, mem_deltaBox_iff_slices,
    mem_deltaTri1_iff_slices, mem_deltaTri2_iff_slices, hmin, hmax,
    show gammaParam⁻¹ * s2Param ≤ s by linarith [hs.1],
    show s ≤ gammaParam * s1Param by linarith [hs.2], true_and, sliceIPlus_def, Set.mem_union,
    Set.mem_Icc]
  constructor
  · rintro ⟨⟨ha1, hb3⟩, hnot1, hnot2⟩
    by_cases ht1 : t ≤ sliceB1 s
    · exact Or.inl (Or.inl ⟨ha1, ht1⟩)
    · push Not at ht1
      have ha2 : sliceA2Plus s ≤ t := by
        by_contra hlt; push Not at hlt; exact hnot2 ⟨ht1, hlt⟩
      by_cases ht2 : t ≤ sliceB2Plus s
      · exact Or.inl (Or.inr ⟨ha2, ht2⟩)
      · push Not at ht2
        have ha3 : sliceA3 s ≤ t := by
          by_contra hlt; push Not at hlt; exact hnot1 ⟨ht2, hlt⟩
        exact Or.inr ⟨ha3, hb3⟩
  · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
    · exact ⟨⟨h1, by linarith⟩, fun ⟨h, _⟩ => by linarith, fun ⟨h, _⟩ => by linarith⟩
    · exact ⟨⟨by linarith, by linarith⟩, fun ⟨h, _⟩ => by linarith, fun ⟨_, h⟩ => by linarith⟩
    · exact ⟨⟨by linarith, h2⟩, fun ⟨_, h⟩ => by linarith, fun ⟨_, h⟩ => by linarith⟩

/-- Exact vertical slice of $\mathcal{L}$ on the outer wings
$[\gamma^{-1} s_2, s_1] \cup [s_2, \gamma s_1]$. -/
theorem recurrentSetL_slice_eq_Icc_wings {s : ℝ}
    (hs : s ∈ Set.Icc (gammaParam⁻¹ * s2Param) s1Param ∪ Set.Icc s2Param (gammaParam * s1Param)) :
    {t | (s, t) ∈ recurrentSetL} = Set.Icc (sliceA1 s) (sliceB3 s) := by
  obtain ⟨hc1, _, _, _, hc5⟩ := sParam_chain_bounds
  ext t
  simp only [Set.mem_ofPred_eq, mem_recurrentSetL_iff, mem_deltaBox_iff_slices,
    mem_deltaTri1_iff_slices, mem_deltaTri2_iff_slices, Set.mem_Icc]
  rcases hs with ⟨hs_lo, hs_hi⟩ | ⟨hs_lo, hs_hi⟩
  · have ha2 : sliceA2Minus s ≤ sliceB1 s := (slice_gap_minus_cmp s).2.1.mp hs_hi
    have ha3 : sliceA3 s ≤ sliceB2Minus s := by linarith [(slice_gap_minus_cmp s).1]
    have hmin_le : min (sliceA2Minus s) (sliceA2Plus s) ≤ sliceB1 s := (min_le_left _ _).trans ha2
    have hmax_ge : sliceA3 s ≤ max (sliceB2Minus s) (sliceB2Plus s) := ha3.trans (le_max_left _ _)
    exact ⟨fun ⟨⟨_, _, h1, h2⟩, _, _⟩ => ⟨h1, h2⟩,
      fun ⟨h1, h2⟩ => ⟨⟨hs_lo, by linarith, h1, h2⟩,
        fun ⟨h, h'⟩ => by linarith, fun ⟨h, h'⟩ => by linarith⟩⟩
  · have ha2 : sliceA2Plus s ≤ sliceB1 s := (slice_gap_plus_cmp s).2.1.mp hs_lo
    have ha3 : sliceA3 s ≤ sliceB2Plus s := by linarith [(slice_gap_plus_cmp s).1]
    have hmin_le : min (sliceA2Minus s) (sliceA2Plus s) ≤ sliceB1 s := (min_le_right _ _).trans ha2
    have hmax_ge : sliceA3 s ≤ max (sliceB2Minus s) (sliceB2Plus s) := ha3.trans (le_max_right _ _)
    exact ⟨fun ⟨⟨_, _, h1, h2⟩, _, _⟩ => ⟨h1, h2⟩,
      fun ⟨h1, h2⟩ => ⟨⟨by linarith, hs_hi, h1, h2⟩,
        fun ⟨h, h'⟩ => by linarith, fun ⟨h, h'⟩ => by linarith⟩⟩

private def planarInteriorWitness : Set (ℝ × ℝ) :=
  {st | gammaParam⁻¹ * s2Param < st.1 ∧ st.1 < gammaParam * s1Param ∧
      sliceA1 st.1 < st.2 ∧ st.2 < sliceB3 st.1} ∩
    ({st | st.2 < sliceB1 st.1} ∪
      {st | sliceA3 st.1 < st.2} ∪
      {st | st.1 < sCritParam ∧ sliceA2Minus st.1 < st.2 ∧ st.2 < sliceB2Minus st.1} ∪
      {st | sCritParam < st.1 ∧ sliceA2Plus st.1 < st.2 ∧ st.2 < sliceB2Plus st.1} ∪
      {st | max (sliceA2Minus st.1) (sliceA2Plus st.1) < st.2 ∧
        st.2 < min (sliceB2Minus st.1) (sliceB2Plus st.1)} ∪
      {st | st.1 < s1Param} ∪
      {st | s2Param < st.1})

private theorem isOpen_planarInteriorWitness : IsOpen planarInteriorWitness := by
  have hA1 : Continuous fun st : ℝ × ℝ => sliceA1 st.1 := by unfold sliceA1 sStar; fun_prop
  have hB1 : Continuous fun st : ℝ × ℝ => sliceB1 st.1 := by unfold sliceB1 sStar; fun_prop
  have hA2m : Continuous fun st : ℝ × ℝ => sliceA2Minus st.1 := by
    unfold sliceA2Minus sStar; fun_prop
  have hB2m : Continuous fun st : ℝ × ℝ => sliceB2Minus st.1 := by
    unfold sliceB2Minus sStar; fun_prop
  have hA2p : Continuous fun st : ℝ × ℝ => sliceA2Plus st.1 := by
    unfold sliceA2Plus sStar; fun_prop
  have hB2p : Continuous fun st : ℝ × ℝ => sliceB2Plus st.1 := by
    unfold sliceB2Plus sStar; fun_prop
  have hA3 : Continuous fun st : ℝ × ℝ => sliceA3 st.1 := by unfold sliceA3 sStar; fun_prop
  have hB3 : Continuous fun st : ℝ × ℝ => sliceB3 st.1 := by unfold sliceB3 sStar; fun_prop
  have hbox : IsOpen {st : ℝ × ℝ | gammaParam⁻¹ * s2Param < st.1 ∧ st.1 < gammaParam * s1Param ∧
      sliceA1 st.1 < st.2 ∧ st.2 < sliceB3 st.1} :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt hA1 continuous_snd).inter (isOpen_lt continuous_snd hB3)))
  have h3 : IsOpen {st : ℝ × ℝ | st.1 < sCritParam ∧ sliceA2Minus st.1 < st.2 ∧
      st.2 < sliceB2Minus st.1} :=
    (isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt hA2m continuous_snd).inter (isOpen_lt continuous_snd hB2m))
  have h4 : IsOpen {st : ℝ × ℝ | sCritParam < st.1 ∧ sliceA2Plus st.1 < st.2 ∧
      st.2 < sliceB2Plus st.1} :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt hA2p continuous_snd).inter (isOpen_lt continuous_snd hB2p))
  have h5 : IsOpen {st : ℝ × ℝ | max (sliceA2Minus st.1) (sliceA2Plus st.1) < st.2 ∧
      st.2 < min (sliceB2Minus st.1) (sliceB2Plus st.1)} :=
    (isOpen_lt (hA2m.max hA2p) continuous_snd).inter
      (isOpen_lt continuous_snd (hB2m.min hB2p))
  exact hbox.inter (((((((isOpen_lt continuous_snd hB1).union (isOpen_lt hA3 continuous_snd)).union
    h3).union h4).union h5).union (isOpen_lt continuous_fst continuous_const)).union
      (isOpen_lt continuous_const continuous_fst))

private theorem planarInteriorWitness_subset_recurrentSetL :
    planarInteriorWitness ⊆ recurrentSetL := by
  rintro ⟨s, t⟩ ⟨⟨hs1, hs2, ht1, ht2⟩, hcases⟩
  rw [mem_recurrentSetL_iff, mem_deltaBox_iff_slices, mem_deltaTri1_iff_slices,
    mem_deltaTri2_iff_slices]
  refine ⟨⟨hs1.le, hs2.le, ht1.le, ht2.le⟩, ?_⟩
  have hs_pos : 0 < s := by
    have : 0 < gammaParam⁻¹ * s2Param := mul_pos (inv_pos.mpr gammaParam_pos) s2Param_pos
    linarith
  have hq39 : 0 < qParam ^ 39 := pow_pos qParam_pos 39
  have hb1_lt_b2 : sliceB1 s < min (sliceB2Minus s) (sliceB2Plus s) := by
    rw [lt_min_iff, sliceB1_eq, sliceB2Minus_eq, sliceB2Plus_eq]
    have hp : 1 / pParam < 1 := (div_lt_one pParam_pos).mpr (one_lt_two.trans two_lt_pParam)
    have hq : 0 < 1 - 1 / qParam := by
      rw [sub_pos, div_lt_one qParam_pos]; exact one_lt_two.trans two_lt_qParam
    have hqs : 0 < (1 - 1 / qParam) * s := mul_pos hq hs_pos
    have hterm : 0 < (1 - 1 / qParam) * s / qParam ^ 39 := by positivity
    have hmul : (1 - 1 / qParam) * (1 + 1 / qParam ^ 39) * s =
        (1 - 1 / qParam) * s + (1 - 1 / qParam) * s / qParam ^ 39 := by ring
    rw [hmul]; exact ⟨by linarith, by linarith⟩
  have ha2_lt_a3 : max (sliceA2Minus s) (sliceA2Plus s) < sliceA3 s := by
    rw [max_lt_iff, sliceA2Minus_eq, sliceA2Plus_eq, sliceA3_eq]
    have hp : 0 < 1 - 1 / pParam := by
      rw [sub_pos, div_lt_one pParam_pos]; exact one_lt_two.trans two_lt_pParam
    have hq : 1 / qParam < 1 := (div_lt_one qParam_pos).mpr (one_lt_two.trans two_lt_qParam)
    have hqs : (1 / qParam) * s < 1 * s := mul_lt_mul_of_pos_right hq hs_pos
    exact ⟨by linarith, by linarith⟩
  have hle_b : min (sliceB2Minus s) (sliceB2Plus s) ≤ max (sliceB2Minus s) (sliceB2Plus s) :=
    (min_le_left _ _).trans (le_max_left _ _)
  have hle_a : min (sliceA2Minus s) (sliceA2Plus s) ≤ max (sliceA2Minus s) (sliceA2Plus s) :=
    (min_le_left _ _).trans (le_max_left _ _)
  rcases hcases with (((((h1 | h2) | h3) | h4) | h5) | h6) | h7
  · change t < sliceB1 s at h1
    exact ⟨fun ⟨h, _⟩ => by linarith, fun ⟨h, _⟩ => by linarith⟩
  · change sliceA3 s < t at h2
    exact ⟨fun ⟨_, h⟩ => by linarith, fun ⟨_, h⟩ => by linarith⟩
  · obtain ⟨hsc, ha, hb⟩ : s < sCritParam ∧ sliceA2Minus s < t ∧ t < sliceB2Minus s := h3
    rw [min_eq_left ((slice_plus_minus_cmp s).1.mp hsc.le),
      max_eq_left ((slice_plus_minus_cmp s).2.1.mp hsc.le)]
    exact ⟨fun ⟨h, _⟩ => by linarith, fun ⟨_, h⟩ => by linarith⟩
  · obtain ⟨hsc, ha, hb⟩ : sCritParam < s ∧ sliceA2Plus s < t ∧ t < sliceB2Plus s := h4
    rw [min_eq_right ((slice_plus_minus_cmp s).2.2.1.mp hsc.le),
      max_eq_right ((slice_plus_minus_cmp s).2.2.2.mp hsc.le)]
    exact ⟨fun ⟨h, _⟩ => by linarith, fun ⟨_, h⟩ => by linarith⟩
  · obtain ⟨ha, hb⟩ : max (sliceA2Minus s) (sliceA2Plus s) < t ∧
        t < min (sliceB2Minus s) (sliceB2Plus s) := h5
    exact ⟨fun ⟨h, _⟩ => by linarith, fun ⟨_, h⟩ => by linarith⟩
  · change s < s1Param at h6
    have ha2 : sliceA2Minus s ≤ sliceB1 s := (slice_gap_minus_cmp s).2.1.mp h6.le
    have ha3 : sliceA3 s ≤ sliceB2Minus s := by linarith [(slice_gap_minus_cmp s).1]
    have hmin_le : min (sliceA2Minus s) (sliceA2Plus s) ≤ sliceB1 s := (min_le_left _ _).trans ha2
    have hmax_ge : sliceA3 s ≤ max (sliceB2Minus s) (sliceB2Plus s) := ha3.trans (le_max_left _ _)
    exact ⟨fun ⟨h, h'⟩ => by linarith, fun ⟨h, h'⟩ => by linarith⟩
  · change s2Param < s at h7
    have ha2 : sliceA2Plus s ≤ sliceB1 s := (slice_gap_plus_cmp s).2.1.mp h7.le
    have ha3 : sliceA3 s ≤ sliceB2Plus s := by linarith [(slice_gap_plus_cmp s).1]
    have hmin_le : min (sliceA2Minus s) (sliceA2Plus s) ≤ sliceB1 s := (min_le_right _ _).trans ha2
    have hmax_ge : sliceA3 s ≤ max (sliceB2Minus s) (sliceB2Plus s) := ha3.trans (le_max_right _ _)
    exact ⟨fun ⟨h, h'⟩ => by linarith, fun ⟨h, h'⟩ => by linarith⟩

/-- Every point of `openSliceTarget s` for $s \in [s_1, s_2]$ belongs simultaneously to the
planar interior of $\mathcal{L}$ and to the 1D interior of $I_s^\pm$. -/
theorem mem_interior_recurrentSetL_and_slice_of_mem_openSliceTarget {s t : ℝ}
    (hs : s ∈ Set.Icc s1Param s2Param) (ht : t ∈ openSliceTarget s) :
    (s, t) ∈ interior recurrentSetL ∧
      t ∈ interior (if s ≤ sCritParam then sliceIMinus s else sliceIPlus s) := by
  obtain ⟨hc1, _, _, _, hc5⟩ := sParam_chain_bounds
  have hs_open_box : gammaParam⁻¹ * s2Param < s ∧ s < gammaParam * s1Param :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨hlen1, _, _, hlen3, _, _, _, _⟩ := slice_lengths_and_gaps_bounds hs
  constructor
  · refine interior_maximal planarInteriorWitness_subset_recurrentSetL
      isOpen_planarInteriorWitness ?_
    rw [openSliceTarget_def] at ht
    rcases ht with (⟨h1, h2⟩ | hmid) | ⟨h1, h2⟩
    · have hb1_b3 : sliceB1 s < sliceB3 s := by
        linarith [(slice_gap_minus_cmp s).2.2.2.mp hs.1, (slice_gap_minus_cmp s).1]
      exact ⟨⟨hs_open_box.1, hs_open_box.2, h1, h2.trans hb1_b3⟩,
        Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h2)))))⟩
    · by_cases hsc : s ≤ sCritParam
      · simp only [hsc, ite_true, Set.mem_Ioo] at hmid
        obtain ⟨ha2, hb2⟩ := hmid
        have hb1_m := (slice_gap_minus_cmp s).2.2.2.mp hs.1
        have ha1_a2 : sliceA1 s < sliceA2Minus s := by linarith
        have hb2_b3 : sliceB2Minus s < sliceB3 s := by linarith [(slice_gap_minus_cmp s).1]
        refine ⟨⟨hs_open_box.1, hs_open_box.2, ha1_a2.trans ha2, hb2.trans hb2_b3⟩, ?_⟩
        rcases eq_or_lt_of_le hsc with rfl | hlt
        · have ha_eq : sliceA2Plus sCritParam = sliceA2Minus sCritParam := by
            linarith [(slice_plus_minus_cmp sCritParam).1.mp le_rfl,
              (slice_plus_minus_cmp sCritParam).2.2.1.mp le_rfl]
          have hb_eq : sliceB2Plus sCritParam = sliceB2Minus sCritParam := by
            linarith [(slice_plus_minus_cmp sCritParam).2.1.mp le_rfl,
              (slice_plus_minus_cmp sCritParam).2.2.2.mp le_rfl]
          exact Or.inl (Or.inl (Or.inr ⟨by rw [ha_eq, max_self]; exact ha2,
            by rw [hb_eq, min_self]; exact hb2⟩))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hlt, ha2, hb2⟩))))
      · simp only [hsc, ite_false, Set.mem_Ioo] at hmid
        push Not at hsc
        obtain ⟨ha2, hb2⟩ := hmid
        have hb1_p := (slice_gap_plus_cmp s).2.2.2.mp hs.2
        have ha1_a2 : sliceA1 s < sliceA2Plus s := by linarith
        have hb2_b3 : sliceB2Plus s < sliceB3 s := by linarith [(slice_gap_plus_cmp s).1]
        exact ⟨⟨hs_open_box.1, hs_open_box.2, ha1_a2.trans ha2, hb2.trans hb2_b3⟩,
          Or.inl (Or.inl (Or.inl (Or.inr ⟨hsc, ha2, hb2⟩)))⟩
    · have ha1_a3 : sliceA1 s < sliceA3 s := by
        linarith [(slice_gap_minus_cmp s).2.2.2.mp hs.1, (slice_gap_minus_cmp s).1]
      exact ⟨⟨hs_open_box.1, hs_open_box.2, ha1_a3.trans h1, h2⟩,
        Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h1)))))⟩
  · have hopen : IsOpen (openSliceTarget s) := by
      rw [openSliceTarget_def]
      by_cases hsc : s ≤ sCritParam <;> simp only [hsc, ite_true, ite_false] <;>
        exact (isOpen_Ioo.union isOpen_Ioo).union isOpen_Ioo
    refine interior_maximal ?_ hopen ht
    intro u hu
    rw [openSliceTarget_def] at hu
    by_cases hsc : s ≤ sCritParam
    · simp only [hsc, ite_true, sliceIMinus_def] at hu ⊢
      rcases hu with (h | h) | h
      · exact Or.inl (Or.inl (Set.Ioo_subset_Icc_self h))
      · exact Or.inl (Or.inr (Set.Ioo_subset_Icc_self h))
      · exact Or.inr (Set.Ioo_subset_Icc_self h)
    · simp only [hsc, ite_false, sliceIPlus_def] at hu ⊢
      rcases hu with (h | h) | h
      · exact Or.inl (Or.inl (Set.Ioo_subset_Icc_self h))
      · exact Or.inl (Or.inr (Set.Ioo_subset_Icc_self h))
      · exact Or.inr (Set.Ioo_subset_Icc_self h)

/-- Planar interior inclusion for the outer open wings. -/
theorem mem_interior_recurrentSetL_of_mem_wings {s t : ℝ}
    (hs : s ∈ Set.Ioo (gammaParam⁻¹ * s2Param) s1Param ∪ Set.Ioo s2Param (gammaParam * s1Param))
    (ht : t ∈ Set.Ioo (sliceA1 s) (sliceB3 s)) :
    (s, t) ∈ interior recurrentSetL := by
  obtain ⟨hc1, _, _, _, hc5⟩ := sParam_chain_bounds
  refine interior_maximal planarInteriorWitness_subset_recurrentSetL
    isOpen_planarInteriorWitness ?_
  rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨⟨h1, by linarith, ht.1, ht.2⟩, Or.inl (Or.inr h2)⟩
  · exact ⟨⟨by linarith, h2, ht.1, ht.2⟩, Or.inr h1⟩

/-- The benchmark point $(s_{\mathrm{crit}}, 0)$ lies in the planar interior of $\mathcal{L}$. -/
theorem sCritParam_zero_mem_interior_recurrentSetL :
    (sCritParam, (0 : ℝ)) ∈ interior recurrentSetL := by
  obtain ⟨_, _, hc3, hc4, _⟩ := sParam_chain_bounds
  have hq0 : 0 < qParam := qParam_pos
  have hp0 : 0 < pParam := pParam_pos
  have hq39 : 0 < qParam ^ 39 := pow_pos hq0 39
  have h1q_sub : 0 ≤ 1 - 1 / qParam ∧ 1 - 1 / qParam ≤ 1 := by
    have : 0 < 1 / qParam ∧ 1 / qParam < 1 :=
      ⟨by positivity, (div_lt_one hq0).mpr (one_lt_two.trans two_lt_qParam)⟩
    exact ⟨by linarith, by linarith⟩
  have hrem_pos : 0 ≤ (1 - 1 / qParam) / qParam ^ 39 := div_nonneg h1q_sub.1 hq39.le
  have hrem_hi : (1 - 1 / qParam) / qParam ^ 39 < 1 / 2000000 := by
    rw [div_eq_mul_one_div]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) h1q_sub.2)
      one_div_qParam_pow_39_bounds.2
  have ht : (0 : ℝ) ∈ openSliceTarget sCritParam := by
    rw [openSliceTarget_def]; simp only [le_rfl, ite_true]
    refine Or.inl (Or.inr ⟨?_, ?_⟩)
    · rw [sliceA2Minus_eq]
      have h1q : 1 / (266303 / 100000 : ℝ) < 1 / qParam := by have := qParam_bounds.2; gcongr
      have hcoef : 0 < 1 / qParam - (1 - 1 / qParam) / qParam ^ 39 := by linarith
      nlinarith [sCritParam_pos]
    · have hb_eq : sliceB2Minus sCritParam = sliceB2Plus sCritParam := by
        linarith [(slice_plus_minus_cmp sCritParam).2.1.mp le_rfl,
          (slice_plus_minus_cmp sCritParam).2.2.2.mp le_rfl]
      rw [hb_eq, sliceB2Plus_eq]
      have h1p : 1 / (353893 / 100000 : ℝ) < 1 / pParam := by have := pParam_bounds.2; gcongr
      have hsc_pos := sCritParam_pos
      have hsc_u := sCritParam_rational_bounds.2
      have hrem2 : (1 - 1 / qParam) * sCritParam / qParam ^ 39 < 2 * (1 / 2000000) := by
        rw [show (1 - 1 / qParam) * sCritParam / qParam ^ 39 =
            sCritParam * ((1 - 1 / qParam) / qParam ^ 39) by ring]
        exact mul_lt_mul'' (by linarith) hrem_hi hsc_pos.le hrem_pos
      linarith
  exact (mem_interior_recurrentSetL_and_slice_of_mem_openSliceTarget ⟨hc3.le, hc4.le⟩ ht).1

theorem recurrentSetL_nonempty : recurrentSetL.Nonempty :=
  ⟨(sCritParam, 0), interior_subset sCritParam_zero_mem_interior_recurrentSetL⟩

end Papers.arxiv_1306_5879
