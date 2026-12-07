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

public import Papers.arxiv_1306_5879.ReturnMaps
import Mathlib.Tactic

/-!
# Base Square Coverings for $J_s$ and $D_1$

Formalizes Section 4 (`H.tex`, lines 544–657) of M. Pourbarat, *Stable intersection of
middle-$\alpha$ Cantor sets* (`arXiv:1306.5879v2`), under standard Lean axioms: the 14-square
covering of $J_s$ and the $D_1$ covering with bridge $(T_{14}, T_{85})$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1306_5879

open scoped BigOperators

/-! ### Base interval $J_s$, square return maps $T_{ij}$, and bridge maps $T_{14}, T_{85}$ -/

/-- Base projection interval $J_s$ of the 14 squares $D$. -/
noncomputable def intervalJs (s : ℝ) : Set ℝ :=
  Set.Icc (-(1 - 1 / qParam + 1 / qParam ^ 2) * s / qParam ^ 38)
    (1 / pParam ^ 29 - (1 - 1 / qParam) * s / qParam ^ 39)
theorem intervalJs_def (s : ℝ) :
    intervalJs s = Set.Icc (-(1 - 1 / qParam + 1 / qParam ^ 2) * s / qParam ^ 38)
      (1 / pParam ^ 29 - (1 - 1 / qParam) * s / qParam ^ 39) := by unfold intervalJs; rfl
@[simp, grind =]
theorem mem_intervalJs_iff (s t : ℝ) :
    t ∈ intervalJs s ↔ -(1 - 1 / qParam + 1 / qParam ^ 2) * s / qParam ^ 38 ≤ t ∧
      t ≤ 1 / pParam ^ 29 - (1 - 1 / qParam) * s / qParam ^ 39 := by
  rw [intervalJs_def, Set.mem_Icc]

/-- Exact rewrite of `intervalJs s` in terms of `sStar s` matching `H.tex` lines 545–546. -/
theorem intervalJs_eq_sStar (s : ℝ) :
    intervalJs s = Set.Icc
      (0 - qParam * (pParam - 1) / (pParam * (qParam - 1)) *
        (1 - 1 / qParam + 1 / qParam ^ 2) * sStar s / qParam ^ 38)
      (1 / pParam ^ 29 - qParam * (pParam - 1) / (pParam * (qParam - 1)) *
        (1 - 1 / qParam) * sStar s / qParam ^ 39) := by
  have hmul : qParam * (pParam - 1) / (pParam * (qParam - 1)) * sStar s = s := by
    rw [← sCritParam_def, sCritParam_mul_sStar]
  rw [intervalJs_def]; congr 1 <;> (conv_lhs => rw [← hmul]); all_goals ring

/-- Left binary digits $(a_0, \dots, a_{30})$ for column index `j : Fin 4`. -/
def squareDigitsA (j : Fin 4) : Fin 31 → ℝ := fun k ↦
  if k = 29 then (if j = 2 ∨ j = 3 then 1 else 0)
  else if k = 30 then (if j = 1 ∨ j = 3 then 1 else 0) else 0
theorem squareDigitsA_def (j : Fin 4) : squareDigitsA j = fun k ↦
    if k = 29 then (if j = 2 ∨ j = 3 then 1 else 0)
    else if k = 30 then (if j = 1 ∨ j = 3 then 1 else 0) else 0 := by unfold squareDigitsA; rfl
@[simp, grind =]
theorem squareDigitsA_apply (j : Fin 4) (k : Fin 31) : squareDigitsA j k =
    if k = 29 then (if j = 2 ∨ j = 3 then 1 else 0)
    else if k = 30 then (if j = 1 ∨ j = 3 then 1 else 0) else 0 := by rw [squareDigitsA_def]
theorem squareDigitsA_binary (j : Fin 4) (k : Fin 31) :
    squareDigitsA j k = 0 ∨ squareDigitsA j k = 1 := by
  rw [squareDigitsA_apply]; split_ifs <;> simp

/-- Right binary digits $(b_0, \dots, b_{39})$ for row index `i : Fin 4`. -/
def squareDigitsB (i : Fin 4) : Fin 40 → ℝ := fun k ↦
  if k = 38 then (if i = 2 ∨ i = 3 then 1 else 0)
  else if k = 39 then (if i = 1 ∨ i = 3 then 1 else 0) else 0
theorem squareDigitsB_def (i : Fin 4) : squareDigitsB i = fun k ↦
    if k = 38 then (if i = 2 ∨ i = 3 then 1 else 0)
    else if k = 39 then (if i = 1 ∨ i = 3 then 1 else 0) else 0 := by unfold squareDigitsB; rfl
@[simp, grind =]
theorem squareDigitsB_apply (i : Fin 4) (k : Fin 40) : squareDigitsB i k =
    if k = 38 then (if i = 2 ∨ i = 3 then 1 else 0)
    else if k = 39 then (if i = 1 ∨ i = 3 then 1 else 0) else 0 := by rw [squareDigitsB_def]
theorem squareDigitsB_binary (i : Fin 4) (k : Fin 40) :
    squareDigitsB i k = 0 ∨ squareDigitsB i k = 1 := by
  rw [squareDigitsB_apply]; split_ifs <;> simp

/-- Translation constant $a_{i+1,j+1}$ (`i` indexes `y`/`b`, `j` indexes `x`/`a`). -/
noncomputable def squareReturnShift (s : ℝ) (i j : Fin 4) : ℝ :=
  returnShift s (squareDigitsA j) (squareDigitsB i)
theorem squareReturnShift_def (s : ℝ) (i j : Fin 4) :
    squareReturnShift s i j = returnShift s (squareDigitsA j) (squareDigitsB i) := by
  unfold squareReturnShift; rfl

/-- Return map $T_{i+1,j+1}$ associated with square $C_{i+1,j+1}$. -/
noncomputable def squareReturnMap (s : ℝ) (i j : Fin 4) : ℝ → ℝ :=
  returnMap s (squareDigitsA j) (squareDigitsB i)
theorem squareReturnMap_def (s : ℝ) (i j : Fin 4) :
    squareReturnMap s i j = returnMap s (squareDigitsA j) (squareDigitsB i) := by
  unfold squareReturnMap; rfl
@[simp, grind =]
theorem squareReturnMap_apply (s : ℝ) (i j : Fin 4) (t : ℝ) :
    squareReturnMap s i j t = pParam ^ 31 * t + squareReturnShift s i j := by
  rw [squareReturnMap_def, returnMap_def, squareReturnShift_def]
theorem isBinaryReturnMap_squareReturnMap (s : ℝ) (i j : Fin 4) :
    IsBinaryReturnMap s (squareReturnMap s i j) := by
  rw [squareReturnMap_def]
  exact IsBinaryReturnMap.single (squareDigitsA_binary j) (squareDigitsB_binary i)

private theorem sum_fin_update {n : ℕ} {k0 : Fin n} {f : Fin n → ℝ} (hf : f k0 = 0) (c x : ℝ) :
    (∑ k : Fin n, (if k = k0 then c else f k) / x ^ (k : ℕ)) =
      c / x ^ (k0 : ℕ) + ∑ k : Fin n, f k / x ^ (k : ℕ) := by
  have hs : ∀ k : Fin n, (if k = k0 then c else f k) / x ^ (k : ℕ) =
      (if k = k0 then c / x ^ (k : ℕ) else 0) + f k / x ^ (k : ℕ) := fun k ↦ by
    by_cases h : k = k0
    · subst h; simp [hf]
    · simp [h]
  simp [hs, Finset.sum_add_distrib]

private theorem sum_fin_two_ite {n : ℕ} {k1 k2 : Fin n} (hne : k1 ≠ k2) (c1 c2 x : ℝ) :
    (∑ k : Fin n, (if k = k1 then c1 else if k = k2 then c2 else 0) / x ^ (k : ℕ)) =
      c1 / x ^ (k1 : ℕ) + c2 / x ^ (k2 : ℕ) := by
  rw [sum_fin_update (by simp [hne]) c1 x, sum_fin_update (f := fun _ ↦ 0) rfl c2 x]; simp

/-- Closed-form expression for `squareReturnShift s i j` using $p^{31} = q^{40}$. -/
theorem squareReturnShift_eq (s : ℝ) (i j : Fin 4) :
    squareReturnShift s i j = (pParam - 1) / pParam *
      (-(pParam ^ 2 * (if j = 2 ∨ j = 3 then 1 else 0) +
          pParam * (if j = 1 ∨ j = 3 then 1 else 0)) +
        (qParam ^ 2 * (if i = 2 ∨ i = 3 then 1 else 0) +
          qParam * (if i = 1 ∨ i = 3 then 1 else 0)) * sStar s) := by
  have hp := pParam_ne_zero; have hq := qParam_ne_zero
  have hpq : pParam ^ 30 * pParam = qParam ^ 40 := by
    rw [← pow_succ, pParam_pow_31_eq_qParam_pow_40]
  rw [squareReturnShift_def, returnShift_def,
    show ∑ k : Fin 31, squareDigitsA j k / pParam ^ (k : ℕ) = _ from by
      simpa [squareDigitsA_apply] using
        sum_fin_two_ite (by decide : (29 : Fin 31) ≠ 30) _ _ pParam,
    show ∑ k : Fin 40, squareDigitsB i k / qParam ^ (k : ℕ) = _ from by
      simpa [squareDigitsB_apply] using
        sum_fin_two_ite (by decide : (38 : Fin 40) ≠ 39) _ _ qParam]
  field_simp; linear_combination ((if i = 2 ∨ i = 3 then (1 : ℝ) else 0) * qParam +
    (if i = 1 ∨ i = 3 then 1 else 0)) * (pParam - 1) * sStar s * hpq

/-- Lower bridge return map $T_{14}$ (`squareReturnMap s 0 3`). -/
noncomputable def returnMap14 (s : ℝ) : ℝ → ℝ := squareReturnMap s 0 3
theorem returnMap14_def (s : ℝ) : returnMap14 s = squareReturnMap s 0 3 := by
  unfold returnMap14; rfl
@[simp, grind =]
theorem returnMap14_apply (s t : ℝ) :
    returnMap14 s t = pParam ^ 31 * t + (pParam - 1) / pParam * (-pParam ^ 2 - pParam) := by
  rw [returnMap14_def, squareReturnMap_apply, squareReturnShift_eq]
  simp only [Fin.reduceEq, or_self, ↓reduceIte, or_true, mul_one, mul_zero, add_zero, zero_mul]
  ring
theorem isBinaryReturnMap_returnMap14 (s : ℝ) : IsBinaryReturnMap s (returnMap14 s) := by
  rw [returnMap14_def]; exact isBinaryReturnMap_squareReturnMap s 0 3

/-- Upper bridge return map $T_{85}$ (`a_{28}=1` only, `b_{37}=b_{38}=b_{39}=1` only). -/
noncomputable def returnMap85 (s : ℝ) : ℝ → ℝ :=
  returnMap s (fun k ↦ if k = 28 then 1 else 0)
    (fun k ↦ if k = 37 ∨ k = 38 ∨ k = 39 then 1 else 0)
theorem returnMap85_def (s : ℝ) :
    returnMap85 s = returnMap s (fun k ↦ if k = 28 then 1 else 0)
      (fun k ↦ if k = 37 ∨ k = 38 ∨ k = 39 then 1 else 0) := by unfold returnMap85; rfl
@[simp, grind =]
theorem returnMap85_apply (s t : ℝ) : returnMap85 s t = pParam ^ 31 * t +
    (pParam - 1) / pParam * (-pParam ^ 3 + (qParam ^ 3 + qParam ^ 2 + qParam) * sStar s) := by
  have hsumA : (∑ k : Fin 31, (if k = 28 then (1 : ℝ) else 0) / pParam ^ (k : ℕ)) =
      1 / pParam ^ 28 := by
    rw [sum_fin_update (k0 := 28) (f := fun _ ↦ 0) rfl 1 pParam,
      show ((28 : Fin 31) : ℕ) = 28 from rfl]; simp
  have hsumB : (∑ k : Fin 40, (if k = 37 ∨ k = 38 ∨ k = 39 then (1 : ℝ) else 0) /
      qParam ^ (k : ℕ)) = 1 / qParam ^ 37 + 1 / qParam ^ 38 + 1 / qParam ^ 39 := by
    have hs : ∀ k : Fin 40, (if k = 37 ∨ k = 38 ∨ k = 39 then (1 : ℝ) else 0) / qParam ^ (k : ℕ) =
        (if k = 37 then 1 / qParam ^ (k : ℕ) else 0) +
          (if k = 38 then 1 / qParam ^ (k : ℕ) else 0) +
          (if k = 39 then 1 / qParam ^ (k : ℕ) else 0) := fun k ↦ by
      by_cases h1 : k = 37 <;> by_cases h2 : k = 38 <;> by_cases h3 : k = 39 <;> simp [h1, h2, h3]
    simp [hs, Finset.sum_add_distrib]
  have hp := pParam_ne_zero; have hq := qParam_ne_zero
  have hpq : pParam ^ 30 * pParam = qParam ^ 40 := by
    rw [← pow_succ, pParam_pow_31_eq_qParam_pow_40]
  rw [returnMap85_def, returnMap_def, returnShift_def, hsumA, hsumB]; field_simp
  linear_combination (qParam ^ 2 + qParam + 1) * (pParam - 1) * sStar s * hpq
theorem isBinaryReturnMap_returnMap85 (s : ℝ) : IsBinaryReturnMap s (returnMap85 s) := by
  rw [returnMap85_def]
  exact IsBinaryReturnMap.single (fun _ ↦ by split_ifs <;> simp) (fun _ ↦ by split_ifs <;> simp)

/-! ### Tight slice enclosures and generic Type (i)–(ii) shift lemmas -/

private theorem mul_Ioo {x y x1 x2 y1 y2 : ℝ} (hx : x1 < x ∧ x < x2) (hy : y1 < y ∧ y < y2)
    (hx1 : 0 ≤ x1) (hy1 : 0 ≤ y1) : x1 * y1 < x * y ∧ x * y < x2 * y2 :=
  ⟨mul_lt_mul'' hx.1 hy.1 hx1 hy1, mul_lt_mul'' hx.2 hy.2 (hx1.trans hx.1.le) (hy1.trans hy.1.le)⟩
private theorem add_Ioo {x y x1 x2 y1 y2 : ℝ} (hx : x1 < x ∧ x < x2) (hy : y1 < y ∧ y < y2) :
    x1 + y1 < x + y ∧ x + y < x2 + y2 := ⟨add_lt_add hx.1 hy.1, add_lt_add hx.2 hy.2⟩
private theorem sub_Ioo {x y x1 x2 y1 y2 : ℝ} (hx : x1 < x ∧ x < x2) (hy : y1 < y ∧ y < y2) :
    x1 - y2 < x - y ∧ x - y < x2 - y1 := ⟨sub_lt_sub hx.1 hy.2, sub_lt_sub hx.2 hy.1⟩
private theorem neg_Ioo {x x1 x2 : ℝ} (hx : x1 < x ∧ x < x2) : -x2 < -x ∧ -x < -x1 :=
  ⟨neg_lt_neg hx.2, neg_lt_neg hx.1⟩
private theorem add_c_Ioo {x x1 x2 : ℝ} (hx : x1 < x ∧ x < x2) (c : ℝ) :
    x1 + c < x + c ∧ x + c < x2 + c := ⟨by linarith [hx.1], by linarith [hx.2]⟩

private theorem sCritParam_tight_bounds :
    114881 / 100000 < sCritParam ∧ sCritParam < 114884 / 100000 := by
  rw [sCritParam_def]; have hp1 : 0 < pParam - 1 := by linarith [pParam_bounds.1]
  have hq1 : 0 < qParam - 1 := by linarith [qParam_bounds.1]
  have hp := pParam_pos; have hq := qParam_pos
  have hn := mul_Ioo qParam_bounds (add_c_Ioo pParam_bounds (-1)) (by norm_num) (by norm_num)
  have hd := mul_Ioo pParam_bounds (add_c_Ioo qParam_bounds (-1)) (by norm_num) (by norm_num)
  exact ⟨lt_trans (by norm_num) (div_lt_div₀ hn.1 hd.2.le (by positivity) (by positivity)),
    lt_trans (div_lt_div₀ hn.2 hd.1.le (by norm_num) (by norm_num)) (by norm_num)⟩

private theorem s_bounds_of_mem_Icc {s : ℝ} (hs : s ∈ Set.Icc s1Param s2Param) :
    113479 / 100000 < s ∧ s < 115815 / 100000 := by
  obtain ⟨hd1l, _, _, hd2u⟩ := deltaParam_bounds; obtain ⟨hss1, hss2⟩ := sStar_mem_Icc_delta hs
  have hp := mul_Ioo sCritParam_tight_bounds ⟨hd1l.trans_le hss1, hss2.trans_lt hd2u⟩
    (by norm_num) (by norm_num)
  rw [sCritParam_mul_sStar] at hp; exact ⟨by linarith [hp.1], by linarith [hp.2]⟩

private theorem rem_q39_lt {s : ℝ} (hs : s ∈ Set.Icc s1Param s2Param) :
    0 ≤ (1 - 1 / qParam) * s / qParam ^ 39 ∧
      (1 - 1 / qParam) * s / qParam ^ 39 < 115815 / 100000 * (1 / 2000000) := by
  obtain ⟨he0, heu⟩ := one_div_qParam_pow_39_bounds
  have hsb := s_bounds_of_mem_Icc hs; have hs0 : 0 < s := by linarith [hsb.1]
  have hq := qParam_pos
  have hq1l : 0 ≤ 1 - 1 / qParam :=
    sub_nonneg.mpr ((div_le_one hq).mpr (one_lt_two.trans two_lt_qParam).le)
  refine ⟨by positivity, ?_⟩; rw [div_eq_mul_one_div]
  exact mul_lt_mul'' (lt_of_le_of_lt (mul_le_of_le_one_left hs0.le
    (sub_le_self _ (by positivity))) hsb.2) heu (mul_nonneg hq1l hs0.le) he0.le

private theorem slice_tight_bounds {s : ℝ} (hs : s ∈ Set.Icc s1Param s2Param) :
    708 / 1000 < sliceB1 s - sliceA1 s ∧
      (s ≤ sCritParam → 708 / 1000 < sliceB2Minus s - sliceA2Minus s ∧
        sliceA2Minus s - sliceB1 s < 9 / 1000) ∧
      (sCritParam < s → 708 / 1000 < sliceB2Plus s - sliceA2Plus s ∧
        sliceA2Plus s - sliceB1 s < 9 / 1000) ∧
      1 - sliceB1 s < 1441 / 1000 ∧ 2134 / 1000 < sliceB3 s - sliceA1 s ∧
      1 - sliceB3 s < 9 / 1000 := by
  obtain ⟨_, _⟩ := pParam_bounds; obtain ⟨_, _⟩ := qParam_bounds
  obtain ⟨_, hrem⟩ := rem_q39_lt hs; have hsb := s_bounds_of_mem_Icc hs
  have hp := pParam_pos; have hq := qParam_pos
  have h1p : 1 / (353893 / 100000 : ℝ) < 1 / pParam ∧ 1 / pParam < 1 / (353892 / 100000) :=
    ⟨by gcongr, by gcongr⟩
  have h1q : 1 / (266303 / 100000 : ℝ) < 1 / qParam ∧ 1 / qParam < 1 / (266302 / 100000) :=
    ⟨by gcongr, by gcongr⟩
  have hqs := mul_Ioo h1q hsb (by norm_num) (by norm_num)
  have h1qs := mul_Ioo (⟨by linarith [h1q.2], by linarith [h1q.1]⟩ :
    1 - 1 / (266302 / 100000) < 1 - 1 / qParam ∧ 1 - 1 / qParam < 1 - 1 / (266303 / 100000))
    hsb (by norm_num) (by norm_num)
  have h12qs := mul_Ioo (⟨by linarith [h1q.2], by linarith [h1q.1]⟩ :
    1 - 2 * (1 / (266302 / 100000)) < 1 - 2 * (1 / qParam) ∧
      1 - 2 * (1 / qParam) < 1 - 2 * (1 / (266303 / 100000))) hsb (by norm_num) (by norm_num)
  refine ⟨?_, fun _ ↦ ⟨?_, ?_⟩, fun hsc ↦ ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have : sliceB1 s - sliceA1 s = 1 / pParam + 1 / qParam * s -
      2 * ((1 - 1 / qParam) * s / qParam ^ 39) := by rw [sliceB1_eq, sliceA1_eq]; ring
    linarith [h1p.1, hqs.1]
  · have : sliceB2Minus s - sliceA2Minus s = 1 - (1 - 2 * (1 / qParam)) * s -
      2 * ((1 - 1 / qParam) * s / qParam ^ 39) := by rw [sliceB2Minus_eq, sliceA2Minus_eq]; ring
    linarith [h12qs.2]
  · have : sliceA2Minus s - sliceB1 s = -(1 / pParam) + (1 - 2 * (1 / qParam)) * s +
      2 * ((1 - 1 / qParam) * s / qParam ^ 39) := by rw [sliceA2Minus_eq, sliceB1_eq]; ring
    linarith [h1p.1, h12qs.2]
  · have hsc_lo : (114881 / 100000 : ℝ) < s := by
      rw [← sCritParam_mul_sStar s]
      have h2 : (1 : ℝ) < sStar s := by rw [← sStar_sCritParam]; exact sStar_strictMono hsc
      linarith [mul_lt_mul'' sCritParam_tight_bounds.1 h2 (by norm_num) (by norm_num)]
    have : sliceB2Plus s - sliceA2Plus s = 2 * (1 / pParam) - 1 + s -
      2 * ((1 - 1 / qParam) * s / qParam ^ 39) := by rw [sliceB2Plus_eq, sliceA2Plus_eq]; ring
    linarith [h1p.1]
  · have : sliceA2Plus s - sliceB1 s = 1 - 2 * (1 / pParam) - 1 / qParam * s +
      2 * ((1 - 1 / qParam) * s / qParam ^ 39) := by rw [sliceA2Plus_eq, sliceB1_eq]; ring
    linarith [h1p.1, hqs.1]
  · have : 1 - sliceB1 s = 1 - 1 / pParam + (1 - 1 / qParam) * s +
      (1 - 1 / qParam) * s / qParam ^ 39 := by rw [sliceB1_eq]; ring
    linarith [h1p.1, h1qs.2]
  · have : sliceB3 s - sliceA1 s = 1 + s - 2 * ((1 - 1 / qParam) * s / qParam ^ 39) := by
      rw [sliceB3_eq, sliceA1_eq]; ring
    linarith [hsb.1]
  · rw [sliceB3_eq]; linarith

private theorem one_sub_self_mem_openSliceTarget_iff (s u : ℝ) :
    1 - s - u ∈ openSliceTarget s ↔ u ∈ openSliceTarget s := by
  have heq : 1 - s - sliceB1 s = sliceA3 s ∧ 1 - s - sliceA1 s = sliceB3 s ∧
      1 - s - sliceB2Minus s = sliceA2Minus s ∧ 1 - s - sliceB2Plus s = sliceA2Plus s := by
    rw [sliceA1_eq, sliceB1_eq, sliceA2Minus_eq, sliceB2Minus_eq, sliceA2Plus_eq, sliceB2Plus_eq,
      sliceA3_eq, sliceB3_eq]; exact ⟨by ring, by ring, by ring, by ring⟩
  rw [openSliceTarget_def]
  by_cases hsc : s ≤ sCritParam <;> simp only [hsc, ↓reduceIte, Set.mem_union, Set.mem_Ioo] <;>
    exact ⟨by rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩); exacts [Or.inr ⟨by linarith, by linarith⟩,
        Or.inl (Or.inr ⟨by linarith, by linarith⟩), Or.inl (Or.inl ⟨by linarith, by linarith⟩)],
      by rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩); exacts [Or.inr ⟨by linarith, by linarith⟩,
        Or.inl (Or.inr ⟨by linarith, by linarith⟩), Or.inl (Or.inl ⟨by linarith, by linarith⟩)]⟩

/-- A point $t \in [(-s - a) / p^{31}, (1 - a) / p^{31}]$ satisfies $p^{31} t + a \in [-s, 1]$. -/
theorem mem_Icc_neg_self_one_of_mem_proj {s a t : ℝ}
    (ht : t ∈ Set.Icc ((-s - a) / pParam ^ 31) ((1 - a) / pParam ^ 31)) :
    pParam ^ 31 * t + a ∈ Set.Icc (-s) 1 := by
  have hp31 : 0 < pParam ^ 31 := pow_pos pParam_pos 31
  rw [Set.mem_Icc, le_div_iff₀ hp31, div_le_iff₀ hp31] at ht; exact ⟨by linarith, by linarith⟩

/-- Generic Type (i) positive shift lemma: if $a - a' \in (0.009, 0.708)$, then $T'$ sends any
point with $T t \in [b_1, 1] \setminus I_s^\circ$ into `openSliceTarget s`. -/
theorem openSliceTarget_of_shift_type_one_pos {s a a' t : ℝ} (hs : s ∈ Set.Icc s1Param s2Param)
    (ha : a - a' ∈ Set.Ioo (9 / 1000) (708 / 1000))
    (hu : pParam ^ 31 * t + a ∈ Set.Icc (sliceB1 s) 1)
    (hmiss : pParam ^ 31 * t + a ∉ openSliceTarget s) :
    pParam ^ 31 * t + a' ∈ openSliceTarget s := by
  obtain ⟨hl1, hm, hp, _, _, h1b3⟩ := slice_tight_bounds hs
  have hl3 : sliceB3 s - sliceA3 s = sliceB1 s - sliceA1 s := by
    rw [sliceB3_eq, sliceA3_eq, sliceB1_eq, sliceA1_eq]; ring
  set u := pParam ^ 31 * t + a; set d := a - a'
  rw [openSliceTarget_def] at hmiss; simp only [Set.mem_union, Set.mem_Ioo, not_or] at hmiss
  rw [show pParam ^ 31 * t + a' = u - d by ring, openSliceTarget_def]
  have step : ∀ {a2 b2 : ℝ}, 708 / 1000 < b2 - a2 → a2 - sliceB1 s < 9 / 1000 →
      sliceA3 s - b2 < 9 / 1000 → ¬(a2 < u ∧ u < b2) →
      (u - d ∈ Set.Ioo (sliceA1 s) (sliceB1 s) ∨ u - d ∈ Set.Ioo a2 b2) ∨
        u - d ∈ Set.Ioo (sliceA3 s) (sliceB3 s) := by
    intro a2 b2 hl2 hg2 hg3 hnot2
    rcases le_or_gt u a2 with hle2 | hgt2
    · exact .inl (.inl ⟨by linarith [ha.2, hu.1], by linarith [ha.1]⟩)
    · have hge2 : b2 ≤ u := not_lt.mp fun h ↦ hnot2 ⟨hgt2, h⟩
      rcases le_or_gt u (sliceA3 s) with hle3 | hgt3
      · exact .inl (.inr ⟨by linarith [ha.2], by linarith [ha.1]⟩)
      · exact .inr ⟨by linarith [ha.2, not_lt.mp fun h ↦ hmiss.2 ⟨hgt3, h⟩],
          by linarith [ha.1, hu.2]⟩
  by_cases hsc : s ≤ sCritParam <;> simp only [hsc, ↓reduceIte] at hmiss ⊢
  · obtain ⟨hl2, hg2⟩ := hm hsc
    have hg3 : sliceA3 s - sliceB2Minus s = sliceA2Minus s - sliceB1 s := by
      rw [sliceA3_eq, sliceB2Minus_eq, sliceA2Minus_eq, sliceB1_eq]; ring
    exact step hl2 hg2 (by linarith) hmiss.1.2
  · obtain ⟨hl2, hg2⟩ := hp (not_le.mp hsc)
    have hg3 : sliceA3 s - sliceB2Plus s = sliceA2Plus s - sliceB1 s := by
      rw [sliceA3_eq, sliceB2Plus_eq, sliceA2Plus_eq, sliceB1_eq]; ring
    exact step hl2 hg2 (by linarith) hmiss.1.2

/-- Generic Type (i) negative shift lemma: if $a' - a \in (0.009, 0.708)$, then $T'$ sends any
point with $T t \in [-s, a_3] \setminus I_s^\circ$ into `openSliceTarget s`. -/
theorem openSliceTarget_of_shift_type_one_neg {s a a' t : ℝ} (hs : s ∈ Set.Icc s1Param s2Param)
    (ha : a' - a ∈ Set.Ioo (9 / 1000) (708 / 1000))
    (hu : pParam ^ 31 * t + a ∈ Set.Icc (-s) (sliceA3 s))
    (hmiss : pParam ^ 31 * t + a ∉ openSliceTarget s) :
    pParam ^ 31 * t + a' ∈ openSliceTarget s := by
  have hb1 : 1 - s - sliceA3 s = sliceB1 s := by rw [sliceA3_eq, sliceB1_eq]; ring
  have hres := openSliceTarget_of_shift_type_one_pos hs (a := 1 - s - a) (a' := 1 - s - a')
    (t := -t) (by simpa only [sub_sub_sub_cancel_left] using ha)
    ⟨by linarith [hu.2, hb1], by linarith [hu.1]⟩
    (by rwa [show pParam ^ 31 * (-t) + (1 - s - a) = 1 - s - (pParam ^ 31 * t + a) by ring,
      one_sub_self_mem_openSliceTarget_iff])
  rwa [show pParam ^ 31 * (-t) + (1 - s - a') = 1 - s - (pParam ^ 31 * t + a') by ring,
    one_sub_self_mem_openSliceTarget_iff] at hres

/-- Generic Type (ii) positive shift lemma: if $a - a' \in (1.441, 2.134)$, then $T'$ sends any
point with $T t \in [b_3, 1]$ into `openSliceTarget s`. -/
theorem openSliceTarget_of_shift_type_two_pos {s a a' t : ℝ} (hs : s ∈ Set.Icc s1Param s2Param)
    (ha : a - a' ∈ Set.Ioo (1441 / 1000) (2134 / 1000))
    (hu : pParam ^ 31 * t + a ∈ Set.Icc (sliceB3 s) 1) :
    pParam ^ 31 * t + a' ∈ openSliceTarget s := by
  obtain ⟨_, _, _, h1b1, hb3a1, _⟩ := slice_tight_bounds hs
  rw [show pParam ^ 31 * t + a' = (pParam ^ 31 * t + a) - (a - a') by ring, openSliceTarget_def]
  exact .inl (.inl ⟨by linarith [ha.2, hu.1], by linarith [ha.1, hu.2]⟩)

/-- Generic Type (ii) negative shift lemma: if $a' - a \in (1.441, 2.134)$, then $T'$ sends any
point with $T t \in [-s, a_1]$ into `openSliceTarget s`. -/
theorem openSliceTarget_of_shift_type_two_neg {s a a' t : ℝ} (hs : s ∈ Set.Icc s1Param s2Param)
    (ha : a' - a ∈ Set.Ioo (1441 / 1000) (2134 / 1000))
    (hu : pParam ^ 31 * t + a ∈ Set.Icc (-s) (sliceA1 s)) :
    pParam ^ 31 * t + a' ∈ openSliceTarget s := by
  have hb3 : 1 - s - sliceA1 s = sliceB3 s := by rw [sliceA1_eq, sliceB3_eq]; ring
  have hres := openSliceTarget_of_shift_type_two_pos hs (a := 1 - s - a) (a' := 1 - s - a')
    (t := -t) (by simpa only [sub_sub_sub_cancel_left] using ha)
    ⟨by linarith [hu.2, hb3], by linarith [hu.1]⟩
  rwa [show pParam ^ 31 * (-t) + (1 - s - a') = 1 - s - (pParam ^ 31 * t + a') by ring,
    one_sub_self_mem_openSliceTarget_iff] at hres

/-! ### The 5 rational shift difference bounds and 14-square covering of $J_s$ -/

private theorem factor_bounds {s : ℝ} (hs : s ∈ Set.Icc s1Param s2Param) :
    (1 - 1 / (353892 / 100000) < 1 - 1 / pParam ∧ 1 - 1 / pParam < 1 - 1 / (353893 / 100000)) ∧
      (9878 / 10000 < sStar s ∧ sStar s < 10081 / 10000) := by
  obtain ⟨_, _⟩ := pParam_bounds; obtain ⟨hd1l, _, _, hd2u⟩ := deltaParam_bounds
  obtain ⟨hss1, hss2⟩ := sStar_mem_Icc_delta hs; have hp := pParam_pos
  have h1 : 1 / pParam < 1 / (353892 / 100000 : ℝ) := by gcongr
  have h2 : 1 / (353893 / 100000 : ℝ) < 1 / pParam := by gcongr
  exact ⟨⟨by linarith, by linarith⟩, ⟨hd1l.trans_le hss1, hss2.trans_lt hd2u⟩⟩

private theorem pq_pow_bounds :
    ((353892 / 100000) ^ 2 < pParam ^ 2 ∧ pParam ^ 2 < (353893 / 100000) ^ 2) ∧
      ((353892 / 100000) ^ 3 < pParam ^ 3 ∧ pParam ^ 3 < (353893 / 100000) ^ 3) ∧
      ((266302 / 100000) ^ 2 < qParam ^ 2 ∧ qParam ^ 2 < (266303 / 100000) ^ 2) ∧
      ((266302 / 100000) ^ 3 < qParam ^ 3 ∧ qParam ^ 3 < (266303 / 100000) ^ 3) := by
  obtain ⟨_, _⟩ := pParam_bounds; obtain ⟨_, _⟩ := qParam_bounds
  have hp := pParam_pos.le; have hq := qParam_pos.le
  exact ⟨⟨by gcongr, by gcongr⟩, ⟨by gcongr, by gcongr⟩,
    ⟨by gcongr, by gcongr⟩, ⟨by gcongr, by gcongr⟩⟩

private theorem mem_Ioo_of_shift_scale {f lo hi a b s : ℝ} (hs : s ∈ Set.Icc s1Param s2Param)
    (hf : lo < f ∧ f < hi) (hlo : 0 ≤ lo) (ha : a < (1 - 1 / (353892 / 100000)) * lo)
    (hb : (1 - 1 / (353893 / 100000)) * hi < b) :
    (pParam - 1) / pParam * f ∈ Set.Ioo a b := by
  have h := mul_Ioo (factor_bounds hs).1 hf (by norm_num) hlo
  rw [show (1 - 1 / pParam) * f = (pParam - 1) / pParam * f by
    have := pParam_ne_zero; field_simp] at h
  exact ⟨ha.trans h.1, h.2.trans hb⟩

/-- Shift difference bound $a_{41} - a_{31} = \frac{p - 1}{p} q s^* \in (1.441, 2.134)$. -/
theorem shift_diff_41_31_mem_Ioo {s : ℝ} (hs : s ∈ Set.Icc s1Param s2Param) :
    (pParam - 1) / pParam * qParam * sStar s ∈ Set.Ioo (1441 / 1000) (2134 / 1000) := by
  rw [mul_assoc]; exact mem_Ioo_of_shift_scale hs
    (mul_Ioo qParam_bounds (factor_bounds hs).2 (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num)

/-- Shift difference bound $a_{31} - a_{42} = \frac{p - 1}{p}(p - q s^*) \in (0.009, 0.708)$. -/
theorem shift_diff_31_42_mem_Ioo {s : ℝ} (hs : s ∈ Set.Icc s1Param s2Param) :
    (pParam - 1) / pParam * (pParam - qParam * sStar s) ∈ Set.Ioo (9 / 1000) (708 / 1000) :=
  mem_Ioo_of_shift_scale hs (sub_Ioo pParam_bounds
    (mul_Ioo qParam_bounds (factor_bounds hs).2 (by norm_num) (by norm_num)))
    (by norm_num) (by norm_num) (by norm_num)

/-- Shift difference bound $a_{32} - a_{21} = \frac{p - 1}{p}(-p + (q^2 - q) s^*) \in
(0.009, 0.708)$. -/
theorem shift_diff_32_21_mem_Ioo {s : ℝ} (hs : s ∈ Set.Icc s1Param s2Param) :
    (pParam - 1) / pParam * (-pParam + (qParam ^ 2 - qParam) * sStar s) ∈
      Set.Ioo (9 / 1000) (708 / 1000) :=
  mem_Ioo_of_shift_scale hs (add_Ioo (neg_Ioo pParam_bounds)
    (mul_Ioo (sub_Ioo pq_pow_bounds.2.2.1 qParam_bounds) (factor_bounds hs).2
      (by norm_num) (by norm_num))) (by norm_num) (by norm_num) (by norm_num)

/-- Shift difference bound $a_{43} - a_{12} = \frac{p - 1}{p}(-p^2 + p + (q^2 + q) s^*) \in
(0.009, 0.708)$. -/
theorem shift_diff_43_12_mem_Ioo {s : ℝ} (hs : s ∈ Set.Icc s1Param s2Param) :
    (pParam - 1) / pParam * (-pParam ^ 2 + pParam + (qParam ^ 2 + qParam) * sStar s) ∈
      Set.Ioo (9 / 1000) (708 / 1000) :=
  mem_Ioo_of_shift_scale hs (add_Ioo (add_Ioo (neg_Ioo pq_pow_bounds.1) pParam_bounds)
    (mul_Ioo (add_Ioo pq_pow_bounds.2.2.1 qParam_bounds) (factor_bounds hs).2
      (by norm_num) (by norm_num))) (by norm_num) (by norm_num) (by norm_num)

/-- Shift difference bound
$a_{85} - a_{14} = \frac{p - 1}{p}(-p^3 + p^2 + p + (q^3 + q^2 + q) s^*) \in (0.009, 0.708)$. -/
theorem shift_diff_85_14_mem_Ioo {s : ℝ} (hs : s ∈ Set.Icc s1Param s2Param) :
    (pParam - 1) / pParam *
        (-pParam ^ 3 + pParam ^ 2 + pParam + (qParam ^ 3 + qParam ^ 2 + qParam) * sStar s) ∈
      Set.Ioo (9 / 1000) (708 / 1000) := by
  obtain ⟨hp2, hp3, hq2, hq3⟩ := pq_pow_bounds
  exact mem_Ioo_of_shift_scale hs (add_Ioo (add_Ioo (add_Ioo (neg_Ioo hp3) hp2) pParam_bounds)
    (mul_Ioo (add_Ioo (add_Ioo hq3 hq2) qParam_bounds) (factor_bounds hs).2
      (by norm_num) (by norm_num))) (by norm_num) (by norm_num) (by norm_num)

private theorem shift_diff_i1 (s : ℝ) {i : Fin 4} (hi : i = 0 ∨ i = 2) (j : Fin 4) :
    squareReturnShift s (i + 1) j - squareReturnShift s i j =
      (pParam - 1) / pParam * qParam * sStar s := by
  rcases hi with rfl | rfl <;> fin_cases j <;> (simp only [squareReturnShift_eq]; norm_num; ring)

private theorem shift_diff_diag (s : ℝ) {i : Fin 4} (hi : i = 0 ∨ i = 2) :
    squareReturnShift s i 0 - squareReturnShift s (i + 1) 1 =
      (pParam - 1) / pParam * (pParam - qParam * sStar s) := by
  rcases hi with rfl | rfl <;> (simp only [squareReturnShift_eq]; norm_num; ring)

private theorem stepPN {s t : ℝ} (hs : s ∈ Set.Icc s1Param s2Param) {i0 j0 i1 j1 i2 j2 : Fin 4}
    (hj0 : j0 = 0 ∨ j0 = 1) (hj1 : j1 = 0 ∨ j1 = 1) (hj2 : j2 = 0 ∨ j2 = 1)
    (hneg : squareReturnShift s i1 j1 - squareReturnShift s i0 j0 ∈
      Set.Ioo (1441 / 1000) (2134 / 1000))
    (hpos : squareReturnShift s i0 j0 - squareReturnShift s i2 j2 ∈ Set.Ioo (9 / 1000) (708 / 1000))
    (hl : -s - squareReturnShift s i0 j0 ≤ pParam ^ 31 * t)
    (hr : pParam ^ 31 * t ≤ 1 - squareReturnShift s i0 j0) :
    ∃ i j : Fin 4, (j = 0 ∨ j = 1) ∧ squareReturnMap s i j t ∈ openSliceTarget s := by
  by_cases hm : squareReturnMap s i0 j0 t ∈ openSliceTarget s
  · exact ⟨i0, j0, hj0, hm⟩
  · rw [squareReturnMap_apply] at hm
    rcases le_or_gt (pParam ^ 31 * t + squareReturnShift s i0 j0) (sliceA1 s) with hle1 | hgt1
    · exact ⟨i1, j1, hj1, openSliceTarget_of_shift_type_two_neg hs hneg ⟨by linarith, hle1⟩⟩
    · exact ⟨i2, j2, hj2, openSliceTarget_of_shift_type_one_pos hs hpos ⟨not_lt.mp fun h ↦
        hm (by rw [openSliceTarget_def]; exact .inl (.inl ⟨hgt1, h⟩)), by linarith⟩ hm⟩

private theorem stepNP {s t : ℝ} (hs : s ∈ Set.Icc s1Param s2Param) {i0 j0 i1 j1 i2 j2 : Fin 4}
    (hj0 : j0 = 0 ∨ j0 = 1) (hj1 : j1 = 0 ∨ j1 = 1) (hj2 : j2 = 0 ∨ j2 = 1)
    (hneg : squareReturnShift s i1 j1 - squareReturnShift s i0 j0 ∈ Set.Ioo (9 / 1000) (708 / 1000))
    (hpos : squareReturnShift s i0 j0 - squareReturnShift s i2 j2 ∈
      Set.Ioo (1441 / 1000) (2134 / 1000))
    (hl : -s - squareReturnShift s i0 j0 ≤ pParam ^ 31 * t)
    (hr : pParam ^ 31 * t ≤ 1 - squareReturnShift s i0 j0) :
    ∃ i j : Fin 4, (j = 0 ∨ j = 1) ∧ squareReturnMap s i j t ∈ openSliceTarget s := by
  by_cases hm : squareReturnMap s i0 j0 t ∈ openSliceTarget s
  · exact ⟨i0, j0, hj0, hm⟩
  · rw [squareReturnMap_apply] at hm
    rcases le_or_gt (sliceB3 s) (pParam ^ 31 * t + squareReturnShift s i0 j0) with hge3 | hlt3
    · exact ⟨i2, j2, hj2, openSliceTarget_of_shift_type_two_pos hs hpos ⟨hge3, by linarith⟩⟩
    · exact ⟨i1, j1, hj1, openSliceTarget_of_shift_type_one_neg hs hneg ⟨by linarith, not_lt.mp
        fun h ↦ hm (by rw [openSliceTarget_def]; exact .inr ⟨h, hlt3⟩)⟩ hm⟩

private theorem exists_squareReturnMap_left_half {s t : ℝ} (hs : s ∈ Set.Icc s1Param s2Param)
    (ht : pParam ^ 31 * t ∈ Set.Icc (-s - squareReturnShift s 2 0) (1 - squareReturnShift s 1 1)) :
    ∃ i j : Fin 4, (j = 0 ∨ j = 1) ∧ squareReturnMap s i j t ∈ openSliceTarget s := by
  have h1s : (2134 / 1000 : ℝ) < 1 + s := by linarith [(s_bounds_of_mem_Icc hs).1]
  let I1 : Set ℝ := Set.Ioo (9 / 1000) (708 / 1000)
  let I2 : Set ℝ := Set.Ioo (1441 / 1000) (2134 / 1000)
  have hi1 : ∀ {i : Fin 4}, i = 0 ∨ i = 2 → ∀ j, squareReturnShift s (i + 1) j -
      squareReturnShift s i j ∈ I2 := fun hi j ↦ by
    rw [shift_diff_i1 s hi j]; exact shift_diff_41_31_mem_Ioo hs
  have hdg : ∀ {i : Fin 4}, i = 0 ∨ i = 2 → squareReturnShift s i 0 -
      squareReturnShift s (i + 1) 1 ∈ I1 := fun hi ↦ by
    rw [shift_diff_diag s hi]; exact shift_diff_31_42_mem_Ioo hs
  have h31 : squareReturnShift s 2 0 - squareReturnShift s 3 1 ∈ I1 := by simpa using hdg (.inr rfl)
  have h42 : squareReturnShift s 3 1 - squareReturnShift s 2 1 ∈ I2 := by
    simpa using hi1 (.inr rfl) 1
  have h32 : squareReturnShift s 2 1 - squareReturnShift s 1 0 ∈ I1 := by
    convert shift_diff_32_21_mem_Ioo hs using 1; simp only [squareReturnShift_eq]; norm_num; ring
  have h21 : squareReturnShift s 1 0 - squareReturnShift s 0 0 ∈ I2 := by
    simpa using hi1 (.inl rfl) 0
  have h11 : squareReturnShift s 0 0 - squareReturnShift s 1 1 ∈ I1 := by simpa using hdg (.inl rfl)
  by_cases h1 : pParam ^ 31 * t ≤ 1 - squareReturnShift s 2 0
  · exact stepPN hs (.inl rfl) (.inl rfl) (.inr rfl) (by simpa [I2] using hi1 (.inr rfl) 0) h31
      ht.1 h1
  · by_cases h2 : pParam ^ 31 * t ≤ 1 - squareReturnShift s 3 1
    · exact stepNP hs (.inr rfl) (.inl rfl) (.inr rfl) h31 h42 (by linarith [not_le.mp h1, h31.2])
        h2
    · by_cases h3 : pParam ^ 31 * t ≤ 1 - squareReturnShift s 2 1
      · exact stepPN hs (.inr rfl) (.inr rfl) (.inl rfl) h42 h32
          (by linarith [not_le.mp h2, h42.2]) h3
      · by_cases h4 : pParam ^ 31 * t ≤ 1 - squareReturnShift s 1 0
        · exact stepNP hs (.inl rfl) (.inr rfl) (.inl rfl) h32 h21
            (by linarith [not_le.mp h3, h32.2]) h4
        · by_cases h5 : pParam ^ 31 * t ≤ 1 - squareReturnShift s 0 0
          · exact stepPN hs (.inl rfl) (.inl rfl) (.inr rfl) h21 h11
              (by linarith [not_le.mp h4, h21.2]) h5
          · exact stepNP hs (.inr rfl) (.inl rfl) (.inr rfl) h11
              (by simpa [I2] using hi1 (.inl rfl) 1) (by linarith [not_le.mp h5, h11.2]) ht.2

private theorem s_qSubOne_div_q_eq (s : ℝ) :
    (1 - 1 / qParam) * s = (pParam - 1) / pParam * sStar s := by
  rw [sStar_def]; have hp := pParam_ne_zero; have hq := qParam_ne_zero
  have hp1 : pParam - 1 ≠ 0 := by linarith [two_lt_pParam]
  have hq1 : qParam - 1 ≠ 0 := by linarith [two_lt_qParam]
  field_simp

private theorem exists_squareReturnMap_mid_bridge {s t : ℝ} (hs : s ∈ Set.Icc s1Param s2Param)
    (ht : pParam ^ 31 * t ∈ Set.Icc (1 - squareReturnShift s 1 1) (-s - squareReturnShift s 2 2)) :
    squareReturnMap s 3 2 t ∈ openSliceTarget s ∨
      squareReturnMap s 0 1 t ∈ openSliceTarget s := by
  have h43_12 : squareReturnShift s 3 2 - squareReturnShift s 0 1 ∈
      Set.Ioo (9 / 1000) (708 / 1000) := by
    convert shift_diff_43_12_mem_Ioo hs using 1; simp only [squareReturnShift_eq]; norm_num; ring
  have h43_33 : squareReturnShift s 3 2 - squareReturnShift s 2 2 < 2134 / 1000 :=
    ((shift_diff_i1 s (.inr rfl) 2) ▸ shift_diff_41_31_mem_Ioo hs).2
  have h1s : (2134 / 1000 : ℝ) < 1 + s := by linarith [(s_bounds_of_mem_Icc hs).1]
  have hb1_lt : sliceB1 s - squareReturnShift s 3 2 < 1 - squareReturnShift s 1 1 := by
    have hdiff : (1 - squareReturnShift s 1 1) - (sliceB1 s - squareReturnShift s 3 2) =
        (1 - 1 / pParam) * (-pParam ^ 2 + pParam + 1 + (qParam ^ 2 + 1) * sStar s) +
          (1 - 1 / qParam) * s / qParam ^ 39 := by
      rw [sliceB1_eq, squareReturnShift_eq, squareReturnShift_eq,
        show (1 - 1 / qParam) * (1 + 1 / qParam ^ 39) * s =
          (1 - 1 / qParam) * s + (1 - 1 / qParam) * s / qParam ^ 39 by ring, s_qSubOne_div_q_eq]
      simp only [Fin.reduceEq, or_false, or_true, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
      have := pParam_ne_zero; field_simp; ring
    have hpos_in := add_Ioo (add_c_Ioo (add_Ioo (neg_Ioo pq_pow_bounds.1) pParam_bounds) 1)
      (mul_Ioo (add_c_Ioo pq_pow_bounds.2.2.1 1) (factor_bounds hs).2 (by norm_num) (by norm_num))
    linarith [(rem_q39_lt hs).1, mul_pos (by linarith [(factor_bounds hs).1.1] :
      0 < 1 - 1 / pParam) (lt_of_le_of_lt (by norm_num) hpos_in.1)]
  by_cases hm : squareReturnMap s 3 2 t ∈ openSliceTarget s
  · exact .inl hm
  · exact .inr (openSliceTarget_of_shift_type_one_pos hs h43_12
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by simpa only [squareReturnMap_apply] using hm))

private theorem squareReturnShift_add_two (s : ℝ) (i : Fin 4) {j : Fin 4} (hj : j = 0 ∨ j = 1) :
    squareReturnShift s i (j + 2) =
      squareReturnShift s i j - pParam ^ 31 * ((1 - 1 / pParam) / pParam ^ 29) := by
  have hp := pParam_ne_zero
  rcases hj with rfl | rfl <;> (simp [squareReturnShift_eq]; field_simp; ring)

/-- Every point of $J_s$ is sent into `openSliceTarget s` by a single square return map $T_{ij}$. -/
theorem exists_squareReturnMap_mem_openSliceTarget_of_mem_intervalJs {s t : ℝ}
    (hs : s ∈ Set.Icc s1Param s2Param) (ht : t ∈ intervalJs s) :
    ∃ i j : Fin 4, squareReturnMap s i j t ∈ openSliceTarget s := by
  have hp31 : 0 < pParam ^ 31 := pow_pos pParam_pos 31
  have hpq := pParam_pow_31_eq_qParam_pow_40; have hp := pParam_ne_zero; have hq := qParam_ne_zero
  have hsq := s_qSubOne_div_q_eq s
  have hjs_l : pParam ^ 31 * (-(1 - 1 / qParam + 1 / qParam ^ 2) * s / qParam ^ 38) =
      -s - squareReturnShift s 2 0 := by
    rw [squareReturnShift_eq, show pParam ^ 31 * (-(1 - 1 / qParam + 1 / qParam ^ 2) * s /
      qParam ^ 38) = -s - qParam ^ 2 * ((1 - 1 / qParam) * s) by
      rw [hpq]; field_simp; ring, hsq]
    simp only [Fin.reduceEq, or_self, ↓reduceIte, or_false, mul_zero, add_zero, mul_one]; ring
  have hjs_r : pParam ^ 31 * (1 / pParam ^ 29 - (1 - 1 / qParam) * s / qParam ^ 39) =
      (1 - squareReturnShift s 1 1) + pParam ^ 31 * ((1 - 1 / pParam) / pParam ^ 29) := by
    rw [squareReturnShift_eq, mul_sub, show pParam ^ 31 * ((1 - 1 / qParam) * s / qParam ^ 39) =
      qParam * ((1 - 1 / qParam) * s) by rw [hpq]; field_simp, hsq]
    simp only [Fin.reduceEq, or_self, ↓reduceIte, or_false, mul_zero, zero_add, mul_one]
    field_simp; ring
  rw [mem_intervalJs_iff] at ht
  have htl : -s - squareReturnShift s 2 0 ≤ pParam ^ 31 * t := by
    rw [← hjs_l]; exact mul_le_mul_of_nonneg_left ht.1 hp31.le
  have htr : pParam ^ 31 * t ≤ (1 - squareReturnShift s 1 1) +
      pParam ^ 31 * ((1 - 1 / pParam) / pParam ^ 29) := by
    rw [← hjs_r]; exact mul_le_mul_of_nonneg_left ht.2 hp31.le
  by_cases hleft : pParam ^ 31 * t ≤ 1 - squareReturnShift s 1 1
  · obtain ⟨i, j, _, hi⟩ := exists_squareReturnMap_left_half hs ⟨htl, hleft⟩; exact ⟨i, j, hi⟩
  · by_cases hmid : pParam ^ 31 * t ≤ -s - squareReturnShift s 2 2
    · rcases exists_squareReturnMap_mid_bridge hs ⟨(not_le.mp hleft).le, hmid⟩ with hm | hm
      exacts [⟨3, 2, hm⟩, ⟨0, 1, hm⟩]
    · have hadd := squareReturnShift_add_two s 2 (.inl rfl)
      obtain ⟨i, j, hj, hij⟩ := exists_squareReturnMap_left_half hs (t := t - (1 - 1 / pParam) /
        pParam ^ 29) ⟨by dsimp at hadd; rw [mul_sub]; linarith [not_le.mp hmid, hadd],
        by rw [mul_sub]; linarith [htr]⟩
      refine ⟨i, j + 2, ?_⟩
      rw [squareReturnMap_apply, squareReturnShift_add_two s i hj]
      convert hij using 1; rw [squareReturnMap_apply]; ring

/-- Every point of $J_s$ for $s \in [s_1, s_2]$ is mapped into `openSliceTarget s` by a binary
return map. -/
theorem exists_binary_returnMap_mem_openSliceTarget_of_mem_intervalJs {s t : ℝ}
    (hs : s ∈ Set.Icc s1Param s2Param) (ht : t ∈ intervalJs s) :
    ∃ f, IsBinaryReturnMap s f ∧ f t ∈ openSliceTarget s := by
  obtain ⟨i, j, hij⟩ := exists_squareReturnMap_mem_openSliceTarget_of_mem_intervalJs hs ht
  exact ⟨squareReturnMap s i j, isBinaryReturnMap_squareReturnMap s i j, hij⟩

/-! ### Covering of $D_1$'s projection via 4 copies of $J_s$ and the $(T_{14}, T_{85})$ bridge -/

/-- Projected interval of $D_1$ (`H.tex` lines 609–656). -/
noncomputable def intervalD1Proj (s : ℝ) : Set ℝ :=
  Set.Icc (-(1 / qParam ^ 37 - (1 - 1 / qParam) / qParam ^ 39) * s)
    (1 / pParam ^ 28 - (1 - 1 / qParam) * s / qParam ^ 39)
theorem intervalD1Proj_def (s : ℝ) :
    intervalD1Proj s = Set.Icc (-(1 / qParam ^ 37 - (1 - 1 / qParam) / qParam ^ 39) * s)
      (1 / pParam ^ 28 - (1 - 1 / qParam) * s / qParam ^ 39) := by unfold intervalD1Proj; rfl
@[simp, grind =]
theorem mem_intervalD1Proj_iff (s t : ℝ) :
    t ∈ intervalD1Proj s ↔ -(1 / qParam ^ 37 - (1 - 1 / qParam) / qParam ^ 39) * s ≤ t ∧
      t ≤ 1 / pParam ^ 28 - (1 - 1 / qParam) * s / qParam ^ 39 := by
  rw [intervalD1Proj_def, Set.mem_Icc]

private theorem exists_binary_returnMap_of_shifted_intervalJs {s t c28 c37 : ℝ}
    (hs : s ∈ Set.Icc s1Param s2Param) (hc28 : c28 = 0 ∨ c28 = 1) (hc37 : c37 = 0 ∨ c37 = 1)
    (ht : t - c28 * ((1 - 1 / pParam) / pParam ^ 28) +
        c37 * (s * ((1 - 1 / qParam) / qParam ^ 37)) ∈ intervalJs s) :
    ∃ f, IsBinaryReturnMap s f ∧ f t ∈ openSliceTarget s := by
  obtain ⟨i, j, hij⟩ := exists_squareReturnMap_mem_openSliceTarget_of_mem_intervalJs hs ht
  let a : Fin 31 → ℝ := fun k ↦ if k = 28 then c28 else squareDigitsA j k
  let b : Fin 40 → ℝ := fun k ↦ if k = 37 then c37 else squareDigitsB i k
  refine ⟨returnMap s a b, IsBinaryReturnMap.single
    (fun k ↦ if hk : k = 28 then by simp [a, hk, hc28] else by
      simpa [a, hk] using squareDigitsA_binary j k)
    (fun k ↦ if hk : k = 37 then by simp [b, hk, hc37] else by
      simpa [b, hk] using squareDigitsB_binary i k), ?_⟩
  rw [returnMap_eq_proj, show ∑ k : Fin 31, a k / pParam ^ (k : ℕ) = _ from
    sum_fin_update (k0 := 28) (by simp [squareDigitsA_apply, Fin.reduceEq]) c28 pParam,
    show ∑ k : Fin 40, b k / qParam ^ (k : ℕ) = _ from
    sum_fin_update (k0 := 37) (by simp [squareDigitsB_apply, Fin.reduceEq]) c37 qParam,
    show ((28 : Fin 31) : ℕ) = 28 from rfl, show ((37 : Fin 40) : ℕ) = 37 from rfl]
  convert hij using 2; rw [squareReturnMap_def, returnMap_eq_proj]; ring

private theorem js_dy_overlap {s : ℝ} (hs : s ∈ Set.Icc s1Param s2Param) :
    -(1 - 1 / qParam + 1 / qParam ^ 2) * s / qParam ^ 38 ≤
      (1 / pParam ^ 29 - (1 - 1 / qParam) * s / qParam ^ 39) -
        s * ((1 - 1 / qParam) / qParam ^ 37) := by
  have hp31 : 0 < pParam ^ 31 := pow_pos pParam_pos 31
  have hp := pParam_ne_zero; have hq := qParam_ne_zero; have hpq := pParam_pow_31_eq_qParam_pow_40
  obtain ⟨hp2, _, hq2, hq3⟩ := pq_pow_bounds
  have hqs := mul_Ioo (⟨by linarith [hq3.1, hq2.2, qParam_bounds.1],
    by linarith [hq3.2, hq2.1, qParam_bounds.2]⟩ :
    (266302 / 100000) ^ 3 - 2 * (266303 / 100000) ^ 2 + 2 * (266302 / 100000) - 2 <
      qParam ^ 3 - 2 * qParam ^ 2 + 2 * qParam - 2 ∧
      qParam ^ 3 - 2 * qParam ^ 2 + 2 * qParam - 2 < (266303 / 100000) ^ 3 -
        2 * (266302 / 100000) ^ 2 + 2 * (266303 / 100000) - 2)
    (s_bounds_of_mem_Icc hs) (by norm_num) (by norm_num)
  rw [← sub_nonneg]; refine (mul_nonneg_iff_of_pos_left hp31).mp ?_
  calc pParam ^ 31 * (((1 / pParam ^ 29 - (1 - 1 / qParam) * s / qParam ^ 39) -
        s * ((1 - 1 / qParam) / qParam ^ 37)) -
        -(1 - 1 / qParam + 1 / qParam ^ 2) * s / qParam ^ 38)
      = pParam ^ 31 * (1 / pParam ^ 29) - qParam ^ 40 *
        ((1 - 1 / qParam) * s / qParam ^ 39 + s * ((1 - 1 / qParam) / qParam ^ 37) -
          (1 - 1 / qParam + 1 / qParam ^ 2) * s / qParam ^ 38) := by rw [← hpq]; ring
    _ = pParam ^ 2 - (qParam ^ 3 - 2 * qParam ^ 2 + 2 * qParam - 2) * s := by field_simp; ring
    _ ≥ 0 := by linarith [hp2.1, hqs.2]

private theorem d1_bridge_bounds {s : ℝ} (hs : s ∈ Set.Icc s1Param s2Param) :
    0 < 1 - (qParam - 2) * s ∧ 0 < -pParam ^ 3 + 2 * pParam ^ 2 +
      (qParam ^ 3 - qParam + 1) * s - (1 - 1 / qParam) * s / qParam ^ 39 := by
  have hsb := s_bounds_of_mem_Icc hs; obtain ⟨_, hrem⟩ := rem_q39_lt hs
  have hq2s := mul_Ioo (add_c_Ioo qParam_bounds (-2)) hsb (by norm_num) (by norm_num)
  obtain ⟨hp2, hp3, _, hq3⟩ := pq_pow_bounds
  have hqs := mul_Ioo (add_c_Ioo (sub_Ioo hq3 qParam_bounds) 1) hsb (by norm_num) (by norm_num)
  exact ⟨by linarith [hq2s.2], by linarith [hp3.2, hp2.1, hqs.1, hrem]⟩

/-- The 4 copies of $J_s$ together with the $(T_{14}, T_{85})$ bridge cover `intervalD1Proj s`. -/
theorem exists_binary_returnMap_mem_openSliceTarget_of_mem_intervalD1Proj {s t : ℝ}
    (hs : s ∈ Set.Icc s1Param s2Param) (ht : t ∈ intervalD1Proj s) :
    ∃ f, IsBinaryReturnMap s f ∧ f t ∈ openSliceTarget s := by
  rw [mem_intervalD1Proj_iff] at ht
  set dx := (1 - 1 / pParam) / pParam ^ 28; set dy := s * ((1 - 1 / qParam) / qParam ^ 37)
  set l0 := -(1 - 1 / qParam + 1 / qParam ^ 2) * s / qParam ^ 38
  set r0 := 1 / pParam ^ 29 - (1 - 1 / qParam) * s / qParam ^ 39
  have hq := qParam_ne_zero; have hp := pParam_ne_zero
  have hl0_eq : l0 - dy = -(1 / qParam ^ 37 - (1 - 1 / qParam) / qParam ^ 39) * s := by
    dsimp [l0, dy]; field_simp; ring
  have hr0_eq : r0 + dx = 1 / pParam ^ 28 - (1 - 1 / qParam) * s / qParam ^ 39 := by
    dsimp [r0, dx]; field_simp; ring
  have hover : l0 ≤ r0 - dy := js_dy_overlap hs
  by_cases h01 : t ≤ r0 - dy
  · exact exists_binary_returnMap_of_shifted_intervalJs hs (.inl rfl) (.inr rfl) (by
      rw [mem_intervalJs_iff]; exact ⟨by linarith [ht.1, hl0_eq], by linarith⟩)
  · by_cases h00 : t ≤ r0
    · exact exists_binary_returnMap_of_shifted_intervalJs hs (.inl rfl) (.inl rfl) (by
        rw [mem_intervalJs_iff]; exact ⟨by linarith [not_le.mp h01], by linarith⟩)
    · by_cases hmid : t < l0 + dx - dy
      · have hp31 : 0 < pParam ^ 31 := pow_pos pParam_pos 31
        have hpq := pParam_pow_31_eq_qParam_pow_40; obtain ⟨hb1, hb2⟩ := d1_bridge_bounds hs
        have hr0_mul : pParam ^ 31 * r0 = pParam ^ 2 - (qParam - 1) * s := by
          rw [show pParam ^ 31 * r0 = pParam ^ 31 * (1 / pParam ^ 29) -
            qParam ^ 40 * ((1 - 1 / qParam) * s / qParam ^ 39) by rw [← hpq]; dsimp [r0]; ring]
          field_simp
        have hl11_mul : pParam ^ 31 * (l0 + dx - dy) =
            pParam ^ 3 - pParam ^ 2 - (qParam ^ 3 - qParam + 1) * s := by
          rw [show pParam ^ 31 * (l0 + dx - dy) = pParam ^ 31 * dx + qParam ^ 40 * (l0 - dy) by
            rw [← hpq]; ring]; dsimp [l0, dx, dy]; field_simp; ring
        have heq85 : (pParam - 1) / pParam * (-pParam ^ 3 + (qParam ^ 3 + qParam ^ 2 + qParam) *
            sStar s) = -pParam ^ 3 + pParam ^ 2 + (qParam ^ 3 - 1) * s := by
          have hqt : (pParam - 1) / pParam * ((qParam ^ 3 + qParam ^ 2 + qParam) * sStar s) =
              (qParam ^ 3 - 1) * s := by
            rw [← mul_assoc, mul_comm ((pParam - 1) / pParam), mul_assoc, ← s_qSubOne_div_q_eq]
            field_simp; ring
          rw [mul_add, hqt]; field_simp; ring
        have ha85_sub : sliceA1 s < returnMap85 s t := by
          rw [returnMap85_apply, sliceA1_eq, heq85]
          linarith [mul_lt_mul_of_pos_left (not_le.mp h00) hp31, hr0_mul]
        have ha85_lt1 : returnMap85 s t < 1 := by
          rw [returnMap85_apply, heq85]; linarith [mul_lt_mul_of_pos_left hmid hp31, hl11_mul]
        by_cases h85 : returnMap85 s t ∈ openSliceTarget s
        · exact ⟨returnMap85 s, isBinaryReturnMap_returnMap85 s, h85⟩
        · have hb1_le : sliceB1 s ≤ returnMap85 s t := not_lt.mp fun h ↦
            h85 (by rw [openSliceTarget_def]; exact .inl (.inl ⟨ha85_sub, h⟩))
          have hdiff : (pParam - 1) / pParam * (-pParam ^ 3 + (qParam ^ 3 + qParam ^ 2 + qParam) *
                sStar s) - (pParam - 1) / pParam * (-pParam ^ 2 - pParam) ∈
              Set.Ioo (9 / 1000) (708 / 1000) := by
            convert shift_diff_85_14_mem_Ioo hs using 1; ring
          have h14 := openSliceTarget_of_shift_type_one_pos hs hdiff
            ⟨by rw [← returnMap85_apply]; exact hb1_le,
              by rw [← returnMap85_apply]; exact ha85_lt1.le⟩ (by rwa [← returnMap85_apply])
          rw [← returnMap14_apply] at h14
          exact ⟨returnMap14 s, isBinaryReturnMap_returnMap14 s, h14⟩
      · by_cases h11 : t ≤ r0 + dx - dy
        · exact exists_binary_returnMap_of_shifted_intervalJs hs (.inr rfl) (.inr rfl) (by
            rw [mem_intervalJs_iff]; exact ⟨by linarith [not_lt.mp hmid], by linarith⟩)
        · exact exists_binary_returnMap_of_shifted_intervalJs hs (.inr rfl) (.inl rfl) (by
            rw [mem_intervalJs_iff]
            exact ⟨by linarith [not_le.mp h11, hover], by linarith [ht.2, hr0_eq]⟩)

end Papers.arxiv_1306_5879
