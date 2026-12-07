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

public import Papers.arxiv_1306_5879.RecurrentWords
import Mathlib.Tactic

/-!
# Lemma 1: Inductive Paving and Recurrence of Vertical Slices $I_s^\pm$

Formalizes Lemma 1 (`H.tex`, lines 536–690) of M. Pourbarat, *Stable intersection of
middle-$\alpha$ Cantor sets* (`arXiv:1306.5879v2`), in Lean with standard axioms: forward path
descent from $D_1$ (`28, 37`) to $\mathfrak{D}$ (`1, 1`) via Conditions (1)–(3), proving
recurrence of $I_s^-$ ($s \in [s_1, s_{\mathrm{crit}}]$) and $I_s^+$ ($s \in (s_{\mathrm{crit}},
s_2]$) under the binary return maps $(**)$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1306_5879

open scoped BigOperators

/-! ### Lemma 1: Forward path descent from $D_1$ (`28, 37`) to $\mathfrak{D}$ (`1, 1`) -/

/-- Projected interval of the punctured box $D(u, v) \subseteq [0, p^{-u}] \times [0, q^{-v}]$.
At $(u, v) = (28, 37)$, this equals `intervalD1Proj s`. -/
noncomputable def boxProjInterval (u v : ℕ) (s : ℝ) : Set ℝ :=
  Set.Icc (-(1 / qParam ^ v - (1 - 1 / qParam) / qParam ^ 39) * s)
    (1 / pParam ^ u - (1 - 1 / qParam) * s / qParam ^ 39)

theorem boxProjInterval_def (u v : ℕ) (s : ℝ) :
    boxProjInterval u v s = Set.Icc (-(1 / qParam ^ v - (1 - 1 / qParam) / qParam ^ 39) * s)
      (1 / pParam ^ u - (1 - 1 / qParam) * s / qParam ^ 39) := rfl

private def BoxCovered (s : ℝ) (u v : ℕ) : Prop :=
  ∀ t ∈ boxProjInterval u v s,
    ∃ (a : Fin 31 → ℝ) (b : Fin 40 → ℝ),
      (∀ k, a k = 0 ∨ a k = 1) ∧ (∀ k, b k = 0 ∨ b k = 1) ∧
      (∀ k : Fin 31, k.1 < u → a k = 0) ∧ (∀ k : Fin 40, k.1 < v → b k = 0) ∧
      returnMap s a b t ∈ openSliceTarget s

private theorem boxCovered_base {s : ℝ} (hs : s ∈ Set.Icc s1Param s2Param) :
    BoxCovered s 28 37 := by
  intro t ht; rw [boxProjInterval, Set.mem_Icc] at ht
  set dx := (1 - 1 / pParam) / pParam ^ 28
  set dy := s * ((1 - 1 / qParam) / qParam ^ 37)
  set l0 := -(1 - 1 / qParam + 1 / qParam ^ 2) * s / qParam ^ 38
  set r0 := 1 / pParam ^ 29 - (1 - 1 / qParam) * s / qParam ^ 39
  have hq := qParam_ne_zero; have hp := pParam_ne_zero
  have hl0_eq : l0 - dy = -(1 / qParam ^ 37 - (1 - 1 / qParam) / qParam ^ 39) * s := by
    dsimp [l0, dy]; field_simp; ring
  have hr0_eq : r0 + dx = 1 / pParam ^ 28 - (1 - 1 / qParam) * s / qParam ^ 39 := by
    dsimp [r0, dx]; field_simp; ring
  have from_js : ∀ c28 c37 : ℝ, (c28 = 0 ∨ c28 = 1) → (c37 = 0 ∨ c37 = 1) →
      t - c28 * dx + c37 * dy ∈ intervalJs s →
      ∃ (a : Fin 31 → ℝ) (b : Fin 40 → ℝ),
        (∀ k, a k = 0 ∨ a k = 1) ∧ (∀ k, b k = 0 ∨ b k = 1) ∧
        (∀ k : Fin 31, k.1 < 28 → a k = 0) ∧ (∀ k : Fin 40, k.1 < 37 → b k = 0) ∧
        returnMap s a b t ∈ openSliceTarget s := by
    intro c28 c37 hc28 hc37 hjs
    obtain ⟨i, j, hij⟩ := exists_squareReturnMap_mem_openSliceTarget_of_mem_intervalJs hs hjs
    let a : Fin 31 → ℝ := fun k ↦ if k = 28 then c28 else squareDigitsA j k
    let b : Fin 40 → ℝ := fun k ↦ if k = 37 then c37 else squareDigitsB i k
    refine ⟨a, b,
      fun k ↦ if hk : k = 28 then by simp [a, hk, hc28] else by
        simpa [a, hk] using squareDigitsA_binary j k,
      fun k ↦ if hk : k = 37 then by simp [b, hk, hc37] else by
        simpa [b, hk] using squareDigitsB_binary i k,
      fun k hk ↦ by
        have h28 : k ≠ 28 := fun h ↦ by subst h; simp at hk
        have h29 : k ≠ 29 := fun h ↦ by subst h; simp at hk
        have h30 : k ≠ 30 := fun h ↦ by subst h; simp at hk
        simp [a, h28, squareDigitsA_apply, h29, h30],
      fun k hk ↦ by
        have h37 : k ≠ 37 := fun h ↦ by subst h; simp at hk
        have h38 : k ≠ 38 := fun h ↦ by subst h; simp at hk
        have h39 : k ≠ 39 := fun h ↦ by subst h; simp at hk
        simp [b, h37, squareDigitsB_apply, h38, h39],
      ?_⟩
    have ha_sum : (∑ k : Fin 31, a k / pParam ^ (k : ℕ)) =
        c28 / pParam ^ 28 + ∑ k : Fin 31, squareDigitsA j k / pParam ^ (k : ℕ) := by
      have hs' : ∀ k : Fin 31, a k / pParam ^ (k : ℕ) =
          (if k = 28 then c28 / pParam ^ (k : ℕ) else 0) +
            squareDigitsA j k / pParam ^ (k : ℕ) := fun k ↦ by
        by_cases hk : k = 28
        · simp [a, hk]
        · simp [a, hk]
      simp [hs', Finset.sum_add_distrib]
    have hb_sum : (∑ k : Fin 40, b k / qParam ^ (k : ℕ)) =
        c37 / qParam ^ 37 + ∑ k : Fin 40, squareDigitsB i k / qParam ^ (k : ℕ) := by
      have hs' : ∀ k : Fin 40, b k / qParam ^ (k : ℕ) =
          (if k = 37 then c37 / qParam ^ (k : ℕ) else 0) +
            squareDigitsB i k / qParam ^ (k : ℕ) := fun k ↦ by
        by_cases hk : k = 37
        · simp [b, hk]
        · simp [b, hk]
      simp [hs', Finset.sum_add_distrib]
    rw [returnMap_eq_proj, ha_sum, hb_sum]
    convert hij using 2; rw [squareReturnMap_def, returnMap_eq_proj]; dsimp [dx, dy]; ring
  have hsb := s_bounds_Icc hs
  have hover : l0 ≤ r0 - dy := by
    have hp31 : 0 < pParam ^ 31 := pow_pos pParam_pos 31
    have hpq := pParam_pow_31_eq_qParam_pow_40
    have hpl := pParam_bounds.1; have hql := qParam_bounds.1; have hqu := qParam_bounds.2
    rw [← sub_nonneg]; refine (mul_nonneg_iff_of_pos_left hp31).mp ?_
    calc pParam ^ 31 * (r0 - dy - l0)
        = pParam ^ 31 * (1 / pParam ^ 29) - qParam ^ 40 *
            ((1 - 1 / qParam) * s / qParam ^ 39 + dy -
              (1 - 1 / qParam + 1 / qParam ^ 2) * s / qParam ^ 38) := by
          rw [← hpq]; dsimp [r0, l0]; ring
      _ = pParam ^ 2 - (qParam ^ 3 - 2 * qParam ^ 2 + 2 * qParam - 2) * s := by
          dsimp [dy]; field_simp; ring
      _ ≥ 0 := by
          have hq2u := pow_lt_pow_left₀ hqu qParam_pos.le (by norm_num : 2 ≠ 0)
          have hq2l := pow_lt_pow_left₀ hql (by norm_num) (by norm_num : 2 ≠ 0)
          have hq3u := pow_lt_pow_left₀ hqu qParam_pos.le (by norm_num : 3 ≠ 0)
          have hq3l := pow_lt_pow_left₀ hql (by norm_num) (by norm_num : 3 ≠ 0)
          have hp2l := pow_lt_pow_left₀ hpl (by norm_num) (by norm_num : 2 ≠ 0)
          have hqs := mul_lt_mul'' (by linarith : qParam ^ 3 - 2 * qParam ^ 2 + 2 * qParam - 2 <
            (266303 / 100000) ^ 3 - 2 * (266302 / 100000) ^ 2 + 2 * (266303 / 100000) - 2)
            hsb.2 (by nlinarith) (by linarith [hsb.1])
          linarith
  by_cases h01 : t ≤ r0 - dy
  · exact from_js 0 1 (.inl rfl) (.inr rfl) (by
      rw [mem_intervalJs_iff]; exact ⟨by linarith [ht.1, hl0_eq], by linarith⟩)
  · by_cases h00 : t ≤ r0
    · exact from_js 0 0 (.inl rfl) (.inl rfl) (by
        rw [mem_intervalJs_iff]; exact ⟨by linarith [not_le.mp h01], by linarith⟩)
    · by_cases hmid : t < l0 + dx - dy
      · have hp31 : 0 < pParam ^ 31 := pow_pos pParam_pos 31
        have hpq := pParam_pow_31_eq_qParam_pow_40
        have hr0_mul : pParam ^ 31 * r0 = pParam ^ 2 - (qParam - 1) * s := by
          rw [show pParam ^ 31 * r0 = pParam ^ 31 * (1 / pParam ^ 29) -
            qParam ^ 40 * ((1 - 1 / qParam) * s / qParam ^ 39) by rw [← hpq]; dsimp [r0]; ring]
          field_simp
        have hl11_mul : pParam ^ 31 * (l0 + dx - dy) =
            pParam ^ 3 - pParam ^ 2 - (qParam ^ 3 - qParam + 1) * s := by
          rw [show pParam ^ 31 * (l0 + dx - dy) =
              pParam ^ 31 * dx + qParam ^ 40 * (l0 - dy) by rw [← hpq]; ring]
          dsimp [l0, dx, dy]; field_simp; ring
        have hqt : (pParam - 1) / pParam * ((qParam ^ 3 + qParam ^ 2 + qParam) * sStar s) =
            (qParam ^ 3 - 1) * s := by
          have hss_eq : (pParam - 1) / pParam * sStar s = (1 - 1 / qParam) * s := by
            rw [sStar_def]
            have hp1 : pParam - 1 ≠ 0 := by linarith [two_lt_pParam]
            have hq1 : qParam - 1 ≠ 0 := by linarith [two_lt_qParam]
            field_simp
          rw [← mul_assoc, mul_comm ((pParam - 1) / pParam), mul_assoc, hss_eq]
          field_simp; ring
        have h1p_c : (pParam - 1) / pParam * (-pParam ^ 3) = -pParam ^ 3 + pParam ^ 2 := by
          field_simp; ring
        have hbr : 0 < -pParam ^ 3 + 2 * pParam ^ 2 + (qParam ^ 3 - qParam + 1) * s -
            (1 - 1 / qParam) * s / qParam ^ 39 := by
          have hp3u := pow_lt_pow_left₀ pParam_bounds.2 pParam_pos.le (by norm_num : 3 ≠ 0)
          have hp2l := pow_lt_pow_left₀ pParam_bounds.1 (by norm_num) (by norm_num : 2 ≠ 0)
          have hq3l := pow_lt_pow_left₀ qParam_bounds.1 (by norm_num) (by norm_num : 3 ≠ 0)
          have hql_coef : (266302 / 100000 : ℝ) ^ 3 - 266303 / 100000 + 1 <
              qParam ^ 3 - qParam + 1 := by linarith [qParam_bounds.2]
          have hqs := mul_lt_mul'' hql_coef hsb.1 (by norm_num) (by norm_num)
          obtain ⟨_, heu⟩ := one_div_qParam_pow_39_bounds
          have h1q : 0 ≤ 1 - 1 / qParam ∧ 1 - 1 / qParam ≤ 1 := by
            have := (div_lt_one qParam_pos).mpr (one_lt_two.trans two_lt_qParam)
            exact ⟨by linarith, by linarith [div_pos zero_lt_one qParam_pos]⟩
          have hrem : (1 - 1 / qParam) * s / qParam ^ 39 < (115815 / 100000) * (1 / 2000000) := by
            rw [div_eq_mul_one_div]
            exact mul_lt_mul'' (lt_of_le_of_lt (mul_le_of_le_one_left (by linarith [hsb.1])
              h1q.2) hsb.2) heu (mul_nonneg h1q.1 (by linarith [hsb.1])) (by positivity)
          linarith
        have ha85_sub : sliceA1 s < returnMap85 s t := by
          rw [returnMap85_apply, sliceA1_eq, mul_add, hqt, h1p_c]
          linarith [mul_lt_mul_of_pos_left (not_le.mp h00) hp31, hr0_mul]
        have ha85_lt1 : returnMap85 s t < 1 := by
          rw [returnMap85_apply, mul_add, hqt, h1p_c]
          have hq2s := mul_lt_mul'' (by linarith [qParam_bounds.2] : qParam - 2 <
            266303 / 100000 - 2) hsb.2 (by linarith [two_lt_qParam]) (by linarith [hsb.1])
          linarith [mul_lt_mul_of_pos_left hmid hp31, hl11_mul]
        by_cases h85 : returnMap85 s t ∈ openSliceTarget s
        · refine ⟨fun k ↦ if k = 28 then 1 else 0,
            fun k ↦ if k = 37 ∨ k = 38 ∨ k = 39 then 1 else 0,
            fun k ↦ by dsimp only; split_ifs <;> simp,
            fun k ↦ by dsimp only; split_ifs <;> simp,
            fun k hk ↦ by
              have : k ≠ 28 := fun h ↦ by subst h; simp at hk
              simp [this],
            fun k hk ↦ by
              have h1 : k ≠ 37 := fun h ↦ by subst h; simp at hk
              have h2 : k ≠ 38 := fun h ↦ by subst h; simp at hk
              have h3 : k ≠ 39 := fun h ↦ by subst h; simp at hk
              simp [h1, h2, h3],
            by rw [← returnMap85_def]; exact h85⟩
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
          refine ⟨squareDigitsA 3, squareDigitsB 0,
            squareDigitsA_binary 3, squareDigitsB_binary 0,
            fun k hk ↦ by
              have h29 : k ≠ 29 := fun h ↦ by subst h; simp at hk
              have h30 : k ≠ 30 := fun h ↦ by subst h; simp at hk
              simp [squareDigitsA_apply, h29, h30],
            fun k hk ↦ by
              have h38 : k ≠ 38 := fun h ↦ by subst h; simp at hk
              have h39 : k ≠ 39 := fun h ↦ by subst h; simp at hk
              simp [squareDigitsB_apply, h38, h39],
            by rw [← squareReturnMap_def, ← returnMap14_def]; exact h14⟩
      · by_cases h11 : t ≤ r0 + dx - dy
        · exact from_js 1 1 (.inr rfl) (.inr rfl) (by
            rw [mem_intervalJs_iff]; exact ⟨by linarith [not_lt.mp hmid], by linarith⟩)
        · exact from_js 1 0 (.inr rfl) (.inl rfl) (by
            rw [mem_intervalJs_iff]
            exact ⟨by linarith [not_le.mp h11, hover], by linarith [ht.2, hr0_eq]⟩)

private theorem boxCovered_step_left {s : ℝ} {u v : ℕ} (hu : 1 ≤ u) (hu28 : u ≤ 28)
    (hcov : BoxCovered s u v)
    (hover : (1 - 1 / pParam) / pParam ^ (u - 1) -
        (1 / qParam ^ v - (1 - 1 / qParam) / qParam ^ 39) * s
      ≤ 1 / pParam ^ u - (1 - 1 / qParam) * s / qParam ^ 39) :
    BoxCovered s (u - 1) v := by
  intro t ht; rw [boxProjInterval, Set.mem_Icc] at ht
  set shift := (1 - 1 / pParam) / pParam ^ (u - 1)
  have hp_pos : 0 < pParam := pParam_pos; have hp_ne : pParam ≠ 0 := pParam_ne_zero
  have hu_pow : 1 / pParam ^ (u - 1) = shift + 1 / pParam ^ u := by
    dsimp [shift]; rw [show pParam ^ u = pParam ^ (u - 1) * pParam by
      rw [← pow_succ, Nat.sub_add_cancel hu]]
    field_simp; ring
  by_cases hle : t ≤ 1 / pParam ^ u - (1 - 1 / qParam) * s / qParam ^ 39
  · obtain ⟨a, b, ha, hb, hau, hbv, hmem⟩ := hcov t ⟨ht.1, hle⟩
    exact ⟨a, b, ha, hb, fun k hk ↦ hau k (by omega), hbv, hmem⟩
  · have ht' : t - shift ∈ boxProjInterval u v s := by
      rw [boxProjInterval, Set.mem_Icc]
      exact ⟨by linarith [not_le.mp hle, hover], by linarith [ht.2, hu_pow]⟩
    obtain ⟨a, b, ha, hb, hau, hbv, hmem⟩ := hcov (t - shift) ht'
    let k0 : Fin 31 := ⟨u - 1, by omega⟩
    let a' : Fin 31 → ℝ := fun k ↦ if k = k0 then 1 else a k
    have hak0 : a k0 = 0 := hau k0 (by dsimp [k0]; omega)
    have ha_sum : (∑ k : Fin 31, a' k / pParam ^ (k : ℕ)) =
        1 / pParam ^ (u - 1) + ∑ k : Fin 31, a k / pParam ^ (k : ℕ) := by
      have hs : ∀ k : Fin 31, a' k / pParam ^ (k : ℕ) =
          (if k = k0 then 1 / pParam ^ (k : ℕ) else 0) + a k / pParam ^ (k : ℕ) := fun k ↦ by
        by_cases hk : k = k0
        · subst hk; simp [a', hak0]
        · simp [a', hk]
      simp [hs, Finset.sum_add_distrib, k0]
    refine ⟨a', b, fun k ↦ if hk : k = k0 then .inr (by simp [a', hk]) else by
        simpa [a', hk] using ha k,
      hb, fun k hk ↦ by
        have hne : k ≠ k0 := fun h ↦ by subst h; dsimp [k0] at hk; omega
        simpa [a', hne] using hau k (by omega),
      hbv, ?_⟩
    rw [returnMap_eq_proj, ha_sum]
    convert hmem using 2; rw [returnMap_eq_proj]; dsimp [shift]; ring

private theorem boxCovered_step_right {s : ℝ} {u v : ℕ} (hv : 1 ≤ v) (hv37 : v ≤ 37)
    (hcov : BoxCovered s u v)
    (hover : -(1 / qParam ^ v - (1 - 1 / qParam) / qParam ^ 39) * s ≤
      1 / pParam ^ u - (1 - 1 / qParam) * s / qParam ^ 39 -
        s * ((1 - 1 / qParam) / qParam ^ (v - 1))) :
    BoxCovered s u (v - 1) := by
  intro t ht; rw [boxProjInterval, Set.mem_Icc] at ht
  set shift := s * ((1 - 1 / qParam) / qParam ^ (v - 1))
  have hq_pos : 0 < qParam := qParam_pos; have hq_ne : qParam ≠ 0 := qParam_ne_zero
  have hv_pow : -(1 / qParam ^ (v - 1) - (1 - 1 / qParam) / qParam ^ 39) * s =
      -(1 / qParam ^ v - (1 - 1 / qParam) / qParam ^ 39) * s - shift := by
    dsimp [shift]; rw [show qParam ^ v = qParam ^ (v - 1) * qParam by
      rw [← pow_succ, Nat.sub_add_cancel hv]]
    field_simp; ring
  by_cases hge : -(1 / qParam ^ v - (1 - 1 / qParam) / qParam ^ 39) * s ≤ t
  · obtain ⟨a, b, ha, hb, hau, hbv, hmem⟩ := hcov t ⟨hge, ht.2⟩
    exact ⟨a, b, ha, hb, hau, fun k hk ↦ hbv k (by omega), hmem⟩
  · have ht' : t + shift ∈ boxProjInterval u v s := by
      rw [boxProjInterval, Set.mem_Icc]
      exact ⟨by linarith [ht.1, hv_pow], by linarith [not_le.mp hge, hover]⟩
    obtain ⟨a, b, ha, hb, hau, hbv, hmem⟩ := hcov (t + shift) ht'
    let k0 : Fin 40 := ⟨v - 1, by omega⟩
    let b' : Fin 40 → ℝ := fun k ↦ if k = k0 then 1 else b k
    have hbk0 : b k0 = 0 := hbv k0 (by dsimp [k0]; omega)
    have hb_sum : (∑ k : Fin 40, b' k / qParam ^ (k : ℕ)) =
        1 / qParam ^ (v - 1) + ∑ k : Fin 40, b k / qParam ^ (k : ℕ) := by
      have hs : ∀ k : Fin 40, b' k / qParam ^ (k : ℕ) =
          (if k = k0 then 1 / qParam ^ (k : ℕ) else 0) + b k / qParam ^ (k : ℕ) := fun k ↦ by
        by_cases hk : k = k0
        · subst hk; simp [b', hbk0]
        · simp [b', hk]
      simp [hs, Finset.sum_add_distrib, k0]
    refine ⟨a, b', ha, fun k ↦ if hk : k = k0 then .inr (by simp [b', hk]) else by
        simpa [b', hk] using hb k,
      hau, fun k hk ↦ by
        have hne : k ≠ k0 := fun h ↦ by subst h; dsimp [k0] at hk; omega
        simpa [b', hne] using hbv k (by omega),
      ?_⟩
    rw [returnMap_eq_proj, hb_sum]
    convert hmem using 2; rw [returnMap_eq_proj]; dsimp [shift]; ring

private theorem cond1_overlap_of_ratio {s : ℝ} (hs_pos : 0 < s) {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hrat : (pParam - 2) * (qParam - 1) / ((pParam - 1) * sStar s) +
      2 * (qParam - 1) * pParam ^ (u - 1) / qParam ^ 39 < pParam ^ (u - 1) / qParam ^ (v - 1)) :
    (1 - 1 / pParam) / pParam ^ (u - 1) -
        (1 / qParam ^ v - (1 - 1 / qParam) / qParam ^ 39) * s
      ≤ 1 / pParam ^ u - (1 - 1 / qParam) * s / qParam ^ 39 := by
  have hp := pParam_pos; have hq := qParam_pos
  have hp1 : 0 < pParam - 1 := by linarith [two_lt_pParam]
  have hq1 : 0 < qParam - 1 := by linarith [two_lt_qParam]
  have hss_pos : 0 < sStar s := mul_pos sStar_factor_pos hs_pos
  have hpu : 0 < pParam ^ u := pow_pos hp u
  have hp1' := hp1.ne'; have hq1' := hq1.ne'; have hs' := hss_pos.ne'
  have hq39 := pow_ne_zero 39 qParam_ne_zero
  have hpne := pParam_ne_zero; have hqne := qParam_ne_zero
  have hmul : (pParam - 2) / sStar s <
      (pParam ^ (u - 1) / qParam ^ (v - 1)) * ((pParam - 1) / (qParam - 1)) -
        2 * (pParam - 1) * pParam ^ (u - 1) / qParam ^ 39 := by
    have h1 := mul_lt_mul_of_pos_right hrat (div_pos hp1 hq1)
    have hLHS : (pParam - 2) * (qParam - 1) / ((pParam - 1) * sStar s) *
        ((pParam - 1) / (qParam - 1)) = (pParam - 2) / sStar s := by field_simp
    have hAdd : 2 * (qParam - 1) * pParam ^ (u - 1) / qParam ^ 39 *
        ((pParam - 1) / (qParam - 1)) = 2 * (pParam - 1) * pParam ^ (u - 1) / qParam ^ 39 := by
      field_simp
    rw [add_mul, hLHS, hAdd] at h1
    linarith
  have hsu : s = qParam * (pParam - 1) / (pParam * (qParam - 1)) * sStar s := by
    rw [← sCritParam_def, sCritParam_mul_sStar]
  have hp_split : pParam ^ u = pParam ^ (u - 1) * pParam := by
    rw [← pow_succ, Nat.sub_add_cancel hu]
  have hq_split : qParam ^ v = qParam ^ (v - 1) * qParam := by
    rw [← pow_succ, Nat.sub_add_cancel hv]
  rw [← sub_nonneg]; refine (mul_nonneg_iff_of_pos_left hpu).mp ?_
  rw [hsu, hp_split, hq_split]
  have hcalc : pParam ^ (u - 1) * pParam *
      (1 / (pParam ^ (u - 1) * pParam) -
        (1 - 1 / qParam) * (qParam * (pParam - 1) / (pParam * (qParam - 1)) * sStar s) /
          qParam ^ 39 -
        ((1 - 1 / pParam) / pParam ^ (u - 1) -
          (1 / (qParam ^ (v - 1) * qParam) - (1 - 1 / qParam) / qParam ^ 39) *
            (qParam * (pParam - 1) / (pParam * (qParam - 1)) * sStar s))) =
      sStar s * ((pParam ^ (u - 1) / qParam ^ (v - 1) * ((pParam - 1) / (qParam - 1)) -
        2 * (pParam - 1) * pParam ^ (u - 1) / qParam ^ 39) - (pParam - 2) / sStar s) := by
    field_simp; ring
  rw [hcalc]; exact mul_nonneg hss_pos.le (sub_pos.mpr hmul).le

private theorem cond2_overlap_of_ratio {s : ℝ} (hs_pos : 0 < s) {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hrat : pParam ^ (u - 1) / qParam ^ (v - 1) <
      (qParam - 1) / ((pParam - 1) * (qParam - 2) * sStar s) -
        2 * (qParam - 1) * pParam ^ (u - 1) / ((qParam - 2) * qParam ^ 39)) :
    -(1 / qParam ^ v - (1 - 1 / qParam) / qParam ^ 39) * s ≤
      1 / pParam ^ u - (1 - 1 / qParam) * s / qParam ^ 39 -
        s * ((1 - 1 / qParam) / qParam ^ (v - 1)) := by
  have hp := pParam_pos; have hq := qParam_pos
  have hp1 : 0 < pParam - 1 := by linarith [two_lt_pParam]
  have hq1 : 0 < qParam - 1 := by linarith [two_lt_qParam]
  have hq2 : 0 < qParam - 2 := by linarith [two_lt_qParam]
  have hss_pos : 0 < sStar s := mul_pos sStar_factor_pos hs_pos
  have hpu : 0 < pParam ^ u := pow_pos hp u
  have hsu : s = qParam * (pParam - 1) / (pParam * (qParam - 1)) * sStar s := by
    rw [← sCritParam_def, sCritParam_mul_sStar]
  have hp_split : pParam ^ u = pParam ^ (u - 1) * pParam := by
    rw [← pow_succ, Nat.sub_add_cancel hu]
  have hq_split : qParam ^ v = qParam ^ (v - 1) * qParam := by
    rw [← pow_succ, Nat.sub_add_cancel hv]
  have hpne := pParam_ne_zero; have hqne := qParam_ne_zero
  have hp1' := hp1.ne'; have hq1' := hq1.ne'; have hq2' := hq2.ne'
  have hq39 := pow_ne_zero 39 hqne; have hs' := hss_pos.ne'
  rw [← sub_nonneg]; refine (mul_nonneg_iff_of_pos_left hpu).mp ?_
  rw [hsu, hp_split, hq_split]
  have hcalc : pParam ^ (u - 1) * pParam *
      ((1 / (pParam ^ (u - 1) * pParam) -
          (1 - 1 / qParam) * (qParam * (pParam - 1) / (pParam * (qParam - 1)) * sStar s) /
            qParam ^ 39 -
          qParam * (pParam - 1) / (pParam * (qParam - 1)) * sStar s *
            ((1 - 1 / qParam) / qParam ^ (v - 1))) -
        -(1 / (qParam ^ (v - 1) * qParam) - (1 - 1 / qParam) / qParam ^ 39) *
          (qParam * (pParam - 1) / (pParam * (qParam - 1)) * sStar s)) =
      (pParam - 1) * (qParam - 2) * sStar s / (qParam - 1) *
        (((qParam - 1) / ((pParam - 1) * (qParam - 2) * sStar s) -
            2 * (qParam - 1) * pParam ^ (u - 1) / ((qParam - 2) * qParam ^ 39)) -
          pParam ^ (u - 1) / qParam ^ (v - 1)) := by
    field_simp; ring
  rw [hcalc]
  exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hp1.le hq2.le) hss_pos.le) hq1.le)
    (sub_pos.mpr hrat).le

private def boxStep (u v : ℕ) : ℕ × ℕ :=
  if u = 1 ∧ v = 1 then (1, 1)
  else if u = 1 then (1, v - 1)
  else if v = 1 then (u - 1, 1)
  else if 40 * (u - 1) > 31 * (v - 1) then (u - 1, v)
  else (u, v - 1)

private theorem boxCovered_boxStep {s : ℝ} (hs : s ∈ Set.Icc s1Param s2Param) {u v : ℕ}
    (hu : 1 ≤ u) (hu28 : u ≤ 28) (hv : 1 ≤ v) (hv37 : v ≤ 37) (hne : ¬ (u = 1 ∧ v = 1))
    (hcov : BoxCovered s u v) :
    BoxCovered s (boxStep u v).1 (boxStep u v).2 ∧
      1 ≤ (boxStep u v).1 ∧ (boxStep u v).1 ≤ 28 ∧
      1 ≤ (boxStep u v).2 ∧ (boxStep u v).2 ≤ 37 ∧
      (boxStep u v).1 + (boxStep u v).2 < u + v := by
  have hs_pos : 0 < s := lt_of_lt_of_le s1Param_pos hs.1
  obtain ⟨hc1, hc2⟩ := cond_main_ratio_bounds hs
  have hstep_left : pParam ^ (u - 1) / qParam ^ (v - 1) >
      (pParam - 2) * (qParam - 1) / ((pParam - 1) * sStar s) +
        2 * (qParam - 1) * pParam ^ (u - 1) / qParam ^ 39 →
      BoxCovered s (u - 1) v := fun h ↦
    boxCovered_step_left hu hu28 hcov (cond1_overlap_of_ratio hs_pos hu hv h)
  have hstep_right : pParam ^ (u - 1) / qParam ^ (v - 1) <
      (qParam - 1) / ((pParam - 1) * (qParam - 2) * sStar s) -
        2 * (qParam - 1) * pParam ^ (u - 1) / ((qParam - 2) * qParam ^ 39) →
      BoxCovered s u (v - 1) := fun h ↦
    boxCovered_step_right hv hv37 hcov (cond2_overlap_of_ratio hs_pos hu hv h)
  dsimp [boxStep]; simp only [hne, ↓reduceIte]
  by_cases hu1 : u = 1
  · subst hu1; simp only [↓reduceIte]
    have he := err_q39_bounds (i := 0) (by omega)
    have hq_ge : (266302 / 100000 : ℝ) < qParam := qParam_bounds.1
    have h1q : pParam ^ (1 - 1) / qParam ^ (v - 1) < 38 / 100 := by
      have hv1 : 1 ≤ v - 1 := by omega
      have hqp := pow_le_pow_right₀ (by linarith : 1 ≤ qParam) hv1
      simp only [Nat.sub_self, pow_zero, pow_one] at hqp ⊢
      exact (div_le_div_of_nonneg_left zero_le_one qParam_pos hqp).trans_lt
        ((one_div_lt_one_div_of_lt (by norm_num) hq_ge).trans (by norm_num))
    exact ⟨hstep_right (by linarith [hc2, he.2.1]), le_rfl, by omega, by omega, by omega, by omega⟩
  · simp only [hu1, ↓reduceIte]
    by_cases hv1 : v = 1
    · subst hv1; simp only [↓reduceIte]
      have he := err_q39_bounds (i := u - 1) (by omega)
      have hpow : pParam ≤ pParam ^ (u - 1) := by
        simpa using pow_le_pow_right₀ (by linarith [two_lt_pParam] : (1 : ℝ) ≤ pParam)
          (by omega : 1 ≤ u - 1)
      have hp_le : 353892 / 100000 < pParam ^ (u - 1) := pParam_bounds.1.trans_le hpow
      have hrat : (pParam - 2) * (qParam - 1) / ((pParam - 1) * sStar s) +
          2 * (qParam - 1) * pParam ^ (u - 1) / qParam ^ 39 <
          pParam ^ (u - 1) / qParam ^ (1 - 1) := by
        simp only [Nat.sub_self, pow_zero, div_one]; linarith [hc1, he.1]
      exact ⟨hstep_left hrat, by omega, by omega, le_rfl, by omega, by omega⟩
    · simp only [hv1, ↓reduceIte]
      set i := u - 1; set j := v - 1
      have hi1 : 1 ≤ i := by omega
      have hi27 : i ≤ 27 := by omega
      have he := err_q39_bounds hi27
      by_cases hgt : 40 * i > 31 * j
      · simp only [hgt, ↓reduceIte]
        have hg := pParam_pow_div_qParam_pow_gt hi1 hgt
        have hrat : (pParam - 2) * (qParam - 1) / ((pParam - 1) * sStar s) +
            2 * (qParam - 1) * pParam ^ i / qParam ^ 39 < pParam ^ i / qParam ^ j := by
          have hg4 : 11347 / 10000 < gammaParam ^ 4 := by
            linarith [gammaParam_pow_four_bounds.1]
          by_cases hi27' : i = 27
          · have := hg.1 hi27'; linarith [hc1, he.1]
          · by_cases hi26' : i = 26
            · have := hg.2.1 hi26'; have he26 := (he.2.2.1 (by omega)).1; linarith [hc1]
            · have := hg.2.2; have hγ : gammaParam = 10321 / 10000 := gammaParam_def
              have he25 := (he.2.2.2 (by omega)).1; linarith [hc1]
        exact ⟨hstep_left hrat, by omega, by omega, by omega, by omega, by omega⟩
      · have hlt : 40 * i < 31 * j := by omega
        simp only [hgt, ↓reduceIte]
        have hl := pParam_pow_div_qParam_pow_lt hlt
        have hrat : pParam ^ i / qParam ^ j <
            (qParam - 1) / ((pParam - 1) * (qParam - 2) * sStar s) -
              2 * (qParam - 1) * pParam ^ i / ((qParam - 2) * qParam ^ 39) := by
          by_cases hi27' : i = 27
          · have := hl.1 hi27'; linarith [hc2, he.2.1]
          · by_cases hi26' : i = 26
            · have := hl.2.1 hi26'; have he26 := (he.2.2.1 (by omega)).2; linarith [hc2]
            · have := hl.2.2
              have hγi : gammaParam⁻¹ < 9689 / 10000 := by rw [gammaParam_def]; norm_num
              have he25 := (he.2.2.2 (by omega)).2; linarith [hc2]
        exact ⟨hstep_right hrat, by omega, by omega, by omega, by omega, by omega⟩

private theorem boxCovered_one_one {s : ℝ} (hs : s ∈ Set.Icc s1Param s2Param) :
    BoxCovered s 1 1 := by
  have hind : ∀ n u v : ℕ, u + v = n → 1 ≤ u → u ≤ 28 → 1 ≤ v → v ≤ 37 →
      BoxCovered s u v → BoxCovered s 1 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u v hsum hu hu28 hv hv37 hcov
      by_cases huv : u = 1 ∧ v = 1
      · rwa [huv.1, huv.2] at hcov
      · obtain ⟨hc', hu1', hu28', hv1', hv37', hlt⟩ :=
          boxCovered_boxStep hs hu hu28 hv hv37 huv hcov
        exact ih _ (hsum ▸ hlt) _ _ rfl hu1' hu28' hv1' hv37' hc'
  exact hind 65 28 37 rfl (by omega) le_rfl (by omega) le_rfl (boxCovered_base hs)

theorem exists_single_returnMap_mem_openSliceTarget {s t : ℝ} (hs : s ∈ Set.Icc s1Param s2Param)
    (ht : t ∈ if s ≤ sCritParam then sliceIMinus s else sliceIPlus s) :
    ∃ (a : Fin 31 → ℝ) (b : Fin 40 → ℝ),
      (∀ k, a k = 0 ∨ a k = 1) ∧ (∀ k, b k = 0 ∨ b k = 1) ∧
      returnMap s a b t ∈ openSliceTarget s := by
  have hcov := boxCovered_one_one hs
  have hdx : (1 - 1 / pParam) / pParam ^ (0 : ℕ) = 1 - 1 / pParam := by simp
  have hdy : s * ((1 - 1 / qParam) / qParam ^ (0 : ℕ)) = (1 - 1 / qParam) * s := by simp; ring
  have hbox_eq : boxProjInterval 1 1 s = Set.Icc (sliceA2Minus s) (sliceB2Plus s) := by
    rw [boxProjInterval, sliceA2Minus_eq, sliceB2Plus_eq]; simp
  have from_box : ∀ c0 d0 : ℝ, (c0 = 0 ∨ c0 = 1) → (d0 = 0 ∨ d0 = 1) →
      t - c0 * (1 - 1 / pParam) + d0 * ((1 - 1 / qParam) * s) ∈ boxProjInterval 1 1 s →
      ∃ (a : Fin 31 → ℝ) (b : Fin 40 → ℝ),
        (∀ k, a k = 0 ∨ a k = 1) ∧ (∀ k, b k = 0 ∨ b k = 1) ∧
        returnMap s a b t ∈ openSliceTarget s := by
    intro c0 d0 hc0 hd0 hmem
    obtain ⟨a, b, ha, hb, ha0, hb0, hres⟩ := hcov _ hmem
    let a' : Fin 31 → ℝ := fun k ↦ if k = 0 then c0 else a k
    let b' : Fin 40 → ℝ := fun k ↦ if k = 0 then d0 else b k
    have ha0' : a 0 = 0 := ha0 0 (by decide)
    have hb0' : b 0 = 0 := hb0 0 (by decide)
    have ha_sum : (∑ k : Fin 31, a' k / pParam ^ (k : ℕ)) =
        c0 + ∑ k : Fin 31, a k / pParam ^ (k : ℕ) := by
      have hs' : ∀ k : Fin 31, a' k / pParam ^ (k : ℕ) =
          (if k = 0 then c0 / pParam ^ (k : ℕ) else 0) + a k / pParam ^ (k : ℕ) := fun k ↦ by
        by_cases hk : k = 0 <;> simp [a', hk, ha0']
      simp [hs', Finset.sum_add_distrib]
    have hb_sum : (∑ k : Fin 40, b' k / qParam ^ (k : ℕ)) =
        d0 + ∑ k : Fin 40, b k / qParam ^ (k : ℕ) := by
      have hs' : ∀ k : Fin 40, b' k / qParam ^ (k : ℕ) =
          (if k = 0 then d0 / qParam ^ (k : ℕ) else 0) + b k / qParam ^ (k : ℕ) := fun k ↦ by
        by_cases hk : k = 0 <;> simp [b', hk, hb0']
      simp [hs', Finset.sum_add_distrib]
    refine ⟨a', b', fun k ↦ if hk : k = 0 then by simp [a', hk, hc0] else by simp [a', hk, ha k],
      fun k ↦ if hk : k = 0 then by simp [b', hk, hd0] else by simp [b', hk, hb k], ?_⟩
    rw [returnMap_eq_proj, ha_sum, hb_sum]
    convert hres using 2; rw [returnMap_eq_proj]; ring
  have hs_pos : 0 < s := lt_of_lt_of_le s1Param_pos hs.1
  have h1q : 0 < 1 - 1 / qParam := by
    rw [sub_pos, div_lt_one qParam_pos]; exact one_lt_two.trans two_lt_qParam
  have hq39 : 0 < qParam ^ 39 := pow_pos qParam_pos 39
  have hrem_pos : 0 < (1 - 1 / qParam) * s / qParam ^ 39 := by positivity
  have hp_pos : 0 < pParam := pParam_pos
  have ha1_eq : sliceA1 s + (1 - 1 / qParam) * s = sliceA2Minus s := by
    rw [sliceA1_eq, sliceA2Minus_eq]; ring
  have hb1_eq : sliceB1 s + (1 - 1 / qParam) * s = sliceB2Plus s := by
    rw [sliceB1_eq, sliceB2Plus_eq]; ring
  have ha3_eq : sliceA3 s - (1 - 1 / pParam) = sliceA2Minus s := by
    rw [sliceA3_eq, sliceA2Minus_eq]; ring
  have hb3_eq : sliceB3 s - (1 - 1 / pParam) = sliceB2Plus s := by
    rw [sliceB3_eq, sliceB2Plus_eq]; ring
  have ha2p_eq : sliceA2Plus s - (1 - 1 / pParam) + (1 - 1 / qParam) * s = sliceA2Minus s := by
    rw [sliceA2Plus_eq, sliceA2Minus_eq]; ring
  have hb2m_eq : sliceB2Minus s - (1 - 1 / pParam) + (1 - 1 / qParam) * s = sliceB2Plus s := by
    rw [sliceB2Minus_eq, sliceB2Plus_eq]; ring
  have hsub0 : t - 0 * (1 - 1 / pParam) + 0 * ((1 - 1 / qParam) * s) = t := by ring
  by_cases hsc : s ≤ sCritParam
  · simp only [hsc, ite_true, sliceIMinus_def, Set.mem_union, Set.mem_Icc] at ht
    rcases ht with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · exact from_box 0 1 (.inl rfl) (.inr rfl) (by
        rw [hbox_eq, Set.mem_Icc]; exact ⟨by linarith [ha1_eq], by linarith [hb1_eq]⟩)
    · by_cases hle : t ≤ sliceB2Plus s
      · exact from_box 0 0 (.inl rfl) (.inl rfl) (by
          rw [hbox_eq, Set.mem_Icc, hsub0]; exact ⟨h1, hle⟩)
      · have hlen := (slice_lengths_and_gaps_bounds hs).2.2.1
        have ha2p_lt_b2p : sliceA2Plus s ≤ sliceB2Plus s := by linarith
        exact from_box 1 1 (.inr rfl) (.inr rfl) (by
          rw [hbox_eq, Set.mem_Icc]
          exact ⟨by linarith [not_le.mp hle, ha2p_lt_b2p, ha2p_eq], by linarith [hb2m_eq]⟩)
    · exact from_box 1 0 (.inr rfl) (.inl rfl) (by
        rw [hbox_eq, Set.mem_Icc]; exact ⟨by linarith [ha3_eq], by linarith [hb3_eq]⟩)
  · simp only [hsc, ite_false, sliceIPlus_def, Set.mem_union, Set.mem_Icc] at ht
    rcases ht with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · exact from_box 0 1 (.inl rfl) (.inr rfl) (by
        rw [hbox_eq, Set.mem_Icc]; exact ⟨by linarith [ha1_eq], by linarith [hb1_eq]⟩)
    · by_cases hge : sliceA2Minus s ≤ t
      · exact from_box 0 0 (.inl rfl) (.inl rfl) (by
          rw [hbox_eq, Set.mem_Icc, hsub0]; exact ⟨hge, h2⟩)
      · have hlen := (slice_lengths_and_gaps_bounds hs).2.1
        have ha2m_lt_b2m : sliceA2Minus s ≤ sliceB2Minus s := by linarith
        exact from_box 1 1 (.inr rfl) (.inr rfl) (by
          rw [hbox_eq, Set.mem_Icc]
          exact ⟨by linarith [ha2p_eq], by linarith [not_le.mp hge, ha2m_lt_b2m, hb2m_eq]⟩)
    · exact from_box 1 0 (.inr rfl) (.inl rfl) (by
        rw [hbox_eq, Set.mem_Icc]; exact ⟨by linarith [ha3_eq], by linarith [hb3_eq]⟩)

/-- **Lemma 1** (`H.tex` line 536): for every $s \in [s_1, s_{\mathrm{crit}}]$, the vertical slice
$I_s^-$ is recurrent for the binary return maps $(**)$. -/
theorem lemma1_sliceIMinus_recurrent {s : ℝ} (hs : s ∈ Set.Icc s1Param sCritParam) :
    IsRecurrentForReturnMaps s (sliceIMinus s) := by
  have hs_all : s ∈ Set.Icc s1Param s2Param := ⟨hs.1, hs.2.trans sParam_chain_bounds.2.2.2.1.le⟩
  intro t ht
  obtain ⟨a, b, ha, hb, hmem⟩ := exists_single_returnMap_mem_openSliceTarget hs_all
    (by simpa [hs.2] using ht)
  exact ⟨returnMap s a b, IsBinaryReturnMap.single ha hb,
    by simpa [hs.2] using
      (mem_interior_recurrentSetL_and_slice_of_mem_openSliceTarget hs_all hmem).2⟩

/-- **Lemma 1** (`H.tex` line 536): for every $s \in (s_{\mathrm{crit}}, s_2]$, the vertical slice
$I_s^+$ is recurrent for the binary return maps $(**)$. -/
theorem lemma1_sliceIPlus_recurrent {s : ℝ} (hs : s ∈ Set.Ioc sCritParam s2Param) :
    IsRecurrentForReturnMaps s (sliceIPlus s) := by
  have hs_all : s ∈ Set.Icc s1Param s2Param :=
    ⟨sParam_chain_bounds.2.2.1.le.trans hs.1.le, hs.2⟩
  have hnot : ¬ s ≤ sCritParam := not_le.mpr hs.1
  intro t ht
  obtain ⟨a, b, ha, hb, hmem⟩ := exists_single_returnMap_mem_openSliceTarget hs_all
    (by simpa [hnot] using ht)
  exact ⟨returnMap s a b, IsBinaryReturnMap.single ha hb,
    by simpa [hnot] using
      (mem_interior_recurrentSetL_and_slice_of_mem_openSliceTarget hs_all hmem).2⟩

end Papers.arxiv_1306_5879
