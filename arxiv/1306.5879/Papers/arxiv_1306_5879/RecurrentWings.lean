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
# Lemma 2: Inductive Paving of $(-s, 1)$ on Outer Wings and $f_L, f_R$ Escape

Formalizes Lemma 2 (`H.tex`, lines 692–710) and the escaping iterates $f_L, f_R$ (`H.tex`, lines
718–727) of M. Pourbarat, *Stable intersection of middle-$\alpha$ Cantor sets*
(`arXiv:1306.5879v2`), in Lean with standard axioms.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1306_5879

open scoped BigOperators

/-! ### Lemma 2: Inductive paving of $(-s, 1)$ on the outer wings and $f_L, f_R$ escape -/

/-- Open box projection $(-s / q^v, 1 / p^u)$ for Lemma 2 and Case 3. -/
noncomputable def openBoxProj (u v : ℕ) (s : ℝ) : Set ℝ :=
  Set.Ioo (-s / qParam ^ v) (1 / pParam ^ u)

theorem openBoxProj_def (u v : ℕ) (s : ℝ) :
    openBoxProj u v s = Set.Ioo (-s / qParam ^ v) (1 / pParam ^ u) := rfl

/-- Deterministic open-box paving predicate from `(u₀, v₀)` down to `(u, v)`. -/
def OpenBoxCovered (s : ℝ) (u₀ v₀ u v : ℕ) : Prop :=
  ∀ t ∈ openBoxProj u v s,
    ∃ (a : Fin u₀ → ℝ) (b : Fin v₀ → ℝ),
      (∀ k, a k = 0 ∨ a k = 1) ∧ (∀ k, b k = 0 ∨ b k = 1) ∧
      (∀ k : Fin u₀, k.1 < u → a k = 0) ∧ (∀ k : Fin v₀, k.1 < v → b k = 0) ∧
      t - ((1 - 1 / pParam) * ∑ k : Fin u₀, a k / pParam ^ (k : ℕ) -
        s * ((1 - 1 / qParam) * ∑ k : Fin v₀, b k / qParam ^ (k : ℕ))) ∈
          openBoxProj u₀ v₀ s

theorem openBoxCovered_def (s : ℝ) (u₀ v₀ u v : ℕ) :
    OpenBoxCovered s u₀ v₀ u v =
      (∀ t ∈ openBoxProj u v s,
        ∃ (a : Fin u₀ → ℝ) (b : Fin v₀ → ℝ),
          (∀ k, a k = 0 ∨ a k = 1) ∧ (∀ k, b k = 0 ∨ b k = 1) ∧
          (∀ k : Fin u₀, k.1 < u → a k = 0) ∧ (∀ k : Fin v₀, k.1 < v → b k = 0) ∧
          t - ((1 - 1 / pParam) * ∑ k : Fin u₀, a k / pParam ^ (k : ℕ) -
            s * ((1 - 1 / qParam) * ∑ k : Fin v₀, b k / qParam ^ (k : ℕ))) ∈
              openBoxProj u₀ v₀ s) := rfl

private theorem openBoxCovered_base (s : ℝ) (u₀ v₀ : ℕ) : OpenBoxCovered s u₀ v₀ u₀ v₀ := by
  intro t ht
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ .inl rfl, fun _ ↦ .inl rfl,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, ?_⟩
  simpa using ht

private theorem openBoxCovered_step_left {s : ℝ} {u₀ v₀ u v : ℕ} (hu : 1 ≤ u) (hu0 : u ≤ u₀)
    (hcov : OpenBoxCovered s u₀ v₀ u v)
    (hover : (1 - 1 / pParam) / pParam ^ (u - 1) - s / qParam ^ v < 1 / pParam ^ u) :
    OpenBoxCovered s u₀ v₀ (u - 1) v := by
  intro t ht; rw [openBoxProj, Set.mem_Ioo] at ht
  set shift := (1 - 1 / pParam) / pParam ^ (u - 1)
  have hp_ne := pParam_ne_zero
  have hu_pow : 1 / pParam ^ (u - 1) = shift + 1 / pParam ^ u := by
    dsimp [shift]; rw [show pParam ^ u = pParam ^ (u - 1) * pParam by
      rw [← pow_succ, Nat.sub_add_cancel hu]]
    field_simp; ring
  by_cases hlt : t < 1 / pParam ^ u
  · obtain ⟨a, b, ha, hb, hau, hbv, hmem⟩ := hcov t ⟨ht.1, hlt⟩
    exact ⟨a, b, ha, hb, fun k hk ↦ hau k (by omega), hbv, hmem⟩
  · have ht' : t - shift ∈ openBoxProj u v s := by
      rw [openBoxProj, Set.mem_Ioo]
      have hneg : -s / qParam ^ v = -(s / qParam ^ v) := by ring
      exact ⟨by linarith [not_lt.mp hlt, hover, hneg], by linarith [ht.2, hu_pow]⟩
    obtain ⟨a, b, ha, hb, hau, hbv, hmem⟩ := hcov (t - shift) ht'
    let k0 : Fin u₀ := ⟨u - 1, by omega⟩
    let a' : Fin u₀ → ℝ := fun k ↦ if k = k0 then 1 else a k
    have hak0 : a k0 = 0 := hau k0 (by dsimp [k0]; omega)
    have ha_sum : (∑ k : Fin u₀, a' k / pParam ^ (k : ℕ)) =
        1 / pParam ^ (u - 1) + ∑ k : Fin u₀, a k / pParam ^ (k : ℕ) := by
      have hs : ∀ k : Fin u₀, a' k / pParam ^ (k : ℕ) =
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
    convert hmem using 1; rw [ha_sum]; dsimp [shift]; ring

private theorem openBoxCovered_step_right {s : ℝ} {u₀ v₀ u v : ℕ} (hv : 1 ≤ v) (hv0 : v ≤ v₀)
    (hcov : OpenBoxCovered s u₀ v₀ u v)
    (hover : -s / qParam ^ v < 1 / pParam ^ u - s * ((1 - 1 / qParam) / qParam ^ (v - 1))) :
    OpenBoxCovered s u₀ v₀ u (v - 1) := by
  intro t ht; rw [openBoxProj, Set.mem_Ioo] at ht
  set shift := s * ((1 - 1 / qParam) / qParam ^ (v - 1))
  have hq_ne := qParam_ne_zero
  have hv_pow : -s / qParam ^ (v - 1) = -s / qParam ^ v - shift := by
    dsimp [shift]; rw [show qParam ^ v = qParam ^ (v - 1) * qParam by
      rw [← pow_succ, Nat.sub_add_cancel hv]]
    field_simp; ring
  by_cases hgt : -s / qParam ^ v < t
  · obtain ⟨a, b, ha, hb, hau, hbv, hmem⟩ := hcov t ⟨hgt, ht.2⟩
    exact ⟨a, b, ha, hb, hau, fun k hk ↦ hbv k (by omega), hmem⟩
  · have ht' : t + shift ∈ openBoxProj u v s := by
      rw [openBoxProj, Set.mem_Ioo]
      exact ⟨by linarith [ht.1, hv_pow], by linarith [not_lt.mp hgt, hover]⟩
    obtain ⟨a, b, ha, hb, hau, hbv, hmem⟩ := hcov (t + shift) ht'
    let k0 : Fin v₀ := ⟨v - 1, by omega⟩
    let b' : Fin v₀ → ℝ := fun k ↦ if k = k0 then 1 else b k
    have hbk0 : b k0 = 0 := hbv k0 (by dsimp [k0]; omega)
    have hb_sum : (∑ k : Fin v₀, b' k / qParam ^ (k : ℕ)) =
        1 / qParam ^ (v - 1) + ∑ k : Fin v₀, b k / qParam ^ (k : ℕ) := by
      have hs : ∀ k : Fin v₀, b' k / qParam ^ (k : ℕ) =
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
    convert hmem using 1; rw [hb_sum]; dsimp [shift]; ring

private theorem wing_cond1_of_ratio {s : ℝ} (hs_pos : 0 < s) {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hrat : qParam * (pParam - 2) / (pParam * s) < pParam ^ (u - 1) / qParam ^ (v - 1)) :
    (1 - 1 / pParam) / pParam ^ (u - 1) - s / qParam ^ v < 1 / pParam ^ u := by
  have hp := pParam_pos; have hq := qParam_pos
  have hpne := pParam_ne_zero; have hqne := qParam_ne_zero
  have hpu : 0 < pParam ^ u := pow_pos hp u
  have hp_split : pParam ^ u = pParam ^ (u - 1) * pParam := by
    rw [← pow_succ, Nat.sub_add_cancel hu]
  have hq_split : qParam ^ v = qParam ^ (v - 1) * qParam := by
    rw [← pow_succ, Nat.sub_add_cancel hv]
  rw [← sub_pos]; refine (mul_pos_iff_of_pos_left hpu).mp ?_
  rw [hp_split, hq_split]
  have hcalc : pParam ^ (u - 1) * pParam *
      (1 / (pParam ^ (u - 1) * pParam) -
        ((1 - 1 / pParam) / pParam ^ (u - 1) - s / (qParam ^ (v - 1) * qParam))) =
      pParam * s / qParam * (pParam ^ (u - 1) / qParam ^ (v - 1) -
        qParam * (pParam - 2) / (pParam * s)) := by field_simp; ring
  rw [hcalc]
  exact mul_pos (div_pos (mul_pos hp hs_pos) hq) (sub_pos.mpr hrat)

private theorem wing_cond2_of_ratio {s : ℝ} (hs_pos : 0 < s) {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hrat : pParam ^ (u - 1) / qParam ^ (v - 1) < qParam / (pParam * (qParam - 2) * s)) :
    -s / qParam ^ v < 1 / pParam ^ u - s * ((1 - 1 / qParam) / qParam ^ (v - 1)) := by
  have hp := pParam_pos; have hq := qParam_pos
  have hq2 : 0 < qParam - 2 := by linarith [two_lt_qParam]
  have hpne := pParam_ne_zero; have hqne := qParam_ne_zero
  have hpu : 0 < pParam ^ u := pow_pos hp u
  have hp_split : pParam ^ u = pParam ^ (u - 1) * pParam := by
    rw [← pow_succ, Nat.sub_add_cancel hu]
  have hq_split : qParam ^ v = qParam ^ (v - 1) * qParam := by
    rw [← pow_succ, Nat.sub_add_cancel hv]
  rw [← sub_pos]; refine (mul_pos_iff_of_pos_left hpu).mp ?_
  rw [hp_split, hq_split]
  have hcalc : pParam ^ (u - 1) * pParam *
      (1 / (pParam ^ (u - 1) * pParam) - s * ((1 - 1 / qParam) / qParam ^ (v - 1)) -
        (-s / (qParam ^ (v - 1) * qParam))) =
      pParam * (qParam - 2) * s / qParam * (qParam / (pParam * (qParam - 2) * s) -
        pParam ^ (u - 1) / qParam ^ (v - 1)) := by field_simp; ring
  rw [hcalc]
  exact mul_pos (div_pos (mul_pos (mul_pos hp hq2) hs_pos) hq) (sub_pos.mpr hrat)

private noncomputable def openBoxStep (s : ℝ) (u v : ℕ) : ℕ × ℕ :=
  if u = 0 ∧ v = 0 then (0, 0)
  else if u = 0 then (0, v - 1)
  else if v = 0 then (u - 1, 0)
  else if u = 1 ∧ v = 1 then (if s ≤ s1Param then (1, 0) else (0, 1))
  else if 40 * (u - 1) > 31 * (v - 1) then (u - 1, v)
  else (u, v - 1)

theorem openBoxCovered_zero_zero {s : ℝ}
    (hs : s ∈ Set.Icc (gammaParam⁻¹ * s2Param) s1Param ∪ Set.Icc s2Param (gammaParam * s1Param))
    {u₀ v₀ : ℕ} (hu0 : u₀ ≤ 31) (hv0 : v₀ ≤ 40) :
    OpenBoxCovered s u₀ v₀ 0 0 := by
  have hs_box : s ∈ Set.Icc (gammaParam⁻¹ * s2Param) (gammaParam * s1Param) := by
    obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := sParam_chain_bounds
    rcases hs with h | h
    · exact ⟨h.1, h.2.trans (hc3.trans (hc4.trans hc5)).le⟩
    · exact ⟨(hc1.trans (hc2.trans (hc3.trans hc4))).le.trans h.1, h.2⟩
  have hsb := s_wings_bounds hs_box
  have hs_pos : 0 < s := by linarith [hsb.1]
  have hs1_lt_rhs : s1Param < qParam / (pParam * (qParam - 2)) := by
    rw [s1Param_def]
    have hq := qParam_pos; have hp := pParam_pos
    have hq2 : 0 < qParam - 2 := by linarith [two_lt_qParam]
    have h1q : 0 < 1 - 1 / qParam := by rw [sub_pos, div_lt_one hq]; linarith [two_lt_qParam]
    have h2q : 0 < 1 - 2 / qParam := by rw [sub_pos, div_lt_one hq]; exact two_lt_qParam
    have hrem : 0 < 2 * (1 - 1 / qParam) / qParam ^ 39 := by positivity
    have heq : qParam / (pParam * (qParam - 2)) = (1 / pParam) / (1 - 2 / qParam) := by
      field_simp
    rw [heq]; exact div_lt_div_of_pos_left (one_div_pos.mpr hp) h2q (by linarith)
  have hs2_gt_lhs : qParam * (pParam - 2) / pParam < s2Param := by
    rw [s2Param_def]
    have hq := qParam_pos; have hp := pParam_pos
    have hp2 : 0 < 1 - 2 / pParam := by rw [sub_pos, div_lt_one hp]; exact two_lt_pParam
    have h1q : 0 < 1 - 1 / qParam := by rw [sub_pos, div_lt_one hq]; linarith [two_lt_qParam]
    have hrem : 0 < 2 * (1 - 1 / qParam) / qParam ^ 39 := by positivity
    have hden : 0 < 1 / qParam - 2 * (1 - 1 / qParam) / qParam ^ 39 := by
      obtain ⟨_, heu⟩ := one_div_qParam_pow_39_bounds
      have h1q' : 1 - 1 / qParam ≤ 1 := by linarith [div_pos zero_lt_one hq]
      have h1qi : 1 / (266303 / 100000 : ℝ) < 1 / qParam := by have := qParam_bounds.2; gcongr
      have : 2 * (1 - 1 / qParam) / qParam ^ 39 < 2 * (1 / 2000000) := by
        rw [show 2 * (1 - 1 / qParam) / qParam ^ 39 =
            2 * ((1 - 1 / qParam) * (1 / qParam ^ 39)) by ring]
        have hmul : (1 - 1 / qParam) * (1 / qParam ^ 39) ≤ 1 * (1 / qParam ^ 39) :=
          mul_le_mul_of_nonneg_right h1q' (by positivity)
        linarith
      linarith
    have heq : qParam * (pParam - 2) / pParam = (1 - 2 / pParam) / (1 / qParam) := by
      field_simp
    rw [heq]; exact div_lt_div_of_pos_left hp2 hden (by linarith)
  have step : ∀ u v : ℕ, u ≤ u₀ → v ≤ v₀ → ¬ (u = 0 ∧ v = 0) →
      OpenBoxCovered s u₀ v₀ u v →
      OpenBoxCovered s u₀ v₀ (openBoxStep s u v).1 (openBoxStep s u v).2 ∧
        (openBoxStep s u v).1 ≤ u₀ ∧ (openBoxStep s u v).2 ≤ v₀ ∧
        (openBoxStep s u v).1 + (openBoxStep s u v).2 < u + v := by
    intro u v hu hv hne hcov
    dsimp [openBoxStep]; simp only [hne, ↓reduceIte]
    by_cases hu0' : u = 0
    · subst hu0'; simp only [↓reduceIte]
      have hv1 : 1 ≤ v := by omega
      have hhover :
          -s / qParam ^ v < 1 / pParam ^ (0 : ℕ) - s * ((1 - 1 / qParam) / qParam ^ (v - 1)) := by
        have hq := qParam_pos; have hqn : 0 < qParam ^ v := pow_pos hq v
        have hqv : qParam ^ v = qParam ^ (v - 1) * qParam := by
          rw [← pow_succ, Nat.sub_add_cancel hv1]
        have hq_ge : (1 : ℝ) ≤ qParam ^ (v - 1) :=
          one_le_pow₀ (one_lt_two.trans two_lt_qParam).le
        have hq2 : qParam - 2 < 266303 / 100000 - 2 := by linarith [qParam_bounds.2]
        have hs_q2 : s * (qParam - 2) < 1 := by
          linarith [mul_lt_mul'' hsb.2 hq2 (by linarith) (by linarith [two_lt_qParam])]
        have hq_s : s * (1 - 2 / qParam) < 1 := by
          rw [show s * (1 - 2 / qParam) = (s * (qParam - 2)) / qParam by field_simp]
          exact (div_lt_one hq).mpr (by linarith [two_lt_qParam])
        have hdiff :
            1 / pParam ^ (0 : ℕ) - s * ((1 - 1 / qParam) / qParam ^ (v - 1)) - (-s / qParam ^ v) =
            (qParam ^ (v - 1) - s * (1 - 2 / qParam)) / qParam ^ (v - 1) := by
          rw [hqv, pow_zero, div_one]; field_simp [pow_ne_zero (v - 1) qParam_ne_zero]; ring
        rw [← sub_pos, hdiff]; exact div_pos (by linarith) (pow_pos hq (v - 1))
      exact ⟨openBoxCovered_step_right hv1 hv hcov hhover, by omega, by omega, by omega⟩
    · simp only [hu0', ↓reduceIte]
      by_cases hv0' : v = 0
      · subst hv0'; simp only [↓reduceIte]
        have hu1 : 1 ≤ u := by omega
        have hhover :
            (1 - 1 / pParam) / pParam ^ (u - 1) - s / qParam ^ (0 : ℕ) < 1 / pParam ^ u := by
          have hp := pParam_pos
          have hpu : pParam ^ u = pParam ^ (u - 1) * pParam := by
            rw [← pow_succ, Nat.sub_add_cancel hu1]
          have hp_ge : (1 : ℝ) ≤ pParam ^ (u - 1) :=
            one_le_pow₀ (one_lt_two.trans two_lt_pParam).le
          have h12p : 1 - 2 / pParam < 1 - 2 / (353893 / 100000 : ℝ) := by
            have := pParam_bounds.2; gcongr
          have hdiff :
              1 / pParam ^ u - ((1 - 1 / pParam) / pParam ^ (u - 1) - s / qParam ^ (0 : ℕ)) =
              (pParam ^ (u - 1) * s - (1 - 2 / pParam)) / pParam ^ (u - 1) := by
            rw [hpu, pow_zero, div_one]; field_simp [pow_ne_zero (u - 1) pParam_ne_zero]; ring
          rw [← sub_pos, hdiff]
          refine div_pos ?_ (pow_pos hp (u - 1))
          have hmul : 1 * (112 / 100 : ℝ) < pParam ^ (u - 1) * s := by nlinarith [hp_ge, hsb.1]
          linarith
        exact ⟨openBoxCovered_step_left hu1 hu hcov hhover, by omega, by omega, by omega⟩
      · simp only [hv0', ↓reduceIte]
        by_cases hu11 : u = 1 ∧ v = 1
        · simp only [hu11, and_self, ↓reduceIte]
          rcases hu11 with ⟨rfl, rfl⟩
          by_cases hle : s ≤ s1Param
          · simp only [hle, ↓reduceIte]
            have hrat :
                pParam ^ (1 - 1) / qParam ^ (1 - 1) < qParam / (pParam * (qParam - 2) * s) := by
              simp only [Nat.sub_self, pow_zero, div_one]
              have hpq2 : 0 < pParam * (qParam - 2) :=
                mul_pos pParam_pos (by linarith [two_lt_qParam])
              rw [lt_div_iff₀ (mul_pos hpq2 hs_pos), one_mul]
              exact (mul_le_mul_of_nonneg_left hle hpq2.le).trans_lt
                ((lt_div_iff₀' hpq2).mp hs1_lt_rhs)
            exact ⟨openBoxCovered_step_right (by omega) hv hcov
              (wing_cond2_of_ratio hs_pos (by omega) (by omega) hrat),
              hu, by omega, by omega⟩
          · simp only [hle, ↓reduceIte]
            have hge : s2Param ≤ s := by
              rcases hs with h | h
              · exact absurd h.2 hle
              · exact h.1
            have hrat :
                qParam * (pParam - 2) / (pParam * s) < pParam ^ (1 - 1) / qParam ^ (1 - 1) := by
              simp only [Nat.sub_self, pow_zero, div_one]
              rw [div_lt_one (mul_pos pParam_pos hs_pos)]
              calc qParam * (pParam - 2) < pParam * s2Param :=
                    (div_lt_iff₀' pParam_pos).mp hs2_gt_lhs
                _ ≤ pParam * s := mul_le_mul_of_nonneg_left hge pParam_pos.le
            exact ⟨openBoxCovered_step_left (by omega) hu hcov
              (wing_cond1_of_ratio hs_pos (by omega) (by omega) hrat),
              by omega, hv, by omega⟩
        · simp only [hu11, ↓reduceIte]
          set i := u - 1; set j := v - 1
          have hne0 : ¬ (i = 0 ∧ j = 0) := by omega
          have heq_no : 40 * i ≠ 31 * j := by omega
          by_cases hgt : 40 * i > 31 * j
          · simp only [hgt, ↓reduceIte]
            have hi1 : 1 ≤ i := by omega
            have hgam : gammaParam ≤ pParam ^ i / qParam ^ j :=
              (pParam_pow_div_qParam_pow_gt hi1 hgt).2.2
            have hrat : qParam * (pParam - 2) / (pParam * s) < pParam ^ i / qParam ^ j := by
              have h1 : qParam * (pParam - 2) / (pParam * s) < gammaParam := by
                rw [show qParam * (pParam - 2) / (pParam * s) =
                  (qParam * (pParam - 2) / pParam) / s by ring]
                have hnum_lt : qParam * (pParam - 2) / pParam < gammaParam * s := by
                  have := hs_box.1
                  calc qParam * (pParam - 2) / pParam < s2Param := hs2_gt_lhs
                    _ = gammaParam * (gammaParam⁻¹ * s2Param) := by
                        rw [← mul_assoc, mul_inv_cancel₀ gammaParam_ne_zero, one_mul]
                    _ ≤ gammaParam * s := mul_le_mul_of_nonneg_left hs_box.1 gammaParam_pos.le
                exact (div_lt_iff₀ hs_pos).mpr hnum_lt
              exact h1.trans_le hgam
            exact ⟨openBoxCovered_step_left (by omega) hu hcov
              (wing_cond1_of_ratio hs_pos (by omega) (by omega) hrat), by omega, hv, by omega⟩
          · have hlt : 40 * i < 31 * j := by omega
            simp only [hgt, ↓reduceIte]
            have hgam : pParam ^ i / qParam ^ j ≤ gammaParam⁻¹ :=
              (pParam_pow_div_qParam_pow_lt hlt).2.2
            have hrat : pParam ^ i / qParam ^ j < qParam / (pParam * (qParam - 2) * s) := by
              have h1 : gammaParam⁻¹ < qParam / (pParam * (qParam - 2) * s) := by
                rw [← div_div]
                have hq2 : 0 < qParam - 2 := by linarith [two_lt_qParam]
                have hden_lt : gammaParam⁻¹ * s < qParam / (pParam * (qParam - 2)) := by
                  calc gammaParam⁻¹ * s ≤ gammaParam⁻¹ * (gammaParam * s1Param) :=
                        mul_le_mul_of_nonneg_left hs_box.2 (inv_pos.mpr gammaParam_pos).le
                    _ = s1Param := by
                        rw [← mul_assoc, inv_mul_cancel₀ gammaParam_ne_zero, one_mul]
                    _ < qParam / (pParam * (qParam - 2)) := hs1_lt_rhs
                exact (lt_div_iff₀ hs_pos).mpr (by linarith)
              exact hgam.trans_lt h1
            exact ⟨openBoxCovered_step_right (by omega) hv hcov
              (wing_cond2_of_ratio hs_pos (by omega) (by omega) hrat), hu, by omega, by omega⟩
  have hind : ∀ n u v : ℕ, u + v = n → u ≤ u₀ → v ≤ v₀ →
      OpenBoxCovered s u₀ v₀ u v → OpenBoxCovered s u₀ v₀ 0 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u v hsum hu hv hcov
      by_cases huv : u = 0 ∧ v = 0
      · rwa [huv.1, huv.2] at hcov
      · obtain ⟨hc', hu', hv', hlt⟩ := step u v hu hv huv hcov
        exact ih _ (hsum ▸ hlt) _ _ rfl hu' hv' hc'
  exact hind (u₀ + v₀) u₀ v₀ rfl le_rfl le_rfl (openBoxCovered_base s u₀ v₀)

/-- **Lemma 2** (`H.tex` line 692): on the outer wings
$[\gamma^{-1} s_2, s_1] \cup [s_2, \gamma s_1]$, the open interval $(-s, 1)$ is recurrent for the
binary return maps $(**)$. -/
theorem lemma2_wings_recurrent {s : ℝ}
    (hs : s ∈ Set.Icc (gammaParam⁻¹ * s2Param) s1Param ∪ Set.Icc s2Param (gammaParam * s1Param)) :
    IsRecurrentForReturnMaps s (Set.Ioo (-s) 1) := by
  have hcov := openBoxCovered_zero_zero hs (u₀ := 31) (v₀ := 40) le_rfl le_rfl
  intro t ht
  have ht0 : t ∈ openBoxProj 0 0 s := by simpa [openBoxProj] using ht
  obtain ⟨a, b, ha, hb, _, _, hmem⟩ := hcov t ht0
  have hp31 : 0 < pParam ^ 31 := pow_pos pParam_pos 31
  have hpq := pParam_pow_31_eq_qParam_pow_40
  have hreturn : returnMap s a b t ∈ Set.Ioo (-s) 1 := by
    rw [returnMap_eq_proj]; rw [openBoxProj, Set.mem_Ioo] at hmem
    have h1 := mul_lt_mul_of_pos_left hmem.1 hp31
    have h2 := mul_lt_mul_of_pos_left hmem.2 hp31
    rw [show pParam ^ 31 * (-s / qParam ^ 40) = -s by
      rw [← hpq]; field_simp [pow_ne_zero 31 pParam_ne_zero, pParam_ne_zero]] at h1
    rw [show pParam ^ 31 * (1 / pParam ^ 31) = 1 by
      field_simp [pow_ne_zero 31 pParam_ne_zero, pParam_ne_zero]] at h2
    exact ⟨h1, h2⟩
  exact ⟨returnMap s a b, IsBinaryReturnMap.single ha hb, by simpa [interior_Ioo] using hreturn⟩

theorem escape_to_inner_interval {s t : ℝ}
    (hs : s ∈ Set.Icc (gammaParam⁻¹ * s2Param) (gammaParam * s1Param)) (ht : t ∈ Set.Ioo (-s) 1) :
    ∃ (k : ℕ) (a : Fin (31 * k) → ℝ) (b : Fin (40 * k) → ℝ),
      (∀ i, a i = 0 ∨ a i = 1) ∧ (∀ j, b j = 0 ∨ b j = 1) ∧
      renormRightWord b (renormLeftWord a (s, t)) ∈ Set.prod {s} (Set.Ioo (sliceA1 s) (sliceB3 s))
      := by
  have hsb := s_wings_bounds hs
  have hs_pos : 0 < s := by linarith [hsb.1]
  have hp31_gt1 : 1 < pParam ^ 31 := one_lt_pow₀ (one_lt_two.trans two_lt_pParam) (by norm_num)
  have h1q : 0 < 1 - 1 / qParam := by
    rw [sub_pos, div_lt_one qParam_pos]; exact one_lt_two.trans two_lt_qParam
  have hq39 : 0 < qParam ^ 39 := pow_pos qParam_pos 39
  have hrem_pos : 0 < (1 - 1 / qParam) * s / qParam ^ 39 := by positivity
  obtain ⟨_, heu⟩ := one_div_qParam_pow_39_bounds
  have hrem_hi : (1 - 1 / qParam) * s / qParam ^ 39 < 1 / 1000 := by
    rw [div_eq_mul_one_div]
    have h1q1 : 1 - 1 / qParam ≤ 1 := by linarith [div_pos zero_lt_one qParam_pos]
    exact (mul_lt_mul'' (lt_of_le_of_lt (mul_le_of_le_one_left hs_pos.le h1q1) hsb.2) heu
      (mul_nonneg h1q.le hs_pos.le) (by positivity)).trans (by norm_num)
  have hpq := pParam_pow_31_eq_qParam_pow_40
  have ha1_gt : -s < sliceA1 s := by rw [sliceA1_eq]; linarith
  have hb3_lt : sliceB3 s < 1 := by rw [sliceB3_eq]; linarith
  have fL_step : ∀ u : ℝ, renormRightWord (fun _ : Fin 40 ↦ 1)
      (renormLeftWord (fun _ : Fin 31 ↦ 0) (s, u)) = (s, -s + pParam ^ 31 * (u + s)) := by
    intro u
    rw [renormRightWord_renormLeftWord_eq, returnMap_eq_proj]
    have hsumA : (∑ k : Fin 31, (0 : ℝ) / pParam ^ (k : ℕ)) = 0 := by simp
    have hsumB : (1 - 1 / qParam) * (∑ k : Fin 40, (1 : ℝ) / qParam ^ (k : ℕ)) =
        1 - 1 / qParam ^ 40 := by
      have h1q_ne : (1 / qParam : ℝ) ≠ 1 := by
        rw [one_div]; exact inv_ne_one.mpr (by linarith [two_lt_qParam])
      have hgeom := geom_sum_eq h1q_ne 40
      have hs' : (∑ k : Fin 40, (1 : ℝ) / qParam ^ (k : ℕ)) =
          ∑ k ∈ Finset.range 40, (1 / qParam) ^ k := by
        rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (1 / qParam) ^ k) 40]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [one_div_pow]
      rw [hs', hgeom]
      have hqne := qParam_ne_zero
      have hq1 : 1 - qParam ≠ 0 := by linarith [two_lt_qParam]
      field_simp; ring
    rw [hsumA, hsumB, mul_zero, zero_sub]
    ext
    · rfl
    · dsimp; rw [mul_sub, show pParam ^ 31 * -(s * (1 - 1 / qParam ^ 40)) =
        -(pParam ^ 31 - 1) * s by rw [hpq]; field_simp [qParam_ne_zero]]
      ring
  have fR_step : ∀ u : ℝ, renormRightWord (fun _ : Fin 40 ↦ 0)
      (renormLeftWord (fun _ : Fin 31 ↦ 1) (s, u)) = (s, 1 - pParam ^ 31 * (1 - u)) := by
    intro u
    rw [renormRightWord_renormLeftWord_eq, returnMap_eq_proj]
    have hsumB : (∑ k : Fin 40, (0 : ℝ) / qParam ^ (k : ℕ)) = 0 := by simp
    have hsumA : (1 - 1 / pParam) * (∑ k : Fin 31, (1 : ℝ) / pParam ^ (k : ℕ)) =
        1 - 1 / pParam ^ 31 := by
      have h1p_ne : (1 / pParam : ℝ) ≠ 1 := by
        rw [one_div]; exact inv_ne_one.mpr (by linarith [two_lt_pParam])
      have hgeom := geom_sum_eq h1p_ne 31
      have hs' : (∑ k : Fin 31, (1 : ℝ) / pParam ^ (k : ℕ)) =
          ∑ k ∈ Finset.range 31, (1 / pParam) ^ k := by
        rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (1 / pParam) ^ k) 31]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [one_div_pow]
      rw [hs', hgeom]
      have hpne := pParam_ne_zero
      have hp1 : 1 - pParam ≠ 0 := by linarith [two_lt_pParam]
      field_simp; ring
    rw [hsumB, mul_zero, mul_zero, sub_zero, hsumA]
    ext
    · rfl
    · dsimp; rw [mul_sub, show pParam ^ 31 * (1 - 1 / pParam ^ 31) = pParam ^ 31 - 1 by
        field_simp [pParam_ne_zero]]; ring
  have hL_jump : ∀ u : ℝ, u ≤ sliceA1 s → -s + pParam ^ 31 * (u + s) < sliceB3 s := by
    intro u hu
    rw [sliceA1_eq] at hu
    have hle : pParam ^ 31 * (u + s) ≤ (qParam - 1) * s := by
      have hpq' : pParam ^ 31 * ((1 - 1 / qParam) * s / qParam ^ 39) = (qParam - 1) * s := by
        rw [hpq]; field_simp [qParam_ne_zero]
      linarith [mul_le_mul_of_nonneg_left
        (by linarith : u + s ≤ (1 - 1 / qParam) * s / qParam ^ 39) (pow_pos pParam_pos 31).le]
    have hq2s : (qParam - 2) * s < (266303 / 100000 - 2) * (118 / 100) :=
      mul_lt_mul'' (by linarith [qParam_bounds.2]) hsb.2 (by linarith [two_lt_qParam]) hs_pos.le
    rw [sliceB3_eq]; linarith
  have hR_jump : ∀ u : ℝ, sliceB3 s ≤ u → sliceA1 s < 1 - pParam ^ 31 * (1 - u) := by
    intro u hu
    rw [sliceB3_eq] at hu
    have hle : pParam ^ 31 * (1 - u) ≤ (qParam - 1) * s := by
      have hpq' : pParam ^ 31 * ((1 - 1 / qParam) * s / qParam ^ 39) = (qParam - 1) * s := by
        rw [hpq]; field_simp [qParam_ne_zero]
      linarith [mul_le_mul_of_nonneg_left
        (by linarith : 1 - u ≤ (1 - 1 / qParam) * s / qParam ^ 39) (pow_pos pParam_pos 31).le]
    have hq2s : (qParam - 2) * s < (266303 / 100000 - 2) * (118 / 100) :=
      mul_lt_mul'' (by linarith [qParam_bounds.2]) hsb.2 (by linarith [two_lt_qParam]) hs_pos.le
    rw [sliceA1_eq]; linarith
  by_cases ht1 : sliceA1 s < t ∧ t < sliceB3 s
  · refine ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun j ↦ j.elim0, ?_⟩
    simp only [renormLeftWord_zero, renormRightWord_zero]
    exact ⟨rfl, ht1⟩
  · by_cases hlow : t ≤ sliceA1 s
    · have hc_pos : 0 < t + s := by linarith [ht.1]
      have harch : ∃ k : ℕ, sliceA1 s - (-s) < pParam ^ (31 * k) * (t + s) := by
        obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((sliceA1 s + s) / (t + s)) hp31_gt1
        refine ⟨k, ?_⟩; rw [pow_mul]
        calc sliceA1 s - (-s) = ((sliceA1 s + s) / (t + s)) * (t + s) := by
              field_simp [hc_pos.ne']; ring
          _ < (pParam ^ 31) ^ k * (t + s) := mul_lt_mul_of_pos_right hk hc_pos
      let k := Nat.find harch
      have hk_spec : sliceA1 s - (-s) < pParam ^ (31 * k) * (t + s) := Nat.find_spec harch
      have hk_pos : 0 < k := by
        by_contra hk0; have : k = 0 := by omega
        rw [this, mul_zero, pow_zero, one_mul] at hk_spec; linarith
      have hk_prev : pParam ^ (31 * (k - 1)) * (t + s) ≤ sliceA1 s - (-s) := by
        by_contra hlt; push Not at hlt
        exact Nat.find_min harch (by omega : k - 1 < k) hlt
      let a : Fin (31 * k) → ℝ := fun _ ↦ 0
      let b : Fin (40 * k) → ℝ := fun _ ↦ 1
      have hiter : ∀ m : ℕ, (a' : Fin (31 * m) → ℝ) → (b' : Fin (40 * m) → ℝ) →
          (∀ i, a' i = 0) → (∀ j, b' j = 1) →
          renormRightWord b' (renormLeftWord a' (s, t)) =
            (s, -s + pParam ^ (31 * m) * (t + s)) := by
        intro m
        induction m with
        | zero =>
          intro a' b' _ _
          simp only [Nat.mul_zero, renormLeftWord_zero, renormRightWord_zero, pow_zero, one_mul]
          ring_nf
        | succ m ih =>
          intro a' b' ha' hb'
          let a₁ : Fin (31 * m) → ℝ := fun _ ↦ 0
          let a₂ : Fin 31 → ℝ := fun _ ↦ 0
          let b₁ : Fin (40 * m) → ℝ := fun _ ↦ 1
          let b₂ : Fin 40 → ℝ := fun _ ↦ 1
          have ha_eq : a' = appendWords a₁ a₂ := by
            ext i; simp only [appendWords_apply]; rw [ha']; split_ifs <;> rfl
          have hb_eq : b' = appendWords b₁ b₂ := by
            ext j; simp only [appendWords_apply]; rw [hb']; split_ifs <;> rfl
          rw [ha_eq, hb_eq, ← renorm_compose_words a₁ b₁ a₂ b₂,
            ih a₁ b₁ (fun _ ↦ rfl) (fun _ ↦ rfl), fL_step]
          ext
          · rfl
          · dsimp; rw [mul_add, Nat.mul_succ, pow_add]; ring
      refine ⟨k, a, b, fun _ ↦ .inl rfl, fun _ ↦ .inr rfl, ?_⟩
      rw [hiter k a b (fun _ ↦ rfl) (fun _ ↦ rfl)]
      refine ⟨rfl, ?_, ?_⟩
      · dsimp; linarith
      · have hprev_le : -s + pParam ^ (31 * (k - 1)) * (t + s) ≤ sliceA1 s := by linarith
        have hstep_val : -s + pParam ^ (31 * k) * (t + s) =
            -s + pParam ^ 31 * ((-s + pParam ^ (31 * (k - 1)) * (t + s)) + s) := by
          rw [show 31 * k = 31 * (k - 1) + 31 by omega, pow_add]; ring
        dsimp; rw [hstep_val]; exact hL_jump _ hprev_le
    · have hhigh : sliceB3 s ≤ t := by
        by_contra hlt; push Not at hlt
        exact ht1 ⟨not_le.mp hlow, hlt⟩
      have hc_pos : 0 < 1 - t := by linarith [ht.2]
      have harch : ∃ k : ℕ, 1 - sliceB3 s < pParam ^ (31 * k) * (1 - t) := by
        obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((1 - sliceB3 s) / (1 - t)) hp31_gt1
        refine ⟨k, ?_⟩; rw [pow_mul]
        calc 1 - sliceB3 s = ((1 - sliceB3 s) / (1 - t)) * (1 - t) := by
              field_simp [hc_pos.ne']
          _ < (pParam ^ 31) ^ k * (1 - t) := mul_lt_mul_of_pos_right hk hc_pos
      let k := Nat.find harch
      have hk_spec : 1 - sliceB3 s < pParam ^ (31 * k) * (1 - t) := Nat.find_spec harch
      have hk_pos : 0 < k := by
        by_contra hk0; have : k = 0 := by omega
        rw [this, mul_zero, pow_zero, one_mul] at hk_spec; linarith
      have hk_prev : pParam ^ (31 * (k - 1)) * (1 - t) ≤ 1 - sliceB3 s := by
        by_contra hlt; push Not at hlt
        exact Nat.find_min harch (by omega : k - 1 < k) hlt
      let a : Fin (31 * k) → ℝ := fun _ ↦ 1
      let b : Fin (40 * k) → ℝ := fun _ ↦ 0
      have hiter : ∀ m : ℕ, (a' : Fin (31 * m) → ℝ) → (b' : Fin (40 * m) → ℝ) →
          (∀ i, a' i = 1) → (∀ j, b' j = 0) →
          renormRightWord b' (renormLeftWord a' (s, t)) =
            (s, 1 - pParam ^ (31 * m) * (1 - t)) := by
        intro m
        induction m with
        | zero =>
          intro a' b' _ _
          simp only [Nat.mul_zero, renormLeftWord_zero, renormRightWord_zero, pow_zero, one_mul]
          ring_nf
        | succ m ih =>
          intro a' b' ha' hb'
          let a₁ : Fin (31 * m) → ℝ := fun _ ↦ 1
          let a₂ : Fin 31 → ℝ := fun _ ↦ 1
          let b₁ : Fin (40 * m) → ℝ := fun _ ↦ 0
          let b₂ : Fin 40 → ℝ := fun _ ↦ 0
          have ha_eq : a' = appendWords a₁ a₂ := by
            ext i; simp only [appendWords_apply]; rw [ha']; split_ifs <;> rfl
          have hb_eq : b' = appendWords b₁ b₂ := by
            ext j; simp only [appendWords_apply]; rw [hb']; split_ifs <;> rfl
          rw [ha_eq, hb_eq, ← renorm_compose_words a₁ b₁ a₂ b₂,
            ih a₁ b₁ (fun _ ↦ rfl) (fun _ ↦ rfl), fR_step]
          ext
          · rfl
          · dsimp; rw [mul_add, Nat.mul_succ, pow_add]; ring
      refine ⟨k, a, b, fun _ ↦ .inr rfl, fun _ ↦ .inl rfl, ?_⟩
      rw [hiter k a b (fun _ ↦ rfl) (fun _ ↦ rfl)]
      refine ⟨rfl, ?_, ?_⟩
      · have hprev_ge : sliceB3 s ≤ 1 - pParam ^ (31 * (k - 1)) * (1 - t) := by linarith
        have hstep_val : 1 - pParam ^ (31 * k) * (1 - t) =
            1 - pParam ^ 31 * (1 - (1 - pParam ^ (31 * (k - 1)) * (1 - t))) := by
          rw [show 31 * k = 31 * (k - 1) + 31 by omega, pow_add]; ring
        dsimp; rw [hstep_val]; exact hR_jump _ hprev_ge
      · dsimp; linarith

end Papers.arxiv_1306_5879
