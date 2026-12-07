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

public import Papers.arxiv_1306_5879.SquareCoverings
import Mathlib.Tactic

/-!
# Renormalization Word Algebra and Power-Ratio Bounds

Word concatenation and commutativity for the transferred planar renormalization operators $(*)$,
together with the rational enclosures and Diophantine gap bounds $p^i / q^j$ used in Lemma 1 and
Lemma 2 of Section 4 (`H.tex`, lines 483–727) of M. Pourbarat, *Stable intersection of
middle-$\alpha$ Cantor sets* (`arXiv:1306.5879v2`), in Lean with standard axioms.

## Source correspondence

* Section 4 (`H.tex`, lines 483–498, 662–685, 706–715): commutativity of left/right operators,
  exact $q^{-39}$ tail enclosures, and Diophantine bounds on $p^i / q^j = \gamma^{40i - 31j}$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1306_5879

open scoped BigOperators

/-! ### Word concatenation and operator commutativity -/

/-- Left and right transferred renormalization operators commute identically on $\mathbb{R}^2$. -/
theorem renormLeft_renormRight_comm (a b : ℝ) (st : ℝ × ℝ) :
    renormLeft a (renormRight b st) = renormRight b (renormLeft a st) := by
  ext <;> simp [renormLeft_def, renormRight_def] <;> ring

private lemma renormLeft_renormRightSeq_comm (a : ℝ) (g : ℕ → ℝ) (n : ℕ) (st : ℝ × ℝ) :
    renormLeft a (renormRightSeq g n st) = renormRightSeq g n (renormLeft a st) := by
  induction n generalizing st with
  | zero => rfl
  | succ n ih => simp [renormRightSeq_succ, renormLeft_renormRight_comm, ih]

private lemma renormRightSeq_renormLeftSeq_comm (f g : ℕ → ℝ) (m n : ℕ) (st : ℝ × ℝ) :
    renormRightSeq g n (renormLeftSeq f m st) = renormLeftSeq f m (renormRightSeq g n st) := by
  induction m generalizing st with
  | zero => rfl
  | succ m ih =>
    rw [renormLeftSeq_succ, ← renormLeft_renormRightSeq_comm, ih, ← renormLeftSeq_succ]

/-- Multi-step words of left and right renormalization operators commute identically. -/
theorem renormRightWord_renormLeftWord_comm {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ)
    (st : ℝ × ℝ) :
    renormRightWord b (renormLeftWord a st) = renormLeftWord a (renormRightWord b st) := by
  rw [renormLeftWord_eq_seq, renormRightWord_eq_seq, renormLeftWord_eq_seq, renormRightWord_eq_seq]
  exact renormRightSeq_renormLeftSeq_comm _ _ m n st

/-- Concatenation of two finite digit words `u : Fin m → ℝ` and `v : Fin n → ℝ`. -/
def appendWords {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ) : Fin (m + n) → ℝ :=
  fun k ↦ if hk : k.1 < m then u ⟨k.1, hk⟩ else v ⟨k.1 - m, by omega⟩

theorem appendWords_def {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ) :
    appendWords u v = fun k ↦ if hk : k.1 < m then u ⟨k.1, hk⟩ else v ⟨k.1 - m, by omega⟩ :=
  rfl

@[simp, grind =]
theorem appendWords_apply {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ) (k : Fin (m + n)) :
    appendWords u v k = if hk : k.1 < m then u ⟨k.1, hk⟩ else v ⟨k.1 - m, by omega⟩ := rfl

theorem appendWords_binary {m n : ℕ} {u : Fin m → ℝ} {v : Fin n → ℝ}
    (hu : ∀ i, u i = 0 ∨ u i = 1) (hv : ∀ j, v j = 0 ∨ v j = 1) (k : Fin (m + n)) :
    appendWords u v k = 0 ∨ appendWords u v k = 1 := by
  dsimp [appendWords]; split_ifs with hk
  · exact hu _
  · exact hv _

@[simp, grind =]
theorem renormLeftWord_zero (u : Fin 0 → ℝ) (st : ℝ × ℝ) :
    renormLeftWord u st = st := by
  rw [renormLeftWord_eq_seq]; simp

@[simp, grind =]
theorem renormRightWord_zero (v : Fin 0 → ℝ) (st : ℝ × ℝ) :
    renormRightWord v st = st := by
  rw [renormRightWord_eq_seq]; simp

theorem renormLeftWord_append {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ)
    (st : ℝ × ℝ) :
    renormLeftWord (appendWords u v) st = renormLeftWord v (renormLeftWord u st) := by
  rcases st with ⟨s, t⟩
  simp only [renormLeftWord_eq_seq, renormLeftSeq_apply]
  have hsum :
      (∑ k ∈ Finset.range (m + n),
        (if h : k < m + n then appendWords u v ⟨k, h⟩ else 0) * pParam ^ (m + n - 1 - k)) =
      pParam ^ n * (∑ k ∈ Finset.range m,
        (if h : k < m then u ⟨k, h⟩ else 0) * pParam ^ (m - 1 - k)) +
      ∑ j ∈ Finset.range n,
        (if h : j < n then v ⟨j, h⟩ else 0) * pParam ^ (n - 1 - j) := by
    rw [Finset.sum_range_add, Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
      (Finset.sum_congr rfl fun j hj ↦ ?_)
    · have hkm : k < m := Finset.mem_range.mp hk
      have hkn : k < m + n := by omega
      simp only [hkn, dite_true, hkm, appendWords_apply]
      rw [show m + n - 1 - k = (m - 1 - k) + n by omega, pow_add]; ring
    · have hjn : j < n := Finset.mem_range.mp hj
      have hmn : m + j < m + n := by omega
      have hnot : ¬ m + j < m := by omega
      simp only [hmn, dite_true, appendWords_apply, hnot, dite_false, hjn]
      rw [show m + n - 1 - (m + j) = n - 1 - j by omega]
      congr 2; ext; simp
  rw [hsum]; ext <;> [dsimp; dsimp] <;> rw [pow_add] <;> ring

theorem renormRightWord_append {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ)
    (st : ℝ × ℝ) :
    renormRightWord (appendWords u v) st = renormRightWord v (renormRightWord u st) := by
  rcases st with ⟨s, t⟩
  simp only [renormRightWord_eq_seq, renormRightSeq_apply]
  have hsum :
      (∑ k ∈ Finset.range (m + n),
        (if h : k < m + n then appendWords u v ⟨k, h⟩ else 0) * qParam ^ (m + n - 1 - k)) =
      qParam ^ n * (∑ k ∈ Finset.range m,
        (if h : k < m then u ⟨k, h⟩ else 0) * qParam ^ (m - 1 - k)) +
      ∑ j ∈ Finset.range n,
        (if h : j < n then v ⟨j, h⟩ else 0) * qParam ^ (n - 1 - j) := by
    rw [Finset.sum_range_add, Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
      (Finset.sum_congr rfl fun j hj ↦ ?_)
    · have hkm : k < m := Finset.mem_range.mp hk
      have hkn : k < m + n := by omega
      simp only [hkn, dite_true, hkm, appendWords_apply]
      rw [show m + n - 1 - k = (m - 1 - k) + n by omega, pow_add]; ring
    · have hjn : j < n := Finset.mem_range.mp hj
      have hmn : m + j < m + n := by omega
      have hnot : ¬ m + j < m := by omega
      simp only [hmn, dite_true, appendWords_apply, hnot, dite_false, hjn]
      rw [show m + n - 1 - (m + j) = n - 1 - j by omega]
      congr 2; ext; simp
  have hq : qParam ≠ 0 := qParam_ne_zero
  have hqm : qParam ^ m ≠ 0 := pow_ne_zero m hq
  have hqn : qParam ^ n ≠ 0 := pow_ne_zero n hq
  rw [hsum]; ext
  · dsimp; rw [pow_add, div_div]
  · dsimp; rw [pow_add]; field_simp; ring

theorem renorm_compose_words {m₁ n₁ m₂ n₂ : ℕ} (a₁ : Fin m₁ → ℝ) (b₁ : Fin n₁ → ℝ)
    (a₂ : Fin m₂ → ℝ) (b₂ : Fin n₂ → ℝ) (st : ℝ × ℝ) :
    renormRightWord b₂ (renormLeftWord a₂ (renormRightWord b₁ (renormLeftWord a₁ st))) =
      renormRightWord (appendWords b₁ b₂) (renormLeftWord (appendWords a₁ a₂) st) := by
  rw [← renormRightWord_renormLeftWord_comm a₂ b₁, ← renormLeftWord_append a₁ a₂ st,
    ← renormRightWord_append b₁ b₂]

/-! ### Slope enclosures, Diophantine power-ratio bounds, and Condition (3) estimates -/

theorem sCritParam_tight :
    114881 / 100000 < sCritParam ∧ sCritParam < 114884 / 100000 := by
  rw [sCritParam_def]; have hpl := pParam_bounds.1; have hpu := pParam_bounds.2
  have hql := qParam_bounds.1; have hqu := qParam_bounds.2
  have hn1 := mul_lt_mul'' hql (by linarith : 353892 / 100000 - 1 < pParam - 1)
    (by norm_num) (by norm_num)
  have hn2 := mul_lt_mul'' hqu (by linarith : pParam - 1 < 353893 / 100000 - 1)
    (by linarith) (by linarith)
  have hd1 := mul_lt_mul'' hpl (by linarith : 266302 / 100000 - 1 < qParam - 1)
    (by norm_num) (by norm_num)
  have hd2 := mul_lt_mul'' hpu (by linarith : qParam - 1 < 266303 / 100000 - 1)
    (by linarith) (by linarith)
  exact ⟨lt_trans (by norm_num) (div_lt_div₀ hn1 hd2.le (by positivity) (by linarith)),
    lt_trans (div_lt_div₀ hn2 hd1.le (by linarith) (by linarith)) (by norm_num)⟩

theorem s_bounds_Icc {s : ℝ} (hs : s ∈ Set.Icc s1Param s2Param) :
    113479 / 100000 < s ∧ s < 115815 / 100000 := by
  obtain ⟨hd1, _, _, hd2⟩ := deltaParam_bounds; obtain ⟨hs1, hs2⟩ := sStar_mem_Icc_delta hs
  have hsc := sCritParam_tight
  have hm1 := mul_lt_mul'' hsc.1 (hd1.trans_le hs1) (by norm_num) (by norm_num)
  have hm2 := mul_lt_mul'' hsc.2 (hs2.trans_lt hd2) (by linarith [hsc.1]) (by linarith [hd1, hs1])
  rw [sCritParam_mul_sStar] at hm1 hm2; exact ⟨by linarith, by linarith⟩

theorem s_wings_bounds {s : ℝ}
    (hs : s ∈ Set.Icc (gammaParam⁻¹ * s2Param) (gammaParam * s1Param)) :
    112 / 100 < s ∧ s < 118 / 100 := by
  obtain ⟨hpl, hpu⟩ := pParam_bounds
  obtain ⟨hql, hqu⟩ := qParam_bounds
  obtain ⟨_, heu⟩ := one_div_qParam_pow_39_bounds
  have hppos : 0 < pParam := pParam_pos
  have hqpos : 0 < qParam := qParam_pos
  have h1q : 0 < 1 - 1 / qParam := by rw [sub_pos, div_lt_one hqpos]; linarith
  have hrem_pos : 0 < 2 * (1 - 1 / qParam) / qParam ^ 39 := by positivity
  have hrem_hi : 2 * (1 - 1 / qParam) / qParam ^ 39 <
      2 * (1 - 1 / (266303 / 100000 : ℝ)) * (1 / 2000000) := by
    rw [div_eq_mul_one_div]
    have : 1 - 1 / qParam < 1 - 1 / (266303 / 100000 : ℝ) := by
      have : 1 / (266303 / 100000 : ℝ) < 1 / qParam := by gcongr
      linarith
    exact mul_lt_mul'' (by linarith) heu (by linarith) (by positivity)
  have hs1_ub : s1Param < 1135 / 1000 := by
    rw [s1Param_def]
    have hnum_u : 1 / pParam < 1 / (353892 / 100000 : ℝ) := by gcongr
    have h2q_lo : 1 - 2 / (266302 / 100000 : ℝ) < 1 - 2 / qParam := by
      have : 2 / qParam < 2 / (266302 / 100000 : ℝ) := by gcongr
      linarith
    exact lt_trans (div_lt_div₀ hnum_u (by linarith : 1 - 2 / (266302 / 100000 : ℝ) ≤
      1 - 2 / qParam + 2 * (1 - 1 / qParam) / qParam ^ 39) (by norm_num) (by norm_num))
      (by norm_num)
  have hs2_lb : 1158 / 1000 < s2Param := by
    rw [s2Param_def]
    have hnum_lo : 1 - 2 / (353892 / 100000 : ℝ) < 1 - 2 / pParam := by
      have : 2 / pParam < 2 / (353892 / 100000 : ℝ) := by gcongr
      linarith
    have h1q_hi : 1 / qParam < 1 / (266302 / 100000 : ℝ) := by gcongr
    have h1q_lo : 1 / (266303 / 100000 : ℝ) < 1 / qParam := by gcongr
    have hden_pos : 0 < 1 / qParam - 2 * (1 - 1 / qParam) / qParam ^ 39 := by linarith
    exact lt_trans (by norm_num) (div_lt_div₀ hnum_lo
      (by linarith : 1 / qParam - 2 * (1 - 1 / qParam) / qParam ^ 39 ≤ 1 / (266302 / 100000 : ℝ))
      (by linarith) hden_pos)
  have hlo : (112 / 100 : ℝ) < gammaParam⁻¹ * s2Param := by
    have h1 := mul_lt_mul_of_pos_left hs2_lb (inv_pos.mpr gammaParam_pos)
    rw [gammaParam_def] at h1 ⊢; norm_num at h1 ⊢; linarith
  have hhi : gammaParam * s1Param < 118 / 100 := by
    have h1 := mul_lt_mul_of_pos_left hs1_ub gammaParam_pos
    rw [gammaParam_def] at h1 ⊢; norm_num at h1 ⊢; linarith
  exact ⟨hlo.trans_le hs.1, hs.2.trans_lt hhi⟩

theorem gammaParam_inv_pow_five_lt : gammaParam⁻¹ ^ 5 < 854 / 1000 := by
  have hg : (11711 / 10000 : ℝ) < gammaParam ^ 5 := by
    rw [show gammaParam ^ 5 = gammaParam ^ 4 * gammaParam by ring]
    have h4 := gammaParam_pow_four_bounds.1; rw [gammaParam_def]
    linarith [mul_lt_mul'' h4 (by norm_num : (10321 / 10000 : ℝ) < 1032100001 / 100000000)
      (by norm_num) (by norm_num)]
  calc gammaParam⁻¹ ^ 5 = (gammaParam ^ 5)⁻¹ := inv_pow gammaParam 5
    _ < (11711 / 10000 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hg
    _ < 854 / 1000 := by norm_num

theorem pParam_pow_div_qParam_pow_gt {i j : ℕ} (hi : 1 ≤ i) (hij : 40 * i > 31 * j) :
    (i = 27 → gammaParam ^ 4 < pParam ^ i / qParam ^ j) ∧
    (i = 26 → gammaParam ^ 4 < pParam ^ i / qParam ^ j) ∧
    (gammaParam ≤ pParam ^ i / qParam ^ j) := by
  have hpow : pParam ^ i / qParam ^ j = gammaParam ^ (40 * i - 31 * j) := by
    rw [pParam_def, qParam_def, ← pow_mul, ← pow_mul]
    conv_lhs => rw [show 40 * i = (40 * i - 31 * j) + 31 * j by omega]
    rw [pow_add, mul_div_cancel_right₀ _ (pow_ne_zero _ gammaParam_ne_zero)]
  have hg1 := one_lt_gammaParam
  refine ⟨fun hi27 ↦ ?_, fun hi26 ↦ ?_, ?_⟩
  · subst hi27; rw [hpow]
    exact lt_of_lt_of_le (pow_lt_pow_right₀ hg1 (by norm_num : 4 < 26))
      (pow_le_pow_right₀ hg1.le (by omega : 26 ≤ 40 * 27 - 31 * j))
  · subst hi26; rw [hpow]
    exact lt_of_lt_of_le (pow_lt_pow_right₀ hg1 (by norm_num : 4 < 17))
      (pow_le_pow_right₀ hg1.le (by omega : 17 ≤ 40 * 26 - 31 * j))
  · rw [hpow]; simpa using pow_le_pow_right₀ hg1.le (by omega : 1 ≤ 40 * i - 31 * j)

theorem pParam_pow_div_qParam_pow_lt {i j : ℕ} (hij : 40 * i < 31 * j) :
    (i = 27 → pParam ^ i / qParam ^ j < 854 / 1000) ∧
    (i = 26 → pParam ^ i / qParam ^ j < 854 / 1000) ∧
    (pParam ^ i / qParam ^ j ≤ gammaParam⁻¹) := by
  have hpow : pParam ^ i / qParam ^ j = gammaParam⁻¹ ^ (31 * j - 40 * i) := by
    rw [pParam_def, qParam_def, ← pow_mul, ← pow_mul]
    conv_lhs => rw [show 31 * j = 40 * i + (31 * j - 40 * i) by omega]
    rw [pow_add, div_mul_cancel_left₀ (pow_ne_zero _ gammaParam_ne_zero), inv_pow]
  have hginv_lt1 : gammaParam⁻¹ < 1 := inv_lt_one_of_one_lt₀ one_lt_gammaParam
  have hginv_pos : 0 < gammaParam⁻¹ := inv_pos.mpr gammaParam_pos
  refine ⟨fun hi27 ↦ ?_, fun hi26 ↦ ?_, ?_⟩
  · subst hi27; rw [hpow]
    exact (pow_le_pow_of_le_one hginv_pos.le hginv_lt1.le
      (by omega : 5 ≤ 31 * j - 40 * 27)).trans_lt gammaParam_inv_pow_five_lt
  · subst hi26; rw [hpow]
    exact (pow_le_pow_of_le_one hginv_pos.le hginv_lt1.le
      (by omega : 5 ≤ 31 * j - 40 * 26)).trans_lt gammaParam_inv_pow_five_lt
  · rw [hpow]; simpa using pow_le_pow_of_le_one hginv_pos.le hginv_lt1.le
      (by omega : 1 ≤ 31 * j - 40 * i)

theorem err_q39_bounds {i : ℕ} (hi : i ≤ 27) :
    let e1 := 2 * (qParam - 1) * pParam ^ i / qParam ^ 39
    let e2 := 2 * (qParam - 1) * pParam ^ i / ((qParam - 2) * qParam ^ 39)
    e1 < 57 / 1000 ∧ e2 < 86 / 1000 ∧
      (i ≤ 26 → e1 < 17 / 1000 ∧ e2 < 26 / 1000) ∧
      (i ≤ 25 → e1 < 48 / 10000 ∧ e2 < 72 / 10000) := by
  have hp := pParam_pos; have hq := qParam_pos
  have hp_lo := pParam_bounds.1; have hq_lo := qParam_bounds.1; have hq_hi := qParam_bounds.2
  have hq1_pos : 0 < qParam - 1 := by linarith
  have hq2_pos : 0 < qParam - 2 := by linarith
  have hp27_eq : pParam ^ 27 / qParam ^ 39 = qParam / pParam ^ 4 := by
    have h4 : pParam ^ 4 ≠ 0 := pow_ne_zero 4 pParam_ne_zero
    have h39 : qParam ^ 39 ≠ 0 := pow_ne_zero 39 qParam_ne_zero
    rw [div_eq_div_iff h39 h4]
    calc pParam ^ 27 * pParam ^ 4 = pParam ^ 31 := by ring
      _ = qParam ^ 40 := pParam_pow_31_eq_qParam_pow_40
      _ = qParam * qParam ^ 39 := by ring
  have hbase : 2 * (qParam - 1) * pParam ^ 27 / qParam ^ 39 < 57 / 1000 := by
    rw [show 2 * (qParam - 1) * pParam ^ 27 / qParam ^ 39 =
        2 * (qParam - 1) * qParam / pParam ^ 4 by rw [mul_div_assoc, hp27_eq]; ring]
    have hnum := mul_lt_mul'' (by linarith : 2 * (qParam - 1) < 2 * (266303 / 100000 - 1))
      hq_hi (by positivity) (by positivity)
    have hden : (353892 / 100000 : ℝ) ^ 4 < pParam ^ 4 :=
      pow_lt_pow_left₀ hp_lo (by norm_num) (by norm_num)
    exact (div_lt_div₀ hnum hden.le (by positivity) (by positivity)).trans (by norm_num)
  have hbase2 : 2 * (qParam - 1) * pParam ^ 27 / ((qParam - 2) * qParam ^ 39) < 86 / 1000 := by
    rw [show 2 * (qParam - 1) * pParam ^ 27 / ((qParam - 2) * qParam ^ 39) =
        (2 * (qParam - 1) * pParam ^ 27 / qParam ^ 39) / (qParam - 2) by
      rw [div_div, mul_comm (qParam ^ 39)]]
    exact (div_lt_div₀ hbase (by linarith : (266302 / 100000 - 2 : ℝ) ≤ qParam - 2)
      (by positivity) (by positivity)).trans (by norm_num)
  have hle_i : 2 * (qParam - 1) * pParam ^ i / qParam ^ 39 ≤
      2 * (qParam - 1) * pParam ^ 27 / qParam ^ 39 := by
    have := pow_le_pow_right₀ (by linarith : 1 ≤ pParam) hi; gcongr
  have hle2_i : 2 * (qParam - 1) * pParam ^ i / ((qParam - 2) * qParam ^ 39) ≤
      2 * (qParam - 1) * pParam ^ 27 / ((qParam - 2) * qParam ^ 39) := by
    have := pow_le_pow_right₀ (by linarith : 1 ≤ pParam) hi; gcongr
  refine ⟨hle_i.trans_lt hbase, hle2_i.trans_lt hbase2, fun hi26 ↦ ?_, fun hi25 ↦ ?_⟩
  · have hm1 : 2 * (qParam - 1) * pParam ^ i / qParam ^ 39 ≤
        (2 * (qParam - 1) * pParam ^ 27 / qParam ^ 39) / pParam := by
      have := pow_le_pow_right₀ (by linarith : 1 ≤ pParam) hi26
      rw [show (2 * (qParam - 1) * pParam ^ 27 / qParam ^ 39) / pParam =
          2 * (qParam - 1) * pParam ^ 26 / qParam ^ 39 by
        rw [show pParam ^ 27 = pParam ^ 26 * pParam by ring]; field_simp [pParam_ne_zero]]; gcongr
    have hm2 : 2 * (qParam - 1) * pParam ^ i / ((qParam - 2) * qParam ^ 39) ≤
        (2 * (qParam - 1) * pParam ^ 27 / ((qParam - 2) * qParam ^ 39)) / pParam := by
      have := pow_le_pow_right₀ (by linarith : 1 ≤ pParam) hi26
      rw [show (2 * (qParam - 1) * pParam ^ 27 / ((qParam - 2) * qParam ^ 39)) / pParam =
          2 * (qParam - 1) * pParam ^ 26 / ((qParam - 2) * qParam ^ 39) by
        rw [show pParam ^ 27 = pParam ^ 26 * pParam by ring]; field_simp [pParam_ne_zero]]; gcongr
    exact ⟨(hm1.trans_lt (div_lt_div₀ hbase hp_lo.le (by positivity) (by positivity))).trans
        (by norm_num),
      (hm2.trans_lt (div_lt_div₀ hbase2 hp_lo.le (by positivity) (by positivity))).trans
        (by norm_num)⟩
  · have hm1 : 2 * (qParam - 1) * pParam ^ i / qParam ^ 39 ≤
        (2 * (qParam - 1) * pParam ^ 27 / qParam ^ 39) / pParam ^ 2 := by
      have := pow_le_pow_right₀ (by linarith : 1 ≤ pParam) hi25
      rw [show (2 * (qParam - 1) * pParam ^ 27 / qParam ^ 39) / pParam ^ 2 =
          2 * (qParam - 1) * pParam ^ 25 / qParam ^ 39 by
        rw [show pParam ^ 27 = pParam ^ 25 * pParam ^ 2 by ring]
        field_simp [pParam_ne_zero]]
      gcongr
    have hm2 : 2 * (qParam - 1) * pParam ^ i / ((qParam - 2) * qParam ^ 39) ≤
        (2 * (qParam - 1) * pParam ^ 27 / ((qParam - 2) * qParam ^ 39)) / pParam ^ 2 := by
      have := pow_le_pow_right₀ (by linarith : 1 ≤ pParam) hi25
      rw [show (2 * (qParam - 1) * pParam ^ 27 / ((qParam - 2) * qParam ^ 39)) / pParam ^ 2 =
          2 * (qParam - 1) * pParam ^ 25 / ((qParam - 2) * qParam ^ 39) by
        rw [show pParam ^ 27 = pParam ^ 25 * pParam ^ 2 by ring]
        field_simp [pParam_ne_zero]]
      gcongr
    have hp2_lo : (353892 / 100000 : ℝ) ^ 2 < pParam ^ 2 :=
      pow_lt_pow_left₀ hp_lo (by norm_num) (by norm_num)
    exact ⟨(hm1.trans_lt (div_lt_div₀ hbase hp2_lo.le (by positivity) (by positivity))).trans
        (by norm_num),
      (hm2.trans_lt (div_lt_div₀ hbase2 hp2_lo.le (by positivity) (by positivity))).trans
        (by norm_num)⟩

theorem cond_main_ratio_bounds {s : ℝ} (hs : s ∈ Set.Icc s1Param s2Param) :
    (pParam - 2) * (qParam - 1) / ((pParam - 1) * sStar s) < 10205 / 10000 ∧
      9799 / 10000 < (qParam - 1) / ((pParam - 1) * (qParam - 2) * sStar s) := by
  obtain ⟨hd1, _, _, hd2⟩ := deltaParam_bounds; obtain ⟨hss1, hss2⟩ := sStar_mem_Icc_delta hs
  have hpl := pParam_bounds.1; have hpu := pParam_bounds.2
  have hql := qParam_bounds.1; have hqu := qParam_bounds.2
  have hs_lo : (9878 / 10000 : ℝ) < sStar s := hd1.trans_le hss1
  have hs_hi : sStar s < 10081 / 10000 := hss2.trans_lt hd2
  refine ⟨?_, ?_⟩
  · have hnum := mul_lt_mul'' (by linarith : pParam - 2 < 353893 / 100000 - 2)
      (by linarith : qParam - 1 < 266303 / 100000 - 1) (by linarith) (by linarith)
    have hden := mul_lt_mul'' (by linarith : 353892 / 100000 - 1 < pParam - 1) hs_lo
      (by norm_num) (by norm_num)
    exact (div_lt_div₀ hnum hden.le (by positivity) (by positivity)).trans (by norm_num)
  · have hp1 : 0 < pParam - 1 := by linarith
    have hq2 : 0 < qParam - 2 := by linarith
    have hq1 : 0 < qParam - 1 := by linarith
    have hss_pos : 0 < sStar s := by linarith
    have h12 : (pParam - 1) * (qParam - 2) <
        (353893 / 100000 - 1 : ℝ) * (266303 / 100000 - 2) :=
      mul_lt_mul'' (by linarith) (by linarith) (by positivity) (by positivity)
    have hden : (pParam - 1) * (qParam - 2) * sStar s <
        (353893 / 100000 - 1 : ℝ) * (266303 / 100000 - 2) * (10081 / 10000) :=
      mul_lt_mul'' h12 hs_hi (by positivity) (by positivity)
    have hnum : (266302 / 100000 - 1 : ℝ) < qParam - 1 := by linarith
    exact lt_trans (by norm_num) (div_lt_div₀ hnum hden.le (by positivity) (by positivity))

end Papers.arxiv_1306_5879
