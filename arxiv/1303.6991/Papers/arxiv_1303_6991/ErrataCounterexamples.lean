module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monica Patriche, "On the maximal reduction
   of games", arXiv:1303.6991 (v1), https://arxiv.org/abs/1303.6991v1. Original paper copyright (c)
   2013 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1303_6991.PureReductions
public import Papers.arxiv_1303_6991.MixedReductions

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Genuine-Carrier Counterexamples to Source Statements

This module provides compiling disproofs on genuine topological, measurable, and Borel metric
strategy spaces satisfying every standing and local assumption of Monica Patriche, *On the maximal
reduction of games* (`arXiv:1303.6991v1`, `2013-03-27`), for the substantive statement
discrepancies recorded in `README.md#formalization-notes`.

## Main declarations

- `ce1G`, `ce1Payoff`, `erratum_cor2_lemma4_cor3_counterexample`: compact Hausdorff game on
  `[0, 2] × {0, 1}` with own-transfer upper continuous payoffs and Property $\mathcal{M}$
  refuting Corollary 2 (557), Lemma 4 (598), and Corollary 3 (630).
- `ce2G`, `ce2Payoff`, `erratum_thm3b_cor4_thm4b_thm11_counterexample`: compact Borel metric
  game on `[0, 1] × [0, 1]` with separately continuous payoffs (satisfying Property $K$, Property
  $\mathcal{M}$, own-upper-pseudocontinuity, $\Delta(G) \hookrightarrow \Delta(H)$, and deleted
  extrema) whose unique maximal pure/mixed reduction is non-compact `((0, 1], [0, 1])`, refuting
  Theorem 3(b) (736), Corollary 4 (800), Theorem 4(b) (814), and Theorem 11 separate-USC
  compactness (1201).
- `ce3G`, `ce3Payoff`, `ce3Half23`, `erratum_lemma6_counterexample`: $4 \times 2$ finite game over
  `ℝ` refuting Lemma 6 (922).
- `coordG`, `coordPayoff`, `coordH0`, `coordH1`, `erratum_thm8_i_counterexample`,
  `erratum_thm11_nextStage_nonunique`: $2 \times 2$ coordination game over `ℝ` refuting
  Theorem 8(i) (1026) and Theorem 11 uniqueness under next-stage iteration $A_t \mapsto A_{t+1}$
  (1201).

## Source correspondence

Anchored to `main.tex` (`arXiv:1303.6991v1`, `2013-03-27`):

- Corollary 2 (557–562), Lemma 4 (598–605), Corollary 3 (630–636):
  `erratum_cor2_lemma4_cor3_counterexample`.
- Theorem 3(b) (736–740), Corollary 4 (800–802), Theorem 4(b) (814–818), Theorem 11 (1201–1210):
  `erratum_thm3b_cor4_thm4b_thm11_counterexample`.
- Lemma 6 (922–927): `erratum_lemma6_counterexample`.
- Theorem 8(i) (1026): `erratum_thm8_i_counterexample`.
- Theorem 11 (1201–1210, $A_t \mapsto A_{t+1}$): `erratum_thm11_nextStage_nonunique`.

## Formalization Notes

All five items above are formal disproofs of the respective unpatched statements in
`arXiv:1303.6991v1` (`2013-03-27`).
-/

@[expose] public section

namespace Papers.arxiv_1303_6991

open GameTheory MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

/-! ### 1. Corollary 2, Lemma 4, and Corollary 3 counterexample (`[0, 2] × {0, 1}`) -/

section Counterexample1

/-- Strategy spaces `[0, 2] × {0, 1}` for the compact transfer-upper-continuous maximal-dominator
counterexample. -/
def ce1G (i : Fin 2) : Set ℝ :=
  if i = 0 then Set.Icc (0 : ℝ) 2 else ({0, 1} : Set ℝ)

/-- Payoff profile on `[0, 2] × {0, 1}`: player `0` receives `x` on `[0, 1)` against both
actions of player `1`, jumps to `10` at `x = 2` against `s₁ = 0`, and jumps to `10` at `x = 1`
against `s₁ = 1`; player `1` receives `0`. -/
noncomputable def ce1Payoff (i : Fin 2) (s : Fin 2 → ℝ) : ℝ :=
  if i = 0 then
    if s 1 = 0 then
      if s 0 < 1 then s 0 else if s 0 < 2 then 0 else 10
    else
      if s 0 < 1 then s 0 else if s 0 = 1 then 10 else 0
  else 0
/-- Definitional equality for `ce1Payoff`. -/
theorem ce1Payoff_def (i : Fin 2) (s : Fin 2 → ℝ) : ce1Payoff i s =
    (if i = 0 then if s 1 = 0 then if s 0 < 1 then s 0 else if s 0 < 2 then 0 else 10
      else if s 0 < 1 then s 0 else if s 0 = 1 then 10 else 0 else 0) := rfl

private lemma ce1Payoff_zero_at_zero {s : Fin 2 → ℝ} (hs1 : s 1 = 0) (x : ℝ) :
    ce1Payoff 0 (Function.update s 0 x) =
      if x < 1 then x else if x < 2 then 0 else 10 := by
  simp [ce1Payoff, hs1]

private lemma ce1Payoff_zero_at_ne {s : Fin 2 → ℝ} (hs1 : s 1 ≠ 0) (x : ℝ) :
    ce1Payoff 0 (Function.update s 0 x) =
      if x < 1 then x else if x = 1 then 10 else 0 := by
  simp [ce1Payoff, hs1]

private lemma ce1_isOwnTransferUpperContinuous :
    IsOwnTransferUpperContinuous ce1G ce1Payoff := by
  intro i s _
  rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) i with rfl | rfl
  · by_cases hs1 : s 1 = 0
    · simp_rw [ce1Payoff_zero_at_zero hs1]
      intro x hx y hy hlt
      have hy_lt2 : y < 2 := by
        refine lt_of_le_of_ne hy.2 ?_
        rintro rfl
        have hxle : (if x < 1 then x else if x < 2 then 0 else (10 : ℝ)) ≤ 10 := by
          split_ifs <;> linarith [hx.2]
        norm_num at hlt; linarith
      refine ⟨2, ⟨by norm_num, le_rfl⟩, ?_⟩
      filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hy_lt2)] with z hz
      have h2 : (if (2 : ℝ) < 1 then (2 : ℝ) else if (2 : ℝ) < 2 then 0 else 10) = 10 := by
        norm_num
      change (if z < 1 then z else if z < 2 then (0 : ℝ) else 10) <
        if (2 : ℝ) < 1 then 2 else if (2 : ℝ) < 2 then 0 else 10
      rw [h2]
      have hz2 : z < 2 := hz
      split_ifs <;> linarith
    · simp_rw [ce1Payoff_zero_at_ne hs1]
      intro x hx y hy hlt
      have hy_ne1 : y ≠ 1 := by
        rintro rfl
        have hxle : (if x < 1 then x else if x = 1 then (10 : ℝ) else 0) ≤ 10 := by
          split_ifs <;> linarith [hx.2]
        norm_num at hlt; linarith
      refine ⟨1, ⟨zero_le_one, by norm_num⟩, ?_⟩
      filter_upwards [nhdsWithin_le_nhds
        (isClosed_singleton.isOpen_compl.mem_nhds hy_ne1)] with z (hz : z ≠ 1)
      have h1 : (if (1 : ℝ) < 1 then (1 : ℝ) else if (1 : ℝ) = 1 then 10 else 0) = 10 := by
        norm_num
      change (if z < 1 then z else if z = 1 then (10 : ℝ) else 0) <
        if (1 : ℝ) < 1 then 1 else if (1 : ℝ) = 1 then 10 else 0
      rw [h1, ite_eq_right hz]
      split_ifs <;> linarith
  · have hconst : (fun z ↦ ce1Payoff 1 (Function.update s 1 z)) = fun _ ↦ (0 : ℝ) := by
      ext z; simp [ce1Payoff]
    rw [hconst]; exact isTransferUpperContinuousOn_const

/-- `(ce1G, ce1Payoff)` is a nonempty, compact Hausdorff game satisfying own-transfer upper
continuity (hence own-transfer weak upper continuity) and Property $\mathcal{M}$ on every section,
`ce1G →* ce1G` and `(1/2) ≻_G 0` hold, yet there is no undominated dominator `zStar ∈ ce1G 0` of
`0`. -/
theorem erratum_cor2_lemma4_cor3_counterexample :
    (∀ i, (ce1G i).Nonempty) ∧
    (∀ i, IsCompact (ce1G i)) ∧
    IsOwnTransferUpperContinuous ce1G ce1Payoff ∧
    IsOwnTransferWeaklyUpperContinuous ce1G ce1Payoff ∧
    (∀ i, ∀ s : Fin 2 → ℝ, (∀ j, j ≠ i → s j ∈ ce1G j) →
      HasPropertyM (fun z ↦ ce1Payoff i (Function.update s i z)) (ce1G i)) ∧
    IsIteratedPureReduction ce1Payoff ce1G ce1G ∧
    (1 / 2 : ℝ) ∈ ce1G 0 ∧ (0 : ℝ) ∈ ce1G 0 ∧
    StrictDominatesRel ce1G ce1Payoff 0 (1 / 2) 0 ∧
    ¬ ∃ zStar ∈ ce1G 0, (∀ z ∈ ce1G 0, ¬ StrictDominatesRel ce1G ce1Payoff 0 z zStar) ∧
      StrictDominatesRel ce1G ce1Payoff 0 zStar 0 := by
  have hne : ∀ i, (ce1G i).Nonempty := fun i ↦ by
    rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) i with rfl | rfl
    · exact ⟨0, le_rfl, by norm_num⟩
    · exact ⟨0, Or.inl rfl⟩
  have hcomp : ∀ i, IsCompact (ce1G i) := fun i ↦ by
    rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) i with rfl | rfl
    · exact isCompact_Icc
    · rw [show ce1G 1 = ({0, 1} : Set ℝ) from ite_eq_right one_ne_zero]
      exact (Set.toFinite _).isCompact
  have htuc := ce1_isOwnTransferUpperContinuous
  have hdom0 : StrictDominatesRel ce1G ce1Payoff 0 (1 / 2) 0 := by
    refine ⟨fun j _ ↦ hne j, fun s hs ↦ ?_⟩
    have hs1 : s 1 = 0 ∨ s 1 = 1 := hs 1 (by decide)
    rcases hs1 with h0 | h1
    · rw [ce1Payoff_zero_at_zero h0, ce1Payoff_zero_at_zero h0]; norm_num
    · rw [ce1Payoff_zero_at_ne (by rw [h1]; exact one_ne_zero),
        ce1Payoff_zero_at_ne (by rw [h1]; exact one_ne_zero)]; norm_num
  refine ⟨hne, hcomp, htuc, htuc.isOwnTransferWeaklyUpperContinuous,
    fun _ _ _ ↦ hasPropertyM_of_linearOrder _ _, IsIteratedPureReduction.refl _ _,
    ⟨by norm_num, by norm_num⟩, ⟨le_rfl, by norm_num⟩, hdom0, ?_⟩
  rintro ⟨zStar, hzStarG, hmax, hdomStar⟩
  have hz0 : ce1Payoff 0 (Function.update (fun _ : Fin 2 ↦ (0 : ℝ)) 0 0) <
      ce1Payoff 0 (Function.update (fun _ : Fin 2 ↦ (0 : ℝ)) 0 zStar) :=
    hdomStar.lt_of_mem (s := fun _ ↦ 0) fun j hj ↦ by
      rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) j with rfl | rfl
      · exact (hj rfl).elim
      · exact Or.inl rfl
  have hz1 : ce1Payoff 0 (Function.update (fun _ : Fin 2 ↦ (1 : ℝ)) 0 0) <
      ce1Payoff 0 (Function.update (fun _ : Fin 2 ↦ (1 : ℝ)) 0 zStar) :=
    hdomStar.lt_of_mem (s := fun _ ↦ 1) fun j hj ↦ by
      rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) j with rfl | rfl
      · exact (hj rfl).elim
      · exact Or.inr rfl
  rw [ce1Payoff_zero_at_zero rfl, ce1Payoff_zero_at_zero rfl] at hz0
  rw [ce1Payoff_zero_at_ne one_ne_zero, ce1Payoff_zero_at_ne one_ne_zero] at hz1
  have hzStar_lt1 : zStar < 1 := by
    by_contra hge; rw [not_lt] at hge
    by_cases heq1 : zStar = 1
    · subst heq1; norm_num at hz0
    · by_cases hlt2 : zStar < 2
      · rw [ite_eq_right (not_lt.mpr hge), ite_eq_left hlt2] at hz0; norm_num at hz0
      · have heq2 : zStar = 2 := le_antisymm hzStarG.2 (not_lt.mp hlt2)
        subst heq2; norm_num at hz1
  let w : ℝ := (zStar + 1) / 2
  have hwG : w ∈ ce1G 0 := by dsimp only [w]; exact ⟨by linarith [hzStarG.1], by linarith⟩
  have hw_lt1 : w < 1 := by dsimp only [w]; linarith
  refine hmax w hwG ⟨fun j _ ↦ hne j, fun s hs ↦ ?_⟩
  have hs1 : s 1 = 0 ∨ s 1 = 1 := hs 1 (by decide)
  rcases hs1 with h0 | h1
  · rw [ce1Payoff_zero_at_zero h0, ce1Payoff_zero_at_zero h0,
      ite_eq_left hzStar_lt1, ite_eq_left hw_lt1]
    dsimp only [w]; linarith
  · rw [ce1Payoff_zero_at_ne (by rw [h1]; exact one_ne_zero),
      ce1Payoff_zero_at_ne (by rw [h1]; exact one_ne_zero),
      ite_eq_left hzStar_lt1, ite_eq_left hw_lt1]
    dsimp only [w]; linarith

end Counterexample1

/-! ### 2. Theorems 3(b) / 4(b), Corollary 4, and Theorem 11 counterexample (`[0, 1]^2`) -/

section Counterexample2

/-- Strategy spaces `[0, 1] × [0, 1]` for the separately continuous non-compact reduction
counterexample. -/
def ce2G (_i : Fin 2) : Set ℝ := Set.Icc (0 : ℝ) 1

/-- Separately continuous payoff profile on `[0, 1]^2`: player `0` receives `0` at `x = 0` and
`x / 4 + max 0 (1 - |x - y| / x)` for `x ≠ 0`; player `1` receives `0`. -/
noncomputable def ce2Payoff (i : Fin 2) (s : Fin 2 → ℝ) : ℝ :=
  if i = 0 then
    if s 0 = 0 then 0 else s 0 / 4 + max 0 (1 - |s 0 - s 1| / s 0)
  else 0
/-- Definitional equality for `ce2Payoff`. -/
theorem ce2Payoff_def (i : Fin 2) (s : Fin 2 → ℝ) : ce2Payoff i s =
    (if i = 0 then if s 0 = 0 then 0 else s 0 / 4 + max 0 (1 - |s 0 - s 1| / s 0) else 0) := rfl

private lemma ce2Payoff_zero_at {s : Fin 2 → ℝ} (hs0 : s 0 = 0) : ce2Payoff 0 s = 0 := by
  simp [ce2Payoff, hs0]

private lemma ce2Payoff_pos_at {s : Fin 2 → ℝ} (hs0 : s 0 ≠ 0) :
    ce2Payoff 0 s = s 0 / 4 + max 0 (1 - |s 0 - s 1| / s 0) := by
  simp [ce2Payoff, hs0]

private lemma ce2Payoff_zero_lt_one (s : Fin 2 → ℝ) :
    ce2Payoff 0 (Function.update s 0 0) < ce2Payoff 0 (Function.update s 0 1) := by
  rw [ce2Payoff_zero_at (s := Function.update s 0 0) (by rw [Function.update_self]),
    ce2Payoff_pos_at (s := Function.update s 0 1) (by rw [Function.update_self]; exact one_ne_zero)]
  simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), div_one]
  linarith [le_max_left (0 : ℝ) (1 - |1 - s 1|)]

private lemma ce2Payoff_le_peak {z y : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Ioc (0 : ℝ) 1) (s : Fin 2 → ℝ) (hs1 : s 1 = y) :
    ce2Payoff 0 (Function.update s 0 z) ≤ ce2Payoff 0 (Function.update s 0 y) := by
  rw [ce2Payoff_pos_at (s := Function.update s 0 y)
    (by rw [Function.update_self]; exact hy.1.ne')]
  simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), hs1,
    sub_self, abs_zero, zero_div, sub_zero, max_eq_right zero_le_one]
  by_cases hz0 : z = 0
  · rw [ce2Payoff_zero_at (s := Function.update s 0 z) (by rw [Function.update_self]; exact hz0)]
    linarith [hy.1]
  · rw [ce2Payoff_pos_at (s := Function.update s 0 z) (by rw [Function.update_self]; exact hz0)]
    simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), hs1]
    have hz_pos : 0 < z := lt_of_le_of_ne hz.1 (Ne.symm hz0)
    by_cases hzy : z ≤ y
    · have hmax : max 0 (1 - |z - y| / z) ≤ 1 :=
        max_le zero_le_one (sub_le_self 1 (div_nonneg (abs_nonneg _) hz_pos.le))
      linarith
    · have hyz : y < z := not_le.mp hzy
      have hratio : 1 - |z - y| / z = y / z := by
        rw [abs_of_pos (sub_pos.mpr hyz)]; field_simp; ring
      rw [hratio, max_eq_right (div_nonneg hy.1.le hz_pos.le)]
      have hdiff : (y / 4 + 1) - (z / 4 + y / z) = (z - y) * (4 - z) / (4 * z) := by
        field_simp; ring
      have hpos : 0 ≤ (y / 4 + 1) - (z / 4 + y / z) := by
        rw [hdiff]; exact div_nonneg (mul_nonneg (sub_nonneg.mpr hyz.le) (by linarith [hz.2]))
          (by positivity)
      linarith

private lemma ce2Payoff_continuousOn_own (y : ℝ) :
    ContinuousOn (fun z ↦ ce2Payoff 0 (Function.update (fun _ : Fin 2 ↦ y) 0 z))
      (Set.Icc (0 : ℝ) 1) := by
  intro x hx
  by_cases hx0 : x = 0
  · subst hx0
    have hev : (fun z ↦ ce2Payoff 0 (Function.update (fun _ : Fin 2 ↦ y) 0 z)) =ᶠ[𝓝[Set.Icc 0 1] 0]
        fun z ↦ z / 4 := by
      by_cases hy0 : y ≤ 0
      · filter_upwards [self_mem_nhdsWithin] with z (hz : z ∈ Set.Icc (0 : ℝ) 1)
        by_cases hz0 : z = 0
        · simp [hz0, ce2Payoff]
        · have hz_pos : 0 < z := lt_of_le_of_ne hz.1 (Ne.symm hz0)
          have h1 : 1 - |z - y| / z ≤ 0 := by
            rw [abs_of_nonneg (by linarith), sub_nonpos, le_div_iff₀ hz_pos]; linarith
          simp [ce2Payoff, hz0, max_eq_left h1]
      · have hy_pos : 0 < y := not_le.mp hy0
        filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (half_pos hy_pos)),
          self_mem_nhdsWithin] with z (hz_lt : z < y / 2) (hz : z ∈ Set.Icc (0 : ℝ) 1)
        by_cases hz0 : z = 0
        · simp [hz0, ce2Payoff]
        · have hz_pos : 0 < z := lt_of_le_of_ne hz.1 (Ne.symm hz0)
          have h1 : 1 - |z - y| / z ≤ 0 := by
            rw [abs_of_neg (by linarith), neg_sub, sub_nonpos, le_div_iff₀ hz_pos]; linarith
          simp [ce2Payoff, hz0, max_eq_left h1]
    exact (continuous_id.div_const 4).continuousWithinAt.congr_of_eventuallyEq hev
      (by simp [ce2Payoff])
  · have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    have hcont : ContinuousWithinAt
        (fun z ↦ z / 4 + max 0 (1 - |z - y| / z)) (Set.Icc (0 : ℝ) 1) x := by
      refine ContinuousAt.continuousWithinAt ?_
      exact (continuousAt_id.div_const 4).add (continuousAt_const.max
        (continuousAt_const.sub (((continuousAt_id.sub continuousAt_const).abs).div
          continuousAt_id hx0)))
    refine hcont.congr_of_eventuallyEq ?_ (ce2Payoff_pos_at (by simp [hx0]))
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hx_pos)] with z (hz : 0 < z)
    exact ce2Payoff_pos_at (by simp [hz.ne'])

private lemma ce2Payoff_continuousOn_opp (x : ℝ) :
    ContinuousOn (fun y ↦ ce2Payoff 0 (Function.update (fun _ : Fin 2 ↦ x) 1 y))
      (Set.Icc (0 : ℝ) 1) := by
  by_cases hx0 : x = 0
  · have hconst : (fun y ↦ ce2Payoff 0 (Function.update (fun _ : Fin 2 ↦ x) 1 y)) =
        fun _ ↦ 0 := by ext y; simp [ce2Payoff, hx0]
    rw [hconst]; exact continuousOn_const
  · have heq : (fun y ↦ ce2Payoff 0 (Function.update (fun _ : Fin 2 ↦ x) 1 y)) =
        fun y ↦ x / 4 + max 0 (1 - |x - y| / x) := by ext y; simp [ce2Payoff, hx0]
    rw [heq]; exact (continuous_const.add (continuous_const.max (continuous_const.sub
      (((continuous_const.sub continuous_id).abs).div_const x)))).continuousOn

private lemma ce2Payoff_mixed_reduction_bounds {H : Fin 2 → Set ℝ}
    (hred : IsMixedPureToAmbReduction ce2Payoff ce2G H) :
    H 1 = ce2G 1 ∧ Set.Ioc (0 : ℝ) 1 ⊆ H 0 := by
  have hH1 : H 1 = ce2G 1 := Set.Subset.antisymm (hred.subset 1) fun y hyG ↦ by_contra fun hny ↦ by
    obtain ⟨μ, _, hdom⟩ := hred.2 1 y hyG hny
    obtain ⟨s₀, hs₀⟩ : ∃ s : Fin 2 → ℝ, ∀ j, j ≠ 1 → s j ∈ H j := by
      have hne0 := hdom.nonempty_opp (by decide : (0 : Fin 2) ≠ 1)
      exact ⟨fun _ ↦ hne0.some, fun j hj ↦ by
        rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) j with rfl | rfl
        · exact hne0.some_mem
        · exact (hj rfl).elim⟩
    have hlt := hdom.lt_of_mem hs₀
    have hint0 : mixedPayoffAgainst ce2Payoff 1 μ s₀ = 0 := by
      rw [mixedPayoffAgainst_apply]; simp [ce2Payoff]
    rw [hint0] at hlt; simp [ce2Payoff] at hlt
  refine ⟨hH1, fun x hxIoc ↦ by_contra fun hnx ↦ ?_⟩
  obtain ⟨μ, hμG, hdom⟩ := hred.2 0 x ⟨hxIoc.1.le, hxIoc.2⟩ hnx
  have hlt := hdom.lt_of_mem (s := fun _ ↦ x) fun j hj ↦ by
    rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) j with rfl | rfl
    · exact (hj rfl).elim
    · rw [hH1]; exact ⟨hxIoc.1.le, hxIoc.2⟩
  let f : ℝ → ℝ := fun z ↦ ce2Payoff 0 (Function.update (fun _ : Fin 2 ↦ x) 0 z)
  have hf_cont : ContinuousOn f (ce2G 0) := ce2Payoff_continuousOn_own x
  have hf_int : Integrable f (μ : Measure ℝ) := by
    rw [← Measure.restrict_eq_self_of_ae_mem (s := ce2G 0)
      (mem_ae_iff.mpr (ProbabilityMeasure.mem_supportedOn_iff.mp hμG))]
    exact hf_cont.integrableOn_compact isCompact_Icc
  have hae : ∀ᵐ z ∂(μ : Measure ℝ), f z ≤ f x := by
    filter_upwards [mem_ae_iff.mpr (ProbabilityMeasure.mem_supportedOn_iff.mp hμG)] with z hz
    exact ce2Payoff_le_peak hz hxIoc (fun _ ↦ x) rfl
  have hle : mixedPayoffAgainst ce2Payoff 0 μ (fun _ ↦ x) ≤ f x := by
    rw [mixedPayoffAgainst_apply]
    exact (integral_mono_ae hf_int (integrable_const _) hae).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  exact hlt.not_ge hle

/-- `(ce2G, ce2Payoff)` is a nonempty compact Borel metric game whose payoffs are continuous in
each argument separately (satisfying own-upper-semicontinuity, own-upper-pseudocontinuity,
own-transfer upper continuity, Property $K$ for every reduction, Property $\mathcal{M}$,
$\Delta(G) \hookrightarrow \Delta(H)$, and deleted extrema for every `G ↦ H`), yet every maximal
pure or mixed reduction equals `((0, 1], [0, 1])`, which is not compact. -/
theorem erratum_thm3b_cor4_thm4b_thm11_counterexample :
    (∀ i, (ce2G i).Nonempty) ∧
    (∀ i, IsCompact (ce2G i)) ∧
    (∀ i s, ContinuousOn (fun z ↦ ce2Payoff i (Function.update s i z)) (ce2G i)) ∧
    (∀ i s, ContinuousOn (fun y ↦ ce2Payoff i (Function.update s (1 - i) y)) (ce2G (1 - i))) ∧
    IsOwnUpperSemicontinuous ce2G ce2Payoff ∧
    IsOwnUpperPseudocontinuous ce2G ce2Payoff ∧
    IsOwnTransferUpperContinuous ce2G ce2Payoff ∧
    (∀ H, IsPureReduction ce2Payoff ce2G H → HasPropertyK ce2G H ce2Payoff) ∧
    (∀ i s, HasPropertyM (fun z ↦ ce2Payoff i (Function.update s i z)) (ce2G i)) ∧
    (∀ H, IsMixedPureToAmbReduction ce2Payoff ce2G H →
      IsMixedAmbToAmbReduction ce2Payoff ce2G H) ∧
    (∀ H, IsMixedPureToAmbReduction ce2Payoff ce2G H → ∀ i, (ce2G i \ H i).Nonempty →
      ∃ xStar ∈ ce2G i \ H i, ∀ z ∈ ce2G i \ H i, WeaklyDominatesRel H ce2Payoff i xStar z) ∧
    (∀ M, IsMaximalPureReduction ce2Payoff ce2G M → ¬ IsCompact (M 0)) ∧
    (∀ M, IsMixedPureIteratedReduction ce2Payoff ce2G M →
      (∀ H', IsMixedPureToAmbReduction ce2Payoff M H' → H' = M) → ¬ IsCompact (M 0)) := by
  have hne : ∀ i, (ce2G i).Nonempty := fun _ ↦ ⟨0, le_rfl, zero_le_one⟩
  have hcomp : ∀ i, IsCompact (ce2G i) := fun _ ↦ isCompact_Icc
  have hcont_own : ∀ i s, ContinuousOn
      (fun z ↦ ce2Payoff i (Function.update s i z)) (ce2G i) := fun i s ↦ by
    rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) i with rfl | rfl
    · have heq : (fun z ↦ ce2Payoff 0 (Function.update s 0 z)) =
          fun z ↦ ce2Payoff 0 (Function.update (fun _ ↦ s 1) 0 z) := by
        ext z; congr 1; ext j; fin_cases j <;> simp
      rw [heq]; exact ce2Payoff_continuousOn_own (s 1)
    · have heq : (fun z ↦ ce2Payoff 1 (Function.update s 1 z)) = fun _ ↦ 0 := by
        ext z; simp [ce2Payoff]
      rw [heq]; exact continuousOn_const
  have hcont_opp : ∀ i s, ContinuousOn
      (fun y ↦ ce2Payoff i (Function.update s (1 - i) y)) (ce2G (1 - i)) := fun i s ↦ by
    rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) i with rfl | rfl
    · have heq : (fun y ↦ ce2Payoff 0 (Function.update s (1 - 0) y)) =
          fun y ↦ ce2Payoff 0 (Function.update (fun _ ↦ s 0) 1 y) := by
        ext y; congr 1; ext j; fin_cases j <;> simp
      rw [heq]; exact ce2Payoff_continuousOn_opp (s 0)
    · have heq : (fun y ↦ ce2Payoff 1 (Function.update s (1 - 1) y)) = fun _ ↦ 0 := by
        ext y; simp [ce2Payoff]
      rw [heq]; exact continuousOn_const
  have husc : IsOwnUpperSemicontinuous ce2G ce2Payoff :=
    fun i s _ ↦ (hcont_own i s).upperSemicontinuousOn
  have hupc : IsOwnUpperPseudocontinuous ce2G ce2Payoff := husc.isOwnUpperPseudocontinuous
  have htuc : IsOwnTransferUpperContinuous ce2G ce2Payoff := hupc.isOwnTransferUpperContinuous
  have hK : ∀ H, IsPureReduction ce2Payoff ce2G H → HasPropertyK ce2G H ce2Payoff :=
    fun _ hred ↦ hupc.hasPropertyK hcomp hred.subset
  have hAmb : ∀ H, IsMixedPureToAmbReduction ce2Payoff ce2G H →
      IsMixedAmbToAmbReduction ce2Payoff ce2G H := fun H hred ↦ by
    obtain ⟨hH1, hIoc⟩ := ce2Payoff_mixed_reduction_bounds hred
    refine ⟨hred.subset, fun i m hmG hmH ↦ ?_⟩
    rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) i with rfl | rfl
    · have hxMax : ∀ z ∈ ce2G 0 \ H 0, WeaklyDominatesRel H ce2Payoff 0 0 z := fun z hz ↦ by
        obtain rfl : z = 0 :=
          by_contra fun hnz ↦ hz.2 (hIoc ⟨lt_of_le_of_ne hz.1.1 (Ne.symm hnz), hz.1.2⟩)
        exact WeaklyDominatesRel.refl
      have hH0_meas : MeasurableSet (H 0) := by
        by_cases h0 : (0 : ℝ) ∈ H 0
        · rw [show H 0 = Set.Icc 0 1 from Set.Subset.antisymm (hred.subset 0) fun z hz ↦ by
            by_cases hz0 : z = 0 <;>
              [exact hz0 ▸ h0; exact hIoc ⟨lt_of_le_of_ne hz.1 (Ne.symm hz0), hz.2⟩]]
          exact measurableSet_Icc
        · rw [show H 0 = Set.Ioc 0 1 from Set.Subset.antisymm (fun z hz ↦
            ⟨lt_of_le_of_ne (hred.subset 0 hz).1 fun h ↦ h0 (h ▸ hz), (hred.subset 0 hz).2⟩) hIoc]
          exact measurableSet_Ioc
      have h0_nmem : (0 : ℝ) ∉ H 0 := fun h0 ↦ hmH <| by
        have heq : H 0 = ce2G 0 := Set.Subset.antisymm (hred.subset 0) fun z hz ↦ by
          by_cases hz0 : z = 0 <;>
            [exact hz0 ▸ h0; exact hIoc ⟨lt_of_le_of_ne hz.1 (Ne.symm hz0), hz.2⟩]
        simpa only [heq] using hmG
      obtain ⟨μStar, hμStarG, hdomStar⟩ := hred.2 0 0 ⟨le_rfl, zero_le_one⟩ h0_nmem
      refine exists_mixedStrictDominatesOpp_of_maxWitness (S := ce2G) (hred.subset 0) hH0_meas
        hxMax hμStarG hdomStar hmG hmH fun s _ ↦ ?_
      have hint_sub : ∀ ν ∈ ProbabilityMeasure.SupportedOn (ce2G 0),
          Integrable (fun z ↦ ce2Payoff 0 (Function.update s 0 z)) (ν : Measure ℝ) :=
        fun ν hν ↦ by
          rw [← Measure.restrict_eq_self_of_ae_mem (s := ce2G 0)
            (mem_ae_iff.mpr (ProbabilityMeasure.mem_supportedOn_iff.mp hν))]
          exact (hcont_own 0 s).integrableOn_compact isCompact_Icc
      exact ⟨hint_sub m hmG, hint_sub μStar hμStarG⟩
    · exact absurd (hH1 ▸ hmG : m ∈ ProbabilityMeasure.SupportedOn (H 1)) hmH
  have hDel : ∀ H, IsMixedPureToAmbReduction ce2Payoff ce2G H → ∀ i, (ce2G i \ H i).Nonempty →
      ∃ xStar ∈ ce2G i \ H i, ∀ z ∈ ce2G i \ H i, WeaklyDominatesRel H ce2Payoff i xStar z := by
    intro H hred i ⟨w, hw⟩
    obtain ⟨hH1, hIoc⟩ := ce2Payoff_mixed_reduction_bounds hred
    rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) i with rfl | rfl
    · have hw0 : w = 0 := by_contra fun hnw ↦ hw.2 (hIoc ⟨lt_of_le_of_ne hw.1.1 (Ne.symm hnw),
        hw.1.2⟩)
      refine ⟨0, hw0 ▸ hw, fun z hz ↦ ?_⟩
      have hz0 : z = 0 := by_contra fun hnz ↦ hz.2 (hIoc ⟨lt_of_le_of_ne hz.1.1 (Ne.symm hnz),
        hz.1.2⟩)
      rw [hz0]; exact WeaklyDominatesRel.refl
    · exact (hw.2 (hH1 ▸ hw.1)).elim
  have hnoncomp_mixed : ∀ M, IsMixedPureIteratedReduction ce2Payoff ce2G M →
      (∀ H', IsMixedPureToAmbReduction ce2Payoff M H' → H' = M) → ¬ IsCompact (M 0) := by
    intro M hiter hmax hMcomp
    have hiter_sub := hiter.subset
    obtain ⟨A, hA0, hAstep, hAi⟩ := hiter
    have hbounds : ∀ t, A t 1 = ce2G 1 ∧ Set.Ioc (0 : ℝ) 1 ⊆ A t 0 := fun t ↦ by
      induction t with
      | zero => rw [hA0]; exact ⟨rfl, fun _ h ↦ ⟨h.1.le, h.2⟩⟩
      | succ t ih =>
        have hstep := hAstep t
        have h1 : A (t + 1) 1 = A t 1 := Set.Subset.antisymm (hstep.subset 1) fun y hy ↦ by
          by_contra hny; obtain ⟨μ, _, hdom⟩ := hstep.2 1 y hy hny
          have hne0 := hdom.nonempty_opp (by decide : (0 : Fin 2) ≠ 1)
          have hlt := hdom.lt_of_mem (s := fun _ ↦ hne0.some) fun j hj ↦ by
            fin_cases j <;> [exact hne0.some_mem; exact (hj rfl).elim]
          have hint0 : mixedPayoffAgainst ce2Payoff 1 μ (fun _ ↦ hne0.some) = 0 := by
            rw [mixedPayoffAgainst_apply]; simp [ce2Payoff]
          rw [hint0] at hlt; simp [ce2Payoff] at hlt
        refine ⟨h1.trans ih.1, fun x hxIoc ↦ by_contra fun hnx ↦ ?_⟩
        obtain ⟨μ, hμAt, hdom⟩ := hstep.2 0 x (ih.2 hxIoc) hnx
        have hμG := ProbabilityMeasure.supportedOn_mono
          (iterated_stage_subset (fun _ _ h ↦ h.subset) hA0 hAstep t 0) hμAt
        have hlt := hdom.lt_of_mem (s := fun _ ↦ x) fun j hj ↦ by
          rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) j with rfl | rfl
          · exact (hj rfl).elim
          · rw [h1, ih.1]; exact ⟨hxIoc.1.le, hxIoc.2⟩
        let f : ℝ → ℝ := fun z ↦ ce2Payoff 0 (Function.update (fun _ ↦ x) 0 z)
        have hf_int : Integrable f (μ : Measure ℝ) := by
          rw [← Measure.restrict_eq_self_of_ae_mem (s := ce2G 0)
            (mem_ae_iff.mpr (ProbabilityMeasure.mem_supportedOn_iff.mp hμG))]
          exact (hcont_own 0 (fun _ ↦ x)).integrableOn_compact isCompact_Icc
        have hae : ∀ᵐ z ∂(μ : Measure ℝ), f z ≤ f x := by
          filter_upwards [mem_ae_iff.mpr (ProbabilityMeasure.mem_supportedOn_iff.mp hμG)] with z hz
          exact ce2Payoff_le_peak hz hxIoc (fun _ ↦ x) rfl
        have hle : mixedPayoffAgainst ce2Payoff 0 μ (fun _ ↦ x) ≤ f x := by
          rw [mixedPayoffAgainst_apply]
          exact (integral_mono_ae hf_int (integrable_const _) hae).trans_eq
            (by rw [integral_const, probReal_univ, one_smul])
        exact hlt.not_ge hle
    have hM1 : M 1 = ce2G 1 := hAi 1 ▸ by ext y; simp [(hbounds _).1]
    have hMIoc : Set.Ioc (0 : ℝ) 1 ⊆ M 0 := fun x hx ↦ hAi 0 ▸ Set.mem_iInter.mpr fun t ↦
      (hbounds t).2 hx
    have hM_n0 : (0 : ℝ) ∉ M 0 := fun h0 ↦ by
      let M' : Fin 2 → Set ℝ := Function.update M 0 (M 0 \ {0})
      have hredM : IsMixedPureToAmbReduction ce2Payoff M M' := ⟨fun j ↦ by
        by_cases hj : j = 0 <;> simp [M', hj, Set.sdiff_subset], fun j x hx hnx ↦ by
        by_cases hj : j = 0
        · subst hj; simp only [M', Function.update_self, Set.mem_sdiff, Set.mem_singleton_iff,
            not_and, not_not] at hnx
          obtain rfl : x = 0 := hnx hx
          refine ⟨diracProba 1,
            ProbabilityMeasure.diracProba_mem_supportedOn_iff'.mpr (hMIoc ⟨zero_lt_one, le_rfl⟩),
            mixedStrictDominatesPure_iff.mpr ⟨fun k hk ↦ ?_, fun s _ ↦ ?_⟩⟩
          · rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) k with rfl | rfl
            · exact (hk rfl).elim
            · rw [show M' 1 = ce2G 1 from
                (Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0) _ M).trans hM1]
              exact ⟨0, le_rfl, zero_le_one⟩
          · rw [mixedPayoffAgainst_diracProba]; exact ce2Payoff_zero_lt_one s
        · rw [show M' j = M j from Function.update_of_ne hj _ M] at hnx; exact (hnx hx).elim⟩
      have hEq := congrFun (hmax M' hredM) 0
      simp only [M', Function.update_self] at hEq
      exact (hEq.symm.subset h0).2 rfl
    have hM0 : M 0 = Set.Ioc (0 : ℝ) 1 := Set.Subset.antisymm (fun x hx ↦
      have hxG := (hiter_sub 0) hx
      ⟨lt_of_le_of_ne hxG.1 fun h ↦ hM_n0 (h ▸ hx), hxG.2⟩) hMIoc
    rw [hM0] at hMcomp
    have h0cl : (0 : ℝ) ∈ closure (Set.Ioc (0 : ℝ) 1) := by
      rw [Metric.mem_closure_iff]; intro ε hε
      exact ⟨min (ε / 2) 1, ⟨lt_min (half_pos hε) zero_lt_one, min_le_right _ _⟩, by
        rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (lt_min (half_pos hε) zero_lt_one)]
        exact (min_le_left _ _).trans_lt (half_lt_self hε)⟩
    exact (hMcomp.isClosed.closure_eq ▸ h0cl).1.ne rfl
  have hnoncomp_pure : ∀ M, IsMaximalPureReduction ce2Payoff ce2G M → ¬ IsCompact (M 0) := by
    intro M hmax hMcomp
    obtain ⟨A, hA0, hAstep, hAi⟩ := hmax.1
    have hAsub : ∀ t i, A t i ⊆ ce2G i := fun t ↦ by
      induction t with
      | zero => intro i; rw [hA0]
      | succ t ih => intro i; exact ((hAstep t).subset i).trans (ih i)
    have hbounds : ∀ t, A t 1 = ce2G 1 ∧ Set.Ioc (0 : ℝ) 1 ⊆ A t 0 := fun t ↦ by
      induction t with
      | zero => rw [hA0]; exact ⟨rfl, fun _ h ↦ ⟨h.1.le, h.2⟩⟩
      | succ t ih =>
        have hstep := hAstep t
        have h1 : A (t + 1) 1 = A t 1 := Set.Subset.antisymm (hstep.subset 1) fun y hy ↦ by
          by_contra hny; obtain ⟨w, _, hdw⟩ := hstep.2 1 y hy hny
          have hne0 := hdw.1 (0 : Fin 2) (by decide)
          have hlt := hdw.lt_of_mem (s := fun _ ↦ hne0.some) fun j hj ↦ by
            fin_cases j <;> [exact hne0.some_mem; exact (hj rfl).elim]
          simp [ce2Payoff] at hlt
        refine ⟨h1.trans ih.1, fun x hxIoc ↦ by_contra fun hnx ↦ ?_⟩
        obtain ⟨w, hwAt, hdw⟩ := hstep.2 0 x (ih.2 hxIoc) hnx
        have hwG : w ∈ ce2G 0 := hAsub t 0 hwAt
        have hlt := hdw.lt_of_mem (s := fun _ ↦ x) fun j hj ↦ by
          rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) j with rfl | rfl
          · exact (hj rfl).elim
          · rw [ih.1]; exact ⟨hxIoc.1.le, hxIoc.2⟩
        have hle := ce2Payoff_le_peak hwG hxIoc (fun _ ↦ x) rfl
        exact hlt.not_ge hle
    have hM1 : M 1 = ce2G 1 := hAi 1 ▸ by ext y; simp [(hbounds _).1]
    have hMIoc : Set.Ioc (0 : ℝ) 1 ⊆ M 0 := fun x hx ↦ hAi 0 ▸ Set.mem_iInter.mpr fun t ↦
      (hbounds t).2 hx
    have hM_n0 : (0 : ℝ) ∉ M 0 := fun h0 ↦
      hmax.not_strictDominatesRel (hMIoc ⟨zero_lt_one, le_rfl⟩) h0
        ⟨fun j hj ↦ by
          rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) j with rfl | rfl
          · exact (hj rfl).elim
          · rw [hM1]; exact ⟨0, le_rfl, zero_le_one⟩,
        fun s _ ↦ ce2Payoff_zero_lt_one s⟩
    have hM0 : M 0 = Set.Ioc (0 : ℝ) 1 := Set.Subset.antisymm (fun x hx ↦
      have hxG := (hmax.1.subset 0) hx
      ⟨lt_of_le_of_ne hxG.1 fun h ↦ hM_n0 (h ▸ hx), hxG.2⟩) hMIoc
    rw [hM0] at hMcomp
    have h0cl : (0 : ℝ) ∈ closure (Set.Ioc (0 : ℝ) 1) := by
      rw [Metric.mem_closure_iff]; intro ε hε
      exact ⟨min (ε / 2) 1, ⟨lt_min (half_pos hε) zero_lt_one, min_le_right _ _⟩, by
        rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (lt_min (half_pos hε) zero_lt_one)]
        exact (min_le_left _ _).trans_lt (half_lt_self hε)⟩
    exact (hMcomp.isClosed.closure_eq ▸ h0cl).1.ne rfl
  exact ⟨hne, hcomp, hcont_own, hcont_opp, husc, hupc, htuc, hK,
    fun _ _ ↦ hasPropertyM_of_linearOrder _ _, hAmb, hDel, hnoncomp_pure, hnoncomp_mixed⟩

end Counterexample2

private lemma upperSemicontinuousOn_of_finite {S : Set ℝ} (hS : S.Finite) (f : ℝ → ℝ) :
    UpperSemicontinuousOn f S := fun x _ y hy ↦ by
  rw [eventually_nhdsWithin_iff]
  have hop : (S \ {x})ᶜ ∈ 𝓝 x :=
    (hS.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h ↦ h.2 rfl
  filter_upwards [hop] with z hz hzS
  rcases eq_or_ne z x with rfl | hzx
  · exact hy
  · exact (hz ⟨hzS, hzx⟩).elim

/-! ### 3. Lemma 6 counterexample (`4 × 2` finite game over `ℝ`) -/

section Counterexample3

/-- Strategy sets `{0, 1, 2, 3} × {0, 1} ⊆ ℝ × ℝ` for the `4 × 2` finite pure-vs-mixed maximal
dominator counterexample. -/
def ce3G (i : Fin 2) : Set ℝ :=
  if i = 0 then {0, 1, 2, 3} else {0, 1}

/-- Payoff matrix for the `4 × 2` pure-vs-mixed maximal-dominator counterexample:
row `0 ↦ (0, 0)`, `1 ↦ (1, 1)`, `2 ↦ (4, 0)`, `3 ↦ (0, 4)`, and player `1` gets `0`. -/
noncomputable def ce3Payoff (i : Fin 2) (s : Fin 2 → ℝ) : ℝ :=
  if i = 0 then
    if s 0 = 1 then 1
    else if s 0 = 2 ∧ s 1 = 0 then 4
    else if s 0 = 3 ∧ s 1 = 1 then 4
    else 0
  else 0
/-- Definitional equality for `ce3Payoff`. -/
theorem ce3Payoff_def (i : Fin 2) (s : Fin 2 → ℝ) : ce3Payoff i s =
    (if i = 0 then if s 0 = 1 then 1 else if s 0 = 2 ∧ s 1 = 0 then 4
      else if s 0 = 3 ∧ s 1 = 1 then 4 else 0 else 0) := rfl

private lemma ce3Payoff_measurable_own (s : Fin 2 → ℝ) :
    Measurable fun x : ℝ ↦ ce3Payoff 0 (Function.update s 0 x) := by
  have h1 : (fun x : ℝ ↦ ce3Payoff 0 (Function.update s 0 x)) = fun x : ℝ ↦
      if x = 1 then (1 : ℝ) else if s 1 = 0 then if x = 2 then 4 else 0
      else if s 1 = 1 then if x = 3 then 4 else 0 else 0 := by
    ext x
    by_cases hx1 : x = 1 <;> by_cases hx2 : x = 2 <;> by_cases hx3 : x = 3 <;>
      by_cases hs10 : s 1 = 0 <;> by_cases hs11 : s 1 = 1 <;>
      simp [ce3Payoff, hx1, hx2, hx3, hs10, hs11]
  rw [h1]
  refine Measurable.ite (measurableSet_singleton 1) measurable_const ?_
  by_cases hs10 : s 1 = 0
  · simp only [hs10, ↓reduceIte]; exact Measurable.ite (measurableSet_singleton 2) measurable_const
      measurable_const
  · simp only [hs10, ↓reduceIte]
    by_cases hs11 : s 1 = 1
    · simp only [hs11, ↓reduceIte]; exact Measurable.ite (measurableSet_singleton 3)
        measurable_const measurable_const
    · simp only [hs11, ↓reduceIte]; exact measurable_const

private lemma ce3Payoff_abs_le (i : Fin 2) (s : Fin 2 → ℝ) : |ce3Payoff i s| ≤ 4 := by
  simp only [ce3Payoff]; split_ifs <;> norm_num

/-- Equal mixture $\frac{1}{2}\delta_2 + \frac{1}{2}\delta_3$ on `ℝ`. -/
noncomputable def ce3Half23 : ProbabilityMeasure ℝ :=
  ⟨ENNReal.ofReal (1 / 2) • Measure.dirac (2 : ℝ) +
    ENNReal.ofReal (1 / 2) • Measure.dirac (3 : ℝ), ⟨by
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num⟩⟩

/-- `(ce3G, ce3Payoff)` is a finite Borel metric (hence compact, own-upper-semicontinuous) game
on `ℝ` with `ce3G →* ce3G` and `1 ≻_G 0`, yet no pure strategy `zStar ∈ ce3G 0` is undominated by
all mixtures in `Δ(ce3G 0)` while dominating `0` (as `zStar = 1` is the unique pure dominator of
`0`, and `ce3Half23 ≻_G 1`). -/
theorem erratum_lemma6_counterexample :
    (∀ i, IsCompact (ce3G i)) ∧
    IsOwnUpperSemicontinuous ce3G ce3Payoff ∧
    IsIteratedPureReduction ce3Payoff ce3G ce3G ∧
    (1 : ℝ) ∈ ce3G 0 ∧ (0 : ℝ) ∈ ce3G 0 ∧
    StrictDominatesRel ce3G ce3Payoff 0 1 0 ∧
    ¬ ∃ zStar ∈ ce3G 0, (∀ μ ∈ ProbabilityMeasure.SupportedOn (ce3G 0),
      ¬ MixedStrictDominatesPure ce3G ce3Payoff 0 μ zStar) ∧
      StrictDominatesRel ce3G ce3Payoff 0 zStar 0 := by
  have hcomp : ∀ i, IsCompact (ce3G i) := fun i ↦ by
    rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) i with rfl | rfl
    · exact (Set.toFinite ({0, 1, 2, 3} : Set ℝ)).isCompact
    · exact (Set.toFinite ({0, 1} : Set ℝ)).isCompact
  have husc : IsOwnUpperSemicontinuous ce3G ce3Payoff := fun i _ _ ↦
    upperSemicontinuousOn_of_finite (by
      rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) i with rfl | rfl
      · exact Set.toFinite ({0, 1, 2, 3} : Set ℝ)
      · exact Set.toFinite ({0, 1} : Set ℝ)) _
  have h10 : StrictDominatesRel ce3G ce3Payoff 0 1 0 := ⟨fun j _ ↦ by
    rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) j with rfl | rfl
    · exact ⟨0, Or.inl rfl⟩
    · exact ⟨0, Or.inl rfl⟩, fun s _ ↦ by
    simp [ce3Payoff]⟩
  refine ⟨hcomp, husc, IsIteratedPureReduction.refl _ _,
    Or.inr (Or.inl rfl), Or.inl rfl, h10, ?_⟩
  rintro ⟨zStar, hzStarG, hmax, hzdom⟩
  have hlt0 : ce3Payoff 0 (Function.update (fun _ ↦ (0 : ℝ)) 0 0) <
      ce3Payoff 0 (Function.update (fun _ ↦ (0 : ℝ)) 0 zStar) :=
    hzdom.lt_of_mem (s := fun _ ↦ 0) fun j hj ↦ by
      rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) j with rfl | rfl
      · exact (hj rfl).elim
      · exact Or.inl rfl
  have hlt1 : ce3Payoff 0 (Function.update (fun _ ↦ (1 : ℝ)) 0 0) <
      ce3Payoff 0 (Function.update (fun _ ↦ (1 : ℝ)) 0 zStar) :=
    hzdom.lt_of_mem (s := fun _ ↦ 1) fun j hj ↦ by
      rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) j with rfl | rfl
      · exact (hj rfl).elim
      · exact Or.inr rfl
  have hhalf_supp : ce3Half23 ∈ ProbabilityMeasure.SupportedOn (ce3G 0) := by
    rw [ProbabilityMeasure.mem_supportedOn_iff]
    have hmeas : MeasurableSet (ce3G 0)ᶜ := by
      rw [show ce3G 0 = ({0, 1, 2, 3} : Set ℝ) from ite_eq_left rfl]
      exact (Set.toFinite _).measurableSet.compl
    change (ENNReal.ofReal (1 / 2) • Measure.dirac (2 : ℝ) +
      ENNReal.ofReal (1 / 2) • Measure.dirac (3 : ℝ)) (ce3G 0)ᶜ = 0
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hmeas,
      Set.indicator_of_notMem (by simp [ce3G] : (2 : ℝ) ∉ (ce3G 0)ᶜ),
      Set.indicator_of_notMem (by simp [ce3G] : (3 : ℝ) ∉ (ce3G 0)ᶜ), mul_zero, add_zero]
  rcases hzStarG with rfl | rfl | rfl | rfl
  · simp [ce3Payoff] at hlt0
  · refine hmax ce3Half23 hhalf_supp (mixedStrictDominatesPure_iff.mpr
      ⟨fun j _ ↦ ?_, fun s hs ↦ ?_⟩)
    · rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) j with rfl | rfl
      · exact ⟨0, Or.inl rfl⟩
      · exact ⟨0, Or.inl rfl⟩
    · have hsum : mixedPayoffAgainst ce3Payoff 0 ce3Half23 s =
          1 / 2 * ce3Payoff 0 (Function.update s 0 2) +
          1 / 2 * ce3Payoff 0 (Function.update s 0 3) := by
        rw [mixedPayoffAgainst_apply]
        change ∫ x : ℝ, ce3Payoff 0 (Function.update s 0 x)
            ∂(ENNReal.ofReal (1 / 2) • Measure.dirac (2 : ℝ) +
              ENNReal.ofReal (1 / 2) • Measure.dirac (3 : ℝ)) = _
        have _ : IsFiniteMeasure (ENNReal.ofReal (1 / 2) • Measure.dirac (2 : ℝ)) := ⟨by simp⟩
        have _ : IsFiniteMeasure (ENNReal.ofReal (1 / 2) • Measure.dirac (3 : ℝ)) := ⟨by simp⟩
        have hint : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ],
            Integrable (fun x : ℝ ↦ ce3Payoff 0 (Function.update s 0 x)) μ := fun μ _ ↦
          Integrable.of_bound (ce3Payoff_measurable_own s).aestronglyMeasurable 4
            (Eventually.of_forall fun _ ↦ by
              simpa only [Real.norm_eq_abs] using ce3Payoff_abs_le 0 _)
        rw [integral_add_measure (hint _) (hint _), integral_smul_measure, integral_smul_measure,
          integral_dirac, integral_dirac]
        simp [smul_eq_mul]
      rw [hsum]
      rcases hs 1 (by decide) with h0 | h1
      · simp [ce3Payoff, h0]; norm_num
      · have hs1 : s 1 = 1 := h1; simp [ce3Payoff, hs1]; norm_num
  · simp [ce3Payoff] at hlt1
  · simp [ce3Payoff] at hlt0

end Counterexample3

/-! ### 4. Theorem 8(i) and Theorem 11 next-stage counterexamples (`2 × 2` coordination game) -/

section Counterexample4And5

/-- Strategy spaces `{0, 1} × {0, 1} ⊆ ℝ × ℝ` for the `2 × 2` coordination game. -/
def coordG (_i : Fin 2) : Set ℝ := {0, 1}

/-- Payoff `1` on coordinated profiles `(0, 0)` and `(1, 1)` (or equal actions), `0` otherwise. -/
noncomputable def coordPayoff (_i : Fin 2) (s : Fin 2 → ℝ) : ℝ :=
  if s 0 = s 1 then 1 else 0
/-- Definitional equality for `coordPayoff`. -/
theorem coordPayoff_def (i : Fin 2) (s : Fin 2 → ℝ) :
    coordPayoff i s = if s 0 = s 1 then 1 else 0 := rfl

/-- Coordinated singleton subgame `{0} × {0} ⊆ ℝ × ℝ`. -/
def coordH0 (_i : Fin 2) : Set ℝ := {0}

/-- Coordinated singleton subgame `{1} × {1} ⊆ ℝ × ℝ`. -/
def coordH1 (_i : Fin 2) : Set ℝ := {1}

/-- On the `2 × 2` coordination game with `H = ({0}, {0})`, the Gilboa–Kalai–Zemel reduction
`G ⇒ H` holds whereas the pure reduction `G → H` fails. -/
theorem erratum_thm8_i_counterexample :
    IsGKZReduction coordPayoff coordG coordH0 ∧ ¬ IsPureReduction coordPayoff coordG coordH0 := by
  refine ⟨⟨fun _ x hx ↦ hx ▸ Or.inl rfl, fun i x hxG hnx ↦ ?_⟩, fun hred ↦ ?_⟩
  · refine ⟨0, rfl, fun j _ ↦ ⟨0, rfl⟩, fun s hs ↦ ?_⟩
    have hx1 : x = 1 := by rcases hxG with rfl | rfl <;> [exact (hnx rfl).elim; rfl]
    subst hx1
    have hsopp : s (1 - i) = 0 := hs (1 - i) ((by decide : ∀ k : Fin 2, 1 - k ≠ k) i)
    rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) i with rfl | rfl <;>
      simp_all [coordPayoff]
  · obtain ⟨y, hyG, hdom⟩ := hred.2 0 1 (Or.inr rfl) (by simp [coordH0])
    rcases hyG with rfl | rfl
    · have hlt := hdom.lt_of_mem (s := fun _ ↦ (1 : ℝ)) fun _ _ ↦ Or.inr rfl
      simp [coordPayoff] at hlt; norm_num at hlt
    · exact hdom.irrefl

private lemma coordPayoff_measurable_own (i : Fin 2) (s : Fin 2 → ℝ) :
    Measurable fun z : ℝ ↦ coordPayoff i (Function.update s i z) := by
  rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) i with rfl | rfl
  · simpa [coordPayoff] using
      Measurable.ite (measurableSet_singleton (s 1)) measurable_const measurable_const
  · have heq : (fun z : ℝ ↦ coordPayoff 1 (Function.update s 1 z)) = fun z ↦
        if z = s 0 then 1 else 0 := by ext z; simp [coordPayoff, eq_comm]
    rw [heq]; exact Measurable.ite (measurableSet_singleton (s 0)) measurable_const
      measurable_const

private lemma mixedPayoffAgainst_coordPayoff_le_one (i : Fin 2) (μ : ProbabilityMeasure ℝ)
    (a : ℝ) : mixedPayoffAgainst coordPayoff i μ (fun _ ↦ a) ≤ 1 := by
  rw [mixedPayoffAgainst_apply]
  have hint_f : Integrable
      (fun z : ℝ ↦ coordPayoff i (Function.update (fun _ : Fin 2 ↦ a) i z)) (μ : Measure ℝ) :=
    Integrable.of_bound (coordPayoff_measurable_own i (fun _ ↦ a)).aestronglyMeasurable 1
      (Eventually.of_forall fun z ↦ by simp only [coordPayoff]; split_ifs <;> norm_num)
  have hae : ∀ᵐ z ∂(μ : Measure ℝ),
      coordPayoff i (Function.update (fun _ : Fin 2 ↦ a) i z) ≤ 1 :=
    Eventually.of_forall fun z ↦ by simp only [coordPayoff]; split_ifs <;> norm_num
  exact (integral_mono_ae hint_f (integrable_const _) hae).trans_eq
    (by rw [integral_const, probReal_univ, one_smul])

private lemma coord_isMaximal_mixed_iterated (a : ℝ) (ha : a ∈ ({0, 1} : Set ℝ)) :
    IsMixedPureIteratedReduction coordPayoff coordG (fun _ ↦ {a}) ∧
      ∀ H', IsMixedPureToAmbReduction coordPayoff (fun _ : Fin 2 ↦ {a}) H' →
        H' = fun _ ↦ {a} := by
  let H : Fin 2 → Set ℝ := fun _ ↦ {a}
  have hstep : IsMixedPureToAmbReduction coordPayoff coordG H :=
    ⟨fun _ _ hx ↦ hx ▸ ha, fun i x hxG hnx ↦ ⟨diracProba a,
      ProbabilityMeasure.diracProba_mem_supportedOn_iff'.mpr ha,
      mixedStrictDominatesPure_iff.mpr ⟨fun _ _ ↦ ⟨a, rfl⟩, fun s hs ↦ by
        rw [mixedPayoffAgainst_diracProba]
        have hsopp : s (1 - i) = a := hs (1 - i) ((by decide : ∀ k : Fin 2, 1 - k ≠ k) i)
        have hxa : x ≠ a := fun h ↦ hnx (h ▸ rfl)
        rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) i with rfl | rfl
        · rw [show (1 : Fin 2) - 0 = 1 from rfl] at hsopp
          simp only [coordPayoff, Function.update_self,
            Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), hsopp, ite_eq_right hxa,
            ↓reduceIte]
          norm_num
        · rw [show (1 : Fin 2) - 1 = 0 from rfl] at hsopp
          simp only [coordPayoff, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
            Function.update_self, hsopp, ite_eq_right hxa.symm, ↓reduceIte]
          norm_num⟩⟩⟩
  refine ⟨⟨fun t ↦ if t = 0 then coordG else H, rfl, fun t ↦ by
      cases t <;> [exact hstep; exact IsMixedPureToAmbReduction.refl _ _], fun _ ↦
        Set.Subset.antisymm (Set.subset_iInter fun t ↦ by
          cases t <;> [exact fun _ hx ↦ hx ▸ ha; rfl])
          (Set.iInter_subset (fun t : ℕ ↦ (if t = 0 then coordG else H) _) 1)⟩,
    fun H' hred ↦ funext fun i ↦ Set.Subset.antisymm (hred.subset i) ?_⟩
  intro x hx; rw [Set.mem_singleton_iff] at hx; subst x
  by_contra hnx; obtain ⟨μ, _, hdom⟩ := hred.2 i a rfl hnx
  have hne_opp := hdom.nonempty_opp ((by decide : ∀ k : Fin 2, 1 - k ≠ k) i)
  obtain ⟨b, hb⟩ := hne_opp
  have hba : b = a := hred.subset (1 - i) hb
  subst b
  have hlt := hdom.lt_of_mem (s := fun _ ↦ a) fun j hj ↦ by
    have hji : j = 1 - i := (by decide : ∀ k j : Fin 2, j ≠ k → j = 1 - k) i j hj
    subst hji; exact hb
  have hle := mixedPayoffAgainst_coordPayoff_le_one i μ a
  have hself : coordPayoff i (Function.update (fun _ : Fin 2 ↦ a) i a) = 1 := by
    simp [coordPayoff]
  rw [hself] at hlt; linarith

/-- The `2 × 2` coordination game over `ℝ` has nonempty compact Borel metric strategy sets,
continuous (hence own-upper-semicontinuous) payoffs, and satisfies `Δ(G) ↪ Δ(H)` and the
deleted-extremum condition for every `G ↦ H`, yet admits two distinct maximal `(↦*)`-reductions
`({0}, {0})` and `({1}, {1})` under next-stage iteration `A_t ↦ A_{t+1}`. -/
theorem erratum_thm11_nextStage_nonunique :
    (∀ i, (coordG i).Nonempty) ∧
    (∀ i, IsCompact (coordG i)) ∧
    IsOwnUpperSemicontinuous coordG coordPayoff ∧
    (∀ H, IsMixedPureToAmbReduction coordPayoff coordG H →
      IsMixedAmbToAmbReduction coordPayoff coordG H) ∧
    (∀ H, IsMixedPureToAmbReduction coordPayoff coordG H → ∀ i, (coordG i \ H i).Nonempty →
      ∃ xStar ∈ coordG i \ H i, ∀ z ∈ coordG i \ H i, WeaklyDominatesRel H coordPayoff i xStar z) ∧
    coordH0 ≠ coordH1 ∧
    IsMixedPureIteratedReduction coordPayoff coordG coordH0 ∧
    (∀ H', IsMixedPureToAmbReduction coordPayoff coordH0 H' → H' = coordH0) ∧
    IsMixedPureIteratedReduction coordPayoff coordG coordH1 ∧
    (∀ H', IsMixedPureToAmbReduction coordPayoff coordH1 H' → H' = coordH1) := by
  have hne : ∀ i, (coordG i).Nonempty := fun _ ↦ ⟨0, Or.inl rfl⟩
  have hcomp : ∀ i, IsCompact (coordG i) := fun _ ↦ (Set.toFinite ({0, 1} : Set ℝ)).isCompact
  have husc : IsOwnUpperSemicontinuous coordG coordPayoff := fun i _ _ ↦
    upperSemicontinuousOn_of_finite (Set.toFinite ({0, 1} : Set ℝ)) _
  have hDel : ∀ H, IsMixedPureToAmbReduction coordPayoff coordG H → ∀ i, (coordG i \ H i).Nonempty →
      ∃ xStar ∈ coordG i \ H i,
        ∀ z ∈ coordG i \ H i, WeaklyDominatesRel H coordPayoff i xStar z := by
    intro H hred i ⟨w, hw⟩
    refine ⟨w, hw, fun z hz ↦ ?_⟩
    by_cases hzw : z = w
    · subst hzw; exact WeaklyDominatesRel.refl
    · have hHi_empty : H i = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
        rcases hred.subset i hy with rfl | rfl <;> rcases hw.1 with rfl | rfl <;>
          rcases hz.1 with rfl | rfl <;> first | exact hw.2 hy | exact hz.2 hy | exact hzw rfl
      have hne_opp : (H (1 - i)).Nonempty := by
        obtain ⟨_, _, hdom⟩ := hred.2 i w hw.1 (hHi_empty ▸ Set.notMem_empty _)
        exact hdom.nonempty_opp ((by decide : ∀ k : Fin 2, 1 - k ≠ k) i)
      obtain ⟨b, hb⟩ := hne_opp
      obtain ⟨μ, _, hdom_b⟩ := hred.2 i b (hred.subset (1 - i) hb) (hHi_empty ▸ Set.notMem_empty _)
      have hlt := hdom_b.lt_of_mem (s := fun _ ↦ b) fun j hj ↦ by
        have hji : j = 1 - i := (by decide : ∀ k j : Fin 2, j ≠ k → j = 1 - k) i j hj
        subst hji; exact hb
      have hle := mixedPayoffAgainst_coordPayoff_le_one i μ b
      have hself : coordPayoff i (Function.update (fun _ : Fin 2 ↦ b) i b) = 1 := by
        simp [coordPayoff]
      rw [hself] at hlt; exact absurd hlt (not_lt_of_ge hle)
  have hAmb : ∀ H, IsMixedPureToAmbReduction coordPayoff coordG H →
      IsMixedAmbToAmbReduction coordPayoff coordG H := fun H hred ↦
    corollary6_amb_of_deleted_max hred
      (fun j ↦ ((Set.toFinite ({0, 1} : Set ℝ)).subset (hred.subset j)).measurableSet)
      (fun i s _ ↦ coordPayoff_measurable_own i s)
      (fun _ ↦ ⟨1, fun s _ ↦ by simp only [coordPayoff]; split_ifs <;> norm_num⟩)
      (hDel H hred)
  have hne01 : coordH0 ≠ coordH1 := fun h ↦ by
    have h0 : (0 : ℝ) ∈ coordH1 0 := (congrFun h 0) ▸ (rfl : (0 : ℝ) ∈ coordH0 0)
    exact zero_ne_one h0
  exact ⟨hne, hcomp, husc, hAmb, hDel, hne01,
    (coord_isMaximal_mixed_iterated 0 (Or.inl rfl)).1,
    (coord_isMaximal_mixed_iterated 0 (Or.inl rfl)).2,
    (coord_isMaximal_mixed_iterated 1 (Or.inr rfl)).1,
    (coord_isMaximal_mixed_iterated 1 (Or.inr rfl)).2⟩

end Counterexample4And5

end Papers.arxiv_1303_6991

end
