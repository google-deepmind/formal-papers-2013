module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yutaka Shikano, "From Discrete Time Quantum
   Walk to Continuous Time Quantum Walk in Limit Distribution", arXiv:1307.3384 (v1),
   https://arxiv.org/abs/1307.3384v1, DOI: https://doi.org/10.1166/jctn.2013.3097. Original paper
   copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Papers.arxiv_1307_3384.FtdBiasedArcsine
public import Papers.arxiv_1307_3384.FtdQuantumWalk
public import Papers.arxiv_1307_3384.FtdWeakLimit
public import Papers.arxiv_1307_3384.KonnoLimit

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# FTD-DTQW Crossover Regimes (Corollary 5.5) and Parity Analysis

Formalization of Corollary 5.5 (`shikano3.tex:787-814`) of Yutaka Shikano, "From Discrete
Time Quantum Walk to Continuous Time Quantum Walk in Limit Distribution" (`arXiv:1307.3384v1`),
proved strictly under standard Lean axioms across all four regimes for `√r(n) = r₀ / n^α`
(`0 < r₀ < 1`): `α = 0` (`K(r₀)`), `0 < α < 1` (`A^{φ₀}(r₀)`), `α = 1` (oscillating Kamakura Bessel
asymptotics), and `α > 1` (repaired even/odd parity localization together with the refutation
of Equation (73) for odd `n`).

## Main declarations

* `Papers.arxiv_1307_3384.ftdCrossoverSeq`, `Papers.arxiv_1307_3384.ftd_dq_to_cq_alpha_zero`,
  `Papers.arxiv_1307_3384.ftd_dq_to_cq_alpha_between`,
  `Papers.arxiv_1307_3384.ftd_dq_to_cq_alpha_one`: crossover sequence and regimes `0 ≤ α ≤ 1`.
* `Papers.arxiv_1307_3384.ftdOddLimitMeasure`,
  `Papers.arxiv_1307_3384.ftd_dq_to_cq_alpha_gt_one_odd_zero`,
  `Papers.arxiv_1307_3384.ftd_dq_to_cq_alpha_gt_one_even`,
  `Papers.arxiv_1307_3384.ftd_dq_to_cq_alpha_gt_one_odd`: repaired even/odd localization for
  `α > 1`.
* `Papers.arxiv_1307_3384.ftd_dq_to_cq_alpha_gt_one_counterexample`: refutation of Equation (73)
  for odd steps together with a concrete witness satisfying all standing and local hypotheses.
* `Papers.arxiv_1307_3384.ftd_dq_to_cq_crossover`: unified Corollary 5.5.

## Source correspondence

* `shikano3.tex`, Section 5.3, Corollary 5.5, Equations (71)–(73)
  (`shikano3.tex:787-814`).

## Formalization notes

* Corollary 5.5, Equation (73) (`shikano3.tex:802-806`): for `α > 1`, the source manuscript writes
  `Pr(X_n^{(F)} = x) → δ_{x, 0}` as `n → ∞`, overlooking bipartite parity conservation on `ℤ`
  (`dtqwStateHom_eq_zero_of_odd_add`): at every odd step `n = 2m + 1`, `Pr(X_{2m+1}^{(F)} = 0) = 0`
  identically (`ftd_dq_to_cq_alpha_gt_one_odd_zero`), while mass concentrates at `±1` with weights
  `|q_L|²` and `|q_R|²` (`ftd_dq_to_cq_alpha_gt_one_odd`); along even steps `2m`,
  `X_{2m}^{(F)} → δ_0` (`ftd_dq_to_cq_alpha_gt_one_even`).
-/

public section

noncomputable section

open Complex MeasureTheory Filter
open scoped BigOperators ENNReal InnerProductSpace Topology

namespace Papers.arxiv_1307_3384

/-! ### Corollary 5.5 (`shikano3.tex:789-814`): Crossover Regimes and Parity Analysis -/

/-- Exact crossover coin parameter `r(n)` satisfying `√r(n) = r₀ / n^α` for `n ≥ 1`
(and `r(0) = r₀²`). -/
def ftdCrossoverSeq (r₀ α : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then r₀ ^ 2 else (r₀ / (n : ℝ) ^ α) ^ 2

theorem ftdCrossoverSeq_def (r₀ α : ℝ) (n : ℕ) :
    ftdCrossoverSeq r₀ α n = if n = 0 then r₀ ^ 2 else (r₀ / (n : ℝ) ^ α) ^ 2 := by rfl

theorem ftdCrossoverSeq_nonneg (r₀ α : ℝ) (n : ℕ) : 0 ≤ ftdCrossoverSeq r₀ α n := by
  dsimp [ftdCrossoverSeq]; split_ifs <;> positivity

theorem ftdCrossoverSeq_pos {r₀ : ℝ} (hr₀ : 0 < r₀) (α : ℝ) (n : ℕ) :
    0 < ftdCrossoverSeq r₀ α n := by
  dsimp [ftdCrossoverSeq]; split_ifs with hn
  · positivity
  · exact pow_pos (div_pos hr₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) α))
      2

theorem ftdCrossoverSeq_le_one {r₀ α : ℝ} (hr₀ : 0 ≤ r₀) (hr₁ : r₀ ≤ 1) (hα : 0 ≤ α) (n : ℕ) :
    ftdCrossoverSeq r₀ α n ≤ 1 := by
  dsimp [ftdCrossoverSeq]; split_ifs with hn
  · nlinarith
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn)
    have hpow : (1 : ℝ) ≤ (n : ℝ) ^ α := Real.one_le_rpow hn1 hα
    exact pow_le_one₀ (by positivity) ((div_le_one (by linarith)).mpr (hr₁.trans hpow))

@[simp] theorem sqrt_ftdCrossoverSeq_eq {r₀ α : ℝ} (hr₀ : 0 ≤ r₀) {n : ℕ} (hn : n ≠ 0) :
    Real.sqrt (ftdCrossoverSeq r₀ α n) = r₀ / (n : ℝ) ^ α := by
  rw [ftdCrossoverSeq_def, ite_eq_right_iff.mpr (fun h => absurd h hn),
    Real.sqrt_sq (by positivity)]

theorem tendsto_ftdCrossoverSeq (r₀ α : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ α * Real.sqrt (ftdCrossoverSeq r₀ α n))
      atTop (𝓝 (|r₀|)) := by
  have h1 : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ α * Real.sqrt (ftdCrossoverSeq r₀ α n) = |r₀| := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn0 : n ≠ 0 := by omega
    rw [ftdCrossoverSeq_def, ite_eq_right_iff.mpr (fun h => absurd h hn0), Real.sqrt_sq_eq_abs,
      abs_div, abs_of_pos (Real.rpow_pos_of_pos hnp α),
      mul_div_cancel₀ _ (Real.rpow_pos_of_pos hnp α).ne']
  exact tendsto_const_nhds.congr' (h1.mono fun _ h => h.symm)

/-- Bound `|konnoCoinBias C φ₀| ≤ r₀⁻¹` for the FTD coin at `r = r₀²`. -/
theorem abs_konnoCoinBias_ftdCoin_le {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < 1)
    (φ₀ : CoinState) (hφ : ‖φ₀‖ = 1) :
    let C := ftdCoin (r₀ ^ 2) (sq_nonneg r₀) (by nlinarith)
    |konnoCoinBias C φ₀| ≤ r₀⁻¹ := by
  intro C
  have hnorm : ‖C 0 0‖ = r₀ := by
    simp only [C, ftdCoin_apply, ↓reduceIte, Complex.norm_real, Real.sqrt_sq hr₀_pos.le,
      Real.norm_of_nonneg hr₀_pos.le]
  have ha₀ : 0 < ‖C 0 0‖ := hnorm.symm ▸ hr₀_pos
  have ha₁ : ‖C 0 0‖ < 1 := hnorm.symm ▸ hr₀_lt
  simpa only [hnorm] using abs_konnoCoinBias_le_inv ha₀ ha₁ hφ

/-- **Corollary 5.5 (`α = 0`, Equation (71))**: when `√r(n) = r₀ ∈ (0, 1)`, the walk reduces to a
homogeneous DTQW and `X_n^{(F)} / n ⇒ K(r₀)`. -/
theorem ftd_dq_to_cq_alpha_zero {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < 1)
    (φ₀ : CoinState) (hφ : ‖φ₀‖ = 1) :
    let r : ℕ → ℝ := ftdCrossoverSeq r₀ 0
    let C := ftdCoin (r₀ ^ 2) (sq_nonneg r₀) (by nlinarith)
    let μ₀ : ProbabilityMeasure ℝ :=
      ⟨konnoMeasure r₀ (konnoCoinBias C φ₀),
        isProbabilityMeasure_konnoMeasure hr₀_pos hr₀_lt
          (abs_konnoCoinBias_ftdCoin_le hr₀_pos hr₀_lt φ₀ hφ)⟩
    (∀ n, r n = r₀ ^ 2) ∧
    (konnoCoinBias C φ₀ = ‖φ₀ 0‖ ^ 2 - ‖φ₀ 1‖ ^ 2 +
      (Real.sqrt (1 - r₀ ^ 2) / r₀) * ftdCoinArcsineBias φ₀) ∧
    Tendsto (fun n : ℕ =>
        let : IsProbabilityMeasure
            ((dtqwRealMeasure (fun _ _ => ftdCoin (r n) (ftdCrossoverSeq_nonneg r₀ 0 n)
              (ftdCrossoverSeq_le_one hr₀_pos.le hr₀_lt.le le_rfl n)) φ₀ hφ n).map
              (· / (n : ℝ))) :=
          (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
        ((dtqwRealMeasure (fun _ _ => ftdCoin (r n) (ftdCrossoverSeq_nonneg r₀ 0 n)
          (ftdCrossoverSeq_le_one hr₀_pos.le hr₀_lt.le le_rfl n)) φ₀ hφ n).map
          (· / (n : ℝ))).toProbabilityMeasure)
      atTop (𝓝 μ₀) := by
  intro r C μ₀
  have hr_eq (n : ℕ) : r n = r₀ ^ 2 := by
    dsimp [r, ftdCrossoverSeq]; split_ifs <;> simp
  have hnorm : ‖C 0 0‖ = r₀ := by
    simp only [C, ftdCoin_apply, ↓reduceIte, Complex.norm_real, Real.sqrt_sq hr₀_pos.le,
      Real.norm_of_nonneg hr₀_pos.le]
  have ha₀ : 0 < ‖C 0 0‖ := hnorm.symm ▸ hr₀_pos
  have ha₁ : ‖C 0 0‖ < 1 := hnorm.symm ▸ hr₀_lt
  have hbias : konnoCoinBias C φ₀ = ‖φ₀ 0‖ ^ 2 - ‖φ₀ 1‖ ^ 2 +
      (Real.sqrt (1 - r₀ ^ 2) / r₀) * ftdCoinArcsineBias φ₀ := by
    rw [konnoCoinBias_apply, konnoBias_apply, hnorm, ftdCoinArcsineBias_apply,
      ftdArcsineBias_apply]
    simp only [C, ftdCoin_apply, ↓reduceIte, Real.sqrt_sq hr₀_pos.le, Fin.reduceEq]
    have hmul : (r₀ : ℂ) * φ₀ 0 * star ((Real.sqrt (1 - r₀ ^ 2) : ℂ) * φ₀ 1) +
        star ((r₀ : ℂ) * φ₀ 0) * ((Real.sqrt (1 - r₀ ^ 2) : ℂ) * φ₀ 1) =
        ((r₀ * Real.sqrt (1 - r₀ ^ 2) : ℝ) : ℂ) * (star (φ₀ 1) * φ₀ 0 + φ₀ 1 * star (φ₀ 0)) := by
      simp only [star_mul, RCLike.star_def, Complex.conj_ofReal]; push_cast; ring
    rw [hmul, Complex.re_ofReal_mul]; field_simp [hr₀_pos.ne']
  have hwalk := konno_weak_limit C φ₀ hφ ha₀ ha₁
  have heq_fn : (fun n : ℕ =>
      let : IsProbabilityMeasure
          ((dtqwRealMeasure (fun _ _ => ftdCoin (r (n + 1)) (ftdCrossoverSeq_nonneg r₀ 0 (n + 1))
            (ftdCrossoverSeq_le_one hr₀_pos.le hr₀_lt.le le_rfl (n + 1))) φ₀ hφ (n + 1)).map
            (· / ((n + 1 : ℕ) : ℝ))) :=
        (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
      ((dtqwRealMeasure (fun _ _ => ftdCoin (r (n + 1)) (ftdCrossoverSeq_nonneg r₀ 0 (n + 1))
        (ftdCrossoverSeq_le_one hr₀_pos.le hr₀_lt.le le_rfl (n + 1))) φ₀ hφ (n + 1)).map
        (· / ((n + 1 : ℕ) : ℝ))).toProbabilityMeasure) =
      fun t : ℕ =>
        let : IsProbabilityMeasure
            ((dtqwRealMeasure (fun _ _ => C) φ₀ hφ (t + 1)).map (· / (t + 1 : ℝ))) :=
          (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
        ((dtqwRealMeasure (fun _ _ => C) φ₀ hφ (t + 1)).map
          (· / (t + 1 : ℝ))).toProbabilityMeasure := by
    funext n
    have hC : (fun (_ : ℕ) (_ : ℤ) => ftdCoin (r (n + 1)) (ftdCrossoverSeq_nonneg r₀ 0 (n + 1))
        (ftdCrossoverSeq_le_one hr₀_pos.le hr₀_lt.le le_rfl (n + 1))) =
        fun (_ : ℕ) (_ : ℤ) => C := by
      ext _ _ i j; simp only [C, hr_eq (n + 1)]
    exact Subtype.ext (by
      simp only [hC, Nat.cast_add, Nat.cast_one])
  have hlim_eq : (⟨konnoMeasure ‖C 0 0‖ (konnoCoinBias C φ₀),
      isProbabilityMeasure_konnoMeasure ha₀ ha₁ (abs_konnoCoinBias_le_inv ha₀ ha₁ hφ)⟩ :
      ProbabilityMeasure ℝ) = μ₀ :=
    Subtype.ext (by simp only [μ₀, hnorm])
  refine ⟨hr_eq, hbias, ?_⟩
  rw [← tendsto_add_atTop_iff_nat 1, heq_fn, ← hlim_eq]
  exact hwalk

/-- **Corollary 5.5 (`0 < α < 1`, Equation (71))**: when `n^α √r(n) → r₀ > 0` (`0 < α < 1`) and
`r(n) → 0`, `X_n^{(F)} / n^{1 - α}` converges weakly and in distribution to `A^{φ₀}(r₀)`. -/
theorem ftd_dq_to_cq_alpha_between {r : ℕ → ℝ} (hr₀ : ∀ n, 0 ≤ r n) (hr₁ : ∀ n, r n ≤ 1)
    {α r₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hr₀_pos : 0 < r₀)
    (hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ α * Real.sqrt (r n)) atTop (𝓝 r₀))
    (φ₀ : CoinState) (hφ : ‖φ₀‖ = 1) :
    let : IsProbabilityMeasure (biasedArcsineMeasure r₀ (ftdCoinArcsineBias φ₀)) :=
      isProbabilityMeasure_biasedArcsineMeasure r₀ (abs_ftdCoinArcsineBias_le_one hφ)
    Tendsto (fun n : ℕ =>
        let : IsProbabilityMeasure
            ((dtqwRealMeasure (fun _ _ => ftdCoin (r n) (hr₀ n) (hr₁ n)) φ₀ hφ n).map
              (· / (n : ℝ) ^ (1 - α))) :=
          (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
        ((dtqwRealMeasure (fun _ _ => ftdCoin (r n) (hr₀ n) (hr₁ n)) φ₀ hφ n).map
          (· / (n : ℝ) ^ (1 - α))).toProbabilityMeasure)
      atTop (𝓝 (biasedArcsineMeasure r₀ (ftdCoinArcsineBias φ₀)).toProbabilityMeasure) ∧
    TendstoInDistribution (fun (n : ℕ) (x : ℝ) => x / (n : ℝ) ^ (1 - α)) atTop id
      (fun n => dtqwRealMeasure (fun _ _ => ftdCoin (r n) (hr₀ n) (hr₁ n)) φ₀ hφ n)
      (biasedArcsineMeasure r₀ (ftdCoinArcsineBias φ₀)) := by
  intro _
  have hr_zero : Tendsto r atTop (𝓝 0) := by
    have hsq : Tendsto (fun n : ℕ => Real.sqrt (r n)) atTop (𝓝 0) := by
      have h := hlim.mul ((tendsto_rpow_neg_atTop hα₀).comp tendsto_natCast_atTop_atTop)
      rw [mul_zero] at h
      refine h.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun n hn => ?_)
      have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      dsimp only [Function.comp_apply]
      rw [mul_right_comm, ← Real.rpow_add hnp, add_neg_cancel, Real.rpow_zero, one_mul]
    simpa [Real.sq_sqrt (hr₀ _)] using hsq.pow 2
  have ht_top : Tendsto (fun n : ℕ => (n : ℝ) * Real.sqrt (r n)) atTop atTop := by
    have htop := ((tendsto_rpow_atTop (sub_pos.mpr hα₁)).comp
      tendsto_natCast_atTop_atTop).atTop_mul_pos hr₀_pos hlim
    refine htop.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun n hn => ?_)
    have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    dsimp only [Function.comp_apply]
    rw [← mul_assoc, ← Real.rpow_add hnp, sub_add_cancel, Real.rpow_one]
  have heq : ∀ᶠ n : ℕ in atTop,
      (fun x : ℝ => x / (n : ℝ) ^ (1 - α)) =
        fun x : ℝ => ((n : ℝ) ^ α * Real.sqrt (r n)) * (x / ((n : ℝ) * Real.sqrt (r n))) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), ht_top.eventually_gt_atTop 0] with n hn htn
    have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsr : Real.sqrt (r n) ≠ 0 := fun h => by simp [h] at htn
    ext x
    rw [div_eq_mul_inv, div_eq_mul_inv, Real.rpow_sub hnp, Real.rpow_one, inv_div]
    field_simp [hnp.ne', hsr]
  have hweak : Tendsto (fun n : ℕ =>
        let : IsProbabilityMeasure
            ((dtqwRealMeasure (fun _ _ => ftdCoin (r n) (hr₀ n) (hr₁ n)) φ₀ hφ n).map
              (· / (n : ℝ) ^ (1 - α))) :=
          (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
        ((dtqwRealMeasure (fun _ _ => ftdCoin (r n) (hr₀ n) (hr₁ n)) φ₀ hφ n).map
          (· / (n : ℝ) ^ (1 - α))).toProbabilityMeasure)
      atTop (𝓝 (biasedArcsineMeasure r₀ (ftdCoinArcsineBias φ₀)).toProbabilityMeasure) := by
    rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
    intro τ
    simp only [Measure.coe_toProbabilityMeasure]
    exact (tendsto_charFun_ftdCoin_scaled hr₀ hr₁ hr_zero ht_top hlim φ₀ hφ τ).congr'
      (heq.mono fun n hn => by congr 2; exact hn.symm)
  refine ⟨hweak, ?_⟩
  refine TendstoInDistribution.of_tendsto_charFun
    (fun _ => (measurable_id.div_const _).aemeasurable) measurable_id.aemeasurable fun τ => ?_
  simpa only [Measure.map_id, Measure.coe_toProbabilityMeasure] using
    (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hweak) τ

private lemma continuous_kamakuraKernel (qL qR : ℂ) (x : ℤ) :
    Continuous (kamakuraKernel qL qR x) := by
  simp_rw [kamakuraKernel_def]
  exact (((Real.continuous_besselJ_int x).pow 2).sub
    ((continuous_const.mul ((Real.continuous_besselJ_int (x - 1)).add
      (Real.continuous_besselJ_int (x + 1)))).mul (Real.continuous_besselJ_int x))).add
    (continuous_const.mul ((Real.continuous_besselJ_int (x - 1)).pow 2)) |>.add
    (continuous_const.mul ((Real.continuous_besselJ_int (x + 1)).pow 2))

private lemma tendsto_nat_mul_r_zero_of_ge_one {r : ℕ → ℝ} {α r₀ : ℝ} (hα : 1 ≤ α)
    (hr₀ : ∀ n, 0 ≤ r n)
    (hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ α * Real.sqrt (r n)) atTop (𝓝 r₀)) :
    Tendsto (fun n : ℕ => (n : ℝ) * r n) atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ => ((n : ℝ) ^ α * Real.sqrt (r n)) ^ 2) atTop (𝓝 (r₀ ^ 2)) :=
    hlim.pow 2
  have hneg : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - 2 * α)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < -(1 - 2 * α))).comp
      tendsto_natCast_atTop_atTop |>.congr (fun n => by simp)
  have hprod := hneg.mul hpow
  rw [zero_mul] at hprod
  refine hprod.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun n hn => ?_)
  have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  dsimp only [Function.comp_apply]
  rw [mul_pow, Real.sq_sqrt (hr₀ n), ← Real.rpow_natCast ((n : ℝ) ^ α),
    ← Real.rpow_mul hnp.le, Nat.cast_ofNat, ← mul_assoc, ← Real.rpow_add hnp,
    show 1 - 2 * α + α * 2 = 1 by ring, Real.rpow_one]

/-- **Corollary 5.5 (`α = 1`, Equation (72))**: when `n √r(n) → r₀`,
`Pr(X_n^{(F)} = x) - ((1 + (-1)^{n+x}) / 2) \mathcal{J}(x; r₀) → 0`. -/
theorem ftd_dq_to_cq_alpha_one {r : ℕ → ℝ} (hr₀ : ∀ n, 0 ≤ r n) (hr₁ : ∀ n, r n ≤ 1)
    {r₀ : ℝ} (hlim : Tendsto (fun n : ℕ => (n : ℝ) * Real.sqrt (r n)) atTop (𝓝 r₀))
    (φ₀ : CoinState) (hφ : ‖φ₀‖ = 1) (x : ℤ) :
    Tendsto (fun n : ℕ =>
      (dtqwRealMeasure (fun _ _ => ftdCoin (r n) (hr₀ n) (hr₁ n)) φ₀ hφ n).real {(x : ℝ)} -
        ((1 + (-1 : ℝ) ^ ((n : ℤ) + x)) / 2) * kamakuraKernel (φ₀ 0) (φ₀ 1) x r₀)
      atTop (𝓝 0) := by
  have hlim1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 : ℝ) * Real.sqrt (r n)) atTop (𝓝 r₀) := by
    simpa only [Real.rpow_one] using hlim
  have hnat := tendsto_nat_mul_r_zero_of_ge_one (α := 1) le_rfl hr₀ hlim1
  have hkam := ftd_kamakura_asymp hr₀ hr₁ hnat φ₀ hφ x
  have hker : Tendsto (fun n : ℕ =>
      kamakuraKernel (φ₀ 0) (φ₀ 1) x ((n : ℝ) * Real.sqrt (r n)) -
        kamakuraKernel (φ₀ 0) (φ₀ 1) x r₀) atTop (𝓝 0) := by
    have ht := ((continuous_kamakuraKernel (φ₀ 0) (φ₀ 1) x).continuousAt.tendsto.comp
      hlim).sub_const (kamakuraKernel (φ₀ 0) (φ₀ 1) x r₀)
    rwa [sub_self] at ht
  have hpar : Tendsto (fun n : ℕ => ((1 + (-1 : ℝ) ^ ((n : ℤ) + x)) / 2) *
      (kamakuraKernel (φ₀ 0) (φ₀ 1) x ((n : ℝ) * Real.sqrt (r n)) -
        kamakuraKernel (φ₀ 0) (φ₀ 1) x r₀)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp hker))
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    rcases Int.even_or_odd ((n : ℤ) + x) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hpow : (-1 : ℝ) ^ ((n : ℤ) + x) = 1 := by simp [hk, ← two_mul, zpow_mul]
      rw [hpow]; norm_num
    · have hpow : (-1 : ℝ) ^ ((n : ℤ) + x) = -1 := by
        simp [hk, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul]
      rw [hpow]; norm_num
  simpa only [add_zero, sub_eq_add_neg, mul_sub] using (hkam.add hpar).congr (fun n => by ring)

/-- Limiting odd-step probability distribution `|q_L|² δ_1 + |q_R|² δ_{-1}` for the `α > 1`
FTD-DTQW localization regime. -/
def ftdOddLimitMeasure (φ₀ : CoinState) : Measure ℝ :=
  ENNReal.ofReal (‖φ₀ 0‖ ^ 2) • Measure.dirac (1 : ℝ) +
    ENNReal.ofReal (‖φ₀ 1‖ ^ 2) • Measure.dirac (-1 : ℝ)

theorem ftdOddLimitMeasure_def (φ₀ : CoinState) :
    ftdOddLimitMeasure φ₀ =
      ENNReal.ofReal (‖φ₀ 0‖ ^ 2) • Measure.dirac (1 : ℝ) +
        ENNReal.ofReal (‖φ₀ 1‖ ^ 2) • Measure.dirac (-1 : ℝ) := by rfl

theorem isProbabilityMeasure_ftdOddLimitMeasure {φ₀ : CoinState} (hφ : ‖φ₀‖ = 1) :
    IsProbabilityMeasure (ftdOddLimitMeasure φ₀) := by
  have hq : ‖φ₀ 0‖ ^ 2 + ‖φ₀ 1‖ ^ 2 = 1 := by
    have hsq : ‖φ₀‖ ^ 2 = 1 := by rw [hφ, one_pow]
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
  refine ⟨?_⟩
  simp only [ftdOddLimitMeasure_def, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), hq, ENNReal.ofReal_one]

@[simp] theorem ftdOddLimitMeasure_singleton_int (φ₀ : CoinState) (x : ℤ) :
    (ftdOddLimitMeasure φ₀).real {(x : ℝ)} =
      if x = 1 then ‖φ₀ 0‖ ^ 2 else if x = -1 then ‖φ₀ 1‖ ^ 2 else 0 := by
  simp only [ftdOddLimitMeasure_def, measureReal_def, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton (x : ℝ)), Set.indicator_apply,
    Set.mem_singleton_iff, Pi.one_apply]
  rw [ENNReal.toReal_add (by split_ifs <;> simp) (by split_ifs <;> simp),
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  rcases eq_or_ne x 1 with rfl | hx1
  · rw [ite_eq_left_iff.mpr (fun h => absurd (by norm_num : (1 : ℝ) = ((1 : ℤ) : ℝ)) h),
      ite_eq_right_iff.mpr (fun h => absurd h (by norm_num : (-1 : ℝ) ≠ ((1 : ℤ) : ℝ))),
      ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    simp only [ENNReal.toReal_one, ENNReal.toReal_zero, mul_one, mul_zero, add_zero,
      ENNReal.toReal_ofReal (sq_nonneg _)]
  · rcases eq_or_ne x (-1) with rfl | hxm1
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by norm_num : (1 : ℝ) ≠ ((-1 : ℤ) : ℝ))),
        ite_eq_left_iff.mpr (fun h => absurd (by norm_num : (-1 : ℝ) = ((-1 : ℤ) : ℝ)) h),
        ite_eq_right_iff.mpr (fun h => absurd h (by decide : (-1 : ℤ) ≠ 1)),
        ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      simp only [ENNReal.toReal_one, ENNReal.toReal_zero, mul_one, mul_zero, zero_add,
        ENNReal.toReal_ofReal (sq_nonneg _)]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (by exact_mod_cast hx1.symm : (1 : ℝ) ≠ (x : ℝ))),
        ite_eq_right_iff.mpr (fun h => absurd h (by exact_mod_cast hxm1.symm : (-1 : ℝ) ≠ (x : ℝ))),
        ite_eq_right_iff.mpr (fun h => absurd h hx1),
        ite_eq_right_iff.mpr (fun h => absurd h hxm1)]
      simp only [ENNReal.toReal_zero, mul_zero, add_zero]

private lemma norm_integral_sub_finset_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (T : Finset ℝ) (f : ℝ → ℂ) (hf_int : Integrable f μ) (hf_bd : ∀ x, ‖f x‖ ≤ 1) :
    ‖(∫ x, f x ∂μ) - ∑ a ∈ T, (μ.real {a} : ℂ) * f a‖ ≤ 1 - ∑ a ∈ T, μ.real {a} := by
  have hT : (T : Set ℝ) = ⋃ a ∈ T, ({a} : Set ℝ) := by ext y; simp
  have hdisj : Set.Pairwise (T : Set ℝ) (Function.onFun Disjoint fun a : ℝ => ({a} : Set ℝ)) :=
    fun a _ b _ hab => Set.disjoint_singleton.mpr hab
  have hset : ∑ a ∈ T, (μ.real {a} : ℂ) * f a = ∫ x in (T : Set ℝ), f x ∂μ := by
    rw [hT, integral_biUnion_finset T
      (fun a _ => measurableSet_singleton a) hdisj (fun a _ => hf_int.integrableOn)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_singleton, Complex.real_smul]
  have hsplit := (integral_add_compl T.measurableSet hf_int).symm
  rw [hset, show (∫ x, f x ∂μ) - ∫ x in (T : Set ℝ), f x ∂μ = ∫ x in (T : Set ℝ)ᶜ, f x ∂μ by
    rw [hsplit, add_sub_cancel_left]]
  have hnorm : ‖∫ x in (T : Set ℝ)ᶜ, f x ∂μ‖ ≤ ∫ _ in (T : Set ℝ)ᶜ, (1 : ℝ) ∂μ :=
    (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (ae_of_all _ fun _ => norm_nonneg _) integrableOn_const (ae_of_all _ fun x => hf_bd x))
  refine hnorm.trans_eq ?_
  have hm : μ.real (T : Set ℝ) = ∑ a ∈ T, μ.real {a} := by
    rw [hT, measureReal_biUnion_finset (s := T) hdisj (fun a _ => measurableSet_singleton a)
      (fun _ _ => measure_ne_top _ _)]
  rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_compl T.measurableSet, probReal_univ, hm]

private lemma tendsto_ftd_kamakura_zero_of_gt_one {r : ℕ → ℝ} (hr₀ : ∀ n, 0 ≤ r n)
    (hr₁ : ∀ n, r n ≤ 1) {α r₀ : ℝ} (hα : 1 < α)
    (hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ α * Real.sqrt (r n)) atTop (𝓝 r₀))
    (φ₀ : CoinState) (hφ : ‖φ₀‖ = 1) (x : ℤ) :
    Tendsto (fun n : ℕ =>
      (dtqwRealMeasure (fun _ _ => ftdCoin (r n) (hr₀ n) (hr₁ n)) φ₀ hφ n).real {(x : ℝ)} -
        ((1 + (-1 : ℝ) ^ ((n : ℤ) + x)) / 2) * kamakuraKernel (φ₀ 0) (φ₀ 1) x 0)
      atTop (𝓝 0) := by
  have hnat := tendsto_nat_mul_r_zero_of_ge_one hα.le hr₀ hlim
  have ht_zero : Tendsto (fun n : ℕ => (n : ℝ) * Real.sqrt (r n)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - α)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (sub_pos.mpr hα)).comp tendsto_natCast_atTop_atTop |>.congr
        (fun n => by simp)
    have hprod := hneg.mul hlim
    rw [zero_mul] at hprod
    refine hprod.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun n hn => ?_)
    have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    dsimp only [Function.comp_apply]
    rw [← mul_assoc, ← Real.rpow_add hnp, sub_add_cancel, Real.rpow_one]
  have hkam := ftd_kamakura_asymp hr₀ hr₁ hnat φ₀ hφ x
  have hker : Tendsto (fun n : ℕ =>
      kamakuraKernel (φ₀ 0) (φ₀ 1) x ((n : ℝ) * Real.sqrt (r n)) -
        kamakuraKernel (φ₀ 0) (φ₀ 1) x 0) atTop (𝓝 0) := by
    have ht := ((continuous_kamakuraKernel (φ₀ 0) (φ₀ 1) x).continuousAt.tendsto.comp
      ht_zero).sub_const (kamakuraKernel (φ₀ 0) (φ₀ 1) x 0)
    rwa [sub_self] at ht
  have hpar : Tendsto (fun n : ℕ => ((1 + (-1 : ℝ) ^ ((n : ℤ) + x)) / 2) *
      (kamakuraKernel (φ₀ 0) (φ₀ 1) x ((n : ℝ) * Real.sqrt (r n)) -
        kamakuraKernel (φ₀ 0) (φ₀ 1) x 0)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp hker))
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    rcases Int.even_or_odd ((n : ℤ) + x) with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hpow : (-1 : ℝ) ^ ((n : ℤ) + x) = 1 := by simp [hk, ← two_mul, zpow_mul]
      rw [hpow]; norm_num
    · have hpow : (-1 : ℝ) ^ ((n : ℤ) + x) = -1 := by
        simp [hk, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul]
      rw [hpow]; norm_num
  simpa only [add_zero, sub_eq_add_neg, mul_sub] using (hkam.add hpar).congr (fun n => by ring)

/-- Exact parity vanishing at the origin for odd times:
`Pr(X_{2m+1}^{(F)} = 0) = 0` identically. -/
theorem ftd_dq_to_cq_alpha_gt_one_odd_zero {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1)
    (φ₀ : CoinState) (hφ : ‖φ₀‖ = 1) (m : ℕ) :
    (dtqwRealMeasure (fun _ _ => ftdCoin r hr₀ hr₁) φ₀ hφ (2 * m + 1)).real {(0 : ℝ)} = 0 := by
  rw [show ({(0 : ℝ)} : Set ℝ) = {((0 : ℤ) : ℝ)} by simp, dtqwRealMeasure_singleton_int,
    ← dtqwStateHom_def,
    dtqwStateHom_eq_zero_of_odd_add (ftdCoin r hr₀ hr₁) φ₀ (2 * m + 1) ⟨m, by push_cast; ring⟩]
  simp

/-- **Sharp Even-Step Localization (`α > 1`)**: along even steps `2m`,
`Pr(X_{2m}^{(F)} = x) → δ_{x, 0}` and `X_{2m}^{(F)} ⇒ δ_0`. -/
theorem ftd_dq_to_cq_alpha_gt_one_even {r : ℕ → ℝ} (hr₀ : ∀ n, 0 ≤ r n) (hr₁ : ∀ n, r n ≤ 1)
    {α r₀ : ℝ} (hα : 1 < α)
    (hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ α * Real.sqrt (r n)) atTop (𝓝 r₀))
    (φ₀ : CoinState) (hφ : ‖φ₀‖ = 1) :
    (∀ x : ℤ, Tendsto (fun m : ℕ =>
        (dtqwRealMeasure (fun _ _ => ftdCoin (r (2 * m)) (hr₀ _) (hr₁ _)) φ₀ hφ
          (2 * m)).real {(x : ℝ)}) atTop (𝓝 (if x = 0 then 1 else 0))) ∧
      Tendsto (fun m : ℕ =>
          (dtqwRealMeasure (fun _ _ => ftdCoin (r (2 * m)) (hr₀ _) (hr₁ _)) φ₀ hφ
            (2 * m)).toProbabilityMeasure)
        atTop (𝓝 (Measure.dirac (0 : ℝ)).toProbabilityMeasure) := by
  have heven_tend : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm => by omega⟩
  have hpt (x : ℤ) : Tendsto (fun m : ℕ =>
      (dtqwRealMeasure (fun _ _ => ftdCoin (r (2 * m)) (hr₀ _) (hr₁ _)) φ₀ hφ
        (2 * m)).real {(x : ℝ)}) atTop (𝓝 (if x = 0 then 1 else 0)) := by
    have hsub := (tendsto_ftd_kamakura_zero_of_gt_one hr₀ hr₁ hα hlim φ₀ hφ x).comp heven_tend
    have hconst (m : ℕ) : ((1 + (-1 : ℝ) ^ (((2 * m : ℕ) : ℤ) + x)) / 2) *
        kamakuraKernel (φ₀ 0) (φ₀ 1) x 0 = if x = 0 then 1 else 0 := by
      rw [kamakuraKernel_zero]
      rcases eq_or_ne x 0 with rfl | hx0
      · norm_num [zpow_mul]
      · rcases eq_or_ne x 1 with rfl | hx1
        · have : (-1 : ℝ) ^ ((2 * m : ℤ) + 1) = -1 := by
            rw [zpow_add₀ (by norm_num), zpow_mul]; norm_num
          push_cast; simp [this]
        · rcases eq_or_ne x (-1) with rfl | hxm1
          · have : (-1 : ℝ) ^ ((2 * m : ℤ) + -1) = -1 := by
              rw [zpow_add₀ (by norm_num), zpow_mul]; norm_num
            push_cast; simp [this]
          · simp [hx0, hx1, hxm1]
    have hadd := hsub.add_const (if x = 0 then (1 : ℝ) else 0)
    rw [zero_add] at hadd
    refine hadd.congr fun m => ?_
    dsimp only [Function.comp_apply]
    rw [← hconst m]; ring
  refine ⟨hpt, ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun τ => ?_⟩
  simp only [Measure.coe_toProbabilityMeasure, charFun_dirac, RCLike.inner_apply, conj_trivial,
    mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  have hlim_bd : Tendsto (fun m : ℕ => 2 * (1 - (dtqwRealMeasure (fun _ _ =>
      ftdCoin (r (2 * m)) (hr₀ _) (hr₁ _)) φ₀ hφ (2 * m)).real {(0 : ℝ)})) atTop (𝓝 0) := by
    simpa only [Int.cast_zero, ↓reduceIte, sub_self, mul_zero] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (hpt 0)).const_mul 2
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun m => ?_) hlim_bd)
  let μ := dtqwRealMeasure (fun _ _ => ftdCoin (r (2 * m)) (hr₀ _) (hr₁ _)) φ₀ hφ (2 * m)
  let e : ℝ → ℂ := fun y => Complex.exp ((τ : ℂ) * (y : ℂ) * Complex.I)
  have hint : Integrable e μ :=
    Integrable.of_bound (by fun_prop : Continuous e).aestronglyMeasurable 1 (ae_of_all _ fun y => by
      dsimp only [e]; rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
  have hbd := norm_integral_sub_finset_le μ {(0 : ℝ)} e hint (fun y => by
    dsimp only [e]; rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
  simp only [Finset.sum_singleton] at hbd
  have he0 : e 0 = 1 := by simp [e]
  have hchar : charFun μ τ - 1 =
      ((∫ y, e y ∂μ) - (μ.real {(0 : ℝ)} : ℂ) * e 0) - (1 - (μ.real {(0 : ℝ)} : ℂ)) := by
    rw [charFun_apply_real, he0, mul_one]; ring
  have h0_le : μ.real {(0 : ℝ)} ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  rw [hchar]
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖(1 - (μ.real {(0 : ℝ)} : ℂ))‖ = 1 - μ.real {(0 : ℝ)} := by
    rw [show (1 - (μ.real {(0 : ℝ)} : ℂ)) = ((1 - μ.real {(0 : ℝ)} : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr h0_le)]
  linarith [hbd, h1]

/-- **Sharp Odd-Step Localization (`α > 1`)**: along odd steps `2m + 1`,
`Pr(X_{2m+1}^{(F)} = x) → |q_L|² δ_{x, 1} + |q_R|² δ_{x, -1}` and
`X_{2m+1}^{(F)} ⇒ ftdOddLimitMeasure φ₀`. -/
theorem ftd_dq_to_cq_alpha_gt_one_odd {r : ℕ → ℝ} (hr₀ : ∀ n, 0 ≤ r n) (hr₁ : ∀ n, r n ≤ 1)
    {α r₀ : ℝ} (hα : 1 < α)
    (hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ α * Real.sqrt (r n)) atTop (𝓝 r₀))
    (φ₀ : CoinState) (hφ : ‖φ₀‖ = 1) :
    (∀ x : ℤ, Tendsto (fun m : ℕ =>
        (dtqwRealMeasure (fun _ _ => ftdCoin (r (2 * m + 1)) (hr₀ _) (hr₁ _)) φ₀ hφ
          (2 * m + 1)).real {(x : ℝ)}) atTop (𝓝 ((ftdOddLimitMeasure φ₀).real {(x : ℝ)}))) ∧
      Tendsto (fun m : ℕ =>
          (dtqwRealMeasure (fun _ _ => ftdCoin (r (2 * m + 1)) (hr₀ _) (hr₁ _)) φ₀ hφ
            (2 * m + 1)).toProbabilityMeasure)
        atTop (𝓝 (let _ := isProbabilityMeasure_ftdOddLimitMeasure hφ
          (ftdOddLimitMeasure φ₀).toProbabilityMeasure)) := by
  let _ := isProbabilityMeasure_ftdOddLimitMeasure hφ
  have hodd_tend : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm => by omega⟩
  have hpt (x : ℤ) : Tendsto (fun m : ℕ =>
      (dtqwRealMeasure (fun _ _ => ftdCoin (r (2 * m + 1)) (hr₀ _) (hr₁ _)) φ₀ hφ
        (2 * m + 1)).real {(x : ℝ)}) atTop (𝓝 ((ftdOddLimitMeasure φ₀).real {(x : ℝ)})) := by
    have hsub := (tendsto_ftd_kamakura_zero_of_gt_one hr₀ hr₁ hα hlim φ₀ hφ x).comp hodd_tend
    have hconst (m : ℕ) : ((1 + (-1 : ℝ) ^ (((2 * m + 1 : ℕ) : ℤ) + x)) / 2) *
        kamakuraKernel (φ₀ 0) (φ₀ 1) x 0 = (ftdOddLimitMeasure φ₀).real {(x : ℝ)} := by
      rw [kamakuraKernel_zero, ftdOddLimitMeasure_singleton_int]
      rcases eq_or_ne x 0 with rfl | hx0
      · have h1 : (-1 : ℝ) ^ (2 * (m : ℤ) + 1) = -1 := by
          rw [zpow_add₀ (by norm_num), zpow_mul]; norm_num
        push_cast; rw [add_zero, h1]; norm_num
      · rcases eq_or_ne x 1 with rfl | hx1
        · have h1 : (-1 : ℝ) ^ (2 * (m : ℤ) + 1 + 1) = 1 := by
            rw [show 2 * (m : ℤ) + 1 + 1 = 2 * ((m : ℤ) + 1) by ring, zpow_mul]; norm_num
          push_cast; rw [h1]; norm_num
        · rcases eq_or_ne x (-1) with rfl | hxm1
          · have h1 : (-1 : ℝ) ^ (2 * (m : ℤ) + 1 + -1) = 1 := by
              rw [show 2 * (m : ℤ) + 1 + -1 = 2 * (m : ℤ) by ring, zpow_mul]; norm_num
            push_cast; rw [h1]; norm_num
          · simp [hx0, hx1, hxm1]
    have hadd := hsub.add_const ((ftdOddLimitMeasure φ₀).real {(x : ℝ)})
    rw [zero_add] at hadd
    refine hadd.congr fun m => ?_
    dsimp only [Function.comp_apply]
    rw [← hconst m]; ring
  refine ⟨hpt, ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun τ => ?_⟩
  let e : ℝ → ℂ := fun y => Complex.exp ((τ : ℂ) * (y : ℂ) * Complex.I)
  have h1_eq : (ftdOddLimitMeasure φ₀).real {(1 : ℝ)} = ‖φ₀ 0‖ ^ 2 := by
    have h := ftdOddLimitMeasure_singleton_int φ₀ 1
    simpa only [Int.cast_one, ↓reduceIte] using h
  have hm1_eq : (ftdOddLimitMeasure φ₀).real {(-1 : ℝ)} = ‖φ₀ 1‖ ^ 2 := by
    have h := ftdOddLimitMeasure_singleton_int φ₀ (-1)
    simpa only [Int.cast_neg, Int.cast_one, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte] using h
  have hq : ‖φ₀ 0‖ ^ 2 + ‖φ₀ 1‖ ^ 2 = 1 := by
    have hsq : ‖φ₀‖ ^ 2 = 1 := by rw [hφ, one_pow]
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
  have hodd_cf : charFun (ftdOddLimitMeasure φ₀) τ =
      ((‖φ₀ 0‖ ^ 2 : ℝ) : ℂ) * e 1 + ((‖φ₀ 1‖ ^ 2 : ℝ) : ℂ) * e (-1) := by
    have he_int : Integrable e (ftdOddLimitMeasure φ₀) :=
      Integrable.of_bound (by fun_prop : Continuous e).aestronglyMeasurable 1
        (ae_of_all _ fun y => by
          dsimp only [e]; rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
    have hsub := norm_integral_sub_finset_le (ftdOddLimitMeasure φ₀) ({1, -1} : Finset ℝ) e he_int
      (fun y => by dsimp only [e]; rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
    have hsum_real : ∑ a ∈ ({1, -1} : Finset ℝ), (ftdOddLimitMeasure φ₀).real {a} = 1 := by
      rw [Finset.sum_pair (by norm_num), h1_eq, hm1_eq, hq]
    have hsum_cf : ∑ a ∈ ({1, -1} : Finset ℝ),
        ((ftdOddLimitMeasure φ₀).real {a} : ℂ) * e a =
        ((‖φ₀ 0‖ ^ 2 : ℝ) : ℂ) * e 1 + ((‖φ₀ 1‖ ^ 2 : ℝ) : ℂ) * e (-1) := by
      rw [Finset.sum_pair (by norm_num), h1_eq, hm1_eq]
    rw [hsum_real, sub_self, norm_le_zero_iff, sub_eq_zero] at hsub
    rw [charFun_apply_real]; exact hsub.trans hsum_cf
  simp only [Measure.coe_toProbabilityMeasure]
  rw [hodd_cf]
  have hdiff_lim : Tendsto (fun m : ℕ =>
      |(dtqwRealMeasure (fun _ _ => ftdCoin (r (2 * m + 1)) (hr₀ _) (hr₁ _)) φ₀ hφ
        (2 * m + 1)).real {(1 : ℝ)} - ‖φ₀ 0‖ ^ 2| +
      |(dtqwRealMeasure (fun _ _ => ftdCoin (r (2 * m + 1)) (hr₀ _) (hr₁ _)) φ₀ hφ
        (2 * m + 1)).real {(-1 : ℝ)} - ‖φ₀ 1‖ ^ 2| +
      (1 - ((dtqwRealMeasure (fun _ _ => ftdCoin (r (2 * m + 1)) (hr₀ _) (hr₁ _)) φ₀ hφ
          (2 * m + 1)).real {(1 : ℝ)} +
        (dtqwRealMeasure (fun _ _ => ftdCoin (r (2 * m + 1)) (hr₀ _) (hr₁ _)) φ₀ hφ
          (2 * m + 1)).real {(-1 : ℝ)}))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ =>
        (dtqwRealMeasure (fun _ _ => ftdCoin (r (2 * m + 1)) (hr₀ _) (hr₁ _)) φ₀ hφ
          (2 * m + 1)).real {(1 : ℝ)}) atTop (𝓝 (‖φ₀ 0‖ ^ 2)) := by
      simpa only [Int.cast_one, h1_eq] using hpt 1
    have hm1 : Tendsto (fun m : ℕ =>
        (dtqwRealMeasure (fun _ _ => ftdCoin (r (2 * m + 1)) (hr₀ _) (hr₁ _)) φ₀ hφ
          (2 * m + 1)).real {(-1 : ℝ)}) atTop (𝓝 (‖φ₀ 1‖ ^ 2)) := by
      simpa only [Int.cast_neg, Int.cast_one, hm1_eq] using hpt (-1)
    have hsum_t : Tendsto (fun m : ℕ =>
        |(dtqwRealMeasure (fun _ _ => ftdCoin (r (2 * m + 1)) (hr₀ _) (hr₁ _)) φ₀ hφ
          (2 * m + 1)).real {(1 : ℝ)} - ‖φ₀ 0‖ ^ 2| +
        |(dtqwRealMeasure (fun _ _ => ftdCoin (r (2 * m + 1)) (hr₀ _) (hr₁ _)) φ₀ hφ
          (2 * m + 1)).real {(-1 : ℝ)} - ‖φ₀ 1‖ ^ 2| +
        (1 - ((dtqwRealMeasure (fun _ _ => ftdCoin (r (2 * m + 1)) (hr₀ _) (hr₁ _)) φ₀ hφ
            (2 * m + 1)).real {(1 : ℝ)} +
          (dtqwRealMeasure (fun _ _ => ftdCoin (r (2 * m + 1)) (hr₀ _) (hr₁ _)) φ₀ hφ
            (2 * m + 1)).real {(-1 : ℝ)})))
        atTop (𝓝 (|‖φ₀ 0‖ ^ 2 - ‖φ₀ 0‖ ^ 2| + |‖φ₀ 1‖ ^ 2 - ‖φ₀ 1‖ ^ 2| +
          (1 - (‖φ₀ 0‖ ^ 2 + ‖φ₀ 1‖ ^ 2)))) :=
      (((h1.sub_const _).abs).add ((hm1.sub_const _).abs)).add
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (h1.add hm1))
    simpa only [sub_self, abs_zero, zero_add, hq] using hsum_t
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun m => ?_) hdiff_lim)
  let μ := dtqwRealMeasure (fun _ _ => ftdCoin (r (2 * m + 1)) (hr₀ _) (hr₁ _)) φ₀ hφ (2 * m + 1)
  have hint : Integrable e μ :=
    Integrable.of_bound (by fun_prop : Continuous e).aestronglyMeasurable 1 (ae_of_all _ fun y => by
      dsimp only [e]; rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
  have hbd := norm_integral_sub_finset_le μ ({1, -1} : Finset ℝ) e hint (fun y => by
    dsimp only [e]; rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
  simp_rw [Finset.sum_pair (by norm_num : (1 : ℝ) ≠ -1)] at hbd
  have he1 : ‖e 1‖ = 1 := by dsimp [e]; rw [mul_one, Complex.norm_exp_ofReal_mul_I]
  have hem1 : ‖e (-1)‖ = 1 := by
    dsimp [e]
    rw [show (τ : ℂ) * (-1 : ℝ) * Complex.I = ((-τ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [charFun_apply_real]
  calc ‖(∫ x, e x ∂μ) - (((‖φ₀ 0‖ ^ 2 : ℝ) : ℂ) * e 1 + ((‖φ₀ 1‖ ^ 2 : ℝ) : ℂ) * e (-1))‖
      = ‖((∫ x, e x ∂μ) - ((μ.real {(1 : ℝ)} : ℂ) * e 1 + (μ.real {(-1 : ℝ)} : ℂ) * e (-1))) +
          (((μ.real {(1 : ℝ)} - ‖φ₀ 0‖ ^ 2 : ℝ) : ℂ) * e 1 +
            ((μ.real {(-1 : ℝ)} - ‖φ₀ 1‖ ^ 2 : ℝ) : ℂ) * e (-1))‖ := by
        congr 1; push_cast; ring
    _ ≤ ‖(∫ x, e x ∂μ) - ((μ.real {(1 : ℝ)} : ℂ) * e 1 + (μ.real {(-1 : ℝ)} : ℂ) * e (-1))‖ +
          (‖((μ.real {(1 : ℝ)} - ‖φ₀ 0‖ ^ 2 : ℝ) : ℂ) * e 1‖ +
            ‖((μ.real {(-1 : ℝ)} - ‖φ₀ 1‖ ^ 2 : ℝ) : ℂ) * e (-1)‖) :=
        (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ (1 - (μ.real {(1 : ℝ)} + μ.real {(-1 : ℝ)})) +
          (|μ.real {(1 : ℝ)} - ‖φ₀ 0‖ ^ 2| + |μ.real {(-1 : ℝ)} - ‖φ₀ 1‖ ^ 2|) := by
        refine add_le_add hbd (add_le_add ?_ ?_)
        · rw [norm_mul, he1, mul_one, Complex.norm_real, Real.norm_eq_abs]
        · rw [norm_mul, hem1, mul_one, Complex.norm_real, Real.norm_eq_abs]
    _ = |μ.real {(1 : ℝ)} - ‖φ₀ 0‖ ^ 2| + |μ.real {(-1 : ℝ)} - ‖φ₀ 1‖ ^ 2| +
          (1 - (μ.real {(1 : ℝ)} + μ.real {(-1 : ℝ)})) := by ring

/-- **Parity refutation of Corollary 5.5, Equation (73) (`shikano3.tex:802-806`)**:
For EVERY `r : ℕ → ℝ` (`0 ≤ r n ≤ 1`) and EVERY unit initial coin state `φ₀`,
`Pr(X_n^{(F)} = 0)` does NOT converge to `1` (since `Pr(X_{2m+1}^{(F)} = 0) = 0` identically),
so Equation (73) fails universally in the `α > 1` regime; moreover, the concrete crossover witness
`r(n) = (1 / 2) / n²` (`α = 2`, `φ₀ = |L⟩`) satisfies all standing and local hypotheses while
failing Equation (73) at both `x = 0` and `x = 1`. -/
theorem ftd_dq_to_cq_alpha_gt_one_counterexample :
    (∀ (r : ℕ → ℝ) (hr₀ : ∀ n, 0 ≤ r n) (hr₁ : ∀ n, r n ≤ 1)
        (φ₀ : CoinState) (hφ : ‖φ₀‖ = 1),
      ¬ Tendsto (fun n : ℕ =>
          (dtqwRealMeasure (fun _ _ => ftdCoin (r n) (hr₀ n) (hr₁ n)) φ₀ hφ n).real {(0 : ℝ)})
        atTop (𝓝 1)) ∧
    (let r : ℕ → ℝ := ftdCrossoverSeq (1 / 2) 2
     (∀ n, 0 < r n) ∧ (∀ n, r n ≤ 1) ∧
       (∀ {n : ℕ}, n ≠ 0 → Real.sqrt (r n) = (1 / 2) / (n : ℝ) ^ (2 : ℝ)) ∧
       Tendsto r atTop (𝓝 0) ∧
       ¬ Tendsto (fun n : ℕ =>
           (dtqwRealMeasure (fun _ _ => ftdCoin (r n)
             (ftdCrossoverSeq_nonneg _ _ n)
             (ftdCrossoverSeq_le_one (by norm_num) (by norm_num) (by norm_num) n))
             ketL norm_ketL n).real {(0 : ℝ)}) atTop (𝓝 1) ∧
       Tendsto (fun m : ℕ =>
           (dtqwRealMeasure (fun _ _ => ftdCoin (r (2 * m + 1))
             (ftdCrossoverSeq_nonneg _ _ _)
             (ftdCrossoverSeq_le_one (by norm_num) (by norm_num) (by norm_num) _))
             ketL norm_ketL (2 * m + 1)).real {(1 : ℝ)}) atTop (𝓝 1) ∧
       Tendsto (fun m : ℕ =>
           (dtqwRealMeasure (fun _ _ => ftdCoin (r (2 * m))
             (ftdCrossoverSeq_nonneg _ _ _)
             (ftdCrossoverSeq_le_one (by norm_num) (by norm_num) (by norm_num) _))
             ketL norm_ketL (2 * m)).real {(1 : ℝ)}) atTop (𝓝 0)) := by
  refine ⟨fun r hr₀ hr₁ φ₀ hφ hconv => ?_, ?_⟩
  · have hodd_tend : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm => by omega⟩
    have hodd := hconv.comp hodd_tend
    have hz : (fun m : ℕ =>
        (dtqwRealMeasure (fun _ _ => ftdCoin (r (2 * m + 1)) (hr₀ _) (hr₁ _)) φ₀ hφ
          (2 * m + 1)).real {(0 : ℝ)}) = fun _ => 0 :=
      funext fun m => ftd_dq_to_cq_alpha_gt_one_odd_zero (hr₀ _) (hr₁ _) φ₀ hφ m
    have hodd' : Tendsto (fun m : ℕ =>
        (dtqwRealMeasure (fun _ _ => ftdCoin (r (2 * m + 1)) (hr₀ _) (hr₁ _)) φ₀ hφ
          (2 * m + 1)).real {(0 : ℝ)}) atTop (𝓝 1) := hodd
    have hlim0 : Tendsto (fun m : ℕ =>
        (dtqwRealMeasure (fun _ _ => ftdCoin (r (2 * m + 1)) (hr₀ _) (hr₁ _)) φ₀ hφ
          (2 * m + 1)).real {(0 : ℝ)}) atTop (𝓝 0) := by
      rw [hz]; exact tendsto_const_nhds
    exact zero_ne_one (tendsto_nhds_unique hlim0 hodd')
  · intro r
    have hr₀ (n : ℕ) : 0 ≤ r n := ftdCrossoverSeq_nonneg _ _ n
    have hr₁ (n : ℕ) : r n ≤ 1 := ftdCrossoverSeq_le_one (by norm_num) (by norm_num) (by norm_num) n
    have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 : ℝ) * Real.sqrt (r n)) atTop (𝓝 (1 / 2)) := by
      dsimp only [r]
      simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
        tendsto_ftdCrossoverSeq (1 / 2) (2 : ℝ)
    have hzero : Tendsto r atTop (𝓝 0) := by
      have hsq : Tendsto (fun n : ℕ => Real.sqrt (r n)) atTop (𝓝 0) := by
        have h := hlim.mul ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp
          tendsto_natCast_atTop_atTop)
        rw [mul_zero] at h
        refine h.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun n hn => ?_)
        have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        dsimp only [Function.comp_apply]
        rw [mul_right_comm, ← Real.rpow_add hnp, add_neg_cancel, Real.rpow_zero, one_mul]
      simpa [Real.sq_sqrt (hr₀ _)] using hsq.pow 2
    have heven := (ftd_dq_to_cq_alpha_gt_one_even hr₀ hr₁ (by norm_num : (1 : ℝ) < 2)
      hlim ketL norm_ketL).1 1
    have hodd := (ftd_dq_to_cq_alpha_gt_one_odd hr₀ hr₁ (by norm_num : (1 : ℝ) < 2)
      hlim ketL norm_ketL).1 1
    simp only [one_ne_zero, ↓reduceIte, Int.cast_one] at heven
    rw [ftdOddLimitMeasure_singleton_int, Int.cast_one] at hodd
    simp only [↓reduceIte, ketL_zero, norm_one, one_pow] at hodd
    refine ⟨fun n => ftdCrossoverSeq_pos (by norm_num) 2 n, hr₁,
      fun {n} hn => sqrt_ftdCrossoverSeq_eq (by norm_num) hn, hzero, fun hc => ?_, hodd, heven⟩
    have hodd_tend : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm => by omega⟩
    have hsub := hc.comp hodd_tend
    have hz : (fun m : ℕ =>
        (dtqwRealMeasure (fun _ _ => ftdCoin (r (2 * m + 1)) (hr₀ _) (hr₁ _)) ketL norm_ketL
          (2 * m + 1)).real {(0 : ℝ)}) = fun _ => 0 :=
      funext fun m => ftd_dq_to_cq_alpha_gt_one_odd_zero (hr₀ _) (hr₁ _) ketL norm_ketL m
    have hsub' : Tendsto (fun m : ℕ =>
        (dtqwRealMeasure (fun _ _ => ftdCoin (r (2 * m + 1)) (hr₀ _) (hr₁ _)) ketL norm_ketL
          (2 * m + 1)).real {(0 : ℝ)}) atTop (𝓝 1) := hsub
    have h0 : Tendsto (fun m : ℕ =>
        (dtqwRealMeasure (fun _ _ => ftdCoin (r (2 * m + 1)) (hr₀ _) (hr₁ _)) ketL norm_ketL
          (2 * m + 1)).real {(0 : ℝ)}) atTop (𝓝 0) := by
      rw [hz]; exact tendsto_const_nhds
    exact zero_ne_one (tendsto_nhds_unique h0 hsub')

/-- **Corollary 5.5 (Equations (71)–(73), `shikano3.tex:789-814`)**: full four-regime crossover for
`√r(n) = r₀ / n^α` (`0 < r₀ < 1`, `α ≥ 0`), unifying `α = 0` (`K(r₀)`), `0 < α < 1` (`A^{φ₀}(r₀)`),
`α = 1` (Kamakura Bessel kernel), and the repaired even/odd localization for `α > 1`. -/
theorem ftd_dq_to_cq_crossover {r₀ α : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < 1)
    (hα : 0 ≤ α) (φ₀ : CoinState) (hφ : ‖φ₀‖ = 1) :
    let r := ftdCrossoverSeq r₀ α
    let hr₀ := ftdCrossoverSeq_nonneg r₀ α
    let hr₁ := ftdCrossoverSeq_le_one hr₀_pos.le hr₀_lt.le hα
    let C₀ := ftdCoin (r₀ ^ 2) (sq_nonneg r₀) (by nlinarith)
    (∀ {n : ℕ}, n ≠ 0 → Real.sqrt (r n) = r₀ / (n : ℝ) ^ α) ∧
    (α = 0 →
      let _ := isProbabilityMeasure_konnoMeasure hr₀_pos hr₀_lt
        (abs_konnoCoinBias_ftdCoin_le hr₀_pos hr₀_lt φ₀ hφ)
      Tendsto (fun n : ℕ =>
          let : IsProbabilityMeasure
              ((dtqwRealMeasure (fun _ _ => ftdCoin (r n) (hr₀ n) (hr₁ n)) φ₀ hφ n).map
                (· / (n : ℝ) ^ (1 - α))) :=
            (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
          ((dtqwRealMeasure (fun _ _ => ftdCoin (r n) (hr₀ n) (hr₁ n)) φ₀ hφ n).map
            (· / (n : ℝ) ^ (1 - α))).toProbabilityMeasure)
        atTop (𝓝 (konnoMeasure r₀ (konnoCoinBias C₀ φ₀)).toProbabilityMeasure)) ∧
    (0 < α → α < 1 →
      let _ := isProbabilityMeasure_biasedArcsineMeasure r₀ (abs_ftdCoinArcsineBias_le_one hφ)
      Tendsto (fun n : ℕ =>
          let : IsProbabilityMeasure
              ((dtqwRealMeasure (fun _ _ => ftdCoin (r n) (hr₀ n) (hr₁ n)) φ₀ hφ n).map
                (· / (n : ℝ) ^ (1 - α))) :=
            (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
          ((dtqwRealMeasure (fun _ _ => ftdCoin (r n) (hr₀ n) (hr₁ n)) φ₀ hφ n).map
            (· / (n : ℝ) ^ (1 - α))).toProbabilityMeasure)
        atTop (𝓝 (biasedArcsineMeasure r₀ (ftdCoinArcsineBias φ₀)).toProbabilityMeasure)) ∧
    (α = 1 → ∀ x : ℤ,
      Tendsto (fun n : ℕ =>
          (dtqwRealMeasure (fun _ _ => ftdCoin (r n) (hr₀ n) (hr₁ n)) φ₀ hφ n).real {(x : ℝ)} -
            ((1 + (-1 : ℝ) ^ ((n : ℤ) + x)) / 2) * kamakuraKernel (φ₀ 0) (φ₀ 1) x r₀)
        atTop (𝓝 0)) ∧
    (1 < α →
      (∀ x : ℤ, Tendsto (fun m : ℕ =>
          (dtqwRealMeasure (fun _ _ => ftdCoin (r (2 * m)) (hr₀ _) (hr₁ _)) φ₀ hφ
            (2 * m)).real {(x : ℝ)}) atTop (𝓝 (if x = 0 then 1 else 0))) ∧
      (∀ x : ℤ, Tendsto (fun m : ℕ =>
          (dtqwRealMeasure (fun _ _ => ftdCoin (r (2 * m + 1)) (hr₀ _) (hr₁ _)) φ₀ hφ
            (2 * m + 1)).real {(x : ℝ)}) atTop (𝓝 ((ftdOddLimitMeasure φ₀).real {(x : ℝ)})))) := by
  intro r hr₀ hr₁ C₀
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ α * Real.sqrt (r n)) atTop (𝓝 r₀) := by
    simpa [abs_of_pos hr₀_pos] using tendsto_ftdCrossoverSeq r₀ α
  refine ⟨fun {n} hn => sqrt_ftdCrossoverSeq_eq hr₀_pos.le hn, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
    intro τ
    have h0 := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp
      (ftd_dq_to_cq_alpha_zero hr₀_pos hr₀_lt φ₀ hφ).2.2 τ
    dsimp only [r, hr₀, hr₁, C₀]
    simpa only [Measure.coe_toProbabilityMeasure, ProbabilityMeasure.coe_mk, sub_zero,
      Real.rpow_one] using h0
  · intro hα₀ hα₁
    exact (ftd_dq_to_cq_alpha_between hr₀ hr₁ hα₀ hα₁ hr₀_pos hlim φ₀ hφ).1
  · rintro rfl x
    exact ftd_dq_to_cq_alpha_one hr₀ hr₁ (by simpa [Real.rpow_one] using hlim) φ₀ hφ x
  · intro hα₁
    exact ⟨(ftd_dq_to_cq_alpha_gt_one_even hr₀ hr₁ hα₁ hlim φ₀ hφ).1,
      (ftd_dq_to_cq_alpha_gt_one_odd hr₀ hr₁ hα₁ hlim φ₀ hφ).1⟩

end Papers.arxiv_1307_3384
