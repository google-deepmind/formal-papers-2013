module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongpeng Wu, Chengshan Xiao, Xiqi Gao, John
   D. Matyjas, Zhi Ding, "Linear Precoder Design for MIMO Interference Channels with
   Finite-Alphabet Signaling", arXiv:1307.4815 (v1), https://arxiv.org/abs/1307.4815, DOI:
   https://doi.org/10.1109/TCOMM.2013.072213.130132. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1307_4815.Optimization

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Iterative Gradient Ascent with Armijo Backtracking and Power Projection (Algorithm 1)

This module formalizes **Algorithm 1** (`\label{Gradient_IA}`, Section III-C) from Yongpeng Wu,
Chengshan Xiao, Xiqi Gao, John D. Matyjas, and Zhi Ding, *Linear Precoder Design for MIMO
Interference Channels with Finite-Alphabet Signaling*, `arXiv:1307.4815v1`, proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_1307_4815.powerProject`: Step 8 radial Frobenius-norm projection onto the
  per-user power ball `frobeniusNormSq M ≤ P j`, with `frobeniusNormSq_powerProject_le`,
  `frobeniusNormSq_powerProject_eq_of_lt`, `powerProject_eq_self_of_le`, and
  `isPowerFeasible_update_powerProject`.
- `Papers.arxiv_1307_4815.algCandidate`, `Papers.arxiv_1307_4815.exists_algBacktrackNat`,
  `Papers.arxiv_1307_4815.algBacktrackStepIdx`, `Papers.arxiv_1307_4815.algUserStep`:
  Steps 5–10 single-user Armijo backtracking update with Footnote 2 early-exit threshold
  `cMin > 0` and repaired conjugate Wirtinger gradient `finiteWSRGrad`, together with feasibility
  preservation (`isPowerFeasible_algUserStep`), monotonicity (`finiteWSR_le_algUserStep`), strict
  step-or-exit dichotomy (`algUserStep_eq_self_or_strictAscent`), and strict interior ascent
  (`exists_strictInterior_armijo`).
- `Papers.arxiv_1307_4815.algOuterStep`, `Papers.arxiv_1307_4815.algIter`: full Gauss–Seidel
  user sweep over `Fin K` and outer iteration sequence, with feasibility invariance
  (`isPowerFeasible_algIter`), WSR monotonicity (`monotone_finiteWSR_algIter`), constellation
  upper bound (`finiteWSR_le_upperBound`, `finiteWSR_le_sum_mul_logb`), WSR sequence convergence
  (`tendsto_finiteWSR_algIter`), and subsequence convergence to a feasible limit profile
  (`exists_subseq_algIter_converges_of_tendsto`, `exists_subseq_algIter_converges`).

## Source correspondence

In `LPIC_double_column_final_arxiv.tex` (`arXiv:1307.4815v1`):
- Section III-C (`\label{Gradient_IA}`, Footnote 2, Steps 1–12, and the convergence discussion
  immediately following Algorithm 1).

## Formalization Notes

See `README.md#formalization-notes`:
- Step 4 of Algorithm 1 misprints $\mathbf{H}_i^H$ in place of $\mathbf{H}_{ij}^H$; here
  `algCandidate` and `algUserStep` use the exact Wirtinger gradient `finiteWSRGrad`.
- Step 11 of Algorithm 1 writes `If j ≤ K, j := j + 1`, which would overshoot `K` by one; here
  `algOuterStep` folds over `List.finRange K`.
- Algorithm 1 describes the method as "gradient descent" while maximizing `finiteWSR` via gradient
  ascent `G_j + t ∇_{G_j} R_{wsum,finite}` with Armijo sufficient ascent in Steps 7 and 10.
-/

public section

open Filter MeasureTheory Real Matrix
open scoped BigOperators Matrix ComplexOrder Topology ContDiff

namespace Papers.arxiv_1307_4815

/-! ### 1. Step 8 Radial Power Projection -/

section PowerProjection

variable {K : ℕ} {Nt : Fin K → ℕ}

/-- Radial Frobenius-norm projection of a precoding matrix `M` onto the per-user power ball
`{A | frobeniusNormSq A ≤ P j}` (Step 8 of Algorithm 1). -/
noncomputable def powerProject (P : Fin K → ℝ) (j : Fin K)
    (M : Matrix (Fin (Nt j)) (Fin (Nt j)) ℂ) : Matrix (Fin (Nt j)) (Fin (Nt j)) ℂ :=
  if P j < frobeniusNormSq M then
    ((Real.sqrt (P j / frobeniusNormSq M) : ℝ) : ℂ) • M
  else M

theorem powerProject_def (P : Fin K → ℝ) (j : Fin K)
    (M : Matrix (Fin (Nt j)) (Fin (Nt j)) ℂ) :
    powerProject P j M =
      if P j < frobeniusNormSq M then
        ((Real.sqrt (P j / frobeniusNormSq M) : ℝ) : ℂ) • M
      else M := by
  rfl

/-- When `0 ≤ P j` and `P j < frobeniusNormSq M`, radial projection scales `M` onto the exact
power sphere `frobeniusNormSq (powerProject P j M) = P j`. -/
theorem frobeniusNormSq_powerProject_eq_of_lt {P : Fin K → ℝ} {j : Fin K}
    {M : Matrix (Fin (Nt j)) (Fin (Nt j)) ℂ} (hPj : 0 ≤ P j)
    (hlt : P j < frobeniusNormSq M) :
    frobeniusNormSq (powerProject P j M) = P j := by
  rw [powerProject_def]
  split_ifs
  have hM : 0 < frobeniusNormSq M := lt_of_le_of_lt hPj hlt
  rw [frobeniusNormSq_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (div_nonneg hPj hM.le),
    div_mul_cancel₀ _ hM.ne']

/-- When `frobeniusNormSq M ≤ P j`, radial projection acts as the identity. -/
theorem powerProject_eq_self_of_le {P : Fin K → ℝ} {j : Fin K}
    {M : Matrix (Fin (Nt j)) (Fin (Nt j)) ℂ} (hle : frobeniusNormSq M ≤ P j) :
    powerProject P j M = M := by
  rw [powerProject_def]
  split_ifs with hlt
  · exact absurd hlt (not_lt.mpr hle)
  · rfl

/-- Radial projection always enforces `frobeniusNormSq (powerProject P j M) ≤ P j` whenever
`0 ≤ P j`. -/
theorem frobeniusNormSq_powerProject_le {P : Fin K → ℝ} {j : Fin K} (hPj : 0 ≤ P j)
    (M : Matrix (Fin (Nt j)) (Fin (Nt j)) ℂ) :
    frobeniusNormSq (powerProject P j M) ≤ P j := by
  by_cases hlt : P j < frobeniusNormSq M
  · exact (frobeniusNormSq_powerProject_eq_of_lt hPj hlt).le
  · rw [powerProject_eq_self_of_le (not_lt.mp hlt)]
    exact not_lt.mp hlt

/-- Updating user `j`'s precoder via `powerProject P j M` preserves `IsPowerFeasible P`. -/
theorem isPowerFeasible_update_powerProject {P : Fin K → ℝ} {G : PrecoderProfile K Nt}
    (hG : IsPowerFeasible P G) {j : Fin K} (hPj : 0 ≤ P j)
    (M : Matrix (Fin (Nt j)) (Fin (Nt j)) ℂ) :
    IsPowerFeasible P (Function.update G j (powerProject P j M)) := by
  rw [isPowerFeasible_iff] at hG ⊢
  intro i
  by_cases hi : i = j
  · subst hi
    rw [Function.update_self]
    exact frobeniusNormSq_powerProject_le hPj M
  · rw [Function.update_of_ne hi]
    exact hG i

end PowerProjection

/-! ### 2. Single-User Armijo Backtracking Update (Steps 5–10) -/

section SingleUserStep

variable {K : ℕ} {Nt Nr : Fin K → ℕ}

/-- Projected gradient-ascent candidate profile for user `j` at step size `t` (Steps 7–8 of
Algorithm 1). -/
noncomputable def algCandidate (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (μ P : Fin K → ℝ) (σSq : ℝ) (G : PrecoderProfile K Nt) (j : Fin K) (t : ℝ) :
    PrecoderProfile K Nt :=
  Function.update G j
    (powerProject P j (G j + (t : ℂ) • finiteWSRGrad ch fc μ G σSq j))

theorem algCandidate_def (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (μ P : Fin K → ℝ) (σSq : ℝ) (G : PrecoderProfile K Nt) (j : Fin K) (t : ℝ) :
    algCandidate ch fc μ P σSq G j t =
      Function.update G j
        (powerProject P j (G j + (t : ℂ) • finiteWSRGrad ch fc μ G σSq j)) := by
  rfl

/-- Every projected gradient-ascent candidate preserves `IsPowerFeasible P` when `0 ≤ P j`. -/
theorem isPowerFeasible_algCandidate (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (μ : Fin K → ℝ) {P : Fin K → ℝ} (σSq : ℝ)
    {G : PrecoderProfile K Nt} (hG : IsPowerFeasible P G) {j : Fin K} (hPj : 0 ≤ P j)
    (t : ℝ) :
    IsPowerFeasible P (algCandidate ch fc μ P σSq G j t) := by
  rw [algCandidate_def]
  exact isPowerFeasible_update_powerProject hG hPj _

/-- Backtracking termination witness for Steps 6–10: whenever `0 < β < 1` and `0 < cMin`, there
exists `m : ℕ` at which either the Step 6 early-exit threshold triggers (`c ≤ cMin`) or Step 10
Armijo sufficient ascent holds. -/
theorem exists_algBacktrackNat (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (μ P : Fin K → ℝ) (σSq α : ℝ) {β cMin : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hcMin : 0 < cMin)
    (G : PrecoderProfile K Nt) (j : Fin K) :
    ∃ m : ℕ,
      α * β ^ m * frobeniusNormSq (finiteWSRGrad ch fc μ G σSq j) ≤ cMin ∨
        finiteWSR ch fc μ G σSq +
            α * β ^ m * frobeniusNormSq (finiteWSRGrad ch fc μ G σSq j) ≤
          finiteWSR ch fc μ (algCandidate ch fc μ P σSq G j (β ^ m)) σSq := by
  have htend : Tendsto
      (fun m : ℕ ↦ α * β ^ m * frobeniusNormSq (finiteWSRGrad ch fc μ G σSq j))
      atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      ((tendsto_const_nhds (x := α)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1)).mul tendsto_const_nhds
  obtain ⟨m, hm⟩ := (htend.eventually (Iio_mem_nhds hcMin)).exists
  exact ⟨m, Or.inl hm.le⟩

/-- Minimal backtracking exponent `m* : ℕ` selected by Steps 5–10 of Algorithm 1 (with `0` outside
the valid parameter regime `0 < β < 1`, `0 < cMin`). -/
noncomputable def algBacktrackStepIdx (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (μ P : Fin K → ℝ) (σSq α β cMin : ℝ)
    (G : PrecoderProfile K Nt) (j : Fin K) : ℕ :=
  let _ := Classical.propDecidable
  if h : 0 < β ∧ β < 1 ∧ 0 < cMin then
    Nat.find (exists_algBacktrackNat ch fc μ P σSq α h.1 h.2.1 h.2.2 G j)
  else 0

theorem algBacktrackStepIdx_def (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (μ P : Fin K → ℝ) (σSq α β cMin : ℝ)
    (G : PrecoderProfile K Nt) (j : Fin K) :
    algBacktrackStepIdx ch fc μ P σSq α β cMin G j =
      let _ := Classical.propDecidable
      if h : 0 < β ∧ β < 1 ∧ 0 < cMin then
        Nat.find (exists_algBacktrackNat ch fc μ P σSq α h.1 h.2.1 h.2.2 G j)
      else 0 := by
  rfl

/-- Characterization of `algBacktrackStepIdx` in the valid parameter regime `0 < β < 1`,
`0 < cMin`: either Step 6 early-exit triggers or Armijo sufficient ascent holds at `β ^ m*`. -/
theorem algBacktrackStepIdx_spec (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (μ P : Fin K → ℝ) (σSq α : ℝ) {β cMin : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hcMin : 0 < cMin)
    (G : PrecoderProfile K Nt) (j : Fin K) :
    let m := algBacktrackStepIdx ch fc μ P σSq α β cMin G j
    α * β ^ m * frobeniusNormSq (finiteWSRGrad ch fc μ G σSq j) ≤ cMin ∨
      finiteWSR ch fc μ G σSq +
          α * β ^ m * frobeniusNormSq (finiteWSRGrad ch fc μ G σSq j) ≤
        finiteWSR ch fc μ (algCandidate ch fc μ P σSq G j (β ^ m)) σSq := by
  have _hcond : 0 < β ∧ β < 1 ∧ 0 < cMin := ⟨hβ0, hβ1, hcMin⟩
  dsimp only
  rw [algBacktrackStepIdx_def]
  dsimp only
  split_ifs
  exact @Nat.find_spec _ (fun _ ↦ Classical.propDecidable _)
    (exists_algBacktrackNat ch fc μ P σSq α hβ0 hβ1 hcMin G j)

/-- Minimality of `algBacktrackStepIdx`: if any `m : ℕ` satisfies the Step 6 or Step 10 stopping
condition, then `algBacktrackStepIdx ... ≤ m`. -/
theorem algBacktrackStepIdx_le_of_spec (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (μ P : Fin K → ℝ) (σSq α : ℝ) {β cMin : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hcMin : 0 < cMin)
    (G : PrecoderProfile K Nt) (j : Fin K) {m : ℕ}
    (hm : α * β ^ m * frobeniusNormSq (finiteWSRGrad ch fc μ G σSq j) ≤ cMin ∨
      finiteWSR ch fc μ G σSq +
          α * β ^ m * frobeniusNormSq (finiteWSRGrad ch fc μ G σSq j) ≤
        finiteWSR ch fc μ (algCandidate ch fc μ P σSq G j (β ^ m)) σSq) :
    algBacktrackStepIdx ch fc μ P σSq α β cMin G j ≤ m := by
  have _hcond : 0 < β ∧ β < 1 ∧ 0 < cMin := ⟨hβ0, hβ1, hcMin⟩
  rw [algBacktrackStepIdx_def]
  dsimp only
  split_ifs
  exact @Nat.find_min' _ (fun _ ↦ Classical.propDecidable _)
    (exists_algBacktrackNat ch fc μ P σSq α hβ0 hβ1 hcMin G j) m hm

/-- Single-user update of Algorithm 1 (Steps 5–10): leaves `G` unchanged if the Step 6 early-exit
threshold `c ≤ cMin` triggers first, and otherwise accepts `algCandidate ... (β ^ m*)`. -/
noncomputable def algUserStep (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (μ P : Fin K → ℝ) (σSq α β cMin : ℝ) (G : PrecoderProfile K Nt) (j : Fin K) :
    PrecoderProfile K Nt :=
  let m := algBacktrackStepIdx ch fc μ P σSq α β cMin G j
  if α * β ^ m * frobeniusNormSq (finiteWSRGrad ch fc μ G σSq j) ≤ cMin then G
  else algCandidate ch fc μ P σSq G j (β ^ m)

theorem algUserStep_def (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (μ P : Fin K → ℝ) (σSq α β cMin : ℝ) (G : PrecoderProfile K Nt) (j : Fin K) :
    algUserStep ch fc μ P σSq α β cMin G j =
      let m := algBacktrackStepIdx ch fc μ P σSq α β cMin G j
      if α * β ^ m * frobeniusNormSq (finiteWSRGrad ch fc μ G σSq j) ≤ cMin then G
      else algCandidate ch fc μ P σSq G j (β ^ m) := by
  rfl

/-- Single-user update `algUserStep` preserves `IsPowerFeasible P` whenever `0 ≤ P j`. -/
theorem isPowerFeasible_algUserStep (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (μ : Fin K → ℝ) {P : Fin K → ℝ}
    (σSq α β cMin : ℝ) {G : PrecoderProfile K Nt} (hG : IsPowerFeasible P G)
    {j : Fin K} (hPj : 0 ≤ P j) :
    IsPowerFeasible P (algUserStep ch fc μ P σSq α β cMin G j) := by
  rw [algUserStep_def]
  dsimp only
  split_ifs
  · exact hG
  · exact isPowerFeasible_algCandidate ch fc μ σSq hG hPj _

/-- Dichotomy for `algUserStep`: either Step 6 early-exit leaves `G` unchanged, or the accepted
projected candidate yields a strict ascent exceeding `cMin`. -/
theorem algUserStep_eq_self_or_strictAscent (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (μ P : Fin K → ℝ) (σSq α : ℝ) {β cMin : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hcMin : 0 < cMin)
    (G : PrecoderProfile K Nt) (j : Fin K) :
    algUserStep ch fc μ P σSq α β cMin G j = G ∨
      finiteWSR ch fc μ G σSq + cMin <
        finiteWSR ch fc μ (algUserStep ch fc μ P σSq α β cMin G j) σSq := by
  have hspec := algBacktrackStepIdx_spec ch fc μ P σSq α hβ0 hβ1 hcMin G j
  rw [algUserStep_def]
  dsimp only
  split_ifs with hc
  · exact Or.inl rfl
  · refine Or.inr ?_
    have harm := hspec.resolve_left hc
    have hc_lt : cMin <
        α * β ^ algBacktrackStepIdx ch fc μ P σSq α β cMin G j *
          frobeniusNormSq (finiteWSRGrad ch fc μ G σSq j) := not_le.mp hc
    linarith

/-- Every single-user update `algUserStep` is non-decreasing in `finiteWSR`. -/
theorem finiteWSR_le_algUserStep (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (μ P : Fin K → ℝ) (σSq α : ℝ) {β cMin : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hcMin : 0 < cMin)
    (G : PrecoderProfile K Nt) (j : Fin K) :
    finiteWSR ch fc μ G σSq ≤
      finiteWSR ch fc μ (algUserStep ch fc μ P σSq α β cMin G j) σSq := by
  rcases algUserStep_eq_self_or_strictAscent ch fc μ P σSq α hβ0 hβ1 hcMin G j with
    heq | hlt
  · rw [heq]
  · linarith

section StrictInteriorAscent

open scoped Matrix.Norms.Elementwise

private theorem update_add_smul_eq (G : PrecoderProfile K Nt) (j : Fin K)
    (M : Matrix (Fin (Nt j)) (Fin (Nt j)) ℂ) (t : ℝ) :
    Function.update G j (G j + (t : ℂ) • M) =
      G + t • (Pi.single j M : PrecoderProfile K Nt) := by
  ext i r c
  by_cases hi : i = j
  · subst hi
    simp [Complex.real_smul]
  · simp [Function.update_of_ne hi, Pi.single_eq_of_ne hi]

/-- **Strict interior ascent theorem**: at an interior feasible profile
(`frobeniusNormSq (G j) < P j`) with nonzero user gradient `finiteWSRGrad ch fc μ G σSq j ≠ 0`,
`0 < σSq`, `0 < α < 2` (covering `α ∈ (0, 0.5)`), and `0 < β < 1`, Armijo sufficient ascent holds
strictly without power projection at `t = β ^ m₀` for sufficiently large `m₀ : ℕ`, and hence
`algUserStep` achieves strict ascent for every sufficiently small threshold `cMin > 0`. -/
theorem exists_strictInterior_armijo {σSq : ℝ} (hσ : 0 < σSq)
    (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt) (μ P : Fin K → ℝ)
    {α β : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hβ0 : 0 < β) (hβ1 : β < 1)
    {G : PrecoderProfile K Nt} {j : Fin K}
    (hint : frobeniusNormSq (G j) < P j)
    (hgrad : finiteWSRGrad ch fc μ G σSq j ≠ 0) :
    (∃ m₀ : ℕ,
        frobeniusNormSq (G j + ((β ^ m₀ : ℝ) : ℂ) • finiteWSRGrad ch fc μ G σSq j) < P j ∧
        finiteWSR ch fc μ G σSq +
            α * β ^ m₀ * frobeniusNormSq (finiteWSRGrad ch fc μ G σSq j) <
          finiteWSR ch fc μ (algCandidate ch fc μ P σSq G j (β ^ m₀)) σSq) ∧
      ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ cMin : ℝ, 0 < cMin → cMin ≤ c₀ →
        finiteWSR ch fc μ G σSq + cMin <
          finiteWSR ch fc μ (algUserStep ch fc μ P σSq α β cMin G j) σSq := by
  set grad := finiteWSRGrad ch fc μ G σSq j
  set gSq := frobeniusNormSq grad
  have hgSq_pos : 0 < gSq :=
    lt_of_le_of_ne (frobeniusNormSq_nonneg grad)
      (Ne.symm (mt frobeniusNormSq_eq_zero_iff.mp hgrad))
  let γ : ℝ → PrecoderProfile K Nt := fun t ↦ Function.update G j (G j + (t : ℂ) • grad)
  have hγ_eq : γ = fun t ↦ G + t • (Pi.single j grad : PrecoderProfile K Nt) :=
    funext fun t ↦ update_add_smul_eq G j grad t
  have hγ_zero : γ 0 = G := by simp [hγ_eq]
  have hf_deriv : HasDerivAt (fun t : ℝ ↦ finiteWSR ch fc μ (γ t) σSq)
      (2 * gSq) 0 := by
    have hγ_deriv := (((hasDerivAt_id' (0 : ℝ)).smul_const
      (Pi.single j grad : PrecoderProfile K Nt)).const_add G).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ update_add_smul_eq G j grad t)
    have hcomp := (hasFDerivAt_finiteWSR hσ ch fc μ G).comp_hasDerivAt_of_eq (0 : ℝ) hγ_deriv
      hγ_zero.symm
    have hval : (frobeniusGradCLM (finiteWSRGrad ch fc μ G σSq))
        (Pi.single j grad : PrecoderProfile K Nt) = 2 * gSq := by
      rw [frobeniusGradCLM_eval_single, ← frobeniusNormSq_eq_re_trace_conjTranspose_mul]
    rw [← hval]
    exact hcomp.congr_deriv (by rw [one_smul]; rfl)
  have hslope := hf_deriv.tendsto_slope
  have hε : 0 < (2 - α) * gSq := mul_pos (sub_pos.mpr hα2) hgSq_pos
  obtain ⟨δ₁, hδ₁, hslope_bd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope ((2 - α) * gSq) hε
  have hcont_norm : Continuous (fun t : ℝ ↦ frobeniusNormSq ((γ t) j)) :=
    (contDiff_frobeniusNormSq j).continuous.comp
      (by rw [hγ_eq]; exact continuous_const.add (continuous_id.smul continuous_const))
  have hnorm_zero : frobeniusNormSq ((γ 0) j) < P j := by
    simpa [hγ_zero] using hint
  obtain ⟨δ₂, hδ₂, hnorm_bd⟩ :=
    Metric.mem_nhds_iff.mp ((hcont_norm.continuousAt).eventually (Iio_mem_nhds hnorm_zero))
  have htend_pow : Tendsto (fun m : ℕ ↦ β ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1
  obtain ⟨m₀, hm₀⟩ := (htend_pow.eventually (Iio_mem_nhds (lt_min hδ₁ hδ₂))).exists
  have ht₀_pos : 0 < β ^ m₀ := pow_pos hβ0 m₀
  have ht₀_lt1 : β ^ m₀ < δ₁ := lt_of_lt_of_le hm₀ (min_le_left _ _)
  have ht₀_lt2 : β ^ m₀ < δ₂ := lt_of_lt_of_le hm₀ (min_le_right _ _)
  have hnorm_lt : frobeniusNormSq (G j + ((β ^ m₀ : ℝ) : ℂ) • grad) < P j := by
    have hmem : β ^ m₀ ∈ Metric.ball (0 : ℝ) δ₂ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
      exact ht₀_lt2
    have hball : frobeniusNormSq ((γ (β ^ m₀)) j) < P j := hnorm_bd hmem
    simpa only [γ, Function.update_self] using hball
  have hcand_eq : algCandidate ch fc μ P σSq G j (β ^ m₀) = γ (β ^ m₀) := by
    rw [algCandidate_def]
    exact congrArg (Function.update G j) (powerProject_eq_self_of_le hnorm_lt.le)
  have hdist_slope : dist (slope (fun t ↦ finiteWSR ch fc μ (γ t) σSq) 0 (β ^ m₀)) (2 * gSq) <
      (2 - α) * gSq := by
    apply hslope_bd ht₀_pos.ne'
    rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
    exact ht₀_lt1
  have hslope_gt : α * gSq <
      (finiteWSR ch fc μ (γ (β ^ m₀)) σSq - finiteWSR ch fc μ G σSq) / (β ^ m₀) := by
    rw [Real.dist_eq, abs_lt] at hdist_slope
    have h1 : 2 * gSq - (2 - α) * gSq <
        slope (fun t ↦ finiteWSR ch fc μ (γ t) σSq) 0 (β ^ m₀) := by linarith
    rw [slope_def_field, sub_zero, hγ_zero] at h1
    linarith
  have harm_strict : finiteWSR ch fc μ G σSq + α * β ^ m₀ * gSq <
      finiteWSR ch fc μ (algCandidate ch fc μ P σSq G j (β ^ m₀)) σSq := by
    rw [hcand_eq]
    have hmul := (lt_div_iff₀ ht₀_pos).mp hslope_gt
    linarith
  refine ⟨⟨m₀, hnorm_lt, harm_strict⟩, (1 / 2 : ℝ) * (α * β ^ m₀ * gSq),
    by positivity, fun cMin hcMin hc_le ↦ ?_⟩
  have hcMin_lt : cMin < α * β ^ m₀ * gSq := by
    have hpos : 0 < α * β ^ m₀ * gSq := by positivity
    linarith
  have hm_le : algBacktrackStepIdx ch fc μ P σSq α β cMin G j ≤ m₀ :=
    algBacktrackStepIdx_le_of_spec ch fc μ P σSq α hβ0 hβ1 hcMin G j (Or.inr harm_strict.le)
  have hpow_le : β ^ m₀ ≤ β ^ algBacktrackStepIdx ch fc μ P σSq α β cMin G j :=
    pow_le_pow_of_le_one hβ0.le hβ1.le hm_le
  have hstep_gt : cMin <
      α * β ^ algBacktrackStepIdx ch fc μ P σSq α β cMin G j * gSq := by
    have : α * β ^ m₀ * gSq ≤
        α * β ^ algBacktrackStepIdx ch fc μ P σSq α β cMin G j * gSq := by
      nlinarith
    linarith
  have hspec := algBacktrackStepIdx_spec ch fc μ P σSq α hβ0 hβ1 hcMin G j
  have hnot : ¬ (α * β ^ algBacktrackStepIdx ch fc μ P σSq α β cMin G j * gSq ≤ cMin) :=
    not_le.mpr hstep_gt
  have huser : algUserStep ch fc μ P σSq α β cMin G j =
      algCandidate ch fc μ P σSq G j
        (β ^ algBacktrackStepIdx ch fc μ P σSq α β cMin G j) := by
    rw [algUserStep_def]
    dsimp only
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
  rw [huser]
  linarith [hspec.resolve_left hnot]

end StrictInteriorAscent

end SingleUserStep

/-! ### 3. Full Gauss–Seidel Sweep and Convergence (Steps 3, 11–12) -/

section Convergence

open scoped Matrix.Norms.Elementwise

variable {K : ℕ} {Nt Nr : Fin K → ℕ}

/-- Full Gauss–Seidel outer sweep updating users sequentially over `List.finRange K` (fixing Step
11's `j ≤ K` off-by-one typo to `Fin K`). -/
noncomputable def algOuterStep (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (μ P : Fin K → ℝ) (σSq α β cMin : ℝ) (G : PrecoderProfile K Nt) :
    PrecoderProfile K Nt :=
  (List.finRange K).foldl (algUserStep ch fc μ P σSq α β cMin) G

theorem algOuterStep_def (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (μ P : Fin K → ℝ) (σSq α β cMin : ℝ) (G : PrecoderProfile K Nt) :
    algOuterStep ch fc μ P σSq α β cMin G =
      (List.finRange K).foldl (algUserStep ch fc μ P σSq α β cMin) G := by
  rfl

private theorem foldl_isPowerFeasible (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (μ : Fin K → ℝ) {P : Fin K → ℝ}
    (hP : ∀ j : Fin K, 0 ≤ P j) (σSq α β cMin : ℝ) :
    ∀ (l : List (Fin K)) (G : PrecoderProfile K Nt),
      IsPowerFeasible P G →
      IsPowerFeasible P (l.foldl (algUserStep ch fc μ P σSq α β cMin) G)
  | [], _, hG => hG
  | j :: l, _, hG =>
      foldl_isPowerFeasible ch fc μ hP σSq α β cMin l _
        (isPowerFeasible_algUserStep ch fc μ σSq α β cMin hG (hP j))

/-- A full Gauss–Seidel sweep `algOuterStep` preserves `IsPowerFeasible P` whenever
`∀ j, 0 ≤ P j`. -/
theorem isPowerFeasible_algOuterStep (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (μ : Fin K → ℝ) {P : Fin K → ℝ}
    (hP : ∀ j : Fin K, 0 ≤ P j) (σSq α β cMin : ℝ) {G : PrecoderProfile K Nt}
    (hG : IsPowerFeasible P G) :
    IsPowerFeasible P (algOuterStep ch fc μ P σSq α β cMin G) := by
  rw [algOuterStep_def]
  exact foldl_isPowerFeasible ch fc μ hP σSq α β cMin (List.finRange K) G hG

private theorem finiteWSR_le_foldl (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (μ P : Fin K → ℝ) (σSq α : ℝ) {β cMin : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hcMin : 0 < cMin) :
    ∀ (l : List (Fin K)) (G : PrecoderProfile K Nt),
      finiteWSR ch fc μ G σSq ≤
        finiteWSR ch fc μ (l.foldl (algUserStep ch fc μ P σSq α β cMin) G) σSq
  | [], _ => le_rfl
  | j :: l, G =>
      (finiteWSR_le_algUserStep ch fc μ P σSq α hβ0 hβ1 hcMin G j).trans
        (finiteWSR_le_foldl ch fc μ P σSq α hβ0 hβ1 hcMin l _)

/-- Each full Gauss–Seidel sweep `algOuterStep` is non-decreasing in `finiteWSR`. -/
theorem finiteWSR_le_algOuterStep (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (μ P : Fin K → ℝ) (σSq α : ℝ) {β cMin : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hcMin : 0 < cMin) (G : PrecoderProfile K Nt) :
    finiteWSR ch fc μ G σSq ≤
      finiteWSR ch fc μ (algOuterStep ch fc μ P σSq α β cMin G) σSq := by
  rw [algOuterStep_def]
  exact finiteWSR_le_foldl ch fc μ P σSq α hβ0 hβ1 hcMin (List.finRange K) G

/-- `n`-th outer iterate $\mathbf{G}^{(n)}$ produced by Algorithm 1 from initial precoder profile
`G0`. -/
noncomputable def algIter (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (μ P : Fin K → ℝ) (σSq α β cMin : ℝ) (G0 : PrecoderProfile K Nt) (n : ℕ) :
    PrecoderProfile K Nt :=
  (algOuterStep ch fc μ P σSq α β cMin)^[n] G0

theorem algIter_def (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (μ P : Fin K → ℝ) (σSq α β cMin : ℝ) (G0 : PrecoderProfile K Nt) (n : ℕ) :
    algIter ch fc μ P σSq α β cMin G0 n =
      (algOuterStep ch fc μ P σSq α β cMin)^[n] G0 := by
  rfl

@[simp]
theorem algIter_zero (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (μ P : Fin K → ℝ) (σSq α β cMin : ℝ) (G0 : PrecoderProfile K Nt) :
    algIter ch fc μ P σSq α β cMin G0 0 = G0 := by
  rw [algIter_def, Function.iterate_zero_apply]

@[simp]
theorem algIter_succ (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (μ P : Fin K → ℝ) (σSq α β cMin : ℝ) (G0 : PrecoderProfile K Nt) (n : ℕ) :
    algIter ch fc μ P σSq α β cMin G0 (n + 1) =
      algOuterStep ch fc μ P σSq α β cMin (algIter ch fc μ P σSq α β cMin G0 n) := by
  rw [algIter_def, algIter_def, Function.iterate_succ_apply']

/-- Every iterate `algIter ... G0 n` remains power-feasible whenever `G0` is power-feasible and
`∀ j, 0 ≤ P j`. -/
theorem isPowerFeasible_algIter (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt)
    (μ : Fin K → ℝ) {P : Fin K → ℝ} (hP : ∀ j : Fin K, 0 ≤ P j)
    (σSq α β cMin : ℝ) {G0 : PrecoderProfile K Nt} (hG0 : IsPowerFeasible P G0) (n : ℕ) :
    IsPowerFeasible P (algIter ch fc μ P σSq α β cMin G0 n) := by
  induction n with
  | zero =>
      rw [algIter_zero]
      exact hG0
  | succ n ih =>
      rw [algIter_succ]
      exact isPowerFeasible_algOuterStep ch fc μ hP σSq α β cMin ih

/-- Monotonicity of the weighted sum-rate sequence along `algIter`. -/
theorem monotone_finiteWSR_algIter (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (μ P : Fin K → ℝ) (σSq α : ℝ) {β cMin : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hcMin : 0 < cMin) (G0 : PrecoderProfile K Nt) :
    Monotone (fun n ↦ finiteWSR ch fc μ (algIter ch fc μ P σSq α β cMin G0 n) σSq) :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [algIter_succ]
    exact finiteWSR_le_algOuterStep ch fc μ P σSq α hβ0 hβ1 hcMin _

/-- Uniform finite-alphabet upper bound on `finiteWSR` for arbitrary weights `μ`. -/
theorem finiteWSR_le_upperBound {σSq : ℝ} (hσ : 0 < σSq) (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) (μ : Fin K → ℝ) (G : PrecoderProfile K Nt) :
    finiteWSR ch fc μ G σSq ≤ ∑ j : Fin K, max (μ j) 0 * Real.logb 2 (fc.M j) := by
  rw [finiteWSR_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  calc
    μ j * finiteUserRate ch fc G σSq j
        ≤ max (μ j) 0 * finiteUserRate ch fc G σSq j :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (finiteUserRate_nonneg ch fc G hσ j)
    _ ≤ max (μ j) 0 * Real.logb 2 (fc.M j) :=
          mul_le_mul_of_nonneg_left (finiteUserRate_le_logb_M ch fc G σSq j) (le_max_right _ _)

/-- Constellation capacity upper bound `finiteWSR ch fc μ G σSq ≤ ∑ j, μ j * log₂ (M j)` when
all weights satisfy `0 ≤ μ j`. -/
theorem finiteWSR_le_sum_mul_logb {σSq : ℝ} (hσ : 0 < σSq) (ch : MIMOICChannel K Nt Nr)
    (fc : FiniteConstellation K Nt) {μ : Fin K → ℝ} (hμ : ∀ j : Fin K, 0 ≤ μ j)
    (G : PrecoderProfile K Nt) :
    finiteWSR ch fc μ G σSq ≤ ∑ j : Fin K, μ j * Real.logb 2 (fc.M j) := by
  refine (finiteWSR_le_upperBound hσ ch fc μ G).trans_eq ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [max_eq_left (hμ j)]

/-- Convergence of the monotone bounded WSR sequence generated by Algorithm 1. -/
theorem tendsto_finiteWSR_algIter {σSq : ℝ} (hσ : 0 < σSq)
    (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt) (μ P : Fin K → ℝ)
    (α : ℝ) {β cMin : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hcMin : 0 < cMin)
    (G0 : PrecoderProfile K Nt) :
    ∃ L : ℝ, Tendsto
      (fun n ↦ finiteWSR ch fc μ (algIter ch fc μ P σSq α β cMin G0 n) σSq)
      atTop (𝓝 L) := by
  have hmono := monotone_finiteWSR_algIter ch fc μ P σSq α hβ0 hβ1 hcMin G0
  have hbdd : BddAbove
      (Set.range fun n ↦ finiteWSR ch fc μ (algIter ch fc μ P σSq α β cMin G0 n) σSq) :=
    ⟨∑ j : Fin K, max (μ j) 0 * Real.logb 2 (fc.M j), by
      rintro _ ⟨n, rfl⟩
      exact finiteWSR_le_upperBound hσ ch fc μ _⟩
  exact ⟨_, tendsto_atTop_ciSup hmono hbdd⟩

/-- Subsequence convergence of the Algorithm 1 iterates in `powerFeasibleSet P` whose objective
value equals the sequence limit `L`. -/
theorem exists_subseq_algIter_converges_of_tendsto {σSq : ℝ} (hσ : 0 < σSq)
    (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt) (μ : Fin K → ℝ)
    {P : Fin K → ℝ} (hP : ∀ j : Fin K, 0 ≤ P j) (α β cMin : ℝ)
    {G0 : PrecoderProfile K Nt} (hG0 : IsPowerFeasible P G0) {L : ℝ}
    (hL : Tendsto (fun n ↦ finiteWSR ch fc μ (algIter ch fc μ P σSq α β cMin G0 n) σSq)
      atTop (𝓝 L)) :
    ∃ Gstar ∈ powerFeasibleSet P, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ algIter ch fc μ P σSq α β cMin G0 (φ k)) atTop (𝓝 Gstar) ∧
      finiteWSR ch fc μ Gstar σSq = L := by
  let seq : ℕ → PrecoderSpace K Nt :=
    fun n ↦ (precoderEquiv K Nt).symm (algIter ch fc μ P σSq α β cMin G0 n)
  have hcomp : IsCompact ((precoderEquiv K Nt).symm '' powerFeasibleSet P) :=
    (isCompact_powerFeasibleSet Nt P).image continuous_precoderEquiv_symm
  have hmem : ∀ n : ℕ, seq n ∈ (precoderEquiv K Nt).symm '' powerFeasibleSet P := fun n ↦
    ⟨algIter ch fc μ P σSq α β cMin G0 n,
      mem_powerFeasibleSet_iff.mpr (isPowerFeasible_algIter ch fc μ hP σSq α β cMin hG0 n), rfl⟩
  obtain ⟨vStar, ⟨Gstar, hGstar, rfl⟩, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hmem
  have hlim_G : Tendsto (fun k ↦ algIter ch fc μ P σSq α β cMin G0 (φ k)) atTop (𝓝 Gstar) := by
    have h := continuous_precoderEquiv.continuousAt.tendsto.comp hφ_lim
    simpa only [Function.comp_def, seq, LinearEquiv.apply_symm_apply] using h
  have hcont : Continuous (fun X : PrecoderProfile K Nt ↦ finiteWSR ch fc μ X σSq) :=
    (contDiff_one_finiteWSR hσ ch fc μ).continuous
  have hlim1 : Tendsto
      (fun k ↦ finiteWSR ch fc μ (algIter ch fc μ P σSq α β cMin G0 (φ k)) σSq)
      atTop (𝓝 (finiteWSR ch fc μ Gstar σSq)) :=
    hcont.continuousAt.tendsto.comp hlim_G
  have hlim2 : Tendsto
      (fun k ↦ finiteWSR ch fc μ (algIter ch fc μ P σSq α β cMin G0 (φ k)) σSq)
      atTop (𝓝 L) :=
    hL.comp hφ_mono.tendsto_atTop
  exact ⟨Gstar, hGstar, φ, hφ_mono, hlim_G, tendsto_nhds_unique hlim1 hlim2⟩

/-- Combined convergence of Algorithm 1: from any power-feasible initialization `G0`, the WSR
sequence converges to a finite limit `L` and the iterates admit a convergent subsequence in
`powerFeasibleSet P` achieving `finiteWSR ch fc μ Gstar σSq = L`. -/
theorem exists_subseq_algIter_converges {σSq : ℝ} (hσ : 0 < σSq)
    (ch : MIMOICChannel K Nt Nr) (fc : FiniteConstellation K Nt) (μ : Fin K → ℝ)
    {P : Fin K → ℝ} (hP : ∀ j : Fin K, 0 ≤ P j) (α : ℝ) {β cMin : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hcMin : 0 < cMin)
    {G0 : PrecoderProfile K Nt} (hG0 : IsPowerFeasible P G0) :
    ∃ L : ℝ,
      Tendsto (fun n ↦ finiteWSR ch fc μ (algIter ch fc μ P σSq α β cMin G0 n) σSq)
        atTop (𝓝 L) ∧
      ∃ Gstar ∈ powerFeasibleSet P, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun k ↦ algIter ch fc μ P σSq α β cMin G0 (φ k)) atTop (𝓝 Gstar) ∧
        finiteWSR ch fc μ Gstar σSq = L := by
  obtain ⟨L, hL⟩ := tendsto_finiteWSR_algIter hσ ch fc μ P α hβ0 hβ1 hcMin G0
  exact ⟨L, hL, exists_subseq_algIter_converges_of_tendsto hσ ch fc μ hP α β cMin hG0 hL⟩

end Convergence

end Papers.arxiv_1307_4815
