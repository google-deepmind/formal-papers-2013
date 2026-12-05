module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Damped Duffing Oscillator, Unsymmetric Variant, and Perturbation Scaling Coefficients

This module formalizes the singular slow-fast Hamiltonian analysis for one-dimensional double-well
oscillators, the damped Duffing oscillator of Section 3, the perturbation scaling coefficients in
Table 1, and the unsymmetric Duffing oscillator of Section 6 in Christoffer R. Heckman and
Ira B. Schwartz, *Stochastic switching in slow-fast systems: a large fluctuation approach*
(`arXiv:1307.7581v2`).

## Main declarations

### General 1D double-well slow-fast family
- `Papers.arxiv_1307_7581.slowSystemField`: vector field `(f x + l₁, -f' x * l₁)` of the singular
  slow-fast variational equations.
- `Papers.arxiv_1307_7581.slowHam`: singular slow Hamiltonian `f x * l₁ + l₁ ^ 2 / 2`.
- `Papers.arxiv_1307_7581.hasDerivAt_slowHam_eq_zero`: conservation of `slowHam` along
  solutions of the slow variational equations.
- `Papers.arxiv_1307_7581.slowHam_eq_zero_iff`: factorization of the zero-Hamiltonian locus
  into the deterministic branch `l₁ = 0` and the fluctuation branch `l₁ = -2 * f x`.
- `Papers.arxiv_1307_7581.hasDerivAt_fluctuation_branch`: any solution of `x' = -f(x)` lifts to a
  zero-Hamiltonian solution `(x, -2 * f ∘ x)` of the slow variational system.
- `Papers.arxiv_1307_7581.singularAction_interval_eq`: finite-interval singular action reduction
  to a spatial integral along the fluctuation branch.
- `Papers.arxiv_1307_7581.singularAction_univ_eq`,
  `Papers.arxiv_1307_7581.integrable_singularAction`: integrability and full-line action
  reduction along heteroclinic solutions of `x' = -f(x)`.

### Damped Duffing oscillator (Section 3)
- `Papers.arxiv_1307_7581.duffingF`, `duffingF'`, `duffingF''`: Duffing force `x - x ^ 3` and its
  first two derivatives.
- `Papers.arxiv_1307_7581.slowSystemField_duffing_eq_zero_iff`: complete classification of all
  five equilibria of the Duffing slow system.
- `Papers.arxiv_1307_7581.duffingOptimalX`, `Papers.arxiv_1307_7581.duffingOptimalL1`: explicit
  heteroclinic optimal-path family on the negative branch (`A < 0`), together with ODE
  verification, zero-Hamiltonian property, asymptotic limits at `±∞`, finite-time blow-up for
  `A > 0`, exact singular action `1 / 2` independent of `A`, and the symmetric positive branch.
- `Papers.arxiv_1307_7581.duffingOptimalX_neg_one_zero`, `duffingOptimalX_neg_one_zero_ne_half`,
  `duffingOptimalX_neg_one_zero_sq`: formal verification of the `A = -1` initial value at `t = 0`.

### Unsymmetric Duffing oscillator (Section 6)
- `Papers.arxiv_1307_7581.unsymDuffingF`, `unsymDuffingF'`, `unsymDuffingF''`: unsymmetric force
  `x * (1 + x) * (2 - x)` and its derivatives.
- `Papers.arxiv_1307_7581.unsymDuffingF_eq_zero_iff`: equilibria `{-1, 0, 2}` on `l₁ = 0` with
  stability signs at each equilibrium.
- `Papers.arxiv_1307_7581.unsymDuffing_singularAction_left` and
  `Papers.arxiv_1307_7581.unsymDuffing_singularAction_right`: exact singular actions `5 / 6`
  (escape from `-1` to `0`) and `16 / 3` (escape from `2` to `0`).

### Perturbation scaling coefficients (Table 1)
- `Papers.arxiv_1307_7581.duffingScalingCoeff`: base-10 scaling slope
  `C_S * 100 = (1 / 2 - (1 / 4) * ε ^ 2) / (2 * log 10) * 100`.
- Rigorous interval bounds matching all seven rows of Table 1 (`ε ∈ {0.001, 0.003, 0.01, 0.1,
  0.2, 0.5, 1.0}`).

## Source correspondence

- Eqs. `(22)`–`(23)`, `(24)`–`(27)`, `(28)`–`(29)`, `(30)`, and `(31)` (Section 3,
  `arXiv:1307.7581v2`).
- Table 1 and Eq. `(43)` (Sections 4–5, `arXiv:1307.7581v2`).
- Eqs. `(44)`–`(45)` and the singular leading term `5 / 6` (Section 6, `arXiv:1307.7581v2`).

## Formalization notes

- In Section 3 (`arXiv:1307.7581v2`, immediately before Eq. `(30)`), setting `A = -1` in
  `x(t) = -(1 - A * exp (2 * t)) ^ (-1 / 2)` is described as implying `x(0) = 1 / 2`. Evaluating
  Eq. `(30)` at `t = 0` gives `x(0) = -1 / √2 ≠ 1 / 2` (it is `x(0)^2 = 1 / 2`).
  Witnessed by `duffingOptimalX_neg_one_zero`, `duffingOptimalX_neg_one_zero_ne_half`, and
  `duffingOptimalX_neg_one_zero_sq`.
-/

@[expose] public section

namespace Papers.arxiv_1307_7581

open Filter MeasureTheory Set Topology

/-! ### 1. General 1D Double-Well Slow-Fast Family -/

/-- Vector field `(f x + l₁, -f' x * l₁)` of the singular slow-fast variational system for a
one-dimensional force `f` with derivative `f'`. -/
def slowSystemField (f f' : ℝ → ℝ) (x l₁ : ℝ) : ℝ × ℝ :=
  (f x + l₁, -f' x * l₁)

lemma slowSystemField_def (f f' : ℝ → ℝ) (x l₁ : ℝ) :
    slowSystemField f f' x l₁ = (f x + l₁, -f' x * l₁) := rfl

@[simp, grind =]
lemma slowSystemField_fst (f f' : ℝ → ℝ) (x l₁ : ℝ) :
    (slowSystemField f f' x l₁).1 = f x + l₁ := rfl

@[simp, grind =]
lemma slowSystemField_snd (f f' : ℝ → ℝ) (x l₁ : ℝ) :
    (slowSystemField f f' x l₁).2 = -f' x * l₁ := rfl

/-- Singular slow Hamiltonian `H(x, l₁) = f(x) * l₁ + l₁ ^ 2 / 2` associated with the slow
variational system. -/
noncomputable def slowHam (f : ℝ → ℝ) (x l₁ : ℝ) : ℝ :=
  f x * l₁ + l₁ ^ 2 / 2

lemma slowHam_def (f : ℝ → ℝ) (x l₁ : ℝ) :
    slowHam f x l₁ = f x * l₁ + l₁ ^ 2 / 2 := rfl

@[simp, grind =]
lemma slowHam_zero_right (f : ℝ → ℝ) (x : ℝ) :
    slowHam f x 0 = 0 := by
  simp [slowHam]

lemma slowHam_fluctuation (f : ℝ → ℝ) (x : ℝ) :
    slowHam f x (-2 * f x) = 0 := by
  rw [slowHam_def]
  ring

/-- The zero-Hamiltonian locus of `slowHam f` splits into the deterministic branch `l₁ = 0` and
the fluctuation branch `l₁ = -2 * f x`. -/
theorem slowHam_eq_zero_iff (f : ℝ → ℝ) (x l₁ : ℝ) :
    slowHam f x l₁ = 0 ↔ l₁ = 0 ∨ l₁ = -2 * f x := by
  rw [slowHam_def]
  constructor
  · intro h
    have hfac : l₁ * (2 * f x + l₁) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hl | hl
    · exact Or.inl hl
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> ring

/-- Conservation of the singular slow Hamiltonian along any differentiable trajectory solving the
slow variational equations `x' = f(x) + l₁`, `l₁' = -f'(x) * l₁`. -/
theorem hasDerivAt_slowHam_eq_zero {f f' x l₁ : ℝ → ℝ} {t : ℝ}
    (hf : HasDerivAt f (f' (x t)) (x t))
    (hx : HasDerivAt x (slowSystemField f f' (x t) (l₁ t)).1 t)
    (hl : HasDerivAt l₁ (slowSystemField f f' (x t) (l₁ t)).2 t) :
    HasDerivAt (fun s ↦ slowHam f (x s) (l₁ s)) 0 t := by
  have hx' : HasDerivAt x (f (x t) + l₁ t) t := by
    simpa only [slowSystemField_fst] using hx
  have hfx : HasDerivAt (fun s ↦ f (x s)) (f' (x t) * (f (x t) + l₁ t)) t :=
    hf.comp t hx'
  have hl' : HasDerivAt l₁ (-f' (x t) * l₁ t) t := by
    simpa only [slowSystemField_snd] using hl
  have h1 : HasDerivAt (fun s ↦ f (x s) * l₁ s)
      (f' (x t) * (f (x t) + l₁ t) * l₁ t + f (x t) * (-f' (x t) * l₁ t)) t :=
    hfx.mul hl'
  have h2 : HasDerivAt (fun s ↦ l₁ s ^ 2 / 2)
      (((2 : ℕ) * l₁ t ^ (2 - 1) * (-f' (x t) * l₁ t)) / 2) t :=
    (hl'.pow 2).div_const 2
  have hsum : HasDerivAt (fun s ↦ slowHam f (x s) (l₁ s))
      (f' (x t) * (f (x t) + l₁ t) * l₁ t + f (x t) * (-f' (x t) * l₁ t) +
        ((2 : ℕ) * l₁ t ^ (2 - 1) * (-f' (x t) * l₁ t)) / 2) t :=
    (h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ rfl)
  exact hsum.congr_deriv (by norm_num; ring)

/-- Any solution of the reversed deterministic ODE `x' = -f(x)` lifts via `l₁ = -2 * f(x)` to a
zero-Hamiltonian solution of the slow variational system. -/
theorem hasDerivAt_fluctuation_branch {f f' x : ℝ → ℝ} {t : ℝ}
    (hf : HasDerivAt f (f' (x t)) (x t))
    (hx : HasDerivAt x (-f (x t)) t) :
    HasDerivAt x (slowSystemField f f' (x t) (-2 * f (x t))).1 t ∧
      HasDerivAt (fun s ↦ -2 * f (x s))
        (slowSystemField f f' (x t) (-2 * f (x t))).2 t ∧
      slowHam f (x t) (-2 * f (x t)) = 0 := by
  refine ⟨?_, ?_, slowHam_fluctuation f (x t)⟩
  · rw [slowSystemField_fst, show f (x t) + -2 * f (x t) = -f (x t) by ring]
    exact hx
  · have hfx : HasDerivAt (fun s ↦ f (x s)) (f' (x t) * -f (x t)) t := hf.comp t hx
    have hmul : HasDerivAt (fun s ↦ (-2 : ℝ) * f (x s)) ((-2 : ℝ) * (f' (x t) * -f (x t))) t :=
      hfx.const_mul (-2)
    rw [slowSystemField_snd]
    exact hmul.congr_deriv (by ring)

/-- Finite-interval singular action reduction: along any `C¹` curve satisfying `x' = -f(x)` on
`uIcc a b` with `f` continuous, the time integral of `(1 / 2) * (-2 * f(x(t))) ^ 2` equals the
spatial integral of `-2 * f(u)` from `x a` to `x b`. -/
theorem singularAction_interval_eq {f x : ℝ → ℝ} {a b : ℝ}
    (hf : Continuous f)
    (hx : ∀ t ∈ Set.uIcc a b, HasDerivAt x (-f (x t)) t) :
    ∫ t in a..b, (1 / 2 : ℝ) * (-2 * f (x t)) ^ 2 = ∫ u in x a..x b, (-2 * f u) := by
  have hx_cont : ContinuousOn x (Set.uIcc a b) :=
    fun t ht ↦ (hx t ht).continuousAt.continuousWithinAt
  have hderiv_cont : ContinuousOn (fun t ↦ -f (x t)) (Set.uIcc a b) :=
    (hf.comp_continuousOn hx_cont).neg
  have hg_cont : Continuous (fun u : ℝ ↦ (-2 : ℝ) * f u) := continuous_const.mul hf
  have hsub := intervalIntegral.integral_comp_mul_deriv hx hderiv_cont hg_cont
  calc
    ∫ t in a..b, (1 / 2 : ℝ) * (-2 * f (x t)) ^ 2
        = ∫ t in a..b, ((-2 * f ·) ∘ x) t * (-f (x t)) := by
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          simp only [Function.comp_apply]
          ring
    _ = ∫ u in x a..x b, (-2 * f u) := hsub

/-- Integrability of the singular action density `(1 / 2) * (-2 * f(x(t))) ^ 2` on `ℝ` for any
global heteroclinic solution of `x' = -f(x)` converging to `x₀` at `-∞` and `x₁` at `+∞`. -/
theorem integrable_singularAction {f x : ℝ → ℝ} {x₀ x₁ : ℝ}
    (hf : Continuous f)
    (hx : ∀ t, HasDerivAt x (-f (x t)) t)
    (hbot : Tendsto x atBot (𝓝 x₀))
    (htop : Tendsto x atTop (𝓝 x₁)) :
    Integrable (fun t : ℝ ↦ (1 / 2 : ℝ) * (-2 * f (x t)) ^ 2) := by
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun t ↦ (hx t).continuousAt
  have hg_cont : Continuous (fun t : ℝ ↦ (1 / 2 : ℝ) * (-2 * f (x t)) ^ 2) := by
    fun_prop
  have hprim_cont : Continuous (fun u : ℝ ↦ ∫ y in (0 : ℝ)..u, (-2 * f y)) :=
    intervalIntegral.continuous_primitive
      (fun a b ↦ (continuous_const.mul hf).intervalIntegrable a b) 0
  have hconv : Tendsto
      (fun n : ℕ ↦ ∫ t in (-(n : ℝ))..(n : ℝ), ‖(1 / 2 : ℝ) * (-2 * f (x t)) ^ 2‖)
      atTop (𝓝 (∫ u in x₀..x₁, (-2 * f u))) := by
    have hnorm_eq : ∀ n : ℕ,
        ∫ t in (-(n : ℝ))..(n : ℝ), ‖(1 / 2 : ℝ) * (-2 * f (x t)) ^ 2‖ =
          (∫ y in (0 : ℝ)..x (n : ℝ), (-2 * f y)) -
          (∫ y in (0 : ℝ)..x (-(n : ℝ)), (-2 * f y)) := by
      intro n
      have h1 : ∫ t in (-(n : ℝ))..(n : ℝ), ‖(1 / 2 : ℝ) * (-2 * f (x t)) ^ 2‖ =
          ∫ t in (-(n : ℝ))..(n : ℝ), (1 / 2 : ℝ) * (-2 * f (x t)) ^ 2 := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [Real.norm_of_nonneg (by positivity)]
      rw [h1, singularAction_interval_eq hf (fun t _ ↦ hx t)]
      have hint1 : IntervalIntegrable (fun y ↦ -2 * f y) volume 0 (x (-(n : ℝ))) :=
        (continuous_const.mul hf).intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun y ↦ -2 * f y) volume (x (-(n : ℝ))) (x (n : ℝ)) :=
        (continuous_const.mul hf).intervalIntegrable _ _
      linarith [intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hlim_rhs : Tendsto
        (fun n : ℕ ↦ (∫ y in (0 : ℝ)..x (n : ℝ), (-2 * f y)) -
          (∫ y in (0 : ℝ)..x (-(n : ℝ)), (-2 * f y)))
        atTop
        (𝓝 ((∫ y in (0 : ℝ)..x₁, (-2 * f y)) - (∫ y in (0 : ℝ)..x₀, (-2 * f y)))) := by
      have ht1 : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      have ht2 : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot := tendsto_neg_atTop_atBot.comp ht1
      exact ((hprim_cont.tendsto x₁).comp (htop.comp ht1)).sub
        ((hprim_cont.tendsto x₀).comp (hbot.comp ht2))
    have htarget :
        (∫ y in (0 : ℝ)..x₁, (-2 * f y)) - (∫ y in (0 : ℝ)..x₀, (-2 * f y)) =
          ∫ u in x₀..x₁, (-2 * f u) := by
      have hint1 : IntervalIntegrable (fun y ↦ -2 * f y) volume 0 x₀ :=
        (continuous_const.mul hf).intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun y ↦ -2 * f y) volume x₀ x₁ :=
        (continuous_const.mul hf).intervalIntegrable _ _
      linarith [intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    rw [htarget] at hlim_rhs
    exact hlim_rhs.congr fun n ↦ (hnorm_eq n).symm
  refine integrable_of_intervalIntegral_norm_tendsto (∫ u in x₀..x₁, (-2 * f u))
    (fun n ↦ hg_cont.integrableOn_Ioc)
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    tendsto_natCast_atTop_atTop
    hconv

/-- Full-line singular action reduction: for any global heteroclinic solution of `x' = -f(x)` with
`x(t) → x₀` as `t → -∞` and `x(t) → x₁` as `t → +∞`, the improper action integral over `ℝ` equals
the spatial integral `∫ u in x₀..x₁, (-2 * f u)`. -/
theorem singularAction_univ_eq {f x : ℝ → ℝ} {x₀ x₁ : ℝ}
    (hf : Continuous f)
    (hx : ∀ t, HasDerivAt x (-f (x t)) t)
    (hbot : Tendsto x atBot (𝓝 x₀))
    (htop : Tendsto x atTop (𝓝 x₁)) :
    ∫ t : ℝ, (1 / 2 : ℝ) * (-2 * f (x t)) ^ 2 = ∫ u in x₀..x₁, (-2 * f u) := by
  have hint := integrable_singularAction hf hx hbot htop
  have h1 : Tendsto (fun n : ℕ ↦ ∫ t in (-(n : ℝ))..(n : ℝ), (1 / 2 : ℝ) * (-2 * f (x t)) ^ 2)
      atTop (𝓝 (∫ t : ℝ, (1 / 2 : ℝ) * (-2 * f (x t)) ^ 2)) :=
    intervalIntegral_tendsto_integral hint
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      tendsto_natCast_atTop_atTop
  have hprim_cont : Continuous (fun u : ℝ ↦ ∫ y in (0 : ℝ)..u, (-2 * f y)) :=
    intervalIntegral.continuous_primitive
      (fun a b ↦ (continuous_const.mul hf).intervalIntegrable a b) 0
  have h2 : Tendsto (fun n : ℕ ↦ ∫ t in (-(n : ℝ))..(n : ℝ), (1 / 2 : ℝ) * (-2 * f (x t)) ^ 2)
      atTop (𝓝 (∫ u in x₀..x₁, (-2 * f u))) := by
    have heq : ∀ n : ℕ,
        ∫ t in (-(n : ℝ))..(n : ℝ), (1 / 2 : ℝ) * (-2 * f (x t)) ^ 2 =
          (∫ y in (0 : ℝ)..x (n : ℝ), (-2 * f y)) -
          (∫ y in (0 : ℝ)..x (-(n : ℝ)), (-2 * f y)) := by
      intro n
      rw [singularAction_interval_eq hf (fun t _ ↦ hx t)]
      have hint1 : IntervalIntegrable (fun y ↦ -2 * f y) volume 0 (x (-(n : ℝ))) :=
        (continuous_const.mul hf).intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun y ↦ -2 * f y) volume (x (-(n : ℝ))) (x (n : ℝ)) :=
        (continuous_const.mul hf).intervalIntegrable _ _
      linarith [intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hlim : Tendsto
        (fun n : ℕ ↦ (∫ y in (0 : ℝ)..x (n : ℝ), (-2 * f y)) -
          (∫ y in (0 : ℝ)..x (-(n : ℝ)), (-2 * f y)))
        atTop
        (𝓝 ((∫ y in (0 : ℝ)..x₁, (-2 * f y)) - (∫ y in (0 : ℝ)..x₀, (-2 * f y)))) := by
      have ht1 : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      have ht2 : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot := tendsto_neg_atTop_atBot.comp ht1
      exact ((hprim_cont.tendsto x₁).comp (htop.comp ht1)).sub
        ((hprim_cont.tendsto x₀).comp (hbot.comp ht2))
    have htarget :
        (∫ y in (0 : ℝ)..x₁, (-2 * f y)) - (∫ y in (0 : ℝ)..x₀, (-2 * f y)) =
          ∫ u in x₀..x₁, (-2 * f u) := by
      have hint1 : IntervalIntegrable (fun y ↦ -2 * f y) volume 0 x₀ :=
        (continuous_const.mul hf).intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun y ↦ -2 * f y) volume x₀ x₁ :=
        (continuous_const.mul hf).intervalIntegrable _ _
      linarith [intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    rw [htarget] at hlim
    exact hlim.congr fun n ↦ (heq n).symm
  exact tendsto_nhds_unique h1 h2

/-! ### 2. Damped Duffing Oscillator (Section 3) -/

/-- Double-well force `f(x) = x - x ^ 3` of the damped Duffing oscillator. -/
def duffingF (x : ℝ) : ℝ := x - x ^ 3

lemma duffingF_def (x : ℝ) : duffingF x = x - x ^ 3 := rfl

@[simp, grind =]
lemma duffingF_zero : duffingF 0 = 0 := by simp [duffingF]

@[simp, grind =]
lemma duffingF_one : duffingF 1 = 0 := by simp [duffingF]

lemma duffingF_neg_one : duffingF (-1) = 0 := by
  rw [duffingF_def]
  norm_num

@[simp, grind =]
lemma duffingF_neg (x : ℝ) : duffingF (-x) = -duffingF x := by
  rw [duffingF_def, duffingF_def]
  ring

/-- First derivative `f'(x) = 1 - 3 * x ^ 2` of the Duffing force `duffingF`. -/
def duffingF' (x : ℝ) : ℝ := 1 - 3 * x ^ 2

lemma duffingF'_def (x : ℝ) : duffingF' x = 1 - 3 * x ^ 2 := rfl

@[simp, grind =]
lemma duffingF'_zero : duffingF' 0 = 1 := by simp [duffingF']

@[simp, grind =]
lemma duffingF'_neg (x : ℝ) : duffingF' (-x) = duffingF' x := by
  rw [duffingF'_def, duffingF'_def]
  ring

/-- Second derivative `f''(x) = -6 * x` of the Duffing force `duffingF`. -/
def duffingF'' (x : ℝ) : ℝ := -6 * x

lemma duffingF''_def (x : ℝ) : duffingF'' x = -6 * x := rfl

@[simp, grind =]
lemma duffingF''_zero : duffingF'' 0 = 0 := by simp [duffingF'']

@[simp, grind =]
lemma duffingF''_neg (x : ℝ) : duffingF'' (-x) = -duffingF'' x := by
  rw [duffingF''_def, duffingF''_def]
  ring

/-- `duffingF` has derivative `duffingF' x` at every `x : ℝ`. -/
theorem hasDerivAt_duffingF (x : ℝ) : HasDerivAt duffingF (duffingF' x) x := by
  have h := (hasDerivAt_id x).sub ((hasDerivAt_id x).pow 3)
  have h1 : HasDerivAt duffingF (1 - (3 : ℕ) * id x ^ (3 - 1) * 1) x :=
    h.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ (duffingF_def u).symm)
  exact h1.congr_deriv (by rw [duffingF'_def]; norm_num)

/-- `duffingF'` has derivative `duffingF'' x` at every `x : ℝ`. -/
theorem hasDerivAt_duffingF' (x : ℝ) : HasDerivAt duffingF' (duffingF'' x) x := by
  have h := (hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_id x).pow 2).const_mul 3)
  have h1 : HasDerivAt duffingF' (0 - 3 * ((2 : ℕ) * id x ^ (2 - 1) * 1)) x :=
    h.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ (duffingF'_def u).symm)
  exact h1.congr_deriv (by rw [duffingF''_def]; norm_num; ring)

/-- `duffingF` is continuous on `ℝ`. -/
theorem continuous_duffingF : Continuous duffingF :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_duffingF x).continuousAt

/-- Complete classification of the five equilibria of the Duffing slow variational system:
`(0, 0)`, `(±1, 0)`, and `(±1/√3, ∓2/(3√3))`. -/
theorem slowSystemField_duffing_eq_zero_iff (x l₁ : ℝ) :
    slowSystemField duffingF duffingF' x l₁ = (0, 0) ↔
      (x = 0 ∧ l₁ = 0) ∨
      (x = 1 ∧ l₁ = 0) ∨
      (x = -1 ∧ l₁ = 0) ∨
      (x = (Real.sqrt 3)⁻¹ ∧ l₁ = -2 / (3 * Real.sqrt 3)) ∨
      (x = -(Real.sqrt 3)⁻¹ ∧ l₁ = 2 / (3 * Real.sqrt 3)) := by
  have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := hsqrt3_pos.ne'
  rw [slowSystemField_def, Prod.mk.injEq, duffingF_def, duffingF'_def]
  constructor
  · rintro ⟨h1, h2⟩
    have hfac : (1 - 3 * x ^ 2) * l₁ = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hx2 | hl
    · have hxsq : x ^ 2 = ((Real.sqrt 3)⁻¹) ^ 2 := by
        rw [inv_pow, hsqrt3_sq]
        linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxsq with rfl | rfl
      · right; right; right; left
        refine ⟨rfl, ?_⟩
        have hcube : ((Real.sqrt 3)⁻¹) ^ 3 = (Real.sqrt 3)⁻¹ / 3 := by
          calc
            ((Real.sqrt 3)⁻¹) ^ 3 = (Real.sqrt 3)⁻¹ * ((Real.sqrt 3)⁻¹) ^ 2 := by ring
            _ = (Real.sqrt 3)⁻¹ * (Real.sqrt 3 ^ 2)⁻¹ := by rw [inv_pow]
            _ = (Real.sqrt 3)⁻¹ / 3 := by rw [hsqrt3_sq, div_eq_mul_inv]
        rw [hcube] at h1
        have hl1 : l₁ = -(2 / 3) * (Real.sqrt 3)⁻¹ := by linarith
        rw [hl1]
        field_simp [hsqrt3_ne]
      · right; right; right; right
        refine ⟨rfl, ?_⟩
        have hcube : (-(Real.sqrt 3)⁻¹) ^ 3 = -(Real.sqrt 3)⁻¹ / 3 := by
          calc
            (-(Real.sqrt 3)⁻¹) ^ 3 = -(Real.sqrt 3)⁻¹ * ((Real.sqrt 3)⁻¹) ^ 2 := by ring
            _ = -(Real.sqrt 3)⁻¹ * (Real.sqrt 3 ^ 2)⁻¹ := by rw [inv_pow]
            _ = -(Real.sqrt 3)⁻¹ / 3 := by rw [hsqrt3_sq, div_eq_mul_inv]
        rw [hcube] at h1
        have hl1 : l₁ = (2 / 3) * (Real.sqrt 3)⁻¹ := by linarith
        rw [hl1]
        field_simp [hsqrt3_ne]
    · rw [hl, add_zero] at h1
      have hx3 : x * (x - 1) * (x + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hx3 with h01 | hneg1
      · rcases mul_eq_zero.mp h01 with rfl | h1'
        · exact Or.inl ⟨rfl, hl⟩
        · exact Or.inr (Or.inl ⟨by linarith, hl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by linarith, hl⟩))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · norm_num
    · norm_num
    · norm_num
    · constructor
      · field_simp [hsqrt3_ne]
        nlinarith [hsqrt3_sq]
      · field_simp [hsqrt3_ne]
        nlinarith [hsqrt3_sq]
    · constructor
      · field_simp [hsqrt3_ne]
        nlinarith [hsqrt3_sq]
      · field_simp [hsqrt3_ne]
        nlinarith [hsqrt3_sq]

/-- Explicit negative-branch optimal path `x(t) = -(√(1 - A * exp(2 * t)))⁻¹` connecting `-1` to
`0` for any parameter `A < 0`. -/
noncomputable def duffingOptimalX (A t : ℝ) : ℝ :=
  -(Real.sqrt (1 - A * Real.exp (2 * t)))⁻¹

lemma duffingOptimalX_def (A t : ℝ) :
    duffingOptimalX A t = -(Real.sqrt (1 - A * Real.exp (2 * t)))⁻¹ := rfl

/-- Explicit negative-branch optimal momentum `l₁(t) = 2 * (x(t) ^ 3 - x(t))` along
`duffingOptimalX A`. -/
noncomputable def duffingOptimalL1 (A t : ℝ) : ℝ :=
  2 * (duffingOptimalX A t ^ 3 - duffingOptimalX A t)

lemma duffingOptimalL1_def (A t : ℝ) :
    duffingOptimalL1 A t = 2 * (duffingOptimalX A t ^ 3 - duffingOptimalX A t) := rfl

lemma duffingOptimalL1_eq_neg_two_mul_duffingF (A t : ℝ) :
    duffingOptimalL1 A t = -2 * duffingF (duffingOptimalX A t) := by
  rw [duffingOptimalL1_def, duffingF_def]
  ring

private lemma one_sub_mul_exp_gt_one {A : ℝ} (hA : A < 0) (t : ℝ) :
    1 < 1 - A * Real.exp (2 * t) := by
  have hexp : 0 < Real.exp (2 * t) := Real.exp_pos _
  nlinarith

private lemma one_sub_mul_exp_pos {A : ℝ} (hA : A < 0) (t : ℝ) :
    0 < 1 - A * Real.exp (2 * t) :=
  lt_trans zero_lt_one (one_sub_mul_exp_gt_one hA t)

/-- Equivalence of `duffingOptimalX A t` with the `rpow` form `-(1 - A * exp(2 * t)) ^ (-1 / 2)`
for all `A < 0`. -/
theorem duffingOptimalX_eq_rpow {A : ℝ} (hA : A < 0) (t : ℝ) :
    duffingOptimalX A t = -(1 - A * Real.exp (2 * t)) ^ (-(1 / 2 : ℝ)) := by
  have hpos := one_sub_mul_exp_pos hA t
  rw [duffingOptimalX_def, Real.rpow_neg hpos.le, Real.sqrt_eq_rpow]

/-- For every `A < 0`, the negative-branch optimal path remains strictly inside `(-1, 0)`. -/
theorem duffingOptimalX_mem_Ioo {A : ℝ} (hA : A < 0) (t : ℝ) :
    duffingOptimalX A t ∈ Set.Ioo (-1 : ℝ) 0 := by
  have hgt : 1 < 1 - A * Real.exp (2 * t) := one_sub_mul_exp_gt_one hA t
  have hsqrt_gt : 1 < Real.sqrt (1 - A * Real.exp (2 * t)) := by
    have hlt := Real.sqrt_lt_sqrt zero_le_one hgt
    rwa [Real.sqrt_one] at hlt
  have hinv_pos : 0 < (Real.sqrt (1 - A * Real.exp (2 * t)))⁻¹ :=
    inv_pos.mpr (lt_trans zero_lt_one hsqrt_gt)
  have hinv_lt : (Real.sqrt (1 - A * Real.exp (2 * t)))⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ hsqrt_gt
  rw [duffingOptimalX_def, Set.mem_Ioo]
  constructor <;> linarith

/-- Along the negative-branch optimal path (`A < 0`), `duffingOptimalX A` satisfies the reversed
deterministic equation `x' = -f(x) = x ^ 3 - x`. -/
theorem hasDerivAt_duffingOptimalX_neg_duffingF {A : ℝ} (hA : A < 0) (t : ℝ) :
    HasDerivAt (duffingOptimalX A) (-duffingF (duffingOptimalX A t)) t := by
  set u := fun s : ℝ ↦ 1 - A * Real.exp (2 * s)
  have hu_pos : 0 < u t := one_sub_mul_exp_pos hA t
  have hu_deriv : HasDerivAt u (-A * (Real.exp (2 * t) * 2)) t := by
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s)) (Real.exp (2 * t) * 2) t :=
      h2.exp
    have hmul : HasDerivAt (fun s : ℝ ↦ A * Real.exp (2 * s)) (A * (Real.exp (2 * t) * 2)) t :=
      hexp.const_mul A
    have hsub := (hasDerivAt_const t (1 : ℝ)).sub hmul
    exact hsub.congr_deriv (by ring)
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (u s))
      ((-A * (Real.exp (2 * t) * 2)) / (2 * Real.sqrt (u t))) t :=
    hu_deriv.sqrt hu_pos.ne'
  have hsqrt_ne : Real.sqrt (u t) ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
  have hinv : HasDerivAt (fun s : ℝ ↦ (Real.sqrt (u s))⁻¹)
      (-((-A * (Real.exp (2 * t) * 2)) / (2 * Real.sqrt (u t))) / (Real.sqrt (u t)) ^ 2) t :=
    hsqrt.inv hsqrt_ne
  have hneg : HasDerivAt (duffingOptimalX A)
      (-(-((-A * (Real.exp (2 * t) * 2)) / (2 * Real.sqrt (u t))) / (Real.sqrt (u t)) ^ 2)) t :=
    hinv.neg
  refine hneg.congr_deriv ?_
  rw [duffingF_def, duffingOptimalX_def]
  have hsq : Real.sqrt (u t) ^ 2 = u t := Real.sq_sqrt hu_pos.le
  have hsub_u : -A * Real.exp (2 * t) = u t - 1 := by simp only [u]; ring
  change -(-((-A * (Real.exp (2 * t) * 2)) / (2 * Real.sqrt (u t))) / Real.sqrt (u t) ^ 2) =
    -((-(Real.sqrt (u t))⁻¹) - (-(Real.sqrt (u t))⁻¹) ^ 3)
  field_simp [hsqrt_ne]
  rw [hsq]
  nlinarith [hsub_u]

/-- For every `A < 0`, `duffingOptimalX A` solves the `x`-equation `x' = f(x) + l₁` of the slow
Duffing variational system. -/
theorem hasDerivAt_duffingOptimalX {A : ℝ} (hA : A < 0) (t : ℝ) :
    HasDerivAt (duffingOptimalX A)
      (duffingF (duffingOptimalX A t) + duffingOptimalL1 A t) t := by
  have h := hasDerivAt_duffingOptimalX_neg_duffingF hA t
  refine h.congr_deriv ?_
  rw [duffingOptimalL1_eq_neg_two_mul_duffingF]
  ring

/-- For every `A < 0`, `duffingOptimalL1 A` solves the `l₁`-equation
`l₁' = (3 * x ^ 2 - 1) * l₁` of the slow Duffing variational system. -/
theorem hasDerivAt_duffingOptimalL1 {A : ℝ} (hA : A < 0) (t : ℝ) :
    HasDerivAt (duffingOptimalL1 A)
      ((3 * duffingOptimalX A t ^ 2 - 1) * duffingOptimalL1 A t) t := by
  have hbranch := hasDerivAt_fluctuation_branch
    (hasDerivAt_duffingF (duffingOptimalX A t))
    (hasDerivAt_duffingOptimalX_neg_duffingF hA t)
  have heq : duffingOptimalL1 A = fun s ↦ -2 * duffingF (duffingOptimalX A s) := by
    ext s
    exact duffingOptimalL1_eq_neg_two_mul_duffingF A s
  rw [heq]
  refine hbranch.2.1.congr_deriv ?_
  rw [slowSystemField_snd, duffingF'_def]
  ring

/-- For every `A < 0`, the explicit optimal path `(duffingOptimalX A, duffingOptimalL1 A)` lies
on the zero-Hamiltonian manifold `H = 0`. -/
@[simp, grind =]
theorem slowHam_duffingOptimal (A t : ℝ) :
    slowHam duffingF (duffingOptimalX A t) (duffingOptimalL1 A t) = 0 := by
  rw [duffingOptimalL1_eq_neg_two_mul_duffingF]
  exact slowHam_fluctuation duffingF (duffingOptimalX A t)

/-- As `t → -∞`, the negative-branch optimal path approaches the stable equilibrium `-1`. -/
theorem tendsto_duffingOptimalX_atBot (A : ℝ) :
    Tendsto (duffingOptimalX A) atBot (𝓝 (-1 : ℝ)) := by
  have h2t : Tendsto (fun t : ℝ ↦ 2 * t) atBot atBot :=
    Tendsto.const_mul_atBot (by norm_num : (0 : ℝ) < 2) tendsto_id
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (2 * t)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h2t
  have hu : Tendsto (fun t : ℝ ↦ 1 - A * Real.exp (2 * t)) atBot (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hexp.const_mul A)
  have hsqrt : Tendsto (fun t : ℝ ↦ Real.sqrt (1 - A * Real.exp (2 * t))) atBot (𝓝 1) := by
    have hcomp := (Real.continuous_sqrt.tendsto 1).comp hu
    rw [Real.sqrt_one] at hcomp
    exact hcomp
  have hinv : Tendsto (fun t : ℝ ↦ (Real.sqrt (1 - A * Real.exp (2 * t)))⁻¹) atBot (𝓝 1) := by
    simpa only [inv_one] using hsqrt.inv₀ one_ne_zero
  exact hinv.neg.congr fun t ↦ (duffingOptimalX_def A t).symm

/-- As `t → +∞`, the negative-branch optimal path approaches the saddle equilibrium `0`. -/
theorem tendsto_duffingOptimalX_atTop {A : ℝ} (hA : A < 0) :
    Tendsto (duffingOptimalX A) atTop (𝓝 (0 : ℝ)) := by
  have h2t : Tendsto (fun t : ℝ ↦ 2 * t) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_id
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (2 * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp h2t
  have hnegA : Tendsto (fun t : ℝ ↦ (-A) * Real.exp (2 * t)) atTop atTop :=
    Tendsto.const_mul_atTop (neg_pos.mpr hA) hexp
  have hu : Tendsto (fun t : ℝ ↦ 1 - A * Real.exp (2 * t)) atTop atTop := by
    have hadd : Tendsto (fun t : ℝ ↦ 1 + (-A) * Real.exp (2 * t)) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 hnegA
    exact hadd.congr fun t ↦ by ring
  have hsqrt : Tendsto (fun t : ℝ ↦ Real.sqrt (1 - A * Real.exp (2 * t))) atTop atTop :=
    Filter.tendsto_atTop.mpr fun b ↦ by
      filter_upwards [hu.eventually (eventually_ge_atTop (max 0 b ^ 2))] with t ht
      have h1 : max 0 b ≤ Real.sqrt (1 - A * Real.exp (2 * t)) := by
        rw [← Real.sqrt_sq (le_max_left 0 b)]
        exact Real.sqrt_le_sqrt ht
      exact le_trans (le_max_right 0 b) h1
  have hinv : Tendsto (fun t : ℝ ↦ (Real.sqrt (1 - A * Real.exp (2 * t)))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsqrt
  have hneg := hinv.neg
  rw [neg_zero] at hneg
  exact hneg.congr fun t ↦ (duffingOptimalX_def A t).symm

/-- As `t → -∞`, the optimal momentum `duffingOptimalL1 A` approaches `0`. -/
theorem tendsto_duffingOptimalL1_atBot (A : ℝ) :
    Tendsto (duffingOptimalL1 A) atBot (𝓝 (0 : ℝ)) := by
  have hx := tendsto_duffingOptimalX_atBot A
  have hcont : Continuous (fun u : ℝ ↦ 2 * (u ^ 3 - u)) := by fun_prop
  have hcomp := (hcont.tendsto (-1)).comp hx
  norm_num at hcomp
  exact hcomp.congr fun t ↦ (duffingOptimalL1_def A t).symm

/-- As `t → +∞`, the optimal momentum `duffingOptimalL1 A` approaches `0`. -/
theorem tendsto_duffingOptimalL1_atTop {A : ℝ} (hA : A < 0) :
    Tendsto (duffingOptimalL1 A) atTop (𝓝 (0 : ℝ)) := by
  have hx := tendsto_duffingOptimalX_atTop hA
  have hcont : Continuous (fun u : ℝ ↦ 2 * (u ^ 3 - u)) := by fun_prop
  have hcomp := (hcont.tendsto 0).comp hx
  norm_num at hcomp
  exact hcomp.congr fun t ↦ (duffingOptimalL1_def A t).symm

/-- Exact spatial singular action integral for the damped Duffing oscillator from `-1` to `0`:
`∫_{-1}^0 2 * (x ^ 3 - x) dx = 1 / 2`. -/
theorem duffing_singularAction_eq_half :
    ∫ x in (-1 : ℝ)..0, 2 * (x ^ 3 - x) = 1 / 2 := by
  let F : ℝ → ℝ := fun x ↦ x ^ 4 / 2 - x ^ 2
  have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 0, HasDerivAt F (2 * (x ^ 3 - x)) x := fun x _ ↦ by
    have h := (((hasDerivAt_id x).pow 4).div_const 2).sub ((hasDerivAt_id x).pow 2)
    exact h.congr_deriv (by norm_num; ring)
  have hint : IntervalIntegrable (fun x : ℝ ↦ 2 * (x ^ 3 - x)) volume (-1) 0 :=
    (by fun_prop : Continuous (fun x : ℝ ↦ 2 * (x ^ 3 - x))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num [F]

/-- Exact full-line singular action along the explicit negative-branch optimal path
`duffingOptimalX A` for every `A < 0`: the value `1 / 2` is independent of `A`. -/
theorem duffing_optimalPath_action_eq_half {A : ℝ} (hA : A < 0) :
    ∫ t : ℝ, (1 / 2 : ℝ) * (duffingOptimalL1 A t) ^ 2 = 1 / 2 := by
  have heq : (fun t : ℝ ↦ (1 / 2 : ℝ) * (duffingOptimalL1 A t) ^ 2) =
      fun t : ℝ ↦ (1 / 2 : ℝ) * (-2 * duffingF (duffingOptimalX A t)) ^ 2 := by
    ext t
    rw [duffingOptimalL1_eq_neg_two_mul_duffingF]
  rw [heq, singularAction_univ_eq continuous_duffingF
    (hasDerivAt_duffingOptimalX_neg_duffingF hA)
    (tendsto_duffingOptimalX_atBot A)
    (tendsto_duffingOptimalX_atTop hA)]
  have hcongr : ∫ u in (-1 : ℝ)..0, (-2 * duffingF u) = ∫ u in (-1 : ℝ)..0, 2 * (u ^ 3 - u) := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [duffingF_def]
    ring
  rw [hcongr, duffing_singularAction_eq_half]

/-- For `A > 0`, the denominator radicand `1 - A * exp(2 * t)` vanishes at the finite blow-up
time `t = -log A / 2`, so no global smooth solution exists on `ℝ`. -/
theorem duffing_blowup_of_pos {A : ℝ} (hA : 0 < A) :
    1 - A * Real.exp (2 * (-(Real.log A) / 2)) = 0 := by
  have hexp : Real.exp (2 * (-(Real.log A) / 2)) = A⁻¹ := by
    rw [show 2 * (-(Real.log A) / 2) = -Real.log A by ring, Real.exp_neg, Real.exp_log hA]
  rw [hexp, mul_inv_cancel₀ hA.ne', sub_self]

/-- Evaluating the `A = -1` optimal path `x(t) = -(1 + exp(2 * t)) ^ (-1 / 2)` at `t = 0` yields
`-(√2)⁻¹` (witnessing the prose discrepancy `x(0) = 1 / 2` in Section 3 of `arXiv:1307.7581`). -/
theorem duffingOptimalX_neg_one_zero :
    duffingOptimalX (-1) 0 = -(Real.sqrt 2)⁻¹ := by
  rw [duffingOptimalX_def]
  norm_num

/-- At `A = -1` and `t = 0`, `duffingOptimalX (-1) 0 ≠ 1 / 2`. -/
theorem duffingOptimalX_neg_one_zero_ne_half :
    duffingOptimalX (-1) 0 ≠ 1 / 2 := by
  rw [duffingOptimalX_neg_one_zero]
  have hpos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  linarith

/-- At `A = -1` and `t = 0`, it is the square `duffingOptimalX (-1) 0 ^ 2` that equals `1 / 2`. -/
theorem duffingOptimalX_neg_one_zero_sq :
    duffingOptimalX (-1) 0 ^ 2 = 1 / 2 := by
  rw [duffingOptimalX_neg_one_zero, neg_sq, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-! #### Symmetric positive branch (connecting `+1` to `0`) -/

/-- The positive-branch optimal path `-duffingOptimalX A` solves the slow `x`-equation with
momentum `-duffingOptimalL1 A` for every `A < 0`. -/
theorem hasDerivAt_neg_duffingOptimalX {A : ℝ} (hA : A < 0) (t : ℝ) :
    HasDerivAt (fun s ↦ -duffingOptimalX A s)
      (duffingF (-duffingOptimalX A t) + (-duffingOptimalL1 A t)) t := by
  have h := (hasDerivAt_duffingOptimalX hA t).neg
  refine h.congr_deriv ?_
  rw [duffingF_neg]
  ring

/-- The positive-branch optimal momentum `-duffingOptimalL1 A` solves the slow `l₁`-equation
along `-duffingOptimalX A` for every `A < 0`. -/
theorem hasDerivAt_neg_duffingOptimalL1 {A : ℝ} (hA : A < 0) (t : ℝ) :
    HasDerivAt (fun s ↦ -duffingOptimalL1 A s)
      ((3 * (-duffingOptimalX A t) ^ 2 - 1) * (-duffingOptimalL1 A t)) t := by
  have h := (hasDerivAt_duffingOptimalL1 hA t).neg
  refine h.congr_deriv ?_
  ring

/-- The positive-branch optimal path approaches `+1` as `t → -∞` and `0` as `t → +∞`. -/
theorem tendsto_neg_duffingOptimalX {A : ℝ} (hA : A < 0) :
    Tendsto (fun s ↦ -duffingOptimalX A s) atBot (𝓝 (1 : ℝ)) ∧
      Tendsto (fun s ↦ -duffingOptimalX A s) atTop (𝓝 (0 : ℝ)) := by
  refine ⟨?_, ?_⟩
  · simpa only [neg_neg] using (tendsto_duffingOptimalX_atBot A).neg
  · simpa only [neg_zero] using (tendsto_duffingOptimalX_atTop hA).neg

/-- The positive-branch optimal path connecting `+1` to `0` has the same singular action `1 / 2`
for every `A < 0`. -/
theorem duffing_positiveBranch_action_eq_half {A : ℝ} (hA : A < 0) :
    ∫ t : ℝ, (1 / 2 : ℝ) * (-duffingOptimalL1 A t) ^ 2 = 1 / 2 := by
  have heq : (fun t : ℝ ↦ (1 / 2 : ℝ) * (-duffingOptimalL1 A t) ^ 2) =
      fun t : ℝ ↦ (1 / 2 : ℝ) * (duffingOptimalL1 A t) ^ 2 := by
    ext t
    ring
  rw [heq]
  exact duffing_optimalPath_action_eq_half hA

/-! ### 3. Unsymmetric Duffing Oscillator (Section 6) -/

/-- Double-well force `f(x) = x * (1 + x) * (2 - x)` of the unsymmetric Duffing oscillator in
Section 6. -/
def unsymDuffingF (x : ℝ) : ℝ := x * (1 + x) * (2 - x)

lemma unsymDuffingF_def (x : ℝ) : unsymDuffingF x = x * (1 + x) * (2 - x) := rfl

@[simp, grind =]
lemma unsymDuffingF_zero : unsymDuffingF 0 = 0 := by simp [unsymDuffingF]

@[simp, grind =]
lemma unsymDuffingF_neg_one : unsymDuffingF (-1) = 0 := by
  rw [unsymDuffingF_def]
  norm_num

@[simp, grind =]
lemma unsymDuffingF_two : unsymDuffingF 2 = 0 := by
  rw [unsymDuffingF_def]
  norm_num

/-- First derivative `f'(x) = 2 + 2 * x - 3 * x ^ 2` of `unsymDuffingF`. -/
def unsymDuffingF' (x : ℝ) : ℝ := 2 + 2 * x - 3 * x ^ 2

lemma unsymDuffingF'_def (x : ℝ) : unsymDuffingF' x = 2 + 2 * x - 3 * x ^ 2 := rfl

/-- Second derivative `f''(x) = 2 - 6 * x` of `unsymDuffingF`. -/
def unsymDuffingF'' (x : ℝ) : ℝ := 2 - 6 * x

lemma unsymDuffingF''_def (x : ℝ) : unsymDuffingF'' x = 2 - 6 * x := rfl

/-- `unsymDuffingF` has derivative `unsymDuffingF' x` at every `x : ℝ`. -/
theorem hasDerivAt_unsymDuffingF (x : ℝ) : HasDerivAt unsymDuffingF (unsymDuffingF' x) x := by
  have heq : unsymDuffingF = fun u : ℝ ↦ 2 * u + u ^ 2 - u ^ 3 := by
    ext u
    rw [unsymDuffingF_def]
    ring
  rw [heq, unsymDuffingF'_def]
  have h := (((hasDerivAt_id x).const_mul (2 : ℝ)).add ((hasDerivAt_id x).pow 2)).sub
    ((hasDerivAt_id x).pow 3)
  exact h.congr_deriv (by norm_num)

/-- `unsymDuffingF'` has derivative `unsymDuffingF'' x` at every `x : ℝ`. -/
theorem hasDerivAt_unsymDuffingF' (x : ℝ) : HasDerivAt unsymDuffingF' (unsymDuffingF'' x) x := by
  have h := ((hasDerivAt_const x (2 : ℝ)).add ((hasDerivAt_id x).const_mul (2 : ℝ))).sub
    (((hasDerivAt_id x).pow 2).const_mul (3 : ℝ))
  have h1 : HasDerivAt unsymDuffingF' (0 + 2 * 1 - 3 * ((2 : ℕ) * id x ^ (2 - 1) * 1)) x :=
    h.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ (unsymDuffingF'_def u).symm)
  exact h1.congr_deriv (by rw [unsymDuffingF''_def]; norm_num; ring)

/-- Equilibria of the unsymmetric Duffing oscillator on `l₁ = 0` are precisely `x ∈ {-1, 0, 2}`. -/
theorem unsymDuffingF_eq_zero_iff (x : ℝ) :
    unsymDuffingF x = 0 ↔ x = -1 ∨ x = 0 ∨ x = 2 := by
  rw [unsymDuffingF_def]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h2
    · rcases mul_eq_zero.mp h1 with rfl | h1'
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr (by linarith))
  · rintro (rfl | rfl | rfl) <;> norm_num

/-- Stability signs of `unsymDuffingF'` at the three equilibria: stable wells at `-1` (`f' = -3`)
and `2` (`f' = -6`), separated by an unstable saddle at `0` (`f' = 2`). -/
theorem unsymDuffingF'_equilibria_signs :
    unsymDuffingF' (-1) = -3 ∧ unsymDuffingF' (-1) < 0 ∧
      unsymDuffingF' 0 = 2 ∧ 0 < unsymDuffingF' 0 ∧
      unsymDuffingF' 2 = -6 ∧ unsymDuffingF' 2 < 0 := by
  rw [unsymDuffingF'_def, unsymDuffingF'_def, unsymDuffingF'_def]
  norm_num

/-- Exact leading-order singular action for switching from the left well `x = -1` to the saddle
`x = 0` in the unsymmetric Duffing oscillator: `∫_{-1}^0 (-2 * unsymDuffingF x) dx = 5 / 6`. -/
theorem unsymDuffing_singularAction_left :
    ∫ x in (-1 : ℝ)..0, (-2 * unsymDuffingF x) = 5 / 6 := by
  let F : ℝ → ℝ := fun x ↦ x ^ 4 / 2 - 2 * x ^ 3 / 3 - 2 * x ^ 2
  have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 0, HasDerivAt F (-2 * unsymDuffingF x) x := fun x _ ↦ by
    have h := ((((hasDerivAt_id x).pow 4).div_const 2).sub
      ((((hasDerivAt_id x).pow 3).const_mul 2).div_const 3)).sub
      (((hasDerivAt_id x).pow 2).const_mul 2)
    refine h.congr_deriv ?_
    rw [unsymDuffingF_def]
    norm_num
    ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ -2 * unsymDuffingF x) volume (-1) 0 := by
    have hcont : Continuous (fun x : ℝ ↦ -2 * unsymDuffingF x) := by
      simp only [unsymDuffingF_def]
      fun_prop
    exact hcont.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num [F]

/-- Exact leading-order singular action for switching from the right well `x = 2` to the saddle
`x = 0` in the unsymmetric Duffing oscillator: `∫_2^0 (-2 * unsymDuffingF x) dx = 16 / 3`. -/
theorem unsymDuffing_singularAction_right :
    ∫ x in (2 : ℝ)..0, (-2 * unsymDuffingF x) = 16 / 3 := by
  let F : ℝ → ℝ := fun x ↦ x ^ 4 / 2 - 2 * x ^ 3 / 3 - 2 * x ^ 2
  have hderiv : ∀ x ∈ Set.uIcc (2 : ℝ) 0, HasDerivAt F (-2 * unsymDuffingF x) x := fun x _ ↦ by
    have h := ((((hasDerivAt_id x).pow 4).div_const 2).sub
      ((((hasDerivAt_id x).pow 3).const_mul 2).div_const 3)).sub
      (((hasDerivAt_id x).pow 2).const_mul 2)
    refine h.congr_deriv ?_
    rw [unsymDuffingF_def]
    norm_num
    ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ -2 * unsymDuffingF x) volume 2 0 := by
    have hcont : Continuous (fun x : ℝ ↦ -2 * unsymDuffingF x) := by
      simp only [unsymDuffingF_def]
      fun_prop
    exact hcont.intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num [F]

/-! ### 4. Table 1 Perturbation Scaling Coefficients -/

/-- Base-10 MFPT scaling coefficient `C_S * 100` predicted by the perturbation action
`R(ε) = 1 / 2 - (1 / 4) * ε ^ 2` (Table 1 of `arXiv:1307.7581v2`). -/
noncomputable def duffingScalingCoeff (ε : ℝ) : ℝ :=
  (1 / 2 - 1 / 4 * ε ^ 2) / (2 * Real.log 10) * 100

lemma duffingScalingCoeff_def (ε : ℝ) :
    duffingScalingCoeff ε = (1 / 2 - 1 / 4 * ε ^ 2) / (2 * Real.log 10) * 100 := rfl

private lemma log_ten_bounds :
    (2.3025850926 : ℝ) < Real.log 10 ∧ Real.log 10 < 2.3025850934 := by
  rw [Real.log_ten_eq]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_five_gt_d9, Real.log_five_lt_d9]

private lemma duffingScalingCoeff_bounds {ε lo hi : ℝ}
    (hnum : 0 ≤ 1 / 2 - 1 / 4 * ε ^ 2)
    (hlo : lo * (2 * 2.3025850934) < (1 / 2 - 1 / 4 * ε ^ 2) * 100)
    (hhi : (1 / 2 - 1 / 4 * ε ^ 2) * 100 < hi * (2 * 2.3025850926)) :
    lo < duffingScalingCoeff ε ∧ duffingScalingCoeff ε < hi := by
  obtain ⟨hlog_lo, hlog_hi⟩ := log_ten_bounds
  have hden_pos : 0 < 2 * Real.log 10 := by linarith
  rw [duffingScalingCoeff_def]
  constructor
  · have hstep : lo * (2 * Real.log 10) < (1 / 2 - 1 / 4 * ε ^ 2) * 100 := by
      have hlo_nonneg : 0 ≤ lo ∨ lo < 0 := le_or_gt 0 lo
      rcases hlo_nonneg with h0 | h0
      · nlinarith
      · nlinarith
    have hdiv : lo < (1 / 2 - 1 / 4 * ε ^ 2) * 100 / (2 * Real.log 10) :=
      (lt_div_iff₀ hden_pos).mpr hstep
    linarith [mul_div_right_comm (1 / 2 - 1 / 4 * ε ^ 2) (100 : ℝ) (2 * Real.log 10)]
  · have hstep : (1 / 2 - 1 / 4 * ε ^ 2) * 100 < hi * (2 * Real.log 10) := by
      have hhi_pos : 0 < hi := by nlinarith
      nlinarith
    have hdiv : (1 / 2 - 1 / 4 * ε ^ 2) * 100 / (2 * Real.log 10) < hi :=
      (div_lt_iff₀ hden_pos).mpr hstep
    linarith [mul_div_right_comm (1 / 2 - 1 / 4 * ε ^ 2) (100 : ℝ) (2 * Real.log 10)]

/-- Table 1, row 1 (`ε = 0.001`): `duffingScalingCoeff 0.001 ∈ (10.8573, 10.8574)`, rounding to
`10.86` (`10.855 < C_S * 100 < 10.865`). -/
theorem duffingScalingCoeff_001 :
    10.8573 < duffingScalingCoeff 0.001 ∧ duffingScalingCoeff 0.001 < 10.8574 :=
  duffingScalingCoeff_bounds (by norm_num) (by norm_num) (by norm_num)

/-- Table 1, row 2 (`ε = 0.003`): `duffingScalingCoeff 0.003 ∈ (10.8573, 10.8574)`, rounding to
`10.86` (`10.855 < C_S * 100 < 10.865`). -/
theorem duffingScalingCoeff_003 :
    10.8573 < duffingScalingCoeff 0.003 ∧ duffingScalingCoeff 0.003 < 10.8574 :=
  duffingScalingCoeff_bounds (by norm_num) (by norm_num) (by norm_num)

/-- Table 1, row 3 (`ε = 0.01`): `duffingScalingCoeff 0.01 ∈ (10.8568, 10.8569)`, rounding to
`10.86` (`10.855 < C_S * 100 < 10.865`). -/
theorem duffingScalingCoeff_01 :
    10.8568 < duffingScalingCoeff 0.01 ∧ duffingScalingCoeff 0.01 < 10.8569 :=
  duffingScalingCoeff_bounds (by norm_num) (by norm_num) (by norm_num)

/-- Table 1, row 4 (`ε = 0.1`): `duffingScalingCoeff 0.1 ∈ (10.8030, 10.8031)`, rounding to
`10.80` (`10.795 < C_S * 100 < 10.805`). -/
theorem duffingScalingCoeff_1 :
    10.8030 < duffingScalingCoeff 0.1 ∧ duffingScalingCoeff 0.1 < 10.8031 :=
  duffingScalingCoeff_bounds (by norm_num) (by norm_num) (by norm_num)

/-- Table 1, row 5 (`ε = 0.2`): `duffingScalingCoeff 0.2 ∈ (10.6402, 10.6403)`, rounding to
`10.64` (`10.635 < C_S * 100 < 10.645`). -/
theorem duffingScalingCoeff_2 :
    10.6402 < duffingScalingCoeff 0.2 ∧ duffingScalingCoeff 0.2 < 10.6403 :=
  duffingScalingCoeff_bounds (by norm_num) (by norm_num) (by norm_num)

/-- Table 1, row 6 (`ε = 0.5`): `duffingScalingCoeff 0.5 ∈ (9.5001, 9.5003)`, rounding to
`9.500` (`9.4995 < C_S * 100 < 9.5005`). -/
theorem duffingScalingCoeff_5 :
    9.5001 < duffingScalingCoeff 0.5 ∧ duffingScalingCoeff 0.5 < 9.5003 :=
  duffingScalingCoeff_bounds (by norm_num) (by norm_num) (by norm_num)

/-- Table 1, row 7 (`ε = 1.0`): `duffingScalingCoeff 1.0 ∈ (5.4286, 5.4288)` (note that Table 1
truncates `5.42868...` to `5.428`). -/
theorem duffingScalingCoeff_10 :
    5.4286 < duffingScalingCoeff 1.0 ∧ duffingScalingCoeff 1.0 < 5.4288 :=
  duffingScalingCoeff_bounds (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_1307_7581
