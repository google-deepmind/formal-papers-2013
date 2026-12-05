module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Naz, F. M. Mahomed, Azam Chaudhry, "A
   Partial Hamiltonian Approach for Current Value Hamiltonian Systems", arXiv:1306.2740,
   https://arxiv.org/abs/1306.2740, DOI: https://doi.org/10.1016/j.cnsns.2014.03.023. Original
   paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Papers.arxiv_1306_2740.PartialHamiltonian

/-!
# Linear-Quadratic Illustrative Current-Value Control Example

This module formalizes Section 3 (*"A Simple illustrative example"*) of R. Naz, F. M. Mahomed,
and Azam Chaudhry, *"A Partial Hamiltonian Approach for Current Value Hamiltonian Systems"*
(`arXiv:1306.2740v1`), under standard Lean axioms.

## Main declarations

- `illustrativePayoff`, `illustrativeObjective`, `illustrativeControlH`, `illustrativeFeedbackU`,
  `illustrativeReducedH`, `illustrativeDiscountForce`, `IsIllustrativePontryaginFOC`,
  `IsIllustrativeSystemSol`, `isIllustrativePontryaginFOC_iff_systemSol`,
  `isIllustrativeSystemSol_iff_currentValueHamiltonSol`, `illustrativeSystemSol_iff_secondOrderODE`:
  running payoff, discounted objective, current-value control Hamiltonian, Pontryagin optimality
  conditions, envelope reduction to a scalar current-value Hamiltonian system, and elimination to a
  second-order scalar differential equation.
- `IllustrativeEq23At`, `IllustrativeSplitPDEsAt`, `illustrativeEq23_forall_u_iff_splitPDEs`,
  `illustrativeXiFrom`, `illustrativeEtaFrom`, `illustrativeGaugeFrom`,
  `illustrativeFirstThreePDEs_iff_exists_abd`, `IllustrativeRepairedODESystemAt`,
  `illustrativeFourthPDE_iff_repairedODESystem`, `printedIllustrativeEq29Residual`,
  `counterexample_printedIllustrativeEq29`: determining partial differential equations, exact
  polynomial-in-`q` gauge representation, repaired third-order coefficient equation, and genuine
  positive-parameter counterexample to the printed coefficient equation.
- `illustrativeBenchmarkODESystem_iff`, `illustrativeGen1`..`illustrativeGen5`,
  `illustrativeGauge1`..`illustrativeGauge5`, `linearIndependent_illustrativeGens`,
  `illustrativeGen4_pointSymmetry_firstEq_iff`, `illustrativeGen4_pointSymmetry_secondEq_eval`,
  `not_eventually_isCurrentValuePointSymmetryAt_illustrativeGen4`,
  `illustrativeI1`..`illustrativeI5`, `printedIllustrativeI1`,
  `counterexample_printedIllustrativeI1_not_const`, `illustrativeI4I5Equiv` (in
  `IllustrativeSolutions`): 6-parameter ODE solution for `α = γ = r = 1, β = 2`, five partial
  Hamiltonian operators, failure of point-symmetry prolongation, conserved first integrals, and
  counterexample to printed `I₁`.
- `printedIllustrativeQ`, `not_hasDerivAt_printedIllustrativeQ`, `illustrativeRepairedQ`,
  `hasDerivAt_illustrativeReducedODE_iff_repairedQ`, `isIllustrativeSystemSol_benchmark_iff`,
  `illustrativeOptQ`, `illustrativeOptU`, `illustrativeOptP`, `illustrativeOpt_isTransversalUnique`,
  `limsup_illustrativeObjective_sub_opt_le_zero`, `tendsto_illustrativeObjective_opt` (in
  `IllustrativeSolutions`): first-order reduction via `I₄ = A₁`, counterexample to printed
  closed-form state formula, repaired general solution, unique transversal trajectory, and
  infinite-horizon optimality.

## Source correspondence

- Equations `(12)`–`(20)` and `(d)`: `illustrativePayoff`, `illustrativeObjective`,
  `illustrativeControlH`, `IsIllustrativePontryaginFOC`, `IsIllustrativeSystemSol`,
  `isIllustrativePontryaginFOC_iff_systemSol`, `illustrativeFeedbackU`, `illustrativeReducedH`,
  `isIllustrativeSystemSol_iff_currentValueHamiltonSol`,
  `isCurrentValueHamiltonSolOn_illustrativeBenchmark_iff`,
  `illustrativeSystemSol_iff_secondOrderODE`.
- Equations `(22)`–`(31)`: `satisfiesPartialHamiltonianEqAt_illustrative_iff_eq22`,
  `IllustrativeEq23At`, `satisfiesPartialHamiltonianEqAt_illustrative_forall_p_iff_eq23`,
  `IllustrativeSplitPDEsAt`, `illustrativeEq23_forall_u_iff_splitPDEs`, `illustrativeXiFrom`,
  `illustrativeEtaFrom`, `illustrativeGaugeFrom`, `illustrativeFirstThreePDEs_iff_exists_abd`,
  `IllustrativeRepairedODESystemAt`, `illustrativeFourthPDE_iff_repairedODESystem`.
- Equations `(32)`–`(40)` and `(d)` non-symmetry remark: formalized in `IllustrativeSolutions`.

## Mathematical notes

1. **Coefficient of `a'(t)` in the `q²` determining equation**: Differentiating the `α r^2 a(t) q^2`
   term of `B` in Eq. `(28)` and substituting into Eq. `(27)` gives the coefficient
   `(α r^2 - 2 β) a'(t)` rather than `(α r - 2 β) a'(t)` as printed in Eq. `(29)`. The two
   expressions coincide at `r = 1` (used in Eq. `(32)`), so Eqs. `(32)`–`(34)` are unaffected, while
   for `r ≠ 0, 1` they differ (`counterexample_printedIllustrativeEq29` at
   `α = 1, β = 2, γ = 1/2, r = 2`).
2. **First integral `I₁` and closed-form `q(t)`**: The exact conserved quantity `I₁` and particular
   solution term `-(A₁ / 6) e^{-t}` for `q̇ = (4 q + A₁ e^{-t}) / 2` are formalized and compared
   with the printed expressions in `IllustrativeSolutions`.
-/

@[expose] public section

open Filter Interval MeasureTheory Metric Set Topology
open scoped ContDiff

namespace Papers.arxiv_1306_2740

/-! ### 1. Control Hamiltonian, Pontryagin FOCs & Reduced Non-Canonical System -/

/-- Quadratic running payoff `α q - β q² - α u² - γ u` for the scalar linear-quadratic control
problem. -/
def illustrativePayoff (α β γ q u : ℝ) : ℝ :=
  α * q - β * q ^ 2 - α * u ^ 2 - γ * u

theorem illustrativePayoff_def (α β γ : ℝ) :
    illustrativePayoff α β γ = fun q u ↦ α * q - β * q ^ 2 - α * u ^ 2 - γ * u := rfl

@[simp, grind =]
theorem illustrativePayoff_apply (α β γ q u : ℝ) :
    illustrativePayoff α β γ q u = α * q - β * q ^ 2 - α * u ^ 2 - γ * u := rfl

/-- Finite-horizon discounted objective
`∫ t in 0..T, e^{-r t} illustrativePayoff(q(t), u(t))` over `[0, T]`. -/
noncomputable def illustrativeObjective (α β γ r : ℝ) (q u : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, Real.exp (-r * t) * illustrativePayoff α β γ (q t) (u t)

theorem illustrativeObjective_def (α β γ r : ℝ) (q u : ℝ → ℝ) :
    illustrativeObjective α β γ r q u =
      fun T ↦ ∫ t in (0 : ℝ)..T, Real.exp (-r * t) * illustrativePayoff α β γ (q t) (u t) := rfl

@[simp, grind =]
theorem illustrativeObjective_apply (α β γ r : ℝ) (q u : ℝ → ℝ) (T : ℝ) :
    illustrativeObjective α β γ r q u T =
      ∫ t in (0 : ℝ)..T, Real.exp (-r * t) * illustrativePayoff α β γ (q t) (u t) := rfl

/-- Current-value Pontryagin control Hamiltonian
`H(t, q, p, u) = α q - β q² - α u² - γ u + p u`. -/
def illustrativeControlH (α β γ : ℝ) (_t q p u : ℝ) : ℝ :=
  α * q - β * q ^ 2 - α * u ^ 2 - γ * u + p * u

theorem illustrativeControlH_def (α β γ : ℝ) :
    illustrativeControlH α β γ =
      fun _t q p u ↦ α * q - β * q ^ 2 - α * u ^ 2 - γ * u + p * u := rfl

@[simp, grind =]
theorem illustrativeControlH_apply (α β γ t q p u : ℝ) :
    illustrativeControlH α β γ t q p u =
      α * q - β * q ^ 2 - α * u ^ 2 - γ * u + p * u := rfl

/-- Decomposition of the current-value control Hamiltonian into running payoff plus `p u`. -/
theorem illustrativeControlH_eq_payoff_add (α β γ t q p u : ℝ) :
    illustrativeControlH α β γ t q p u = illustrativePayoff α β γ q u + p * u := rfl

/-- Partial derivative of `illustrativeControlH` with respect to the control `u`. -/
theorem deriv_illustrativeControlH_u (α β γ t q p u : ℝ) :
    deriv (fun v ↦ illustrativeControlH α β γ t q p v) u = p - 2 * α * u - γ := by
  have hd : HasDerivAt (fun v ↦ α * q - β * q ^ 2 - α * v ^ 2 - γ * v + p * v)
      (p - 2 * α * u - γ) u := by
    have h1 : HasDerivAt (fun v ↦ α * v ^ 2) (2 * α * u) u := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using (hasDerivAt_pow 2 u).const_mul α
    have h2 : HasDerivAt (fun v ↦ γ * v) γ u := by
      simpa using (hasDerivAt_id u).const_mul γ
    have h3 : HasDerivAt (fun v ↦ p * v) p u := by
      simpa using (hasDerivAt_id u).const_mul p
    exact ((((hasDerivAt_const u (α * q - β * q ^ 2)).sub h1).sub h2).add h3).congr_deriv (by ring)
  exact hd.deriv

/-- Partial derivative of `illustrativeControlH` with respect to the costate `p`. -/
theorem deriv_illustrativeControlH_p (α β γ t q p u : ℝ) :
    deriv (fun y ↦ illustrativeControlH α β γ t q y u) p = u := by
  have hd : HasDerivAt (fun y ↦ α * q - β * q ^ 2 - α * u ^ 2 - γ * u + y * u) u p := by
    simpa using ((hasDerivAt_id p).mul_const u).const_add
      (α * q - β * q ^ 2 - α * u ^ 2 - γ * u)
  exact hd.deriv

/-- Partial derivative of `illustrativeControlH` with respect to the state `q`. -/
theorem deriv_illustrativeControlH_q (α β γ t q p u : ℝ) :
    deriv (fun x ↦ illustrativeControlH α β γ t x p u) q = α - 2 * β * q := by
  have hd : HasDerivAt (fun x ↦ α * x - β * x ^ 2 - α * u ^ 2 - γ * u + p * u)
      (α - 2 * β * q) q := by
    have h1 : HasDerivAt (fun x ↦ α * x) α q := by
      simpa using (hasDerivAt_id q).const_mul α
    have h2 : HasDerivAt (fun x ↦ β * x ^ 2) (2 * β * q) q := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using (hasDerivAt_pow 2 q).const_mul β
    exact ((((h1.sub h2).sub_const (α * u ^ 2)).sub_const (γ * u)).add_const
      (p * u)).congr_deriv (by ring)
  exact hd.deriv

/-- Partial derivative of `illustrativeControlH` with respect to time `t` vanishes. -/
theorem deriv_illustrativeControlH_t (α β γ t q p u : ℝ) :
    deriv (fun s ↦ illustrativeControlH α β γ s q p u) t = 0 := by
  simp [illustrativeControlH]

/-- Current-value Pontryagin first-order necessary conditions `∂H/∂u = 0`, `q̇ = ∂H/∂p`, and
`ṗ = -∂H/∂q + r p` on a time domain `J`. -/
def IsIllustrativePontryaginFOC (α β γ r : ℝ) (q p u : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ∀ t ∈ J,
    deriv (fun v ↦ illustrativeControlH α β γ t (q t) (p t) v) (u t) = 0 ∧
    HasDerivAt q (deriv (fun y ↦ illustrativeControlH α β γ t (q t) y (u t)) (p t)) t ∧
    HasDerivAt p (-deriv (fun x ↦ illustrativeControlH α β γ t x (p t) (u t)) (q t) + r * p t) t

theorem isIllustrativePontryaginFOC_iff (α β γ r : ℝ) (q p u : ℝ → ℝ) (J : Set ℝ) :
    IsIllustrativePontryaginFOC α β γ r q p u J ↔
      ∀ t ∈ J,
        deriv (fun v ↦ illustrativeControlH α β γ t (q t) (p t) v) (u t) = 0 ∧
        HasDerivAt q (deriv (fun y ↦ illustrativeControlH α β γ t (q t) y (u t)) (p t)) t ∧
        HasDerivAt p
          (-deriv (fun x ↦ illustrativeControlH α β γ t x (p t) (u t)) (q t) + r * p t) t :=
  Iff.rfl

/-- Explicit algebraic-differential state-costate-control system `p = 2 α u + γ`, `q̇ = u`, and
`ṗ = 2 β q - α + p r` on `J`. -/
def IsIllustrativeSystemSol (α β γ r : ℝ) (q p u : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ∀ t ∈ J,
    p t = 2 * α * u t + γ ∧
    HasDerivAt q (u t) t ∧
    HasDerivAt p (2 * β * q t - α + p t * r) t

theorem isIllustrativeSystemSol_iff (α β γ r : ℝ) (q p u : ℝ → ℝ) (J : Set ℝ) :
    IsIllustrativeSystemSol α β γ r q p u J ↔
      ∀ t ∈ J,
        p t = 2 * α * u t + γ ∧
        HasDerivAt q (u t) t ∧
        HasDerivAt p (2 * β * q t - α + p t * r) t := Iff.rfl

/-- Equivalence of the Pontryagin first-order conditions with the explicit system
`p = 2 α u + γ`, `q̇ = u`, `ṗ = 2 β q - α + p r`. -/
theorem isIllustrativePontryaginFOC_iff_systemSol (α β γ r : ℝ) (q p u : ℝ → ℝ) (J : Set ℝ) :
    IsIllustrativePontryaginFOC α β γ r q p u J ↔
      IsIllustrativeSystemSol α β γ r q p u J := by
  simp only [isIllustrativePontryaginFOC_iff, isIllustrativeSystemSol_iff,
    deriv_illustrativeControlH_u, deriv_illustrativeControlH_p, deriv_illustrativeControlH_q]
  refine forall₂_congr fun t _ ↦ ?_
  have hp_rhs : -(α - 2 * β * q t) + r * p t = 2 * β * q t - α + p t * r := by ring
  rw [hp_rhs]
  exact ⟨fun ⟨hu, hq, hp⟩ ↦ ⟨by linarith, hq, hp⟩, fun ⟨hu, hq, hp⟩ ↦ ⟨by linarith, hq, hp⟩⟩

/-- Pontryagin feedback control `u*(t, q, p) = (p - γ) / (2 α)` obtained from `p = 2 α u + γ`. -/
noncomputable def illustrativeFeedbackU (α γ : ℝ) (_t _q p : ℝ) : ℝ :=
  (p - γ) / (2 * α)

theorem illustrativeFeedbackU_def (α γ : ℝ) :
    illustrativeFeedbackU α γ = fun _t _q p ↦ (p - γ) / (2 * α) := rfl

@[simp, grind =]
theorem illustrativeFeedbackU_apply (α γ t q p : ℝ) :
    illustrativeFeedbackU α γ t q p = (p - γ) / (2 * α) := rfl

/-- Reduced phase-space current-value Hamiltonian obtained by substituting `illustrativeFeedbackU`
into `illustrativeControlH` via `reducedControlHamiltonian`. -/
noncomputable def illustrativeReducedH (α β γ : ℝ) : ℝ → ℝ → ℝ → ℝ :=
  reducedControlHamiltonian (illustrativeControlH α β γ) (illustrativeFeedbackU α γ)

theorem illustrativeReducedH_def (α β γ : ℝ) :
    illustrativeReducedH α β γ =
      reducedControlHamiltonian (illustrativeControlH α β γ) (illustrativeFeedbackU α γ) := rfl

@[simp, grind =]
theorem illustrativeReducedH_apply (α β γ t q p : ℝ) :
    illustrativeReducedH α β γ t q p =
      illustrativeControlH α β γ t q p (illustrativeFeedbackU α γ t q p) := rfl

/-- Explicit quadratic phase-space formula `α q - β q² + (p - γ)² / (4 α)` for
`illustrativeReducedH` whenever `α ≠ 0`. -/
theorem illustrativeReducedH_eq {α : ℝ} (hα : α ≠ 0) (β γ t q p : ℝ) :
    illustrativeReducedH α β γ t q p = α * q - β * q ^ 2 + (p - γ) ^ 2 / (4 * α) := by
  simp only [illustrativeReducedH_apply, illustrativeControlH_apply, illustrativeFeedbackU_apply]
  field_simp [hα]
  ring

/-- Stationarity `∂_u H(t, q, p, u*(t, q, p)) = 0` of `illustrativeFeedbackU` when `α ≠ 0`. -/
theorem deriv_illustrativeControlH_at_feedbackU {α : ℝ} (hα : α ≠ 0) (β γ t q p : ℝ) :
    deriv (illustrativeControlH α β γ t q p) (illustrativeFeedbackU α γ t q p) = 0 := by
  rw [deriv_illustrativeControlH_u, illustrativeFeedbackU_apply]
  field_simp [hα]
  ring

/-- Time partial derivative of `illustrativeReducedH` vanishes (via the Pontryagin envelope
theorem). -/
theorem deriv_illustrativeReducedH_t (α β γ t q p : ℝ) :
    deriv (fun s ↦ illustrativeReducedH α β γ s q p) t = 0 := by
  simp [illustrativeReducedH_apply]

/-- State partial derivative `∂_q H_red = α - 2 β q` of `illustrativeReducedH` via
`deriv_reducedControlHamiltonian_q`. -/
theorem deriv_illustrativeReducedH_q {α : ℝ} (hα : α ≠ 0) (β γ t q p : ℝ) :
    deriv (fun x ↦ illustrativeReducedH α β γ t x p) q = α - 2 * β * q := by
  have hHc : DifferentiableAt ℝ
      (fun z : ℝ × ℝ ↦ illustrativeControlH α β γ t z.1 p z.2)
      (q, illustrativeFeedbackU α γ t q p) := by
    have h1 : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ z.1) := contDiff_fst
    have h2 : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ z.2) := contDiff_snd
    exact (((((contDiff_const.mul h1).sub (contDiff_const.mul (h1.pow 2))).sub
      (contDiff_const.mul (h2.pow 2))).sub (contDiff_const.mul h2)).add
      (contDiff_const.mul h2)).differentiable one_ne_zero _
  have hu : DifferentiableAt ℝ (fun x ↦ illustrativeFeedbackU α γ t x p) q :=
    differentiableAt_const _
  rw [illustrativeReducedH_def,
    deriv_reducedControlHamiltonian_q hHc hu (deriv_illustrativeControlH_at_feedbackU hα β γ t q p),
    deriv_illustrativeControlH_q]

/-- Costate partial derivative `∂_p H_red = (p - γ) / (2 α)` of `illustrativeReducedH` via
`deriv_reducedControlHamiltonian_p`. -/
theorem deriv_illustrativeReducedH_p {α : ℝ} (hα : α ≠ 0) (β γ t q p : ℝ) :
    deriv (fun x ↦ illustrativeReducedH α β γ t q x) p = (p - γ) / (2 * α) := by
  have hHc : DifferentiableAt ℝ
      (fun z : ℝ × ℝ ↦ illustrativeControlH α β γ t q z.1 z.2)
      (p, illustrativeFeedbackU α γ t q p) := by
    have h1 : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ z.1) := contDiff_fst
    have h2 : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ z.2) := contDiff_snd
    exact (((contDiff_const.sub (contDiff_const.mul (h2.pow 2))).sub
      (contDiff_const.mul h2)).add (h1.mul h2)).differentiable one_ne_zero _
  have hu : DifferentiableAt ℝ (fun x ↦ illustrativeFeedbackU α γ t q x) p :=
    ((differentiableAt_id.sub_const γ).div_const (2 * α))
  rw [illustrativeReducedH_def,
    deriv_reducedControlHamiltonian_p hHc hu (deriv_illustrativeControlH_at_feedbackU hα β γ t q p),
    deriv_illustrativeControlH_p, illustrativeFeedbackU_apply]

/-- Smoothness (`C^∞`) of the lifted phase-space Hamiltonian
`scalarPhaseFun (illustrativeReducedH α β γ)`. -/
theorem contDiff_uncurry_illustrativeReducedH (α β γ : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (uncurryPhaseFun (scalarPhaseFun (illustrativeReducedH α β γ))) := by
  have hq : ContDiff ℝ k (fun z : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ z.2.1 0) :=
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
      ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ))))).contDiff
  have hp : ContDiff ℝ k (fun z : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ z.2.2 0) :=
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
      ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ))))).contDiff
  have hu : ContDiff ℝ k (fun z : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
      (z.2.2 0 - γ) / (2 * α)) := (hp.sub contDiff_const).div_const (2 * α)
  have hfun : uncurryPhaseFun (scalarPhaseFun (illustrativeReducedH α β γ)) =
      fun z ↦ α * z.2.1 0 - β * z.2.1 0 ^ 2 - α * ((z.2.2 0 - γ) / (2 * α)) ^ 2 -
        γ * ((z.2.2 0 - γ) / (2 * α)) + z.2.2 0 * ((z.2.2 0 - γ) / (2 * α)) := rfl
  rw [hfun]
  exact (((((contDiff_const.mul hq).sub (contDiff_const.mul (hq.pow 2))).sub
    (contDiff_const.mul (hu.pow 2))).sub (contDiff_const.mul hu)).add (hp.mul hu))

/-- Scalar current-value discount force `Γ(t, q, p) = r p` lifted to `Fin 1 → PhaseFun 1`. -/
def illustrativeDiscountForce (r : ℝ) : Fin 1 → PhaseFun 1 :=
  scalarForce (fun _ _ p ↦ r * p)

theorem illustrativeDiscountForce_def (r : ℝ) :
    illustrativeDiscountForce r = scalarForce (fun _ _ p ↦ r * p) := rfl

@[simp, grind =]
theorem illustrativeDiscountForce_apply (r : ℝ) (i : Fin 1) (t : ℝ) (q p : Fin 1 → ℝ) :
    illustrativeDiscountForce r i t q p = r * p 0 := rfl

/-- Smoothness (`C^∞`) of `illustrativeDiscountForce r`. -/
theorem contDiff_uncurry_illustrativeDiscountForce (r : ℝ) (i : Fin 1) {k : WithTop ℕ∞} :
    ContDiff ℝ k (uncurryPhaseFun (illustrativeDiscountForce r i)) := by
  have hp : ContDiff ℝ k (fun z : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ z.2.2 0) :=
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
      ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ))))).contDiff
  exact contDiff_const.mul hp

/-- For `α ≠ 0` (in particular `0 < α`), `(q, p, u)` solves the state-costate-control system on `J`
if and only if `u = illustrativeFeedbackU` on `J` and `(q, p)` solves the reduced current-value
Hamiltonian system `IsCurrentValueHamiltonSolOn` for `illustrativeReducedH` and
`illustrativeDiscountForce`. -/
theorem isIllustrativeSystemSol_iff_currentValueHamiltonSol {α : ℝ} (hα : α ≠ 0) (β γ r : ℝ)
    (q p u : ℝ → ℝ) (J : Set ℝ) :
    IsIllustrativeSystemSol α β γ r q p u J ↔
      (∀ t ∈ J, u t = illustrativeFeedbackU α γ t (q t) (p t)) ∧
        IsCurrentValueHamiltonSolOn (scalarPhaseFun (illustrativeReducedH α β γ))
          (illustrativeDiscountForce r) (scalarCurve q) (scalarCurve p) J := by
  rw [isIllustrativeSystemSol_iff, illustrativeDiscountForce_def,
    isCurrentValueHamiltonSolOn_scalar]
  have hp_rel (p_val u_val : ℝ) : p_val = 2 * α * u_val + γ ↔ u_val = (p_val - γ) / (2 * α) := by
    constructor <;> intro h
    · field_simp [hα]; linarith
    · rw [h]; field_simp [hα]; ring
  constructor
  · intro hsol
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rw [illustrativeFeedbackU_apply]
      exact (hp_rel (p t) (u t)).mp (hsol t ht).1
    · rcases hsol t ht with ⟨hpu, hq, hp⟩
      rw [deriv_illustrativeReducedH_p hα, deriv_illustrativeReducedH_q hα]
      have hu_eq : (p t - γ) / (2 * α) = u t := ((hp_rel (p t) (u t)).mp hpu).symm
      have hp_eq : -(α - 2 * β * q t) + r * p t = 2 * β * q t - α + p t * r := by ring
      rw [hu_eq, hp_eq]
      exact ⟨hq, hp⟩
  · rintro ⟨hu_fb, hcv⟩ t ht
    rcases hcv t ht with ⟨hq, hp⟩
    rw [deriv_illustrativeReducedH_p hα] at hq
    rw [deriv_illustrativeReducedH_q hα] at hp
    have hu_eq : u t = (p t - γ) / (2 * α) := hu_fb t ht
    have hp_eq : -(α - 2 * β * q t) + r * p t = 2 * β * q t - α + p t * r := by ring
    rw [← hu_eq] at hq
    rw [hp_eq] at hp
    exact ⟨(hp_rel (p t) (u t)).mpr hu_eq, hq, hp⟩

/-- At the benchmark parameters `α = γ = r = 1, β = 2`, the reduced current-value Hamiltonian
system is `q̇ = (1/2) p - 1/2` and `ṗ = 4 q + p - 1`. -/
theorem isCurrentValueHamiltonSolOn_illustrativeBenchmark_iff (q p : ℝ → ℝ) (J : Set ℝ) :
    IsCurrentValueHamiltonSolOn (scalarPhaseFun (illustrativeReducedH 1 2 1))
        (illustrativeDiscountForce 1) (scalarCurve q) (scalarCurve p) J ↔
      ∀ t ∈ J,
        HasDerivAt q ((1 / 2) * p t - 1 / 2) t ∧
        HasDerivAt p (4 * q t + p t - 1) t := by
  rw [illustrativeDiscountForce_def, isCurrentValueHamiltonSolOn_scalar]
  refine forall₂_congr fun t _ ↦ ?_
  rw [deriv_illustrativeReducedH_p one_ne_zero, deriv_illustrativeReducedH_q one_ne_zero]
  have h1 : (p t - 1) / (2 * 1) = (1 / 2) * p t - 1 / 2 := by ring
  have h2 : -(1 - 2 * 2 * q t) + 1 * p t = 4 * q t + p t - 1 := by ring
  rw [h1, h2]

/-- Elimination of `(p, u)` between `p = 2 α u + γ`, `q̇ = u`, and `ṗ = 2 β q - α + p r` on an
open time domain `J` yields the equivalent second-order linear scalar differential equation
`2 α q̈ - 2 α r q̇ - 2 β q = r γ - α`. -/
theorem illustrativeSystemSol_iff_secondOrderODE (α β γ r : ℝ)
    (q q' q'' : ℝ → ℝ) {J : Set ℝ} (hJ : IsOpen J)
    (hq' : ∀ t ∈ J, HasDerivAt q (q' t) t)
    (hq'' : ∀ t ∈ J, HasDerivAt q' (q'' t) t) :
    (∃ p u : ℝ → ℝ, IsIllustrativeSystemSol α β γ r q p u J) ↔
      ∀ t ∈ J, 2 * α * q'' t - 2 * α * r * q' t - 2 * β * q t = r * γ - α := by
  constructor
  · rintro ⟨p, u, hsol⟩ t ht
    have hev : p =ᶠ[𝓝 t] fun s ↦ 2 * α * q' s + γ := by
      refine Filter.eventuallyEq_of_mem (hJ.mem_nhds ht) fun s hs ↦ ?_
      have hu_eq : u s = q' s := ((hsol s hs).2.1).unique (hq' s hs)
      rw [(hsol s hs).1, hu_eq]
    have hp_deriv : HasDerivAt p (2 * α * q'' t) t :=
      (((hq'' t ht).const_mul (2 * α)).add_const γ).congr_of_eventuallyEq hev
    have hp_eq := hp_deriv.unique (hsol t ht).2.2
    have hu_t : u t = q' t := ((hsol t ht).2.1).unique (hq' t ht)
    have hp_t : p t = 2 * α * q' t + γ := by rw [(hsol t ht).1, hu_t]
    rw [hp_t] at hp_eq
    linarith
  · intro hode
    refine ⟨fun t ↦ 2 * α * q' t + γ, q', fun t ht ↦ ⟨rfl, hq' t ht, ?_⟩⟩
    have hp_deriv : HasDerivAt (fun s ↦ 2 * α * q' s + γ) (2 * α * q'' t) t :=
      ((hq'' t ht).const_mul (2 * α)).add_const γ
    refine hp_deriv.congr_deriv ?_
    linarith [hode t ht]

/-! ### 2. Partial Hamiltonian Determining PDEs, Gauge Representation & Repaired ODE -/

/-- Lift a state-time function `f(t, q)` to an extended phase-space scalar function
`fun t q _p ↦ f t q` independent of `p`. -/
def illustrativeLiftTQ (f : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ → ℝ :=
  fun t q _ ↦ f t q

theorem illustrativeLiftTQ_def (f : ℝ → ℝ → ℝ) :
    illustrativeLiftTQ f = fun t q _ ↦ f t q := rfl

@[simp, grind =]
theorem illustrativeLiftTQ_apply (f : ℝ → ℝ → ℝ) (t q p : ℝ) :
    illustrativeLiftTQ f t q p = f t q := rfl

/-- Smoothness (`C^k`) of `scalarPhaseFun (illustrativeLiftTQ f)` from smoothness of `f` on
`ℝ × ℝ`. -/
theorem contDiff_uncurry_illustrativeLiftTQ {f : ℝ → ℝ → ℝ} {k : WithTop ℕ∞}
    (hf : ContDiff ℝ k (fun z : ℝ × ℝ ↦ f z.1 z.2)) :
    ContDiff ℝ k (uncurryPhaseFun (scalarPhaseFun (illustrativeLiftTQ f))) := by
  have hproj : ContDiff ℝ k (fun z : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ (z.1, z.2.1 0)) :=
    (ContinuousLinearMap.fst ℝ ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ))).contDiff.prodMk
      (((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
        ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ))))).contDiff)
  exact hf.comp hproj

/-- Generator `ξ(t, q) ∂_t + η(t, q) ∂_q` with `(t, q)`-dependent coefficients and zero costate
component. -/
def illustrativeStateGen (ξ η : ℝ → ℝ → ℝ) : PhaseGenerator 1 :=
  scalarGenerator (illustrativeLiftTQ ξ) (illustrativeLiftTQ η) 0

theorem illustrativeStateGen_def (ξ η : ℝ → ℝ → ℝ) :
    illustrativeStateGen ξ η = scalarGenerator (illustrativeLiftTQ ξ) (illustrativeLiftTQ η) 0 :=
  rfl

/-- Independence of the scalar partial Hamiltonian determining equation from the costate
coefficient `ζ`. -/
theorem satisfiesPartialHamiltonianEqAt_illustrative_indep_zeta (ξ η B : ℝ → ℝ → ℝ)
    (ζ : ℝ → ℝ → ℝ → ℝ) (α β γ r t : ℝ) (q p : Fin 1 → ℝ) :
    SatisfiesPartialHamiltonianEqAt
        (scalarGenerator (illustrativeLiftTQ ξ) (illustrativeLiftTQ η) ζ)
        (scalarPhaseFun (illustrativeLiftTQ B))
        (scalarPhaseFun (illustrativeReducedH α β γ))
        (illustrativeDiscountForce r) t q p ↔
      SatisfiesPartialHamiltonianEqAt
        (illustrativeStateGen ξ η)
        (scalarPhaseFun (illustrativeLiftTQ B))
        (scalarPhaseFun (illustrativeReducedH α β γ))
        (illustrativeDiscountForce r) t q p := by
  rw [illustrativeStateGen_def, illustrativeDiscountForce_def,
    satisfiesPartialHamiltonianEqAt_scalar, satisfiesPartialHamiltonianEqAt_scalar]
  simp only [Pi.zero_apply, zero_mul, zero_add, add_zero]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Expanded determining equation in `(t, q, p)` for `(t, q)`-dependent `(ξ, η, B)` on the
illustrative current-value Hamiltonian system when `α ≠ 0`. -/
theorem satisfiesPartialHamiltonianEqAt_illustrative_iff_eq22 {α : ℝ} (hα : α ≠ 0) (β γ r : ℝ)
    (ξ η B : ℝ → ℝ → ℝ) (t : ℝ) (q p : Fin 1 → ℝ) :
    SatisfiesPartialHamiltonianEqAt
        (illustrativeStateGen ξ η)
        (scalarPhaseFun (illustrativeLiftTQ B))
        (scalarPhaseFun (illustrativeReducedH α β γ))
        (illustrativeDiscountForce r) t q p ↔
      let u := (p 0 - γ) / (2 * α)
      p 0 * (deriv (fun s ↦ η s (q 0)) t + u * deriv (fun x ↦ η t x) (q 0)) -
          η t (q 0) * (α - 2 * β * q 0) -
          (α * q 0 - β * q 0 ^ 2 - α * u ^ 2 - γ * u + p 0 * u) *
            (deriv (fun s ↦ ξ s (q 0)) t + u * deriv (fun x ↦ ξ t x) (q 0)) =
        deriv (fun s ↦ B s (q 0)) t + u * deriv (fun x ↦ B t x) (q 0) +
          (η t (q 0) - ξ t (q 0) * u) * (-r * p 0) := by
  rw [illustrativeStateGen_def, illustrativeDiscountForce_def,
    satisfiesPartialHamiltonianEqAt_scalar]
  simp only [deriv_const, mul_zero, add_zero,
    Pi.zero_apply, zero_mul, zero_add, deriv_illustrativeReducedH_t,
    deriv_illustrativeReducedH_q hα, deriv_illustrativeReducedH_p hα,
    illustrativeLiftTQ_apply]
  simp only [illustrativeReducedH_apply, illustrativeControlH_apply, illustrativeFeedbackU_apply]
  have hneg : -(r * p 0) = -r * p 0 := by ring
  rw [hneg]

/-- Control-parameterized determining relation at `(t, q, u)` after substituting `p = 2 α u + γ`
and `q̇ = u`. -/
def IllustrativeEq23At (α β γ r : ℝ) (ξ η B : ℝ → ℝ → ℝ) (t q u : ℝ) : Prop :=
  (2 * α * u + γ) * (deriv (fun s ↦ η s q) t + u * deriv (fun x ↦ η t x) q) -
      (deriv (fun s ↦ ξ s q) t + u * deriv (fun x ↦ ξ t x) q) *
        (α * q - β * q ^ 2 - α * u ^ 2 - γ * u + 2 * α * u ^ 2 + γ * u) -
      η t q * (α - 2 * β * q) =
    deriv (fun s ↦ B s q) t + u * deriv (fun x ↦ B t x) q +
      (η t q - ξ t q * u) * (-2 * r * α * u - γ * r)

theorem illustrativeEq23At_def (α β γ r : ℝ) (ξ η B : ℝ → ℝ → ℝ) (t q u : ℝ) :
    IllustrativeEq23At α β γ r ξ η B t q u ↔
      (2 * α * u + γ) * (deriv (fun s ↦ η s q) t + u * deriv (fun x ↦ η t x) q) -
          (deriv (fun s ↦ ξ s q) t + u * deriv (fun x ↦ ξ t x) q) *
            (α * q - β * q ^ 2 - α * u ^ 2 - γ * u + 2 * α * u ^ 2 + γ * u) -
          η t q * (α - 2 * β * q) =
        deriv (fun s ↦ B s q) t + u * deriv (fun x ↦ B t x) q +
          (η t q - ξ t q * u) * (-2 * r * α * u - γ * r) := Iff.rfl

/-- For `α ≠ 0` (in particular `0 < α`), the determining equation holds for every costate `p` at
`(t, q)` if and only if `IllustrativeEq23At` holds for every control value `u : ℝ` at `(t, q)`. -/
theorem satisfiesPartialHamiltonianEqAt_illustrative_forall_p_iff_eq23 {α : ℝ} (hα : α ≠ 0)
    (β γ r : ℝ) (ξ η B : ℝ → ℝ → ℝ) (t q : ℝ) :
    (∀ p : Fin 1 → ℝ,
        SatisfiesPartialHamiltonianEqAt
          (illustrativeStateGen ξ η)
          (scalarPhaseFun (illustrativeLiftTQ B))
          (scalarPhaseFun (illustrativeReducedH α β γ))
          (illustrativeDiscountForce r) t (fun _ ↦ q) p) ↔
      ∀ u : ℝ, IllustrativeEq23At α β γ r ξ η B t q u := by
  constructor
  · intro hall u
    have hp := (satisfiesPartialHamiltonianEqAt_illustrative_iff_eq22 hα β γ r ξ η B t
      (fun _ ↦ q) (fun _ ↦ 2 * α * u + γ)).mp (hall (fun _ ↦ 2 * α * u + γ))
    have hu_eq : ((2 * α * u + γ) - γ) / (2 * α) = u := by field_simp [hα]; ring
    dsimp only at hp
    rw [hu_eq] at hp
    rw [illustrativeEq23At_def]
    linarith
  · intro hall p
    rw [satisfiesPartialHamiltonianEqAt_illustrative_iff_eq22 hα β γ r ξ η B t (fun _ ↦ q) p]
    dsimp only
    set u := (p 0 - γ) / (2 * α)
    have hpu : p 0 = 2 * α * u + γ := by simp [u]; field_simp [hα]; ring
    have hu := (illustrativeEq23At_def α β γ r ξ η B t q u).mp (hall u)
    rw [hpu]
    linarith

/-- Separated system of four partial differential equations in `(t, q)` obtained by equating
coefficients of `u³, u², u¹, u⁰` in `IllustrativeEq23At`. -/
def IllustrativeSplitPDEsAt (α β γ r : ℝ) (ξ η B : ℝ → ℝ → ℝ) (t q : ℝ) : Prop :=
  deriv (fun x ↦ ξ t x) q = 0 ∧
  2 * α * deriv (fun x ↦ η t x) q - α * deriv (fun s ↦ ξ s q) t = 2 * α * r * ξ t q ∧
  2 * α * deriv (fun s ↦ η s q) t + γ * deriv (fun x ↦ η t x) q =
    deriv (fun x ↦ B t x) q - 2 * α * r * η t q + γ * r * ξ t q ∧
  γ * deriv (fun s ↦ η s q) t - η t q * (α - 2 * β * q) -
      deriv (fun s ↦ ξ s q) t * (α * q - β * q ^ 2) =
    deriv (fun s ↦ B s q) t - r * γ * η t q

theorem illustrativeSplitPDEsAt_iff (α β γ r : ℝ) (ξ η B : ℝ → ℝ → ℝ) (t q : ℝ) :
    IllustrativeSplitPDEsAt α β γ r ξ η B t q ↔
      deriv (fun x ↦ ξ t x) q = 0 ∧
      2 * α * deriv (fun x ↦ η t x) q - α * deriv (fun s ↦ ξ s q) t = 2 * α * r * ξ t q ∧
      2 * α * deriv (fun s ↦ η s q) t + γ * deriv (fun x ↦ η t x) q =
        deriv (fun x ↦ B t x) q - 2 * α * r * η t q + γ * r * ξ t q ∧
      γ * deriv (fun s ↦ η s q) t - η t q * (α - 2 * β * q) -
          deriv (fun s ↦ ξ s q) t * (α * q - β * q ^ 2) =
        deriv (fun s ↦ B s q) t - r * γ * η t q := Iff.rfl

private lemma cubic_coeffs_zero {c₃ c₂ c₁ c₀ : ℝ}
    (h : ∀ u : ℝ, c₃ * u ^ 3 + c₂ * u ^ 2 + c₁ * u + c₀ = 0) :
    c₃ = 0 ∧ c₂ = 0 ∧ c₁ = 0 ∧ c₀ = 0 := by
  have h0 := h 0
  have h1 := h 1
  have hm1 := h (-1)
  have h2 := h 2
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Exact polynomial-in-`u` separation equivalence (`0 < α`): `IllustrativeEq23At` holds for all
`u : ℝ` if and only if the four separated partial differential equations `IllustrativeSplitPDEsAt`
hold at `(t, q)`. -/
theorem illustrativeEq23_forall_u_iff_splitPDEs {α : ℝ} (hα : 0 < α) (β γ r : ℝ)
    (ξ η B : ℝ → ℝ → ℝ) (t q : ℝ) :
    (∀ u : ℝ, IllustrativeEq23At α β γ r ξ η B t q u) ↔
      IllustrativeSplitPDEsAt α β γ r ξ η B t q := by
  have hα_ne : α ≠ 0 := hα.ne'
  set ξt := deriv (fun s ↦ ξ s q) t
  set ξq := deriv (fun x ↦ ξ t x) q
  set ηt := deriv (fun s ↦ η s q) t
  set ηq := deriv (fun x ↦ η t x) q
  set Bt := deriv (fun s ↦ B s q) t
  set Bq := deriv (fun x ↦ B t x) q
  have hpoly (u : ℝ) : IllustrativeEq23At α β γ r ξ η B t q u ↔
      (-α * ξq) * u ^ 3 +
        (2 * α * ηq - α * ξt - 2 * α * r * ξ t q) * u ^ 2 +
        (2 * α * ηt + γ * ηq - ξq * (α * q - β * q ^ 2) -
          (Bq - 2 * α * r * η t q + γ * r * ξ t q)) * u +
        (γ * ηt - η t q * (α - 2 * β * q) - ξt * (α * q - β * q ^ 2) -
          (Bt - r * γ * η t q)) = 0 := by
    rw [illustrativeEq23At_def]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  simp_rw [hpoly, illustrativeSplitPDEsAt_iff]
  constructor
  · intro hall
    rcases cubic_coeffs_zero hall with ⟨hc3, hc2, hc1, hc0⟩
    have hξq : ξq = 0 := by
      have : α * ξq = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hα_ne
    refine ⟨hξq, by linarith, ?_, by linarith⟩
    rw [hξq, zero_mul, sub_zero] at hc1
    linarith
  · rintro ⟨hξq, h2, h1, h0⟩ u
    dsimp only [ξq, ξt, ηq, ηt, Bq, Bt] at *
    have hc3 : -α * deriv (fun x ↦ ξ t x) q = 0 := by rw [hξq, mul_zero]
    have hc2 : 2 * α * deriv (fun x ↦ η t x) q - α * deriv (fun s ↦ ξ s q) t -
        2 * α * r * ξ t q = 0 := by linarith
    have hc1 : 2 * α * deriv (fun s ↦ η s q) t + γ * deriv (fun x ↦ η t x) q -
        deriv (fun x ↦ ξ t x) q * (α * q - β * q ^ 2) -
        (deriv (fun x ↦ B t x) q - 2 * α * r * η t q + γ * r * ξ t q) = 0 := by
      rw [hξq, zero_mul, sub_zero]; linarith
    have hc0 : γ * deriv (fun s ↦ η s q) t - η t q * (α - 2 * β * q) -
        deriv (fun s ↦ ξ s q) t * (α * q - β * q ^ 2) -
        (deriv (fun s ↦ B s q) t - r * γ * η t q) = 0 := by linarith
    rw [hc3, hc2, hc1, hc0]; ring

/-- Time-coefficient ansatz `ξ(t, q) = a(t)` from integrating `∂_q ξ = 0`. -/
def illustrativeXiFrom (a : ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun t _ ↦ a t

/-- State-coefficient ansatz `η(t, q) = ((1/2) a'(t) + r a(t)) q + b(t)` from integrating the `u²`
determining equation. -/
noncomputable def illustrativeEtaFrom (r : ℝ) (a b : ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun t q ↦ ((1 / 2) * deriv a t + r * a t) * q + b t

/-- Gauge-function ansatz
`B(t, q) = α ((1/2) a''(t) + r a'(t)) q² + α r ((1/2) a'(t) + r a(t)) q² + 2 α b'(t) q +`
`2 α r b(t) q + (1/2) γ a'(t) q + d(t)` from integrating the `u¹` determining equation. -/
noncomputable def illustrativeGaugeFrom (α γ r : ℝ) (a b d : ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun t q ↦
    α * ((1 / 2) * deriv (deriv a) t + r * deriv a t) * q ^ 2 +
      α * r * ((1 / 2) * deriv a t + r * a t) * q ^ 2 +
      2 * α * deriv b t * q + 2 * α * r * b t * q +
      (1 / 2) * γ * deriv a t * q + d t

@[simp, grind =]
theorem illustrativeXiFrom_apply (a : ℝ → ℝ) (t q : ℝ) :
    illustrativeXiFrom a t q = a t := rfl

@[simp, grind =]
theorem illustrativeEtaFrom_apply (r : ℝ) (a b : ℝ → ℝ) (t q : ℝ) :
    illustrativeEtaFrom r a b t q = ((1 / 2) * deriv a t + r * a t) * q + b t := rfl

@[simp, grind =]
theorem illustrativeGaugeFrom_apply (α γ r : ℝ) (a b d : ℝ → ℝ) (t q : ℝ) :
    illustrativeGaugeFrom α γ r a b d t q =
      α * ((1 / 2) * deriv (deriv a) t + r * deriv a t) * q ^ 2 +
        α * r * ((1 / 2) * deriv a t + r * a t) * q ^ 2 +
        2 * α * deriv b t * q + 2 * α * r * b t * q +
        (1 / 2) * γ * deriv a t * q + d t := rfl

private lemma deriv_illustrativeEtaFrom_q (r : ℝ) (a b : ℝ → ℝ) (t q : ℝ) :
    deriv (fun x ↦ illustrativeEtaFrom r a b t x) q = (1 / 2) * deriv a t + r * a t := by
  have hd : HasDerivAt (fun x ↦ ((1 / 2) * deriv a t + r * a t) * x + b t)
      ((1 / 2) * deriv a t + r * a t) q := by
    simpa using ((hasDerivAt_id q).const_mul ((1 / 2) * deriv a t + r * a t)).add_const (b t)
  exact hd.deriv

private lemma deriv_illustrativeEtaFrom_t (r : ℝ) {a b : ℝ → ℝ} {t : ℝ} (q : ℝ)
    (ha : DifferentiableAt ℝ a t) (ha' : DifferentiableAt ℝ (deriv a) t)
    (hb : DifferentiableAt ℝ b t) :
    deriv (fun s ↦ illustrativeEtaFrom r a b s q) t =
      ((1 / 2) * deriv (deriv a) t + r * deriv a t) * q + deriv b t := by
  have hd : HasDerivAt (fun s ↦ ((1 / 2) * deriv a s + r * a s) * q + b s)
      (((1 / 2) * deriv (deriv a) t + r * deriv a t) * q + deriv b t) t :=
    (((ha'.hasDerivAt.const_mul (1 / 2)).add (ha.hasDerivAt.const_mul r)).mul_const q).add
      hb.hasDerivAt
  exact hd.deriv

private lemma deriv_illustrativeGaugeFrom_q (α γ r : ℝ) (a b d : ℝ → ℝ) (t q : ℝ) :
    deriv (fun x ↦ illustrativeGaugeFrom α γ r a b d t x) q =
      2 * α * ((1 / 2) * deriv (deriv a) t + r * deriv a t) * q +
        2 * α * r * ((1 / 2) * deriv a t + r * a t) * q +
        2 * α * deriv b t + 2 * α * r * b t + (1 / 2) * γ * deriv a t := by
  set c2 := α * ((1 / 2) * deriv (deriv a) t + r * deriv a t) +
    α * r * ((1 / 2) * deriv a t + r * a t)
  set c1 := 2 * α * deriv b t + 2 * α * r * b t + (1 / 2) * γ * deriv a t
  have hfun : (fun x ↦ illustrativeGaugeFrom α γ r a b d t x) =
      fun x ↦ c2 * x ^ 2 + c1 * x + d t := by
    ext x; simp [illustrativeGaugeFrom, c2, c1]; ring
  have hd : HasDerivAt (fun x ↦ c2 * x ^ 2 + c1 * x + d t) (2 * c2 * q + c1) q := by
    have hq2 : HasDerivAt (fun x ↦ c2 * x ^ 2) (2 * c2 * q) q := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using (hasDerivAt_pow 2 q).const_mul c2
    have hq1 : HasDerivAt (fun x ↦ c1 * x) c1 q := by
      simpa using (hasDerivAt_id q).const_mul c1
    exact (hq2.add hq1).add_const (d t)
  rw [hfun, hd.deriv]
  simp only [c2, c1]; ring

private lemma deriv_illustrativeGaugeFrom_t (α γ r : ℝ) {a b d : ℝ → ℝ} {t : ℝ} (q : ℝ)
    (ha : DifferentiableAt ℝ a t) (ha' : DifferentiableAt ℝ (deriv a) t)
    (ha'' : DifferentiableAt ℝ (deriv (deriv a)) t)
    (hb : DifferentiableAt ℝ b t) (hb' : DifferentiableAt ℝ (deriv b) t)
    (hd : DifferentiableAt ℝ d t) :
    deriv (fun s ↦ illustrativeGaugeFrom α γ r a b d s q) t =
      (α * ((1 / 2) * deriv (deriv (deriv a)) t + r * deriv (deriv a) t) +
          α * r * ((1 / 2) * deriv (deriv a) t + r * deriv a t)) * q ^ 2 +
        (2 * α * deriv (deriv b) t + 2 * α * r * deriv b t +
          (1 / 2) * γ * deriv (deriv a) t) * q +
        deriv d t := by
  have h1 : HasDerivAt (fun s ↦ α * ((1 / 2) * deriv (deriv a) s + r * deriv a s) * q ^ 2)
      (α * ((1 / 2) * deriv (deriv (deriv a)) t + r * deriv (deriv a) t) * q ^ 2) t :=
    (((ha''.hasDerivAt.const_mul (1 / 2)).add (ha'.hasDerivAt.const_mul r)).const_mul α).mul_const
      (q ^ 2)
  have h2 : HasDerivAt (fun s ↦ α * r * ((1 / 2) * deriv a s + r * a s) * q ^ 2)
      (α * r * ((1 / 2) * deriv (deriv a) t + r * deriv a t) * q ^ 2) t :=
    (((ha'.hasDerivAt.const_mul (1 / 2)).add (ha.hasDerivAt.const_mul r)).const_mul
      (α * r)).mul_const (q ^ 2)
  have h3 : HasDerivAt (fun s ↦ 2 * α * deriv b s * q) (2 * α * deriv (deriv b) t * q) t :=
    (hb'.hasDerivAt.const_mul (2 * α)).mul_const q
  have h4 : HasDerivAt (fun s ↦ 2 * α * r * b s * q) (2 * α * r * deriv b t * q) t :=
    (hb.hasDerivAt.const_mul (2 * α * r)).mul_const q
  have h5 : HasDerivAt (fun s ↦ (1 / 2) * γ * deriv a s * q)
      ((1 / 2) * γ * deriv (deriv a) t * q) t :=
    (ha'.hasDerivAt.const_mul ((1 / 2) * γ)).mul_const q
  have hall := (((((h1.add h2).add h3).add h4).add h5).add hd.hasDerivAt).deriv
  exact hall.trans (by ring)

/-- Forward verification: `(illustrativeXiFrom a, illustrativeEtaFrom r a b,
illustrativeGaugeFrom α γ r a b d)` satisfies the first three separated determining PDEs at every
`(t, q)` whenever `a` is twice differentiable at `t` and `b` is differentiable at `t`. -/
theorem illustrativeFrom_solves_firstThreePDEs (α γ r : ℝ) {a b : ℝ → ℝ} (d : ℝ → ℝ) {t : ℝ}
    (q : ℝ) (ha : DifferentiableAt ℝ a t) (ha' : DifferentiableAt ℝ (deriv a) t)
    (hb : DifferentiableAt ℝ b t) :
    deriv (fun x ↦ illustrativeXiFrom a t x) q = 0 ∧
    2 * α * deriv (fun x ↦ illustrativeEtaFrom r a b t x) q -
        α * deriv (fun s ↦ illustrativeXiFrom a s q) t =
      2 * α * r * illustrativeXiFrom a t q ∧
    2 * α * deriv (fun s ↦ illustrativeEtaFrom r a b s q) t +
        γ * deriv (fun x ↦ illustrativeEtaFrom r a b t x) q =
      deriv (fun x ↦ illustrativeGaugeFrom α γ r a b d t x) q -
        2 * α * r * illustrativeEtaFrom r a b t q +
        γ * r * illustrativeXiFrom a t q := by
  have hξq : deriv (fun x ↦ illustrativeXiFrom a t x) q = 0 := by simp [illustrativeXiFrom]
  have hξt : deriv (fun s ↦ illustrativeXiFrom a s q) t = deriv a t := rfl
  rw [hξq, hξt, deriv_illustrativeEtaFrom_q, deriv_illustrativeEtaFrom_t r q ha ha' hb,
    deriv_illustrativeGaugeFrom_q]
  simp only [illustrativeXiFrom_apply, illustrativeEtaFrom_apply]
  exact ⟨trivial, by ring, by ring⟩

/-- Bidirectional integration of the first three separated determining PDEs (`0 < α`): smooth
functions `(ξ, η, B)` solve the first three PDEs on `ℝ × ℝ` if and only if there exist `C²` `a`,
`C¹` `b`, and `d` representing `(ξ, η, B)` via `illustrativeXiFrom`, `illustrativeEtaFrom`, and
`illustrativeGaugeFrom`. -/
theorem illustrativeFirstThreePDEs_iff_exists_abd {α : ℝ} (hα : 0 < α) (γ r : ℝ)
    {ξ η B : ℝ → ℝ → ℝ}
    (hξ : ContDiff ℝ 2 (fun z : ℝ × ℝ ↦ ξ z.1 z.2))
    (hη : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ η z.1 z.2))
    (hB : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ B z.1 z.2)) :
    (∀ t q : ℝ,
        deriv (fun x ↦ ξ t x) q = 0 ∧
        2 * α * deriv (fun x ↦ η t x) q - α * deriv (fun s ↦ ξ s q) t = 2 * α * r * ξ t q ∧
        2 * α * deriv (fun s ↦ η s q) t + γ * deriv (fun x ↦ η t x) q =
          deriv (fun x ↦ B t x) q - 2 * α * r * η t q + γ * r * ξ t q) ↔
      ∃ a b d : ℝ → ℝ,
        ContDiff ℝ 2 a ∧ ContDiff ℝ 1 b ∧ ContDiff ℝ 1 d ∧
        ξ = illustrativeXiFrom a ∧
        η = illustrativeEtaFrom r a b ∧
        B = illustrativeGaugeFrom α γ r a b d := by
  have hα_ne : α ≠ 0 := hα.ne'
  constructor
  · intro hpde
    let a : ℝ → ℝ := fun t ↦ ξ t 0
    let b : ℝ → ℝ := fun t ↦ η t 0
    let d : ℝ → ℝ := fun t ↦ B t 0
    have ha_cd : ContDiff ℝ 2 a := hξ.comp (contDiff_id.prodMk contDiff_const)
    have hb_cd : ContDiff ℝ 1 b := hη.comp (contDiff_id.prodMk contDiff_const)
    have hd_cd : ContDiff ℝ 1 d := hB.comp (contDiff_id.prodMk contDiff_const)
    have hξ_eq : ξ = illustrativeXiFrom a := by
      ext t q
      have hdiff : DifferentiableOn ℝ (fun x ↦ ξ t x) Set.univ := fun x _ ↦
        ((hξ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)
          x).differentiableWithinAt
      have hzero : EqOn (deriv (fun x ↦ ξ t x)) 0 Set.univ := fun x _ ↦ (hpde t x).1
      exact isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ hdiff hzero
        (mem_univ q) (mem_univ 0)
    have ha_diff (t : ℝ) : DifferentiableAt ℝ a t := ha_cd.differentiable (by norm_num) t
    have ha'_diff (t : ℝ) : DifferentiableAt ℝ (deriv a) t :=
      (ContDiff.deriv' ha_cd).differentiable one_ne_zero t
    have hb_diff (t : ℝ) : DifferentiableAt ℝ b t := hb_cd.differentiable one_ne_zero t
    have hη_eq : η = illustrativeEtaFrom r a b := by
      ext t q
      let g : ℝ → ℝ := fun x ↦ η t x - ((1 / 2) * deriv a t + r * a t) * x
      have hη_x (x : ℝ) : DifferentiableAt ℝ (fun y ↦ η t y) x :=
        (hη.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero x
      have hg_deriv (x : ℝ) : HasDerivAt g 0 x := by
        have h2 := (hpde t x).2.1
        have hξt : deriv (fun s ↦ ξ s x) t = deriv a t := by rw [hξ_eq]; rfl
        have hξv : ξ t x = a t := by rw [hξ_eq]; rfl
        rw [hξt, hξv] at h2
        have hηq : deriv (fun y ↦ η t y) x = (1 / 2) * deriv a t + r * a t := by
          have : 2 * α * deriv (fun y ↦ η t y) x =
              2 * α * ((1 / 2) * deriv a t + r * a t) := by linarith
          exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hα_ne) this
        exact ((hη_x x).hasDerivAt.sub
          ((hasDerivAt_id x).const_mul ((1 / 2) * deriv a t + r * a t))).congr_deriv
          (by rw [hηq]; simp)
      have hconst := isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
        (fun x _ ↦ (hg_deriv x).differentiableAt.differentiableWithinAt)
        (fun x _ ↦ (hg_deriv x).deriv) (mem_univ q) (mem_univ 0)
      dsimp only [g] at hconst
      rw [illustrativeEtaFrom_apply]
      change η t q = ((1 / 2) * deriv a t + r * a t) * q + η t 0
      linarith
    have hB_eq : B = illustrativeGaugeFrom α γ r a b d := by
      ext t q
      let h : ℝ → ℝ := fun x ↦ B t x - illustrativeGaugeFrom α γ r a b 0 t x
      have hB_x (x : ℝ) : DifferentiableAt ℝ (fun y ↦ B t y) x :=
        (hB.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero x
      have hG_x (x : ℝ) :
          HasDerivAt (fun y ↦ illustrativeGaugeFrom α γ r a b 0 t y)
            (deriv (fun y ↦ illustrativeGaugeFrom α γ r a b 0 t y) x) x := by
        have hcd : ContDiff ℝ 1 (fun y ↦ illustrativeGaugeFrom α γ r a b 0 t y) := by
          simp only [illustrativeGaugeFrom_apply, Pi.zero_apply]
          exact (((((contDiff_const.mul (contDiff_id.pow 2)).add
            (contDiff_const.mul (contDiff_id.pow 2))).add
            (contDiff_const.mul contDiff_id)).add
            (contDiff_const.mul contDiff_id)).add
            (contDiff_const.mul contDiff_id)).add contDiff_const
        exact (hcd.differentiable one_ne_zero x).hasDerivAt
      have hh_deriv (x : ℝ) : HasDerivAt h 0 x := by
        have h3 := (hpde t x).2.2
        have hfwd := (illustrativeFrom_solves_firstThreePDEs α γ r 0 x (ha_diff t) (ha'_diff t)
          (hb_diff t)).2.2
        rw [← hξ_eq, ← hη_eq] at hfwd
        have hBq_eq : deriv (fun y ↦ B t y) x =
            deriv (fun y ↦ illustrativeGaugeFrom α γ r a b 0 t y) x := by linarith
        exact ((hB_x x).hasDerivAt.sub (hG_x x)).congr_deriv (by linarith)
      have hconst := isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
        (fun x _ ↦ (hh_deriv x).differentiableAt.differentiableWithinAt)
        (fun x _ ↦ (hh_deriv x).deriv) (mem_univ q) (mem_univ 0)
      have h0 : illustrativeGaugeFrom α γ r a b 0 t 0 = 0 := by simp [illustrativeGaugeFrom]
      have hsplit : illustrativeGaugeFrom α γ r a b d t q =
          illustrativeGaugeFrom α γ r a b 0 t q + B t 0 := by
        simp [illustrativeGaugeFrom, d]
      dsimp only [h] at hconst
      rw [h0, sub_zero] at hconst
      linarith
    exact ⟨a, b, d, ha_cd, hb_cd, hd_cd, hξ_eq, hη_eq, hB_eq⟩
  · rintro ⟨a, b, d, ha_cd, hb_cd, _, rfl, rfl, rfl⟩ t q
    exact illustrativeFrom_solves_firstThreePDEs α γ r d q
      (ha_cd.differentiable (by norm_num) t)
      ((ContDiff.deriv' ha_cd).differentiable one_ne_zero t)
      (hb_cd.differentiable one_ne_zero t)

/-- Repaired system of three ordinary differential equations in `(a, b, d)` at time `t` obtained
by substituting the gauge representation into the `u⁰` determining PDE and equating powers of `q`
(with exact coefficient `(α r² - 2 β) a'(t)` on `q²`). -/
def IllustrativeRepairedODESystemAt (α β γ r : ℝ) (a b d : ℝ → ℝ) (t : ℝ) : Prop :=
  (1 / 2) * α * deriv (deriv (deriv a)) t + (3 / 2) * α * r * deriv (deriv a) t +
      (α * r ^ 2 - 2 * β) * deriv a t - 2 * β * r * a t = 0 ∧
  (3 / 2) * (r * γ - α) * deriv a t + r * (r * γ - α) * a t + 2 * b t * β =
    2 * α * deriv (deriv b) t + 2 * α * r * deriv b t ∧
  γ * deriv b t - α * b t + γ * r * b t = deriv d t

theorem illustrativeRepairedODESystemAt_iff (α β γ r : ℝ) (a b d : ℝ → ℝ) (t : ℝ) :
    IllustrativeRepairedODESystemAt α β γ r a b d t ↔
      (1 / 2) * α * deriv (deriv (deriv a)) t + (3 / 2) * α * r * deriv (deriv a) t +
          (α * r ^ 2 - 2 * β) * deriv a t - 2 * β * r * a t = 0 ∧
      (3 / 2) * (r * γ - α) * deriv a t + r * (r * γ - α) * a t + 2 * b t * β =
        2 * α * deriv (deriv b) t + 2 * α * r * deriv b t ∧
      γ * deriv b t - α * b t + γ * r * b t = deriv d t := Iff.rfl

private lemma quad_coeffs_zero {c₂ c₁ c₀ : ℝ}
    (h : ∀ q : ℝ, c₂ * q ^ 2 + c₁ * q + c₀ = 0) :
    c₂ = 0 ∧ c₁ = 0 ∧ c₀ = 0 := by
  have h0 := h 0
  have h1 := h 1
  have hm1 := h (-1)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Substituting `(illustrativeXiFrom a, illustrativeEtaFrom r a b,
illustrativeGaugeFrom α γ r a b d)` into the `u⁰` determining PDE holds for all `q : ℝ` if and
only if `IllustrativeRepairedODESystemAt` holds at `t`. -/
theorem illustrativeFourthPDE_iff_repairedODESystem (α β γ r : ℝ) {a b d : ℝ → ℝ} {t : ℝ}
    (ha : DifferentiableAt ℝ a t) (ha' : DifferentiableAt ℝ (deriv a) t)
    (ha'' : DifferentiableAt ℝ (deriv (deriv a)) t)
    (hb : DifferentiableAt ℝ b t) (hb' : DifferentiableAt ℝ (deriv b) t)
    (hd : DifferentiableAt ℝ d t) :
    (∀ q : ℝ,
        γ * deriv (fun s ↦ illustrativeEtaFrom r a b s q) t -
            illustrativeEtaFrom r a b t q * (α - 2 * β * q) -
            deriv (fun s ↦ illustrativeXiFrom a s q) t * (α * q - β * q ^ 2) =
          deriv (fun s ↦ illustrativeGaugeFrom α γ r a b d s q) t -
            r * γ * illustrativeEtaFrom r a b t q) ↔
      IllustrativeRepairedODESystemAt α β γ r a b d t := by
  have hpoly (q : ℝ) :
      (γ * deriv (fun s ↦ illustrativeEtaFrom r a b s q) t -
          illustrativeEtaFrom r a b t q * (α - 2 * β * q) -
          deriv (fun s ↦ illustrativeXiFrom a s q) t * (α * q - β * q ^ 2) =
        deriv (fun s ↦ illustrativeGaugeFrom α γ r a b d s q) t -
          r * γ * illustrativeEtaFrom r a b t q) ↔
        ((1 / 2) * α * deriv (deriv (deriv a)) t + (3 / 2) * α * r * deriv (deriv a) t +
            (α * r ^ 2 - 2 * β) * deriv a t - 2 * β * r * a t) * q ^ 2 +
          (2 * α * deriv (deriv b) t + 2 * α * r * deriv b t -
            ((3 / 2) * (r * γ - α) * deriv a t + r * (r * γ - α) * a t + 2 * b t * β)) * q +
          (deriv d t - (γ * deriv b t - α * b t + γ * r * b t)) = 0 := by
    have hξt : deriv (fun s ↦ illustrativeXiFrom a s q) t = deriv a t := rfl
    rw [hξt, deriv_illustrativeEtaFrom_t r q ha ha' hb,
      deriv_illustrativeGaugeFrom_t α γ r q ha ha' ha'' hb hb' hd]
    simp only [illustrativeEtaFrom_apply]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  simp_rw [hpoly, illustrativeRepairedODESystemAt_iff]
  constructor
  · intro hall
    rcases quad_coeffs_zero hall with ⟨h2, h1, h0⟩
    exact ⟨h2, by linarith, by linarith⟩
  · rintro ⟨h2, h1, h0⟩ q
    have hc1 : 2 * α * deriv (deriv b) t + 2 * α * r * deriv b t -
        ((3 / 2) * (r * γ - α) * deriv a t + r * (r * γ - α) * a t + 2 * b t * β) = 0 := by
      linarith
    have hc0 : deriv d t - (γ * deriv b t - α * b t + γ * r * b t) = 0 := by linarith
    rw [h2, hc1, hc0]; ring

/-- Residual of the printed third-order coefficient equation with `(α r - 2 β) a'(t)` in place of
`(α r² - 2 β) a'(t)`. -/
noncomputable def printedIllustrativeEq29Residual (α β r : ℝ) (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * α * deriv (deriv (deriv a)) t + (3 / 2) * α * r * deriv (deriv a) t +
    (α * r - 2 * β) * deriv a t - 2 * β * r * a t

@[simp, grind =]
theorem printedIllustrativeEq29Residual_apply (α β r : ℝ) (a : ℝ → ℝ) (t : ℝ) :
    printedIllustrativeEq29Residual α β r a t =
      (1 / 2) * α * deriv (deriv (deriv a)) t + (3 / 2) * α * r * deriv (deriv a) t +
        (α * r - 2 * β) * deriv a t - 2 * β * r * a t := rfl

private lemma deriv_exp_const_mul (μ : ℝ) :
    deriv (fun t : ℝ ↦ Real.exp (μ * t)) = fun t ↦ μ * Real.exp (μ * t) := by
  ext t
  have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (μ * s)) (Real.exp (μ * t) * (μ * 1)) t :=
    ((hasDerivAt_id t).const_mul μ).exp
  exact hd.deriv.trans (by ring)

private lemma iter_deriv_exp_const_mul (μ : ℝ) :
    deriv (fun t : ℝ ↦ Real.exp (μ * t)) = (fun t ↦ μ * Real.exp (μ * t)) ∧
    deriv (deriv (fun t : ℝ ↦ Real.exp (μ * t))) = (fun t ↦ μ ^ 2 * Real.exp (μ * t)) ∧
    deriv (deriv (deriv (fun t : ℝ ↦ Real.exp (μ * t)))) =
      (fun t ↦ μ ^ 3 * Real.exp (μ * t)) := by
  have h1 := deriv_exp_const_mul μ
  have h2 : deriv (fun t : ℝ ↦ μ * Real.exp (μ * t)) = fun t ↦ μ ^ 2 * Real.exp (μ * t) := by
    ext t
    have hd : HasDerivAt (fun s : ℝ ↦ μ * Real.exp (μ * s))
        (μ * (Real.exp (μ * t) * (μ * 1))) t :=
      (((hasDerivAt_id t).const_mul μ).exp).const_mul μ
    exact hd.deriv.trans (by ring)
  have h3 : deriv (fun t : ℝ ↦ μ ^ 2 * Real.exp (μ * t)) =
      fun t ↦ μ ^ 3 * Real.exp (μ * t) := by
    ext t
    have hd : HasDerivAt (fun s : ℝ ↦ μ ^ 2 * Real.exp (μ * s))
        (μ ^ 2 * (Real.exp (μ * t) * (μ * 1))) t :=
      (((hasDerivAt_id t).const_mul μ).exp).const_mul (μ ^ 2)
    exact hd.deriv.trans (by ring)
  refine ⟨h1, ?_, ?_⟩
  · rw [h1, h2]
  · rw [h1, h2, h3]

/-- Genuine positive-parameter counterexample to the printed `q²` coefficient formula: with
`α = 1, β = 2, γ = 1 / 2, r = 2` (all strictly positive) and `a(t) = e^{-2 t}, b = 0, d = 0`, the
generated triple `(ξ, η, B)` satisfies `SatisfiesPartialHamiltonianEqOn` on `Set.univ`,
`IllustrativeEq23At` for all `(t, q, u)`, and `IllustrativeSplitPDEsAt` for all `(t, q)`, yet
`printedIllustrativeEq29Residual 1 2 2 a t = 4 e^{-2 t} ≠ 0` at every `t : ℝ`. -/
theorem counterexample_printedIllustrativeEq29 :
    let a : ℝ → ℝ := fun t ↦ Real.exp (-2 * t)
    let ξ := illustrativeXiFrom a
    let η := illustrativeEtaFrom 2 a 0
    let B := illustrativeGaugeFrom 1 (1 / 2) 2 a 0 0
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 / 2 ∧ (0 : ℝ) < 2 ∧
    (∀ t q : ℝ, η t q = Real.exp (-2 * t) * q) ∧
    SatisfiesPartialHamiltonianEqOn (illustrativeStateGen ξ η)
      (scalarPhaseFun (illustrativeLiftTQ B))
      (scalarPhaseFun (illustrativeReducedH 1 2 (1 / 2)))
      (illustrativeDiscountForce 2) Set.univ ∧
    (∀ t q u : ℝ, IllustrativeEq23At 1 2 (1 / 2) 2 ξ η B t q u) ∧
    (∀ t q : ℝ, IllustrativeSplitPDEsAt 1 2 (1 / 2) 2 ξ η B t q) ∧
    ∀ t : ℝ, printedIllustrativeEq29Residual 1 2 2 a t = 4 * Real.exp (-2 * t) ∧
      printedIllustrativeEq29Residual 1 2 2 a t ≠ 0 := by
  dsimp only
  set a : ℝ → ℝ := fun t ↦ Real.exp (-2 * t)
  rcases iter_deriv_exp_const_mul (-2) with ⟨ha1, ha2, ha3⟩
  have ha_cd : ContDiff ℝ 3 a := (contDiff_const.mul contDiff_id).exp
  have ha_d1 : ContDiff ℝ 2 (deriv a) := ContDiff.deriv' ha_cd
  have ha_d2 : ContDiff ℝ 1 (deriv (deriv a)) := ContDiff.deriv' ha_d1
  have hrep (t : ℝ) : IllustrativeRepairedODESystemAt 1 2 (1 / 2) 2 a 0 0 t := by
    rw [illustrativeRepairedODESystemAt_iff]
    have hd0 : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := by ext s; simp
    have hdd0 : deriv (deriv (fun _ : ℝ ↦ (0 : ℝ))) = fun _ ↦ 0 := by rw [hd0, hd0]
    change (1 / 2) * 1 * deriv (deriv (deriv a)) t + (3 / 2) * 1 * 2 * deriv (deriv a) t +
        (1 * 2 ^ 2 - 2 * 2) * deriv a t - 2 * 2 * 2 * a t = 0 ∧
      (3 / 2) * (2 * (1 / 2) - 1) * deriv a t + 2 * (2 * (1 / 2) - 1) * a t +
        2 * (fun _ : ℝ ↦ (0 : ℝ)) t * 2 =
        2 * 1 * deriv (deriv (fun _ : ℝ ↦ (0 : ℝ))) t +
          2 * 1 * 2 * deriv (fun _ : ℝ ↦ (0 : ℝ)) t ∧
      (1 / 2) * deriv (fun _ : ℝ ↦ (0 : ℝ)) t - 1 * (fun _ : ℝ ↦ (0 : ℝ)) t +
        (1 / 2) * 2 * (fun _ : ℝ ↦ (0 : ℝ)) t = deriv (fun _ : ℝ ↦ (0 : ℝ)) t
    rw [ha3, ha2, ha1, hdd0, hd0]
    simp only [a]
    exact ⟨by ring, by ring, by ring⟩
  have hsplit (t q : ℝ) : IllustrativeSplitPDEsAt 1 2 (1 / 2) 2 (illustrativeXiFrom a)
      (illustrativeEtaFrom 2 a 0) (illustrativeGaugeFrom 1 (1 / 2) 2 a 0 0) t q := by
    rw [illustrativeSplitPDEsAt_iff]
    have h13 := illustrativeFrom_solves_firstThreePDEs 1 (1 / 2) 2 0 q
      (ha_cd.differentiable (by norm_num) t)
      (ha_d1.differentiable (by norm_num) t)
      (differentiableAt_const 0)
    have h4 := (illustrativeFourthPDE_iff_repairedODESystem 1 2 (1 / 2) 2
      (ha_cd.differentiable (by norm_num) t)
      (ha_d1.differentiable (by norm_num) t)
      (ha_d2.differentiable one_ne_zero t)
      (differentiableAt_const 0)
      (by have : deriv (fun _ : ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := by ext s; simp
          rw [this]; exact differentiableAt_const 0)
      (differentiableAt_const 0)).mpr (hrep t) q
    exact ⟨h13.1, h13.2.1, h13.2.2, h4⟩
  have heq23 (t q u : ℝ) : IllustrativeEq23At 1 2 (1 / 2) 2 (illustrativeXiFrom a)
      (illustrativeEtaFrom 2 a 0) (illustrativeGaugeFrom 1 (1 / 2) 2 a 0 0) t q u :=
    (illustrativeEq23_forall_u_iff_splitPDEs zero_lt_one 2 (1 / 2) 2 _ _ _ t q).mpr (hsplit t q) u
  have hsat : SatisfiesPartialHamiltonianEqOn
      (illustrativeStateGen (illustrativeXiFrom a) (illustrativeEtaFrom 2 a 0))
      (scalarPhaseFun (illustrativeLiftTQ (illustrativeGaugeFrom 1 (1 / 2) 2 a 0 0)))
      (scalarPhaseFun (illustrativeReducedH 1 2 (1 / 2)))
      (illustrativeDiscountForce 2) Set.univ := by
    rintro ⟨t, q, p⟩ _
    have hq_ext : q = fun _ ↦ q 0 := by ext i; rw [Fin.fin_one_eq_zero i]
    rw [hq_ext]
    exact (satisfiesPartialHamiltonianEqAt_illustrative_forall_p_iff_eq23 one_ne_zero 2 (1 / 2) 2
      _ _ _ t (q 0)).mpr (heq23 t (q 0)) p
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun t q ↦ ?_,
    hsat, heq23, hsplit, fun t ↦ ?_⟩
  · simp only [illustrativeEtaFrom_apply, Pi.zero_apply]
    rw [ha1]; simp only [a]; ring
  · have hres : printedIllustrativeEq29Residual 1 2 2 a t = 4 * Real.exp (-2 * t) := by
      rw [printedIllustrativeEq29Residual_apply, ha3, ha2, ha1]
      simp only [a]; ring
    exact ⟨hres, hres.symm ▸ mul_ne_zero (by norm_num) (Real.exp_ne_zero _)⟩

end Papers.arxiv_1306_2740
