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

public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_1306_2740.IllustrativeExample

/-!
# Benchmark Partial Hamiltonian Operators, First Integrals & Optimal Path

This module completes the formalization of Section 3 (*"A Simple illustrative example"*) of R. Naz,
F. M. Mahomed, and Azam Chaudhry, *"A Partial Hamiltonian Approach for Current Value Hamiltonian
Systems"* (`arXiv:1306.2740v1`), under standard Lean axioms.

## Main declarations

- `illustrativeBenchmarkA`, `illustrativeBenchmarkB`, `illustrativeBenchmarkD`,
  `illustrativeBenchmarkODESystem_iff`, `illustrativeGeneralSolution33`: six-parameter general
  solution of the determining ODE system at `α = γ = r = 1, β = 2` and explicit generator-gauge
  formulas.
- `illustrativeGen1`..`illustrativeGen5`, `illustrativeGauge1`..`illustrativeGauge5`,
  `illustrativeGen1_isPartialHamiltonianOperatorOn`..
    `illustrativeGen5_isPartialHamiltonianOperatorOn`,
  `linearIndependent_illustrativeGens`, `illustrativeGen4_pointSymmetry_firstEq_iff`,
  `illustrativeGen4_pointSymmetry_secondEq_eval`,
  `not_eventually_isCurrentValuePointSymmetryAt_illustrativeGen4`: five linearly independent
  partial Hamiltonian operators and gauges, plus failure of point-symmetry prolongation.
- `illustrativeI1`..`illustrativeI5`, `printedIllustrativeI1`,
  `noetherIntegral_illustrativeGen1`..`noetherIntegral_illustrativeGen5`,
  `hasDerivAt_illustrativeI1_zero`..`hasDerivAt_illustrativeI5_zero`,
  `illustrativeI1_eq_neg_quarter_I4_mul_I5`, `illustrativeI2_eq_neg_quarter_I4_sq`,
  `illustrativeI3_eq_neg_quarter_I5_sq`, `illustrativeI4I5Equiv`,
  `counterexample_printedIllustrativeI1_not_const`: five conserved first integrals, algebraic
  dependencies, functional independence of `(I₄, I₅)` via an explicit bijection, and genuine
  solution counterexample to the printed `I₁`.
- `illustrativeI4_eq_iff_costate`, `illustrativeControl_of_I4_eq`,
  `illustrativeReducedODE_of_I4_eq`, `illustrativeRepairedQ`, `printedIllustrativeQ`,
  `hasDerivAt_illustrativeReducedODE_iff_repairedQ`, `isIllustrativeSystemSol_benchmark_iff`,
  `not_hasDerivAt_printedIllustrativeQ`, `illustrativeOptQ`, `illustrativeOptU`,
  `illustrativeOptP`, `illustrativeOpt_isTransversalUnique`, `illustrativeObjective_sub_opt_eq`,
  `limsup_illustrativeObjective_sub_opt_le_zero`, `tendsto_illustrativeObjective_opt`: first-order
  reduction via `I₄ = A₁`, counterexample to printed closed-form state formula, sharp repaired
  general solution, unique transversal trajectory, and global infinite-horizon optimality.

## Source correspondence

- Equations `(32)`–`(34)` and `(d)` non-symmetry remark: `illustrativeBenchmarkA`,
  `illustrativeBenchmarkB`, `illustrativeBenchmarkD`, `illustrativeBenchmarkODESystem_iff`,
  `illustrativeGeneralSolution33`, `illustrativeGen1`..`illustrativeGen5`,
  `illustrativeGauge1`..`illustrativeGauge5`, `linearIndependent_illustrativeGens`,
  `illustrativeGen4_pointSymmetry_firstEq_iff`, `illustrativeGen4_pointSymmetry_secondEq_eval`,
  `not_eventually_isCurrentValuePointSymmetryAt_illustrativeGen4`.
- Equations `(35)`–`(40)` and infinite-horizon maximization `(12)`–`(13)`:
  `illustrativeI1`..`illustrativeI5`, `noetherIntegral_illustrativeGen1`..`5`,
  `illustrativeI1_eq_neg_quarter_I4_mul_I5`, `illustrativeI2_eq_neg_quarter_I4_sq`,
  `illustrativeI3_eq_neg_quarter_I5_sq`, `illustrativeI4I5Equiv`,
  `illustrativeI4_eq_iff_costate`, `illustrativeControl_of_I4_eq`,
  `illustrativeReducedODE_of_I4_eq`, `illustrativeRepairedQ`,
  `hasDerivAt_illustrativeReducedODE_iff_repairedQ`, `isIllustrativeSystemSol_benchmark_iff`,
  `illustrativeOpt_isTransversalUnique`, `illustrativeObjective_sub_opt_eq`,
  `limsup_illustrativeObjective_sub_opt_le_zero`, `tendsto_illustrativeObjective_opt`.
-/

@[expose] public section

open Filter Interval MeasureTheory Metric Set Topology

namespace Papers.arxiv_1306_2740

/-! ### Private Linear ODE & Exponential Derivative Helpers -/

private lemma eq_eval_zero_of_hasDerivAt_zero {f : ℝ → ℝ} (hf : ∀ t, HasDerivAt f 0 t) (t : ℝ) :
    f t = f 0 :=
  isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
    (fun s _ ↦ (hf s).differentiableAt.differentiableWithinAt)
    (fun s _ ↦ (hf s).deriv) (mem_univ t) (mem_univ 0)

private lemma hasDerivAt_const_mul_exp (c μ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c * Real.exp (μ * s)) (c * μ * Real.exp (μ * t)) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (μ * s)) (μ * Real.exp (μ * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul μ).exp
  exact (hexp.const_mul c).congr_deriv (by ring)

private lemma firstOrder_linear_ode_iff {r : ℝ} {f : ℝ → ℝ} :
    (Differentiable ℝ f ∧ ∀ t, deriv f t = r * f t) ↔
      ∃ C : ℝ, ∀ t, f t = C * Real.exp (r * t) := by
  constructor
  · rintro ⟨hf_diff, hf_eq⟩
    refine ⟨f 0, fun t ↦ ?_⟩
    have hg : ∀ s, HasDerivAt (fun u ↦ f u * Real.exp (-r * u)) 0 s := by
      intro s
      have hexp : HasDerivAt (fun u ↦ Real.exp (-r * u)) (-r * Real.exp (-r * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-r)).exp
      have hprod := (hf_diff s).hasDerivAt.mul hexp
      have hval : deriv f s * Real.exp (-r * s) + f s * (-r * Real.exp (-r * s)) = 0 := by
        rw [hf_eq s]; ring
      exact hval ▸ hprod
    have h0 := eq_eval_zero_of_hasDerivAt_zero hg t
    simp only [mul_zero, Real.exp_zero, mul_one] at h0
    calc f t = (f t * Real.exp (-r * t)) * Real.exp (r * t) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ = f 0 * Real.exp (r * t) := by rw [h0]
  · rintro ⟨C, hC⟩
    have hfun : f = fun t ↦ C * Real.exp (r * t) := funext hC
    rw [hfun]
    exact ⟨fun t ↦ (hasDerivAt_const_mul_exp C r t).differentiableAt,
      fun t ↦ (hasDerivAt_const_mul_exp C r t).deriv.trans (by ring)⟩

private lemma secondOrder_linear_ode_iff {r₁ r₂ : ℝ} (hne : r₂ - r₁ ≠ 0) {f : ℝ → ℝ} :
    (Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧
        ∀ t, deriv (deriv f) t - (r₁ + r₂) * deriv f t + r₁ * r₂ * f t = 0) ↔
      ∃ c₁ c₂ : ℝ, ∀ t, f t = c₁ * Real.exp (r₁ * t) + c₂ * Real.exp (r₂ * t) := by
  constructor
  · rintro ⟨hf, hdf, hode⟩
    let u : ℝ → ℝ := fun t ↦ deriv f t - r₁ * f t
    have hu_ode : ∀ t, deriv u t = r₂ * u t := by
      intro t
      have hd : HasDerivAt u (deriv (deriv f) t - r₁ * deriv f t) t :=
        (hdf t).hasDerivAt.sub ((hf t).hasDerivAt.const_mul r₁)
      rw [hd.deriv]; dsimp only [u]; linarith [hode t]
    obtain ⟨C, hC⟩ := firstOrder_linear_ode_iff.mp ⟨hdf.sub (hf.const_mul r₁), hu_ode⟩
    let c₂ : ℝ := C / (r₂ - r₁)
    let v : ℝ → ℝ := fun t ↦ f t - c₂ * Real.exp (r₂ * t)
    have hv_ode : ∀ t, deriv v t = r₁ * v t := by
      intro t
      have hd : HasDerivAt v (deriv f t - c₂ * r₂ * Real.exp (r₂ * t)) t :=
        (hf t).hasDerivAt.sub (hasDerivAt_const_mul_exp c₂ r₂ t)
      rw [hd.deriv]
      have hut : deriv f t - r₁ * f t = C * Real.exp (r₂ * t) := hC t
      have hc₂ : c₂ * (r₂ - r₁) = C := div_mul_cancel₀ C hne
      dsimp only [v]
      calc deriv f t - c₂ * r₂ * Real.exp (r₂ * t)
          = r₁ * f t + c₂ * (r₂ - r₁) * Real.exp (r₂ * t) - c₂ * r₂ * Real.exp (r₂ * t) := by
              rw [hc₂]; linarith
        _ = r₁ * (f t - c₂ * Real.exp (r₂ * t)) := by ring
    obtain ⟨c₁, hc₁⟩ := firstOrder_linear_ode_iff.mp
      ⟨hf.sub fun t ↦ (hasDerivAt_const_mul_exp c₂ r₂ t).differentiableAt, hv_ode⟩
    refine ⟨c₁, c₂, fun t ↦ ?_⟩
    have hvt : f t - c₂ * Real.exp (r₂ * t) = c₁ * Real.exp (r₁ * t) := hc₁ t
    linarith
  · rintro ⟨c₁, c₂, hsol⟩
    have hfun : f = fun t ↦ c₁ * Real.exp (r₁ * t) + c₂ * Real.exp (r₂ * t) := funext hsol
    rw [hfun]
    have hd1 (t : ℝ) : HasDerivAt (fun s ↦ c₁ * Real.exp (r₁ * s) + c₂ * Real.exp (r₂ * s))
        (c₁ * r₁ * Real.exp (r₁ * t) + c₂ * r₂ * Real.exp (r₂ * t)) t :=
      (hasDerivAt_const_mul_exp c₁ r₁ t).add (hasDerivAt_const_mul_exp c₂ r₂ t)
    have hdf_eq : deriv (fun s ↦ c₁ * Real.exp (r₁ * s) + c₂ * Real.exp (r₂ * s)) =
        fun t ↦ c₁ * r₁ * Real.exp (r₁ * t) + c₂ * r₂ * Real.exp (r₂ * t) :=
      funext fun t ↦ (hd1 t).deriv
    have hd2 (t : ℝ) : HasDerivAt
        (fun s ↦ c₁ * r₁ * Real.exp (r₁ * s) + c₂ * r₂ * Real.exp (r₂ * s))
        (c₁ * r₁ ^ 2 * Real.exp (r₁ * t) + c₂ * r₂ ^ 2 * Real.exp (r₂ * t)) t :=
      ((hasDerivAt_const_mul_exp (c₁ * r₁) r₁ t).add
        (hasDerivAt_const_mul_exp (c₂ * r₂) r₂ t)).congr_deriv (by ring)
    refine ⟨fun t ↦ (hd1 t).differentiableAt, ?_, fun t ↦ ?_⟩
    · rw [hdf_eq]; exact fun t ↦ (hd2 t).differentiableAt
    · rw [hdf_eq, (hd2 t).deriv]; ring

/-! ### 1. Benchmark ODE Solution & General Generator-Gauge Family -/

/-- Three-parameter exponential general solution `c₁ e^{-t} + c₂ e^{2t} + c₃ e^{-4t}` of the
third-order determining ODE at `α = γ = r = 1, β = 2`. -/
noncomputable def illustrativeBenchmarkA (c₁ c₂ c₃ t : ℝ) : ℝ :=
  c₁ * Real.exp (-t) + c₂ * Real.exp (2 * t) + c₃ * Real.exp (-4 * t)

theorem illustrativeBenchmarkA_def (c₁ c₂ c₃ : ℝ) :
    illustrativeBenchmarkA c₁ c₂ c₃ =
      fun t ↦ c₁ * Real.exp (-t) + c₂ * Real.exp (2 * t) + c₃ * Real.exp (-4 * t) := rfl

@[simp, grind =]
theorem illustrativeBenchmarkA_apply (c₁ c₂ c₃ t : ℝ) :
    illustrativeBenchmarkA c₁ c₂ c₃ t =
      c₁ * Real.exp (-t) + c₂ * Real.exp (2 * t) + c₃ * Real.exp (-4 * t) := rfl

/-- Two-parameter exponential general solution `c₄ e^t + c₅ e^{-2t}` of the second-order
determining ODE at `α = γ = r = 1, β = 2`. -/
noncomputable def illustrativeBenchmarkB (c₄ c₅ t : ℝ) : ℝ :=
  c₄ * Real.exp t + c₅ * Real.exp (-2 * t)

theorem illustrativeBenchmarkB_def (c₄ c₅ : ℝ) :
    illustrativeBenchmarkB c₄ c₅ = fun t ↦ c₄ * Real.exp t + c₅ * Real.exp (-2 * t) := rfl

@[simp, grind =]
theorem illustrativeBenchmarkB_apply (c₄ c₅ t : ℝ) :
    illustrativeBenchmarkB c₄ c₅ t = c₄ * Real.exp t + c₅ * Real.exp (-2 * t) := rfl

/-- Three-parameter general solution `c₄ e^t + c₅ e^{-2t} + c₆` of the gauge constant equation
`d'(t) = b'(t)` at `α = γ = r = 1, β = 2`. -/
noncomputable def illustrativeBenchmarkD (c₄ c₅ c₆ t : ℝ) : ℝ :=
  c₄ * Real.exp t + c₅ * Real.exp (-2 * t) + c₆

theorem illustrativeBenchmarkD_def (c₄ c₅ c₆ : ℝ) :
    illustrativeBenchmarkD c₄ c₅ c₆ =
      fun t ↦ c₄ * Real.exp t + c₅ * Real.exp (-2 * t) + c₆ := rfl

@[simp, grind =]
theorem illustrativeBenchmarkD_apply (c₄ c₅ c₆ t : ℝ) :
    illustrativeBenchmarkD c₄ c₅ c₆ t =
      c₄ * Real.exp t + c₅ * Real.exp (-2 * t) + c₆ := rfl

private lemma deriv_illustrativeBenchmarkA (c₁ c₂ c₃ : ℝ) :
    deriv (illustrativeBenchmarkA c₁ c₂ c₃) =
      fun t ↦ -c₁ * Real.exp (-t) + 2 * c₂ * Real.exp (2 * t) - 4 * c₃ * Real.exp (-4 * t) := by
  ext t
  have h1 : HasDerivAt (fun s ↦ c₁ * Real.exp (-s)) (-c₁ * Real.exp (-t)) t := by
    simpa [neg_mul] using hasDerivAt_const_mul_exp c₁ (-1) t
  exact ((h1.add (hasDerivAt_const_mul_exp c₂ 2 t)).add
    (hasDerivAt_const_mul_exp c₃ (-4) t)).deriv.trans (by ring)

private lemma deriv2_illustrativeBenchmarkA (c₁ c₂ c₃ : ℝ) :
    deriv (deriv (illustrativeBenchmarkA c₁ c₂ c₃)) =
      fun t ↦ c₁ * Real.exp (-t) + 4 * c₂ * Real.exp (2 * t) + 16 * c₃ * Real.exp (-4 * t) := by
  rw [deriv_illustrativeBenchmarkA]
  ext t
  have h1 : HasDerivAt (fun s ↦ -c₁ * Real.exp (-s)) (c₁ * Real.exp (-t)) t := by
    simpa [neg_mul] using hasDerivAt_const_mul_exp (-c₁) (-1) t
  exact ((h1.add (hasDerivAt_const_mul_exp (2 * c₂) 2 t)).sub
    (hasDerivAt_const_mul_exp (4 * c₃) (-4) t)).deriv.trans (by ring)

private lemma deriv_illustrativeBenchmarkB (c₄ c₅ : ℝ) :
    deriv (illustrativeBenchmarkB c₄ c₅) =
      fun t ↦ c₄ * Real.exp t - 2 * c₅ * Real.exp (-2 * t) := by
  ext t
  exact (((Real.hasDerivAt_exp t).const_mul c₄).add
    (hasDerivAt_const_mul_exp c₅ (-2) t)).deriv.trans (by ring)

private lemma deriv_illustrativeBenchmarkD (c₄ c₅ c₆ : ℝ) :
    deriv (illustrativeBenchmarkD c₄ c₅ c₆) =
      fun t ↦ c₄ * Real.exp t - 2 * c₅ * Real.exp (-2 * t) := by
  ext t
  exact ((((Real.hasDerivAt_exp t).const_mul c₄).add
    (hasDerivAt_const_mul_exp c₅ (-2) t)).add_const c₆).deriv.trans (by ring)

/-- Complete six-parameter characterization of smooth solutions `(a, b, d)` to the determining ODE
system at `α = γ = r = 1, β = 2`. -/
theorem illustrativeBenchmarkODESystem_iff {a b d : ℝ → ℝ}
    (ha : ContDiff ℝ 3 a) (hb : ContDiff ℝ 2 b) (hd : ContDiff ℝ 1 d) :
    (∀ t, IllustrativeRepairedODESystemAt 1 2 1 1 a b d t) ↔
      ∃ c₁ c₂ c₃ c₄ c₅ c₆ : ℝ,
        (∀ t, a t = illustrativeBenchmarkA c₁ c₂ c₃ t) ∧
        (∀ t, b t = illustrativeBenchmarkB c₄ c₅ t) ∧
        (∀ t, d t = illustrativeBenchmarkD c₄ c₅ c₆ t) := by
  simp only [illustrativeRepairedODESystemAt_iff]
  constructor
  · intro hall
    have ha0 : Differentiable ℝ a := ha.differentiable (by norm_num)
    have ha_d1 : ContDiff ℝ 2 (deriv a) := ContDiff.deriv' ha
    have ha1 : Differentiable ℝ (deriv a) := ha_d1.differentiable (by norm_num)
    have ha2 : Differentiable ℝ (deriv (deriv a)) := ha_d1.differentiable_deriv_two
    let w : ℝ → ℝ := fun t ↦ deriv (deriv a) t + 2 * deriv a t - 8 * a t
    have hw_ode : ∀ t, deriv w t = -1 * w t := by
      intro t
      have hd_w : HasDerivAt w
          (deriv (deriv (deriv a)) t + 2 * deriv (deriv a) t - 8 * deriv a t) t :=
        ((ha2 t).hasDerivAt.add ((ha1 t).hasDerivAt.const_mul 2)).sub
          ((ha0 t).hasDerivAt.const_mul 8)
      rw [hd_w.deriv]; dsimp only [w]; linarith [(hall t).1]
    obtain ⟨C, hC⟩ := firstOrder_linear_ode_iff.mp
      ⟨(ha2.add (ha1.const_mul 2)).sub (ha0.const_mul 8), hw_ode⟩
    let u : ℝ → ℝ := fun t ↦ a t + (C / 9) * Real.exp (-t)
    have hexp1 (t : ℝ) :
        HasDerivAt (fun s ↦ (C / 9) * Real.exp (-s)) (-(C / 9) * Real.exp (-t)) t := by
      simpa [neg_mul] using hasDerivAt_const_mul_exp (C / 9) (-1) t
    have hdu_eq : deriv u = fun t ↦ deriv a t - (C / 9) * Real.exp (-t) :=
      funext fun t ↦ (((ha0 t).hasDerivAt.add (hexp1 t)).deriv.trans (by ring))
    have hu_ode : ∀ t, deriv (deriv u) t - (2 + -4) * deriv u t + 2 * -4 * u t = 0 := by
      intro t
      have hd2 : HasDerivAt (deriv u) (deriv (deriv a) t + (C / 9) * Real.exp (-t)) t := by
        rw [hdu_eq]
        exact ((ha1 t).hasDerivAt.sub (hexp1 t)).congr_deriv (by ring)
      rw [hd2.deriv, hdu_eq]
      have hwt : deriv (deriv a) t + 2 * deriv a t - 8 * a t = C * Real.exp (-t) := by
        simpa [w, neg_mul] using hC t
      dsimp only [u]; linarith
    have hu0 : Differentiable ℝ u := ha0.add fun t ↦ (hexp1 t).differentiableAt
    have hu1 : Differentiable ℝ (deriv u) := by
      rw [hdu_eq]; exact ha1.sub fun t ↦ (hexp1 t).differentiableAt
    obtain ⟨c₂, c₃, hu_sol⟩ := (secondOrder_linear_ode_iff (by norm_num)).mp ⟨hu0, hu1, hu_ode⟩
    have hb0 : Differentiable ℝ b := hb.differentiable (by norm_num)
    have hb_ode : ∀ t, deriv (deriv b) t - (1 + -2) * deriv b t + 1 * -2 * b t = 0 := by
      intro t; linarith [(hall t).2.1]
    obtain ⟨c₄, c₅, hb_sol⟩ :=
      (secondOrder_linear_ode_iff (by norm_num)).mp ⟨hb0, hb.differentiable_deriv_two, hb_ode⟩
    have hd0 : Differentiable ℝ d := hd.differentiable one_ne_zero
    have hdb_zero : ∀ t, HasDerivAt (fun s ↦ d s - b s) 0 t := by
      intro t
      have hval : deriv d t - deriv b t = 0 := by linarith [(hall t).2.2]
      exact hval ▸ (hd0 t).hasDerivAt.sub (hb0 t).hasDerivAt
    refine ⟨-(C / 9), c₂, c₃, c₄, c₅, d 0 - b 0, fun t ↦ ?_,
      fun t ↦ (hb_sol t).trans (by simp [illustrativeBenchmarkB]), fun t ↦ ?_⟩
    · have hut := hu_sol t; dsimp only [u, illustrativeBenchmarkA] at hut ⊢; linarith
    · have hc := eq_eval_zero_of_hasDerivAt_zero hdb_zero t
      have hbt := hb_sol t
      rw [one_mul] at hbt
      simp only [illustrativeBenchmarkD_apply]; linarith
  · rintro ⟨c₁, c₂, c₃, c₄, c₅, c₆, ha_eq, hb_eq, hd_eq⟩ t
    rw [show a = illustrativeBenchmarkA c₁ c₂ c₃ from funext ha_eq,
      show b = illustrativeBenchmarkB c₄ c₅ from funext hb_eq,
      show d = illustrativeBenchmarkD c₄ c₅ c₆ from funext hd_eq]
    have ha3 : deriv (deriv (deriv (illustrativeBenchmarkA c₁ c₂ c₃))) t =
        -c₁ * Real.exp (-t) + 8 * c₂ * Real.exp (2 * t) - 64 * c₃ * Real.exp (-4 * t) := by
      rw [deriv2_illustrativeBenchmarkA]
      have h1 : HasDerivAt (fun s ↦ c₁ * Real.exp (-s)) (-c₁ * Real.exp (-t)) t := by
        simpa [neg_mul] using hasDerivAt_const_mul_exp c₁ (-1) t
      exact ((h1.add (hasDerivAt_const_mul_exp (4 * c₂) 2 t)).add
        (hasDerivAt_const_mul_exp (16 * c₃) (-4) t)).deriv.trans (by ring)
    have hb2 : deriv (deriv (illustrativeBenchmarkB c₄ c₅)) t =
        c₄ * Real.exp t + 4 * c₅ * Real.exp (-2 * t) := by
      rw [deriv_illustrativeBenchmarkB]
      exact (((Real.hasDerivAt_exp t).const_mul c₄).sub
        (hasDerivAt_const_mul_exp (2 * c₅) (-2) t)).deriv.trans (by ring)
    rw [ha3, deriv2_illustrativeBenchmarkA, deriv_illustrativeBenchmarkA,
      hb2, deriv_illustrativeBenchmarkB, deriv_illustrativeBenchmarkD]
    simp only [illustrativeBenchmarkA_apply, illustrativeBenchmarkB_apply]
    exact ⟨by ring, by ring, by ring⟩

/-- Explicit six-parameter general solution `(ξ, η, B)` at `α = γ = r = 1, β = 2`. -/
theorem illustrativeGeneralSolution33 (c₁ c₂ c₃ c₄ c₅ c₆ t q : ℝ) :
    illustrativeXiFrom (illustrativeBenchmarkA c₁ c₂ c₃) t q =
      c₁ * Real.exp (-t) + c₂ * Real.exp (2 * t) + c₃ * Real.exp (-4 * t) ∧
    illustrativeEtaFrom 1 (illustrativeBenchmarkA c₁ c₂ c₃) (illustrativeBenchmarkB c₄ c₅) t q =
      ((1 / 2) * c₁ * Real.exp (-t) + 2 * c₂ * Real.exp (2 * t) - c₃ * Real.exp (-4 * t)) * q +
        c₄ * Real.exp t + c₅ * Real.exp (-2 * t) ∧
    illustrativeGaugeFrom 1 1 1 (illustrativeBenchmarkA c₁ c₂ c₃)
        (illustrativeBenchmarkB c₄ c₅) (illustrativeBenchmarkD c₄ c₅ c₆) t q =
      (6 * c₂ * Real.exp (2 * t) + 3 * c₃ * Real.exp (-4 * t)) * q ^ 2 +
        (-(1 / 2) * c₁ * Real.exp (-t) + c₂ * Real.exp (2 * t) - 2 * c₃ * Real.exp (-4 * t) +
          4 * c₄ * Real.exp t - 2 * c₅ * Real.exp (-2 * t)) * q +
        c₄ * Real.exp t + c₅ * Real.exp (-2 * t) + c₆ := by
  simp only [illustrativeXiFrom_apply, illustrativeEtaFrom_apply, illustrativeGaugeFrom_apply]
  rw [deriv2_illustrativeBenchmarkA]
  simp only [deriv_illustrativeBenchmarkA, deriv_illustrativeBenchmarkB,
    illustrativeBenchmarkA_apply, illustrativeBenchmarkB_apply, illustrativeBenchmarkD_apply]
  exact ⟨trivial, by ring, by ring⟩

/-! ### 2. Five Partial Hamiltonian Operators, Gauges & Non-Point-Symmetry Remark -/

/-- First partial Hamiltonian generator `X₁ = e^{-t} ∂_t + (1/2) q e^{-t} ∂_q` (`c₁ = 1`). -/
noncomputable def illustrativeGen1 : PhaseGenerator 1 :=
  illustrativeStateGen (fun t _ ↦ Real.exp (-t)) (fun t q ↦ (1 / 2) * q * Real.exp (-t))

/-- Gauge function `B₁ = -(1/2) e^{-t} q` paired with `illustrativeGen1`. -/
noncomputable def illustrativeGauge1 : PhaseFun 1 :=
  scalarPhaseFun (illustrativeLiftTQ (fun t q ↦ -(1 / 2) * Real.exp (-t) * q))

/-- Second partial Hamiltonian generator `X₂ = e^{2t} ∂_t + 2 q e^{2t} ∂_q` (`c₂ = 1`). -/
noncomputable def illustrativeGen2 : PhaseGenerator 1 :=
  illustrativeStateGen (fun t _ ↦ Real.exp (2 * t)) (fun t q ↦ 2 * q * Real.exp (2 * t))

/-- Gauge function `B₂ = 6 q² e^{2t} + q e^{2t}` paired with `illustrativeGen2`. -/
noncomputable def illustrativeGauge2 : PhaseFun 1 :=
  scalarPhaseFun
    (illustrativeLiftTQ (fun t q ↦ 6 * q ^ 2 * Real.exp (2 * t) + q * Real.exp (2 * t)))

/-- Third partial Hamiltonian generator `X₃ = e^{-4t} ∂_t - q e^{-4t} ∂_q` (`c₃ = 1`). -/
noncomputable def illustrativeGen3 : PhaseGenerator 1 :=
  illustrativeStateGen (fun t _ ↦ Real.exp (-4 * t)) (fun t q ↦ -q * Real.exp (-4 * t))

/-- Gauge function `B₃ = 3 q² e^{-4t} - 2 q e^{-4t}` paired with `illustrativeGen3`. -/
noncomputable def illustrativeGauge3 : PhaseFun 1 :=
  scalarPhaseFun
    (illustrativeLiftTQ (fun t q ↦ 3 * q ^ 2 * Real.exp (-4 * t) - 2 * q * Real.exp (-4 * t)))

/-- Fourth partial Hamiltonian generator `X₄ = e^t ∂_q` (`c₄ = 1`). -/
noncomputable def illustrativeGen4 : PhaseGenerator 1 :=
  illustrativeStateGen (fun _ _ ↦ 0) (fun t _ ↦ Real.exp t)

/-- Gauge function `B₄ = 4 q e^t + e^t` paired with `illustrativeGen4`. -/
noncomputable def illustrativeGauge4 : PhaseFun 1 :=
  scalarPhaseFun (illustrativeLiftTQ (fun t q ↦ 4 * q * Real.exp t + Real.exp t))

/-- Fifth partial Hamiltonian generator `X₅ = e^{-2t} ∂_q` (`c₅ = 1`). -/
noncomputable def illustrativeGen5 : PhaseGenerator 1 :=
  illustrativeStateGen (fun _ _ ↦ 0) (fun t _ ↦ Real.exp (-2 * t))

/-- Gauge function `B₅ = -2 q e^{-2t} + e^{-2t}` paired with `illustrativeGen5`. -/
noncomputable def illustrativeGauge5 : PhaseFun 1 :=
  scalarPhaseFun (illustrativeLiftTQ (fun t q ↦ -2 * q * Real.exp (-2 * t) + Real.exp (-2 * t)))

private lemma illustrativeGen_from_coeffs_isOperator (c₁ c₂ c₃ c₄ c₅ : ℝ) :
    let X := illustrativeStateGen (illustrativeXiFrom (illustrativeBenchmarkA c₁ c₂ c₃))
      (illustrativeEtaFrom 1 (illustrativeBenchmarkA c₁ c₂ c₃) (illustrativeBenchmarkB c₄ c₅))
    let B := scalarPhaseFun (illustrativeLiftTQ (illustrativeGaugeFrom 1 1 1
      (illustrativeBenchmarkA c₁ c₂ c₃) (illustrativeBenchmarkB c₄ c₅)
      (illustrativeBenchmarkD c₄ c₅ 0)))
    SatisfiesPartialHamiltonianEqOn X B
        (scalarPhaseFun (illustrativeReducedH 1 2 1)) (illustrativeDiscountForce 1) Set.univ ∧
      IsPartialHamiltonianOperatorOn X
        (scalarPhaseFun (illustrativeReducedH 1 2 1)) (illustrativeDiscountForce 1) Set.univ := by
  dsimp only
  have ha_cd : ContDiff ℝ 3 (illustrativeBenchmarkA c₁ c₂ c₃) :=
    ((contDiff_const.mul contDiff_id.neg.exp).add
      (contDiff_const.mul (contDiff_const.mul contDiff_id).exp)).add
      (contDiff_const.mul (contDiff_const.mul contDiff_id).exp)
  have ha_d1 : ContDiff ℝ 2 (deriv (illustrativeBenchmarkA c₁ c₂ c₃)) := ContDiff.deriv' ha_cd
  have hb_cd : ContDiff ℝ 2 (illustrativeBenchmarkB c₄ c₅) :=
    (contDiff_const.mul contDiff_id.exp).add
      (contDiff_const.mul (contDiff_const.mul contDiff_id).exp)
  have hd_cd : ContDiff ℝ 1 (illustrativeBenchmarkD c₄ c₅ 0) :=
    ((contDiff_const.mul contDiff_id.exp).add
      (contDiff_const.mul (contDiff_const.mul contDiff_id).exp)).add contDiff_const
  have hrep := (illustrativeBenchmarkODESystem_iff ha_cd hb_cd hd_cd).mpr
    ⟨c₁, c₂, c₃, c₄, c₅, 0, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsplit (t q : ℝ) : IllustrativeSplitPDEsAt 1 2 1 1
      (illustrativeXiFrom (illustrativeBenchmarkA c₁ c₂ c₃))
      (illustrativeEtaFrom 1 (illustrativeBenchmarkA c₁ c₂ c₃) (illustrativeBenchmarkB c₄ c₅))
      (illustrativeGaugeFrom 1 1 1 (illustrativeBenchmarkA c₁ c₂ c₃)
        (illustrativeBenchmarkB c₄ c₅) (illustrativeBenchmarkD c₄ c₅ 0)) t q := by
    rw [illustrativeSplitPDEsAt_iff]
    have h13 := illustrativeFrom_solves_firstThreePDEs 1 1 1 (illustrativeBenchmarkD c₄ c₅ 0) q
      (ha_cd.differentiable (by norm_num) t)
      (ha_d1.differentiable (by norm_num) t)
      (hb_cd.differentiable (by norm_num) t)
    have h4 := (illustrativeFourthPDE_iff_repairedODESystem 1 2 1 1
      (ha_cd.differentiable (by norm_num) t)
      (ha_d1.differentiable (by norm_num) t)
      (ha_d1.differentiable_deriv_two t)
      (hb_cd.differentiable (by norm_num) t)
      (hb_cd.differentiable_deriv_two t)
      (hd_cd.differentiable one_ne_zero t)).mpr (hrep t) q
    exact ⟨h13.1, h13.2.1, h13.2.2, h4⟩
  have hsat : SatisfiesPartialHamiltonianEqOn
      (illustrativeStateGen (illustrativeXiFrom (illustrativeBenchmarkA c₁ c₂ c₃))
        (illustrativeEtaFrom 1 (illustrativeBenchmarkA c₁ c₂ c₃) (illustrativeBenchmarkB c₄ c₅)))
      (scalarPhaseFun (illustrativeLiftTQ (illustrativeGaugeFrom 1 1 1
        (illustrativeBenchmarkA c₁ c₂ c₃) (illustrativeBenchmarkB c₄ c₅)
        (illustrativeBenchmarkD c₄ c₅ 0))))
      (scalarPhaseFun (illustrativeReducedH 1 2 1))
      (illustrativeDiscountForce 1) Set.univ := by
    rintro ⟨t, q, p⟩ _
    have hq_ext : q = fun _ ↦ q 0 := by ext i; rw [Fin.fin_one_eq_zero i]
    rw [hq_ext]
    exact (satisfiesPartialHamiltonianEqAt_illustrative_forall_p_iff_eq23 one_ne_zero 2 1 1
      _ _ _ t (q 0)).mpr (fun u ↦ (illustrativeEq23_forall_u_iff_splitPDEs zero_lt_one 2 1 1
        _ _ _ t (q 0)).mpr (hsplit t (q 0)) u) p
  have hB_cd : ContDiffOn ℝ 1 (uncurryPhaseFun (scalarPhaseFun (illustrativeLiftTQ
      (illustrativeGaugeFrom 1 1 1 (illustrativeBenchmarkA c₁ c₂ c₃)
        (illustrativeBenchmarkB c₄ c₅) (illustrativeBenchmarkD c₄ c₅ 0))))) Set.univ := by
    rw [contDiffOn_univ]
    refine contDiff_uncurry_illustrativeLiftTQ ?_
    have hfun : (fun z : ℝ × ℝ ↦ illustrativeGaugeFrom 1 1 1 (illustrativeBenchmarkA c₁ c₂ c₃)
          (illustrativeBenchmarkB c₄ c₅) (illustrativeBenchmarkD c₄ c₅ 0) z.1 z.2) =
        fun z ↦ (6 * c₂ * Real.exp (2 * z.1) + 3 * c₃ * Real.exp (-4 * z.1)) * z.2 ^ 2 +
          (-(1 / 2) * c₁ * Real.exp (-z.1) + c₂ * Real.exp (2 * z.1) -
            2 * c₃ * Real.exp (-4 * z.1) + 4 * c₄ * Real.exp z.1 -
            2 * c₅ * Real.exp (-2 * z.1)) * z.2 +
          c₄ * Real.exp z.1 + c₅ * Real.exp (-2 * z.1) + 0 := by
      ext z; exact (illustrativeGeneralSolution33 c₁ c₂ c₃ c₄ c₅ 0 z.1 z.2).2.2
    rw [hfun]
    have e_t : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ Real.exp z.1) := contDiff_fst.exp
    have e_mt : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ Real.exp (-z.1)) := contDiff_fst.neg.exp
    have e_2t : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ Real.exp (2 * z.1)) :=
      (contDiff_const.mul contDiff_fst).exp
    have e_m2t : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ Real.exp (-2 * z.1)) :=
      (contDiff_const.mul contDiff_fst).exp
    have e_m4t : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ Real.exp (-4 * z.1)) :=
      (contDiff_const.mul contDiff_fst).exp
    exact (((((contDiff_const.mul e_2t).add (contDiff_const.mul e_m4t)).mul
      (contDiff_snd.pow 2)).add
      (((((contDiff_const.mul e_mt).add (contDiff_const.mul e_2t)).sub
        (contDiff_const.mul e_m4t)).add (contDiff_const.mul e_t)).sub
        (contDiff_const.mul e_m2t) |>.mul contDiff_snd)).add
      (contDiff_const.mul e_t)).add (contDiff_const.mul e_m2t) |>.add contDiff_const
  exact ⟨hsat, ⟨_, hB_cd, hsat⟩⟩

private lemma illustrativeStateGen_eq_of_coeffs {ξ η : ℝ → ℝ → ℝ} (c₁ c₂ c₃ c₄ c₅ : ℝ)
    (hξ : ∀ t q, ξ t q = c₁ * Real.exp (-t) + c₂ * Real.exp (2 * t) + c₃ * Real.exp (-4 * t))
    (hη : ∀ t q, η t q =
      ((1 / 2) * c₁ * Real.exp (-t) + 2 * c₂ * Real.exp (2 * t) - c₃ * Real.exp (-4 * t)) * q +
        c₄ * Real.exp t + c₅ * Real.exp (-2 * t)) :
    illustrativeStateGen ξ η =
      illustrativeStateGen (illustrativeXiFrom (illustrativeBenchmarkA c₁ c₂ c₃))
        (illustrativeEtaFrom 1 (illustrativeBenchmarkA c₁ c₂ c₃)
          (illustrativeBenchmarkB c₄ c₅)) := by
  refine congrArg₂ illustrativeStateGen ?_ ?_
  · ext t q; rw [hξ]; simp only [illustrativeXiFrom_apply, illustrativeBenchmarkA_apply]
  · ext t q
    rw [hη]
    simp only [illustrativeEtaFrom_apply, deriv_illustrativeBenchmarkA,
      illustrativeBenchmarkA_apply, illustrativeBenchmarkB_apply]
    ring

private lemma illustrativeGauge_eq_of_coeffs {B : ℝ → ℝ → ℝ} (c₁ c₂ c₃ c₄ c₅ : ℝ)
    (hB : ∀ t q, B t q =
      (6 * c₂ * Real.exp (2 * t) + 3 * c₃ * Real.exp (-4 * t)) * q ^ 2 +
        (-(1 / 2) * c₁ * Real.exp (-t) + c₂ * Real.exp (2 * t) - 2 * c₃ * Real.exp (-4 * t) +
          4 * c₄ * Real.exp t - 2 * c₅ * Real.exp (-2 * t)) * q +
        c₄ * Real.exp t + c₅ * Real.exp (-2 * t)) :
    scalarPhaseFun (illustrativeLiftTQ B) =
      scalarPhaseFun (illustrativeLiftTQ (illustrativeGaugeFrom 1 1 1
        (illustrativeBenchmarkA c₁ c₂ c₃) (illustrativeBenchmarkB c₄ c₅)
        (illustrativeBenchmarkD c₄ c₅ 0))) := by
  refine congrArg (fun f ↦ scalarPhaseFun (illustrativeLiftTQ f)) ?_
  ext t q
  rw [hB]
  simp only [illustrativeGaugeFrom_apply]
  rw [deriv2_illustrativeBenchmarkA]
  simp only [deriv_illustrativeBenchmarkA, deriv_illustrativeBenchmarkB,
    illustrativeBenchmarkA_apply, illustrativeBenchmarkB_apply, illustrativeBenchmarkD_apply]
  ring

private lemma illustrativeGen_isOperator_of_coeffs {ξ η B : ℝ → ℝ → ℝ} (c₁ c₂ c₃ c₄ c₅ : ℝ)
    (hξ : ∀ t q, ξ t q = c₁ * Real.exp (-t) + c₂ * Real.exp (2 * t) + c₃ * Real.exp (-4 * t))
    (hη : ∀ t q, η t q =
      ((1 / 2) * c₁ * Real.exp (-t) + 2 * c₂ * Real.exp (2 * t) - c₃ * Real.exp (-4 * t)) * q +
        c₄ * Real.exp t + c₅ * Real.exp (-2 * t))
    (hB : ∀ t q, B t q =
      (6 * c₂ * Real.exp (2 * t) + 3 * c₃ * Real.exp (-4 * t)) * q ^ 2 +
        (-(1 / 2) * c₁ * Real.exp (-t) + c₂ * Real.exp (2 * t) - 2 * c₃ * Real.exp (-4 * t) +
          4 * c₄ * Real.exp t - 2 * c₅ * Real.exp (-2 * t)) * q +
        c₄ * Real.exp t + c₅ * Real.exp (-2 * t)) :
    SatisfiesPartialHamiltonianEqOn (illustrativeStateGen ξ η)
        (scalarPhaseFun (illustrativeLiftTQ B))
        (scalarPhaseFun (illustrativeReducedH 1 2 1)) (illustrativeDiscountForce 1) Set.univ ∧
      IsPartialHamiltonianOperatorOn (illustrativeStateGen ξ η)
        (scalarPhaseFun (illustrativeReducedH 1 2 1)) (illustrativeDiscountForce 1) Set.univ := by
  rw [illustrativeStateGen_eq_of_coeffs c₁ c₂ c₃ c₄ c₅ hξ hη,
    illustrativeGauge_eq_of_coeffs c₁ c₂ c₃ c₄ c₅ hB]
  exact illustrativeGen_from_coeffs_isOperator c₁ c₂ c₃ c₄ c₅

/-- `(X₁, B₁)` satisfies the partial Hamiltonian determining equation on `Set.univ`, so `X₁` is a
partial Hamiltonian operator on `Set.univ`. -/
theorem illustrativeGen1_isPartialHamiltonianOperatorOn :
    SatisfiesPartialHamiltonianEqOn illustrativeGen1 illustrativeGauge1
        (scalarPhaseFun (illustrativeReducedH 1 2 1)) (illustrativeDiscountForce 1) Set.univ ∧
      IsPartialHamiltonianOperatorOn illustrativeGen1
        (scalarPhaseFun (illustrativeReducedH 1 2 1)) (illustrativeDiscountForce 1) Set.univ :=
  illustrativeGen_isOperator_of_coeffs 1 0 0 0 0
    (fun _ _ ↦ by ring) (fun _ _ ↦ by ring) (fun _ _ ↦ by ring)

/-- `(X₂, B₂)` satisfies the partial Hamiltonian determining equation on `Set.univ`, so `X₂` is a
partial Hamiltonian operator on `Set.univ`. -/
theorem illustrativeGen2_isPartialHamiltonianOperatorOn :
    SatisfiesPartialHamiltonianEqOn illustrativeGen2 illustrativeGauge2
        (scalarPhaseFun (illustrativeReducedH 1 2 1)) (illustrativeDiscountForce 1) Set.univ ∧
      IsPartialHamiltonianOperatorOn illustrativeGen2
        (scalarPhaseFun (illustrativeReducedH 1 2 1)) (illustrativeDiscountForce 1) Set.univ :=
  illustrativeGen_isOperator_of_coeffs 0 1 0 0 0
    (fun _ _ ↦ by ring) (fun _ _ ↦ by ring) (fun _ _ ↦ by ring)

/-- `(X₃, B₃)` satisfies the partial Hamiltonian determining equation on `Set.univ`, so `X₃` is a
partial Hamiltonian operator on `Set.univ`. -/
theorem illustrativeGen3_isPartialHamiltonianOperatorOn :
    SatisfiesPartialHamiltonianEqOn illustrativeGen3 illustrativeGauge3
        (scalarPhaseFun (illustrativeReducedH 1 2 1)) (illustrativeDiscountForce 1) Set.univ ∧
      IsPartialHamiltonianOperatorOn illustrativeGen3
        (scalarPhaseFun (illustrativeReducedH 1 2 1)) (illustrativeDiscountForce 1) Set.univ :=
  illustrativeGen_isOperator_of_coeffs 0 0 1 0 0
    (fun _ _ ↦ by ring) (fun _ _ ↦ by ring) (fun _ _ ↦ by ring)

/-- `(X₄, B₄)` satisfies the partial Hamiltonian determining equation on `Set.univ`, so `X₄` is a
partial Hamiltonian operator on `Set.univ`. -/
theorem illustrativeGen4_isPartialHamiltonianOperatorOn :
    SatisfiesPartialHamiltonianEqOn illustrativeGen4 illustrativeGauge4
        (scalarPhaseFun (illustrativeReducedH 1 2 1)) (illustrativeDiscountForce 1) Set.univ ∧
      IsPartialHamiltonianOperatorOn illustrativeGen4
        (scalarPhaseFun (illustrativeReducedH 1 2 1)) (illustrativeDiscountForce 1) Set.univ :=
  illustrativeGen_isOperator_of_coeffs 0 0 0 1 0
    (fun _ _ ↦ by ring) (fun _ _ ↦ by ring) (fun _ _ ↦ by ring)

/-- `(X₅, B₅)` satisfies the partial Hamiltonian determining equation on `Set.univ`, so `X₅` is a
partial Hamiltonian operator on `Set.univ`. -/
theorem illustrativeGen5_isPartialHamiltonianOperatorOn :
    SatisfiesPartialHamiltonianEqOn illustrativeGen5 illustrativeGauge5
        (scalarPhaseFun (illustrativeReducedH 1 2 1)) (illustrativeDiscountForce 1) Set.univ ∧
      IsPartialHamiltonianOperatorOn illustrativeGen5
        (scalarPhaseFun (illustrativeReducedH 1 2 1)) (illustrativeDiscountForce 1) Set.univ :=
  illustrativeGen_isOperator_of_coeffs 0 0 0 0 1
    (fun _ _ ↦ by ring) (fun _ _ ↦ by ring) (fun _ _ ↦ by ring)

/-- Linear independence over `ℝ` of the five partial Hamiltonian generators `X₁, …, X₅`. -/
theorem linearIndependent_illustrativeGens :
    LinearIndependent ℝ
      ![illustrativeGen1, illustrativeGen2, illustrativeGen3, illustrativeGen4,
        illustrativeGen5] := by
  rw [Fintype.linearIndependent_iff]
  intro g hsum
  let v : Fin 5 → PhaseGenerator 1 :=
    ![illustrativeGen1, illustrativeGen2, illustrativeGen3, illustrativeGen4, illustrativeGen5]
  have hv0 : v 0 = illustrativeGen1 := rfl
  have hv1 : v 1 = illustrativeGen2 := rfl
  have hv2 : v 2 = illustrativeGen3 := rfl
  have hv3 : v 3 = illustrativeGen4 := rfl
  have hv4 : v 4 = illustrativeGen5 := rfl
  have hsum' : ∑ i, g i • v i = 0 := hsum
  have htime (t : ℝ) :
      g 0 * Real.exp (-t) + g 1 * Real.exp (2 * t) + g 2 * Real.exp (-4 * t) = 0 := by
    have h := congrFun (congrFun (congrFun (congrArg PhaseGenerator.timeCoeff hsum') t) 0) 0
    simp only [Fin.sum_univ_five, hv0, hv1, hv2, hv3, hv4,
      PhaseGenerator.add_timeCoeff, PhaseGenerator.smul_timeCoeff,
      PhaseGenerator.zero_timeCoeff, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      illustrativeGen1, illustrativeGen2, illustrativeGen3, illustrativeGen4, illustrativeGen5,
      illustrativeStateGen_def, scalarGenerator_timeCoeff, scalarPhaseFun_apply,
      illustrativeLiftTQ_apply] at h
    linarith
  have hd1_all (t : ℝ) :
      -g 0 * Real.exp (-t) + 2 * g 1 * Real.exp (2 * t) - 4 * g 2 * Real.exp (-4 * t) = 0 := by
    have e1 : HasDerivAt (fun s ↦ g 0 * Real.exp (-s)) (-g 0 * Real.exp (-t)) t := by
      simpa [neg_mul] using hasDerivAt_const_mul_exp (g 0) (-1) t
    have hd := (e1.add (hasDerivAt_const_mul_exp (g 1) 2 t)).add
      (hasDerivAt_const_mul_exp (g 2) (-4) t)
    have h0 := (hd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ (htime s).symm)).unique (hasDerivAt_const t 0)
    linarith
  have hd2_0 : g 0 + 4 * g 1 + 16 * g 2 = 0 := by
    have e1 : HasDerivAt (fun s ↦ -g 0 * Real.exp (-s)) (g 0 * Real.exp (-0)) 0 := by
      simpa [neg_mul] using hasDerivAt_const_mul_exp (-g 0) (-1) 0
    have hd := (e1.add (hasDerivAt_const_mul_exp (2 * g 1) 2 0)).sub
      (hasDerivAt_const_mul_exp (4 * g 2) (-4) 0)
    have h := (hd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ (hd1_all s).symm)).unique (hasDerivAt_const 0 0)
    simp only [neg_zero, Real.exp_zero, mul_one, mul_zero] at h
    linarith
  have h0_eq : g 0 + g 1 + g 2 = 0 := by
    have h := htime 0
    simp only [neg_zero, mul_zero, Real.exp_zero, mul_one] at h
    exact h
  have h1_eq : -g 0 + 2 * g 1 - 4 * g 2 = 0 := by
    have h := hd1_all 0
    simp only [neg_zero, mul_zero, Real.exp_zero, mul_one] at h
    exact h
  have hg0 : g 0 = 0 := by linarith
  have hg1 : g 1 = 0 := by linarith
  have hg2 : g 2 = 0 := by linarith
  have hstate (t : ℝ) : g 3 * Real.exp t + g 4 * Real.exp (-2 * t) = 0 := by
    have h := congrFun (congrFun (congrFun (congrArg (fun X ↦ X.stateCoeff 0) hsum') t) 0) 0
    simp only [Fin.sum_univ_five, hv0, hv1, hv2, hv3, hv4,
      PhaseGenerator.add_stateCoeff, PhaseGenerator.smul_stateCoeff,
      PhaseGenerator.zero_stateCoeff, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      illustrativeGen1, illustrativeGen2, illustrativeGen3, illustrativeGen4, illustrativeGen5,
      illustrativeStateGen_def, scalarGenerator_stateCoeff, scalarPhaseFun_apply,
      illustrativeLiftTQ_apply, hg0, hg1, hg2] at h
    linarith
  have hs0 : g 3 + g 4 = 0 := by
    have h := hstate 0
    simp only [mul_zero, Real.exp_zero, mul_one] at h
    exact h
  have hs1 : g 3 - 2 * g 4 = 0 := by
    have hd := ((Real.hasDerivAt_exp 0).const_mul (g 3)).add
      (hasDerivAt_const_mul_exp (g 4) (-2) 0)
    have h := (hd.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ (hstate s).symm)).unique (hasDerivAt_const 0 0)
    simp only [Real.exp_zero, mul_one, mul_zero] at h
    linarith
  have hg3 : g 3 = 0 := by linarith
  have hg4 : g 4 = 0 := by linarith
  intro i; fin_cases i <;> assumption

/-- First point-symmetry determining equation for a prolongation `e^t ∂_q + ζ ∂_p` of `X₄`
determines `ζ = 2 e^t`. -/
theorem illustrativeGen4_pointSymmetry_firstEq_iff (ζ : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (q p : Fin 1 → ℝ) :
    let X := scalarGenerator (illustrativeLiftTQ (fun _ _ ↦ 0))
      (illustrativeLiftTQ (fun s _ ↦ Real.exp s)) ζ
    let H := scalarPhaseFun (illustrativeReducedH 1 2 1)
    let Γ := illustrativeDiscountForce 1
    let qdot := fun j ↦ partialP H j t q p
    let pdot := fun j ↦ -partialQ H j t q p + Γ j t q p
    (∀ i, totalDeriv (X.stateCoeff i) t q p qdot pdot -
        qdot i * totalDeriv X.timeCoeff t q p qdot pdot -
        X.apply (partialP H i) t q p = 0) ↔
      ζ t (q 0) (p 0) = 2 * Real.exp t := by
  dsimp only
  rw [Fin.forall_fin_one]
  have hη_t : deriv (fun s ↦ Real.exp s) t = Real.exp t := (Real.hasDerivAt_exp t).deriv
  have hP_eq : partialP (scalarPhaseFun (illustrativeReducedH 1 2 1)) 0 =
      scalarPhaseFun (fun _ _ p_val ↦ (p_val - 1) / (2 * 1)) := by
    ext t' q' p'
    rw [partialP_scalarPhaseFun, deriv_illustrativeReducedH_p one_ne_zero, scalarPhaseFun_apply]
  have hP_p : deriv (fun x ↦ ((x - 1) / (2 * 1) : ℝ)) (p 0) = 1 / 2 :=
    ((((hasDerivAt_id (p 0)).sub_const 1).div_const (2 * 1)).congr_deriv (by ring)).deriv
  simp only [totalDeriv_scalarPhaseFun, illustrativeLiftTQ_apply, deriv_const', mul_zero,
    add_zero, zero_add, hη_t, scalarGenerator_timeCoeff, scalarGenerator_stateCoeff,
    scalarGenerator_costateCoeff, PhaseGenerator.apply_eval, Fin.sum_univ_one, Fin.isValue,
    hP_eq, partialT_scalarPhaseFun, partialQ_scalarPhaseFun, partialP_scalarPhaseFun,
    scalarPhaseFun_apply, hP_p]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- With `ζ(t, q, p) = 2 e^t` forced by the first point-symmetry determining equation, the
left-hand side of the second point-symmetry determining equation for `X₄` evaluates to
`-4 e^t ≠ 0`. -/
theorem illustrativeGen4_pointSymmetry_secondEq_eval (t : ℝ) (q p : Fin 1 → ℝ) :
    let X := scalarGenerator (illustrativeLiftTQ (fun _ _ ↦ 0))
      (illustrativeLiftTQ (fun s _ ↦ Real.exp s)) (fun s _ _ ↦ 2 * Real.exp s)
    let H := scalarPhaseFun (illustrativeReducedH 1 2 1)
    let Γ := illustrativeDiscountForce 1
    let qdot := fun j ↦ partialP H j t q p
    let pdot := fun j ↦ -partialQ H j t q p + Γ j t q p
    totalDeriv (X.costateCoeff 0) t q p qdot pdot -
        pdot 0 * totalDeriv X.timeCoeff t q p qdot pdot +
        X.apply (partialQ H 0 - Γ 0) t q p = -4 * Real.exp t ∧
      -4 * Real.exp t ≠ 0 := by
  dsimp only
  have hζ_t : deriv (fun s : ℝ ↦ 2 * Real.exp s) t = 2 * Real.exp t :=
    ((Real.hasDerivAt_exp t).const_mul 2).deriv
  have hQG_eq : partialQ (scalarPhaseFun (illustrativeReducedH 1 2 1)) 0 -
      illustrativeDiscountForce 1 0 =
      scalarPhaseFun (fun _ q_val p_val ↦ 1 - 2 * 2 * q_val - 1 * p_val) := by
    ext t' q' p'
    simp only [Pi.sub_apply, partialQ_scalarPhaseFun, deriv_illustrativeReducedH_q one_ne_zero,
      illustrativeDiscountForce_apply, scalarPhaseFun_apply]
  have hQG_q : deriv (fun x : ℝ ↦ 1 - 2 * 2 * x - 1 * p 0) (q 0) = -4 :=
    ((((hasDerivAt_const (q 0) 1).sub ((hasDerivAt_id (q 0)).const_mul (2 * 2))).sub_const
      (1 * p 0)).congr_deriv (by ring)).deriv
  have hQG_p : deriv (fun x : ℝ ↦ 1 - 2 * 2 * q 0 - 1 * x) (p 0) = -1 :=
    (((hasDerivAt_const (p 0) (1 - 2 * 2 * q 0)).sub
      ((hasDerivAt_id (p 0)).const_mul 1)).congr_deriv (by ring)).deriv
  simp only [totalDeriv_scalarPhaseFun, illustrativeLiftTQ_apply, deriv_const', mul_zero,
    add_zero, zero_add, hζ_t, scalarGenerator_timeCoeff, scalarGenerator_stateCoeff,
    scalarGenerator_costateCoeff, PhaseGenerator.apply_eval, Fin.sum_univ_one, Fin.isValue,
    hQG_eq, partialT_scalarPhaseFun, partialQ_scalarPhaseFun, partialP_scalarPhaseFun,
    scalarPhaseFun_apply, hQG_q, hQG_p]
  refine ⟨by ring, mul_ne_zero (by norm_num) (Real.exp_ne_zero t)⟩

/-- No costate prolongation `ζ` turns `X₄ = e^t ∂_q` into a point symmetry of the current-value
Hamiltonian system on any neighborhood of any phase-space point. -/
theorem not_eventually_isCurrentValuePointSymmetryAt_illustrativeGen4
    (ζ : ℝ → ℝ → ℝ → ℝ) (z : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    ¬ ∀ᶠ w in 𝓝 z,
      IsCurrentValuePointSymmetryAt
        (scalarGenerator (illustrativeLiftTQ (fun _ _ ↦ 0))
          (illustrativeLiftTQ (fun s _ ↦ Real.exp s)) ζ)
        (scalarPhaseFun (illustrativeReducedH 1 2 1))
        (illustrativeDiscountForce 1) w.1 w.2.1 w.2.2 := by
  intro hev
  have hζ_all : ∀ᶠ w in 𝓝 z, ζ w.1 (w.2.1 0) (w.2.2 0) = 2 * Real.exp w.1 := by
    filter_upwards [hev] with w hw
    exact (illustrativeGen4_pointSymmetry_firstEq_iff ζ w.1 w.2.1 w.2.2).mp hw.1
  have hζ_t : (fun s ↦ ζ s (z.2.1 0) (z.2.2 0)) =ᶠ[𝓝 z.1] fun s ↦ 2 * Real.exp s :=
    (Continuous.tendsto (continuous_id.prodMk continuous_const) z.1).eventually hζ_all
  have hq_ext : (fun _ : Fin 1 ↦ z.2.1 0) = z.2.1 :=
    funext fun i ↦ congrArg z.2.1 (Fin.fin_one_eq_zero i).symm
  have hp_ext : (fun _ : Fin 1 ↦ z.2.2 0) = z.2.2 :=
    funext fun i ↦ congrArg z.2.2 (Fin.fin_one_eq_zero i).symm
  have hζ_q : (fun x ↦ ζ z.1 x (z.2.2 0)) =ᶠ[𝓝 (z.2.1 0)] fun _ ↦ 2 * Real.exp z.1 := by
    have hcont : Continuous (fun x : ℝ ↦ (z.1, (fun _ : Fin 1 ↦ x), z.2.2)) :=
      continuous_const.prodMk ((continuous_pi fun _ ↦ continuous_id).prodMk continuous_const)
    have ht := hcont.tendsto (z.2.1 0)
    rw [hq_ext] at ht
    filter_upwards [ht.eventually hζ_all] with x hx
    exact hx
  have hζ_p : (fun x ↦ ζ z.1 (z.2.1 0) x) =ᶠ[𝓝 (z.2.2 0)] fun _ ↦ 2 * Real.exp z.1 := by
    have hcont : Continuous (fun x : ℝ ↦ (z.1, z.2.1, (fun _ : Fin 1 ↦ x))) :=
      continuous_const.prodMk (continuous_const.prodMk (continuous_pi fun _ ↦ continuous_id))
    have ht := hcont.tendsto (z.2.2 0)
    rw [hp_ext] at ht
    filter_upwards [ht.eventually hζ_all] with x hx
    exact hx
  have hζ0 : ζ z.1 (z.2.1 0) (z.2.2 0) = 2 * Real.exp z.1 := hζ_all.self_of_nhds
  have h2_at := (hev.self_of_nhds).2 0
  have h2_eval := illustrativeGen4_pointSymmetry_secondEq_eval z.1 z.2.1 z.2.2
  simp only [totalDeriv_scalarPhaseFun, scalarGenerator_timeCoeff, scalarGenerator_stateCoeff,
    scalarGenerator_costateCoeff, PhaseGenerator.apply_eval, Fin.sum_univ_one, Fin.isValue,
    scalarPhaseFun_apply, illustrativeLiftTQ_apply, deriv_const', mul_zero,
    add_zero] at h2_at h2_eval
  rw [hζ_t.deriv_eq, hζ_q.deriv_eq, hζ_p.deriv_eq, hζ0] at h2_at
  simp only [deriv_const', mul_zero, zero_mul, add_zero, zero_add] at h2_at h2_eval
  exact h2_eval.2 (h2_at ▸ h2_eval.1.symm)

/-! ### 3. Five Conserved First Integrals, Functional Independence & Erratum 2 -/

/-- Repaired first integral `I₁ = ((1/2) p q - (q - 2 q² - u² - u + p u) + (1/2) q) e^{-t}`
associated with `(X₁, B₁)`. -/
noncomputable def illustrativeI1 (t q p u : ℝ) : ℝ :=
  ((1 / 2) * p * q - (q - 2 * q ^ 2 - u ^ 2 - u + p * u) + (1 / 2) * q) * Real.exp (-t)

@[simp, grind =]
theorem illustrativeI1_apply (t q p u : ℝ) :
    illustrativeI1 t q p u =
      ((1 / 2) * p * q - (q - 2 * q ^ 2 - u ^ 2 - u + p * u) + (1 / 2) * q) * Real.exp (-t) := rfl

/-- Printed first integral `I₁` with constant `1/2` in place of `(1/2) q`. -/
noncomputable def printedIllustrativeI1 (t q p u : ℝ) : ℝ :=
  ((1 / 2) * p * q - (q - 2 * q ^ 2 - u ^ 2 - u + p * u) + 1 / 2) * Real.exp (-t)

@[simp, grind =]
theorem printedIllustrativeI1_apply (t q p u : ℝ) :
    printedIllustrativeI1 t q p u =
      ((1 / 2) * p * q - (q - 2 * q ^ 2 - u ^ 2 - u + p * u) + 1 / 2) * Real.exp (-t) := rfl

/-- Second first integral `I₂ = (2 p q - (q - 2 q² - u² - u + p u) - 6 q² - q) e^{2t}`
associated with `(X₂, B₂)`. -/
noncomputable def illustrativeI2 (t q p u : ℝ) : ℝ :=
  (2 * p * q - (q - 2 * q ^ 2 - u ^ 2 - u + p * u) - 6 * q ^ 2 - q) * Real.exp (2 * t)

@[simp, grind =]
theorem illustrativeI2_apply (t q p u : ℝ) :
    illustrativeI2 t q p u =
      (2 * p * q - (q - 2 * q ^ 2 - u ^ 2 - u + p * u) - 6 * q ^ 2 - q) * Real.exp (2 * t) := rfl

/-- Third first integral `I₃ = (-p q - (q - 2 q² - u² - u + p u) - 3 q² + 2 q) e^{-4t}`
associated with `(X₃, B₃)`. -/
noncomputable def illustrativeI3 (t q p u : ℝ) : ℝ :=
  (-p * q - (q - 2 * q ^ 2 - u ^ 2 - u + p * u) - 3 * q ^ 2 + 2 * q) * Real.exp (-4 * t)

@[simp, grind =]
theorem illustrativeI3_apply (t q p u : ℝ) :
    illustrativeI3 t q p u =
      (-p * q - (q - 2 * q ^ 2 - u ^ 2 - u + p * u) - 3 * q ^ 2 + 2 * q) * Real.exp (-4 * t) := rfl

/-- Fourth first integral `I₄ = (p - 4 q - 1) e^t` associated with `(X₄, B₄)`. -/
noncomputable def illustrativeI4 (t q p _u : ℝ) : ℝ :=
  (p - 4 * q - 1) * Real.exp t

@[simp, grind =]
theorem illustrativeI4_apply (t q p u : ℝ) :
    illustrativeI4 t q p u = (p - 4 * q - 1) * Real.exp t := rfl

/-- Fifth first integral `I₅ = (p + 2 q - 1) e^{-2t}` associated with `(X₅, B₅)`. -/
noncomputable def illustrativeI5 (t q p _u : ℝ) : ℝ :=
  (p + 2 * q - 1) * Real.exp (-2 * t)

@[simp, grind =]
theorem illustrativeI5_apply (t q p u : ℝ) :
    illustrativeI5 t q p u = (p + 2 * q - 1) * Real.exp (-2 * t) := rfl

/-- Noether first integral of `(X₁, B₁)` equals `illustrativeI1` on `p = 2 u + 1`. -/
theorem noetherIntegral_illustrativeGen1 (t q u : ℝ) :
    noetherIntegral illustrativeGen1 illustrativeGauge1
        (scalarPhaseFun (illustrativeReducedH 1 2 1)) t (fun _ ↦ q) (fun _ ↦ 2 * u + 1) =
      illustrativeI1 t q (2 * u + 1) u := by
  simp only [noetherIntegral_apply, Fin.sum_univ_one, illustrativeGen1,
    illustrativeGauge1, illustrativeStateGen_def, scalarGenerator_timeCoeff,
    scalarGenerator_stateCoeff, scalarPhaseFun_apply, illustrativeLiftTQ_apply,
    illustrativeReducedH_apply, illustrativeControlH_apply, illustrativeFeedbackU_apply,
    illustrativeI1_apply]
  field_simp; ring

/-- Noether first integral of `(X₂, B₂)` equals `illustrativeI2` on `p = 2 u + 1`. -/
theorem noetherIntegral_illustrativeGen2 (t q u : ℝ) :
    noetherIntegral illustrativeGen2 illustrativeGauge2
        (scalarPhaseFun (illustrativeReducedH 1 2 1)) t (fun _ ↦ q) (fun _ ↦ 2 * u + 1) =
      illustrativeI2 t q (2 * u + 1) u := by
  simp only [noetherIntegral_apply, Fin.sum_univ_one, illustrativeGen2,
    illustrativeGauge2, illustrativeStateGen_def, scalarGenerator_timeCoeff,
    scalarGenerator_stateCoeff, scalarPhaseFun_apply, illustrativeLiftTQ_apply,
    illustrativeReducedH_apply, illustrativeControlH_apply, illustrativeFeedbackU_apply,
    illustrativeI2_apply]
  field_simp; ring

/-- Noether first integral of `(X₃, B₃)` equals `illustrativeI3` on `p = 2 u + 1`. -/
theorem noetherIntegral_illustrativeGen3 (t q u : ℝ) :
    noetherIntegral illustrativeGen3 illustrativeGauge3
        (scalarPhaseFun (illustrativeReducedH 1 2 1)) t (fun _ ↦ q) (fun _ ↦ 2 * u + 1) =
      illustrativeI3 t q (2 * u + 1) u := by
  simp only [noetherIntegral_apply, Fin.sum_univ_one, illustrativeGen3,
    illustrativeGauge3, illustrativeStateGen_def, scalarGenerator_timeCoeff,
    scalarGenerator_stateCoeff, scalarPhaseFun_apply, illustrativeLiftTQ_apply,
    illustrativeReducedH_apply, illustrativeControlH_apply, illustrativeFeedbackU_apply,
    illustrativeI3_apply]
  field_simp; ring

/-- Noether first integral of `(X₄, B₄)` equals `illustrativeI4` on `p = 2 u + 1`. -/
theorem noetherIntegral_illustrativeGen4 (t q u : ℝ) :
    noetherIntegral illustrativeGen4 illustrativeGauge4
        (scalarPhaseFun (illustrativeReducedH 1 2 1)) t (fun _ ↦ q) (fun _ ↦ 2 * u + 1) =
      illustrativeI4 t q (2 * u + 1) u := by
  simp only [noetherIntegral_apply, Fin.sum_univ_one, illustrativeGen4,
    illustrativeGauge4, illustrativeStateGen_def, scalarGenerator_timeCoeff,
    scalarGenerator_stateCoeff, scalarPhaseFun_apply, illustrativeLiftTQ_apply,
    illustrativeReducedH_apply, illustrativeControlH_apply, illustrativeFeedbackU_apply,
    illustrativeI4_apply]
  ring

/-- Noether first integral of `(X₅, B₅)` equals `illustrativeI5` on `p = 2 u + 1`. -/
theorem noetherIntegral_illustrativeGen5 (t q u : ℝ) :
    noetherIntegral illustrativeGen5 illustrativeGauge5
        (scalarPhaseFun (illustrativeReducedH 1 2 1)) t (fun _ ↦ q) (fun _ ↦ 2 * u + 1) =
      illustrativeI5 t q (2 * u + 1) u := by
  simp only [noetherIntegral_apply, Fin.sum_univ_one, illustrativeGen5,
    illustrativeGauge5, illustrativeStateGen_def, scalarGenerator_timeCoeff,
    scalarGenerator_stateCoeff, scalarPhaseFun_apply, illustrativeLiftTQ_apply,
    illustrativeReducedH_apply, illustrativeControlH_apply, illustrativeFeedbackU_apply,
    illustrativeI5_apply]
  ring

/-- Conservation `d/dt I₄(t, q(t), p(t), u(t)) = 0` along solutions of the benchmark system. -/
theorem hasDerivAt_illustrativeI4_zero {q p u : ℝ → ℝ} {J : Set ℝ}
    (hsol : IsIllustrativeSystemSol 1 2 1 1 q p u J) {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun s ↦ illustrativeI4 s (q s) (p s) (u s)) 0 t := by
  rcases hsol t ht with ⟨hpu, hq, hp⟩
  have hlin : HasDerivAt (fun s ↦ p s - 4 * q s - 1) (4 * q t + p t - 1 - 4 * u t) t :=
    ((hp.sub (hq.const_mul 4)).sub_const 1).congr_deriv (by ring)
  have hval : (4 * q t + p t - 1 - 4 * u t) * Real.exp t +
      (p t - 4 * q t - 1) * Real.exp t = 0 := by rw [hpu]; ring
  exact hval ▸ hlin.mul (Real.hasDerivAt_exp t)

/-- Conservation `d/dt I₅(t, q(t), p(t), u(t)) = 0` along solutions of the benchmark system. -/
theorem hasDerivAt_illustrativeI5_zero {q p u : ℝ → ℝ} {J : Set ℝ}
    (hsol : IsIllustrativeSystemSol 1 2 1 1 q p u J) {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (fun s ↦ illustrativeI5 s (q s) (p s) (u s)) 0 t := by
  rcases hsol t ht with ⟨hpu, hq, hp⟩
  have hlin : HasDerivAt (fun s ↦ p s + 2 * q s - 1) (4 * q t + p t - 1 + 2 * u t) t :=
    ((hp.add (hq.const_mul 2)).sub_const 1).congr_deriv (by ring)
  have hexp : HasDerivAt (fun s ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-2)).exp
  have hval : (4 * q t + p t - 1 + 2 * u t) * Real.exp (-2 * t) +
      (p t + 2 * q t - 1) * (-2 * Real.exp (-2 * t)) = 0 := by rw [hpu]; ring
  exact hval ▸ hlin.mul hexp

/-- Algebraic dependence `I₁ = -(1/4) I₄ I₅` on `p = 2 u + 1`. -/
theorem illustrativeI1_eq_neg_quarter_I4_mul_I5 (t q u : ℝ) :
    illustrativeI1 t q (2 * u + 1) u =
      -(1 / 4) * illustrativeI4 t q (2 * u + 1) u * illustrativeI5 t q (2 * u + 1) u := by
  simp only [illustrativeI1_apply, illustrativeI4_apply, illustrativeI5_apply]
  have hexp : Real.exp t * Real.exp (-2 * t) = Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ((1 / 2) * (2 * u + 1) * q - (q - 2 * q ^ 2 - u ^ 2 - u + (2 * u + 1) * u) +
          (1 / 2) * q) * Real.exp (-t)
      = (u * q + 2 * q ^ 2 - u ^ 2) * (Real.exp t * Real.exp (-2 * t)) := by
          rw [hexp]; ring
    _ = -(1 / 4) * ((2 * u + 1 - 4 * q - 1) * Real.exp t) *
          ((2 * u + 1 + 2 * q - 1) * Real.exp (-2 * t)) := by ring

/-- Algebraic dependence `I₂ = -(1/4) I₄²` on `p = 2 u + 1`. -/
theorem illustrativeI2_eq_neg_quarter_I4_sq (t q u : ℝ) :
    illustrativeI2 t q (2 * u + 1) u = -(1 / 4) * illustrativeI4 t q (2 * u + 1) u ^ 2 := by
  simp only [illustrativeI2_apply, illustrativeI4_apply]
  have hexp : Real.exp t ^ 2 = Real.exp (2 * t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  calc (2 * (2 * u + 1) * q - (q - 2 * q ^ 2 - u ^ 2 - u + (2 * u + 1) * u) -
          6 * q ^ 2 - q) * Real.exp (2 * t)
      = (4 * u * q - 4 * q ^ 2 - u ^ 2) * Real.exp t ^ 2 := by rw [hexp]; ring
    _ = -(1 / 4) * ((2 * u + 1 - 4 * q - 1) * Real.exp t) ^ 2 := by ring

/-- Algebraic dependence `I₃ = -(1/4) I₅²` on `p = 2 u + 1`. -/
theorem illustrativeI3_eq_neg_quarter_I5_sq (t q u : ℝ) :
    illustrativeI3 t q (2 * u + 1) u = -(1 / 4) * illustrativeI5 t q (2 * u + 1) u ^ 2 := by
  simp only [illustrativeI3_apply, illustrativeI5_apply]
  have hexp : Real.exp (-2 * t) ^ 2 = Real.exp (-4 * t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  calc (-(2 * u + 1) * q - (q - 2 * q ^ 2 - u ^ 2 - u + (2 * u + 1) * u) -
          3 * q ^ 2 + 2 * q) * Real.exp (-4 * t)
      = (-2 * u * q - q ^ 2 - u ^ 2) * Real.exp (-2 * t) ^ 2 := by rw [hexp]; ring
    _ = -(1 / 4) * ((2 * u + 1 + 2 * q - 1) * Real.exp (-2 * t)) ^ 2 := by ring

/-- Conservation `d/dt I₁(t, q(t), p(t), u(t)) = 0` along solutions of the benchmark system. -/
theorem hasDerivAt_illustrativeI1_zero {q p u : ℝ → ℝ} {J : Set ℝ}
    (hsol : IsIllustrativeSystemSol 1 2 1 1 q p u J) {t : ℝ} (hJ : J ∈ 𝓝 t) :
    HasDerivAt (fun s ↦ illustrativeI1 s (q s) (p s) (u s)) 0 t := by
  have ht : t ∈ J := mem_of_mem_nhds hJ
  have hprod := (((hasDerivAt_illustrativeI4_zero hsol ht).const_mul (-(1 / 4))).mul
    (hasDerivAt_illustrativeI5_zero hsol ht)).congr_deriv (by ring : _ = (0 : ℝ))
  refine hprod.congr_of_eventuallyEq ?_
  filter_upwards [hJ] with s hs
  dsimp only [Pi.mul_apply]
  have hps : p s = 2 * u s + 1 := by linarith [(hsol s hs).1]
  rw [hps]; exact illustrativeI1_eq_neg_quarter_I4_mul_I5 s (q s) (u s)

/-- Conservation `d/dt I₂(t, q(t), p(t), u(t)) = 0` along solutions of the benchmark system. -/
theorem hasDerivAt_illustrativeI2_zero {q p u : ℝ → ℝ} {J : Set ℝ}
    (hsol : IsIllustrativeSystemSol 1 2 1 1 q p u J) {t : ℝ} (hJ : J ∈ 𝓝 t) :
    HasDerivAt (fun s ↦ illustrativeI2 s (q s) (p s) (u s)) 0 t := by
  have ht : t ∈ J := mem_of_mem_nhds hJ
  have hpow := (((hasDerivAt_pow 2 (illustrativeI4 t (q t) (p t) (u t))).comp t
    (hasDerivAt_illustrativeI4_zero hsol ht)).const_mul (-(1 / 4))).congr_deriv
    (by ring : _ = (0 : ℝ))
  refine hpow.congr_of_eventuallyEq ?_
  filter_upwards [hJ] with s hs
  dsimp only [Function.comp_apply]
  have hps : p s = 2 * u s + 1 := by linarith [(hsol s hs).1]
  rw [hps]; exact illustrativeI2_eq_neg_quarter_I4_sq s (q s) (u s)

/-- Conservation `d/dt I₃(t, q(t), p(t), u(t)) = 0` along solutions of the benchmark system. -/
theorem hasDerivAt_illustrativeI3_zero {q p u : ℝ → ℝ} {J : Set ℝ}
    (hsol : IsIllustrativeSystemSol 1 2 1 1 q p u J) {t : ℝ} (hJ : J ∈ 𝓝 t) :
    HasDerivAt (fun s ↦ illustrativeI3 s (q s) (p s) (u s)) 0 t := by
  have ht : t ∈ J := mem_of_mem_nhds hJ
  have hpow := (((hasDerivAt_pow 2 (illustrativeI5 t (q t) (p t) (u t))).comp t
    (hasDerivAt_illustrativeI5_zero hsol ht)).const_mul (-(1 / 4))).congr_deriv
    (by ring : _ = (0 : ℝ))
  refine hpow.congr_of_eventuallyEq ?_
  filter_upwards [hJ] with s hs
  dsimp only [Function.comp_apply]
  have hps : p s = 2 * u s + 1 := by linarith [(hsol s hs).1]
  rw [hps]; exact illustrativeI3_eq_neg_quarter_I5_sq s (q s) (u s)

/-- Explicit global bijection `(q, p) ↦ (I₄(t, q, p, 0), I₅(t, q, p, 0))` at fixed `t : ℝ`,
witnessing the functional independence of `(I₄, I₅)`. -/
noncomputable def illustrativeI4I5Equiv (t : ℝ) : (ℝ × ℝ) ≃ (ℝ × ℝ) where
  toFun qp := (illustrativeI4 t qp.1 qp.2 0, illustrativeI5 t qp.1 qp.2 0)
  invFun y :=
    ((y.2 * Real.exp (2 * t) - y.1 * Real.exp (-t)) / 6,
      1 + (y.1 * Real.exp (-t) + 2 * y.2 * Real.exp (2 * t)) / 3)
  left_inv := fun ⟨q, p⟩ ↦ by
    simp only [illustrativeI4_apply, illustrativeI5_apply]
    have h1 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    have h2 : Real.exp (-2 * t) * Real.exp (2 * t) = 1 := by rw [← Real.exp_add]; simp
    ext <;> dsimp only
    · linear_combination ((p + 2 * q - 1) / 6) * h2 - ((p - 4 * q - 1) / 6) * h1
    · linear_combination ((p - 4 * q - 1) / 3) * h1 + (2 * (p + 2 * q - 1) / 3) * h2
  right_inv := fun ⟨y₁, y₂⟩ ↦ by
    simp only [illustrativeI4_apply, illustrativeI5_apply]
    have h1 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    have h2 : Real.exp (2 * t) * Real.exp (-2 * t) = 1 := by rw [← Real.exp_add]; simp
    ext <;> dsimp only
    · linear_combination y₁ * h1
    · linear_combination y₂ * h2

/-- Genuine solution counterexample to the printed `I₁` formula: along `q(t) = e^{-t}`,
`u(t) = -e^{-t}`, `p(t) = 1 - 2 e^{-t}`, `printedIllustrativeI1` takes distinct values at
`t = 0` and `t = 1`. -/
theorem counterexample_printedIllustrativeI1_not_const :
    let q : ℝ → ℝ := fun t ↦ Real.exp (-t)
    let u : ℝ → ℝ := fun t ↦ -Real.exp (-t)
    let p : ℝ → ℝ := fun t ↦ 1 - 2 * Real.exp (-t)
    IsIllustrativeSystemSol 1 2 1 1 q p u Set.univ ∧
      printedIllustrativeI1 0 (q 0) (p 0) (u 0) ≠
        printedIllustrativeI1 1 (q 1) (p 1) (u 1) := by
  dsimp only
  set q : ℝ → ℝ := fun t ↦ Real.exp (-t)
  set u : ℝ → ℝ := fun t ↦ -Real.exp (-t)
  set p : ℝ → ℝ := fun t ↦ 1 - 2 * Real.exp (-t)
  have hq_d (t : ℝ) : HasDerivAt q (u t) t := by
    simpa [q, u] using ((hasDerivAt_id t).neg).exp
  have hp_d (t : ℝ) : HasDerivAt p (2 * 2 * q t - 1 + p t * 1) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * Real.exp (-s)) (-2 * Real.exp (-t)) t := by
      simpa [neg_mul] using hasDerivAt_const_mul_exp 2 (-1) t
    exact ((hasDerivAt_const t (1 : ℝ)).sub h1).congr_deriv (by simp [q, p]; ring)
  refine ⟨fun t _ ↦ ⟨by simp [p, u]; ring, hq_d t, hp_d t⟩, ?_⟩
  have h0 : printedIllustrativeI1 0 (q 0) (p 0) (u 0) = 0 := by
    simp [printedIllustrativeI1_apply, q, u, p]; ring
  have h1 : printedIllustrativeI1 1 (q 1) (p 1) (u 1) =
      (1 / 2) * (1 - Real.exp (-1)) * Real.exp (-1) := by
    simp [printedIllustrativeI1_apply, q, u, p]; ring
  rw [h0, h1]
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  exact Ne.symm (mul_ne_zero (mul_ne_zero (by norm_num) (by linarith)) (Real.exp_ne_zero (-1)))

/-! ### 4. First-Order Reduction, Erratum 3 & Infinite-Horizon Optimality -/

/-- Solving `I₄ = A₁` for the costate variable gives `p = 4 q + 1 + A₁ e^{-t}`. -/
theorem illustrativeI4_eq_iff_costate (A₁ t q p u : ℝ) :
    illustrativeI4 t q p u = A₁ ↔ p = 4 * q + 1 + A₁ * Real.exp (-t) := by
  rw [illustrativeI4_apply]
  have hexp : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  constructor
  · intro h
    have h1 : (p - 4 * q - 1) * (Real.exp (-t) * Real.exp t) = A₁ * Real.exp (-t) := by
      calc (p - 4 * q - 1) * (Real.exp (-t) * Real.exp t)
          = ((p - 4 * q - 1) * Real.exp t) * Real.exp (-t) := by ring
        _ = A₁ * Real.exp (-t) := by rw [h]
    rw [hexp, mul_one] at h1
    linarith
  · intro h
    have h1 : (p - 4 * q - 1) * Real.exp t = A₁ * (Real.exp (-t) * Real.exp t) := by
      calc (p - 4 * q - 1) * Real.exp t
          = (A₁ * Real.exp (-t)) * Real.exp t := by rw [h]; ring
        _ = A₁ * (Real.exp (-t) * Real.exp t) := by ring
    rw [hexp, mul_one] at h1
    exact h1

/-- Substituting `p = 4 q + 1 + A₁ e^{-t}` into `p = 2 u + 1` gives
`u = (4 q + A₁ e^{-t}) / 2`. -/
theorem illustrativeControl_of_I4_eq {A₁ t q p u : ℝ}
    (hI : illustrativeI4 t q p u = A₁) (hpu : p = 2 * 1 * u + 1) :
    u = (4 * q + A₁ * Real.exp (-t)) / 2 := by
  have hp := (illustrativeI4_eq_iff_costate A₁ t q p u).mp hI
  linarith

/-- Eliminating `(p, u)` via `I₄ = A₁` reduces the state equation `q̇ = u` to the first-order
linear equation `q̇(t) = (4 q(t) + A₁ e^{-t}) / 2`. -/
theorem illustrativeReducedODE_of_I4_eq {A₁ : ℝ} {q p u : ℝ → ℝ} {J : Set ℝ}
    (hsol : IsIllustrativeSystemSol 1 2 1 1 q p u J)
    (hI : ∀ t ∈ J, illustrativeI4 t (q t) (p t) (u t) = A₁) :
    ∀ t ∈ J, HasDerivAt q ((4 * q t + A₁ * Real.exp (-t)) / 2) t := fun t ht ↦
  (illustrativeControl_of_I4_eq (hI t ht) (hsol t ht).1) ▸ (hsol t ht).2.1

/-- Repaired closed-form state trajectory `q(t) = -(A₁ / 6) e^{-t} + A₂ e^{2t}` solving
`q̇ = (4 q + A₁ e^{-t}) / 2`. -/
noncomputable def illustrativeRepairedQ (A₁ A₂ t : ℝ) : ℝ :=
  -(A₁ / 6) * Real.exp (-t) + A₂ * Real.exp (2 * t)

theorem illustrativeRepairedQ_def (A₁ A₂ : ℝ) :
    illustrativeRepairedQ A₁ A₂ = fun t ↦ -(A₁ / 6) * Real.exp (-t) + A₂ * Real.exp (2 * t) := rfl

@[simp, grind =]
theorem illustrativeRepairedQ_apply (A₁ A₂ t : ℝ) :
    illustrativeRepairedQ A₁ A₂ t = -(A₁ / 6) * Real.exp (-t) + A₂ * Real.exp (2 * t) := rfl

/-- Printed closed-form state formula `q(t) = (A₁ / 2) e^{-t} + A₂ e^{2t}`. -/
noncomputable def printedIllustrativeQ (A₁ A₂ t : ℝ) : ℝ :=
  (A₁ / 2) * Real.exp (-t) + A₂ * Real.exp (2 * t)

theorem printedIllustrativeQ_def (A₁ A₂ : ℝ) :
    printedIllustrativeQ A₁ A₂ = fun t ↦ (A₁ / 2) * Real.exp (-t) + A₂ * Real.exp (2 * t) := rfl

@[simp, grind =]
theorem printedIllustrativeQ_apply (A₁ A₂ t : ℝ) :
    printedIllustrativeQ A₁ A₂ t = (A₁ / 2) * Real.exp (-t) + A₂ * Real.exp (2 * t) := rfl

/-- Exact bidirectional solution of the reduced linear differential equation
`q̇(t) = (4 q(t) + A₁ e^{-t}) / 2` on `ℝ`. -/
theorem hasDerivAt_illustrativeReducedODE_iff_repairedQ (A₁ : ℝ) (q : ℝ → ℝ) :
    (∀ t, HasDerivAt q ((4 * q t + A₁ * Real.exp (-t)) / 2) t) ↔
      ∃ A₂ : ℝ, ∀ t, q t = illustrativeRepairedQ A₁ A₂ t := by
  constructor
  · intro hode
    let w : ℝ → ℝ := fun t ↦ q t + (A₁ / 6) * Real.exp (-t)
    have hw_deriv (t : ℝ) : HasDerivAt w (2 * w t) t := by
      have hexp : HasDerivAt (fun s ↦ (A₁ / 6) * Real.exp (-s)) (-(A₁ / 6) * Real.exp (-t)) t := by
        simpa [neg_mul] using hasDerivAt_const_mul_exp (A₁ / 6) (-1) t
      exact ((hode t).add hexp).congr_deriv (by simp [w]; ring)
    obtain ⟨A₂, hA₂⟩ := firstOrder_linear_ode_iff.mp
      ⟨fun t ↦ (hw_deriv t).differentiableAt, fun t ↦ (hw_deriv t).deriv⟩
    refine ⟨A₂, fun t ↦ ?_⟩
    have hwt := hA₂ t
    simp only [w, illustrativeRepairedQ_apply] at hwt ⊢; linarith
  · rintro ⟨A₂, hq⟩ t
    rw [show q = illustrativeRepairedQ A₁ A₂ from funext hq]
    have h1 : HasDerivAt (fun s ↦ -(A₁ / 6) * Real.exp (-s)) ((A₁ / 6) * Real.exp (-t)) t := by
      simpa [neg_mul] using hasDerivAt_const_mul_exp (-(A₁ / 6)) (-1) t
    exact (h1.add (hasDerivAt_const_mul_exp A₂ 2 t)).congr_deriv
      (by simp [illustrativeRepairedQ_apply]; ring)

/-- Complete two-parameter characterization of global solutions `(q, p, u)` to the benchmark
state-costate-control system on `ℝ`. -/
theorem isIllustrativeSystemSol_benchmark_iff (q p u : ℝ → ℝ) :
    IsIllustrativeSystemSol 1 2 1 1 q p u Set.univ ↔
      ∃ A₁ A₂ : ℝ, ∀ t,
        q t = illustrativeRepairedQ A₁ A₂ t ∧
        u t = (A₁ / 6) * Real.exp (-t) + 2 * A₂ * Real.exp (2 * t) ∧
        p t = 1 + (A₁ / 3) * Real.exp (-t) + 4 * A₂ * Real.exp (2 * t) := by
  constructor
  · intro hsol
    set A₁ := illustrativeI4 0 (q 0) (p 0) (u 0)
    have hI (t : ℝ) : illustrativeI4 t (q t) (p t) (u t) = A₁ :=
      eq_eval_zero_of_hasDerivAt_zero
        (fun s ↦ hasDerivAt_illustrativeI4_zero hsol (mem_univ s)) t
    obtain ⟨A₂, hq⟩ := (hasDerivAt_illustrativeReducedODE_iff_repairedQ A₁ q).mp
      (fun t ↦ illustrativeReducedODE_of_I4_eq hsol (fun s _ ↦ hI s) t (mem_univ t))
    refine ⟨A₁, A₂, fun t ↦ ?_⟩
    have hu := illustrativeControl_of_I4_eq (hI t) (hsol t (mem_univ t)).1
    have hp := (illustrativeI4_eq_iff_costate A₁ t (q t) (p t) (u t)).mp (hI t)
    rw [hq t] at hu hp
    simp only [illustrativeRepairedQ_apply] at hu hp
    exact ⟨hq t, hu.trans (by ring), hp.trans (by ring)⟩
  · rintro ⟨A₁, A₂, hall⟩ t _
    rw [show q = illustrativeRepairedQ A₁ A₂ from funext fun s ↦ (hall s).1,
      show u = fun s ↦ (A₁ / 6) * Real.exp (-s) + 2 * A₂ * Real.exp (2 * s) from
        funext fun s ↦ (hall s).2.1,
      show p = fun s ↦ 1 + (A₁ / 3) * Real.exp (-s) + 4 * A₂ * Real.exp (2 * s) from
        funext fun s ↦ (hall s).2.2]
    have hq_d := (hasDerivAt_illustrativeReducedODE_iff_repairedQ A₁
      (illustrativeRepairedQ A₁ A₂)).mpr ⟨A₂, fun _ ↦ rfl⟩ t
    have h1 : HasDerivAt (fun s ↦ (A₁ / 3) * Real.exp (-s)) (-(A₁ / 3) * Real.exp (-t)) t := by
      simpa [neg_mul] using hasDerivAt_const_mul_exp (A₁ / 3) (-1) t
    have hp_d :
        HasDerivAt (fun s ↦ 1 + (A₁ / 3) * Real.exp (-s) + 4 * A₂ * Real.exp (2 * s))
          (-(A₁ / 3) * Real.exp (-t) + 8 * A₂ * Real.exp (2 * t)) t :=
      (((hasDerivAt_const t (1 : ℝ)).add h1).add
        (hasDerivAt_const_mul_exp (4 * A₂) 2 t)).congr_deriv (by ring)
    refine ⟨by ring, hq_d.congr_deriv (by simp [illustrativeRepairedQ_apply]; ring),
      hp_d.congr_deriv (by simp [illustrativeRepairedQ_apply]; ring)⟩

/-- Erratum counterexample: for every `A₁ ≠ 0`, `A₂`, and `t`, the printed closed-form formula
`printedIllustrativeQ A₁ A₂` fails to solve `q̇(t) = (4 q(t) + A₁ e^{-t}) / 2`. -/
theorem not_hasDerivAt_printedIllustrativeQ {A₁ : ℝ} (hA₁ : A₁ ≠ 0) (A₂ t : ℝ) :
    ¬ HasDerivAt (printedIllustrativeQ A₁ A₂)
      ((4 * printedIllustrativeQ A₁ A₂ t + A₁ * Real.exp (-t)) / 2) t := by
  intro hd
  have h1 : HasDerivAt (fun s ↦ (A₁ / 2) * Real.exp (-s)) (-(A₁ / 2) * Real.exp (-t)) t := by
    simpa [neg_mul] using hasDerivAt_const_mul_exp (A₁ / 2) (-1) t
  have hd_true :
      HasDerivAt (fun s ↦ (A₁ / 2) * Real.exp (-s) + A₂ * Real.exp (2 * s))
        (-(A₁ / 2) * Real.exp (-t) + 2 * A₂ * Real.exp (2 * t)) t :=
    (h1.add (hasDerivAt_const_mul_exp A₂ 2 t)).congr_deriv (by ring)
  have heq := hd_true.unique hd
  simp only [printedIllustrativeQ_apply] at heq
  exact mul_ne_zero (mul_ne_zero two_ne_zero hA₁) (Real.exp_ne_zero (-t)) (by linarith)

/-- Transversal optimal state trajectory `q*(t) = q₀ e^{-t}` starting from `q*(0) = q₀`. -/
noncomputable def illustrativeOptQ (q₀ t : ℝ) : ℝ :=
  q₀ * Real.exp (-t)

theorem illustrativeOptQ_def (q₀ : ℝ) :
    illustrativeOptQ q₀ = fun t ↦ q₀ * Real.exp (-t) := rfl

@[simp, grind =]
theorem illustrativeOptQ_apply (q₀ t : ℝ) :
    illustrativeOptQ q₀ t = q₀ * Real.exp (-t) := rfl

/-- Transversal optimal control `u*(t) = -q₀ e^{-t}`. -/
noncomputable def illustrativeOptU (q₀ t : ℝ) : ℝ :=
  -q₀ * Real.exp (-t)

theorem illustrativeOptU_def (q₀ : ℝ) :
    illustrativeOptU q₀ = fun t ↦ -q₀ * Real.exp (-t) := rfl

@[simp, grind =]
theorem illustrativeOptU_apply (q₀ t : ℝ) :
    illustrativeOptU q₀ t = -q₀ * Real.exp (-t) := rfl

/-- Transversal optimal costate `p*(t) = 1 - 2 q₀ e^{-t}`. -/
noncomputable def illustrativeOptP (q₀ t : ℝ) : ℝ :=
  1 - 2 * q₀ * Real.exp (-t)

theorem illustrativeOptP_def (q₀ : ℝ) :
    illustrativeOptP q₀ = fun t ↦ 1 - 2 * q₀ * Real.exp (-t) := rfl

@[simp, grind =]
theorem illustrativeOptP_apply (q₀ t : ℝ) :
    illustrativeOptP q₀ t = 1 - 2 * q₀ * Real.exp (-t) := rfl

/-- `(illustrativeOptQ q₀, illustrativeOptP q₀, illustrativeOptU q₀)` solves the benchmark system
on `ℝ` with `illustrativeOptQ q₀ 0 = q₀`. -/
theorem illustrativeOpt_isSystemSol (q₀ : ℝ) :
    IsIllustrativeSystemSol 1 2 1 1
        (illustrativeOptQ q₀) (illustrativeOptP q₀) (illustrativeOptU q₀) Set.univ ∧
      illustrativeOptQ q₀ 0 = q₀ := by
  refine ⟨(isIllustrativeSystemSol_benchmark_iff _ _ _).mpr ⟨-6 * q₀, 0, fun t ↦ ?_⟩, by simp⟩
  simp only [illustrativeOptQ_apply, illustrativeOptU_apply, illustrativeOptP_apply,
    illustrativeRepairedQ_apply]
  exact ⟨by ring, by ring, by ring⟩

/-- The transversal candidate satisfies `lim_{t → ∞} e^{-t} p*(t) q*(t) = 0`. -/
theorem illustrativeOpt_transversal (q₀ : ℝ) :
    Tendsto (fun t ↦ Real.exp (-t) * illustrativeOptP q₀ t * illustrativeOptQ q₀ t)
      atTop (𝓝 0) := by
  have hexp2 : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have hexp3 : Tendsto (fun t : ℝ ↦ Real.exp (-3 * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have hlim : Tendsto (fun t : ℝ ↦ q₀ * Real.exp (-2 * t) - 2 * q₀ ^ 2 * Real.exp (-3 * t))
      atTop (𝓝 0) := by
    simpa using (hexp2.const_mul q₀).sub (hexp3.const_mul (2 * q₀ ^ 2))
  refine hlim.congr fun t ↦ ?_
  simp only [illustrativeOptP_apply, illustrativeOptQ_apply]
  have h1 : Real.exp (-t) * Real.exp (-t) = Real.exp (-2 * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-t) * (Real.exp (-t) * Real.exp (-t)) = Real.exp (-3 * t) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [← h1, ← h2]
  ring

/-- Uniqueness of the transversal optimal trajectory among all global solutions of the Pontryagin
system with `q(0) = q₀` and `lim_{t → ∞} e^{-t} p(t) q(t) = 0`. -/
theorem illustrativeOpt_isTransversalUnique {q p u : ℝ → ℝ} {q₀ : ℝ}
    (hsol : IsIllustrativeSystemSol 1 2 1 1 q p u Set.univ)
    (hq0 : q 0 = q₀)
    (htrans : Tendsto (fun t ↦ Real.exp (-t) * p t * q t) atTop (𝓝 0)) :
    ∀ t, q t = illustrativeOptQ q₀ t ∧
      p t = illustrativeOptP q₀ t ∧
      u t = illustrativeOptU q₀ t := by
  obtain ⟨A₁, A₂, hall⟩ := (isIllustrativeSystemSol_benchmark_iff q p u).mp hsol
  have hexp2 : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have hexp3 : Tendsto (fun t : ℝ ↦ Real.exp (-3 * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have hprod0 : Tendsto (fun t : ℝ ↦ Real.exp (-3 * t) * (Real.exp (-t) * p t * q t))
      atTop (𝓝 0) := by simpa using hexp3.mul htrans
  have hprod_alg :
      (fun t : ℝ ↦ Real.exp (-3 * t) * (Real.exp (-t) * p t * q t)) =
        fun t ↦ (Real.exp (-2 * t) + (A₁ / 3) * Real.exp (-3 * t) + 4 * A₂) *
          (-(A₁ / 6) * Real.exp (-3 * t) + A₂) := by
    ext t
    rcases hall t with ⟨hqt, _, hpt⟩
    rw [hqt, hpt]; simp only [illustrativeRepairedQ_apply]
    have hb : Real.exp (-3 * t) * (Real.exp (-t) * Real.exp (-t)) =
        Real.exp (-2 * t) * Real.exp (-3 * t) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hc : Real.exp (-3 * t) * (Real.exp (-t) * (Real.exp (-t) * Real.exp (-t))) =
        Real.exp (-3 * t) * Real.exp (-3 * t) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hd : Real.exp (-3 * t) * (Real.exp (-t) * Real.exp (2 * t)) = Real.exp (-2 * t) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have he : Real.exp (-3 * t) * (Real.exp (-t) * (Real.exp (-t) * Real.exp (2 * t))) =
        Real.exp (-3 * t) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hf : Real.exp (-3 * t) * (Real.exp (-t) * (Real.exp (2 * t) * Real.exp (2 * t))) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; simp; ring
    linear_combination -(A₁ / 6) * hb - (A₁ ^ 2 / 18) * hc + A₂ * hd - (A₁ * A₂ / 3) * he +
      4 * A₂ ^ 2 * hf
  have hlim4 : Tendsto
      (fun t : ℝ ↦ (Real.exp (-2 * t) + (A₁ / 3) * Real.exp (-3 * t) + 4 * A₂) *
        (-(A₁ / 6) * Real.exp (-3 * t) + A₂))
      atTop (𝓝 (4 * A₂ ^ 2)) := by
    have hL := ((hexp2.add (hexp3.const_mul (A₁ / 3))).add_const (4 * A₂))
    have hR := ((hexp3.const_mul (-(A₁ / 6))).add_const A₂)
    simpa [sq, mul_assoc] using hL.mul hR
  rw [hprod_alg] at hprod0
  have h4A2 : 4 * A₂ ^ 2 = 0 := tendsto_nhds_unique hlim4 hprod0
  have hA2 : A₂ = 0 := sq_eq_zero_iff.mp (by linarith)
  have hq0_eq := (hall 0).1
  simp only [illustrativeRepairedQ_apply, hA2, neg_zero, Real.exp_zero, mul_one, zero_mul,
    add_zero] at hq0_eq
  have hA1 : A₁ = -6 * q₀ := by linarith
  intro t
  rcases hall t with ⟨hqt, hut, hpt⟩
  rw [hqt, hut, hpt, hA1, hA2]
  simp only [illustrativeRepairedQ_apply, illustrativeOptQ_apply, illustrativeOptP_apply,
    illustrativeOptU_apply]
  exact ⟨by ring, by ring, by ring⟩

private lemma intervalIntegrable_exp_payoff {q u : ℝ → ℝ} {T : ℝ}
    (hq : ContinuousOn q (uIcc 0 T)) (hu : ContinuousOn u (uIcc 0 T)) :
    IntervalIntegrable (fun t ↦ Real.exp (-t) * illustrativePayoff 1 2 1 (q t) (u t))
      volume 0 T :=
  ((Real.continuous_exp.comp continuous_neg).continuousOn.mul ((((continuousOn_const.mul hq).sub
    (continuousOn_const.mul (hq.pow 2))).sub (continuousOn_const.mul (hu.pow 2))).sub
    (continuousOn_const.mul hu))).intervalIntegrable

/-- Exact finite-horizon payoff identity comparing any admissible state-control path `(q, u)`
with `q(0) = q₀` against `(illustrativeOptQ q₀, illustrativeOptU q₀)`. -/
theorem illustrativeObjective_sub_opt_eq {q u : ℝ → ℝ} {q₀ T : ℝ}
    (hq0 : q 0 = q₀)
    (hq : ∀ t ∈ uIcc 0 T, HasDerivAt q (u t) t)
    (hu : ContinuousOn u (uIcc 0 T)) :
    illustrativeObjective 1 2 1 1 q u T -
        illustrativeObjective 1 2 1 1 (illustrativeOptQ q₀) (illustrativeOptU q₀) T =
      -Real.exp (-T) * illustrativeOptP q₀ T * (q T - illustrativeOptQ q₀ T) -
        ∫ t in (0 : ℝ)..T, Real.exp (-t) *
          (2 * (q t - illustrativeOptQ q₀ t) ^ 2 + (u t - illustrativeOptU q₀ t) ^ 2) := by
  have hexp_cont : Continuous (fun t : ℝ ↦ Real.exp (-t)) :=
    Real.continuous_exp.comp continuous_neg
  have hq_cont : ContinuousOn q (uIcc 0 T) := fun t ht ↦
    (hq t ht).continuousAt.continuousWithinAt
  have hqOpt_c : ContinuousOn (illustrativeOptQ q₀) (uIcc 0 T) :=
    (continuous_const.mul hexp_cont).continuousOn
  have huOpt_c : ContinuousOn (illustrativeOptU q₀) (uIcc 0 T) :=
    (continuous_const.mul hexp_cont).continuousOn
  have hpOpt_c : ContinuousOn (illustrativeOptP q₀) (uIcc 0 T) :=
    (continuous_const.sub (continuous_const.mul hexp_cont)).continuousOn
  have hqOpt_d (t : ℝ) : HasDerivAt (illustrativeOptQ q₀) (illustrativeOptU q₀ t) t := by
    simpa [illustrativeOptQ_def, neg_mul] using hasDerivAt_const_mul_exp q₀ (-1) t
  have hpOpt_d (t : ℝ) :
      HasDerivAt (illustrativeOptP q₀)
        (4 * illustrativeOptQ q₀ t + illustrativeOptP q₀ t - 1) t := by
    have h1 : HasDerivAt (fun s ↦ 2 * q₀ * Real.exp (-s)) (-2 * q₀ * Real.exp (-t)) t := by
      simpa [neg_mul] using hasDerivAt_const_mul_exp (2 * q₀) (-1) t
    exact ((hasDerivAt_const t (1 : ℝ)).sub h1).congr_deriv
      (by simp [illustrativeOptQ_apply, illustrativeOptP_apply]; ring)
  have hbd_deriv : ∀ t ∈ uIcc 0 T,
      HasDerivAt (fun s ↦ -Real.exp (-s) * illustrativeOptP q₀ s * (q s - illustrativeOptQ q₀ s))
        (Real.exp (-t) * ((1 - 4 * illustrativeOptQ q₀ t) * (q t - illustrativeOptQ q₀ t) -
          illustrativeOptP q₀ t * (u t - illustrativeOptU q₀ t))) t := by
    intro t ht
    have hexp : HasDerivAt (fun s ↦ -Real.exp (-s)) (Real.exp (-t)) t := by
      have h := (((hasDerivAt_id t).neg).exp).neg
      simpa [Pi.neg_def] using h
    exact ((hexp.mul (hpOpt_d t)).mul ((hq t ht).sub (hqOpt_d t))).congr_deriv
      (by simp only [Pi.mul_apply, Pi.sub_apply, illustrativeOptQ_apply, illustrativeOptU_apply,
        illustrativeOptP_apply]; ring)
  have hbd_int : IntervalIntegrable
      (fun t ↦ Real.exp (-t) * ((1 - 4 * illustrativeOptQ q₀ t) * (q t - illustrativeOptQ q₀ t) -
        illustrativeOptP q₀ t * (u t - illustrativeOptU q₀ t))) volume 0 T :=
    (hexp_cont.continuousOn.mul (((continuousOn_const.sub
      (continuousOn_const.mul hqOpt_c)).mul (hq_cont.sub hqOpt_c)).sub
      (hpOpt_c.mul (hu.sub huOpt_c)))).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hbd_deriv hbd_int
  have h0_zero : -Real.exp (-0) * illustrativeOptP q₀ 0 * (q 0 - illustrativeOptQ q₀ 0) = 0 := by
    simp [hq0]
  rw [h0_zero, sub_zero] at hFTC
  have hint3 : IntervalIntegrable
      (fun t ↦ Real.exp (-t) *
        (2 * (q t - illustrativeOptQ q₀ t) ^ 2 + (u t - illustrativeOptU q₀ t) ^ 2)) volume 0 T :=
    (hexp_cont.continuousOn.mul ((continuousOn_const.mul
      ((hq_cont.sub hqOpt_c).pow 2)).add ((hu.sub huOpt_c).pow 2))).intervalIntegrable
  simp only [illustrativeObjective_apply, neg_one_mul]
  rw [← intervalIntegral.integral_sub (intervalIntegrable_exp_payoff hq_cont hu)
      (intervalIntegrable_exp_payoff hqOpt_c huOpt_c), ← hFTC,
    ← intervalIntegral.integral_sub hbd_int hint3]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [illustrativePayoff_apply, illustrativeOptQ_apply, illustrativeOptU_apply,
    illustrativeOptP_apply]
  ring

/-- Global infinite-horizon optimality: for every admissible `C¹` state-control trajectory `(q, u)`
with `q(0) = q₀` satisfying the transversality condition `lim_{T → ∞} e^{-T} p*(T) q(T) = 0`,
`limsup_{T → ∞} (J_T(q, u) - J_T(q*, u*)) ≤ 0`. -/
theorem limsup_illustrativeObjective_sub_opt_le_zero {q u : ℝ → ℝ} {q₀ : ℝ}
    (hq0 : q 0 = q₀)
    (hq : ∀ t, HasDerivAt q (u t) t)
    (hu : Continuous u)
    (htrans : Tendsto (fun T ↦ Real.exp (-T) * illustrativeOptP q₀ T * q T) atTop (𝓝 0)) :
    limsup (fun T ↦ illustrativeObjective 1 2 1 1 q u T -
      illustrativeObjective 1 2 1 1 (illustrativeOptQ q₀) (illustrativeOptU q₀) T) atTop ≤ 0 := by
  have hbd_lim : Tendsto
      (fun T ↦ -Real.exp (-T) * illustrativeOptP q₀ T * (q T - illustrativeOptQ q₀ T))
      atTop (𝓝 0) := by
    have heq : (fun T ↦ -Real.exp (-T) * illustrativeOptP q₀ T * (q T - illustrativeOptQ q₀ T)) =
        fun T ↦ -(Real.exp (-T) * illustrativeOptP q₀ T * q T -
          Real.exp (-T) * illustrativeOptP q₀ T * illustrativeOptQ q₀ T) := by ext T; ring
    rw [heq]; simpa using (htrans.sub (illustrativeOpt_transversal q₀)).neg
  have hle : ∀ᶠ T in atTop,
      illustrativeObjective 1 2 1 1 q u T -
        illustrativeObjective 1 2 1 1 (illustrativeOptQ q₀) (illustrativeOptU q₀) T ≤
      -Real.exp (-T) * illustrativeOptP q₀ T * (q T - illustrativeOptQ q₀ T) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    rw [illustrativeObjective_sub_opt_eq hq0 (fun t _ ↦ hq t) hu.continuousOn]
    have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..T, Real.exp (-t) *
        (2 * (q t - illustrativeOptQ q₀ t) ^ 2 + (u t - illustrativeOptU q₀ t) ^ 2) :=
      intervalIntegral.integral_nonneg hT fun t _ ↦ by positivity
    linarith
  rw [Filter.limsup_eq]
  set S : Set ℝ := {a | ∀ᶠ T in atTop,
    illustrativeObjective 1 2 1 1 q u T -
      illustrativeObjective 1 2 1 1 (illustrativeOptQ q₀) (illustrativeOptU q₀) T ≤ a}
  by_cases hbdd : BddBelow S
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    refine csInf_le hbdd ?_
    filter_upwards [hle, hbd_lim.eventually (gt_mem_nhds hε)] with T hT1 hT2
    linarith
  · exact (Real.sInf_of_not_bddBelow hbdd).le

/-- Exact infinite-horizon value `lim_{T → ∞} J_T(q*, u*) = q₀ - q₀²` of the transversal optimal
trajectory. -/
theorem tendsto_illustrativeObjective_opt (q₀ : ℝ) :
    Tendsto (illustrativeObjective 1 2 1 1 (illustrativeOptQ q₀) (illustrativeOptU q₀))
      atTop (𝓝 (q₀ - q₀ ^ 2)) := by
  have hexp_cont : Continuous (fun t : ℝ ↦ Real.exp (-t)) :=
    Real.continuous_exp.comp continuous_neg
  have heval (T : ℝ) :
      illustrativeObjective 1 2 1 1 (illustrativeOptQ q₀) (illustrativeOptU q₀) T =
        (q₀ - q₀ ^ 2) - q₀ * Real.exp (-2 * T) + q₀ ^ 2 * Real.exp (-3 * T) := by
    simp only [illustrativeObjective_apply, neg_one_mul]
    let F : ℝ → ℝ := fun t ↦ -q₀ * Real.exp (-2 * t) + q₀ ^ 2 * Real.exp (-3 * t)
    have hF : ∀ t ∈ uIcc 0 T, HasDerivAt F
        (Real.exp (-t) *
          illustrativePayoff 1 2 1 (illustrativeOptQ q₀ t) (illustrativeOptU q₀ t)) t := by
      intro t _
      refine ((hasDerivAt_const_mul_exp (-q₀) (-2) t).add
        (hasDerivAt_const_mul_exp (q₀ ^ 2) (-3) t)).congr_deriv ?_
      simp only [illustrativePayoff_apply, illustrativeOptQ_apply, illustrativeOptU_apply]
      have ha : Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) := by
        rw [← Real.exp_add]; congr 1; ring
      have hb : Real.exp (-3 * t) = Real.exp (-t) * (Real.exp (-t) * Real.exp (-t)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [ha, hb]; ring
    have hint := intervalIntegrable_exp_payoff
      (T := T) ((continuous_const (y := q₀)).mul hexp_cont).continuousOn
      ((continuous_const (y := -q₀)).mul hexp_cont).continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
    simp only [F, mul_zero, Real.exp_zero, mul_one]; ring
  rw [funext heval]
  have hexp2 : Tendsto (fun T : ℝ ↦ Real.exp (-2 * T)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have hexp3 : Tendsto (fun T : ℝ ↦ Real.exp (-3 * T)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  simpa using ((tendsto_const_nhds.sub (hexp2.const_mul q₀)).add (hexp3.const_mul (q₀ ^ 2)))

end Papers.arxiv_1306_2740
