module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Topology.Sets.Opens
public import Papers.arxiv_1304_5772.AlgebraicCurvesAndContact
public import Papers.arxiv_1304_5772.OneFormsAndFoliations
public import Papers.arxiv_1304_5772.PolarCurveAndTheorem2

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Singular Points of the Polar Curve and Theorem 7

Formalization of Section 3 of Fernando Etayo's *Singular 2-webs and Polar Curves*
(`arXiv:1304.5772v1`):

1. **Exact differential equations and integral curves**: the forward implication from `df = ω`,
   a counterexample (`section3_exact_iff_counterexample`) showing the `iff` converse stated in
   Section 3 bullet 3 fails for `ω = dy` and `f(x, y) = 2y`, and the sharp proportional/potential
   characterization (`section3_exact_integral_curve_repaired`).
2. **Theorem 7, Part 2 (`ord ≥ mult`, unconditionally true)**: for two smooth (in particular
   algebraic) exact `1`-forms `ω, η` nowhere zero on `U`, and regular integral curves `γ_ω, γ_η`
   through `p ∈ U`, `taylorOrderAt (ω₁ η₂ - ω₂ η₁) p ≤ curveContactOrder γ_ω γ_η t₀ s₀`, and
   hence `curveMultiplicity (P₁ * Q₂ - P₂ * Q₁) p ≤ curveContactOrder γ_ω γ_η t₀ s₀`
   (`theorem7_part2_taylorOrder_le_contactOrder`, `theorem7_part2_mult_le_contactOrder`).
3. **Theorem 7, Part 1 counterexample and jet-matching repairs**: the converse implication
   (`ord ≥ 2 → singular`) fails even for everywhere-nowhere-zero exact polynomial `1`-forms on
   `ℝ²`, witnessed by `ω = dy` and `η = d((y - x³)(1 + x + x²))`
   (`theorem7_part1_counterexample`, where `curveContactOrder = 2` yet `curveMultiplicity = 1`). We
   formalize both the repaired coordinate Equations (1)–(3) (`eq123_singular_of_two_jet_eq`) and
   the general `m`-jet statement (`theorem7_part1_jet_repair`,
   `theorem7_part1_algebraic_jet_repair`).

## Main declarations

* `Papers.arxiv_1304_5772.SingularTwoWeb.section3_exact_integral_curve_of_potential`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.section3_exact_iff_counterexample`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.section3_exact_integral_curve_repaired`.
* `Papers.arxiv_1304_5772.SingularTwoWeb.theorem7_part2_taylorOrder_le_contactOrder`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.theorem7_part2_mult_le_contactOrder`.
* `Papers.arxiv_1304_5772.SingularTwoWeb.ex7P₁`, `Papers.arxiv_1304_5772.SingularTwoWeb.ex7P₂`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.ex7Q₁`, `Papers.arxiv_1304_5772.SingularTwoWeb.ex7Q₂`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.ex7Polar`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.theorem7_part1_counterexample`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.theorem7_part1_counterexample_isSingularTwoWeb`.
* `Papers.arxiv_1304_5772.SingularTwoWeb.eq123_singular_of_two_jet_eq`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.theorem7_part1_jet_repair`,
  `Papers.arxiv_1304_5772.SingularTwoWeb.theorem7_part1_algebraic_jet_repair`.

## Source correspondence

* `main.tex` (Section 3): bullet 3 exact-equation integral curve
  statement, Theorem 7, and proof Equations (1)–(3).
-/

@[expose] public section

open Filter MvPolynomial Set TauCeti TopologicalSpace
open scoped ContDiff Topology

noncomputable section

namespace Papers.arxiv_1304_5772.SingularTwoWeb

/-! ### 1. Section 3 bullet 3: Exact differential equations and integral curves -/

section Bullet3

/-- Level sets of a local potential `f` satisfying `∂f/∂x = ω₁` and `∂f/∂y = ω₂` near
`p = γ t₀` yield local integral curves of `ω = ω₁ dx + ω₂ dy`. -/
theorem section3_exact_integral_curve_of_potential {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    {ω₁ ω₂ f : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {t₀ : ℝ}
    (hf : ContDiffOn ℝ ∞ f V) (hγ : ContDiffAt ℝ ∞ γ t₀)
    (hfx : ∀ p ∈ V, fderiv ℝ f p (1, 0) = ω₁ p)
    (hfy : ∀ p ∈ V, fderiv ℝ f p (0, 1) = ω₂ p)
    (hpV : γ t₀ ∈ V) (hzero : (fun t ↦ f (γ t)) =ᶠ[𝓝 t₀] 0) :
    ∀ᶠ t in 𝓝 t₀, ω₁ (γ t) * (deriv γ t).1 + ω₂ (γ t) * (deriv γ t).2 = 0 := by
  obtain ⟨W, hW, hγW⟩ := hγ.contDiffOn (m := 1) (by simp) (by simp)
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp hW
  have hγV : ∀ᶠ t in 𝓝 t₀, γ t ∈ V := hγ.continuousAt.preimage_mem_nhds (hV.mem_nhds hpV)
  have hderiv : ∀ᶠ t in 𝓝 t₀, deriv (fun u ↦ f (γ u)) t = 0 := by
    have hmem : ∀ᶠ t in 𝓝 t₀, (fun u ↦ f (γ u)) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := hzero.eventually_nhds
    filter_upwards [hmem] with t ht
    rw [ht.deriv_eq, deriv_const]
  filter_upwards [hγV, Metric.ball_mem_nhds t₀ hr, hderiv] with t htV htB ht0
  have hfdiff : DifferentiableAt ℝ f (γ t) :=
    (hf.contDiffAt (hV.mem_nhds htV)).differentiableAt (by simp)
  have hγdiff : DifferentiableAt ℝ γ t :=
    ((hγW.mono hrW).contDiffAt (Metric.isOpen_ball.mem_nhds htB)).differentiableAt one_ne_zero
  have hcomp : HasDerivAt (fun u ↦ f (γ u)) (fderiv ℝ f (γ t) (deriv γ t)) t :=
    hfdiff.hasFDerivAt.comp_hasDerivAt t hγdiff.hasDerivAt
  have h0 : fderiv ℝ f (γ t) (deriv γ t) = 0 := hcomp.deriv.symm.trans ht0
  have hsplit : deriv γ t = (deriv γ t).1 • (1, 0) + (deriv γ t).2 • (0, 1) := by
    ext <;> simp
  conv_lhs at h0 => rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    hfx _ htV, hfy _ htV]
  linarith

/-- **Counterexample to unscaled gradient equality on integral curves**: on `ℝ × ℝ`, the `1`-form
`ω = dy` is polynomial, nowhere zero, and exact (`IsExactDiffEqOn`), and the polynomial
`f(x, y) = 2y` has regular level curves `γ c t = (t, c / 2)` (in particular `{f = 0}` is an
integral curve of `ω`), yet `∂f/∂y = 2 ≠ 1 = ω₂` everywhere. -/
theorem section3_exact_iff_counterexample :
    let ω₁ : ℝ × ℝ → ℝ := fun _ ↦ 0
    let ω₂ : ℝ × ℝ → ℝ := fun _ ↦ 1
    let f : MvPolynomial (Fin 2) ℝ := C 2 * X 1
    IsExactDiffEqOn ω₁ ω₂ ⊤ ∧
    (∀ p : ℝ × ℝ, ω₁ p ≠ 0 ∨ ω₂ p ≠ 0) ∧
    (∀ p : ℝ × ℝ, fderiv ℝ (evalPlane f) p ≠ 0) ∧
    (∀ c t : ℝ,
      let γ : ℝ → ℝ × ℝ := fun u ↦ (u, c / 2)
      evalPlane f (γ t) = c ∧ deriv γ t ≠ 0 ∧
        ω₁ (γ t) * (deriv γ t).1 + ω₂ (γ t) * (deriv γ t).2 = 0) ∧
    (∀ p : ℝ × ℝ, fderiv ℝ (evalPlane f) p (0, 1) ≠ ω₂ p) := by
  intro ω₁ ω₂ f
  refine ⟨fun p _ ↦ by simp [ω₁, ω₂], fun _ ↦ Or.inr one_ne_zero, fun p h0 ↦ ?_,
    fun c t ↦ ?_, fun p ↦ ?_⟩
  · have h2 := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L (0, 1)) h0
    simp only [f, fderiv_evalPlane_snd, pderiv_C_mul, pderiv_X_self, mul_one, evalPlane_C,
      zero_apply] at h2
    norm_num at h2
  · intro γ
    have hd : HasDerivAt γ (1, 0) t := (hasDerivAt_id t).prodMk (hasDerivAt_const t (c / 2))
    refine ⟨?_, ?_, ?_⟩
    · simp [f, γ]
      ring
    · rw [hd.deriv]
      simp
    · rw [hd.deriv]
      simp [ω₁, ω₂]
  · simp only [f, fderiv_evalPlane_snd, pderiv_C_mul, pderiv_X_self, mul_one, evalPlane_C, ω₂]
    norm_num

/-- **Gradient-proportionality and local-potential characterization for exact `1`-forms**: (1) along
any regular integral curve `{f = 0}` (`∇f(p) ≠ 0`, parametrized locally by `γ` with `γ'(t₀) ≠ 0`
and `ω(γ'(t₀)) = 0`), `∇f(p)` is a nonzero scalar multiple of `(ω₁ p, ω₂ p)`; (2) for any smooth
exact `1`-form on `U`, local potentials `G` with `∂G/∂x = ω₁, ∂G/∂y = ω₂` exist near every point
and characterize local integral curves via `G ∘ γ` being locally constant. -/
theorem section3_exact_integral_curve_repaired {U : Opens (ℝ × ℝ)} {ω₁ ω₂ : ℝ × ℝ → ℝ}
    (h₁ : ContDiffOn ℝ ∞ ω₁ U) (h₂ : ContDiffOn ℝ ∞ ω₂ U)
    (hne : ∀ p ∈ U, ω₁ p ≠ 0 ∨ ω₂ p ≠ 0) (hexact : IsExactDiffEqOn ω₁ ω₂ U) :
    (∀ {f : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {t₀ : ℝ},
      γ t₀ ∈ U → DifferentiableAt ℝ f (γ t₀) → fderiv ℝ f (γ t₀) ≠ 0 →
      DifferentiableAt ℝ γ t₀ → deriv γ t₀ ≠ 0 →
      (fun t ↦ f (γ t)) =ᶠ[𝓝 t₀] 0 →
      ω₁ (γ t₀) * (deriv γ t₀).1 + ω₂ (γ t₀) * (deriv γ t₀).2 = 0 →
      ∃ c : ℝ, c ≠ 0 ∧
        fderiv ℝ f (γ t₀) (1, 0) = c * ω₁ (γ t₀) ∧
        fderiv ℝ f (γ t₀) (0, 1) = c * ω₂ (γ t₀)) ∧
    (∀ p₀ ∈ U, ∃ V : Set (ℝ × ℝ), IsOpen V ∧ V ⊆ U ∧ p₀ ∈ V ∧
      ∃ G : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ G V ∧
        (∀ p ∈ V, fderiv ℝ G p (1, 0) = ω₁ p) ∧
        (∀ p ∈ V, fderiv ℝ G p (0, 1) = ω₂ p) ∧
        ∀ {γ : ℝ → ℝ × ℝ} {t₀ : ℝ}, ContDiffAt ℝ ∞ γ t₀ → γ t₀ ∈ V →
          ((∀ᶠ t in 𝓝 t₀, ω₁ (γ t) * (deriv γ t).1 + ω₂ (γ t) * (deriv γ t).2 = 0) ↔
            (fun t ↦ G (γ t)) =ᶠ[𝓝 t₀] fun _ ↦ G (γ t₀))) := by
  refine ⟨?_, fun p₀ hp₀ ↦ ?_⟩
  · intro f γ t₀ hpU hfdiff hfne hγdiff hγne hfzero hω
    let p := γ t₀
    let v := deriv γ t₀
    have hcomp : HasDerivAt (fun t ↦ f (γ t)) (fderiv ℝ f p v) t₀ :=
      hfdiff.hasFDerivAt.comp_hasDerivAt t₀ hγdiff.hasDerivAt
    have hfv : fderiv ℝ f p v = 0 := by
      have hd0 : deriv (fun t ↦ f (γ t)) t₀ = 0 := by
        rw [hfzero.deriv_eq, Pi.zero_def, deriv_const]
      exact hcomp.deriv.symm.trans hd0
    have hsplit : ∀ w : ℝ × ℝ,
        fderiv ℝ f p w = fderiv ℝ f p (1, 0) * w.1 + fderiv ℝ f p (0, 1) * w.2 := fun w ↦ by
      have hw : w = w.1 • (1, 0) + w.2 • (0, 1) := by ext <;> simp
      conv_lhs => rw [hw, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    have hfv' : fderiv ℝ f p (1, 0) * v.1 + fderiv ℝ f p (0, 1) * v.2 = 0 := by
      simpa [hsplit v] using hfv
    rcases hne p hpU with hω1 | hω2
    · refine ⟨fderiv ℝ f p (1, 0) / ω₁ p, ?_, ?_, ?_⟩
      · intro hc0
        have hf1 : fderiv ℝ f p (1, 0) = 0 := (div_eq_zero_iff.mp hc0).resolve_right hω1
        rw [hf1, zero_mul, zero_add] at hfv'
        have hv2 : v.2 ≠ 0 := fun hv20 ↦ by
          rw [hv20, mul_zero, add_zero] at hω
          exact hγne (Prod.ext ((mul_eq_zero.mp hω).resolve_left hω1) hv20)
        have hf2 : fderiv ℝ f p (0, 1) = 0 := (mul_eq_zero.mp hfv').resolve_right hv2
        apply hfne
        apply ContinuousLinearMap.ext
        intro w
        rw [hsplit w, hf1, hf2, zero_apply]
        ring
      · exact (div_mul_cancel₀ _ hω1).symm
      · have hmul : (fderiv ℝ f p (0, 1) * ω₁ p - fderiv ℝ f p (1, 0) * ω₂ p) * v.2 = 0 := by
          linear_combination ω₁ p * hfv' - fderiv ℝ f p (1, 0) * hω
        by_cases hv2 : v.2 = 0
        · rw [hv2, mul_zero, add_zero] at hfv' hω
          have hv1 : v.1 ≠ 0 := fun hv10 ↦ hγne (Prod.ext hv10 hv2)
          have hω1' : ω₁ p = 0 := (mul_eq_zero.mp hω).resolve_right hv1
          exact absurd hω1' hω1
        · have hdet0 : fderiv ℝ f p (0, 1) * ω₁ p - fderiv ℝ f p (1, 0) * ω₂ p = 0 :=
            (mul_eq_zero.mp hmul).resolve_right hv2
          field_simp [hω1]
          linarith
    · refine ⟨fderiv ℝ f p (0, 1) / ω₂ p, ?_, ?_, ?_⟩
      · intro hc0
        have hf2 : fderiv ℝ f p (0, 1) = 0 := (div_eq_zero_iff.mp hc0).resolve_right hω2
        rw [hf2, zero_mul, add_zero] at hfv'
        have hv1 : v.1 ≠ 0 := fun hv10 ↦ by
          rw [hv10, mul_zero, zero_add] at hω
          exact hγne (Prod.ext hv10 ((mul_eq_zero.mp hω).resolve_left hω2))
        have hf1 : fderiv ℝ f p (1, 0) = 0 := (mul_eq_zero.mp hfv').resolve_right hv1
        apply hfne
        apply ContinuousLinearMap.ext
        intro w
        rw [hsplit w, hf1, hf2, zero_apply]
        ring
      · have hmul : (fderiv ℝ f p (1, 0) * ω₂ p - fderiv ℝ f p (0, 1) * ω₁ p) * v.1 = 0 := by
          linear_combination ω₂ p * hfv' - fderiv ℝ f p (0, 1) * hω
        by_cases hv1 : v.1 = 0
        · rw [hv1, mul_zero, zero_add] at hω
          exact absurd ((mul_eq_zero.mp hω).resolve_left hω2)
            (fun hv20 ↦ hγne (Prod.ext hv1 hv20))
        · have hdet0 : fderiv ℝ f p (1, 0) * ω₂ p - fderiv ℝ f p (0, 1) * ω₁ p = 0 :=
            (mul_eq_zero.mp hmul).resolve_right hv1
          field_simp [hω2]
          linarith
      · exact (div_mul_cancel₀ _ hω2).symm
  · obtain ⟨V, hVopen, hVU, hp₀V, G, hGsmooth, hGx, hGy⟩ :=
      exists_local_primitive_of_isExactDiffEqOn h₁ h₂ hexact hp₀
    refine ⟨V, hVopen, hVU, hp₀V, G, hGsmooth, hGx, hGy, fun {γ t₀} hγ ht₀V ↦ ?_⟩
    obtain ⟨W, hW, hγW⟩ := hγ.contDiffOn (m := 1) (by simp) (by simp)
    obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp hW
    obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp
      (hγ.continuousAt.preimage_mem_nhds (hVopen.mem_nhds ht₀V))
    let ρ := min r δ
    have hρ : 0 < ρ := lt_min hr hδpos
    have hGderiv : ∀ t ∈ Metric.ball t₀ ρ,
        deriv (fun u ↦ G (γ u)) t = ω₁ (γ t) * (deriv γ t).1 + ω₂ (γ t) * (deriv γ t).2 := by
      intro t htB
      have htV : γ t ∈ V := hδ (lt_of_lt_of_le (Metric.mem_ball.mp htB) (min_le_right r δ))
      have hGd : DifferentiableAt ℝ G (γ t) :=
        (hGsmooth.contDiffAt (hVopen.mem_nhds htV)).differentiableAt (by simp)
      have hγd : DifferentiableAt ℝ γ t :=
        ((hγW.mono hrW).contDiffAt
          (Metric.isOpen_ball.mem_nhds (lt_of_lt_of_le (Metric.mem_ball.mp htB)
            (min_le_left r δ)))).differentiableAt one_ne_zero
      have hcomp : HasDerivAt (fun u ↦ G (γ u)) (fderiv ℝ G (γ t) (deriv γ t)) t :=
        hGd.hasFDerivAt.comp_hasDerivAt t hγd.hasDerivAt
      have hsplit : deriv γ t = (deriv γ t).1 • (1, 0) + (deriv γ t).2 • (0, 1) := by
        ext <;> simp
      rw [hcomp.deriv]
      conv_lhs => rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        hGx _ htV, hGy _ htV]
      ring
    constructor
    · intro hω
      obtain ⟨r', hr', hr'ω⟩ := Metric.eventually_nhds_iff.mp hω
      let ρ' := min ρ r'
      have hρ' : 0 < ρ' := lt_min hρ hr'
      have hdiffOn : DifferentiableOn ℝ (fun u ↦ G (γ u)) (Metric.ball t₀ ρ') := by
        intro t ht
        have htB : t ∈ Metric.ball t₀ ρ := lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_left ρ r')
        have htV : γ t ∈ V := hδ (lt_of_lt_of_le (Metric.mem_ball.mp htB) (min_le_right r δ))
        have hGd : DifferentiableAt ℝ G (γ t) :=
          (hGsmooth.contDiffAt (hVopen.mem_nhds htV)).differentiableAt (by simp)
        have hγd : DifferentiableAt ℝ γ t :=
          ((hγW.mono hrW).contDiffAt
            (Metric.isOpen_ball.mem_nhds (lt_of_lt_of_le (Metric.mem_ball.mp htB)
              (min_le_left r δ)))).differentiableAt one_ne_zero
        exact (hGd.comp t hγd).differentiableWithinAt
      have hzero : (Metric.ball t₀ ρ').EqOn (deriv (fun u ↦ G (γ u))) 0 := by
        intro t ht
        have htB : t ∈ Metric.ball t₀ ρ := lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_left ρ r')
        have htr' : dist t t₀ < r' := lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_right ρ r')
        rw [Pi.zero_apply, hGderiv t htB]
        exact hr'ω htr'
      filter_upwards [Metric.ball_mem_nhds t₀ hρ'] with t ht
      exact Metric.isOpen_ball.is_const_of_deriv_eq_zero
        (convex_ball t₀ ρ').isPreconnected hdiffOn hzero ht (Metric.mem_ball_self hρ')
    · intro hconst
      have hmem : ∀ᶠ t in 𝓝 t₀, (fun u ↦ G (γ u)) =ᶠ[𝓝 t] fun _ ↦ G (γ t₀) :=
        hconst.eventually_nhds
      filter_upwards [Metric.ball_mem_nhds t₀ hρ, hmem] with t htB htconst
      rw [← hGderiv t htB, htconst.deriv_eq, deriv_const]

end Bullet3

/-! ### 2. Theorem 7, Part 2: `ord_{γ_ω γ_η}(p) ≥ mult_C(p)` -/

section Theorem7Part2

private theorem eventuallyEq_const_of_potential_integralCurve {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    {η₁ η₂ G : ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ} {s₀ : ℝ}
    (hGsmooth : ContDiffOn ℝ ∞ G V)
    (hGx : ∀ z ∈ V, fderiv ℝ G z (1, 0) = η₁ z)
    (hGy : ∀ z ∈ V, fderiv ℝ G z (0, 1) = η₂ z)
    (hγ : ContDiffAt ℝ ∞ γ s₀) (hs₀V : γ s₀ ∈ V)
    (hint : ∀ᶠ s in 𝓝 s₀, η₁ (γ s) * (deriv γ s).1 + η₂ (γ s) * (deriv γ s).2 = 0) :
    (fun s ↦ G (γ s)) =ᶠ[𝓝 s₀] fun _ ↦ G (γ s₀) := by
  obtain ⟨W, hW, hγW⟩ := hγ.contDiffOn (m := 1) (by simp) (by simp)
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp hW
  obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.mp
    (hγ.continuousAt.preimage_mem_nhds (hV.mem_nhds hs₀V))
  obtain ⟨r', hr', hr'η⟩ := Metric.eventually_nhds_iff.mp hint
  let ρ := min r (min δ r')
  have hρ : 0 < ρ := lt_min hr (lt_min hδpos hr')
  have hdiffOn : DifferentiableOn ℝ (fun s ↦ G (γ s)) (Metric.ball s₀ ρ) := by
    intro s hs
    have hsV : γ s ∈ V :=
      hδ (lt_of_lt_of_le (Metric.mem_ball.mp hs) ((min_le_right _ _).trans (min_le_left _ _)))
    have hGd_s : DifferentiableAt ℝ G (γ s) :=
      (hGsmooth.contDiffAt (hV.mem_nhds hsV)).differentiableAt (by simp)
    have hγd_s : DifferentiableAt ℝ γ s :=
      ((hγW.mono hrW).contDiffAt (Metric.isOpen_ball.mem_nhds
        (lt_of_lt_of_le (Metric.mem_ball.mp hs) (min_le_left _ _)))).differentiableAt
        one_ne_zero
    exact (hGd_s.comp s hγd_s).differentiableWithinAt
  have hzero : (Metric.ball s₀ ρ).EqOn (deriv (fun s ↦ G (γ s))) 0 := by
    intro s hs
    have hsV : γ s ∈ V :=
      hδ (lt_of_lt_of_le (Metric.mem_ball.mp hs) ((min_le_right _ _).trans (min_le_left _ _)))
    have hsr' : dist s s₀ < r' :=
      lt_of_lt_of_le (Metric.mem_ball.mp hs) ((min_le_right _ _).trans (min_le_right _ _))
    have hGd_s : DifferentiableAt ℝ G (γ s) :=
      (hGsmooth.contDiffAt (hV.mem_nhds hsV)).differentiableAt (by simp)
    have hγd_s : DifferentiableAt ℝ γ s :=
      ((hγW.mono hrW).contDiffAt (Metric.isOpen_ball.mem_nhds
        (lt_of_lt_of_le (Metric.mem_ball.mp hs) (min_le_left _ _)))).differentiableAt
        one_ne_zero
    have hcomp : HasDerivAt (fun u ↦ G (γ u)) (fderiv ℝ G (γ s) (deriv γ s)) s :=
      hGd_s.hasFDerivAt.comp_hasDerivAt s hγd_s.hasDerivAt
    have hsplit : deriv γ s = (deriv γ s).1 • (1, 0) + (deriv γ s).2 • (0, 1) := by
      ext <;> simp
    rw [Pi.zero_apply, hcomp.deriv]
    conv_lhs => rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      hGx _ hsV, hGy _ hsV]
    have he := hr'η hsr'
    linarith
  filter_upwards [Metric.ball_mem_nhds s₀ hρ] with s hs
  exact Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball s₀ ρ).isPreconnected hdiffOn hzero hs (Metric.mem_ball_self hρ)

private theorem deriv_potential_sub_eventuallyEq_mul {U : Opens (ℝ × ℝ)} {V : Set (ℝ × ℝ)}
    (hV : IsOpen V) {ω₁ ω₂ η₁ η₂ G : ℝ × ℝ → ℝ}
    (hω₁ : ContDiffOn ℝ ∞ ω₁ U) (hω₂ : ContDiffOn ℝ ∞ ω₂ U)
    (hωne : ∀ p ∈ U, ω₁ p ≠ 0 ∨ ω₂ p ≠ 0) (hGsmooth : ContDiffOn ℝ ∞ G V)
    (hGx : ∀ z ∈ V, fderiv ℝ G z (1, 0) = η₁ z) (hGy : ∀ z ∈ V, fderiv ℝ G z (0, 1) = η₂ z)
    {γ_ω : ℝ → ℝ × ℝ} {t₀ : ℝ} (hγω : ContDiffAt ℝ ∞ γ_ω t₀)
    (hpU : γ_ω t₀ ∈ U) (hpV : γ_ω t₀ ∈ V)
    (hint_ω : ∀ᶠ t in 𝓝 t₀, ω₁ (γ_ω t) * (deriv γ_ω t).1 + ω₂ (γ_ω t) * (deriv γ_ω t).2 = 0)
    (c : ℝ) :
    ∃ coeff : ℝ → ℝ, ContDiffAt ℝ ∞ coeff t₀ ∧
      deriv (fun t ↦ G (γ_ω t) - c) =ᶠ[𝓝 t₀]
        fun t ↦ coeff t * (ω₁ (γ_ω t) * η₂ (γ_ω t) - ω₂ (γ_ω t) * η₁ (γ_ω t)) := by
  let p := γ_ω t₀
  let f : ℝ × ℝ → ℝ := fun z ↦ ω₁ z * η₂ z - ω₂ z * η₁ z
  have hω_at1 : ContDiffAt ℝ ∞ ω₁ p := hω₁.contDiffAt (U.isOpen.mem_nhds hpU)
  have hω_at2 : ContDiffAt ℝ ∞ ω₂ p := hω₂.contDiffAt (U.isOpen.mem_nhds hpU)
  have hderiv_γω : ContDiffAt ℝ ∞ (deriv γ_ω) t₀ := by
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ γ_ω) t₀ := hγω.fderiv_right (by simp)
    change ContDiffAt ℝ ∞ (fun t ↦ fderiv ℝ γ_ω t 1) t₀
    exact hfd.clm_apply contDiffAt_const
  obtain ⟨W, hW, hγW⟩ := hγω.contDiffOn (m := 1) (by simp) (by simp)
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp hW
  have hγV : ∀ᶠ t in 𝓝 t₀, γ_ω t ∈ V :=
    hγω.continuousAt.preimage_mem_nhds (hV.mem_nhds hpV)
  have hderiv_sub : ∀ᶠ t in 𝓝 t₀,
      deriv (fun u ↦ G (γ_ω u) - c) t =
        η₁ (γ_ω t) * (deriv γ_ω t).1 + η₂ (γ_ω t) * (deriv γ_ω t).2 := by
    filter_upwards [hγV, Metric.ball_mem_nhds t₀ hr] with t htV htB
    have hGd_t : DifferentiableAt ℝ G (γ_ω t) :=
      (hGsmooth.contDiffAt (hV.mem_nhds htV)).differentiableAt (by simp)
    have hγd_t : DifferentiableAt ℝ γ_ω t :=
      ((hγW.mono hrW).contDiffAt (Metric.isOpen_ball.mem_nhds htB)).differentiableAt one_ne_zero
    have hcomp : HasDerivAt (fun u ↦ G (γ_ω u) - c) (fderiv ℝ G (γ_ω t) (deriv γ_ω t)) t :=
      (hGd_t.hasFDerivAt.comp_hasDerivAt t hγd_t.hasDerivAt).sub_const c
    have hsplit : deriv γ_ω t = (deriv γ_ω t).1 • (1, 0) + (deriv γ_ω t).2 • (0, 1) := by
      ext <;> simp
    rw [hcomp.deriv]
    conv_lhs => rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      hGx _ htV, hGy _ htV]
    ring
  rcases hωne p hpU with hω1 | hω2
  · let coeff : ℝ → ℝ := fun t ↦ (deriv γ_ω t).2 / ω₁ (γ_ω t)
    have hcoeff_s : ContDiffAt ℝ ∞ coeff t₀ :=
      (ContDiffAt.snd hderiv_γω).div (hω_at1.comp t₀ hγω) hω1
    have hω1_ev : ∀ᶠ t in 𝓝 t₀, ω₁ (γ_ω t) ≠ 0 :=
      (hω_at1.comp t₀ hγω).continuousAt.eventually_ne hω1
    refine ⟨coeff, hcoeff_s, ?_⟩
    filter_upwards [hderiv_sub, hint_ω, hω1_ev] with t htD htω ht1
    rw [htD]
    have hmul : ω₁ (γ_ω t) * (η₁ (γ_ω t) * (deriv γ_ω t).1 + η₂ (γ_ω t) * (deriv γ_ω t).2) =
        (deriv γ_ω t).2 * f (γ_ω t) := by
      dsimp [f]
      linear_combination η₁ (γ_ω t) * htω
    dsimp [coeff, f]
    field_simp [ht1]
    linarith
  · let coeff : ℝ → ℝ := fun t ↦ -(deriv γ_ω t).1 / ω₂ (γ_ω t)
    have hcoeff_s : ContDiffAt ℝ ∞ coeff t₀ :=
      (ContDiffAt.fst hderiv_γω).neg.div (hω_at2.comp t₀ hγω) hω2
    have hω2_ev : ∀ᶠ t in 𝓝 t₀, ω₂ (γ_ω t) ≠ 0 :=
      (hω_at2.comp t₀ hγω).continuousAt.eventually_ne hω2
    refine ⟨coeff, hcoeff_s, ?_⟩
    filter_upwards [hderiv_sub, hint_ω, hω2_ev] with t htD htω ht2
    rw [htD]
    have hmul : ω₂ (γ_ω t) * (η₁ (γ_ω t) * (deriv γ_ω t).1 + η₂ (γ_ω t) * (deriv γ_ω t).2) =
        -(deriv γ_ω t).1 * f (γ_ω t) := by
      dsimp [f]
      linear_combination η₂ (γ_ω t) * htω
    dsimp [coeff, f]
    field_simp [ht2]
    linarith

/-- **Polar Taylor-order lower bound on contact order**: for two smooth `1`-forms `ω` and `η`
nowhere zero on `U` with `η` exact, and regular smooth integral curves `γ_ω` and `γ_η` meeting at
`p ∈ U`, `taylorOrderAt (ω₁ η₂ - ω₂ η₁) p ≤ curveContactOrder γ_ω γ_η t₀ s₀`. -/
theorem theorem7_part2_taylorOrder_le_contactOrder {U : Opens (ℝ × ℝ)}
    {ω₁ ω₂ η₁ η₂ : ℝ × ℝ → ℝ}
    (hω₁ : ContDiffOn ℝ ∞ ω₁ U) (hω₂ : ContDiffOn ℝ ∞ ω₂ U)
    (hωne : ∀ p ∈ U, ω₁ p ≠ 0 ∨ ω₂ p ≠ 0)
    (hη₁ : ContDiffOn ℝ ∞ η₁ U) (hη₂ : ContDiffOn ℝ ∞ η₂ U)
    (hηne : ∀ p ∈ U, η₁ p ≠ 0 ∨ η₂ p ≠ 0)
    (hηex : IsExactDiffEqOn η₁ η₂ U)
    {γ_ω γ_η : ℝ → ℝ × ℝ} {t₀ s₀ : ℝ}
    (hγω : ContDiffAt ℝ ∞ γ_ω t₀) (hγη : ContDiffAt ℝ ∞ γ_η s₀)
    (hγωd : deriv γ_ω t₀ ≠ 0) (hγηd : deriv γ_η s₀ ≠ 0)
    (hpU : γ_ω t₀ ∈ U) (hp : γ_ω t₀ = γ_η s₀)
    (hint_ω : ∀ᶠ t in 𝓝 t₀, ω₁ (γ_ω t) * (deriv γ_ω t).1 + ω₂ (γ_ω t) * (deriv γ_ω t).2 = 0)
    (hint_η : ∀ᶠ s in 𝓝 s₀, η₁ (γ_η s) * (deriv γ_η s).1 + η₂ (γ_η s) * (deriv γ_η s).2 = 0) :
    taylorOrderAt (fun z ↦ ω₁ z * η₂ z - ω₂ z * η₁ z) (γ_ω t₀) ≤
      curveContactOrder γ_ω γ_η t₀ s₀ := by
  let f : ℝ × ℝ → ℝ := fun z ↦ ω₁ z * η₂ z - ω₂ z * η₁ z
  let p := γ_ω t₀
  by_cases hfp : f p = 0
  · obtain ⟨V, hVopen, _hVU, hpV, G, hGsmooth, hGx, hGy⟩ :=
      exists_local_primitive_of_isExactDiffEqOn hη₁ hη₂ hηex hpU
    let c := G p
    have hG_at : ContDiffAt ℝ ∞ G p := hGsmooth.contDiffAt (hVopen.mem_nhds hpV)
    have hGd : fderiv ℝ G p ≠ 0 := by
      intro h0
      have h1 : η₁ p = 0 := (hGx p hpV).symm.trans (by simp [h0])
      have h2 : η₂ p = 0 := (hGy p hpV).symm.trans (by simp [h0])
      rcases hηne p hpU with h | h <;> simp_all
    have hlevel : (fun s ↦ G (γ_η s)) =ᶠ[𝓝 s₀] fun _ ↦ c := by
      simpa [c, p, hp] using eventuallyEq_const_of_potential_integralCurve hVopen hGsmooth hGx hGy
        hγη (hp ▸ hpV) hint_η
    have hf_at : ContDiffAt ℝ ∞ f p :=
      ((hω₁.contDiffAt (U.isOpen.mem_nhds hpU)).mul
        (hη₂.contDiffAt (U.isOpen.mem_nhds hpU))).sub
        ((hω₂.contDiffAt (U.isOpen.mem_nhds hpU)).mul
          (hη₁.contDiffAt (U.isOpen.mem_nhds hpU)))
    obtain ⟨coeff, hcoeff_s, hderiv_eq⟩ :=
      deriv_potential_sub_eventuallyEq_mul hVopen hω₁ hω₂ hωne hGsmooth hGx hGy hγω hpU hpV
        hint_ω c
    refine le_curveContactOrder_of_levelCurve_vanishing hG_at hγω hγη hp hγωd hγηd hGd hlevel
      fun j hj ↦ ?_
    cases j with
    | zero =>
      simp only [iteratedDeriv_zero]
      exact sub_self _
    | succ r =>
      have hr_lt : (r : ℕ∞) < taylorOrderAt f (γ_ω t₀) :=
        lt_of_lt_of_le (by norm_cast; omega) hj
      rw [iteratedDeriv_succ', hderiv_eq.iteratedDeriv_eq r]
      have hmul := iteratedDeriv_fun_mul (hcoeff_s.of_le (by simp : (r : ℕ∞ω) ≤ ∞))
        ((hf_at.comp t₀ hγω).of_le (by simp : (r : ℕ∞ω) ≤ ∞))
      change iteratedDeriv r (fun t ↦ coeff t * (f ∘ γ_ω) t) t₀ = 0
      rw [hmul]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub_lt : ((r - i : ℕ) : ℕ∞) < taylorOrderAt f (γ_ω t₀) :=
        lt_of_le_of_lt (by norm_cast; omega) hr_lt
      have hcomp0 := iteratedDeriv_comp_eq_zero_of_lt_taylorOrderAt le_rfl hsub_lt
        (hf_at.of_le (by simp)) (hγω.of_le (by simp))
      change (r.choose i : ℝ) * iteratedDeriv i coeff t₀ * iteratedDeriv (r - i) (f ∘ γ_ω) t₀ = 0
      rw [hcomp0, mul_zero]
  · have h0 : taylorOrderAt f p = 0 := by
      refine le_antisymm ?_ zero_le
      refine iInf₂_le 0 ?_
      intro h0
      apply hfp
      simpa [iteratedFDeriv_zero_apply] using congrArg (fun M ↦ M ![]) h0
    change taylorOrderAt f p ≤ curveContactOrder γ_ω γ_η t₀ s₀
    rw [h0]
    exact zero_le

/-- **Polar multiplicity lower bound on contact order**: for two polynomial `1`-forms `ω` and `η`
nowhere zero on `U` with `η` exact, and regular smooth integral curves `γ_ω, γ_η` through `p ∈ U`,
`mult_C(p) ≤ ord_{γ_ω γ_η}(p)` (without requiring exactness of `ω` or contact order `≥ 2`). -/
theorem theorem7_part2_mult_le_contactOrder {U : Opens (ℝ × ℝ)}
    (P₁ P₂ Q₁ Q₂ : MvPolynomial (Fin 2) ℝ)
    (hωne : ∀ p ∈ U, evalPlane P₁ p ≠ 0 ∨ evalPlane P₂ p ≠ 0)
    (hηne : ∀ p ∈ U, evalPlane Q₁ p ≠ 0 ∨ evalPlane Q₂ p ≠ 0)
    (hηex : IsExactDiffEqOn (evalPlane Q₁) (evalPlane Q₂) U)
    {γ_ω γ_η : ℝ → ℝ × ℝ} {t₀ s₀ : ℝ}
    (hγω : ContDiffAt ℝ ∞ γ_ω t₀) (hγη : ContDiffAt ℝ ∞ γ_η s₀)
    (hγωd : deriv γ_ω t₀ ≠ 0) (hγηd : deriv γ_η s₀ ≠ 0)
    (hpU : γ_ω t₀ ∈ U) (hp : γ_ω t₀ = γ_η s₀)
    (hint_ω : ∀ᶠ t in 𝓝 t₀,
      evalPlane P₁ (γ_ω t) * (deriv γ_ω t).1 + evalPlane P₂ (γ_ω t) * (deriv γ_ω t).2 = 0)
    (hint_η : ∀ᶠ s in 𝓝 s₀,
      evalPlane Q₁ (γ_η s) * (deriv γ_η s).1 + evalPlane Q₂ (γ_η s) * (deriv γ_η s).2 = 0) :
    curveMultiplicity (P₁ * Q₂ - P₂ * Q₁) (γ_ω t₀) ≤ curveContactOrder γ_ω γ_η t₀ s₀ := by
  have heq : (fun z ↦ evalPlane P₁ z * evalPlane Q₂ z - evalPlane P₂ z * evalPlane Q₁ z) =
      evalPlane (P₁ * Q₂ - P₂ * Q₁) := by
    funext z
    simp
  have hle := theorem7_part2_taylorOrder_le_contactOrder
    (contDiff_evalPlane P₁).contDiffOn (contDiff_evalPlane P₂).contDiffOn hωne
    (contDiff_evalPlane Q₁).contDiffOn (contDiff_evalPlane Q₂).contDiffOn hηne
    hηex hγω hγη hγωd hγηd hpU hp hint_ω hint_η
  rw [heq, taylorOrderAt_evalPlane_eq_curveMultiplicity] at hle
  exact hle

end Theorem7Part2

/-! ### 3. Theorem 7, Part 1: Counterexample and jet-matching repairs -/

section Theorem7Part1

/-- First coefficient of `ω = dy`. -/
def ex7P₁ : MvPolynomial (Fin 2) ℝ := 0

/-- Second coefficient of `ω = dy`. -/
def ex7P₂ : MvPolynomial (Fin 2) ℝ := 1

/-- Potential `(y - x³)(1 + x + x²)` for the counterexample `1`-form `η = dG_η`. -/
def ex7Pot : MvPolynomial (Fin 2) ℝ := (X 1 - X 0 ^ 3) * (1 + X 0 + X 0 ^ 2)

/-- First coefficient of `η = d((y - x³)(1 + x + x²))`. -/
def ex7Q₁ : MvPolynomial (Fin 2) ℝ := pderiv 0 ex7Pot

/-- Second coefficient of `η = d((y - x³)(1 + x + x²))`. -/
def ex7Q₂ : MvPolynomial (Fin 2) ℝ := pderiv 1 ex7Pot

/-- Polar polynomial `P₁ Q₂ - P₂ Q₁` of `ω = dy` and `η = d((y - x³)(1 + x + x²))`. -/
def ex7Polar : MvPolynomial (Fin 2) ℝ := ex7P₁ * ex7Q₂ - ex7P₂ * ex7Q₁

/-- Integral curve `γ_ω(t) = (t, 0)` of `ω = dy` through `(0, 0)`. -/
def ex7CurveOmega (t : ℝ) : ℝ × ℝ := (t, 0)

/-- Integral curve `γ_η(t) = (t, t³)` of `η = d((y - x³)(1 + x + x²))` through `(0, 0)`. -/
def ex7CurveEta (t : ℝ) : ℝ × ℝ := (t, t ^ 3)

private theorem ex7Q₂_eq : ex7Q₂ = 1 + X 0 + X 0 ^ 2 := by
  simp [ex7Q₂, ex7Pot]

private theorem ex7Polar_eq : ex7Polar = -ex7Q₁ := by
  simp [ex7Polar, ex7P₁, ex7P₂]

/-- **Counterexample to contact-order `≥ 2` implying polar singularity**: `ω = dy` and
`η = d((y - x³)(1 + x + x²))` are exact algebraic `1`-forms nowhere zero on all of `ℝ²`, with
regular integral curves `γ_ω(t) = (t, 0)` and `γ_η(t) = (t, t³)` having contact order `2` at
`(0, 0)`, yet `curveMultiplicity ex7Polar (0, 0) = 1` (so `(0, 0)` is a regular point of the polar
curve). -/
theorem theorem7_part1_counterexample :
    IsExactDiffEqOn (evalPlane ex7P₁) (evalPlane ex7P₂) ⊤ ∧
    IsExactDiffEqOn (evalPlane ex7Q₁) (evalPlane ex7Q₂) ⊤ ∧
    (∀ p : ℝ × ℝ, evalPlane ex7P₁ p ≠ 0 ∨ evalPlane ex7P₂ p ≠ 0) ∧
    (∀ p : ℝ × ℝ, evalPlane ex7Q₁ p ≠ 0 ∨ evalPlane ex7Q₂ p ≠ 0) ∧
    ex7CurveOmega 0 = (0, 0) ∧ ex7CurveEta 0 = (0, 0) ∧
    deriv ex7CurveOmega 0 ≠ 0 ∧ deriv ex7CurveEta 0 ≠ 0 ∧
    (∀ t : ℝ, evalPlane ex7P₁ (ex7CurveOmega t) * (deriv ex7CurveOmega t).1 +
      evalPlane ex7P₂ (ex7CurveOmega t) * (deriv ex7CurveOmega t).2 = 0) ∧
    (∀ t : ℝ, evalPlane ex7Q₁ (ex7CurveEta t) * (deriv ex7CurveEta t).1 +
      evalPlane ex7Q₂ (ex7CurveEta t) * (deriv ex7CurveEta t).2 = 0) ∧
    curveContactOrder ex7CurveOmega ex7CurveEta 0 0 = 2 ∧
    ex7Polar ≠ 0 ∧
    curveMultiplicity ex7Polar (0, 0) = 1 := by
  have hQ₂_pos : ∀ p : ℝ × ℝ, 0 < evalPlane ex7Q₂ p := fun p ↦ by
    rw [ex7Q₂_eq]
    simp only [evalPlane_add, evalPlane_one, evalPlane_X_zero, evalPlane_mul, pow_two]
    nlinarith [sq_nonneg (p.1 + 1 / 2)]
  have hQ₁_eval : ∀ z : ℝ × ℝ,
      evalPlane ex7Q₁ z = (z.2 - z.1 ^ 3) * (1 + 2 * z.1) - 3 * z.1 ^ 2 * (1 + z.1 + z.1 ^ 2) := by
    intro z
    simp [evalPlane_def, ex7Q₁, ex7Pot]
    ring
  have hQ₁_dy : evalPlane (pderiv 1 ex7Q₁) (0, 0) = 1 := by
    have hcomm : pderiv 1 ex7Q₁ = pderiv 0 ex7Q₂ := by
      simp only [ex7Q₁, ex7Q₂]
      exact MvPolynomial.pderiv_comm 1 0 ex7Pot
    rw [hcomm, ex7Q₂_eq]
    simp [evalPlane_def]
  have hpol_ne : ex7Polar ≠ 0 := by
    intro h0
    have he := congrArg (fun q ↦ evalPlane q (0, 1)) h0
    rw [ex7Polar_eq, evalPlane_neg, hQ₁_eval (0, 1), evalPlane_zero] at he
    norm_num at he
  refine ⟨fun p _ ↦ by simp [ex7P₁, ex7P₂], fun p _ ↦ ?_, fun _ ↦ Or.inr (by simp [ex7P₂]),
    fun p ↦ Or.inr (hQ₂_pos p).ne', rfl, by simp [ex7CurveEta], ?_, ?_, fun t ↦ ?_, fun t ↦ ?_,
    ?_, hpol_ne, ?_⟩
  · simp only [fderiv_evalPlane_snd, fderiv_evalPlane_fst, ex7Q₁, ex7Q₂, MvPolynomial.pderiv_comm]
  · have hd : HasDerivAt ex7CurveOmega (1, 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) 0)
    rw [hd.deriv]
    simp
  · have hd : HasDerivAt ex7CurveEta (1, 0) 0 := by
      have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 3) 0 0 := by
        simpa using (hasDerivAt_pow 3 (0 : ℝ))
      exact (hasDerivAt_id (0 : ℝ)).prodMk h3
    rw [hd.deriv]
    simp
  · have hd : HasDerivAt ex7CurveOmega (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t 0)
    rw [hd.deriv]
    simp [ex7P₁, ex7P₂]
  · have hηd : DifferentiableAt ℝ ex7CurveEta t :=
      differentiableAt_id.prodMk (differentiableAt_id.pow 3)
    have hcomp : HasDerivAt (fun u ↦ evalPlane ex7Pot (ex7CurveEta u))
        (fderiv ℝ (evalPlane ex7Pot) (ex7CurveEta t) (deriv ex7CurveEta t)) t :=
      ((contDiff_evalPlane ex7Pot (n := 1)).differentiable one_ne_zero (ex7CurveEta t)).hasFDerivAt
        |>.comp_hasDerivAt t hηd.hasDerivAt
    have hconst : (fun u ↦ evalPlane ex7Pot (ex7CurveEta u)) = 0 := by
      funext u
      simp [ex7Pot, ex7CurveEta]
    have h0 : fderiv ℝ (evalPlane ex7Pot) (ex7CurveEta t) (deriv ex7CurveEta t) = 0 := by
      have hc := hcomp.deriv
      rw [hconst, Pi.zero_def, deriv_const] at hc
      exact hc.symm
    have hsplit : deriv ex7CurveEta t =
        (deriv ex7CurveEta t).1 • (1, 0) + (deriv ex7CurveEta t).2 • (0, 1) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      fderiv_evalPlane_fst, fderiv_evalPlane_snd] at h0
    change (deriv ex7CurveEta t).1 * evalPlane ex7Q₁ (ex7CurveEta t) +
      (deriv ex7CurveEta t).2 * evalPlane ex7Q₂ (ex7CurveEta t) = 0 at h0
    linarith
  · change curveContactOrder (fun t ↦ (t, (0 : ℝ))) (fun t ↦ (t, t ^ 3)) 0 0 = ((2 : ℕ) : ℕ∞)
    rw [curveContactOrder_graph_eq_coe_iff (u := fun _ ↦ (0 : ℝ)) (v := fun t : ℝ ↦ t ^ 3)
      contDiffAt_const (contDiff_id.pow 3).contDiffAt (by norm_num)]
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · have hj2 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hj2 with rfl | rfl | rfl <;> simp
    · simp
  · rw [curveMultiplicity_eq_one_iff]
    refine ⟨?_, Or.inr ?_⟩
    · rw [ex7Polar_eq, evalPlane_neg, hQ₁_eval (0, 0)]
      norm_num
    · rw [ex7Polar_eq, map_neg, evalPlane_neg, hQ₁_dy]
      norm_num

/-- The exact polynomial `1`-forms `ex7P` and `ex7Q` of `theorem7_part1_counterexample` define
a genuine singular 2-web on `ℝ × ℝ` whose polar locus contains `(0, 0)`. -/
theorem theorem7_part1_counterexample_isSingularTwoWeb :
    let hP₁ := (contDiff_evalPlane ex7P₁).contDiffOn (s := (⊤ : Opens (ℝ × ℝ)))
    let hP₂ := (contDiff_evalPlane ex7P₂).contDiffOn (s := (⊤ : Opens (ℝ × ℝ)))
    let hQ₁ := (contDiff_evalPlane ex7Q₁).contDiffOn (s := (⊤ : Opens (ℝ × ℝ)))
    let hQ₂ := (contDiff_evalPlane ex7Q₂).contDiffOn (s := (⊤ : Opens (ℝ × ℝ)))
    let ℱ_ω := foliationOfPlanarOneForm ⊤ (evalPlane ex7P₁) (evalPlane ex7P₂) hP₁ hP₂
      (fun p _ ↦ theorem7_part1_counterexample.2.2.1 p)
    let ℱ_η := foliationOfPlanarOneForm ⊤ (evalPlane ex7Q₁) (evalPlane ex7Q₂) hQ₁ hQ₂
      (fun p _ ↦ theorem7_part1_counterexample.2.2.2.1 p)
    IsSingularTwoWeb ℱ_ω ℱ_η ∧
      (⟨(0, 0), trivial⟩ : (⊤ : Opens (ℝ × ℝ))) ∈ polarLocus ℱ_ω ℱ_η := by
  intro hP₁ hP₂ hQ₁ hQ₂ ℱ_ω ℱ_η
  have hmem0 : (⟨(0, 0), trivial⟩ : (⊤ : Opens (ℝ × ℝ))) ∈ polarLocus ℱ_ω ℱ_η := by
    rw [mem_polarLocus_foliationOfPlanarOneForm_iff]
    have hmult : curveMultiplicity ex7Polar (0, 0) = 1 :=
      theorem7_part1_counterexample.2.2.2.2.2.2.2.2.2.2.2.2
    have hpol0 : evalPlane ex7Polar (0, 0) = 0 :=
      (curveMultiplicity_pos_iff ex7Polar (0, 0)).mp (hmult ▸ zero_lt_one)
    simpa [ex7Polar, evalPlane_sub, evalPlane_mul] using hpol0
  refine ⟨?_, hmem0⟩
  rw [isSingularTwoWeb_def]
  refine ⟨fun heq ↦ ?_, ⟨⟨(0, 0), trivial⟩, hmem0⟩⟩
  have hmem01 : (⟨(0, 1), trivial⟩ : (⊤ : Opens (ℝ × ℝ))) ∈ polarLocus ℱ_ω ℱ_η := by
    rw [mem_polarLocus_iff]
    exact congrFun heq ⟨(0, 1), trivial⟩
  rw [mem_polarLocus_foliationOfPlanarOneForm_iff] at hmem01
  simp only [ex7P₁, ex7P₂, ex7Q₁, ex7Pot, evalPlane_zero, zero_mul, evalPlane_one, one_mul,
    zero_sub, neg_eq_zero] at hmem01
  simp [evalPlane_def] at hmem01

/-- **Two-jet criterion for singularities of the polar curve**: if `G_ω` and `G_η` are local
`C^2` potentials of `ω` and `η` near `p` agreeing in all first and second partial derivatives at
`p`, then `p` is a singular point of `{ω₁ η₂ - ω₂ η₁ = 0}` (`f p = 0` and
`∂f/∂x(p) = ∂f/∂y(p) = 0`). -/
theorem eq123_singular_of_two_jet_eq {V : Set (ℝ × ℝ)} (hV : IsOpen V) {p : ℝ × ℝ} (hp : p ∈ V)
    {ω₁ ω₂ η₁ η₂ Gω Gη : ℝ × ℝ → ℝ}
    (hGω : ContDiffOn ℝ 2 Gω V) (hGη : ContDiffOn ℝ 2 Gη V)
    (hω₁ : ∀ z ∈ V, ω₁ z = fderiv ℝ Gω z (1, 0))
    (hω₂ : ∀ z ∈ V, ω₂ z = fderiv ℝ Gω z (0, 1))
    (hη₁ : ∀ z ∈ V, η₁ z = fderiv ℝ Gη z (1, 0))
    (hη₂ : ∀ z ∈ V, η₂ z = fderiv ℝ Gη z (0, 1))
    (hx1 : fderiv ℝ Gω p (1, 0) = fderiv ℝ Gη p (1, 0))
    (hy1 : fderiv ℝ Gω p (0, 1) = fderiv ℝ Gη p (0, 1))
    (hxx : fderiv ℝ (fderiv ℝ Gω) p (1, 0) (1, 0) = fderiv ℝ (fderiv ℝ Gη) p (1, 0) (1, 0))
    (hxy : fderiv ℝ (fderiv ℝ Gω) p (1, 0) (0, 1) = fderiv ℝ (fderiv ℝ Gη) p (1, 0) (0, 1))
    (hyy : fderiv ℝ (fderiv ℝ Gω) p (0, 1) (0, 1) = fderiv ℝ (fderiv ℝ Gη) p (0, 1) (0, 1)) :
    let f : ℝ × ℝ → ℝ := fun z ↦ ω₁ z * η₂ z - ω₂ z * η₁ z
    f p = 0 ∧ fderiv ℝ f p (1, 0) = 0 ∧ fderiv ℝ f p (0, 1) = 0 := by
  intro f
  have hGω_at : ContDiffAt ℝ 2 Gω p := hGω.contDiffAt (hV.mem_nhds hp)
  have hGη_at : ContDiffAt ℝ 2 Gη p := hGη.contDiffAt (hV.mem_nhds hp)
  have hsymm_ω := (hGω_at.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
  have hsymm_η := (hGη_at.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
  have hf_eq : f =ᶠ[𝓝 p] fun z ↦ fderiv ℝ Gω z (1, 0) * fderiv ℝ Gη z (0, 1) -
      fderiv ℝ Gω z (0, 1) * fderiv ℝ Gη z (1, 0) := by
    filter_upwards [hV.mem_nhds hp] with z hz
    simp only [f, hω₁ z hz, hω₂ z hz, hη₁ z hz, hη₂ z hz]
  have hd_Gω : ContDiffAt ℝ 1 (fderiv ℝ Gω) p := hGω_at.fderiv_right (by norm_num)
  have hd_Gη : ContDiffAt ℝ 1 (fderiv ℝ Gη) p := hGη_at.fderiv_right (by norm_num)
  have hd_ω1 : HasFDerivAt (fun z ↦ fderiv ℝ Gω z (1, 0))
      ((fderiv ℝ (fderiv ℝ Gω) p).flip (1, 0)) p := by
    convert (hd_Gω.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
      (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) p) using 1
    apply ContinuousLinearMap.ext
    intro v
    simp
  have hd_ω2 : HasFDerivAt (fun z ↦ fderiv ℝ Gω z (0, 1))
      ((fderiv ℝ (fderiv ℝ Gω) p).flip (0, 1)) p := by
    convert (hd_Gω.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
      (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) p) using 1
    apply ContinuousLinearMap.ext
    intro v
    simp
  have hd_η1 : HasFDerivAt (fun z ↦ fderiv ℝ Gη z (1, 0))
      ((fderiv ℝ (fderiv ℝ Gη) p).flip (1, 0)) p := by
    convert (hd_Gη.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
      (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) p) using 1
    apply ContinuousLinearMap.ext
    intro v
    simp
  have hd_η2 : HasFDerivAt (fun z ↦ fderiv ℝ Gη z (0, 1))
      ((fderiv ℝ (fderiv ℝ Gη) p).flip (0, 1)) p := by
    convert (hd_Gη.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
      (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) p) using 1
    apply ContinuousLinearMap.ext
    intro v
    simp
  have hf_hasFDeriv := ((hd_ω1.mul hd_η2).sub (hd_ω2.mul hd_η1)).congr_of_eventuallyEq hf_eq
  refine ⟨?_, ?_, ?_⟩
  · simp only [f, hω₁ p hp, hω₂ p hp, hη₁ p hp, hη₂ p hp, hx1, hy1]
    ring
  · rw [hf_hasFDeriv.fderiv]
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
    rw [hx1, hy1, hxx, hxy]
    ring
  · rw [hf_hasFDeriv.fderiv]
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
    rw [hsymm_ω, hsymm_η, hx1, hy1, hxy, hyy]
    ring

private theorem iteratedFDeriv_mul_eq_zero_of_right_vanishing {g u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    {r : ℕ} (hg : ContDiffAt ℝ ∞ g p) (hu : ContDiffAt ℝ ∞ u p)
    (hvan : ∀ i ≤ r, iteratedFDeriv ℝ i u p = 0) :
    iteratedFDeriv ℝ r (fun z ↦ g z * u z) p = 0 := by
  obtain ⟨Wg, hWg, hgWg⟩ := hg.contDiffOn (m := (r : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨Wu, hWu, huWu⟩ := hu.contDiffOn (m := (r : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨rg, hrg, hrgW⟩ := Metric.mem_nhds_iff.mp hWg
  obtain ⟨ru, hru, hruW⟩ := Metric.mem_nhds_iff.mp hWu
  let ρ := min rg ru
  have hρ : 0 < ρ := lt_min hrg hru
  have hgB : ContDiffOn ℝ r g (Metric.ball p ρ) :=
    hgWg.mono (hrgW.trans' (Metric.ball_subset_ball (min_le_left _ _)))
  have huB : ContDiffOn ℝ r u (Metric.ball p ρ) :=
    huWu.mono (hruW.trans' (Metric.ball_subset_ball (min_le_right _ _)))
  have hle := norm_iteratedFDerivWithin_mul_le hgB huB Metric.isOpen_ball.uniqueDiffOn
    (Metric.mem_ball_self hρ) le_rfl
  rw [iteratedFDerivWithin_eq_iteratedFDeriv Metric.isOpen_ball.uniqueDiffOn
    ((hg.mul hu).of_le (by simp)) (Metric.mem_ball_self hρ)] at hle
  have hsum0 : ∑ i ∈ Finset.range (r + 1),
      (r.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i g (Metric.ball p ρ) p‖ *
        ‖iteratedFDerivWithin ℝ (r - i) u (Metric.ball p ρ) p‖ = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [iteratedFDerivWithin_eq_iteratedFDeriv Metric.isOpen_ball.uniqueDiffOn
      (hu.of_le (by simp)) (Metric.mem_ball_self hρ), hvan (r - i) (Nat.sub_le r i)]
    simp
  rw [hsum0] at hle
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

/-- **Higher-jet Taylor vanishing bound for exact `1`-forms**: if `G_ω, G_η` are local `C^∞`
potentials of `ω` and `η` near `p` whose Taylor jets agree for orders `1, ..., m` at `p`, then
`m ≤ taylorOrderAt (ω₁ η₂ - ω₂ η₁) p`. -/
theorem theorem7_part1_jet_repair {V : Set (ℝ × ℝ)} (hV : IsOpen V) {p : ℝ × ℝ} (hp : p ∈ V)
    {ω₁ ω₂ η₁ η₂ Gω Gη : ℝ × ℝ → ℝ}
    (hGω : ContDiffOn ℝ ∞ Gω V) (hGη : ContDiffOn ℝ ∞ Gη V)
    (hω₁ : ∀ z ∈ V, ω₁ z = fderiv ℝ Gω z (1, 0))
    (hω₂ : ∀ z ∈ V, ω₂ z = fderiv ℝ Gω z (0, 1))
    (hη₁ : ∀ z ∈ V, η₁ z = fderiv ℝ Gη z (1, 0))
    (hη₂ : ∀ z ∈ V, η₂ z = fderiv ℝ Gη z (0, 1))
    (m : ℕ) (hjet : ∀ j : ℕ, 1 ≤ j → j ≤ m → iteratedFDeriv ℝ j (fun z ↦ Gη z - Gω z) p = 0) :
    (m : ℕ∞) ≤ taylorOrderAt (fun z ↦ ω₁ z * η₂ z - ω₂ z * η₁ z) p := by
  rw [le_taylorOrderAt_iff]
  intro n hn
  have hnm : n < m := Nat.cast_lt.mp hn
  let h : ℝ × ℝ → ℝ := fun z ↦ Gη z - Gω z
  have hGω_at : ContDiffAt ℝ ∞ Gω p := hGω.contDiffAt (hV.mem_nhds hp)
  have hGη_at : ContDiffAt ℝ ∞ Gη p := hGη.contDiffAt (hV.mem_nhds hp)
  have hh_at : ContDiffAt ℝ ∞ h p := hGη_at.sub hGω_at
  have hf_eq : (fun z ↦ ω₁ z * η₂ z - ω₂ z * η₁ z) =ᶠ[𝓝 p]
      fun z ↦ fderiv ℝ Gω z (1, 0) * fderiv ℝ h z (0, 1) -
        fderiv ℝ Gω z (0, 1) * fderiv ℝ h z (1, 0) := by
    filter_upwards [hV.mem_nhds hp] with z hz
    have hdGω : DifferentiableAt ℝ Gω z :=
      (hGω.contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp)
    have hdGη : DifferentiableAt ℝ Gη z :=
      (hGη.contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp)
    have hfdh : fderiv ℝ h z = fderiv ℝ Gη z - fderiv ℝ Gω z :=
      (hdGη.hasFDerivAt.sub hdGω.hasFDerivAt).fderiv
    simp only [hω₁ z hz, hω₂ z hz, hη₁ z hz, hη₂ z hz, hfdh, sub_apply]
    ring
  have hvan_fderiv (e : ℝ × ℝ) : ∀ i ≤ n, iteratedFDeriv ℝ i (fun z ↦ fderiv ℝ h z e) p = 0 := by
    intro i hi
    have hi1 : i + 1 ≤ m := by omega
    have hnorm : ‖iteratedFDeriv ℝ i (fderiv ℝ h) p‖ = 0 := by
      rw [norm_iteratedFDeriv_fderiv, hjet (i + 1) (by omega) hi1, norm_zero]
    have hfdi0 : iteratedFDeriv ℝ i (fderiv ℝ h) p = 0 := norm_eq_zero.mp hnorm
    let eval_e : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e
    have hcomp := eval_e.iteratedFDeriv_comp_left (hh_at.fderiv_right (by simp)) (x := p)
      (by simp : (i : ℕ∞ω) ≤ ∞)
    have hev : (eval_e ∘ fderiv ℝ h) = fun z ↦ fderiv ℝ h z e := rfl
    rw [← hev, hcomp, hfdi0]
    ext w
    simp
  have hg1 : ContDiffAt ℝ ∞ (fun z ↦ fderiv ℝ Gω z (1, 0)) p :=
    (hGω_at.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hg2 : ContDiffAt ℝ ∞ (fun z ↦ fderiv ℝ Gω z (0, 1)) p :=
    (hGω_at.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hu1 : ContDiffAt ℝ ∞ (fun z ↦ fderiv ℝ h z (1, 0)) p :=
    (hh_at.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hu2 : ContDiffAt ℝ ∞ (fun z ↦ fderiv ℝ h z (0, 1)) p :=
    (hh_at.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hterm1 := iteratedFDeriv_mul_eq_zero_of_right_vanishing hg1 hu2 (hvan_fderiv (0, 1))
  have hterm2 := iteratedFDeriv_mul_eq_zero_of_right_vanishing hg2 hu1 (hvan_fderiv (1, 0))
  rw [← iteratedFDerivWithin_univ,
    (hf_eq.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq hf_eq.eq_of_nhds n,
    iteratedFDerivWithin_univ]
  have hsub : iteratedFDeriv ℝ n
      (fun z ↦ fderiv ℝ Gω z (1, 0) * fderiv ℝ h z (0, 1) -
        fderiv ℝ Gω z (0, 1) * fderiv ℝ h z (1, 0)) p =
      iteratedFDeriv ℝ n (fun z ↦ fderiv ℝ Gω z (1, 0) * fderiv ℝ h z (0, 1)) p -
        iteratedFDeriv ℝ n (fun z ↦ fderiv ℝ Gω z (0, 1) * fderiv ℝ h z (1, 0)) p := by
    rw [← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ]
    exact iteratedFDerivWithin_sub_apply
      (f := fun z ↦ fderiv ℝ Gω z (1, 0) * fderiv ℝ h z (0, 1))
      (g := fun z ↦ fderiv ℝ Gω z (0, 1) * fderiv ℝ h z (1, 0))
      ((hg1.mul hu2).of_le (by simp)).contDiffWithinAt
      ((hg2.mul hu1).of_le (by simp)).contDiffWithinAt
      uniqueDiffOn_univ (mem_univ p)
  rw [hsub, hterm1, hterm2, sub_zero]

/-- **Higher-jet multiplicity bound for polynomial `1`-forms**: for polynomial `1`-forms `ω, η`
given by local `C^∞` potentials agreeing in derivatives of orders `1, ..., m` at `p`,
`m ≤ curveMultiplicity (P₁ * Q₂ - P₂ * Q₁) p`. -/
theorem theorem7_part1_algebraic_jet_repair {V : Set (ℝ × ℝ)} (hV : IsOpen V) {p : ℝ × ℝ}
    (hp : p ∈ V) (P₁ P₂ Q₁ Q₂ : MvPolynomial (Fin 2) ℝ) {Gω Gη : ℝ × ℝ → ℝ}
    (hGω : ContDiffOn ℝ ∞ Gω V) (hGη : ContDiffOn ℝ ∞ Gη V)
    (hω₁ : ∀ z ∈ V, evalPlane P₁ z = fderiv ℝ Gω z (1, 0))
    (hω₂ : ∀ z ∈ V, evalPlane P₂ z = fderiv ℝ Gω z (0, 1))
    (hη₁ : ∀ z ∈ V, evalPlane Q₁ z = fderiv ℝ Gη z (1, 0))
    (hη₂ : ∀ z ∈ V, evalPlane Q₂ z = fderiv ℝ Gη z (0, 1))
    (m : ℕ) (hjet : ∀ j : ℕ, 1 ≤ j → j ≤ m → iteratedFDeriv ℝ j (fun z ↦ Gη z - Gω z) p = 0) :
    (m : ℕ∞) ≤ curveMultiplicity (P₁ * Q₂ - P₂ * Q₁) p := by
  have hle := theorem7_part1_jet_repair hV hp hGω hGη hω₁ hω₂ hη₁ hη₂ m hjet
  have heq : (fun z ↦ evalPlane P₁ z * evalPlane Q₂ z - evalPlane P₂ z * evalPlane Q₁ z) =
      evalPlane (P₁ * Q₂ - P₂ * Q₁) := by
    funext z
    simp
  rwa [heq, taylorOrderAt_evalPlane_eq_curveMultiplicity] at hle

end Theorem7Part1

end Papers.arxiv_1304_5772.SingularTwoWeb
