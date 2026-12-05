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

public import Papers.arxiv_1306_2740.RamseyModel

/-!
# Ramsey Neoclassical Growth Model: First Integral, Closed-Form Path & Quadratures

This module formalizes the second half of Section 4.1 (`\subsection{Ramsey neoclassical model with
CRRA utility function}`) of R. Naz, F. M. Mahomed, and Azam Chaudhry, *"A Partial Hamiltonian
Approach for Current Value Hamiltonian Systems"* (`arXiv:1306.2740v1`), in Lean with standard
axioms.

## Main declarations

- `ramseyGenerator`, `ramseyGenerator_satisfiesPartialHamiltonianEqOn`,
  `ramseyGenerator_isPartialHamiltonianOperatorOn`, `ramseyNoetherIntegral_isFirstIntegralOn`,
  `ramseyFirstIntegral`, `noetherIntegral_ramseyGenerator_eq`,
  `ramsey_hasDerivAt_firstIntegral_zero`: partial Hamiltonian generator, Theorem 3 conservation on
  `ramseyPhaseDomain`, and trajectory conservation of the Ramsey first integral.
- `ramseyFirstIntegral_eq_iff`, `ramsey_capital_of_firstIntegral`,
  `ramseyFirstIntegral_eq_zero_iff`, `ramsey_bernoulli_ode_of_zero_integral`, `ramseyOptimalK`,
  `ramseyOptimalC`, `ramseyOptimalLam`, `ramseyOptimal_satisfies_focs`, `ramseyOptimalK_unique`,
  `ramseyOptimal_isTransversal`, `ramseyQuadratureS`, `ramsey_hasDerivAt_quadratureS`,
  `ramsey_quadrature_separated_eq`, `ramsey_quadrature_intervalIntegral`,
  `ramsey_benchmark_witness`: closed-form Barro–Sala-i-Martin optimal trajectory, uniqueness,
  transversality, general reduction to quadratures, and concrete non-vacuity benchmark.

## Source correspondence

- Equations `(e18)`–`(e19)` and Theorem 3 application: `ramseyGenerator`,
  `ramseyGenerator_satisfiesPartialHamiltonianEqOn`,
  `ramseyGenerator_isPartialHamiltonianOperatorOn`, `ramseyNoetherIntegral_isFirstIntegralOn`,
  `ramseyFirstIntegral`, `noetherIntegral_ramseyGenerator_eq`,
  `ramsey_hasDerivAt_firstIntegral_zero`.
- Equations `(e20)`, `(e22)`, and `(e30)`–`(e32)`: `ramseyFirstIntegral_eq_iff`,
  `ramsey_capital_of_firstIntegral`, `ramseyFirstIntegral_eq_zero_iff`,
  `ramsey_bernoulli_ode_of_zero_integral`, `ramseyOptimalK`, `ramseyOptimalC`, `ramseyOptimalLam`,
  `ramseyOptimal_satisfies_focs`, `ramseyOptimalK_unique`, `ramseyOptimal_isTransversal`.
- Equations `(e23)`–`(e24)`: `ramseyQuadratureS`, `ramsey_quadrature_bracket_pos`,
  `ramsey_hasDerivAt_quadratureS`, `ramsey_quadrature_separated_eq`,
  `ramsey_quadrature_intervalIntegral`.
-/

@[expose] public section

open Filter Interval MeasureTheory Metric Set Topology
open scoped ContDiff

namespace Papers.arxiv_1306_2740

private lemma hasDerivAt_exp_const_mul (μ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (μ * s)) (μ * Real.exp (μ * t)) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (μ * s)) (Real.exp (μ * t) * (μ * 1)) t :=
    ((hasDerivAt_id t).const_mul μ).exp
  exact hd.congr_deriv (by ring)

/-! ### 3. Ramsey partial Hamiltonian operator & conserved first integral -/

section RamseyFirstIntegral

/-- Under `0 < β < 1`, `0 < δ`, `0 < r`, and `σ = (r + δ) / (β * δ)`, one automatically has
`1 < σ` (hence `σ ≠ 0` and `σ ≠ 1`) and `1 < β * σ` (hence `β * σ ≠ 1`). -/
theorem ramsey_sigma_gt_one_of_restriction {β δ r σ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ) (hr : 0 < r)
    (hσ : σ = (r + δ) / (β * δ)) :
    1 < σ ∧ σ ≠ 0 ∧ σ ≠ 1 ∧ 1 < β * σ ∧ β * σ ≠ 1 := by
  have hβδ_pos : 0 < β * δ := mul_pos hβ0 hδ
  have hβδ_lt : β * δ < r + δ := by nlinarith
  have hσ_gt1 : 1 < σ := by
    rw [hσ, one_lt_div hβδ_pos]
    exact hβδ_lt
  have hβσ_gt1 : 1 < β * σ := by
    rw [hσ]
    have hq : β * ((r + δ) / (β * δ)) = (r + δ) / δ := by
      field_simp [hβ0.ne', hδ.ne']
    rw [hq, one_lt_div hδ]
    linarith
  exact ⟨hσ_gt1, by linarith, hσ_gt1.ne', hβσ_gt1, hβσ_gt1.ne'⟩

/-- Canonical normalized partial Hamiltonian generator
`X = e^{δ β (1 - σ) t} ∂_t - δ e^{δ β (1 - σ) t} k ∂_k` for the Ramsey model. -/
noncomputable def ramseyGenerator (β δ σ : ℝ) : PhaseGenerator 1 :=
  scalarGenerator
    (fun t _ _ ↦ Real.exp (δ * β * (1 - σ) * t))
    (fun t k _ ↦ -δ * Real.exp (δ * β * (1 - σ) * t) * k)
    0

theorem ramseyGenerator_def (β δ σ : ℝ) :
    ramseyGenerator β δ σ =
      scalarGenerator
        (fun t _ _ ↦ Real.exp (δ * β * (1 - σ) * t))
        (fun t k _ ↦ -δ * Real.exp (δ * β * (1 - σ) * t) * k)
        0 := rfl

@[simp, grind =]
theorem ramseyGenerator_timeCoeff (β δ σ t : ℝ) (q p : Fin 1 → ℝ) :
    (ramseyGenerator β δ σ).timeCoeff t q p = Real.exp (δ * β * (1 - σ) * t) := rfl

@[simp, grind =]
theorem ramseyGenerator_stateCoeff (β δ σ : ℝ) (i : Fin 1) (t : ℝ) (q p : Fin 1 → ℝ) :
    (ramseyGenerator β δ σ).stateCoeff i t q p =
      -δ * Real.exp (δ * β * (1 - σ) * t) * q 0 := rfl

@[simp, grind =]
theorem ramseyGenerator_costateCoeff (β δ σ : ℝ) (i : Fin 1) (t : ℝ) (q p : Fin 1 → ℝ) :
    (ramseyGenerator β δ σ).costateCoeff i t q p = 0 := rfl

/-- Pointwise verification that `(ramseyGenerator β δ σ, 0)` satisfies the partial Hamiltonian
determining equation at every positive state-costate point under `σ = (r + δ) / (β * δ)`. -/
theorem ramseyGenerator_satisfiesPartialHamiltonianEqAt
    {β δ r σ t : ℝ} {q p : Fin 1 → ℝ}
    (hβ : β ≠ 0) (hδ : δ ≠ 0) (hσ0 : σ ≠ 0) (hσ1 : σ ≠ 1)
    (hσ : σ = (r + δ) / (β * δ))
    (hz : (t, q, p) ∈ ramseyPhaseDomain σ) :
    SatisfiesPartialHamiltonianEqAt (ramseyGenerator β δ σ) 0
      (scalarPhaseFun (ramseyReducedH β δ σ))
      (scalarForce (fun _ _ l ↦ r * l)) t q p := by
  obtain ⟨hk, hlam⟩ := hz
  change 0 < q 0 at hk
  change 0 < p 0 / (1 - σ) at hlam
  obtain ⟨hc_pos, hlam_eq, _⟩ := ramsey_foc_of_feedbackC (β := β) (δ := δ) (t := t) (k := q 0)
    hσ0 hσ1 hlam
  have hq_eq : q = fun _ ↦ q 0 := by ext i; rw [Fin.fin_one_eq_zero i]
  have hp_eq : p = fun _ ↦ p 0 := by ext i; rw [Fin.fin_one_eq_zero i]
  let ξ : ℝ → ℝ → ℝ := fun s _ ↦ Real.exp (δ * β * (1 - σ) * s)
  let η : ℝ → ℝ → ℝ := fun s x ↦ -δ * Real.exp (δ * β * (1 - σ) * s) * x
  let B : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  have hB0 : (0 : PhaseFun 1) = scalarPhaseFun (fun s x _ ↦ B s x) := rfl
  have hgen : ramseyGenerator β δ σ =
      scalarGenerator (fun s x _ ↦ ξ s x) (fun s x _ ↦ η s x) 0 := rfl
  rw [hq_eq, hp_eq, hB0, hgen,
    ramsey_satisfiesPartialHamiltonianEqAt_iff_consumption hσ0 hσ1 hk hc_pos hlam_eq]
  have hξ_k : deriv (ξ t) (q 0) = 0 := deriv_const (q 0) _
  have hξ_t : deriv (fun s ↦ ξ s (q 0)) t =
      δ * β * (1 - σ) * Real.exp (δ * β * (1 - σ) * t) :=
    (hasDerivAt_exp_const_mul (δ * β * (1 - σ)) t).deriv
  have hη_k : deriv (η t) (q 0) = -δ * Real.exp (δ * β * (1 - σ) * t) := by
    simp [η]
  have hη_t : deriv (fun s ↦ η s (q 0)) t =
      -δ * (δ * β * (1 - σ) * Real.exp (δ * β * (1 - σ) * t)) * q 0 := by
    have hd := ((hasDerivAt_exp_const_mul (δ * β * (1 - σ)) t).const_mul (-δ)).mul_const (q 0)
    exact hd.deriv
  have hσβδ : σ * β * δ = r + δ := by rw [hσ]; field_simp [hβ, hδ]
  refine ramsey_consumption_determining_of_separated hσ0 hc_pos ?_ ?_ ?_
    (deriv_const _ 0) (deriv_const _ 0)
  · rw [hξ_k, mul_zero]
  · rw [hη_k, hξ_t]; dsimp only [ξ]
    linear_combination -(1 - σ) * Real.exp (δ * β * (1 - σ) * t) * hσβδ
  · rw [hη_t, hη_k, hξ_t]; dsimp only [ξ, η]
    have hk_pow : q 0 * q 0 ^ (β - 1) = q 0 ^ β := by
      calc q 0 * q 0 ^ (β - 1) = q 0 ^ (1 : ℝ) * q 0 ^ (β - 1) := by rw [Real.rpow_one]
        _ = q 0 ^ (1 + (β - 1)) := (Real.rpow_add hk 1 (β - 1)).symm
        _ = q 0 ^ β := by congr 1; ring
    linear_combination
      (δ * β * Real.exp (δ * β * (1 - σ) * t)) * hk_pow +
        Real.exp (δ * β * (1 - σ) * t) * (q 0 ^ β) * hσβδ

/-- Domain-level verification that `(ramseyGenerator β δ σ, 0)` satisfies the partial Hamiltonian
determining equation on `ramseyPhaseDomain σ` when `σ = (r + δ) / (β * δ)`. -/
theorem ramseyGenerator_satisfiesPartialHamiltonianEqOn
    {β δ r σ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ) (hr : 0 < r)
    (hσ : σ = (r + δ) / (β * δ)) :
    SatisfiesPartialHamiltonianEqOn (ramseyGenerator β δ σ) 0
      (scalarPhaseFun (ramseyReducedH β δ σ))
      (scalarForce (fun _ _ l ↦ r * l)) (ramseyPhaseDomain σ) := by
  obtain ⟨_, hσ0, hσ1, _, _⟩ := ramsey_sigma_gt_one_of_restriction hβ0 hβ1 hδ hr hσ
  intro z hz
  exact ramseyGenerator_satisfiesPartialHamiltonianEqAt hβ0.ne' hδ.ne' hσ0 hσ1 hσ hz

/-- `ramseyGenerator β δ σ` is a partial Hamiltonian operator on `ramseyPhaseDomain σ` for the
reduced Ramsey current-value Hamiltonian system under `σ = (r + δ) / (β * δ)`. -/
theorem ramseyGenerator_isPartialHamiltonianOperatorOn
    {β δ r σ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ) (hr : 0 < r)
    (hσ : σ = (r + δ) / (β * δ)) :
    IsPartialHamiltonianOperatorOn (ramseyGenerator β δ σ)
      (scalarPhaseFun (ramseyReducedH β δ σ))
      (scalarForce (fun _ _ l ↦ r * l)) (ramseyPhaseDomain σ) :=
  ⟨0, contDiffOn_const, ramseyGenerator_satisfiesPartialHamiltonianEqOn hβ0 hβ1 hδ hr hσ⟩

private lemma contDiff_ramseyGenerator_timeCoeff (β δ σ : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (uncurryPhaseFun (ramseyGenerator β δ σ).timeCoeff) := by
  have ht : ContDiff ℝ n (fun z : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ z.1) :=
    (ContinuousLinearMap.fst ℝ ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ))).contDiff
  exact (contDiff_const.mul ht).exp

private lemma contDiff_ramseyGenerator_stateCoeff (β δ σ : ℝ) (i : Fin 1) (n : WithTop ℕ∞) :
    ContDiff ℝ n (uncurryPhaseFun ((ramseyGenerator β δ σ).stateCoeff i)) := by
  have ht : ContDiff ℝ n (fun z : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ z.1) :=
    (ContinuousLinearMap.fst ℝ ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ))).contDiff
  have hk : ContDiff ℝ n (fun z : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ z.2.1 0) :=
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
      ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ))))).contDiff
  exact (contDiff_const.mul (contDiff_const.mul ht).exp).mul hk

/-- By the open-domain partial Hamiltonian conservation theorem, `noetherIntegral` of
`(ramseyGenerator β δ σ, 0)` is a first integral of the reduced Ramsey current-value Hamiltonian
system on `ramseyPhaseDomain σ`. -/
theorem ramseyNoetherIntegral_isFirstIntegralOn
    {β δ r σ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ) (hr : 0 < r)
    (hσ : σ = (r + δ) / (β * δ)) :
    IsFirstIntegralOfCurrentValueOn
      (noetherIntegral (ramseyGenerator β δ σ) 0 (scalarPhaseFun (ramseyReducedH β δ σ)))
      (scalarPhaseFun (ramseyReducedH β δ σ))
      (scalarForce (fun _ _ l ↦ r * l))
      (ramseyPhaseDomain σ) := by
  have hΓ : ∀ i : Fin 1, ContDiffOn ℝ 1
      (uncurryPhaseFun (scalarForce (fun _ _ l ↦ r * l) i)) (ramseyPhaseDomain σ) := by
    intro _
    have hlam : ContDiff ℝ 1 (fun z : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ z.2.2 0) :=
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
        ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ))))).contDiff
    exact (contDiff_const.mul hlam).contDiffOn
  exact (theorem3_partialHamiltonian_iff_firstIntegral
    (isOpen_ramseyPhaseDomain σ)
    (contDiffOn_ramseyReducedH β δ σ)
    hΓ
    (contDiff_ramseyGenerator_timeCoeff β δ σ 1).contDiffOn
    (fun i ↦ (contDiff_ramseyGenerator_stateCoeff β δ σ i 1).contDiffOn)
    contDiffOn_const).mp (ramseyGenerator_satisfiesPartialHamiltonianEqOn hβ0 hβ1 hδ hr hσ)

/-- Explicit consumption-state formula
`I(t, k, c) = e^{δ β (1 - σ) t} (-σ c^{1 - σ} + (σ - 1) c^{-σ} k^β)` for the conserved Ramsey
first integral. -/
noncomputable def ramseyFirstIntegral (β δ σ t k c : ℝ) : ℝ :=
  Real.exp (δ * β * (1 - σ) * t) * (-σ * c ^ (1 - σ) + (σ - 1) * c ^ (-σ) * k ^ β)

theorem ramseyFirstIntegral_def (β δ σ : ℝ) :
    ramseyFirstIntegral β δ σ = fun t k c ↦
      Real.exp (δ * β * (1 - σ) * t) * (-σ * c ^ (1 - σ) + (σ - 1) * c ^ (-σ) * k ^ β) := rfl

@[simp, grind =]
theorem ramseyFirstIntegral_apply (β δ σ t k c : ℝ) :
    ramseyFirstIntegral β δ σ t k c =
      Real.exp (δ * β * (1 - σ) * t) * (-σ * c ^ (1 - σ) + (σ - 1) * c ^ (-σ) * k ^ β) := rfl

/-- Evaluated at `λ = (1 - σ) c^{-σ}` (`0 < c`, `σ ≠ 0`, `σ ≠ 1`), `noetherIntegral` of
`(ramseyGenerator β δ σ, 0)` simplifies identically to `ramseyFirstIntegral β δ σ t k c`. -/
theorem noetherIntegral_ramseyGenerator_eq
    {β δ σ t k lam c : ℝ} (hσ0 : σ ≠ 0) (hσ1 : σ ≠ 1) (hc : 0 < c)
    (hlam : lam = (1 - σ) * c ^ (-σ)) :
    noetherIntegral (ramseyGenerator β δ σ) 0 (scalarPhaseFun (ramseyReducedH β δ σ))
        t (fun _ ↦ k) (fun _ ↦ lam) =
      ramseyFirstIntegral β δ σ t k c := by
  obtain ⟨_, hc_fb⟩ := ramseyFeedbackC_of_foc (t := t) (k := k) hσ0 hσ1 hc hlam
  have hc_pow : c ^ (-σ) * c = c ^ (1 - σ) := by
    calc c ^ (-σ) * c = c ^ (-σ) * c ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = c ^ (-σ + 1) := (Real.rpow_add hc (-σ) 1).symm
      _ = c ^ (1 - σ) := by congr 1; ring
  rw [ramseyGenerator_def]
  have hzero : (0 : PhaseFun 1) = scalarPhaseFun (fun _ _ _ ↦ 0) := rfl
  rw [hzero, noetherIntegral_scalar, ramseyReducedH_apply, hc_fb, hlam, ramseyFirstIntegral_apply]
  linear_combination (1 - σ) * Real.exp (δ * β * (1 - σ) * t) * hc_pow

/-- Along any positive trajectory `(k, c, λ)` satisfying the Ramsey first-order optimality
conditions under `σ = (r + δ) / (β * δ)`, the Ramsey first integral has zero time derivative. -/
theorem ramsey_hasDerivAt_firstIntegral_zero
    {β δ r σ : ℝ} {k c lam : ℝ → ℝ} {t : ℝ}
    (hβ : β ≠ 0) (hδ : δ ≠ 0) (hσ0 : σ ≠ 0) (hσ1 : σ ≠ 1)
    (hσ : σ = (r + δ) / (β * δ))
    (hk_pos : 0 < k t)
    (hc_pos : ∀ᶠ s in 𝓝 t, 0 < c s)
    (hlam_eq : ∀ᶠ s in 𝓝 t, lam s = (1 - σ) * c s ^ (-σ))
    (hk_deriv : HasDerivAt k (k t ^ β - δ * k t - c t) t)
    (hlam_deriv : HasDerivAt lam (-lam t * (β * k t ^ (β - 1) - δ) + lam t * r) t) :
    HasDerivAt (fun s ↦ ramseyFirstIntegral β δ σ s (k s) (c s)) 0 t := by
  have hc_t : 0 < c t := hc_pos.self_of_nhds
  have hlam_t : lam t = (1 - σ) * c t ^ (-σ) := hlam_eq.self_of_nhds
  obtain ⟨hlam_pos, hc_fb⟩ := ramseyFeedbackC_of_foc (t := t) (k := k t) hσ0 hσ1 hc_t hlam_t
  have hz_mem : (t, scalarCurve k t, scalarCurve lam t) ∈ ramseyPhaseDomain σ :=
    ⟨hk_pos, hlam_pos⟩
  have hz_nhds : ramseyPhaseDomain σ ∈ 𝓝 (t, scalarCurve k t, scalarCurve lam t) :=
    (isOpen_ramseyPhaseDomain σ).mem_nhds hz_mem
  have hH_diff : DifferentiableAt ℝ
      (uncurryPhaseFun (scalarPhaseFun (ramseyReducedH β δ σ)))
      (t, scalarCurve k t, scalarCurve lam t) :=
    ((contDiffOn_ramseyReducedH β δ σ).differentiableOn (by norm_num) _ hz_mem).differentiableAt
      hz_nhds
  have hB_diff : DifferentiableAt ℝ (uncurryPhaseFun (0 : PhaseFun 1))
      (t, scalarCurve k t, scalarCurve lam t) := differentiableAt_const 0
  have hξ_diff : DifferentiableAt ℝ
      (uncurryPhaseFun (ramseyGenerator β δ σ).timeCoeff)
      (t, scalarCurve k t, scalarCurve lam t) :=
    (contDiff_ramseyGenerator_timeCoeff β δ σ 1).differentiable one_ne_zero _
  have hη_diff : ∀ i, DifferentiableAt ℝ
      (uncurryPhaseFun ((ramseyGenerator β δ σ).stateCoeff i))
      (t, scalarCurve k t, scalarCurve lam t) :=
    fun i ↦ (contDiff_ramseyGenerator_stateCoeff β δ σ i 1).differentiable one_ne_zero _
  have hq_deriv : HasDerivAt (scalarCurve k)
      (fun i ↦ partialP (scalarPhaseFun (ramseyReducedH β δ σ)) i t
        (scalarCurve k t) (scalarCurve lam t)) t := by
    rw [hasDerivAt_pi]; intro i; rw [Fin.fin_one_eq_zero i]
    rw [partialP_scalarPhaseFun]
    change HasDerivAt k (deriv (fun l ↦ ramseyReducedH β δ σ t (k t) l) (lam t)) t
    rw [ramsey_deriv_reducedH_lam hσ0 hσ1 hlam_pos, hc_fb]
    exact hk_deriv
  have hp_deriv : HasDerivAt (scalarCurve lam)
      (fun i ↦ -partialQ (scalarPhaseFun (ramseyReducedH β δ σ)) i t
        (scalarCurve k t) (scalarCurve lam t) +
        scalarForce (fun _ _ l ↦ r * l) i t (scalarCurve k t) (scalarCurve lam t)) t := by
    rw [hasDerivAt_pi]; intro i; rw [Fin.fin_one_eq_zero i]
    rw [partialQ_scalarPhaseFun, scalarForce_apply, scalarPhaseFun_apply]
    change HasDerivAt lam (-deriv (fun x ↦ ramseyReducedH β δ σ t x (lam t)) (k t) + r * lam t) t
    rw [ramsey_deriv_reducedH_k hσ0 hσ1 hk_pos hlam_pos]
    convert hlam_deriv using 1; ring
  have hnoether_zero : HasDerivAt
      (fun s ↦ noetherIntegral (ramseyGenerator β δ σ) 0
        (scalarPhaseFun (ramseyReducedH β δ σ)) s (scalarCurve k s) (scalarCurve lam s)) 0 t :=
    (hasDerivAt_noetherIntegral_zero_iff hH_diff hB_diff hξ_diff hη_diff hq_deriv hp_deriv).mp
      (ramseyGenerator_satisfiesPartialHamiltonianEqAt hβ hδ hσ0 hσ1 hσ hz_mem)
  have hev_eq : (fun s ↦ ramseyFirstIntegral β δ σ s (k s) (c s)) =ᶠ[𝓝 t]
      (fun s ↦ noetherIntegral (ramseyGenerator β δ σ) 0
        (scalarPhaseFun (ramseyReducedH β δ σ)) s (scalarCurve k s) (scalarCurve lam s)) := by
    filter_upwards [hc_pos, hlam_eq] with s hcs hlams
    exact (noetherIntegral_ramseyGenerator_eq hσ0 hσ1 hcs hlams).symm
  exact hnoether_zero.congr_of_eventuallyEq hev_eq

end RamseyFirstIntegral

/-! ### 4. Closed-form Barro–Sala-i-Martin trajectory, transversality, quadratures & witness -/

section RamseySolutionsAndQuadrature

/-- Exponential-rescaled level-set form of `ramseyFirstIntegral β δ σ t k c = A₁`. -/
theorem ramseyFirstIntegral_eq_iff (β δ σ t k c A₁ : ℝ) :
    ramseyFirstIntegral β δ σ t k c = A₁ ↔
      -σ * c ^ (1 - σ) + (σ - 1) * c ^ (-σ) * k ^ β =
        A₁ * Real.exp (δ * β * (σ - 1) * t) := by
  rw [ramseyFirstIntegral_apply]
  have hexp : Real.exp (δ * β * (1 - σ) * t) * Real.exp (δ * β * (σ - 1) * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  constructor
  · intro h
    calc
      -σ * c ^ (1 - σ) + (σ - 1) * c ^ (-σ) * k ^ β =
          (Real.exp (δ * β * (1 - σ) * t) *
            (-σ * c ^ (1 - σ) + (σ - 1) * c ^ (-σ) * k ^ β)) *
            Real.exp (δ * β * (σ - 1) * t) := by
        linear_combination (-σ * c ^ (1 - σ) + (σ - 1) * c ^ (-σ) * k ^ β) * hexp.symm
      _ = A₁ * Real.exp (δ * β * (σ - 1) * t) := by rw [h]
  · intro h
    rw [h]
    linear_combination A₁ * hexp

/-- Solving `ramseyFirstIntegral β δ σ t k c = A₁` for capital `k` in terms of consumption `c`
on `0 < k`, `0 < c` (`σ ≠ 1`, `0 < β`). -/
theorem ramsey_capital_of_firstIntegral
    {β δ σ t k c A₁ : ℝ} (hβ : 0 < β) (hσ1 : σ ≠ 1) (hk : 0 < k) (hc : 0 < c)
    (hI : ramseyFirstIntegral β δ σ t k c = A₁) :
    0 < (A₁ / (σ - 1)) * c ^ σ * Real.exp (δ * β * (σ - 1) * t) + (σ / (σ - 1)) * c ∧
      k = ((A₁ / (σ - 1)) * c ^ σ * Real.exp (δ * β * (σ - 1) * t) +
        (σ / (σ - 1)) * c) ^ (1 / β) ∧
      k ^ β = (A₁ / (σ - 1)) * c ^ σ * Real.exp (δ * β * (σ - 1) * t) + (σ / (σ - 1)) * c := by
  have h20 := (ramseyFirstIntegral_eq_iff β δ σ t k c A₁).mp hI
  have hσ_sub : σ - 1 ≠ 0 := sub_ne_zero.mpr hσ1
  have hc_zero : c ^ (-σ) * c ^ σ = 1 := by
    rw [← Real.rpow_add hc]; simp
  have hc_one : c ^ (1 - σ) * c ^ σ = c := by
    rw [← Real.rpow_add hc]
    have hexp : 1 - σ + σ = 1 := by ring
    rw [hexp, Real.rpow_one]
  have hk_beta : k ^ β =
      (A₁ / (σ - 1)) * c ^ σ * Real.exp (δ * β * (σ - 1) * t) + (σ / (σ - 1)) * c := by
    have hmul : (-σ * c ^ (1 - σ) + (σ - 1) * c ^ (-σ) * k ^ β) * c ^ σ =
        A₁ * Real.exp (δ * β * (σ - 1) * t) * c ^ σ := by rw [h20]
    have hlin : (σ - 1) * k ^ β = A₁ * Real.exp ((σ - 1) * δ * β * t) * c ^ σ + σ * c := by
      have hexp_eq : δ * β * (σ - 1) * t = (σ - 1) * δ * β * t := by ring
      rw [← hexp_eq]
      linear_combination hmul + σ * hc_one - (σ - 1) * k ^ β * hc_zero
    field_simp [hσ_sub]
    linear_combination hlin
  have hrhs_pos : 0 <
      (A₁ / (σ - 1)) * c ^ σ * Real.exp (δ * β * (σ - 1) * t) + (σ / (σ - 1)) * c :=
    hk_beta ▸ Real.rpow_pos_of_pos hk β
  have hk_eq : k = ((A₁ / (σ - 1)) * c ^ σ * Real.exp (δ * β * (σ - 1) * t) +
      (σ / (σ - 1)) * c) ^ (1 / β) := by
    rw [← hk_beta, ← Real.rpow_mul hk.le, mul_one_div_cancel hβ.ne', Real.rpow_one]
  exact ⟨hrhs_pos, hk_eq, hk_beta⟩

/-- For `A₁ = 0` under `σ = (r + δ) / (β * δ)`, the level set `ramseyFirstIntegral = 0` on
`0 < k`, `0 < c` is equivalent to the constant-saving consumption rule
`c = (1 - β * δ / (r + δ)) * k ^ β`. -/
theorem ramseyFirstIntegral_eq_zero_iff
    {β δ r σ t k c : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ) (hr : 0 < r)
    (hσ : σ = (r + δ) / (β * δ)) (hk : 0 < k) (hc : 0 < c) :
    ramseyFirstIntegral β δ σ t k c = 0 ↔ c = (1 - β * δ / (r + δ)) * k ^ β := by
  obtain ⟨hσ_gt1, hσ0, _, _, _⟩ := ramsey_sigma_gt_one_of_restriction hβ0 hβ1 hδ hr hσ
  rw [ramseyFirstIntegral_eq_iff, zero_mul]
  have hrδ_ne : r + δ ≠ 0 := by linarith
  have hratio : (σ - 1) / σ = 1 - β * δ / (r + δ) := by
    rw [sub_div, div_self hσ0, hσ]
    field_simp [hβ0.ne', hδ.ne', hrδ_ne]
  have hc_zero : c ^ (-σ) * c ^ σ = 1 := by rw [← Real.rpow_add hc]; simp
  have hc_one : c ^ (1 - σ) * c ^ σ = c := by
    rw [← Real.rpow_add hc]
    have hexp : 1 - σ + σ = 1 := by ring
    rw [hexp, Real.rpow_one]
  constructor
  · intro h
    have hmul : (-σ * c ^ (1 - σ) + (σ - 1) * c ^ (-σ) * k ^ β) * c ^ σ = 0 := by
      rw [h, zero_mul]
    have hlin : σ * c = (σ - 1) * k ^ β := by
      linear_combination -hmul - σ * hc_one + (σ - 1) * k ^ β * hc_zero
    rw [← hratio]
    field_simp [hσ0]
    linear_combination hlin
  · intro hc_eq
    have hc_pow : c ^ (-σ) * c = c ^ (1 - σ) := by
      calc c ^ (-σ) * c = c ^ (-σ) * c ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = c ^ (-σ + 1) := (Real.rpow_add hc (-σ) 1).symm
        _ = c ^ (1 - σ) := by congr 1; ring
    have hsub : σ * c = (σ - 1) * k ^ β := by
      rw [hc_eq, ← hratio]
      field_simp [hσ0]
    have hmul : c ^ (-σ) * (σ * c - (σ - 1) * k ^ β) = 0 := by
      rw [sub_eq_zero.mpr hsub, mul_zero]
    have _ := hσ_gt1
    have _ := hk
    linear_combination -hmul + σ * hc_pow

/-- Substituting the `A₁ = 0` consumption policy `c(t) = (1 - β * δ / (r + δ)) k(t)^β` into the
capital accumulation ODE yields the Bernoulli equation
`k'(t) + δ k(t) = (β * δ / (r + δ)) k(t)^β`. -/
theorem ramsey_bernoulli_ode_of_zero_integral
    {β δ r : ℝ} {k c : ℝ → ℝ} {t : ℝ}
    (hc_eq : c t = (1 - β * δ / (r + δ)) * k t ^ β)
    (hk_deriv : HasDerivAt k (k t ^ β - δ * k t - c t) t) :
    HasDerivAt k ((β * δ / (r + δ)) * k t ^ β - δ * k t) t ∧
      deriv k t + δ * k t = (β * δ / (r + δ)) * k t ^ β := by
  have hd : HasDerivAt k ((β * δ / (r + δ)) * k t ^ β - δ * k t) t := by
    refine hk_deriv.congr_deriv ?_
    rw [hc_eq]; ring
  exact ⟨hd, by rw [hd.deriv]; ring⟩

/-- Inner Bernoulli base `u(t) = β / (r + δ) + (k₀^{1 - β} - β / (r + δ)) e^{-(1 - β) δ t}` of
the closed-form Ramsey capital path. -/
noncomputable def ramseyOptimalBase (β δ r k₀ t : ℝ) : ℝ :=
  β / (r + δ) + (k₀ ^ (1 - β) - β / (r + δ)) * Real.exp (-(1 - β) * δ * t)

theorem ramseyOptimalBase_def (β δ r k₀ : ℝ) :
    ramseyOptimalBase β δ r k₀ = fun t ↦
      β / (r + δ) + (k₀ ^ (1 - β) - β / (r + δ)) * Real.exp (-(1 - β) * δ * t) := rfl

@[simp, grind =]
theorem ramseyOptimalBase_apply (β δ r k₀ t : ℝ) :
    ramseyOptimalBase β δ r k₀ t =
      β / (r + δ) + (k₀ ^ (1 - β) - β / (r + δ)) * Real.exp (-(1 - β) * δ * t) := rfl

/-- Closed-form Barro–Sala-i-Martin optimal capital trajectory
`k(t) = [β / (r + δ) + (k₀^{1 - β} - β / (r + δ)) e^{-(1 - β) δ t}]^{1 / (1 - β)}`. -/
noncomputable def ramseyOptimalK (β δ r k₀ t : ℝ) : ℝ :=
  ramseyOptimalBase β δ r k₀ t ^ (1 / (1 - β))

theorem ramseyOptimalK_def (β δ r k₀ : ℝ) :
    ramseyOptimalK β δ r k₀ = fun t ↦
      (β / (r + δ) + (k₀ ^ (1 - β) - β / (r + δ)) * Real.exp (-(1 - β) * δ * t)) ^
        (1 / (1 - β)) := rfl

@[simp, grind =]
theorem ramseyOptimalK_apply (β δ r k₀ t : ℝ) :
    ramseyOptimalK β δ r k₀ t =
      (β / (r + δ) + (k₀ ^ (1 - β) - β / (r + δ)) * Real.exp (-(1 - β) * δ * t)) ^
        (1 / (1 - β)) := rfl

/-- Closed-form Barro–Sala-i-Martin optimal consumption trajectory
`c(t) = (1 - β * δ / (r + δ)) k(t)^β`. -/
noncomputable def ramseyOptimalC (β δ r k₀ t : ℝ) : ℝ :=
  (1 - β * δ / (r + δ)) * ramseyOptimalK β δ r k₀ t ^ β

theorem ramseyOptimalC_def (β δ r k₀ : ℝ) :
    ramseyOptimalC β δ r k₀ =
      fun t ↦ (1 - β * δ / (r + δ)) * ramseyOptimalK β δ r k₀ t ^ β := rfl

@[simp, grind =]
theorem ramseyOptimalC_apply (β δ r k₀ t : ℝ) :
    ramseyOptimalC β δ r k₀ t =
      (1 - β * δ / (r + δ)) * ramseyOptimalK β δ r k₀ t ^ β := rfl

/-- Closed-form Barro–Sala-i-Martin optimal costate trajectory
`λ(t) = (1 - σ) c(t)^{-σ}` with `σ = (r + δ) / (β * δ)`. -/
noncomputable def ramseyOptimalLam (β δ r k₀ t : ℝ) : ℝ :=
  let σ := (r + δ) / (β * δ)
  (1 - σ) * ramseyOptimalC β δ r k₀ t ^ (-σ)

theorem ramseyOptimalLam_def (β δ r k₀ : ℝ) :
    ramseyOptimalLam β δ r k₀ = fun t ↦
      let σ := (r + δ) / (β * δ)
      (1 - σ) * ramseyOptimalC β δ r k₀ t ^ (-σ) := rfl

@[simp, grind =]
theorem ramseyOptimalLam_apply (β δ r k₀ t : ℝ) :
    ramseyOptimalLam β δ r k₀ t =
      (1 - (r + δ) / (β * δ)) * ramseyOptimalC β δ r k₀ t ^ (-((r + δ) / (β * δ))) := rfl

/-- Strict positivity of `ramseyOptimalBase β δ r k₀ t` for all `t ≥ 0`. -/
theorem ramseyOptimalBase_pos {β δ r k₀ t : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ) (hr : 0 < r) (hk₀ : 0 < k₀) (ht : 0 ≤ t) :
    0 < ramseyOptimalBase β δ r k₀ t := by
  rw [ramseyOptimalBase_apply]
  set E := Real.exp (-(1 - β) * δ * t)
  have hE_pos : 0 < E := Real.exp_pos _
  have hE_le1 : E ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have h1β : 0 < 1 - β := by linarith
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le) ht
  have hα_pos : 0 < β / (r + δ) := div_pos hβ0 (by linarith)
  have hk0_pos : 0 < k₀ ^ (1 - β) := Real.rpow_pos_of_pos hk₀ (1 - β)
  have hrewrite : β / (r + δ) + (k₀ ^ (1 - β) - β / (r + δ)) * E =
      (β / (r + δ)) * (1 - E) + k₀ ^ (1 - β) * E := by ring
  rw [hrewrite]
  have h1 : 0 ≤ (β / (r + δ)) * (1 - E) := mul_nonneg hα_pos.le (sub_nonneg.mpr hE_le1)
  have h2 : 0 < k₀ ^ (1 - β) * E := mul_pos hk0_pos hE_pos
  linarith

/-- Open neighborhood `{t | 0 < ramseyOptimalBase β δ r k₀ t}` containing `Set.Ici 0` on which the
inner bracket of `ramseyOptimalK` is strictly positive. -/
theorem ramseyOptimalBase_pos_on_open_superset {β δ r k₀ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ) (hr : 0 < r) (hk₀ : 0 < k₀) :
    ∃ U : Set ℝ, IsOpen U ∧ Ici 0 ⊆ U ∧ ∀ t ∈ U, 0 < ramseyOptimalBase β δ r k₀ t := by
  let U := {t : ℝ | 0 < ramseyOptimalBase β δ r k₀ t}
  have hcont : Continuous (ramseyOptimalBase β δ r k₀) := by
    unfold ramseyOptimalBase
    fun_prop
  exact ⟨U, isOpen_Ioi.preimage hcont,
    fun t ht ↦ ramseyOptimalBase_pos hβ0 hβ1 hδ hr hk₀ ht, fun _ ht ↦ ht⟩

/-- Initial condition `ramseyOptimalK β δ r k₀ 0 = k₀` for `0 < k₀` and `β < 1`. -/
theorem ramseyOptimalK_zero {β δ r k₀ : ℝ} (hβ1 : β < 1) (hk₀ : 0 < k₀) :
    ramseyOptimalK β δ r k₀ 0 = k₀ := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.ne'
  rw [ramseyOptimalK_apply, mul_zero, Real.exp_zero, mul_one, add_sub_cancel,
    ← Real.rpow_mul hk₀.le, mul_one_div_cancel h1β, Real.rpow_one]

/-- Whenever `0 < ramseyOptimalBase β δ r k₀ t`, `(ramseyOptimalK, ramseyOptimalC,
ramseyOptimalLam)` is strictly positive and satisfies the Ramsey optimality conditions and
`ramseyFirstIntegral = 0`. -/
private lemma ramseyOptimal_foc_at_of_base_pos {β δ r σ k₀ t : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ) (hr : 0 < r)
    (hσ : σ = (r + δ) / (β * δ))
    (hu : 0 < ramseyOptimalBase β δ r k₀ t) :
    IsRamseyFOCAt β δ σ r (ramseyOptimalK β δ r k₀) (ramseyOptimalC β δ r k₀)
        (ramseyOptimalLam β δ r k₀) t ∧
      ramseyFirstIntegral β δ σ t (ramseyOptimalK β δ r k₀ t) (ramseyOptimalC β δ r k₀ t) = 0 := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.ne'
  have hrδ_pos : 0 < r + δ := by linarith
  have hκ_pos : 0 < 1 - β * δ / (r + δ) := by
    rw [sub_pos, div_lt_one hrδ_pos]; nlinarith
  have hk_pos : 0 < ramseyOptimalK β δ r k₀ t := Real.rpow_pos_of_pos hu (1 / (1 - β))
  have hc_pos : 0 < ramseyOptimalC β δ r k₀ t :=
    mul_pos hκ_pos (Real.rpow_pos_of_pos hk_pos β)
  have hu_deriv : HasDerivAt (ramseyOptimalBase β δ r k₀)
      ((1 - β) * ((β * δ / (r + δ)) - δ * ramseyOptimalBase β δ r k₀ t)) t := by
    have hd_exp : HasDerivAt (fun s ↦ Real.exp (-(1 - β) * δ * s))
        ((-(1 - β) * δ) * Real.exp (-(1 - β) * δ * t)) t :=
      hasDerivAt_exp_const_mul (-(1 - β) * δ) t
    have hd := (hasDerivAt_const t (β / (r + δ))).add
      (hd_exp.const_mul (k₀ ^ (1 - β) - β / (r + δ)))
    exact hd.congr_deriv (by rw [ramseyOptimalBase_apply]; ring)
  have hk_beta_u : ramseyOptimalK β δ r k₀ t ^ β =
      ramseyOptimalBase β δ r k₀ t ^ (β / (1 - β)) := by
    change (ramseyOptimalBase β δ r k₀ t ^ (1 / (1 - β))) ^ β = _
    rw [← Real.rpow_mul hu.le]
    congr 1; ring
  have hk_u_prod : ramseyOptimalBase β δ r k₀ t ^ (β / (1 - β)) *
      ramseyOptimalBase β δ r k₀ t = ramseyOptimalK β δ r k₀ t := by
    calc ramseyOptimalBase β δ r k₀ t ^ (β / (1 - β)) * ramseyOptimalBase β δ r k₀ t
        = ramseyOptimalBase β δ r k₀ t ^ (β / (1 - β)) *
            ramseyOptimalBase β δ r k₀ t ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = ramseyOptimalBase β δ r k₀ t ^ (β / (1 - β) + 1) :=
            (Real.rpow_add hu _ 1).symm
      _ = ramseyOptimalK β δ r k₀ t := by
            have hexp : β / (1 - β) + 1 = 1 / (1 - β) := by field_simp [h1β]; ring
            rw [hexp]; rfl
  have hk_deriv : HasDerivAt (ramseyOptimalK β δ r k₀)
      (ramseyOptimalK β δ r k₀ t ^ β - δ * ramseyOptimalK β δ r k₀ t -
        ramseyOptimalC β δ r k₀ t) t := by
    have hd := hu_deriv.rpow_const (p := 1 / (1 - β)) (Or.inl hu.ne')
    refine hd.congr_deriv ?_
    have hexp : 1 / (1 - β) - 1 = β / (1 - β) := by field_simp [h1β]; ring
    have hcancel : (1 - β) * (1 / (1 - β)) = 1 := mul_one_div_cancel h1β
    rw [hexp, ramseyOptimalC_apply, hk_beta_u, ← hk_u_prod]
    calc (1 - β) * (β * δ / (r + δ) - δ * ramseyOptimalBase β δ r k₀ t) *
          (1 / (1 - β)) * ramseyOptimalBase β δ r k₀ t ^ (β / (1 - β))
        = ((1 - β) * (1 / (1 - β))) *
            (β * δ / (r + δ) - δ * ramseyOptimalBase β δ r k₀ t) *
            ramseyOptimalBase β δ r k₀ t ^ (β / (1 - β)) := by ring
      _ = (β * δ / (r + δ) - δ * ramseyOptimalBase β δ r k₀ t) *
            ramseyOptimalBase β δ r k₀ t ^ (β / (1 - β)) := by rw [hcancel, one_mul]
      _ = ramseyOptimalBase β δ r k₀ t ^ (β / (1 - β)) -
            δ * (ramseyOptimalBase β δ r k₀ t ^ (β / (1 - β)) *
              ramseyOptimalBase β δ r k₀ t) -
            (1 - β * δ / (r + δ)) * ramseyOptimalBase β δ r k₀ t ^ (β / (1 - β)) := by ring
  have hk_deriv_clean : HasDerivAt (ramseyOptimalK β δ r k₀)
      ((β * δ / (r + δ)) * ramseyOptimalK β δ r k₀ t ^ β - δ * ramseyOptimalK β δ r k₀ t) t := by
    refine hk_deriv.congr_deriv ?_
    rw [ramseyOptimalC_apply]; ring
  have hc_deriv : HasDerivAt (ramseyOptimalC β δ r k₀)
      (ramseyOptimalC β δ r k₀ t *
        ((β ^ 2 * δ / (r + δ)) * ramseyOptimalK β δ r k₀ t ^ (β - 1) - β * δ)) t := by
    have hd := (hk_deriv_clean.rpow_const (p := β) (Or.inl hk_pos.ne')).const_mul
      (1 - β * δ / (r + δ))
    refine hd.congr_deriv ?_
    have hk_pow2 : ramseyOptimalK β δ r k₀ t * ramseyOptimalK β δ r k₀ t ^ (β - 1) =
        ramseyOptimalK β δ r k₀ t ^ β := by
      calc ramseyOptimalK β δ r k₀ t * ramseyOptimalK β δ r k₀ t ^ (β - 1)
          = ramseyOptimalK β δ r k₀ t ^ (1 : ℝ) * ramseyOptimalK β δ r k₀ t ^ (β - 1) := by
              rw [Real.rpow_one]
        _ = ramseyOptimalK β δ r k₀ t ^ (1 + (β - 1)) :=
              (Real.rpow_add hk_pos 1 (β - 1)).symm
        _ = ramseyOptimalK β δ r k₀ t ^ β := by congr 1; ring
    rw [ramseyOptimalC_apply]
    linear_combination -(1 - β * δ / (r + δ)) * β * δ * hk_pow2
  have hlam_fun : ramseyOptimalLam β δ r k₀ =
      fun s ↦ (1 - σ) * ramseyOptimalC β δ r k₀ s ^ (-σ) := by
    ext s; rw [ramseyOptimalLam_apply, ← hσ]
  have hlam_deriv : HasDerivAt (ramseyOptimalLam β δ r k₀)
      (-ramseyOptimalLam β δ r k₀ t *
        (β * ramseyOptimalK β δ r k₀ t ^ (β - 1) - δ) +
        ramseyOptimalLam β δ r k₀ t * r) t := by
    rw [hlam_fun]
    have hd := (hc_deriv.rpow_const (p := -σ) (Or.inl hc_pos.ne')).const_mul (1 - σ)
    refine hd.congr_deriv ?_
    have hc_pow : ramseyOptimalC β δ r k₀ t * ramseyOptimalC β δ r k₀ t ^ (-σ - 1) =
        ramseyOptimalC β δ r k₀ t ^ (-σ) := by
      calc ramseyOptimalC β δ r k₀ t * ramseyOptimalC β δ r k₀ t ^ (-σ - 1)
          = ramseyOptimalC β δ r k₀ t ^ (1 : ℝ) * ramseyOptimalC β δ r k₀ t ^ (-σ - 1) := by
              rw [Real.rpow_one]
        _ = ramseyOptimalC β δ r k₀ t ^ (1 + (-σ - 1)) :=
              (Real.rpow_add hc_pos 1 (-σ - 1)).symm
        _ = ramseyOptimalC β δ r k₀ t ^ (-σ) := by congr 1; ring
    have hσ1_prod : σ * (β ^ 2 * δ / (r + δ)) = β := by
      rw [hσ]; field_simp [hβ0.ne', hδ.ne', hrδ_pos.ne']
    have hσ2_prod : σ * (β * δ) = r + δ := by
      rw [hσ]; field_simp [hβ0.ne', hδ.ne']
    have hfactor :
        (1 - σ) * (ramseyOptimalC β δ r k₀ t *
          (β ^ 2 * δ / (r + δ) * ramseyOptimalK β δ r k₀ t ^ (β - 1) - β * δ) *
          -σ * ramseyOptimalC β δ r k₀ t ^ (-σ - 1)) =
        (1 - σ) * (ramseyOptimalC β δ r k₀ t * ramseyOptimalC β δ r k₀ t ^ (-σ - 1)) *
          (-σ * (β ^ 2 * δ / (r + δ)) * ramseyOptimalK β δ r k₀ t ^ (β - 1) +
            σ * (β * δ)) := by ring
    rw [hfactor, hc_pow, neg_mul, hσ1_prod, hσ2_prod]
    ring
  have hI0 : ramseyFirstIntegral β δ σ t
      (ramseyOptimalK β δ r k₀ t) (ramseyOptimalC β δ r k₀ t) = 0 :=
    (ramseyFirstIntegral_eq_zero_iff hβ0 hβ1 hδ hr hσ hk_pos hc_pos).mpr rfl
  refine ⟨⟨hk_pos, hc_pos, ?_, hk_deriv, hlam_deriv⟩, hI0⟩
  rw [ramseyOptimalLam_apply, ← hσ]

/-- On `Set.Ici 0`, the closed-form Barro–Sala-i-Martin triple `(ramseyOptimalK, ramseyOptimalC,
ramseyOptimalLam)` satisfies all Ramsey first-order optimality conditions and lies on the zero
level set of `ramseyFirstIntegral`. -/
theorem ramseyOptimal_satisfies_focs
    {β δ r σ k₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ) (hr : 0 < r) (hk₀ : 0 < k₀)
    (hσ : σ = (r + δ) / (β * δ)) :
    IsRamseyFOCOn β δ σ r (ramseyOptimalK β δ r k₀) (ramseyOptimalC β δ r k₀)
        (ramseyOptimalLam β δ r k₀) (Ici 0) ∧
      ∀ t ∈ Ici 0,
        ramseyFirstIntegral β δ σ t (ramseyOptimalK β δ r k₀ t) (ramseyOptimalC β δ r k₀ t) = 0 :=
  ⟨fun _ ht ↦
    (ramseyOptimal_foc_at_of_base_pos hβ0 hβ1 hδ hr hσ
      (ramseyOptimalBase_pos hβ0 hβ1 hδ hr hk₀ ht)).1,
   fun _ ht ↦
    (ramseyOptimal_foc_at_of_base_pos hβ0 hβ1 hδ hr hσ
      (ramseyOptimalBase_pos hβ0 hβ1 hδ hr hk₀ ht)).2⟩

/-- Uniqueness of the closed-form Ramsey capital path: any positive continuous function `k` on
`Set.Ici 0`, differentiable on `(0, ∞)`, solving `k'(t) + δ k(t) = (β * δ / (r + δ)) k(t)^β` on
`(0, ∞)` with `k(0) = k₀` equals `ramseyOptimalK β δ r k₀` on `Set.Ici 0`. -/
theorem ramseyOptimalK_unique
    {β δ r k₀ : ℝ} {k : ℝ → ℝ}
    (hβ1 : β < 1) (hk₀ : 0 < k₀)
    (hk_cont : ContinuousOn k (Ici 0))
    (hk_diff : ∀ t ∈ Ioi 0, DifferentiableAt ℝ k t)
    (hk_pos : ∀ t ∈ Ici 0, 0 < k t)
    (hk_ode : ∀ t ∈ Ioi 0, deriv k t + δ * k t = (β * δ / (r + δ)) * k t ^ β)
    (hk0 : k 0 = k₀) :
    ∀ t ∈ Ici 0, k t = ramseyOptimalK β δ r k₀ t := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.ne'
  intro t ht
  rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
  · rw [hk0, ramseyOptimalK_zero hβ1 hk₀]
  · let g : ℝ → ℝ := fun s ↦
      (k s ^ (1 - β) - β / (r + δ)) * Real.exp ((1 - β) * δ * s)
    have hg_cont : ContinuousOn g (Icc 0 t) := by
      have hsub : Icc 0 t ⊆ Ici 0 := Icc_subset_Ici_self
      have hk_rpow : ContinuousOn (fun s ↦ k s ^ (1 - β)) (Icc 0 t) :=
        (hk_cont.mono hsub).rpow_const fun s hs ↦ Or.inl (hk_pos s (hsub hs)).ne'
      have hexp_c : ContinuousOn (fun s ↦ Real.exp ((1 - β) * δ * s)) (Icc 0 t) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      exact (hk_rpow.sub continuousOn_const).mul hexp_c
    have hg_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt g 0 s := by
      intro s hs
      have hs_pos : s ∈ Ioi 0 := hs.1
      have hks_pos : 0 < k s := hk_pos s (le_of_lt hs.1)
      have hd_pow : HasDerivAt (fun u ↦ k u ^ (1 - β) - β / (r + δ))
          (deriv k s * (1 - β) * k s ^ (-β)) s := by
        have hr := (hk_diff s hs_pos).hasDerivAt.rpow_const (p := 1 - β) (Or.inl hks_pos.ne')
        have hexp : 1 - β - 1 = -β := by ring
        rw [hexp] at hr
        simpa using hr.sub_const (β / (r + δ))
      have hd_exp : HasDerivAt (fun u ↦ Real.exp ((1 - β) * δ * u))
          ((1 - β) * δ * Real.exp ((1 - β) * δ * s)) s :=
        hasDerivAt_exp_const_mul ((1 - β) * δ) s
      refine (hd_pow.mul hd_exp).congr_deriv ?_
      have hk1 : k s ^ (-β) * k s = k s ^ (1 - β) := by
        calc k s ^ (-β) * k s = k s ^ (-β) * k s ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = k s ^ (-β + 1) := (Real.rpow_add hks_pos (-β) 1).symm
          _ = k s ^ (1 - β) := by congr 1; ring
      have hk2 : k s ^ (-β) * k s ^ β = 1 := by
        rw [← Real.rpow_add hks_pos]; simp
      have hode_s : deriv k s = (β * δ / (r + δ)) * k s ^ β - δ * k s := by
        linarith [hk_ode s hs_pos]
      rw [hode_s]
      linear_combination
        (1 - β) * Real.exp ((1 - β) * δ * s) *
          ((β * δ / (r + δ)) * hk2 - δ * hk1)
    obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) ht_pos hg_cont hg_deriv
    have hg_eq : g t = g 0 := by
      rw [sub_zero, eq_comm, div_eq_zero_iff] at hslope
      exact sub_eq_zero.mp (hslope.resolve_right ht_pos.ne')
    dsimp only [g] at hg_eq
    rw [hk0, mul_zero, Real.exp_zero, mul_one] at hg_eq
    have hexp_cancel : Real.exp ((1 - β) * δ * t) * Real.exp (-(1 - β) * δ * t) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hk_pow_eq : k t ^ (1 - β) = ramseyOptimalBase β δ r k₀ t := by
      rw [ramseyOptimalBase_apply]
      calc
        k t ^ (1 - β) = β / (r + δ) +
            ((k t ^ (1 - β) - β / (r + δ)) * Real.exp ((1 - β) * δ * t)) *
              Real.exp (-(1 - β) * δ * t) := by
          linear_combination -(k t ^ (1 - β) - β / (r + δ)) * hexp_cancel
        _ = β / (r + δ) + (k₀ ^ (1 - β) - β / (r + δ)) * Real.exp (-(1 - β) * δ * t) := by
          rw [hg_eq]
    calc
      k t = (k t ^ (1 - β)) ^ (1 / (1 - β)) := by
        rw [← Real.rpow_mul (hk_pos t ht).le, mul_one_div_cancel h1β, Real.rpow_one]
      _ = ramseyOptimalK β δ r k₀ t := by rw [hk_pow_eq, ramseyOptimalK_apply]; rfl

/-- Transversality of the closed-form Barro–Sala-i-Martin trajectory:
`lim_{t → ∞} e^{-r t} λ(t) k(t) = 0` for `0 < β < 1`, `0 < δ`, `0 < r`, and `0 < k₀`. -/
theorem ramseyOptimal_isTransversal
    {β δ r k₀ : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ) (hr : 0 < r) :
    IsRamseyTransversal r (ramseyOptimalLam β δ r k₀) (ramseyOptimalK β δ r k₀) := by
  rw [isRamseyTransversal_iff]
  have hrδ_pos : 0 < r + δ := by linarith
  have hα_pos : 0 < β / (r + δ) := div_pos hβ0 hrδ_pos
  have hrate_pos : 0 < (1 - β) * δ := mul_pos (by linarith) hδ
  have hexp_decay : Tendsto (fun t ↦ Real.exp (-(1 - β) * δ * t)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t ↦ -(1 - β) * δ * t) atTop atBot := by
      have h1 : Tendsto (fun t ↦ (1 - β) * δ * t) atTop atTop :=
        Filter.Tendsto.const_mul_atTop hrate_pos tendsto_id
      have hneg := tendsto_neg_atTop_atBot.comp h1
      exact hneg.congr fun t ↦ by dsimp; ring
    exact Real.tendsto_exp_atBot.comp hlin
  have hu_lim : Tendsto (ramseyOptimalBase β δ r k₀) atTop (𝓝 (β / (r + δ))) := by
    simpa [ramseyOptimalBase_def] using
      tendsto_const_nhds.add (hexp_decay.const_mul (k₀ ^ (1 - β) - β / (r + δ)))
  let kStar := (β / (r + δ)) ^ (1 / (1 - β))
  have hkStar_pos : 0 < kStar := Real.rpow_pos_of_pos hα_pos (1 / (1 - β))
  have hk_lim : Tendsto (ramseyOptimalK β δ r k₀) atTop (𝓝 kStar) :=
    (continuousAt_id.rpow_const (Or.inl hα_pos.ne')).tendsto.comp hu_lim
  have hκ_pos : 0 < 1 - β * δ / (r + δ) := by
    rw [sub_pos, div_lt_one hrδ_pos]; nlinarith
  let cStar := (1 - β * δ / (r + δ)) * kStar ^ β
  have hcStar_pos : 0 < cStar := mul_pos hκ_pos (Real.rpow_pos_of_pos hkStar_pos β)
  have hc_lim : Tendsto (ramseyOptimalC β δ r k₀) atTop (𝓝 cStar) :=
    (((continuousAt_id.rpow_const (Or.inl hkStar_pos.ne')).tendsto.comp hk_lim).const_mul
      (1 - β * δ / (r + δ)))
  let σ := (r + δ) / (β * δ)
  let lamStar := (1 - σ) * cStar ^ (-σ)
  have hlam_lim : Tendsto (ramseyOptimalLam β δ r k₀) atTop (𝓝 lamStar) :=
    (((continuousAt_id.rpow_const (Or.inl hcStar_pos.ne')).tendsto.comp hc_lim).const_mul (1 - σ))
  have hexp_r : Tendsto (fun t ↦ Real.exp (-r * t)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t ↦ -r * t) atTop atBot := by
      have h1 : Tendsto (fun t ↦ r * t) atTop atTop :=
        Filter.Tendsto.const_mul_atTop hr tendsto_id
      have hneg := tendsto_neg_atTop_atBot.comp h1
      exact hneg.congr fun t ↦ by dsimp; ring
    exact Real.tendsto_exp_atBot.comp hlin
  simpa using (hexp_r.mul hlam_lim).mul hk_lim

/-- Rescaled consumption variable `S(t) = c(t) e^{β δ t}` reducing the nonzero-`A₁` Ramsey system
to a separable first-order quadrature. -/
noncomputable def ramseyQuadratureS (β δ : ℝ) (c : ℝ → ℝ) (t : ℝ) : ℝ :=
  c t * Real.exp (β * δ * t)

theorem ramseyQuadratureS_def (β δ : ℝ) (c : ℝ → ℝ) :
    ramseyQuadratureS β δ c = fun t ↦ c t * Real.exp (β * δ * t) := rfl

@[simp, grind =]
theorem ramseyQuadratureS_apply (β δ : ℝ) (c : ℝ → ℝ) (t : ℝ) :
    ramseyQuadratureS β δ c t = c t * Real.exp (β * δ * t) := rfl

/-- Positivity and exponential identity of the `S`-bracket along any positive state-consumption
pair with `ramseyFirstIntegral β δ σ t k c = A₁`. -/
theorem ramsey_quadrature_bracket_pos
    {β δ σ A₁ : ℝ} {k c : ℝ → ℝ} {t : ℝ}
    (hβ : 0 < β) (hσ1 : σ ≠ 1) (hk : 0 < k t) (hc : 0 < c t)
    (hI : ramseyFirstIntegral β δ σ t (k t) (c t) = A₁) :
    let S := ramseyQuadratureS β δ c
    (A₁ / (σ - 1)) * S t ^ σ + (σ / (σ - 1)) * S t =
        Real.exp (β * δ * t) *
          ((A₁ / (σ - 1)) * c t ^ σ * Real.exp (δ * β * (σ - 1) * t) +
            (σ / (σ - 1)) * c t) ∧
      0 < (A₁ / (σ - 1)) * S t ^ σ + (σ / (σ - 1)) * S t := by
  obtain ⟨hw_pos, _, _⟩ := ramsey_capital_of_firstIntegral hβ hσ1 hk hc hI
  dsimp only
  have hS_pow : (c t * Real.exp (β * δ * t)) ^ σ =
      c t ^ σ * Real.exp (β * δ * σ * t) := by
    rw [Real.mul_rpow hc.le (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2; ring
  have hexp_prod : Real.exp (β * δ * t) * Real.exp (δ * β * (σ - 1) * t) =
      Real.exp (β * δ * σ * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hid : (A₁ / (σ - 1)) * ramseyQuadratureS β δ c t ^ σ +
      (σ / (σ - 1)) * ramseyQuadratureS β δ c t =
      Real.exp (β * δ * t) *
        ((A₁ / (σ - 1)) * c t ^ σ * Real.exp (δ * β * (σ - 1) * t) +
          (σ / (σ - 1)) * c t) := by
    rw [ramseyQuadratureS_apply, hS_pow]
    linear_combination -(A₁ / (σ - 1)) * c t ^ σ * hexp_prod
  exact ⟨hid, hid ▸ mul_pos (Real.exp_pos _) hw_pos⟩

/-- Differential equation for `S(t) = c(t) e^{β δ t}` along any positive Ramsey trajectory on the
level set `ramseyFirstIntegral = A₁` under `σ = (r + δ) / (β * δ)`. -/
theorem ramsey_hasDerivAt_quadratureS
    {β δ r σ A₁ : ℝ} {k c lam : ℝ → ℝ} {t : ℝ}
    (hβ : 0 < β) (hδ : δ ≠ 0) (hσ0 : σ ≠ 0) (hσ1 : σ ≠ 1)
    (hσ : σ = (r + δ) / (β * δ))
    (hc_diff : DifferentiableAt ℝ c t)
    (hlam_eq : ∀ᶠ s in 𝓝 t, lam s = (1 - σ) * c s ^ (-σ))
    (hfoc : IsRamseyFOCAt β δ σ r k c lam t)
    (hI : ramseyFirstIntegral β δ σ t (k t) (c t) = A₁) :
    HasDerivAt (ramseyQuadratureS β δ c)
      ((β / σ) * c t * Real.exp (δ * β * t) *
        ((A₁ / (σ - 1)) * c t ^ σ * Real.exp (δ * β * (σ - 1) * t) +
          (σ / (σ - 1)) * c t) ^ (1 - 1 / β)) t := by
  have hk_pos : 0 < k t := hfoc.1
  have hc_pos : 0 < c t := hfoc.2.1
  have hcon := ramsey_consumption_growth_of_focAt hσ0 hσ1 hc_diff hlam_eq hfoc
  obtain ⟨_, _, hk_beta⟩ := ramsey_capital_of_firstIntegral hβ hσ1 hk_pos hc_pos hI
  have hrδ : δ + r = σ * β * δ := by rw [hσ]; field_simp [hβ.ne', hδ]; ring
  have hdc : deriv c t + β * δ * c t = (β / σ) * c t * k t ^ (β - 1) := by
    have hc_ne : c t ≠ 0 := hc_pos.ne'
    have h1 : deriv c t = ((β / σ) * k t ^ (β - 1) - (1 / σ) * (δ + r)) * c t :=
      (div_eq_iff hc_ne).mp hcon
    rw [h1, hrδ]
    field_simp [hσ0]
    ring
  have hk_pow : ((A₁ / (σ - 1)) * c t ^ σ * Real.exp (δ * β * (σ - 1) * t) +
      (σ / (σ - 1)) * c t) ^ (1 - 1 / β) = k t ^ (β - 1) := by
    rw [← hk_beta, ← Real.rpow_mul hk_pos.le]
    congr 1; field_simp [hβ.ne']
  have hd_exp : HasDerivAt (fun s ↦ Real.exp (β * δ * s))
      (β * δ * Real.exp (β * δ * t)) t :=
    hasDerivAt_exp_const_mul (β * δ) t
  have hdS := hc_diff.hasDerivAt.mul hd_exp
  refine hdS.congr_deriv ?_
  have hexp_comm : Real.exp (β * δ * t) = Real.exp (δ * β * t) := by ring_nf
  rw [hk_pow, ← hexp_comm]
  linear_combination Real.exp (β * δ * t) * hdc

/-- Pointwise separated differential form of the `S`-quadrature equation:
`S'(τ) / (S(τ) [(A₁ / (σ - 1)) S(τ)^σ + (σ / (σ - 1)) S(τ)]^{1 - 1 / β}) = (β / σ) e^{δ (1 - β) τ}`.
-/
theorem ramsey_quadrature_separated_eq
    {β δ r σ A₁ : ℝ} {k c lam : ℝ → ℝ} {τ : ℝ}
    (hβ : 0 < β) (hδ : δ ≠ 0) (hσ0 : σ ≠ 0) (hσ1 : σ ≠ 1)
    (hσ : σ = (r + δ) / (β * δ))
    (hc_diff : DifferentiableAt ℝ c τ)
    (hlam_eq : ∀ᶠ s in 𝓝 τ, lam s = (1 - σ) * c s ^ (-σ))
    (hfoc : IsRamseyFOCAt β δ σ r k c lam τ)
    (hI : ramseyFirstIntegral β δ σ τ (k τ) (c τ) = A₁) :
    let S := ramseyQuadratureS β δ c
    deriv S τ /
        (S τ * ((A₁ / (σ - 1)) * S τ ^ σ + (σ / (σ - 1)) * S τ) ^ (1 - 1 / β)) =
      (β / σ) * Real.exp (δ * (1 - β) * τ) := by
  have hk_pos : 0 < k τ := hfoc.1
  have hc_pos : 0 < c τ := hfoc.2.1
  have hdS := ramsey_hasDerivAt_quadratureS hβ hδ hσ0 hσ1 hσ hc_diff hlam_eq hfoc hI
  obtain ⟨hw_pos, _, _⟩ := ramsey_capital_of_firstIntegral hβ hσ1 hk_pos hc_pos hI
  obtain ⟨hbr_eq, _⟩ := ramsey_quadrature_bracket_pos hβ hσ1 hk_pos hc_pos hI
  dsimp only at hbr_eq ⊢
  rw [hdS.deriv, hbr_eq, Real.mul_rpow (Real.exp_pos _).le hw_pos.le, ← Real.exp_mul]
  have hexp_exponent : β * δ * τ * (1 - 1 / β) = -(δ * (1 - β) * τ) := by
    field_simp [hβ.ne']; ring
  rw [hexp_exponent, Real.exp_neg, ramseyQuadratureS_apply]
  set W := ((A₁ / (σ - 1)) * c τ ^ σ * Real.exp (δ * β * (σ - 1) * τ) +
    (σ / (σ - 1)) * c τ) ^ (1 - 1 / β)
  have hw_pow_ne : W ≠ 0 := (Real.rpow_pos_of_pos hw_pos (1 - 1 / β)).ne'
  have hc_ne : c τ ≠ 0 := hc_pos.ne'
  have hexp1_ne : Real.exp (β * δ * τ) ≠ 0 := (Real.exp_pos _).ne'
  have hexp2_ne : Real.exp (δ * (1 - β) * τ) ≠ 0 := (Real.exp_pos _).ne'
  have hexp_comm : Real.exp (δ * β * τ) = Real.exp (β * δ * τ) := by ring_nf
  rw [hexp_comm]
  field_simp [hc_ne, hexp1_ne, hexp2_ne, hw_pow_ne, hσ0]

/-- Definite-integral quadrature identity on `[0, t]` reducing the general Ramsey consumption-state
system to quadratures. -/
theorem ramsey_quadrature_intervalIntegral
    {β δ r σ A₁ t : ℝ} {k c lam : ℝ → ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : δ ≠ 0) (hσ0 : σ ≠ 0) (hσ1 : σ ≠ 1)
    (hσ : σ = (r + δ) / (β * δ))
    (hc_diff : ∀ τ ∈ uIcc 0 t, DifferentiableAt ℝ c τ)
    (hlam_eq : ∀ τ ∈ uIcc 0 t, ∀ᶠ s in 𝓝 τ, lam s = (1 - σ) * c s ^ (-σ))
    (hfoc : IsRamseyFOCOn β δ σ r k c lam (uIcc 0 t))
    (hI : ∀ τ ∈ uIcc 0 t, ramseyFirstIntegral β δ σ τ (k τ) (c τ) = A₁) :
    let S := ramseyQuadratureS β δ c
    (∫ τ in 0..t,
        deriv S τ /
          (S τ * ((A₁ / (σ - 1)) * S τ ^ σ + (σ / (σ - 1)) * S τ) ^ (1 - 1 / β))) =
      (β / (σ * δ * (1 - β))) * (Real.exp (δ * (1 - β) * t) - 1) := by
  dsimp only
  have hcongr : EqOn
      (fun τ ↦ deriv (ramseyQuadratureS β δ c) τ /
        (ramseyQuadratureS β δ c τ *
          ((A₁ / (σ - 1)) * ramseyQuadratureS β δ c τ ^ σ +
            (σ / (σ - 1)) * ramseyQuadratureS β δ c τ) ^ (1 - 1 / β)))
      (fun τ ↦ (β / σ) * Real.exp (δ * (1 - β) * τ)) (uIcc 0 t) :=
    fun τ hτ ↦ ramsey_quadrature_separated_eq hβ0 hδ hσ0 hσ1 hσ
      (hc_diff τ hτ) (hlam_eq τ hτ) (hfoc τ hτ) (hI τ hτ)
  rw [intervalIntegral.integral_congr hcongr]
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.ne'
  let F : ℝ → ℝ := fun τ ↦ (β / (σ * δ * (1 - β))) * Real.exp (δ * (1 - β) * τ)
  have hF_deriv : ∀ τ ∈ uIcc 0 t, HasDerivAt F ((β / σ) * Real.exp (δ * (1 - β) * τ)) τ := by
    intro τ _
    have hd := (hasDerivAt_exp_const_mul (δ * (1 - β)) τ).const_mul (β / (σ * δ * (1 - β)))
    refine hd.congr_deriv ?_
    field_simp [hσ0, hδ, h1β]
  have hint : IntervalIntegrable (fun τ ↦ (β / σ) * Real.exp (δ * (1 - β) * τ)) volume 0 t :=
    (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint]
  dsimp only [F]
  rw [mul_zero, Real.exp_zero]
  ring

/-- Concrete non-vacuity benchmark `(β, δ, r, σ, k₀) = (2/5, 1/20, 3/100, 4, 2)` simultaneously
inhabiting all parameter restrictions, partial Hamiltonian operator hypotheses, closed-form
optimality conditions, first-integral conservation, and transversality. -/
theorem ramsey_benchmark_witness :
    let β : ℝ := 2 / 5
    let δ : ℝ := 1 / 20
    let r : ℝ := 3 / 100
    let σ : ℝ := 4
    let k₀ : ℝ := 2
    0 < β ∧ β < 1 ∧ 0 < δ ∧ 0 < r ∧ 0 < k₀ ∧
      σ = (r + δ) / (β * δ) ∧
      β * σ = 8 / 5 ∧ β * σ ≠ 1 ∧
      σ ∉ ({0, 1, 2, -1} : Set ℝ) ∧
      (ramseyPhaseDomain σ).Nonempty ∧
      IsPartialHamiltonianOperatorOn (ramseyGenerator β δ σ)
        (scalarPhaseFun (ramseyReducedH β δ σ))
        (scalarForce (fun _ _ l ↦ r * l)) (ramseyPhaseDomain σ) ∧
      ramseyOptimalK β δ r k₀ 0 = 2 ∧
      IsRamseyFOCOn β δ σ r (ramseyOptimalK β δ r k₀) (ramseyOptimalC β δ r k₀)
        (ramseyOptimalLam β δ r k₀) (Ici 0) ∧
      (∀ t ∈ Ici 0,
        ramseyFirstIntegral β δ σ t
          (ramseyOptimalK β δ r k₀ t) (ramseyOptimalC β δ r k₀ t) = 0) ∧
      IsRamseyTransversal r (ramseyOptimalLam β δ r k₀) (ramseyOptimalK β δ r k₀) := by
  dsimp only
  have hβ0 : (0 : ℝ) < 2 / 5 := by norm_num
  have hβ1 : (2 / 5 : ℝ) < 1 := by norm_num
  have hδ : (0 : ℝ) < 1 / 20 := by norm_num
  have hr : (0 : ℝ) < 3 / 100 := by norm_num
  have hk₀ : (0 : ℝ) < 2 := by norm_num
  have hσ : (4 : ℝ) = (3 / 100 + 1 / 20) / ((2 / 5) * (1 / 20)) := by norm_num
  have hσ_set : (4 : ℝ) ∉ ({0, 1, 2, -1} : Set ℝ) := by simp; norm_num
  obtain ⟨hfoc, hI0⟩ := ramseyOptimal_satisfies_focs hβ0 hβ1 hδ hr hk₀ hσ
  refine ⟨hβ0, hβ1, hδ, hr, hk₀, hσ, by norm_num, by norm_num, hσ_set,
    (ramseyPhaseDomain_nonempty_iff 4).mpr (by norm_num),
    ramseyGenerator_isPartialHamiltonianOperatorOn hβ0 hβ1 hδ hr hσ,
    ramseyOptimalK_zero hβ1 hk₀, hfoc, hI0,
    ramseyOptimal_isTransversal hβ0 hβ1 hδ hr⟩

end RamseySolutionsAndQuadrature

end Papers.arxiv_1306_2740
