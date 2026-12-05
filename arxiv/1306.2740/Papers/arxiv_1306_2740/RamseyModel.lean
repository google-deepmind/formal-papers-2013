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

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Papers.arxiv_1306_2740.PartialHamiltonian

/-!
# Ramsey Neoclassical Growth Model: Hamiltonian Setup & Parameter Classification

This module formalizes the first half of Section 4.1 (`\subsection{Ramsey neoclassical model with
CRRA utility function}`) of R. Naz, F. M. Mahomed, and Azam Chaudhry, *"A Partial Hamiltonian
Approach for Current Value Hamiltonian Systems"* (`arXiv:1306.2740v1`), in Lean with standard
axioms. Closed-form trajectories, conserved first integrals, transversality, reduction to
quadratures, and the concrete benchmark witness are formalized in `RamseySolutions`.

## Main declarations

- `ramseyControlH`, `ramsey_pontryagin_focs_iff`, `IsRamseyFOCAt`, `IsRamseyFOCOn`,
  `IsRamseyTransversal`, `ramsey_consumption_growth`: control-dependent Ramsey Hamiltonian,
  Pontryagin optimality conditions, transversality predicate, and Keynes–Ramsey Euler equation.
- `ramseyFeedbackC`, `ramseyReducedH`, `ramseyPhaseDomain`, `isOpen_ramseyPhaseDomain`,
  `contDiffOn_ramseyReducedH`, `ramsey_isCurrentValueHamiltonSolOn_iff_focOn`: feedback control,
  smooth reduced phase-space Hamiltonian on its open half-space domain, and phase-flow equivalence.
- `ramsey_satisfiesPartialHamiltonianEqAt_iff_costate`,
  `ramsey_satisfiesPartialHamiltonianEqAt_iff_consumption`,
  `ramsey_consumption_determining_of_separated`, `ramsey_separated_of_consumption_determining`,
  `ramsey_spatial_integration_iff`, `ramsey_state_separation_iff_odes`,
  `ramsey_odes_polynomial_identity`, `ramsey_odes_iff_parameter_restriction`: determining equation,
  power separation in `c` and `k`, coefficient ODE system, and exact algebraic characterization of
  the parameter restriction `σ = (r + δ) / (β * δ)`.

## Source correspondence

- Equations `(e1)`–`(e6)`, `(trans)`, and `(con)`: `ramseyControlH`, `ramsey_pontryagin_focs_iff`,
  `IsRamseyFOCAt`, `IsRamseyTransversal`, `ramsey_consumption_growth`, `ramseyReducedH`.
- Equations `(e7)`–`(e12)`: `ramsey_satisfiesPartialHamiltonianEqAt_iff_costate`,
  `ramsey_satisfiesPartialHamiltonianEqAt_iff_consumption`,
  `ramsey_consumption_determining_of_separated`, `ramsey_separated_of_consumption_determining`,
  `ramsey_consumption_determining_iff_separated`.
- Equations `(e13)`–`(e17)` and `(ee17)`: `ramsey_spatial_integration_iff`,
  `ramsey_state_separation_iff_odes`, `ramsey_odes_polynomial_identity`,
  `ramsey_odes_iff_parameter_restriction`, `ramsey_eta_of_parameter_restriction`.
- Equations `(e18)`–`(e32)`: formalized in `RamseySolutions`.
-/

@[expose] public section

open Filter Interval MeasureTheory Metric Set Topology
open scoped ContDiff

namespace Papers.arxiv_1306_2740

/-! ### 1. Ramsey CRRA Hamiltonian, Pontryagin FOCs, Euler equation & reduced phase space -/

section RamseySetup

/-- Control-dependent current-value Hamiltonian
`H(t, k, λ, c) = c ^ (1 - σ) + λ * (k ^ β - δ * k - c)` for the Ramsey neoclassical growth model
with CRRA utility. -/
noncomputable def ramseyControlH (β δ σ : ℝ) (_t k lam c : ℝ) : ℝ :=
  c ^ (1 - σ) + lam * (k ^ β - δ * k - c)

theorem ramseyControlH_def (β δ σ : ℝ) :
    ramseyControlH β δ σ = fun _t k lam c ↦ c ^ (1 - σ) + lam * (k ^ β - δ * k - c) := rfl

@[simp, grind =]
theorem ramseyControlH_apply (β δ σ t k lam c : ℝ) :
    ramseyControlH β δ σ t k lam c = c ^ (1 - σ) + lam * (k ^ β - δ * k - c) := rfl

/-- Derivative of `ramseyControlH` with respect to consumption `c` on the positive half-line
`0 < c`. -/
theorem ramsey_hasDerivAt_controlH_c {β δ σ t k lam c : ℝ} (hc : 0 < c) :
    HasDerivAt (ramseyControlH β δ σ t k lam) ((1 - σ) * c ^ (-σ) - lam) c := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (1 - σ)) ((1 - σ) * c ^ (-σ)) c := by
    have hr := Real.hasDerivAt_rpow_const (x := c) (p := 1 - σ) (Or.inl hc.ne')
    have hexp : 1 - σ - 1 = -σ := by ring
    rwa [hexp] at hr
  have h2 : HasDerivAt (fun x : ℝ ↦ lam * (k ^ β - δ * k - x)) (-lam) c := by
    simpa using ((hasDerivAt_const c (k ^ β - δ * k)).sub (hasDerivAt_id c)).const_mul lam
  exact h1.add h2

/-- Partial derivative `∂H / ∂c` of `ramseyControlH` at `0 < c`. -/
theorem ramsey_deriv_controlH_c {β δ σ t k lam c : ℝ} (hc : 0 < c) :
    deriv (ramseyControlH β δ σ t k lam) c = (1 - σ) * c ^ (-σ) - lam :=
  (ramsey_hasDerivAt_controlH_c hc).deriv

/-- Pontryagin control stationarity `∂H / ∂c = 0` at `0 < c` is equivalent to
`λ = (1 - σ) * c ^ (-σ)`. -/
theorem ramsey_deriv_controlH_c_eq_zero_iff {β δ σ t k lam c : ℝ} (hc : 0 < c) :
    deriv (ramseyControlH β δ σ t k lam) c = 0 ↔ lam = (1 - σ) * c ^ (-σ) := by
  rw [ramsey_deriv_controlH_c hc, sub_eq_zero, eq_comm]

/-- Derivative of `ramseyControlH` with respect to the costate `λ`. -/
theorem ramsey_hasDerivAt_controlH_lam (β δ σ t k lam c : ℝ) :
    HasDerivAt (fun l ↦ ramseyControlH β δ σ t k l c) (k ^ β - δ * k - c) lam := by
  have hlin : HasDerivAt (fun l : ℝ ↦ l * (k ^ β - δ * k - c)) (k ^ β - δ * k - c) lam := by
    simpa using (hasDerivAt_id lam).mul_const (k ^ β - δ * k - c)
  exact ((hasDerivAt_const lam (c ^ (1 - σ))).add hlin).congr_deriv (zero_add _)

/-- Partial derivative `∂H / ∂λ` of `ramseyControlH`. -/
theorem ramsey_deriv_controlH_lam (β δ σ t k lam c : ℝ) :
    deriv (fun l ↦ ramseyControlH β δ σ t k l c) lam = k ^ β - δ * k - c :=
  (ramsey_hasDerivAt_controlH_lam β δ σ t k lam c).deriv

/-- Derivative of `ramseyControlH` with respect to capital `k` on `0 < k`. -/
theorem ramsey_hasDerivAt_controlH_k {β δ σ t k lam c : ℝ} (hk : 0 < k) :
    HasDerivAt (fun x ↦ ramseyControlH β δ σ t x lam c)
      (lam * (β * k ^ (β - 1) - δ)) k := by
  have hk1 : HasDerivAt (fun x : ℝ ↦ x ^ β) (β * k ^ (β - 1)) k :=
    Real.hasDerivAt_rpow_const (Or.inl hk.ne')
  have hk2 : HasDerivAt (fun x : ℝ ↦ δ * x) δ k := by
    simpa using (hasDerivAt_id k).const_mul δ
  have hinner : HasDerivAt (fun x : ℝ ↦ x ^ β - δ * x - c) (β * k ^ (β - 1) - δ) k := by
    simpa using (hk1.sub hk2).sub_const c
  exact ((hasDerivAt_const k (c ^ (1 - σ))).add (hinner.const_mul lam)).congr_deriv (zero_add _)

/-- Partial derivative `∂H / ∂k` of `ramseyControlH` at `0 < k`. -/
theorem ramsey_deriv_controlH_k {β δ σ t k lam c : ℝ} (hk : 0 < k) :
    deriv (fun x ↦ ramseyControlH β δ σ t x lam c) k = lam * (β * k ^ (β - 1) - δ) :=
  (ramsey_hasDerivAt_controlH_k hk).deriv

/-- Pointwise first-order optimality conditions for `(k, c, λ)` in the Ramsey model on the
positive state-consumption orthant `0 < k t`, `0 < c t`. -/
def IsRamseyFOCAt (β δ σ r : ℝ) (k c lam : ℝ → ℝ) (t : ℝ) : Prop :=
  0 < k t ∧ 0 < c t ∧
    lam t = (1 - σ) * c t ^ (-σ) ∧
    HasDerivAt k (k t ^ β - δ * k t - c t) t ∧
    HasDerivAt lam (-lam t * (β * k t ^ (β - 1) - δ) + lam t * r) t

theorem isRamseyFOCAt_def (β δ σ r : ℝ) (k c lam : ℝ → ℝ) (t : ℝ) :
    IsRamseyFOCAt β δ σ r k c lam t ↔
      0 < k t ∧ 0 < c t ∧
        lam t = (1 - σ) * c t ^ (-σ) ∧
        HasDerivAt k (k t ^ β - δ * k t - c t) t ∧
        HasDerivAt lam (-lam t * (β * k t ^ (β - 1) - δ) + lam t * r) t := Iff.rfl

/-- Trajectory-level first-order optimality conditions of the Ramsey model on a time set `J`. -/
def IsRamseyFOCOn (β δ σ r : ℝ) (k c lam : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, IsRamseyFOCAt β δ σ r k c lam t

theorem isRamseyFOCOn_def (β δ σ r : ℝ) (k c lam : ℝ → ℝ) (J : Set ℝ) :
    IsRamseyFOCOn β δ σ r k c lam J ↔ ∀ t ∈ J, IsRamseyFOCAt β δ σ r k c lam t := Iff.rfl

/-- Equivalence between the Pontryagin current-value Hamiltonian conditions
`∂H / ∂c = 0`, `k' = ∂H / ∂λ`, `λ' = -∂H / ∂k + r * λ` and the explicit Ramsey optimality system
for `0 < k t` and `0 < c t`. -/
theorem ramsey_pontryagin_focs_iff {β δ σ r : ℝ} {k c lam : ℝ → ℝ} {t : ℝ}
    (hk : 0 < k t) (hc : 0 < c t) :
    (deriv (ramseyControlH β δ σ t (k t) (lam t)) (c t) = 0 ∧
      HasDerivAt k (deriv (fun l ↦ ramseyControlH β δ σ t (k t) l (c t)) (lam t)) t ∧
      HasDerivAt lam
        (-deriv (fun x ↦ ramseyControlH β δ σ t x (lam t) (c t)) (k t) + r * lam t) t) ↔
    (lam t = (1 - σ) * c t ^ (-σ) ∧
      HasDerivAt k (k t ^ β - δ * k t - c t) t ∧
      HasDerivAt lam (-lam t * (β * k t ^ (β - 1) - δ) + lam t * r) t) := by
  rw [ramsey_deriv_controlH_c_eq_zero_iff hc, ramsey_deriv_controlH_lam,
    ramsey_deriv_controlH_k hk]
  have hcostate :
      - (lam t * (β * k t ^ (β - 1) - δ)) + r * lam t =
        -lam t * (β * k t ^ (β - 1) - δ) + lam t * r := by ring
  rw [hcostate]

/-- Transversality condition `lim_{t → ∞} e^{-r t} λ(t) k(t) = 0` for the discounted Ramsey
problem. -/
def IsRamseyTransversal (r : ℝ) (lam k : ℝ → ℝ) : Prop :=
  Tendsto (fun t ↦ Real.exp (-r * t) * lam t * k t) atTop (𝓝 0)

theorem isRamseyTransversal_def (r : ℝ) (lam k : ℝ → ℝ) :
    IsRamseyTransversal r lam k =
      Tendsto (fun t ↦ Real.exp (-r * t) * lam t * k t) atTop (𝓝 0) := rfl

@[simp, grind =]
theorem isRamseyTransversal_iff (r : ℝ) (lam k : ℝ → ℝ) :
    IsRamseyTransversal r lam k ↔
      Tendsto (fun t ↦ Real.exp (-r * t) * lam t * k t) atTop (𝓝 0) := Iff.rfl

/-- Keynes–Ramsey consumption Euler equation: differentiating `λ = (1 - σ) c^{-σ}` along a
positive differentiable consumption path satisfying the Pontryagin costate equation yields
`c'(t) / c(t) = (β / σ) k(t)^{β - 1} - (1 / σ) (δ + r)`. -/
theorem ramsey_consumption_growth {β δ σ r : ℝ} {k c lam : ℝ → ℝ} {t : ℝ}
    (hσ0 : σ ≠ 0) (hσ1 : σ ≠ 1) (hk : 0 < k t) (hc : 0 < c t)
    (hc_diff : DifferentiableAt ℝ c t)
    (hlam_eq : ∀ᶠ s in 𝓝 t, lam s = (1 - σ) * c s ^ (-σ))
    (hlam_deriv : HasDerivAt lam
      (-deriv (fun x ↦ ramseyControlH β δ σ t x (lam t) (c t)) (k t) + r * lam t) t) :
    deriv c t / c t = (β / σ) * k t ^ (β - 1) - (1 / σ) * (δ + r) := by
  rw [ramsey_deriv_controlH_k hk] at hlam_deriv
  have hlam_t : lam t = (1 - σ) * c t ^ (-σ) := hlam_eq.self_of_nhds
  have hrhs_deriv : HasDerivAt (fun s ↦ (1 - σ) * c s ^ (-σ))
      ((1 - σ) * (deriv c t * (-σ) * c t ^ (-σ - 1))) t :=
    (hc_diff.hasDerivAt.rpow_const (Or.inl hc.ne')).const_mul (1 - σ)
  have hlam_deriv2 : HasDerivAt lam ((1 - σ) * (deriv c t * (-σ) * c t ^ (-σ - 1))) t :=
    hrhs_deriv.congr_of_eventuallyEq hlam_eq
  have heq : (1 - σ) * (deriv c t * (-σ) * c t ^ (-σ - 1)) =
      -(lam t * (β * k t ^ (β - 1) - δ)) + r * lam t :=
    hlam_deriv2.unique hlam_deriv
  rw [hlam_t] at heq
  have hc_pow : c t ^ (-σ - 1) = c t ^ (-σ) / c t := by
    rw [sub_eq_add_neg, Real.rpow_add hc, Real.rpow_neg_one, div_eq_mul_inv]
  rw [hc_pow] at heq
  have h1σ : 1 - σ ≠ 0 := sub_ne_zero.mpr hσ1.symm
  have hcσ_ne : c t ^ (-σ) ≠ 0 := (Real.rpow_pos_of_pos hc (-σ)).ne'
  have hcancel : deriv c t * (-σ) / c t = -((β * k t ^ (β - 1) - δ) - r) := by
    apply mul_left_cancel₀ h1σ
    apply mul_right_cancel₀ hcσ_ne
    linear_combination heq
  have hc_ne : c t ≠ 0 := hc.ne'
  field_simp [hσ0, hc_ne] at hcancel ⊢
  linarith

/-- Keynes–Ramsey consumption growth rate along any trajectory satisfying `IsRamseyFOCAt` at `t`
with `λ = (1 - σ) c^{-σ}` near `t`. -/
theorem ramsey_consumption_growth_of_focAt {β δ σ r : ℝ} {k c lam : ℝ → ℝ} {t : ℝ}
    (hσ0 : σ ≠ 0) (hσ1 : σ ≠ 1) (hc_diff : DifferentiableAt ℝ c t)
    (hlam_eq : ∀ᶠ s in 𝓝 t, lam s = (1 - σ) * c s ^ (-σ))
    (hfoc : IsRamseyFOCAt β δ σ r k c lam t) :
    deriv c t / c t = (β / σ) * k t ^ (β - 1) - (1 / σ) * (δ + r) := by
  rcases hfoc with ⟨hk, hc, _, _, hlam_d⟩
  refine ramsey_consumption_growth hσ0 hσ1 hk hc hc_diff hlam_eq ?_
  rw [ramsey_deriv_controlH_k hk]
  convert hlam_d using 1
  ring

/-- Feedback consumption control `c*(λ) = (λ / (1 - σ)) ^ (-1 / σ)` solving `∂H / ∂c = 0`. -/
noncomputable def ramseyFeedbackC (σ : ℝ) (_t _k lam : ℝ) : ℝ :=
  (lam / (1 - σ)) ^ (-1 / σ)

theorem ramseyFeedbackC_def (σ : ℝ) :
    ramseyFeedbackC σ = fun _t _k lam ↦ (lam / (1 - σ)) ^ (-1 / σ) := rfl

@[simp, grind =]
theorem ramseyFeedbackC_apply (σ t k lam : ℝ) :
    ramseyFeedbackC σ t k lam = (lam / (1 - σ)) ^ (-1 / σ) := rfl

/-- Reduced phase-space current-value Hamiltonian `H*(t, k, λ) = H(t, k, λ, c*(λ))` obtained by
eliminating consumption via `ramseyFeedbackC`. -/
noncomputable def ramseyReducedH (β δ σ : ℝ) : ℝ → ℝ → ℝ → ℝ :=
  reducedControlHamiltonian (ramseyControlH β δ σ) (ramseyFeedbackC σ)

theorem ramseyReducedH_def (β δ σ : ℝ) :
    ramseyReducedH β δ σ =
      reducedControlHamiltonian (ramseyControlH β δ σ) (ramseyFeedbackC σ) := rfl

@[simp, grind =]
theorem ramseyReducedH_apply (β δ σ t k lam : ℝ) :
    ramseyReducedH β δ σ t k lam =
      ramseyFeedbackC σ t k lam ^ (1 - σ) +
        lam * (k ^ β - δ * k - ramseyFeedbackC σ t k lam) := rfl

/-- Open phase-space domain `Ω_σ = {(t, k, λ) | 0 < k ∧ 0 < λ / (1 - σ)}` on which `k > 0` and
`c*(λ) > 0` are smooth and strictly positive. -/
def ramseyPhaseDomain (σ : ℝ) : Set (ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
  {z | 0 < z.2.1 0 ∧ 0 < z.2.2 0 / (1 - σ)}

theorem ramseyPhaseDomain_def (σ : ℝ) :
    ramseyPhaseDomain σ = {z | 0 < z.2.1 0 ∧ 0 < z.2.2 0 / (1 - σ)} := rfl

@[simp, grind =]
theorem mem_ramseyPhaseDomain (σ : ℝ) (z : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    z ∈ ramseyPhaseDomain σ ↔ 0 < z.2.1 0 ∧ 0 < z.2.2 0 / (1 - σ) := Iff.rfl

/-- The phase-space domain `ramseyPhaseDomain σ` is open in `ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ)`. -/
theorem isOpen_ramseyPhaseDomain (σ : ℝ) : IsOpen (ramseyPhaseDomain σ) := by
  have hk_cont : Continuous (fun z : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ z.2.1 0) :=
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
      ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ))))).continuous
  have hlam_cont : Continuous (fun z : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ z.2.2 0 / (1 - σ)) :=
    (((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
      ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ))))).continuous).div_const (1 - σ)
  exact (isOpen_Ioi.preimage hk_cont).inter (isOpen_Ioi.preimage hlam_cont)

/-- `ramseyPhaseDomain σ` is nonempty if and only if `σ ≠ 1`. -/
theorem ramseyPhaseDomain_nonempty_iff (σ : ℝ) :
    (ramseyPhaseDomain σ).Nonempty ↔ σ ≠ 1 := by
  constructor
  · rintro ⟨z, _, hlam⟩ rfl
    simp at hlam
  · intro hσ1
    refine ⟨(0, fun _ ↦ 1, fun _ ↦ 1 - σ), ?_⟩
    have h1σ : 1 - σ ≠ 0 := sub_ne_zero.mpr hσ1.symm
    simp [ramseyPhaseDomain, div_self h1σ]

/-- Inverting `λ = (1 - σ) c^{-σ}` recovers `ramseyFeedbackC σ t k λ = c` for `0 < c`, `σ ≠ 0`,
and `σ ≠ 1`. -/
theorem ramseyFeedbackC_of_foc {σ t k lam c : ℝ} (hσ0 : σ ≠ 0) (hσ1 : σ ≠ 1) (hc : 0 < c)
    (hlam : lam = (1 - σ) * c ^ (-σ)) :
    0 < lam / (1 - σ) ∧ ramseyFeedbackC σ t k lam = c := by
  have h1σ : 1 - σ ≠ 0 := sub_ne_zero.mpr hσ1.symm
  have hquot : lam / (1 - σ) = c ^ (-σ) := by
    rw [hlam, mul_div_cancel_left₀ _ h1σ]
  refine ⟨hquot ▸ Real.rpow_pos_of_pos hc (-σ), ?_⟩
  rw [ramseyFeedbackC_apply, hquot, ← Real.rpow_mul hc.le]
  have hexp : -σ * (-1 / σ) = 1 := by field_simp [hσ0]
  rw [hexp, Real.rpow_one]

/-- On `0 < λ / (1 - σ)` with `σ ≠ 0` and `σ ≠ 1`, `ramseyFeedbackC` is strictly positive and
satisfies `λ = (1 - σ) c*(λ)^{-σ}`. -/
theorem ramsey_foc_of_feedbackC {β δ σ t k lam : ℝ} (hσ0 : σ ≠ 0) (hσ1 : σ ≠ 1)
    (hlam : 0 < lam / (1 - σ)) :
    0 < ramseyFeedbackC σ t k lam ∧
      lam = (1 - σ) * ramseyFeedbackC σ t k lam ^ (-σ) ∧
      deriv (ramseyControlH β δ σ t k lam) (ramseyFeedbackC σ t k lam) = 0 := by
  have hc_pos : 0 < ramseyFeedbackC σ t k lam := Real.rpow_pos_of_pos hlam (-1 / σ)
  have h1σ : 1 - σ ≠ 0 := sub_ne_zero.mpr hσ1.symm
  have hlam_eq : lam = (1 - σ) * ramseyFeedbackC σ t k lam ^ (-σ) := by
    rw [ramseyFeedbackC_apply, ← Real.rpow_mul hlam.le]
    have hexp : -1 / σ * -σ = 1 := by field_simp [hσ0]
    rw [hexp, Real.rpow_one, mul_div_cancel₀ _ h1σ]
  exact ⟨hc_pos, hlam_eq, (ramsey_deriv_controlH_c_eq_zero_iff hc_pos).mpr hlam_eq⟩

/-- Smoothness (`ContDiffOn ℝ n` for all `n`) of the uncurried reduced Ramsey Hamiltonian on
`ramseyPhaseDomain σ`. -/
theorem contDiffOn_ramseyReducedH_any (β δ σ : ℝ) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (uncurryPhaseFun (scalarPhaseFun (ramseyReducedH β δ σ)))
      (ramseyPhaseDomain σ) := by
  have hk : ContDiffOn ℝ n (fun z : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ z.2.1 0)
      (ramseyPhaseDomain σ) :=
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
      ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ))))).contDiff.contDiffOn
  have hlam : ContDiffOn ℝ n (fun z : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ z.2.2 0)
      (ramseyPhaseDomain σ) :=
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
      ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ))))).contDiff.contDiffOn
  have hquot : ContDiffOn ℝ n (fun z : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ z.2.2 0 / (1 - σ))
      (ramseyPhaseDomain σ) := hlam.div_const (1 - σ)
  have hc : ContDiffOn ℝ n
      (fun z : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ (z.2.2 0 / (1 - σ)) ^ (-1 / σ))
      (ramseyPhaseDomain σ) :=
    hquot.rpow_const_of_ne fun z hz ↦ hz.2.ne'
  have hc_pow : ContDiffOn ℝ n
      (fun z : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ ((z.2.2 0 / (1 - σ)) ^ (-1 / σ)) ^ (1 - σ))
      (ramseyPhaseDomain σ) :=
    hc.rpow_const_of_ne fun z hz ↦ (Real.rpow_pos_of_pos hz.2 (-1 / σ)).ne'
  have hk_pow : ContDiffOn ℝ n
      (fun z : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ (z.2.1 0) ^ β) (ramseyPhaseDomain σ) :=
    hk.rpow_const_of_ne fun z hz ↦ hz.1.ne'
  exact hc_pow.add (hlam.mul ((hk_pow.sub (contDiffOn_const.mul hk)).sub hc))

/-- The reduced Ramsey phase-space Hamiltonian is `C²` on `ramseyPhaseDomain σ`. -/
theorem contDiffOn_ramseyReducedH (β δ σ : ℝ) :
    ContDiffOn ℝ 2 (uncurryPhaseFun (scalarPhaseFun (ramseyReducedH β δ σ)))
      (ramseyPhaseDomain σ) :=
  contDiffOn_ramseyReducedH_any β δ σ 2

/-- Envelope partial derivative `∂H* / ∂t = 0` of `ramseyReducedH` on `ramseyPhaseDomain σ`. -/
theorem ramsey_deriv_reducedH_t {β δ σ t k lam : ℝ} (hσ0 : σ ≠ 0) (hσ1 : σ ≠ 1)
    (hlam : 0 < lam / (1 - σ)) :
    deriv (fun s ↦ ramseyReducedH β δ σ s k lam) t = 0 := by
  obtain ⟨hc_pos, _, hfoc⟩ := ramsey_foc_of_feedbackC (β := β) (δ := δ) (t := t) (k := k)
    hσ0 hσ1 hlam
  have hHc : DifferentiableAt ℝ
      (fun z : ℝ × ℝ ↦ ramseyControlH β δ σ z.1 k lam z.2)
      (t, ramseyFeedbackC σ t k lam) := by
    have hc_diff : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ z.2 ^ (1 - σ))
        (t, ramseyFeedbackC σ t k lam) :=
      differentiableAt_snd.rpow_const (Or.inl hc_pos.ne')
    have hlin : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ lam * (k ^ β - δ * k - z.2))
        (t, ramseyFeedbackC σ t k lam) :=
      ((differentiableAt_const _).sub differentiableAt_snd).const_mul lam
    exact hc_diff.add hlin
  have hu : DifferentiableAt ℝ (fun s ↦ ramseyFeedbackC σ s k lam) t :=
    differentiableAt_const _
  rw [ramseyReducedH_def, deriv_reducedControlHamiltonian_t hHc hu hfoc]
  simp [ramseyControlH]

/-- Envelope partial derivative `∂H* / ∂k = λ * (β * k ^ (β - 1) - δ)` of `ramseyReducedH`. -/
theorem ramsey_deriv_reducedH_k {β δ σ t k lam : ℝ} (hσ0 : σ ≠ 0) (hσ1 : σ ≠ 1)
    (hk : 0 < k) (hlam : 0 < lam / (1 - σ)) :
    deriv (fun x ↦ ramseyReducedH β δ σ t x lam) k = lam * (β * k ^ (β - 1) - δ) := by
  obtain ⟨hc_pos, _, hfoc⟩ := ramsey_foc_of_feedbackC (β := β) (δ := δ) (t := t) (k := k)
    hσ0 hσ1 hlam
  have hHc : DifferentiableAt ℝ
      (fun z : ℝ × ℝ ↦ ramseyControlH β δ σ t z.1 lam z.2)
      (k, ramseyFeedbackC σ t k lam) := by
    have hc_diff : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ z.2 ^ (1 - σ))
        (k, ramseyFeedbackC σ t k lam) :=
      differentiableAt_snd.rpow_const (Or.inl hc_pos.ne')
    have hk_diff : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ z.1 ^ β)
        (k, ramseyFeedbackC σ t k lam) :=
      differentiableAt_fst.rpow_const (Or.inl hk.ne')
    have hlin : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ lam * (z.1 ^ β - δ * z.1 - z.2))
        (k, ramseyFeedbackC σ t k lam) :=
      ((hk_diff.sub (differentiableAt_fst.const_mul δ)).sub differentiableAt_snd).const_mul lam
    exact hc_diff.add hlin
  have hu : DifferentiableAt ℝ (fun x ↦ ramseyFeedbackC σ t x lam) k :=
    differentiableAt_const _
  rw [ramseyReducedH_def, deriv_reducedControlHamiltonian_q hHc hu hfoc,
    ramsey_deriv_controlH_k hk]

/-- Envelope partial derivative `∂H* / ∂λ = k ^ β - δ * k - c*(λ)` of `ramseyReducedH`. -/
theorem ramsey_deriv_reducedH_lam {β δ σ t k lam : ℝ} (hσ0 : σ ≠ 0) (hσ1 : σ ≠ 1)
    (hlam : 0 < lam / (1 - σ)) :
    deriv (fun l ↦ ramseyReducedH β δ σ t k l) lam =
      k ^ β - δ * k - ramseyFeedbackC σ t k lam := by
  obtain ⟨hc_pos, _, hfoc⟩ := ramsey_foc_of_feedbackC (β := β) (δ := δ) (t := t) (k := k)
    hσ0 hσ1 hlam
  have hHc : DifferentiableAt ℝ
      (fun z : ℝ × ℝ ↦ ramseyControlH β δ σ t k z.1 z.2)
      (lam, ramseyFeedbackC σ t k lam) := by
    have hc_diff : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ z.2 ^ (1 - σ))
        (lam, ramseyFeedbackC σ t k lam) :=
      differentiableAt_snd.rpow_const (Or.inl hc_pos.ne')
    have hlin : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ z.1 * (k ^ β - δ * k - z.2))
        (lam, ramseyFeedbackC σ t k lam) :=
      differentiableAt_fst.mul ((differentiableAt_const _).sub differentiableAt_snd)
    exact hc_diff.add hlin
  have hu : DifferentiableAt ℝ (fun l ↦ ramseyFeedbackC σ t k l) lam :=
    ((differentiableAt_id.div_const (1 - σ)).rpow_const (Or.inl hlam.ne'))
  rw [ramseyReducedH_def, deriv_reducedControlHamiltonian_p hHc hu hfoc,
    ramsey_deriv_controlH_lam]

/-- Equivalence between current-value Hamiltonian solutions of `ramseyReducedH` inside
`ramseyPhaseDomain σ` and the Ramsey first-order optimality conditions `IsRamseyFOCOn` with
`c(t) = c*(λ(t))`. -/
theorem ramsey_isCurrentValueHamiltonSolOn_iff_focOn {β δ σ r : ℝ} {k lam : ℝ → ℝ} {J : Set ℝ}
    (hσ0 : σ ≠ 0) (hσ1 : σ ≠ 1)
    (hdom : ∀ t ∈ J, (t, scalarCurve k t, scalarCurve lam t) ∈ ramseyPhaseDomain σ) :
    IsCurrentValueHamiltonSolOn (scalarPhaseFun (ramseyReducedH β δ σ))
        (scalarForce (fun _ _ l ↦ r * l)) (scalarCurve k) (scalarCurve lam) J ↔
      IsRamseyFOCOn β δ σ r k (fun t ↦ ramseyFeedbackC σ t (k t) (lam t)) lam J := by
  rw [isCurrentValueHamiltonSolOn_scalar, isRamseyFOCOn_def]
  refine forall₂_congr fun t ht ↦ ?_
  obtain ⟨hk, hlam⟩ := hdom t ht
  change 0 < k t at hk
  change 0 < lam t / (1 - σ) at hlam
  obtain ⟨hc_pos, hlam_eq, _⟩ := ramsey_foc_of_feedbackC (β := β) (δ := δ) (t := t) (k := k t)
    hσ0 hσ1 hlam
  rw [ramsey_deriv_reducedH_lam hσ0 hσ1 hlam, ramsey_deriv_reducedH_k hσ0 hσ1 hk hlam]
  have hcostate :
      -(lam t * (β * k t ^ (β - 1) - δ)) + r * lam t =
        -lam t * (β * k t ^ (β - 1) - δ) + lam t * r := by ring
  rw [hcostate]
  constructor
  · rintro ⟨hk', hlam'⟩
    exact ⟨hk, hc_pos, hlam_eq, hk', hlam'⟩
  · rintro ⟨_, _, _, hk', hlam'⟩
    exact ⟨hk', hlam'⟩

end RamseySetup

/-! ### 2. Determining equation, power separation, ODE system & parameter restriction -/

section RamseyDeterminingEquations

/-- Linear independence of distinct real power functions `x ↦ x ^ p` on `(0, ∞)`. -/
private lemma sum_rpow_eq_zero_of_forall_pos {s : Finset ℝ} {α : ℝ → ℝ}
    (h : ∀ x > 0, ∑ p ∈ s, α p * x ^ p = 0) :
    ∀ p ∈ s, α p = 0 := by
  classical
  induction s using Finset.induction_on generalizing α with
  | empty => intro p hp; exact False.elim (Finset.notMem_empty p hp)
  | @insert q s hq ih =>
    have hstep : ∀ x > 0, ∑ p ∈ s, (α p * ((2 : ℝ) ^ p - (2 : ℝ) ^ q)) * x ^ p = 0 := by
      intro x hx
      have hx2 : (0 : ℝ) < 2 * x := by linarith
      have h1 := h x hx
      have h2 := h (2 * x) hx2
      rw [Finset.sum_insert hq] at h1 h2
      have hmul_q : (2 * x) ^ q = (2 : ℝ) ^ q * x ^ q :=
        Real.mul_rpow (by positivity) hx.le
      have hmul_s : ∑ p ∈ s, α p * (2 * x) ^ p = ∑ p ∈ s, α p * ((2 : ℝ) ^ p * x ^ p) :=
        Finset.sum_congr rfl fun p _ ↦ by rw [Real.mul_rpow (by positivity) hx.le]
      rw [hmul_q, hmul_s] at h2
      have hcomb : ∑ p ∈ s, α p * ((2 : ℝ) ^ p * x ^ p) - 2 ^ q * ∑ p ∈ s, α p * x ^ p = 0 := by
        calc ∑ p ∈ s, α p * ((2 : ℝ) ^ p * x ^ p) - 2 ^ q * ∑ p ∈ s, α p * x ^ p
            = (α q * (2 ^ q * x ^ q) + ∑ p ∈ s, α p * (2 ^ p * x ^ p)) -
                2 ^ q * (α q * x ^ q + ∑ p ∈ s, α p * x ^ p) := by ring
          _ = 0 := by rw [h2, h1]; ring
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib] at hcomb
      refine Eq.trans ?_ hcomb
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    have hs_zero : ∀ p ∈ s, α p = 0 := by
      intro p hp
      have hp0 := ih hstep p hp
      have hpq : p ≠ q := fun heq ↦ hq (heq ▸ hp)
      have h2ne : (2 : ℝ) ^ p - (2 : ℝ) ^ q ≠ 0 := by
        rw [sub_ne_zero]
        rcases lt_or_gt_of_ne hpq with hlt | hgt
        · exact (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlt).ne
        · exact (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hgt).ne'
      exact (mul_eq_zero.mp hp0).resolve_right h2ne
    have h1 := h 1 zero_lt_one
    rw [Finset.sum_insert hq] at h1
    have hs_sum : ∑ p ∈ s, α p * (1 : ℝ) ^ p = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by simp [hs_zero p hp]
    rw [hs_sum, Real.one_rpow, mul_one, add_zero] at h1
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hps
    · exact h1
    · exact hs_zero p hps

/-- Pointwise partial Hamiltonian determining equation for `ramseyReducedH` with spatial
ansatz `ξ(t, k)`, `η(t, k)`, `B(t, k)` in costate-consumption form at `λ = (1 - σ) c^{-σ}`. -/
theorem ramsey_satisfiesPartialHamiltonianEqAt_iff_costate
    {β δ σ r : ℝ} {ξ η B : ℝ → ℝ → ℝ} {ζ : ℝ → ℝ → ℝ → ℝ} {t k lam c : ℝ}
    (hσ0 : σ ≠ 0) (hσ1 : σ ≠ 1) (hk : 0 < k) (hc : 0 < c)
    (hlam : lam = (1 - σ) * c ^ (-σ)) :
    SatisfiesPartialHamiltonianEqAt
        (scalarGenerator (fun s x _ ↦ ξ s x) (fun s x _ ↦ η s x) ζ)
        (scalarPhaseFun (fun s x _ ↦ B s x))
        (scalarPhaseFun (ramseyReducedH β δ σ))
        (scalarForce (fun _ _ l ↦ r * l))
        t (fun _ ↦ k) (fun _ ↦ lam) ↔
      let kdot := k ^ β - δ * k - c
      lam * (deriv (fun s ↦ η s k) t + kdot * deriv (η t) k) -
          η t k * lam * (β * k ^ (β - 1) - δ) -
          (c ^ (1 - σ) + lam * kdot) * (deriv (fun s ↦ ξ s k) t + kdot * deriv (ξ t) k) =
        deriv (fun s ↦ B s k) t + kdot * deriv (B t) k +
          (η t k - ξ t k * kdot) * (-r * lam) := by
  obtain ⟨hlam_pos, hc_fb⟩ := ramseyFeedbackC_of_foc (t := t) (k := k) hσ0 hσ1 hc hlam
  rw [satisfiesPartialHamiltonianEqAt_scalar]
  simp only [ramsey_deriv_reducedH_t hσ0 hσ1 hlam_pos,
    ramsey_deriv_reducedH_k hσ0 hσ1 hk hlam_pos,
    ramsey_deriv_reducedH_lam hσ0 hσ1 hlam_pos, deriv_const, mul_zero, add_zero]
  simp only [ramseyReducedH_apply, hc_fb]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Pointwise partial Hamiltonian determining equation for `ramseyReducedH` with `(t, k)`-dependent
`ξ, η, B` after substituting `λ = (1 - σ) c^{-σ}`. -/
theorem ramsey_satisfiesPartialHamiltonianEqAt_iff_consumption
    {β δ σ r : ℝ} {ξ η B : ℝ → ℝ → ℝ} {ζ : ℝ → ℝ → ℝ → ℝ} {t k lam c : ℝ}
    (hσ0 : σ ≠ 0) (hσ1 : σ ≠ 1) (hk : 0 < k) (hc : 0 < c)
    (hlam : lam = (1 - σ) * c ^ (-σ)) :
    SatisfiesPartialHamiltonianEqAt
        (scalarGenerator (fun s x _ ↦ ξ s x) (fun s x _ ↦ η s x) ζ)
        (scalarPhaseFun (fun s x _ ↦ B s x))
        (scalarPhaseFun (ramseyReducedH β δ σ))
        (scalarForce (fun _ _ l ↦ r * l))
        t (fun _ ↦ k) (fun _ ↦ lam) ↔
      let kdot := k ^ β - δ * k - c
      (1 - σ) * c ^ (-σ) * (deriv (fun s ↦ η s k) t + kdot * deriv (η t) k) -
          η t k * (1 - σ) * c ^ (-σ) * (β * k ^ (β - 1) - δ) -
          (c ^ (1 - σ) + (1 - σ) * c ^ (-σ) * kdot) *
            (deriv (fun s ↦ ξ s k) t + kdot * deriv (ξ t) k) =
        deriv (fun s ↦ B s k) t + kdot * deriv (B t) k -
          r * (1 - σ) * c ^ (-σ) * (η t k - ξ t k * kdot) := by
  rw [ramsey_satisfiesPartialHamiltonianEqAt_iff_costate hσ0 hσ1 hk hc hlam, hlam]
  constructor <;> intro h <;> linarith

/-- Exact five-power decomposition of the consumption-form determining equation residual on
`0 < c`. -/
private lemma ramsey_determining_residual_decomp
    {β δ σ r : ℝ} {ξ η B : ℝ → ℝ → ℝ} {t k c : ℝ} (hc : 0 < c) :
    let F := k ^ β - δ * k
    let kdot := F - c
    ((1 - σ) * c ^ (-σ) * (deriv (fun s ↦ η s k) t + kdot * deriv (η t) k) -
        η t k * (1 - σ) * c ^ (-σ) * (β * k ^ (β - 1) - δ) -
        (c ^ (1 - σ) + (1 - σ) * c ^ (-σ) * kdot) *
          (deriv (fun s ↦ ξ s k) t + kdot * deriv (ξ t) k)) -
      (deriv (fun s ↦ B s k) t + kdot * deriv (B t) k -
        r * (1 - σ) * c ^ (-σ) * (η t k - ξ t k * kdot)) =
      (σ * deriv (ξ t) k) * c ^ (2 - σ) +
        (-deriv (η t) k * (1 - σ) - σ * deriv (fun s ↦ ξ s k) t +
          r * (1 - σ) * ξ t k - (2 * σ - 1) * F * deriv (ξ t) k) * c ^ (1 - σ) +
        ((1 - σ) * (deriv (fun s ↦ η s k) t + F * deriv (η t) k -
          η t k * (β * k ^ (β - 1) - δ) - F * deriv (fun s ↦ ξ s k) t -
          F ^ 2 * deriv (ξ t) k + r * η t k - r * ξ t k * F)) * c ^ (-σ) +
        (deriv (B t) k) * c ^ (1 : ℝ) +
        (-(deriv (fun s ↦ B s k) t + F * deriv (B t) k)) * c ^ (0 : ℝ) := by
  have hc1 : c ^ (1 - σ) = c ^ (-σ) * c := by
    calc c ^ (1 - σ) = c ^ (-σ + 1) := by congr 1; ring
      _ = c ^ (-σ) * c ^ (1 : ℝ) := Real.rpow_add hc (-σ) 1
      _ = c ^ (-σ) * c := by rw [Real.rpow_one]
  have hc2 : c ^ (2 - σ) = c ^ (-σ) * c ^ 2 := by
    calc c ^ (2 - σ) = c ^ (1 - σ + 1) := by congr 1; ring
      _ = c ^ (1 - σ) * c ^ (1 : ℝ) := Real.rpow_add hc (1 - σ) 1
      _ = c ^ (-σ) * c ^ 2 := by rw [Real.rpow_one, hc1]; ring
  simp only [Real.rpow_one, Real.rpow_zero]
  rw [hc2, hc1]
  ring

/-- Sufficiency of the separated consumption-power system: if the five separated conditions hold
at `(t, k)` with `σ ≠ 0` and `0 < c`, then the consumption-form determining equation holds at
`(t, k, c)`. -/
theorem ramsey_consumption_determining_of_separated
    {β δ σ r : ℝ} {ξ η B : ℝ → ℝ → ℝ} {t k c : ℝ} (hσ0 : σ ≠ 0) (hc : 0 < c)
    (he9 : -σ * deriv (ξ t) k = 0)
    (he10 : -deriv (η t) k * (1 - σ) - σ * deriv (fun s ↦ ξ s k) t +
      r * (1 - σ) * ξ t k = 0)
    (he11 : deriv (fun s ↦ η s k) t + (k ^ β - δ * k) * deriv (η t) k -
      η t k * (β * k ^ (β - 1) - δ) - (k ^ β - δ * k) * deriv (fun s ↦ ξ s k) t +
      r * η t k - r * ξ t k * (k ^ β - δ * k) = 0)
    (he12_k : deriv (B t) k = 0)
    (he12_t : deriv (fun s ↦ B s k) t = 0) :
    let kdot := k ^ β - δ * k - c
    (1 - σ) * c ^ (-σ) * (deriv (fun s ↦ η s k) t + kdot * deriv (η t) k) -
        η t k * (1 - σ) * c ^ (-σ) * (β * k ^ (β - 1) - δ) -
        (c ^ (1 - σ) + (1 - σ) * c ^ (-σ) * kdot) *
          (deriv (fun s ↦ ξ s k) t + kdot * deriv (ξ t) k) =
      deriv (fun s ↦ B s k) t + kdot * deriv (B t) k -
        r * (1 - σ) * c ^ (-σ) * (η t k - ξ t k * kdot) := by
  have hξk : deriv (ξ t) k = 0 := by
    have : σ * deriv (ξ t) k = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hσ0
  have hdecomp := ramsey_determining_residual_decomp (β := β) (δ := δ) (σ := σ) (r := r)
    (ξ := ξ) (η := η) (B := B) (t := t) (k := k) hc
  dsimp only at hdecomp ⊢
  rw [← sub_eq_zero, hdecomp, hξk, he12_k, he12_t]
  have hc1 : -deriv (η t) k * (1 - σ) - σ * deriv (fun s ↦ ξ s k) t +
      r * (1 - σ) * ξ t k - (2 * σ - 1) * (k ^ β - δ * k) * 0 = 0 := by linarith
  have hc2 : deriv (fun s ↦ η s k) t + (k ^ β - δ * k) * deriv (η t) k -
      η t k * (β * k ^ (β - 1) - δ) - (k ^ β - δ * k) * deriv (fun s ↦ ξ s k) t -
      (k ^ β - δ * k) ^ 2 * 0 + r * η t k - r * ξ t k * (k ^ β - δ * k) = 0 := by linarith
  rw [hc1, hc2]
  ring

/-- Necessity of the separated consumption-power system: when `σ ∉ {0, 1, 2, -1}`, the five
exponents `{2 - σ, 1 - σ, -σ, 1, 0}` are pairwise distinct, so the consumption-form determining
equation for all `c > 0` implies all five separated equations. -/
theorem ramsey_separated_of_consumption_determining
    {β δ σ r : ℝ} {ξ η B : ℝ → ℝ → ℝ} {t k : ℝ}
    (hσ : σ ∉ ({0, 1, 2, -1} : Set ℝ))
    (hdet : ∀ c > 0,
      let kdot := k ^ β - δ * k - c
      (1 - σ) * c ^ (-σ) * (deriv (fun s ↦ η s k) t + kdot * deriv (η t) k) -
          η t k * (1 - σ) * c ^ (-σ) * (β * k ^ (β - 1) - δ) -
          (c ^ (1 - σ) + (1 - σ) * c ^ (-σ) * kdot) *
            (deriv (fun s ↦ ξ s k) t + kdot * deriv (ξ t) k) =
        deriv (fun s ↦ B s k) t + kdot * deriv (B t) k -
          r * (1 - σ) * c ^ (-σ) * (η t k - ξ t k * kdot)) :
    -σ * deriv (ξ t) k = 0 ∧
      -deriv (η t) k * (1 - σ) - σ * deriv (fun s ↦ ξ s k) t + r * (1 - σ) * ξ t k = 0 ∧
      deriv (fun s ↦ η s k) t + (k ^ β - δ * k) * deriv (η t) k -
        η t k * (β * k ^ (β - 1) - δ) - (k ^ β - δ * k) * deriv (fun s ↦ ξ s k) t +
        r * η t k - r * ξ t k * (k ^ β - δ * k) = 0 ∧
      deriv (B t) k = 0 ∧
      deriv (fun s ↦ B s k) t = 0 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hσ
  rcases hσ with ⟨hσ0, hσ1, hσ2, hσm1⟩
  let F := k ^ β - δ * k
  let c₁ := σ * deriv (ξ t) k
  let c₂ := -deriv (η t) k * (1 - σ) - σ * deriv (fun s ↦ ξ s k) t +
    r * (1 - σ) * ξ t k - (2 * σ - 1) * F * deriv (ξ t) k
  let c₃ := (1 - σ) * (deriv (fun s ↦ η s k) t + F * deriv (η t) k -
    η t k * (β * k ^ (β - 1) - δ) - F * deriv (fun s ↦ ξ s k) t -
    F ^ 2 * deriv (ξ t) k + r * η t k - r * ξ t k * F)
  let c₄ := deriv (B t) k
  let c₅ := -(deriv (fun s ↦ B s k) t + F * deriv (B t) k)
  classical
  let s : Finset ℝ := {2 - σ, 1 - σ, -σ, 1, 0}
  let α : ℝ → ℝ := fun p ↦
    if p = 2 - σ then c₁
    else if p = 1 - σ then c₂
    else if p = -σ then c₃
    else if p = 1 then c₄
    else c₅
  have hne12 : 2 - σ ≠ 1 - σ := by linarith
  have hne13 : 2 - σ ≠ -σ := by linarith
  have hne14 : 2 - σ ≠ 1 := fun h ↦ hσ1 (by linarith)
  have hne15 : 2 - σ ≠ 0 := fun h ↦ hσ2 (by linarith)
  have hne23 : 1 - σ ≠ -σ := by linarith
  have hne24 : 1 - σ ≠ 1 := fun h ↦ hσ0 (by linarith)
  have hne25 : 1 - σ ≠ 0 := fun h ↦ hσ1 (by linarith)
  have hne34 : -σ ≠ 1 := fun h ↦ hσm1 (by linarith)
  have hne35 : -σ ≠ 0 := fun h ↦ hσ0 (by linarith)
  have hne45 : (1 : ℝ) ≠ 0 := one_ne_zero
  have hsum_eq : ∀ c > 0, ∑ p ∈ s, α p * c ^ p = 0 := by
    intro c hc
    have hexpand : ∑ p ∈ s, α p * c ^ p =
        c₁ * c ^ (2 - σ) + c₂ * c ^ (1 - σ) + c₃ * c ^ (-σ) + c₄ * c ^ (1 : ℝ) +
          c₅ * c ^ (0 : ℝ) := by
      simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or,
        hne12, hne13, hne14, hne15, hne23, hne24, hne25, hne34, hne35, hne45,
        not_false_eq_true, and_self, Finset.sum_insert, Finset.sum_singleton]
      simp only [α, ↓reduceIte, hne12.symm, hne13.symm, hne14.symm, hne15.symm,
        hne23.symm, hne24.symm, hne25.symm, hne34.symm, hne35.symm, hne45.symm]
      ring
    rw [hexpand]
    have hdecomp := ramsey_determining_residual_decomp (β := β) (δ := δ) (σ := σ) (r := r)
      (ξ := ξ) (η := η) (B := B) (t := t) (k := k) hc
    dsimp only [F, c₁, c₂, c₃, c₄, c₅]
    rw [← hdecomp]
    exact sub_eq_zero.mpr (hdet c hc)
  have hall := sum_rpow_eq_zero_of_forall_pos hsum_eq
  have hc₁0 : c₁ = 0 := by
    simpa [α] using hall (2 - σ) (by simp [s])
  have hc₂0 : c₂ = 0 := by
    simpa [α, hne12.symm] using hall (1 - σ) (by simp [s])
  have hc₃0 : c₃ = 0 := by
    simpa [α, hne13.symm, hne23.symm] using hall (-σ) (by simp [s])
  have hc₄0 : c₄ = 0 := by
    simpa [α, hne14.symm, hne24.symm, hne34.symm] using hall 1 (by simp [s])
  have hc₅0 : c₅ = 0 := by
    simpa [α, hne15.symm, hne25.symm, hne35.symm, hne45.symm] using hall 0 (by simp [s])
  have hξk : deriv (ξ t) k = 0 := (mul_eq_zero.mp hc₁0).resolve_left hσ0
  have h1σ : 1 - σ ≠ 0 := sub_ne_zero.mpr (Ne.symm hσ1)
  have he11_raw : deriv (fun s ↦ η s k) t + F * deriv (η t) k -
      η t k * (β * k ^ (β - 1) - δ) - F * deriv (fun s ↦ ξ s k) t -
      F ^ 2 * deriv (ξ t) k + r * η t k - r * ξ t k * F = 0 :=
    (mul_eq_zero.mp hc₃0).resolve_left h1σ
  refine ⟨by linarith [hc₁0], ?_, ?_, hc₄0, ?_⟩
  · dsimp only [c₂] at hc₂0; rw [hξk] at hc₂0; linarith
  · rw [hξk] at he11_raw; dsimp only [F] at he11_raw; linarith
  · dsimp only [c₅] at hc₅0; dsimp only [c₄] at hc₄0; rw [hc₄0] at hc₅0; linarith

/-- Full bidirectional equivalence between the consumption determining equation for all `c > 0`
and the five separated equations when `σ ∉ {0, 1, 2, -1}`. -/
theorem ramsey_consumption_determining_iff_separated
    {β δ σ r : ℝ} {ξ η B : ℝ → ℝ → ℝ} {t k : ℝ}
    (hσ : σ ∉ ({0, 1, 2, -1} : Set ℝ)) :
    (∀ c > 0,
      let kdot := k ^ β - δ * k - c
      (1 - σ) * c ^ (-σ) * (deriv (fun s ↦ η s k) t + kdot * deriv (η t) k) -
          η t k * (1 - σ) * c ^ (-σ) * (β * k ^ (β - 1) - δ) -
          (c ^ (1 - σ) + (1 - σ) * c ^ (-σ) * kdot) *
            (deriv (fun s ↦ ξ s k) t + kdot * deriv (ξ t) k) =
        deriv (fun s ↦ B s k) t + kdot * deriv (B t) k -
          r * (1 - σ) * c ^ (-σ) * (η t k - ξ t k * kdot)) ↔
      (-σ * deriv (ξ t) k = 0 ∧
        -deriv (η t) k * (1 - σ) - σ * deriv (fun s ↦ ξ s k) t + r * (1 - σ) * ξ t k = 0 ∧
        deriv (fun s ↦ η s k) t + (k ^ β - δ * k) * deriv (η t) k -
          η t k * (β * k ^ (β - 1) - δ) - (k ^ β - δ * k) * deriv (fun s ↦ ξ s k) t +
          r * η t k - r * ξ t k * (k ^ β - δ * k) = 0 ∧
        deriv (B t) k = 0 ∧
        deriv (fun s ↦ B s k) t = 0) := by
  have hσ0 : σ ≠ 0 := fun h ↦ hσ (by simp [h])
  exact ⟨ramsey_separated_of_consumption_determining hσ,
    fun ⟨h9, h10, h11, h12k, h12t⟩ c hc ↦
      ramsey_consumption_determining_of_separated hσ0 hc h9 h10 h11 h12k h12t⟩

/-- Spatial integration of the first, second, and gauge equations on `ℝ × (0, ∞)` yields
`ξ(t, k) = a₁(t)`, `η(t, k) = (-(σ / (1 - σ)) a₁'(t) + r a₁(t)) k + a₂(t)`, and constant `B`. -/
theorem ramsey_spatial_integration_iff
    {σ r : ℝ} {ξ η B : ℝ → ℝ → ℝ}
    (hσ0 : σ ≠ 0) (hσ1 : σ ≠ 1)
    (hξ_k : ∀ t, DifferentiableOn ℝ (ξ t) (Ioi 0))
    (hξ_t : ∀ k > 0, Differentiable ℝ (fun s ↦ ξ s k))
    (hη_k : ∀ t, DifferentiableOn ℝ (η t) (Ioi 0))
    (hB_k : ∀ t, DifferentiableOn ℝ (B t) (Ioi 0))
    (hB_t : ∀ k > 0, Differentiable ℝ (fun s ↦ B s k)) :
    (∀ t, ∀ k > 0,
      -σ * deriv (ξ t) k = 0 ∧
        -deriv (η t) k * (1 - σ) - σ * deriv (fun s ↦ ξ s k) t + r * (1 - σ) * ξ t k = 0 ∧
        deriv (B t) k = 0 ∧
        deriv (fun s ↦ B s k) t = 0) ↔
      ∃ (a₁ a₂ : ℝ → ℝ) (b₀ : ℝ), Differentiable ℝ a₁ ∧
        (∀ t, ∀ k > 0, ξ t k = a₁ t) ∧
        (∀ t, ∀ k > 0, η t k = (-(σ / (1 - σ)) * deriv a₁ t + r * a₁ t) * k + a₂ t) ∧
        (∀ t, ∀ k > 0, B t k = b₀) := by
  have h1σ : 1 - σ ≠ 0 := sub_ne_zero.mpr hσ1.symm
  constructor
  · intro hall
    let a₁ : ℝ → ℝ := fun t ↦ ξ t 1
    have ha₁_diff : Differentiable ℝ a₁ := hξ_t 1 zero_lt_one
    have hξ_eq : ∀ t, ∀ k > 0, ξ t k = a₁ t := by
      intro t k hk
      refine isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi (hξ_k t) (fun x hx ↦ ?_)
        hk zero_lt_one
      have h9 := (hall t x hx).1
      have : σ * deriv (ξ t) x = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hσ0
    let M : ℝ → ℝ := fun t ↦ -(σ / (1 - σ)) * deriv a₁ t + r * a₁ t
    let a₂ : ℝ → ℝ := fun t ↦ η t 1 - M t * 1
    have hη_eq : ∀ t, ∀ k > 0, η t k = M t * k + a₂ t := by
      intro t k hk
      have hconst : η t k - M t * k = η t 1 - M t * 1 := by
        refine isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
          ((hη_k t).sub (differentiableOn_id.const_mul (M t))) (fun x hx ↦ ?_) hk zero_lt_one
        have hx_diff : DifferentiableAt ℝ (η t) x :=
          (hη_k t x hx).differentiableAt (isOpen_Ioi.mem_nhds hx)
        have hd_sub : deriv (η t - fun y ↦ M t * y) x = deriv (η t) x - M t := by
          have hd1 := hx_diff.hasDerivAt
          have hd2 : HasDerivAt (fun y ↦ M t * y) (M t) x := by
            simpa using (hasDerivAt_id x).const_mul (M t)
          exact (hd1.sub hd2).deriv
        change deriv (η t - fun y ↦ M t * y) x = 0
        rw [hd_sub]
        have h10 := (hall t x hx).2.1
        have hξt_eq : deriv (fun s ↦ ξ s x) t = deriv a₁ t := by
          congr 1; ext s; exact hξ_eq s x hx
        rw [hξt_eq, hξ_eq t x hx] at h10
        dsimp only [M]
        field_simp [h1σ] at h10 ⊢
        linarith
      dsimp only [a₂]
      linarith
    have hB_eq1 : ∀ t, ∀ k > 0, B t k = B t 1 := by
      intro t k hk
      exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi (hB_k t)
        (fun x hx ↦ (hall t x hx).2.2.1) hk zero_lt_one
    have hB1_eq : ∀ t, B t 1 = B 0 1 := by
      intro t
      exact isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
        (hB_t 1 zero_lt_one).differentiableOn
        (fun s _ ↦ (hall s 1 zero_lt_one).2.2.2) (mem_univ t) (mem_univ 0)
    exact ⟨a₁, a₂, B 0 1, ha₁_diff, hξ_eq, hη_eq, fun t k hk ↦ (hB_eq1 t k hk).trans (hB1_eq t)⟩
  · rintro ⟨a₁, a₂, b₀, _, hξ_eq, hη_eq, hB_eq⟩ t k hk
    have hξk_zero : deriv (ξ t) k = 0 := by
      have hev : ξ t =ᶠ[𝓝 k] fun _ ↦ a₁ t :=
        Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hk) fun x hx ↦ hξ_eq t x hx
      rw [hev.deriv_eq, deriv_const]
    have hξt_eq : deriv (fun s ↦ ξ s k) t = deriv a₁ t := by
      congr 1; ext s; exact hξ_eq s k hk
    have hηk_eq : deriv (η t) k = -(σ / (1 - σ)) * deriv a₁ t + r * a₁ t := by
      let M := -(σ / (1 - σ)) * deriv a₁ t + r * a₁ t
      have hev : η t =ᶠ[𝓝 k] fun x ↦ M * x + a₂ t :=
        Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hk) fun x hx ↦ hη_eq t x hx
      have hd : HasDerivAt (fun x ↦ M * x + a₂ t) M k := by
        simpa using ((hasDerivAt_id k).const_mul M).add_const (a₂ t)
      rw [hev.deriv_eq, hd.deriv]
    have hBk_zero : deriv (B t) k = 0 := by
      have hev : B t =ᶠ[𝓝 k] fun _ ↦ b₀ :=
        Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hk) fun x hx ↦ hB_eq t x hx
      rw [hev.deriv_eq, deriv_const]
    have hBt_zero : deriv (fun s ↦ B s k) t = 0 := by
      have hfun : (fun s ↦ B s k) = fun _ ↦ b₀ := by ext s; exact hB_eq s k hk
      rw [hfun, deriv_const]
    refine ⟨by rw [hξk_zero, mul_zero], ?_, hBk_zero, hBt_zero⟩
    rw [hηk_eq, hξt_eq, hξ_eq t k hk]
    field_simp [h1σ]
    ring

/-- Substituting `ξ(t, k) = a₁(t)` and `η(t, k) = (-(σ / (1 - σ)) a₁'(t) + r a₁(t)) k + a₂(t)`
into the remaining `c^{-σ}` determining equation across all `k > 0` (`0 < β < 1`, `σ ≠ 1`,
`β * σ ≠ 1`) forces `a₂(t) = 0`, `a₂'(t) = 0`, and the coupled first- and second-order ODEs for
`a₁`. -/
theorem ramsey_state_separation_iff_odes
    {β δ σ r : ℝ} {a₁ a₂ : ℝ → ℝ} {t : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hσ1 : σ ≠ 1) (hβσ : β * σ ≠ 1)
    (ha₁_d1 : DifferentiableAt ℝ a₁ t) (ha₁_d2 : DifferentiableAt ℝ (deriv a₁) t)
    (ha₂_d1 : DifferentiableAt ℝ a₂ t) :
    let M : ℝ → ℝ := fun s ↦ -(σ / (1 - σ)) * deriv a₁ s + r * a₁ s
    let ξ : ℝ → ℝ → ℝ := fun s _ ↦ a₁ s
    let η : ℝ → ℝ → ℝ := fun s x ↦ M s * x + a₂ s
    (∀ k > 0,
      deriv (fun s ↦ η s k) t + (k ^ β - δ * k) * deriv (η t) k -
        η t k * (β * k ^ (β - 1) - δ) - (k ^ β - δ * k) * deriv (fun s ↦ ξ s k) t +
        r * η t k - r * ξ t k * (k ^ β - δ * k) = 0) ↔
      (a₂ t = 0 ∧ deriv a₂ t = 0 ∧
        deriv a₁ t - (β * r * (1 - σ) / (β * σ - 1)) * a₁ t = 0 ∧
        -σ * deriv (deriv a₁) t + (r * (1 - 2 * σ) + δ * (1 - σ)) * deriv a₁ t +
          r * (1 - σ) * (r + δ) * a₁ t = 0) := by
  let M : ℝ → ℝ := fun s ↦ -(σ / (1 - σ)) * deriv a₁ s + r * a₁ s
  let ξ : ℝ → ℝ → ℝ := fun s _ ↦ a₁ s
  let η : ℝ → ℝ → ℝ := fun s x ↦ M s * x + a₂ s
  have h1σ : 1 - σ ≠ 0 := sub_ne_zero.mpr hσ1.symm
  have hβσ_sub : β * σ - 1 ≠ 0 := sub_ne_zero.mpr hβσ
  have hM_deriv : HasDerivAt M (-(σ / (1 - σ)) * deriv (deriv a₁) t + r * deriv a₁ t) t :=
    (ha₁_d2.hasDerivAt.const_mul (-(σ / (1 - σ)))).add (ha₁_d1.hasDerivAt.const_mul r)
  have hη_t (k : ℝ) : deriv (fun s ↦ η s k) t =
      (-(σ / (1 - σ)) * deriv (deriv a₁) t + r * deriv a₁ t) * k + deriv a₂ t :=
    ((hM_deriv.mul_const k).add ha₂_d1.hasDerivAt).deriv
  have hη_k (k : ℝ) : deriv (η t) k = M t := by
    have hd : HasDerivAt (fun x ↦ M t * x + a₂ t) (M t) k := by
      simpa using ((hasDerivAt_id k).const_mul (M t)).add_const (a₂ t)
    exact hd.deriv
  have hξ_t (k : ℝ) : deriv (fun s ↦ ξ s k) t = deriv a₁ t := rfl
  have hlhs_decomp (k : ℝ) (hk : 0 < k) :
      deriv (fun s ↦ η s k) t + (k ^ β - δ * k) * deriv (η t) k -
        η t k * (β * k ^ (β - 1) - δ) - (k ^ β - δ * k) * deriv (fun s ↦ ξ s k) t +
        r * η t k - r * ξ t k * (k ^ β - δ * k) =
      (-β * a₂ t) * k ^ (β - 1) +
        (deriv a₂ t + (δ + r) * a₂ t) * k ^ (0 : ℝ) +
        (((β * σ - 1) / (1 - σ)) *
          (deriv a₁ t - (β * r * (1 - σ) / (β * σ - 1)) * a₁ t)) * k ^ β +
        ((1 / (1 - σ)) * (-σ * deriv (deriv a₁) t +
          (r * (1 - 2 * σ) + δ * (1 - σ)) * deriv a₁ t +
          r * (1 - σ) * (r + δ) * a₁ t)) * k ^ (1 : ℝ) := by
    rw [hη_t k, hη_k k, hξ_t k, Real.rpow_zero, Real.rpow_one]
    have hk_pow : k * k ^ (β - 1) = k ^ β := by
      calc k * k ^ (β - 1) = k ^ (1 : ℝ) * k ^ (β - 1) := by rw [Real.rpow_one]
        _ = k ^ (1 + (β - 1)) := (Real.rpow_add hk 1 (β - 1)).symm
        _ = k ^ β := by congr 1; ring
    dsimp only [ξ, η, M]
    have hexpand_lhs :
        ((-(σ / (1 - σ)) * deriv (deriv a₁) t + r * deriv a₁ t) * k + deriv a₂ t) +
          (k ^ β - δ * k) * (-(σ / (1 - σ)) * deriv a₁ t + r * a₁ t) -
          ((-(σ / (1 - σ)) * deriv a₁ t + r * a₁ t) * k + a₂ t) * (β * k ^ (β - 1) - δ) -
          (k ^ β - δ * k) * deriv a₁ t +
          r * ((-(σ / (1 - σ)) * deriv a₁ t + r * a₁ t) * k + a₂ t) -
          r * a₁ t * (k ^ β - δ * k) =
        (-β * a₂ t) * k ^ (β - 1) +
          (deriv a₂ t + (δ + r) * a₂ t) * 1 +
          ((1 - β) * (-(σ / (1 - σ)) * deriv a₁ t + r * a₁ t) - deriv a₁ t - r * a₁ t) * k ^ β +
          ((-(σ / (1 - σ)) * deriv (deriv a₁) t + r * deriv a₁ t) + δ * deriv a₁ t +
            r * (-(σ / (1 - σ)) * deriv a₁ t + r * a₁ t) + r * δ * a₁ t) * k := by
      linear_combination -(β * (-(σ / (1 - σ)) * deriv a₁ t + r * a₁ t)) * hk_pow
    rw [hexpand_lhs]
    field_simp [h1σ, hβσ_sub]
    ring
  dsimp only
  constructor
  · intro hall
    classical
    let s : Finset ℝ := {β - 1, 0, β, 1}
    let d₁ := -β * a₂ t
    let d₂ := deriv a₂ t + (δ + r) * a₂ t
    let d₃ := ((β * σ - 1) / (1 - σ)) * (deriv a₁ t - (β * r * (1 - σ) / (β * σ - 1)) * a₁ t)
    let d₄ := (1 / (1 - σ)) * (-σ * deriv (deriv a₁) t +
      (r * (1 - 2 * σ) + δ * (1 - σ)) * deriv a₁ t + r * (1 - σ) * (r + δ) * a₁ t)
    let α : ℝ → ℝ := fun p ↦
      if p = β - 1 then d₁
      else if p = 0 then d₂
      else if p = β then d₃
      else d₄
    have h12 : β - 1 ≠ 0 := by linarith
    have h13 : β - 1 ≠ β := by linarith
    have h14 : β - 1 ≠ 1 := by linarith
    have h23 : (0 : ℝ) ≠ β := hβ0.ne
    have h24 : (0 : ℝ) ≠ 1 := zero_ne_one
    have h34 : β ≠ 1 := hβ1.ne
    have hsum : ∀ k > 0, ∑ p ∈ s, α p * k ^ p = 0 := by
      intro k hk
      have hexpand : ∑ p ∈ s, α p * k ^ p =
          d₁ * k ^ (β - 1) + d₂ * k ^ (0 : ℝ) + d₃ * k ^ β + d₄ * k ^ (1 : ℝ) := by
        simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or,
          h12, h13, h14, h23, h24, h34, not_false_eq_true, and_self,
          Finset.sum_insert, Finset.sum_singleton]
        simp only [α, ↓reduceIte, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm]
        ring
      rw [hexpand, ← hlhs_decomp k hk]
      exact hall k hk
    have hz := sum_rpow_eq_zero_of_forall_pos hsum
    have hd₁ : d₁ = 0 := by simpa [α] using hz (β - 1) (by simp [s])
    have hd₂ : d₂ = 0 := by simpa [α, h12.symm] using hz 0 (by simp [s])
    have hd₃ : d₃ = 0 := by simpa [α, h13.symm, h23.symm] using hz β (by simp [s])
    have hd₄ : d₄ = 0 := by simpa [α, h14.symm, h24.symm, h34.symm] using hz 1 (by simp [s])
    have ha₂0 : a₂ t = 0 := by
      have : β * a₂ t = 0 := by dsimp only [d₁] at hd₁; linarith
      exact (mul_eq_zero.mp this).resolve_left hβ0.ne'
    have hda₂0 : deriv a₂ t = 0 := by
      dsimp only [d₂] at hd₂; rw [ha₂0] at hd₂; linarith
    have he14 : deriv a₁ t - (β * r * (1 - σ) / (β * σ - 1)) * a₁ t = 0 :=
      (mul_eq_zero.mp hd₃).resolve_left (div_ne_zero hβσ_sub h1σ)
    have he15 : -σ * deriv (deriv a₁) t + (r * (1 - 2 * σ) + δ * (1 - σ)) * deriv a₁ t +
        r * (1 - σ) * (r + δ) * a₁ t = 0 :=
      (mul_eq_zero.mp hd₄).resolve_left (one_div_ne_zero h1σ)
    exact ⟨ha₂0, hda₂0, he14, he15⟩
  · rintro ⟨ha₂0, hda₂0, he14, he15⟩ k hk
    change deriv (fun s ↦ η s k) t + (k ^ β - δ * k) * deriv (η t) k -
      η t k * (β * k ^ (β - 1) - δ) - (k ^ β - δ * k) * deriv (fun s ↦ ξ s k) t +
      r * η t k - r * ξ t k * (k ^ β - δ * k) = 0
    rw [hlhs_decomp k hk, ha₂0, hda₂0, he14, he15]
    ring

/-- Exact polynomial factorization of the compatibility condition between the first-order and
second-order ODEs for `a₁`: substituting `a₁' = μ a₁` and `a₁'' = μ² a₁` with
`μ = β r (1 - σ) / (β σ - 1)` cancels all quadratic `σ²` terms identically. -/
theorem ramsey_odes_polynomial_identity {β δ σ r a : ℝ} (hβσ : β * σ ≠ 1) :
    let μ := β * r * (1 - σ) / (β * σ - 1)
    (β * σ - 1) ^ 2 *
        (-σ * (μ ^ 2 * a) + (r * (1 - 2 * σ) + δ * (1 - σ)) * (μ * a) +
          r * (1 - σ) * (r + δ) * a) =
      r * (1 - σ) * (1 - β) * (r + δ - β * δ * σ) * a := by
  have hsub : β * σ - 1 ≠ 0 := sub_ne_zero.mpr hβσ
  dsimp only
  field_simp [hsub]
  ring

private lemma hasDerivAt_exp_mul_const (μ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (μ * s)) (μ * Real.exp (μ * t)) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (μ * s)) (Real.exp (μ * t) * (μ * 1)) t :=
    ((hasDerivAt_id t).const_mul μ).exp
  exact hd.congr_deriv (by ring)

/-- Complete characterization of nonzero `C²` solutions of the Ramsey coefficient ODEs: a nonzero
`C²` function `a₁` solves both ODEs if and only if `σ = (r + δ) / (β * δ)` and
`a₁(t) = c₁ e^{δ β (1 - σ) t}` for some nonzero constant `c₁`. -/
theorem ramsey_odes_iff_parameter_restriction
    {β δ σ r : ℝ} {a₁ : ℝ → ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hσ1 : σ ≠ 1) (hβσ : β * σ ≠ 1) (hr : r ≠ 0) (hδ : δ ≠ 0)
    (ha₁_cd : ContDiff ℝ 2 a₁) (ha₁_nz : ∃ t, a₁ t ≠ 0) :
    ((∀ t, deriv a₁ t - (β * r * (1 - σ) / (β * σ - 1)) * a₁ t = 0) ∧
      (∀ t, -σ * deriv (deriv a₁) t + (r * (1 - 2 * σ) + δ * (1 - σ)) * deriv a₁ t +
        r * (1 - σ) * (r + δ) * a₁ t = 0)) ↔
      (σ = (r + δ) / (β * δ) ∧
        ∃ c₁ ≠ 0, ∀ t, a₁ t = c₁ * Real.exp (δ * β * (1 - σ) * t)) := by
  let μ := β * r * (1 - σ) / (β * σ - 1)
  have hβσ_sub : β * σ - 1 ≠ 0 := sub_ne_zero.mpr hβσ
  have h1σ : 1 - σ ≠ 0 := sub_ne_zero.mpr hσ1.symm
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ1.ne'
  constructor
  · rintro ⟨he14, he15⟩
    have ha₁_diff : Differentiable ℝ a₁ := ha₁_cd.differentiable (by norm_num)
    have hexp_sol : ∀ t, a₁ t = a₁ 0 * Real.exp (μ * t) := by
      intro t
      have hconst : a₁ t * Real.exp (-μ * t) = a₁ 0 * Real.exp (-μ * 0) := by
        refine isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
          (ha₁_diff.mul (((differentiable_id.const_mul (-μ)).exp))).differentiableOn
          (fun s _ ↦ ?_) (mem_univ t) (mem_univ 0)
        have hd_exp : HasDerivAt (fun u ↦ Real.exp (-μ * u)) (-μ * Real.exp (-μ * s)) s :=
          hasDerivAt_exp_mul_const (-μ) s
        have hd := (ha₁_diff s).hasDerivAt.mul hd_exp
        change deriv (a₁ * fun u ↦ Real.exp (-μ * u)) s = 0
        rw [hd.deriv]
        have hs14 : deriv a₁ s = μ * a₁ s := sub_eq_zero.mp (he14 s)
        rw [hs14]; ring
      rw [mul_zero, Real.exp_zero, mul_one] at hconst
      calc
        a₁ t = (a₁ t * Real.exp (-μ * t)) * Real.exp (μ * t) := by
          rw [mul_assoc, ← Real.exp_add]; simp
        _ = a₁ 0 * Real.exp (μ * t) := by rw [hconst]
    obtain ⟨t₀, ht₀⟩ := ha₁_nz
    have hc₁_ne : a₁ 0 ≠ 0 := fun h0 ↦ ht₀ (by rw [hexp_sol t₀, h0, zero_mul])
    have hd1 : deriv a₁ = fun s ↦ μ * a₁ s := funext fun s ↦ sub_eq_zero.mp (he14 s)
    have hd2_0 : deriv (deriv a₁) 0 = μ ^ 2 * a₁ 0 := by
      rw [hd1]
      have hd : HasDerivAt (fun s ↦ μ * a₁ s) (μ * deriv a₁ 0) 0 :=
        (ha₁_diff 0).hasDerivAt.const_mul μ
      rw [hd.deriv, sub_eq_zero.mp (he14 0)]; ring
    have he15_0 := he15 0
    rw [sub_eq_zero.mp (he14 0), hd2_0] at he15_0
    have hid := ramsey_odes_polynomial_identity (β := β) (δ := δ) (σ := σ) (r := r) (a := a₁ 0) hβσ
    dsimp only at hid
    rw [he15_0, mul_zero] at hid
    have hfactor0 : r + δ - β * δ * σ = 0 := by
      have hprod : (r * (1 - σ) * (1 - β)) * (r + δ - β * δ * σ) * a₁ 0 = 0 := by
        linarith [hid]
      have hleft_ne : r * (1 - σ) * (1 - β) ≠ 0 := mul_ne_zero (mul_ne_zero hr h1σ) h1β
      exact ((mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hc₁_ne)).resolve_left hleft_ne)
    have hβδ_ne : β * δ ≠ 0 := mul_ne_zero hβ0.ne' hδ
    have hσ_eq : σ = (r + δ) / (β * δ) := by
      rw [eq_div_iff hβδ_ne]; linarith
    have hμ_eq : μ = δ * β * (1 - σ) := by
      dsimp only [μ]
      rw [hσ_eq]
      have hden : β * ((r + δ) / (β * δ)) - 1 = r / δ := by
        field_simp [hβ0.ne', hδ]; ring
      rw [hden]
      field_simp [hr, hδ]
    exact ⟨hσ_eq, a₁ 0, hc₁_ne, fun t ↦ by rw [hexp_sol t, hμ_eq]⟩
  · rintro ⟨hσ_eq, c₁, _, ha₁_eq⟩
    have hμ_eq : μ = δ * β * (1 - σ) := by
      dsimp only [μ]
      rw [hσ_eq]
      have hden : β * ((r + δ) / (β * δ)) - 1 = r / δ := by
        field_simp [hβ0.ne', hδ]; ring
      rw [hden]
      field_simp [hr, hδ]
    have ha₁_fun : a₁ = fun t ↦ c₁ * Real.exp (μ * t) := by
      ext t; rw [ha₁_eq t, hμ_eq]
    have hd1_at : ∀ t, HasDerivAt a₁ (μ * a₁ t) t := by
      intro t
      rw [ha₁_fun]
      exact ((hasDerivAt_exp_mul_const μ t).const_mul c₁).congr_deriv (by ring)
    have hd1_fun : deriv a₁ = fun t ↦ μ * a₁ t := funext fun t ↦ (hd1_at t).deriv
    have hd2_at : ∀ t, deriv (deriv a₁) t = μ ^ 2 * a₁ t := by
      intro t
      rw [hd1_fun, ((hd1_at t).const_mul μ).deriv]
      ring
    refine ⟨fun t ↦ by rw [(hd1_at t).deriv]; ring, fun t ↦ ?_⟩
    rw [(hd1_at t).deriv, hd2_at t]
    have hid := ramsey_odes_polynomial_identity (β := β) (δ := δ) (σ := σ) (r := r) (a := a₁ t) hβσ
    dsimp only at hid
    have hparam0 : r + δ - β * δ * σ = 0 := by
      rw [hσ_eq]; field_simp [hβ0.ne', hδ]; ring
    rw [hparam0, mul_zero, zero_mul] at hid
    exact (mul_eq_zero.mp hid).resolve_left (pow_ne_zero 2 hβσ_sub)

/-- Under the parameter restriction `σ = (r + δ) / (β * δ)` and `a₁(t) = c₁ e^{δ β (1 - σ) t}`,
the spatial state coefficient simplifies to `η(t, k) = -c₁ δ e^{δ β (1 - σ) t} k`. -/
theorem ramsey_eta_of_parameter_restriction
    {β δ σ r c₁ : ℝ} {a₁ : ℝ → ℝ} (hβ : β ≠ 0) (hδ : δ ≠ 0) (hσ1 : σ ≠ 1)
    (hσ : σ = (r + δ) / (β * δ))
    (ha₁ : ∀ t, a₁ t = c₁ * Real.exp (δ * β * (1 - σ) * t)) (t k : ℝ) :
    (-(σ / (1 - σ)) * deriv a₁ t + r * a₁ t) * k =
      -c₁ * δ * Real.exp (δ * β * (1 - σ) * t) * k := by
  have ha₁_fun : a₁ = fun s ↦ c₁ * Real.exp (δ * β * (1 - σ) * s) := funext ha₁
  have hd : HasDerivAt a₁ (c₁ * (δ * β * (1 - σ) * Real.exp (δ * β * (1 - σ) * t))) t := by
    rw [ha₁_fun]
    exact (hasDerivAt_exp_mul_const (δ * β * (1 - σ)) t).const_mul c₁
  rw [hd.deriv, ha₁ t]
  have h1σ : 1 - σ ≠ 0 := sub_ne_zero.mpr hσ1.symm
  have hσβδ : σ * β * δ = r + δ := by
    rw [hσ]; field_simp [hβ, hδ]
  have h1 : -(σ / (1 - σ)) * (c₁ * (δ * β * (1 - σ) * Real.exp (δ * β * (1 - σ) * t))) +
      r * (c₁ * Real.exp (δ * β * (1 - σ) * t)) =
      (-(σ * β * δ) + r) * c₁ * Real.exp (δ * β * (1 - σ) * t) := by
    field_simp [h1σ]
  rw [h1, hσβδ]
  ring

end RamseyDeterminingEquations

end Papers.arxiv_1306_2740
