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
# One-Sector Endogenous Growth Model: The AK Model

This module formalizes Section 4.2 (`One-Sector Model of Endogenous growth: The AK model`) of
R. Naz, F. M. Mahomed, and Azam Chaudhry, *"A Partial Hamiltonian Approach for Current Value
Hamiltonian Systems"* (`arXiv:1306.2740v1`), under standard Lean axioms.

## Main declarations

- `akProduction`, `akInterestRate`, `akUtility`, `akControlH`, `IsAKPontryaginFOCOn`,
  `IsAKFOCSolOn`, `ak_costate_add_eq_zero`, `IsAKTransversal`, `akOptimalControl`,
  `akReducedScalarH`, `akReducedH`, `akDiscountForce`, `akPhaseDomain`: competitive linear AK
  technology, closed-economy asset clearing, isoelastic utility, current-value control and reduced
  phase-space Hamiltonians, Pontryagin first-order conditions, constant consumption growth rate,
  and transversality.
- `akPointGenerator`, `akPointGauge`, `akDeterminingEqAt`, `akSatisfiesODE_a1`,
  `akSatisfiesODE_a2`, `akPhi`, `akSol_a1`, `akSol_a2`, `akFamilyGen`, `akFamilyGauge`,
  `akGen1`, `akGauge1`, `akGen2`, `akGauge2`, `akGen3`, `akGauge3`, `akFirstIntegral1`,
  `akFirstIntegral2`, `akFirstIntegral3`, `akFirstIntegralEquiv` (in `AKSymmetries`): partial
  Hamiltonian determining equation, power-separation equivalence, characteristic ODE solutions,
  three-parameter operator family, and conserved first integrals.
- `akSolC`, `akSolK_fromC`, `akSolK`, `ak_foc_global_sol_iff`, `ak_isAKTransversal_sol_iff`,
  `akPhi_pos_iff`, `ak_optimal_utility_limsup_le_zero`, `ak_benchmark_nonvacuity` (in
  `AKSolutions`): closed-form trajectories, transversality, and infinite-horizon optimality.

## Source correspondence

- Equations `(ck1)`–`(ck3)` and `(cck2)`: `akProduction`, `akInterestRate`,
  `deriv_akProduction`, `deriv_deriv_akProduction`, `ak_competitive_interest_and_zero_wage`,
  `ak_household_asset_clearing_iff`, `akUtility`, `akControlH`.
- Equations `(ck4)`–`(ck6)`, `(aktrans)`, and `(akcon)`: `IsAKPontryaginFOCOn`, `IsAKFOCSolOn`,
  `ak_pontryaginFOC_iff`, `IsAKTransversal`, `ak_consumption_growth_rate`, `akReducedH`,
  `isOpen_akPhaseDomain`, `contDiffOn_akReducedH`, `ak_isCurrentValueHamiltonSolOn_iff_foc`.
- Equations `(ck7)`–`(ck10)`: `akDeterminingEqAt`, `ak_satisfiesPartialHamiltonianEqAt_iff`,
  `akSatisfiesODE_a1`, `akSatisfiesODE_a2`, `ak_ansatz_satisfies_determiningEq`,
  `ak_determiningEq_iff_ansatz`, `ak_theta_two_extra_generator_witness`.
- Equations `(ck11)`–`(ck13)` and `(ckb13)`: `akPhi`, `akSol_a1`, `akSol_a2`,
  `akSatisfiesODE_a1_iff`, `akSatisfiesODE_a2_iff`, `akFamilyGen`, `akFamilyGauge`,
  `akGen1`, `akGen2`, `akGen3`, `akFirstIntegral1`, `akFirstIntegral2`, `akFirstIntegral3`,
  `ak_basis_partialHamiltonian_and_firstIntegrals`, `akFirstIntegral2_eq_of_akFirstIntegral3`,
  `akFirstIntegralEquiv`.
- Equations `(ck20)`–`(ck27)`: `akSolC`, `akSolK_fromC`, `akSolK`, `ak_foc_global_sol_iff`,
  `ak_transversal_iff_consumption`, `ak_transversal_term_eq`, `ak_isAKTransversal_sol_iff`,
  `akPhi_pos_iff`, `akSolK_zero_eq`, `ak_optimal_utility_limsup_le_zero`.

## Mathematical notes

Separating powers of `c` in Eq. `(ck7)` to isolate `(ck8)` requires `θ ≠ 2` so that the five
exponents `{2 - θ, 1, 0, 1 - θ, -θ}` are pairwise distinct (at `θ = 2`, `c^{2 - θ} = 1` merges two
exponents and admits an additional quadratic-in-`k` partial Hamiltonian generator, proved in
`ak_theta_two_extra_generator_witness` in `AKSymmetries`), and spanning the full two-dimensional
solution space of Eq. `(ck9)` via `(ck11)` requires distinct characteristic roots (`φ ≠ 0`). The
forward partial Hamiltonian operators `(ckb13)`, first integrals `(ck13)`, and closed-form solutions
`(ck20)`–`(ck27)` hold unconditionally for all `θ > 0`, `θ ≠ 1` (including `θ = 2`) whenever
`φ ≠ 0`.
-/

@[expose] public section

open Filter Interval MeasureTheory Metric Set Topology
open scoped ContDiff

namespace Papers.arxiv_1306_2740

/-! ### 1. Competitive AK Production, Asset Clearing, Control Hamiltonian & FOCs -/

/-- Linear AK production function `f(k) = A * k` per effective worker. -/
def akProduction (A k : ℝ) : ℝ := A * k

theorem akProduction_def (A : ℝ) : akProduction A = fun k ↦ A * k := rfl

@[simp, grind =]
theorem akProduction_apply (A k : ℝ) : akProduction A k = A * k := rfl

/-- Competitive net interest rate `r = A - δ` in the AK economy with depreciation rate `δ`. -/
def akInterestRate (A δ : ℝ) : ℝ := A - δ

theorem akInterestRate_def (A δ : ℝ) : akInterestRate A δ = A - δ := rfl

@[simp, grind =]
theorem akInterestRate_apply (A δ : ℝ) : akInterestRate A δ = A - δ := rfl

/-- Constant marginal product of capital `f'(k) = A` for linear AK production. -/
@[simp, grind =]
theorem deriv_akProduction (A k : ℝ) : deriv (akProduction A) k = A := by
  have hd : HasDerivAt (fun x ↦ A * x) A k :=
    ((hasDerivAt_id k).const_mul A).congr_deriv (mul_one A)
  exact hd.deriv

/-- Non-diminishing marginal product of capital `f''(k) = 0` for linear AK production. -/
@[simp, grind =]
theorem deriv_deriv_akProduction (A k : ℝ) : deriv (deriv (akProduction A)) k = 0 := by
  have hfun : deriv (akProduction A) = fun _ ↦ A := by
    ext x; exact deriv_akProduction A x
  rw [hfun, deriv_const]

/-- Competitive factor pricing under linear AK technology: the net rental rate of capital equals
`A - δ` and the zero-profit residual labor wage `f(k) - k * f'(k)` vanishes identically. -/
theorem ak_competitive_interest_and_zero_wage (A δ k : ℝ) :
    deriv (akProduction A) k - δ = akInterestRate A δ ∧
      akProduction A k - k * deriv (akProduction A) k = 0 := by
  rw [deriv_akProduction]
  refine ⟨rfl, ?_⟩
  simp [akProduction]
  ring

/-- Closed-economy market clearing (`a = k`) with competitive factor prices `r = f'(k) - δ` and
`w = f(k) - k f'(k) = 0` reduces the household per-capita asset accumulation equation
`a' = (r - n) a + w - c` identically to the AK capital accumulation law `k' = (A - δ - n) k - c`. -/
theorem ak_household_asset_clearing_iff {A δ n : ℝ} {a k c : ℝ → ℝ} {t : ℝ}
    (ha_eq : a = k) :
    HasDerivAt a
        ((deriv (akProduction A) (k t) - δ - n) * a t +
          (akProduction A (k t) - k t * deriv (akProduction A) (k t)) - c t) t ↔
      HasDerivAt k ((A - δ - n) * k t - c t) t := by
  subst ha_eq
  have hrhs :
      (deriv (akProduction A) (a t) - δ - n) * a t +
          (akProduction A (a t) - a t * deriv (akProduction A) (a t)) - c t =
        (A - δ - n) * a t - c t := by
    rw [deriv_akProduction, akProduction_apply]
    ring
  rw [hrhs]

/-- Constant-relative-risk-aversion (isoelastic) utility function
`u(c) = (c ^ (1 - θ) - 1) / (1 - θ)` for `θ > 0`, `θ ≠ 1`, `c > 0`. -/
noncomputable def akUtility (θ c : ℝ) : ℝ :=
  (c ^ (1 - θ) - 1) / (1 - θ)

theorem akUtility_def (θ : ℝ) : akUtility θ = fun c ↦ (c ^ (1 - θ) - 1) / (1 - θ) := rfl

@[simp, grind =]
theorem akUtility_apply (θ c : ℝ) : akUtility θ c = (c ^ (1 - θ) - 1) / (1 - θ) := rfl

/-- Marginal utility `u'(c) = c ^ (-θ)` of isoelastic utility for `c > 0` and `θ ≠ 1`. -/
theorem hasDerivAt_akUtility {θ c : ℝ} (hθ₁ : θ ≠ 1) (hc : 0 < c) :
    HasDerivAt (akUtility θ) (c ^ (-θ)) c := by
  have h1θ : 1 - θ ≠ 0 := sub_ne_zero.mpr hθ₁.symm
  have hrpow : HasDerivAt (fun x : ℝ ↦ x ^ (1 - θ)) ((1 - θ) * c ^ (1 - θ - 1)) c :=
    Real.hasDerivAt_rpow_const (Or.inl hc.ne')
  have hdiv : HasDerivAt (fun x : ℝ ↦ (x ^ (1 - θ) - 1) / (1 - θ))
      (((1 - θ) * c ^ (1 - θ - 1)) / (1 - θ)) c :=
    (hrpow.sub_const 1).div_const (1 - θ)
  have hexp : 1 - θ - 1 = -θ := by ring
  have hval : ((1 - θ) * c ^ (1 - θ - 1)) / (1 - θ) = c ^ (-θ) := by
    rw [hexp, mul_div_cancel_left₀ _ h1θ]
  exact hval ▸ hdiv

/-- Derivative formula `deriv (akUtility θ) c = c ^ (-θ)` for `c > 0` and `θ ≠ 1`. -/
theorem deriv_akUtility {θ c : ℝ} (hθ₁ : θ ≠ 1) (hc : 0 < c) :
    deriv (akUtility θ) c = c ^ (-θ) :=
  (hasDerivAt_akUtility hθ₁ hc).deriv

/-- Current-value Pontryagin control Hamiltonian
`H(t, k, λ, c) = (c ^ (1 - θ) - 1) / (1 - θ) + λ * ((A - δ - n) * k - c)` for the AK model. -/
noncomputable def akControlH (A δ n θ : ℝ) (_t k lam c : ℝ) : ℝ :=
  (c ^ (1 - θ) - 1) / (1 - θ) + lam * ((A - δ - n) * k - c)

theorem akControlH_def (A δ n θ : ℝ) :
    akControlH A δ n θ =
      fun _t k lam c ↦ (c ^ (1 - θ) - 1) / (1 - θ) + lam * ((A - δ - n) * k - c) := rfl

@[simp, grind =]
theorem akControlH_apply (A δ n θ t k lam c : ℝ) :
    akControlH A δ n θ t k lam c =
      (c ^ (1 - θ) - 1) / (1 - θ) + lam * ((A - δ - n) * k - c) := rfl

/-- Partial derivative of `akControlH` with respect to control `c` for `c > 0`, `θ ≠ 1`. -/
theorem hasDerivAt_akControlH_c (A δ n θ t k lam : ℝ) {c : ℝ} (hθ₁ : θ ≠ 1) (hc : 0 < c) :
    HasDerivAt (akControlH A δ n θ t k lam) (c ^ (-θ) - lam) c := by
  have hu : HasDerivAt (fun x : ℝ ↦ (x ^ (1 - θ) - 1) / (1 - θ)) (c ^ (-θ)) c :=
    hasDerivAt_akUtility hθ₁ hc
  have hlin : HasDerivAt (fun x : ℝ ↦ lam * ((A - δ - n) * k - x)) (-lam) c := by
    have h1 : HasDerivAt (fun x ↦ (A - δ - n) * k - x) (-1) c :=
      ((hasDerivAt_id c).const_sub ((A - δ - n) * k))
    exact (h1.const_mul lam).congr_deriv (by ring)
  exact (hu.add hlin).congr_deriv (by ring)

/-- Pontryagin current-value first-order optimality conditions `∂H/∂c = 0`, `k' = ∂H/∂λ`, and
`λ' = -∂H/∂k + (ρ - n) * λ` for `(c, k, lam)` on a time domain `J`. -/
def IsAKPontryaginFOCOn (A δ n ρ θ : ℝ) (c k lam : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ∀ t ∈ J,
    deriv (akControlH A δ n θ t (k t) (lam t)) (c t) = 0 ∧
      HasDerivAt k (deriv (fun l ↦ akControlH A δ n θ t (k t) l (c t)) (lam t)) t ∧
      HasDerivAt lam
        (-deriv (fun x ↦ akControlH A δ n θ t x (lam t) (c t)) (k t) + (ρ - n) * lam t) t

theorem isAKPontryaginFOCOn_def (A δ n ρ θ : ℝ) (c k lam : ℝ → ℝ) (J : Set ℝ) :
    IsAKPontryaginFOCOn A δ n ρ θ c k lam J ↔
      ∀ t ∈ J,
        deriv (akControlH A δ n θ t (k t) (lam t)) (c t) = 0 ∧
          HasDerivAt k (deriv (fun l ↦ akControlH A δ n θ t (k t) l (c t)) (lam t)) t ∧
          HasDerivAt lam
            (-deriv (fun x ↦ akControlH A δ n θ t x (lam t) (c t)) (k t) +
              (ρ - n) * lam t) t := Iff.rfl

/-- Explicit AK first-order necessary conditions on `J`: `λ(t) = c(t) ^ (-θ)`,
`k'(t) = (A - δ - n) * k(t) - c(t)`, and `λ'(t) = -(A - δ - ρ) * λ(t)`. -/
def IsAKFOCSolOn (A δ n ρ θ : ℝ) (c k lam : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ∀ t ∈ J,
    lam t = c t ^ (-θ) ∧
      HasDerivAt k ((A - δ - n) * k t - c t) t ∧
      HasDerivAt lam (-(A - δ - ρ) * lam t) t

theorem isAKFOCSolOn_def (A δ n ρ θ : ℝ) (c k lam : ℝ → ℝ) (J : Set ℝ) :
    IsAKFOCSolOn A δ n ρ θ c k lam J ↔
      ∀ t ∈ J,
        lam t = c t ^ (-θ) ∧
          HasDerivAt k ((A - δ - n) * k t - c t) t ∧
          HasDerivAt lam (-(A - δ - ρ) * lam t) t := Iff.rfl

@[simp, grind =]
theorem isAKFOCSolOn_iff (A δ n ρ θ : ℝ) (c k lam : ℝ → ℝ) (J : Set ℝ) :
    IsAKFOCSolOn A δ n ρ θ c k lam J ↔
      ∀ t ∈ J,
        lam t = c t ^ (-θ) ∧
          HasDerivAt k ((A - δ - n) * k t - c t) t ∧
          HasDerivAt lam (-(A - δ - ρ) * lam t) t := Iff.rfl

/-- Equivalence between Pontryagin's necessary conditions for `akControlH` and the explicit AK
first-order system `λ = c ^ (-θ)`, `k' = (A - δ - n) k - c`, `λ' + (A - δ - ρ) λ = 0`. -/
theorem ak_pontryaginFOC_iff {A δ n ρ θ : ℝ} {c k lam : ℝ → ℝ} {J : Set ℝ}
    (hθ₁ : θ ≠ 1) (hc : ∀ t ∈ J, 0 < c t) :
    IsAKPontryaginFOCOn A δ n ρ θ c k lam J ↔ IsAKFOCSolOn A δ n ρ θ c k lam J := by
  refine forall₂_congr fun t ht ↦ ?_
  have hc_deriv : deriv (akControlH A δ n θ t (k t) (lam t)) (c t) = c t ^ (-θ) - lam t :=
    (hasDerivAt_akControlH_c A δ n θ t (k t) (lam t) hθ₁ (hc t ht)).deriv
  have hlam_deriv :
      deriv (fun l ↦ akControlH A δ n θ t (k t) l (c t)) (lam t) =
        (A - δ - n) * k t - c t := by
    have hd : HasDerivAt
        (fun l ↦ (c t ^ (1 - θ) - 1) / (1 - θ) + l * ((A - δ - n) * k t - c t))
        ((A - δ - n) * k t - c t) (lam t) := by
      simpa using ((hasDerivAt_id (lam t)).mul_const ((A - δ - n) * k t - c t)).const_add
        ((c t ^ (1 - θ) - 1) / (1 - θ))
    exact hd.deriv
  have hk_deriv :
      deriv (fun x ↦ akControlH A δ n θ t x (lam t) (c t)) (k t) =
        lam t * (A - δ - n) := by
    have hd : HasDerivAt
        (fun x ↦ (c t ^ (1 - θ) - 1) / (1 - θ) + lam t * ((A - δ - n) * x - c t))
        (lam t * (A - δ - n)) (k t) := by
      have h1 : HasDerivAt (fun x ↦ (A - δ - n) * x - c t) (A - δ - n) (k t) := by
        simpa using ((hasDerivAt_id (k t)).const_mul (A - δ - n)).sub_const (c t)
      simpa using (h1.const_mul (lam t)).const_add ((c t ^ (1 - θ) - 1) / (1 - θ))
    exact hd.deriv
  have hcostate : -(lam t * (A - δ - n)) + (ρ - n) * lam t = -(A - δ - ρ) * lam t := by ring
  rw [hc_deriv, hlam_deriv, hk_deriv, hcostate, sub_eq_zero, eq_comm]

/-- Additive form `λ'(t) + (A - δ - ρ) * λ(t) = 0` of the AK costate equation. -/
theorem ak_costate_add_eq_zero {A δ ρ : ℝ} {lam : ℝ → ℝ} {t : ℝ}
    (hlam : HasDerivAt lam (-(A - δ - ρ) * lam t) t) :
    deriv lam t + (A - δ - ρ) * lam t = 0 := by
  rw [hlam.deriv]; ring

/-- Infinite-horizon AK transversality condition
`lim_{t → ∞} exp(-(ρ - n) * t) * λ(t) * k(t) = 0`. -/
def IsAKTransversal (ρ n : ℝ) (lam k : ℝ → ℝ) : Prop :=
  Tendsto (fun t ↦ Real.exp (-(ρ - n) * t) * lam t * k t) atTop (𝓝 0)

theorem isAKTransversal_def (ρ n : ℝ) (lam k : ℝ → ℝ) :
    IsAKTransversal ρ n lam k ↔
      Tendsto (fun t ↦ Real.exp (-(ρ - n) * t) * lam t * k t) atTop (𝓝 0) := Iff.rfl

@[simp, grind =]
theorem isAKTransversal_iff (ρ n : ℝ) (lam k : ℝ → ℝ) :
    IsAKTransversal ρ n lam k ↔
      Tendsto (fun t ↦ Real.exp (-(ρ - n) * t) * lam t * k t) atTop (𝓝 0) := Iff.rfl

/-- Along the optimal control relation `λ(t) = c(t) ^ (-θ)`, the costate transversality condition
is equivalent to `lim_{t → ∞} exp(-(ρ - n) * t) * c(t) ^ (-θ) * k(t) = 0`. -/
theorem ak_transversal_iff_consumption {ρ n θ : ℝ} {c lam k : ℝ → ℝ}
    (hlam : ∀ t, lam t = c t ^ (-θ)) :
    IsAKTransversal ρ n lam k ↔
      Tendsto (fun t ↦ Real.exp (-(ρ - n) * t) * c t ^ (-θ) * k t) atTop (𝓝 0) := by
  simp [IsAKTransversal, hlam]

/-- Constant consumption growth rate `(c'(t)) / c(t) = (A - δ - ρ) / θ` implied by `λ = c ^ (-θ)`
and the costate equation `λ' = -(A - δ - ρ) λ` for positive differentiable consumption `c`. -/
theorem ak_consumption_growth_rate {A δ ρ θ : ℝ} {c lam : ℝ → ℝ} {t : ℝ}
    (hθ : 0 < θ) (hc_pos : 0 < c t) (hc_diff : DifferentiableAt ℝ c t)
    (hlam_eq : ∀ s, lam s = c s ^ (-θ))
    (hlam_deriv : HasDerivAt lam (-(A - δ - ρ) * lam t) t) :
    deriv c t / c t = (A - δ - ρ) / θ := by
  have hd_rpow : HasDerivAt (fun s ↦ c s ^ (-θ))
      (deriv c t * (-θ * c t ^ (-θ - 1))) t := by
    have h1 := Real.hasDerivAt_rpow_const (x := c t) (p := -θ) (Or.inl hc_pos.ne')
    exact (h1.comp t hc_diff.hasDerivAt).congr_deriv (by ring)
  have hfun : lam = fun s ↦ c s ^ (-θ) := funext hlam_eq
  have heq : deriv c t * (-θ * c t ^ (-θ - 1)) = -(A - δ - ρ) * (c t ^ (-θ)) := by
    rw [hfun] at hlam_deriv
    exact hd_rpow.unique hlam_deriv
  have hpow_split : c t ^ (-θ - 1) * c t = c t ^ (-θ) := by
    have h1 := Real.rpow_sub_one hc_pos.ne' (-θ)
    rw [h1, div_mul_cancel₀ _ hc_pos.ne']
  have hc_rpow_ne : c t ^ (-θ) ≠ 0 := (Real.rpow_pos_of_pos hc_pos (-θ)).ne'
  have hθ_ne : θ ≠ 0 := hθ.ne'
  have hmul : (deriv c t * (-θ) - (-(A - δ - ρ) * c t)) * c t ^ (-θ - 1) * c t = 0 := by
    calc (deriv c t * (-θ) - (-(A - δ - ρ) * c t)) * c t ^ (-θ - 1) * c t
        = deriv c t * (-θ * (c t ^ (-θ - 1) * c t)) +
            (A - δ - ρ) * c t * (c t ^ (-θ - 1) * c t) := by ring
      _ = deriv c t * (-θ * c t ^ (-θ)) + (A - δ - ρ) * c t * c t ^ (-θ) := by
          rw [hpow_split]
      _ = (deriv c t * (-θ * c t ^ (-θ - 1))) * c t + (A - δ - ρ) * c t ^ (-θ) * c t := by
          calc deriv c t * (-θ * c t ^ (-θ)) + (A - δ - ρ) * c t * c t ^ (-θ)
              = deriv c t * (-θ * (c t ^ (-θ - 1) * c t)) +
                  (A - δ - ρ) * c t * c t ^ (-θ) := by rw [hpow_split]
            _ = (deriv c t * (-θ * c t ^ (-θ - 1))) * c t +
                  (A - δ - ρ) * c t ^ (-θ) * c t := by ring
      _ = (-(A - δ - ρ) * c t ^ (-θ)) * c t + (A - δ - ρ) * c t ^ (-θ) * c t := by rw [heq]
      _ = 0 := by ring
  have hmul2 : (deriv c t * (-θ) + (A - δ - ρ) * c t) * c t ^ (-θ) = 0 := by
    have hassoc : (deriv c t * (-θ) - (-(A - δ - ρ) * c t)) * (c t ^ (-θ - 1) * c t) = 0 := by
      linarith
    rw [hpow_split] at hassoc
    linarith
  have hlin : deriv c t * (-θ) + (A - δ - ρ) * c t = 0 :=
    (mul_eq_zero.mp hmul2).resolve_right hc_rpow_ne
  have hc_ne : c t ≠ 0 := hc_pos.ne'
  rw [div_eq_div_iff hc_ne hθ_ne]
  linarith

/-- Feedback control `c*(λ) = λ ^ (-1 / θ)` inverting `λ = c ^ (-θ)` on `λ > 0`. -/
noncomputable def akOptimalControl (θ : ℝ) (_t _k lam : ℝ) : ℝ :=
  lam ^ (-1 / θ)

theorem akOptimalControl_def (θ : ℝ) :
    akOptimalControl θ = fun _t _k lam ↦ lam ^ (-1 / θ) := rfl

@[simp, grind =]
theorem akOptimalControl_apply (θ t k lam : ℝ) :
    akOptimalControl θ t k lam = lam ^ (-1 / θ) := rfl

/-- Reduced scalar current-value Hamiltonian `H*(t, k, λ) = H(t, k, λ, λ ^ (-1 / θ))`. -/
noncomputable def akReducedScalarH (A δ n θ : ℝ) : ℝ → ℝ → ℝ → ℝ :=
  reducedControlHamiltonian (akControlH A δ n θ) (akOptimalControl θ)

theorem akReducedScalarH_def (A δ n θ : ℝ) :
    akReducedScalarH A δ n θ =
      reducedControlHamiltonian (akControlH A δ n θ) (akOptimalControl θ) := rfl

@[simp, grind =]
theorem akReducedScalarH_apply (A δ n θ t k lam : ℝ) :
    akReducedScalarH A δ n θ t k lam =
      ((lam ^ (-1 / θ)) ^ (1 - θ) - 1) / (1 - θ) +
        lam * ((A - δ - n) * k - lam ^ (-1 / θ)) := rfl

/-- Reduced AK phase-space Hamiltonian on `PhaseFun 1`. -/
noncomputable def akReducedH (A δ n θ : ℝ) : PhaseFun 1 :=
  scalarPhaseFun (akReducedScalarH A δ n θ)

theorem akReducedH_def (A δ n θ : ℝ) :
    akReducedH A δ n θ = scalarPhaseFun (akReducedScalarH A δ n θ) := rfl

@[simp, grind =]
theorem akReducedH_apply (A δ n θ t : ℝ) (q p : Fin 1 → ℝ) :
    akReducedH A δ n θ t q p = akReducedScalarH A δ n θ t (q 0) (p 0) := rfl

/-- Current-value linear discount force `Γ(t, k, λ) = (ρ - n) * λ` for the AK model. -/
def akDiscountForce (ρ n : ℝ) : Fin 1 → PhaseFun 1 :=
  scalarForce (fun _ _ lam ↦ (ρ - n) * lam)

theorem akDiscountForce_def (ρ n : ℝ) :
    akDiscountForce ρ n = scalarForce (fun _ _ lam ↦ (ρ - n) * lam) := rfl

@[simp, grind =]
theorem akDiscountForce_apply (ρ n : ℝ) (i : Fin 1) (t : ℝ) (q p : Fin 1 → ℝ) :
    akDiscountForce ρ n i t q p = (ρ - n) * p 0 := rfl

/-- Open positive-costate half-space `Ω = {(t, q, p) | 0 < p 0}` for the reduced AK Hamiltonian. -/
def akPhaseDomain : Set (ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
  {z | 0 < z.2.2 0}

theorem akPhaseDomain_def :
    akPhaseDomain = {z : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) | 0 < z.2.2 0} := rfl

@[simp, grind =]
theorem mem_akPhaseDomain (z : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    z ∈ akPhaseDomain ↔ 0 < z.2.2 0 := Iff.rfl

/-- `akPhaseDomain` is an open subset of extended phase space. -/
theorem isOpen_akPhaseDomain : IsOpen akPhaseDomain := by
  have hcont : Continuous (fun z : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ z.2.2 0) :=
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
      ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ))))).continuous
  exact isOpen_Ioi.preimage hcont

/-- Inversion identity `(c ^ (-θ)) ^ (-1 / θ) = c` for `c > 0` and `θ > 0`. -/
theorem akOptimalControl_of_rpow_neg {θ c : ℝ} (hθ : 0 < θ) (hc : 0 < c) (t k : ℝ) :
    akOptimalControl θ t k (c ^ (-θ)) = c := by
  simp only [akOptimalControl_apply, ← Real.rpow_mul hc.le]
  have hexp : (-θ) * (-1 / θ) = 1 := by
    have hne : θ ≠ 0 := hθ.ne'
    field_simp [hne]
  rw [hexp, Real.rpow_one]

/-- Inversion identity `(lam ^ (-1 / θ)) ^ (-θ) = lam` for `lam > 0` and `θ > 0`. -/
theorem rpow_neg_akOptimalControl {θ lam : ℝ} (hθ : 0 < θ) (hlam : 0 < lam) (t k : ℝ) :
    (akOptimalControl θ t k lam) ^ (-θ) = lam := by
  simp only [akOptimalControl_apply, ← Real.rpow_mul hlam.le]
  have hexp : (-1 / θ) * (-θ) = 1 := by
    have hne : θ ≠ 0 := hθ.ne'
    field_simp [hne]
  rw [hexp, Real.rpow_one]

/-- Evaluated at `λ = c ^ (-θ)` (`c > 0`, `θ > 0`), `akReducedScalarH` agrees with `akControlH`. -/
theorem akReducedScalarH_at_rpow_neg (A δ n : ℝ) {θ c : ℝ} (hθ : 0 < θ) (hc : 0 < c)
    (t k : ℝ) :
    akReducedScalarH A δ n θ t k (c ^ (-θ)) = akControlH A δ n θ t k (c ^ (-θ)) c := by
  change akControlH A δ n θ t k (c ^ (-θ)) (akOptimalControl θ t k (c ^ (-θ))) = _
  rw [akOptimalControl_of_rpow_neg hθ hc]

/-- `C^m` smoothness of `akReducedH` on `akPhaseDomain` for every `m : WithTop ℕ∞` (in particular
`m = 2`). -/
theorem contDiffOn_akReducedH_of_order (A δ n θ : ℝ) (m : WithTop ℕ∞) :
    ContDiffOn ℝ m (uncurryPhaseFun (akReducedH A δ n θ)) akPhaseDomain := by
  intro z hz
  have hp_ne : z.2.2 0 ≠ 0 := hz.ne'
  have hq0 : ContDiffAt ℝ m (fun w : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ w.2.1 0) z :=
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
      ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ))))).contDiff.contDiffAt
  have hp0 : ContDiffAt ℝ m (fun w : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ w.2.2 0) z :=
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
      ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ))))).contDiff.contDiffAt
  have hu : ContDiffAt ℝ m (fun w : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ (w.2.2 0) ^ (-1 / θ)) z :=
    hp0.rpow_const_of_ne hp_ne
  have hu_ne : (z.2.2 0) ^ (-1 / θ) ≠ 0 := (Real.rpow_pos_of_pos hz (-1 / θ)).ne'
  have hu1 : ContDiffAt ℝ m
      (fun w : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ ((w.2.2 0) ^ (-1 / θ)) ^ (1 - θ)) z :=
    hu.rpow_const_of_ne hu_ne
  have hterm1 : ContDiffAt ℝ m
      (fun w : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
        (((w.2.2 0) ^ (-1 / θ)) ^ (1 - θ) - 1) / (1 - θ)) z :=
    (hu1.sub contDiffAt_const).div_const (1 - θ)
  have hterm2 : ContDiffAt ℝ m
      (fun w : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
        w.2.2 0 * ((A - δ - n) * w.2.1 0 - (w.2.2 0) ^ (-1 / θ))) z :=
    hp0.mul ((contDiffAt_const.mul hq0).sub hu)
  exact (hterm1.add hterm2).contDiffWithinAt

/-- `C²` smoothness of `akReducedH` on `akPhaseDomain`. -/
theorem contDiffOn_akReducedH (A δ n θ : ℝ) :
    ContDiffOn ℝ 2 (uncurryPhaseFun (akReducedH A δ n θ)) akPhaseDomain :=
  contDiffOn_akReducedH_of_order A δ n θ 2

/-- `C¹` smoothness of `akDiscountForce` on `akPhaseDomain`. -/
theorem contDiffOn_akDiscountForce (ρ n : ℝ) (i : Fin 1) :
    ContDiffOn ℝ 1 (uncurryPhaseFun (akDiscountForce ρ n i)) akPhaseDomain := by
  have hp0 : ContDiff ℝ 1 (fun w : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ w.2.2 0) :=
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
      ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ))))).contDiff
  exact (contDiff_const.mul hp0).contDiffOn

/-- Partial derivatives of `akReducedScalarH` on `λ > 0` via Pontryagin's envelope theorem. -/
theorem deriv_akReducedScalarH (A δ n : ℝ) {θ t k lam : ℝ}
    (hθ : 0 < θ) (hθ₁ : θ ≠ 1) (hlam : 0 < lam) :
    deriv (fun s ↦ akReducedScalarH A δ n θ s k lam) t = 0 ∧
      deriv (fun x ↦ akReducedScalarH A δ n θ t x lam) k = (A - δ - n) * lam ∧
      deriv (fun l ↦ akReducedScalarH A δ n θ t k l) lam =
        (A - δ - n) * k - lam ^ (-1 / θ) := by
  have hu_pos : 0 < akOptimalControl θ t k lam := Real.rpow_pos_of_pos hlam (-1 / θ)
  have hfoc : deriv (akControlH A δ n θ t k lam) (akOptimalControl θ t k lam) = 0 := by
    rw [(hasDerivAt_akControlH_c A δ n θ t k lam hθ₁ hu_pos).deriv,
      rpow_neg_akOptimalControl hθ hlam, sub_self]
  have ht : deriv (fun s ↦ akReducedScalarH A δ n θ s k lam) t = 0 := by
    simp [akReducedScalarH_apply]
  have hHc_q : DifferentiableAt ℝ
      (fun z : ℝ × ℝ ↦ akControlH A δ n θ t z.1 lam z.2) (k, akOptimalControl θ t k lam) := by
    have hfst : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ z.1) (k, akOptimalControl θ t k lam) :=
      differentiableAt_fst
    have hsnd : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ z.2) (k, akOptimalControl θ t k lam) :=
      differentiableAt_snd
    have hrpow : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ z.2 ^ (1 - θ))
        (k, akOptimalControl θ t k lam) :=
      hsnd.rpow_const (Or.inl hu_pos.ne')
    have hterm1 : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ (z.2 ^ (1 - θ) - 1) / (1 - θ))
        (k, akOptimalControl θ t k lam) := by
      simpa [div_eq_mul_inv] using (hrpow.sub_const 1).mul_const (1 - θ)⁻¹
    have hterm2 : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ lam * ((A - δ - n) * z.1 - z.2))
        (k, akOptimalControl θ t k lam) :=
      (differentiableAt_const lam).mul ((hfst.const_mul (A - δ - n)).sub hsnd)
    exact hterm1.add hterm2
  have hHc_p : DifferentiableAt ℝ
      (fun z : ℝ × ℝ ↦ akControlH A δ n θ t k z.1 z.2) (lam, akOptimalControl θ t k lam) := by
    have hfst : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ z.1) (lam, akOptimalControl θ t k lam) :=
      differentiableAt_fst
    have hsnd : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ z.2) (lam, akOptimalControl θ t k lam) :=
      differentiableAt_snd
    have hrpow : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ z.2 ^ (1 - θ))
        (lam, akOptimalControl θ t k lam) :=
      hsnd.rpow_const (Or.inl hu_pos.ne')
    have hterm1 : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ (z.2 ^ (1 - θ) - 1) / (1 - θ))
        (lam, akOptimalControl θ t k lam) := by
      simpa [div_eq_mul_inv] using (hrpow.sub_const 1).mul_const (1 - θ)⁻¹
    have hterm2 : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ z.1 * ((A - δ - n) * k - z.2))
        (lam, akOptimalControl θ t k lam) :=
      hfst.mul ((differentiableAt_const ((A - δ - n) * k)).sub hsnd)
    exact hterm1.add hterm2
  have hu_q : DifferentiableAt ℝ (fun x ↦ akOptimalControl θ t x lam) k :=
    differentiableAt_const _
  have hu_p : DifferentiableAt ℝ (fun l ↦ akOptimalControl θ t k l) lam :=
    (Real.hasDerivAt_rpow_const (Or.inl hlam.ne')).differentiableAt
  have hq : deriv (fun x ↦ akReducedScalarH A δ n θ t x lam) k = (A - δ - n) * lam := by
    rw [akReducedScalarH, deriv_reducedControlHamiltonian_q hHc_q hu_q hfoc]
    have hd : HasDerivAt
        (fun x ↦ ((akOptimalControl θ t k lam) ^ (1 - θ) - 1) / (1 - θ) +
          lam * ((A - δ - n) * x - akOptimalControl θ t k lam))
        ((A - δ - n) * lam) k := by
      have h1 : HasDerivAt (fun x ↦ (A - δ - n) * x - akOptimalControl θ t k lam)
          (A - δ - n) k := by
        simpa using ((hasDerivAt_id k).const_mul (A - δ - n)).sub_const
          (akOptimalControl θ t k lam)
      simpa [mul_comm] using
        (h1.const_mul lam).const_add (((akOptimalControl θ t k lam) ^ (1 - θ) - 1) / (1 - θ))
    exact hd.deriv
  have hp : deriv (fun l ↦ akReducedScalarH A δ n θ t k l) lam =
      (A - δ - n) * k - lam ^ (-1 / θ) := by
    rw [akReducedScalarH, deriv_reducedControlHamiltonian_p hHc_p hu_p hfoc]
    have hd : HasDerivAt
        (fun l ↦ ((akOptimalControl θ t k lam) ^ (1 - θ) - 1) / (1 - θ) +
          l * ((A - δ - n) * k - akOptimalControl θ t k lam))
        ((A - δ - n) * k - lam ^ (-1 / θ)) lam := by
      simpa [akOptimalControl] using
        ((hasDerivAt_id lam).mul_const ((A - δ - n) * k - akOptimalControl θ t k lam)).const_add
          (((akOptimalControl θ t k lam) ^ (1 - θ) - 1) / (1 - θ))
    exact hd.deriv
  exact ⟨ht, hq, hp⟩

/-- Bridge between `IsCurrentValueHamiltonSolOn` for `akReducedH` and `IsAKFOCSolOn` along positive
consumption paths `c(t) > 0` with `λ(t) = c(t) ^ (-θ)`. -/
theorem ak_isCurrentValueHamiltonSolOn_iff_foc {A δ n ρ θ : ℝ} {c k lam : ℝ → ℝ} {J : Set ℝ}
    (hθ : 0 < θ) (hθ₁ : θ ≠ 1) (hc : ∀ t ∈ J, 0 < c t)
    (hlam : ∀ t ∈ J, lam t = c t ^ (-θ)) :
    IsCurrentValueHamiltonSolOn (akReducedH A δ n θ) (akDiscountForce ρ n)
        (scalarCurve k) (scalarCurve lam) J ↔
      IsAKFOCSolOn A δ n ρ θ c k lam J := by
  rw [akReducedH_def, akDiscountForce_def, isCurrentValueHamiltonSolOn_scalar, isAKFOCSolOn_iff]
  refine forall₂_congr fun t ht ↦ ?_
  have hlam_eq := hlam t ht
  have hlam_pos : 0 < lam t := hlam_eq ▸ Real.rpow_pos_of_pos (hc t ht) (-θ)
  obtain ⟨_, hq_d, hp_d⟩ := deriv_akReducedScalarH A δ n hθ hθ₁ hlam_pos
  have hc_inv : lam t ^ (-1 / θ) = c t := by
    rw [hlam_eq]; exact akOptimalControl_of_rpow_neg hθ (hc t ht) t (k t)
  have hcostate : -((A - δ - n) * lam t) + (ρ - n) * lam t = -(A - δ - ρ) * lam t := by ring
  rw [hp_d, hc_inv, hq_d, hcostate]
  exact ⟨fun ⟨hk', hl'⟩ ↦ ⟨hlam_eq, hk', hl'⟩, fun ⟨_, hk', hl'⟩ ↦ ⟨hk', hl'⟩⟩

/-! ### 2. Linear Independence of Real Powers & Constant-Coefficient ODE Helpers -/

/-- Linear independence of finitely many pairwise-distinct real power functions `x ↦ x ^ p_i`
on `(0, ∞)`. -/
private lemma rpow_linearIndependent_on_Ioi :
    ∀ {m : ℕ} (c p : Fin m → ℝ),
      Function.Injective p →
      (∀ x > 0, ∑ i : Fin m, c i * x ^ p i = 0) →
      ∀ i : Fin m, c i = 0 := by
  intro m
  induction m with
  | zero =>
    intro _ _ _ _ i
    exact Fin.elim0 i
  | succ m ih =>
    intro c p hinj hsum
    have hdiv : ∀ x > 0,
        c 0 + ∑ j : Fin m, c j.succ * x ^ (p j.succ - p 0) = 0 := by
      intro x hx
      have hx0_ne : x ^ p 0 ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
      have h0 := congrArg (· / x ^ p 0) (hsum x hx)
      rw [zero_div, Fin.sum_univ_succ, add_div, Finset.sum_div] at h0
      have hhead : c 0 * x ^ p 0 / x ^ p 0 = c 0 := mul_div_cancel_right₀ _ hx0_ne
      have htail : (∑ j : Fin m, c j.succ * x ^ p j.succ / x ^ p 0) =
          ∑ j : Fin m, c j.succ * x ^ (p j.succ - p 0) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_div_assoc, ← Real.rpow_sub hx]
      rw [hhead, htail] at h0
      exact h0
    have hderiv_zero : ∀ x > 0,
        ∑ j : Fin m, (c j.succ * (p j.succ - p 0)) * x ^ (p j.succ - p 0) = 0 := by
      intro x hx
      let g : ℝ → ℝ := fun y ↦ c 0 + ∑ j : Fin m, c j.succ * y ^ (p j.succ - p 0)
      have hg_ev : g =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) fun y hy ↦ hdiv y hy
      have hg_d0 : HasDerivAt g 0 x := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hg_ev
      have hg_d1 : HasDerivAt g
          (∑ j : Fin m,
            c j.succ * ((p j.succ - p 0) * x ^ (p j.succ - p 0 - 1))) x := by
        have hsum_d : HasDerivAt
            (fun y ↦ ∑ j : Fin m, c j.succ * y ^ (p j.succ - p 0))
            (∑ j : Fin m, c j.succ * ((p j.succ - p 0) * x ^ (p j.succ - p 0 - 1))) x := by
          simpa using HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
            (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul (c j.succ)
        simpa [g] using hsum_d.const_add (c 0)
      have hd_eq := hg_d1.unique hg_d0
      have hmulx := congrArg (· * x) hd_eq
      rw [zero_mul, Finset.sum_mul] at hmulx
      rw [← hmulx]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hrp : x ^ (p j.succ - p 0 - 1) * x = x ^ (p j.succ - p 0) := by
        have h1 := Real.rpow_sub_one hx.ne' (p j.succ - p 0)
        rw [h1, div_mul_cancel₀ _ hx.ne']
      calc (c j.succ * (p j.succ - p 0)) * x ^ (p j.succ - p 0)
          = c j.succ * (p j.succ - p 0) * (x ^ (p j.succ - p 0 - 1) * x) := by rw [hrp]
        _ = c j.succ * ((p j.succ - p 0) * x ^ (p j.succ - p 0 - 1)) * x := by ring
    have hinj' : Function.Injective (fun j : Fin m ↦ p j.succ - p 0) := by
      intro j₁ j₂ heq
      exact Fin.succ_injective _ (hinj (sub_left_inj.mp heq))
    have hsucc_mul := ih (fun j ↦ c j.succ * (p j.succ - p 0))
      (fun j ↦ p j.succ - p 0) hinj' hderiv_zero
    have hsucc : ∀ j : Fin m, c j.succ = 0 := by
      intro j
      have hne : p j.succ - p 0 ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ Fin.succ_ne_zero j (hinj h)
      exact (mul_eq_zero.mp (hsucc_mul j)).resolve_right hne
    have hc0 : c 0 = 0 := by
      have h1 := hdiv 1 zero_lt_one
      have hz : ∑ j : Fin m, c j.succ * (1 : ℝ) ^ (p j.succ - p 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hsucc j, zero_mul]
      rw [hz, add_zero] at h1
      exact h1
    intro i
    refine Fin.cases hc0 hsucc i

/-- Constant-function characterization on `ℝ`: if `f` has zero derivative everywhere on `ℝ`, then
`f t = f 0` for all `t`. -/
private lemma eq_eval_zero_of_hasDerivAt_zero {f : ℝ → ℝ} (hf : ∀ t, HasDerivAt f 0 t) (t : ℝ) :
    f t = f 0 :=
  isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
    (fun s _ ↦ (hf s).differentiableAt.differentiableWithinAt)
    (fun s _ ↦ (hf s).deriv) (mem_univ t) (mem_univ 0)

/-- General solution of a homogeneous first-order linear ODE `f'(t) = r * f(t)` on `ℝ`. -/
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
    have hd : ∀ t, HasDerivAt (fun s ↦ C * Real.exp (r * s)) (r * (C * Real.exp (r * t))) t := by
      intro t
      have hexp : HasDerivAt (fun s ↦ Real.exp (r * s)) (r * Real.exp (r * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul r).exp
      simpa [mul_left_comm, mul_assoc] using hexp.const_mul C
    exact ⟨fun t ↦ (hd t).differentiableAt, fun t ↦ (hd t).deriv⟩

/-- General solution of a homogeneous second-order linear ODE `(D - r₁)(D - r₂) f = 0` on `ℝ`
when the characteristic roots `r₁ ≠ r₂` are distinct. -/
private lemma secondOrder_linear_ode_iff {r₁ r₂ : ℝ} (hne : r₂ - r₁ ≠ 0) {f : ℝ → ℝ} :
    (Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧
        ∀ t, deriv (deriv f) t - (r₁ + r₂) * deriv f t + r₁ * r₂ * f t = 0) ↔
      ∃ c₁ c₂ : ℝ, ∀ t, f t = c₁ * Real.exp (r₁ * t) + c₂ * Real.exp (r₂ * t) := by
  constructor
  · rintro ⟨hf, hdf, hode⟩
    let u : ℝ → ℝ := fun t ↦ deriv f t - r₁ * f t
    have hu_diff : Differentiable ℝ u := hdf.sub (hf.const_mul r₁)
    have hu_ode : ∀ t, deriv u t = r₂ * u t := by
      intro t
      have hd : HasDerivAt u (deriv (deriv f) t - r₁ * deriv f t) t :=
        (hdf t).hasDerivAt.sub ((hf t).hasDerivAt.const_mul r₁)
      rw [hd.deriv]
      have h0 := hode t
      simp only [u]
      linarith
    obtain ⟨C, hC⟩ := firstOrder_linear_ode_iff.mp ⟨hu_diff, hu_ode⟩
    let c₂ : ℝ := C / (r₂ - r₁)
    let v : ℝ → ℝ := fun t ↦ f t - c₂ * Real.exp (r₂ * t)
    have hexp₂ : ∀ t, HasDerivAt (fun s ↦ c₂ * Real.exp (r₂ * s))
        (c₂ * (r₂ * Real.exp (r₂ * t))) t := by
      intro t
      have h1 : HasDerivAt (fun s ↦ Real.exp (r₂ * s)) (r₂ * Real.exp (r₂ * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul r₂).exp
      exact h1.const_mul c₂
    have hv_diff : Differentiable ℝ v := hf.sub fun t ↦ (hexp₂ t).differentiableAt
    have hv_ode : ∀ t, deriv v t = r₁ * v t := by
      intro t
      have hd : HasDerivAt v (deriv f t - c₂ * (r₂ * Real.exp (r₂ * t))) t :=
        (hf t).hasDerivAt.sub (hexp₂ t)
      rw [hd.deriv]
      have hut : deriv f t - r₁ * f t = C * Real.exp (r₂ * t) := hC t
      have hc₂ : c₂ * (r₂ - r₁) = C := div_mul_cancel₀ C hne
      simp only [v]
      calc deriv f t - c₂ * (r₂ * Real.exp (r₂ * t))
          = r₁ * f t + C * Real.exp (r₂ * t) - c₂ * r₂ * Real.exp (r₂ * t) := by linarith
        _ = r₁ * f t + c₂ * (r₂ - r₁) * Real.exp (r₂ * t) - c₂ * r₂ * Real.exp (r₂ * t) := by
            rw [hc₂]
        _ = r₁ * (f t - c₂ * Real.exp (r₂ * t)) := by ring
    obtain ⟨c₁, hc₁⟩ := firstOrder_linear_ode_iff.mp ⟨hv_diff, hv_ode⟩
    refine ⟨c₁, c₂, fun t ↦ ?_⟩
    have hvt := hc₁ t
    simp only [v] at hvt
    linarith
  · rintro ⟨c₁, c₂, hsol⟩
    have hfun : f = fun t ↦ c₁ * Real.exp (r₁ * t) + c₂ * Real.exp (r₂ * t) := funext hsol
    rw [hfun]
    have hd1 : ∀ t, HasDerivAt (fun s ↦ c₁ * Real.exp (r₁ * s) + c₂ * Real.exp (r₂ * s))
        (c₁ * r₁ * Real.exp (r₁ * t) + c₂ * r₂ * Real.exp (r₂ * t)) t := by
      intro t
      have e1 : HasDerivAt (fun s ↦ Real.exp (r₁ * s)) (r₁ * Real.exp (r₁ * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul r₁).exp
      have e2 : HasDerivAt (fun s ↦ Real.exp (r₂ * s)) (r₂ * Real.exp (r₂ * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul r₂).exp
      exact ((e1.const_mul c₁).add (e2.const_mul c₂)).congr_deriv (by ring)
    have hdf_eq : deriv (fun s ↦ c₁ * Real.exp (r₁ * s) + c₂ * Real.exp (r₂ * s)) =
        fun t ↦ c₁ * r₁ * Real.exp (r₁ * t) + c₂ * r₂ * Real.exp (r₂ * t) :=
      funext fun t ↦ (hd1 t).deriv
    have hd2 : ∀ t, HasDerivAt (fun s ↦ c₁ * r₁ * Real.exp (r₁ * s) + c₂ * r₂ * Real.exp (r₂ * s))
        (c₁ * r₁ ^ 2 * Real.exp (r₁ * t) + c₂ * r₂ ^ 2 * Real.exp (r₂ * t)) t := by
      intro t
      have e1 : HasDerivAt (fun s ↦ Real.exp (r₁ * s)) (r₁ * Real.exp (r₁ * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul r₁).exp
      have e2 : HasDerivAt (fun s ↦ Real.exp (r₂ * s)) (r₂ * Real.exp (r₂ * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul r₂).exp
      have h := (e1.const_mul (c₁ * r₁)).add (e2.const_mul (c₂ * r₂))
      exact h.congr_deriv (by ring)
    refine ⟨fun t ↦ (hd1 t).differentiableAt, ?_, fun t ↦ ?_⟩
    · rw [hdf_eq]; exact fun t ↦ (hd2 t).differentiableAt
    · rw [hdf_eq, (hd2 t).deriv]; ring

end Papers.arxiv_1306_2740
