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

public import Papers.arxiv_1306_2740.PhaseCalculus

/-!
# Partial Hamiltonian Operators, Conservation Theorems & Scalar/Control Bridges

This module formalizes the partial Hamiltonian determining equation, Identities `(a)` and `(b)`,
Theorem 2 (canonical Hamiltonian Noether theorem), Theorem 3 (current-value partial Hamiltonian
conservation equivalence), the Legendre charge bridge to `TauCeti.noetherCharge`, scalar and
Pontryagin control-envelope bridges, and a non-degenerate `n = 2` coupled discounted oscillator
benchmark from Section 2 of R. Naz, F. M. Mahomed, and Azam Chaudhry,
*"A Partial Hamiltonian Approach for Current Value Hamiltonian Systems"* (`arXiv:1306.2740v1`),
under standard Lean axioms.

## Main declarations

- `noetherIntegral`, `totalDeriv_hamiltonian_on_currentValue`,
  `partialHamiltonian_fundamental_identity`, `SatisfiesPartialHamiltonianEqAt`,
  `SatisfiesPartialHamiltonianEqOn`, `IsPartialHamiltonianOperatorOn`,
  `IsFirstIntegralOfCurrentValueOn`, `hasDerivAt_noetherIntegral_zero_iff`,
  `theorem3_partialHamiltonian_iff_firstIntegral`, `theorem2_canonicalNoether_iff_firstIntegral`,
  `noetherIntegral_eq_tauCeti_noetherCharge`: partial Hamiltonian operators, fundamental identity,
  bidirectional Noether-type conservation theorems, and Legendre charge bridge.
- `scalarPhaseFun`, `scalarGenerator`, `scalarForce`, `scalarCurve`, `reducedControlHamiltonian`,
  `coupledOscillatorHamiltonian`, `discountForce`, `discountedRotationGenerator`: scalar and
  Pontryagin control-envelope bridges plus a non-degenerate `n = 2` coupled benchmark.

## Source correspondence

- Equation `(10)` and Theorem 2: `noetherIntegral`, `IsFirstIntegralOfCanonicalOn`,
  `theorem2_canonicalNoether_iff_firstIntegral`.
- Equation `(12a)`, Definition 1, and linear combinations: `SatisfiesPartialHamiltonianEqAt`,
  `SatisfiesPartialHamiltonianEqOn`, `IsPartialHamiltonianOperatorOn`,
  `SatisfiesPartialHamiltonianEqOn.linear_combination`,
  `IsPartialHamiltonianOperatorOn.linear_combination`.
- Equations `(a)`–`(b)`, Theorem 3, and Legendre Remark: `totalDeriv_hamiltonian_on_currentValue`,
  `partialHamiltonian_fundamental_identity`, `hasDerivAt_noetherIntegral_zero_iff`,
  `theorem3_partialHamiltonian_iff_firstIntegral`, `noetherIntegral_eq_tauCeti_noetherCharge`.
-/

@[expose] public section

open Filter Interval MeasureTheory Metric Set Topology
open scoped ContDiff

namespace Papers.arxiv_1306_2740

/-! ### 5. Identities `(a)` & `(b)`, Partial Hamiltonian Operators, Theorem 3 & Theorem 2 -/

section PartialHamiltonianTheory

variable {n : ℕ}

/-- First integral formula `I(t, q, p) = ∑_i p_i η^i(t, q, p) - ξ(t, q, p) H(t, q, p) - B(t, q, p)`
associated with a generator `X = (ξ, η, ζ)` and gauge function `B`. -/
def noetherIntegral (X : PhaseGenerator n) (B H : PhaseFun n) : PhaseFun n :=
  fun t q p ↦ (∑ i, p i * X.stateCoeff i t q p) - X.timeCoeff t q p * H t q p - B t q p

theorem noetherIntegral_def (X : PhaseGenerator n) (B H : PhaseFun n) :
    noetherIntegral X B H =
      fun t q p ↦ (∑ i, p i * X.stateCoeff i t q p) - X.timeCoeff t q p * H t q p - B t q p :=
  rfl

@[simp, grind =]
theorem noetherIntegral_apply (X : PhaseGenerator n) (B H : PhaseFun n) (t : ℝ)
    (q p : Fin n → ℝ) :
    noetherIntegral X B H t q p =
      (∑ i, p i * X.stateCoeff i t q p) - X.timeCoeff t q p * H t q p - B t q p := rfl

/-- Linearity of `noetherIntegral` under zero generator and zero gauge. -/
theorem noetherIntegral_zero (H : PhaseFun n) :
    noetherIntegral (0 : PhaseGenerator n) 0 H = 0 := by
  ext t q p; simp [noetherIntegral_apply]

/-- Additivity of `noetherIntegral` in `(X, B)`. -/
theorem noetherIntegral_add (X Y : PhaseGenerator n) (B₁ B₂ H : PhaseFun n) :
    noetherIntegral (X + Y) (B₁ + B₂) H =
      noetherIntegral X B₁ H + noetherIntegral Y B₂ H := by
  ext t q p
  simp only [noetherIntegral_apply, PhaseGenerator.add_timeCoeff, PhaseGenerator.add_stateCoeff,
    Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring

/-- Scalar multiplication of `noetherIntegral` in `(X, B)`. -/
theorem noetherIntegral_smul (c : ℝ) (X : PhaseGenerator n) (B H : PhaseFun n) :
    noetherIntegral (c • X) (c • B) H = c • noetherIntegral X B H := by
  ext t q p
  simp only [noetherIntegral_apply, PhaseGenerator.smul_timeCoeff, PhaseGenerator.smul_stateCoeff,
    Pi.smul_apply, smul_eq_mul]
  have hsum : (∑ i, p i * (c * X.stateCoeff i t q p)) =
      c * ∑ i, p i * X.stateCoeff i t q p := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]; ring

/-- Identity `(a)`: on any jet satisfying `q̇^i = ∂H/∂p_i` and `ṗ_i = -∂H/∂q^i + Γ_i`, the total
derivative of `H` reduces to `∂H/∂t + ∑_i Γ_i (∂H/∂p_i)`. -/
theorem totalDeriv_hamiltonian_on_currentValue {H : PhaseFun n} {Γ : Fin n → PhaseFun n}
    {t : ℝ} {q p qdot pdot : Fin n → ℝ}
    (hq : ∀ i, qdot i = partialP H i t q p)
    (hp : ∀ i, pdot i = -partialQ H i t q p + Γ i t q p) :
    totalDeriv H t q p qdot pdot =
      partialT H t q p + ∑ i, Γ i t q p * partialP H i t q p := by
  rw [totalDeriv_apply]
  have hQ : (∑ i, qdot i * partialQ H i t q p) = ∑ i, partialP H i t q p * partialQ H i t q p :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hq i]
  have hP : (∑ i, pdot i * partialP H i t q p) =
      (∑ i, -(partialP H i t q p * partialQ H i t q p)) +
        ∑ i, Γ i t q p * partialP H i t q p := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hp i]; ring
  rw [hQ, hP, Finset.sum_neg_distrib]; ring

private lemma totalDeriv_noetherIntegral_expansion {X : PhaseGenerator n} {B H : PhaseFun n}
    {t : ℝ} {q p qdot pdot : Fin n → ℝ}
    (hH : DifferentiableAt ℝ (uncurryPhaseFun H) (t, q, p))
    (hB : DifferentiableAt ℝ (uncurryPhaseFun B) (t, q, p))
    (hξ : DifferentiableAt ℝ (uncurryPhaseFun X.timeCoeff) (t, q, p))
    (hη : ∀ i, DifferentiableAt ℝ (uncurryPhaseFun (X.stateCoeff i)) (t, q, p)) :
    totalDeriv (noetherIntegral X B H) t q p qdot pdot =
      (∑ i, (pdot i * X.stateCoeff i t q p + p i * totalDeriv (X.stateCoeff i) t q p qdot pdot)) -
        (X.timeCoeff t q p * totalDeriv H t q p qdot pdot +
          totalDeriv X.timeCoeff t q p qdot pdot * H t q p) -
        totalDeriv B t q p qdot pdot := by
  have hP_diff (i : Fin n) :
      DifferentiableAt ℝ (uncurryPhaseFun (fun _ _ p' ↦ p' i)) (t, q, p) :=
    (((ContinuousLinearMap.proj (R := ℝ) i).comp
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))).comp
      (ContinuousLinearMap.snd ℝ ℝ ((Fin n → ℝ) × (Fin n → ℝ)))).differentiableAt
  have hterm_diff (i : Fin n) :
      DifferentiableAt ℝ (uncurryPhaseFun (fun t' q' p' ↦ p' i * X.stateCoeff i t' q' p'))
        (t, q, p) := (hP_diff i).mul (hη i)
  have hsum_diff :
      DifferentiableAt ℝ (uncurryPhaseFun (fun t' q' p' ↦ ∑ i, p' i * X.stateCoeff i t' q' p'))
        (t, q, p) := by
    have : uncurryPhaseFun (fun t' q' p' ↦ ∑ i, p' i * X.stateCoeff i t' q' p') =
        fun z ↦ ∑ i, uncurryPhaseFun (fun t' q' p' ↦ p' i * X.stateCoeff i t' q' p') z := rfl
    rw [this]; exact DifferentiableAt.fun_sum fun i _ ↦ hterm_diff i
  have hmul_diff : DifferentiableAt ℝ (uncurryPhaseFun (X.timeCoeff * H)) (t, q, p) :=
    hξ.mul hH
  have hsub_diff :
      DifferentiableAt ℝ
        (uncurryPhaseFun ((fun t' q' p' ↦ ∑ i, p' i * X.stateCoeff i t' q' p') -
          X.timeCoeff * H)) (t, q, p) := hsum_diff.sub hmul_diff
  have hfun : noetherIntegral X B H =
      ((fun t' q' p' ↦ ∑ i, p' i * X.stateCoeff i t' q' p') - X.timeCoeff * H) - B := by
    ext t' q' p'; simp [noetherIntegral_apply]
  rw [hfun, totalDeriv_sub qdot pdot hsub_diff hB, totalDeriv_sub qdot pdot hsum_diff hmul_diff,
    totalDeriv_mul qdot pdot hξ hH, totalDeriv_sum Finset.univ qdot pdot fun i _ ↦ hterm_diff i]
  have hterm_D (i : Fin n) :
      totalDeriv (fun t' q' p' ↦ p' i * X.stateCoeff i t' q' p') t q p qdot pdot =
        pdot i * X.stateCoeff i t q p + p i * totalDeriv (X.stateCoeff i) t q p qdot pdot := by
    have hprod : (fun t' q' p' ↦ p' i * X.stateCoeff i t' q' p') =
        (fun _ _ p' ↦ p' i) * X.stateCoeff i := rfl
    rw [hprod, totalDeriv_mul qdot pdot (hP_diff i) (hη i), totalDeriv_coordP i t q p qdot pdot]
    ring
  simp_rw [hterm_D]

/-- Identity `(b)`: off-shell fundamental identity linking the partial Hamiltonian determining
equation, the current-value Hamilton equations, and `D(I) = D(p_i η^i - ξ H - B)` for arbitrary
jets `(t, q, p, qdot, pdot)`. -/
theorem partialHamiltonian_fundamental_identity {X : PhaseGenerator n} {H B : PhaseFun n}
    {Γ : Fin n → PhaseFun n} {t : ℝ} {q p qdot pdot : Fin n → ℝ}
    (hH : DifferentiableAt ℝ (uncurryPhaseFun H) (t, q, p))
    (hB : DifferentiableAt ℝ (uncurryPhaseFun B) (t, q, p))
    (hξ : DifferentiableAt ℝ (uncurryPhaseFun X.timeCoeff) (t, q, p))
    (hη : ∀ i, DifferentiableAt ℝ (uncurryPhaseFun (X.stateCoeff i)) (t, q, p)) :
    (∑ i, X.costateCoeff i t q p * qdot i) +
        (∑ i, p i * totalDeriv (X.stateCoeff i) t q p qdot pdot) -
        X.apply H t q p - H t q p * totalDeriv X.timeCoeff t q p qdot pdot -
        totalDeriv B t q p qdot pdot -
        ∑ i, (X.stateCoeff i t q p - X.timeCoeff t q p * partialP H i t q p) * (-Γ i t q p) =
      X.timeCoeff t q p *
          (totalDeriv H t q p qdot pdot - partialT H t q p - ∑ i, Γ i t q p * partialP H i t q p) -
        (∑ i, X.stateCoeff i t q p * (pdot i + partialQ H i t q p - Γ i t q p)) +
        (∑ i, X.costateCoeff i t q p * (qdot i - partialP H i t q p)) +
        totalDeriv (noetherIntegral X B H) t q p qdot pdot := by
  rw [totalDeriv_noetherIntegral_expansion hH hB hξ hη, totalDeriv_apply H,
    PhaseGenerator.apply_eval]
  have h1 : (∑ x, (pdot x * X.stateCoeff x t q p +
      p x * totalDeriv (X.stateCoeff x) t q p qdot pdot)) =
      (∑ x, X.stateCoeff x t q p * pdot x) +
        ∑ x, p x * totalDeriv (X.stateCoeff x) t q p qdot pdot := by
    rw [Finset.sum_add_distrib]
    exact congrArg (· + _) (Finset.sum_congr rfl fun x _ ↦ mul_comm _ _)
  have h2 : (∑ x, X.stateCoeff x t q p * (pdot x + partialQ H x t q p - Γ x t q p)) =
      ((∑ x, X.stateCoeff x t q p * pdot x) +
        ∑ x, X.stateCoeff x t q p * partialQ H x t q p) -
        ∑ x, X.stateCoeff x t q p * Γ x t q p := by
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h3 : (∑ x, X.costateCoeff x t q p * (qdot x - partialP H x t q p)) =
      (∑ x, X.costateCoeff x t q p * qdot x) -
        ∑ x, X.costateCoeff x t q p * partialP H x t q p := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have h4 : (∑ x, (X.stateCoeff x t q p - X.timeCoeff t q p * partialP H x t q p) *
      (-Γ x t q p)) =
      (∑ x, -(X.stateCoeff x t q p * Γ x t q p)) +
        ∑ x, X.timeCoeff t q p * (Γ x t q p * partialP H x t q p) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  have h5 : X.timeCoeff t q p *
      (partialT H t q p + (∑ i, qdot i * partialQ H i t q p) +
        ∑ i, pdot i * partialP H i t q p) =
      X.timeCoeff t q p * partialT H t q p +
        (∑ i, X.timeCoeff t q p * (qdot i * partialQ H i t q p)) +
        ∑ i, X.timeCoeff t q p * (pdot i * partialP H i t q p) := by
    simp only [mul_add, Finset.mul_sum]
  have h6 : X.timeCoeff t q p *
      ((partialT H t q p + (∑ i, qdot i * partialQ H i t q p) +
        ∑ i, pdot i * partialP H i t q p) - partialT H t q p -
        ∑ i, Γ i t q p * partialP H i t q p) =
      (∑ i, X.timeCoeff t q p * (qdot i * partialQ H i t q p)) +
        (∑ i, X.timeCoeff t q p * (pdot i * partialP H i t q p)) -
        ∑ i, X.timeCoeff t q p * (Γ i t q p * partialP H i t q p) := by
    simp only [mul_sub, mul_add, Finset.mul_sum]; ring
  rw [h1, h2, h3, h4, h5, h6]
  simp only [Finset.sum_neg_distrib]
  ring

/-- Pointwise partial Hamiltonian determining equation `(12a)` at `(t, q, p)` along the
current-value Hamilton jet `q̇^i = ∂H/∂p_i`, `ṗ_i = -∂H/∂q^i + Γ_i`. -/
def SatisfiesPartialHamiltonianEqAt (X : PhaseGenerator n) (B H : PhaseFun n)
    (Γ : Fin n → PhaseFun n) (t : ℝ) (q p : Fin n → ℝ) : Prop :=
  let qdot := fun i ↦ partialP H i t q p
  let pdot := fun i ↦ -partialQ H i t q p + Γ i t q p
  (∑ i, X.costateCoeff i t q p * partialP H i t q p) +
      (∑ i, p i * totalDeriv (X.stateCoeff i) t q p qdot pdot) -
      X.apply H t q p - H t q p * totalDeriv X.timeCoeff t q p qdot pdot =
    totalDeriv B t q p qdot pdot +
      ∑ i, (X.stateCoeff i t q p - X.timeCoeff t q p * partialP H i t q p) * (-Γ i t q p)

theorem satisfiesPartialHamiltonianEqAt_def (X : PhaseGenerator n) (B H : PhaseFun n)
    (Γ : Fin n → PhaseFun n) (t : ℝ) (q p : Fin n → ℝ) :
    SatisfiesPartialHamiltonianEqAt X B H Γ t q p ↔
      let qdot := fun i ↦ partialP H i t q p
      let pdot := fun i ↦ -partialQ H i t q p + Γ i t q p
      (∑ i, X.costateCoeff i t q p * partialP H i t q p) +
          (∑ i, p i * totalDeriv (X.stateCoeff i) t q p qdot pdot) -
          X.apply H t q p - H t q p * totalDeriv X.timeCoeff t q p qdot pdot =
        totalDeriv B t q p qdot pdot +
          ∑ i, (X.stateCoeff i t q p - X.timeCoeff t q p * partialP H i t q p) * (-Γ i t q p) :=
  Iff.rfl

/-- Domain-level partial Hamiltonian determining equation for `(X, B)` on `Ω`. -/
def SatisfiesPartialHamiltonianEqOn (X : PhaseGenerator n) (B H : PhaseFun n)
    (Γ : Fin n → PhaseFun n) (Ω : Set (ℝ × (Fin n → ℝ) × (Fin n → ℝ))) : Prop :=
  ∀ z ∈ Ω, SatisfiesPartialHamiltonianEqAt X B H Γ z.1 z.2.1 z.2.2

/-- A generator `X` is a **partial Hamiltonian operator** for `(H, Γ)` on `Ω` if there exists a
`C¹` gauge function `B` on `Ω` satisfying the partial Hamiltonian determining equation on `Ω`. -/
def IsPartialHamiltonianOperatorOn (X : PhaseGenerator n) (H : PhaseFun n)
    (Γ : Fin n → PhaseFun n) (Ω : Set (ℝ × (Fin n → ℝ) × (Fin n → ℝ))) : Prop :=
  ∃ B : PhaseFun n, ContDiffOn ℝ 1 (uncurryPhaseFun B) Ω ∧
    SatisfiesPartialHamiltonianEqOn X B H Γ Ω

@[simp, grind =]
theorem satisfiesPartialHamiltonianEqAt_zero_force (X : PhaseGenerator n) (B H : PhaseFun n)
    (t : ℝ) (q p : Fin n → ℝ) :
    SatisfiesPartialHamiltonianEqAt X B H 0 t q p ↔
      let qdot := fun i ↦ partialP H i t q p
      let pdot := fun i ↦ -partialQ H i t q p
      actionVariation X H t q p qdot pdot = totalDeriv B t q p qdot pdot := by
  simp [SatisfiesPartialHamiltonianEqAt, actionVariation_apply]

/-- Linear-combination closure of the partial Hamiltonian determining equation: addition. -/
theorem SatisfiesPartialHamiltonianEqAt.add {X Y : PhaseGenerator n} {B₁ B₂ H : PhaseFun n}
    {Γ : Fin n → PhaseFun n} {t : ℝ} {q p : Fin n → ℝ}
    (hB₁ : DifferentiableAt ℝ (uncurryPhaseFun B₁) (t, q, p))
    (hB₂ : DifferentiableAt ℝ (uncurryPhaseFun B₂) (t, q, p))
    (hξ₁ : DifferentiableAt ℝ (uncurryPhaseFun X.timeCoeff) (t, q, p))
    (hξ₂ : DifferentiableAt ℝ (uncurryPhaseFun Y.timeCoeff) (t, q, p))
    (hη₁ : ∀ i, DifferentiableAt ℝ (uncurryPhaseFun (X.stateCoeff i)) (t, q, p))
    (hη₂ : ∀ i, DifferentiableAt ℝ (uncurryPhaseFun (Y.stateCoeff i)) (t, q, p))
    (hX : SatisfiesPartialHamiltonianEqAt X B₁ H Γ t q p)
    (hY : SatisfiesPartialHamiltonianEqAt Y B₂ H Γ t q p) :
    SatisfiesPartialHamiltonianEqAt (X + Y) (B₁ + B₂) H Γ t q p := by
  rw [satisfiesPartialHamiltonianEqAt_def] at hX hY ⊢
  set qdot := fun i ↦ partialP H i t q p
  set pdot := fun i ↦ -partialQ H i t q p + Γ i t q p
  have hB := totalDeriv_add qdot pdot hB₁ hB₂
  have hξ := totalDeriv_add qdot pdot hξ₁ hξ₂
  have hη (i : Fin n) := totalDeriv_add qdot pdot (hη₁ i) (hη₂ i)
  have hXY := PhaseGenerator.add_apply X Y H t q p
  have hsum1 : (∑ i, (X + Y).costateCoeff i t q p * partialP H i t q p) =
      (∑ i, X.costateCoeff i t q p * partialP H i t q p) +
        ∑ i, Y.costateCoeff i t q p * partialP H i t q p := by
    simp only [PhaseGenerator.add_costateCoeff, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hsum2 : (∑ i, p i * totalDeriv ((X + Y).stateCoeff i) t q p qdot pdot) =
      (∑ i, p i * totalDeriv (X.stateCoeff i) t q p qdot pdot) +
        ∑ i, p i * totalDeriv (Y.stateCoeff i) t q p qdot pdot := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      have hi : ((X + Y).stateCoeff i) = X.stateCoeff i + Y.stateCoeff i := rfl
      rw [hi, hη i]; ring
  have hsum3 : (∑ i, ((X + Y).stateCoeff i t q p -
        (X + Y).timeCoeff t q p * partialP H i t q p) * (-Γ i t q p)) =
      (∑ i, (X.stateCoeff i t q p - X.timeCoeff t q p * partialP H i t q p) * (-Γ i t q p)) +
        ∑ i, (Y.stateCoeff i t q p - Y.timeCoeff t q p * partialP H i t q p) * (-Γ i t q p) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [PhaseGenerator.add_stateCoeff, PhaseGenerator.add_timeCoeff, Pi.add_apply]; ring
  have hsum3' : (∑ i, ((X + Y).stateCoeff i t q p -
        (X.timeCoeff + Y.timeCoeff) t q p * partialP H i t q p) * (-Γ i t q p)) =
      (∑ i, (X.stateCoeff i t q p - X.timeCoeff t q p * partialP H i t q p) * (-Γ i t q p)) +
        ∑ i, (Y.stateCoeff i t q p - Y.timeCoeff t q p * partialP H i t q p) * (-Γ i t q p) :=
    hsum3
  change (∑ i, (X + Y).costateCoeff i t q p * partialP H i t q p) +
      (∑ i, p i * totalDeriv ((X + Y).stateCoeff i) t q p qdot pdot) -
      (X + Y).apply H t q p - H t q p * totalDeriv (X + Y).timeCoeff t q p qdot pdot =
    totalDeriv (B₁ + B₂) t q p qdot pdot +
      ∑ i, ((X + Y).stateCoeff i t q p -
        (X + Y).timeCoeff t q p * partialP H i t q p) * (-Γ i t q p)
  rw [hsum1, hsum2, hXY, PhaseGenerator.add_timeCoeff, hξ, hB, hsum3']
  linarith

/-- Linear-combination closure of the partial Hamiltonian determining equation: scalar
multiplication. -/
theorem SatisfiesPartialHamiltonianEqAt.smul (c : ℝ) {X : PhaseGenerator n} {B H : PhaseFun n}
    {Γ : Fin n → PhaseFun n} {t : ℝ} {q p : Fin n → ℝ}
    (hX : SatisfiesPartialHamiltonianEqAt X B H Γ t q p) :
    SatisfiesPartialHamiltonianEqAt (c • X) (c • B) H Γ t q p := by
  rw [satisfiesPartialHamiltonianEqAt_def] at hX ⊢
  set qdot := fun i ↦ partialP H i t q p
  set pdot := fun i ↦ -partialQ H i t q p + Γ i t q p
  have hB := totalDeriv_smul c B t q p qdot pdot
  have hξ := totalDeriv_smul c X.timeCoeff t q p qdot pdot
  have hη (i : Fin n) := totalDeriv_smul c (X.stateCoeff i) t q p qdot pdot
  have hcX := PhaseGenerator.smul_apply c X H t q p
  have hsum1 : (∑ i, (c • X).costateCoeff i t q p * partialP H i t q p) =
      c * ∑ i, X.costateCoeff i t q p * partialP H i t q p := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul]; ring
  have hsum2 : (∑ i, p i * totalDeriv ((c • X).stateCoeff i) t q p qdot pdot) =
      c * ∑ i, p i * totalDeriv (X.stateCoeff i) t q p qdot pdot := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      have hi : ((c • X).stateCoeff i) = c • X.stateCoeff i := rfl
      rw [hi, hη i]; ring
  have hsum3 : (∑ i, ((c • X).stateCoeff i t q p -
        (c • X).timeCoeff t q p * partialP H i t q p) * (-Γ i t q p)) =
      c * ∑ i, (X.stateCoeff i t q p - X.timeCoeff t q p * partialP H i t q p) * (-Γ i t q p) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [PhaseGenerator.smul_stateCoeff, PhaseGenerator.smul_timeCoeff, Pi.smul_apply,
        smul_eq_mul]; ring
  have hsum3' : (∑ i, ((c • X).stateCoeff i t q p -
        (c • X.timeCoeff) t q p * partialP H i t q p) * (-Γ i t q p)) =
      c * ∑ i, (X.stateCoeff i t q p - X.timeCoeff t q p * partialP H i t q p) * (-Γ i t q p) :=
    hsum3
  change (∑ i, (c • X).costateCoeff i t q p * partialP H i t q p) +
      (∑ i, p i * totalDeriv ((c • X).stateCoeff i) t q p qdot pdot) -
      (c • X).apply H t q p - H t q p * totalDeriv (c • X).timeCoeff t q p qdot pdot =
    totalDeriv (c • B) t q p qdot pdot +
      ∑ i, ((c • X).stateCoeff i t q p -
        (c • X).timeCoeff t q p * partialP H i t q p) * (-Γ i t q p)
  rw [hsum1, hsum2, hcX, PhaseGenerator.smul_timeCoeff, hξ, hB, hsum3']
  have hscaled := congrArg (c * ·) hX
  linarith

/-- Domain-level linear combination of partial Hamiltonian solutions `(X, B₁)` and `(Y, B₂)`. -/
theorem SatisfiesPartialHamiltonianEqOn.linear_combination (a b : ℝ)
    {X Y : PhaseGenerator n} {B₁ B₂ H : PhaseFun n} {Γ : Fin n → PhaseFun n}
    {Ω : Set (ℝ × (Fin n → ℝ) × (Fin n → ℝ))} (hΩ : IsOpen Ω)
    (hB₁ : ContDiffOn ℝ 1 (uncurryPhaseFun B₁) Ω)
    (hB₂ : ContDiffOn ℝ 1 (uncurryPhaseFun B₂) Ω)
    (hξ₁ : ContDiffOn ℝ 1 (uncurryPhaseFun X.timeCoeff) Ω)
    (hξ₂ : ContDiffOn ℝ 1 (uncurryPhaseFun Y.timeCoeff) Ω)
    (hη₁ : ∀ i, ContDiffOn ℝ 1 (uncurryPhaseFun (X.stateCoeff i)) Ω)
    (hη₂ : ∀ i, ContDiffOn ℝ 1 (uncurryPhaseFun (Y.stateCoeff i)) Ω)
    (hX : SatisfiesPartialHamiltonianEqOn X B₁ H Γ Ω)
    (hY : SatisfiesPartialHamiltonianEqOn Y B₂ H Γ Ω) :
    SatisfiesPartialHamiltonianEqOn (a • X + b • Y) (a • B₁ + b • B₂) H Γ Ω := by
  intro z hz
  have hmem := hΩ.mem_nhds hz
  exact ((hX z hz).smul a).add
    (((hB₁.differentiableOn one_ne_zero z hz).differentiableAt hmem).const_smul a)
    (((hB₂.differentiableOn one_ne_zero z hz).differentiableAt hmem).const_smul b)
    (((hξ₁.differentiableOn one_ne_zero z hz).differentiableAt hmem).const_smul a)
    (((hξ₂.differentiableOn one_ne_zero z hz).differentiableAt hmem).const_smul b)
    (fun i ↦ (((hη₁ i).differentiableOn one_ne_zero z hz).differentiableAt hmem).const_smul a)
    (fun i ↦ (((hη₂ i).differentiableOn one_ne_zero z hz).differentiableAt hmem).const_smul b)
    ((hY z hz).smul b)

/-- Linear combination of two partial Hamiltonian operators on an open domain `Ω` is again a
partial Hamiltonian operator on `Ω`. -/
theorem IsPartialHamiltonianOperatorOn.linear_combination (a b : ℝ)
    {X Y : PhaseGenerator n} {H : PhaseFun n} {Γ : Fin n → PhaseFun n}
    {Ω : Set (ℝ × (Fin n → ℝ) × (Fin n → ℝ))} (hΩ : IsOpen Ω)
    (hξ₁ : ContDiffOn ℝ 1 (uncurryPhaseFun X.timeCoeff) Ω)
    (hξ₂ : ContDiffOn ℝ 1 (uncurryPhaseFun Y.timeCoeff) Ω)
    (hη₁ : ∀ i, ContDiffOn ℝ 1 (uncurryPhaseFun (X.stateCoeff i)) Ω)
    (hη₂ : ∀ i, ContDiffOn ℝ 1 (uncurryPhaseFun (Y.stateCoeff i)) Ω)
    (hX : IsPartialHamiltonianOperatorOn X H Γ Ω)
    (hY : IsPartialHamiltonianOperatorOn Y H Γ Ω) :
    IsPartialHamiltonianOperatorOn (a • X + b • Y) H Γ Ω := by
  rcases hX with ⟨B₁, hB₁, hSat₁⟩
  rcases hY with ⟨B₂, hB₂, hSat₂⟩
  have hcd : ContDiffOn ℝ 1 (uncurryPhaseFun (a • B₁ + b • B₂)) Ω := by
    have heq : uncurryPhaseFun (a • B₁ + b • B₂) =
        fun z ↦ a * uncurryPhaseFun B₁ z + b * uncurryPhaseFun B₂ z := rfl
    rw [heq]
    exact (contDiffOn_const.mul hB₁).add (contDiffOn_const.mul hB₂)
  exact ⟨a • B₁ + b • B₂, hcd,
    SatisfiesPartialHamiltonianEqOn.linear_combination a b hΩ hB₁ hB₂ hξ₁ hξ₂ hη₁ hη₂
      hSat₁ hSat₂⟩

/-- Pointwise trajectory equivalence: along any trajectory `(q, p)` solving the current-value
Hamiltonian system at `t`, the partial Hamiltonian determining equation holds at `(t, q t, p t)`
if and only if `s ↦ noetherIntegral X B H s (q s) (p s)` has derivative `0` at `t`. -/
theorem hasDerivAt_noetherIntegral_zero_iff {X : PhaseGenerator n} {B H : PhaseFun n}
    {Γ : Fin n → PhaseFun n} {q p : ℝ → Fin n → ℝ} {t : ℝ}
    (hH : DifferentiableAt ℝ (uncurryPhaseFun H) (t, q t, p t))
    (hB : DifferentiableAt ℝ (uncurryPhaseFun B) (t, q t, p t))
    (hξ : DifferentiableAt ℝ (uncurryPhaseFun X.timeCoeff) (t, q t, p t))
    (hη : ∀ i, DifferentiableAt ℝ (uncurryPhaseFun (X.stateCoeff i)) (t, q t, p t))
    (hq : HasDerivAt q (fun i ↦ partialP H i t (q t) (p t)) t)
    (hp : HasDerivAt p (fun i ↦ -partialQ H i t (q t) (p t) + Γ i t (q t) (p t)) t) :
    SatisfiesPartialHamiltonianEqAt X B H Γ t (q t) (p t) ↔
      HasDerivAt (fun s ↦ noetherIntegral X B H s (q s) (p s)) 0 t := by
  have hI_diff : DifferentiableAt ℝ (uncurryPhaseFun (noetherIntegral X B H)) (t, q t, p t) := by
    have hP_diff (i : Fin n) :
        DifferentiableAt ℝ (uncurryPhaseFun (fun _ _ p' ↦ p' i)) (t, q t, p t) :=
      (((ContinuousLinearMap.proj (R := ℝ) i).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))).comp
        (ContinuousLinearMap.snd ℝ ℝ ((Fin n → ℝ) × (Fin n → ℝ)))).differentiableAt
    have hsum : DifferentiableAt ℝ
        (uncurryPhaseFun (fun t' q' p' ↦ ∑ i, p' i * X.stateCoeff i t' q' p'))
        (t, q t, p t) := by
      have : uncurryPhaseFun (fun t' q' p' ↦ ∑ i, p' i * X.stateCoeff i t' q' p') =
          fun z ↦ ∑ i, uncurryPhaseFun (fun t' q' p' ↦ p' i * X.stateCoeff i t' q' p') z := rfl
      rw [this]; exact DifferentiableAt.fun_sum fun i _ ↦ (hP_diff i).mul (hη i)
    have hfun : uncurryPhaseFun (noetherIntegral X B H) =
        (uncurryPhaseFun (fun t' q' p' ↦ ∑ i, p' i * X.stateCoeff i t' q' p') -
          uncurryPhaseFun X.timeCoeff * uncurryPhaseFun H) - uncurryPhaseFun B := rfl
    rw [hfun]; exact (hsum.sub (hξ.mul hH)).sub hB
  set qdot := fun i ↦ partialP H i t (q t) (p t)
  set pdot := fun i ↦ -partialQ H i t (q t) (p t) + Γ i t (q t) (p t)
  have hD := hasDerivAt_comp_phaseCurve hI_diff hq hp
  have hid := partialHamiltonian_fundamental_identity (X := X) (H := H) (B := B) (Γ := Γ)
    (t := t) (q := q t) (p := p t) (qdot := qdot) (pdot := pdot) hH hB hξ hη
  have h_a : totalDeriv H t (q t) (p t) qdot pdot - partialT H t (q t) (p t) -
      ∑ i, Γ i t (q t) (p t) * partialP H i t (q t) (p t) = 0 := by
    rw [totalDeriv_hamiltonian_on_currentValue (fun _ ↦ rfl) (fun _ ↦ rfl)]; ring
  have h_q : ∀ i, qdot i - partialP H i t (q t) (p t) = 0 := fun i ↦ sub_self _
  have h_p : ∀ i, pdot i + partialQ H i t (q t) (p t) - Γ i t (q t) (p t) = 0 :=
    fun i ↦ by simp [pdot]
  simp only [h_a, h_q, h_p, mul_zero, Finset.sum_const_zero, sub_zero, add_zero, zero_add] at hid
  rw [satisfiesPartialHamiltonianEqAt_def]
  constructor
  · intro hsat
    have hD_zero : totalDeriv (noetherIntegral X B H) t (q t) (p t) qdot pdot = 0 := by
      have hq' : (∑ i, X.costateCoeff i t (q t) (p t) * qdot i) =
          ∑ i, X.costateCoeff i t (q t) (p t) * partialP H i t (q t) (p t) := rfl
      linarith
    exact hD_zero ▸ hD
  · intro hzero
    have hD_zero : totalDeriv (noetherIntegral X B H) t (q t) (p t) qdot pdot = 0 :=
      hD.unique hzero
    have hq' : (∑ i, X.costateCoeff i t (q t) (p t) * qdot i) =
        ∑ i, X.costateCoeff i t (q t) (p t) * partialP H i t (q t) (p t) := rfl
    linarith

/-- Forward constancy of the Noether integral on any open preconnected interval `J`. -/
theorem noetherIntegral_eq_of_currentValue {X : PhaseGenerator n} {B H : PhaseFun n}
    {Γ : Fin n → PhaseFun n} {q p : ℝ → Fin n → ℝ} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_conn : IsPreconnected J)
    (hH : ∀ t ∈ J, DifferentiableAt ℝ (uncurryPhaseFun H) (t, q t, p t))
    (hB : ∀ t ∈ J, DifferentiableAt ℝ (uncurryPhaseFun B) (t, q t, p t))
    (hξ : ∀ t ∈ J, DifferentiableAt ℝ (uncurryPhaseFun X.timeCoeff) (t, q t, p t))
    (hη : ∀ t ∈ J, ∀ i, DifferentiableAt ℝ (uncurryPhaseFun (X.stateCoeff i)) (t, q t, p t))
    (hsol : IsCurrentValueHamiltonSolOn H Γ q p J)
    (hsat : ∀ t ∈ J, SatisfiesPartialHamiltonianEqAt X B H Γ t (q t) (p t))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    noetherIntegral X B H t₁ (q t₁) (p t₁) = noetherIntegral X B H t₂ (q t₂) (p t₂) := by
  have hderiv : ∀ t ∈ J, HasDerivAt (fun s ↦ noetherIntegral X B H s (q s) (p s)) 0 t :=
    fun t ht ↦ (hasDerivAt_noetherIntegral_zero_iff (hH t ht) (hB t ht) (hξ t ht) (hη t ht)
      (hsol t ht).1 (hsol t ht).2).mp (hsat t ht)
  exact hJ_open.is_const_of_deriv_eq_zero hJ_conn
    (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hderiv t ht).deriv) ht₁ ht₂

/-- `I` is a **first integral** of `(H, Γ)` on `Ω` if it is constant along every solution of the
current-value Hamiltonian system on an open interval `Ioo a b` inside `Ω`. -/
def IsFirstIntegralOfCurrentValueOn (I H : PhaseFun n) (Γ : Fin n → PhaseFun n)
    (Ω : Set (ℝ × (Fin n → ℝ) × (Fin n → ℝ))) : Prop :=
  ∀ ⦃a b : ℝ⦄ ⦃q p : ℝ → Fin n → ℝ⦄,
    (∀ t ∈ Ioo a b, (t, q t, p t) ∈ Ω) →
    IsCurrentValueHamiltonSolOn H Γ q p (Ioo a b) →
    ∀ t₁ ∈ Ioo a b, ∀ t₂ ∈ Ioo a b, I t₁ (q t₁) (p t₁) = I t₂ (q t₂) (p t₂)

/-- `I` is a **first integral** of the canonical Hamilton system `H` on `Ω` (the `Γ = 0` case). -/
def IsFirstIntegralOfCanonicalOn (I H : PhaseFun n)
    (Ω : Set (ℝ × (Fin n → ℝ) × (Fin n → ℝ))) : Prop :=
  ∀ ⦃a b : ℝ⦄ ⦃q p : ℝ → Fin n → ℝ⦄,
    (∀ t ∈ Ioo a b, (t, q t, p t) ∈ Ω) →
    IsCanonicalHamiltonSolOn H q p (Ioo a b) →
    ∀ t₁ ∈ Ioo a b, ∀ t₂ ∈ Ioo a b, I t₁ (q t₁) (p t₁) = I t₂ (q t₂) (p t₂)

@[simp, grind =]
theorem isFirstIntegralOfCurrentValueOn_zero (I H : PhaseFun n)
    (Ω : Set (ℝ × (Fin n → ℝ) × (Fin n → ℝ))) :
    IsFirstIntegralOfCurrentValueOn I H 0 Ω ↔ IsFirstIntegralOfCanonicalOn I H Ω := by
  simp [IsFirstIntegralOfCurrentValueOn, IsFirstIntegralOfCanonicalOn]

/-- Open-domain Noether-type equivalence: on an open domain `Ω` where `H` is `C²` and
`Γ_i, ξ, η^i, B` are `C¹`, `(X, B)` satisfies the partial Hamiltonian determining equation on `Ω`
if and only if `I = ∑ i, p_i η^i - ξ H - B` is a first integral of the current-value Hamiltonian
system `(H, Γ)` on `Ω`. -/
theorem theorem3_partialHamiltonian_iff_firstIntegral {X : PhaseGenerator n} {B H : PhaseFun n}
    {Γ : Fin n → PhaseFun n} {Ω : Set (ℝ × (Fin n → ℝ) × (Fin n → ℝ))} (hΩ : IsOpen Ω)
    (hH : ContDiffOn ℝ 2 (uncurryPhaseFun H) Ω)
    (hΓ : ∀ i, ContDiffOn ℝ 1 (uncurryPhaseFun (Γ i)) Ω)
    (hξ : ContDiffOn ℝ 1 (uncurryPhaseFun X.timeCoeff) Ω)
    (hη : ∀ i, ContDiffOn ℝ 1 (uncurryPhaseFun (X.stateCoeff i)) Ω)
    (hB : ContDiffOn ℝ 1 (uncurryPhaseFun B) Ω) :
    SatisfiesPartialHamiltonianEqOn X B H Γ Ω ↔
      IsFirstIntegralOfCurrentValueOn (noetherIntegral X B H) H Γ Ω := by
  constructor
  · intro hsat a b q p hmem hsol t₁ ht₁ t₂ ht₂
    exact noetherIntegral_eq_of_currentValue isOpen_Ioo isPreconnected_Ioo
      (fun t ht ↦ (hH.differentiableOn (by norm_num) (t, q t, p t) (hmem t ht)).differentiableAt
        (hΩ.mem_nhds (hmem t ht)))
      (fun t ht ↦ (hB.differentiableOn one_ne_zero (t, q t, p t) (hmem t ht)).differentiableAt
        (hΩ.mem_nhds (hmem t ht)))
      (fun t ht ↦ (hξ.differentiableOn one_ne_zero (t, q t, p t) (hmem t ht)).differentiableAt
        (hΩ.mem_nhds (hmem t ht)))
      (fun t ht i ↦ ((hη i).differentiableOn one_ne_zero (t, q t, p t)
        (hmem t ht)).differentiableAt (hΩ.mem_nhds (hmem t ht)))
      hsol (fun t ht ↦ hsat (t, q t, p t) (hmem t ht)) ht₁ ht₂
  · intro hfirst z hz
    rcases z with ⟨t₀, q₀, p₀⟩
    let v : ℝ × (Fin n → ℝ) × (Fin n → ℝ) → ℝ × (Fin n → ℝ) × (Fin n → ℝ) := fun w ↦
      (1, fun i ↦ partialP H i w.1 w.2.1 w.2.2,
        fun i ↦ -partialQ H i w.1 w.2.1 w.2.2 + Γ i w.1 w.2.1 w.2.2)
    have hv_cont : ContDiffOn ℝ 1 v Ω := by
      refine contDiffOn_const.prodMk (ContDiffOn.prodMk ?_ ?_)
      · exact contDiffOn_pi.mpr fun i ↦ contDiffOn_partialP i hΩ hH
      · exact contDiffOn_pi.mpr fun i ↦ (contDiffOn_partialQ i hΩ hH).neg.add (hΓ i)
    obtain ⟨Φ, hΦ_cd, hΦ₀, _, hΦ_sol⟩ :=
      ODE.exists_contDiffAt_localFlow (n := 0) v (a := (t₀, q₀, p₀)) hv_cont (hΩ.mem_nhds hz)
    have htends : Tendsto (fun p : (ℝ × (Fin n → ℝ) × (Fin n → ℝ)) × ℝ ↦ Φ p.1 p.2)
        (𝓝 ((t₀, q₀, p₀), 0)) (𝓝 (t₀, q₀, p₀)) := by
      simpa [ContinuousAt, hΦ₀] using hΦ_cd.continuousAt
    have hboth : ∀ᶠ p in 𝓝 ((t₀, q₀, p₀), (0 : ℝ)),
        HasDerivAt (Φ p.1) (v (Φ p.1 p.2)) p.2 ∧ Φ p.1 p.2 ∈ Ω :=
      hΦ_sol.and (htends.eventually (hΩ.mem_nhds hz))
    obtain ⟨U, hU_nhds, V, hV_nhds, hUV⟩ := mem_nhds_prod_iff.mp hboth
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hV_nhds
    have hz_U : (t₀, q₀, p₀) ∈ U := mem_of_mem_nhds hU_nhds
    let γ : ℝ → ℝ × (Fin n → ℝ) × (Fin n → ℝ) := fun t ↦ Φ (t₀, q₀, p₀) (t - t₀)
    have hγ_deriv : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), HasDerivAt γ (v (γ t)) t := by
      intro t ht
      have ht_ball : t - t₀ ∈ ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hderiv_s : HasDerivAt (Φ (t₀, q₀, p₀)) (v (Φ (t₀, q₀, p₀) (t - t₀))) (t - t₀) :=
        (hUV (mk_mem_prod hz_U (hδ_ball ht_ball))).1
      have hid_sub : HasDerivAt (fun s ↦ s - t₀) 1 t := by
        simpa using (hasDerivAt_id t).sub_const t₀
      exact (hderiv_s.scomp t hid_sub).congr_deriv (one_smul _ _)
    have hγ_fst : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), (γ t).1 = t := by
      intro t ht
      have hdiff_on : DifferentiableOn ℝ (fun s ↦ (γ s).1 - s) (Ioo (t₀ - δ) (t₀ + δ)) := fun s hs ↦
        ((ContinuousLinearMap.fst ℝ ℝ ((Fin n → ℝ) × (Fin n → ℝ))).hasFDerivAt.comp_hasDerivAt
          s (hγ_deriv s hs)).sub (hasDerivAt_id s) |>.differentiableAt.differentiableWithinAt
      have hderiv_zero : EqOn (deriv (fun s ↦ (γ s).1 - s)) 0 (Ioo (t₀ - δ) (t₀ + δ)) := by
        intro s hs
        have h1 : HasDerivAt (fun s ↦ (γ s).1 - s) ((v (γ s)).1 - 1) s :=
          ((ContinuousLinearMap.fst ℝ ℝ
            ((Fin n → ℝ) × (Fin n → ℝ))).hasFDerivAt.comp_hasDerivAt s (hγ_deriv s hs)).sub
            (hasDerivAt_id s)
        simpa [v] using h1.deriv
      have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff_on hderiv_zero
        ht (show t₀ ∈ Ioo (t₀ - δ) (t₀ + δ) by constructor <;> linarith)
      have h0 : (γ t₀).1 - t₀ = 0 := by simp [γ, hΦ₀]
      linarith
    let q : ℝ → Fin n → ℝ := fun t ↦ (γ t).2.1
    let p : ℝ → Fin n → ℝ := fun t ↦ (γ t).2.2
    have hmem_Ioo : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), (t, q t, p t) ∈ Ω := by
      intro t ht
      have ht_ball : t - t₀ ∈ ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hmem := (hUV (mk_mem_prod hz_U (hδ_ball ht_ball))).2
      have hfst := hγ_fst t ht
      have htri : (t, q t, p t) = γ t := by ext <;> simp [q, p, hfst]
      rw [htri]; exact hmem
    have hsol_Ioo : IsCurrentValueHamiltonSolOn H Γ q p (Ioo (t₀ - δ) (t₀ + δ)) := by
      intro t ht
      have hd := hγ_deriv t ht
      have hfst := hγ_fst t ht
      have h2 := (ContinuousLinearMap.snd ℝ ℝ
        ((Fin n → ℝ) × (Fin n → ℝ))).hasFDerivAt.comp_hasDerivAt t hd
      have hq' := (ContinuousLinearMap.fst ℝ (Fin n → ℝ)
        (Fin n → ℝ)).hasFDerivAt.comp_hasDerivAt t h2
      have hp' := (ContinuousLinearMap.snd ℝ (Fin n → ℝ)
        (Fin n → ℝ)).hasFDerivAt.comp_hasDerivAt t h2
      refine ⟨?_, ?_⟩
      · have h_val : (fun i ↦ partialP H i t (q t) (p t)) = (v (γ t)).2.1 := by
          simp [v, hfst, q, p]
        rw [h_val]; exact hq'
      · have h_val : (fun i ↦ -partialQ H i t (q t) (p t) + Γ i t (q t) (p t)) = (v (γ t)).2.2 := by
          simp [v, hfst, q, p]
        rw [h_val]; exact hp'
    have ht₀_mem : t₀ ∈ Ioo (t₀ - δ) (t₀ + δ) := by constructor <;> linarith
    have hev_const : (fun t ↦ noetherIntegral X B H t (q t) (p t)) =ᶠ[𝓝 t₀]
        fun _ ↦ noetherIntegral X B H t₀ (q t₀) (p t₀) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht₀_mem)
        fun t ht ↦ hfirst hmem_Ioo hsol_Ioo t ht t₀ ht₀_mem
    have hzero_t₀ : HasDerivAt (fun t ↦ noetherIntegral X B H t (q t) (p t)) 0 t₀ :=
      (hasDerivAt_const t₀ _).congr_of_eventuallyEq hev_const
    have hq₀ : q t₀ = q₀ := by simp [q, γ, hΦ₀]
    have hp₀ : p t₀ = p₀ := by simp [p, γ, hΦ₀]
    have hd_H : DifferentiableAt ℝ (uncurryPhaseFun H) (t₀, q t₀, p t₀) := by
      rw [hq₀, hp₀]
      exact (hH.differentiableOn (by norm_num) (t₀, q₀, p₀) hz).differentiableAt (hΩ.mem_nhds hz)
    have hd_B : DifferentiableAt ℝ (uncurryPhaseFun B) (t₀, q t₀, p t₀) := by
      rw [hq₀, hp₀]
      exact (hB.differentiableOn one_ne_zero (t₀, q₀, p₀) hz).differentiableAt (hΩ.mem_nhds hz)
    have hd_ξ : DifferentiableAt ℝ (uncurryPhaseFun X.timeCoeff) (t₀, q t₀, p t₀) := by
      rw [hq₀, hp₀]
      exact (hξ.differentiableOn one_ne_zero (t₀, q₀, p₀) hz).differentiableAt (hΩ.mem_nhds hz)
    have hd_η : ∀ i, DifferentiableAt ℝ (uncurryPhaseFun (X.stateCoeff i)) (t₀, q t₀, p t₀) :=
      fun i ↦ by
        rw [hq₀, hp₀]
        exact ((hη i).differentiableOn one_ne_zero (t₀, q₀, p₀) hz).differentiableAt
          (hΩ.mem_nhds hz)
    have hsat_t₀ := (hasDerivAt_noetherIntegral_zero_iff hd_H hd_B hd_ξ hd_η
      (hsol_Ioo t₀ ht₀_mem).1 (hsol_Ioo t₀ ht₀_mem).2).mpr hzero_t₀
    simpa [hq₀, hp₀] using hsat_t₀

/-- Canonical Hamiltonian Noether equivalence: on an open domain `Ω` where `H` is `C²` and
`ξ, η^i, B` are `C¹`, the action-symmetry condition `actionVariation X H = totalDeriv B` holds
along the canonical Hamiltonian vector field on `Ω` if and only if `I = ∑ i, p_i η^i - ξ H - B`
is a first integral of the canonical Hamilton system `H` on `Ω`. -/
theorem theorem2_canonicalNoether_iff_firstIntegral {X : PhaseGenerator n} {B H : PhaseFun n}
    {Ω : Set (ℝ × (Fin n → ℝ) × (Fin n → ℝ))} (hΩ : IsOpen Ω)
    (hH : ContDiffOn ℝ 2 (uncurryPhaseFun H) Ω)
    (hξ : ContDiffOn ℝ 1 (uncurryPhaseFun X.timeCoeff) Ω)
    (hη : ∀ i, ContDiffOn ℝ 1 (uncurryPhaseFun (X.stateCoeff i)) Ω)
    (hB : ContDiffOn ℝ 1 (uncurryPhaseFun B) Ω) :
    (∀ z ∈ Ω,
        let qdot := fun i ↦ partialP H i z.1 z.2.1 z.2.2
        let pdot := fun i ↦ -partialQ H i z.1 z.2.1 z.2.2
        actionVariation X H z.1 z.2.1 z.2.2 qdot pdot =
          totalDeriv B z.1 z.2.1 z.2.2 qdot pdot) ↔
      IsFirstIntegralOfCanonicalOn (noetherIntegral X B H) H Ω := by
  have hΓ0 : ∀ i : Fin n, ContDiffOn ℝ 1 (uncurryPhaseFun (0 : PhaseFun n)) Ω :=
    fun _ ↦ contDiffOn_const
  simpa [SatisfiesPartialHamiltonianEqOn] using
    theorem3_partialHamiltonian_iff_firstIntegral (X := X) (B := B) (H := H) (Γ := 0) hΩ hH
      hΓ0 hξ hη hB

/-- **Legendre transformation bridge to `TauCeti.noetherCharge`**: for a Lagrangian `L` with
momentum `p_i = ∂L / ∂v^i` at `(q, v)` and spatial generator `ξ(t, q)` (`timeCoeff = 0`,
`stateCoeff i = (ξ(t, q)) i`), `noetherIntegral` agrees with `TauCeti.noetherCharge`. -/
theorem noetherIntegral_eq_tauCeti_noetherCharge
    {L : ℝ → (Fin n → ℝ) × (Fin n → ℝ) → ℝ} {ξ : ℝ × (Fin n → ℝ) → (Fin n → ℝ)}
    {B : ℝ × (Fin n → ℝ) → ℝ} {H : PhaseFun n} {t : ℝ} {q p v : Fin n → ℝ}
    (hp_leg : ∀ i, p i = fderiv ℝ (fun u ↦ L t (q, u)) v (Pi.single i 1)) :
    noetherIntegral ⟨0, fun i t' q' _ ↦ ξ (t', q') i, 0⟩ (fun t' q' _ ↦ B (t', q')) H t q p =
      TauCeti.noetherCharge L ξ B t (q, v) := by
  rw [noetherIntegral_apply, TauCeti.noetherCharge_apply]
  simp only [Pi.zero_apply, zero_mul, sub_zero]
  have hcoord : fderiv ℝ (fun u ↦ L t (q, u)) v (ξ (t, q)) = ∑ i, p i * ξ (t, q) i := by
    have hdecomp := pi_eq_sum_single (ξ (t, q))
    conv_lhs => rw [hdecomp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, ← hp_leg i, mul_comm]
  rw [hcoord]

end PartialHamiltonianTheory

/-! ### 6. Scalar (`n = 1`) bridges, Pontryagin control envelope & `n = 2` benchmark -/

section BridgesAndBenchmark

/-- Lift a scalar phase-space function `f : ℝ → ℝ → ℝ → ℝ` (`f t q p`) to `PhaseFun 1`. -/
def scalarPhaseFun (f : ℝ → ℝ → ℝ → ℝ) : PhaseFun 1 :=
  fun t q p ↦ f t (q 0) (p 0)

/-- Lift scalar point-symmetry components `(ξ, η, ζ)` on `(t, q, p)` to `PhaseGenerator 1`. -/
def scalarGenerator (ξ η ζ : ℝ → ℝ → ℝ → ℝ) : PhaseGenerator 1 :=
  ⟨scalarPhaseFun ξ, fun _ ↦ scalarPhaseFun η, fun _ ↦ scalarPhaseFun ζ⟩

/-- Lift a scalar costate force `γ : ℝ → ℝ → ℝ → ℝ` to `Fin 1 → PhaseFun 1`. -/
def scalarForce (γ : ℝ → ℝ → ℝ → ℝ) : Fin 1 → PhaseFun 1 :=
  fun _ ↦ scalarPhaseFun γ

/-- Lift a scalar curve `x : ℝ → ℝ` to `ℝ → Fin 1 → ℝ`. -/
def scalarCurve (x : ℝ → ℝ) : ℝ → Fin 1 → ℝ :=
  fun t _ ↦ x t

@[simp, grind =] theorem scalarPhaseFun_apply (f : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (q p : Fin 1 → ℝ) :
    scalarPhaseFun f t q p = f t (q 0) (p 0) := rfl
@[simp, grind =] theorem scalarGenerator_timeCoeff (ξ η ζ : ℝ → ℝ → ℝ → ℝ) :
    (scalarGenerator ξ η ζ).timeCoeff = scalarPhaseFun ξ := rfl
@[simp, grind =] theorem scalarGenerator_stateCoeff (ξ η ζ : ℝ → ℝ → ℝ → ℝ) (i : Fin 1) :
    (scalarGenerator ξ η ζ).stateCoeff i = scalarPhaseFun η := rfl
@[simp, grind =] theorem scalarGenerator_costateCoeff (ξ η ζ : ℝ → ℝ → ℝ → ℝ) (i : Fin 1) :
    (scalarGenerator ξ η ζ).costateCoeff i = scalarPhaseFun ζ := rfl
@[simp, grind =] theorem scalarForce_apply (γ : ℝ → ℝ → ℝ → ℝ) (i : Fin 1) :
    scalarForce γ i = scalarPhaseFun γ := rfl
@[simp, grind =] theorem scalarCurve_apply (x : ℝ → ℝ) (t : ℝ) (i : Fin 1) :
    scalarCurve x t i = x t := rfl
@[simp, grind =] theorem partialT_scalarPhaseFun (f : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (q p : Fin 1 → ℝ) :
    partialT (scalarPhaseFun f) t q p = deriv (fun s ↦ f s (q 0) (p 0)) t := rfl

@[grind =]
theorem partialQ_scalarPhaseFun (f : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (q p : Fin 1 → ℝ) :
    partialQ (scalarPhaseFun f) 0 t q p = deriv (fun x ↦ f t x (p 0)) (q 0) := by
  have heq : (fun x ↦ scalarPhaseFun f t (Function.update q 0 x) p) = fun x ↦ f t x (p 0) := by
    ext x; simp [scalarPhaseFun]
  simp only [partialQ_apply, heq]

@[grind =]
theorem partialP_scalarPhaseFun (f : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (q p : Fin 1 → ℝ) :
    partialP (scalarPhaseFun f) 0 t q p = deriv (fun x ↦ f t (q 0) x) (p 0) := by
  have heq : (fun x ↦ scalarPhaseFun f t q (Function.update p 0 x)) = fun x ↦ f t (q 0) x := by
    ext x; simp [scalarPhaseFun]
  simp only [partialP_apply, heq]

@[grind =]
theorem totalDeriv_scalarPhaseFun (f : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (q p qdot pdot : Fin 1 → ℝ) :
    totalDeriv (scalarPhaseFun f) t q p qdot pdot =
      deriv (fun s ↦ f s (q 0) (p 0)) t +
        qdot 0 * deriv (fun x ↦ f t x (p 0)) (q 0) +
        pdot 0 * deriv (fun x ↦ f t (q 0) x) (p 0) := by
  simp [totalDeriv_apply]

@[grind =]
theorem noetherIntegral_scalar (ξ η ζ b h : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (q p : Fin 1 → ℝ) :
    noetherIntegral (scalarGenerator ξ η ζ) (scalarPhaseFun b) (scalarPhaseFun h) t q p =
      p 0 * η t (q 0) (p 0) - ξ t (q 0) (p 0) * h t (q 0) (p 0) - b t (q 0) (p 0) := by
  simp [noetherIntegral_apply]

@[simp, grind =]
theorem isCurrentValueHamiltonSolOn_scalar (h γ : ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (J : Set ℝ) :
    IsCurrentValueHamiltonSolOn (scalarPhaseFun h) (scalarForce γ) (scalarCurve q)
        (scalarCurve p) J ↔
      ∀ t ∈ J,
        HasDerivAt q (deriv (fun x ↦ h t (q t) x) (p t)) t ∧
        HasDerivAt p (-deriv (fun x ↦ h t x (p t)) (q t) + γ t (q t) (p t)) t := by
  rw [isCurrentValueHamiltonSolOn_iff]
  simp only [hasDerivAt_pi]
  refine forall₂_congr fun t _ ↦ ?_
  have h1 : HasDerivAt (fun s ↦ scalarCurve q s 0) (deriv (fun x ↦ h t (q t) x) (p t)) t ↔
      HasDerivAt q (deriv (fun x ↦ h t (q t) x) (p t)) t := Iff.rfl
  have h2 : HasDerivAt (fun s ↦ scalarCurve p s 0)
      (-deriv (fun x ↦ h t x (p t)) (q t) + γ t (q t) (p t)) t ↔
      HasDerivAt p (-deriv (fun x ↦ h t x (p t)) (q t) + γ t (q t) (p t)) t := Iff.rfl
  have h3 : partialP (scalarPhaseFun h) 0 t (scalarCurve q t) (scalarCurve p t) =
      deriv (fun x ↦ h t (q t) x) (p t) := by
    simp [scalarCurve]
  have h4 : -partialQ (scalarPhaseFun h) 0 t (scalarCurve q t) (scalarCurve p t) +
      scalarForce γ 0 t (scalarCurve q t) (scalarCurve p t) =
      -deriv (fun x ↦ h t x (p t)) (q t) + γ t (q t) (p t) := by
    simp [scalarCurve, scalarForce]
  constructor
  · rintro ⟨hq', hp'⟩
    exact ⟨h1.mp (h3 ▸ hq' 0), h2.mp (h4 ▸ hp' 0)⟩
  · rintro ⟨hq', hp'⟩
    exact ⟨fun i ↦ Fin.fin_one_eq_zero i ▸ (h3.symm ▸ h1.mpr hq'),
      fun i ↦ Fin.fin_one_eq_zero i ▸ (h4.symm ▸ h2.mpr hp')⟩

@[simp, grind =]
theorem satisfiesPartialHamiltonianEqAt_scalar (ξ η ζ b h γ : ℝ → ℝ → ℝ → ℝ) (t : ℝ)
    (q p : Fin 1 → ℝ) :
    SatisfiesPartialHamiltonianEqAt (scalarGenerator ξ η ζ) (scalarPhaseFun b)
        (scalarPhaseFun h) (scalarForce γ) t q p ↔
      let ht := deriv (fun s ↦ h s (q 0) (p 0)) t
      let hq := deriv (fun x ↦ h t x (p 0)) (q 0)
      let hp := deriv (fun x ↦ h t (q 0) x) (p 0)
      let qdot := hp
      let pdot := -hq + γ t (q 0) (p 0)
      let dη := deriv (fun s ↦ η s (q 0) (p 0)) t +
        qdot * deriv (fun x ↦ η t x (p 0)) (q 0) +
        pdot * deriv (fun x ↦ η t (q 0) x) (p 0)
      let dξ := deriv (fun s ↦ ξ s (q 0) (p 0)) t +
        qdot * deriv (fun x ↦ ξ t x (p 0)) (q 0) +
        pdot * deriv (fun x ↦ ξ t (q 0) x) (p 0)
      let db := deriv (fun s ↦ b s (q 0) (p 0)) t +
        qdot * deriv (fun x ↦ b t x (p 0)) (q 0) +
        pdot * deriv (fun x ↦ b t (q 0) x) (p 0)
      let xh := ξ t (q 0) (p 0) * ht + η t (q 0) (p 0) * hq + ζ t (q 0) (p 0) * hp
      ζ t (q 0) (p 0) * hp + p 0 * dη - xh - h t (q 0) (p 0) * dξ =
        db + (η t (q 0) (p 0) - ξ t (q 0) (p 0) * hp) * (-γ t (q 0) (p 0)) := by
  simp only [SatisfiesPartialHamiltonianEqAt, Fin.sum_univ_one, Fin.isValue]
  simp [PhaseGenerator.apply_eval]

/-- Reduced phase-space Hamiltonian obtained by substituting a feedback control `uStar(t, q, p)`
into a control-dependent Pontryagin Hamiltonian `Hc(t, q, p, u)`. -/
def reducedControlHamiltonian (Hc : ℝ → ℝ → ℝ → ℝ → ℝ) (uStar : ℝ → ℝ → ℝ → ℝ) :
    ℝ → ℝ → ℝ → ℝ :=
  fun t q p ↦ Hc t q p (uStar t q p)

private lemma deriv_envelope_helper {F : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {x : ℝ}
    (hF : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ F z.1 z.2) (x, u x))
    (hu : DifferentiableAt ℝ u x)
    (hfoc : deriv (F x) (u x) = 0) :
    deriv (fun s ↦ F s (u s)) x = deriv (fun s ↦ F s (u x)) x := by
  have h1 : HasDerivAt (fun s ↦ (s, u s)) (1, deriv u x) x :=
    (hasDerivAt_id x).prodMk hu.hasDerivAt
  have hcomp : deriv (fun s ↦ F s (u s)) x =
      fderiv ℝ (fun z : ℝ × ℝ ↦ F z.1 z.2) (x, u x) (1, deriv u x) :=
    (hF.hasFDerivAt.comp_hasDerivAt_of_eq x h1 rfl).deriv
  have hleft : HasDerivAt (fun s : ℝ ↦ (s, u x)) (1, 0) x := by
    simpa using (hasDerivAt_id x).prodMk (hasDerivAt_const x (u x))
  have hx_eq : deriv (fun s ↦ F s (u x)) x =
      fderiv ℝ (fun z : ℝ × ℝ ↦ F z.1 z.2) (x, u x) (1, 0) :=
    (hF.hasFDerivAt.comp_hasDerivAt_of_eq x hleft rfl).deriv
  have hright : HasDerivAt (fun y : ℝ ↦ (x, y)) (0, 1) (u x) := by
    simpa using (hasDerivAt_const (u x) x).prodMk (hasDerivAt_id (u x))
  have hu_eq : deriv (F x) (u x) =
      fderiv ℝ (fun z : ℝ × ℝ ↦ F z.1 z.2) (x, u x) (0, 1) :=
    (hF.hasFDerivAt.comp_hasDerivAt_of_eq (u x) hright rfl).deriv
  have hsplit : (1, deriv u x) = ((1 : ℝ), (0 : ℝ)) + (deriv u x) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hcomp, hsplit, map_add, map_smul, smul_eq_mul, ← hx_eq, ← hu_eq, hfoc, mul_zero, add_zero]

/-- **1D Pontryagin envelope theorem (partial in `t`)**: if `uStar` solves `∂Hc / ∂u = 0` at
`(t, q, p)`, then `∂_t (Hc(t, q, p, uStar)) = (∂_t Hc)(t, q, p, uStar)`. -/
theorem deriv_reducedControlHamiltonian_t {Hc : ℝ → ℝ → ℝ → ℝ → ℝ} {uStar : ℝ → ℝ → ℝ → ℝ}
    {t q p : ℝ}
    (hHc : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ Hc z.1 q p z.2) (t, uStar t q p))
    (hu : DifferentiableAt ℝ (fun s ↦ uStar s q p) t)
    (hfoc : deriv (Hc t q p) (uStar t q p) = 0) :
    deriv (fun s ↦ reducedControlHamiltonian Hc uStar s q p) t =
      deriv (fun s ↦ Hc s q p (uStar t q p)) t :=
  deriv_envelope_helper hHc hu hfoc

/-- **1D Pontryagin envelope theorem (partial in `q`)**: if `uStar` solves `∂Hc / ∂u = 0` at
`(t, q, p)`, then `∂_q (Hc(t, q, p, uStar)) = (∂_q Hc)(t, q, p, uStar)`. -/
theorem deriv_reducedControlHamiltonian_q {Hc : ℝ → ℝ → ℝ → ℝ → ℝ} {uStar : ℝ → ℝ → ℝ → ℝ}
    {t q p : ℝ}
    (hHc : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ Hc t z.1 p z.2) (q, uStar t q p))
    (hu : DifferentiableAt ℝ (fun x ↦ uStar t x p) q)
    (hfoc : deriv (Hc t q p) (uStar t q p) = 0) :
    deriv (fun x ↦ reducedControlHamiltonian Hc uStar t x p) q =
      deriv (fun x ↦ Hc t x p (uStar t q p)) q :=
  deriv_envelope_helper hHc hu hfoc

/-- **1D Pontryagin envelope theorem (partial in `p`)**: if `uStar` solves `∂Hc / ∂u = 0` at
`(t, q, p)`, then `∂_p (Hc(t, q, p, uStar)) = (∂_p Hc)(t, q, p, uStar)`. -/
theorem deriv_reducedControlHamiltonian_p {Hc : ℝ → ℝ → ℝ → ℝ → ℝ} {uStar : ℝ → ℝ → ℝ → ℝ}
    {t q p : ℝ}
    (hHc : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ Hc t q z.1 z.2) (p, uStar t q p))
    (hu : DifferentiableAt ℝ (fun x ↦ uStar t q x) p)
    (hfoc : deriv (Hc t q p) (uStar t q p) = 0) :
    deriv (fun x ↦ reducedControlHamiltonian Hc uStar t q x) p =
      deriv (fun x ↦ Hc t q x (uStar t q p)) p :=
  deriv_envelope_helper hHc hu hfoc

/-- Two-degree-of-freedom isotropic harmonic oscillator Hamiltonian
`H(t, q, p) = (p₀^2 + p₁^2)/2 + (q₀^2 + q₁^2)/2`. -/
noncomputable def coupledOscillatorHamiltonian : PhaseFun 2 :=
  fun _ q p ↦ (p 0 ^ 2 + p 1 ^ 2) / 2 + (q 0 ^ 2 + q 1 ^ 2) / 2

/-- Current-value linear discount force `Γ_i(t, q, p) = r * p_i` for `n = 2`. -/
def discountForce (r : ℝ) : Fin 2 → PhaseFun 2 :=
  fun i _ _ p ↦ r * p i

/-- Exponentially damped rotational partial Hamiltonian generator
`X_r = e^{-rt} (q₁ ∂_{q₀} - q₀ ∂_{q₁}) + 0 ∂_p` for the 2D discounted harmonic oscillator. -/
noncomputable def discountedRotationGenerator (r : ℝ) : PhaseGenerator 2 where
  timeCoeff := 0
  stateCoeff i := match i with
    | 0 => fun t q _ ↦ Real.exp (-r * t) * q 1
    | 1 => fun t q _ ↦ -Real.exp (-r * t) * q 0
  costateCoeff := 0

/-- Verification of the `n = 2` non-degenerate benchmark: `discountedRotationGenerator r` with
`B = 0` is a partial Hamiltonian operator on `Set.univ` for `(coupledOscillatorHamiltonian,
discountForce r)`, yielding the conserved discounted angular momentum
`I(t, q, p) = e^{-r t} (p₀ q₁ - p₁ q₀)`. -/
theorem coupledOscillator_discountedRotation_isPartialHamiltonian (r : ℝ) :
    IsPartialHamiltonianOperatorOn (discountedRotationGenerator r) coupledOscillatorHamiltonian
        (discountForce r) Set.univ ∧
      IsFirstIntegralOfCurrentValueOn
        (noetherIntegral (discountedRotationGenerator r) 0 coupledOscillatorHamiltonian)
        coupledOscillatorHamiltonian (discountForce r) Set.univ ∧
      ∀ t q p,
        noetherIntegral (discountedRotationGenerator r) 0 coupledOscillatorHamiltonian t q p =
          Real.exp (-r * t) * (p 0 * q 1 - p 1 * q 0) := by
  have hQ0 (t : ℝ) (q p : Fin 2 → ℝ) : partialQ coupledOscillatorHamiltonian 0 t q p = q 0 := by
    have hd : HasDerivAt (fun x ↦ (p 0 ^ 2 + p 1 ^ 2) / 2 + (x ^ 2 + q 1 ^ 2) / 2)
        (q 0) (q 0) := by
      simpa using (((hasDerivAt_pow 2 (q 0)).add_const (q 1 ^ 2)).div_const 2).const_add
        ((p 0 ^ 2 + p 1 ^ 2) / 2)
    have hfun : (fun x ↦ coupledOscillatorHamiltonian t (Function.update q 0 x) p) =
        fun x ↦ (p 0 ^ 2 + p 1 ^ 2) / 2 + (x ^ 2 + q 1 ^ 2) / 2 := by
      ext x; simp [coupledOscillatorHamiltonian]
    rw [partialQ_apply, hfun]; exact hd.deriv
  have hQ1 (t : ℝ) (q p : Fin 2 → ℝ) : partialQ coupledOscillatorHamiltonian 1 t q p = q 1 := by
    have hd : HasDerivAt (fun x ↦ (p 0 ^ 2 + p 1 ^ 2) / 2 + (q 0 ^ 2 + x ^ 2) / 2)
        (q 1) (q 1) := by
      simpa using (((hasDerivAt_pow 2 (q 1)).const_add (q 0 ^ 2)).div_const 2).const_add
        ((p 0 ^ 2 + p 1 ^ 2) / 2)
    have hfun : (fun x ↦ coupledOscillatorHamiltonian t (Function.update q 1 x) p) =
        fun x ↦ (p 0 ^ 2 + p 1 ^ 2) / 2 + (q 0 ^ 2 + x ^ 2) / 2 := by
      ext x; simp [coupledOscillatorHamiltonian]
    rw [partialQ_apply, hfun]; exact hd.deriv
  have hP0 (t : ℝ) (q p : Fin 2 → ℝ) : partialP coupledOscillatorHamiltonian 0 t q p = p 0 := by
    have hd : HasDerivAt (fun x ↦ (x ^ 2 + p 1 ^ 2) / 2 + (q 0 ^ 2 + q 1 ^ 2) / 2)
        (p 0) (p 0) := by
      simpa using (((hasDerivAt_pow 2 (p 0)).add_const (p 1 ^ 2)).div_const 2).add_const
        ((q 0 ^ 2 + q 1 ^ 2) / 2)
    have hfun : (fun x ↦ coupledOscillatorHamiltonian t q (Function.update p 0 x)) =
        fun x ↦ (x ^ 2 + p 1 ^ 2) / 2 + (q 0 ^ 2 + q 1 ^ 2) / 2 := by
      ext x; simp [coupledOscillatorHamiltonian]
    rw [partialP_apply, hfun]; exact hd.deriv
  have hP1 (t : ℝ) (q p : Fin 2 → ℝ) : partialP coupledOscillatorHamiltonian 1 t q p = p 1 := by
    have hd : HasDerivAt (fun x ↦ (p 0 ^ 2 + x ^ 2) / 2 + (q 0 ^ 2 + q 1 ^ 2) / 2)
        (p 1) (p 1) := by
      simpa using (((hasDerivAt_pow 2 (p 1)).const_add (p 0 ^ 2)).div_const 2).add_const
        ((q 0 ^ 2 + q 1 ^ 2) / 2)
    have hfun : (fun x ↦ coupledOscillatorHamiltonian t q (Function.update p 1 x)) =
        fun x ↦ (p 0 ^ 2 + x ^ 2) / 2 + (q 0 ^ 2 + q 1 ^ 2) / 2 := by
      ext x; simp [coupledOscillatorHamiltonian]
    rw [partialP_apply, hfun]; exact hd.deriv
  have hsat : SatisfiesPartialHamiltonianEqOn (discountedRotationGenerator r) 0
      coupledOscillatorHamiltonian (discountForce r) Set.univ := by
    intro ⟨t, q, p⟩ _
    rw [satisfiesPartialHamiltonianEqAt_def]
    have hT0 : partialT ((discountedRotationGenerator r).stateCoeff 0) t q p =
        -r * Real.exp (-r * t) * q 1 := by
      have hd : HasDerivAt (fun s ↦ Real.exp (-r * s) * q 1) (-r * Real.exp (-r * t) * q 1) t := by
        have hexp : HasDerivAt (fun s ↦ Real.exp (-r * s)) (-r * Real.exp (-r * t)) t := by
          simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-r)).exp
        simpa using hexp.mul_const (q 1)
      simpa [discountedRotationGenerator, partialT_apply] using hd.deriv
    have hT1 : partialT ((discountedRotationGenerator r).stateCoeff 1) t q p =
        r * Real.exp (-r * t) * q 0 := by
      have hd : HasDerivAt (fun s ↦ -Real.exp (-r * s) * q 0) (r * Real.exp (-r * t) * q 0) t := by
        have hexp : HasDerivAt (fun s ↦ Real.exp (-r * s)) (-r * Real.exp (-r * t)) t := by
          simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-r)).exp
        simpa [neg_mul] using (hexp.neg).mul_const (q 0)
      simpa [discountedRotationGenerator, partialT_apply] using hd.deriv
    have hQ00 : partialQ ((discountedRotationGenerator r).stateCoeff 0) 0 t q p = 0 := by
      simp [discountedRotationGenerator, partialQ_apply]
    have hQ01 : partialQ ((discountedRotationGenerator r).stateCoeff 0) 1 t q p =
        Real.exp (-r * t) := by
      have hd : HasDerivAt (fun x ↦ Real.exp (-r * t) * x) (Real.exp (-r * t)) (q 1) := by
        simpa using (hasDerivAt_id (q 1)).const_mul (Real.exp (-r * t))
      have hfun : (fun x ↦ (discountedRotationGenerator r).stateCoeff 0 t
          (Function.update q 1 x) p) = fun x ↦ Real.exp (-r * t) * x := by
        ext x; simp [discountedRotationGenerator]
      rw [partialQ_apply, hfun]; exact hd.deriv
    have hQ10 : partialQ ((discountedRotationGenerator r).stateCoeff 1) 0 t q p =
        -Real.exp (-r * t) := by
      have hd : HasDerivAt (fun x ↦ -Real.exp (-r * t) * x) (-Real.exp (-r * t)) (q 0) := by
        simpa using (hasDerivAt_id (q 0)).const_mul (-Real.exp (-r * t))
      have hfun : (fun x ↦ (discountedRotationGenerator r).stateCoeff 1 t
          (Function.update q 0 x) p) = fun x ↦ -Real.exp (-r * t) * x := by
        ext x; simp [discountedRotationGenerator]
      rw [partialQ_apply, hfun]; exact hd.deriv
    have hQ11 : partialQ ((discountedRotationGenerator r).stateCoeff 1) 1 t q p = 0 := by
      simp [discountedRotationGenerator, partialQ_apply]
    have hP00 : partialP ((discountedRotationGenerator r).stateCoeff 0) 0 t q p = 0 := by
      simp [discountedRotationGenerator, partialP_apply]
    have hP01 : partialP ((discountedRotationGenerator r).stateCoeff 0) 1 t q p = 0 := by
      simp [discountedRotationGenerator, partialP_apply]
    have hP10 : partialP ((discountedRotationGenerator r).stateCoeff 1) 0 t q p = 0 := by
      simp [discountedRotationGenerator, partialP_apply]
    have hP11 : partialP ((discountedRotationGenerator r).stateCoeff 1) 1 t q p = 0 := by
      simp [discountedRotationGenerator, partialP_apply]
    have hHT : partialT coupledOscillatorHamiltonian t q p = 0 := by
      simp [coupledOscillatorHamiltonian, partialT_apply]
    have hξ_eq : (discountedRotationGenerator r).timeCoeff = 0 := rfl
    have hζ_eq (i : Fin 2) : (discountedRotationGenerator r).costateCoeff i = 0 := rfl
    have hz_T : partialT (0 : PhaseFun 2) t q p = 0 := by simp [partialT_apply]
    have hz_Q (i : Fin 2) : partialQ (0 : PhaseFun 2) i t q p = 0 := by simp [partialQ_apply]
    have hz_P (i : Fin 2) : partialP (0 : PhaseFun 2) i t q p = 0 := by simp [partialP_apply]
    simp only [Fin.sum_univ_two, Fin.isValue, totalDeriv_apply, PhaseGenerator.apply_eval,
      hT0, hT1, hQ00, hQ01, hQ10, hQ11, hP00, hP01, hP10, hP11, hHT, hQ0, hQ1, hP0, hP1,
      hξ_eq, hζ_eq, hz_T, hz_Q, hz_P]
    simp only [discountedRotationGenerator, discountForce, Pi.zero_apply]
    ring
  have hH_cd : ContDiffOn ℝ 2 (uncurryPhaseFun coupledOscillatorHamiltonian) Set.univ := by
    rw [contDiffOn_univ]
    have h1 : ContDiff ℝ 2 (fun z : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ z.2.2 0) :=
      (ContinuousLinearMap.proj (R := ℝ) 0 |>.comp
        (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)) |>.comp
        (ContinuousLinearMap.snd ℝ ℝ ((Fin 2 → ℝ) × (Fin 2 → ℝ)))).contDiff
    have h2 : ContDiff ℝ 2 (fun z : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ z.2.2 1) :=
      (ContinuousLinearMap.proj (R := ℝ) 1 |>.comp
        (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)) |>.comp
        (ContinuousLinearMap.snd ℝ ℝ ((Fin 2 → ℝ) × (Fin 2 → ℝ)))).contDiff
    have h3 : ContDiff ℝ 2 (fun z : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ z.2.1 0) :=
      (ContinuousLinearMap.proj (R := ℝ) 0 |>.comp
        (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)) |>.comp
        (ContinuousLinearMap.snd ℝ ℝ ((Fin 2 → ℝ) × (Fin 2 → ℝ)))).contDiff
    have h4 : ContDiff ℝ 2 (fun z : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ z.2.1 1) :=
      (ContinuousLinearMap.proj (R := ℝ) 1 |>.comp
        (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)) |>.comp
        (ContinuousLinearMap.snd ℝ ℝ ((Fin 2 → ℝ) × (Fin 2 → ℝ)))).contDiff
    exact (((h1.pow 2).add (h2.pow 2)).div_const 2).add
      (((h3.pow 2).add (h4.pow 2)).div_const 2)
  have hΓ_cd (i : Fin 2) : ContDiffOn ℝ 1 (uncurryPhaseFun (discountForce r i)) Set.univ := by
    rw [contDiffOn_univ]
    have hi : ContDiff ℝ 1 (fun z : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ z.2.2 i) :=
      (ContinuousLinearMap.proj (R := ℝ) i |>.comp
        (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)) |>.comp
        (ContinuousLinearMap.snd ℝ ℝ ((Fin 2 → ℝ) × (Fin 2 → ℝ)))).contDiff
    exact contDiff_const.mul hi
  have hξ_cd : ContDiffOn ℝ 1 (uncurryPhaseFun (discountedRotationGenerator r).timeCoeff)
      Set.univ := contDiffOn_const
  have hη_cd (i : Fin 2) :
      ContDiffOn ℝ 1 (uncurryPhaseFun ((discountedRotationGenerator r).stateCoeff i)) Set.univ := by
    rw [contDiffOn_univ]
    have ht : ContDiff ℝ 1 (fun z : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ z.1) :=
      (ContinuousLinearMap.fst ℝ ℝ ((Fin 2 → ℝ) × (Fin 2 → ℝ))).contDiff
    have hq0 : ContDiff ℝ 1 (fun z : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ z.2.1 0) :=
      (ContinuousLinearMap.proj (R := ℝ) 0 |>.comp
        (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)) |>.comp
        (ContinuousLinearMap.snd ℝ ℝ ((Fin 2 → ℝ) × (Fin 2 → ℝ)))).contDiff
    have hq1 : ContDiff ℝ 1 (fun z : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ z.2.1 1) :=
      (ContinuousLinearMap.proj (R := ℝ) 1 |>.comp
        (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)) |>.comp
        (ContinuousLinearMap.snd ℝ ℝ ((Fin 2 → ℝ) × (Fin 2 → ℝ)))).contDiff
    fin_cases i
    · exact ((contDiff_const.mul ht).exp).mul hq1
    · exact (((contDiff_const.mul ht).exp).neg).mul hq0
  have hB_cd : ContDiffOn ℝ 1 (uncurryPhaseFun (0 : PhaseFun 2)) Set.univ := contDiffOn_const
  have hfirst := (theorem3_partialHamiltonian_iff_firstIntegral isOpen_univ hH_cd hΓ_cd hξ_cd
    hη_cd hB_cd).mp hsat
  refine ⟨⟨0, hB_cd, hsat⟩, hfirst, fun t q p ↦ ?_⟩
  simp only [noetherIntegral_apply, Fin.sum_univ_two, Fin.isValue,
    discountedRotationGenerator, Pi.zero_apply, zero_mul, sub_zero]
  ring

end BridgesAndBenchmark

end Papers.arxiv_1306_2740
