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

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.Analysis.ODE.LocalFlow
public import TauCeti.Geometry.Symplectic.Hamiltonian.Noether
import TauCeti.Topology.Compactness.Compact

/-!
# Phase-Space Calculus, Variational Euler Operators & Action Symmetries

This module formalizes the foundational phase-space differential calculus, variational Euler
operators on the Legendre phase Lagrangian, point symmetry generators, and off-shell Poincaré–Cartan
action symmetries from Section 2 of R. Naz, F. M. Mahomed, and Azam Chaudhry,
*"A Partial Hamiltonian Approach for Current Value Hamiltonian Systems"* (`arXiv:1306.2740v1`),
under standard Lean axioms.

## Main declarations

- `PhaseFun`, `uncurryPhaseFun`, `partialT`, `partialQ`, `partialP`, `totalDeriv`,
  `hasDerivAt_comp_phaseCurve`: multi-variable phase-space functions and total time derivatives.
- `phaseLagrangian`, `variationalEulerQ`, `variationalEulerP`, `IsCanonicalHamiltonJet`,
  `IsCanonicalHamiltonSolOn`, `euler_phaseLagrangian_eq_zero_iff_canonicalHamilton`: Legendre
  phase Lagrangian and variational derivation of the canonical Hamilton equations.
- `PhaseGenerator`, `PhaseGenerator.apply`, `IsCurrentValueHamiltonJet`,
  `IsCurrentValueHamiltonSolOn`, `IsCanonicalPointSymmetryAt`, `IsCurrentValuePointSymmetryAt`:
  point symmetry generators and first-prolongation symmetry determining equations.
- `actionVariation`, `deformedActionIntegrand`, `deformedAction`, `printedActionSymmetryLHS`,
  `actionVariation_eq_totalDeriv_iff`, `hasDerivAt_deformedAction_zero`,
  `hasDerivAt_deformedAction_eq_sub_of_gauge`, `counterexample_gauge_not_printedEq9`,
  `counterexample_printedEq9_not_gauge`: off-shell Poincaré–Cartan action variation, repaired
  gauge-invariance characterization, and counterexamples to the printed off-shell formula.

## Source correspondence

- Equations `(1)`–`(2)`: `partialT`, `partialQ`, `partialP`, `totalDeriv`, `totalDeriv_coordQ`,
  `totalDeriv_coordP`, `hasDerivAt_comp_phaseCurve`.
- Equations `(3)`–`(6)`: `variationalEulerQ`, `variationalEulerP`, `phaseLagrangian`,
  `deriv_phaseLagrangian_qdot`, `IsCanonicalHamiltonJet`, `IsCanonicalHamiltonSolOn`,
  `euler_phaseLagrangian_eq_zero_iff_canonicalHamilton`.
- Equations `(7)` and `(7a)`: `PhaseGenerator`, `PhaseGenerator.apply`,
  `IsCanonicalPointSymmetryAt`, `IsCanonicalPointSymmetryOn`.
- Equations `(8)`–`(9)` and Theorem 1: `actionVariation`, `deformedAction`,
  `actionVariation_eq_totalDeriv_iff`, `hasDerivAt_deformedAction_eq_sub_of_gauge`,
  `printedActionSymmetryLHS`.
- Equations `(11)` and `(11a)`: `IsCurrentValueHamiltonJet`, `IsCurrentValueHamiltonSolOn`,
  `IsCurrentValuePointSymmetryAt`, `IsCurrentValuePointSymmetryOn`.

## Mathematical notes

Off-shell gauge invariance of the Poincaré–Cartan 1-form `p_i dq^i - H dt` along arbitrary curves
requires the leading term `ζ_i \dot q^i` (matching Identity `(b)` in the proof of Theorem 3) rather
than `ζ_i (∂H / ∂p_i)` as printed in Eq. `(9)`. On solutions of `q̇^i = ∂H/∂p_i`, the two coincide
(`printedActionSymmetryLHS_eq_sub_of_qdot_eq`); off-shell, neither implies the other, as verified by
`counterexample_gauge_not_printedEq9` and `counterexample_printedEq9_not_gauge`.
-/

@[expose] public section

open Filter Interval MeasureTheory Metric Set Topology
open scoped ContDiff

namespace Papers.arxiv_1306_2740

/-! ### 1. Multi-variable phase-space calculus -/

/-- Real-valued functions `F(t, q, p)` on extended phase space with time `t : ℝ`, state
coordinates `q : Fin n → ℝ`, and costate coordinates `p : Fin n → ℝ`. -/
abbrev PhaseFun (n : ℕ) : Type := ℝ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ

section PhaseCalculus

variable {n : ℕ}

/-- Uncurried representation of a phase-space function on `ℝ × (Fin n → ℝ) × (Fin n → ℝ)`. -/
def uncurryPhaseFun (F : PhaseFun n) : ℝ × (Fin n → ℝ) × (Fin n → ℝ) → ℝ :=
  fun z ↦ F z.1 z.2.1 z.2.2

theorem uncurryPhaseFun_def (F : PhaseFun n) :
    uncurryPhaseFun F = fun z ↦ F z.1 z.2.1 z.2.2 := rfl

@[simp, grind =]
theorem uncurryPhaseFun_apply (F : PhaseFun n) (z : ℝ × (Fin n → ℝ) × (Fin n → ℝ)) :
    uncurryPhaseFun F z = F z.1 z.2.1 z.2.2 := rfl

@[simp] theorem uncurryPhaseFun_zero : uncurryPhaseFun (0 : PhaseFun n) = 0 := rfl
@[simp] theorem uncurryPhaseFun_add (F G : PhaseFun n) :
    uncurryPhaseFun (F + G) = uncurryPhaseFun F + uncurryPhaseFun G := rfl
@[simp] theorem uncurryPhaseFun_neg (F : PhaseFun n) :
    uncurryPhaseFun (-F) = -uncurryPhaseFun F := rfl
@[simp] theorem uncurryPhaseFun_sub (F G : PhaseFun n) :
    uncurryPhaseFun (F - G) = uncurryPhaseFun F - uncurryPhaseFun G := rfl
@[simp] theorem uncurryPhaseFun_smul (c : ℝ) (F : PhaseFun n) :
    uncurryPhaseFun (c • F) = c • uncurryPhaseFun F := rfl
@[simp] theorem uncurryPhaseFun_mul (F G : PhaseFun n) :
    uncurryPhaseFun (F * G) = uncurryPhaseFun F * uncurryPhaseFun G := rfl

/-- Partial derivative `∂F / ∂t` of a phase-space function `F` with respect to time `t`. -/
noncomputable def partialT (F : PhaseFun n) : PhaseFun n :=
  fun t q p ↦ deriv (fun s ↦ F s q p) t

theorem partialT_def (F : PhaseFun n) :
    partialT F = fun t q p ↦ deriv (fun s ↦ F s q p) t := rfl

@[simp, grind =]
theorem partialT_apply (F : PhaseFun n) (t : ℝ) (q p : Fin n → ℝ) :
    partialT F t q p = deriv (fun s ↦ F s q p) t := rfl

/-- Partial derivative `∂F / ∂q^i` of `F` with respect to the `i`-th state variable `q^i`. -/
noncomputable def partialQ (F : PhaseFun n) (i : Fin n) : PhaseFun n :=
  fun t q p ↦ deriv (fun x ↦ F t (Function.update q i x) p) (q i)

theorem partialQ_def (F : PhaseFun n) (i : Fin n) :
    partialQ F i = fun t q p ↦ deriv (fun x ↦ F t (Function.update q i x) p) (q i) := rfl

@[simp, grind =]
theorem partialQ_apply (F : PhaseFun n) (i : Fin n) (t : ℝ) (q p : Fin n → ℝ) :
    partialQ F i t q p = deriv (fun x ↦ F t (Function.update q i x) p) (q i) := rfl

/-- Partial derivative `∂F / ∂p_i` of `F` with respect to the `i`-th costate variable `p_i`. -/
noncomputable def partialP (F : PhaseFun n) (i : Fin n) : PhaseFun n :=
  fun t q p ↦ deriv (fun x ↦ F t q (Function.update p i x)) (p i)

theorem partialP_def (F : PhaseFun n) (i : Fin n) :
    partialP F i = fun t q p ↦ deriv (fun x ↦ F t q (Function.update p i x)) (p i) := rfl

@[simp, grind =]
theorem partialP_apply (F : PhaseFun n) (i : Fin n) (t : ℝ) (q p : Fin n → ℝ) :
    partialP F i t q p = deriv (fun x ↦ F t q (Function.update p i x)) (p i) := rfl

/-- Total time derivative `D(F) = ∂F/∂t + ∑_i q̇^i ∂F/∂q^i + ∑_i ṗ_i ∂F/∂p_i` along a
first-order phase jet `(t, q, p, qdot, pdot)`. -/
noncomputable def totalDeriv (F : PhaseFun n) (t : ℝ) (q p qdot pdot : Fin n → ℝ) : ℝ :=
  partialT F t q p + (∑ i, qdot i * partialQ F i t q p) + ∑ i, pdot i * partialP F i t q p

theorem totalDeriv_def (F : PhaseFun n) :
    totalDeriv F = fun t q p qdot pdot ↦
      partialT F t q p + (∑ i, qdot i * partialQ F i t q p) +
        ∑ i, pdot i * partialP F i t q p := rfl

@[simp, grind =]
theorem totalDeriv_apply (F : PhaseFun n) (t : ℝ) (q p qdot pdot : Fin n → ℝ) :
    totalDeriv F t q p qdot pdot =
      partialT F t q p + (∑ i, qdot i * partialQ F i t q p) +
        ∑ i, pdot i * partialP F i t q p := rfl

/-- Coordinate differential relation `D(t) = 1`. -/
theorem totalDeriv_coordT (t : ℝ) (q p qdot pdot : Fin n → ℝ) :
    totalDeriv (fun s _ _ ↦ s) t q p qdot pdot = 1 := by simp

/-- Coordinate differential relation `D(q^i) = q̇^i` for each state coordinate `q^i`. -/
theorem totalDeriv_coordQ (i : Fin n) (t : ℝ) (q p qdot pdot : Fin n → ℝ) :
    totalDeriv (fun _ q' _ ↦ q' i) t q p qdot pdot = qdot i := by
  have hQ (j : Fin n) :
      deriv (fun x ↦ Function.update q j x i) (q j) = if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  simp [hQ]

/-- Coordinate differential relation `D(p_i) = ṗ_i` for each costate coordinate `p_i`. -/
theorem totalDeriv_coordP (i : Fin n) (t : ℝ) (q p qdot pdot : Fin n → ℝ) :
    totalDeriv (fun _ _ p' ↦ p' i) t q p qdot pdot = pdot i := by
  have hP (j : Fin n) :
      deriv (fun x ↦ Function.update p j x i) (p j) = if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  simp [hP]

lemma hasDerivAt_update (v : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun x ↦ Function.update v i x) (Pi.single i 1) (v i) := by
  rw [hasDerivAt_pi]
  intro j
  by_cases hji : j = i
  · subst hji
    have hfun : (fun x ↦ Function.update v j x j) = fun x ↦ x := by ext x; simp
    rw [hfun, Pi.single_eq_same]
    exact hasDerivAt_id (v j)
  · have hconst : (fun x ↦ Function.update v i x j) = fun _ ↦ v j := by
      ext x; exact Function.update_of_ne hji x v
    rw [hconst, Pi.single_eq_of_ne hji]
    exact hasDerivAt_const (v i) (v j)

/-- Time partial derivative expressed via the Fréchet derivative of `uncurryPhaseFun F`. -/
theorem partialT_eq_fderiv {F : PhaseFun n} {t : ℝ} {q p : Fin n → ℝ}
    (hF : DifferentiableAt ℝ (uncurryPhaseFun F) (t, q, p)) :
    partialT F t q p = fderiv ℝ (uncurryPhaseFun F) (t, q, p) (1, 0, 0) := by
  have hg : HasDerivAt (fun s : ℝ ↦ (s, q, p)) (1, 0, 0) t :=
    (hasDerivAt_id t).prodMk ((hasDerivAt_const t q).prodMk (hasDerivAt_const t p))
  exact (hF.hasFDerivAt.comp_hasDerivAt t hg).deriv

/-- State partial derivative `∂F / ∂q^i` expressed via `fderiv ℝ (uncurryPhaseFun F)`. -/
theorem partialQ_eq_fderiv {F : PhaseFun n} (i : Fin n) {t : ℝ} {q p : Fin n → ℝ}
    (hF : DifferentiableAt ℝ (uncurryPhaseFun F) (t, q, p)) :
    partialQ F i t q p = fderiv ℝ (uncurryPhaseFun F) (t, q, p) (0, Pi.single i 1, 0) := by
  have hg : HasDerivAt (fun x : ℝ ↦ (t, Function.update q i x, p))
      (0, Pi.single i 1, 0) (q i) :=
    (hasDerivAt_const (q i) t).prodMk
      ((hasDerivAt_update q i).prodMk (hasDerivAt_const (q i) p))
  exact (hF.hasFDerivAt.comp_hasDerivAt_of_eq (q i) hg (by simp)).deriv

/-- Costate partial derivative `∂F / ∂p_i` expressed via `fderiv ℝ (uncurryPhaseFun F)`. -/
theorem partialP_eq_fderiv {F : PhaseFun n} (i : Fin n) {t : ℝ} {q p : Fin n → ℝ}
    (hF : DifferentiableAt ℝ (uncurryPhaseFun F) (t, q, p)) :
    partialP F i t q p = fderiv ℝ (uncurryPhaseFun F) (t, q, p) (0, 0, Pi.single i 1) := by
  have hg : HasDerivAt (fun x : ℝ ↦ (t, q, Function.update p i x))
      (0, 0, Pi.single i 1) (p i) :=
    (hasDerivAt_const (p i) t).prodMk
      ((hasDerivAt_const (p i) q).prodMk (hasDerivAt_update p i))
  exact (hF.hasFDerivAt.comp_hasDerivAt_of_eq (p i) hg (by simp)).deriv

lemma pi_eq_sum_single (v : Fin n → ℝ) :
    v = ∑ i, v i • Pi.single i (1 : ℝ) := by
  ext j; simp [Finset.sum_apply, Pi.single_apply]

/-- Coordinate expansion of the Fréchet derivative of `uncurryPhaseFun F` at `(t, q, p)`. -/
theorem fderiv_uncurryPhaseFun_apply {F : PhaseFun n} {t : ℝ} {q p : Fin n → ℝ}
    (hF : DifferentiableAt ℝ (uncurryPhaseFun F) (t, q, p))
    (dt : ℝ) (dq dp : Fin n → ℝ) :
    fderiv ℝ (uncurryPhaseFun F) (t, q, p) (dt, dq, dp) =
      dt * partialT F t q p + (∑ i, dq i * partialQ F i t q p) +
        ∑ i, dp i * partialP F i t q p := by
  set L := fderiv ℝ (uncurryPhaseFun F) (t, q, p)
  have hdecomp : (dt, dq, dp) =
      dt • ((1 : ℝ), (0 : Fin n → ℝ), (0 : Fin n → ℝ)) +
        (∑ i : Fin n, dq i • ((0 : ℝ), Pi.single i (1 : ℝ), (0 : Fin n → ℝ))) +
        ∑ i : Fin n, dp i • ((0 : ℝ), (0 : Fin n → ℝ), Pi.single i (1 : ℝ)) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · apply Prod.ext
      · simpa [Prod.snd_sum, Prod.fst_sum] using pi_eq_sum_single dq
      · simpa [Prod.snd_sum] using pi_eq_sum_single dp
  change L (dt, dq, dp) = _
  rw [hdecomp, map_add, map_add, map_smul, map_sum, map_sum]
  simp only [map_smul, smul_eq_mul]
  rw [← partialT_eq_fderiv hF]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
  · exact Finset.sum_congr rfl fun i _ ↦ by rw [← partialQ_eq_fderiv i hF]
  · exact Finset.sum_congr rfl fun i _ ↦ by rw [← partialP_eq_fderiv i hF]

/-- For a differentiable phase-space function `F`, `totalDeriv F` agrees with the Fréchet
derivative of `uncurryPhaseFun F` along `(1, qdot, pdot)`. -/
theorem totalDeriv_eq_fderiv {F : PhaseFun n} {t : ℝ} {q p qdot pdot : Fin n → ℝ}
    (hF : DifferentiableAt ℝ (uncurryPhaseFun F) (t, q, p)) :
    totalDeriv F t q p qdot pdot =
      fderiv ℝ (uncurryPhaseFun F) (t, q, p) (1, qdot, pdot) := by
  rw [fderiv_uncurryPhaseFun_apply hF, one_mul, totalDeriv_apply]

/-- Chain-rule bridge between `totalDeriv` and ordinary time differentiation along a differentiable
phase-space curve `(q(s), p(s))`. -/
theorem hasDerivAt_comp_phaseCurve {F : PhaseFun n} {q p : ℝ → Fin n → ℝ}
    {qdot pdot : Fin n → ℝ} {t : ℝ}
    (hF : DifferentiableAt ℝ (uncurryPhaseFun F) (t, q t, p t))
    (hq : HasDerivAt q qdot t) (hp : HasDerivAt p pdot t) :
    HasDerivAt (fun s ↦ F s (q s) (p s)) (totalDeriv F t (q t) (p t) qdot pdot) t := by
  rw [totalDeriv_eq_fderiv hF]
  have hγ : HasDerivAt (fun s ↦ (s, q s, p s)) (1, qdot, pdot) t :=
    (hasDerivAt_id t).prodMk (hq.prodMk hp)
  exact hF.hasFDerivAt.comp_hasDerivAt t hγ

/-- Derivative formula along a differentiable phase-space curve `(q(s), p(s))`. -/
theorem deriv_comp_phaseCurve {F : PhaseFun n} {q p : ℝ → Fin n → ℝ}
    {qdot pdot : Fin n → ℝ} {t : ℝ}
    (hF : DifferentiableAt ℝ (uncurryPhaseFun F) (t, q t, p t))
    (hq : HasDerivAt q qdot t) (hp : HasDerivAt p pdot t) :
    deriv (fun s ↦ F s (q s) (p s)) t = totalDeriv F t (q t) (p t) qdot pdot :=
  (hasDerivAt_comp_phaseCurve hF hq hp).deriv

/-- Total derivative of the zero phase-space function vanishes. -/
theorem totalDeriv_zero (t : ℝ) (q p qdot pdot : Fin n → ℝ) :
    totalDeriv (0 : PhaseFun n) t q p qdot pdot = 0 := by simp

/-- Total derivative of a constant phase-space function vanishes. -/
theorem totalDeriv_const (c : ℝ) (t : ℝ) (q p qdot pdot : Fin n → ℝ) :
    totalDeriv (fun _ _ _ ↦ c) t q p qdot pdot = 0 := by simp

/-- Total derivative commutes with negation unconditionally. -/
theorem totalDeriv_neg (F : PhaseFun n) (t : ℝ) (q p qdot pdot : Fin n → ℝ) :
    totalDeriv (-F) t q p qdot pdot = -totalDeriv F t q p qdot pdot := by
  have hT : partialT (-F) t q p = -partialT F t q p := by simp [partialT_apply]
  have hQ (i : Fin n) : partialQ (-F) i t q p = -partialQ F i t q p := by simp [partialQ_apply]
  have hP (i : Fin n) : partialP (-F) i t q p = -partialP F i t q p := by simp [partialP_apply]
  simp only [totalDeriv_apply, hT, hQ, hP, mul_neg, Finset.sum_neg_distrib]; ring

/-- Total derivative commutes with scalar multiplication unconditionally. -/
theorem totalDeriv_smul (c : ℝ) (F : PhaseFun n) (t : ℝ) (q p qdot pdot : Fin n → ℝ) :
    totalDeriv (c • F) t q p qdot pdot = c * totalDeriv F t q p qdot pdot := by
  have hT : partialT (c • F) t q p = c * partialT F t q p := by simp [partialT_apply]
  have hQ (i : Fin n) : partialQ (c • F) i t q p = c * partialQ F i t q p := by
    simp [partialQ_apply]
  have hP (i : Fin n) : partialP (c • F) i t q p = c * partialP F i t q p := by
    simp [partialP_apply]
  simp only [totalDeriv_apply, hT, hQ, hP]
  have hsumQ : (∑ i, qdot i * (c * partialQ F i t q p)) =
      c * ∑ i, qdot i * partialQ F i t q p := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsumP : (∑ i, pdot i * (c * partialP F i t q p)) =
      c * ∑ i, pdot i * partialP F i t q p := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsumQ, hsumP]; ring

/-- Additivity of `totalDeriv` for differentiable phase-space functions. -/
theorem totalDeriv_add {F G : PhaseFun n} {t : ℝ} {q p : Fin n → ℝ} (qdot pdot : Fin n → ℝ)
    (hF : DifferentiableAt ℝ (uncurryPhaseFun F) (t, q, p))
    (hG : DifferentiableAt ℝ (uncurryPhaseFun G) (t, q, p)) :
    totalDeriv (F + G) t q p qdot pdot =
      totalDeriv F t q p qdot pdot + totalDeriv G t q p qdot pdot := by
  have hFG : DifferentiableAt ℝ (uncurryPhaseFun (F + G)) (t, q, p) := hF.add hG
  rw [totalDeriv_eq_fderiv hFG, totalDeriv_eq_fderiv hF, totalDeriv_eq_fderiv hG,
    uncurryPhaseFun_add, fderiv_add hF hG, add_apply]

/-- Subtraction rule for `totalDeriv` on differentiable phase-space functions. -/
theorem totalDeriv_sub {F G : PhaseFun n} {t : ℝ} {q p : Fin n → ℝ} (qdot pdot : Fin n → ℝ)
    (hF : DifferentiableAt ℝ (uncurryPhaseFun F) (t, q, p))
    (hG : DifferentiableAt ℝ (uncurryPhaseFun G) (t, q, p)) :
    totalDeriv (F - G) t q p qdot pdot =
      totalDeriv F t q p qdot pdot - totalDeriv G t q p qdot pdot := by
  have hGn : DifferentiableAt ℝ (uncurryPhaseFun (-G)) (t, q, p) := hG.neg
  rw [sub_eq_add_neg, totalDeriv_add qdot pdot hF hGn, totalDeriv_neg, sub_eq_add_neg]

/-- Leibniz product rule for `totalDeriv` on differentiable phase-space functions. -/
theorem totalDeriv_mul {F G : PhaseFun n} {t : ℝ} {q p : Fin n → ℝ} (qdot pdot : Fin n → ℝ)
    (hF : DifferentiableAt ℝ (uncurryPhaseFun F) (t, q, p))
    (hG : DifferentiableAt ℝ (uncurryPhaseFun G) (t, q, p)) :
    totalDeriv (F * G) t q p qdot pdot =
      F t q p * totalDeriv G t q p qdot pdot + totalDeriv F t q p qdot pdot * G t q p := by
  have hFG : DifferentiableAt ℝ (uncurryPhaseFun (F * G)) (t, q, p) := hF.mul hG
  rw [totalDeriv_eq_fderiv hFG, totalDeriv_eq_fderiv hF, totalDeriv_eq_fderiv hG,
    uncurryPhaseFun_mul, fderiv_mul hF hG]
  simp only [add_apply, smul_apply, uncurryPhaseFun_apply, smul_eq_mul]; ring

/-- Finite-sum linearity of `totalDeriv` on differentiable phase-space functions. -/
theorem totalDeriv_sum {ι : Type*} (s : Finset ι) {F : ι → PhaseFun n} {t : ℝ}
    {q p : Fin n → ℝ} (qdot pdot : Fin n → ℝ)
    (hF : ∀ k ∈ s, DifferentiableAt ℝ (uncurryPhaseFun (F k)) (t, q, p)) :
    totalDeriv (fun t' q' p' ↦ ∑ k ∈ s, F k t' q' p') t q p qdot pdot =
      ∑ k ∈ s, totalDeriv (F k) t q p qdot pdot := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have haDiff := hF a (Finset.mem_insert_self a s)
    have hsDiff : DifferentiableAt ℝ
        (uncurryPhaseFun (fun t' q' p' ↦ ∑ k ∈ s, F k t' q' p')) (t, q, p) := by
      have : uncurryPhaseFun (fun t' q' p' ↦ ∑ k ∈ s, F k t' q' p') =
          fun z ↦ ∑ k ∈ s, uncurryPhaseFun (F k) z := rfl
      rw [this]
      exact DifferentiableAt.fun_sum fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)
    have hfun : (fun t' q' p' ↦ ∑ k ∈ insert a s, F k t' q' p') =
        F a + fun t' q' p' ↦ ∑ k ∈ s, F k t' q' p' := by
      ext t' q' p'; exact Finset.sum_insert ha
    rw [hfun, totalDeriv_add qdot pdot haDiff hsDiff, Finset.sum_insert ha,
      ih (fun k hk ↦ hF k (Finset.mem_insert_of_mem hk))]

/-- On an open set where `F` is `C²`, its time partial derivative `partialT F` is `C¹`. -/
theorem contDiffOn_partialT {F : PhaseFun n} {Ω : Set (ℝ × (Fin n → ℝ) × (Fin n → ℝ))}
    (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ 2 (uncurryPhaseFun F) Ω) :
    ContDiffOn ℝ 1 (uncurryPhaseFun (partialT F)) Ω := by
  have hf : ContDiffOn ℝ 1 (fun z ↦ fderiv ℝ (uncurryPhaseFun F) z (1, 0, 0)) Ω :=
    (hF.fderiv_of_isOpen hΩ (by norm_num)).clm_apply contDiffOn_const
  exact hf.congr fun z hz ↦ partialT_eq_fderiv
    ((hF.differentiableOn (by norm_num) z hz).differentiableAt (hΩ.mem_nhds hz))

/-- On an open set where `F` is `C²`, each state partial derivative `partialQ F i` is `C¹`. -/
theorem contDiffOn_partialQ {F : PhaseFun n} (i : Fin n)
    {Ω : Set (ℝ × (Fin n → ℝ) × (Fin n → ℝ))}
    (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ 2 (uncurryPhaseFun F) Ω) :
    ContDiffOn ℝ 1 (uncurryPhaseFun (partialQ F i)) Ω := by
  have hf : ContDiffOn ℝ 1 (fun z ↦ fderiv ℝ (uncurryPhaseFun F) z (0, Pi.single i 1, 0)) Ω :=
    (hF.fderiv_of_isOpen hΩ (by norm_num)).clm_apply contDiffOn_const
  exact hf.congr fun z hz ↦ partialQ_eq_fderiv i
    ((hF.differentiableOn (by norm_num) z hz).differentiableAt (hΩ.mem_nhds hz))

/-- On an open set where `F` is `C²`, each costate partial derivative `partialP F i` is `C¹`. -/
theorem contDiffOn_partialP {F : PhaseFun n} (i : Fin n)
    {Ω : Set (ℝ × (Fin n → ℝ) × (Fin n → ℝ))}
    (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ 2 (uncurryPhaseFun F) Ω) :
    ContDiffOn ℝ 1 (uncurryPhaseFun (partialP F i)) Ω := by
  have hf : ContDiffOn ℝ 1 (fun z ↦ fderiv ℝ (uncurryPhaseFun F) z (0, 0, Pi.single i 1)) Ω :=
    (hF.fderiv_of_isOpen hΩ (by norm_num)).clm_apply contDiffOn_const
  exact hf.congr fun z hz ↦ partialP_eq_fderiv i
    ((hF.differentiableOn (by norm_num) z hz).differentiableAt (hΩ.mem_nhds hz))

end PhaseCalculus

/-! ### 2. Variational Euler operators, Legendre phase Lagrangian & canonical Hamilton equations -/

section VariationalEuler

variable {n : ℕ}

/-- Phase-space Legendre Lagrangian `L(t, q, p, q̇) = ∑_i p_i q̇^i - H(t, q, p)`. -/
def phaseLagrangian (H : PhaseFun n) (t : ℝ) (q p qdot : Fin n → ℝ) : ℝ :=
  (∑ i, p i * qdot i) - H t q p

theorem phaseLagrangian_def (H : PhaseFun n) :
    phaseLagrangian H = fun t q p qdot ↦ (∑ i, p i * qdot i) - H t q p := rfl

@[simp, grind =]
theorem phaseLagrangian_apply (H : PhaseFun n) (t : ℝ) (q p qdot : Fin n → ℝ) :
    phaseLagrangian H t q p qdot = (∑ i, p i * qdot i) - H t q p := rfl

/-- Legendre momentum identity `∂L / ∂q̇^i = p_i` for the phase-space Lagrangian. -/
theorem deriv_phaseLagrangian_qdot (H : PhaseFun n) (i : Fin n) (t : ℝ)
    (q p qdot : Fin n → ℝ) :
    deriv (fun v ↦ phaseLagrangian H t q p (Function.update qdot i v)) (qdot i) = p i := by
  have hsum : (fun v ↦ ∑ j, p j * Function.update qdot i v j) =
      fun v ↦ p i * v + ∑ j ∈ Finset.univ.erase i, p j * qdot j := by
    ext v
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    refine congrArg (p i * v + ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hfun : (fun v ↦ phaseLagrangian H t q p (Function.update qdot i v)) =
      fun v ↦ p i * v + ((∑ j ∈ Finset.univ.erase i, p j * qdot j) - H t q p) := by
    ext v; simp only [phaseLagrangian_apply]; rw [congrFun hsum v]; ring
  rw [hfun, deriv_add_const]; simp

/-- State variational Euler operator `δK / δq^i = ∂K/∂q^i - D(∂K/∂q̇^i)`. -/
noncomputable def variationalEulerQ (K : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) →
    (Fin n → ℝ) → ℝ) (i : Fin n) (q p qdot pdot : ℝ → Fin n → ℝ) (t : ℝ) : ℝ :=
  deriv (fun x ↦ K t (Function.update (q t) i x) (p t) (qdot t) (pdot t)) (q t i) -
    deriv (fun s ↦ deriv (fun v ↦ K s (q s) (p s) (Function.update (qdot s) i v) (pdot s))
      (qdot s i)) t

theorem variationalEulerQ_def (K : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) →
    (Fin n → ℝ) → ℝ) (i : Fin n) (q p qdot pdot : ℝ → Fin n → ℝ) (t : ℝ) :
    variationalEulerQ K i q p qdot pdot t =
      deriv (fun x ↦ K t (Function.update (q t) i x) (p t) (qdot t) (pdot t)) (q t i) -
        deriv (fun s ↦ deriv (fun v ↦ K s (q s) (p s) (Function.update (qdot s) i v) (pdot s))
          (qdot s i)) t := rfl

/-- Costate variational Euler operator `δK / δp_i = ∂K/∂p_i - D(∂K/∂ṗ_i)`. -/
noncomputable def variationalEulerP (K : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) →
    (Fin n → ℝ) → ℝ) (i : Fin n) (q p qdot pdot : ℝ → Fin n → ℝ) (t : ℝ) : ℝ :=
  deriv (fun x ↦ K t (q t) (Function.update (p t) i x) (qdot t) (pdot t)) (p t i) -
    deriv (fun s ↦ deriv (fun v ↦ K s (q s) (p s) (qdot s) (Function.update (pdot s) i v))
      (pdot s i)) t

theorem variationalEulerP_def (K : ℝ → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) →
    (Fin n → ℝ) → ℝ) (i : Fin n) (q p qdot pdot : ℝ → Fin n → ℝ) (t : ℝ) :
    variationalEulerP K i q p qdot pdot t =
      deriv (fun x ↦ K t (q t) (Function.update (p t) i x) (qdot t) (pdot t)) (p t i) -
        deriv (fun s ↦ deriv (fun v ↦ K s (q s) (p s) (qdot s) (Function.update (pdot s) i v))
          (pdot s i)) t := rfl

/-- Jet-level canonical Hamilton equations `q̇^i = ∂H/∂p_i` and `ṗ_i = -∂H/∂q^i` at `(t, q, p)`. -/
def IsCanonicalHamiltonJet (H : PhaseFun n) (t : ℝ) (q p qdot pdot : Fin n → ℝ) : Prop :=
  (∀ i, qdot i = partialP H i t q p) ∧ ∀ i, pdot i = -partialQ H i t q p

theorem isCanonicalHamiltonJet_iff (H : PhaseFun n) (t : ℝ) (q p qdot pdot : Fin n → ℝ) :
    IsCanonicalHamiltonJet H t q p qdot pdot ↔
      (∀ i, qdot i = partialP H i t q p) ∧ ∀ i, pdot i = -partialQ H i t q p := Iff.rfl

/-- Trajectory-level canonical Hamilton system on a time domain `J : Set ℝ`. -/
def IsCanonicalHamiltonSolOn (H : PhaseFun n) (q p : ℝ → Fin n → ℝ) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, HasDerivAt q (fun i ↦ partialP H i t (q t) (p t)) t ∧
    HasDerivAt p (fun i ↦ -partialQ H i t (q t) (p t)) t

theorem isCanonicalHamiltonSolOn_iff (H : PhaseFun n) (q p : ℝ → Fin n → ℝ) (J : Set ℝ) :
    IsCanonicalHamiltonSolOn H q p J ↔
      ∀ t ∈ J, HasDerivAt q (fun i ↦ partialP H i t (q t) (p t)) t ∧
        HasDerivAt p (fun i ↦ -partialQ H i t (q t) (p t)) t := Iff.rfl

/-- Evaluation of `δL / δq^i` on `phaseLagrangian H` along a differentiable costate curve `p`. -/
theorem variationalEulerQ_phaseLagrangian (H : PhaseFun n) (i : Fin n)
    {q p qdot pdot : ℝ → Fin n → ℝ} {t : ℝ} (hp : HasDerivAt p (pdot t) t) :
    variationalEulerQ (fun s q' p' qd _ ↦ phaseLagrangian H s q' p' qd) i q p qdot pdot t =
      -partialQ H i t (q t) (p t) - pdot t i := by
  rw [variationalEulerQ_def]
  have h1 : deriv (fun x ↦ phaseLagrangian H t (Function.update (q t) i x) (p t) (qdot t))
      (q t i) = -partialQ H i t (q t) (p t) := by
    simp only [phaseLagrangian_apply, partialQ_apply]; rw [deriv_const_sub]
  have h2 : (fun s ↦ deriv (fun v ↦ phaseLagrangian H s (q s) (p s)
      (Function.update (qdot s) i v)) (qdot s i)) = fun s ↦ p s i := by
    ext s; exact deriv_phaseLagrangian_qdot H i s (q s) (p s) (qdot s)
  rw [h1, h2, ((hasDerivAt_pi.mp hp) i).deriv]

/-- Evaluation of `δL / δp_i` on `phaseLagrangian H` when `H` is differentiable in `p_i`. -/
theorem variationalEulerP_phaseLagrangian {H : PhaseFun n} (i : Fin n)
    (q p qdot pdot : ℝ → Fin n → ℝ) {t : ℝ}
    (hHp : DifferentiableAt ℝ (fun x ↦ H t (q t) (Function.update (p t) i x)) (p t i)) :
    variationalEulerP (fun s q' p' qd _ ↦ phaseLagrangian H s q' p' qd) i q p qdot pdot t =
      qdot t i - partialP H i t (q t) (p t) := by
  rw [variationalEulerP_def]
  have hsum : (fun x ↦ ∑ j, Function.update (p t) i x j * qdot t j) =
      fun x ↦ x * qdot t i + ∑ j ∈ Finset.univ.erase i, p t j * qdot t j := by
    ext x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    refine congrArg (x * qdot t i + ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hlin : HasDerivAt (fun x ↦ ∑ j, Function.update (p t) i x j * qdot t j) (qdot t i)
      (p t i) := by
    rw [hsum]
    simpa using ((hasDerivAt_id (p t i)).mul_const (qdot t i)).add_const
      (∑ j ∈ Finset.univ.erase i, p t j * qdot t j)
  have h1 : deriv (fun x ↦ phaseLagrangian H t (q t) (Function.update (p t) i x) (qdot t))
      (p t i) = qdot t i - partialP H i t (q t) (p t) := by
    simp only [phaseLagrangian_apply, partialP_apply]
    exact (hlin.sub hHp.hasDerivAt).deriv
  rw [h1]; simp

/-- Equating the variational Euler operators `δL / δq^i` and `δL / δp_i` on `phaseLagrangian H`
to zero is equivalent to the canonical Hamilton equations `q̇^i = ∂H/∂p_i` and
`ṗ_i = -∂H/∂q^i`. -/
theorem euler_phaseLagrangian_eq_zero_iff_canonicalHamilton {H : PhaseFun n}
    {q p qdot pdot : ℝ → Fin n → ℝ} {t : ℝ}
    (hH : DifferentiableAt ℝ (uncurryPhaseFun H) (t, q t, p t))
    (hp : HasDerivAt p (pdot t) t) :
    ((∀ i, variationalEulerQ (fun s q' p' qd _ ↦ phaseLagrangian H s q' p' qd)
        i q p qdot pdot t = 0) ∧
      ∀ i, variationalEulerP (fun s q' p' qd _ ↦ phaseLagrangian H s q' p' qd)
        i q p qdot pdot t = 0) ↔
      IsCanonicalHamiltonJet H t (q t) (p t) (qdot t) (pdot t) := by
  have hHp (i : Fin n) :
      DifferentiableAt ℝ (fun x ↦ H t (q t) (Function.update (p t) i x)) (p t i) := by
    have hg : HasDerivAt (fun x : ℝ ↦ (t, q t, Function.update (p t) i x))
        (0, 0, Pi.single i 1) (p t i) :=
      (hasDerivAt_const (p t i) t).prodMk
        ((hasDerivAt_const (p t i) (q t)).prodMk (hasDerivAt_update (p t) i))
    exact (hH.hasFDerivAt.comp_hasDerivAt_of_eq (p t i) hg (by simp)).differentiableAt
  simp only [variationalEulerQ_phaseLagrangian H _ hp, variationalEulerP_phaseLagrangian _ _ _ _ _
    (hHp _), isCanonicalHamiltonJet_iff, sub_eq_zero]
  refine ⟨fun ⟨hq, hp'⟩ ↦ ⟨hp', fun i ↦ ?_⟩, fun ⟨hp', hq⟩ ↦ ⟨fun i ↦ ?_, hp'⟩⟩
  · linarith [hq i]
  · linarith [hq i]

end VariationalEuler

/-! ### 3. Point symmetry generators, current-value systems & symmetry determining equations -/

/-- Infinitesimal generator `X = ξ(t, q, p) ∂_t + η^i(t, q, p) ∂_{q^i} + ζ_i(t, q, p) ∂_{p_i}`
of a point transformation on extended `(t, q, p)` phase space. -/
@[ext]
structure PhaseGenerator (n : ℕ) where
  /-- Coefficient `ξ(t, q, p)` of `∂ / ∂t`. -/
  timeCoeff : PhaseFun n
  /-- Coefficients `η^i(t, q, p)` of `∂ / ∂q^i`. -/
  stateCoeff : Fin n → PhaseFun n
  /-- Coefficients `ζ_i(t, q, p)` of `∂ / ∂p_i`. -/
  costateCoeff : Fin n → PhaseFun n

section GeneratorsAndSymmetries

variable {n : ℕ}

instance instZeroPhaseGenerator : Zero (PhaseGenerator n) where zero := ⟨0, 0, 0⟩
instance instAddPhaseGenerator : Add (PhaseGenerator n) where
  add X Y := ⟨X.timeCoeff + Y.timeCoeff, X.stateCoeff + Y.stateCoeff,
    X.costateCoeff + Y.costateCoeff⟩
instance instNegPhaseGenerator : Neg (PhaseGenerator n) where
  neg X := ⟨-X.timeCoeff, -X.stateCoeff, -X.costateCoeff⟩
instance instSubPhaseGenerator : Sub (PhaseGenerator n) where
  sub X Y := ⟨X.timeCoeff - Y.timeCoeff, X.stateCoeff - Y.stateCoeff,
    X.costateCoeff - Y.costateCoeff⟩
instance instSMulPhaseGenerator : SMul ℝ (PhaseGenerator n) where
  smul c X := ⟨c • X.timeCoeff, c • X.stateCoeff, c • X.costateCoeff⟩

@[simp, grind =] theorem PhaseGenerator.zero_timeCoeff : (0 : PhaseGenerator n).timeCoeff = 0 := rfl
@[simp, grind =] theorem PhaseGenerator.zero_stateCoeff :
    (0 : PhaseGenerator n).stateCoeff = 0 := rfl
@[simp, grind =] theorem PhaseGenerator.zero_costateCoeff :
    (0 : PhaseGenerator n).costateCoeff = 0 := rfl
@[simp, grind =] theorem PhaseGenerator.add_timeCoeff (X Y : PhaseGenerator n) :
    (X + Y).timeCoeff = X.timeCoeff + Y.timeCoeff := rfl
@[simp, grind =] theorem PhaseGenerator.add_stateCoeff (X Y : PhaseGenerator n) :
    (X + Y).stateCoeff = X.stateCoeff + Y.stateCoeff := rfl
@[simp, grind =] theorem PhaseGenerator.add_costateCoeff (X Y : PhaseGenerator n) :
    (X + Y).costateCoeff = X.costateCoeff + Y.costateCoeff := rfl
@[simp, grind =] theorem PhaseGenerator.neg_timeCoeff (X : PhaseGenerator n) :
    (-X).timeCoeff = -X.timeCoeff := rfl
@[simp, grind =] theorem PhaseGenerator.neg_stateCoeff (X : PhaseGenerator n) :
    (-X).stateCoeff = -X.stateCoeff := rfl
@[simp, grind =] theorem PhaseGenerator.neg_costateCoeff (X : PhaseGenerator n) :
    (-X).costateCoeff = -X.costateCoeff := rfl
@[simp, grind =] theorem PhaseGenerator.sub_timeCoeff (X Y : PhaseGenerator n) :
    (X - Y).timeCoeff = X.timeCoeff - Y.timeCoeff := rfl
@[simp, grind =] theorem PhaseGenerator.sub_stateCoeff (X Y : PhaseGenerator n) :
    (X - Y).stateCoeff = X.stateCoeff - Y.stateCoeff := rfl
@[simp, grind =] theorem PhaseGenerator.sub_costateCoeff (X Y : PhaseGenerator n) :
    (X - Y).costateCoeff = X.costateCoeff - Y.costateCoeff := rfl
@[simp, grind =] theorem PhaseGenerator.smul_timeCoeff (c : ℝ) (X : PhaseGenerator n) :
    (c • X).timeCoeff = c • X.timeCoeff := rfl
@[simp, grind =] theorem PhaseGenerator.smul_stateCoeff (c : ℝ) (X : PhaseGenerator n) :
    (c • X).stateCoeff = c • X.stateCoeff := rfl
@[simp, grind =] theorem PhaseGenerator.smul_costateCoeff (c : ℝ) (X : PhaseGenerator n) :
    (c • X).costateCoeff = c • X.costateCoeff := rfl

instance instAddCommGroupPhaseGenerator : AddCommGroup (PhaseGenerator n) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _

instance instModulePhaseGenerator : Module ℝ (PhaseGenerator n) where
  one_smul _ := by ext <;> exact one_smul ℝ _
  mul_smul _ _ _ := by
    ext <;> exact mul_smul (_ : ℝ) (_ : ℝ) _
  smul_zero a := by
    ext
    · exact smul_zero a
    · simp [PhaseGenerator.smul_stateCoeff, PhaseGenerator.zero_stateCoeff]
    · simp [PhaseGenerator.smul_costateCoeff, PhaseGenerator.zero_costateCoeff]
  smul_add _ _ _ := by ext <;> exact smul_add (_ : ℝ) _ _
  add_smul _ _ _ := by ext <;> exact add_smul (_ : ℝ) (_ : ℝ) _
  zero_smul _ := by
    ext
    · exact zero_smul ℝ _
    · simp [PhaseGenerator.smul_stateCoeff, PhaseGenerator.zero_stateCoeff]
    · simp [PhaseGenerator.smul_costateCoeff, PhaseGenerator.zero_costateCoeff]

/-- Directional derivative `X(F) = ξ ∂_t F + ∑_i η^i ∂_{q^i} F + ∑_i ζ_i ∂_{p_i} F` of a
phase-space function `F` along a generator `X`. -/
noncomputable def PhaseGenerator.apply (X : PhaseGenerator n) (F : PhaseFun n) : PhaseFun n :=
  fun t q p ↦
    X.timeCoeff t q p * partialT F t q p +
      (∑ i, X.stateCoeff i t q p * partialQ F i t q p) +
      ∑ i, X.costateCoeff i t q p * partialP F i t q p

theorem PhaseGenerator.apply_def (X : PhaseGenerator n) (F : PhaseFun n) :
    X.apply F = fun t q p ↦
      X.timeCoeff t q p * partialT F t q p +
        (∑ i, X.stateCoeff i t q p * partialQ F i t q p) +
        ∑ i, X.costateCoeff i t q p * partialP F i t q p := rfl

@[simp, grind =]
theorem PhaseGenerator.apply_eval (X : PhaseGenerator n) (F : PhaseFun n) (t : ℝ)
    (q p : Fin n → ℝ) :
    X.apply F t q p =
      X.timeCoeff t q p * partialT F t q p +
        (∑ i, X.stateCoeff i t q p * partialQ F i t q p) +
        ∑ i, X.costateCoeff i t q p * partialP F i t q p := rfl

/-- Directional derivative expressed via `fderiv` when `F` is differentiable at `(t, q, p)`. -/
theorem PhaseGenerator.apply_eq_fderiv {X : PhaseGenerator n} {F : PhaseFun n} {t : ℝ}
    {q p : Fin n → ℝ} (hF : DifferentiableAt ℝ (uncurryPhaseFun F) (t, q, p)) :
    X.apply F t q p =
      fderiv ℝ (uncurryPhaseFun F) (t, q, p)
        (X.timeCoeff t q p, fun i ↦ X.stateCoeff i t q p, fun i ↦ X.costateCoeff i t q p) := by
  rw [fderiv_uncurryPhaseFun_apply hF, PhaseGenerator.apply_eval]

/-- Linearity of `PhaseGenerator.apply` in the generator `X`: zero generator. -/
theorem PhaseGenerator.zero_apply (F : PhaseFun n) (t : ℝ) (q p : Fin n → ℝ) :
    (0 : PhaseGenerator n).apply F t q p = 0 := by simp

/-- Linearity of `PhaseGenerator.apply` in the generator `X`: addition. -/
theorem PhaseGenerator.add_apply (X Y : PhaseGenerator n) (F : PhaseFun n) (t : ℝ)
    (q p : Fin n → ℝ) :
    (X + Y).apply F t q p = X.apply F t q p + Y.apply F t q p := by
  simp only [PhaseGenerator.apply_eval, PhaseGenerator.add_timeCoeff,
    PhaseGenerator.add_stateCoeff, PhaseGenerator.add_costateCoeff, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]; ring

/-- Linearity of `PhaseGenerator.apply` in the generator `X`: scalar multiplication. -/
theorem PhaseGenerator.smul_apply (c : ℝ) (X : PhaseGenerator n) (F : PhaseFun n) (t : ℝ)
    (q p : Fin n → ℝ) :
    (c • X).apply F t q p = c * X.apply F t q p := by
  simp only [PhaseGenerator.apply_eval, PhaseGenerator.smul_timeCoeff,
    PhaseGenerator.smul_stateCoeff, PhaseGenerator.smul_costateCoeff, Pi.smul_apply, smul_eq_mul]
  have hQ : (∑ i, c * X.stateCoeff i t q p * partialQ F i t q p) =
      c * ∑ i, X.stateCoeff i t q p * partialQ F i t q p := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hP : (∑ i, c * X.costateCoeff i t q p * partialP F i t q p) =
      c * ∑ i, X.costateCoeff i t q p * partialP F i t q p := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hQ, hP]; ring

/-- Linearity of `PhaseGenerator.apply` in the target function `F`: addition. -/
theorem PhaseGenerator.apply_add (X : PhaseGenerator n) {F G : PhaseFun n} {t : ℝ}
    {q p : Fin n → ℝ} (hF : DifferentiableAt ℝ (uncurryPhaseFun F) (t, q, p))
    (hG : DifferentiableAt ℝ (uncurryPhaseFun G) (t, q, p)) :
    X.apply (F + G) t q p = X.apply F t q p + X.apply G t q p := by
  have hFG : DifferentiableAt ℝ (uncurryPhaseFun (F + G)) (t, q, p) := hF.add hG
  rw [X.apply_eq_fderiv hFG, X.apply_eq_fderiv hF, X.apply_eq_fderiv hG,
    uncurryPhaseFun_add, fderiv_add hF hG]
  rfl

/-- Linearity of `PhaseGenerator.apply` in the target function `F`: scalar multiplication. -/
theorem PhaseGenerator.apply_smul (X : PhaseGenerator n) (c : ℝ) (F : PhaseFun n) (t : ℝ)
    (q p : Fin n → ℝ) :
    X.apply (c • F) t q p = c * X.apply F t q p := by
  have hT : partialT (c • F) t q p = c * partialT F t q p := by simp [partialT_apply]
  have hQ (i : Fin n) : partialQ (c • F) i t q p = c * partialQ F i t q p := by
    simp [partialQ_apply]
  have hP (i : Fin n) : partialP (c • F) i t q p = c * partialP F i t q p := by
    simp [partialP_apply]
  simp only [PhaseGenerator.apply_eval, hT, hQ, hP]
  have hsumQ : (∑ i, X.stateCoeff i t q p * (c * partialQ F i t q p)) =
      c * ∑ i, X.stateCoeff i t q p * partialQ F i t q p := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsumP : (∑ i, X.costateCoeff i t q p * (c * partialP F i t q p)) =
      c * ∑ i, X.costateCoeff i t q p * partialP F i t q p := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsumQ, hsumP]; ring

/-- Jet-level current-value Hamiltonian system `q̇^i = ∂H/∂p_i` and `ṗ_i = -∂H/∂q^i + Γ_i`. -/
def IsCurrentValueHamiltonJet (H : PhaseFun n) (Γ : Fin n → PhaseFun n) (t : ℝ)
    (q p qdot pdot : Fin n → ℝ) : Prop :=
  (∀ i, qdot i = partialP H i t q p) ∧ ∀ i, pdot i = -partialQ H i t q p + Γ i t q p

theorem isCurrentValueHamiltonJet_iff (H : PhaseFun n) (Γ : Fin n → PhaseFun n) (t : ℝ)
    (q p qdot pdot : Fin n → ℝ) :
    IsCurrentValueHamiltonJet H Γ t q p qdot pdot ↔
      (∀ i, qdot i = partialP H i t q p) ∧ ∀ i, pdot i = -partialQ H i t q p + Γ i t q p :=
  Iff.rfl

/-- Trajectory-level current-value Hamiltonian system on a time domain `J : Set ℝ`. -/
def IsCurrentValueHamiltonSolOn (H : PhaseFun n) (Γ : Fin n → PhaseFun n)
    (q p : ℝ → Fin n → ℝ) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, HasDerivAt q (fun i ↦ partialP H i t (q t) (p t)) t ∧
    HasDerivAt p (fun i ↦ -partialQ H i t (q t) (p t) + Γ i t (q t) (p t)) t

theorem isCurrentValueHamiltonSolOn_iff (H : PhaseFun n) (Γ : Fin n → PhaseFun n)
    (q p : ℝ → Fin n → ℝ) (J : Set ℝ) :
    IsCurrentValueHamiltonSolOn H Γ q p J ↔
      ∀ t ∈ J, HasDerivAt q (fun i ↦ partialP H i t (q t) (p t)) t ∧
        HasDerivAt p (fun i ↦ -partialQ H i t (q t) (p t) + Γ i t (q t) (p t)) t := Iff.rfl

@[simp, grind =]
theorem isCurrentValueHamiltonJet_zero (H : PhaseFun n) (t : ℝ) (q p qdot pdot : Fin n → ℝ) :
    IsCurrentValueHamiltonJet H 0 t q p qdot pdot ↔
      IsCanonicalHamiltonJet H t q p qdot pdot := by
  simp [IsCurrentValueHamiltonJet, IsCanonicalHamiltonJet]

@[simp, grind =]
theorem isCurrentValueHamiltonSolOn_zero (H : PhaseFun n) (q p : ℝ → Fin n → ℝ) (J : Set ℝ) :
    IsCurrentValueHamiltonSolOn H 0 q p J ↔ IsCanonicalHamiltonSolOn H q p J := by
  simp [IsCurrentValueHamiltonSolOn, IsCanonicalHamiltonSolOn]

/-- Pointwise first-prolongation point-symmetry determining equations for the canonical Hamilton
system `q̇^i = ∂H/∂p_i`, `ṗ_i = -∂H/∂q^i`. -/
def IsCanonicalPointSymmetryAt (X : PhaseGenerator n) (H : PhaseFun n) (t : ℝ)
    (q p : Fin n → ℝ) : Prop :=
  let qdot := fun j ↦ partialP H j t q p
  let pdot := fun j ↦ -partialQ H j t q p
  (∀ i, totalDeriv (X.stateCoeff i) t q p qdot pdot -
      qdot i * totalDeriv X.timeCoeff t q p qdot pdot -
      X.apply (partialP H i) t q p = 0) ∧
    ∀ i, totalDeriv (X.costateCoeff i) t q p qdot pdot -
      pdot i * totalDeriv X.timeCoeff t q p qdot pdot +
      X.apply (partialQ H i) t q p = 0

/-- Domain-level canonical point-symmetry determining equations on `Ω`. -/
def IsCanonicalPointSymmetryOn (X : PhaseGenerator n) (H : PhaseFun n)
    (Ω : Set (ℝ × (Fin n → ℝ) × (Fin n → ℝ))) : Prop :=
  ∀ z ∈ Ω, IsCanonicalPointSymmetryAt X H z.1 z.2.1 z.2.2

/-- Pointwise first-prolongation point-symmetry determining equations for the current-value
Hamiltonian system `q̇^i = ∂H/∂p_i`, `ṗ_i = -∂H/∂q^i + Γ_i`. -/
def IsCurrentValuePointSymmetryAt (X : PhaseGenerator n) (H : PhaseFun n)
    (Γ : Fin n → PhaseFun n) (t : ℝ) (q p : Fin n → ℝ) : Prop :=
  let qdot := fun j ↦ partialP H j t q p
  let pdot := fun j ↦ -partialQ H j t q p + Γ j t q p
  (∀ i, totalDeriv (X.stateCoeff i) t q p qdot pdot -
      qdot i * totalDeriv X.timeCoeff t q p qdot pdot -
      X.apply (partialP H i) t q p = 0) ∧
    ∀ i, totalDeriv (X.costateCoeff i) t q p qdot pdot -
      pdot i * totalDeriv X.timeCoeff t q p qdot pdot +
      X.apply (partialQ H i - Γ i) t q p = 0

/-- Domain-level point-symmetry determining equations for a current-value Hamiltonian system. -/
def IsCurrentValuePointSymmetryOn (X : PhaseGenerator n) (H : PhaseFun n)
    (Γ : Fin n → PhaseFun n) (Ω : Set (ℝ × (Fin n → ℝ) × (Fin n → ℝ))) : Prop :=
  ∀ z ∈ Ω, IsCurrentValuePointSymmetryAt X H Γ z.1 z.2.1 z.2.2

@[simp, grind =]
theorem isCurrentValuePointSymmetryAt_zero (X : PhaseGenerator n) (H : PhaseFun n) (t : ℝ)
    (q p : Fin n → ℝ) :
    IsCurrentValuePointSymmetryAt X H 0 t q p ↔ IsCanonicalPointSymmetryAt X H t q p := by
  simp [IsCurrentValuePointSymmetryAt, IsCanonicalPointSymmetryAt]

@[simp, grind =]
theorem isCurrentValuePointSymmetryOn_zero (X : PhaseGenerator n) (H : PhaseFun n)
    (Ω : Set (ℝ × (Fin n → ℝ) × (Fin n → ℝ))) :
    IsCurrentValuePointSymmetryOn X H 0 Ω ↔ IsCanonicalPointSymmetryOn X H Ω := by
  simp [IsCurrentValuePointSymmetryOn, IsCanonicalPointSymmetryOn]

end GeneratorsAndSymmetries

/-! ### 4. Off-shell Poincaré–Cartan action variation, repaired action symmetry & errata -/

section ActionSymmetries

variable {n : ℕ}

/-- Off-shell infinitesimal variation density
`∑_i ζ_i q̇^i + ∑_i p_i D(η^i) - X(H) - H D(ξ)` of the Poincaré–Cartan action 1-form
`p_i dq^i - H dt` along a phase-space jet `(t, q, p, qdot, pdot)`. -/
noncomputable def actionVariation (X : PhaseGenerator n) (H : PhaseFun n) (t : ℝ)
    (q p qdot pdot : Fin n → ℝ) : ℝ :=
  (∑ i, X.costateCoeff i t q p * qdot i) +
    (∑ i, p i * totalDeriv (X.stateCoeff i) t q p qdot pdot) -
    X.apply H t q p - H t q p * totalDeriv X.timeCoeff t q p qdot pdot

theorem actionVariation_def (X : PhaseGenerator n) (H : PhaseFun n) :
    actionVariation X H = fun t q p qdot pdot ↦
      (∑ i, X.costateCoeff i t q p * qdot i) +
        (∑ i, p i * totalDeriv (X.stateCoeff i) t q p qdot pdot) -
        X.apply H t q p - H t q p * totalDeriv X.timeCoeff t q p qdot pdot := rfl

@[simp, grind =]
theorem actionVariation_apply (X : PhaseGenerator n) (H : PhaseFun n) (t : ℝ)
    (q p qdot pdot : Fin n → ℝ) :
    actionVariation X H t q p qdot pdot =
      (∑ i, X.costateCoeff i t q p * qdot i) +
        (∑ i, p i * totalDeriv (X.stateCoeff i) t q p qdot pdot) -
        X.apply H t q p - H t q p * totalDeriv X.timeCoeff t q p qdot pdot := rfl

/-- Deformed Poincaré–Cartan integrand under `t_ε = t + ε ξ`, `q_ε = q + ε η`, `p_ε = p + ε ζ`. -/
noncomputable def deformedActionIntegrand (X : PhaseGenerator n) (H : PhaseFun n)
    (q p : ℝ → Fin n → ℝ) (ε t : ℝ) : ℝ :=
  let tDef : ℝ → ℝ := fun s ↦ s + ε * X.timeCoeff s (q s) (p s)
  let qDef : Fin n → ℝ → ℝ := fun i s ↦ q s i + ε * X.stateCoeff i s (q s) (p s)
  let pDef : Fin n → ℝ := fun i ↦ p t i + ε * X.costateCoeff i t (q t) (p t)
  (∑ i, pDef i * deriv (qDef i) t) -
    H (tDef t) (fun i ↦ qDef i t) pDef * deriv tDef t

theorem deformedActionIntegrand_def (X : PhaseGenerator n) (H : PhaseFun n)
    (q p : ℝ → Fin n → ℝ) (ε t : ℝ) :
    deformedActionIntegrand X H q p ε t =
      (∑ i, (p t i + ε * X.costateCoeff i t (q t) (p t)) *
          deriv (fun s ↦ q s i + ε * X.stateCoeff i s (q s) (p s)) t) -
        H (t + ε * X.timeCoeff t (q t) (p t))
          (fun i ↦ q t i + ε * X.stateCoeff i t (q t) (p t))
          (fun i ↦ p t i + ε * X.costateCoeff i t (q t) (p t)) *
          deriv (fun s ↦ s + ε * X.timeCoeff s (q s) (p s)) t := rfl

/-- Deformed Poincaré–Cartan action integral over `[a, b]` under `(t_ε, q_ε, p_ε)`. -/
noncomputable def deformedAction (X : PhaseGenerator n) (H : PhaseFun n)
    (q p : ℝ → Fin n → ℝ) (a b ε : ℝ) : ℝ :=
  ∫ t in a..b, deformedActionIntegrand X H q p ε t

theorem deformedAction_def (X : PhaseGenerator n) (H : PhaseFun n)
    (q p : ℝ → Fin n → ℝ) (a b ε : ℝ) :
    deformedAction X H q p a b ε = ∫ t in a..b, deformedActionIntegrand X H q p ε t := rfl

@[simp, grind =]
theorem deformedAction_zero (X : PhaseGenerator n) (H : PhaseFun n)
    (q p : ℝ → Fin n → ℝ) (a b : ℝ) :
    deformedAction X H q p a b 0 =
      ∫ t in a..b, phaseLagrangian H t (q t) (p t) (fun i ↦ deriv (fun s ↦ q s i) t) := by
  rw [deformedAction_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp [deformedActionIntegrand_def, phaseLagrangian_apply]

/-- Pointwise `ε`-derivative at `ε = 0` of `deformedActionIntegrand` equals `actionVariation`. -/
theorem hasDerivAt_deformedActionIntegrand_zero {X : PhaseGenerator n} {H : PhaseFun n}
    {q p : ℝ → Fin n → ℝ} {qdot pdot : Fin n → ℝ} {t : ℝ}
    (hH : DifferentiableAt ℝ (uncurryPhaseFun H) (t, q t, p t))
    (hξ : DifferentiableAt ℝ (uncurryPhaseFun X.timeCoeff) (t, q t, p t))
    (hη : ∀ i, DifferentiableAt ℝ (uncurryPhaseFun (X.stateCoeff i)) (t, q t, p t))
    (hq : HasDerivAt q qdot t) (hp : HasDerivAt p pdot t) :
    HasDerivAt (fun ε ↦ deformedActionIntegrand X H q p ε t)
      (actionVariation X H t (q t) (p t) qdot pdot) 0 := by
  have ht_deriv (ε : ℝ) : deriv (fun s ↦ s + ε * X.timeCoeff s (q s) (p s)) t =
      1 + ε * totalDeriv X.timeCoeff t (q t) (p t) qdot pdot :=
    ((hasDerivAt_id t).add ((hasDerivAt_comp_phaseCurve hξ hq hp).const_mul ε)).deriv
  have hq_deriv (ε : ℝ) (i : Fin n) :
      deriv (fun s ↦ q s i + ε * X.stateCoeff i s (q s) (p s)) t =
        qdot i + ε * totalDeriv (X.stateCoeff i) t (q t) (p t) qdot pdot :=
    (((hasDerivAt_pi.mp hq) i).add
      ((hasDerivAt_comp_phaseCurve (hη i) hq hp).const_mul ε)).deriv
  have hcongr : (fun ε ↦ deformedActionIntegrand X H q p ε t) = fun ε ↦
      (∑ i, (p t i + ε * X.costateCoeff i t (q t) (p t)) *
          (qdot i + ε * totalDeriv (X.stateCoeff i) t (q t) (p t) qdot pdot)) -
        uncurryPhaseFun H (t + ε * X.timeCoeff t (q t) (p t),
          fun i ↦ q t i + ε * X.stateCoeff i t (q t) (p t),
          fun i ↦ p t i + ε * X.costateCoeff i t (q t) (p t)) *
          (1 + ε * totalDeriv X.timeCoeff t (q t) (p t) qdot pdot) := by
    ext ε; simp only [deformedActionIntegrand_def, ht_deriv, hq_deriv, uncurryPhaseFun_apply]
  rw [hcongr]
  have hsum : HasDerivAt
      (fun ε : ℝ ↦ ∑ i, (p t i + ε * X.costateCoeff i t (q t) (p t)) *
        (qdot i + ε * totalDeriv (X.stateCoeff i) t (q t) (p t) qdot pdot))
      (∑ i, (X.costateCoeff i t (q t) (p t) * qdot i +
        p t i * totalDeriv (X.stateCoeff i) t (q t) (p t) qdot pdot)) 0 := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have h1 : HasDerivAt (fun ε : ℝ ↦ p t i + ε * X.costateCoeff i t (q t) (p t))
        (X.costateCoeff i t (q t) (p t)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
        (X.costateCoeff i t (q t) (p t))).const_add (p t i)
    have h2 : HasDerivAt
        (fun ε : ℝ ↦ qdot i + ε * totalDeriv (X.stateCoeff i) t (q t) (p t) qdot pdot)
        (totalDeriv (X.stateCoeff i) t (q t) (p t) qdot pdot) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
        (totalDeriv (X.stateCoeff i) t (q t) (p t) qdot pdot)).const_add (qdot i)
    exact (h1.mul h2).congr_deriv (by simp)
  have hcurve : HasDerivAt
      (fun ε : ℝ ↦ (t + ε * X.timeCoeff t (q t) (p t),
        fun i ↦ q t i + ε * X.stateCoeff i t (q t) (p t),
        fun i ↦ p t i + ε * X.costateCoeff i t (q t) (p t)))
      (X.timeCoeff t (q t) (p t), fun i ↦ X.stateCoeff i t (q t) (p t),
        fun i ↦ X.costateCoeff i t (q t) (p t)) 0 := by
    have hT : HasDerivAt (fun ε : ℝ ↦ t + ε * X.timeCoeff t (q t) (p t))
        (X.timeCoeff t (q t) (p t)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (X.timeCoeff t (q t) (p t))).const_add t
    have hQ : HasDerivAt (fun ε : ℝ ↦ fun i ↦ q t i + ε * X.stateCoeff i t (q t) (p t))
        (fun i ↦ X.stateCoeff i t (q t) (p t)) 0 := by
      rw [hasDerivAt_pi]; intro i
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
        (X.stateCoeff i t (q t) (p t))).const_add (q t i)
    have hP : HasDerivAt (fun ε : ℝ ↦ fun i ↦ p t i + ε * X.costateCoeff i t (q t) (p t))
        (fun i ↦ X.costateCoeff i t (q t) (p t)) 0 := by
      rw [hasDerivAt_pi]; intro i
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
        (X.costateCoeff i t (q t) (p t))).const_add (p t i)
    exact hT.prodMk (hQ.prodMk hP)
  have hHε : HasDerivAt
      (fun ε : ℝ ↦ uncurryPhaseFun H (t + ε * X.timeCoeff t (q t) (p t),
        fun i ↦ q t i + ε * X.stateCoeff i t (q t) (p t),
        fun i ↦ p t i + ε * X.costateCoeff i t (q t) (p t)))
      (X.apply H t (q t) (p t)) 0 := by
    rw [X.apply_eq_fderiv hH]
    exact hH.hasFDerivAt.comp_hasDerivAt_of_eq 0 hcurve (by simp)
  have htε : HasDerivAt
      (fun ε : ℝ ↦ 1 + ε * totalDeriv X.timeCoeff t (q t) (p t) qdot pdot)
      (totalDeriv X.timeCoeff t (q t) (p t) qdot pdot) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
      (totalDeriv X.timeCoeff t (q t) (p t) qdot pdot)).const_add 1
  refine (hsum.sub (hHε.mul htε)).congr_deriv ?_
  simp only [uncurryPhaseFun_apply, zero_mul, add_zero, mul_one, Finset.sum_add_distrib,
    actionVariation_apply]
  have hq_eta : (fun i ↦ q t i) = q t := rfl
  have hp_eta : (fun i ↦ p t i) = p t := rfl
  rw [hq_eta, hp_eta]
  ring

/-- Repaired off-shell Hamilton action symmetry characterization:
`actionVariation X H = totalDeriv B` iff
`∑_i ζ_i q̇^i + ∑_i p_i D(η^i) - X(H) - H D(ξ) - D(B) = 0`. -/
theorem actionVariation_eq_totalDeriv_iff (X : PhaseGenerator n) (H B : PhaseFun n) (t : ℝ)
    (q p qdot pdot : Fin n → ℝ) :
    actionVariation X H t q p qdot pdot = totalDeriv B t q p qdot pdot ↔
      (∑ i, X.costateCoeff i t q p * qdot i) +
        (∑ i, p i * totalDeriv (X.stateCoeff i) t q p qdot pdot) -
        X.apply H t q p - H t q p * totalDeriv X.timeCoeff t q p qdot pdot -
        totalDeriv B t q p qdot pdot = 0 := by
  rw [actionVariation_apply, sub_eq_zero]

/-- Differentiating the deformed Poincaré–Cartan action integral at `ε = 0` along any `C¹` curve
`(q, p)` in an open domain `Ω` yields the interval integral of `actionVariation`. -/
theorem hasDerivAt_deformedAction_zero {X : PhaseGenerator n} {H : PhaseFun n}
    {Ω : Set (ℝ × (Fin n → ℝ) × (Fin n → ℝ))} (hΩ : IsOpen Ω)
    (hH : ContDiffOn ℝ 1 (uncurryPhaseFun H) Ω)
    (hξ : ContDiffOn ℝ 1 (uncurryPhaseFun X.timeCoeff) Ω)
    (hη : ∀ i, ContDiffOn ℝ 1 (uncurryPhaseFun (X.stateCoeff i)) Ω)
    (hζ : ∀ i, ContinuousOn (uncurryPhaseFun (X.costateCoeff i)) Ω)
    {q p : ℝ → Fin n → ℝ} (hq : ContDiff ℝ 1 q) (hp : ContDiff ℝ 1 p) {a b : ℝ}
    (hmem : ∀ t ∈ uIcc a b, (t, q t, p t) ∈ Ω) :
    HasDerivAt (deformedAction X H q p a b)
      (∫ t in a..b, actionVariation X H t (q t) (p t) (deriv q t) (deriv p t)) 0 := by
  let γ : ℝ → ℝ × (Fin n → ℝ) × (Fin n → ℝ) := fun t ↦ (t, q t, p t)
  have hγ_cont : Continuous γ := continuous_id.prodMk (hq.continuous.prodMk hp.continuous)
  have hK_compact : IsCompact (γ '' uIcc a b) := isCompact_uIcc.image hγ_cont
  have hK_sub : γ '' uIcc a b ⊆ Ω := by rintro z ⟨t, ht, rfl⟩; exact hmem t ht
  obtain ⟨δ, hδ_pos, hδ_thick⟩ := hK_compact.exists_thickening_subset_open hΩ hK_sub
  let vec : ℝ → ℝ × (Fin n → ℝ) × (Fin n → ℝ) := fun t ↦
    (X.timeCoeff t (q t) (p t), fun i ↦ X.stateCoeff i t (q t) (p t),
      fun i ↦ X.costateCoeff i t (q t) (p t))
  have hvec_cont : ContinuousOn vec (uIcc a b) := by
    refine ContinuousOn.prodMk ?_ (ContinuousOn.prodMk ?_ ?_)
    · exact hξ.continuousOn.comp hγ_cont.continuousOn fun t ht ↦ hmem t ht
    · exact continuousOn_pi.mpr fun i ↦
        (hη i).continuousOn.comp hγ_cont.continuousOn fun t ht ↦ hmem t ht
    · exact continuousOn_pi.mpr fun i ↦
        (hζ i).comp hγ_cont.continuousOn fun t ht ↦ hmem t ht
  have hbdd : BddAbove ((fun t ↦ dist (0 : ℝ × (Fin n → ℝ) × (Fin n → ℝ)) (vec t)) '' uIcc a b) :=
    (isCompact_uIcc.image_of_continuousOn
      ((continuous_const.dist continuous_id).continuousOn.comp hvec_cont
        (fun t _ ↦ mem_univ _))).bddAbove
  let M : ℝ := sSup ((fun t ↦ dist (0 : ℝ × (Fin n → ℝ) × (Fin n → ℝ)) (vec t)) '' uIcc a b) + 1
  have hM_pos : 0 < M := by
    have hnn : 0 ≤ sSup ((fun t ↦ dist (0 : ℝ × (Fin n → ℝ) × (Fin n → ℝ)) (vec t)) ''
        uIcc a b) :=
      Real.sSup_nonneg (fun _ ⟨_, _, heq⟩ ↦ heq ▸ dist_nonneg)
    linarith
  let r : ℝ := δ / (2 * M)
  have hr_pos : 0 < r := div_pos hδ_pos (by positivity)
  let Φ : ℝ × ℝ → ℝ × (Fin n → ℝ) × (Fin n → ℝ) := fun z ↦
    (z.2 + z.1 * X.timeCoeff z.2 (q z.2) (p z.2),
      fun i ↦ q z.2 i + z.1 * X.stateCoeff i z.2 (q z.2) (p z.2),
      fun i ↦ p z.2 i + z.1 * X.costateCoeff i z.2 (q z.2) (p z.2))
  have hΦ_mem : ∀ z ∈ ball (0 : ℝ) r ×ˢ uIcc a b, Φ z ∈ Ω := by
    intro z hz
    have hdiff : Φ z - γ z.2 = z.1 • vec z.2 := by ext <;> simp [Φ, γ, vec]
    have hdist : dist (Φ z) (γ z.2) < δ := by
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs]
      have hz1 : |z.1| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hz.1
      have hvec_le : ‖vec z.2‖ < M := by
        have h1 : ‖vec z.2‖ ≤ sSup ((fun t ↦ dist (0 : ℝ × (Fin n → ℝ) × (Fin n → ℝ))
            (vec t)) '' uIcc a b) := by
          rw [← dist_zero_left]
          exact le_csSup hbdd ⟨z.2, hz.2, rfl⟩
        linarith
      calc |z.1| * ‖vec z.2‖ < r * M := mul_lt_mul' hz1.le hvec_le (norm_nonneg _) hr_pos
        _ = δ / 2 := by simp [r]; field_simp
        _ < δ := half_lt_self hδ_pos
    exact hδ_thick (Metric.mem_thickening_iff.mpr ⟨γ z.2, ⟨z.2, hz.2, rfl⟩, hdist⟩)
  let G : ℝ × ℝ → ℝ := fun z ↦ deformedActionIntegrand X H q p z.1 z.2
  have hG_eq : ∀ ε ∈ ball (0 : ℝ) r, ∀ t ∈ uIcc a b,
      G (ε, t) =
        (∑ i, (p t i + ε * X.costateCoeff i t (q t) (p t)) *
            (deriv q t i +
              ε * totalDeriv (X.stateCoeff i) t (q t) (p t) (deriv q t) (deriv p t))) -
          uncurryPhaseFun H (Φ (ε, t)) *
            (1 + ε * totalDeriv X.timeCoeff t (q t) (p t) (deriv q t) (deriv p t)) := by
    intro ε _ t ht
    have hmt : (t, q t, p t) ∈ Ω := hmem t ht
    have hq_t : HasDerivAt q (deriv q t) t := (hq.differentiable one_ne_zero t).hasDerivAt
    have hp_t : HasDerivAt p (deriv p t) t := (hp.differentiable one_ne_zero t).hasDerivAt
    have hξ_t : DifferentiableAt ℝ (uncurryPhaseFun X.timeCoeff) (t, q t, p t) :=
      (hξ.differentiableOn one_ne_zero (t, q t, p t) hmt).differentiableAt (hΩ.mem_nhds hmt)
    have hη_t (i : Fin n) : DifferentiableAt ℝ (uncurryPhaseFun (X.stateCoeff i))
        (t, q t, p t) :=
      ((hη i).differentiableOn one_ne_zero (t, q t, p t) hmt).differentiableAt (hΩ.mem_nhds hmt)
    have htd : deriv (fun s ↦ s + ε * X.timeCoeff s (q s) (p s)) t =
        1 + ε * totalDeriv X.timeCoeff t (q t) (p t) (deriv q t) (deriv p t) :=
      ((hasDerivAt_id t).add ((hasDerivAt_comp_phaseCurve hξ_t hq_t hp_t).const_mul ε)).deriv
    have hqd (i : Fin n) : deriv (fun s ↦ q s i + ε * X.stateCoeff i s (q s) (p s)) t =
        deriv q t i + ε * totalDeriv (X.stateCoeff i) t (q t) (p t) (deriv q t) (deriv p t) :=
      (((hasDerivAt_pi.mp hq_t) i).add
        ((hasDerivAt_comp_phaseCurve (hη_t i) hq_t hp_t).const_mul ε)).deriv
    simp only [G, deformedActionIntegrand_def, Φ, htd, hqd, uncurryPhaseFun_apply]
  let G' : ℝ × ℝ → ℝ := fun z ↦
    let ε := z.1
    let t := z.2
    let td := totalDeriv X.timeCoeff t (q t) (p t) (deriv q t) (deriv p t)
    let qd := fun i ↦ totalDeriv (X.stateCoeff i) t (q t) (p t) (deriv q t) (deriv p t)
    (∑ i, (X.costateCoeff i t (q t) (p t) * (deriv q t i + ε * qd i) +
        (p t i + ε * X.costateCoeff i t (q t) (p t)) * qd i)) -
      (fderiv ℝ (uncurryPhaseFun H) (Φ (ε, t)) (vec t) * (1 + ε * td) +
        uncurryPhaseFun H (Φ (ε, t)) * td)
  have hG_diff : ∀ t ∈ Ι a b, ∀ ε ∈ ball (0 : ℝ) (r / 2),
      HasDerivAt (fun x ↦ G (x, t)) (G' (ε, t)) ε := by
    intro t ht ε hε
    have ht_icc : t ∈ uIcc a b := uIoc_subset_uIcc ht
    have hε_r : ε ∈ ball (0 : ℝ) r := Metric.ball_subset_ball (half_le_self hr_pos.le) hε
    have hev : (fun x ↦ G (x, t)) =ᶠ[𝓝 ε] fun x ↦
        (∑ i, (p t i + x * X.costateCoeff i t (q t) (p t)) *
            (deriv q t i +
              x * totalDeriv (X.stateCoeff i) t (q t) (p t) (deriv q t) (deriv p t))) -
          uncurryPhaseFun H (Φ (x, t)) *
            (1 + x * totalDeriv X.timeCoeff t (q t) (p t) (deriv q t) (deriv p t)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hε_r] with x hx
      exact hG_eq x hx t ht_icc
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hsum : HasDerivAt
        (fun x ↦ ∑ i, (p t i + x * X.costateCoeff i t (q t) (p t)) *
          (deriv q t i +
            x * totalDeriv (X.stateCoeff i) t (q t) (p t) (deriv q t) (deriv p t)))
        (∑ i, (X.costateCoeff i t (q t) (p t) * (deriv q t i +
            ε * totalDeriv (X.stateCoeff i) t (q t) (p t) (deriv q t) (deriv p t)) +
          (p t i + ε * X.costateCoeff i t (q t) (p t)) *
            totalDeriv (X.stateCoeff i) t (q t) (p t) (deriv q t) (deriv p t))) ε := by
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      have h1 : HasDerivAt (fun x ↦ p t i + x * X.costateCoeff i t (q t) (p t))
          (X.costateCoeff i t (q t) (p t)) ε := by
        simpa using ((hasDerivAt_id ε).mul_const
          (X.costateCoeff i t (q t) (p t))).const_add (p t i)
      have h2 : HasDerivAt (fun x ↦ deriv q t i +
            x * totalDeriv (X.stateCoeff i) t (q t) (p t) (deriv q t) (deriv p t))
          (totalDeriv (X.stateCoeff i) t (q t) (p t) (deriv q t) (deriv p t)) ε := by
        simpa using ((hasDerivAt_id ε).mul_const
          (totalDeriv (X.stateCoeff i) t (q t) (p t) (deriv q t) (deriv p t))).const_add
          (deriv q t i)
      exact h1.mul h2
    have hcurve : HasDerivAt (fun x ↦ Φ (x, t)) (vec t) ε := by
      have hT : HasDerivAt (fun x ↦ t + x * X.timeCoeff t (q t) (p t))
          (X.timeCoeff t (q t) (p t)) ε := by
        simpa using ((hasDerivAt_id ε).mul_const (X.timeCoeff t (q t) (p t))).const_add t
      have hQ : HasDerivAt (fun x ↦ fun i ↦ q t i + x * X.stateCoeff i t (q t) (p t))
          (fun i ↦ X.stateCoeff i t (q t) (p t)) ε := by
        rw [hasDerivAt_pi]; intro i
        simpa using ((hasDerivAt_id ε).mul_const
          (X.stateCoeff i t (q t) (p t))).const_add (q t i)
      have hP : HasDerivAt (fun x ↦ fun i ↦ p t i + x * X.costateCoeff i t (q t) (p t))
          (fun i ↦ X.costateCoeff i t (q t) (p t)) ε := by
        rw [hasDerivAt_pi]; intro i
        simpa using ((hasDerivAt_id ε).mul_const
          (X.costateCoeff i t (q t) (p t))).const_add (p t i)
      exact hT.prodMk (hQ.prodMk hP)
    have hH_at : DifferentiableAt ℝ (uncurryPhaseFun H) (Φ (ε, t)) :=
      (hH.differentiableOn one_ne_zero _ (hΦ_mem (ε, t) ⟨hε_r, ht_icc⟩)).differentiableAt
        (hΩ.mem_nhds (hΦ_mem (ε, t) ⟨hε_r, ht_icc⟩))
    have ht_comp : HasDerivAt (fun x ↦ 1 + x * totalDeriv X.timeCoeff t (q t) (p t)
          (deriv q t) (deriv p t))
        (totalDeriv X.timeCoeff t (q t) (p t) (deriv q t) (deriv p t)) ε := by
      simpa using ((hasDerivAt_id ε).mul_const
        (totalDeriv X.timeCoeff t (q t) (p t) (deriv q t) (deriv p t))).const_add 1
    exact hsum.sub ((hH_at.hasFDerivAt.comp_hasDerivAt ε hcurve).mul ht_comp)
  have htd_cont : ContinuousOn
      (fun t ↦ totalDeriv X.timeCoeff t (q t) (p t) (deriv q t) (deriv p t)) (uIcc a b) := by
    have htd_eq : EqOn (fun t ↦ totalDeriv X.timeCoeff t (q t) (p t) (deriv q t) (deriv p t))
        (fun t ↦ fderiv ℝ (uncurryPhaseFun X.timeCoeff) (γ t) (1, deriv q t, deriv p t))
        (uIcc a b) := fun t ht ↦ totalDeriv_eq_fderiv
      ((hξ.differentiableOn one_ne_zero (γ t) (hmem t ht)).differentiableAt
        (hΩ.mem_nhds (hmem t ht)))
    refine ContinuousOn.congr ?_ htd_eq
    exact ((hξ.continuousOn_fderiv_of_isOpen hΩ le_rfl).comp hγ_cont.continuousOn
      fun t ht ↦ hmem t ht).clm_apply (continuousOn_const.prodMk
      ((hq.continuous_deriv le_rfl).continuousOn.prodMk
        ((hp.continuous_deriv le_rfl).continuousOn)))
  have hqd_cont (i : Fin n) : ContinuousOn
      (fun t ↦ totalDeriv (X.stateCoeff i) t (q t) (p t) (deriv q t) (deriv p t)) (uIcc a b) := by
    have hqd_eq : EqOn
        (fun t ↦ totalDeriv (X.stateCoeff i) t (q t) (p t) (deriv q t) (deriv p t))
        (fun t ↦ fderiv ℝ (uncurryPhaseFun (X.stateCoeff i)) (γ t) (1, deriv q t, deriv p t))
        (uIcc a b) := fun t ht ↦ totalDeriv_eq_fderiv
      (((hη i).differentiableOn one_ne_zero (γ t) (hmem t ht)).differentiableAt
        (hΩ.mem_nhds (hmem t ht)))
    refine ContinuousOn.congr ?_ hqd_eq
    exact (((hη i).continuousOn_fderiv_of_isOpen hΩ le_rfl).comp hγ_cont.continuousOn
      fun t ht ↦ hmem t ht).clm_apply (continuousOn_const.prodMk
      ((hq.continuous_deriv le_rfl).continuousOn.prodMk
        ((hp.continuous_deriv le_rfl).continuousOn)))
  have hΦ_cont_cb : ContinuousOn Φ (closedBall (0 : ℝ) (r / 2) ×ˢ uIcc a b) := by
    have hγ2 : ContinuousOn (fun z : ℝ × ℝ ↦ γ z.2) (closedBall (0 : ℝ) (r / 2) ×ˢ uIcc a b) :=
      (hγ_cont.comp continuous_snd).continuousOn
    have hsub2 : MapsTo (fun z : ℝ × ℝ ↦ γ z.2) (closedBall (0 : ℝ) (r / 2) ×ˢ uIcc a b) Ω :=
      fun z hz ↦ hmem z.2 hz.2
    refine ContinuousOn.prodMk ?_ (ContinuousOn.prodMk ?_ ?_)
    · exact continuousOn_snd.add (continuousOn_fst.mul (hξ.continuousOn.comp hγ2 hsub2))
    · exact continuousOn_pi.mpr fun i ↦
        (((continuous_apply i).comp hq.continuous).comp continuous_snd).continuousOn.add
          (continuousOn_fst.mul ((hη i).continuousOn.comp hγ2 hsub2))
    · exact continuousOn_pi.mpr fun i ↦
        (((continuous_apply i).comp hp.continuous).comp continuous_snd).continuousOn.add
          (continuousOn_fst.mul ((hζ i).comp hγ2 hsub2))
  have hΦ_maps : MapsTo Φ (closedBall (0 : ℝ) (r / 2) ×ˢ uIcc a b) Ω := fun z hz ↦
    hΦ_mem z ⟨Metric.closedBall_subset_ball (half_lt_self hr_pos) hz.1, hz.2⟩
  have hG'_cont : ContinuousOn G' (closedBall (0 : ℝ) (r / 2) ×ˢ uIcc a b) := by
    have hγ2 : ContinuousOn (fun z : ℝ × ℝ ↦ γ z.2) (closedBall (0 : ℝ) (r / 2) ×ˢ uIcc a b) :=
      (hγ_cont.comp continuous_snd).continuousOn
    have hsub2 : MapsTo (fun z : ℝ × ℝ ↦ γ z.2) (closedBall (0 : ℝ) (r / 2) ×ˢ uIcc a b) Ω :=
      fun z hz ↦ hmem z.2 hz.2
    have hvec2 : ContinuousOn (fun z : ℝ × ℝ ↦ vec z.2)
        (closedBall (0 : ℝ) (r / 2) ×ˢ uIcc a b) :=
      hvec_cont.comp continuousOn_snd fun z hz ↦ hz.2
    have htd2 : ContinuousOn (fun z : ℝ × ℝ ↦
        totalDeriv X.timeCoeff z.2 (q z.2) (p z.2) (deriv q z.2) (deriv p z.2))
        (closedBall (0 : ℝ) (r / 2) ×ˢ uIcc a b) :=
      htd_cont.comp continuousOn_snd fun z hz ↦ hz.2
    have hsum_c : ContinuousOn (fun z : ℝ × ℝ ↦ ∑ i,
        (X.costateCoeff i z.2 (q z.2) (p z.2) * (deriv q z.2 i +
          z.1 * totalDeriv (X.stateCoeff i) z.2 (q z.2) (p z.2) (deriv q z.2) (deriv p z.2)) +
        (p z.2 i + z.1 * X.costateCoeff i z.2 (q z.2) (p z.2)) *
          totalDeriv (X.stateCoeff i) z.2 (q z.2) (p z.2) (deriv q z.2) (deriv p z.2)))
        (closedBall (0 : ℝ) (r / 2) ×ˢ uIcc a b) := by
      refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
      have hqi_d : ContinuousOn (fun z : ℝ × ℝ ↦ deriv q z.2 i)
          (closedBall (0 : ℝ) (r / 2) ×ˢ uIcc a b) :=
        (((continuous_apply i).comp (hq.continuous_deriv le_rfl)).comp continuous_snd).continuousOn
      have hζi : ContinuousOn (fun z : ℝ × ℝ ↦ X.costateCoeff i z.2 (q z.2) (p z.2))
          (closedBall (0 : ℝ) (r / 2) ×ˢ uIcc a b) :=
        (hζ i).comp hγ2 hsub2
      have hqdi : ContinuousOn (fun z : ℝ × ℝ ↦
          totalDeriv (X.stateCoeff i) z.2 (q z.2) (p z.2) (deriv q z.2) (deriv p z.2))
          (closedBall (0 : ℝ) (r / 2) ×ˢ uIcc a b) :=
        (hqd_cont i).comp continuousOn_snd fun z hz ↦ hz.2
      have hpi : ContinuousOn (fun z : ℝ × ℝ ↦ p z.2 i)
          (closedBall (0 : ℝ) (r / 2) ×ˢ uIcc a b) :=
        (((continuous_apply i).comp hp.continuous).comp continuous_snd).continuousOn
      exact (hζi.mul (hqi_d.add (continuousOn_fst.mul hqdi))).add
        ((hpi.add (continuousOn_fst.mul hζi)).mul hqdi)
    have hH_term : ContinuousOn (fun z : ℝ × ℝ ↦
        fderiv ℝ (uncurryPhaseFun H) (Φ z) (vec z.2) *
          (1 + z.1 * totalDeriv X.timeCoeff z.2 (q z.2) (p z.2) (deriv q z.2) (deriv p z.2)) +
        uncurryPhaseFun H (Φ z) *
          totalDeriv X.timeCoeff z.2 (q z.2) (p z.2) (deriv q z.2) (deriv p z.2))
        (closedBall (0 : ℝ) (r / 2) ×ˢ uIcc a b) :=
      ((((hH.continuousOn_fderiv_of_isOpen hΩ le_rfl).comp hΦ_cont_cb hΦ_maps).clm_apply
        hvec2).mul (continuousOn_const.add (continuousOn_fst.mul htd2))).add
        ((hH.continuousOn.comp hΦ_cont_cb hΦ_maps).mul htd2)
    exact hsum_c.sub hH_term
  obtain ⟨C, hC⟩ :=
    ((isCompact_closedBall (0 : ℝ) (r / 2)).prod isCompact_uIcc).exists_bound_of_continuousOn
      hG'_cont
  have hG_cont_ball : ∀ ε ∈ ball (0 : ℝ) (r / 2), ContinuousOn (fun t ↦ G (ε, t)) (uIcc a b) := by
    intro ε hε
    have hε_r : ε ∈ ball (0 : ℝ) r := Metric.ball_subset_ball (half_le_self hr_pos.le) hε
    refine ContinuousOn.congr ?_ (fun t ht ↦ hG_eq ε hε_r t ht)
    have hΦ_slice : ContinuousOn (fun t ↦ Φ (ε, t)) (uIcc a b) :=
      hΦ_cont_cb.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦
        ⟨Metric.ball_subset_closedBall hε, ht⟩
    have hΦ_slice_maps : MapsTo (fun t ↦ Φ (ε, t)) (uIcc a b) Ω :=
      fun t ht ↦ hΦ_mem (ε, t) ⟨hε_r, ht⟩
    have hsum_slice : ContinuousOn (fun t ↦
        ∑ i, (p t i + ε * X.costateCoeff i t (q t) (p t)) *
          (deriv q t i +
            ε * totalDeriv (X.stateCoeff i) t (q t) (p t) (deriv q t) (deriv p t)))
        (uIcc a b) := by
      refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
      have hqi_d : Continuous (fun t ↦ deriv q t i) :=
        (continuous_apply i).comp (hq.continuous_deriv le_rfl)
      have hpi : Continuous (fun t ↦ p t i) := (continuous_apply i).comp hp.continuous
      have hζi : ContinuousOn (fun t ↦ X.costateCoeff i t (q t) (p t)) (uIcc a b) :=
        (hζ i).comp hγ_cont.continuousOn fun t ht ↦ hmem t ht
      exact (hpi.continuousOn.add (continuousOn_const.mul hζi)).mul
        (hqi_d.continuousOn.add (continuousOn_const.mul (hqd_cont i)))
    exact hsum_slice.sub ((hH.continuousOn.comp hΦ_slice hΦ_slice_maps).mul
      (continuousOn_const.add (continuousOn_const.mul htd_cont)))
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := a) (b := b) (F := fun ε t ↦ G (ε, t)) (F' := fun ε t ↦ G' (ε, t))
    (bound := fun _ ↦ C) (Metric.ball_mem_nhds 0 (half_pos hr_pos)) ?_ ?_ ?_ ?_
    intervalIntegrable_const ?_
  · refine hmain.2.congr_deriv ?_
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have hmt : (t, q t, p t) ∈ Ω := hmem t ht
    have hH_t : DifferentiableAt ℝ (uncurryPhaseFun H) (t, q t, p t) :=
      (hH.differentiableOn one_ne_zero (t, q t, p t) hmt).differentiableAt (hΩ.mem_nhds hmt)
    have hΦ0 : Φ (0, t) = (t, q t, p t) := by simp [Φ]
    have hvec_eq : fderiv ℝ (uncurryPhaseFun H) (t, q t, p t) (vec t) = X.apply H t (q t) (p t) :=
      (X.apply_eq_fderiv hH_t).symm
    dsimp only [G']
    rw [hΦ0, hvec_eq, uncurryPhaseFun_apply]
    simp only [zero_mul, add_zero, mul_one, Finset.sum_add_distrib, actionVariation_apply]
    ring
  · filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hr_pos))]
      with ε hε
    exact ((hG_cont_ball ε hε).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · exact (hG_cont_ball 0 (Metric.mem_ball_self (half_pos hr_pos))).intervalIntegrable
  · have h0_cont : ContinuousOn (fun t ↦ G' (0, t)) (uIcc a b) :=
      hG'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht ↦ ⟨Metric.mem_closedBall_self (half_pos hr_pos).le, ht⟩
    exact (h0_cont.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · exact Eventually.of_forall fun t ht ε hε ↦
      hC (ε, t) ⟨Metric.ball_subset_closedBall hε, uIoc_subset_uIcc ht⟩
  · exact Eventually.of_forall fun t ht ε hε ↦ hG_diff t ht ε hε

/-- When off-shell action gauge invariance `actionVariation X H = totalDeriv B` holds along a `C¹`
curve `(q, p)` on `[a, b]`, the `ε`-derivative at `ε = 0` of `deformedAction X H q p a b` equals
`B(b, q(b), p(b)) - B(a, q(a), p(a))`. -/
theorem hasDerivAt_deformedAction_eq_sub_of_gauge {X : PhaseGenerator n} {H B : PhaseFun n}
    {Ω : Set (ℝ × (Fin n → ℝ) × (Fin n → ℝ))} (hΩ : IsOpen Ω)
    (hH : ContDiffOn ℝ 1 (uncurryPhaseFun H) Ω)
    (hξ : ContDiffOn ℝ 1 (uncurryPhaseFun X.timeCoeff) Ω)
    (hη : ∀ i, ContDiffOn ℝ 1 (uncurryPhaseFun (X.stateCoeff i)) Ω)
    (hζ : ∀ i, ContinuousOn (uncurryPhaseFun (X.costateCoeff i)) Ω)
    (hB : ContDiffOn ℝ 1 (uncurryPhaseFun B) Ω)
    {q p : ℝ → Fin n → ℝ} (hq : ContDiff ℝ 1 q) (hp : ContDiff ℝ 1 p) {a b : ℝ}
    (hmem : ∀ t ∈ uIcc a b, (t, q t, p t) ∈ Ω)
    (hgauge : ∀ t ∈ uIcc a b,
      actionVariation X H t (q t) (p t) (deriv q t) (deriv p t) =
        totalDeriv B t (q t) (p t) (deriv q t) (deriv p t)) :
    HasDerivAt (deformedAction X H q p a b) (B b (q b) (p b) - B a (q a) (p a)) 0 := by
  have hmain := hasDerivAt_deformedAction_zero hΩ hH hξ hη hζ hq hp hmem
  have hB_deriv : ∀ t ∈ uIcc a b, HasDerivAt (fun s ↦ B s (q s) (p s))
      (totalDeriv B t (q t) (p t) (deriv q t) (deriv p t)) t := fun t ht ↦
    hasDerivAt_comp_phaseCurve
      ((hB.differentiableOn one_ne_zero (t, q t, p t) (hmem t ht)).differentiableAt
        (hΩ.mem_nhds (hmem t ht)))
      (hq.differentiable one_ne_zero t).hasDerivAt (hp.differentiable one_ne_zero t).hasDerivAt
  have hB_cont : ContinuousOn (fun t ↦ totalDeriv B t (q t) (p t) (deriv q t) (deriv p t))
      (uIcc a b) := by
    have heq : EqOn (fun t ↦ totalDeriv B t (q t) (p t) (deriv q t) (deriv p t))
        (fun t ↦ fderiv ℝ (uncurryPhaseFun B) (t, q t, p t) (1, deriv q t, deriv p t))
        (uIcc a b) := fun t ht ↦ totalDeriv_eq_fderiv
      ((hB.differentiableOn one_ne_zero (t, q t, p t) (hmem t ht)).differentiableAt
        (hΩ.mem_nhds (hmem t ht)))
    refine ContinuousOn.congr ?_ heq
    have hγ : Continuous (fun t ↦ (t, q t, p t)) :=
      continuous_id.prodMk (hq.continuous.prodMk hp.continuous)
    exact ((hB.continuousOn_fderiv_of_isOpen hΩ le_rfl).comp hγ.continuousOn
      fun t ht ↦ hmem t ht).clm_apply (continuousOn_const.prodMk
      ((hq.continuous_deriv le_rfl).continuousOn.prodMk
        ((hp.continuous_deriv le_rfl).continuousOn)))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hB_deriv hB_cont.intervalIntegrable
  have hcongr_int : ∫ t in a..b, actionVariation X H t (q t) (p t) (deriv q t) (deriv p t) =
      ∫ t in a..b, totalDeriv B t (q t) (p t) (deriv q t) (deriv p t) :=
    intervalIntegral.integral_congr hgauge
  rw [hcongr_int, hFTC] at hmain
  exact hmain

/-- Literal left-hand side of printed Eq. `(9)`:
`∑_i ζ_i (∂H/∂p_i) + ∑_i p_i D(η^i) - X(H) - H D(ξ) - D(B)`. -/
noncomputable def printedActionSymmetryLHS (X : PhaseGenerator n) (H B : PhaseFun n) (t : ℝ)
    (q p qdot pdot : Fin n → ℝ) : ℝ :=
  (∑ i, X.costateCoeff i t q p * partialP H i t q p) +
    (∑ i, p i * totalDeriv (X.stateCoeff i) t q p qdot pdot) -
    X.apply H t q p - H t q p * totalDeriv X.timeCoeff t q p qdot pdot -
    totalDeriv B t q p qdot pdot

theorem printedActionSymmetryLHS_def (X : PhaseGenerator n) (H B : PhaseFun n) (t : ℝ)
    (q p qdot pdot : Fin n → ℝ) :
    printedActionSymmetryLHS X H B t q p qdot pdot =
      (∑ i, X.costateCoeff i t q p * partialP H i t q p) +
        (∑ i, p i * totalDeriv (X.stateCoeff i) t q p qdot pdot) -
        X.apply H t q p - H t q p * totalDeriv X.timeCoeff t q p qdot pdot -
        totalDeriv B t q p qdot pdot := rfl

/-- Along any jet satisfying `q̇^i = ∂H/∂p_i`, the printed Eq. `(9)` expression agrees with
`actionVariation - totalDeriv B`. -/
theorem printedActionSymmetryLHS_eq_sub_of_qdot_eq {X : PhaseGenerator n} {H B : PhaseFun n}
    {t : ℝ} {q p qdot pdot : Fin n → ℝ} (hq : ∀ i, qdot i = partialP H i t q p) :
    printedActionSymmetryLHS X H B t q p qdot pdot =
      actionVariation X H t q p qdot pdot - totalDeriv B t q p qdot pdot := by
  simp only [printedActionSymmetryLHS_def, actionVariation_apply]
  have hsum : (∑ i, X.costateCoeff i t q p * partialP H i t q p) =
      ∑ i, X.costateCoeff i t q p * qdot i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hq i]
  rw [hsum]

/-- Off-shell counterexample (direction 1) to printed Eq. `(9)`: for the 1D harmonic oscillator
`H(t, q, p) = (q₀^2 + p₀^2) / 2`, generator `X = p₀ ∂_{q₀} - q₀ ∂_{p₀}`, and gauge
`B(t, q, p) = (p₀^2 - q₀^2) / 2`, off-shell action gauge invariance holds identically for every jet
`(t, q, p, qdot, pdot)`, yet `printedActionSymmetryLHS` is nonzero at
`(1, ![2], ![0], ![2], ![0])`. -/
theorem counterexample_gauge_not_printedEq9 :
    let H : PhaseFun 1 := fun _ q p ↦ (q 0 ^ 2 + p 0 ^ 2) / 2
    let X : PhaseGenerator 1 := ⟨0, fun _ _ _ p ↦ p 0, fun _ _ q _ ↦ -q 0⟩
    let B : PhaseFun 1 := fun _ q p ↦ (p 0 ^ 2 - q 0 ^ 2) / 2
    (∀ t q p qdot pdot, actionVariation X H t q p qdot pdot = totalDeriv B t q p qdot pdot) ∧
      printedActionSymmetryLHS X H B 1 ![2] ![0] ![2] ![0] ≠ 0 := by
  intro H X B
  have hH_T (t : ℝ) (q p : Fin 1 → ℝ) : partialT H t q p = 0 := by simp [H, partialT_apply]
  have hH_Q (t : ℝ) (q p : Fin 1 → ℝ) : partialQ H 0 t q p = q 0 := by
    have hd : HasDerivAt (fun x ↦ (x ^ 2 + p 0 ^ 2) / 2) (q 0) (q 0) := by
      simpa using ((hasDerivAt_pow 2 (q 0)).add_const (p 0 ^ 2)).div_const 2
    have hfun : (fun x ↦ H t (Function.update q 0 x) p) = fun x ↦ (x ^ 2 + p 0 ^ 2) / 2 := by
      ext x; simp [H]
    rw [partialQ_apply, hfun]; exact hd.deriv
  have hH_P (t : ℝ) (q p : Fin 1 → ℝ) : partialP H 0 t q p = p 0 := by
    have hd : HasDerivAt (fun x ↦ (q 0 ^ 2 + x ^ 2) / 2) (p 0) (p 0) := by
      simpa using ((hasDerivAt_pow 2 (p 0)).const_add (q 0 ^ 2)).div_const 2
    have hfun : (fun x ↦ H t q (Function.update p 0 x)) = fun x ↦ (q 0 ^ 2 + x ^ 2) / 2 := by
      ext x; simp [H]
    rw [partialP_apply, hfun]; exact hd.deriv
  have hB_T (t : ℝ) (q p : Fin 1 → ℝ) : partialT B t q p = 0 := by simp [B]
  have hB_Q (t : ℝ) (q p : Fin 1 → ℝ) : partialQ B 0 t q p = -q 0 := by
    have hd : HasDerivAt (fun x ↦ (p 0 ^ 2 - x ^ 2) / 2) (-q 0) (q 0) := by
      have h0 := ((hasDerivAt_pow 2 (q 0)).const_sub (p 0 ^ 2)).div_const 2
      refine h0.congr_deriv ?_
      ring
    have hfun : (fun x ↦ B t (Function.update q 0 x) p) = fun x ↦ (p 0 ^ 2 - x ^ 2) / 2 := by
      ext x; simp [B]
    rw [partialQ_apply, hfun]; exact hd.deriv
  have hB_P (t : ℝ) (q p : Fin 1 → ℝ) : partialP B 0 t q p = p 0 := by
    have hd : HasDerivAt (fun x ↦ (x ^ 2 - q 0 ^ 2) / 2) (p 0) (p 0) := by
      simpa using ((hasDerivAt_pow 2 (p 0)).sub_const (q 0 ^ 2)).div_const 2
    have hfun : (fun x ↦ B t q (Function.update p 0 x)) = fun x ↦ (x ^ 2 - q 0 ^ 2) / 2 := by
      ext x; simp [B]
    rw [partialP_apply, hfun]; exact hd.deriv
  have hη_T (t : ℝ) (q p : Fin 1 → ℝ) : partialT (X.stateCoeff 0) t q p = 0 := by simp [X]
  have hη_Q (t : ℝ) (q p : Fin 1 → ℝ) : partialQ (X.stateCoeff 0) 0 t q p = 0 := by simp [X]
  have hη_P (t : ℝ) (q p : Fin 1 → ℝ) : partialP (X.stateCoeff 0) 0 t q p = 1 := by
    have hfun : (fun x ↦ X.stateCoeff 0 t q (Function.update p 0 x)) = fun x ↦ x := by
      ext x; simp [X]
    rw [partialP_apply, hfun]; simp
  refine ⟨fun t q p qdot pdot ↦ ?_, ?_⟩
  · have hXH : X.apply H t q p = 0 := by
      simp only [PhaseGenerator.apply_eval, Fin.sum_univ_one, hH_T, hH_Q, hH_P]
      simp [X]; ring
    simp only [actionVariation_apply, totalDeriv_apply, Fin.sum_univ_one, hXH, hB_T, hB_Q, hB_P,
      hη_T, hη_Q, hη_P]
    simp [X]; ring
  · have hXH : X.apply H 1 ![2] ![0] = 0 := by
      simp only [PhaseGenerator.apply_eval, Fin.sum_univ_one, hH_T, hH_Q, hH_P]
      simp [X]
    simp only [printedActionSymmetryLHS_def, totalDeriv_apply, Fin.sum_univ_one, hH_P, hXH,
      hB_T, hB_Q, hB_P, hη_T, hη_Q, hη_P]
    simp [X]

/-- Off-shell counterexample (direction 2) to printed Eq. `(9)`: for `H(t, q, p) = p₀`,
generator `X = ∂_{p₀}`, and `B = 0`, printed Eq. `(9)` holds identically for every jet
`(t, q, p, qdot, pdot)`, yet off-shell action gauge invariance fails at
`(0, ![0], ![0], ![0], ![0])`. -/
theorem counterexample_printedEq9_not_gauge :
    let H : PhaseFun 1 := fun _ _ p ↦ p 0
    let X : PhaseGenerator 1 := ⟨0, 0, fun _ _ _ _ ↦ 1⟩
    let B : PhaseFun 1 := 0
    (∀ t q p qdot pdot, printedActionSymmetryLHS X H B t q p qdot pdot = 0) ∧
      actionVariation X H 0 ![0] ![0] ![0] ![0] ≠ totalDeriv B 0 ![0] ![0] ![0] ![0] := by
  intro H X B
  have hH_P (t : ℝ) (q p : Fin 1 → ℝ) : partialP H 0 t q p = 1 := by
    have hfun : (fun x ↦ H t q (Function.update p 0 x)) = fun x ↦ x := by ext x; simp [H]
    rw [partialP_apply, hfun]; simp
  refine ⟨fun t q p qdot pdot ↦ ?_, ?_⟩
  · have hXH : X.apply H t q p = 1 := by
      simp only [PhaseGenerator.apply_eval, Fin.sum_univ_one, hH_P]
      simp [X, H]
    simp only [printedActionSymmetryLHS_def, totalDeriv_apply, Fin.sum_univ_one, hH_P, hXH]
    simp [X, B]
  · have hXH : X.apply H 0 ![0] ![0] = 1 := by
      simp only [PhaseGenerator.apply_eval, Fin.sum_univ_one, hH_P]
      simp [X, H]
    simp only [actionVariation_apply, totalDeriv_apply, Fin.sum_univ_one, hXH]
    simp [X, B]

end ActionSymmetries

end Papers.arxiv_1306_2740
