module

public import Papers.arxiv_1311_6900.HyperbolicSystem

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuous 1D Lagrangian Variations and Discontinuous Galerkin Semidiscretizations

Formalization of the 1D continuous Lagrangian variation, parameter variation (Eq. (11a)),
weak/strong dG equivalence (Eqs. (13)–(14)), and trapezoidal quadrature failure (Section 2.4.1)
from Sections 2.3–2.5 (lines 597–907) of L. C. Wilcox, G. Stadler, T. Bui-Thanh, and O. Ghattas,
*Discretely exact derivatives for hyperbolic PDE-constrained optimization problems discretized by
the discontinuous Galerkin method* (`arXiv:1311.6900v1`,
`dggradient_clean.tex`; public domain dedication
`https://creativecommons.org/licenses/publicdomain/`) under standard Lean axioms. The general
multidimensional (`d ≥ 2`) bounded `C^{k,γ}` domain counterparts are formalized in
`Papers.arxiv_1311_6900.HyperbolicDomain`, and box-domain (`d = m + 1`) counterparts are in
`Papers.arxiv_1311_6900.HyperbolicMultiDim`.

## Main declarations

- **§2.3 (1D)**: `continuousLagrangian1D`, `continuousLagrangianVariation1D`,
  `continuousLagrangianParamDeriv1D`, `hasDerivAt_continuousLagrangian1D_param`,
  `continuous_lagrangian_variation_eq`, `continuous_lagrangian_variation_eq_of_outflowPos`,
  `continuous_lagrangian_variation_eq_zero_of_adjoint`.
- **§2.4–2.5 (1D & quadrature)**: `dgWeakForm1D`, `dgStrongForm1D`,
  `dgWeakForm1D_eq_dgStrongForm1D`, `trapezoidalQuad`, `trapezoidalQuad_exact_affine`,
  `trapezoidalQuad_ibp_fails`, `dgWeakForm1DTrapezoidal`, `dgStrongForm1DTrapezoidal`,
  `dgWeakForm1DTrapezoidal_ne_dgStrongForm1DTrapezoidal`.
- **Witnesses**: `witness_normalFluxMatrix_twoD`, `witness_outflowPos_adjointBoundary`,
  `witness_hasFDerivAt_reducedCost`, `witness_continuous_lagrangian_variation_zero`,
  `witness_dgWeakForm1D_eq_dgStrongForm1D`.
-/

public section

namespace Papers.arxiv_1311_6900.Hyperbolic

open scoped Matrix

section ContinuousLagrangian1D

/-- 1D continuous Lagrangian functional (Eq. (8)). -/
@[expose] noncomputable def continuousLagrangian1D {n m_l m_r : ℕ} (x_l x_r T : ℝ)
    (jOmega : (Fin n → ℝ) → ℝ) (jGammaL : (Fin m_l → ℝ) → ℝ) (jGammaR : (Fin m_r → ℝ) → ℝ)
    (jT : (Fin n → ℝ) → ℝ) (C_l : Matrix (Fin m_l) (Fin n) ℝ)
    (C_r : Matrix (Fin m_r) (Fin n) ℝ) (W : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (q qt AqX f p : ℝ → ℝ → Fin n → ℝ) : ℝ :=
  costFunctional1D x_l x_r T jOmega jGammaL jGammaR jT C_l C_r q +
    ∫ t in (0 : ℝ)..T, ∫ x in x_l..x_r,
      dotProduct (qt x t + AqX x t - f x t) ((W x).mulVec (p x t))
theorem continuousLagrangian1D_def {n m_l m_r : ℕ} (x_l x_r T : ℝ)
    (jOmega : (Fin n → ℝ) → ℝ) (jGammaL : (Fin m_l → ℝ) → ℝ) (jGammaR : (Fin m_r → ℝ) → ℝ)
    (jT : (Fin n → ℝ) → ℝ) (C_l : Matrix (Fin m_l) (Fin n) ℝ)
    (C_r : Matrix (Fin m_r) (Fin n) ℝ) (W : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (q qt AqX f p : ℝ → ℝ → Fin n → ℝ) :
    continuousLagrangian1D x_l x_r T jOmega jGammaL jGammaR jT C_l C_r W q qt AqX f p =
      costFunctional1D x_l x_r T jOmega jGammaL jGammaR jT C_l C_r q +
        ∫ t in (0 : ℝ)..T, ∫ x in x_l..x_r,
          dotProduct (qt x t + AqX x t - f x t) ((W x).mulVec (p x t)) := rfl

/-- First variation `L_q(c, q, p)(qTilde)` of the 1D continuous Lagrangian with respect to state
`q` in direction `qTilde`. -/
@[expose] noncomputable def continuousLagrangianVariation1D {n m_l m_r : ℕ} (x_l x_r T : ℝ)
    (jPrimeOmega : (Fin n → ℝ) → Fin n → ℝ) (jPrimeGammaL : (Fin m_l → ℝ) → Fin m_l → ℝ)
    (jPrimeGammaR : (Fin m_r → ℝ) → Fin m_r → ℝ) (jPrimeT : (Fin n → ℝ) → Fin n → ℝ)
    (C_l : Matrix (Fin m_l) (Fin n) ℝ) (C_r : Matrix (Fin m_r) (Fin n) ℝ)
    (W : ℝ → Matrix (Fin n) (Fin n) ℝ) (q qTilde qTildeT AqTildeX p : ℝ → ℝ → Fin n → ℝ) : ℝ :=
  costFunctional1DLinearization x_l x_r T jPrimeOmega jPrimeGammaL jPrimeGammaR jPrimeT
      C_l C_r q qTilde +
    ∫ t in (0 : ℝ)..T, ∫ x in x_l..x_r,
      dotProduct (qTildeT x t + AqTildeX x t) ((W x).mulVec (p x t))
theorem continuousLagrangianVariation1D_def {n m_l m_r : ℕ} (x_l x_r T : ℝ)
    (jPrimeOmega : (Fin n → ℝ) → Fin n → ℝ) (jPrimeGammaL : (Fin m_l → ℝ) → Fin m_l → ℝ)
    (jPrimeGammaR : (Fin m_r → ℝ) → Fin m_r → ℝ) (jPrimeT : (Fin n → ℝ) → Fin n → ℝ)
    (C_l : Matrix (Fin m_l) (Fin n) ℝ) (C_r : Matrix (Fin m_r) (Fin n) ℝ)
    (W : ℝ → Matrix (Fin n) (Fin n) ℝ) (q qTilde qTildeT AqTildeX p : ℝ → ℝ → Fin n → ℝ) :
    continuousLagrangianVariation1D x_l x_r T jPrimeOmega jPrimeGammaL jPrimeGammaR jPrimeT
        C_l C_r W q qTilde qTildeT AqTildeX p =
      costFunctional1DLinearization x_l x_r T jPrimeOmega jPrimeGammaL jPrimeGammaR jPrimeT
          C_l C_r q qTilde +
        ∫ t in (0 : ℝ)..T, ∫ x in x_l..x_r,
          dotProduct (qTildeT x t + AqTildeX x t) ((W x).mulVec (p x t)) := rfl

/-- Parameter variation `L_c(c, q, p)(cTilde)` of the 1D continuous Lagrangian (Eq. (11a)). -/
@[expose] noncomputable def continuousLagrangianParamDeriv1D {n : ℕ} (x_l x_r T : ℝ)
    (W : ℝ → Matrix (Fin n) (Fin n) ℝ) (AcqX p : ℝ → ℝ → Fin n → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, ∫ x in x_l..x_r, dotProduct (AcqX x t) ((W x).mulVec (p x t))
theorem continuousLagrangianParamDeriv1D_def {n : ℕ} (x_l x_r T : ℝ)
    (W : ℝ → Matrix (Fin n) (Fin n) ℝ) (AcqX p : ℝ → ℝ → Fin n → ℝ) :
    continuousLagrangianParamDeriv1D x_l x_r T W AcqX p =
      ∫ t in (0 : ℝ)..T, ∫ x in x_l..x_r, dotProduct (AcqX x t) ((W x).mulVec (p x t)) := rfl

/-- Concrete 1D parameter-variation theorem (Eq. (11a)): differentiating `continuousLagrangian1D`
along a parameter perturbation `s ↦ AqX + s • AcqX` of the spatial flux divergence yields
`continuousLagrangianParamDeriv1D`. -/
theorem hasDerivAt_continuousLagrangian1D_param {n m_l m_r : ℕ} {x_l x_r T : ℝ}
    {jOmega : (Fin n → ℝ) → ℝ} {jGammaL : (Fin m_l → ℝ) → ℝ} {jGammaR : (Fin m_r → ℝ) → ℝ}
    {jT : (Fin n → ℝ) → ℝ} {C_l : Matrix (Fin m_l) (Fin n) ℝ}
    {C_r : Matrix (Fin m_r) (Fin n) ℝ} {W : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {q qt AqX AcqX f p : ℝ → ℝ → Fin n → ℝ}
    (hRes_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, IntervalIntegrable
      (fun x ↦ dotProduct (qt x t + AqX x t - f x t) ((W x).mulVec (p x t)))
      MeasureTheory.volume x_l x_r)
    (hAc_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, IntervalIntegrable
      (fun x ↦ dotProduct (AcqX x t) ((W x).mulVec (p x t))) MeasureTheory.volume x_l x_r)
    (hRes_outer : IntervalIntegrable (fun t ↦ ∫ x in x_l..x_r,
      dotProduct (qt x t + AqX x t - f x t) ((W x).mulVec (p x t))) MeasureTheory.volume 0 T)
    (hAc_outer : IntervalIntegrable (fun t ↦ ∫ x in x_l..x_r,
      dotProduct (AcqX x t) ((W x).mulVec (p x t))) MeasureTheory.volume 0 T) :
    HasDerivAt
      (fun s : ℝ ↦ continuousLagrangian1D x_l x_r T jOmega jGammaL jGammaR jT C_l C_r W
        q qt (fun x t ↦ AqX x t + s • AcqX x t) f p)
      (continuousLagrangianParamDeriv1D x_l x_r T W AcqX p) 0 := by
  have hAff : (fun s : ℝ ↦ continuousLagrangian1D x_l x_r T jOmega jGammaL jGammaR jT C_l C_r W
        q qt (fun x t ↦ AqX x t + s • AcqX x t) f p) =
      fun s : ℝ ↦ continuousLagrangian1D x_l x_r T jOmega jGammaL jGammaR jT C_l C_r W
        q qt AqX f p + s * continuousLagrangianParamDeriv1D x_l x_r T W AcqX p := by
    ext s
    simp only [continuousLagrangian1D_def, continuousLagrangianParamDeriv1D_def]
    have hInner : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        (∫ x in x_l..x_r, dotProduct (qt x t + (AqX x t + s • AcqX x t) - f x t)
          ((W x).mulVec (p x t))) =
        (∫ x in x_l..x_r, dotProduct (qt x t + AqX x t - f x t) ((W x).mulVec (p x t))) +
          s * (∫ x in x_l..x_r, dotProduct (AcqX x t) ((W x).mulVec (p x t))) := fun t ht ↦ by
      have hPt : ∀ x, dotProduct (qt x t + (AqX x t + s • AcqX x t) - f x t)
          ((W x).mulVec (p x t)) =
          dotProduct (qt x t + AqX x t - f x t) ((W x).mulVec (p x t)) +
            s * dotProduct (AcqX x t) ((W x).mulVec (p x t)) := fun x ↦ by
        have hVec : qt x t + (AqX x t + s • AcqX x t) - f x t =
            (qt x t + AqX x t - f x t) + s • AcqX x t := by abel
        rw [hVec, add_dotProduct, smul_dotProduct, smul_eq_mul]
      simp_rw [hPt]
      rw [intervalIntegral.integral_add (hRes_intx t ht) ((hAc_intx t ht).const_mul s),
        intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_congr hInner,
      intervalIntegral.integral_add hRes_outer (hAc_outer.const_mul s),
      intervalIntegral.integral_const_mul]; ring
  rw [hAff]
  simpa using (hasDerivAt_const (0 : ℝ)
      (continuousLagrangian1D x_l x_r T jOmega jGammaL jGammaR jT C_l C_r W q qt AqX f p)).fun_add
    ((hasDerivAt_id (0 : ℝ)).mul_const (continuousLagrangianParamDeriv1D x_l x_r T W AcqX p))

private lemma intervalIntegrable_integral_right_of_integrableOn {a b c d : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : MeasureTheory.IntegrableOn F.uncurry (Set.uIoc a b ×ˢ Set.uIoc c d)) :
    IntervalIntegrable (fun x ↦ ∫ t in a..b, F t x) MeasureTheory.volume c d := by
  rw [intervalIntegrable_iff, MeasureTheory.IntegrableOn]
  simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  rw [MeasureTheory.IntegrableOn, MeasureTheory.Measure.volume_eq_prod ℝ ℝ,
    ← MeasureTheory.Measure.prod_restrict] at hF
  exact hF.integral_prod_right.const_mul _

private lemma intervalIntegrable_integral_left_of_integrableOn {a b c d : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : MeasureTheory.IntegrableOn F.uncurry (Set.uIoc a b ×ˢ Set.uIoc c d)) :
    IntervalIntegrable (fun t ↦ ∫ x in c..d, F t x) MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff, MeasureTheory.IntegrableOn]
  simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  rw [MeasureTheory.IntegrableOn, MeasureTheory.Measure.volume_eq_prod ℝ ℝ,
    ← MeasureTheory.Measure.prod_restrict] at hF
  exact hF.integral_prod_left.const_mul _

private lemma intervalIntegral_eq_zero_of_eqOn {a b : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.uIcc a b, f x = 0) : ∫ x in a..b, f x = 0 := by
  have h : ∫ x in a..b, f x = ∫ _ in a..b, (0 : ℝ) := intervalIntegral.integral_congr hf
  rw [h, intervalIntegral.integral_zero]

section ContinuousLagrangianVariation

variable {n m_l m_r : ℕ} {x_l x_r T : ℝ}
  {jPrimeOmega : (Fin n → ℝ) → Fin n → ℝ} {jPrimeGammaL : (Fin m_l → ℝ) → Fin m_l → ℝ}
  {jPrimeGammaR : (Fin m_r → ℝ) → Fin m_r → ℝ} {jPrimeT : (Fin n → ℝ) → Fin n → ℝ}
  {A W : ℝ → Matrix (Fin n) (Fin n) ℝ}
  {q qTilde qTildeT AqTildeX p p_t Wp_x : ℝ → ℝ → Fin n → ℝ}
  (hW : ∀ x ∈ Set.uIcc x_l x_r, (W x).IsSymm)
  (hq0 : ∀ x ∈ Set.uIcc x_l x_r, qTilde x 0 = 0)
  (hqTildeT : ∀ x ∈ Set.uIcc x_l x_r, ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i : Fin n,
    HasDerivAt (fun s ↦ qTilde x s i) (qTildeT x t i) t)
  (hpt : ∀ x ∈ Set.uIcc x_l x_r, ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i : Fin n,
    HasDerivAt (fun s ↦ p x s i) (p_t x t i) t)
  (hAqTildeX : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ x ∈ Set.uIcc x_l x_r, ∀ i : Fin n,
    HasDerivAt (fun y ↦ ((A y).mulVec (qTilde y t)) i) (AqTildeX x t i) x)
  (hWpx : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ x ∈ Set.uIcc x_l x_r, ∀ i : Fin n,
    HasDerivAt (fun y ↦ ((W y).mulVec (p y t)) i) (Wp_x x t i) x)
  (hqTildeT_intt : ∀ x ∈ Set.uIcc x_l x_r, ∀ i : Fin n,
    IntervalIntegrable (fun t ↦ qTildeT x t i) MeasureTheory.volume 0 T)
  (hpt_intt : ∀ x ∈ Set.uIcc x_l x_r, ∀ i : Fin n,
    IntervalIntegrable (fun t ↦ p_t x t i) MeasureTheory.volume 0 T)
  (hAqTildeX_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i : Fin n,
    IntervalIntegrable (fun x ↦ AqTildeX x t i) MeasureTheory.volume x_l x_r)
  (hWpx_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i : Fin n,
    IntervalIntegrable (fun x ↦ Wp_x x t i) MeasureTheory.volume x_l x_r)
  (hQt_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, IntervalIntegrable
    (fun x ↦ dotProduct (qTildeT x t) ((W x).mulVec (p x t))) MeasureTheory.volume x_l x_r)
  (hAx_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, IntervalIntegrable
    (fun x ↦ dotProduct (AqTildeX x t) ((W x).mulVec (p x t))) MeasureTheory.volume x_l x_r)
  (hAx_outer : IntervalIntegrable (fun t ↦ ∫ x in x_l..x_r,
    dotProduct (AqTildeX x t) ((W x).mulVec (p x t))) MeasureTheory.volume 0 T)
  (hQt_fubini : MeasureTheory.IntegrableOn (Function.uncurry fun t x ↦
    dotProduct (qTildeT x t) ((W x).mulVec (p x t))) (Set.uIoc (0 : ℝ) T ×ˢ Set.uIoc x_l x_r))
  (hPt_fubini : MeasureTheory.IntegrableOn (Function.uncurry fun t x ↦
    dotProduct (p_t x t) ((W x).mulVec (qTilde x t))) (Set.uIoc (0 : ℝ) T ×ˢ Set.uIoc x_l x_r))
  (hJOmega_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, IntervalIntegrable
    (fun x ↦ dotProduct (jPrimeOmega (q x t)) (qTilde x t)) MeasureTheory.volume x_l x_r)
  (hPt_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, IntervalIntegrable
    (fun x ↦ dotProduct (qTilde x t) ((W x).mulVec (p_t x t))) MeasureTheory.volume x_l x_r)
  (hAxAdj_intx : ∀ t ∈ Set.uIcc (0 : ℝ) T, IntervalIntegrable
    (fun x ↦ dotProduct (qTilde x t) ((A x)ᵀ.mulVec (Wp_x x t))) MeasureTheory.volume x_l x_r)
  (hJOmega_outer : IntervalIntegrable (fun t ↦ ∫ x in x_l..x_r,
    dotProduct (jPrimeOmega (q x t)) (qTilde x t)) MeasureTheory.volume 0 T)
  (hAxAdj_outer : IntervalIntegrable (fun t ↦ ∫ x in x_l..x_r,
    dotProduct (qTilde x t) ((A x)ᵀ.mulVec (Wp_x x t))) MeasureTheory.volume 0 T)
  (hJT_intx : IntervalIntegrable
    (fun x ↦ dotProduct (jPrimeT (q x T)) (qTilde x T)) MeasureTheory.volume x_l x_r)
  (hWT_intx : IntervalIntegrable
    (fun x ↦ dotProduct (qTilde x T) ((W x).mulVec (p x T))) MeasureTheory.volume x_l x_r)
  (hFluxL_int : IntervalIntegrable
    (fun t ↦ dotProduct ((-A x_l).mulVec (qTilde x_l t)) ((W x_l).mulVec (p x_l t)))
    MeasureTheory.volume 0 T)
  (hFluxR_int : IntervalIntegrable (fun t ↦
    dotProduct ((A x_r).mulVec (qTilde x_r t)) ((W x_r).mulVec (p x_r t))) MeasureTheory.volume 0 T)

include hW hq0 hqTildeT hpt hAqTildeX hWpx hqTildeT_intt hpt_intt hAqTildeX_intx hWpx_intx
  hQt_intx hAx_intx hAx_outer hQt_fubini hPt_fubini hJOmega_intx hPt_intx hAxAdj_intx
  hJOmega_outer hAxAdj_outer hJT_intx hWT_intx hFluxL_int hFluxR_int

/-- Continuous Lagrangian variation identity (Eq. (8) to Eqs. (10a)–(10c)):
integrating by parts in time and space transforms `continuousLagrangianVariation1D` into the
sum of the interior adjoint residual (`W *ᵥ p_t + Aᵀ *ᵥ Wp_x - j'_Ω(q)`), the final-time
adjoint residual (`W *ᵥ p(·, T) + j'_T(q(·, T))`), and the left/right boundary residuals at
`x_l` (outward normal `-1`, normal flux `-A x_l`) and `x_r` (outward normal `+1`, normal flux
`A x_r`). -/
theorem continuous_lagrangian_variation_eq
    {C_l : Matrix (Fin m_l) (Fin n) ℝ} {C_r : Matrix (Fin m_r) (Fin n) ℝ}
    (hGammaL_int : IntervalIntegrable
      (fun t ↦ dotProduct (jPrimeGammaL (C_l.mulVec (q x_l t))) (C_l.mulVec (qTilde x_l t)))
      MeasureTheory.volume 0 T)
    (hGammaR_int : IntervalIntegrable
      (fun t ↦ dotProduct (jPrimeGammaR (C_r.mulVec (q x_r t))) (C_r.mulVec (qTilde x_r t)))
      MeasureTheory.volume 0 T) :
    continuousLagrangianVariation1D x_l x_r T jPrimeOmega jPrimeGammaL jPrimeGammaR jPrimeT
        C_l C_r W q qTilde qTildeT AqTildeX p =
      (∫ t in (0 : ℝ)..T, ∫ x in x_l..x_r,
        dotProduct (jPrimeOmega (q x t) - ((W x).mulVec (p_t x t) + (A x)ᵀ.mulVec (Wp_x x t)))
          (qTilde x t)) +
      (∫ x in x_l..x_r, dotProduct (jPrimeT (q x T) + (W x).mulVec (p x T)) (qTilde x T)) +
      (∫ t in (0 : ℝ)..T,
        dotProduct (jPrimeGammaL (C_l.mulVec (q x_l t))) (C_l.mulVec (qTilde x_l t)) +
          dotProduct ((-A x_l).mulVec (qTilde x_l t)) ((W x_l).mulVec (p x_l t))) +
      (∫ t in (0 : ℝ)..T,
        dotProduct (jPrimeGammaR (C_r.mulVec (q x_r t))) (C_r.mulVec (qTilde x_r t)) +
          dotProduct ((A x_r).mulVec (qTilde x_r t)) ((W x_r).mulVec (p x_r t))) := by
  have hQt_outer : IntervalIntegrable (fun t ↦ ∫ x in x_l..x_r,
      dotProduct (qTildeT x t) ((W x).mulVec (p x t))) MeasureTheory.volume 0 T :=
    intervalIntegrable_integral_left_of_integrableOn hQt_fubini
  have hPt_outer : IntervalIntegrable (fun t ↦ ∫ x in x_l..x_r,
      dotProduct (qTilde x t) ((W x).mulVec (p_t x t))) MeasureTheory.volume 0 T := by
    have hEq : (fun t ↦ ∫ x in x_l..x_r, dotProduct (p_t x t) ((W x).mulVec (qTilde x t))) =
        (fun t ↦ ∫ x in x_l..x_r, dotProduct (qTilde x t) ((W x).mulVec (p_t x t))) := by
      ext t; exact intervalIntegral.integral_congr fun x hx ↦ (hW x hx).dotProduct_mulVec_comm
    rw [← hEq]; exact intervalIntegrable_integral_left_of_integrableOn hPt_fubini
  have hSplit :
      (∫ t in (0 : ℝ)..T, ∫ x in x_l..x_r,
        dotProduct (qTildeT x t + AqTildeX x t) ((W x).mulVec (p x t))) =
      (∫ t in (0 : ℝ)..T, ∫ x in x_l..x_r, dotProduct (qTildeT x t) ((W x).mulVec (p x t))) +
        (∫ t in (0 : ℝ)..T,
          ∫ x in x_l..x_r, dotProduct (AqTildeX x t) ((W x).mulVec (p x t))) := by
    rw [intervalIntegral.integral_congr (g := fun t ↦
        (∫ x in x_l..x_r, dotProduct (qTildeT x t) ((W x).mulVec (p x t))) +
        (∫ x in x_l..x_r, dotProduct (AqTildeX x t) ((W x).mulVec (p x t)))) (fun t ht ↦ by
      simp_rw [add_dotProduct]
      exact intervalIntegral.integral_add (hQt_intx t ht) (hAx_intx t ht)),
      intervalIntegral.integral_add hQt_outer hAx_outer]
  have hTimeIBP :
      (∫ t in (0 : ℝ)..T, ∫ x in x_l..x_r, dotProduct (qTildeT x t) ((W x).mulVec (p x t))) =
      (∫ x in x_l..x_r, dotProduct (qTilde x T) ((W x).mulVec (p x T))) -
        (∫ t in (0 : ℝ)..T, ∫ x in x_l..x_r,
          dotProduct (qTilde x t) ((W x).mulVec (p_t x t))) := by
    rw [MeasureTheory.intervalIntegral_intervalIntegral_swap
      (F := fun t x ↦ dotProduct (qTildeT x t) ((W x).mulVec (p x t))) hQt_fubini]
    rw [intervalIntegral.integral_congr (g := fun x ↦
        dotProduct (qTilde x T) ((W x).mulVec (p x T)) -
          ∫ t in (0 : ℝ)..T, dotProduct (p_t x t) ((W x).mulVec (qTilde x t))) (fun x hx ↦ by
      have hibp := intervalIntegral_dotProduct_mulVec_ibp (hW x hx) (hqTildeT x hx) (hpt x hx)
        (hqTildeT_intt x hx) (hpt_intt x hx)
      rw [hq0 x hx, zero_dotProduct, sub_zero] at hibp; exact hibp),
      intervalIntegral.integral_sub hWT_intx
        (intervalIntegrable_integral_right_of_integrableOn hPt_fubini)]
    congr 1
    rw [← MeasureTheory.intervalIntegral_intervalIntegral_swap
      (F := fun t x ↦ dotProduct (p_t x t) ((W x).mulVec (qTilde x t))) hPt_fubini]
    exact intervalIntegral.integral_congr fun t _ ↦
      intervalIntegral.integral_congr fun x hx ↦ (hW x hx).dotProduct_mulVec_comm
  have hSpaceIBP :
      (∫ t in (0 : ℝ)..T, ∫ x in x_l..x_r, dotProduct (AqTildeX x t) ((W x).mulVec (p x t))) =
      ((∫ t in (0 : ℝ)..T, dotProduct ((A x_r).mulVec (qTilde x_r t)) ((W x_r).mulVec (p x_r t))) +
        (∫ t in (0 : ℝ)..T,
          dotProduct ((-A x_l).mulVec (qTilde x_l t)) ((W x_l).mulVec (p x_l t)))) -
        (∫ t in (0 : ℝ)..T, ∫ x in x_l..x_r,
          dotProduct (qTilde x t) ((A x)ᵀ.mulVec (Wp_x x t))) := by
    rw [intervalIntegral.integral_congr (g := fun t ↦
        (dotProduct ((A x_r).mulVec (qTilde x_r t)) ((W x_r).mulVec (p x_r t)) +
          dotProduct ((-A x_l).mulVec (qTilde x_l t)) ((W x_l).mulVec (p x_l t))) -
          ∫ x in x_l..x_r, dotProduct (qTilde x t) ((A x)ᵀ.mulVec (Wp_x x t))) (fun t ht ↦ by
      rw [intervalIntegral_flux_div_ibp (hAqTildeX t ht) (hWpx t ht)
        (hAqTildeX_intx t ht) (hWpx_intx t ht),
        sub_eq_add_neg (dotProduct ((A x_r).mulVec (qTilde x_r t)) _),
        ← neg_dotProduct, ← Matrix.neg_mulVec]),
      intervalIntegral.integral_sub (hFluxR_int.add hFluxL_int) hAxAdj_outer,
      intervalIntegral.integral_add hFluxR_int hFluxL_int]
  have hVolCombine :
      (∫ t in (0 : ℝ)..T, ∫ x in x_l..x_r, dotProduct (jPrimeOmega (q x t)) (qTilde x t)) -
        ((∫ t in (0 : ℝ)..T, ∫ x in x_l..x_r,
            dotProduct (qTilde x t) ((W x).mulVec (p_t x t))) +
         (∫ t in (0 : ℝ)..T, ∫ x in x_l..x_r,
           dotProduct (qTilde x t) ((A x)ᵀ.mulVec (Wp_x x t)))) =
      ∫ t in (0 : ℝ)..T, ∫ x in x_l..x_r,
        dotProduct (jPrimeOmega (q x t) - ((W x).mulVec (p_t x t) + (A x)ᵀ.mulVec (Wp_x x t)))
          (qTilde x t) := by
    rw [← intervalIntegral.integral_add hPt_outer hAxAdj_outer,
      ← intervalIntegral.integral_sub hJOmega_outer (hPt_outer.add hAxAdj_outer)]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [← intervalIntegral.integral_add (hPt_intx t ht) (hAxAdj_intx t ht),
      ← intervalIntegral.integral_sub (hJOmega_intx t ht) ((hPt_intx t ht).add (hAxAdj_intx t ht))]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [sub_dotProduct, add_dotProduct, dotProduct_comm ((W x).mulVec (p_t x t)),
      dotProduct_comm ((A x)ᵀ.mulVec (Wp_x x t))]
  have hEndCombine :
      (∫ x in x_l..x_r, dotProduct (jPrimeT (q x T)) (qTilde x T)) +
        (∫ x in x_l..x_r, dotProduct (qTilde x T) ((W x).mulVec (p x T))) =
      ∫ x in x_l..x_r, dotProduct (jPrimeT (q x T) + (W x).mulVec (p x T)) (qTilde x T) := by
    rw [← intervalIntegral.integral_add hJT_intx hWT_intx]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      rw [add_dotProduct, dotProduct_comm ((W x).mulVec (p x T))]
  rw [continuousLagrangianVariation1D_def, costFunctional1DLinearization_def, hSplit,
    hTimeIBP, hSpaceIBP, intervalIntegral.integral_add hGammaL_int hGammaR_int]
  linarith [hVolCombine, hEndCombine,
    (intervalIntegral.integral_add hGammaL_int hFluxL_int).symm,
    (intervalIntegral.integral_add hGammaR_int hFluxR_int).symm]

section OutflowPosBoundary

variable {ιInL ιZeroL ιInR ιZeroR : Type*}
  [Fintype ιInL] [Fintype ιZeroL] [DecidableEq ιInL] [DecidableEq ιZeroL]
  [Fintype ιInR] [Fintype ιZeroR] [DecidableEq ιInR] [DecidableEq ιZeroR]
  {L_l : Matrix (ιInL ⊕ ιZeroL ⊕ Fin m_l) (Fin n) ℝ}
  {Linv_l : Matrix (Fin n) (ιInL ⊕ ιZeroL ⊕ Fin m_l) ℝ} {lamInL : ιInL → ℝ} {lamOutL : Fin m_l → ℝ}
  {L_r : Matrix (ιInR ⊕ ιZeroR ⊕ Fin m_r) (Fin n) ℝ}
  {Linv_r : Matrix (Fin n) (ιInR ⊕ ιZeroR ⊕ Fin m_r) ℝ} {lamInR : ιInR → ℝ} {lamOutR : Fin m_r → ℝ}
  (hDecompL : -A x_l = Linv_l * Matrix.diagonal (charEigenvalues lamInL lamOutL) * L_l)
  (hDecompR : A x_r = Linv_r * Matrix.diagonal (charEigenvalues lamInR lamOutR) * L_r)
  (hBL_zero : ∀ t ∈ Set.uIcc (0 : ℝ) T, (inflowBlock L_l).mulVec (qTilde x_l t) = 0)
  (hBR_zero : ∀ t ∈ Set.uIcc (0 : ℝ) T, (inflowBlock L_r).mulVec (qTilde x_r t) = 0)
  (hGammaL_int : IntervalIntegrable (fun t ↦ dotProduct
    (jPrimeGammaL ((outflowBlock L_l).mulVec (q x_l t))) ((outflowBlock L_l).mulVec (qTilde x_l t)))
    MeasureTheory.volume 0 T)
  (hGammaR_int : IntervalIntegrable (fun t ↦ dotProduct
    (jPrimeGammaR ((outflowBlock L_r).mulVec (q x_r t))) ((outflowBlock L_r).mulVec (qTilde x_r t)))
    MeasureTheory.volume 0 T)

include hDecompL hDecompR hBL_zero hBR_zero hGammaL_int hGammaR_int

/-- Combined 1D continuous Lagrangian variation identity under the repaired outflow-positive
characteristic boundary decompositions at `x_l` (outward normal flux `-A x_l`) and `x_r`
(outward normal flux `A x_r`), assuming homogeneous inflow variations `B_l *ᵥ qTilde(x_l, t) = 0`
and `B_r *ᵥ qTilde(x_r, t) = 0`. -/
theorem continuous_lagrangian_variation_eq_of_outflowPos :
    continuousLagrangianVariation1D x_l x_r T jPrimeOmega jPrimeGammaL jPrimeGammaR jPrimeT
        (outflowBlock L_l) (outflowBlock L_r) W q qTilde qTildeT AqTildeX p =
      (∫ t in (0 : ℝ)..T, ∫ x in x_l..x_r,
        dotProduct (jPrimeOmega (q x t) - ((W x).mulVec (p_t x t) + (A x)ᵀ.mulVec (Wp_x x t)))
          (qTilde x t)) +
      (∫ x in x_l..x_r, dotProduct (jPrimeT (q x T) + (W x).mulVec (p x T)) (qTilde x T)) +
      (∫ t in (0 : ℝ)..T, dotProduct (jPrimeGammaL ((outflowBlock L_l).mulVec (q x_l t)) +
          (outflowAdjointBlockOutflowPos Linv_l lamOutL).mulVec ((W x_l).mulVec (p x_l t)))
        ((outflowBlock L_l).mulVec (qTilde x_l t))) +
      (∫ t in (0 : ℝ)..T, dotProduct (jPrimeGammaR ((outflowBlock L_r).mulVec (q x_r t)) +
          (outflowAdjointBlockOutflowPos Linv_r lamOutR).mulVec ((W x_r).mulVec (p x_r t)))
        ((outflowBlock L_r).mulVec (qTilde x_r t))) := by
  rw [continuous_lagrangian_variation_eq hW hq0 hqTildeT hpt hAqTildeX hWpx hqTildeT_intt hpt_intt
    hAqTildeX_intx hWpx_intx hQt_intx hAx_intx hAx_outer hQt_fubini hPt_fubini
    hJOmega_intx hPt_intx hAxAdj_intx hJOmega_outer hAxAdj_outer hJT_intx hWT_intx
    hFluxL_int hFluxR_int hGammaL_int hGammaR_int]
  have hL :
      (∫ t in (0 : ℝ)..T,
        dotProduct (jPrimeGammaL ((outflowBlock L_l).mulVec (q x_l t)))
            ((outflowBlock L_l).mulVec (qTilde x_l t)) +
          dotProduct ((-A x_l).mulVec (qTilde x_l t)) ((W x_l).mulVec (p x_l t))) =
      ∫ t in (0 : ℝ)..T, dotProduct (jPrimeGammaL ((outflowBlock L_l).mulVec (q x_l t)) +
          (outflowAdjointBlockOutflowPos Linv_l lamOutL).mulVec ((W x_l).mulVec (p x_l t)))
        ((outflowBlock L_l).mulVec (qTilde x_l t)) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [boundary_inner_decomp_outflowPos hDecompL, hBL_zero t ht, zero_dotProduct, sub_zero,
        add_dotProduct, dotProduct_comm ((outflowBlock L_l).mulVec (qTilde x_l t))]
  have hR :
      (∫ t in (0 : ℝ)..T,
        dotProduct (jPrimeGammaR ((outflowBlock L_r).mulVec (q x_r t)))
            ((outflowBlock L_r).mulVec (qTilde x_r t)) +
          dotProduct ((A x_r).mulVec (qTilde x_r t)) ((W x_r).mulVec (p x_r t))) =
      ∫ t in (0 : ℝ)..T, dotProduct (jPrimeGammaR ((outflowBlock L_r).mulVec (q x_r t)) +
          (outflowAdjointBlockOutflowPos Linv_r lamOutR).mulVec ((W x_r).mulVec (p x_r t)))
        ((outflowBlock L_r).mulVec (qTilde x_r t)) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [boundary_inner_decomp_outflowPos hDecompR, hBR_zero t ht, zero_dotProduct, sub_zero,
        add_dotProduct, dotProduct_comm ((outflowBlock L_r).mulVec (qTilde x_r t))]
  rw [hL, hR]

/-- Stationarity corollary: if `p` satisfies the continuous adjoint equations (Eqs. (10a)–(10c)),
then the Lagrangian variation `continuousLagrangianVariation1D` vanishes for
every admissible variation `qTilde`. -/
theorem continuous_lagrangian_variation_eq_zero_of_adjoint
    (hAdjPDE : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ x ∈ Set.uIcc x_l x_r,
      (W x).mulVec (p_t x t) + (A x)ᵀ.mulVec (Wp_x x t) = jPrimeOmega (q x t))
    (hAdjBdyL : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      (outflowAdjointBlockOutflowPos Linv_l lamOutL).mulVec ((W x_l).mulVec (p x_l t)) =
        -jPrimeGammaL ((outflowBlock L_l).mulVec (q x_l t)))
    (hAdjBdyR : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      (outflowAdjointBlockOutflowPos Linv_r lamOutR).mulVec ((W x_r).mulVec (p x_r t)) =
        -jPrimeGammaR ((outflowBlock L_r).mulVec (q x_r t)))
    (hAdjEnd : ∀ x ∈ Set.uIcc x_l x_r, (W x).mulVec (p x T) = -jPrimeT (q x T)) :
    continuousLagrangianVariation1D x_l x_r T jPrimeOmega jPrimeGammaL jPrimeGammaR jPrimeT
        (outflowBlock L_l) (outflowBlock L_r) W q qTilde qTildeT AqTildeX p = 0 := by
  rw [continuous_lagrangian_variation_eq_of_outflowPos hW hq0 hqTildeT hpt hAqTildeX hWpx
    hqTildeT_intt hpt_intt hAqTildeX_intx hWpx_intx hQt_intx hAx_intx hAx_outer hQt_fubini
    hPt_fubini hJOmega_intx hPt_intx hAxAdj_intx hJOmega_outer hAxAdj_outer hJT_intx hWT_intx
    hFluxL_int hFluxR_int hDecompL hDecompR hBL_zero hBR_zero hGammaL_int hGammaR_int]
  have h1 : (∫ t in (0 : ℝ)..T, ∫ x in x_l..x_r,
      dotProduct (jPrimeOmega (q x t) - ((W x).mulVec (p_t x t) + (A x)ᵀ.mulVec (Wp_x x t)))
        (qTilde x t)) = 0 :=
    intervalIntegral_eq_zero_of_eqOn fun t ht ↦ intervalIntegral_eq_zero_of_eqOn fun x hx ↦ by
      rw [hAdjPDE t ht x hx, sub_self, zero_dotProduct]
  have h2 : (∫ x in x_l..x_r, dotProduct (jPrimeT (q x T) + (W x).mulVec (p x T)) (qTilde x T)) =
      0 := intervalIntegral_eq_zero_of_eqOn fun x hx ↦ by
    rw [hAdjEnd x hx, add_neg_cancel, zero_dotProduct]
  have h3 : (∫ t in (0 : ℝ)..T, dotProduct (jPrimeGammaL ((outflowBlock L_l).mulVec (q x_l t)) +
      (outflowAdjointBlockOutflowPos Linv_l lamOutL).mulVec ((W x_l).mulVec (p x_l t)))
      ((outflowBlock L_l).mulVec (qTilde x_l t))) = 0 := intervalIntegral_eq_zero_of_eqOn
    fun t ht ↦ by rw [hAdjBdyL t ht, add_neg_cancel, zero_dotProduct]
  have h4 : (∫ t in (0 : ℝ)..T, dotProduct (jPrimeGammaR ((outflowBlock L_r).mulVec (q x_r t)) +
      (outflowAdjointBlockOutflowPos Linv_r lamOutR).mulVec ((W x_r).mulVec (p x_r t)))
      ((outflowBlock L_r).mulVec (qTilde x_r t))) = 0 := intervalIntegral_eq_zero_of_eqOn
    fun t ht ↦ by rw [hAdjBdyR t ht, add_neg_cancel, zero_dotProduct]
  rw [h1, h2, h3, h4]; ring

end OutflowPosBoundary

end ContinuousLagrangianVariation

end ContinuousLagrangian1D

/-! ### Section 2.4–2.5: Discontinuous Galerkin weak/strong equivalence and quadrature -/

section DiscontinuousGalerkin1D

/-- 1D elementwise weak-form dG operator on `[a, b]` with left/right numerical fluxes
`F_dag_l, F_dag_r` (Eq. (13)). -/
@[expose] noncomputable def dgWeakForm1D {n : ℕ} (a b : ℝ) (A W : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (q qt p Wp' : ℝ → Fin n → ℝ) (F_dag_l F_dag_r : Fin n → ℝ) : ℝ :=
  (∫ x in a..b,
    dotProduct (qt x) ((W x).mulVec (p x)) - dotProduct ((A x).mulVec (q x)) (Wp' x)) +
    (dotProduct F_dag_r ((W b).mulVec (p b)) - dotProduct F_dag_l ((W a).mulVec (p a)))
theorem dgWeakForm1D_def {n : ℕ} (a b : ℝ) (A W : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (q qt p Wp' : ℝ → Fin n → ℝ) (F_dag_l F_dag_r : Fin n → ℝ) :
    dgWeakForm1D a b A W q qt p Wp' F_dag_l F_dag_r =
      (∫ x in a..b,
        dotProduct (qt x) ((W x).mulVec (p x)) - dotProduct ((A x).mulVec (q x)) (Wp' x)) +
        (dotProduct F_dag_r ((W b).mulVec (p b)) - dotProduct F_dag_l ((W a).mulVec (p a))) := rfl

/-- 1D elementwise strong-form dG operator on `[a, b]` with left/right numerical fluxes
`F_dag_l, F_dag_r` (Eq. (14)). -/
@[expose] noncomputable def dgStrongForm1D {n : ℕ} (a b : ℝ) (A W : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (q qt Aq' p : ℝ → Fin n → ℝ) (F_dag_l F_dag_r : Fin n → ℝ) : ℝ :=
  (∫ x in a..b,
    dotProduct (qt x) ((W x).mulVec (p x)) + dotProduct (Aq' x) ((W x).mulVec (p x))) -
    (dotProduct ((A b).mulVec (q b) - F_dag_r) ((W b).mulVec (p b)) -
      dotProduct ((A a).mulVec (q a) - F_dag_l) ((W a).mulVec (p a)))
theorem dgStrongForm1D_def {n : ℕ} (a b : ℝ) (A W : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (q qt Aq' p : ℝ → Fin n → ℝ) (F_dag_l F_dag_r : Fin n → ℝ) :
    dgStrongForm1D a b A W q qt Aq' p F_dag_l F_dag_r =
      (∫ x in a..b,
        dotProduct (qt x) ((W x).mulVec (p x)) + dotProduct (Aq' x) ((W x).mulVec (p x))) -
        (dotProduct ((A b).mulVec (q b) - F_dag_r) ((W b).mulVec (p b)) -
          dotProduct ((A a).mulVec (q a) - F_dag_l) ((W a).mulVec (p a))) := rfl

/-- Under exact integration (`intervalIntegral`), the 1D weak dG form (Eq. (13)) equals the
1D strong dG form (Eq. (14)) via spatial integration by parts. -/
theorem dgWeakForm1D_eq_dgStrongForm1D {n : ℕ} {a b : ℝ}
    {A W : ℝ → Matrix (Fin n) (Fin n) ℝ} {q qt Aq' p Wp' : ℝ → Fin n → ℝ}
    {F_dag_l F_dag_r : Fin n → ℝ}
    (hAq : ∀ x ∈ Set.uIcc a b, ∀ i : Fin n,
      HasDerivAt (fun y ↦ ((A y).mulVec (q y)) i) (Aq' x i) x)
    (hWp : ∀ x ∈ Set.uIcc a b, ∀ i : Fin n,
      HasDerivAt (fun y ↦ ((W y).mulVec (p y)) i) (Wp' x i) x)
    (hAq' : ∀ i : Fin n, IntervalIntegrable (fun x ↦ Aq' x i) MeasureTheory.volume a b)
    (hWp' : ∀ i : Fin n, IntervalIntegrable (fun x ↦ Wp' x i) MeasureTheory.volume a b)
    (hQt : IntervalIntegrable (fun x ↦ dotProduct (qt x) ((W x).mulVec (p x)))
      MeasureTheory.volume a b)
    (hAqWp : IntervalIntegrable (fun x ↦ dotProduct (Aq' x) ((W x).mulVec (p x)))
      MeasureTheory.volume a b)
    (hAqWp' : IntervalIntegrable (fun x ↦ dotProduct ((A x).mulVec (q x)) (Wp' x))
      MeasureTheory.volume a b) :
    dgWeakForm1D a b A W q qt p Wp' F_dag_l F_dag_r =
      dgStrongForm1D a b A W q qt Aq' p F_dag_l F_dag_r := by
  have hIBP := intervalIntegral_flux_div_ibp hAq hWp hAq' hWp'
  have hAdjEq : ∫ x in a..b, dotProduct (q x) ((A x)ᵀ.mulVec (Wp' x)) =
      ∫ x in a..b, dotProduct ((A x).mulVec (q x)) (Wp' x) :=
    intervalIntegral.integral_congr fun x _ ↦ by
      rw [dotProduct_comm ((A x).mulVec (q x)) (Wp' x), Matrix.dotProduct_transpose_mulVec]
  rw [hAdjEq] at hIBP
  rw [dgWeakForm1D_def, dgStrongForm1D_def,
    intervalIntegral.integral_sub hQt hAqWp', intervalIntegral.integral_add hQt hAqWp, hIBP]
  simp only [sub_dotProduct]; ring

end DiscontinuousGalerkin1D

section QuadratureInSpace

/-- Two-point Gauss–Lobatto (trapezoidal) quadrature rule on `[a, b]`:
`((b - a) / 2) * (f a + f b)`. -/
@[expose] noncomputable def trapezoidalQuad (a b : ℝ) (f : ℝ → ℝ) : ℝ := ((b - a) / 2) * (f a + f b)
theorem trapezoidalQuad_def (a b : ℝ) (f : ℝ → ℝ) :
    trapezoidalQuad a b f = ((b - a) / 2) * (f a + f b) := rfl
@[simp, grind =] theorem trapezoidalQuad_apply (a b : ℝ) (f : ℝ → ℝ) :
    trapezoidalQuad a b f = ((b - a) / 2) * (f a + f b) := rfl

theorem trapezoidalQuad_add (a b : ℝ) (f g : ℝ → ℝ) :
    trapezoidalQuad a b (fun x ↦ f x + g x) = trapezoidalQuad a b f + trapezoidalQuad a b g := by
  simp only [trapezoidalQuad_apply]; ring
theorem trapezoidalQuad_sub (a b : ℝ) (f g : ℝ → ℝ) :
    trapezoidalQuad a b (fun x ↦ f x - g x) = trapezoidalQuad a b f - trapezoidalQuad a b g := by
  simp only [trapezoidalQuad_apply]; ring
theorem trapezoidalQuad_smul (a b c : ℝ) (f : ℝ → ℝ) :
    trapezoidalQuad a b (fun x ↦ c * f x) = c * trapezoidalQuad a b f := by
  simp only [trapezoidalQuad_apply]; ring
theorem trapezoidalQuad_const (a b c : ℝ) :
    trapezoidalQuad a b (fun _ ↦ c) = (b - a) * c := by simp only [trapezoidalQuad_apply]; ring

/-- The 2-point Gauss–Lobatto (trapezoidal) rule is exact for affine functions `m * x + c`. -/
theorem trapezoidalQuad_exact_affine (a b m c : ℝ) :
    trapezoidalQuad a b (fun x ↦ m * x + c) = ∫ x in a..b, (m * x + c) := by
  have hDeriv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y ↦ m * (y ^ 2 / 2) + c * y) (m * x + c) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun y ↦ m * (y ^ 2 / 2)) (m * x) x := by
      simpa using ((hasDerivAt_pow 2 x).div_const 2).const_mul m
    have h2 : HasDerivAt (fun y ↦ c * y) c x := by simpa using (hasDerivAt_id x).const_mul c
    exact h1.add h2
  have hInt : IntervalIntegrable (fun x ↦ m * x + c) MeasureTheory.volume a b :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hInt, trapezoidalQuad_apply]; ring

/-- Failure of integration by parts under the 2-point Gauss–Lobatto (trapezoidal) rule
(Section 2.5.1, line 850): for `u(x) = x ^ 2` and `v(x) = x` on `[0, 1]`,
`trapezoidalQuad 0 1 (fun x ↦ (2 * x) * x) + trapezoidalQuad 0 1 (fun x ↦ x ^ 2 * 1) = 3 / 2`,
whereas `u 1 * v 1 - u 0 * v 0 = 1`. -/
theorem trapezoidalQuad_ibp_fails :
    let u : ℝ → ℝ := fun x ↦ x ^ 2
    let v : ℝ → ℝ := fun x ↦ x
    trapezoidalQuad 0 1 (fun x ↦ (2 * x) * x) + trapezoidalQuad 0 1 (fun x ↦ x ^ 2 * 1) = 3 / 2 ∧
      u 1 * v 1 - u 0 * v 0 = 1 ∧
      trapezoidalQuad 0 1 (fun x ↦ (2 * x) * x) + trapezoidalQuad 0 1 (fun x ↦ x ^ 2 * 1) ≠
        u 1 * v 1 - u 0 * v 0 := by
  intro u v
  have hQuad : trapezoidalQuad 0 1 (fun x ↦ (2 * x) * x) +
      trapezoidalQuad 0 1 (fun x ↦ x ^ 2 * 1) = 3 / 2 := by
    simp [trapezoidalQuad_apply]; norm_num
  have hBdy : u 1 * v 1 - u 0 * v 0 = 1 := by simp [u, v]
  refine ⟨hQuad, hBdy, ?_⟩
  rw [hQuad, hBdy]; norm_num

/-- 1D elementwise weak dG form evaluated with 2-point Gauss–Lobatto (trapezoidal) quadrature. -/
@[expose] noncomputable def dgWeakForm1DTrapezoidal {n : ℕ} (a b : ℝ)
    (A W : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (q qt p Wp' : ℝ → Fin n → ℝ) (F_dag_l F_dag_r : Fin n → ℝ) : ℝ :=
  trapezoidalQuad a b (fun x ↦
    dotProduct (qt x) ((W x).mulVec (p x)) - dotProduct ((A x).mulVec (q x)) (Wp' x)) +
    (dotProduct F_dag_r ((W b).mulVec (p b)) - dotProduct F_dag_l ((W a).mulVec (p a)))
theorem dgWeakForm1DTrapezoidal_def {n : ℕ} (a b : ℝ) (A W : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (q qt p Wp' : ℝ → Fin n → ℝ) (F_dag_l F_dag_r : Fin n → ℝ) :
    dgWeakForm1DTrapezoidal a b A W q qt p Wp' F_dag_l F_dag_r =
      trapezoidalQuad a b (fun x ↦
        dotProduct (qt x) ((W x).mulVec (p x)) - dotProduct ((A x).mulVec (q x)) (Wp' x)) +
        (dotProduct F_dag_r ((W b).mulVec (p b)) - dotProduct F_dag_l ((W a).mulVec (p a))) := rfl

/-- 1D elementwise strong dG form evaluated with 2-point Gauss–Lobatto (trapezoidal) quadrature. -/
@[expose] noncomputable def dgStrongForm1DTrapezoidal {n : ℕ} (a b : ℝ)
    (A W : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (q qt Aq' p : ℝ → Fin n → ℝ) (F_dag_l F_dag_r : Fin n → ℝ) : ℝ :=
  trapezoidalQuad a b (fun x ↦
    dotProduct (qt x) ((W x).mulVec (p x)) + dotProduct (Aq' x) ((W x).mulVec (p x))) -
    (dotProduct ((A b).mulVec (q b) - F_dag_r) ((W b).mulVec (p b)) -
      dotProduct ((A a).mulVec (q a) - F_dag_l) ((W a).mulVec (p a)))
theorem dgStrongForm1DTrapezoidal_def {n : ℕ} (a b : ℝ) (A W : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (q qt Aq' p : ℝ → Fin n → ℝ) (F_dag_l F_dag_r : Fin n → ℝ) :
    dgStrongForm1DTrapezoidal a b A W q qt Aq' p F_dag_l F_dag_r =
      trapezoidalQuad a b (fun x ↦
        dotProduct (qt x) ((W x).mulVec (p x)) + dotProduct (Aq' x) ((W x).mulVec (p x))) -
        (dotProduct ((A b).mulVec (q b) - F_dag_r) ((W b).mulVec (p b)) -
          dotProduct ((A a).mulVec (q a) - F_dag_l) ((W a).mulVec (p a))) := rfl

/-- Explicit divergence of weak and strong dG forms under 2-point Gauss–Lobatto quadrature
(Section 2.5.1, line 850): on `[0, 1]` for scalar advection `A = 1`, `W = 1`,
`q(x) = x^2`, `p(x) = x`, `qt = 0`, `F_dag = 0`, the trapezoidal weak form evaluates to `-1 / 2`
while the trapezoidal strong form evaluates to `0`. -/
theorem dgWeakForm1DTrapezoidal_ne_dgStrongForm1DTrapezoidal :
    let A : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let W : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let q : ℝ → Fin 1 → ℝ := fun x _ ↦ x ^ 2
    let qt : ℝ → Fin 1 → ℝ := fun _ _ ↦ 0
    let Aq' : ℝ → Fin 1 → ℝ := fun x _ ↦ 2 * x
    let p : ℝ → Fin 1 → ℝ := fun x _ ↦ x
    let Wp' : ℝ → Fin 1 → ℝ := fun _ _ ↦ 1
    dgWeakForm1DTrapezoidal 0 1 A W q qt p Wp' 0 0 = -(1 / 2) ∧
      dgStrongForm1DTrapezoidal 0 1 A W q qt Aq' p 0 0 = 0 ∧
      dgWeakForm1DTrapezoidal 0 1 A W q qt p Wp' 0 0 ≠
        dgStrongForm1DTrapezoidal 0 1 A W q qt Aq' p 0 0 := by
  intro A W q qt Aq' p Wp'
  have hWeak : dgWeakForm1DTrapezoidal 0 1 A W q qt p Wp' 0 0 = -(1 / 2) := by
    simp [dgWeakForm1DTrapezoidal_def, trapezoidalQuad_apply, dotProduct, Matrix.mulVec, A, W, q,
      qt, p, Wp']
  have hStrong : dgStrongForm1DTrapezoidal 0 1 A W q qt Aq' p 0 0 = 0 := by
    simp [dgStrongForm1DTrapezoidal_def, trapezoidalQuad_apply, dotProduct, Matrix.mulVec, A, W, q,
      qt, Aq', p]
  refine ⟨hWeak, hStrong, ?_⟩
  rw [hWeak, hStrong]; norm_num

end QuadratureInSpace

/-! ### Non-vacuity and intended-domain witnesses -/

section Witnesses

private lemma ortho2x2_mul_transpose {L : Matrix (Fin 1 ⊕ Fin 0 ⊕ Fin 1) (Fin 2) ℝ}
    (h00 : L (Sum.inl 0) 0 ^ 2 + L (Sum.inl 0) 1 ^ 2 = 1)
    (h01 : L (Sum.inl 0) 0 * L (Sum.inr (Sum.inr 0)) 0 +
      L (Sum.inl 0) 1 * L (Sum.inr (Sum.inr 0)) 1 = 0)
    (h11 : L (Sum.inr (Sum.inr 0)) 0 ^ 2 + L (Sum.inr (Sum.inr 0)) 1 ^ 2 = 1) :
    L * Lᵀ = 1 := by
  ext i j
  rcases i with i | (e | i) <;> rcases j with j | (e' | j)
  · fin_cases i; fin_cases j; simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using h00
  · exact e'.elim0
  · fin_cases i; fin_cases j; simpa [Matrix.mul_apply, Fin.sum_univ_two] using h01
  · exact e.elim0
  · exact e.elim0
  · exact e.elim0
  · fin_cases i; fin_cases j; simpa [Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using h01
  · exact e'.elim0
  · fin_cases i; fin_cases j; simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using h11

private lemma integrableOn_uIoc_prod_of_continuous {a b c d : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : Continuous F.uncurry) :
    MeasureTheory.IntegrableOn F.uncurry (Set.uIoc a b ×ˢ Set.uIoc c d) :=
  (hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)

/-- Nontrivial 2D symmetric hyperbolic normal-flux witness: for `A_0 = diag(2, -1)`,
`A_1 = [[0, 1], [1, 0]]`, and direction `nvec = (3/5, 4/5)` in `EuclideanSpace ℝ (Fin 2)`,
`normalFluxMatrix` evaluates to `[[6/5, 4/5], [4/5, -3/5]]` and is symmetric. -/
theorem witness_normalFluxMatrix_twoD :
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
      if k = 0 then Matrix.diagonal ![2, -1]
      else Matrix.of fun i j ↦ if i ≠ j then 1 else 0
    let nvec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 5, 4 / 5]
    (normalFluxMatrix A nvec).IsSymm ∧
      normalFluxMatrix A nvec = Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 6 / 5 else 4 / 5)
        else (if j = 0 then 4 / 5 else -(3 / 5)) := by
  intro A nvec
  have hSymm : (normalFluxMatrix A nvec).IsSymm := by
    refine normalFluxMatrix_isSymm (fun k ↦ ?_) _
    fin_cases k
    · exact Matrix.isSymm_diagonal _
    · ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  refine ⟨hSymm, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A, nvec, Fin.sum_univ_two]; norm_num

/-- Non-vacuity witness for the repaired outflow-positive characteristic decomposition and
`adjointBoundary_eq_neg_of_stationarity_outflowPos`: on `A = diag(-2, 3)` (`lamIn = -2 < 0`,
`lamOut = 3 > 0`), `W = diag(1, 2)`, and `j'_Γ = 6`, stationarity forces `Bbar *ᵥ (W *ᵥ p) = -6`,
i.e. `p = (5, -1)`. -/
theorem witness_outflowPos_adjointBoundary :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-2, 3]
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let L : Matrix (Fin 1 ⊕ Fin 0 ⊕ Fin 1) (Fin 2) ℝ :=
      Matrix.of fun r c ↦ match r with
        | Sum.inl _ => if c = 0 then 1 else 0
        | Sum.inr (Sum.inl e) => e.elim0
        | Sum.inr (Sum.inr _) => if c = 1 then 1 else 0
    let Linv : Matrix (Fin 2) (Fin 1 ⊕ Fin 0 ⊕ Fin 1) ℝ := Lᵀ
    let lamIn : Fin 1 → ℝ := fun _ ↦ -2
    let lamOut : Fin 1 → ℝ := fun _ ↦ 3
    let p : Fin 2 → ℝ := ![5, -1]
    let jPrimeGamma : Fin 1 → ℝ := ![6]
    A = Linv * Matrix.diagonal (charEigenvalues lamIn lamOut) * L ∧ lamIn 0 < 0 ∧ 0 < lamOut 0 ∧
      (outflowAdjointBlockOutflowPos Linv lamOut).mulVec (W.mulVec p) = -jPrimeGamma := by
  intro A W L Linv lamIn lamOut p jPrimeGamma
  have hA : A = Linv * Matrix.diagonal (charEigenvalues lamIn lamOut) * L := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, L, Linv, lamIn, lamOut, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.diagonal_apply]
  refine ⟨hA, by norm_num [lamIn], by norm_num [lamOut], ?_⟩
  refine adjointBoundary_eq_neg_of_stationarity_outflowPos (A := A) (W := W) (L := L)
    (Linv := Linv) (lamIn := lamIn) (lamOut := lamOut) (p := p) (jPrimeGamma := jPrimeGamma)
    (ortho2x2_mul_transpose (by simp [L]) (by simp [L]) (by simp [L])) hA ?_
  intro qTilde hB
  have h0 : qTilde 0 = 0 := by
    have := congrFun hB 0
    simpa [L, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  simp [A, W, L, p, jPrimeGamma, dotProduct, Matrix.mulVec, Fin.sum_univ_two, h0]
  ring

/-- Non-vacuity witness for `hasFDerivAt_reducedCost_of_adjoint`: for the parameter-dependent
linear system `R ((c, q), p) = p * (q - 3 * c)` with solution map `S c = 3 * c`, cost
`Jtilde (c, q) = (q - 1)^2 + c^2`, and adjoint state `p = -2 * (3 * c - 1)` solving `Lq = 0`,
the reduced cost `c' ↦ Jtilde (c', S c')` has Fréchet derivative `20 * c - 6` at `c`. -/
theorem witness_hasFDerivAt_reducedCost (c : ℝ) :
    let Jtilde : ℝ × ℝ → ℝ := fun x ↦ (x.2 - 1) ^ 2 + x.1 ^ 2
    let S : ℝ → ℝ := fun c' ↦ 3 * c'
    HasFDerivAt (fun c' ↦ Jtilde (c', S c')) ((20 * c - 6) • ContinuousLinearMap.id ℝ ℝ) c := by
  intro Jtilde S
  let R : ℝ × ℝ → ℝ → ℝ := fun x p' ↦ p' * (x.2 - 3 * x.1)
  let p : ℝ := -2 * (3 * c - 1)
  let Lc : ℝ →L[ℝ] ℝ := (20 * c - 6) • ContinuousLinearMap.id ℝ ℝ
  let Lq : ℝ →L[ℝ] ℝ := (0 : ℝ →L[ℝ] ℝ)
  refine hasFDerivAt_reducedCost_of_adjoint (Jtilde := Jtilde) (R := R) (S := S) (c := c)
    (p := p) (S' := (3 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (Lc := Lc) (Lq := Lq) ?_ ?_ ?_ rfl
  · intro c' p'; simp [R, S]
  · simpa [S] using ((hasFDerivAt_id c).const_mul 3)
  · have h1 : HasFDerivAt (fun x : ℝ × ℝ ↦ (x.2 - 1) ^ 2)
        ((2 * (S c - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (c, S c) := by
      simpa [S] using ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (c, S c))).sub
        (hasFDerivAt_const (1 : ℝ) (c, S c))).pow 2
    have h2 : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1 ^ 2)
        ((2 * c) • ContinuousLinearMap.fst ℝ ℝ ℝ) (c, S c) := by
      simpa using (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (c, S c))).pow 2
    have h3 : HasFDerivAt (fun x : ℝ × ℝ ↦ p * (x.2 - 3 * x.1))
        (p • (ContinuousLinearMap.snd ℝ ℝ ℝ - (3 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ))
        (c, S c) := by
      simpa using ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (c, S c))).sub
        ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (c, S c))).const_mul 3)).const_mul p
    have hSum := (h1.add h2).add h3
    have hFun : (((fun x : ℝ × ℝ ↦ (x.2 - 1) ^ 2) + fun x ↦ x.1 ^ 2) +
        fun x ↦ p * (x.2 - 3 * x.1)) =
        (fun x : ℝ × ℝ ↦ abstractLagrangian Jtilde R x.1 x.2 p) := by
      ext x; simp [abstractLagrangian_apply, Jtilde, R]
    have hCLM : (2 * (S c - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ +
        (2 * c) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        p • (ContinuousLinearMap.snd ℝ ℝ ℝ - (3 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) =
        Lc.coprod Lq := by ext <;> simp [Lc, Lq, p, S]; ring
    rwa [hFun, hCLM] at hSum

/-- Joint intended-domain non-vacuity witness for
`continuous_lagrangian_variation_eq_zero_of_adjoint` on `[0, 1] × [0, 1]` with `n = 2`, constant
flux `A = diag(-1, 1)`, symmetric weight `W = diag(1, 2)`, nonzero state `q(x, t) = (x + t, t)`,
nonzero adjoint `p(x, t) = (1 - t, -1)`, and nonzero admissible variation
`qTilde(x, t) = (t * (1 - x), t * x)`. -/
theorem witness_continuous_lagrangian_variation_zero :
    let L_l : Matrix (Fin 1 ⊕ Fin 0 ⊕ Fin 1) (Fin 2) ℝ :=
      Matrix.of fun r c ↦ match r with
        | Sum.inl _ => if c = 1 then 1 else 0
        | Sum.inr (Sum.inl e) => e.elim0
        | Sum.inr (Sum.inr _) => if c = 0 then 1 else 0
    let L_r : Matrix (Fin 1 ⊕ Fin 0 ⊕ Fin 1) (Fin 2) ℝ :=
      Matrix.of fun r c ↦ match r with
        | Sum.inl _ => if c = 0 then 1 else 0
        | Sum.inr (Sum.inl e) => e.elim0
        | Sum.inr (Sum.inr _) => if c = 1 then 1 else 0
    let W : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![1, 2]
    let q : ℝ → ℝ → Fin 2 → ℝ := fun x t ↦ ![x + t, t]
    let qTilde : ℝ → ℝ → Fin 2 → ℝ := fun x t ↦ ![t * (1 - x), t * x]
    let qTildeT : ℝ → ℝ → Fin 2 → ℝ := fun x _ ↦ ![1 - x, x]
    let AqTildeX : ℝ → ℝ → Fin 2 → ℝ := fun _ t ↦ ![t, t]
    let p : ℝ → ℝ → Fin 2 → ℝ := fun _ t ↦ ![1 - t, -1]
    let jPrimeOmega : (Fin 2 → ℝ) → Fin 2 → ℝ := fun _ ↦ ![-1, 0]
    let jPrimeGammaL : (Fin 1 → ℝ) → Fin 1 → ℝ := fun z ↦ ![z 0 - 1]
    let jPrimeGammaR : (Fin 1 → ℝ) → Fin 1 → ℝ := fun _ ↦ ![2]
    let jPrimeT : (Fin 2 → ℝ) → Fin 2 → ℝ := fun _ ↦ ![0, 2]
    continuousLagrangianVariation1D 0 1 1 jPrimeOmega jPrimeGammaL jPrimeGammaR jPrimeT
        (outflowBlock L_l) (outflowBlock L_r) W q qTilde qTildeT AqTildeX p = 0 := by
  intro L_l L_r W q qTilde qTildeT AqTildeX p jPrimeOmega jPrimeGammaL jPrimeGammaR jPrimeT
  let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![-1, 1]
  let p_t : ℝ → ℝ → Fin 2 → ℝ := fun _ _ ↦ ![-1, 0]
  let Wp_x : ℝ → ℝ → Fin 2 → ℝ := fun _ _ ↦ ![0, 0]
  refine continuous_lagrangian_variation_eq_zero_of_adjoint
    (L_l := L_l) (Linv_l := L_lᵀ) (lamInL := fun _ ↦ -1) (lamOutL := fun _ ↦ 1)
    (L_r := L_r) (Linv_r := L_rᵀ) (lamInR := fun _ ↦ -1) (lamOutR := fun _ ↦ 1)
    (A := A) (W := W) (q := q) (qTilde := qTilde) (qTildeT := qTildeT) (AqTildeX := AqTildeX)
    (p := p) (p_t := p_t) (Wp_x := Wp_x)
    (jPrimeOmega := jPrimeOmega) (jPrimeGammaL := jPrimeGammaL) (jPrimeGammaR := jPrimeGammaR)
    (jPrimeT := jPrimeT) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals try exact fun _ _ _ ↦ (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  all_goals try exact fun _ _ ↦ (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  all_goals try exact (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  all_goals try exact integrableOn_uIoc_prod_of_continuous (by fun_prop)
  · intro x _; exact Matrix.isSymm_diagonal _
  · intro x _; ext i; fin_cases i <;> simp [qTilde]
  · intro x _ t _ i; fin_cases i
    · simpa [qTilde, qTildeT] using ((hasDerivAt_id t).mul_const (1 - x))
    · simpa [qTilde, qTildeT] using ((hasDerivAt_id t).mul_const x)
  · intro x _ t _ i; fin_cases i
    · simpa [p, p_t] using ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t))
    · simpa [p, p_t] using (hasDerivAt_const t (-1 : ℝ))
  · intro t _ x _ i; fin_cases i
    · change HasDerivAt (fun y ↦ ((A y).mulVec (qTilde y t)) 0) (AqTildeX x t 0) x
      rw [show (fun y ↦ ((A y).mulVec (qTilde y t)) 0) = fun y ↦ -(t * (1 - y)) by
        ext y; simp [A, qTilde, Matrix.mulVec, dotProduct, Fin.sum_univ_two]]
      simpa [AqTildeX] using
        (((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).const_mul t).fun_neg
    · change HasDerivAt (fun y ↦ ((A y).mulVec (qTilde y t)) 1) (AqTildeX x t 1) x
      rw [show (fun y ↦ ((A y).mulVec (qTilde y t)) 1) = fun y ↦ t * y by
        ext y; simp [A, qTilde, Matrix.mulVec, dotProduct, Fin.sum_univ_two]]
      simpa [AqTildeX] using (hasDerivAt_id x).const_mul t
  · intro t _ x _ i; fin_cases i
    · change HasDerivAt (fun y ↦ ((W y).mulVec (p y t)) 0) (Wp_x x t 0) x
      rw [show (fun y ↦ ((W y).mulVec (p y t)) 0) = fun _ ↦ 1 - t by
        ext y; simp [W, p, Matrix.mulVec, dotProduct, Fin.sum_univ_two]]
      simpa [Wp_x] using hasDerivAt_const x (1 - t)
    · change HasDerivAt (fun y ↦ ((W y).mulVec (p y t)) 1) (Wp_x x t 1) x
      rw [show (fun y ↦ ((W y).mulVec (p y t)) 1) = fun _ ↦ -2 by
        ext y; simp [W, p, Matrix.mulVec, dotProduct, Fin.sum_univ_two]]
      simpa [Wp_x] using hasDerivAt_const x (-2 : ℝ)
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, L_l, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.diagonal_apply]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, L_r, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.diagonal_apply]
  · intro t _; ext i; fin_cases i; simp [L_l, qTilde, Matrix.mulVec, dotProduct]
  · intro t _; ext i; fin_cases i; simp [L_r, qTilde, Matrix.mulVec, dotProduct]
  · intro t _ x _; ext i; fin_cases i <;>
      simp [A, W, p_t, Wp_x, jPrimeOmega, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro t _; ext i; fin_cases i
    simp [L_l, W, p, q, jPrimeGammaL, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro t _; ext i; fin_cases i
    simp [L_r, W, p, jPrimeGammaR, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro x _; ext i; fin_cases i <;>
      simp [W, p, jPrimeT, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Non-vacuity witness for `dgWeakForm1D_eq_dgStrongForm1D` on `[0, 1]` with `n = 2`,
`A = diag(2, -1)`, `W = diag(1, 3)`, `q(x) = (x^2, x)`, `p(x) = (x, 1 - x)`, and nonzero
numerical fluxes `F_dag_l = (1, 2)` and `F_dag_r = (3, -1)`. -/
theorem witness_dgWeakForm1D_eq_dgStrongForm1D :
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![2, -1]
    let W : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![1, 3]
    let q : ℝ → Fin 2 → ℝ := fun x ↦ ![x ^ 2, x]
    let qt : ℝ → Fin 2 → ℝ := fun x ↦ ![1, x]
    let Aq' : ℝ → Fin 2 → ℝ := fun x ↦ ![4 * x, -1]
    let p : ℝ → Fin 2 → ℝ := fun x ↦ ![x, 1 - x]
    let Wp' : ℝ → Fin 2 → ℝ := fun _ ↦ ![1, -3]
    let F_dag_l : Fin 2 → ℝ := ![1, 2]
    let F_dag_r : Fin 2 → ℝ := ![3, -1]
    dgWeakForm1D 0 1 A W q qt p Wp' F_dag_l F_dag_r =
      dgStrongForm1D 0 1 A W q qt Aq' p F_dag_l F_dag_r := by
  intro A W q qt Aq' p Wp' F_dag_l F_dag_r
  refine dgWeakForm1D_eq_dgStrongForm1D ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals try exact fun _ ↦ (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  all_goals try exact (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  · intro x _ i; fin_cases i
    · change HasDerivAt (fun y ↦ ((A y).mulVec (q y)) 0) (Aq' x 0) x
      rw [show (fun y ↦ ((A y).mulVec (q y)) 0) = fun y ↦ 2 * y ^ 2 by
        ext y; simp [A, q, Matrix.mulVec, dotProduct, Fin.sum_univ_two]]
      convert ((hasDerivAt_pow 2 x).const_mul 2) using 1; simp [Aq']; ring
    · change HasDerivAt (fun y ↦ ((A y).mulVec (q y)) 1) (Aq' x 1) x
      rw [show (fun y ↦ ((A y).mulVec (q y)) 1) = fun y ↦ -y by
        ext y; simp [A, q, Matrix.mulVec, dotProduct, Fin.sum_univ_two]]
      simpa [Aq'] using (hasDerivAt_id x).fun_neg
  · intro x _ i; fin_cases i
    · change HasDerivAt (fun y ↦ ((W y).mulVec (p y)) 0) (Wp' x 0) x
      rw [show (fun y ↦ ((W y).mulVec (p y)) 0) = fun y ↦ y by
        ext y; simp [W, p, Matrix.mulVec, dotProduct, Fin.sum_univ_two]]
      simpa [Wp'] using hasDerivAt_id' x
    · change HasDerivAt (fun y ↦ ((W y).mulVec (p y)) 1) (Wp' x 1) x
      rw [show (fun y ↦ ((W y).mulVec (p y)) 1) = fun y ↦ 3 * (1 - y) by
        ext y; simp [W, p, Matrix.mulVec, dotProduct, Fin.sum_univ_two]]
      simpa [Wp'] using ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).const_mul 3

end Witnesses

end Papers.arxiv_1311_6900.Hyperbolic
