module

public import Papers.arxiv_1311_6900.ElasticAcousticAdjoint
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Coupled Elastic-Acoustic Wave Equation: Discrete Wave-Speed Gradients and Numerical Verification

Formalization of the discrete gradients with respect to the compressional (`c_p`) and shear (`c_s`)
wave speeds (Eqs. (53)–(54)), the acoustic-limit reduction (Remark 6), the alternative-parameter
chain rule (Remark 7), and the numerical verification identities from Section 3.4 (lines 1886–1971)
and Section 4 (lines 1978–2137) of Lucas C. Wilcox, Georg Stadler, Tan Bui-Thanh, and
Omar Ghattas, *Discretely exact derivatives for hyperbolic PDE-constrained optimization problems
discretized by the discontinuous Galerkin method* (`arXiv:1311.6900`,
`dggradient_clean.tex`; public domain dedication
`http://creativecommons.org/licenses/publicdomain/`).

All results are proven under standard Lean axioms building on
`Papers.«arxiv-1311.6900».ElasticAcoustic` and `Papers.«arxiv-1311.6900».ElasticAcousticAdjoint`.

## Main declarations

- **Exact face derivatives & acoustic reduction (§3.4, Eqs. (53)–(54), Remark 6)**: `eaFaceGradCp`,
  `eaFaceGradCs`, `eaStateSubTermCp`, `eaStateSubTermCs`, `ea_face_deriv_cp`, `ea_face_deriv_cs`,
  `eaBdyFaceGradCp`, `eaBdyFaceGradCs`, `eaBdyStateSubTermCp`, `eaBdyStateSubTermCs`,
  `ea_bdy_face_deriv_cp`, `ea_bdy_face_deriv_cs`, `ea_face_deriv_cp_two_sided`,
  `ea_face_deriv_cs_two_sided`, `ea_gp_sum_reduces_to_acoustic`.
- **Assembled 3D discrete wave-speed gradients & Remark 7 (§3.4, Eqs. (53)–(54))**:
  `eaGradVolCp`, `eaGradVolCs`, `eaAssembledGradCp`, `eaAssembledGradCs`, `ea_lagrangian_var_cp`,
  `ea_lagrangian_var_cs`, `ea_remark7_reparameterization_chain_rule`, `ea_remark7_lame_chain_rule`,
  `ea_remark7_young_poisson_chain_rule`.
- **Spacetime IBP, finite-diff check, & coupled witnesses (§3.4 & §4, Eqs. (51), (55)–(56))**:
  `eaPointSourceCost`, `hasDerivAt_eaPointSourceCost`, `eaTimeIBP_strain`, `eaTimeIBP_velocity`,
  `eaElementGreenIdentity1D_cp`, `eaElementGreenIdentity1D_cs`, `forwardFiniteDiff`,
  `directionalGradError`, `tendsto_forwardFiniteDiff_sub`, `eaWitnessMesh2Elem`,
  `witness_ea_assembled_gradients_2Elem`, `witness_elastic_acoustic_interface_and_gradients`.
-/

public section

namespace Papers.arxiv_1311_6900.ElasticAcoustic

open scoped BigOperators Interval Matrix RealInnerProductSpace Topology

/-! ### 4. Exact Face Derivatives for the `c_p` and `c_s` Discrete Gradients -/

section FaceGradients

/-- Element-boundary integrand `g_p` (Eq. (53b), lines 1903–1911). -/
@[expose] noncomputable def eaFaceGradCp (rhoM cpM csM rhoP cpP csP : ℝ)
    (nM nP : EuclideanSpace ℝ (Fin 3)) (EM EP HM HP : Matrix (Fin 3) (Fin 3) ℝ)
    (vM vP wM wP : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let jCE := jumpTensor3 (waveConstitutive rhoM cpM csM EM) (waveConstitutive rhoP cpP csP EP) nM nP
  let jCH := jumpTensor3 (waveConstitutive rhoM cpM csM HM) (waveConstitutive rhoP cpP csP HP) nM nP
  let jv := jumpVec3 vM vP nM nP
  let jw := jumpVec3 wM wP nM nP
  let k₀ := k0 rhoM cpM rhoP cpP
  (-k₀ ^ 2 * rhoM * ⟪nM, jCE⟫ * ⟪nM, jCH⟫) + (k₀ ^ 2 * rhoM * (rhoP * cpP) ^ 2 * jv * jw) +
    (k₀ ^ 2 * rhoM * rhoP * cpP * (⟪nM, jCE⟫ * jw - jv * ⟪nM, jCH⟫)) +
    (2 * k₀ * rhoM * cpM * Matrix.trace EM * (⟪nM, jCH⟫ - rhoP * cpP * jw)) +
    (2 * rhoM * cpM * Matrix.trace EM * ⟪wM, nM⟫)
theorem eaFaceGradCp_def : @eaFaceGradCp = fun rM cpM csM rP cpP csP nM nP EM EP HM HP vM vP wM wP ↦
    let jCE := jumpTensor3 (waveConstitutive rM cpM csM EM) (waveConstitutive rP cpP csP EP) nM nP
    let jCH := jumpTensor3 (waveConstitutive rM cpM csM HM) (waveConstitutive rP cpP csP HP) nM nP
    let jv := jumpVec3 vM vP nM nP
    let jw := jumpVec3 wM wP nM nP
    let k₀ := k0 rM cpM rP cpP
    (-k₀ ^ 2 * rM * ⟪nM, jCE⟫ * ⟪nM, jCH⟫) + (k₀ ^ 2 * rM * (rP * cpP) ^ 2 * jv * jw) +
      (k₀ ^ 2 * rM * rP * cpP * (⟪nM, jCE⟫ * jw - jv * ⟪nM, jCH⟫)) +
      (2 * k₀ * rM * cpM * Matrix.trace EM * (⟪nM, jCH⟫ - rP * cpP * jw)) +
      (2 * rM * cpM * Matrix.trace EM * ⟪wM, nM⟫) := rfl

/-- Element-boundary integrand `g_s` (Eq. (54b), lines 1932–1936). -/
@[expose] noncomputable def eaFaceGradCs (rhoM cpM csM rhoP cpP csP : ℝ)
    (nM nP : EuclideanSpace ℝ (Fin 3)) (EM EP HM HP : Matrix (Fin 3) (Fin 3) ℝ)
    (vM vP wM wP : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let jCE := jumpTensor3 (waveConstitutive rhoM cpM csM EM) (waveConstitutive rhoP cpP csP EP) nM nP
  let jCH := jumpTensor3 (waveConstitutive rhoM cpM csM HM) (waveConstitutive rhoP cpP csP HP) nM nP
  let dv := diffVec3 vM vP
  let dw := diffVec3 wM wP
  let k₀ := k0 rhoM cpM rhoP cpP
  let k₁ := k1 rhoM csM rhoP csP
  (-k₁ ^ 2 * rhoM * ⟪tangentialProj nM jCE, tangentialProj nM (jCH - (rhoP * csP) • dw)⟫) -
    (k₁ ^ 2 * rhoM * rhoP * csP *
      ⟪tangentialProj nM dv, tangentialProj nM (jCH - (rhoP * csP) • dw)⟫) +
    (4 * k₀ * rhoM * csM * (⟪nM, matVec3 EM nM⟫ - Matrix.trace EM) *
      ⟪nM, jCH - (rhoP * cpP) • dw⟫) +
    (4 * k₁ * rhoM * csM *
      ⟪tangentialProj nM (matVec3 EM nM), tangentialProj nM (jCH - (rhoP * csP) • dw)⟫) +
    (4 * rhoM * csM *
      ⟪matVec3 (EM - Matrix.trace EM • (1 : Matrix (Fin 3) (Fin 3) ℝ)) nM, wM⟫)
theorem eaFaceGradCs_def : @eaFaceGradCs = fun rM cpM csM rP cpP csP nM nP EM EP HM HP vM vP wM wP ↦
    let jCE := jumpTensor3 (waveConstitutive rM cpM csM EM) (waveConstitutive rP cpP csP EP) nM nP
    let jCH := jumpTensor3 (waveConstitutive rM cpM csM HM) (waveConstitutive rP cpP csP HP) nM nP
    let dv := diffVec3 vM vP
    let dw := diffVec3 wM wP
    let k₀ := k0 rM cpM rP cpP
    let k₁ := k1 rM csM rP csP
    (-k₁ ^ 2 * rM * ⟪tangentialProj nM jCE, tangentialProj nM (jCH - (rP * csP) • dw)⟫) -
      (k₁ ^ 2 * rM * rP * csP *
        ⟪tangentialProj nM dv, tangentialProj nM (jCH - (rP * csP) • dw)⟫) +
      (4 * k₀ * rM * csM * (⟪nM, matVec3 EM nM⟫ - Matrix.trace EM) *
        ⟪nM, jCH - (rP * cpP) • dw⟫) +
      (4 * k₁ * rM * csM *
        ⟪tangentialProj nM (matVec3 EM nM), tangentialProj nM (jCH - (rP * csP) • dw)⟫) +
      (4 * rM * csM *
        ⟪matVec3 (EM - Matrix.trace EM • (1 : Matrix (Fin 3) (Fin 3) ℝ)) nM, wM⟫) := rfl

private lemma hasDerivAt_impedance_flux_pair {rhoL cL ZR aR bR jv yL yR : ℝ}
    {a b : ℝ → ℝ} {a' b' : ℝ}
    (hdenom : rhoL * cL + ZR ≠ 0) (ha : HasDerivAt a a' cL) (hb : HasDerivAt b b' cL) :
    HasDerivAt
      (fun p ↦ (1 / (rhoL * p + ZR)) * (((a p - aR) + ZR * jv) * (b p + rhoL * p * yL) +
        (-(a p - aR) + rhoL * p * jv) * (bR - ZR * yR)))
      ((1 / (rhoL * cL + ZR)) * ((a cL - aR) + ZR * jv) * b' +
        ((1 / (rhoL * cL + ZR)) ^ 2 * rhoL *
          (-(a cL - aR) * (b cL - bR) + ZR ^ 2 * jv * (yL - yR) +
            ZR * ((a cL - aR) * (yL - yR) - jv * (b cL - bR))) +
          (1 / (rhoL * cL + ZR)) * a' * ((b cL - bR) - ZR * (yL - yR)) + a' * yL)) cL := by
  have hp : HasDerivAt (fun p : ℝ ↦ rhoL * p) rhoL cL := by
    simpa using (hasDerivAt_id cL).const_mul rhoL
  have hinv : HasDerivAt (fun p : ℝ ↦ 1 / (rhoL * p + ZR)) (-rhoL / (rhoL * cL + ZR) ^ 2) cL :=
    (hasDerivAt_const cL (1 : ℝ) |>.div (hp.add_const ZR) hdenom).congr_deriv (by ring)
  have hnum : HasDerivAt
      (fun p ↦ ((a p - aR) + ZR * jv) * (b p + rhoL * p * yL) +
        (-(a p - aR) + rhoL * p * jv) * (bR - ZR * yR))
      (a' * (b cL + rhoL * cL * yL) + ((a cL - aR) + ZR * jv) * (b' + rhoL * yL) +
        (-a' + rhoL * jv) * (bR - ZR * yR)) cL :=
    (((ha.sub_const aR).add_const (ZR * jv)).mul (hb.add (hp.mul_const yL))).add
      (((ha.sub_const aR).neg.add (hp.mul_const jv)).mul_const (bR - ZR * yR))
  have hprod : HasDerivAt
      (fun p ↦ (1 / (rhoL * p + ZR)) * (((a p - aR) + ZR * jv) * (b p + rhoL * p * yL) +
        (-(a p - aR) + rhoL * p * jv) * (bR - ZR * yR)))
      ((-rhoL / (rhoL * cL + ZR) ^ 2) * (((a cL - aR) + ZR * jv) * (b cL + rhoL * cL * yL) +
          (-(a cL - aR) + rhoL * cL * jv) * (bR - ZR * yR)) +
        (1 / (rhoL * cL + ZR)) * (a' * (b cL + rhoL * cL * yL) +
          ((a cL - aR) + ZR * jv) * (b' + rhoL * yL) + (-a' + rhoL * jv) * (bR - ZR * yR))) cL :=
    hinv.mul hnum
  refine hprod.congr_deriv ?_; field_simp [hdenom]; ring

/-- Volume constitutive `c_p`-variation pairing `⟨F_E, (∂_{c_p} C) H⁻⟩` on a shared face. -/
@[expose] noncomputable def eaStateSubTermCp (rhoL cpL csL rhoR cpR csR : ℝ)
    (n : EuclideanSpace ℝ (Fin 3)) (EL ER HL : Matrix (Fin 3) (Fin 3) ℝ)
    (vL vR : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  frobInner (eaForwardVelFlux rhoL cpL csL rhoR cpR csR n (-n) EL ER vL vR)
    ((2 * rhoL * cpL * Matrix.trace HL) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
theorem eaStateSubTermCp_def :
    @eaStateSubTermCp = fun rhoL cpL csL rhoR cpR csR n EL ER HL vL vR ↦
      frobInner (eaForwardVelFlux rhoL cpL csL rhoR cpR csR n (-n) EL ER vL vR)
        ((2 * rhoL * cpL * Matrix.trace HL) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := rfl

theorem eaStateSubTermCp_eq {rhoL cpL csL rhoR cpR csR : ℝ}
    {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    (EL ER HL : Matrix (Fin 3) (Fin 3) ℝ) (vL vR : EuclideanSpace ℝ (Fin 3)) :
    eaStateSubTermCp rhoL cpL csL rhoR cpR csR n EL ER HL vL vR =
      -k0 rhoL cpL rhoR cpR *
        (⟪n, jumpTensor3 (waveConstitutive rhoL cpL csL EL)
            (waveConstitutive rhoR cpR csR ER) n (-n)⟫ +
          rhoR * cpR * jumpVec3 vL vR n (-n)) *
        (2 * rhoL * cpL * Matrix.trace HL) := by
  have hTan : ∀ z : EuclideanSpace ℝ (Fin 3),
      frobInner (symPart (outerVec3 n (tangentialProj n z))) 1 = 0 := fun z ↦ by
    rw [frobInner_symPart_outerVec3 Matrix.isSymm_one, matVec3_one, inner_normal_tangentialProj]
  rw [eaStateSubTermCp_def, eaForwardVelFlux_def]
  simp only [frobInner_smul_right, frobInner_add_left, frobInner_smul_left,
    frobInner_outerVec3_self_one hn, hTan, mul_one, mul_zero, add_zero]; ring

/-- **Exact `c_p`-gradient face derivative theorem** (Eq. (53b), lines 1903–1911)
across ALL interface types! -/
theorem ea_face_deriv_cp {rhoL cpL csL rhoR cpR csR : ℝ}
    (hp : rhoL * cpL + rhoR * cpR ≠ 0) {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    {EL ER HL HR : Matrix (Fin 3) (Fin 3) ℝ} (hHL : HL.IsSymm) (hHR : HR.IsSymm)
    (vL vR wL wR : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt
      (fun p ↦ -(eaForwardBoundaryTerm rhoL p csL rhoR cpR csR n (-n) EL ER vL vR HL wL +
        eaForwardBoundaryTerm rhoR cpR csR rhoL p csL (-n) n ER EL vR vL HR wR))
      (-eaStateSubTermCp rhoL cpL csL rhoR cpR csR n EL ER HL vL vR +
        eaFaceGradCp rhoL cpL csL rhoR cpR csR n (-n) EL ER HL HR vL vR wL wR) cpL := by
  have hNormSq : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hTan_indep : ∀ (p : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ),
      tangentialProj n (matVec3 (waveConstitutive rhoL p csL M) n) =
        (2 * lameMu rhoL csL) • tangentialProj n (matVec3 M n) := fun p M ↦ by
    rw [waveConstitutive_def, isotropicConstitutive_def, matVec3_add_left, matVec3_smul_left,
      matVec3_smul_left, matVec3_one, tangentialProj_add, tangentialProj_normal_eq_zero, zero_add,
      tangentialProj_smul]
  have hNorm_eval : ∀ (p : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ),
      ⟪n, matVec3 (waveConstitutive rhoL p csL M) n⟫ =
        rhoL * (p ^ 2 - 2 * csL ^ 2) * Matrix.trace M +
          2 * lameMu rhoL csL * ⟪n, matVec3 M n⟫ := fun p M ↦ by
    rw [waveConstitutive_def, isotropicConstitutive_def, lameLambda_def, matVec3_add_left,
      matVec3_smul_left, matVec3_smul_left, matVec3_one, inner_add_right, inner_smul_right,
      inner_smul_right, hNormSq, mul_one]
  have hp2 : HasDerivAt (fun p : ℝ ↦ p ^ 2) (2 * cpL) cpL := by simpa using hasDerivAt_pow 2 cpL
  have ha : HasDerivAt (fun p ↦ ⟪n, matVec3 (waveConstitutive rhoL p csL EL) n⟫)
      (2 * rhoL * cpL * Matrix.trace EL) cpL := by
    simp_rw [hNorm_eval]
    exact ((((hp2.sub_const (2 * csL ^ 2)).const_mul rhoL).mul_const (Matrix.trace EL)).add_const
      _).congr_deriv (by ring)
  have hb : HasDerivAt (fun p ↦ ⟪n, matVec3 (waveConstitutive rhoL p csL HL) n⟫)
      (2 * rhoL * cpL * Matrix.trace HL) cpL := by
    simp_rw [hNorm_eval]
    exact ((((hp2.sub_const (2 * csL ^ 2)).const_mul rhoL).mul_const (Matrix.trace HL)).add_const
      _).congr_deriv (by ring)
  have hMain := hasDerivAt_impedance_flux_pair (rhoL := rhoL) (cL := cpL) (ZR := rhoR * cpR)
    (aR := ⟪n, matVec3 (waveConstitutive rhoR cpR csR ER) n⟫)
    (bR := ⟪n, matVec3 (waveConstitutive rhoR cpR csR HR) n⟫)
    (jv := jumpVec3 vL vR n (-n)) (yL := ⟪n, wL⟫) (yR := ⟪n, wR⟫) hp ha hb
  let jS_tan := (2 * lameMu rhoL csL) • tangentialProj n (matVec3 EL n) -
    tangentialProj n (matVec3 (waveConstitutive rhoR cpR csR ER) n)
  let tanConst : ℝ :=
    -(k1 rhoL csL rhoR csR *
        (⟪matVec3 ((2 * lameMu rhoL csL) • HL) n, jS_tan⟫ +
          rhoR * csR * ⟪matVec3 ((2 * lameMu rhoL csL) • HL) n,
            tangentialProj n (diffVec3 vL vR)⟫ +
          rhoL * csL * ⟪jS_tan, wL⟫ +
          rhoR * csR * rhoL * csL * ⟪tangentialProj n (diffVec3 vL vR), wL⟫) +
      k1 rhoR csR rhoL csL *
        (-⟪matVec3 (waveConstitutive rhoR cpR csR HR) n, jS_tan⟫ +
          rhoL * csL * ⟪matVec3 (waveConstitutive rhoR cpR csR HR) n,
            tangentialProj n (diffVec3 vL vR)⟫ +
          rhoR * csR * ⟪jS_tan, wR⟫ -
          rhoL * csL * rhoR * csR * ⟪tangentialProj n (diffVec3 vL vR), wR⟫))
  have hHL_tan_p : ∀ p : ℝ, ∀ z : EuclideanSpace ℝ (Fin 3),
      ⟪matVec3 (waveConstitutive rhoL p csL HL) n, tangentialProj n z⟫ =
        ⟪matVec3 ((2 * lameMu rhoL csL) • HL) n, tangentialProj n z⟫ := fun p z ↦ by
    rw [waveConstitutive_def, isotropicConstitutive_def, matVec3_add_left, matVec3_smul_left,
      matVec3_one, inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
      inner_normal_tangentialProj, mul_zero, zero_add]
  refine (hMain.add_const tanConst).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p ↦ ?_) |>.congr_deriv ?_
  · dsimp only [tanConst, jS_tan]
    rw [eaForwardBoundaryTerm_expand hHL, eaForwardBoundaryTerm_expand hHR]
    dsimp only; rw [k0_swap rhoR cpR rhoL p, hHL_tan_p, hHL_tan_p]
    simp only [jumpTensor3_opposite, jumpTensor3_neg_left, jumpVec3_opposite, jumpVec3_neg_left,
      diffVec3_swap vR vL, k0_def, matVec3_neg_right, inner_neg_left, inner_neg_right,
      inner_sub_right, tangentialProj_neg_normal, tangentialProj_neg, tangentialProj_sub,
      hTan_indep]; ring
  · rw [eaStateSubTermCp_eq hn, eaFaceGradCp_def]
    simp only [jumpTensor3_opposite, jumpVec3_opposite, k0_def, inner_sub_right]
    rw [real_inner_comm n wL, real_inner_comm n wR]; ring

/-- Volume constitutive `c_s`-variation pairing `⟨F_E, (∂_{c_s} C) H⁻⟩` on a shared face. -/
@[expose] noncomputable def eaStateSubTermCs (rhoL cpL csL rhoR cpR csR : ℝ)
    (n : EuclideanSpace ℝ (Fin 3)) (EL ER HL : Matrix (Fin 3) (Fin 3) ℝ)
    (vL vR : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  frobInner (eaForwardVelFlux rhoL cpL csL rhoR cpR csR n (-n) EL ER vL vR)
    ((4 * rhoL * csL) • (HL - Matrix.trace HL • (1 : Matrix (Fin 3) (Fin 3) ℝ)))
theorem eaStateSubTermCs_def :
    @eaStateSubTermCs = fun rhoL cpL csL rhoR cpR csR n EL ER HL vL vR ↦
      frobInner (eaForwardVelFlux rhoL cpL csL rhoR cpR csR n (-n) EL ER vL vR)
        ((4 * rhoL * csL) • (HL - Matrix.trace HL • (1 : Matrix (Fin 3) (Fin 3) ℝ))) := rfl

theorem eaStateSubTermCs_eq {rhoL cpL csL rhoR cpR csR : ℝ}
    {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    (EL ER : Matrix (Fin 3) (Fin 3) ℝ) {HL : Matrix (Fin 3) (Fin 3) ℝ} (hHL : HL.IsSymm)
    (vL vR : EuclideanSpace ℝ (Fin 3)) :
    eaStateSubTermCs rhoL cpL csL rhoR cpR csR n EL ER HL vL vR =
      let jCE := jumpTensor3 (waveConstitutive rhoL cpL csL EL)
        (waveConstitutive rhoR cpR csR ER) n (-n)
      (-k0 rhoL cpL rhoR cpR * (⟪n, jCE⟫ + rhoR * cpR * jumpVec3 vL vR n (-n)) *
          (4 * rhoL * csL * (⟪n, matVec3 HL n⟫ - Matrix.trace HL))) -
        (k1 rhoL csL rhoR csR *
          ⟪tangentialProj n jCE + (rhoR * csR) • tangentialProj n (diffVec3 vL vR),
            (4 * rhoL * csL) • tangentialProj n (matVec3 HL n)⟫) := by
  have hSubSymm : (HL - Matrix.trace HL • (1 : Matrix (Fin 3) (Fin 3) ℝ)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hHL]
  have hNormSq : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  rw [eaStateSubTermCs_def, eaForwardVelFlux_def]
  simp only [frobInner_smul_right, frobInner_add_left, frobInner_smul_left,
    frobInner_outerVec3_self, frobInner_symPart_outerVec3 hSubSymm,
    matVec3_sub_left, matVec3_smul_left, matVec3_one, inner_sub_right, inner_smul_right,
    hNormSq, mul_one]
  have hTan1 : ∀ z : EuclideanSpace ℝ (Fin 3),
      ⟪matVec3 HL n - Matrix.trace HL • n, tangentialProj n z⟫ =
        -⟪tangentialProj n z, tangentialProj n (matVec3 HL n)⟫ := fun z ↦ by
    rw [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
      inner_normal_tangentialProj, mul_zero, sub_zero, real_inner_comm,
      inner_tangentialProj_eq_neg_dot hn]
  simp only [hTan1, inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial]; ring

private lemma hasDerivAt_inner3 {u v : ℝ → EuclideanSpace ℝ (Fin 3)}
    {u' v' : EuclideanSpace ℝ (Fin 3)} {s₀ : ℝ}
    (hu : ∀ i : Fin 3, HasDerivAt (fun s ↦ u s i) (u' i) s₀)
    (hv : ∀ i : Fin 3, HasDerivAt (fun s ↦ v s i) (v' i) s₀) :
    HasDerivAt (fun s ↦ ⟪u s, v s⟫) (⟪u', v s₀⟫ + ⟪u s₀, v'⟫) s₀ := by
  have hsum : HasDerivAt (fun s ↦ u s 0 * v s 0 + u s 1 * v s 1 + u s 2 * v s 2)
      ((u' 0 * v s₀ 0 + u s₀ 0 * v' 0) + (u' 1 * v s₀ 1 + u s₀ 1 * v' 1) +
        (u' 2 * v s₀ 2 + u s₀ 2 * v' 2)) s₀ :=
    (((hu 0).mul (hv 0)).add ((hu 1).mul (hv 1))).add ((hu 2).mul (hv 2))
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ ?_) |>.congr_deriv ?_ <;>
    (simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three]; ring)

private lemma hasDerivAt_tan_cs_flux {rhoL csL rhoR csR : ℝ}
    (hs : rhoL * csL + rhoR * csR ≠ 0) (eT hT aR bR dV_T YL YR : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt
      (fun s ↦ (1 / (rhoL * s + rhoR * csR)) *
        (⟪((2 * rhoL * s ^ 2) • eT - aR) + (rhoR * csR) • dV_T,
            (2 * rhoL * s ^ 2) • hT + (rhoL * s) • YL⟫ +
          ⟪-((2 * rhoL * s ^ 2) • eT - aR) + (rhoL * s) • dV_T, bR - (rhoR * csR) • YR⟫))
      ((-rhoL / (rhoL * csL + rhoR * csR) ^ 2) *
          (⟪((2 * rhoL * csL ^ 2) • eT - aR) + (rhoR * csR) • dV_T,
              (2 * rhoL * csL ^ 2) • hT + (rhoL * csL) • YL⟫ +
            ⟪-((2 * rhoL * csL ^ 2) • eT - aR) + (rhoL * csL) • dV_T, bR - (rhoR * csR) • YR⟫) +
        (1 / (rhoL * csL + rhoR * csR)) *
          ((⟪(4 * rhoL * csL) • eT, (2 * rhoL * csL ^ 2) • hT + (rhoL * csL) • YL⟫ +
              ⟪((2 * rhoL * csL ^ 2) • eT - aR) + (rhoR * csR) • dV_T,
                (4 * rhoL * csL) • hT + rhoL • YL⟫) +
            ⟪-((4 * rhoL * csL) • eT) + rhoL • dV_T, bR - (rhoR * csR) • YR⟫)) csL := by
  have hs2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * csL) csL := by simpa using hasDerivAt_pow 2 csL
  have hs_id : HasDerivAt (fun s : ℝ ↦ rhoL * s) rhoL csL := by
    simpa using (hasDerivAt_id csL).const_mul rhoL
  have hinv_s : HasDerivAt (fun s : ℝ ↦ 1 / (rhoL * s + rhoR * csR))
      (-rhoL / (rhoL * csL + rhoR * csR) ^ 2) csL :=
    (hasDerivAt_const csL (1 : ℝ) |>.div (hs_id.add_const (rhoR * csR)) hs).congr_deriv (by ring)
  have hAL : ∀ i : Fin 3, HasDerivAt (fun s ↦ ((2 * rhoL * s ^ 2) • eT) i)
      (((4 * rhoL * csL) • eT) i) csL := fun i ↦ by
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact ((hs2.const_mul (2 * rhoL)).mul_const _).congr_deriv (by ring)
  have hBL : ∀ i : Fin 3, HasDerivAt (fun s ↦ ((2 * rhoL * s ^ 2) • hT) i)
      (((4 * rhoL * csL) • hT) i) csL := fun i ↦ by
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact ((hs2.const_mul (2 * rhoL)).mul_const _).congr_deriv (by ring)
  have hU1 : ∀ i : Fin 3,
      HasDerivAt (fun s ↦ (((2 * rhoL * s ^ 2) • eT - aR) + (rhoR * csR) • dV_T) i)
        (((4 * rhoL * csL) • eT) i) csL := fun i ↦ ((hAL i).sub_const _).add_const _
  have hV1 : ∀ i : Fin 3, HasDerivAt (fun s ↦ ((2 * rhoL * s ^ 2) • hT + (rhoL * s) • YL) i)
      (((4 * rhoL * csL) • hT + rhoL • YL) i) csL := fun i ↦
    (hBL i).add (hs_id.mul_const (YL i))
  have hU2 : ∀ i : Fin 3,
      HasDerivAt (fun s ↦ (-((2 * rhoL * s ^ 2) • eT - aR) + (rhoL * s) • dV_T) i)
        ((-((4 * rhoL * csL) • eT) + rhoL • dV_T) i) csL := fun i ↦
    ((hAL i).sub_const _).neg.add (hs_id.mul_const (dV_T i))
  have hV2 : ∀ i : Fin 3, HasDerivAt (fun _ : ℝ ↦ (bR - (rhoR * csR) • YR) i)
      ((0 : EuclideanSpace ℝ (Fin 3)) i) csL := fun _ ↦ hasDerivAt_const _ _
  have hSum : HasDerivAt
      (fun s ↦ ⟪((2 * rhoL * s ^ 2) • eT - aR) + (rhoR * csR) • dV_T,
          (2 * rhoL * s ^ 2) • hT + (rhoL * s) • YL⟫ +
        ⟪-((2 * rhoL * s ^ 2) • eT - aR) + (rhoL * s) • dV_T, bR - (rhoR * csR) • YR⟫)
      ((⟪(4 * rhoL * csL) • eT, (2 * rhoL * csL ^ 2) • hT + (rhoL * csL) • YL⟫ +
          ⟪((2 * rhoL * csL ^ 2) • eT - aR) + (rhoR * csR) • dV_T,
            (4 * rhoL * csL) • hT + rhoL • YL⟫) +
        (⟪-((4 * rhoL * csL) • eT) + rhoL • dV_T, bR - (rhoR * csR) • YR⟫ +
          ⟪-((2 * rhoL * csL ^ 2) • eT - aR) + (rhoL * csL) • dV_T, 0⟫)) csL :=
    (hasDerivAt_inner3 hU1 hV1).add (hasDerivAt_inner3 hU2 hV2)
  exact (hinv_s.mul hSum).congr_deriv (by simp only [inner_zero_right, add_zero])

/-- **Exact `c_s`-gradient face derivative theorem** (Eq. (54b), lines 1932–1936)
across both elastic-elastic and elastic-acoustic interfaces! -/
theorem ea_face_deriv_cs {rhoL cpL csL rhoR cpR csR : ℝ}
    (hp : rhoL * cpL + rhoR * cpR ≠ 0) (hs : rhoL * csL + rhoR * csR ≠ 0) (hcsL : csL ≠ 0)
    {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    {EL ER HL HR : Matrix (Fin 3) (Fin 3) ℝ} (hHL : HL.IsSymm) (hHR : HR.IsSymm)
    (vL vR wL wR : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt
      (fun s ↦ -(eaForwardBoundaryTerm rhoL cpL s rhoR cpR csR n (-n) EL ER vL vR HL wL +
        eaForwardBoundaryTerm rhoR cpR csR rhoL cpL s (-n) n ER EL vR vL HR wR))
      (-eaStateSubTermCs rhoL cpL csL rhoR cpR csR n EL ER HL vL vR +
        eaFaceGradCs rhoL cpL csL rhoR cpR csR n (-n) EL ER HL HR vL vR wL wR) csL := by
  have hNormSq : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hk0 := k0_mul_denom hp
  have hNorm_eval : ∀ (s : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ),
      ⟪n, matVec3 (waveConstitutive rhoL cpL s M) n⟫ =
        rhoL * cpL ^ 2 * Matrix.trace M +
          2 * rhoL * s ^ 2 * (⟪n, matVec3 M n⟫ - Matrix.trace M) := fun s M ↦ by
    rw [waveConstitutive_def, isotropicConstitutive_def, lameLambda_def, lameMu_def,
      matVec3_add_left, matVec3_smul_left, matVec3_smul_left, matVec3_one,
      inner_add_right, inner_smul_right, inner_smul_right, hNormSq, mul_one]; ring
  have hs2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * csL) csL := by simpa using hasDerivAt_pow 2 csL
  have ha_norm : HasDerivAt (fun s ↦ ⟪n, matVec3 (waveConstitutive rhoL cpL s EL) n⟫)
      (4 * rhoL * csL * (⟪n, matVec3 EL n⟫ - Matrix.trace EL)) csL := by
    simp_rw [hNorm_eval]
    exact (((hs2.const_mul (2 * rhoL)).mul_const _).const_add _).congr_deriv (by ring)
  have hb_norm : HasDerivAt (fun s ↦ ⟪n, matVec3 (waveConstitutive rhoL cpL s HL) n⟫)
      (4 * rhoL * csL * (⟪n, matVec3 HL n⟫ - Matrix.trace HL)) csL := by
    simp_rw [hNorm_eval]
    exact (((hs2.const_mul (2 * rhoL)).mul_const _).const_add _).congr_deriv (by ring)
  let aR_n := ⟪n, matVec3 (waveConstitutive rhoR cpR csR ER) n⟫
  let bR_n := ⟪n, matVec3 (waveConstitutive rhoR cpR csR HR) n⟫
  let jv := jumpVec3 vL vR n (-n)
  let k₀ := k0 rhoL cpL rhoR cpR
  have hNormalDeriv : HasDerivAt
      (fun s ↦ k₀ * (((⟪n, matVec3 (waveConstitutive rhoL cpL s EL) n⟫ - aR_n) + rhoR * cpR * jv) *
          (⟪n, matVec3 (waveConstitutive rhoL cpL s HL) n⟫ + rhoL * cpL * ⟪n, wL⟫) +
        (-(⟪n, matVec3 (waveConstitutive rhoL cpL s EL) n⟫ - aR_n) + rhoL * cpL * jv) *
          (bR_n - rhoR * cpR * ⟪n, wR⟫)))
      (k₀ * ((⟪n, matVec3 (waveConstitutive rhoL cpL csL EL) n⟫ - aR_n) + rhoR * cpR * jv) *
          (4 * rhoL * csL * (⟪n, matVec3 HL n⟫ - Matrix.trace HL)) +
        4 * k₀ * rhoL * csL * (⟪n, matVec3 EL n⟫ - Matrix.trace EL) *
          ((⟪n, matVec3 (waveConstitutive rhoL cpL csL HL) n⟫ - bR_n) -
            rhoR * cpR * (⟪n, wL⟫ - ⟪n, wR⟫)) +
        4 * rhoL * csL * (⟪n, matVec3 EL n⟫ - Matrix.trace EL) * ⟪n, wL⟫) csL := by
    have h1 := ((ha_norm.sub_const aR_n).add_const (rhoR * cpR * jv)).mul
      (hb_norm.add_const (rhoL * cpL * ⟪n, wL⟫))
    have h2 := ((ha_norm.sub_const aR_n).neg.add_const (rhoL * cpL * jv)).mul_const
      (bR_n - rhoR * cpR * ⟪n, wR⟫)
    refine ((h1.add h2).const_mul k₀).congr_deriv ?_; dsimp only [k₀]
    linear_combination (4 * rhoL * csL * (⟪n, matVec3 EL n⟫ - Matrix.trace EL) * ⟪n, wL⟫) * hk0
  have hTanDeriv := hasDerivAt_tan_cs_flux hs (tangentialProj n (matVec3 EL n))
    (tangentialProj n (matVec3 HL n))
    (tangentialProj n (matVec3 (waveConstitutive rhoR cpR csR ER) n))
    (tangentialProj n (matVec3 (waveConstitutive rhoR cpR csR HR) n))
    (tangentialProj n (diffVec3 vL vR)) (tangentialProj n wL) (tangentialProj n wR)
  have hnhds : ∀ᶠ s in 𝓝 csL, s ≠ 0 := ContinuousAt.eventually_ne continuousAt_id hcsL
  refine (hNormalDeriv.add hTanDeriv).congr_of_eventuallyEq (hnhds.mono fun s hs_ne ↦ ?_)
      |>.congr_deriv ?_
  · simp only [Pi.add_apply]; dsimp only [aR_n, bR_n, jv, k₀]
    rw [eaForwardBoundaryTerm_expand hHL, eaForwardBoundaryTerm_expand hHR]; dsimp only
    have hTan_s : ∀ M : Matrix (Fin 3) (Fin 3) ℝ,
        tangentialProj n (matVec3 (waveConstitutive rhoL cpL s M) n) =
          (2 * rhoL * s ^ 2) • tangentialProj n (matVec3 M n) := fun M ↦ by
      rw [waveConstitutive_def, isotropicConstitutive_def, lameMu_def, matVec3_add_left,
        matVec3_smul_left, matVec3_smul_left, matVec3_one, tangentialProj_add,
        tangentialProj_normal_eq_zero, zero_add, tangentialProj_smul, mul_assoc]
    rw [k0_swap rhoR cpR rhoL cpL]
    simp only [jumpTensor3_opposite, jumpTensor3_neg_left, jumpVec3_opposite, jumpVec3_neg_left,
      diffVec3_def, matVec3_neg_right, inner_neg_left, inner_neg_right, inner_sub_right,
      tangentialProj_neg_normal, tangentialProj_sub, hTan_s, k1_of_ne_zero hs_ne,
      inner_sub_left, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    let h1 := inner_tangentialProj_right_eq_neg_dot hn
    let h2 := inner_tangentialProj_eq_neg_dot hn
    let hSL := matVec3 (waveConstitutive rhoL cpL s HL) n
    let hSR := matVec3 (waveConstitutive rhoR cpR csR HR) n
    let hEL' := matVec3 EL n
    let hER' := matVec3 (waveConstitutive rhoR cpR csR ER) n
    rw [h1 hSL, h1 hSL, h1 hSL, h1 hSL, h2 hEL' wL, h2 hER' wL, h2 vL wL, h2 vR wL,
      h1 hSR, h1 hSR, h1 hSR, h1 hSR, h2 hEL' wR, h2 hER' wR, h2 vL wR, h2 vR wR]
    by_cases hR0 : csR = 0
    · subst hR0
      have hHR0 : tangentialProj n (matVec3 (waveConstitutive rhoR cpR 0 HR) n) = 0 := by
        rw [waveConstitutive_def, lameMu_zero_cs]
        exact tangentialProj_isotropicConstitutive_acoustic _ HR n n (Or.inl rfl)
      simp only [k1_zero_left, zero_mul, mul_zero, zero_smul, sub_zero, add_zero, hHR0,
        inner_zero_right, inner_sub_left, inner_smul_left, inner_add_right,
        inner_smul_right, starRingEnd_apply, star_trivial]
      rw [show tangentialProj n hSL = (2 * rhoL * s ^ 2) • tangentialProj n (matVec3 HL n)
          from hTan_s HL]
      simp only [inner_smul_left, starRingEnd_apply, star_trivial]
      dsimp only [hEL', hER']
      rw [real_inner_comm (tangentialProj n (matVec3 HL n)) (tangentialProj n (matVec3 EL n)),
        real_inner_comm (tangentialProj n (matVec3 HL n))
          (tangentialProj n (matVec3 (waveConstitutive rhoR cpR 0 ER) n))]
      field_simp [hs_ne]; ring
    · have hcomm_inv : 1 / (rhoR * csR + rhoL * s) = 1 / (rhoL * s + rhoR * csR) := by
        rw [add_comm]
      rw [k1_of_ne_zero hR0, hcomm_inv]
      simp only [inner_add_left, inner_sub_left, inner_smul_left, inner_neg_left,
        inner_add_right, inner_smul_right, starRingEnd_apply, star_trivial]
      rw [show tangentialProj n hSL = (2 * rhoL * s ^ 2) • tangentialProj n (matVec3 HL n)
          from hTan_s HL,
        show tangentialProj n hER' = (2 * rhoR * csR ^ 2) • tangentialProj n (matVec3 ER n) from by
          dsimp only [hER']
          rw [waveConstitutive_def, isotropicConstitutive_def, lameMu_def, matVec3_add_left,
            matVec3_smul_left, matVec3_smul_left, matVec3_one, tangentialProj_add,
            tangentialProj_normal_eq_zero, zero_add, tangentialProj_smul, mul_assoc],
        (show tangentialProj n hSR = (2 * rhoR * csR ^ 2) • tangentialProj n (matVec3 HR n) from by
          dsimp only [hSR]
          rw [waveConstitutive_def, isotropicConstitutive_def, lameMu_def, matVec3_add_left,
            matVec3_smul_left, matVec3_smul_left, matVec3_one, tangentialProj_add,
            tangentialProj_normal_eq_zero, zero_add, tangentialProj_smul, mul_assoc])]
      simp only [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
      rw [real_inner_comm (tangentialProj n (matVec3 HL n)) (tangentialProj n hEL'),
        real_inner_comm (tangentialProj n (matVec3 HL n)) (tangentialProj n (matVec3 ER n)),
        real_inner_comm (tangentialProj n (matVec3 HL n)) (tangentialProj n vL),
        real_inner_comm (tangentialProj n (matVec3 HL n)) (tangentialProj n vR),
        real_inner_comm (tangentialProj n (matVec3 HR n)) (tangentialProj n hEL'),
        real_inner_comm (tangentialProj n (matVec3 HR n)) (tangentialProj n (matVec3 ER n)),
        real_inner_comm (tangentialProj n (matVec3 HR n)) (tangentialProj n vL),
        real_inner_comm (tangentialProj n (matVec3 HR n)) (tangentialProj n vR)]
      field_simp [hs_ne]; ring
  · rw [eaStateSubTermCs_eq hn EL ER hHL vL vR, eaFaceGradCs_def]
    dsimp only [aR_n, bR_n, jv, k₀]
    have hTan_csL : ∀ M : Matrix (Fin 3) (Fin 3) ℝ,
        tangentialProj n (matVec3 (waveConstitutive rhoL cpL csL M) n) =
          (2 * rhoL * csL ^ 2) • tangentialProj n (matVec3 M n) := fun M ↦ by
      rw [waveConstitutive_def, isotropicConstitutive_def, lameMu_def, matVec3_add_left,
        matVec3_smul_left, matVec3_smul_left, matVec3_one, tangentialProj_add,
        tangentialProj_normal_eq_zero, zero_add, tangentialProj_smul, mul_assoc]
    have hwL_comb : (⟪n, matVec3 EL n⟫ - Matrix.trace EL) * ⟪n, wL⟫ +
          ⟪tangentialProj n (matVec3 EL n), tangentialProj n wL⟫ =
        ⟪matVec3 (EL - Matrix.trace EL • (1 : Matrix (Fin 3) (Fin 3) ℝ)) n, wL⟫ := by
      rw [tangentialProj_dot_tangentialProj hn (matVec3 EL n) wL, matVec3_sub_left,
        matVec3_smul_left, matVec3_one, inner_sub_left, inner_smul_left, starRingEnd_apply,
        star_trivial, real_inner_comm (matVec3 EL n) n, real_inner_comm wL n]; ring
    rw [k1_of_ne_zero hcsL]
    simp only [jumpTensor3_opposite, jumpVec3_opposite, diffVec3_def, tangentialProj_sub,
      tangentialProj_smul, hTan_csL, inner_add_left, inner_sub_left, inner_neg_left,
      inner_smul_left, inner_add_right, inner_sub_right, inner_smul_right,
      starRingEnd_apply, star_trivial]
    rw [real_inner_comm (tangentialProj n (matVec3 HL n)) (tangentialProj n (matVec3 EL n)),
      real_inner_comm (tangentialProj n (matVec3 HL n))
        (tangentialProj n (matVec3 (waveConstitutive rhoR cpR csR ER) n)),
      real_inner_comm (tangentialProj n (matVec3 HL n)) (tangentialProj n vL),
      real_inner_comm (tangentialProj n (matVec3 HL n)) (tangentialProj n vR)]
    field_simp [hs]
    linear_combination 4 * rhoL * csL * (rhoL * csL + rhoR * csR) ^ 2 * hwL_comb

/-- **Remark `rem8:dgea` (Reduction of `g_p` to the acoustic wave equation, lines 1953–1960)**. -/
theorem ea_gp_sum_reduces_to_acoustic {rho cp : ℝ} (hrho : 0 < rho) (hcp : 0 < cp)
    {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    (EL ER HL HR : Matrix (Fin 3) (Fin 3) ℝ) (vL vR wL wR : EuclideanSpace ℝ (Fin 3)) :
    eaFaceGradCp rho cp 0 rho cp 0 n (-n) EL ER HL HR vL vR wL wR +
      eaFaceGradCp rho cp 0 rho cp 0 (-n) n ER EL HR HL vR vL wR wL =
    (1 / 2 : ℝ) * rho * cp ^ 2 *
        diffScalar (Matrix.trace EL) (Matrix.trace ER) *
        diffScalar (Matrix.trace HL) (Matrix.trace HR) +
      (1 / 2 : ℝ) * rho * jumpVec3 vL vR n (-n) * jumpVec3 wL wR n (-n) +
      2 * rho * cp * ⟪jumpScalar3 (Matrix.trace EL) (Matrix.trace ER) n (-n), meanVec3 wL wR⟫ := by
  have hNormSq : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hWave : ∀ M : Matrix (Fin 3) (Fin 3) ℝ,
      matVec3 (waveConstitutive rho cp 0 M) n = (rho * cp ^ 2 * Matrix.trace M) • n := fun M ↦ by
    simp [waveConstitutive_def, isotropicConstitutive_def, matVec3_smul_left]
  have hpos2 : rho * cp + rho * cp ≠ 0 := by linarith [mul_pos hrho hcp]
  rw [eaFaceGradCp_def]; dsimp only
  simp only [jumpTensor3_opposite, jumpTensor3_neg_left, jumpVec3_opposite, jumpVec3_neg_left,
    jumpScalar3_opposite, diffScalar_apply, meanVec3_def, k0_def, hWave, inner_sub_right,
    inner_add_right, inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial, hNormSq, mul_one]
  rw [real_inner_comm wL n, real_inner_comm wR n]
  field_simp [hpos2]; ring

/-- Exterior traction boundary-face `c_p`-gradient weight `g_p` (Eq. (53b) evaluated at the
exterior ghost states `v⁺ = v⁻`, `w⁺ = w⁻`, continuous `(ρ, c_p, c_s)`). -/
@[expose] noncomputable def eaBdyFaceGradCp (rho cp cs : ℝ)
    (n tBC : EuclideanSpace ℝ (Fin 3)) (EM HM : Matrix (Fin 3) (Fin 3) ℝ)
    (wM : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let jCE := matVec3 (waveConstitutive rho cp cs EM) n +
    eaForwardExteriorTraction rho cp cs n tBC EM
  let jCH := matVec3 (waveConstitutive rho cp cs HM) n + eaAdjExteriorTraction rho cp cs n HM
  let k₀ := k0 rho cp rho cp
  (-k₀ ^ 2 * rho * ⟪n, jCE⟫ * ⟪n, jCH⟫) +
    (2 * k₀ * rho * cp * Matrix.trace EM * ⟪n, jCH⟫) +
    (2 * rho * cp * Matrix.trace EM * ⟪wM, n⟫)

theorem eaBdyFaceGradCp_def (rho cp cs : ℝ)
    (n tBC : EuclideanSpace ℝ (Fin 3)) (EM HM : Matrix (Fin 3) (Fin 3) ℝ)
    (wM : EuclideanSpace ℝ (Fin 3)) :
    eaBdyFaceGradCp rho cp cs n tBC EM HM wM =
      let jCE := matVec3 (waveConstitutive rho cp cs EM) n +
        eaForwardExteriorTraction rho cp cs n tBC EM
      let jCH := matVec3 (waveConstitutive rho cp cs HM) n + eaAdjExteriorTraction rho cp cs n HM
      let k₀ := k0 rho cp rho cp
      (-k₀ ^ 2 * rho * ⟪n, jCE⟫ * ⟪n, jCH⟫) +
        (2 * k₀ * rho * cp * Matrix.trace EM * ⟪n, jCH⟫) +
        (2 * rho * cp * Matrix.trace EM * ⟪wM, n⟫) := rfl

/-- Exterior traction boundary-face constitutive `c_p`-variation pairing
`⟨F_E,bdy, (∂_{c_p} C) H⟩`. -/
@[expose] noncomputable def eaBdyStateSubTermCp (rho cp cs : ℝ)
    (n tBC : EuclideanSpace ℝ (Fin 3)) (EM HM : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  frobInner (eaForwardBdyVelFlux rho cp cs n tBC EM)
    ((2 * rho * cp * Matrix.trace HM) • (1 : Matrix (Fin 3) (Fin 3) ℝ))

theorem eaBdyStateSubTermCp_def (rho cp cs : ℝ)
    (n tBC : EuclideanSpace ℝ (Fin 3)) (EM HM : Matrix (Fin 3) (Fin 3) ℝ) :
    eaBdyStateSubTermCp rho cp cs n tBC EM HM =
      frobInner (eaForwardBdyVelFlux rho cp cs n tBC EM)
        ((2 * rho * cp * Matrix.trace HM) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := rfl

/-- Exterior traction boundary-face `c_s`-gradient weight `g_s` (Eq. (54b) evaluated at the
exterior ghost states `v⁺ = v⁻`, `w⁺ = w⁻`, continuous `(ρ, c_p, c_s)`). -/
@[expose] noncomputable def eaBdyFaceGradCs (rho cp cs : ℝ)
    (n tBC : EuclideanSpace ℝ (Fin 3)) (EM HM : Matrix (Fin 3) (Fin 3) ℝ)
    (wM : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let jCE := matVec3 (waveConstitutive rho cp cs EM) n +
    eaForwardExteriorTraction rho cp cs n tBC EM
  let jCH := matVec3 (waveConstitutive rho cp cs HM) n + eaAdjExteriorTraction rho cp cs n HM
  let k₀ := k0 rho cp rho cp
  let k₁ := k1 rho cs rho cs
  (-k₁ ^ 2 * rho * ⟪tangentialProj n jCE, tangentialProj n jCH⟫) +
    (4 * k₀ * rho * cs * (⟪n, matVec3 EM n⟫ - Matrix.trace EM) * ⟪n, jCH⟫) +
    (4 * k₁ * rho * cs * ⟪tangentialProj n (matVec3 EM n), tangentialProj n jCH⟫) +
    (4 * rho * cs * ⟪matVec3 (EM - Matrix.trace EM • (1 : Matrix (Fin 3) (Fin 3) ℝ)) n, wM⟫)

theorem eaBdyFaceGradCs_def (rho cp cs : ℝ)
    (n tBC : EuclideanSpace ℝ (Fin 3)) (EM HM : Matrix (Fin 3) (Fin 3) ℝ)
    (wM : EuclideanSpace ℝ (Fin 3)) :
    eaBdyFaceGradCs rho cp cs n tBC EM HM wM =
      let jCE := matVec3 (waveConstitutive rho cp cs EM) n +
        eaForwardExteriorTraction rho cp cs n tBC EM
      let jCH := matVec3 (waveConstitutive rho cp cs HM) n + eaAdjExteriorTraction rho cp cs n HM
      let k₀ := k0 rho cp rho cp
      let k₁ := k1 rho cs rho cs
      (-k₁ ^ 2 * rho * ⟪tangentialProj n jCE, tangentialProj n jCH⟫) +
        (4 * k₀ * rho * cs * (⟪n, matVec3 EM n⟫ - Matrix.trace EM) * ⟪n, jCH⟫) +
        (4 * k₁ * rho * cs * ⟪tangentialProj n (matVec3 EM n), tangentialProj n jCH⟫) +
        (4 * rho * cs *
          ⟪matVec3 (EM - Matrix.trace EM • (1 : Matrix (Fin 3) (Fin 3) ℝ)) n, wM⟫) := rfl

/-- Exterior traction boundary-face constitutive `c_s`-variation pairing
`⟨F_E,bdy, (∂_{c_s} C) H⟩`. -/
@[expose] noncomputable def eaBdyStateSubTermCs (rho cp cs : ℝ)
    (n tBC : EuclideanSpace ℝ (Fin 3)) (EM HM : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  frobInner (eaForwardBdyVelFlux rho cp cs n tBC EM)
    ((4 * rho * cs) • (HM - Matrix.trace HM • (1 : Matrix (Fin 3) (Fin 3) ℝ)))

theorem eaBdyStateSubTermCs_def (rho cp cs : ℝ)
    (n tBC : EuclideanSpace ℝ (Fin 3)) (EM HM : Matrix (Fin 3) (Fin 3) ℝ) :
    eaBdyStateSubTermCs rho cp cs n tBC EM HM =
      frobInner (eaForwardBdyVelFlux rho cp cs n tBC EM)
        ((4 * rho * cs) • (HM - Matrix.trace HM • (1 : Matrix (Fin 3) (Fin 3) ℝ))) := rfl

/-- Exact `c_p`-derivative of the exterior traction boundary-face term on `Γ` (Eq. (53b)) on both
elastic (`c_s ≠ 0`) and acoustic (`c_s = 0`) boundary faces. -/
theorem ea_bdy_face_deriv_cp {rho cp cs : ℝ} (hrcp : rho * cp ≠ 0)
    {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) (tBC : EuclideanSpace ℝ (Fin 3))
    {EM HM : Matrix (Fin 3) (Fin 3) ℝ} (hHM : HM.IsSymm) (wM : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun p ↦ -eaForwardExteriorBoundaryTerm rho p cs n tBC EM HM wM)
      (-eaBdyStateSubTermCp rho cp cs n tBC EM HM +
        eaBdyFaceGradCp rho cp cs n tBC EM HM wM) cp := by
  have hNormSq : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hrho : rho ≠ 0 := left_ne_zero_of_mul hrcp
  have hcp : cp ≠ 0 := right_ne_zero_of_mul hrcp
  have h2rcp : rho * cp + rho * cp ≠ 0 := by
    rw [← two_mul]; exact mul_ne_zero two_ne_zero hrcp
  have hNorm_eval : ∀ (p : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ),
      ⟪n, matVec3 (waveConstitutive rho p cs M) n⟫ =
        rho * (p ^ 2 - 2 * cs ^ 2) * Matrix.trace M + 2 * lameMu rho cs * ⟪n, matVec3 M n⟫ :=
    fun p M ↦ by
      rw [waveConstitutive_def, isotropicConstitutive_def, lameLambda_def, matVec3_add_left,
        matVec3_smul_left, matVec3_smul_left, matVec3_one, inner_add_right, inner_smul_right,
        inner_smul_right, hNormSq, mul_one]
  have hp2 : HasDerivAt (fun p : ℝ ↦ p ^ 2) (2 * cp) cp := by simpa using hasDerivAt_pow 2 cp
  have ha : HasDerivAt (fun p ↦ ⟪n, matVec3 (waveConstitutive rho p cs EM) n⟫)
      (2 * rho * cp * Matrix.trace EM) cp := by
    simp_rw [hNorm_eval]
    exact ((((hp2.sub_const (2 * cs ^ 2)).const_mul rho).mul_const (Matrix.trace EM)).add_const
      _).congr_deriv (by ring)
  have hb : HasDerivAt (fun p ↦ ⟪n, matVec3 (waveConstitutive rho p cs HM) n⟫)
      (2 * rho * cp * Matrix.trace HM) cp := by
    simp_rw [hNorm_eval]
    exact ((((hp2.sub_const (2 * cs ^ 2)).const_mul rho).mul_const (Matrix.trace HM)).add_const
      _).congr_deriv (by ring)
  have hinv : HasDerivAt (fun p : ℝ ↦ 1 / (rho * p)) (-rho / (rho * cp) ^ 2) cp := by
    have hp : HasDerivAt (fun p : ℝ ↦ rho * p) rho cp := by
      simpa using (hasDerivAt_id cp).const_mul rho
    exact (hasDerivAt_const cp (1 : ℝ) |>.div hp hrcp).congr_deriv (by ring)
  have hmain : HasDerivAt
      (fun p ↦ (1 / (rho * p)) * ((⟪n, matVec3 (waveConstitutive rho p cs EM) n⟫ - ⟪n, tBC⟫) *
          ⟪n, matVec3 (waveConstitutive rho p cs HM) n⟫) +
        (⟪n, matVec3 (waveConstitutive rho p cs EM) n⟫ - ⟪n, tBC⟫) * ⟪n, wM⟫)
      ((-rho / (rho * cp) ^ 2) * ((⟪n, matVec3 (waveConstitutive rho cp cs EM) n⟫ - ⟪n, tBC⟫) *
          ⟪n, matVec3 (waveConstitutive rho cp cs HM) n⟫) +
        (1 / (rho * cp)) * ((2 * rho * cp * Matrix.trace EM) *
            ⟪n, matVec3 (waveConstitutive rho cp cs HM) n⟫ +
          (⟪n, matVec3 (waveConstitutive rho cp cs EM) n⟫ - ⟪n, tBC⟫) *
            (2 * rho * cp * Matrix.trace HM)) +
        (2 * rho * cp * Matrix.trace EM) * ⟪n, wM⟫) cp :=
    (hinv.fun_mul ((ha.sub_const _).fun_mul hb)).fun_add ((ha.sub_const _).mul_const _)
  have hTan_p : ∀ (p : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ),
      tangentialProj n (matVec3 (waveConstitutive rho p cs M) n) =
        (2 * lameMu rho cs) • tangentialProj n (matVec3 M n) := fun p M ↦ by
    rw [waveConstitutive_def, isotropicConstitutive_def, matVec3_add_left, matVec3_smul_left,
      matVec3_smul_left, matVec3_one, tangentialProj_add, tangentialProj_normal_eq_zero, zero_add,
      tangentialProj_smul]
  have hHM_tan : ∀ (p : ℝ) (z : EuclideanSpace ℝ (Fin 3)),
      ⟪matVec3 (waveConstitutive rho p cs HM) n, tangentialProj n z⟫ =
        ⟪matVec3 ((2 * lameMu rho cs) • HM) n, tangentialProj n z⟫ := fun p z ↦ by
    rw [waveConstitutive_def, isotropicConstitutive_def, matVec3_add_left, matVec3_smul_left,
      matVec3_one, inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
      inner_normal_tangentialProj, mul_zero, zero_add]
  let tanC : ℝ := if cs = 0 then 0 else
    -(k1 rho cs rho cs * (2 * ⟪matVec3 ((2 * lameMu rho cs) • HM) n,
        (2 * lameMu rho cs) • tangentialProj n (matVec3 EM n) - tangentialProj n tBC⟫) +
      k1 rho cs rho cs * rho * cs * (2 * ⟪(2 * lameMu rho cs) • tangentialProj n (matVec3 EM n) -
        tangentialProj n tBC, wM⟫))
  have hnhds : ∀ᶠ p in 𝓝 cp, rho * p ≠ 0 :=
    ContinuousAt.eventually_ne (continuousAt_const.mul continuousAt_id) hrcp
  refine (hmain.add_const tanC).congr_of_eventuallyEq (hnhds.mono fun p hp0 ↦ ?_) |>.congr_deriv ?_
  · have hSH := waveConstitutive_isSymm rho p cs hHM
    have hp_ne : p ≠ 0 := right_ne_zero_of_mul hp0
    have h2p : rho * p + rho * p ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero hp0
    simp only [eaForwardExteriorBoundaryTerm_def, eaForwardBdyVelFlux_def,
      eaForwardBdyStressFlux_def, eaForwardExteriorTraction_def]
    dsimp only [tanC]
    by_cases hcs : cs = 0
    · subst hcs
      simp only [↓reduceIte, k0_def, k1_zero_left, zero_mul, zero_smul, add_zero,
        frobInner_smul_left, frobInner_outerVec3_self, inner_add_right, inner_sub_right,
        inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, hNormSq, mul_one]
      field_simp [hrho, hp_ne, hp0, h2p]; ring
    · simp only [hcs, ↓reduceIte, k0_def, frobInner_add_left, frobInner_smul_left,
        frobInner_outerVec3_self, frobInner_symPart_outerVec3 hSH, inner_add_left, inner_add_right,
        inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, tangentialProj_add,
        tangentialProj_smul, hTan_p, hHM_tan, inner_sub_right, inner_sub_left]
      field_simp [hrho, hp_ne, hp0, h2p]; ring
  · have hTan1 : ∀ z : EuclideanSpace ℝ (Fin 3),
        frobInner (symPart (outerVec3 n (tangentialProj n z))) 1 = 0 := fun z ↦ by
      rw [frobInner_symPart_outerVec3 Matrix.isSymm_one, matVec3_one, inner_normal_tangentialProj]
    simp only [eaBdyStateSubTermCp_def, eaBdyFaceGradCp_def, eaForwardBdyVelFlux_def,
      eaForwardExteriorTraction_def, eaAdjExteriorTraction_def]
    by_cases hcs : cs = 0
    · subst hcs
      simp only [↓reduceIte, k0_def, k1_zero_left, zero_smul, add_zero, frobInner_smul_right,
        frobInner_smul_left, frobInner_outerVec3_self_one hn, inner_add_right, inner_sub_right,
        inner_neg_right, inner_smul_right, hNormSq, mul_one]
      rw [real_inner_comm wM n]; field_simp [hrho, hcp, hrcp, h2rcp]; ring
    · simp only [hcs, ↓reduceIte, k0_def, frobInner_smul_right, frobInner_add_left,
        frobInner_smul_left, frobInner_outerVec3_self_one hn, hTan1, mul_one, mul_zero, add_zero,
        inner_add_right, inner_smul_right]
      rw [real_inner_comm wM n]; field_simp [hrho, hcp, hrcp, h2rcp]; ring

/-- Exact `c_s`-derivative of the exterior traction boundary-face term on `Γ` (Eq. (54b)) on an
elastic (`c_s ≠ 0`) boundary face. -/
theorem ea_bdy_face_deriv_cs {rho cp cs : ℝ} (hrcp : rho * cp ≠ 0) (hrcs : rho * cs ≠ 0)
    (hcs : cs ≠ 0) {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) (tBC : EuclideanSpace ℝ (Fin 3))
    {EM HM : Matrix (Fin 3) (Fin 3) ℝ} (hHM : HM.IsSymm) (wM : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun s ↦ -eaForwardExteriorBoundaryTerm rho cp s n tBC EM HM wM)
      (-eaBdyStateSubTermCs rho cp cs n tBC EM HM +
        eaBdyFaceGradCs rho cp cs n tBC EM HM wM) cs := by
  have hNormSq : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hrho : rho ≠ 0 := left_ne_zero_of_mul hrcp
  have hcp : cp ≠ 0 := right_ne_zero_of_mul hrcp
  have h2rcp : rho * cp + rho * cp ≠ 0 := by
    rw [← two_mul]; exact mul_ne_zero two_ne_zero hrcp
  have h2rcs : rho * cs + rho * cs ≠ 0 := by
    rw [← two_mul]; exact mul_ne_zero two_ne_zero hrcs
  have hNorm_eval : ∀ (s : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ),
      ⟪n, matVec3 (waveConstitutive rho cp s M) n⟫ =
        rho * cp ^ 2 * Matrix.trace M + 2 * rho * s ^ 2 * (⟪n, matVec3 M n⟫ - Matrix.trace M) :=
    fun s M ↦ by
      rw [waveConstitutive_def, isotropicConstitutive_def, lameLambda_def, lameMu_def,
        matVec3_add_left, matVec3_smul_left, matVec3_smul_left, matVec3_one,
        inner_add_right, inner_smul_right, inner_smul_right, hNormSq, mul_one]; ring
  have hTan_s : ∀ (s : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ),
      tangentialProj n (matVec3 (waveConstitutive rho cp s M) n) =
        (2 * rho * s ^ 2) • tangentialProj n (matVec3 M n) := fun s M ↦ by
    rw [waveConstitutive_def, isotropicConstitutive_def, lameMu_def, matVec3_add_left,
      matVec3_smul_left, matVec3_smul_left, matVec3_one, tangentialProj_add,
      tangentialProj_normal_eq_zero, zero_add, tangentialProj_smul, mul_assoc]
  have hs2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * cs) cs := by simpa using hasDerivAt_pow 2 cs
  have haN : HasDerivAt (fun s ↦ ⟪n, matVec3 (waveConstitutive rho cp s EM) n⟫)
      (4 * rho * cs * (⟪n, matVec3 EM n⟫ - Matrix.trace EM)) cs := by
    simp_rw [hNorm_eval]
    exact (((hs2.const_mul (2 * rho)).mul_const _).const_add _).congr_deriv (by ring)
  have hbN : HasDerivAt (fun s ↦ ⟪n, matVec3 (waveConstitutive rho cp s HM) n⟫)
      (4 * rho * cs * (⟪n, matVec3 HM n⟫ - Matrix.trace HM)) cs := by
    simp_rw [hNorm_eval]
    exact (((hs2.const_mul (2 * rho)).mul_const _).const_add _).congr_deriv (by ring)
  have hNormD : HasDerivAt
      (fun s ↦ (1 / (rho * cp)) * ((⟪n, matVec3 (waveConstitutive rho cp s EM) n⟫ - ⟪n, tBC⟫) *
          ⟪n, matVec3 (waveConstitutive rho cp s HM) n⟫) +
        (⟪n, matVec3 (waveConstitutive rho cp s EM) n⟫ - ⟪n, tBC⟫) * ⟪n, wM⟫)
      ((1 / (rho * cp)) * ((4 * rho * cs * (⟪n, matVec3 EM n⟫ - Matrix.trace EM)) *
            ⟪n, matVec3 (waveConstitutive rho cp cs HM) n⟫ +
          (⟪n, matVec3 (waveConstitutive rho cp cs EM) n⟫ - ⟪n, tBC⟫) *
            (4 * rho * cs * (⟪n, matVec3 HM n⟫ - Matrix.trace HM))) +
        (4 * rho * cs * (⟪n, matVec3 EM n⟫ - Matrix.trace EM)) * ⟪n, wM⟫) cs :=
    (((haN.sub_const _).fun_mul hbN).const_mul _).fun_add ((haN.sub_const _).mul_const _)
  let eT := tangentialProj n (matVec3 EM n)
  let hT := tangentialProj n (matVec3 HM n)
  let tT := tangentialProj n tBC
  let wT := tangentialProj n wM
  have hinv_s : HasDerivAt (fun s : ℝ ↦ 1 / (rho * s)) (-rho / (rho * cs) ^ 2) cs := by
    have hs1 : HasDerivAt (fun s : ℝ ↦ rho * s) rho cs := by
      simpa using (hasDerivAt_id cs).const_mul rho
    exact (hasDerivAt_const cs (1 : ℝ) |>.div hs1 hrcs).congr_deriv (by ring)
  have hET_d : ∀ i : Fin 3, HasDerivAt (fun s ↦ ((2 * rho * s ^ 2) • eT - tT) i)
      (((4 * rho * cs) • eT) i) cs := fun i ↦ by
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    exact (((hs2.const_mul (2 * rho)).mul_const _).sub_const _).congr_deriv (by ring)
  have hHT_d : ∀ i : Fin 3, HasDerivAt (fun s ↦ ((2 * rho * s ^ 2) • hT) i)
      (((4 * rho * cs) • hT) i) cs := fun i ↦ by
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact ((hs2.const_mul (2 * rho)).mul_const _).congr_deriv (by ring)
  have hWT_d : ∀ i : Fin 3, HasDerivAt (fun _ : ℝ ↦ wT i) ((0 : EuclideanSpace ℝ (Fin 3)) i) cs :=
    fun _ ↦ hasDerivAt_const _ _
  have hTanD : HasDerivAt
      (fun s ↦ (1 / (rho * s)) * ⟪(2 * rho * s ^ 2) • eT - tT, (2 * rho * s ^ 2) • hT⟫ +
        ⟪(2 * rho * s ^ 2) • eT - tT, wT⟫)
      ((-rho / (rho * cs) ^ 2) * ⟪(2 * rho * cs ^ 2) • eT - tT, (2 * rho * cs ^ 2) • hT⟫ +
        (1 / (rho * cs)) * (⟪(4 * rho * cs) • eT, (2 * rho * cs ^ 2) • hT⟫ +
          ⟪(2 * rho * cs ^ 2) • eT - tT, (4 * rho * cs) • hT⟫) +
        (⟪(4 * rho * cs) • eT, wT⟫ + ⟪(2 * rho * cs ^ 2) • eT - tT, 0⟫)) cs :=
    (hinv_s.fun_mul (hasDerivAt_inner3 hET_d hHT_d)).fun_add (hasDerivAt_inner3 hET_d hWT_d)
  have hnhds : ∀ᶠ s in 𝓝 cs, s ≠ 0 ∧ rho * s ≠ 0 :=
    (ContinuousAt.eventually_ne continuousAt_id hcs).and
      (ContinuousAt.eventually_ne (continuousAt_const.mul continuousAt_id) hrcs)
  refine (hNormD.fun_add hTanD).congr_of_eventuallyEq (hnhds.mono fun s ⟨hs0, hrs0⟩ ↦ ?_)
      |>.congr_deriv ?_
  · have hSH := waveConstitutive_isSymm rho cp s hHM
    have h2s : rho * s + rho * s ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero hrs0
    simp only [eaForwardExteriorBoundaryTerm_def, eaForwardBdyVelFlux_def,
      eaForwardBdyStressFlux_def, eaForwardExteriorTraction_def]
    simp only [hs0, ↓reduceIte, k0_def, k1_of_ne_zero hs0, frobInner_add_left, frobInner_smul_left,
      frobInner_outerVec3_self, frobInner_symPart_outerVec3 hSH, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, tangentialProj_add,
      tangentialProj_smul, hTan_s]
    have h1 := inner_tangentialProj_right_eq_neg_dot hn
    have h2 := inner_tangentialProj_eq_neg_dot hn
    rw [h1 (matVec3 (waveConstitutive rho cp s HM) n) (matVec3 EM n),
      h1 (matVec3 (waveConstitutive rho cp s HM) n) tBC,
      h2 (matVec3 EM n) wM, h2 tBC wM, hTan_s s HM]
    simp only [eT, hT, tT, wT, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial]
    rw [real_inner_comm (tangentialProj n (matVec3 HM n)) (tangentialProj n (matVec3 EM n)),
      real_inner_comm (tangentialProj n (matVec3 HM n)) (tangentialProj n tBC)]
    field_simp [hrho, hcp, hs0, hrcp, h2rcp, hrs0, h2s]; ring
  · have hSubSymm : (HM - Matrix.trace HM • (1 : Matrix (Fin 3) (Fin 3) ℝ)).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hHM]
    have hTanH : ∀ z : EuclideanSpace ℝ (Fin 3),
        ⟪matVec3 HM n - Matrix.trace HM • n, tangentialProj n z⟫ =
          -⟪tangentialProj n z, tangentialProj n (matVec3 HM n)⟫ := fun z ↦ by
      rw [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
        inner_normal_tangentialProj, mul_zero, sub_zero, real_inner_comm,
        inner_tangentialProj_eq_neg_dot hn]
    simp only [eaBdyStateSubTermCs_def, eaBdyFaceGradCs_def, eaForwardBdyVelFlux_def,
      eaForwardExteriorTraction_def, eaAdjExteriorTraction_def]
    simp only [hcs, ↓reduceIte, k0_def, k1_of_ne_zero hcs, frobInner_smul_right, frobInner_add_left,
      frobInner_smul_left, frobInner_outerVec3_self, frobInner_symPart_outerVec3 hSubSymm,
      matVec3_sub_left, matVec3_smul_left, matVec3_one, tangentialProj_add, tangentialProj_smul,
      hTan_s, hTanH, eT, hT, tT, wT, inner_zero_right, add_zero, inner_add_left, inner_sub_left,
      inner_smul_left, inner_add_right, inner_sub_right, inner_smul_right, starRingEnd_apply,
      star_trivial, hNormSq, mul_one]
    rw [tangentialProj_dot_tangentialProj hn (matVec3 EM n) wM,
      real_inner_comm (matVec3 EM n) n, real_inner_comm wM n]
    field_simp [hrho, hcp, hcs, hrcp, h2rcp, hrcs, h2rcs]; ring

/-- Two-sided directional `c_p`-derivative across a shared interior face allowing discontinuous
`c_p` and discontinuous perturbations `(ctL, ctR)` (Eq. (53a)–(53b), lines 1942–1950). -/
theorem ea_face_deriv_cp_two_sided {rhoL cpL csL rhoR cpR csR ctL ctR : ℝ}
    (hp : rhoL * cpL + rhoR * cpR ≠ 0) {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    {EL ER HL HR : Matrix (Fin 3) (Fin 3) ℝ} (hHL : HL.IsSymm) (hHR : HR.IsSymm)
    (vL vR wL wR : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt
      (fun s : ℝ ↦
        -(eaForwardBoundaryTerm rhoL (cpL + s * ctL) csL rhoR (cpR + s * ctR) csR n (-n)
            EL ER vL vR HL wL +
          eaForwardBoundaryTerm rhoR (cpR + s * ctR) csR rhoL (cpL + s * ctL) csL (-n) n
            ER EL vR vL HR wR))
      (ctL * (-eaStateSubTermCp rhoL cpL csL rhoR cpR csR n EL ER HL vL vR +
          eaFaceGradCp rhoL cpL csL rhoR cpR csR n (-n) EL ER HL HR vL vR wL wR) +
        ctR * (-eaStateSubTermCp rhoR cpR csR rhoL cpL csL (-n) ER EL HR vR vL +
          eaFaceGradCp rhoR cpR csR rhoL cpL csL (-n) n ER EL HR HL vR vL wR wL)) 0 := by
  have hNormSq : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hNegNorm : ‖-n‖ = 1 := by rw [norm_neg, hn]
  have hNorm_eval : ∀ (r c s' : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ),
      ⟪n, matVec3 (waveConstitutive r c s' M) n⟫ =
        r * (c ^ 2 - 2 * s' ^ 2) * Matrix.trace M + 2 * lameMu r s' * ⟪n, matVec3 M n⟫ :=
    fun r c s' M ↦ by
      rw [waveConstitutive_def, isotropicConstitutive_def, lameLambda_def, matVec3_add_left,
        matVec3_smul_left, matVec3_smul_left, matVec3_one, inner_add_right, inner_smul_right,
        inner_smul_right, hNormSq, mul_one]
  have hTan_p : ∀ (r c s' : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ),
      tangentialProj n (matVec3 (waveConstitutive r c s' M) n) =
        (2 * lameMu r s') • tangentialProj n (matVec3 M n) := fun r c s' M ↦ by
    rw [waveConstitutive_def, isotropicConstitutive_def, matVec3_add_left, matVec3_smul_left,
      matVec3_smul_left, matVec3_one, tangentialProj_add, tangentialProj_normal_eq_zero, zero_add,
      tangentialProj_smul]
  have hH_tan : ∀ (r c s' : ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) (z : EuclideanSpace ℝ (Fin 3)),
      ⟪matVec3 (waveConstitutive r c s' H) n, tangentialProj n z⟫ =
        ⟪matVec3 ((2 * lameMu r s') • H) n, tangentialProj n z⟫ := fun r c s' H z ↦ by
    rw [waveConstitutive_def, isotropicConstitutive_def, matVec3_add_left, matVec3_smul_left,
      matVec3_one, inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
      inner_normal_tangentialProj, mul_zero, zero_add]
  have hLineL : HasDerivAt (fun s : ℝ ↦ cpL + s * ctL) ctL 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ctL).const_add cpL
  have hLineR : HasDerivAt (fun s : ℝ ↦ cpR + s * ctR) ctR 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ctR).const_add cpR
  have hzL : HasDerivAt (fun s : ℝ ↦ rhoL * (cpL + s * ctL)) (rhoL * ctL) 0 :=
    hLineL.const_mul rhoL
  have hzR : HasDerivAt (fun s : ℝ ↦ rhoR * (cpR + s * ctR)) (rhoR * ctR) 0 :=
    hLineR.const_mul rhoR
  have hinv : HasDerivAt (fun s : ℝ ↦ 1 / (rhoL * (cpL + s * ctL) + rhoR * (cpR + s * ctR)))
      (-(rhoL * ctL + rhoR * ctR) / (rhoL * cpL + rhoR * cpR) ^ 2) 0 := by
    have hsum := hzL.fun_add hzR
    have h0 : rhoL * (cpL + 0 * ctL) + rhoR * (cpR + 0 * ctR) ≠ 0 := by simpa using hp
    exact (hasDerivAt_const (0 : ℝ) (1 : ℝ) |>.fun_div hsum h0).congr_deriv (by ring)
  have hSq : ∀ (c ct : ℝ), HasDerivAt (fun s : ℝ ↦ (c + s * ct) ^ 2) (2 * c * ct) 0 := fun c ct ↦ by
    have hL : HasDerivAt (fun s : ℝ ↦ c + s * ct) ct 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ct).const_add c
    exact (hL.pow 2).congr_deriv (by ring)
  have haL : HasDerivAt (fun s ↦ ⟪n, matVec3 (waveConstitutive rhoL (cpL + s * ctL) csL EL) n⟫)
      (2 * rhoL * cpL * ctL * Matrix.trace EL) 0 := by
    simp_rw [hNorm_eval]
    exact (((((hSq cpL ctL).sub_const (2 * csL ^ 2)).const_mul rhoL).mul_const _).add_const
      _).congr_deriv (by ring)
  have haR : HasDerivAt (fun s ↦ ⟪n, matVec3 (waveConstitutive rhoR (cpR + s * ctR) csR ER) n⟫)
      (2 * rhoR * cpR * ctR * Matrix.trace ER) 0 := by
    simp_rw [hNorm_eval]
    exact (((((hSq cpR ctR).sub_const (2 * csR ^ 2)).const_mul rhoR).mul_const _).add_const
      _).congr_deriv (by ring)
  have hbL : HasDerivAt (fun s ↦ ⟪n, matVec3 (waveConstitutive rhoL (cpL + s * ctL) csL HL) n⟫)
      (2 * rhoL * cpL * ctL * Matrix.trace HL) 0 := by
    simp_rw [hNorm_eval]
    exact (((((hSq cpL ctL).sub_const (2 * csL ^ 2)).const_mul rhoL).mul_const _).add_const
      _).congr_deriv (by ring)
  have hbR : HasDerivAt (fun s ↦ ⟪n, matVec3 (waveConstitutive rhoR (cpR + s * ctR) csR HR) n⟫)
      (2 * rhoR * cpR * ctR * Matrix.trace HR) 0 := by
    simp_rw [hNorm_eval]
    exact (((((hSq cpR ctR).sub_const (2 * csR ^ 2)).const_mul rhoR).mul_const _).add_const
      _).congr_deriv (by ring)
  let jv := jumpVec3 vL vR n (-n)
  have hT1 := ((haL.fun_sub haR).fun_add (hzR.mul_const jv)).fun_mul
    (hbL.fun_add (hzL.mul_const ⟪n, wL⟫))
  have hT2 := ((haL.fun_sub haR).fun_neg.fun_add (hzL.mul_const jv)).fun_mul
    (hbR.fun_sub (hzR.mul_const ⟪n, wR⟫))
  have hMain := hinv.fun_mul (hT1.fun_add hT2)
  let jS_tan := (2 * lameMu rhoL csL) • tangentialProj n (matVec3 EL n) -
    (2 * lameMu rhoR csR) • tangentialProj n (matVec3 ER n)
  let tanConst : ℝ :=
    -(k1 rhoL csL rhoR csR *
        (⟪matVec3 ((2 * lameMu rhoL csL) • HL) n, jS_tan⟫ +
          rhoR * csR * ⟪matVec3 ((2 * lameMu rhoL csL) • HL) n,
            tangentialProj n (diffVec3 vL vR)⟫ +
          rhoL * csL * ⟪jS_tan, wL⟫ +
          rhoR * csR * rhoL * csL * ⟪tangentialProj n (diffVec3 vL vR), wL⟫) +
      k1 rhoR csR rhoL csL *
        (-⟪matVec3 ((2 * lameMu rhoR csR) • HR) n, jS_tan⟫ +
          rhoL * csL * ⟪matVec3 ((2 * lameMu rhoR csR) • HR) n,
            tangentialProj n (diffVec3 vL vR)⟫ +
          rhoR * csR * ⟪jS_tan, wR⟫ -
          rhoL * csL * rhoR * csR * ⟪tangentialProj n (diffVec3 vL vR), wR⟫))
  refine (hMain.add_const tanConst).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
  · dsimp only [tanConst, jS_tan, jv]
    rw [eaForwardBoundaryTerm_expand hHL, eaForwardBoundaryTerm_expand hHR]
    dsimp only; rw [k0_swap rhoL (cpL + s * ctL) rhoR (cpR + s * ctR)]
    simp only [jumpTensor3_opposite, jumpTensor3_neg_left, jumpVec3_opposite, jumpVec3_neg_left,
      diffVec3_def, k0_def, matVec3_neg_right, inner_neg_left, inner_neg_right,
      inner_sub_left, inner_sub_right, inner_smul_right, tangentialProj_neg_normal,
      tangentialProj_sub, hTan_p, hH_tan]; ring
  · rw [eaStateSubTermCp_eq hn, eaStateSubTermCp_eq hNegNorm, eaFaceGradCp_def]
    dsimp only [jv]
    simp only [neg_neg, jumpTensor3_def, jumpVec3_def, k0_def, matVec3_neg_right,
      inner_add_right, inner_neg_left, inner_neg_right, zero_mul, add_zero]
    rw [real_inner_comm wL n, real_inner_comm wR n]
    have hpr : rhoR * cpR + rhoL * cpL = rhoL * cpL + rhoR * cpR := add_comm _ _
    rw [hpr]; field_simp [hp]; ring

/-- Two-sided directional `c_s`-derivative across a shared interior face allowing discontinuous
`c_s` and perturbations `(ctL, ctR)` vanishing on acoustic sides (`c_s = 0 → c̃_s = 0`,
Eq. (54a)–(54b), lines 1942–1950). -/
theorem ea_face_deriv_cs_two_sided {rhoL cpL csL rhoR cpR csR ctL ctR : ℝ}
    (hp : rhoL * cpL + rhoR * cpR ≠ 0)
    (hs_el : (csL ≠ 0 ∨ csR ≠ 0) → rhoL * csL + rhoR * csR ≠ 0)
    (hAcL : csL = 0 → ctL = 0) (hAcR : csR = 0 → ctR = 0)
    {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    {EL ER HL HR : Matrix (Fin 3) (Fin 3) ℝ} (hHL : HL.IsSymm) (hHR : HR.IsSymm)
    (vL vR wL wR : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt
      (fun s : ℝ ↦
        -(eaForwardBoundaryTerm rhoL cpL (csL + s * ctL) rhoR cpR (csR + s * ctR) n (-n)
            EL ER vL vR HL wL +
          eaForwardBoundaryTerm rhoR cpR (csR + s * ctR) rhoL cpL (csL + s * ctL) (-n) n
            ER EL vR vL HR wR))
      (ctL * (-eaStateSubTermCs rhoL cpL csL rhoR cpR csR n EL ER HL vL vR +
          eaFaceGradCs rhoL cpL csL rhoR cpR csR n (-n) EL ER HL HR vL vR wL wR) +
        ctR * (-eaStateSubTermCs rhoR cpR csR rhoL cpL csL (-n) ER EL HR vR vL +
          eaFaceGradCs rhoR cpR csR rhoL cpL csL (-n) n ER EL HR HL vR vL wR wL)) 0 := by
  have hNegNorm : ‖-n‖ = 1 := by rw [norm_neg, hn]
  by_cases hL0 : csL = 0
  · have hctL : ctL = 0 := hAcL hL0
    by_cases hR0 : csR = 0
    · have hctR : ctR = 0 := hAcR hR0
      simp only [hctL, hctR, mul_zero, add_zero, zero_mul]
      exact hasDerivAt_const (0 : ℝ) _
    · have hLineR : HasDerivAt (fun s : ℝ ↦ csR + s * ctR) ctR 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ctR).const_add csR
      have hpr : rhoR * cpR + rhoL * cpL ≠ 0 := by rwa [add_comm]
      have hsr : rhoR * csR + rhoL * csL ≠ 0 := by
        rw [add_comm]; exact hs_el (Or.inr hR0)
      have hBase := ea_face_deriv_cs (EL := ER) (ER := EL) hpr hsr hR0 hNegNorm hHR hHL vR vL wR wL
      have hComp := (by simpa using hBase : HasDerivAt _ _ (csR + 0 * ctR)).comp (0 : ℝ) hLineR
      simp only [hctL, mul_zero, add_zero, zero_mul, zero_add] at hComp ⊢
      refine (hComp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv
        (by ring)
      dsimp only [Function.comp_def]; ring
  · by_cases hR0 : csR = 0
    · have hctR : ctR = 0 := hAcR hR0
      have hLineL : HasDerivAt (fun s : ℝ ↦ csL + s * ctL) ctL 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ctL).const_add csL
      have hBase := ea_face_deriv_cs (EL := EL) (ER := ER) hp (hs_el (Or.inl hL0)) hL0 hn hHL hHR
        vL vR wL wR
      have hComp := (by simpa using hBase : HasDerivAt _ _ (csL + 0 * ctL)).comp (0 : ℝ) hLineL
      simp only [hctR, mul_zero, add_zero, zero_mul] at hComp ⊢
      exact (hComp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
        dsimp only [Function.comp_def]; ring)).congr_deriv (by ring)
    · have hs : rhoL * csL + rhoR * csR ≠ 0 := hs_el (Or.inl hL0)
      have hNormSq : ⟪n, n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
      have hNorm_eval : ∀ (r c s' : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ),
          ⟪n, matVec3 (waveConstitutive r c s' M) n⟫ =
            r * c ^ 2 * Matrix.trace M + 2 * r * s' ^ 2 * (⟪n, matVec3 M n⟫ - Matrix.trace M) :=
        fun r c s' M ↦ by
          rw [waveConstitutive_def, isotropicConstitutive_def, lameLambda_def, lameMu_def,
            matVec3_add_left, matVec3_smul_left, matVec3_smul_left, matVec3_one,
            inner_add_right, inner_smul_right, inner_smul_right, hNormSq, mul_one]; ring
      have hTan_s : ∀ (r c s' : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ),
          tangentialProj n (matVec3 (waveConstitutive r c s' M) n) =
            (2 * r * s' ^ 2) • tangentialProj n (matVec3 M n) := fun r c s' M ↦ by
        rw [waveConstitutive_def, isotropicConstitutive_def, lameMu_def, matVec3_add_left,
          matVec3_smul_left, matVec3_smul_left, matVec3_one, tangentialProj_add,
          tangentialProj_normal_eq_zero, zero_add, tangentialProj_smul, mul_assoc]
      have hSq : ∀ (c ct : ℝ), HasDerivAt (fun s : ℝ ↦ (c + s * ct) ^ 2) (2 * c * ct) 0 :=
        fun c ct ↦ by
          have hL : HasDerivAt (fun s : ℝ ↦ c + s * ct) ct 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ct).const_add c
          exact (hL.pow 2).congr_deriv (by ring)
      have haL : HasDerivAt (fun s ↦ ⟪n, matVec3 (waveConstitutive rhoL cpL (csL + s * ctL) EL) n⟫)
          (4 * rhoL * csL * ctL * (⟪n, matVec3 EL n⟫ - Matrix.trace EL)) 0 := by
        simp_rw [hNorm_eval]
        exact ((((hSq csL ctL).const_mul (2 * rhoL)).mul_const _).const_add _).congr_deriv (by ring)
      have haR : HasDerivAt (fun s ↦ ⟪n, matVec3 (waveConstitutive rhoR cpR (csR + s * ctR) ER) n⟫)
          (4 * rhoR * csR * ctR * (⟪n, matVec3 ER n⟫ - Matrix.trace ER)) 0 := by
        simp_rw [hNorm_eval]
        exact ((((hSq csR ctR).const_mul (2 * rhoR)).mul_const _).const_add _).congr_deriv (by ring)
      have hbL : HasDerivAt (fun s ↦ ⟪n, matVec3 (waveConstitutive rhoL cpL (csL + s * ctL) HL) n⟫)
          (4 * rhoL * csL * ctL * (⟪n, matVec3 HL n⟫ - Matrix.trace HL)) 0 := by
        simp_rw [hNorm_eval]
        exact ((((hSq csL ctL).const_mul (2 * rhoL)).mul_const _).const_add _).congr_deriv (by ring)
      have hbR : HasDerivAt (fun s ↦ ⟪n, matVec3 (waveConstitutive rhoR cpR (csR + s * ctR) HR) n⟫)
          (4 * rhoR * csR * ctR * (⟪n, matVec3 HR n⟫ - Matrix.trace HR)) 0 := by
        simp_rw [hNorm_eval]
        exact ((((hSq csR ctR).const_mul (2 * rhoR)).mul_const _).const_add _).congr_deriv (by ring)
      let jv := jumpVec3 vL vR n (-n)
      let k₀ := k0 rhoL cpL rhoR cpR
      have hNormD := ((((haL.fun_sub haR).add_const (rhoR * cpR * jv)).fun_mul
          (hbL.add_const (rhoL * cpL * ⟪n, wL⟫))).fun_add
        (((haL.fun_sub haR).fun_neg.add_const (rhoL * cpL * jv)).fun_mul
          (hbR.sub_const (rhoR * cpR * ⟪n, wR⟫)))).const_mul k₀
      have hzL : HasDerivAt (fun s : ℝ ↦ rhoL * (csL + s * ctL)) (rhoL * ctL) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).mul_const ctL).const_add csL).const_mul rhoL
      have hzR : HasDerivAt (fun s : ℝ ↦ rhoR * (csR + s * ctR)) (rhoR * ctR) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).mul_const ctR).const_add csR).const_mul rhoR
      have hinvS : HasDerivAt
          (fun s : ℝ ↦ 1 / (rhoL * (csL + s * ctL) + rhoR * (csR + s * ctR)))
          (-(rhoL * ctL + rhoR * ctR) / (rhoL * csL + rhoR * csR) ^ 2) 0 := by
        have h0 : rhoL * (csL + 0 * ctL) + rhoR * (csR + 0 * ctR) ≠ 0 := by simpa using hs
        exact (hasDerivAt_const (0 : ℝ) (1 : ℝ) |>.fun_div (hzL.fun_add hzR) h0).congr_deriv
          (by ring)
      let eLT := tangentialProj n (matVec3 EL n)
      let eRT := tangentialProj n (matVec3 ER n)
      let hLT := tangentialProj n (matVec3 HL n)
      let hRT := tangentialProj n (matVec3 HR n)
      let dVT := tangentialProj n (diffVec3 vL vR)
      let wLT := tangentialProj n wL
      let wRT := tangentialProj n wR
      have hVecSq : ∀ (r c ct : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (i : Fin 3),
          HasDerivAt (fun s : ℝ ↦ ((2 * r * (c + s * ct) ^ 2) • u) i)
            (((4 * r * c * ct) • u) i) 0 := fun r c ct u i ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul]
        exact (((hSq c ct).const_mul (2 * r)).mul_const _).congr_deriv (by ring)
      have hVecLin : ∀ (r c ct : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (i : Fin 3),
          HasDerivAt (fun s : ℝ ↦ ((r * (c + s * ct)) • u) i) (((r * ct) • u) i) 0 :=
        fun r c ct u i ↦ by
          simp only [PiLp.smul_apply, smul_eq_mul]
          have h1 : HasDerivAt (fun s : ℝ ↦ r * (c + s * ct)) (r * ct) 0 := by
            simpa using (((hasDerivAt_id (0 : ℝ)).mul_const ct).const_add c).const_mul r
          exact h1.mul_const _
      have hU1 : ∀ i : Fin 3, HasDerivAt (fun s ↦
          (((2 * rhoL * (csL + s * ctL) ^ 2) • eLT - (2 * rhoR * (csR + s * ctR) ^ 2) • eRT) +
            (rhoR * (csR + s * ctR)) • dVT) i)
          (((4 * rhoL * csL * ctL) • eLT - (4 * rhoR * csR * ctR) • eRT +
            (rhoR * ctR) • dVT) i) 0 := fun i ↦
        ((hVecSq rhoL csL ctL eLT i).fun_sub (hVecSq rhoR csR ctR eRT i)).fun_add
          (hVecLin rhoR csR ctR dVT i)
      have hV1 : ∀ i : Fin 3, HasDerivAt (fun s ↦
          ((2 * rhoL * (csL + s * ctL) ^ 2) • hLT + (rhoL * (csL + s * ctL)) • wLT) i)
          (((4 * rhoL * csL * ctL) • hLT + (rhoL * ctL) • wLT) i) 0 := fun i ↦
        (hVecSq rhoL csL ctL hLT i).fun_add (hVecLin rhoL csL ctL wLT i)
      have hU2 : ∀ i : Fin 3, HasDerivAt (fun s ↦
          (-((2 * rhoL * (csL + s * ctL) ^ 2) • eLT - (2 * rhoR * (csR + s * ctR) ^ 2) • eRT) +
            (rhoL * (csL + s * ctL)) • dVT) i)
          ((-((4 * rhoL * csL * ctL) • eLT - (4 * rhoR * csR * ctR) • eRT) +
            (rhoL * ctL) • dVT) i) 0 := fun i ↦
        ((hVecSq rhoL csL ctL eLT i).fun_sub (hVecSq rhoR csR ctR eRT i)).fun_neg.fun_add
          (hVecLin rhoL csL ctL dVT i)
      have hV2 : ∀ i : Fin 3, HasDerivAt (fun s ↦
          ((2 * rhoR * (csR + s * ctR) ^ 2) • hRT - (rhoR * (csR + s * ctR)) • wRT) i)
          (((4 * rhoR * csR * ctR) • hRT - (rhoR * ctR) • wRT) i) 0 := fun i ↦
        (hVecSq rhoR csR ctR hRT i).fun_sub (hVecLin rhoR csR ctR wRT i)
      have hTanD := hinvS.fun_mul
        ((hasDerivAt_inner3 hU1 hV1).fun_add (hasDerivAt_inner3 hU2 hV2))
      have hnhds : ∀ᶠ s in 𝓝 (0 : ℝ), csL + s * ctL ≠ 0 ∧ csR + s * ctR ≠ 0 :=
        (ContinuousAt.eventually_ne
          (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
          (by simpa using hL0)).and
        (ContinuousAt.eventually_ne
          (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
          (by simpa using hR0))
      refine (hNormD.fun_add hTanD).congr_of_eventuallyEq (hnhds.mono fun s ⟨hsL, hsR⟩ ↦ ?_)
          |>.congr_deriv ?_
      · dsimp only [jv, k₀, eLT, eRT, hLT, hRT, dVT, wLT, wRT]
        rw [eaForwardBoundaryTerm_expand hHL, eaForwardBoundaryTerm_expand hHR]; dsimp only
        have hcomm : (1 : ℝ) / (rhoR * (csR + s * ctR) + rhoL * (csL + s * ctL)) =
            1 / (rhoL * (csL + s * ctL) + rhoR * (csR + s * ctR)) := by rw [add_comm]
        rw [k0_swap rhoL cpL rhoR cpR, k1_of_ne_zero hsL, k1_of_ne_zero hsR, hcomm]
        simp only [jumpTensor3_opposite, jumpTensor3_neg_left, jumpVec3_opposite,
          jumpVec3_neg_left, diffVec3_def, matVec3_neg_right, inner_neg_left, inner_neg_right,
          inner_sub_right, tangentialProj_neg_normal, tangentialProj_sub, hTan_s,
          inner_add_left, inner_sub_left, inner_smul_left, inner_add_right, inner_smul_right,
          starRingEnd_apply, star_trivial]
        have h1 := inner_tangentialProj_right_eq_neg_dot hn
        have h2 := inner_tangentialProj_eq_neg_dot hn
        rw [h1 (matVec3 (waveConstitutive rhoL cpL (csL + s * ctL) HL) n) (matVec3 EL n),
          h1 (matVec3 (waveConstitutive rhoL cpL (csL + s * ctL) HL) n) (matVec3 ER n),
          h1 (matVec3 (waveConstitutive rhoL cpL (csL + s * ctL) HL) n) vL,
          h1 (matVec3 (waveConstitutive rhoL cpL (csL + s * ctL) HL) n) vR,
          h2 (matVec3 EL n) wL, h2 (matVec3 ER n) wL, h2 vL wL, h2 vR wL,
          h1 (matVec3 (waveConstitutive rhoR cpR (csR + s * ctR) HR) n) (matVec3 EL n),
          h1 (matVec3 (waveConstitutive rhoR cpR (csR + s * ctR) HR) n) (matVec3 ER n),
          h1 (matVec3 (waveConstitutive rhoR cpR (csR + s * ctR) HR) n) vL,
          h1 (matVec3 (waveConstitutive rhoR cpR (csR + s * ctR) HR) n) vR,
          h2 (matVec3 EL n) wR, h2 (matVec3 ER n) wR, h2 vL wR, h2 vR wR]
        simp only [hTan_s, inner_smul_left, starRingEnd_apply, star_trivial]
        rw [real_inner_comm (tangentialProj n (matVec3 HL n)) (tangentialProj n (matVec3 EL n)),
          real_inner_comm (tangentialProj n (matVec3 HL n)) (tangentialProj n (matVec3 ER n)),
          real_inner_comm (tangentialProj n (matVec3 HL n)) (tangentialProj n vL),
          real_inner_comm (tangentialProj n (matVec3 HL n)) (tangentialProj n vR),
          real_inner_comm (tangentialProj n (matVec3 HR n)) (tangentialProj n (matVec3 EL n)),
          real_inner_comm (tangentialProj n (matVec3 HR n)) (tangentialProj n (matVec3 ER n)),
          real_inner_comm (tangentialProj n (matVec3 HR n)) (tangentialProj n vL),
          real_inner_comm (tangentialProj n (matVec3 HR n)) (tangentialProj n vR)]
        ring
      · rw [eaStateSubTermCs_eq hn EL ER hHL vL vR, eaStateSubTermCs_eq hNegNorm ER EL hHR vR vL,
          eaFaceGradCs_def]
        dsimp only [jv, k₀, eLT, eRT, hLT, hRT, dVT, wLT, wRT]
        have hk0 : k0 rhoL cpL rhoR cpR * (rhoL * cpL + rhoR * cpR) = 1 := k0_mul_denom hp
        rw [k1_of_ne_zero hL0, k1_of_ne_zero hR0, k0_swap rhoL cpL rhoR cpR,
          show rhoR * csR + rhoL * csL = rhoL * csL + rhoR * csR from add_comm _ _]
        simp only [zero_mul, add_zero, neg_neg, jumpTensor3_def, jumpVec3_def,
          diffVec3_def, matVec3_neg_right, matVec3_sub_left, matVec3_smul_left, matVec3_one,
          tangentialProj_neg_normal, tangentialProj_neg, tangentialProj_add,
          tangentialProj_sub, tangentialProj_smul, hTan_s, inner_add_left, inner_sub_left,
          inner_neg_left, inner_smul_left, inner_add_right, inner_sub_right, inner_neg_right,
          inner_smul_right, starRingEnd_apply, star_trivial]
        rw [tangentialProj_dot_tangentialProj hn (matVec3 EL n) wL,
          tangentialProj_dot_tangentialProj hn (matVec3 ER n) wR,
          real_inner_comm n (matVec3 EL n), real_inner_comm n wL,
          real_inner_comm n (matVec3 ER n), real_inner_comm n wR,
          real_inner_comm (tangentialProj n (matVec3 HL n)) (tangentialProj n (matVec3 EL n)),
          real_inner_comm (tangentialProj n (matVec3 HL n)) (tangentialProj n (matVec3 ER n)),
          real_inner_comm (tangentialProj n (matVec3 HL n)) (tangentialProj n vL),
          real_inner_comm (tangentialProj n (matVec3 HL n)) (tangentialProj n vR),
          real_inner_comm (tangentialProj n (matVec3 HR n)) (tangentialProj n (matVec3 EL n)),
          real_inner_comm (tangentialProj n (matVec3 HR n)) (tangentialProj n (matVec3 ER n)),
          real_inner_comm (tangentialProj n (matVec3 HR n)) (tangentialProj n vL),
          real_inner_comm (tangentialProj n (matVec3 HR n)) (tangentialProj n vR)]
        field_simp [hs]
        linear_combination
          (4 * rhoL * csL * ctL * (⟪n, matVec3 EL n⟫ - EL.trace) * ⟪n, wL⟫ -
            4 * rhoR * csR * ctR * (⟪n, matVec3 ER n⟫ - ER.trace) * ⟪n, wR⟫) *
          (rhoL * csL + rhoR * csR) ^ 2 * hk0

end FaceGradients

/-! ### 5. Spacetime PDE Integration by Parts, Directional Gradient Check, and Witnesses -/

section SpacetimeAndNumerics

/-- Point-receiver misfit cost functional (Eq. (51), lines 1809–1815):
`(1 / 2) ∑ m, ∫ t in 0..T, ‖v_h(x_m, t) - d_m(t)‖²`. -/
@[expose] noncomputable def eaPointSourceCost {N_rec : ℕ} (T : ℝ)
    (vAtRec dObs : Fin N_rec → ℝ → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * ∑ m : Fin N_rec, ∫ t in (0 : ℝ)..T, ‖vAtRec m t - dObs m t‖ ^ 2
theorem eaPointSourceCost_def {N_rec : ℕ} (T : ℝ)
    (vAtRec dObs : Fin N_rec → ℝ → EuclideanSpace ℝ (Fin 3)) :
    eaPointSourceCost T vAtRec dObs =
      (1 / 2 : ℝ) * ∑ m : Fin N_rec, ∫ t in (0 : ℝ)..T, ‖vAtRec m t - dObs m t‖ ^ 2 := rfl

private lemma intervalIntegral_euclid_ibp {a b : ℝ} {u u' v v' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hu : ∀ x ∈ Set.uIcc a b, ∀ i : Fin 3, HasDerivAt (fun y ↦ u y i) (u' x i) x)
    (hv : ∀ x ∈ Set.uIcc a b, ∀ i : Fin 3, HasDerivAt (fun y ↦ v y i) (v' x i) x)
    (hu' : ∀ i : Fin 3, IntervalIntegrable (fun x ↦ u' x i) MeasureTheory.volume a b)
    (hv' : ∀ i : Fin 3, IntervalIntegrable (fun x ↦ v' x i) MeasureTheory.volume a b) :
    (∫ x in a..b, ⟪u' x, v x⟫) = ⟪u b, v b⟫ - ⟪u a, v a⟫ - ∫ x in a..b, ⟪u x, v' x⟫ := by
  have hContU : ∀ i : Fin 3, ContinuousOn (fun x ↦ u x i) (Set.uIcc a b) :=
    fun i x hx ↦ (hu x hx i).continuousAt.continuousWithinAt
  have hContV : ∀ i : Fin 3, ContinuousOn (fun x ↦ v x i) (Set.uIcc a b) :=
    fun i x hx ↦ (hv x hx i).continuousAt.continuousWithinAt
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  rw [intervalIntegral.integral_finsetSum (fun i _ ↦ (hu' i).continuousOn_mul (hContV i)),
    intervalIntegral.integral_finsetSum (fun i _ ↦ (hv' i).mul_continuousOn (hContU i))]
  have hTerm : ∀ i : Fin 3, (∫ x in a..b, v x i * u' x i) =
      (v b i * u b i - v a i * u a i) - ∫ x in a..b, v' x i * u x i := fun i ↦ by
    have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x hx ↦ hv x hx i) (fun x hx ↦ hu x hx i) (hv' i) (hu' i)
    linarith
  simp_rw [hTerm, Finset.sum_sub_distrib]

private lemma intervalIntegral_frobInner_sum {a b : ℝ} {A B : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hInt : ∀ i j : Fin 3,
      IntervalIntegrable (fun t ↦ A t i j * B t i j) MeasureTheory.volume a b) :
    (∫ t in a..b, frobInner (A t) (B t)) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∫ t in a..b, A t i j * B t i j := by
  simp only [frobInner_def]
  have hIntRow : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      IntervalIntegrable (fun t ↦ ∑ j : Fin 3, A t i j * B t i j) MeasureTheory.volume a b :=
    fun i _ ↦ by
      have hEq : (fun t ↦ ∑ j : Fin 3, A t i j * B t i j) =
          ∑ j : Fin 3, fun t ↦ A t i j * B t i j := by ext t; simp
      rw [hEq]; exact IntervalIntegrable.sum Finset.univ fun j _ ↦ hInt i j
  exact (intervalIntegral.integral_finsetSum hIntRow).trans
    (Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_finsetSum fun j _ ↦ hInt i j)

/-- Temporal integration by parts for the constitutive-weighted strain inner product
`∫ t in 0..T, Ẽ_t(t) : C H(t) = -∫ t in 0..T, Ẽ(t) : C H_t(t)` (`Ẽ(0) = 0`, `H(T) = 0`). -/
theorem eaTimeIBP_strain {T : ℝ} (rho cp cs : ℝ)
    {E E' H H' : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hE0 : E 0 = 0) (hHT : H T = 0)
    (hE : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i j : Fin 3, HasDerivAt (fun s ↦ E s i j) (E' t i j) t)
    (hH : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i j : Fin 3, HasDerivAt (fun s ↦ H s i j) (H' t i j) t)
    (hE' : ∀ i j : Fin 3, IntervalIntegrable (fun t ↦ E' t i j) MeasureTheory.volume 0 T)
    (hH' : ∀ i j : Fin 3, IntervalIntegrable (fun t ↦ H' t i j) MeasureTheory.volume 0 T) :
    (∫ t in (0 : ℝ)..T, frobInner (E' t) (waveConstitutive rho cp cs (H t))) =
      -∫ t in (0 : ℝ)..T, frobInner (E t) (waveConstitutive rho cp cs (H' t)) := by
  have hCH : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i j : Fin 3,
      HasDerivAt (fun s ↦ waveConstitutive rho cp cs (H s) i j)
        (waveConstitutive rho cp cs (H' t) i j) t := fun t ht i j ↦ by
    simp only [waveConstitutive_def, isotropicConstitutive_apply, Matrix.trace, Matrix.diag_apply]
    exact (((HasDerivAt.fun_sum fun k _ ↦ hH t ht k k).const_mul _).mul_const _).add
      ((hH t ht i j).const_mul _)
  have hCH' : ∀ i j : Fin 3, IntervalIntegrable
      (fun t ↦ waveConstitutive rho cp cs (H' t) i j) MeasureTheory.volume 0 T := fun i j ↦ by
    have hEq : (fun t ↦ waveConstitutive rho cp cs (H' t) i j) =
        fun t ↦ lameLambda rho cp cs * (∑ k : Fin 3, H' t k k) *
          (1 : Matrix (Fin 3) (Fin 3) ℝ) i j + 2 * lameMu rho cs * H' t i j := by
      ext t; simp [waveConstitutive_def, isotropicConstitutive_apply, Matrix.trace]
    rw [hEq]
    exact (((IntervalIntegrable.sum Finset.univ fun k _ ↦ hH' k k).const_mul _).mul_const _).add
      ((hH' i j).const_mul _)
  have hContE : ∀ i j : Fin 3, ContinuousOn (fun t ↦ E t i j) (Set.uIcc 0 T) :=
    fun i j t ht ↦ (hE t ht i j).continuousAt.continuousWithinAt
  have hContCH : ∀ i j : Fin 3,
      ContinuousOn (fun t ↦ waveConstitutive rho cp cs (H t) i j) (Set.uIcc 0 T) :=
    fun i j t ht ↦ (hCH t ht i j).continuousAt.continuousWithinAt
  rw [intervalIntegral_frobInner_sum (fun i j ↦ (hE' i j).mul_continuousOn (hContCH i j)),
    intervalIntegral_frobInner_sum (fun i j ↦ (hCH' i j).continuousOn_mul (hContE i j)),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t ht ↦ hE t ht i j) (fun t ht ↦ hCH t ht i j) (hE' i j) (hCH' i j)
  have hEndT : waveConstitutive rho cp cs (H T) i j = 0 := by
    simp [hHT, waveConstitutive_def, isotropicConstitutive_apply]
  have hEnd0 : E 0 i j = 0 := by simp [hE0]
  rw [hEndT, hEnd0, mul_zero, zero_mul, sub_zero, zero_sub] at hIBP
  linarith

/-- Temporal integration by parts for the kinetic-energy velocity inner product
`∫ t in 0..T, ρ ⟪ṽ_t(t), w(t)⟫ = -∫ t in 0..T, ρ ⟪ṽ(t), w_t(t)⟫` under `ṽ(0) = 0`, `w(T) = 0`. -/
theorem eaTimeIBP_velocity {T : ℝ} (rho : ℝ) {v v' w w' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hv0 : v 0 = 0) (hwT : w T = 0)
    (hv : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i : Fin 3, HasDerivAt (fun s ↦ v s i) (v' t i) t)
    (hw : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i : Fin 3, HasDerivAt (fun s ↦ w s i) (w' t i) t)
    (hv' : ∀ i : Fin 3, IntervalIntegrable (fun t ↦ v' t i) MeasureTheory.volume 0 T)
    (hw' : ∀ i : Fin 3, IntervalIntegrable (fun t ↦ w' t i) MeasureTheory.volume 0 T) :
    (∫ t in (0 : ℝ)..T, rho * ⟪v' t, w t⟫) = -∫ t in (0 : ℝ)..T, rho * ⟪v t, w' t⟫ := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral_euclid_ibp hv hw hv' hw', hv0, hwT, inner_zero_right, inner_zero_left]; ring

/-- Spatial elementwise Green's identity linking Eq. (53b) to Eq. (53a) under exact integration
(Section 3.4, lines 1941–1951). -/
theorem eaElementGreenIdentity1D_cp {xL xR : ℝ} {q q' w0 w0' : ℝ → ℝ}
    (hq : ∀ x ∈ Set.uIcc xL xR, HasDerivAt q (q' x) x)
    (hw0 : ∀ x ∈ Set.uIcc xL xR, HasDerivAt w0 (w0' x) x)
    (hq' : IntervalIntegrable q' MeasureTheory.volume xL xR)
    (hw0' : IntervalIntegrable w0' MeasureTheory.volume xL xR) :
    (∫ x in xL..xR, -2 * q' x * w0 x) + (2 * q xR * w0 xR - 2 * q xL * w0 xL) =
      ∫ x in xL..xR, 2 * q x * w0' x := by
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul hq hw0 hq' hw0'
  have h1 : (∫ x in xL..xR, -2 * q' x * w0 x) = -2 * ∫ x in xL..xR, q' x * w0 x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have h2 : (∫ x in xL..xR, 2 * q x * w0' x) = 2 * ∫ x in xL..xR, q x * w0' x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  linarith

/-- Spatial elementwise Green's identity linking Eq. (54b) to Eq. (54a) under exact integration. -/
theorem eaElementGreenIdentity1D_cs {xL xR : ℝ} {S S' w w' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hS : ∀ x ∈ Set.uIcc xL xR, ∀ i : Fin 3, HasDerivAt (fun y ↦ S y i) (S' x i) x)
    (hw : ∀ x ∈ Set.uIcc xL xR, ∀ i : Fin 3, HasDerivAt (fun y ↦ w y i) (w' x i) x)
    (hS' : ∀ i : Fin 3, IntervalIntegrable (fun x ↦ S' x i) MeasureTheory.volume xL xR)
    (hw' : ∀ i : Fin 3, IntervalIntegrable (fun x ↦ w' x i) MeasureTheory.volume xL xR) :
    (∫ x in xL..xR, -4 * ⟪S' x, w x⟫) + (4 * ⟪S xR, w xR⟫ - 4 * ⟪S xL, w xL⟫) =
      ∫ x in xL..xR, 4 * ⟪S x, w' x⟫ := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral_euclid_ibp hS hw hS' hw']; ring

/-- Forward finite-difference directional derivative and relative error (Eq. (55) and Table 1,
lines 2003–2135). -/
@[expose] noncomputable def forwardFiniteDiff {U : Type*} [AddCommGroup U] [Module ℝ U]
    (J : U → ℝ) (c ctilde : U) (h : ℝ) : ℝ := (J (c + h • ctilde) - J c) / h
theorem forwardFiniteDiff_def {U : Type*} [AddCommGroup U] [Module ℝ U]
    (J : U → ℝ) (c ctilde : U) (h : ℝ) :
    forwardFiniteDiff J c ctilde h = (J (c + h • ctilde) - J c) / h := rfl

/-- Relative finite-difference directional gradient error `|FD(h) - G| / |G|` (Eq. (55)). -/
@[expose] noncomputable def directionalGradError {U : Type*} [AddCommGroup U] [Module ℝ U]
    (J : U → ℝ) (c ctilde : U) (G h : ℝ) : ℝ := |forwardFiniteDiff J c ctilde h - G| / |G|
theorem directionalGradError_def {U : Type*} [AddCommGroup U] [Module ℝ U]
    (J : U → ℝ) (c ctilde : U) (G h : ℝ) :
    directionalGradError J c ctilde G h = |forwardFiniteDiff J c ctilde h - G| / |G| := rfl

theorem tendsto_forwardFiniteDiff_sub {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {J : U → ℝ} {J' : U →L[ℝ] ℝ} {c : U} (hJ : HasFDerivAt J J' c) (ctilde : U) :
    Filter.Tendsto (fun h : ℝ ↦ forwardFiniteDiff J c ctilde h) (𝓝[≠] 0) (𝓝 (J' ctilde)) ∧
      (∀ G_approx : ℝ, G_approx ≠ J' ctilde →
        0 < |J' ctilde - G_approx| ∧
          Filter.Tendsto (fun h : ℝ ↦ |forwardFiniteDiff J c ctilde h - G_approx|)
            (𝓝[≠] 0) (𝓝 |J' ctilde - G_approx|)) := by
  have hLine : HasDerivAt (fun s : ℝ ↦ c + s • ctilde) ctilde 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const ctilde |>.const_add c
  have hJ0 : HasFDerivAt J J' (c + (0 : ℝ) • ctilde) := by simpa using hJ
  have hSlope := hasDerivAt_iff_tendsto_slope_zero.mp (hJ0.comp_hasDerivAt (0 : ℝ) hLine)
  have hSlope' : Filter.Tendsto (fun h : ℝ ↦ forwardFiniteDiff J c ctilde h) (𝓝[≠] 0)
      (𝓝 (J' ctilde)) := by
    refine hSlope.congr' (Filter.Eventually.of_forall fun h ↦ ?_)
    simp [forwardFiniteDiff_def, div_eq_inv_mul]
  exact ⟨hSlope', fun G_approx hne ↦
    ⟨abs_pos.mpr (sub_ne_zero.mpr hne.symm), (hSlope'.sub_const G_approx).abs⟩⟩

/-- **Section 4 seafloor benchmark witness** (Section 4, lines 2005–2075):
Two-layer acoustic-elastic seafloor (`ρ_ac = 1.0, c_p,ac = 1.5, c_s,ac = 0`; `ρ_el = 1.9,
c_p,el = 2.8, c_s,el = 1.3`, vertical normal `n = (0, 0, 1)`). -/
theorem witness_elastic_acoustic_interface_and_gradients :
    let n : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
    let vL : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let wL : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 1]
    ‖n‖ = 1 ∧
      eaForwardBoundaryTerm 1.9 2.8 1.3 1.0 1.5 0 n (-n) 1 0 vL 0 1 wL +
        eaForwardBoundaryTerm 1.0 1.5 0 1.9 2.8 1.3 (-n) n 0 1 0 vL 0 0 =
      -(eaAdjBoundaryTerm 1.9 2.8 1.3 1.0 1.5 0 n (-n) 1 0 wL 0 1 vL +
        eaAdjBoundaryTerm 1.0 1.5 0 1.9 2.8 1.3 (-n) n 0 1 0 wL 0 0) ∧
      eaFaceGradCp 1.9 2.8 1.3 1.0 1.5 0 n (-n) 1 0 1 0 vL 0 wL 0 ≠ 0 ∧
      eaFaceGradCs 1.9 2.8 1.3 1.0 1.5 0 n (-n) 1 0 1 0 vL 0 wL 0 ≠ 0 := by
  dsimp only
  have hn : ‖(WithLp.toLp 2 ![0, 0, (1 : ℝ)] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]
  refine ⟨hn, ea_interior_face_duality hn Matrix.isSymm_one Matrix.isSymm_zero
    Matrix.isSymm_one Matrix.isSymm_zero _ _ _ _, ?_, ?_⟩
  · rw [eaFaceGradCp_def]; dsimp only
    simp only [k0_def, jumpTensor3_opposite, jumpVec3_opposite, waveConstitutive_def,
      isotropicConstitutive_def, lameLambda_def, lameMu_def, matVec3_zero_left,
      matVec3_add_left, matVec3_smul_left, matVec3_one, Matrix.trace_one, Fintype.card_fin,
      Nat.cast_ofNat, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; norm_num
  · rw [eaFaceGradCs_def]; dsimp only
    simp only [k0_def, k1_def, jumpTensor3_opposite, diffVec3_def, sub_zero,
      waveConstitutive_def, isotropicConstitutive_def, lameLambda_def, lameMu_def,
      matVec3_zero_left, matVec3_sub_left, matVec3_add_left, matVec3_smul_left, matVec3_one,
      Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, tangentialProj_def, cross3_def,
      cross_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num

end SpacetimeAndNumerics

end Papers.arxiv_1311_6900.ElasticAcoustic
