module

public import Papers.arxiv_1311_6900.ElasticAcousticGradient

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Coupled Elastic-Acoustic Wave Equation: Assembled 3D Gradients, Remark 7, and Coupled Witnesses

Formalization of the assembled 3D semi-discrete wave-speed gradients `𝒥_{c_p}` (Eq. (53)) and
`𝒥_{c_s}` (Eq. (54)) with discrete state-equation substitution (Section 3.4, lines 1886–1950),
the point-receiver misfit directional derivative (Eq. (51)), the alternative-parameter chain rule
(Remark 7, lines 1963–1971) for Lamé parameters `(λ, μ)` and Young's modulus / Poisson's ratio
`(E_Y, ν)`, and a coupled 2-element 3D elastic-acoustic mesh witness from L. C. Wilcox, G. Stadler,
T. Bui-Thanh, and O. Ghattas, *Discretely exact derivatives for hyperbolic PDE-constrained
optimization problems discretized by the discontinuous Galerkin method* (`arXiv:1311.6900v1`,
`dggradient_clean.tex`; public domain dedication
`https://creativecommons.org/licenses/publicdomain/`).

All results are proven under standard Lean axioms building on
`Papers.arxiv_1311_6900.ElasticAcoustic`, `Papers.arxiv_1311_6900.ElasticAcousticAdjoint`,
and `Papers.arxiv_1311_6900.ElasticAcousticGradient`.

## Main declarations

- **Assembled 3D wave-speed gradients (Eqs. (53)–(54))**: `eaGradVolCp`, `eaGradVolCs`,
  `eaIntFaceGradCp`, `eaBdyFaceGradCpSum`, `eaIntFaceGradCs`, `eaBdyFaceGradCsSum`,
  `eaAssembledGradCp`, `eaAssembledGradCs`, `ea_lagrangian_var_cp`, `ea_lagrangian_var_cs`.
- **Point-receiver cost derivative (Eq. (51))**: `hasDerivAt_eaPointSourceCost`.
- **Remark 7 (alternative parameterizations)**: `lameToWaveSpeeds`, `youngPoissonToLame`,
  `ea_remark7_reparameterization_chain_rule`, `ea_remark7_lame_chain_rule`,
  `ea_remark7_young_poisson_chain_rule`.
- **Coupled 2-element 3D elastic-acoustic witness**: `eaWitnessMesh2Elem`,
  `witness_ea_assembled_gradients_2Elem`.
-/

public section

namespace Papers.arxiv_1311_6900.ElasticAcoustic

open MeasureTheory Set
open scoped BigOperators Interval Matrix RealInnerProductSpace Topology

/-! ### 1. Assembled 3D Volume/Face Gradient Operators (Eqs. (53)–(54)) -/

section AssembledGradients

/-- Element-interior `c_p`-gradient integrand `G_p c̃_p = -2 ∇(ρ c_p c̃_p tr(E_h)) · w_h`
(Eq. (53b), line 1901). -/
@[expose] noncomputable def eaGradVolCp {E : Type*} (rho cp cpTilde : ScalarParam3 E)
    (E_h : StrainField3 E) (w_h : VelField3 E) (e : E) (x : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) : ℝ :=
  -2 * ⟪scalarGrad3 (fun y ↦ rho e y * cp e y * cpTilde e y * Matrix.trace (E_h e y t)) x,
    w_h e x t⟫

/-- Element-interior `c_s`-gradient integrand
`G_s c̃_s = -4 (∇ · (ρ c_s c̃_s (E_h - tr(E_h) I))) · w_h` (Eq. (54b), line 1930). -/
@[expose] noncomputable def eaGradVolCs {E : Type*} (rho cs csTilde : ScalarParam3 E)
    (E_h : StrainField3 E) (w_h : VelField3 E) (e : E) (x : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) : ℝ :=
  -4 * ⟪tensorDiv3 (fun y ↦ (rho e y * cs e y * csTilde e y) •
      (E_h e y t - Matrix.trace (E_h e y t) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) x, w_h e x t⟫

/-- Mesh-wide interior-face `c_p` state-substitution sum at time `t`. -/
@[expose] noncomputable def eaIntFaceSubCp {E F B : Type*} [Fintype F]
    (m : ElasticAcousticMesh E F B) (rho cp cs cpTilde : ScalarParam3 E)
    (E_h H_h : StrainField3 E) (v_h : VelField3 E) (t : ℝ) : ℝ :=
  ∑ f' : F, (m.quadF f').eval fun x ↦
    let L := m.left f'; let R := m.right f'; let n := m.intNormal f' x
    cpTilde L x * eaStateSubTermCp (rho L x) (cp L x) (cs L x) (rho R x) (cp R x) (cs R x) n
        (E_h L x t) (E_h R x t) (H_h L x t) (v_h L x t) (v_h R x t) +
      cpTilde R x * eaStateSubTermCp (rho R x) (cp R x) (cs R x) (rho L x) (cp L x) (cs L x) (-n)
        (E_h R x t) (E_h L x t) (H_h R x t) (v_h R x t) (v_h L x t)

/-- Mesh-wide interior-face `c_p`-gradient sum `∑_f (c̃_p⁻ g_p⁻ + c̃_p⁺ g_p⁺)` at time `t`. -/
@[expose] noncomputable def eaIntFaceGradCp {E F B : Type*} [Fintype F]
    (m : ElasticAcousticMesh E F B) (rho cp cs cpTilde : ScalarParam3 E)
    (E_h H_h : StrainField3 E) (v_h w_h : VelField3 E) (t : ℝ) : ℝ :=
  ∑ f' : F, (m.quadF f').eval fun x ↦
    let L := m.left f'; let R := m.right f'; let n := m.intNormal f' x
    cpTilde L x * eaFaceGradCp (rho L x) (cp L x) (cs L x) (rho R x) (cp R x) (cs R x) n (-n)
        (E_h L x t) (E_h R x t) (H_h L x t) (H_h R x t) (v_h L x t) (v_h R x t)
        (w_h L x t) (w_h R x t) +
      cpTilde R x * eaFaceGradCp (rho R x) (cp R x) (cs R x) (rho L x) (cp L x) (cs L x) (-n) n
        (E_h R x t) (E_h L x t) (H_h R x t) (H_h L x t) (v_h R x t) (v_h L x t)
        (w_h R x t) (w_h L x t)

/-- Mesh-wide exterior-face `c_p` state-substitution sum at time `t`. -/
@[expose] noncomputable def eaBdyFaceSubCp {E F B : Type*} [Fintype B]
    (m : ElasticAcousticMesh E F B) (rho cp cs cpTilde : ScalarParam3 E)
    (tBC : B → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (E_h H_h : StrainField3 E) (t : ℝ) : ℝ :=
  ∑ b : B, (m.quadB b).eval fun x ↦
    let e := m.elemB b; let n := m.bdyNormal b x
    cpTilde e x * eaBdyStateSubTermCp (rho e x) (cp e x) (cs e x) n (tBC b x t)
      (E_h e x t) (H_h e x t)

/-- Mesh-wide exterior-face `c_p`-gradient sum at time `t`. -/
@[expose] noncomputable def eaBdyFaceGradCpSum {E F B : Type*} [Fintype B]
    (m : ElasticAcousticMesh E F B) (rho cp cs cpTilde : ScalarParam3 E)
    (tBC : B → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (E_h H_h : StrainField3 E) (w_h : VelField3 E) (t : ℝ) : ℝ :=
  ∑ b : B, (m.quadB b).eval fun x ↦
    let e := m.elemB b; let n := m.bdyNormal b x
    cpTilde e x * eaBdyFaceGradCp (rho e x) (cp e x) (cs e x) n (tBC b x t)
      (E_h e x t) (H_h e x t) (w_h e x t)

/-- Mesh-wide interior-face `c_s` state-substitution sum at time `t`. -/
@[expose] noncomputable def eaIntFaceSubCs {E F B : Type*} [Fintype F]
    (m : ElasticAcousticMesh E F B) (rho cp cs csTilde : ScalarParam3 E)
    (E_h H_h : StrainField3 E) (v_h : VelField3 E) (t : ℝ) : ℝ :=
  ∑ f' : F, (m.quadF f').eval fun x ↦
    let L := m.left f'; let R := m.right f'; let n := m.intNormal f' x
    csTilde L x * eaStateSubTermCs (rho L x) (cp L x) (cs L x) (rho R x) (cp R x) (cs R x) n
        (E_h L x t) (E_h R x t) (H_h L x t) (v_h L x t) (v_h R x t) +
      csTilde R x * eaStateSubTermCs (rho R x) (cp R x) (cs R x) (rho L x) (cp L x) (cs L x) (-n)
        (E_h R x t) (E_h L x t) (H_h R x t) (v_h R x t) (v_h L x t)

/-- Mesh-wide interior-face `c_s`-gradient sum `∑_f (c̃_s⁻ g_s⁻ + c̃_s⁺ g_s⁺)` at time `t`. -/
@[expose] noncomputable def eaIntFaceGradCs {E F B : Type*} [Fintype F]
    (m : ElasticAcousticMesh E F B) (rho cp cs csTilde : ScalarParam3 E)
    (E_h H_h : StrainField3 E) (v_h w_h : VelField3 E) (t : ℝ) : ℝ :=
  ∑ f' : F, (m.quadF f').eval fun x ↦
    let L := m.left f'; let R := m.right f'; let n := m.intNormal f' x
    csTilde L x * eaFaceGradCs (rho L x) (cp L x) (cs L x) (rho R x) (cp R x) (cs R x) n (-n)
        (E_h L x t) (E_h R x t) (H_h L x t) (H_h R x t) (v_h L x t) (v_h R x t)
        (w_h L x t) (w_h R x t) +
      csTilde R x * eaFaceGradCs (rho R x) (cp R x) (cs R x) (rho L x) (cp L x) (cs L x) (-n) n
        (E_h R x t) (E_h L x t) (H_h R x t) (H_h L x t) (v_h R x t) (v_h L x t)
        (w_h R x t) (w_h L x t)

/-- Mesh-wide exterior-face `c_s` state-substitution sum at time `t`. -/
@[expose] noncomputable def eaBdyFaceSubCs {E F B : Type*} [Fintype B]
    (m : ElasticAcousticMesh E F B) (rho cp cs csTilde : ScalarParam3 E)
    (tBC : B → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (E_h H_h : StrainField3 E) (t : ℝ) : ℝ :=
  ∑ b : B, (m.quadB b).eval fun x ↦
    let e := m.elemB b; let n := m.bdyNormal b x
    csTilde e x * eaBdyStateSubTermCs (rho e x) (cp e x) (cs e x) n (tBC b x t)
      (E_h e x t) (H_h e x t)

/-- Mesh-wide exterior-face `c_s`-gradient sum at time `t`. -/
@[expose] noncomputable def eaBdyFaceGradCsSum {E F B : Type*} [Fintype B]
    (m : ElasticAcousticMesh E F B) (rho cp cs csTilde : ScalarParam3 E)
    (tBC : B → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (E_h H_h : StrainField3 E) (w_h : VelField3 E) (t : ℝ) : ℝ :=
  ∑ b : B, (m.quadB b).eval fun x ↦
    let e := m.elemB b; let n := m.bdyNormal b x
    csTilde e x * eaBdyFaceGradCs (rho e x) (cp e x) (cs e x) n (tBC b x t)
      (E_h e x t) (H_h e x t) (w_h e x t)

/-- Assembled 3D semi-discrete `c_p`-gradient `𝒥_{c_p}(c_p, c_s)(c̃_p)` (Eq. (53a)–(53b),
lines 1893–1912) summing regularization, volume `G_p c̃_p`, both sides of every interior face
`g_p c̃_p⁻`, and exterior traction boundary faces. -/
@[expose] noncomputable def eaAssembledGradCp {E F B : Type*} [Fintype E] [Fintype F] [Fintype B]
    (m : ElasticAcousticMesh E F B) (T : ℝ) (rho cp cs cpTilde : ScalarParam3 E)
    (tBC : B → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (rp : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (E_h H_h : StrainField3 E) (v_h w_h : VelField3 E) : ℝ :=
  (∑ e : E, (m.quadE e).eval fun x ↦ deriv (rp x) (cp e x) * cpTilde e x) +
    (∫ t in (0 : ℝ)..T, ∑ e : E, (m.quadE e).eval fun x ↦
      eaGradVolCp rho cp cpTilde E_h w_h e x t) +
    (∫ t in (0 : ℝ)..T,
      (eaIntFaceGradCp m rho cp cs cpTilde E_h H_h v_h w_h t +
        eaBdyFaceGradCpSum m rho cp cs cpTilde tBC E_h H_h w_h t))

/-- Assembled 3D semi-discrete `c_s`-gradient `𝒥_{c_s}(c_p, c_s)(c̃_s)` (Eq. (54a)–(54b),
lines 1922–1937) summing regularization, volume `G_s c̃_s`, both sides of every interior face
`g_s c̃_s⁻`, and exterior traction boundary faces. -/
@[expose] noncomputable def eaAssembledGradCs {E F B : Type*} [Fintype E] [Fintype F] [Fintype B]
    (m : ElasticAcousticMesh E F B) (T : ℝ) (rho cp cs csTilde : ScalarParam3 E)
    (tBC : B → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (rs : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (E_h H_h : StrainField3 E) (v_h w_h : VelField3 E) : ℝ :=
  (∑ e : E, (m.quadE e).eval fun x ↦ deriv (rs x) (cs e x) * csTilde e x) +
    (∫ t in (0 : ℝ)..T, ∑ e : E, (m.quadE e).eval fun x ↦
      eaGradVolCs rho cs csTilde E_h w_h e x t) +
    (∫ t in (0 : ℝ)..T,
      (eaIntFaceGradCs m rho cp cs csTilde E_h H_h v_h w_h t +
        eaBdyFaceGradCsSum m rho cp cs csTilde tBC E_h H_h w_h t))

private lemma hasDerivAt_quad_reg {E F B : Type*} [Fintype E]
    (m : ElasticAcousticMesh E F B) (c cTilde : ScalarParam3 E)
    (reg : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (hreg : ∀ e k, HasDerivAt (reg ((m.quadE e).nodes k))
      (deriv (reg ((m.quadE e).nodes k)) (c e ((m.quadE e).nodes k))) (c e ((m.quadE e).nodes k))) :
    HasDerivAt (fun s : ℝ ↦ ∑ e : E, (m.quadE e).eval fun x ↦ reg x (c e x + s * cTilde e x))
      (∑ e : E, (m.quadE e).eval fun x ↦ deriv (reg x) (c e x) * cTilde e x) 0 := by
  simp only [Acoustic.SpatialQuad.eval_apply]
  refine HasDerivAt.fun_sum fun e _ ↦ HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.const_mul _ ?_
  let x := (m.quadE e).nodes k
  have hLine : HasDerivAt (fun s : ℝ ↦ c e x + s * cTilde e x) (cTilde e x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (cTilde e x)).const_add (c e x)
  have hreg' : HasDerivAt (reg x) (deriv (reg x) (c e x)) (c e x + 0 * cTilde e x) := by
    rw [zero_mul, add_zero]; exact hreg e k
  exact hreg'.comp (0 : ℝ) hLine

private lemma hasDerivAt_quad_integral {T : ℝ} {f0 f1 f2 : ℝ → ℝ}
    (h0 : IntervalIntegrable f0 volume 0 T) (h1 : IntervalIntegrable f1 volume 0 T)
    (h2 : IntervalIntegrable f2 volume 0 T) :
    HasDerivAt (fun s : ℝ ↦ ∫ t in (0 : ℝ)..T, (f0 t + s * f1 t + s ^ 2 * f2 t))
      (∫ t in (0 : ℝ)..T, f1 t) 0 := by
  have hEq : (fun s : ℝ ↦ ∫ t in (0 : ℝ)..T, (f0 t + s * f1 t + s ^ 2 * f2 t)) =
      fun s : ℝ ↦ (∫ t in (0 : ℝ)..T, f0 t) + s * (∫ t in (0 : ℝ)..T, f1 t) +
        s ^ 2 * (∫ t in (0 : ℝ)..T, f2 t) := by
    ext s
    rw [intervalIntegral.integral_add (h0.add (h1.const_mul s)) (h2.const_mul (s ^ 2)),
      intervalIntegral.integral_add h0 (h1.const_mul s),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hEq]
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * (0 : ℝ)) 0 := by
    simpa using hasDerivAt_pow 2 (0 : ℝ)
  exact (((hasDerivAt_const (0 : ℝ) _).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const _)).fun_add
    (hsq.mul_const _)).congr_deriv (by ring)

private lemma waveConstitutive_cp_quad (rho cp cpTilde cs s : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    waveConstitutive rho (cp + s * cpTilde) cs M =
      waveConstitutive rho cp cs M +
        s • ((2 * rho * cp * cpTilde * Matrix.trace M) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) +
        s ^ 2 • ((rho * cpTilde ^ 2 * Matrix.trace M) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  ext i j
  simp only [waveConstitutive_def, isotropicConstitutive_apply, lameLambda_def, lameMu_def,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma waveConstitutive_cs_quad (rho cp cs csTilde s : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    waveConstitutive rho cp (cs + s * csTilde) M =
      waveConstitutive rho cp cs M +
        s • ((4 * rho * cs * csTilde) •
          (M - Matrix.trace M • (1 : Matrix (Fin 3) (Fin 3) ℝ))) +
        s ^ 2 • ((2 * rho * csTilde ^ 2) •
          (M - Matrix.trace M • (1 : Matrix (Fin 3) (Fin 3) ℝ))) := by
  ext i j
  simp only [waveConstitutive_def, isotropicConstitutive_apply, lameLambda_def, lameMu_def,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma hasDerivAt_intervalIntegral_of_continuousOn {T δ : ℝ} (hδ : 0 < δ)
    {F F' : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Metric.closedBall 0 δ ×ˢ Set.uIcc 0 T))
    (hF'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.1 p.2) (Metric.closedBall 0 δ ×ˢ Set.uIcc 0 T))
    (hDeriv : ∀ s ∈ Metric.ball (0 : ℝ) δ, ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun y ↦ F y t) (F' s t) s) :
    HasDerivAt (fun s ↦ ∫ t in (0 : ℝ)..T, F s t) (∫ t in (0 : ℝ)..T, F' 0 t) 0 := by
  have hComp : IsCompact (Metric.closedBall (0 : ℝ) δ ×ˢ Set.uIcc (0 : ℝ) T) :=
    (isCompact_closedBall (0 : ℝ) δ).prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hComp.exists_bound_of_continuousOn hF'_cont
  have hF_meas : ∀ᶠ s in 𝓝 (0 : ℝ), AEStronglyMeasurable (F s) (volume.restrict (Set.uIoc 0 T)) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) hδ) fun s hs ↦
      (hF_cont.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦
        ⟨Metric.ball_subset_closedBall hs, Set.uIoc_subset_uIcc ht⟩).aestronglyMeasurable
          measurableSet_uIoc
  have hF0_int : IntervalIntegrable (F 0) volume 0 T :=
    (hF_cont.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦
      ⟨Metric.mem_closedBall_self hδ.le, ht⟩).intervalIntegrable
  have hF'0_meas : AEStronglyMeasurable (F' 0) (volume.restrict (Set.uIoc 0 T)) :=
    (hF'_cont.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦
      ⟨Metric.mem_closedBall_self hδ.le, Set.uIoc_subset_uIcc ht⟩).aestronglyMeasurable
        measurableSet_uIoc
  have hBound : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) T →
      ∀ s ∈ Metric.ball (0 : ℝ) δ, ‖F' s t‖ ≤ C :=
    Filter.Eventually.of_forall fun t ht s hs ↦
      hC (s, t) ⟨Metric.ball_subset_closedBall hs, Set.uIoc_subset_uIcc ht⟩
  have hDiff : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) T →
      ∀ s ∈ Metric.ball (0 : ℝ) δ, HasDerivAt (fun y ↦ F y t) (F' s t) s :=
    Filter.Eventually.of_forall fun t ht s hs ↦ hDeriv s hs t (Set.uIoc_subset_uIcc ht)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) hδ) hF_meas hF0_int hF'0_meas hBound intervalIntegrable_const
    hDiff).2

private lemma ea_cancel_combine {T : ℝ} {regD : ℝ}
    {volSub volGrad intSub intGrad bdySub bdyGrad : ℝ → ℝ}
    (hVolSub : IntervalIntegrable volSub volume 0 T)
    (hVolGrad : IntervalIntegrable volGrad volume 0 T)
    (hIntSub : IntervalIntegrable intSub volume 0 T)
    (hIntGrad : IntervalIntegrable intGrad volume 0 T)
    (hBdySub : IntervalIntegrable bdySub volume 0 T)
    (hBdyGrad : IntervalIntegrable bdyGrad volume 0 T)
    (hCancel : (∫ t in (0 : ℝ)..T, (volSub t - (intSub t + bdySub t))) = 0) :
    regD + ((∫ t in (0 : ℝ)..T, (volSub t + volGrad t)) +
        ((∫ t in (0 : ℝ)..T, (-intSub t + intGrad t)) +
          (∫ t in (0 : ℝ)..T, (-bdySub t + bdyGrad t)))) =
      regD + (∫ t in (0 : ℝ)..T, volGrad t) + (∫ t in (0 : ℝ)..T, (intGrad t + bdyGrad t)) := by
  rw [intervalIntegral.integral_sub hVolSub (hIntSub.add hBdySub),
    intervalIntegral.integral_add hIntSub hBdySub] at hCancel
  have hNegI : IntervalIntegrable (fun t ↦ -intSub t) volume 0 T := hIntSub.neg
  have hNegB : IntervalIntegrable (fun t ↦ -bdySub t) volume 0 T := hBdySub.neg
  rw [intervalIntegral.integral_add hVolSub hVolGrad,
    intervalIntegral.integral_add hNegI hIntGrad, intervalIntegral.integral_neg,
    intervalIntegral.integral_add hNegB hBdyGrad, intervalIntegral.integral_neg,
    intervalIntegral.integral_add hIntGrad hBdyGrad]
  linarith

private noncomputable def eaNegIntFaceNode {E F B : Type*}
    (m : ElasticAcousticMesh E F B) (rho cp cs : ScalarParam3 E)
    (E_h H_h : StrainField3 E) (v_h w_h : VelField3 E)
    (f' : F) (k : Fin (m.quadF f').n) (t : ℝ) : ℝ :=
  let L := m.left f'; let R := m.right f'; let x := (m.quadF f').nodes k
  let n := m.intNormal f' x;
  -(eaForwardBoundaryTerm (rho L x) (cp L x) (cs L x) (rho R x) (cp R x) (cs R x) n (-n)
      (E_h L x t) (E_h R x t) (v_h L x t) (v_h R x t) (H_h L x t) (w_h L x t) +
    eaForwardBoundaryTerm (rho R x) (cp R x) (cs R x) (rho L x) (cp L x) (cs L x) (-n) n
      (E_h R x t) (E_h L x t) (v_h R x t) (v_h L x t) (H_h R x t) (w_h R x t))

private noncomputable def eaNegBdyFaceNode {E F B : Type*}
    (m : ElasticAcousticMesh E F B) (rho cp cs : ScalarParam3 E)
    (tBC : B → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (E_h H_h : StrainField3 E) (w_h : VelField3 E)
    (b : B) (k : Fin (m.quadB b).n) (t : ℝ) : ℝ :=
  let e := m.elemB b; let x := (m.quadB b).nodes k; let n := m.bdyNormal b x;
  -eaForwardExteriorBoundaryTerm (rho e x) (cp e x) (cs e x) n (tBC b x t)
    (E_h e x t) (H_h e x t) (w_h e x t)

private lemma eaStateIntFaceRHS_neg_eq {E F B : Type*} [Fintype F]
    (m : ElasticAcousticMesh E F B) (rho cp cs : ScalarParam3 E)
    (E_h H_h : StrainField3 E) (v_h w_h : VelField3 E) (t : ℝ) :
    -eaStateIntFaceRHS m rho cp cs E_h H_h v_h w_h t =
      ∑ f' : F, ∑ k : Fin (m.quadF f').n, (m.quadF f').weights k *
        eaNegIntFaceNode m rho cp cs E_h H_h v_h w_h f' k t := by
  simp only [eaStateIntFaceRHS_def, eaNegIntFaceNode, Acoustic.SpatialQuad.eval_apply,
    ← Finset.sum_neg_distrib, mul_neg]

private lemma eaStateBdyFaceRHS_neg_eq {E F B : Type*} [Fintype B]
    (m : ElasticAcousticMesh E F B) (rho cp cs : ScalarParam3 E)
    (tBC : B → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (E_h H_h : StrainField3 E) (w_h : VelField3 E) (t : ℝ) :
    -eaStateBdyFaceRHS m rho cp cs tBC E_h H_h w_h t =
      ∑ b : B, ∑ k : Fin (m.quadB b).n, (m.quadB b).weights k *
        eaNegBdyFaceNode m rho cp cs tBC E_h H_h w_h b k t := by
  simp only [eaStateBdyFaceRHS_def, eaNegBdyFaceNode, Acoustic.SpatialQuad.eval_apply,
    ← Finset.sum_neg_distrib, mul_neg]

private lemma ea_grad_int_of_cont {T δ : ℝ} (hδ : 0 < δ) {subF gradF : ℝ → ℝ}
    {F' : ℝ × ℝ → ℝ} (hCont : ContinuousOn F' (Metric.closedBall 0 δ ×ˢ Set.uIcc 0 T))
    (hAt0 : ∀ t, F' (0, t) = -subF t + gradF t)
    (hSub : IntervalIntegrable subF volume 0 T) : IntervalIntegrable gradF volume 0 T := by
  have h0 := (hCont.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦
    ⟨Metric.mem_closedBall_self hδ.le, ht⟩).intervalIntegrable (μ := volume)
  exact (h0.add hSub).congr fun t _ ↦ by simp [hAt0]

private lemma ea_lagrangian_split_at {E F B : Type*} [Fintype E] [Fintype F] [Fintype B]
    (m : ElasticAcousticMesh E F B) {T δ s : ℝ} (hs : s ∈ Metric.ball (0 : ℝ) δ)
    (rho cp cs : ScalarParam3 E) (f : VelField3 E)
    (tBC : B → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (jOmega : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (rp rs : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (E_h H_h : StrainField3 E) (v_h w_h : VelField3 E)
    {FI FB : ℝ × ℝ → ℝ}
    (hLhs : IntervalIntegrable (eaStateStrongLHS m rho cp cs f E_h H_h v_h w_h) volume 0 T)
    (hI : ContinuousOn FI (Metric.closedBall 0 δ ×ˢ Set.uIcc 0 T))
    (hIeq : ∀ t, FI (s, t) = -eaStateIntFaceRHS m rho cp cs E_h H_h v_h w_h t)
    (hB : ContinuousOn FB (Metric.closedBall 0 δ ×ˢ Set.uIcc 0 T))
    (hBeq : ∀ t, FB (s, t) = -eaStateBdyFaceRHS m rho cp cs tBC E_h H_h w_h t) :
    eaLagrangian m T rho cp cs f tBC jOmega rp rs E_h H_h v_h w_h =
      eaCost m T cp cs jOmega rp rs v_h +
        ((∫ t in (0 : ℝ)..T, eaStateStrongLHS m rho cp cs f E_h H_h v_h w_h t) +
          ((∫ t in (0 : ℝ)..T, -eaStateIntFaceRHS m rho cp cs E_h H_h v_h w_h t) +
            (∫ t in (0 : ℝ)..T, -eaStateBdyFaceRHS m rho cp cs tBC E_h H_h w_h t))) := by
  have hInt : IntervalIntegrable (eaStateIntFaceRHS m rho cp cs E_h H_h v_h w_h) volume 0 T :=
    ((hI.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦
      ⟨Metric.ball_subset_closedBall hs, ht⟩).intervalIntegrable (μ := volume)).neg.congr
        fun t _ ↦ by simp [hIeq]
  have hBdy : IntervalIntegrable (eaStateBdyFaceRHS m rho cp cs tBC E_h H_h w_h) volume 0 T :=
    ((hB.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦
      ⟨Metric.ball_subset_closedBall hs, ht⟩).intervalIntegrable (μ := volume)).neg.congr
        fun t _ ↦ by simp [hBeq]
  rw [eaLagrangian_def]; simp only [eaStrongResidualAt_def, eaStateStrongRHS_def]
  rw [intervalIntegral.integral_sub hLhs (hInt.add hBdy), intervalIntegral.integral_add hInt hBdy,
    intervalIntegral.integral_neg, intervalIntegral.integral_neg]; ring

private lemma tensorDiv3_quad {M0 M1 M2 : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (s : ℝ)
    (h0 : ∀ i j, DifferentiableAt ℝ (fun y ↦ M0 y i j) x)
    (h1 : ∀ i j, DifferentiableAt ℝ (fun y ↦ M1 y i j) x)
    (h2 : ∀ i j, DifferentiableAt ℝ (fun y ↦ M2 y i j) x) :
    tensorDiv3 (fun y ↦ M0 y + s • M1 y + s ^ 2 • M2 y) x =
      tensorDiv3 M0 x + s • tensorDiv3 M1 x + s ^ 2 • tensorDiv3 M2 x := by
  have hD1 : ∀ i j, DifferentiableAt ℝ (fun y ↦ (s • M1 y) i j) x := fun i j ↦ by
    simpa only [Matrix.smul_apply, smul_eq_mul] using (h1 i j).const_mul s
  have hD2 : ∀ i j, DifferentiableAt ℝ (fun y ↦ (s ^ 2 • M2 y) i j) x := fun i j ↦ by
    simpa only [Matrix.smul_apply, smul_eq_mul] using (h2 i j).const_mul (s ^ 2)
  have hD01 : ∀ i j, DifferentiableAt ℝ (fun y ↦ (M0 y + s • M1 y) i j) x := fun i j ↦
    (h0 i j).add (hD1 i j)
  rw [tensorDiv3_add hD01 hD2, tensorDiv3_add h0 hD1, tensorDiv3_smul, tensorDiv3_smul]

private lemma hasDerivAt_eaNegIntFaceNode_cp {E F B : Type*}
    (m : ElasticAcousticMesh E F B) (rho cp cs cpTilde : ScalarParam3 E)
    (E_h H_h : StrainField3 E) (v_h w_h : VelField3 E)
    (f' : F) (k : Fin (m.quadF f').n) (s t : ℝ)
    (hDen : let L := m.left f'; let R := m.right f'; let x := (m.quadF f').nodes k
      rho L x * (cp L x + s * cpTilde L x) + rho R x * (cp R x + s * cpTilde R x) ≠ 0)
    (hHL : (H_h (m.left f') ((m.quadF f').nodes k) t).IsSymm)
    (hHR : (H_h (m.right f') ((m.quadF f').nodes k) t).IsSymm) :
    let L := m.left f'; let R := m.right f'
    let x := (m.quadF f').nodes k; let n := m.intNormal f' x
    HasDerivAt (fun y ↦ eaNegIntFaceNode m rho (fun e z ↦ cp e z + y * cpTilde e z) cs
        E_h H_h v_h w_h f' k t)
      (cpTilde L x * (-eaStateSubTermCp (rho L x) (cp L x + s * cpTilde L x) (cs L x)
          (rho R x) (cp R x + s * cpTilde R x) (cs R x) n
          (E_h L x t) (E_h R x t) (H_h L x t) (v_h L x t) (v_h R x t) +
        eaFaceGradCp (rho L x) (cp L x + s * cpTilde L x) (cs L x)
          (rho R x) (cp R x + s * cpTilde R x) (cs R x) n (-n)
          (E_h L x t) (E_h R x t) (H_h L x t) (H_h R x t) (v_h L x t) (v_h R x t)
          (w_h L x t) (w_h R x t)) +
        cpTilde R x * (-eaStateSubTermCp (rho R x) (cp R x + s * cpTilde R x) (cs R x)
          (rho L x) (cp L x + s * cpTilde L x) (cs L x) (-n)
          (E_h R x t) (E_h L x t) (H_h R x t) (v_h R x t) (v_h L x t) +
        eaFaceGradCp (rho R x) (cp R x + s * cpTilde R x) (cs R x)
          (rho L x) (cp L x + s * cpTilde L x) (cs L x) (-n) n
          (E_h R x t) (E_h L x t) (H_h R x t) (H_h L x t) (v_h R x t) (v_h L x t)
          (w_h R x t) (w_h L x t))) s := by
  intro L R x n
  have hBase := ea_face_deriv_cp_two_sided (csL := cs L x) (csR := cs R x)
    (ctL := cpTilde L x) (ctR := cpTilde R x) (EL := E_h L x t) (ER := E_h R x t)
    hDen (m.intNormal_norm f' x) hHL hHR (v_h L x t) (v_h R x t) (w_h L x t) (w_h R x t)
  have hShift : HasDerivAt (fun y : ℝ ↦ y - s) 1 s := by simpa using (hasDerivAt_id s).sub_const s
  have hComp := HasDerivAt.comp s (h := fun y : ℝ ↦ y - s) (by rw [sub_self]; exact hBase) hShift
  refine (hComp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_))
    |>.congr_deriv (by ring)
  dsimp only [Function.comp_def, eaNegIntFaceNode, L, R, x, n]
  rw [show cp L x + s * cpTilde L x + (y - s) * cpTilde L x = cp L x + y * cpTilde L x from by ring,
    show cp R x + s * cpTilde R x + (y - s) * cpTilde R x = cp R x + y * cpTilde R x from by ring]

private lemma hasDerivAt_eaNegBdyFaceNode_cp {E F B : Type*}
    (m : ElasticAcousticMesh E F B) (rho cp cs cpTilde : ScalarParam3 E)
    (tBC : B → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (E_h H_h : StrainField3 E) (w_h : VelField3 E) (b : B) (k : Fin (m.quadB b).n) (s t : ℝ)
    (hDen : let e := m.elemB b; let x := (m.quadB b).nodes k
      rho e x * (cp e x + s * cpTilde e x) ≠ 0)
    (hH : (H_h (m.elemB b) ((m.quadB b).nodes k) t).IsSymm) :
    let e := m.elemB b; let x := (m.quadB b).nodes k; let n := m.bdyNormal b x
    HasDerivAt (fun y ↦ eaNegBdyFaceNode m rho (fun e' z ↦ cp e' z + y * cpTilde e' z) cs
        tBC E_h H_h w_h b k t)
      (cpTilde e x * (-eaBdyStateSubTermCp (rho e x) (cp e x + s * cpTilde e x) (cs e x) n
          (tBC b x t) (E_h e x t) (H_h e x t) +
        eaBdyFaceGradCp (rho e x) (cp e x + s * cpTilde e x) (cs e x) n
          (tBC b x t) (E_h e x t) (H_h e x t) (w_h e x t))) s := by
  intro e x n
  have hBase := ea_bdy_face_deriv_cp (cs := cs e x) (EM := E_h e x t)
    hDen (m.bdyNormal_norm b x) (tBC b x t) hH (w_h e x t)
  have hLine : HasDerivAt (fun y : ℝ ↦ cp e x + y * cpTilde e x) (cpTilde e x) s := by
    simpa using ((hasDerivAt_id s).mul_const (cpTilde e x)).const_add (cp e x)
  refine ((hBase.comp s hLine).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_; ring

private lemma hasDerivAt_eaNegIntFaceNode_cs {E F B : Type*}
    (m : ElasticAcousticMesh E F B) (rho cp cs csTilde : ScalarParam3 E)
    (E_h H_h : StrainField3 E) (v_h w_h : VelField3 E) (f' : F) (k : Fin (m.quadF f').n) (s t : ℝ)
    (hAcZero : ∀ e x, cs e x = 0 → csTilde e x = 0)
    (hCsNz : ∀ e x, cs e x ≠ 0 → cs e x + s * csTilde e x ≠ 0)
    (hDenP : let L := m.left f'; let R := m.right f'; let x := (m.quadF f').nodes k
      rho L x * cp L x + rho R x * cp R x ≠ 0)
    (hDenS : let L := m.left f'; let R := m.right f'; let x := (m.quadF f').nodes k
      (cs L x ≠ 0 ∨ cs R x ≠ 0) →
        rho L x * (cs L x + s * csTilde L x) + rho R x * (cs R x + s * csTilde R x) ≠ 0)
    (hHL : (H_h (m.left f') ((m.quadF f').nodes k) t).IsSymm)
    (hHR : (H_h (m.right f') ((m.quadF f').nodes k) t).IsSymm) :
    let L := m.left f'; let R := m.right f'
    let x := (m.quadF f').nodes k; let n := m.intNormal f' x
    HasDerivAt (fun y ↦ eaNegIntFaceNode m rho cp (fun e z ↦ cs e z + y * csTilde e z)
        E_h H_h v_h w_h f' k t)
      (csTilde L x * (-eaStateSubTermCs (rho L x) (cp L x) (cs L x + s * csTilde L x)
          (rho R x) (cp R x) (cs R x + s * csTilde R x) n
          (E_h L x t) (E_h R x t) (H_h L x t) (v_h L x t) (v_h R x t) +
        eaFaceGradCs (rho L x) (cp L x) (cs L x + s * csTilde L x)
          (rho R x) (cp R x) (cs R x + s * csTilde R x) n (-n)
          (E_h L x t) (E_h R x t) (H_h L x t) (H_h R x t) (v_h L x t) (v_h R x t)
          (w_h L x t) (w_h R x t)) +
        csTilde R x * (-eaStateSubTermCs (rho R x) (cp R x) (cs R x + s * csTilde R x)
          (rho L x) (cp L x) (cs L x + s * csTilde L x) (-n)
          (E_h R x t) (E_h L x t) (H_h R x t) (v_h R x t) (v_h L x t) +
        eaFaceGradCs (rho R x) (cp R x) (cs R x + s * csTilde R x)
          (rho L x) (cp L x) (cs L x + s * csTilde L x) (-n) n
          (E_h R x t) (E_h L x t) (H_h R x t) (H_h L x t) (v_h R x t) (v_h L x t)
          (w_h R x t) (w_h L x t))) s := by
  intro L R x n
  have hAcL : cs L x + s * csTilde L x = 0 → csTilde L x = 0 := fun h0 ↦ by
    by_contra hne; exact hne (hAcZero L x (by by_contra hcs; exact hCsNz L x hcs h0))
  have hAcR : cs R x + s * csTilde R x = 0 → csTilde R x = 0 := fun h0 ↦ by
    by_contra hne; exact hne (hAcZero R x (by by_contra hcs; exact hCsNz R x hcs h0))
  have hDenS' : (cs L x + s * csTilde L x ≠ 0 ∨ cs R x + s * csTilde R x ≠ 0) →
      rho L x * (cs L x + s * csTilde L x) + rho R x * (cs R x + s * csTilde R x) ≠ 0 := by
    intro hor; refine hDenS ?_
    rcases hor with hL | hR
    · left; intro h0; exact hL (by rw [h0, hAcZero L x h0]; ring)
    · right; intro h0; exact hR (by rw [h0, hAcZero R x h0]; ring)
  have hBase := ea_face_deriv_cs_two_sided (ctL := csTilde L x) (ctR := csTilde R x)
    (EL := E_h L x t) (ER := E_h R x t)
    hDenP hDenS' hAcL hAcR (m.intNormal_norm f' x) hHL hHR (v_h L x t) (v_h R x t) (w_h L x t)
    (w_h R x t)
  have hShift : HasDerivAt (fun y : ℝ ↦ y - s) 1 s := by simpa using (hasDerivAt_id s).sub_const s
  have hComp := HasDerivAt.comp s (h := fun y : ℝ ↦ y - s) (by rw [sub_self]; exact hBase) hShift
  refine (hComp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_))
    |>.congr_deriv (by ring)
  dsimp only [Function.comp_def, eaNegIntFaceNode, L, R, x, n]
  rw [show cs L x + s * csTilde L x + (y - s) * csTilde L x = cs L x + y * csTilde L x from by ring,
    show cs R x + s * csTilde R x + (y - s) * csTilde R x = cs R x + y * csTilde R x from by ring]

private lemma hasDerivAt_eaNegBdyFaceNode_cs {E F B : Type*}
    (m : ElasticAcousticMesh E F B) (rho cp cs csTilde : ScalarParam3 E)
    (tBC : B → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (E_h H_h : StrainField3 E) (w_h : VelField3 E) (b : B) (k : Fin (m.quadB b).n) (s t : ℝ)
    (hAcZero : ∀ e x, cs e x = 0 → csTilde e x = 0)
    (hCsNz : ∀ e x, cs e x ≠ 0 → cs e x + s * csTilde e x ≠ 0)
    (hDenP : let e := m.elemB b; let x := (m.quadB b).nodes k; cs e x ≠ 0 → rho e x * cp e x ≠ 0)
    (hDenS : let e := m.elemB b; let x := (m.quadB b).nodes k
      cs e x ≠ 0 → rho e x * (cs e x + s * csTilde e x) ≠ 0)
    (hH : (H_h (m.elemB b) ((m.quadB b).nodes k) t).IsSymm) :
    let e := m.elemB b; let x := (m.quadB b).nodes k; let n := m.bdyNormal b x
    HasDerivAt (fun y ↦ eaNegBdyFaceNode m rho cp (fun e' z ↦ cs e' z + y * csTilde e' z)
        tBC E_h H_h w_h b k t)
      (csTilde e x * (-eaBdyStateSubTermCs (rho e x) (cp e x) (cs e x + s * csTilde e x) n
          (tBC b x t) (E_h e x t) (H_h e x t) +
        eaBdyFaceGradCs (rho e x) (cp e x) (cs e x + s * csTilde e x) n
          (tBC b x t) (E_h e x t) (H_h e x t) (w_h e x t))) s := by
  intro e x n
  by_cases hcs0 : cs e x = 0
  · have hct0 : csTilde e x = 0 := hAcZero e x hcs0
    have hEq : (fun y ↦ eaNegBdyFaceNode m rho cp (fun e' z ↦ cs e' z + y * csTilde e' z)
        tBC E_h H_h w_h b k t) = fun _ ↦ eaNegBdyFaceNode m rho cp cs tBC E_h H_h w_h b k t := by
      ext y; simp [eaNegBdyFaceNode, e, x, hct0]
    rw [hEq, hct0, zero_mul]; exact hasDerivAt_const s _
  · have hBase := ea_bdy_face_deriv_cs (EM := E_h e x t)
      (hDenP hcs0) (hDenS hcs0) (hCsNz e x hcs0) (m.bdyNormal_norm b x) (tBC b x t) hH (w_h e x t)
    have hLine : HasDerivAt (fun y : ℝ ↦ cs e x + y * csTilde e x) (csTilde e x) s := by
      simpa using ((hasDerivAt_id s).mul_const (csTilde e x)).const_add (cs e x)
    refine ((hBase.comp s hLine).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_; ring

/-- **Assembled 3D `c_p`-gradient theorem (Eq. (53a)–(53b), lines 1886–1917)**:
differentiating `eaLagrangian` with respect to the (possibly discontinuous) compressional wave speed
`c_p` in direction `c̃_p` via the pointwise face theorems `ea_face_deriv_cp_two_sided` and
`ea_bdy_face_deriv_cp`, and substituting the strong-form state equation Eq. (49)
(`IsEAStateSolution`) tested with `H_hat = (2 c_p c̃_p tr(H_h) / (3 c_p² - 4 c_s²)) I`,
yields `eaAssembledGradCp` verbatim. -/
theorem ea_lagrangian_var_cp {E F B : Type*} [Fintype E] [Fintype F] [Fintype B]
    (m : ElasticAcousticMesh E F B) {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (Ph : Submodule ℝ (E → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ))
    (Qh : Submodule ℝ (E → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)))
    (rho cp cs cpTilde : ScalarParam3 E) (f : VelField3 E)
    (tBC : B → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (jOmega : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (rp rs : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (E_h H_h : StrainField3 E) (v_h w_h : VelField3 E)
    (hState : IsEAStateSolution m T Ph Qh rho cp cs f tBC E_h v_h)
    (hH_symm : ∀ e x, ∀ t ∈ Set.uIcc (0 : ℝ) T, (H_h e x t).IsSymm)
    (hBulk : ∀ e x, 3 * (cp e x) ^ 2 - 4 * (cs e x) ^ 2 ≠ 0)
    (hIntDenom : ∀ f' k, ∀ s ∈ Metric.ball (0 : ℝ) δ,
      let L := m.left f'; let R := m.right f'; let x := (m.quadF f').nodes k
      rho L x * (cp L x + s * cpTilde L x) + rho R x * (cp R x + s * cpTilde R x) ≠ 0)
    (hBdyDenom : ∀ b k, ∀ s ∈ Metric.ball (0 : ℝ) δ,
      let e := m.elemB b; let x := (m.quadB b).nodes k
      rho e x * (cp e x + s * cpTilde e x) ≠ 0)
    (hTestMem : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      (fun e x ↦ ((2 * cp e x * cpTilde e x * Matrix.trace (H_h e x t)) /
        (3 * (cp e x) ^ 2 - 4 * (cs e x) ^ 2)) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∈ Ph)
    (hrp : ∀ e k, HasDerivAt (rp ((m.quadE e).nodes k))
      (deriv (rp ((m.quadE e).nodes k)) (cp e ((m.quadE e).nodes k))) (cp e ((m.quadE e).nodes k)))
    (hCE_diff : ∀ e k, ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i j : Fin 3,
      DifferentiableAt ℝ (fun y ↦ waveConstitutive (rho e y) (cp e y) (cs e y) (E_h e y t) i j)
        ((m.quadE e).nodes k))
    (hC1_diff : ∀ e k, ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i j : Fin 3,
      DifferentiableAt ℝ (fun y ↦ ((2 * rho e y * cp e y * cpTilde e y * Matrix.trace (E_h e y t)) •
        (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j) ((m.quadE e).nodes k))
    (hC2_diff : ∀ e k, ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i j : Fin 3,
      DifferentiableAt ℝ (fun y ↦ ((rho e y * (cpTilde e y) ^ 2 * Matrix.trace (E_h e y t)) •
        (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j) ((m.quadE e).nodes k))
    (hVol0 : IntervalIntegrable (eaStateStrongLHS m rho cp cs f E_h H_h v_h w_h) volume 0 T)
    (hVolSub : IntervalIntegrable (fun t ↦ ∑ e : E, (m.quadE e).eval fun x ↦
      frobInner (strainTimeDeriv3 (E_h e) x t - symGrad3 (fun y ↦ v_h e y t) x)
        ((2 * rho e x * cp e x * cpTilde e x * Matrix.trace (H_h e x t)) •
          (1 : Matrix (Fin 3) (Fin 3) ℝ))) volume 0 T)
    (hVolGrad : IntervalIntegrable (fun t ↦ ∑ e : E, (m.quadE e).eval fun x ↦
      eaGradVolCp rho cp cpTilde E_h w_h e x t) volume 0 T)
    (hVol2 : IntervalIntegrable (fun t ↦ ∑ e : E, (m.quadE e).eval fun x ↦
      frobInner (strainTimeDeriv3 (E_h e) x t - symGrad3 (fun y ↦ v_h e y t) x)
          ((rho e x * (cpTilde e x) ^ 2 * Matrix.trace (H_h e x t)) •
            (1 : Matrix (Fin 3) (Fin 3) ℝ)) -
        ⟪scalarGrad3 (fun y ↦ rho e y * (cpTilde e y) ^ 2 * Matrix.trace (E_h e y t)) x,
          w_h e x t⟫) volume 0 T)
    (hIntFace_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      -eaStateIntFaceRHS m rho (fun e x ↦ cp e x + p.1 * cpTilde e x) cs E_h H_h v_h w_h p.2)
      (Metric.closedBall 0 δ ×ˢ Set.uIcc 0 T))
    (hIntFace'_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      -eaIntFaceSubCp m rho (fun e x ↦ cp e x + p.1 * cpTilde e x) cs cpTilde E_h H_h v_h p.2 +
        eaIntFaceGradCp m rho (fun e x ↦ cp e x + p.1 * cpTilde e x) cs cpTilde
          E_h H_h v_h w_h p.2)
      (Metric.closedBall 0 δ ×ˢ Set.uIcc 0 T))
    (hBdyFace_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      -eaStateBdyFaceRHS m rho (fun e x ↦ cp e x + p.1 * cpTilde e x) cs tBC E_h H_h w_h p.2)
      (Metric.closedBall 0 δ ×ˢ Set.uIcc 0 T))
    (hBdyFace'_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      -eaBdyFaceSubCp m rho (fun e x ↦ cp e x + p.1 * cpTilde e x) cs cpTilde tBC E_h H_h p.2 +
        eaBdyFaceGradCpSum m rho (fun e x ↦ cp e x + p.1 * cpTilde e x) cs cpTilde
          tBC E_h H_h w_h p.2)
      (Metric.closedBall 0 δ ×ˢ Set.uIcc 0 T))
    (hIntSub_int : IntervalIntegrable (eaIntFaceSubCp m rho cp cs cpTilde E_h H_h v_h) volume 0 T)
    (hBdySub_int : IntervalIntegrable
      (eaBdyFaceSubCp m rho cp cs cpTilde tBC E_h H_h) volume 0 T) :
    HasDerivAt
      (fun s : ℝ ↦ eaLagrangian m T rho (fun e x ↦ cp e x + s * cpTilde e x) cs f tBC
        jOmega rp rs E_h H_h v_h w_h)
      (eaAssembledGradCp m T rho cp cs cpTilde tBC rp E_h H_h v_h w_h) 0 := by
  have hCostDeriv : HasDerivAt
      (fun s : ℝ ↦ eaCost m T (fun e x ↦ cp e x + s * cpTilde e x) cs jOmega rp rs v_h)
      (∑ e : E, (m.quadE e).eval fun x ↦ deriv (rp x) (cp e x) * cpTilde e x) 0 := by
    simp_rw [eaCost_def]
    exact (((hasDerivAt_const (0 : ℝ) _).fun_add
      (hasDerivAt_quad_reg m cp cpTilde rp hrp)).fun_add
      (hasDerivAt_const (0 : ℝ) _)).congr_deriv (by ring)
  have hVolQuad : ∀ s : ℝ, ∀ t ∈ Set.uIcc (0 : ℝ) T,
      eaStateStrongLHS m rho (fun e x ↦ cp e x + s * cpTilde e x) cs f E_h H_h v_h w_h t =
        eaStateStrongLHS m rho cp cs f E_h H_h v_h w_h t +
        s * ((∑ e : E, (m.quadE e).eval fun x ↦
            frobInner (strainTimeDeriv3 (E_h e) x t - symGrad3 (fun y ↦ v_h e y t) x)
              ((2 * rho e x * cp e x * cpTilde e x * Matrix.trace (H_h e x t)) •
                (1 : Matrix (Fin 3) (Fin 3) ℝ))) +
          (∑ e : E, (m.quadE e).eval fun x ↦ eaGradVolCp rho cp cpTilde E_h w_h e x t)) +
        s ^ 2 * (∑ e : E, (m.quadE e).eval fun x ↦
          frobInner (strainTimeDeriv3 (E_h e) x t - symGrad3 (fun y ↦ v_h e y t) x)
              ((rho e x * (cpTilde e x) ^ 2 * Matrix.trace (H_h e x t)) •
                (1 : Matrix (Fin 3) (Fin 3) ℝ)) -
            ⟪scalarGrad3 (fun y ↦ rho e y * (cpTilde e y) ^ 2 * Matrix.trace (E_h e y t)) x,
              w_h e x t⟫) := fun s t ht ↦ by
    simp only [eaStateStrongLHS_def, eaStateVolIntegrand_def, eaGradVolCp,
      Acoustic.SpatialQuad.eval_apply, mul_add s, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let x := (m.quadE e).nodes k
    have hCH := waveConstitutive_cp_quad (rho e x) (cp e x) (cpTilde e x) (cs e x) s (H_h e x t)
    have hDiv : tensorDiv3 (fun y ↦ waveConstitutive (rho e y) (cp e y + s * cpTilde e y) (cs e y)
          (E_h e y t)) x =
        tensorDiv3 (fun y ↦ waveConstitutive (rho e y) (cp e y) (cs e y) (E_h e y t)) x +
          (2 * s) • scalarGrad3
            (fun y ↦ rho e y * cp e y * cpTilde e y * Matrix.trace (E_h e y t)) x +
          s ^ 2 • scalarGrad3
            (fun y ↦ rho e y * (cpTilde e y) ^ 2 * Matrix.trace (E_h e y t)) x := by
      rw [funext fun y ↦ waveConstitutive_cp_quad (rho e y) (cp e y) (cpTilde e y) (cs e y) s
          (E_h e y t),
        tensorDiv3_quad s (hCE_diff e k t ht) (hC1_diff e k t ht) (hC2_diff e k t ht),
        tensorDiv3_smul_one_eq_scalarGrad3, tensorDiv3_smul_one_eq_scalarGrad3]
      have h2 : scalarGrad3 (fun y ↦ 2 * rho e y * cp e y * cpTilde e y * Matrix.trace (E_h e y t))
          x = (2 : ℝ) • scalarGrad3
            (fun y ↦ rho e y * cp e y * cpTilde e y * Matrix.trace (E_h e y t)) x := by
        ext i; simp only [scalarGrad3_apply, PiLp.smul_apply, smul_eq_mul]
        rw [show (fun y ↦ 2 * rho e y * cp e y * cpTilde e y * Matrix.trace (E_h e y t)) =
            fun y ↦ 2 * (rho e y * cp e y * cpTilde e y * Matrix.trace (E_h e y t)) from
            funext fun y ↦ by ring, eaPartialDeriv3_smul]
      rw [h2, smul_smul, mul_comm s 2]
    have hVSub : rho e x • velTimeDeriv3 (v_h e) x t -
          (tensorDiv3 (fun y ↦ waveConstitutive (rho e y) (cp e y + s * cpTilde e y) (cs e y)
            (E_h e y t)) x + f e x t) =
        (rho e x • velTimeDeriv3 (v_h e) x t -
          (tensorDiv3 (fun y ↦ waveConstitutive (rho e y) (cp e y) (cs e y) (E_h e y t)) x +
            f e x t)) -
        (2 * s) • scalarGrad3
          (fun y ↦ rho e y * cp e y * cpTilde e y * Matrix.trace (E_h e y t)) x -
        s ^ 2 • scalarGrad3
          (fun y ↦ rho e y * (cpTilde e y) ^ 2 * Matrix.trace (E_h e y t)) x := by rw [hDiv]; abel
    change (m.quadE e).weights k *
      (frobInner (strainTimeDeriv3 (E_h e) x t - symGrad3 (fun y ↦ v_h e y t) x)
          (waveConstitutive (rho e x) (cp e x + s * cpTilde e x) (cs e x) (H_h e x t)) +
        ⟪rho e x • velTimeDeriv3 (v_h e) x t -
          (tensorDiv3 (fun y ↦ waveConstitutive (rho e y) (cp e y + s * cpTilde e y) (cs e y)
            (E_h e y t)) x + f e x t), w_h e x t⟫) = _
    rw [hCH, hVSub]
    simp only [frobInner_add_right, frobInner_smul_right, inner_sub_left, inner_smul_left,
      starRingEnd_apply, star_trivial]; ring
  have hVolDeriv : HasDerivAt
      (fun s : ℝ ↦ ∫ t in (0 : ℝ)..T,
        eaStateStrongLHS m rho (fun e x ↦ cp e x + s * cpTilde e x) cs f E_h H_h v_h w_h t)
      (∫ t in (0 : ℝ)..T,
        ((∑ e : E, (m.quadE e).eval fun x ↦
            frobInner (strainTimeDeriv3 (E_h e) x t - symGrad3 (fun y ↦ v_h e y t) x)
              ((2 * rho e x * cp e x * cpTilde e x * Matrix.trace (H_h e x t)) •
                (1 : Matrix (Fin 3) (Fin 3) ℝ))) +
          (∑ e : E, (m.quadE e).eval fun x ↦ eaGradVolCp rho cp cpTilde E_h w_h e x t))) 0 := by
    rw [funext fun s ↦ intervalIntegral.integral_congr (hVolQuad s)]
    exact hasDerivAt_quad_integral hVol0 (hVolSub.add hVolGrad) hVol2
  have hIntFaceDeriv : HasDerivAt
      (fun s : ℝ ↦ ∫ t in (0 : ℝ)..T,
        -eaStateIntFaceRHS m rho (fun e x ↦ cp e x + s * cpTilde e x) cs E_h H_h v_h w_h t)
      (∫ t in (0 : ℝ)..T,
        (-eaIntFaceSubCp m rho cp cs cpTilde E_h H_h v_h t +
          eaIntFaceGradCp m rho cp cs cpTilde E_h H_h v_h w_h t)) 0 := by
    have h0 := hasDerivAt_intervalIntegral_of_continuousOn
      (F := fun s t ↦ -eaStateIntFaceRHS m rho (fun e x ↦ cp e x + s * cpTilde e x)
        cs E_h H_h v_h w_h t)
      (F' := fun s t ↦ -eaIntFaceSubCp m rho (fun e x ↦ cp e x + s * cpTilde e x)
        cs cpTilde E_h H_h v_h t +
        eaIntFaceGradCp m rho (fun e x ↦ cp e x + s * cpTilde e x) cs cpTilde E_h H_h v_h w_h t)
      hδ hIntFace_cont hIntFace'_cont fun s hs t ht ↦ by
        simp_rw [eaStateIntFaceRHS_neg_eq]
        refine (HasDerivAt.fun_sum fun f' _ ↦ HasDerivAt.fun_sum fun k _ ↦
          (hasDerivAt_eaNegIntFaceNode_cp m rho cp cs cpTilde E_h H_h v_h w_h f' k s t
            (hIntDenom f' k s hs) (hH_symm _ _ t ht) (hH_symm _ _ t ht)).const_mul _).congr_deriv ?_
        simp only [eaIntFaceSubCp, eaIntFaceGradCp, Acoustic.SpatialQuad.eval_apply,
          ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun f' _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    simpa using h0
  have hBdyFaceDeriv : HasDerivAt
      (fun s : ℝ ↦ ∫ t in (0 : ℝ)..T,
        -eaStateBdyFaceRHS m rho (fun e x ↦ cp e x + s * cpTilde e x) cs tBC E_h H_h w_h t)
      (∫ t in (0 : ℝ)..T,
        (-eaBdyFaceSubCp m rho cp cs cpTilde tBC E_h H_h t +
          eaBdyFaceGradCpSum m rho cp cs cpTilde tBC E_h H_h w_h t)) 0 := by
    have h0 := hasDerivAt_intervalIntegral_of_continuousOn
      (F := fun s t ↦ -eaStateBdyFaceRHS m rho (fun e x ↦ cp e x + s * cpTilde e x)
        cs tBC E_h H_h w_h t)
      (F' := fun s t ↦ -eaBdyFaceSubCp m rho (fun e x ↦ cp e x + s * cpTilde e x)
        cs cpTilde tBC E_h H_h t +
        eaBdyFaceGradCpSum m rho (fun e x ↦ cp e x + s * cpTilde e x) cs cpTilde tBC E_h H_h w_h t)
      hδ hBdyFace_cont hBdyFace'_cont fun s hs t ht ↦ by
        simp_rw [eaStateBdyFaceRHS_neg_eq]
        refine (HasDerivAt.fun_sum fun b _ ↦ HasDerivAt.fun_sum fun k _ ↦
          (hasDerivAt_eaNegBdyFaceNode_cp m rho cp cs cpTilde tBC E_h H_h w_h b k s t
            (hBdyDenom b k s hs) (hH_symm _ _ t ht)).const_mul _).congr_deriv ?_
        simp only [eaBdyFaceSubCp, eaBdyFaceGradCpSum, Acoustic.SpatialQuad.eval_apply,
          ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    simpa using h0
  have hLagSplit :
      (fun s : ℝ ↦ eaLagrangian m T rho (fun e x ↦ cp e x + s * cpTilde e x) cs f tBC
        jOmega rp rs E_h H_h v_h w_h) =ᶠ[𝓝 (0 : ℝ)]
      fun s : ℝ ↦ eaCost m T (fun e x ↦ cp e x + s * cpTilde e x) cs jOmega rp rs v_h +
        ((∫ t in (0 : ℝ)..T, eaStateStrongLHS m rho (fun e x ↦ cp e x + s * cpTilde e x)
            cs f E_h H_h v_h w_h t) +
          ((∫ t in (0 : ℝ)..T, -eaStateIntFaceRHS m rho (fun e x ↦ cp e x + s * cpTilde e x)
              cs E_h H_h v_h w_h t) +
            (∫ t in (0 : ℝ)..T, -eaStateBdyFaceRHS m rho (fun e x ↦ cp e x + s * cpTilde e x)
              cs tBC E_h H_h w_h t))) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
    exact ea_lagrangian_split_at m hs rho (fun e x ↦ cp e x + s * cpTilde e x) cs f tBC jOmega rp rs
      E_h H_h v_h w_h (((hVol0.add ((hVolSub.add hVolGrad).const_mul s)).add
        (hVol2.const_mul (s ^ 2))).congr fun t ht ↦ (hVolQuad s t (Set.uIoc_subset_uIcc ht)).symm)
      hIntFace_cont (fun _ ↦ rfl) hBdyFace_cont (fun _ ↦ rfl)
  have hStateCancel : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) T →
      (∑ e : E, (m.quadE e).eval fun x ↦
        frobInner (strainTimeDeriv3 (E_h e) x t - symGrad3 (fun y ↦ v_h e y t) x)
          ((2 * rho e x * cp e x * cpTilde e x * Matrix.trace (H_h e x t)) •
            (1 : Matrix (Fin 3) (Fin 3) ℝ))) -
      (eaIntFaceSubCp m rho cp cs cpTilde E_h H_h v_h t +
        eaBdyFaceSubCp m rho cp cs cpTilde tBC E_h H_h t) = 0 := by
    have hne : ∀ᵐ t ∂volume, t ≠ T := by rw [ae_iff]; simp
    filter_upwards [hne] with t htT hmem
    rw [Set.uIoc_of_le hT.le] at hmem
    have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨hmem.1, lt_of_le_of_ne hmem.2 htT⟩
    let Hhat : E → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ := fun e x ↦
      ((2 * cp e x * cpTilde e x * Matrix.trace (H_h e x t)) /
        (3 * (cp e x) ^ 2 - 4 * (cs e x) ^ 2)) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    have hEq := hState.2 t ht Hhat (hTestMem t ht) 0 Qh.zero_mem
    have hCinv : ∀ e x, waveConstitutive (rho e x) (cp e x) (cs e x) (Hhat e x) =
        (2 * rho e x * cp e x * cpTilde e x * Matrix.trace (H_h e x t)) •
          (1 : Matrix (Fin 3) (Fin 3) ℝ) := fun e x ↦
      waveConstitutive_cp_deriv_inv (hBulk e x) (cpTilde e x) (H_h e x t)
    have hL : eaStateStrongLHS m rho cp cs f E_h (fun e x _ ↦ Hhat e x) v_h (fun _ _ _ ↦ 0) t =
        ∑ e : E, (m.quadE e).eval fun x ↦
          frobInner (strainTimeDeriv3 (E_h e) x t - symGrad3 (fun y ↦ v_h e y t) x)
            ((2 * rho e x * cp e x * cpTilde e x * Matrix.trace (H_h e x t)) •
              (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
      simp only [eaStateStrongLHS_def, eaStateVolIntegrand_def, inner_zero_right, add_zero, hCinv]
    have hRI : eaStateIntFaceRHS m rho cp cs E_h (fun e x _ ↦ Hhat e x) v_h (fun _ _ _ ↦ 0) t =
        eaIntFaceSubCp m rho cp cs cpTilde E_h H_h v_h t := by
      simp only [eaStateIntFaceRHS_def, eaIntFaceSubCp, eaForwardBoundaryTerm_def, inner_zero_right,
        add_zero, eaStateSubTermCp_def, hCinv, Acoustic.SpatialQuad.eval_apply]
      refine Finset.sum_congr rfl fun f' _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1; simp only [frobInner_smul_right, neg_neg]; ring
    have hRB : eaStateBdyFaceRHS m rho cp cs tBC E_h (fun e x _ ↦ Hhat e x) (fun _ _ _ ↦ 0) t =
        eaBdyFaceSubCp m rho cp cs cpTilde tBC E_h H_h t := by
      simp only [eaStateBdyFaceRHS_def, eaBdyFaceSubCp, eaForwardExteriorBoundaryTerm_def,
        inner_zero_right, add_zero, eaBdyStateSubTermCp_def, hCinv, Acoustic.SpatialQuad.eval_apply]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1; simp only [frobInner_smul_right]; ring
    simp only [eaStateStrongRHS_def, Pi.zero_apply] at hEq; rw [hL, hRI, hRB] at hEq
    exact sub_eq_zero.mpr hEq
  have hIntGrad_int := ea_grad_int_of_cont (gradF := eaIntFaceGradCp m rho cp cs cpTilde
    E_h H_h v_h w_h) hδ hIntFace'_cont (fun _ ↦ by simp) hIntSub_int
  have hBdyGrad_int := ea_grad_int_of_cont (gradF := eaBdyFaceGradCpSum m rho cp cs cpTilde
    tBC E_h H_h w_h) hδ hBdyFace'_cont (fun _ ↦ by simp) hBdySub_int
  refine ((hCostDeriv.add (hVolDeriv.add (hIntFaceDeriv.add hBdyFaceDeriv)))
    |>.congr_of_eventuallyEq hLagSplit).congr_deriv ?_
  rw [eaAssembledGradCp]
  exact ea_cancel_combine hVolSub hVolGrad hIntSub_int hIntGrad_int hBdySub_int hBdyGrad_int
    (by rw [intervalIntegral.integral_congr_ae hStateCancel, intervalIntegral.integral_zero])

/-- **Assembled 3D `c_s`-gradient theorem (Eq. (54a)–(54b), lines 1919–1950)**:
differentiating `eaLagrangian` with respect to the (possibly discontinuous) shear wave speed
`c_s` in direction `c̃_s` (vanishing on acoustic nodes `c_s = 0`) via `ea_face_deriv_cs_two_sided`
and `ea_bdy_face_deriv_cs`, and substituting the strong-form state equation Eq. (49)
(`IsEAStateSolution`) tested with
`H_hat = (2 c̃_s / c_s)(H_h - (c_p² / (3 c_p² - 4 c_s²)) tr(H_h) I)` on elastic nodes (`0` on
acoustic nodes), yields `eaAssembledGradCs` verbatim. -/
theorem ea_lagrangian_var_cs {E F B : Type*} [Fintype E] [Fintype F] [Fintype B]
    (m : ElasticAcousticMesh E F B) {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (Ph : Submodule ℝ (E → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ))
    (Qh : Submodule ℝ (E → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)))
    (rho cp cs csTilde : ScalarParam3 E) (f : VelField3 E)
    (tBC : B → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (jOmega : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (rp rs : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (E_h H_h : StrainField3 E) (v_h w_h : VelField3 E)
    (hState : IsEAStateSolution m T Ph Qh rho cp cs f tBC E_h v_h)
    (hH_symm : ∀ e x, ∀ t ∈ Set.uIcc (0 : ℝ) T, (H_h e x t).IsSymm)
    (hAcZero : ∀ e x, cs e x = 0 → csTilde e x = 0)
    (hBulk : ∀ e x, cs e x ≠ 0 → 3 * (cp e x) ^ 2 - 4 * (cs e x) ^ 2 ≠ 0)
    (hCsNz : ∀ e x, ∀ s ∈ Metric.ball (0 : ℝ) δ, cs e x ≠ 0 → cs e x + s * csTilde e x ≠ 0)
    (hIntDenomP : ∀ f' k,
      let L := m.left f'; let R := m.right f'; let x := (m.quadF f').nodes k
      rho L x * cp L x + rho R x * cp R x ≠ 0)
    (hIntDenomS : ∀ f' k, ∀ s ∈ Metric.ball (0 : ℝ) δ,
      let L := m.left f'; let R := m.right f'; let x := (m.quadF f').nodes k
      (cs L x ≠ 0 ∨ cs R x ≠ 0) →
        rho L x * (cs L x + s * csTilde L x) + rho R x * (cs R x + s * csTilde R x) ≠ 0)
    (hBdyDenomP : ∀ b k,
      let e := m.elemB b; let x := (m.quadB b).nodes k
      cs e x ≠ 0 → rho e x * cp e x ≠ 0)
    (hBdyDenomS : ∀ b k, ∀ s ∈ Metric.ball (0 : ℝ) δ,
      let e := m.elemB b; let x := (m.quadB b).nodes k
      cs e x ≠ 0 → rho e x * (cs e x + s * csTilde e x) ≠ 0)
    (hTestMem : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      (fun e x ↦ if cs e x = 0 then (0 : Matrix (Fin 3) (Fin 3) ℝ) else
        (2 * csTilde e x / cs e x) •
          (H_h e x t - (((cp e x) ^ 2 / (3 * (cp e x) ^ 2 - 4 * (cs e x) ^ 2)) *
            Matrix.trace (H_h e x t)) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) ∈ Ph)
    (hrs : ∀ e k, HasDerivAt (rs ((m.quadE e).nodes k))
      (deriv (rs ((m.quadE e).nodes k)) (cs e ((m.quadE e).nodes k))) (cs e ((m.quadE e).nodes k)))
    (hCE_diff : ∀ e k, ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i j : Fin 3,
      DifferentiableAt ℝ (fun y ↦ waveConstitutive (rho e y) (cp e y) (cs e y) (E_h e y t) i j)
        ((m.quadE e).nodes k))
    (hC1_diff : ∀ e k, ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i j : Fin 3,
      DifferentiableAt ℝ (fun y ↦ ((4 * rho e y * cs e y * csTilde e y) •
        (E_h e y t - Matrix.trace (E_h e y t) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) i j)
        ((m.quadE e).nodes k))
    (hC2_diff : ∀ e k, ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i j : Fin 3,
      DifferentiableAt ℝ (fun y ↦ ((2 * rho e y * (csTilde e y) ^ 2) •
        (E_h e y t - Matrix.trace (E_h e y t) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) i j)
        ((m.quadE e).nodes k))
    (hVol0 : IntervalIntegrable (eaStateStrongLHS m rho cp cs f E_h H_h v_h w_h) volume 0 T)
    (hVolSub : IntervalIntegrable (fun t ↦ ∑ e : E, (m.quadE e).eval fun x ↦
      frobInner (strainTimeDeriv3 (E_h e) x t - symGrad3 (fun y ↦ v_h e y t) x)
        ((4 * rho e x * cs e x * csTilde e x) •
          (H_h e x t - Matrix.trace (H_h e x t) • (1 : Matrix (Fin 3) (Fin 3) ℝ)))) volume 0 T)
    (hVolGrad : IntervalIntegrable (fun t ↦ ∑ e : E, (m.quadE e).eval fun x ↦
      eaGradVolCs rho cs csTilde E_h w_h e x t) volume 0 T)
    (hVol2 : IntervalIntegrable (fun t ↦ ∑ e : E, (m.quadE e).eval fun x ↦
      frobInner (strainTimeDeriv3 (E_h e) x t - symGrad3 (fun y ↦ v_h e y t) x)
          ((2 * rho e x * (csTilde e x) ^ 2) •
            (H_h e x t - Matrix.trace (H_h e x t) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) -
        2 * ⟪tensorDiv3 (fun y ↦ (rho e y * (csTilde e y) ^ 2) •
            (E_h e y t - Matrix.trace (E_h e y t) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) x,
          w_h e x t⟫) volume 0 T)
    (hIntFace_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      -eaStateIntFaceRHS m rho cp (fun e x ↦ cs e x + p.1 * csTilde e x) E_h H_h v_h w_h p.2)
      (Metric.closedBall 0 δ ×ˢ Set.uIcc 0 T))
    (hIntFace'_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      -eaIntFaceSubCs m rho cp (fun e x ↦ cs e x + p.1 * csTilde e x) csTilde E_h H_h v_h p.2 +
        eaIntFaceGradCs m rho cp (fun e x ↦ cs e x + p.1 * csTilde e x) csTilde
          E_h H_h v_h w_h p.2)
      (Metric.closedBall 0 δ ×ˢ Set.uIcc 0 T))
    (hBdyFace_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      -eaStateBdyFaceRHS m rho cp (fun e x ↦ cs e x + p.1 * csTilde e x) tBC E_h H_h w_h p.2)
      (Metric.closedBall 0 δ ×ˢ Set.uIcc 0 T))
    (hBdyFace'_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      -eaBdyFaceSubCs m rho cp (fun e x ↦ cs e x + p.1 * csTilde e x) csTilde tBC E_h H_h p.2 +
        eaBdyFaceGradCsSum m rho cp (fun e x ↦ cs e x + p.1 * csTilde e x) csTilde
          tBC E_h H_h w_h p.2)
      (Metric.closedBall 0 δ ×ˢ Set.uIcc 0 T))
    (hIntSub_int : IntervalIntegrable (eaIntFaceSubCs m rho cp cs csTilde E_h H_h v_h) volume 0 T)
    (hBdySub_int : IntervalIntegrable
      (eaBdyFaceSubCs m rho cp cs csTilde tBC E_h H_h) volume 0 T) :
    HasDerivAt
      (fun s : ℝ ↦ eaLagrangian m T rho cp (fun e x ↦ cs e x + s * csTilde e x) f tBC
        jOmega rp rs E_h H_h v_h w_h)
      (eaAssembledGradCs m T rho cp cs csTilde tBC rs E_h H_h v_h w_h) 0 := by
  have hCostDeriv : HasDerivAt
      (fun s : ℝ ↦ eaCost m T cp (fun e x ↦ cs e x + s * csTilde e x) jOmega rp rs v_h)
      (∑ e : E, (m.quadE e).eval fun x ↦ deriv (rs x) (cs e x) * csTilde e x) 0 := by
    simp_rw [eaCost_def]
    exact ((hasDerivAt_const (0 : ℝ) _).fun_add
      (hasDerivAt_quad_reg m cs csTilde rs hrs)).congr_deriv (by ring)
  have hVolQuad : ∀ s : ℝ, ∀ t ∈ Set.uIcc (0 : ℝ) T,
      eaStateStrongLHS m rho cp (fun e x ↦ cs e x + s * csTilde e x) f E_h H_h v_h w_h t =
        eaStateStrongLHS m rho cp cs f E_h H_h v_h w_h t +
        s * ((∑ e : E, (m.quadE e).eval fun x ↦
            frobInner (strainTimeDeriv3 (E_h e) x t - symGrad3 (fun y ↦ v_h e y t) x)
              ((4 * rho e x * cs e x * csTilde e x) •
                (H_h e x t - Matrix.trace (H_h e x t) • (1 : Matrix (Fin 3) (Fin 3) ℝ)))) +
          (∑ e : E, (m.quadE e).eval fun x ↦ eaGradVolCs rho cs csTilde E_h w_h e x t)) +
        s ^ 2 * (∑ e : E, (m.quadE e).eval fun x ↦
          frobInner (strainTimeDeriv3 (E_h e) x t - symGrad3 (fun y ↦ v_h e y t) x)
              ((2 * rho e x * (csTilde e x) ^ 2) •
                (H_h e x t - Matrix.trace (H_h e x t) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) -
            2 * ⟪tensorDiv3 (fun y ↦ (rho e y * (csTilde e y) ^ 2) •
                (E_h e y t - Matrix.trace (E_h e y t) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) x,
              w_h e x t⟫) := fun s t ht ↦ by
    simp only [eaStateStrongLHS_def, eaStateVolIntegrand_def, eaGradVolCs,
      Acoustic.SpatialQuad.eval_apply, mul_add s, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let x := (m.quadE e).nodes k
    have hCH := waveConstitutive_cs_quad (rho e x) (cp e x) (cs e x) (csTilde e x) s (H_h e x t)
    have hDiv : tensorDiv3 (fun y ↦ waveConstitutive (rho e y) (cp e y) (cs e y + s * csTilde e y)
          (E_h e y t)) x =
        tensorDiv3 (fun y ↦ waveConstitutive (rho e y) (cp e y) (cs e y) (E_h e y t)) x +
          (4 * s) • tensorDiv3 (fun y ↦ (rho e y * cs e y * csTilde e y) •
            (E_h e y t - Matrix.trace (E_h e y t) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) x +
          (2 * s ^ 2) • tensorDiv3 (fun y ↦ (rho e y * (csTilde e y) ^ 2) •
            (E_h e y t - Matrix.trace (E_h e y t) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) x := by
      rw [funext fun y ↦ waveConstitutive_cs_quad (rho e y) (cp e y) (cs e y) (csTilde e y) s
          (E_h e y t),
        tensorDiv3_quad s (hCE_diff e k t ht) (hC1_diff e k t ht) (hC2_diff e k t ht)]
      have hMul (c : ℝ) (f g : EuclideanSpace ℝ (Fin 3) → ℝ) (hfg : ∀ y, f y = c * g y) :
          tensorDiv3 (fun y ↦ f y •
              (E_h e y t - Matrix.trace (E_h e y t) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) x =
            c • tensorDiv3 (fun y ↦ g y •
              (E_h e y t - Matrix.trace (E_h e y t) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) x := by
        rw [show (fun y ↦ f y • (E_h e y t - Matrix.trace (E_h e y t) •
              (1 : Matrix (Fin 3) (Fin 3) ℝ))) = fun y ↦ c • (g y • (E_h e y t -
              Matrix.trace (E_h e y t) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) from by
            ext y i j; simp only [Matrix.smul_apply, smul_eq_mul, hfg]; ring, tensorDiv3_smul]
      rw [hMul 4 (fun y ↦ 4 * rho e y * cs e y * csTilde e y)
            (fun y ↦ rho e y * cs e y * csTilde e y) (fun y ↦ by ring),
        hMul 2 (fun y ↦ 2 * rho e y * (csTilde e y) ^ 2)
            (fun y ↦ rho e y * (csTilde e y) ^ 2) (fun y ↦ by ring),
        smul_smul, smul_smul, mul_comm s 4, mul_comm (s ^ 2) 2]
    have hVSub : rho e x • velTimeDeriv3 (v_h e) x t -
          (tensorDiv3 (fun y ↦ waveConstitutive (rho e y) (cp e y) (cs e y + s * csTilde e y)
            (E_h e y t)) x + f e x t) =
        (rho e x • velTimeDeriv3 (v_h e) x t -
          (tensorDiv3 (fun y ↦ waveConstitutive (rho e y) (cp e y) (cs e y) (E_h e y t)) x +
            f e x t)) -
        (4 * s) • tensorDiv3 (fun y ↦ (rho e y * cs e y * csTilde e y) •
          (E_h e y t - Matrix.trace (E_h e y t) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) x -
        (2 * s ^ 2) • tensorDiv3 (fun y ↦ (rho e y * (csTilde e y) ^ 2) •
          (E_h e y t - Matrix.trace (E_h e y t) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) x := by
      rw [hDiv]; abel
    change (m.quadE e).weights k *
      (frobInner (strainTimeDeriv3 (E_h e) x t - symGrad3 (fun y ↦ v_h e y t) x)
          (waveConstitutive (rho e x) (cp e x) (cs e x + s * csTilde e x) (H_h e x t)) +
        ⟪rho e x • velTimeDeriv3 (v_h e) x t -
          (tensorDiv3 (fun y ↦ waveConstitutive (rho e y) (cp e y) (cs e y + s * csTilde e y)
            (E_h e y t)) x + f e x t), w_h e x t⟫) = _
    rw [hCH, hVSub]
    simp only [frobInner_add_right, frobInner_smul_right, inner_sub_left, inner_smul_left,
      starRingEnd_apply, star_trivial]; ring
  have hVolDeriv : HasDerivAt
      (fun s : ℝ ↦ ∫ t in (0 : ℝ)..T,
        eaStateStrongLHS m rho cp (fun e x ↦ cs e x + s * csTilde e x) f E_h H_h v_h w_h t)
      (∫ t in (0 : ℝ)..T,
        ((∑ e : E, (m.quadE e).eval fun x ↦
            frobInner (strainTimeDeriv3 (E_h e) x t - symGrad3 (fun y ↦ v_h e y t) x)
              ((4 * rho e x * cs e x * csTilde e x) •
                (H_h e x t - Matrix.trace (H_h e x t) • (1 : Matrix (Fin 3) (Fin 3) ℝ)))) +
          (∑ e : E, (m.quadE e).eval fun x ↦ eaGradVolCs rho cs csTilde E_h w_h e x t))) 0 := by
    rw [funext fun s ↦ intervalIntegral.integral_congr (hVolQuad s)]
    exact hasDerivAt_quad_integral hVol0 (hVolSub.add hVolGrad) hVol2
  have hIntFaceDeriv : HasDerivAt
      (fun s : ℝ ↦ ∫ t in (0 : ℝ)..T,
        -eaStateIntFaceRHS m rho cp (fun e x ↦ cs e x + s * csTilde e x) E_h H_h v_h w_h t)
      (∫ t in (0 : ℝ)..T,
        (-eaIntFaceSubCs m rho cp cs csTilde E_h H_h v_h t +
          eaIntFaceGradCs m rho cp cs csTilde E_h H_h v_h w_h t)) 0 := by
    have h0 := hasDerivAt_intervalIntegral_of_continuousOn
      (F := fun s t ↦ -eaStateIntFaceRHS m rho cp (fun e x ↦ cs e x + s * csTilde e x)
        E_h H_h v_h w_h t)
      (F' := fun s t ↦ -eaIntFaceSubCs m rho cp (fun e x ↦ cs e x + s * csTilde e x)
        csTilde E_h H_h v_h t +
        eaIntFaceGradCs m rho cp (fun e x ↦ cs e x + s * csTilde e x) csTilde E_h H_h v_h w_h t)
      hδ hIntFace_cont hIntFace'_cont fun s hs t ht ↦ by
        simp_rw [eaStateIntFaceRHS_neg_eq]
        refine (HasDerivAt.fun_sum fun f' _ ↦ HasDerivAt.fun_sum fun k _ ↦
          (hasDerivAt_eaNegIntFaceNode_cs m rho cp cs csTilde E_h H_h v_h w_h f' k s t
            hAcZero (fun e z h ↦ hCsNz e z s hs h) (hIntDenomP f' k) (hIntDenomS f' k s hs)
            (hH_symm _ _ t ht) (hH_symm _ _ t ht)).const_mul _).congr_deriv ?_
        simp only [eaIntFaceSubCs, eaIntFaceGradCs, Acoustic.SpatialQuad.eval_apply,
          ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun f' _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    simpa using h0
  have hBdyFaceDeriv : HasDerivAt
      (fun s : ℝ ↦ ∫ t in (0 : ℝ)..T,
        -eaStateBdyFaceRHS m rho cp (fun e x ↦ cs e x + s * csTilde e x) tBC E_h H_h w_h t)
      (∫ t in (0 : ℝ)..T,
        (-eaBdyFaceSubCs m rho cp cs csTilde tBC E_h H_h t +
          eaBdyFaceGradCsSum m rho cp cs csTilde tBC E_h H_h w_h t)) 0 := by
    have h0 := hasDerivAt_intervalIntegral_of_continuousOn
      (F := fun s t ↦ -eaStateBdyFaceRHS m rho cp (fun e x ↦ cs e x + s * csTilde e x)
        tBC E_h H_h w_h t)
      (F' := fun s t ↦ -eaBdyFaceSubCs m rho cp (fun e x ↦ cs e x + s * csTilde e x)
        csTilde tBC E_h H_h t +
        eaBdyFaceGradCsSum m rho cp (fun e x ↦ cs e x + s * csTilde e x) csTilde tBC E_h H_h w_h t)
      hδ hBdyFace_cont hBdyFace'_cont fun s hs t ht ↦ by
        simp_rw [eaStateBdyFaceRHS_neg_eq]
        refine (HasDerivAt.fun_sum fun b _ ↦ HasDerivAt.fun_sum fun k _ ↦
          (hasDerivAt_eaNegBdyFaceNode_cs m rho cp cs csTilde tBC E_h H_h w_h b k s t
            hAcZero (fun e z h ↦ hCsNz e z s hs h) (hBdyDenomP b k) (hBdyDenomS b k s hs)
            (hH_symm _ _ t ht)).const_mul _).congr_deriv ?_
        simp only [eaBdyFaceSubCs, eaBdyFaceGradCsSum, Acoustic.SpatialQuad.eval_apply,
          ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    simpa using h0
  have hLagSplit :
      (fun s : ℝ ↦ eaLagrangian m T rho cp (fun e x ↦ cs e x + s * csTilde e x) f tBC
        jOmega rp rs E_h H_h v_h w_h) =ᶠ[𝓝 (0 : ℝ)]
      fun s : ℝ ↦ eaCost m T cp (fun e x ↦ cs e x + s * csTilde e x) jOmega rp rs v_h +
        ((∫ t in (0 : ℝ)..T, eaStateStrongLHS m rho cp (fun e x ↦ cs e x + s * csTilde e x)
            f E_h H_h v_h w_h t) +
          ((∫ t in (0 : ℝ)..T, -eaStateIntFaceRHS m rho cp (fun e x ↦ cs e x + s * csTilde e x)
              E_h H_h v_h w_h t) +
            (∫ t in (0 : ℝ)..T, -eaStateBdyFaceRHS m rho cp (fun e x ↦ cs e x + s * csTilde e x)
              tBC E_h H_h w_h t))) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
    exact ea_lagrangian_split_at m hs rho cp (fun e x ↦ cs e x + s * csTilde e x) f tBC jOmega rp rs
      E_h H_h v_h w_h (((hVol0.add ((hVolSub.add hVolGrad).const_mul s)).add
        (hVol2.const_mul (s ^ 2))).congr fun t ht ↦ (hVolQuad s t (Set.uIoc_subset_uIcc ht)).symm)
      hIntFace_cont (fun _ ↦ rfl) hBdyFace_cont (fun _ ↦ rfl)
  have hStateCancel : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) T →
      (∑ e : E, (m.quadE e).eval fun x ↦
        frobInner (strainTimeDeriv3 (E_h e) x t - symGrad3 (fun y ↦ v_h e y t) x)
          ((4 * rho e x * cs e x * csTilde e x) •
            (H_h e x t - Matrix.trace (H_h e x t) • (1 : Matrix (Fin 3) (Fin 3) ℝ)))) -
      (eaIntFaceSubCs m rho cp cs csTilde E_h H_h v_h t +
        eaBdyFaceSubCs m rho cp cs csTilde tBC E_h H_h t) = 0 := by
    have hne : ∀ᵐ t ∂volume, t ≠ T := by rw [ae_iff]; simp
    filter_upwards [hne] with t htT hmem
    rw [Set.uIoc_of_le hT.le] at hmem
    have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨hmem.1, lt_of_le_of_ne hmem.2 htT⟩
    let Hhat : E → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ := fun e x ↦
      if cs e x = 0 then 0 else
        (2 * csTilde e x / cs e x) •
          (H_h e x t - (((cp e x) ^ 2 / (3 * (cp e x) ^ 2 - 4 * (cs e x) ^ 2)) *
            Matrix.trace (H_h e x t)) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    have hEq := hState.2 t ht Hhat (hTestMem t ht) 0 Qh.zero_mem
    have hCinv : ∀ e x, waveConstitutive (rho e x) (cp e x) (cs e x) (Hhat e x) =
        (4 * rho e x * cs e x * csTilde e x) •
          (H_h e x t - Matrix.trace (H_h e x t) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := fun e x ↦ by
      dsimp only [Hhat]
      by_cases hcs0 : cs e x = 0
      · simp [hcs0, hAcZero e x hcs0, waveConstitutive_def, isotropicConstitutive_def]
      · simp only [hcs0, ↓reduceIte]
        exact waveConstitutive_cs_deriv_inv hcs0 (hBulk e x hcs0) (csTilde e x) (H_h e x t)
    have hL : eaStateStrongLHS m rho cp cs f E_h (fun e x _ ↦ Hhat e x) v_h (fun _ _ _ ↦ 0) t =
        ∑ e : E, (m.quadE e).eval fun x ↦
          frobInner (strainTimeDeriv3 (E_h e) x t - symGrad3 (fun y ↦ v_h e y t) x)
            ((4 * rho e x * cs e x * csTilde e x) •
              (H_h e x t - Matrix.trace (H_h e x t) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) := by
      simp only [eaStateStrongLHS_def, eaStateVolIntegrand_def, inner_zero_right, add_zero, hCinv]
    have hRI : eaStateIntFaceRHS m rho cp cs E_h (fun e x _ ↦ Hhat e x) v_h (fun _ _ _ ↦ 0) t =
        eaIntFaceSubCs m rho cp cs csTilde E_h H_h v_h t := by
      simp only [eaStateIntFaceRHS_def, eaIntFaceSubCs, eaForwardBoundaryTerm_def, inner_zero_right,
        add_zero, eaStateSubTermCs_def, hCinv, Acoustic.SpatialQuad.eval_apply]
      refine Finset.sum_congr rfl fun f' _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1; simp only [frobInner_smul_right, neg_neg]; ring
    have hRB : eaStateBdyFaceRHS m rho cp cs tBC E_h (fun e x _ ↦ Hhat e x) (fun _ _ _ ↦ 0) t =
        eaBdyFaceSubCs m rho cp cs csTilde tBC E_h H_h t := by
      simp only [eaStateBdyFaceRHS_def, eaBdyFaceSubCs, eaForwardExteriorBoundaryTerm_def,
        inner_zero_right, add_zero, eaBdyStateSubTermCs_def, hCinv, Acoustic.SpatialQuad.eval_apply]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1; simp only [frobInner_smul_right]; ring
    simp only [eaStateStrongRHS_def, Pi.zero_apply] at hEq; rw [hL, hRI, hRB] at hEq
    exact sub_eq_zero.mpr hEq
  have hIntGrad_int := ea_grad_int_of_cont (gradF := eaIntFaceGradCs m rho cp cs csTilde
    E_h H_h v_h w_h) hδ hIntFace'_cont (fun _ ↦ by simp) hIntSub_int
  have hBdyGrad_int := ea_grad_int_of_cont (gradF := eaBdyFaceGradCsSum m rho cp cs csTilde
    tBC E_h H_h w_h) hδ hBdyFace'_cont (fun _ ↦ by simp) hBdySub_int
  refine ((hCostDeriv.add (hVolDeriv.add (hIntFaceDeriv.add hBdyFaceDeriv)))
    |>.congr_of_eventuallyEq hLagSplit).congr_deriv ?_
  rw [eaAssembledGradCs]
  exact ea_cancel_combine hVolSub hVolGrad hIntSub_int hIntGrad_int hBdySub_int hBdyGrad_int
    (by rw [intervalIntegral.integral_congr_ae hStateCancel, intervalIntegral.integral_zero])

end AssembledGradients

/-! ### 2. Point-Receiver Misfit Derivative (Eq. (51)) and Remark 7 Chain Rule -/

section CostAndRemark7

/-- Exact directional derivative of the point-receiver seismogram misfit `eaPointSourceCost`
(Eq. (51), lines 1809–1815): `d/ds|_{s=0} (1/2) ∑_m ∫_0^T ‖v_m + s ṽ_m - d_m‖² dt
= ∑_m ∫_0^T ⟪v_m - d_m, ṽ_m⟫ dt`. -/
theorem hasDerivAt_eaPointSourceCost {N_rec : ℕ} (T : ℝ)
    (vAtRec vTildeAtRec dObs : Fin N_rec → ℝ → EuclideanSpace ℝ (Fin 3))
    (hv : ∀ m : Fin N_rec, IntervalIntegrable (fun t ↦ ‖vAtRec m t - dObs m t‖ ^ 2) volume 0 T)
    (hcross : ∀ m : Fin N_rec, IntervalIntegrable
      (fun t ↦ ⟪vAtRec m t - dObs m t, vTildeAtRec m t⟫) volume 0 T)
    (ht : ∀ m : Fin N_rec, IntervalIntegrable (fun t ↦ ‖vTildeAtRec m t‖ ^ 2) volume 0 T) :
    HasDerivAt
      (fun s : ℝ ↦ eaPointSourceCost T (fun m t ↦ vAtRec m t + s • vTildeAtRec m t) dObs)
      (∑ m : Fin N_rec, ∫ t in (0 : ℝ)..T, ⟪vAtRec m t - dObs m t, vTildeAtRec m t⟫) 0 := by
  have hQuad : ∀ s : ℝ, eaPointSourceCost T (fun m t ↦ vAtRec m t + s • vTildeAtRec m t) dObs =
      eaPointSourceCost T vAtRec dObs +
        s * (∑ m : Fin N_rec, ∫ t in (0 : ℝ)..T, ⟪vAtRec m t - dObs m t, vTildeAtRec m t⟫) +
        s ^ 2 * ((1 / 2 : ℝ) * ∑ m : Fin N_rec, ∫ t in (0 : ℝ)..T, ‖vTildeAtRec m t‖ ^ 2) := by
    intro s
    simp only [eaPointSourceCost_def, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hPt : ∀ t : ℝ, ‖(vAtRec m t + s • vTildeAtRec m t) - dObs m t‖ ^ 2 =
        ‖vAtRec m t - dObs m t‖ ^ 2 +
          (2 * s) * ⟪vAtRec m t - dObs m t, vTildeAtRec m t⟫ +
          s ^ 2 * ‖vTildeAtRec m t‖ ^ 2 := fun t ↦ by
      have hSub : (vAtRec m t + s • vTildeAtRec m t) - dObs m t =
          (vAtRec m t - dObs m t) + s • vTildeAtRec m t := by abel
      rw [hSub, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]
      ring
    simp_rw [hPt]
    rw [intervalIntegral.integral_add ((hv m).add ((hcross m).const_mul (2 * s)))
          ((ht m).const_mul (s ^ 2)),
      intervalIntegral.integral_add (hv m) ((hcross m).const_mul (2 * s)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
  rw [funext hQuad]
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * (0 : ℝ)) 0 := by
    simpa using hasDerivAt_pow 2 (0 : ℝ)
  exact (((hasDerivAt_const (0 : ℝ) _).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const _)).fun_add
    (hsq.mul_const _)).congr_deriv (by ring)

/-- Map from Lamé parameters `(λ, μ)` to wave speeds `(c_p, c_s)` at density `ρ` (Remark 7). -/
@[expose] noncomputable def lameToWaveSpeeds (rho : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (primaryWaveSpeed rho p.1 p.2, secondaryWaveSpeed rho p.2)

/-- Map from Young's modulus and Poisson's ratio `(E_Y, ν)` to Lamé parameters `(λ, μ)`
(Remark 7): `λ = E_Y ν / ((1 + ν)(1 - 2 ν))`, `μ = E_Y / (2(1 + ν))`. -/
@[expose] noncomputable def youngPoissonToLame (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * p.2 / ((1 + p.2) * (1 - 2 * p.2)), p.1 / (2 * (1 + p.2)))

/-- **Remark 7 (lines 1963–1971) — General parameter chain rule**: if a reduced objective
`J_wave(c_p, c_s)` has Fréchet derivative `(G_p, G_s)` (computed via the unchanged adjoint system)
and `Φ : P → ℝ × ℝ` reparameterizes `(c_p, c_s)` via alternative elastic parameters `p`, then the
directional derivative of `J_wave ∘ Φ` along `pTilde` is
`G_p * DΦ₁(pTilde) + G_s * DΦ₂(pTilde)`. -/
theorem ea_remark7_reparameterization_chain_rule {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {J_wave : ℝ × ℝ → ℝ} {Φ : P → ℝ × ℝ} {p₀ : P}
    {G_p G_s : ℝ} {dΦ : P →L[ℝ] ℝ × ℝ}
    (hJ : HasFDerivAt J_wave
      (G_p • ContinuousLinearMap.fst ℝ ℝ ℝ + G_s • ContinuousLinearMap.snd ℝ ℝ ℝ) (Φ p₀))
    (hΦ : HasFDerivAt Φ dΦ p₀) (pTilde : P) :
    HasDerivAt (fun s : ℝ ↦ J_wave (Φ (p₀ + s • pTilde)))
      (G_p * (dΦ pTilde).1 + G_s * (dΦ pTilde).2) 0 := by
  have hLine : HasDerivAt (fun s : ℝ ↦ p₀ + s • pTilde) pTilde 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const pTilde).const_add p₀
  have hComp := (by simpa using hJ.comp p₀ hΦ : HasFDerivAt (J_wave ∘ Φ) _ (p₀ + (0 : ℝ) • pTilde))
    |>.comp_hasDerivAt (0 : ℝ) hLine
  exact hComp.congr_deriv (by simp [smul_eq_mul])

/-- **Remark 7 (lines 1963–1971) — Lamé parameter chain rule**: reparameterizing `(c_p, c_s)` in
terms of `(λ, μ)` at density `ρ > 0` with `λ + 2μ > 0` and `μ > 0` transforms wave-speed gradients
`(G_p, G_s)` into Lamé gradients
`G_λ = G_p / (2 ρ c_p)` and `G_μ = G_p / (ρ c_p) + G_s / (2 ρ c_s)`. -/
theorem ea_remark7_lame_chain_rule {rho lam mu G_p G_s lamTilde muTilde : ℝ}
    (hrho : 0 < rho) (hbulk : 0 < lam + 2 * mu) (hmu : 0 < mu)
    {J_wave : ℝ × ℝ → ℝ}
    (hJ : HasFDerivAt J_wave
      (G_p • ContinuousLinearMap.fst ℝ ℝ ℝ + G_s • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (lameToWaveSpeeds rho (lam, mu))) :
    HasDerivAt
      (fun s : ℝ ↦ J_wave (lameToWaveSpeeds rho (lam + s * lamTilde, mu + s * muTilde)))
      ((G_p / (2 * rho * primaryWaveSpeed rho lam mu)) * lamTilde +
        (G_p / (rho * primaryWaveSpeed rho lam mu) +
          G_s / (2 * rho * secondaryWaveSpeed rho mu)) * muTilde) 0 := by
  have hcp_pos : 0 < primaryWaveSpeed rho lam mu := Real.sqrt_pos.mpr (div_pos hbulk hrho)
  have hcs_pos : 0 < secondaryWaveSpeed rho mu := Real.sqrt_pos.mpr (div_pos hmu hrho)
  have hArg1 : (lam + 2 * mu) / rho ≠ 0 := (div_pos hbulk hrho).ne'
  have hArg2 : mu / rho ≠ 0 := (div_pos hmu hrho).ne'
  have hL : HasDerivAt (fun s : ℝ ↦ lam + s * lamTilde) lamTilde 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const lamTilde).const_add lam
  have hM : HasDerivAt (fun s : ℝ ↦ mu + s * muTilde) muTilde 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const muTilde).const_add mu
  have hLine1 : HasDerivAt (fun s : ℝ ↦ ((lam + s * lamTilde) + 2 * (mu + s * muTilde)) / rho)
      ((lamTilde + 2 * muTilde) / rho) 0 :=
    ((hL.add (hM.const_mul 2)).div_const rho).congr_deriv (by ring)
  have hSqrt1 : HasDerivAt
      (fun s : ℝ ↦ primaryWaveSpeed rho (lam + s * lamTilde) (mu + s * muTilde))
      ((lamTilde + 2 * muTilde) / (2 * rho * primaryWaveSpeed rho lam mu)) 0 := by
    have h1 := (by simpa using Real.hasDerivAt_sqrt hArg1 : HasDerivAt (√·) _
      (((lam + 0 * lamTilde) + 2 * (mu + 0 * muTilde)) / rho)).comp (0 : ℝ) hLine1
    refine h1.congr_deriv ?_; simp only [primaryWaveSpeed_def]; field_simp [hrho.ne', hcp_pos.ne']
  have hSqrt2 : HasDerivAt (fun s : ℝ ↦ secondaryWaveSpeed rho (mu + s * muTilde))
      (muTilde / (2 * rho * secondaryWaveSpeed rho mu)) 0 := by
    have h2 := (by simpa using Real.hasDerivAt_sqrt hArg2 :
      HasDerivAt (√·) _ ((mu + 0 * muTilde) / rho)).comp (0 : ℝ) (hM.div_const rho)
    refine h2.congr_deriv ?_; simp only [secondaryWaveSpeed_def]; field_simp [hrho.ne', hcs_pos.ne']
  have hPair : HasDerivAt (fun s : ℝ ↦ lameToWaveSpeeds rho (lam + s * lamTilde, mu + s * muTilde))
      ((lamTilde + 2 * muTilde) / (2 * rho * primaryWaveSpeed rho lam mu),
        muTilde / (2 * rho * secondaryWaveSpeed rho mu)) 0 := hSqrt1.prodMk hSqrt2
  refine ((by simpa [lameToWaveSpeeds] using hJ : HasFDerivAt J_wave _
      (lameToWaveSpeeds rho (lam + 0 * lamTilde, mu + 0 * muTilde))).comp_hasDerivAt 0 hPair)
    |>.congr_deriv ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]; field_simp [hrho.ne', hcp_pos.ne', hcs_pos.ne']; ring

/-- **Remark 7 (lines 1963–1971) — Young's modulus & Poisson's ratio chain rule**: differentiating
`J_wave ∘ lameToWaveSpeeds ρ ∘ youngPoissonToLame` along `(Ẽ_Y, ν̃)` produces the exact composite
chain-rule derivative through `(λ, μ)` and `(c_p, c_s)`. -/
theorem ea_remark7_young_poisson_chain_rule {rho EY nu G_p G_s EYTilde nuTilde : ℝ}
    (hrho : 0 < rho) (hEY : 0 < EY) (hnu1 : -1 < nu) (hnu2 : nu < 1 / 2)
    {J_wave : ℝ × ℝ → ℝ}
    (hJ : HasFDerivAt J_wave
      (G_p • ContinuousLinearMap.fst ℝ ℝ ℝ + G_s • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (lameToWaveSpeeds rho (youngPoissonToLame (EY, nu)))) :
    let d1 := 1 + nu
    let d2 := 1 - 2 * nu
    let lam := EY * nu / (d1 * d2)
    let mu := EY / (2 * d1)
    let dLam := (nu / (d1 * d2)) * EYTilde +
      (EY * (1 + 2 * nu ^ 2) / (d1 * d2) ^ 2) * nuTilde
    let dMu := (1 / (2 * d1)) * EYTilde - (EY / (2 * d1 ^ 2)) * nuTilde
    HasDerivAt
      (fun s : ℝ ↦ J_wave (lameToWaveSpeeds rho
        (youngPoissonToLame (EY + s * EYTilde, nu + s * nuTilde))))
      ((G_p / (2 * rho * primaryWaveSpeed rho lam mu)) * dLam +
        (G_p / (rho * primaryWaveSpeed rho lam mu) +
          G_s / (2 * rho * secondaryWaveSpeed rho mu)) * dMu) 0 := by
  intro d1 d2 lam mu dLam dMu
  have hd1 : 0 < 1 + nu := by linarith
  have hd2 : 0 < 1 - 2 * nu := by linarith
  have hd12 : (1 + nu) * (1 - 2 * nu) ≠ 0 := (mul_pos hd1 hd2).ne'
  have hmu_pos : 0 < mu := div_pos hEY (by dsimp only [d1]; linarith)
  have hbulk : 0 < lam + 2 * mu := by
    have hEq : lam + 2 * mu = EY * (1 - nu) / ((1 + nu) * (1 - 2 * nu)) := by
      rw [eq_div_iff hd12]; dsimp only [lam, mu, d1, d2]
      rw [add_mul, div_mul_cancel₀ _ hd12]; field_simp [hd1.ne']; ring
    rw [hEq]; exact div_pos (mul_pos hEY (by linarith)) (mul_pos hd1 hd2)
  have hcp_pos : 0 < primaryWaveSpeed rho lam mu := Real.sqrt_pos.mpr (div_pos hbulk hrho)
  have hcs_pos : 0 < secondaryWaveSpeed rho mu := Real.sqrt_pos.mpr (div_pos hmu_pos hrho)
  have hE : HasDerivAt (fun s : ℝ ↦ EY + s * EYTilde) EYTilde 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const EYTilde).const_add EY
  have hN : HasDerivAt (fun s : ℝ ↦ nu + s * nuTilde) nuTilde 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const nuTilde).const_add nu
  have hD1 : HasDerivAt (fun s : ℝ ↦ 1 + (nu + s * nuTilde)) nuTilde 0 := hN.const_add 1
  have hD2 : HasDerivAt (fun s : ℝ ↦ 1 - 2 * (nu + s * nuTilde)) (-2 * nuTilde) 0 :=
    ((hN.const_mul 2).const_sub 1).congr_deriv (by ring)
  have hLamD : HasDerivAt
      (fun s : ℝ ↦ (EY + s * EYTilde) * (nu + s * nuTilde) /
        ((1 + (nu + s * nuTilde)) * (1 - 2 * (nu + s * nuTilde)))) dLam 0 := by
    have h0 : (1 + (nu + 0 * nuTilde)) * (1 - 2 * (nu + 0 * nuTilde)) ≠ 0 := by simpa using hd12
    refine ((hE.fun_mul hN).fun_div (hD1.fun_mul hD2) h0).congr_deriv ?_
    simp only [zero_mul, add_zero, dLam, d1, d2]; field_simp [hd1.ne', hd2.ne']; ring
  have hMuD : HasDerivAt
      (fun s : ℝ ↦ (EY + s * EYTilde) / (2 * (1 + (nu + s * nuTilde)))) dMu 0 := by
    have h0 : 2 * (1 + (nu + 0 * nuTilde)) ≠ 0 := by simpa using (mul_pos two_pos hd1).ne'
    refine (hE.fun_div (hD1.const_mul 2) h0).congr_deriv ?_
    simp only [zero_mul, add_zero, dMu, d1]; field_simp [hd1.ne']
  have hArg1 : (lam + 2 * mu) / rho ≠ 0 := (div_pos hbulk hrho).ne'
  have hArg2 : mu / rho ≠ 0 := (div_pos hmu_pos hrho).ne'
  have hCpD : HasDerivAt (fun s : ℝ ↦ primaryWaveSpeed rho
        ((youngPoissonToLame (EY + s * EYTilde, nu + s * nuTilde)).1)
        ((youngPoissonToLame (EY + s * EYTilde, nu + s * nuTilde)).2))
      ((dLam + 2 * dMu) / (2 * rho * primaryWaveSpeed rho lam mu)) 0 := by
    have hAt : ((youngPoissonToLame (EY + 0 * EYTilde, nu + 0 * nuTilde)).1 +
        2 * (youngPoissonToLame (EY + 0 * EYTilde, nu + 0 * nuTilde)).2) / rho =
        (lam + 2 * mu) / rho := by simp [youngPoissonToLame, lam, mu, d1, d2]
    have hSqrt : HasDerivAt (√·) (1 / (2 * √((lam + 2 * mu) / rho)))
        (((youngPoissonToLame (EY + 0 * EYTilde, nu + 0 * nuTilde)).1 +
          2 * (youngPoissonToLame (EY + 0 * EYTilde, nu + 0 * nuTilde)).2) / rho) := by
      rw [hAt]; exact Real.hasDerivAt_sqrt hArg1
    refine (hSqrt.comp (0 : ℝ) ((hLamD.fun_add (hMuD.const_mul 2)).div_const rho)).congr_deriv ?_
    simp only [primaryWaveSpeed_def]; field_simp [hrho.ne', hcp_pos.ne']
  have hCsD : HasDerivAt (fun s : ℝ ↦ secondaryWaveSpeed rho
        ((youngPoissonToLame (EY + s * EYTilde, nu + s * nuTilde)).2))
      (dMu / (2 * rho * secondaryWaveSpeed rho mu)) 0 := by
    have hAt : (youngPoissonToLame (EY + 0 * EYTilde, nu + 0 * nuTilde)).2 / rho = mu / rho := by
      simp [youngPoissonToLame, mu, d1]
    have hSqrt : HasDerivAt (√·) (1 / (2 * √(mu / rho)))
        ((youngPoissonToLame (EY + 0 * EYTilde, nu + 0 * nuTilde)).2 / rho) := by
      rw [hAt]; exact Real.hasDerivAt_sqrt hArg2
    refine (hSqrt.comp (0 : ℝ) (hMuD.div_const rho)).congr_deriv ?_
    simp only [secondaryWaveSpeed_def]; field_simp [hrho.ne', hcs_pos.ne']
  have hPair : HasDerivAt (fun s : ℝ ↦ lameToWaveSpeeds rho
        (youngPoissonToLame (EY + s * EYTilde, nu + s * nuTilde)))
      ((dLam + 2 * dMu) / (2 * rho * primaryWaveSpeed rho lam mu),
        dMu / (2 * rho * secondaryWaveSpeed rho mu)) 0 := hCpD.prodMk hCsD
  have hAtJ : lameToWaveSpeeds rho (youngPoissonToLame (EY + 0 * EYTilde, nu + 0 * nuTilde)) =
      lameToWaveSpeeds rho (youngPoissonToLame (EY, nu)) := by simp
  refine ((hAtJ.symm ▸ hJ).comp_hasDerivAt (0 : ℝ) hPair).congr_deriv ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]; field_simp [hrho.ne', hcp_pos.ne', hcs_pos.ne']; ring

end CostAndRemark7

/-! ### 3. Concrete Coupled 2-Element 3D Elastic-Acoustic Mesh Witness -/
section CoupledWitness

/-- 2-element 3D elastic-acoustic mesh: element `0` (elastic seafloor) and element `1` (acoustic
ocean) share 1 interior face (`n = e_z`), and element `0` has 1 exterior face (`n = -e_z`). -/
@[expose] noncomputable def eaWitnessMesh2Elem : ElasticAcousticMesh (Fin 2) (Fin 1) (Fin 1) where
  left _ := 0
  right _ := 1
  intNormal _ _ := WithLp.toLp 2 ![0, 0, 1]
  intNormal_norm _ _ := by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]
  quadE e := ⟨1, fun _ ↦ if e = 0 then 0 else WithLp.toLp 2 ![0, 0, 1], fun _ ↦ 1⟩
  quadF _ := ⟨1, fun _ ↦ WithLp.toLp 2 ![0, 0, 1 / 2], fun _ ↦ 1⟩
  elemB _ := 0
  bdyNormal _ _ := WithLp.toLp 2 ![0, 0, -1]
  bdyNormal_norm _ _ := by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]
  quadB _ := ⟨1, fun _ ↦ WithLp.toLp 2 ![0, 0, -1], fun _ ↦ 1⟩

/-- Concrete non-vacuity witness on `eaWitnessMesh2Elem` (`ρ, c_p, c_s = (1.9, 2.8, 1.3)` on elastic
element `0` and `(1.0, 1.5, 0)` on acoustic element `1`) jointly inhabiting `IsEAStateSolution`,
`IsEAAdjointSolution`, `ea_lagrangian_var_cp`, and `ea_lagrangian_var_cs`. Here `E_h, v_h, H_h, w_h`
are zero, so the nonzero gradients come from `rp, rs` (nonzero PDE terms are in
`witness_elastic_acoustic_interface_and_gradients`). -/
theorem witness_ea_assembled_gradients_2Elem :
    let rho : ScalarParam3 (Fin 2) := fun e _ ↦ if e = 0 then 1.9 else 1.0
    let cp : ScalarParam3 (Fin 2) := fun e _ ↦ if e = 0 then 2.8 else 1.5
    let cs : ScalarParam3 (Fin 2) := fun e _ ↦ if e = 0 then 1.3 else 0
    let cpTilde : ScalarParam3 (Fin 2) := fun e _ ↦ if e = 0 then 1 else 0
    let csTilde : ScalarParam3 (Fin 2) := fun e _ ↦ if e = 0 then 1 else 0
    let E_h : StrainField3 (Fin 2) := fun _ _ _ ↦ 0
    let v_h : VelField3 (Fin 2) := fun _ _ _ ↦ 0
    let H_h : StrainField3 (Fin 2) := fun _ _ _ ↦ 0
    let w_h : VelField3 (Fin 2) := fun _ _ _ ↦ 0
    let rp : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ c ↦ c ^ 2
    let rs : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun _ c ↦ c ^ 2
    IsEAStateSolution eaWitnessMesh2Elem 1 ⊤ ⊤ rho cp cs 0 0 E_h v_h ∧
      IsEAAdjointSolution eaWitnessMesh2Elem 1 ⊤ ⊤ rho cp cs (fun _ _ _ ↦ 0) v_h H_h w_h ∧
      HasDerivAt
        (fun s : ℝ ↦ eaLagrangian eaWitnessMesh2Elem 1 rho (fun e x ↦ cp e x + s * cpTilde e x)
          cs 0 0 (fun _ _ _ ↦ 0) rp rs E_h H_h v_h w_h)
        (eaAssembledGradCp eaWitnessMesh2Elem 1 rho cp cs cpTilde 0 rp E_h H_h v_h w_h) 0 ∧
      HasDerivAt
        (fun s : ℝ ↦ eaLagrangian eaWitnessMesh2Elem 1 rho cp (fun e x ↦ cs e x + s * csTilde e x)
          0 0 (fun _ _ _ ↦ 0) rp rs E_h H_h v_h w_h)
        (eaAssembledGradCs eaWitnessMesh2Elem 1 rho cp cs csTilde 0 rs E_h H_h v_h w_h) 0 ∧
      eaAssembledGradCp eaWitnessMesh2Elem 1 rho cp cs cpTilde 0 rp E_h H_h v_h w_h ≠ 0 ∧
      eaAssembledGradCs eaWitnessMesh2Elem 1 rho cp cs csTilde 0 rs E_h H_h v_h w_h ≠ 0 := by
  intro rho cp cs cpTilde csTilde E_h v_h H_h w_h rp rs
  let m := eaWitnessMesh2Elem
  have hZeroS (r p q : ℝ) : waveConstitutive r p q (0 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
    simp [waveConstitutive_def, isotropicConstitutive_def]
  have hTan0 (n : EuclideanSpace ℝ (Fin 3)) : tangentialProj n 0 = 0 := by
    simp [tangentialProj_def, cross3_def]
  have hZeroDiv (S : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ) (hS : ∀ y, S y = 0) x :
      tensorDiv3 S x = 0 := by
    ext i; simp only [tensorDiv3_apply, PiLp.zero_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [eaPartialDeriv3_apply, (show (fun y ↦ S y i j) = fun _ ↦ (0 : ℝ) from
      funext fun y ↦ by simp [hS y])]; simp
  have hZeroSym x : symGrad3 (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 3))) x = 0 := by
    ext i j; simp [symGrad3_def, symPart_apply, vecGrad3_apply]
  have hZeroStTd x t : strainTimeDeriv3 (fun _ _ ↦ (0 : Matrix (Fin 3) (Fin 3) ℝ)) x t = 0 := by
    ext i j; simp [strainTimeDeriv3_apply]
  have hZeroVelTd x t : velTimeDeriv3 (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 3))) x t = 0 := by
    simp [velTimeDeriv3_apply]
  have hState : IsEAStateSolution m 1 ⊤ ⊤ rho cp cs 0 0 E_h v_h := by
    refine ⟨fun _ _ ↦ ⟨trivial, trivial⟩, fun t _ H_test _ w_test _ ↦ ?_⟩
    have hL : eaStateStrongLHS m rho cp cs 0 E_h (fun e x _ ↦ H_test e x) v_h
        (fun e x _ ↦ w_test e x) t = 0 := by
      simp only [eaStateStrongLHS_def, eaStateVolIntegrand_def, Acoustic.SpatialQuad.eval_apply,
        E_h, v_h]
      exact Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun k _ ↦ by
        rw [hZeroStTd, hZeroSym, hZeroVelTd, hZeroDiv _ (fun _ ↦ hZeroS _ _ _)]
        simp [frobInner_def]
    have hR : eaStateStrongRHS m rho cp cs 0 E_h (fun e x _ ↦ H_test e x) v_h
        (fun e x _ ↦ w_test e x) t = 0 := by
      simp only [eaStateStrongRHS_def, eaStateIntFaceRHS_def, eaStateBdyFaceRHS_def,
        Acoustic.SpatialQuad.eval_apply, E_h, v_h, eaForwardBoundaryTerm_def, eaForwardVelFlux_def,
        eaForwardStressFlux_def, eaForwardExteriorBoundaryTerm_def, eaForwardBdyVelFlux_def,
        eaForwardBdyStressFlux_def, eaForwardExteriorTraction_def, hZeroS, matVec3_zero_left,
        jumpTensor3_def, jumpVec3_def, diffVec3_def]
      simp [frobInner_def, hTan0]
    rw [hL, hR]
  have hAdj : IsEAAdjointSolution m 1 ⊤ ⊤ rho cp cs (fun _ _ _ ↦ 0) v_h H_h w_h := by
    refine ⟨fun _ _ ↦ ⟨trivial, trivial⟩, fun _ _ ↦ ⟨rfl, rfl⟩, fun t _ E_test _ v_test _ ↦ ?_⟩
    have hL : eaAdjWeakLHS m rho cp cs H_h (fun e x _ ↦ E_test e x) w_h
        (fun e x _ ↦ v_test e x) t = 0 := by
      simp only [eaAdjWeakLHS_def, eaAdjVolIntegrand_def, Acoustic.SpatialQuad.eval_apply, H_h, w_h]
      exact Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun k _ ↦ by
        rw [hZeroStTd, hZeroVelTd, hZeroS]; simp [frobInner_def]
    have hR : eaAdjWeakRHS m rho cp cs (fun _ _ _ ↦ 0) v_h H_h
        (fun e x _ ↦ E_test e x) w_h (fun e x _ ↦ v_test e x) t = 0 := by
      have hGrad0 x : gradient (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)) x = 0 := by
        simp [gradient]
      simp only [eaAdjWeakRHS_def, eaAdjIntFaceSum_def, eaAdjBdyFaceSum_def,
        Acoustic.SpatialQuad.eval_apply, H_h, w_h, eaAdjBoundaryTerm_def, eaAdjVelFlux_def,
        eaAdjStressFlux_def, eaAdjExteriorBoundaryTerm_def, eaAdjBdyVelFlux_def,
        eaAdjBdyStressFlux_def, eaAdjExteriorTraction_def, hZeroS, matVec3_zero_left,
        jumpTensor3_def, jumpVec3_def, diffVec3_def, meanVec3_def, hGrad0]
      simp [frobInner_def, hTan0]
    rw [hL, hR]
  have hBulkCp e x : 3 * (cp e x) ^ 2 - 4 * (cs e x) ^ 2 ≠ 0 := by
    fin_cases e <;> (dsimp only [cp, cs]; norm_num)
  have hAc0 e x (h : cs e x = 0) : csTilde e x = 0 := by
    fin_cases e
    · dsimp only [cs] at h; norm_num at h
    · simp [csTilde]
  have hDerivSq (c : ℝ) : HasDerivAt (fun y : ℝ ↦ y ^ 2) (deriv (fun y : ℝ ↦ y ^ 2) c) c :=
    (hasDerivAt_pow 2 c).differentiableAt.hasDerivAt
  have hZeroFaceI cp' cs' t : eaStateIntFaceRHS m rho cp' cs' E_h H_h v_h w_h t = 0 := by
    simp [eaStateIntFaceRHS_def, Acoustic.SpatialQuad.eval_apply, E_h, H_h, v_h, w_h,
      eaForwardBoundaryTerm_def, hZeroS, frobInner_def]
  have hZeroFaceB cp' cs' t : eaStateBdyFaceRHS m rho cp' cs' 0 E_h H_h w_h t = 0 := by
    simp [eaStateBdyFaceRHS_def, Acoustic.SpatialQuad.eval_apply, E_h, H_h, w_h,
      eaForwardExteriorBoundaryTerm_def, hZeroS, frobInner_def]
  have hZeroLHS cp' cs' t : eaStateStrongLHS m rho cp' cs' 0 E_h H_h v_h w_h t = 0 := by
    simp only [eaStateStrongLHS_def, eaStateVolIntegrand_def, Acoustic.SpatialQuad.eval_apply,
      E_h, H_h, v_h, w_h, hZeroS]
    exact Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun k _ ↦ by simp [frobInner_def]
  have hZeroIntSubCp cp' t : eaIntFaceSubCp m rho cp' cs cpTilde E_h H_h v_h t = 0 := by
    simp [eaIntFaceSubCp, Acoustic.SpatialQuad.eval_apply, eaStateSubTermCp_def, H_h, frobInner_def]
  have hZeroIntGradCp cp' t : eaIntFaceGradCp m rho cp' cs cpTilde E_h H_h v_h w_h t = 0 := by
    simp [eaIntFaceGradCp, Acoustic.SpatialQuad.eval_apply, eaFaceGradCp_def, E_h, H_h, v_h, w_h,
      hZeroS, jumpTensor3_def, jumpVec3_def, matVec3_zero_left]
  have hZeroBdySubCp cp' t : eaBdyFaceSubCp m rho cp' cs cpTilde 0 E_h H_h t = 0 := by
    simp [eaBdyFaceSubCp, Acoustic.SpatialQuad.eval_apply, eaBdyStateSubTermCp_def, H_h,
      frobInner_def]
  have hZeroBdyGradCp cp' t : eaBdyFaceGradCpSum m rho cp' cs cpTilde 0 E_h H_h w_h t = 0 := by
    simp [eaBdyFaceGradCpSum, Acoustic.SpatialQuad.eval_apply, eaBdyFaceGradCp_def, E_h, H_h, w_h,
      hZeroS, eaForwardExteriorTraction_def, eaAdjExteriorTraction_def, matVec3_zero_left]
  have hZeroIntSubCs cs' t : eaIntFaceSubCs m rho cp cs' csTilde E_h H_h v_h t = 0 := by
    simp [eaIntFaceSubCs, Acoustic.SpatialQuad.eval_apply, eaStateSubTermCs_def, H_h, frobInner_def]
  have hZeroIntGradCs cs' t : eaIntFaceGradCs m rho cp cs' csTilde E_h H_h v_h w_h t = 0 := by
    simp [eaIntFaceGradCs, Acoustic.SpatialQuad.eval_apply, eaFaceGradCs_def, E_h, H_h, v_h, w_h,
      hZeroS, jumpTensor3_def, diffVec3_def, matVec3_zero_left, hTan0]
  have hZeroBdySubCs cs' t : eaBdyFaceSubCs m rho cp cs' csTilde 0 E_h H_h t = 0 := by
    simp [eaBdyFaceSubCs, Acoustic.SpatialQuad.eval_apply, eaBdyStateSubTermCs_def, H_h,
      frobInner_def]
  have hZeroBdyGradCs cs' t : eaBdyFaceGradCsSum m rho cp cs' csTilde 0 E_h H_h w_h t = 0 := by
    simp [eaBdyFaceGradCsSum, Acoustic.SpatialQuad.eval_apply, eaBdyFaceGradCs_def, E_h, H_h, w_h,
      hZeroS, eaForwardExteriorTraction_def, eaAdjExteriorTraction_def, matVec3_zero_left, hTan0]
  have hVarCp : HasDerivAt
      (fun s : ℝ ↦ eaLagrangian m 1 rho (fun e x ↦ cp e x + s * cpTilde e x)
        cs 0 0 (fun _ _ _ ↦ 0) rp rs E_h H_h v_h w_h)
      (eaAssembledGradCp m 1 rho cp cs cpTilde 0 rp E_h H_h v_h w_h) 0 := by
    refine ea_lagrangian_var_cp m zero_lt_one zero_lt_one ⊤ ⊤ rho cp cs cpTilde
      0 0 (fun _ _ _ ↦ 0) rp rs E_h H_h v_h w_h hState (fun _ _ _ _ ↦ Matrix.isSymm_zero) hBulkCp
      ?_ ?_ (fun _ _ ↦ trivial) (fun e k ↦ hDerivSq _) (fun _ _ _ _ _ _ ↦ by simp [E_h, hZeroS])
      (fun _ _ _ _ _ _ ↦ by simp [E_h]) (fun _ _ _ _ _ _ ↦ by simp [E_h])
      ((intervalIntegrable_const (c := (0 : ℝ))).congr fun t _ ↦ (hZeroLHS cp cs t).symm)
      (by simp [H_h, frobInner_def]) (by simp [eaGradVolCp, w_h])
      (by simp [H_h, w_h, frobInner_def])
      (by simp only [hZeroFaceI, neg_zero]; exact continuousOn_const)
      (by simp only [hZeroIntSubCp, hZeroIntGradCp, neg_zero, add_zero]; exact continuousOn_const)
      (by simp only [hZeroFaceB, neg_zero]; exact continuousOn_const)
      (by simp only [hZeroBdySubCp, hZeroBdyGradCp, neg_zero, add_zero]; exact continuousOn_const)
      ((intervalIntegrable_const (c := (0 : ℝ))).congr fun t _ ↦ (hZeroIntSubCp cp t).symm)
      ((intervalIntegrable_const (c := (0 : ℝ))).congr fun t _ ↦ (hZeroBdySubCp cp t).symm)
    · intro f' k s hs; dsimp only [m, eaWitnessMesh2Elem, rho, cp, cpTilde]
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hs; norm_num
      exact ne_of_gt (by linarith [hs.1])
    · intro b k s hs; dsimp only [m, eaWitnessMesh2Elem, rho, cp, cpTilde]
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hs; norm_num
      exact ne_of_gt (by linarith [hs.1])
  have hVarCs : HasDerivAt
      (fun s : ℝ ↦ eaLagrangian m 1 rho cp (fun e x ↦ cs e x + s * csTilde e x)
        0 0 (fun _ _ _ ↦ 0) rp rs E_h H_h v_h w_h)
      (eaAssembledGradCs m 1 rho cp cs csTilde 0 rs E_h H_h v_h w_h) 0 := by
    refine ea_lagrangian_var_cs m zero_lt_one zero_lt_one ⊤ ⊤ rho cp cs csTilde
      0 0 (fun _ _ _ ↦ 0) rp rs E_h H_h v_h w_h hState (fun _ _ _ _ ↦ Matrix.isSymm_zero) hAc0
      (fun e x _ ↦ hBulkCp e x) ?_ ?_ ?_ ?_ ?_ (fun _ _ ↦ trivial) (fun e k ↦ hDerivSq _)
      (fun _ _ _ _ _ _ ↦ by simp [E_h, hZeroS]) (fun _ _ _ _ _ _ ↦ by simp [E_h])
      (fun _ _ _ _ _ _ ↦ by simp [E_h])
      ((intervalIntegrable_const (c := (0 : ℝ))).congr fun t _ ↦ (hZeroLHS cp cs t).symm)
      (by simp [H_h, frobInner_def]) (by simp [eaGradVolCs, w_h])
      (by simp [H_h, w_h, frobInner_def])
      (by simp only [hZeroFaceI, neg_zero]; exact continuousOn_const)
      (by simp only [hZeroIntSubCs, hZeroIntGradCs, neg_zero, add_zero]; exact continuousOn_const)
      (by simp only [hZeroFaceB, neg_zero]; exact continuousOn_const)
      (by simp only [hZeroBdySubCs, hZeroBdyGradCs, neg_zero, add_zero]; exact continuousOn_const)
      ((intervalIntegrable_const (c := (0 : ℝ))).congr fun t _ ↦ (hZeroIntSubCs cs t).symm)
      ((intervalIntegrable_const (c := (0 : ℝ))).congr fun t _ ↦ (hZeroBdySubCs cs t).symm)
    · intro e x s hs hcs
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hs
      fin_cases e
      · dsimp only [cs, csTilde]; norm_num; exact ne_of_gt (by linarith [hs.1])
      · simp [cs] at hcs
    · intro f' k; dsimp only [m, eaWitnessMesh2Elem, rho, cp]; norm_num
    · intro f' k s hs; dsimp only [m, eaWitnessMesh2Elem, rho, cs, csTilde]; intro _
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hs; norm_num
      exact ne_of_gt (by linarith [hs.1])
    · intro b k; dsimp only [m, eaWitnessMesh2Elem, rho, cp]; intro _; norm_num
    · intro b k s hs; dsimp only [m, eaWitnessMesh2Elem, rho, cs, csTilde]; intro _
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hs; norm_num
      exact ne_of_gt (by linarith [hs.1])
  have hd (c : ℝ) : deriv (fun y : ℝ ↦ y ^ 2) c = 2 * c := by
    rw [(hasDerivAt_pow 2 c).deriv]; norm_num
  have hGp_ne : eaAssembledGradCp m 1 rho cp cs cpTilde 0 rp E_h H_h v_h w_h ≠ 0 := by
    rw [eaAssembledGradCp]; simp_rw [hZeroIntGradCp, hZeroBdyGradCp]
    simp only [eaGradVolCp, Acoustic.SpatialQuad.eval_apply, w_h, rp, hd, m, eaWitnessMesh2Elem,
      Fin.sum_univ_two, Fin.sum_univ_one, cp, cpTilde, inner_zero_right, mul_zero,
      Finset.sum_const_zero, add_zero, intervalIntegral.integral_zero]; norm_num
  have hGs_ne : eaAssembledGradCs m 1 rho cp cs csTilde 0 rs E_h H_h v_h w_h ≠ 0 := by
    rw [eaAssembledGradCs]; simp_rw [hZeroIntGradCs, hZeroBdyGradCs]
    simp only [eaGradVolCs, Acoustic.SpatialQuad.eval_apply, w_h, rs, hd, m, eaWitnessMesh2Elem,
      Fin.sum_univ_two, Fin.sum_univ_one, cs, csTilde, inner_zero_right, mul_zero,
      Finset.sum_const_zero, add_zero, intervalIntegral.integral_zero]; norm_num
  exact ⟨hState, hAdj, hVarCp, hVarCs, hGp_ne, hGs_ne⟩

end CoupledWitness
end Papers.arxiv_1311_6900.ElasticAcoustic
