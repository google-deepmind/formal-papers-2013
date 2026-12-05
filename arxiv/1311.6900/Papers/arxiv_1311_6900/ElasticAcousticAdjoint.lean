module

public import Papers.arxiv_1311_6900.Acoustic
public import Papers.arxiv_1311_6900.ElasticAcoustic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Coupled Elastic-Acoustic Wave Equation: 3D Semi-Discrete Mesh, Lagrangian, and Adjoint System

Formalization of the 3D semi-discrete discontinuous Galerkin forward equation (Eq. (49),
lines 1739–1746), cost functional (Eq. (51), lines 1809–1815), strong-form Lagrangian, and
weak-form adjoint equation (Eq. (52), lines 1825–1882) from Section 3.4 of L. C. Wilcox,
G. Stadler, T. Bui-Thanh, and O. Ghattas, *Discretely exact derivatives for hyperbolic
PDE-constrained optimization problems discretized by the discontinuous Galerkin method*
(`arXiv:1311.6900v1`, `dggradient_clean.tex`; public domain
dedication `https://creativecommons.org/licenses/publicdomain/`).

All results are proven under standard Lean axioms. The assembled 3D discretely exact `c_p` and
`c_s` gradients (Eqs. (53)–(54)) and Remark 7 (parameter chain rule) are formalized in
`Papers.«arxiv-1311.6900».ElasticAcousticGradient`.

## Main declarations

- **3D differential operators**: `eaPartialDeriv3`, `scalarGrad3`, `vecGrad3`, `symGrad3`,
  `tensorDiv3`, `tensorDiv3_smul_one_eq_scalarGrad3`.
- **Semi-discrete mesh & forms (Eqs. (49), (51)–(52))**: `ElasticAcousticMesh`, `StrainField3`,
  `VelField3`, `ScalarParam3`, `strainTimeDeriv3`, `velTimeDeriv3`, `eaCost`,
  `eaStateVolIntegrand`, `eaStateStrongLHS`, `eaStateIntFaceRHS`, `eaStateBdyFaceRHS`,
  `eaStateStrongRHS`, `eaStrongResidualAt`, `IsEAStateSolution`, `eaLagrangian`,
  `eaAdjVolIntegrand`, `eaAdjWeakLHS`, `eaAdjIntFaceSum`, `eaAdjBdyFaceSum`, `eaAdjWeakRHS`,
  `eaAdjResidualAt`, `eaAdjFinalTerm`, `IsEAAdjointSolution`.
- **Stationarity theorems**: `ea_lagrangian_var_adj_deriv`, `ea_lagrangian_var_state_deriv`,
  `ea_lagrangian_var_adj_eq_zero_of_state`, `ea_lagrangian_var_state_eq_zero_of_adjoint`.
-/

public section

namespace Papers.arxiv_1311_6900.ElasticAcoustic

open MeasureTheory Set
open scoped BigOperators ContDiff Gradient InnerProductSpace Interval Matrix
  RealInnerProductSpace Topology

/-! ### 1. Three-Dimensional Vector and Tensor Spatial Differential Operators -/

section DiffOps3D

/-- Directional spatial partial derivative `∂_{x_j} φ(x)` in `ℝ³`. -/
@[expose] noncomputable def eaPartialDeriv3 (j : Fin 3)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single j 1)
@[simp, grind =] theorem eaPartialDeriv3_apply (j : Fin 3)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    eaPartialDeriv3 j φ x = fderiv ℝ φ x (EuclideanSpace.single j 1) := rfl

theorem eaPartialDeriv3_const (j : Fin 3) (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    eaPartialDeriv3 j (fun _ ↦ c) x = 0 := by simp [eaPartialDeriv3_apply]

theorem eaPartialDeriv3_add (j : Fin 3) {φ ψ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    eaPartialDeriv3 j (fun y ↦ φ y + ψ y) x = eaPartialDeriv3 j φ x + eaPartialDeriv3 j ψ x := by
  simp only [eaPartialDeriv3_apply, fderiv_fun_add hφ hψ, add_apply]

theorem eaPartialDeriv3_smul (j : Fin 3) (c : ℝ) (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    eaPartialDeriv3 j (fun y ↦ c * φ y) x = c * eaPartialDeriv3 j φ x := by
  change fderiv ℝ (c • φ) x (EuclideanSpace.single j 1) = _
  rw [fderiv_const_smul_field]; simp [eaPartialDeriv3_apply]

/-- Classical 3D scalar gradient `(∇φ)_i = ∂_{x_i} φ` in `ℝ³`. -/
@[expose] noncomputable def scalarGrad3 (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 ↦ eaPartialDeriv3 i φ x)
@[simp, grind =] theorem scalarGrad3_apply (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    scalarGrad3 φ x i = eaPartialDeriv3 i φ x := rfl

/-- Classical 3D vector gradient `(∇v)_{ij} = ∂_{x_j} v_i` in `ℝ^(3×3)`. -/
@[expose] noncomputable def vecGrad3 (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ eaPartialDeriv3 j (fun y ↦ v y i) x
@[simp, grind =] theorem vecGrad3_apply (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    vecGrad3 v x i j = eaPartialDeriv3 j (fun y ↦ v y i) x := rfl

/-- Symmetric velocity gradient `sym(∇v) = (1/2)(∇v + (∇v)ᵀ)` (Eq. (45a), Eq. (49), Eq. (52)). -/
@[expose] noncomputable def symGrad3 (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  symPart (vecGrad3 v x)
theorem symGrad3_def (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : symGrad3 v x = symPart (vecGrad3 v x) := rfl

/-- Row-wise 3D tensor divergence `(∇ · S)_i = ∑_j ∂_{x_j} S_{ij}` (Eq. (45b), Eq. (49),
Eq. (52), Eq. (54b)). -/
@[expose] noncomputable def tensorDiv3 (S : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 ↦ ∑ j : Fin 3, eaPartialDeriv3 j (fun y ↦ S y i j) x)
@[simp, grind =] theorem tensorDiv3_apply
    (S : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    tensorDiv3 S x i = ∑ j : Fin 3, eaPartialDeriv3 j (fun y ↦ S y i j) x := rfl

theorem symGrad3_add_smul {v₁ v₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hv₁ : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ v₁ y i) x)
    (hv₂ : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ v₂ y i) x) (s : ℝ) :
    symGrad3 (fun y ↦ v₁ y + s • v₂ y) x = symGrad3 v₁ x + s • symGrad3 v₂ x := by
  ext i j
  simp only [symGrad3_def, symPart_apply, vecGrad3_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  rw [eaPartialDeriv3_add j (hv₁ i) ((hv₂ i).const_mul s),
    eaPartialDeriv3_add i (hv₁ j) ((hv₂ j).const_mul s),
    eaPartialDeriv3_smul j s (fun y ↦ v₂ y i) x,
    eaPartialDeriv3_smul i s (fun y ↦ v₂ y j) x]
  ring

theorem tensorDiv3_add {S₁ S₂ : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hS₁ : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y ↦ S₁ y i j) x)
    (hS₂ : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y ↦ S₂ y i j) x) :
    tensorDiv3 (fun y ↦ S₁ y + S₂ y) x = tensorDiv3 S₁ x + tensorDiv3 S₂ x := by
  ext i
  simp only [tensorDiv3_apply, PiLp.add_apply, Matrix.add_apply]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ eaPartialDeriv3_add j (hS₁ i j) (hS₂ i j)

theorem tensorDiv3_smul (c : ℝ) (S : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    tensorDiv3 (fun y ↦ c • S y) x = c • tensorDiv3 S x := by
  ext i
  simp only [tensorDiv3_apply, PiLp.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ eaPartialDeriv3_smul j c (fun y ↦ S y i j) x

/-- Identity `∇ · (φ I) = ∇φ` linking the constitutive `c_p`-variation divergence to the volume
gradient `G_p c̃_p = -2 ∇(ρ c_p c̃_p tr(E_h)) · w_h` in Eq. (53b). -/
theorem tensorDiv3_smul_one_eq_scalarGrad3 (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    tensorDiv3 (fun y ↦ φ y • (1 : Matrix (Fin 3) (Fin 3) ℝ)) x = scalarGrad3 φ x := by
  ext i
  simp only [tensorDiv3_apply, scalarGrad3_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have h0 : (fun y ↦ φ y * if i = j then (1 : ℝ) else 0) = fun _ ↦ (0 : ℝ) := by
      ext y; simp [Ne.symm hji]
    rw [h0, eaPartialDeriv3_const]
  · intro hi; exact absurd (Finset.mem_univ i) hi

end DiffOps3D

/-! ### 2. 3D Semi-Discrete Elastic-Acoustic Mesh, Forward, Cost, and Adjoint Forms -/

section SemiDiscreteEA

/-- Three-dimensional semi-discrete elastic-acoustic DG mesh with elements `E`, interior faces `F`,
exterior traction boundary faces `B`, unit normals, and spatial quadrature rules. -/
structure ElasticAcousticMesh (E F B : Type*) where
  /-- Left (`-`) element adjacent to each interior face. -/
  left : F → E
  /-- Right (`+`) element adjacent to each interior face. -/
  right : F → E
  /-- Outward unit normal from `left f` to `right f` on interior face `f`. -/
  intNormal : F → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)
  /-- Unit-length condition on interior face normals. -/
  intNormal_norm : ∀ f x, ‖intNormal f x‖ = 1
  /-- Volume quadrature rule on each 3D element. -/
  quadE : E → Acoustic.SpatialQuad 3
  /-- Surface quadrature rule on each interior face. -/
  quadF : F → Acoustic.SpatialQuad 3
  /-- Element adjacent to each exterior boundary face. -/
  elemB : B → E
  /-- Outward unit normal on exterior boundary face `b`. -/
  bdyNormal : B → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)
  /-- Unit-length condition on exterior boundary face normals. -/
  bdyNormal_norm : ∀ b x, ‖bdyNormal b x‖ = 1
  /-- Surface quadrature rule on each exterior boundary face. -/
  quadB : B → Acoustic.SpatialQuad 3

/-- Elementwise time-dependent `3 × 3` strain/adjoint-strain DG field. -/
abbrev StrainField3 (E : Type*) : Type _ :=
  E → EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ
/-- Elementwise time-dependent `ℝ³` velocity/adjoint-velocity DG field. -/
abbrev VelField3 (E : Type*) : Type _ :=
  E → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)
/-- Elementwise spatial scalar material field (`ρ`, `c_p`, `c_s`), allowed to jump across faces. -/
abbrev ScalarParam3 (E : Type*) : Type _ := E → EuclideanSpace ℝ (Fin 3) → ℝ

/-- Entrywise time derivative `∂_t U(x, t)` of a `3 × 3` tensor field. -/
@[expose] noncomputable def strainTimeDeriv3
    (U : EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ deriv (fun s ↦ U x s i j) t
@[simp, grind =] theorem strainTimeDeriv3_apply
    (U : EuclideanSpace ℝ (Fin 3) → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (i j : Fin 3) :
    strainTimeDeriv3 U x t i j = deriv (fun s ↦ U x s i j) t := rfl

/-- Time derivative `∂_t v(x, t)` of a 3D velocity field. -/
@[expose] noncomputable def velTimeDeriv3
    (v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  deriv (fun s ↦ v x s) t
@[simp, grind =] theorem velTimeDeriv3_apply
    (v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    velTimeDeriv3 v x t = deriv (fun s ↦ v x s) t := rfl

/-- Volume integrand of the strong-form elastic-acoustic DG forward equation (Eq. (49),
lines 1740–1743) on element `e` at `(x, t)`. -/
@[expose] noncomputable def eaStateVolIntegrand {E : Type*} (rho cp cs : ScalarParam3 E)
    (f : VelField3 E) (E_h H_h : StrainField3 E) (v_h w_h : VelField3 E)
    (e : E) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  frobInner (strainTimeDeriv3 (E_h e) x t - symGrad3 (fun y ↦ v_h e y t) x)
      (waveConstitutive (rho e x) (cp e x) (cs e x) (H_h e x t)) +
    ⟪(rho e x) • velTimeDeriv3 (v_h e) x t -
      (tensorDiv3 (fun y ↦ waveConstitutive (rho e y) (cp e y) (cs e y) (E_h e y t)) x + f e x t),
      w_h e x t⟫

theorem eaStateVolIntegrand_def {E : Type*} (rho cp cs : ScalarParam3 E)
    (f : VelField3 E) (E_h H_h : StrainField3 E) (v_h w_h : VelField3 E)
    (e : E) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    eaStateVolIntegrand rho cp cs f E_h H_h v_h w_h e x t =
      frobInner (strainTimeDeriv3 (E_h e) x t - symGrad3 (fun y ↦ v_h e y t) x)
          (waveConstitutive (rho e x) (cp e x) (cs e x) (H_h e x t)) +
        ⟪(rho e x) • velTimeDeriv3 (v_h e) x t -
          (tensorDiv3 (fun y ↦ waveConstitutive (rho e y) (cp e y) (cs e y) (E_h e y t)) x +
            f e x t), w_h e x t⟫ := rfl

/-- Volume integrand of the weak-form elastic-acoustic DG adjoint equation (Eq. (52),
lines 1826–1829) on element `e` at `(x, t)`. -/
@[expose] noncomputable def eaAdjVolIntegrand {E : Type*} (rho cp cs : ScalarParam3 E)
    (H_h E_tilde : StrainField3 E) (w_h v_tilde : VelField3 E)
    (e : E) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  frobInner (-strainTimeDeriv3 (H_h e) x t)
      (waveConstitutive (rho e x) (cp e x) (cs e x) (E_tilde e x t)) -
    ⟪(rho e x) • velTimeDeriv3 (w_h e) x t, v_tilde e x t⟫ -
    frobInner (waveConstitutive (rho e x) (cp e x) (cs e x) (H_h e x t))
      (symGrad3 (fun y ↦ v_tilde e y t) x) -
    ⟪w_h e x t,
      tensorDiv3 (fun y ↦ waveConstitutive (rho e y) (cp e y) (cs e y) (E_tilde e y t)) x⟫

theorem eaAdjVolIntegrand_def {E : Type*} (rho cp cs : ScalarParam3 E)
    (H_h E_tilde : StrainField3 E) (w_h v_tilde : VelField3 E)
    (e : E) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    eaAdjVolIntegrand rho cp cs H_h E_tilde w_h v_tilde e x t =
      frobInner (-strainTimeDeriv3 (H_h e) x t)
          (waveConstitutive (rho e x) (cp e x) (cs e x) (E_tilde e x t)) -
        ⟪(rho e x) • velTimeDeriv3 (w_h e) x t, v_tilde e x t⟫ -
        frobInner (waveConstitutive (rho e x) (cp e x) (cs e x) (H_h e x t))
          (symGrad3 (fun y ↦ v_tilde e y t) x) -
        ⟪w_h e x t,
          tensorDiv3 (fun y ↦ waveConstitutive (rho e y) (cp e y) (cs e y) (E_tilde e y t)) x⟫ :=
  rfl

section MeshForms

variable {E F B : Type*} (m : ElasticAcousticMesh E F B)

/-- Semi-discrete elastic-acoustic cost functional (Eq. (51), lines 1809–1815).
Allowing `jOmega` to depend on `(x, t, v)` encompasses both distributed velocity costs and
time-dependent seismogram misfits (`eaPointSourceCost`). -/
@[expose] noncomputable def eaCost [Fintype E] (T : ℝ) (cp cs : ScalarParam3 E)
    (jOmega : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (rp rs : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (v_h : VelField3 E) : ℝ :=
  (∫ t in (0 : ℝ)..T, ∑ e : E, (m.quadE e).eval fun x ↦ jOmega x t (v_h e x t)) +
    (∑ e : E, (m.quadE e).eval fun x ↦ rp x (cp e x)) +
    (∑ e : E, (m.quadE e).eval fun x ↦ rs x (cs e x))

theorem eaCost_def [Fintype E] (T : ℝ) (cp cs : ScalarParam3 E)
    (jOmega : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (rp rs : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (v_h : VelField3 E) :
    eaCost m T cp cs jOmega rp rs v_h =
      (∫ t in (0 : ℝ)..T, ∑ e : E, (m.quadE e).eval fun x ↦ jOmega x t (v_h e x t)) +
        (∑ e : E, (m.quadE e).eval fun x ↦ rp x (cp e x)) +
        (∑ e : E, (m.quadE e).eval fun x ↦ rs x (cs e x)) := rfl

/-- Left-hand side of the strong-form DG forward system (Eq. (49), lines 1740–1743) at time `t`. -/
@[expose] noncomputable def eaStateStrongLHS [Fintype E] (rho cp cs : ScalarParam3 E)
    (f : VelField3 E) (E_h H_h : StrainField3 E) (v_h w_h : VelField3 E) (t : ℝ) : ℝ :=
  ∑ e : E, (m.quadE e).eval fun x ↦ eaStateVolIntegrand rho cp cs f E_h H_h v_h w_h e x t

theorem eaStateStrongLHS_def [Fintype E] (rho cp cs : ScalarParam3 E)
    (f : VelField3 E) (E_h H_h : StrainField3 E) (v_h w_h : VelField3 E) (t : ℝ) :
    eaStateStrongLHS m rho cp cs f E_h H_h v_h w_h t =
      ∑ e : E, (m.quadE e).eval fun x ↦
        eaStateVolIntegrand rho cp cs f E_h H_h v_h w_h e x t := rfl

/-- Interior-face sum of the strong-form forward DG RHS (Eq. (49), lines 1744–1745) at time `t`. -/
@[expose] noncomputable def eaStateIntFaceRHS [Fintype F] (rho cp cs : ScalarParam3 E)
    (E_h H_h : StrainField3 E) (v_h w_h : VelField3 E) (t : ℝ) : ℝ :=
  ∑ f' : F, (m.quadF f').eval fun x ↦
    let L := m.left f'; let R := m.right f'; let n := m.intNormal f' x
    eaForwardBoundaryTerm (rho L x) (cp L x) (cs L x) (rho R x) (cp R x) (cs R x) n (-n)
        (E_h L x t) (E_h R x t) (v_h L x t) (v_h R x t) (H_h L x t) (w_h L x t) +
      eaForwardBoundaryTerm (rho R x) (cp R x) (cs R x) (rho L x) (cp L x) (cs L x) (-n) n
        (E_h R x t) (E_h L x t) (v_h R x t) (v_h L x t) (H_h R x t) (w_h R x t)

theorem eaStateIntFaceRHS_def [Fintype F] (rho cp cs : ScalarParam3 E)
    (E_h H_h : StrainField3 E) (v_h w_h : VelField3 E) (t : ℝ) :
    eaStateIntFaceRHS m rho cp cs E_h H_h v_h w_h t =
      ∑ f' : F, (m.quadF f').eval fun x ↦
        let L := m.left f'; let R := m.right f'; let n := m.intNormal f' x
        eaForwardBoundaryTerm (rho L x) (cp L x) (cs L x) (rho R x) (cp R x) (cs R x) n (-n)
            (E_h L x t) (E_h R x t) (v_h L x t) (v_h R x t) (H_h L x t) (w_h L x t) +
          eaForwardBoundaryTerm (rho R x) (cp R x) (cs R x) (rho L x) (cp L x) (cs L x) (-n) n
            (E_h R x t) (E_h L x t) (v_h R x t) (v_h L x t) (H_h R x t) (w_h R x t) := rfl

/-- Exterior traction boundary-face sum of the forward DG RHS (Eq. (49) on `Γ`) at time `t`. -/
@[expose] noncomputable def eaStateBdyFaceRHS [Fintype B] (rho cp cs : ScalarParam3 E)
    (tBC : B → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (E_h H_h : StrainField3 E) (w_h : VelField3 E) (t : ℝ) : ℝ :=
  ∑ b : B, (m.quadB b).eval fun x ↦
    let e := m.elemB b; let n := m.bdyNormal b x
    eaForwardExteriorBoundaryTerm (rho e x) (cp e x) (cs e x) n (tBC b x t)
      (E_h e x t) (H_h e x t) (w_h e x t)

theorem eaStateBdyFaceRHS_def [Fintype B] (rho cp cs : ScalarParam3 E)
    (tBC : B → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (E_h H_h : StrainField3 E) (w_h : VelField3 E) (t : ℝ) :
    eaStateBdyFaceRHS m rho cp cs tBC E_h H_h w_h t =
      ∑ b : B, (m.quadB b).eval fun x ↦
        let e := m.elemB b; let n := m.bdyNormal b x
        eaForwardExteriorBoundaryTerm (rho e x) (cp e x) (cs e x) n (tBC b x t)
          (E_h e x t) (H_h e x t) (w_h e x t) := rfl

/-- Combined right-hand side (interior + exterior traction faces) of Eq. (49) at time `t`. -/
@[expose] noncomputable def eaStateStrongRHS [Fintype F] [Fintype B] (rho cp cs : ScalarParam3 E)
    (tBC : B → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (E_h H_h : StrainField3 E) (v_h w_h : VelField3 E) (t : ℝ) : ℝ :=
  eaStateIntFaceRHS m rho cp cs E_h H_h v_h w_h t +
    eaStateBdyFaceRHS m rho cp cs tBC E_h H_h w_h t

theorem eaStateStrongRHS_def [Fintype F] [Fintype B] (rho cp cs : ScalarParam3 E)
    (tBC : B → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (E_h H_h : StrainField3 E) (v_h w_h : VelField3 E) (t : ℝ) :
    eaStateStrongRHS m rho cp cs tBC E_h H_h v_h w_h t =
      eaStateIntFaceRHS m rho cp cs E_h H_h v_h w_h t +
        eaStateBdyFaceRHS m rho cp cs tBC E_h H_h w_h t := rfl

/-- Strong-form forward DG residual `LHS - RHS` of Eq. (49) at time `t`. -/
@[expose] noncomputable def eaStrongResidualAt [Fintype E] [Fintype F] [Fintype B]
    (rho cp cs : ScalarParam3 E) (f : VelField3 E)
    (tBC : B → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (E_h H_h : StrainField3 E) (v_h w_h : VelField3 E) (t : ℝ) : ℝ :=
  eaStateStrongLHS m rho cp cs f E_h H_h v_h w_h t -
    eaStateStrongRHS m rho cp cs tBC E_h H_h v_h w_h t

theorem eaStrongResidualAt_def [Fintype E] [Fintype F] [Fintype B]
    (rho cp cs : ScalarParam3 E) (f : VelField3 E)
    (tBC : B → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (E_h H_h : StrainField3 E) (v_h w_h : VelField3 E) (t : ℝ) :
    eaStrongResidualAt m rho cp cs f tBC E_h H_h v_h w_h t =
      eaStateStrongLHS m rho cp cs f E_h H_h v_h w_h t -
        eaStateStrongRHS m rho cp cs tBC E_h H_h v_h w_h t := rfl

/-- Semi-discrete DG forward solution predicate (Eq. (49), lines 1737–1747). -/
@[expose] def IsEAStateSolution [Fintype E] [Fintype F] [Fintype B] (T : ℝ)
    (Ph : Submodule ℝ (E → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ))
    (Qh : Submodule ℝ (E → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)))
    (rho cp cs : ScalarParam3 E) (f : VelField3 E)
    (tBC : B → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (E_h : StrainField3 E) (v_h : VelField3 E) : Prop :=
  (∀ t ∈ Set.Ioo (0 : ℝ) T, (fun e x ↦ E_h e x t) ∈ Ph ∧ (fun e x ↦ v_h e x t) ∈ Qh) ∧
    ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ H_test ∈ Ph, ∀ w_test ∈ Qh,
      eaStateStrongLHS m rho cp cs f E_h (fun e x _ ↦ H_test e x) v_h (fun e x _ ↦ w_test e x) t =
        eaStateStrongRHS m rho cp cs tBC E_h (fun e x _ ↦ H_test e x) v_h (fun e x _ ↦ w_test e x) t

/-- Semi-discrete strong-form elastic-acoustic Lagrangian combining Eq. (51) and Eq. (49). -/
@[expose] noncomputable def eaLagrangian [Fintype E] [Fintype F] [Fintype B] (T : ℝ)
    (rho cp cs : ScalarParam3 E) (f : VelField3 E)
    (tBC : B → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (jOmega : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (rp rs : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (E_h H_h : StrainField3 E) (v_h w_h : VelField3 E) : ℝ :=
  eaCost m T cp cs jOmega rp rs v_h +
    ∫ t in (0 : ℝ)..T, eaStrongResidualAt m rho cp cs f tBC E_h H_h v_h w_h t

theorem eaLagrangian_def [Fintype E] [Fintype F] [Fintype B] (T : ℝ)
    (rho cp cs : ScalarParam3 E) (f : VelField3 E)
    (tBC : B → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (jOmega : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (rp rs : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (E_h H_h : StrainField3 E) (v_h w_h : VelField3 E) :
    eaLagrangian m T rho cp cs f tBC jOmega rp rs E_h H_h v_h w_h =
      eaCost m T cp cs jOmega rp rs v_h +
        ∫ t in (0 : ℝ)..T, eaStrongResidualAt m rho cp cs f tBC E_h H_h v_h w_h t := rfl

/-- Left-hand side of the weak-form elastic-acoustic adjoint equation (Eq. (52),
lines 1826–1829) at time `t`. -/
@[expose] noncomputable def eaAdjWeakLHS [Fintype E] (rho cp cs : ScalarParam3 E)
    (H_h E_tilde : StrainField3 E) (w_h v_tilde : VelField3 E) (t : ℝ) : ℝ :=
  ∑ e : E, (m.quadE e).eval fun x ↦ eaAdjVolIntegrand rho cp cs H_h E_tilde w_h v_tilde e x t

theorem eaAdjWeakLHS_def [Fintype E] (rho cp cs : ScalarParam3 E)
    (H_h E_tilde : StrainField3 E) (w_h v_tilde : VelField3 E) (t : ℝ) :
    eaAdjWeakLHS m rho cp cs H_h E_tilde w_h v_tilde t =
      ∑ e : E, (m.quadE e).eval fun x ↦
        eaAdjVolIntegrand rho cp cs H_h E_tilde w_h v_tilde e x t := rfl

/-- Interior-face adjoint downwind flux sum in Eq. (52) (lines 1830–1831) at time `t`. -/
@[expose] noncomputable def eaAdjIntFaceSum [Fintype F] (rho cp cs : ScalarParam3 E)
    (H_h E_tilde : StrainField3 E) (w_h v_tilde : VelField3 E) (t : ℝ) : ℝ :=
  ∑ f' : F, (m.quadF f').eval fun x ↦
    let L := m.left f'; let R := m.right f'; let n := m.intNormal f' x
    eaAdjBoundaryTerm (rho L x) (cp L x) (cs L x) (rho R x) (cp R x) (cs R x) n (-n)
        (H_h L x t) (H_h R x t) (w_h L x t) (w_h R x t) (E_tilde L x t) (v_tilde L x t) +
      eaAdjBoundaryTerm (rho R x) (cp R x) (cs R x) (rho L x) (cp L x) (cs L x) (-n) n
        (H_h R x t) (H_h L x t) (w_h R x t) (w_h L x t) (E_tilde R x t) (v_tilde R x t)

theorem eaAdjIntFaceSum_def [Fintype F] (rho cp cs : ScalarParam3 E)
    (H_h E_tilde : StrainField3 E) (w_h v_tilde : VelField3 E) (t : ℝ) :
    eaAdjIntFaceSum m rho cp cs H_h E_tilde w_h v_tilde t =
      ∑ f' : F, (m.quadF f').eval fun x ↦
        let L := m.left f'; let R := m.right f'; let n := m.intNormal f' x
        eaAdjBoundaryTerm (rho L x) (cp L x) (cs L x) (rho R x) (cp R x) (cs R x) n (-n)
            (H_h L x t) (H_h R x t) (w_h L x t) (w_h R x t) (E_tilde L x t) (v_tilde L x t) +
          eaAdjBoundaryTerm (rho R x) (cp R x) (cs R x) (rho L x) (cp L x) (cs L x) (-n) n
            (H_h R x t) (H_h L x t) (w_h R x t) (w_h L x t) (E_tilde R x t) (v_tilde R x t) := rfl

/-- Exterior traction boundary-face adjoint downwind flux sum in Eq. (52) on `Γ` at time `t`. -/
@[expose] noncomputable def eaAdjBdyFaceSum [Fintype B] (rho cp cs : ScalarParam3 E)
    (H_h E_tilde : StrainField3 E) (w_h v_tilde : VelField3 E) (t : ℝ) : ℝ :=
  ∑ b : B, (m.quadB b).eval fun x ↦
    let e := m.elemB b; let n := m.bdyNormal b x
    eaAdjExteriorBoundaryTerm (rho e x) (cp e x) (cs e x) n
      (H_h e x t) (w_h e x t) (E_tilde e x t) (v_tilde e x t)

theorem eaAdjBdyFaceSum_def [Fintype B] (rho cp cs : ScalarParam3 E)
    (H_h E_tilde : StrainField3 E) (w_h v_tilde : VelField3 E) (t : ℝ) :
    eaAdjBdyFaceSum m rho cp cs H_h E_tilde w_h v_tilde t =
      ∑ b : B, (m.quadB b).eval fun x ↦
        let e := m.elemB b; let n := m.bdyNormal b x
        eaAdjExteriorBoundaryTerm (rho e x) (cp e x) (cs e x) n
          (H_h e x t) (w_h e x t) (E_tilde e x t) (v_tilde e x t) := rfl

/-- Right-hand side of the weak-form elastic-acoustic adjoint equation (Eq. (52),
lines 1830–1832, with the derivative `j'_Ω(v_h)` restored in place of line 1832's printed
`j_Ω(v_h)`) at time `t`. -/
@[expose] noncomputable def eaAdjWeakRHS [Fintype E] [Fintype F] [Fintype B]
    (rho cp cs : ScalarParam3 E)
    (jOmega : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (v_h : VelField3 E) (H_h E_tilde : StrainField3 E) (w_h v_tilde : VelField3 E) (t : ℝ) : ℝ :=
  -(eaAdjIntFaceSum m rho cp cs H_h E_tilde w_h v_tilde t +
      eaAdjBdyFaceSum m rho cp cs H_h E_tilde w_h v_tilde t) -
    ∑ e : E, (m.quadE e).eval fun x ↦ ⟪gradient (jOmega x t) (v_h e x t), v_tilde e x t⟫

theorem eaAdjWeakRHS_def [Fintype E] [Fintype F] [Fintype B]
    (rho cp cs : ScalarParam3 E)
    (jOmega : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (v_h : VelField3 E) (H_h E_tilde : StrainField3 E) (w_h v_tilde : VelField3 E) (t : ℝ) :
    eaAdjWeakRHS m rho cp cs jOmega v_h H_h E_tilde w_h v_tilde t =
      -(eaAdjIntFaceSum m rho cp cs H_h E_tilde w_h v_tilde t +
          eaAdjBdyFaceSum m rho cp cs H_h E_tilde w_h v_tilde t) -
        ∑ e : E, (m.quadE e).eval fun x ↦
          ⟪gradient (jOmega x t) (v_h e x t), v_tilde e x t⟫ := rfl

/-- Weak-form adjoint residual `LHS - RHS` of Eq. (52) at time `t`. -/
@[expose] noncomputable def eaAdjResidualAt [Fintype E] [Fintype F] [Fintype B]
    (rho cp cs : ScalarParam3 E)
    (jOmega : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (v_h : VelField3 E) (H_h E_tilde : StrainField3 E) (w_h v_tilde : VelField3 E) (t : ℝ) : ℝ :=
  eaAdjWeakLHS m rho cp cs H_h E_tilde w_h v_tilde t -
    eaAdjWeakRHS m rho cp cs jOmega v_h H_h E_tilde w_h v_tilde t

/-- Terminal-time boundary term from temporal integration by parts in `eaLagrangian`. -/
@[expose] noncomputable def eaAdjFinalTerm [Fintype E] (rho cp cs : ScalarParam3 E)
    (H_h E_tilde : StrainField3 E) (w_h v_tilde : VelField3 E) (T : ℝ) : ℝ :=
  ∑ e : E, (m.quadE e).eval fun x ↦
    frobInner (E_tilde e x T) (waveConstitutive (rho e x) (cp e x) (cs e x) (H_h e x T)) +
      rho e x * ⟪v_tilde e x T, w_h e x T⟫

/-- Semi-discrete DG weak adjoint solution predicate (Eq. (52), lines 1824–1834). -/
@[expose] def IsEAAdjointSolution [Fintype E] [Fintype F] [Fintype B] (T : ℝ)
    (Ph : Submodule ℝ (E → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ))
    (Qh : Submodule ℝ (E → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)))
    (rho cp cs : ScalarParam3 E)
    (jOmega : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (v_h : VelField3 E) (H_h : StrainField3 E) (w_h : VelField3 E) : Prop :=
  (∀ t ∈ Set.Ioo (0 : ℝ) T, (fun e x ↦ H_h e x t) ∈ Ph ∧ (fun e x ↦ w_h e x t) ∈ Qh) ∧
    (∀ e k, H_h e ((m.quadE e).nodes k) T = 0 ∧ w_h e ((m.quadE e).nodes k) T = 0) ∧
    ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ E_test ∈ Ph, ∀ v_test ∈ Qh,
      eaAdjWeakLHS m rho cp cs H_h (fun e x _ ↦ E_test e x) w_h (fun e x _ ↦ v_test e x) t =
        eaAdjWeakRHS m rho cp cs jOmega v_h H_h (fun e x _ ↦ E_test e x)
          w_h (fun e x _ ↦ v_test e x) t

/-! ### 3. First-Order Stationarity of the Semi-Discrete Elastic-Acoustic Lagrangian -/

private lemma eaStrongResidualAt_add_adj [Fintype E] [Fintype F] [Fintype B]
    (rho cp cs : ScalarParam3 E) (f : VelField3 E)
    (tBC : B → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (E_h H_h H_tilde : StrainField3 E) (v_h w_h w_tilde : VelField3 E) (s t : ℝ) :
    eaStrongResidualAt m rho cp cs f tBC E_h (fun e x τ ↦ H_h e x τ + s • H_tilde e x τ)
        v_h (fun e x τ ↦ w_h e x τ + s • w_tilde e x τ) t =
      eaStrongResidualAt m rho cp cs f tBC E_h H_h v_h w_h t +
        s * eaStrongResidualAt m rho cp cs f tBC E_h H_tilde v_h w_tilde t := by
  have hC : ∀ (r p q : ℝ) (A B : Matrix (Fin 3) (Fin 3) ℝ),
      waveConstitutive r p q (A + s • B) =
        waveConstitutive r p q A + s • waveConstitutive r p q B :=
    fun r p q A B ↦ by
      ext i j; simp only [waveConstitutive_def, isotropicConstitutive_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]; ring
  have hLHS : eaStateStrongLHS m rho cp cs f E_h (fun e x τ ↦ H_h e x τ + s • H_tilde e x τ)
        v_h (fun e x τ ↦ w_h e x τ + s • w_tilde e x τ) t =
      eaStateStrongLHS m rho cp cs f E_h H_h v_h w_h t +
        s * eaStateStrongLHS m rho cp cs f E_h H_tilde v_h w_tilde t := by
    simp only [eaStateStrongLHS, eaStateVolIntegrand, Acoustic.SpatialQuad.eval_apply, hC,
      frobInner_add_right, frobInner_smul_right, inner_add_right, inner_smul_right]
    simp_rw [show ∀ a b c d w : ℝ, w * ((a + s * b) + (c + s * d)) =
        w * (a + c) + s * (w * (b + d)) by intros; ring,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  have hInt : eaStateIntFaceRHS m rho cp cs E_h (fun e x τ ↦ H_h e x τ + s • H_tilde e x τ)
        v_h (fun e x τ ↦ w_h e x τ + s • w_tilde e x τ) t =
      eaStateIntFaceRHS m rho cp cs E_h H_h v_h w_h t +
        s * eaStateIntFaceRHS m rho cp cs E_h H_tilde v_h w_tilde t := by
    simp only [eaStateIntFaceRHS, Acoustic.SpatialQuad.eval_apply, eaForwardBoundaryTerm_add_adj]
    simp_rw [show ∀ a b c d w : ℝ, w * ((a + s * b) + (c + s * d)) =
        w * (a + c) + s * (w * (b + d)) by intros; ring,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  have hBdy : eaStateBdyFaceRHS m rho cp cs tBC E_h (fun e x τ ↦ H_h e x τ + s • H_tilde e x τ)
        (fun e x τ ↦ w_h e x τ + s • w_tilde e x τ) t =
      eaStateBdyFaceRHS m rho cp cs tBC E_h H_h w_h t +
        s * eaStateBdyFaceRHS m rho cp cs tBC E_h H_tilde w_tilde t := by
    simp only [eaStateBdyFaceRHS, Acoustic.SpatialQuad.eval_apply,
      eaForwardExteriorBoundaryTerm_add_adj]
    simp_rw [show ∀ a b w : ℝ, w * (a + s * b) = w * a + s * (w * b) by intros; ring,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [eaStrongResidualAt, eaStateStrongRHS, hLHS, hInt, hBdy]; ring

/-- Exact directional derivative of `eaLagrangian` with respect to the adjoint test variables
`(H_h, w_h)` recovers the integrated strong-form state residual Eq. (49). -/
theorem ea_lagrangian_var_adj_deriv [Fintype E] [Fintype F] [Fintype B] {T : ℝ}
    (rho cp cs : ScalarParam3 E) (f : VelField3 E)
    (tBC : B → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (jOmega : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (rp rs : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (E_h H_h H_tilde : StrainField3 E) (v_h w_h w_tilde : VelField3 E)
    (hRes0 : IntervalIntegrable (eaStrongResidualAt m rho cp cs f tBC E_h H_h v_h w_h) volume 0 T)
    (hRes1 : IntervalIntegrable
      (eaStrongResidualAt m rho cp cs f tBC E_h H_tilde v_h w_tilde) volume 0 T) :
    HasDerivAt
      (fun s : ℝ ↦ eaLagrangian m T rho cp cs f tBC jOmega rp rs E_h
        (fun e x t ↦ H_h e x t + s • H_tilde e x t) v_h
        (fun e x t ↦ w_h e x t + s • w_tilde e x t))
      (∫ t in (0 : ℝ)..T, eaStrongResidualAt m rho cp cs f tBC E_h H_tilde v_h w_tilde t) 0 := by
  have hAff :
      (fun s : ℝ ↦ eaLagrangian m T rho cp cs f tBC jOmega rp rs E_h
        (fun e x t ↦ H_h e x t + s • H_tilde e x t) v_h
        (fun e x t ↦ w_h e x t + s • w_tilde e x t)) =
      fun s : ℝ ↦ eaLagrangian m T rho cp cs f tBC jOmega rp rs E_h H_h v_h w_h +
        s * ∫ t in (0 : ℝ)..T, eaStrongResidualAt m rho cp cs f tBC E_h H_tilde v_h w_tilde t := by
    ext s
    simp only [eaLagrangian, eaStrongResidualAt_add_adj]
    rw [intervalIntegral.integral_add hRes0 (hRes1.const_mul s),
      intervalIntegral.integral_const_mul]; ring
  rw [hAff]
  simpa using (hasDerivAt_const (0 : ℝ)
      (eaLagrangian m T rho cp cs f tBC jOmega rp rs E_h H_h v_h w_h)).fun_add
    ((hasDerivAt_id (0 : ℝ)).mul_const
      (∫ t in (0 : ℝ)..T, eaStrongResidualAt m rho cp cs f tBC E_h H_tilde v_h w_tilde t))

/-- If `(E_h, v_h)` solves Eq. (49) (`IsEAStateSolution`), the adjoint variation of `eaLagrangian`
vanishes for every test direction `(H_tilde, w_tilde)` in `Ph × Qh`. -/
theorem ea_lagrangian_var_adj_eq_zero_of_state [Fintype E] [Fintype F] [Fintype B] {T : ℝ}
    (hT : 0 < T)
    (Ph : Submodule ℝ (E → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ))
    (Qh : Submodule ℝ (E → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)))
    (rho cp cs : ScalarParam3 E) (f : VelField3 E)
    (tBC : B → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (jOmega : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (rp rs : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (E_h H_h H_tilde : StrainField3 E) (v_h w_h w_tilde : VelField3 E)
    (hstate : IsEAStateSolution m T Ph Qh rho cp cs f tBC E_h v_h)
    (hTestMem : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      (fun e x ↦ H_tilde e x t) ∈ Ph ∧ (fun e x ↦ w_tilde e x t) ∈ Qh)
    (hRes0 : IntervalIntegrable (eaStrongResidualAt m rho cp cs f tBC E_h H_h v_h w_h) volume 0 T) :
    HasDerivAt
      (fun s : ℝ ↦ eaLagrangian m T rho cp cs f tBC jOmega rp rs E_h
        (fun e x t ↦ H_h e x t + s • H_tilde e x t) v_h
        (fun e x t ↦ w_h e x t + s • w_tilde e x t))
      0 0 := by
  have hZeroAe : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) T →
      eaStrongResidualAt m rho cp cs f tBC E_h H_tilde v_h w_tilde t = 0 := by
    have hne : ∀ᵐ t ∂volume, t ≠ T := by rw [ae_iff]; simp
    filter_upwards [hne] with t htT hmem
    rw [Set.uIoc_of_le hT.le] at hmem
    have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨hmem.1, lt_of_le_of_ne hmem.2 htT⟩
    obtain ⟨hH, hw⟩ := hTestMem t ht
    have hEq := hstate.2 t ht (fun e x ↦ H_tilde e x t) hH (fun e x ↦ w_tilde e x t) hw
    exact sub_eq_zero.mpr hEq
  have hRes1 : IntervalIntegrable
      (eaStrongResidualAt m rho cp cs f tBC E_h H_tilde v_h w_tilde) volume 0 T := by
    rw [intervalIntegrable_iff]
    exact (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.uIoc 0 T) volume).congr
      (by filter_upwards [ae_restrict_iff' measurableSet_uIoc |>.mpr hZeroAe] with t ht
          exact ht.symm)
  have hInt0 : (∫ t in (0 : ℝ)..T,
      eaStrongResidualAt m rho cp cs f tBC E_h H_tilde v_h w_tilde t) = 0 := by
    rw [intervalIntegral.integral_congr_ae hZeroAe, intervalIntegral.integral_zero]
  simpa [hInt0] using ea_lagrangian_var_adj_deriv m rho cp cs f tBC jOmega rp rs E_h H_h H_tilde
    v_h w_h w_tilde hRes0 hRes1

private lemma ea_intervalIntegrable_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
  have hEq : (fun t ↦ ∑ i ∈ s, f i t) = ∑ i ∈ s, f i := by ext t; simp
  rw [hEq]; exact IntervalIntegrable.sum s hf

private lemma ea_intervalIntegral_frobInner_ibp {T : ℝ} (rho cp cs : ℝ)
    {ET ET' H H' : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hET0 : ET 0 = 0)
    (hET : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i j : Fin 3, HasDerivAt (fun s ↦ ET s i j) (ET' t i j) t)
    (hH : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i j : Fin 3, HasDerivAt (fun s ↦ H s i j) (H' t i j) t)
    (hET' : ∀ i j : Fin 3, IntervalIntegrable (fun t ↦ ET' t i j) volume 0 T)
    (hH' : ∀ i j : Fin 3, IntervalIntegrable (fun t ↦ H' t i j) volume 0 T) :
    (∫ t in (0 : ℝ)..T, frobInner (ET' t) (waveConstitutive rho cp cs (H t))) =
      frobInner (ET T) (waveConstitutive rho cp cs (H T)) +
        ∫ t in (0 : ℝ)..T, frobInner (-H' t) (waveConstitutive rho cp cs (ET t)) := by
  have hCH : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i j : Fin 3,
      HasDerivAt (fun s ↦ waveConstitutive rho cp cs (H s) i j)
        (waveConstitutive rho cp cs (H' t) i j) t := fun t ht i j ↦ by
    simp only [waveConstitutive_def, isotropicConstitutive_apply, Matrix.trace, Matrix.diag_apply]
    exact (((HasDerivAt.fun_sum fun k _ ↦ hH t ht k k).const_mul _).mul_const _).add
      ((hH t ht i j).const_mul _)
  have hCH' : ∀ i j : Fin 3, IntervalIntegrable
      (fun t ↦ waveConstitutive rho cp cs (H' t) i j) volume 0 T := fun i j ↦ by
    have hEq : (fun t ↦ waveConstitutive rho cp cs (H' t) i j) =
        fun t ↦ lameLambda rho cp cs * (∑ k : Fin 3, H' t k k) *
          (1 : Matrix (Fin 3) (Fin 3) ℝ) i j + 2 * lameMu rho cs * H' t i j := by
      ext t; simp [waveConstitutive_def, isotropicConstitutive_apply, Matrix.trace]
    rw [hEq]
    exact (((ea_intervalIntegrable_sum Finset.univ (fun k t ↦ H' t k k)
      fun k _ ↦ hH' k k).const_mul _).mul_const _).add ((hH' i j).const_mul _)
  have hContET : ∀ i j : Fin 3, ContinuousOn (fun t ↦ ET t i j) (Set.uIcc 0 T) :=
    fun i j t ht ↦ (hET t ht i j).continuousAt.continuousWithinAt
  have hContCH : ∀ i j : Fin 3,
      ContinuousOn (fun t ↦ waveConstitutive rho cp cs (H t) i j) (Set.uIcc 0 T) :=
    fun i j t ht ↦ (hCH t ht i j).continuousAt.continuousWithinAt
  have hSymm : ∀ t, frobInner (-H' t) (waveConstitutive rho cp cs (ET t)) =
      -frobInner (ET t) (waveConstitutive rho cp cs (H' t)) := fun t ↦ by
    have hNeg : frobInner (-H' t) (waveConstitutive rho cp cs (ET t)) =
        -frobInner (H' t) (waveConstitutive rho cp cs (ET t)) := by
      simp only [frobInner_def, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]
    rw [hNeg, waveConstitutive_def, frobInner_comm (H' t), frobInner_isotropicConstitutive_symm]
    rfl
  simp_rw [hSymm, intervalIntegral.integral_neg]
  have hSumInt : ∀ (A B : ℝ → Matrix (Fin 3) (Fin 3) ℝ),
      (∀ i j : Fin 3, IntervalIntegrable (fun t ↦ A t i j * B t i j) volume 0 T) →
      (∫ t in (0 : ℝ)..T, frobInner (A t) (B t)) =
        ∑ i : Fin 3, ∑ j : Fin 3, ∫ t in (0 : ℝ)..T, A t i j * B t i j := fun A B hInt ↦ by
    simp only [frobInner_def]
    have hRow : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
        IntervalIntegrable (fun t ↦ ∑ j : Fin 3, A t i j * B t i j) volume 0 T := fun i _ ↦
      ea_intervalIntegrable_sum Finset.univ (fun j t ↦ A t i j * B t i j) fun j _ ↦ hInt i j
    exact (intervalIntegral.integral_finsetSum hRow).trans
      (Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_finsetSum fun j _ ↦ hInt i j)
  rw [hSumInt ET' (fun t ↦ waveConstitutive rho cp cs (H t))
      (fun i j ↦ (hET' i j).mul_continuousOn (hContCH i j)),
    hSumInt ET (fun t ↦ waveConstitutive rho cp cs (H' t))
      (fun i j ↦ (hCH' i j).continuousOn_mul (hContET i j))]
  simp only [frobInner_def]
  rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t ht ↦ hET t ht i j) (fun t ht ↦ hCH t ht i j) (hET' i j) (hCH' i j)
  have h0 : ET 0 i j = 0 := by simp [hET0]
  rw [h0, zero_mul, sub_zero] at hIBP
  linarith

private lemma ea_intervalIntegral_vel_ibp {T : ℝ} (rho : ℝ)
    {vT vT' w w' : ℝ → EuclideanSpace ℝ (Fin 3)} (hvT0 : vT 0 = 0)
    (hvT : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt vT (vT' t) t)
    (hw : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt w (w' t) t)
    (hvT' : IntervalIntegrable vT' volume 0 T)
    (hw' : IntervalIntegrable w' volume 0 T) :
    (∫ t in (0 : ℝ)..T, ⟪rho • vT' t, w t⟫) =
      rho * ⟪vT T, w T⟫ + ∫ t in (0 : ℝ)..T, -⟪rho • w' t, vT t⟫ := by
  have hL : (fun t ↦ ⟪rho • vT' t, w t⟫) = fun t ↦ rho * ⟪vT' t, w t⟫ := by
    ext t; simp [inner_smul_left]
  have hR : (fun t ↦ -⟪rho • w' t, vT t⟫) = fun t ↦ -(rho * ⟪vT t, w' t⟫) := by
    ext t; simp [inner_smul_left, real_inner_comm]
  rw [hL, hR, intervalIntegral.integral_const_mul, intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul]
  have hvTc : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i : Fin 3, HasDerivAt (fun s ↦ vT s i) (vT' t i) t :=
    fun t ht i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t (hvT t ht)
  have hwc : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i : Fin 3, HasDerivAt (fun s ↦ w s i) (w' t i) t :=
    fun t ht i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t (hw t ht)
  have hvT'c : ∀ i : Fin 3, IntervalIntegrable (fun t ↦ vT' t i) volume 0 T := fun i ↦ by
    rw [intervalIntegrable_iff]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (intervalIntegrable_iff.mp hvT')
  have hw'c : ∀ i : Fin 3, IntervalIntegrable (fun t ↦ w' t i) volume 0 T := fun i ↦ by
    rw [intervalIntegrable_iff]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (intervalIntegrable_iff.mp hw')
  have hContV : ∀ i : Fin 3, ContinuousOn (fun t ↦ vT t i) (Set.uIcc 0 T) :=
    fun i t ht ↦ (hvTc t ht i).continuousAt.continuousWithinAt
  have hContW : ∀ i : Fin 3, ContinuousOn (fun t ↦ w t i) (Set.uIcc 0 T) :=
    fun i t ht ↦ (hwc t ht i).continuousAt.continuousWithinAt
  have hIBP : (∫ t in (0 : ℝ)..T, ⟪vT' t, w t⟫) =
      ⟪vT T, w T⟫ - ∫ t in (0 : ℝ)..T, ⟪vT t, w' t⟫ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    rw [intervalIntegral.integral_finsetSum fun i _ ↦ (hvT'c i).continuousOn_mul (hContW i),
      intervalIntegral.integral_finsetSum fun i _ ↦ (hw'c i).mul_continuousOn (hContV i),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun t ht ↦ hwc t ht i) (fun t ht ↦ hvTc t ht i) (hw'c i) (hvT'c i)
    have h0 : vT 0 i = 0 := by simp [hvT0]
    rw [h0, mul_zero, sub_zero] at h1
    linarith
  rw [hIBP]; ring

private lemma ea_hasDerivAt_cost_vel [Fintype E] {T : ℝ}
    (jOmega : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (v_h v_tilde : VelField3 E)
    (hCostNode : ∀ e k, HasDerivAt
      (fun s : ℝ ↦ ∫ t in (0 : ℝ)..T, jOmega ((m.quadE e).nodes k) t
        (v_h e ((m.quadE e).nodes k) t + s • v_tilde e ((m.quadE e).nodes k) t))
      (∫ t in (0 : ℝ)..T, ⟪gradient (jOmega ((m.quadE e).nodes k) t)
        (v_h e ((m.quadE e).nodes k) t), v_tilde e ((m.quadE e).nodes k) t⟫) 0)
    (hCostInt : ∀ s : ℝ, ∀ e k, IntervalIntegrable
      (fun t ↦ jOmega ((m.quadE e).nodes k) t
        (v_h e ((m.quadE e).nodes k) t + s • v_tilde e ((m.quadE e).nodes k) t)) volume 0 T)
    (hGradInt : ∀ e k, IntervalIntegrable
      (fun t ↦ ⟪gradient (jOmega ((m.quadE e).nodes k) t)
        (v_h e ((m.quadE e).nodes k) t), v_tilde e ((m.quadE e).nodes k) t⟫) volume 0 T) :
    HasDerivAt
      (fun s : ℝ ↦ ∫ t in (0 : ℝ)..T, ∑ e : E, (m.quadE e).eval fun x ↦
        jOmega x t (v_h e x t + s • v_tilde e x t))
      (∫ t in (0 : ℝ)..T, ∑ e : E, (m.quadE e).eval fun x ↦
        ⟪gradient (jOmega x t) (v_h e x t), v_tilde e x t⟫) 0 := by
  have hSwapS : ∀ s : ℝ,
      (∫ t in (0 : ℝ)..T, ∑ e : E, (m.quadE e).eval fun x ↦
        jOmega x t (v_h e x t + s • v_tilde e x t)) =
      ∑ e : E, ∑ k : Fin (m.quadE e).n, (m.quadE e).weights k *
        ∫ t in (0 : ℝ)..T, jOmega ((m.quadE e).nodes k) t
          (v_h e ((m.quadE e).nodes k) t + s • v_tilde e ((m.quadE e).nodes k) t) := fun s ↦ by
    simp only [Acoustic.SpatialQuad.eval_apply]
    rw [intervalIntegral.integral_finsetSum fun e _ ↦ ea_intervalIntegrable_sum Finset.univ
        (fun k t ↦ (m.quadE e).weights k * jOmega ((m.quadE e).nodes k) t
          (v_h e ((m.quadE e).nodes k) t + s • v_tilde e ((m.quadE e).nodes k) t))
        fun k _ ↦ (hCostInt s e k).const_mul _]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun k _ ↦ (hCostInt s e k).const_mul _]
    exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _
  have hSwapG :
      (∫ t in (0 : ℝ)..T, ∑ e : E, (m.quadE e).eval fun x ↦
        ⟪gradient (jOmega x t) (v_h e x t), v_tilde e x t⟫) =
      ∑ e : E, ∑ k : Fin (m.quadE e).n, (m.quadE e).weights k *
        ∫ t in (0 : ℝ)..T, ⟪gradient (jOmega ((m.quadE e).nodes k) t)
          (v_h e ((m.quadE e).nodes k) t), v_tilde e ((m.quadE e).nodes k) t⟫ := by
    simp only [Acoustic.SpatialQuad.eval_apply]
    rw [intervalIntegral.integral_finsetSum fun e _ ↦ ea_intervalIntegrable_sum Finset.univ
        (fun k t ↦ (m.quadE e).weights k * ⟪gradient (jOmega ((m.quadE e).nodes k) t)
          (v_h e ((m.quadE e).nodes k) t), v_tilde e ((m.quadE e).nodes k) t⟫)
        fun k _ ↦ (hGradInt e k).const_mul _]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun k _ ↦ (hGradInt e k).const_mul _]
    exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _
  rw [funext hSwapS, hSwapG]
  exact HasDerivAt.fun_sum fun e _ ↦ HasDerivAt.fun_sum fun k _ ↦ (hCostNode e k).const_mul _

/-- **State-variation theorem deriving Eq. (52) from `eaLagrangian`**: differentiating the
semi-discrete strong-form elastic-acoustic Lagrangian with respect to `(E_h, v_h)` in an
admissible direction `(E_tilde, v_tilde)` satisfying `E_tilde(·, 0) = 0`, `v_tilde(·, 0) = 0`
yields `eaAdjFinalTerm + ∫_0^T eaAdjResidualAt dt` via temporal integration by parts,
`ea_interior_face_duality`, and `ea_exterior_face_duality`. -/
theorem ea_lagrangian_var_state_deriv [Fintype E] [Fintype F] [Fintype B] {T : ℝ}
    (rho cp cs : ScalarParam3 E) (f : VelField3 E)
    (tBC : B → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (jOmega : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (rp rs : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (E_h E_tilde H_h : StrainField3 E) (v_h v_tilde w_h : VelField3 E)
    (hET_symm : ∀ e x t, (E_tilde e x t).IsSymm)
    (hH_symm : ∀ e x t, (H_h e x t).IsSymm)
    (hET0 : ∀ e k, E_tilde e ((m.quadE e).nodes k) 0 = 0)
    (hvT0 : ∀ e k, v_tilde e ((m.quadE e).nodes k) 0 = 0)
    (hE_td : ∀ e k, ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i j : Fin 3,
      DifferentiableAt ℝ (fun τ ↦ E_h e ((m.quadE e).nodes k) τ i j) t)
    (hET_td : ∀ e k, ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i j : Fin 3,
      DifferentiableAt ℝ (fun τ ↦ E_tilde e ((m.quadE e).nodes k) τ i j) t)
    (hH_td : ∀ e k, ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i j : Fin 3,
      DifferentiableAt ℝ (fun τ ↦ H_h e ((m.quadE e).nodes k) τ i j) t)
    (hv_td : ∀ e k, ∀ t ∈ Set.uIcc (0 : ℝ) T,
      DifferentiableAt ℝ (fun τ ↦ v_h e ((m.quadE e).nodes k) τ) t)
    (hvT_td : ∀ e k, ∀ t ∈ Set.uIcc (0 : ℝ) T,
      DifferentiableAt ℝ (fun τ ↦ v_tilde e ((m.quadE e).nodes k) τ) t)
    (hw_td : ∀ e k, ∀ t ∈ Set.uIcc (0 : ℝ) T,
      DifferentiableAt ℝ (fun τ ↦ w_h e ((m.quadE e).nodes k) τ) t)
    (hET'_int : ∀ e k, ∀ i j : Fin 3, IntervalIntegrable
      (fun t ↦ strainTimeDeriv3 (E_tilde e) ((m.quadE e).nodes k) t i j) volume 0 T)
    (hH'_int : ∀ e k, ∀ i j : Fin 3, IntervalIntegrable
      (fun t ↦ strainTimeDeriv3 (H_h e) ((m.quadE e).nodes k) t i j) volume 0 T)
    (hvT'_int : ∀ e k, IntervalIntegrable
      (fun t ↦ velTimeDeriv3 (v_tilde e) ((m.quadE e).nodes k) t) volume 0 T)
    (hw'_int : ∀ e k, IntervalIntegrable
      (fun t ↦ velTimeDeriv3 (w_h e) ((m.quadE e).nodes k) t) volume 0 T)
    (hv_diff : ∀ e k, ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i : Fin 3,
      DifferentiableAt ℝ (fun y ↦ v_h e y t i) ((m.quadE e).nodes k))
    (hvT_diff : ∀ e k, ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i : Fin 3,
      DifferentiableAt ℝ (fun y ↦ v_tilde e y t i) ((m.quadE e).nodes k))
    (hCE_diff : ∀ e k, ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i j : Fin 3,
      DifferentiableAt ℝ (fun y ↦ waveConstitutive (rho e y) (cp e y) (cs e y) (E_h e y t) i j)
        ((m.quadE e).nodes k))
    (hCET_diff : ∀ e k, ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i j : Fin 3,
      DifferentiableAt ℝ (fun y ↦ waveConstitutive (rho e y) (cp e y) (cs e y) (E_tilde e y t) i j)
        ((m.quadE e).nodes k))
    (hCostNode : ∀ e k, HasDerivAt
      (fun s : ℝ ↦ ∫ t in (0 : ℝ)..T, jOmega ((m.quadE e).nodes k) t
        (v_h e ((m.quadE e).nodes k) t + s • v_tilde e ((m.quadE e).nodes k) t))
      (∫ t in (0 : ℝ)..T, ⟪gradient (jOmega ((m.quadE e).nodes k) t)
        (v_h e ((m.quadE e).nodes k) t), v_tilde e ((m.quadE e).nodes k) t⟫) 0)
    (hCostInt : ∀ s : ℝ, ∀ e k, IntervalIntegrable
      (fun t ↦ jOmega ((m.quadE e).nodes k) t
        (v_h e ((m.quadE e).nodes k) t + s • v_tilde e ((m.quadE e).nodes k) t)) volume 0 T)
    (hGradInt : ∀ e k, IntervalIntegrable
      (fun t ↦ ⟪gradient (jOmega ((m.quadE e).nodes k) t)
        (v_h e ((m.quadE e).nodes k) t), v_tilde e ((m.quadE e).nodes k) t⟫) volume 0 T)
    (hRes0 : IntervalIntegrable (eaStrongResidualAt m rho cp cs f tBC E_h H_h v_h w_h) volume 0 T)
    (hVarVolTimeE : ∀ e k, IntervalIntegrable (fun t ↦
      frobInner (strainTimeDeriv3 (E_tilde e) ((m.quadE e).nodes k) t)
        (waveConstitutive (rho e ((m.quadE e).nodes k)) (cp e ((m.quadE e).nodes k))
          (cs e ((m.quadE e).nodes k)) (H_h e ((m.quadE e).nodes k) t))) volume 0 T)
    (hVarVolTimeV : ∀ e k, IntervalIntegrable (fun t ↦
      ⟪(rho e ((m.quadE e).nodes k)) • velTimeDeriv3 (v_tilde e) ((m.quadE e).nodes k) t,
        w_h e ((m.quadE e).nodes k) t⟫) volume 0 T)
    (hAdjVolTimeH : ∀ e k, IntervalIntegrable (fun t ↦
      frobInner (-strainTimeDeriv3 (H_h e) ((m.quadE e).nodes k) t)
        (waveConstitutive (rho e ((m.quadE e).nodes k)) (cp e ((m.quadE e).nodes k))
          (cs e ((m.quadE e).nodes k)) (E_tilde e ((m.quadE e).nodes k) t))) volume 0 T)
    (hAdjVolTimeW : ∀ e k, IntervalIntegrable (fun t ↦
      -⟪(rho e ((m.quadE e).nodes k)) • velTimeDeriv3 (w_h e) ((m.quadE e).nodes k) t,
        v_tilde e ((m.quadE e).nodes k) t⟫) volume 0 T)
    (hVarVolSp : ∀ e k, IntervalIntegrable (fun t ↦
      -frobInner (waveConstitutive (rho e ((m.quadE e).nodes k)) (cp e ((m.quadE e).nodes k))
          (cs e ((m.quadE e).nodes k)) (H_h e ((m.quadE e).nodes k) t))
          (symGrad3 (fun y ↦ v_tilde e y t) ((m.quadE e).nodes k)) -
        ⟪w_h e ((m.quadE e).nodes k) t,
          tensorDiv3 (fun y ↦ waveConstitutive (rho e y) (cp e y) (cs e y) (E_tilde e y t))
            ((m.quadE e).nodes k)⟫) volume 0 T)
    (hAdjFaces : IntervalIntegrable (fun t ↦
      eaAdjIntFaceSum m rho cp cs H_h E_tilde w_h v_tilde t +
        eaAdjBdyFaceSum m rho cp cs H_h E_tilde w_h v_tilde t) volume 0 T) :
    HasDerivAt
      (fun s : ℝ ↦ eaLagrangian m T rho cp cs f tBC jOmega rp rs
        (fun e x t ↦ E_h e x t + s • E_tilde e x t) H_h
        (fun e x t ↦ v_h e x t + s • v_tilde e x t) w_h)
      (eaAdjFinalTerm m rho cp cs H_h E_tilde w_h v_tilde T +
        ∫ t in (0 : ℝ)..T, eaAdjResidualAt m rho cp cs jOmega v_h H_h E_tilde w_h v_tilde t) 0 := by
  have hCost : HasDerivAt
      (fun s : ℝ ↦ eaCost m T cp cs jOmega rp rs (fun e x t ↦ v_h e x t + s • v_tilde e x t))
      (∫ t in (0 : ℝ)..T, ∑ e : E, (m.quadE e).eval fun x ↦
        ⟪gradient (jOmega x t) (v_h e x t), v_tilde e x t⟫) 0 := by
    simp only [eaCost]
    exact ((ea_hasDerivAt_cost_vel m jOmega v_h v_tilde hCostNode hCostInt hGradInt).add_const
      _).add_const _
  let varRes : ℝ → ℝ := fun t ↦
    (∑ e : E, (m.quadE e).eval fun x ↦
      (frobInner (strainTimeDeriv3 (E_tilde e) x t)
          (waveConstitutive (rho e x) (cp e x) (cs e x) (H_h e x t)) +
        ⟪(rho e x) • velTimeDeriv3 (v_tilde e) x t, w_h e x t⟫) +
      (-frobInner (waveConstitutive (rho e x) (cp e x) (cs e x) (H_h e x t))
          (symGrad3 (fun y ↦ v_tilde e y t) x) -
        ⟪w_h e x t,
          tensorDiv3 (fun y ↦ waveConstitutive (rho e y) (cp e y) (cs e y) (E_tilde e y t)) x⟫)) +
    (eaAdjIntFaceSum m rho cp cs H_h E_tilde w_h v_tilde t +
      eaAdjBdyFaceSum m rho cp cs H_h E_tilde w_h v_tilde t)
  have hResLin : ∀ s : ℝ, ∀ t ∈ Set.uIcc (0 : ℝ) T,
      eaStrongResidualAt m rho cp cs f tBC (fun e x τ ↦ E_h e x τ + s • E_tilde e x τ) H_h
          (fun e x τ ↦ v_h e x τ + s • v_tilde e x τ) w_h t =
        eaStrongResidualAt m rho cp cs f tBC E_h H_h v_h w_h t + s * varRes t := by
    intro s t ht
    have hLHS : eaStateStrongLHS m rho cp cs f (fun e x τ ↦ E_h e x τ + s • E_tilde e x τ) H_h
          (fun e x τ ↦ v_h e x τ + s • v_tilde e x τ) w_h t =
        eaStateStrongLHS m rho cp cs f E_h H_h v_h w_h t +
          s * ∑ e : E, (m.quadE e).eval fun x ↦
            (frobInner (strainTimeDeriv3 (E_tilde e) x t)
                (waveConstitutive (rho e x) (cp e x) (cs e x) (H_h e x t)) +
              ⟪(rho e x) • velTimeDeriv3 (v_tilde e) x t, w_h e x t⟫) +
            (-frobInner (waveConstitutive (rho e x) (cp e x) (cs e x) (H_h e x t))
                (symGrad3 (fun y ↦ v_tilde e y t) x) -
              ⟪w_h e x t, tensorDiv3 (fun y ↦ waveConstitutive (rho e y) (cp e y) (cs e y)
                (E_tilde e y t)) x⟫) := by
      simp only [eaStateStrongLHS, Acoustic.SpatialQuad.eval_apply, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      let x := (m.quadE e).nodes k
      have hEt : strainTimeDeriv3 (fun y τ ↦ E_h e y τ + s • E_tilde e y τ) x t =
          strainTimeDeriv3 (E_h e) x t + s • strainTimeDeriv3 (E_tilde e) x t := by
        ext i j
        simp only [strainTimeDeriv3_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        have h1 := (hE_td e k t ht i j).hasDerivAt
        have h2 := ((hET_td e k t ht i j).hasDerivAt).const_mul s
        exact (h1.add h2).deriv
      have hvt : velTimeDeriv3 (fun y τ ↦ v_h e y τ + s • v_tilde e y τ) x t =
          velTimeDeriv3 (v_h e) x t + s • velTimeDeriv3 (v_tilde e) x t := by
        simp only [velTimeDeriv3_apply]
        have h1 := (hv_td e k t ht).hasDerivAt
        have h2 := ((hvT_td e k t ht).hasDerivAt).const_smul s
        exact (h1.add h2).deriv
      have hsg : symGrad3 (fun y ↦ v_h e y t + s • v_tilde e y t) x =
          symGrad3 (fun y ↦ v_h e y t) x + s • symGrad3 (fun y ↦ v_tilde e y t) x :=
        symGrad3_add_smul (hv_diff e k t ht) (hvT_diff e k t ht) s
      have hdiv : tensorDiv3 (fun y ↦ waveConstitutive (rho e y) (cp e y) (cs e y)
            (E_h e y t + s • E_tilde e y t)) x =
          tensorDiv3 (fun y ↦ waveConstitutive (rho e y) (cp e y) (cs e y) (E_h e y t)) x +
            s • tensorDiv3 (fun y ↦ waveConstitutive (rho e y) (cp e y) (cs e y)
              (E_tilde e y t)) x := by
        have hLin : (fun y ↦ waveConstitutive (rho e y) (cp e y) (cs e y)
              (E_h e y t + s • E_tilde e y t)) =
            fun y ↦ waveConstitutive (rho e y) (cp e y) (cs e y) (E_h e y t) +
              s • waveConstitutive (rho e y) (cp e y) (cs e y) (E_tilde e y t) := by
          ext y i j
          simp only [waveConstitutive_def, isotropicConstitutive_apply, Matrix.add_apply,
            Matrix.smul_apply, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]; ring
        have hDiffS : ∀ i j : Fin 3, DifferentiableAt ℝ
            (fun y ↦ (s • waveConstitutive (rho e y) (cp e y) (cs e y) (E_tilde e y t)) i j) x :=
          fun i j ↦ by
            simpa only [Matrix.smul_apply, smul_eq_mul] using
              (hCET_diff e k t ht i j).const_mul s
        rw [hLin, tensorDiv3_add (hCE_diff e k t ht) hDiffS, tensorDiv3_smul]
      have hPt : eaStateVolIntegrand rho cp cs f (fun e' y τ ↦ E_h e' y τ + s • E_tilde e' y τ)
            H_h (fun e' y τ ↦ v_h e' y τ + s • v_tilde e' y τ) w_h e x t =
          eaStateVolIntegrand rho cp cs f E_h H_h v_h w_h e x t +
            s * ((frobInner (strainTimeDeriv3 (E_tilde e) x t)
                (waveConstitutive (rho e x) (cp e x) (cs e x) (H_h e x t)) +
              ⟪(rho e x) • velTimeDeriv3 (v_tilde e) x t, w_h e x t⟫) +
            (-frobInner (waveConstitutive (rho e x) (cp e x) (cs e x) (H_h e x t))
                (symGrad3 (fun y ↦ v_tilde e y t) x) -
              ⟪w_h e x t, tensorDiv3 (fun y ↦ waveConstitutive (rho e y) (cp e y) (cs e y)
                (E_tilde e y t)) x⟫)) := by
        simp only [eaStateVolIntegrand, hEt, hvt, hsg, hdiv]
        have hF1 : strainTimeDeriv3 (E_h e) x t + s • strainTimeDeriv3 (E_tilde e) x t -
              (symGrad3 (fun y ↦ v_h e y t) x + s • symGrad3 (fun y ↦ v_tilde e y t) x) =
            (strainTimeDeriv3 (E_h e) x t - symGrad3 (fun y ↦ v_h e y t) x) +
              s • (strainTimeDeriv3 (E_tilde e) x t - symGrad3 (fun y ↦ v_tilde e y t) x) := by
          ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          ring
        have hV1 : rho e x • (velTimeDeriv3 (v_h e) x t + s • velTimeDeriv3 (v_tilde e) x t) -
              (tensorDiv3 (fun y ↦ waveConstitutive (rho e y) (cp e y) (cs e y) (E_h e y t)) x +
                s • tensorDiv3 (fun y ↦ waveConstitutive (rho e y) (cp e y) (cs e y)
                  (E_tilde e y t)) x + f e x t) =
            (rho e x • velTimeDeriv3 (v_h e) x t -
              (tensorDiv3 (fun y ↦ waveConstitutive (rho e y) (cp e y) (cs e y) (E_h e y t)) x +
                f e x t)) +
              s • (rho e x • velTimeDeriv3 (v_tilde e) x t -
                tensorDiv3 (fun y ↦ waveConstitutive (rho e y) (cp e y) (cs e y)
                  (E_tilde e y t)) x) := by
          ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
        simp only [hF1, hV1, frobInner_add_left, frobInner_smul_left, frobInner_sub_left,
          inner_add_left, inner_smul_left, inner_sub_left, starRingEnd_apply, star_trivial]
        rw [frobInner_comm (symGrad3 (fun y ↦ v_tilde e y t) x),
          real_inner_comm (tensorDiv3 _ x) (w_h e x t)]
        ring
      change (m.quadE e).weights k * eaStateVolIntegrand rho cp cs f
          (fun e' y τ ↦ E_h e' y τ + s • E_tilde e' y τ) H_h
          (fun e' y τ ↦ v_h e' y τ + s • v_tilde e' y τ) w_h e x t = _
      rw [hPt]; ring
    have hInt : -eaStateIntFaceRHS m rho cp cs (fun e x τ ↦ E_h e x τ + s • E_tilde e x τ) H_h
          (fun e x τ ↦ v_h e x τ + s • v_tilde e x τ) w_h t =
        -eaStateIntFaceRHS m rho cp cs E_h H_h v_h w_h t +
          s * eaAdjIntFaceSum m rho cp cs H_h E_tilde w_h v_tilde t := by
      simp only [eaStateIntFaceRHS, eaAdjIntFaceSum, Acoustic.SpatialQuad.eval_apply,
        eaForwardBoundaryTerm_add_state]
      simp_rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f' _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      let x := (m.quadF f').nodes k
      have hDual := ea_interior_face_duality
        (rhoL := rho (m.left f') x) (cpL := cp (m.left f') x) (csL := cs (m.left f') x)
        (rhoR := rho (m.right f') x) (cpR := cp (m.right f') x) (csR := cs (m.right f') x)
        (m.intNormal_norm f' x)
        (hET_symm (m.left f') x t) (hET_symm (m.right f') x t)
        (hH_symm (m.left f') x t) (hH_symm (m.right f') x t)
        (v_tilde (m.left f') x t) (v_tilde (m.right f') x t)
        (w_h (m.left f') x t) (w_h (m.right f') x t)
      have hEq : -((eaForwardBoundaryTerm (rho (m.left f') x) (cp (m.left f') x) (cs (m.left f') x)
            (rho (m.right f') x) (cp (m.right f') x) (cs (m.right f') x)
            (m.intNormal f' x) (-m.intNormal f' x) (E_h (m.left f') x t) (E_h (m.right f') x t)
            (v_h (m.left f') x t) (v_h (m.right f') x t) (H_h (m.left f') x t)
            (w_h (m.left f') x t) +
          s * eaForwardBoundaryTerm (rho (m.left f') x) (cp (m.left f') x) (cs (m.left f') x)
            (rho (m.right f') x) (cp (m.right f') x) (cs (m.right f') x)
            (m.intNormal f' x) (-m.intNormal f' x) (E_tilde (m.left f') x t)
            (E_tilde (m.right f') x t) (v_tilde (m.left f') x t) (v_tilde (m.right f') x t)
            (H_h (m.left f') x t) (w_h (m.left f') x t)) +
        (eaForwardBoundaryTerm (rho (m.right f') x) (cp (m.right f') x) (cs (m.right f') x)
            (rho (m.left f') x) (cp (m.left f') x) (cs (m.left f') x)
            (-m.intNormal f' x) (m.intNormal f' x) (E_h (m.right f') x t) (E_h (m.left f') x t)
            (v_h (m.right f') x t) (v_h (m.left f') x t) (H_h (m.right f') x t)
            (w_h (m.right f') x t) +
          s * eaForwardBoundaryTerm (rho (m.right f') x) (cp (m.right f') x) (cs (m.right f') x)
            (rho (m.left f') x) (cp (m.left f') x) (cs (m.left f') x)
            (-m.intNormal f' x) (m.intNormal f' x) (E_tilde (m.right f') x t)
            (E_tilde (m.left f') x t) (v_tilde (m.right f') x t) (v_tilde (m.left f') x t)
            (H_h (m.right f') x t) (w_h (m.right f') x t))) =
        -(eaForwardBoundaryTerm (rho (m.left f') x) (cp (m.left f') x) (cs (m.left f') x)
            (rho (m.right f') x) (cp (m.right f') x) (cs (m.right f') x)
            (m.intNormal f' x) (-m.intNormal f' x) (E_h (m.left f') x t) (E_h (m.right f') x t)
            (v_h (m.left f') x t) (v_h (m.right f') x t) (H_h (m.left f') x t)
            (w_h (m.left f') x t) +
          eaForwardBoundaryTerm (rho (m.right f') x) (cp (m.right f') x) (cs (m.right f') x)
            (rho (m.left f') x) (cp (m.left f') x) (cs (m.left f') x)
            (-m.intNormal f' x) (m.intNormal f' x) (E_h (m.right f') x t) (E_h (m.left f') x t)
            (v_h (m.right f') x t) (v_h (m.left f') x t) (H_h (m.right f') x t)
            (w_h (m.right f') x t)) +
        s * (eaAdjBoundaryTerm (rho (m.left f') x) (cp (m.left f') x) (cs (m.left f') x)
            (rho (m.right f') x) (cp (m.right f') x) (cs (m.right f') x)
            (m.intNormal f' x) (-m.intNormal f' x) (H_h (m.left f') x t) (H_h (m.right f') x t)
            (w_h (m.left f') x t) (w_h (m.right f') x t) (E_tilde (m.left f') x t)
            (v_tilde (m.left f') x t) +
          eaAdjBoundaryTerm (rho (m.right f') x) (cp (m.right f') x) (cs (m.right f') x)
            (rho (m.left f') x) (cp (m.left f') x) (cs (m.left f') x)
            (-m.intNormal f' x) (m.intNormal f' x) (H_h (m.right f') x t) (H_h (m.left f') x t)
            (w_h (m.right f') x t) (w_h (m.left f') x t) (E_tilde (m.right f') x t)
            (v_tilde (m.right f') x t)) := by linear_combination -s * hDual
      linear_combination (m.quadF f').weights k * hEq
    have hBdy : -eaStateBdyFaceRHS m rho cp cs tBC
          (fun e x τ ↦ E_h e x τ + s • E_tilde e x τ) H_h w_h t =
        -eaStateBdyFaceRHS m rho cp cs tBC E_h H_h w_h t +
          s * eaAdjBdyFaceSum m rho cp cs H_h E_tilde w_h v_tilde t := by
      simp only [eaStateBdyFaceRHS, eaAdjBdyFaceSum, Acoustic.SpatialQuad.eval_apply,
        eaForwardExteriorBoundaryTerm_add_state]
      simp_rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      let x := (m.quadB b).nodes k; let e := m.elemB b
      have hDual := ea_exterior_face_duality
        (rho := rho e x) (cp := cp e x) (cs := cs e x) (m.bdyNormal_norm b x)
        (hET_symm e x t) (hH_symm e x t) (v_tilde e x t) (w_h e x t)
      have hEq : -(eaForwardExteriorBoundaryTerm (rho e x) (cp e x) (cs e x) (m.bdyNormal b x)
            (tBC b x t) (E_h e x t) (H_h e x t) (w_h e x t) +
          s * eaForwardExteriorBoundaryTerm (rho e x) (cp e x) (cs e x) (m.bdyNormal b x)
            0 (E_tilde e x t) (H_h e x t) (w_h e x t)) =
        -eaForwardExteriorBoundaryTerm (rho e x) (cp e x) (cs e x) (m.bdyNormal b x)
            (tBC b x t) (E_h e x t) (H_h e x t) (w_h e x t) +
          s * eaAdjExteriorBoundaryTerm (rho e x) (cp e x) (cs e x) (m.bdyNormal b x)
            (H_h e x t) (w_h e x t) (E_tilde e x t) (v_tilde e x t) := by
        linear_combination -s * hDual
      linear_combination (m.quadB b).weights k * hEq
    simp only [eaStrongResidualAt, eaStateStrongRHS, varRes]; linarith
  have hVarInt : IntervalIntegrable varRes volume 0 T := by
    have hVolInt : IntervalIntegrable (fun t ↦ ∑ e : E, (m.quadE e).eval fun x ↦
        (frobInner (strainTimeDeriv3 (E_tilde e) x t)
            (waveConstitutive (rho e x) (cp e x) (cs e x) (H_h e x t)) +
          ⟪(rho e x) • velTimeDeriv3 (v_tilde e) x t, w_h e x t⟫) +
        (-frobInner (waveConstitutive (rho e x) (cp e x) (cs e x) (H_h e x t))
            (symGrad3 (fun y ↦ v_tilde e y t) x) -
          ⟪w_h e x t,
            tensorDiv3 (fun y ↦ waveConstitutive (rho e y) (cp e y) (cs e y) (E_tilde e y t)) x⟫))
        volume 0 T := by
      simp only [Acoustic.SpatialQuad.eval_apply]
      exact ea_intervalIntegrable_sum Finset.univ _ fun e _ ↦
        ea_intervalIntegrable_sum Finset.univ _ fun k _ ↦
          (((hVarVolTimeE e k).add (hVarVolTimeV e k)).add (hVarVolSp e k)).const_mul _
    exact hVolInt.add hAdjFaces
  have hResDeriv : HasDerivAt
      (fun s : ℝ ↦ ∫ t in (0 : ℝ)..T, eaStrongResidualAt m rho cp cs f tBC
        (fun e x τ ↦ E_h e x τ + s • E_tilde e x τ) H_h
        (fun e x τ ↦ v_h e x τ + s • v_tilde e x τ) w_h t)
      (∫ t in (0 : ℝ)..T, varRes t) 0 := by
    have hEq : (fun s : ℝ ↦ ∫ t in (0 : ℝ)..T, eaStrongResidualAt m rho cp cs f tBC
          (fun e x τ ↦ E_h e x τ + s • E_tilde e x τ) H_h
          (fun e x τ ↦ v_h e x τ + s • v_tilde e x τ) w_h t) =
        fun s : ℝ ↦ (∫ t in (0 : ℝ)..T, eaStrongResidualAt m rho cp cs f tBC E_h H_h v_h w_h t) +
          s * ∫ t in (0 : ℝ)..T, varRes t := by
      ext s
      rw [intervalIntegral.integral_congr (hResLin s),
        intervalIntegral.integral_add hRes0 (hVarInt.const_mul s),
        intervalIntegral.integral_const_mul]
    rw [hEq]
    simpa using (hasDerivAt_const (0 : ℝ)
        (∫ t in (0 : ℝ)..T, eaStrongResidualAt m rho cp cs f tBC E_h H_h v_h w_h t)).fun_add
      ((hasDerivAt_id (0 : ℝ)).mul_const (∫ t in (0 : ℝ)..T, varRes t))
  have hIBP_total :
      (∫ t in (0 : ℝ)..T, ∑ e : E, (m.quadE e).eval fun x ↦
        ⟪gradient (jOmega x t) (v_h e x t), v_tilde e x t⟫) +
      (∫ t in (0 : ℝ)..T, varRes t) =
      eaAdjFinalTerm m rho cp cs H_h E_tilde w_h v_tilde T +
        ∫ t in (0 : ℝ)..T, eaAdjResidualAt m rho cp cs jOmega v_h H_h E_tilde w_h v_tilde t := by
    have hVolIBP :
        (∫ t in (0 : ℝ)..T, ∑ e : E, (m.quadE e).eval fun x ↦
          (frobInner (strainTimeDeriv3 (E_tilde e) x t)
              (waveConstitutive (rho e x) (cp e x) (cs e x) (H_h e x t)) +
            ⟪(rho e x) • velTimeDeriv3 (v_tilde e) x t, w_h e x t⟫)) =
        eaAdjFinalTerm m rho cp cs H_h E_tilde w_h v_tilde T +
          ∫ t in (0 : ℝ)..T, ∑ e : E, (m.quadE e).eval fun x ↦
            (frobInner (-strainTimeDeriv3 (H_h e) x t)
                (waveConstitutive (rho e x) (cp e x) (cs e x) (E_tilde e x t)) +
              (-⟪(rho e x) • velTimeDeriv3 (w_h e) x t, v_tilde e x t⟫)) := by
      simp only [Acoustic.SpatialQuad.eval_apply, eaAdjFinalTerm]
      rw [intervalIntegral.integral_finsetSum fun e _ ↦ ea_intervalIntegrable_sum Finset.univ _
            fun k _ ↦ ((hVarVolTimeE e k).add (hVarVolTimeV e k)).const_mul _,
        intervalIntegral.integral_finsetSum fun e _ ↦ ea_intervalIntegrable_sum Finset.univ _
            fun k _ ↦ ((hAdjVolTimeH e k).add (hAdjVolTimeW e k)).const_mul _,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum fun k _ ↦
            ((hVarVolTimeE e k).add (hVarVolTimeV e k)).const_mul _,
        intervalIntegral.integral_finsetSum fun k _ ↦
            ((hAdjVolTimeH e k).add (hAdjVolTimeW e k)).const_mul _,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hVarVolTimeE e k) (hVarVolTimeV e k),
        intervalIntegral.integral_add (hAdjVolTimeH e k) (hAdjVolTimeW e k)]
      let x := (m.quadE e).nodes k
      have hIBP_E := ea_intervalIntegral_frobInner_ibp (rho e x) (cp e x) (cs e x)
        (ET := fun t ↦ E_tilde e x t) (ET' := fun t ↦ strainTimeDeriv3 (E_tilde e) x t)
        (H := fun t ↦ H_h e x t) (H' := fun t ↦ strainTimeDeriv3 (H_h e) x t) (hET0 e k)
        (fun t ht i j ↦ (hET_td e k t ht i j).hasDerivAt)
        (fun t ht i j ↦ (hH_td e k t ht i j).hasDerivAt)
        (hET'_int e k) (hH'_int e k)
      have hIBP_V := ea_intervalIntegral_vel_ibp (rho e x)
        (vT := fun t ↦ v_tilde e x t) (vT' := fun t ↦ velTimeDeriv3 (v_tilde e) x t)
        (w := fun t ↦ w_h e x t) (w' := fun t ↦ velTimeDeriv3 (w_h e) x t) (hvT0 e k)
        (fun t ht ↦ (hvT_td e k t ht).hasDerivAt)
        (fun t ht ↦ (hw_td e k t ht).hasDerivAt)
        (hvT'_int e k) (hw'_int e k)
      change (m.quadE e).weights k *
          ((∫ t in (0 : ℝ)..T, frobInner (strainTimeDeriv3 (E_tilde e) x t)
              (waveConstitutive (rho e x) (cp e x) (cs e x) (H_h e x t))) +
            ∫ t in (0 : ℝ)..T, ⟪(rho e x) • velTimeDeriv3 (v_tilde e) x t, w_h e x t⟫) =
        (m.quadE e).weights k *
          (frobInner (E_tilde e x T) (waveConstitutive (rho e x) (cp e x) (cs e x) (H_h e x T)) +
            rho e x * ⟪v_tilde e x T, w_h e x T⟫) +
        (m.quadE e).weights k *
          ((∫ t in (0 : ℝ)..T, frobInner (-strainTimeDeriv3 (H_h e) x t)
              (waveConstitutive (rho e x) (cp e x) (cs e x) (E_tilde e x t))) +
            ∫ t in (0 : ℝ)..T, -⟪(rho e x) • velTimeDeriv3 (w_h e) x t, v_tilde e x t⟫)
      rw [hIBP_E, hIBP_V]; ring
    have hT1 : IntervalIntegrable (fun t ↦ ∑ e : E, (m.quadE e).eval fun x ↦
        (frobInner (strainTimeDeriv3 (E_tilde e) x t)
            (waveConstitutive (rho e x) (cp e x) (cs e x) (H_h e x t)) +
          ⟪(rho e x) • velTimeDeriv3 (v_tilde e) x t, w_h e x t⟫)) volume 0 T := by
      simp only [Acoustic.SpatialQuad.eval_apply]
      exact ea_intervalIntegrable_sum Finset.univ _ fun e _ ↦
        ea_intervalIntegrable_sum Finset.univ _ fun k _ ↦
          ((hVarVolTimeE e k).add (hVarVolTimeV e k)).const_mul _
    have hT2 : IntervalIntegrable (fun t ↦ ∑ e : E, (m.quadE e).eval fun x ↦
        (frobInner (-strainTimeDeriv3 (H_h e) x t)
            (waveConstitutive (rho e x) (cp e x) (cs e x) (E_tilde e x t)) +
          (-⟪(rho e x) • velTimeDeriv3 (w_h e) x t, v_tilde e x t⟫))) volume 0 T := by
      simp only [Acoustic.SpatialQuad.eval_apply]
      exact ea_intervalIntegrable_sum Finset.univ _ fun e _ ↦
        ea_intervalIntegrable_sum Finset.univ _ fun k _ ↦
          ((hAdjVolTimeH e k).add (hAdjVolTimeW e k)).const_mul _
    have hSp : IntervalIntegrable (fun t ↦ ∑ e : E, (m.quadE e).eval fun x ↦
        (-frobInner (waveConstitutive (rho e x) (cp e x) (cs e x) (H_h e x t))
            (symGrad3 (fun y ↦ v_tilde e y t) x) -
          ⟪w_h e x t,
            tensorDiv3 (fun y ↦ waveConstitutive (rho e y) (cp e y) (cs e y) (E_tilde e y t)) x⟫))
        volume 0 T := by
      simp only [Acoustic.SpatialQuad.eval_apply]
      exact ea_intervalIntegrable_sum Finset.univ _ fun e _ ↦
        ea_intervalIntegrable_sum Finset.univ _ fun k _ ↦ (hVarVolSp e k).const_mul _
    have hCostG : IntervalIntegrable (fun t ↦ ∑ e : E, (m.quadE e).eval fun x ↦
        ⟪gradient (jOmega x t) (v_h e x t), v_tilde e x t⟫) volume 0 T := by
      simp only [Acoustic.SpatialQuad.eval_apply]
      exact ea_intervalIntegrable_sum Finset.univ _ fun e _ ↦
        ea_intervalIntegrable_sum Finset.univ _ fun k _ ↦ (hGradInt e k).const_mul _
    have hVarSplit : (∫ t in (0 : ℝ)..T, varRes t) =
        ((∫ t in (0 : ℝ)..T, ∑ e : E, (m.quadE e).eval fun x ↦
            (frobInner (strainTimeDeriv3 (E_tilde e) x t)
                (waveConstitutive (rho e x) (cp e x) (cs e x) (H_h e x t)) +
              ⟪(rho e x) • velTimeDeriv3 (v_tilde e) x t, w_h e x t⟫)) +
          (∫ t in (0 : ℝ)..T, ∑ e : E, (m.quadE e).eval fun x ↦
            (-frobInner (waveConstitutive (rho e x) (cp e x) (cs e x) (H_h e x t))
                (symGrad3 (fun y ↦ v_tilde e y t) x) -
              ⟪w_h e x t, tensorDiv3 (fun y ↦ waveConstitutive (rho e y) (cp e y) (cs e y)
                (E_tilde e y t)) x⟫))) +
        ∫ t in (0 : ℝ)..T, (eaAdjIntFaceSum m rho cp cs H_h E_tilde w_h v_tilde t +
          eaAdjBdyFaceSum m rho cp cs H_h E_tilde w_h v_tilde t) := by
      have hPt : varRes = fun t ↦
          ((∑ e : E, (m.quadE e).eval fun x ↦
              (frobInner (strainTimeDeriv3 (E_tilde e) x t)
                  (waveConstitutive (rho e x) (cp e x) (cs e x) (H_h e x t)) +
                ⟪(rho e x) • velTimeDeriv3 (v_tilde e) x t, w_h e x t⟫)) +
            (∑ e : E, (m.quadE e).eval fun x ↦
              (-frobInner (waveConstitutive (rho e x) (cp e x) (cs e x) (H_h e x t))
                  (symGrad3 (fun y ↦ v_tilde e y t) x) -
                ⟪w_h e x t, tensorDiv3 (fun y ↦ waveConstitutive (rho e y) (cp e y) (cs e y)
                  (E_tilde e y t)) x⟫))) +
          (eaAdjIntFaceSum m rho cp cs H_h E_tilde w_h v_tilde t +
            eaAdjBdyFaceSum m rho cp cs H_h E_tilde w_h v_tilde t) := by
        ext t; simp only [varRes, Acoustic.SpatialQuad.eval_apply, mul_add, Finset.sum_add_distrib]
      rw [hPt, intervalIntegral.integral_add (hT1.add hSp) hAdjFaces,
        intervalIntegral.integral_add hT1 hSp]
    have hAdjCombine :
        (∫ t in (0 : ℝ)..T, eaAdjResidualAt m rho cp cs jOmega v_h H_h E_tilde w_h v_tilde t) =
        ((∫ t in (0 : ℝ)..T, ∑ e : E, (m.quadE e).eval fun x ↦
            (frobInner (-strainTimeDeriv3 (H_h e) x t)
                (waveConstitutive (rho e x) (cp e x) (cs e x) (E_tilde e x t)) +
              (-⟪(rho e x) • velTimeDeriv3 (w_h e) x t, v_tilde e x t⟫))) +
          (∫ t in (0 : ℝ)..T, ∑ e : E, (m.quadE e).eval fun x ↦
            (-frobInner (waveConstitutive (rho e x) (cp e x) (cs e x) (H_h e x t))
                (symGrad3 (fun y ↦ v_tilde e y t) x) -
              ⟪w_h e x t, tensorDiv3 (fun y ↦ waveConstitutive (rho e y) (cp e y) (cs e y)
                (E_tilde e y t)) x⟫))) +
        ((∫ t in (0 : ℝ)..T, (eaAdjIntFaceSum m rho cp cs H_h E_tilde w_h v_tilde t +
            eaAdjBdyFaceSum m rho cp cs H_h E_tilde w_h v_tilde t)) +
          ∫ t in (0 : ℝ)..T, ∑ e : E, (m.quadE e).eval fun x ↦
            ⟪gradient (jOmega x t) (v_h e x t), v_tilde e x t⟫) := by
      rw [← intervalIntegral.integral_add hT2 hSp, ← intervalIntegral.integral_add hAdjFaces hCostG,
        ← intervalIntegral.integral_add (hT2.add hSp) (hAdjFaces.add hCostG)]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp only [eaAdjResidualAt, eaAdjWeakLHS, eaAdjWeakRHS, eaAdjVolIntegrand,
        Acoustic.SpatialQuad.eval_apply]
      have hVol : (∑ e : E, ∑ k : Fin (m.quadE e).n, (m.quadE e).weights k *
          (frobInner (-strainTimeDeriv3 (H_h e) ((m.quadE e).nodes k) t)
              (waveConstitutive (rho e ((m.quadE e).nodes k)) (cp e ((m.quadE e).nodes k))
                (cs e ((m.quadE e).nodes k)) (E_tilde e ((m.quadE e).nodes k) t)) -
            ⟪(rho e ((m.quadE e).nodes k)) • velTimeDeriv3 (w_h e) ((m.quadE e).nodes k) t,
              v_tilde e ((m.quadE e).nodes k) t⟫ -
            frobInner (waveConstitutive (rho e ((m.quadE e).nodes k)) (cp e ((m.quadE e).nodes k))
                (cs e ((m.quadE e).nodes k)) (H_h e ((m.quadE e).nodes k) t))
              (symGrad3 (fun y ↦ v_tilde e y t) ((m.quadE e).nodes k)) -
            ⟪w_h e ((m.quadE e).nodes k) t,
              tensorDiv3 (fun y ↦ waveConstitutive (rho e y) (cp e y) (cs e y) (E_tilde e y t))
                ((m.quadE e).nodes k)⟫)) =
          (∑ e : E, ∑ k : Fin (m.quadE e).n, (m.quadE e).weights k *
            (frobInner (-strainTimeDeriv3 (H_h e) ((m.quadE e).nodes k) t)
                (waveConstitutive (rho e ((m.quadE e).nodes k)) (cp e ((m.quadE e).nodes k))
                  (cs e ((m.quadE e).nodes k)) (E_tilde e ((m.quadE e).nodes k) t)) +
              (-⟪(rho e ((m.quadE e).nodes k)) • velTimeDeriv3 (w_h e) ((m.quadE e).nodes k) t,
                v_tilde e ((m.quadE e).nodes k) t⟫))) +
          (∑ e : E, ∑ k : Fin (m.quadE e).n, (m.quadE e).weights k *
            (-frobInner (waveConstitutive (rho e ((m.quadE e).nodes k)) (cp e ((m.quadE e).nodes k))
                (cs e ((m.quadE e).nodes k)) (H_h e ((m.quadE e).nodes k) t))
              (symGrad3 (fun y ↦ v_tilde e y t) ((m.quadE e).nodes k)) -
            ⟪w_h e ((m.quadE e).nodes k) t,
              tensorDiv3 (fun y ↦ waveConstitutive (rho e y) (cp e y) (cs e y) (E_tilde e y t))
                ((m.quadE e).nodes k)⟫)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      linarith
    rw [hVarSplit, hVolIBP, hAdjCombine]; ring
  exact (hCost.add hResDeriv).congr_deriv hIBP_total

/-- Stationarity corollary for Eq. (52): if `(H_h, w_h)` solves `IsEAAdjointSolution` (weak
adjoint Eq. (52) plus terminal conditions `H_h(·, T) = 0, w_h(·, T) = 0`), then the directional
derivative of `eaLagrangian` with respect to `(E_h, v_h)` vanishes for all admissible variations
`(E_tilde, v_tilde)` in `Ph × Qh` with homogeneous initial conditions. -/
theorem ea_lagrangian_var_state_eq_zero_of_adjoint [Fintype E] [Fintype F] [Fintype B] {T : ℝ}
    (hT : 0 < T)
    (Ph : Submodule ℝ (E → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ))
    (Qh : Submodule ℝ (E → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)))
    (rho cp cs : ScalarParam3 E) (f : VelField3 E)
    (tBC : B → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (jOmega : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (rp rs : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (E_h E_tilde H_h : StrainField3 E) (v_h v_tilde w_h : VelField3 E)
    (hadj : IsEAAdjointSolution m T Ph Qh rho cp cs jOmega v_h H_h w_h)
    (hVarMem : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      (fun e x ↦ E_tilde e x t) ∈ Ph ∧ (fun e x ↦ v_tilde e x t) ∈ Qh)
    (hET_symm : ∀ e x t, (E_tilde e x t).IsSymm)
    (hH_symm : ∀ e x t, (H_h e x t).IsSymm)
    (hET0 : ∀ e k, E_tilde e ((m.quadE e).nodes k) 0 = 0)
    (hvT0 : ∀ e k, v_tilde e ((m.quadE e).nodes k) 0 = 0)
    (hE_td : ∀ e k, ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i j : Fin 3,
      DifferentiableAt ℝ (fun τ ↦ E_h e ((m.quadE e).nodes k) τ i j) t)
    (hET_td : ∀ e k, ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i j : Fin 3,
      DifferentiableAt ℝ (fun τ ↦ E_tilde e ((m.quadE e).nodes k) τ i j) t)
    (hH_td : ∀ e k, ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i j : Fin 3,
      DifferentiableAt ℝ (fun τ ↦ H_h e ((m.quadE e).nodes k) τ i j) t)
    (hv_td : ∀ e k, ∀ t ∈ Set.uIcc (0 : ℝ) T,
      DifferentiableAt ℝ (fun τ ↦ v_h e ((m.quadE e).nodes k) τ) t)
    (hvT_td : ∀ e k, ∀ t ∈ Set.uIcc (0 : ℝ) T,
      DifferentiableAt ℝ (fun τ ↦ v_tilde e ((m.quadE e).nodes k) τ) t)
    (hw_td : ∀ e k, ∀ t ∈ Set.uIcc (0 : ℝ) T,
      DifferentiableAt ℝ (fun τ ↦ w_h e ((m.quadE e).nodes k) τ) t)
    (hET'_int : ∀ e k, ∀ i j : Fin 3, IntervalIntegrable
      (fun t ↦ strainTimeDeriv3 (E_tilde e) ((m.quadE e).nodes k) t i j) volume 0 T)
    (hH'_int : ∀ e k, ∀ i j : Fin 3, IntervalIntegrable
      (fun t ↦ strainTimeDeriv3 (H_h e) ((m.quadE e).nodes k) t i j) volume 0 T)
    (hvT'_int : ∀ e k, IntervalIntegrable
      (fun t ↦ velTimeDeriv3 (v_tilde e) ((m.quadE e).nodes k) t) volume 0 T)
    (hw'_int : ∀ e k, IntervalIntegrable
      (fun t ↦ velTimeDeriv3 (w_h e) ((m.quadE e).nodes k) t) volume 0 T)
    (hv_diff : ∀ e k, ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i : Fin 3,
      DifferentiableAt ℝ (fun y ↦ v_h e y t i) ((m.quadE e).nodes k))
    (hvT_diff : ∀ e k, ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i : Fin 3,
      DifferentiableAt ℝ (fun y ↦ v_tilde e y t i) ((m.quadE e).nodes k))
    (hCE_diff : ∀ e k, ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i j : Fin 3,
      DifferentiableAt ℝ (fun y ↦ waveConstitutive (rho e y) (cp e y) (cs e y) (E_h e y t) i j)
        ((m.quadE e).nodes k))
    (hCET_diff : ∀ e k, ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i j : Fin 3,
      DifferentiableAt ℝ (fun y ↦ waveConstitutive (rho e y) (cp e y) (cs e y) (E_tilde e y t) i j)
        ((m.quadE e).nodes k))
    (hCostNode : ∀ e k, HasDerivAt
      (fun s : ℝ ↦ ∫ t in (0 : ℝ)..T, jOmega ((m.quadE e).nodes k) t
        (v_h e ((m.quadE e).nodes k) t + s • v_tilde e ((m.quadE e).nodes k) t))
      (∫ t in (0 : ℝ)..T, ⟪gradient (jOmega ((m.quadE e).nodes k) t)
        (v_h e ((m.quadE e).nodes k) t), v_tilde e ((m.quadE e).nodes k) t⟫) 0)
    (hCostInt : ∀ s : ℝ, ∀ e k, IntervalIntegrable
      (fun t ↦ jOmega ((m.quadE e).nodes k) t
        (v_h e ((m.quadE e).nodes k) t + s • v_tilde e ((m.quadE e).nodes k) t)) volume 0 T)
    (hGradInt : ∀ e k, IntervalIntegrable
      (fun t ↦ ⟪gradient (jOmega ((m.quadE e).nodes k) t)
        (v_h e ((m.quadE e).nodes k) t), v_tilde e ((m.quadE e).nodes k) t⟫) volume 0 T)
    (hRes0 : IntervalIntegrable (eaStrongResidualAt m rho cp cs f tBC E_h H_h v_h w_h) volume 0 T)
    (hVarVolTimeE : ∀ e k, IntervalIntegrable (fun t ↦
      frobInner (strainTimeDeriv3 (E_tilde e) ((m.quadE e).nodes k) t)
        (waveConstitutive (rho e ((m.quadE e).nodes k)) (cp e ((m.quadE e).nodes k))
          (cs e ((m.quadE e).nodes k)) (H_h e ((m.quadE e).nodes k) t))) volume 0 T)
    (hVarVolTimeV : ∀ e k, IntervalIntegrable (fun t ↦
      ⟪(rho e ((m.quadE e).nodes k)) • velTimeDeriv3 (v_tilde e) ((m.quadE e).nodes k) t,
        w_h e ((m.quadE e).nodes k) t⟫) volume 0 T)
    (hAdjVolTimeH : ∀ e k, IntervalIntegrable (fun t ↦
      frobInner (-strainTimeDeriv3 (H_h e) ((m.quadE e).nodes k) t)
        (waveConstitutive (rho e ((m.quadE e).nodes k)) (cp e ((m.quadE e).nodes k))
          (cs e ((m.quadE e).nodes k)) (E_tilde e ((m.quadE e).nodes k) t))) volume 0 T)
    (hAdjVolTimeW : ∀ e k, IntervalIntegrable (fun t ↦
      -⟪(rho e ((m.quadE e).nodes k)) • velTimeDeriv3 (w_h e) ((m.quadE e).nodes k) t,
        v_tilde e ((m.quadE e).nodes k) t⟫) volume 0 T)
    (hVarVolSp : ∀ e k, IntervalIntegrable (fun t ↦
      -frobInner (waveConstitutive (rho e ((m.quadE e).nodes k)) (cp e ((m.quadE e).nodes k))
          (cs e ((m.quadE e).nodes k)) (H_h e ((m.quadE e).nodes k) t))
          (symGrad3 (fun y ↦ v_tilde e y t) ((m.quadE e).nodes k)) -
        ⟪w_h e ((m.quadE e).nodes k) t,
          tensorDiv3 (fun y ↦ waveConstitutive (rho e y) (cp e y) (cs e y) (E_tilde e y t))
            ((m.quadE e).nodes k)⟫) volume 0 T)
    (hAdjFaces : IntervalIntegrable (fun t ↦
      eaAdjIntFaceSum m rho cp cs H_h E_tilde w_h v_tilde t +
        eaAdjBdyFaceSum m rho cp cs H_h E_tilde w_h v_tilde t) volume 0 T) :
    HasDerivAt
      (fun s : ℝ ↦ eaLagrangian m T rho cp cs f tBC jOmega rp rs
        (fun e x t ↦ E_h e x t + s • E_tilde e x t) H_h
        (fun e x t ↦ v_h e x t + s • v_tilde e x t) w_h)
      0 0 := by
  have hFT : eaAdjFinalTerm m rho cp cs H_h E_tilde w_h v_tilde T = 0 := by
    simp only [eaAdjFinalTerm, Acoustic.SpatialQuad.eval_apply]
    refine Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    obtain ⟨hHT, hwT⟩ := hadj.2.1 e k
    simp [hHT, hwT, waveConstitutive_def, isotropicConstitutive_def, frobInner_def]
  have hResZero : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) T →
      eaAdjResidualAt m rho cp cs jOmega v_h H_h E_tilde w_h v_tilde t = 0 := by
    have hne : ∀ᵐ t ∂volume, t ≠ T := by rw [ae_iff]; simp
    filter_upwards [hne] with t htT hmem
    rw [Set.uIoc_of_le hT.le] at hmem
    have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨hmem.1, lt_of_le_of_ne hmem.2 htT⟩
    obtain ⟨hE, hv⟩ := hVarMem t ht
    exact sub_eq_zero.mpr (hadj.2.2 t ht (fun e x ↦ E_tilde e x t) hE (fun e x ↦ v_tilde e x t) hv)
  have hDeriv := ea_lagrangian_var_state_deriv m rho cp cs f tBC jOmega rp rs E_h E_tilde H_h
    v_h v_tilde w_h hET_symm hH_symm hET0 hvT0 hE_td hET_td hH_td hv_td hvT_td hw_td hET'_int
    hH'_int hvT'_int hw'_int hv_diff hvT_diff hCE_diff hCET_diff hCostNode hCostInt hGradInt hRes0
    hVarVolTimeE hVarVolTimeV hAdjVolTimeH hAdjVolTimeW hVarVolSp hAdjFaces
  have hInt0 : (∫ t in (0 : ℝ)..T,
      eaAdjResidualAt m rho cp cs jOmega v_h H_h E_tilde w_h v_tilde t) = 0 := by
    rw [intervalIntegral.integral_congr_ae hResZero, intervalIntegral.integral_zero]
  simpa [hFT, hInt0] using hDeriv

end MeshForms

end SemiDiscreteEA

end Papers.arxiv_1311_6900.ElasticAcoustic
