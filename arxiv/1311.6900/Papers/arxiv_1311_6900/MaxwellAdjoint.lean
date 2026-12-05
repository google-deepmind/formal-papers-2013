module

public import Papers.arxiv_1311_6900.Maxwell
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Semi-Discrete DG Maxwell Lagrangian and Adjoint Stationarity

Formalization of the semi-discrete discontinuous Galerkin cost functional, strong-form Maxwell
Lagrangian, weak and strong adjoint equations, and first-order stationarity conditions from
Section 3.3 (*Maxwell's equations*) of L. C. Wilcox, G. Stadler, T. Bui-Thanh, and O. Ghattas,
*Discretely exact derivatives for hyperbolic PDE-constrained optimization problems discretized by
the discontinuous Galerkin method* (`arXiv:1311.6900`,
`dggradient_clean.tex`, lines 1530–1640; public domain dedication
`http://creativecommons.org/publicdomain/`).

Continuous 3D calculus, numerical fluxes, and face adjoint duality are imported from
`Papers.«arxiv-1311.6900».Maxwell`, and the discrete adjoint gradient identities and concrete
witnesses are formalized under standard Lean axioms in `Papers.«arxiv-1311.6900».MaxwellGradient`.

## Main declarations

- **Mesh & cost functional**: `SpatialQuad`, `MaxwellMesh`, `IsValidMaxwellMaterial`,
  `HasPosElemWeights`, `DGField3`, `timeDeriv3`, `elemY`, `elemZ`, `maxwellVolumeCostAt`,
  `maxwellBdyCostAt`, `maxwellCost`.
- **State, Lagrangian & adjoint residuals**: `maxwellStateLhsAt`, `maxwellStateIntRhsAt`,
  `maxwellStateBdyRhsAt`, `maxwellStateRhsAt`, `maxwellStrongResidualAt`, `maxwellLagrangian`,
  `maxwellAdjLhsAt`, `maxwellAdjIntRhsAt`, `maxwellAdjBdyRhsAt`, `maxwellAdjRhsAt`,
  `maxwellAdjResidualAt`, `maxwellAdjFinalTerm`, `maxwellGradIntegrandAt`.
- **Stationarity**: `IsMaxwellStateVar`, `IsMaxwellFieldReg`, `maxwell_lagrangian_var_adj_deriv`,
  `maxwell_lagrangian_var_adj`, `maxwell_lagrangian_var_state_deriv`,
  `maxwell_lagrangian_var_state`.
-/

public section

namespace Papers.arxiv_1311_6900.Maxwell

open MeasureTheory Set
open scoped ContDiff Gradient InnerProductSpace Interval Topology
/-! ### 5. Semi-discrete DG mesh, Maxwell Lagrangian, stationarity, and exact gradient -/

section SemiDiscreteMaxwell

/-- Discrete spatial quadrature rule on `ℝ³` with `numNodes` nodes and weights. -/
structure SpatialQuad where
  /-- Number of quadrature nodes. -/
  numNodes : ℕ
  /-- Quadrature node coordinates in `ℝ³`. -/
  points : Fin numNodes → EuclideanSpace ℝ (Fin 3)
  /-- Quadrature weights. -/
  weights : Fin numNodes → ℝ

/-- Evaluate a scalar function `φ` against the quadrature rule `Q`. -/
@[expose] def SpatialQuad.eval (Q : SpatialQuad) (φ : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∑ k : Fin Q.numNodes, Q.weights k * φ (Q.points k)
@[simp, grind =] theorem SpatialQuad.eval_apply (Q : SpatialQuad)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    Q.eval φ = ∑ k : Fin Q.numNodes, Q.weights k * φ (Q.points k) := rfl

/-- Semi-discrete 3D Maxwell DG mesh with element, interior-face, and boundary-face quadratures. -/
structure MaxwellMesh where
  /-- Number of volume elements. -/
  numElems : ℕ
  /-- Number of interior faces. -/
  numIntFaces : ℕ
  /-- Number of boundary faces. -/
  numBdyFaces : ℕ
  /-- Volume quadrature rule per element. -/
  elemQuad : Fin numElems → SpatialQuad
  /-- Surface quadrature rule per interior face. -/
  intQuad : Fin numIntFaces → SpatialQuad
  /-- Surface quadrature rule per boundary face. -/
  bdyQuad : Fin numBdyFaces → SpatialQuad
  /-- Left (`-`) element index of each interior face. -/
  intLeft : Fin numIntFaces → Fin numElems
  /-- Right (`+`) element index of each interior face. -/
  intRight : Fin numIntFaces → Fin numElems
  /-- Unit outward normal from `intLeft f` on interior face `f`. -/
  intNormal : Fin numIntFaces → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)
  /-- Adjacent element index of each boundary face. -/
  bdyElem : Fin numBdyFaces → Fin numElems
  /-- Outward unit normal on boundary face `b`. -/
  bdyNormal : Fin numBdyFaces → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)
  /-- Magnetic permeability `μ` on each element. -/
  mu : Fin numElems → EuclideanSpace ℝ (Fin 3) → ℝ
  /-- Electric permittivity `ε` on each element. -/
  eps : Fin numElems → EuclideanSpace ℝ (Fin 3) → ℝ

/-- Positivity of permeability `μ` and permittivity `ε` on every element. -/
@[expose] def IsValidMaxwellMaterial (M : MaxwellMesh) : Prop := ∀ e x, 0 < M.mu e x ∧ 0 < M.eps e x
/-- Positivity of volume quadrature weights on every element. -/
@[expose] def HasPosElemWeights (M : MaxwellMesh) : Prop := ∀ e k, 0 < (M.elemQuad e).weights k
/-- Elementwise time-dependent 3D DG vector field on `MaxwellMesh`. -/
abbrev DGField3 (M : MaxwellMesh) : Type :=
  Fin M.numElems → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)
/-- Time derivative `∂_t u(x, t)` of a 3D vector field. -/
@[expose] noncomputable def timeDeriv3 (u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) := deriv (fun s ↦ u x s) t
@[simp, grind =] theorem timeDeriv3_apply
    (u : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : timeDeriv3 u x t = deriv (fun s ↦ u x s) t := rfl
/-- Local conductance `Y_e(x) = √(ε_e(x) / μ_e(x))` on element `e`. -/
@[expose]
noncomputable def elemY (M : MaxwellMesh) (e : Fin M.numElems) (x : EuclideanSpace ℝ (Fin 3)) :
    ℝ := conductance (M.mu e x) (M.eps e x)
theorem elemY_def (M : MaxwellMesh) (e : Fin M.numElems) (x : EuclideanSpace ℝ (Fin 3)) :
    elemY M e x = conductance (M.mu e x) (M.eps e x) := rfl
/-- Local impedance `Z_e(x) = √(μ_e(x) / ε_e(x))` on element `e`. -/
@[expose]
noncomputable def elemZ (M : MaxwellMesh) (e : Fin M.numElems) (x : EuclideanSpace ℝ (Fin 3)) :
    ℝ := impedance (M.mu e x) (M.eps e x)
theorem elemZ_def (M : MaxwellMesh) (e : Fin M.numElems) (x : EuclideanSpace ℝ (Fin 3)) :
    elemZ M e x = impedance (M.mu e x) (M.eps e x) := rfl
/-- Volume integrand `∑_e ∫_{Ω_e} j_Ω(E_h) dx` of the Maxwell cost functional at time `t`. -/
@[expose] noncomputable def maxwellVolumeCostAt (M : MaxwellMesh)
    (jOmega : EuclideanSpace ℝ (Fin 3) → ℝ) (E : DGField3 M) (t : ℝ) : ℝ :=
  ∑ e : Fin M.numElems, (M.elemQuad e).eval (fun x ↦ jOmega (E e x t))
/-- Boundary regularization integrand `∑_b ∫_{Γ_b} r(J_s) ds` at time `t`. -/
@[expose] noncomputable def maxwellBdyCostAt (M : MaxwellMesh) (r : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Js : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  ∑ b : Fin M.numBdyFaces, (M.bdyQuad b).eval (fun x ↦ r (Js x t))
/-- Space-time Maxwell objective functional `J(E_h, J_s)` (Eq. (39)). -/
@[expose] noncomputable def maxwellCost (M : MaxwellMesh) (jOmega r : EuclideanSpace ℝ (Fin 3) → ℝ)
    (T : ℝ) (Js : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) (E : DGField3 M) : ℝ :=
  (∫ t in (0 : ℝ)..T, maxwellVolumeCostAt M jOmega E t) +
    (∫ t in (0 : ℝ)..T, maxwellBdyCostAt M r Js t)
theorem maxwellCost_def (M : MaxwellMesh) (jOmega r : EuclideanSpace ℝ (Fin 3) → ℝ)
    (T : ℝ) (Js : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) (E : DGField3 M) :
    maxwellCost M jOmega r T Js E =
      (∫ t in (0 : ℝ)..T, maxwellVolumeCostAt M jOmega E t) +
        (∫ t in (0 : ℝ)..T, maxwellBdyCostAt M r Js t) := rfl
/-- Elementwise strong-form Maxwell volume PDE residual paired with `(G_h, F_h)` at time `t`. -/
@[expose]
noncomputable def maxwellStateLhsAt (M : MaxwellMesh) (H E G F : DGField3 M) (t : ℝ) : ℝ :=
  ∑ e : Fin M.numElems, (M.elemQuad e).eval fun x ↦
    ⟪M.mu e x • timeDeriv3 (H e) x t + classicalCurl3 (fun y ↦ E e y t) x, G e x t⟫_ℝ +
      ⟪M.eps e x • timeDeriv3 (E e) x t - classicalCurl3 (fun y ↦ H e y t) x, F e x t⟫_ℝ
/-- Interior-face strong-form Maxwell DG numerical flux contribution at time `t`. -/
@[expose]
noncomputable def maxwellStateIntRhsAt (M : MaxwellMesh) (H E G F : DGField3 M) (t : ℝ) : ℝ :=
  ∑ f : Fin M.numIntFaces, (M.intQuad f).eval fun x ↦
    let L := M.intLeft f; let R := M.intRight f; let n := M.intNormal f x
    maxwellFaceStrongTerm n (elemY M L x) (elemY M R x) (elemZ M L x) (elemZ M R x)
        (H L x t) (H R x t) (E L x t) (E R x t) (G L x t) (F L x t) +
      maxwellFaceStrongTerm (-n) (elemY M R x) (elemY M L x) (elemZ M R x) (elemZ M L x)
        (H R x t) (H L x t) (E R x t) (E L x t) (G R x t) (F R x t)
/-- Boundary-face strong-form Maxwell DG numerical flux contribution at time `t`. -/
@[expose] noncomputable def maxwellStateBdyRhsAt (M : MaxwellMesh)
    (Js : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (H E G F : DGField3 M) (t : ℝ) : ℝ :=
  ∑ b : Fin M.numBdyFaces, (M.bdyQuad b).eval fun x ↦
    let e := M.bdyElem b
    maxwellFaceStrongTerm (M.bdyNormal b x) (elemY M e x) (elemY M e x) (elemZ M e x)
      (elemZ M e x) (H e x t) (maxwellBoundaryHPlus (H e x t) (Js x t))
      (E e x t) (maxwellBoundaryEPlus (E e x t)) (G e x t) (F e x t)
theorem maxwellStateBdyRhsAt_def (M : MaxwellMesh)
    (Js : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (H E G F : DGField3 M) (t : ℝ) :
    maxwellStateBdyRhsAt M Js H E G F t =
      ∑ b : Fin M.numBdyFaces, (M.bdyQuad b).eval fun x ↦
        let e := M.bdyElem b
        maxwellFaceStrongTerm (M.bdyNormal b x) (elemY M e x) (elemY M e x) (elemZ M e x)
          (elemZ M e x) (H e x t) (maxwellBoundaryHPlus (H e x t) (Js x t))
          (E e x t) (maxwellBoundaryEPlus (E e x t)) (G e x t) (F e x t) := rfl
/-- Combined interior and boundary strong-form Maxwell DG face terms at time `t`. -/
@[expose] noncomputable def maxwellStateRhsAt (M : MaxwellMesh)
    (Js : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (H E G F : DGField3 M) (t : ℝ) : ℝ :=
  maxwellStateIntRhsAt M H E G F t + maxwellStateBdyRhsAt M Js H E G F t
theorem maxwellStateRhsAt_def (M : MaxwellMesh)
    (Js : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (H E G F : DGField3 M) (t : ℝ) :
    maxwellStateRhsAt M Js H E G F t =
      maxwellStateIntRhsAt M H E G F t + maxwellStateBdyRhsAt M Js H E G F t := rfl
/-- Total semi-discrete strong-form Maxwell DG residual `LHS - RHS` at time `t`. -/
@[expose] noncomputable def maxwellStrongResidualAt (M : MaxwellMesh)
    (Js : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (H E G F : DGField3 M) (t : ℝ) : ℝ :=
  maxwellStateLhsAt M H E G F t - maxwellStateRhsAt M Js H E G F t
theorem maxwellStrongResidualAt_def (M : MaxwellMesh)
    (Js : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (H E G F : DGField3 M) (t : ℝ) :
    maxwellStrongResidualAt M Js H E G F t =
      maxwellStateLhsAt M H E G F t - maxwellStateRhsAt M Js H E G F t := rfl
/-- Space-time Maxwell DG Lagrangian `L(H, E, J_s, G, F)` (Section 3.3). -/
@[expose] noncomputable def maxwellLagrangian (M : MaxwellMesh)
    (jOmega r : EuclideanSpace ℝ (Fin 3) → ℝ) (T : ℝ)
    (Js : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) (H E G F : DGField3 M) : ℝ :=
  maxwellCost M jOmega r T Js E + ∫ t in (0 : ℝ)..T, maxwellStrongResidualAt M Js H E G F t
theorem maxwellLagrangian_def (M : MaxwellMesh)
    (jOmega r : EuclideanSpace ℝ (Fin 3) → ℝ) (T : ℝ)
    (Js : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) (H E G F : DGField3 M) :
    maxwellLagrangian M jOmega r T Js H E G F =
      maxwellCost M jOmega r T Js E +
        ∫ t in (0 : ℝ)..T, maxwellStrongResidualAt M Js H E G F t := rfl
/-- Elementwise weak-form Maxwell adjoint volume terms tested against `(H̃, Ẽ)` at time `t`. -/
@[expose]
noncomputable def maxwellAdjLhsAt (M : MaxwellMesh) (G F Htilde Etilde : DGField3 M) (t : ℝ) : ℝ :=
  ∑ e : Fin M.numElems, (M.elemQuad e).eval fun x ↦
    ⟪M.mu e x • timeDeriv3 (G e) x t, Htilde e x t⟫_ℝ +
      ⟪F e x t, classicalCurl3 (fun y ↦ Htilde e y t) x⟫_ℝ +
      ⟪M.eps e x • timeDeriv3 (F e) x t, Etilde e x t⟫_ℝ -
      ⟪G e x t, classicalCurl3 (fun y ↦ Etilde e y t) x⟫_ℝ
/-- Interior-face weak-form Maxwell adjoint downwind flux pairing at time `t`. -/
@[expose]
noncomputable def maxwellAdjIntRhsAt (M : MaxwellMesh) (G F Htilde Etilde : DGField3 M) (t : ℝ) :
    ℝ :=
  ∑ f : Fin M.numIntFaces, (M.intQuad f).eval fun x ↦
    let L := M.intLeft f; let R := M.intRight f; let n := M.intNormal f x
    let FL := maxwellAdjFluxF n (elemY M L x) (elemY M R x) (G L x t) (G R x t) (F L x t) (F R x t)
    let FR := maxwellAdjFluxF (-n) (elemY M R x) (elemY M L x)
      (G R x t) (G L x t) (F R x t) (F L x t)
    let GLeft := maxwellAdjFluxG n (elemZ M L x) (elemZ M R x)
      (G L x t) (G R x t) (F L x t) (F R x t)
    let GRight := maxwellAdjFluxG (-n) (elemZ M R x) (elemZ M L x)
      (G R x t) (G L x t) (F R x t) (F L x t)
    (-⟪cross3 n FL, Htilde L x t⟫_ℝ + ⟪cross3 n GLeft, Etilde L x t⟫_ℝ) +
      (-⟪cross3 (-n) FR, Htilde R x t⟫_ℝ + ⟪cross3 (-n) GRight, Etilde R x t⟫_ℝ)
/-- Boundary-face weak-form Maxwell adjoint downwind flux pairing at time `t`. -/
@[expose]
noncomputable def maxwellAdjBdyRhsAt (M : MaxwellMesh) (G F Htilde Etilde : DGField3 M) (t : ℝ) :
    ℝ :=
  ∑ b : Fin M.numBdyFaces, (M.bdyQuad b).eval fun x ↦
    let e := M.bdyElem b; let n := M.bdyNormal b x
    let Fstar := maxwellAdjFluxF n (elemY M e x) (elemY M e x) (G e x t)
      (maxwellAdjBoundaryGPlus (G e x t)) (F e x t) (maxwellAdjBoundaryFPlus (F e x t))
    let Gstar := maxwellAdjFluxG n (elemZ M e x) (elemZ M e x) (G e x t)
      (maxwellAdjBoundaryGPlus (G e x t)) (F e x t) (maxwellAdjBoundaryFPlus (F e x t))
    (-⟪cross3 n Fstar, Htilde e x t⟫_ℝ + ⟪cross3 n Gstar, Etilde e x t⟫_ℝ)
/-- Combined weak-form Maxwell adjoint RHS (face fluxes plus volume objective source). -/
@[expose] noncomputable def maxwellAdjRhsAt (M : MaxwellMesh)
    (jOmega : EuclideanSpace ℝ (Fin 3) → ℝ) (E G F Htilde Etilde : DGField3 M) (t : ℝ) : ℝ :=
  maxwellAdjIntRhsAt M G F Htilde Etilde t + maxwellAdjBdyRhsAt M G F Htilde Etilde t +
    ∑ e : Fin M.numElems, (M.elemQuad e).eval fun x ↦ ⟪gradient jOmega (E e x t), Etilde e x t⟫_ℝ
/-- Weak-form Maxwell adjoint residual `LHS - RHS` at time `t` (Eq. (40)). -/
@[expose] noncomputable def maxwellAdjResidualAt (M : MaxwellMesh)
    (jOmega : EuclideanSpace ℝ (Fin 3) → ℝ) (E G F Htilde Etilde : DGField3 M) (t : ℝ) : ℝ :=
  maxwellAdjLhsAt M G F Htilde Etilde t - maxwellAdjRhsAt M jOmega E G F Htilde Etilde t
/-- Terminal-time inner product `∑_e ∫_{Ω_e} (μ ⟨G(T), H̃(T)⟩ + ε ⟨F(T), Ẽ(T)⟩) dx`. -/
@[expose] noncomputable def maxwellAdjFinalTerm (M : MaxwellMesh) (G F Htilde Etilde : DGField3 M)
    (T : ℝ) : ℝ :=
  ∑ e : Fin M.numElems, (M.elemQuad e).eval fun x ↦
    M.mu e x * ⟪G e x T, Htilde e x T⟫_ℝ + M.eps e x * ⟪F e x T, Etilde e x T⟫_ℝ
theorem maxwellAdjFinalTerm_def (M : MaxwellMesh) (G F Htilde Etilde : DGField3 M)
    (T : ℝ) :
    maxwellAdjFinalTerm M G F Htilde Etilde T =
      ∑ e : Fin M.numElems, (M.elemQuad e).eval fun x ↦
        M.mu e x * ⟪G e x T, Htilde e x T⟫_ℝ + M.eps e x * ⟪F e x T, Etilde e x T⟫_ℝ := rfl
/-- Spatial integrand of the directional reduced gradient w.r.t. boundary control `J_s`
(printed Eq. (44b)). -/
@[expose]
noncomputable def maxwellGradIntegrandAt (M : MaxwellMesh) (r : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Js : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) (G F : DGField3 M)
    (Jtilde : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  (∑ b : Fin M.numBdyFaces, (M.bdyQuad b).eval fun x ↦ ⟪gradient r (Js x t), Jtilde x t⟫_ℝ) +
    ∑ b : Fin M.numBdyFaces, (M.bdyQuad b).eval fun x ↦
      ⟪maxwellBoundaryGrad (M.bdyNormal b x) (elemY M (M.bdyElem b) x)
        (G (M.bdyElem b) x t) (F (M.bdyElem b) x t), Jtilde x t⟫_ℝ

/-- Boundary-face strong-form Maxwell DG flux using the repaired magnetic ghost state
`H⁺ = -H⁻ + 2 (n⁻ × J_s)` enforcing `n⁻ × H⁻ = -J_s` on `Γ`. -/
@[expose] noncomputable def maxwellStateBdyRhsAtRepaired (M : MaxwellMesh)
    (Js : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (H E G F : DGField3 M) (t : ℝ) : ℝ :=
  ∑ b : Fin M.numBdyFaces, (M.bdyQuad b).eval fun x ↦
    let e := M.bdyElem b
    maxwellFaceStrongTerm (M.bdyNormal b x) (elemY M e x) (elemY M e x) (elemZ M e x)
      (elemZ M e x) (H e x t) (maxwellBoundaryHPlusRepaired (M.bdyNormal b x) (H e x t) (Js x t))
      (E e x t) (maxwellBoundaryEPlus (E e x t)) (G e x t) (F e x t)

theorem maxwellStateBdyRhsAtRepaired_def (M : MaxwellMesh)
    (Js : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (H E G F : DGField3 M) (t : ℝ) :
    maxwellStateBdyRhsAtRepaired M Js H E G F t =
      ∑ b : Fin M.numBdyFaces, (M.bdyQuad b).eval fun x ↦
        let e := M.bdyElem b
        maxwellFaceStrongTerm (M.bdyNormal b x) (elemY M e x) (elemY M e x) (elemZ M e x)
          (elemZ M e x) (H e x t)
          (maxwellBoundaryHPlusRepaired (M.bdyNormal b x) (H e x t) (Js x t))
          (E e x t) (maxwellBoundaryEPlus (E e x t)) (G e x t) (F e x t) := rfl

/-- Strong-form Maxwell DG residual using `maxwellStateBdyRhsAtRepaired`. -/
@[expose] noncomputable def maxwellStrongResidualAtRepaired (M : MaxwellMesh)
    (Js : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (H E G F : DGField3 M) (t : ℝ) : ℝ :=
  maxwellStateLhsAt M H E G F t -
    (maxwellStateIntRhsAt M H E G F t + maxwellStateBdyRhsAtRepaired M Js H E G F t)

theorem maxwellStrongResidualAtRepaired_def (M : MaxwellMesh)
    (Js : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (H E G F : DGField3 M) (t : ℝ) :
    maxwellStrongResidualAtRepaired M Js H E G F t =
      maxwellStateLhsAt M H E G F t -
        (maxwellStateIntRhsAt M H E G F t + maxwellStateBdyRhsAtRepaired M Js H E G F t) := rfl

/-- Space-time Maxwell DG Lagrangian using the repaired boundary ghost state
`H⁺ = -H⁻ + 2 (n⁻ × J_s)`. -/
@[expose] noncomputable def maxwellLagrangianRepaired (M : MaxwellMesh)
    (jOmega r : EuclideanSpace ℝ (Fin 3) → ℝ) (T : ℝ)
    (Js : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) (H E G F : DGField3 M) : ℝ :=
  maxwellCost M jOmega r T Js E +
    ∫ t in (0 : ℝ)..T, maxwellStrongResidualAtRepaired M Js H E G F t

/-- Companion repaired boundary gradient integrand using `maxwellBoundaryGradRepaired`:
`g_repaired = -n⁻ × (n⁻ × F⁻) + (1 / Y) (n⁻ × G⁻)`. -/
@[expose]
noncomputable def maxwellGradIntegrandAtRepaired (M : MaxwellMesh)
    (r : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Js : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) (G F : DGField3 M)
    (Jtilde : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  (∑ b : Fin M.numBdyFaces, (M.bdyQuad b).eval fun x ↦ ⟪gradient r (Js x t), Jtilde x t⟫_ℝ) +
    ∑ b : Fin M.numBdyFaces, (M.bdyQuad b).eval fun x ↦
      ⟪maxwellBoundaryGradRepaired (M.bdyNormal b x) (elemY M (M.bdyElem b) x)
        (G (M.bdyElem b) x t) (F (M.bdyElem b) x t), Jtilde x t⟫_ℝ

private lemma quad_sum_lin {ι : Type*} [Fintype ι] (Q : ι → SpatialQuad)
    (f g : ι → EuclideanSpace ℝ (Fin 3) → ℝ) (a b : ℝ) :
    (∑ i : ι, (Q i).eval fun x ↦ a * f i x + b * g i x) =
      a * (∑ i : ι, (Q i).eval (f i)) + b * ∑ i : ι, (Q i).eval (g i) := by
  simp only [SpatialQuad.eval_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
private lemma sum_mul_factor {n : ℕ} (w : Fin n → ℝ) (s : ℝ) (f : Fin n → ℝ) :
    (∑ k : Fin n, w k * (s * f k)) = s * ∑ k : Fin n, w k * f k := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
private lemma continuousOn_sum_pt {ι : Type*} {s : Set ℝ} (S : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ S, ContinuousOn (f i) s) : ContinuousOn (fun t ↦ ∑ i ∈ S, f i t) s := by
  classical induction S using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a S)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma continuousOn_smul_pt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) {f : ℝ → E} {s : Set ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (fun t ↦ c • f t) s := hf.const_smul c
private lemma continuousOn_mul_pt (c : ℝ) {f : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (fun t ↦ c * f t) s := continuousOn_const.mul hf

private lemma maxwellStrongResidualAt_adj_comb (M : MaxwellMesh)
    (Js : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (H E G₁ F₁ G₂ F₂ : DGField3 M) (a b : ℝ → ℝ) (t : ℝ) :
    maxwellStrongResidualAt M Js H E (fun e x τ ↦ a τ • G₁ e x τ + b τ • G₂ e x τ)
        (fun e x τ ↦ a τ • F₁ e x τ + b τ • F₂ e x τ) t =
      a t * maxwellStrongResidualAt M Js H E G₁ F₁ t +
        b t * maxwellStrongResidualAt M Js H E G₂ F₂ t := by
  have hlhs : maxwellStateLhsAt M H E (fun e x τ ↦ a τ • G₁ e x τ + b τ • G₂ e x τ)
      (fun e x τ ↦ a τ • F₁ e x τ + b τ • F₂ e x τ) t =
      a t * maxwellStateLhsAt M H E G₁ F₁ t + b t * maxwellStateLhsAt M H E G₂ F₂ t := by
    simp only [maxwellStateLhsAt, inner_add_right, inner_smul_right,
      show ∀ p q r u : ℝ, (a t * p + b t * q) + (a t * r + b t * u) =
        a t * (p + r) + b t * (q + u) by intros; ring]
    exact quad_sum_lin M.elemQuad _ _ (a t) (b t)
  have hint : maxwellStateIntRhsAt M H E (fun e x τ ↦ a τ • G₁ e x τ + b τ • G₂ e x τ)
      (fun e x τ ↦ a τ • F₁ e x τ + b τ • F₂ e x τ) t =
      a t * maxwellStateIntRhsAt M H E G₁ F₁ t + b t * maxwellStateIntRhsAt M H E G₂ F₂ t := by
    simp only [maxwellStateIntRhsAt, maxwellFaceStrongTerm_def, inner_add_right, inner_smul_right,
      show ∀ p q r u w x y z : ℝ, (-(a t * p + b t * q) + (a t * r + b t * u)) +
        (-(a t * w + b t * x) + (a t * y + b t * z)) =
        a t * ((-p + r) + (-w + y)) + b t * ((-q + u) + (-x + z)) by intros; ring]
    exact quad_sum_lin M.intQuad _ _ (a t) (b t)
  have hbdy : maxwellStateBdyRhsAt M Js H E (fun e x τ ↦ a τ • G₁ e x τ + b τ • G₂ e x τ)
      (fun e x τ ↦ a τ • F₁ e x τ + b τ • F₂ e x τ) t =
      a t * maxwellStateBdyRhsAt M Js H E G₁ F₁ t +
        b t * maxwellStateBdyRhsAt M Js H E G₂ F₂ t := by
    simp only [maxwellStateBdyRhsAt, maxwellFaceStrongTerm_def, inner_add_right, inner_smul_right,
      show ∀ p q r u : ℝ, -(a t * p + b t * q) + (a t * r + b t * u) =
        a t * (-p + r) + b t * (-q + u) by intros; ring]
    exact quad_sum_lin M.bdyQuad _ _ (a t) (b t)
  simp only [maxwellStrongResidualAt, maxwellStateRhsAt, hlhs, hint, hbdy]; ring

private lemma eq_zero_on_Icc_of_intervalIntegral_eq_zero {r : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hr_cont : ContinuousOn r (Icc 0 T)) (hr_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ r t)
    (hint : (∫ t in (0 : ℝ)..T, r t) = 0) : ∀ t ∈ Icc (0 : ℝ) T, r t = 0 := by
  have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hT.le
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ hr_nonneg t (Ioc_subset_Icc_self ht))
    (hr_cont.intervalIntegrable_of_Icc hT.le)).mp hint
  intro t₀ ht₀; by_contra hne
  have hpos : 0 < r t₀ := lt_of_le_of_ne (hr_nonneg t₀ ht₀) (Ne.symm hne)
  obtain ⟨δ, _, hclose⟩ := Metric.continuousOn_iff.mp hr_cont t₀ ht₀ (r t₀ / 2) (half_pos hpos)
  let a := max (0 : ℝ) (t₀ - δ / 2); let b := min T (t₀ + δ / 2)
  have hab : a < b := by
    simp only [a, b, max_lt_iff, lt_min_iff]
    refine ⟨⟨hT, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [ht₀.1, ht₀.2]
  have hsub_Ioc : Ioo a b ⊆ Ioc 0 T := fun t ht ↦
    ⟨lt_of_le_of_lt (le_max_left _ _) ht.1, (lt_of_lt_of_le ht.2 (min_le_left _ _)).le⟩
  have hsub_supp : Ioo a b ⊆ {t | r t ≠ 0} := fun t ht ↦ by
    have hdist : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;>
        linarith [lt_of_le_of_lt (le_max_right (0 : ℝ) (t₀ - δ / 2)) ht.1,
          lt_of_lt_of_le ht.2 (min_le_right T (t₀ + δ / 2))]
    have hc := hclose t (Ioc_subset_Icc_self (hsub_Ioc ht)) hdist
    rw [Real.dist_eq, abs_lt] at hc; exact ne_of_gt (by linarith [hc.1])
  have hzero_meas : volume (Ioo a b) = 0 := by
    have hle : volume (Ioo a b) ≤ volume.restrict (Ioc 0 T) {t | r t ≠ 0} :=
      calc volume (Ioo a b) = volume.restrict (Ioc 0 T) (Ioo a b) := by
            rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub_Ioc]
        _ ≤ volume.restrict (Ioc 0 T) {t | r t ≠ 0} := measure_mono hsub_supp
    exact le_antisymm (hle.trans (ae_iff.mp hae).le) bot_le
  exact (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab) :
    0 < volume (Ioo a b)).ne' hzero_meas

theorem maxwell_lagrangian_var_adj_deriv (M : MaxwellMesh)
    (jOmega r : EuclideanSpace ℝ (Fin 3) → ℝ) (T : ℝ)
    (Js : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (H E G F Gtilde Ftilde : DGField3 M)
    (hres : IntervalIntegrable (maxwellStrongResidualAt M Js H E G F) volume 0 T)
    (htilde : IntervalIntegrable (maxwellStrongResidualAt M Js H E Gtilde Ftilde) volume 0 T) :
    HasDerivAt (fun s : ℝ ↦ maxwellLagrangian M jOmega r T Js H E
        (fun e x t ↦ G e x t + s • Gtilde e x t) (fun e x t ↦ F e x t + s • Ftilde e x t))
      (∫ t in (0 : ℝ)..T, maxwellStrongResidualAt M Js H E Gtilde Ftilde t) 0 := by
  have heq : (fun s : ℝ ↦ maxwellLagrangian M jOmega r T Js H E
      (fun e x t ↦ G e x t + s • Gtilde e x t) (fun e x t ↦ F e x t + s • Ftilde e x t)) =
      fun s : ℝ ↦ maxwellLagrangian M jOmega r T Js H E G F +
        s * ∫ t in (0 : ℝ)..T, maxwellStrongResidualAt M Js H E Gtilde Ftilde t := by
    ext s; simp only [maxwellLagrangian, show ∀ e x τ, G e x τ + s • Gtilde e x τ =
        (1 : ℝ) • G e x τ + s • Gtilde e x τ by intros; simp,
      show ∀ e x τ, F e x τ + s • Ftilde e x τ = (1 : ℝ) • F e x τ + s • Ftilde e x τ by
        intros; simp, maxwellStrongResidualAt_adj_comb M Js H E G F Gtilde Ftilde (fun _ ↦ 1)
          (fun _ ↦ s), one_mul]
    rw [intervalIntegral.integral_add hres (htilde.const_mul s),
      intervalIntegral.integral_const_mul]; ring
  rw [heq]; simpa using ((hasDerivAt_id (0 : ℝ)).mul_const _).const_add
    (maxwellLagrangian M jOmega r T Js H E G F)

theorem maxwell_lagrangian_var_adj (M : MaxwellMesh)
    (jOmega r : EuclideanSpace ℝ (Fin 3) → ℝ) {T : ℝ} (hT : 0 < T)
    (Js : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (H E G F G₀ F₀ : DGField3 M)
    (hres_cont : ContinuousOn (maxwellStrongResidualAt M Js H E G F) (Icc 0 T))
    (hr0_cont : ContinuousOn (maxwellStrongResidualAt M Js H E G₀ F₀) (Icc 0 T))
    (hstat : ∀ Gtilde Ftilde : DGField3 M,
      ContinuousOn (maxwellStrongResidualAt M Js H E Gtilde Ftilde) (Icc 0 T) →
      HasDerivAt (fun s : ℝ ↦ maxwellLagrangian M jOmega r T Js H E
          (fun e x t ↦ G e x t + s • Gtilde e x t) (fun e x t ↦ F e x t + s • Ftilde e x t))
        0 0) :
    ∀ t ∈ Icc (0 : ℝ) T, maxwellStateLhsAt M H E G₀ F₀ t = maxwellStateRhsAt M Js H E G₀ F₀ t := by
  let r₀ := maxwellStrongResidualAt M Js H E G₀ F₀
  let φ : ℝ → ℝ := fun t ↦ r₀ (Set.projIcc 0 T hT.le t)
  have hφ_eq : ∀ t ∈ Icc (0 : ℝ) T, φ t = r₀ t := fun t ht ↦ by
    dsimp [φ]; rw [Set.projIcc_of_mem hT.le ht]
  have hφ_cont : Continuous φ := hr0_cont.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun t ↦ (Set.projIcc 0 T hT.le t).2
  let Gtilde : DGField3 M := fun e x t ↦ φ t • G₀ e x t
  let Ftilde : DGField3 M := fun e x t ↦ φ t • F₀ e x t
  have hscale : ∀ t, maxwellStrongResidualAt M Js H E Gtilde Ftilde t = φ t * r₀ t := fun t ↦ by
    simpa [Gtilde, Ftilde, r₀] using
      maxwellStrongResidualAt_adj_comb M Js H E G₀ F₀ 0 0 φ (fun _ ↦ 0) t
  have htilde_cont : ContinuousOn (maxwellStrongResidualAt M Js H E Gtilde Ftilde) (Icc 0 T) := by
    rw [funext hscale]; exact hφ_cont.continuousOn.mul hr0_cont
  have hd_int := maxwell_lagrangian_var_adj_deriv M jOmega r T Js H E G F Gtilde Ftilde
    (hres_cont.intervalIntegrable_of_Icc hT.le) (htilde_cont.intervalIntegrable_of_Icc hT.le)
  have hint_sq : (∫ t in (0 : ℝ)..T, r₀ t ^ 2) = 0 := by
    trans ∫ t in (0 : ℝ)..T, maxwellStrongResidualAt M Js H E Gtilde Ftilde t
    · refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [hscale, hφ_eq t (Set.uIcc_of_le hT.le ▸ ht), sq]
    · exact hd_int.unique (hstat Gtilde Ftilde htilde_cont)
  have hr_zero := eq_zero_on_Icc_of_intervalIntegral_eq_zero hT (hr0_cont.pow 2)
    (fun t _ ↦ sq_nonneg _) hint_sq
  intro t ht; exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hr_zero t ht))

private noncomputable def cross3CLM (n : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := cross3 n, map_add' := cross3_add_right n, map_smul' := fun c v ↦ by simp }
private lemma continuousOn_cross3 {n : EuclideanSpace ℝ (Fin 3)}
    {f : ℝ → EuclideanSpace ℝ (Fin 3)} {s : Set ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (fun t ↦ cross3 n (f t)) s := (cross3CLM n).continuous.comp_continuousOn hf

private lemma hasDerivAt_cost_node (f : EuclideanSpace ℝ (Fin 3) → ℝ) (hf : ContDiff ℝ 1 f)
    (T : ℝ) (u utilde : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (hu_cont : ContinuousOn (u x) (uIcc 0 T))
    (hut_cont : ContinuousOn (utilde x) (uIcc 0 T)) :
    HasDerivAt (fun s : ℝ ↦ ∫ t in (0 : ℝ)..T, f (u x t + s • utilde x t))
      (∫ t in (0 : ℝ)..T, ⟪gradient f (u x t), utilde x t⟫_ℝ) 0 := by
  let F : ℝ → ℝ → ℝ := fun s t ↦ f (u x t + s • utilde x t)
  have harg : ContinuousOn (fun p : ℝ × ℝ ↦ u x p.2 + p.1 • utilde x p.2)
      (Set.univ ×ˢ uIcc 0 T) :=
    (hu_cont.comp continuousOn_snd Set.mapsTo_snd_prod).add
      (continuousOn_fst.smul (hut_cont.comp continuousOn_snd Set.mapsTo_snd_prod))
  have hF₁ : ContinuousOn F.uncurry (Set.univ ×ˢ uIcc 0 T) := hf.continuous.comp_continuousOn harg
  have hF₂ : ∀ t ∈ uIcc 0 T, DifferentiableOn ℝ (fun s ↦ F s t) Set.univ := fun t _ ↦
    ((hf.differentiable one_ne_zero).comp
      (differentiable_const _ |>.add (differentiable_id.smul_const (utilde x t)))).differentiableOn
  have hfderiv_eq (s t : ℝ) : fderiv ℝ (fun y ↦ F y t) s =
      (fderiv ℝ f (u x t + s • utilde x t)).comp
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (utilde x t)) :=
    ((hf.differentiable one_ne_zero _).hasFDerivAt.comp s
      (((hasFDerivAt_id s).smul_const (utilde x t)).const_add (u x t))).fderiv
  have hF₃ : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (fun y ↦ F y p.2) p.1)
      (Set.univ ×ˢ uIcc 0 T) := by
    rw [show (fun p : ℝ × ℝ ↦ fderiv ℝ (fun y ↦ F y p.2) p.1) = fun p ↦
        (fderiv ℝ f (u x p.2 + p.1 • utilde x p.2)).comp
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (utilde x p.2)) from
        funext fun p ↦ hfderiv_eq p.1 p.2]
    exact (ContinuousLinearMap.compL ℝ ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).continuous₂.comp_continuousOn
      (((hf.continuous_fderiv one_ne_zero).comp_continuousOn harg).prodMk
        ((ContinuousLinearMap.smulRightL ℝ ℝ (EuclideanSpace ℝ (Fin 3))
          (ContinuousLinearMap.id ℝ ℝ)).continuous.comp_continuousOn
          (hut_cont.comp continuousOn_snd Set.mapsTo_snd_prod)))
  have hda := (intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (μ := volume) (x₀ := (0 : ℝ)) (a := 0) (b := T) Filter.univ_mem hF₁ hF₂ hF₃).hasDerivAt
  have hint_f : IntervalIntegrable (fun t ↦ fderiv ℝ (fun y ↦ F y t) 0) volume 0 T :=
    ContinuousOn.intervalIntegrable
      (hF₃.comp (continuous_const.prodMk continuous_id).continuousOn fun _ ht ↦ ⟨trivial, ht⟩)
  rw [ContinuousLinearMap.intervalIntegral_apply hint_f (1 : ℝ)] at hda
  refine hda.congr_deriv (intervalIntegral.integral_congr fun t _ ↦ ?_)
  rw [hfderiv_eq 0 t, zero_smul, add_zero, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul,
    ← toDual_gradient, InnerProductSpace.toDual_apply_apply]

/-- Admissible state variation `(H̃, Ẽ)` vanishing at `t = 0` with space-time regularity. -/
@[expose] def IsMaxwellStateVar (M : MaxwellMesh) (T : ℝ) (Htilde Etilde : DGField3 M) : Prop :=
  (∀ e k, Htilde e ((M.elemQuad e).points k) 0 = 0 ∧ Etilde e ((M.elemQuad e).points k) 0 = 0) ∧
  (∀ e k, ∀ t ∈ uIcc 0 T,
    HasDerivAt (Htilde e ((M.elemQuad e).points k))
      (timeDeriv3 (Htilde e) ((M.elemQuad e).points k) t) t ∧
    HasDerivAt (Etilde e ((M.elemQuad e).points k))
      (timeDeriv3 (Etilde e) ((M.elemQuad e).points k) t) t) ∧
  (∀ e k, ContinuousOn (timeDeriv3 (Htilde e) ((M.elemQuad e).points k)) (uIcc 0 T) ∧
    ContinuousOn (timeDeriv3 (Etilde e) ((M.elemQuad e).points k)) (uIcc 0 T)) ∧
  (∀ e k, ∀ t ∈ uIcc 0 T,
    DifferentiableAt ℝ (fun y ↦ Htilde e y t) ((M.elemQuad e).points k) ∧
    DifferentiableAt ℝ (fun y ↦ Etilde e y t) ((M.elemQuad e).points k)) ∧
  (∀ e k, ContinuousOn (fun t ↦ classicalCurl3 (fun y ↦ Htilde e y t) ((M.elemQuad e).points k))
      (uIcc 0 T) ∧
    ContinuousOn (fun t ↦ classicalCurl3 (fun y ↦ Etilde e y t) ((M.elemQuad e).points k))
      (uIcc 0 T)) ∧
  (∀ f k, ContinuousOn (Htilde (M.intLeft f) ((M.intQuad f).points k)) (uIcc 0 T) ∧
    ContinuousOn (Htilde (M.intRight f) ((M.intQuad f).points k)) (uIcc 0 T) ∧
    ContinuousOn (Etilde (M.intLeft f) ((M.intQuad f).points k)) (uIcc 0 T) ∧
    ContinuousOn (Etilde (M.intRight f) ((M.intQuad f).points k)) (uIcc 0 T)) ∧
  (∀ b k, ContinuousOn (Htilde (M.bdyElem b) ((M.bdyQuad b).points k)) (uIcc 0 T) ∧
    ContinuousOn (Etilde (M.bdyElem b) ((M.bdyQuad b).points k)) (uIcc 0 T))

/-- Space-time differentiability and continuity hypotheses on Maxwell state/adjoint fields. -/
@[expose] def IsMaxwellFieldReg (M : MaxwellMesh) (T : ℝ) (H E G F : DGField3 M) : Prop :=
  (∀ e k, ∀ t ∈ uIcc 0 T,
    HasDerivAt (H e ((M.elemQuad e).points k)) (timeDeriv3 (H e) ((M.elemQuad e).points k) t) t ∧
    HasDerivAt (E e ((M.elemQuad e).points k)) (timeDeriv3 (E e) ((M.elemQuad e).points k) t) t ∧
    HasDerivAt (G e ((M.elemQuad e).points k)) (timeDeriv3 (G e) ((M.elemQuad e).points k) t) t ∧
    HasDerivAt (F e ((M.elemQuad e).points k)) (timeDeriv3 (F e) ((M.elemQuad e).points k) t) t) ∧
  (∀ e k, ContinuousOn (timeDeriv3 (G e) ((M.elemQuad e).points k)) (uIcc 0 T) ∧
    ContinuousOn (timeDeriv3 (F e) ((M.elemQuad e).points k)) (uIcc 0 T)) ∧
  (∀ e k, ∀ t ∈ uIcc 0 T,
    DifferentiableAt ℝ (fun y ↦ H e y t) ((M.elemQuad e).points k) ∧
    DifferentiableAt ℝ (fun y ↦ E e y t) ((M.elemQuad e).points k)) ∧
  (∀ f k, ContinuousOn (G (M.intLeft f) ((M.intQuad f).points k)) (uIcc 0 T) ∧
    ContinuousOn (G (M.intRight f) ((M.intQuad f).points k)) (uIcc 0 T) ∧
    ContinuousOn (F (M.intLeft f) ((M.intQuad f).points k)) (uIcc 0 T) ∧
    ContinuousOn (F (M.intRight f) ((M.intQuad f).points k)) (uIcc 0 T)) ∧
  (∀ b k, ContinuousOn (G (M.bdyElem b) ((M.bdyQuad b).points k)) (uIcc 0 T) ∧
    ContinuousOn (F (M.bdyElem b) ((M.bdyQuad b).points k)) (uIcc 0 T))

private lemma intervalIntegrable_sum_pt {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i ∈ S, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ S, f i t) volume a b := by
  classical induction S using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | @insert i S hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i S)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_quad_sum {ι : Type*} [Fintype ι] (Q : ι → SpatialQuad) (T : ℝ)
    (g : ι → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (hg : ∀ i k, IntervalIntegrable (g i ((Q i).points k)) volume 0 T) :
    (∫ t in (0 : ℝ)..T, ∑ i : ι, (Q i).eval fun x ↦ g i x t) =
      ∑ i : ι, ∑ k : Fin (Q i).numNodes, (Q i).weights k *
        ∫ t in (0 : ℝ)..T, g i ((Q i).points k) t := by
  have hi (i : ι) : IntervalIntegrable (fun t ↦ ∑ k : Fin (Q i).numNodes,
      (Q i).weights k * g i ((Q i).points k) t) volume 0 T :=
    intervalIntegrable_sum_pt Finset.univ _ fun k _ ↦ (hg i k).const_mul ((Q i).weights k)
  simp only [SpatialQuad.eval_apply]
  rw [intervalIntegral.integral_finsetSum (s := Finset.univ)
    (f := fun i t ↦ ∑ k : Fin (Q i).numNodes, (Q i).weights k * g i ((Q i).points k) t)
    fun i _ ↦ hi i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum (s := Finset.univ)
    (f := fun k t ↦ (Q i).weights k * g i ((Q i).points k) t) fun k _ ↦ (hg i k).const_mul _]
  exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _

private lemma hasDerivAt_quad_cost_sum {ι : Type*} [Fintype ι] (Q : ι → SpatialQuad)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (hf : ContDiff ℝ 1 f) (T : ℝ)
    (u utilde : ι → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (hu : ∀ i k, ContinuousOn (u i ((Q i).points k)) (uIcc 0 T))
    (hut : ∀ i k, ContinuousOn (utilde i ((Q i).points k)) (uIcc 0 T)) :
    HasDerivAt (fun s : ℝ ↦ ∫ t in (0 : ℝ)..T, ∑ i : ι, (Q i).eval fun x ↦
        f (u i x t + s • utilde i x t))
      (∫ t in (0 : ℝ)..T, ∑ i : ι, (Q i).eval fun x ↦
        ⟪gradient f (u i x t), utilde i x t⟫_ℝ) 0 := by
  have hcg (i : ι) (k : Fin (Q i).numNodes) : ContinuousOn (fun t ↦
      ⟪gradient f (u i ((Q i).points k) t), utilde i ((Q i).points k) t⟫_ℝ) (uIcc 0 T) :=
    (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.comp
      (hf.continuous_fderiv one_ne_zero)).comp_continuousOn (hu i k)).inner (hut i k)
  have hi_s (s : ℝ) : (∫ t in (0 : ℝ)..T, ∑ i : ι, (Q i).eval fun x ↦
      f (u i x t + s • utilde i x t)) = ∑ i : ι, ∑ k : Fin (Q i).numNodes,
      (Q i).weights k * ∫ t in (0 : ℝ)..T, f (u i ((Q i).points k) t +
        s • utilde i ((Q i).points k) t) :=
    integral_quad_sum Q T (fun i x t ↦ f (u i x t + s • utilde i x t)) fun i k ↦
      (hf.continuous.comp_continuousOn ((hu i k).add (continuousOn_smul_pt s (hut i k)))
        |>.intervalIntegrable)
  rw [funext hi_s, integral_quad_sum Q T
      (fun i x t ↦ ⟪gradient f (u i x t), utilde i x t⟫_ℝ) fun i k ↦ (hcg i k).intervalIntegrable]
  exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun k _ ↦
    (hasDerivAt_cost_node f hf T (u i) (utilde i) ((Q i).points k) (hu i k) (hut i k)).const_mul _

private lemma continuousOn_strongFace (n : EuclideanSpace ℝ (Fin 3)) (Y₁ Y₂ Z₁ Z₂ : ℝ)
    {s : Set ℝ} {h₁ h₂ e₁ e₂ g f : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hh₁ : ContinuousOn h₁ s) (hh₂ : ContinuousOn h₂ s)
    (he₁ : ContinuousOn e₁ s) (he₂ : ContinuousOn e₂ s)
    (hg : ContinuousOn g s) (hf : ContinuousOn f s) :
    ContinuousOn (fun t ↦ maxwellFaceStrongTerm n Y₁ Y₂ Z₁ Z₂ (h₁ t) (h₂ t) (e₁ t) (e₂ t)
      (g t) (f t)) s := by
  simp only [maxwellFaceStrongTerm_def, maxwellFluxE_def, maxwellFluxH_def, jumpDiff_apply]
  have hcE : ContinuousOn (fun t ↦ -(1 / (2 * faceMean Y₁ Y₂)) •
      cross3 n (Y₂ • (e₁ t - e₂ t) + cross3 n (h₁ t - h₂ t))) s :=
    continuousOn_smul_pt _ (continuousOn_cross3 ((continuousOn_smul_pt Y₂ (he₁.sub he₂)).add
      (continuousOn_cross3 (hh₁.sub hh₂))))
  have hcH : ContinuousOn (fun t ↦ -(1 / (2 * faceMean Z₁ Z₂)) •
      cross3 n (Z₂ • (h₁ t - h₂ t) - cross3 n (e₁ t - e₂ t))) s :=
    continuousOn_smul_pt _ (continuousOn_cross3 ((continuousOn_smul_pt Z₂ (hh₁.sub hh₂)).sub
      (continuousOn_cross3 (he₁.sub he₂))))
  exact (hcE.inner hg).neg.add (hcH.inner hf)

private lemma continuousOn_state_face_rhs (M : MaxwellMesh) (T : ℝ)
    (H E G F Htilde Etilde : DGField3 M) (hreg : IsMaxwellFieldReg M T H E G F)
    (hvar : IsMaxwellStateVar M T Htilde Etilde) :
    ContinuousOn (fun t ↦ maxwellStateIntRhsAt M Htilde Etilde G F t +
      maxwellStateBdyRhsAt M 0 Htilde Etilde G F t) (uIcc 0 T) := by
  obtain ⟨_, _, _, hGint, hGbdy⟩ := hreg; obtain ⟨_, _, _, _, _, hHt_int, hHt_bdy⟩ := hvar
  refine ContinuousOn.add (continuousOn_sum_pt Finset.univ _ fun f _ ↦
    continuousOn_sum_pt Finset.univ _ fun k _ ↦ continuousOn_mul_pt _
      ((continuousOn_strongFace _ _ _ _ _ (hHt_int f k).1 (hHt_int f k).2.1
        (hHt_int f k).2.2.1 (hHt_int f k).2.2.2 (hGint f k).1 (hGint f k).2.2.1).add
        (continuousOn_strongFace _ _ _ _ _ (hHt_int f k).2.1 (hHt_int f k).1
          (hHt_int f k).2.2.2 (hHt_int f k).2.2.1 (hGint f k).2.1 (hGint f k).2.2.2)))
    (continuousOn_sum_pt Finset.univ _ fun b _ ↦
      continuousOn_sum_pt Finset.univ _ fun k _ ↦ continuousOn_mul_pt _
        (continuousOn_strongFace _ _ _ _ _ (hHt_bdy b k).1
          ((hHt_bdy b k).1.neg.add (continuousOn_smul_pt 2
            (continuousOn_const : ContinuousOn (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 3))) _)))
          (hHt_bdy b k).2 (hHt_bdy b k).2 (hGbdy b k).1 (hGbdy b k).2))

private lemma continuousOn_adj_face_rhs (M : MaxwellMesh) (T : ℝ) (G F : DGField3 M)
    (H₀ E₀ : Fin M.numElems → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hGint : ∀ f k, ContinuousOn (G (M.intLeft f) ((M.intQuad f).points k)) (uIcc 0 T) ∧
      ContinuousOn (G (M.intRight f) ((M.intQuad f).points k)) (uIcc 0 T) ∧
      ContinuousOn (F (M.intLeft f) ((M.intQuad f).points k)) (uIcc 0 T) ∧
      ContinuousOn (F (M.intRight f) ((M.intQuad f).points k)) (uIcc 0 T))
    (hGbdy : ∀ b k, ContinuousOn (G (M.bdyElem b) ((M.bdyQuad b).points k)) (uIcc 0 T) ∧
      ContinuousOn (F (M.bdyElem b) ((M.bdyQuad b).points k)) (uIcc 0 T)) :
    ContinuousOn (fun t ↦ maxwellAdjIntRhsAt M G F (fun e x _ ↦ H₀ e x) (fun e x _ ↦ E₀ e x) t +
      maxwellAdjBdyRhsAt M G F (fun e x _ ↦ H₀ e x) (fun e x _ ↦ E₀ e x) t) (uIcc 0 T) := by
  have hcF (n : EuclideanSpace ℝ (Fin 3)) (Y₁ Y₂ : ℝ) {g₁ g₂ f₁ f₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
      (hg₁ : ContinuousOn g₁ (uIcc 0 T)) (hg₂ : ContinuousOn g₂ (uIcc 0 T))
      (hf₁ : ContinuousOn f₁ (uIcc 0 T)) (hf₂ : ContinuousOn f₂ (uIcc 0 T)) :
      ContinuousOn (fun t ↦ cross3 n (maxwellAdjFluxF n Y₁ Y₂ (g₁ t) (g₂ t) (f₁ t) (f₂ t)))
        (uIcc 0 T) := by
    simp only [maxwellAdjFluxF_def, faceMean_apply, jumpDiff_apply]
    exact continuousOn_cross3 ((continuousOn_smul_pt (1 / faceMean Y₁ Y₂)
      (continuousOn_smul_pt (1 / 2 : ℝ) ((continuousOn_smul_pt Y₁ hf₁).add
        (continuousOn_smul_pt Y₂ hf₂)))).add
      (continuousOn_smul_pt _ (continuousOn_cross3 (hg₁.sub hg₂))))
  have hcG (n : EuclideanSpace ℝ (Fin 3)) (Z₁ Z₂ : ℝ) {g₁ g₂ f₁ f₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
      (hg₁ : ContinuousOn g₁ (uIcc 0 T)) (hg₂ : ContinuousOn g₂ (uIcc 0 T))
      (hf₁ : ContinuousOn f₁ (uIcc 0 T)) (hf₂ : ContinuousOn f₂ (uIcc 0 T)) :
      ContinuousOn (fun t ↦ cross3 n (maxwellAdjFluxG n Z₁ Z₂ (g₁ t) (g₂ t) (f₁ t) (f₂ t)))
        (uIcc 0 T) := by
    simp only [maxwellAdjFluxG_def, faceMean_apply, jumpDiff_apply]
    exact continuousOn_cross3 ((continuousOn_smul_pt (1 / faceMean Z₁ Z₂)
      (continuousOn_smul_pt (1 / 2 : ℝ) ((continuousOn_smul_pt Z₁ hg₁).add
        (continuousOn_smul_pt Z₂ hg₂)))).sub
      (continuousOn_smul_pt _ (continuousOn_cross3 (hf₁.sub hf₂))))
  refine ContinuousOn.add (continuousOn_sum_pt Finset.univ _ fun f _ ↦
    continuousOn_sum_pt Finset.univ _ fun k _ ↦ continuousOn_mul_pt _
      ((((hcF _ _ _ (hGint f k).1 (hGint f k).2.1 (hGint f k).2.2.1
        (hGint f k).2.2.2).inner continuousOn_const).neg.add
        ((hcG _ _ _ (hGint f k).1 (hGint f k).2.1 (hGint f k).2.2.1
          (hGint f k).2.2.2).inner continuousOn_const)).add
        (((hcF _ _ _ (hGint f k).2.1 (hGint f k).1 (hGint f k).2.2.2
          (hGint f k).2.2.1).inner continuousOn_const).neg.add
          ((hcG _ _ _ (hGint f k).2.1 (hGint f k).1 (hGint f k).2.2.2
            (hGint f k).2.2.1).inner continuousOn_const))))
    (continuousOn_sum_pt Finset.univ _ fun b _ ↦
      continuousOn_sum_pt Finset.univ _ fun k _ ↦ continuousOn_mul_pt _
        (((hcF _ _ _ (hGbdy b k).1 (hGbdy b k).1.neg (hGbdy b k).2
          (hGbdy b k).2).inner continuousOn_const).neg.add
          ((hcG _ _ _ (hGbdy b k).1 (hGbdy b k).1.neg (hGbdy b k).2
            (hGbdy b k).2).inner continuousOn_const)))

private lemma intervalIntegral_mu_timeDeriv_ibp (T c : ℝ) (u g : ℝ → EuclideanSpace ℝ (Fin 3))
    (hu : ∀ t ∈ uIcc 0 T, HasDerivAt u (deriv u t) t)
    (hg : ∀ t ∈ uIcc 0 T, HasDerivAt g (deriv g t) t)
    (huc : ContinuousOn (deriv u) (uIcc 0 T)) (hgc : ContinuousOn (deriv g) (uIcc 0 T))
    (hu0 : u 0 = 0) :
    (∫ t in (0 : ℝ)..T, c * ⟪deriv u t, g t⟫_ℝ) =
      c * ⟪g T, u T⟫_ℝ - ∫ t in (0 : ℝ)..T, ⟪c • deriv g t, u t⟫_ℝ := by
  have hu0' : ContinuousOn u (uIcc 0 T) := fun t ht ↦ (hu t ht).continuousAt.continuousWithinAt
  have hg0' : ContinuousOn g (uIcc 0 T) := fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt
  have hi1 : IntervalIntegrable (fun t ↦ ⟪deriv u t, g t⟫_ℝ) volume 0 T :=
    (huc.inner hg0').intervalIntegrable
  have hi2 : IntervalIntegrable (fun t ↦ ⟪u t, deriv g t⟫_ℝ) volume 0 T :=
    (hu0'.inner hgc).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ (hu t ht).inner ℝ (hg t ht)) (hi2.add hi1)
  rw [intervalIntegral.integral_add hi2 hi1, hu0, inner_zero_left, sub_zero] at hftc
  have h1 : (∫ t in (0 : ℝ)..T, c * ⟪deriv u t, g t⟫_ℝ) =
      c * ∫ t in (0 : ℝ)..T, ⟪deriv u t, g t⟫_ℝ :=
    intervalIntegral.integral_const_mul c (fun t ↦ ⟪deriv u t, g t⟫_ℝ)
  have h2 : (∫ t in (0 : ℝ)..T, ⟪c • deriv g t, u t⟫_ℝ) =
      c * ∫ t in (0 : ℝ)..T, ⟪u t, deriv g t⟫_ℝ := by
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [inner_smul_left, starRingEnd_apply, star_trivial, real_inner_comm]
  rw [h1, h2, real_inner_comm (u T) (g T), ← hftc]; ring

private lemma maxwellFaceStrongTerm_state_linear (n : EuclideanSpace ℝ (Fin 3))
    (YMinus YPlus ZMinus ZPlus : ℝ)
    (HMinus HPlus HtMinus HtPlus EMinus EPlus EtMinus EtPlus GMinus FMinus :
      EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    maxwellFaceStrongTerm n YMinus YPlus ZMinus ZPlus (HMinus + s • HtMinus) (HPlus + s • HtPlus)
        (EMinus + s • EtMinus) (EPlus + s • EtPlus) GMinus FMinus =
      maxwellFaceStrongTerm n YMinus YPlus ZMinus ZPlus HMinus HPlus EMinus EPlus GMinus FMinus +
        s * maxwellFaceStrongTerm n YMinus YPlus ZMinus ZPlus
          HtMinus HtPlus EtMinus EtPlus GMinus FMinus := by
  simp only [maxwellFaceStrongTerm_def, maxwellFluxE_def, maxwellFluxH_def, jumpDiff_apply,
    show (EMinus + s • EtMinus) - (EPlus + s • EtPlus) = (EMinus - EPlus) + s • (EtMinus - EtPlus)
      by module,
    show (HMinus + s • HtMinus) - (HPlus + s • HtPlus) = (HMinus - HPlus) + s • (HtMinus - HtPlus)
      by module,
    smul_add, smul_comm YPlus s, smul_comm ZPlus s, cross3_add_right, cross3_sub_right,
    cross3_smul_right, add_sub_add_comm, inner_add_left, inner_sub_left, inner_smul_left,
    starRingEnd_apply, star_trivial]; ring

private lemma state_lhs_pt_linear (μ ε s : ℝ) (h ht e_v et cH cHt cE cEt g f :
    EuclideanSpace ℝ (Fin 3)) :
    ⟪μ • (h + s • ht) + (cE + s • cEt), g⟫_ℝ + ⟪ε • (e_v + s • et) - (cH + s • cHt), f⟫_ℝ =
      (⟪μ • h + cE, g⟫_ℝ + ⟪ε • e_v - cH, f⟫_ℝ) +
        s * (⟪μ • ht + cEt, g⟫_ℝ + ⟪ε • et - cHt, f⟫_ℝ) := by
  rw [smul_add, smul_add, smul_comm μ s ht, smul_comm ε s et,
    show μ • h + s • μ • ht + (cE + s • cEt) = (μ • h + cE) + s • (μ • ht + cEt) by module,
    show ε • e_v + s • ε • et - (cH + s • cHt) = (ε • e_v - cH) + s • (ε • et - cHt) by module]
  simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial]; ring

private lemma state_bdy_pt_linear (n : EuclideanSpace ℝ (Fin 3)) (Y Z s : ℝ)
    (h ht e_v et js g f : EuclideanSpace ℝ (Fin 3)) :
    maxwellFaceStrongTerm n Y Y Z Z (h + s • ht) (-(h + s • ht) + (2 : ℝ) • js)
        (e_v + s • et) (e_v + s • et) g f =
      maxwellFaceStrongTerm n Y Y Z Z h (-h + (2 : ℝ) • js) e_v e_v g f +
        s * maxwellFaceStrongTerm n Y Y Z Z ht (-ht + (2 : ℝ) • 0) et et g f := by
  rw [show -(h + s • ht) + (2 : ℝ) • js = (-h + (2 : ℝ) • js) + s • (-ht + (2 : ℝ) • 0) by
      simp only [smul_zero, add_zero]; module, maxwellFaceStrongTerm_state_linear]

private lemma maxwellStrongResidualAt_state_linear (M : MaxwellMesh)
    (Js : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (H E Htilde Etilde G F : DGField3 M) {s t : ℝ}
    (hH_d : ∀ e k, HasDerivAt (H e ((M.elemQuad e).points k))
      (timeDeriv3 (H e) ((M.elemQuad e).points k) t) t)
    (hE_d : ∀ e k, HasDerivAt (E e ((M.elemQuad e).points k))
      (timeDeriv3 (E e) ((M.elemQuad e).points k) t) t)
    (hHt_d : ∀ e k, HasDerivAt (Htilde e ((M.elemQuad e).points k))
      (timeDeriv3 (Htilde e) ((M.elemQuad e).points k) t) t)
    (hEt_d : ∀ e k, HasDerivAt (Etilde e ((M.elemQuad e).points k))
      (timeDeriv3 (Etilde e) ((M.elemQuad e).points k) t) t)
    (hH_x : ∀ e k, DifferentiableAt ℝ (fun y ↦ H e y t) ((M.elemQuad e).points k))
    (hE_x : ∀ e k, DifferentiableAt ℝ (fun y ↦ E e y t) ((M.elemQuad e).points k))
    (hHt_x : ∀ e k, DifferentiableAt ℝ (fun y ↦ Htilde e y t) ((M.elemQuad e).points k))
    (hEt_x : ∀ e k, DifferentiableAt ℝ (fun y ↦ Etilde e y t) ((M.elemQuad e).points k)) :
    maxwellStrongResidualAt M Js (fun e x τ ↦ H e x τ + s • Htilde e x τ)
        (fun e x τ ↦ E e x τ + s • Etilde e x τ) G F t =
      maxwellStrongResidualAt M Js H E G F t + s * (maxwellStateLhsAt M Htilde Etilde G F t -
        (maxwellStateIntRhsAt M Htilde Etilde G F t +
          maxwellStateBdyRhsAt M 0 Htilde Etilde G F t)) := by
  have hlhs : maxwellStateLhsAt M (fun e x τ ↦ H e x τ + s • Htilde e x τ)
      (fun e x τ ↦ E e x τ + s • Etilde e x τ) G F t =
      maxwellStateLhsAt M H E G F t + s * maxwellStateLhsAt M Htilde Etilde G F t := by
    simp only [maxwellStateLhsAt, SpatialQuad.eval_apply]
    have hpt (e : Fin M.numElems) (k : Fin (M.elemQuad e).numNodes) :
        ⟪M.mu e ((M.elemQuad e).points k) • timeDeriv3 (fun y τ ↦ H e y τ + s • Htilde e y τ)
            ((M.elemQuad e).points k) t +
          classicalCurl3 (fun y ↦ E e y t + s • Etilde e y t) ((M.elemQuad e).points k),
            G e ((M.elemQuad e).points k) t⟫_ℝ +
          ⟪M.eps e ((M.elemQuad e).points k) • timeDeriv3 (fun y τ ↦ E e y τ + s • Etilde e y τ)
              ((M.elemQuad e).points k) t -
            classicalCurl3 (fun y ↦ H e y t + s • Htilde e y t) ((M.elemQuad e).points k),
              F e ((M.elemQuad e).points k) t⟫_ℝ =
        (⟪M.mu e ((M.elemQuad e).points k) • timeDeriv3 (H e) ((M.elemQuad e).points k) t +
            classicalCurl3 (fun y ↦ E e y t) ((M.elemQuad e).points k),
              G e ((M.elemQuad e).points k) t⟫_ℝ +
          ⟪M.eps e ((M.elemQuad e).points k) • timeDeriv3 (E e) ((M.elemQuad e).points k) t -
            classicalCurl3 (fun y ↦ H e y t) ((M.elemQuad e).points k),
              F e ((M.elemQuad e).points k) t⟫_ℝ) +
        s * (⟪M.mu e ((M.elemQuad e).points k) • timeDeriv3 (Htilde e)
              ((M.elemQuad e).points k) t +
            classicalCurl3 (fun y ↦ Etilde e y t) ((M.elemQuad e).points k),
              G e ((M.elemQuad e).points k) t⟫_ℝ +
          ⟪M.eps e ((M.elemQuad e).points k) • timeDeriv3 (Etilde e)
              ((M.elemQuad e).points k) t -
            classicalCurl3 (fun y ↦ Htilde e y t) ((M.elemQuad e).points k),
              F e ((M.elemQuad e).points k) t⟫_ℝ) := by
      have htdH : timeDeriv3 (fun y τ ↦ H e y τ + s • Htilde e y τ) ((M.elemQuad e).points k) t =
          timeDeriv3 (H e) ((M.elemQuad e).points k) t +
            s • timeDeriv3 (Htilde e) ((M.elemQuad e).points k) t := by
        have hd : HasDerivAt (fun τ ↦ H e ((M.elemQuad e).points k) τ +
            s • Htilde e ((M.elemQuad e).points k) τ)
            (timeDeriv3 (H e) ((M.elemQuad e).points k) t +
              s • timeDeriv3 (Htilde e) ((M.elemQuad e).points k) t) t :=
          (hH_d e k).add ((hHt_d e k).const_smul s)
        exact hd.deriv
      have htdE : timeDeriv3 (fun y τ ↦ E e y τ + s • Etilde e y τ) ((M.elemQuad e).points k) t =
          timeDeriv3 (E e) ((M.elemQuad e).points k) t +
            s • timeDeriv3 (Etilde e) ((M.elemQuad e).points k) t := by
        have hd : HasDerivAt (fun τ ↦ E e ((M.elemQuad e).points k) τ +
            s • Etilde e ((M.elemQuad e).points k) τ)
            (timeDeriv3 (E e) ((M.elemQuad e).points k) t +
              s • timeDeriv3 (Etilde e) ((M.elemQuad e).points k) t) t :=
          (hE_d e k).add ((hEt_d e k).const_smul s)
        exact hd.deriv
      have hcurlE : classicalCurl3 (fun y ↦ E e y t + s • Etilde e y t)
          ((M.elemQuad e).points k) =
          classicalCurl3 (fun y ↦ E e y t) ((M.elemQuad e).points k) +
            s • classicalCurl3 (fun y ↦ Etilde e y t) ((M.elemQuad e).points k) := by
        have h1 := classicalCurl3_add (F := fun y ↦ E e y t) (G := fun y ↦ s • Etilde e y t)
          (hE_x e k) ((hEt_x e k).const_smul s)
        exact h1.trans (congrArg (classicalCurl3 (fun y ↦ E e y t) ((M.elemQuad e).points k) + ·)
          (classicalCurl3_smul s (fun y ↦ Etilde e y t) ((M.elemQuad e).points k)))
      have hcurlH : classicalCurl3 (fun y ↦ H e y t + s • Htilde e y t)
          ((M.elemQuad e).points k) =
          classicalCurl3 (fun y ↦ H e y t) ((M.elemQuad e).points k) +
            s • classicalCurl3 (fun y ↦ Htilde e y t) ((M.elemQuad e).points k) := by
        have h1 := classicalCurl3_add (F := fun y ↦ H e y t) (G := fun y ↦ s • Htilde e y t)
          (hH_x e k) ((hHt_x e k).const_smul s)
        exact h1.trans (congrArg (classicalCurl3 (fun y ↦ H e y t) ((M.elemQuad e).points k) + ·)
          (classicalCurl3_smul s (fun y ↦ Htilde e y t) ((M.elemQuad e).points k)))
      rw [htdH, htdE, hcurlE, hcurlH]
      exact state_lhs_pt_linear _ _ s _ _ _ _ _ _ _ _ _ _
    simp_rw [hpt, mul_add, Finset.sum_add_distrib, sum_mul_factor, ← Finset.mul_sum]; ring
  have hint : maxwellStateIntRhsAt M (fun e x τ ↦ H e x τ + s • Htilde e x τ)
      (fun e x τ ↦ E e x τ + s • Etilde e x τ) G F t =
      maxwellStateIntRhsAt M H E G F t + s * maxwellStateIntRhsAt M Htilde Etilde G F t := by
    simp only [maxwellStateIntRhsAt, SpatialQuad.eval_apply]
    simp_rw [maxwellFaceStrongTerm_state_linear, mul_add, Finset.sum_add_distrib, sum_mul_factor,
      ← Finset.mul_sum]; ring
  have hbdy : maxwellStateBdyRhsAt M Js (fun e x τ ↦ H e x τ + s • Htilde e x τ)
      (fun e x τ ↦ E e x τ + s • Etilde e x τ) G F t =
      maxwellStateBdyRhsAt M Js H E G F t + s * maxwellStateBdyRhsAt M 0 Htilde Etilde G F t := by
    simp only [maxwellStateBdyRhsAt, SpatialQuad.eval_apply, maxwellBoundaryHPlus_def,
      maxwellBoundaryEPlus_def, Pi.zero_apply, state_bdy_pt_linear, mul_add, Finset.sum_add_distrib,
      sum_mul_factor, ← Finset.mul_sum]
  simp only [maxwellStrongResidualAt, maxwellStateRhsAt, hlhs, hint, hbdy]; ring

private lemma maxwell_state_rhs_eq_adj_rhs (M : MaxwellMesh) (hmat : IsValidMaxwellMaterial M)
    (Htilde Etilde G F : DGField3 M) (t : ℝ) :
    maxwellStateIntRhsAt M Htilde Etilde G F t + maxwellStateBdyRhsAt M 0 Htilde Etilde G F t =
      -(maxwellAdjIntRhsAt M G F Htilde Etilde t + maxwellAdjBdyRhsAt M G F Htilde Etilde t) := by
  have hint_pt (f : Fin M.numIntFaces) (k : Fin (M.intQuad f).numNodes) :
      let x := (M.intQuad f).points k; let L := M.intLeft f; let R := M.intRight f
      let n := M.intNormal f x
      maxwellFaceStrongTerm n (elemY M L x) (elemY M R x) (elemZ M L x) (elemZ M R x)
          (Htilde L x t) (Htilde R x t) (Etilde L x t) (Etilde R x t) (G L x t) (F L x t) +
        maxwellFaceStrongTerm (-n) (elemY M R x) (elemY M L x) (elemZ M R x) (elemZ M L x)
          (Htilde R x t) (Htilde L x t) (Etilde R x t) (Etilde L x t) (G R x t) (F R x t) =
      -((-⟪cross3 n (maxwellAdjFluxF n (elemY M L x) (elemY M R x) (G L x t) (G R x t)
              (F L x t) (F R x t)), Htilde L x t⟫_ℝ +
          ⟪cross3 n (maxwellAdjFluxG n (elemZ M L x) (elemZ M R x) (G L x t) (G R x t)
              (F L x t) (F R x t)), Etilde L x t⟫_ℝ) +
        (-⟪cross3 (-n) (maxwellAdjFluxF (-n) (elemY M R x) (elemY M L x) (G R x t) (G L x t)
              (F R x t) (F L x t)), Htilde R x t⟫_ℝ +
          ⟪cross3 (-n) (maxwellAdjFluxG (-n) (elemZ M R x) (elemZ M L x) (G R x t) (G L x t)
              (F R x t) (F L x t)), Etilde R x t⟫_ℝ)) := by
    intro x L R n
    have hdu := maxwell_interior_face_duality n
      (conductance_mul_impedance (hmat L x).1 (hmat L x).2)
      (conductance_mul_impedance (hmat R x).1 (hmat R x).2)
      (add_pos (conductance_pos (hmat L x).1 (hmat L x).2)
        (conductance_pos (hmat R x).1 (hmat R x).2)).ne'
      (Htilde L x t) (Htilde R x t) (Etilde L x t) (Etilde R x t)
      (G L x t) (G R x t) (F L x t) (F R x t)
    rw [← elemY_def M L x, ← elemY_def M R x, ← elemZ_def M L x, ← elemZ_def M R x] at hdu
    linarith
  have hbdy_pt (b : Fin M.numBdyFaces) (k : Fin (M.bdyQuad b).numNodes) :
      let x := (M.bdyQuad b).points k; let e := M.bdyElem b; let n := M.bdyNormal b x
      maxwellFaceStrongTerm n (elemY M e x) (elemY M e x) (elemZ M e x) (elemZ M e x)
          (Htilde e x t) (maxwellBoundaryHPlus (Htilde e x t) 0)
          (Etilde e x t) (maxwellBoundaryEPlus (Etilde e x t)) (G e x t) (F e x t) =
      -(-⟪cross3 n (maxwellAdjFluxF n (elemY M e x) (elemY M e x) (G e x t)
            (maxwellAdjBoundaryGPlus (G e x t)) (F e x t) (maxwellAdjBoundaryFPlus (F e x t))),
          Htilde e x t⟫_ℝ +
        ⟪cross3 n (maxwellAdjFluxG n (elemZ M e x) (elemZ M e x) (G e x t)
            (maxwellAdjBoundaryGPlus (G e x t)) (F e x t) (maxwellAdjBoundaryFPlus (F e x t))),
          Etilde e x t⟫_ℝ) := by
    intro x e n
    have hdu := maxwell_boundary_face_duality n
      (conductance_mul_impedance (hmat e x).1 (hmat e x).2)
      (Htilde e x t) (Etilde e x t) 0 (G e x t) (F e x t)
    rw [inner_zero_right, add_zero, ← elemY_def M e x, ← elemZ_def M e x] at hdu; linarith
  have hint : maxwellStateIntRhsAt M Htilde Etilde G F t =
      -maxwellAdjIntRhsAt M G F Htilde Etilde t := by
    simp only [maxwellStateIntRhsAt, maxwellAdjIntRhsAt, SpatialQuad.eval_apply]
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_neg]; exact congrArg ((M.intQuad f).weights k * ·) (hint_pt f k)
  have hbdy : maxwellStateBdyRhsAt M 0 Htilde Etilde G F t =
      -maxwellAdjBdyRhsAt M G F Htilde Etilde t := by
    simp only [maxwellStateBdyRhsAt, maxwellAdjBdyRhsAt, SpatialQuad.eval_apply, Pi.zero_apply]
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_neg]; exact congrArg ((M.bdyQuad b).weights k * ·) (hbdy_pt b k)
  rw [hint, hbdy]; ring

private lemma intervalIntegral_tdVar_ibp (M : MaxwellMesh) (T : ℝ)
    (H E G F Htilde Etilde : DGField3 M) (hreg : IsMaxwellFieldReg M T H E G F)
    (hvar : IsMaxwellStateVar M T Htilde Etilde) :
    (∫ t in (0 : ℝ)..T, ∑ e : Fin M.numElems, (M.elemQuad e).eval fun x ↦
        M.mu e x * ⟪timeDeriv3 (Htilde e) x t, G e x t⟫_ℝ +
          M.eps e x * ⟪timeDeriv3 (Etilde e) x t, F e x t⟫_ℝ) =
      maxwellAdjFinalTerm M G F Htilde Etilde T -
        ∫ t in (0 : ℝ)..T, ∑ e : Fin M.numElems, (M.elemQuad e).eval fun x ↦
          ⟪M.mu e x • timeDeriv3 (G e) x t, Htilde e x t⟫_ℝ +
            ⟪M.eps e x • timeDeriv3 (F e) x t, Etilde e x t⟫_ℝ := by
  obtain ⟨hd, hct, _, _, _⟩ := hreg; obtain ⟨h0, htd, hct_v, _, _, _, _⟩ := hvar
  have hG_c (e k) : ContinuousOn (G e ((M.elemQuad e).points k)) (uIcc 0 T) := fun t ht ↦
    (hd e k t ht).2.2.1.continuousAt.continuousWithinAt
  have hF_c (e k) : ContinuousOn (F e ((M.elemQuad e).points k)) (uIcc 0 T) := fun t ht ↦
    (hd e k t ht).2.2.2.continuousAt.continuousWithinAt
  have hi_a1 (e k) : IntervalIntegrable (fun t ↦ M.mu e ((M.elemQuad e).points k) *
      ⟪timeDeriv3 (Htilde e) ((M.elemQuad e).points k) t,
        G e ((M.elemQuad e).points k) t⟫_ℝ) volume 0 T :=
    (continuousOn_mul_pt _ ((hct_v e k).1.inner (hG_c e k))).intervalIntegrable
  have hi_a2 (e k) : IntervalIntegrable (fun t ↦ M.eps e ((M.elemQuad e).points k) *
      ⟪timeDeriv3 (Etilde e) ((M.elemQuad e).points k) t,
        F e ((M.elemQuad e).points k) t⟫_ℝ) volume 0 T :=
    (continuousOn_mul_pt _ ((hct_v e k).2.inner (hF_c e k))).intervalIntegrable
  have hi_b1 (e k) : IntervalIntegrable (fun t ↦ ⟪M.mu e ((M.elemQuad e).points k) •
      timeDeriv3 (G e) ((M.elemQuad e).points k) t,
      Htilde e ((M.elemQuad e).points k) t⟫_ℝ) volume 0 T :=
    ((continuousOn_smul_pt _ (hct e k).1).inner fun t ht ↦
      (htd e k t ht).1.continuousAt.continuousWithinAt).intervalIntegrable
  have hi_b2 (e k) : IntervalIntegrable (fun t ↦ ⟪M.eps e ((M.elemQuad e).points k) •
      timeDeriv3 (F e) ((M.elemQuad e).points k) t,
      Etilde e ((M.elemQuad e).points k) t⟫_ℝ) volume 0 T :=
    ((continuousOn_smul_pt _ (hct e k).2).inner fun t ht ↦
      (htd e k t ht).2.continuousAt.continuousWithinAt).intervalIntegrable
  rw [integral_quad_sum M.elemQuad T
      (fun e x t ↦ M.mu e x * ⟪timeDeriv3 (Htilde e) x t, G e x t⟫_ℝ +
        M.eps e x * ⟪timeDeriv3 (Etilde e) x t, F e x t⟫_ℝ) (fun e k ↦ (hi_a1 e k).add (hi_a2 e k)),
    integral_quad_sum M.elemQuad T (fun e x t ↦ ⟪M.mu e x • timeDeriv3 (G e) x t, Htilde e x t⟫_ℝ +
        ⟪M.eps e x • timeDeriv3 (F e) x t, Etilde e x t⟫_ℝ)
      (fun e k ↦ (hi_b1 e k).add (hi_b2 e k))]
  simp only [maxwellAdjFinalTerm, SpatialQuad.eval_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_add (hi_a1 e k) (hi_a2 e k),
    intervalIntegral.integral_add (hi_b1 e k) (hi_b2 e k)]
  simp only [timeDeriv3_apply]
  rw [intervalIntegral_mu_timeDeriv_ibp T (M.mu e ((M.elemQuad e).points k))
      (Htilde e ((M.elemQuad e).points k)) (G e ((M.elemQuad e).points k))
      (fun t ht ↦ (htd e k t ht).1) (fun t ht ↦ (hd e k t ht).2.2.1)
      (hct_v e k).1 (hct e k).1 (h0 e k).1,
    intervalIntegral_mu_timeDeriv_ibp T (M.eps e ((M.elemQuad e).points k))
      (Etilde e ((M.elemQuad e).points k)) (F e ((M.elemQuad e).points k))
      (fun t ht ↦ (htd e k t ht).2) (fun t ht ↦ (hd e k t ht).2.2.2)
      (hct_v e k).2 (hct e k).2 (h0 e k).2]; ring

theorem maxwell_lagrangian_var_state_deriv (M : MaxwellMesh) (hmat : IsValidMaxwellMaterial M)
    (jOmega r : EuclideanSpace ℝ (Fin 3) → ℝ) (hj : ContDiff ℝ 1 jOmega) (T : ℝ)
    (Js : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (H E G F Htilde Etilde : DGField3 M) (hreg : IsMaxwellFieldReg M T H E G F)
    (hvar : IsMaxwellStateVar M T Htilde Etilde)
    (hres_int : IntervalIntegrable (maxwellStrongResidualAt M Js H E G F) volume 0 T) :
    HasDerivAt (fun s : ℝ ↦ maxwellLagrangian M jOmega r T Js
        (fun e x t ↦ H e x t + s • Htilde e x t) (fun e x t ↦ E e x t + s • Etilde e x t) G F)
      (maxwellAdjFinalTerm M G F Htilde Etilde T -
        ∫ t in (0 : ℝ)..T, maxwellAdjResidualAt M jOmega E G F Htilde Etilde t) 0 := by
  have ⟨hd, hct, hx, _, _⟩ := hreg; have ⟨_, htd, hct_v, hx_v, hcurl_v, _, _⟩ := hvar
  have hE_c (e k) : ContinuousOn (E e ((M.elemQuad e).points k)) (uIcc 0 T) := fun t ht ↦
    (hd e k t ht).2.1.continuousAt.continuousWithinAt
  have hEt_c (e k) : ContinuousOn (Etilde e ((M.elemQuad e).points k)) (uIcc 0 T) := fun t ht ↦
    (htd e k t ht).2.continuousAt.continuousWithinAt
  have hG_c (e k) : ContinuousOn (G e ((M.elemQuad e).points k)) (uIcc 0 T) := fun t ht ↦
    (hd e k t ht).2.2.1.continuousAt.continuousWithinAt
  have hF_c (e k) : ContinuousOn (F e ((M.elemQuad e).points k)) (uIcc 0 T) := fun t ht ↦
    (hd e k t ht).2.2.2.continuousAt.continuousWithinAt
  let tdVar := fun t ↦ ∑ e : Fin M.numElems, (M.elemQuad e).eval fun x ↦
    M.mu e x * ⟪timeDeriv3 (Htilde e) x t, G e x t⟫_ℝ +
      M.eps e x * ⟪timeDeriv3 (Etilde e) x t, F e x t⟫_ℝ
  let adjTd := fun t ↦ ∑ e : Fin M.numElems, (M.elemQuad e).eval fun x ↦
    ⟪M.mu e x • timeDeriv3 (G e) x t, Htilde e x t⟫_ℝ +
      ⟪M.eps e x • timeDeriv3 (F e) x t, Etilde e x t⟫_ℝ
  let cfVar := fun t ↦ (∑ e : Fin M.numElems, (M.elemQuad e).eval fun x ↦
    ⟪classicalCurl3 (fun y ↦ Etilde e y t) x, G e x t⟫_ℝ -
      ⟪classicalCurl3 (fun y ↦ Htilde e y t) x, F e x t⟫_ℝ) -
    (maxwellStateIntRhsAt M Htilde Etilde G F t + maxwellStateBdyRhsAt M 0 Htilde Etilde G F t)
  have htd_int : IntervalIntegrable tdVar volume 0 T := ContinuousOn.intervalIntegrable
    (continuousOn_sum_pt Finset.univ _ fun e _ ↦ continuousOn_sum_pt Finset.univ _ fun k _ ↦
      continuousOn_mul_pt _ ((continuousOn_mul_pt _ ((hct_v e k).1.inner (hG_c e k))).add
        (continuousOn_mul_pt _ ((hct_v e k).2.inner (hF_c e k)))))
  have hadj_td_int : IntervalIntegrable adjTd volume 0 T := ContinuousOn.intervalIntegrable
    (continuousOn_sum_pt Finset.univ _ fun e _ ↦ continuousOn_sum_pt Finset.univ _ fun k _ ↦
      continuousOn_mul_pt _ (((continuousOn_smul_pt _ (hct e k).1).inner fun t ht ↦
        (htd e k t ht).1.continuousAt.continuousWithinAt).add
        ((continuousOn_smul_pt _ (hct e k).2).inner fun t ht ↦
          (htd e k t ht).2.continuousAt.continuousWithinAt)))
  have hcf_int : IntervalIntegrable cfVar volume 0 T := ContinuousOn.intervalIntegrable
    ((continuousOn_sum_pt Finset.univ _ fun e _ ↦ continuousOn_sum_pt Finset.univ _ fun k _ ↦
      continuousOn_mul_pt _ (((hcurl_v e k).2.inner (hG_c e k)).sub
        ((hcurl_v e k).1.inner (hF_c e k)))).sub
      (continuousOn_state_face_rhs M T H E G F Htilde Etilde hreg hvar))
  have hres_eq : (fun s : ℝ ↦ ∫ t in (0 : ℝ)..T, maxwellStrongResidualAt M Js
        (fun e x τ ↦ H e x τ + s • Htilde e x τ)
        (fun e x τ ↦ E e x τ + s • Etilde e x τ) G F t) =
      fun s : ℝ ↦ (∫ t in (0 : ℝ)..T, maxwellStrongResidualAt M Js H E G F t) +
        s * (∫ t in (0 : ℝ)..T, tdVar t + cfVar t) := by
    ext s; have hpt : Set.EqOn (maxwellStrongResidualAt M Js
        (fun e x τ ↦ H e x τ + s • Htilde e x τ)
        (fun e x τ ↦ E e x τ + s • Etilde e x τ) G F)
        (fun t ↦ maxwellStrongResidualAt M Js H E G F t + s * (tdVar t + cfVar t)) (uIcc 0 T) := by
      intro t ht; rw [maxwellStrongResidualAt_state_linear M Js H E Htilde Etilde G F
        (fun e k ↦ (hd e k t ht).1) (fun e k ↦ (hd e k t ht).2.1)
        (fun e k ↦ (htd e k t ht).1) (fun e k ↦ (htd e k t ht).2)
        (fun e k ↦ (hx e k t ht).1) (fun e k ↦ (hx e k t ht).2)
        (fun e k ↦ (hx_v e k t ht).1) (fun e k ↦ (hx_v e k t ht).2)]
      congr 2; simp only [maxwellStateLhsAt, tdVar, cfVar, SpatialQuad.eval_apply, inner_add_left,
        inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial, mul_add, mul_sub,
        Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
    rw [intervalIntegral.integral_congr hpt,
      intervalIntegral.integral_add hres_int ((htd_int.add hcf_int).const_mul s),
      intervalIntegral.integral_const_mul]
  have hcf_eq : cfVar = fun t ↦ -((∑ e : Fin M.numElems, (M.elemQuad e).eval fun x ↦
      ⟪F e x t, classicalCurl3 (fun y ↦ Htilde e y t) x⟫_ℝ -
        ⟪G e x t, classicalCurl3 (fun y ↦ Etilde e y t) x⟫_ℝ) -
      (maxwellAdjIntRhsAt M G F Htilde Etilde t + maxwellAdjBdyRhsAt M G F Htilde Etilde t)) := by
    ext t; simp only [cfVar, maxwell_state_rhs_eq_adj_rhs M hmat Htilde Etilde G F t]
    have hc : (∑ e : Fin M.numElems, (M.elemQuad e).eval fun x ↦
        ⟪classicalCurl3 (fun y ↦ Etilde e y t) x, G e x t⟫_ℝ -
          ⟪classicalCurl3 (fun y ↦ Htilde e y t) x, F e x t⟫_ℝ) =
        -(∑ e : Fin M.numElems, (M.elemQuad e).eval fun x ↦
          ⟪F e x t, classicalCurl3 (fun y ↦ Htilde e y t) x⟫_ℝ -
            ⟪G e x t, classicalCurl3 (fun y ↦ Etilde e y t) x⟫_ℝ) := by
      simp only [SpatialQuad.eval_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [real_inner_comm (classicalCurl3 _ _) (G e _ t),
        real_inner_comm (classicalCurl3 _ _) (F e _ t)]; ring
    rw [hc]; ring
  have hj_int : IntervalIntegrable (fun t ↦ ∑ e : Fin M.numElems, (M.elemQuad e).eval fun x ↦
      ⟪gradient jOmega (E e x t), Etilde e x t⟫_ℝ) volume 0 T :=
    ContinuousOn.intervalIntegrable (continuousOn_sum_pt Finset.univ _ fun e _ ↦
      continuousOn_sum_pt Finset.univ _ fun k _ ↦ continuousOn_mul_pt _
        ((((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.comp
          (hj.continuous_fderiv one_ne_zero)).comp_continuousOn (hE_c e k)).inner (hEt_c e k)))
  have hsum_eq : (∫ t in (0 : ℝ)..T, ∑ e : Fin M.numElems, (M.elemQuad e).eval fun x ↦
        ⟪gradient jOmega (E e x t), Etilde e x t⟫_ℝ) + (∫ t in (0 : ℝ)..T, tdVar t + cfVar t) =
      maxwellAdjFinalTerm M G F Htilde Etilde T -
        ∫ t in (0 : ℝ)..T, maxwellAdjResidualAt M jOmega E G F Htilde Etilde t := by
    have hadj_cf : IntervalIntegrable (fun t ↦ -cfVar t) volume 0 T := hcf_int.neg
    rw [intervalIntegral.integral_add htd_int hcf_int,
      intervalIntegral_tdVar_ibp M T H E G F Htilde Etilde hreg hvar]
    have hadj_split : maxwellAdjResidualAt M jOmega E G F Htilde Etilde = fun t ↦
        adjTd t + (-cfVar t) - ∑ e : Fin M.numElems, (M.elemQuad e).eval fun x ↦
          ⟪gradient jOmega (E e x t), Etilde e x t⟫_ℝ := by
      ext t; rw [hcf_eq, neg_neg]
      simp only [maxwellAdjResidualAt, maxwellAdjLhsAt, maxwellAdjRhsAt, adjTd,
        SpatialQuad.eval_apply, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    rw [hadj_split, intervalIntegral.integral_sub (hadj_td_int.add hadj_cf) hj_int,
      intervalIntegral.integral_add hadj_td_int hadj_cf, intervalIntegral.integral_neg]; ring
  rw [← hsum_eq]
  have hcost_da : HasDerivAt (fun s : ℝ ↦ maxwellCost M jOmega r T Js
      (fun e x t ↦ E e x t + s • Etilde e x t))
      (∫ t in (0 : ℝ)..T, ∑ e : Fin M.numElems, (M.elemQuad e).eval fun x ↦
        ⟪gradient jOmega (E e x t), Etilde e x t⟫_ℝ) 0 := by
    simp only [maxwellCost]
    exact (hasDerivAt_quad_cost_sum M.elemQuad jOmega hj T E Etilde hE_c hEt_c).add_const _
  have hres_da : HasDerivAt (fun s : ℝ ↦ ∫ t in (0 : ℝ)..T, maxwellStrongResidualAt M Js
        (fun e x τ ↦ H e x τ + s • Htilde e x τ)
        (fun e x τ ↦ E e x τ + s • Etilde e x τ) G F t)
      (∫ t in (0 : ℝ)..T, tdVar t + cfVar t) 0 := by
    rw [hres_eq]; simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
      (∫ t in (0 : ℝ)..T, tdVar t + cfVar t)).const_add
      (∫ t in (0 : ℝ)..T, maxwellStrongResidualAt M Js H E G F t)
  exact hcost_da.add hres_da

private lemma continuousOn_eq_zero_of_C1_test {r : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hr_cont : ContinuousOn r (Icc 0 T))
    (htest : ∀ φ : ℝ → ℝ, (∀ t, HasDerivAt φ (deriv φ t) t) → Continuous (deriv φ) →
      φ 0 = 0 → (∫ t in (0 : ℝ)..T, φ t * r t) = 0) :
    ∀ t ∈ Icc (0 : ℝ) T, r t = 0 := by
  let rExt : ℝ → ℝ := fun t ↦ r (Set.projIcc 0 T hT.le t)
  have hrExt_cont : Continuous rExt := hr_cont.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun t ↦ (Set.projIcc 0 T hT.le t).2
  have hrExt_eq : ∀ t ∈ Icc (0 : ℝ) T, rExt t = r t := fun t ht ↦ by
    dsimp [rExt]; rw [Set.projIcc_of_mem hT.le ht]
  let R : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, rExt s
  have hR_deriv : ∀ t, HasDerivAt R (rExt t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hrExt_cont.intervalIntegrable _ _)
      (hrExt_cont.stronglyMeasurableAtFilter _ _) hrExt_cont.continuousAt
  have hR0 : R 0 = 0 := intervalIntegral.integral_same
  have hR_deriv_eq : deriv R = rExt := funext fun t ↦ (hR_deriv t).deriv
  have hRT : R T = 0 := by
    have h1 := htest R (fun t ↦ hR_deriv_eq ▸ hR_deriv t) (hR_deriv_eq ▸ hrExt_cont) hR0
    have heq : Set.EqOn (fun t ↦ R t * r t) (fun t ↦ R t * rExt t) (uIcc 0 T) := fun t ht ↦ by
      dsimp; rw [hrExt_eq t (Set.uIcc_of_le hT.le ▸ ht)]
    have h2 : (∫ t in (0 : ℝ)..T, R t * rExt t) = R T ^ 2 / 2 - R 0 ^ 2 / 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ ((hR_deriv t).pow 2).div_const 2 |>.congr_deriv (by simp; ring))
        ((continuous_iff_continuousAt.mpr fun t ↦ (hR_deriv t).continuousAt).mul
          hrExt_cont).continuousOn.intervalIntegrable
    rw [← intervalIntegral.integral_congr heq, h1, hR0] at h2
    exact sq_eq_zero_iff.mp (by linarith)
  let Φ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, R s
  have hR_cont : Continuous R := continuous_iff_continuousAt.mpr fun t ↦ (hR_deriv t).continuousAt
  have hΦ_deriv : ∀ t, HasDerivAt Φ (R t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hR_cont.intervalIntegrable _ _)
      (hR_cont.stronglyMeasurableAtFilter _ _) hR_cont.continuousAt
  have hΦ_deriv_eq : deriv Φ = R := funext fun t ↦ (hΦ_deriv t).deriv
  have hR_sq : (∫ t in (0 : ℝ)..T, R t ^ 2) = 0 := by
    have h1 := htest Φ (fun t ↦ hΦ_deriv_eq ▸ hΦ_deriv t) (hΦ_deriv_eq ▸ hR_cont)
      intervalIntegral.integral_same
    have heq : Set.EqOn (fun t ↦ Φ t * r t) (fun t ↦ Φ t * rExt t) (uIcc 0 T) := fun t ht ↦ by
      dsimp; rw [hrExt_eq t (Set.uIcc_of_le hT.le ▸ ht)]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := T)
      (fun t _ ↦ hΦ_deriv t) (fun t _ ↦ hR_deriv t)
      hR_cont.continuousOn.intervalIntegrable hrExt_cont.continuousOn.intervalIntegrable
    have hΦ0 : Φ 0 = 0 := intervalIntegral.integral_same
    rw [← intervalIntegral.integral_congr heq, h1, hRT, hΦ0, mul_zero, zero_mul, sub_zero,
      zero_sub] at hibp
    rw [show (fun t ↦ R t ^ 2) = fun t ↦ R t * R t from funext fun t ↦ sq (R t)]; linarith
  have hR_zero := eq_zero_on_Icc_of_intervalIntegral_eq_zero hT (hR_cont.continuousOn.pow 2)
    (fun t _ ↦ sq_nonneg _) hR_sq
  have hr_Ioo : ∀ t ∈ Ioo (0 : ℝ) T, r t = 0 := fun t ht ↦ by
    have hnhds : R =ᶠ[𝓝 t] 0 := Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
      sq_eq_zero_iff.mp (hR_zero s (Ioo_subset_Icc_self hs))
    rw [← hrExt_eq t (Ioo_subset_Icc_self ht), ← hR_deriv_eq, hnhds.deriv_eq]; simp
  intro t₀ ht₀; by_contra hne
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousOn_iff.mp hr_cont t₀ ht₀ (|r t₀| / 2)
    (half_pos (abs_pos.mpr hne))
  let s := if t₀ = 0 then min (T / 2) (δ / 2) else if t₀ = T then T - min (T / 2) (δ / 2)
    else t₀
  have hs_Ioo : s ∈ Ioo (0 : ℝ) T := by
    dsimp [s]; split_ifs with h0 hT'
    · exact ⟨lt_min (half_pos hT) (half_pos hδ), (min_le_left _ _).trans_lt (half_lt_self hT)⟩
    · exact ⟨by linarith [min_le_left (T / 2) (δ / 2), half_lt_self hT],
        by linarith [lt_min (half_pos hT) (half_pos hδ)]⟩
    · exact ⟨lt_of_le_of_ne ht₀.1 (Ne.symm h0), lt_of_le_of_ne ht₀.2 hT'⟩
  have hs_dist : dist s t₀ < δ := by
    dsimp [s]; split_ifs with h0 hT'
    · rw [h0, dist_zero_right, Real.norm_eq_abs,
        abs_of_pos (lt_min (half_pos hT) (half_pos hδ))]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    · have hm : 0 < min (T / 2) (δ / 2) := lt_min (half_pos hT) (half_pos hδ)
      rw [hT', Real.dist_eq, show T - min (T / 2) (δ / 2) - T = -min (T / 2) (δ / 2) by ring,
        abs_neg, abs_of_pos hm]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    · rw [dist_self]; exact hδ
  have hc := hclose s (Ioo_subset_Icc_self hs_Ioo) hs_dist
  rw [hr_Ioo s hs_Ioo, Real.dist_eq, zero_sub, abs_neg] at hc
  linarith [abs_pos.mpr hne]

private lemma maxwellAdjResidualAt_var_smul (M : MaxwellMesh)
    (jOmega : EuclideanSpace ℝ (Fin 3) → ℝ) (E G F : DGField3 M)
    (H₀ E₀ : Fin M.numElems → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (φ : ℝ → ℝ) (t : ℝ) :
    maxwellAdjResidualAt M jOmega E G F (fun e x τ ↦ φ τ • H₀ e x)
        (fun e x τ ↦ φ τ • E₀ e x) t =
      φ t * maxwellAdjResidualAt M jOmega E G F (fun e x _ ↦ H₀ e x)
        (fun e x _ ↦ E₀ e x) t := by
  simp only [maxwellAdjResidualAt, maxwellAdjLhsAt, maxwellAdjRhsAt, maxwellAdjIntRhsAt,
    maxwellAdjBdyRhsAt, classicalCurl3_smul, inner_smul_right, SpatialQuad.eval_apply,
    mul_add, mul_sub, mul_neg, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [← mul_assoc, mul_left_comm (φ t)]

theorem maxwell_lagrangian_var_state (M : MaxwellMesh) (hmat : IsValidMaxwellMaterial M)
    (hpos : HasPosElemWeights M) (jOmega r : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hj : ContDiff ℝ 1 jOmega) {T : ℝ} (hT : 0 < T)
    (Js : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) (H E G F : DGField3 M)
    (hreg : IsMaxwellFieldReg M T H E G F)
    (hGT_x : ∀ e k, DifferentiableAt ℝ (fun y ↦ G e y T) ((M.elemQuad e).points k))
    (hFT_x : ∀ e k, DifferentiableAt ℝ (fun y ↦ F e y T) ((M.elemQuad e).points k))
    (hres_cont : ContinuousOn (maxwellStrongResidualAt M Js H E G F) (Icc 0 T))
    (hstat : ∀ Htilde Etilde : DGField3 M, IsMaxwellStateVar M T Htilde Etilde →
      HasDerivAt (fun s : ℝ ↦ maxwellLagrangian M jOmega r T Js
        (fun e x t ↦ H e x t + s • Htilde e x t) (fun e x t ↦ E e x t + s • Etilde e x t) G F)
        0 0) :
    (∀ e k, G e ((M.elemQuad e).points k) T = 0 ∧ F e ((M.elemQuad e).points k) T = 0) ∧
    (∀ H₀ E₀ : Fin M.numElems → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      (∀ e k, DifferentiableAt ℝ (H₀ e) ((M.elemQuad e).points k)) →
      (∀ e k, DifferentiableAt ℝ (E₀ e) ((M.elemQuad e).points k)) →
      ∀ t ∈ Icc (0 : ℝ) T,
        maxwellAdjLhsAt M G F (fun e x _ ↦ H₀ e x) (fun e x _ ↦ E₀ e x) t =
          maxwellAdjRhsAt M jOmega E G F (fun e x _ ↦ H₀ e x) (fun e x _ ↦ E₀ e x) t) := by
  have ⟨hd, hct, _, hint_gf, hbdy_gf⟩ := hreg
  have hsub : Icc (0 : ℝ) T ⊆ uIcc 0 T := by rw [Set.uIcc_of_le hT.le]
  have hE_c : ∀ e k, ContinuousOn (E e ((M.elemQuad e).points k)) (Icc 0 T) := fun e k t ht ↦
    (hd e k t (hsub ht)).2.1.continuousAt.continuousWithinAt
  have hG_c : ∀ e k, ContinuousOn (G e ((M.elemQuad e).points k)) (Icc 0 T) := fun e k t ht ↦
    (hd e k t (hsub ht)).2.2.1.continuousAt.continuousWithinAt
  have hF_c : ∀ e k, ContinuousOn (F e ((M.elemQuad e).points k)) (Icc 0 T) := fun e k t ht ↦
    (hd e k t (hsub ht)).2.2.2.continuousAt.continuousWithinAt
  have hadj_cont (H₀ E₀ : Fin M.numElems → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
      ContinuousOn (maxwellAdjResidualAt M jOmega E G F (fun e x _ ↦ H₀ e x)
        (fun e x _ ↦ E₀ e x)) (Icc 0 T) := by
    have hL_pt (e : Fin M.numElems) (k : Fin (M.elemQuad e).numNodes) : ContinuousOn (fun t ↦
        (M.elemQuad e).weights k * (⟪M.mu e ((M.elemQuad e).points k) • timeDeriv3 (G e)
            ((M.elemQuad e).points k) t, H₀ e ((M.elemQuad e).points k)⟫_ℝ +
          ⟪F e ((M.elemQuad e).points k) t, classicalCurl3 (H₀ e) ((M.elemQuad e).points k)⟫_ℝ +
          ⟪M.eps e ((M.elemQuad e).points k) • timeDeriv3 (F e) ((M.elemQuad e).points k) t,
            E₀ e ((M.elemQuad e).points k)⟫_ℝ -
          ⟪G e ((M.elemQuad e).points k) t, classicalCurl3 (E₀ e) ((M.elemQuad e).points k)⟫_ℝ))
        (Icc 0 T) :=
      continuousOn_mul_pt _
        (((((continuousOn_smul_pt (M.mu e ((M.elemQuad e).points k))
          ((hct e k).1.mono hsub)).inner
          (continuousOn_const : ContinuousOn (fun _ ↦ H₀ e ((M.elemQuad e).points k)) _)).add
          ((hF_c e k).inner continuousOn_const)).add
          ((continuousOn_smul_pt (M.eps e ((M.elemQuad e).points k))
            ((hct e k).2.mono hsub)).inner
            (continuousOn_const : ContinuousOn (fun _ ↦ E₀ e ((M.elemQuad e).points k)) _))).sub
          ((hG_c e k).inner continuousOn_const))
    have hL : ContinuousOn (maxwellAdjLhsAt M G F (fun e x _ ↦ H₀ e x) (fun e x _ ↦ E₀ e x))
        (Icc 0 T) := continuousOn_sum_pt Finset.univ _ fun e _ ↦
      continuousOn_sum_pt Finset.univ _ fun k _ ↦ hL_pt e k
    have hR : ContinuousOn (maxwellAdjRhsAt M jOmega E G F (fun e x _ ↦ H₀ e x)
        (fun e x _ ↦ E₀ e x)) (Icc 0 T) := ContinuousOn.add
      ((continuousOn_adj_face_rhs M T G F H₀ E₀ hint_gf hbdy_gf).mono hsub)
      (continuousOn_sum_pt Finset.univ _ fun e _ ↦ continuousOn_sum_pt Finset.univ _ fun k _ ↦
        continuousOn_mul_pt _ ((((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm
          |>.continuous.comp (hj.continuous_fderiv one_ne_zero)).comp_continuousOn
            (hE_c e k)).inner continuousOn_const))
    exact hL.sub hR
  have hscale_stat : ∀ (H₀ E₀ :
      Fin M.numElems → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      (∀ e k, DifferentiableAt ℝ (H₀ e) ((M.elemQuad e).points k)) →
      (∀ e k, DifferentiableAt ℝ (E₀ e) ((M.elemQuad e).points k)) →
      ∀ (φ : ℝ → ℝ), (∀ t, HasDerivAt φ (deriv φ t) t) → Continuous (deriv φ) → φ 0 = 0 →
      φ T * maxwellAdjFinalTerm M G F (fun e x _ ↦ H₀ e x) (fun e x _ ↦ E₀ e x) T -
        ∫ t in (0 : ℝ)..T, φ t * maxwellAdjResidualAt M jOmega E G F
          (fun e x _ ↦ H₀ e x) (fun e x _ ↦ E₀ e x) t = 0 := by
    intro H₀ E₀ hH₀x hE₀x φ hφd hφc hφ0
    let Ht : DGField3 M := fun e x t ↦ φ t • H₀ e x
    let Et : DGField3 M := fun e x t ↦ φ t • E₀ e x
    have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun t ↦ (hφd t).continuousAt
    have hvar : IsMaxwellStateVar M T Ht Et := by
      refine ⟨fun e k ↦ by simp [Ht, Et, hφ0], fun e k t _ ↦ ⟨?_, ?_⟩, fun e k ↦ ⟨?_, ?_⟩,
        fun e k t _ ↦ ⟨(hH₀x e k).fun_const_smul (φ t), (hE₀x e k).fun_const_smul (φ t)⟩,
        fun e k ↦ ⟨?_, ?_⟩, fun _ _ ↦ ⟨hφ_cont.continuousOn.smul continuousOn_const,
          hφ_cont.continuousOn.smul continuousOn_const,
          hφ_cont.continuousOn.smul continuousOn_const,
          hφ_cont.continuousOn.smul continuousOn_const⟩,
        fun _ _ ↦ ⟨hφ_cont.continuousOn.smul continuousOn_const,
          hφ_cont.continuousOn.smul continuousOn_const⟩⟩
      · have hd := (hφd t).smul_const (H₀ e ((M.elemQuad e).points k))
        convert hd using 1; exact hd.deriv
      · have hd := (hφd t).smul_const (E₀ e ((M.elemQuad e).points k))
        convert hd using 1; exact hd.deriv
      · have heq : timeDeriv3 (Ht e) ((M.elemQuad e).points k) =
            fun t ↦ deriv φ t • H₀ e ((M.elemQuad e).points k) :=
          funext fun t ↦ ((hφd t).smul_const (H₀ e ((M.elemQuad e).points k))).deriv
        rw [heq]; exact (hφc.smul continuous_const).continuousOn
      · have heq : timeDeriv3 (Et e) ((M.elemQuad e).points k) =
            fun t ↦ deriv φ t • E₀ e ((M.elemQuad e).points k) :=
          funext fun t ↦ ((hφd t).smul_const (E₀ e ((M.elemQuad e).points k))).deriv
        rw [heq]; exact (hφc.smul continuous_const).continuousOn
      · simp only [Ht, classicalCurl3_smul]; exact hφ_cont.continuousOn.smul continuousOn_const
      · simp only [Et, classicalCurl3_smul]; exact hφ_cont.continuousOn.smul continuousOn_const
    have hda := maxwell_lagrangian_var_state_deriv M hmat jOmega r hj T Js H E G F Ht Et hreg hvar
      (hres_cont.intervalIntegrable_of_Icc hT.le)
    have hzero := hda.unique (hstat Ht Et hvar)
    have hft : maxwellAdjFinalTerm M G F Ht Et T =
        φ T * maxwellAdjFinalTerm M G F (fun e x _ ↦ H₀ e x) (fun e x _ ↦ E₀ e x) T := by
      simp only [maxwellAdjFinalTerm, Ht, Et, SpatialQuad.eval_apply, inner_smul_right,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have hres_scale : maxwellAdjResidualAt M jOmega E G F Ht Et =
        fun t ↦ φ t * maxwellAdjResidualAt M jOmega E G F
          (fun e x _ ↦ H₀ e x) (fun e x _ ↦ E₀ e x) t :=
      funext fun t ↦ maxwellAdjResidualAt_var_smul M jOmega E G F H₀ E₀ φ t
    rwa [hft, hres_scale] at hzero
  have hGT_zero : ∀ e k, G e ((M.elemQuad e).points k) T = 0 ∧
      F e ((M.elemQuad e).points k) T = 0 := by
    let H₀ : Fin M.numElems → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun e x ↦ G e x T
    let E₀ : Fin M.numElems → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun e x ↦ F e x T
    let B_T := maxwellAdjFinalTerm M G F (fun e x _ ↦ H₀ e x) (fun e x _ ↦ E₀ e x) T
    let ψ := maxwellAdjResidualAt M jOmega E G F (fun e x _ ↦ H₀ e x) (fun e x _ ↦ E₀ e x)
    obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn (hadj_cont H₀ E₀).abs).bddAbove
    let C' := max C 0
    have hψ_bdd : ∀ t ∈ Icc (0 : ℝ) T, |ψ t| ≤ C' := fun t ht ↦
      (hC ⟨t, ht, rfl⟩).trans (le_max_left C 0)
    have hB_bound (n : ℕ) : |B_T| ≤ C' * T / (n + 2 : ℝ) := by
      let φ : ℝ → ℝ := fun t ↦ (t / T) ^ (n + 1)
      have hφd (t : ℝ) : HasDerivAt φ ((n + 1 : ℝ) * (t / T) ^ n / T) t :=
        (((hasDerivAt_id t).div_const T).pow (n + 1)).congr_deriv (by simp; ring)
      have hφ_deq : deriv φ = fun t ↦ (n + 1 : ℝ) * (t / T) ^ n / T := funext fun t ↦ (hφd t).deriv
      have hφc : Continuous (deriv φ) := by
        rw [hφ_deq]; exact (continuous_const.mul ((continuous_id.div_const T).pow n)).div_const T
      have heq := hscale_stat H₀ E₀ hGT_x hFT_x φ (fun t ↦ hφ_deq ▸ hφd t) hφc (by simp [φ])
      have hφT : φ T = 1 := by simp [φ, div_self hT.ne']
      rw [hφT, one_mul, sub_eq_zero] at heq
      have hφ_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ φ t := fun t ht ↦ pow_nonneg (div_nonneg ht.1 hT.le) _
      have hint_φ : (∫ t in (0 : ℝ)..T, φ t) = T / (n + 2 : ℝ) := by
        have hd : ∀ t ∈ uIcc 0 T,
            HasDerivAt (fun s ↦ T * (s / T) ^ (n + 2) / (n + 2 : ℝ)) (φ t) t := fun t _ ↦ by
          have h1 := (((hasDerivAt_id t).div_const T).pow (n + 2)).const_mul T |>.div_const
            (n + 2 : ℝ)
          refine h1.congr_deriv ?_
          rw [show n + 2 - 1 = n + 1 from rfl]
          dsimp [φ]
          rw [div_pow]; field_simp [hT.ne']; push_cast; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_iff_continuousAt.mpr fun t ↦ (hφd t).continuousAt).continuousOn
            |>.intervalIntegrable)]
        simp [div_self hT.ne']
      have hmono : (∫ t in (0 : ℝ)..T, |φ t * ψ t|) ≤ ∫ t in (0 : ℝ)..T, C' * φ t :=
        intervalIntegral.integral_mono_on hT.le
          ((continuous_iff_continuousAt.mpr fun t ↦ (hφd t).continuousAt).continuousOn.mul
            (hadj_cont H₀ E₀) |>.abs.intervalIntegrable_of_Icc hT.le)
          (continuousOn_const.mul (continuous_iff_continuousAt.mpr fun t ↦
            (hφd t).continuousAt).continuousOn |>.intervalIntegrable_of_Icc hT.le)
          fun t ht ↦ by
            rw [abs_mul, abs_of_nonneg (hφ_nonneg t ht)]
            calc φ t * |ψ t| ≤ φ t * C' := mul_le_mul_of_nonneg_left (hψ_bdd t ht)
                  (hφ_nonneg t ht)
              _ = C' * φ t := mul_comm _ _
      calc |B_T| = |∫ t in (0 : ℝ)..T, φ t * ψ t| := by
            change |maxwellAdjFinalTerm M G F (fun e x _ ↦ H₀ e x) (fun e x _ ↦ E₀ e x) T| = _
            rw [heq]
        _ ≤ ∫ t in (0 : ℝ)..T, |φ t * ψ t| :=
          intervalIntegral.abs_integral_le_integral_abs hT.le
        _ ≤ ∫ t in (0 : ℝ)..T, C' * φ t := hmono
        _ = C' * T / (n + 2 : ℝ) := by
          rw [intervalIntegral.integral_const_mul, hint_φ]; ring
    have hBT0 : B_T = 0 := by
      by_contra hne
      have hpos_B : 0 < |B_T| := abs_pos.mpr hne
      obtain ⟨n, hn⟩ := exists_nat_gt (C' * T / |B_T|)
      have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hlt : C' * T / ((n : ℝ) + 2) < |B_T| := by
        rw [div_lt_iff₀ hn2]
        have h1 : C' * T / |B_T| < (n : ℝ) + 2 := hn.trans (by linarith)
        rw [div_lt_iff₀ hpos_B] at h1; linarith
      linarith [hB_bound n]
    have hsum0 : ∑ e : Fin M.numElems, ∑ k : Fin (M.elemQuad e).numNodes,
        (M.elemQuad e).weights k * (M.mu e ((M.elemQuad e).points k) *
          ‖G e ((M.elemQuad e).points k) T‖ ^ 2 + M.eps e ((M.elemQuad e).points k) *
            ‖F e ((M.elemQuad e).points k) T‖ ^ 2) = 0 := by
      simpa [B_T, maxwellAdjFinalTerm, SpatialQuad.eval_apply, real_inner_self_eq_norm_sq, H₀, E₀]
        using hBT0
    have hnn_e : ∀ e ∈ (Finset.univ : Finset (Fin M.numElems)),
        0 ≤ ∑ k : Fin (M.elemQuad e).numNodes, (M.elemQuad e).weights k *
          (M.mu e ((M.elemQuad e).points k) * ‖G e ((M.elemQuad e).points k) T‖ ^ 2 +
            M.eps e ((M.elemQuad e).points k) * ‖F e ((M.elemQuad e).points k) T‖ ^ 2) :=
      fun e _ ↦ Finset.sum_nonneg fun k _ ↦ mul_nonneg (hpos e k).le (add_nonneg
        (mul_nonneg (hmat e _).1.le (sq_nonneg _)) (mul_nonneg (hmat e _).2.le (sq_nonneg _)))
    intro e k
    have he0 := (Finset.sum_eq_zero_iff_of_nonneg hnn_e).mp hsum0 e (Finset.mem_univ e)
    have hk0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hpos e j).le
      (add_nonneg (mul_nonneg (hmat e _).1.le (sq_nonneg _))
        (mul_nonneg (hmat e _).2.le (sq_nonneg _)))).mp he0 k (Finset.mem_univ k)
    rcases mul_eq_zero.mp hk0 with hw0 | hsum_sq
    · exact absurd hw0 (hpos e k).ne'
    · have hmu_le : M.mu e ((M.elemQuad e).points k) *
          ‖G e ((M.elemQuad e).points k) T‖ ^ 2 ≤ 0 := by
        linarith [mul_nonneg (hmat e ((M.elemQuad e).points k)).2.le
          (sq_nonneg ‖F e ((M.elemQuad e).points k) T‖)]
      have hmu_sq : M.mu e ((M.elemQuad e).points k) *
          ‖G e ((M.elemQuad e).points k) T‖ ^ 2 = 0 :=
        le_antisymm hmu_le (mul_nonneg (hmat e _).1.le (sq_nonneg _))
      have heps_sq : M.eps e ((M.elemQuad e).points k) *
          ‖F e ((M.elemQuad e).points k) T‖ ^ 2 = 0 := by linarith
      exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hmu_sq).resolve_left
          (hmat e _).1.ne')),
        norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp heps_sq).resolve_left
          (hmat e _).2.ne'))⟩
  refine ⟨hGT_zero, fun H₀ E₀ hH₀x hE₀x t ht ↦ ?_⟩
  have hFT0 : maxwellAdjFinalTerm M G F (fun e x _ ↦ H₀ e x) (fun e x _ ↦ E₀ e x) T = 0 := by
    simp only [maxwellAdjFinalTerm, SpatialQuad.eval_apply]
    exact Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun k _ ↦ by
      simp [(hGT_zero e k).1, (hGT_zero e k).2]
  have hr0 := continuousOn_eq_zero_of_C1_test hT (hadj_cont H₀ E₀) fun φ hφd hφc hφ0 ↦ by
    have hs := hscale_stat H₀ E₀ hH₀x hE₀x φ hφd hφc hφ0
    rw [hFT0, mul_zero, zero_sub, neg_eq_zero] at hs; exact hs
  exact sub_eq_zero.mp (hr0 t ht)

end SemiDiscreteMaxwell

end Papers.arxiv_1311_6900.Maxwell
