module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 3D Maxwell Vector Calculus, Numerical Fluxes, and Face Adjoint Duality

Formalization of the continuous vector calculus identities, upwind and adjoint numerical fluxes,
boundary ghost states, and interior/boundary face adjoint duality from Section 3.3 (*Maxwell's
equations*) of L. C. Wilcox, G. Stadler, T. Bui-Thanh, and O. Ghattas, *Discretely exact
derivatives for hyperbolic PDE-constrained optimization problems discretized by the discontinuous
Galerkin method* (`arXiv:1311.6900v1`, `dggradient_clean.tex`,
lines 1483–1590; public domain dedication `http://creativecommons.org/publicdomain/`).

Semi-discrete discontinuous Galerkin mesh definitions, the Maxwell Lagrangian, and first-order
stationarity conditions are formalized under standard Lean axioms in
`Papers.arxiv_1311_6900.MaxwellAdjoint`, and the discrete adjoint gradient identities and concrete
witnesses are formalized in `Papers.arxiv_1311_6900.MaxwellGradient`.

## Main declarations

- **3D calculus**: `cross3`, `partialDeriv3`, `classicalDiv3`, `classicalCurl3`,
  `classicalDiv3_classicalCurl3_eq_zero`, `IsContinuousMaxwellOn`,
  `classicalDiv3_maxwell_deriv_eq_zero`, `classicalDiv3_maxwell_eq_zero`.
- **Fluxes & boundary states**: `impedance`, `conductance`, `conductance_mul_impedance`,
  `jumpDiff`, `faceMean`, `maxwellFluxE`, `maxwellFluxH`, `maxwellStateEStar`,
  `maxwellStateHStar`, `maxwellAdjFluxF`, `maxwellAdjFluxG`, `maxwell_adjFlux_diff_eq`,
  `maxwellBoundaryHPlus`, `maxwellBoundaryEPlus`, `maxwellBoundaryHPlusRepaired`,
  `maxwellAdjBoundaryGPlus`, `maxwellAdjBoundaryFPlus`, `maxwellBoundaryGrad`,
  `maxwellBoundaryGradRepaired`.
- **Face adjoint duality & boundary notes**: `maxwellFaceStrongTerm`,
  `maxwell_interior_face_duality`, `maxwell_boundary_face_duality`,
  `maxwell_boundary_face_duality_repaired`,
  `maxwellBoundaryGradRepaired_ne_maxwellBoundaryGrad_counterexample`,
  `maxwellFlux_boundary_eq_zero_iff`, `maxwellFlux_boundary_repaired_eq_zero_iff`,
  `maxwell_boundary_ghost_erratum_counterexample`.

## Formalization Notes

- Eq. (35f) (line 1516) states `n × H = -J_s`, whereas Eq. (38a) (line 1572) prescribes
  `H⁺ = -H⁻ + 2 J_s`, enforcing `n × H⁻ = n × J_s` at zero flux jump rather than `n × H⁻ = -J_s`
  (repaired ghost: `H⁺ = -H⁻ + 2 (n × J_s)` for `n · J_s = 0`). Eq. (44b) (`maxwellBoundaryGrad`)
  differentiates the printed ghost state `H⁺ = -H⁻ + 2 J_s`; differentiating the repaired ghost
  state rotates the boundary gradient by `-n ×`, yielding
  `g_repaired = -n × (n × F) + (1 / Y) (n × G)` (`maxwellBoundaryGradRepaired`,
  `maxwell_boundary_face_duality_repaired`).
-/

public section

namespace Papers.arxiv_1311_6900.Maxwell

open MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval Topology
/-! ### 1. Three-dimensional Euclidean cross product and vector identities -/

section CrossProduct

/-- Standard 3D Euclidean cross product `u × v` in `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] def cross3 (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (crossProduct u.ofLp v.ofLp)
@[simp, grind =] theorem cross3_apply_zero (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v 0 = u 1 * v 2 - u 2 * v 1 := rfl
@[simp, grind =] theorem cross3_apply_one (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v 1 = u 2 * v 0 - u 0 * v 2 := rfl
@[simp, grind =] theorem cross3_apply_two (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v 2 = u 0 * v 1 - u 1 * v 0 := rfl
@[simp, grind =] theorem cross3_zero_left (v : EuclideanSpace ℝ (Fin 3)) : cross3 0 v = 0 := by
  ext j; fin_cases j <;> simp
@[simp, grind =] theorem cross3_zero_right (u : EuclideanSpace ℝ (Fin 3)) : cross3 u 0 = 0 := by
  ext j; fin_cases j <;> simp
@[simp] theorem cross3_neg_left (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 (-u) v = -cross3 u v := by ext j; fin_cases j <;> simp <;> ring
@[simp] theorem cross3_neg_right (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (-v) = -cross3 u v := by ext j; fin_cases j <;> simp <;> ring
theorem cross3_add_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (v₁ + v₂) = cross3 u v₁ + cross3 u v₂ := by ext j; fin_cases j <;> simp <;> ring
theorem cross3_sub_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (v₁ - v₂) = cross3 u v₁ - cross3 u v₂ := by ext j; fin_cases j <;> simp <;> ring
@[simp] theorem cross3_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (c • v) = c • cross3 u v := by ext j; fin_cases j <;> simp <;> ring
theorem inner_cross3_eq_neg (n a b : EuclideanSpace ℝ (Fin 3)) :
    ⟪cross3 n a, b⟫_ℝ = -⟪a, cross3 n b⟫_ℝ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    cross3_apply_zero, cross3_apply_one, cross3_apply_two]; ring
theorem cross3_double_eq (n a : EuclideanSpace ℝ (Fin 3)) :
    cross3 n (cross3 n a) = ⟪n, a⟫_ℝ • n - ‖n‖ ^ 2 • a := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, PiLp.inner_apply, Fin.sum_univ_three]
  ext j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs,
    cross3_apply_zero, cross3_apply_one, cross3_apply_two] <;> ring
theorem cross3_double_unit {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    (a : EuclideanSpace ℝ (Fin 3)) : cross3 n (cross3 n a) = ⟪n, a⟫_ℝ • n - a := by
  rw [cross3_double_eq, hn, one_pow, one_smul]
theorem cross3_double_symm (n a b : EuclideanSpace ℝ (Fin 3)) :
    ⟪cross3 n (cross3 n a), b⟫_ℝ = ⟪a, cross3 n (cross3 n b)⟫_ℝ := by
  rw [inner_cross3_eq_neg, inner_cross3_eq_neg, neg_neg, real_inner_comm]

end CrossProduct

/-! ### 2. Continuous 3D curl, divergence, and Maxwell equations -/

section ContinuousMaxwell

/-- Directional partial derivative `∂_{x_j} φ(x)` in `ℝ³`. -/
@[expose] noncomputable def partialDeriv3 (j : Fin 3) (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ := fderiv ℝ φ x (EuclideanSpace.single j 1)
@[simp, grind =] theorem partialDeriv3_apply (j : Fin 3) (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    partialDeriv3 j φ x = fderiv ℝ φ x (EuclideanSpace.single j 1) := rfl
/-- Classical 3D divergence `∇ · F(x)`. -/
@[expose] noncomputable def classicalDiv3 (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ := ∑ j : Fin 3, partialDeriv3 j (fun y ↦ F y j) x
@[simp, grind =] theorem classicalDiv3_apply
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    classicalDiv3 F x = ∑ j : Fin 3, partialDeriv3 j (fun y ↦ F y j) x := rfl
/-- Classical 3D curl `∇ × F(x)`. -/
@[expose] noncomputable def classicalCurl3 (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![partialDeriv3 1 (fun y ↦ F y 2) x - partialDeriv3 2 (fun y ↦ F y 1) x,
    partialDeriv3 2 (fun y ↦ F y 0) x - partialDeriv3 0 (fun y ↦ F y 2) x,
    partialDeriv3 0 (fun y ↦ F y 1) x - partialDeriv3 1 (fun y ↦ F y 0) x]
@[simp, grind =] theorem classicalCurl3_apply_zero
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    classicalCurl3 F x 0 =
      partialDeriv3 1 (fun y ↦ F y 2) x - partialDeriv3 2 (fun y ↦ F y 1) x := rfl
@[simp, grind =] theorem classicalCurl3_apply_one
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    classicalCurl3 F x 1 =
      partialDeriv3 2 (fun y ↦ F y 0) x - partialDeriv3 0 (fun y ↦ F y 2) x := rfl
@[simp, grind =] theorem classicalCurl3_apply_two
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    classicalCurl3 F x 2 =
      partialDeriv3 0 (fun y ↦ F y 1) x - partialDeriv3 1 (fun y ↦ F y 0) x := rfl
private lemma coord_diffAt (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {x : EuclideanSpace ℝ (Fin 3)} (hF : DifferentiableAt ℝ F x) (j : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ F y j) x :=
  (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt.comp x hF
private lemma partialDeriv3_comm_at {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hφ : ContDiffAt ℝ 2 φ x) (i j : Fin 3) :
    partialDeriv3 i (partialDeriv3 j φ) x = partialDeriv3 j (partialDeriv3 i φ) x := by
  have hd := (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [partialDeriv3_apply, show partialDeriv3 j φ = fun y ↦ fderiv ℝ φ y (EuclideanSpace.single j 1)
      from rfl, partialDeriv3_apply,
    show partialDeriv3 i φ = fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1) from rfl,
    fderiv_clm_apply hd (differentiableAt_const _), fderiv_clm_apply hd (differentiableAt_const _)]
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]; exact (hφ.isSymmSndFDerivAt (by norm_num)).eq _ _
theorem classicalCurl3_add {F G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    classicalCurl3 (fun y ↦ F y + G y) x = classicalCurl3 F x + classicalCurl3 G x := by
  ext m; fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.add_apply,
      classicalCurl3_apply_zero, classicalCurl3_apply_one, classicalCurl3_apply_two,
      partialDeriv3_apply] <;>
    rw [fderiv_fun_add (coord_diffAt F hF _) (coord_diffAt G hG _),
      fderiv_fun_add (coord_diffAt F hF _) (coord_diffAt G hG _)] <;> simp <;> ring
theorem classicalCurl3_smul (c : ℝ) (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    classicalCurl3 (fun y ↦ c • F y) x = c • classicalCurl3 F x := by
  ext m; have h1 : ∀ k : Fin 3, (fun y ↦ c * F y k) = c • (fun y ↦ F y k) := fun _ ↦ rfl
  fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.smul_apply,
      smul_eq_mul, classicalCurl3_apply_zero, classicalCurl3_apply_one, classicalCurl3_apply_two,
      partialDeriv3_apply, h1, fderiv_const_smul_field, Pi.smul_apply, smul_apply] <;> ring
private lemma classicalCurl3_add_smul {F G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x)
    (s : ℝ) : classicalCurl3 (fun y ↦ F y + s • G y) x =
      classicalCurl3 F x + s • classicalCurl3 G x := by
  rw [show (fun y ↦ F y + s • G y) = fun y ↦ F y + (s • G) y from rfl,
    classicalCurl3_add hF (hG.const_smul s), show (s • G) = fun y ↦ s • G y from rfl,
    classicalCurl3_smul]
theorem classicalDiv3_smul (c : ℝ) (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : classicalDiv3 (fun y ↦ c • F y) x = c * classicalDiv3 F x := by
  simp only [classicalDiv3_apply, PiLp.smul_apply, smul_eq_mul]
  have hsmul (j : Fin 3) :
      partialDeriv3 j (fun y ↦ c * F y j) x = c * partialDeriv3 j (fun y ↦ F y j) x := by
    change fderiv ℝ (c • (fun y ↦ F y j)) x (EuclideanSpace.single j 1) = _
    rw [fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul, partialDeriv3_apply]
  simp_rw [hsmul, ← Finset.mul_sum]
theorem classicalDiv3_classicalCurl3_eq_zero
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hF : ContDiffAt ℝ 2 F x) :
    classicalDiv3 (classicalCurl3 F) x = 0 := by
  have hc (m : Fin 3) : ContDiffAt ℝ 2 (fun y ↦ F y m) x :=
    (EuclideanSpace.proj m : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contDiffAt.comp x hF
  have hd (i m : Fin 3) : DifferentiableAt ℝ (partialDeriv3 i (fun y ↦ F y m)) x :=
    ((hc m).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num) |>.clm_apply
      (differentiableAt_const _)
  have hsub (i : Fin 3) {f g : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : DifferentiableAt ℝ f x)
      (hg : DifferentiableAt ℝ g x) :
      partialDeriv3 i (fun y ↦ f y - g y) x = partialDeriv3 i f x - partialDeriv3 i g x := by
    change fderiv ℝ (f - g) x (EuclideanSpace.single i 1) = _; rw [fderiv_sub hf hg]; rfl
  rw [classicalDiv3_apply, Fin.sum_univ_three]
  simp only [classicalCurl3_apply_zero, classicalCurl3_apply_one, classicalCurl3_apply_two]
  rw [hsub 0 (hd 1 2) (hd 2 1), hsub 1 (hd 2 0) (hd 0 2), hsub 2 (hd 0 1) (hd 1 0),
    partialDeriv3_comm_at (hc 2) 0 1, partialDeriv3_comm_at (hc 1) 0 2,
    partialDeriv3_comm_at (hc 0) 1 2]; ring
/-- Continuous 3D Maxwell equations `μ ∂_t H = -∇ × E` and `ε ∂_t E = ∇ × H` on `Ω × (0, T)`. -/
@[expose] def IsContinuousMaxwellOn (Ω : Set (EuclideanSpace ℝ (Fin 3))) (T μ ε : ℝ)
    (H E : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ Ioo (0 : ℝ) T,
    DifferentiableAt ℝ (fun s ↦ H (x, s)) t ∧
    DifferentiableAt ℝ (fun s ↦ E (x, s)) t ∧
    DifferentiableAt ℝ (fun y ↦ E (y, t)) x ∧
    DifferentiableAt ℝ (fun y ↦ H (y, t)) x ∧
    μ • deriv (fun s ↦ H (x, s)) t = -classicalCurl3 (fun y ↦ E (y, t)) x ∧
    ε • deriv (fun s ↦ E (x, s)) t = classicalCurl3 (fun y ↦ H (y, t)) x
private lemma hasDerivAt_partialDeriv3_time
    {U : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hU : ContDiff ℝ 2 U) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (j : Fin 3) :
    HasDerivAt (fun s ↦ partialDeriv3 j (fun y ↦ U (y, s) j) x)
      (partialDeriv3 j (fun y ↦ deriv (fun s ↦ U (y, s)) t j) x) t := by
  have hUj : ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin 3) × ℝ ↦ U q j) :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp hU
  have hUjd := hUj.differentiable (by norm_num)
  have hUjf := (hUj.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hLHS : HasDerivAt (fun s ↦ partialDeriv3 j (fun y ↦ U (y, s) j) x)
      ((fderiv ℝ (fderiv ℝ (fun q ↦ U q j)) (x, t) (0, 1)) (EuclideanSpace.single j 1, 0)) t := by
    rw [show (fun s : ℝ ↦ partialDeriv3 j (fun y ↦ U (y, s) j) x) = fun s ↦
        fderiv ℝ (fun q ↦ U q j) (x, s) (EuclideanSpace.single j 1, 0) from funext fun s ↦ by
      have hmk : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y, s))
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 3)) ℝ) x :=
        (hasFDerivAt_id x).prodMk (hasFDerivAt_const s x)
      rw [partialDeriv3_apply, show (fun y ↦ U (y, s) j) = (fun q ↦ U q j) ∘ (·, s) from rfl,
        ((hUjd (x, s)).hasFDerivAt.comp x hmk).fderiv, ContinuousLinearMap.comp_apply]; rfl]
    exact (((hUjf (x, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))).clm_apply
      (hasDerivAt_const t _)).congr_deriv (by simp)
  have hRHS : partialDeriv3 j (fun y ↦ deriv (fun s ↦ U (y, s)) t j) x =
      (fderiv ℝ (fderiv ℝ (fun q ↦ U q j)) (x, t) (EuclideanSpace.single j 1, 0)) (0, 1) := by
    have hcoord : (fun y ↦ deriv (fun s ↦ U (y, s)) t j) =
        fun y ↦ fderiv ℝ (fun q ↦ U q j) (y, t) (0, 1) := funext fun y ↦ by
      have hdU : DifferentiableAt ℝ (fun s ↦ U (y, s)) t :=
        (hU.differentiable (by norm_num) (y, t)).comp t
          (differentiableAt_const y |>.prodMk differentiableAt_id)
      have hproj := (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
        |>.comp_hasDerivAt t hdU.hasDerivAt
      rw [show (deriv (fun s ↦ U (y, s)) t).ofLp j = (EuclideanSpace.proj j :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (deriv (fun s ↦ U (y, s)) t) from rfl, ← hproj.deriv]
      exact ((hUjd (y, t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t y).prodMk (hasDerivAt_id t))).deriv
    have hmk : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y, t))
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 3)) ℝ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    let dt : EuclideanSpace ℝ (Fin 3) × ℝ := (0, 1)
    have hfd : HasFDerivAt (fun q ↦ fderiv ℝ (fun r ↦ U r j) q dt)
        ((ContinuousLinearMap.apply ℝ ℝ dt).comp
          (fderiv ℝ (fderiv ℝ (fun r ↦ U r j)) (x, t))) (x, t) :=
      (ContinuousLinearMap.apply ℝ ℝ dt).hasFDerivAt.comp (x, t) (hUjf (x, t)).hasFDerivAt
    rw [hcoord, partialDeriv3_apply, show (fun y ↦ fderiv ℝ (fun q ↦ U q j) (y, t) (0, 1)) =
      (fun q ↦ fderiv ℝ (fun r ↦ U r j) q dt) ∘ (·, t) from rfl, (hfd.comp x hmk).fderiv]; rfl
  rw [hRHS, ((hUj.contDiffAt (x := (x, t))).isSymmSndFDerivAt (by norm_num)).eq]; exact hLHS
private lemma classicalDiv3_scale_curl_aux {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsOpen Ω) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω)
    (U V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (hV : ContDiffAt ℝ 2 V x) (heq : ∀ y ∈ Ω, U y = c • classicalCurl3 V y) :
    classicalDiv3 U x = 0 := by
  have hev := Filter.eventually_of_mem (hΩ.mem_nhds hx) heq
  have hdiv_loc : classicalDiv3 U x = classicalDiv3 (fun y ↦ c • classicalCurl3 V y) x := by
    simp only [classicalDiv3_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [partialDeriv3_apply, partialDeriv3_apply, Filter.EventuallyEq.fderiv_eq
      (hev.mono fun y hy ↦ congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v j) hy)]
  rw [hdiv_loc, classicalDiv3_smul, classicalDiv3_classicalCurl3_eq_zero hV, mul_zero]
theorem classicalDiv3_maxwell_deriv_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin 3))} {T μ ε : ℝ}
    (hμ : μ ≠ 0) (hε : ε ≠ 0) {H E : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hH : ContDiff ℝ 2 H) (hE : ContDiff ℝ 2 E) (hsol : IsContinuousMaxwellOn Ω T μ ε H E)
    (hΩ : IsOpen Ω) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) :
    HasDerivAt (fun s ↦ classicalDiv3 (fun y ↦ H (y, s)) x) 0 t ∧
    HasDerivAt (fun s ↦ classicalDiv3 (fun y ↦ E (y, s)) x) 0 t := by
  have hdivH := classicalDiv3_scale_curl_aux hΩ hx (fun y ↦ deriv (fun s ↦ H (y, s)) t)
    (fun z ↦ E (z, t)) (-μ⁻¹) (hE.contDiffAt.comp x (contDiffAt_id.prodMk contDiffAt_const))
    fun y hy ↦ by
      rw [← one_smul ℝ (deriv (fun s ↦ H (y, s)) t), ← inv_mul_cancel₀ hμ, mul_smul,
        (hsol y hy t ht).2.2.2.2.1]; simp
  have hdivE := classicalDiv3_scale_curl_aux hΩ hx (fun y ↦ deriv (fun s ↦ E (y, s)) t)
    (fun z ↦ H (z, t)) ε⁻¹ (hH.contDiffAt.comp x (contDiffAt_id.prodMk contDiffAt_const))
    fun y hy ↦ by
      rw [← one_smul ℝ (deriv (fun s ↦ E (y, s)) t), ← inv_mul_cancel₀ hε, mul_smul,
        (hsol y hy t ht).2.2.2.2.2]
  exact ⟨hdivH ▸ by simpa only [classicalDiv3_apply] using
      HasDerivAt.fun_sum fun j _ ↦ hasDerivAt_partialDeriv3_time hH x t j,
    hdivE ▸ by simpa only [classicalDiv3_apply] using
      HasDerivAt.fun_sum fun j _ ↦ hasDerivAt_partialDeriv3_time hE x t j⟩
theorem classicalDiv3_maxwell_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin 3))} {T μ ε : ℝ}
    (hμ : μ ≠ 0) (hε : ε ≠ 0) {H E : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hH : ContDiff ℝ 2 H) (hE : ContDiff ℝ 2 E) (hsol : IsContinuousMaxwellOn Ω T μ ε H E)
    (hΩ : IsOpen Ω) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω)
    (hH0 : classicalDiv3 (fun y ↦ H (y, 0)) x = 0)
    (hE0 : classicalDiv3 (fun y ↦ E (y, 0)) x = 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    classicalDiv3 (fun y ↦ H (y, t)) x = 0 ∧ classicalDiv3 (fun y ↦ E (y, t)) x = 0 := by
  have hcont (U : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)) (hU : ContDiff ℝ 2 U) :
      ContinuousOn (fun s ↦ classicalDiv3 (fun y ↦ U (y, s)) x) (Icc 0 t) := by
    have hc (j : Fin 3) : Continuous (fun s ↦ partialDeriv3 j (fun y ↦ U (y, s) j) x) :=
      continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_partialDeriv3_time hU x s j).continuousAt
    simp only [classicalDiv3_apply, Fin.sum_univ_three]
    exact (((hc 0).add (hc 1)).add (hc 2)).continuousOn
  have hsubH := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hcont H hH)
    (fun s hs ↦ (classicalDiv3_maxwell_deriv_eq_zero hμ hε hH hE hsol hΩ hx
      ⟨hs.1, hs.2.trans_le ht.2⟩).1) intervalIntegrable_const
  have hsubE := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hcont E hE)
    (fun s hs ↦ (classicalDiv3_maxwell_deriv_eq_zero hμ hε hH hE hsol hΩ hx
      ⟨hs.1, hs.2.trans_le ht.2⟩).2) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hsubH hsubE
  exact ⟨(sub_eq_zero.mp hsubH.symm).trans hH0, (sub_eq_zero.mp hsubE.symm).trans hE0⟩

example :
    let H : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun q ↦ (q.2 - q.1 (1 : Fin 3)) • EuclideanSpace.single (2 : Fin 3) 1
    let E : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun q ↦ (q.1 (1 : Fin 3) - q.2) • EuclideanSpace.single (0 : Fin 3) 1
    IsContinuousMaxwellOn Set.univ 1 1 1 H E := by
  intro H E x _ t _
  have hHt : HasDerivAt (fun s ↦ H (x, s)) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) t := by
    simpa [H] using ((hasDerivAt_id t).sub_const (x (1 : Fin 3))).smul_const
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  have hEt : HasDerivAt (fun s ↦ E (x, s)) (-EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) t := by
    simpa [E] using ((hasDerivAt_const t (x (1 : Fin 3))).sub (hasDerivAt_id t)).smul_const
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y (1 : Fin 3))
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hEx : HasFDerivAt (fun y ↦ E (y, t))
      ((EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) x := by
    simpa [E] using (hproj.fun_sub (hasFDerivAt_const t x)).smul_const
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have hHx : HasFDerivAt (fun y ↦ H (y, t))
      ((-(EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).smulRight
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) x := by
    simpa [H] using ((hasFDerivAt_const t x).fun_sub hproj).smul_const
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  have hz (j : Fin 3) : partialDeriv3 j (fun _ ↦ (0 : ℝ)) x = 0 := by simp [partialDeriv3]
  have hcurlE : classicalCurl3 (fun y ↦ E (y, t)) x = -EuclideanSpace.single (2 : Fin 3) 1 := by
    have hc0 : (fun y ↦ E (y, t) 0) = fun y ↦ y (1 : Fin 3) - t := funext fun y ↦ by simp [E]
    have hc1 : (fun y ↦ E (y, t) 1) = fun _ ↦ (0 : ℝ) := funext fun y ↦ by simp [E]
    have hc2 : (fun y ↦ E (y, t) 2) = fun _ ↦ (0 : ℝ) := funext fun y ↦ by simp [E]
    have h01 : partialDeriv3 1 (fun y ↦ E (y, t) 0) x = 1 := by
      rw [partialDeriv3_apply, hc0, (hproj.fun_sub (hasFDerivAt_const t x)).fderiv]
      simp [EuclideanSpace.proj]
    have h02 : partialDeriv3 2 (fun y ↦ E (y, t) 0) x = 0 := by
      rw [partialDeriv3_apply, hc0, (hproj.fun_sub (hasFDerivAt_const t x)).fderiv]
      simp [EuclideanSpace.proj]
    have he0 : classicalCurl3 (fun y ↦ E (y, t)) x 0 =
        (-EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 := by
      rw [classicalCurl3_apply_zero, hc2, hc1, hz, hz]; simp
    have he1 : classicalCurl3 (fun y ↦ E (y, t)) x 1 =
        (-EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 1 := by
      rw [classicalCurl3_apply_one, h02, hc2, hz]; simp
    have he2 : classicalCurl3 (fun y ↦ E (y, t)) x 2 =
        (-EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 := by
      rw [classicalCurl3_apply_two, hc1, hz, h01]; simp
    ext j; fin_cases j <;> assumption
  have hcurlH : classicalCurl3 (fun y ↦ H (y, t)) x = -EuclideanSpace.single (0 : Fin 3) 1 := by
    have hc0 : (fun y ↦ H (y, t) 0) = fun _ ↦ (0 : ℝ) := funext fun y ↦ by simp [H]
    have hc1 : (fun y ↦ H (y, t) 1) = fun _ ↦ (0 : ℝ) := funext fun y ↦ by simp [H]
    have hc2 : (fun y ↦ H (y, t) 2) = fun y ↦ t - y (1 : Fin 3) := funext fun y ↦ by simp [H]
    have h20 : partialDeriv3 0 (fun y ↦ H (y, t) 2) x = 0 := by
      rw [partialDeriv3_apply, hc2, ((hasFDerivAt_const t x).fun_sub hproj).fderiv]
      simp [EuclideanSpace.proj]
    have h21 : partialDeriv3 1 (fun y ↦ H (y, t) 2) x = -1 := by
      rw [partialDeriv3_apply, hc2, ((hasFDerivAt_const t x).fun_sub hproj).fderiv]
      simp [EuclideanSpace.proj]
    have hh0 : classicalCurl3 (fun y ↦ H (y, t)) x 0 =
        (-EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 := by
      rw [classicalCurl3_apply_zero, hc1, hz, h21]; simp
    have hh1 : classicalCurl3 (fun y ↦ H (y, t)) x 1 =
        (-EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 1 := by
      rw [classicalCurl3_apply_one, hc0, hz, h20]; simp
    have hh2 : classicalCurl3 (fun y ↦ H (y, t)) x 2 =
        (-EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 2 := by
      rw [classicalCurl3_apply_two, hc1, hc0, hz, hz]; simp
    ext j; fin_cases j <;> assumption
  refine ⟨hHt.differentiableAt, hEt.differentiableAt, hEx.differentiableAt,
    hHx.differentiableAt, ?_, ?_⟩
  · rw [hHt.deriv, hcurlE]; simp
  · rw [hEt.deriv, hcurlH]; simp

end ContinuousMaxwell

/-! ### 3. Material parameters, upwind and adjoint numerical fluxes, and boundary states -/

section NumericalFluxes

/-- Electromagnetic wave impedance `Z = √(μ / ε)`. -/
@[expose] noncomputable def impedance (μ ε : ℝ) : ℝ := Real.sqrt (μ / ε)
/-- Electromagnetic wave conductance `Y = √(ε / μ)`. -/
@[expose] noncomputable def conductance (μ ε : ℝ) : ℝ := Real.sqrt (ε / μ)
theorem impedance_pos {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) : 0 < impedance μ ε :=
  Real.sqrt_pos.mpr (div_pos hμ hε)
theorem conductance_pos {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) : 0 < conductance μ ε :=
  Real.sqrt_pos.mpr (div_pos hε hμ)
theorem conductance_mul_impedance {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) :
    conductance μ ε * impedance μ ε = 1 := by
  rw [conductance, impedance, ← Real.sqrt_mul (div_pos hε hμ).le,
    div_mul_div_cancel₀ hμ.ne', div_self hε.ne', Real.sqrt_one]
/-- Trace difference `[u] = u⁻ - u⁺`. -/
@[expose] def jumpDiff {V : Type*} [Sub V] (uMinus uPlus : V) : V := uMinus - uPlus
@[simp, grind =] theorem jumpDiff_apply {V : Type*} [Sub V] (uMinus uPlus : V) :
    jumpDiff uMinus uPlus = uMinus - uPlus := rfl
/-- Arithmetic face mean `{{u}} = (u⁻ + u⁺) / 2`. -/
@[expose] noncomputable def faceMean {V : Type*} [Add V] [SMul ℝ V] (uMinus uPlus : V) : V :=
  (1 / 2 : ℝ) • (uMinus + uPlus)
@[simp, grind =] theorem faceMean_apply {V : Type*} [Add V] [SMul ℝ V] (uMinus uPlus : V) :
    faceMean uMinus uPlus = (1 / 2 : ℝ) • (uMinus + uPlus) := rfl
theorem faceMean_real_eq (a b : ℝ) : faceMean a b = (a + b) / 2 := by simp [faceMean_apply]; ring
/-- Maxwell upwind electric numerical flux `n⁻ × (E* - E⁻)` (Eq. (37)). -/
@[expose] noncomputable def maxwellFluxE (n : EuclideanSpace ℝ (Fin 3)) (YMinus YPlus : ℝ)
    (HMinus HPlus EMinus EPlus : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  -(1 / (2 * faceMean YMinus YPlus)) •
    cross3 n (YPlus • jumpDiff EMinus EPlus + cross3 n (jumpDiff HMinus HPlus))
theorem maxwellFluxE_def (n : EuclideanSpace ℝ (Fin 3)) (YMinus YPlus : ℝ)
    (HMinus HPlus EMinus EPlus : EuclideanSpace ℝ (Fin 3)) :
    maxwellFluxE n YMinus YPlus HMinus HPlus EMinus EPlus =
      -(1 / (2 * faceMean YMinus YPlus)) •
        cross3 n (YPlus • jumpDiff EMinus EPlus + cross3 n (jumpDiff HMinus HPlus)) := rfl
/-- Maxwell upwind magnetic numerical flux `n⁻ × (H* - H⁻)` (Eq. (37)). -/
@[expose] noncomputable def maxwellFluxH (n : EuclideanSpace ℝ (Fin 3)) (ZMinus ZPlus : ℝ)
    (HMinus HPlus EMinus EPlus : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  -(1 / (2 * faceMean ZMinus ZPlus)) •
    cross3 n (ZPlus • jumpDiff HMinus HPlus - cross3 n (jumpDiff EMinus EPlus))
theorem maxwellFluxH_def (n : EuclideanSpace ℝ (Fin 3)) (ZMinus ZPlus : ℝ)
    (HMinus HPlus EMinus EPlus : EuclideanSpace ℝ (Fin 3)) :
    maxwellFluxH n ZMinus ZPlus HMinus HPlus EMinus EPlus =
      -(1 / (2 * faceMean ZMinus ZPlus)) •
        cross3 n (ZPlus • jumpDiff HMinus HPlus - cross3 n (jumpDiff EMinus EPlus)) := rfl
/-- Maxwell Riemann-state electric trace `E*`. -/
@[expose] noncomputable def maxwellStateEStar (n : EuclideanSpace ℝ (Fin 3)) (YMinus YPlus : ℝ)
    (HMinus HPlus EMinus EPlus : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (1 / faceMean YMinus YPlus) • faceMean (YMinus • EMinus) (YPlus • EPlus) -
    (1 / (2 * faceMean YMinus YPlus)) • cross3 n (jumpDiff HMinus HPlus)
/-- Maxwell Riemann-state magnetic trace `H*`. -/
@[expose] noncomputable def maxwellStateHStar (n : EuclideanSpace ℝ (Fin 3)) (ZMinus ZPlus : ℝ)
    (HMinus HPlus EMinus EPlus : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (1 / faceMean ZMinus ZPlus) • faceMean (ZMinus • HMinus) (ZPlus • HPlus) +
    (1 / (2 * faceMean ZMinus ZPlus)) • cross3 n (jumpDiff EMinus EPlus)
theorem cross3_maxwellStateEStar_sub (n : EuclideanSpace ℝ (Fin 3)) {YMinus YPlus : ℝ}
    (hY : YMinus + YPlus ≠ 0) (HMinus HPlus EMinus EPlus : EuclideanSpace ℝ (Fin 3)) :
    cross3 n (maxwellStateEStar n YMinus YPlus HMinus HPlus EMinus EPlus - EMinus) =
      maxwellFluxE n YMinus YPlus HMinus HPlus EMinus EPlus := by
  have hdiff : maxwellStateEStar n YMinus YPlus HMinus HPlus EMinus EPlus - EMinus =
      -(1 / (2 * faceMean YMinus YPlus)) •
        (YPlus • jumpDiff EMinus EPlus + cross3 n (jumpDiff HMinus HPlus)) := by
    ext j; simp only [maxwellStateEStar, faceMean_apply, jumpDiff_apply, PiLp.sub_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hY]; ring
  rw [hdiff, cross3_smul_right, maxwellFluxE]
theorem cross3_maxwellStateHStar_sub (n : EuclideanSpace ℝ (Fin 3)) {ZMinus ZPlus : ℝ}
    (hZ : ZMinus + ZPlus ≠ 0) (HMinus HPlus EMinus EPlus : EuclideanSpace ℝ (Fin 3)) :
    cross3 n (maxwellStateHStar n ZMinus ZPlus HMinus HPlus EMinus EPlus - HMinus) =
      maxwellFluxH n ZMinus ZPlus HMinus HPlus EMinus EPlus := by
  have hdiff : maxwellStateHStar n ZMinus ZPlus HMinus HPlus EMinus EPlus - HMinus =
      -(1 / (2 * faceMean ZMinus ZPlus)) •
        (ZPlus • jumpDiff HMinus HPlus - cross3 n (jumpDiff EMinus EPlus)) := by
    ext j; simp only [maxwellStateHStar, faceMean_apply, jumpDiff_apply, PiLp.sub_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hZ]; ring
  rw [hdiff, cross3_smul_right, maxwellFluxH]
/-- Maxwell downwind adjoint electric flux `F*` (Eq. (42)). -/
@[expose] noncomputable def maxwellAdjFluxF (n : EuclideanSpace ℝ (Fin 3)) (YMinus YPlus : ℝ)
    (GMinus GPlus FMinus FPlus : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (1 / faceMean YMinus YPlus) • faceMean (YMinus • FMinus) (YPlus • FPlus) +
    (1 / (2 * faceMean YMinus YPlus)) • cross3 n (jumpDiff GMinus GPlus)
theorem maxwellAdjFluxF_def (n : EuclideanSpace ℝ (Fin 3)) (YMinus YPlus : ℝ)
    (GMinus GPlus FMinus FPlus : EuclideanSpace ℝ (Fin 3)) :
    maxwellAdjFluxF n YMinus YPlus GMinus GPlus FMinus FPlus =
      (1 / faceMean YMinus YPlus) • faceMean (YMinus • FMinus) (YPlus • FPlus) +
        (1 / (2 * faceMean YMinus YPlus)) • cross3 n (jumpDiff GMinus GPlus) := rfl
/-- Maxwell downwind adjoint magnetic flux `G*` (Eq. (42)). -/
@[expose] noncomputable def maxwellAdjFluxG (n : EuclideanSpace ℝ (Fin 3)) (ZMinus ZPlus : ℝ)
    (GMinus GPlus FMinus FPlus : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (1 / faceMean ZMinus ZPlus) • faceMean (ZMinus • GMinus) (ZPlus • GPlus) -
    (1 / (2 * faceMean ZMinus ZPlus)) • cross3 n (jumpDiff FMinus FPlus)
theorem maxwellAdjFluxG_def (n : EuclideanSpace ℝ (Fin 3)) (ZMinus ZPlus : ℝ)
    (GMinus GPlus FMinus FPlus : EuclideanSpace ℝ (Fin 3)) :
    maxwellAdjFluxG n ZMinus ZPlus GMinus GPlus FMinus FPlus =
      (1 / faceMean ZMinus ZPlus) • faceMean (ZMinus • GMinus) (ZPlus • GPlus) -
        (1 / (2 * faceMean ZMinus ZPlus)) • cross3 n (jumpDiff FMinus FPlus) := rfl
theorem maxwellAdjFluxF_swap (n : EuclideanSpace ℝ (Fin 3)) (YMinus YPlus : ℝ)
    (GMinus GPlus FMinus FPlus : EuclideanSpace ℝ (Fin 3)) :
    maxwellAdjFluxF (-n) YPlus YMinus GPlus GMinus FPlus FMinus =
      maxwellAdjFluxF n YMinus YPlus GMinus GPlus FMinus FPlus := by
  have hG : cross3 (-n) (jumpDiff GPlus GMinus) = cross3 n (jumpDiff GMinus GPlus) := by
    rw [show jumpDiff GPlus GMinus = -jumpDiff GMinus GPlus from by simp [jumpDiff_apply, neg_sub],
      cross3_neg_left, cross3_neg_right, neg_neg]
  simp only [maxwellAdjFluxF, faceMean_apply, hG, add_comm]
theorem maxwellAdjFluxG_swap (n : EuclideanSpace ℝ (Fin 3)) (ZMinus ZPlus : ℝ)
    (GMinus GPlus FMinus FPlus : EuclideanSpace ℝ (Fin 3)) :
    maxwellAdjFluxG (-n) ZPlus ZMinus GPlus GMinus FPlus FMinus =
      maxwellAdjFluxG n ZMinus ZPlus GMinus GPlus FMinus FPlus := by
  have hF : cross3 (-n) (jumpDiff FPlus FMinus) = cross3 n (jumpDiff FMinus FPlus) := by
    rw [show jumpDiff FPlus FMinus = -jumpDiff FMinus FPlus from by simp [jumpDiff_apply, neg_sub],
      cross3_neg_left, cross3_neg_right, neg_neg]
  simp only [maxwellAdjFluxG, faceMean_apply, hF, add_comm]
/-- Algebraic rewrite of the downwind adjoint numerical fluxes (Eq. (43), lines 1630–1637) into
strong-form jump differences matching Eq. (37) with reversed characteristic sign. -/
theorem maxwell_adjFlux_diff_eq (n : EuclideanSpace ℝ (Fin 3)) {YMinus YPlus ZMinus ZPlus : ℝ}
    (hY : YMinus + YPlus ≠ 0) (hZ : ZMinus + ZPlus ≠ 0)
    (GMinus GPlus FMinus FPlus : EuclideanSpace ℝ (Fin 3)) :
    cross3 n (maxwellAdjFluxF n YMinus YPlus GMinus GPlus FMinus FPlus - FMinus) =
      -(1 / (2 * faceMean YMinus YPlus)) •
        cross3 n (YPlus • jumpDiff FMinus FPlus - cross3 n (jumpDiff GMinus GPlus)) ∧
    cross3 n (maxwellAdjFluxG n ZMinus ZPlus GMinus GPlus FMinus FPlus - GMinus) =
      -(1 / (2 * faceMean ZMinus ZPlus)) •
        cross3 n (ZPlus • jumpDiff GMinus GPlus + cross3 n (jumpDiff FMinus FPlus)) := by
  constructor
  · have hdiff : maxwellAdjFluxF n YMinus YPlus GMinus GPlus FMinus FPlus - FMinus =
        -(1 / (2 * faceMean YMinus YPlus)) •
          (YPlus • jumpDiff FMinus FPlus - cross3 n (jumpDiff GMinus GPlus)) := by
      ext j; simp only [maxwellAdjFluxF, faceMean_apply, jumpDiff_apply, PiLp.sub_apply,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hY]; ring
    rw [hdiff, cross3_smul_right]
  · have hdiff : maxwellAdjFluxG n ZMinus ZPlus GMinus GPlus FMinus FPlus - GMinus =
        -(1 / (2 * faceMean ZMinus ZPlus)) •
          (ZPlus • jumpDiff GMinus GPlus + cross3 n (jumpDiff FMinus FPlus)) := by
      ext j; simp only [maxwellAdjFluxG, faceMean_apply, jumpDiff_apply, PiLp.sub_apply,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hZ]; ring
    rw [hdiff, cross3_smul_right]

/-- Exterior magnetic ghost state `H⁺ = -H⁻ + 2 J_s` on `∂Ω` (Eq. (38a)). -/
@[expose] def maxwellBoundaryHPlus (HMinus Js : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := -HMinus + (2 : ℝ) • Js
theorem maxwellBoundaryHPlus_def (HMinus Js : EuclideanSpace ℝ (Fin 3)) :
    maxwellBoundaryHPlus HMinus Js = -HMinus + (2 : ℝ) • Js := rfl
/-- Exterior electric ghost state `E⁺ = E⁻` on `∂Ω` (Eq. (38b)). -/
@[expose] def maxwellBoundaryEPlus (EMinus : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := EMinus
theorem maxwellBoundaryEPlus_def (EMinus : EuclideanSpace ℝ (Fin 3)) :
    maxwellBoundaryEPlus EMinus = EMinus := rfl
/-- Tangential-projected exterior magnetic ghost state `-H⁻ + 2 (n × J_s)` enforcing
`n × H⁻ = -J_s` for tangential `J_s`. -/
@[expose] def maxwellBoundaryHPlusRepaired (n HMinus Js : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := -HMinus + (2 : ℝ) • cross3 n Js
/-- Exterior adjoint magnetic ghost state `G⁺ = -G⁻` on `∂Ω` (line 1621). -/
@[expose] def maxwellAdjBoundaryGPlus (GMinus : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := -GMinus
/-- Exterior adjoint electric ghost state `F⁺ = F⁻` on `∂Ω` (line 1621). -/
@[expose] def maxwellAdjBoundaryFPlus (FMinus : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := FMinus
/-- Boundary adjoint sensitivity kernel `n × F⁻ + Y⁻¹ (n × (n × G⁻))` (Eq. (44b), matching the
printed ghost state `H⁺ = -H⁻ + 2 J_s`). -/
@[expose] noncomputable def maxwellBoundaryGrad (n : EuclideanSpace ℝ (Fin 3)) (Y : ℝ)
    (GMinus FMinus : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  cross3 n FMinus + (1 / Y) • cross3 n (cross3 n GMinus)
/-- Companion repaired boundary adjoint sensitivity kernel
`g_repaired = -n × (n × F⁻) + Y⁻¹ (n × G⁻)` obtained by differentiating the repaired ghost state
`H⁺ = -H⁻ + 2 (n × J_s)` (rotation of `maxwellBoundaryGrad` by `-n ×`). -/
@[expose] noncomputable def maxwellBoundaryGradRepaired (n : EuclideanSpace ℝ (Fin 3)) (Y : ℝ)
    (GMinus FMinus : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  -cross3 n (cross3 n FMinus) + (1 / Y) • cross3 n GMinus

end NumericalFluxes

/-! ### 4. Interior-face and boundary-face adjoint duality and boundary consistency -/

section FaceDuality

/-- Single-sided strong-form DG boundary flux pairing `-⟨fluxE, G⁻⟩ + ⟨fluxH, F⁻⟩`. -/
@[expose] noncomputable def maxwellFaceStrongTerm (n : EuclideanSpace ℝ (Fin 3))
    (YMinus YPlus ZMinus ZPlus : ℝ)
    (HMinus HPlus EMinus EPlus GMinus FMinus : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -⟪maxwellFluxE n YMinus YPlus HMinus HPlus EMinus EPlus, GMinus⟫_ℝ +
    ⟪maxwellFluxH n ZMinus ZPlus HMinus HPlus EMinus EPlus, FMinus⟫_ℝ
theorem maxwellFaceStrongTerm_def (n : EuclideanSpace ℝ (Fin 3))
    (YMinus YPlus ZMinus ZPlus : ℝ)
    (HMinus HPlus EMinus EPlus GMinus FMinus : EuclideanSpace ℝ (Fin 3)) :
    maxwellFaceStrongTerm n YMinus YPlus ZMinus ZPlus HMinus HPlus EMinus EPlus GMinus FMinus =
      -⟪maxwellFluxE n YMinus YPlus HMinus HPlus EMinus EPlus, GMinus⟫_ℝ +
        ⟪maxwellFluxH n ZMinus ZPlus HMinus HPlus EMinus EPlus, FMinus⟫_ℝ := rfl
private lemma impedance_ratios {YL YR ZL ZR : ℝ} (hYLZ : YL * ZL = 1) (hYRZ : YR * ZR = 1)
    (hY : YL + YR ≠ 0) :
    ZL + ZR ≠ 0 ∧ ZR / (ZL + ZR) = YL / (YL + YR) ∧ ZL / (ZL + ZR) = YR / (YL + YR) := by
  have hYL0 := left_ne_zero_of_mul_eq_one hYLZ; have hYR0 := left_ne_zero_of_mul_eq_one hYRZ
  have hZ_eq : ZL = 1 / YL := eq_one_div_of_mul_eq_one_right hYLZ
  have hR_eq : ZR = 1 / YR := eq_one_div_of_mul_eq_one_right hYRZ
  have hZ : ZL + ZR ≠ 0 := by
    rw [show ZL + ZR = (YL + YR) / (YL * YR) by rw [hZ_eq, hR_eq]; field_simp [hYL0, hYR0]; ring]
    exact div_ne_zero hY (mul_ne_zero hYL0 hYR0)
  have h1Z : 1 / YL + 1 / YR ≠ 0 := hZ_eq ▸ hR_eq ▸ hZ
  refine ⟨hZ, ?_, ?_⟩ <;> · rw [hZ_eq, hR_eq, div_eq_div_iff h1Z hY]; field_simp [hYL0, hYR0]; ring
private lemma cross3_neg_swap_diff (n a b : EuclideanSpace ℝ (Fin 3)) :
    cross3 (-n) (b - a) = cross3 n (a - b) := by
  rw [cross3_neg_left, show b - a = -(a - b) from by abel, cross3_neg_right, neg_neg]
private lemma cross3_double_neg_swap_diff (n a b : EuclideanSpace ℝ (Fin 3)) :
    cross3 (-n) (cross3 (-n) (b - a)) = -cross3 n (cross3 n (a - b)) := by
  ext j; fin_cases j <;> simp <;> ring
private lemma interior_E_flux_pair (n : EuclideanSpace ℝ (Fin 3)) (YL YR : ℝ)
    (HL HR EL ER gL gR : EuclideanSpace ℝ (Fin 3)) :
    -⟪maxwellFluxE n YL YR HL HR EL ER, gL⟫_ℝ + -⟪maxwellFluxE (-n) YR YL HR HL ER EL, gR⟫_ℝ =
      (1 / (YL + YR)) * (-(YR * ⟪EL - ER, cross3 n gL⟫_ℝ + YL * ⟪EL - ER, cross3 n gR⟫_ℝ) +
        ⟪HL - HR, cross3 n (cross3 n (gL - gR))⟫_ℝ) := by
  have h2YL : 2 * faceMean YL YR = YL + YR := by rw [faceMean_real_eq]; ring
  have h2YR : 2 * faceMean YR YL = YL + YR := by rw [faceMean_real_eq]; ring
  have hL : -⟪maxwellFluxE n YL YR HL HR EL ER, gL⟫_ℝ = (1 / (YL + YR)) *
      (-(YR * ⟪EL - ER, cross3 n gL⟫_ℝ) + ⟪cross3 n (cross3 n (HL - HR)), gL⟫_ℝ) := by
    rw [maxwellFluxE, jumpDiff_apply, jumpDiff_apply, h2YL, cross3_add_right, cross3_smul_right,
      inner_smul_left, inner_add_left, inner_smul_left, inner_cross3_eq_neg]
    simp only [starRingEnd_apply, star_trivial]; ring
  have hR : -⟪maxwellFluxE (-n) YR YL HR HL ER EL, gR⟫_ℝ = (1 / (YL + YR)) *
      (-(YL * ⟪EL - ER, cross3 n gR⟫_ℝ) - ⟪cross3 n (cross3 n (HL - HR)), gR⟫_ℝ) := by
    rw [maxwellFluxE, jumpDiff_apply, jumpDiff_apply, h2YR, cross3_add_right, cross3_smul_right,
      cross3_neg_swap_diff, cross3_double_neg_swap_diff, inner_smul_left, inner_add_left,
      inner_neg_left, inner_smul_left, inner_cross3_eq_neg]
    simp only [starRingEnd_apply, star_trivial]; ring
  have hs : ⟪cross3 n (cross3 n (HL - HR)), gL⟫_ℝ - ⟪cross3 n (cross3 n (HL - HR)), gR⟫_ℝ =
      ⟪HL - HR, cross3 n (cross3 n (gL - gR))⟫_ℝ := by
    rw [← inner_sub_right, cross3_double_symm, cross3_sub_right, cross3_sub_right]
  rw [hL, hR]; linarith [congrArg ((1 / (YL + YR)) * ·) hs]
private lemma interior_H_flux_pair (n : EuclideanSpace ℝ (Fin 3)) (ZL ZR : ℝ)
    (HL HR EL ER fL fR : EuclideanSpace ℝ (Fin 3)) :
    ⟪maxwellFluxH n ZL ZR HL HR EL ER, fL⟫_ℝ + ⟪maxwellFluxH (-n) ZR ZL HR HL ER EL, fR⟫_ℝ =
      (1 / (ZL + ZR)) * ((ZR * ⟪HL - HR, cross3 n fL⟫_ℝ + ZL * ⟪HL - HR, cross3 n fR⟫_ℝ) +
        ⟪EL - ER, cross3 n (cross3 n (fL - fR))⟫_ℝ) := by
  have h2ZL : 2 * faceMean ZL ZR = ZL + ZR := by rw [faceMean_real_eq]; ring
  have h2ZR : 2 * faceMean ZR ZL = ZL + ZR := by rw [faceMean_real_eq]; ring
  have hL : ⟪maxwellFluxH n ZL ZR HL HR EL ER, fL⟫_ℝ = (1 / (ZL + ZR)) *
      (ZR * ⟪HL - HR, cross3 n fL⟫_ℝ + ⟪cross3 n (cross3 n (EL - ER)), fL⟫_ℝ) := by
    rw [maxwellFluxH, jumpDiff_apply, jumpDiff_apply, h2ZL, cross3_sub_right, cross3_smul_right,
      inner_smul_left, inner_sub_left, inner_smul_left, inner_cross3_eq_neg]
    simp only [starRingEnd_apply, star_trivial]; ring
  have hR : ⟪maxwellFluxH (-n) ZR ZL HR HL ER EL, fR⟫_ℝ = (1 / (ZL + ZR)) *
      (ZL * ⟪HL - HR, cross3 n fR⟫_ℝ - ⟪cross3 n (cross3 n (EL - ER)), fR⟫_ℝ) := by
    rw [maxwellFluxH, jumpDiff_apply, jumpDiff_apply, h2ZR, cross3_sub_right, cross3_smul_right,
      cross3_neg_swap_diff, cross3_double_neg_swap_diff, sub_neg_eq_add, inner_smul_left,
      inner_add_left, inner_smul_left, inner_cross3_eq_neg]
    simp only [starRingEnd_apply, star_trivial]; ring
  have hs : ⟪cross3 n (cross3 n (EL - ER)), fL⟫_ℝ - ⟪cross3 n (cross3 n (EL - ER)), fR⟫_ℝ =
      ⟪EL - ER, cross3 n (cross3 n (fL - fR))⟫_ℝ := by
    rw [← inner_sub_right, cross3_double_symm, cross3_sub_right, cross3_sub_right]
  rw [hL, hR]; linarith [congrArg ((1 / (ZL + ZR)) * ·) hs]
theorem maxwell_interior_face_duality (n : EuclideanSpace ℝ (Fin 3))
    {YL YR ZL ZR : ℝ} (hYLZ : YL * ZL = 1) (hYRZ : YR * ZR = 1) (hY : YL + YR ≠ 0)
    (HLeft HRight ELeft ERight GLeft GRight FLeft FRight : EuclideanSpace ℝ (Fin 3)) :
    maxwellFaceStrongTerm n YL YR ZL ZR HLeft HRight ELeft ERight GLeft FLeft +
        maxwellFaceStrongTerm (-n) YR YL ZR ZL HRight HLeft ERight ELeft GRight FRight =
      ⟪cross3 n (maxwellAdjFluxF n YL YR GLeft GRight FLeft FRight), HLeft⟫_ℝ +
        ⟪cross3 (-n) (maxwellAdjFluxF (-n) YR YL GRight GLeft FRight FLeft), HRight⟫_ℝ -
        ⟪cross3 n (maxwellAdjFluxG n ZL ZR GLeft GRight FLeft FRight), ELeft⟫_ℝ -
        ⟪cross3 (-n) (maxwellAdjFluxG (-n) ZR ZL GRight GLeft FRight FLeft), ERight⟫_ℝ := by
  obtain ⟨hZ, hZR_div, hZL_div⟩ := impedance_ratios hYLZ hYRZ hY
  have h2YL : 2 * faceMean YL YR = YL + YR := by rw [faceMean_real_eq]; ring
  have h2ZL : 2 * faceMean ZL ZR = ZL + ZR := by rw [faceMean_real_eq]; ring
  rw [maxwellAdjFluxF_swap n YL YR GLeft GRight FLeft FRight,
    maxwellAdjFluxG_swap n ZL ZR GLeft GRight FLeft FRight]
  have hRF : ⟪cross3 n (maxwellAdjFluxF n YL YR GLeft GRight FLeft FRight), HLeft⟫_ℝ +
      ⟪cross3 (-n) (maxwellAdjFluxF n YL YR GLeft GRight FLeft FRight), HRight⟫_ℝ =
      (1 / (YL + YR)) * (YL * ⟪HLeft - HRight, cross3 n FLeft⟫_ℝ +
        YR * ⟪HLeft - HRight, cross3 n FRight⟫_ℝ +
        ⟪HLeft - HRight, cross3 n (cross3 n (GLeft - GRight))⟫_ℝ) := by
    rw [cross3_neg_left, inner_neg_left, ← sub_eq_add_neg, ← inner_sub_right, real_inner_comm,
      maxwellAdjFluxF, h2YL, faceMean_real_eq, faceMean_apply, jumpDiff_apply,
      show (1 / ((YL + YR) / 2)) • ((1 / 2 : ℝ) • (YL • FLeft + YR • FRight)) =
        (1 / (YL + YR)) • (YL • FLeft + YR • FRight) by rw [smul_smul]; congr 1; field_simp [hY],
      cross3_add_right, cross3_smul_right, cross3_add_right, cross3_smul_right, cross3_smul_right,
      cross3_smul_right, inner_add_right, inner_smul_right, inner_add_right,
      inner_smul_right, inner_smul_right, inner_smul_right]; ring
  have hRG : ⟪cross3 n (maxwellAdjFluxG n ZL ZR GLeft GRight FLeft FRight), ELeft⟫_ℝ +
      ⟪cross3 (-n) (maxwellAdjFluxG n ZL ZR GLeft GRight FLeft FRight), ERight⟫_ℝ =
      (1 / (ZL + ZR)) * (ZL * ⟪ELeft - ERight, cross3 n GLeft⟫_ℝ +
        ZR * ⟪ELeft - ERight, cross3 n GRight⟫_ℝ -
        ⟪ELeft - ERight, cross3 n (cross3 n (FLeft - FRight))⟫_ℝ) := by
    rw [cross3_neg_left, inner_neg_left, ← sub_eq_add_neg, ← inner_sub_right, real_inner_comm,
      maxwellAdjFluxG, h2ZL, faceMean_real_eq, faceMean_apply, jumpDiff_apply,
      show (1 / ((ZL + ZR) / 2)) • ((1 / 2 : ℝ) • (ZL • GLeft + ZR • GRight)) =
        (1 / (ZL + ZR)) • (ZL • GLeft + ZR • GRight) by rw [smul_smul]; congr 1; field_simp [hZ],
      cross3_sub_right, cross3_smul_right, cross3_add_right, cross3_smul_right, cross3_smul_right,
      cross3_smul_right, inner_sub_right, inner_smul_right, inner_add_right,
      inner_smul_right, inner_smul_right, inner_smul_right]; ring
  have hbE : (1 / (YL + YR)) * -(YR * ⟪ELeft - ERight, cross3 n GLeft⟫_ℝ +
      YL * ⟪ELeft - ERight, cross3 n GRight⟫_ℝ) = -((1 / (ZL + ZR)) *
        (ZL * ⟪ELeft - ERight, cross3 n GLeft⟫_ℝ +
          ZR * ⟪ELeft - ERight, cross3 n GRight⟫_ℝ)) := by
    rw [show (1 / (YL + YR)) * -(YR * ⟪ELeft - ERight, cross3 n GLeft⟫_ℝ +
        YL * ⟪ELeft - ERight, cross3 n GRight⟫_ℝ) = -(YR / (YL + YR)) *
        ⟪ELeft - ERight, cross3 n GLeft⟫_ℝ - (YL / (YL + YR)) *
        ⟪ELeft - ERight, cross3 n GRight⟫_ℝ by ring, ← hZL_div, ← hZR_div]; ring
  have hbH : (1 / (ZL + ZR)) * (ZR * ⟪HLeft - HRight, cross3 n FLeft⟫_ℝ +
      ZL * ⟪HLeft - HRight, cross3 n FRight⟫_ℝ) = (1 / (YL + YR)) *
        (YL * ⟪HLeft - HRight, cross3 n FLeft⟫_ℝ + YR * ⟪HLeft - HRight, cross3 n FRight⟫_ℝ) := by
    rw [show (1 / (ZL + ZR)) * (ZR * ⟪HLeft - HRight, cross3 n FLeft⟫_ℝ +
        ZL * ⟪HLeft - HRight, cross3 n FRight⟫_ℝ) = (ZR / (ZL + ZR)) *
        ⟪HLeft - HRight, cross3 n FLeft⟫_ℝ + (ZL / (ZL + ZR)) *
        ⟪HLeft - HRight, cross3 n FRight⟫_ℝ by ring, hZR_div, hZL_div]; ring
  have hE := interior_E_flux_pair n YL YR HLeft HRight ELeft ERight GLeft GRight
  have hH := interior_H_flux_pair n ZL ZR HLeft HRight ELeft ERight FLeft FRight
  simp only [maxwellFaceStrongTerm]; rw [sub_sub, hRF, hRG]; linarith
theorem maxwellAdjFluxF_boundary (n : EuclideanSpace ℝ (Fin 3)) {Y : ℝ} (hY : Y ≠ 0)
    (GMinus FMinus : EuclideanSpace ℝ (Fin 3)) :
    maxwellAdjFluxF n Y Y GMinus (maxwellAdjBoundaryGPlus GMinus)
        FMinus (maxwellAdjBoundaryFPlus FMinus) = FMinus + (1 / Y) • cross3 n GMinus := by
  rw [maxwellAdjFluxF, maxwellAdjBoundaryGPlus, maxwellAdjBoundaryFPlus, jumpDiff_apply,
    sub_neg_eq_add, ← two_smul ℝ GMinus, cross3_smul_right,
    show faceMean Y Y = Y from by rw [faceMean_real_eq]; ring,
    show faceMean (Y • FMinus) (Y • FMinus) = Y • FMinus from by
      rw [faceMean_apply, ← two_smul ℝ (Y • FMinus), smul_smul]; norm_num,
    smul_smul, smul_smul, show (1 / Y) * Y = 1 from by field_simp [hY], one_smul,
    show (1 / (2 * Y)) * 2 = 1 / Y from by field_simp [hY] ]
@[simp] theorem maxwellAdjFluxG_boundary (n : EuclideanSpace ℝ (Fin 3)) (Z : ℝ)
    (GMinus FMinus : EuclideanSpace ℝ (Fin 3)) :
    maxwellAdjFluxG n Z Z GMinus (maxwellAdjBoundaryGPlus GMinus)
        FMinus (maxwellAdjBoundaryFPlus FMinus) = 0 := by
  rw [maxwellAdjFluxG, maxwellAdjBoundaryGPlus, maxwellAdjBoundaryFPlus, jumpDiff_apply,
    sub_self, cross3_zero_right, smul_zero, sub_zero,
    show faceMean Z Z = Z from by rw [faceMean_real_eq]; ring,
    show faceMean (Z • GMinus) (Z • (-GMinus)) = 0 from by
      rw [faceMean_apply, smul_neg, add_neg_cancel, smul_zero], smul_zero]
private lemma maxwellFlux_boundary_eval (n : EuclideanSpace ℝ (Fin 3)) {Y Z : ℝ}
    (hY : Y ≠ 0) (hZ : Z ≠ 0) (HMinus EMinus ghost : EuclideanSpace ℝ (Fin 3)) :
    maxwellFluxE n Y Y HMinus (-HMinus + (2 : ℝ) • ghost) EMinus
        (maxwellBoundaryEPlus EMinus) = -(1 / Y) • cross3 n (cross3 n (HMinus - ghost)) ∧
    maxwellFluxH n Z Z HMinus (-HMinus + (2 : ℝ) • ghost) EMinus
        (maxwellBoundaryEPlus EMinus) = -cross3 n (HMinus - ghost) := by
  have hdE : jumpDiff EMinus (maxwellBoundaryEPlus EMinus) = 0 := by
    simp [jumpDiff_apply, maxwellBoundaryEPlus]
  have hdH : jumpDiff HMinus (-HMinus + (2 : ℝ) • ghost) = (2 : ℝ) • (HMinus - ghost) := by
    ext j; simp [jumpDiff_apply]; ring
  refine ⟨?_, ?_⟩
  · rw [maxwellFluxE, hdE, hdH, show faceMean Y Y = Y from by rw [faceMean_real_eq]; ring,
      smul_zero, zero_add, cross3_smul_right, cross3_smul_right, smul_smul]
    congr 1; field_simp [hY]
  · rw [maxwellFluxH, hdE, hdH, show faceMean Z Z = Z from by rw [faceMean_real_eq]; ring,
      cross3_zero_right, sub_zero, smul_smul, cross3_smul_right, smul_smul,
      show -(1 / (2 * Z)) * (Z * 2) = (-1 : ℝ) from by field_simp [hZ], neg_one_smul]
theorem maxwell_boundary_face_duality (n : EuclideanSpace ℝ (Fin 3)) {Y Z : ℝ}
    (hYZ : Y * Z = 1) (HMinus EMinus Js GMinus FMinus : EuclideanSpace ℝ (Fin 3)) :
    -maxwellFaceStrongTerm n Y Y Z Z HMinus (maxwellBoundaryHPlus HMinus Js) EMinus
        (maxwellBoundaryEPlus EMinus) GMinus FMinus =
      -⟪cross3 n (maxwellAdjFluxF n Y Y GMinus (maxwellAdjBoundaryGPlus GMinus)
          FMinus (maxwellAdjBoundaryFPlus FMinus)), HMinus⟫_ℝ +
        ⟪cross3 n (maxwellAdjFluxG n Z Z GMinus (maxwellAdjBoundaryGPlus GMinus)
          FMinus (maxwellAdjBoundaryFPlus FMinus)), EMinus⟫_ℝ +
        ⟪maxwellBoundaryGrad n Y GMinus FMinus, Js⟫_ℝ := by
  have hY0 := left_ne_zero_of_mul_eq_one hYZ; have hZ0 := right_ne_zero_of_mul_eq_one hYZ
  obtain ⟨hFE, hFH⟩ := maxwellFlux_boundary_eval n hY0 hZ0 HMinus EMinus Js
  rw [maxwellFaceStrongTerm, maxwellBoundaryHPlus, hFE, hFH, maxwellAdjFluxF_boundary n hY0,
    maxwellAdjFluxG_boundary, cross3_zero_right, inner_zero_left, add_zero]
  simp only [inner_smul_left, inner_neg_left, starRingEnd_apply, star_trivial]
  rw [cross3_double_symm, inner_cross3_eq_neg, cross3_add_right, cross3_smul_right,
    inner_add_left, inner_smul_left, maxwellBoundaryGrad, inner_add_left, inner_smul_left,
    inner_sub_left, inner_sub_left]
  simp only [starRingEnd_apply, star_trivial]
  rw [real_inner_comm HMinus (cross3 n FMinus), real_inner_comm Js (cross3 n FMinus),
    real_inner_comm HMinus (cross3 n (cross3 n GMinus)),
    real_inner_comm Js (cross3 n (cross3 n GMinus))]; ring
theorem maxwellFlux_boundary_eq_zero_iff (n : EuclideanSpace ℝ (Fin 3))
    {Y Z : ℝ} (hY : Y ≠ 0) (hZ : Z ≠ 0) (HMinus EMinus Js : EuclideanSpace ℝ (Fin 3)) :
    (maxwellFluxE n Y Y HMinus (maxwellBoundaryHPlus HMinus Js) EMinus
        (maxwellBoundaryEPlus EMinus) = 0 ∧
      maxwellFluxH n Z Z HMinus (maxwellBoundaryHPlus HMinus Js) EMinus
        (maxwellBoundaryEPlus EMinus) = 0) ↔
      cross3 n HMinus = cross3 n Js := by
  obtain ⟨hFE, hFH⟩ := maxwellFlux_boundary_eval n hY hZ HMinus EMinus Js
  rw [maxwellBoundaryHPlus, hFE, hFH]
  constructor
  · rintro ⟨_, h2⟩; have h0 : cross3 n (HMinus - Js) = 0 := neg_eq_zero.mp h2
    rw [cross3_sub_right, sub_eq_zero] at h0; exact h0
  · intro h; have h0 : cross3 n (HMinus - Js) = 0 := by rw [cross3_sub_right, h, sub_self]
    exact ⟨by rw [h0, cross3_zero_right, smul_zero], by rw [h0, neg_zero]⟩
theorem maxwellFlux_boundary_repaired_eq_zero_iff {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    {Y Z : ℝ} (hY : Y ≠ 0) (hZ : Z ≠ 0)
    (HMinus EMinus Js : EuclideanSpace ℝ (Fin 3)) (hJs : ⟪n, Js⟫_ℝ = 0) :
    (maxwellFluxE n Y Y HMinus (maxwellBoundaryHPlusRepaired n HMinus Js) EMinus
        (maxwellBoundaryEPlus EMinus) = 0 ∧
      maxwellFluxH n Z Z HMinus (maxwellBoundaryHPlusRepaired n HMinus Js) EMinus
        (maxwellBoundaryEPlus EMinus) = 0) ↔
      cross3 n HMinus = -Js := by
  obtain ⟨hFE, hFH⟩ := maxwellFlux_boundary_eval n hY hZ HMinus EMinus (cross3 n Js)
  have hcross_eq : cross3 n (HMinus - cross3 n Js) = cross3 n HMinus + Js := by
    rw [cross3_sub_right, cross3_double_unit hn, hJs, zero_smul, zero_sub, sub_neg_eq_add]
  rw [maxwellBoundaryHPlusRepaired, hFE, hFH, hcross_eq]
  constructor
  · rintro ⟨_, h2⟩; exact eq_neg_of_add_eq_zero_left (neg_eq_zero.mp h2)
  · intro h; have h0 : cross3 n HMinus + Js = 0 := by rw [h, neg_add_cancel]
    exact ⟨by rw [h0, cross3_zero_right, smul_zero], by rw [h0, neg_zero]⟩
theorem maxwell_boundary_ghost_erratum_counterexample :
    let n : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    let HMinus : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
    let EMinus : EuclideanSpace ℝ (Fin 3) := 0
    let Js : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    ‖n‖ = 1 ∧ ⟪n, Js⟫_ℝ = 0 ∧ cross3 n HMinus = -Js ∧
      maxwellFluxH n 1 1 HMinus (maxwellBoundaryHPlus HMinus Js) EMinus
        (maxwellBoundaryEPlus EMinus) ≠ 0 ∧
      (maxwellFluxE n 1 1 HMinus (maxwellBoundaryHPlusRepaired n HMinus Js) EMinus
          (maxwellBoundaryEPlus EMinus) = 0 ∧
        maxwellFluxH n 1 1 HMinus (maxwellBoundaryHPlusRepaired n HMinus Js) EMinus
          (maxwellBoundaryEPlus EMinus) = 0) := by
  intro n HMinus EMinus Js
  have hn : ‖n‖ = 1 := by simp [n]
  have hJs : ⟪n, Js⟫_ℝ = 0 := by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [n, Js]
  have hbcs : cross3 n HMinus = -Js := by ext j; fin_cases j <;> simp [n, HMinus, Js]
  have hneq : maxwellFluxH n 1 1 HMinus (maxwellBoundaryHPlus HMinus Js) EMinus
      (maxwellBoundaryEPlus EMinus) ≠ 0 := by
    intro h0; have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
    simp only [maxwellFluxH, faceMean_apply, jumpDiff_apply, maxwellBoundaryHPlus,
      maxwellBoundaryEPlus, PiLp.smul_apply, smul_eq_mul, PiLp.neg_apply, PiLp.zero_apply,
      cross3_apply_zero, PiLp.sub_apply, PiLp.add_apply, n, HMinus, Js, EMinus] at hc
    norm_num [EuclideanSpace.single] at hc
  exact ⟨hn, hJs, hbcs, hneq,
    (maxwellFlux_boundary_repaired_eq_zero_iff hn one_ne_zero one_ne_zero
      HMinus EMinus Js hJs).mpr hbcs⟩

/-- Companion boundary-face duality for the repaired tangential ghost state
`H⁺ = -H⁻ + 2 (n × J_s)`: on a unit normal `‖n‖ = 1`, the boundary sensitivity kernel is
`maxwellBoundaryGradRepaired n Y GMinus FMinus = -n × (n × F⁻) + (1 / Y) (n × G⁻)`. -/
theorem maxwell_boundary_face_duality_repaired {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1)
    {Y Z : ℝ} (hYZ : Y * Z = 1)
    (HMinus EMinus Js GMinus FMinus : EuclideanSpace ℝ (Fin 3)) :
    -maxwellFaceStrongTerm n Y Y Z Z HMinus (maxwellBoundaryHPlusRepaired n HMinus Js) EMinus
        (maxwellBoundaryEPlus EMinus) GMinus FMinus =
      -⟪cross3 n (maxwellAdjFluxF n Y Y GMinus (maxwellAdjBoundaryGPlus GMinus)
          FMinus (maxwellAdjBoundaryFPlus FMinus)), HMinus⟫_ℝ +
        ⟪cross3 n (maxwellAdjFluxG n Z Z GMinus (maxwellAdjBoundaryGPlus GMinus)
          FMinus (maxwellAdjBoundaryFPlus FMinus)), EMinus⟫_ℝ +
        ⟪maxwellBoundaryGradRepaired n Y GMinus FMinus, Js⟫_ℝ := by
  have hbase := maxwell_boundary_face_duality n hYZ HMinus EMinus (cross3 n Js) GMinus FMinus
  have hgh : maxwellBoundaryHPlusRepaired n HMinus Js =
      maxwellBoundaryHPlus HMinus (cross3 n Js) := rfl
  rw [hgh, hbase]
  congr 1
  have htriple : cross3 n (cross3 n (cross3 n GMinus)) = -cross3 n GMinus := by
    rw [cross3_double_unit hn]
    have hnn : ⟪n, cross3 n GMinus⟫_ℝ = 0 := by
      rw [real_inner_comm, inner_cross3_eq_neg]
      have h0 : cross3 n n = 0 := by ext j; fin_cases j <;> simp <;> ring
      rw [h0, inner_zero_right, neg_zero]
    rw [hnn, zero_smul, zero_sub]
  have hswap : ⟪maxwellBoundaryGrad n Y GMinus FMinus, cross3 n Js⟫_ℝ =
      ⟪-cross3 n (maxwellBoundaryGrad n Y GMinus FMinus), Js⟫_ℝ := by
    rw [inner_neg_left]
    linarith [inner_cross3_eq_neg n (maxwellBoundaryGrad n Y GMinus FMinus) Js]
  rw [hswap]
  congr 1
  rw [maxwellBoundaryGrad, maxwellBoundaryGradRepaired, cross3_add_right, cross3_smul_right,
    htriple, smul_neg, neg_add, neg_neg]

/-- Concrete witness separating the printed Eq. (44b) gradient kernel (`maxwellBoundaryGrad`) from
the repaired ghost-state kernel (`maxwellBoundaryGradRepaired`): at `n = e_z, Y = 1, G = 0,
F = e_x, J_s = e_y`, the printed kernel gives `⟪g, J_s⟫ = 1` whereas the repaired kernel gives
`⟪g_repaired, J_s⟫ = 0`. -/
theorem maxwellBoundaryGradRepaired_ne_maxwellBoundaryGrad_counterexample :
    let n : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    let FMinus : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let Js : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
    ⟪maxwellBoundaryGrad n 1 0 FMinus, Js⟫_ℝ = 1 ∧
      ⟪maxwellBoundaryGradRepaired n 1 0 FMinus, Js⟫_ℝ = 0 ∧
      maxwellBoundaryGradRepaired n 1 0 FMinus ≠ maxwellBoundaryGrad n 1 0 FMinus := by
  intro n FMinus Js
  have h1 : ⟪maxwellBoundaryGrad n 1 0 FMinus, Js⟫_ℝ = 1 := by
    simp [maxwellBoundaryGrad, PiLp.inner_apply, n, FMinus, Js]
  have h2 : ⟪maxwellBoundaryGradRepaired n 1 0 FMinus, Js⟫_ℝ = 0 := by
    simp [maxwellBoundaryGradRepaired, PiLp.inner_apply, n, FMinus, Js]
  refine ⟨h1, h2, fun hEq ↦ ?_⟩
  rw [hEq, h1] at h2; norm_num at h2

end FaceDuality

end Papers.arxiv_1311_6900.Maxwell
