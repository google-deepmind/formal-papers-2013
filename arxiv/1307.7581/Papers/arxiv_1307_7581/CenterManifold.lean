module

public import PaperLib.Dynamics.CenterManifoldReduction.SpectralSplitting
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Center Manifold Reduction for Slow-Fast Variational Layer Equations

Formalization of the layer rescaling, spectral trichotomy, invariance PDEs, trajectory lifting,
and general `O(ε²)` center manifold expansion from Section 4 ("Center manifold reduction",
lines 614–690) — together with center-manifold regularity checks for the damped Duffing force
(Section 4, lines 622–628) and the unsymmetric double-well force (Section 6, lines 895–898) —
of Christoffer R. Heckman and Ira B. Schwartz, *Stochastic switching in slow-fast systems: a large
fluctuation approach* (`arXiv:1307.7581v2`).

## Main declarations

### 5D layer equations, spectral trichotomy, and nonlinearities
* `Papers.arxiv_1307_7581.LayerCenterSpace`, `Papers.arxiv_1307_7581.LayerHyperbolicSpace`:
  center space `Ec := EuclideanSpace ℝ (Fin 3)` (coordinates `(x, λ₁, ε)`) and hyperbolic fast
  space `Eh := EuclideanSpace ℝ (Fin 2)` (shifted coordinates `(y - a * x, λ₂ - λ₁)`).
* `Papers.arxiv_1307_7581.layerVectorField`, `Papers.arxiv_1307_7581.slowVar_iff_layerEq`,
  `Papers.arxiv_1307_7581.layer_duffing_iff`: general 5D layer vector field for `(f, f')`, exact
  equivalence with the 4D slow-time variational ODEs under `t = ε * τ` (`ε ≠ 0`), and
  specialization to the damped Duffing system Eqs. `(32)`–`(36)`.
* `Papers.arxiv_1307_7581.layerCenterCLM`, `Papers.arxiv_1307_7581.layerHyperbolicCLM`,
  `Papers.arxiv_1307_7581.layerStableProj`, `Papers.arxiv_1307_7581.layerCenterNL`,
  `Papers.arxiv_1307_7581.layerHyperbolicNL`, `Papers.arxiv_1307_7581.layerShiftEquiv`,
  `Papers.arxiv_1307_7581.layerShiftEquiv_coupledVectorField`: block-diagonal linear operators,
  shifted nonlinearities, and conjugacy with `Dynamics.coupledVectorField`.
* `Papers.arxiv_1307_7581.isIdempotentElem_layerStableProj`,
  `Papers.arxiv_1307_7581.commute_layerHyperbolicCLM_layerStableProj`,
  `Papers.arxiv_1307_7581.exp_smul_layerCenterCLM`,
  `Papers.arxiv_1307_7581.exp_smul_layerHyperbolicCLM_stable`,
  `Papers.arxiv_1307_7581.exp_smul_layerHyperbolicCLM_unstable`,
  `Papers.arxiv_1307_7581.hasExponentialTrichotomy_layerLinear`: exact semigroup exponentials and
  unconditional `Dynamics.HasExponentialTrichotomy` of the 5D linearized operator.
* `Papers.arxiv_1307_7581.layerCenterNL_zero`, `Papers.arxiv_1307_7581.layerHyperbolicNL_zero`,
  `Papers.arxiv_1307_7581.hasFDerivAt_layerCenterNL_zero`,
  `Papers.arxiv_1307_7581.hasFDerivAt_layerHyperbolicNL_zero`,
  `Papers.arxiv_1307_7581.contDiff_layerCenterNL`,
  `Papers.arxiv_1307_7581.contDiff_layerHyperbolicNL`,
  `Papers.arxiv_1307_7581.duffing_layer_centerManifold_hypotheses`,
  `Papers.arxiv_1307_7581.unsymDuffing_layer_centerManifold_hypotheses`: origin equilibrium, zero
  origin derivative, and `C^∞` regularity verified on both double-well force polynomials.

### Center manifold invariance PDE and trajectory lifting
* `Papers.arxiv_1307_7581.cmResidualH`, `Papers.arxiv_1307_7581.cmResidualK`,
  `Papers.arxiv_1307_7581.cmShiftedGraph`,
  `Papers.arxiv_1307_7581.invarianceDefect_cmShiftedGraph_eq`: partial differential invariance
  residuals, shifted graph map, and exact defect formula for Eqs. `(37)`–`(40)`.
* `Papers.arxiv_1307_7581.invarianceDefect_layer_eq_zero_iff`: exact equivalence between
  `cmResidualH = 0 ∧ cmResidualK = 0` and vanishing `Dynamics.invarianceDefect` of the shifted
  graph `φ (x, λ₁, ε) = (h x λ₁ ε - a * x, k x λ₁ ε - λ₁)`.
* `Papers.arxiv_1307_7581.hasDerivAt_layer_of_cmResidual_eq_zero`: lifting any solution
  `(x, λ₁)` of the reduced 2D system via `(h, k)` to an exact integral curve of the 5D layer
  equations.

### General `O(ε²)` center manifold expansion for `C³` forcing
* `Papers.arxiv_1307_7581.cmH0`, `Papers.arxiv_1307_7581.cmK0`, `Papers.arxiv_1307_7581.cmH1`,
  `Papers.arxiv_1307_7581.cmK1`, `Papers.arxiv_1307_7581.cmH2`, `Papers.arxiv_1307_7581.cmK2`,
  `Papers.arxiv_1307_7581.cmHApprox2`, `Papers.arxiv_1307_7581.cmKApprox2`: explicit closed-form
  `ε`-expansion coefficients through `O(ε²)` for general forcing `f`.
* `Papers.arxiv_1307_7581.cmResidualH_approx2_eq_mul_eps_cube`,
  `Papers.arxiv_1307_7581.cmResidualK_approx2_eq_mul_eps_cube`,
  `Papers.arxiv_1307_7581.cmApprox2_coeff_unique`: exact `ε ^ 3` residual factorization for every
  `C³` force `f`, and coefficient uniqueness of the formal `ε`-series through `O(ε²)`.

## Source correspondence

Read against `article_111513_arxiv.tex` (`arXiv:1307.7581v2`):

* Eqs. `(32)`–`(36)` (Section 4, lines 622–628) and unsymmetric test force
  Eqs. `(44)`–`(45)` (Section 6, lines 895–898):
  `Papers.arxiv_1307_7581.layerVectorField`, `Papers.arxiv_1307_7581.slowVar_iff_layerEq`,
  `Papers.arxiv_1307_7581.layer_duffing_iff`,
  `Papers.arxiv_1307_7581.hasExponentialTrichotomy_layerLinear`,
  `Papers.arxiv_1307_7581.hasFDerivAt_layerCenterNL_zero`,
  `Papers.arxiv_1307_7581.hasFDerivAt_layerHyperbolicNL_zero`,
  `Papers.arxiv_1307_7581.duffing_layer_centerManifold_hypotheses`,
  `Papers.arxiv_1307_7581.unsymDuffing_layer_centerManifold_hypotheses`.
* Eqs. `(37)`–`(40)` (Section 4, lines 642–665):
  `Papers.arxiv_1307_7581.cmResidualH`, `Papers.arxiv_1307_7581.cmResidualK`,
  `Papers.arxiv_1307_7581.invarianceDefect_layer_eq_zero_iff`,
  `Papers.arxiv_1307_7581.hasDerivAt_layer_of_cmResidual_eq_zero`.
* Formal `ε`-series through `O(ε²)` for `C³` forcing `f` (Section 4, lines 667–690):
  `Papers.arxiv_1307_7581.cmHApprox2`, `Papers.arxiv_1307_7581.cmKApprox2`,
  `Papers.arxiv_1307_7581.cmResidualH_approx2_eq_mul_eps_cube`,
  `Papers.arxiv_1307_7581.cmResidualK_approx2_eq_mul_eps_cube`,
  `Papers.arxiv_1307_7581.cmApprox2_coeff_unique`.

## Formalization notes

* In Section 4 (`arXiv:1307.7581v2`, lines 655 and 661), the introductory prose refers to
  Eq. `(39)` (`λ₂ = k`) as resulting from Eq. `(34)` and Eq. `(40)` (`y = h`) as resulting from
  Eq. `(33)`; the PDEs themselves correspond to Eqs. `(33)` and `(34)` respectively, as reflected
  by `Papers.arxiv_1307_7581.cmResidualK` and `Papers.arxiv_1307_7581.cmResidualH`.
-/

@[expose] public section

namespace Papers.arxiv_1307_7581

open Asymptotics ContinuousLinearMap Filter Function NormedSpace Topology
open scoped ContDiff

/-! ### 1. 5D Layer Equations, Coordinate Splitting, and Spectral Trichotomy -/

section LayerEquations

/-- Three-dimensional center coordinate space `Ec = ℝ³` with coordinates `(x, λ₁, ε)`. -/
abbrev LayerCenterSpace : Type := EuclideanSpace ℝ (Fin 3)

/-- Two-dimensional hyperbolic fast space `Eh = ℝ²` in shifted coordinates
`(u_y, u_{λ₂}) = (y - a * x, λ₂ - λ₁)`. -/
abbrev LayerHyperbolicSpace : Type := EuclideanSpace ℝ (Fin 2)

/-- Five-dimensional layer vector field on `(x, λ₁, ε, y, λ₂) : LayerCenterSpace × Eh` for a
general force `f` with derivative `f'`, generalizing Eqs. `(32)`–`(36)`:
`x' = ε (y + λ₁)`, `λ₁' = -ε f'(x) λ₂`, `ε' = 0`, `y' = f(x) - y`, `λ₂' = λ₂ - λ₁`. -/
noncomputable def layerVectorField (f f' : ℝ → ℝ)
    (z : LayerCenterSpace × LayerHyperbolicSpace) : LayerCenterSpace × LayerHyperbolicSpace :=
  (WithLp.toLp 2 ![z.1 2 * (z.2 0 + z.1 1), -z.1 2 * f' (z.1 0) * z.2 1, 0],
    WithLp.toLp 2 ![f (z.1 0) - z.2 0, z.2 1 - z.1 1])

/-- Definitional expansion of `Papers.arxiv_1307_7581.layerVectorField`. -/
lemma layerVectorField_def (f f' : ℝ → ℝ) (z : LayerCenterSpace × LayerHyperbolicSpace) :
    layerVectorField f f' z =
      (WithLp.toLp 2 ![z.1 2 * (z.2 0 + z.1 1), -z.1 2 * f' (z.1 0) * z.2 1, 0],
        WithLp.toLp 2 ![f (z.1 0) - z.2 0, z.2 1 - z.1 1]) := rfl

@[simp, grind =]
lemma layerVectorField_fst_0 (f f' : ℝ → ℝ) (z : LayerCenterSpace × LayerHyperbolicSpace) :
    (layerVectorField f f' z).1 0 = z.1 2 * (z.2 0 + z.1 1) := rfl

@[simp, grind =]
lemma layerVectorField_fst_1 (f f' : ℝ → ℝ) (z : LayerCenterSpace × LayerHyperbolicSpace) :
    (layerVectorField f f' z).1 1 = -z.1 2 * f' (z.1 0) * z.2 1 := rfl

@[simp, grind =]
lemma layerVectorField_fst_2 (f f' : ℝ → ℝ) (z : LayerCenterSpace × LayerHyperbolicSpace) :
    (layerVectorField f f' z).1 2 = 0 := rfl

@[simp, grind =]
lemma layerVectorField_snd_0 (f f' : ℝ → ℝ) (z : LayerCenterSpace × LayerHyperbolicSpace) :
    (layerVectorField f f' z).2 0 = f (z.1 0) - z.2 0 := rfl

@[simp, grind =]
lemma layerVectorField_snd_1 (f f' : ℝ → ℝ) (z : LayerCenterSpace × LayerHyperbolicSpace) :
    (layerVectorField f f' z).2 1 = z.2 1 - z.1 1 := rfl

private lemma hasDerivAt_comp_mul_iff {u : ℝ → ℝ} {v ε τ : ℝ} (hε : ε ≠ 0) :
    HasDerivAt u v (ε * τ) ↔ HasDerivAt (fun s ↦ u (ε * s)) (ε * v) τ := by
  constructor
  · intro hu
    have hlin : HasDerivAt (fun s : ℝ ↦ ε * s) ε τ := by
      simpa using (hasDerivAt_id τ).const_mul ε
    simpa [Function.comp_def, mul_comm] using hu.comp τ hlin
  · intro hU
    have hlin : HasDerivAt (fun t : ℝ ↦ ε⁻¹ * t) ε⁻¹ (ε * τ) := by
      simpa using (hasDerivAt_id (ε * τ)).const_mul ε⁻¹
    have hcomp := hU.comp_of_eq (ε * τ) hlin (inv_mul_cancel_left₀ hε τ).symm
    have heq : (fun t : ℝ ↦ u (ε * (ε⁻¹ * t))) = u := by
      ext t; exact congrArg u (mul_inv_cancel_left₀ hε t)
    rw [show (fun s ↦ u (ε * s)) ∘ (fun t : ℝ ↦ ε⁻¹ * t) =
        fun t ↦ u (ε * (ε⁻¹ * t)) from rfl, heq] at hcomp
    exact hcomp.congr_deriv (by rw [mul_right_comm, mul_inv_cancel₀ hε, one_mul])

private lemma hasDerivAt_euclideanSpace_fin3 {c : ℝ → LayerCenterSpace} {v₀ v₁ v₂ τ : ℝ} :
    HasDerivAt c (WithLp.toLp 2 ![v₀, v₁, v₂]) τ ↔
      HasDerivAt (fun s ↦ c s 0) v₀ τ ∧
      HasDerivAt (fun s ↦ c s 1) v₁ τ ∧
      HasDerivAt (fun s ↦ c s 2) v₂ τ := by
  have he : HasDerivAt c (WithLp.toLp 2 ![v₀, v₁, v₂]) τ ↔
      HasDerivAt (fun s ↦ EuclideanSpace.equiv (Fin 3) ℝ (c s)) ![v₀, v₁, v₂] τ := by
    constructor
    · exact fun hc ↦
        (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt τ hc
    · exact fun hpi ↦ by
        simpa [Function.comp_def] using
          (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
            τ hpi
  rw [he, hasDerivAt_pi, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  rfl

private lemma hasDerivAt_euclideanSpace_fin2 {h : ℝ → LayerHyperbolicSpace} {w₀ w₁ τ : ℝ} :
    HasDerivAt h (WithLp.toLp 2 ![w₀, w₁]) τ ↔
      HasDerivAt (fun s ↦ h s 0) w₀ τ ∧ HasDerivAt (fun s ↦ h s 1) w₁ τ := by
  have he : HasDerivAt h (WithLp.toLp 2 ![w₀, w₁]) τ ↔
      HasDerivAt (fun s ↦ EuclideanSpace.equiv (Fin 2) ℝ (h s)) ![w₀, w₁] τ := by
    constructor
    · exact fun hh ↦
        (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt τ hh
    · exact fun hpi ↦ by
        simpa [Function.comp_def] using
          (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
            τ hpi
  rw [he, hasDerivAt_pi, Fin.forall_fin_succ, Fin.forall_fin_one]
  rfl

/-- **Slow-time variational to 5D layer equivalence.** For `ε ≠ 0`, curves `(x, l₁, y, l₂)` solve
the 4D slow-time variational ODEs `ẋ = y + l₁`, `l₁̇ = -f'(x) l₂`, `ε ẏ = f(x) - y`,
`ε l₂̇ = l₂ - l₁` at `t = ε * τ` if and only if the fast-time curve
`s ↦ ((x (ε * s), l₁ (ε * s), ε), (y (ε * s), l₂ (ε * s)))` is tangent to
`layerVectorField f f'` at `τ`. -/
theorem slowVar_iff_layerEq {f f' x l₁ y l₂ : ℝ → ℝ} {ε τ : ℝ} (hε : ε ≠ 0) :
    (HasDerivAt x (y (ε * τ) + l₁ (ε * τ)) (ε * τ) ∧
      HasDerivAt l₁ (-f' (x (ε * τ)) * l₂ (ε * τ)) (ε * τ) ∧
      HasDerivAt y (ε⁻¹ * (f (x (ε * τ)) - y (ε * τ))) (ε * τ) ∧
      HasDerivAt l₂ (ε⁻¹ * (l₂ (ε * τ) - l₁ (ε * τ))) (ε * τ)) ↔
      HasDerivAt
        (fun s ↦ (WithLp.toLp 2 ![x (ε * s), l₁ (ε * s), ε],
          WithLp.toLp 2 ![y (ε * s), l₂ (ε * s)]))
        (layerVectorField f f'
          (WithLp.toLp 2 ![x (ε * τ), l₁ (ε * τ), ε],
            WithLp.toLp 2 ![y (ε * τ), l₂ (ε * τ)])) τ := by
  rw [hasDerivAt_comp_mul_iff (u := x) hε, hasDerivAt_comp_mul_iff (u := l₁) hε,
    hasDerivAt_comp_mul_iff (u := y) hε, hasDerivAt_comp_mul_iff (u := l₂) hε]
  simp only [mul_inv_cancel_left₀ hε]
  constructor
  · rintro ⟨hx, hl₁, hy, hl₂⟩
    have hc : HasDerivAt (fun s ↦ WithLp.toLp 2 ![x (ε * s), l₁ (ε * s), ε])
        (WithLp.toLp 2 ![ε * (y (ε * τ) + l₁ (ε * τ)),
          -ε * f' (x (ε * τ)) * l₂ (ε * τ), 0]) τ := by
      rw [hasDerivAt_euclideanSpace_fin3]
      exact ⟨hx, hl₁.congr_deriv (by ring), hasDerivAt_const τ ε⟩
    have hh : HasDerivAt (fun s ↦ WithLp.toLp 2 ![y (ε * s), l₂ (ε * s)])
        (WithLp.toLp 2 ![f (x (ε * τ)) - y (ε * τ), l₂ (ε * τ) - l₁ (ε * τ)]) τ := by
      rw [hasDerivAt_euclideanSpace_fin2]
      exact ⟨hy, hl₂⟩
    exact hc.prodMk hh
  · intro h
    have hc := (ContinuousLinearMap.fst ℝ LayerCenterSpace
      LayerHyperbolicSpace).hasFDerivAt.comp_hasDerivAt τ h
    have hh := (ContinuousLinearMap.snd ℝ LayerCenterSpace
      LayerHyperbolicSpace).hasFDerivAt.comp_hasDerivAt τ h
    change HasDerivAt (fun s ↦ WithLp.toLp 2 ![x (ε * s), l₁ (ε * s), ε])
      (WithLp.toLp 2 ![ε * (y (ε * τ) + l₁ (ε * τ)),
        -ε * f' (x (ε * τ)) * l₂ (ε * τ), 0]) τ at hc
    change HasDerivAt (fun s ↦ WithLp.toLp 2 ![y (ε * s), l₂ (ε * s)])
      (WithLp.toLp 2 ![f (x (ε * τ)) - y (ε * τ), l₂ (ε * τ) - l₁ (ε * τ)]) τ at hh
    rw [hasDerivAt_euclideanSpace_fin3] at hc
    rw [hasDerivAt_euclideanSpace_fin2] at hh
    exact ⟨hc.1, hc.2.1.congr_deriv (by ring), hh.1, hh.2⟩

/-- **Damped Duffing 5D layer equations (Eqs. `(32)`–`(36)`).**
For `f(x) = x - x^3` and `f'(x) = 1 - 3 x^2`, `layerVectorField` matches the scalar component
equations `λ₁' = ε (3 x^2 - 1) λ₂`, `λ₂' = λ₂ - λ₁`, `y' = x - x^3 - y`, `x' = ε (y + λ₁)`,
`ε' = 0`. -/
theorem layer_duffing_iff (z : LayerCenterSpace × LayerHyperbolicSpace)
    (v : LayerCenterSpace × LayerHyperbolicSpace) :
    v = layerVectorField (fun x ↦ x - x ^ 3) (fun x ↦ 1 - 3 * x ^ 2) z ↔
      v.1 1 = z.1 2 * (3 * z.1 0 ^ 2 - 1) * z.2 1 ∧
      v.2 1 = z.2 1 - z.1 1 ∧
      v.2 0 = z.1 0 - z.1 0 ^ 3 - z.2 0 ∧
      v.1 0 = z.1 2 * (z.2 0 + z.1 1) ∧
      v.1 2 = 0 := by
  constructor
  · rintro rfl
    refine ⟨?_, rfl, rfl, rfl, rfl⟩
    simp [layerVectorField_fst_1]
    ring
  · rintro ⟨h1, h21, h20, h0, h2⟩
    refine Prod.ext (PiLp.ext fun i ↦ ?_) (PiLp.ext fun i ↦ ?_)
    · match i with
      | 0 => exact h0
      | 1 => rw [h1, layerVectorField_fst_1]; ring
      | 2 => exact h2
    · match i with
      | 0 => exact h20
      | 1 => exact h21

/-- Linear center operator on `LayerCenterSpace`: identically `0` because all three center
coordinates `(x, λ₁, ε)` have purely nonlinear (or zero) time derivatives. -/
def layerCenterCLM : LayerCenterSpace →L[ℝ] LayerCenterSpace := 0

lemma layerCenterCLM_def : layerCenterCLM = (0 : LayerCenterSpace →L[ℝ] LayerCenterSpace) := rfl

@[simp, grind =]
lemma layerCenterCLM_apply (v : LayerCenterSpace) : layerCenterCLM v = 0 := rfl

/-- Linear hyperbolic operator `(u₀, u₁) ↦ (-u₀, u₁)` on `LayerHyperbolicSpace`. -/
def layerHyperbolicCLM : LayerHyperbolicSpace →L[ℝ] LayerHyperbolicSpace :=
  { toFun := fun w ↦ WithLp.toLp 2 ![-w 0, w 1]
    map_add' := fun u v ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp [add_comm]
    map_smul' := fun r w ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp
    cont := (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp <| continuous_pi fun i ↦ by
      fin_cases i
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).neg
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous }

lemma layerHyperbolicCLM_def (w : LayerHyperbolicSpace) :
    layerHyperbolicCLM w = WithLp.toLp 2 ![-w 0, w 1] := rfl

@[simp, grind =]
lemma layerHyperbolicCLM_apply_0 (w : LayerHyperbolicSpace) : layerHyperbolicCLM w 0 = -w 0 := rfl

@[simp, grind =]
lemma layerHyperbolicCLM_apply_1 (w : LayerHyperbolicSpace) : layerHyperbolicCLM w 1 = w 1 := rfl

/-- Stable projection `(u₀, u₁) ↦ (u₀, 0)` onto the `-1`-eigenspace of `layerHyperbolicCLM`. -/
def layerStableProj : LayerHyperbolicSpace →L[ℝ] LayerHyperbolicSpace :=
  { toFun := fun w ↦ WithLp.toLp 2 ![w 0, 0]
    map_add' := fun u v ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp
    map_smul' := fun r w ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp
    cont := (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp <| continuous_pi fun i ↦ by
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
      · exact continuous_const }

lemma layerStableProj_def (w : LayerHyperbolicSpace) :
    layerStableProj w = WithLp.toLp 2 ![w 0, 0] := rfl

@[simp, grind =]
lemma layerStableProj_apply_0 (w : LayerHyperbolicSpace) : layerStableProj w 0 = w 0 := rfl

@[simp, grind =]
lemma layerStableProj_apply_1 (w : LayerHyperbolicSpace) : layerStableProj w 1 = 0 := rfl

/-- Coordinate `0` of `(1 - layerStableProj) w` vanishes. -/
@[grind =]
lemma layerUnstableProj_apply_0 (w : LayerHyperbolicSpace) :
    ((1 - layerStableProj) w) 0 = 0 := by
  simp

/-- Coordinate `1` of `(1 - layerStableProj) w` equals `w 1`. -/
@[grind =]
lemma layerUnstableProj_apply_1 (w : LayerHyperbolicSpace) :
    ((1 - layerStableProj) w) 1 = w 1 := by
  simp

/-- The stable projection `layerStableProj` is idempotent. -/
theorem isIdempotentElem_layerStableProj : IsIdempotentElem layerStableProj := by
  ext w i
  fin_cases i <;> simp

/-- `layerHyperbolicCLM` and `layerStableProj` commute. -/
theorem commute_layerHyperbolicCLM_layerStableProj :
    Commute layerHyperbolicCLM layerStableProj := by
  ext w i
  fin_cases i <;> simp

private lemma layerHyperbolicCLM_mul_layerStableProj :
    layerHyperbolicCLM * layerStableProj = -layerStableProj := by
  ext w i
  fin_cases i <;> simp

private lemma layerHyperbolicCLM_mul_unstableProj :
    layerHyperbolicCLM * (1 - layerStableProj) = 1 - layerStableProj := by
  ext w i
  fin_cases i <;> simp

/-- Exact semigroup exponential of `layerCenterCLM = 0`: `exp (t • layerCenterCLM) = 1`. -/
@[simp]
theorem exp_smul_layerCenterCLM (t : ℝ) :
    NormedSpace.exp (t • layerCenterCLM) = 1 := by
  rw [layerCenterCLM_def, smul_zero, NormedSpace.exp_zero]

/-- Exact forward exponential formula on the stable subspace:
`exp (t • layerHyperbolicCLM) (layerStableProj w) = Real.exp (-t) • layerStableProj w`. -/
theorem exp_smul_layerHyperbolicCLM_stable (t : ℝ) (w : LayerHyperbolicSpace) :
    NormedSpace.exp (t • layerHyperbolicCLM) (layerStableProj w) =
      Real.exp (-t) • layerStableProj w := by
  let +nondep : NormedAlgebra ℚ (LayerHyperbolicSpace →L[ℝ] LayerHyperbolicSpace) :=
    .restrictScalars ℚ ℝ _
  have hsc : SemiconjBy layerStableProj
      (t • (-1 : LayerHyperbolicSpace →L[ℝ] LayerHyperbolicSpace))
      (t • layerHyperbolicCLM) := by
    rw [SemiconjBy, mul_smul_comm, smul_mul_assoc, mul_neg, mul_one,
      layerHyperbolicCLM_mul_layerStableProj]
  have hexp :
      NormedSpace.exp (t • layerHyperbolicCLM) * layerStableProj =
        layerStableProj *
          NormedSpace.exp (t • (-1 : LayerHyperbolicSpace →L[ℝ] LayerHyperbolicSpace)) :=
    hsc.exp_right.eq.symm
  have hexp_eval :
      NormedSpace.exp (t • (-1 : LayerHyperbolicSpace →L[ℝ] LayerHyperbolicSpace)) =
        Real.exp (-t) • (1 : LayerHyperbolicSpace →L[ℝ] LayerHyperbolicSpace) := by
    rw [smul_neg, ← neg_smul, NormedSpace.exp_real_smul_one]
  have hres := DFunLike.congr_fun hexp w
  change NormedSpace.exp (t • layerHyperbolicCLM) (layerStableProj w) =
      layerStableProj
        (NormedSpace.exp (t • (-1 : LayerHyperbolicSpace →L[ℝ] LayerHyperbolicSpace)) w) at hres
  rw [hexp_eval, smul_apply, one_apply_eq_self, map_smul] at hres
  exact hres

/-- Exact backward exponential formula on the unstable subspace:
`exp (t • layerHyperbolicCLM) (w - layerStableProj w) = Real.exp t • (w - layerStableProj w)`. -/
theorem exp_smul_layerHyperbolicCLM_unstable (t : ℝ) (w : LayerHyperbolicSpace) :
    NormedSpace.exp (t • layerHyperbolicCLM) (w - layerStableProj w) =
      Real.exp t • (w - layerStableProj w) := by
  let +nondep : NormedAlgebra ℚ (LayerHyperbolicSpace →L[ℝ] LayerHyperbolicSpace) :=
    .restrictScalars ℚ ℝ _
  have hsc : SemiconjBy (1 - layerStableProj)
      (t • (1 : LayerHyperbolicSpace →L[ℝ] LayerHyperbolicSpace))
      (t • layerHyperbolicCLM) := by
    rw [SemiconjBy, mul_smul_comm, smul_mul_assoc, mul_one, layerHyperbolicCLM_mul_unstableProj]
  have hexp :
      NormedSpace.exp (t • layerHyperbolicCLM) * (1 - layerStableProj) =
        (1 - layerStableProj) *
          NormedSpace.exp (t • (1 : LayerHyperbolicSpace →L[ℝ] LayerHyperbolicSpace)) :=
    hsc.exp_right.eq.symm
  have hres := DFunLike.congr_fun hexp w
  change NormedSpace.exp (t • layerHyperbolicCLM) (w - layerStableProj w) =
      (1 - layerStableProj)
        (NormedSpace.exp (t • (1 : LayerHyperbolicSpace →L[ℝ] LayerHyperbolicSpace)) w) at hres
  rw [NormedSpace.exp_real_smul_one, smul_apply, one_apply_eq_self, map_smul] at hres
  exact hres

/-- **Exponential trichotomy of the 5D linearized layer operator.** The block operator
`layerCenterCLM.prodMap layerHyperbolicCLM` on `LayerCenterSpace × LayerHyperbolicSpace`
satisfies `Dynamics.HasExponentialTrichotomy` with constants `Kc = 1`, `Kh = 1`, center rate
`γ = 0`, and hyperbolic rate `α = 1`. -/
theorem hasExponentialTrichotomy_layerLinear :
    Dynamics.HasExponentialTrichotomy
      (layerCenterCLM.prodMap layerHyperbolicCLM)
      ((1 : LayerCenterSpace →L[ℝ] LayerCenterSpace).prodMap
        (0 : LayerHyperbolicSpace →L[ℝ] LayerHyperbolicSpace))
      ((0 : LayerCenterSpace →L[ℝ] LayerCenterSpace).prodMap layerStableProj)
      ((0 : LayerCenterSpace →L[ℝ] LayerCenterSpace).prodMap (1 - layerStableProj))
      1 1 0 1 := by
  refine Dynamics.HasExponentialTrichotomy.prodMap
    isIdempotentElem_layerStableProj commute_layerHyperbolicCLM_layerStableProj
    one_pos one_pos le_rfl zero_lt_one ?_ ?_ ?_
  · intro t x
    rw [exp_smul_layerCenterCLM, one_apply_eq_self, zero_mul, Real.exp_zero, one_mul, one_mul]
  · intro t _ht w
    rw [exp_smul_layerHyperbolicCLM_stable, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _),
      one_mul, neg_one_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [sq_nonneg]
  · intro t _ht w
    have hsub : (1 - layerStableProj) w = w - layerStableProj w := rfl
    rw [hsub, exp_smul_layerHyperbolicCLM_unstable, norm_smul,
      Real.norm_of_nonneg (Real.exp_nonneg _), one_mul, one_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [sq_nonneg]

/-- Center nonlinearity in shifted coordinates `(x, λ₁, ε; u_y, u_{λ₂})` where `y = u_y + a x`
and `λ₂ = u_{λ₂} + λ₁`:
`layerCenterNL f' a ((x, λ₁, ε), (u_y, u_{λ₂})) =`
`(ε (u_y + a x + λ₁), -ε f'(x) (u_{λ₂} + λ₁), 0)`. -/
noncomputable def layerCenterNL (f' : ℝ → ℝ) (a : ℝ)
    (z : LayerCenterSpace × LayerHyperbolicSpace) : LayerCenterSpace :=
  WithLp.toLp 2
    ![z.1 2 * (z.2 0 + a * z.1 0 + z.1 1), -z.1 2 * f' (z.1 0) * (z.2 1 + z.1 1), 0]

lemma layerCenterNL_def (f' : ℝ → ℝ) (a : ℝ) (z : LayerCenterSpace × LayerHyperbolicSpace) :
    layerCenterNL f' a z = WithLp.toLp 2
      ![z.1 2 * (z.2 0 + a * z.1 0 + z.1 1), -z.1 2 * f' (z.1 0) * (z.2 1 + z.1 1), 0] := rfl

@[simp, grind =]
lemma layerCenterNL_apply_0 (f' : ℝ → ℝ) (a : ℝ)
    (z : LayerCenterSpace × LayerHyperbolicSpace) :
    layerCenterNL f' a z 0 = z.1 2 * (z.2 0 + a * z.1 0 + z.1 1) := rfl

@[simp, grind =]
lemma layerCenterNL_apply_1 (f' : ℝ → ℝ) (a : ℝ)
    (z : LayerCenterSpace × LayerHyperbolicSpace) :
    layerCenterNL f' a z 1 = -z.1 2 * f' (z.1 0) * (z.2 1 + z.1 1) := rfl

@[simp, grind =]
lemma layerCenterNL_apply_2 (f' : ℝ → ℝ) (a : ℝ)
    (z : LayerCenterSpace × LayerHyperbolicSpace) :
    layerCenterNL f' a z 2 = 0 := rfl

/-- Hyperbolic nonlinearity in shifted coordinates `(x, λ₁, ε; u_y, u_{λ₂})`:
`layerHyperbolicNL f f' a ((x, λ₁, ε), (u_y, u_{λ₂})) =`
`(f(x) - a x - a ε (u_y + a x + λ₁), ε f'(x) (u_{λ₂} + λ₁))`. -/
noncomputable def layerHyperbolicNL (f f' : ℝ → ℝ) (a : ℝ)
    (z : LayerCenterSpace × LayerHyperbolicSpace) : LayerHyperbolicSpace :=
  WithLp.toLp 2
    ![f (z.1 0) - a * z.1 0 - a * z.1 2 * (z.2 0 + a * z.1 0 + z.1 1),
      z.1 2 * f' (z.1 0) * (z.2 1 + z.1 1)]

lemma layerHyperbolicNL_def (f f' : ℝ → ℝ) (a : ℝ)
    (z : LayerCenterSpace × LayerHyperbolicSpace) :
    layerHyperbolicNL f f' a z = WithLp.toLp 2
      ![f (z.1 0) - a * z.1 0 - a * z.1 2 * (z.2 0 + a * z.1 0 + z.1 1),
        z.1 2 * f' (z.1 0) * (z.2 1 + z.1 1)] := rfl

@[simp, grind =]
lemma layerHyperbolicNL_apply_0 (f f' : ℝ → ℝ) (a : ℝ)
    (z : LayerCenterSpace × LayerHyperbolicSpace) :
    layerHyperbolicNL f f' a z 0 =
      f (z.1 0) - a * z.1 0 - a * z.1 2 * (z.2 0 + a * z.1 0 + z.1 1) := rfl

@[simp, grind =]
lemma layerHyperbolicNL_apply_1 (f f' : ℝ → ℝ) (a : ℝ)
    (z : LayerCenterSpace × LayerHyperbolicSpace) :
    layerHyperbolicNL f f' a z 1 = z.1 2 * f' (z.1 0) * (z.2 1 + z.1 1) := rfl

private lemma continuous_layerShift (a b : ℝ) :
    Continuous fun z : LayerCenterSpace × LayerHyperbolicSpace ↦
      (z.1, WithLp.toLp 2 ![z.2 0 + a * z.1 0, z.2 1 + b * z.1 1]) :=
  continuous_fst.prodMk <| (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp <|
    continuous_pi fun i ↦ by
      fin_cases i
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_snd).add
          (continuous_const.mul
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp continuous_fst))
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_snd).add
          (continuous_const.mul
            ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp continuous_fst))

/-- Linear coordinate change `(x, λ₁, ε; u_y, u_{λ₂}) ↦ (x, λ₁, ε; u_y + a x, u_{λ₂} + λ₁)`
connecting shifted center–hyperbolic coordinates to the original layer variables `(y, λ₂)`. -/
def layerShiftEquiv (a : ℝ) :
    (LayerCenterSpace × LayerHyperbolicSpace) ≃L[ℝ]
      (LayerCenterSpace × LayerHyperbolicSpace) where
  toFun z := (z.1, WithLp.toLp 2 ![z.2 0 + a * z.1 0, z.2 1 + z.1 1])
  invFun w := (w.1, WithLp.toLp 2 ![w.2 0 - a * w.1 0, w.2 1 - w.1 1])
  left_inv z := Prod.ext rfl (PiLp.ext fun i ↦ by fin_cases i <;> simp)
  right_inv w := Prod.ext rfl (PiLp.ext fun i ↦ by fin_cases i <;> simp)
  map_add' z₁ z₂ := Prod.ext rfl (PiLp.ext fun i ↦ by fin_cases i <;> simp <;> ring)
  map_smul' r z := Prod.ext rfl (PiLp.ext fun i ↦ by fin_cases i <;> simp <;> ring)
  continuous_toFun := by simpa [one_mul] using continuous_layerShift a 1
  continuous_invFun := by simpa [sub_eq_add_neg, neg_mul] using continuous_layerShift (-a) (-1)

@[simp, grind =]
lemma layerShiftEquiv_apply (a : ℝ) (z : LayerCenterSpace × LayerHyperbolicSpace) :
    layerShiftEquiv a z = (z.1, WithLp.toLp 2 ![z.2 0 + a * z.1 0, z.2 1 + z.1 1]) := rfl

@[simp, grind =]
lemma layerShiftEquiv_symm_apply (a : ℝ) (w : LayerCenterSpace × LayerHyperbolicSpace) :
    (layerShiftEquiv a).symm w = (w.1, WithLp.toLp 2 ![w.2 0 - a * w.1 0, w.2 1 - w.1 1]) := rfl

/-- **Conjugacy with `Dynamics.coupledVectorField`.** Pushing forward
`Dynamics.coupledVectorField` of `(layerCenterCLM, layerHyperbolicCLM, layerCenterNL f' a,`
`layerHyperbolicNL f f' a)` by the linear coordinate change `layerShiftEquiv a` yields
`layerVectorField f f' (layerShiftEquiv a z)` for every `a : ℝ`. -/
theorem layerShiftEquiv_coupledVectorField (f f' : ℝ → ℝ) (a : ℝ)
    (z : LayerCenterSpace × LayerHyperbolicSpace) :
    layerShiftEquiv a
        (Dynamics.coupledVectorField layerCenterCLM layerHyperbolicCLM
          (layerCenterNL f' a) (layerHyperbolicNL f f' a) z) =
      layerVectorField f f' (layerShiftEquiv a z) := by
  refine Prod.ext (PiLp.ext fun i ↦ ?_) (PiLp.ext fun i ↦ ?_)
  · fin_cases i <;> simp [Dynamics.coupledVectorField_apply]
  · fin_cases i
    · simp [Dynamics.coupledVectorField_apply]; ring
    · simp [Dynamics.coupledVectorField_apply]

/-- Origin equilibrium for `layerCenterNL`: `layerCenterNL f' a 0 = 0`. -/
@[simp]
theorem layerCenterNL_zero (f' : ℝ → ℝ) (a : ℝ) : layerCenterNL f' a 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- Origin equilibrium for `layerHyperbolicNL`:
`layerHyperbolicNL f f' a 0 = 0` whenever `f 0 = 0`. -/
theorem layerHyperbolicNL_zero {f : ℝ → ℝ} (f' : ℝ → ℝ) (a : ℝ) (hf0 : f 0 = 0) :
    layerHyperbolicNL f f' a 0 = 0 := by
  ext i
  fin_cases i <;> simp [hf0]

private noncomputable def coordCenter (i : Fin 3) :
    (LayerCenterSpace × LayerHyperbolicSpace) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp
    (ContinuousLinearMap.fst ℝ LayerCenterSpace LayerHyperbolicSpace)

private noncomputable def coordHyp (j : Fin 2) :
    (LayerCenterSpace × LayerHyperbolicSpace) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).comp
    (ContinuousLinearMap.snd ℝ LayerCenterSpace LayerHyperbolicSpace)

private lemma hasFDerivAt_coordCenter_mul_zero {g : (LayerCenterSpace × LayerHyperbolicSpace) → ℝ}
    (i : Fin 3) (hg0 : g 0 = 0) (hg_cont : ContinuousAt g 0) :
    HasFDerivAt (fun z ↦ coordCenter i z * g z)
      (0 : (LayerCenterSpace × LayerHyperbolicSpace) →L[ℝ] ℝ) 0 := by
  refine HasFDerivAt.of_isLittleO ?_
  have hc0 : coordCenter i 0 = 0 := map_zero _
  have hbig : (fun z : LayerCenterSpace × LayerHyperbolicSpace ↦ coordCenter i z) =O[𝓝 0]
      (fun z ↦ z - 0) := by
    simpa [sub_zero] using
      (coordCenter i).hasFDerivAt (x := (0 : LayerCenterSpace × LayerHyperbolicSpace)).isBigO_sub
  have hlit : g =o[𝓝 0] (fun _ : LayerCenterSpace × LayerHyperbolicSpace ↦ (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).2 (hg0 ▸ hg_cont.tendsto)
  have hprod : (fun z : LayerCenterSpace × LayerHyperbolicSpace ↦ coordCenter i z * g z) =o[𝓝 0]
      (fun z ↦ z - 0) :=
    (by simpa [mul_one] using hbig.norm_right.mul_isLittleO hlit :
      (fun z ↦ coordCenter i z * g z) =o[𝓝 0] (fun z ↦ ‖z - 0‖)).of_norm_right
  simpa [hc0, hg0] using hprod

/-- **Zero Fréchet derivative of `layerCenterNL` at the origin.** Whenever `f'` is continuous at
`0`, `layerCenterNL f' a` has Fréchet derivative `0` at `0`. -/
theorem hasFDerivAt_layerCenterNL_zero {f' : ℝ → ℝ} (a : ℝ) (hf' : ContinuousAt f' 0) :
    HasFDerivAt (layerCenterNL f' a)
      (0 : (LayerCenterSpace × LayerHyperbolicSpace) →L[ℝ] LayerCenterSpace) 0 := by
  have he : HasFDerivAt
      (fun z ↦ EuclideanSpace.equiv (Fin 3) ℝ (layerCenterNL f' a z))
      (0 : (LayerCenterSpace × LayerHyperbolicSpace) →L[ℝ] (Fin 3 → ℝ)) 0 := by
    rw [show (0 : (LayerCenterSpace × LayerHyperbolicSpace) →L[ℝ] (Fin 3 → ℝ)) =
      ContinuousLinearMap.pi fun _ ↦ (0 : (LayerCenterSpace × LayerHyperbolicSpace) →L[ℝ] ℝ) from
      ContinuousLinearMap.ext fun z ↦ funext fun i ↦ by simp]
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · have hg : ContinuousAt (fun z : LayerCenterSpace × LayerHyperbolicSpace ↦
          z.2 0 + a * z.1 0 + z.1 1) 0 :=
        ((coordHyp 0).continuous.continuousAt.add
          (continuousAt_const.mul (coordCenter 0).continuous.continuousAt)).add
          (coordCenter 1).continuous.continuousAt
      simpa [coordCenter, coordHyp] using hasFDerivAt_coordCenter_mul_zero 2 (by simp) hg
    · have hg : ContinuousAt (fun z : LayerCenterSpace × LayerHyperbolicSpace ↦
          -(f' (z.1 0) * (z.2 1 + z.1 1))) 0 :=
        ((hf'.comp_of_eq (coordCenter 0).continuous.continuousAt (map_zero _)).mul
          ((coordHyp 1).continuous.continuousAt.add (coordCenter 1).continuous.continuousAt)).neg
      have h0 : -(f' ((0 : LayerCenterSpace × LayerHyperbolicSpace).1 0) *
          ((0 : LayerCenterSpace × LayerHyperbolicSpace).2 1 +
            (0 : LayerCenterSpace × LayerHyperbolicSpace).1 1)) = 0 := by
        simp
      have heq : (fun z : LayerCenterSpace × LayerHyperbolicSpace ↦
          -z.1 2 * f' (z.1 0) * (z.2 1 + z.1 1)) =
          fun z ↦ coordCenter 2 z * -(f' (z.1 0) * (z.2 1 + z.1 1)) := by
        ext z; simp [coordCenter]; ring
      change HasFDerivAt (fun z : LayerCenterSpace × LayerHyperbolicSpace ↦
        -z.1 2 * f' (z.1 0) * (z.2 1 + z.1 1)) 0 0
      rw [heq]
      exact hasFDerivAt_coordCenter_mul_zero 2 h0 hg
    · simpa using hasFDerivAt_const (0 : ℝ) (0 : LayerCenterSpace × LayerHyperbolicSpace)
  have hback :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp
      (0 : LayerCenterSpace × LayerHyperbolicSpace) he
  simpa [Function.comp_def] using hback

/-- **Zero Fréchet derivative of `layerHyperbolicNL` at the origin.** Whenever `f 0 = 0`,
`HasDerivAt f a 0`, and `f'` is continuous at `0`, `layerHyperbolicNL f f' a` has Fréchet
derivative `0` at `0`. -/
theorem hasFDerivAt_layerHyperbolicNL_zero {f f' : ℝ → ℝ} {a : ℝ}
    (hf0 : f 0 = 0) (hfa : HasDerivAt f a 0) (hf' : ContinuousAt f' 0) :
    HasFDerivAt (layerHyperbolicNL f f' a)
      (0 : (LayerCenterSpace × LayerHyperbolicSpace) →L[ℝ] LayerHyperbolicSpace) 0 := by
  have he : HasFDerivAt
      (fun z ↦ EuclideanSpace.equiv (Fin 2) ℝ (layerHyperbolicNL f f' a z))
      (0 : (LayerCenterSpace × LayerHyperbolicSpace) →L[ℝ] (Fin 2 → ℝ)) 0 := by
    rw [show (0 : (LayerCenterSpace × LayerHyperbolicSpace) →L[ℝ] (Fin 2 → ℝ)) =
      ContinuousLinearMap.pi fun _ ↦ (0 : (LayerCenterSpace × LayerHyperbolicSpace) →L[ℝ] ℝ) from
      ContinuousLinearMap.ext fun z ↦ funext fun i ↦ by simp]
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · have hfx : HasFDerivAt
          (fun z : LayerCenterSpace × LayerHyperbolicSpace ↦ f (z.1 0) - a * z.1 0)
          (0 : (LayerCenterSpace × LayerHyperbolicSpace) →L[ℝ] ℝ) 0 := by
        have hcomp : HasFDerivAt (fun x : ℝ ↦ f x - a * x) (0 : ℝ →L[ℝ] ℝ) 0 := by
          have hs := hfa.fun_sub ((hasDerivAt_id (0 : ℝ)).const_mul a)
          simpa [sub_self] using hs.hasFDerivAt
        have hlit : (fun x : ℝ ↦ f x - a * x) =o[𝓝 (0 : ℝ)] (fun x ↦ x) := by
          simpa [hf0] using hcomp.isLittleO
        have h_tend : Tendsto (fun z : LayerCenterSpace × LayerHyperbolicSpace ↦ coordCenter 0 z)
            (𝓝 0) (𝓝 0) := by
          have h0 : coordCenter 0 (0 : LayerCenterSpace × LayerHyperbolicSpace) = 0 := map_zero _
          rw [← h0]
          exact (coordCenter 0).continuous.continuousAt.tendsto
        have hlit_z : (fun z : LayerCenterSpace × LayerHyperbolicSpace ↦ f (z.1 0) - a * z.1 0)
            =o[𝓝 0] (fun z ↦ coordCenter 0 z) :=
          hlit.comp_tendsto h_tend
        have hbig : (fun z : LayerCenterSpace × LayerHyperbolicSpace ↦ coordCenter 0 z) =O[𝓝 0]
            (fun z ↦ z - 0) := by
          have hd := (coordCenter 0).hasFDerivAt
            (x := (0 : LayerCenterSpace × LayerHyperbolicSpace))
          simpa [sub_zero] using hd.isBigO_sub
        refine HasFDerivAt.of_isLittleO ?_
        simpa [hf0] using hlit_z.trans_isBigO hbig
      have hg : ContinuousAt (fun z : LayerCenterSpace × LayerHyperbolicSpace ↦
          a * (z.2 0 + a * z.1 0 + z.1 1)) 0 :=
        continuousAt_const.mul
          (((coordHyp 0).continuous.continuousAt.add
            (continuousAt_const.mul (coordCenter 0).continuous.continuousAt)).add
            (coordCenter 1).continuous.continuousAt)
      have hterm := hasFDerivAt_coordCenter_mul_zero 2 (by simp) hg
      have hsub := hfx.fun_sub hterm
      refine (hsub.congr_fderiv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
      simp [coordCenter]; ring
    · have hg : ContinuousAt (fun z : LayerCenterSpace × LayerHyperbolicSpace ↦
          f' (z.1 0) * (z.2 1 + z.1 1)) 0 :=
        (hf'.comp_of_eq (coordCenter 0).continuous.continuousAt (map_zero _)).mul
          ((coordHyp 1).continuous.continuousAt.add (coordCenter 1).continuous.continuousAt)
      have h0 : f' ((0 : LayerCenterSpace × LayerHyperbolicSpace).1 0) *
          ((0 : LayerCenterSpace × LayerHyperbolicSpace).2 1 +
            (0 : LayerCenterSpace × LayerHyperbolicSpace).1 1) = 0 := by
        simp
      have heq : (fun z : LayerCenterSpace × LayerHyperbolicSpace ↦
          z.1 2 * f' (z.1 0) * (z.2 1 + z.1 1)) =
          fun z ↦ coordCenter 2 z * (f' (z.1 0) * (z.2 1 + z.1 1)) := by
        ext z; simp [coordCenter]; ring
      change HasFDerivAt (fun z : LayerCenterSpace × LayerHyperbolicSpace ↦
        z.1 2 * f' (z.1 0) * (z.2 1 + z.1 1)) 0 0
      rw [heq]
      exact hasFDerivAt_coordCenter_mul_zero 2 h0 hg
  have hback :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp
      (0 : LayerCenterSpace × LayerHyperbolicSpace) he
  simpa [Function.comp_def] using hback

/-- Smoothness (`ContDiff ℝ ⊤`) of `layerCenterNL f' a` whenever `f'` is `ContDiff ℝ ⊤`. -/
theorem contDiff_layerCenterNL {f' : ℝ → ℝ} (a : ℝ) (hf' : ContDiff ℝ ⊤ f') :
    ContDiff ℝ ⊤ (layerCenterNL f' a) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (coordCenter 2).contDiff.mul
      (((coordHyp 0).contDiff.add (contDiff_const.mul (coordCenter 0).contDiff)).add
        (coordCenter 1).contDiff)
  · exact (((coordCenter 2).contDiff.neg).mul (hf'.comp (coordCenter 0).contDiff)).mul
      ((coordHyp 1).contDiff.add (coordCenter 1).contDiff)
  · exact contDiff_const

/-- Smoothness (`ContDiff ℝ ⊤`) of `layerHyperbolicNL f f' a` whenever `f` and `f'` are
`ContDiff ℝ ⊤`. -/
theorem contDiff_layerHyperbolicNL {f f' : ℝ → ℝ} (a : ℝ)
    (hf : ContDiff ℝ ⊤ f) (hf' : ContDiff ℝ ⊤ f') :
    ContDiff ℝ ⊤ (layerHyperbolicNL f f' a) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact ((hf.comp (coordCenter 0).contDiff).sub (contDiff_const.mul (coordCenter 0).contDiff)).sub
      ((contDiff_const.mul (coordCenter 2).contDiff).mul
        (((coordHyp 0).contDiff.add (contDiff_const.mul (coordCenter 0).contDiff)).add
          (coordCenter 1).contDiff))
  · exact ((coordCenter 2).contDiff.mul (hf'.comp (coordCenter 0).contDiff)).mul
      ((coordHyp 1).contDiff.add (coordCenter 1).contDiff)

/-- Verification of center-manifold hypotheses (smoothness, origin equilibrium, and zero origin
derivative) for the damped Duffing force `f(x) = x - x^3` with `f'(0) = 1`. -/
theorem duffing_layer_centerManifold_hypotheses :
    let f : ℝ → ℝ := fun x ↦ x - x ^ 3
    let f' : ℝ → ℝ := fun x ↦ 1 - 3 * x ^ 2
    ContDiff ℝ ⊤ (layerCenterNL f' 1) ∧ ContDiff ℝ ⊤ (layerHyperbolicNL f f' 1) ∧
    layerCenterNL f' 1 0 = 0 ∧ layerHyperbolicNL f f' 1 0 = 0 ∧
    HasFDerivAt (layerCenterNL f' 1)
      (0 : (LayerCenterSpace × LayerHyperbolicSpace) →L[ℝ] LayerCenterSpace) 0 ∧
    HasFDerivAt (layerHyperbolicNL f f' 1)
      (0 : (LayerCenterSpace × LayerHyperbolicSpace) →L[ℝ] LayerHyperbolicSpace) 0 := by
  dsimp only
  have hf : ContDiff ℝ ⊤ (fun x : ℝ ↦ x - x ^ 3) := contDiff_id.sub (contDiff_id.pow 3)
  have hf' : ContDiff ℝ ⊤ (fun x : ℝ ↦ 1 - 3 * x ^ 2) :=
    contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2))
  have hfa : HasDerivAt (fun x : ℝ ↦ x - x ^ 3) 1 0 :=
    ((hasDerivAt_id (0 : ℝ)).sub ((hasDerivAt_id (0 : ℝ)).pow 3)).congr_deriv (by norm_num)
  exact ⟨contDiff_layerCenterNL 1 hf', contDiff_layerHyperbolicNL 1 hf hf',
    layerCenterNL_zero _ 1, layerHyperbolicNL_zero _ 1 (by norm_num),
    hasFDerivAt_layerCenterNL_zero 1 hf'.continuous.continuousAt,
    hasFDerivAt_layerHyperbolicNL_zero (by norm_num) hfa hf'.continuous.continuousAt⟩

/-- Verification of center-manifold hypotheses (smoothness, origin equilibrium, and zero origin
derivative) for the unsymmetric Duffing force `f(x) = x (1 + x)(2 - x)` with `f'(0) = 2`
(Eqs. `(44)`–`(45)`). -/
theorem unsymDuffing_layer_centerManifold_hypotheses :
    let f : ℝ → ℝ := fun x ↦ x * (1 + x) * (2 - x)
    let f' : ℝ → ℝ := fun x ↦ (1 + x) * (2 - x) + x * (1 - 2 * x)
    ContDiff ℝ ⊤ (layerCenterNL f' 2) ∧ ContDiff ℝ ⊤ (layerHyperbolicNL f f' 2) ∧
    layerCenterNL f' 2 0 = 0 ∧ layerHyperbolicNL f f' 2 0 = 0 ∧
    HasFDerivAt (layerCenterNL f' 2)
      (0 : (LayerCenterSpace × LayerHyperbolicSpace) →L[ℝ] LayerCenterSpace) 0 ∧
    HasFDerivAt (layerHyperbolicNL f f' 2)
      (0 : (LayerCenterSpace × LayerHyperbolicSpace) →L[ℝ] LayerHyperbolicSpace) 0 := by
  dsimp only
  have hf : ContDiff ℝ ⊤ (fun x : ℝ ↦ x * (1 + x) * (2 - x)) :=
    (contDiff_id.mul (contDiff_const.add contDiff_id)).mul (contDiff_const.sub contDiff_id)
  have hf' : ContDiff ℝ ⊤ (fun x : ℝ ↦ (1 + x) * (2 - x) + x * (1 - 2 * x)) :=
    ((contDiff_const.add contDiff_id).mul (contDiff_const.sub contDiff_id)).add
      (contDiff_id.mul (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  have hfa : HasDerivAt (fun x : ℝ ↦ x * (1 + x) * (2 - x)) 2 0 :=
    ((((hasDerivAt_id (0 : ℝ)).mul
      ((hasDerivAt_const (0 : ℝ) 1).add (hasDerivAt_id 0)))).mul
      ((hasDerivAt_const (0 : ℝ) 2).sub (hasDerivAt_id 0))).congr_deriv (by norm_num)
  exact ⟨contDiff_layerCenterNL 2 hf', contDiff_layerHyperbolicNL 2 hf hf',
    layerCenterNL_zero _ 2, layerHyperbolicNL_zero _ 2 (by norm_num),
    hasFDerivAt_layerCenterNL_zero 2 hf'.continuous.continuousAt,
    hasFDerivAt_layerHyperbolicNL_zero (by norm_num) hfa hf'.continuous.continuousAt⟩

end LayerEquations

/-! ### 2. Center Manifold Invariance PDEs and Trajectory Lifting -/

section InvariancePDE

/-- Invariance PDE residual for `y = h(x, λ₁, ε)` (Eq. `(40)`):
`(∂_x h) ε (h + λ₁) + (∂_{λ₁} h) (-ε f'(x) k) - (f(x) - h)`. -/
def cmResidualH (f f' : ℝ → ℝ) (h h_x h_l1 k : ℝ → ℝ → ℝ → ℝ) (x l1 eps : ℝ) : ℝ :=
  h_x x l1 eps * (eps * (h x l1 eps + l1)) +
    h_l1 x l1 eps * (-eps * f' x * k x l1 eps) - (f x - h x l1 eps)

lemma cmResidualH_def (f f' : ℝ → ℝ) (h h_x h_l1 k : ℝ → ℝ → ℝ → ℝ) (x l1 eps : ℝ) :
    cmResidualH f f' h h_x h_l1 k x l1 eps =
      h_x x l1 eps * (eps * (h x l1 eps + l1)) +
        h_l1 x l1 eps * (-eps * f' x * k x l1 eps) - (f x - h x l1 eps) := rfl

/-- Invariance PDE residual for `λ₂ = k(x, λ₁, ε)` (Eq. `(39)`):
`(∂_x k) ε (h + λ₁) + (∂_{λ₁} k) (-ε f'(x) k) - (k - λ₁)`. -/
def cmResidualK (f' : ℝ → ℝ) (h k k_x k_l1 : ℝ → ℝ → ℝ → ℝ) (x l1 eps : ℝ) : ℝ :=
  k_x x l1 eps * (eps * (h x l1 eps + l1)) +
    k_l1 x l1 eps * (-eps * f' x * k x l1 eps) - (k x l1 eps - l1)

lemma cmResidualK_def (f' : ℝ → ℝ) (h k k_x k_l1 : ℝ → ℝ → ℝ → ℝ) (x l1 eps : ℝ) :
    cmResidualK f' h k k_x k_l1 x l1 eps =
      k_x x l1 eps * (eps * (h x l1 eps + l1)) +
        k_l1 x l1 eps * (-eps * f' x * k x l1 eps) - (k x l1 eps - l1) := rfl

/-- Shifted graph map `φ (x, λ₁, ε) = (h x λ₁ ε - a * x, k x λ₁ ε - λ₁)` on `LayerCenterSpace`. -/
noncomputable def cmShiftedGraph (a : ℝ) (h k : ℝ → ℝ → ℝ → ℝ) (z : LayerCenterSpace) :
    LayerHyperbolicSpace :=
  WithLp.toLp 2 ![h (z 0) (z 1) (z 2) - a * z 0, k (z 0) (z 1) (z 2) - z 1]

lemma cmShiftedGraph_def (a : ℝ) (h k : ℝ → ℝ → ℝ → ℝ) (z : LayerCenterSpace) :
    cmShiftedGraph a h k z =
      WithLp.toLp 2 ![h (z 0) (z 1) (z 2) - a * z 0, k (z 0) (z 1) (z 2) - z 1] := rfl

@[simp, grind =]
lemma cmShiftedGraph_apply_0 (a : ℝ) (h k : ℝ → ℝ → ℝ → ℝ) (z : LayerCenterSpace) :
    cmShiftedGraph a h k z 0 = h (z 0) (z 1) (z 2) - a * z 0 := rfl

@[simp, grind =]
lemma cmShiftedGraph_apply_1 (a : ℝ) (h k : ℝ → ℝ → ℝ → ℝ) (z : LayerCenterSpace) :
    cmShiftedGraph a h k z 1 = k (z 0) (z 1) (z 2) - z 1 := rfl

private lemma fderiv_euclidean_single_eq {φ : LayerCenterSpace → ℝ} {z : LayerCenterSpace}
    {j : Fin 3} {d : ℝ} (hφ : DifferentiableAt ℝ φ z)
    (hd : HasDerivAt (fun s : ℝ ↦ φ (z + (s - z j) • EuclideanSpace.single j (1 : ℝ))) d (z j)) :
    fderiv ℝ φ z (EuclideanSpace.single j (1 : ℝ)) = d := by
  have hp : HasDerivAt (fun s : ℝ ↦ z + (s - z j) • EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) (z j) := by
    simpa using ((hasDerivAt_id (z j)).sub_const (z j)).smul_const
      (EuclideanSpace.single j (1 : ℝ)) |>.const_add z
  exact (hφ.hasFDerivAt.comp_hasDerivAt_of_eq (z j) hp (by simp)).unique hd

/-- **Exact componentwise defect identity.** Under the partial-derivative hypotheses of
`invarianceDefect_layer_eq_zero_iff`, `Dynamics.invarianceDefect` of `cmShiftedGraph a h k`
evaluates coordinatewise to `(cmResidualH, cmResidualK)`. -/
theorem invarianceDefect_cmShiftedGraph_eq {f f' : ℝ → ℝ} {a : ℝ}
    {h h_x h_l1 k k_x k_l1 : ℝ → ℝ → ℝ → ℝ} {z : LayerCenterSpace}
    (hh_diff : DifferentiableAt ℝ (fun w : LayerCenterSpace ↦ h (w 0) (w 1) (w 2)) z)
    (hk_diff : DifferentiableAt ℝ (fun w : LayerCenterSpace ↦ k (w 0) (w 1) (w 2)) z)
    (hhx : HasDerivAt (fun s ↦ h s (z 1) (z 2)) (h_x (z 0) (z 1) (z 2)) (z 0))
    (hhl : HasDerivAt (fun s ↦ h (z 0) s (z 2)) (h_l1 (z 0) (z 1) (z 2)) (z 1))
    (hkx : HasDerivAt (fun s ↦ k s (z 1) (z 2)) (k_x (z 0) (z 1) (z 2)) (z 0))
    (hkl : HasDerivAt (fun s ↦ k (z 0) s (z 2)) (k_l1 (z 0) (z 1) (z 2)) (z 1)) :
    Dynamics.invarianceDefect layerCenterCLM layerHyperbolicCLM
        (layerCenterNL f' a) (layerHyperbolicNL f f' a)
        (cmShiftedGraph a h k) (fderiv ℝ (cmShiftedGraph a h k) z) z =
      WithLp.toLp 2 ![cmResidualH f f' h h_x h_l1 k (z 0) (z 1) (z 2),
        cmResidualK f' h k k_x k_l1 (z 0) (z 1) (z 2)] := by
  have h0_diff : DifferentiableAt ℝ (fun w : LayerCenterSpace ↦ cmShiftedGraph a h k w 0) z :=
    hh_diff.sub
      ((differentiableAt_const a).mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiableAt)
  have h1_diff : DifferentiableAt ℝ (fun w : LayerCenterSpace ↦ cmShiftedGraph a h k w 1) z :=
    hk_diff.sub (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).differentiableAt
  have hφ_diff : DifferentiableAt ℝ (cmShiftedGraph a h k) z := by
    rw [differentiableAt_euclidean]
    intro i; fin_cases i <;> assumption
  have he0 : fderiv ℝ (fun w : LayerCenterSpace ↦ cmShiftedGraph a h k w 0) z
      (EuclideanSpace.single 0 (1 : ℝ)) = h_x (z 0) (z 1) (z 2) - a :=
    fderiv_euclidean_single_eq h0_diff (by
      simpa [cmShiftedGraph_apply_0] using hhx.fun_sub ((hasDerivAt_id (z 0)).const_mul a))
  have he1 : fderiv ℝ (fun w : LayerCenterSpace ↦ cmShiftedGraph a h k w 0) z
      (EuclideanSpace.single 1 (1 : ℝ)) = h_l1 (z 0) (z 1) (z 2) :=
    fderiv_euclidean_single_eq h0_diff (by
      simpa [cmShiftedGraph_apply_0] using hhl.sub_const (a * z 0))
  have hf0 : fderiv ℝ (fun w : LayerCenterSpace ↦ cmShiftedGraph a h k w 1) z
      (EuclideanSpace.single 0 (1 : ℝ)) = k_x (z 0) (z 1) (z 2) :=
    fderiv_euclidean_single_eq h1_diff (by
      simpa [cmShiftedGraph_apply_1] using hkx.sub_const (z 1))
  have hf1 : fderiv ℝ (fun w : LayerCenterSpace ↦ cmShiftedGraph a h k w 1) z
      (EuclideanSpace.single 1 (1 : ℝ)) = k_l1 (z 0) (z 1) (z 2) - 1 :=
    fderiv_euclidean_single_eq h1_diff (by
      simpa [cmShiftedGraph_apply_1] using hkl.fun_sub (hasDerivAt_id (z 1)))
  have hcomp_coord (i : Fin 2) :
      ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i).comp (fderiv ℝ (cmShiftedGraph a h k) z)) =
        fderiv ℝ (fun w : LayerCenterSpace ↦ cmShiftedGraph a h k w i) z :=
    ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt.comp z hφ_diff.hasFDerivAt).fderiv.symm
  have hv : layerCenterCLM z + layerCenterNL f' a (z, cmShiftedGraph a h k z) =
      (z 2 * (h (z 0) (z 1) (z 2) + z 1)) • EuclideanSpace.single 0 (1 : ℝ) +
        (-z 2 * f' (z 0) * k (z 0) (z 1) (z 2)) • EuclideanSpace.single 1 (1 : ℝ) := by
    ext i
    fin_cases i <;> simp
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · rw [Dynamics.invarianceDefect_apply, PiLp.sub_apply, PiLp.sub_apply, hv]
    have h0eq := DFunLike.congr_fun (hcomp_coord 0)
      ((z 2 * (h (z 0) (z 1) (z 2) + z 1)) • EuclideanSpace.single 0 (1 : ℝ) +
        (-z 2 * f' (z 0) * k (z 0) (z 1) (z 2)) • EuclideanSpace.single 1 (1 : ℝ))
    simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply] at h0eq
    rw [h0eq, map_add, map_smul, map_smul, he0, he1, smul_eq_mul, smul_eq_mul,
      layerHyperbolicCLM_apply_0, layerHyperbolicNL_apply_0]
    simp [cmShiftedGraph_apply_0, cmResidualH_def]
    ring
  · rw [Dynamics.invarianceDefect_apply, PiLp.sub_apply, PiLp.sub_apply, hv]
    have h1eq := DFunLike.congr_fun (hcomp_coord 1)
      ((z 2 * (h (z 0) (z 1) (z 2) + z 1)) • EuclideanSpace.single 0 (1 : ℝ) +
        (-z 2 * f' (z 0) * k (z 0) (z 1) (z 2)) • EuclideanSpace.single 1 (1 : ℝ))
    simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply] at h1eq
    rw [h1eq, map_add, map_smul, map_smul, hf0, hf1, smul_eq_mul, smul_eq_mul,
      layerHyperbolicCLM_apply_1, layerHyperbolicNL_apply_1]
    simp [cmShiftedGraph_apply_1, cmResidualK_def]
    ring

/-- **Exact equivalence with `Dynamics.invarianceDefect`.** If `(h, k)` is differentiable at
`z = (x, λ₁, ε)` with `x`- and `λ₁`-partial derivatives `(h_x, k_x)` and `(h_l1, k_l1)`, then the
general center-manifold `Dynamics.invarianceDefect` of the shifted graph `cmShiftedGraph a h k`
vanishes at `z` if and only if both `cmResidualH` and `cmResidualK` vanish at `(z 0, z 1, z 2)`. -/
theorem invarianceDefect_layer_eq_zero_iff {f f' : ℝ → ℝ} {a : ℝ}
    {h h_x h_l1 k k_x k_l1 : ℝ → ℝ → ℝ → ℝ} {z : LayerCenterSpace}
    (hh_diff : DifferentiableAt ℝ (fun w : LayerCenterSpace ↦ h (w 0) (w 1) (w 2)) z)
    (hk_diff : DifferentiableAt ℝ (fun w : LayerCenterSpace ↦ k (w 0) (w 1) (w 2)) z)
    (hhx : HasDerivAt (fun s ↦ h s (z 1) (z 2)) (h_x (z 0) (z 1) (z 2)) (z 0))
    (hhl : HasDerivAt (fun s ↦ h (z 0) s (z 2)) (h_l1 (z 0) (z 1) (z 2)) (z 1))
    (hkx : HasDerivAt (fun s ↦ k s (z 1) (z 2)) (k_x (z 0) (z 1) (z 2)) (z 0))
    (hkl : HasDerivAt (fun s ↦ k (z 0) s (z 2)) (k_l1 (z 0) (z 1) (z 2)) (z 1)) :
    Dynamics.invarianceDefect layerCenterCLM layerHyperbolicCLM
        (layerCenterNL f' a) (layerHyperbolicNL f f' a)
        (cmShiftedGraph a h k) (fderiv ℝ (cmShiftedGraph a h k) z) z = 0 ↔
      cmResidualH f f' h h_x h_l1 k (z 0) (z 1) (z 2) = 0 ∧
      cmResidualK f' h k k_x k_l1 (z 0) (z 1) (z 2) = 0 := by
  rw [invarianceDefect_cmShiftedGraph_eq hh_diff hk_diff hhx hhl hkx hkl]
  constructor
  · intro h0
    have ha := congrArg (fun w : LayerHyperbolicSpace ↦ w 0) h0
    have hb := congrArg (fun w : LayerHyperbolicSpace ↦ w 1) h0
    simpa using And.intro ha hb
  · rintro ⟨ha, hb⟩
    refine PiLp.ext fun i ↦ ?_
    fin_cases i
    · simpa using ha
    · simpa using hb

private lemma hasDerivAt_comp_pair {x l1 : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {gx gl dx dl τ : ℝ}
    (hx : HasDerivAt x dx τ) (hl : HasDerivAt l1 dl τ)
    (hg_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ g p.1 p.2) (x τ, l1 τ))
    (hgx : HasDerivAt (fun s ↦ g s (l1 τ)) gx (x τ))
    (hgl : HasDerivAt (fun s ↦ g (x τ) s) gl (l1 τ)) :
    HasDerivAt (fun s ↦ g (x s) (l1 s)) (gx * dx + gl * dl) τ := by
  let e : LayerHyperbolicSpace →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).prod (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
  have he_pt : e (WithLp.toLp 2 ![x τ, l1 τ]) = (x τ, l1 τ) := by simp [e]
  have hge : DifferentiableAt ℝ (fun w : LayerHyperbolicSpace ↦ g (w 0) (w 1))
      (WithLp.toLp 2 ![x τ, l1 τ]) := by
    rw [← he_pt] at hg_diff
    exact hg_diff.comp (WithLp.toLp 2 ![x τ, l1 τ]) e.differentiableAt
  have hcurve : HasDerivAt (fun s ↦ WithLp.toLp 2 ![x s, l1 s])
      (WithLp.toLp 2 ![dx, dl]) τ :=
    hasDerivAt_euclideanSpace_fin2.mpr ⟨hx, hl⟩
  have hcomp : HasDerivAt (fun s ↦ g (x s) (l1 s))
      ((fderiv ℝ (fun w : LayerHyperbolicSpace ↦ g (w 0) (w 1))
        (WithLp.toLp 2 ![x τ, l1 τ])) (WithLp.toLp 2 ![dx, dl])) τ := by
    simpa [Function.comp_def] using hge.hasFDerivAt.comp_hasDerivAt τ hcurve
  have hpx : (fderiv ℝ (fun w : LayerHyperbolicSpace ↦ g (w 0) (w 1))
      (WithLp.toLp 2 ![x τ, l1 τ])) (EuclideanSpace.single 0 (1 : ℝ)) = gx := by
    have hp : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 ![s, l1 τ])
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (x τ) := by
      rw [show EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = WithLp.toLp 2 ![1, 0] from
        PiLp.ext fun i ↦ by fin_cases i <;> simp, hasDerivAt_euclideanSpace_fin2]
      exact ⟨hasDerivAt_id' (x τ), hasDerivAt_const (x τ) (l1 τ)⟩
    have h0 := hge.hasFDerivAt.comp_hasDerivAt_of_eq (x τ) hp (by ext i; fin_cases i <;> simp)
    exact h0.unique hgx
  have hpl : (fderiv ℝ (fun w : LayerHyperbolicSpace ↦ g (w 0) (w 1))
      (WithLp.toLp 2 ![x τ, l1 τ])) (EuclideanSpace.single 1 (1 : ℝ)) = gl := by
    have hp : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 ![x τ, s])
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (l1 τ) := by
      rw [show EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = WithLp.toLp 2 ![0, 1] from
        PiLp.ext fun i ↦ by fin_cases i <;> simp, hasDerivAt_euclideanSpace_fin2]
      exact ⟨hasDerivAt_const (l1 τ) (x τ), hasDerivAt_id' (l1 τ)⟩
    have h1 := hge.hasFDerivAt.comp_hasDerivAt_of_eq (l1 τ) hp (by ext i; fin_cases i <;> simp)
    exact h1.unique hgl
  refine hcomp.congr_deriv ?_
  have hsplit : WithLp.toLp 2 ![dx, dl] =
      dx • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        dl • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  rw [hsplit, map_add, map_smul, map_smul, hpx, hpl, smul_eq_mul, smul_eq_mul]
  ring

/-- **Trajectory lifting onto the invariant manifold.** Any solution `(x(τ), λ₁(τ))` of the
reduced 2D system `x' = ε (h(x, λ₁, ε) + λ₁)`, `λ₁' = -ε f'(x) k(x, λ₁, ε)` lifts via
`y(τ) = h(x(τ), λ₁(τ), ε)` and `λ₂(τ) = k(x(τ), λ₁(τ), ε)` to an exact trajectory of the 5D
layer system `layerVectorField f f'` whenever `(h, k)` solves `cmResidualH = 0` and
`cmResidualK = 0`. -/
theorem hasDerivAt_layer_of_cmResidual_eq_zero {f f' x l1 : ℝ → ℝ}
    {h h_x h_l1 k k_x k_l1 : ℝ → ℝ → ℝ → ℝ} {ε τ : ℝ}
    (hx : HasDerivAt x (ε * (h (x τ) (l1 τ) ε + l1 τ)) τ)
    (hl1 : HasDerivAt l1 (-ε * f' (x τ) * k (x τ) (l1 τ) ε) τ)
    (hh_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ h p.1 p.2 ε) (x τ, l1 τ))
    (hk_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ k p.1 p.2 ε) (x τ, l1 τ))
    (hhx : HasDerivAt (fun s ↦ h s (l1 τ) ε) (h_x (x τ) (l1 τ) ε) (x τ))
    (hhl : HasDerivAt (fun s ↦ h (x τ) s ε) (h_l1 (x τ) (l1 τ) ε) (l1 τ))
    (hkx : HasDerivAt (fun s ↦ k s (l1 τ) ε) (k_x (x τ) (l1 τ) ε) (x τ))
    (hkl : HasDerivAt (fun s ↦ k (x τ) s ε) (k_l1 (x τ) (l1 τ) ε) (l1 τ))
    (hresH : cmResidualH f f' h h_x h_l1 k (x τ) (l1 τ) ε = 0)
    (hresK : cmResidualK f' h k k_x k_l1 (x τ) (l1 τ) ε = 0) :
    HasDerivAt
      (fun s ↦ (WithLp.toLp 2 ![x s, l1 s, ε],
        WithLp.toLp 2 ![h (x s) (l1 s) ε, k (x s) (l1 s) ε]))
      (layerVectorField f f'
        (WithLp.toLp 2 ![x τ, l1 τ, ε],
          WithLp.toLp 2 ![h (x τ) (l1 τ) ε, k (x τ) (l1 τ) ε])) τ := by
  have hy_deriv := hasDerivAt_comp_pair (g := fun u v ↦ h u v ε) hx hl1 hh_diff hhx hhl
  have hk_deriv := hasDerivAt_comp_pair (g := fun u v ↦ k u v ε) hx hl1 hk_diff hkx hkl
  rw [cmResidualH_def, sub_eq_zero] at hresH
  rw [cmResidualK_def, sub_eq_zero] at hresK
  have hc : HasDerivAt (fun s ↦ WithLp.toLp 2 ![x s, l1 s, ε])
      (WithLp.toLp 2 ![ε * (h (x τ) (l1 τ) ε + l1 τ),
        -ε * f' (x τ) * k (x τ) (l1 τ) ε, 0]) τ := by
    rw [hasDerivAt_euclideanSpace_fin3]
    exact ⟨hx, hl1, hasDerivAt_const τ ε⟩
  have hh : HasDerivAt (fun s ↦ WithLp.toLp 2 ![h (x s) (l1 s) ε, k (x s) (l1 s) ε])
      (WithLp.toLp 2 ![f (x τ) - h (x τ) (l1 τ) ε, k (x τ) (l1 τ) ε - l1 τ]) τ := by
    rw [hasDerivAt_euclideanSpace_fin2]
    exact ⟨hresH ▸ hy_deriv, hresK ▸ hk_deriv⟩
  exact hc.prodMk hh

end InvariancePDE

/-! ### 3. General Order-by-Order `ε`-Expansion Through `O(ε²)` for Arbitrary `C³` Force `f` -/

section GeneralExpansion

/-- Zeroth-order `ε`-expansion coefficient `h₀(x, λ₁) = f(x)` for the fast variable `y`. -/
def cmH0 (f : ℝ → ℝ) (x _l1 : ℝ) : ℝ := f x

/-- Zeroth-order `ε`-expansion coefficient `k₀(x, λ₁) = λ₁` for the fast multiplier `λ₂`. -/
def cmK0 (_x l1 : ℝ) : ℝ := l1

/-- First-order `ε`-expansion coefficient `h₁(x, λ₁) = -f'(x) (f(x) + λ₁)`. -/
def cmH1 (f f' : ℝ → ℝ) (x l1 : ℝ) : ℝ := -f' x * (f x + l1)

/-- First-order `ε`-expansion coefficient `k₁(x, λ₁) = -f'(x) λ₁`. -/
def cmK1 (f' : ℝ → ℝ) (x l1 : ℝ) : ℝ := -f' x * l1

/-- Second-order `ε`-expansion coefficient
`h₂(x, λ₁) = f''(x) (f(x) + λ₁)^2 + (f'(x))^2 (2 f(x) + λ₁)`. -/
def cmH2 (f f' f'' : ℝ → ℝ) (x l1 : ℝ) : ℝ :=
  f'' x * (f x + l1) ^ 2 + f' x ^ 2 * (2 * f x + l1)

/-- Second-order `ε`-expansion coefficient
`k₂(x, λ₁) = -f''(x) λ₁ (f(x) + λ₁) + 2 (f'(x))^2 λ₁`. -/
def cmK2 (f f' f'' : ℝ → ℝ) (x l1 : ℝ) : ℝ :=
  -f'' x * l1 * (f x + l1) + 2 * f' x ^ 2 * l1

/-- Quadratic `ε`-expansion `h^{(2)}(x, λ₁, ε) = h₀ + ε h₁ + ε^2 h₂`. -/
def cmHApprox2 (f f' f'' : ℝ → ℝ) (x l1 eps : ℝ) : ℝ :=
  cmH0 f x l1 + eps * cmH1 f f' x l1 + eps ^ 2 * cmH2 f f' f'' x l1

/-- Quadratic `ε`-expansion `k^{(2)}(x, λ₁, ε) = k₀ + ε k₁ + ε^2 k₂`. -/
def cmKApprox2 (f f' f'' : ℝ → ℝ) (x l1 eps : ℝ) : ℝ :=
  cmK0 x l1 + eps * cmK1 f' x l1 + eps ^ 2 * cmK2 f f' f'' x l1

lemma cmH0_def (f : ℝ → ℝ) (x l1 : ℝ) : cmH0 f x l1 = f x := rfl
lemma cmK0_def (x l1 : ℝ) : cmK0 x l1 = l1 := rfl
lemma cmH1_def (f f' : ℝ → ℝ) (x l1 : ℝ) : cmH1 f f' x l1 = -f' x * (f x + l1) := rfl
lemma cmK1_def (f' : ℝ → ℝ) (x l1 : ℝ) : cmK1 f' x l1 = -f' x * l1 := rfl
lemma cmH2_def (f f' f'' : ℝ → ℝ) (x l1 : ℝ) :
    cmH2 f f' f'' x l1 = f'' x * (f x + l1) ^ 2 + f' x ^ 2 * (2 * f x + l1) := rfl
lemma cmK2_def (f f' f'' : ℝ → ℝ) (x l1 : ℝ) :
    cmK2 f f' f'' x l1 = -f'' x * l1 * (f x + l1) + 2 * f' x ^ 2 * l1 := rfl
lemma cmHApprox2_def (f f' f'' : ℝ → ℝ) (x l1 eps : ℝ) :
    cmHApprox2 f f' f'' x l1 eps =
      cmH0 f x l1 + eps * cmH1 f f' x l1 + eps ^ 2 * cmH2 f f' f'' x l1 := rfl
lemma cmKApprox2_def (f f' f'' : ℝ → ℝ) (x l1 eps : ℝ) :
    cmKApprox2 f f' f'' x l1 eps =
      cmK0 x l1 + eps * cmK1 f' x l1 + eps ^ 2 * cmK2 f f' f'' x l1 := rfl

/-- Explicit `x`-partial derivative of `cmHApprox2`. -/
noncomputable def cmHApprox2DerivX (f f' f'' f''' : ℝ → ℝ) (x l1 eps : ℝ) : ℝ :=
  f' x + eps * (-f'' x * (f x + l1) - f' x ^ 2) +
    eps ^ 2 * (f''' x * (f x + l1) ^ 2 + 2 * f'' x * (f x + l1) * f' x +
      2 * f' x * f'' x * (2 * f x + l1) + f' x ^ 2 * (2 * f' x))

/-- Explicit `λ₁`-partial derivative of `cmHApprox2`. -/
noncomputable def cmHApprox2DerivL1 (f f' f'' : ℝ → ℝ) (x l1 eps : ℝ) : ℝ :=
  eps * (-f' x) + eps ^ 2 * (2 * f'' x * (f x + l1) + f' x ^ 2)

/-- Explicit `x`-partial derivative of `cmKApprox2`. -/
noncomputable def cmKApprox2DerivX (f f' f'' f''' : ℝ → ℝ) (x l1 eps : ℝ) : ℝ :=
  eps * (-f'' x * l1) +
    eps ^ 2 * (-f''' x * l1 * (f x + l1) - f'' x * l1 * f' x + 4 * f' x * f'' x * l1)

/-- Explicit `λ₁`-partial derivative of `cmKApprox2`. -/
noncomputable def cmKApprox2DerivL1 (f f' f'' : ℝ → ℝ) (x l1 eps : ℝ) : ℝ :=
  1 + eps * (-f' x) + eps ^ 2 * (-f'' x * (f x + l1) - f'' x * l1 + 2 * f' x ^ 2)

private lemma hasDerivAt_cmHApprox2_x {f f' f'' f''' : ℝ → ℝ} {x l1 eps : ℝ}
    (hf : HasDerivAt f (f' x) x) (hf' : HasDerivAt f' (f'' x) x)
    (hf'' : HasDerivAt f'' (f''' x) x) :
    HasDerivAt (fun s ↦ cmHApprox2 f f' f'' s l1 eps)
      (cmHApprox2DerivX f f' f'' f''' x l1 eps) x := by
  have h1 : HasDerivAt (fun s ↦ cmH1 f f' s l1)
      (-f'' x * (f x + l1) + -f' x * f' x) x :=
    (hf'.neg).mul (hf.add_const l1)
  have h2a : HasDerivAt (fun s ↦ f'' s * (f s + l1) ^ 2)
      (f''' x * (f x + l1) ^ 2 + f'' x * (2 * (f x + l1) ^ 1 * f' x)) x :=
    hf''.mul ((hf.add_const l1).pow 2)
  have h2b : HasDerivAt (fun s ↦ f' s ^ 2 * (2 * f s + l1))
      ((2 * f' x ^ 1 * f'' x) * (2 * f x + l1) + f' x ^ 2 * (2 * f' x)) x :=
    (hf'.pow 2).mul ((hf.const_mul 2).add_const l1)
  have h2 : HasDerivAt (fun s ↦ cmH2 f f' f'' s l1)
      ((f''' x * (f x + l1) ^ 2 + f'' x * (2 * (f x + l1) ^ 1 * f' x)) +
        ((2 * f' x ^ 1 * f'' x) * (2 * f x + l1) + f' x ^ 2 * (2 * f' x))) x :=
    h2a.add h2b
  have hsum := (hf.add (h1.const_mul eps)).add (h2.const_mul (eps ^ 2))
  refine hsum.congr_deriv ?_
  simp only [pow_one, cmHApprox2DerivX]
  ring

private lemma hasDerivAt_cmHApprox2_l1 (f f' f'' : ℝ → ℝ) (x l1 eps : ℝ) :
    HasDerivAt (fun s ↦ cmHApprox2 f f' f'' x s eps) (cmHApprox2DerivL1 f f' f'' x l1 eps) l1 := by
  have h1 : HasDerivAt (fun s ↦ cmH1 f f' x s) (-f' x * 1) l1 := by
    simpa [cmH1_def] using ((hasDerivAt_const l1 (f x)).add (hasDerivAt_id l1)).const_mul (-f' x)
  have h2a : HasDerivAt (fun s ↦ f'' x * (f x + s) ^ 2)
      (f'' x * (2 * (f x + l1) ^ 1 * 1)) l1 := by
    simpa using (((hasDerivAt_const l1 (f x)).add (hasDerivAt_id l1)).pow 2).const_mul (f'' x)
  have h2b : HasDerivAt (fun s ↦ f' x ^ 2 * (2 * f x + s)) (f' x ^ 2 * 1) l1 := by
    simpa using ((hasDerivAt_const l1 (2 * f x)).add (hasDerivAt_id l1)).const_mul (f' x ^ 2)
  have hsum := ((hasDerivAt_const l1 (f x)).add (h1.const_mul eps)).add
    ((h2a.add h2b).const_mul (eps ^ 2))
  refine hsum.congr_deriv ?_
  simp only [pow_one, cmHApprox2DerivL1]
  ring

private lemma hasDerivAt_cmKApprox2_x {f f' f'' f''' : ℝ → ℝ} {x l1 eps : ℝ}
    (hf : HasDerivAt f (f' x) x) (hf' : HasDerivAt f' (f'' x) x)
    (hf'' : HasDerivAt f'' (f''' x) x) :
    HasDerivAt (fun s ↦ cmKApprox2 f f' f'' s l1 eps)
      (cmKApprox2DerivX f f' f'' f''' x l1 eps) x := by
  have h1 : HasDerivAt (fun s ↦ cmK1 f' s l1) (-f'' x * l1) x := by
    simpa [cmK1_def] using (hf'.neg).mul_const l1
  have h2a : HasDerivAt (fun s ↦ -f'' s * l1 * (f s + l1))
      (((-f''' x) * l1) * (f x + l1) + (-f'' x * l1) * f' x) x :=
    ((hf''.neg).mul_const l1).mul (hf.add_const l1)
  have h2b : HasDerivAt (fun s ↦ 2 * f' s ^ 2 * l1) (2 * (2 * f' x ^ 1 * f'' x) * l1) x :=
    (((hf'.pow 2).const_mul 2).mul_const l1)
  have hsum := ((hasDerivAt_const x l1).add (h1.const_mul eps)).add
    ((h2a.add h2b).const_mul (eps ^ 2))
  refine hsum.congr_deriv ?_
  simp only [pow_one, cmKApprox2DerivX]
  ring

private lemma hasDerivAt_cmKApprox2_l1 (f f' f'' : ℝ → ℝ) (x l1 eps : ℝ) :
    HasDerivAt (fun s ↦ cmKApprox2 f f' f'' x s eps) (cmKApprox2DerivL1 f f' f'' x l1 eps) l1 := by
  have h1 : HasDerivAt (fun s ↦ cmK1 f' x s) (-f' x * 1) l1 := by
    simpa [cmK1_def] using (hasDerivAt_id l1).const_mul (-f' x)
  have h2a : HasDerivAt (fun s ↦ -f'' x * s * (f x + s))
      ((-f'' x * 1) * (f x + l1) + (-f'' x * l1) * 1) l1 :=
    ((hasDerivAt_id l1).const_mul (-f'' x)).mul (hasDerivAt_id l1 |>.const_add (f x))
  have h2b : HasDerivAt (fun s ↦ 2 * f' x ^ 2 * s) (2 * f' x ^ 2 * 1) l1 :=
    (hasDerivAt_id l1).const_mul (2 * f' x ^ 2)
  have hsum := ((hasDerivAt_id l1).add (h1.const_mul eps)).add ((h2a.add h2b).const_mul (eps ^ 2))
  refine hsum.congr_deriv ?_
  simp only [cmKApprox2DerivL1]
  ring

private lemma contDiff3_derivs {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) :
    Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧ Differentiable ℝ (deriv (deriv f)) := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf'2 : ContDiff ℝ 2 (deriv f) :=
    ((contDiff_succ_iff_deriv (n := (2 : ℕ∞ω))).mp hf).2.2
  have hf'1 : Differentiable ℝ (deriv f) := hf'2.differentiable (by norm_num)
  have hf''1 : ContDiff ℝ 1 (deriv (deriv f)) :=
    ((contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mp hf'2).2.2
  exact ⟨hf1, hf'1, hf''1.differentiable (by norm_num)⟩

/-- **Exact `O(ε³)` residual factorization for `cmHApprox2`.** For every `C³` force `f`, the
first invariance residual `cmResidualH` evaluated on `(cmHApprox2, cmKApprox2)` vanishes to order
`ε²` and factors cleanly as `ε ^ 3 * (...)`. -/
theorem cmResidualH_approx2_eq_mul_eps_cube (f : ℝ → ℝ) (hf : ContDiff ℝ 3 f)
    (x l1 eps : ℝ) :
    let f' := deriv f
    let f'' := deriv f'
    let f''' := deriv f''
    let hx := cmHApprox2DerivX f f' f'' f'''
    let hl1 := cmHApprox2DerivL1 f f' f''
    let h1 := cmH1 f f' x l1
    let h2 := cmH2 f f' f'' x l1
    let k1 := cmK1 f' x l1
    let k2 := cmK2 f f' f'' x l1
    let hx0 := f' x
    let hx1 := -f'' x * (f x + l1) - f' x ^ 2
    let hx2 := f''' x * (f x + l1) ^ 2 + 2 * f'' x * (f x + l1) * f' x +
      2 * f' x * f'' x * (2 * f x + l1) + 2 * f' x ^ 3
    let hl11 := -f' x
    let hl12 := 2 * f'' x * (f x + l1) + f' x ^ 2
    HasDerivAt (fun s ↦ cmHApprox2 f f' f'' s l1 eps) (hx x l1 eps) x ∧
    HasDerivAt (fun s ↦ cmHApprox2 f f' f'' x s eps) (hl1 x l1 eps) l1 ∧
    cmResidualH f f' (cmHApprox2 f f' f'') hx hl1 (cmKApprox2 f f' f'') x l1 eps =
      eps ^ 3 * ((hx0 * h2 + hx1 * h1 + hx2 * (f x + l1) - f' x * (hl11 * k1 + hl12 * l1)) +
        eps * (hx1 * h2 + hx2 * h1 - f' x * (hl11 * k2 + hl12 * k1)) +
        eps ^ 2 * (hx2 * h2 - f' x * (hl12 * k2))) := by
  dsimp only
  obtain ⟨hf1, hf'1, hf''d⟩ := contDiff3_derivs hf
  refine ⟨hasDerivAt_cmHApprox2_x (hf1 x).hasDerivAt (hf'1 x).hasDerivAt (hf''d x).hasDerivAt,
    hasDerivAt_cmHApprox2_l1 f (deriv f) (deriv (deriv f)) x l1 eps, ?_⟩
  simp only [cmResidualH_def, cmHApprox2_def, cmKApprox2_def, cmH0_def, cmK0_def, cmH1_def,
    cmK1_def, cmH2_def, cmK2_def, cmHApprox2DerivX, cmHApprox2DerivL1]
  ring

/-- **Exact `O(ε³)` residual factorization for `cmKApprox2`.** For every `C³` force `f`, the
second invariance residual `cmResidualK` evaluated on `(cmHApprox2, cmKApprox2)` vanishes to order
`ε²` and factors cleanly as `ε ^ 3 * (...)`. -/
theorem cmResidualK_approx2_eq_mul_eps_cube (f : ℝ → ℝ) (hf : ContDiff ℝ 3 f)
    (x l1 eps : ℝ) :
    let f' := deriv f
    let f'' := deriv f'
    let f''' := deriv f''
    let kx := cmKApprox2DerivX f f' f'' f'''
    let kl1 := cmKApprox2DerivL1 f f' f''
    let h1 := cmH1 f f' x l1
    let h2 := cmH2 f f' f'' x l1
    let k1 := cmK1 f' x l1
    let k2 := cmK2 f f' f'' x l1
    let kx1 := -f'' x * l1
    let kx2 := -f''' x * l1 * (f x + l1) - f'' x * l1 * f' x + 4 * f' x * f'' x * l1
    let kl11 := -f' x
    let kl12 := -f'' x * (f x + l1) - f'' x * l1 + 2 * f' x ^ 2
    HasDerivAt (fun s ↦ cmKApprox2 f f' f'' s l1 eps) (kx x l1 eps) x ∧
    HasDerivAt (fun s ↦ cmKApprox2 f f' f'' x s eps) (kl1 x l1 eps) l1 ∧
    cmResidualK f' (cmHApprox2 f f' f'') (cmKApprox2 f f' f'') kx kl1 x l1 eps =
      eps ^ 3 * ((kx1 * h1 + kx2 * (f x + l1) - f' x * (k2 + kl11 * k1 + kl12 * l1)) +
        eps * (kx1 * h2 + kx2 * h1 - f' x * (kl11 * k2 + kl12 * k1)) +
        eps ^ 2 * (kx2 * h2 - f' x * (kl12 * k2))) := by
  dsimp only
  obtain ⟨hf1, hf'1, hf''d⟩ := contDiff3_derivs hf
  refine ⟨hasDerivAt_cmKApprox2_x (hf1 x).hasDerivAt (hf'1 x).hasDerivAt (hf''d x).hasDerivAt,
    hasDerivAt_cmKApprox2_l1 f (deriv f) (deriv (deriv f)) x l1 eps, ?_⟩
  simp only [cmResidualK_def, cmHApprox2_def, cmKApprox2_def, cmH0_def, cmK0_def, cmH1_def,
    cmK1_def, cmH2_def, cmK2_def, cmKApprox2DerivX, cmKApprox2DerivL1]
  ring

private lemma quad_coeff_eq_zero_of_isBigO_cube {a₀ a₁ a₂ : ℝ} {q : ℝ → ℝ}
    (hq_bdd : q =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)))
    (hq : (fun eps : ℝ ↦ a₀ + eps * a₁ + eps ^ 2 * a₂ + eps ^ 3 * q eps) =O[𝓝 (0 : ℝ)]
      (fun eps : ℝ ↦ eps ^ 3)) :
    a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 := by
  have hq3 : (fun eps : ℝ ↦ eps ^ 3 * q eps) =O[𝓝 (0 : ℝ)] (fun eps : ℝ ↦ eps ^ 3) := by
    simpa using (isBigO_refl (fun eps : ℝ ↦ eps ^ 3) (𝓝 (0 : ℝ))).mul hq_bdd
  have hsub : (fun eps : ℝ ↦ a₀ + eps * a₁ + eps ^ 2 * a₂) =O[𝓝 (0 : ℝ)]
      (fun eps : ℝ ↦ eps ^ 3) :=
    (hq.sub hq3).congr_left fun eps ↦ by ring
  obtain ⟨C, hC⟩ := hsub.bound
  rw [Metric.eventually_nhds_iff] at hC
  obtain ⟨δ, hδ, hball⟩ := hC
  have ha0 : a₀ = 0 := by simpa using hball (y := 0) (by simpa [dist_self] using hδ)
  subst ha0
  have hle (eps : ℝ) (he0 : 0 < eps) (hed : eps < δ) : |eps * a₁ + eps ^ 2 * a₂| ≤ C * eps ^ 3 := by
    simpa [Real.norm_eq_abs, abs_of_pos he0] using
      hball (y := eps) (by simpa [Real.dist_eq, abs_of_pos he0] using hed)
  have hC0 : 0 ≤ C := by
    have h1 := hle (δ / 2) (by linarith) (by linarith)
    nlinarith [abs_nonneg (δ / 2 * a₁ + (δ / 2) ^ 2 * a₂), pow_pos (by linarith : 0 < δ / 2) 3]
  have ha1 : a₁ = 0 := by
    by_contra hne
    set M : ℝ := |a₂| + C + 1
    set eps : ℝ := min (δ / 2) (min 1 (|a₁| / (4 * M)))
    have hM : 0 < M := by positivity
    have he0 : 0 < eps := lt_min (by linarith) (lt_min one_pos (by positivity))
    have hed : eps < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have he1 : eps ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have heM : eps * M ≤ |a₁| / 4 :=
      (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hM.le).trans_eq
        (by field_simp)
    have hbound := hle eps he0 hed
    have htri : eps * |a₁| - eps ^ 2 * |a₂| ≤ |eps * a₁ + eps ^ 2 * a₂| := by
      have h := abs_sub_abs_le_abs_sub (eps * a₁) (-(eps ^ 2 * a₂))
      rw [sub_neg_eq_add, abs_neg, abs_mul, abs_mul, abs_pow, abs_of_pos he0] at h; exact h
    have hrem : eps * |a₁| ≤ eps ^ 2 * |a₂| + C * eps ^ 3 := by linarith
    have hdiv : |a₁| ≤ eps * (|a₂| + C * eps) := by
      have hsq : eps ^ 2 * |a₂| + C * eps ^ 3 = eps * (eps * (|a₂| + C * eps)) := by ring
      nlinarith [sq_nonneg eps]
    have hstep : |a₁| ≤ eps * M :=
      hdiv.trans (mul_le_mul_of_nonneg_left (by nlinarith) he0.le)
    linarith [abs_pos.mpr hne]
  subst ha1
  have ha2 : a₂ = 0 := by
    by_contra hne
    set eps : ℝ := min (δ / 2) (|a₂| / (2 * (C + 1)))
    have he0 : 0 < eps := lt_min (by linarith) (by positivity)
    have hed : eps < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have heC : eps * (C + 1) ≤ |a₂| / 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq (by field_simp)
    have hbound := hle eps he0 hed
    simp only [mul_zero, zero_add, abs_mul, abs_pow, abs_of_pos he0] at hbound
    have hleC : |a₂| ≤ C * eps := by nlinarith [sq_pos_of_pos he0]
    nlinarith [abs_pos.mpr hne]
  exact ⟨rfl, rfl, ha2⟩

private lemma deriv_quad_eps {g₀ g₁ g₂ : ℝ → ℝ} {t eps : ℝ}
    (hg₀ : DifferentiableAt ℝ g₀ t) (hg₁ : DifferentiableAt ℝ g₁ t)
    (hg₂ : DifferentiableAt ℝ g₂ t) :
    deriv (fun s ↦ g₀ s + eps * g₁ s + eps ^ 2 * g₂ s) t =
      deriv g₀ t + eps * deriv g₁ t + eps ^ 2 * deriv g₂ t :=
  ((hg₀.hasDerivAt.add (hg₁.hasDerivAt.const_mul eps)).add
    (hg₂.hasDerivAt.const_mul (eps ^ 2))).deriv

private lemma isBigO_quad_one (c₀ c₁ c₂ : ℝ) :
    (fun eps : ℝ ↦ c₀ + eps * c₁ + eps ^ 2 * c₂) =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨|c₀| + |c₁| + |c₂| + 1, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with eps heps
  simp only [Metric.mem_ball, Real.dist_eq, sub_zero] at heps
  simp only [Real.norm_eq_abs, norm_one, mul_one]
  have h1 : |eps| ≤ 1 := heps.le
  have h2 : |eps| ^ 2 ≤ 1 := by nlinarith [abs_nonneg eps]
  have htri : |c₀ + eps * c₁ + eps ^ 2 * c₂| ≤ |c₀| + |eps * c₁| + |eps ^ 2 * c₂| := by
    linarith [abs_add_le (c₀ + eps * c₁) (eps ^ 2 * c₂), abs_add_le c₀ (eps * c₁)]
  rw [abs_mul, abs_mul, abs_pow] at htri
  nlinarith [abs_nonneg c₀, abs_nonneg c₁, abs_nonneg c₂]

/-- **Uniqueness of the quadratic `ε`-expansion coefficients.** For any `C³` force `f`, any pair
of quadratic `ε`-series `(H₀ + ε H₁ + ε² H₂, K₀ + ε K₁ + ε² K₂)` whose coefficient functions are
differentiable in `x` and `λ₁` and whose invariance residuals `cmResidualH` and `cmResidualK`
are `O(ε³)` as `ε → 0` at every `(x, λ₁)` must coincide pointwise with
`(cmH0, cmK0, cmH1, cmK1, cmH2, cmK2)`. -/
theorem cmApprox2_coeff_unique {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    {H0 H1 H2 K0 K1 K2 : ℝ → ℝ → ℝ}
    (hH0x : ∀ l1, Differentiable ℝ (fun x ↦ H0 x l1))
    (hH0l : ∀ x, Differentiable ℝ (fun l1 ↦ H0 x l1))
    (hH1x : ∀ l1, Differentiable ℝ (fun x ↦ H1 x l1))
    (hH1l : ∀ x, Differentiable ℝ (fun l1 ↦ H1 x l1))
    (hH2x : ∀ l1, Differentiable ℝ (fun x ↦ H2 x l1))
    (hH2l : ∀ x, Differentiable ℝ (fun l1 ↦ H2 x l1))
    (hK0x : ∀ l1, Differentiable ℝ (fun x ↦ K0 x l1))
    (hK0l : ∀ x, Differentiable ℝ (fun l1 ↦ K0 x l1))
    (hK1x : ∀ l1, Differentiable ℝ (fun x ↦ K1 x l1))
    (hK1l : ∀ x, Differentiable ℝ (fun l1 ↦ K1 x l1))
    (hK2x : ∀ l1, Differentiable ℝ (fun x ↦ K2 x l1))
    (hK2l : ∀ x, Differentiable ℝ (fun l1 ↦ K2 x l1))
    (hresH : ∀ x l1 : ℝ,
      let H := fun u v eps ↦ H0 u v + eps * H1 u v + eps ^ 2 * H2 u v
      let K := fun u v eps ↦ K0 u v + eps * K1 u v + eps ^ 2 * K2 u v
      let H_x := fun u v eps ↦ deriv (fun s ↦ H s v eps) u
      let H_l1 := fun u v eps ↦ deriv (fun s ↦ H u s eps) v
      (fun eps ↦ cmResidualH f (deriv f) H H_x H_l1 K x l1 eps) =O[𝓝 (0 : ℝ)]
        (fun eps ↦ eps ^ 3))
    (hresK : ∀ x l1 : ℝ,
      let H := fun u v eps ↦ H0 u v + eps * H1 u v + eps ^ 2 * H2 u v
      let K := fun u v eps ↦ K0 u v + eps * K1 u v + eps ^ 2 * K2 u v
      let K_x := fun u v eps ↦ deriv (fun s ↦ K s v eps) u
      let K_l1 := fun u v eps ↦ deriv (fun s ↦ K u s eps) v
      (fun eps ↦ cmResidualK (deriv f) H K K_x K_l1 x l1 eps) =O[𝓝 (0 : ℝ)]
        (fun eps ↦ eps ^ 3)) :
    ∀ x l1 : ℝ,
      H0 x l1 = cmH0 f x l1 ∧ K0 x l1 = cmK0 x l1 ∧
      H1 x l1 = cmH1 f (deriv f) x l1 ∧ K1 x l1 = cmK1 (deriv f) x l1 ∧
      H2 x l1 = cmH2 f (deriv f) (deriv (deriv f)) x l1 ∧
      K2 x l1 = cmK2 f (deriv f) (deriv (deriv f)) x l1 := by
  let H : ℝ → ℝ → ℝ → ℝ := fun u v eps ↦ H0 u v + eps * H1 u v + eps ^ 2 * H2 u v
  let K : ℝ → ℝ → ℝ → ℝ := fun u v eps ↦ K0 u v + eps * K1 u v + eps ^ 2 * K2 u v
  let H_x : ℝ → ℝ → ℝ → ℝ := fun u v eps ↦ deriv (fun s ↦ H s v eps) u
  let H_l1 : ℝ → ℝ → ℝ → ℝ := fun u v eps ↦ deriv (fun s ↦ H u s eps) v
  let K_x : ℝ → ℝ → ℝ → ℝ := fun u v eps ↦ deriv (fun s ↦ K s v eps) u
  let K_l1 : ℝ → ℝ → ℝ → ℝ := fun u v eps ↦ deriv (fun s ↦ K u s eps) v
  have hH_coeffs (x l1 : ℝ) :
      (H0 x l1 - f x = 0) ∧
      (deriv (fun u ↦ H0 u l1) x * (H0 x l1 + l1) -
        deriv f x * deriv (fun v ↦ H0 x v) l1 * K0 x l1 + H1 x l1 = 0) ∧
      (deriv (fun u ↦ H0 u l1) x * H1 x l1 + deriv (fun u ↦ H1 u l1) x * (H0 x l1 + l1) -
        deriv f x * (deriv (fun v ↦ H0 x v) l1 * K1 x l1 +
          deriv (fun v ↦ H1 x v) l1 * K0 x l1) + H2 x l1 = 0) := by
    have hbig := hresH x l1
    dsimp only at hbig
    let a := deriv (fun u ↦ H0 u l1) x; let b := deriv (fun u ↦ H1 u l1) x
    let c := deriv (fun u ↦ H2 u l1) x; let d := deriv (fun v ↦ H0 x v) l1
    let e := deriv (fun v ↦ H1 x v) l1; let g := deriv (fun v ↦ H2 x v) l1
    have hpow : (fun eps ↦ cmResidualH f (deriv f) H H_x H_l1 K x l1 eps) = fun eps ↦
        (H0 x l1 - f x) +
        eps * (a * (H0 x l1 + l1) - deriv f x * d * K0 x l1 + H1 x l1) +
        eps ^ 2 * (a * H1 x l1 + b * (H0 x l1 + l1) -
          deriv f x * (d * K1 x l1 + e * K0 x l1) + H2 x l1) +
        eps ^ 3 * ((a * H2 x l1 + b * H1 x l1 + c * (H0 x l1 + l1) -
            deriv f x * (d * K2 x l1 + e * K1 x l1 + g * K0 x l1)) +
          eps * (b * H2 x l1 + c * H1 x l1 - deriv f x * (e * K2 x l1 + g * K1 x l1)) +
          eps ^ 2 * (c * H2 x l1 - deriv f x * (g * K2 x l1))) := by
      ext eps
      have hHx : H_x x l1 eps = a + eps * b + eps ^ 2 * c :=
        deriv_quad_eps ((hH0x l1) x) ((hH1x l1) x) ((hH2x l1) x)
      have hHl : H_l1 x l1 eps = d + eps * e + eps ^ 2 * g :=
        deriv_quad_eps ((hH0l x) l1) ((hH1l x) l1) ((hH2l x) l1)
      simp only [cmResidualH_def, H, K, hHx, hHl]; ring
    rw [hpow] at hbig
    exact quad_coeff_eq_zero_of_isBigO_cube (isBigO_quad_one _ _ _) hbig
  have hK_coeffs (x l1 : ℝ) :
      (l1 - K0 x l1 = 0) ∧
      (deriv (fun u ↦ K0 u l1) x * (H0 x l1 + l1) -
        deriv f x * deriv (fun v ↦ K0 x v) l1 * K0 x l1 - K1 x l1 = 0) ∧
      (deriv (fun u ↦ K0 u l1) x * H1 x l1 + deriv (fun u ↦ K1 u l1) x * (H0 x l1 + l1) -
        deriv f x * (deriv (fun v ↦ K0 x v) l1 * K1 x l1 +
          deriv (fun v ↦ K1 x v) l1 * K0 x l1) - K2 x l1 = 0) := by
    have hbig := hresK x l1
    dsimp only at hbig
    let a := deriv (fun u ↦ K0 u l1) x; let b := deriv (fun u ↦ K1 u l1) x
    let c := deriv (fun u ↦ K2 u l1) x; let d := deriv (fun v ↦ K0 x v) l1
    let e := deriv (fun v ↦ K1 x v) l1; let g := deriv (fun v ↦ K2 x v) l1
    have hpow : (fun eps ↦ cmResidualK (deriv f) H K K_x K_l1 x l1 eps) = fun eps ↦
        (l1 - K0 x l1) +
        eps * (a * (H0 x l1 + l1) - deriv f x * d * K0 x l1 - K1 x l1) +
        eps ^ 2 * (a * H1 x l1 + b * (H0 x l1 + l1) -
          deriv f x * (d * K1 x l1 + e * K0 x l1) - K2 x l1) +
        eps ^ 3 * ((a * H2 x l1 + b * H1 x l1 + c * (H0 x l1 + l1) -
            deriv f x * (d * K2 x l1 + e * K1 x l1 + g * K0 x l1)) +
          eps * (b * H2 x l1 + c * H1 x l1 - deriv f x * (e * K2 x l1 + g * K1 x l1)) +
          eps ^ 2 * (c * H2 x l1 - deriv f x * (g * K2 x l1))) := by
      ext eps
      have hKx : K_x x l1 eps = a + eps * b + eps ^ 2 * c :=
        deriv_quad_eps ((hK0x l1) x) ((hK1x l1) x) ((hK2x l1) x)
      have hKl : K_l1 x l1 eps = d + eps * e + eps ^ 2 * g :=
        deriv_quad_eps ((hK0l x) l1) ((hK1l x) l1) ((hK2l x) l1)
      simp only [cmResidualK_def, H, K, hKx, hKl]; ring
    rw [hpow] at hbig
    exact quad_coeff_eq_zero_of_isBigO_cube (isBigO_quad_one _ _ _) hbig
  have hH0_eq (x l1 : ℝ) : H0 x l1 = f x := sub_eq_zero.mp (hH_coeffs x l1).1
  have hK0_eq (x l1 : ℝ) : K0 x l1 = l1 := (sub_eq_zero.mp (hK_coeffs x l1).1).symm
  have hH0x_eq (x l1 : ℝ) : deriv (fun u ↦ H0 u l1) x = deriv f x := by
    rw [show (fun u ↦ H0 u l1) = f from funext fun u ↦ hH0_eq u l1]
  have hH0l_eq (x l1 : ℝ) : deriv (fun v ↦ H0 x v) l1 = 0 := by
    rw [show (fun v ↦ H0 x v) = fun _ ↦ f x from funext (hH0_eq x), deriv_const']
  have hK0x_eq (x l1 : ℝ) : deriv (fun u ↦ K0 u l1) x = 0 := by
    rw [show (fun u ↦ K0 u l1) = fun _ ↦ l1 from funext fun u ↦ hK0_eq u l1, deriv_const']
  have hK0l_eq (x l1 : ℝ) : deriv (fun v ↦ K0 x v) l1 = 1 := by
    rw [show (fun v ↦ K0 x v) = id from funext (hK0_eq x), deriv_id]
  have hH1_eq (x l1 : ℝ) : H1 x l1 = cmH1 f (deriv f) x l1 := by
    have heq := (hH_coeffs x l1).2.1
    rw [hH0_eq, hK0_eq, hH0x_eq, hH0l_eq] at heq
    rw [cmH1_def]; linarith
  have hK1_eq (x l1 : ℝ) : K1 x l1 = cmK1 (deriv f) x l1 := by
    have heq := (hK_coeffs x l1).2.1
    rw [hH0_eq, hK0_eq, hK0x_eq, hK0l_eq] at heq
    rw [cmK1_def]; linarith
  obtain ⟨hf1, hf'1, _⟩ := contDiff3_derivs hf
  have hH1x_eq (x l1 : ℝ) :
      deriv (fun u ↦ H1 u l1) x = -deriv (deriv f) x * (f x + l1) - deriv f x ^ 2 := by
    rw [show (fun u ↦ H1 u l1) = fun u ↦ -deriv f u * (f u + l1) from
      funext fun u ↦ by rw [hH1_eq, cmH1_def]]
    exact ((((hf'1 x).hasDerivAt.fun_neg).fun_mul ((hf1 x).hasDerivAt.add_const l1)).deriv).trans
      (by ring)
  have hH1l_eq (x l1 : ℝ) : deriv (fun v ↦ H1 x v) l1 = -deriv f x := by
    rw [show (fun v ↦ H1 x v) = fun v ↦ -deriv f x * (f x + v) from
      funext fun v ↦ by rw [hH1_eq, cmH1_def]]
    exact ((((hasDerivAt_const l1 (f x)).fun_add (hasDerivAt_id' l1)).const_mul
      (-deriv f x)).deriv).trans (by ring)
  have hK1x_eq (x l1 : ℝ) : deriv (fun u ↦ K1 u l1) x = -deriv (deriv f) x * l1 := by
    rw [show (fun u ↦ K1 u l1) = fun u ↦ -deriv f u * l1 from
      funext fun u ↦ by rw [hK1_eq, cmK1_def]]
    exact (((hf'1 x).hasDerivAt.fun_neg).mul_const l1).deriv
  have hK1l_eq (x l1 : ℝ) : deriv (fun v ↦ K1 x v) l1 = -deriv f x := by
    rw [show (fun v ↦ K1 x v) = fun v ↦ -deriv f x * v from
      funext fun v ↦ by rw [hK1_eq, cmK1_def]]
    exact (((hasDerivAt_id' l1).const_mul (-deriv f x)).deriv).trans (by ring)
  intro x l1
  have hH2_eq : H2 x l1 = cmH2 f (deriv f) (deriv (deriv f)) x l1 := by
    have heq := (hH_coeffs x l1).2.2
    rw [hH0_eq, hK0_eq, hH0x_eq, hH0l_eq, hH1_eq, hK1_eq, hH1x_eq, hH1l_eq,
      cmH1_def, cmK1_def] at heq
    rw [cmH2_def]; linear_combination heq
  have hK2_eq : K2 x l1 = cmK2 f (deriv f) (deriv (deriv f)) x l1 := by
    have heq := (hK_coeffs x l1).2.2
    rw [hH0_eq, hK0_eq, hK0x_eq, hK0l_eq, hH1_eq, hK1_eq, hK1x_eq, hK1l_eq,
      cmH1_def, cmK1_def] at heq
    rw [cmK2_def]; linear_combination -heq
  exact ⟨by rw [hH0_eq, cmH0_def], by rw [hK0_eq, cmK0_def],
    hH1_eq x l1, hK1_eq x l1, hH2_eq, hK2_eq⟩

end GeneralExpansion

end Papers.arxiv_1307_7581
