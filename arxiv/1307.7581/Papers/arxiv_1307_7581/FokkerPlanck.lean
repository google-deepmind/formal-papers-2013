module

public import PaperLib.Dynamics.CenterManifoldReduction.Localization
public import Mathlib.LinearAlgebra.Charpoly.Basic

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic

/-!
# Slow-Fast Time Rescaling, Center Manifold Existence, and Fokker–Planck / WKB Reduction

Formalization of Section 2 preamble and Subsection 2.1 ("Stochastic switching", lines 194–353) of
Christoffer R. Heckman and Ira B. Schwartz, *Stochastic switching in slow-fast systems: a large
fluctuation approach* (`arXiv:1307.7581v2`), on finite-dimensional Euclidean Hilbert spaces
`EuclideanSpace ℝ (Fin m)` and `EuclideanSpace ℝ (Fin n)`.

## Main declarations

* `Papers.arxiv_1307_7581.slowFast_iff_layerEq`,
  `Papers.arxiv_1307_7581.slowFast_deriv_iff_layerEq`,
  `Papers.arxiv_1307_7581.slowFast_forall_iff_layerEq`,
  `Papers.arxiv_1307_7581.hasDerivAt_inverted_rescaling`,
  `Papers.arxiv_1307_7581.not_layerEq_of_inverted_rescaling`: fast-time rescaling equivalence
  between the deterministic slow-fast ODE and the layer equations, plus the counterexample showing
  that the inverted scaling `τ = ε t` fails the layer equations.
* `Papers.arxiv_1307_7581.exists_local_c1_slowFast_centerManifold`,
  `Papers.arxiv_1307_7581.exists_local_c1_slowFast_centerManifold_of_charpoly`,
  `Papers.arxiv_1307_7581.exists_local_c1_slowFast_centerManifold_one`,
  `Papers.arxiv_1307_7581.not_hyperbolic_of_det_ne_zero_nontrivial`: local `C¹` center manifold
  `y = h(x, ε)` for general slow-fast layer equations when `D_y G(0, 0)` is hyperbolic (automatic
  from `det(D_y G(0, 0)) ≠ 0` when `n = 1`), plus the `n = 2` oscillatory counterexample when only
  `det ≠ 0` is assumed.
* `Papers.arxiv_1307_7581.partialX`, `Papers.arxiv_1307_7581.partialY`,
  `Papers.arxiv_1307_7581.partialZ`, `Papers.arxiv_1307_7581.secondPartialX`,
  `Papers.arxiv_1307_7581.driftCoord`, `Papers.arxiv_1307_7581.fokkerPlanckTimeResidual`,
  `Papers.arxiv_1307_7581.generalStationaryFokkerPlanckResidual`,
  `Papers.arxiv_1307_7581.fokkerPlanckTimeResidual_of_timeIndep`,
  `Papers.arxiv_1307_7581.generalStationaryFokkerPlanckResidual_of_diag_slow`: time-dependent and
  general-matrix stationary Fokker–Planck equations and reduction to isotropic additive slow noise.
* `Papers.arxiv_1307_7581.wkbDensity`, `Papers.arxiv_1307_7581.stationaryFokkerPlanckResidual`,
  `Papers.arxiv_1307_7581.wkb_fokkerPlanck_identity`,
  `Papers.arxiv_1307_7581.tendsto_wkb_fokkerPlanck_eikonal`,
  `Papers.arxiv_1307_7581.eikonal_of_tendsto_wkb_fokkerPlanck`,
  `Papers.arxiv_1307_7581.eikonal_of_stationaryFokkerPlanck`: exact pre-limit WKB differential
  identity and small-noise `D → 0` Eikonal reduction.

## Source correspondence

Read against `article_111513_arxiv.tex` (`arXiv:1307.7581v2`):

* Eqs. `(1)`–`(2)` and `(3)`–`(5)` (lines 200–229):
  `Papers.arxiv_1307_7581.slowFast_iff_layerEq`,
  `Papers.arxiv_1307_7581.slowFast_deriv_iff_layerEq`,
  `Papers.arxiv_1307_7581.slowFast_forall_iff_layerEq`,
  `Papers.arxiv_1307_7581.hasDerivAt_inverted_rescaling`,
  `Papers.arxiv_1307_7581.not_layerEq_of_inverted_rescaling`.
* Eq. `(6)` (lines 231–248):
  `Papers.arxiv_1307_7581.exists_local_c1_slowFast_centerManifold`,
  `Papers.arxiv_1307_7581.exists_local_c1_slowFast_centerManifold_of_charpoly`,
  `Papers.arxiv_1307_7581.exists_local_c1_slowFast_centerManifold_one`,
  `Papers.arxiv_1307_7581.not_hyperbolic_of_det_ne_zero_nontrivial`.
* Eqs. `(7)`–`(10)` (lines 265–345): `Papers.arxiv_1307_7581.driftCoord`,
  `Papers.arxiv_1307_7581.fokkerPlanckTimeResidual`,
  `Papers.arxiv_1307_7581.generalStationaryFokkerPlanckResidual`,
  `Papers.arxiv_1307_7581.fokkerPlanckTimeResidual_of_timeIndep`,
  `Papers.arxiv_1307_7581.generalStationaryFokkerPlanckResidual_of_diag_slow`,
  `Papers.arxiv_1307_7581.wkbDensity`, `Papers.arxiv_1307_7581.stationaryFokkerPlanckResidual`,
  `Papers.arxiv_1307_7581.wkb_fokkerPlanck_identity`,
  `Papers.arxiv_1307_7581.tendsto_wkb_fokkerPlanck_eikonal`,
  `Papers.arxiv_1307_7581.eikonal_of_tendsto_wkb_fokkerPlanck`,
  `Papers.arxiv_1307_7581.eikonal_of_stationaryFokkerPlanck`.

## Formalization notes

* Line 217 of `article_111513_arxiv.tex` writes the fast-time rescaling as `τ = ε t` before
  deriving the layer equations `x' = ε F(x, y)`, `y' = G(x, y)`, `ε' = 0`. For `ε ≠ 0`, the layer
  equations correspond to `t = ε τ` (equivalently `τ = t / ε`), whereas `τ = ε t` yields
  `x' = ε⁻¹ F` and `y' = ε⁻² G`; see `Papers.arxiv_1307_7581.not_layerEq_of_inverted_rescaling`.
* Line 233 of `article_111513_arxiv.tex` states only that the linear part of `G` has nonzero
  determinant in concluding existence of a center manifold tangent to the center eigenspace and
  exponential collapse onto it. When `n = 1` (or when `D_y G(0, 0)` has real eigenvalues),
  `det(D_y G(0, 0)) ≠ 0` guarantees hyperbolicity (`exists_local_c1_slowFast_centerManifold_one`),
  whereas for `n ≥ 2` it allows nonzero purely imaginary eigenvalues (giving a higher-dimensional
  center eigenspace and non-decaying oscillatory fast orbits; see
  `Papers.arxiv_1307_7581.not_hyperbolic_of_det_ne_zero_nontrivial`).
-/

@[expose] public section

namespace Papers.arxiv_1307_7581

open ContinuousLinearMap Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace NNReal Topology

section TimeRescaling

variable {m n : ℕ}

private theorem hasDerivAt_comp_mul_const_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℝ → E} {v : E} {ε τ : ℝ} (hε : ε ≠ 0) :
    HasDerivAt u v (ε * τ) ↔ HasDerivAt (fun s ↦ u (ε * s)) (ε • v) τ := by
  constructor
  · intro hu
    have hlin : HasDerivAt (fun s : ℝ ↦ ε * s) ε τ := by
      simpa using (hasDerivAt_id τ).const_mul ε
    simpa [Function.comp_def, smul_comm] using hu.hasFDerivAt.comp_hasDerivAt τ hlin
  · intro hU
    have hlin : HasDerivAt (fun t : ℝ ↦ ε⁻¹ * t) ε⁻¹ (ε * τ) := by
      simpa using (hasDerivAt_id (ε * τ)).const_mul ε⁻¹
    have hU' : HasDerivAt (fun s ↦ u (ε * s)) (ε • v) (ε⁻¹ * (ε * τ)) := by
      rw [inv_mul_cancel_left₀ hε]
      exact hU
    have hcomp := hU'.hasFDerivAt.comp_hasDerivAt (ε * τ) hlin
    have heq : (fun s ↦ u (ε * s)) ∘ (fun t : ℝ ↦ ε⁻¹ * t) = u := by
      ext t; simp [mul_inv_cancel_left₀ hε]
    rw [heq] at hcomp
    simpa [smul_smul, inv_mul_cancel₀ hε] using hcomp

/-- **Pointwise slow-fast time-rescaling equivalence.** For `ε ≠ 0`, curves `(x, y)` satisfy the
deterministic slow-fast equations `ẋ = F(x, y)` and `ẏ = ε⁻¹ • G(x, y)` at `t = ε * τ` if and
only if the fast-time rescaled curves `X(s) = x(ε * s)` and `Y(s) = y(ε * s)` satisfy the layer
equations `X' = ε • F(X, Y)`, `Y' = G(X, Y)`, and `ε' = 0` at `τ`. -/
theorem slowFast_iff_layerEq
    {F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {G : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin m)} {y : ℝ → EuclideanSpace ℝ (Fin n)}
    {ε τ : ℝ} (hε : ε ≠ 0) :
    (HasDerivAt x (F (x (ε * τ), y (ε * τ))) (ε * τ) ∧
        HasDerivAt y (ε⁻¹ • G (x (ε * τ), y (ε * τ))) (ε * τ)) ↔
      (HasDerivAt (fun s ↦ x (ε * s)) (ε • F (x (ε * τ), y (ε * τ))) τ ∧
        HasDerivAt (fun s ↦ y (ε * s)) (G (x (ε * τ), y (ε * τ))) τ ∧
        HasDerivAt (fun _ : ℝ ↦ ε) 0 τ) := by
  rw [hasDerivAt_comp_mul_const_iff (v := F (x (ε * τ), y (ε * τ))) hε,
    hasDerivAt_comp_mul_const_iff (v := ε⁻¹ • G (x (ε * τ), y (ε * τ))) hε,
    smul_inv_smul₀ hε]
  exact ⟨fun ⟨hx, hy⟩ ↦ ⟨hx, hy, hasDerivAt_const τ ε⟩, fun ⟨hx, hy, _⟩ ↦ ⟨hx, hy⟩⟩

/-- **Derivative-form slow-fast time-rescaling equivalence.** Equivalent formulation of
`Papers.arxiv_1307_7581.slowFast_iff_layerEq` expressing the fast equation as
`DifferentiableAt ℝ y (ε * τ) ∧ ε • deriv y (ε * τ) = G (x (ε * τ), y (ε * τ))`. -/
theorem slowFast_deriv_iff_layerEq
    {F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {G : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin m)} {y : ℝ → EuclideanSpace ℝ (Fin n)}
    {ε τ : ℝ} (hε : ε ≠ 0) :
    (HasDerivAt x (F (x (ε * τ), y (ε * τ))) (ε * τ) ∧
        DifferentiableAt ℝ y (ε * τ) ∧
        ε • deriv y (ε * τ) = G (x (ε * τ), y (ε * τ))) ↔
      (HasDerivAt (fun s ↦ x (ε * s)) (ε • F (x (ε * τ), y (ε * τ))) τ ∧
        HasDerivAt (fun s ↦ y (ε * s)) (G (x (ε * τ), y (ε * τ))) τ ∧
        HasDerivAt (fun _ : ℝ ↦ ε) 0 τ) := by
  rw [← slowFast_iff_layerEq hε]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hd, heq⟩ ↦ ?_, fun hy ↦ ?_⟩
  · have hdy : deriv y (ε * τ) = ε⁻¹ • G (x (ε * τ), y (ε * τ)) := by
      rw [← heq, inv_smul_smul₀ hε]
    exact hdy ▸ hd.hasDerivAt
  · exact ⟨hy.differentiableAt, by rw [hy.deriv, smul_inv_smul₀ hε]⟩

/-- **Global slow-fast time-rescaling equivalence.** For `ε ≠ 0`, `(x, y)` solves the
deterministic slow-fast ODE for all `t : ℝ` if and only if `(s ↦ x (ε * s), s ↦ y (ε * s))`
solves the layer equations for all `τ : ℝ`. -/
theorem slowFast_forall_iff_layerEq
    {F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {G : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin m)} {y : ℝ → EuclideanSpace ℝ (Fin n)}
    {ε : ℝ} (hε : ε ≠ 0) :
    (∀ t : ℝ, HasDerivAt x (F (x t, y t)) t ∧ HasDerivAt y (ε⁻¹ • G (x t, y t)) t) ↔
      (∀ τ : ℝ, HasDerivAt (fun s ↦ x (ε * s)) (ε • F (x (ε * τ), y (ε * τ))) τ ∧
        HasDerivAt (fun s ↦ y (ε * s)) (G (x (ε * τ), y (ε * τ))) τ ∧
        HasDerivAt (fun _ : ℝ ↦ ε) 0 τ) := by
  constructor
  · intro h τ; exact (slowFast_iff_layerEq hε).1 (h (ε * τ))
  · intro h t
    have hτ := (slowFast_iff_layerEq hε).2 (h (ε⁻¹ * t))
    simpa [mul_inv_cancel_left₀ hε] using hτ

/-- Under the inverted rescaling `τ = ε * t` (i.e. `t = τ / ε`), a solution `(x, y)` of the
deterministic slow-fast system satisfies `X'(τ) = ε⁻¹ • F(X(τ), Y(τ))` and
`Y'(τ) = (ε ^ 2)⁻¹ • G(X(τ), Y(τ))`. -/
theorem hasDerivAt_inverted_rescaling
    {F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {G : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin m)} {y : ℝ → EuclideanSpace ℝ (Fin n)}
    {ε τ : ℝ}
    (hx : HasDerivAt x (F (x (τ / ε), y (τ / ε))) (τ / ε))
    (hy : HasDerivAt y (ε⁻¹ • G (x (τ / ε), y (τ / ε))) (τ / ε)) :
    HasDerivAt (fun s ↦ x (s / ε)) (ε⁻¹ • F (x (τ / ε), y (τ / ε))) τ ∧
      HasDerivAt (fun s ↦ y (s / ε)) ((ε ^ 2)⁻¹ • G (x (τ / ε), y (τ / ε))) τ := by
  have hlin : HasDerivAt (fun s : ℝ ↦ s / ε) ε⁻¹ τ := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id τ).mul_const ε⁻¹
  refine ⟨?_, ?_⟩
  · simpa [Function.comp_def, smul_comm] using hx.hasFDerivAt.comp_hasDerivAt τ hlin
  · have hcomp := hy.hasFDerivAt.comp_hasDerivAt τ hlin
    simpa [Function.comp_def, smul_smul, pow_two, mul_inv] using hcomp

/-- **Counterexample to the inverted time rescaling `τ = ε * t`.** On `ℝ¹ × ℝ¹` with `ε = 1 / 2`,
the smooth hyperbolic linear slow-fast system `F(x, y) = -x`, `G(x, y) = -y` has equilibrium
`(0, 0)` and global smooth solution `x(t) = exp(-t) e₀`, `y(t) = exp(-2t) e₀`, yet the inverted
rescaling `X(s) = x(s / ε)`, `Y(s) = y(s / ε)` fails both layer equations `X'(0) = ε • F(X 0, Y 0)`
and `Y'(0) = G(X 0, Y 0)`. -/
theorem not_layerEq_of_inverted_rescaling :
    ∃ (F : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (G : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (x y : ℝ → EuclideanSpace ℝ (Fin 1)),
      let ε : ℝ := 1 / 2
      ContDiff ℝ ⊤ F ∧ ContDiff ℝ ⊤ G ∧ F (0, 0) = 0 ∧ G (0, 0) = 0 ∧
      (∀ t : ℝ, HasDerivAt x (F (x t, y t)) t ∧ HasDerivAt y (ε⁻¹ • G (x t, y t)) t) ∧
      ¬ HasDerivAt (fun s ↦ x (s / ε)) (ε • F (x (0 / ε), y (0 / ε))) 0 ∧
      ¬ HasDerivAt (fun s ↦ y (s / ε)) (G (x (0 / ε), y (0 / ε))) 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let F : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun p ↦ -p.1
  let G : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun p ↦ -p.2
  let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ Real.exp (-t) • e₀
  let y : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ Real.exp (-2 * t) • e₀
  have hx_at : ∀ t : ℝ, HasDerivAt x (F (x t, y t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    simpa [x, F, neg_smul] using h1.smul_const e₀
  have hy_at : ∀ t : ℝ, HasDerivAt y (((1 / 2 : ℝ)⁻¹) • G (x t, y t)) t := fun t ↦ by
    have hm : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
      simpa [mul_comm] using hm.exp
    convert h2.smul_const e₀ using 1
    simp only [y, G, smul_neg, smul_smul]; norm_num
  refine ⟨F, G, x, y, contDiff_fst.neg, contDiff_snd.neg, by simp [F], by simp [G],
    fun t ↦ ⟨hx_at t, hy_at t⟩, ?_, ?_⟩
  · intro hbad
    have htrue := (hasDerivAt_inverted_rescaling (F := F) (G := G) (x := x) (y := y)
      (ε := 1 / 2) (τ := 0) (hx_at _) (hy_at _)).1
    have heq := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (htrue.unique hbad)
    simp [F, x, e₀] at heq; norm_num at heq
  · intro hbad
    have htrue := (hasDerivAt_inverted_rescaling (F := F) (G := G) (x := x) (y := y)
      (ε := 1 / 2) (τ := 0) (hx_at _) (hy_at _)).2
    have heq := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (htrue.unique hbad)
    simp [G, y, e₀] at heq; norm_num at heq

end TimeRescaling

section GeneralCenterManifold

variable {m n : ℕ}

private noncomputable def slowParamX (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  { toFun := fun z ↦ WithLp.toLp 2 (fun i : Fin m ↦ z i.castSucc)
    map_add' := fun _ _ ↦ PiLp.ext fun _ ↦ rfl
    map_smul' := fun _ _ ↦ PiLp.ext fun _ ↦ rfl
    cont := (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).continuous) }

private lemma slowParamX_apply (z : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin m) :
    slowParamX m z i = z i.castSucc := rfl

private noncomputable def slowParamEps (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) (Fin.last m)

private lemma slowParamEps_apply (z : EuclideanSpace ℝ (Fin (m + 1))) :
    slowParamEps m z = z (Fin.last m) := rfl

private noncomputable def joinSlowParam (m : ℕ) :
    EuclideanSpace ℝ (Fin m) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  { toFun := fun p ↦ WithLp.toLp 2 (Fin.snoc p.1 p.2)
    map_add' := fun p q ↦ PiLp.ext fun k ↦ by
      induction k using Fin.lastCases <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
    map_smul' := fun r p ↦ PiLp.ext fun k ↦ by
      induction k using Fin.lastCases <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
    cont := (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm.continuous.comp
      (continuous_pi fun k ↦ by
        induction k using Fin.lastCases with
        | last => simpa [Fin.snoc_last] using continuous_snd
        | cast i =>
          simpa [Fin.snoc_castSucc, Function.comp_def] using
            (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst) }

private lemma joinSlowParam_apply (p : EuclideanSpace ℝ (Fin m) × ℝ) (k : Fin (m + 1)) :
    joinSlowParam m p k = Fin.snoc (α := fun _ ↦ ℝ) p.1.ofLp p.2 k := rfl

@[simp]
private lemma slowParamX_joinSlowParam (p : EuclideanSpace ℝ (Fin m) × ℝ) :
    slowParamX m (joinSlowParam m p) = p.1 :=
  PiLp.ext fun i ↦ by rw [slowParamX_apply, joinSlowParam_apply, Fin.snoc_castSucc]

@[simp]
private lemma slowParamEps_joinSlowParam (p : EuclideanSpace ℝ (Fin m) × ℝ) :
    slowParamEps m (joinSlowParam m p) = p.2 := by
  rw [slowParamEps_apply, joinSlowParam_apply, Fin.snoc_last]

@[simp]
private lemma joinSlowParam_split (z : EuclideanSpace ℝ (Fin (m + 1))) :
    joinSlowParam m (slowParamX m z, slowParamEps m z) = z := by
  refine PiLp.ext fun k ↦ ?_
  induction k using Fin.lastCases <;>
    simp [joinSlowParam_apply, slowParamX_apply, slowParamEps_apply]

private theorem hasFDerivAt_smul_zero_of_apply_zero
    {Z E : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Z →L[ℝ] ℝ) {g : Z → E} (hg0 : g 0 = 0) (hg_cont : ContinuousAt g 0) :
    HasFDerivAt (fun z ↦ s z • g z) (0 : Z →L[ℝ] E) 0 := by
  refine HasFDerivAt.of_isLittleO ?_
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hgn : Tendsto (fun z ↦ ‖g z‖) (𝓝 (0 : Z)) (𝓝 0) := by
    simpa [hg0] using hg_cont.norm.tendsto
  have hlt : ∀ᶠ z in 𝓝 (0 : Z), ‖g z‖ < c / (‖s‖ + 1) :=
    (tendsto_order.1 hgn).2 (c / (‖s‖ + 1)) (div_pos hc (by positivity))
  filter_upwards [hlt] with z hz
  calc ‖s z • g z - s 0 • g 0 - (0 : Z →L[ℝ] E) (z - 0)‖
      = ‖s z‖ * ‖g z‖ := by simp [hg0, norm_smul]
    _ ≤ (‖s‖ * ‖z‖) * (c / (‖s‖ + 1)) :=
        mul_le_mul (s.le_opNorm z) hz.le (norm_nonneg _) (by positivity)
    _ ≤ ((‖s‖ + 1) * ‖z‖) * (c / (‖s‖ + 1)) := by
        gcongr; linarith
    _ = c * ‖z - 0‖ := by
        have hpos : ‖s‖ + 1 ≠ 0 := by positivity
        rw [sub_zero]
        field_simp

private theorem exists_local_c1_slowFast_centerManifold_of_dichotomy
    {U₀ : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))}
    (hU₀ : IsOpen U₀) (h0U₀ : (0, 0) ∈ U₀)
    {F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {G : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF_c1 : ContDiffOn ℝ 1 F U₀) (hG_c1 : ContDiffOn ℝ 1 G U₀)
    (hF0 : F (0, 0) = 0) (hG0 : G (0, 0) = 0)
    (Ah Ps : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hAh_def : Ah = (fderiv ℝ G (0, 0)).comp (inr ℝ _ _))
    (hAhPs : Commute Ah Ps)
    {Kh α : ℝ} (hKh : 0 < Kh) (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ w : EuclideanSpace ℝ (Fin n),
      ‖NormedSpace.exp (t • Ah) (Ps w)‖ ≤ Kh * Real.exp (-α * t) * ‖w‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ w : EuclideanSpace ℝ (Fin n),
      ‖NormedSpace.exp (t • Ah) (w - Ps w)‖ ≤ Kh * Real.exp (α * t) * ‖w‖) :
    ∃ (h : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin n))
      (U : Set (EuclideanSpace ℝ (Fin m) × ℝ)),
      ContDiff ℝ 1 h ∧ h (0, 0) = 0 ∧
      (∀ dx : EuclideanSpace ℝ (Fin m),
        (fderiv ℝ G (0, 0)) (dx, fderiv ℝ (fun x ↦ h (x, 0)) 0 dx) = 0) ∧
      IsOpen U ∧ ((0 : EuclideanSpace ℝ (Fin m)), (0 : ℝ)) ∈ U ∧
      ∀ p ∈ U, (p.1, h p) ∈ U₀ ∧
        fderiv ℝ (fun x' ↦ h (x', p.2)) p.1 (p.2 • F (p.1, h p)) = G (p.1, h p) := by
  have hinj :
      Function.Injective (Ah : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    let v_const : Dynamics.ExpWeightedMap 0 (EuclideanSpace ℝ (Fin n)) :=
      Dynamics.ExpWeightedMap.mkOfBound (fun _ ↦ v) continuous_const ‖v‖
        (fun t ↦ by simp)
    have heq :=
      (Dynamics.eq_hyperbolicGreenCLM_iff Ah Ps hKh.le hs hu hAhPs le_rfl hα 0 v_const).1
        (fun t ↦ by
          rw [Dynamics.ExpWeightedMap.coe_mkOfBound]
          simpa [v_const, show Ah v = 0 from hv] using hasDerivAt_const t v)
    have h0' := congrArg (fun w : Dynamics.ExpWeightedMap 0 (EuclideanSpace ℝ (Fin n)) ↦ w 0) heq
    simpa [v_const] using h0'
  let Ah_equiv : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearEquiv.ofInjectiveEndo
      (Ah : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
      hinj).toContinuousLinearEquiv
  have hAh_inv (z : EuclideanSpace ℝ (Fin n)) : Ah (Ah_equiv.symm z) = z :=
    Ah_equiv.apply_symm_apply z
  let B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (fderiv ℝ G (0, 0)).comp (inl ℝ _ _)
  let S : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    -(Ah_equiv.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp B
  have hBS (dx : EuclideanSpace ℝ (Fin m)) : B dx + Ah (S dx) = 0 := by
    change B dx + Ah (-Ah_equiv.symm (B dx)) = 0
    rw [map_neg, hAh_inv, add_neg_cancel]
  let liftZ : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
    fun z ↦ (slowParamX m z.1, z.2 + S (slowParamX m z.1))
  have hliftZ_cont : Continuous liftZ :=
    ((slowParamX m).continuous.comp continuous_fst).prodMk
      (continuous_snd.add (S.continuous.comp ((slowParamX m).continuous.comp continuous_fst)))
  have hliftZ_cd : ContDiff ℝ 1 liftZ :=
    ((slowParamX m).contDiff.comp contDiff_fst).prodMk
      (contDiff_snd.add (S.contDiff.comp ((slowParamX m).contDiff.comp contDiff_fst)))
  let W₀ : Set (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin n)) := liftZ ⁻¹' U₀
  have hW₀_open : IsOpen W₀ := hU₀.preimage hliftZ_cont
  have h0W₀ : (0 : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin n)) ∈ W₀ := by
    change ((0 : EuclideanSpace ℝ (Fin m)), (0 : EuclideanSpace ℝ (Fin n)) + S 0) ∈ U₀
    simpa using h0U₀
  let fc : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin (m + 1)) :=
    fun z ↦ joinSlowParam m (slowParamEps m z.1 • F (liftZ z), 0)
  let fh : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) :=
    fun z ↦ G (liftZ z) - Ah z.2 - S (slowParamEps m z.1 • F (liftZ z))
  have hFc_W₀ : ContDiffOn ℝ 1 (fun z ↦ F (liftZ z)) W₀ :=
    hF_c1.comp hliftZ_cd.contDiffOn (fun _ hz ↦ hz)
  have hGc_W₀ : ContDiffOn ℝ 1 (fun z ↦ G (liftZ z)) W₀ :=
    hG_c1.comp hliftZ_cd.contDiffOn (fun _ hz ↦ hz)
  have hEpsF_W₀ :
      ContDiffOn ℝ 1 (fun z : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin n) ↦
        slowParamEps m z.1 • F (liftZ z)) W₀ :=
    ((slowParamEps m).contDiff.comp contDiff_fst).contDiffOn.smul hFc_W₀
  have hfc_c1 : ContDiffOn ℝ 1 fc W₀ :=
    (joinSlowParam m).contDiff.contDiffOn.comp (hEpsF_W₀.prodMk contDiffOn_const)
      (fun _ _ ↦ Set.mem_univ _)
  have hfh_c1 : ContDiffOn ℝ 1 fh W₀ :=
    (hGc_W₀.sub (Ah.contDiff.comp contDiff_snd).contDiffOn).sub
      (S.contDiff.contDiffOn.comp hEpsF_W₀ (fun _ _ ↦ Set.mem_univ _))
  have hlift0 : liftZ 0 = (0, 0) := by simp [liftZ]
  have hjoin_zero : joinSlowParam m ((0 : EuclideanSpace ℝ (Fin m)), (0 : ℝ)) = 0 := map_zero _
  have hfc0 : fc 0 = 0 := by simp [fc, hlift0, hF0, hjoin_zero]
  have hfh0 : fh 0 = 0 := by simp [fh, hlift0, hG0]
  let fstZ : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin (m + 1)) :=
    fst ℝ (EuclideanSpace ℝ (Fin (m + 1))) (EuclideanSpace ℝ (Fin n))
  let sndZ : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) :=
    snd ℝ (EuclideanSpace ℝ (Fin (m + 1))) (EuclideanSpace ℝ (Fin n))
  have hEpsF_deriv0 :
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin n) ↦
        slowParamEps m z.1 • F (liftZ z))
        (0 : (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin n)) →L[ℝ]
          EuclideanSpace ℝ (Fin m)) 0 := by
    have hcont :
        ContinuousAt (fun z : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin n) ↦
          F (liftZ z)) 0 :=
      (hFc_W₀.continuousOn.continuousAt (hW₀_open.mem_nhds h0W₀))
    exact hasFDerivAt_smul_zero_of_apply_zero ((slowParamEps m).comp fstZ)
      (by simp [hlift0, hF0]) hcont
  have hfc' : HasFDerivAt fc
      (0 : (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin n)) →L[ℝ]
        EuclideanSpace ℝ (Fin (m + 1))) 0 := by
    have hp := hEpsF_deriv0.prodMk
      (hasFDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin n)))
    refine ((joinSlowParam m).hasFDerivAt.comp _ hp).congr_fderiv (ext fun _ ↦ ?_)
    simp [hjoin_zero]
  have hfh' : HasFDerivAt fh
      (0 : (EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin n)) →L[ℝ]
        EuclideanSpace ℝ (Fin n)) 0 := by
    have hG_at : HasFDerivAt G (fderiv ℝ G (0, 0)) (liftZ 0) := by
      rw [hlift0]
      exact ((hG_c1.contDiffAt (hU₀.mem_nhds h0U₀)).differentiableAt one_ne_zero).hasFDerivAt
    have hlift_d : HasFDerivAt liftZ
        (((slowParamX m).comp fstZ).prod (sndZ + S.comp ((slowParamX m).comp fstZ))) 0 :=
      ((slowParamX m).comp fstZ).hasFDerivAt.prodMk
        (sndZ.hasFDerivAt.add (S.comp ((slowParamX m).comp fstZ)).hasFDerivAt)
    have hGlift := hG_at.comp (0 : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin n))
      hlift_d
    have hAh_at := (Ah.comp sndZ).hasFDerivAt (x := 0)
    have hS_at := S.hasFDerivAt.comp
      (0 : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin n)) hEpsF_deriv0
    refine ((hGlift.sub hAh_at).sub hS_at).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨dxε, duy⟩
    have hsplit : (slowParamX m dxε, duy + S (slowParamX m dxε)) =
        ((slowParamX m dxε, (0 : EuclideanSpace ℝ (Fin n))) :
          EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) +
        ((0 : EuclideanSpace ℝ (Fin m)), duy + S (slowParamX m dxε)) := by
      ext <;> simp
    simp only [zero_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, add_apply, map_zero, sub_zero]
    change (fderiv ℝ G (0, 0)) (slowParamX m dxε, duy + S (slowParamX m dxε)) - Ah duy = 0
    rw [hsplit, map_add]
    have hB_eq : fderiv ℝ G (0, 0) (slowParamX m dxε, 0) = B (slowParamX m dxε) := rfl
    have hAh_eq : fderiv ℝ G (0, 0) (0, duy + S (slowParamX m dxε)) =
        Ah (duy + S (slowParamX m dxε)) := by rw [hAh_def]; rfl
    rw [hB_eq, hAh_eq, map_add, add_comm (Ah duy), ← add_assoc, add_sub_cancel_right]
    exact hBS (slowParamX m dxε)
  have hAc_bound :
      ∀ t : ℝ, ‖NormedSpace.exp (t • (0 : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (m + 1))))‖ ≤ (1 : ℝ) * Real.exp (0 * |t|) := fun t ↦ by
    rw [smul_zero, NormedSpace.exp_zero, norm_one]; simp
  obtain ⟨_, _, _, u_h, U_c, _, _, _, _, hu_c1, hu0, hu', hU_c_open, h0U_c, hU_c⟩ :=
    Dynamics.exists_local_c1_centerManifold
      (0 : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) Ah Ps
      hAhPs one_pos hKh le_rfl hα hAc_bound hs hu hW₀_open h0W₀ hfc_c1 hfh_c1 hfc0 hfh0 hfc' hfh'
  let h : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ u_h (joinSlowParam m p) + S p.1
  let U : Set (EuclideanSpace ℝ (Fin m) × ℝ) := joinSlowParam m ⁻¹' U_c
  have hh_c1 : ContDiff ℝ 1 h :=
    (hu_c1.comp (joinSlowParam m).contDiff).add (S.contDiff.comp contDiff_fst)
  have hh0 : h (0, 0) = 0 := by simp [h, hjoin_zero, hu0]
  have hU_open : IsOpen U := hU_c_open.preimage (joinSlowParam m).continuous
  have h0U : ((0 : EuclideanSpace ℝ (Fin m)), (0 : ℝ)) ∈ U := by
    simpa [U, hjoin_zero] using h0U_c
  have htan : ∀ dx : EuclideanSpace ℝ (Fin m),
      (fderiv ℝ G (0, 0)) (dx, fderiv ℝ (fun x ↦ h (x, 0)) 0 dx) = 0 := by
    intro dx
    have hjoin0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin m) ↦ joinSlowParam m (x, 0))
        ((joinSlowParam m).comp (inl ℝ (EuclideanSpace ℝ (Fin m)) ℝ)) 0 :=
      (joinSlowParam m).hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin m))
        ((hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin m))).prodMk
          (hasFDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin m))))
    have hu'0 : HasFDerivAt u_h (0 : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin n)) (joinSlowParam m (0, 0)) := hjoin_zero ▸ hu'
    have hu_slice := (hu'0.comp (f := fun x : EuclideanSpace ℝ (Fin m) ↦ joinSlowParam m (x, 0))
      0 hjoin0).congr_fderiv (by ext; simp :
        (0 : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp _ = 0)
    have hfd_S := (hu_slice.add S.hasFDerivAt).congr_fderiv (zero_add S)
    rw [show (fun x : EuclideanSpace ℝ (Fin m) ↦ h (x, 0)) =
        (u_h ∘ fun x ↦ joinSlowParam m (x, 0)) + ⇑S from rfl, hfd_S.fderiv]
    rw [show (dx, S dx) = (dx, (0 : EuclideanSpace ℝ (Fin n))) + (0, S dx) by ext <;> simp,
      map_add, show fderiv ℝ G (0, 0) (0, S dx) = Ah (S dx) by rw [hAh_def]; rfl]
    exact hBS dx
  refine ⟨h, U, hh_c1, hh0, htan, hU_open, h0U, fun p hpU ↦ ?_⟩
  obtain ⟨hpW₀, hpde⟩ := hU_c (joinSlowParam m p) hpU
  have hlift_eq : liftZ (joinSlowParam m p, u_h (joinSlowParam m p)) = (p.1, h p) := by
    simp [liftZ, h]
  refine ⟨hlift_eq ▸ hpW₀, ?_⟩
  have hjoin_x : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin m) ↦ joinSlowParam m (x', p.2))
      ((joinSlowParam m).comp (inl ℝ (EuclideanSpace ℝ (Fin m)) ℝ)) p.1 :=
    (joinSlowParam m).hasFDerivAt.comp p.1
      ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1))
  have hhx_deriv : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin m) ↦ h (x', p.2))
      ((fderiv ℝ u_h (joinSlowParam m p)).comp
        ((joinSlowParam m).comp (inl ℝ (EuclideanSpace ℝ (Fin m)) ℝ)) + S) p.1 :=
    ((hu_c1.differentiable one_ne_zero (joinSlowParam m p)).hasFDerivAt.comp p.1 hjoin_x).add
      S.hasFDerivAt
  rw [hhx_deriv.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  have hpde' :
      (fderiv ℝ u_h (joinSlowParam m p)) (fc (joinSlowParam m p, u_h (joinSlowParam m p))) =
        Ah (u_h (joinSlowParam m p)) + fh (joinSlowParam m p, u_h (joinSlowParam m p)) := by
    rw [Dynamics.invarianceDefect_apply, zero_apply, zero_add, sub_sub, sub_eq_zero] at hpde
    exact hpde
  simp only [fc, fh, hlift_eq, slowParamEps_joinSlowParam] at hpde'
  rw [hpde']
  abel

/-- **Existence of a local `C¹` slow-fast center manifold (Eq. `(6)`).** If `F` and `G`
are `C¹` on an open neighborhood `U₀` of `(0, 0)` with `F(0, 0) = 0`, `G(0, 0) = 0`, and fast
linearization `D_y G(0, 0)` hyperbolic (no purely imaginary eigenvalues), then there exists a
globally `C¹` local center manifold graph `h : ℝ^m × ℝ → ℝ^n` with `h(0, 0) = 0` tangent to
`D_x G(0, 0) + D_y G(0, 0) D_x h(0, 0) = 0`, and an open neighborhood `U` of `(0, 0)` on which
`D_x h(x, ε) (ε F(x, h(x, ε))) = G(x, h(x, ε))`. -/
theorem exists_local_c1_slowFast_centerManifold
    {U₀ : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))}
    (hU₀ : IsOpen U₀) (h0U₀ : (0, 0) ∈ U₀)
    {F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {G : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF_c1 : ContDiffOn ℝ 1 F U₀) (hG_c1 : ContDiffOn ℝ 1 G U₀)
    (hF0 : F (0, 0) = 0) (hG0 : G (0, 0) = 0)
    (hAh : ∀ (μ : ℝ) (v w : EuclideanSpace ℝ (Fin n)),
      (fderiv ℝ G (0, 0)) (0, v) = -μ • w → (fderiv ℝ G (0, 0)) (0, w) = μ • v →
        v = 0 ∧ w = 0) :
    ∃ (h : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin n))
      (U : Set (EuclideanSpace ℝ (Fin m) × ℝ)),
      ContDiff ℝ 1 h ∧ h (0, 0) = 0 ∧
      (∀ dx : EuclideanSpace ℝ (Fin m),
        (fderiv ℝ G (0, 0)) (dx, fderiv ℝ (fun x ↦ h (x, 0)) 0 dx) = 0) ∧
      IsOpen U ∧ ((0 : EuclideanSpace ℝ (Fin m)), (0 : ℝ)) ∈ U ∧
      ∀ p ∈ U, (p.1, h p) ∈ U₀ ∧
        fderiv ℝ (fun x' ↦ h (x', p.2)) p.1 (p.2 • F (p.1, h p)) = G (p.1, h p) := by
  let Ah : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (fderiv ℝ G (0, 0)).comp (inr ℝ _ _)
  obtain ⟨Ps, _, hAhPs, Kh, α, hKh, hα, hs, hu⟩ :=
    Ah.exists_projection_exponential_bounds hAh
  exact exists_local_c1_slowFast_centerManifold_of_dichotomy hU₀ h0U₀ hF_c1 hG_c1 hF0 hG0
    Ah Ps rfl hAhPs hKh hα hs hu

/-- **Characteristic-polynomial form of `exists_local_c1_slowFast_centerManifold`.** When every
complex root of the characteristic polynomial of `D_y G(0, 0)` has nonzero real part, there exists
a local `C¹` center manifold `y = h(x, ε)` solving the invariance PDE on a neighborhood of `(0, 0)`.
-/
theorem exists_local_c1_slowFast_centerManifold_of_charpoly
    {U₀ : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))}
    (hU₀ : IsOpen U₀) (h0U₀ : (0, 0) ∈ U₀)
    {F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {G : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF_c1 : ContDiffOn ℝ 1 F U₀) (hG_c1 : ContDiffOn ℝ 1 G U₀)
    (hF0 : F (0, 0) = 0) (hG0 : G (0, 0) = 0)
    (hAh : ∀ z : ℂ, Polynomial.aeval z
      (((fderiv ℝ G (0, 0)).comp (inr ℝ _ _) :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).charpoly = 0 →
      z.re ≠ 0) :
    ∃ (h : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin n))
      (U : Set (EuclideanSpace ℝ (Fin m) × ℝ)),
      ContDiff ℝ 1 h ∧ h (0, 0) = 0 ∧
      (∀ dx : EuclideanSpace ℝ (Fin m),
        (fderiv ℝ G (0, 0)) (dx, fderiv ℝ (fun x ↦ h (x, 0)) 0 dx) = 0) ∧
      IsOpen U ∧ ((0 : EuclideanSpace ℝ (Fin m)), (0 : ℝ)) ∈ U ∧
      ∀ p ∈ U, (p.1, h p) ∈ U₀ ∧
        fderiv ℝ (fun x' ↦ h (x', p.2)) p.1 (p.2 • F (p.1, h p)) = G (p.1, h p) := by
  let Ah : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (fderiv ℝ G (0, 0)).comp (inr ℝ _ _)
  obtain ⟨Ps, _, hAhPs, Kh, α, hKh, hα, hs, hu⟩ :=
    Ah.exists_projection_exponential_bounds_of_charpoly hAh
  exact exists_local_c1_slowFast_centerManifold_of_dichotomy hU₀ h0U₀ hF_c1 hG_c1 hF0 hG0
    Ah Ps rfl hAhPs hKh hα hs hu

/-- **One-dimensional fast specialization (`n = 1`):** when `n = 1`, invertibility
(`LinearMap.det ≠ 0`) of `D_y G(0, 0)` automatically implies hyperbolicity and yields the local `C¹`
center manifold `y = h(x, ε)`. -/
theorem exists_local_c1_slowFast_centerManifold_one
    {U₀ : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin 1))}
    (hU₀ : IsOpen U₀) (h0U₀ : (0, 0) ∈ U₀)
    {F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin m)}
    {G : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hF_c1 : ContDiffOn ℝ 1 F U₀) (hG_c1 : ContDiffOn ℝ 1 G U₀)
    (hF0 : F (0, 0) = 0) (hG0 : G (0, 0) = 0)
    (hdet : LinearMap.det (((fderiv ℝ G (0, 0)).comp (inr ℝ _ _) :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) :
      EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) ≠ 0) :
    ∃ (h : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin 1))
      (U : Set (EuclideanSpace ℝ (Fin m) × ℝ)),
      ContDiff ℝ 1 h ∧ h (0, 0) = 0 ∧
      (∀ dx : EuclideanSpace ℝ (Fin m),
        (fderiv ℝ G (0, 0)) (dx, fderiv ℝ (fun x ↦ h (x, 0)) 0 dx) = 0) ∧
      IsOpen U ∧ ((0 : EuclideanSpace ℝ (Fin m)), (0 : ℝ)) ∈ U ∧
      ∀ p ∈ U, (p.1, h p) ∈ U₀ ∧
        fderiv ℝ (fun x' ↦ h (x', p.2)) p.1 (p.2 • F (p.1, h p)) = G (p.1, h p) := by
  let Ah : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (fderiv ℝ G (0, 0)).comp (inr ℝ _ _)
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let a : ℝ := Ah e₀ 0
  have hAh_apply (v : EuclideanSpace ℝ (Fin 1)) : Ah v = (v 0 * a) • e₀ := by
    have hv : v = v 0 • e₀ := PiLp.ext fun i ↦ by fin_cases i; simp [e₀]
    calc Ah v = Ah (v 0 • e₀) := congrArg Ah hv
      _ = v 0 • Ah e₀ := map_smul Ah (v 0) e₀
      _ = v 0 • (a • e₀) := by
        congr 1
        refine PiLp.ext fun i ↦ ?_
        fin_cases i
        simp [a, e₀]
      _ = (v 0 * a) • e₀ := smul_smul (v 0) a e₀
  have ha0 : a ≠ 0 := by
    intro ha
    apply hdet
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot]
    intro hbot
    have he₀ :
        e₀ ∈ LinearMap.ker (Ah : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) := by
      change Ah e₀ = 0
      rw [hAh_apply e₀, ha, mul_zero, zero_smul]
    rw [hbot, Submodule.mem_bot] at he₀
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) he₀
    simp [e₀] at h1
  refine exists_local_c1_slowFast_centerManifold hU₀ h0U₀ hF_c1 hG_c1 hF0 hG0
    fun μ v w hv hw ↦ ?_
  change Ah v = -μ • w at hv
  change Ah w = μ • v at hw
  have hv0 : v 0 * a = -μ * w 0 := by
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) hv
    simpa [hAh_apply, e₀, mul_comm] using h0
  have hw0 : w 0 * a = μ * v 0 := by
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) hw
    simpa [hAh_apply, e₀, mul_comm] using h0
  have hsq : (a ^ 2 + μ ^ 2) * v 0 = 0 ∧ (a ^ 2 + μ ^ 2) * w 0 = 0 := by
    refine ⟨?_, ?_⟩
    · calc (a ^ 2 + μ ^ 2) * v 0 = a * (v 0 * a) + μ * (μ * v 0) := by ring
        _ = a * (-μ * w 0) + μ * (w 0 * a) := by rw [hv0, hw0]
        _ = 0 := by ring
    · calc (a ^ 2 + μ ^ 2) * w 0 = a * (w 0 * a) - μ * (-μ * w 0) := by ring
        _ = a * (μ * v 0) - μ * (v 0 * a) := by rw [hw0, hv0]
        _ = 0 := by ring
  have hpos : a ^ 2 + μ ^ 2 ≠ 0 := by
    have : 0 < a ^ 2 := sq_pos_iff.mpr ha0
    nlinarith [sq_nonneg μ]
  have hv_zero : v 0 = 0 := (mul_eq_zero.mp hsq.1).resolve_left hpos
  have hw_zero : w 0 = 0 := (mul_eq_zero.mp hsq.2).resolve_left hpos
  exact ⟨PiLp.ext fun i ↦ by fin_cases i; exact hv_zero,
    PiLp.ext fun i ↦ by fin_cases i; exact hw_zero⟩

/-- **Counterexample for `n ≥ 2` when only `det(D_y G(0, 0)) ≠ 0` is assumed.** On `ℝ¹ × ℝ²`
with `F(x, y) = 0` and `G(x, y) = (-y₁, y₀)`, `F` and `G` are smooth with equilibrium `(0, 0)` and
`det(D_y G(0, 0)) = 1 ≠ 0`, yet `D_y G(0, 0)` fails hyperbolicity (purely imaginary eigenvalues
`±i`), and every nonzero fast initial condition yields a periodic layer trajectory preserving
`‖y(τ)‖ = ‖y₀‖ > 0` for all `τ : ℝ` instead of collapsing exponentially to the center manifold. -/
theorem not_hyperbolic_of_det_ne_zero_nontrivial :
    ∃ (F : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (G : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ ⊤ F ∧ ContDiff ℝ ⊤ G ∧ F (0, 0) = 0 ∧ G (0, 0) = 0 ∧
      LinearMap.det (((fderiv ℝ G (0, 0)).comp (inr ℝ _ _) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = 1 ∧
      ¬ (∀ (μ : ℝ) (v w : EuclideanSpace ℝ (Fin 2)),
        (fderiv ℝ G (0, 0)) (0, v) = -μ • w → (fderiv ℝ G (0, 0)) (0, w) = μ • v →
          v = 0 ∧ w = 0) ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin 1)) (y₀ : EuclideanSpace ℝ (Fin 2)) (ε : ℝ),
        let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦
          WithLp.toLp 2 ![Real.cos τ * y₀ 0 - Real.sin τ * y₀ 1,
            Real.sin τ * y₀ 0 + Real.cos τ * y₀ 1]
        (∀ τ : ℝ, HasDerivAt (fun _ : ℝ ↦ x₀) (ε • F (x₀, y τ)) τ ∧
          HasDerivAt y (G (x₀, y τ)) τ ∧ ‖y τ‖ = ‖y₀‖) := by
  let F : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
    fun _ ↦ 0
  let G_lin : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun p ↦ WithLp.toLp 2 ![-p.2 1, p.2 0]
      map_add' := fun p q ↦ PiLp.ext fun i ↦ by
        fin_cases i
        · simp [add_comm]
        · simp
      map_smul' := fun r p ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp
      cont := (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun i ↦ by
          fin_cases i
          · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_snd).neg
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_snd) }
  have hG_apply (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
      G_lin p i = ![-p.2 1, p.2 0] i := rfl
  let Ah : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := G_lin.comp (inr ℝ _ _)
  have hG_fderiv : fderiv ℝ G_lin (0, 0) = G_lin := G_lin.hasFDerivAt.fderiv
  have hAh_eq : (fderiv ℝ G_lin (0, 0)).comp (inr ℝ _ _) = Ah := by rw [hG_fderiv]
  have hdet : LinearMap.det (Ah : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = 1 := by
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    rw [← LinearMap.det_toMatrix b.toBasis]
    have hm : LinearMap.toMatrix b.toBasis b.toBasis
        (Ah : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
        Matrix.of (fun i j : Fin 2 ↦ match i, j with
          | 0, 1 => (-1 : ℝ)
          | 1, 0 => 1
          | _, _ => 0) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Ah, b, LinearMap.toMatrix_apply, hG_apply]
    rw [hm, Matrix.det_fin_two]
    norm_num
  refine ⟨F, G_lin, contDiff_const, G_lin.contDiff, rfl, map_zero G_lin, ?_, ?_, ?_⟩
  · rwa [hAh_eq]
  · intro hhyp
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have hv : (fderiv ℝ G_lin (0, 0)) (0, e₀) = -(-1 : ℝ) • e₁ := by
      rw [hG_fderiv]; refine PiLp.ext fun i ↦ ?_; rw [hG_apply]; fin_cases i <;> simp [e₀, e₁]
    have hw : (fderiv ℝ G_lin (0, 0)) (0, e₁) = (-1 : ℝ) • e₀ := by
      rw [hG_fderiv]; refine PiLp.ext fun i ↦ ?_; rw [hG_apply]; fin_cases i <;> simp [e₀, e₁]
    have h0 := (hhyp (-1) e₀ e₁ hv hw).1
    have hcomp := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [e₀] at hcomp
  · intro x₀ y₀ ε
    dsimp only
    intro τ
    refine ⟨by simpa [F] using hasDerivAt_const τ x₀, ?_, ?_⟩
    · let u₁ : EuclideanSpace ℝ (Fin 2) := y₀
      let u₂ : EuclideanSpace ℝ (Fin 2) := G_lin (0, y₀)
      have hy_eq :
          (fun s : ℝ ↦ WithLp.toLp 2 ![Real.cos s * y₀ 0 - Real.sin s * y₀ 1,
            Real.sin s * y₀ 0 + Real.cos s * y₀ 1]) =
          fun s : ℝ ↦ Real.cos s • u₁ + Real.sin s • u₂ := by
        funext s
        refine PiLp.ext fun i ↦ ?_
        fin_cases i <;> simp [u₁, u₂, hG_apply] <;> ring
      have hd := ((Real.hasDerivAt_cos τ).smul_const u₁).add
        ((Real.hasDerivAt_sin τ).smul_const u₂)
      rw [hy_eq]
      refine hd.congr_deriv ?_
      refine PiLp.ext fun i ↦ ?_
      rw [hG_apply]
      fin_cases i <;> simp [u₁, u₂, hG_apply] <;> ring
    · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsc : Real.sin τ ^ 2 + Real.cos τ ^ 2 = 1 := Real.sin_sq_add_cos_sq τ
      nlinarith [sq (y₀ 0), sq (y₀ 1), hsc]

end GeneralCenterManifold

section FokkerPlanckWKB

variable {m n : ℕ}

/-- Partial derivative of a scalar function `f` on `ℝᵐ × ℝⁿ` along the `i`-th slow coordinate
basis vector `(EuclideanSpace.single i 1, 0)`. -/
noncomputable def partialX (i : Fin m)
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ f z (EuclideanSpace.single i 1, 0)

/-- Defining formula for `Papers.arxiv_1307_7581.partialX`. -/
theorem partialX_def (i : Fin m)
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    partialX i f z = fderiv ℝ f z (EuclideanSpace.single i 1, 0) := (rfl)

/-- The slow partial derivative of a constant function vanishes. -/
theorem partialX_const (i : Fin m) (c : ℝ)
    (z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    partialX i (fun _ ↦ c) z = 0 := by simp [partialX_def]

/-- For a differentiable function `f`, `Papers.arxiv_1307_7581.partialX` agrees with the
one-dimensional coordinate directional derivative at `0`. -/
theorem partialX_eq_deriv (i : Fin m)
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f z) :
    partialX i f z =
      deriv (fun h : ℝ ↦ f (z.1 + h • EuclideanSpace.single i 1, z.2)) 0 := by
  let γ : ℝ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
    fun h ↦ (z.1 + h • EuclideanSpace.single i 1, z.2)
  have h1 : HasDerivAt (fun h : ℝ ↦ z.1 + h • EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) 0 := by
    simpa using
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add z.1
  have hpath : HasDerivAt γ (EuclideanSpace.single i 1, (0 : EuclideanSpace ℝ (Fin n))) 0 :=
    h1.prodMk (hasDerivAt_const (0 : ℝ) z.2)
  have hγ0 : γ 0 = z := by simp [γ]
  have hfγ : HasFDerivAt f (fderiv ℝ f z) (γ 0) := hγ0 ▸ hf.hasFDerivAt
  simpa [partialX_def, Function.comp_def, γ] using (hfγ.comp_hasDerivAt (0 : ℝ) hpath).deriv.symm

/-- Partial derivative of a scalar function `f` on `ℝᵐ × ℝⁿ` along the `j`-th fast coordinate
basis vector `(0, EuclideanSpace.single j 1)`. -/
noncomputable def partialY (j : Fin n)
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ f z (0, EuclideanSpace.single j 1)

/-- Defining formula for `Papers.arxiv_1307_7581.partialY`. -/
theorem partialY_def (j : Fin n)
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    partialY j f z = fderiv ℝ f z (0, EuclideanSpace.single j 1) := (rfl)

/-- The fast partial derivative of a constant function vanishes. -/
theorem partialY_const (j : Fin n) (c : ℝ)
    (z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    partialY j (fun _ ↦ c) z = 0 := by simp [partialY_def]

/-- For a differentiable function `f`, `Papers.arxiv_1307_7581.partialY` agrees with the
one-dimensional coordinate directional derivative at `0`. -/
theorem partialY_eq_deriv (j : Fin n)
    {f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f z) :
    partialY j f z =
      deriv (fun h : ℝ ↦ f (z.1, z.2 + h • EuclideanSpace.single j 1)) 0 := by
  let γ : ℝ → EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
    fun h ↦ (z.1, z.2 + h • EuclideanSpace.single j 1)
  have h2 : HasDerivAt (fun h : ℝ ↦ z.2 + h • EuclideanSpace.single j 1)
      (EuclideanSpace.single j 1) 0 := by
    simpa using
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add z.2
  have hpath : HasDerivAt γ ((0 : EuclideanSpace ℝ (Fin m)), EuclideanSpace.single j 1) 0 :=
    (hasDerivAt_const (0 : ℝ) z.1).prodMk h2
  have hγ0 : γ 0 = z := by simp [γ]
  have hfγ : HasFDerivAt f (fderiv ℝ f z) (γ 0) := hγ0 ▸ hf.hasFDerivAt
  simpa [partialY_def, Function.comp_def, γ] using (hfγ.comp_hasDerivAt (0 : ℝ) hpath).deriv.symm

/-- Unified coordinate partial derivative on `ℝᵐ × ℝⁿ` indexed by `Fin m ⊕ Fin n`. -/
noncomputable def partialZ (k : Fin m ⊕ Fin n)
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  Sum.elim (fun i ↦ partialX i f z) (fun j ↦ partialY j f z) k

/-- Defining formula for `Papers.arxiv_1307_7581.partialZ`. -/
theorem partialZ_def (k : Fin m ⊕ Fin n)
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    partialZ k f z = Sum.elim (fun i ↦ partialX i f z) (fun j ↦ partialY j f z) k := rfl

@[simp, grind =]
theorem partialZ_inl (i : Fin m)
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    partialZ (Sum.inl i) f z = partialX i f z := rfl

@[simp, grind =]
theorem partialZ_inr (j : Fin n)
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    partialZ (Sum.inr j) f z = partialY j f z := rfl

/-- Pure second partial derivative of a scalar function `f` on `ℝᵐ × ℝⁿ` along the `i`-th slow
coordinate. -/
noncomputable def secondPartialX (i : Fin m)
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  partialX i (partialX i f) z

/-- Defining formula for `Papers.arxiv_1307_7581.secondPartialX`. -/
theorem secondPartialX_def (i : Fin m)
    (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    secondPartialX i f z = partialX i (partialX i f) z := (rfl)

/-- The second slow partial derivative of a constant function vanishes. -/
theorem secondPartialX_const (i : Fin m) (c : ℝ)
    (z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    secondPartialX i (fun _ ↦ c) z = 0 := by
  simp only [secondPartialX_def, partialX_def]
  change fderiv ℝ (fun w ↦ fderiv ℝ (fun _ ↦ c) w (EuclideanSpace.single i 1, 0)) z
    (EuclideanSpace.single i 1, 0) = 0
  simp

/-- Coordinate projection of the combined drift vector `(F, G_drift)` indexed by `Fin m ⊕ Fin n`.
-/
noncomputable def driftCoord
    (F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (G_drift : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (k : Fin m ⊕ Fin n) (z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  Sum.elim (fun i ↦ F z i) (fun j ↦ G_drift z j) k

/-- Defining formula for `Papers.arxiv_1307_7581.driftCoord`. -/
theorem driftCoord_def
    (F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (G_drift : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (k : Fin m ⊕ Fin n) (z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    driftCoord F G_drift k z = Sum.elim (fun i ↦ F z i) (fun j ↦ G_drift z j) k := rfl

@[simp, grind =]
theorem driftCoord_inl
    (F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (G_drift : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (i : Fin m) (z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    driftCoord F G_drift (Sum.inl i) z = F z i := rfl

@[simp, grind =]
theorem driftCoord_inr
    (F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (G_drift : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (j : Fin n) (z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    driftCoord F G_drift (Sum.inr j) z = G_drift z j := rfl

/-- **Time-dependent Fokker–Planck residual (Eq. `(7)`)** for general diffusion matrix
`D : (ℝᵐ × ℝⁿ) → (Fin m ⊕ Fin n) → (Fin m ⊕ Fin n) → ℝ`:
`∂_t ρ + ∑ i, ∂_{z_i} (ρ F_i) - ∑ i j, ∂²_{z_i z_j} (D_{ij} ρ)`. -/
noncomputable def fokkerPlanckTimeResidual
    (ρ : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) × ℝ → ℝ)
    (F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (G_drift : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) →
      (Fin m ⊕ Fin n) → (Fin m ⊕ Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  deriv (fun s ↦ ρ (z, s)) t +
    (∑ k : Fin m ⊕ Fin n, partialZ k (fun w ↦ ρ (w, t) * driftCoord F G_drift k w) z) -
    ∑ k : Fin m ⊕ Fin n, ∑ l : Fin m ⊕ Fin n,
      partialZ k (partialZ l (fun w ↦ D w k l * ρ (w, t))) z

/-- Defining formula for `Papers.arxiv_1307_7581.fokkerPlanckTimeResidual`. -/
theorem fokkerPlanckTimeResidual_def
    (ρ : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) × ℝ → ℝ)
    (F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (G_drift : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) →
      (Fin m ⊕ Fin n) → (Fin m ⊕ Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    fokkerPlanckTimeResidual ρ F G_drift D z t =
      deriv (fun s ↦ ρ (z, s)) t +
        (∑ k : Fin m ⊕ Fin n, partialZ k (fun w ↦ ρ (w, t) * driftCoord F G_drift k w) z) -
        ∑ k : Fin m ⊕ Fin n, ∑ l : Fin m ⊕ Fin n,
          partialZ k (partialZ l (fun w ↦ D w k l * ρ (w, t))) z := rfl

/-- **General matrix stationary Fokker–Planck residual (Eq. `(8)`):**
`∑ i, ∂_{z_i} (ρ F_i) - ∑ i j, ∂²_{z_i z_j} (D_{ij} ρ)`. -/
noncomputable def generalStationaryFokkerPlanckResidual
    (ρ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (G_drift : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) →
      (Fin m ⊕ Fin n) → (Fin m ⊕ Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ k : Fin m ⊕ Fin n, partialZ k (fun w ↦ ρ w * driftCoord F G_drift k w) z) -
    ∑ k : Fin m ⊕ Fin n, ∑ l : Fin m ⊕ Fin n,
      partialZ k (partialZ l (fun w ↦ D w k l * ρ w)) z

/-- Defining formula for `Papers.arxiv_1307_7581.generalStationaryFokkerPlanckResidual`. -/
theorem generalStationaryFokkerPlanckResidual_def
    (ρ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (G_drift : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) →
      (Fin m ⊕ Fin n) → (Fin m ⊕ Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    generalStationaryFokkerPlanckResidual ρ F G_drift D z =
      (∑ k : Fin m ⊕ Fin n, partialZ k (fun w ↦ ρ w * driftCoord F G_drift k w) z) -
        ∑ k : Fin m ⊕ Fin n, ∑ l : Fin m ⊕ Fin n,
          partialZ k (partialZ l (fun w ↦ D w k l * ρ w)) z := rfl

/-- A time-independent density `ρ (z, t) = ρ₀ z` solves the time-dependent Fokker–Planck equation
`(7)` if and only if `ρ₀` solves the stationary Fokker–Planck equation `(8)`. -/
theorem fokkerPlanckTimeResidual_of_timeIndep
    (ρ₀ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (G_drift : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) →
      (Fin m ⊕ Fin n) → (Fin m ⊕ Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    fokkerPlanckTimeResidual (fun p ↦ ρ₀ p.1) F G_drift D z t =
      generalStationaryFokkerPlanckResidual ρ₀ F G_drift D z := by
  rw [fokkerPlanckTimeResidual_def, generalStationaryFokkerPlanckResidual_def]
  dsimp only; rw [deriv_const, zero_add]

/-- **WKB probability density ansatz.** Given prefactor `C`, noise intensity `D`, and action
potential `R : ℝᵐ × ℝⁿ → ℝ`, `wkbDensity C D R z = C * exp (-R z / (2 * D))`. -/
noncomputable def wkbDensity (C D : ℝ)
    (R : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  C * Real.exp (-(R z) / (2 * D))

/-- Defining formula for `Papers.arxiv_1307_7581.wkbDensity`. -/
theorem wkbDensity_def (C D : ℝ)
    (R : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    wkbDensity C D R z = C * Real.exp (-(R z) / (2 * D)) := (rfl)

/-- The WKB density with zero prefactor vanishes identically. -/
@[simp, grind =] theorem wkbDensity_zero_left (D : ℝ)
    (R : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    wkbDensity 0 D R z = 0 := by simp [wkbDensity_def]

/-- The WKB density is nonzero whenever its prefactor `C` is nonzero. -/
theorem wkbDensity_ne_zero {C : ℝ} (hC : C ≠ 0) (D : ℝ)
    (R : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    wkbDensity C D R z ≠ 0 := mul_ne_zero hC (Real.exp_ne_zero _)

/-- The WKB density is strictly positive whenever its prefactor `C` is strictly positive. -/
theorem wkbDensity_pos {C : ℝ} (hC : 0 < C) (D : ℝ)
    (R : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    0 < wkbDensity C D R z := mul_pos hC (Real.exp_pos _)

/-- **Stationary Fokker–Planck residual (Eq. `(9)`)** for isotropic additive noise
of intensity `D` acting exclusively on the `m` slow variables:
`∑ i, ∂_{x_i} (ρ F_i) + ∑ j, ∂_{y_j} (ρ G_j) - D ∑ i, ∂²_{x_i} ρ`. -/
noncomputable def stationaryFokkerPlanckResidual
    (ρ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (G_drift : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D : ℝ) (z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ i : Fin m, partialX i (fun w ↦ ρ w * F w i) z) +
    (∑ j : Fin n, partialY j (fun w ↦ ρ w * G_drift w j) z) -
    D * ∑ i : Fin m, secondPartialX i ρ z

/-- Defining formula for `Papers.arxiv_1307_7581.stationaryFokkerPlanckResidual`. -/
theorem stationaryFokkerPlanckResidual_def
    (ρ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (G_drift : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D : ℝ) (z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    stationaryFokkerPlanckResidual ρ F G_drift D z =
      (∑ i : Fin m, partialX i (fun w ↦ ρ w * F w i) z) +
        (∑ j : Fin n, partialY j (fun w ↦ ρ w * G_drift w j) z) -
        D * ∑ i : Fin m, secondPartialX i ρ z := (rfl)

/-- **Reduction from Eq. `(8)` to Eq. `(9)`.** When `D_{ij} = D₀ δ_{ij}` on
the slow variables and vanishes whenever either index is a fast variable,
`generalStationaryFokkerPlanckResidual` specializes to `stationaryFokkerPlanckResidual` for every
`C²` density `ρ`. -/
theorem generalStationaryFokkerPlanckResidual_of_diag_slow
    {ρ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ} (hρ : ContDiff ℝ 2 ρ)
    (F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (G_drift : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D₀ : ℝ) (z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    let Dmat : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) →
        (Fin m ⊕ Fin n) → (Fin m ⊕ Fin n) → ℝ :=
      fun _ k l ↦ match k, l with
        | Sum.inl i, Sum.inl j => if i = j then D₀ else 0
        | _, _ => 0
    generalStationaryFokkerPlanckResidual ρ F G_drift Dmat z =
      stationaryFokkerPlanckResidual ρ F G_drift D₀ z := by
  intro Dmat
  rw [generalStationaryFokkerPlanckResidual_def, stationaryFokkerPlanckResidual_def,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hzl : ∀ (i' : Fin m) (f : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ),
      partialZ (Sum.inl i') f = partialX i' f := fun _ _ ↦ rfl
  have hzero_z : ∀ k : Fin m ⊕ Fin n, partialZ k (fun _ ↦ (0 : ℝ)) = fun _ ↦ 0 :=
    fun k ↦ funext fun w ↦ by rcases k with i' | j' <;> simp [partialX_const, partialY_const]
  refine congrArg₂ (· - ·) rfl ?_
  · rw [Finset.mul_sum]
    have hfast : ∀ j : Fin n,
        (∑ l : Fin m ⊕ Fin n,
          partialZ (Sum.inr j) (partialZ l (fun w ↦ Dmat w (Sum.inr j) l * ρ w)) z) = 0 := by
      intro j
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have h0 : (fun w ↦ Dmat w (Sum.inr j) l * ρ w) = fun _ ↦ (0 : ℝ) := by
        ext w; simp [Dmat]
      rw [h0, hzero_z l, partialZ_inr]
      exact partialY_const j 0 z
    rw [Finset.sum_eq_zero (fun j _ ↦ hfast j), add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_sum_type]
    have hfast_inner : (∑ j' : Fin n,
        partialZ (Sum.inl i)
          (partialZ (Sum.inr j') (fun w ↦ Dmat w (Sum.inl i) (Sum.inr j') * ρ w)) z) = 0 := by
      refine Finset.sum_eq_zero fun j' _ ↦ ?_
      have h0 : (fun w ↦ Dmat w (Sum.inl i) (Sum.inr j') * ρ w) = fun _ ↦ (0 : ℝ) := by
        ext w; simp [Dmat]
      rw [h0, hzero_z (Sum.inr j'), partialZ_inl]
      exact partialX_const i 0 z
    rw [hfast_inner, add_zero]
    have hdiag : (∑ i' : Fin m,
        partialZ (Sum.inl i)
          (partialZ (Sum.inl i') (fun w ↦ Dmat w (Sum.inl i) (Sum.inl i') * ρ w)) z) =
        partialX i (partialX i (fun w ↦ D₀ * ρ w)) z := by
      rw [Finset.sum_eq_single i]
      · have h0 : (fun w ↦ Dmat w (Sum.inl i) (Sum.inl i) * ρ w) = fun w ↦ D₀ * ρ w := by
          ext w; simp [Dmat]
        rw [h0, hzl i, hzl i]
      · intro i' _ hne
        have h0 : (fun w ↦ Dmat w (Sum.inl i) (Sum.inl i') * ρ w) = fun _ ↦ (0 : ℝ) := by
          ext w; simp [Dmat, hne.symm]
        rw [h0, hzero_z (Sum.inl i'), partialZ_inl]
        exact partialX_const i 0 z
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rw [hdiag]
    have hlin1 : partialX i (fun w ↦ D₀ * ρ w) = fun w ↦ D₀ * partialX i ρ w := by
      ext w
      have hdiff : DifferentiableAt ℝ ρ w := (hρ.differentiable (by norm_num)).differentiableAt
      have hd := (hdiff.hasFDerivAt.const_mul D₀).fderiv
      rw [partialX_def, hd, smul_apply, smul_eq_mul, partialX_def]
    have hlin2 : DifferentiableAt ℝ (partialX i ρ) z := by
      have hfd : ContDiff ℝ 1 (fderiv ℝ ρ) := (contDiff_succ_iff_fderiv (n := 1)).1 hρ |>.2.2
      let ev : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1, (0 : EuclideanSpace ℝ (Fin n)))
      exact ((ev.contDiff.comp hfd).differentiable one_ne_zero).differentiableAt
    have hd2 := (hlin2.hasFDerivAt.const_mul D₀).fderiv
    rw [hlin1, partialX_def, hd2, smul_apply, smul_eq_mul, ← partialX_def, ← secondPartialX_def]

/-- The stationary Fokker–Planck residual vanishes for the identically zero density. -/
@[simp, grind =] theorem stationaryFokkerPlanckResidual_zero_density
    (F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (G_drift : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (D : ℝ) (z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    stationaryFokkerPlanckResidual 0 F G_drift D z = 0 := by
  simp only [stationaryFokkerPlanckResidual_def, Pi.zero_apply, zero_mul, partialX_const,
    partialY_const, Finset.sum_const_zero, add_zero, sub_eq_zero]
  change 0 = D * ∑ i : Fin m, secondPartialX i (fun _ ↦ (0 : ℝ)) z
  simp [secondPartialX_const]

private theorem hasFDerivAt_wkbDensity {C D : ℝ}
    {R : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hR : DifferentiableAt ℝ R z) :
    HasFDerivAt (wkbDensity C D R)
      ((-(wkbDensity C D R z) / (2 * D)) • fderiv ℝ R z) z := by
  have harg : HasFDerivAt (fun w ↦ -(R w) / (2 * D)) ((-(1 / (2 * D))) • fderiv ℝ R z) z := by
    have h := (hR.hasFDerivAt.neg).const_mul (1 / (2 * D))
    refine (h.congr_fderiv (ext fun v ↦ ?_)).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ ?_)
    · simp [smul_apply, smul_eq_mul, div_eq_mul_inv]
    · simp [div_eq_mul_inv, mul_comm]
  refine (harg.exp.const_mul C).congr_fderiv (ext fun v ↦ ?_)
  simp only [wkbDensity_def, smul_apply, smul_eq_mul]; ring

private theorem partialX_wkbDensity {C D : ℝ}
    {R : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hR : DifferentiableAt ℝ R z) (i : Fin m) :
    partialX i (wkbDensity C D R) z = -(wkbDensity C D R z) / (2 * D) * partialX i R z := by
  rw [partialX_def, (hasFDerivAt_wkbDensity hR).fderiv, smul_apply, smul_eq_mul, partialX_def]

private theorem partialY_wkbDensity {C D : ℝ}
    {R : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hR : DifferentiableAt ℝ R z) (j : Fin n) :
    partialY j (wkbDensity C D R) z = -(wkbDensity C D R z) / (2 * D) * partialY j R z := by
  rw [partialY_def, (hasFDerivAt_wkbDensity hR).fderiv, smul_apply, smul_eq_mul, partialY_def]

private theorem partialX_mul {f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (i : Fin m) :
    partialX i (fun w ↦ f w * g w) z = partialX i f z * g z + f z * partialX i g z := by
  have h := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  change (fderiv ℝ (f * g) z) (EuclideanSpace.single i 1, 0) =
    partialX i f z * g z + f z * partialX i g z
  rw [h]; simp only [add_apply, smul_apply, smul_eq_mul, partialX_def]; ring

private theorem partialY_mul {f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (j : Fin n) :
    partialY j (fun w ↦ f w * g w) z = partialY j f z * g z + f z * partialY j g z := by
  have h := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  change (fderiv ℝ (f * g) z) (0, EuclideanSpace.single j 1) =
    partialY j f z * g z + f z * partialY j g z
  rw [h]; simp only [add_apply, smul_apply, smul_eq_mul, partialY_def]; ring

private theorem secondPartialX_wkbDensity {C D : ℝ}
    {R : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hR : ContDiff ℝ 2 R) (i : Fin m)
    (z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    secondPartialX i (wkbDensity C D R) z =
      -(wkbDensity C D R z) / (2 * D) * secondPartialX i R z +
        wkbDensity C D R z / (4 * D ^ 2) * (partialX i R z) ^ 2 := by
  have hR_diff : ∀ w, DifferentiableAt ℝ R w := fun w ↦
    (hR.differentiable (by norm_num)).differentiableAt
  have hR_pX_diff : DifferentiableAt ℝ (partialX i R) z := by
    have hfd : ContDiff ℝ 1 (fderiv ℝ R) :=
      (contDiff_succ_iff_fderiv (n := 1)).1 hR |>.2.2
    let ev : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1, (0 : EuclideanSpace ℝ (Fin n)))
    exact ((ev.contDiff.comp hfd).differentiable one_ne_zero).differentiableAt
  have hρ_diff : DifferentiableAt ℝ (wkbDensity C D R) z :=
    (hasFDerivAt_wkbDensity (hR_diff z)).differentiableAt
  have hfun : partialX i (wkbDensity C D R) =
      fun w ↦ (-(wkbDensity C D R w) / (2 * D)) * partialX i R w := by
    ext w; exact partialX_wkbDensity (hR_diff w) i
  rw [secondPartialX_def, hfun]
  have hcoef_diff : DifferentiableAt ℝ (fun w ↦ -(wkbDensity C D R w) / (2 * D)) z := by
    simpa [div_eq_mul_inv] using (hρ_diff.neg).mul_const (2 * D)⁻¹
  rw [partialX_mul hcoef_diff hR_pX_diff i]
  have hcoef_pX : partialX i (fun w ↦ -(wkbDensity C D R w) / (2 * D)) z =
      -(partialX i (wkbDensity C D R) z) / (2 * D) := by
    have hd : HasFDerivAt (fun w ↦ -(wkbDensity C D R w) / (2 * D))
        ((2 * D)⁻¹ • (-(fderiv ℝ (wkbDensity C D R) z))) z := by
      refine ((hρ_diff.hasFDerivAt.neg).const_mul (2 * D)⁻¹).congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ ?_)
      simp [div_eq_mul_inv, mul_comm]
    rw [partialX_def, hd.fderiv]; simp only [smul_apply, neg_apply, smul_eq_mul, partialX_def]; ring
  rw [hcoef_pX, partialX_wkbDensity (hR_diff z) i, ← secondPartialX_def]; ring

/-- **Exact WKB differential identity.** For `C ≠ 0`, `D ≠ 0`, `R ∈ C²`, and `F, G_drift ∈ C¹`,
substituting `ρ = wkbDensity C D R` into `stationaryFokkerPlanckResidual` and rescaling by
`2 * D / ρ(z)` yields the exact pre-limit WKB PDE with `O(1)` Eikonal terms and `O(D)`
transport/diffusion corrections. -/
theorem wkb_fokkerPlanck_identity {C D : ℝ} (hC : C ≠ 0) (hD : D ≠ 0)
    {R : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {G_drift : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hR : ContDiff ℝ 2 R) (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G_drift)
    (z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    (2 * D / wkbDensity C D R z) *
        stationaryFokkerPlanckResidual (wkbDensity C D R) F G_drift D z =
      (∑ i : Fin m, (-partialX i R z * F z i + 2 * D * partialX i (fun w ↦ F w i) z)) +
        (∑ j : Fin n,
          (-partialY j R z * G_drift z j + 2 * D * partialY j (fun w ↦ G_drift w j) z)) -
        ∑ i : Fin m, (-D * secondPartialX i R z + (1 / 2 : ℝ) * (partialX i R z) ^ 2) := by
  have hρ_ne : wkbDensity C D R z ≠ 0 := wkbDensity_ne_zero hC D R z
  have hR_diff : DifferentiableAt ℝ R z := (hR.differentiable (by norm_num)).differentiableAt
  have hρ_diff : DifferentiableAt ℝ (wkbDensity C D R) z :=
    (hasFDerivAt_wkbDensity hR_diff).differentiableAt
  have hF_diff : DifferentiableAt ℝ F z := (hF.differentiable one_ne_zero).differentiableAt
  have hG_diff : DifferentiableAt ℝ G_drift z := (hG.differentiable one_ne_zero).differentiableAt
  rw [stationaryFokkerPlanckResidual_def, mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum,
    ← mul_assoc, Finset.mul_sum]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hFi_diff : DifferentiableAt ℝ (fun w ↦ F w i) z :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin m) i).hasFDerivAt.comp z
          hF_diff.hasFDerivAt).differentiableAt
      rw [partialX_mul hρ_diff hFi_diff i, partialX_wkbDensity hR_diff i]
      field_simp [hρ_ne, hD]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hGj_diff : DifferentiableAt ℝ (fun w ↦ G_drift w j) z :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) j).hasFDerivAt.comp z
          hG_diff.hasFDerivAt).differentiableAt
      rw [partialY_mul hρ_diff hGj_diff j, partialY_wkbDensity hR_diff j]
      field_simp [hρ_ne, hD]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [secondPartialX_wkbDensity hR i z]
    field_simp [hρ_ne, hD]
    ring

/-- **Small-noise (`D → 0`) Eikonal limit of the WKB Fokker–Planck equation.** As `D → 0` through
nonzero values, the rescaled stationary Fokker–Planck residual converges to the Eikonal residual
`-(∑ i, ∂_{x_i} R * F_i + ∑ j, ∂_{y_j} R * G_j) - (1 / 2) * ∑ i, (∂_{x_i} R) ^ 2`. -/
theorem tendsto_wkb_fokkerPlanck_eikonal {C : ℝ} (hC : C ≠ 0)
    {R : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {G_drift : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hR : ContDiff ℝ 2 R) (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G_drift)
    (z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    Tendsto
      (fun D : ℝ ↦ (2 * D / wkbDensity C D R z) *
        stationaryFokkerPlanckResidual (wkbDensity C D R) F G_drift D z)
      (𝓝[≠] 0)
      (𝓝 ((-(∑ i : Fin m, partialX i R z * F z i +
          ∑ j : Fin n, partialY j R z * G_drift z j)) -
        (1 / 2 : ℝ) * ∑ i : Fin m, (partialX i R z) ^ 2)) := by
  let g : ℝ → ℝ := fun D ↦
    (∑ i : Fin m, (-partialX i R z * F z i + 2 * D * partialX i (fun w ↦ F w i) z)) +
      (∑ j : Fin n,
        (-partialY j R z * G_drift z j + 2 * D * partialY j (fun w ↦ G_drift w j) z)) -
      ∑ i : Fin m, (-D * secondPartialX i R z + (1 / 2 : ℝ) * (partialX i R z) ^ 2)
  have hcont : Continuous g := by
    refine ((continuous_finsetSum _ fun i _ ↦ ?_).add
      (continuous_finsetSum _ fun j _ ↦ ?_)).sub (continuous_finsetSum _ fun i _ ↦ ?_)
    · exact continuous_const.add ((continuous_const.mul continuous_id).mul continuous_const)
    · exact continuous_const.add ((continuous_const.mul continuous_id).mul continuous_const)
    · exact (continuous_id.neg.mul continuous_const).add continuous_const
  have hg0 : g 0 = (-(∑ i : Fin m, partialX i R z * F z i +
      ∑ j : Fin n, partialY j R z * G_drift z j)) -
      (1 / 2 : ℝ) * ∑ i : Fin m, (partialX i R z) ^ 2 := by
    simp only [g, mul_zero, zero_mul, add_zero, neg_zero, zero_add, neg_mul,
      Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
  have htend : Tendsto g (𝓝[≠] 0) (𝓝 (g 0)) :=
    hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [hg0] at htend
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with D hD
  exact (wkb_fokkerPlanck_identity hC hD hR hF hG z).symm

/-- **Eikonal equation (Eq. `(10)`) from vanishing small-noise WKB residual.**
If the rescaled WKB Fokker–Planck residual tends to `0` as `D → 0` (`D ≠ 0`), then `R` satisfies
the first-order nonlinear Eikonal equation
`∑ i, -(∂_{x_i} R) * F_i + ∑ j, -(∂_{y_j} R) * G_j = (1 / 2) * ∑ i, (∂_{x_i} R) ^ 2`. -/
theorem eikonal_of_tendsto_wkb_fokkerPlanck {C : ℝ} (hC : C ≠ 0)
    {R : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {G_drift : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hR : ContDiff ℝ 2 R) (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G_drift)
    (z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))
    (hlim : Tendsto
      (fun D : ℝ ↦ (2 * D / wkbDensity C D R z) *
        stationaryFokkerPlanckResidual (wkbDensity C D R) F G_drift D z)
      (𝓝[≠] 0) (𝓝 0)) :
    (∑ i : Fin m, -partialX i R z * F z i) +
        (∑ j : Fin n, -partialY j R z * G_drift z j) =
      (1 / 2 : ℝ) * ∑ i : Fin m, (partialX i R z) ^ 2 := by
  have heq := tendsto_nhds_unique (tendsto_wkb_fokkerPlanck_eikonal hC hR hF hG z) hlim
  simp only [neg_mul, Finset.sum_neg_distrib]; linarith

/-- If `wkbDensity C D R` solves the stationary Fokker–Planck equation for all sufficiently small
nonzero `D`, then `R` satisfies the Eikonal equation `(10)`. -/
theorem eikonal_of_stationaryFokkerPlanck {C : ℝ} (hC : C ≠ 0)
    {R : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {G_drift : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hR : ContDiff ℝ 2 R) (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G_drift)
    (z : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))
    (hfp : ∀ᶠ D : ℝ in 𝓝[≠] 0,
      stationaryFokkerPlanckResidual (wkbDensity C D R) F G_drift D z = 0) :
    (∑ i : Fin m, -partialX i R z * F z i) +
        (∑ j : Fin n, -partialY j R z * G_drift z j) =
      (1 / 2 : ℝ) * ∑ i : Fin m, (partialX i R z) ^ 2 := by
  refine eikonal_of_tendsto_wkb_fokkerPlanck hC hR hF hG z ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hfp] with D hD
  simp [hD]

end FokkerPlanckWKB

end Papers.arxiv_1307_7581
