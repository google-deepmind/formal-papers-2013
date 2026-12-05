module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelito Camacho Calderón, Adriana Ortiz
   Rodríguez, "On the realization problem of plane real algebraic curves as Hessian curves",
   arXiv:1306.3483, https://arxiv.org/abs/1306.3483. Public domain dedication under CC Public
   Domain (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Basic
public import PaperLib.Geometry.WaveFront.PlanarCalculus
public import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Surface Graphs, Planar Hessian, and Asymptotic Contact Classification

Differential-geometric preliminaries on graphs of smooth functions $z = f(x, y)$, the planar
Hessian function $\mathrm{Hess}\,f = f_{xx} f_{yy} - f_{xy}^2$, the second fundamental
form and its discriminant, tangent-line contact orders, asymptotic directions, the classification of
surface points into elliptic, hyperbolic, parabolic, and inflexion points, and extrinsic bridges to
`ParametricSurface`, formalized under standard Lean axioms.

## Main declarations

1. **Graphs, planar Hessian, and second fundamental form**:
   `graphPoint`, `surfaceGraph`, `planeProj`, `hessianFunc`, `hessianFunc_eq_planarHessian_det`,
   `hessianCurve`, `parabolicSurfaceCurve`, `IsNonSingularHessianCurve`, `IsHessianCurve`,
   `secondFundForm`, `secondFundDiscriminant`, `secondFundDiscriminant_eq_neg_hessianFunc`.
2. **Tangent-line contact, asymptotic directions, and point classification**:
   `tangentDeviation`, `iteratedDeriv_tangentDeviation_of_two_le`,
   `iteratedDeriv_two_tangentDeviation`, `HasAtLeastLineContactAt`, `HasExactLineContactAt`,
   `IsAsymptoticLineAt`, `asymptoticLines`, `IsEllipticPointAt`, `IsHyperbolicPointAt`,
   `IsParabolicPointAt`, `IsHyperbolicInflexionPointAt`, `inflexionCurve`,
   `asymptoticLines_eq_singleton_of_disc_zero_of_ne_zero`,
   `isEllipticPointAt_iff_hessianFunc_pos`, `isHyperbolicPointAt_iff_hessianFunc_neg`,
   `isParabolicPointAt_iff_mem_hessianCurve`, `mem_inflexionCurve_iff_exists_vec`.
3. **Extrinsic bridges to `ParametricSurface`**:
   `paramTangent_graphPoint_zero`, `paramTangent_graphPoint_one`, `normalCross_graphPoint`,
   `normalCross_graphPoint_ne_zero`, `norm_normalCross_graphPoint`, `unitNormal_graphPoint`,
   `firstFundForm_graphPoint`, `firstFundForm_graphPoint_det`, `secondFundFormMat_graphPoint`,
   `secondFundForm_eq_norm_normalCross_mul_quad`, `hessianFunc_eq_gaussCurvature_mul`,
   `isEllipticPointAt_iff_gaussCurvature_pos`, `isHyperbolicPointAt_iff_gaussCurvature_neg`,
   `isParabolicPointAt_iff_gaussCurvature_zero`.

## Source correspondence

- Introduction & Preliminaries (`ACC-AOR.tex`): graph surfaces,
  Hessian curves, contact order of tangent lines, asymptotic directions, elliptic / hyperbolic /
  parabolic points, inflexion points, second fundamental form, and its discriminant.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1306_3483

open Filter Function Set WithLp
open scoped ContDiff Matrix Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Surface graphs, planar Hessian, and second fundamental form -/

/-- Point `(p 0, p 1, f p)` on the graph of `f : ℝ² → ℝ` in `ℝ³`. -/
def graphPoint (f : ℝ² → ℝ) (p : ℝ²) : ℝ³ :=
  toLp 2 ![p 0, p 1, f p]

/-- Definitional unfolding of `graphPoint`. -/
theorem graphPoint_def (f : ℝ² → ℝ) (p : ℝ²) :
    graphPoint f p = toLp 2 ![p 0, p 1, f p] := by rfl

@[simp, grind =] theorem graphPoint_apply_zero (f : ℝ² → ℝ) (p : ℝ²) :
    graphPoint f p 0 = p 0 := by rfl

@[simp, grind =] theorem graphPoint_apply_one (f : ℝ² → ℝ) (p : ℝ²) :
    graphPoint f p 1 = p 1 := by rfl

@[simp, grind =] theorem graphPoint_apply_two (f : ℝ² → ℝ) (p : ℝ²) :
    graphPoint f p 2 = f p := by rfl

/-- The graph surface `{(x, y, f(x, y)) : (x, y) ∈ ℝ²} ⊆ ℝ³` of `f : ℝ² → ℝ`. -/
def surfaceGraph (f : ℝ² → ℝ) : Set ℝ³ :=
  range (graphPoint f)

/-- Definitional unfolding of `surfaceGraph`. -/
theorem surfaceGraph_def (f : ℝ² → ℝ) :
    surfaceGraph f = range (graphPoint f) := by rfl

@[simp, grind =] theorem mem_surfaceGraph_iff (f : ℝ² → ℝ) (P : ℝ³) :
    P ∈ surfaceGraph f ↔ ∃ p : ℝ², graphPoint f p = P := by rfl

/-- Orthogonal coordinate projection `π : ℝ³ → ℝ²` given by `(x, y, z) ↦ (x, y)`. -/
def planeProj (P : ℝ³) : ℝ² :=
  toLp 2 ![P 0, P 1]

/-- Definitional unfolding of `planeProj`. -/
theorem planeProj_def (P : ℝ³) :
    planeProj P = toLp 2 ![P 0, P 1] := by rfl

@[simp, grind =] theorem planeProj_apply_zero (P : ℝ³) :
    planeProj P 0 = P 0 := by rfl

@[simp, grind =] theorem planeProj_apply_one (P : ℝ³) :
    planeProj P 1 = P 1 := by rfl

@[simp, grind =] theorem planeProj_graphPoint (f : ℝ² → ℝ) (p : ℝ²) :
    planeProj (graphPoint f p) = p := by
  ext i; fin_cases i <;> rfl

/-- Planar Hessian function $\mathrm{Hess}\,f(p) = f_{xx}(p) f_{yy}(p) - f_{xy}(p)^2$. -/
def hessianFunc (f : ℝ² → ℝ) (p : ℝ²) : ℝ :=
  WaveFront.partialU (WaveFront.partialU f) p * WaveFront.partialV (WaveFront.partialV f) p -
    WaveFront.partialU (WaveFront.partialV f) p ^ 2

/-- Definitional unfolding of `hessianFunc`. -/
theorem hessianFunc_def (f : ℝ² → ℝ) (p : ℝ²) :
    hessianFunc f p =
      WaveFront.partialU (WaveFront.partialU f) p * WaveFront.partialV (WaveFront.partialV f) p -
        WaveFront.partialU (WaveFront.partialV f) p ^ 2 := by rfl

/-- At a $C^2$ point, `hessianFunc f p` agrees with the determinant of `WaveFront.planarHessian`. -/
theorem hessianFunc_eq_planarHessian_det {f : ℝ² → ℝ} {p : ℝ²} (hf : ContDiffAt ℝ 2 f p) :
    hessianFunc f p = (WaveFront.planarHessian f p).det := by
  rw [WaveFront.planarHessian_det_eq, ← WaveFront.partialU_partialV_eq_partialV_partialU hf,
    hessianFunc_def, sq]

/-- The **Hessian curve** $\{p \in \mathbb{R}^2 \mid \mathrm{Hess}\,f(p) = 0\}$ of `f`. -/
def hessianCurve (f : ℝ² → ℝ) : Set ℝ² :=
  {p | hessianFunc f p = 0}

/-- Definitional unfolding of `hessianCurve`. -/
theorem hessianCurve_def (f : ℝ² → ℝ) :
    hessianCurve f = {p | hessianFunc f p = 0} := by rfl

@[simp, grind =] theorem mem_hessianCurve_iff (f : ℝ² → ℝ) (p : ℝ²) :
    p ∈ hessianCurve f ↔ hessianFunc f p = 0 := by rfl

/-- The **parabolic curve** on the graph surface of `f`, defined as the image of `hessianCurve f`
under `graphPoint f`. -/
def parabolicSurfaceCurve (f : ℝ² → ℝ) : Set ℝ³ :=
  graphPoint f '' hessianCurve f

/-- Definitional unfolding of `parabolicSurfaceCurve`. -/
theorem parabolicSurfaceCurve_def (f : ℝ² → ℝ) :
    parabolicSurfaceCurve f = graphPoint f '' hessianCurve f := by rfl

@[simp, grind =] theorem mem_parabolicSurfaceCurve_iff (f : ℝ² → ℝ) (P : ℝ³) :
    P ∈ parabolicSurfaceCurve f ↔ ∃ p ∈ hessianCurve f, graphPoint f p = P := by rfl

/-- Non-singularity of the Hessian curve of `f`: every zero of `hessianFunc f` is a regular point
with nonvanishing Fréchet derivative. -/
def IsNonSingularHessianCurve (f : ℝ² → ℝ) : Prop :=
  ∀ p ∈ hessianCurve f, fderiv ℝ (hessianFunc f) p ≠ 0

/-- Definitional unfolding of `IsNonSingularHessianCurve`. -/
theorem isNonSingularHessianCurve_def (f : ℝ² → ℝ) :
    IsNonSingularHessianCurve f ↔ ∀ p ∈ hessianCurve f, fderiv ℝ (hessianFunc f) p ≠ 0 := by rfl

@[simp, grind =] theorem isNonSingularHessianCurve_iff (f : ℝ² → ℝ) :
    IsNonSingularHessianCurve f ↔ ∀ p ∈ hessianCurve f, fderiv ℝ (hessianFunc f) p ≠ 0 := by rfl

/-- Realizability of a planar set `C ⊆ ℝ²` as the **Hessian curve** of a $C^\infty$ function on
the whole plane `ℝ²`. -/
def IsHessianCurve (C : Set ℝ²) : Prop :=
  ∃ f : ℝ² → ℝ, ContDiff ℝ ∞ f ∧ hessianCurve f = C

/-- Definitional unfolding of `IsHessianCurve`. -/
theorem isHessianCurve_def (C : Set ℝ²) :
    IsHessianCurve C ↔ ∃ f : ℝ² → ℝ, ContDiff ℝ ∞ f ∧ hessianCurve f = C := by rfl

@[simp, grind =] theorem isHessianCurve_iff (C : Set ℝ²) :
    IsHessianCurve C ↔ ∃ f : ℝ² → ℝ, ContDiff ℝ ∞ f ∧ hessianCurve f = C := by rfl

/-- Quadratic form $f_{xx}(p)\,v_0^2 + 2 f_{xy}(p)\,v_0 v_1 + f_{yy}(p)\,v_1^2$ representing the
**second fundamental form** of the graph of `f` at `p` along direction `v`. -/
def secondFundForm (f : ℝ² → ℝ) (p v : ℝ²) : ℝ :=
  WaveFront.partialU (WaveFront.partialU f) p * v 0 ^ 2 +
    2 * WaveFront.partialU (WaveFront.partialV f) p * v 0 * v 1 +
    WaveFront.partialV (WaveFront.partialV f) p * v 1 ^ 2

/-- Definitional unfolding of `secondFundForm`. -/
theorem secondFundForm_def (f : ℝ² → ℝ) (p v : ℝ²) :
    secondFundForm f p v =
      WaveFront.partialU (WaveFront.partialU f) p * v 0 ^ 2 +
        2 * WaveFront.partialU (WaveFront.partialV f) p * v 0 * v 1 +
        WaveFront.partialV (WaveFront.partialV f) p * v 1 ^ 2 := by rfl

@[simp] theorem secondFundForm_zero (f : ℝ² → ℝ) (p : ℝ²) :
    secondFundForm f p 0 = 0 := by
  simp [secondFundForm_def]

theorem secondFundForm_smul (f : ℝ² → ℝ) (p v : ℝ²) (c : ℝ) :
    secondFundForm f p (c • v) = c ^ 2 * secondFundForm f p v := by
  simp only [secondFundForm_def, PiLp.smul_apply, smul_eq_mul]; ring

/-- Discriminant $\Delta_{\mathrm{II}_f}(p) = f_{xy}(p)^2 - f_{xx}(p) f_{yy}(p)$ of the second
fundamental form of `f` at `p`. -/
def secondFundDiscriminant (f : ℝ² → ℝ) (p : ℝ²) : ℝ :=
  WaveFront.partialU (WaveFront.partialV f) p ^ 2 -
    WaveFront.partialU (WaveFront.partialU f) p * WaveFront.partialV (WaveFront.partialV f) p

/-- Definitional unfolding of `secondFundDiscriminant`. -/
theorem secondFundDiscriminant_def (f : ℝ² → ℝ) (p : ℝ²) :
    secondFundDiscriminant f p =
      WaveFront.partialU (WaveFront.partialV f) p ^ 2 -
        WaveFront.partialU (WaveFront.partialU f) p *
          WaveFront.partialV (WaveFront.partialV f) p := by rfl

@[simp, grind =] theorem secondFundDiscriminant_eq_neg_hessianFunc (f : ℝ² → ℝ) (p : ℝ²) :
    secondFundDiscriminant f p = -hessianFunc f p := by
  simp only [secondFundDiscriminant_def, hessianFunc_def]; ring

/-! ### 2. Contact order of tangent lines, asymptotic lines, and point classification -/

/-- Deviation `f (p + t • v) - f p - t * Df(p)(v)` of the graph of `f` from its tangent line at `p`
along planar direction `v`. -/
def tangentDeviation (f : ℝ² → ℝ) (p v : ℝ²) (t : ℝ) : ℝ :=
  f (p + t • v) - f p - t * fderiv ℝ f p v

/-- Definitional unfolding of `tangentDeviation`. -/
theorem tangentDeviation_def (f : ℝ² → ℝ) (p v : ℝ²) (t : ℝ) :
    tangentDeviation f p v t = f (p + t • v) - f p - t * fderiv ℝ f p v := by rfl

@[simp, grind =] theorem tangentDeviation_zero (f : ℝ² → ℝ) (p v : ℝ²) :
    tangentDeviation f p v 0 = 0 := by
  simp [tangentDeviation_def]

private lemma hasDerivAt_ray (p v : ℝ²) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ p + s • v) v t := by
  simpa using ((hasDerivAt_id t).smul_const v).const_add p

private lemma contDiff_ray {n : WithTop ℕ∞} (p v : ℝ²) :
    ContDiff ℝ n (fun s : ℝ ↦ p + s • v) :=
  contDiff_const.add (contDiff_id.smul contDiff_const)

private lemma deriv_ray_comp {f : ℝ² → ℝ} {p v : ℝ²} {t : ℝ}
    (hf : DifferentiableAt ℝ f (p + t • v)) :
    deriv (fun s : ℝ ↦ f (p + s • v)) t = fderiv ℝ f (p + t • v) v :=
  (hf.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_ray p v t)).deriv

@[simp] theorem deriv_tangentDeviation_zero {f : ℝ² → ℝ} {p : ℝ²}
    (hf : DifferentiableAt ℝ f p) (v : ℝ²) :
    deriv (tangentDeviation f p v) 0 = 0 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ f (p + s • v)) (fderiv ℝ f p v) 0 :=
    (by simpa using hf.hasFDerivAt : HasFDerivAt f (fderiv ℝ f p) (p + (0 : ℝ) • v)).comp_hasDerivAt
      0 (hasDerivAt_ray p v 0)
  have h2 : HasDerivAt (fun s : ℝ ↦ s * fderiv ℝ f p v) (fderiv ℝ f p v) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (fderiv ℝ f p v)
  have hd : HasDerivAt (tangentDeviation f p v) (fderiv ℝ f p v - fderiv ℝ f p v) 0 :=
    ((h1.sub_const (f p)).sub h2)
  simpa using hd.deriv

/-- For `k ≥ 2` and `f` of class $C^k$ at `p`, the `k`-th derivative of `tangentDeviation f p v`
at `0` agrees with the `k`-th directional derivative along `t ↦ f (p + t • v)`. -/
theorem iteratedDeriv_tangentDeviation_of_two_le {f : ℝ² → ℝ} {p : ℝ²} {k : ℕ}
    (hk : 2 ≤ k) (hf : ContDiffAt ℝ k f p) (v : ℝ²) :
    iteratedDeriv k (tangentDeviation f p v) 0 =
      iteratedDeriv k (fun t : ℝ ↦ f (p + t • v)) 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have h0 : ContDiffAt ℝ (↑(m + 2)) (fun s : ℝ ↦ f (p + s • v)) 0 :=
    (by simpa using hf : ContDiffAt ℝ (↑(m + 2)) f (p + (0 : ℝ) • v)).comp 0
      (contDiff_ray p v).contDiffAt
  have hle : (1 : WithTop ℕ∞) ≤ ((m + 2 : ℕ) : WithTop ℕ∞) :=
    Nat.cast_le.mpr (by omega)
  have h0_1 : ContDiffAt ℝ 1 (fun s : ℝ ↦ f (p + s • v)) 0 := h0.of_le hle
  have hev_diff : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun u : ℝ ↦ f (p + u • v)) s :=
    (h0_1.eventually (by simp)).mono fun _ hs ↦ hs.differentiableAt one_ne_zero
  have hd1 : deriv (tangentDeviation f p v) =ᶠ[𝓝 0]
      fun s : ℝ ↦ deriv (fun u : ℝ ↦ f (p + u • v)) s - fderiv ℝ f p v := by
    filter_upwards [hev_diff] with s hs
    have hlin : HasDerivAt (fun u : ℝ ↦ u * fderiv ℝ f p v) (fderiv ℝ f p v) s := by
      simpa using (hasDerivAt_id s).mul_const (fderiv ℝ f p v)
    exact ((hs.hasDerivAt.sub_const (f p)).sub hlin).deriv
  have hd2 : deriv (deriv (tangentDeviation f p v)) =ᶠ[𝓝 0]
      deriv (deriv (fun u : ℝ ↦ f (p + u • v))) := by
    filter_upwards [hd1.eventually_nhds] with s hs
    rw [Filter.EventuallyEq.deriv_eq hs, deriv_sub_const]
  have hiter : ∀ j : ℕ, iteratedDeriv j (deriv (deriv (tangentDeviation f p v))) =ᶠ[𝓝 0]
      iteratedDeriv j (deriv (deriv (fun u : ℝ ↦ f (p + u • v)))) := by
    intro j
    induction j with
    | zero => simpa using hd2
    | succ j ih =>
      filter_upwards [ih.eventually_nhds] with s hs
      rw [iteratedDeriv_succ, iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hs]
  have hshift : ∀ (g : ℝ → ℝ) (j : ℕ),
      iteratedDeriv (j + 2) g = iteratedDeriv j (deriv (deriv g)) := by
    intro g j
    induction j with
    | zero => ext x; simp [iteratedDeriv_succ]
    | succ j ih => ext x; rw [Nat.succ_add, iteratedDeriv_succ, ih, iteratedDeriv_succ]
  rw [hshift, hshift]
  exact (hiter m).eq_of_nhds

/-- At a $C^2$ point `p`, the second derivative of `tangentDeviation f p v` at `0` equals the
second fundamental form `secondFundForm f p v`. -/
theorem iteratedDeriv_two_tangentDeviation {f : ℝ² → ℝ} {p : ℝ²}
    (hf : ContDiffAt ℝ 2 f p) (v : ℝ²) :
    iteratedDeriv 2 (tangentDeviation f p v) 0 = secondFundForm f p v := by
  rw [iteratedDeriv_tangentDeviation_of_two_le le_rfl hf v,
    iteratedDeriv_succ, iteratedDeriv_one]
  have hev : (fun s : ℝ ↦ deriv (fun u : ℝ ↦ f (p + u • v)) s) =ᶠ[𝓝 0]
      fun s : ℝ ↦ v 0 * WaveFront.partialU f (p + s • v) +
        v 1 * WaveFront.partialV f (p + s • v) := by
    have hdiff : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f q :=
      (hf.eventually (by simp)).mono fun _ hq ↦ hq.differentiableAt (by norm_num)
    have hray : ContinuousAt (fun s : ℝ ↦ p + s • v) 0 := (hasDerivAt_ray p v 0).continuousAt
    filter_upwards [hray.eventually (by simpa using hdiff)] with s hs
    rw [deriv_ray_comp hs, WaveFront.fderiv_eq_partialU_add_partialV]
    simp [smul_eq_mul]
  rw [hev.deriv_eq]
  have hu0 : HasFDerivAt (WaveFront.partialU f) (fderiv ℝ (WaveFront.partialU f) p)
      (p + (0 : ℝ) • v) := by
    simpa using ((hf.partialU (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hv0 : HasFDerivAt (WaveFront.partialV f) (fderiv ℝ (WaveFront.partialV f) p)
      (p + (0 : ℝ) • v) := by
    simpa using ((hf.partialV (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hu : HasDerivAt (fun s : ℝ ↦ WaveFront.partialU f (p + s • v))
      (fderiv ℝ (WaveFront.partialU f) p v) 0 := by
    simpa only [Function.comp_def] using hu0.comp_hasDerivAt 0 (hasDerivAt_ray p v 0)
  have hv : HasDerivAt (fun s : ℝ ↦ WaveFront.partialV f (p + s • v))
      (fderiv ℝ (WaveFront.partialV f) p v) 0 := by
    simpa only [Function.comp_def] using hv0.comp_hasDerivAt 0 (hasDerivAt_ray p v 0)
  rw [((hu.const_mul (v 0)).fun_add (hv.const_mul (v 1))).deriv,
    WaveFront.fderiv_eq_partialU_add_partialV, WaveFront.fderiv_eq_partialU_add_partialV,
    ← WaveFront.partialU_partialV_eq_partialV_partialU hf, secondFundForm_def]
  simp only [smul_eq_mul]; ring

private lemma iteratedDeriv_comp_mul_left (k : ℕ) (g : ℝ → ℝ) (c t : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ g (c * s)) t = c ^ k * iteratedDeriv k g (c * t) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    have hfun : iteratedDeriv k (fun s : ℝ ↦ g (c * s)) =
        fun s : ℝ ↦ c ^ k * iteratedDeriv k g (c * s) := funext ih
    rw [iteratedDeriv_succ, hfun, deriv_const_mul_field,
      deriv_comp_mul_left (f := iteratedDeriv k g), smul_eq_mul, iteratedDeriv_succ]
    ring

/-- Rescaling `v` by `c` scales the `k`-th derivative of `tangentDeviation f p v` at `0` by
`c ^ k`. -/
theorem iteratedDeriv_tangentDeviation_smul (k : ℕ) (f : ℝ² → ℝ) (p v : ℝ²) (c : ℝ) :
    iteratedDeriv k (tangentDeviation f p (c • v)) 0 =
      c ^ k * iteratedDeriv k (tangentDeviation f p v) 0 := by
  have hcomp : tangentDeviation f p (c • v) = fun s : ℝ ↦ tangentDeviation f p v (c * s) := by
    ext s
    simp only [tangentDeviation_def, smul_smul, map_smul, smul_eq_mul]
    rw [mul_comm s c]
    ring
  rw [hcomp, iteratedDeriv_comp_mul_left, mul_zero]

/-- A projective tangent direction `d ∈ ℙ ℝ ℝ²` has **order of contact at least `k`** with the
graph of `f` at `p`. -/
def HasAtLeastLineContactAt (f : ℝ² → ℝ) (p : ℝ²) (d : Projectivization ℝ ℝ²) (k : ℕ) : Prop :=
  ∀ i < k, iteratedDeriv i (tangentDeviation f p d.rep) 0 = 0

/-- Definitional unfolding of `HasAtLeastLineContactAt`. -/
theorem hasAtLeastLineContactAt_def (f : ℝ² → ℝ) (p : ℝ²)
    (d : Projectivization ℝ ℝ²) (k : ℕ) :
    HasAtLeastLineContactAt f p d k ↔
      ∀ i < k, iteratedDeriv i (tangentDeviation f p d.rep) 0 = 0 := by rfl

@[simp, grind =] theorem hasAtLeastLineContactAt_iff (f : ℝ² → ℝ) (p : ℝ²)
    (d : Projectivization ℝ ℝ²) (k : ℕ) :
    HasAtLeastLineContactAt f p d k ↔
      ∀ i < k, iteratedDeriv i (tangentDeviation f p d.rep) 0 = 0 := by rfl

theorem hasAtLeastLineContactAt_mk_iff (f : ℝ² → ℝ) (p : ℝ²) {v : ℝ²} (hv : v ≠ 0) (k : ℕ) :
    HasAtLeastLineContactAt f p (Projectivization.mk ℝ v hv) k ↔
      ∀ i < k, iteratedDeriv i (tangentDeviation f p v) 0 = 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ v hv
  have hrep : (Projectivization.mk ℝ v hv).rep = (a : ℝ) • v := ha.symm
  simp only [hasAtLeastLineContactAt_iff, hrep, iteratedDeriv_tangentDeviation_smul,
    mul_eq_zero, pow_eq_zero_iff', Units.ne_zero, false_and, false_or]

/-- A projective tangent direction `d ∈ ℙ ℝ ℝ²` has **exact order of contact `k`** with the graph
of `f` at `p`. -/
def HasExactLineContactAt (f : ℝ² → ℝ) (p : ℝ²) (d : Projectivization ℝ ℝ²) (k : ℕ) : Prop :=
  HasAtLeastLineContactAt f p d k ∧ iteratedDeriv k (tangentDeviation f p d.rep) 0 ≠ 0

/-- Definitional unfolding of `HasExactLineContactAt`. -/
theorem hasExactLineContactAt_def (f : ℝ² → ℝ) (p : ℝ²)
    (d : Projectivization ℝ ℝ²) (k : ℕ) :
    HasExactLineContactAt f p d k ↔
      HasAtLeastLineContactAt f p d k ∧ iteratedDeriv k (tangentDeviation f p d.rep) 0 ≠ 0 := by
  rfl

@[simp, grind =] theorem hasExactLineContactAt_iff (f : ℝ² → ℝ) (p : ℝ²)
    (d : Projectivization ℝ ℝ²) (k : ℕ) :
    HasExactLineContactAt f p d k ↔
      HasAtLeastLineContactAt f p d k ∧ iteratedDeriv k (tangentDeviation f p d.rep) 0 ≠ 0 := by
  rfl

theorem hasExactLineContactAt_mk_iff (f : ℝ² → ℝ) (p : ℝ²) {v : ℝ²} (hv : v ≠ 0) (k : ℕ) :
    HasExactLineContactAt f p (Projectivization.mk ℝ v hv) k ↔
      (∀ i < k, iteratedDeriv i (tangentDeviation f p v) 0 = 0) ∧
        iteratedDeriv k (tangentDeviation f p v) 0 ≠ 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ v hv
  have hrep : (Projectivization.mk ℝ v hv).rep = (a : ℝ) • v := ha.symm
  rw [hasExactLineContactAt_iff, hasAtLeastLineContactAt_mk_iff, hrep,
    iteratedDeriv_tangentDeviation_smul]
  simp [Units.ne_zero]

/-- At a differentiable point `p`, every tangent direction has contact of order at least `2`. -/
theorem hasAtLeastLineContactAt_two {f : ℝ² → ℝ} {p : ℝ²}
    (hf : DifferentiableAt ℝ f p) (d : Projectivization ℝ ℝ²) :
    HasAtLeastLineContactAt f p d 2 := by
  intro i hi
  interval_cases i
  · simp
  · simpa [iteratedDeriv_one] using deriv_tangentDeviation_zero hf d.rep

/-- An **asymptotic line** direction at `p`: a tangent direction having contact of order at least
`3` with the graph of `f` at `p`. -/
def IsAsymptoticLineAt (f : ℝ² → ℝ) (p : ℝ²) (d : Projectivization ℝ ℝ²) : Prop :=
  HasAtLeastLineContactAt f p d 3

/-- Definitional unfolding of `IsAsymptoticLineAt`. -/
theorem isAsymptoticLineAt_def (f : ℝ² → ℝ) (p : ℝ²) (d : Projectivization ℝ ℝ²) :
    IsAsymptoticLineAt f p d ↔ HasAtLeastLineContactAt f p d 3 := by rfl

@[simp, grind =] theorem isAsymptoticLineAt_iff (f : ℝ² → ℝ) (p : ℝ²)
    (d : Projectivization ℝ ℝ²) :
    IsAsymptoticLineAt f p d ↔ HasAtLeastLineContactAt f p d 3 := by rfl

/-- At a $C^2$ point `p`, a nonzero direction `v` determines an asymptotic line if and only if it
annihilates the second fundamental form `secondFundForm f p v = 0`. -/
theorem isAsymptoticLineAt_mk_iff {f : ℝ² → ℝ} {p : ℝ²} (hf : ContDiffAt ℝ 2 f p)
    {v : ℝ²} (hv : v ≠ 0) :
    IsAsymptoticLineAt f p (Projectivization.mk ℝ v hv) ↔ secondFundForm f p v = 0 := by
  have hd : DifferentiableAt ℝ f p := hf.differentiableAt (by norm_num)
  rw [isAsymptoticLineAt_iff, hasAtLeastLineContactAt_mk_iff,
    ← iteratedDeriv_two_tangentDeviation hf]
  refine ⟨fun h ↦ h 2 (by omega), fun h2 i hi ↦ ?_⟩
  interval_cases i
  · simp
  · simpa [iteratedDeriv_one] using deriv_tangentDeviation_zero hd v
  · exact h2

/-- Set of all asymptotic directions in `ℙ ℝ ℝ²` of the graph of `f` at `p`. -/
def asymptoticLines (f : ℝ² → ℝ) (p : ℝ²) : Set (Projectivization ℝ ℝ²) :=
  {d | IsAsymptoticLineAt f p d}

/-- Definitional unfolding of `asymptoticLines`. -/
theorem asymptoticLines_def (f : ℝ² → ℝ) (p : ℝ²) :
    asymptoticLines f p = {d | IsAsymptoticLineAt f p d} := by rfl

@[simp, grind =] theorem mem_asymptoticLines_iff (f : ℝ² → ℝ) (p : ℝ²)
    (d : Projectivization ℝ ℝ²) :
    d ∈ asymptoticLines f p ↔ IsAsymptoticLineAt f p d := by rfl

/-- Point `p` is **elliptic** for the graph of `f` when every tangent line at `p` has exact order
of contact `2`. -/
def IsEllipticPointAt (f : ℝ² → ℝ) (p : ℝ²) : Prop :=
  ∀ d : Projectivization ℝ ℝ², HasExactLineContactAt f p d 2

/-- Definitional unfolding of `IsEllipticPointAt`. -/
theorem isEllipticPointAt_def (f : ℝ² → ℝ) (p : ℝ²) :
    IsEllipticPointAt f p ↔ ∀ d : Projectivization ℝ ℝ², HasExactLineContactAt f p d 2 := by rfl

@[simp, grind =] theorem isEllipticPointAt_iff (f : ℝ² → ℝ) (p : ℝ²) :
    IsEllipticPointAt f p ↔ ∀ d : Projectivization ℝ ℝ², HasExactLineContactAt f p d 2 := by rfl

/-- Point `p` is **hyperbolic** for the graph of `f` when it has finitely many, and in fact
exactly two, asymptotic lines. -/
def IsHyperbolicPointAt (f : ℝ² → ℝ) (p : ℝ²) : Prop :=
  (asymptoticLines f p).Finite ∧ Nat.card ↥(asymptoticLines f p) = 2

/-- Definitional unfolding of `IsHyperbolicPointAt`. -/
theorem isHyperbolicPointAt_def (f : ℝ² → ℝ) (p : ℝ²) :
    IsHyperbolicPointAt f p ↔
      (asymptoticLines f p).Finite ∧ Nat.card ↥(asymptoticLines f p) = 2 := by rfl

@[simp, grind =] theorem isHyperbolicPointAt_iff (f : ℝ² → ℝ) (p : ℝ²) :
    IsHyperbolicPointAt f p ↔
      (asymptoticLines f p).Finite ∧ Nat.card ↥(asymptoticLines f p) = 2 := by rfl

/-- Point `p` is **parabolic** for the graph of `f` when it is neither elliptic nor hyperbolic. -/
def IsParabolicPointAt (f : ℝ² → ℝ) (p : ℝ²) : Prop :=
  ¬ IsEllipticPointAt f p ∧ ¬ IsHyperbolicPointAt f p

/-- Definitional unfolding of `IsParabolicPointAt`. -/
theorem isParabolicPointAt_def (f : ℝ² → ℝ) (p : ℝ²) :
    IsParabolicPointAt f p ↔ ¬ IsEllipticPointAt f p ∧ ¬ IsHyperbolicPointAt f p := by rfl

@[simp, grind =] theorem isParabolicPointAt_iff (f : ℝ² → ℝ) (p : ℝ²) :
    IsParabolicPointAt f p ↔ ¬ IsEllipticPointAt f p ∧ ¬ IsHyperbolicPointAt f p := by rfl

/-- Point `p` is a **hyperbolic inflexion point** when it is hyperbolic and at least one of its
asymptotic lines has order of contact at least `4`. -/
def IsHyperbolicInflexionPointAt (f : ℝ² → ℝ) (p : ℝ²) : Prop :=
  IsHyperbolicPointAt f p ∧ ∃ d ∈ asymptoticLines f p, HasAtLeastLineContactAt f p d 4

/-- Definitional unfolding of `IsHyperbolicInflexionPointAt`. -/
theorem isHyperbolicInflexionPointAt_def (f : ℝ² → ℝ) (p : ℝ²) :
    IsHyperbolicInflexionPointAt f p ↔
      IsHyperbolicPointAt f p ∧ ∃ d ∈ asymptoticLines f p, HasAtLeastLineContactAt f p d 4 := by
  rfl

@[simp, grind =] theorem isHyperbolicInflexionPointAt_iff (f : ℝ² → ℝ) (p : ℝ²) :
    IsHyperbolicInflexionPointAt f p ↔
      IsHyperbolicPointAt f p ∧ ∃ d ∈ asymptoticLines f p, HasAtLeastLineContactAt f p d 4 := by
  rfl

/-- The **inflexion curve** (flecnodal locus) of `f`: points admitting an asymptotic line of
contact order at least `4`. -/
def inflexionCurve (f : ℝ² → ℝ) : Set ℝ² :=
  {p | ∃ d ∈ asymptoticLines f p, HasAtLeastLineContactAt f p d 4}

/-- Definitional unfolding of `inflexionCurve`. -/
theorem inflexionCurve_def (f : ℝ² → ℝ) (p : ℝ²) :
    p ∈ inflexionCurve f ↔ ∃ d ∈ asymptoticLines f p, HasAtLeastLineContactAt f p d 4 := by rfl

@[simp, grind =] theorem mem_inflexionCurve_iff (f : ℝ² → ℝ) (p : ℝ²) :
    p ∈ inflexionCurve f ↔ ∃ d ∈ asymptoticLines f p, HasAtLeastLineContactAt f p d 4 := by rfl

private lemma toLp_ne_zero_of_fst {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    (toLp 2 ![x, y] : ℝ²) ≠ 0 := fun h ↦
  hx (by simpa using congrArg (fun q : ℝ² ↦ q 0) h)

private lemma toLp_ne_zero_of_snd (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    (toLp 2 ![x, y] : ℝ²) ≠ 0 := fun h ↦
  hy (by simpa using congrArg (fun q : ℝ² ↦ q 1) h)

private lemma proj_mk_slope_ne {t₁ t₂ : ℝ} (hne : t₁ ≠ t₂) :
    Projectivization.mk ℝ (toLp 2 ![1, t₁] : ℝ²) (toLp_ne_zero_of_fst one_ne_zero t₁) ≠
      Projectivization.mk ℝ (toLp 2 ![1, t₂] : ℝ²) (toLp_ne_zero_of_fst one_ne_zero t₂) := by
  intro h
  rw [Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨a, ha⟩ := h
  have ha0 : a = 1 := by simpa using congrArg (fun q : ℝ² ↦ q 0) ha
  have ha1 : a * t₂ = t₁ := by simpa using congrArg (fun q : ℝ² ↦ q 1) ha
  rw [ha0, one_mul] at ha1
  exact hne ha1.symm

private lemma binaryQuad_neg_disc {A B C : ℝ} (hΔ : B ^ 2 - A * C < 0)
    {v : ℝ²} (hv : v ≠ 0) :
    A * v 0 ^ 2 + 2 * B * v 0 * v 1 + C * v 1 ^ 2 ≠ 0 := by
  have hv_sq : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    by_contra! hle
    have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    exact hv (by ext i; fin_cases i <;> simp [h0, h1])
  have hAC : 0 < A * C := by nlinarith [sq_nonneg B]
  have hA0 : A ≠ 0 := fun h ↦ by simp [h] at hAC
  intro hq
  have hid : A * (A * v 0 ^ 2 + 2 * B * v 0 * v 1 + C * v 1 ^ 2) =
      (A * v 0 + B * v 1) ^ 2 + (A * C - B ^ 2) * v 1 ^ 2 := by ring
  rw [hq, mul_zero] at hid
  have hv1 : v 1 = 0 := by
    by_contra hv1
    have hpos : 0 < (A * C - B ^ 2) * v 1 ^ 2 := mul_pos (by linarith) (sq_pos_of_ne_zero hv1)
    nlinarith [sq_nonneg (A * v 0 + B * v 1)]
  have hv0 : v 0 = 0 := by
    rw [hv1] at hq
    have : A * v 0 ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp this).resolve_left hA0)
  nlinarith [hv0, hv1]

/-- At a $C^2$ point `p`, `p` is elliptic if and only if `secondFundDiscriminant f p < 0`. -/
theorem isEllipticPointAt_iff_discriminant_neg {f : ℝ² → ℝ} {p : ℝ²}
    (hf : ContDiffAt ℝ 2 f p) :
    IsEllipticPointAt f p ↔ secondFundDiscriminant f p < 0 := by
  have hd : DifferentiableAt ℝ f p := hf.differentiableAt (by norm_num)
  have hchar : IsEllipticPointAt f p ↔ ∀ v : ℝ², v ≠ 0 → secondFundForm f p v ≠ 0 := by
    constructor
    · intro hell v hv
      have hex := hell (Projectivization.mk ℝ v hv)
      rw [hasExactLineContactAt_mk_iff, iteratedDeriv_two_tangentDeviation hf] at hex
      exact hex.2
    · intro hne d
      induction d using Projectivization.ind with | h v hv =>
      rw [hasExactLineContactAt_mk_iff, iteratedDeriv_two_tangentDeviation hf]
      refine ⟨fun i hi ↦ ?_, hne v hv⟩
      interval_cases i
      · simp
      · simpa [iteratedDeriv_one] using deriv_tangentDeviation_zero hd v
  rw [hchar, secondFundDiscriminant_def]
  set A := WaveFront.partialU (WaveFront.partialU f) p
  set B := WaveFront.partialU (WaveFront.partialV f) p
  set C := WaveFront.partialV (WaveFront.partialV f) p
  refine ⟨fun hall ↦ ?_, fun hΔ v hv ↦ binaryQuad_neg_disc hΔ hv⟩
  by_contra! hge
  by_cases hC : C = 0
  · exact hall (toLp 2 ![0, 1]) (toLp_ne_zero_of_snd 0 one_ne_zero)
      (by simp [secondFundForm_def, C, hC])
  · let v : ℝ² := toLp 2 ![C, -B + Real.sqrt (B ^ 2 - A * C)]
    have hv : v ≠ 0 := toLp_ne_zero_of_fst hC _
    apply hall v hv
    simp only [secondFundForm_def, v, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsq : Real.sqrt (B ^ 2 - A * C) ^ 2 = B ^ 2 - A * C := Real.sq_sqrt hge
    calc A * C ^ 2 + 2 * B * C * (-B + Real.sqrt (B ^ 2 - A * C)) +
          C * (-B + Real.sqrt (B ^ 2 - A * C)) ^ 2
        = C * (A * C - B ^ 2 + Real.sqrt (B ^ 2 - A * C) ^ 2) := by ring
      _ = 0 := by rw [hsq]; ring

/-- At a $C^2$ point `p`, `p` is elliptic if and only if `0 < hessianFunc f p`. -/
theorem isEllipticPointAt_iff_hessianFunc_pos {f : ℝ² → ℝ} {p : ℝ²}
    (hf : ContDiffAt ℝ 2 f p) :
    IsEllipticPointAt f p ↔ 0 < hessianFunc f p := by
  rw [isEllipticPointAt_iff_discriminant_neg hf, secondFundDiscriminant_eq_neg_hessianFunc,
    neg_lt_zero]

private lemma asymptoticLines_eq_pair_of_disc_pos {f : ℝ² → ℝ} {p : ℝ²}
    (hf : ContDiffAt ℝ 2 f p) (hΔ : 0 < secondFundDiscriminant f p) :
    ∃ d₁ d₂ : Projectivization ℝ ℝ², d₁ ≠ d₂ ∧ asymptoticLines f p = {d₁, d₂} := by
  rw [secondFundDiscriminant_def] at hΔ
  set A := WaveFront.partialU (WaveFront.partialU f) p
  set B := WaveFront.partialU (WaveFront.partialV f) p
  set C := WaveFront.partialV (WaveFront.partialV f) p
  let s := Real.sqrt (B ^ 2 - A * C)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hΔ
  have hs_sq : s ^ 2 = B ^ 2 - A * C := Real.sq_sqrt hΔ.le
  by_cases hC : C = 0
  · have hB0 : B ≠ 0 := by intro hB; simp [hB, hC] at hΔ
    let v₁ : ℝ² := toLp 2 ![0, 1]
    let v₂ : ℝ² := toLp 2 ![-2 * B, A]
    have hv₁ : v₁ ≠ 0 := toLp_ne_zero_of_snd 0 one_ne_zero
    have hv₂ : v₂ ≠ 0 := toLp_ne_zero_of_fst (mul_ne_zero (by norm_num) hB0) A
    let d₁ := Projectivization.mk ℝ v₁ hv₁
    let d₂ := Projectivization.mk ℝ v₂ hv₂
    have hne : d₁ ≠ d₂ := by
      intro heq
      rw [Projectivization.mk_eq_mk_iff'] at heq
      obtain ⟨a, ha⟩ := heq
      have h0 : a * (-2 * B) = 0 := by simpa [v₁, v₂] using congrArg (fun q : ℝ² ↦ q 0) ha
      have ha0 : a = 0 := (mul_eq_zero.mp h0).resolve_right (mul_ne_zero (by norm_num) hB0)
      have h1 : (0 : ℝ) = 1 := by simpa [v₁, v₂, ha0] using congrArg (fun q : ℝ² ↦ q 1) ha
      norm_num at h1
    refine ⟨d₁, d₂, hne, Subset.antisymm (fun d hd ↦ ?_) ?_⟩
    · induction d using Projectivization.ind with | h v hv =>
      rw [mem_asymptoticLines_iff, isAsymptoticLineAt_mk_iff hf hv, secondFundForm_def] at hd
      change A * v 0 ^ 2 + 2 * B * v 0 * v 1 + C * v 1 ^ 2 = 0 at hd
      rw [hC, zero_mul, add_zero] at hd
      have hfac : v 0 * (A * v 0 + 2 * B * v 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hv0 | hlin
      · left
        change Projectivization.mk ℝ v hv = Projectivization.mk ℝ v₁ hv₁
        rw [Projectivization.mk_eq_mk_iff']
        exact ⟨v 1, by ext i; fin_cases i <;> simp [v₁, hv0]⟩
      · right
        rw [mem_singleton_iff]
        change Projectivization.mk ℝ v hv = Projectivization.mk ℝ v₂ hv₂
        rw [Projectivization.mk_eq_mk_iff']
        refine ⟨-v 0 / (2 * B), ?_⟩
        ext i; fin_cases i
        · simp [v₂]; field_simp [hB0]
        · have h2B : 2 * B * v 1 = -A * v 0 := by linarith
          simp only [v₂, Fin.isValue, Fin.mk_one, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_one, Matrix.cons_val_fin_one]
          field_simp [hB0]; linarith
    · rintro d (rfl | rfl)
      · rw [mem_asymptoticLines_iff, isAsymptoticLineAt_mk_iff hf hv₁, secondFundForm_def]
        change A * v₁ 0 ^ 2 + 2 * B * v₁ 0 * v₁ 1 + C * v₁ 1 ^ 2 = 0
        simp [v₁, hC]
      · rw [mem_asymptoticLines_iff, isAsymptoticLineAt_mk_iff hf hv₂, secondFundForm_def]
        change A * v₂ 0 ^ 2 + 2 * B * v₂ 0 * v₂ 1 + C * v₂ 1 ^ 2 = 0
        simp only [v₂, Matrix.cons_val_zero, Matrix.cons_val_one, hC]; ring
  · let t₁ := (-B + s) / C
    let t₂ := (-B - s) / C
    have ht_ne : t₁ ≠ t₂ := by
      intro h
      have : -B + s = -B - s := (div_left_inj₀ hC).mp h
      linarith
    let v₁ : ℝ² := toLp 2 ![1, t₁]
    let v₂ : ℝ² := toLp 2 ![1, t₂]
    have hv₁ : v₁ ≠ 0 := toLp_ne_zero_of_fst one_ne_zero t₁
    have hv₂ : v₂ ≠ 0 := toLp_ne_zero_of_fst one_ne_zero t₂
    let d₁ := Projectivization.mk ℝ v₁ hv₁
    let d₂ := Projectivization.mk ℝ v₂ hv₂
    refine ⟨d₁, d₂, proj_mk_slope_ne ht_ne, Subset.antisymm (fun d hd ↦ ?_) ?_⟩
    · induction d using Projectivization.ind with | h v hv =>
      rw [mem_asymptoticLines_iff, isAsymptoticLineAt_mk_iff hf hv, secondFundForm_def] at hd
      change A * v 0 ^ 2 + 2 * B * v 0 * v 1 + C * v 1 ^ 2 = 0 at hd
      have hfac : C * ((C * v 1 - (-B + s) * v 0) * (C * v 1 - (-B - s) * v 0)) = 0 := by
        calc C * ((C * v 1 - (-B + s) * v 0) * (C * v 1 - (-B - s) * v 0))
            = C * (C ^ 2 * v 1 ^ 2 + 2 * B * C * v 0 * v 1 + (B ^ 2 - s ^ 2) * v 0 ^ 2) := by ring
          _ = C ^ 2 * (A * v 0 ^ 2 + 2 * B * v 0 * v 1 + C * v 1 ^ 2) := by rw [hs_sq]; ring
          _ = 0 := by rw [hd, mul_zero]
      rcases mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hC) with h1 | h2
      · have hroot : v 1 = t₁ * v 0 := by
          simp only [t₁]; field_simp [hC]; linarith
        left
        change Projectivization.mk ℝ v hv = Projectivization.mk ℝ v₁ hv₁
        rw [Projectivization.mk_eq_mk_iff']
        exact ⟨v 0, by ext i; fin_cases i <;> simp [v₁, hroot, mul_comm]⟩
      · have hroot : v 1 = t₂ * v 0 := by
          simp only [t₂]; field_simp [hC]; linarith
        right
        rw [mem_singleton_iff]
        change Projectivization.mk ℝ v hv = Projectivization.mk ℝ v₂ hv₂
        rw [Projectivization.mk_eq_mk_iff']
        exact ⟨v 0, by ext i; fin_cases i <;> simp [v₂, hroot, mul_comm]⟩
    · rintro d (rfl | rfl)
      · rw [mem_asymptoticLines_iff, isAsymptoticLineAt_mk_iff hf hv₁, secondFundForm_def]
        change A * v₁ 0 ^ 2 + 2 * B * v₁ 0 * v₁ 1 + C * v₁ 1 ^ 2 = 0
        have hcalc : C * (A * v₁ 0 ^ 2 + 2 * B * v₁ 0 * v₁ 1 + C * v₁ 1 ^ 2) = 0 := by
          simp only [v₁, t₁, Matrix.cons_val_zero, Matrix.cons_val_one]
          field_simp [hC]
          calc C * A + 2 * B * (-B + s) + (-B + s) ^ 2
              = A * C - B ^ 2 + s ^ 2 := by ring
            _ = 0 := by rw [hs_sq]; ring
        exact (mul_eq_zero.mp hcalc).resolve_left hC
      · rw [mem_asymptoticLines_iff, isAsymptoticLineAt_mk_iff hf hv₂, secondFundForm_def]
        change A * v₂ 0 ^ 2 + 2 * B * v₂ 0 * v₂ 1 + C * v₂ 1 ^ 2 = 0
        have hcalc : C * (A * v₂ 0 ^ 2 + 2 * B * v₂ 0 * v₂ 1 + C * v₂ 1 ^ 2) = 0 := by
          simp only [v₂, t₂, Matrix.cons_val_zero, Matrix.cons_val_one]
          field_simp [hC]
          calc C * A + 2 * B * (-B - s) + (-B - s) ^ 2
              = A * C - B ^ 2 + s ^ 2 := by ring
            _ = 0 := by rw [hs_sq]; ring
        exact (mul_eq_zero.mp hcalc).resolve_left hC

/-- At a $C^2$ parabolic point where the second fundamental form is not identically zero,
there is a unique asymptotic line. -/
theorem asymptoticLines_eq_singleton_of_disc_zero_of_ne_zero {f : ℝ² → ℝ} {p : ℝ²}
    (hf : ContDiffAt ℝ 2 f p) (hΔ : secondFundDiscriminant f p = 0)
    (hne : ∃ v : ℝ², secondFundForm f p v ≠ 0) :
    ∃ d₀ : Projectivization ℝ ℝ², asymptoticLines f p = {d₀} := by
  rw [secondFundDiscriminant_def] at hΔ
  set A := WaveFront.partialU (WaveFront.partialU f) p
  set B := WaveFront.partialU (WaveFront.partialV f) p
  set C := WaveFront.partialV (WaveFront.partialV f) p
  have hBC : B ^ 2 = A * C := sub_eq_zero.mp hΔ
  have hAC_ne : A ≠ 0 ∨ C ≠ 0 := by
    by_contra! h0
    have hB0 : B = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by simp [hBC, h0.1])
    obtain ⟨v, hv⟩ := hne
    exact hv (by simp [secondFundForm_def, A, B, C, h0.1, h0.2, hB0])
  rcases hAC_ne with hA | hC
  · let v₀ : ℝ² := toLp 2 ![-B, A]
    have hv₀ : v₀ ≠ 0 := toLp_ne_zero_of_snd (-B) hA
    refine ⟨Projectivization.mk ℝ v₀ hv₀, Subset.antisymm (fun d hd ↦ ?_) ?_⟩
    · induction d using Projectivization.ind with | h v hv =>
      rw [mem_asymptoticLines_iff, isAsymptoticLineAt_mk_iff hf hv, secondFundForm_def] at hd
      change A * v 0 ^ 2 + 2 * B * v 0 * v 1 + C * v 1 ^ 2 = 0 at hd
      have hsq : (A * v 0 + B * v 1) ^ 2 = 0 := by
        calc (A * v 0 + B * v 1) ^ 2
            = A * (A * v 0 ^ 2 + 2 * B * v 0 * v 1 + C * v 1 ^ 2) + (B ^ 2 - A * C) * v 1 ^ 2 := by
              ring
          _ = 0 := by rw [hd, hBC]; ring
      have hlin : A * v 0 + B * v 1 = 0 := pow_eq_zero_iff two_ne_zero |>.mp hsq
      rw [mem_singleton_iff, Projectivization.mk_eq_mk_iff']
      refine ⟨v 1 / A, ?_⟩
      ext i; fin_cases i
      · simp [v₀]; field_simp [hA]; linarith
      · simp [v₀]; field_simp [hA]
    · rintro d rfl
      rw [mem_asymptoticLines_iff, isAsymptoticLineAt_mk_iff hf hv₀, secondFundForm_def]
      change A * v₀ 0 ^ 2 + 2 * B * v₀ 0 * v₀ 1 + C * v₀ 1 ^ 2 = 0
      simp only [v₀, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc A * (-B) ^ 2 + 2 * B * -B * A + C * A ^ 2
          = A * (A * C - B ^ 2) := by ring
        _ = 0 := by rw [hBC]; ring
  · let v₀ : ℝ² := toLp 2 ![C, -B]
    have hv₀ : v₀ ≠ 0 := toLp_ne_zero_of_fst hC (-B)
    refine ⟨Projectivization.mk ℝ v₀ hv₀, Subset.antisymm (fun d hd ↦ ?_) ?_⟩
    · induction d using Projectivization.ind with | h v hv =>
      rw [mem_asymptoticLines_iff, isAsymptoticLineAt_mk_iff hf hv, secondFundForm_def] at hd
      change A * v 0 ^ 2 + 2 * B * v 0 * v 1 + C * v 1 ^ 2 = 0 at hd
      have hsq : (B * v 0 + C * v 1) ^ 2 = 0 := by
        calc (B * v 0 + C * v 1) ^ 2
            = C * (A * v 0 ^ 2 + 2 * B * v 0 * v 1 + C * v 1 ^ 2) + (B ^ 2 - A * C) * v 0 ^ 2 := by
              ring
          _ = 0 := by rw [hd, hBC]; ring
      have hlin : B * v 0 + C * v 1 = 0 := pow_eq_zero_iff two_ne_zero |>.mp hsq
      rw [mem_singleton_iff, Projectivization.mk_eq_mk_iff']
      refine ⟨v 0 / C, ?_⟩
      ext i; fin_cases i
      · simp [v₀]; field_simp [hC]
      · simp [v₀]; field_simp [hC]; linarith
    · rintro d rfl
      rw [mem_asymptoticLines_iff, isAsymptoticLineAt_mk_iff hf hv₀, secondFundForm_def]
      change A * v₀ 0 ^ 2 + 2 * B * v₀ 0 * v₀ 1 + C * v₀ 1 ^ 2 = 0
      simp only [v₀, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc A * C ^ 2 + 2 * B * C * -B + C * (-B) ^ 2
          = C * (A * C - B ^ 2) := by ring
        _ = 0 := by rw [hBC]; ring

private lemma infinite_projectivization_fin2 : Infinite (Projectivization ℝ ℝ²) :=
  Infinite.of_injective
    (fun t : ℝ ↦ Projectivization.mk ℝ (toLp 2 ![1, t] : ℝ²) (toLp_ne_zero_of_fst one_ne_zero t))
    fun _ _ h ↦ by_contra fun hne ↦ proj_mk_slope_ne hne h

/-- At a $C^2$ point `p`, `p` is hyperbolic if and only if `0 < secondFundDiscriminant f p`. -/
theorem isHyperbolicPointAt_iff_discriminant_pos {f : ℝ² → ℝ} {p : ℝ²}
    (hf : ContDiffAt ℝ 2 f p) :
    IsHyperbolicPointAt f p ↔ 0 < secondFundDiscriminant f p := by
  refine ⟨fun ⟨hfin, hcard⟩ ↦ ?_, fun hΔ ↦ ?_⟩
  · rcases lt_trichotomy (secondFundDiscriminant f p) 0 with hlt | heq | hgt
    · have hell := (isEllipticPointAt_iff_discriminant_neg hf).mpr hlt
      have hemp : asymptoticLines f p = ∅ := by
        ext d
        simp only [mem_asymptoticLines_iff, isAsymptoticLineAt_iff, mem_empty_iff_false, iff_false]
        intro h3
        exact (hell d).2 (h3 2 (by omega))
      rw [hemp] at hcard
      simp at hcard
    · by_cases hzero : ∀ v : ℝ², secondFundForm f p v = 0
      · have huniv : asymptoticLines f p = univ := by
          ext d
          induction d using Projectivization.ind with | h v hv =>
          rw [mem_asymptoticLines_iff, isAsymptoticLineAt_mk_iff hf hv]
          simp [hzero v]
        rw [huniv] at hfin
        have : Finite (Projectivization ℝ ℝ²) := finite_univ_iff.mp hfin
        exact False.elim (infinite_projectivization_fin2.not_finite this)
      · push Not at hzero
        obtain ⟨d₀, hd₀⟩ := asymptoticLines_eq_singleton_of_disc_zero_of_ne_zero hf heq hzero
        rw [hd₀, Nat.card_unique] at hcard
        omega
    · exact hgt
  · obtain ⟨d₁, d₂, hne, heq⟩ := asymptoticLines_eq_pair_of_disc_pos hf hΔ
    refine ⟨by rw [heq]; exact (finite_singleton d₂).insert d₁, ?_⟩
    rw [heq, Nat.card_coe_set_eq, Set.ncard_pair hne]

/-- At a $C^2$ point `p`, `p` is hyperbolic if and only if `hessianFunc f p < 0`. -/
theorem isHyperbolicPointAt_iff_hessianFunc_neg {f : ℝ² → ℝ} {p : ℝ²}
    (hf : ContDiffAt ℝ 2 f p) :
    IsHyperbolicPointAt f p ↔ hessianFunc f p < 0 := by
  rw [isHyperbolicPointAt_iff_discriminant_pos hf, secondFundDiscriminant_eq_neg_hessianFunc]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- At a $C^2$ point `p`, `p` is parabolic if and only if `secondFundDiscriminant f p = 0`. -/
theorem isParabolicPointAt_iff_discriminant_zero {f : ℝ² → ℝ} {p : ℝ²}
    (hf : ContDiffAt ℝ 2 f p) :
    IsParabolicPointAt f p ↔ secondFundDiscriminant f p = 0 := by
  rw [isParabolicPointAt_iff, isEllipticPointAt_iff_discriminant_neg hf,
    isHyperbolicPointAt_iff_discriminant_pos hf]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm (not_lt.mp h2) (not_lt.mp h1),
    fun h0 ↦ ⟨by linarith, by linarith⟩⟩

/-- At a $C^2$ point `p`, `p` is parabolic if and only if `p ∈ hessianCurve f`. -/
theorem isParabolicPointAt_iff_mem_hessianCurve {f : ℝ² → ℝ} {p : ℝ²}
    (hf : ContDiffAt ℝ 2 f p) :
    IsParabolicPointAt f p ↔ p ∈ hessianCurve f := by
  rw [isParabolicPointAt_iff_discriminant_zero hf, secondFundDiscriminant_eq_neg_hessianFunc,
    neg_eq_zero, mem_hessianCurve_iff]

/-- At a $C^3$ point `p`, membership in `inflexionCurve f` is equivalent to the existence of a
nonzero planar vector `v` along which both the second and third directional derivatives vanish. -/
theorem mem_inflexionCurve_iff_exists_vec {f : ℝ² → ℝ} {p : ℝ²}
    (hf : ContDiffAt ℝ 3 f p) :
    p ∈ inflexionCurve f ↔
      ∃ v : ℝ², v ≠ 0 ∧ iteratedDeriv 2 (fun t : ℝ ↦ f (p + t • v)) 0 = 0 ∧
        iteratedDeriv 3 (fun t : ℝ ↦ f (p + t • v)) 0 = 0 := by
  have hf2 : ContDiffAt ℝ 2 f p := hf.of_le (by norm_num)
  have hd : DifferentiableAt ℝ f p := hf2.differentiableAt (by norm_num)
  have h3 : ContDiffAt ℝ (↑(3 : ℕ)) f p := hf
  constructor
  · rintro ⟨d, _, hd4⟩
    induction d using Projectivization.ind with | h v hv =>
    rw [hasAtLeastLineContactAt_mk_iff] at hd4
    refine ⟨v, hv, ?_, ?_⟩
    · rw [← iteratedDeriv_tangentDeviation_of_two_le le_rfl hf2 v]
      exact hd4 2 (by omega)
    · rw [← iteratedDeriv_tangentDeviation_of_two_le (by omega) h3 v]
      exact hd4 3 (by omega)
  · rintro ⟨v, hv, hd2, hd3⟩
    refine ⟨Projectivization.mk ℝ v hv, ?_, ?_⟩
    · rw [mem_asymptoticLines_iff, isAsymptoticLineAt_iff, hasAtLeastLineContactAt_mk_iff]
      intro i hi
      interval_cases i
      · simp
      · simpa [iteratedDeriv_one] using deriv_tangentDeviation_zero hd v
      · rwa [iteratedDeriv_tangentDeviation_of_two_le le_rfl hf2 v]
    · rw [hasAtLeastLineContactAt_mk_iff]
      intro i hi
      interval_cases i
      · simp
      · simpa [iteratedDeriv_one] using deriv_tangentDeviation_zero hd v
      · rwa [iteratedDeriv_tangentDeviation_of_two_le le_rfl hf2 v]
      · rwa [iteratedDeriv_tangentDeviation_of_two_le (by omega) h3 v]


/-! ### 3. Extrinsic bridges to `ParametricSurface` -/

private lemma hasFDerivAt_graphPoint {f : ℝ² → ℝ} {p : ℝ²} (hf : DifferentiableAt ℝ f p) :
    HasFDerivAt (graphPoint f)
      ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight
          (EuclideanSpace.single (0 : Fin 3) 1) +
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight
          (EuclideanSpace.single (1 : Fin 3) 1) +
        (fderiv ℝ f p).smulRight (EuclideanSpace.single (2 : Fin 3) 1)) p := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have hfun : graphPoint f = fun q ↦ P0 q • e0 + P1 q • e1 + f q • e2 := by
    funext q; ext k; fin_cases k <;> simp [graphPoint_def, P0, P1, e0, e1, e2]
  rw [hfun]
  exact ((P0.hasFDerivAt.smul_const e0).fun_add
    (P1.hasFDerivAt.smul_const e1)).fun_add (hf.hasFDerivAt.smul_const e2)

private lemma contDiffAt_eventually_differentiableAt {f : ℝ² → ℝ} {p : ℝ²}
    (hf : ContDiffAt ℝ 2 f p) : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f q :=
  (hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by simp) |>.mono
    fun _ hq ↦ hq.differentiableAt one_ne_zero

/-- First coordinate tangent vector `(1, 0, ∂ₓf(p))` of the graph surface `graphPoint f` at a
differentiable point `p`. -/
theorem paramTangent_graphPoint_zero {f : ℝ² → ℝ} {p : ℝ²} (hf : DifferentiableAt ℝ f p) :
    ParametricSurface.paramTangent (graphPoint f) p 0 =
      toLp 2 ![1, 0, WaveFront.partialU f p] := by
  rw [ParametricSurface.paramTangent_def, (hasFDerivAt_graphPoint hf).fderiv]
  ext k; fin_cases k <;> simp [WaveFront.partialU_def]

/-- Second coordinate tangent vector `(0, 1, ∂ᵧf(p))` of the graph surface `graphPoint f` at a
differentiable point `p`. -/
theorem paramTangent_graphPoint_one {f : ℝ² → ℝ} {p : ℝ²} (hf : DifferentiableAt ℝ f p) :
    ParametricSurface.paramTangent (graphPoint f) p 1 =
      toLp 2 ![0, 1, WaveFront.partialV f p] := by
  rw [ParametricSurface.paramTangent_def, (hasFDerivAt_graphPoint hf).fderiv]
  ext k; fin_cases k <;> simp [WaveFront.partialV_def]

/-- Unnormalized cross-product normal `(-∂ₓf(p), -∂ᵧf(p), 1)` of `graphPoint f` at a
differentiable point `p`. -/
theorem normalCross_graphPoint {f : ℝ² → ℝ} {p : ℝ²} (hf : DifferentiableAt ℝ f p) :
    ParametricSurface.normalCross (graphPoint f) p =
      toLp 2 ![-WaveFront.partialU f p, -WaveFront.partialV f p, 1] := by
  rw [ParametricSurface.normalCross_def, paramTangent_graphPoint_zero hf,
    paramTangent_graphPoint_one hf]
  ext k; fin_cases k <;> simp [cross_apply]

/-- The cross-product normal of `graphPoint f` never vanishes at a differentiable point `p`. -/
theorem normalCross_graphPoint_ne_zero {f : ℝ² → ℝ} {p : ℝ²} (hf : DifferentiableAt ℝ f p) :
    ParametricSurface.normalCross (graphPoint f) p ≠ 0 := by
  intro h0
  have h2 := congrArg (fun v : ℝ³ ↦ v 2) h0
  rw [normalCross_graphPoint hf] at h2
  simp at h2

/-- Euclidean norm `√(1 + ∂ₓf(p)² + ∂ᵧf(p)²)` of `normalCross (graphPoint f) p`. -/
theorem norm_normalCross_graphPoint {f : ℝ² → ℝ} {p : ℝ²} (hf : DifferentiableAt ℝ f p) :
    ‖ParametricSurface.normalCross (graphPoint f) p‖ =
      √(1 + WaveFront.partialU f p ^ 2 + WaveFront.partialV f p ^ 2) := by
  have hpos : 0 ≤ 1 + WaveFront.partialU f p ^ 2 + WaveFront.partialV f p ^ 2 := by positivity
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [normalCross_graphPoint hf, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    Real.sq_sqrt hpos]
  change (-WaveFront.partialU f p) ^ 2 + (-WaveFront.partialV f p) ^ 2 + 1 ^ 2 =
    1 + WaveFront.partialU f p ^ 2 + WaveFront.partialV f p ^ 2
  ring

/-- Unit normal vector of `graphPoint f` at a differentiable point `p`. -/
theorem unitNormal_graphPoint {f : ℝ² → ℝ} {p : ℝ²} (hf : DifferentiableAt ℝ f p) :
    ParametricSurface.unitNormal (graphPoint f) p =
      ‖ParametricSurface.normalCross (graphPoint f) p‖⁻¹ •
        toLp 2 ![-WaveFront.partialU f p, -WaveFront.partialV f p, 1] := by
  rw [ParametricSurface.unitNormal_def, normalCross_graphPoint hf]

/-- First fundamental form matrix `I(p)` of `graphPoint f` at a differentiable point `p`. -/
theorem firstFundForm_graphPoint {f : ℝ² → ℝ} {p : ℝ²} (hf : DifferentiableAt ℝ f p) :
    ParametricSurface.firstFundForm (graphPoint f) p =
      !![1 + WaveFront.partialU f p ^ 2, WaveFront.partialU f p * WaveFront.partialV f p;
        WaveFront.partialU f p * WaveFront.partialV f p, 1 + WaveFront.partialV f p ^ 2] := by
  ext i j
  rw [ParametricSurface.firstFundForm_apply]
  fin_cases i <;> fin_cases j <;>
    simp [paramTangent_graphPoint_zero hf, paramTangent_graphPoint_one hf,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three]
  · ring

/-- Determinant `det I(p) = 1 + ∂ₓf(p)² + ∂ᵧf(p)²` of the first fundamental form of
`graphPoint f`. -/
theorem firstFundForm_graphPoint_det {f : ℝ² → ℝ} {p : ℝ²} (hf : DifferentiableAt ℝ f p) :
    (ParametricSurface.firstFundForm (graphPoint f) p).det =
      1 + WaveFront.partialU f p ^ 2 + WaveFront.partialV f p ^ 2 := by
  rw [ParametricSurface.firstFundForm_det_eq_norm_sq_normalCross,
    norm_normalCross_graphPoint hf, Real.sq_sqrt (by positivity)]

private lemma paramSecondDeriv_graphPoint {f : ℝ² → ℝ} {p : ℝ²} (hf : ContDiffAt ℝ 2 f p)
    (i j : Fin 2) :
    ParametricSurface.paramSecondDeriv (graphPoint f) p i j =
      WaveFront.planarHessian f p i j • EuclideanSpace.single (2 : Fin 3) 1 := by
  rw [ParametricSurface.paramSecondDeriv_def]
  have hdiff_ev := contDiffAt_eventually_differentiableAt hf
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  fin_cases j
  · have hev : (fun q ↦ ParametricSurface.paramTangent (graphPoint f) q 0) =ᶠ[𝓝 p]
        fun q ↦ toLp 2 ![1, 0, 0] + WaveFront.partialU f q • e2 := by
      filter_upwards [hdiff_ev] with q hq
      rw [paramTangent_graphPoint_zero hq]
      ext k; fin_cases k <;> simp [e2]
    have hu : DifferentiableAt ℝ (WaveFront.partialU f) p :=
      (hf.partialU (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hd : HasFDerivAt (fun q ↦ toLp 2 ![1, 0, 0] + WaveFront.partialU f q • e2)
        ((fderiv ℝ (WaveFront.partialU f) p).smulRight e2) p := by
      simpa using (hasFDerivAt_const (toLp 2 ![1, 0, 0] : ℝ³) p).fun_add
        (hu.hasFDerivAt.smul_const e2)
    have hfderiv : fderiv ℝ (fun q ↦ ParametricSurface.paramTangent (graphPoint f) q 0) p =
        (fderiv ℝ (WaveFront.partialU f) p).smulRight e2 :=
      hev.fderiv_eq.trans hd.fderiv
    change fderiv ℝ (fun q ↦ ParametricSurface.paramTangent (graphPoint f) q 0) p
      (EuclideanSpace.single i 1) =
      WaveFront.planarHessian f p i 0 • EuclideanSpace.single (2 : Fin 3) 1
    rw [hfderiv]
    fin_cases i <;>
    · simp only [ContinuousLinearMap.smulRight_apply, e2, WaveFront.planarHessian_apply]
      rfl
  · have hev : (fun q ↦ ParametricSurface.paramTangent (graphPoint f) q 1) =ᶠ[𝓝 p]
        fun q ↦ toLp 2 ![0, 1, 0] + WaveFront.partialV f q • e2 := by
      filter_upwards [hdiff_ev] with q hq
      rw [paramTangent_graphPoint_one hq]
      ext k; fin_cases k <;> simp [e2]
    have hv : DifferentiableAt ℝ (WaveFront.partialV f) p :=
      (hf.partialV (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hd : HasFDerivAt (fun q ↦ toLp 2 ![0, 1, 0] + WaveFront.partialV f q • e2)
        ((fderiv ℝ (WaveFront.partialV f) p).smulRight e2) p := by
      simpa using (hasFDerivAt_const (toLp 2 ![0, 1, 0] : ℝ³) p).fun_add
        (hv.hasFDerivAt.smul_const e2)
    have hfderiv : fderiv ℝ (fun q ↦ ParametricSurface.paramTangent (graphPoint f) q 1) p =
        (fderiv ℝ (WaveFront.partialV f) p).smulRight e2 :=
      hev.fderiv_eq.trans hd.fderiv
    change fderiv ℝ (fun q ↦ ParametricSurface.paramTangent (graphPoint f) q 1) p
      (EuclideanSpace.single i 1) =
      WaveFront.planarHessian f p i 1 • EuclideanSpace.single (2 : Fin 3) 1
    rw [hfderiv]
    fin_cases i <;>
    · simp only [ContinuousLinearMap.smulRight_apply, e2, WaveFront.planarHessian_apply]
      rfl

/-- At a $C^2$ point `p`, the coordinate second fundamental form matrix of `graphPoint f` equals
`‖ParametricSurface.normalCross (graphPoint f) p‖⁻¹ • WaveFront.planarHessian f p`. -/
theorem secondFundFormMat_graphPoint {f : ℝ² → ℝ} {p : ℝ²} (hf : ContDiffAt ℝ 2 f p) :
    ParametricSurface.secondFundFormMat (graphPoint f) p =
      ‖ParametricSurface.normalCross (graphPoint f) p‖⁻¹ • WaveFront.planarHessian f p := by
  have hd : DifferentiableAt ℝ f p := hf.differentiableAt (by norm_num)
  ext i j
  rw [ParametricSurface.secondFundFormMat_apply, paramSecondDeriv_graphPoint hf i j,
    unitNormal_graphPoint hd, real_inner_smul_left, real_inner_smul_right,
    EuclideanSpace.inner_single_left, Matrix.smul_apply, smul_eq_mul]
  simp [mul_comm]

/-- At a $C^2$ point `p`, `secondFundForm f p v` equals `‖normalCross (graphPoint f) p‖` times
the quadratic pairing `v ⬝ᵥ secondFundFormMat (graphPoint f) p *ᵥ v`. -/
theorem secondFundForm_eq_norm_normalCross_mul_quad {f : ℝ² → ℝ} {p : ℝ²}
    (hf : ContDiffAt ℝ 2 f p) (v : ℝ²) :
    secondFundForm f p v =
      ‖ParametricSurface.normalCross (graphPoint f) p‖ *
        (ofLp v ⬝ᵥ (ParametricSurface.secondFundFormMat (graphPoint f) p *ᵥ ofLp v)) := by
  have hd : DifferentiableAt ℝ f p := hf.differentiableAt (by norm_num)
  have hne : ‖ParametricSurface.normalCross (graphPoint f) p‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (normalCross_graphPoint_ne_zero hd)
  rw [secondFundFormMat_graphPoint hf, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, WaveFront.planarHessian_apply,
    ← WaveFront.partialU_def, ← WaveFront.partialV_def,
    ← WaveFront.partialU_partialV_eq_partialV_partialU hf, secondFundForm_def]
  ring

/-- **Theorema Egregium / graph Gaussian curvature bridge.** At a $C^2$ point `p`,
`hessianFunc f p = (1 + ∂ₓf(p)² + ∂ᵧf(p)²)² * ParametricSurface.gaussCurvature (graphPoint f) p`.
-/
theorem hessianFunc_eq_gaussCurvature_mul {f : ℝ² → ℝ} {p : ℝ²} (hf : ContDiffAt ℝ 2 f p) :
    hessianFunc f p =
      (1 + WaveFront.partialU f p ^ 2 + WaveFront.partialV f p ^ 2) ^ 2 *
        ParametricSurface.gaussCurvature (graphPoint f) p := by
  have hd : DifferentiableAt ℝ f p := hf.differentiableAt (by norm_num)
  have hnc : ParametricSurface.normalCross (graphPoint f) p ≠ 0 :=
    normalCross_graphPoint_ne_zero hd
  have hW_pos : 0 < 1 + WaveFront.partialU f p ^ 2 + WaveFront.partialV f p ^ 2 := by positivity
  have hnorm_sq : ‖ParametricSurface.normalCross (graphPoint f) p‖ ^ 2 =
      1 + WaveFront.partialU f p ^ 2 + WaveFront.partialV f p ^ 2 := by
    rw [norm_normalCross_graphPoint hd, Real.sq_sqrt hW_pos.le]
  rw [ParametricSurface.gaussCurvature_eq_det_div hnc, secondFundFormMat_graphPoint hf,
    Matrix.det_smul, Fintype.card_fin, ← hessianFunc_eq_planarHessian_det hf,
    ParametricSurface.firstFundForm_det_eq_norm_sq_normalCross, inv_pow, hnorm_sq]
  have hW_ne : 1 + WaveFront.partialU f p ^ 2 + WaveFront.partialV f p ^ 2 ≠ 0 := hW_pos.ne'
  field_simp [hW_ne]

/-- At a $C^2$ point `p`, `p` is elliptic if and only if the Gaussian curvature of `graphPoint f`
at `p` is strictly positive. -/
theorem isEllipticPointAt_iff_gaussCurvature_pos {f : ℝ² → ℝ} {p : ℝ²}
    (hf : ContDiffAt ℝ 2 f p) :
    IsEllipticPointAt f p ↔ 0 < ParametricSurface.gaussCurvature (graphPoint f) p := by
  have hW2 : 0 < (1 + WaveFront.partialU f p ^ 2 + WaveFront.partialV f p ^ 2) ^ 2 := by
    positivity
  rw [isEllipticPointAt_iff_hessianFunc_pos hf, hessianFunc_eq_gaussCurvature_mul hf,
    mul_pos_iff_of_pos_left hW2]

/-- At a $C^2$ point `p`, `p` is hyperbolic if and only if the Gaussian curvature of `graphPoint f`
at `p` is strictly negative. -/
theorem isHyperbolicPointAt_iff_gaussCurvature_neg {f : ℝ² → ℝ} {p : ℝ²}
    (hf : ContDiffAt ℝ 2 f p) :
    IsHyperbolicPointAt f p ↔ ParametricSurface.gaussCurvature (graphPoint f) p < 0 := by
  have hW2 : 0 < (1 + WaveFront.partialU f p ^ 2 + WaveFront.partialV f p ^ 2) ^ 2 := by
    positivity
  rw [isHyperbolicPointAt_iff_hessianFunc_neg hf, hessianFunc_eq_gaussCurvature_mul hf]
  exact ⟨fun h ↦ neg_pos.mp (by nlinarith), fun h ↦ by nlinarith⟩

/-- At a $C^2$ point `p`, `p` is parabolic if and only if the Gaussian curvature of `graphPoint f`
at `p` is zero. -/
theorem isParabolicPointAt_iff_gaussCurvature_zero {f : ℝ² → ℝ} {p : ℝ²}
    (hf : ContDiffAt ℝ 2 f p) :
    IsParabolicPointAt f p ↔ ParametricSurface.gaussCurvature (graphPoint f) p = 0 := by
  have hW2 : (1 + WaveFront.partialU f p ^ 2 + WaveFront.partialV f p ^ 2) ^ 2 ≠ 0 := by
    positivity
  rw [isParabolicPointAt_iff_mem_hessianCurve hf, mem_hessianCurve_iff,
    hessianFunc_eq_gaussCurvature_mul hf, mul_eq_zero, or_iff_right hW2]

end

end Papers.arxiv_1306_3483
