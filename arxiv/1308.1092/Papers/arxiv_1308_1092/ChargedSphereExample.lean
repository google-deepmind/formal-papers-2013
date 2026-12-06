module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott T Alsid, Mario A Serna, "Unifying
   Geometrical Representations of Gauge Theory", arXiv:1308.1092 (v1),
   https://arxiv.org/abs/1308.1092, DOI: https://doi.org/10.1007/s10701-014-9841-x. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_1308_1092.Defs
public import Papers.arxiv_1308_1092.GrassmannianToKaluzaKlein
public import Papers.arxiv_1308_1092.SlicePullbackAndSO2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The Spherically Charged Shell and Funnel Embedding Across All Three Schools

Formalizes Section 5.3 of Alsid and Serna (2015), *Unifying Geometrical Representations of Gauge
Theory* (`arXiv:1308.1092v1`), under standard Lean axioms. For any static bounded potential `A_τ(σ)`
with `0 < A_τ(σ) < ω` and `A_τ'(σ) ≠ 0`, we construct the funnel immersion (Eq. (39)), compute the
exact profile derivative `h'(s) = √(1 - s²) / s`, establish the `ω`-independent induced metric
`diag((A_τ' / A_τ)², A_τ²)`, recover `A = (0, A_τ)` across the hidden-spatial-geometry,
Grassmannian, and Kaluza–Klein schools, prove hidden time dependence `∂_τ P ≠ 0`, establish
`2π / ω`-periodicity in `τ` and the continuous `ω` many-to-one degeneracy, and specialize to the
spherical Coulomb shell `A_τ(σ) = q / (4π σ)` (Eq. (40)) together with a concrete parameter witness
(`q = 4π`, `ω = 1`, `σ = 2`, `τ = 0`, `R = 1`).

## Main declarations

- `funnelProfile`, `hasDerivAt_funnelProfile`, `contDiffAt_funnelProfile`: funnel height profile
  and exact derivative `h'(s) = √(1 - s²) / s`.
- `funnelImmersion`, `funnelTetrad`, `coordTangents_funnelImmersion_zero`,
  `coordTangents_funnelImmersion_one`, `tangentMetric_funnelImmersion`,
  `tetradMetric_funnelTetrad`, `hsgConnSO2_funnel_eq`: general funnel immersion, induced metric
  `diag((A_τ' / A_τ)², A_τ²)`, and hidden-spatial-geometry `SO(2)` connection recovery.
- `funnelGrassmannianFrame`, `frameSpan_funnelGrassmannianFrame_eq_coordTangents`,
  `so2VectorPotential_funnelGrassmannianFrame`, `grassmannianConn_funnelGrassmannianFrame`,
  `matPartialDeriv_frameProjectorMat_funnel_ne_zero`, `kkInducedMetric_funnel`,
  `toLp_kkRingVec_funnel_mem_tangentPlane`: Grassmannian and Kaluza–Klein representations, hidden
  time dependence `∂_τ P ≠ 0`, and uniform `O(R²)` Kaluza–Klein metric agreement.
- `funnel_tau_periodic`, `funnel_many_to_one_omega`: `2π / ω`-periodicity in `τ` and distinct
  Grassmannian projectors and periods for distinct `0 < ω₁ < ω₂` inducing the same gauge field.
- `coulombAxisPotential`, `contDiffOn_coulombAxisPotential`, `spacetimeXTSlice`,
  `pullbackPotential_spacetimeXTSlice_coulombAxisPotential`,
  `abelianFieldStrength_coulombAxisPotential`,
  `pullbackFieldStrength_spacetimeXTSlice_coulombAxisPotential`, `chargedSphereImmersion`,
  `chargedSphereTetrad`, `chargedSphereGrassmannianFrame`, `chargedSphere_witness`: specialization
  to the spherically charged shell and unit-`ω` parameter witness.

## Source correspondence

- `FOOP-ThreeSchools.tex` (`arXiv:1308.1092v1`), Section 5.3 (Eqs. (39)–(40), lines 703–767).

## Formalization notes

Uses the repaired antisymmetric pullback sign `F_{στ} = -q / (4π σ²) = -F_{tx}` along the slice
`t(σ, τ) = τ`, `x(σ, τ) = σ` (versus `+q / (4π σ²)` in printed prose); see
`README.md` (`## Formalization Notes`) and
`Papers/arxiv_1308_1092/ErrataWitnesses.lean`.
-/

public section

open scoped Matrix ContDiff Topology
open TauCeti

namespace Papers.arxiv_1308_1092

noncomputable section

/-! ### Internal Calculus and Linear-Algebra Helpers -/

private lemma partialDeriv_coord_same {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : ℝ → F} {g' : F} (μ : Fin d) (x : Fin d → ℝ)
    (hg : HasDerivAt g g' (x μ)) :
    partialDeriv (fun y ↦ g (y μ)) μ x = g' := by
  let p : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj μ
  have h := hg.hasFDerivAt.comp x p.hasFDerivAt
  rw [show (fun y : Fin d → ℝ ↦ g (y μ)) = g ∘ p from rfl, partialDeriv_eq_of_hasFDerivAt h]
  simp [p]

private lemma partialDeriv_coord_ne {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : ℝ → F} {g' : F} {μ ν : Fin d} (hne : μ ≠ ν) (x : Fin d → ℝ)
    (hg : HasDerivAt g g' (x μ)) :
    partialDeriv (fun y ↦ g (y μ)) ν x = 0 := by
  let p : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj μ
  have h := hg.hasFDerivAt.comp x p.hasFDerivAt
  rw [show (fun y : Fin d → ℝ ↦ g (y μ)) = g ∘ p from rfl, partialDeriv_eq_of_hasFDerivAt h]
  simp [p, hne]

private lemma partialDeriv_mul_coords_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] {f₀ f₁ : ℝ → 𝕜} {f₀' f₁' : 𝕜} (x : Fin 2 → ℝ)
    (hf₀ : HasDerivAt f₀ f₀' (x 0)) (hf₁ : HasDerivAt f₁ f₁' (x 1)) :
    partialDeriv (fun y : Fin 2 → ℝ ↦ f₀ (y 0) * f₁ (y 1)) 0 x = f₀' * f₁ (x 1) := by
  let p₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hd₀ : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ f₀ (y 0)) x :=
    (hf₀.hasFDerivAt.comp x p₀.hasFDerivAt).differentiableAt
  have hd₁ : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ f₁ (y 1)) x :=
    (hf₁.hasFDerivAt.comp x p₁.hasFDerivAt).differentiableAt
  rw [partialDeriv_mul hd₀ hd₁, partialDeriv_coord_same 0 x hf₀,
    partialDeriv_coord_ne (by decide : (1 : Fin 2) ≠ 0) x hf₁]
  simp

private lemma partialDeriv_mul_coords_one {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] {f₀ f₁ : ℝ → 𝕜} {f₀' f₁' : 𝕜} (x : Fin 2 → ℝ)
    (hf₀ : HasDerivAt f₀ f₀' (x 0)) (hf₁ : HasDerivAt f₁ f₁' (x 1)) :
    partialDeriv (fun y : Fin 2 → ℝ ↦ f₀ (y 0) * f₁ (y 1)) 1 x = f₀ (x 0) * f₁' := by
  let p₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hd₀ : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ f₀ (y 0)) x :=
    (hf₀.hasFDerivAt.comp x p₀.hasFDerivAt).differentiableAt
  have hd₁ : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ f₁ (y 1)) x :=
    (hf₁.hasFDerivAt.comp x p₁.hasFDerivAt).differentiableAt
  rw [partialDeriv_mul hd₀ hd₁, partialDeriv_coord_ne (by decide : (0 : Fin 2) ≠ 1) x hf₀,
    partialDeriv_coord_same 1 x hf₁]
  simp

private lemma hasDerivAt_cos_mul (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (a * s)) (-a * Real.sin (a * t)) t := by
  have h := (Real.hasDerivAt_cos (a * t)).comp t ((hasDerivAt_id t).const_mul a)
  simpa [Function.comp_def, mul_comm] using h

private lemma hasDerivAt_sin_mul (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (a * s)) (a * Real.cos (a * t)) t := by
  have h := (Real.hasDerivAt_sin (a * t)).comp t ((hasDerivAt_id t).const_mul a)
  simpa [Function.comp_def, mul_comm] using h

private lemma partialDeriv_pi_apply {d N : ℕ} {f : (Fin d → ℝ) → (Fin N → ℝ)} {j : Fin d}
    {u : Fin d → ℝ} (hf : DifferentiableAt ℝ f u) (r : Fin N) :
    partialDeriv f j u r = partialDeriv (fun y ↦ f y r) j u := by
  let proj : (Fin N → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj r
  have hc := proj.hasFDerivAt.comp u hf.hasFDerivAt
  rw [show (fun y ↦ f y r) = proj ∘ f from rfl, partialDeriv_eq_of_hasFDerivAt hc,
    partialDeriv_def]
  rfl

private def diag2GL {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : GL (Fin 2) ℝ where
  val := Matrix.diagonal ![a, b]
  inv := Matrix.diagonal ![a⁻¹, b⁻¹]
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]

private lemma differentiableAt_deriv_of_contDiffAt {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (deriv f) x := by
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (m := 1) (by norm_num)
  have hev : ContDiffAt ℝ 1 (deriv f) x := by
    simpa [Function.comp_def, fderiv_apply_one_eq_deriv] using
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp x hfd
  exact hev.differentiableAt one_ne_zero

private lemma hsgConnSO2_congr_nhds {g₁ g₂ : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {u : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {j : Fin 2} {x : Fin 2 → ℝ}
    (hg : g₁ =ᶠ[𝓝 x] g₂) :
    hsgConnSO2 g₁ u j x = hsgConnSO2 g₂ u j x := by
  have hg_x : g₁ x = g₂ x := hg.eq_of_nhds
  have hchr : ∀ i k : Fin 2, christoffelSymbol g₁ i j k x = christoffelSymbol g₂ i j k x := by
    intro i k
    simp only [christoffelSymbol_def, hg_x]
    exact congr_arg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun m _ ↦ by
      rw [partialDeriv_congr_nhds (hg.mono fun y hy ↦ congr_fun (congr_fun hy m) k) j,
        partialDeriv_congr_nhds (hg.mono fun y hy ↦ congr_fun (congr_fun hy j) m) k,
        partialDeriv_congr_nhds (hg.mono fun y hy ↦ congr_fun (congr_fun hy j) k) m])
  simp only [hsgConnSO2_def, hg_x]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [hchr]

/-! ### 1. General Static Potential Funnel Embedding -/

/-- Height profile `h(s) = √(1 - s²) + log(s / (1 + √(1 - s²)))` of the static potential funnel
immersion on `(0, 1)`. -/
def funnelProfile (s : ℝ) : ℝ :=
  Real.sqrt (1 - s ^ 2) + Real.log (s / (1 + Real.sqrt (1 - s ^ 2)))

/-- Definitional formula for `funnelProfile`. -/
theorem funnelProfile_def (s : ℝ) :
    funnelProfile s =
      Real.sqrt (1 - s ^ 2) + Real.log (s / (1 + Real.sqrt (1 - s ^ 2))) := by
  rfl

/-- Exact derivative `h'(s) = √(1 - s²) / s` of the funnel height profile for `0 < s < 1`. -/
theorem hasDerivAt_funnelProfile {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt funnelProfile (Real.sqrt (1 - s ^ 2) / s) s := by
  have h1s2_pos : 0 < 1 - s ^ 2 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr h1s2_pos
  have hden_pos : 0 < 1 + Real.sqrt (1 - s ^ 2) := by positivity
  have hquot_pos : 0 < s / (1 + Real.sqrt (1 - s ^ 2)) := div_pos hs0 hden_pos
  have hinner : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-(2 * s)) s := by
    have hp : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_id s).fun_pow 2
    exact hp.const_sub 1
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2))
      (-s / Real.sqrt (1 - s ^ 2)) s := by
    convert hinner.sqrt h1s2_pos.ne' using 1
    ring
  have hden : HasDerivAt (fun x : ℝ ↦ 1 + Real.sqrt (1 - x ^ 2))
      (-s / Real.sqrt (1 - s ^ 2)) s :=
    hsqrt.const_add 1
  have hquot := (hasDerivAt_id' s).fun_div hden hden_pos.ne'
  have hlog := hquot.log hquot_pos.ne'
  have hsum := hsqrt.fun_add hlog
  change HasDerivAt
    (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2) + Real.log (x / (1 + Real.sqrt (1 - x ^ 2)))) _ s
  convert hsum using 1
  have hsq : Real.sqrt (1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt h1s2_pos.le
  field_simp [hs0.ne', hsqrt_pos.ne', hden_pos.ne']
  linear_combination Real.sqrt (1 - s ^ 2) * hsq

/-- Regularity `ContDiffAt ℝ n funnelProfile s` for any smoothness order `n` when `0 < s < 1`. -/
theorem contDiffAt_funnelProfile (n : ℕ∞ω) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ContDiffAt ℝ n funnelProfile s := by
  have h1s2_pos : 0 < 1 - s ^ 2 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (1 - s ^ 2) := Real.sqrt_pos.mpr h1s2_pos
  have hden_pos : 0 < 1 + Real.sqrt (1 - s ^ 2) := by positivity
  have hquot_pos : 0 < s / (1 + Real.sqrt (1 - s ^ 2)) := div_pos hs0 hden_pos
  have hsqrt : ContDiffAt ℝ n (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)) s :=
    (contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt h1s2_pos.ne'
  have hquot : ContDiffAt ℝ n (fun x : ℝ ↦ x / (1 + Real.sqrt (1 - x ^ 2))) s :=
    contDiffAt_id.div (contDiffAt_const.add hsqrt) hden_pos.ne'
  exact hsqrt.add (hquot.log hquot_pos.ne')

/-- Funnel immersion `X(σ, τ)` in `ℝ³` associated to a bounded static potential `A_τ(σ)` and
angular frequency `w > 0`. -/
def funnelImmersion (Aτ : ℝ → ℝ) (w : ℝ) (u : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![(Aτ (u 0) / w) * Real.sin (w * u 1),
    (Aτ (u 0) / w) * Real.cos (w * u 1),
    Real.sqrt (1 - (Aτ (u 0) / w) ^ 2) +
      Real.log ((Aτ (u 0) / w) / (1 + Real.sqrt (1 - (Aτ (u 0) / w) ^ 2)))]

/-- Definitional formula for `funnelImmersion`. -/
theorem funnelImmersion_def (Aτ : ℝ → ℝ) (w : ℝ) (u : Fin 2 → ℝ) :
    funnelImmersion Aτ w u =
      ![(Aτ (u 0) / w) * Real.sin (w * u 1),
        (Aτ (u 0) / w) * Real.cos (w * u 1),
        Real.sqrt (1 - (Aτ (u 0) / w) ^ 2) +
          Real.log ((Aτ (u 0) / w) / (1 + Real.sqrt (1 - (Aτ (u 0) / w) ^ 2)))] := by
  rfl

/-- Local `C^n` regularity of `funnelImmersion Aτ w` at `u` whenever `Aτ` is `C^n` at `u 0` and
`0 < Aτ (u 0) < w`. -/
theorem contDiffAt_funnelImmersion {n : ℕ∞ω} {Aτ : ℝ → ℝ} {w : ℝ} {u : Fin 2 → ℝ}
    (hA : ContDiffAt ℝ n Aτ (u 0)) (hw : 0 < w) (hA_pos : 0 < Aτ (u 0))
    (hA_lt : Aτ (u 0) < w) :
    ContDiffAt ℝ n (funnelImmersion Aτ w) u := by
  have hp0 : ContDiffAt ℝ n (fun y : Fin 2 → ℝ ↦ y 0) u :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).contDiff.contDiffAt
  have hp1 : ContDiffAt ℝ n (fun y : Fin 2 → ℝ ↦ y 1) u :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).contDiff.contDiffAt
  have hs : ContDiffAt ℝ n (fun y : Fin 2 → ℝ ↦ Aτ (y 0) / w) u := (hA.comp u hp0).div_const w
  have hθ : ContDiffAt ℝ n (fun y : Fin 2 → ℝ ↦ w * y 1) u := contDiffAt_const.mul hp1
  have hs0 : 0 < Aτ (u 0) / w := div_pos hA_pos hw
  have hs1 : Aτ (u 0) / w < 1 := (div_lt_one hw).mpr hA_lt
  have hprof : ContDiffAt ℝ n (fun y : Fin 2 → ℝ ↦ funnelProfile (Aτ (y 0) / w)) u := by
    simpa [Function.comp_def] using (contDiffAt_funnelProfile n hs0 hs1).comp u hs
  rw [contDiffAt_pi]
  intro r
  fin_cases r
  · exact hs.mul (Real.contDiff_sin.contDiffAt.comp u hθ)
  · exact hs.mul (Real.contDiff_cos.contDiffAt.comp u hθ)
  · simpa [funnelImmersion_def, funnelProfile_def] using hprof

/-- `C^∞` regularity of `funnelImmersion Aτ w` on `{ u | 0 < Aτ (u 0) ∧ Aτ (u 0) < w }`
whenever `Aτ` is `C^∞` there. -/
theorem contDiffOn_funnelImmersion {Aτ : ℝ → ℝ} {w : ℝ} (hw : 0 < w)
    (hA : ∀ σ : ℝ, 0 < Aτ σ → Aτ σ < w → ContDiffAt ℝ ∞ Aτ σ) :
    ContDiffOn ℝ ∞ (funnelImmersion Aτ w)
      { u : Fin 2 → ℝ | 0 < Aτ (u 0) ∧ Aτ (u 0) < w } := by
  intro u hu
  exact (contDiffAt_funnelImmersion (hA (u 0) hu.1 hu.2) hw hu.1 hu.2).contDiffWithinAt

/-- Diagonal 2D hidden-spatial-geometry tetrad `diag(A_τ' / A_τ, A_τ)` of the funnel embedding. -/
def funnelTetrad (Aτ : ℝ → ℝ) (u : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![deriv Aτ (u 0) / Aτ (u 0), Aτ (u 0)]

/-- Definitional formula for `funnelTetrad`. -/
theorem funnelTetrad_def (Aτ : ℝ → ℝ) (u : Fin 2 → ℝ) :
    funnelTetrad Aτ u = Matrix.diagonal ![deriv Aτ (u 0) / Aτ (u 0), Aτ (u 0)] := by
  rfl

private lemma differentiableAt_funnelImmersion {Aτ : ℝ → ℝ} {w : ℝ} {u : Fin 2 → ℝ}
    (hA : DifferentiableAt ℝ Aτ (u 0)) (hw : 0 < w) (hA_pos : 0 < Aτ (u 0))
    (hA_lt : Aτ (u 0) < w) :
    DifferentiableAt ℝ (funnelImmersion Aτ w) u := by
  have hs0 : 0 < Aτ (u 0) / w := div_pos hA_pos hw
  have hs1 : Aτ (u 0) / w < 1 := (div_lt_one hw).mpr hA_lt
  let p₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hs : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ Aτ (y 0) / w) u :=
    DifferentiableAt.comp (g := fun s ↦ Aτ s / w) (f := fun y : Fin 2 → ℝ ↦ y 0) u
      (hA.div_const w) p₀.differentiableAt
  have hθ : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ w * y 1) u :=
    (differentiableAt_const w).fun_mul p₁.differentiableAt
  have hprof : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ funnelProfile (Aτ (y 0) / w)) u :=
    DifferentiableAt.comp (g := funnelProfile) (f := fun y : Fin 2 → ℝ ↦ Aτ (y 0) / w) u
      (hasDerivAt_funnelProfile hs0 hs1).differentiableAt hs
  refine differentiableAt_pi.mpr fun r ↦ ?_
  fin_cases r
  · exact hs.fun_mul (Real.differentiableAt_sin.comp u hθ)
  · exact hs.fun_mul (Real.differentiableAt_cos.comp u hθ)
  · simpa [funnelImmersion_def, funnelProfile_def] using hprof

/-- Exact `σ`-coordinate tangent vector `t_σ = ∂_σ X` of `funnelImmersion`. -/
theorem coordTangents_funnelImmersion_zero {Aτ : ℝ → ℝ} {w : ℝ} {u : Fin 2 → ℝ}
    (hA : DifferentiableAt ℝ Aτ (u 0)) (hw : 0 < w) (hA_pos : 0 < Aτ (u 0))
    (hA_lt : Aτ (u 0) < w) :
    coordTangents (funnelImmersion Aτ w) u 0 =
      ![(deriv Aτ (u 0) / w) * Real.sin (w * u 1),
        (deriv Aτ (u 0) / w) * Real.cos (w * u 1),
        (deriv Aτ (u 0) / Aτ (u 0)) * Real.sqrt (1 - (Aτ (u 0) / w) ^ 2)] := by
  have hs_deriv : HasDerivAt (fun σ ↦ Aτ σ / w) (deriv Aτ (u 0) / w) (u 0) :=
    hA.hasDerivAt.div_const w
  have hprof_deriv : HasDerivAt (fun σ ↦ funnelProfile (Aτ σ / w))
      ((Real.sqrt (1 - (Aτ (u 0) / w) ^ 2) / (Aτ (u 0) / w)) * (deriv Aτ (u 0) / w)) (u 0) := by
    simpa [Function.comp_def] using
      (hasDerivAt_funnelProfile (div_pos hA_pos hw) ((div_lt_one hw).mpr hA_lt)).comp
        (u 0) hs_deriv
  ext r
  rw [coordTangents_def,
    partialDeriv_pi_apply (differentiableAt_funnelImmersion hA hw hA_pos hA_lt)]
  fin_cases r
  · simp only [Fin.zero_eta, Fin.isValue, funnelImmersion_def, Matrix.cons_val_zero]
    exact partialDeriv_mul_coords_zero u hs_deriv (hasDerivAt_sin_mul w (u 1))
  · simp only [Fin.mk_one, Fin.isValue, funnelImmersion_def, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    exact partialDeriv_mul_coords_zero u hs_deriv (hasDerivAt_cos_mul w (u 1))
  · simp only [Fin.reduceFinMk, funnelImmersion_def, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    change partialDeriv (fun y : Fin 2 → ℝ ↦ funnelProfile (Aτ (y 0) / w)) 0 u = _
    rw [partialDeriv_coord_same 0 u hprof_deriv]
    field_simp [hw.ne', hA_pos.ne']

/-- Exact `τ`-coordinate tangent vector `t_τ = ∂_τ X` of `funnelImmersion`. -/
theorem coordTangents_funnelImmersion_one {Aτ : ℝ → ℝ} {w : ℝ} {u : Fin 2 → ℝ}
    (hA : DifferentiableAt ℝ Aτ (u 0)) (hw : 0 < w) (hA_pos : 0 < Aτ (u 0))
    (hA_lt : Aτ (u 0) < w) :
    coordTangents (funnelImmersion Aτ w) u 1 =
      ![Aτ (u 0) * Real.cos (w * u 1), -Aτ (u 0) * Real.sin (w * u 1), 0] := by
  have hs_deriv : HasDerivAt (fun σ ↦ Aτ σ / w) (deriv Aτ (u 0) / w) (u 0) :=
    hA.hasDerivAt.div_const w
  have hprof_deriv : HasDerivAt (fun σ ↦ funnelProfile (Aτ σ / w))
      ((Real.sqrt (1 - (Aτ (u 0) / w) ^ 2) / (Aτ (u 0) / w)) * (deriv Aτ (u 0) / w)) (u 0) := by
    simpa [Function.comp_def] using
      (hasDerivAt_funnelProfile (div_pos hA_pos hw) ((div_lt_one hw).mpr hA_lt)).comp
        (u 0) hs_deriv
  ext r
  rw [coordTangents_def,
    partialDeriv_pi_apply (differentiableAt_funnelImmersion hA hw hA_pos hA_lt)]
  fin_cases r
  · simp only [Fin.zero_eta, Fin.isValue, funnelImmersion_def, Matrix.cons_val_zero]
    rw [partialDeriv_mul_coords_one u hs_deriv (hasDerivAt_sin_mul w (u 1))]
    field_simp [hw.ne']
  · simp only [Fin.mk_one, Fin.isValue, funnelImmersion_def, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [partialDeriv_mul_coords_one u hs_deriv (hasDerivAt_cos_mul w (u 1))]
    field_simp [hw.ne']
  · simp only [Fin.reduceFinMk, funnelImmersion_def, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    change partialDeriv (fun y : Fin 2 → ℝ ↦ funnelProfile (Aτ (y 0) / w)) 1 u = 0
    exact partialDeriv_coord_ne (by decide : (0 : Fin 2) ≠ 1) u hprof_deriv

/-- Exact `w`-independent induced metric `diag((A_τ'(σ) / A_τ(σ))², A_τ(σ)²)` of
`funnelImmersion Aτ w`. -/
theorem tangentMetric_funnelImmersion {Aτ : ℝ → ℝ} {w : ℝ} {u : Fin 2 → ℝ}
    (hA : DifferentiableAt ℝ Aτ (u 0)) (hw : 0 < w) (hA_pos : 0 < Aτ (u 0))
    (hA_lt : Aτ (u 0) < w) :
    tangentMetric (coordTangents (funnelImmersion Aτ w) u) =
      Matrix.diagonal ![(deriv Aτ (u 0) / Aτ (u 0)) ^ 2, Aτ (u 0) ^ 2] := by
  have h1s2_nonneg : 0 ≤ 1 - (Aτ (u 0) / w) ^ 2 := by
    have h0 : 0 ≤ Aτ (u 0) / w := (div_pos hA_pos hw).le
    have h1 : Aτ (u 0) / w ≤ 1 := ((div_lt_one hw).mpr hA_lt).le
    nlinarith
  have hsq : Real.sqrt (1 - (Aτ (u 0) / w) ^ 2) ^ 2 = 1 - (Aτ (u 0) / w) ^ 2 :=
    Real.sq_sqrt h1s2_nonneg
  ext i j
  rw [tangentMetric_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
      coordTangents_funnelImmersion_zero hA hw hA_pos hA_lt,
      coordTangents_funnelImmersion_one hA hw hA_pos hA_lt,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  · have hmul : Real.sqrt (1 - (Aτ (u 0) / w) ^ 2) * Real.sqrt (1 - (Aτ (u 0) / w) ^ 2) =
        1 - (Aτ (u 0) / w) ^ 2 := Real.mul_self_sqrt h1s2_nonneg
    calc
      (deriv Aτ (u 0) / w * Real.sin (w * u 1)) * (deriv Aτ (u 0) / w * Real.sin (w * u 1)) +
          (deriv Aτ (u 0) / w * Real.cos (w * u 1)) * (deriv Aτ (u 0) / w * Real.cos (w * u 1)) +
          (deriv Aτ (u 0) / Aτ (u 0) * Real.sqrt (1 - (Aτ (u 0) / w) ^ 2)) *
            (deriv Aτ (u 0) / Aτ (u 0) * Real.sqrt (1 - (Aτ (u 0) / w) ^ 2))
        = (deriv Aτ (u 0) / w) ^ 2 * (Real.sin (w * u 1) ^ 2 + Real.cos (w * u 1) ^ 2) +
            (deriv Aτ (u 0) / Aτ (u 0)) ^ 2 *
              (Real.sqrt (1 - (Aτ (u 0) / w) ^ 2) * Real.sqrt (1 - (Aτ (u 0) / w) ^ 2)) := by
          ring
      _ = (deriv Aτ (u 0) / w) ^ 2 * 1 +
            (deriv Aτ (u 0) / Aτ (u 0)) ^ 2 * (1 - (Aτ (u 0) / w) ^ 2) := by
          rw [Real.sin_sq_add_cos_sq, hmul]
      _ = (deriv Aτ (u 0) / Aτ (u 0)) ^ 2 := by
          field_simp [hw.ne', hA_pos.ne']
          ring
  · ring
  · ring
  · linear_combination Aτ (u 0) ^ 2 * Real.cos_sq_add_sin_sq (w * u 1)

/-- The tetrad metric of `funnelTetrad Aτ u` equals `diag((A_τ' / A_τ)², A_τ²)`, matching
`tangentMetric (coordTangents (funnelImmersion Aτ w) u)` independently of `w`. -/
theorem tetradMetric_funnelTetrad (Aτ : ℝ → ℝ) (u : Fin 2 → ℝ) :
    tetradMetric (funnelTetrad Aτ u) =
      Matrix.diagonal ![(deriv Aτ (u 0) / Aτ (u 0)) ^ 2, Aτ (u 0) ^ 2] := by
  ext i j
  rw [tetradMetric_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [funnelTetrad_def, sq]

/-- On the regular funnel locus (`A_τ` of class `C²` at `σ`, `0 < A_τ(σ) < w`, `A_τ'(σ) ≠ 0`),
the hidden-spatial-geometry `SO(2)` connection `hsgConnSO2` recovers `(0, A_τ(σ))` independently
of `w`. -/
theorem hsgConnSO2_funnel_eq {Aτ : ℝ → ℝ} {w : ℝ} {u : Fin 2 → ℝ}
    (hA : ContDiffAt ℝ 2 Aτ (u 0)) (hw : 0 < w) (hA_pos : 0 < Aτ (u 0))
    (hA_lt : Aτ (u 0) < w) (hdA : deriv Aτ (u 0) ≠ 0) :
    let g := fun y ↦ tangentMetric (coordTangents (funnelImmersion Aτ w) y)
    let utet := funnelTetrad Aτ
    hsgConnSO2 g utet 0 u = 0 ∧ hsgConnSO2 g utet 1 u = Aτ (u 0) := by
  dsimp only
  let g₀ : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun y ↦
    Matrix.diagonal ![(deriv Aτ (y 0) / Aτ (y 0)) ^ 2, Aτ (y 0) ^ 2]
  have hσ_nhds : ∀ᶠ σ in 𝓝 (u 0), ContDiffAt ℝ 2 Aτ σ ∧ 0 < Aτ σ ∧ Aτ σ < w :=
    (hA.eventually (by simp)).and ((hA.continuousAt.eventually (Ioi_mem_nhds hA_pos)).and
      (hA.continuousAt.eventually (Iio_mem_nhds hA_lt)))
  have hg_ev : (fun y ↦ tangentMetric (coordTangents (funnelImmersion Aτ w) y)) =ᶠ[𝓝 u] g₀ :=
    ((continuousAt_apply 0 u).eventually hσ_nhds).mono fun y hy ↦
      tangentMetric_funnelImmersion (hy.1.differentiableAt (by simp)) hw hy.2.1 hy.2.2
  have hf_ne : deriv Aτ (u 0) / Aτ (u 0) ≠ 0 := div_ne_zero hdA hA_pos.ne'
  have hginv : (Matrix.diagonal ![(deriv Aτ (u 0) / Aτ (u 0)) ^ 2, Aτ (u 0) ^ 2])⁻¹ =
      Matrix.diagonal ![((deriv Aτ (u 0) / Aτ (u 0)) ^ 2)⁻¹, (Aτ (u 0) ^ 2)⁻¹] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, pow_ne_zero 2 hf_ne, pow_ne_zero 2 hA_pos.ne']
  have hA_diff : DifferentiableAt ℝ Aτ (u 0) := hA.differentiableAt (by simp)
  have hquot_diff : DifferentiableAt ℝ (fun σ ↦ (deriv Aτ σ / Aτ σ) ^ 2) (u 0) :=
    ((differentiableAt_deriv_of_contDiffAt hA).div hA_diff hA_pos.ne').pow 2
  have hA2_deriv : HasDerivAt (fun σ ↦ Aτ σ ^ 2) (2 * Aτ (u 0) * deriv Aτ (u 0)) (u 0) := by
    convert hA_diff.hasDerivAt.pow 2 using 1
    ring
  have hd_g00_1 : partialDeriv (fun y : Fin 2 → ℝ ↦ (deriv Aτ (y 0) / Aτ (y 0)) ^ 2) 1 u = 0 :=
    partialDeriv_coord_ne (by decide : (0 : Fin 2) ≠ 1) u hquot_diff.hasDerivAt
  have hd_g11_0 : partialDeriv (fun y : Fin 2 → ℝ ↦ Aτ (y 0) ^ 2) 0 u =
      2 * Aτ (u 0) * deriv Aτ (u 0) :=
    partialDeriv_coord_same 0 u hA2_deriv
  have hd_g11_1 : partialDeriv (fun y : Fin 2 → ℝ ↦ Aτ (y 0) ^ 2) 1 u = 0 :=
    partialDeriv_coord_ne (by decide : (0 : Fin 2) ≠ 1) u hA2_deriv
  refine ⟨?_, ?_⟩
  · rw [hsgConnSO2_congr_nhds hg_ev]
    simp only [hsgConnSO2_def, christoffelSymbol_def, g₀, funnelTetrad_def, Fin.sum_univ_two,
      leviCivita2_self, leviCivita2_01, leviCivita2_10, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, hginv,
      Matrix.cons_val_zero, Matrix.cons_val_one, hd_g00_1, hd_g11_0, partialDeriv_const]
    ring
  · rw [hsgConnSO2_congr_nhds hg_ev]
    simp only [hsgConnSO2_def, christoffelSymbol_def, g₀, funnelTetrad_def, Fin.sum_univ_two,
      leviCivita2_self, leviCivita2_01, leviCivita2_10, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, hginv,
      Matrix.cons_val_zero, Matrix.cons_val_one, hd_g00_1, hd_g11_0, hd_g11_1,
      partialDeriv_const]
    field_simp [hA_pos.ne', hdA]
    ring

/-! ### 2. Grassmannian, Kaluza–Klein, Periodicity, and Many-to-One `ω` Family -/

/-- Orthonormal Grassmannian `2`-frame in `ℝ³` associated to the funnel embedding for `Aτ` and `w`.
On `{ u | |Aτ (u 0) / w| ≤ 1 }`, `e₀ = (s sin(wτ), s cos(wτ), √(1 - s²))` and
`e₁ = (cos(wτ), -sin(wτ), 0)` with `s = Aτ(σ) / w`; outside this locus it defaults to the
constant orthonormal frame `(e_z, e_x)`. -/
def funnelGrassmannianFrame (Aτ : ℝ → ℝ) (w : ℝ) (u : Fin 2 → ℝ) :
    finiteOrthonormalFrame ℝ 2 3 :=
  ⟨if |Aτ (u 0) / w| ≤ 1 then
      ![![(Aτ (u 0) / w) * Real.sin (w * u 1),
          (Aτ (u 0) / w) * Real.cos (w * u 1),
          Real.sqrt (1 - (Aτ (u 0) / w) ^ 2)],
        ![Real.cos (w * u 1), -Real.sin (w * u 1), 0]]
    else
      ![![0, 0, 1], ![1, 0, 0]], by
    rw [orthonormal_iff_ite]
    intro a b
    by_cases h : |Aτ (u 0) / w| ≤ 1
    · simp only [h, ↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_three]
      have hs2 : (Aτ (u 0) / w) ^ 2 ≤ 1 := by nlinarith [abs_le.mp h]
      have hsq : Real.sqrt (1 - (Aτ (u 0) / w) ^ 2) ^ 2 = 1 - (Aτ (u 0) / w) ^ 2 :=
        Real.sq_sqrt (sub_nonneg.mpr hs2)
      fin_cases a <;> fin_cases b <;> simp
      · linear_combination (Aτ (u 0) / w) ^ 2 * Real.sin_sq_add_cos_sq (w * u 1) + hsq
      · ring
      · ring
      · linear_combination Real.cos_sq_add_sin_sq (w * u 1)
    · simp only [h, ↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_three]
      fin_cases a <;> fin_cases b <;> simp⟩

/-- First basis vector `e₀` of `funnelGrassmannianFrame` when `|Aτ (u 0) / w| ≤ 1`. -/
@[simp]
theorem funnelGrassmannianFrame_zero_of_abs_le {Aτ : ℝ → ℝ} {w : ℝ} {u : Fin 2 → ℝ}
    (h : |Aτ (u 0) / w| ≤ 1) :
    (funnelGrassmannianFrame Aτ w u).1 0 =
      ![(Aτ (u 0) / w) * Real.sin (w * u 1),
        (Aτ (u 0) / w) * Real.cos (w * u 1),
        Real.sqrt (1 - (Aτ (u 0) / w) ^ 2)] := by
  dsimp only [funnelGrassmannianFrame]
  rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
  rfl

/-- Second basis vector `e₁` of `funnelGrassmannianFrame` when `|Aτ (u 0) / w| ≤ 1`. -/
@[simp]
theorem funnelGrassmannianFrame_one_of_abs_le {Aτ : ℝ → ℝ} {w : ℝ} {u : Fin 2 → ℝ}
    (h : |Aτ (u 0) / w| ≤ 1) :
    (funnelGrassmannianFrame Aτ w u).1 1 =
      ![Real.cos (w * u 1), -Real.sin (w * u 1), 0] := by
  dsimp only [funnelGrassmannianFrame]
  rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
  rfl

private lemma funnelGrassmannianFrame_abs_lt_nhds {Aτ : ℝ → ℝ} {w : ℝ} {u : Fin 2 → ℝ}
    (hA : ContinuousAt Aτ (u 0)) (hw : 0 < w) (hA_pos : 0 < Aτ (u 0))
    (hA_lt : Aτ (u 0) < w) :
    ∀ᶠ y in 𝓝 u, |Aτ (y 0) / w| < 1 := by
  have hp0 : ContinuousAt (fun y : Fin 2 → ℝ ↦ y 0) u := continuousAt_apply 0 u
  refine ((hp0.eventually (hA.eventually (Ioi_mem_nhds hA_pos))).and
    (hp0.eventually (hA.eventually (Iio_mem_nhds hA_lt)))).mono fun y hy ↦ ?_
  rw [abs_of_pos (div_pos hy.1 hw)]
  exact (div_lt_one hw).mpr hy.2

/-- Local `C^n` regularity of every component of `funnelGrassmannianFrame Aτ w` when `Aτ` is `C^n`
at `u 0` and `0 < Aτ (u 0) < w`. -/
theorem contDiffAt_funnelGrassmannianFrame {n : ℕ∞ω} {Aτ : ℝ → ℝ} {w : ℝ} {u : Fin 2 → ℝ}
    (hA : ContDiffAt ℝ n Aτ (u 0)) (hw : 0 < w) (hA_pos : 0 < Aτ (u 0))
    (hA_lt : Aτ (u 0) < w) (a : Fin 2) (r : Fin 3) :
    ContDiffAt ℝ n (fun y ↦ (funnelGrassmannianFrame Aτ w y).1 a r) u := by
  have hnhds : ∀ᶠ y in 𝓝 u, |Aτ (y 0) / w| < 1 :=
    funnelGrassmannianFrame_abs_lt_nhds hA.continuousAt hw hA_pos hA_lt
  have hp0 : ContDiffAt ℝ n (fun y : Fin 2 → ℝ ↦ y 0) u :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).contDiff.contDiffAt
  have hp1 : ContDiffAt ℝ n (fun y : Fin 2 → ℝ ↦ y 1) u :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).contDiff.contDiffAt
  have hs : ContDiffAt ℝ n (fun y : Fin 2 → ℝ ↦ Aτ (y 0) / w) u := (hA.comp u hp0).div_const w
  have hθ : ContDiffAt ℝ n (fun y : Fin 2 → ℝ ↦ w * y 1) u := contDiffAt_const.mul hp1
  have h1s2 : 1 - (Aτ (u 0) / w) ^ 2 ≠ 0 := by
    have h0 : 0 < Aτ (u 0) / w := div_pos hA_pos hw
    have h1 : Aτ (u 0) / w < 1 := (div_lt_one hw).mpr hA_lt
    nlinarith
  have hsqrt : ContDiffAt ℝ n (fun y : Fin 2 → ℝ ↦ Real.sqrt (1 - (Aτ (y 0) / w) ^ 2)) u :=
    (contDiffAt_const.sub (hs.pow 2)).sqrt h1s2
  fin_cases a <;> fin_cases r
  · exact (hs.mul (Real.contDiff_sin.contDiffAt.comp u hθ)).congr_of_eventuallyEq
      (hnhds.mono fun y hy ↦ by simp [hy.le])
  · exact (hs.mul (Real.contDiff_cos.contDiffAt.comp u hθ)).congr_of_eventuallyEq
      (hnhds.mono fun y hy ↦ by simp [hy.le])
  · exact hsqrt.congr_of_eventuallyEq (hnhds.mono fun y hy ↦ by simp [hy.le])
  · exact (Real.contDiff_cos.contDiffAt.comp u hθ).congr_of_eventuallyEq
      (hnhds.mono fun y hy ↦ by simp [hy.le])
  · exact (Real.contDiff_sin.contDiffAt.comp u hθ).neg.congr_of_eventuallyEq
      (hnhds.mono fun y hy ↦ by simp [hy.le])
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (hnhds.mono fun y hy ↦ by simp [hy.le])

private lemma differentiableAt_funnelGrassmannianFrame {Aτ : ℝ → ℝ} {w : ℝ} {u : Fin 2 → ℝ}
    (hA : DifferentiableAt ℝ Aτ (u 0)) (hw : 0 < w) (hA_pos : 0 < Aτ (u 0))
    (hA_lt : Aτ (u 0) < w) (a : Fin 2) (r : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ (funnelGrassmannianFrame Aτ w y).1 a r) u := by
  have hnhds : ∀ᶠ y in 𝓝 u, |Aτ (y 0) / w| < 1 :=
    funnelGrassmannianFrame_abs_lt_nhds hA.continuousAt hw hA_pos hA_lt
  let p₀ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p₁ : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hs : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ Aτ (y 0) / w) u :=
    DifferentiableAt.comp (g := fun s ↦ Aτ s / w) (f := fun y : Fin 2 → ℝ ↦ y 0) u
      (hA.div_const w) p₀.differentiableAt
  have hθ : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ w * y 1) u :=
    (differentiableAt_const w).fun_mul p₁.differentiableAt
  have h1s2 : 1 - (Aτ (u 0) / w) ^ 2 ≠ 0 := by
    have h0 : 0 < Aτ (u 0) / w := div_pos hA_pos hw
    have h1 : Aτ (u 0) / w < 1 := (div_lt_one hw).mpr hA_lt
    nlinarith
  have hsqrt : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ Real.sqrt (1 - (Aτ (y 0) / w) ^ 2)) u :=
    ((differentiableAt_const (1 : ℝ)).fun_sub (hs.pow 2)).sqrt h1s2
  fin_cases a <;> fin_cases r
  · exact (hs.fun_mul (Real.differentiableAt_sin.comp u hθ)).congr_of_eventuallyEq
      (hnhds.mono fun y hy ↦ by simp [hy.le])
  · exact (hs.fun_mul (Real.differentiableAt_cos.comp u hθ)).congr_of_eventuallyEq
      (hnhds.mono fun y hy ↦ by simp [hy.le])
  · exact hsqrt.congr_of_eventuallyEq (hnhds.mono fun y hy ↦ by simp [hy.le])
  · exact (Real.differentiableAt_cos.comp u hθ).congr_of_eventuallyEq
      (hnhds.mono fun y hy ↦ by simp [hy.le])
  · exact (Real.differentiableAt_sin.comp u hθ).neg.congr_of_eventuallyEq
      (hnhds.mono fun y hy ↦ by simp [hy.le])
  · exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
      (hnhds.mono fun y hy ↦ by simp [hy.le])

/-- Proportionality between `coordTangents (funnelImmersion Aτ w) u` and the orthonormal basis
vectors of `funnelGrassmannianFrame Aτ w u`, together with equality of their Grassmannian
`2`-planes when `deriv Aτ (u 0) ≠ 0`. -/
theorem frameSpan_funnelGrassmannianFrame_eq_coordTangents {Aτ : ℝ → ℝ} {w : ℝ} {u : Fin 2 → ℝ}
    (hA : DifferentiableAt ℝ Aτ (u 0)) (hw : 0 < w) (hA_pos : 0 < Aτ (u 0))
    (hA_lt : Aτ (u 0) < w) (hdA : deriv Aτ (u 0) ≠ 0) :
    coordTangents (funnelImmersion Aτ w) u 0 =
        (deriv Aτ (u 0) / Aτ (u 0)) • (funnelGrassmannianFrame Aτ w u).1 0 ∧
      coordTangents (funnelImmersion Aτ w) u 1 =
        Aτ (u 0) • (funnelGrassmannianFrame Aτ w u).1 1 ∧
      ∃ hlin : LinearIndependent ℝ (coordTangents (funnelImmersion Aτ w) u),
        finiteGrassmannian.frameSpan (funnelGrassmannianFrame Aτ w u).toFullRankFrame =
          finiteGrassmannian.frameSpan ⟨coordTangents (funnelImmersion Aτ w) u, hlin⟩ := by
  have habs : |Aτ (u 0) / w| ≤ 1 := by
    rw [abs_of_pos (div_pos hA_pos hw)]
    exact ((div_lt_one hw).mpr hA_lt).le
  have ht0 : coordTangents (funnelImmersion Aτ w) u 0 =
      (deriv Aτ (u 0) / Aτ (u 0)) • (funnelGrassmannianFrame Aτ w u).1 0 := by
    ext r
    fin_cases r <;>
      simp [coordTangents_funnelImmersion_zero hA hw hA_pos hA_lt, habs] <;>
      field_simp [hw.ne', hA_pos.ne']
  have ht1 : coordTangents (funnelImmersion Aτ w) u 1 =
      Aτ (u 0) • (funnelGrassmannianFrame Aτ w u).1 1 := by
    ext r
    fin_cases r <;>
      simp [coordTangents_funnelImmersion_one hA hw hA_pos hA_lt, habs]
  let A : GL (Fin 2) ℝ := diag2GL (div_ne_zero hdA hA_pos.ne') hA_pos.ne'
  let f : finiteFullRankFrame ℝ 2 3 := (funnelGrassmannianFrame Aτ w u).toFullRankFrame
  have hsmul : (A • f).1 = coordTangents (funnelImmersion Aτ w) u := by
    ext j r
    revert j
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [finiteFullRankFrame.coe_smul]; dsimp only
      rw [Fin.sum_univ_two, ht0]
      fin_cases r <;> simp [A, diag2GL, f, finiteOrthonormalFrame.coe_toFullRankFrame]
    · rw [finiteFullRankFrame.coe_smul]; dsimp only
      rw [Fin.sum_univ_two, ht1]
      fin_cases r <;> simp [A, diag2GL, f, finiteOrthonormalFrame.coe_toFullRankFrame]
  refine ⟨ht0, ht1, hsmul ▸ (A • f).2, ?_⟩
  have hfr : (⟨coordTangents (funnelImmersion Aτ w) u, hsmul ▸ (A • f).2⟩ :
      finiteFullRankFrame ℝ 2 3) = A • f := Subtype.ext hsmul.symm
  rw [hfr, finiteGrassmannian.frameSpan_smul]

/-- Exact `SO(2)` vector potential of `funnelGrassmannianFrame Aτ w`: `A_σ = 0` and
`A_τ = A_τ(σ)` independently of `w`. -/
theorem so2VectorPotential_funnelGrassmannianFrame {Aτ : ℝ → ℝ} {w : ℝ} {u : Fin 2 → ℝ}
    (hA : DifferentiableAt ℝ Aτ (u 0)) (hw : 0 < w) (hA_pos : 0 < Aτ (u 0))
    (hA_lt : Aτ (u 0) < w) :
    so2VectorPotential (funnelGrassmannianFrame Aτ w) 0 u = 0 ∧
      so2VectorPotential (funnelGrassmannianFrame Aτ w) 1 u = Aτ (u 0) := by
  have hd : ∀ a r, DifferentiableAt ℝ (fun y ↦ (funnelGrassmannianFrame Aτ w y).1 a r) u :=
    differentiableAt_funnelGrassmannianFrame hA hw hA_pos hA_lt
  have hnhds : ∀ᶠ y in 𝓝 u, |Aτ (y 0) / w| < 1 :=
    funnelGrassmannianFrame_abs_lt_nhds hA.continuousAt hw hA_pos hA_lt
  have habs : |Aτ (u 0) / w| ≤ 1 := by
    rw [abs_of_pos (div_pos hA_pos hw)]
    exact ((div_lt_one hw).mpr hA_lt).le
  have h00 : (fun y ↦ (funnelGrassmannianFrame Aτ w y).1 0 0) =ᶠ[𝓝 u]
      fun y ↦ (Aτ (y 0) / w) * Real.sin (w * y 1) :=
    hnhds.mono fun y hy ↦ by simp [hy.le]
  have h01 : (fun y ↦ (funnelGrassmannianFrame Aτ w y).1 0 1) =ᶠ[𝓝 u]
      fun y ↦ (Aτ (y 0) / w) * Real.cos (w * y 1) :=
    hnhds.mono fun y hy ↦ by simp [hy.le]
  have hs_deriv : HasDerivAt (fun σ ↦ Aτ σ / w) (deriv Aτ (u 0) / w) (u 0) :=
    hA.hasDerivAt.div_const w
  have hp00 : partialDeriv (fun y ↦ (funnelGrassmannianFrame Aτ w y).1 0 0) 0 u =
      (deriv Aτ (u 0) / w) * Real.sin (w * u 1) := by
    rw [partialDeriv_congr_nhds h00 0]
    exact partialDeriv_mul_coords_zero u hs_deriv (hasDerivAt_sin_mul w (u 1))
  have hp01 : partialDeriv (fun y ↦ (funnelGrassmannianFrame Aτ w y).1 0 1) 0 u =
      (deriv Aτ (u 0) / w) * Real.cos (w * u 1) := by
    rw [partialDeriv_congr_nhds h01 0]
    exact partialDeriv_mul_coords_zero u hs_deriv (hasDerivAt_cos_mul w (u 1))
  have hp10 : partialDeriv (fun y ↦ (funnelGrassmannianFrame Aτ w y).1 0 0) 1 u =
      (Aτ (u 0) / w) * (w * Real.cos (w * u 1)) := by
    rw [partialDeriv_congr_nhds h00 1]
    exact partialDeriv_mul_coords_one u hs_deriv (hasDerivAt_sin_mul w (u 1))
  have hp11 : partialDeriv (fun y ↦ (funnelGrassmannianFrame Aτ w y).1 0 1) 1 u =
      (Aτ (u 0) / w) * (-w * Real.sin (w * u 1)) := by
    rw [partialDeriv_congr_nhds h01 1]
    exact partialDeriv_mul_coords_one u hs_deriv (hasDerivAt_cos_mul w (u 1))
  have h0 : so2VectorPotential (funnelGrassmannianFrame Aτ w) 0 u = 0 := by
    rw [so2VectorPotential_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three, partialDeriv_frameVec_apply (hd 0) 0,
      partialDeriv_frameVec_apply (hd 0) 1, partialDeriv_frameVec_apply (hd 0) 2]
    simp only [frameVec_apply, Pi.star_apply, star_trivial,
      funnelGrassmannianFrame_one_of_abs_le habs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hp00, hp01]
    ring
  have h1 : so2VectorPotential (funnelGrassmannianFrame Aτ w) 1 u = Aτ (u 0) := by
    rw [so2VectorPotential_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three, partialDeriv_frameVec_apply (hd 0) 0,
      partialDeriv_frameVec_apply (hd 0) 1, partialDeriv_frameVec_apply (hd 0) 2]
    simp only [frameVec_apply, Pi.star_apply, star_trivial,
      funnelGrassmannianFrame_one_of_abs_le habs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hp10, hp11]
    have htrig : Real.cos (w * u 1) ^ 2 + Real.sin (w * u 1) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq (w * u 1)
    field_simp [hw.ne']
    linear_combination Aτ (u 0) * htrig
  exact ⟨h0, h1⟩

/-- Complexified Grassmannian gauge connection of `funnelGrassmannianFrame`: `A_σ = 0` and
`A_τ = A_τ(σ) • so2Gen = -i A_τ(σ) ε^{ab}` independently of `w`. -/
theorem grassmannianConn_funnelGrassmannianFrame {Aτ : ℝ → ℝ} {w : ℝ} {u : Fin 2 → ℝ}
    (hA : DifferentiableAt ℝ Aτ (u 0)) (hw : 0 < w) (hA_pos : 0 < Aτ (u 0))
    (hA_lt : Aτ (u 0) < w) :
    grassmannianConn (complexifyFrame ∘ funnelGrassmannianFrame Aτ w) 0 u = 0 ∧
      grassmannianConn (complexifyFrame ∘ funnelGrassmannianFrame Aτ w) 1 u =
        ((Aτ (u 0) : ℝ) : ℂ) • so2Gen := by
  have hd : ∀ a r, DifferentiableAt ℝ (fun y ↦ (funnelGrassmannianFrame Aτ w y).1 a r) u :=
    differentiableAt_funnelGrassmannianFrame hA hw hA_pos hA_lt
  have hdc : ∀ a r, DifferentiableAt ℝ
      (fun y ↦ ((complexifyFrame ∘ funnelGrassmannianFrame Aτ w) y).1 a r) u := fun a r ↦ by
    simp only [Function.comp_apply, complexifyFrame_apply]
    exact Complex.ofRealCLM.differentiableAt.comp u (hd a r)
  have hconn : ∀ μ a b,
      grassmannianConn (complexifyFrame ∘ funnelGrassmannianFrame Aτ w) μ u a b =
        Complex.I * (realFrameConn (funnelGrassmannianFrame Aτ w) μ u a b : ℂ) := by
    intro μ a b
    rw [grassmannianConn_apply, realFrameConn_apply, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct, Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [partialDeriv_frameVec_apply (hdc b) r, partialDeriv_frameVec_apply (hd b) r]
    have hcomp : partialDeriv (fun y ↦ ((funnelGrassmannianFrame Aτ w y).1 b r : ℂ)) μ u =
        ((partialDeriv (fun y ↦ (funnelGrassmannianFrame Aτ w y).1 b r) μ u : ℝ) : ℂ) := by
      have h : HasFDerivAt (fun y ↦ ((funnelGrassmannianFrame Aτ w y).1 b r : ℂ))
          (Complex.ofRealCLM.comp
            (fderiv ℝ (fun y ↦ (funnelGrassmannianFrame Aτ w y).1 b r) u)) u :=
        Complex.ofRealCLM.hasFDerivAt.comp u (hd b r).hasFDerivAt
      rw [partialDeriv_def, partialDeriv_def, h.fderiv]
      rfl
    simp only [Function.comp_apply, frameVec_apply, complexifyFrame_apply, Pi.star_apply,
      RCLike.star_def, Complex.conj_ofReal, star_trivial, Complex.ofReal_mul]
    rw [hcomp]
  have hso2 := so2VectorPotential_funnelGrassmannianFrame hA hw hA_pos hA_lt
  constructor <;> ext a b
  · rw [hconn 0 a b, Matrix.zero_apply]
    revert a b
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · rw [realFrameConn_self_eq_zero hd 0]; simp
    · have h01 : realFrameConn (funnelGrassmannianFrame Aτ w) 0 u 0 1 = 0 := by
        linarith [so2VectorPotential_eq_neg_realFrameConn (μ := 0) hd, hso2.1]
      rw [h01]; simp
    · have h10 : realFrameConn (funnelGrassmannianFrame Aτ w) 0 u 1 0 = 0 := by
        rw [realFrameConn_apply, ← so2VectorPotential_def]; exact hso2.1
      rw [h10]; simp
    · rw [realFrameConn_self_eq_zero hd 1]; simp
  · rw [hconn 1 a b, Matrix.smul_apply, smul_eq_mul, so2Gen_apply]
    revert a b
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · rw [realFrameConn_self_eq_zero hd 0]; simp
    · have h01 : realFrameConn (funnelGrassmannianFrame Aτ w) 1 u 0 1 = -Aτ (u 0) := by
        linarith [so2VectorPotential_eq_neg_realFrameConn (μ := 1) hd, hso2.2]
      rw [h01]; simp; ring
    · have h10 : realFrameConn (funnelGrassmannianFrame Aτ w) 1 u 1 0 = Aτ (u 0) := by
        rw [realFrameConn_apply, ← so2VectorPotential_def]; exact hso2.2
      rw [h10]; simp; ring
    · rw [realFrameConn_self_eq_zero hd 1]; simp

/-- Exact `(2, 2)` entry `P_{2,2} = 1 - (A_τ(σ) / w)²` of the Grassmannian projector matrix when
`|Aτ (u 0) / w| ≤ 1`. -/
theorem frameProjectorMat_funnel_two_two {Aτ : ℝ → ℝ} {w : ℝ} (hw : w ≠ 0) {u : Fin 2 → ℝ}
    (h : |Aτ (u 0) / w| ≤ 1) :
    frameProjectorMat (complexifyFrame (funnelGrassmannianFrame Aτ w u)) 2 2 =
      ((1 - (Aτ (u 0) / w) ^ 2 : ℝ) : ℂ) := by
  have _ := hw; have hs2 : (Aτ (u 0) / w) ^ 2 ≤ 1 := by nlinarith [abs_le.mp h]
  have hsq : Real.sqrt (1 - (Aτ (u 0) / w) ^ 2) ^ 2 = 1 - (Aτ (u 0) / w) ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr hs2)
  simp only [frameProjectorMat_apply, Fin.sum_univ_two, complexifyFrame_apply,
    funnelGrassmannianFrame_zero_of_abs_le h, funnelGrassmannianFrame_one_of_abs_le h,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, RCLike.star_def, Complex.conj_ofReal,
    Complex.ofReal_zero, mul_zero, add_zero]
  rw [← Complex.ofReal_mul, ← sq, hsq]

private lemma differentiableAt_funnelAmp {Aτ : ℝ → ℝ} {w : ℝ} {σ : ℝ}
    (hA : DifferentiableAt ℝ Aτ σ) (hw : 0 < w) (hA_pos : 0 < Aτ σ) (hA_lt : Aτ σ < w) :
    DifferentiableAt ℝ
      (fun r ↦ (((Aτ r / w) * Real.sqrt (1 - (Aτ r / w) ^ 2) : ℝ) : ℂ)) σ := by
  have h1s2 : 1 - (Aτ σ / w) ^ 2 ≠ 0 := by
    have h0 : 0 < Aτ σ / w := div_pos hA_pos hw
    have h1 : Aτ σ / w < 1 := (div_lt_one hw).mpr hA_lt
    nlinarith
  have hs : DifferentiableAt ℝ (fun r ↦ Aτ r / w) σ := hA.div_const w
  exact Complex.ofRealCLM.differentiableAt.comp σ
    (hs.fun_mul (((differentiableAt_const (1 : ℝ)).fun_sub (hs.pow 2)).sqrt h1s2))

/-- Exact `(0, 2)` entry `A_τ(σ) √(1 - (A_τ(σ) / w)²) cos(wτ)` of `∂_τ P`. -/
theorem matPartialDeriv_frameProjectorMat_funnel_zero_two {Aτ : ℝ → ℝ} {w : ℝ} {u : Fin 2 → ℝ}
    (hA : DifferentiableAt ℝ Aτ (u 0)) (hw : 0 < w) (hA_pos : 0 < Aτ (u 0))
    (hA_lt : Aτ (u 0) < w) :
    matPartialDeriv
        (fun y ↦ frameProjectorMat (complexifyFrame (funnelGrassmannianFrame Aτ w y))) 1 u 0 2 =
      ((Aτ (u 0) * Real.sqrt (1 - (Aτ (u 0) / w) ^ 2) * Real.cos (w * u 1) : ℝ) : ℂ) := by
  have hnhds := funnelGrassmannianFrame_abs_lt_nhds hA.continuousAt hw hA_pos hA_lt
  have hP02 :
      (fun y ↦ frameProjectorMat (complexifyFrame (funnelGrassmannianFrame Aτ w y)) 0 2) =ᶠ[𝓝 u]
        fun y ↦ (((Aτ (y 0) / w) * Real.sqrt (1 - (Aτ (y 0) / w) ^ 2) : ℝ) : ℂ) *
          ((Real.sin (w * y 1) : ℝ) : ℂ) :=
    hnhds.mono fun y hy ↦ by
      simp [hy.le]; ring
  have hf0 := differentiableAt_funnelAmp hA hw hA_pos hA_lt
  rw [matPartialDeriv_apply, partialDeriv_congr_nhds hP02 1,
    partialDeriv_mul_coords_one u hf0.hasDerivAt (hasDerivAt_sin_mul w (u 1)).ofReal_comp]
  push_cast
  field_simp [hw.ne']

/-- Exact `(1, 2)` entry `-A_τ(σ) √(1 - (A_τ(σ) / w)²) sin(wτ)` of `∂_τ P`. -/
theorem matPartialDeriv_frameProjectorMat_funnel_one_two {Aτ : ℝ → ℝ} {w : ℝ} {u : Fin 2 → ℝ}
    (hA : DifferentiableAt ℝ Aτ (u 0)) (hw : 0 < w) (hA_pos : 0 < Aτ (u 0))
    (hA_lt : Aτ (u 0) < w) :
    matPartialDeriv
        (fun y ↦ frameProjectorMat (complexifyFrame (funnelGrassmannianFrame Aτ w y))) 1 u 1 2 =
      ((-Aτ (u 0) * Real.sqrt (1 - (Aτ (u 0) / w) ^ 2) * Real.sin (w * u 1) : ℝ) : ℂ) := by
  have hnhds := funnelGrassmannianFrame_abs_lt_nhds hA.continuousAt hw hA_pos hA_lt
  have hP12 :
      (fun y ↦ frameProjectorMat (complexifyFrame (funnelGrassmannianFrame Aτ w y)) 1 2) =ᶠ[𝓝 u]
        fun y ↦ (((Aτ (y 0) / w) * Real.sqrt (1 - (Aτ (y 0) / w) ^ 2) : ℝ) : ℂ) *
          ((Real.cos (w * y 1) : ℝ) : ℂ) :=
    hnhds.mono fun y hy ↦ by
      simp [hy.le]; ring
  have hf0 := differentiableAt_funnelAmp hA hw hA_pos hA_lt
  rw [matPartialDeriv_apply, partialDeriv_congr_nhds hP12 1,
    partialDeriv_mul_coords_one u hf0.hasDerivAt (hasDerivAt_cos_mul w (u 1)).ofReal_comp]
  push_cast
  field_simp [hw.ne']

/-- Hidden time dependence of the funnel Grassmannian projector: even though `A_τ` is static,
`∂_τ P ≠ 0` everywhere on the open funnel locus `0 < A_τ(σ) < w`. -/
theorem matPartialDeriv_frameProjectorMat_funnel_ne_zero {Aτ : ℝ → ℝ} {w : ℝ} {u : Fin 2 → ℝ}
    (hA : DifferentiableAt ℝ Aτ (u 0)) (hw : 0 < w) (hA_pos : 0 < Aτ (u 0))
    (hA_lt : Aτ (u 0) < w) :
    matPartialDeriv
        (fun y ↦ frameProjectorMat (complexifyFrame (funnelGrassmannianFrame Aτ w y))) 1 u ≠ 0 := by
  intro hzero
  have h02 := congr_fun (congr_fun hzero 0) 2
  have h12 := congr_fun (congr_fun hzero 1) 2
  rw [matPartialDeriv_frameProjectorMat_funnel_zero_two hA hw hA_pos hA_lt,
    Matrix.zero_apply] at h02
  rw [matPartialDeriv_frameProjectorMat_funnel_one_two hA hw hA_pos hA_lt,
    Matrix.zero_apply] at h12
  have hc := Complex.ofReal_eq_zero.mp h02
  have hs := Complex.ofReal_eq_zero.mp h12
  have h1s2_pos : 0 < 1 - (Aτ (u 0) / w) ^ 2 := by
    have h0 : 0 < Aτ (u 0) / w := div_pos hA_pos hw
    have h1 : Aτ (u 0) / w < 1 := (div_lt_one hw).mpr hA_lt
    nlinarith
  have hamp : Aτ (u 0) * Real.sqrt (1 - (Aτ (u 0) / w) ^ 2) ≠ 0 :=
    mul_ne_zero hA_pos.ne' (Real.sqrt_pos.mpr h1s2_pos).ne'
  have hcos : Real.cos (w * u 1) = 0 :=
    (mul_eq_zero.mp hc).resolve_left hamp
  have hsin : Real.sin (w * u 1) = 0 := by
    have hs' : -(Aτ (u 0) * Real.sqrt (1 - (Aτ (u 0) / w) ^ 2)) * Real.sin (w * u 1) = 0 := by
      linarith
    exact (mul_eq_zero.mp hs').resolve_left (neg_ne_zero.mpr hamp)
  nlinarith [Real.cos_sq_add_sin_sq (w * u 1), hcos, hsin]

/-- Kaluza–Klein ring immersion of `funnelGrassmannianFrame Aτ w` on a `(σ, τ) = (spatial,
temporal)` slice: for every non-zero ring radius `R ≠ 0`, `g_{55} = 1`, `g_{σ5} = 0`,
`g_{τ5} = R A_τ(σ)`, and the induced 3D metric agrees uniformly to `O(R²)` with `kaluzaKleinMetric`
built from `![0, A_τ(σ)]` over base signature `diag(1, -1)`. -/
theorem kkInducedMetric_funnel {Aτ : ℝ → ℝ} {w : ℝ} {u : Fin 2 → ℝ}
    (hA : DifferentiableAt ℝ Aτ (u 0)) (hw : 0 < w) (hA_pos : 0 < Aτ (u 0))
    (hA_lt : Aτ (u 0) < w) :
    (∀ R : ℝ, R ≠ 0 → ∀ x5 : ℝ,
      kkSignedInducedMetric ![1, -1] (funnelGrassmannianFrame Aτ w) R (Fin.snoc u x5) 2 2 = 1 ∧
        kkSignedInducedMetric ![1, -1] (funnelGrassmannianFrame Aτ w) R (Fin.snoc u x5) 0 2 =
          0 ∧
        kkSignedInducedMetric ![1, -1] (funnelGrassmannianFrame Aτ w) R (Fin.snoc u x5) 1 2 =
          R * Aτ (u 0)) ∧
      ∃ C ≥ 0, ∀ (A B : Fin 3) (R : ℝ), R ≠ 0 → ∀ x5 : ℝ,
        |kkSignedInducedMetric ![1, -1]
              (funnelGrassmannianFrame Aτ w) R (Fin.snoc u x5) A B -
            kaluzaKleinMetric (Matrix.diagonal ![1, -1]) R ![0, Aτ (u 0)] A B| ≤
          C * R ^ 2 := by
  have hd : ∀ a : Fin 2, ∀ r : Fin 3,
      DifferentiableAt ℝ (fun y ↦ (funnelGrassmannianFrame Aτ w y).1 a r) u :=
    differentiableAt_funnelGrassmannianFrame hA hw hA_pos hA_lt
  have h2pos : (0 : ℕ) < 2 := by decide
  have hso2 := so2VectorPotential_funnelGrassmannianFrame hA hw hA_pos hA_lt
  constructor
  · intro R hR x5
    have hsnoc : (fun ν : Fin 2 ↦ (Fin.snoc u x5 : Fin 3 → ℝ) ν.castSucc) = u := by ext ν; simp
    have hd' : ∀ a : Fin 2, ∀ r : Fin 3,
        DifferentiableAt ℝ (fun y ↦ (funnelGrassmannianFrame Aτ w y).1 a r)
          (fun ν : Fin 2 ↦ (Fin.snoc u x5 : Fin 3 → ℝ) ν.castSucc) := by simpa [hsnoc] using hd
    refine ⟨?_, ?_, ?_⟩
    · exact kkSignedInducedMetric_last_last h2pos ![1, -1] hR hd'
    · rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
        show (2 : Fin 3) = Fin.last 2 from rfl,
        kkSignedInducedMetric_castSucc_last h2pos ![1, -1] hR hd', hsnoc, hso2.1, mul_zero]
    · rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl,
        show (2 : Fin 3) = Fin.last 2 from rfl,
        kkSignedInducedMetric_castSucc_last h2pos ![1, -1] hR hd', hsnoc, hso2.2]
  · have hfun : (fun j : Fin 2 ↦ so2VectorPotential (funnelGrassmannianFrame Aτ w) j u) =
        ![0, Aτ (u 0)] := by
      ext j; fin_cases j <;> simp [hso2.1, hso2.2]
    rw [← hfun]
    exact kkSignedInducedMetric_uniform_bound h2pos ![1, -1] hd

/-- Every Kaluza–Klein ring vector `kkRingVec (funnelGrassmannianFrame Aτ w u) R x5` (`R ≠ 0`)
lies in the common tangent `2`-plane shared by the funnel surface and the Grassmannian
representation. -/
theorem toLp_kkRingVec_funnel_mem_tangentPlane {Aτ : ℝ → ℝ} {w R x5 : ℝ} {u : Fin 2 → ℝ}
    (hA : DifferentiableAt ℝ Aτ (u 0)) (hw : 0 < w) (hA_pos : 0 < Aτ (u 0))
    (hA_lt : Aτ (u 0) < w) (hdA : deriv Aτ (u 0) ≠ 0) (hR : R ≠ 0) :
    ∃ hlin : LinearIndependent ℝ (coordTangents (funnelImmersion Aτ w) u),
      WithLp.toLp 2 (kkRingVec (funnelGrassmannianFrame Aτ w u) R x5) ∈
        (finiteGrassmannian.frameSpan
          ⟨coordTangents (funnelImmersion Aτ w) u, hlin⟩).toEuclidean := by
  have _ := hR; obtain ⟨_, _, hlin, hspan⟩ :=
    frameSpan_funnelGrassmannianFrame_eq_coordTangents hA hw hA_pos hA_lt hdA
  refine ⟨hlin, ?_⟩
  rw [← hspan]
  exact toLp_kkRingVec_mem_toEuclidean (funnelGrassmannianFrame Aτ w u) R x5

/-- Global `2π / w`-periodicity in `τ` across the funnel immersion, Grassmannian frame,
Grassmannian projector, and Kaluza–Klein ring vector on the open funnel locus `0 < A_τ(σ) < w`
with `R ≠ 0`. -/
theorem funnel_tau_periodic (Aτ : ℝ → ℝ) {w : ℝ} (hw : 0 < w) (σ τ R x5 : ℝ)
    (hA_pos : 0 < Aτ σ) (hA_lt : Aτ σ < w) (hR : R ≠ 0) :
    funnelImmersion Aτ w ![σ, τ + 2 * Real.pi / w] = funnelImmersion Aτ w ![σ, τ] ∧
      funnelGrassmannianFrame Aτ w ![σ, τ + 2 * Real.pi / w] =
        funnelGrassmannianFrame Aτ w ![σ, τ] ∧
      frameProjectorMat (complexifyFrame (funnelGrassmannianFrame Aτ w ![σ, τ + 2 * Real.pi / w])) =
        frameProjectorMat (complexifyFrame (funnelGrassmannianFrame Aτ w ![σ, τ])) ∧
      kkRingVec (funnelGrassmannianFrame Aτ w ![σ, τ + 2 * Real.pi / w]) R x5 =
        kkRingVec (funnelGrassmannianFrame Aτ w ![σ, τ]) R x5 := by
  have hmul : w * (τ + 2 * Real.pi / w) = w * τ + 2 * Real.pi := by field_simp [hw.ne']
  have _ := hR; have habs : |Aτ σ / w| ≤ 1 := by
    rw [abs_of_pos (div_pos hA_pos hw)]
    exact ((div_lt_one hw).mpr hA_lt).le
  have hframe : funnelGrassmannianFrame Aτ w ![σ, τ + 2 * Real.pi / w] =
      funnelGrassmannianFrame Aτ w ![σ, τ] := by
    apply Subtype.ext
    dsimp only [funnelGrassmannianFrame]
    simp only [Matrix.cons_val_zero, habs, ↓reduceIte]
    ext a r
    fin_cases a <;> fin_cases r <;> simp [hmul, Real.sin_add_two_pi, Real.cos_add_two_pi]
  refine ⟨?_, hframe, by rw [hframe], by rw [hframe]⟩
  ext r
  fin_cases r <;> simp [funnelImmersion_def, hmul, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- Many-to-one `ω`-parameter degeneracy of the funnel representation: any two frequencies
`0 < w₁ < w₂` above `A_τ(σ)` induce the exact same hidden spatial metric `g`, the exact same
`hsgConnSO2 = (0, A_τ)`, and the exact same `so2VectorPotential = (0, A_τ)`, while producing
distinct Grassmannian projectors (`P_{2,2}(w₁) ≠ P_{2,2}(w₂)`) and distinct `τ`-periods
(`2π / w₁ ≠ 2π / w₂`). -/
theorem funnel_many_to_one_omega {Aτ : ℝ → ℝ} {w₁ w₂ : ℝ} {u : Fin 2 → ℝ}
    (hw₁ : 0 < w₁) (hw₁₂ : w₁ < w₂) (hA_pos : 0 < Aτ (u 0)) (hA_lt : Aτ (u 0) < w₁)
    (hA : ContDiffAt ℝ 2 Aτ (u 0)) (hdA : deriv Aτ (u 0) ≠ 0) :
    let g₁ := fun y ↦ tangentMetric (coordTangents (funnelImmersion Aτ w₁) y)
    let g₂ := fun y ↦ tangentMetric (coordTangents (funnelImmersion Aτ w₂) y)
    let utet := funnelTetrad Aτ
    let f₁ := funnelGrassmannianFrame Aτ w₁
    let f₂ := funnelGrassmannianFrame Aτ w₂
    g₁ u = g₂ u ∧
      (∀ j : Fin 2, hsgConnSO2 g₁ utet j u = hsgConnSO2 g₂ utet j u) ∧
      hsgConnSO2 g₁ utet 0 u = 0 ∧ hsgConnSO2 g₁ utet 1 u = Aτ (u 0) ∧
      (∀ j : Fin 2, so2VectorPotential f₁ j u = so2VectorPotential f₂ j u) ∧
      so2VectorPotential f₁ 0 u = 0 ∧ so2VectorPotential f₁ 1 u = Aτ (u 0) ∧
      frameProjectorMat (complexifyFrame (f₁ u)) 2 2 =
        ((1 - (Aτ (u 0) / w₁) ^ 2 : ℝ) : ℂ) ∧
      frameProjectorMat (complexifyFrame (f₂ u)) 2 2 =
        ((1 - (Aτ (u 0) / w₂) ^ 2 : ℝ) : ℂ) ∧
      frameProjectorMat (complexifyFrame (f₁ u)) 2 2 ≠
        frameProjectorMat (complexifyFrame (f₂ u)) 2 2 ∧
      2 * Real.pi / w₁ ≠ 2 * Real.pi / w₂ := by
  have hw₂ : 0 < w₂ := lt_trans hw₁ hw₁₂
  have hA_lt₂ : Aτ (u 0) < w₂ := lt_trans hA_lt hw₁₂
  have hdiff : DifferentiableAt ℝ Aτ (u 0) := hA.differentiableAt (by simp)
  have hg₁ := tangentMetric_funnelImmersion hdiff hw₁ hA_pos hA_lt
  have hg₂ := tangentMetric_funnelImmersion hdiff hw₂ hA_pos hA_lt₂
  have hhsg₁ := hsgConnSO2_funnel_eq hA hw₁ hA_pos hA_lt hdA
  have hhsg₂ := hsgConnSO2_funnel_eq hA hw₂ hA_pos hA_lt₂ hdA
  have hso2₁ := so2VectorPotential_funnelGrassmannianFrame hdiff hw₁ hA_pos hA_lt
  have hso2₂ := so2VectorPotential_funnelGrassmannianFrame hdiff hw₂ hA_pos hA_lt₂
  have habs₁ : |Aτ (u 0) / w₁| ≤ 1 := by
    rw [abs_of_pos (div_pos hA_pos hw₁)]; exact ((div_lt_one hw₁).mpr hA_lt).le
  have habs₂ : |Aτ (u 0) / w₂| ≤ 1 := by
    rw [abs_of_pos (div_pos hA_pos hw₂)]; exact ((div_lt_one hw₂).mpr hA_lt₂).le
  have hP₁ := frameProjectorMat_funnel_two_two hw₁.ne' habs₁
  have hP₂ := frameProjectorMat_funnel_two_two hw₂.ne' habs₂
  have hP_ne : frameProjectorMat (complexifyFrame (funnelGrassmannianFrame Aτ w₁ u)) 2 2 ≠
      frameProjectorMat (complexifyFrame (funnelGrassmannianFrame Aτ w₂ u)) 2 2 := by
    rw [hP₁, hP₂]
    intro heq
    have hreal : 1 - (Aτ (u 0) / w₁) ^ 2 = 1 - (Aτ (u 0) / w₂) ^ 2 := Complex.ofReal_inj.mp heq
    have hq_lt : Aτ (u 0) / w₂ < Aτ (u 0) / w₁ := div_lt_div_of_pos_left hA_pos hw₁ hw₁₂
    have hq_pos : 0 < Aτ (u 0) / w₂ := div_pos hA_pos hw₂
    nlinarith
  have hper_ne : 2 * Real.pi / w₁ ≠ 2 * Real.pi / w₂ := by
    have hpi2 : 0 < 2 * Real.pi := by positivity
    exact ne_of_gt (div_lt_div_of_pos_left hpi2 hw₁ hw₁₂)
  refine ⟨hg₁.trans hg₂.symm, Fin.forall_fin_two.mpr ⟨?_, ?_⟩, hhsg₁.1, hhsg₁.2,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩, hso2₁.1, hso2₁.2, hP₁, hP₂, hP_ne, hper_ne⟩
  · rw [hhsg₁.1, hhsg₂.1]
  · rw [hhsg₁.2, hhsg₂.2]
  · rw [hso2₁.1, hso2₂.1]
  · rw [hso2₁.2, hso2₂.2]

/-! ### 3. Spherically Charged Shell Specialization -/

/-- Electrostatic four-potential `A = (q / (4π x), 0, 0, 0)` of a spherical charge `q` along the
positive `x`-axis. -/
def coulombAxisPotential (q : ℝ) : Fin 4 → (Fin 4 → ℝ) → ℝ :=
  ![fun x ↦ q / (4 * Real.pi * x 1), fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0]

/-- Definitional formula for `coulombAxisPotential`. -/
theorem coulombAxisPotential_def (q : ℝ) :
    coulombAxisPotential q =
      ![fun x ↦ q / (4 * Real.pi * x 1), fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0] := by
  rfl

/-- Parameterization `(σ, τ) ↦ (τ, σ, 0, 0)` of the `(x, t)` spacetime slice along the `x`-axis. -/
def spacetimeXTSlice (u : Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![u 1, u 0, 0, 0]

/-- Definitional formula for `spacetimeXTSlice`. -/
theorem spacetimeXTSlice_def (u : Fin 2 → ℝ) :
    spacetimeXTSlice u = ![u 1, u 0, 0, 0] := by
  rfl

/-- On `{ x : ℝ⁴ | 0 < x_1 }`, every component of `coulombAxisPotential q` is `C^∞` smooth. -/
theorem contDiffOn_coulombAxisPotential (q : ℝ) (μ : Fin 4) :
    ContDiffOn ℝ ∞ (coulombAxisPotential q μ) { x : Fin 4 → ℝ | 0 < x 1 } := by
  fin_cases μ
  · simp only [Fin.zero_eta, Fin.isValue, coulombAxisPotential_def, Matrix.cons_val_zero]
    refine contDiffOn_const.div (contDiffOn_const.mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ)
        (1 : Fin 4)).contDiff.contDiffOn)) ?_
    intro x hx
    exact mul_ne_zero (by positivity) (ne_of_gt hx)
  · simp only [Fin.mk_one, Fin.isValue, coulombAxisPotential_def, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    exact contDiff_const.contDiffOn
  · simp only [Fin.reduceFinMk, coulombAxisPotential_def, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    exact contDiff_const.contDiffOn
  · simp only [Fin.reduceFinMk, coulombAxisPotential_def, Matrix.cons_val_three,
      Matrix.tail_cons, Matrix.head_cons]
    exact contDiff_const.contDiffOn

/-- On the `(x, t)` spacetime slice (`σ ≠ 0`), the pulled-back potential of
`coulombAxisPotential q` is `A_σ = 0` and `A_τ = q / (4π σ)`. -/
theorem pullbackPotential_spacetimeXTSlice_coulombAxisPotential (q : ℝ) (u : Fin 2 → ℝ)
    (hu : u 0 ≠ 0) :
    pullbackPotential spacetimeXTSlice (coulombAxisPotential q) 0 u = 0 ∧
      pullbackPotential spacetimeXTSlice (coulombAxisPotential q) 1 u =
        q / (4 * Real.pi * u 0) := by
  have _ := hu; have hd0 : partialDeriv (fun z : Fin 2 → ℝ ↦ z 1) 0 u = 0 :=
    partialDeriv_coord_ne (by decide : (1 : Fin 2) ≠ 0) u (hasDerivAt_id (u 1))
  have hd1 : partialDeriv (fun z : Fin 2 → ℝ ↦ z 1) 1 u = 1 :=
    partialDeriv_coord_same 1 u (hasDerivAt_id (u 1))
  refine ⟨?_, ?_⟩ <;>
    simp [pullbackPotential_def, Fin.sum_univ_four, spacetimeXTSlice_def,
      coulombAxisPotential_def, hd0, hd1]

private lemma hasDerivAt_coulomb1D (q : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ q / (4 * Real.pi * s)) (-q / (4 * Real.pi * σ ^ 2)) σ := by
  have hden : 4 * Real.pi * σ ≠ 0 := mul_ne_zero (by positivity) hσ
  have hd : HasDerivAt (fun s : ℝ ↦ 4 * Real.pi * s) (4 * Real.pi) σ := by
    simpa using (hasDerivAt_id σ).const_mul (4 * Real.pi)
  convert (hasDerivAt_const σ q).fun_div hd hden using 1
  field_simp [Real.pi_ne_zero, hσ]
  ring

/-- Ambient radial electric field `F_{tx} = q / (4π x²)` of `coulombAxisPotential q` wherever
`x 1 ≠ 0`. -/
theorem abelianFieldStrength_coulombAxisPotential (q : ℝ) {x : Fin 4 → ℝ} (hx : x 1 ≠ 0) :
    abelianFieldStrength (coulombAxisPotential q) 0 1 x = q / (4 * Real.pi * (x 1) ^ 2) := by
  have hA0 : partialDeriv (coulombAxisPotential q 0) 1 x = -q / (4 * Real.pi * (x 1) ^ 2) := by
    change partialDeriv (fun y : Fin 4 → ℝ ↦ q / (4 * Real.pi * y 1)) 1 x = _
    exact partialDeriv_coord_same 1 x (hasDerivAt_coulomb1D q hx)
  have hA1 : coulombAxisPotential q 1 = fun _ ↦ 0 := rfl
  rw [abelianFieldStrength_def, hA1, partialDeriv_const, hA0]
  ring

/-- On the `(x, t)` slice (`σ ≠ 0`), pullback naturality holds for every `(j, l)` and yields the
repaired antisymmetric component `F_{στ} = -q / (4π σ²) = -F_{tx}` (and `F_{τσ} = +q / (4π σ²)`). -/
theorem pullbackFieldStrength_spacetimeXTSlice_coulombAxisPotential (q : ℝ) {u : Fin 2 → ℝ}
    (hu : u 0 ≠ 0) :
    (∀ j l : Fin 2,
      pullbackFieldStrength spacetimeXTSlice
          (abelianFieldStrength (coulombAxisPotential q)) j l u =
        abelianFieldStrength
          (pullbackPotential spacetimeXTSlice (coulombAxisPotential q)) j l u) ∧
      abelianFieldStrength
          (pullbackPotential spacetimeXTSlice (coulombAxisPotential q)) 0 1 u =
        -q / (4 * Real.pi * (u 0) ^ 2) ∧
      abelianFieldStrength
          (pullbackPotential spacetimeXTSlice (coulombAxisPotential q)) 0 1 u =
        -abelianFieldStrength (coulombAxisPotential q) 0 1 (spacetimeXTSlice u) := by
  have hderiv := hasDerivAt_coulomb1D q hu
  have hnhds : ∀ᶠ y : Fin 2 → ℝ in 𝓝 u, y 0 ≠ 0 :=
    (isOpen_ne.preimage (continuous_apply 0)).mem_nhds hu
  have hAslice0 : pullbackPotential spacetimeXTSlice (coulombAxisPotential q) 0 =ᶠ[𝓝 u] fun _ ↦ 0 :=
    hnhds.mono fun y hy ↦ (pullbackPotential_spacetimeXTSlice_coulombAxisPotential q y hy).1
  have hAslice1 : pullbackPotential spacetimeXTSlice (coulombAxisPotential q) 1 =ᶠ[𝓝 u]
      fun y ↦ q / (4 * Real.pi * y 0) :=
    hnhds.mono fun y hy ↦ (pullbackPotential_spacetimeXTSlice_coulombAxisPotential q y hy).2
  have hdAslice1_0 : partialDeriv
      (pullbackPotential spacetimeXTSlice (coulombAxisPotential q) 1) 0 u =
      -q / (4 * Real.pi * (u 0) ^ 2) := by
    rw [partialDeriv_congr_nhds hAslice1 0, partialDeriv_coord_same 0 u hderiv]
  have hdAslice0_1 : partialDeriv
      (pullbackPotential spacetimeXTSlice (coulombAxisPotential q) 0) 1 u = 0 := by
    rw [partialDeriv_congr_nhds hAslice0 1, partialDeriv_const]
  have haF01 : abelianFieldStrength
      (pullbackPotential spacetimeXTSlice (coulombAxisPotential q)) 0 1 u =
      -q / (4 * Real.pi * (u 0) ^ 2) := by
    rw [abelianFieldStrength_def, hdAslice1_0, hdAslice0_1, sub_zero]
  have haF10 : abelianFieldStrength
      (pullbackPotential spacetimeXTSlice (coulombAxisPotential q)) 1 0 u =
      q / (4 * Real.pi * (u 0) ^ 2) := by
    rw [abelianFieldStrength_def, hdAslice1_0, hdAslice0_1]; ring
  have hF01 : abelianFieldStrength (coulombAxisPotential q) 0 1 (spacetimeXTSlice u) =
      q / (4 * Real.pi * (u 0) ^ 2) := by
    simpa [spacetimeXTSlice_def] using
      abelianFieldStrength_coulombAxisPotential q (x := spacetimeXTSlice u)
        (by simpa [spacetimeXTSlice_def] using hu)
  have hF10 : abelianFieldStrength (coulombAxisPotential q) 1 0 (spacetimeXTSlice u) =
      -q / (4 * Real.pi * (u 0) ^ 2) := by
    have hderiv' : HasDerivAt (fun s : ℝ ↦ q / (4 * Real.pi * s))
        (-q / (4 * Real.pi * (u 0) ^ 2)) (spacetimeXTSlice u 1) := by
      simpa [spacetimeXTSlice_def] using hderiv
    have hA0 : partialDeriv (coulombAxisPotential q 0) 1 (spacetimeXTSlice u) =
        -q / (4 * Real.pi * (u 0) ^ 2) := by
      change partialDeriv (fun y : Fin 4 → ℝ ↦ q / (4 * Real.pi * y 1)) 1 (spacetimeXTSlice u) = _
      exact partialDeriv_coord_same 1 (spacetimeXTSlice u) hderiv'
    have hA1 : coulombAxisPotential q 1 = fun _ ↦ 0 := rfl
    rw [abelianFieldStrength_def, hA1, partialDeriv_const, hA0, sub_zero]
  have hdu0_0 : partialDeriv (fun z : Fin 2 → ℝ ↦ z 0) 0 u = 1 :=
    partialDeriv_coord_same 0 u (hasDerivAt_id (u 0))
  have hdu0_1 : partialDeriv (fun z : Fin 2 → ℝ ↦ z 0) 1 u = 0 :=
    partialDeriv_coord_ne (by decide : (0 : Fin 2) ≠ 1) u (hasDerivAt_id (u 0))
  have hdu1_0 : partialDeriv (fun z : Fin 2 → ℝ ↦ z 1) 0 u = 0 :=
    partialDeriv_coord_ne (by decide : (1 : Fin 2) ≠ 0) u (hasDerivAt_id (u 1))
  have hdu1_1 : partialDeriv (fun z : Fin 2 → ℝ ↦ z 1) 1 u = 1 :=
    partialDeriv_coord_same 1 u (hasDerivAt_id (u 1))
  refine ⟨Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩, haF01, by rw [haF01, hF01]; ring⟩
  · rw [pullbackFieldStrength_def, abelianFieldStrength_def, Fin.sum_univ_four]
    simp [Fin.sum_univ_four, spacetimeXTSlice_def, hdu0_0, hdu1_0, abelianFieldStrength_def]
  · rw [haF01, pullbackFieldStrength_def, Fin.sum_univ_four]
    simp [Fin.sum_univ_four, spacetimeXTSlice_def, hdu0_0, hdu0_1, hdu1_0, hdu1_1]
    simpa [spacetimeXTSlice_def] using hF10
  · rw [haF10, pullbackFieldStrength_def, Fin.sum_univ_four]
    simp [Fin.sum_univ_four, spacetimeXTSlice_def, hdu0_0, hdu0_1, hdu1_0, hdu1_1]
    simpa [spacetimeXTSlice_def] using hF01
  · rw [pullbackFieldStrength_def, abelianFieldStrength_def, Fin.sum_univ_four]
    simp [Fin.sum_univ_four, spacetimeXTSlice_def, hdu0_1, hdu1_1, abelianFieldStrength_def]

/-- Funnel immersion `X(σ, τ)` in `ℝ³` for a spherically charged shell of charge `q` and frequency
`w`. -/
def chargedSphereImmersion (q w : ℝ) (u : Fin 2 → ℝ) : Fin 3 → ℝ :=
  funnelImmersion (fun σ ↦ q / (4 * Real.pi * σ)) w u

/-- Definitional formula for `chargedSphereImmersion`. -/
theorem chargedSphereImmersion_def (q w : ℝ) (u : Fin 2 → ℝ) :
    chargedSphereImmersion q w u =
      funnelImmersion (fun σ ↦ q / (4 * Real.pi * σ)) w u := by
  rfl

/-- Explicit component formula matching the spherical-shell embedding. -/
theorem chargedSphereImmersion_eq (q w : ℝ) (u : Fin 2 → ℝ) :
    chargedSphereImmersion q w u =
      ![(q / (4 * Real.pi * w * u 0)) * Real.sin (w * u 1),
        (q / (4 * Real.pi * w * u 0)) * Real.cos (w * u 1),
        Real.sqrt (1 - (q / (4 * Real.pi * w * u 0)) ^ 2) +
          Real.log ((q / (4 * Real.pi * w * u 0)) /
            (1 + Real.sqrt (1 - (q / (4 * Real.pi * w * u 0)) ^ 2)))] := by
  have hdiv : q / (4 * Real.pi * u 0) / w = q / (4 * Real.pi * w * u 0) := by
    rw [div_div]; congr 1; ring
  rw [chargedSphereImmersion_def, funnelImmersion_def, hdiv]

/-- Diagonal 2D tetrad field `diag(-σ⁻¹, q / (4π σ))` of the charged-sphere funnel. -/
def chargedSphereTetrad (q : ℝ) (u : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  funnelTetrad (fun σ ↦ q / (4 * Real.pi * σ)) u

/-- Definitional formula for `chargedSphereTetrad`. -/
theorem chargedSphereTetrad_def (q : ℝ) (u : Fin 2 → ℝ) :
    chargedSphereTetrad q u = funnelTetrad (fun σ ↦ q / (4 * Real.pi * σ)) u := by
  rfl

/-- Orthonormal Grassmannian `2`-frame in `ℝ³` for the spherically charged shell. -/
def chargedSphereGrassmannianFrame (q w : ℝ) (u : Fin 2 → ℝ) : finiteOrthonormalFrame ℝ 2 3 :=
  funnelGrassmannianFrame (fun σ ↦ q / (4 * Real.pi * σ)) w u

/-- Definitional formula for `chargedSphereGrassmannianFrame`. -/
theorem chargedSphereGrassmannianFrame_def (q w : ℝ) (u : Fin 2 → ℝ) :
    chargedSphereGrassmannianFrame q w u =
      funnelGrassmannianFrame (fun σ ↦ q / (4 * Real.pi * σ)) w u := by
  rfl

private lemma chargedSphere_domain_hyps {q w σ : ℝ} (hq : 0 < q) (hw : 0 < w)
    (hσ : q / (4 * Real.pi * w) < σ) :
    0 < σ ∧
      0 < q / (4 * Real.pi * σ) ∧
      q / (4 * Real.pi * σ) < w ∧
      ContDiffAt ℝ ∞ (fun s : ℝ ↦ q / (4 * Real.pi * s)) σ ∧
      deriv (fun s : ℝ ↦ q / (4 * Real.pi * s)) σ = -q / (4 * Real.pi * σ ^ 2) ∧
      deriv (fun s : ℝ ↦ q / (4 * Real.pi * s)) σ ≠ 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hσ_pos : 0 < σ := lt_trans (by positivity) hσ
  have hA_pos : 0 < q / (4 * Real.pi * σ) := by positivity
  have hA_lt : q / (4 * Real.pi * σ) < w := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : q < σ * (4 * Real.pi * w) := (div_lt_iff₀ (by positivity)).mp hσ
    linarith
  have hcd : ContDiffAt ℝ ∞ (fun s : ℝ ↦ q / (4 * Real.pi * s)) σ :=
    contDiffAt_const.div (contDiffAt_const.mul contDiffAt_id) (by positivity)
  have hderiv_val : deriv (fun s : ℝ ↦ q / (4 * Real.pi * s)) σ =
      -q / (4 * Real.pi * σ ^ 2) := (hasDerivAt_coulomb1D q hσ_pos.ne').deriv
  have hderiv_ne : deriv (fun s : ℝ ↦ q / (4 * Real.pi * s)) σ ≠ 0 := by
    rw [hderiv_val]; exact div_ne_zero (neg_ne_zero.mpr hq.ne') (by positivity)
  exact ⟨hσ_pos, hA_pos, hA_lt, hcd, hderiv_val, hderiv_ne⟩

/-- On the charged-sphere funnel domain (`q > 0`, `w > 0`, `σ > q / (4π w)`), the induced metric
equals `diag(σ⁻², (q / (4π σ))²)` and matches `tetradMetric (chargedSphereTetrad q u)`. -/
theorem tangentMetric_chargedSphereImmersion {q w : ℝ} {u : Fin 2 → ℝ}
    (hq : 0 < q) (hw : 0 < w) (hσ : q / (4 * Real.pi * w) < u 0) :
    tangentMetric (coordTangents (chargedSphereImmersion q w) u) =
        Matrix.diagonal ![(u 0)⁻¹ ^ 2, (q / (4 * Real.pi * u 0)) ^ 2] ∧
      tetradMetric (chargedSphereTetrad q u) =
        Matrix.diagonal ![(u 0)⁻¹ ^ 2, (q / (4 * Real.pi * u 0)) ^ 2] := by
  obtain ⟨hσ_pos, hA_pos, hA_lt, hcd, hd_val, _⟩ := chargedSphere_domain_hyps hq hw hσ
  have hdiff : DifferentiableAt ℝ (fun s : ℝ ↦ q / (4 * Real.pi * s)) (u 0) :=
    hcd.differentiableAt (by simp)
  have hquot : deriv (fun s : ℝ ↦ q / (4 * Real.pi * s)) (u 0) / (q / (4 * Real.pi * u 0)) =
      -(u 0)⁻¹ := by
    rw [hd_val]; field_simp [Real.pi_ne_zero, hq.ne', hσ_pos.ne']
  have h1 := tangentMetric_funnelImmersion hdiff hw hA_pos hA_lt
  have h2 := tetradMetric_funnelTetrad (fun s : ℝ ↦ q / (4 * Real.pi * s)) u
  rw [hquot, neg_sq] at h1 h2
  exact ⟨h1, h2⟩

private lemma differentiableAt_spacetimeXTSlice (u : Fin 2 → ℝ) :
    DifferentiableAt ℝ spacetimeXTSlice u := by
  refine differentiableAt_pi.mpr fun μ ↦ ?_; fin_cases μ
  exacts [(differentiableAt_pi.mp differentiableAt_id) 1,
    (differentiableAt_pi.mp differentiableAt_id) 0,
    differentiableAt_const _, differentiableAt_const _]

private lemma sliceLorentzMetric_spacetimeXTSlice (u : Fin 2 → ℝ) :
    sliceLorentzMetric spacetimeXTSlice u = Matrix.diagonal ![1, -1] := by
  have hd := differentiableAt_spacetimeXTSlice u
  have h0 : partialDeriv spacetimeXTSlice 0 u = ![0, 1, 0, 0] := by
    ext μ; rw [partialDeriv_pi_apply hd μ]; fin_cases μ
    exacts [partialDeriv_coord_ne (by decide : (1 : Fin 2) ≠ 0) u (hasDerivAt_id (u 1)),
      partialDeriv_coord_same 0 u (hasDerivAt_id (u 0)),
      partialDeriv_const _ _ _, partialDeriv_const _ _ _]
  have h1 : partialDeriv spacetimeXTSlice 1 u = ![1, 0, 0, 0] := by
    ext μ; rw [partialDeriv_pi_apply hd μ]; fin_cases μ
    exacts [partialDeriv_coord_same 1 u (hasDerivAt_id (u 1)),
      partialDeriv_coord_ne (by decide : (0 : Fin 2) ≠ 1) u (hasDerivAt_id (u 0)),
      partialDeriv_const _ _ _, partialDeriv_const _ _ _]
  ext i j; rw [sliceLorentzMetric_apply]; fin_cases i <;> fin_cases j <;>
    simp [h0, h1, lorentzInner_apply, Fin.sum_univ_four, lorentzSign_def]

/-- All three geometrical schools for the spherically charged shell (`q > 0`, `w > 0`,
`σ > q / (4π w)`): `hsgConnSO2`, `so2VectorPotential`, `grassmannianConn`, matching tangent planes,
non-zero projector time derivative `∂_τ P ≠ 0`, and `xt`-slice Kaluza–Klein metric recovery +
`O(R²)` bound over base metric `diag(1, -1)`. -/
theorem chargedSphere_all_schools {q w : ℝ} {u : Fin 2 → ℝ}
    (hq : 0 < q) (hw : 0 < w) (hσ : q / (4 * Real.pi * w) < u 0) :
    let Aτ : ℝ → ℝ := fun s ↦ q / (4 * Real.pi * s)
    let g := fun y ↦ tangentMetric (coordTangents (chargedSphereImmersion q w) y)
    let utet := chargedSphereTetrad q
    let f := chargedSphereGrassmannianFrame q w
    (∀ j : Fin 2, hsgConnSO2 g utet j u =
        pullbackPotential spacetimeXTSlice (coulombAxisPotential q) j u) ∧
      (∀ j : Fin 2, so2VectorPotential f j u =
        pullbackPotential spacetimeXTSlice (coulombAxisPotential q) j u) ∧
      grassmannianConn (complexifyFrame ∘ f) 0 u = 0 ∧
      grassmannianConn (complexifyFrame ∘ f) 1 u = ((Aτ (u 0) : ℝ) : ℂ) • so2Gen ∧
      (∃ hlin : LinearIndependent ℝ (coordTangents (chargedSphereImmersion q w) u),
        finiteGrassmannian.frameSpan (f u).toFullRankFrame =
          finiteGrassmannian.frameSpan ⟨coordTangents (chargedSphereImmersion q w) u, hlin⟩) ∧
      matPartialDeriv (fun y ↦ frameProjectorMat (complexifyFrame (f y))) 1 u ≠ 0 ∧
      (∀ R : ℝ, R ≠ 0 → ∀ x5 : ℝ,
        kkSliceInducedMetric spacetimeXTSlice f R (Fin.snoc u x5) 2 2 = 1 ∧
          kkSliceInducedMetric spacetimeXTSlice f R (Fin.snoc u x5) 0 2 = 0 ∧
          kkSliceInducedMetric spacetimeXTSlice f R (Fin.snoc u x5) 1 2 = R * Aτ (u 0)) ∧
      ∃ C ≥ 0, ∀ (A B : Fin 3) (R : ℝ), R ≠ 0 → ∀ x5 : ℝ,
        |kkSliceInducedMetric spacetimeXTSlice f R (Fin.snoc u x5) A B -
            kaluzaKleinMetric (Matrix.diagonal ![1, -1]) R
              (fun j ↦ pullbackPotential spacetimeXTSlice (coulombAxisPotential q) j u) A B| ≤
          C * R ^ 2 := by
  obtain ⟨hu_pos, hA_pos, hA_lt, hcd, _, hd_ne⟩ := chargedSphere_domain_hyps hq hw hσ
  have hcd2 : ContDiffAt ℝ 2 (fun s : ℝ ↦ q / (4 * Real.pi * s)) (u 0) := hcd.of_le (by simp)
  have hdiff : DifferentiableAt ℝ (fun s : ℝ ↦ q / (4 * Real.pi * s)) (u 0) :=
    hcd.differentiableAt (by simp)
  have hhsg := hsgConnSO2_funnel_eq (w := w) (u := u) hcd2 hw hA_pos hA_lt hd_ne
  have hso2 := so2VectorPotential_funnelGrassmannianFrame hdiff hw hA_pos hA_lt
  have hgc := grassmannianConn_funnelGrassmannianFrame hdiff hw hA_pos hA_lt
  have hspan := frameSpan_funnelGrassmannianFrame_eq_coordTangents hdiff hw hA_pos hA_lt hd_ne
  have hP := matPartialDeriv_frameProjectorMat_funnel_ne_zero hdiff hw hA_pos hA_lt
  have hd_f : ∀ a : Fin 2, ∀ r : Fin 3,
      DifferentiableAt ℝ (fun y ↦ (chargedSphereGrassmannianFrame q w y).1 a r) u :=
    differentiableAt_funnelGrassmannianFrame hdiff hw hA_pos hA_lt
  have h2pos : (0 : ℕ) < 2 := by decide
  have h4pos : (0 : ℕ) < 4 := by decide
  have hpb := pullbackPotential_spacetimeXTSlice_coulombAxisPotential q u hu_pos.ne'
  have hfg : chargedSphereGrassmannianFrame q w =
      funnelGrassmannianFrame (fun s ↦ q / (4 * Real.pi * s)) w := rfl
  have hpb_vec : (fun j : Fin 2 ↦
      pullbackPotential spacetimeXTSlice (coulombAxisPotential q) j u) =
      fun j : Fin 2 ↦ so2VectorPotential (chargedSphereGrassmannianFrame q w) j u := by
    ext j; rw [hfg]; revert j
    exact Fin.forall_fin_two.mpr ⟨hpb.1.trans hso2.1.symm, hpb.2.trans hso2.2.symm⟩
  have hkk_exact : ∀ R : ℝ, R ≠ 0 → ∀ x5 : ℝ,
      kkSliceInducedMetric spacetimeXTSlice (chargedSphereGrassmannianFrame q w)
          R (Fin.snoc u x5) 2 2 = 1 ∧
        kkSliceInducedMetric spacetimeXTSlice (chargedSphereGrassmannianFrame q w)
            R (Fin.snoc u x5) 0 2 = 0 ∧
        kkSliceInducedMetric spacetimeXTSlice (chargedSphereGrassmannianFrame q w)
            R (Fin.snoc u x5) 1 2 = R * (q / (4 * Real.pi * u 0)) := by
    intro R hR x5
    have hsnoc : (fun ν : Fin 2 ↦ (Fin.snoc u x5 : Fin 3 → ℝ) ν.castSucc) = u := by ext ν; simp
    have hφ' := differentiableAt_spacetimeXTSlice
      (fun ν : Fin 2 ↦ (Fin.snoc u x5 : Fin 3 → ℝ) ν.castSucc)
    have hd' : ∀ a : Fin 2, ∀ r : Fin 3,
        DifferentiableAt ℝ (fun y ↦ (chargedSphereGrassmannianFrame q w y).1 a r)
          (fun ν : Fin 2 ↦ (Fin.snoc u x5 : Fin 3 → ℝ) ν.castSucc) := by simpa [hsnoc] using hd_f
    refine ⟨kkSliceInducedMetric_last_last h2pos h4pos hR hφ' hd', ?_, ?_⟩
    · rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
        show (2 : Fin 3) = Fin.last 2 from rfl,
        kkSliceInducedMetric_castSucc_last h2pos h4pos hR hφ' hd', hsnoc, hfg, hso2.1, mul_zero]
    · rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl,
        show (2 : Fin 3) = Fin.last 2 from rfl,
        kkSliceInducedMetric_castSucc_last h2pos h4pos hR hφ' hd', hsnoc, hfg, hso2.2]
  have hbound := kkSliceInducedMetric_uniform_bound h2pos h4pos
    (differentiableAt_spacetimeXTSlice u) (f := chargedSphereGrassmannianFrame q w) hd_f
  rw [sliceLorentzMetric_spacetimeXTSlice u, ← hpb_vec] at hbound
  refine ⟨Fin.forall_fin_two.mpr ⟨hhsg.1.trans hpb.1.symm, hhsg.2.trans hpb.2.symm⟩,
    Fin.forall_fin_two.mpr ⟨hso2.1.trans hpb.1.symm, hso2.2.trans hpb.2.symm⟩,
    hgc.1, hgc.2, hspan.2.2, hP, hkk_exact, hbound⟩

/-- Periodicity (`2π / w`) in `τ` and many-to-one `ω`-parameter degeneracy (`0 < w₁ < w₂`) for the
spherically charged shell (`q > 0`, `σ > q / (4π w₁)`). -/
theorem chargedSphere_many_to_one_omega {q w₁ w₂ : ℝ} {u : Fin 2 → ℝ}
    (hq : 0 < q) (hw₁ : 0 < w₁) (hw₁₂ : w₁ < w₂) (hσ : q / (4 * Real.pi * w₁) < u 0) :
    let g₁ := fun y ↦ tangentMetric (coordTangents (chargedSphereImmersion q w₁) y)
    let g₂ := fun y ↦ tangentMetric (coordTangents (chargedSphereImmersion q w₂) y)
    let utet := chargedSphereTetrad q
    let f₁ := chargedSphereGrassmannianFrame q w₁
    let f₂ := chargedSphereGrassmannianFrame q w₂
    g₁ u = g₂ u ∧
      (∀ j : Fin 2, hsgConnSO2 g₁ utet j u = hsgConnSO2 g₂ utet j u) ∧
      (∀ j : Fin 2, so2VectorPotential f₁ j u = so2VectorPotential f₂ j u) ∧
      frameProjectorMat (complexifyFrame (f₁ u)) 2 2 ≠
        frameProjectorMat (complexifyFrame (f₂ u)) 2 2 ∧
      2 * Real.pi / w₁ ≠ 2 * Real.pi / w₂ ∧
      (∀ σ τ R x5 : ℝ, q / (4 * Real.pi * w₁) < σ → R ≠ 0 →
        chargedSphereImmersion q w₁ ![σ, τ + 2 * Real.pi / w₁] =
          chargedSphereImmersion q w₁ ![σ, τ] ∧
        chargedSphereGrassmannianFrame q w₁ ![σ, τ + 2 * Real.pi / w₁] =
          chargedSphereGrassmannianFrame q w₁ ![σ, τ] ∧
        frameProjectorMat
            (complexifyFrame (chargedSphereGrassmannianFrame q w₁ ![σ, τ + 2 * Real.pi / w₁])) =
          frameProjectorMat (complexifyFrame (chargedSphereGrassmannianFrame q w₁ ![σ, τ])) ∧
        kkRingVec (chargedSphereGrassmannianFrame q w₁ ![σ, τ + 2 * Real.pi / w₁]) R x5 =
          kkRingVec (chargedSphereGrassmannianFrame q w₁ ![σ, τ]) R x5) := by
  obtain ⟨_, hA_pos, hA_lt, hcd, _, hd_ne⟩ := chargedSphere_domain_hyps hq hw₁ hσ
  have hcd2 : ContDiffAt ℝ 2 (fun s : ℝ ↦ q / (4 * Real.pi * s)) (u 0) := hcd.of_le (by simp)
  have hm := funnel_many_to_one_omega hw₁ hw₁₂ hA_pos hA_lt hcd2 hd_ne
  refine ⟨hm.1, hm.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2.2, ?_⟩
  intro σ τ R x5 hσ' hR
  obtain ⟨_, hA_pos', hA_lt', _, _, _⟩ := chargedSphere_domain_hyps hq hw₁ hσ'
  exact funnel_tau_periodic (fun s : ℝ ↦ q / (4 * Real.pi * s)) hw₁ σ τ R x5 hA_pos' hA_lt' hR

/-! ### 4. Concrete Spherical-Shell Parameter Witness -/

/-- Non-vacuity witness at the caption parameters `q = 4π`, `ω = 1` evaluated at `σ = 2 > 1`,
`τ = 0`, `R = 1`: verifies domain strictness, exact pullback potential `A_τ = 1 / 2`, repaired
field strength `F_{στ} = -1 / 4 = -F_{tx}`, exact induced metric `diag(1 / 4, 1 / 4)`, all three
school recoveries (`hsgConnSO2`, `so2VectorPotential`, `grassmannianConn`, `kkSliceInducedMetric`),
non-zero projector time derivative `∂_τ P_{02} = √3 / 4 ≠ 0`, and distinct `P_{22}` values (`3 / 4`
vs `15 / 16`) for `ω₁ = 1` and `ω₂ = 2`. -/
theorem chargedSphere_witness :
    let q : ℝ := 4 * Real.pi
    let w : ℝ := 1
    let u : Fin 2 → ℝ := ![2, 0]
    let g := fun y ↦ tangentMetric (coordTangents (chargedSphereImmersion q w) y)
    let utet := chargedSphereTetrad q
    let f := chargedSphereGrassmannianFrame q w
    let f₂ := chargedSphereGrassmannianFrame q 2
    0 < q ∧ 0 < w ∧ q / (4 * Real.pi * w) < u 0 ∧
      pullbackPotential spacetimeXTSlice (coulombAxisPotential q) 0 u = 0 ∧
      pullbackPotential spacetimeXTSlice (coulombAxisPotential q) 1 u = 1 / 2 ∧
      abelianFieldStrength (coulombAxisPotential q) 0 1 ![0, 2, 0, 0] = 1 / 4 ∧
      abelianFieldStrength
          (pullbackPotential spacetimeXTSlice (coulombAxisPotential q)) 0 1 u = -1 / 4 ∧
      pullbackFieldStrength spacetimeXTSlice
          (abelianFieldStrength (coulombAxisPotential q)) 0 1 u = -1 / 4 ∧
      g u = Matrix.diagonal ![1 / 4, 1 / 4] ∧
      hsgConnSO2 g utet 0 u = 0 ∧ hsgConnSO2 g utet 1 u = 1 / 2 ∧
      so2VectorPotential f 0 u = 0 ∧ so2VectorPotential f 1 u = 1 / 2 ∧
      grassmannianConn (complexifyFrame ∘ f) 1 u = ((1 / 2 : ℝ) : ℂ) • so2Gen ∧
      matPartialDeriv (fun y ↦ frameProjectorMat (complexifyFrame (f y))) 1 u 0 2 =
        ((Real.sqrt 3 / 4 : ℝ) : ℂ) ∧
      matPartialDeriv (fun y ↦ frameProjectorMat (complexifyFrame (f y))) 1 u ≠ 0 ∧
      kkSliceInducedMetric spacetimeXTSlice f 1 ![2, 0, 0] 2 2 = 1 ∧
      kkSliceInducedMetric spacetimeXTSlice f 1 ![2, 0, 0] 0 2 = 0 ∧
      kkSliceInducedMetric spacetimeXTSlice f 1 ![2, 0, 0] 1 2 = 1 / 2 ∧
      frameProjectorMat (complexifyFrame (f u)) 2 2 = ((3 / 4 : ℝ) : ℂ) ∧
      frameProjectorMat (complexifyFrame (f₂ u)) 2 2 = ((15 / 16 : ℝ) : ℂ) ∧
      frameProjectorMat (complexifyFrame (f u)) 2 2 ≠
        frameProjectorMat (complexifyFrame (f₂ u)) 2 2 := by
  dsimp only
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hq : (0 : ℝ) < 4 * Real.pi := by positivity
  have hw : (0 : ℝ) < 1 := by norm_num
  have hσ : 4 * Real.pi / (4 * Real.pi * 1) < (![2, 0] : Fin 2 → ℝ) 0 := by
    field_simp [hpi]; norm_num
  have hA_val : 4 * Real.pi / (4 * Real.pi * (![2, 0] : Fin 2 → ℝ) 0) = 1 / 2 := by
    field_simp [hpi]; norm_num
  have hA2_val : 4 * Real.pi / (4 * Real.pi * ((![2, 0] : Fin 2 → ℝ) 0) ^ 2) = 1 / 4 := by
    field_simp [hpi]; norm_num
  have hpb := pullbackPotential_spacetimeXTSlice_coulombAxisPotential (4 * Real.pi) ![2, 0]
    (by norm_num)
  have hF_4d :
      abelianFieldStrength (coulombAxisPotential (4 * Real.pi)) 0 1 ![0, 2, 0, 0] = 1 / 4 := by
    rw [abelianFieldStrength_coulombAxisPotential (4 * Real.pi) (x := ![0, 2, 0, 0]) (by norm_num)]
    field_simp [hpi]; norm_num
  have hF_2d := pullbackFieldStrength_spacetimeXTSlice_coulombAxisPotential
    (4 * Real.pi) (u := ![2, 0]) (by norm_num)
  have hg := (tangentMetric_chargedSphereImmersion hq hw hσ).1
  have hall := chargedSphere_all_schools hq hw hσ
  have hm := funnel_many_to_one_omega (Aτ := fun s ↦ 4 * Real.pi / (4 * Real.pi * s))
    (w₁ := 1) (w₂ := 2) (u := ![2, 0]) hw (by norm_num)
    (by rw [hA_val]; norm_num) (by rw [hA_val]; norm_num)
    ((chargedSphere_domain_hyps hq hw hσ).2.2.2.1.of_le (by simp))
    (chargedSphere_domain_hyps hq hw hσ).2.2.2.2.2
  have hP02 : matPartialDeriv (fun y ↦
      frameProjectorMat (complexifyFrame (chargedSphereGrassmannianFrame (4 * Real.pi) 1 y)))
      1 ![2, 0] 0 2 = ((Real.sqrt 3 / 4 : ℝ) : ℂ) := by
    have hdiff := (chargedSphere_domain_hyps hq hw hσ).2.2.2.1.differentiableAt (by simp)
    have hA_pos : 0 < 4 * Real.pi / (4 * Real.pi * (![2, 0] : Fin 2 → ℝ) 0) := by
      rw [hA_val]; norm_num
    have hA_lt : 4 * Real.pi / (4 * Real.pi * (![2, 0] : Fin 2 → ℝ) 0) < 1 := by
      rw [hA_val]; norm_num
    have hfg : chargedSphereGrassmannianFrame (4 * Real.pi) 1 =
        funnelGrassmannianFrame (fun s ↦ 4 * Real.pi / (4 * Real.pi * s)) 1 := rfl
    rw [hfg, matPartialDeriv_frameProjectorMat_funnel_zero_two hdiff hw hA_pos hA_lt]
    have hcos : Real.cos (1 * (![2, 0] : Fin 2 → ℝ) 1) = 1 := by simp
    have hsq : 1 - (4 * Real.pi / (4 * Real.pi * (![2, 0] : Fin 2 → ℝ) 0) / 1) ^ 2 = 3 / 4 := by
      rw [hA_val]; norm_num
    have hsqrt : Real.sqrt (3 / 4) = Real.sqrt 3 / 2 := by
      rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hcos, hsq, hsqrt, hA_val]; congr 1; ring
  have hsnoc : Fin.snoc (![2, 0] : Fin 2 → ℝ) (0 : ℝ) = ![2, 0, 0] := by ext i; fin_cases i <;> simp
  have hkk := hall.2.2.2.2.2.2.1 1 one_ne_zero 0; rw [hsnoc] at hkk
  refine ⟨hq, hw, hσ, hpb.1, ?_, hF_4d, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hP02,
    hall.2.2.2.2.2.1, hkk.1, hkk.2.1, ?_, ?_, ?_, ?_⟩
  · rw [hpb.2, hA_val]
  · rw [hF_2d.2.1, neg_div, hA2_val]; norm_num
  · rw [hF_2d.1 0 1, hF_2d.2.1, neg_div, hA2_val]; norm_num
  · have h00 : ((![2, 0] : Fin 2 → ℝ) 0)⁻¹ ^ 2 = 1 / 4 := by rw [Matrix.cons_val_zero]; norm_num
    have h11 : (4 * Real.pi / (4 * Real.pi * (![2, 0] : Fin 2 → ℝ) 0)) ^ 2 = 1 / 4 := by
      rw [hA_val]; norm_num
    rw [hg, h00, h11]
  · rw [hall.1 0, hpb.1]
  · rw [hall.1 1, hpb.2, hA_val]
  · rw [hall.2.1 0, hpb.1]
  · rw [hall.2.1 1, hpb.2, hA_val]
  · have hgc := hall.2.2.2.1; dsimp only at hgc; rw [hgc, hA_val]
  · have hkk2 := hkk.2.2; dsimp only at hkk2; rw [hkk2, hA_val]; norm_num
  · rw [chargedSphereGrassmannianFrame_def, hm.2.2.2.2.2.2.2.1, hA_val]; norm_num
  · rw [chargedSphereGrassmannianFrame_def, hm.2.2.2.2.2.2.2.2.1, hA_val]; norm_num
  · simp only [chargedSphereGrassmannianFrame_def]; exact hm.2.2.2.2.2.2.2.2.2.1

end

end Papers.arxiv_1308_1092
