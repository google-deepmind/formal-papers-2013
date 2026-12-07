module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott T Alsid, Mario A Serna, "Unifying
   Geometrical Representations of Gauge Theory", arXiv:1308.1092 (v3),
   https://arxiv.org/abs/1308.1092, DOI: https://doi.org/10.1007/s10701-014-9841-x. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_1308_1092.Defs
public import Papers.arxiv_1308_1092.GrassmannianToKaluzaKlein
public import Papers.arxiv_1308_1092.SlicePullbackAndSO2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The `y`-Polarized Plane Wave Across All Three Geometrical Schools

Formalizes Section 5.1 of Alsid and Serna (2015), *Unifying Geometrical Representations of Gauge
Theory* (`arXiv:1308.1092v3`), under standard Lean axioms. For the four-potential
`A_y = A₀ cos(k(x - t))` of a `y`-polarized electromagnetic plane wave propagating along `+x`, we
establish the full hidden-spatial-geometry, Grassmannian, and Kaluza–Klein representations on both
the `yt`-slice (electric component) and the `xy`-slice (magnetic component), together with hidden
time dependence of the Grassmannian projector, its North-pole limit, and the unit-parameter
(`ρ = k = A₀ = 1`) non-vacuity witness.

## Main declarations

- `linearlyPolarizedWavePotential`, `spacetimeYTSlice`, `pullbackPotential_spacetimeYTSlice_zero`,
  `pullbackPotential_spacetimeYTSlice_one`, `abelianFieldStrength_linearlyPolarizedWavePotential`,
  `pullbackFieldStrength_spacetimeYTSlice_eq`: Ambient four-potential, `yt`-slice pullback
  potential (`A_σ = A₀ cos(k(x₀ - τ))`, `A_τ = 0`), and field strength agreement.
- `sphereWaveImmersion`, `sphereWaveTetrad`, `sum_sq_sphereWaveImmersion`,
  `tangentMetric_sphereWaveImmersion`, `tetradMetric_sphereWaveTetrad`,
  `hsgConnSO2_sphereWave_eq_pullback`: Sphere immersion of radius `|ρ|`, diagonal tetrad, exact
  induced metric `diag((A₀ ρ sin(k(x₀ - τ)))², (k ρ)²)`, and exact `SO(2)` hidden-spatial-geometry
  potential recovery on the regular hemisphere locus.
- `sphereWaveGrassmannianFrame`, `frameSpan_sphereWaveGrassmannianFrame_eq_coordTangents`,
  `so2VectorPotential_sphereWaveGrassmannianFrame`,
  `grassmannianConn_sphereWaveGrassmannianFrame_zero`,
  `matPartialDeriv_frameProjectorMat_sphereWave_ne_zero`,
  `tendsto_frameProjectorMat_sphereWave_northPole`: Explicit Grassmannian `2`-frame in `ℝ³`,
  matching tangent planes, exact gauge connection `A_σ = -i A₀ cos(k(x₀ - τ)) ε^{ab}`, non-zero
  projector time derivative `∂_τ P_{22} = -k sin(2k(x₀ - τ))`, and North-pole limit
  `diag(1, 1, 0)`.
- `kkInducedMetric_sphereWave`, `toLp_kkRingVec_sphereWave_mem_tangentPlane`: Kaluza–Klein ring
  immersion, exact `(5, 5)`/`(σ, 5)`/`(τ, 5)` metric components, and uniform `O(R²)` Kaluza–Klein
  agreement.
- `spacetimeXYSlice`, `sphereXYWaveImmersion`, `sphereXYWaveTetrad`,
  `sphereXYWaveGrassmannianFrame`, `pullbackFieldStrength_spacetimeXYSlice_eq`,
  `so2VectorPotential_sphereXYWaveGrassmannianFrame`, `hsgConnSO2_sphereXYWave_eq_pullback`,
  `kkInducedMetric_sphereXYWave`: Magnetic `xy`-slice pullback (`A_σ = 0`,
  `A_τ = A₀ cos(k(σ - t₀))`, `F_{στ} = -k A₀ sin(k(σ - t₀))`) and matching sphere, Grassmannian,
  and Kaluza–Klein representations.
- `planeWave_unit_params_witness`: Concrete non-vacuity witness at `ρ = k = A₀ = 1`.

## Source correspondence

- `FOOP-ThreeSchools.tex` (`arXiv:1308.1092v3`), Section 5.1 (Eqs. (27)–(35), lines 484–619).

## Formalization notes

Uses the repaired diagonal metric/tetrad ordering `g = diag((A₀ ρ sin(k(x₀ - τ)))², (k ρ)²)`
(swapped between `dσ²` and `dτ²` in printed Eq. (30)) and the repaired `xy`-slice pullback
component assignment `A_τ = (B₀ / k) cos(k(σ - t₀))`, `A_σ = 0` (printed as `A_σ` in Eq. (34),
line 606); see `README.md` (`## Formalization Notes`) and
`Papers/arxiv_1308_1092/ErrataWitnesses.lean`.
-/

public section

open scoped Matrix ContDiff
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
  have hfn : (fun y : Fin d → ℝ ↦ g (y μ)) = g ∘ p := rfl
  rw [hfn, partialDeriv_eq_of_hasFDerivAt h]
  simp [p]

private lemma partialDeriv_coord_ne {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : ℝ → F} {g' : F} {μ ν : Fin d} (hne : μ ≠ ν) (x : Fin d → ℝ)
    (hg : HasDerivAt g g' (x μ)) :
    partialDeriv (fun y ↦ g (y μ)) ν x = 0 := by
  let p : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj μ
  have h := hg.hasFDerivAt.comp x p.hasFDerivAt
  have hfn : (fun y : Fin d → ℝ ↦ g (y μ)) = g ∘ p := rfl
  rw [hfn, partialDeriv_eq_of_hasFDerivAt h]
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

private lemma hasDerivAt_sin_sub (a b x₀ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a * Real.sin (b * (x₀ - s)))
      (-a * b * Real.cos (b * (x₀ - t))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ b * (x₀ - s)) (b * (0 - 1)) t :=
    ((hasDerivAt_const t x₀).sub (hasDerivAt_id t)).const_mul b
  have h := ((Real.hasDerivAt_sin (b * (x₀ - t))).comp t hlin).const_mul a
  dsimp only [Function.comp_def] at h; convert h using 1; ring

private lemma hasDerivAt_cos_sub (a b x₀ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a * Real.cos (b * (x₀ - s)))
      (a * b * Real.sin (b * (x₀ - t))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ b * (x₀ - s)) (b * (0 - 1)) t :=
    ((hasDerivAt_const t x₀).sub (hasDerivAt_id t)).const_mul b
  have h := ((Real.hasDerivAt_cos (b * (x₀ - t))).comp t hlin).const_mul a
  dsimp only [Function.comp_def] at h; convert h using 1; ring

private lemma hasDerivAt_sin_sub_left (a b t₀ s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ a * Real.sin (b * (r - t₀)))
      (a * b * Real.cos (b * (s - t₀))) s := by
  have hlin : HasDerivAt (fun r : ℝ ↦ b * (r - t₀)) (b * (1 - 0)) s :=
    ((hasDerivAt_id s).sub (hasDerivAt_const s t₀)).const_mul b
  have h := ((Real.hasDerivAt_sin (b * (s - t₀))).comp s hlin).const_mul a
  dsimp only [Function.comp_def] at h; convert h using 1; ring

private lemma hasDerivAt_cos_sub_left (a b t₀ s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ a * Real.cos (b * (r - t₀)))
      (-a * b * Real.sin (b * (s - t₀))) s := by
  have hlin : HasDerivAt (fun r : ℝ ↦ b * (r - t₀)) (b * (1 - 0)) s :=
    ((hasDerivAt_id s).sub (hasDerivAt_const s t₀)).const_mul b
  have h := ((Real.hasDerivAt_cos (b * (s - t₀))).comp s hlin).const_mul a
  dsimp only [Function.comp_def] at h; convert h using 1; ring

private lemma hasDerivAt_cos_mul (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (a * s)) (-a * Real.sin (a * t)) t := by
  have h := (Real.hasDerivAt_cos (a * t)).comp t ((hasDerivAt_id t).const_mul a)
  dsimp only [Function.comp_def] at h; convert h using 1; ring

private lemma hasDerivAt_sin_mul (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (a * s)) (a * Real.cos (a * t)) t := by
  have h := (Real.hasDerivAt_sin (a * t)).comp t ((hasDerivAt_id t).const_mul a)
  dsimp only [Function.comp_def] at h; convert h using 1; ring

private def diag2GL {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : GL (Fin 2) ℝ where
  val := Matrix.diagonal ![a, b]
  inv := Matrix.diagonal ![a⁻¹, b⁻¹]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]

private lemma partialDeriv_pi_apply {d N : ℕ} {f : (Fin d → ℝ) → (Fin N → ℝ)} {j : Fin d}
    {u : Fin d → ℝ} (hf : DifferentiableAt ℝ f u) (r : Fin N) :
    partialDeriv f j u r = partialDeriv (fun y ↦ f y r) j u := by
  let proj : (Fin N → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj r
  have hc := proj.hasFDerivAt.comp u hf.hasFDerivAt
  have hfn : (fun y ↦ f y r) = proj ∘ f := rfl
  rw [hfn, partialDeriv_eq_of_hasFDerivAt hc, partialDeriv_def]
  rfl

/-! ### 1. `yt`-Slice `y`-Polarized Plane Wave Potential and Field Strength -/

/-- Four-potential `A = (0, 0, A₀ cos(k(x - t)), 0)` of a `y`-polarized electromagnetic plane wave
propagating along `+x` (Eq. (27)). -/
def linearlyPolarizedWavePotential (A₀ k : ℝ) : Fin 4 → (Fin 4 → ℝ) → ℝ :=
  ![fun _ ↦ 0, fun _ ↦ 0, fun x ↦ A₀ * Real.cos (k * (x 1 - x 0)), fun _ ↦ 0]

/-- Definitional formula for `linearlyPolarizedWavePotential`. -/
theorem linearlyPolarizedWavePotential_def (A₀ k : ℝ) :
    linearlyPolarizedWavePotential A₀ k =
      ![fun _ ↦ 0, fun _ ↦ 0, fun x ↦ A₀ * Real.cos (k * (x 1 - x 0)), fun _ ↦ 0] := by rfl

/-- Parameterization `(σ, τ) ↦ (τ, x₀, σ, z₀)` of a `yt` spacetime slice (Section 5.1). -/
def spacetimeYTSlice (x₀ z₀ : ℝ) (u : Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![u 1, x₀, u 0, z₀]

/-- Definitional formula for `spacetimeYTSlice`. -/
theorem spacetimeYTSlice_def (x₀ z₀ : ℝ) (u : Fin 2 → ℝ) :
    spacetimeYTSlice x₀ z₀ u = ![u 1, x₀, u 0, z₀] := by rfl

/-- On the `yt`-slice, the `σ`-component of the pulled-back potential is
`A_σ(σ, τ) = A₀ cos(k(x₀ - τ))` (Eq. (28)). -/
theorem pullbackPotential_spacetimeYTSlice_zero (A₀ k x₀ z₀ : ℝ) (u : Fin 2 → ℝ) :
    pullbackPotential (spacetimeYTSlice x₀ z₀) (linearlyPolarizedWavePotential A₀ k) 0 u =
      A₀ * Real.cos (k * (x₀ - u 1)) := by
  rw [pullbackPotential_def, Fin.sum_univ_four]
  have hd2 : partialDeriv (fun z : Fin 2 → ℝ ↦ z 0) 0 u = 1 :=
    partialDeriv_coord_same 0 u (hasDerivAt_id (u 0))
  simp [spacetimeYTSlice_def, linearlyPolarizedWavePotential_def, hd2]

/-- On the `yt`-slice, the `τ`-component of the pulled-back potential vanishes identically:
`A_τ(σ, τ) = 0`. -/
theorem pullbackPotential_spacetimeYTSlice_one (A₀ k x₀ z₀ : ℝ) (u : Fin 2 → ℝ) :
    pullbackPotential (spacetimeYTSlice x₀ z₀) (linearlyPolarizedWavePotential A₀ k) 1 u = 0 := by
  rw [pullbackPotential_def, Fin.sum_univ_four]
  have hd2 : partialDeriv (fun z : Fin 2 → ℝ ↦ z 0) 1 u = 0 :=
    partialDeriv_coord_ne (by decide : (0 : Fin 2) ≠ 1) u (hasDerivAt_id (u 0))
  simp [spacetimeYTSlice_def, linearlyPolarizedWavePotential_def, hd2]

private lemma partialDeriv_wave_A2 (A₀ k : ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv (linearlyPolarizedWavePotential A₀ k 2) μ x =
      if μ = 0 then k * A₀ * Real.sin (k * (x 1 - x 0))
      else if μ = 1 then -k * A₀ * Real.sin (k * (x 1 - x 0))
      else 0 := by
  let p₀ : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p₁ : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let lin : (Fin 4 → ℝ) →L[ℝ] ℝ := k • (p₁ - p₀)
  have hfn : linearlyPolarizedWavePotential A₀ k 2 = (fun s : ℝ ↦ A₀ * Real.cos s) ∘ lin := by
    ext y
    simp [linearlyPolarizedWavePotential_def, lin, p₀, p₁]
  have hcos : HasDerivAt (fun s : ℝ ↦ A₀ * Real.cos s) (-A₀ * Real.sin (lin x)) (lin x) := by
    have h := (Real.hasDerivAt_cos (lin x)).const_mul A₀
    convert h using 1
    ring
  have hf := hcos.comp_hasFDerivAt x lin.hasFDerivAt
  rw [hfn, partialDeriv_eq_of_hasFDerivAt hf]
  fin_cases μ <;> simp [lin, p₀, p₁] <;> ring

/-- Exact ambient electromagnetic field strength tensor `F_{μν} = ∂_μ A_ν - ∂_ν A_μ` of
`linearlyPolarizedWavePotential A₀ k`, giving `F_{tx} = 0`, `F_{ty} = k A₀ sin(k(x - t))`,
`F_{xy} = -k A₀ sin(k(x - t))`, and `F_{yx} = k A₀ sin(k(x - t))`. -/
theorem abelianFieldStrength_linearlyPolarizedWavePotential (A₀ k : ℝ) (x : Fin 4 → ℝ) :
    abelianFieldStrength (linearlyPolarizedWavePotential A₀ k) 0 1 x = 0 ∧
      abelianFieldStrength (linearlyPolarizedWavePotential A₀ k) 0 2 x =
        k * A₀ * Real.sin (k * (x 1 - x 0)) ∧
      abelianFieldStrength (linearlyPolarizedWavePotential A₀ k) 2 0 x =
        -k * A₀ * Real.sin (k * (x 1 - x 0)) ∧
      abelianFieldStrength (linearlyPolarizedWavePotential A₀ k) 1 2 x =
        -k * A₀ * Real.sin (k * (x 1 - x 0)) ∧
      abelianFieldStrength (linearlyPolarizedWavePotential A₀ k) 2 1 x =
        k * A₀ * Real.sin (k * (x 1 - x 0)) := by
  have h0 : linearlyPolarizedWavePotential A₀ k 0 = fun _ ↦ 0 := rfl
  have h1 : linearlyPolarizedWavePotential A₀ k 1 = fun _ ↦ 0 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [abelianFieldStrength_def, h0, h1, partialDeriv_const, partialDeriv_const, sub_self]
  · rw [abelianFieldStrength_def, h0, partialDeriv_const, partialDeriv_wave_A2]; simp
  · rw [abelianFieldStrength_def, h0, partialDeriv_const, partialDeriv_wave_A2]; simp
  · rw [abelianFieldStrength_def, h1, partialDeriv_const, partialDeriv_wave_A2]; simp
  · rw [abelianFieldStrength_def, h1, partialDeriv_const, partialDeriv_wave_A2]; simp

/-- On the `yt`-slice, the pulled-back 2-form field strength agrees with the exterior derivative
`abelianFieldStrength` of the pulled-back potential for every `(j, l)`, with
`F_{στ} = -F_{τσ} = -k A₀ sin(k(x₀ - τ))` (equivalently `F_{τσ} = E₀ sin(k(x₀ - τ))` when
`E₀ = k A₀`). -/
theorem pullbackFieldStrength_spacetimeYTSlice_eq (A₀ k x₀ z₀ : ℝ) (u : Fin 2 → ℝ) :
    (∀ j l : Fin 2,
      pullbackFieldStrength (spacetimeYTSlice x₀ z₀)
          (abelianFieldStrength (linearlyPolarizedWavePotential A₀ k)) j l u =
        abelianFieldStrength
          (pullbackPotential (spacetimeYTSlice x₀ z₀) (linearlyPolarizedWavePotential A₀ k))
          j l u) ∧
      abelianFieldStrength
          (pullbackPotential (spacetimeYTSlice x₀ z₀) (linearlyPolarizedWavePotential A₀ k))
          0 1 u = -k * A₀ * Real.sin (k * (x₀ - u 1)) ∧
      abelianFieldStrength
          (pullbackPotential (spacetimeYTSlice x₀ z₀) (linearlyPolarizedWavePotential A₀ k))
          1 0 u = k * A₀ * Real.sin (k * (x₀ - u 1)) := by
  have hA0 : pullbackPotential (spacetimeYTSlice x₀ z₀) (linearlyPolarizedWavePotential A₀ k) 0 =
      fun y ↦ A₀ * Real.cos (k * (x₀ - y 1)) :=
    funext (pullbackPotential_spacetimeYTSlice_zero A₀ k x₀ z₀)
  have hA1 : pullbackPotential (spacetimeYTSlice x₀ z₀) (linearlyPolarizedWavePotential A₀ k) 1 =
      fun _ ↦ 0 :=
    funext (pullbackPotential_spacetimeYTSlice_one A₀ k x₀ z₀)
  have hdA0_1 : partialDeriv
      (pullbackPotential (spacetimeYTSlice x₀ z₀) (linearlyPolarizedWavePotential A₀ k) 0) 1 u =
      k * A₀ * Real.sin (k * (x₀ - u 1)) := by
    rw [hA0, partialDeriv_coord_same 1 u (hasDerivAt_cos_sub A₀ k x₀ (u 1))]
    ring
  have hdA0_0 : partialDeriv
      (pullbackPotential (spacetimeYTSlice x₀ z₀) (linearlyPolarizedWavePotential A₀ k) 0) 0 u =
      0 := by
    rw [hA0]
    exact partialDeriv_coord_ne (by decide : (1 : Fin 2) ≠ 0) u (hasDerivAt_cos_sub A₀ k x₀ (u 1))
  have hF01 : abelianFieldStrength
      (pullbackPotential (spacetimeYTSlice x₀ z₀) (linearlyPolarizedWavePotential A₀ k)) 0 1 u =
      -k * A₀ * Real.sin (k * (x₀ - u 1)) := by
    rw [abelianFieldStrength_def, hA1, partialDeriv_const, hdA0_1]; ring
  have hF10 : abelianFieldStrength
      (pullbackPotential (spacetimeYTSlice x₀ z₀) (linearlyPolarizedWavePotential A₀ k)) 1 0 u =
      k * A₀ * Real.sin (k * (x₀ - u 1)) := by
    rw [abelianFieldStrength_def, hA1, partialDeriv_const, hdA0_1]; ring
  have hdu0_0 : partialDeriv (fun z : Fin 2 → ℝ ↦ z 0) 0 u = 1 :=
    partialDeriv_coord_same 0 u (hasDerivAt_id (u 0))
  have hdu0_1 : partialDeriv (fun z : Fin 2 → ℝ ↦ z 0) 1 u = 0 :=
    partialDeriv_coord_ne (by decide : (0 : Fin 2) ≠ 1) u (hasDerivAt_id (u 0))
  have hdu1_0 : partialDeriv (fun z : Fin 2 → ℝ ↦ z 1) 0 u = 0 :=
    partialDeriv_coord_ne (by decide : (1 : Fin 2) ≠ 0) u (hasDerivAt_id (u 1))
  have hdu1_1 : partialDeriv (fun z : Fin 2 → ℝ ↦ z 1) 1 u = 1 :=
    partialDeriv_coord_same 1 u (hasDerivAt_id (u 1))
  refine ⟨Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩, hF01, hF10⟩
  · rw [pullbackFieldStrength_def, abelianFieldStrength_def, Fin.sum_univ_four]
    simp [Fin.sum_univ_four, spacetimeYTSlice_def, hdu0_0, hdu1_0, abelianFieldStrength_def]
  · rw [hF01, pullbackFieldStrength_def, Fin.sum_univ_four]
    simp [Fin.sum_univ_four, spacetimeYTSlice_def, hdu0_0, hdu0_1, hdu1_0, hdu1_1,
      abelianFieldStrength_linearlyPolarizedWavePotential]
  · rw [hF10, pullbackFieldStrength_def, Fin.sum_univ_four]
    simp [Fin.sum_univ_four, spacetimeYTSlice_def, hdu0_0, hdu0_1, hdu1_0, hdu1_1,
      abelianFieldStrength_linearlyPolarizedWavePotential]
  · rw [pullbackFieldStrength_def, abelianFieldStrength_def, Fin.sum_univ_four]
    simp [Fin.sum_univ_four, spacetimeYTSlice_def, hdu0_1, hdu1_1, abelianFieldStrength_def]

/-! ### 2. Hidden-Spatial-Geometry Sphere Immersion on the `yt`-Slice -/

/-- Sphere immersion `X(σ, τ)` in `ℝ³` representing the hidden spatial geometry of a `y`-polarized
plane wave on a `yt`-slice (Eq. (29)). -/
def sphereWaveImmersion (ρ A₀ k x₀ : ℝ) (u : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![ρ * Real.sin (k * (x₀ - u 1)) * Real.cos (A₀ * u 0),
    ρ * Real.sin (k * (x₀ - u 1)) * Real.sin (A₀ * u 0),
    ρ * Real.cos (k * (x₀ - u 1))]

/-- Definitional formula for `sphereWaveImmersion`. -/
theorem sphereWaveImmersion_def (ρ A₀ k x₀ : ℝ) (u : Fin 2 → ℝ) :
    sphereWaveImmersion ρ A₀ k x₀ u =
      ![ρ * Real.sin (k * (x₀ - u 1)) * Real.cos (A₀ * u 0),
        ρ * Real.sin (k * (x₀ - u 1)) * Real.sin (A₀ * u 0),
        ρ * Real.cos (k * (x₀ - u 1))] := by rfl

/-- Diagonal 2D tetrad field `diag(A₀ ρ sin(k(x₀ - τ)), k ρ)` of `sphereWaveImmersion`, repairing
the swapped diagonal entries printed in Eq. (30). -/
def sphereWaveTetrad (ρ A₀ k x₀ : ℝ) (u : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![A₀ * ρ * Real.sin (k * (x₀ - u 1)), k * ρ]

/-- Definitional formula for `sphereWaveTetrad`. -/
theorem sphereWaveTetrad_def (ρ A₀ k x₀ : ℝ) (u : Fin 2 → ℝ) :
    sphereWaveTetrad ρ A₀ k x₀ u =
      Matrix.diagonal ![A₀ * ρ * Real.sin (k * (x₀ - u 1)), k * ρ] := by rfl

/-- Every point `sphereWaveImmersion ρ A₀ k x₀ u` lies on the sphere of radius `|ρ|` in `ℝ³`. -/
theorem sum_sq_sphereWaveImmersion (ρ A₀ k x₀ : ℝ) (u : Fin 2 → ℝ) :
    (∑ r : Fin 3, (sphereWaveImmersion ρ A₀ k x₀ u r) ^ 2) = ρ ^ 2 := by
  rw [Fin.sum_univ_three]
  simp only [sphereWaveImmersion_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination
    (ρ * Real.sin (k * (x₀ - u 1))) ^ 2 * Real.cos_sq_add_sin_sq (A₀ * u 0) +
      ρ ^ 2 * Real.sin_sq_add_cos_sq (k * (x₀ - u 1))

/-- Global `C^∞` smoothness of `sphereWaveImmersion`. -/
theorem contDiff_sphereWaveImmersion (ρ A₀ k x₀ : ℝ) :
    ContDiff ℝ ∞ (sphereWaveImmersion ρ A₀ k x₀) := by
  have hθ : ContDiff ℝ ∞ (fun u : Fin 2 → ℝ ↦ k * (x₀ - u 1)) :=
    contDiff_const.mul (contDiff_const.sub
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).contDiff)
  have hφ : ContDiff ℝ ∞ (fun u : Fin 2 → ℝ ↦ A₀ * u 0) :=
    contDiff_const.mul
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).contDiff
  refine contDiff_pi.mpr fun r ↦ ?_
  fin_cases r
  · exact (contDiff_const.mul (Real.contDiff_sin.comp hθ)).mul (Real.contDiff_cos.comp hφ)
  · exact (contDiff_const.mul (Real.contDiff_sin.comp hθ)).mul (Real.contDiff_sin.comp hφ)
  · exact contDiff_const.mul (Real.contDiff_cos.comp hθ)

/-- Global `C^∞` smoothness of every matrix entry of `sphereWaveTetrad`. -/
theorem contDiff_sphereWaveTetrad (ρ A₀ k x₀ : ℝ) (a j : Fin 2) :
    ContDiff ℝ ∞ (fun u ↦ sphereWaveTetrad ρ A₀ k x₀ u a j) := by
  have hθ : ContDiff ℝ ∞ (fun u : Fin 2 → ℝ ↦ k * (x₀ - u 1)) :=
    contDiff_const.mul (contDiff_const.sub
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).contDiff)
  fin_cases a <;> fin_cases j <;> simp only [sphereWaveTetrad_def, Fin.zero_eta, Fin.mk_one,
    Fin.isValue, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, one_ne_zero,
    zero_ne_one, not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact contDiff_const.mul (Real.contDiff_sin.comp hθ)
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const

/-- Coordinate tangent vector `t_σ = ∂_σ X` of `sphereWaveImmersion`. -/
theorem coordTangents_sphereWaveImmersion_zero (ρ A₀ k x₀ : ℝ) (u : Fin 2 → ℝ) :
    coordTangents (sphereWaveImmersion ρ A₀ k x₀) u 0 =
      ![-A₀ * ρ * Real.sin (k * (x₀ - u 1)) * Real.sin (A₀ * u 0),
        A₀ * ρ * Real.sin (k * (x₀ - u 1)) * Real.cos (A₀ * u 0), 0] := by
  have hdiff : DifferentiableAt ℝ (sphereWaveImmersion ρ A₀ k x₀) u :=
    ((contDiff_sphereWaveImmersion ρ A₀ k x₀).differentiable (by simp)).differentiableAt
  ext r
  rw [coordTangents_def, partialDeriv_pi_apply hdiff]
  fin_cases r
  · simp only [Fin.zero_eta, Fin.isValue, sphereWaveImmersion_def, Matrix.cons_val_zero]
    rw [show (fun y : Fin 2 → ℝ ↦ ρ * Real.sin (k * (x₀ - y 1)) * Real.cos (A₀ * y 0)) =
      fun y ↦ Real.cos (A₀ * y 0) * (ρ * Real.sin (k * (x₀ - y 1))) from by ext y; ring,
      partialDeriv_mul_coords_zero u (hasDerivAt_cos_mul A₀ (u 0))
        (hasDerivAt_sin_sub ρ k x₀ (u 1))]
    ring
  · simp only [Fin.mk_one, Fin.isValue, sphereWaveImmersion_def, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [show (fun y : Fin 2 → ℝ ↦ ρ * Real.sin (k * (x₀ - y 1)) * Real.sin (A₀ * y 0)) =
      fun y ↦ Real.sin (A₀ * y 0) * (ρ * Real.sin (k * (x₀ - y 1))) from by ext y; ring,
      partialDeriv_mul_coords_zero u (hasDerivAt_sin_mul A₀ (u 0))
        (hasDerivAt_sin_sub ρ k x₀ (u 1))]
    ring
  · simp only [Fin.reduceFinMk, sphereWaveImmersion_def, Matrix.cons_val_two]
    exact partialDeriv_coord_ne (by decide : (1 : Fin 2) ≠ 0) u
      (hasDerivAt_cos_sub ρ k x₀ (u 1))

/-- Coordinate tangent vector `t_τ = ∂_τ X` of `sphereWaveImmersion`. -/
theorem coordTangents_sphereWaveImmersion_one (ρ A₀ k x₀ : ℝ) (u : Fin 2 → ℝ) :
    coordTangents (sphereWaveImmersion ρ A₀ k x₀) u 1 =
      ![-k * ρ * Real.cos (k * (x₀ - u 1)) * Real.cos (A₀ * u 0),
        -k * ρ * Real.cos (k * (x₀ - u 1)) * Real.sin (A₀ * u 0),
        k * ρ * Real.sin (k * (x₀ - u 1))] := by
  have hdiff : DifferentiableAt ℝ (sphereWaveImmersion ρ A₀ k x₀) u :=
    ((contDiff_sphereWaveImmersion ρ A₀ k x₀).differentiable (by simp)).differentiableAt
  ext r
  rw [coordTangents_def, partialDeriv_pi_apply hdiff]
  fin_cases r
  · simp only [Fin.zero_eta, Fin.isValue, sphereWaveImmersion_def, Matrix.cons_val_zero]
    rw [show (fun y : Fin 2 → ℝ ↦ ρ * Real.sin (k * (x₀ - y 1)) * Real.cos (A₀ * y 0)) =
      fun y ↦ Real.cos (A₀ * y 0) * (ρ * Real.sin (k * (x₀ - y 1))) from by ext y; ring,
      partialDeriv_mul_coords_one u (hasDerivAt_cos_mul A₀ (u 0))
        (hasDerivAt_sin_sub ρ k x₀ (u 1))]
    ring
  · simp only [Fin.mk_one, Fin.isValue, sphereWaveImmersion_def, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [show (fun y : Fin 2 → ℝ ↦ ρ * Real.sin (k * (x₀ - y 1)) * Real.sin (A₀ * y 0)) =
      fun y ↦ Real.sin (A₀ * y 0) * (ρ * Real.sin (k * (x₀ - y 1))) from by ext y; ring,
      partialDeriv_mul_coords_one u (hasDerivAt_sin_mul A₀ (u 0))
        (hasDerivAt_sin_sub ρ k x₀ (u 1))]
    ring
  · simp only [Fin.reduceFinMk, sphereWaveImmersion_def, Matrix.cons_val_two]
    change partialDeriv (fun y : Fin 2 → ℝ ↦ ρ * Real.cos (k * (x₀ - y 1))) 1 u = _
    rw [partialDeriv_coord_same 1 u (hasDerivAt_cos_sub ρ k x₀ (u 1))]
    dsimp [Matrix.vecHead, Matrix.vecTail]
    ring

/-- Exact induced Riemannian metric of `sphereWaveImmersion`:
`g = diag((A₀ ρ sin(k(x₀ - τ)))², (k ρ)²)`, with `dσ²` and `dτ²` diagonal entries in the repaired
order relative to printed Eq. (30). -/
theorem tangentMetric_sphereWaveImmersion (ρ A₀ k x₀ : ℝ) (u : Fin 2 → ℝ) :
    tangentMetric (coordTangents (sphereWaveImmersion ρ A₀ k x₀) u) =
      Matrix.diagonal ![(A₀ * ρ * Real.sin (k * (x₀ - u 1))) ^ 2, (k * ρ) ^ 2] := by
  ext i j
  rw [tangentMetric_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
      coordTangents_sphereWaveImmersion_zero, coordTangents_sphereWaveImmersion_one,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  · linear_combination (A₀ * ρ * Real.sin (k * (x₀ - u 1))) ^ 2 *
      Real.sin_sq_add_cos_sq (A₀ * u 0)
  · ring
  · ring
  · linear_combination (k * ρ * Real.cos (k * (x₀ - u 1))) ^ 2 *
        Real.cos_sq_add_sin_sq (A₀ * u 0) +
      (k * ρ) ^ 2 * Real.cos_sq_add_sin_sq (k * (x₀ - u 1))

/-- The tetrad metric of `sphereWaveTetrad` matches `tangentMetric` of `sphereWaveImmersion`
identically. -/
theorem tetradMetric_sphereWaveTetrad (ρ A₀ k x₀ : ℝ) (u : Fin 2 → ℝ) :
    tetradMetric (sphereWaveTetrad ρ A₀ k x₀ u) =
      tangentMetric (coordTangents (sphereWaveImmersion ρ A₀ k x₀) u) := by
  rw [tangentMetric_sphereWaveImmersion]
  ext i j
  rw [tetradMetric_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [sphereWaveTetrad_def, sq]

/-- On the regular hemisphere locus (`ρ ≠ 0`, `A₀ ≠ 0`, `k ≠ 0`, `sin(k(x₀ - τ)) ≠ 0`), the
hidden-spatial-geometry `SO(2)` connection `hsgConnSO2` of `sphereWaveImmersion` and
`sphereWaveTetrad` recovers the pulled-back `yt`-slice plane-wave potential identically:
`A_σ = A₀ cos(k(x₀ - τ))` and `A_τ = 0`. -/
theorem hsgConnSO2_sphereWave_eq_pullback (ρ A₀ k x₀ z₀ : ℝ) (u : Fin 2 → ℝ)
    (hρ : ρ ≠ 0) (hA₀ : A₀ ≠ 0) (hk : k ≠ 0) (hsin : Real.sin (k * (x₀ - u 1)) ≠ 0) :
    let g := fun y ↦ tangentMetric (coordTangents (sphereWaveImmersion ρ A₀ k x₀) y)
    let utet := sphereWaveTetrad ρ A₀ k x₀
    hsgConnSO2 g utet 0 u = A₀ * Real.cos (k * (x₀ - u 1)) ∧
      hsgConnSO2 g utet 1 u = 0 ∧
      ∀ j : Fin 2, hsgConnSO2 g utet j u =
        pullbackPotential (spacetimeYTSlice x₀ z₀) (linearlyPolarizedWavePotential A₀ k) j u := by
  let g := fun y ↦ tangentMetric (coordTangents (sphereWaveImmersion ρ A₀ k x₀) y)
  let utet := sphereWaveTetrad ρ A₀ k x₀
  have hg_eq : g = fun y ↦
      Matrix.diagonal ![(A₀ * ρ * Real.sin (k * (x₀ - y 1))) ^ 2, (k * ρ) ^ 2] :=
    funext (tangentMetric_sphereWaveImmersion ρ A₀ k x₀)
  have hf_ne : A₀ * ρ * Real.sin (k * (x₀ - u 1)) ≠ 0 := mul_ne_zero (mul_ne_zero hA₀ hρ) hsin
  have hc_ne : k * ρ ≠ 0 := mul_ne_zero hk hρ
  have hginv : (g u)⁻¹ =
      Matrix.diagonal ![((A₀ * ρ * Real.sin (k * (x₀ - u 1))) ^ 2)⁻¹, ((k * ρ) ^ 2)⁻¹] := by
    rw [hg_eq]
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, pow_ne_zero 2 hf_ne, pow_ne_zero 2 hc_ne]
  have hf_deriv : HasDerivAt (fun s : ℝ ↦ (A₀ * ρ * Real.sin (k * (x₀ - s))) ^ 2)
      (-2 * (A₀ * ρ * Real.sin (k * (x₀ - u 1))) *
        (A₀ * k * ρ * Real.cos (k * (x₀ - u 1)))) (u 1) := by
    have hp := (hasDerivAt_sin_sub (A₀ * ρ) k x₀ (u 1)).pow 2
    convert hp using 1
    ring
  have hd_g00_0 : partialDeriv (fun y ↦ g y 0 0) 0 u = 0 := by
    rw [hg_eq]
    exact partialDeriv_coord_ne (by decide : (1 : Fin 2) ≠ 0) u hf_deriv
  have hd_g00_1 : partialDeriv (fun y ↦ g y 0 0) 1 u =
      -2 * (A₀ * ρ * Real.sin (k * (x₀ - u 1))) *
        (A₀ * k * ρ * Real.cos (k * (x₀ - u 1))) := by
    rw [hg_eq]
    exact partialDeriv_coord_same 1 u hf_deriv
  have hd_g01 : ∀ m, partialDeriv (fun y ↦ g y 0 1) m u = 0 := fun m ↦ by rw [hg_eq]; simp
  have hd_g10 : ∀ m, partialDeriv (fun y ↦ g y 1 0) m u = 0 := fun m ↦ by rw [hg_eq]; simp
  have hd_g11 : ∀ m, partialDeriv (fun y ↦ g y 1 1) m u = 0 := fun m ↦ by rw [hg_eq]; simp
  have hd_u00_0 : partialDeriv (fun y ↦ A₀ * ρ * Real.sin (k * (x₀ - y 1))) 0 u = 0 :=
    partialDeriv_coord_ne (by decide : (1 : Fin 2) ≠ 0) u
      (hasDerivAt_sin_sub (A₀ * ρ) k x₀ (u 1))
  have hd_u00_1 : partialDeriv (fun y ↦ A₀ * ρ * Real.sin (k * (x₀ - y 1))) 1 u =
      -(A₀ * ρ) * k * Real.cos (k * (x₀ - u 1)) :=
    partialDeriv_coord_same 1 u (hasDerivAt_sin_sub (A₀ * ρ) k x₀ (u 1))
  have h0 : hsgConnSO2 g utet 0 u = A₀ * Real.cos (k * (x₀ - u 1)) := by
    rw [hsgConnSO2_def]
    simp only [christoffelSymbol_def, hginv, Fin.sum_univ_two, leviCivita2_self,
      leviCivita2_01, leviCivita2_10, utet, sphereWaveTetrad_def, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
      Matrix.cons_val_zero, Matrix.cons_val_one, hd_g00_0, hd_g00_1, hd_g01, hd_g10, hd_g11,
      partialDeriv_const, hd_u00_0]
    field_simp [hf_ne, hc_ne]
    ring
  have h1 : hsgConnSO2 g utet 1 u = 0 := by
    rw [hsgConnSO2_def]
    simp only [christoffelSymbol_def, hginv, Fin.sum_univ_two, leviCivita2_self,
      leviCivita2_01, leviCivita2_10, utet, sphereWaveTetrad_def, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
      Matrix.cons_val_zero, Matrix.cons_val_one, hd_g00_1, hd_g01, hd_g10, hd_g11,
      partialDeriv_const, hd_u00_1]
    ring
  refine ⟨h0, h1, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · rw [h0, pullbackPotential_spacetimeYTSlice_zero]
  · rw [h1, pullbackPotential_spacetimeYTSlice_one]

/-! ### 3. Grassmannian Representation, Hidden Time Dependence, and North-Pole Limit -/

/-- Explicit real orthonormal `2`-frame in `ℝ³` representing the `yt`-slice `y`-polarized plane
wave in the Grassmannian school (Eq. (31)):
`e₁ = (-sin(A₀ σ), cos(A₀ σ), 0)` and
`e₂ = (-cos(k(x₀ - τ)) cos(A₀ σ), -cos(k(x₀ - τ)) sin(A₀ σ), sin(k(x₀ - τ)))`. -/
def sphereWaveGrassmannianFrame (A₀ k x₀ : ℝ) (u : Fin 2 → ℝ) : finiteOrthonormalFrame ℝ 2 3 :=
  ⟨![![-Real.sin (A₀ * u 0), Real.cos (A₀ * u 0), 0],
     ![-Real.cos (k * (x₀ - u 1)) * Real.cos (A₀ * u 0),
       -Real.cos (k * (x₀ - u 1)) * Real.sin (A₀ * u 0),
       Real.sin (k * (x₀ - u 1))]], by
    rw [orthonormal_iff_ite]
    intro a b
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Pi.star_apply, star_trivial]
    · linear_combination Real.sin_sq_add_cos_sq (A₀ * u 0)
    · ring
    · ring
    · linear_combination
        Real.cos (k * (x₀ - u 1)) ^ 2 * Real.cos_sq_add_sin_sq (A₀ * u 0) +
          Real.cos_sq_add_sin_sq (k * (x₀ - u 1))⟩

@[simp]
theorem sphereWaveGrassmannianFrame_zero (A₀ k x₀ : ℝ) (u : Fin 2 → ℝ) :
    (sphereWaveGrassmannianFrame A₀ k x₀ u).1 0 =
      ![-Real.sin (A₀ * u 0), Real.cos (A₀ * u 0), 0] := by rfl

@[simp]
theorem sphereWaveGrassmannianFrame_one (A₀ k x₀ : ℝ) (u : Fin 2 → ℝ) :
    (sphereWaveGrassmannianFrame A₀ k x₀ u).1 1 =
      ![-Real.cos (k * (x₀ - u 1)) * Real.cos (A₀ * u 0),
        -Real.cos (k * (x₀ - u 1)) * Real.sin (A₀ * u 0),
        Real.sin (k * (x₀ - u 1))] := by rfl

/-- Global `C^∞` smoothness of every component of `sphereWaveGrassmannianFrame`. -/
theorem contDiff_sphereWaveGrassmannianFrame (A₀ k x₀ : ℝ) (a : Fin 2) (r : Fin 3) :
    ContDiff ℝ ∞ (fun u ↦ (sphereWaveGrassmannianFrame A₀ k x₀ u).1 a r) := by
  have hθ : ContDiff ℝ ∞ (fun u : Fin 2 → ℝ ↦ k * (x₀ - u 1)) :=
    contDiff_const.mul (contDiff_const.sub
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).contDiff)
  have hφ : ContDiff ℝ ∞ (fun u : Fin 2 → ℝ ↦ A₀ * u 0) :=
    contDiff_const.mul
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).contDiff
  fin_cases a <;> fin_cases r
  · exact (Real.contDiff_sin.comp hφ).neg
  · exact Real.contDiff_cos.comp hφ
  · exact contDiff_const
  · exact (Real.contDiff_cos.comp hθ).neg.mul (Real.contDiff_cos.comp hφ)
  · exact (Real.contDiff_cos.comp hθ).neg.mul (Real.contDiff_sin.comp hφ)
  · exact Real.contDiff_sin.comp hθ

/-- Exact proportionality between the coordinate tangent vectors of `sphereWaveImmersion` and the
orthonormal basis vectors of `sphereWaveGrassmannianFrame`, together with inverse-norm
normalization on the positive-orientation hemisphere (`0 < A₀ ρ sin(k(x₀ - τ))`, `0 < k ρ`). -/
theorem coordTangents_sphereWaveImmersion_eq_smul_frame (ρ A₀ k x₀ : ℝ) (u : Fin 2 → ℝ) :
    coordTangents (sphereWaveImmersion ρ A₀ k x₀) u 0 =
        (A₀ * ρ * Real.sin (k * (x₀ - u 1))) • (sphereWaveGrassmannianFrame A₀ k x₀ u).1 0 ∧
      coordTangents (sphereWaveImmersion ρ A₀ k x₀) u 1 =
        (k * ρ) • (sphereWaveGrassmannianFrame A₀ k x₀ u).1 1 := by
  constructor <;> ext r <;> fin_cases r <;>
    simp [coordTangents_sphereWaveImmersion_zero, coordTangents_sphereWaveImmersion_one] <;>
    ring

/-- On the regular hemisphere locus, the coordinate tangent vectors of `sphereWaveImmersion` are
linearly independent and span the exact same Grassmannian `2`-plane as
`sphereWaveGrassmannianFrame`. -/
theorem frameSpan_sphereWaveGrassmannianFrame_eq_coordTangents (ρ A₀ k x₀ : ℝ) (u : Fin 2 → ℝ)
    (hρ : ρ ≠ 0) (hA₀ : A₀ ≠ 0) (hk : k ≠ 0) (hsin : Real.sin (k * (x₀ - u 1)) ≠ 0) :
    ∃ hlin : LinearIndependent ℝ (coordTangents (sphereWaveImmersion ρ A₀ k x₀) u),
      finiteGrassmannian.frameSpan (sphereWaveGrassmannianFrame A₀ k x₀ u).toFullRankFrame =
        finiteGrassmannian.frameSpan ⟨coordTangents (sphereWaveImmersion ρ A₀ k x₀) u, hlin⟩ := by
  have ha : A₀ * ρ * Real.sin (k * (x₀ - u 1)) ≠ 0 := mul_ne_zero (mul_ne_zero hA₀ hρ) hsin
  have hb : k * ρ ≠ 0 := mul_ne_zero hk hρ
  let A : GL (Fin 2) ℝ := diag2GL ha hb
  let f : finiteFullRankFrame ℝ 2 3 := (sphereWaveGrassmannianFrame A₀ k x₀ u).toFullRankFrame
  have hsmul : (A • f).1 = coordTangents (sphereWaveImmersion ρ A₀ k x₀) u := by
    ext j r
    have hprop := coordTangents_sphereWaveImmersion_eq_smul_frame ρ A₀ k x₀ u
    revert j
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [finiteFullRankFrame.coe_smul]; dsimp only
      rw [Fin.sum_univ_two, hprop.1]
      fin_cases r <;> simp [A, diag2GL, f, finiteOrthonormalFrame.coe_toFullRankFrame]
    · rw [finiteFullRankFrame.coe_smul]; dsimp only
      rw [Fin.sum_univ_two, hprop.2]
      fin_cases r <;> simp [A, diag2GL, f, finiteOrthonormalFrame.coe_toFullRankFrame]
  refine ⟨hsmul ▸ (A • f).2, ?_⟩
  have hfr : (⟨coordTangents (sphereWaveImmersion ρ A₀ k x₀) u, hsmul ▸ (A • f).2⟩ :
      finiteFullRankFrame ℝ 2 3) = A • f := Subtype.ext hsmul.symm
  rw [hfr, finiteGrassmannian.frameSpan_smul]

/-- Exact `SO(2)` vector potential of `sphereWaveGrassmannianFrame`: `A_σ = A₀ cos(k(x₀ - τ))` and
`A_τ = 0`, matching `pullbackPotential` on the `yt`-slice identically. -/
theorem so2VectorPotential_sphereWaveGrassmannianFrame (A₀ k x₀ z₀ : ℝ) (u : Fin 2 → ℝ) :
    so2VectorPotential (sphereWaveGrassmannianFrame A₀ k x₀) 0 u =
        A₀ * Real.cos (k * (x₀ - u 1)) ∧
      so2VectorPotential (sphereWaveGrassmannianFrame A₀ k x₀) 1 u = 0 ∧
      ∀ j : Fin 2, so2VectorPotential (sphereWaveGrassmannianFrame A₀ k x₀) j u =
        pullbackPotential (spacetimeYTSlice x₀ z₀) (linearlyPolarizedWavePotential A₀ k) j u := by
  have hd : ∀ a r, DifferentiableAt ℝ (fun y ↦ (sphereWaveGrassmannianFrame A₀ k x₀ y).1 a r) u :=
    fun a r ↦ ((contDiff_sphereWaveGrassmannianFrame A₀ k x₀ a r).differentiable
      (by simp)).differentiableAt
  have hp00 : partialDeriv (fun y ↦ (sphereWaveGrassmannianFrame A₀ k x₀ y).1 0 0) 0 u =
      -A₀ * Real.cos (A₀ * u 0) := by
    have h := (hasDerivAt_sin_mul A₀ (u 0)).neg
    simpa [sphereWaveGrassmannianFrame_zero, neg_mul] using partialDeriv_coord_same 0 u h
  have hp01 : partialDeriv (fun y ↦ (sphereWaveGrassmannianFrame A₀ k x₀ y).1 0 1) 0 u =
      -A₀ * Real.sin (A₀ * u 0) := by
    simpa [sphereWaveGrassmannianFrame_zero] using
      partialDeriv_coord_same 0 u (hasDerivAt_cos_mul A₀ (u 0))
  have hp02 : partialDeriv (fun y ↦ (sphereWaveGrassmannianFrame A₀ k x₀ y).1 0 2) 0 u = 0 := by
    simp [sphereWaveGrassmannianFrame_zero]
  have h10 : partialDeriv (fun y ↦ (sphereWaveGrassmannianFrame A₀ k x₀ y).1 0 0) 1 u = 0 :=
    partialDeriv_coord_ne (by decide : (0 : Fin 2) ≠ 1) u (hasDerivAt_sin_mul A₀ (u 0)).neg
  have h11 : partialDeriv (fun y ↦ (sphereWaveGrassmannianFrame A₀ k x₀ y).1 0 1) 1 u = 0 :=
    partialDeriv_coord_ne (by decide : (0 : Fin 2) ≠ 1) u (hasDerivAt_cos_mul A₀ (u 0))
  have h12 : partialDeriv (fun y ↦ (sphereWaveGrassmannianFrame A₀ k x₀ y).1 0 2) 1 u = 0 := by
    simp [sphereWaveGrassmannianFrame_zero]
  have h0 : so2VectorPotential (sphereWaveGrassmannianFrame A₀ k x₀) 0 u =
      A₀ * Real.cos (k * (x₀ - u 1)) := by
    rw [so2VectorPotential_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three, partialDeriv_frameVec_apply (hd 0) 0,
      partialDeriv_frameVec_apply (hd 0) 1, partialDeriv_frameVec_apply (hd 0) 2]
    simp only [frameVec_apply, Pi.star_apply, star_trivial, sphereWaveGrassmannianFrame_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, hp00, hp01, hp02]
    linear_combination A₀ * Real.cos (k * (x₀ - u 1)) * Real.cos_sq_add_sin_sq (A₀ * u 0)
  have h1 : so2VectorPotential (sphereWaveGrassmannianFrame A₀ k x₀) 1 u = 0 := by
    rw [so2VectorPotential_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three, partialDeriv_frameVec_apply (hd 0) 0,
      partialDeriv_frameVec_apply (hd 0) 1, partialDeriv_frameVec_apply (hd 0) 2]
    simp only [frameVec_apply, Pi.star_apply, star_trivial, h10, h11, h12, zero_mul, add_zero]
  refine ⟨h0, h1, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · rw [h0, pullbackPotential_spacetimeYTSlice_zero]
  · rw [h1, pullbackPotential_spacetimeYTSlice_one]

/-- Complexified Grassmannian gauge connection `A_σ = -i A₀ cos(k(x₀ - τ)) ε^{ab} = A_σ • so2Gen`
and `A_τ = 0` for `sphereWaveGrassmannianFrame` (Section 5.1, Eq. (32), line 577). -/
theorem grassmannianConn_sphereWaveGrassmannianFrame (A₀ k x₀ : ℝ) (u : Fin 2 → ℝ) :
    grassmannianConn (complexifyFrame ∘ sphereWaveGrassmannianFrame A₀ k x₀) 0 u =
        ((A₀ * Real.cos (k * (x₀ - u 1)) : ℝ) : ℂ) • so2Gen ∧
      grassmannianConn (complexifyFrame ∘ sphereWaveGrassmannianFrame A₀ k x₀) 1 u = 0 := by
  have hd : ∀ a r, DifferentiableAt ℝ (fun y ↦ (sphereWaveGrassmannianFrame A₀ k x₀ y).1 a r) u :=
    fun a r ↦ ((contDiff_sphereWaveGrassmannianFrame A₀ k x₀ a r).differentiable
      (by simp)).differentiableAt
  have hdc : ∀ a r, DifferentiableAt ℝ
      (fun y ↦ ((complexifyFrame ∘ sphereWaveGrassmannianFrame A₀ k x₀) y).1 a r) u :=
    fun a r ↦ by
      simp only [Function.comp_apply, complexifyFrame_apply]
      exact Complex.ofRealCLM.differentiableAt.comp u (hd a r)
  have hconn : ∀ μ a b,
      grassmannianConn (complexifyFrame ∘ sphereWaveGrassmannianFrame A₀ k x₀) μ u a b =
        Complex.I * (realFrameConn (sphereWaveGrassmannianFrame A₀ k x₀) μ u a b : ℂ) := by
    intro μ a b
    rw [grassmannianConn_apply, realFrameConn_apply, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct, Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [partialDeriv_frameVec_apply (hdc b) r, partialDeriv_frameVec_apply (hd b) r]
    have hcomp : partialDeriv (fun y ↦ ((sphereWaveGrassmannianFrame A₀ k x₀ y).1 b r : ℂ)) μ u =
        ((partialDeriv (fun y ↦ (sphereWaveGrassmannianFrame A₀ k x₀ y).1 b r) μ u : ℝ) : ℂ) := by
      have h : HasFDerivAt (fun y ↦ ((sphereWaveGrassmannianFrame A₀ k x₀ y).1 b r : ℂ))
          (Complex.ofRealCLM.comp
            (fderiv ℝ (fun y ↦ (sphereWaveGrassmannianFrame A₀ k x₀ y).1 b r) u)) u :=
        Complex.ofRealCLM.hasFDerivAt.comp u (hd b r).hasFDerivAt
      rw [partialDeriv_def, partialDeriv_def, h.fderiv]
      rfl
    simp only [Function.comp_apply, frameVec_apply, complexifyFrame_apply, Pi.star_apply,
      RCLike.star_def, Complex.conj_ofReal, star_trivial, Complex.ofReal_mul]
    rw [hcomp]
  have hso2 := so2VectorPotential_sphereWaveGrassmannianFrame A₀ k x₀ 0 u
  constructor
  · ext a b
    rw [hconn 0 a b, Matrix.smul_apply, smul_eq_mul, so2Gen_apply]
    revert a b
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · rw [realFrameConn_self_eq_zero hd 0]; simp
    · have h01 : realFrameConn (sphereWaveGrassmannianFrame A₀ k x₀) 0 u 0 1 =
          -(A₀ * Real.cos (k * (x₀ - u 1))) := by
        have h := so2VectorPotential_eq_neg_realFrameConn (μ := 0) hd
        linarith [hso2.1]
      rw [h01]; simp; ring
    · have h10 : realFrameConn (sphereWaveGrassmannianFrame A₀ k x₀) 0 u 1 0 =
          A₀ * Real.cos (k * (x₀ - u 1)) := by
        rw [realFrameConn_apply, ← so2VectorPotential_def]; exact hso2.1
      rw [h10]; simp; ring
    · rw [realFrameConn_self_eq_zero hd 1]; simp
  · ext a b
    rw [hconn 1 a b, Matrix.zero_apply]
    revert a b
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · rw [realFrameConn_self_eq_zero hd 0]; simp
    · have h01 : realFrameConn (sphereWaveGrassmannianFrame A₀ k x₀) 1 u 0 1 = 0 := by
        have h := so2VectorPotential_eq_neg_realFrameConn (μ := 1) hd
        linarith [hso2.2.1]
      rw [h01]; simp
    · have h10 : realFrameConn (sphereWaveGrassmannianFrame A₀ k x₀) 1 u 1 0 = 0 := by
        rw [realFrameConn_apply, ← so2VectorPotential_def]; exact hso2.2.1
      rw [h10]; simp
    · rw [realFrameConn_self_eq_zero hd 1]; simp

/-- Exact `(2, 2)` entry of the time derivative `∂_τ P` of the Grassmannian projector matrix:
`∂_τ P_{22}(σ, τ) = -k sin(2k(x₀ - τ))`. -/
theorem matPartialDeriv_frameProjectorMat_sphereWave_two_two (A₀ k x₀ : ℝ) (u : Fin 2 → ℝ) :
    matPartialDeriv
        (fun y ↦ frameProjectorMat (complexifyFrame (sphereWaveGrassmannianFrame A₀ k x₀ y)))
        1 u 2 2 = ((-k * Real.sin (2 * k * (x₀ - u 1)) : ℝ) : ℂ) := by
  have hP22 : (fun y ↦ frameProjectorMat
      (complexifyFrame (sphereWaveGrassmannianFrame A₀ k x₀ y)) 2 2) =
      fun y ↦ (((Real.sin (k * (x₀ - y 1))) ^ 2 : ℝ) : ℂ) := by
    ext y
    simp only [frameProjectorMat_apply, Fin.sum_univ_two, complexifyFrame_apply,
      sphereWaveGrassmannianFrame_zero, sphereWaveGrassmannianFrame_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, RCLike.star_def, Complex.conj_ofReal, Complex.ofReal_zero,
      mul_zero, zero_add, sq]
    rw [← Complex.ofReal_mul]
  rw [matPartialDeriv_apply, hP22]
  have hr : HasDerivAt (fun s : ℝ ↦ (Real.sin (k * (x₀ - s))) ^ 2)
      (-k * Real.sin (2 * k * (x₀ - u 1))) (u 1) := by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.sin (k * (x₀ - s)))
        (-k * Real.cos (k * (x₀ - u 1))) (u 1) := by
      simpa using hasDerivAt_sin_sub 1 k x₀ (u 1)
    have h2 := h1.pow 2
    convert h2 using 1
    rw [show 2 * k * (x₀ - u 1) = 2 * (k * (x₀ - u 1)) from by ring, Real.sin_two_mul]
    ring
  exact partialDeriv_coord_same 1 u hr.ofReal_comp

/-- Hidden time dependence of the plane-wave Grassmannian projector: even though `A_τ = 0`, the
time derivative `∂_τ P` is non-zero whenever `k ≠ 0` and `sin(2k(x₀ - τ)) ≠ 0`. -/
theorem matPartialDeriv_frameProjectorMat_sphereWave_ne_zero (A₀ k x₀ : ℝ) (u : Fin 2 → ℝ)
    (hk : k ≠ 0) (hsin2 : Real.sin (2 * k * (x₀ - u 1)) ≠ 0) :
    matPartialDeriv
        (fun y ↦ frameProjectorMat (complexifyFrame (sphereWaveGrassmannianFrame A₀ k x₀ y)))
        1 u ≠ 0 := by
  intro hzero
  have h22 := congr_fun (congr_fun hzero 2) 2
  rw [matPartialDeriv_frameProjectorMat_sphereWave_two_two, Matrix.zero_apply] at h22
  have hreal : -k * Real.sin (2 * k * (x₀ - u 1)) = 0 := Complex.ofReal_eq_zero.mp h22
  exact mul_ne_zero (neg_ne_zero.mpr hk) hsin2 hreal

/-- At any pole `sin(k(x₀ - τ)) = 0` (in particular at the North pole `τ = x₀`), the Grassmannian
projector equals the constant horizontal plane `diag(1, 1, 0)` independently of `σ`. -/
theorem frameProjectorMat_sphereWave_pole (A₀ k x₀ : ℝ) (u : Fin 2 → ℝ)
    (hsin : Real.sin (k * (x₀ - u 1)) = 0) :
    frameProjectorMat (sphereWaveGrassmannianFrame A₀ k x₀ u) = Matrix.diagonal ![1, 1, 0] := by
  have hcos2 : Real.cos (k * (x₀ - u 1)) ^ 2 = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (k * (x₀ - u 1)), hsin]
  ext i j
  rw [frameProjectorMat_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      sphereWaveGrassmannianFrame_zero, sphereWaveGrassmannianFrame_one, star_trivial,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
      Fin.reduceEq, not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hsin, mul_zero, zero_mul,
      add_zero]
  · linear_combination Real.cos (A₀ * u 0) ^ 2 * hcos2 + Real.sin_sq_add_cos_sq (A₀ * u 0)
  · linear_combination Real.cos (A₀ * u 0) * Real.sin (A₀ * u 0) * hcos2
  · linear_combination Real.sin (A₀ * u 0) * Real.cos (A₀ * u 0) * hcos2
  · linear_combination Real.sin (A₀ * u 0) ^ 2 * hcos2 + Real.cos_sq_add_sin_sq (A₀ * u 0)

/-- North-pole limit (Section 5.1, lines 582–583): as `τ → x₀` (so `k(x₀ - τ) → 0`), the
Grassmannian projector `frameProjectorMat` approaches the common North-pole plane `diag(1, 1, 0)`
for every fixed `σ`. -/
theorem tendsto_frameProjectorMat_sphereWave_northPole (A₀ k x₀ σ : ℝ) :
    Filter.Tendsto
      (fun τ : ℝ ↦ frameProjectorMat (sphereWaveGrassmannianFrame A₀ k x₀ ![σ, τ]))
      (nhds x₀) (nhds (Matrix.diagonal ![1, 1, 0])) := by
  have hcont : Continuous
      (fun τ : ℝ ↦ frameProjectorMat (sphereWaveGrassmannianFrame A₀ k x₀ ![σ, τ])) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have hcomp : ∀ a : Fin 2, ∀ r : Fin 3,
        Continuous (fun τ : ℝ ↦ (sphereWaveGrassmannianFrame A₀ k x₀ ![σ, τ]).1 a r) := by
      intro a r
      have hvec : Continuous (fun τ : ℝ ↦ (![σ, τ] : Fin 2 → ℝ)) := by
        refine continuous_pi fun m ↦ ?_
        fin_cases m
        · exact continuous_const
        · exact continuous_id
      exact (contDiff_sphereWaveGrassmannianFrame A₀ k x₀ a r).continuous.comp hvec
    simp only [frameProjectorMat_apply, Fin.sum_univ_two, star_trivial]
    exact ((hcomp 0 i).mul (hcomp 0 j)).add ((hcomp 1 i).mul (hcomp 1 j))
  have hval : frameProjectorMat (sphereWaveGrassmannianFrame A₀ k x₀ ![σ, x₀]) =
      Matrix.diagonal ![1, 1, 0] :=
    frameProjectorMat_sphereWave_pole A₀ k x₀ ![σ, x₀] (by simp)
  simpa [hval] using (hcont.continuousAt (x := x₀)).tendsto

/-! ### 4. Kaluza–Klein Ring Immersion of the `y`-Polarized Plane Wave -/

private lemma differentiableAt_spacetimeYTSlice (x₀ z₀ : ℝ) (u : Fin 2 → ℝ) :
    DifferentiableAt ℝ (spacetimeYTSlice x₀ z₀) u := by
  refine differentiableAt_pi.mpr fun μ ↦ ?_; fin_cases μ
  exacts [(differentiableAt_pi.mp differentiableAt_id) 1, differentiableAt_const _,
    (differentiableAt_pi.mp differentiableAt_id) 0, differentiableAt_const _]

private lemma sliceLorentzMetric_spacetimeYTSlice (x₀ z₀ : ℝ) (u : Fin 2 → ℝ) :
    sliceLorentzMetric (spacetimeYTSlice x₀ z₀) u = Matrix.diagonal ![1, -1] := by
  have hd := differentiableAt_spacetimeYTSlice x₀ z₀ u
  have h0 : partialDeriv (spacetimeYTSlice x₀ z₀) 0 u = ![0, 0, 1, 0] := by
    ext μ; rw [partialDeriv_pi_apply hd μ]; fin_cases μ
    exacts [partialDeriv_coord_ne (by decide : (1 : Fin 2) ≠ 0) u (hasDerivAt_id (u 1)),
      partialDeriv_const _ _ _, partialDeriv_coord_same 0 u (hasDerivAt_id (u 0)),
      partialDeriv_const _ _ _]
  have h1 : partialDeriv (spacetimeYTSlice x₀ z₀) 1 u = ![1, 0, 0, 0] := by
    ext μ; rw [partialDeriv_pi_apply hd μ]; fin_cases μ
    exacts [partialDeriv_coord_same 1 u (hasDerivAt_id (u 1)), partialDeriv_const _ _ _,
      partialDeriv_coord_ne (by decide : (0 : Fin 2) ≠ 1) u (hasDerivAt_id (u 0)),
      partialDeriv_const _ _ _]
  ext i j; rw [sliceLorentzMetric_apply]; fin_cases i <;> fin_cases j
  · simp [h0, lorentzInner_apply, Fin.sum_univ_four, lorentzSign_def]
  · simp [h0, h1, lorentzInner_apply, Fin.sum_univ_four, lorentzSign_def]
  · simp [h0, h1, lorentzInner_apply, Fin.sum_univ_four, lorentzSign_def]
  · simp [h1, lorentzInner_apply, Fin.sum_univ_four, lorentzSign_def]

/-- Kaluza–Klein ring immersion of `sphereWaveGrassmannianFrame` along the `yt`-slice
(Section 5.1, lines 589–599): for every non-zero ring radius `R ≠ 0`, `g_{55} = 1`,
`g_{σ5} = R A₀ cos(k(x₀ - τ))`, `g_{τ5} = 0`, and the slice-induced 3D metric agrees uniformly to
`O(R²)` with `kaluzaKleinMetric` over the pulled-back `yt`-slice base metric `diag(1, -1)`. -/
theorem kkInducedMetric_sphereWave (A₀ k x₀ z₀ : ℝ) :
    (∀ R : ℝ, R ≠ 0 → ∀ z : Fin 3 → ℝ,
      kkSliceInducedMetric (spacetimeYTSlice x₀ z₀)
          (sphereWaveGrassmannianFrame A₀ k x₀) R z 2 2 = 1 ∧
        kkSliceInducedMetric (spacetimeYTSlice x₀ z₀)
            (sphereWaveGrassmannianFrame A₀ k x₀) R z 0 2 =
          R * (A₀ * Real.cos (k * (x₀ - z 1))) ∧
        kkSliceInducedMetric (spacetimeYTSlice x₀ z₀)
            (sphereWaveGrassmannianFrame A₀ k x₀) R z 1 2 = 0) ∧
      ∀ u : Fin 2 → ℝ, ∃ C ≥ 0, ∀ (A B : Fin 3) (R : ℝ), R ≠ 0 → ∀ x5 : ℝ,
        |kkSliceInducedMetric (spacetimeYTSlice x₀ z₀)
              (sphereWaveGrassmannianFrame A₀ k x₀) R (Fin.snoc u x5) A B -
            kaluzaKleinMetric (Matrix.diagonal ![1, -1]) R
              (fun j ↦ pullbackPotential (spacetimeYTSlice x₀ z₀)
                (linearlyPolarizedWavePotential A₀ k) j u) A B| ≤ C * R ^ 2 := by
  have hd : ∀ u : Fin 2 → ℝ, ∀ a : Fin 2, ∀ r : Fin 3,
      DifferentiableAt ℝ (fun y ↦ (sphereWaveGrassmannianFrame A₀ k x₀ y).1 a r) u :=
    fun u a r ↦ ((contDiff_sphereWaveGrassmannianFrame A₀ k x₀ a r).differentiable
      (by simp)).differentiableAt
  have h2pos : (0 : ℕ) < 2 := by decide
  have h4pos : (0 : ℕ) < 4 := by decide
  refine ⟨fun R hR z ↦ ?_, fun u ↦ ?_⟩
  · have hφ := differentiableAt_spacetimeYTSlice x₀ z₀ (fun ν : Fin 2 ↦ z ν.castSucc)
    have hso2 :=
      so2VectorPotential_sphereWaveGrassmannianFrame A₀ k x₀ z₀ (fun ν : Fin 2 ↦ z ν.castSucc)
    exact ⟨kkSliceInducedMetric_last_last h2pos h4pos hR hφ (hd _),
      by rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
          show (2 : Fin 3) = Fin.last 2 from rfl,
          kkSliceInducedMetric_castSucc_last h2pos h4pos hR hφ (hd _), hso2.1]; rfl,
      by rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl,
          show (2 : Fin 3) = Fin.last 2 from rfl,
          kkSliceInducedMetric_castSucc_last h2pos h4pos hR hφ (hd _), hso2.2.1, mul_zero]⟩
  · have hfun : (fun j : Fin 2 ↦ so2VectorPotential (sphereWaveGrassmannianFrame A₀ k x₀) j u) =
        fun j : Fin 2 ↦ pullbackPotential (spacetimeYTSlice x₀ z₀)
          (linearlyPolarizedWavePotential A₀ k) j u :=
      funext (so2VectorPotential_sphereWaveGrassmannianFrame A₀ k x₀ z₀ u).2.2
    rw [← hfun, ← sliceLorentzMetric_spacetimeYTSlice x₀ z₀ u]
    exact kkSliceInducedMetric_uniform_bound h2pos h4pos
      (differentiableAt_spacetimeYTSlice x₀ z₀ u) (hd u)

/-- Every Kaluza–Klein ring vector `kkRingVec (sphereWaveGrassmannianFrame A₀ k x₀ u) R x5` lies
in the common tangent `2`-plane shared by the hidden-spatial-geometry sphere and the Grassmannian
representation (Section 5.1, line 593). -/
theorem toLp_kkRingVec_sphereWave_mem_tangentPlane (ρ A₀ k x₀ R x5 : ℝ) (u : Fin 2 → ℝ)
    (hρ : ρ ≠ 0) (hA₀ : A₀ ≠ 0) (hk : k ≠ 0) (hsin : Real.sin (k * (x₀ - u 1)) ≠ 0)
    (hR : R ≠ 0) :
    ∃ hlin : LinearIndependent ℝ (coordTangents (sphereWaveImmersion ρ A₀ k x₀) u),
      WithLp.toLp 2 (kkRingVec (sphereWaveGrassmannianFrame A₀ k x₀ u) R x5) ∈
        (finiteGrassmannian.frameSpan
          ⟨coordTangents (sphereWaveImmersion ρ A₀ k x₀) u, hlin⟩).toEuclidean := by
  have _ := hR; obtain ⟨hlin, hspan⟩ :=
    frameSpan_sphereWaveGrassmannianFrame_eq_coordTangents ρ A₀ k x₀ u hρ hA₀ hk hsin
  refine ⟨hlin, ?_⟩
  rw [← hspan]
  exact toLp_kkRingVec_mem_toEuclidean (sphereWaveGrassmannianFrame A₀ k x₀ u) R x5

/-! ### 5. `xy`-Slice Magnetic Plane Wave -/

/-- Parameterization `(σ, τ) ↦ (t₀, σ, τ, z₀)` of an `xy` spatial slice (Section 5.1, line 603). -/
def spacetimeXYSlice (t₀ z₀ : ℝ) (u : Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![t₀, u 0, u 1, z₀]

/-- Definitional formula for `spacetimeXYSlice`. -/
theorem spacetimeXYSlice_def (t₀ z₀ : ℝ) (u : Fin 2 → ℝ) :
    spacetimeXYSlice t₀ z₀ u = ![t₀, u 0, u 1, z₀] := by rfl

/-- On the `xy`-slice, the pulled-back potential of `linearlyPolarizedWavePotential A₀ k` satisfies
`A_σ = 0` and `A_τ = A₀ cos(k(σ - t₀))` (giving `A_τ = (B₀ / k) cos(k(σ - t₀))` for
`A₀ = B₀ / k`, repairing the `A_σ` label in Eq. (34), line 606). -/
theorem pullbackPotential_spacetimeXYSlice (A₀ k t₀ z₀ : ℝ) (u : Fin 2 → ℝ) :
    pullbackPotential (spacetimeXYSlice t₀ z₀) (linearlyPolarizedWavePotential A₀ k) 0 u = 0 ∧
      pullbackPotential (spacetimeXYSlice t₀ z₀) (linearlyPolarizedWavePotential A₀ k) 1 u =
        A₀ * Real.cos (k * (u 0 - t₀)) := by
  have hd0 : partialDeriv (fun z : Fin 2 → ℝ ↦ z 1) 0 u = 0 :=
    partialDeriv_coord_ne (by decide : (1 : Fin 2) ≠ 0) u (hasDerivAt_id (u 1))
  have hd1 : partialDeriv (fun z : Fin 2 → ℝ ↦ z 1) 1 u = 1 :=
    partialDeriv_coord_same 1 u (hasDerivAt_id (u 1))
  refine ⟨?_, ?_⟩ <;>
    simp [pullbackPotential_def, Fin.sum_univ_four, spacetimeXYSlice_def,
      linearlyPolarizedWavePotential_def, hd0, hd1]

/-- On the `xy`-slice, the pulled-back 2-form field strength agrees with
`abelianFieldStrength (pullbackPotential ...)` for every `(j, l)`, with magnetic component
`F_{στ} = -k A₀ sin(k(σ - t₀))` (`-B₀ sin(k(σ - t₀))` when `B₀ = k A₀`). -/
theorem pullbackFieldStrength_spacetimeXYSlice_eq (A₀ k t₀ z₀ : ℝ) (u : Fin 2 → ℝ) :
    (∀ j l : Fin 2,
      pullbackFieldStrength (spacetimeXYSlice t₀ z₀)
          (abelianFieldStrength (linearlyPolarizedWavePotential A₀ k)) j l u =
        abelianFieldStrength
          (pullbackPotential (spacetimeXYSlice t₀ z₀) (linearlyPolarizedWavePotential A₀ k))
          j l u) ∧
      abelianFieldStrength
          (pullbackPotential (spacetimeXYSlice t₀ z₀) (linearlyPolarizedWavePotential A₀ k))
          0 1 u = -k * A₀ * Real.sin (k * (u 0 - t₀)) := by
  have hA0 : pullbackPotential (spacetimeXYSlice t₀ z₀) (linearlyPolarizedWavePotential A₀ k) 0 =
      fun _ ↦ 0 :=
    funext fun y ↦ (pullbackPotential_spacetimeXYSlice A₀ k t₀ z₀ y).1
  have hA1 : pullbackPotential (spacetimeXYSlice t₀ z₀) (linearlyPolarizedWavePotential A₀ k) 1 =
      fun y ↦ A₀ * Real.cos (k * (y 0 - t₀)) :=
    funext fun y ↦ (pullbackPotential_spacetimeXYSlice A₀ k t₀ z₀ y).2
  have hdA1_0 : partialDeriv
      (pullbackPotential (spacetimeXYSlice t₀ z₀) (linearlyPolarizedWavePotential A₀ k) 1) 0 u =
      -k * A₀ * Real.sin (k * (u 0 - t₀)) := by
    rw [hA1, partialDeriv_coord_same 0 u (hasDerivAt_cos_sub_left A₀ k t₀ (u 0))]
    ring
  have hF01 : abelianFieldStrength
      (pullbackPotential (spacetimeXYSlice t₀ z₀) (linearlyPolarizedWavePotential A₀ k)) 0 1 u =
      -k * A₀ * Real.sin (k * (u 0 - t₀)) := by
    rw [abelianFieldStrength_def, hA0, partialDeriv_const, hdA1_0, sub_zero]
  have hF10 : abelianFieldStrength
      (pullbackPotential (spacetimeXYSlice t₀ z₀) (linearlyPolarizedWavePotential A₀ k)) 1 0 u =
      k * A₀ * Real.sin (k * (u 0 - t₀)) := by
    rw [abelianFieldStrength_def, hA0, partialDeriv_const, hdA1_0]; ring
  have hdu0_0 : partialDeriv (fun z : Fin 2 → ℝ ↦ z 0) 0 u = 1 :=
    partialDeriv_coord_same 0 u (hasDerivAt_id (u 0))
  have hdu0_1 : partialDeriv (fun z : Fin 2 → ℝ ↦ z 0) 1 u = 0 :=
    partialDeriv_coord_ne (by decide : (0 : Fin 2) ≠ 1) u (hasDerivAt_id (u 0))
  have hdu1_0 : partialDeriv (fun z : Fin 2 → ℝ ↦ z 1) 0 u = 0 :=
    partialDeriv_coord_ne (by decide : (1 : Fin 2) ≠ 0) u (hasDerivAt_id (u 1))
  have hdu1_1 : partialDeriv (fun z : Fin 2 → ℝ ↦ z 1) 1 u = 1 :=
    partialDeriv_coord_same 1 u (hasDerivAt_id (u 1))
  refine ⟨Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩, hF01⟩
  · rw [pullbackFieldStrength_def, abelianFieldStrength_def, Fin.sum_univ_four]
    simp [Fin.sum_univ_four, spacetimeXYSlice_def, hdu0_0, hdu1_0, abelianFieldStrength_def]
  · rw [hF01, pullbackFieldStrength_def, Fin.sum_univ_four]
    simp [Fin.sum_univ_four, spacetimeXYSlice_def, hdu0_0, hdu0_1, hdu1_0, hdu1_1,
      abelianFieldStrength_linearlyPolarizedWavePotential]
  · rw [hF10, pullbackFieldStrength_def, Fin.sum_univ_four]
    simp [Fin.sum_univ_four, spacetimeXYSlice_def, hdu0_0, hdu0_1, hdu1_0, hdu1_1,
      abelianFieldStrength_linearlyPolarizedWavePotential]
  · rw [pullbackFieldStrength_def, abelianFieldStrength_def, Fin.sum_univ_four]
    simp [Fin.sum_univ_four, spacetimeXYSlice_def, hdu0_1, hdu1_1, abelianFieldStrength_def]

/-- Sphere immersion `X(σ, τ)` in `ℝ³` for the `xy`-slice magnetic plane wave (Section 5.1,
lines 609–617). -/
def sphereXYWaveImmersion (ρ A₀ k t₀ : ℝ) (u : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![ρ * Real.sin (k * (u 0 - t₀)) * Real.cos (A₀ * u 1),
    ρ * Real.sin (k * (u 0 - t₀)) * Real.sin (A₀ * u 1),
    ρ * Real.cos (k * (u 0 - t₀))]

/-- Definitional formula for `sphereXYWaveImmersion`. -/
theorem sphereXYWaveImmersion_def (ρ A₀ k t₀ : ℝ) (u : Fin 2 → ℝ) :
    sphereXYWaveImmersion ρ A₀ k t₀ u =
      ![ρ * Real.sin (k * (u 0 - t₀)) * Real.cos (A₀ * u 1),
        ρ * Real.sin (k * (u 0 - t₀)) * Real.sin (A₀ * u 1),
        ρ * Real.cos (k * (u 0 - t₀))] := by rfl

/-- Diagonal 2D tetrad field `diag(k ρ, A₀ ρ sin(k(σ - t₀)))` of `sphereXYWaveImmersion`. -/
def sphereXYWaveTetrad (ρ A₀ k t₀ : ℝ) (u : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![k * ρ, A₀ * ρ * Real.sin (k * (u 0 - t₀))]

/-- Definitional formula for `sphereXYWaveTetrad`. -/
theorem sphereXYWaveTetrad_def (ρ A₀ k t₀ : ℝ) (u : Fin 2 → ℝ) :
    sphereXYWaveTetrad ρ A₀ k t₀ u =
      Matrix.diagonal ![k * ρ, A₀ * ρ * Real.sin (k * (u 0 - t₀))] := by rfl

/-- Every point `sphereXYWaveImmersion ρ A₀ k t₀ u` lies on the sphere of radius `|ρ|` in `ℝ³`. -/
theorem sum_sq_sphereXYWaveImmersion (ρ A₀ k t₀ : ℝ) (u : Fin 2 → ℝ) :
    (∑ r : Fin 3, (sphereXYWaveImmersion ρ A₀ k t₀ u r) ^ 2) = ρ ^ 2 := by
  rw [Fin.sum_univ_three]
  simp only [sphereXYWaveImmersion_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination
    (ρ * Real.sin (k * (u 0 - t₀))) ^ 2 * Real.cos_sq_add_sin_sq (A₀ * u 1) +
      ρ ^ 2 * Real.sin_sq_add_cos_sq (k * (u 0 - t₀))

/-- Global `C^∞` smoothness of `sphereXYWaveImmersion`. -/
theorem contDiff_sphereXYWaveImmersion (ρ A₀ k t₀ : ℝ) :
    ContDiff ℝ ∞ (sphereXYWaveImmersion ρ A₀ k t₀) := by
  have hθ : ContDiff ℝ ∞ (fun u : Fin 2 → ℝ ↦ k * (u 0 - t₀)) :=
    contDiff_const.mul ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
      (0 : Fin 2)).contDiff.sub contDiff_const)
  have hφ : ContDiff ℝ ∞ (fun u : Fin 2 → ℝ ↦ A₀ * u 1) :=
    contDiff_const.mul
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).contDiff
  refine contDiff_pi.mpr fun r ↦ ?_
  fin_cases r
  · exact (contDiff_const.mul (Real.contDiff_sin.comp hθ)).mul (Real.contDiff_cos.comp hφ)
  · exact (contDiff_const.mul (Real.contDiff_sin.comp hθ)).mul (Real.contDiff_sin.comp hφ)
  · exact contDiff_const.mul (Real.contDiff_cos.comp hθ)

/-- Coordinate tangent vector `t_σ = ∂_σ X` of `sphereXYWaveImmersion`. -/
theorem coordTangents_sphereXYWaveImmersion_zero (ρ A₀ k t₀ : ℝ) (u : Fin 2 → ℝ) :
    coordTangents (sphereXYWaveImmersion ρ A₀ k t₀) u 0 =
      ![k * ρ * Real.cos (k * (u 0 - t₀)) * Real.cos (A₀ * u 1),
        k * ρ * Real.cos (k * (u 0 - t₀)) * Real.sin (A₀ * u 1),
        -k * ρ * Real.sin (k * (u 0 - t₀))] := by
  have hdiff : DifferentiableAt ℝ (sphereXYWaveImmersion ρ A₀ k t₀) u :=
    ((contDiff_sphereXYWaveImmersion ρ A₀ k t₀).differentiable (by simp)).differentiableAt
  ext r
  rw [coordTangents_def, partialDeriv_pi_apply hdiff]
  fin_cases r
  · simp only [Fin.zero_eta, Fin.isValue, sphereXYWaveImmersion_def, Matrix.cons_val_zero]
    rw [partialDeriv_mul_coords_zero u (hasDerivAt_sin_sub_left ρ k t₀ (u 0))
      (hasDerivAt_cos_mul A₀ (u 1))]
    ring
  · simp only [Fin.mk_one, Fin.isValue, sphereXYWaveImmersion_def, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [partialDeriv_mul_coords_zero u (hasDerivAt_sin_sub_left ρ k t₀ (u 0))
      (hasDerivAt_sin_mul A₀ (u 1))]
    ring
  · simp only [Fin.reduceFinMk, sphereXYWaveImmersion_def, Matrix.cons_val_two]
    change partialDeriv (fun y : Fin 2 → ℝ ↦ ρ * Real.cos (k * (y 0 - t₀))) 0 u = _
    rw [partialDeriv_coord_same 0 u (hasDerivAt_cos_sub_left ρ k t₀ (u 0))]
    dsimp [Matrix.vecHead, Matrix.vecTail]
    ring

/-- Coordinate tangent vector `t_τ = ∂_τ X` of `sphereXYWaveImmersion`. -/
theorem coordTangents_sphereXYWaveImmersion_one (ρ A₀ k t₀ : ℝ) (u : Fin 2 → ℝ) :
    coordTangents (sphereXYWaveImmersion ρ A₀ k t₀) u 1 =
      ![-A₀ * ρ * Real.sin (k * (u 0 - t₀)) * Real.sin (A₀ * u 1),
        A₀ * ρ * Real.sin (k * (u 0 - t₀)) * Real.cos (A₀ * u 1), 0] := by
  have hdiff : DifferentiableAt ℝ (sphereXYWaveImmersion ρ A₀ k t₀) u :=
    ((contDiff_sphereXYWaveImmersion ρ A₀ k t₀).differentiable (by simp)).differentiableAt
  ext r
  rw [coordTangents_def, partialDeriv_pi_apply hdiff]
  fin_cases r
  · simp only [Fin.zero_eta, Fin.isValue, sphereXYWaveImmersion_def, Matrix.cons_val_zero]
    rw [partialDeriv_mul_coords_one u (hasDerivAt_sin_sub_left ρ k t₀ (u 0))
      (hasDerivAt_cos_mul A₀ (u 1))]
    ring
  · simp only [Fin.mk_one, Fin.isValue, sphereXYWaveImmersion_def, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [partialDeriv_mul_coords_one u (hasDerivAt_sin_sub_left ρ k t₀ (u 0))
      (hasDerivAt_sin_mul A₀ (u 1))]
    ring
  · simp only [Fin.reduceFinMk, sphereXYWaveImmersion_def, Matrix.cons_val_two]
    exact partialDeriv_coord_ne (by decide : (0 : Fin 2) ≠ 1) u
      (hasDerivAt_cos_sub_left ρ k t₀ (u 0))

/-- Exact induced Riemannian metric of `sphereXYWaveImmersion`:
`g = diag((k ρ)², (A₀ ρ sin(k(σ - t₀)))²)`, matching `tetradMetric (sphereXYWaveTetrad ...)`. -/
theorem tangentMetric_sphereXYWaveImmersion (ρ A₀ k t₀ : ℝ) (u : Fin 2 → ℝ) :
    tangentMetric (coordTangents (sphereXYWaveImmersion ρ A₀ k t₀) u) =
        Matrix.diagonal ![(k * ρ) ^ 2, (A₀ * ρ * Real.sin (k * (u 0 - t₀))) ^ 2] ∧
      tetradMetric (sphereXYWaveTetrad ρ A₀ k t₀ u) =
        Matrix.diagonal ![(k * ρ) ^ 2, (A₀ * ρ * Real.sin (k * (u 0 - t₀))) ^ 2] := by
  refine ⟨?_, ?_⟩
  · ext i j
    rw [tangentMetric_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
        coordTangents_sphereXYWaveImmersion_zero, coordTangents_sphereXYWaveImmersion_one,
        Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
        not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
    · linear_combination (k * ρ * Real.cos (k * (u 0 - t₀))) ^ 2 *
          Real.cos_sq_add_sin_sq (A₀ * u 1) +
        (k * ρ) ^ 2 * Real.cos_sq_add_sin_sq (k * (u 0 - t₀))
    · ring
    · ring
    · linear_combination (A₀ * ρ * Real.sin (k * (u 0 - t₀))) ^ 2 *
        Real.sin_sq_add_cos_sq (A₀ * u 1)
  · ext i j
    rw [tetradMetric_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [sphereXYWaveTetrad_def, sq]

/-- Orthonormal Grassmannian `2`-frame in `ℝ³` obtained by normalizing the coordinate tangent
vectors of `sphereXYWaveImmersion`: `e₁ = t_σ / (k ρ)`, `e₂ = t_τ / (A₀ ρ sin(k(σ - t₀)))`. -/
def sphereXYWaveGrassmannianFrame (A₀ k t₀ : ℝ) (u : Fin 2 → ℝ) : finiteOrthonormalFrame ℝ 2 3 :=
  ⟨![![Real.cos (k * (u 0 - t₀)) * Real.cos (A₀ * u 1),
       Real.cos (k * (u 0 - t₀)) * Real.sin (A₀ * u 1),
       -Real.sin (k * (u 0 - t₀))],
     ![-Real.sin (A₀ * u 1), Real.cos (A₀ * u 1), 0]], by
    rw [orthonormal_iff_ite]
    intro a b
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Pi.star_apply, star_trivial]
    · linear_combination
        Real.cos (k * (u 0 - t₀)) ^ 2 * Real.cos_sq_add_sin_sq (A₀ * u 1) +
          Real.cos_sq_add_sin_sq (k * (u 0 - t₀))
    · ring
    · ring
    · linear_combination Real.sin_sq_add_cos_sq (A₀ * u 1)⟩

@[simp]
theorem sphereXYWaveGrassmannianFrame_zero (A₀ k t₀ : ℝ) (u : Fin 2 → ℝ) :
    (sphereXYWaveGrassmannianFrame A₀ k t₀ u).1 0 =
      ![Real.cos (k * (u 0 - t₀)) * Real.cos (A₀ * u 1),
        Real.cos (k * (u 0 - t₀)) * Real.sin (A₀ * u 1),
        -Real.sin (k * (u 0 - t₀))] := by rfl

@[simp]
theorem sphereXYWaveGrassmannianFrame_one (A₀ k t₀ : ℝ) (u : Fin 2 → ℝ) :
    (sphereXYWaveGrassmannianFrame A₀ k t₀ u).1 1 =
      ![-Real.sin (A₀ * u 1), Real.cos (A₀ * u 1), 0] := by rfl

/-- Global `C^∞` smoothness of every component of `sphereXYWaveGrassmannianFrame`. -/
theorem contDiff_sphereXYWaveGrassmannianFrame (A₀ k t₀ : ℝ) (a : Fin 2) (r : Fin 3) :
    ContDiff ℝ ∞ (fun u ↦ (sphereXYWaveGrassmannianFrame A₀ k t₀ u).1 a r) := by
  have hθ : ContDiff ℝ ∞ (fun u : Fin 2 → ℝ ↦ k * (u 0 - t₀)) :=
    contDiff_const.mul ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
      (0 : Fin 2)).contDiff.sub contDiff_const)
  have hφ : ContDiff ℝ ∞ (fun u : Fin 2 → ℝ ↦ A₀ * u 1) :=
    contDiff_const.mul
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).contDiff
  fin_cases a <;> fin_cases r
  · exact (Real.contDiff_cos.comp hθ).mul (Real.contDiff_cos.comp hφ)
  · exact (Real.contDiff_cos.comp hθ).mul (Real.contDiff_sin.comp hφ)
  · exact (Real.contDiff_sin.comp hθ).neg
  · exact (Real.contDiff_sin.comp hφ).neg
  · exact Real.contDiff_cos.comp hφ
  · exact contDiff_const

/-- Exact proportionality between `coordTangents (sphereXYWaveImmersion ...)` and
`sphereXYWaveGrassmannianFrame`, together with equality of spanned Grassmannian `2`-planes on the
regular hemisphere locus. -/
theorem frameSpan_sphereXYWaveGrassmannianFrame_eq_coordTangents (ρ A₀ k t₀ : ℝ) (u : Fin 2 → ℝ)
    (hρ : ρ ≠ 0) (hA₀ : A₀ ≠ 0) (hk : k ≠ 0) (hsin : Real.sin (k * (u 0 - t₀)) ≠ 0) :
    coordTangents (sphereXYWaveImmersion ρ A₀ k t₀) u 0 =
        (k * ρ) • (sphereXYWaveGrassmannianFrame A₀ k t₀ u).1 0 ∧
      coordTangents (sphereXYWaveImmersion ρ A₀ k t₀) u 1 =
        (A₀ * ρ * Real.sin (k * (u 0 - t₀))) • (sphereXYWaveGrassmannianFrame A₀ k t₀ u).1 1 ∧
      ∃ hlin : LinearIndependent ℝ (coordTangents (sphereXYWaveImmersion ρ A₀ k t₀) u),
        finiteGrassmannian.frameSpan (sphereXYWaveGrassmannianFrame A₀ k t₀ u).toFullRankFrame =
          finiteGrassmannian.frameSpan
            ⟨coordTangents (sphereXYWaveImmersion ρ A₀ k t₀) u, hlin⟩ := by
  have ht0 : coordTangents (sphereXYWaveImmersion ρ A₀ k t₀) u 0 =
      (k * ρ) • (sphereXYWaveGrassmannianFrame A₀ k t₀ u).1 0 := by
    ext r; fin_cases r <;> simp [coordTangents_sphereXYWaveImmersion_zero] <;> ring
  have ht1 : coordTangents (sphereXYWaveImmersion ρ A₀ k t₀) u 1 =
      (A₀ * ρ * Real.sin (k * (u 0 - t₀))) • (sphereXYWaveGrassmannianFrame A₀ k t₀ u).1 1 := by
    ext r; fin_cases r <;> simp [coordTangents_sphereXYWaveImmersion_one]
  have ha : k * ρ ≠ 0 := mul_ne_zero hk hρ
  have hb : A₀ * ρ * Real.sin (k * (u 0 - t₀)) ≠ 0 := mul_ne_zero (mul_ne_zero hA₀ hρ) hsin
  let A : GL (Fin 2) ℝ := diag2GL ha hb
  let f : finiteFullRankFrame ℝ 2 3 := (sphereXYWaveGrassmannianFrame A₀ k t₀ u).toFullRankFrame
  have hsmul : (A • f).1 = coordTangents (sphereXYWaveImmersion ρ A₀ k t₀) u := by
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
  have hfr : (⟨coordTangents (sphereXYWaveImmersion ρ A₀ k t₀) u, hsmul ▸ (A • f).2⟩ :
      finiteFullRankFrame ℝ 2 3) = A • f := Subtype.ext hsmul.symm
  rw [hfr, finiteGrassmannian.frameSpan_smul]

/-- Exact `SO(2)` vector potential of `sphereXYWaveGrassmannianFrame`: `A_σ = 0` and
`A_τ = A₀ cos(k(σ - t₀))`, matching `pullbackPotential` on the `xy`-slice identically. -/
theorem so2VectorPotential_sphereXYWaveGrassmannianFrame (A₀ k t₀ z₀ : ℝ) (u : Fin 2 → ℝ) :
    so2VectorPotential (sphereXYWaveGrassmannianFrame A₀ k t₀) 0 u = 0 ∧
      so2VectorPotential (sphereXYWaveGrassmannianFrame A₀ k t₀) 1 u =
        A₀ * Real.cos (k * (u 0 - t₀)) ∧
      ∀ j : Fin 2, so2VectorPotential (sphereXYWaveGrassmannianFrame A₀ k t₀) j u =
        pullbackPotential (spacetimeXYSlice t₀ z₀) (linearlyPolarizedWavePotential A₀ k) j u := by
  have hd : ∀ a r, DifferentiableAt ℝ (fun y ↦ (sphereXYWaveGrassmannianFrame A₀ k t₀ y).1 a r) u :=
    fun a r ↦ ((contDiff_sphereXYWaveGrassmannianFrame A₀ k t₀ a r).differentiable
      (by simp)).differentiableAt
  have hcos_l : HasDerivAt (fun s : ℝ ↦ Real.cos (k * (s - t₀)))
      (-k * Real.sin (k * (u 0 - t₀))) (u 0) := by
    simpa using hasDerivAt_cos_sub_left 1 k t₀ (u 0)
  have hp0_0 : partialDeriv (fun y ↦ (sphereXYWaveGrassmannianFrame A₀ k t₀ y).1 0 0) 0 u =
      -k * Real.sin (k * (u 0 - t₀)) * Real.cos (A₀ * u 1) := by
    simpa [sphereXYWaveGrassmannianFrame_zero] using
      partialDeriv_mul_coords_zero u hcos_l (hasDerivAt_cos_mul A₀ (u 1))
  have hp0_1 : partialDeriv (fun y ↦ (sphereXYWaveGrassmannianFrame A₀ k t₀ y).1 0 1) 0 u =
      -k * Real.sin (k * (u 0 - t₀)) * Real.sin (A₀ * u 1) := by
    simpa [sphereXYWaveGrassmannianFrame_zero] using
      partialDeriv_mul_coords_zero u hcos_l (hasDerivAt_sin_mul A₀ (u 1))
  have hp1_0 : partialDeriv (fun y ↦ (sphereXYWaveGrassmannianFrame A₀ k t₀ y).1 0 0) 1 u =
      Real.cos (k * (u 0 - t₀)) * (-A₀ * Real.sin (A₀ * u 1)) := by
    simpa [sphereXYWaveGrassmannianFrame_zero] using
      partialDeriv_mul_coords_one u hcos_l (hasDerivAt_cos_mul A₀ (u 1))
  have hp1_1 : partialDeriv (fun y ↦ (sphereXYWaveGrassmannianFrame A₀ k t₀ y).1 0 1) 1 u =
      Real.cos (k * (u 0 - t₀)) * (A₀ * Real.cos (A₀ * u 1)) := by
    simpa [sphereXYWaveGrassmannianFrame_zero] using
      partialDeriv_mul_coords_one u hcos_l (hasDerivAt_sin_mul A₀ (u 1))
  have h0 : so2VectorPotential (sphereXYWaveGrassmannianFrame A₀ k t₀) 0 u = 0 := by
    rw [so2VectorPotential_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three, partialDeriv_frameVec_apply (hd 0) 0,
      partialDeriv_frameVec_apply (hd 0) 1, partialDeriv_frameVec_apply (hd 0) 2]
    simp only [frameVec_apply, Pi.star_apply, star_trivial, sphereXYWaveGrassmannianFrame_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, hp0_0, hp0_1]
    ring
  have h1 : so2VectorPotential (sphereXYWaveGrassmannianFrame A₀ k t₀) 1 u =
      A₀ * Real.cos (k * (u 0 - t₀)) := by
    rw [so2VectorPotential_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three, partialDeriv_frameVec_apply (hd 0) 0,
      partialDeriv_frameVec_apply (hd 0) 1, partialDeriv_frameVec_apply (hd 0) 2]
    simp only [frameVec_apply, Pi.star_apply, star_trivial, sphereXYWaveGrassmannianFrame_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, hp1_0, hp1_1]
    linear_combination A₀ * Real.cos (k * (u 0 - t₀)) * Real.sin_sq_add_cos_sq (A₀ * u 1)
  have hpb := pullbackPotential_spacetimeXYSlice A₀ k t₀ z₀ u
  refine ⟨h0, h1, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · rw [h0, hpb.1]
  · rw [h1, hpb.2]

/-- On the regular hemisphere locus of `sphereXYWaveImmersion`, the hidden-spatial-geometry `SO(2)`
connection `hsgConnSO2` matches the `xy`-slice pullback potential identically: `A_σ = 0` and
`A_τ = A₀ cos(k(σ - t₀))`. -/
theorem hsgConnSO2_sphereXYWave_eq_pullback (ρ A₀ k t₀ z₀ : ℝ) (u : Fin 2 → ℝ)
    (hρ : ρ ≠ 0) (hA₀ : A₀ ≠ 0) (hk : k ≠ 0) (hsin : Real.sin (k * (u 0 - t₀)) ≠ 0) :
    let g := fun y ↦ tangentMetric (coordTangents (sphereXYWaveImmersion ρ A₀ k t₀) y)
    let utet := sphereXYWaveTetrad ρ A₀ k t₀
    hsgConnSO2 g utet 0 u = 0 ∧
      hsgConnSO2 g utet 1 u = A₀ * Real.cos (k * (u 0 - t₀)) ∧
      ∀ j : Fin 2, hsgConnSO2 g utet j u =
        pullbackPotential (spacetimeXYSlice t₀ z₀) (linearlyPolarizedWavePotential A₀ k) j u := by
  let g := fun y ↦ tangentMetric (coordTangents (sphereXYWaveImmersion ρ A₀ k t₀) y)
  let utet := sphereXYWaveTetrad ρ A₀ k t₀
  have hg_eq : g = fun y ↦
      Matrix.diagonal ![(k * ρ) ^ 2, (A₀ * ρ * Real.sin (k * (y 0 - t₀))) ^ 2] :=
    funext fun y ↦ (tangentMetric_sphereXYWaveImmersion ρ A₀ k t₀ y).1
  have hc_ne : k * ρ ≠ 0 := mul_ne_zero hk hρ
  have hf_ne : A₀ * ρ * Real.sin (k * (u 0 - t₀)) ≠ 0 := mul_ne_zero (mul_ne_zero hA₀ hρ) hsin
  have hginv : (g u)⁻¹ =
      Matrix.diagonal ![((k * ρ) ^ 2)⁻¹, ((A₀ * ρ * Real.sin (k * (u 0 - t₀))) ^ 2)⁻¹] := by
    rw [hg_eq]
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, pow_ne_zero 2 hf_ne, pow_ne_zero 2 hc_ne]
  have hf_deriv : HasDerivAt (fun s : ℝ ↦ (A₀ * ρ * Real.sin (k * (s - t₀))) ^ 2)
      (2 * (A₀ * ρ * Real.sin (k * (u 0 - t₀))) *
        (A₀ * k * ρ * Real.cos (k * (u 0 - t₀)))) (u 0) := by
    have hp := (hasDerivAt_sin_sub_left (A₀ * ρ) k t₀ (u 0)).pow 2
    convert hp using 1
    ring
  have hd_g00 : ∀ m, partialDeriv (fun y ↦ g y 0 0) m u = 0 := fun m ↦ by rw [hg_eq]; simp
  have hd_g01 : ∀ m, partialDeriv (fun y ↦ g y 0 1) m u = 0 := fun m ↦ by rw [hg_eq]; simp
  have hd_g10 : ∀ m, partialDeriv (fun y ↦ g y 1 0) m u = 0 := fun m ↦ by rw [hg_eq]; simp
  have hd_g11_0 : partialDeriv (fun y ↦ g y 1 1) 0 u =
      2 * (A₀ * ρ * Real.sin (k * (u 0 - t₀))) *
        (A₀ * k * ρ * Real.cos (k * (u 0 - t₀))) := by
    rw [hg_eq]
    exact partialDeriv_coord_same 0 u hf_deriv
  have hd_g11_1 : partialDeriv (fun y ↦ g y 1 1) 1 u = 0 := by
    rw [hg_eq]
    exact partialDeriv_coord_ne (by decide : (0 : Fin 2) ≠ 1) u hf_deriv
  have hd_u11_0 : partialDeriv (fun y ↦ A₀ * ρ * Real.sin (k * (y 0 - t₀))) 0 u =
      A₀ * ρ * k * Real.cos (k * (u 0 - t₀)) :=
    partialDeriv_coord_same 0 u (hasDerivAt_sin_sub_left (A₀ * ρ) k t₀ (u 0))
  have hd_u11_1 : partialDeriv (fun y ↦ A₀ * ρ * Real.sin (k * (y 0 - t₀))) 1 u = 0 :=
    partialDeriv_coord_ne (by decide : (0 : Fin 2) ≠ 1) u
      (hasDerivAt_sin_sub_left (A₀ * ρ) k t₀ (u 0))
  have h0 : hsgConnSO2 g utet 0 u = 0 := by
    rw [hsgConnSO2_def]
    simp only [christoffelSymbol_def, hginv, Fin.sum_univ_two, leviCivita2_self,
      leviCivita2_01, leviCivita2_10, utet, sphereXYWaveTetrad_def, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
      Matrix.cons_val_zero, Matrix.cons_val_one, hd_g00, hd_g01, hd_g10, hd_g11_0,
      partialDeriv_const, hd_u11_0]
    ring
  have h1 : hsgConnSO2 g utet 1 u = A₀ * Real.cos (k * (u 0 - t₀)) := by
    rw [hsgConnSO2_def]
    simp only [christoffelSymbol_def, hginv, Fin.sum_univ_two, leviCivita2_self,
      leviCivita2_01, leviCivita2_10, utet, sphereXYWaveTetrad_def, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
      Matrix.cons_val_zero, Matrix.cons_val_one, hd_g00, hd_g01, hd_g10, hd_g11_0,
      partialDeriv_const, hd_u11_1]
    field_simp [hf_ne, hc_ne]
    ring
  have hpb := pullbackPotential_spacetimeXYSlice A₀ k t₀ z₀ u
  refine ⟨h0, h1, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · rw [h0, hpb.1]
  · rw [h1, hpb.2]

private lemma differentiableAt_spacetimeXYSlice (t₀ z₀ : ℝ) (u : Fin 2 → ℝ) :
    DifferentiableAt ℝ (spacetimeXYSlice t₀ z₀) u := by
  refine differentiableAt_pi.mpr fun μ ↦ ?_; fin_cases μ
  exacts [differentiableAt_const _, (differentiableAt_pi.mp differentiableAt_id) 0,
    (differentiableAt_pi.mp differentiableAt_id) 1, differentiableAt_const _]

private lemma sliceLorentzMetric_spacetimeXYSlice (t₀ z₀ : ℝ) (u : Fin 2 → ℝ) :
    sliceLorentzMetric (spacetimeXYSlice t₀ z₀) u = Matrix.diagonal ![1, 1] := by
  have hd := differentiableAt_spacetimeXYSlice t₀ z₀ u
  have h0 : partialDeriv (spacetimeXYSlice t₀ z₀) 0 u = ![0, 1, 0, 0] := by
    ext μ; rw [partialDeriv_pi_apply hd μ]; fin_cases μ
    exacts [partialDeriv_const _ _ _, partialDeriv_coord_same 0 u (hasDerivAt_id (u 0)),
      partialDeriv_coord_ne (by decide : (1 : Fin 2) ≠ 0) u (hasDerivAt_id (u 1)),
      partialDeriv_const _ _ _]
  have h1 : partialDeriv (spacetimeXYSlice t₀ z₀) 1 u = ![0, 0, 1, 0] := by
    ext μ; rw [partialDeriv_pi_apply hd μ]; fin_cases μ
    exacts [partialDeriv_const _ _ _,
      partialDeriv_coord_ne (by decide : (0 : Fin 2) ≠ 1) u (hasDerivAt_id (u 0)),
      partialDeriv_coord_same 1 u (hasDerivAt_id (u 1)), partialDeriv_const _ _ _]
  ext i j; rw [sliceLorentzMetric_apply]; fin_cases i <;> fin_cases j
  · simp [h0, lorentzInner_apply, Fin.sum_univ_four, lorentzSign_def]
  · simp [h0, h1, lorentzInner_apply, Fin.sum_univ_four, lorentzSign_def]
  · simp [h0, h1, lorentzInner_apply, Fin.sum_univ_four, lorentzSign_def]
  · simp [h1, lorentzInner_apply, Fin.sum_univ_four, lorentzSign_def]

/-- Kaluza–Klein ring immersion of `sphereXYWaveGrassmannianFrame` along the purely spatial
`xy`-slice: for `R ≠ 0`, `g_{55} = 1`, `g_{σ5} = 0`, `g_{τ5} = R A₀ cos(k(σ - t₀))`, and the
slice-induced 3D metric agrees uniformly to `O(R²)` with `kaluzaKleinMetric` over the pulled-back
Euclidean `xy`-slice base metric `diag(1, 1)`. -/
theorem kkInducedMetric_sphereXYWave (A₀ k t₀ z₀ : ℝ) :
    (∀ R : ℝ, R ≠ 0 → ∀ z : Fin 3 → ℝ,
      kkSliceInducedMetric (spacetimeXYSlice t₀ z₀)
          (sphereXYWaveGrassmannianFrame A₀ k t₀) R z 2 2 = 1 ∧
        kkSliceInducedMetric (spacetimeXYSlice t₀ z₀)
            (sphereXYWaveGrassmannianFrame A₀ k t₀) R z 0 2 = 0 ∧
        kkSliceInducedMetric (spacetimeXYSlice t₀ z₀)
            (sphereXYWaveGrassmannianFrame A₀ k t₀) R z 1 2 =
          R * (A₀ * Real.cos (k * (z 0 - t₀)))) ∧
      ∀ u : Fin 2 → ℝ, ∃ C ≥ 0, ∀ (A B : Fin 3) (R : ℝ), R ≠ 0 → ∀ x5 : ℝ,
        |kkSliceInducedMetric (spacetimeXYSlice t₀ z₀)
              (sphereXYWaveGrassmannianFrame A₀ k t₀) R (Fin.snoc u x5) A B -
            kaluzaKleinMetric (Matrix.diagonal ![1, 1]) R
              (fun j ↦ pullbackPotential (spacetimeXYSlice t₀ z₀)
                (linearlyPolarizedWavePotential A₀ k) j u) A B| ≤ C * R ^ 2 := by
  have hd : ∀ u : Fin 2 → ℝ, ∀ a : Fin 2, ∀ r : Fin 3,
      DifferentiableAt ℝ (fun y ↦ (sphereXYWaveGrassmannianFrame A₀ k t₀ y).1 a r) u :=
    fun u a r ↦ ((contDiff_sphereXYWaveGrassmannianFrame A₀ k t₀ a r).differentiable
      (by simp)).differentiableAt
  have h2pos : (0 : ℕ) < 2 := by decide
  have h4pos : (0 : ℕ) < 4 := by decide
  refine ⟨fun R hR z ↦ ?_, fun u ↦ ?_⟩
  · have hφ := differentiableAt_spacetimeXYSlice t₀ z₀ (fun ν : Fin 2 ↦ z ν.castSucc)
    have hso2 :=
      so2VectorPotential_sphereXYWaveGrassmannianFrame A₀ k t₀ z₀ (fun ν : Fin 2 ↦ z ν.castSucc)
    exact ⟨kkSliceInducedMetric_last_last h2pos h4pos hR hφ (hd _),
      by rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,
          show (2 : Fin 3) = Fin.last 2 from rfl,
          kkSliceInducedMetric_castSucc_last h2pos h4pos hR hφ (hd _), hso2.1, mul_zero],
      by rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl,
          show (2 : Fin 3) = Fin.last 2 from rfl,
          kkSliceInducedMetric_castSucc_last h2pos h4pos hR hφ (hd _), hso2.2.1]; rfl⟩
  · have hfun : (fun j : Fin 2 ↦ so2VectorPotential (sphereXYWaveGrassmannianFrame A₀ k t₀) j u) =
        fun j : Fin 2 ↦ pullbackPotential (spacetimeXYSlice t₀ z₀)
          (linearlyPolarizedWavePotential A₀ k) j u :=
      funext (so2VectorPotential_sphereXYWaveGrassmannianFrame A₀ k t₀ z₀ u).2.2
    rw [← hfun, ← sliceLorentzMetric_spacetimeXYSlice t₀ z₀ u]
    exact kkSliceInducedMetric_uniform_bound h2pos h4pos
      (differentiableAt_spacetimeXYSlice t₀ z₀ u) (hd u)

/-! ### 6. Concrete Unit-Parameter (`ρ = k = A₀ = 1`) Non-Vacuity Witness -/

/-- Non-vacuity witness at the paper's numeric parameters `ρ = 1, k = 1, A₀ = 1` (Section 5.1,
line 518), evaluated at `x₀ = π / 4, u = ![0, 0]` on the `yt`-slice and at `t₀ = 0, u = ![π / 4, 0]`
on the `xy`-slice: all three schools simultaneously recover `√2 / 2`, the electric and magnetic
slice field strengths are `-√2 / 2 ≠ 0`, and the Grassmannian projector exhibits non-zero hidden
time dependence `∂_τ P_{22} = -1 ≠ 0`. -/
theorem planeWave_unit_params_witness :
    let gYT := fun y ↦ tangentMetric (coordTangents (sphereWaveImmersion 1 1 1 (Real.pi / 4)) y)
    let uYT := sphereWaveTetrad 1 1 1 (Real.pi / 4)
    let fYT := sphereWaveGrassmannianFrame 1 1 (Real.pi / 4)
    let gXY := fun y ↦ tangentMetric (coordTangents (sphereXYWaveImmersion 1 1 1 0) y)
    let uXY := sphereXYWaveTetrad 1 1 1 0
    let fXY := sphereXYWaveGrassmannianFrame 1 1 0
    0 < Real.sin (1 * (Real.pi / 4 - 0)) ∧
      pullbackPotential (spacetimeYTSlice (Real.pi / 4) 0)
          (linearlyPolarizedWavePotential 1 1) 0 ![0, 0] = Real.sqrt 2 / 2 ∧
      hsgConnSO2 gYT uYT 0 ![0, 0] = Real.sqrt 2 / 2 ∧
      so2VectorPotential fYT 0 ![0, 0] = Real.sqrt 2 / 2 ∧
      kkSliceInducedMetric (spacetimeYTSlice (Real.pi / 4) 0) fYT 1 ![0, 0, 0] 0 2 =
        Real.sqrt 2 / 2 ∧
      abelianFieldStrength
          (pullbackPotential (spacetimeYTSlice (Real.pi / 4) 0)
            (linearlyPolarizedWavePotential 1 1)) 0 1 ![0, 0] = -(Real.sqrt 2 / 2) ∧
      matPartialDeriv (fun y ↦ frameProjectorMat (complexifyFrame (fYT y))) 1 ![0, 0] 2 2 = -1 ∧
      pullbackPotential (spacetimeXYSlice 0 0)
          (linearlyPolarizedWavePotential 1 1) 1 ![Real.pi / 4, 0] = Real.sqrt 2 / 2 ∧
      hsgConnSO2 gXY uXY 1 ![Real.pi / 4, 0] = Real.sqrt 2 / 2 ∧
      so2VectorPotential fXY 1 ![Real.pi / 4, 0] = Real.sqrt 2 / 2 ∧
      kkSliceInducedMetric (spacetimeXYSlice 0 0) fXY 1 ![Real.pi / 4, 0, 0] 1 2 =
        Real.sqrt 2 / 2 ∧
      abelianFieldStrength
          (pullbackPotential (spacetimeXYSlice 0 0)
            (linearlyPolarizedWavePotential 1 1)) 0 1 ![Real.pi / 4, 0] = -(Real.sqrt 2 / 2) := by
  dsimp only
  have hsin_pos : 0 < Real.sin (1 * (Real.pi / 4 - 0)) := by
    simp only [sub_zero, one_mul, Real.sin_pi_div_four]; positivity
  have hyt_hsg := hsgConnSO2_sphereWave_eq_pullback 1 1 1 (Real.pi / 4) 0 ![0, 0]
    one_ne_zero one_ne_zero one_ne_zero hsin_pos.ne'
  have hyt_so2 := so2VectorPotential_sphereWaveGrassmannianFrame 1 1 (Real.pi / 4) 0 ![0, 0]
  have hyt_kk := (kkInducedMetric_sphereWave 1 1 (Real.pi / 4) 0).1 1 one_ne_zero ![0, 0, 0]
  have hyt_F := pullbackFieldStrength_spacetimeYTSlice_eq 1 1 (Real.pi / 4) 0 ![0, 0]
  have hyt_P := matPartialDeriv_frameProjectorMat_sphereWave_two_two 1 1 (Real.pi / 4) ![0, 0]
  have hxy_pb := pullbackPotential_spacetimeXYSlice 1 1 0 0 ![Real.pi / 4, 0]
  have hxy_hsg := hsgConnSO2_sphereXYWave_eq_pullback 1 1 1 0 0 ![Real.pi / 4, 0]
    one_ne_zero one_ne_zero one_ne_zero hsin_pos.ne'
  have hxy_so2 := so2VectorPotential_sphereXYWaveGrassmannianFrame 1 1 0 0 ![Real.pi / 4, 0]
  have hxy_kk := (kkInducedMetric_sphereXYWave 1 1 0 0).1 1 one_ne_zero ![Real.pi / 4, 0, 0]
  have hxy_F := pullbackFieldStrength_spacetimeXYSlice_eq 1 1 0 0 ![Real.pi / 4, 0]
  have hsin2 : Real.sin (2 * 1 * (Real.pi / 4 - 0)) = 1 := by
    rw [show 2 * (1 : ℝ) * (Real.pi / 4 - 0) = Real.pi / 2 from by ring, Real.sin_pi_div_two]
  refine ⟨hsin_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pullbackPotential_spacetimeYTSlice_zero]; simp [Real.cos_pi_div_four]
  · simpa [Real.cos_pi_div_four] using hyt_hsg.1
  · simpa [Real.cos_pi_div_four] using hyt_so2.1
  · simpa [Real.cos_pi_div_four] using hyt_kk.2.1
  · simpa [Real.sin_pi_div_four] using hyt_F.2.1
  · rw [hyt_P]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; rw [hsin2]; norm_num
  · simpa [Real.cos_pi_div_four] using hxy_pb.2
  · simpa [Real.cos_pi_div_four] using hxy_hsg.2.1
  · simpa [Real.cos_pi_div_four] using hxy_so2.2.1
  · simpa [Real.cos_pi_div_four] using hxy_kk.2.2
  · simpa [Real.sin_pi_div_four] using hxy_F.2

end

end Papers.arxiv_1308_1092
