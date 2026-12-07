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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The Electrically Charged Ring Across All Three Geometrical Schools

Formalizes Section 5.2 of Alsid and Serna (2015), *Unifying Geometrical Representations of Gauge
Theory* (`arXiv:1308.1092v3`), under standard Lean axioms. For the axial electric field
`E_z = -Q z / (4π (b² + z²)^(3/2))` and `zt`-slice scalar potential `A_τ = Q / (4π √(b² + σ²))`
of a ring of charge `-Q` and radius `b > 0`, we construct the circular paraboloid immersion,
diagonal tetrad, Grassmannian `2`-frame in `ℝ³`, and Kaluza–Klein ring immersion, prove agreement
of the `SO(2)` gauge potential and field strength across all three schools, establish hidden
gauge-invariant time dependence `∂_τ P ≠ 0 ↔ Q σ ≠ 0 ↔ E_z ≠ 0` and `τ`-periodicity with period
`T = 8π² b / Q`, verify the horizontal projector `diag(1, 1, 0)` at `σ = 0`, and instantiate the
concrete witness at `b = 1/2`, `Q = 2π`, `σ = 1`, `τ = 0`, `R = 1`.

## Main declarations

- `ringElectricFieldZ`, `ringAxisPotential`, `spacetimeZTSlice`, `contDiff_ringAxisPotential`,
  `pullbackPotential_spacetimeZTSlice`, `abelianFieldStrength_ringAxisPotential`,
  `pullbackFieldStrength_spacetimeZTSlice_eq`: Axial field, four-potential, and `zt`-slice
  pullback.
- `ringParaboloidImmersion`, `ringParaboloidImmersion_paraboloid_eq`, `ringParaboloidTetrad`,
  `contDiff_ringParaboloidImmersion`, `contDiff_ringParaboloidTetrad`,
  `coordTangents_ringParaboloidImmersion_zero`, `coordTangents_ringParaboloidImmersion_one`,
  `tangentMetric_ringParaboloidImmersion`, `tetradMetric_ringParaboloidTetrad`,
  `hsgConnSO2_ringParaboloid_eq_pullback`: Paraboloid immersion, tetrad metric, and hidden
  spatial geometry `SO(2)` connection recovery.
- `ringGrassmannianFrame`, `contDiff_ringGrassmannianFrame`,
  `coordTangents_ringParaboloidImmersion_eq_smul_frame`,
  `frameSpan_ringGrassmannianFrame_eq_coordTangents`, `so2VectorPotential_ringGrassmannianFrame`,
  `grassmannianConn_ringGrassmannianFrame`, `matPartialDeriv_frameProjectorMat_ring_zero_two`,
  `matPartialDeriv_frameProjectorMat_ring_one_two`, `frameProjectorMat_ring_sigma_zero`,
  `matPartialDeriv_frameProjectorMat_ring_ne_zero_iff`: Grassmannian frame, shared tangent planes,
  connection, projector time derivative, and `σ = 0` horizontal plane.
- `kkInducedMetric_ring`, `toLp_kkRingVec_ring_mem_tangentPlane`,
  `ringParaboloidImmersion_periodic_tau`, `ringGrassmannianFrame_periodic_tau`,
  `frameProjectorMat_ring_periodic_tau`, `kkImmersion_ring_periodic_tau`,
  `chargedRing_witness`: Kaluza–Klein ring metric, `O(R²)` limit, `τ`-periodicity, and concrete
  witness.

## Source correspondence

- Alsid and Serna (2015), `arXiv:1308.1092v3`, Section 5.2 (Eqs. (36)–(38), lines 624–697).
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

private lemma hasDerivAt_cos_mul (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (a * s)) (-a * Real.sin (a * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ a * s) (a * 1) t := (hasDerivAt_id t).const_mul a
  have h := (Real.hasDerivAt_cos (a * t)).comp t hlin
  dsimp only [Function.comp_def] at h
  convert h using 1
  ring

private lemma hasDerivAt_sin_mul (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (a * s)) (a * Real.cos (a * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ a * s) (a * 1) t := (hasDerivAt_id t).const_mul a
  have h := (Real.hasDerivAt_sin (a * t)).comp t hlin
  dsimp only [Function.comp_def] at h
  convert h using 1
  ring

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

private lemma ring_sq_add_sq_pos {b : ℝ} (hb : b ≠ 0) (s : ℝ) : 0 < b ^ 2 + s ^ 2 := by
  have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  linarith [sq_nonneg s]

private lemma hasDerivAt_inv_sqrt_sq_add {b z : ℝ} (hb : b ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ (4 * Real.pi * Real.sqrt (b ^ 2 + s ^ 2))⁻¹)
      (-z / (4 * Real.pi * (b ^ 2 + z ^ 2) ^ ((3 : ℝ) / 2))) z := by
  have hpos : 0 < b ^ 2 + z ^ 2 := ring_sq_add_sq_pos hb z
  have hne : b ^ 2 + z ^ 2 ≠ 0 := hpos.ne'
  have hsne : Real.sqrt (b ^ 2 + z ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hden : 4 * Real.pi * Real.sqrt (b ^ 2 + z ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hsne
  have hquad : HasDerivAt (fun s : ℝ ↦ b ^ 2 + s ^ 2) (2 * z) z :=
    ((hasDerivAt_pow 2 z).const_add (b ^ 2)).congr_deriv (by simp)
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (b ^ 2 + s ^ 2))
      ((2 * z) / (2 * Real.sqrt (b ^ 2 + z ^ 2))) z :=
    hquad.sqrt hne
  have hmul : HasDerivAt (fun s : ℝ ↦ 4 * Real.pi * Real.sqrt (b ^ 2 + s ^ 2))
      (4 * Real.pi * ((2 * z) / (2 * Real.sqrt (b ^ 2 + z ^ 2)))) z :=
    hsqrt.const_mul (4 * Real.pi)
  have hinv := hmul.inv hden
  have hpow : (b ^ 2 + z ^ 2) ^ ((3 : ℝ) / 2) =
      (b ^ 2 + z ^ 2) * Real.sqrt (b ^ 2 + z ^ 2) := by
    rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hsq : Real.sqrt (b ^ 2 + z ^ 2) ^ 2 = b ^ 2 + z ^ 2 := Real.sq_sqrt hpos.le
  convert hinv using 1
  rw [hpow]
  field_simp [Real.pi_ne_zero, hsne, hne]
  rw [hsq]

private lemma hasDerivAt_div_sq_add {b s : ℝ} (hb : b ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ b * x / (b ^ 2 + x ^ 2))
      ((b * (b ^ 2 + s ^ 2) - b * s * (2 * s)) / (b ^ 2 + s ^ 2) ^ 2) s := by
  have hnum : HasDerivAt (fun x : ℝ ↦ b * x) b s := by
    simpa using (hasDerivAt_id s).const_mul b
  have hden : HasDerivAt (fun x : ℝ ↦ b ^ 2 + x ^ 2) (2 * s) s :=
    ((hasDerivAt_pow 2 s).const_add (b ^ 2)).congr_deriv (by simp)
  exact hnum.div hden (ring_sq_add_sq_pos hb s).ne'

private lemma partialDeriv_one_eq_zero_of_const {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : (Fin 2 → ℝ) → F} {u : Fin 2 → ℝ} {c : F}
    (hf : DifferentiableAt ℝ f u) (hconst : ∀ s : ℝ, f ![u 0, s] = c) :
    partialDeriv f 1 u = 0 := by
  let γ : ℝ → (Fin 2 → ℝ) := fun s ↦ u + s • Pi.single (1 : Fin 2) (1 : ℝ)
  have hγeq : ∀ s : ℝ, γ s = ![u 0, u 1 + s] := by
    intro s
    ext i
    fin_cases i
    · simp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue,
        Matrix.cons_val_zero, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        mul_zero, add_zero]
    · simp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_one, Matrix.cons_val_zero, Pi.single_eq_same, mul_one]
  have hγ : HasDerivAt γ (Pi.single (1 : Fin 2) (1 : ℝ)) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single (1 : Fin 2) (1 : ℝ))).const_add u
    simpa [γ] using h
  have hγ0 : γ 0 = u := by simp [γ]
  have hfu : HasFDerivAt f (fderiv ℝ f u) (γ 0) := by
    rw [hγ0]
    exact hf.hasFDerivAt
  have hcomp : HasDerivAt (f ∘ γ) (partialDeriv f 1 u) 0 := by
    rw [partialDeriv_def]
    exact hfu.comp_hasDerivAt 0 hγ
  have hc : HasDerivAt (f ∘ γ) 0 0 := by
    have hfn : f ∘ γ = fun _ ↦ c := funext fun s ↦ by simp [hγeq s, hconst (u 1 + s)]
    rw [hfn]
    exact hasDerivAt_const 0 c
  exact hcomp.unique hc

/-! ### 1. Ring Potential, `zt`-Slice, and Axial Electric Field -/

/-- Axial electric field `E_z = -Q z / (4π (b² + z²)^(3/2))` along the symmetry axis of a ring of
charge `-Q` and radius `b` (Eq. (36)). -/
def ringElectricFieldZ (Q b z : ℝ) : ℝ :=
  -(Q * z) / (4 * Real.pi * (b ^ 2 + z ^ 2) ^ ((3 : ℝ) / 2))

/-- Definitional formula for `ringElectricFieldZ`. -/
theorem ringElectricFieldZ_def (Q b z : ℝ) :
    ringElectricFieldZ Q b z =
      -(Q * z) / (4 * Real.pi * (b ^ 2 + z ^ 2) ^ ((3 : ℝ) / 2)) := by rfl

/-- Four-potential `A = (Q / (4π √(b² + z²)), 0, 0, 0)` along the `z`-axis of a ring of charge
`-Q` and radius `b`. -/
def ringAxisPotential (Q b : ℝ) : Fin 4 → (Fin 4 → ℝ) → ℝ :=
  ![fun x ↦ Q / (4 * Real.pi * Real.sqrt (b ^ 2 + x 3 ^ 2)), fun _ ↦ 0, fun _ ↦ 0,
    fun _ ↦ 0]

/-- Definitional formula for `ringAxisPotential`. -/
theorem ringAxisPotential_def (Q b : ℝ) :
    ringAxisPotential Q b =
      ![fun x ↦ Q / (4 * Real.pi * Real.sqrt (b ^ 2 + x 3 ^ 2)), fun _ ↦ 0, fun _ ↦ 0,
        fun _ ↦ 0] := by rfl

/-- Parameterization `(σ, τ) ↦ (τ, 0, 0, σ)` of the `zt`-slice (`z = σ`, `t = τ`, `x = y = 0`)
in Section 5.2. -/
def spacetimeZTSlice (u : Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![u 1, 0, 0, u 0]

/-- Definitional formula for `spacetimeZTSlice`. -/
theorem spacetimeZTSlice_def (u : Fin 2 → ℝ) :
    spacetimeZTSlice u = ![u 1, 0, 0, u 0] := by rfl

/-- Global `C^∞` smoothness of every component of `ringAxisPotential Q b` whenever `b ≠ 0`. -/
theorem contDiff_ringAxisPotential (Q b : ℝ) (hb : b ≠ 0) (μ : Fin 4) :
    ContDiff ℝ ∞ (ringAxisPotential Q b μ) := by
  have hp3 : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ ↦ x 3) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) (3 : Fin 4)).contDiff
  have hsum : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ ↦ b ^ 2 + x 3 ^ 2) :=
    contDiff_const.add (hp3.pow 2)
  have hsqrt : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ ↦ Real.sqrt (b ^ 2 + x 3 ^ 2)) :=
    hsum.sqrt fun x ↦ (ring_sq_add_sq_pos hb (x 3)).ne'
  have hden : ContDiff ℝ ∞ (fun x : Fin 4 → ℝ ↦ 4 * Real.pi * Real.sqrt (b ^ 2 + x 3 ^ 2)) :=
    contDiff_const.mul hsqrt
  have hne : ∀ x : Fin 4 → ℝ, 4 * Real.pi * Real.sqrt (b ^ 2 + x 3 ^ 2) ≠ 0 := fun x ↦
    mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
      (Real.sqrt_pos.mpr (ring_sq_add_sq_pos hb (x 3))).ne'
  fin_cases μ
  · exact contDiff_const.div hden hne
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const

/-- On the `zt`-slice, the `σ`-component of the pulled-back ring potential vanishes: `A_σ = 0`
(`b ≠ 0`). -/
theorem pullbackPotential_spacetimeZTSlice_zero (Q b : ℝ) (hb : b ≠ 0) (u : Fin 2 → ℝ) :
    pullbackPotential spacetimeZTSlice (ringAxisPotential Q b) 0 u = 0 := by
  have _ := hb; rw [pullbackPotential_def, Fin.sum_univ_four]
  have hd0 : partialDeriv (fun z : Fin 2 → ℝ ↦ z 1) 0 u = 0 :=
    partialDeriv_coord_ne (by decide : (1 : Fin 2) ≠ 0) u (hasDerivAt_id (u 1))
  simp [spacetimeZTSlice_def, ringAxisPotential_def, hd0]

/-- On the `zt`-slice, the `τ`-component of the pulled-back ring potential is
`A_τ(σ, τ) = Q / (4π √(b² + σ²))` when `b ≠ 0` (Eq. (37)). -/
theorem pullbackPotential_spacetimeZTSlice_one (Q b : ℝ) (hb : b ≠ 0) (u : Fin 2 → ℝ) :
    pullbackPotential spacetimeZTSlice (ringAxisPotential Q b) 1 u =
      Q / (4 * Real.pi * Real.sqrt (b ^ 2 + u 0 ^ 2)) := by
  have _ := hb; rw [pullbackPotential_def, Fin.sum_univ_four]
  have hd0 : partialDeriv (fun z : Fin 2 → ℝ ↦ z 1) 1 u = 1 :=
    partialDeriv_coord_same 1 u (hasDerivAt_id (u 1))
  simp [spacetimeZTSlice_def, ringAxisPotential_def, hd0]

/-- Exact `zt`-slice pullback components `A_σ = 0` and `A_τ = Q / (4π √(b² + σ²))` when
`b ≠ 0`. -/
theorem pullbackPotential_spacetimeZTSlice (Q b : ℝ) (hb : b ≠ 0) (u : Fin 2 → ℝ) :
    pullbackPotential spacetimeZTSlice (ringAxisPotential Q b) 0 u = 0 ∧
      pullbackPotential spacetimeZTSlice (ringAxisPotential Q b) 1 u =
        Q / (4 * Real.pi * Real.sqrt (b ^ 2 + u 0 ^ 2)) :=
  ⟨pullbackPotential_spacetimeZTSlice_zero Q b hb u,
    pullbackPotential_spacetimeZTSlice_one Q b hb u⟩

/-- Exact ambient electromagnetic field strength tensor `F_{μν}` of `ringAxisPotential Q b` when
`b ≠ 0`: `F_{zt} = E_z`, `F_{tz} = -E_z`, and all remaining components vanish. -/
theorem abelianFieldStrength_ringAxisPotential (Q b : ℝ) (hb : b ≠ 0) (x : Fin 4 → ℝ) :
    abelianFieldStrength (ringAxisPotential Q b) 3 0 x = ringElectricFieldZ Q b (x 3) ∧
      abelianFieldStrength (ringAxisPotential Q b) 0 3 x = -ringElectricFieldZ Q b (x 3) ∧
      ∀ μ ν : Fin 4, ¬(μ = 3 ∧ ν = 0) → ¬(μ = 0 ∧ ν = 3) →
        abelianFieldStrength (ringAxisPotential Q b) μ ν x = 0 := by
  have hdA0 : ∀ μ : Fin 4,
      partialDeriv (ringAxisPotential Q b 0) μ x =
        if μ = 3 then ringElectricFieldZ Q b (x 3) else 0 := by
    intro μ
    have hfun : ringAxisPotential Q b 0 =
        fun y : Fin 4 → ℝ ↦ Q * (4 * Real.pi * Real.sqrt (b ^ 2 + y 3 ^ 2))⁻¹ := by
      ext y
      simp [ringAxisPotential_def, div_eq_mul_inv]
    have hderiv : HasDerivAt (fun s : ℝ ↦ Q * (4 * Real.pi * Real.sqrt (b ^ 2 + s ^ 2))⁻¹)
        (ringElectricFieldZ Q b (x 3)) (x 3) := by
      have h := (hasDerivAt_inv_sqrt_sq_add hb (z := x 3)).const_mul Q
      convert h using 1
      rw [ringElectricFieldZ_def]
      ring
    rw [hfun]
    split_ifs with hμ
    · subst hμ
      exact partialDeriv_coord_same 3 x hderiv
    · exact partialDeriv_coord_ne (Ne.symm hμ) x hderiv
  have hzero : ∀ ν : Fin 4, ν ≠ 0 → ringAxisPotential Q b ν = fun _ ↦ 0 := by
    intro ν hν
    fin_cases ν
    · contradiction
    · rfl
    · rfl
    · rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [abelianFieldStrength_def, hdA0 3, hzero 3 (by decide), partialDeriv_const]
    simp
  · rw [abelianFieldStrength_def, hdA0 3, hzero 3 (by decide), partialDeriv_const]
    simp
  · intro μ ν h30 h03
    rw [abelianFieldStrength_def]
    fin_cases μ <;> fin_cases ν <;> simp_all

/-- On the `zt`-slice, the pulled-back 2-form field strength agrees with `abelianFieldStrength` of
the pulled-back potential for all `(j, l)`, and `F_{στ} = E_z(σ) = -F_{τσ}` when `b ≠ 0`. -/
theorem pullbackFieldStrength_spacetimeZTSlice_eq (Q b : ℝ) (hb : b ≠ 0) (u : Fin 2 → ℝ) :
    (∀ j l : Fin 2,
      pullbackFieldStrength spacetimeZTSlice
          (abelianFieldStrength (ringAxisPotential Q b)) j l u =
        abelianFieldStrength
          (pullbackPotential spacetimeZTSlice (ringAxisPotential Q b)) j l u) ∧
      abelianFieldStrength
          (pullbackPotential spacetimeZTSlice (ringAxisPotential Q b)) 0 1 u =
        ringElectricFieldZ Q b (u 0) ∧
      abelianFieldStrength
          (pullbackPotential spacetimeZTSlice (ringAxisPotential Q b)) 1 0 u =
        -ringElectricFieldZ Q b (u 0) := by
  have hA0 : pullbackPotential spacetimeZTSlice (ringAxisPotential Q b) 0 = fun _ ↦ 0 :=
    funext (pullbackPotential_spacetimeZTSlice_zero Q b hb)
  have hA1 : pullbackPotential spacetimeZTSlice (ringAxisPotential Q b) 1 =
      fun y ↦ Q * (4 * Real.pi * Real.sqrt (b ^ 2 + y 0 ^ 2))⁻¹ := by
    ext y
    rw [pullbackPotential_spacetimeZTSlice_one Q b hb, div_eq_mul_inv]
  have hdA1 : HasDerivAt (fun s : ℝ ↦ Q * (4 * Real.pi * Real.sqrt (b ^ 2 + s ^ 2))⁻¹)
      (ringElectricFieldZ Q b (u 0)) (u 0) := by
    have h := (hasDerivAt_inv_sqrt_sq_add hb (z := u 0)).const_mul Q
    convert h using 1
    rw [ringElectricFieldZ_def]
    ring
  have hdA1_0 :
      partialDeriv (pullbackPotential spacetimeZTSlice (ringAxisPotential Q b) 1) 0 u =
        ringElectricFieldZ Q b (u 0) := by
    rw [hA1]
    exact partialDeriv_coord_same 0 u hdA1
  have hF01 :
      abelianFieldStrength (pullbackPotential spacetimeZTSlice (ringAxisPotential Q b)) 0 1 u =
        ringElectricFieldZ Q b (u 0) := by
    rw [abelianFieldStrength_def, hA0, partialDeriv_const, hdA1_0, sub_zero]
  have hF10 :
      abelianFieldStrength (pullbackPotential spacetimeZTSlice (ringAxisPotential Q b)) 1 0 u =
        -ringElectricFieldZ Q b (u 0) := by
    rw [abelianFieldStrength_def, hA0, partialDeriv_const, hdA1_0, zero_sub]
  have hdu0_0 : partialDeriv (fun z : Fin 2 → ℝ ↦ z 0) 0 u = 1 :=
    partialDeriv_coord_same 0 u (hasDerivAt_id (u 0))
  have hdu0_1 : partialDeriv (fun z : Fin 2 → ℝ ↦ z 0) 1 u = 0 :=
    partialDeriv_coord_ne (by decide : (0 : Fin 2) ≠ 1) u (hasDerivAt_id (u 0))
  have hdu1_0 : partialDeriv (fun z : Fin 2 → ℝ ↦ z 1) 0 u = 0 :=
    partialDeriv_coord_ne (by decide : (1 : Fin 2) ≠ 0) u (hasDerivAt_id (u 1))
  have hdu1_1 : partialDeriv (fun z : Fin 2 → ℝ ↦ z 1) 1 u = 1 :=
    partialDeriv_coord_same 1 u (hasDerivAt_id (u 1))
  have hdφ : ∀ μ : Fin 4, ∀ j : Fin 2,
      partialDeriv (fun z ↦ spacetimeZTSlice z μ) j u =
        if μ = 3 ∧ j = 0 then 1 else if μ = 0 ∧ j = 1 then 1 else 0 := by
    intro μ j
    fin_cases μ <;> fin_cases j <;> simp [spacetimeZTSlice_def, hdu0_0, hdu0_1, hdu1_0, hdu1_1]
  have hF := abelianFieldStrength_ringAxisPotential Q b hb (spacetimeZTSlice u)
  refine ⟨Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩, hF01, hF10⟩
  · rw [pullbackFieldStrength_def, abelianFieldStrength_def, sub_self, Fin.sum_univ_four]
    simp only [Fin.sum_univ_four, hdφ]
    simpa using hF.2.2 3 3 (by decide) (by decide)
  · rw [hF01, pullbackFieldStrength_def, Fin.sum_univ_four]
    simp only [Fin.sum_univ_four, hdφ]
    simpa [spacetimeZTSlice_def] using hF.1
  · rw [hF10, pullbackFieldStrength_def, Fin.sum_univ_four]
    simp only [Fin.sum_univ_four, hdφ]
    simpa [spacetimeZTSlice_def] using hF.2.1
  · rw [pullbackFieldStrength_def, abelianFieldStrength_def, sub_self, Fin.sum_univ_four]
    simp only [Fin.sum_univ_four, hdφ]
    simpa using hF.2.2 0 0 (by decide) (by decide)

/-! ### 2. Hidden-Spatial-Geometry Paraboloid Immersion and Tetrad -/

/-- Paraboloid immersion `X(σ, τ)` in `ℝ³` representing the hidden spatial geometry of an
electrically charged ring on the `zt`-slice (Eq. (38)). -/
def ringParaboloidImmersion (b Q : ℝ) (u : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![(u 0 / (2 * b)) * Real.cos ((Q / (4 * Real.pi * b)) * u 1),
    (u 0 / (2 * b)) * Real.sin ((Q / (4 * Real.pi * b)) * u 1),
    (u 0 / (2 * b)) ^ 2]

/-- Definitional formula for `ringParaboloidImmersion`. -/
theorem ringParaboloidImmersion_def (b Q : ℝ) (u : Fin 2 → ℝ) :
    ringParaboloidImmersion b Q u =
      ![(u 0 / (2 * b)) * Real.cos ((Q / (4 * Real.pi * b)) * u 1),
        (u 0 / (2 * b)) * Real.sin ((Q / (4 * Real.pi * b)) * u 1),
        (u 0 / (2 * b)) ^ 2] := by rfl

/-- Geometric invariant: every point `ringParaboloidImmersion b Q u` (`b ≠ 0`) lies on the
standard circular paraboloid `z = x² + y²`. -/
theorem ringParaboloidImmersion_paraboloid_eq (b Q : ℝ) (hb : b ≠ 0) (u : Fin 2 → ℝ) :
    ringParaboloidImmersion b Q u 0 ^ 2 + ringParaboloidImmersion b Q u 1 ^ 2 =
      ringParaboloidImmersion b Q u 2 := by
  have _ := hb; simp only [ringParaboloidImmersion_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (u 0 / (2 * b)) ^ 2 * Real.cos_sq_add_sin_sq ((Q / (4 * Real.pi * b)) * u 1)

/-- Diagonal 2D tetrad field `diag(√(b² + σ²) / (2b²), Q σ / (8π b²))` of
`ringParaboloidImmersion`. -/
def ringParaboloidTetrad (b Q : ℝ) (u : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![Real.sqrt (b ^ 2 + u 0 ^ 2) / (2 * b ^ 2), Q * u 0 / (8 * Real.pi * b ^ 2)]

/-- Definitional formula for `ringParaboloidTetrad`. -/
theorem ringParaboloidTetrad_def (b Q : ℝ) (u : Fin 2 → ℝ) :
    ringParaboloidTetrad b Q u =
      Matrix.diagonal
        ![Real.sqrt (b ^ 2 + u 0 ^ 2) / (2 * b ^ 2), Q * u 0 / (8 * Real.pi * b ^ 2)] := by rfl

/-- Global `C^∞` smoothness of `ringParaboloidImmersion` when `b ≠ 0`. -/
theorem contDiff_ringParaboloidImmersion (b Q : ℝ) (hb : b ≠ 0) :
    ContDiff ℝ ∞ (ringParaboloidImmersion b Q) := by
  have _ := hb; have hp0 : ContDiff ℝ ∞ (fun u : Fin 2 → ℝ ↦ u 0 / (2 * b)) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).contDiff.div_const
      (2 * b)
  have hθ : ContDiff ℝ ∞ (fun u : Fin 2 → ℝ ↦ (Q / (4 * Real.pi * b)) * u 1) :=
    contDiff_const.mul
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).contDiff
  refine contDiff_pi.mpr fun r ↦ ?_
  fin_cases r
  · exact hp0.mul (Real.contDiff_cos.comp hθ)
  · exact hp0.mul (Real.contDiff_sin.comp hθ)
  · exact hp0.pow 2

/-- Global `C^∞` smoothness of every matrix entry of `ringParaboloidTetrad` when `b ≠ 0`. -/
theorem contDiff_ringParaboloidTetrad (b Q : ℝ) (hb : b ≠ 0) (a j : Fin 2) :
    ContDiff ℝ ∞ (fun u ↦ ringParaboloidTetrad b Q u a j) := by
  have hp0 : ContDiff ℝ ∞ (fun u : Fin 2 → ℝ ↦ u 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).contDiff
  have hsum : ContDiff ℝ ∞ (fun u : Fin 2 → ℝ ↦ b ^ 2 + u 0 ^ 2) :=
    contDiff_const.add (hp0.pow 2)
  have hsqrt : ContDiff ℝ ∞ (fun u : Fin 2 → ℝ ↦ Real.sqrt (b ^ 2 + u 0 ^ 2)) :=
    hsum.sqrt fun u ↦ (ring_sq_add_sq_pos hb (u 0)).ne'
  fin_cases a <;> fin_cases j <;> simp only [ringParaboloidTetrad_def, Fin.zero_eta, Fin.mk_one,
    Fin.isValue, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, one_ne_zero,
    zero_ne_one, not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact hsqrt.div_const (2 * b ^ 2)
  · exact contDiff_const
  · exact contDiff_const
  · exact (contDiff_const.mul hp0).div_const (8 * Real.pi * b ^ 2)

/-- Coordinate tangent vector `t_σ = ∂_σ X` of `ringParaboloidImmersion` when `b ≠ 0`. -/
theorem coordTangents_ringParaboloidImmersion_zero (b Q : ℝ) (hb : b ≠ 0) (u : Fin 2 → ℝ) :
    coordTangents (ringParaboloidImmersion b Q) u 0 =
      ![(1 / (2 * b)) * Real.cos ((Q / (4 * Real.pi * b)) * u 1),
        (1 / (2 * b)) * Real.sin ((Q / (4 * Real.pi * b)) * u 1),
        u 0 / (2 * b ^ 2)] := by
  let α := Q / (4 * Real.pi * b)
  have hdiff : DifferentiableAt ℝ (ringParaboloidImmersion b Q) u :=
    ((contDiff_ringParaboloidImmersion b Q hb).differentiable (by simp)).differentiableAt
  have hlin : HasDerivAt (fun s : ℝ ↦ s / (2 * b)) (1 / (2 * b)) (u 0) := by
    simpa using (hasDerivAt_id (u 0)).div_const (2 * b)
  ext r
  rw [coordTangents_def, partialDeriv_pi_apply hdiff]
  fin_cases r
  · simp only [Fin.zero_eta, Fin.isValue, ringParaboloidImmersion_def, Matrix.cons_val_zero]
    rw [partialDeriv_mul_coords_zero u hlin (hasDerivAt_cos_mul α (u 1))]
  · simp only [Fin.mk_one, Fin.isValue, ringParaboloidImmersion_def, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [partialDeriv_mul_coords_zero u hlin (hasDerivAt_sin_mul α (u 1))]
  · simp only [Fin.reduceFinMk, ringParaboloidImmersion_def, Matrix.cons_val_two]
    have hp : HasDerivAt (fun s : ℝ ↦ (s / (2 * b)) ^ 2) (u 0 / (2 * b ^ 2)) (u 0) := by
      convert hlin.pow 2 using 1
      ring
    exact partialDeriv_coord_same 0 u hp

/-- Coordinate tangent vector `t_τ = ∂_τ X` of `ringParaboloidImmersion` when `b ≠ 0`. -/
theorem coordTangents_ringParaboloidImmersion_one (b Q : ℝ) (hb : b ≠ 0) (u : Fin 2 → ℝ) :
    coordTangents (ringParaboloidImmersion b Q) u 1 =
      ![-(Q * u 0 / (8 * Real.pi * b ^ 2)) * Real.sin ((Q / (4 * Real.pi * b)) * u 1),
        (Q * u 0 / (8 * Real.pi * b ^ 2)) * Real.cos ((Q / (4 * Real.pi * b)) * u 1),
        0] := by
  let α := Q / (4 * Real.pi * b)
  have hdiff : DifferentiableAt ℝ (ringParaboloidImmersion b Q) u :=
    ((contDiff_ringParaboloidImmersion b Q hb).differentiable (by simp)).differentiableAt
  have hlin : HasDerivAt (fun s : ℝ ↦ s / (2 * b)) (1 / (2 * b)) (u 0) := by
    simpa using (hasDerivAt_id (u 0)).div_const (2 * b)
  ext r
  rw [coordTangents_def, partialDeriv_pi_apply hdiff]
  fin_cases r
  · simp only [Fin.zero_eta, Fin.isValue, ringParaboloidImmersion_def, Matrix.cons_val_zero]
    rw [partialDeriv_mul_coords_one u hlin (hasDerivAt_cos_mul α (u 1))]
    dsimp only [α, Matrix.vecHead, Matrix.vecTail]
    ring
  · simp only [Fin.mk_one, Fin.isValue, ringParaboloidImmersion_def, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [partialDeriv_mul_coords_one u hlin (hasDerivAt_sin_mul α (u 1))]
    dsimp only [α, Matrix.vecHead, Matrix.vecTail]
    ring
  · simp only [Fin.reduceFinMk, ringParaboloidImmersion_def, Matrix.cons_val_two]
    exact partialDeriv_coord_ne (by decide : (0 : Fin 2) ≠ 1) u (hlin.pow 2)

/-- Exact induced Riemannian metric of `ringParaboloidImmersion` when `b ≠ 0`:
`g = diag((b² + σ²) / (4 b⁴), (Q σ / (8π b²))²)`. -/
theorem tangentMetric_ringParaboloidImmersion (b Q : ℝ) (hb : b ≠ 0) (u : Fin 2 → ℝ) :
    tangentMetric (coordTangents (ringParaboloidImmersion b Q) u) =
      Matrix.diagonal
        ![(b ^ 2 + u 0 ^ 2) / (4 * b ^ 4), (Q * u 0 / (8 * Real.pi * b ^ 2)) ^ 2] := by
  ext i j
  rw [tangentMetric_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
      coordTangents_ringParaboloidImmersion_zero b Q hb,
      coordTangents_ringParaboloidImmersion_one b Q hb,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  · have htrig : (1 / (2 * b) * Real.cos (Q / (4 * Real.pi * b) * u 1)) *
        (1 / (2 * b) * Real.cos (Q / (4 * Real.pi * b) * u 1)) +
        (1 / (2 * b) * Real.sin (Q / (4 * Real.pi * b) * u 1)) *
        (1 / (2 * b) * Real.sin (Q / (4 * Real.pi * b) * u 1)) +
        u 0 / (2 * b ^ 2) * (u 0 / (2 * b ^ 2)) =
        (1 / (2 * b)) ^ 2 + (u 0 / (2 * b ^ 2)) ^ 2 := by
      linear_combination (1 / (2 * b)) ^ 2 * Real.cos_sq_add_sin_sq (Q / (4 * Real.pi * b) * u 1)
    rw [htrig]
    field_simp [hb]
    ring
  · ring
  · ring
  · linear_combination (Q * u 0 / (8 * Real.pi * b ^ 2)) ^ 2 *
      Real.sin_sq_add_cos_sq (Q / (4 * Real.pi * b) * u 1)

/-- The tetrad metric of `ringParaboloidTetrad` matches `tangentMetric` of
`ringParaboloidImmersion` whenever `b ≠ 0`. -/
theorem tetradMetric_ringParaboloidTetrad (b Q : ℝ) (hb : b ≠ 0) (u : Fin 2 → ℝ) :
    tetradMetric (ringParaboloidTetrad b Q u) =
      tangentMetric (coordTangents (ringParaboloidImmersion b Q) u) := by
  rw [tangentMetric_ringParaboloidImmersion b Q hb]
  have hsq : Real.sqrt (b ^ 2 + u 0 ^ 2) ^ 2 = b ^ 2 + u 0 ^ 2 :=
    Real.sq_sqrt (ring_sq_add_sq_pos hb (u 0)).le
  ext i j
  rw [tetradMetric_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp only [ringParaboloidTetrad_def, Fin.zero_eta, Fin.mk_one,
    Fin.isValue, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one,
    one_ne_zero, not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
    zero_mul, add_zero, zero_add]
  · rw [← sq, div_pow, hsq]
    ring
  · rw [← sq]

/-- On the regular locus (`0 < b`, `Q ≠ 0`, `u 0 ≠ 0`), the hidden-spatial-geometry `SO(2)`
connection `hsgConnSO2` of `ringParaboloidImmersion` and `ringParaboloidTetrad` recovers the
pulled-back `zt`-slice ring potential identically: `A_σ = 0` and
`A_τ = Q / (4π √(b² + σ²))`. -/
theorem hsgConnSO2_ringParaboloid_eq_pullback (b Q : ℝ) (u : Fin 2 → ℝ)
    (hb : 0 < b) (hQ : Q ≠ 0) (hσ : u 0 ≠ 0) :
    let g := fun y ↦ tangentMetric (coordTangents (ringParaboloidImmersion b Q) y)
    let utet := ringParaboloidTetrad b Q
    hsgConnSO2 g utet 0 u = 0 ∧
      hsgConnSO2 g utet 1 u = Q / (4 * Real.pi * Real.sqrt (b ^ 2 + u 0 ^ 2)) ∧
      ∀ j : Fin 2, hsgConnSO2 g utet j u =
        pullbackPotential spacetimeZTSlice (ringAxisPotential Q b) j u := by
  let g := fun y ↦ tangentMetric (coordTangents (ringParaboloidImmersion b Q) y)
  let utet := ringParaboloidTetrad b Q
  have hbne : b ≠ 0 := hb.ne'
  have hg_eq : g = fun y ↦ Matrix.diagonal
      ![(b ^ 2 + y 0 ^ 2) / (4 * b ^ 4), (Q * y 0 / (8 * Real.pi * b ^ 2)) ^ 2] :=
    funext (tangentMetric_ringParaboloidImmersion b Q hbne)
  have hginv : (g u)⁻¹ = Matrix.diagonal
      ![((b ^ 2 + u 0 ^ 2) / (4 * b ^ 4))⁻¹, ((Q * u 0 / (8 * Real.pi * b ^ 2)) ^ 2)⁻¹] := by
    rw [hg_eq]
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp [hbne, (ring_sq_add_sq_pos hbne (u 0)).ne']
    · field_simp [hbne, hQ, hσ, Real.pi_ne_zero]
  have hg00_deriv : HasDerivAt (fun s : ℝ ↦ (b ^ 2 + s ^ 2) / (4 * b ^ 4))
      ((2 * u 0) / (4 * b ^ 4)) (u 0) :=
    (((hasDerivAt_pow 2 (u 0)).const_add (b ^ 2)).div_const (4 * b ^ 4)).congr_deriv
      (by simp)
  have hg11_deriv : HasDerivAt (fun s : ℝ ↦ (Q * s / (8 * Real.pi * b ^ 2)) ^ 2)
      (Q ^ 2 * u 0 / (32 * Real.pi ^ 2 * b ^ 4)) (u 0) := by
    have hlin : HasDerivAt (fun s : ℝ ↦ Q * s / (8 * Real.pi * b ^ 2))
        (Q / (8 * Real.pi * b ^ 2)) (u 0) := by
      simpa using ((hasDerivAt_id (u 0)).const_mul Q).div_const (8 * Real.pi * b ^ 2)
    convert hlin.pow 2 using 1
    ring
  have hd_g00_1 : partialDeriv (fun y ↦ g y 0 0) 1 u = 0 := by
    rw [hg_eq]
    exact partialDeriv_coord_ne (by decide : (0 : Fin 2) ≠ 1) u hg00_deriv
  have hd_g11_0 : partialDeriv (fun y ↦ g y 1 1) 0 u =
      Q ^ 2 * u 0 / (32 * Real.pi ^ 2 * b ^ 4) := by
    rw [hg_eq]
    exact partialDeriv_coord_same 0 u hg11_deriv
  have hd_g11_1 : partialDeriv (fun y ↦ g y 1 1) 1 u = 0 := by
    rw [hg_eq]
    exact partialDeriv_coord_ne (by decide : (0 : Fin 2) ≠ 1) u hg11_deriv
  have hd_g01 : ∀ m, partialDeriv (fun y ↦ g y 0 1) m u = 0 := fun m ↦ by rw [hg_eq]; simp
  have hd_g10 : ∀ m, partialDeriv (fun y ↦ g y 1 0) m u = 0 := fun m ↦ by rw [hg_eq]; simp
  have h0 : hsgConnSO2 g utet 0 u = 0 := by
    rw [hsgConnSO2_def]
    simp only [christoffelSymbol_def, hginv, Fin.sum_univ_two, leviCivita2_self,
      leviCivita2_01, leviCivita2_10, utet, ringParaboloidTetrad_def, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
      Matrix.cons_val_zero, Matrix.cons_val_one, hd_g00_1, hd_g01, hd_g10,
      partialDeriv_const, zero_mul, mul_zero, add_zero, zero_add, sub_zero]
  have hsne : Real.sqrt (b ^ 2 + u 0 ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (ring_sq_add_sq_pos hbne (u 0))).ne'
  have hsq : Real.sqrt (b ^ 2 + u 0 ^ 2) ^ 2 = b ^ 2 + u 0 ^ 2 :=
    Real.sq_sqrt (ring_sq_add_sq_pos hbne (u 0)).le
  have h1 : hsgConnSO2 g utet 1 u = Q / (4 * Real.pi * Real.sqrt (b ^ 2 + u 0 ^ 2)) := by
    rw [hsgConnSO2_def]
    simp only [christoffelSymbol_def, hginv, Fin.sum_univ_two, leviCivita2_self,
      leviCivita2_01, leviCivita2_10, utet, ringParaboloidTetrad_def, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
      Matrix.cons_val_zero, Matrix.cons_val_one, hd_g00_1, hd_g11_0, hd_g11_1, hd_g01, hd_g10,
      partialDeriv_const, zero_mul, mul_zero, add_zero, zero_add, sub_zero]
    field_simp [hbne, hQ, hσ, Real.pi_ne_zero, hsne]
    simp only [mul_zero, zero_mul, zero_sub]
    linear_combination 256 * Q ^ 2 * u 0 * hsq
  refine ⟨h0, h1, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · rw [h0, pullbackPotential_spacetimeZTSlice_zero Q b hbne]
  · rw [h1, pullbackPotential_spacetimeZTSlice_one Q b hbne]

/-! ### 3. Grassmannian Representation, Hidden Time Dependence, and `σ = 0` Locus -/

/-- Explicit real orthonormal `2`-frame in `ℝ³` representing the `zt`-slice electrically charged
ring in the Grassmannian school (`b ≠ 0`):
`e₀ = (b/√(b²+σ²) cos(α τ), b/√(b²+σ²) sin(α τ), σ/√(b²+σ²))` and
`e₁ = (-sin(α τ), cos(α τ), 0)`, where `α = Q / (4π b)`. -/
def ringGrassmannianFrame (b Q : ℝ) (hb : b ≠ 0) (u : Fin 2 → ℝ) :
    finiteOrthonormalFrame ℝ 2 3 :=
  ⟨![![b / Real.sqrt (b ^ 2 + u 0 ^ 2) * Real.cos ((Q / (4 * Real.pi * b)) * u 1),
       b / Real.sqrt (b ^ 2 + u 0 ^ 2) * Real.sin ((Q / (4 * Real.pi * b)) * u 1),
       u 0 / Real.sqrt (b ^ 2 + u 0 ^ 2)],
     ![-Real.sin ((Q / (4 * Real.pi * b)) * u 1),
       Real.cos ((Q / (4 * Real.pi * b)) * u 1), 0]], by
    have hpos : 0 < b ^ 2 + u 0 ^ 2 := ring_sq_add_sq_pos hb (u 0)
    have hsne : Real.sqrt (b ^ 2 + u 0 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hsq : Real.sqrt (b ^ 2 + u 0 ^ 2) ^ 2 = b ^ 2 + u 0 ^ 2 := Real.sq_sqrt hpos.le
    rw [orthonormal_iff_ite]
    intro a b'
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    fin_cases a <;> fin_cases b' <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Pi.star_apply, star_trivial]
    · have htrig : (b / Real.sqrt (b ^ 2 + u 0 ^ 2) *
            Real.cos (Q / (4 * Real.pi * b) * u 1)) *
          (b / Real.sqrt (b ^ 2 + u 0 ^ 2) * Real.cos (Q / (4 * Real.pi * b) * u 1)) +
          (b / Real.sqrt (b ^ 2 + u 0 ^ 2) * Real.sin (Q / (4 * Real.pi * b) * u 1)) *
          (b / Real.sqrt (b ^ 2 + u 0 ^ 2) * Real.sin (Q / (4 * Real.pi * b) * u 1)) +
          u 0 / Real.sqrt (b ^ 2 + u 0 ^ 2) * (u 0 / Real.sqrt (b ^ 2 + u 0 ^ 2)) =
          (b ^ 2 + u 0 ^ 2) / Real.sqrt (b ^ 2 + u 0 ^ 2) ^ 2 := by
        linear_combination (b / Real.sqrt (b ^ 2 + u 0 ^ 2)) ^ 2 *
          Real.cos_sq_add_sin_sq (Q / (4 * Real.pi * b) * u 1)
      rw [htrig, hsq, div_self hpos.ne']
    · ring
    · ring
    · linear_combination Real.sin_sq_add_cos_sq (Q / (4 * Real.pi * b) * u 1)⟩

@[simp]
theorem ringGrassmannianFrame_zero (b Q : ℝ) (hb : b ≠ 0) (u : Fin 2 → ℝ) :
    (ringGrassmannianFrame b Q hb u).1 0 =
      ![b / Real.sqrt (b ^ 2 + u 0 ^ 2) * Real.cos ((Q / (4 * Real.pi * b)) * u 1),
        b / Real.sqrt (b ^ 2 + u 0 ^ 2) * Real.sin ((Q / (4 * Real.pi * b)) * u 1),
        u 0 / Real.sqrt (b ^ 2 + u 0 ^ 2)] := by rfl

@[simp]
theorem ringGrassmannianFrame_one (b Q : ℝ) (hb : b ≠ 0) (u : Fin 2 → ℝ) :
    (ringGrassmannianFrame b Q hb u).1 1 =
      ![-Real.sin ((Q / (4 * Real.pi * b)) * u 1),
        Real.cos ((Q / (4 * Real.pi * b)) * u 1), 0] := by rfl

/-- Global `C^∞` smoothness of every component of `ringGrassmannianFrame` when `b ≠ 0`. -/
theorem contDiff_ringGrassmannianFrame (b Q : ℝ) (hb : b ≠ 0) (a : Fin 2) (r : Fin 3) :
    ContDiff ℝ ∞ (fun u ↦ (ringGrassmannianFrame b Q hb u).1 a r) := by
  have hp0 : ContDiff ℝ ∞ (fun u : Fin 2 → ℝ ↦ u 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).contDiff
  have hθ : ContDiff ℝ ∞ (fun u : Fin 2 → ℝ ↦ (Q / (4 * Real.pi * b)) * u 1) :=
    contDiff_const.mul
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).contDiff
  have hsqrt : ContDiff ℝ ∞ (fun u : Fin 2 → ℝ ↦ Real.sqrt (b ^ 2 + u 0 ^ 2)) :=
    (contDiff_const.add (hp0.pow 2)).sqrt fun u ↦ (ring_sq_add_sq_pos hb (u 0)).ne'
  have hsne : ∀ u : Fin 2 → ℝ, Real.sqrt (b ^ 2 + u 0 ^ 2) ≠ 0 := fun u ↦
    (Real.sqrt_pos.mpr (ring_sq_add_sq_pos hb (u 0))).ne'
  fin_cases a <;> fin_cases r
  · exact (contDiff_const.div hsqrt hsne).mul (Real.contDiff_cos.comp hθ)
  · exact (contDiff_const.div hsqrt hsne).mul (Real.contDiff_sin.comp hθ)
  · exact hp0.div hsqrt hsne
  · exact (Real.contDiff_sin.comp hθ).neg
  · exact Real.contDiff_cos.comp hθ
  · exact contDiff_const

/-- Exact proportionality between the coordinate tangent vectors of `ringParaboloidImmersion` and
the orthonormal basis vectors of `ringGrassmannianFrame`. -/
theorem coordTangents_ringParaboloidImmersion_eq_smul_frame (b Q : ℝ) (hb : b ≠ 0)
    (u : Fin 2 → ℝ) :
    coordTangents (ringParaboloidImmersion b Q) u 0 =
        (Real.sqrt (b ^ 2 + u 0 ^ 2) / (2 * b ^ 2)) •
          (ringGrassmannianFrame b Q hb u).1 0 ∧
      coordTangents (ringParaboloidImmersion b Q) u 1 =
        (Q * u 0 / (8 * Real.pi * b ^ 2)) • (ringGrassmannianFrame b Q hb u).1 1 := by
  have hsne : Real.sqrt (b ^ 2 + u 0 ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (ring_sq_add_sq_pos hb (u 0))).ne'
  constructor <;> ext r <;> fin_cases r <;>
    simp [coordTangents_ringParaboloidImmersion_zero b Q hb,
      coordTangents_ringParaboloidImmersion_one b Q hb] <;>
    field_simp [hb, hsne]

/-- On the regular locus (`0 < b`, `Q ≠ 0`, `u 0 ≠ 0`), the coordinate tangent vectors of
`ringParaboloidImmersion` are linearly independent and span the exact same Grassmannian `2`-plane
as `ringGrassmannianFrame`. -/
theorem frameSpan_ringGrassmannianFrame_eq_coordTangents (b Q : ℝ) (u : Fin 2 → ℝ)
    (hb : 0 < b) (hQ : Q ≠ 0) (hσ : u 0 ≠ 0) :
    ∃ hlin : LinearIndependent ℝ (coordTangents (ringParaboloidImmersion b Q) u),
      finiteGrassmannian.frameSpan
          (ringGrassmannianFrame b Q hb.ne' u).toFullRankFrame =
        finiteGrassmannian.frameSpan
          ⟨coordTangents (ringParaboloidImmersion b Q) u, hlin⟩ := by
  have hbne : b ≠ 0 := hb.ne'
  have ha : Real.sqrt (b ^ 2 + u 0 ^ 2) / (2 * b ^ 2) ≠ 0 :=
    div_ne_zero (Real.sqrt_pos.mpr (ring_sq_add_sq_pos hbne (u 0))).ne'
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hbne))
  have hc : Q * u 0 / (8 * Real.pi * b ^ 2) ≠ 0 :=
    div_ne_zero (mul_ne_zero hQ hσ)
      (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (pow_ne_zero 2 hbne))
  let A : GL (Fin 2) ℝ := diag2GL ha hc
  let f : finiteFullRankFrame ℝ 2 3 := (ringGrassmannianFrame b Q hbne u).toFullRankFrame
  have hsmul : (A • f).1 = coordTangents (ringParaboloidImmersion b Q) u := by
    ext j r
    have hprop := coordTangents_ringParaboloidImmersion_eq_smul_frame b Q hbne u
    revert j
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [finiteFullRankFrame.coe_smul]; dsimp only
      rw [Fin.sum_univ_two, hprop.1]
      fin_cases r <;> simp [A, diag2GL, f, finiteOrthonormalFrame.coe_toFullRankFrame]
    · rw [finiteFullRankFrame.coe_smul]; dsimp only
      rw [Fin.sum_univ_two, hprop.2]
      fin_cases r <;> simp [A, diag2GL, f, finiteOrthonormalFrame.coe_toFullRankFrame]
  refine ⟨hsmul ▸ (A • f).2, ?_⟩
  have hfr : (⟨coordTangents (ringParaboloidImmersion b Q) u, hsmul ▸ (A • f).2⟩ :
      finiteFullRankFrame ℝ 2 3) = A • f := Subtype.ext hsmul.symm
  rw [hfr, finiteGrassmannian.frameSpan_smul]

/-- Exact `SO(2)` vector potential of `ringGrassmannianFrame` (`b ≠ 0`): `A_σ = 0` and
`A_τ = Q / (4π √(b² + σ²))`, matching `pullbackPotential` on the `zt`-slice identically. -/
theorem so2VectorPotential_ringGrassmannianFrame (b Q : ℝ) (hb : b ≠ 0) (u : Fin 2 → ℝ) :
    so2VectorPotential (ringGrassmannianFrame b Q hb) 0 u = 0 ∧
      so2VectorPotential (ringGrassmannianFrame b Q hb) 1 u =
        Q / (4 * Real.pi * Real.sqrt (b ^ 2 + u 0 ^ 2)) ∧
      ∀ j : Fin 2, so2VectorPotential (ringGrassmannianFrame b Q hb) j u =
        pullbackPotential spacetimeZTSlice (ringAxisPotential Q b) j u := by
  let α := Q / (4 * Real.pi * b)
  have hd : ∀ a r, DifferentiableAt ℝ (fun y ↦ (ringGrassmannianFrame b Q hb y).1 a r) u :=
    fun a r ↦ ((contDiff_ringGrassmannianFrame b Q hb a r).differentiable
      (by simp)).differentiableAt
  have hrad : HasDerivAt (fun s : ℝ ↦ b / Real.sqrt (b ^ 2 + s ^ 2))
      (-(b * u 0 / ((b ^ 2 + u 0 ^ 2) * Real.sqrt (b ^ 2 + u 0 ^ 2)))) (u 0) := by
    have hpos := ring_sq_add_sq_pos hb (u 0)
    have hne : b ^ 2 + u 0 ^ 2 ≠ 0 := hpos.ne'
    have hsne : Real.sqrt (b ^ 2 + u 0 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hquad : HasDerivAt (fun s : ℝ ↦ b ^ 2 + s ^ 2) (2 * u 0) (u 0) :=
      ((hasDerivAt_pow 2 (u 0)).const_add (b ^ 2)).congr_deriv (by simp)
    have hdiv := (hasDerivAt_const (u 0) b).div (hquad.sqrt hne) hsne
    convert hdiv using 1
    field_simp [hsne]
    rw [Real.sq_sqrt hpos.le]
    ring
  have hcos_0 : partialDeriv (fun y ↦ (ringGrassmannianFrame b Q hb y).1 0 0) 0 u =
      -(b * u 0 / ((b ^ 2 + u 0 ^ 2) * Real.sqrt (b ^ 2 + u 0 ^ 2))) *
        Real.cos (α * u 1) := by
    simp only [ringGrassmannianFrame_zero, Matrix.cons_val_zero]
    exact partialDeriv_mul_coords_zero u hrad (hasDerivAt_cos_mul α (u 1))
  have hsin_0 : partialDeriv (fun y ↦ (ringGrassmannianFrame b Q hb y).1 0 1) 0 u =
      -(b * u 0 / ((b ^ 2 + u 0 ^ 2) * Real.sqrt (b ^ 2 + u 0 ^ 2))) *
        Real.sin (α * u 1) := by
    simp only [ringGrassmannianFrame_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact partialDeriv_mul_coords_zero u hrad (hasDerivAt_sin_mul α (u 1))
  have hcos_1 : partialDeriv (fun y ↦ (ringGrassmannianFrame b Q hb y).1 0 0) 1 u =
      (b / Real.sqrt (b ^ 2 + u 0 ^ 2)) * (-α * Real.sin (α * u 1)) := by
    simp only [ringGrassmannianFrame_zero, Matrix.cons_val_zero]
    exact partialDeriv_mul_coords_one u hrad (hasDerivAt_cos_mul α (u 1))
  have hsin_1 : partialDeriv (fun y ↦ (ringGrassmannianFrame b Q hb y).1 0 1) 1 u =
      (b / Real.sqrt (b ^ 2 + u 0 ^ 2)) * (α * Real.cos (α * u 1)) := by
    simp only [ringGrassmannianFrame_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact partialDeriv_mul_coords_one u hrad (hasDerivAt_sin_mul α (u 1))
  have h0 : so2VectorPotential (ringGrassmannianFrame b Q hb) 0 u = 0 := by
    rw [so2VectorPotential_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three, partialDeriv_frameVec_apply (hd 0) 0,
      partialDeriv_frameVec_apply (hd 0) 1, partialDeriv_frameVec_apply (hd 0) 2]
    simp only [frameVec_apply, Pi.star_apply, star_trivial, ringGrassmannianFrame_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, hcos_0, hsin_0]
    ring
  have h1 : so2VectorPotential (ringGrassmannianFrame b Q hb) 1 u =
      Q / (4 * Real.pi * Real.sqrt (b ^ 2 + u 0 ^ 2)) := by
    rw [so2VectorPotential_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_three, partialDeriv_frameVec_apply (hd 0) 0,
      partialDeriv_frameVec_apply (hd 0) 1, partialDeriv_frameVec_apply (hd 0) 2]
    simp only [frameVec_apply, Pi.star_apply, star_trivial, ringGrassmannianFrame_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, hcos_1, hsin_1]
    have hlin :
        b / Real.sqrt (b ^ 2 + u 0 ^ 2) * (-α * Real.sin (α * u 1)) * -Real.sin (α * u 1) +
            b / Real.sqrt (b ^ 2 + u 0 ^ 2) * (α * Real.cos (α * u 1)) * Real.cos (α * u 1) +
            partialDeriv (fun y ↦ (ringGrassmannianFrame b Q hb y).1 0 2) 1 u * 0 =
          b * α / Real.sqrt (b ^ 2 + u 0 ^ 2) := by
      rw [mul_zero, add_zero]
      linear_combination (b * α / Real.sqrt (b ^ 2 + u 0 ^ 2)) * Real.sin_sq_add_cos_sq (α * u 1)
    dsimp only [α] at hlin ⊢
    rw [hlin]
    field_simp [hb, Real.pi_ne_zero]
  refine ⟨h0, h1, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · rw [h0, pullbackPotential_spacetimeZTSlice_zero Q b hb]
  · rw [h1, pullbackPotential_spacetimeZTSlice_one Q b hb]

/-- Complexified Grassmannian gauge connection of `ringGrassmannianFrame` (`b ≠ 0`): `A_σ = 0`
and `A_τ = (Q / (4π √(b² + σ²))) • so2Gen`. -/
theorem grassmannianConn_ringGrassmannianFrame (b Q : ℝ) (hb : b ≠ 0) (u : Fin 2 → ℝ) :
    grassmannianConn (complexifyFrame ∘ ringGrassmannianFrame b Q hb) 0 u = 0 ∧
      grassmannianConn (complexifyFrame ∘ ringGrassmannianFrame b Q hb) 1 u =
        ((Q / (4 * Real.pi * Real.sqrt (b ^ 2 + u 0 ^ 2)) : ℝ) : ℂ) • so2Gen := by
  have hd : ∀ a r, DifferentiableAt ℝ (fun y ↦ (ringGrassmannianFrame b Q hb y).1 a r) u :=
    fun a r ↦ ((contDiff_ringGrassmannianFrame b Q hb a r).differentiable
      (by simp)).differentiableAt
  have hdc : ∀ a r, DifferentiableAt ℝ
      (fun y ↦ ((complexifyFrame ∘ ringGrassmannianFrame b Q hb) y).1 a r) u :=
    fun a r ↦ by
      simp only [Function.comp_apply, complexifyFrame_apply]
      exact Complex.ofRealCLM.differentiableAt.comp u (hd a r)
  have hconn : ∀ μ a b',
      grassmannianConn (complexifyFrame ∘ ringGrassmannianFrame b Q hb) μ u a b' =
        Complex.I * (realFrameConn (ringGrassmannianFrame b Q hb) μ u a b' : ℂ) := by
    intro μ a b'
    rw [grassmannianConn_apply, realFrameConn_apply, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct, Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [partialDeriv_frameVec_apply (hdc b') r, partialDeriv_frameVec_apply (hd b') r]
    have hcomp :
        partialDeriv (fun y ↦ ((ringGrassmannianFrame b Q hb y).1 b' r : ℂ)) μ u =
          ((partialDeriv (fun y ↦ (ringGrassmannianFrame b Q hb y).1 b' r) μ u : ℝ) : ℂ) := by
      have h : HasFDerivAt (fun y ↦ ((ringGrassmannianFrame b Q hb y).1 b' r : ℂ))
          (Complex.ofRealCLM.comp
            (fderiv ℝ (fun y ↦ (ringGrassmannianFrame b Q hb y).1 b' r) u)) u :=
        Complex.ofRealCLM.hasFDerivAt.comp u (hd b' r).hasFDerivAt
      rw [partialDeriv_def, partialDeriv_def, h.fderiv]
      rfl
    simp only [Function.comp_apply, frameVec_apply, complexifyFrame_apply, Pi.star_apply,
      RCLike.star_def, Complex.conj_ofReal, star_trivial, Complex.ofReal_mul]
    rw [hcomp]
  have hso2 := so2VectorPotential_ringGrassmannianFrame b Q hb u
  constructor
  · ext a b'
    rw [hconn 0 a b', Matrix.zero_apply]
    revert a b'
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · rw [realFrameConn_self_eq_zero hd 0]; simp
    · have h01 : realFrameConn (ringGrassmannianFrame b Q hb) 0 u 0 1 = 0 := by
        have h := so2VectorPotential_eq_neg_realFrameConn (μ := 0) hd
        linarith [hso2.1]
      rw [h01]; simp
    · have h10 : realFrameConn (ringGrassmannianFrame b Q hb) 0 u 1 0 = 0 := by
        rw [realFrameConn_apply, ← so2VectorPotential_def]; exact hso2.1
      rw [h10]; simp
    · rw [realFrameConn_self_eq_zero hd 1]; simp
  · ext a b'
    rw [hconn 1 a b', Matrix.smul_apply, smul_eq_mul, so2Gen_apply]
    revert a b'
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · rw [realFrameConn_self_eq_zero hd 0]; simp
    · have h01 : realFrameConn (ringGrassmannianFrame b Q hb) 1 u 0 1 =
          -(Q / (4 * Real.pi * Real.sqrt (b ^ 2 + u 0 ^ 2))) := by
        have h := so2VectorPotential_eq_neg_realFrameConn (μ := 1) hd
        linarith [hso2.2.1]
      rw [h01]; simp; ring
    · have h10 : realFrameConn (ringGrassmannianFrame b Q hb) 1 u 1 0 =
          Q / (4 * Real.pi * Real.sqrt (b ^ 2 + u 0 ^ 2)) := by
        rw [realFrameConn_apply, ← so2VectorPotential_def]; exact hso2.2.1
      rw [h10]; simp; ring
    · rw [realFrameConn_self_eq_zero hd 1]; simp

private lemma frameProjectorMat_ring_zero_two_eq (b Q : ℝ) (hb : b ≠ 0) (y : Fin 2 → ℝ) :
    frameProjectorMat (complexifyFrame (ringGrassmannianFrame b Q hb y)) 0 2 =
      (((b * y 0 / (b ^ 2 + y 0 ^ 2)) * Real.cos ((Q / (4 * Real.pi * b)) * y 1) : ℝ) : ℂ) := by
  have hpos := ring_sq_add_sq_pos hb (y 0)
  have hsq : Real.sqrt (b ^ 2 + y 0 ^ 2) ^ 2 = b ^ 2 + y 0 ^ 2 := Real.sq_sqrt hpos.le
  simp only [frameProjectorMat_apply, Fin.sum_univ_two, complexifyFrame_apply,
    ringGrassmannianFrame_zero, ringGrassmannianFrame_one, Matrix.cons_val_zero,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, RCLike.star_def, Complex.conj_ofReal,
    Complex.ofReal_zero, mul_zero, add_zero, ← Complex.ofReal_mul]
  congr 1
  field_simp [(Real.sqrt_pos.mpr hpos).ne']
  rw [hsq]

private lemma frameProjectorMat_ring_one_two_eq (b Q : ℝ) (hb : b ≠ 0) (y : Fin 2 → ℝ) :
    frameProjectorMat (complexifyFrame (ringGrassmannianFrame b Q hb y)) 1 2 =
      (((b * y 0 / (b ^ 2 + y 0 ^ 2)) * Real.sin ((Q / (4 * Real.pi * b)) * y 1) : ℝ) : ℂ) := by
  have hpos := ring_sq_add_sq_pos hb (y 0)
  have hsq : Real.sqrt (b ^ 2 + y 0 ^ 2) ^ 2 = b ^ 2 + y 0 ^ 2 := Real.sq_sqrt hpos.le
  simp only [frameProjectorMat_apply, Fin.sum_univ_two, complexifyFrame_apply,
    ringGrassmannianFrame_zero, ringGrassmannianFrame_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, RCLike.star_def,
    Complex.conj_ofReal, Complex.ofReal_zero, mul_zero, add_zero, ← Complex.ofReal_mul]
  congr 1
  field_simp [(Real.sqrt_pos.mpr hpos).ne']
  rw [hsq]

/-- Exact `(0, 2)` entry of the time derivative `∂_τ P` of the charged-ring Grassmannian projector:
`∂_τ P_{02}(σ, τ) = -Q σ / (4π (b² + σ²)) * sin(Q τ / (4π b))`. -/
theorem matPartialDeriv_frameProjectorMat_ring_zero_two (b Q : ℝ) (hb : b ≠ 0) (u : Fin 2 → ℝ) :
    matPartialDeriv
        (fun y ↦ frameProjectorMat (complexifyFrame (ringGrassmannianFrame b Q hb y))) 1 u 0 2 =
      ((-(Q * u 0 / (4 * Real.pi * (b ^ 2 + u 0 ^ 2))) *
        Real.sin ((Q / (4 * Real.pi * b)) * u 1) : ℝ) : ℂ) := by
  let α := Q / (4 * Real.pi * b)
  have hfun : (fun y ↦ frameProjectorMat (complexifyFrame (ringGrassmannianFrame b Q hb y)) 0 2) =
      fun y ↦ ((b * y 0 / (b ^ 2 + y 0 ^ 2) : ℝ) : ℂ) * ((Real.cos (α * y 1) : ℝ) : ℂ) := by
    ext y
    rw [frameProjectorMat_ring_zero_two_eq, Complex.ofReal_mul]
  rw [matPartialDeriv_apply, hfun, partialDeriv_mul_coords_one u
    (hasDerivAt_div_sq_add hb).ofReal_comp (hasDerivAt_cos_mul α (u 1)).ofReal_comp]
  rw [← Complex.ofReal_mul]
  congr 1
  dsimp only [α]
  field_simp [hb, Real.pi_ne_zero]

/-- Exact `(1, 2)` entry of the time derivative `∂_τ P` of the charged-ring Grassmannian projector:
`∂_τ P_{12}(σ, τ) = Q σ / (4π (b² + σ²)) * cos(Q τ / (4π b))`. -/
theorem matPartialDeriv_frameProjectorMat_ring_one_two (b Q : ℝ) (hb : b ≠ 0) (u : Fin 2 → ℝ) :
    matPartialDeriv
        (fun y ↦ frameProjectorMat (complexifyFrame (ringGrassmannianFrame b Q hb y))) 1 u 1 2 =
      (((Q * u 0 / (4 * Real.pi * (b ^ 2 + u 0 ^ 2))) *
        Real.cos ((Q / (4 * Real.pi * b)) * u 1) : ℝ) : ℂ) := by
  let α := Q / (4 * Real.pi * b)
  have hfun : (fun y ↦ frameProjectorMat (complexifyFrame (ringGrassmannianFrame b Q hb y)) 1 2) =
      fun y ↦ ((b * y 0 / (b ^ 2 + y 0 ^ 2) : ℝ) : ℂ) * ((Real.sin (α * y 1) : ℝ) : ℂ) := by
    ext y
    rw [frameProjectorMat_ring_one_two_eq, Complex.ofReal_mul]
  rw [matPartialDeriv_apply, hfun, partialDeriv_mul_coords_one u
    (hasDerivAt_div_sq_add hb).ofReal_comp (hasDerivAt_sin_mul α (u 1)).ofReal_comp]
  rw [← Complex.ofReal_mul]
  congr 1
  dsimp only [α]
  field_simp [hb, Real.pi_ne_zero]

/-- On the ring plane `σ = 0` (`u 0 = 0`, `b ≠ 0`), the Grassmannian projector equals the constant
horizontal plane `diag(1, 1, 0)`. -/
theorem frameProjectorMat_ring_sigma_zero (b Q : ℝ) (hb : b ≠ 0) {u : Fin 2 → ℝ} (hσ : u 0 = 0) :
    frameProjectorMat (ringGrassmannianFrame b Q hb u) = Matrix.diagonal ![1, 1, 0] := by
  have hpos := ring_sq_add_sq_pos hb (u 0)
  have hsq : Real.sqrt (b ^ 2 + u 0 ^ 2) ^ 2 = b ^ 2 + u 0 ^ 2 := Real.sq_sqrt hpos.le
  have hbdiv : (b / Real.sqrt (b ^ 2 + 0 ^ 2)) ^ 2 = 1 := by
    rw [div_pow, show Real.sqrt (b ^ 2 + 0 ^ 2) ^ 2 = b ^ 2 by simpa [hσ] using hsq]
    exact div_self (sq_pos_of_ne_zero hb).ne'
  ext i j
  rw [frameProjectorMat_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      ringGrassmannianFrame_zero, ringGrassmannianFrame_one, star_trivial,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
      Fin.reduceEq, not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hσ, zero_div, mul_zero, zero_mul,
      add_zero]
  · linear_combination Real.cos (Q / (4 * Real.pi * b) * u 1) ^ 2 * hbdiv +
      Real.cos_sq_add_sin_sq (Q / (4 * Real.pi * b) * u 1)
  · linear_combination Real.cos (Q / (4 * Real.pi * b) * u 1) *
      Real.sin (Q / (4 * Real.pi * b) * u 1) * hbdiv
  · linear_combination Real.sin (Q / (4 * Real.pi * b) * u 1) *
      Real.cos (Q / (4 * Real.pi * b) * u 1) * hbdiv
  · linear_combination Real.sin (Q / (4 * Real.pi * b) * u 1) ^ 2 * hbdiv +
      Real.sin_sq_add_cos_sq (Q / (4 * Real.pi * b) * u 1)

/-- Complexified form of `frameProjectorMat_ring_sigma_zero`: at `u 0 = 0`,
`frameProjectorMat (complexifyFrame (ringGrassmannianFrame b Q hb u)) = diag(1, 1, 0)`. -/
theorem frameProjectorMat_complexify_ring_sigma_zero (b Q : ℝ) (hb : b ≠ 0) {u : Fin 2 → ℝ}
    (hσ : u 0 = 0) :
    frameProjectorMat (complexifyFrame (ringGrassmannianFrame b Q hb u)) =
      Matrix.diagonal ![1, 1, 0] := by
  have hr := frameProjectorMat_ring_sigma_zero b Q hb hσ
  ext i j
  have hij := congr_fun (congr_fun hr i) j
  simp only [frameProjectorMat_apply, complexifyFrame_apply, RCLike.star_def,
    Complex.conj_ofReal, star_trivial, ← Complex.ofReal_mul, ← Complex.ofReal_sum] at hij ⊢
  rw [hij]
  fin_cases i <;> fin_cases j <;> simp

/-- Hidden time dependence of the charged-ring Grassmannian projector (`b ≠ 0`):
`∂_τ P ≠ 0 ↔ Q * u 0 ≠ 0 ↔ ringElectricFieldZ Q b (u 0) ≠ 0`, and in particular `∂_τ P = 0` at
the ring plane `u 0 = 0`. -/
theorem matPartialDeriv_frameProjectorMat_ring_ne_zero_iff (b Q : ℝ) (hb : b ≠ 0)
    (u : Fin 2 → ℝ) :
    (matPartialDeriv
        (fun y ↦ frameProjectorMat (complexifyFrame (ringGrassmannianFrame b Q hb y))) 1 u ≠ 0 ↔
      Q * u 0 ≠ 0) ∧
    (matPartialDeriv
        (fun y ↦ frameProjectorMat (complexifyFrame (ringGrassmannianFrame b Q hb y))) 1 u ≠ 0 ↔
      ringElectricFieldZ Q b (u 0) ≠ 0) := by
  let P := fun y ↦ frameProjectorMat (complexifyFrame (ringGrassmannianFrame b Q hb y))
  have hdiff : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y ↦ P y i j) u := by
    intro i j
    have hP : (fun y ↦ P y i j) = fun y ↦
        (((ringGrassmannianFrame b Q hb y).1 0 i * (ringGrassmannianFrame b Q hb y).1 0 j +
          (ringGrassmannianFrame b Q hb y).1 1 i *
            (ringGrassmannianFrame b Q hb y).1 1 j : ℝ) : ℂ) := by
      ext y
      simp only [P, frameProjectorMat_apply, Fin.sum_univ_two, complexifyFrame_apply,
        RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    rw [hP]
    exact Complex.ofRealCLM.differentiableAt.comp u
      ((((contDiff_ringGrassmannianFrame b Q hb 0 i).differentiable
          (by simp)).differentiableAt.mul
        ((contDiff_ringGrassmannianFrame b Q hb 0 j).differentiable
          (by simp)).differentiableAt).add
        (((contDiff_ringGrassmannianFrame b Q hb 1 i).differentiable
          (by simp)).differentiableAt.mul
        ((contDiff_ringGrassmannianFrame b Q hb 1 j).differentiable
          (by simp)).differentiableAt))
  have hiff1 : matPartialDeriv P 1 u ≠ 0 ↔ Q * u 0 ≠ 0 := by
    constructor
    · intro hne hzero
      apply hne
      ext i j
      rw [matPartialDeriv_apply, Matrix.zero_apply]
      rcases mul_eq_zero.mp hzero with hQ0 | hσ0
      · subst hQ0
        refine partialDeriv_one_eq_zero_of_const (hdiff i j) (c := P ![u 0, 0] i j) fun s ↦ ?_
        simp [P, ringGrassmannianFrame_zero, ringGrassmannianFrame_one]
      · refine partialDeriv_one_eq_zero_of_const (hdiff i j)
          (c := (Matrix.diagonal ![1, 1, 0] : Matrix (Fin 3) (Fin 3) ℂ) i j) fun s ↦ ?_
        dsimp only [P]
        rw [frameProjectorMat_complexify_ring_sigma_zero b Q hb (u := ![u 0, s]) hσ0]
    · intro hQu hzero
      have h02 := congr_fun (congr_fun hzero 0) 2
      have h12 := congr_fun (congr_fun hzero 1) 2
      rw [matPartialDeriv_frameProjectorMat_ring_zero_two, Matrix.zero_apply,
        Complex.ofReal_eq_zero, neg_mul, neg_eq_zero] at h02
      rw [matPartialDeriv_frameProjectorMat_ring_one_two, Matrix.zero_apply,
        Complex.ofReal_eq_zero] at h12
      have hden : 4 * Real.pi * (b ^ 2 + u 0 ^ 2) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
          (ring_sq_add_sq_pos hb (u 0)).ne'
      have hcoef : Q * u 0 / (4 * Real.pi * (b ^ 2 + u 0 ^ 2)) ≠ 0 := div_ne_zero hQu hden
      have hsin : Real.sin ((Q / (4 * Real.pi * b)) * u 1) = 0 :=
        (mul_eq_zero.mp h02).resolve_left hcoef
      have hcos : Real.cos ((Q / (4 * Real.pi * b)) * u 1) = 0 :=
        (mul_eq_zero.mp h12).resolve_left hcoef
      nlinarith [Real.sin_sq_add_cos_sq ((Q / (4 * Real.pi * b)) * u 1)]
  have hEz : ringElectricFieldZ Q b (u 0) ≠ 0 ↔ Q * u 0 ≠ 0 := by
    rw [ringElectricFieldZ_def]
    have hden : 4 * Real.pi * (b ^ 2 + u 0 ^ 2) ^ ((3 : ℝ) / 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
        (Real.rpow_pos_of_pos (ring_sq_add_sq_pos hb (u 0)) _).ne'
    simp [hden]
  exact ⟨hiff1, hiff1.trans hEz.symm⟩

/-! ### 4. Kaluza–Klein Ring Immersion and `τ`-Periodicity -/

private lemma differentiableAt_spacetimeZTSlice (u : Fin 2 → ℝ) :
    DifferentiableAt ℝ spacetimeZTSlice u := by
  refine differentiableAt_pi.mpr fun μ ↦ ?_; fin_cases μ
  exacts [(differentiableAt_pi.mp differentiableAt_id) 1, differentiableAt_const _,
    differentiableAt_const _, (differentiableAt_pi.mp differentiableAt_id) 0]

private lemma sliceLorentzMetric_spacetimeZTSlice (u : Fin 2 → ℝ) :
    sliceLorentzMetric spacetimeZTSlice u = Matrix.diagonal ![1, -1] := by
  have hd := differentiableAt_spacetimeZTSlice u
  have hp00 : partialDeriv (fun z : Fin 2 → ℝ ↦ z 0) 0 u = 1 :=
    partialDeriv_coord_same 0 u (hasDerivAt_id (u 0))
  have hp01 : partialDeriv (fun z : Fin 2 → ℝ ↦ z 0) 1 u = 0 :=
    partialDeriv_coord_ne (by decide : (0 : Fin 2) ≠ 1) u (hasDerivAt_id (u 0))
  have hp10 : partialDeriv (fun z : Fin 2 → ℝ ↦ z 1) 0 u = 0 :=
    partialDeriv_coord_ne (by decide : (1 : Fin 2) ≠ 0) u (hasDerivAt_id (u 1))
  have hp11 : partialDeriv (fun z : Fin 2 → ℝ ↦ z 1) 1 u = 1 :=
    partialDeriv_coord_same 1 u (hasDerivAt_id (u 1))
  have h0 : partialDeriv spacetimeZTSlice 0 u = ![0, 0, 0, 1] := by
    ext μ; rw [partialDeriv_pi_apply hd μ]; fin_cases μ
    exacts [hp10, partialDeriv_const _ _ _, partialDeriv_const _ _ _, hp00]
  have h1 : partialDeriv spacetimeZTSlice 1 u = ![1, 0, 0, 0] := by
    ext μ; rw [partialDeriv_pi_apply hd μ]; fin_cases μ
    exacts [hp11, partialDeriv_const _ _ _, partialDeriv_const _ _ _, hp01]
  ext i j; rw [sliceLorentzMetric_apply]; fin_cases i <;> fin_cases j
  · simp [h0, lorentzInner_apply, Fin.sum_univ_four, lorentzSign_def]
  · simp [h0, h1, lorentzInner_apply, Fin.sum_univ_four, lorentzSign_def]
  · simp [h0, h1, lorentzInner_apply, Fin.sum_univ_four, lorentzSign_def]
  · simp [h1, lorentzInner_apply, Fin.sum_univ_four, lorentzSign_def]

/-- Kaluza–Klein ring immersion of `ringGrassmannianFrame` (`b ≠ 0`) along the `zt`-slice: for
every `R ≠ 0`, `g_{55} = 1`, `g_{σ5} = 0`, `g_{τ5} = R Q / (4π √(b² + σ²))`, and the
slice-induced 3D metric agrees uniformly to `O(R²)` with `kaluzaKleinMetric` over the pulled-back
`zt`-slice base metric `diag(1, -1)`. -/
theorem kkInducedMetric_ring (b Q : ℝ) (hb : b ≠ 0) :
    (∀ R : ℝ, R ≠ 0 → ∀ z : Fin 3 → ℝ,
      kkSliceInducedMetric spacetimeZTSlice (ringGrassmannianFrame b Q hb) R z 2 2 = 1 ∧
        kkSliceInducedMetric spacetimeZTSlice (ringGrassmannianFrame b Q hb) R z 0 2 = 0 ∧
        kkSliceInducedMetric spacetimeZTSlice (ringGrassmannianFrame b Q hb) R z 1 2 =
          R * (Q / (4 * Real.pi * Real.sqrt (b ^ 2 + z 0 ^ 2)))) ∧
      ∀ u : Fin 2 → ℝ, ∃ C ≥ 0, ∀ (A B : Fin 3) (R : ℝ), R ≠ 0 → ∀ x5 : ℝ,
        |kkSliceInducedMetric spacetimeZTSlice
              (ringGrassmannianFrame b Q hb) R (Fin.snoc u x5) A B -
            kaluzaKleinMetric (Matrix.diagonal ![1, -1]) R
              (fun j ↦ pullbackPotential spacetimeZTSlice (ringAxisPotential Q b) j u) A B| ≤
          C * R ^ 2 := by
  have hd : ∀ u : Fin 2 → ℝ, ∀ a : Fin 2, ∀ r : Fin 3,
      DifferentiableAt ℝ (fun y ↦ (ringGrassmannianFrame b Q hb y).1 a r) u :=
    fun u a r ↦ ((contDiff_ringGrassmannianFrame b Q hb a r).differentiable
      (by simp)).differentiableAt
  have h2pos : (0 : ℕ) < 2 := by decide
  have h4pos : (0 : ℕ) < 4 := by decide
  constructor
  · intro R hR z
    have hlast : (2 : Fin 3) = Fin.last 2 := rfl
    have h0 : (0 : Fin 3) = (0 : Fin 2).castSucc := rfl
    have h1 : (1 : Fin 3) = (1 : Fin 2).castSucc := rfl
    have hφ := differentiableAt_spacetimeZTSlice (fun ν : Fin 2 ↦ z ν.castSucc)
    have hso2 :=
      so2VectorPotential_ringGrassmannianFrame b Q hb (fun ν : Fin 2 ↦ z ν.castSucc)
    refine ⟨?_, ?_, ?_⟩
    · rw [hlast]
      exact kkSliceInducedMetric_last_last h2pos h4pos hR hφ (hd _)
    · rw [h0, hlast, kkSliceInducedMetric_castSucc_last h2pos h4pos hR hφ (hd _), hso2.1,
        mul_zero]
    · rw [h1, hlast, kkSliceInducedMetric_castSucc_last h2pos h4pos hR hφ (hd _), hso2.2.1]; rfl
  · intro u
    have hfun : (fun j : Fin 2 ↦ so2VectorPotential (ringGrassmannianFrame b Q hb) j u) =
        fun j : Fin 2 ↦ pullbackPotential spacetimeZTSlice (ringAxisPotential Q b) j u :=
      funext (so2VectorPotential_ringGrassmannianFrame b Q hb u).2.2
    rw [← hfun, ← sliceLorentzMetric_spacetimeZTSlice u]
    exact kkSliceInducedMetric_uniform_bound h2pos h4pos (differentiableAt_spacetimeZTSlice u)
      (hd u)

/-- Every Kaluza–Klein ring vector `kkRingVec (ringGrassmannianFrame b Q hb.ne' u) R x5` (`R ≠ 0`)
lies in the common tangent `2`-plane shared by the hidden-spatial-geometry paraboloid and the
Grassmannian representation when `0 < b`, `Q ≠ 0`, and `u 0 ≠ 0`. -/
theorem toLp_kkRingVec_ring_mem_tangentPlane (b Q R x5 : ℝ) (u : Fin 2 → ℝ)
    (hb : 0 < b) (hQ : Q ≠ 0) (hσ : u 0 ≠ 0) (hR : R ≠ 0) :
    ∃ hlin : LinearIndependent ℝ (coordTangents (ringParaboloidImmersion b Q) u),
      WithLp.toLp 2 (kkRingVec (ringGrassmannianFrame b Q hb.ne' u) R x5) ∈
        (finiteGrassmannian.frameSpan
          ⟨coordTangents (ringParaboloidImmersion b Q) u, hlin⟩).toEuclidean := by
  have _ := hR; obtain ⟨hlin, hspan⟩ :=
    frameSpan_ringGrassmannianFrame_eq_coordTangents b Q u hb hQ hσ
  refine ⟨hlin, ?_⟩
  rw [← hspan]
  exact toLp_kkRingVec_mem_toEuclidean (ringGrassmannianFrame b Q hb.ne' u) R x5

private lemma ring_phase_add_period {b Q : ℝ} (hb : b ≠ 0) (hQ : Q ≠ 0) (τ : ℝ) :
    (Q / (4 * Real.pi * b)) * (τ + 8 * Real.pi ^ 2 * b / Q) =
      (Q / (4 * Real.pi * b)) * τ + 2 * Real.pi := by
  field_simp [hb, hQ, Real.pi_ne_zero]
  ring

/-- `τ`-periodicity of `ringParaboloidImmersion` with period `8π² b / Q` (`b ≠ 0`, `Q ≠ 0`). -/
theorem ringParaboloidImmersion_periodic_tau (b Q : ℝ) (hb : b ≠ 0) (hQ : Q ≠ 0) (σ τ : ℝ) :
    ringParaboloidImmersion b Q ![σ, τ + 8 * Real.pi ^ 2 * b / Q] =
      ringParaboloidImmersion b Q ![σ, τ] := by
  have hph := ring_phase_add_period hb hQ τ
  ext r
  fin_cases r <;>
    simp [ringParaboloidImmersion_def, hph, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- `τ`-periodicity of `ringGrassmannianFrame` with period `8π² b / Q` (`b ≠ 0`, `Q ≠ 0`). -/
theorem ringGrassmannianFrame_periodic_tau (b Q : ℝ) (hb : b ≠ 0) (hQ : Q ≠ 0) (σ τ : ℝ) :
    ringGrassmannianFrame b Q hb ![σ, τ + 8 * Real.pi ^ 2 * b / Q] =
      ringGrassmannianFrame b Q hb ![σ, τ] := by
  have hph := ring_phase_add_period hb hQ τ
  apply Subtype.ext
  ext a r
  fin_cases a <;> fin_cases r <;>
    simp [ringGrassmannianFrame_zero, ringGrassmannianFrame_one, hph, Real.cos_add_two_pi,
      Real.sin_add_two_pi]

/-- `τ`-periodicity of the Grassmannian projector `frameProjectorMat` of `ringGrassmannianFrame`
with period `8π² b / Q` (`b ≠ 0`, `Q ≠ 0`). -/
theorem frameProjectorMat_ring_periodic_tau (b Q : ℝ) (hb : b ≠ 0) (hQ : Q ≠ 0) (σ τ : ℝ) :
    frameProjectorMat (ringGrassmannianFrame b Q hb ![σ, τ + 8 * Real.pi ^ 2 * b / Q]) =
      frameProjectorMat (ringGrassmannianFrame b Q hb ![σ, τ]) := by
  rw [ringGrassmannianFrame_periodic_tau b Q hb hQ σ τ]

/-- `τ`-periodicity of the internal Kaluza–Klein ring vector `kkRingVec` of
`ringGrassmannianFrame` with period `8π² b / Q` (`b ≠ 0`, `Q ≠ 0`, `R ≠ 0`). -/
theorem kkRingVec_ring_periodic_tau (b Q R : ℝ) (hb : b ≠ 0) (hQ : Q ≠ 0) (hR : R ≠ 0)
    (σ τ x5 : ℝ) :
    kkRingVec (ringGrassmannianFrame b Q hb ![σ, τ + 8 * Real.pi ^ 2 * b / Q]) R x5 =
      kkRingVec (ringGrassmannianFrame b Q hb ![σ, τ]) R x5 := by
  have _ := hR; rw [ringGrassmannianFrame_periodic_tau b Q hb hQ σ τ]

/-- `τ`-periodicity of the internal Kaluza–Klein coordinates `Fin.natAdd 2 k` of
`kkImmersion (ringGrassmannianFrame b Q hb) R` with period `8π² b / Q`
(`b ≠ 0`, `Q ≠ 0`, `R ≠ 0`). -/
theorem kkImmersion_ring_periodic_tau (b Q R : ℝ) (hb : b ≠ 0) (hQ : Q ≠ 0) (hR : R ≠ 0)
    (σ τ x5 : ℝ) (k : Fin 3) :
    kkImmersion (ringGrassmannianFrame b Q hb) R ![σ, τ + 8 * Real.pi ^ 2 * b / Q, x5]
        (Fin.natAdd 2 k) =
      kkImmersion (ringGrassmannianFrame b Q hb) R ![σ, τ, x5] (Fin.natAdd 2 k) := by
  have _ := hR; have hinit :
      (fun μ : Fin 2 ↦ (![σ, τ + 8 * Real.pi ^ 2 * b / Q, x5] : Fin 3 → ℝ) μ.castSucc) =
        ![σ, τ + 8 * Real.pi ^ 2 * b / Q] := by
    ext μ; fin_cases μ <;> rfl
  have hinit' : (fun μ : Fin 2 ↦ (![σ, τ, x5] : Fin 3 → ℝ) μ.castSucc) = ![σ, τ] := by
    ext μ; fin_cases μ <;> rfl
  have hlast : (![σ, τ + 8 * Real.pi ^ 2 * b / Q, x5] : Fin 3 → ℝ) (Fin.last 2) = x5 := rfl
  have hlast' : (![σ, τ, x5] : Fin 3 → ℝ) (Fin.last 2) = x5 := rfl
  simp only [kkImmersion_natAdd, hinit, hinit', hlast, hlast',
    ringGrassmannianFrame_periodic_tau b Q hb hQ σ τ]

/-! ### 5. Concrete Non-Vacuity Witness (`b = 1/2`, `Q = 2π`, `σ = 1`, `τ = 0`, `R = 1`) -/

/-- Non-vacuity witness at the paper's numeric parameters `b = 1/2`, `Q = 2π` (Section 5.2,
caption of Fig. 6, line 637, and line 671), evaluated at `σ = 1`, `τ = 0`, `R = 1`: all three
schools simultaneously recover `A_τ = 1 / √5`, the `zt`-slice electric field is
`E_z = -4 / (5 √5) ≠ 0`, the paraboloid point is `(1, 0, 1)` on `z = x² + y²`, the Grassmannian
projector exhibits non-zero hidden time dependence `∂_τ P_{12} = 2 / 5 ≠ 0` while collapsing to
`diag(1, 1, 0)` at `σ = 0`, and the `τ`-period equals `2π`. -/
theorem chargedRing_witness :
    let hb : (0 : ℝ) < 1 / 2 := by norm_num
    let gRing :=
      fun y ↦ tangentMetric (coordTangents (ringParaboloidImmersion (1 / 2) (2 * Real.pi)) y)
    let uRing := ringParaboloidTetrad (1 / 2) (2 * Real.pi)
    let fRing := ringGrassmannianFrame (1 / 2) (2 * Real.pi) hb.ne'
    ringParaboloidImmersion (1 / 2) (2 * Real.pi) ![1, 0] = ![1, 0, 1] ∧
      pullbackPotential spacetimeZTSlice (ringAxisPotential (2 * Real.pi) (1 / 2)) 1 ![1, 0] =
        1 / Real.sqrt 5 ∧
      hsgConnSO2 gRing uRing 1 ![1, 0] = 1 / Real.sqrt 5 ∧
      so2VectorPotential fRing 1 ![1, 0] = 1 / Real.sqrt 5 ∧
      kkSliceInducedMetric spacetimeZTSlice fRing 1 ![1, 0, 0] 1 2 = 1 / Real.sqrt 5 ∧
      abelianFieldStrength
          (pullbackPotential spacetimeZTSlice (ringAxisPotential (2 * Real.pi) (1 / 2))) 0 1
          ![1, 0] = -(4 / (5 * Real.sqrt 5)) ∧
      matPartialDeriv (fun y ↦ frameProjectorMat (complexifyFrame (fRing y))) 1 ![1, 0] 1 2 =
        (2 / 5 : ℂ) ∧
      frameProjectorMat (fRing ![0, 0]) = Matrix.diagonal ![1, 1, 0] ∧
      matPartialDeriv (fun y ↦ frameProjectorMat (complexifyFrame (fRing y))) 1 ![0, 0] = 0 ∧
      8 * Real.pi ^ 2 * (1 / 2 : ℝ) / (2 * Real.pi) = 2 * Real.pi ∧
      ∀ k : Fin 3,
        kkImmersion fRing 1 ![1, 0 + 2 * Real.pi, 0] (Fin.natAdd 2 k) =
          kkImmersion fRing 1 ![1, 0, 0] (Fin.natAdd 2 k) := by
  dsimp only
  have hb : (0 : ℝ) < 1 / 2 := by norm_num
  have hQ : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hσ : (1 : ℝ) ≠ 0 := one_ne_zero
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt54 : Real.sqrt ((1 / 2 : ℝ) ^ 2 + 1 ^ 2) = Real.sqrt 5 / 2 := by
    rw [show (1 / 2 : ℝ) ^ 2 + 1 ^ 2 = 5 / 4 by norm_num, Real.sqrt_div (by norm_num), h4]
  have hA_val : 2 * Real.pi / (4 * Real.pi * Real.sqrt ((1 / 2 : ℝ) ^ 2 + 1 ^ 2)) =
      1 / Real.sqrt 5 := by
    rw [hsqrt54]
    field_simp [Real.pi_ne_zero]
    norm_num
  have hE_val : ringElectricFieldZ (2 * Real.pi) (1 / 2) 1 = -(4 / (5 * Real.sqrt 5)) := by
    rw [ringElectricFieldZ_def]
    have hpos : (0 : ℝ) < (1 / 2) ^ 2 + 1 ^ 2 := by norm_num
    have hpow : ((1 / 2 : ℝ) ^ 2 + 1 ^ 2) ^ ((3 : ℝ) / 2) = 5 * Real.sqrt 5 / 8 := by
      rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
        ← Real.sqrt_eq_rpow, hsqrt54]
      norm_num
      ring
    rw [hpow]
    field_simp [Real.pi_ne_zero]
    ring
  have hhsg := hsgConnSO2_ringParaboloid_eq_pullback (1 / 2) (2 * Real.pi) ![1, 0] hb hQ hσ
  have hso2 := so2VectorPotential_ringGrassmannianFrame (1 / 2) (2 * Real.pi) hb.ne' ![1, 0]
  have hkk := (kkInducedMetric_ring (1 / 2) (2 * Real.pi) hb.ne').1 1 one_ne_zero ![1, 0, 0]
  have hF := pullbackFieldStrength_spacetimeZTSlice_eq (2 * Real.pi) (1 / 2) hb.ne' ![1, 0]
  have hP := matPartialDeriv_frameProjectorMat_ring_one_two (1 / 2) (2 * Real.pi) hb.ne' ![1, 0]
  have hP0_iff := (matPartialDeriv_frameProjectorMat_ring_ne_zero_iff (1 / 2) (2 * Real.pi)
    hb.ne' ![0, 0]).1
  have hper_T : 8 * Real.pi ^ 2 * (1 / 2 : ℝ) / (2 * Real.pi) = 2 * Real.pi := by
    field_simp [Real.pi_ne_zero]
    ring
  have hper_kk := kkImmersion_ring_periodic_tau (1 / 2) (2 * Real.pi) 1 hb.ne' hQ one_ne_zero
    1 0 0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hper_T, ?_⟩
  · ext r
    fin_cases r <;> simp [ringParaboloidImmersion_def]
  · rw [pullbackPotential_spacetimeZTSlice_one _ _ hb.ne']; exact hA_val
  · rw [hhsg.2.1]; simp only [Matrix.cons_val_zero]; exact hA_val
  · rw [hso2.2.1]; simp only [Matrix.cons_val_zero]; exact hA_val
  · rw [hkk.2.2, one_mul]; simp only [Matrix.cons_val_zero]; exact hA_val
  · rw [hF.2.1]; simp only [Matrix.cons_val_zero]; exact hE_val
  · rw [hP]
    norm_num [Real.cos_zero]
    field_simp [Real.pi_ne_zero]
  · exact frameProjectorMat_ring_sigma_zero (1 / 2) (2 * Real.pi) hb.ne' rfl
  · by_contra hne
    have hmul : (2 * Real.pi) * (![(0 : ℝ), 0] 0) ≠ 0 := hP0_iff.mp hne
    simp at hmul
  · intro k
    have harg :
        (![1, 0 + 2 * Real.pi, 0] : Fin 3 → ℝ) =
          ![1, 0 + 8 * Real.pi ^ 2 * (1 / 2 : ℝ) / (2 * Real.pi), 0] := by
      rw [hper_T]
    rw [harg]
    exact hper_kk k

end

end Papers.arxiv_1308_1092
