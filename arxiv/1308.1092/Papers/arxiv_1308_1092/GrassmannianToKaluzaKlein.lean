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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_1308_1092.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family

/-!
# Mapping the Grassmannian School onto the Kaluza–Klein School

Formalizes Section 3 of Alsid and Serna (2015), *Unifying Geometrical Representations of Gauge
Theory* (`arXiv:1308.1092v1`), under standard Lean axioms. Starting from a smooth real `2`-frame
field `f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N` in the Grassmannian school, we construct the
explicit compactified-ring Lorentzian immersion `(x, x^5) ↦ (x, R e_1(x) cos(x^5/R) + R e_2(x)
sin(x^5/R))` into `(d + N)`-dimensional Minkowski space, prove immersion regularity, compute the
exact induced `(d + 1)`-dimensional metric components (`g_{55} = 1`, `g_{μ5} = R A_μ`, and the
exact `O(R²)` normal-extrinsic decomposition of `g_{μν}`), establish the scalar dilaton extension
`R ↦ R Φ(x)`, specialize to `4`-dimensional spacetime (`SO(1, 3 + N)`), and prove gauge invariance
of the immersed Kaluza–Klein surface under local `SO(2)` frame rotations.

## Main declarations

- `kkRingVec`, `kkImmersion`, `kkDilatonImmersion`: Kaluza–Klein internal ring vector, full
  `(d + 1) → (d + N)` Lorentzian immersion (`\label{EqKKEmbedding}`), and variable-radius dilaton
  immersion (`R ↦ R Φ(x)`).
- `partialDeriv_kkImmersion_castSucc`, `partialDeriv_kkImmersion_last`,
  `fderiv_kkImmersion_injective`: Coordinate tangent vectors (Eqs. (13)–(14)) and injectivity of
  the Fréchet derivative of `kkImmersion` when `R ≠ 0`.
- `kkInducedMetric`, `kkInducedMetric_last_last`, `kkInducedMetric_castSucc_last`,
  `kkInducedMetric_castSucc_castSucc`, `kkInducedMetric_castSucc_castSucc_eq_kaluzaKleinMetric_add`,
  `kkInducedMetric_uniform_bound`, `kkInducedMetric_four`: Exact induced `(d + 1)`-dimensional
  Lorentzian metric (`\label{Eqgmu5}`), normal-projection remainder formula, uniform `O(R²)`
  agreement with `kaluzaKleinMetric`, and `d = 4` specialization.
- `kkDilatonInducedMetric`, `kkDilatonInducedMetric_last_last`,
  `kkDilatonInducedMetric_castSucc_last`, `kkDilatonInducedMetric_uniform_bound`: Exact induced
  metric and `O(R²)` Kaluza–Klein asymptotics for a spacetime-dependent dilaton `Φ(x)`.
- `so2Rotation`, `rotateSO2Frame`, `so2VectorPotential_rotateSO2Frame`,
  `kkImmersion_rotateSO2Frame_add`, `range_kkImmersion_rotateSO2Frame`: Local `SO(2)` gauge
  transformations shift `A_μ ↦ A_μ - ∂_μ α`, reparameterize `x^5`, and preserve the immersed
  `(d + 1)`-dimensional surface `Set.range (kkImmersion f R)`.

## Source correspondence

- `FOOP-ThreeSchools.tex` (`arXiv:1308.1092v1`), Section 3
  (`\label{sec3}`, `\label{Eqgmu5}`, `\label{EqKKEmbedding}`, lines 309–375) and Section 6
  (line 782).
-/

public section

open scoped Matrix
open TauCeti Asymptotics

namespace Papers.arxiv_1308_1092

noncomputable section

/-! ### 1. Kaluza–Klein Ring Immersion and Dilaton Extension -/

/-- Internal Kaluza–Klein ring vector `r(x^5) = R e_1 cos(x^5 / R) + R e_2 sin(x^5 / R)` in `ℝ^N`
lying in the plane spanned by a real orthonormal `2`-frame `f` (Eqs. (12) and (33)). -/
def kkRingVec {N : ℕ} (f : finiteOrthonormalFrame ℝ 2 N) (R x5 : ℝ) : Fin N → ℝ :=
  fun k ↦ R * f.1 0 k * Real.cos (x5 / R) + R * f.1 1 k * Real.sin (x5 / R)

/-- Definitional formula for `kkRingVec`. -/
theorem kkRingVec_def {N : ℕ} (f : finiteOrthonormalFrame ℝ 2 N) (R x5 : ℝ) :
    kkRingVec f R x5 =
      fun k ↦ R * f.1 0 k * Real.cos (x5 / R) + R * f.1 1 k * Real.sin (x5 / R) := by
  rfl

@[simp]
theorem kkRingVec_apply {N : ℕ} (f : finiteOrthonormalFrame ℝ 2 N) (R x5 : ℝ) (k : Fin N) :
    kkRingVec f R x5 k = R * f.1 0 k * Real.cos (x5 / R) + R * f.1 1 k * Real.sin (x5 / R) := by
  rfl

private lemma sum_frame_mul {N : ℕ} (f : finiteOrthonormalFrame ℝ 2 N) (a b : Fin 2) :
    (∑ k : Fin N, f.1 a k * f.1 b k) = if a = b then 1 else 0 := by
  have h := inner_frameVec f a b
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using h

/-- The Kaluza–Klein ring vector coincides with the Grassmannian `matterField` evaluated on the
polar coordinates `![R cos(x^5 / R), R sin(x^5 / R)]`. -/
theorem kkRingVec_eq_ofLp_matterField {N : ℕ} (f : finiteOrthonormalFrame ℝ 2 N) (R x5 : ℝ) :
    kkRingVec f R x5 =
      WithLp.ofLp (matterField ![R * Real.cos (x5 / R), R * Real.sin (x5 / R)] f) := by
  ext k
  rw [kkRingVec_apply, matterField_def]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  change _ = R * Real.cos (x5 / R) * frameVec f 0 k + R * Real.sin (x5 / R) * frameVec f 1 k
  rw [frameVec_apply, frameVec_apply]
  ring

/-- Every point `kkRingVec f R x5` of the Kaluza–Klein ring lies inside the Euclidean `2`-plane
spanned by the Grassmannian frame `f`. -/
theorem toLp_kkRingVec_mem_toEuclidean {N : ℕ} (f : finiteOrthonormalFrame ℝ 2 N) (R x5 : ℝ) :
    WithLp.toLp 2 (kkRingVec f R x5) ∈
      (finiteGrassmannian.frameSpan f.toFullRankFrame).toEuclidean := by
  rw [kkRingVec_eq_ofLp_matterField, WithLp.toLp_ofLp]
  exact matterField_mem_toEuclidean ![R * Real.cos (x5 / R), R * Real.sin (x5 / R)] f

/-- Constant squared radius `∑ k, (kkRingVec f R x5 k)² = R²` of the internal Kaluza–Klein ring. -/
theorem sum_sq_kkRingVec {N : ℕ} (f : finiteOrthonormalFrame ℝ 2 N) (R x5 : ℝ) :
    (∑ k : Fin N, (kkRingVec f R x5 k) ^ 2) = R ^ 2 := by
  have h00 : (∑ k : Fin N, f.1 0 k * f.1 0 k) = 1 := by simpa using sum_frame_mul f 0 0
  have h11 : (∑ k : Fin N, f.1 1 k * f.1 1 k) = 1 := by simpa using sum_frame_mul f 1 1
  have h01 : (∑ k : Fin N, f.1 0 k * f.1 1 k) = 0 := by simpa using sum_frame_mul f 0 1
  calc
    (∑ k : Fin N, (kkRingVec f R x5 k) ^ 2)
      = R ^ 2 * Real.cos (x5 / R) ^ 2 * (∑ k : Fin N, f.1 0 k * f.1 0 k) +
          2 * R ^ 2 * Real.cos (x5 / R) * Real.sin (x5 / R) * (∑ k : Fin N, f.1 0 k * f.1 1 k) +
          R ^ 2 * Real.sin (x5 / R) ^ 2 * (∑ k : Fin N, f.1 1 k * f.1 1 k) := by
        simp only [kkRingVec_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
    _ = R ^ 2 * (Real.cos (x5 / R) ^ 2 + Real.sin (x5 / R) ^ 2) := by
        rw [h00, h11, h01]
        ring
    _ = R ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- `2πR`-periodicity of `kkRingVec` in the compact fifth coordinate `x^5` when `R ≠ 0`. -/
theorem kkRingVec_periodic {N : ℕ} (f : finiteOrthonormalFrame ℝ 2 N) {R : ℝ} (hR : R ≠ 0)
    (x5 : ℝ) : kkRingVec f R (x5 + 2 * Real.pi * R) = kkRingVec f R x5 := by
  ext k
  have hdiv : (x5 + 2 * Real.pi * R) / R = x5 / R + 2 * Real.pi := by
    rw [add_div, mul_div_cancel_right₀ _ hR]
  simp [kkRingVec_apply, hdiv, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Kaluza–Klein immersion `(x, x^5) ↦ (x, kkRingVec (f x) R x^5)` from `(d + 1)`-dimensional
Kaluza–Klein space into `(d + N)`-dimensional Lorentzian space (`\label{EqKKEmbedding}`). -/
def kkImmersion {d N : ℕ} (f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N) (R : ℝ)
    (z : Fin (d + 1) → ℝ) : Fin (d + N) → ℝ :=
  Fin.append (fun μ : Fin d ↦ z μ.castSucc)
    (kkRingVec (f (fun μ ↦ z μ.castSucc)) R (z (Fin.last d)))

/-- Definitional formula for `kkImmersion`. -/
theorem kkImmersion_def {d N : ℕ} (f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N) (R : ℝ)
    (z : Fin (d + 1) → ℝ) :
    kkImmersion f R z =
      Fin.append (fun μ : Fin d ↦ z μ.castSucc)
        (kkRingVec (f (fun μ ↦ z μ.castSucc)) R (z (Fin.last d))) := by
  rfl

@[simp]
theorem kkImmersion_castAdd {d N : ℕ} (f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N) (R : ℝ)
    (z : Fin (d + 1) → ℝ) (μ : Fin d) :
    kkImmersion f R z (Fin.castAdd N μ) = z μ.castSucc := by
  simp [kkImmersion_def]

@[simp]
theorem kkImmersion_natAdd {d N : ℕ} (f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N) (R : ℝ)
    (z : Fin (d + 1) → ℝ) (k : Fin N) :
    kkImmersion f R z (Fin.natAdd d k) =
      kkRingVec (f (fun μ ↦ z μ.castSucc)) R (z (Fin.last d)) k := by
  simp [kkImmersion_def]

/-- Periodicity of `kkImmersion` under `x^5 ↦ x^5 + 2πR` when `R ≠ 0`. -/
theorem kkImmersion_periodic_last {d N : ℕ} (f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N)
    {R : ℝ} (hR : R ≠ 0) (x : Fin d → ℝ) (x5 : ℝ) :
    kkImmersion f R (Fin.snoc x (x5 + 2 * Real.pi * R)) = kkImmersion f R (Fin.snoc x x5) := by
  simp [kkImmersion_def, kkRingVec_periodic _ hR]

/-- Dilaton-extended Kaluza–Klein immersion replacing the ring radius `R` by `R * Φ(x)` while
retaining the compact angular coordinate `x^5 / R` (Section 3, line 353). -/
def kkDilatonImmersion {d N : ℕ} (f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N) (R : ℝ)
    (Φ : (Fin d → ℝ) → ℝ) (z : Fin (d + 1) → ℝ) : Fin (d + N) → ℝ :=
  Fin.append (fun μ : Fin d ↦ z μ.castSucc) (fun k ↦
    R * Φ (fun μ ↦ z μ.castSucc) * (f (fun μ ↦ z μ.castSucc)).1 0 k *
        Real.cos (z (Fin.last d) / R) +
      R * Φ (fun μ ↦ z μ.castSucc) * (f (fun μ ↦ z μ.castSucc)).1 1 k *
        Real.sin (z (Fin.last d) / R))

/-- Definitional formula for `kkDilatonImmersion`. -/
theorem kkDilatonImmersion_def {d N : ℕ} (f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N)
    (R : ℝ) (Φ : (Fin d → ℝ) → ℝ) (z : Fin (d + 1) → ℝ) :
    kkDilatonImmersion f R Φ z =
      Fin.append (fun μ : Fin d ↦ z μ.castSucc) (fun k ↦
        R * Φ (fun μ ↦ z μ.castSucc) * (f (fun μ ↦ z μ.castSucc)).1 0 k *
            Real.cos (z (Fin.last d) / R) +
          R * Φ (fun μ ↦ z μ.castSucc) * (f (fun μ ↦ z μ.castSucc)).1 1 k *
            Real.sin (z (Fin.last d) / R)) := by
  rfl

@[simp]
theorem kkDilatonImmersion_castAdd {d N : ℕ} (f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N)
    (R : ℝ) (Φ : (Fin d → ℝ) → ℝ) (z : Fin (d + 1) → ℝ) (μ : Fin d) :
    kkDilatonImmersion f R Φ z (Fin.castAdd N μ) = z μ.castSucc := by
  simp [kkDilatonImmersion_def]

@[simp]
theorem kkDilatonImmersion_natAdd {d N : ℕ} (f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N)
    (R : ℝ) (Φ : (Fin d → ℝ) → ℝ) (z : Fin (d + 1) → ℝ) (k : Fin N) :
    kkDilatonImmersion f R Φ z (Fin.natAdd d k) =
      R * Φ (fun μ ↦ z μ.castSucc) * (f (fun μ ↦ z μ.castSucc)).1 0 k *
          Real.cos (z (Fin.last d) / R) +
        R * Φ (fun μ ↦ z μ.castSucc) * (f (fun μ ↦ z μ.castSucc)).1 1 k *
          Real.sin (z (Fin.last d) / R) := by
  simp [kkDilatonImmersion_def]

@[simp]
theorem kkDilatonImmersion_one {d N : ℕ} (f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N)
    (R : ℝ) : kkDilatonImmersion f R (fun _ ↦ 1) = kkImmersion f R := by
  ext z I
  refine Fin.addCases (fun μ ↦ ?_) (fun k ↦ ?_) I <;> simp [kkRingVec_apply]

/-! ### 2. Coordinate Tangent Vectors and Immersion Regularity -/

private def kkProjInit (d : ℕ) : (Fin (d + 1) → ℝ) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi fun ν : Fin d ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) ν.castSucc

private lemma kkProjInit_apply {d : ℕ} (z : Fin (d + 1) → ℝ) :
    kkProjInit d z = fun ν : Fin d ↦ z ν.castSucc := by
  rfl

private lemma kkProjInit_single_castSucc {d : ℕ} (μ : Fin d) :
    kkProjInit d (Pi.single μ.castSucc 1) = Pi.single μ 1 := by
  ext ν
  simp [kkProjInit, Pi.single_apply, Fin.castSucc_inj]

private lemma kkProjInit_single_last (d : ℕ) :
    kkProjInit d (Pi.single (Fin.last d) 1) = 0 := by
  ext ν
  have hne : ν.castSucc ≠ Fin.last d := (Fin.castSucc_lt_last ν).ne
  simp [kkProjInit, hne]

private def kkDilatonFDerivCLM {d N : ℕ} (f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N)
    (R : ℝ) (Φ : (Fin d → ℝ) → ℝ) (z : Fin (d + 1) → ℝ) :
    (Fin (d + 1) → ℝ) →L[ℝ] (Fin (d + N) → ℝ) :=
  let x : Fin d → ℝ := fun ν ↦ z ν.castSucc
  let x5 : ℝ := z (Fin.last d)
  let pInit := kkProjInit d
  let pLast : (Fin (d + 1) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)
  let dΦ := (fderiv ℝ Φ x).comp pInit
  let df0 := fun k : Fin N ↦ (fderiv ℝ (fun y ↦ (f y).1 0 k) x).comp pInit
  let df1 := fun k : Fin N ↦ (fderiv ℝ (fun y ↦ (f y).1 1 k) x).comp pInit
  ContinuousLinearMap.pi fun I ↦
    Fin.addCases
      (fun ν : Fin d ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) ν.castSucc)
      (fun k : Fin N ↦
        Real.cos (x5 / R) • ((R * (f x).1 0 k) • dΦ + (R * Φ x) • df0 k) +
          (R * Φ x * (f x).1 0 k * (-Real.sin (x5 / R) * R⁻¹)) • pLast +
          (Real.sin (x5 / R) • ((R * (f x).1 1 k) • dΦ + (R * Φ x) • df1 k) +
            (R * Φ x * (f x).1 1 k * (Real.cos (x5 / R) * R⁻¹)) • pLast))
      I

private lemma hasFDerivAt_kkDilatonImmersion {d N : ℕ}
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N} {R : ℝ} {Φ : (Fin d → ℝ) → ℝ}
    {z : Fin (d + 1) → ℝ}
    (hf : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k)
      (fun ν ↦ z ν.castSucc))
    (hΦ : DifferentiableAt ℝ Φ (fun ν ↦ z ν.castSucc)) :
    HasFDerivAt (kkDilatonImmersion f R Φ) (kkDilatonFDerivCLM f R Φ z) z := by
  rw [kkDilatonFDerivCLM, hasFDerivAt_pi]
  intro I
  refine Fin.addCases (fun ν ↦ ?_) (fun k ↦ ?_) I
  · simp only [Fin.addCases_left]
    exact (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin (d + 1) ↦ ℝ) ν.castSucc).hasFDerivAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ kkDilatonImmersion_castAdd f R Φ w ν)
  · simp only [Fin.addCases_right]
    let x : Fin d → ℝ := fun ν ↦ z ν.castSucc
    let pInit := kkProjInit d
    let pLast : (Fin (d + 1) → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)
    have hpΦ : HasFDerivAt (fun w ↦ Φ (pInit w)) ((fderiv ℝ Φ x).comp pInit) z :=
      hΦ.hasFDerivAt.comp z pInit.hasFDerivAt
    have hpf0 : HasFDerivAt (fun w ↦ (f (pInit w)).1 0 k)
        ((fderiv ℝ (fun y ↦ (f y).1 0 k) x).comp pInit) z :=
      show HasFDerivAt ((fun y ↦ (f y).1 0 k) ∘ pInit) _ z from
        (hf 0 k).hasFDerivAt.comp z pInit.hasFDerivAt
    have hpf1 : HasFDerivAt (fun w ↦ (f (pInit w)).1 1 k)
        ((fderiv ℝ (fun y ↦ (f y).1 1 k) x).comp pInit) z :=
      show HasFDerivAt ((fun y ↦ (f y).1 1 k) ∘ pInit) _ z from
        (hf 1 k).hasFDerivAt.comp z pInit.hasFDerivAt
    have hdiv : HasFDerivAt (fun w : Fin (d + 1) → ℝ ↦ w (Fin.last d) / R) (R⁻¹ • pLast) z :=
      (R⁻¹ • pLast).hasFDerivAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ by simp [pLast, div_eq_inv_mul])
    have hcos_eq : (-Real.sin (z (Fin.last d) / R)) • (R⁻¹ • pLast) =
        (-Real.sin (z (Fin.last d) / R) * R⁻¹) • pLast := by
      ext v; simp [pLast]; ring
    have hcos : HasFDerivAt (fun w : Fin (d + 1) → ℝ ↦ Real.cos (w (Fin.last d) / R))
        ((-Real.sin (z (Fin.last d) / R) * R⁻¹) • pLast) z := by
      rw [← hcos_eq]
      exact (Real.hasDerivAt_cos (z (Fin.last d) / R)).comp_hasFDerivAt z hdiv
    have hsin_eq : Real.cos (z (Fin.last d) / R) • (R⁻¹ • pLast) =
        (Real.cos (z (Fin.last d) / R) * R⁻¹) • pLast := by
      ext v; simp [pLast]; ring
    have hsin : HasFDerivAt (fun w : Fin (d + 1) → ℝ ↦ Real.sin (w (Fin.last d) / R))
        ((Real.cos (z (Fin.last d) / R) * R⁻¹) • pLast) z := by
      rw [← hsin_eq]
      exact (Real.hasDerivAt_sin (z (Fin.last d) / R)).comp_hasFDerivAt z hdiv
    have hmul0 : HasFDerivAt (fun w ↦ R * Φ (pInit w) * (f (pInit w)).1 0 k)
        ((R * (f x).1 0 k) • (fderiv ℝ Φ x).comp pInit +
          (R * Φ x) • (fderiv ℝ (fun y ↦ (f y).1 0 k) x).comp pInit) z := by
      have hRΦ : HasFDerivAt (fun w ↦ R * Φ (pInit w)) (R • (fderiv ℝ Φ x).comp pInit) z :=
        hpΦ.const_mul R
      convert hRΦ.mul hpf0 using 1
      ext v
      simp [x, pInit, kkProjInit_apply]
      ring
    have hmul1 : HasFDerivAt (fun w ↦ R * Φ (pInit w) * (f (pInit w)).1 1 k)
        ((R * (f x).1 1 k) • (fderiv ℝ Φ x).comp pInit +
          (R * Φ x) • (fderiv ℝ (fun y ↦ (f y).1 1 k) x).comp pInit) z := by
      have hRΦ : HasFDerivAt (fun w ↦ R * Φ (pInit w)) (R • (fderiv ℝ Φ x).comp pInit) z :=
        hpΦ.const_mul R
      convert hRΦ.mul hpf1 using 1
      ext v
      simp [x, pInit, kkProjInit_apply]
      ring
    have hterm0 := hmul0.mul hcos
    have hterm1 := hmul1.mul hsin
    convert hterm0.add hterm1 using 1
    · ext w
      simp [kkDilatonImmersion_natAdd, pInit, kkProjInit_apply]
    · ext v
      simp [x, pInit, pLast, kkProjInit_apply]
      ring

/-- Spacetime coordinate tangent vector `∂_μ X_Φ` of `kkDilatonImmersion`. -/
theorem partialDeriv_kkDilatonImmersion_castSucc {d N : ℕ}
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N} {R : ℝ} {Φ : (Fin d → ℝ) → ℝ}
    {μ : Fin d} {z : Fin (d + 1) → ℝ}
    (hf : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k)
      (fun ν ↦ z ν.castSucc))
    (hΦ : DifferentiableAt ℝ Φ (fun ν ↦ z ν.castSucc)) :
    partialDeriv (kkDilatonImmersion f R Φ) μ.castSucc z =
      Fin.append (Pi.single μ 1) (fun k ↦
        R * (partialDeriv Φ μ (fun ν ↦ z ν.castSucc) *
            ((f (fun ν ↦ z ν.castSucc)).1 0 k * Real.cos (z (Fin.last d) / R) +
              (f (fun ν ↦ z ν.castSucc)).1 1 k * Real.sin (z (Fin.last d) / R)) +
          Φ (fun ν ↦ z ν.castSucc) *
            (Real.cos (z (Fin.last d) / R) *
                partialDeriv (fun y ↦ (f y).1 0 k) μ (fun ν ↦ z ν.castSucc) +
              Real.sin (z (Fin.last d) / R) *
                partialDeriv (fun y ↦ (f y).1 1 k) μ (fun ν ↦ z ν.castSucc)))) := by
  rw [partialDeriv_eq_of_hasFDerivAt (hasFDerivAt_kkDilatonImmersion hf hΦ)]
  ext I
  refine Fin.addCases (fun ν ↦ ?_) (fun k ↦ ?_) I
  · simp [kkDilatonFDerivCLM, Pi.single_apply, Fin.castSucc_inj]
  · have hlast : (Pi.single μ.castSucc (1 : ℝ) : Fin (d + 1) → ℝ) (Fin.last d) = 0 := by
      simp [(Fin.castSucc_lt_last μ).ne']
    simp only [kkDilatonFDerivCLM, ContinuousLinearMap.pi_apply, Fin.addCases_right,
      Fin.append_right, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, kkProjInit_single_castSucc,
      hlast, smul_eq_mul, partialDeriv_def]
    ring

/-- Fifth-coordinate tangent vector `∂_5 X_Φ` of `kkDilatonImmersion` when `R ≠ 0`. -/
theorem partialDeriv_kkDilatonImmersion_last {d N : ℕ}
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N} {R : ℝ} (hR : R ≠ 0)
    {Φ : (Fin d → ℝ) → ℝ} {z : Fin (d + 1) → ℝ}
    (hf : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k)
      (fun ν ↦ z ν.castSucc))
    (hΦ : DifferentiableAt ℝ Φ (fun ν ↦ z ν.castSucc)) :
    partialDeriv (kkDilatonImmersion f R Φ) (Fin.last d) z =
      Fin.append 0 (fun k ↦
        Φ (fun ν ↦ z ν.castSucc) *
          (-(f (fun ν ↦ z ν.castSucc)).1 0 k * Real.sin (z (Fin.last d) / R) +
            (f (fun ν ↦ z ν.castSucc)).1 1 k * Real.cos (z (Fin.last d) / R))) := by
  rw [partialDeriv_eq_of_hasFDerivAt (hasFDerivAt_kkDilatonImmersion hf hΦ)]
  ext I
  refine Fin.addCases (fun ν ↦ ?_) (fun k ↦ ?_) I
  · have hne : ν.castSucc ≠ Fin.last d := (Fin.castSucc_lt_last ν).ne
    simp [kkDilatonFDerivCLM, hne]
  · simp only [kkDilatonFDerivCLM, ContinuousLinearMap.pi_apply, Fin.addCases_right,
      Fin.append_right, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, kkProjInit_single_last,
      map_zero, Pi.single_eq_same, smul_eq_mul]
    have hR1 : R * R⁻¹ = 1 := mul_inv_cancel₀ hR
    linear_combination
      Φ (fun ν ↦ z ν.castSucc) *
        (-(f (fun ν ↦ z ν.castSucc)).1 0 k * Real.sin (z (Fin.last d) / R) +
          (f (fun ν ↦ z ν.castSucc)).1 1 k * Real.cos (z (Fin.last d) / R)) * hR1

/-- Spacetime coordinate tangent vector `t_μ = ∂_μ X` of `kkImmersion` (Eq. (13)). -/
theorem partialDeriv_kkImmersion_castSucc {d N : ℕ}
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N} {R : ℝ} {μ : Fin d}
    {z : Fin (d + 1) → ℝ}
    (hf : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k)
      (fun ν ↦ z ν.castSucc)) :
    partialDeriv (kkImmersion f R) μ.castSucc z =
      Fin.append (Pi.single μ 1) (fun k ↦
        R * (Real.cos (z (Fin.last d) / R) *
            partialDeriv (fun y ↦ (f y).1 0 k) μ (fun ν ↦ z ν.castSucc) +
          Real.sin (z (Fin.last d) / R) *
            partialDeriv (fun y ↦ (f y).1 1 k) μ (fun ν ↦ z ν.castSucc))) := by
  rw [← kkDilatonImmersion_one f R,
    partialDeriv_kkDilatonImmersion_castSucc hf (differentiableAt_const 1)]
  simp

/-- Fifth-coordinate tangent vector `t_5 = ∂_5 X` of `kkImmersion` when `R ≠ 0` (Eq. (14)). -/
theorem partialDeriv_kkImmersion_last {d N : ℕ}
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N} {R : ℝ} (hR : R ≠ 0)
    {z : Fin (d + 1) → ℝ}
    (hf : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k)
      (fun ν ↦ z ν.castSucc)) :
    partialDeriv (kkImmersion f R) (Fin.last d) z =
      Fin.append 0 (fun k ↦
        -(f (fun ν ↦ z ν.castSucc)).1 0 k * Real.sin (z (Fin.last d) / R) +
          (f (fun ν ↦ z ν.castSucc)).1 1 k * Real.cos (z (Fin.last d) / R)) := by
  rw [← kkDilatonImmersion_one f R,
    partialDeriv_kkDilatonImmersion_last hR hf (differentiableAt_const 1)]
  simp

/-- When `R ≠ 0` and `f` is differentiable at `x`, `kkImmersion f R` has injective Fréchet
derivative at `z = (x, x^5)` and is therefore an immersion at every point. -/
theorem fderiv_kkImmersion_injective {d N : ℕ}
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N} {R : ℝ} (hR : R ≠ 0)
    {z : Fin (d + 1) → ℝ}
    (hf : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k)
      (fun ν ↦ z ν.castSucc)) :
    Function.Injective (fderiv ℝ (kkImmersion f R) z) := by
  have hfd : HasFDerivAt (kkImmersion f R) (kkDilatonFDerivCLM f R (fun _ ↦ 1) z) z := by
    have h := hasFDerivAt_kkDilatonImmersion (R := R) hf (differentiableAt_const (1 : ℝ))
    rwa [kkDilatonImmersion_one] at h
  intro v₁ v₂ hv12
  let v := v₁ - v₂
  have hv0 : fderiv ℝ (kkImmersion f R) z v = 0 := by
    simp [v, map_sub, hv12]
  have hv_init : ∀ μ : Fin d, v μ.castSucc = 0 := by
    intro μ
    have hμ := congr_fun hv0 (Fin.castAdd N μ)
    rw [hfd.fderiv] at hμ
    simpa [kkDilatonFDerivCLM] using hμ
  have hv_eq : v = v (Fin.last d) • Pi.single (Fin.last d) 1 := by
    ext A
    refine Fin.lastCases ?_ (fun μ ↦ ?_) A
    · simp
    · have hne : μ.castSucc ≠ Fin.last d := (Fin.castSucc_lt_last μ).ne
      simp [hv_init μ, hne]
  have hlast_vec : v (Fin.last d) • partialDeriv (kkImmersion f R) (Fin.last d) z = 0 := by
    rw [partialDeriv_def, ← map_smul, ← hv_eq, hv0]
  rw [partialDeriv_kkImmersion_last hR hf] at hlast_vec
  let x : Fin d → ℝ := fun ν ↦ z ν.castSucc
  let θ : ℝ := z (Fin.last d) / R
  let u : Fin N → ℝ := fun k ↦ -(f x).1 0 k * Real.sin θ + (f x).1 1 k * Real.cos θ
  have hu_zero : ∀ k : Fin N, v (Fin.last d) * u k = 0 := by
    intro k
    simpa [u, x, θ] using congr_fun hlast_vec (Fin.natAdd d k)
  have hu_norm : (∑ k : Fin N, (u k) ^ 2) = 1 := by
    have h00 : (∑ k : Fin N, (f x).1 0 k * (f x).1 0 k) = 1 := by
      simpa using sum_frame_mul (f x) 0 0
    have h11 : (∑ k : Fin N, (f x).1 1 k * (f x).1 1 k) = 1 := by
      simpa using sum_frame_mul (f x) 1 1
    have h01 : (∑ k : Fin N, (f x).1 0 k * (f x).1 1 k) = 0 := by
      simpa using sum_frame_mul (f x) 0 1
    calc
      (∑ k : Fin N, (u k) ^ 2)
        = Real.sin θ ^ 2 * (∑ k : Fin N, (f x).1 0 k * (f x).1 0 k) -
            2 * Real.sin θ * Real.cos θ * (∑ k : Fin N, (f x).1 0 k * (f x).1 1 k) +
            Real.cos θ ^ 2 * (∑ k : Fin N, (f x).1 1 k * (f x).1 1 k) := by
          simp only [u, Finset.mul_sum, ← Finset.sum_add_distrib, sub_eq_add_neg,
            ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
      _ = Real.cos θ ^ 2 + Real.sin θ ^ 2 := by rw [h00, h11, h01]; ring
      _ = 1 := Real.cos_sq_add_sin_sq θ
  have hv_sq : v (Fin.last d) ^ 2 = 0 := by
    calc
      v (Fin.last d) ^ 2 = v (Fin.last d) ^ 2 * (∑ k : Fin N, (u k) ^ 2) := by
        rw [hu_norm, mul_one]
      _ = ∑ k : Fin N, (v (Fin.last d) * u k) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = 0 := by simp [hu_zero]
  have hv_last : v (Fin.last d) = 0 := sq_eq_zero_iff.mp hv_sq
  have hv_zero : v = 0 := by rw [hv_eq, hv_last, zero_smul]
  exact sub_eq_zero.mp hv_zero

/-! ### 3. Induced `(d + 1)`-Dimensional Lorentzian Metric, Kaluza–Klein Limit, and Dilaton -/

private lemma sum_frame_partialDeriv {d n N : ℕ}
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ n N} {μ : Fin d} {x : Fin d → ℝ}
    (a b : Fin n) (hf : ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 b k) x) :
    (∑ k : Fin N, (f x).1 a k * partialDeriv (fun y ↦ (f y).1 b k) μ x) =
      realFrameConn f μ x a b := by
  rw [realFrameConn_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [partialDeriv_frameVec_apply hf k, frameVec_def]
  simp [mul_comm]

/-- Skew-symmetry `ω_{ab} + ω_{ba} = 0` of the real orthonormal frame connection `realFrameConn`. -/
theorem realFrameConn_add_swap_eq_zero {d n N : ℕ}
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ n N} {μ : Fin d} {x : Fin d → ℝ}
    (hf : ∀ c : Fin n, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 c k) x)
    (a b : Fin n) :
    realFrameConn f μ x a b + realFrameConn f μ x b a = 0 := by
  classical
  rw [← sum_frame_partialDeriv a b (hf b), ← sum_frame_partialDeriv b a (hf a),
    ← Finset.sum_add_distrib]
  have hconst : (fun y ↦ ∑ k : Fin N, (f y).1 a k * (f y).1 b k) =
      fun _ ↦ if a = b then (1 : ℝ) else 0 := by
    ext y
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using
      inner_frameVec (f y) a b
  have hderiv : partialDeriv (fun y ↦ ∑ k : Fin N, (f y).1 a k * (f y).1 b k) μ x = 0 := by
    rw [hconst, partialDeriv_const]
  rw [partialDeriv_sum fun k _ ↦ (hf a k).fun_mul (hf b k)] at hderiv
  rw [← hderiv]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [partialDeriv_mul (hf a k) (hf b k)]
  ring

/-- Diagonal vanishing `e_a · ∂_μ e_a = 0` for a differentiable orthonormal frame field. -/
theorem realFrameConn_self_eq_zero {d n N : ℕ}
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ n N} {μ : Fin d} {x : Fin d → ℝ}
    (hf : ∀ c : Fin n, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 c k) x) (a : Fin n) :
    realFrameConn f μ x a a = 0 := by
  linarith [realFrameConn_add_swap_eq_zero (μ := μ) hf a a]

/-- Skew-symmetry `A_μ = e_2 · ∂_μ e_1 = -e_1 · ∂_μ e_2` of `so2VectorPotential` (Section 3,
line 352). -/
theorem so2VectorPotential_eq_neg_realFrameConn {d N : ℕ}
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N} {μ : Fin d} {x : Fin d → ℝ}
    (hf : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k) x) :
    so2VectorPotential f μ x = -realFrameConn f μ x 0 1 := by
  have h := realFrameConn_add_swap_eq_zero (μ := μ) hf 1 0
  rw [so2VectorPotential_def, ← realFrameConn_apply]
  linarith

/-- Angular frame-derivative combination `cos θ ∂_μ e_1(x) + sin θ ∂_μ e_2(x)` in
`EuclideanSpace ℝ (Fin N)` representing the `O(R)` internal component of `∂_μ X` at
`θ = x^5 / R`. -/
def kkFrameTangentVec {d N : ℕ} (f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N)
    (μ : Fin d) (x : Fin d → ℝ) (θ : ℝ) : EuclideanSpace ℝ (Fin N) :=
  Real.cos θ • partialDeriv (fun y ↦ frameVec (f y) 0) μ x +
    Real.sin θ • partialDeriv (fun y ↦ frameVec (f y) 1) μ x

/-- Definitional formula for `kkFrameTangentVec`. -/
theorem kkFrameTangentVec_def {d N : ℕ} (f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N)
    (μ : Fin d) (x : Fin d → ℝ) (θ : ℝ) :
    kkFrameTangentVec f μ x θ =
      Real.cos θ • partialDeriv (fun y ↦ frameVec (f y) 0) μ x +
        Real.sin θ • partialDeriv (fun y ↦ frameVec (f y) 1) μ x := by
  rfl

@[simp]
theorem kkFrameTangentVec_apply {d N : ℕ} (f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N)
    (μ : Fin d) (x : Fin d → ℝ) (θ : ℝ) (k : Fin N) :
    kkFrameTangentVec f μ x θ k =
      Real.cos θ * partialDeriv (fun y ↦ frameVec (f y) 0) μ x k +
        Real.sin θ * partialDeriv (fun y ↦ frameVec (f y) 1) μ x k := by
  rfl

/-- Induced `(d + 1) × (d + 1)` pseudo-Riemannian metric `g̃_{AB} = η_{kl} ∂_A X^k ∂_B X^l` of
`kkImmersion` in `(d + N)`-dimensional Minkowski space (Section 3, lines 349–352). -/
def kkInducedMetric {d N : ℕ} (f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N) (R : ℝ)
    (z : Fin (d + 1) → ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun A B ↦
    lorentzInner (d + N) (partialDeriv (kkImmersion f R) A z)
      (partialDeriv (kkImmersion f R) B z)

/-- Definitional formula for `kkInducedMetric`. -/
theorem kkInducedMetric_def {d N : ℕ} (f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N) (R : ℝ)
    (z : Fin (d + 1) → ℝ) :
    kkInducedMetric f R z = Matrix.of fun A B ↦
      lorentzInner (d + N) (partialDeriv (kkImmersion f R) A z)
        (partialDeriv (kkImmersion f R) B z) := by
  rfl

@[simp]
theorem kkInducedMetric_apply {d N : ℕ} (f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N) (R : ℝ)
    (z : Fin (d + 1) → ℝ) (A B : Fin (d + 1)) :
    kkInducedMetric f R z A B =
      lorentzInner (d + N) (partialDeriv (kkImmersion f R) A z)
        (partialDeriv (kkImmersion f R) B z) := by
  rfl

/-- Symmetry `g̃_{AB} = g̃_{BA}` of `kkInducedMetric`. -/
theorem kkInducedMetric_symm {d N : ℕ} (f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N) (R : ℝ)
    (z : Fin (d + 1) → ℝ) (A B : Fin (d + 1)) :
    kkInducedMetric f R z A B = kkInducedMetric f R z B A := by
  simp only [kkInducedMetric_apply, lorentzInner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Induced `(d + 1) × (d + 1)` pseudo-Riemannian metric of the dilaton immersion
`kkDilatonImmersion` in `(d + N)`-dimensional Minkowski space (Section 3, line 353). -/
def kkDilatonInducedMetric {d N : ℕ} (f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N) (R : ℝ)
    (Φ : (Fin d → ℝ) → ℝ) (z : Fin (d + 1) → ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun A B ↦
    lorentzInner (d + N) (partialDeriv (kkDilatonImmersion f R Φ) A z)
      (partialDeriv (kkDilatonImmersion f R Φ) B z)

/-- Definitional formula for `kkDilatonInducedMetric`. -/
theorem kkDilatonInducedMetric_def {d N : ℕ} (f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N)
    (R : ℝ) (Φ : (Fin d → ℝ) → ℝ) (z : Fin (d + 1) → ℝ) :
    kkDilatonInducedMetric f R Φ z = Matrix.of fun A B ↦
      lorentzInner (d + N) (partialDeriv (kkDilatonImmersion f R Φ) A z)
        (partialDeriv (kkDilatonImmersion f R Φ) B z) := by
  rfl

@[simp]
theorem kkDilatonInducedMetric_apply {d N : ℕ} (f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N)
    (R : ℝ) (Φ : (Fin d → ℝ) → ℝ) (z : Fin (d + 1) → ℝ) (A B : Fin (d + 1)) :
    kkDilatonInducedMetric f R Φ z A B =
      lorentzInner (d + N) (partialDeriv (kkDilatonImmersion f R Φ) A z)
        (partialDeriv (kkDilatonImmersion f R Φ) B z) := by
  rfl

/-- Symmetry of `kkDilatonInducedMetric`. -/
theorem kkDilatonInducedMetric_symm {d N : ℕ} (f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N)
    (R : ℝ) (Φ : (Fin d → ℝ) → ℝ) (z : Fin (d + 1) → ℝ) (A B : Fin (d + 1)) :
    kkDilatonInducedMetric f R Φ z A B = kkDilatonInducedMetric f R Φ z B A := by
  simp only [kkDilatonInducedMetric_apply, lorentzInner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

@[simp]
theorem kkDilatonInducedMetric_one {d N : ℕ} (f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N)
    (R : ℝ) (z : Fin (d + 1) → ℝ) :
    kkDilatonInducedMetric f R (fun _ ↦ 1) z = kkInducedMetric f R z := by
  ext A B
  simp

private lemma lorentzInner_single_single {d : ℕ} (μ ν : Fin d) :
    lorentzInner d (Pi.single μ 1) (Pi.single ν 1) = Matrix.diagonal (lorentzSign d) μ ν := by
  rw [lorentzInner_apply, Fintype.sum_eq_single μ]
  · by_cases h : μ = ν
    · subst h
      simp
    · simp [h]
  · intro i hi
    simp [Pi.single_eq_of_ne hi]

/-- Exact `(5, 5)` component `g̃_{55} = Φ(x)²` of `kkDilatonInducedMetric` when `0 < d` and
`R ≠ 0`. -/
theorem kkDilatonInducedMetric_last_last {d N : ℕ} (hd : 0 < d)
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N} {R : ℝ} (hR : R ≠ 0)
    {Φ : (Fin d → ℝ) → ℝ} {z : Fin (d + 1) → ℝ}
    (hf : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k)
      (fun ν ↦ z ν.castSucc))
    (hΦ : DifferentiableAt ℝ Φ (fun ν ↦ z ν.castSucc)) :
    kkDilatonInducedMetric f R Φ z (Fin.last d) (Fin.last d) =
      Φ (fun ν ↦ z ν.castSucc) ^ 2 := by
  let x : Fin d → ℝ := fun ν ↦ z ν.castSucc
  let θ : ℝ := z (Fin.last d) / R
  have h00 : (∑ k : Fin N, (f x).1 0 k * (f x).1 0 k) = 1 := by simpa using sum_frame_mul (f x) 0 0
  have h11 : (∑ k : Fin N, (f x).1 1 k * (f x).1 1 k) = 1 := by simpa using sum_frame_mul (f x) 1 1
  have h01 : (∑ k : Fin N, (f x).1 0 k * (f x).1 1 k) = 0 := by simpa using sum_frame_mul (f x) 0 1
  rw [kkDilatonInducedMetric_apply, partialDeriv_kkDilatonImmersion_last hR hf hΦ,
    lorentzInner_append hd]
  have hl0 : lorentzInner d 0 0 = 0 := by simp
  rw [hl0, zero_add]
  calc
    (∑ k : Fin N,
        Φ x * (-(f x).1 0 k * Real.sin θ + (f x).1 1 k * Real.cos θ) *
          (Φ x * (-(f x).1 0 k * Real.sin θ + (f x).1 1 k * Real.cos θ)))
      = Φ x ^ 2 * (Real.sin θ ^ 2 * (∑ k : Fin N, (f x).1 0 k * (f x).1 0 k) -
          2 * Real.sin θ * Real.cos θ * (∑ k : Fin N, (f x).1 0 k * (f x).1 1 k) +
          Real.cos θ ^ 2 * (∑ k : Fin N, (f x).1 1 k * (f x).1 1 k)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, sub_eq_add_neg,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = Φ x ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by rw [h00, h11, h01]; ring
    _ = Φ x ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Exact `(μ, 5)` component `g̃_{μ5} = R Φ(x)² A_μ(x)` of `kkDilatonInducedMetric` (the radial
`∂_μ Φ` term cancels identically by orthogonality of radial and tangential ring vectors). -/
theorem kkDilatonInducedMetric_castSucc_last {d N : ℕ} (hd : 0 < d)
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N} {R : ℝ} (hR : R ≠ 0)
    {Φ : (Fin d → ℝ) → ℝ} {μ : Fin d} {z : Fin (d + 1) → ℝ}
    (hf : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k)
      (fun ν ↦ z ν.castSucc))
    (hΦ : DifferentiableAt ℝ Φ (fun ν ↦ z ν.castSucc)) :
    kkDilatonInducedMetric f R Φ z μ.castSucc (Fin.last d) =
      R * Φ (fun ν ↦ z ν.castSucc) ^ 2 * so2VectorPotential f μ (fun ν ↦ z ν.castSucc) := by
  let x : Fin d → ℝ := fun ν ↦ z ν.castSucc
  let θ : ℝ := z (Fin.last d) / R
  have h00 : (∑ k : Fin N, (f x).1 0 k * (f x).1 0 k) = 1 := by simpa using sum_frame_mul (f x) 0 0
  have h11 : (∑ k : Fin N, (f x).1 1 k * (f x).1 1 k) = 1 := by simpa using sum_frame_mul (f x) 1 1
  have h01 : (∑ k : Fin N, (f x).1 0 k * (f x).1 1 k) = 0 := by simpa using sum_frame_mul (f x) 0 1
  have h10 : (∑ k : Fin N, (f x).1 1 k * (f x).1 0 k) = 0 := by simpa using sum_frame_mul (f x) 1 0
  have hd00 : (∑ k : Fin N, (f x).1 0 k * partialDeriv (fun y ↦ (f y).1 0 k) μ x) = 0 := by
    rw [sum_frame_partialDeriv 0 0 (hf 0), realFrameConn_self_eq_zero hf 0]
  have hd11 : (∑ k : Fin N, (f x).1 1 k * partialDeriv (fun y ↦ (f y).1 1 k) μ x) = 0 := by
    rw [sum_frame_partialDeriv 1 1 (hf 1), realFrameConn_self_eq_zero hf 1]
  have hd10 : (∑ k : Fin N, (f x).1 1 k * partialDeriv (fun y ↦ (f y).1 0 k) μ x) =
      so2VectorPotential f μ x := by
    rw [sum_frame_partialDeriv 1 0 (hf 0), so2VectorPotential_def, ← realFrameConn_apply]
  have hd01 : (∑ k : Fin N, (f x).1 0 k * partialDeriv (fun y ↦ (f y).1 1 k) μ x) =
      -so2VectorPotential f μ x := by
    rw [sum_frame_partialDeriv 0 1 (hf 1), so2VectorPotential_eq_neg_realFrameConn hf, neg_neg]
  rw [kkDilatonInducedMetric_apply, partialDeriv_kkDilatonImmersion_castSucc hf hΦ,
    partialDeriv_kkDilatonImmersion_last hR hf hΦ, lorentzInner_append hd]
  have hl0 : lorentzInner d (Pi.single μ 1) 0 = 0 := by simp
  rw [hl0, zero_add]
  calc
    (∑ k : Fin N,
        R * (partialDeriv Φ μ x * ((f x).1 0 k * Real.cos θ + (f x).1 1 k * Real.sin θ) +
            Φ x * (Real.cos θ * partialDeriv (fun y ↦ (f y).1 0 k) μ x +
              Real.sin θ * partialDeriv (fun y ↦ (f y).1 1 k) μ x)) *
          (Φ x * (-(f x).1 0 k * Real.sin θ + (f x).1 1 k * Real.cos θ)))
      = R * Φ x * partialDeriv Φ μ x *
          (-Real.cos θ * Real.sin θ * (∑ k : Fin N, (f x).1 0 k * (f x).1 0 k) +
            Real.cos θ ^ 2 * (∑ k : Fin N, (f x).1 0 k * (f x).1 1 k) -
            Real.sin θ ^ 2 * (∑ k : Fin N, (f x).1 1 k * (f x).1 0 k) +
            Real.sin θ * Real.cos θ * (∑ k : Fin N, (f x).1 1 k * (f x).1 1 k)) +
        R * Φ x ^ 2 *
          (-Real.cos θ * Real.sin θ *
              (∑ k : Fin N, (f x).1 0 k * partialDeriv (fun y ↦ (f y).1 0 k) μ x) +
            Real.cos θ ^ 2 *
              (∑ k : Fin N, (f x).1 1 k * partialDeriv (fun y ↦ (f y).1 0 k) μ x) -
            Real.sin θ ^ 2 *
              (∑ k : Fin N, (f x).1 0 k * partialDeriv (fun y ↦ (f y).1 1 k) μ x) +
            Real.sin θ * Real.cos θ *
              (∑ k : Fin N, (f x).1 1 k * partialDeriv (fun y ↦ (f y).1 1 k) μ x)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, sub_eq_add_neg,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = R * Φ x ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) * so2VectorPotential f μ x := by
        rw [h00, h11, h01, h10, hd00, hd11, hd10, hd01]
        ring
    _ = R * Φ x ^ 2 * so2VectorPotential f μ x := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Exact `(5, ν)` component `g̃_{5ν} = R Φ(x)² A_ν(x)` of `kkDilatonInducedMetric`. -/
theorem kkDilatonInducedMetric_last_castSucc {d N : ℕ} (hd : 0 < d)
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N} {R : ℝ} (hR : R ≠ 0)
    {Φ : (Fin d → ℝ) → ℝ} {ν : Fin d} {z : Fin (d + 1) → ℝ}
    (hf : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k)
      (fun ρ ↦ z ρ.castSucc))
    (hΦ : DifferentiableAt ℝ Φ (fun ρ ↦ z ρ.castSucc)) :
    kkDilatonInducedMetric f R Φ z (Fin.last d) ν.castSucc =
      R * Φ (fun ρ ↦ z ρ.castSucc) ^ 2 * so2VectorPotential f ν (fun ρ ↦ z ρ.castSucc) := by
  rw [kkDilatonInducedMetric_symm, kkDilatonInducedMetric_castSucc_last hd hR hf hΦ]

private def kkDilatonUnitVec {d N : ℕ} (f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N)
    (Φ : (Fin d → ℝ) → ℝ) (μ : Fin d) (x : Fin d → ℝ) (θ : ℝ) : EuclideanSpace ℝ (Fin N) :=
  partialDeriv Φ μ x •
      (Real.cos θ • frameVec (f x) 0 + Real.sin θ • frameVec (f x) 1) +
    Φ x • kkFrameTangentVec f μ x θ

private lemma norm_kkFrameTangentVec_le {d N : ℕ}
    (f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N) (μ : Fin d) (x : Fin d → ℝ) (θ : ℝ) :
    ‖kkFrameTangentVec f μ x θ‖ ≤
      ‖partialDeriv (fun y ↦ frameVec (f y) 0) μ x‖ +
        ‖partialDeriv (fun y ↦ frameVec (f y) 1) μ x‖ := by
  rw [kkFrameTangentVec_def]
  calc
    ‖Real.cos θ • partialDeriv (fun y ↦ frameVec (f y) 0) μ x +
        Real.sin θ • partialDeriv (fun y ↦ frameVec (f y) 1) μ x‖
      ≤ ‖Real.cos θ • partialDeriv (fun y ↦ frameVec (f y) 0) μ x‖ +
          ‖Real.sin θ • partialDeriv (fun y ↦ frameVec (f y) 1) μ x‖ := norm_add_le _ _
    _ = |Real.cos θ| * ‖partialDeriv (fun y ↦ frameVec (f y) 0) μ x‖ +
          |Real.sin θ| * ‖partialDeriv (fun y ↦ frameVec (f y) 1) μ x‖ := by
        simp [norm_smul]
    _ ≤ 1 * ‖partialDeriv (fun y ↦ frameVec (f y) 0) μ x‖ +
          1 * ‖partialDeriv (fun y ↦ frameVec (f y) 1) μ x‖ := by
        gcongr
        · exact Real.abs_cos_le_one θ
        · exact Real.abs_sin_le_one θ
    _ = ‖partialDeriv (fun y ↦ frameVec (f y) 0) μ x‖ +
          ‖partialDeriv (fun y ↦ frameVec (f y) 1) μ x‖ := by ring

private lemma norm_kkDilatonUnitVec_le {d N : ℕ}
    (f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N) (Φ : (Fin d → ℝ) → ℝ)
    (μ : Fin d) (x : Fin d → ℝ) (θ : ℝ) :
    ‖kkDilatonUnitVec f Φ μ x θ‖ ≤
      2 * |partialDeriv Φ μ x| +
        |Φ x| * (‖partialDeriv (fun y ↦ frameVec (f y) 0) μ x‖ +
          ‖partialDeriv (fun y ↦ frameVec (f y) 1) μ x‖) := by
  have he0 : ‖frameVec (f x) 0‖ = 1 := (orthonormal_frameVec (f x)).1 0
  have he1 : ‖frameVec (f x) 1‖ = 1 := (orthonormal_frameVec (f x)).1 1
  have hrad : ‖Real.cos θ • frameVec (f x) 0 + Real.sin θ • frameVec (f x) 1‖ ≤ 2 := by
    calc
      ‖Real.cos θ • frameVec (f x) 0 + Real.sin θ • frameVec (f x) 1‖
        ≤ ‖Real.cos θ • frameVec (f x) 0‖ + ‖Real.sin θ • frameVec (f x) 1‖ := norm_add_le _ _
      _ = |Real.cos θ| * ‖frameVec (f x) 0‖ + |Real.sin θ| * ‖frameVec (f x) 1‖ := by
          simp [norm_smul]
      _ ≤ 1 * 1 + 1 * 1 := by
          rw [he0, he1]
          gcongr
          · exact Real.abs_cos_le_one θ
          · exact Real.abs_sin_le_one θ
      _ = 2 := by norm_num
  calc
    ‖kkDilatonUnitVec f Φ μ x θ‖
      ≤ ‖partialDeriv Φ μ x • (Real.cos θ • frameVec (f x) 0 + Real.sin θ • frameVec (f x) 1)‖ +
          ‖Φ x • kkFrameTangentVec f μ x θ‖ := norm_add_le _ _
    _ = |partialDeriv Φ μ x| * ‖Real.cos θ • frameVec (f x) 0 + Real.sin θ • frameVec (f x) 1‖ +
          |Φ x| * ‖kkFrameTangentVec f μ x θ‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ |partialDeriv Φ μ x| * 2 +
          |Φ x| * (‖partialDeriv (fun y ↦ frameVec (f y) 0) μ x‖ +
            ‖partialDeriv (fun y ↦ frameVec (f y) 1) μ x‖) := by
        gcongr
        exact norm_kkFrameTangentVec_le f μ x θ
    _ = 2 * |partialDeriv Φ μ x| +
          |Φ x| * (‖partialDeriv (fun y ↦ frameVec (f y) 0) μ x‖ +
            ‖partialDeriv (fun y ↦ frameVec (f y) 1) μ x‖) := by ring

private lemma kkDilatonInducedMetric_castSucc_castSucc_eq {d N : ℕ} (hd : 0 < d)
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N} {R : ℝ} {Φ : (Fin d → ℝ) → ℝ}
    {μ ν : Fin d} {z : Fin (d + 1) → ℝ}
    (hf : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k)
      (fun ρ ↦ z ρ.castSucc))
    (hΦ : DifferentiableAt ℝ Φ (fun ρ ↦ z ρ.castSucc)) :
    kkDilatonInducedMetric f R Φ z μ.castSucc ν.castSucc =
      Matrix.diagonal (lorentzSign d) μ ν +
        R ^ 2 * inner ℝ
          (kkDilatonUnitVec f Φ μ (fun ρ ↦ z ρ.castSucc) (z (Fin.last d) / R))
          (kkDilatonUnitVec f Φ ν (fun ρ ↦ z ρ.castSucc) (z (Fin.last d) / R)) := by
  let x : Fin d → ℝ := fun ρ ↦ z ρ.castSucc
  let θ : ℝ := z (Fin.last d) / R
  rw [kkDilatonInducedMetric_apply, partialDeriv_kkDilatonImmersion_castSucc hf hΦ,
    partialDeriv_kkDilatonImmersion_castSucc hf hΦ, lorentzInner_append hd,
    lorentzInner_single_single]
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hμ0 := partialDeriv_frameVec_apply (hf 0) k (μ := μ)
  have hμ1 := partialDeriv_frameVec_apply (hf 1) k (μ := μ)
  have hν0 := partialDeriv_frameVec_apply (hf 0) k (μ := ν)
  have hν1 := partialDeriv_frameVec_apply (hf 1) k (μ := ν)
  simp only [kkDilatonUnitVec, kkFrameTangentVec_apply, PiLp.add_apply, PiLp.smul_apply,
    frameVec_apply, smul_eq_mul, star_trivial, hμ0, hμ1, hν0, hν1]
  ring

/-- Uniform `O(R²)` bound between `kkDilatonInducedMetric` and `kaluzaKleinDilatonMetric` across
all components `(A, B)`, all `R ≠ 0`, and all fifth coordinates `x^5 : ℝ`. -/
theorem kkDilatonInducedMetric_uniform_bound {d N : ℕ} (hd : 0 < d)
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N} {Φ : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k) x)
    (hΦ : DifferentiableAt ℝ Φ x) :
    ∃ C ≥ 0, ∀ (A B : Fin (d + 1)) (R : ℝ), R ≠ 0 → ∀ x5 : ℝ,
      |kkDilatonInducedMetric f R Φ (Fin.snoc x x5) A B -
          kaluzaKleinDilatonMetric (Matrix.diagonal (lorentzSign d)) R (Φ x)
            (fun ρ ↦ so2VectorPotential f ρ x) A B| ≤ C * R ^ 2 := by
  let M : Fin d → ℝ := fun μ ↦
    2 * |partialDeriv Φ μ x| +
      |Φ x| * (‖partialDeriv (fun y ↦ frameVec (f y) 0) μ x‖ +
        ‖partialDeriv (fun y ↦ frameVec (f y) 1) μ x‖)
  let Bnd : Fin d → Fin d → ℝ := fun μ ν ↦
    M μ * M ν + Φ x ^ 2 * |so2VectorPotential f μ x| * |so2VectorPotential f ν x|
  have hM_nonneg : ∀ μ, 0 ≤ M μ := fun μ ↦ by positivity
  have hBnd_nonneg : ∀ μ ν, 0 ≤ Bnd μ ν := fun μ ν ↦ by positivity
  refine ⟨∑ μ : Fin d, ∑ ν : Fin d, Bnd μ ν,
    Finset.sum_nonneg fun μ _ ↦ Finset.sum_nonneg fun ν _ ↦ hBnd_nonneg μ ν, ?_⟩
  intro A B R hR x5
  have hsnoc : (fun ρ : Fin d ↦ (Fin.snoc x x5 : Fin (d + 1) → ℝ) ρ.castSucc) = x := by
    ext ρ; simp
  have hf' : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k)
      (fun ρ ↦ (Fin.snoc x x5 : Fin (d + 1) → ℝ) ρ.castSucc) := by simpa [hsnoc] using hf
  have hΦ' : DifferentiableAt ℝ Φ (fun ρ ↦ (Fin.snoc x x5 : Fin (d + 1) → ℝ) ρ.castSucc) := by
    simpa [hsnoc] using hΦ
  have hC_nonneg : 0 ≤ (∑ μ : Fin d, ∑ ν : Fin d, Bnd μ ν) * R ^ 2 := by
    have hsum : 0 ≤ ∑ μ : Fin d, ∑ ν : Fin d, Bnd μ ν :=
      Finset.sum_nonneg fun μ _ ↦ Finset.sum_nonneg fun ν _ ↦ hBnd_nonneg μ ν
    positivity
  refine Fin.lastCases ?_ (fun μ ↦ ?_) A
  · refine Fin.lastCases ?_ (fun ν ↦ ?_) B
    · rw [kkDilatonInducedMetric_last_last hd hR hf' hΦ', kaluzaKleinDilatonMetric_last_last]
      simpa [hsnoc] using hC_nonneg
    · rw [kkDilatonInducedMetric_last_castSucc hd hR hf' hΦ',
        kaluzaKleinDilatonMetric_last_castSucc]
      simpa [hsnoc] using hC_nonneg
  · refine Fin.lastCases ?_ (fun ν ↦ ?_) B
    · rw [kkDilatonInducedMetric_castSucc_last hd hR hf' hΦ',
        kaluzaKleinDilatonMetric_castSucc_last]
      simpa [hsnoc] using hC_nonneg
    · rw [kkDilatonInducedMetric_castSucc_castSucc_eq hd hf' hΦ',
        kaluzaKleinDilatonMetric_castSucc_castSucc]
      simp only [hsnoc, Fin.snoc_last]
      have hdiff :
          Matrix.diagonal (lorentzSign d) μ ν +
              R ^ 2 * inner ℝ (kkDilatonUnitVec f Φ μ x (x5 / R))
                (kkDilatonUnitVec f Φ ν x (x5 / R)) -
            (Matrix.diagonal (lorentzSign d) μ ν +
              R ^ 2 * Φ x ^ 2 * so2VectorPotential f μ x * so2VectorPotential f ν x) =
          R ^ 2 * (inner ℝ (kkDilatonUnitVec f Φ μ x (x5 / R))
              (kkDilatonUnitVec f Φ ν x (x5 / R)) -
            Φ x ^ 2 * so2VectorPotential f μ x * so2VectorPotential f ν x) := by ring
      rw [hdiff, abs_mul, abs_of_nonneg (sq_nonneg R)]
      have hinner :
          |inner ℝ (kkDilatonUnitVec f Φ μ x (x5 / R)) (kkDilatonUnitVec f Φ ν x (x5 / R)) -
              Φ x ^ 2 * so2VectorPotential f μ x * so2VectorPotential f ν x| ≤ Bnd μ ν := by
        calc
          |inner ℝ (kkDilatonUnitVec f Φ μ x (x5 / R)) (kkDilatonUnitVec f Φ ν x (x5 / R)) -
              Φ x ^ 2 * so2VectorPotential f μ x * so2VectorPotential f ν x|
            ≤ |inner ℝ (kkDilatonUnitVec f Φ μ x (x5 / R))
                  (kkDilatonUnitVec f Φ ν x (x5 / R))| +
                |Φ x ^ 2 * so2VectorPotential f μ x * so2VectorPotential f ν x| := abs_sub _ _
          _ ≤ ‖kkDilatonUnitVec f Φ μ x (x5 / R)‖ * ‖kkDilatonUnitVec f Φ ν x (x5 / R)‖ +
                Φ x ^ 2 * |so2VectorPotential f μ x| * |so2VectorPotential f ν x| := by
              gcongr
              · exact abs_real_inner_le_norm _ _
              · rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (Φ x))]
          _ ≤ Bnd μ ν := by
              dsimp only [Bnd]
              gcongr
              · exact norm_kkDilatonUnitVec_le f Φ μ x (x5 / R)
              · exact norm_kkDilatonUnitVec_le f Φ ν x (x5 / R)
      have hle_sum : Bnd μ ν ≤ ∑ ρ : Fin d, ∑ σ : Fin d, Bnd ρ σ := by
        calc
          Bnd μ ν ≤ ∑ σ : Fin d, Bnd μ σ :=
            Finset.single_le_sum (fun σ _ ↦ hBnd_nonneg μ σ) (Finset.mem_univ ν)
          _ ≤ ∑ ρ : Fin d, ∑ σ : Fin d, Bnd ρ σ :=
            Finset.single_le_sum
              (fun ρ _ ↦ Finset.sum_nonneg fun σ _ ↦ hBnd_nonneg ρ σ) (Finset.mem_univ μ)
      calc
        R ^ 2 * |inner ℝ (kkDilatonUnitVec f Φ μ x (x5 / R))
            (kkDilatonUnitVec f Φ ν x (x5 / R)) -
              Φ x ^ 2 * so2VectorPotential f μ x * so2VectorPotential f ν x|
          ≤ R ^ 2 * Bnd μ ν := by gcongr
        _ ≤ R ^ 2 * ∑ ρ : Fin d, ∑ σ : Fin d, Bnd ρ σ := by gcongr
        _ = (∑ ρ : Fin d, ∑ σ : Fin d, Bnd ρ σ) * R ^ 2 := mul_comm _ _

/-- `O(R²)` Kaluza–Klein asymptotics of `kkDilatonInducedMetric` as `R → 0` (`R ≠ 0`). -/
theorem kkDilatonInducedMetric_sub_isBigO {d N : ℕ} (hd : 0 < d)
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N} {Φ : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hf : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k) x)
    (hΦ : DifferentiableAt ℝ Φ x) (A B : Fin (d + 1)) (x5 : ℝ) :
    (fun R ↦ kkDilatonInducedMetric f R Φ (Fin.snoc x x5) A B -
        kaluzaKleinDilatonMetric (Matrix.diagonal (lorentzSign d)) R (Φ x)
          (fun ρ ↦ so2VectorPotential f ρ x) A B) =O[nhdsWithin 0 {0}ᶜ] (fun R ↦ R ^ 2) := by
  obtain ⟨C, _, hC⟩ := kkDilatonInducedMetric_uniform_bound hd hf hΦ
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_of_mem self_mem_nhdsWithin fun R hR ↦ ?_⟩
  simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg R)] using hC A B R hR x5

/-- Exact `(5, 5)` component `g̃_{55} = 1` of `kkInducedMetric` when `0 < d` and `R ≠ 0`. -/
theorem kkInducedMetric_last_last {d N : ℕ} (hd : 0 < d)
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N} {R : ℝ} (hR : R ≠ 0)
    {z : Fin (d + 1) → ℝ}
    (hf : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k)
      (fun ν ↦ z ν.castSucc)) :
    kkInducedMetric f R z (Fin.last d) (Fin.last d) = 1 := by
  simpa using kkDilatonInducedMetric_last_last hd hR hf (differentiableAt_const (1 : ℝ))

/-- Exact `(μ, 5)` component `g̃_{μ5} = R A_μ(x)` of `kkInducedMetric` (`\label{Eqgmu5}`),
independent of `x^5` (the Kaluza–Klein cylinder condition). -/
theorem kkInducedMetric_castSucc_last {d N : ℕ} (hd : 0 < d)
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N} {R : ℝ} (hR : R ≠ 0)
    {μ : Fin d} {z : Fin (d + 1) → ℝ}
    (hf : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k)
      (fun ν ↦ z ν.castSucc)) :
    kkInducedMetric f R z μ.castSucc (Fin.last d) =
      R * so2VectorPotential f μ (fun ν ↦ z ν.castSucc) := by
  simpa using kkDilatonInducedMetric_castSucc_last hd hR hf (differentiableAt_const (1 : ℝ))

/-- Exact `(5, ν)` component `g̃_{5ν} = R A_ν(x)` of `kkInducedMetric`. -/
theorem kkInducedMetric_last_castSucc {d N : ℕ} (hd : 0 < d)
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N} {R : ℝ} (hR : R ≠ 0)
    {ν : Fin d} {z : Fin (d + 1) → ℝ}
    (hf : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k)
      (fun ρ ↦ z ρ.castSucc)) :
    kkInducedMetric f R z (Fin.last d) ν.castSucc =
      R * so2VectorPotential f ν (fun ρ ↦ z ρ.castSucc) := by
  rw [kkInducedMetric_symm, kkInducedMetric_castSucc_last hd hR hf]

/-- Exact coordinate expansion of the spacetime `(μ, ν)` metric component `g̃_{μν}` of
`kkInducedMetric`. -/
theorem kkInducedMetric_castSucc_castSucc {d N : ℕ} (hd : 0 < d)
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N} {R : ℝ} {μ ν : Fin d}
    {z : Fin (d + 1) → ℝ}
    (hf : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k)
      (fun ρ ↦ z ρ.castSucc)) :
    kkInducedMetric f R z μ.castSucc ν.castSucc =
      Matrix.diagonal (lorentzSign d) μ ν +
        R ^ 2 * ∑ k : Fin N,
          (Real.cos (z (Fin.last d) / R) *
              partialDeriv (fun y ↦ (f y).1 0 k) μ (fun ρ ↦ z ρ.castSucc) +
            Real.sin (z (Fin.last d) / R) *
              partialDeriv (fun y ↦ (f y).1 1 k) μ (fun ρ ↦ z ρ.castSucc)) *
          (Real.cos (z (Fin.last d) / R) *
              partialDeriv (fun y ↦ (f y).1 0 k) ν (fun ρ ↦ z ρ.castSucc) +
            Real.sin (z (Fin.last d) / R) *
              partialDeriv (fun y ↦ (f y).1 1 k) ν (fun ρ ↦ z ρ.castSucc)) := by
  rw [kkInducedMetric_apply, partialDeriv_kkImmersion_castSucc hf,
    partialDeriv_kkImmersion_castSucc hf, lorentzInner_append hd, lorentzInner_single_single,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma frameProjectorOp_apply_eq_sum {N : ℕ} (f : finiteOrthonormalFrame ℝ 2 N)
    (v : EuclideanSpace ℝ (Fin N)) :
    frameProjectorOp f v = ∑ a : Fin 2, inner ℝ (frameVec f a) v • frameVec f a := by
  rw [frameProjectorOp_def]
  refine (orthonormal_frameVec f).starProjection_apply_eq_sum ?_ v
  rw [finiteGrassmannian.toEuclidean_frameSpan, finiteOrthonormalFrame.coe_toFullRankFrame]
  have hfun : frameVec f = fun i ↦ WithLp.toLp 2 (f.1 i) := funext (frameVec_def f)
  rw [hfun]

private lemma frameProjectorOp_kkFrameTangentVec {d N : ℕ}
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N} {μ : Fin d} {x : Fin d → ℝ}
    (hf : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k) x) (θ : ℝ) :
    frameProjectorOp (f x) (kkFrameTangentVec f μ x θ) =
      so2VectorPotential f μ x •
        (-Real.sin θ • frameVec (f x) 0 + Real.cos θ • frameVec (f x) 1) := by
  have hi00 : inner ℝ (frameVec (f x) 0) (partialDeriv (fun y ↦ frameVec (f y) 0) μ x) = 0 := by
    rw [← realFrameConn_apply, realFrameConn_self_eq_zero hf 0]
  have hi11 : inner ℝ (frameVec (f x) 1) (partialDeriv (fun y ↦ frameVec (f y) 1) μ x) = 0 := by
    rw [← realFrameConn_apply, realFrameConn_self_eq_zero hf 1]
  have hi10 : inner ℝ (frameVec (f x) 1) (partialDeriv (fun y ↦ frameVec (f y) 0) μ x) =
      so2VectorPotential f μ x := (so2VectorPotential_def f μ x).symm
  have hi01 : inner ℝ (frameVec (f x) 0) (partialDeriv (fun y ↦ frameVec (f y) 1) μ x) =
      -so2VectorPotential f μ x := by
    rw [← realFrameConn_apply, so2VectorPotential_eq_neg_realFrameConn hf, neg_neg]
  rw [frameProjectorOp_apply_eq_sum, Fin.sum_univ_two, kkFrameTangentVec_def,
    inner_add_right, inner_smul_right, inner_smul_right, hi00, hi01,
    inner_add_right, inner_smul_right, inner_smul_right, hi10, hi11]
  ext k
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Decomposition of `kkInducedMetric f R z μ.castSucc ν.castSucc` into the exact Kaluza–Klein
metric entry `η_{μν} + R² A_μ A_ν` plus `R²` times the normal extrinsic inner product orthogonal
to the Grassmannian `2`-plane. -/
theorem kkInducedMetric_castSucc_castSucc_eq_kaluzaKleinMetric_add {d N : ℕ} (hd : 0 < d)
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N} {R : ℝ} {μ ν : Fin d}
    {z : Fin (d + 1) → ℝ}
    (hf : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k)
      (fun ρ ↦ z ρ.castSucc)) :
    kkInducedMetric f R z μ.castSucc ν.castSucc =
      kaluzaKleinMetric (Matrix.diagonal (lorentzSign d)) R
          (fun ρ ↦ so2VectorPotential f ρ (fun σ ↦ z σ.castSucc)) μ.castSucc ν.castSucc +
        R ^ 2 * inner ℝ
          ((1 - frameProjectorOp (f (fun σ ↦ z σ.castSucc)))
            (kkFrameTangentVec f μ (fun σ ↦ z σ.castSucc) (z (Fin.last d) / R)))
          ((1 - frameProjectorOp (f (fun σ ↦ z σ.castSucc)))
            (kkFrameTangentVec f ν (fun σ ↦ z σ.castSucc) (z (Fin.last d) / R))) := by
  let x : Fin d → ℝ := fun σ ↦ z σ.castSucc
  let θ : ℝ := z (Fin.last d) / R
  let S := (finiteGrassmannian.frameSpan (f x).toFullRankFrame).toEuclidean
  let P := frameProjectorOp (f x)
  let vμ := kkFrameTangentVec f μ x θ
  let vν := kkFrameTangentVec f ν x θ
  have hiv : kkInducedMetric f R z μ.castSucc ν.castSucc =
      Matrix.diagonal (lorentzSign d) μ ν + R ^ 2 * inner ℝ vμ vν := by
    rw [kkInducedMetric_castSucc_castSucc hd hf, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hμ0 := partialDeriv_frameVec_apply (hf 0) k (μ := μ)
    have hμ1 := partialDeriv_frameVec_apply (hf 1) k (μ := μ)
    have hν0 := partialDeriv_frameVec_apply (hf 0) k (μ := ν)
    have hν1 := partialDeriv_frameVec_apply (hf 1) k (μ := ν)
    simp only [vμ, vν, x, θ, kkFrameTangentVec_apply, star_trivial, hμ0, hμ1, hν0, hν1]
    ring
  have horth : inner ℝ (P vμ) ((1 - P) vν) = 0 := by
    have hmem : P vμ ∈ S := by
      dsimp only [P]; rw [frameProjectorOp_def]
      exact Submodule.starProjection_apply_mem S vμ
    have hmem_orth : vν - S.starProjection vν ∈ Sᗮ :=
      Submodule.sub_starProjection_mem_orthogonal vν
    have heq : (1 - P) vν = vν - S.starProjection vν := by
      dsimp only [P, S]; rw [frameProjectorOp_def]; rfl
    rw [heq, real_inner_comm]
    exact (Submodule.mem_orthogonal' S _).mp hmem_orth _ hmem
  have horth' : inner ℝ ((1 - P) vμ) (P vν) = 0 := by
    have hmem : P vν ∈ S := by
      dsimp only [P]; rw [frameProjectorOp_def]
      exact Submodule.starProjection_apply_mem S vν
    have hmem_orth : vμ - S.starProjection vμ ∈ Sᗮ :=
      Submodule.sub_starProjection_mem_orthogonal vμ
    have heq : (1 - P) vμ = vμ - S.starProjection vμ := by
      dsimp only [P, S]; rw [frameProjectorOp_def]; rfl
    rw [heq]
    exact (Submodule.mem_orthogonal' S _).mp hmem_orth _ hmem
  have hdecomp : inner ℝ vμ vν = inner ℝ (P vμ) (P vν) + inner ℝ ((1 - P) vμ) ((1 - P) vν) := by
    have hvμ : vμ = P vμ + (1 - P) vμ := by simp
    have hvν : vν = P vν + (1 - P) vν := by simp
    conv_lhs => rw [hvμ, hvν]
    rw [inner_add_left, inner_add_right, inner_add_right, horth, horth']
    ring
  have hPinner :
      inner ℝ (P vμ) (P vν) = so2VectorPotential f μ x * so2VectorPotential f ν x := by
    let u := -Real.sin θ • frameVec (f x) 0 + Real.cos θ • frameVec (f x) 1
    have hu : inner ℝ u u = 1 := by
      have h00 : inner ℝ (frameVec (f x) 0) (frameVec (f x) 0) = 1 := by rw [inner_frameVec]; simp
      have h11 : inner ℝ (frameVec (f x) 1) (frameVec (f x) 1) = 1 := by rw [inner_frameVec]; simp
      have h01 : inner ℝ (frameVec (f x) 0) (frameVec (f x) 1) = 0 := by rw [inner_frameVec]; simp
      have h10 : inner ℝ (frameVec (f x) 1) (frameVec (f x) 0) = 0 := by rw [inner_frameVec]; simp
      simp only [u, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial, h00, h11, h01, h10]
      linarith [Real.cos_sq_add_sin_sq θ]
    dsimp only [P]
    have hfx : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k) x := hf
    rw [frameProjectorOp_kkFrameTangentVec hfx θ, frameProjectorOp_kkFrameTangentVec hfx θ,
      inner_smul_left, inner_smul_right, hu]
    simp
  rw [hiv, hdecomp, hPinner, kaluzaKleinMetric_castSucc_castSucc]
  dsimp only [x]
  ring

/-- `O(R²)` deviation `g̃_{μν}(x, Rθ) - η_{μν} = O(R²)` as `R → 0` at fixed angle `θ = x^5 / R`. -/
theorem kkInducedMetric_castSucc_castSucc_sub_diagonal_isBigO_fixed_angle {d N : ℕ} (hd : 0 < d)
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N} {x : Fin d → ℝ}
    (hf : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k) x)
    (μ ν : Fin d) (θ : ℝ) :
    (fun R ↦ kkInducedMetric f R (Fin.snoc x (R * θ)) μ.castSucc ν.castSucc -
        Matrix.diagonal (lorentzSign d) μ ν) =O[nhds 0] (fun R ↦ R ^ 2) := by
  let C := (‖partialDeriv (fun y ↦ frameVec (f y) 0) μ x‖ +
      ‖partialDeriv (fun y ↦ frameVec (f y) 1) μ x‖) *
    (‖partialDeriv (fun y ↦ frameVec (f y) 0) ν x‖ +
      ‖partialDeriv (fun y ↦ frameVec (f y) 1) ν x‖)
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.Eventually.of_forall fun R ↦ ?_⟩
  have hsnoc : (fun ρ : Fin d ↦ (Fin.snoc x (R * θ) : Fin (d + 1) → ℝ) ρ.castSucc) = x := by
    ext ρ; simp
  have hf' : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k)
      (fun ρ ↦ (Fin.snoc x (R * θ) : Fin (d + 1) → ℝ) ρ.castSucc) := by simpa [hsnoc] using hf
  rw [← kkDilatonInducedMetric_one, kkDilatonInducedMetric_castSucc_castSucc_eq hd hf'
    (differentiableAt_const 1)]
  simp only [hsnoc, Fin.snoc_last, add_sub_cancel_left, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (sq_nonneg R)]
  have hunit : ∀ ρ, kkDilatonUnitVec f (fun _ ↦ 1) ρ x (R * θ / R) =
      kkFrameTangentVec f ρ x (R * θ / R) := by
    intro ρ
    simp [kkDilatonUnitVec]
  rw [hunit μ, hunit ν]
  calc
    R ^ 2 * |inner ℝ (kkFrameTangentVec f μ x (R * θ / R))
        (kkFrameTangentVec f ν x (R * θ / R))|
      ≤ R ^ 2 * (‖kkFrameTangentVec f μ x (R * θ / R)‖ *
          ‖kkFrameTangentVec f ν x (R * θ / R)‖) := by
        gcongr
        exact abs_real_inner_le_norm _ _
    _ ≤ R ^ 2 * C := by
        dsimp only [C]
        gcongr
        · exact norm_kkFrameTangentVec_le f μ x _
        · exact norm_kkFrameTangentVec_le f ν x _
    _ = C * R ^ 2 := mul_comm _ _

/-- `O(R²)` deviation `g̃_{μν}(x, x^5) - η_{μν} = O(R²)` as `R → 0` at fixed coordinate `x^5`. -/
theorem kkInducedMetric_castSucc_castSucc_sub_diagonal_isBigO {d N : ℕ} (hd : 0 < d)
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N} {x : Fin d → ℝ}
    (hf : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k) x)
    (μ ν : Fin d) (x5 : ℝ) :
    (fun R ↦ kkInducedMetric f R (Fin.snoc x x5) μ.castSucc ν.castSucc -
        Matrix.diagonal (lorentzSign d) μ ν) =O[nhds 0] (fun R ↦ R ^ 2) := by
  let C := (‖partialDeriv (fun y ↦ frameVec (f y) 0) μ x‖ +
      ‖partialDeriv (fun y ↦ frameVec (f y) 1) μ x‖) *
    (‖partialDeriv (fun y ↦ frameVec (f y) 0) ν x‖ +
      ‖partialDeriv (fun y ↦ frameVec (f y) 1) ν x‖)
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.Eventually.of_forall fun R ↦ ?_⟩
  have hsnoc : (fun ρ : Fin d ↦ (Fin.snoc x x5 : Fin (d + 1) → ℝ) ρ.castSucc) = x := by
    ext ρ; simp
  have hf' : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k)
      (fun ρ ↦ (Fin.snoc x x5 : Fin (d + 1) → ℝ) ρ.castSucc) := by simpa [hsnoc] using hf
  rw [← kkDilatonInducedMetric_one, kkDilatonInducedMetric_castSucc_castSucc_eq hd hf'
    (differentiableAt_const 1)]
  simp only [hsnoc, Fin.snoc_last, add_sub_cancel_left, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (sq_nonneg R)]
  have hunit : ∀ ρ, kkDilatonUnitVec f (fun _ ↦ 1) ρ x (x5 / R) =
      kkFrameTangentVec f ρ x (x5 / R) := fun ρ ↦ by simp [kkDilatonUnitVec]
  rw [hunit μ, hunit ν]
  calc
    R ^ 2 * |inner ℝ (kkFrameTangentVec f μ x (x5 / R)) (kkFrameTangentVec f ν x (x5 / R))|
      ≤ R ^ 2 * (‖kkFrameTangentVec f μ x (x5 / R)‖ * ‖kkFrameTangentVec f ν x (x5 / R)‖) := by
        gcongr
        exact abs_real_inner_le_norm _ _
    _ ≤ R ^ 2 * C := by
        dsimp only [C]
        gcongr
        · exact norm_kkFrameTangentVec_le f μ x _
        · exact norm_kkFrameTangentVec_le f ν x _
    _ = C * R ^ 2 := mul_comm _ _

/-- Uniform `O(R²)` bound between `kkInducedMetric` and `kaluzaKleinMetric` across all matrix
entries `(A, B)`, all `R ≠ 0`, and all `x^5 : ℝ`. -/
theorem kkInducedMetric_uniform_bound {d N : ℕ} (hd : 0 < d)
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N} {x : Fin d → ℝ}
    (hf : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k) x) :
    ∃ C ≥ 0, ∀ (A B : Fin (d + 1)) (R : ℝ), R ≠ 0 → ∀ x5 : ℝ,
      |kkInducedMetric f R (Fin.snoc x x5) A B -
          kaluzaKleinMetric (Matrix.diagonal (lorentzSign d)) R
            (fun ρ ↦ so2VectorPotential f ρ x) A B| ≤ C * R ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := kkDilatonInducedMetric_uniform_bound hd hf (differentiableAt_const 1)
  refine ⟨C, hC0, fun A B R hR x5 ↦ ?_⟩
  have hk : kaluzaKleinDilatonMetric (Matrix.diagonal (lorentzSign d)) R 1
      (fun ρ ↦ so2VectorPotential f ρ x) A B =
        kaluzaKleinMetric (Matrix.diagonal (lorentzSign d)) R
          (fun ρ ↦ so2VectorPotential f ρ x) A B := by
    refine Fin.lastCases ?_ (fun μ ↦ ?_) A <;> refine Fin.lastCases ?_ (fun ν ↦ ?_) B <;> simp
  simpa [hk] using hC A B R hR x5

/-- `O(R²)` Kaluza–Klein asymptotics of `kkInducedMetric` across all components `(A, B)` as
`R → 0` (`R ≠ 0`). -/
theorem kkInducedMetric_sub_kaluzaKleinMetric_isBigO {d N : ℕ} (hd : 0 < d)
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N} {x : Fin d → ℝ}
    (hf : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k) x)
    (A B : Fin (d + 1)) (x5 : ℝ) :
    (fun R ↦ kkInducedMetric f R (Fin.snoc x x5) A B -
        kaluzaKleinMetric (Matrix.diagonal (lorentzSign d)) R
          (fun ρ ↦ so2VectorPotential f ρ x) A B) =O[nhdsWithin 0 {0}ᶜ] (fun R ↦ R ^ 2) := by
  obtain ⟨C, _, hC⟩ := kkInducedMetric_uniform_bound hd hf
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_of_mem self_mem_nhdsWithin fun R hR ↦ ?_⟩
  simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg R)] using hC A B R hR x5

/-- Four-dimensional (`SO(1, 3 + N)`) Kaluza–Klein metric theorem on `Fin 5` with Minkowski
signature `![-1, 1, 1, 1]` (Section 3, lines 329–355). -/
theorem kkInducedMetric_four {N : ℕ} {f : (Fin 4 → ℝ) → finiteOrthonormalFrame ℝ 2 N}
    {x : Fin 4 → ℝ}
    (hf : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k) x) :
    (∀ R : ℝ, R ≠ 0 → ∀ x5 : ℝ, kkInducedMetric f R (Fin.snoc x x5) 4 4 = 1) ∧
    (∀ (μ : Fin 4) (R : ℝ), R ≠ 0 → ∀ x5 : ℝ,
      kkInducedMetric f R (Fin.snoc x x5) μ.castSucc 4 = R * so2VectorPotential f μ x) ∧
    (∀ (ν : Fin 4) (R : ℝ), R ≠ 0 → ∀ x5 : ℝ,
      kkInducedMetric f R (Fin.snoc x x5) 4 ν.castSucc = R * so2VectorPotential f ν x) ∧
    ∃ C ≥ 0, ∀ (A B : Fin 5) (R : ℝ), R ≠ 0 → ∀ x5 : ℝ,
      |kkInducedMetric f R (Fin.snoc x x5) A B -
          kaluzaKleinMetric (Matrix.diagonal ![-1, 1, 1, 1]) R
            (fun ρ ↦ so2VectorPotential f ρ x) A B| ≤ C * R ^ 2 := by
  have hd : 0 < 4 := by decide
  have hlast : (4 : Fin 5) = Fin.last 4 := rfl
  refine ⟨fun R hR x5 ↦ ?_, fun μ R hR x5 ↦ ?_, fun ν R hR x5 ↦ ?_, ?_⟩
  · have hsnoc : (fun ρ : Fin 4 ↦ (Fin.snoc x x5 : Fin 5 → ℝ) ρ.castSucc) = x := by ext ρ; simp
    rw [hlast]
    exact kkInducedMetric_last_last hd hR (by simpa [hsnoc] using hf)
  · have hsnoc : (fun ρ : Fin 4 ↦ (Fin.snoc x x5 : Fin 5 → ℝ) ρ.castSucc) = x := by ext ρ; simp
    rw [hlast, kkInducedMetric_castSucc_last hd hR (by simpa [hsnoc] using hf), hsnoc]
  · have hsnoc : (fun ρ : Fin 4 ↦ (Fin.snoc x x5 : Fin 5 → ℝ) ρ.castSucc) = x := by ext ρ; simp
    rw [hlast, kkInducedMetric_last_castSucc hd hR (by simpa [hsnoc] using hf), hsnoc]
  · rw [← lorentzSign_four_eq_minkowski13Sign]
    exact kkInducedMetric_uniform_bound hd hf

/-! ### 4. `SO(2)` Gauge Transformations and Surface Invariance -/

/-- Two-dimensional orthogonal rotation matrix `[[cos α, -sin α], [sin α, cos α]]` in
`Matrix.unitaryGroup (Fin 2) ℝ`. -/
def so2Rotation (α : ℝ) : Matrix.unitaryGroup (Fin 2) ℝ :=
  ⟨Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => Real.cos α
      | 0, 1 => -Real.sin α
      | 1, 0 => Real.sin α
      | 1, 1 => Real.cos α,
    by
      rw [Matrix.mem_unitaryGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]
      · linear_combination Real.cos_sq_add_sin_sq α
      · ring
      · ring
      · linear_combination Real.cos_sq_add_sin_sq α⟩

/-- Definitional formula for the underlying `2 × 2` matrix of `so2Rotation`. -/
theorem so2Rotation_def (α : ℝ) :
    (so2Rotation α : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => Real.cos α
      | 0, 1 => -Real.sin α
      | 1, 0 => Real.sin α
      | 1, 1 => Real.cos α := by
  rfl

/-- Rotation of a real orthonormal `2`-frame in `ℝ^N` by angle `α : ℝ` via the canonical
`Matrix.unitaryGroup (Fin 2) ℝ` action (`e'_1 = cos α e_1 - sin α e_2`,
`e'_2 = sin α e_1 + cos α e_2`). -/
def rotateSO2Frame {N : ℕ} (α : ℝ) (f : finiteOrthonormalFrame ℝ 2 N) :
    finiteOrthonormalFrame ℝ 2 N :=
  so2Rotation α • f

/-- Definitional formula for `rotateSO2Frame`. -/
theorem rotateSO2Frame_def {N : ℕ} (α : ℝ) (f : finiteOrthonormalFrame ℝ 2 N) :
    rotateSO2Frame α f = so2Rotation α • f := by
  rfl

@[simp]
theorem rotateSO2Frame_zero_apply {N : ℕ} (α : ℝ) (f : finiteOrthonormalFrame ℝ 2 N) (k : Fin N) :
    (rotateSO2Frame α f).1 0 k = Real.cos α * f.1 0 k - Real.sin α * f.1 1 k := by
  simp [rotateSO2Frame_def, so2Rotation_def, Fin.sum_univ_two, sub_eq_add_neg]

@[simp]
theorem rotateSO2Frame_one_apply {N : ℕ} (α : ℝ) (f : finiteOrthonormalFrame ℝ 2 N) (k : Fin N) :
    (rotateSO2Frame α f).1 1 k = Real.sin α * f.1 0 k + Real.cos α * f.1 1 k := by
  simp [rotateSO2Frame_def, so2Rotation_def, Fin.sum_univ_two]

@[simp]
theorem rotateSO2Frame_zero {N : ℕ} (f : finiteOrthonormalFrame ℝ 2 N) :
    rotateSO2Frame 0 f = f := by
  have h1 : so2Rotation 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [so2Rotation_def]
  rw [rotateSO2Frame_def, h1, one_smul]

/-- Group-action law `rotateSO2Frame (α + β) f = rotateSO2Frame α (rotateSO2Frame β f)`. -/
theorem rotateSO2Frame_add {N : ℕ} (α β : ℝ) (f : finiteOrthonormalFrame ℝ 2 N) :
    rotateSO2Frame (α + β) f = rotateSO2Frame α (rotateSO2Frame β f) := by
  have hmul : so2Rotation (α + β) = so2Rotation α * so2Rotation β := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [so2Rotation_def, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;>
      ring
  rw [rotateSO2Frame_def, rotateSO2Frame_def, rotateSO2Frame_def, hmul, mul_smul]

/-- Local `SO(2)` frame rotations preserve the spanned Grassmannian `2`-plane (Section 2.2,
line 194, and Section 6, line 782). -/
theorem frameSpan_rotateSO2Frame {N : ℕ} (α : ℝ) (f : finiteOrthonormalFrame ℝ 2 N) :
    finiteGrassmannian.frameSpan (rotateSO2Frame α f).toFullRankFrame =
      finiteGrassmannian.frameSpan f.toFullRankFrame := by
  rw [rotateSO2Frame_def, finiteGrassmannian.frameSpan_toFullRankFrame_smul]

/-- Local `SO(2)` frame rotations preserve the orthogonal projection operator `frameProjectorOp`. -/
theorem frameProjectorOp_rotateSO2Frame {N : ℕ} (α : ℝ) (f : finiteOrthonormalFrame ℝ 2 N) :
    frameProjectorOp (rotateSO2Frame α f) = frameProjectorOp f := by
  rw [frameProjectorOp_def, frameProjectorOp_def, frameSpan_rotateSO2Frame]

/-- Exact `SO(2)` / `U(1)` gauge transformation law `A'_μ = A_μ - ∂_μ α` of `so2VectorPotential`
under a spacetime-dependent frame rotation `y ↦ rotateSO2Frame (α y) (f y)`. -/
theorem so2VectorPotential_rotateSO2Frame {d N : ℕ}
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N} {α : (Fin d → ℝ) → ℝ}
    {μ : Fin d} {x : Fin d → ℝ}
    (hf : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k) x)
    (hα : DifferentiableAt ℝ α x) :
    so2VectorPotential (fun y ↦ rotateSO2Frame (α y) (f y)) μ x =
      so2VectorPotential f μ x - partialDeriv α μ x := by
  have hcos : DifferentiableAt ℝ (fun y ↦ Real.cos (α y)) x :=
    (Real.hasDerivAt_cos (α x)).differentiableAt.comp x hα
  have hsin : DifferentiableAt ℝ (fun y ↦ Real.sin (α y)) x :=
    (Real.hasDerivAt_sin (α x)).differentiableAt.comp x hα
  have hpcos : partialDeriv (fun y ↦ Real.cos (α y)) μ x =
      -Real.sin (α x) * partialDeriv α μ x := by
    have hc : HasFDerivAt (fun y ↦ Real.cos (α y))
        ((-Real.sin (α x)) • fderiv ℝ α x) x :=
      (Real.hasDerivAt_cos (α x)).comp_hasFDerivAt x hα.hasFDerivAt
    simpa [partialDeriv_def] using partialDeriv_eq_of_hasFDerivAt hc (μ := μ)
  have hpsin : partialDeriv (fun y ↦ Real.sin (α y)) μ x =
      Real.cos (α x) * partialDeriv α μ x := by
    have hs : HasFDerivAt (fun y ↦ Real.sin (α y))
        (Real.cos (α x) • fderiv ℝ α x) x :=
      (Real.hasDerivAt_sin (α x)).comp_hasFDerivAt x hα.hasFDerivAt
    simpa [partialDeriv_def] using partialDeriv_eq_of_hasFDerivAt hs (μ := μ)
  have hf'0 : ∀ k : Fin N,
      DifferentiableAt ℝ (fun y ↦ (rotateSO2Frame (α y) (f y)).1 0 k) x := by
    intro k
    exact ((hcos.fun_mul (hf 0 k)).fun_sub (hsin.fun_mul (hf 1 k))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ rotateSO2Frame_zero_apply (α y) (f y) k)
  have h00 : (∑ k : Fin N, (f x).1 0 k * (f x).1 0 k) = 1 := by simpa using sum_frame_mul (f x) 0 0
  have h11 : (∑ k : Fin N, (f x).1 1 k * (f x).1 1 k) = 1 := by simpa using sum_frame_mul (f x) 1 1
  have h01 : (∑ k : Fin N, (f x).1 0 k * (f x).1 1 k) = 0 := by simpa using sum_frame_mul (f x) 0 1
  have h10 : (∑ k : Fin N, (f x).1 1 k * (f x).1 0 k) = 0 := by simpa using sum_frame_mul (f x) 1 0
  have hd00 : (∑ k : Fin N, (f x).1 0 k * partialDeriv (fun y ↦ (f y).1 0 k) μ x) = 0 := by
    rw [sum_frame_partialDeriv 0 0 (hf 0), realFrameConn_self_eq_zero hf 0]
  have hd11 : (∑ k : Fin N, (f x).1 1 k * partialDeriv (fun y ↦ (f y).1 1 k) μ x) = 0 := by
    rw [sum_frame_partialDeriv 1 1 (hf 1), realFrameConn_self_eq_zero hf 1]
  have hd10 : (∑ k : Fin N, (f x).1 1 k * partialDeriv (fun y ↦ (f y).1 0 k) μ x) =
      so2VectorPotential f μ x := by
    rw [sum_frame_partialDeriv 1 0 (hf 0), so2VectorPotential_def, ← realFrameConn_apply]
  have hd01 : (∑ k : Fin N, (f x).1 0 k * partialDeriv (fun y ↦ (f y).1 1 k) μ x) =
      -so2VectorPotential f μ x := by
    rw [sum_frame_partialDeriv 0 1 (hf 1), so2VectorPotential_eq_neg_realFrameConn hf, neg_neg]
  rw [so2VectorPotential_def, ← realFrameConn_apply (fun y ↦ rotateSO2Frame (α y) (f y)),
    ← sum_frame_partialDeriv 1 0 hf'0]
  have hp0 : ∀ k : Fin N,
      partialDeriv (fun y ↦ (rotateSO2Frame (α y) (f y)).1 0 k) μ x =
        (-Real.sin (α x) * partialDeriv α μ x) * (f x).1 0 k +
          Real.cos (α x) * partialDeriv (fun y ↦ (f y).1 0 k) μ x -
          (Real.cos (α x) * partialDeriv α μ x) * (f x).1 1 k -
          Real.sin (α x) * partialDeriv (fun y ↦ (f y).1 1 k) μ x := by
    intro k
    simp only [rotateSO2Frame_zero_apply]
    rw [partialDeriv_sub (hcos.fun_mul (hf 0 k)) (hsin.fun_mul (hf 1 k)),
      partialDeriv_mul hcos (hf 0 k), partialDeriv_mul hsin (hf 1 k), hpcos, hpsin]
    ring
  calc
    (∑ k : Fin N, (rotateSO2Frame (α x) (f x)).1 1 k *
        partialDeriv (fun y ↦ (rotateSO2Frame (α y) (f y)).1 0 k) μ x)
      = -partialDeriv α μ x *
          (Real.sin (α x) ^ 2 * (∑ k : Fin N, (f x).1 0 k * (f x).1 0 k) +
            Real.sin (α x) * Real.cos (α x) * (∑ k : Fin N, (f x).1 0 k * (f x).1 1 k) +
            Real.cos (α x) * Real.sin (α x) * (∑ k : Fin N, (f x).1 1 k * (f x).1 0 k) +
            Real.cos (α x) ^ 2 * (∑ k : Fin N, (f x).1 1 k * (f x).1 1 k)) +
        Real.sin (α x) * Real.cos (α x) *
          (∑ k : Fin N, (f x).1 0 k * partialDeriv (fun y ↦ (f y).1 0 k) μ x) -
        Real.sin (α x) ^ 2 *
          (∑ k : Fin N, (f x).1 0 k * partialDeriv (fun y ↦ (f y).1 1 k) μ x) +
        Real.cos (α x) ^ 2 *
          (∑ k : Fin N, (f x).1 1 k * partialDeriv (fun y ↦ (f y).1 0 k) μ x) -
        Real.cos (α x) * Real.sin (α x) *
          (∑ k : Fin N, (f x).1 1 k * partialDeriv (fun y ↦ (f y).1 1 k) μ x) := by
        simp only [rotateSO2Frame_one_apply, hp0, Finset.mul_sum, ← Finset.sum_add_distrib,
          sub_eq_add_neg, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (Real.cos (α x) ^ 2 + Real.sin (α x) ^ 2) * so2VectorPotential f μ x -
          (Real.cos (α x) ^ 2 + Real.sin (α x) ^ 2) * partialDeriv α μ x := by
        rw [h00, h11, h01, h10, hd00, hd11, hd10, hd01]
        ring
    _ = so2VectorPotential f μ x - partialDeriv α μ x := by
        rw [Real.cos_sq_add_sin_sq, one_mul, one_mul]

/-- Pointwise fifth-coordinate shift identity under a local `SO(2)` frame rotation (`R ≠ 0`):
shifting `x^5 ↦ x^5 + R α(x)` exactly compensates the rotation of the Grassmannian `2`-frame
(Section 3, lines 369–373, and Section 6, line 782). -/
theorem kkImmersion_rotateSO2Frame_add {d N : ℕ}
    (f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N) (α : (Fin d → ℝ) → ℝ)
    {R : ℝ} (hR : R ≠ 0) (x : Fin d → ℝ) (x5 : ℝ) :
    kkImmersion (fun y ↦ rotateSO2Frame (α y) (f y)) R (Fin.snoc x (x5 + R * α x)) =
      kkImmersion f R (Fin.snoc x x5) := by
  ext I
  refine Fin.addCases (fun μ ↦ ?_) (fun k ↦ ?_) I
  · simp
  · have hsnoc1 :
        (fun μ : Fin d ↦ (Fin.snoc x (x5 + R * α x) : Fin (d + 1) → ℝ) μ.castSucc) = x := by
      ext μ; simp
    have hsnoc2 : (fun μ : Fin d ↦ (Fin.snoc x x5 : Fin (d + 1) → ℝ) μ.castSucc) = x := by
      ext μ; simp
    have hdiv : (x5 + R * α x) / R = x5 / R + α x := by
      rw [add_div, mul_div_cancel_left₀ _ hR]
    simp only [kkImmersion_natAdd, hsnoc1, hsnoc2, Fin.snoc_last, kkRingVec_apply,
      rotateSO2Frame_zero_apply, rotateSO2Frame_one_apply, hdiv, Real.cos_add, Real.sin_add]
    linear_combination
      R * ((f x).1 0 k * Real.cos (x5 / R) + (f x).1 1 k * Real.sin (x5 / R)) *
        Real.cos_sq_add_sin_sq (α x)

/-- Inverse fifth-coordinate shift form `X'(x, x^5) = X(x, x^5 - R α(x))` when `R ≠ 0`. -/
theorem kkImmersion_rotateSO2Frame_sub {d N : ℕ}
    (f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N) (α : (Fin d → ℝ) → ℝ)
    {R : ℝ} (hR : R ≠ 0) (x : Fin d → ℝ) (x5 : ℝ) :
    kkImmersion (fun y ↦ rotateSO2Frame (α y) (f y)) R (Fin.snoc x x5) =
      kkImmersion f R (Fin.snoc x (x5 - R * α x)) := by
  have h := kkImmersion_rotateSO2Frame_add f α hR x (x5 - R * α x)
  simpa [sub_add_cancel] using h

/-- Local `SO(2)` gauge transformations leave the immersed `(d + 1)`-dimensional Kaluza–Klein
surface `Set.range (kkImmersion f R)` strictly unchanged when `R ≠ 0` (Section 3, lines 369–373). -/
theorem range_kkImmersion_rotateSO2Frame {d N : ℕ}
    (f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N) (α : (Fin d → ℝ) → ℝ)
    {R : ℝ} (hR : R ≠ 0) :
    Set.range (kkImmersion (fun y ↦ rotateSO2Frame (α y) (f y)) R) =
      Set.range (kkImmersion f R) := by
  ext X
  simp only [Set.mem_range]
  constructor
  · rintro ⟨z, rfl⟩
    have hz : z = Fin.snoc (fun μ ↦ z μ.castSucc) (z (Fin.last d)) := by
      ext A; refine Fin.lastCases ?_ (fun μ ↦ ?_) A <;> simp
    refine ⟨Fin.snoc (fun μ ↦ z μ.castSucc)
        (z (Fin.last d) - R * α (fun μ ↦ z μ.castSucc)), ?_⟩
    conv_rhs => rw [hz]
    exact (kkImmersion_rotateSO2Frame_sub f α hR _ _).symm
  · rintro ⟨z, rfl⟩
    have hz : z = Fin.snoc (fun μ ↦ z μ.castSucc) (z (Fin.last d)) := by
      ext A; refine Fin.lastCases ?_ (fun μ ↦ ?_) A <;> simp
    refine ⟨Fin.snoc (fun μ ↦ z μ.castSucc)
        (z (Fin.last d) + R * α (fun μ ↦ z μ.castSucc)), ?_⟩
    conv_rhs => rw [hz]
    exact kkImmersion_rotateSO2Frame_add f α hR _ _

end

end Papers.arxiv_1308_1092
