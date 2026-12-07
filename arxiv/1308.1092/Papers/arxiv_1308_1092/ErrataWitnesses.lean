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
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_1308_1092.ChargedSphereExample
public import Papers.arxiv_1308_1092.Defs
public import Papers.arxiv_1308_1092.PlaneWaveExample

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Counterexample Witnesses for Source Statement Discrepancies

Constructs explicit smooth witnesses on the shared Grassmannian, tetrad, and slice-pullback
carriers from `Papers.arxiv_1308_1092.Defs`, `PlaneWaveExample`, and `ChargedSphereExample`,
documenting the five sign and index discrepancies in `arXiv:1308.1092v3` together with verification
of the corresponding repaired identities under standard Lean axioms.

## Main declarations

- `printedChristoffelEq8`, `conformalTetrad3D`, `printedChristoffelEq8_conformalTetrad3D_not_symm`,
  `printedChristoffelEq8_conformalTetrad3D_covDeriv_ne`,
  `christoffelSymbol_conformalTetrad3D_covDeriv_eq`: sign discrepancy in the printed Christoffel
  formula relative to index symmetry and tetrad covariant-derivative compatibility.
- `tiltedPhaseFrame`, `ymFieldStrength_tiltedPhaseFrame_ne_zero`,
  `projector_commutator_tiltedPhaseFrame_ne`, `projector_commutator_tiltedPhaseFrame_eq_I_smul`,
  `adiabaticPhasePath`, `adiabaticPhaseCoeff`,
  `wilczekZee_adiabaticPhase_ne_without_I_and_eq_with_I`: omitted factor of `i` in the
  Grassmannian projector curvature relation and adiabatic parallel-transport equation under
  Hermitian gauge potentials.
- `printedHSGConnSO2`, `printedHSGConnSO2_eq_neg_hsgConnSO2`,
  `hsgConnSO2_and_printed_sphereWave`, `printedHSGConnSO2_sphereWave_ne_pullback`: sign discrepancy
  (`-1/2` versus `+1/2`) in the `SO(2)` hidden-spatial-geometry gauge potential formula, witnessed
  on `sphereWaveImmersion` and `sphereWaveTetrad` (`PlaneWaveExample`).
- `tangentMetric_sphereWaveImmersion_swapped_ne`,
  `pullbackPotential_spacetimeXYSlice_sigma_ne_and_tau_eq`: transposed `dσ²`/`dτ²` metric
  coefficients on the `yt`-slice sphere immersion and component-index swap (`A_σ` versus `A_τ`) on
  the `xy`-slice pullback (`PlaneWaveExample`).
- `chargedSphere_fieldStrength_pullback_sign`: antisymmetry sign (`F_{στ} = -F_{tx}` versus
  `+F_{tx}`) on the `(x, t) = (σ, τ)` slice of a positively charged spherical shell
  (`ChargedSphereExample`).

## Source correspondence

- `FOOP-ThreeSchools.tex` (`arXiv:1308.1092v3`):
  1. Section 2.3, line 262 (Eq. (8)) vs. lines 255–257 (Eq. (7)).
  2. Section 2.2, lines 229–230 and Section 2.4, line 298 (Eq. (10)) under Eq. (4).
  3. Section 5, Eqs. (25)–(26), lines 472 and 476.
  4. Section 5.1, Eq. (30) (line 543), line 553, and Eq. (34) (line 606).
  5. Section 5.3, line 742 (`F_{\sigma\tau}` sign under `x = \sigma, t = \tau`).

## Formalization notes

Documents all five compiled-source statement discrepancies listed in
`README.md` (`## Formalization Notes`).
-/

public section

open scoped Matrix ContDiff
open TauCeti

namespace Papers.arxiv_1308_1092

noncomputable section

/-! ### Internal Derivative and Algebra Helpers -/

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

@[simp]
private lemma leviCivita3_self₁₂ (a c : Fin 3) : leviCivita3 a a c = 0 := by
  linarith [leviCivita3_swap₁₂ a a c]

@[simp]
private lemma leviCivita3_self₂₃ (a b : Fin 3) : leviCivita3 a b b = 0 := by
  rw [leviCivita3_cycle]
  exact leviCivita3_self₁₂ b a

@[simp]
private lemma leviCivita3_self₁₃ (a b : Fin 3) : leviCivita3 a b a = 0 := by
  rw [leviCivita3_cycle, leviCivita3_cycle]
  exact leviCivita3_self₁₂ a b

/-! ### 1. Christoffel Symbol Sign Discrepancy -/

/-- Literal Christoffel expression with `- ∂_k g_{jm}` in the middle term:
`½ ∑_m g^{im} (∂_j g_{mk} - ∂_k g_{jm} - ∂_m g_{jk})`. -/
def printedChristoffelEq8 {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (i j k : Fin n) (x : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ m : Fin n, (g x)⁻¹ i m *
    (partialDeriv (fun y ↦ g y m k) j x - partialDeriv (fun y ↦ g y j m) k x -
      partialDeriv (fun y ↦ g y j k) m x)

/-- Definitional formula for `printedChristoffelEq8`. -/
theorem printedChristoffelEq8_def {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (i j k : Fin n) (x : Fin n → ℝ) :
    printedChristoffelEq8 g i j k x =
      (1 / 2 : ℝ) * ∑ m : Fin n, (g x)⁻¹ i m *
        (partialDeriv (fun y ↦ g y m k) j x - partialDeriv (fun y ↦ g y j m) k x -
          partialDeriv (fun y ↦ g y j k) m x) := by rfl

/-- Smooth positively oriented conformally flat 3D tetrad field `u(x) = exp(x_0) I_3`. -/
def conformalTetrad3D (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Real.exp (x 0) • 1

/-- Definitional formula for `conformalTetrad3D`. -/
theorem conformalTetrad3D_def (x : Fin 3 → ℝ) :
    conformalTetrad3D x = Real.exp (x 0) • 1 := by rfl

@[simp]
theorem conformalTetrad3D_apply (x : Fin 3 → ℝ) (a j : Fin 3) :
    conformalTetrad3D x a j = if a = j then Real.exp (x 0) else 0 := by
  simp [conformalTetrad3D_def, Matrix.one_apply]

/-- Every matrix entry of `conformalTetrad3D` is globally `C^∞` smooth on `ℝ³`. -/
theorem contDiff_conformalTetrad3D (a j : Fin 3) :
    ContDiff ℝ ∞ (fun x : Fin 3 → ℝ ↦ conformalTetrad3D x a j) := by
  by_cases haj : a = j
  · subst haj
    simp only [conformalTetrad3D_apply, ↓reduceIte]
    exact Real.contDiff_exp.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3)).contDiff
  · simp only [conformalTetrad3D_apply, haj, ↓reduceIte]
    exact contDiff_const

/-- `conformalTetrad3D` has strictly positive determinant `exp(x_0)^3 > 0` everywhere on `ℝ³`. -/
theorem det_conformalTetrad3D_pos (x : Fin 3 → ℝ) : 0 < (conformalTetrad3D x).det := by
  rw [conformalTetrad3D_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  exact pow_pos (Real.exp_pos (x 0)) 3

private lemma partialDeriv_conformalTetrad3D (a k m : Fin 3) (x : Fin 3 → ℝ) :
    partialDeriv (fun y ↦ conformalTetrad3D y a k) m x =
      if a = k ∧ m = 0 then Real.exp (x 0) else 0 := by
  by_cases hak : a = k
  · subst hak
    simp only [conformalTetrad3D_apply, ↓reduceIte, true_and]
    by_cases hm : m = 0
    · subst hm
      simp [partialDeriv_coord_same 0 x (Real.hasDerivAt_exp (x 0))]
    · simp [hm, partialDeriv_coord_ne (Ne.symm hm) x (Real.hasDerivAt_exp (x 0))]
  · simp [hak]

private lemma tetradMetric_conformalTetrad3D (x : Fin 3 → ℝ) :
    tetradMetric (conformalTetrad3D x) = (Real.exp (x 0) ^ 2) • 1 := by
  ext j k
  rw [tetradMetric_apply]
  simp only [conformalTetrad3D_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [Fin.sum_univ_three]
  fin_cases j <;> fin_cases k <;> simp [sq]

private lemma inv_tetradMetric_conformalTetrad3D (x : Fin 3 → ℝ) :
    (tetradMetric (conformalTetrad3D x))⁻¹ = ((Real.exp (x 0) ^ 2)⁻¹) • 1 := by
  rw [tetradMetric_conformalTetrad3D]
  apply Matrix.inv_eq_right_inv
  have hne : Real.exp (x 0) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.exp_ne_zero (x 0))
  rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hne, one_smul]

private lemma partialDeriv_tetradMetric_conformalTetrad3D (j k m : Fin 3) (x : Fin 3 → ℝ) :
    partialDeriv (fun y ↦ tetradMetric (conformalTetrad3D y) j k) m x =
      if j = k ∧ m = 0 then 2 * Real.exp (x 0) ^ 2 else 0 := by
  have hfun : (fun y ↦ tetradMetric (conformalTetrad3D y) j k) =
      fun y ↦ if j = k then Real.exp (y 0) ^ 2 else 0 := by
    ext y
    rw [tetradMetric_conformalTetrad3D]
    simp [Matrix.one_apply]
  rw [hfun]
  have hderiv : HasDerivAt (fun t : ℝ ↦ Real.exp t ^ 2) (2 * Real.exp (x 0) ^ 2) (x 0) := by
    have h := (Real.hasDerivAt_exp (x 0)).pow 2
    convert h using 1
    ring
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, true_and]
    by_cases hm : m = 0
    · subst hm
      simp [partialDeriv_coord_same 0 x hderiv]
    · simp [hm, partialDeriv_coord_ne (Ne.symm hm) x hderiv]
  · simp [hjk]

/-- The Haagensen–Johnson gauge potential of `conformalTetrad3D` evaluates identically to
`leviCivita3 a 0 j`. -/
theorem haagensenJohnsonA_conformalTetrad3D (a j : Fin 3) (x : Fin 3 → ℝ) :
    haagensenJohnsonA conformalTetrad3D a j x = leviCivita3 a 0 j := by
  rw [haagensenJohnsonA_def, conformalTetrad3D_def, Matrix.det_smul, Fintype.card_fin,
    Matrix.det_one, mul_one]
  simp only [partialDeriv_conformalTetrad3D, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Fin.sum_univ_three]
  have he : Real.exp (x 0) ^ 3 ≠ 0 := pow_ne_zero 3 (Real.exp_ne_zero (x 0))
  fin_cases a <;> fin_cases j <;> simp <;> field_simp [he]

/-- On the smooth positively oriented 3D tetrad `conformalTetrad3D`, `printedChristoffelEq8`
fails lower-index symmetry in `(j, k)` at `x = 0` (`1 ≠ -1`). -/
theorem printedChristoffelEq8_conformalTetrad3D_not_symm :
    printedChristoffelEq8 (fun y ↦ tetradMetric (conformalTetrad3D y)) 1 0 1 0 = 1 ∧
      printedChristoffelEq8 (fun y ↦ tetradMetric (conformalTetrad3D y)) 1 1 0 0 = -1 ∧
      printedChristoffelEq8 (fun y ↦ tetradMetric (conformalTetrad3D y)) 1 0 1 0 ≠
        printedChristoffelEq8 (fun y ↦ tetradMetric (conformalTetrad3D y)) 1 1 0 0 := by
  have h01 : printedChristoffelEq8 (fun y ↦ tetradMetric (conformalTetrad3D y)) 1 0 1 0 = 1 := by
    rw [printedChristoffelEq8_def, inv_tetradMetric_conformalTetrad3D, Fin.sum_univ_three]
    simp only [partialDeriv_tetradMetric_conformalTetrad3D, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    norm_num
  have h10 : printedChristoffelEq8 (fun y ↦ tetradMetric (conformalTetrad3D y)) 1 1 0 0 = -1 := by
    rw [printedChristoffelEq8_def, inv_tetradMetric_conformalTetrad3D, Fin.sum_univ_three]
    simp only [partialDeriv_tetradMetric_conformalTetrad3D, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    norm_num
  refine ⟨h01, h10, ?_⟩
  rw [h01, h10]
  norm_num

/-- With the standard Levi-Civita `christoffelSymbol`, `conformalTetrad3D` and its
`haagensenJohnsonA` potential satisfy the tetrad covariant-derivative compatibility relation for
all indices and points. -/
theorem christoffelSymbol_conformalTetrad3D_covDeriv_eq (a j k : Fin 3) (x : Fin 3 → ℝ) :
    partialDeriv (fun y ↦ conformalTetrad3D y a k) j x +
        ∑ b : Fin 3, ∑ c : Fin 3,
          leviCivita3 a b c * haagensenJohnsonA conformalTetrad3D b j x *
            conformalTetrad3D x c k =
      ∑ s : Fin 3,
        christoffelSymbol (fun y ↦ tetradMetric (conformalTetrad3D y)) s j k x *
          conformalTetrad3D x a s := by
  rw [partialDeriv_conformalTetrad3D]
  simp only [christoffelSymbol_def, inv_tetradMetric_conformalTetrad3D,
    partialDeriv_tetradMetric_conformalTetrad3D, haagensenJohnsonA_conformalTetrad3D,
    conformalTetrad3D_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_three]
  have he : Real.exp (x 0) ≠ 0 := Real.exp_ne_zero (x 0)
  fin_cases a <;> fin_cases j <;> fin_cases k <;> simp <;> field_simp [he]

/-- Replacing `christoffelSymbol` by `printedChristoffelEq8` violates the tetrad
covariant-derivative relation on `conformalTetrad3D` at `(a, j, k) = (1, 1, 0)` and `x = 0`. -/
theorem printedChristoffelEq8_conformalTetrad3D_covDeriv_ne :
    partialDeriv (fun y ↦ conformalTetrad3D y 1 0) 1 0 +
        ∑ b : Fin 3, ∑ c : Fin 3,
          leviCivita3 1 b c * haagensenJohnsonA conformalTetrad3D b 1 0 *
            conformalTetrad3D 0 c 0 ≠
      ∑ s : Fin 3,
        printedChristoffelEq8 (fun y ↦ tetradMetric (conformalTetrad3D y)) s 1 0 0 *
          conformalTetrad3D 0 1 s := by
  have hlhs : partialDeriv (fun y ↦ conformalTetrad3D y 1 0) 1 0 +
      ∑ b : Fin 3, ∑ c : Fin 3,
        leviCivita3 1 b c * haagensenJohnsonA conformalTetrad3D b 1 0 *
          conformalTetrad3D 0 c 0 = 1 := by
    rw [partialDeriv_conformalTetrad3D]
    simp [haagensenJohnsonA_conformalTetrad3D, Fin.sum_univ_three]
  have hrhs : ∑ s : Fin 3,
      printedChristoffelEq8 (fun y ↦ tetradMetric (conformalTetrad3D y)) s 1 0 0 *
        conformalTetrad3D 0 1 s = -1 := by
    rw [Fin.sum_univ_three]
    simp [conformalTetrad3D_apply, printedChristoffelEq8_conformalTetrad3D_not_symm.2.1]
  rw [hlhs, hrhs]
  norm_num

/-! ### 2. Factor of `i` in Grassmannian Curvature and Adiabatic Transport -/

private lemma star_cexp_neg_I (t : ℝ) :
    star (Complex.exp (-Complex.I * (t : ℂ))) = Complex.exp (Complex.I * (t : ℂ)) := by
  rw [RCLike.star_def, ← Complex.exp_conj]
  simp

private lemma star_complex_ofReal (r : ℝ) : star (r : ℂ) = (r : ℂ) := by
  rw [RCLike.star_def, Complex.conj_ofReal]

private lemma cexp_neg_mul_pos (t : ℝ) :
    Complex.exp (-Complex.I * (t : ℂ)) * Complex.exp (Complex.I * (t : ℂ)) = 1 := by
  rw [← Complex.exp_add]; simp

private lemma hasDerivAt_ofReal_comp {g : ℝ → ℝ} {g' t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s : ℝ ↦ (g s : ℂ)) (g' : ℂ) t :=
  hg.ofReal_comp

/-- Smooth complex Grassmannian `1`-frame in `ℂ²` (`n = 1 < N = 2`) given by
`e(t, x) = (cos x, exp(-i t) sin x)`. -/
def tiltedPhaseFrame (y : Fin 2 → ℝ) : finiteOrthonormalFrame ℂ 1 2 :=
  ⟨fun _ ↦ ![(Real.cos (y 1) : ℂ),
      Complex.exp (-Complex.I * (y 0 : ℂ)) * (Real.sin (y 1) : ℂ)], by
    rw [orthonormal_iff_ite]
    intro a b
    fin_cases a; fin_cases b
    simp only [↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one, star_mul, star_complex_ofReal,
      star_cexp_neg_I]
    have hcs : ((Real.cos (y 1)) ^ 2 : ℂ) + ((Real.sin (y 1)) ^ 2 : ℂ) = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (y 1)
    linear_combination ((Real.sin (y 1)) ^ 2 : ℂ) * cexp_neg_mul_pos (y 0) + hcs⟩

@[simp]
theorem tiltedPhaseFrame_apply_zero (y : Fin 2 → ℝ) (a : Fin 1) :
    (tiltedPhaseFrame y).1 a 0 = (Real.cos (y 1) : ℂ) := by
  fin_cases a; rfl

@[simp]
theorem tiltedPhaseFrame_apply_one (y : Fin 2 → ℝ) (a : Fin 1) :
    (tiltedPhaseFrame y).1 a 1 =
      Complex.exp (-Complex.I * (y 0 : ℂ)) * (Real.sin (y 1) : ℂ) := by
  fin_cases a; rfl

/-- The coordinate vectors of `tiltedPhaseFrame` are globally `C^∞` smooth on `ℝ²`. -/
theorem contDiff_tiltedPhaseFrame :
    ContDiff ℝ ∞ (fun y : Fin 2 → ℝ ↦ (tiltedPhaseFrame y).1) := by
  refine contDiff_pi.mpr fun a ↦ contDiff_pi.mpr fun k ↦ ?_
  fin_cases a; fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, tiltedPhaseFrame_apply_zero]
    exact Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).contDiff)
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, tiltedPhaseFrame_apply_one]
    have h0 : ContDiff ℝ ∞ (fun y : Fin 2 → ℝ ↦ -Complex.I * (y 0 : ℂ)) :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).contDiff)
    have h1 : ContDiff ℝ ∞ (fun y : Fin 2 → ℝ ↦ (Real.sin (y 1) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).contDiff)
    exact (Complex.contDiff_exp.comp h0).mul h1

private lemma hasDerivAt_cexp_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ)))
      (c * Complex.exp (c * (t : ℂ))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by
    have h := (hasDerivAt_ofReal_comp (hasDerivAt_id t)).const_mul c
    simpa using h
  have h := (Complex.hasDerivAt_exp (c * (t : ℂ))).comp t hlin
  dsimp only [Function.comp_def] at h
  convert h using 1
  ring

private lemma differentiableAt_tiltedPhaseFrame (y : Fin 2 → ℝ) (a : Fin 1) (k : Fin 2) :
    DifferentiableAt ℝ (fun z ↦ (tiltedPhaseFrame z).1 a k) y :=
  ((contDiff_pi.mp (contDiff_pi.mp contDiff_tiltedPhaseFrame a) k).differentiable
    (by simp)).differentiableAt

private lemma grassmannianConn_tiltedPhaseFrame_zero (y : Fin 2 → ℝ) :
    grassmannianConn tiltedPhaseFrame 0 y 0 0 = ((Real.sin (y 1)) ^ 2 : ℂ) := by
  rw [grassmannianConn_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two, partialDeriv_frameVec_apply (differentiableAt_tiltedPhaseFrame y 0) 0,
    partialDeriv_frameVec_apply (differentiableAt_tiltedPhaseFrame y 0) 1]
  simp only [frameVec_apply, Pi.star_apply, tiltedPhaseFrame_apply_zero,
    tiltedPhaseFrame_apply_one, star_mul, star_complex_ofReal, star_cexp_neg_I]
  have hd0 : partialDeriv (fun z : Fin 2 → ℝ ↦ (Real.cos (z 1) : ℂ)) 0 y = 0 :=
    partialDeriv_coord_ne (by decide) y (hasDerivAt_ofReal_comp (Real.hasDerivAt_cos (y 1)))
  have hd1 : partialDeriv
      (fun z : Fin 2 → ℝ ↦ Complex.exp (-Complex.I * (z 0 : ℂ)) * (Real.sin (z 1) : ℂ)) 0 y =
      (-Complex.I * Complex.exp (-Complex.I * (y 0 : ℂ))) * (Real.sin (y 1) : ℂ) :=
    partialDeriv_mul_coords_zero y (hasDerivAt_cexp_mul (-Complex.I) (y 0))
      (hasDerivAt_ofReal_comp (Real.hasDerivAt_sin (y 1)))
  rw [hd0, hd1]
  have hexp : Complex.exp (Complex.I * (y 0 : ℂ)) * Complex.exp (-Complex.I * (y 0 : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  calc
    Complex.I * (0 * (Real.cos (y 1) : ℂ) +
        (-Complex.I * Complex.exp (-Complex.I * (y 0 : ℂ)) * (Real.sin (y 1) : ℂ)) *
          ((Real.sin (y 1) : ℂ) * Complex.exp (Complex.I * (y 0 : ℂ))))
      = -(Complex.I * Complex.I) * ((Real.sin (y 1)) ^ 2 : ℂ) *
          (Complex.exp (Complex.I * (y 0 : ℂ)) * Complex.exp (-Complex.I * (y 0 : ℂ))) := by ring
    _ = ((Real.sin (y 1)) ^ 2 : ℂ) := by rw [Complex.I_mul_I, hexp]; ring

private lemma grassmannianConn_tiltedPhaseFrame_one (y : Fin 2 → ℝ) :
    grassmannianConn tiltedPhaseFrame 1 y 0 0 = 0 := by
  rw [grassmannianConn_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two, partialDeriv_frameVec_apply (differentiableAt_tiltedPhaseFrame y 0) 0,
    partialDeriv_frameVec_apply (differentiableAt_tiltedPhaseFrame y 0) 1]
  simp only [frameVec_apply, Pi.star_apply, tiltedPhaseFrame_apply_zero,
    tiltedPhaseFrame_apply_one, star_mul, star_complex_ofReal, star_cexp_neg_I]
  have hd0 : partialDeriv (fun z : Fin 2 → ℝ ↦ (Real.cos (z 1) : ℂ)) 1 y =
      ((-Real.sin (y 1) : ℝ) : ℂ) :=
    partialDeriv_coord_same 1 y (hasDerivAt_ofReal_comp (Real.hasDerivAt_cos (y 1)))
  have hd1 : partialDeriv
      (fun z : Fin 2 → ℝ ↦ Complex.exp (-Complex.I * (z 0 : ℂ)) * (Real.sin (z 1) : ℂ)) 1 y =
      Complex.exp (-Complex.I * (y 0 : ℂ)) * (Real.cos (y 1) : ℂ) :=
    partialDeriv_mul_coords_one y (hasDerivAt_cexp_mul (-Complex.I) (y 0))
      (hasDerivAt_ofReal_comp (Real.hasDerivAt_sin (y 1)))
  rw [hd0, hd1, Complex.ofReal_neg]
  linear_combination Complex.I * (Real.cos (y 1) : ℂ) * (Real.sin (y 1) : ℂ) *
    cexp_neg_mul_pos (y 0)

/-- At `![0, π / 4]`, the Yang–Mills field strength of `grassmannianConn tiltedPhaseFrame` is
non-zero with `(0, 0)`-entry `-1`. -/
theorem ymFieldStrength_tiltedPhaseFrame_ne_zero :
    ymFieldStrength (grassmannianConn tiltedPhaseFrame) 0 1 ![0, Real.pi / 4] 0 0 = -1 ∧
      ymFieldStrength (grassmannianConn tiltedPhaseFrame) 0 1 ![0, Real.pi / 4] ≠ 0 := by
  have hval : ymFieldStrength (grassmannianConn tiltedPhaseFrame) 0 1 ![0, Real.pi / 4] 0 0 =
      -1 := by
    rw [ymFieldStrength_def]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, matPartialDeriv_apply,
      Matrix.mul_apply, Fin.sum_univ_one]
    have hA1 : (fun y ↦ grassmannianConn tiltedPhaseFrame 1 y 0 0) = fun _ ↦ 0 :=
      funext grassmannianConn_tiltedPhaseFrame_one
    have hA0 : (fun y ↦ grassmannianConn tiltedPhaseFrame 0 y 0 0) =
        fun y ↦ ((Real.sin (y 1)) ^ 2 : ℂ) :=
      funext grassmannianConn_tiltedPhaseFrame_zero
    rw [hA1, hA0, partialDeriv_const]
    have hs2 : HasDerivAt (fun s : ℝ ↦ ((Real.sin s) ^ 2 : ℂ)) 1 (Real.pi / 4) := by
      have hr : HasDerivAt (fun s : ℝ ↦ (Real.sin s) ^ 2) 1 (Real.pi / 4) := by
        have hp := (Real.hasDerivAt_sin (Real.pi / 4)).pow 2
        convert hp using 1
        rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
        linarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      simpa [Complex.ofReal_pow] using hasDerivAt_ofReal_comp hr
    have hd : partialDeriv (fun y : Fin 2 → ℝ ↦ ((Real.sin (y 1)) ^ 2 : ℂ)) 1
        ![0, Real.pi / 4] = 1 :=
      partialDeriv_coord_same 1 (![0, Real.pi / 4]) hs2
    rw [hd]; ring
  refine ⟨hval, fun hzero ↦ ?_⟩
  rw [hzero] at hval
  simp at hval

private lemma lhs_projector_commutator_tiltedPhaseFrame (j k : Fin 2) :
    (frameMatrix (tiltedPhaseFrame ![0, Real.pi / 4]) *
        ymFieldStrength (grassmannianConn tiltedPhaseFrame) 0 1 ![0, Real.pi / 4] *
        (frameMatrix (tiltedPhaseFrame ![0, Real.pi / 4]))ᴴ) j k = -(1 / 2 : ℂ) := by
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply, frameMatrix_apply,
    ymFieldStrength_tiltedPhaseFrame_ne_zero.1]
  have hsq : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  fin_cases j <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, tiltedPhaseFrame_apply_zero,
      tiltedPhaseFrame_apply_one, star_mul, star_complex_ofReal, star_cexp_neg_I] <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_pi_div_four,
      Real.sin_pi_div_four, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, mul_one,
      Complex.ofReal_div, Complex.ofReal_ofNat] <;>
    linear_combination -hsq / 4

private lemma rhs_projector_commutator_tiltedPhaseFrame (j k : Fin 2) :
    (frameProjectorMat (tiltedPhaseFrame ![0, Real.pi / 4]) *
        (matPartialDeriv (fun y ↦ frameProjectorMat (tiltedPhaseFrame y)) 0 ![0, Real.pi / 4] *
            matPartialDeriv (fun y ↦ frameProjectorMat (tiltedPhaseFrame y)) 1 ![0, Real.pi / 4] -
          matPartialDeriv (fun y ↦ frameProjectorMat (tiltedPhaseFrame y)) 1 ![0, Real.pi / 4] *
            matPartialDeriv (fun y ↦ frameProjectorMat (tiltedPhaseFrame y)) 0
              ![0, Real.pi / 4])) j k = Complex.I / 2 := by
  let P : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ := fun y ↦ frameProjectorMat (tiltedPhaseFrame y)
  let y₀ : Fin 2 → ℝ := ![0, Real.pi / 4]
  have hsq_r : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hP00 : ∀ y, P y 0 0 = ((Real.cos (y 1)) ^ 2 : ℂ) := fun y ↦ by
    simp only [P, frameProjectorMat_apply, Fin.sum_univ_one, tiltedPhaseFrame_apply_zero,
      star_complex_ofReal, sq]
  have hP01 : ∀ y, P y 0 1 =
      Complex.exp (Complex.I * (y 0 : ℂ)) *
        ((Real.cos (y 1) * Real.sin (y 1) : ℝ) : ℂ) := fun y ↦ by
    simp only [P, frameProjectorMat_apply, Fin.sum_univ_one, tiltedPhaseFrame_apply_zero,
      tiltedPhaseFrame_apply_one, star_mul, star_complex_ofReal, star_cexp_neg_I,
      Complex.ofReal_mul]
    ring
  have hP10 : ∀ y, P y 1 0 =
      Complex.exp (-Complex.I * (y 0 : ℂ)) * ((Real.cos (y 1) * Real.sin (y 1) : ℝ) : ℂ) :=
    fun y ↦ by
      simp only [P, frameProjectorMat_apply, Fin.sum_univ_one, tiltedPhaseFrame_apply_zero,
        tiltedPhaseFrame_apply_one, star_complex_ofReal, Complex.ofReal_mul]
      ring
  have hP11 : ∀ y, P y 1 1 = ((Real.sin (y 1)) ^ 2 : ℂ) := fun y ↦ by
    simp only [P, frameProjectorMat_apply, Fin.sum_univ_one, tiltedPhaseFrame_apply_one,
      star_mul, star_complex_ofReal, star_cexp_neg_I]
    linear_combination ((Real.sin (y 1)) ^ 2 : ℂ) * cexp_neg_mul_pos (y 0)
  have hcs_val : Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4) = 1 / 2 := by
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four]; linarith
  have hcs_deriv : HasDerivAt (fun s : ℝ ↦ ((Real.cos s * Real.sin s : ℝ) : ℂ)) 0 (y₀ 1) := by
    have hr : HasDerivAt (fun s : ℝ ↦ Real.cos s * Real.sin s) 0 (Real.pi / 4) := by
      have hm := (Real.hasDerivAt_cos (Real.pi / 4)).mul (Real.hasDerivAt_sin (Real.pi / 4))
      convert hm using 1
      rw [Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
    simpa [y₀] using hasDerivAt_ofReal_comp hr
  have hc2_deriv : HasDerivAt (fun s : ℝ ↦ ((Real.cos s) ^ 2 : ℂ)) (-1) (y₀ 1) := by
    have hr : HasDerivAt (fun s : ℝ ↦ (Real.cos s) ^ 2) (-1) (Real.pi / 4) := by
      have hp := (Real.hasDerivAt_cos (Real.pi / 4)).pow 2
      convert hp using 1
      rw [Real.cos_pi_div_four, Real.sin_pi_div_four]; linarith
    simpa [y₀, Complex.ofReal_pow] using hasDerivAt_ofReal_comp hr
  have hs2_deriv : HasDerivAt (fun s : ℝ ↦ ((Real.sin s) ^ 2 : ℂ)) 1 (y₀ 1) := by
    have hr : HasDerivAt (fun s : ℝ ↦ (Real.sin s) ^ 2) 1 (Real.pi / 4) := by
      have hp := (Real.hasDerivAt_sin (Real.pi / 4)).pow 2
      convert hp using 1
      rw [Real.cos_pi_div_four, Real.sin_pi_div_four]; linarith
    simpa [y₀, Complex.ofReal_pow] using hasDerivAt_ofReal_comp hr
  have hd0_00 : matPartialDeriv P 0 y₀ 0 0 = 0 := by
    rw [matPartialDeriv_apply, show (fun y ↦ P y 0 0) = _ from funext hP00]
    exact partialDeriv_coord_ne (by decide) y₀ hc2_deriv
  have hd0_11 : matPartialDeriv P 0 y₀ 1 1 = 0 := by
    rw [matPartialDeriv_apply, show (fun y ↦ P y 1 1) = _ from funext hP11]
    exact partialDeriv_coord_ne (by decide) y₀ hs2_deriv
  have hd0_01 : matPartialDeriv P 0 y₀ 0 1 = Complex.I / 2 := by
    rw [matPartialDeriv_apply, show (fun y ↦ P y 0 1) = _ from funext hP01,
      partialDeriv_mul_coords_zero y₀ (hasDerivAt_cexp_mul Complex.I (y₀ 0)) hcs_deriv]
    simp only [y₀, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, mul_one, hcs_val, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    ring
  have hd0_10 : matPartialDeriv P 0 y₀ 1 0 = -Complex.I / 2 := by
    rw [matPartialDeriv_apply, show (fun y ↦ P y 1 0) = _ from funext hP10,
      partialDeriv_mul_coords_zero y₀ (hasDerivAt_cexp_mul (-Complex.I) (y₀ 0)) hcs_deriv]
    simp only [y₀, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, mul_one, hcs_val, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    ring
  have hd1_00 : matPartialDeriv P 1 y₀ 0 0 = -1 := by
    rw [matPartialDeriv_apply, show (fun y ↦ P y 0 0) = _ from funext hP00]
    exact partialDeriv_coord_same 1 y₀ hc2_deriv
  have hd1_11 : matPartialDeriv P 1 y₀ 1 1 = 1 := by
    rw [matPartialDeriv_apply, show (fun y ↦ P y 1 1) = _ from funext hP11]
    exact partialDeriv_coord_same 1 y₀ hs2_deriv
  have hd1_01 : matPartialDeriv P 1 y₀ 0 1 = 0 := by
    rw [matPartialDeriv_apply, show (fun y ↦ P y 0 1) = _ from funext hP01,
      partialDeriv_mul_coords_one y₀ (hasDerivAt_cexp_mul Complex.I (y₀ 0)) hcs_deriv, mul_zero]
  have hd1_10 : matPartialDeriv P 1 y₀ 1 0 = 0 := by
    rw [matPartialDeriv_apply, show (fun y ↦ P y 1 0) = _ from funext hP10,
      partialDeriv_mul_coords_one y₀ (hasDerivAt_cexp_mul (-Complex.I) (y₀ 0)) hcs_deriv, mul_zero]
  have hcos2 : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.cos_pi_div_four]; linarith
  have hsin2 : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four]; linarith
  have hy01 : y₀ 1 = Real.pi / 4 := rfl
  have hy00 : y₀ 0 = 0 := rfl
  have hPy0_00 : P y₀ 0 0 = 1 / 2 := by
    rw [hP00, hy01, ← Complex.ofReal_pow, hcos2]; norm_num
  have hPy0_01 : P y₀ 0 1 = 1 / 2 := by
    rw [hP01, hy00, hy01, hcs_val]; norm_num
  have hPy0_10 : P y₀ 1 0 = 1 / 2 := by
    rw [hP10, hy00, hy01, hcs_val]; norm_num
  have hPy0_11 : P y₀ 1 1 = 1 / 2 := by
    rw [hP11, hy01, ← Complex.ofReal_pow, hsin2]; norm_num
  change (P y₀ * (matPartialDeriv P 0 y₀ * matPartialDeriv P 1 y₀ -
    matPartialDeriv P 1 y₀ * matPartialDeriv P 0 y₀)) j k = Complex.I / 2
  simp only [Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_two]
  fin_cases j <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, hPy0_00, hPy0_01, hPy0_10, hPy0_11,
      hd0_00, hd0_01, hd0_10, hd0_11, hd1_00, hd1_01, hd1_10, hd1_11] <;> ring

/-- On `tiltedPhaseFrame` (`n = 1 < N = 2`) at `![0, π / 4]`, omitting the factor of `i` in the
projector-commutator curvature relation yields `-1 / 2` on the left-hand side versus `i / 2` on the
right-hand side. -/
theorem projector_commutator_tiltedPhaseFrame_ne :
    frameMatrix (tiltedPhaseFrame ![0, Real.pi / 4]) *
        ymFieldStrength (grassmannianConn tiltedPhaseFrame) 0 1 ![0, Real.pi / 4] *
        (frameMatrix (tiltedPhaseFrame ![0, Real.pi / 4]))ᴴ ≠
      frameProjectorMat (tiltedPhaseFrame ![0, Real.pi / 4]) *
        (matPartialDeriv (fun y ↦ frameProjectorMat (tiltedPhaseFrame y)) 0 ![0, Real.pi / 4] *
            matPartialDeriv (fun y ↦ frameProjectorMat (tiltedPhaseFrame y)) 1 ![0, Real.pi / 4] -
          matPartialDeriv (fun y ↦ frameProjectorMat (tiltedPhaseFrame y)) 1 ![0, Real.pi / 4] *
            matPartialDeriv (fun y ↦ frameProjectorMat (tiltedPhaseFrame y)) 0
              ![0, Real.pi / 4]) := by
  intro heq
  have h00 := congr_fun (congr_fun heq 0) 0
  rw [lhs_projector_commutator_tiltedPhaseFrame 0 0,
    rhs_projector_commutator_tiltedPhaseFrame 0 0] at h00
  have him := congr_arg Complex.im h00
  simp at him

/-- Restoring the factor of `i` on the right-hand side makes the projector-commutator curvature
identity hold on `tiltedPhaseFrame` at `![0, π / 4]`. -/
theorem projector_commutator_tiltedPhaseFrame_eq_I_smul :
    frameMatrix (tiltedPhaseFrame ![0, Real.pi / 4]) *
        ymFieldStrength (grassmannianConn tiltedPhaseFrame) 0 1 ![0, Real.pi / 4] *
        (frameMatrix (tiltedPhaseFrame ![0, Real.pi / 4]))ᴴ =
      Complex.I • (frameProjectorMat (tiltedPhaseFrame ![0, Real.pi / 4]) *
        (matPartialDeriv (fun y ↦ frameProjectorMat (tiltedPhaseFrame y)) 0 ![0, Real.pi / 4] *
            matPartialDeriv (fun y ↦ frameProjectorMat (tiltedPhaseFrame y)) 1 ![0, Real.pi / 4] -
          matPartialDeriv (fun y ↦ frameProjectorMat (tiltedPhaseFrame y)) 1 ![0, Real.pi / 4] *
            matPartialDeriv (fun y ↦ frameProjectorMat (tiltedPhaseFrame y)) 0
              ![0, Real.pi / 4])) := by
  ext j k
  rw [Matrix.smul_apply, smul_eq_mul, lhs_projector_commutator_tiltedPhaseFrame j k,
    rhs_projector_commutator_tiltedPhaseFrame j k]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination -hI2 / 2

/-- Smooth parameter-space path `λ(t) = (t, π / 4)` in `ℝ²` for adiabatic transport. -/
def adiabaticPhasePath (t : ℝ) : Fin 2 → ℝ :=
  ![t, Real.pi / 4]

/-- Definitional formula for `adiabaticPhasePath`. -/
theorem adiabaticPhasePath_def (t : ℝ) :
    adiabaticPhasePath t = ![t, Real.pi / 4] := by rfl

/-- Smooth non-vanishing fiber coefficient `c(t) = exp(i t / 2)` parallel-transported along
`adiabaticPhasePath` inside `tiltedPhaseFrame`. -/
def adiabaticPhaseCoeff (t : ℝ) : Fin 1 → ℂ :=
  fun _ ↦ Complex.exp ((Complex.I / 2) * (t : ℂ))

/-- Definitional formula for `adiabaticPhaseCoeff`. -/
theorem adiabaticPhaseCoeff_def (t : ℝ) :
    adiabaticPhaseCoeff t = fun _ ↦ Complex.exp ((Complex.I / 2) * (t : ℂ)) := by rfl

/-- Both `adiabaticPhasePath` and `adiabaticPhaseCoeff` are `C^∞` smooth, and `adiabaticPhaseCoeff`
is everywhere non-zero. -/
theorem contDiff_and_ne_zero_adiabaticPhase :
    ContDiff ℝ ∞ adiabaticPhasePath ∧
      ContDiff ℝ ∞ adiabaticPhaseCoeff ∧
      ∀ t : ℝ, adiabaticPhaseCoeff t ≠ 0 := by
  refine ⟨contDiff_pi.mpr fun μ ↦ ?_, contDiff_pi.mpr fun _ ↦ ?_, fun t h0 ↦ ?_⟩
  · fin_cases μ
    · exact contDiff_id
    · exact contDiff_const
  · exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  · exact Complex.exp_ne_zero _ (congr_fun h0 0)

/-- Along `adiabaticPhasePath`, the matter state `matterField (adiabaticPhaseCoeff t) ...` is
parallel-transported: its time derivative has zero tangential projection onto the Grassmannian
fiber for every `t`. -/
theorem inner_deriv_matterField_adiabaticPhase_eq_zero (t : ℝ) (b : Fin 1) :
    inner ℂ (frameVec (tiltedPhaseFrame (adiabaticPhasePath t)) b)
      (deriv (fun s ↦ matterField (adiabaticPhaseCoeff s)
        (tiltedPhaseFrame (adiabaticPhasePath s))) t) = 0 := by
  fin_cases b
  let b₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let b₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hpsi : (fun s : ℝ ↦ matterField (adiabaticPhaseCoeff s)
      (tiltedPhaseFrame (adiabaticPhasePath s))) =
      fun s : ℝ ↦ (Complex.exp ((Complex.I / 2) * (s : ℂ)) * (Real.cos (Real.pi / 4) : ℂ)) • b₀ +
        (Complex.exp ((-Complex.I / 2) * (s : ℂ)) * (Real.sin (Real.pi / 4) : ℂ)) • b₁ := by
    ext s k
    simp only [matterField_def, Fin.sum_univ_one, WithLp.ofLp_add, WithLp.ofLp_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, frameVec_apply, adiabaticPhaseCoeff_def,
      adiabaticPhasePath_def, b₀, b₁]
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, tiltedPhaseFrame_apply_zero, Matrix.cons_val_one,
        Matrix.cons_val_zero, mul_one, mul_zero, add_zero]
    · simp only [Fin.mk_one, Fin.isValue, tiltedPhaseFrame_apply_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, mul_one, zero_add, ← mul_assoc, ← Complex.exp_add]
      congr 2; ring
  have hd0 : HasDerivAt
      (fun s : ℝ ↦ (Complex.exp ((Complex.I / 2) * (s : ℂ)) * (Real.cos (Real.pi / 4) : ℂ)) • b₀)
      (((Complex.I / 2 * Complex.exp ((Complex.I / 2) * (t : ℂ))) *
        (Real.cos (Real.pi / 4) : ℂ)) • b₀) t :=
    ((hasDerivAt_cexp_mul (Complex.I / 2) t).mul_const
      (Real.cos (Real.pi / 4) : ℂ)).smul_const b₀
  have hd1 : HasDerivAt
      (fun s : ℝ ↦ (Complex.exp ((-Complex.I / 2) * (s : ℂ)) * (Real.sin (Real.pi / 4) : ℂ)) • b₁)
      (((-Complex.I / 2 * Complex.exp ((-Complex.I / 2) * (t : ℂ))) *
        (Real.sin (Real.pi / 4) : ℂ)) • b₁) t :=
    ((hasDerivAt_cexp_mul (-Complex.I / 2) t).mul_const
      (Real.sin (Real.pi / 4) : ℂ)).smul_const b₁
  rw [hpsi, (hd0.fun_add hd1).deriv, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    b₀, b₁, frameVec_apply, Pi.star_apply, adiabaticPhasePath_def,
    tiltedPhaseFrame_apply_zero, tiltedPhaseFrame_apply_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.cos_pi_div_four, Real.sin_pi_div_four, star_mul,
    star_complex_ofReal, star_cexp_neg_I, mul_one, mul_zero, add_zero, zero_add]
  have hexp : Complex.exp ((-Complex.I / 2) * (t : ℂ)) * Complex.exp (Complex.I * (t : ℂ)) =
      Complex.exp ((Complex.I / 2) * (t : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  linear_combination -(Complex.I / 2) * (((Real.sqrt 2 / 2 : ℝ) : ℂ) ^ 2) * hexp

/-- Under `grassmannianConn`, the parallel-transported state `adiabaticPhaseCoeff` along
`adiabaticPhasePath` refutes the `i`-omitted transport relation at `t = 0` (`i / 2 ≠ -1 / 2`) and
satisfies the `+i`-restored relation (`i / 2 = i / 2`). -/
theorem wilczekZee_adiabaticPhase_ne_without_I_and_eq_with_I :
    deriv (fun s ↦ adiabaticPhaseCoeff s 0) 0 ≠
        -∑ μ : Fin 2, ∑ a : Fin 1,
          grassmannianConn tiltedPhaseFrame μ (adiabaticPhasePath 0) 0 a *
            adiabaticPhaseCoeff 0 a * ((deriv (fun s ↦ adiabaticPhasePath s μ) 0 : ℝ) : ℂ) ∧
      deriv (fun s ↦ adiabaticPhaseCoeff s 0) 0 =
        Complex.I * ∑ μ : Fin 2, ∑ a : Fin 1,
          grassmannianConn tiltedPhaseFrame μ (adiabaticPhasePath 0) 0 a *
            adiabaticPhaseCoeff 0 a * ((deriv (fun s ↦ adiabaticPhasePath s μ) 0 : ℝ) : ℂ) := by
  have hdc : deriv (fun s ↦ adiabaticPhaseCoeff s 0) 0 = Complex.I / 2 := by
    rw [show (fun s ↦ adiabaticPhaseCoeff s 0) =
      fun s : ℝ ↦ Complex.exp ((Complex.I / 2) * (s : ℂ)) from rfl,
      (hasDerivAt_cexp_mul (Complex.I / 2) 0).deriv]
    simp
  have hd_path0 : deriv (fun s ↦ adiabaticPhasePath s 0) 0 = 1 := by
    simp [adiabaticPhasePath_def]
  have hd_path1 : deriv (fun s ↦ adiabaticPhasePath s 1) 0 = 0 := by
    simp [adiabaticPhasePath_def]
  have hsum : (∑ μ : Fin 2, ∑ a : Fin 1,
      grassmannianConn tiltedPhaseFrame μ (adiabaticPhasePath 0) 0 a *
        adiabaticPhaseCoeff 0 a * ((deriv (fun s ↦ adiabaticPhasePath s μ) 0 : ℝ) : ℂ)) =
      1 / 2 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one, hd_path0, hd_path1,
      grassmannianConn_tiltedPhaseFrame_zero, grassmannianConn_tiltedPhaseFrame_one]
    have hs2 : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
      rw [Real.sin_pi_div_four]
      linarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hsin2 : ((Real.sin (Real.pi / 4) : ℝ) : ℂ) ^ 2 = 1 / 2 := by
      rw [← Complex.ofReal_pow, hs2]; norm_num
    simp only [adiabaticPhasePath_def, adiabaticPhaseCoeff_def, Matrix.cons_val_one,
      Matrix.cons_val_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      add_zero, hsin2]
    norm_num
  rw [hdc, hsum]
  refine ⟨fun h ↦ ?_, by ring⟩
  have him := congr_arg Complex.im h
  simp at him

/-! ### 3. Sign of the `SO(2)` Hidden-Spatial-Geometry Potential Formula -/

/-- Literal `-1/2` formula for the `SO(2)` hidden-spatial-geometry gauge potential:
`A_j = -½ ∑_{a,c,k,l} ε_{ac} g^{kl} u^c_l (∂_j u^a_k - ∑_i Γ^i_{jk} u^a_i)`. -/
def printedHSGConnSO2 (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (u : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (j : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∑ a : Fin 2, ∑ c : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
    leviCivita2 a c * (g x)⁻¹ k l * u x c l *
      (partialDeriv (fun y ↦ u y a k) j x - ∑ i : Fin 2, christoffelSymbol g i j k x * u x a i)

/-- Definitional formula for `printedHSGConnSO2`. -/
theorem printedHSGConnSO2_def (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (u : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (j : Fin 2) (x : Fin 2 → ℝ) :
    printedHSGConnSO2 g u j x =
      -(1 / 2 : ℝ) * ∑ a : Fin 2, ∑ c : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
        leviCivita2 a c * (g x)⁻¹ k l * u x c l *
          (partialDeriv (fun y ↦ u y a k) j x -
            ∑ i : Fin 2, christoffelSymbol g i j k x * u x a i) := by rfl

/-- `printedHSGConnSO2` is the exact negation of `hsgConnSO2`. -/
@[simp]
theorem printedHSGConnSO2_eq_neg_hsgConnSO2 (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (u : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (j : Fin 2) (x : Fin 2 → ℝ) :
    printedHSGConnSO2 g u j x = -hsgConnSO2 g u j x := by
  rw [printedHSGConnSO2_def, hsgConnSO2_def]
  ring

/-- Both `sphereWaveImmersion` and every matrix entry of `sphereWaveTetrad` are globally `C^∞`
smooth on `ℝ²`. -/
theorem contDiff_sphereWaveImmersion_and_tetrad (ρ A₀ k x₀ : ℝ) :
    ContDiff ℝ ∞ (sphereWaveImmersion ρ A₀ k x₀) ∧
      ∀ a j : Fin 2, ContDiff ℝ ∞ (fun u ↦ sphereWaveTetrad ρ A₀ k x₀ u a j) :=
  ⟨contDiff_sphereWaveImmersion ρ A₀ k x₀, contDiff_sphereWaveTetrad ρ A₀ k x₀⟩

/-- General evaluation on the regular hemisphere locus of `sphereWaveImmersion`:
`hsgConnSO2` agrees with `pullbackPotential` (`+A₀ cos(k(x₀ - τ))`), whereas `printedHSGConnSO2`
yields `-A₀ cos(k(x₀ - τ))`. -/
theorem hsgConnSO2_and_printed_sphereWave (ρ A₀ k x₀ z₀ : ℝ) (u : Fin 2 → ℝ)
    (hρ : ρ ≠ 0) (hA₀ : A₀ ≠ 0) (hk : k ≠ 0) (hsin : Real.sin (k * (x₀ - u 1)) ≠ 0) :
    let g := fun y ↦ tangentMetric (coordTangents (sphereWaveImmersion ρ A₀ k x₀) y)
    let utet := sphereWaveTetrad ρ A₀ k x₀
    pullbackPotential (spacetimeYTSlice x₀ z₀) (linearlyPolarizedWavePotential A₀ k) 0 u =
        A₀ * Real.cos (k * (x₀ - u 1)) ∧
      hsgConnSO2 g utet 0 u = A₀ * Real.cos (k * (x₀ - u 1)) ∧
      printedHSGConnSO2 g utet 0 u = -(A₀ * Real.cos (k * (x₀ - u 1))) := by
  have hhsg := (hsgConnSO2_sphereWave_eq_pullback ρ A₀ k x₀ z₀ u hρ hA₀ hk hsin).1
  refine ⟨pullbackPotential_spacetimeYTSlice_zero A₀ k x₀ z₀ u, hhsg, ?_⟩
  rw [printedHSGConnSO2_eq_neg_hsgConnSO2, hhsg]

/-- Concrete positively oriented sphere-tetrad counterexample (`ρ = 1, A₀ = √2, k = 1, x₀ = π / 4`
at `![0, 0]`, where `0 < sin(π / 4)` and `det u = 1 > 0`): `printedHSGConnSO2` gives `-1`, refuting
equality with `pullbackPotential` (`+1`), whereas `hsgConnSO2` gives `+1`. -/
theorem printedHSGConnSO2_sphereWave_ne_pullback :
    let g := fun y ↦
      tangentMetric (coordTangents (sphereWaveImmersion 1 (Real.sqrt 2) 1 (Real.pi / 4)) y)
    let utet := sphereWaveTetrad 1 (Real.sqrt 2) 1 (Real.pi / 4)
    0 < Real.sin (1 * (Real.pi / 4 - 0)) ∧
      (utet ![0, 0]).det = 1 ∧
      pullbackPotential (spacetimeYTSlice (Real.pi / 4) 0)
          (linearlyPolarizedWavePotential (Real.sqrt 2) 1) 0 ![0, 0] = 1 ∧
      hsgConnSO2 g utet 0 ![0, 0] = 1 ∧
      printedHSGConnSO2 g utet 0 ![0, 0] = -1 ∧
      printedHSGConnSO2 g utet 0 ![0, 0] ≠
        pullbackPotential (spacetimeYTSlice (Real.pi / 4) 0)
          (linearlyPolarizedWavePotential (Real.sqrt 2) 1) 0 ![0, 0] := by
  dsimp only
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsin_pos : 0 < Real.sin (1 * (Real.pi / 4 - 0)) := by
    simp only [sub_zero, one_mul, Real.sin_pi_div_four]
    positivity
  have hcos_val : Real.sqrt 2 * Real.cos (1 * (Real.pi / 4 - (0 : ℝ))) = 1 := by
    simp only [sub_zero, one_mul, Real.cos_pi_div_four]
    linarith
  have hdet : (sphereWaveTetrad 1 (Real.sqrt 2) 1 (Real.pi / 4) ![0, 0]).det = 1 := by
    simp only [sphereWaveTetrad_def, Matrix.det_diagonal, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, one_mul, mul_one,
      Real.sin_pi_div_four]
    linarith
  have hgen := hsgConnSO2_and_printed_sphereWave 1 (Real.sqrt 2) 1 (Real.pi / 4) 0 ![0, 0]
    one_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) one_ne_zero hsin_pos.ne'
  dsimp only at hgen
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hcos_val] at hgen
  refine ⟨hsin_pos, hdet, hgen.1, hgen.2.1, hgen.2.2, ?_⟩
  rw [hgen.2.2, hgen.1]
  norm_num

/-! ### 4. Plane-Wave Sphere Metric Coefficients and `xy`-Slice Pullback Label -/

/-- On `sphereWaveImmersion` with `ρ = 1, A₀ = 2, k = 1, x₀ = π / 2` at `![0, 0]`
(`sin(k(x₀ - τ)) = 1 > 0`), `g_{σσ} = 4 ≠ 1 = k² ρ²` and `g_{ττ} = 1 ≠ 4 = A₀² ρ² sin²(k(x₀ - τ))`,
refuting the swapped `dσ²` and `dτ²` coefficients. -/
theorem tangentMetric_sphereWaveImmersion_swapped_ne :
    let g := tangentMetric (coordTangents (sphereWaveImmersion 1 2 1 (Real.pi / 2)) ![0, 0])
    Real.sin (1 * (Real.pi / 2 - 0)) = 1 ∧
      g 0 0 = 4 ∧
      g 0 0 ≠ (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 ∧
      g 1 1 = 1 ∧
      g 1 1 ≠ (2 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * Real.sin (1 * (Real.pi / 2 - 0)) ^ 2 := by
  dsimp only
  have hg := tangentMetric_sphereWaveImmersion 1 2 1 (Real.pi / 2) ![0, 0]
  have hsin : Real.sin (1 * (Real.pi / 2 - 0)) = 1 := by simp [Real.sin_pi_div_two]
  have hg00 : tangentMetric (coordTangents (sphereWaveImmersion 1 2 1 (Real.pi / 2)) ![0, 0])
      0 0 = 4 := by
    rw [hg]
    simp only [Fin.isValue, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_zero, one_mul, mul_one, Real.sin_pi_div_two]
    norm_num
  have hg11 : tangentMetric (coordTangents (sphereWaveImmersion 1 2 1 (Real.pi / 2)) ![0, 0])
      1 1 = 1 := by
    rw [hg]
    simp
  refine ⟨hsin, hg00, ?_, hg11, ?_⟩
  · rw [hg00]; norm_num
  · rw [hg11, hsin]; norm_num

/-- On the `xy` slice `(t, x, y, z) = (t₀, σ, τ, z₀)`, the pullback of
`linearlyPolarizedWavePotential (B₀ / k) k` has `A_σ = 0` and `A_τ = (B₀ / k) cos(k(σ - t₀))`;
at `B₀ = 1, k = 1, t₀ = 0, z₀ = 0, u = ![0, 0]`, `A_σ = 0 ≠ 1` while `A_τ = 1`. -/
theorem pullbackPotential_spacetimeXYSlice_sigma_ne_and_tau_eq :
    (∀ B₀ k t₀ z₀ : ℝ, k ≠ 0 → ∀ u : Fin 2 → ℝ,
      pullbackPotential (spacetimeXYSlice t₀ z₀)
          (linearlyPolarizedWavePotential (B₀ / k) k) 0 u = 0 ∧
        pullbackPotential (spacetimeXYSlice t₀ z₀)
          (linearlyPolarizedWavePotential (B₀ / k) k) 1 u =
          (B₀ / k) * Real.cos (k * (u 0 - t₀))) ∧
      pullbackPotential (spacetimeXYSlice 0 0)
          (linearlyPolarizedWavePotential (1 / 1) 1) 0 ![0, 0] ≠
        ((1 : ℝ) / 1) * Real.cos (1 * (0 - 0)) ∧
      pullbackPotential (spacetimeXYSlice 0 0)
          (linearlyPolarizedWavePotential (1 / 1) 1) 1 ![0, 0] = 1 := by
  have hgen : ∀ B₀ k t₀ z₀ : ℝ, k ≠ 0 → ∀ u : Fin 2 → ℝ,
      pullbackPotential (spacetimeXYSlice t₀ z₀)
          (linearlyPolarizedWavePotential (B₀ / k) k) 0 u = 0 ∧
        pullbackPotential (spacetimeXYSlice t₀ z₀)
          (linearlyPolarizedWavePotential (B₀ / k) k) 1 u =
          (B₀ / k) * Real.cos (k * (u 0 - t₀)) := fun B₀ k t₀ z₀ _ u ↦
    pullbackPotential_spacetimeXYSlice (B₀ / k) k t₀ z₀ u
  refine ⟨hgen, ?_, ?_⟩
  · rw [(hgen 1 1 0 0 one_ne_zero ![0, 0]).1]; norm_num
  · simpa using (hgen 1 1 0 0 one_ne_zero ![0, 0]).2

/-! ### 5. Charged-Sphere Slice Field-Strength Antisymmetry Sign -/

/-- For a spherical shell of charge `q = 4π > 0` with `ω = 1 > 0` at `σ = 2 > q / (4π ω) = 1`,
`τ = 0`, all domain bounds hold (`0 < A_τ ≤ ω`, `∂_x A_0 < 0`), `F_{tx} = 1 / 4`, and `A_τ = 1 / 2`,
while both `pullbackFieldStrength` and `abelianFieldStrength (pullbackPotential ...)` give
`F_{στ} = -1 / 4 ≠ q / (4π σ²)` (with `F_{τσ} = +1 / 4`). -/
theorem chargedSphere_fieldStrength_pullback_sign :
    let q : ℝ := 4 * Real.pi
    let w : ℝ := 1
    let A := coulombAxisPotential q
    let A_slice := pullbackPotential spacetimeXTSlice A
    0 < q ∧ 0 < w ∧ q / (4 * Real.pi * w) < 2 ∧
      0 < A_slice 1 ![2, 0] ∧ A_slice 1 ![2, 0] ≤ w ∧
      partialDeriv (A 0) 1 ![0, 2, 0, 0] < 0 ∧
      abelianFieldStrength A 0 1 ![0, 2, 0, 0] = 1 / 4 ∧
      A_slice 1 ![2, 0] = 1 / 2 ∧
      pullbackFieldStrength spacetimeXTSlice (abelianFieldStrength A) 0 1 ![2, 0] = -1 / 4 ∧
      pullbackFieldStrength spacetimeXTSlice (abelianFieldStrength A) 0 1 ![2, 0] ≠
        q / (4 * Real.pi * (2 : ℝ) ^ 2) ∧
      abelianFieldStrength A_slice 0 1 ![2, 0] = -1 / 4 ∧
      abelianFieldStrength A_slice 0 1 ![2, 0] ≠ q / (4 * Real.pi * (2 : ℝ) ^ 2) ∧
      pullbackFieldStrength spacetimeXTSlice (abelianFieldStrength A) 1 0 ![2, 0] = 1 / 4 ∧
      abelianFieldStrength A_slice 1 0 ![2, 0] = 1 / 4 := by
  let q : ℝ := 4 * Real.pi
  let w : ℝ := 1
  let A := coulombAxisPotential q
  let A_slice := pullbackPotential spacetimeXTSlice A
  dsimp only
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hbound : q / (4 * Real.pi * w) < 2 := by
    dsimp [q, w]; field_simp [hpi]; norm_num
  have hinv_4d : HasDerivAt (fun s : ℝ ↦ q / (4 * Real.pi * s)) (-1 / 4) 2 := by
    have hfun : (fun s : ℝ ↦ q / (4 * Real.pi * s)) = fun s ↦ s⁻¹ := by
      ext s; dsimp [q]; field_simp [hpi]
    rw [hfun]
    convert hasDerivAt_inv (by norm_num : (2 : ℝ) ≠ 0) using 1
    norm_num
  have hdA0_1 : partialDeriv (A 0) 1 ![0, 2, 0, 0] = -1 / 4 := by
    have hA0 : A 0 = fun x : Fin 4 → ℝ ↦ q / (4 * Real.pi * x 1) := by
      ext x
      simp [A, coulombAxisPotential_def]
    rw [hA0]
    exact partialDeriv_coord_same 1 (![0, 2, 0, 0]) hinv_4d
  have hF01 : abelianFieldStrength A 0 1 ![0, 2, 0, 0] = 1 / 4 := by
    rw [abelianFieldStrength_coulombAxisPotential q (by norm_num)]
    dsimp [q]; field_simp [hpi]; norm_num
  have hnhds : ∀ᶠ y : Fin 2 → ℝ in nhds (![2, 0] : Fin 2 → ℝ), y 0 ≠ 0 :=
    (isOpen_ne.preimage (continuous_apply 0)).mem_nhds (by norm_num)
  have hpb := pullbackPotential_spacetimeXTSlice_coulombAxisPotential q ![2, 0] (by norm_num)
  have hAτ_val : A_slice 1 ![2, 0] = 1 / 2 := by
    dsimp only [A_slice, A]
    rw [hpb.2]; dsimp [q]; field_simp [hpi]
  have h2d := pullbackFieldStrength_spacetimeXTSlice_coulombAxisPotential q (u := ![2, 0])
    (by norm_num)
  have haF01 : abelianFieldStrength A_slice 0 1 ![2, 0] = -1 / 4 := by
    rw [h2d.2.1]; dsimp [q]; field_simp [hpi]; norm_num
  have hpF01 : pullbackFieldStrength spacetimeXTSlice (abelianFieldStrength A) 0 1 ![2, 0] =
      -1 / 4 := by
    rw [h2d.1 0 1, haF01]
  have haF10 : abelianFieldStrength A_slice 1 0 ![2, 0] = 1 / 4 := by
    have hAslice0 : A_slice 0 =ᶠ[nhds ![2, 0]] fun _ ↦ 0 := hnhds.mono fun y hy ↦
      (pullbackPotential_spacetimeXTSlice_coulombAxisPotential q y hy).1
    have hAslice1 : A_slice 1 =ᶠ[nhds ![2, 0]] fun y ↦ q / (4 * Real.pi * y 0) := hnhds.mono
      fun y hy ↦ (pullbackPotential_spacetimeXTSlice_coulombAxisPotential q y hy).2
    have hdAslice1_0 : partialDeriv (A_slice 1) 0 ![2, 0] = -1 / 4 := by
      rw [partialDeriv_congr_nhds hAslice1 0]
      exact partialDeriv_coord_same 0 (![2, 0]) hinv_4d
    have hdAslice0_1 : partialDeriv (A_slice 0) 1 ![2, 0] = 0 := by
      rw [partialDeriv_congr_nhds hAslice0 1, partialDeriv_const]
    rw [abelianFieldStrength_def, hdAslice1_0, hdAslice0_1]; norm_num
  have hpF10 : pullbackFieldStrength spacetimeXTSlice (abelianFieldStrength A) 1 0 ![2, 0] =
      1 / 4 := by
    rw [h2d.1 1 0, haF10]
  have hprinted_val : q / (4 * Real.pi * (2 : ℝ) ^ 2) = 1 / 4 := by
    dsimp [q]; field_simp [hpi]; norm_num
  refine ⟨hq_pos, by norm_num, hbound, ?_, ?_, ?_, hF01, hAτ_val, hpF01, ?_, haF01, ?_,
    hpF10, haF10⟩
  · change 0 < A_slice 1 ![2, 0]; rw [hAτ_val]; norm_num
  · change A_slice 1 ![2, 0] ≤ w; rw [hAτ_val]; norm_num
  · rw [hdA0_1]; norm_num
  · rw [hpF01, hprinted_val]; norm_num
  · rw [haF01, hprinted_val]; norm_num

end

end Papers.arxiv_1308_1092
