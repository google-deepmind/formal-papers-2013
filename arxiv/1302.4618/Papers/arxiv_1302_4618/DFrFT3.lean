module

public import Papers.arxiv_1302_4618.RankNullity4M4

import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# 3x3 Discrete Fractional Fourier Transform and Four-Power Counterexample

Formalization of the `3 × 3` discrete fractional Fourier transform `F^α` (`dfrft3`), its
one-parameter unitary group properties, and the counterexample showing that `[I F^{1/2} F F^{3/2}]`
fails to yield injective intensity measurements (`arXiv:1302.4618`, §2.2, L802–845).

## Main declarations

* `Papers.«arxiv-1302.4618».dfrft3Proj0`,
  `Papers.«arxiv-1302.4618».dfrft3Proj2`,
  `Papers.«arxiv-1302.4618».dfrft3Proj1`.
* `Papers.«arxiv-1302.4618».dfrft3`,
  `Papers.«arxiv-1302.4618».dfrft3_def`,
  `Papers.«arxiv-1302.4618».dfrft3_apply`,
  `Papers.«arxiv-1302.4618».dfrft3_zero`,
  `Papers.«arxiv-1302.4618».dfrft3_add`,
  `Papers.«arxiv-1302.4618».dfrft3_mem_unitaryGroup`.
* `Papers.«arxiv-1302.4618».dfrft3Ensemble`,
  `Papers.«arxiv-1302.4618».dfrft3Ensemble_def`,
  `Papers.«arxiv-1302.4618».dfrft3Ensemble_apply`,
  `Papers.«arxiv-1302.4618».IsFourPowerInjective`,
  `Papers.«arxiv-1302.4618».isFourPowerInjective_def`.
* `Papers.«arxiv-1302.4618».dfrft3_intensity_eq`,
  `Papers.«arxiv-1302.4618».not_injective_intensityQuotientComplex_dfrft3_family`,
  `Papers.«arxiv-1302.4618».not_injective_intensityQuotientComplex_dfrft3Ensemble`,
  `Papers.«arxiv-1302.4618».not_passesHMWTest_dfrft3Ensemble`,
  `Papers.«arxiv-1302.4618».not_isFourPowerInjective_dfrft3`.

## Source correspondence

* `stability_acha_2013_10_11_mixon.tex` (§2.2, L802–845):
  - `3 × 3` DFrFT `F^α` via discrete Hermite–Gaussian eigenspace projections: `dfrft3`,
    `dfrft3_zero`, `dfrft3_add`, `dfrft3_mem_unitaryGroup`.
  - Four-power unitary ensemble `[I F^{1/2} F F^{3/2}]` and `\label{conjecture.new wrights}`:
    `dfrft3Ensemble`, `IsFourPowerInjective`, `not_isFourPowerInjective_dfrft3`.
-/

public section

noncomputable section

open scoped InnerProductSpace RealInnerProductSpace Matrix

namespace Papers.arxiv_1302_4618

/-! ### 3x3 Discrete Fractional Fourier Transform and Four-Power Counterexample -/

section DFrFT3

/-- Eigenspace projection `P₀ = (1/6) M₀` for eigenvalue `1` of the `3 × 3` DFrFT. -/
def dfrft3Proj0 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (3 + (Real.sqrt 3 : ℂ)) / 6
    | 0, _ => (Real.sqrt 3 : ℂ) / 6 | _, 0 => (Real.sqrt 3 : ℂ) / 6
    | _, _ => (3 - (Real.sqrt 3 : ℂ)) / 12

/-- Eigenspace projection `P₂ = (1/6) M₂` for eigenvalue `exp(α i π)` of the `3 × 3` DFrFT. -/
def dfrft3Proj2 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (3 - (Real.sqrt 3 : ℂ)) / 6
    | 0, _ => -(Real.sqrt 3 : ℂ) / 6 | _, 0 => -(Real.sqrt 3 : ℂ) / 6
    | _, _ => (3 + (Real.sqrt 3 : ℂ)) / 12

/-- Eigenspace projection `P₁ = (1/2) M₁` for eigenvalue `exp(α i π / 2)` of the `3 × 3` DFrFT. -/
def dfrft3Proj1 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 1, 1 => 1 / 2 | 1, 2 => -(1 / 2) | 2, 1 => -(1 / 2) | 2, 2 => 1 / 2 | _, _ => 0

private lemma sq_sqrt3_complex : ((Real.sqrt 3 : ℂ) ^ 2) = 3 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

private lemma dfrft3Proj_sum : dfrft3Proj0 + dfrft3Proj2 + dfrft3Proj1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dfrft3Proj0, dfrft3Proj2, dfrft3Proj1] <;> ring

private lemma dfrft3Proj_conj :
    dfrft3Proj0ᴴ = dfrft3Proj0 ∧ dfrft3Proj2ᴴ = dfrft3Proj2 ∧ dfrft3Proj1ᴴ = dfrft3Proj1 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [dfrft3Proj0, dfrft3Proj2, dfrft3Proj1, Matrix.conjTranspose_apply]

private lemma dfrft3Proj_mul_sqrt3 :
    dfrft3Proj0 * dfrft3Proj0 = dfrft3Proj0 ∧ dfrft3Proj2 * dfrft3Proj2 = dfrft3Proj2 ∧
      dfrft3Proj0 * dfrft3Proj2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_three, dfrft3Proj0, dfrft3Proj2, Matrix.of_apply]
     try simp only [Matrix.zero_apply]
     try simp only [Fin.zero_eta]
     ring_nf)
  all_goals (rw [sq_sqrt3_complex]; ring)

private lemma dfrft3Proj_mul_proj1 :
    dfrft3Proj1 * dfrft3Proj1 = dfrft3Proj1 ∧ dfrft3Proj0 * dfrft3Proj1 = 0 ∧
      dfrft3Proj2 * dfrft3Proj1 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_three, dfrft3Proj0, dfrft3Proj2, dfrft3Proj1,
      Matrix.of_apply]
     try simp only [Matrix.zero_apply]
     try simp only [Fin.zero_eta]
     try simp only [Fin.mk_one]
     try simp only [Fin.reduceFinMk]
     ring_nf)

private lemma dfrft3Proj_mul_rev :
    dfrft3Proj2 * dfrft3Proj0 = 0 ∧ dfrft3Proj1 * dfrft3Proj0 = 0 ∧
      dfrft3Proj1 * dfrft3Proj2 = 0 := by
  obtain ⟨_, _, h02⟩ := dfrft3Proj_mul_sqrt3; obtain ⟨_, h01, h21⟩ := dfrft3Proj_mul_proj1
  refine ⟨?_, ?_, ?_⟩
  · rw [← dfrft3Proj_conj.1, ← dfrft3Proj_conj.2.1, ← Matrix.conjTranspose_mul, h02,
      Matrix.conjTranspose_zero]
  · rw [← dfrft3Proj_conj.1, ← dfrft3Proj_conj.2.2, ← Matrix.conjTranspose_mul, h01,
      Matrix.conjTranspose_zero]
  · rw [← dfrft3Proj_conj.2.1, ← dfrft3Proj_conj.2.2, ← Matrix.conjTranspose_mul, h21,
      Matrix.conjTranspose_zero]

/-- The `3 × 3` discrete fractional Fourier transform `F^α`. -/
def dfrft3 (α : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  dfrft3Proj0 + Complex.exp (α * Real.pi * Complex.I) • dfrft3Proj2 +
    Complex.exp (α * Real.pi * Complex.I / 2) • dfrft3Proj1

/-- Definitional unfolding of `dfrft3`. -/
theorem dfrft3_def (α : ℝ) : dfrft3 α = dfrft3Proj0 +
    Complex.exp (α * Real.pi * Complex.I) • dfrft3Proj2 +
    Complex.exp (α * Real.pi * Complex.I / 2) • dfrft3Proj1 := by rfl

@[simp, grind =]
theorem dfrft3_apply (α : ℝ) (i j : Fin 3) : dfrft3 α i j = dfrft3Proj0 i j +
    Complex.exp (α * Real.pi * Complex.I) * dfrft3Proj2 i j +
    Complex.exp (α * Real.pi * Complex.I / 2) * dfrft3Proj1 i j := by rfl

/-- At `α = 0`, `dfrft3 0` equals the `3 × 3` identity matrix. -/
theorem dfrft3_zero : dfrft3 0 = 1 := by rw [dfrft3_def]; simp [dfrft3Proj_sum]

/-- The `3 × 3` DFrFT satisfies the one-parameter semigroup law `F^{α + β} = F^α F^β`. -/
theorem dfrft3_add (α β : ℝ) : dfrft3 (α + β) = dfrft3 α * dfrft3 β := by
  obtain ⟨h00, h22, h02⟩ := dfrft3Proj_mul_sqrt3
  obtain ⟨h11, h01, h21⟩ := dfrft3Proj_mul_proj1
  obtain ⟨h20, h10, h12⟩ := dfrft3Proj_mul_rev
  rw [dfrft3_def, dfrft3_def, dfrft3_def]
  simp only [Matrix.add_mul, Matrix.mul_add, smul_mul_assoc, mul_smul_comm, h00, h22, h11,
    h02, h20, h01, h10, h21, h12, smul_zero, add_zero, zero_add, smul_smul]
  have h1 : Complex.exp ((↑(α + β) : ℂ) * Real.pi * Complex.I) =
      Complex.exp ((α : ℂ) * Real.pi * Complex.I) *
        Complex.exp ((β : ℂ) * Real.pi * Complex.I) :=
    (by rw [← Complex.exp_add]; congr 1; push_cast; ring)
  have h2 : Complex.exp ((↑(α + β) : ℂ) * Real.pi * Complex.I / 2) =
      Complex.exp ((α : ℂ) * Real.pi * Complex.I / 2) *
        Complex.exp ((β : ℂ) * Real.pi * Complex.I / 2) :=
    (by rw [← Complex.exp_add]; congr 1; push_cast; ring)
  rw [h1, h2]; ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- For every `α : ℝ`, `dfrft3 α` is a `3 × 3` unitary matrix. -/
theorem dfrft3_mem_unitaryGroup (α : ℝ) : dfrft3 α ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  obtain ⟨h00, h22, h02⟩ := dfrft3Proj_mul_sqrt3
  obtain ⟨h11, h01, h21⟩ := dfrft3Proj_mul_proj1
  obtain ⟨h20, h10, h12⟩ := dfrft3Proj_mul_rev
  have hconj : (dfrft3 α)ᴴ = dfrft3Proj0 +
      star (Complex.exp (α * Real.pi * Complex.I)) • dfrft3Proj2 +
        star (Complex.exp (α * Real.pi * Complex.I / 2)) • dfrft3Proj1 := by
    rw [dfrft3_def]; simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      dfrft3Proj_conj.1, dfrft3Proj_conj.2.1, dfrft3Proj_conj.2.2]
  have hnorm : ∀ t : ℝ, star (Complex.exp ((t : ℂ) * Real.pi * Complex.I)) *
      Complex.exp ((t : ℂ) * Real.pi * Complex.I) = 1 := fun t ↦ by
    have hmul : Complex.exp ((t * Real.pi : ℝ) * Complex.I) *
        star (Complex.exp ((t * Real.pi : ℝ) * Complex.I)) = 1 :=
      (by rw [Complex.star_def, Complex.mul_conj', Complex.norm_exp_ofReal_mul_I]; simp)
    rw [mul_comm]; simpa [Complex.ofReal_mul] using hmul
  have hnorm1 := hnorm α
  have hnorm2 : star (Complex.exp ((α : ℂ) * Real.pi * Complex.I / 2)) *
      Complex.exp ((α : ℂ) * Real.pi * Complex.I / 2) = 1 := by
    have h := hnorm (α / 2)
    rwa [show ((α / 2 : ℝ) : ℂ) * Real.pi * Complex.I =
      (α : ℂ) * Real.pi * Complex.I / 2 by push_cast; ring] at h
  rw [hconj, dfrft3_def]
  simp only [Matrix.add_mul, Matrix.mul_add, smul_mul_assoc, mul_smul_comm, h00, h22, h11,
    h02, h20, h01, h10, h21, h12, smul_zero, add_zero, zero_add, smul_smul, hnorm1, hnorm2,
    one_smul]
  exact dfrft3Proj_sum

/-- The `3 × 12` ensemble `[I F^{1/2} F F^{3/2}]` built from powers of `dfrft3`. -/
def dfrft3Ensemble : Fin 12 → EuclideanSpace ℂ (Fin 3) :=
  concatMatrixCols ![1, dfrft3 (1 / 2), dfrft3 1, dfrft3 (3 / 2)]

/-- Definitional unfolding of `dfrft3Ensemble`. -/
theorem dfrft3Ensemble_def :
    dfrft3Ensemble = concatMatrixCols ![1, dfrft3 (1 / 2), dfrft3 1, dfrft3 (3 / 2)] := by rfl

@[simp, grind =]
theorem dfrft3Ensemble_apply (k : Fin 4) (j i : Fin 3) :
    dfrft3Ensemble (finProdFinEquiv (k, j)) i =
      (![(1 : Matrix (Fin 3) (Fin 3) ℂ), dfrft3 (1 / 2), dfrft3 1, dfrft3 (3 / 2)] k) i j := by
  rw [dfrft3Ensemble_def, concatMatrixCols_apply]

/-- Four-power unitary ensemble injectivity property. -/
def IsFourPowerInjective {M : ℕ} (F : ℝ → Matrix (Fin M) (Fin M) ℂ) : Prop :=
  Function.Injective (intensityQuotientComplex
    (concatMatrixCols ![(1 : Matrix (Fin M) (Fin M) ℂ), F (1 / 2), F 1, F (3 / 2)]))

/-- Definitional unfolding of `IsFourPowerInjective`. -/
theorem isFourPowerInjective_def {M : ℕ} (F : ℝ → Matrix (Fin M) (Fin M) ℂ) :
    IsFourPowerInjective F = Function.Injective (intensityQuotientComplex
      (concatMatrixCols ![(1 : Matrix (Fin M) (Fin M) ℂ), F (1 / 2), F 1, F (3 / 2)])) := by
  rfl

private def dfrft3PairX : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 ↦ if i = 2 then (-1 : ℂ) else 1

private def dfrft3PairY : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 ↦ if i = 1 then (-1 : ℂ) else 1

private lemma mkComplexPhase_dfrft3Pair_ne :
    mkComplexPhase dfrft3PairX ≠ mkComplexPhase dfrft3PairY := by
  intro heq; obtain ⟨c, -, h⟩ := mkComplexPhase_eq_iff.mp heq
  have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 1) h
  simp only [dfrft3PairX, dfrft3PairY, PiLp.smul_apply, smul_eq_mul] at h0 h1
  norm_num at h0 h1; rw [← h0] at h1; norm_num at h1

private lemma dfrft3_swap (α : ℝ) (i j : Fin 3) :
    dfrft3 α (Equiv.swap 1 2 i) (Equiv.swap 1 2 j) = dfrft3 α i j := by
  fin_cases i <;> fin_cases j <;>
    simp [dfrft3_apply, dfrft3Proj0, dfrft3Proj2, dfrft3Proj1,
      Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne]

private lemma norm_star_mul_imag_pm_one {ω : ℂ} (hω : ‖ω‖ = 1) (r : ℝ) :
    ‖star ω * ((ω - star ω) * (r : ℂ) + 1)‖ ^ 2 =
      ‖star ω * ((ω - star ω) * (r : ℂ) - 1)‖ ^ 2 := by
  rw [norm_mul, norm_mul, norm_star, hω, one_mul, one_mul, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.add_im,
    Complex.sub_im, Complex.mul_im, Complex.one_im]; ring

/-- For every angle `α ∈ ℝ` and column `j : Fin 3` of `dfrft3 α`, `(1, 1, -1)` and `(1, -1, 1)`
yield equal squared inner-product magnitudes. -/
theorem dfrft3_intensity_eq (α : ℝ) (j : Fin 3) :
    ‖⟪WithLp.toLp 2 fun i ↦ dfrft3 α i j,
        WithLp.toLp 2 fun i : Fin 3 ↦ if i = 2 then (-1 : ℂ) else 1⟫_ℂ‖ ^ 2 =
      ‖⟪WithLp.toLp 2 fun i ↦ dfrft3 α i j,
        WithLp.toLp 2 fun i : Fin 3 ↦ if i = 1 then (-1 : ℂ) else 1⟫_ℂ‖ ^ 2 := by
  let ω : ℂ := Complex.exp (α * Real.pi * Complex.I / 2)
  have hω_sq : ω ^ 2 = Complex.exp (α * Real.pi * Complex.I) :=
    (by dsimp [ω]; rw [sq, ← Complex.exp_add]; congr 1; ring)
  have hω_norm : ‖ω‖ = 1 := by
    have heq : ((α * Real.pi / 2 : ℝ) : ℂ) * Complex.I =
        (α : ℂ) * Real.pi * Complex.I / 2 := (by push_cast; ring)
    dsimp [ω]; rw [← heq]; exact Complex.norm_exp_ofReal_mul_I (α * Real.pi / 2)
  have hωmul : ω * starRingEnd ℂ ω = 1 := (by rw [Complex.mul_conj', hω_norm]; simp)
  have hinner : ∀ (k : Fin 3) (z : EuclideanSpace ℂ (Fin 3)),
      ⟪WithLp.toLp 2 fun i ↦ dfrft3 α i k, z⟫_ℂ = ∑ i : Fin 3, z i * star (dfrft3 α i k) :=
    fun _ _ ↦ by rw [EuclideanSpace.inner_eq_star_dotProduct]; rfl
  have h1 : ‖∑ i : Fin 3, (if i = 2 then (-1 : ℂ) else 1) * star (dfrft3 α i 1)‖ ^ 2 =
      ‖∑ i : Fin 3, (if i = 1 then (-1 : ℂ) else 1) * star (dfrft3 α i 1)‖ ^ 2 := by
    have hx : (∑ i : Fin 3, (if i = 2 then (-1 : ℂ) else 1) * star (dfrft3 α i 1)) =
        star ω * ((ω - star ω) * ((Real.sqrt 3 / 6 : ℝ) : ℂ) + 1) := by
      simp only [Fin.sum_univ_three, dfrft3_apply, dfrft3Proj0, dfrft3Proj2, dfrft3Proj1,
        Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, star_add, star_mul', ← hω_sq,
        star_pow, Complex.star_def, map_div₀, map_neg, map_zero, map_one, map_ofNat,
        Complex.conj_ofReal]
      push_cast; linear_combination ((Real.sqrt 3 : ℂ) / 6) * hωmul.symm
    have hy : (∑ i : Fin 3, (if i = 1 then (-1 : ℂ) else 1) * star (dfrft3 α i 1)) =
        star ω * ((ω - star ω) * ((Real.sqrt 3 / 6 : ℝ) : ℂ) - 1) := by
      simp only [Fin.sum_univ_three, dfrft3_apply, dfrft3Proj0, dfrft3Proj2, dfrft3Proj1,
        Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, star_add, star_mul', ← hω_sq,
        star_pow, Complex.star_def, map_div₀, map_neg, map_zero, map_one, map_ofNat,
        Complex.conj_ofReal]
      push_cast; linear_combination ((Real.sqrt 3 : ℂ) / 6) * hωmul.symm
    rw [hx, hy]; exact norm_star_mul_imag_pm_one hω_norm (Real.sqrt 3 / 6)
  fin_cases j <;> dsimp
  · rw [hinner 0, hinner 0]
    have heq : (∑ i : Fin 3, (if i = 2 then (-1 : ℂ) else 1) * star (dfrft3 α i 0)) =
        ∑ i : Fin 3, (if i = 1 then (-1 : ℂ) else 1) * star (dfrft3 α i 0) := by
      simp [Fin.sum_univ_three, dfrft3_apply, dfrft3Proj0, dfrft3Proj2, dfrft3Proj1]; ring
    rw [heq]
  · rw [hinner 1, hinner 1]; exact h1
  · rw [hinner 2, hinner 2]
    have hsw : ∀ a : Fin 3,
        (∑ i : Fin 3, (if i = a then (-1 : ℂ) else 1) * star (dfrft3 α i 2)) =
          ∑ i : Fin 3, (if i = Equiv.swap 1 2 a then (-1 : ℂ) else 1) *
            star (dfrft3 α i 1) := fun a ↦ by
      refine (Equiv.sum_comp (Equiv.swap 1 2) _).symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      have hd : dfrft3 α (Equiv.swap 1 2 i) 2 = dfrft3 α i 1 :=
        (by simpa [Equiv.swap_apply_right] using dfrft3_swap α i 1)
      rw [hd]; simp [Equiv.swap_apply_eq_iff]
    rw [hsw 2, hsw 1]; simp only [Equiv.swap_apply_right, Equiv.swap_apply_left]; exact h1.symm

/-- Any finite collection of `3 × 3` DFrFT matrices `{F^{α_k}}` fails to yield injective
intensity measurements. -/
theorem not_injective_intensityQuotientComplex_dfrft3_family {K : ℕ} (α : Fin K → ℝ) :
    ¬ Function.Injective (intensityQuotientComplex (concatMatrixCols fun k ↦ dfrft3 (α k))) := by
  intro hinj
  have hmap : intensityQuotientComplex (concatMatrixCols fun k ↦ dfrft3 (α k))
      (mkComplexPhase dfrft3PairX) =
      intensityQuotientComplex (concatMatrixCols fun k ↦ dfrft3 (α k))
        (mkComplexPhase dfrft3PairY) := by
    rw [intensityQuotientComplex_mk, intensityQuotientComplex_mk]; ext n
    rw [intensityMap_apply, intensityMap_apply]
    obtain ⟨⟨k, j⟩, hkj⟩ := finProdFinEquiv.surjective n; rw [← hkj]
    have hcol : concatMatrixCols (fun k ↦ dfrft3 (α k)) (finProdFinEquiv (k, j)) =
        WithLp.toLp 2 fun i ↦ dfrft3 (α k) i j := (by ext i; rw [concatMatrixCols_apply])
    rw [hcol]; exact dfrft3_intensity_eq (α k) j
  exact mkComplexPhase_dfrft3Pair_ne (hinj hmap)

/-- The four-power `3 × 3` DFrFT ensemble `dfrft3Ensemble` is not injective. -/
theorem not_injective_intensityQuotientComplex_dfrft3Ensemble :
    ¬ Function.Injective (intensityQuotientComplex dfrft3Ensemble) := by
  have hfam : dfrft3Ensemble =
      concatMatrixCols fun k : Fin 4 ↦ dfrft3 (![0, 1 / 2, 1, 3 / 2] k) := by
    rw [dfrft3Ensemble_def]; congr 1; ext k i j
    fin_cases k
    · dsimp; rw [dfrft3_zero]
    · rfl
    · rfl
    · rfl
  rw [hfam]; exact not_injective_intensityQuotientComplex_dfrft3_family ![0, 1 / 2, 1, 3 / 2]

/-- The four-power `3 × 3` DFrFT ensemble `dfrft3Ensemble` fails the HMW test. -/
theorem not_passesHMWTest_dfrft3Ensemble : ¬ PassesHMWTest dfrft3Ensemble := by
  rw [← injective_intensityQuotientComplex_iff_passesHMWTest]
  exact not_injective_intensityQuotientComplex_dfrft3Ensemble

/-- The `3 × 3` DFrFT does not satisfy four-power unitary ensemble injectivity. -/
theorem not_isFourPowerInjective_dfrft3 : ¬ IsFourPowerInjective dfrft3 := by
  rw [isFourPowerInjective_def]; exact not_injective_intensityQuotientComplex_dfrft3Ensemble

end DFrFT3

end Papers.arxiv_1302_4618

end
