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
public import Papers.arxiv_1308_1092.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Compactness.Compact

/-!
# Local Narasimhan–Ramanan Realization on Flat Spacetime

Constructs explicit `C¹` orthonormal-frame realizations of arbitrary `C¹` Hermitian `U(n)`,
abelian `U(1)` (`CP^{N-1}`), and real `SO(2)` gauge potentials on compact subsets of flat
spacetime `ℝ^d`, proving the local flat-space Narasimhan–Ramanan universality claims in Section 2.2
(lines 167–172) of Alsid and Serna (2015), *Unifying Geometrical Representations of Gauge Theory*
(`arXiv:1308.1092v3`), under standard Lean axioms.

## Main declarations

- `exists_narasimhan_ramanan_local_realization`: every `C¹` Hermitian matrix potential on `ℝ^d` is
  realized on any compact `K ⊆ ℝ^d` by a `C¹` frame `f : ℝ^d → finiteOrthonormalFrame ℂ n N`
  whenever `(d + 1) * (2 * d + 1) * n ^ 3 ≤ N`.
- `exists_abelian_cp_realization`: every `C¹` real `1`-form on `ℝ^d` is realized on any compact
  `K ⊆ ℝ^d` by a `C¹` `CP^{N-1}` unit-vector frame `f : ℝ^d → finiteOrthonormalFrame ℂ 1 N`
  whenever `2 * d + 1 ≤ N`.
- `exists_so2_real_realization`: every `C¹` real `1`-form on `ℝ^d` is realized on any compact
  `K ⊆ ℝ^d` by a `C¹` real `2`-frame `f : ℝ^d → finiteOrthonormalFrame ℝ 2 N` whenever
  `4 * d + 2 ≤ N`.

## Source correspondence

- `FOOP-ThreeSchools.tex` (`arXiv:1308.1092v3`), Section 2.2
  (lines 167–172).
-/

public section

open scoped Matrix ContDiff
open TauCeti

namespace Papers.arxiv_1308_1092

noncomputable section

/-! ### 1. Smooth Cutoff and Phase-Modulated Amplitude Pairs -/

private def cutoff1D (M t : ℝ) : ℝ :=
  t * Real.smoothTransition (2 - t ^ 2 / M ^ 2)

private theorem contDiff_cutoff1D (M : ℝ) : ContDiff ℝ 1 (cutoff1D M) := by
  have harg : ContDiff ℝ 1 (fun t : ℝ ↦ 2 - t ^ 2 / M ^ 2) :=
    contDiff_const.sub ((contDiff_id.pow 2).div_const (M ^ 2))
  have hsm : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff (n := 1)
  exact contDiff_id.mul (hsm.comp harg)

private theorem cutoff1D_eq_self {M t : ℝ} (hM : 0 < M) (ht : |t| ≤ M) :
    cutoff1D M t = t := by
  have hsq : t ^ 2 ≤ M ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
  have hdiv : t ^ 2 / M ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hM)).mpr hsq
  simp [cutoff1D, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - t ^ 2 / M ^ 2)]

private theorem abs_cutoff1D_le {M : ℝ} (hM : 0 < M) (t : ℝ) :
    |cutoff1D M t| ≤ 2 * M := by
  by_cases ht : |t| ≤ 2 * M
  · have h0 := Real.smoothTransition.nonneg (2 - t ^ 2 / M ^ 2)
    have h1 := Real.smoothTransition.le_one (2 - t ^ 2 / M ^ 2)
    rw [cutoff1D, abs_mul, abs_of_nonneg h0]
    nlinarith [abs_nonneg t]
  · push Not at ht
    have hdiv : 4 < t ^ 2 / M ^ 2 :=
      (lt_div_iff₀ (sq_pos_of_pos hM)).mpr (by nlinarith [sq_abs t])
    rw [cutoff1D, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, abs_zero]
    linarith

private theorem cutoff1D_amp_pos {w M : ℝ} (hw : 0 < w) (hM : 0 < M) (t : ℝ) :
    0 < 1 / (2 * w) + cutoff1D M t / (8 * w * M) ∧
      0 < 1 / (2 * w) - cutoff1D M t / (8 * w * M) := by
  have hbd := abs_le.mp (abs_cutoff1D_le hM t)
  have hden : 0 < 8 * w * M := by positivity
  have hlow : -(1 / (4 * w)) ≤ cutoff1D M t / (8 * w * M) := by
    rw [le_div_iff₀ hden]
    have hEq : -(1 / (4 * w)) * (8 * w * M) = -(2 * M) := by field_simp [hw.ne']; ring
    linarith [hbd.1]
  have hhigh : cutoff1D M t / (8 * w * M) ≤ 1 / (4 * w) := by
    rw [div_le_iff₀ hden]
    have hEq : 1 / (4 * w) * (8 * w * M) = 2 * M := by field_simp [hw.ne']; ring
    linarith [hbd.2]
  have hgap : 0 < 1 / (4 * w) := by positivity
  have hhalf : 1 / (2 * w) = 1 / (4 * w) + 1 / (4 * w) := by field_simp [hw.ne']; ring
  exact ⟨by linarith, by linarith⟩

private def ampPlus (w M t : ℝ) : ℝ :=
  Real.sqrt (1 / (2 * w) + cutoff1D M t / (8 * w * M))

private def ampMinus (w M t : ℝ) : ℝ :=
  Real.sqrt (1 / (2 * w) - cutoff1D M t / (8 * w * M))

private theorem contDiff_ampPlus {w M : ℝ} (hw : 0 < w) (hM : 0 < M) :
    ContDiff ℝ 1 (ampPlus w M) := by
  have harg : ContDiff ℝ 1 (fun t : ℝ ↦ 1 / (2 * w) + cutoff1D M t / (8 * w * M)) :=
    contDiff_const.add ((contDiff_cutoff1D M).div_const (8 * w * M))
  exact harg.sqrt fun t ↦ (cutoff1D_amp_pos hw hM t).1.ne'

private theorem contDiff_ampMinus {w M : ℝ} (hw : 0 < w) (hM : 0 < M) :
    ContDiff ℝ 1 (ampMinus w M) := by
  have harg : ContDiff ℝ 1 (fun t : ℝ ↦ 1 / (2 * w) - cutoff1D M t / (8 * w * M)) :=
    contDiff_const.sub ((contDiff_cutoff1D M).div_const (8 * w * M))
  exact harg.sqrt fun t ↦ (cutoff1D_amp_pos hw hM t).2.ne'

private theorem ampPlus_sq_add_ampMinus_sq {w M : ℝ} (hw : 0 < w) (hM : 0 < M) (t : ℝ) :
    ampPlus w M t ^ 2 + ampMinus w M t ^ 2 = 1 / w := by
  rw [ampPlus, ampMinus, Real.sq_sqrt (cutoff1D_amp_pos hw hM t).1.le,
    Real.sq_sqrt (cutoff1D_amp_pos hw hM t).2.le]
  field_simp [hw.ne']
  ring

private theorem ampPlus_sq_sub_ampMinus_sq {w M : ℝ} (hw : 0 < w) (hM : 0 < M) (t : ℝ) :
    ampPlus w M t ^ 2 - ampMinus w M t ^ 2 = cutoff1D M t / (4 * w * M) := by
  rw [ampPlus, ampMinus, Real.sq_sqrt (cutoff1D_amp_pos hw hM t).1.le,
    Real.sq_sqrt (cutoff1D_amp_pos hw hM t).2.le]
  field_simp [hw.ne', hM.ne']
  ring

private def phaseExp {d : ℕ} (μ : Fin d) (θ : ℝ) (y : Fin d → ℝ) : ℂ :=
  Complex.exp (Complex.I * ((θ * y μ : ℝ) : ℂ))

private theorem star_phaseExp_mul_self {d : ℕ} (μ : Fin d) (θ : ℝ) (y : Fin d → ℝ) :
    star (phaseExp μ θ y) * phaseExp μ θ y = 1 := by
  simp only [phaseExp, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal, ← Complex.exp_add]
  have h0 : -Complex.I * ((θ * y μ : ℝ) : ℂ) + Complex.I * ((θ * y μ : ℝ) : ℂ) = 0 := by ring
  rw [h0, Complex.exp_zero]

private theorem contDiff_phaseExp {d : ℕ} (μ : Fin d) (θ : ℝ) :
    ContDiff ℝ 1 (phaseExp μ θ) := by
  have hlin : ContDiff ℝ 1 (fun y : Fin d → ℝ ↦ Complex.I * ((θ * y μ : ℝ) : ℂ)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) μ).contDiff))
  exact Complex.contDiff_exp.comp hlin

private theorem partialDeriv_phaseExp {d : ℕ} (μ ν : Fin d) (θ : ℝ) (x : Fin d → ℝ) :
    partialDeriv (phaseExp μ θ) ν x =
      (if ν = μ then Complex.I * (θ : ℂ) else 0) * phaseExp μ θ x := by
  let L : (Fin d → ℝ) →L[ℝ] ℂ :=
    (Complex.I * (θ : ℂ)) •
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) μ))
  have hL : ∀ y : Fin d → ℝ, L y = Complex.I * ((θ * y μ : ℝ) : ℂ) := by
    intro y
    simp only [L, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_mul]
    ring
  have hderiv : HasFDerivAt (phaseExp μ θ) (Complex.exp (L x) • L) x := by
    have hfn : phaseExp μ θ = fun y ↦ Complex.exp (L y) := funext fun y ↦ by rw [phaseExp, hL]
    rw [hfn]
    exact (Complex.hasDerivAt_exp (L x)).comp_hasFDerivAt x L.hasFDerivAt
  rw [partialDeriv_eq_of_hasFDerivAt hderiv]
  simp only [smul_apply, smul_eq_mul, phaseExp, hL]
  by_cases hν : ν = μ
  · subst hν
    simp only [↓reduceIte, Pi.single_eq_same, Complex.ofReal_mul, mul_one]
    ring
  · have hne : μ ≠ ν := fun h ↦ hν h.symm
    simp only [hν, ↓reduceIte, Pi.single_eq_of_ne hne, mul_zero, Complex.ofReal_zero, zero_mul]

private theorem partialDeriv_ofReal_comp {d : ℕ} {a : (Fin d → ℝ) → ℝ} {ν : Fin d}
    {x : Fin d → ℝ} (ha : DifferentiableAt ℝ a x) :
    partialDeriv (fun y ↦ (a y : ℂ)) ν x = ((partialDeriv a ν x : ℝ) : ℂ) := by
  have hcomp : HasFDerivAt (fun y ↦ Complex.ofRealCLM (a y))
      (Complex.ofRealCLM.comp (fderiv ℝ a x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x ha.hasFDerivAt
  simpa [partialDeriv_def, Complex.ofRealCLM_apply] using
    DFunLike.congr_fun hcomp.fderiv (Pi.single ν 1)

private theorem star_mul_partialDeriv_amp_phase {d : ℕ} {a : (Fin d → ℝ) → ℝ} (μ ν : Fin d)
    (θ : ℝ) {x : Fin d → ℝ} (ha : DifferentiableAt ℝ a x) :
    star ((a x : ℂ) * phaseExp μ θ x) *
        partialDeriv (fun y ↦ (a y : ℂ) * phaseExp μ θ y) ν x =
      ((a x * partialDeriv a ν x : ℝ) : ℂ) +
        (if ν = μ then Complex.I * ((θ * a x ^ 2 : ℝ) : ℂ) else 0) := by
  have hac : DifferentiableAt ℝ (fun y ↦ (a y : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x ha
  have hph : DifferentiableAt ℝ (phaseExp μ θ) x :=
    ((contDiff_phaseExp μ θ).differentiable one_ne_zero).differentiableAt
  rw [partialDeriv_mul hac hph, partialDeriv_ofReal_comp ha, partialDeriv_phaseExp]
  have hstar : star ((a x : ℂ) * phaseExp μ θ x) = (a x : ℂ) * star (phaseExp μ θ x) := by
    rw [star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]
  rw [hstar]
  have hunit := star_phaseExp_mul_self μ θ x
  split_ifs with hν
  · calc
      (a x : ℂ) * star (phaseExp μ θ x) *
          (((partialDeriv a ν x : ℝ) : ℂ) * phaseExp μ θ x +
            (a x : ℂ) * (Complex.I * (θ : ℂ) * phaseExp μ θ x))
          = (a x : ℂ) * ((partialDeriv a ν x : ℝ) : ℂ) *
              (star (phaseExp μ θ x) * phaseExp μ θ x) +
              Complex.I * (θ : ℂ) * ((a x : ℂ) * (a x : ℂ)) *
                (star (phaseExp μ θ x) * phaseExp μ θ x) := by ring
      _ = ((a x * partialDeriv a ν x : ℝ) : ℂ) +
            Complex.I * ((θ * a x ^ 2 : ℝ) : ℂ) := by
            rw [hunit]
            push_cast
            ring
  · calc
      (a x : ℂ) * star (phaseExp μ θ x) *
          (((partialDeriv a ν x : ℝ) : ℂ) * phaseExp μ θ x + (a x : ℂ) * (0 * phaseExp μ θ x))
          = (a x : ℂ) * ((partialDeriv a ν x : ℝ) : ℂ) *
              (star (phaseExp μ θ x) * phaseExp μ θ x) := by ring
      _ = ((a x * partialDeriv a ν x : ℝ) : ℂ) + 0 := by
            rw [hunit]
            push_cast
            ring

private def pairScalar {d : ℕ} (w M : ℝ) (μ : Fin d) (s : (Fin d → ℝ) → ℝ) (b : Bool)
    (y : Fin d → ℝ) : ℂ :=
  if b then
    (ampPlus w M (s y) : ℂ) * phaseExp μ (-(4 * w * M)) y
  else
    (ampMinus w M (s y) : ℂ) * phaseExp μ (4 * w * M) y

private theorem contDiff_pairScalar {d : ℕ} {w M : ℝ} (hw : 0 < w) (hM : 0 < M)
    (μ : Fin d) {s : (Fin d → ℝ) → ℝ} (hs : ContDiff ℝ 1 s) (b : Bool) :
    ContDiff ℝ 1 (pairScalar w M μ s b) := by
  cases b
  · exact (Complex.ofRealCLM.contDiff.comp ((contDiff_ampMinus hw hM).comp hs)).mul
      (contDiff_phaseExp μ (4 * w * M))
  · exact (Complex.ofRealCLM.contDiff.comp ((contDiff_ampPlus hw hM).comp hs)).mul
      (contDiff_phaseExp μ (-(4 * w * M)))

private theorem pairScalar_normSq_sum {d : ℕ} {w M : ℝ} (hw : 0 < w) (hM : 0 < M)
    (μ : Fin d) (s : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) :
    ∑ b : Bool, star (pairScalar w M μ s b y) * pairScalar w M μ s b y = ((1 / w : ℝ) : ℂ) := by
  rw [Fintype.sum_bool]
  simp only [pairScalar, ↓reduceIte, Bool.false_eq_true]
  have h1 : ∀ (r : ℝ) (θ : ℝ),
      star ((r : ℂ) * phaseExp μ θ y) * ((r : ℂ) * phaseExp μ θ y) = ((r ^ 2 : ℝ) : ℂ) := by
    intro r θ
    have hstar : star ((r : ℂ) * phaseExp μ θ y) = (r : ℂ) * star (phaseExp μ θ y) := by
      rw [star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]
    rw [hstar]
    calc (r : ℂ) * star (phaseExp μ θ y) * ((r : ℂ) * phaseExp μ θ y)
        = (r : ℂ) * (r : ℂ) * (star (phaseExp μ θ y) * phaseExp μ θ y) := by ring
      _ = ((r ^ 2 : ℝ) : ℂ) := by rw [star_phaseExp_mul_self]; push_cast; ring
  rw [h1, h1, ← Complex.ofReal_add, ampPlus_sq_add_ampMinus_sq hw hM]

private theorem pairScalar_conn_sum {d : ℕ} {w M : ℝ} (hw : 0 < w) (hM : 0 < M)
    (μ ν : Fin d) {s : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} (hs : DifferentiableAt ℝ s x) :
    Complex.I * ∑ b : Bool,
        star (pairScalar w M μ s b x) * partialDeriv (pairScalar w M μ s b) ν x =
      if ν = μ then (cutoff1D M (s x) : ℂ) else 0 := by
  have hp : DifferentiableAt ℝ (fun y ↦ ampPlus w M (s y)) x :=
    (((contDiff_ampPlus hw hM).differentiable one_ne_zero).differentiableAt).comp x hs
  have hm : DifferentiableAt ℝ (fun y ↦ ampMinus w M (s y)) x :=
    (((contDiff_ampMinus hw hM).differentiable one_ne_zero).differentiableAt).comp x hs
  have hcancel : ampPlus w M (s x) * partialDeriv (fun y ↦ ampPlus w M (s y)) ν x +
      ampMinus w M (s x) * partialDeriv (fun y ↦ ampMinus w M (s y)) ν x = 0 := by
    have hsq : (fun y ↦ ampPlus w M (s y) * ampPlus w M (s y) +
        ampMinus w M (s y) * ampMinus w M (s y)) = fun _ ↦ 1 / w := by
      funext y
      have h := ampPlus_sq_add_ampMinus_sq hw hM (s y)
      linarith [sq (ampPlus w M (s y)), sq (ampMinus w M (s y))]
    have h0 : partialDeriv (fun y ↦ ampPlus w M (s y) * ampPlus w M (s y) +
        ampMinus w M (s y) * ampMinus w M (s y)) ν x = 0 := by
      rw [hsq, partialDeriv_const]
    rw [partialDeriv_add (hp.fun_mul hp) (hm.fun_mul hm), partialDeriv_mul hp hp,
      partialDeriv_mul hm hm] at h0
    linarith
  rw [Fintype.sum_bool]
  have hT : pairScalar w M μ s true =
      fun y ↦ (ampPlus w M (s y) : ℂ) * phaseExp μ (-(4 * w * M)) y := by
    funext y; simp [pairScalar]
  have hF : pairScalar w M μ s false =
      fun y ↦ (ampMinus w M (s y) : ℂ) * phaseExp μ (4 * w * M) y := by
    funext y; simp [pairScalar]
  rw [hT, hF, star_mul_partialDeriv_amp_phase μ ν (-(4 * w * M)) hp,
    star_mul_partialDeriv_amp_phase μ ν (4 * w * M) hm]
  have hcancelC : ((ampPlus w M (s x) * partialDeriv (fun y ↦ ampPlus w M (s y)) ν x : ℝ) : ℂ) +
      ((ampMinus w M (s x) * partialDeriv (fun y ↦ ampMinus w M (s y)) ν x : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofReal_add, hcancel, Complex.ofReal_zero]
  split_ifs with hν
  · have hdiff : (4 * w * M) * (ampPlus w M (s x) ^ 2 - ampMinus w M (s x) ^ 2) =
        cutoff1D M (s x) := by
      rw [ampPlus_sq_sub_ampMinus_sq hw hM]
      field_simp [hw.ne', hM.ne']
    calc Complex.I *
          ((((ampPlus w M (s x) * partialDeriv (fun y ↦ ampPlus w M (s y)) ν x : ℝ) : ℂ) +
            Complex.I * ((-(4 * w * M) * ampPlus w M (s x) ^ 2 : ℝ) : ℂ)) +
          (((ampMinus w M (s x) * partialDeriv (fun y ↦ ampMinus w M (s y)) ν x : ℝ) : ℂ) +
            Complex.I * ((4 * w * M * ampMinus w M (s x) ^ 2 : ℝ) : ℂ)))
        = Complex.I *
            ((((ampPlus w M (s x) * partialDeriv (fun y ↦ ampPlus w M (s y)) ν x : ℝ) : ℂ) +
              ((ampMinus w M (s x) * partialDeriv (fun y ↦ ampMinus w M (s y)) ν x : ℝ) : ℂ)) +
              Complex.I * (-(((4 * w * M) *
                (ampPlus w M (s x) ^ 2 - ampMinus w M (s x) ^ 2) : ℝ) : ℂ))) := by
            push_cast; ring
      _ = Complex.I * (0 + Complex.I * -(cutoff1D M (s x) : ℂ)) := by rw [hcancelC, hdiff]
      _ = (cutoff1D M (s x) : ℂ) := by
            have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
            calc Complex.I * (0 + Complex.I * -(cutoff1D M (s x) : ℂ))
                = -(Complex.I * Complex.I) * (cutoff1D M (s x) : ℂ) := by ring
              _ = (cutoff1D M (s x) : ℂ) := by rw [hI]; ring
  · calc Complex.I *
          ((((ampPlus w M (s x) * partialDeriv (fun y ↦ ampPlus w M (s y)) ν x : ℝ) : ℂ) + 0) +
          (((ampMinus w M (s x) * partialDeriv (fun y ↦ ampMinus w M (s y)) ν x : ℝ) : ℂ) + 0))
        = Complex.I *
            (((ampPlus w M (s x) * partialDeriv (fun y ↦ ampPlus w M (s y)) ν x : ℝ) : ℂ) +
              ((ampMinus w M (s x) * partialDeriv (fun y ↦ ampMinus w M (s y)) ν x : ℝ) : ℂ)) := by
            ring
      _ = 0 := by rw [hcancelC, mul_zero]

/-! ### 2. Rank-1 Hermitian Basis Blocks and Row Index Enumeration -/

private abbrev UpperPair (n : ℕ) := {pq : Fin n × Fin n // pq.1 < pq.2}

private theorem two_mul_card_upperPair (n : ℕ) :
    2 * Fintype.card (UpperPair n) + n = n * n := by
  have hpart : Fintype.card (Fin n × Fin n) =
      (Finset.univ.filter fun pq : Fin n × Fin n ↦ pq.1 < pq.2).card +
        (Finset.univ.filter fun pq : Fin n × Fin n ↦ pq.1 = pq.2).card +
        (Finset.univ.filter fun pq : Fin n × Fin n ↦ pq.2 < pq.1).card := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n × Fin n))) (p := fun pq ↦ pq.1 < pq.2)
    have h2 := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun pq : Fin n × Fin n ↦ ¬ pq.1 < pq.2)
      (p := fun pq ↦ pq.1 = pq.2)
    have hfilt1 : (Finset.univ.filter fun pq : Fin n × Fin n ↦ ¬ pq.1 < pq.2).filter
        (fun pq ↦ pq.1 = pq.2) = Finset.univ.filter fun pq : Fin n × Fin n ↦ pq.1 = pq.2 := by
      ext pq; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [h]; exact lt_irrefl _, h⟩⟩
    have hfilt2 : (Finset.univ.filter fun pq : Fin n × Fin n ↦ ¬ pq.1 < pq.2).filter
        (fun pq ↦ ¬ pq.1 = pq.2) = Finset.univ.filter fun pq : Fin n × Fin n ↦ pq.2 < pq.1 := by
      ext pq; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨h1, h2⟩; exact lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
      · intro h; exact ⟨not_lt.mpr h.le, ne_of_gt h⟩
    rw [hfilt1, hfilt2] at h2
    simp only [Finset.card_univ] at h1
    omega
  have hlt : Fintype.card (UpperPair n) =
      (Finset.univ.filter fun pq : Fin n × Fin n ↦ pq.1 < pq.2).card :=
    Fintype.card_subtype _
  have hgt : (Finset.univ.filter fun pq : Fin n × Fin n ↦ pq.2 < pq.1).card =
      (Finset.univ.filter fun pq : Fin n × Fin n ↦ pq.1 < pq.2).card := by
    refine Finset.card_bij (fun pq _ ↦ (pq.2, pq.1)) ?_ ?_ ?_
    · intro pq hpq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpq ⊢; exact hpq
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h)
    · intro pq hpq
      refine ⟨(pq.2, pq.1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpq ⊢; exact hpq
  have heq : (Finset.univ.filter fun pq : Fin n × Fin n ↦ pq.1 = pq.2).card = n := by
    have hbij : (Finset.univ.filter fun pq : Fin n × Fin n ↦ pq.1 = pq.2).card =
        (Finset.univ : Finset (Fin n)).card := by
      refine Finset.card_bij (fun pq _ ↦ pq.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext h (by rw [← hp₁, ← hp₂, h])
      · intro p _
        exact ⟨(p, p), by simp, rfl⟩
    simpa using hbij
  simp only [Fintype.card_prod, Fintype.card_fin] at hpart
  omega

private abbrev RowIdx (d n : ℕ) :=
  Fin n ⊕ (Fin d × Fin n × Bool) ⊕
    (Fin d × UpperPair n × Bool) ⊕ (Fin d × UpperPair n) ⊕
    (Fin d × UpperPair n × Bool) ⊕ (Fin d × UpperPair n)

private theorem card_rowIdx_le_nr {d n : ℕ} (hn : 0 < n) :
    Fintype.card (RowIdx d n) ≤ (d + 1) * (2 * d + 1) * n ^ 3 := by
  have hcard : Fintype.card (RowIdx d n) =
      n + 2 * d * n + 3 * d * (2 * Fintype.card (UpperPair n)) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring
  have hup := two_mul_card_upperPair n
  have htot : Fintype.card (RowIdx d n) + d * n = n + 3 * d * (n * n) := by
    nlinarith [hcard, hup]
  have hle : n + 3 * d * (n * n) ≤ (d + 1) * (2 * d + 1) * n ^ 3 := by
    have h1 : n ≤ n ^ 3 := Nat.le_self_pow (by decide) n
    have h2 : n * n ≤ n ^ 3 := by
      rw [← pow_two]
      exact Nat.pow_le_pow_right hn (by decide)
    have hdn : 3 * d * (n * n) ≤ 3 * d * n ^ 3 := Nat.mul_le_mul_left (3 * d) h2
    have hcoef : n ^ 3 + 3 * d * n ^ 3 ≤ (d + 1) * (2 * d + 1) * n ^ 3 := by
      calc n ^ 3 + 3 * d * n ^ 3 = (1 + 3 * d) * n ^ 3 := by ring
        _ ≤ (d + 1) * (2 * d + 1) * n ^ 3 := Nat.mul_le_mul_right (n ^ 3) (by nlinarith)
    exact le_trans (Nat.add_le_add h1 hdn) hcoef
  omega

private theorem card_rowIdx_one (d : ℕ) :
    Fintype.card (RowIdx d 1) = 2 * d + 1 := by
  have hup := two_mul_card_upperPair 1
  have hu0 : Fintype.card (UpperPair 1) = 0 := by omega
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hu0]
  ring

private def diagVec {n : ℕ} (p : Fin n) (a : Fin n) : ℂ :=
  if a = p then 1 else 0

private def realVec {n : ℕ} (p q : Fin n) (sg : ℝ) (a : Fin n) : ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((if a = p then 1 else 0) + (sg : ℂ) * (if a = q then 1 else 0))

private def imagVec {n : ℕ} (p q : Fin n) (sg : ℝ) (a : Fin n) : ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) *
    ((if a = p then 1 else 0) + (sg : ℂ) * Complex.I * (if a = q then 1 else 0))

private theorem inv_sqrt_two_sq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) =
    (1 / 2 : ℂ) := by
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hreal : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
    rw [one_div_mul_one_div, ← sq, h2]
  simpa [Complex.ofReal_div] using congr_arg Complex.ofReal hreal

private theorem star_diagVec_mul {n : ℕ} (p a b : Fin n) :
    star (diagVec p a) * diagVec p b = if a = p ∧ b = p then 1 else 0 := by
  simp only [diagVec]
  split_ifs <;> simp_all

private theorem pairCombo_mul {n : ℕ} {p q : Fin n} (hpq : p ≠ q)
    (u₁ u₂ v₁ v₂ : ℂ) (a b : Fin n) :
    (u₁ * (if a = p then 1 else 0) + u₂ * (if a = q then 1 else 0)) *
      (v₁ * (if b = p then 1 else 0) + v₂ * (if b = q then 1 else 0)) =
      if a = p ∧ b = p then u₁ * v₁
      else if a = q ∧ b = q then u₂ * v₂
      else if a = p ∧ b = q then u₁ * v₂
      else if a = q ∧ b = p then u₂ * v₁
      else 0 := by
  by_cases hap : a = p <;> by_cases haq : a = q <;> by_cases hbp : b = p <;> by_cases hbq : b = q
  all_goals try exact absurd (hap.symm.trans haq) hpq
  all_goals try exact absurd (hbp.symm.trans hbq) hpq
  all_goals simp [hap, haq, hbp, hbq, hpq, hpq.symm]

private theorem star_ite_one_zero {α : Type*} [DecidableEq α] (x y : α) :
    starRingEnd ℂ (if x = y then (1 : ℂ) else 0) = if x = y then 1 else 0 := by
  split_ifs <;> simp

private theorem realVec_outer_sum {n : ℕ} {p q : Fin n} (hpq : p ≠ q) (a b : Fin n) :
    star (realVec p q 1 a) * realVec p q 1 b + star (realVec p q (-1) a) * realVec p q (-1) b =
      (if a = p ∧ b = p then 1 else 0) + (if a = q ∧ b = q then 1 else 0) := by
  have hsq := inv_sqrt_two_sq
  have hterm : ∀ sg : ℝ,
      star (realVec p q sg a) * realVec p q sg b =
        (if a = p ∧ b = p then (1 / 2 : ℂ)
         else if a = q ∧ b = q then ((sg : ℂ) * (sg : ℂ) * (1 / 2 : ℂ))
         else if a = p ∧ b = q then ((sg : ℂ) * (1 / 2 : ℂ))
         else if a = q ∧ b = p then ((sg : ℂ) * (1 / 2 : ℂ))
         else 0) := fun sg ↦ by
    simp only [realVec, star_mul, Complex.star_def, Complex.conj_ofReal, map_add, map_mul,
      star_ite_one_zero]
    calc _ = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
        ((1 * (if a = p then 1 else 0) + (sg : ℂ) * (if a = q then 1 else 0)) *
         (1 * (if b = p then 1 else 0) + (sg : ℂ) * (if b = q then 1 else 0))) := by ring
      _ = _ := by rw [hsq, pairCombo_mul hpq]; split_ifs <;> ring
  rw [hterm 1, hterm (-1)]
  by_cases hap : a = p <;> by_cases haq : a = q <;> by_cases hbp : b = p <;> by_cases hbq : b = q
  all_goals try exact absurd (hap.symm.trans haq) hpq
  all_goals try exact absurd (hbp.symm.trans hbq) hpq
  all_goals simp [hap, haq, hbp, hbq, hpq, hpq.symm]
  all_goals ring

private theorem imagVec_outer_sum {n : ℕ} {p q : Fin n} (hpq : p ≠ q) (a b : Fin n) :
    star (imagVec p q 1 a) * imagVec p q 1 b + star (imagVec p q (-1) a) * imagVec p q (-1) b =
      (if a = p ∧ b = p then 1 else 0) + (if a = q ∧ b = q then 1 else 0) := by
  have hsq := inv_sqrt_two_sq
  have hterm : ∀ sg : ℝ,
      star (imagVec p q sg a) * imagVec p q sg b =
        if a = p ∧ b = p then (1 / 2 : ℂ)
        else if a = q ∧ b = q then ((sg : ℂ) * (sg : ℂ) * (1 / 2 : ℂ))
        else if a = p ∧ b = q then ((sg : ℂ) * Complex.I / 2)
        else if a = q ∧ b = p then (-(sg : ℂ) * Complex.I / 2)
        else 0 := fun sg ↦ by
    simp only [imagVec, star_mul, Complex.star_def, Complex.conj_ofReal, map_add, map_mul,
      Complex.conj_I, star_ite_one_zero]
    calc _ = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
        ((1 * (if a = p then 1 else 0) + ((sg : ℂ) * -Complex.I) * (if a = q then 1 else 0)) *
         (1 * (if b = p then 1 else 0) + ((sg : ℂ) * Complex.I) * (if b = q then 1 else 0))) := by
          ring
      _ = _ := by
        rw [hsq, pairCombo_mul hpq]
        split_ifs <;> (first | ring1 | (ring_nf; rw [Complex.I_sq]; ring1))
  rw [hterm 1, hterm (-1)]
  by_cases hap : a = p <;> by_cases haq : a = q <;> by_cases hbp : b = p <;> by_cases hbq : b = q
  all_goals try exact absurd (hap.symm.trans haq) hpq
  all_goals try exact absurd (hbp.symm.trans hbq) hpq
  all_goals simp [hap, haq, hbp, hbq, hpq, hpq.symm]
  all_goals ring

private theorem star_realVec_one_mul {n : ℕ} {p q : Fin n} (hpq : p ≠ q) (a b : Fin n) :
    star (realVec p q 1 a) * realVec p q 1 b =
      if (a = p ∨ a = q) ∧ (b = p ∨ b = q) then (1 / 2 : ℂ) else 0 := by
  have hsq := inv_sqrt_two_sq
  simp only [realVec, star_mul, Complex.star_def, Complex.conj_ofReal, map_add, map_mul,
    Complex.ofReal_one, map_one, star_ite_one_zero]
  calc _ = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
      ((1 * (if a = p then 1 else 0) + 1 * (if a = q then 1 else 0)) *
       (1 * (if b = p then 1 else 0) + 1 * (if b = q then 1 else 0))) := by ring
    _ = _ := by
      rw [hsq, pairCombo_mul hpq]
      by_cases hap : a = p <;> by_cases haq : a = q <;>
        by_cases hbp : b = p <;> by_cases hbq : b = q
      all_goals try exact absurd (hap.symm.trans haq) hpq
      all_goals try exact absurd (hbp.symm.trans hbq) hpq
      all_goals simp [hap, haq, hbp, hbq, hpq, hpq.symm]

private theorem star_imagVec_one_mul {n : ℕ} {p q : Fin n} (hpq : p ≠ q) (a b : Fin n) :
    star (imagVec p q 1 a) * imagVec p q 1 b =
      if a = p ∧ b = p then (1 / 2 : ℂ)
      else if a = q ∧ b = q then (1 / 2 : ℂ)
      else if a = p ∧ b = q then Complex.I / 2
      else if a = q ∧ b = p then -Complex.I / 2
      else 0 := by
  have hsq := inv_sqrt_two_sq
  simp only [imagVec, star_mul, Complex.star_def, Complex.conj_ofReal, map_add, map_mul,
    Complex.conj_I, Complex.ofReal_one, map_one, star_ite_one_zero]
  calc _ = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
      ((1 * (if a = p then 1 else 0) + (-Complex.I) * (if a = q then 1 else 0)) *
       (1 * (if b = p then 1 else 0) + Complex.I * (if b = q then 1 else 0))) := by ring
    _ = _ := by
      rw [hsq, pairCombo_mul hpq]
      split_ifs <;> (first | ring1 | (ring_nf; rw [Complex.I_sq]; ring1))

private theorem sum_upperPair_diag {n : ℕ} (a b : Fin n) :
    ∑ pq : UpperPair n,
        ((if a = pq.1.1 ∧ b = pq.1.1 then (1 : ℂ) else 0) +
          (if a = pq.1.2 ∧ b = pq.1.2 then (1 : ℂ) else 0)) =
      if a = b then ((n - 1 : ℕ) : ℂ) else 0 := by
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, and_self]
    have hsub : ∀ f : Fin n × Fin n → ℂ,
        ∑ pq : UpperPair n, f pq.1 =
          ∑ p : Fin n, ∑ q : Fin n, if p < q then f (p, q) else 0 := by
      intro f
      rw [← Fintype.sum_prod_type (f := fun pq : Fin n × Fin n ↦ if pq.1 < pq.2 then f pq else 0),
        ← Finset.sum_filter]
      refine Finset.sum_bij (fun pq _ ↦ pq.1) (fun pq _ ↦ by simp [pq.2])
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun pq h ↦ ⟨⟨pq, (Finset.mem_filter.mp h).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsub (fun pq ↦ (if a = pq.1 then (1 : ℂ) else 0) + (if a = pq.2 then 1 else 0))]
    have hsplit : (∑ p : Fin n, ∑ q : Fin n,
          if p < q then (if a = p then (1 : ℂ) else 0) + (if a = q then 1 else 0) else 0) =
        (∑ q : Fin n, if a < q then (1 : ℂ) else 0) +
          (∑ p : Fin n, if p < a then (1 : ℂ) else 0) := by
      have h1 : ∀ p q : Fin n,
          (if p < q then (if a = p then (1 : ℂ) else 0) + (if a = q then 1 else 0) else 0) =
          (if p = a ∧ p < q then (1 : ℂ) else 0) + (if q = a ∧ p < q then 1 else 0) := by
        intro p q; by_cases hlt : p < q <;> by_cases hp : a = p <;> by_cases hq : a = q
        all_goals simp_all [eq_comm]
      simp_rw [h1, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.sum_eq_single a]
        · simp
        · intro p _ hpa; simp [hpa]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_eq_single a]
        · simp
        · intro q _ hqa; simp [hqa]
        · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [hsplit, ← Finset.sum_add_distrib]
    have hne : ∀ q : Fin n,
        (if a < q then (1 : ℂ) else 0) + (if q < a then 1 else 0) = if q ≠ a then 1 else 0 := by
      intro q
      rcases lt_trichotomy q a with hlt | rfl | hgt
      · simp [hlt, not_lt.mpr hlt.le, ne_of_lt hlt]
      · simp
      · simp [hgt, not_lt.mpr hgt.le, ne_of_gt hgt]
    simp_rw [hne]
    rw [Finset.sum_boole, Finset.filter_ne']
    simp [Finset.card_erase_of_mem (Finset.mem_univ a)]
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun pq _ ↦ ?_
    have h1 : ¬ (a = pq.1.1 ∧ b = pq.1.1) := fun ⟨h1, h2⟩ ↦ hab (h1.trans h2.symm)
    have h2 : ¬ (a = pq.1.2 ∧ b = pq.1.2) := fun ⟨h1, h2⟩ ↦ hab (h1.trans h2.symm)
    simp [h1, h2]

/-! ### 3. General Rank-1 Realization and Narasimhan–Ramanan Theorem -/

private def diagScalar {d n : ℕ} (A : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (μ : Fin d) (p : Fin n) (y : Fin d → ℝ) : ℝ :=
  (A μ y p p).re -
    ∑ pq : UpperPair n,
      if pq.1.1 = p ∨ pq.1.2 = p then
        (A μ y pq.1.1 pq.1.2).re + (A μ y pq.1.1 pq.1.2).im
      else 0

private theorem contDiff_diagScalar {d n : ℕ}
    {A : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ μ a b, ContDiff ℝ 1 (fun y ↦ A μ y a b)) (μ : Fin d) (p : Fin n) :
    ContDiff ℝ 1 (diagScalar A μ p) := by
  refine (Complex.reCLM.contDiff.comp (hA μ p p)).sub (ContDiff.sum fun pq _ ↦ ?_)
  by_cases h : pq.1.1 = p ∨ pq.1.2 = p
  · simp only [h, ↓reduceIte]
    exact (Complex.reCLM.contDiff.comp (hA μ pq.1.1 pq.1.2)).add
      (Complex.imCLM.contDiff.comp (hA μ pq.1.1 pq.1.2))
  · simp only [h, ↓reduceIte]
    exact contDiff_const

private def rowEntry {d n : ℕ} (w M : ℝ)
    (A : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (y : Fin d → ℝ) (a : Fin n) : RowIdx d n → ℂ
  | Sum.inl p =>
      ((Real.sqrt (1 - (d * (2 * n - 1) : ℝ) / w) : ℝ) : ℂ) * diagVec p a
  | Sum.inr (Sum.inl (μ, p, b)) =>
      pairScalar w M μ (diagScalar A μ p) b y * diagVec p a
  | Sum.inr (Sum.inr (Sum.inl (μ, pq, b))) =>
      pairScalar w M μ (fun z ↦ 2 * (A μ z pq.1.1 pq.1.2).re) b y * realVec pq.1.1 pq.1.2 1 a
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (_, pq)))) =>
      ((Real.sqrt (1 / w) : ℝ) : ℂ) * realVec pq.1.1 pq.1.2 (-1) a
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (μ, pq, b))))) =>
      pairScalar w M μ (fun z ↦ 2 * (A μ z pq.1.1 pq.1.2).im) b y * imagVec pq.1.1 pq.1.2 1 a
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (_, pq))))) =>
      ((Real.sqrt (1 / w) : ℝ) : ℂ) * imagVec pq.1.1 pq.1.2 (-1) a

private theorem contDiff_rowEntry {d n : ℕ} {w M : ℝ} (hw : 0 < w) (hM : 0 < M)
    {A : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ μ a b, ContDiff ℝ 1 (fun y ↦ A μ y a b)) (a : Fin n) (r : RowIdx d n) :
    ContDiff ℝ 1 (fun y ↦ rowEntry w M A y a r) := by
  rcases r with p | ⟨μ, p, b⟩ | ⟨μ, pq, b⟩ | ⟨μ, pq⟩ | ⟨μ, pq, b⟩ | ⟨μ, pq⟩
  · exact contDiff_const
  · exact (contDiff_pairScalar hw hM μ (contDiff_diagScalar hA μ p) b).mul contDiff_const
  · exact (contDiff_pairScalar hw hM μ
      (contDiff_const.mul (Complex.reCLM.contDiff.comp (hA μ pq.1.1 pq.1.2))) b).mul
      contDiff_const
  · exact contDiff_const
  · exact (contDiff_pairScalar hw hM μ
      (contDiff_const.mul (Complex.imCLM.contDiff.comp (hA μ pq.1.1 pq.1.2))) b).mul
      contDiff_const
  · exact contDiff_const

private theorem rowEntry_orthonormal_sum {d n : ℕ} (hn : 0 < n) {w M : ℝ}
    (hw : (d * (2 * n - 1) : ℝ) < w) (hM : 0 < M)
    (A : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ) (y : Fin d → ℝ) (a b : Fin n) :
    ∑ r : RowIdx d n, star (rowEntry w M A y a r) * rowEntry w M A y b r =
      if a = b then 1 else 0 := by
  have hw0 : 0 < w := by
    have hnn : (0 : ℝ) ≤ (d * (2 * n - 1) : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
    linarith
  have hrem_nn : 0 ≤ 1 - (d * (2 * n - 1) : ℝ) / w := by
    have hlt : (d * (2 * n - 1) : ℝ) / w < 1 := (div_lt_one hw0).mpr hw
    linarith
  have hconst_sq : ∀ (c : ℝ), 0 ≤ c → ∀ u v : ℂ,
      star (((Real.sqrt c : ℝ) : ℂ) * u) * (((Real.sqrt c : ℝ) : ℂ) * v) =
        (c : ℂ) * (star u * v) := by
    intro c hc u v
    have hsq : ((Real.sqrt c : ℝ) : ℂ) * ((Real.sqrt c : ℝ) : ℂ) = (c : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hc
    rw [star_mul, Complex.star_def, Complex.conj_ofReal]
    calc star u * (Real.sqrt c : ℂ) * ((Real.sqrt c : ℂ) * v)
        = ((Real.sqrt c : ℂ) * (Real.sqrt c : ℂ)) * (star u * v) := by ring
      _ = (c : ℂ) * (star u * v) := by rw [hsq]
  have hpair_prod : ∀ (μ : Fin d) (s : (Fin d → ℝ) → ℝ) (u v : ℂ),
      ∑ sg : Bool, star (pairScalar w M μ s sg y * u) * (pairScalar w M μ s sg y * v) =
        ((1 / w : ℝ) : ℂ) * (star u * v) := by
    intro μ s u v
    have hfact : ∀ sg : Bool,
        star (pairScalar w M μ s sg y * u) * (pairScalar w M μ s sg y * v) =
          (star (pairScalar w M μ s sg y) * pairScalar w M μ s sg y) * (star u * v) := by
      intro sg; rw [star_mul]; ring
    simp_rw [hfact, ← Finset.sum_mul, pairScalar_normSq_sum hw0 hM]
  simp only [Fintype.sum_sum_type, rowEntry]
  -- 1. Remainder sum
  have hS_rem : (∑ p : Fin n,
      star (((Real.sqrt (1 - (d * (2 * n - 1) : ℝ) / w) : ℝ) : ℂ) * diagVec p a) *
        (((Real.sqrt (1 - (d * (2 * n - 1) : ℝ) / w) : ℝ) : ℂ) * diagVec p b)) =
      if a = b then ((1 - (d * (2 * n - 1) : ℝ) / w : ℝ) : ℂ) else 0 := by
    simp_rw [hconst_sq _ hrem_nn, star_diagVec_mul]
    by_cases hab : a = b
    · subst hab
      rw [Finset.sum_eq_single a]
      · simp
      · intro p _ hpa; simp [Ne.symm hpa]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · simp only [hab, ↓reduceIte]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have h : ¬ (a = p ∧ b = p) := fun ⟨h1, h2⟩ ↦ hab (h1.trans h2.symm)
      simp [h]
  -- 2. Diagonal pair sum
  have hS_diag : (∑ x : Fin d × Fin n × Bool,
      star (pairScalar w M x.1 (diagScalar A x.1 x.2.1) x.2.2 y * diagVec x.2.1 a) *
        (pairScalar w M x.1 (diagScalar A x.1 x.2.1) x.2.2 y * diagVec x.2.1 b)) =
      if a = b then (((d : ℝ) / w : ℝ) : ℂ) else 0 := by
    simp only [Fintype.sum_prod_type]
    simp_rw [hpair_prod, star_diagVec_mul]
    by_cases hab : a = b
    · subst hab
      have hinner :
          ∑ p : Fin n, ((1 / w : ℝ) : ℂ) * (if a = p ∧ a = p then (1 : ℂ) else 0) =
            ((1 / w : ℝ) : ℂ) := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro p _ hpa; simp [Ne.symm hpa]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      simp_rw [hinner]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ↓reduceIte]
      push_cast; ring
    · simp only [hab, ↓reduceIte]
      refine Finset.sum_eq_zero fun μ _ ↦ Finset.sum_eq_zero fun p _ ↦ ?_
      have h : ¬ (a = p ∧ b = p) := fun ⟨h1, h2⟩ ↦ hab (h1.trans h2.symm)
      simp [h]
  -- 3. Real off-diagonal (pair + complement)
  have hS_real :
      (∑ x : Fin d × UpperPair n × Bool,
        star (pairScalar w M x.1 (fun z ↦ 2 * (A x.1 z x.2.1.1.1 x.2.1.1.2).re) x.2.2 y *
          realVec x.2.1.1.1 x.2.1.1.2 1 a) *
        (pairScalar w M x.1 (fun z ↦ 2 * (A x.1 z x.2.1.1.1 x.2.1.1.2).re) x.2.2 y *
          realVec x.2.1.1.1 x.2.1.1.2 1 b)) +
      (∑ x : Fin d × UpperPair n,
        star (((Real.sqrt (1 / w) : ℝ) : ℂ) * realVec x.2.1.1 x.2.1.2 (-1) a) *
        (((Real.sqrt (1 / w) : ℝ) : ℂ) * realVec x.2.1.1 x.2.1.2 (-1) b)) =
      if a = b then (((d : ℝ) * ((n - 1 : ℕ) : ℝ) / w : ℝ) : ℂ) else 0 := by
    simp only [Fintype.sum_prod_type]
    simp_rw [hpair_prod, hconst_sq (1 / w) (by positivity)]
    rw [← Finset.sum_add_distrib]
    have hinner :
        (∑ pq : UpperPair n, ((1 / w : ℝ) : ℂ) *
            (star (realVec pq.1.1 pq.1.2 1 a) * realVec pq.1.1 pq.1.2 1 b)) +
        (∑ pq : UpperPair n, ((1 / w : ℝ) : ℂ) *
            (star (realVec pq.1.1 pq.1.2 (-1) a) * realVec pq.1.1 pq.1.2 (-1) b)) =
          if a = b then ((1 / w : ℝ) : ℂ) * ((n - 1 : ℕ) : ℂ) else 0 := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ pq : UpperPair n,
          ((1 / w : ℝ) : ℂ) * (star (realVec pq.1.1 pq.1.2 1 a) * realVec pq.1.1 pq.1.2 1 b) +
          ((1 / w : ℝ) : ℂ) * (star (realVec pq.1.1 pq.1.2 (-1) a) * realVec pq.1.1 pq.1.2 (-1) b) =
            ((1 / w : ℝ) : ℂ) *
              ((if a = pq.1.1 ∧ b = pq.1.1 then (1 : ℂ) else 0) +
                (if a = pq.1.2 ∧ b = pq.1.2 then 1 else 0)) := fun pq ↦ by
        rw [← mul_add, realVec_outer_sum (ne_of_lt pq.2)]
      simp_rw [hterm, ← Finset.mul_sum, sum_upperPair_diag]
      split_ifs <;> simp
    simp_rw [hinner]
    split_ifs with hab
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    · simp
  -- 4. Imaginary off-diagonal (pair + complement)
  have hS_imag :
      (∑ x : Fin d × UpperPair n × Bool,
        star (pairScalar w M x.1 (fun z ↦ 2 * (A x.1 z x.2.1.1.1 x.2.1.1.2).im) x.2.2 y *
          imagVec x.2.1.1.1 x.2.1.1.2 1 a) *
        (pairScalar w M x.1 (fun z ↦ 2 * (A x.1 z x.2.1.1.1 x.2.1.1.2).im) x.2.2 y *
          imagVec x.2.1.1.1 x.2.1.1.2 1 b)) +
      (∑ x : Fin d × UpperPair n,
        star (((Real.sqrt (1 / w) : ℝ) : ℂ) * imagVec x.2.1.1 x.2.1.2 (-1) a) *
        (((Real.sqrt (1 / w) : ℝ) : ℂ) * imagVec x.2.1.1 x.2.1.2 (-1) b)) =
      if a = b then (((d : ℝ) * ((n - 1 : ℕ) : ℝ) / w : ℝ) : ℂ) else 0 := by
    simp only [Fintype.sum_prod_type]
    simp_rw [hpair_prod, hconst_sq (1 / w) (by positivity)]
    rw [← Finset.sum_add_distrib]
    have hinner :
        (∑ pq : UpperPair n, ((1 / w : ℝ) : ℂ) *
            (star (imagVec pq.1.1 pq.1.2 1 a) * imagVec pq.1.1 pq.1.2 1 b)) +
        (∑ pq : UpperPair n, ((1 / w : ℝ) : ℂ) *
            (star (imagVec pq.1.1 pq.1.2 (-1) a) * imagVec pq.1.1 pq.1.2 (-1) b)) =
          if a = b then ((1 / w : ℝ) : ℂ) * ((n - 1 : ℕ) : ℂ) else 0 := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ pq : UpperPair n,
          ((1 / w : ℝ) : ℂ) * (star (imagVec pq.1.1 pq.1.2 1 a) * imagVec pq.1.1 pq.1.2 1 b) +
          ((1 / w : ℝ) : ℂ) * (star (imagVec pq.1.1 pq.1.2 (-1) a) * imagVec pq.1.1 pq.1.2 (-1) b) =
            ((1 / w : ℝ) : ℂ) *
              ((if a = pq.1.1 ∧ b = pq.1.1 then (1 : ℂ) else 0) +
                (if a = pq.1.2 ∧ b = pq.1.2 then 1 else 0)) := fun pq ↦ by
        rw [← mul_add, imagVec_outer_sum (ne_of_lt pq.2)]
      simp_rw [hterm, ← Finset.mul_sum, sum_upperPair_diag]
      split_ifs <;> simp
    simp_rw [hinner]
    split_ifs with hab
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    · simp
  -- Combine all 4 pieces
  rw [hS_rem, hS_diag]
  have hgroup : ∀ x₁ x₂ x₃ x₄ x₅ x₆ : ℂ,
      x₁ + (x₂ + (x₃ + (x₄ + (x₅ + x₆)))) = x₁ + x₂ + (x₃ + x₄) + (x₅ + x₆) := fun _ _ _ _ _ _ ↦ by
    ring
  rw [hgroup, hS_real, hS_imag]
  split_ifs with hab
  · have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hn
    rw [hn1]; push_cast; field_simp [hw0.ne']; ring
  · ring

private theorem rowEntry_conn_sum {d n : ℕ} {w M : ℝ} (hw : 0 < w) (hM : 0 < M)
    {A : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ μ a b, ContDiff ℝ 1 (fun y ↦ A μ y a b))
    (hAherm : ∀ μ x, (A μ x)ᴴ = A μ x) (ν : Fin d) {x : Fin d → ℝ}
    (hbd_diag : ∀ p : Fin n, |diagScalar A ν p x| ≤ M)
    (hbd_re : ∀ pq : UpperPair n, |2 * (A ν x pq.1.1 pq.1.2).re| ≤ M)
    (hbd_im : ∀ pq : UpperPair n, |2 * (A ν x pq.1.1 pq.1.2).im| ≤ M)
    (a b : Fin n) :
    Complex.I * ∑ r : RowIdx d n,
        star (rowEntry w M A x a r) * partialDeriv (fun y ↦ rowEntry w M A y b r) ν x =
      A ν x a b := by
  have hpair_conn : ∀ (μ : Fin d) (s : (Fin d → ℝ) → ℝ), DifferentiableAt ℝ s x →
      ∀ u v : ℂ,
      Complex.I * ∑ sg : Bool,
          star (pairScalar w M μ s sg x * u) *
            partialDeriv (fun y ↦ pairScalar w M μ s sg y * v) ν x =
        (if ν = μ then (cutoff1D M (s x) : ℂ) else 0) * (star u * v) := by
    intro μ s hs u v
    have hterm : ∀ sg : Bool,
        star (pairScalar w M μ s sg x * u) *
          partialDeriv (fun y ↦ pairScalar w M μ s sg y * v) ν x =
        (star (pairScalar w M μ s sg x) * partialDeriv (pairScalar w M μ s sg) ν x) *
          (star u * v) := by
      intro sg
      have hpdiff : DifferentiableAt ℝ (pairScalar w M μ s sg) x := by
        cases sg
        · have h1 : DifferentiableAt ℝ (fun y ↦ ampMinus w M (s y)) x :=
            (((contDiff_ampMinus hw hM).differentiable one_ne_zero).differentiableAt).comp x hs
          exact (Complex.ofRealCLM.differentiableAt.comp x h1).mul
            (((contDiff_phaseExp μ (4 * w * M)).differentiable one_ne_zero).differentiableAt)
        · have h1 : DifferentiableAt ℝ (fun y ↦ ampPlus w M (s y)) x :=
            (((contDiff_ampPlus hw hM).differentiable one_ne_zero).differentiableAt).comp x hs
          exact (Complex.ofRealCLM.differentiableAt.comp x h1).mul
            (((contDiff_phaseExp μ (-(4 * w * M))).differentiable one_ne_zero).differentiableAt)
      rw [partialDeriv_mul hpdiff (differentiableAt_const v), partialDeriv_const, mul_zero,
        add_zero, star_mul]
      ring
    simp_rw [hterm, ← Finset.sum_mul, ← mul_assoc, pairScalar_conn_sum hw hM μ ν hs]
  simp only [Fintype.sum_sum_type, rowEntry, partialDeriv_const, mul_zero, Finset.sum_const_zero,
    add_zero, zero_add, mul_add]
  -- 1. Diagonal contribution
  have hD : Complex.I * ∑ x_1 : Fin d × Fin n × Bool,
      star (pairScalar w M x_1.1 (diagScalar A x_1.1 x_1.2.1) x_1.2.2 x * diagVec x_1.2.1 a) *
        partialDeriv (fun y ↦
          pairScalar w M x_1.1 (diagScalar A x_1.1 x_1.2.1) x_1.2.2 y * diagVec x_1.2.1 b) ν x =
      if a = b then (diagScalar A ν a x : ℂ) else 0 := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]; dsimp only
    have houter : ∀ μ : Fin d, Complex.I * ∑ x_2 : Fin n × Bool,
        star (pairScalar w M μ (diagScalar A μ x_2.1) x_2.2 x * diagVec x_2.1 a) *
          partialDeriv (fun y ↦
            pairScalar w M μ (diagScalar A μ x_2.1) x_2.2 y * diagVec x_2.1 b) ν x =
        ∑ p : Fin n,
          (if ν = μ then (cutoff1D M (diagScalar A μ p x) : ℂ) else 0) *
            (if a = p ∧ b = p then 1 else 0) := fun μ ↦ by
      rw [Fintype.sum_prod_type, Finset.mul_sum]; dsimp only
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hpair_conn μ (diagScalar A μ p)
        (((contDiff_diagScalar hA μ p).differentiable one_ne_zero).differentiableAt),
        star_diagVec_mul]
    rw [Finset.sum_congr rfl fun μ _ ↦ houter μ, Finset.sum_eq_single ν]
    · simp only [↓reduceIte]
      by_cases hab : a = b
      · subst hab
        rw [Finset.sum_eq_single a]
        · simp [cutoff1D_eq_self hM (hbd_diag a)]
        · intro p _ hpa; simp [Ne.symm hpa]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · simp only [hab, ↓reduceIte]
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        have h : ¬ (a = p ∧ b = p) := fun ⟨h1, h2⟩ ↦ hab (h1.trans h2.symm)
        simp [h]
    · intro μ _ hμν; simp [Ne.symm hμν]
    · intro hν; exact absurd (Finset.mem_univ ν) hν
  -- 2. Real off-diagonal contribution
  have hR : Complex.I * ∑ x_1 : Fin d × UpperPair n × Bool,
      star (pairScalar w M x_1.1 (fun z ↦ 2 * (A x_1.1 z x_1.2.1.1.1 x_1.2.1.1.2).re) x_1.2.2 x *
        realVec x_1.2.1.1.1 x_1.2.1.1.2 1 a) *
      partialDeriv (fun y ↦
        pairScalar w M x_1.1 (fun z ↦ 2 * (A x_1.1 z x_1.2.1.1.1 x_1.2.1.1.2).re) x_1.2.2 y *
          realVec x_1.2.1.1.1 x_1.2.1.1.2 1 b) ν x =
      ∑ pq : UpperPair n,
        ((2 * (A ν x pq.1.1 pq.1.2).re : ℝ) : ℂ) *
          (star (realVec pq.1.1 pq.1.2 1 a) * realVec pq.1.1 pq.1.2 1 b) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]; dsimp only
    have houter : ∀ μ : Fin d, Complex.I * ∑ x_2 : UpperPair n × Bool,
        star (pairScalar w M μ (fun z ↦ 2 * (A μ z x_2.1.1.1 x_2.1.1.2).re) x_2.2 x *
          realVec x_2.1.1.1 x_2.1.1.2 1 a) *
        partialDeriv (fun y ↦
          pairScalar w M μ (fun z ↦ 2 * (A μ z x_2.1.1.1 x_2.1.1.2).re) x_2.2 y *
            realVec x_2.1.1.1 x_2.1.1.2 1 b) ν x =
        ∑ pq : UpperPair n,
          (if ν = μ then (cutoff1D M (2 * (A μ x pq.1.1 pq.1.2).re) : ℂ) else 0) *
            (star (realVec pq.1.1 pq.1.2 1 a) * realVec pq.1.1 pq.1.2 1 b) := fun μ ↦ by
      rw [Fintype.sum_prod_type, Finset.mul_sum]; dsimp only
      refine Finset.sum_congr rfl fun pq _ ↦ ?_
      exact hpair_conn μ (fun z ↦ 2 * (A μ z pq.1.1 pq.1.2).re)
        (((contDiff_const.mul (Complex.reCLM.contDiff.comp
          (hA μ pq.1.1 pq.1.2))).differentiable one_ne_zero).differentiableAt) _ _
    rw [Finset.sum_congr rfl fun μ _ ↦ houter μ, Finset.sum_eq_single ν]
    · refine Finset.sum_congr rfl fun pq _ ↦ ?_
      simp [cutoff1D_eq_self hM (hbd_re pq)]
    · intro μ _ hμν; simp [Ne.symm hμν]
    · intro hν; exact absurd (Finset.mem_univ ν) hν
  -- 3. Imaginary off-diagonal contribution
  have hI : Complex.I * ∑ x_1 : Fin d × UpperPair n × Bool,
      star (pairScalar w M x_1.1 (fun z ↦ 2 * (A x_1.1 z x_1.2.1.1.1 x_1.2.1.1.2).im) x_1.2.2 x *
        imagVec x_1.2.1.1.1 x_1.2.1.1.2 1 a) *
      partialDeriv (fun y ↦
        pairScalar w M x_1.1 (fun z ↦ 2 * (A x_1.1 z x_1.2.1.1.1 x_1.2.1.1.2).im) x_1.2.2 y *
          imagVec x_1.2.1.1.1 x_1.2.1.1.2 1 b) ν x =
      ∑ pq : UpperPair n,
        ((2 * (A ν x pq.1.1 pq.1.2).im : ℝ) : ℂ) *
          (star (imagVec pq.1.1 pq.1.2 1 a) * imagVec pq.1.1 pq.1.2 1 b) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]; dsimp only
    have houter : ∀ μ : Fin d, Complex.I * ∑ x_2 : UpperPair n × Bool,
        star (pairScalar w M μ (fun z ↦ 2 * (A μ z x_2.1.1.1 x_2.1.1.2).im) x_2.2 x *
          imagVec x_2.1.1.1 x_2.1.1.2 1 a) *
        partialDeriv (fun y ↦
          pairScalar w M μ (fun z ↦ 2 * (A μ z x_2.1.1.1 x_2.1.1.2).im) x_2.2 y *
            imagVec x_2.1.1.1 x_2.1.1.2 1 b) ν x =
        ∑ pq : UpperPair n,
          (if ν = μ then (cutoff1D M (2 * (A μ x pq.1.1 pq.1.2).im) : ℂ) else 0) *
            (star (imagVec pq.1.1 pq.1.2 1 a) * imagVec pq.1.1 pq.1.2 1 b) := fun μ ↦ by
      rw [Fintype.sum_prod_type, Finset.mul_sum]; dsimp only
      refine Finset.sum_congr rfl fun pq _ ↦ ?_
      exact hpair_conn μ (fun z ↦ 2 * (A μ z pq.1.1 pq.1.2).im)
        (((contDiff_const.mul (Complex.imCLM.contDiff.comp
          (hA μ pq.1.1 pq.1.2))).differentiable one_ne_zero).differentiableAt) _ _
    rw [Finset.sum_congr rfl fun μ _ ↦ houter μ, Finset.sum_eq_single ν]
    · refine Finset.sum_congr rfl fun pq _ ↦ ?_
      simp [cutoff1D_eq_self hM (hbd_im pq)]
    · intro μ _ hμν; simp [Ne.symm hμν]
    · intro hν; exact absurd (Finset.mem_univ ν) hν
  rw [hD, hR, hI]
  -- Evaluate by trichotomy on a, b
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hne : a ≠ b := ne_of_lt hab
    simp only [hne, ↓reduceIte, zero_add]
    let ab : UpperPair n := ⟨(a, b), hab⟩
    have hR_val : ∑ pq : UpperPair n,
        ((2 * (A ν x pq.1.1 pq.1.2).re : ℝ) : ℂ) *
          (star (realVec pq.1.1 pq.1.2 1 a) * realVec pq.1.1 pq.1.2 1 b) =
        ((A ν x a b).re : ℂ) := by
      rw [Finset.sum_eq_single ab]
      · rw [star_realVec_one_mul hne]
        simp only [ab, true_or, or_true, and_self, ↓reduceIte]
        push_cast; ring
      · intro pq _ hpq
        rw [star_realVec_one_mul (ne_of_lt pq.2)]
        have hcond : ¬ ((a = pq.1.1 ∨ a = pq.1.2) ∧ (b = pq.1.1 ∨ b = pq.1.2)) := by
          rintro ⟨rfl | rfl, rfl | rfl⟩
          · exact hne rfl
          · exact hpq (Subtype.ext rfl)
          · exact absurd (lt_trans hab pq.2) (lt_irrefl _)
          · exact hne rfl
        simp [hcond]
      · intro h; exact absurd (Finset.mem_univ ab) h
    have hI_val : ∑ pq : UpperPair n,
        ((2 * (A ν x pq.1.1 pq.1.2).im : ℝ) : ℂ) *
          (star (imagVec pq.1.1 pq.1.2 1 a) * imagVec pq.1.1 pq.1.2 1 b) =
        ((A ν x a b).im : ℂ) * Complex.I := by
      rw [Finset.sum_eq_single ab]
      · rw [star_imagVec_one_mul hne]
        simp only [ab, hne, hne.symm, and_self, and_false, false_and, ↓reduceIte]
        push_cast; ring
      · intro pq _ hpq
        rw [star_imagVec_one_mul (ne_of_lt pq.2)]
        have h1 : ¬ (a = pq.1.1 ∧ b = pq.1.1) := fun ⟨h1, h2⟩ ↦ hne (h1.trans h2.symm)
        have h2 : ¬ (a = pq.1.2 ∧ b = pq.1.2) := fun ⟨h1, h2⟩ ↦ hne (h1.trans h2.symm)
        have h3 : ¬ (a = pq.1.1 ∧ b = pq.1.2) := fun ⟨h1, h2⟩ ↦
          hpq (Subtype.ext (Prod.ext h1.symm h2.symm))
        have h4 : ¬ (a = pq.1.2 ∧ b = pq.1.1) := fun ⟨h1, h2⟩ ↦ by
          have : b < a := h2 ▸ h1 ▸ pq.2
          exact lt_asymm hab this
        simp [h1, h2, h3, h4]
      · intro h; exact absurd (Finset.mem_univ ab) h
    rw [hR_val, hI_val, Complex.re_add_im]
  · simp only [↓reduceIte]
    have hR_diag : ∑ pq : UpperPair n,
        ((2 * (A ν x pq.1.1 pq.1.2).re : ℝ) : ℂ) *
          (star (realVec pq.1.1 pq.1.2 1 a) * realVec pq.1.1 pq.1.2 1 a) =
        ∑ pq : UpperPair n,
          if pq.1.1 = a ∨ pq.1.2 = a then ((A ν x pq.1.1 pq.1.2).re : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun pq _ ↦ ?_
      rw [star_realVec_one_mul (ne_of_lt pq.2)]
      by_cases h : pq.1.1 = a ∨ pq.1.2 = a
      · have ha : a = pq.1.1 ∨ a = pq.1.2 := h.imp Eq.symm Eq.symm
        simp only [h, ha, and_self, ↓reduceIte]; push_cast; ring
      · have hna : ¬ (a = pq.1.1 ∨ a = pq.1.2) := fun hc ↦ h (hc.imp Eq.symm Eq.symm)
        simp [h, hna]
    have hI_diag : ∑ pq : UpperPair n,
        ((2 * (A ν x pq.1.1 pq.1.2).im : ℝ) : ℂ) *
          (star (imagVec pq.1.1 pq.1.2 1 a) * imagVec pq.1.1 pq.1.2 1 a) =
        ∑ pq : UpperPair n,
          if pq.1.1 = a ∨ pq.1.2 = a then ((A ν x pq.1.1 pq.1.2).im : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun pq _ ↦ ?_
      rw [star_imagVec_one_mul (ne_of_lt pq.2)]
      by_cases hp : pq.1.1 = a
      · simp only [hp, true_or, and_self, ↓reduceIte]; push_cast; ring
      · by_cases hq : pq.1.2 = a
        · simp only [hp, hq, or_true, and_self, ↓reduceIte,
            show a ≠ pq.1.1 from Ne.symm hp]
          push_cast; ring
        · simp [hp, hq, Ne.symm hp, Ne.symm hq]
    rw [hR_diag, hI_diag, ← Finset.sum_add_distrib]
    have hcomb : (∑ pq : UpperPair n,
        ((if pq.1.1 = a ∨ pq.1.2 = a then ((A ν x pq.1.1 pq.1.2).re : ℂ) else 0) +
          (if pq.1.1 = a ∨ pq.1.2 = a then ((A ν x pq.1.1 pq.1.2).im : ℂ) else 0))) =
        ((∑ pq : UpperPair n,
          if pq.1.1 = a ∨ pq.1.2 = a then
            (A ν x pq.1.1 pq.1.2).re + (A ν x pq.1.1 pq.1.2).im
          else 0 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun pq _ ↦ ?_
      split_ifs <;> simp
    rw [hcomb, ← Complex.ofReal_add, diagScalar, sub_add_cancel]
    have hdiag_im : (A ν x a a).im = 0 := by
      have hh : star (A ν x a a) = A ν x a a := by
        simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun (hAherm ν x) a) a
      exact Complex.conj_eq_iff_im.mp hh
    exact Complex.ext (by simp) (by simp [hdiag_im])
  · have hne : a ≠ b := ne_of_gt hba
    simp only [hne, ↓reduceIte, zero_add]
    let ba : UpperPair n := ⟨(b, a), hba⟩
    have hh : A ν x b a = star (A ν x a b) := by
      have h := congr_fun (congr_fun (hAherm ν x) b) a
      simpa [Matrix.conjTranspose_apply] using h.symm
    have hre : (A ν x b a).re = (A ν x a b).re := by rw [hh]; simp
    have him : (A ν x b a).im = -(A ν x a b).im := by rw [hh]; simp
    have hR_val : ∑ pq : UpperPair n,
        ((2 * (A ν x pq.1.1 pq.1.2).re : ℝ) : ℂ) *
          (star (realVec pq.1.1 pq.1.2 1 a) * realVec pq.1.1 pq.1.2 1 b) =
        ((A ν x a b).re : ℂ) := by
      rw [Finset.sum_eq_single ba]
      · rw [star_realVec_one_mul (ne_of_lt hba)]
        simp only [ba, true_or, or_true, and_self, ↓reduceIte, hre]
        push_cast; ring
      · intro pq _ hpq
        rw [star_realVec_one_mul (ne_of_lt pq.2)]
        have hcond : ¬ ((a = pq.1.1 ∨ a = pq.1.2) ∧ (b = pq.1.1 ∨ b = pq.1.2)) := by
          rintro ⟨rfl | rfl, rfl | rfl⟩
          · exact hne rfl
          · exact absurd (lt_trans hba pq.2) (lt_irrefl _)
          · exact hpq (Subtype.ext rfl)
          · exact hne rfl
        simp [hcond]
      · intro h; exact absurd (Finset.mem_univ ba) h
    have hI_val : ∑ pq : UpperPair n,
        ((2 * (A ν x pq.1.1 pq.1.2).im : ℝ) : ℂ) *
          (star (imagVec pq.1.1 pq.1.2 1 a) * imagVec pq.1.1 pq.1.2 1 b) =
        ((A ν x a b).im : ℂ) * Complex.I := by
      rw [Finset.sum_eq_single ba]
      · rw [star_imagVec_one_mul (ne_of_lt hba)]
        simp only [ba, hne, hne.symm, and_self, and_false, false_and, ↓reduceIte, him]
        push_cast; ring
      · intro pq _ hpq
        rw [star_imagVec_one_mul (ne_of_lt pq.2)]
        have h1 : ¬ (a = pq.1.1 ∧ b = pq.1.1) := fun ⟨h1, h2⟩ ↦ hne (h1.trans h2.symm)
        have h2 : ¬ (a = pq.1.2 ∧ b = pq.1.2) := fun ⟨h1, h2⟩ ↦ hne (h1.trans h2.symm)
        have h3 : ¬ (a = pq.1.1 ∧ b = pq.1.2) := fun ⟨h1, h2⟩ ↦ by
          have : a < b := h1 ▸ h2 ▸ pq.2
          exact lt_asymm hba this
        have h4 : ¬ (a = pq.1.2 ∧ b = pq.1.1) := fun ⟨h1, h2⟩ ↦
          hpq (Subtype.ext (Prod.ext h2.symm h1.symm))
        simp [h1, h2, h3, h4]
      · intro h; exact absurd (Finset.mem_univ ba) h
    rw [hR_val, hI_val, Complex.re_add_im]

private theorem exists_local_realization_of_card_le {d n N : ℕ}
    {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    {A : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ μ a b, ContDiff ℝ 1 (fun y ↦ A μ y a b))
    (hAherm : ∀ μ x, (A μ x)ᴴ = A μ x)
    (hcard : Fintype.card (RowIdx d n) ≤ N) :
    ∃ f : (Fin d → ℝ) → finiteOrthonormalFrame ℂ n N,
      ContDiff ℝ 1 (fun y ↦ (f y).1) ∧
      ∀ μ : Fin d, ∀ x ∈ K, grassmannianConn f μ x = A μ x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun _ ↦ ⟨fun a ↦ Fin.elim0 a, by
      rw [orthonormal_iff_ite]; intro a; exact Fin.elim0 a⟩, contDiff_const, ?_⟩
    intro μ x _
    ext a
    exact Fin.elim0 a
  · -- Uniform bound on K for all matrix entries
    have hex : ∀ μ : Fin d, ∀ p q : Fin n, ∃ C : ℝ, ∀ x ∈ K, ‖A μ x p q‖ ≤ C := fun μ p q ↦
      hK.exists_bound_of_continuousOn (hA μ p q).continuous.continuousOn
    choose C_fn hC_fn using hex
    let C₀ : ℝ := ∑ μ : Fin d, ∑ p : Fin n, ∑ q : Fin n, max (C_fn μ p q) 0
    have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun μ _ ↦
      Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ le_max_right _ _
    have hentry : ∀ μ p q, ∀ x ∈ K, ‖A μ x p q‖ ≤ C₀ := fun μ p q x hx ↦
      (le_trans (hC_fn μ p q x hx) (le_max_left _ _)).trans <|
        (Finset.single_le_sum (fun _ _ ↦ le_max_right _ _) (Finset.mem_univ q)).trans <|
          (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)
            (Finset.mem_univ p)).trans <|
            Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
              Finset.sum_nonneg fun _ _ ↦ le_max_right _ _) (Finset.mem_univ μ)
    let M : ℝ := max 1 ((2 * (n ^ 2 : ℝ) + 3) * C₀)
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let w : ℝ := (d * (2 * n - 1) : ℝ) + 1
    have hw_gt : (d * (2 * n - 1) : ℝ) < w := by simp [w]
    have hw0 : 0 < w := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hnn : (0 : ℝ) ≤ (d * (2 * n - 1) : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
      linarith
    have hup_le : (Fintype.card (UpperPair n) : ℝ) ≤ (n ^ 2 : ℝ) := by
      have h := two_mul_card_upperPair n
      have hnat : Fintype.card (UpperPair n) ≤ n ^ 2 := by nlinarith
      exact_mod_cast hnat
    have hbd_re : ∀ μ : Fin d, ∀ x ∈ K, ∀ pq : UpperPair n,
        |2 * (A μ x pq.1.1 pq.1.2).re| ≤ M := by
      intro μ x hx pq
      have h1 : |(A μ x pq.1.1 pq.1.2).re| ≤ C₀ :=
        le_trans (Complex.abs_re_le_norm _) (hentry μ pq.1.1 pq.1.2 x hx)
      have h2 : |2 * (A μ x pq.1.1 pq.1.2).re| ≤ (2 * (n ^ 2 : ℝ) + 3) * C₀ := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        nlinarith [sq_nonneg (n : ℝ)]
      exact le_trans h2 (le_max_right _ _)
    have hbd_im : ∀ μ : Fin d, ∀ x ∈ K, ∀ pq : UpperPair n,
        |2 * (A μ x pq.1.1 pq.1.2).im| ≤ M := by
      intro μ x hx pq
      have h1 : |(A μ x pq.1.1 pq.1.2).im| ≤ C₀ :=
        le_trans (Complex.abs_im_le_norm _) (hentry μ pq.1.1 pq.1.2 x hx)
      have h2 : |2 * (A μ x pq.1.1 pq.1.2).im| ≤ (2 * (n ^ 2 : ℝ) + 3) * C₀ := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        nlinarith [sq_nonneg (n : ℝ)]
      exact le_trans h2 (le_max_right _ _)
    have hbd_diag : ∀ μ : Fin d, ∀ x ∈ K, ∀ p : Fin n, |diagScalar A μ p x| ≤ M := by
      intro μ x hx p
      have hpp : |(A μ x p p).re| ≤ C₀ :=
        le_trans (Complex.abs_re_le_norm _) (hentry μ p p x hx)
      have hsum : |∑ pq : UpperPair n,
          if pq.1.1 = p ∨ pq.1.2 = p then
            (A μ x pq.1.1 pq.1.2).re + (A μ x pq.1.1 pq.1.2).im
          else 0| ≤ (Fintype.card (UpperPair n) : ℝ) * (2 * C₀) := by
        calc _ ≤ ∑ pq : UpperPair n,
              |if pq.1.1 = p ∨ pq.1.2 = p then
                (A μ x pq.1.1 pq.1.2).re + (A μ x pq.1.1 pq.1.2).im
              else 0| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _pq : UpperPair n, (2 * C₀) := by
              refine Finset.sum_le_sum fun pq _ ↦ ?_
              split_ifs
              · have hr := le_trans (Complex.abs_re_le_norm _) (hentry μ pq.1.1 pq.1.2 x hx)
                have hi := le_trans (Complex.abs_im_le_norm _) (hentry μ pq.1.1 pq.1.2 x hx)
                linarith [abs_add_le (A μ x pq.1.1 pq.1.2).re (A μ x pq.1.1 pq.1.2).im]
              · rw [abs_zero]; linarith
          _ = (Fintype.card (UpperPair n) : ℝ) * (2 * C₀) := by
              simp [Finset.sum_const, nsmul_eq_mul]
      have htri : |diagScalar A μ p x| ≤ C₀ + (Fintype.card (UpperPair n) : ℝ) * (2 * C₀) := by
        rw [diagScalar]
        linarith [abs_sub (A μ x p p).re (∑ pq : UpperPair n,
          if pq.1.1 = p ∨ pq.1.2 = p then
            (A μ x pq.1.1 pq.1.2).re + (A μ x pq.1.1 pq.1.2).im
          else 0)]
      have hle : C₀ + (Fintype.card (UpperPair n) : ℝ) * (2 * C₀) ≤ (2 * (n ^ 2 : ℝ) + 3) * C₀ := by
        nlinarith
      exact le_trans (le_trans htri hle) (le_max_right _ _)
    -- Embed `RowIdx d n` into `Fin N` via `Fintype.equivFin` and zero-pad
    let e : RowIdx d n ≃ Fin (Fintype.card (RowIdx d n)) := Fintype.equivFin (RowIdx d n)
    let raw : (Fin d → ℝ) → Fin n → Fin N → ℂ := fun y a k ↦
      if hk : k.1 < Fintype.card (RowIdx d n) then
        rowEntry w M A y a (e.symm ⟨k.1, hk⟩)
      else 0
    have hsum_raw : ∀ (g : RowIdx d n → ℂ),
        ∑ k : Fin N, (if hk : k.1 < Fintype.card (RowIdx d n) then
          g (e.symm ⟨k.1, hk⟩) else 0) = ∑ r : RowIdx d n, g r := by
      intro g
      have hsub : ∑ k : Fin N, (if hk : k.1 < Fintype.card (RowIdx d n) then
            g (e.symm ⟨k.1, hk⟩) else 0) =
          ∑ k ∈ Finset.univ.map (Fin.castLEEmb hcard),
            (if hk : k.1 < Fintype.card (RowIdx d n) then g (e.symm ⟨k.1, hk⟩) else 0) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
        have hnot : ¬ k.1 < Fintype.card (RowIdx d n) := fun hlt ↦
          hk (Finset.mem_map.mpr ⟨⟨k.1, hlt⟩, Finset.mem_univ _, rfl⟩)
        exact dite_eq_right hnot
      rw [hsub, Finset.sum_map]
      have hsimp : ∀ i : Fin (Fintype.card (RowIdx d n)),
          (if hk : (Fin.castLEEmb hcard i).1 < Fintype.card (RowIdx d n) then
            g (e.symm ⟨(Fin.castLEEmb hcard i).1, hk⟩) else 0) = g (e.symm i) := fun i ↦ by
        have hlt : (Fin.castLEEmb hcard i).1 < Fintype.card (RowIdx d n) := i.2
        rw [dite_eq_left hlt]; rfl
      simp_rw [hsimp]
      exact Equiv.sum_comp e.symm g
    have horth : ∀ y : Fin d → ℝ,
        Orthonormal ℂ (fun a : Fin n ↦ WithLp.toLp 2 (raw y a)) := by
      intro y
      rw [orthonormal_iff_ite]
      intro a b
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      have hterm : ∀ k : Fin N,
          star (WithLp.toLp 2 (raw y a) k) * WithLp.toLp 2 (raw y b) k =
            if hk : k.1 < Fintype.card (RowIdx d n) then
              star (rowEntry w M A y a (e.symm ⟨k.1, hk⟩)) *
                rowEntry w M A y b (e.symm ⟨k.1, hk⟩)
            else 0 := by
        intro k; dsimp only [raw]; split_ifs <;> simp
      have hcomm : (∑ k : Fin N, WithLp.toLp 2 (raw y b) k * star (WithLp.toLp 2 (raw y a) k)) =
          ∑ k : Fin N, star (WithLp.toLp 2 (raw y a) k) * WithLp.toLp 2 (raw y b) k :=
        Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      simp only [Pi.star_apply, hcomm]
      simp_rw [hterm]
      rw [hsum_raw (fun r ↦ star (rowEntry w M A y a r) * rowEntry w M A y b r)]
      exact rowEntry_orthonormal_sum hn hw_gt hM A y a b
    let f : (Fin d → ℝ) → finiteOrthonormalFrame ℂ n N := fun y ↦ ⟨raw y, horth y⟩
    have hf_cd : ContDiff ℝ 1 (fun y ↦ (f y).1) := by
      refine contDiff_pi.mpr fun a ↦ contDiff_pi.mpr fun k ↦ ?_
      change ContDiff ℝ 1 (fun y ↦ raw y a k)
      by_cases hk : k.1 < Fintype.card (RowIdx d n)
      · have hfn : (fun y ↦ raw y a k) = fun y ↦ rowEntry w M A y a (e.symm ⟨k.1, hk⟩) :=
          funext fun y ↦ dite_eq_left hk
        rw [hfn]; exact contDiff_rowEntry hw0 hM hA a (e.symm ⟨k.1, hk⟩)
      · have hfn : (fun y ↦ raw y a k) = fun _ ↦ (0 : ℂ) := funext fun y ↦ dite_eq_right hk
        rw [hfn]; exact contDiff_const
    refine ⟨f, hf_cd, ?_⟩
    intro ν x hx
    have hf_diff : ∀ b : Fin n, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 b k) x :=
      fun b k ↦
        (((contDiff_pi.mp ((contDiff_pi.mp hf_cd) b)) k).differentiable
          one_ne_zero).differentiableAt
    rw [grassmannianConn_eq_I_smul_conjTranspose_mul hf_diff]
    ext a b
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
      frameMatrix_apply, matPartialDeriv_apply]
    have hterm : ∀ k : Fin N,
        star ((f x).1 a k) * partialDeriv (fun y ↦ (f y).1 b k) ν x =
          if hk : k.1 < Fintype.card (RowIdx d n) then
            star (rowEntry w M A x a (e.symm ⟨k.1, hk⟩)) *
              partialDeriv (fun y ↦ rowEntry w M A y b (e.symm ⟨k.1, hk⟩)) ν x
          else 0 := by
      intro k
      by_cases hk : k.1 < Fintype.card (RowIdx d n)
      · have hfn : (fun y ↦ (f y).1 b k) = fun y ↦ rowEntry w M A y b (e.symm ⟨k.1, hk⟩) :=
          funext fun y ↦ dite_eq_left hk
        have hva : (f x).1 a k = rowEntry w M A x a (e.symm ⟨k.1, hk⟩) := dite_eq_left hk
        rw [hfn, hva, dite_eq_left hk]
      · have hfn : (fun y ↦ (f y).1 b k) = fun _ ↦ (0 : ℂ) := funext fun y ↦ dite_eq_right hk
        have hva : (f x).1 a k = 0 := dite_eq_right hk
        rw [hfn, hva, partialDeriv_const, dite_eq_right hk]; simp
    simp_rw [hterm]
    rw [hsum_raw (fun r ↦ star (rowEntry w M A x a r) *
      partialDeriv (fun y ↦ rowEntry w M A y b r) ν x)]
    exact rowEntry_conn_sum hw0 hM hA hAherm ν (hbd_diag ν x hx) (hbd_re ν x hx)
      (hbd_im ν x hx) a b

/-- Local Narasimhan–Ramanan realization theorem on flat spacetime `ℝ^d` (Section 2.2, line 172):
every `C¹` Hermitian matrix potential `A` is realized on any compact set `K ⊆ ℝ^d` as the
Grassmannian connection `grassmannianConn f` of a `C¹` orthonormal frame
`f : ℝ^d → finiteOrthonormalFrame ℂ n N` whenever `(d + 1) * (2 * d + 1) * n ^ 3 ≤ N`. -/
theorem exists_narasimhan_ramanan_local_realization {d n N : ℕ}
    {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    {A : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ μ a b, ContDiff ℝ 1 (fun y ↦ A μ y a b))
    (hAherm : ∀ μ x, (A μ x)ᴴ = A μ x)
    (hN : (d + 1) * (2 * d + 1) * n ^ 3 ≤ N) :
    ∃ f : (Fin d → ℝ) → finiteOrthonormalFrame ℂ n N,
      ContDiff ℝ 1 (fun y ↦ (f y).1) ∧
      ∀ μ : Fin d, ∀ x ∈ K, grassmannianConn f μ x = A μ x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun _ ↦ ⟨fun a ↦ Fin.elim0 a, by
      rw [orthonormal_iff_ite]; intro a; exact Fin.elim0 a⟩, contDiff_const, ?_⟩
    intro μ x _
    ext a
    exact Fin.elim0 a
  · exact exists_local_realization_of_card_le hK hA hAherm (le_trans (card_rowIdx_le_nr hn) hN)

/-- Local `CP^{N-1}` abelian realization theorem on flat spacetime `ℝ^d` (Section 2.2, lines
172 and 205–218): every `C¹` real `1`-form `A` is realized on any compact set `K ⊆ ℝ^d` by a `C¹`
unit-vector frame `f : ℝ^d → finiteOrthonormalFrame ℂ 1 N` whenever `2 * d + 1 ≤ N`. -/
theorem exists_abelian_cp_realization {d N : ℕ}
    {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    {A : Fin d → (Fin d → ℝ) → ℝ}
    (hA : ∀ μ, ContDiff ℝ 1 (A μ))
    (hN : 2 * d + 1 ≤ N) :
    ∃ f : (Fin d → ℝ) → finiteOrthonormalFrame ℂ 1 N,
      ContDiff ℝ 1 (fun y ↦ (f y).1) ∧
      ∀ μ : Fin d, ∀ x ∈ K, grassmannianConn f μ x 0 0 = (A μ x : ℂ) := by
  let Amat : Fin d → (Fin d → ℝ) → Matrix (Fin 1) (Fin 1) ℂ :=
    fun μ y ↦ Matrix.of fun _ _ ↦ (A μ y : ℂ)
  have hAmat : ∀ μ a b, ContDiff ℝ 1 (fun y ↦ Amat μ y a b) := fun μ _ _ ↦
    Complex.ofRealCLM.contDiff.comp (hA μ)
  have hAherm : ∀ μ x, (Amat μ x)ᴴ = Amat μ x := fun μ x ↦ by
    ext a b
    simp [Amat, Matrix.conjTranspose_apply]
  have hcard : Fintype.card (RowIdx d 1) ≤ N := by
    rw [card_rowIdx_one]
    exact hN
  obtain ⟨f, hf_cd, hf_eq⟩ := exists_local_realization_of_card_le hK hAmat hAherm hcard
  refine ⟨f, hf_cd, fun μ x hx ↦ ?_⟩
  have h := congr_fun (congr_fun (hf_eq μ x hx) 0) 0
  simpa [Amat] using h

private theorem partialDeriv_re_comp {d : ℕ} {g : (Fin d → ℝ) → ℂ} {μ : Fin d} {x : Fin d → ℝ}
    (hg : DifferentiableAt ℝ g x) :
    partialDeriv (fun y ↦ (g y).re) μ x = (partialDeriv g μ x).re := by
  have hcomp : HasFDerivAt (fun y ↦ Complex.reCLM (g y))
      (Complex.reCLM.comp (fderiv ℝ g x)) x :=
    Complex.reCLM.hasFDerivAt.comp x hg.hasFDerivAt
  simpa [partialDeriv_def, Complex.reCLM_apply] using
    DFunLike.congr_fun hcomp.fderiv (Pi.single μ 1)

private theorem partialDeriv_im_comp {d : ℕ} {g : (Fin d → ℝ) → ℂ} {μ : Fin d} {x : Fin d → ℝ}
    (hg : DifferentiableAt ℝ g x) :
    partialDeriv (fun y ↦ (g y).im) μ x = (partialDeriv g μ x).im := by
  have hcomp : HasFDerivAt (fun y ↦ Complex.imCLM (g y))
      (Complex.imCLM.comp (fderiv ℝ g x)) x :=
    Complex.imCLM.hasFDerivAt.comp x hg.hasFDerivAt
  simpa [partialDeriv_def, Complex.imCLM_apply] using
    DFunLike.congr_fun hcomp.fderiv (Pi.single μ 1)

/-- Local real `SO(2)` realization theorem on flat spacetime `ℝ^d` (Section 2.2, lines 172 and
220–232): every `C¹` real `1`-form `A` is realized on any compact set `K ⊆ ℝ^d` as the real
`2`-frame `SO(2)` vector potential `so2VectorPotential f` of a `C¹` real orthonormal frame
`f : ℝ^d → finiteOrthonormalFrame ℝ 2 N` whenever `4 * d + 2 ≤ N`. -/
theorem exists_so2_real_realization {d N : ℕ}
    {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    {A : Fin d → (Fin d → ℝ) → ℝ}
    (hA : ∀ μ, ContDiff ℝ 1 (A μ))
    (hN : 4 * d + 2 ≤ N) :
    ∃ f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N,
      ContDiff ℝ 1 (fun y ↦ (f y).1) ∧
      ∀ μ : Fin d, ∀ x ∈ K, so2VectorPotential f μ x = A μ x := by
  let m : ℕ := 2 * d + 1
  obtain ⟨z, hz_cd, hz_eq⟩ := exists_abelian_cp_realization hK hA (N := m) le_rfl
  let e : Fin m × Fin 2 ≃ Fin (2 * m) :=
    (finProdFinEquiv (m := m) (n := 2)).trans (finCongr (by ring))
  have hmN : 2 * m ≤ N := by omega
  let raw : (Fin d → ℝ) → Fin 2 → Fin N → ℝ := fun y a k ↦
    if hk : k.1 < 2 * m then
      let p := e.symm ⟨k.1, hk⟩
      if a = 0 then
        if p.2 = 0 then ((z y).1 0 p.1).re else ((z y).1 0 p.1).im
      else
        if p.2 = 0 then ((z y).1 0 p.1).im else -((z y).1 0 p.1).re
    else 0
  have hsum_raw : ∀ (g : Fin m × Fin 2 → ℝ),
      ∑ k : Fin N, (if hk : k.1 < 2 * m then g (e.symm ⟨k.1, hk⟩) else 0) =
        ∑ p : Fin m × Fin 2, g p := by
    intro g
    have hsub : ∑ k : Fin N, (if hk : k.1 < 2 * m then g (e.symm ⟨k.1, hk⟩) else 0) =
        ∑ k ∈ Finset.univ.map (Fin.castLEEmb hmN),
          (if hk : k.1 < 2 * m then g (e.symm ⟨k.1, hk⟩) else 0) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ dite_eq_right fun hlt ↦
        hk (Finset.mem_map.mpr ⟨⟨k.1, hlt⟩, Finset.mem_univ _, rfl⟩)
    rw [hsub, Finset.sum_map]
    have hsimp : ∀ i : Fin (2 * m),
        (if hk : (Fin.castLEEmb hmN i).1 < 2 * m then
          g (e.symm ⟨(Fin.castLEEmb hmN i).1, hk⟩) else 0) = g (e.symm i) := fun i ↦ by
      have hlt : (Fin.castLEEmb hmN i).1 < 2 * m := i.2
      rw [dite_eq_left hlt]; rfl
    simp_rw [hsimp]
    exact Equiv.sum_comp e.symm g
  have hz_norm : ∀ y : Fin d → ℝ,
      ∑ j : Fin m, (((z y).1 0 j).re ^ 2 + ((z y).1 0 j).im ^ 2) = 1 := by
    intro y
    have h1 : inner ℂ (frameVec (z y) 0) (frameVec (z y) 0) = 1 := by
      simpa using inner_frameVec (z y) 0 0
    have hre := congr_arg Complex.re h1
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hre
    simp only [Complex.re_sum, Complex.one_re, frameVec_apply, Pi.star_apply, Complex.star_def,
      Complex.mul_re, Complex.conj_re, Complex.conj_im] at hre
    convert hre using 2 with j
    ring
  have horth : ∀ y : Fin d → ℝ, Orthonormal ℝ (fun a : Fin 2 ↦ WithLp.toLp 2 (raw y a)) := by
    intro y
    rw [orthonormal_iff_ite]
    intro a b
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    have hterm : ∀ k : Fin N,
        WithLp.toLp 2 (raw y b) k * WithLp.toLp 2 (raw y a) k =
          if hk : k.1 < 2 * m then
            let p := e.symm ⟨k.1, hk⟩
            (if b = 0 then (if p.2 = 0 then ((z y).1 0 p.1).re else ((z y).1 0 p.1).im)
             else (if p.2 = 0 then ((z y).1 0 p.1).im else -((z y).1 0 p.1).re)) *
            (if a = 0 then (if p.2 = 0 then ((z y).1 0 p.1).re else ((z y).1 0 p.1).im)
             else (if p.2 = 0 then ((z y).1 0 p.1).im else -((z y).1 0 p.1).re))
          else 0 := by
      intro k; dsimp only [raw]; split_ifs <;> simp
    simp only [star_trivial]
    simp_rw [hterm]
    rw [hsum_raw (fun p : Fin m × Fin 2 ↦
      (if b = 0 then (if p.2 = 0 then ((z y).1 0 p.1).re else ((z y).1 0 p.1).im)
       else (if p.2 = 0 then ((z y).1 0 p.1).im else -((z y).1 0 p.1).re)) *
      (if a = 0 then (if p.2 = 0 then ((z y).1 0 p.1).re else ((z y).1 0 p.1).im)
       else (if p.2 = 0 then ((z y).1 0 p.1).im else -((z y).1 0 p.1).re))),
      Fintype.sum_prod_type]
    fin_cases a <;> fin_cases b
    · simp only [Fin.zero_eta, ↓reduceIte, Fin.sum_univ_two, Fin.isValue, one_ne_zero]
      convert hz_norm y using 2 with j; ring
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, Fin.sum_univ_two]
      exact Finset.sum_eq_zero fun j _ ↦ by ring
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, Fin.sum_univ_two]
      exact Finset.sum_eq_zero fun j _ ↦ by ring
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, Fin.sum_univ_two]
      convert hz_norm y using 2 with j; ring
  let f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N := fun y ↦ ⟨raw y, horth y⟩
  have hf_cd : ContDiff ℝ 1 (fun y ↦ (f y).1) := by
    refine contDiff_pi.mpr fun a ↦ contDiff_pi.mpr fun k ↦ ?_
    change ContDiff ℝ 1 (fun y ↦ raw y a k)
    by_cases hk : k.1 < 2 * m
    · have hzk : ContDiff ℝ 1 (fun y ↦ (z y).1 0 (e.symm ⟨k.1, hk⟩).1) :=
        (contDiff_pi.mp ((contDiff_pi.mp hz_cd) 0)) (e.symm ⟨k.1, hk⟩).1
      have hfn : (fun y ↦ raw y a k) =
          if a = 0 then
            if (e.symm ⟨k.1, hk⟩).2 = 0 then (fun y ↦ ((z y).1 0 (e.symm ⟨k.1, hk⟩).1).re)
            else (fun y ↦ ((z y).1 0 (e.symm ⟨k.1, hk⟩).1).im)
          else
            if (e.symm ⟨k.1, hk⟩).2 = 0 then (fun y ↦ ((z y).1 0 (e.symm ⟨k.1, hk⟩).1).im)
            else (fun y ↦ -((z y).1 0 (e.symm ⟨k.1, hk⟩).1).re) := by
        funext y; simp only [raw, hk, ↓reduceDIte]; split_ifs <;> rfl
      rw [hfn]
      split_ifs
      · exact Complex.reCLM.contDiff.comp hzk
      · exact Complex.imCLM.contDiff.comp hzk
      · exact Complex.imCLM.contDiff.comp hzk
      · exact (Complex.reCLM.contDiff.comp hzk).neg
    · have hfn : (fun y ↦ raw y a k) = fun _ ↦ (0 : ℝ) := funext fun y ↦ dite_eq_right hk
      rw [hfn]; exact contDiff_const
  refine ⟨f, hf_cd, ?_⟩
  intro μ x hx
  have hf_diff : ∀ b : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 b k) x := fun b k ↦
    (((contDiff_pi.mp ((contDiff_pi.mp hf_cd) b)) k).differentiable one_ne_zero).differentiableAt
  have hz_diff : ∀ j : Fin m, DifferentiableAt ℝ (fun y ↦ (z y).1 0 j) x := fun j ↦
    (((contDiff_pi.mp ((contDiff_pi.mp hz_cd) 0)) j).differentiable one_ne_zero).differentiableAt
  rw [so2VectorPotential_def, ← realFrameConn_apply, realFrameConn_eq_transpose_mul hf_diff]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, frameMatrix_apply, matPartialDeriv_apply]
  have hterm : ∀ k : Fin N,
      (f x).1 1 k * partialDeriv (fun y ↦ (f y).1 0 k) μ x =
        if hk : k.1 < 2 * m then
          let p := e.symm ⟨k.1, hk⟩
          if p.2 = 0 then ((z x).1 0 p.1).im * (partialDeriv (fun y ↦ (z y).1 0 p.1) μ x).re
          else -((z x).1 0 p.1).re * (partialDeriv (fun y ↦ (z y).1 0 p.1) μ x).im
        else 0 := by
    intro k
    by_cases hk : k.1 < 2 * m
    · by_cases hp : (e.symm ⟨k.1, hk⟩).2 = 0
      · have hfn : (fun y ↦ (f y).1 0 k) = fun y ↦ ((z y).1 0 (e.symm ⟨k.1, hk⟩).1).re := by
          funext y; change raw y 0 k = _; dsimp only [raw]; rw [dite_eq_left hk]; simp [hp]
        have hval : (f x).1 1 k = ((z x).1 0 (e.symm ⟨k.1, hk⟩).1).im := by
          change raw x 1 k = _; dsimp only [raw]; rw [dite_eq_left hk]; simp [hp]
        rw [hfn, hval, dite_eq_left hk, partialDeriv_re_comp (hz_diff _)]
        simp only [hp, ↓reduceIte]
      · have hfn : (fun y ↦ (f y).1 0 k) = fun y ↦ ((z y).1 0 (e.symm ⟨k.1, hk⟩).1).im := by
          funext y; change raw y 0 k = _; dsimp only [raw]; rw [dite_eq_left hk]; simp [hp]
        have hval : (f x).1 1 k = -((z x).1 0 (e.symm ⟨k.1, hk⟩).1).re := by
          change raw x 1 k = _; dsimp only [raw]; rw [dite_eq_left hk]; simp [hp]
        rw [hfn, hval, dite_eq_left hk, partialDeriv_im_comp (hz_diff _)]
        simp only [hp, ↓reduceIte]
    · have hfn : (fun y ↦ (f y).1 0 k) = fun _ ↦ (0 : ℝ) := funext fun y ↦ dite_eq_right hk
      have hval : (f x).1 1 k = 0 := dite_eq_right hk
      rw [hfn, hval, partialDeriv_const, dite_eq_right hk]; simp
  simp_rw [hterm]
  rw [hsum_raw (fun p : Fin m × Fin 2 ↦
    if p.2 = 0 then ((z x).1 0 p.1).im * (partialDeriv (fun y ↦ (z y).1 0 p.1) μ x).re
    else -((z x).1 0 p.1).re * (partialDeriv (fun y ↦ (z y).1 0 p.1) μ x).im),
    Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]
  have hconn_re : (grassmannianConn z μ x 0 0).re = A μ x := by rw [hz_eq μ x hx, Complex.ofReal_re]
  rw [← hconn_re]
  have hmat := grassmannianConn_eq_I_smul_conjTranspose_mul (f := z) (μ := μ) (x := x)
    (fun b j ↦ by fin_cases b; exact hz_diff j)
  have h00 : grassmannianConn z μ x 0 0 =
      Complex.I * ∑ j : Fin m, star ((z x).1 0 j) * partialDeriv (fun y ↦ (z y).1 0 j) μ x := by
    have h := congr_fun (congr_fun hmat 0) 0
    simpa [Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, frameMatrix_apply,
      matPartialDeriv_apply] using h
  rw [h00, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, zero_sub, one_mul, Complex.im_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

end

end Papers.arxiv_1308_1092
