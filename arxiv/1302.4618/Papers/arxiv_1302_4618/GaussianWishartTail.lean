module

public import PaperLib.Probability.RandomMatrix.WishartHouseholderChart

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Inv
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef
import TauCeti.Probability.Distributions.Wishart.Congruence

/-!
# Wishart Smallest-Eigenvalue Lower-Tail Gamma Bounds

Self-contained Householder Gamma-prefactor lower-tail bounds on
`TauCeti.Probability.wishartMinEigenvalue` under
`TauCeti.Probability.nonsingularWishartMeasure` (`arXiv:1302.4618`, Section 3.1, Chen–Dongarra
smallest-eigenvalue bound).

## Main declarations

* `Papers.«arxiv-1302.4618».measureReal_minEigenvalue_le_nonsingularWishartMeasure_le_gamma`:
  Householder Gamma-factorial lower-tail bound on `λ_min(W) ≤ ε`.
* `Papers.«arxiv-1302.4618».measureReal_minEigenvalue_le_nonsingularWishartMeasure_le_rpow`:
  AM–GM Gamma-prefactor bound `(Γ(p + 2))⁻¹ * (√(k + p) * √ε) ^ (p + 1)`.
* `Papers.«arxiv-1302.4618».measureReal_minEigenvalue_le_div_sq_nonsingularWishartMeasure`:
  Chen–Dongarra `t`-parameterized bound
  `P(λ_min(W) ≤ (k + p) / t ^ 2) ≤ (Γ(p + 2))⁻¹ * ((k + p) / t) ^ (p + 1)`.

## Source correspondence

* `stability_acha_2013_10_11_mixon.tex` (Section 3.1):
  - `\label{lemma.random bound smallest eigenvalue}` (L1139–1148), adapting Chen–Dongarra Lemma 4.1
    for arbitrary `k ≥ 1` and `p : ℕ`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_1302_4618

private abbrev Mat (k : ℕ) := Matrix (Fin k) (Fin k) ℝ
private abbrev Sym (k : ℕ) := selfAdjoint.submodule ℝ (Mat k)

/-- Spectral determinant-to-exponential-trace inequality: for symmetric positive-definite `B`
with `B - lam • 1` positive definite,
`det (B - lam • 1) / det B ≤ exp (-lam * tr (B⁻¹))`. -/
private lemma det_sub_smul_div_det_le_exp_neg_trace_inv {m : ℕ} {lam : ℝ}
    {B : Sym m} (hB : (B : Mat m).PosDef) (hBlam : ((B : Mat m) - lam • 1).PosDef) :
    ((B : Mat m) - lam • 1).det / (B : Mat m).det ≤ Real.exp (-lam * (B : Mat m)⁻¹.trace) := by
  let hH := selfAdjoint.isHermitian_coe B
  let U : Mat m := (hH.eigenvectorUnitary : Mat m)
  let β : Fin m → ℝ := hH.eigenvalues
  have hU_mem := Unitary.mem_iff.mp hH.eigenvectorUnitary.2
  have hUU : U * Uᴴ = 1 := by simpa [U, star_eq_conjTranspose] using hU_mem.2
  have hUU' : Uᴴ * U = 1 := by simpa [U, star_eq_conjTranspose] using hU_mem.1
  have hspec : (B : Mat m) = U * Matrix.diagonal β * Uᴴ := by
    simpa [U, β, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
      star_eq_conjTranspose] using hH.spectral_theorem
  have hBsub : (B : Mat m) - lam • 1 = U * Matrix.diagonal (fun i ↦ β i - lam) * Uᴴ := by
    have h1 : lam • (1 : Mat m) = U * Matrix.diagonal (fun _ ↦ lam) * Uᴴ := by
      rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
    rw [hspec, h1, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
  have hβ_pos : ∀ i, 0 < β i := hB.eigenvalues_pos
  have hβ_gt : ∀ i, lam < β i := fun i ↦ by
    let v : Fin m → ℝ := ⇑(hH.eigenvectorBasis i)
    have hv1 : dotProduct v v = 1 := by
      rw [show dotProduct v v = ∑ j, (hH.eigenvectorBasis i j) ^ 2 by simp [dotProduct, sq, v],
        ← EuclideanSpace.real_norm_sq_eq, hH.eigenvectorBasis.orthonormal.1 i, one_pow]
    have hv0 : v ≠ 0 := fun h0 ↦ by rw [h0, dotProduct_zero] at hv1; norm_num at hv1
    have hpos := hBlam.dotProduct_mulVec_pos hv0
    have hBv : dotProduct v ((B : Mat m) *ᵥ v) = β i := by
      simpa [β, v] using (hH.eigenvalues_eq i).symm
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hBv, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, hv1, smul_eq_mul, mul_one] at hpos
    linarith
  have hdetU : U.det * Uᴴ.det = 1 := by rw [← Matrix.det_mul, hUU, Matrix.det_one]
  have hdet_B : (B : Mat m).det = ∏ i, β i := by
    rw [hspec, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    linear_combination (∏ i, β i) * hdetU
  have hdet_sub : ((B : Mat m) - lam • 1).det = ∏ i, (β i - lam) := by
    rw [hBsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    linear_combination (∏ i, (β i - lam)) * hdetU
  have hinv_eq : (B : Mat m)⁻¹ = U * Matrix.diagonal (fun i ↦ (β i)⁻¹) * Uᴴ := by
    refine Matrix.inv_eq_right_inv ?_
    calc (B : Mat m) * (U * Matrix.diagonal (fun i ↦ (β i)⁻¹) * Uᴴ)
        = U * Matrix.diagonal β * (Uᴴ * U) * Matrix.diagonal (fun i ↦ (β i)⁻¹) * Uᴴ := by
            rw [hspec]; simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal β * Matrix.diagonal (fun i ↦ (β i)⁻¹)) * Uᴴ := by
            rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * 1 * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal, show (fun i ↦ β i * (β i)⁻¹) = fun _ ↦ (1 : ℝ) from
              funext fun i ↦ mul_inv_cancel₀ (hβ_pos i).ne', Matrix.diagonal_one]
      _ = 1 := by rw [Matrix.mul_one, hUU]
  have htr_inv : (B : Mat m)⁻¹.trace = ∑ i, (β i)⁻¹ := by
    rw [hinv_eq, Matrix.trace_mul_cycle, hUU', Matrix.one_mul, Matrix.trace_diagonal]
  rw [hdet_sub, hdet_B, htr_inv, ← Finset.prod_div_distrib, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ ↦ div_nonneg (sub_nonneg.mpr (hβ_gt i).le) (hβ_pos i).le)
    fun i _ ↦ ?_
  rw [sub_div, div_self (hβ_pos i).ne', show 1 - lam / β i = (-lam * (β i)⁻¹) + 1 by ring]
  exact Real.add_one_le_exp _

/-- Rising factorial identity `Γ(a + r) / Γ(a) = ∏_{j < r} (a + j)` for `a > 0`. -/
private lemma gamma_add_nat_div {a : ℝ} (ha : 0 < a) (r : ℕ) :
    Real.Gamma (a + r) / Real.Gamma a = ∏ j ∈ Finset.range r, (a + j) := by
  induction r with
  | zero => simp [(Real.Gamma_pos_of_pos ha).ne']
  | succ r ih =>
    rw [Finset.prod_range_succ, ← ih, Nat.cast_succ, ← add_assoc,
      Real.Gamma_add_one (by positivity)]; ring

/-- Log-convexity half-step bound `Γ(a + 1/2) ≤ √a * Γ(a)` for `a > 0`. -/
private lemma gamma_add_half_le {a : ℝ} (ha : 0 < a) :
    Real.Gamma (a + 1 / 2) ≤ Real.sqrt a * Real.Gamma a := by
  have hconv := Real.convexOn_log_Gamma.2 (Set.mem_Ioi.mpr ha)
    (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < a + 1)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hGa : 0 < Real.Gamma a := Real.Gamma_pos_of_pos ha
  rw [show (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • (a + 1) = a + 1 / 2 by simp only [smul_eq_mul]; ring]
    at hconv
  simp only [Function.comp_apply, smul_eq_mul] at hconv
  rw [show (1 / 2 : ℝ) * Real.log (Real.Gamma a) + (1 / 2 : ℝ) * Real.log (Real.Gamma (a + 1)) =
      Real.log (Real.sqrt a * Real.Gamma a) by
    rw [Real.Gamma_add_one ha.ne', Real.log_mul ha.ne' hGa.ne',
      Real.log_mul (Real.sqrt_pos.mpr ha).ne' hGa.ne', Real.log_sqrt ha.le]; ring] at hconv
  have hexp := Real.exp_le_exp.mpr hconv
  rwa [Real.exp_log (Real.Gamma_pos_of_pos (by linarith)),
    Real.exp_log (mul_pos (Real.sqrt_pos.mpr ha) hGa)] at hexp

/-- AM–GM and log-convexity Gamma ratio bound: for all `k ≥ 1` and `p : ℕ`,
`Γ((k + p + 1) / 2) / Γ(k / 2) ≤ ((2 k + p) / 4) ^ ((p + 1) / 2)`. -/
private lemma gamma_ratio_le_rpow {k : ℕ} (hk : 1 ≤ k) (p : ℕ) :
    Real.Gamma (((k : ℝ) + p + 1) / 2) / Real.Gamma ((k : ℝ) / 2) ≤
      ((2 * (k : ℝ) + p) / 4) ^ (((p : ℝ) + 1) / 2) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have ha : (0 : ℝ) < (k : ℝ) / 2 := by positivity
  rcases Nat.even_or_odd (p + 1) with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hr1 : 1 ≤ r := by omega
    have hrpos : (0 : ℝ) < r := by exact_mod_cast hr1
    have hp_eq : (p : ℝ) + 1 = 2 * (r : ℝ) := by exact_mod_cast (show p + 1 = 2 * r by omega)
    rw [show ((k : ℝ) + p + 1) / 2 = (k : ℝ) / 2 + (r : ℝ) by linarith,
      show ((p : ℝ) + 1) / 2 = (r : ℝ) by linarith, gamma_add_nat_div ha r]
    have ham := Real.geom_mean_le_arith_mean_weighted (Finset.range r)
      (fun _ ↦ (r : ℝ)⁻¹) (fun j ↦ (k : ℝ) / 2 + (j : ℝ))
      (fun _ _ ↦ by positivity) (by simp [hrpos.ne']) (fun _ _ ↦ by positivity)
    have hpow := Real.rpow_le_rpow (Finset.prod_nonneg fun _ _ ↦ by positivity) ham hrpos.le
    rw [← Real.finsetProd_rpow _ _ (fun _ _ ↦ by positivity)] at hpow
    have hprod : ∏ j ∈ Finset.range r, (((k : ℝ) / 2 + (j : ℝ)) ^ (r : ℝ)⁻¹) ^ (r : ℝ) =
        ∏ j ∈ Finset.range r, ((k : ℝ) / 2 + (j : ℝ)) :=
      Finset.prod_congr rfl fun _ _ ↦ by
        rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hrpos.ne', Real.rpow_one]
    have hsum : ∑ j ∈ Finset.range r, (r : ℝ)⁻¹ * ((k : ℝ) / 2 + (j : ℝ)) ≤
        (2 * (k : ℝ) + p) / 4 := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, show (∑ i ∈ Finset.range r, (i : ℝ)) = (r : ℝ) * ((r : ℝ) - 1) / 2 by
          have h2 := congrArg (Nat.cast (R := ℝ)) (Finset.sum_range_id_mul_two r)
          push_cast [Nat.cast_sub hr1] at h2; linarith,
        show (r : ℝ)⁻¹ * ((r : ℝ) * ((k : ℝ) / 2) + (r : ℝ) * ((r : ℝ) - 1) / 2) =
          (2 * (k : ℝ) + 2 * (r : ℝ) - 2) / 4 by field_simp [hrpos.ne']; ring]; linarith
    rw [hprod] at hpow
    exact hpow.trans (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum hrpos.le)
  · have hp_eq : (p : ℝ) = 2 * (r : ℝ) := by exact_mod_cast (show p = 2 * r by omega)
    rw [show ((k : ℝ) + p + 1) / 2 = ((k : ℝ) / 2 + (r : ℝ)) + 1 / 2 by linarith,
      show ((p : ℝ) + 1) / 2 = (2 * (r : ℝ) + 1) / 2 by linarith]
    have hstep : Real.Gamma ((k : ℝ) / 2 + r + 1 / 2) / Real.Gamma ((k : ℝ) / 2) ≤
        Real.sqrt ((k : ℝ) / 2 + r) * ∏ j ∈ Finset.range r, ((k : ℝ) / 2 + j) := by
      calc _ ≤ (Real.sqrt ((k : ℝ) / 2 + r) * Real.Gamma ((k : ℝ) / 2 + r)) /
              Real.Gamma ((k : ℝ) / 2) :=
            div_le_div_of_nonneg_right (gamma_add_half_le (by positivity))
              (Real.Gamma_pos_of_pos ha).le
        _ = Real.sqrt ((k : ℝ) / 2 + r) * ∏ j ∈ Finset.range r, ((k : ℝ) / 2 + j) := by
            rw [← gamma_add_nat_div ha r]; ring
    refine hstep.trans ?_
    set N : ℝ := 2 * (r : ℝ) + 1; have hN : 0 < N := by positivity
    let w : ℕ → ℝ := fun j ↦ if j = r then N⁻¹ else 2 / N
    have hw_nn : ∀ j ∈ Finset.range (r + 1), 0 ≤ w j := fun j _ ↦ by
      simp only [w]; split_ifs <;> positivity
    have hw_sum : ∑ j ∈ Finset.range (r + 1), w j = 1 := by
      rw [Finset.sum_range_succ, Finset.sum_congr rfl fun j hj ↦
          ite_eq_right (Finset.mem_range.mp hj).ne, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, show w r = N⁻¹ from ite_eq_left rfl]
      field_simp [hN.ne']; simp only [N]; ring
    have ham := Real.geom_mean_le_arith_mean_weighted (Finset.range (r + 1)) w
      (fun j ↦ (k : ℝ) / 2 + (j : ℝ)) hw_nn hw_sum (fun _ _ ↦ by positivity)
    have hpow := Real.rpow_le_rpow (Finset.prod_nonneg fun _ _ ↦ by positivity) ham
      (show (0 : ℝ) ≤ N / 2 by positivity)
    rw [← Real.finsetProd_rpow _ _ (fun _ _ ↦ by positivity), Finset.prod_range_succ,
      Finset.prod_congr rfl fun j hj ↦ by
        rw [show w j = 2 / N from ite_eq_right (Finset.mem_range.mp hj).ne,
          ← Real.rpow_mul (by positivity), show 2 / N * (N / 2) = 1 by field_simp [hN.ne'],
          Real.rpow_one],
      show (((k : ℝ) / 2 + (r : ℝ)) ^ w r) ^ (N / 2) = Real.sqrt ((k : ℝ) / 2 + r) by
        rw [show w r = N⁻¹ from ite_eq_left rfl, ← Real.rpow_mul (by positivity),
          show N⁻¹ * (N / 2) = 1 / 2 by field_simp [hN.ne'], Real.sqrt_eq_rpow], mul_comm] at hpow
    refine hpow.trans (Real.rpow_le_rpow (Finset.sum_nonneg fun j hj ↦
      mul_nonneg (hw_nn j hj) (by positivity)) ?_ (by positivity))
    rw [Finset.sum_range_succ, show ∑ j ∈ Finset.range r, w j * ((k : ℝ) / 2 + (j : ℝ)) =
        (2 / N) * ((r : ℝ) * ((k : ℝ) / 2) + (r : ℝ) * ((r : ℝ) - 1) / 2) by
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [show w j = 2 / N from
            ite_eq_right (Finset.mem_range.mp hj).ne], ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      congr 2; rcases r with _ | r'
      · simp
      · have h2 := congrArg (Nat.cast (R := ℝ)) (Finset.sum_range_id_mul_two (r' + 1))
        push_cast [Nat.cast_sub (Nat.succ_pos r')] at h2 ⊢; linarith,
      show w r = N⁻¹ from ite_eq_left rfl,
      show (2 / N) * ((r : ℝ) * ((k : ℝ) / 2) + (r : ℝ) * ((r : ℝ) - 1) / 2) +
          N⁻¹ * ((k : ℝ) / 2 + (r : ℝ)) = (k : ℝ) / 2 + (r : ℝ) ^ 2 / N by
        field_simp [hN.ne']; simp only [N]; ring,
      show (2 * (k : ℝ) + p) / 4 = (k : ℝ) / 2 + (r : ℝ) / 2 by linarith]
    have hfrac : (r : ℝ) ^ 2 / N ≤ (r : ℝ) / 2 := by
      rw [div_le_div_iff₀ hN two_pos]; simp only [N]; nlinarith [Nat.cast_nonneg (α := ℝ) r]
    linarith

/-- Elementary Lebesgue integral `∫⁻ λ ∈ (0, L), λ ^ (α - 1) dλ = L ^ α / α` for `L > 0, α > 0`. -/
private lemma lintegral_Ioo_rpow_eq {L α : ℝ} (hL : 0 < L) (hα : 0 < α) :
    ∫⁻ lam in Set.Ioo (0 : ℝ) L, ENNReal.ofReal (lam ^ (α - 1)) =
      ENNReal.ofReal (L ^ α / α) := by
  rw [setLIntegral_congr Ioo_ae_eq_Ioc]
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ (α - 1)) (Set.Ioc 0 L) volume :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)).1
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 L)] fun x : ℝ ↦ x ^ (α - 1) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ Real.rpow_nonneg hx.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le hL.le,
    integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith : α - 1 + 1 ≠ 0),
    sub_zero, show α - 1 + 1 = α by ring]

/-- Combined AM–GM Gamma-ratio prefactor bound:
`2 ^ ((p + 1) / 2) * (Γ((k + p + 1) / 2) / Γ(k / 2)) ≤ √((2k + p) / 2) ^ (p + 1)`. -/
private lemma two_rpow_mul_gamma_ratio_le {k : ℕ} (hk : 1 ≤ k) (p : ℕ) :
    (2 : ℝ) ^ (((p : ℝ) + 1) / 2) *
        (Real.Gamma (((k : ℝ) + p + 1) / 2) / Real.Gamma ((k : ℝ) / 2)) ≤
      (Real.sqrt ((2 * (k : ℝ) + p) / 2)) ^ (p + 1) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  calc _ ≤ (2 : ℝ) ^ (((p : ℝ) + 1) / 2) * ((2 * (k : ℝ) + p) / 4) ^ (((p : ℝ) + 1) / 2) :=
        mul_le_mul_of_nonneg_left (gamma_ratio_le_rpow hk p) (by positivity)
    _ = ((2 * (k : ℝ) + p) / 2) ^ (((p : ℝ) + 1) / 2) := by
        rw [← Real.mul_rpow two_pos.le (by positivity)]; congr 1; ring
    _ = (Real.sqrt ((2 * (k : ℝ) + p) / 2)) ^ (p + 1) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; push_cast; ring

/-- Exact Householder lower-tail bound on `{W | wishartMinEigenvalue W ≤ ε}`
(`k ≥ 1`, `ε > 0`). -/
private lemma measure_minEigenvalue_le_le_exact {k p : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    nonsingularWishartMeasure ((k : ℝ) + p) (1 : Mat k) {W | wishartMinEigenvalue W ≤ ε} ≤
      ENNReal.ofReal ((2 : ℝ) ^ (((p : ℝ) + 1) / 2) * Real.Gamma (((k : ℝ) + p + 1) / 2) /
          (Real.Gamma ((k : ℝ) / 2) * ((p + 1).factorial : ℝ)) * ε ^ (((p : ℝ) + 1) / 2)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hcast : (((m + 1 : ℕ) : ℝ) + p) = (m : ℝ) + 1 + p := by push_cast; ring
  have hμ_eq : nonsingularWishartMeasure ((m : ℝ) + 1 + p) (1 : Mat (m + 1))
        {W | wishartMinEigenvalue W ≤ ε} =
      ∫⁻ W : Sym (m + 1), (Set.Iic ε).indicator (fun _ ↦ (1 : ℝ≥0∞)) (wishartMinEigenvalue W)
        ∂nonsingularWishartMeasure ((m : ℝ) + 1 + p) 1 := by
    rw [show {W : Sym (m + 1) | wishartMinEigenvalue W ≤ ε} =
        wishartMinEigenvalue ⁻¹' Set.Iic ε from rfl,
      ← lintegral_indicator_one (measurableSet_Iic.preimage (measurable_wishartMinEigenvalue _))]
    exact lintegral_congr fun W ↦ by by_cases h : wishartMinEigenvalue W ≤ ε <;> simp [h]
  rw [hcast, hμ_eq, lintegral_minEigenvalue_nonsingularWishartMeasure_eq
      (measurable_const.indicator measurableSet_Iic)]
  have : IsProbabilityMeasure (nonsingularWishartMeasure (((m : ℝ) + 1 + p) + 1) (1 : Mat m)) :=
    isProbabilityMeasure_nonsingularWishartMeasure Matrix.PosDef.one
      (by linarith [Nat.cast_nonneg (α := ℝ) p])
  have hinner_le : ∀ lam ∈ Set.Ioi (0 : ℝ),
      ∫⁻ B in {B : Sym m | ((B : Mat m) - lam • 1).PosDef},
        ENNReal.ofReal (((B : Mat m) - lam • 1).det / (B : Mat m).det)
        ∂(nonsingularWishartMeasure (((m : ℝ) + 1 + p) + 1) 1) ≤ 1 := fun lam (hlam : 0 < lam) ↦ by
    have hms : MeasurableSet {B : Sym m | ((B : Mat m) - lam • 1).PosDef} :=
      ((isOpen_posDefMatrix m).preimage (continuous_id.sub (continuous_const : Continuous fun _ ↦
        lam • (⟨1, Matrix.isHermitian_one⟩ : Sym m)))).measurableSet
    calc _ ≤ ∫⁻ _B in {B : Sym m | ((B : Mat m) - lam • 1).PosDef}, (1 : ℝ≥0∞)
            ∂(nonsingularWishartMeasure (((m : ℝ) + 1 + p) + 1) 1) := by
          refine setLIntegral_mono_ae' hms ?_
          filter_upwards [ae_posDef_nonsingularWishartMeasure _ _] with B hB hBlam
          have h1 := det_sub_smul_div_det_le_exp_neg_trace_inv hB hBlam
          have htr_nn : 0 ≤ (B : Mat m)⁻¹.trace := Finset.sum_nonneg fun _ _ ↦
            hB.inv.posSemidef.diag_nonneg
          exact (ENNReal.ofReal_le_ofReal (h1.trans (Real.exp_le_one_iff.mpr (by nlinarith))))
            |>.trans_eq ENNReal.ofReal_one
      _ ≤ 1 := by rw [setLIntegral_const, one_mul]; exact prob_le_one
  have hlam_bound : ∫⁻ lam in Set.Ioi (0 : ℝ),
        (Set.Iic ε).indicator (fun _ ↦ (1 : ℝ≥0∞)) lam *
          ENNReal.ofReal (lam ^ (((p : ℝ) - 1) / 2) * Real.exp (-lam / 2)) *
          ∫⁻ B in {B : Sym m | ((B : Mat m) - lam • 1).PosDef},
            ENNReal.ofReal (((B : Mat m) - lam • 1).det / (B : Mat m).det)
            ∂(nonsingularWishartMeasure (((m : ℝ) + 1 + p) + 1) 1) ≤
      ENNReal.ofReal (ε ^ (((p : ℝ) + 1) / 2) / (((p : ℝ) + 1) / 2)) := by
    calc _ ≤ ∫⁻ lam in Set.Ioi (0 : ℝ),
            (Set.Iic ε).indicator (fun lam ↦ ENNReal.ofReal (lam ^ (((p : ℝ) - 1) / 2))) lam := by
          refine setLIntegral_mono' measurableSet_Ioi fun lam hlam ↦ ?_
          have hlam0 : 0 < lam := hlam
          by_cases hle : lam ≤ ε
          · simp only [Set.indicator_of_mem (Set.mem_Iic.mpr hle), one_mul]
            calc _ ≤ ENNReal.ofReal (lam ^ (((p : ℝ) - 1) / 2) * Real.exp (-lam / 2)) * 1 := by
                  gcongr; exact hinner_le lam hlam
              _ ≤ ENNReal.ofReal (lam ^ (((p : ℝ) - 1) / 2)) := by
                  rw [mul_one]; exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right
                    (Real.rpow_nonneg hlam0.le _) (Real.exp_le_one_iff.mpr (by linarith)))
          · simp [Set.indicator_of_notMem (fun h ↦ hle (Set.mem_Iic.mp h))]
      _ = ∫⁻ lam in Set.Ioc (0 : ℝ) ε, ENNReal.ofReal (lam ^ (((p : ℝ) + 1) / 2 - 1)) := by
          rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
            show Set.Iic ε ∩ Set.Ioi (0 : ℝ) = Set.Ioc 0 ε by ext x; simp [and_comm]]
          exact setLIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by congr 2; ring
      _ = ∫⁻ lam in Set.Ioo (0 : ℝ) ε, ENNReal.ofReal (lam ^ (((p : ℝ) + 1) / 2 - 1)) :=
          setLIntegral_congr Ioo_ae_eq_Ioc.symm
      _ = ENNReal.ofReal (ε ^ (((p : ℝ) + 1) / 2) / (((p : ℝ) + 1) / 2)) :=
          lintegral_Ioo_rpow_eq hε (by positivity)
  calc _ ≤ ENNReal.ofReal (2 ^ (((p : ℝ) - 1) / 2) * Real.Gamma (((m + 1 + p : ℝ) + 1) / 2) /
            (Real.Gamma ((m + 1 : ℝ) / 2) * Real.Gamma ((p : ℝ) + 1))) *
          ENNReal.ofReal (ε ^ (((p : ℝ) + 1) / 2) / (((p : ℝ) + 1) / 2)) := by gcongr
    _ = ENNReal.ofReal ((2 : ℝ) ^ (((p : ℝ) + 1) / 2) *
          Real.Gamma (((m : ℝ) + 1 + p + 1) / 2) /
          (Real.Gamma (((m + 1 : ℕ) : ℝ) / 2) * ((p + 1).factorial : ℝ)) *
          ε ^ (((p : ℝ) + 1) / 2)) := by
        rw [← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (by positivity)
          (Real.Gamma_pos_of_pos (by positivity)).le) (mul_nonneg
          (Real.Gamma_pos_of_pos (by positivity)).le (Real.Gamma_pos_of_pos (by positivity)).le))]
        congr 1
        have hfac : ((p + 1).factorial : ℝ) = ((p : ℝ) + 1) * Real.Gamma ((p : ℝ) + 1) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Real.Gamma_nat_eq_factorial]; push_cast; ring
        have h2 : (2 : ℝ) ^ (((p : ℝ) + 1) / 2) = (2 : ℝ) ^ (((p : ℝ) - 1) / 2) * 2 := by
          rw [show ((p : ℝ) + 1) / 2 = ((p : ℝ) - 1) / 2 + 1 by ring, Real.rpow_add two_pos,
            Real.rpow_one]
        rw [show ((m + 1 : ℕ) : ℝ) / 2 = ((m : ℝ) + 1) / 2 by push_cast; ring, hfac, h2]
        field_simp [(Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (m + 1 : ℝ) / 2)).ne',
          (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (p : ℝ) + 1)).ne',
          show (p : ℝ) + 1 ≠ 0 by positivity]

/-- **Householder Gamma-factorial smallest-eigenvalue lower-tail bound.** For `k ≥ 1`, `p : ℕ`,
`ε > 0`, `P(λ_min(W) ≤ ε) ≤ 2^((p+1)/2) Γ((k+p+1)/2) / (Γ(k/2) (p+1)!) * ε^((p+1)/2)`. -/
theorem measureReal_minEigenvalue_le_nonsingularWishartMeasure_le_gamma {k p : ℕ} (hk : 1 ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    (nonsingularWishartMeasure ((k : ℝ) + p) (1 : Matrix (Fin k) (Fin k) ℝ)).real
        {W | wishartMinEigenvalue W ≤ ε} ≤
      (2 : ℝ) ^ (((p : ℝ) + 1) / 2) * Real.Gamma (((k : ℝ) + p + 1) / 2) /
        (Real.Gamma ((k : ℝ) / 2) * ((p + 1).factorial : ℝ)) * ε ^ (((p : ℝ) + 1) / 2) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (div_nonneg (mul_nonneg (by positivity)
    (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + p + 1) / 2)).le) (mul_nonneg
    (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (k : ℝ) / 2)).le (by positivity)))
    (by positivity)) (measure_minEigenvalue_le_le_exact (p := p) hk hε)

/-- **Chen–Dongarra smallest-eigenvalue lower-tail bound (Gamma-prefactor `ε` form).** For
`k ≥ 1`, `p : ℕ`, `ε > 0`, `P(λ_min(W) ≤ ε) ≤ (Γ(p + 2))⁻¹ * (√(k + p) * √ε) ^ (p + 1)`. -/
theorem measureReal_minEigenvalue_le_nonsingularWishartMeasure_le_rpow {k p : ℕ} (hk : 1 ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    (nonsingularWishartMeasure ((k : ℝ) + p) (1 : Matrix (Fin k) (Fin k) ℝ)).real
        {W | wishartMinEigenvalue W ≤ ε} ≤
      (Real.Gamma ((p : ℝ) + 2))⁻¹ * (Real.sqrt ((k : ℝ) + p) * Real.sqrt ε) ^ (p + 1) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have h2G : (2 : ℝ) ^ (((p : ℝ) + 1) / 2) *
        (Real.Gamma (((k : ℝ) + p + 1) / 2) / Real.Gamma ((k : ℝ) / 2)) ≤
      (Real.sqrt ((k : ℝ) + p)) ^ (p + 1) :=
    (two_rpow_mul_gamma_ratio_le hk p).trans (pow_le_pow_left₀ (by positivity)
      (Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) p])) _)
  have hfac : ((p + 1).factorial : ℝ) = Real.Gamma ((p : ℝ) + 2) := by
    rw [← Real.Gamma_nat_eq_factorial]; congr 1; push_cast; ring
  have hε_pow : ε ^ (((p : ℝ) + 1) / 2) = (Real.sqrt ε) ^ (p + 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]; congr 1; push_cast; ring
  refine (measureReal_minEigenvalue_le_nonsingularWishartMeasure_le_gamma hk hε).trans ?_
  rw [show (2 : ℝ) ^ (((p : ℝ) + 1) / 2) * Real.Gamma (((k : ℝ) + p + 1) / 2) /
        (Real.Gamma ((k : ℝ) / 2) * ((p + 1).factorial : ℝ)) * ε ^ (((p : ℝ) + 1) / 2) =
      (Real.Gamma ((p : ℝ) + 2))⁻¹ * (((2 : ℝ) ^ (((p : ℝ) + 1) / 2) *
        (Real.Gamma (((k : ℝ) + p + 1) / 2) / Real.Gamma ((k : ℝ) / 2))) *
        (Real.sqrt ε) ^ (p + 1)) by rw [hfac, hε_pow]; ring, mul_pow]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2G (by positivity))
    (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < (p : ℝ) + 2)).le)

/-- **Chen–Dongarra smallest-eigenvalue lower-tail bound (Gamma-prefactor `t` form).** For `k ≥ 1`,
`p : ℕ`, `t > 0`, `P(λ_min(W) ≤ (k + p) / t ^ 2) ≤ (Γ(p + 2))⁻¹ * ((k + p) / t) ^ (p + 1)`. -/
theorem measureReal_minEigenvalue_le_div_sq_nonsingularWishartMeasure {k p : ℕ} (hk : 1 ≤ k)
    {t : ℝ} (ht : 0 < t) :
    (nonsingularWishartMeasure ((k : ℝ) + p) (1 : Matrix (Fin k) (Fin k) ℝ)).real
        {W | wishartMinEigenvalue W ≤ ((k : ℝ) + p) / t ^ 2} ≤
      (Real.Gamma ((p : ℝ) + 2))⁻¹ * (((k : ℝ) + p) / t) ^ (p + 1) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hε : 0 < ((k : ℝ) + p) / t ^ 2 := by positivity
  refine (measureReal_minEigenvalue_le_nonsingularWishartMeasure_le_rpow hk hε).trans_eq ?_
  rw [Real.sqrt_div (by positivity), Real.sqrt_sq ht.le, ← mul_div_assoc,
    Real.mul_self_sqrt (by positivity)]

end Papers.arxiv_1302_4618

end
