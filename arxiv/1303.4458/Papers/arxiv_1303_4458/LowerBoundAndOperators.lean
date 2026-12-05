module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Afonso S. Bandeira, Yutong Chen, Dustin G.
   Mixon, "Phase retrieval from power spectra of masked signals", arXiv:1303.4458 (v1),
   https://arxiv.org/abs/1303.4458. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_1303_4458.MaskGraphSpectrum

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Information-Theoretic Logarithmic Lower Bound and Section 4 Operators

This module formalizes the sphere-packing lower bound
$|A| \ge \frac{\log M}{2 + \log(1/\varepsilon)}$ whenever $\mathrm{spg}(G(K, A)) > \varepsilon$
(`Theorem 11` / `\label{theorem.log is necessary}`) from Section 3 of `arXiv:1303.4458v1`,
together with the PhaseLift semidefinite feasibility predicate, noisy polarized edge weights,
Cheeger conductance, normalized graph Laplacian, and connection Laplacian from Section 4.

## Main declarations

- `card_ge_log_div_of_spectralGap_gt`: volume-packing lower bound
  $|A| \ge \frac{\log M}{2 + \log(1/\varepsilon)}$ (`Theorem 11`).
- `IsPhaseLiftFeasible`, `isPhaseLiftFeasible_outerProd_self`: PhaseLift SDP feasibility and
  exactness for $X = x x^*$.
- `noisyPolarizedWeight`, `noisyPolarizedWeight_zero_noise`, `cheegerConductance`,
  `normalizedGraphLaplacian`, `connectionLaplacian`: Section 4 operators for pruning and angular
  synchronization.

## Source correspondence

From `FourierMasks.tex` (`arXiv:1303.4458v1`):
- Section 3 (`\label{theorem.log is necessary}`, lines 504–562):
  `card_ge_log_div_of_spectralGap_gt`.
- Section 4 (`\section{Numerical simulations}`, lines 579–653):
  `IsPhaseLiftFeasible`, `isPhaseLiftFeasible_outerProd_self`, `noisyPolarizedWeight`,
  `noisyPolarizedWeight_zero_noise`, `cheegerConductance`, `normalizedGraphLaplacian`,
  `connectionLaplacian`.

## Formalization Notes

None.
-/

public section

open Finset Matrix
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace

namespace Papers.arxiv_1303_4458

/-! ### 3. Necessary Logarithmic Lower Bound (`Theorem 11`) -/

section LogarithmicLowerBound

private noncomputable def fourierSubmatrixEntry (M : ℕ) (A : Finset (ZMod M))
    (m : ZMod M) (a : A) : ℂ :=
  (1 / (Real.sqrt (A.card : ℝ) : ℂ)) *
    Complex.exp (2 * Real.pi * Complex.I * ((m.val * a.1.val : ℕ) : ℂ) / (M : ℂ))

private noncomputable def fourierSubmatrixCol (M : ℕ) (A : Finset (ZMod M))
    (m : ZMod M) : EuclideanSpace ℝ (A ⊕ A) :=
  WithLp.toLp 2 fun s : A ⊕ A ↦
    match s with
    | Sum.inl a => (fourierSubmatrixEntry M A m a).re
    | Sum.inr a => (fourierSubmatrixEntry M A m a).im

private lemma norm_sq_fourierSubmatrixEntry {M : ℕ} (A : Finset (ZMod M))
    (hA : A.Nonempty) (m : ZMod M) (a : A) :
    ‖fourierSubmatrixEntry M A m a‖ ^ 2 = 1 / (A.card : ℝ) := by
  have hA_pos : 0 < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hexp_norm :
      ‖Complex.exp (2 * Real.pi * Complex.I * ((m.val * a.1.val : ℕ) : ℂ) / (M : ℂ))‖ = 1 := by
    have harg : 2 * (↑Real.pi : ℂ) * Complex.I * ((m.val * a.1.val : ℕ) : ℂ) / (M : ℂ) =
        ((2 * Real.pi * ((m.val * a.1.val : ℕ) : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  simp only [fourierSubmatrixEntry, norm_mul, norm_div, norm_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), hexp_norm, mul_one, div_pow, one_pow,
    Real.sq_sqrt (le_of_lt hA_pos)]

private lemma norm_fourierSubmatrixCol {M : ℕ} (A : Finset (ZMod M))
    (hA : A.Nonempty) (m : ZMod M) :
    ‖fourierSubmatrixCol M A m‖ = 1 := by
  have hsq : ‖fourierSubmatrixCol M A m‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    have hpair : ∀ a : A,
        ‖fourierSubmatrixCol M A m (Sum.inl a)‖ ^ 2 +
          ‖fourierSubmatrixCol M A m (Sum.inr a)‖ ^ 2 =
          ‖fourierSubmatrixEntry M A m a‖ ^ 2 := fun a ↦ by
      simp only [fourierSubmatrixCol, Real.norm_eq_abs, sq_abs, Complex.sq_norm,
        Complex.normSq_apply]; ring
    simp_rw [hpair, norm_sq_fourierSubmatrixEntry A hA m, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul]
    have hA_ne : (A.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hA.card_pos).ne'
    field_simp [hA_ne]
  nlinarith [norm_nonneg (fourierSubmatrixCol M A m)]

private lemma dist_sq_fourierSubmatrixCol_ge {M : ℕ} [NeZero M] (A : Finset (ZMod M))
    (hA : A.Nonempty) {m m' : ZMod M} (hne : m ≠ m') :
    2 * (1 - (M : ℝ) / (A.card : ℝ) * fourierBias A) ≤
      dist (fourierSubmatrixCol M A m) (fourierSubmatrixCol M A m') ^ 2 := by
  have hA_pos : 0 < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  have hpair : ∀ a : A,
      ‖(fourierSubmatrixCol M A m - fourierSubmatrixCol M A m') (Sum.inl a)‖ ^ 2 +
        ‖(fourierSubmatrixCol M A m - fourierSubmatrixCol M A m') (Sum.inr a)‖ ^ 2 =
        ‖fourierSubmatrixEntry M A m a‖ ^ 2 + ‖fourierSubmatrixEntry M A m' a‖ ^ 2 -
          2 * (fourierSubmatrixEntry M A m a *
            starRingEnd ℂ (fourierSubmatrixEntry M A m' a)).re := fun a ↦ by
    simp only [WithLp.ofLp_sub, Pi.sub_apply, fourierSubmatrixCol, Real.norm_eq_abs, sq_abs,
      Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  simp_rw [hpair, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    norm_sq_fourierSubmatrixEntry A hA, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    nsmul_eq_mul, ← Finset.mul_sum, ← Complex.re_sum]
  have h1 : (A.card : ℝ) * (1 / (A.card : ℝ)) = 1 := by field_simp [hA_pos.ne']
  have hcross : ∑ a : A,
      fourierSubmatrixEntry M A m a * starRingEnd ℂ (fourierSubmatrixEntry M A m' a) =
      Complex.ofReal ((M : ℝ) / (A.card : ℝ)) * dftStar (indicatorVec A) (m' - m) := by
    simp only [fourierSubmatrixEntry, dftStar_def, map_mul, map_div₀, map_one, Complex.conj_ofReal]
    have hsumA : ∑ x : ZMod M, indicatorVec A x *
        Complex.exp (-2 * Real.pi * Complex.I *
          (((m' - m).val * x.val : ℕ) : ℂ) / (M : ℂ)) =
        ∑ a : A, Complex.exp (-2 * Real.pi * Complex.I *
          (((m' - m).val * a.1.val : ℕ) : ℂ) / (M : ℂ)) := by
      rw [← Finset.sum_subset (Finset.subset_univ A)]
      · have h1' : ∑ x ∈ A, indicatorVec A x *
            Complex.exp (-2 * Real.pi * Complex.I *
              (((m' - m).val * x.val : ℕ) : ℂ) / (M : ℂ)) =
            ∑ x ∈ A, Complex.exp (-2 * Real.pi * Complex.I *
              (((m' - m).val * x.val : ℕ) : ℂ) / (M : ℂ)) :=
          Finset.sum_congr rfl fun x hx ↦ by simp [indicatorVec_of_mem hx]
        rw [h1', ← Finset.sum_coe_sort A
          (fun x ↦ Complex.exp (-2 * Real.pi * Complex.I *
            (((m' - m).val * x.val : ℕ) : ℂ) / (M : ℂ)))]
      · intro x _ hnx; simp [indicatorVec_of_notMem hnx]
    rw [hsumA]
    have hscale :
        Complex.ofReal ((M : ℝ) / (A.card : ℝ)) * ((1 / (M : ℂ)) *
          ∑ a : A, Complex.exp (-2 * Real.pi * Complex.I *
            (((m' - m).val * a.1.val : ℕ) : ℂ) / (M : ℂ))) =
          ∑ a : A, (1 / ((A.card : ℝ) : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I *
              (((m' - m).val * a.1.val : ℕ) : ℂ) / (M : ℂ)) := by
      rw [← Finset.mul_sum, ← mul_assoc]; congr 1; push_cast; field_simp [hMne, hA_pos.ne']
    rw [hscale]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Complex.exp_conj]
    have hconj : starRingEnd ℂ (2 * (↑Real.pi : ℂ) * Complex.I *
        ((m'.val * a.1.val : ℕ) : ℂ) / (M : ℂ)) =
        -(2 * (↑Real.pi : ℂ) * Complex.I * ((m'.val * a.1.val : ℕ) : ℂ) / (M : ℂ)) := by
      simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]
      ring
    rw [hconj]
    have hph := cexp_fourier_phase_sub a.1 m' (m' - m); rw [sub_sub_self] at hph
    have hsqrt_sq : ((Real.sqrt (A.card : ℝ) : ℂ)) * ((Real.sqrt (A.card : ℝ) : ℂ)) =
        ((A.card : ℝ) : ℂ) := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hA_pos)]
    have hneg : Complex.exp (2 * (↑Real.pi : ℂ) * Complex.I *
        ((a.1.val * m'.val : ℕ) : ℂ) / (M : ℂ)) *
        Complex.exp (-(2 * (↑Real.pi : ℂ) * Complex.I *
          ((m'.val * a.1.val : ℕ) : ℂ) / (M : ℂ))) = 1 := by
      rw [← Complex.exp_add]
      have hz : 2 * (↑Real.pi : ℂ) * Complex.I * ((a.1.val * m'.val : ℕ) : ℂ) / (M : ℂ) +
          -(2 * (↑Real.pi : ℂ) * Complex.I * ((m'.val * a.1.val : ℕ) : ℂ) / (M : ℂ)) = 0 := by
        push_cast; ring
      rw [hz, Complex.exp_zero]
    have hcomm_m : ((m.val * a.1.val : ℕ) : ℂ) = ((a.1.val * m.val : ℕ) : ℂ) := by
      push_cast; ring
    have hcomm_d : ((a.1.val * (m' - m).val : ℕ) : ℂ) = (((m' - m).val * a.1.val : ℕ) : ℂ) := by
      push_cast; ring
    calc (1 / (Real.sqrt (A.card : ℝ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((m.val * a.1.val : ℕ) : ℂ) / (M : ℂ)) *
          ((1 / (Real.sqrt (A.card : ℝ) : ℂ)) *
            Complex.exp (-(2 * Real.pi * Complex.I * ((m'.val * a.1.val : ℕ) : ℂ) / (M : ℂ))))
        = (1 / ((A.card : ℝ) : ℂ)) *
            (Complex.exp (-2 * Real.pi * Complex.I *
              ((a.1.val * (m' - m).val : ℕ) : ℂ) / (M : ℂ)) *
              (Complex.exp (2 * Real.pi * Complex.I *
                ((a.1.val * m'.val : ℕ) : ℂ) / (M : ℂ)) *
                Complex.exp (-(2 * Real.pi * Complex.I *
                  ((m'.val * a.1.val : ℕ) : ℂ) / (M : ℂ))))) := by
            rw [← hsqrt_sq, hcomm_m, hph]; ring
      _ = (1 / ((A.card : ℝ) : ℂ)) *
            Complex.exp (-2 * Real.pi * Complex.I *
              (((m' - m).val * a.1.val : ℕ) : ℂ) / (M : ℂ)) := by
            rw [hneg, mul_one, hcomm_d]
  rw [h1, hcross, Complex.re_ofReal_mul]
  have hre_le : (dftStar (indicatorVec A) (m' - m)).re ≤ fourierBias A :=
    le_trans (Complex.re_le_norm _) (norm_dftStar_le_fourierBias A (sub_ne_zero.mpr (Ne.symm hne)))
  have hratio_nonneg : 0 ≤ (M : ℝ) / (A.card : ℝ) := div_nonneg (le_of_lt hM_pos) (le_of_lt hA_pos)
  nlinarith

private lemma two_mul_log_sqrt_two_div_add_one_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    2 * Real.log (Real.sqrt (2 / ε) + 1) ≤ 2 + Real.log (1 / ε) := by
  have hsqrt_pos : 0 < Real.sqrt (2 / ε) + 1 := by positivity
  have hsq_pos : 0 < (Real.sqrt (2 / ε) + 1) ^ 2 := sq_pos_of_pos hsqrt_pos
  have hlog1 : 2 * Real.log (Real.sqrt (2 / ε) + 1) =
      Real.log ((Real.sqrt (2 / ε) + 1) ^ 2) := by rw [Real.log_pow]; ring
  have hlog2 : 2 + Real.log (1 / ε) = Real.log (Real.exp 2 / ε) := by
    rw [Real.log_div (Real.exp_ne_zero 2) hε0.ne', Real.log_exp, one_div, Real.log_inv]; ring
  rw [hlog1, hlog2]; refine Real.log_le_log hsq_pos ?_; rw [le_div_iff₀ hε0]
  have h2div : Real.sqrt (2 / ε) * Real.sqrt ε = Real.sqrt 2 := by
    rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hε0.ne']
  have hsqε : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt (le_of_lt hε0)
  have hsqrt_mul : (Real.sqrt (2 / ε) + 1) ^ 2 * ε = (Real.sqrt 2 + Real.sqrt ε) ^ 2 := by
    calc (Real.sqrt (2 / ε) + 1) ^ 2 * ε
        = (Real.sqrt (2 / ε) + 1) * (Real.sqrt (2 / ε) + 1) * (Real.sqrt ε * Real.sqrt ε) := by
            rw [sq, hsqε]
      _ = (Real.sqrt (2 / ε) * Real.sqrt ε + Real.sqrt ε) ^ 2 := by ring
      _ = (Real.sqrt 2 + Real.sqrt ε) ^ 2 := by rw [h2div]
  rw [hsqrt_mul]
  have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsqrtε : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hε1
  have hexp1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have hsum4 := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      one_pow] at hsum4; linarith
  have hexp2 : (25 / 4 : ℝ) ≤ Real.exp 2 := by
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
    rw [h2]; nlinarith
  have hsum_le : Real.sqrt 2 + Real.sqrt ε ≤ 5 / 2 := by linarith
  have hsum_nonneg : 0 ≤ Real.sqrt 2 + Real.sqrt ε := by positivity
  nlinarith

/-- **Theorem 11**: if the mask graph $G(K, A)$ on $\mathrm{Fin}\,K \times \mathbb{Z}_M$ has
spectral gap $\mathrm{spg}(G(K, A)) > \varepsilon > 0$, then
$|A| \ge \frac{\log M}{2 + \log(1/\varepsilon)}$. -/
theorem card_ge_log_div_of_spectralGap_gt {K M : ℕ} (hK : 1 ≤ K) [NeZero M] (hKM : 1 < K * M)
    (A : Finset (ZMod M)) (h0 : (0 : ZMod M) ∉ A)
    (hsym : ∀ a ∈ A, -a ∈ A) [DecidableRel (maskGraph K M A h0 hsym).Adj]
    {ε : ℝ} (hε0 : 0 < ε) (hspg : ε < spectralGap (maskGraph K M A h0 hsym) (K * A.card)) :
    Real.log (M : ℝ) / (2 + Real.log (1 / ε)) ≤ (A.card : ℝ) := by
  have hA : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hA0; have hd0 : K * A.card = 0 := by simp [hA0]
    rw [hd0, spectralGap_zero] at hspg; linarith
  have : Nonempty A := hA.to_subtype
  have hspg_eq := spectralGap_maskGraph hK hKM A hA h0 hsym
  have hspg_le1 := spectralGap_maskGraph_le_one hK hKM A hA h0 hsym
  have hε1 : ε ≤ 1 := le_of_lt (lt_of_lt_of_le hspg hspg_le1)
  have hcoh : 1 - (M : ℝ) / (A.card : ℝ) * fourierBias A > ε := by linarith
  let δ : ℝ := Real.sqrt (2 * ε)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (mul_pos zero_lt_two hε0)
  have hδ_sq : δ ^ 2 = 2 * ε := Real.sq_sqrt (mul_nonneg zero_le_two (le_of_lt hε0))
  let r : ℝ := δ / 2
  have hr_pos : 0 < r := half_pos hδ_pos
  let w : ZMod M → EuclideanSpace ℝ (A ⊕ A) := fourierSubmatrixCol M A
  have hdist_ge : ∀ m m' : ZMod M, m ≠ m' → δ ≤ dist (w m) (w m') := by
    intro m m' hne; have hsq := dist_sq_fourierSubmatrixCol_ge A hA hne
    have h2ε : δ ^ 2 ≤ dist (w m) (w m') ^ 2 := by linarith
    nlinarith [dist_nonneg (x := w m) (y := w m')]
  have hdisj :
      Set.PairwiseDisjoint (Finset.univ : Finset (ZMod M)) fun m ↦ Metric.ball (w m) r := by
    intro m _ m' _ hne; rw [Function.onFun, Set.disjoint_left]; intro x hx hx'
    rw [Metric.mem_ball] at hx hx'
    have htri := dist_triangle_right (w m) (w m') x
    rw [dist_comm (w m) x, dist_comm (w m') x] at htri
    have hle := hdist_ge m m' hne; linarith [show r + r = δ by ring]
  have hsub : (⋃ m ∈ (Finset.univ : Finset (ZMod M)), Metric.ball (w m) r) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (A ⊕ A)) (1 + r) := by
    intro x hx; simp only [Finset.mem_univ, Set.mem_iUnion, exists_true_left, Metric.mem_ball,
      dist_zero_right] at hx ⊢
    obtain ⟨m, hm⟩ := hx
    have htri : ‖x‖ ≤ ‖x - w m‖ + ‖w m‖ := by
      simpa [sub_add_cancel] using norm_add_le (x - w m) (w m)
    rw [← dist_eq_norm, norm_fourierSubmatrixCol A hA m] at htri; linarith
  have hvol_le : ∑ m : ZMod M, MeasureTheory.volume (Metric.ball (w m) r) ≤
      MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (A ⊕ A)) (1 + r)) := by
    rw [← MeasureTheory.measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)]
    exact MeasureTheory.measure_mono hsub
  have hvol_m : ∀ m : ZMod M, MeasureTheory.volume (Metric.ball (w m) r) =
      ENNReal.ofReal r ^ Fintype.card (A ⊕ A) *
        ENNReal.ofReal (√Real.pi ^ Fintype.card (A ⊕ A) /
          Real.Gamma ((Fintype.card (A ⊕ A) : ℝ) / 2 + 1)) := fun m ↦
    EuclideanSpace.volume_ball (A ⊕ A) (w m) r
  rw [Finset.sum_congr rfl (fun m _ ↦ hvol_m m),
    EuclideanSpace.volume_ball (A ⊕ A) (0 : EuclideanSpace ℝ (A ⊕ A)) (1 + r),
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hvol_le
  have hcard_dim : Fintype.card (A ⊕ A) = 2 * A.card := by
    simp only [Fintype.card_sum, Fintype.card_coe, two_mul]
  rw [hcard_dim] at hvol_le
  let c₀ : ℝ := √Real.pi ^ (2 * A.card) / Real.Gamma ((2 * A.card : ℝ) / 2 + 1)
  have hc₀_pos : 0 < c₀ := div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) _)
    (Real.Gamma_pos_of_pos (by positivity))
  have hvol_real : (M : ℝ) * r ^ (2 * A.card) ≤ (1 + r) ^ (2 * A.card) := by
    have h1 : ENNReal.ofReal ((M : ℝ) * r ^ (2 * A.card) * c₀) ≤
        ENNReal.ofReal ((1 + r) ^ (2 * A.card) * c₀) := by
      rw [ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg M) (pow_nonneg (le_of_lt hr_pos) _)),
        ENNReal.ofReal_mul (Nat.cast_nonneg M), ENNReal.ofReal_natCast,
        ENNReal.ofReal_pow (le_of_lt hr_pos),
        ENNReal.ofReal_mul (pow_nonneg (by linarith) _), ENNReal.ofReal_pow (by linarith)]
      push_cast at hvol_le
      simpa only [c₀, mul_assoc] using hvol_le
    have h2 : (M : ℝ) * r ^ (2 * A.card) * c₀ ≤ (1 + r) ^ (2 * A.card) * c₀ :=
      (ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (pow_nonneg (by linarith) _) (le_of_lt hc₀_pos))).mp h1
    exact le_of_mul_le_mul_right h2 hc₀_pos
  have hM_le_pow : (M : ℝ) ≤ (Real.sqrt (2 / ε) + 1) ^ (2 * A.card) := by
    have hr_pow_pos : 0 < r ^ (2 * A.card) := pow_pos hr_pos _
    rw [← le_div_iff₀ hr_pow_pos] at hvol_real
    have hdiv_eq : (1 + r) ^ (2 * A.card) / r ^ (2 * A.card) =
        (Real.sqrt (2 / ε) + 1) ^ (2 * A.card) := by
      rw [← div_pow]; congr 1
      have h2divδ : 2 / δ = Real.sqrt (2 / ε) := by
        have hsq1 : (2 / δ) ^ 2 = 2 / ε := by rw [div_pow, hδ_sq]; field_simp [hε0.ne']
        have hsq2 : Real.sqrt (2 / ε) ^ 2 = 2 / ε := Real.sq_sqrt (by positivity)
        nlinarith [div_nonneg zero_le_two (le_of_lt hδ_pos), Real.sqrt_nonneg (2 / ε)]
      calc (1 + r) / r = 2 / δ + 1 := by dsimp only [r]; field_simp [hδ_pos.ne']
        _ = Real.sqrt (2 / ε) + 1 := by rw [h2divδ]
    rwa [hdiv_eq] at hvol_real
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hlog_le : Real.log (M : ℝ) ≤
      (A.card : ℝ) * (2 * Real.log (Real.sqrt (2 / ε) + 1)) := by
    have h1 := Real.log_le_log hM_pos hM_le_pow
    rw [Real.log_pow] at h1; push_cast at h1; linarith
  have hdenom_pos : 0 < 2 + Real.log (1 / ε) := by
    have hlog_nonneg : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (one_le_one_div hε0 hε1); linarith
  rw [div_le_iff₀ hdenom_pos]
  calc Real.log (M : ℝ)
      ≤ (A.card : ℝ) * (2 * Real.log (Real.sqrt (2 / ε) + 1)) := hlog_le
    _ ≤ (A.card : ℝ) * (2 + Real.log (1 / ε)) :=
          mul_le_mul_of_nonneg_left (two_mul_log_sqrt_two_div_add_one_le hε0 hε1)
            (Nat.cast_nonneg A.card)

end LogarithmicLowerBound

/-! ### 4. Section 4 Mathematical Definitions -/

section NumericalSimulationOperators

/-- Feasibility predicate for the PhaseLift semidefinite program (`Section 4`):
a matrix $X \in \mathbb{C}^{\mathbb{Z}_M \times \mathbb{Z}_M}$ is positive semidefinite and
satisfies $\mathrm{Tr}((\varphi_i \varphi_i^*) X) = b_i$ for every measurement index $i$. -/
def IsPhaseLiftFeasible {ι : Type*} {M : ℕ} [NeZero M]
    (φ : ι → ZMod M → ℂ) (b : ι → ℝ) (X : Matrix (ZMod M) (ZMod M) ℂ) : Prop :=
  X.PosSemidef ∧
    ∀ i : ι,
      Matrix.trace
        (Matrix.of (fun m₁ m₂ : ZMod M ↦ φ i m₁ * starRingEnd ℂ (φ i m₂)) * X) = (b i : ℂ)

/-- Definitional equation for `IsPhaseLiftFeasible`. -/
theorem isPhaseLiftFeasible_def {ι : Type*} {M : ℕ} [NeZero M]
    (φ : ι → ZMod M → ℂ) (b : ι → ℝ) (X : Matrix (ZMod M) (ZMod M) ℂ) :
    IsPhaseLiftFeasible φ b X =
      (X.PosSemidef ∧
        ∀ i : ι,
          Matrix.trace
            (Matrix.of (fun m₁ m₂ : ZMod M ↦ φ i m₁ * starRingEnd ℂ (φ i m₂)) * X) =
            (b i : ℂ)) := by
  rw [IsPhaseLiftFeasible]

/-- For any signal $x \in \mathbb{C}^{\mathbb{Z}_M}$ and measurement family
$\{\varphi_i\}_{i \in \iota}$, the rank-one outer product $X = x x^*$ is PhaseLift-feasible
for noiseless intensity measurements $b_i = |\langle x, \varphi_i \rangle|^2$, with trace
$\mathrm{Tr}(X) = \sum_{m' \in \mathbb{Z}_M} \|x(m')\|^2$. -/
theorem isPhaseLiftFeasible_outerProd_self {ι : Type*} {M : ℕ} [NeZero M]
    (x : ZMod M → ℂ) (φ : ι → ZMod M → ℂ) :
    IsPhaseLiftFeasible φ (fun i ↦ ‖signalInner x (φ i)‖ ^ 2)
      (Matrix.of fun m₁ m₂ : ZMod M ↦ x m₁ * starRingEnd ℂ (x m₂)) ∧
      Matrix.trace (Matrix.of fun m₁ m₂ : ZMod M ↦ x m₁ * starRingEnd ℂ (x m₂)) =
        ∑ m' : ZMod M, Complex.ofReal (‖x m'‖ ^ 2) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hvec : (Matrix.of fun m₁ m₂ : ZMod M ↦ x m₁ * starRingEnd ℂ (x m₂)) =
        Matrix.vecMulVec x (star x) := by ext m₁ m₂; rfl
    rw [hvec]; exact Matrix.posSemidef_vecMulVec_self_star x
  · intro i; dsimp only; rw [Complex.ofReal_pow]; exact (normSq_signalInner_eq_trace x (φ i)).symm
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The noisy polarized edge weight
$w_{ij} = \frac{1}{3} \sum_{r=0}^2 \omega^r (|\langle x, \varphi_i + \omega^r \varphi_j \rangle|^2
+ \varepsilon_{ijr})$ from Section 4 (`Algorithm 1` setup). -/
noncomputable def noisyPolarizedWeight {M : ℕ} [NeZero M]
    (x φi φj : ZMod M → ℂ) (noise : Fin 3 → ℝ) : ℂ :=
  (1 / 3 : ℂ) * ∑ r : Fin 3,
    omega3 ^ (r : ℕ) *
      (((‖signalInner x (φi + omega3 ^ (r : ℕ) • φj)‖ ^ 2 + noise r : ℝ)) : ℂ)

/-- Definitional equation for `noisyPolarizedWeight`. -/
theorem noisyPolarizedWeight_def {M : ℕ} [NeZero M]
    (x φi φj : ZMod M → ℂ) (noise : Fin 3 → ℝ) :
    noisyPolarizedWeight x φi φj noise =
      (1 / 3 : ℂ) * ∑ r : Fin 3,
        omega3 ^ (r : ℕ) *
          (((‖signalInner x (φi + omega3 ^ (r : ℕ) • φj)‖ ^ 2 + noise r : ℝ)) : ℂ) := by
  rw [noisyPolarizedWeight]

/-- When the edge measurement noise vanishes (`noise = 0`), `noisyPolarizedWeight` recovers
the exact Hermitian cross-term $\overline{\langle x, \varphi_i \rangle} \langle x, \varphi_j
\rangle$ (`Eq. (1)`). -/
theorem noisyPolarizedWeight_zero_noise {M : ℕ} [NeZero M]
    (x φi φj : ZMod M → ℂ) :
    noisyPolarizedWeight x φi φj 0 =
      starRingEnd ℂ (signalInner x φi) * signalInner x φj := by
  rw [noisyPolarizedWeight_def]
  set a : ℂ := signalInner x φi
  set b : ℂ := signalInner x φj
  have hterm : ∀ r : Fin 3,
      omega3 ^ (r : ℕ) *
        (((‖signalInner x (φi + omega3 ^ (r : ℕ) • φj)‖ ^ 2 + (0 : Fin 3 → ℝ) r : ℝ)) : ℂ) =
        omega3 ^ (r : ℕ) * (a * starRingEnd ℂ a + b * starRingEnd ℂ b) +
          (omega3 ^ 2) ^ (r : ℕ) * (a * starRingEnd ℂ b) +
          (starRingEnd ℂ a * b) := by
    intro r
    have hlin : signalInner x (φi + omega3 ^ (r : ℕ) • φj) =
        a + (starRingEnd ℂ omega3) ^ (r : ℕ) * b := by
      rw [signalInner_add_right, signalInner_smul_right, map_pow]
    have hnorm : ((‖signalInner x (φi + omega3 ^ (r : ℕ) • φj)‖ ^ 2 : ℝ) : ℂ) =
        signalInner x (φi + omega3 ^ (r : ℕ) • φj) *
          starRingEnd ℂ (signalInner x (φi + omega3 ^ (r : ℕ) • φj)) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    set u : ℂ := omega3 ^ (r : ℕ)
    set v : ℂ := (starRingEnd ℂ omega3) ^ (r : ℕ)
    have hunit : u * v = 1 := by
      dsimp only [u, v]; rw [← mul_pow, star_omega3, ← pow_succ', omega3_cube, one_pow]
    have hsq : u ^ 2 = (omega3 ^ 2) ^ (r : ℕ) := by
      dsimp only [u]; rw [← pow_mul, mul_comm (r : ℕ) 2, pow_mul]
    rw [Pi.zero_apply, add_zero, hnorm, hlin]; simp only [map_add, map_mul]
    have hv_conj : starRingEnd ℂ ((starRingEnd ℂ omega3) ^ (r : ℕ)) = u := by
      rw [map_pow, starRingEnd_self_apply]
    rw [hv_conj]
    change u * ((a + v * b) * (starRingEnd ℂ a + u * starRingEnd ℂ b)) =
      u * (a * starRingEnd ℂ a + b * starRingEnd ℂ b) +
        (omega3 ^ 2) ^ (r : ℕ) * (a * starRingEnd ℂ b) + (starRingEnd ℂ a * b)
    calc u * ((a + v * b) * (starRingEnd ℂ a + u * starRingEnd ℂ b))
        = u * (a * starRingEnd ℂ a) + u * (u * v) * (b * starRingEnd ℂ b) +
            (u ^ 2) * (a * starRingEnd ℂ b) + (u * v) * (starRingEnd ℂ a * b) := by ring
      _ = u * (a * starRingEnd ℂ a + b * starRingEnd ℂ b) +
            (omega3 ^ 2) ^ (r : ℕ) * (a * starRingEnd ℂ b) + (starRingEnd ℂ a * b) := by
            rw [hunit, hsq]; ring
  rw [Finset.sum_congr rfl (fun r _ ↦ hterm r), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  have hsum1 : omega3 ^ 0 + omega3 ^ 1 + omega3 ^ 2 = 0 := by
    simpa [pow_zero, pow_one] using one_add_omega3_add_omega3_sq
  have hsum2 : (omega3 ^ 2) ^ 0 + (omega3 ^ 2) ^ 1 + (omega3 ^ 2) ^ 2 = 0 := by
    have h4 : (omega3 ^ 2) ^ 2 = omega3 := by
      calc (omega3 ^ 2) ^ 2 = omega3 ^ 3 * omega3 := by ring
        _ = omega3 := by rw [omega3_cube, one_mul]
    rw [pow_zero, pow_one, h4]; linear_combination one_add_omega3_add_omega3_sq
  rw [hsum1, hsum2, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp only [zero_mul, add_zero, zero_add, Nat.cast_ofNat, nsmul_eq_mul]; ring

/-- The Cheeger conductance
$h(S) = \frac{|E(S, S^{\mathrm{c}})|}{\min\{\sum_{v \in S} \deg(v), \sum_{v \in S^{\mathrm{c}}}
\deg(v)\}}$ of a vertex subset $S \subseteq V$ in a finite simple graph $G$ (`Algorithm 2`). -/
noncomputable def cheegerConductance {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℝ :=
  ((Finset.univ.filter fun p : V × V ↦ p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2).card : ℝ) /
    min (∑ v ∈ S, (G.degree v : ℝ)) (∑ v ∈ Finset.univ \ S, (G.degree v : ℝ))

/-- Definitional equation for `cheegerConductance`. -/
theorem cheegerConductance_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    cheegerConductance G S =
      ((Finset.univ.filter fun p : V × V ↦ p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2).card : ℝ) /
        min (∑ v ∈ S, (G.degree v : ℝ)) (∑ v ∈ Finset.univ \ S, (G.degree v : ℝ)) := by
  rw [cheegerConductance]

/-- The normalized graph Laplacian $L = I - D^{-1/2} A D^{-1/2}$ of a finite simple graph $G$,
where $D$ is the diagonal matrix of vertex degrees and $A$ is the adjacency matrix
(`Algorithm 2`). -/
noncomputable def normalizedGraphLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  1 -
    (Matrix.diagonal fun v : V ↦ (G.degree v : ℝ) ^ (-((1 : ℝ) / 2))) *
      G.adjMatrix ℝ *
      (Matrix.diagonal fun v : V ↦ (G.degree v : ℝ) ^ (-((1 : ℝ) / 2)))

/-- Definitional equation for `normalizedGraphLaplacian`. -/
theorem normalizedGraphLaplacian_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    normalizedGraphLaplacian G =
      1 -
        (Matrix.diagonal fun v : V ↦ (G.degree v : ℝ) ^ (-((1 : ℝ) / 2))) *
          G.adjMatrix ℝ *
          (Matrix.diagonal fun v : V ↦ (G.degree v : ℝ) ^ (-((1 : ℝ) / 2))) := by
  rw [normalizedGraphLaplacian]

/-- The connection Laplacian $L_1 = I - D^{-1/2} A_1 D^{-1/2}$ for angular synchronization on a
finite simple graph $G$ with complex edge weights $W$, where $(A_1)_{uv} = W_{uv} / |W_{uv}|$
for adjacent vertices $\{u, v\} \in E(G)$ and $0$ otherwise (`Algorithm 3`). -/
noncomputable def connectionLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : Matrix V V ℂ) : Matrix V V ℂ :=
  1 -
    (Matrix.diagonal fun v : V ↦ Complex.ofReal ((G.degree v : ℝ) ^ (-((1 : ℝ) / 2)))) *
      (Matrix.of fun u v : V ↦ if G.Adj u v then W u v / (‖W u v‖ : ℂ) else 0) *
      (Matrix.diagonal fun v : V ↦ Complex.ofReal ((G.degree v : ℝ) ^ (-((1 : ℝ) / 2))))

/-- Definitional equation for `connectionLaplacian`. -/
theorem connectionLaplacian_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : Matrix V V ℂ) :
    connectionLaplacian G W =
      1 -
        (Matrix.diagonal fun v : V ↦ Complex.ofReal ((G.degree v : ℝ) ^ (-((1 : ℝ) / 2)))) *
          (Matrix.of fun u v : V ↦ if G.Adj u v then W u v / (‖W u v‖ : ℂ) else 0) *
          (Matrix.diagonal fun v : V ↦ Complex.ofReal ((G.degree v : ℝ) ^ (-((1 : ℝ) / 2)))) := by
  rw [connectionLaplacian]

end NumericalSimulationOperators

end Papers.arxiv_1303_4458
