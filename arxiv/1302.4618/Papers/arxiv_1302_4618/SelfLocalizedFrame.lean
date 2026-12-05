module

public import Papers.arxiv_1302_4618.WorstCaseStability

import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Self-Localized Finite Frame Example

Formalization of the self-localized finite frame example (`arXiv:1302.4618`, Section 3.1,
L1104–1130):

- The unit-norm real frame `Papers.«arxiv-1302.4618».selfLocalizedFrame` in `ℝ^{2K}` formed by
  stacking normalized real and imaginary parts of the first `K = M / 2` rows of the
  `(2P) × (2P)` discrete Fourier transform matrix (`Papers.«arxiv-1302.4618».selfLocalizedDFTCol`).
- Exact `(M / 2)`-term Dirichlet kernel identity and decay bound
  `Papers.«arxiv-1302.4618».selfLocalized_dft_inner_sq_eq`.
- Upper bound `σ² ≤ 4 * (2 * P) / (2 * K)²` on any strong complement property constant `σ` of
  `selfLocalizedFrame K P`
  (`Papers.«arxiv-1302.4618».sq_le_of_isStrongComplementProperty_selfLocalizedFrame`).

## Main declarations

* `Papers.«arxiv-1302.4618».selfLocalizedFrame`,
  `Papers.«arxiv-1302.4618».selfLocalizedFrame_def`,
  `Papers.«arxiv-1302.4618».selfLocalizedFrame_apply_castAdd`,
  `Papers.«arxiv-1302.4618».selfLocalizedFrame_apply_natAdd`,
  `Papers.«arxiv-1302.4618».norm_selfLocalizedFrame`,
  `Papers.«arxiv-1302.4618».sq_le_of_isStrongComplementProperty_selfLocalizedFrame`.
* `Papers.«arxiv-1302.4618».selfLocalizedDFTCol`,
  `Papers.«arxiv-1302.4618».selfLocalizedDFTCol_def`,
  `Papers.«arxiv-1302.4618».selfLocalizedDFTCol_apply`,
  `Papers.«arxiv-1302.4618».selfLocalized_dft_sum_counterexample`,
  `Papers.«arxiv-1302.4618».selfLocalized_dft_inner_sq_eq`.

## Source correspondence

* `stability_acha_2013_10_11_mixon.tex` (Section 3.1, L1104–1130):
  - Self-localized frame `Φ` and unit norms: `selfLocalizedFrame`, `norm_selfLocalizedFrame`.
  - Complex DFT submatrix columns `f_n` and Dirichlet kernel bound:
    `selfLocalizedDFTCol`, `selfLocalized_dft_inner_sq_eq`.
  - Strong complement bound `‖Φ_S^* u‖² / ‖u‖² ≤ 4N / M²`:
    `sq_le_of_isStrongComplementProperty_selfLocalizedFrame`.

## Formalization notes

* `stability_acha_2013_10_11_mixon.tex` (Section 3.1, L1117–1118):
  In the self-localized finite frame example, `M = 2 * K` and `N = 2 * P` are even and
  `F = {f_n}` is defined (L1104) as the `(M / 2) × N = K × (2 * P)` submatrix obtained from the
  first `M / 2` rows of the `N × N` DFT matrix. However, L1117–1118 writes `|⟨f_n, f_{n'}⟩|²`
  with an `M`-term sum `∑_{m=0}^{M-1}` and numerator `sin²(Mπ(n - n')/N)` instead of the
  `(M / 2)`-term sum `∑_{m=0}^{M/2-1}` and numerator `sin²((M / 2)π(n - n')/N)`.
  - Counterexample (`selfLocalized_dft_sum_counterexample`): for `K = 1`, `P = 2` (`M = 2`,
    `N = 4`, `n = 1`, `n' = 0`), the true squared inner product is `|⟨f_1, f_0⟩|² = 1`, whereas
    the `M`-term sum and `sin²(Mπ(n - n')/N) / sin²(π(n - n')/N)` expressions both evaluate to
    `2 ≠ 1`.
  - Repaired statement (`selfLocalized_dft_inner_sq_eq`): for all `1 ≤ K`, `1 ≤ P`, and
    `n ≠ n'`, `‖⟪selfLocalizedDFTCol K P n, selfLocalizedDFTCol K P n'⟫_ℂ‖²` equals
    `sin²(Kπ(n - n')/(2P)) / sin²(π(n - n')/(2P)) ≤ 1 / sin²(π(n - n')/(2P))`, so the
    subsequent `1 / sin²(π(n - n')/N)` bound in L1119 and the final `4N / M²` bound remain valid.
-/

public section

noncomputable section

open scoped InnerProductSpace RealInnerProductSpace Matrix Topology

namespace Papers.arxiv_1302_4618

/-! ### Self-Localized Finite Frame Example -/

section SelfLocalizedFrame

/-- Self-localized finite frame `Φ : Fin (2 * P) → ℝ^{2K}` formed by stacking normalized real
and imaginary parts `√(1/K) cos(2πmn/(2P))` and `√(1/K) sin(2πmn/(2P))` (`m : Fin K`) of the
first `K` rows of the `(2P) × (2P)` DFT matrix. -/
def selfLocalizedFrame (K P : ℕ) (n : Fin (2 * P)) : EuclideanSpace ℝ (Fin (2 * K)) :=
  WithLp.toLp 2 fun k : Fin (2 * K) ↦
    if (k : ℕ) < K then
      Real.sqrt (1 / (K : ℝ)) * Real.cos (2 * Real.pi * (k : ℝ) * (n : ℝ) / (2 * P : ℝ))
    else
      Real.sqrt (1 / (K : ℝ)) *
        Real.sin (2 * Real.pi * (((k : ℕ) - K : ℕ) : ℝ) * (n : ℝ) / (2 * P : ℝ))

/-- Definitional unfolding of `selfLocalizedFrame`. -/
theorem selfLocalizedFrame_def (K P : ℕ) (n : Fin (2 * P)) :
    selfLocalizedFrame K P n =
      WithLp.toLp 2 fun k : Fin (2 * K) ↦
        if (k : ℕ) < K then
          Real.sqrt (1 / (K : ℝ)) * Real.cos (2 * Real.pi * (k : ℝ) * (n : ℝ) / (2 * P : ℝ))
        else
          Real.sqrt (1 / (K : ℝ)) *
            Real.sin (2 * Real.pi * (((k : ℕ) - K : ℕ) : ℝ) * (n : ℝ) / (2 * P : ℝ)) := by
  rfl

@[simp, grind =]
theorem selfLocalizedFrame_apply_castAdd (K P : ℕ) (n : Fin (2 * P)) (m : Fin K) :
    selfLocalizedFrame K P n (Fin.cast (two_mul K).symm (Fin.castAdd K m)) =
      Real.sqrt (1 / (K : ℝ)) * Real.cos (2 * Real.pi * (m : ℝ) * (n : ℝ) / (2 * P : ℝ)) := by
  rw [selfLocalizedFrame_def]
  change (if ((m : ℕ) < K) then _ else _) = _
  simp [m.isLt]

@[simp, grind =]
theorem selfLocalizedFrame_apply_natAdd (K P : ℕ) (n : Fin (2 * P)) (m : Fin K) :
    selfLocalizedFrame K P n (Fin.cast (two_mul K).symm (Fin.natAdd K m)) =
      Real.sqrt (1 / (K : ℝ)) * Real.sin (2 * Real.pi * (m : ℝ) * (n : ℝ) / (2 * P : ℝ)) := by
  rw [selfLocalizedFrame_def]
  change (if (K + (m : ℕ) < K) then _ else _) = _
  have hnot : ¬ (K + (m : ℕ) < K) := by omega
  simp [hnot]

/-- Every vector of `selfLocalizedFrame K P` has unit Euclidean norm whenever `1 ≤ K` and
`1 ≤ P`. -/
theorem norm_selfLocalizedFrame {K P : ℕ} (hK : 1 ≤ K) (hP : 1 ≤ P) (n : Fin (2 * P)) :
    ‖selfLocalizedFrame K P n‖ = 1 := by
  cases P with
  | zero => exact absurd hP (by decide)
  | succ p =>
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
    have heq :
        ∑ k : Fin (2 * K), ‖selfLocalizedFrame K (p + 1) n k‖ ^ 2 =
          ∑ j : Fin (K + K),
            ‖selfLocalizedFrame K (p + 1) n (Fin.cast (two_mul K).symm j)‖ ^ 2 :=
      (Fintype.sum_equiv (finCongr (two_mul K)) _ _ fun _ ↦ rfl)
    rw [heq, Fin.sum_univ_add]
    simp only [selfLocalizedFrame_apply_castAdd, selfLocalizedFrame_apply_natAdd,
      Real.norm_eq_abs, sq_abs, ← Finset.sum_add_distrib]
    have hsum :
        ∑ m : Fin K,
            ((Real.sqrt (1 / (K : ℝ)) *
                Real.cos (2 * Real.pi * (m : ℝ) * (n : ℝ) / (2 * (p + 1 : ℕ) : ℝ))) ^ 2 +
              (Real.sqrt (1 / (K : ℝ)) *
                Real.sin (2 * Real.pi * (m : ℝ) * (n : ℝ) / (2 * (p + 1 : ℕ) : ℝ))) ^ 2) =
          ∑ _m : Fin K, (1 / (K : ℝ)) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one,
        Real.sq_sqrt (by positivity)]
    rw [hsum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hKpos : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hKpos]

private lemma selfLocalizedFrame_eq_realImagStack (K P : ℕ) (n : Fin (2 * P)) :
    selfLocalizedFrame K P n =
      realImagStack K (WithLp.toLp 2 fun m : Fin K ↦
        (Real.sqrt (1 / (K : ℝ)) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (n : ℂ) / (2 * P : ℂ))) := by
  have heq : ∀ j : Fin (K + K),
      selfLocalizedFrame K P n (Fin.cast (two_mul K).symm j) =
        realImagStack K (WithLp.toLp 2 fun m : Fin K ↦
          (Real.sqrt (1 / (K : ℝ)) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (n : ℂ) / (2 * P : ℂ)))
          (Fin.cast (two_mul K).symm j) := fun j ↦ by
    refine Fin.addCases (fun m ↦ ?_) (fun m ↦ ?_) j
    · rw [selfLocalizedFrame_apply_castAdd, realImagStack_apply_castAdd]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      congr 1
      have harg : (2 * Real.pi * Complex.I * (m : ℂ) * (n : ℂ) / (2 * P : ℂ)) =
          ((2 * Real.pi * (m : ℝ) * (n : ℝ) / (2 * P : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.exp_mul_I, Complex.add_re, Complex.mul_re,
        Complex.cos_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
      ring
    · rw [selfLocalizedFrame_apply_natAdd, realImagStack_apply_natAdd]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      congr 1
      have harg : (2 * Real.pi * Complex.I * (m : ℂ) * (n : ℂ) / (2 * P : ℂ)) =
          ((2 * Real.pi * (m : ℝ) * (n : ℝ) / (2 * P : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg, Complex.exp_mul_I, Complex.add_im, Complex.mul_im,
        Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.I_re, Complex.I_im]
      ring
  ext k
  simpa using heq (Fin.cast (two_mul K) k)

private lemma norm_exp_mul_I_sub_one (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (θ / 2)| := by
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
    rw [Complex.exp_mul_I, ← Complex.normSq_eq_norm_sq]
    have hre : (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I - 1).re =
        Real.cos θ - 1 := by
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    have him : (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I - 1).im =
        Real.sin θ := by
      simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    rw [Complex.normSq_apply, hre, him]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (θ / 2)
      have hcs : Real.cos (θ / 2) ^ 2 = 1 - Real.sin (θ / 2) ^ 2 := by
        linarith [Real.cos_sq_add_sin_sq (θ / 2)]
      rw [show 2 * (θ / 2) = θ by ring, hcs] at h2
      linarith
    have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have h2 := Real.sin_two_mul (θ / 2)
      rwa [show 2 * (θ / 2) = θ by ring] at h2
    rw [hcos, hsin, mul_pow, sq_abs]
    have hcs := Real.cos_sq_add_sin_sq (θ / 2)
    linear_combination 4 * Real.sin (θ / 2) ^ 2 * hcs
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

private lemma half_le_sin_sq_of_mem_Icc {x : ℝ}
    (hx1 : Real.pi / 4 ≤ x) (hx2 : x ≤ 3 * Real.pi / 4) :
    (1 / 2 : ℝ) ≤ Real.sin x ^ 2 := by
  have hsin : Real.sqrt 2 / 2 ≤ Real.sin x := by
    rcases le_total x (Real.pi / 2) with hx | hx
    · rw [← Real.sin_pi_div_four]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos]) hx hx1
    · rw [← Real.sin_pi_sub, ← Real.sin_pi_div_four]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos]) (by linarith) (by linarith)
  have hsq : (Real.sqrt 2 / 2) ^ 2 ≤ Real.sin x ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsin 2
  rwa [div_pow, Real.sq_sqrt zero_le_two, show (2 : ℝ) ^ 2 = 4 by norm_num,
    show (2 / 4 : ℝ) = 1 / 2 by norm_num] at hsq

private lemma inner_selfLocalizedFrame_sq_le {K P : ℕ} (hK : 1 ≤ K) (hP : 1 ≤ P)
    (n n' : Fin (2 * P))
    (hsin_pos :
      (1 / 2 : ℝ) ≤ Real.sin (Real.pi * ((n' : ℝ) - (n : ℝ)) / (2 * P : ℝ)) ^ 2) :
    ⟪selfLocalizedFrame K P n, selfLocalizedFrame K P n'⟫_ℝ ^ 2 ≤ 2 / (K : ℝ) ^ 2 := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hPpos : (0 : ℝ) < P := Nat.cast_pos.mpr (by omega)
  let fn : Fin (2 * P) → EuclideanSpace ℂ (Fin K) := fun j ↦
    WithLp.toLp 2 fun m : Fin K ↦
      (Real.sqrt (1 / (K : ℝ)) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j : ℂ) / (2 * P : ℂ))
  rw [selfLocalizedFrame_eq_realImagStack K P n, selfLocalizedFrame_eq_realImagStack K P n',
    inner_realImagStack]
  have hinner_sq : (Complex.re ⟪fn n, fn n'⟫_ℂ) ^ 2 ≤ ‖⟪fn n, fn n'⟫_ℂ‖ ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm ⟪fn n, fn n'⟫_ℂ) 2
  let θ : ℝ := 2 * Real.pi * ((n' : ℝ) - (n : ℝ)) / (2 * P : ℝ)
  let z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hinner_eq : ‖⟪fn n, fn n'⟫_ℂ‖ =
      (1 / (K : ℝ)) * ‖∑ m : Fin K, z ^ (m : ℕ)‖ := by
    have hsum : ⟪fn n, fn n'⟫_ℂ = ((1 / (K : ℝ) : ℝ) : ℂ) * ∑ m : Fin K, z ^ (m : ℕ) := by
      simp only [fn, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Pi.star_apply, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hconj : starRingEnd ℂ (2 * Real.pi * Complex.I * (m : ℂ) * (n : ℂ) / (2 * P : ℂ)) =
          -(2 * Real.pi * Complex.I * (m : ℂ) * (n : ℂ) / (2 * P : ℂ)) := by
        simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal]
        ring
      rw [hconj, ← Complex.exp_nat_mul]
      have hmul : (Real.sqrt (1 / (K : ℝ)) : ℂ) * (Real.sqrt (1 / (K : ℝ)) : ℂ) =
          ((1 / (K : ℝ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      calc
        ((Real.sqrt (1 / (K : ℝ)) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
            (n' : ℂ) / (2 * P : ℂ))) *
          (Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (n : ℂ) / (2 * P : ℂ))) *
            (Real.sqrt (1 / (K : ℝ)) : ℂ))
          = ((Real.sqrt (1 / (K : ℝ)) : ℂ) * (Real.sqrt (1 / (K : ℝ)) : ℂ)) *
              (Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (n : ℂ) / (2 * P : ℂ))) *
              Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (n' : ℂ) / (2 * P : ℂ))) := by
              ring
        _ = ((1 / (K : ℝ) : ℝ) : ℂ) * Complex.exp ((m : ℕ) * ((θ : ℂ) * Complex.I)) := by
            rw [hmul, ← Complex.exp_add]
            congr 2
            simp only [θ]
            push_cast
            ring
    rw [hsum, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hgeom : ‖∑ m : Fin K, z ^ (m : ℕ)‖ * ‖z - 1‖ = ‖z ^ K - 1‖ := by
    rw [Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ z ^ m), ← norm_mul, geom_sum_mul]
  have hz1 : ‖z - 1‖ = 2 * |Real.sin (θ / 2)| := norm_exp_mul_I_sub_one θ
  have hzK : ‖z ^ K - 1‖ ≤ 2 := by
    have hzk_eq : z ^ K = Complex.exp ((((K : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
      dsimp [z]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hzk_eq, norm_exp_mul_I_sub_one]
    have hsin1 : |Real.sin ((K : ℝ) * θ / 2)| ≤ 1 := Real.abs_sin_le_one _
    linarith
  have hθ2 : θ / 2 = Real.pi * ((n' : ℝ) - (n : ℝ)) / (2 * P : ℝ) := by
    dsimp [θ]
    ring
  have hsin_mul : ‖∑ m : Fin K, z ^ (m : ℕ)‖ * |Real.sin (θ / 2)| ≤ 1 := by
    have h1 : ‖∑ m : Fin K, z ^ (m : ℕ)‖ * (2 * |Real.sin (θ / 2)|) ≤ 2 := by
      rw [← hz1, hgeom]
      exact hzK
    linarith
  have hsin_sq_le : ‖∑ m : Fin K, z ^ (m : ℕ)‖ ^ 2 ≤ 2 := by
    have hsin_half : (1 / 2 : ℝ) ≤ |Real.sin (θ / 2)| ^ 2 := by
      rw [sq_abs, hθ2]
      exact hsin_pos
    have hmul_sq : ‖∑ m : Fin K, z ^ (m : ℕ)‖ ^ 2 * |Real.sin (θ / 2)| ^ 2 ≤ 1 := by
      rw [← mul_pow]
      have h1 := pow_le_pow_left₀ (by positivity) hsin_mul 2
      simpa using h1
    nlinarith [sq_nonneg ‖∑ m : Fin K, z ^ (m : ℕ)‖]
  calc
    (Complex.re ⟪fn n, fn n'⟫_ℂ) ^ 2 ≤ ‖⟪fn n, fn n'⟫_ℂ‖ ^ 2 := hinner_sq
    _ = (1 / (K : ℝ)) ^ 2 * ‖∑ m : Fin K, z ^ (m : ℕ)‖ ^ 2 := by rw [hinner_eq, mul_pow]
    _ ≤ (1 / (K : ℝ)) ^ 2 * 2 :=
      mul_le_mul_of_nonneg_left hsin_sq_le (sq_nonneg _)
    _ = 2 / (K : ℝ) ^ 2 := by ring

private lemma wishartMinEigenvalue_subframeGramSym_le_quad {M N : ℕ} (hM : 1 ≤ M)
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) (S : Finset (Fin N))
    (u : EuclideanSpace ℝ (Fin M)) (hu : ‖u‖ = 1) :
    TauCeti.Probability.wishartMinEigenvalue (subframeGramSym Φ S) ≤
      ∑ n ∈ S, ⟪Φ n, u⟫_ℝ ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  have hray := TauCeti.Probability.wishartMinEigenvalue_mul_dotProduct_le
    (subframeGramSym Φ S) u.ofLp
  have hunit : dotProduct u.ofLp u.ofLp = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq] at hu
    simpa [dotProduct, sq] using hu
  rwa [hunit, mul_one, dotProduct_subframeGramSym_mulVec] at hray

/-- In the self-localized finite frame example `selfLocalizedFrame K P` (with `1 ≤ K`, `1 ≤ P`,
`M = 2 * K`, and `N = 2 * P`), any `σ` for which the frame satisfies the `σ`-strong complement
property satisfies `σ² ≤ 4 * (2 * P) / (2 * K)²`. -/
theorem sq_le_of_isStrongComplementProperty_selfLocalizedFrame {K P : ℕ}
    (hK : 1 ≤ K) (hP : 1 ≤ P) {σ : ℝ}
    (hσ : IsStrongComplementProperty σ (selfLocalizedFrame K P)) :
    σ ^ 2 ≤ 4 * (2 * P : ℝ) / (2 * K : ℝ) ^ 2 := by
  let Φ := selfLocalizedFrame K P
  let S : Finset (Fin (2 * P)) :=
    Finset.univ.filter fun n ↦ P ≤ 2 * (n : ℕ) ∧ 2 * (n : ℕ) < 3 * P
  let a : ℕ := (P + 1) / 2
  have ha_le : a + P ≤ 2 * P := by omega
  have hS_map : S.map Fin.valEmbedding = Finset.Ico a (a + P) := by
    ext k
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico, S]
    constructor
    · rintro ⟨n, hn, rfl⟩
      omega
    · intro hk
      refine ⟨⟨k, lt_of_lt_of_le hk.2 ha_le⟩, ?_, rfl⟩
      dsimp
      omega
  have hS_card : S.card = P := by
    rw [← Finset.card_map Fin.valEmbedding, hS_map, Nat.card_Ico, Nat.add_sub_cancel_left]
  have hSc_card : Sᶜ.card = P := by
    have hsum := Finset.card_add_card_compl S
    simp only [Fintype.card_fin, hS_card] at hsum
    omega
  let n₀ : Fin (2 * P) := ⟨0, by omega⟩
  let nP : Fin (2 * P) := ⟨P, by omega⟩
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hPpos : (0 : ℝ) < P := Nat.cast_pos.mpr (by omega)
  have hS_lam :
      TauCeti.Probability.wishartMinEigenvalue (subframeGramSym Φ S) ≤
        4 * (2 * P : ℝ) / (2 * K : ℝ) ^ 2 := by
    have hray := wishartMinEigenvalue_subframeGramSym_le_quad (by omega : 1 ≤ 2 * K) Φ S
      (Φ n₀) (norm_selfLocalizedFrame hK hP n₀)
    have hterm : ∀ n ∈ S, ⟪Φ n, Φ n₀⟫_ℝ ^ 2 ≤ 2 / (K : ℝ) ^ 2 := fun n hn ↦ by
      have hmem := (Finset.mem_filter.mp hn).2
      have hsin : (1 / 2 : ℝ) ≤
          Real.sin (Real.pi * ((n₀ : ℝ) - (n : ℝ)) / (2 * P : ℝ)) ^ 2 := by
        have harg : Real.pi * ((n₀ : ℝ) - (n : ℝ)) / (2 * P : ℝ) =
            -(Real.pi * (n : ℝ) / (2 * P : ℝ)) := by
          simp [n₀]
          ring
        rw [harg, Real.sin_neg, neg_sq]
        refine half_le_sin_sq_of_mem_Icc ?_ ?_
        · rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 : (P : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hmem.1
          nlinarith [Real.pi_pos]
        · rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h2 : 2 * (n : ℝ) ≤ 3 * (P : ℝ) := by exact_mod_cast hmem.2.le
          nlinarith [Real.pi_pos]
      exact inner_selfLocalizedFrame_sq_le hK hP n n₀ hsin
    calc
      TauCeti.Probability.wishartMinEigenvalue (subframeGramSym Φ S)
        ≤ ∑ n ∈ S, ⟪Φ n, Φ n₀⟫_ℝ ^ 2 := hray
      _ ≤ ∑ _n ∈ S, (2 / (K : ℝ) ^ 2) := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * (2 / (K : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (P : ℝ) * (2 / (K : ℝ) ^ 2) := by rw [hS_card]
      _ = 4 * (2 * P : ℝ) / (2 * K : ℝ) ^ 2 := by ring
  have hSc_lam :
      TauCeti.Probability.wishartMinEigenvalue (subframeGramSym Φ Sᶜ) ≤
        4 * (2 * P : ℝ) / (2 * K : ℝ) ^ 2 := by
    have hray := wishartMinEigenvalue_subframeGramSym_le_quad (by omega : 1 ≤ 2 * K) Φ Sᶜ
      (Φ nP) (norm_selfLocalizedFrame hK hP nP)
    have hterm : ∀ n ∈ Sᶜ, ⟪Φ n, Φ nP⟫_ℝ ^ 2 ≤ 2 / (K : ℝ) ^ 2 := fun n hn ↦ by
      have hnot : ¬ (P ≤ 2 * (n : ℕ) ∧ 2 * (n : ℕ) < 3 * P) := by
        simpa [S, Finset.mem_compl, Finset.mem_filter] using hn
      have hsin : (1 / 2 : ℝ) ≤
          Real.sin (Real.pi * ((nP : ℝ) - (n : ℝ)) / (2 * P : ℝ)) ^ 2 := by
        rcases lt_or_ge (2 * (n : ℕ)) P with hlt | hge
        · refine half_le_sin_sq_of_mem_Icc ?_ ?_
          · rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have h1 : 2 * (n : ℝ) ≤ (P : ℝ) := by exact_mod_cast hlt.le
            simp only [nP]
            nlinarith [Real.pi_pos]
          · rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
            simp only [nP]
            nlinarith [Real.pi_pos]
        · have h3P : 3 * P ≤ 2 * (n : ℕ) := by omega
          have harg : Real.pi * ((nP : ℝ) - (n : ℝ)) / (2 * P : ℝ) =
              -(Real.pi * ((n : ℝ) - (nP : ℝ)) / (2 * P : ℝ)) := by ring
          rw [harg, Real.sin_neg, neg_sq]
          refine half_le_sin_sq_of_mem_Icc ?_ ?_
          · rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have h1 : 3 * (P : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast h3P
            simp only [nP]
            nlinarith [Real.pi_pos]
          · rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have h2 : (n : ℝ) ≤ 2 * (P : ℝ) := by exact_mod_cast n.isLt.le
            simp only [nP]
            nlinarith [Real.pi_pos]
      exact inner_selfLocalizedFrame_sq_le hK hP n nP hsin
    calc
      TauCeti.Probability.wishartMinEigenvalue (subframeGramSym Φ Sᶜ)
        ≤ ∑ n ∈ Sᶜ, ⟪Φ n, Φ nP⟫_ℝ ^ 2 := hray
      _ ≤ ∑ _n ∈ Sᶜ, (2 / (K : ℝ) ^ 2) := Finset.sum_le_sum hterm
      _ = (Sᶜ.card : ℝ) * (2 / (K : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (P : ℝ) * (2 / (K : ℝ) ^ 2) := by rw [hSc_card]
      _ = 4 * (2 * P : ℝ) / (2 * K : ℝ) ^ 2 := by ring
  rw [isStrongComplementProperty_def] at hσ
  exact (hσ S).trans (max_le hS_lam hSc_lam)

end SelfLocalizedFrame

/-! ### Complex DFT Submatrix Columns and Dirichlet Kernel Erratum -/

section SelfLocalizedDFTErratum

/-- The `n`-th column `f_n ∈ ℂ^K` of the `(M / 2) × N = K × (2 * P)` DFT submatrix formed by
taking the first `K = M / 2` rows of the `(2 * P) × (2 * P)` DFT matrix. -/
def selfLocalizedDFTCol (K P : ℕ) (n : Fin (2 * P)) : EuclideanSpace ℂ (Fin K) :=
  WithLp.toLp 2 fun m : Fin K ↦
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (n : ℂ) / (2 * P : ℂ))

/-- Definitional unfolding of `selfLocalizedDFTCol`. -/
theorem selfLocalizedDFTCol_def (K P : ℕ) (n : Fin (2 * P)) :
    selfLocalizedDFTCol K P n =
      WithLp.toLp 2 fun m : Fin K ↦
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (n : ℂ) / (2 * P : ℂ)) := by
  rfl

/-- Coordinate evaluation of `selfLocalizedDFTCol`. -/
@[simp, grind =]
theorem selfLocalizedDFTCol_apply (K P : ℕ) (n : Fin (2 * P)) (m : Fin K) :
    selfLocalizedDFTCol K P n m =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (n : ℂ) / (2 * P : ℂ)) := by
  rfl

/-- Erratum counterexample for `stability_acha_2013_10_11_mixon.tex` (L1117–1118): at `K = 1`,
`P = 2` (`M = 2`, `N = 4`, `n = 1`, `n' = 0`), `|⟪f_1, f_0⟫|² = 1`, whereas the `M`-term sum
and `sin²(Mπ(n - n')/N) / sin²(π(n - n')/N)` expressions both evaluate to `2 ≠ 1`. -/
theorem selfLocalized_dft_sum_counterexample :
    ‖⟪selfLocalizedDFTCol 1 2 ⟨1, by omega⟩,
        selfLocalizedDFTCol 1 2 ⟨0, by omega⟩⟫_ℂ‖ ^ 2 = 1 ∧
      ‖∑ m : Fin 2,
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((1 : ℂ) - 0) / 4)‖ ^ 2 = 2 ∧
      Real.sin (2 * Real.pi * (1 - 0) / 4) ^ 2 /
          Real.sin (Real.pi * (1 - 0) / 4) ^ 2 = 2 ∧
      ‖⟪selfLocalizedDFTCol 1 2 ⟨1, by omega⟩,
          selfLocalizedDFTCol 1 2 ⟨0, by omega⟩⟫_ℂ‖ ^ 2 ≠
        ‖∑ m : Fin 2,
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((1 : ℂ) - 0) / 4)‖ ^ 2 ∧
      ‖⟪selfLocalizedDFTCol 1 2 ⟨1, by omega⟩,
          selfLocalizedDFTCol 1 2 ⟨0, by omega⟩⟫_ℂ‖ ^ 2 ≠
        Real.sin (2 * Real.pi * (1 - 0) / 4) ^ 2 /
          Real.sin (Real.pi * (1 - 0) / 4) ^ 2 := by
  have htrue :
      ‖⟪selfLocalizedDFTCol 1 2 ⟨1, by omega⟩,
          selfLocalizedDFTCol 1 2 ⟨0, by omega⟩⟫_ℂ‖ ^ 2 = 1 := by
    have hinner :
        ⟪selfLocalizedDFTCol 1 2 ⟨1, by omega⟩,
            selfLocalizedDFTCol 1 2 ⟨0, by omega⟩⟫_ℂ = 1 := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rw [hinner, norm_one, one_pow]
  have hsum :
      ‖∑ m : Fin 2,
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((1 : ℂ) - 0) / 4)‖ ^ 2 = 2 := by
    rw [Fin.sum_univ_two]
    have h0 :
        Complex.exp (2 * Real.pi * Complex.I * ((0 : Fin 2) : ℂ) * ((1 : ℂ) - 0) / 4) = 1 := by
      simp
    have h1 :
        Complex.exp (2 * Real.pi * Complex.I * ((1 : Fin 2) : ℂ) * ((1 : ℂ) - 0) / 4) =
          Complex.I := by
      have harg :
          2 * Real.pi * Complex.I * ((1 : Fin 2) : ℂ) * ((1 : ℂ) - 0) / 4 =
            ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
        simp
        ring
      rw [harg, Complex.exp_mul_I]
      simp
    rw [h0, h1, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    norm_num
  have hsin :
      Real.sin (2 * Real.pi * (1 - 0) / 4) ^ 2 /
          Real.sin (Real.pi * (1 - 0) / 4) ^ 2 = 2 := by
    have harg1 : 2 * Real.pi * (1 - 0 : ℝ) / 4 = Real.pi / 2 := by ring
    have harg2 : Real.pi * (1 - 0 : ℝ) / 4 = Real.pi / 4 := by ring
    rw [harg1, harg2, Real.sin_pi_div_two, Real.sin_pi_div_four, one_pow, div_pow,
      Real.sq_sqrt zero_le_two]
    norm_num
  refine ⟨htrue, hsum, hsin, ?_, ?_⟩
  · rw [htrue, hsum]
    norm_num
  · rw [htrue, hsin]
    norm_num

/-- Repaired `(M / 2)`-term Dirichlet kernel identity for `selfLocalizedDFTCol`: for `1 ≤ K`,
`1 ≤ P`, and distinct `n n' : Fin (2 * P)`,
`‖⟪f_n, f_{n'}⟫‖² = sin²(Kπ(n - n')/(2P)) / sin²(π(n - n')/(2P)) ≤ 1 / sin²(π(n - n')/(2P))`. -/
theorem selfLocalized_dft_inner_sq_eq {K P : ℕ} (hK : 1 ≤ K) (hP : 1 ≤ P)
    (n n' : Fin (2 * P)) (hnn : n ≠ n') :
    ‖⟪selfLocalizedDFTCol K P n, selfLocalizedDFTCol K P n'⟫_ℂ‖ ^ 2 =
        Real.sin ((K : ℝ) * Real.pi * ((n : ℝ) - (n' : ℝ)) / (2 * P : ℝ)) ^ 2 /
          Real.sin (Real.pi * ((n : ℝ) - (n' : ℝ)) / (2 * P : ℝ)) ^ 2 ∧
      ‖⟪selfLocalizedDFTCol K P n, selfLocalizedDFTCol K P n'⟫_ℂ‖ ^ 2 ≤
        1 / Real.sin (Real.pi * ((n : ℝ) - (n' : ℝ)) / (2 * P : ℝ)) ^ 2 := by
  cases K with
  | zero => exact absurd hK (by decide)
  | succ k =>
    have hPpos : (0 : ℝ) < P := Nat.cast_pos.mpr (by omega)
    let α : ℝ := Real.pi * ((n : ℝ) - (n' : ℝ)) / (2 * P : ℝ)
    let θ : ℝ := 2 * Real.pi * ((n' : ℝ) - (n : ℝ)) / (2 * P : ℝ)
    let z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hinner : ⟪selfLocalizedDFTCol (k + 1) P n, selfLocalizedDFTCol (k + 1) P n'⟫_ℂ =
        ∑ m : Fin (k + 1), z ^ (m : ℕ) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
        selfLocalizedDFTCol_apply, Complex.star_def, ← Complex.exp_conj]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hconj :
          starRingEnd ℂ (2 * Real.pi * Complex.I * (m : ℂ) * (n : ℂ) / (2 * P : ℂ)) =
            -(2 * Real.pi * Complex.I * (m : ℂ) * (n : ℂ) / (2 * P : ℂ)) := by
        simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal]
        ring
      rw [hconj, ← Complex.exp_add]
      dsimp only [z]
      rw [← Complex.exp_nat_mul]
      congr 1
      simp only [θ]
      push_cast
      ring
    have hgeom : ‖∑ m : Fin (k + 1), z ^ (m : ℕ)‖ * ‖z - 1‖ = ‖z ^ (k + 1) - 1‖ := by
      rw [Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ z ^ m), ← norm_mul, geom_sum_mul]
    have hz1 : ‖z - 1‖ = 2 * |Real.sin α| := by
      have hθ2 : θ / 2 = -α := by
        dsimp [θ, α]
        ring
      rw [norm_exp_mul_I_sub_one θ, hθ2, Real.sin_neg, abs_neg]
    have hzK : ‖z ^ (k + 1) - 1‖ = 2 * |Real.sin (((k + 1 : ℕ) : ℝ) * α)| := by
      have hzk_eq :
          z ^ (k + 1) = Complex.exp (((((k + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
        dsimp [z]
        rw [← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      have hKθ2 : ((k + 1 : ℕ) : ℝ) * θ / 2 = -(((k + 1 : ℕ) : ℝ) * α) := by
        dsimp [θ, α]
        ring
      rw [hzk_eq, norm_exp_mul_I_sub_one, hKθ2, Real.sin_neg, abs_neg]
    have hsin_ne : Real.sin α ≠ 0 := by
      have hval_ne : (n : ℕ) ≠ (n' : ℕ) := fun h ↦ hnn (Fin.ext h)
      rcases lt_or_gt_of_ne hval_ne with hlt | hlt
      · have hpos : 0 < -α := by
          dsimp [α]
          have hsub : (0 : ℝ) < (n' : ℝ) - (n : ℝ) := by
            have : (n : ℝ) < (n' : ℝ) := by exact_mod_cast hlt
            linarith
          have hnum : 0 < Real.pi * ((n' : ℝ) - (n : ℝ)) := mul_pos Real.pi_pos hsub
          have hneg : -α = Real.pi * ((n' : ℝ) - (n : ℝ)) / (2 * P : ℝ) := by ring
          rw [hneg]
          exact div_pos hnum (by positivity)
        have hlt_pi : -α < Real.pi := by
          have hsub : (n' : ℝ) - (n : ℝ) < 2 * P := by
            have hn' : (n' : ℝ) < 2 * P := by exact_mod_cast n'.isLt
            have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
            linarith
          have hneg : -α = Real.pi * ((n' : ℝ) - (n : ℝ)) / (2 * P : ℝ) := by
            dsimp [α]
            ring
          rw [hneg, div_lt_iff₀ (by positivity)]
          nlinarith [Real.pi_pos]
        have hsin_pos : 0 < Real.sin (-α) := Real.sin_pos_of_pos_of_lt_pi hpos hlt_pi
        rw [Real.sin_neg] at hsin_pos
        linarith
      · have hpos : 0 < α := by
          dsimp [α]
          have hsub : (0 : ℝ) < (n : ℝ) - (n' : ℝ) := by
            have : (n' : ℝ) < (n : ℝ) := by exact_mod_cast hlt
            linarith
          exact div_pos (mul_pos Real.pi_pos hsub) (by positivity)
        have hlt_pi : α < Real.pi := by
          dsimp [α]
          have hsub : (n : ℝ) - (n' : ℝ) < 2 * P := by
            have hn : (n : ℝ) < 2 * P := by exact_mod_cast n.isLt
            have hn'0 : (0 : ℝ) ≤ (n' : ℝ) := Nat.cast_nonneg _
            linarith
          rw [div_lt_iff₀ (by positivity)]
          nlinarith [Real.pi_pos]
        exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt_pi).ne'
    have hsin_sq_pos : 0 < Real.sin α ^ 2 := sq_pos_of_ne_zero hsin_ne
    have hsq_mul : ‖∑ m : Fin (k + 1), z ^ (m : ℕ)‖ ^ 2 * Real.sin α ^ 2 =
        Real.sin (((k + 1 : ℕ) : ℝ) * α) ^ 2 := by
      have hmul : ‖∑ m : Fin (k + 1), z ^ (m : ℕ)‖ * (2 * |Real.sin α|) =
          2 * |Real.sin (((k + 1 : ℕ) : ℝ) * α)| := by
        rw [← hz1, ← hzK, hgeom]
      have hmul_abs : ‖∑ m : Fin (k + 1), z ^ (m : ℕ)‖ * |Real.sin α| =
          |Real.sin (((k + 1 : ℕ) : ℝ) * α)| := by
        linarith
      have hsq := congrArg (fun t : ℝ ↦ t ^ 2) hmul_abs
      simpa [mul_pow, sq_abs] using hsq
    have heq : ‖⟪selfLocalizedDFTCol (k + 1) P n, selfLocalizedDFTCol (k + 1) P n'⟫_ℂ‖ ^ 2 =
        Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * ((n : ℝ) - (n' : ℝ)) / (2 * P : ℝ)) ^ 2 /
          Real.sin (Real.pi * ((n : ℝ) - (n' : ℝ)) / (2 * P : ℝ)) ^ 2 := by
      have hKα : ((k + 1 : ℕ) : ℝ) * α =
          ((k + 1 : ℕ) : ℝ) * Real.pi * ((n : ℝ) - (n' : ℝ)) / (2 * P : ℝ) := by
        dsimp [α]
        ring
      rw [hinner, ← hKα]
      change ‖∑ m : Fin (k + 1), z ^ (m : ℕ)‖ ^ 2 =
        Real.sin (((k + 1 : ℕ) : ℝ) * α) ^ 2 / Real.sin α ^ 2
      rw [eq_div_iff hsin_sq_pos.ne']
      exact hsq_mul
    refine ⟨heq, ?_⟩
    rw [heq]
    have hsin_le_one :
        Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi * ((n : ℝ) - (n' : ℝ)) / (2 * P : ℝ)) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one]
      exact Real.abs_sin_le_one _
    exact div_le_div_of_nonneg_right hsin_le_one hsin_sq_pos.le

end SelfLocalizedDFTErratum

end Papers.arxiv_1302_4618

end
