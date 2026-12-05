module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nisar. A. Rather, Suhail Gulzar, K. A.
   Thakur, "Zygmund-type inequalities for an operator preserving inequalities between
   polynomials", arXiv:1304.0444, https://arxiv.org/abs/1304.0444. Public domain dedication
   under CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1304_0444.OperatorDefinitions

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Pointwise Domination and Reciprocal Comparison Lemmas

This module formalizes the pointwise domination, minimum-modulus lower bound, and reciprocal
comparison lemmas of Section 2 of Nisar A. Rather, Suhail Gulzar, and K. A. Thakur,
*"Zygmund-type inequalities for an operator preserving inequalities between polynomials"*
(`arXiv:1304.0444`) for `B : Polynomial.RahmanOperator n`:

1. `Papers.arxiv_1304_0444.norm_eval_twoRadiusRahmanOp_le`: two-circle domination
   $|B[P \circ \sigma](z) + \phi_n B[P \circ \rho](z)| \le
   |B[F \circ \sigma](z) + \phi_n B[F \circ \rho](z)|$ for $R \ge r \ge 1$ and $|z| \ge 1$.
2. `Papers.arxiv_1304_0444.norm_eval_twoRadiusRahmanOp_ge_minMod`: lower bound in terms of
   $m = \min_{|w| = 1} |P(w)|$ (`P.circleMinModulus 1`) for polynomials with all zeros in
   $\{|z| \le 1\}$.
3. `Papers.arxiv_1304_0444.norm_eval_twoRadiusRahmanOp_le_conjReverse`: reciprocal comparison
   against $P^*(z) = z^n \overline{P(1/\overline{z})}$ for polynomials nonvanishing in
   $\{|z| < 1\}$.
4. `Papers.arxiv_1304_0444.norm_eval_twoRadiusRahmanOp_le_conjReverse_sub_gap`: sharpened
   reciprocal comparison incorporating the `azizRatherGap` subtraction term, together with
   `Papers.arxiv_1304_0444.norm_one_add_phiParam_mul_le` and
   `Papers.arxiv_1304_0444.azizRatherGap_nonneg`.

## Main declarations

- `Papers.arxiv_1304_0444.norm_eval_twoRadiusRahmanOp_le`,
  `Papers.arxiv_1304_0444.norm_eval_twoRadiusRahmanOp_ge_minMod`,
  `Papers.arxiv_1304_0444.norm_eval_twoRadiusRahmanOp_le_conjReverse`,
  `Papers.arxiv_1304_0444.norm_eval_twoRadiusRahmanOp_le_conjReverse_sub_gap`,
  `Papers.arxiv_1304_0444.norm_one_add_phiParam_mul_le`,
  `Papers.arxiv_1304_0444.azizRatherGap_nonneg`.

## Source correspondence

- `main.tex` (`arXiv:1304.0444`):
  - Section 2, Lemma `\label{l3}`: `norm_eval_twoRadiusRahmanOp_le`.
  - Section 2, Lemma `\label{l2'}`: `norm_eval_twoRadiusRahmanOp_ge_minMod`.
  - Section 2, Lemma `\label{l4}`: `norm_eval_twoRadiusRahmanOp_le_conjReverse`.
  - Section 2, Lemma `\label{l3'}`:
    `norm_eval_twoRadiusRahmanOp_le_conjReverse_sub_gap`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Polynomial Real Topology
open Polynomial

namespace Papers.arxiv_1304_0444

private lemma re_conj_mul_le_norm_mul (z ζ : ℂ) :
    (starRingEnd ℂ z * ζ).re ≤ ‖z‖ * ‖ζ‖ := by
  calc
    (starRingEnd ℂ z * ζ).re ≤ ‖starRingEnd ℂ z * ζ‖ := Complex.re_le_norm _
    _ = ‖z‖ * ‖ζ‖ := by rw [norm_mul, Complex.norm_conj]

private lemma norm_eval_twoRadiusRahmanOp_le_strict {n : ℕ} (B : RahmanOperator n)
    {F : ℂ[X]} (hF : F.degree = n) (hF_roots : ∀ ζ : ℂ, F.IsRoot ζ → ‖ζ‖ < 1)
    {P : ℂ[X]} (hP : P.natDegree ≤ n)
    (hPF : ∀ w : ℂ, ‖w‖ = 1 → ‖P.eval w‖ ≤ ‖F.eval w‖) {α β : ℂ} (hα : ‖α‖ ≤ 1)
    (hβ : ‖β‖ ≤ 1) {R r : ℝ} (hr : 1 ≤ r) (hrR : r < R) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖(twoRadiusRahmanOp B R r (phiParam n R r α β) P).eval z‖ ≤
      ‖(twoRadiusRahmanOp B R r (phiParam n R r α β) F).eval z‖ := by
  have hF0 : F ≠ 0 := fun h0 ↦ by simp [h0] at hF
  have hF_nat : F.natDegree = n := natDegree_eq_of_degree_eq_some hF
  have hF_gt : ∀ k > n, F.coeff k = 0 := fun _ hk ↦
    coeff_eq_zero_of_natDegree_lt (hF_nat ▸ hk)
  have hP_gt : ∀ k > n, P.coeff k = 0 := fun _ hk ↦
    coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP hk)
  set Fstar : ℂ[X] := F.conjReverse n
  set Pstar : ℂ[X] := P.conjReverse n
  have hFstar_c0 : Fstar.coeff 0 ≠ 0 := by
    have hcn : F.coeff n ≠ 0 := by rw [← hF_nat]; exact leadingCoeff_ne_zero.mpr hF0
    simp [Fstar, coeff_conjReverse, hcn]
  have hFstar_ne_closed : ∀ w : ℂ, ‖w‖ ≤ 1 → Fstar.eval w ≠ 0 := by
    intro w hw hw0
    by_cases hw_z : w = 0
    · rw [hw_z, ← coeff_zero_eq_eval_zero] at hw0
      exact hFstar_c0 hw0
    · have hF_rt := (eval_conjReverse_eq_zero_iff hF_gt hw_z).mp hw0
      have hlt := hF_roots _ hF_rt
      rw [norm_inv, Complex.norm_conj] at hlt
      exact hlt.not_ge ((one_le_inv₀ (norm_pos_iff.mpr hw_z)).mpr hw)
  have hratio_closed : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖Pstar.eval w‖ ≤ ‖Fstar.eval w‖ := by
    let g : ℂ → ℂ := fun w ↦ Pstar.eval w / Fstar.eval w
    have hg_diff : DiffContOnCl ℂ g (Metric.ball 0 1) := by
      refine DifferentiableOn.diffContOnCl fun w hw ↦ ?_
      have hw1 : ‖w‖ ≤ 1 := by
        rwa [closure_ball (0 : ℂ) one_ne_zero, Metric.mem_closedBall, dist_zero_right] at hw
      exact (Pstar.differentiableAt.differentiableWithinAt).div
        (Fstar.differentiableAt.differentiableWithinAt) (hFstar_ne_closed w hw1)
    have hg_bd : ∀ w ∈ frontier (Metric.ball (0 : ℂ) 1), ‖g w‖ ≤ 1 := by
      intro w hw
      rw [frontier_ball (0 : ℂ) one_ne_zero, Metric.mem_sphere, dist_zero_right] at hw
      simp only [g, norm_div]
      rw [div_le_one (norm_pos_iff.mpr (hFstar_ne_closed w hw.le)),
        norm_eval_conjReverse_of_norm_eq_one hP_gt hw,
        norm_eval_conjReverse_of_norm_eq_one hF_gt hw]
      exact hPF w hw
    intro w hw
    have hw_cl : w ∈ closure (Metric.ball (0 : ℂ) 1) := by
      rw [closure_ball (0 : ℂ) one_ne_zero, Metric.mem_closedBall, dist_zero_right]
      exact hw
    have hg_w : ‖g w‖ ≤ 1 := Complex.norm_le_of_forall_mem_frontier_norm_le
      Metric.isBounded_ball hg_diff hg_bd hw_cl
    simpa [g, norm_div, div_le_one (norm_pos_iff.mpr (hFstar_ne_closed w hw))] using hg_w
  set φ : ℂ := phiParam n R r α β
  set Q : ℂ[X] := twoRadiusRahmanOp B R r φ P
  set QF : ℂ[X] := twoRadiusRahmanOp B R r φ F
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hP_const : P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hP)
    have hF_const : F = C (F.coeff 0) := eq_C_of_degree_eq_zero hF
    have hP_smul : P = P.coeff 0 • (1 : ℂ[X]) := by rw [smul_eq_C_mul, mul_one, ← hP_const]
    have hF_smul : F = F.coeff 0 • (1 : ℂ[X]) := by rw [smul_eq_C_mul, mul_one, ← hF_const]
    have h0_le : ‖P.coeff 0‖ ≤ ‖F.coeff 0‖ := by
      have h1 := hPF 1 (by simp)
      rw [hP_const, hF_const, eval_C, eval_C] at h1
      exact h1
    dsimp only [Q, QF]
    rw [hP_smul, hF_smul, twoRadiusRahmanOp_smul, twoRadiusRahmanOp_smul, twoRadiusRahmanOp_one]
    simp only [smul_eq_C_mul, eval_mul, eval_C, norm_mul]
    exact mul_le_mul_of_nonneg_right h0_le (by positivity)
  · obtain ⟨ζ₀, hζ₀_root⟩ := IsAlgClosed.exists_root F
      (by rw [degree_eq_natDegree hF0, hF_nat]; exact Nat.cast_ne_zero.mpr hn_pos.ne')
    have hQF_all := twoRadiusRahmanOp_all_roots_lt_one B hF
      (fun ζ hζ ↦ (hF_roots ζ hζ).le) ⟨ζ₀, hζ₀_root, hF_roots ζ₀ hζ₀_root⟩ hr hrR hα hβ
    have hQF_ne : QF.eval z ≠ 0 := fun h0 ↦ (hQF_all.2 z h0).not_ge hz
    by_contra! hgt
    let c : ℂ := Q.eval z / QF.eval z
    have hc_gt : 1 < ‖c‖ := by
      dsimp only [c]
      rw [norm_div, one_lt_div (norm_pos_iff.mpr hQF_ne)]
      exact hgt
    let G : ℂ[X] := P - C c * F
    have hG_deg : G.degree = n := by
      have hG_le : G.degree ≤ n := (degree_sub_le _ _).trans
        (max_le (natDegree_le_iff_degree_le.mp hP) ((degree_C_mul_le c F).trans hF.le))
      have hcn_le : ‖P.coeff n‖ ≤ ‖F.coeff n‖ := by
        simpa [Pstar, Fstar, ← coeff_zero_eq_eval_zero, coeff_conjReverse] using
          hratio_closed 0 (by simp)
      have hG_cn : G.coeff n ≠ 0 := by
        rw [coeff_sub, coeff_C_mul]
        intro h0
        have heq : P.coeff n = c * F.coeff n := sub_eq_zero.mp h0
        have hnorm_eq : ‖P.coeff n‖ = ‖c‖ * ‖F.coeff n‖ := by rw [heq, norm_mul]
        have hFn_pos : 0 < ‖F.coeff n‖ :=
          norm_pos_iff.mpr (by rw [← hF_nat]; exact leadingCoeff_ne_zero.mpr hF0)
        nlinarith
      exact le_antisymm hG_le (le_degree_of_ne_zero hG_cn)
    have hG_roots_lt : ∀ w : ℂ, G.IsRoot w → ‖w‖ < 1 := by
      intro w hw
      by_contra! hw1
      have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw1; linarith
      set u : ℂ := (starRingEnd ℂ w)⁻¹
      have hu_ne : u ≠ 0 := inv_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hw_ne)
      have hu_le : ‖u‖ ≤ 1 := by
        dsimp only [u]
        rw [norm_inv, Complex.norm_conj]
        exact inv_le_one_of_one_le₀ hw1
      have hPu_le : ‖Pstar.eval u‖ ≤ ‖Fstar.eval u‖ := hratio_closed u hu_le
      have hFu_ne : Fstar.eval u ≠ 0 := hFstar_ne_closed u hu_le
      have hFu_pos : 0 < ‖Fstar.eval u‖ := norm_pos_iff.mpr hFu_ne
      have hG_gt : ∀ k > n, G.coeff k = 0 := fun k hk ↦ by
        simp [G, hP_gt k hk, hF_gt k hk]
      have hGu_root : (G.conjReverse n).IsRoot u := by
        refine (eval_conjReverse_eq_zero_iff hG_gt hu_ne).mpr ?_
        have hu_inv : (starRingEnd ℂ u)⁻¹ = w := by
          dsimp only [u]
          simp
        rw [hu_inv]
        exact hw
      have hGu_eq : G.conjReverse n = Pstar - C (starRingEnd ℂ c) * Fstar := by
        ext k
        by_cases hk : k ≤ n
        · simp [G, Pstar, Fstar, coeff_conjReverse, hk]
        · simp [G, Pstar, Fstar, coeff_conjReverse, hk]
      rw [hGu_eq, IsRoot.def, eval_sub, eval_mul, eval_C, sub_eq_zero] at hGu_root
      have hnorm_eq : ‖Pstar.eval u‖ = ‖c‖ * ‖Fstar.eval u‖ := by
        rw [hGu_root, norm_mul, Complex.norm_conj]
      nlinarith
    have hQG_eq : twoRadiusRahmanOp B R r φ G = Q - C c * QF := by
      have hneg : -(C c * F) = (-c) • F := by rw [smul_eq_C_mul, map_neg, neg_mul]
      dsimp only [G, Q, QF]
      rw [sub_eq_add_neg, twoRadiusRahmanOp_add, hneg, twoRadiusRahmanOp_smul, smul_eq_C_mul,
        map_neg, neg_mul, ← sub_eq_add_neg]
    have hQG_root : (twoRadiusRahmanOp B R r φ G).IsRoot z := by
      rw [hQG_eq, IsRoot.def, eval_sub, eval_mul, eval_C]
      dsimp only [c]
      rw [div_mul_cancel₀ _ hQF_ne, sub_self]
    have hG_nat : G.natDegree = n := natDegree_eq_of_degree_eq_some hG_deg
    obtain ⟨η₀, hη₀_root⟩ := IsAlgClosed.exists_root G
      (by rw [degree_eq_natDegree (fun h0 ↦ by simp [h0] at hG_deg), hG_nat]
          exact Nat.cast_ne_zero.mpr hn_pos.ne')
    have hQG_all := twoRadiusRahmanOp_all_roots_lt_one B hG_deg
      (fun ζ hζ ↦ (hG_roots_lt ζ hζ).le) ⟨η₀, hη₀_root, hG_roots_lt η₀ hη₀_root⟩ hr hrR hα hβ
    exact (hQG_all.2 z hQG_root).not_ge hz

private lemma norm_eval_twoRadiusRahmanOp_le_lt {n : ℕ} (B : RahmanOperator n)
    {F : ℂ[X]} (hF : F.degree = n) (hF_roots : ∀ ζ : ℂ, F.IsRoot ζ → ‖ζ‖ ≤ 1)
    {P : ℂ[X]} (hP : P.natDegree ≤ n)
    (hPF : ∀ w : ℂ, ‖w‖ = 1 → ‖P.eval w‖ ≤ ‖F.eval w‖) {α β : ℂ} (hα : ‖α‖ ≤ 1)
    (hβ : ‖β‖ ≤ 1) {R r : ℝ} (hr : 1 ≤ r) (hrR : r < R) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖(twoRadiusRahmanOp B R r (phiParam n R r α β) P).eval z‖ ≤
      ‖(twoRadiusRahmanOp B R r (phiParam n R r α β) F).eval z‖ := by
  have hF0 : F ≠ 0 := fun h0 ↦ by simp [h0] at hF
  have hF_nat : F.natDegree = n := natDegree_eq_of_degree_eq_some hF
  let Fs : ℝ → ℂ[X] := fun s ↦ F.comp (C (s : ℂ) * X)
  have hFs_seq : ∀ k : ℕ,
      ‖(twoRadiusRahmanOp B R r (phiParam n R r α β) P).eval z‖ ≤
        ‖(twoRadiusRahmanOp B R r (phiParam n R r α β)
          (Fs (1 + ((k : ℝ) + 1)⁻¹))).eval z‖ := by
    intro k
    let s : ℝ := 1 + ((k : ℝ) + 1)⁻¹
    have hs_gt : 1 < s := by
      have : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      linarith
    have hs_pos : 0 < s := lt_trans zero_lt_one hs_gt
    have hFs_deg : (Fs s).degree = n := by
      have h1 : (Fs s).degree ≤ n := (degree_comp_C_mul_X_le F _).trans hF.le
      have h2 : (Fs s).coeff n ≠ 0 := by
        simp only [Fs, coeff_comp_C_mul_X]
        exact mul_ne_zero (by rw [← hF_nat]; exact leadingCoeff_ne_zero.mpr hF0)
          (pow_ne_zero n (Complex.ofReal_ne_zero.mpr hs_pos.ne'))
      exact le_antisymm h1 (le_degree_of_ne_zero h2)
    have hFs_roots : ∀ ζ : ℂ, (Fs s).IsRoot ζ → ‖ζ‖ < 1 := by
      intro ζ hζ
      have hrt : F.IsRoot ((s : ℂ) * ζ) := by simpa [Fs, IsRoot.def, eval_comp] using hζ
      have hle := hF_roots _ hrt
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le] at hle
      nlinarith [norm_nonneg ζ]
    have hPFs : ∀ w : ℂ, ‖w‖ = 1 → ‖P.eval w‖ ≤ ‖(Fs s).eval w‖ := by
      intro w hw
      refine (hPF w hw).trans ?_
      have hsplit : ∀ u : ℂ, F.eval u = F.leadingCoeff * (F.roots.map fun ζ ↦ u - ζ).prod := by
        intro u
        conv_lhs => rw [(IsAlgClosed.splits F).eq_prod_roots]
        simp [eval_multiset_prod, Multiset.map_map]
      simp only [Fs, eval_comp, eval_mul, eval_C, eval_X, hsplit]
      rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hprod_le : ∀ t : Multiset ℂ, (∀ ζ ∈ t, ‖ζ‖ ≤ 1) →
          ‖(t.map fun ζ ↦ w - ζ).prod‖ ≤ ‖(t.map fun ζ ↦ (s : ℂ) * w - ζ).prod‖ := by
        intro t ht
        induction t using Multiset.induction_on with
        | empty => simp
        | cons a t' ih =>
          simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
          have ha_mem := ht a (Multiset.mem_cons_self a t')
          have hlin_sq : Complex.normSq (w - a) ≤ Complex.normSq ((s : ℂ) * w - a) := by
            have hid : Complex.normSq ((s : ℂ) * w - a) - Complex.normSq (w - a) =
                (s - 1) * ((s + 1) * Complex.normSq w - 2 * (starRingEnd ℂ w * a).re) := by
              simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
                Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
                Complex.ofReal_im]
              ring
            have hre := re_conj_mul_le_norm_mul w a
            have hwsq : Complex.normSq w = 1 := by
              rw [Complex.normSq_eq_norm_sq, hw, one_pow]
            have h1 : 0 ≤ (s - 1) * ((s + 1) * Complex.normSq w - 2 * (starRingEnd ℂ w * a).re) :=
              mul_nonneg (sub_nonneg.mpr hs_gt.le) (by nlinarith)
            linarith
          rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hlin_sq
          have hlin : ‖w - a‖ ≤ ‖(s : ℂ) * w - a‖ :=
            (abs_le_of_sq_le_sq' (by nlinarith [norm_nonneg (w - a), norm_nonneg ((s : ℂ) * w - a)])
              (norm_nonneg _)).2
          exact mul_le_mul hlin (ih fun ζ hζ ↦ ht ζ (Multiset.mem_cons_of_mem hζ))
            (norm_nonneg _) (norm_nonneg _)
      exact hprod_le F.roots fun ζ hζ ↦ hF_roots ζ ((mem_roots hF0).mp hζ)
    exact norm_eval_twoRadiusRahmanOp_le_strict B hFs_deg hFs_roots hP hPFs hα hβ hr hrR hz
  let μ : ℕ → ℂ := fun k ↦ B.c₀ + (B.c₁ * (n : ℂ) / 2) * (k : ℂ) +
    (B.c₂ * ((n : ℂ) / 2) ^ 2 / 2) * (((k * (k - 1) : ℕ) : ℂ))
  have hFs_cont : Continuous fun s : ℝ ↦
      ‖(twoRadiusRahmanOp B R r (phiParam n R r α β) (Fs s)).eval z‖ := by
    have hB_cont : ∀ u : ℂ, Continuous fun s : ℝ ↦ (B ((Fs s).comp (C u * X))).eval z := fun u ↦ by
      have heq : ∀ s : ℝ, (B ((Fs s).comp (C u * X))).eval z =
            ∑ j ∈ Finset.range (n + 1), μ j * (F.coeff j * (s : ℂ) ^ j * u ^ j) * z ^ j := by
        intro s
        have hdeg : (B ((Fs s).comp (C u * X))).natDegree ≤ n := by
          refine (B.natDegree_apply_le _).trans (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_)
          rw [coeff_comp_C_mul_X, coeff_comp_C_mul_X, coeff_eq_zero_of_natDegree_lt (hF_nat ▸ hk),
            zero_mul, zero_mul]
        rw [eval_eq_sum_range' (lt_of_le_of_lt hdeg (Nat.lt_succ_self n))]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [B.coeff_apply, coeff_comp_C_mul_X, coeff_comp_C_mul_X]
      simp_rw [heq]
      fun_prop
    refine Continuous.norm ?_
    simp only [twoRadiusRahmanOp_def, eval_add, eval_mul, eval_C]
    exact (hB_cont (R : ℂ)).add (continuous_const.mul (hB_cont (r : ℂ)))
  have htend_s : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) + ((k : ℝ) + 1)⁻¹)
      Filter.atTop (𝓝 (1 : ℝ)) := by
    have h0 : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.add h0
  have hlim : Filter.Tendsto (fun k : ℕ ↦
      ‖(twoRadiusRahmanOp B R r (phiParam n R r α β) (Fs (1 + ((k : ℝ) + 1)⁻¹))).eval z‖)
      Filter.atTop
      (𝓝 ‖(twoRadiusRahmanOp B R r (phiParam n R r α β) (Fs 1)).eval z‖) :=
    hFs_cont.continuousAt.tendsto.comp htend_s
  have hFs1 : Fs 1 = F := by simp [Fs]
  rw [hFs1] at hlim
  exact ge_of_tendsto hlim (Filter.Eventually.of_forall hFs_seq)

private lemma continuous_norm_eval_twoRadiusRahmanOp_R {n : ℕ} (B : RahmanOperator n) (r : ℝ)
    (α β z : ℂ) (Q : ℂ[X]) :
    Continuous fun R : ℝ ↦
      ‖(twoRadiusRahmanOp B R r (phiParam n R r α β) Q).eval z‖ := by
  have hphi_cont : Continuous fun R : ℝ ↦ phiParam n R r α β := by
    simp only [phiParam_def]
    fun_prop
  let μ : ℕ → ℂ := fun k ↦ B.c₀ + (B.c₁ * (n : ℂ) / 2) * (k : ℂ) +
    (B.c₂ * ((n : ℂ) / 2) ^ 2 / 2) * (((k * (k - 1) : ℕ) : ℂ))
  have hB_R : Continuous fun R : ℝ ↦ (B (Q.comp (C (R : ℂ) * X))).eval z := by
    have heq : ∀ R : ℝ, (B (Q.comp (C (R : ℂ) * X))).eval z =
          ∑ j ∈ Finset.range (Q.natDegree + 1),
            μ j * (Q.coeff j * (R : ℂ) ^ j) * z ^ j := by
      intro R
      have hdeg : (B (Q.comp (C (R : ℂ) * X))).natDegree ≤ Q.natDegree := by
        refine (B.natDegree_apply_le _).trans (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_)
        rw [coeff_comp_C_mul_X, coeff_eq_zero_of_natDegree_lt hk, zero_mul]
      rw [eval_eq_sum_range' (lt_of_le_of_lt hdeg (Nat.lt_succ_self Q.natDegree))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [B.coeff_apply, coeff_comp_C_mul_X]
    simp_rw [heq]
    fun_prop
  refine Continuous.norm ?_
  simp only [twoRadiusRahmanOp_def, eval_add, eval_mul, eval_C]
  exact hB_R.add (hphi_cont.mul continuous_const)

/-- Two-radius domination inequality for Rahman $\mathcal{B}_n$ operators (Lemma `\label{l3}`):
if `B : Polynomial.RahmanOperator n`, $F \in \mathbb{C}[X]$ has degree $n$ with all its zeros in
$\{|z| \le 1\}$, and $P \in \mathbb{C}[X]$ has degree at most $n$ with $|P(w)| \le |F(w)|$ for all
$|w| = 1$, then for all $|\alpha| \le 1$, $|\beta| \le 1$, $R \ge r \ge 1$, and $|z| \ge 1$,
$\bigl|B[P \circ \sigma](z) + \phi_n(R, r, \alpha, \beta) B[P \circ \rho](z)\bigr| \le
\bigl|B[F \circ \sigma](z) + \phi_n(R, r, \alpha, \beta) B[F \circ \rho](z)\bigr|$. -/
theorem norm_eval_twoRadiusRahmanOp_le {n : ℕ} (B : RahmanOperator n) {F : ℂ[X]}
    (hF : F.degree = n) (hF_roots : ∀ ζ : ℂ, F.IsRoot ζ → ‖ζ‖ ≤ 1)
    {P : ℂ[X]} (hP : P.natDegree ≤ n)
    (hPF : ∀ w : ℂ, ‖w‖ = 1 → ‖P.eval w‖ ≤ ‖F.eval w‖) {α β : ℂ} (hα : ‖α‖ ≤ 1)
    (hβ : ‖β‖ ≤ 1) {R r : ℝ} (hr : 1 ≤ r) (hrR : r ≤ R) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖(twoRadiusRahmanOp B R r (phiParam n R r α β) P).eval z‖ ≤
      ‖(twoRadiusRahmanOp B R r (phiParam n R r α β) F).eval z‖ := by
  rcases eq_or_lt_of_le hrR with rfl | hlt
  · have hseq : ∀ k : ℕ,
        ‖(twoRadiusRahmanOp B (r + ((k : ℝ) + 1)⁻¹) r
            (phiParam n (r + ((k : ℝ) + 1)⁻¹) r α β) P).eval z‖ ≤
          ‖(twoRadiusRahmanOp B (r + ((k : ℝ) + 1)⁻¹) r
            (phiParam n (r + ((k : ℝ) + 1)⁻¹) r α β) F).eval z‖ := fun k ↦ by
      have hpos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      exact norm_eval_twoRadiusRahmanOp_le_lt B hF hF_roots hP hPF hα hβ hr (by linarith) hz
    have htend_R : Filter.Tendsto (fun k : ℕ ↦ r + ((k : ℝ) + 1)⁻¹) Filter.atTop (𝓝 r) := by
      have h0 : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add h0
    have hlhs := (continuous_norm_eval_twoRadiusRahmanOp_R B r α β z P)
      |>.continuousAt.tendsto.comp htend_R
    have hrhs := (continuous_norm_eval_twoRadiusRahmanOp_R B r α β z F)
      |>.continuousAt.tendsto.comp htend_R
    exact le_of_tendsto_of_tendsto' hlhs hrhs hseq
  · exact norm_eval_twoRadiusRahmanOp_le_lt B hF hF_roots hP hPF hα hβ hr hlt hz

/-- Minimum-modulus lower bound for the two-radius Rahman operator (Lemma `\label{l2'}`): if
`B : Polynomial.RahmanOperator n` and $P \in \mathbb{C}[X]$ has degree $n$ with all its zeros in
$\{|z| \le 1\}$, then for all $|\alpha| \le 1$, $|\beta| \le 1$, $R \ge r \ge 1$, and $|z| \ge 1$,
$|R^n + \phi_n(R, r, \alpha, \beta) r^n| |\Lambda_n| |z|^n m(P, 1) \le
\bigl|B[P \circ \sigma](z) + \phi_n(R, r, \alpha, \beta) B[P \circ \rho](z)\bigr|$. -/
theorem norm_eval_twoRadiusRahmanOp_ge_minMod {n : ℕ} (B : RahmanOperator n) {P : ℂ[X]}
    (hP : P.degree = n) (hP_roots : ∀ ζ : ℂ, P.IsRoot ζ → ‖ζ‖ ≤ 1)
    {α β : ℂ} (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) {R r : ℝ} (hr : 1 ≤ r) (hrR : r ≤ R)
    {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖(R : ℂ) ^ n + phiParam n R r α β * (r : ℂ) ^ n‖ * ‖B.charPoly.eval ((n : ℂ) / 2)‖ *
        ‖z‖ ^ n * P.circleMinModulus 1 ≤
      ‖(twoRadiusRahmanOp B R r (phiParam n R r α β) P).eval z‖ := by
  let m : ℝ := P.circleMinModulus 1
  have hm_nn : 0 ≤ m := P.circleMinModulus_nonneg 1
  let Q₀ : ℂ[X] := C (m : ℂ) * X ^ n
  have hQ₀_deg : Q₀.natDegree ≤ n := (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le n)
  have hQ₀P : ∀ w : ℂ, ‖w‖ = 1 → ‖Q₀.eval w‖ ≤ ‖P.eval w‖ := fun w hw ↦ by
    simp only [Q₀, eval_mul, eval_C, eval_pow, eval_X, norm_mul, norm_pow, hw, one_pow, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hm_nn]
    exact circleMinModulus_le_norm_eval hw
  have hle := norm_eval_twoRadiusRahmanOp_le B hP hP_roots hQ₀_deg hQ₀P hα hβ hr hrR hz
  have hQ₀_eval : (twoRadiusRahmanOp B R r (phiParam n R r α β) Q₀).eval z =
      (((R : ℂ) ^ n + phiParam n R r α β * (r : ℂ) ^ n) * B.charPoly.eval ((n : ℂ) / 2) *
        z ^ n) * (m : ℂ) := by
    dsimp only [Q₀]
    rw [← smul_eq_C_mul, twoRadiusRahmanOp_smul, twoRadiusRahmanOp_X_pow]
    simp only [smul_eq_C_mul, eval_mul, eval_C, eval_pow, eval_X]
    ring
  rw [hQ₀_eval, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hm_nn] at hle
  exact hle

/-- Reciprocal comparison for polynomials nonvanishing in the open unit disk (Lemma `\label{l4}`):
if `B : Polynomial.RahmanOperator n` and $P \in \mathbb{C}[X]$ has degree at most $n$ with no zeros
in $\{|z| < 1\}$, then for all $|\alpha| \le 1$, $|\beta| \le 1$, $R \ge r \ge 1$, and $|z| \ge 1$,
$\bigl|B[P \circ \sigma](z) + \phi_n(R, r, \alpha, \beta) B[P \circ \rho](z)\bigr| \le
\bigl|B[P^* \circ \sigma](z) + \phi_n(R, r, \alpha, \beta) B[P^* \circ \rho](z)\bigr|$. -/
theorem norm_eval_twoRadiusRahmanOp_le_conjReverse {n : ℕ} (B : RahmanOperator n) {P : ℂ[X]}
    (hP : P.natDegree ≤ n) (hP_nz : ∀ w : ℂ, ‖w‖ < 1 → P.eval w ≠ 0)
    {α β : ℂ} (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) {R r : ℝ} (hr : 1 ≤ r) (hrR : r ≤ R)
    {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖(twoRadiusRahmanOp B R r (phiParam n R r α β) P).eval z‖ ≤
      ‖(twoRadiusRahmanOp B R r (phiParam n R r α β) (P.conjReverse n)).eval z‖ := by
  have hP_roots : ∀ ζ : ℂ, P.IsRoot ζ → 1 ≤ ‖ζ‖ := fun ζ hζ ↦ by
    by_contra! hlt
    exact hP_nz ζ hlt hζ
  have hP_gt : ∀ k > n, P.coeff k = 0 := fun _ hk ↦
    coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP hk)
  have hPc0 : P.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero]
    exact hP_nz 0 (by simp)
  have hPstar_deg : (P.conjReverse n).degree = n := by
    refine le_antisymm (degree_conjReverse_le n P) (le_degree_of_ne_zero ?_)
    simp [coeff_conjReverse, hPc0]
  have hPstar_roots : ∀ ζ : ℂ, (P.conjReverse n).IsRoot ζ → ‖ζ‖ ≤ 1 := by
    intro ζ hζ
    by_cases hζ0 : ζ = 0
    · simp [hζ0]
    · have h1 := hP_roots _ ((eval_conjReverse_eq_zero_iff hP_gt hζ0).mp hζ)
      rw [norm_inv, Complex.norm_conj] at h1
      simpa [inv_inv] using inv_le_one_of_one_le₀ h1
  have hPFstar : ∀ w : ℂ, ‖w‖ = 1 → ‖P.eval w‖ ≤ ‖(P.conjReverse n).eval w‖ := fun w hw ↦
    (norm_eval_conjReverse_of_norm_eq_one hP_gt hw).symm.le
  exact norm_eval_twoRadiusRahmanOp_le B hPstar_deg hPstar_roots hP hPFstar hα hβ hr hrR hz

/-- Sharpened reciprocal comparison with minimum-modulus gap (Lemma `\label{l3'}`): if
`B : Polynomial.RahmanOperator n` and $P \in \mathbb{C}[X]$ has degree at most $n$ with no zeros
in $\{|z| < 1\}$, then for all $|\alpha| \le 1$, $|\beta| \le 1$, $R \ge r \ge 1$, and $|z| \ge 1$,
$\bigl|B[P \circ \sigma](z) + \phi_n(R, r, \alpha, \beta) B[P \circ \rho](z)\bigr| \le
\bigl|B[P^* \circ \sigma](z) + \phi_n(R, r, \alpha, \beta) B[P^* \circ \rho](z)\bigr| -
\bigl(|R^n + \phi_n r^n| |\Lambda_n| - |1 + \phi_n| |\lambda_0|\bigr) m(P, 1)$. -/
theorem norm_eval_twoRadiusRahmanOp_le_conjReverse_sub_gap {n : ℕ} (B : RahmanOperator n)
    {P : ℂ[X]} (hP : P.natDegree ≤ n) (hP_nz : ∀ w : ℂ, ‖w‖ < 1 → P.eval w ≠ 0)
    {α β : ℂ} (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) {R r : ℝ} (hr : 1 ≤ r) (hrR : r ≤ R)
    {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖(twoRadiusRahmanOp B R r (phiParam n R r α β) P).eval z‖ ≤
      ‖(twoRadiusRahmanOp B R r (phiParam n R r α β) (P.conjReverse n)).eval z‖ -
        azizRatherGap B R r α β P := by
  have hP_roots : ∀ ζ : ℂ, P.IsRoot ζ → 1 ≤ ‖ζ‖ := fun ζ hζ ↦ by
    by_contra! hlt
    exact hP_nz ζ hlt hζ
  let m : ℝ := P.circleMinModulus 1
  rcases eq_or_lt_of_le (P.circleMinModulus_nonneg 1) with hm0 | hm_pos
  · have hgap0 : azizRatherGap B R r α β P = 0 := by
      simp [azizRatherGap_def, ← hm0]
    rw [hgap0, sub_zero]
    exact norm_eval_twoRadiusRahmanOp_le_conjReverse B hP hP_nz hα hβ hr hrR hz
  · have hP_ne_closed : ∀ w : ℂ, ‖w‖ ≤ 1 → P.eval w ≠ 0 := fun w hw hw0 ↦ by
      have h1 := hP_roots w hw0
      have hm_le := circleMinModulus_le_norm_eval (p := P) (le_antisymm hw h1)
      rw [hw0, norm_zero] at hm_le
      linarith
    have hm_le_closed : ∀ w : ℂ, ‖w‖ ≤ 1 → m ≤ ‖P.eval w‖ := fun w hw ↦
      circleMinModulus_le_norm_eval_of_norm_le hP_ne_closed hw
    have hP_gt : ∀ k > n, P.coeff k = 0 := fun _ hk ↦
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP hk)
    have hPc0 : P.coeff 0 ≠ 0 := by
      rw [coeff_zero_eq_eval_zero]
      exact hP_ne_closed 0 (by simp)
    have hPstar_deg : (P.conjReverse n).degree = n := by
      refine le_antisymm (degree_conjReverse_le n P) (le_degree_of_ne_zero ?_)
      simp [coeff_conjReverse, hPc0]
    have hPstar_roots : ∀ ζ : ℂ, (P.conjReverse n).IsRoot ζ → ‖ζ‖ ≤ 1 := by
      intro ζ hζ
      by_cases hζ0 : ζ = 0
      · simp [hζ0]
      · have h1 := hP_roots _ ((eval_conjReverse_eq_zero_iff hP_gt hζ0).mp hζ)
        rw [norm_inv, Complex.norm_conj] at h1
        simpa [inv_inv] using inv_le_one_of_one_le₀ h1
    set φ : ℂ := phiParam n R r α β
    set Q : ℂ[X] := twoRadiusRahmanOp B R r φ P
    set Qstar : ℂ[X] := twoRadiusRahmanOp B R r φ (P.conjReverse n)
    set L : ℂ := ((R : ℂ) ^ n + φ * (r : ℂ) ^ n) * B.charPoly.eval ((n : ℂ) / 2)
    have hcr_min : (P.conjReverse n).circleMinModulus 1 = m := by
      simpa [m] using circleMinModulus_conjReverse_inv (natDegree_le_iff_degree_le.mp hP)
        zero_lt_one
    have hQstar_lower : ‖L‖ * ‖z‖ ^ n * m ≤ ‖Qstar.eval z‖ := by
      rw [show ‖L‖ = ‖(R : ℂ) ^ n + φ * (r : ℂ) ^ n‖ * ‖B.charPoly.eval ((n : ℂ) / 2)‖ from
          norm_mul _ _,
        ← hcr_min]
      exact norm_eval_twoRadiusRahmanOp_ge_minMod B hPstar_deg hPstar_roots hα hβ hr hrR hz
    have hseq : ∀ k : ℕ,
        ‖Q.eval z‖ ≤ ‖Qstar.eval z‖ - (1 - ((k : ℝ) + 2)⁻¹) * azizRatherGap B R r α β P := by
      intro k
      let s : ℝ := 1 - ((k : ℝ) + 2)⁻¹
      have hs_pos : 0 < s := by
        have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have : ((k : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
          rw [← one_div]
          exact one_div_le_one_div_of_le (by norm_num) hk2
        linarith
      have hs_lt : s < 1 := by
        have : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := by positivity
        linarith
      let u₁ : ℂ := if Qstar.eval z = 0 then 1 else Qstar.eval z / ‖Qstar.eval z‖
      let u₂ : ℂ := if L * z ^ n = 0 then 1 else ‖L * z ^ n‖ / (L * z ^ n)
      have hu₁ : ‖u₁‖ = 1 := by
        by_cases h0 : Qstar.eval z = 0
        · simp [u₁, h0]
        · dsimp only [u₁]
          rw [ite_eq_right h0, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
            div_self (norm_ne_zero_iff.mpr h0)]
      have hu₂ : ‖u₂‖ = 1 := by
        by_cases h0 : L * z ^ n = 0
        · simp [u₂, h0]
        · dsimp only [u₂]
          rw [ite_eq_right h0, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
            div_self (norm_ne_zero_iff.mpr h0)]
      let ζ : ℂ := starRingEnd ℂ ((-((s : ℂ) * u₁ * u₂)))
      have hζ_norm : ‖ζ‖ = s := by
        dsimp only [ζ]
        rw [Complex.norm_conj, norm_neg, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hs_pos.le, hu₁, hu₂, mul_one, mul_one]
      let F : ℂ[X] := P + C (ζ * (m : ℂ))
      have hF_deg : F.natDegree ≤ n :=
        (natDegree_add_le _ _).trans (max_le hP ((natDegree_C _).trans_le (Nat.zero_le n)))
      have hF_nz : ∀ w : ℂ, ‖w‖ < 1 → F.eval w ≠ 0 := by
        intro w hw1 hev
        simp only [F, eval_add, eval_C] at hev
        have h1 : ‖P.eval w‖ = ‖ζ * (m : ℂ)‖ := by
          rw [eq_neg_of_add_eq_zero_left hev, norm_neg]
        rw [norm_mul, hζ_norm, Complex.norm_real, Real.norm_of_nonneg hm_pos.le] at h1
        have h2 := hm_le_closed w hw1.le
        nlinarith
      have hQF := norm_eval_twoRadiusRahmanOp_le_conjReverse B hF_deg hF_nz hα hβ hr hrR hz
      have hF_lhs : (twoRadiusRahmanOp B R r φ F).eval z =
          Q.eval z + ζ * (m : ℂ) * ((1 + φ) * B.c₀) := by
        dsimp only [F, Q]
        rw [twoRadiusRahmanOp_add, ← mul_one (C (ζ * (m : ℂ))), ← smul_eq_C_mul,
          twoRadiusRahmanOp_smul, twoRadiusRahmanOp_one]
        simp [smul_eq_C_mul]
      have hF_conj :
          F.conjReverse n = P.conjReverse n + C (starRingEnd ℂ ζ * (m : ℂ)) * X ^ n := by
        ext j
        rw [coeff_conjReverse, coeff_add (P.conjReverse n), coeff_conjReverse, coeff_C_mul,
          coeff_X_pow]
        by_cases hj : j ≤ n
        · simp only [hj, ↓reduceIte, F, coeff_add, coeff_C]
          by_cases hjn : j = n
          · subst hjn; simp
          · have hne : n - j ≠ 0 := by omega
            simp [hjn, hne]
        · have hjn : j ≠ n := by omega
          simp [hj, hjn]
      have hF_rhs : (twoRadiusRahmanOp B R r φ (F.conjReverse n)).eval z =
          Qstar.eval z + (starRingEnd ℂ ζ * L * z ^ n) * (m : ℂ) := by
        dsimp only [Qstar, L]
        rw [hF_conj, twoRadiusRahmanOp_add, ← smul_eq_C_mul, twoRadiusRahmanOp_smul,
          twoRadiusRahmanOp_X_pow]
        simp [smul_eq_C_mul]
        ring
      have halign : ‖Qstar.eval z + (starRingEnd ℂ ζ * L * z ^ n) * (m : ℂ)‖ =
          ‖Qstar.eval z‖ - s * ‖L‖ * ‖z‖ ^ n * m := by
        have hconj_ζ : starRingEnd ℂ ζ = -((s : ℂ) * u₁ * u₂) := by simp [ζ]
        have hle_prod : s * ‖L‖ * ‖z‖ ^ n * m ≤ ‖Qstar.eval z‖ := by
          have h1 : s * (‖L‖ * ‖z‖ ^ n * m) ≤ 1 * ‖Qstar.eval z‖ :=
            mul_le_mul hs_lt.le hQstar_lower (by positivity) zero_le_one
          linarith
        by_cases hQ0 : Qstar.eval z = 0
        · have hL0 : ‖L‖ * ‖z‖ ^ n * m = 0 :=
            le_antisymm (by simpa [hQ0] using hQstar_lower) (by positivity)
          have hL_eq : L * z ^ n = 0 := by
            rcases mul_eq_zero.mp hL0 with hLz | hm0'
            · rcases mul_eq_zero.mp hLz with hL0' | hz0'
              · exact mul_eq_zero_of_left (norm_eq_zero.mp hL0') _
              · exact mul_eq_zero_of_right _ (norm_eq_zero.mp (by rwa [norm_pow]))
            · exact absurd hm0' hm_pos.ne'
          have hterm : starRingEnd ℂ ζ * L * z ^ n * (m : ℂ) = 0 := by
            rw [mul_assoc (starRingEnd ℂ ζ) L, hL_eq, mul_zero, zero_mul]
          have hprod0 : s * ‖L‖ * ‖z‖ ^ n * m = 0 := by
            rw [show s * ‖L‖ * ‖z‖ ^ n * m = s * (‖L‖ * ‖z‖ ^ n * m) by ring, hL0, mul_zero]
          rw [hQ0, hterm, add_zero, norm_zero, hprod0, sub_zero]
        · have hQ_pos : 0 < ‖Qstar.eval z‖ := norm_pos_iff.mpr hQ0
          by_cases hLz0 : L * z ^ n = 0
          · have hLz_norm : ‖L‖ * ‖z‖ ^ n = 0 := by
              rw [← norm_pow, ← norm_mul, hLz0, norm_zero]
            have hterm : starRingEnd ℂ ζ * L * z ^ n * (m : ℂ) = 0 := by
              rw [mul_assoc (starRingEnd ℂ ζ) L, hLz0, mul_zero, zero_mul]
            have hprod0 : s * ‖L‖ * ‖z‖ ^ n * m = 0 := by
              rw [show s * ‖L‖ * ‖z‖ ^ n * m = s * (‖L‖ * ‖z‖ ^ n) * m by ring, hLz_norm,
                mul_zero, zero_mul]
            rw [hterm, add_zero, hprod0, sub_zero]
          · have heq_in : Qstar.eval z + (starRingEnd ℂ ζ * L * z ^ n) * (m : ℂ) =
                (((‖Qstar.eval z‖ - s * ‖L‖ * ‖z‖ ^ n * m : ℝ) : ℂ)) * u₁ := by
              have hu1_eq : Qstar.eval z = (‖Qstar.eval z‖ : ℂ) * u₁ := by
                dsimp only [u₁]
                simp only [hQ0, ↓reduceIte]
                rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hQ_pos.ne')]
              have hu2_eq : u₂ * (L * z ^ n) = (‖L * z ^ n‖ : ℂ) := by
                dsimp only [u₂]
                simp only [hLz0, ↓reduceIte]
                exact div_mul_cancel₀ _ hLz0
              have hnorm_Lz : ‖L * z ^ n‖ = ‖L‖ * ‖z‖ ^ n := by rw [norm_mul, norm_pow]
              calc
                Qstar.eval z + (starRingEnd ℂ ζ * L * z ^ n) * (m : ℂ)
                    = (‖Qstar.eval z‖ : ℂ) * u₁ + -(↑s * u₁ * u₂) * L * z ^ n * ↑m := by
                      rw [hconj_ζ]; conv_lhs => rw [hu1_eq]
                _ = u₁ * ((‖Qstar.eval z‖ : ℂ) - ↑s * (u₂ * (L * z ^ n)) * ↑m) := by ring
                _ = u₁ * ((‖Qstar.eval z‖ : ℂ) - ↑s * (‖L * z ^ n‖ : ℂ) * ↑m) := by rw [hu2_eq]
                _ = (((‖Qstar.eval z‖ - s * ‖L‖ * ‖z‖ ^ n * m : ℝ) : ℂ)) * u₁ := by
                    rw [hnorm_Lz]; push_cast; ring
            rw [heq_in, norm_mul, hu₁, mul_one, Complex.norm_real,
              Real.norm_of_nonneg (sub_nonneg.mpr hle_prod)]
      have hlhs_ge : ‖Q.eval z‖ - s * (‖(1 + φ) * B.c₀‖ * m) ≤
          ‖Q.eval z + ζ * (m : ℂ) * ((1 + φ) * B.c₀)‖ := by
        have htri : ‖Q.eval z‖ - ‖-(ζ * (m : ℂ) * ((1 + φ) * B.c₀))‖ ≤
            ‖Q.eval z - -(ζ * (m : ℂ) * ((1 + φ) * B.c₀))‖ := norm_sub_norm_le _ _
        rw [sub_neg_eq_add, norm_neg, norm_mul, norm_mul, hζ_norm, Complex.norm_real,
          Real.norm_of_nonneg hm_pos.le] at htri
        linarith
      have hz_pow_ge : 1 ≤ ‖z‖ ^ n := one_le_pow₀ hz
      have hLz_ge : s * ‖L‖ * 1 * m ≤ s * ‖L‖ * ‖z‖ ^ n * m := by gcongr
      rw [hF_lhs, hF_rhs, halign] at hQF
      have hgap_eq : azizRatherGap B R r α β P = (‖L‖ - ‖(1 + φ) * B.c₀‖) * m := by
        simp only [azizRatherGap_def, φ, L, m, norm_mul]
      rw [hgap_eq]
      linarith
    have htend : Filter.Tendsto (fun k : ℕ ↦
        ‖Qstar.eval z‖ - (1 - ((k : ℝ) + 2)⁻¹) * azizRatherGap B R r α β P)
        Filter.atTop (𝓝 (‖Qstar.eval z‖ - 1 * azizRatherGap B R r α β P)) := by
      have h0 : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) Filter.atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) - ((k : ℝ) + 2)⁻¹) Filter.atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub h0
      exact tendsto_const_nhds.sub (h1.mul tendsto_const_nhds)
    have hfinal := ge_of_tendsto htend (Filter.Eventually.of_forall hseq)
    simpa [Q, Qstar, φ, one_mul] using hfinal

/-- Coefficient domination for the two-radius Rahman operator: for every
`B : Polynomial.RahmanOperator n`, $|\alpha| \le 1$, $|\beta| \le 1$, and $R \ge r \ge 1$,
$|1 + \phi_n(R, r, \alpha, \beta)| |\lambda_0| \le
|R^n + \phi_n(R, r, \alpha, \beta) r^n| |\Lambda_n|$. -/
theorem norm_one_add_phiParam_mul_le {n : ℕ} (B : RahmanOperator n) {α β : ℂ} (hα : ‖α‖ ≤ 1)
    (hβ : ‖β‖ ≤ 1) {R r : ℝ} (hr : 1 ≤ r) (hrR : r ≤ R) :
    ‖1 + phiParam n R r α β‖ * ‖B.c₀‖ ≤
      ‖(R : ℂ) ^ n + phiParam n R r α β * (r : ℂ) ^ n‖ * ‖B.charPoly.eval ((n : ℂ) / 2)‖ := by
  have h1 := norm_eval_twoRadiusRahmanOp_le_conjReverse B (P := (1 : ℂ[X]))
    (by simp) (fun _ _ ↦ by simp) hα hβ hr hrR (z := 1) (by simp)
  rw [conjReverse_one, twoRadiusRahmanOp_one, twoRadiusRahmanOp_X_pow] at h1
  simpa [norm_mul] using h1

/-- Nonnegativity of `azizRatherGap` for every `B : Polynomial.RahmanOperator n`,
$|\alpha| \le 1$, $|\beta| \le 1$, $R \ge r \ge 1$, and $P \in \mathbb{C}[X]$. -/
theorem azizRatherGap_nonneg {n : ℕ} (B : RahmanOperator n) {α β : ℂ} (hα : ‖α‖ ≤ 1)
    (hβ : ‖β‖ ≤ 1) {R r : ℝ} (hr : 1 ≤ r) (hrR : r ≤ R) (P : ℂ[X]) :
    0 ≤ azizRatherGap B R r α β P := by
  rw [azizRatherGap_def]
  exact mul_nonneg (sub_nonneg.mpr (norm_one_add_phiParam_mul_le B hα hβ hr hrR))
    (P.circleMinModulus_nonneg 1)

end Papers.arxiv_1304_0444

end
