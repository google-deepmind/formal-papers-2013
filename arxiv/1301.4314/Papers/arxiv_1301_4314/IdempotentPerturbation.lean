module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jianbing Cao and Yifeng Xue,
"Perturbation analysis for the generalized inverses with prescribed idempotents in Banach
algebras", arXiv:1301.4314 (v1), https://arxiv.org/abs/1301.4314.
Original paper copyright (c) 2013 Jianbing Cao and Yifeng Xue, licensed under Creative Commons
Attribution 3.0 Unported (CC BY 3.0, https://creativecommons.org/licenses/by/3.0/), provided
without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1301_4314.Preliminaries

import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Idempotent Perturbations and $(1, 5)$-Inverse Representations of $a^{(2, l)}_{p, q}$

This module formalizes the first half of Section 4 of `arXiv:1301.4314v1` (`main.tex`,
lines 429–646) on subspace-gap perturbation bounds and $(1, 5)$-inverse representations for
$a^{(2, l)}_{p, q}$: projection-gap complementation (`ContinuousLinearMap`, `Ring`), perturbation
of the left idempotent $p$, equivalence and representations via $(a w)^{(1, 5)}$, $(w a)^{(1, 5)}$,
and $(w a w)^-$, and perturbation of the right idempotent $q$ together with a counterexample on
$\mathcal{B}(\mathbb{C}^2)$ to the printed swapped hypotheses on $v$.

## Main declarations

- `ContinuousLinearMap.isCompl_of_subspaceGap_lt`,
  `Ring.isCompl_rightRange_rightKer_of_subspaceGap_lt`, `Ring.subspaceGap_rightRange_le_norm_sub`.
- `Ring.HasPQLOuterInverse.subspaceGap_map_rightRange_le`,
  `Ring.HasPQLOuterInverse.isClosed_map_rightRange_and_inf_eq_bot`,
  `Ring.HasPQLOuterInverse.perturbation_left`.
- `Ring.hasPQLOuterInverse_oneFiveInverse_tfae`,
  `Ring.HasPQLOuterInverse.isVonNeumannRegularElem_mul_mul`,
  `Ring.HasPQLOuterInverse.pqlOuterInverse_eq_oneFiveInverse_and_innerInverse`.
- `Ring.HasPQLOuterInverse.perturbation_right`,
  `Ring.HasPQLOuterInverse.pqlOuterInverse_right_eq_add_oneFiveInverse`,
  `Ring.exists_pqlOuterInverse_ne_of_swapped_rightRange_rightKer`.

## Source correspondence

- `main.tex` (`arXiv:1301.4314v1`):
  - Lemma 4.1 (`\label{mlem3.1}`, lines 435–444): `ContinuousLinearMap.isCompl_of_subspaceGap_lt`,
    `Ring.isCompl_rightRange_rightKer_of_subspaceGap_lt`.
  - Lemma 4.2 (`\label{mlem3.2}`, lines 446–448): `Ring.directedGap_rightRange_le_norm_sub`,
    `Ring.subspaceGap_rightRange_le_norm_sub`.
  - Lemma 4.3 (`\label{mlem3.3}`, lines 450–513):
    `Ring.HasPQLOuterInverse.one_sub_mul_norm_le_of_mem_rightRange`,
    `Ring.HasPQLOuterInverse.norm_le_div_mul_norm_of_mem_rightRange`,
    `Ring.HasPQLOuterInverse.subspaceGap_map_rightRange_le`,
    `Ring.HasPQLOuterInverse.isClosed_map_rightRange`,
    `Ring.HasPQLOuterInverse.rightKer_inf_rightRange_eq_bot`,
    `Ring.HasPQLOuterInverse.isClosed_map_rightRange_and_inf_eq_bot`.
  - Theorem 4.4 (`\label{mthm3.4}`, lines 517–558):
    `Ring.HasPQLOuterInverse.hasPQLOuterInverse_of_norm_sub_left_lt`,
    `Ring.HasPQLOuterInverse.norm_pqlOuterInverse_sub_left_le`,
    `Ring.HasPQLOuterInverse.norm_pqlOuterInverse_sub_left_div_le`,
    `Ring.HasPQLOuterInverse.norm_pqlOuterInverse_left_le`,
    `Ring.HasPQLOuterInverse.perturbation_left`.
  - Lemma 4.5 (`\label{mlem3.5}`, lines 565–574): `Ring.hasPQLOuterInverse_oneFiveInverse_tfae`,
    `Ring.hasPQLOuterInverse_iff_hasOneFiveInverse_mul`,
    `Ring.hasPQLOuterInverse_iff_mul_hasOneFiveInverse`,
    `Ring.HasPQLOuterInverse.isVonNeumannRegularElem_mul_mul`,
    `Ring.HasPQLOuterInverse.pqlOuterInverse_eq_mul_of_isOneFiveInverse`,
    `Ring.HasPQLOuterInverse.pqlOuterInverse_eq_of_isOneFiveInverse_mul`,
    `Ring.HasPQLOuterInverse.pqlOuterInverse_eq_of_isInnerInverse_mul_mul`,
    `Ring.HasPQLOuterInverse.pqlOuterInverse_eq_oneFiveInverse_and_innerInverse`.
  - Theorem 4.6 (`\label{mthm3.6}`, lines 578–646):
    `Ring.HasPQLOuterInverse.hasPQLOuterInverse_of_norm_sub_right_lt`,
    `Ring.HasPQLOuterInverse.norm_pqlOuterInverse_sub_right_le`,
    `Ring.HasPQLOuterInverse.norm_pqlOuterInverse_sub_right_div_le`,
    `Ring.HasPQLOuterInverse.norm_pqlOuterInverse_right_le`,
    `Ring.HasPQLOuterInverse.perturbation_right`,
    `Ring.HasPQLOuterInverse.pqlOuterInverse_right_eq_add_oneFiveInverse`,
    `Ring.exists_pqlOuterInverse_ne_of_swapped_rightRange_rightKer`.
-/

@[expose] public section

namespace Papers.arxiv_1301_4314

namespace ContinuousLinearMap

section ProjectionGap
open Filter Topology
variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma apply_eq_self_of_mem_range_of_comp_eq {P : X →L[𝕜] X} (hP : P.comp P = P)
    {y : X} (hy : y ∈ LinearMap.range P.toLinearMap) : P y = y := by
  rcases hy with ⟨w, rfl⟩; exact DFunLike.congr_fun hP w

private lemma exists_mem_norm_le_and_norm_sub_apply_le {P : X →L[𝕜] X} (hP : P.comp P = P)
    {N : Submodule 𝕜 X} {α : ℝ}
    (hgap : Submodule.directedGap (LinearMap.range P.toLinearMap) N < α)
    {y : X} (hy : y ∈ LinearMap.range P.toLinearMap) :
    ∃ x ∈ N, ‖x‖ ≤ (1 + α) * ‖y‖ ∧ ‖y - P x‖ ≤ (‖P‖ * α) * ‖y‖ ∧
      y - P x ∈ LinearMap.range P.toLinearMap := by
  by_cases hy0 : y = 0
  · refine ⟨0, N.zero_mem, ?_, ?_, ?_⟩ <;> simp [hy0]
  · have hdist_lt := (Submodule.infDist_le_directedGap_mul_norm hy).trans_lt
      (mul_lt_mul_of_pos_right hgap (norm_pos_iff.mpr hy0))
    rcases Submodule.exists_mem_norm_sub_lt_of_mem N y (sub_pos.mpr hdist_lt) with ⟨x, hxN, hx_lt⟩
    rw [add_sub_cancel] at hx_lt
    refine ⟨x, hxN, ?_, ?_, (LinearMap.range P.toLinearMap).sub_mem hy ⟨x, rfl⟩⟩
    · rw [show x = y - (y - x) by abel]
      exact ((norm_sub_le y (y - x)).trans (add_le_add_right hx_lt.le ‖y‖)).trans_eq (by ring)
    · rw [show y - P x = P (y - x) by rw [map_sub, apply_eq_self_of_mem_range_of_comp_eq hP hy]]
      exact ((P.le_opNorm (y - x)).trans
        (mul_le_mul_of_nonneg_left hx_lt.le (norm_nonneg P))).trans_eq (by ring)

/-- If $P : X \to_L X$ is idempotent and $N \subseteq X$ is closed with
$\hat{\delta}(N, \mathrm{ran}(P)) < (1 + \|P\|)^{-1}$, then $X = N \dotplus \ker(P)$. -/
theorem isCompl_of_subspaceGap_lt [CompleteSpace X] {P : X →L[𝕜] X} (hP : P.comp P = P)
    {N : Submodule 𝕜 X} (hN : IsClosed (N : Set X))
    (hgap : Submodule.subspaceGap N (LinearMap.range P.toLinearMap) < 1 / (1 + ‖P‖)) :
    IsCompl N (LinearMap.ker P.toLinearMap) := by
  set M : Submodule 𝕜 X := LinearMap.range P.toLinearMap
  have h1P_pos : 0 < 1 + ‖P‖ := by linarith [norm_nonneg P]
  refine ⟨Submodule.disjoint_def.mpr fun x hxN hxK ↦ ?_, codisjoint_iff_le_sup.mpr fun z _ ↦ ?_⟩
  · have hPx : P x = 0 := hxK
    have hbound : ∀ y ∈ (M : Set X), ‖x‖ / (1 + ‖P‖) ≤ dist x y := fun y hyM ↦ by
      have hx_eq : x = (x - y) - P (x - y) := by
        rw [map_sub, hPx, apply_eq_self_of_mem_range_of_comp_eq hP hyM]; abel
      rw [div_le_iff₀' h1P_pos, dist_eq_norm, congrArg norm hx_eq]
      exact ((norm_sub_le _ _).trans (add_le_add_right (P.le_opNorm (x - y)) _)).trans_eq (by ring)
    have hinf := (Metric.le_infDist ⟨0, M.zero_mem⟩).mpr hbound
    have hx_le : ‖x‖ ≤ ((1 + ‖P‖) * Submodule.subspaceGap N M) * ‖x‖ :=
      ((div_le_iff₀' h1P_pos).mp hinf).trans ((mul_le_mul_of_nonneg_left
        (Submodule.infDist_le_subspaceGap_mul_norm hxN) h1P_pos.le).trans_eq (by ring))
    by_contra hx0
    linarith [mul_lt_mul_of_pos_right ((lt_div_iff₀' h1P_pos).mp hgap) (norm_pos_iff.mpr hx0)]
  · suffices hsurj : ∀ m ∈ M, ∃ n ∈ N, P n = m by
      rcases hsurj (P z) ⟨z, rfl⟩ with ⟨n, hnN, hPn⟩
      have hznK : z - n ∈ LinearMap.ker P.toLinearMap := by
        change P (z - n) = 0; rw [map_sub, hPn, sub_self]
      exact add_sub_cancel n z ▸ Submodule.add_mem_sup hnN hznK
    intro m hmM
    set α : ℝ := (Submodule.subspaceGap N M + 1 / (1 + ‖P‖)) / 2
    have hg_lt_α : Submodule.subspaceGap N M < α := left_lt_add_div_two.mpr hgap
    have hα_pos : 0 < α := (Submodule.subspaceGap_nonneg N M).trans_lt hg_lt_α
    have hdir_lt : Submodule.directedGap M N < α :=
      ((Submodule.directedGap_le_subspaceGap_left M N).trans_eq
        (Submodule.subspaceGap_comm M N)).trans_lt hg_lt_α
    set q : ℝ := ‖P‖ * α
    have hq_nonneg : 0 ≤ q := mul_nonneg (norm_nonneg P) hα_pos.le
    have h1Pα : (1 + ‖P‖) * α < 1 := (lt_div_iff₀' h1P_pos).mp (add_div_two_lt_right.mpr hgap)
    have hq_lt_one : q < 1 := by linarith [show (1 + ‖P‖) * α = α + q by ring]
    classical
    have hstep (u : {y : X // y ∈ M}) := exists_mem_norm_le_and_norm_sub_apply_le hP hdir_lt u.2
    let nextM (u : {y : X // y ∈ M}) : {y : X // y ∈ M} :=
      ⟨u.1 - P (Classical.choose (hstep u)), (Classical.choose_spec (hstep u)).2.2.2⟩
    let r : ℕ → {y : X // y ∈ M} := fun k ↦ nextM^[k] ⟨m, hmM⟩
    let x : ℕ → X := fun k ↦ Classical.choose (hstep (r k))
    have hspec (k : ℕ) := Classical.choose_spec (hstep (r k))
    have hr_succ (k : ℕ) : (r (k + 1)).1 = (r k).1 - P (x k) := by
      simp only [r, Function.iterate_succ_apply', nextM, x]
    have hr_norm : ∀ k : ℕ, ‖(r k).1‖ ≤ q ^ k * ‖m‖ := fun k ↦ by
      induction k with
      | zero => simp [r]
      | succ k ih =>
        rw [hr_succ k]; exact ((hspec k).2.2.1.trans
          (mul_le_mul_of_nonneg_left ih hq_nonneg)).trans_eq (by rw [← mul_assoc, ← pow_succ'])
    have hx_norm : ∀ k : ℕ, ‖x k‖ ≤ ((1 + α) * ‖m‖) * q ^ k := fun k ↦
      ((hspec k).2.1.trans (mul_le_mul_of_nonneg_left (hr_norm k) (by linarith))).trans_eq (by ring)
    have hx_sum : Summable x := Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hq_nonneg hq_lt_one).mul_left ((1 + α) * ‖m‖)) hx_norm
    set n : X := ∑' k : ℕ, x k
    have hpart := hx_sum.hasSum.tendsto_sum_nat
    have hnN : n ∈ N := hN.mem_of_tendsto hpart
      (Eventually.of_forall fun K ↦ N.sum_mem fun k _ ↦ (hspec k).1)
    have hP_part : ∀ K : ℕ, P (∑ k ∈ Finset.range K, x k) = m - (r K).1 := fun K ↦ by
      induction K with
      | zero => simp [r]
      | succ K ih => rw [Finset.sum_range_succ, map_add, ih, hr_succ K]; abel
    have hr_tendsto : Tendsto (fun K : ℕ ↦ m - (r K).1) atTop (𝓝 m) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun K ↦ by simpa only [sub_sub_cancel_left, norm_neg] using hr_norm K)
        (by simpa only [zero_mul] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one).mul_const ‖m‖))
    have hPn_tendsto : Tendsto (fun K : ℕ ↦ P (∑ k ∈ Finset.range K, x k)) atTop (𝓝 (P n)) :=
      (P.continuous.tendsto n).comp hpart
    simp_rw [hP_part] at hPn_tendsto
    exact ⟨n, hnN, tendsto_nhds_unique hPn_tendsto hr_tendsto⟩

end ProjectionGap

end ContinuousLinearMap

namespace Ring

/-! ### 1. Subspace-gap complementation and idempotent range-gap bounds -/

section GapAndIdempotents
variable {𝕜 A : Type*} [RCLike 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]

/-- If $p \in A$ is idempotent with $R_r(p) = R_r(a)$ and $R_r(c)$ is closed with
$\hat{\delta}(R_r(c), R_r(a)) < (1 + \|p\|)^{-1}$ in complete $A$, then
$A = R_r(c) \dotplus K_r(p)$. -/
theorem isCompl_rightRange_rightKer_of_subspaceGap_lt [CompleteSpace A] {a p c : A}
    (hp : IsIdempotentElem p) (hpa : rightRange 𝕜 p = rightRange 𝕜 a)
    (hc : IsClosed (rightRange 𝕜 c : Set A))
    (hgap : Submodule.subspaceGap (rightRange 𝕜 c) (rightRange 𝕜 a) < 1 / (1 + ‖p‖)) :
    IsCompl (rightRange 𝕜 c) (rightKer 𝕜 p) := by
  set P : A →L[𝕜] A := ContinuousLinearMap.mul 𝕜 A p
  have hP_comp : P.comp P = P := by ext x; simp [P, ← mul_assoc, hp.eq]
  have hP_norm : ‖P‖ ≤ ‖p‖ := ContinuousLinearMap.opNorm_le_bound P (norm_nonneg p) (norm_mul_le p)
  have hP_toLin : P.toLinearMap = LinearMap.mulLeft 𝕜 p := by ext x; rfl
  have hdiv_le : 1 / (1 + ‖p‖) ≤ 1 / (1 + ‖P‖) :=
    one_div_le_one_div_of_le (by linarith [norm_nonneg P]) (by linarith)
  have hgap' : Submodule.subspaceGap (rightRange 𝕜 c) (LinearMap.range P.toLinearMap) <
      1 / (1 + ‖P‖) := by
    rw [hP_toLin, ← rightRange_def 𝕜 p, hpa]; exact hgap.trans_le hdiv_le
  have hcompl := ContinuousLinearMap.isCompl_of_subspaceGap_lt hP_comp hc hgap'
  rwa [hP_toLin, ← rightKer_def 𝕜 p] at hcompl

/-- For any idempotent $p \in A$ and any $q \in A$, $\delta(R_r(p), R_r(q)) \le \|p - q\|$. -/
theorem directedGap_rightRange_le_norm_sub {p q : A} (hp : IsIdempotentElem p) :
    Submodule.directedGap (rightRange 𝕜 p) (rightRange 𝕜 q) ≤ ‖p - q‖ :=
  Submodule.directedGap_le_of_infDist_le_mul_norm (norm_nonneg (p - q)) fun x hx ↦ by
    have hsub : x - q * x = (p - q) * x := by
      rw [sub_mul, (IsIdempotentElem.mem_rightRange_iff hp).mp hx]
    exact (Metric.infDist_le_dist_of_mem (mul_mem_rightRange q x)).trans
      (by rw [dist_eq_norm, hsub]; exact norm_mul_le (p - q) x)

/-- For any idempotents $p, q \in A$, $\hat{\delta}(R_r(p), R_r(q)) \le \|p - q\|$. -/
theorem subspaceGap_rightRange_le_norm_sub {p q : A}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    Submodule.subspaceGap (rightRange 𝕜 p) (rightRange 𝕜 q) ≤ ‖p - q‖ :=
  Submodule.subspaceGap_le_iff.mpr ⟨directedGap_rightRange_le_norm_sub hp,
    (directedGap_rightRange_le_norm_sub hq).trans_eq (norm_sub_rev q p)⟩

end GapAndIdempotents

/-! ### 2. Perturbation of the left prescribed idempotent $p$ -/

section LeftIdempotentBounds
open Filter Topology
variable {𝕜 A : Type*} [RCLike 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]

/-- Lower norm bound $(1 - (1 + \kappa) \|p - p'\|) \|t'\| \le \|a^{(2, l)}_{p, q}\| \|a t'\|$ for
$t' \in R_r(p')$. -/
theorem HasPQLOuterInverse.one_sub_mul_norm_le_of_mem_rightRange {a p q p' t' : A}
    (hp : IsIdempotentElem p) (ha : HasPQLOuterInverse a p q) (hp' : IsIdempotentElem p')
    (ht' : t' ∈ rightRange 𝕜 p') :
    (1 - (1 + pqlConditionNumber a p q) * ‖p - p'‖) * ‖t'‖ ≤
      ‖pqlOuterInverse a p q‖ * ‖a * t'‖ := by
  set b : A := pqlOuterInverse a p q; have hb := ha.isPQLOuterInverse_pqlOuterInverse
  set κ : ℝ := pqlConditionNumber a p q; have hκ_eq : κ = ‖a‖ * ‖b‖ := pqlConditionNumber_def a p q
  have h1κ_pos : 0 < 1 + κ := by linarith [pqlConditionNumber_nonneg a p q]
  have hbound : ∀ t ∈ (rightRange 𝕜 p : Set A),
      (‖t'‖ - ‖b‖ * ‖a * t'‖) / (1 + κ) ≤ dist t' t := fun t ht ↦ by
    have ht_le : ‖t‖ ≤ ‖b‖ * ‖a * t‖ := by
      calc ‖t‖ = ‖b * (a * t)‖ := by rw [← mul_assoc, hb.mul_left_mul_eq_of_mem_rightRange ht]
        _ ≤ ‖b‖ * ‖a * t‖ := norm_mul_le b (a * t)
    have hat_le : ‖a * t‖ ≤ ‖a * t'‖ + ‖a‖ * ‖t' - t‖ := by
      rw [show a * t = a * t' - a * (t' - t) by rw [mul_sub, sub_sub_cancel]]
      exact (norm_sub_le _ _).trans (add_le_add_right (norm_mul_le a (t' - t)) _)
    have ht'_le : ‖t'‖ ≤ ‖t‖ + ‖t' - t‖ := by
      simpa only [add_sub_cancel] using norm_add_le t (t' - t)
    have hbmul : ‖b‖ * ‖a * t‖ ≤ ‖b‖ * ‖a * t'‖ + κ * ‖t' - t‖ :=
      (mul_le_mul_of_nonneg_left hat_le (norm_nonneg b)).trans_eq (by rw [hκ_eq]; ring)
    rw [dist_eq_norm, div_le_iff₀' h1κ_pos]; linarith
  have hinf := (Metric.le_infDist ⟨0, (rightRange 𝕜 p).zero_mem⟩).mpr hbound
  have hdist_le : Metric.infDist t' (rightRange 𝕜 p : Set A) ≤ ‖p - p'‖ * ‖t'‖ :=
    (Submodule.infDist_le_subspaceGap_mul_norm ht').trans (mul_le_mul_of_nonneg_right
      ((subspaceGap_rightRange_le_norm_sub hp' hp).trans_eq (norm_sub_rev p' p)) (norm_nonneg t'))
  linarith [((div_le_iff₀' h1κ_pos).mp hinf).trans (mul_le_mul_of_nonneg_left hdist_le h1κ_pos.le)]

/-- Divided norm bound for $t' \in R_r(p')$ when $\|p - p'\| < (1 + \kappa)^{-1}$. -/
theorem HasPQLOuterInverse.norm_le_div_mul_norm_of_mem_rightRange {a p q p' t' : A}
    (hp : IsIdempotentElem p) (ha : HasPQLOuterInverse a p q) (hp' : IsIdempotentElem p')
    (hnorm : ‖p - p'‖ < 1 / (1 + pqlConditionNumber a p q)) (ht' : t' ∈ rightRange 𝕜 p') :
    ‖t'‖ ≤ ‖pqlOuterInverse a p q‖ * ‖a * t'‖ /
      (1 - (1 + pqlConditionNumber a p q) * ‖p - p'‖) := by
  have h1κ_pos : 0 < 1 + pqlConditionNumber a p q := by linarith [pqlConditionNumber_nonneg a p q]
  exact (le_div_iff₀' (sub_pos.mpr ((lt_div_iff₀' h1κ_pos).mp hnorm))).mpr
    (ha.one_sub_mul_norm_le_of_mem_rightRange hp hp' ht')

/-- Subspace-gap bound between $a R_r(p)$ and $a R_r(p')$ when $\|p - p'\| < (1 + \kappa)^{-1}$. -/
theorem HasPQLOuterInverse.subspaceGap_map_rightRange_le {a p q p' : A}
    (hp : IsIdempotentElem p) (ha : HasPQLOuterInverse a p q) (hp' : IsIdempotentElem p')
    (hnorm : ‖p - p'‖ < 1 / (1 + pqlConditionNumber a p q)) :
    Submodule.subspaceGap ((rightRange 𝕜 p).map (LinearMap.mulLeft 𝕜 a))
        ((rightRange 𝕜 p').map (LinearMap.mulLeft 𝕜 a)) ≤
      pqlConditionNumber a p q * ‖p - p'‖ /
        (1 - (1 + pqlConditionNumber a p q) * ‖p - p'‖) := by
  set b : A := pqlOuterInverse a p q; have hb := ha.isPQLOuterInverse_pqlOuterInverse
  set κ : ℝ := pqlConditionNumber a p q; have hκ_eq : κ = ‖a‖ * ‖b‖ := pqlConditionNumber_def a p q
  have hκ_nonneg : 0 ≤ κ := pqlConditionNumber_nonneg a p q
  have h1κ_pos : 0 < 1 + κ := by linarith
  have hden_pos : 0 < 1 - (1 + κ) * ‖p - p'‖ := sub_pos.mpr ((lt_div_iff₀' h1κ_pos).mp hnorm)
  set C : ℝ := κ * ‖p - p'‖ / (1 - (1 + κ) * ‖p - p'‖)
  have hC_nonneg : 0 ≤ C := div_nonneg (mul_nonneg hκ_nonneg (norm_nonneg _)) hden_pos.le
  refine Submodule.subspaceGap_le_iff.mpr
    ⟨Submodule.directedGap_le_of_infDist_le_mul_norm hC_nonneg ?_,
      Submodule.directedGap_le_of_infDist_le_mul_norm hC_nonneg ?_⟩
  · rintro _ ⟨t, ht, rfl⟩; simp only [LinearMap.mulLeft_apply]
    have hpt : t - p' * t = (p - p') * t := by
      rw [sub_mul, (IsIdempotentElem.mem_rightRange_iff hp).mp ht]
    have ht_norm : ‖t‖ ≤ ‖b‖ * ‖a * t‖ := by
      calc ‖t‖ = ‖b * (a * t)‖ := by rw [← mul_assoc, hb.mul_left_mul_eq_of_mem_rightRange ht]
        _ ≤ ‖b‖ * ‖a * t‖ := norm_mul_le b (a * t)
    have hκ_le_C : κ * ‖p - p'‖ ≤ C := (le_div_iff₀ hden_pos).mpr
      (mul_le_of_le_one_right (mul_nonneg hκ_nonneg (norm_nonneg _))
        (sub_le_self 1 (mul_nonneg h1κ_pos.le (norm_nonneg _))))
    refine (Metric.infDist_le_dist_of_mem
      (Submodule.mem_map_of_mem (mul_mem_rightRange p' t))).trans ?_
    simp only [dist_eq_norm, LinearMap.mulLeft_apply, ← mul_sub, hpt]
    exact ((norm_mul_le a _).trans (mul_le_mul_of_nonneg_left
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ht_norm (norm_nonneg _)))
      (norm_nonneg a))).trans ((by rw [hκ_eq]; ring : _ = (κ * ‖p - p'‖) * ‖a * t‖).le.trans
        (mul_le_mul_of_nonneg_right hκ_le_C (norm_nonneg _)))
  · rintro _ ⟨t', ht', rfl⟩; simp only [LinearMap.mulLeft_apply]
    have hp't' : t' - p * t' = (p' - p) * t' := by
      rw [sub_mul, (IsIdempotentElem.mem_rightRange_iff hp').mp ht']
    have ht'_bound := ha.norm_le_div_mul_norm_of_mem_rightRange hp hp' hnorm ht'
    refine (Metric.infDist_le_dist_of_mem
      (Submodule.mem_map_of_mem (mul_mem_rightRange p t'))).trans ?_
    simp only [dist_eq_norm, LinearMap.mulLeft_apply, ← mul_sub, hp't']
    have hstep1 : ‖a * ((p' - p) * t')‖ ≤ ‖a‖ * (‖p - p'‖ * ‖t'‖) :=
      (norm_mul_le a _).trans (mul_le_mul_of_nonneg_left
        (by simpa only [norm_sub_rev p' p] using norm_mul_le (p' - p) t') (norm_nonneg a))
    exact (hstep1.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ht'_bound (norm_nonneg _)) (norm_nonneg a))).trans_eq
      (by simp only [C, b, κ, hκ_eq]; ring)

/-- Closedness of $a R_r(p') \subseteq A$ in complete $A$ when $\|p - p'\| < (1 + \kappa)^{-1}$. -/
theorem HasPQLOuterInverse.isClosed_map_rightRange [CompleteSpace A] {a p q p' : A}
    (hp : IsIdempotentElem p) (ha : HasPQLOuterInverse a p q) (hp' : IsIdempotentElem p')
    (hnorm : ‖p - p'‖ < 1 / (1 + pqlConditionNumber a p q)) :
    IsClosed (((rightRange 𝕜 p').map (LinearMap.mulLeft 𝕜 a) : Submodule 𝕜 A) : Set A) := by
  refine IsSeqClosed.isClosed fun u y hu_mem hu_lim ↦ ?_
  classical
  have hex (n : ℕ) := Submodule.mem_map.mp (hu_mem n)
  let t : ℕ → A := fun n ↦ Classical.choose (hex n)
  have ht_mem (n : ℕ) : t n ∈ rightRange 𝕜 p' := (Classical.choose_spec (hex n)).1
  have hat (n : ℕ) : a * t n = u n := (Classical.choose_spec (hex n)).2
  set C : ℝ := ‖pqlOuterInverse a p q‖ / (1 - (1 + pqlConditionNumber a p q) * ‖p - p'‖)
  have h1κ_pos : 0 < 1 + pqlConditionNumber a p q := by linarith [pqlConditionNumber_nonneg a p q]
  have hC_nonneg : 0 ≤ C :=
    div_nonneg (norm_nonneg _) (sub_pos.mpr ((lt_div_iff₀' h1κ_pos).mp hnorm)).le
  have ht_lip (m n : ℕ) : dist (t m) (t n) ≤ C * dist (u m) (u n) := by
    rw [dist_eq_norm, dist_eq_norm]
    have hbound := ha.norm_le_div_mul_norm_of_mem_rightRange hp hp' hnorm
      ((rightRange 𝕜 p').sub_mem (ht_mem m) (ht_mem n))
    rw [mul_sub, hat m, hat n] at hbound
    exact hbound.trans_eq ((div_eq_mul_inv _ _).trans (by ring))
  have ht_cauchy : CauchySeq t := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    have hC1_pos : 0 < C + 1 := by linarith
    have hδ_pos : 0 < ε / (C + 1) := div_pos hε hC1_pos
    rcases Metric.cauchySeq_iff.mp hu_lim.cauchySeq (ε / (C + 1)) hδ_pos with ⟨N_idx, hN⟩
    exact ⟨N_idx, fun m hm n hn ↦ ((ht_lip m n).trans
      (mul_le_mul_of_nonneg_left (hN m hm n hn).le hC_nonneg)).trans_lt
        ((mul_lt_mul_of_pos_right (lt_add_one C) hδ_pos).trans_eq (mul_div_cancel₀ ε hC1_pos.ne'))⟩
  rcases cauchySeq_tendsto_of_complete ht_cauchy with ⟨t_lim, ht_lim⟩
  have ht_lim_mem :=
    (IsIdempotentElem.isClosed_rightRange (𝕜 := 𝕜) hp').mem_of_tendsto ht_lim
      (Eventually.of_forall ht_mem)
  have hat_lim : Tendsto (fun n : ℕ ↦ a * t n) atTop (𝓝 (a * t_lim)) :=
    ((continuous_const_mul a).tendsto t_lim).comp ht_lim
  simp_rw [hat] at hat_lim
  exact tendsto_nhds_unique hu_lim hat_lim ▸ Submodule.mem_map_of_mem ht_lim_mem

/-- Kernel disjointness $K_r(a) \cap R_r(p') = \{0\}$ when $\|p - p'\| < (1 + \kappa)^{-1}$. -/
theorem HasPQLOuterInverse.rightKer_inf_rightRange_eq_bot {a p q p' : A}
    (hp : IsIdempotentElem p) (ha : HasPQLOuterInverse a p q) (hp' : IsIdempotentElem p')
    (hnorm : ‖p - p'‖ < 1 / (1 + pqlConditionNumber a p q)) :
    rightKer 𝕜 a ⊓ rightRange 𝕜 p' = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun x hx ↦ by
    rcases Submodule.mem_inf.mp hx with ⟨hax, hxp'⟩
    have hle := ha.norm_le_div_mul_norm_of_mem_rightRange hp hp' hnorm hxp'
    rw [mem_rightKer_iff.mp hax, norm_zero, mul_zero, zero_div] at hle
    exact norm_le_zero_iff.mp hle

/-- Closedness of $a R_r(p')$ and $K_r(a) \cap R_r(p') = ⊥$ for $\|p - p'\| < (1 + \kappa)^{-1}$. -/
theorem HasPQLOuterInverse.isClosed_map_rightRange_and_inf_eq_bot [CompleteSpace A] {a p q p' : A}
    (hp : IsIdempotentElem p) (ha : HasPQLOuterInverse a p q) (hp' : IsIdempotentElem p')
    (hnorm : ‖p - p'‖ < 1 / (1 + pqlConditionNumber a p q)) :
    IsClosed (((rightRange 𝕜 p').map (LinearMap.mulLeft 𝕜 a) : Submodule 𝕜 A) : Set A) ∧
      rightKer 𝕜 a ⊓ rightRange 𝕜 p' = ⊥ :=
  ⟨ha.isClosed_map_rightRange hp hp' hnorm, ha.rightKer_inf_rightRange_eq_bot hp hp' hnorm⟩

end LeftIdempotentBounds

private lemma norm_sub_lt_inv_one_add_of_lt_inv_sq {A : Type*} [NormedRing A] {a p q p' : A}
    (hnorm : ‖p - p'‖ < 1 / (1 + pqlConditionNumber a p q) ^ 2) :
    ‖p - p'‖ < 1 / (1 + pqlConditionNumber a p q) := by
  have h1κ_ge : 1 ≤ 1 + pqlConditionNumber a p q := by linarith [pqlConditionNumber_nonneg a p q]
  exact hnorm.trans_le (one_div_le_one_div_of_le (by positivity) (by nlinarith))
private lemma one_sub_one_add_mul_norm_sub_pos {A : Type*} [NormedRing A] {a p q p' : A}
    (hnorm : ‖p - p'‖ < 1 / (1 + pqlConditionNumber a p q) ^ 2) :
    0 < 1 - (1 + pqlConditionNumber a p q) * ‖p' - p‖ := by
  have h1κ_pos : 0 < 1 + pqlConditionNumber a p q := by linarith [pqlConditionNumber_nonneg a p q]
  rw [norm_sub_rev p' p]
  exact sub_pos.mpr ((lt_div_iff₀' h1κ_pos).mp (norm_sub_lt_inv_one_add_of_lt_inv_sq hnorm))

/-- Existence of $a^{(2, l)}_{p', q}$ in complete $A$ when $\|p - p'\| < (1 + \kappa)^{-2}$. -/
theorem HasPQLOuterInverse.hasPQLOuterInverse_of_norm_sub_left_lt {𝕜 A : Type*} [RCLike 𝕜]
    [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {a p q p' : A}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (ha : HasPQLOuterInverse a p q)
    (hp' : IsIdempotentElem p') (hnorm : ‖p - p'‖ < 1 / (1 + pqlConditionNumber a p q) ^ 2) :
    HasPQLOuterInverse a p' q := by
  have hnorm1 := norm_sub_lt_inv_one_add_of_lt_inv_sq hnorm
  set b : A := pqlOuterInverse a p q; have hb := ha.isPQLOuterInverse_pqlOuterInverse
  set κ : ℝ := pqlConditionNumber a p q
  have h1κ_pos : 0 < 1 + κ := by linarith [pqlConditionNumber_nonneg a p q]
  have hden_pos : 0 < 1 - (1 + κ) * ‖p - p'‖ := sub_pos.mpr ((lt_div_iff₀' h1κ_pos).mp hnorm1)
  have hfrac_lt : κ * ‖p - p'‖ / (1 - (1 + κ) * ‖p - p'‖) < 1 / (1 + κ) := by
    rw [div_lt_div_iff₀ hden_pos h1κ_pos]
    nlinarith [(lt_div_iff₀' (sq_pos_of_pos h1κ_pos)).mp hnorm]
  have hdiv_le : 1 / (1 + κ) ≤ 1 / (1 + ‖a * b‖) :=
    one_div_le_one_div_of_le (by linarith [norm_nonneg (a * b)])
      (by linarith [norm_mul_pqlOuterInverse_le_pqlConditionNumber a p q])
  have hclosed : IsClosed (rightRange 𝕜 (a * p') : Set A) := by
    rw [← map_mulLeft_rightRange (𝕜 := 𝕜) a p']; exact ha.isClosed_map_rightRange hp hp' hnorm1
  have hgap_ab : Submodule.subspaceGap (rightRange 𝕜 (a * p')) (rightRange 𝕜 (a * b)) <
      1 / (1 + ‖a * b‖) := by
    rw [← map_mulLeft_rightRange (𝕜 := 𝕜) a p', hb.rightRange_mul_right 𝕜,
      Submodule.subspaceGap_comm]
    exact ((ha.subspaceGap_map_rightRange_le (𝕜 := 𝕜) hp hp' hnorm1).trans_lt hfrac_lt).trans_le
      hdiv_le
  have hcompl_ab := isCompl_rightRange_rightKer_of_subspaceGap_lt
    hb.isIdempotentElem_mul_right rfl hclosed hgap_ab
  rw [← map_mulLeft_rightRange (𝕜 := 𝕜) a p', hb.rightKer_mul_right 𝕜] at hcompl_ab
  exact (hasPQLOuterInverse_iff_ker_inf_eq_bot_and_isCompl (𝕜 := 𝕜) hp' hq).mpr
    ⟨ha.rightKer_inf_rightRange_eq_bot hp hp' hnorm1, hcompl_ab⟩

/-- Absolute perturbation bound for $a^{(2, l)}_{p', q} - a^{(2, l)}_{p, q}$. -/
theorem HasPQLOuterInverse.norm_pqlOuterInverse_sub_left_le {𝕜 A : Type*} [RCLike 𝕜]
    [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {a p q p' : A}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (ha : HasPQLOuterInverse a p q)
    (hp' : IsIdempotentElem p') (hnorm : ‖p - p'‖ < 1 / (1 + pqlConditionNumber a p q) ^ 2) :
    ‖pqlOuterInverse a p' q - pqlOuterInverse a p q‖ ≤
      (1 + pqlConditionNumber a p q) * ‖p' - p‖ /
        (1 - (1 + pqlConditionNumber a p q) * ‖p' - p‖) * ‖pqlOuterInverse a p q‖ := by
  have ha' := ha.hasPQLOuterInverse_of_norm_sub_left_lt (𝕜 := 𝕜) hp hq hp' hnorm
  set b : A := pqlOuterInverse a p q; set b' : A := pqlOuterInverse a p' q
  have hb := ha.isPQLOuterInverse_pqlOuterInverse
  have hb' := ha'.isPQLOuterInverse_pqlOuterInverse
  set κ : ℝ := pqlConditionNumber a p q
  have h1κ_pos : 0 < 1 + κ := by linarith [pqlConditionNumber_nonneg a p q]
  have hbab' : b * a * b' = b := by
    have hmem : 1 - a * b' ∈ rightKer 𝕜 b := by
      rw [hb.rightKer_eq 𝕜, ← hb'.rightRange_one_sub_mul_right 𝕜]; exact self_mem_rightRange _
    have hzero : b * (1 - a * b') = 0 := mem_rightKer_iff.mp hmem
    rw [mul_sub, mul_one, ← mul_assoc, sub_eq_zero] at hzero; exact hzero.symm
  have hba_le : ‖b * a‖ ≤ κ := norm_pqlOuterInverse_mul_le_pqlConditionNumber a p q
  have hpoint : ∀ y ∈ (rightRange 𝕜 p : Set A), ‖b' - b‖ / (1 + κ) ≤ dist b' y := fun y hy ↦ by
    have hdiff : b' - b = (b' - y) - (b * a) * (b' - y) := by
      rw [mul_sub, hbab', hb.mul_left_mul_eq_of_mem_rightRange hy, sub_sub_sub_cancel_right]
    rw [dist_eq_norm, div_le_iff₀' h1κ_pos, congrArg norm hdiff]
    exact ((norm_sub_le _ _).trans (add_le_add_right
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hba_le (norm_nonneg _))) _)).trans_eq
      (by ring)
  have hinf := (Metric.le_infDist ⟨0, (rightRange 𝕜 p).zero_mem⟩).mpr hpoint
  have hdist_le : Metric.infDist b' (rightRange 𝕜 p : Set A) ≤ ‖p' - p‖ * ‖b'‖ :=
    (Submodule.infDist_le_subspaceGap_mul_norm (hb'.rightRange_eq 𝕜 ▸ self_mem_rightRange b')).trans
      (mul_le_mul_of_nonneg_right (subspaceGap_rightRange_le_norm_sub hp' hp) (norm_nonneg b'))
  have hb'_tri : ‖b'‖ ≤ ‖b‖ + ‖b' - b‖ := by
    simpa only [add_sub_cancel] using norm_add_le b (b' - b)
  have hcomb : ‖b' - b‖ ≤ (1 + κ) * (‖p' - p‖ * (‖b‖ + ‖b' - b‖)) :=
    (((div_le_iff₀' h1κ_pos).mp hinf).trans (mul_le_mul_of_nonneg_left hdist_le h1κ_pos.le)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb'_tri (norm_nonneg _)) h1κ_pos.le)
  have hlin : (1 - (1 + κ) * ‖p' - p‖) * ‖b' - b‖ ≤ ((1 + κ) * ‖p' - p‖) * ‖b‖ := by
    linarith [show (1 + κ) * (‖p' - p‖ * (‖b‖ + ‖b' - b‖)) =
      ((1 + κ) * ‖p' - p‖) * ‖b‖ + ((1 + κ) * ‖p' - p‖) * ‖b' - b‖ by ring]
  rw [div_mul_eq_mul_div]; exact (le_div_iff₀' (one_sub_one_add_mul_norm_sub_pos hnorm)).mpr hlin

/-- Relative perturbation bound for $a^{(2, l)}_{p', q}$ when $\|p - p'\| < (1 + \kappa)^{-2}$. -/
theorem HasPQLOuterInverse.norm_pqlOuterInverse_sub_left_div_le {𝕜 A : Type*} [RCLike 𝕜]
    [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {a p q p' : A}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (ha : HasPQLOuterInverse a p q)
    (hp' : IsIdempotentElem p') (hnorm : ‖p - p'‖ < 1 / (1 + pqlConditionNumber a p q) ^ 2) :
    ‖pqlOuterInverse a p' q - pqlOuterInverse a p q‖ / ‖pqlOuterInverse a p q‖ ≤
      (1 + pqlConditionNumber a p q) * ‖p' - p‖ /
        (1 - (1 + pqlConditionNumber a p q) * ‖p' - p‖) := by
  have h1κ_pos : 0 < 1 + pqlConditionNumber a p q := by linarith [pqlConditionNumber_nonneg a p q]
  exact div_le_of_le_mul₀ (norm_nonneg _) (div_nonneg (mul_nonneg h1κ_pos.le (norm_nonneg _))
    (one_sub_one_add_mul_norm_sub_pos hnorm).le)
    (ha.norm_pqlOuterInverse_sub_left_le (𝕜 := 𝕜) hp hq hp' hnorm)

/-- Upper norm bound for $a^{(2, l)}_{p', q}$ when $\|p - p'\| < (1 + \kappa)^{-2}$. -/
theorem HasPQLOuterInverse.norm_pqlOuterInverse_left_le {𝕜 A : Type*} [RCLike 𝕜]
    [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {a p q p' : A}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (ha : HasPQLOuterInverse a p q)
    (hp' : IsIdempotentElem p') (hnorm : ‖p - p'‖ < 1 / (1 + pqlConditionNumber a p q) ^ 2) :
    ‖pqlOuterInverse a p' q‖ ≤
      ‖pqlOuterInverse a p q‖ / (1 - (1 + pqlConditionNumber a p q) * ‖p' - p‖) := by
  have hden_pos := one_sub_one_add_mul_norm_sub_pos hnorm
  have hsub := ha.norm_pqlOuterInverse_sub_left_le (𝕜 := 𝕜) hp hq hp' hnorm
  set b : A := pqlOuterInverse a p q
  exact ((by simpa only [add_sub_cancel] using norm_add_le b (pqlOuterInverse a p' q - b) :
      ‖pqlOuterInverse a p' q‖ ≤ _).trans (add_le_add_right hsub ‖b‖)).trans_eq
    (by field_simp [hden_pos.ne']; ring)

/-- Combined left-idempotent perturbation theorem when $\|p - p'\| < (1 + \kappa)^{-2}$. -/
theorem HasPQLOuterInverse.perturbation_left {𝕜 A : Type*} [RCLike 𝕜]
    [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {a p q p' : A}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (ha : HasPQLOuterInverse a p q)
    (hp' : IsIdempotentElem p') (hnorm : ‖p - p'‖ < 1 / (1 + pqlConditionNumber a p q) ^ 2) :
    HasPQLOuterInverse a p' q ∧
      ‖pqlOuterInverse a p' q - pqlOuterInverse a p q‖ / ‖pqlOuterInverse a p q‖ ≤
        (1 + pqlConditionNumber a p q) * ‖p' - p‖ /
          (1 - (1 + pqlConditionNumber a p q) * ‖p' - p‖) ∧
      ‖pqlOuterInverse a p' q‖ ≤
        ‖pqlOuterInverse a p q‖ / (1 - (1 + pqlConditionNumber a p q) * ‖p' - p‖) :=
  ⟨ha.hasPQLOuterInverse_of_norm_sub_left_lt (𝕜 := 𝕜) hp hq hp' hnorm,
    ha.norm_pqlOuterInverse_sub_left_div_le (𝕜 := 𝕜) hp hq hp' hnorm,
    ha.norm_pqlOuterInverse_left_le (𝕜 := 𝕜) hp hq hp' hnorm⟩

/-! ### 3. Algebraic $(1, 5)$-inverse and inner-inverse representations -/

section OneFiveRepresentations
variable {𝕜 A : Type*} [CommSemiring 𝕜] [Ring A] [Algebra 𝕜 A]

private lemma mul_mul_pqlOuterInverse_eq {a p q w : A} (hkw : rightKer 𝕜 w = rightRange 𝕜 q)
    (ha : HasPQLOuterInverse a p q) : w * a * pqlOuterInverse a p q = w := by
  have hb := ha.isPQLOuterInverse_pqlOuterInverse
  have hmem : 1 - a * pqlOuterInverse a p q ∈ rightKer 𝕜 w := by
    rw [hkw, ← hb.rightRange_one_sub_mul_right 𝕜]; exact self_mem_rightRange _
  have hzero : w * (1 - a * pqlOuterInverse a p q) = 0 := mem_rightKer_iff.mp hmem
  rw [mul_sub, mul_one, ← mul_assoc, sub_eq_zero] at hzero; exact hzero.symm
private lemma exists_bridge_identities {a p q w : A} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) (hrw : rightRange 𝕜 w = rightRange 𝕜 p)
    (hkw : rightKer 𝕜 w = rightRange 𝕜 q) (ha : HasPQLOuterInverse a p q) :
    ∃ s : A, w * s * pqlOuterInverse a p q = pqlOuterInverse a p q ∧
      pqlOuterInverse a p q * s * w = pqlOuterInverse a p q ∧
      pqlOuterInverse a p q * a * w = w ∧ w * a * pqlOuterInverse a p q = w := by
  set b : A := pqlOuterInverse a p q; have hb := ha.isPQLOuterInverse_pqlOuterInverse
  have hpw : p * w = w := (IsIdempotentElem.mem_rightRange_iff hp).mp (hrw ▸ self_mem_rightRange w)
  have hw1q : w * (1 - q) = w := by
    rw [mul_sub, mul_one, mem_rightKer_iff.mp (hkw.symm ▸ self_mem_rightRange q), sub_zero]
  rcases mem_rightRange_iff.mp (hrw.symm ▸ self_mem_rightRange p) with ⟨s₀, hs₀⟩
  set s : A := (1 - q) * s₀ * p
  have hws : w * s = p := by simp only [s, ← mul_assoc, hw1q, hs₀, hp.eq]
  have hker : s * w - (1 - q) ∈ rightRange 𝕜 q := by
    rw [← hkw, mem_rightKer_iff, mul_sub, ← mul_assoc w s w, hws, hpw, hw1q, sub_self]
  have h1q_diff : (1 - q) * (s * w - (1 - q)) = 0 := by
    rw [sub_mul, one_mul, (IsIdempotentElem.mem_rightRange_iff hq).mp hker, sub_self]
  have h1qs : (1 - q) * s = s := by simp only [s, ← mul_assoc, hq.one_sub.eq]
  rw [mul_sub, ← mul_assoc (1 - q) s w, h1qs, hq.one_sub.eq, sub_eq_zero] at h1q_diff
  have hpb : p * b = b :=
    (IsIdempotentElem.mem_rightRange_iff hp).mp (hb.rightRange_eq 𝕜 ▸ self_mem_rightRange b)
  exact ⟨s, by rw [hws, hpb], by rw [mul_assoc, h1q_diff, hb.mul_one_sub_idempotent_right],
    hb.mul_left_mul_eq_of_mem_rightRange (hrw ▸ self_mem_rightRange w),
    mul_mul_pqlOuterInverse_eq hkw ha⟩

private lemma isPQLOuterInverse_mul_of_isOneFiveInverse {a p q w z : A}
    (hrw : rightRange 𝕜 w = rightRange 𝕜 p) (hkw : rightKer 𝕜 w = rightRange 𝕜 q)
    (hz : IsOneFiveInverse (a * w) z) (hker : rightKer 𝕜 a ⊓ rightRange 𝕜 w = ⊥) :
    IsPQLOuterInverse a p q (w * z) := by
  have hwzaw : (w * z) * (a * w) = w := by
    have ha_zero : a * ((w * z) * (a * w) - w) = 0 := by
      rw [mul_sub, show a * ((w * z) * (a * w)) = (a * w) * z * (a * w) by simp only [mul_assoc],
        hz.inner_eq, sub_self]
    have hmem_w : (w * z) * (a * w) - w ∈ rightRange 𝕜 w :=
      mem_rightRange_iff.mpr ⟨z * (a * w) - 1, by rw [mul_sub, mul_one]; simp only [mul_assoc]⟩
    exact sub_eq_zero.mp ((Submodule.mem_bot 𝕜).mp
      (hker ▸ Submodule.mem_inf.mpr ⟨mem_rightKer_iff.mpr ha_zero, hmem_w⟩))
  refine (isPQLOuterInverse_iff_submodule 𝕜).mpr
    ⟨by rw [show (w * z) * a * (w * z) = ((w * z) * (a * w)) * z by simp only [mul_assoc], hwzaw],
      hrw ▸ le_antisymm (rightRange_mul_le w z) (rightRange_le_iff.mpr ⟨a * w, hwzaw⟩), ?_⟩
  rw [← hkw]; ext x; rw [mem_rightKer_iff, mem_rightKer_iff]
  refine ⟨fun hwzx ↦ ?_, fun hwx ↦ ?_⟩
  · have hawx : a * (w * x) = 0 := by
      rw [show a * (w * x) = ((a * w) * (a * w) * z) * x by rw [hz.sq_mul_eq_self, mul_assoc],
        show ((a * w) * (a * w) * z) * x = (a * w * a) * (w * z * x) by simp only [mul_assoc],
        hwzx, mul_zero]
    exact (Submodule.mem_bot 𝕜).mp
      (hker ▸ Submodule.mem_inf.mpr ⟨mem_rightKer_iff.mpr hawx, mul_mem_rightRange w x⟩)
  · have hawzx : a * (w * z * x) = 0 := by
      rw [show a * (w * z * x) = ((a * w) * z) * x by simp only [mul_assoc], hz.commute.eq,
        show (z * (a * w)) * x = z * a * (w * x) by simp only [mul_assoc], hwx, mul_zero]
    exact (Submodule.mem_bot 𝕜).mp (hker ▸ Submodule.mem_inf.mpr
      ⟨mem_rightKer_iff.mpr hawzx, mem_rightRange_iff.mpr ⟨z * x, (mul_assoc w z x).symm⟩⟩)
private lemma isPQLOuterInverse_of_isOneFiveInverse_mul {a p q w y : A}
    (hrw : rightRange 𝕜 w = rightRange 𝕜 p) (hkw : rightKer 𝕜 w = rightRange 𝕜 q)
    (hy : IsOneFiveInverse (w * a) y) (hrwa : rightRange 𝕜 w = rightRange 𝕜 (w * a)) :
    IsPQLOuterInverse a p q (y * w) := by
  have hway_act : ∀ t ∈ rightRange 𝕜 w, (w * a) * y * t = t := fun t ht ↦ by
    rcases mem_rightRange_iff.mp (hrwa ▸ ht) with ⟨u, rfl⟩
    simpa only [mul_assoc] using congrArg (· * u) hy.inner_eq
  have hwayw : (w * a) * y * w = w := hway_act w (self_mem_rightRange w)
  have hywaw : (y * w) * (a * w) = w := by
    rw [show (y * w) * (a * w) = (y * (w * a)) * w by simp only [mul_assoc],
      hy.commute.symm.eq, hwayw]
  rcases mem_rightRange_iff.mp (hrwa ▸ self_mem_rightRange w) with ⟨r, hr⟩
  have hyw_mem : y * w ∈ rightRange 𝕜 w := mem_rightRange_iff.mpr ⟨a * y * r, by
    rw [show w * (a * y * r) = ((w * a) * y) * r by simp only [mul_assoc], hy.commute.eq,
      mul_assoc, hr]⟩
  refine (isPQLOuterInverse_iff_submodule 𝕜).mpr
    ⟨by rw [show (y * w) * a * (y * w) = y * ((w * a) * y * w) by simp only [mul_assoc], hwayw],
      hrw ▸ le_antisymm (fun _ hx ↦ by
          rcases mem_rightRange_iff.mp hx with ⟨u, rfl⟩
          exact mul_mem_rightRange_of_mem hyw_mem u)
        (rightRange_le_iff.mpr ⟨a * w, hywaw⟩), ?_⟩
  rw [← hkw]; ext x; rw [mem_rightKer_iff, mem_rightKer_iff]
  refine ⟨fun hywx ↦ ?_, fun hwx ↦ by rw [mul_assoc, hwx, mul_zero]⟩
  rw [← hway_act (w * x) (mul_mem_rightRange w x),
    show (w * a) * y * (w * x) = w * a * ((y * w) * x) by simp only [mul_assoc], hywx, mul_zero]

/-- Three-way `List.TFAE` equivalence for `HasPQLOuterInverse a p q` via $(1, 5)$-inverses of
$a w$ and $w a$ when $R_r(w) = R_r(p)$ and $K_r(w) = R_r(q)$. -/
theorem hasPQLOuterInverse_oneFiveInverse_tfae {a p q w : A}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (hrw : rightRange 𝕜 w = rightRange 𝕜 p) (hkw : rightKer 𝕜 w = rightRange 𝕜 q) :
    List.TFAE [HasPQLOuterInverse a p q,
      HasOneFiveInverse (a * w) ∧ rightKer 𝕜 a ⊓ rightRange 𝕜 w = ⊥,
      HasOneFiveInverse (w * a) ∧ rightRange 𝕜 w = rightRange 𝕜 (w * a)] := by
  tfae_have 1 → 2 := fun ha ↦ by
    rcases exists_bridge_identities hp hq hrw hkw ha with ⟨s, hwsb, hbsw, hbaw, hwab⟩
    set b : A := pqlOuterInverse a p q; set g : A := a * b * s * b
    have hawg : (a * w) * g = a * b := by
      rw [show (a * w) * g = a * (w * a * b) * s * b by simp only [g, mul_assoc],
        hwab, mul_assoc a w, mul_assoc a (w * s) b, hwsb]
    have hgaw : g * (a * w) = a * b := by
      rw [show g * (a * w) = a * b * s * (b * a * w) by simp only [g, mul_assoc],
        hbaw, mul_assoc a b, mul_assoc a (b * s) w, hbsw]
    refine ⟨⟨g, ?_, hawg.trans hgaw.symm⟩,
      hrw.symm ▸ ((hasPQLOuterInverse_iff_ker_inf_eq_bot_and_isCompl (𝕜 := 𝕜) hp hq).mp ha).1⟩
    rw [hawg, mul_assoc a b (a * w), ← mul_assoc b a w, hbaw]
  tfae_have 2 → 1 := fun ⟨⟨z, hz⟩, hker⟩ ↦
    ⟨w * z, isPQLOuterInverse_mul_of_isOneFiveInverse hrw hkw hz hker⟩
  tfae_have 1 → 3 := fun ha ↦ by
    rcases exists_bridge_identities hp hq hrw hkw ha with ⟨s, hwsb, hbsw, hbaw, hwab⟩
    set b : A := pqlOuterInverse a p q; set h : A := b * s * b * a
    have hwah : (w * a) * h = b * a := by
      rw [show (w * a) * h = (w * a * b) * s * b * a by simp only [h, mul_assoc], hwab, hwsb]
    have hhwa : h * (w * a) = b * a := by
      rw [show h * (w * a) = b * s * (b * a * w) * a by simp only [h, mul_assoc], hbaw, hbsw]
    refine ⟨⟨h, ?_, hwah.trans hhwa.symm⟩,
      le_antisymm (rightRange_le_iff.mpr ⟨b, hwab⟩) (rightRange_mul_le w a)⟩
    rw [hwah, ← mul_assoc (b * a) w a, hbaw]
  tfae_have 3 → 1 := fun ⟨⟨y, hy⟩, hrwa⟩ ↦
    ⟨y * w, isPQLOuterInverse_of_isOneFiveInverse_mul hrw hkw hy hrwa⟩
  tfae_finish

/-- Equivalence of `HasPQLOuterInverse a p q` with $(a w)^{(1, 5)}$ and $K_r(a) \cap R_r(w) = ⊥$. -/
theorem hasPQLOuterInverse_iff_hasOneFiveInverse_mul {a p q w : A} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) (hrw : rightRange 𝕜 w = rightRange 𝕜 p)
    (hkw : rightKer 𝕜 w = rightRange 𝕜 q) :
    HasPQLOuterInverse a p q ↔ HasOneFiveInverse (a * w) ∧ rightKer 𝕜 a ⊓ rightRange 𝕜 w = ⊥ :=
  (hasPQLOuterInverse_oneFiveInverse_tfae hp hq hrw hkw).out 1 2

/-- Equivalence between `HasPQLOuterInverse a p q` and $(w a)^{(1, 5)}$ with $R_r(w) = R_r(w a)$. -/
theorem hasPQLOuterInverse_iff_mul_hasOneFiveInverse {a p q w : A} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) (hrw : rightRange 𝕜 w = rightRange 𝕜 p)
    (hkw : rightKer 𝕜 w = rightRange 𝕜 q) :
    HasPQLOuterInverse a p q ↔ HasOneFiveInverse (w * a) ∧ rightRange 𝕜 w = rightRange 𝕜 (w * a) :=
  (hasPQLOuterInverse_oneFiveInverse_tfae hp hq hrw hkw).out 1 3

/-- Von Neumann regularity of $w a w$ when $a^{(2, l)}_{p, q}$ exists. -/
theorem HasPQLOuterInverse.isVonNeumannRegularElem_mul_mul {a p q w : A} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) (hrw : rightRange 𝕜 w = rightRange 𝕜 p)
    (hkw : rightKer 𝕜 w = rightRange 𝕜 q) (ha : HasPQLOuterInverse a p q) :
    IsVonNeumannRegularElem (w * a * w) := by
  rcases exists_bridge_identities hp hq hrw hkw ha with ⟨s, hwsb, hbsw, _, hwab⟩
  refine ⟨s * pqlOuterInverse a p q * s, isInnerInverse_iff.mpr ?_⟩
  rw [show (w * a * w) * (s * pqlOuterInverse a p q * s) * (w * a * w) =
    w * a * ((w * s * pqlOuterInverse a p q) * s * w) * a * w by simp only [mul_assoc],
    hwsb, hbsw, hwab]

/-- Universal representation $a^{(2, l)}_{p, q} = y w$ for any $(1, 5)$-inverse $y$ of $w a$. -/
theorem HasPQLOuterInverse.pqlOuterInverse_eq_mul_of_isOneFiveInverse {a p q w y : A}
    (hrw : rightRange 𝕜 w = rightRange 𝕜 p) (hkw : rightKer 𝕜 w = rightRange 𝕜 q)
    (ha : HasPQLOuterInverse a p q) (hy : IsOneFiveInverse (w * a) y) :
    pqlOuterInverse a p q = y * w :=
  (isPQLOuterInverse_of_isOneFiveInverse_mul hrw hkw hy
    (le_antisymm (rightRange_le_iff.mpr ⟨pqlOuterInverse a p q, mul_mul_pqlOuterInverse_eq hkw ha⟩)
      (rightRange_mul_le w a))).eq_pqlOuterInverse.symm

/-- Universal representation $a^{(2, l)}_{p, q} = w z$ for any $(1, 5)$-inverse $z$ of $a w$. -/
theorem HasPQLOuterInverse.pqlOuterInverse_eq_of_isOneFiveInverse_mul {a p q w z : A}
    (hrw : rightRange 𝕜 w = rightRange 𝕜 p) (hkw : rightKer 𝕜 w = rightRange 𝕜 q)
    (ha : HasPQLOuterInverse a p q) (hz : IsOneFiveInverse (a * w) z) :
    pqlOuterInverse a p q = w * z := by
  have hb := ha.isPQLOuterInverse_pqlOuterInverse
  have hker : rightKer 𝕜 a ⊓ rightRange 𝕜 w = ⊥ := (Submodule.eq_bot_iff _).mpr fun x hx ↦ by
    rcases Submodule.mem_inf.mp hx with ⟨hax, hxw⟩
    have hxp : x ∈ rightRange 𝕜 p := hrw ▸ hxw
    rw [← hb.mul_left_mul_eq_of_mem_rightRange hxp, mul_assoc, mem_rightKer_iff.mp hax, mul_zero]
  exact (isPQLOuterInverse_mul_of_isOneFiveInverse hrw hkw hz hker).eq_pqlOuterInverse.symm

/-- Universal representation $a^{(2, l)}_{p, q} = w u w$ for any inner inverse $u$ of $w a w$. -/
theorem HasPQLOuterInverse.pqlOuterInverse_eq_of_isInnerInverse_mul_mul {a p q w u : A}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (hrw : rightRange 𝕜 w = rightRange 𝕜 p)
    (hkw : rightKer 𝕜 w = rightRange 𝕜 q) (ha : HasPQLOuterInverse a p q)
    (hu : IsInnerInverse (w * a * w) u) : pqlOuterInverse a p q = w * u * w := by
  rcases exists_bridge_identities hp hq hrw hkw ha with ⟨s, hwsb, hbsw, hbaw, hwab⟩
  set c : A := w * u * w
  have hbac : pqlOuterInverse a p q * a * c = c := by
    rw [show pqlOuterInverse a p q * a * c = (pqlOuterInverse a p q * a * w) * u * w by
      simp only [c, mul_assoc], hbaw]
  have hcab : c * a * pqlOuterInverse a p q = c := by
    rw [show c * a * pqlOuterInverse a p q = w * u * (w * a * pqlOuterInverse a p q) by
      simp only [c, mul_assoc], hwab]
  calc pqlOuterInverse a p q
      = (pqlOuterInverse a p q * s) * (w * a * w) * (s * pqlOuterInverse a p q) := by
          rw [show (pqlOuterInverse a p q * s) * (w * a * w) * (s * pqlOuterInverse a p q) =
            (pqlOuterInverse a p q * s * w) * a * (w * s * pqlOuterInverse a p q) by
              simp only [mul_assoc], hbsw, hwsb]
          exact ha.isPQLOuterInverse_pqlOuterInverse.mul_self.symm
    _ = (pqlOuterInverse a p q * s * w) * a * c * a * (w * s * pqlOuterInverse a p q) := by
          rw [← hu.eq]; simp only [c, mul_assoc]
    _ = c := by rw [hbsw, hwsb, hbac, hcab]

/-- Identities $a^{(2, l)}_{p, q} = (w a)^{(1, 5)} w = w (a w)^{(1, 5)} = w (w a w)^- w$. -/
theorem HasPQLOuterInverse.pqlOuterInverse_eq_oneFiveInverse_and_innerInverse {a p q w : A}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (hrw : rightRange 𝕜 w = rightRange 𝕜 p)
    (hkw : rightKer 𝕜 w = rightRange 𝕜 q) (ha : HasPQLOuterInverse a p q) :
    pqlOuterInverse a p q = oneFiveInverse (w * a) * w ∧
      pqlOuterInverse a p q = w * oneFiveInverse (a * w) ∧
      pqlOuterInverse a p q = w * innerInverse (w * a * w) * w := by
  have haw := ((hasPQLOuterInverse_iff_hasOneFiveInverse_mul hp hq hrw hkw).mp ha).1
  have hwa := ((hasPQLOuterInverse_iff_mul_hasOneFiveInverse hp hq hrw hkw).mp ha).1
  have hreg := ha.isVonNeumannRegularElem_mul_mul hp hq hrw hkw
  exact ⟨ha.pqlOuterInverse_eq_mul_of_isOneFiveInverse hrw hkw hwa.isOneFiveInverse_oneFiveInverse,
    ha.pqlOuterInverse_eq_of_isOneFiveInverse_mul hrw hkw haw.isOneFiveInverse_oneFiveInverse,
    ha.pqlOuterInverse_eq_of_isInnerInverse_mul_mul hp hq hrw hkw hreg.isInnerInverse_innerInverse⟩

end OneFiveRepresentations

/-! ### 4. Perturbation of the right prescribed idempotent $q$ and counterexample -/

private lemma norm_one_sub_mul_pqlOuterInverse_le {A : Type*} [NormedRing A] [NormOneClass A]
    (a p q : A) : ‖1 - a * pqlOuterInverse a p q‖ ≤ 1 + pqlConditionNumber a p q := by
  refine (norm_sub_le 1 _).trans ?_; rw [norm_one]
  exact add_le_add_right (norm_mul_pqlOuterInverse_le_pqlConditionNumber a p q) 1
private lemma one_sub_cond_mul_norm_sub_pos {A : Type*} [NormedRing A] {a p q q' : A}
    (hnorm : ‖q - q'‖ < 1 / (2 + pqlConditionNumber a p q)) :
    0 < 1 - pqlConditionNumber a p q * ‖q - q'‖ := by
  have hκ_nonneg : 0 ≤ pqlConditionNumber a p q := pqlConditionNumber_nonneg a p q
  nlinarith [(lt_div_iff₀' (by linarith)).mp hnorm, norm_nonneg (q - q')]

/-- Existence of $a^{(2, l)}_{p, q'}$ in complete unital $A$ if $\|q - q'\| < (2 + \kappa)^{-1}$. -/
theorem HasPQLOuterInverse.hasPQLOuterInverse_of_norm_sub_right_lt {𝕜 A : Type*} [RCLike 𝕜]
    [NormedRing A] [NormOneClass A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {a p q q' : A}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (ha : HasPQLOuterInverse a p q)
    (hq' : IsIdempotentElem q') (hnorm : ‖q - q'‖ < 1 / (2 + pqlConditionNumber a p q)) :
    HasPQLOuterInverse a p q' := by
  set b : A := pqlOuterInverse a p q; have hb := ha.isPQLOuterInverse_pqlOuterInverse
  have hdiv_le : 1 / (2 + pqlConditionNumber a p q) ≤ 1 / (1 + ‖1 - a * b‖) :=
    one_div_le_one_div_of_le (by linarith [norm_nonneg (1 - a * b)])
      (by linarith [norm_one_sub_mul_pqlOuterInverse_le a p q])
  have hgap : Submodule.subspaceGap (rightRange 𝕜 q') (rightRange 𝕜 q) < 1 / (1 + ‖1 - a * b‖) :=
    (((subspaceGap_rightRange_le_norm_sub hq' hq).trans_eq (norm_sub_rev q' q)).trans_lt
      hnorm).trans_le hdiv_le
  have hcompl := isCompl_rightRange_rightKer_of_subspaceGap_lt
    hb.isIdempotentElem_one_sub_mul_right (hb.rightRange_one_sub_mul_right 𝕜)
    (IsIdempotentElem.isClosed_rightRange hq') hgap
  rw [(IsIdempotentElem.rightRange_eq_rightKer_one_sub (𝕜 := 𝕜)
    hb.isIdempotentElem_mul_right).symm.trans (hb.rightRange_mul_right 𝕜)] at hcompl
  exact (hasPQLOuterInverse_iff_ker_inf_eq_bot_and_isCompl (𝕜 := 𝕜) hp hq').mpr
    ⟨((hasPQLOuterInverse_iff_ker_inf_eq_bot_and_isCompl (𝕜 := 𝕜) hp hq).mp ha).1, hcompl.symm⟩

/-- Absolute perturbation bound for $a^{(2, l)}_{p, q'} - a^{(2, l)}_{p, q}$. -/
theorem HasPQLOuterInverse.norm_pqlOuterInverse_sub_right_le {𝕜 A : Type*} [RCLike 𝕜]
    [NormedRing A] [NormOneClass A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {a p q q' : A}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (ha : HasPQLOuterInverse a p q)
    (hq' : IsIdempotentElem q') (hnorm : ‖q - q'‖ < 1 / (2 + pqlConditionNumber a p q)) :
    ‖pqlOuterInverse a p q' - pqlOuterInverse a p q‖ ≤
      (1 + pqlConditionNumber a p q) * ‖q - q'‖ /
        (1 - pqlConditionNumber a p q * ‖q - q'‖) * ‖pqlOuterInverse a p q‖ := by
  have ha' := ha.hasPQLOuterInverse_of_norm_sub_right_lt (𝕜 := 𝕜) hp hq hq' hnorm
  set b : A := pqlOuterInverse a p q; set b' : A := pqlOuterInverse a p q'
  have hb := ha.isPQLOuterInverse_pqlOuterInverse; have hb' := ha'.isPQLOuterInverse_pqlOuterInverse
  set κ : ℝ := pqlConditionNumber a p q; have hκ_eq : κ = ‖a‖ * ‖b‖ := pqlConditionNumber_def a p q
  have hbab' : b * a * b' = b' :=
    hb.mul_left_mul_eq_of_mem_rightRange (hb'.rightRange_eq 𝕜 ▸ self_mem_rightRange b')
  set y₀ : A := 1 - a * b'
  have hpoint : ∀ z ∈ (rightRange 𝕜 q : Set A), ‖b' - b‖ ≤ ‖b‖ * dist y₀ z := fun z hz ↦ by
    have hbz : b * z = 0 := mem_rightKer_iff.mp ((hb.rightKer_eq 𝕜).symm ▸ hz)
    rw [dist_eq_norm, norm_sub_rev b' b, show b - b' = b * (y₀ - z) by
      rw [mul_sub, hbz, sub_zero]; simp only [y₀, mul_sub, mul_one, ← mul_assoc, hbab']]
    exact norm_mul_le b (y₀ - z)
  have hinf : ‖b' - b‖ ≤ ‖b‖ * Metric.infDist y₀ (rightRange 𝕜 q : Set A) := by
    by_cases hb0 : ‖b‖ = 0
    · simpa only [hb0, zero_mul] using hpoint 0 (rightRange 𝕜 q).zero_mem
    · have hb_pos : 0 < ‖b‖ := lt_of_le_of_ne (norm_nonneg b) (Ne.symm hb0)
      exact (div_le_iff₀' hb_pos).mp ((Metric.le_infDist ⟨0, (rightRange 𝕜 q).zero_mem⟩).mpr
        fun z hz ↦ (div_le_iff₀' hb_pos).mpr (hpoint z hz))
  have hdist_le : Metric.infDist y₀ (rightRange 𝕜 q : Set A) ≤ ‖q - q'‖ * ‖y₀‖ :=
    (Submodule.infDist_le_subspaceGap_mul_norm
      (hb'.rightRange_one_sub_mul_right 𝕜 ▸ self_mem_rightRange y₀)).trans
      (mul_le_mul_of_nonneg_right ((subspaceGap_rightRange_le_norm_sub hq' hq).trans_eq
        (norm_sub_rev q' q)) (norm_nonneg y₀))
  have hy₀_norm : ‖y₀‖ ≤ (1 + κ) + ‖a‖ * ‖b' - b‖ := by
    rw [show y₀ = (1 - a * b) - a * (b' - b) by simp only [y₀, mul_sub, sub_sub_sub_cancel_right]]
    exact (norm_sub_le _ _).trans
      (add_le_add (norm_one_sub_mul_pqlOuterInverse_le a p q) (norm_mul_le a (b' - b)))
  have hcomb : ‖b' - b‖ ≤ ‖b‖ * (‖q - q'‖ * ((1 + κ) + ‖a‖ * ‖b' - b‖)) :=
    hinf.trans (mul_le_mul_of_nonneg_left
      (hdist_le.trans (mul_le_mul_of_nonneg_left hy₀_norm (norm_nonneg _))) (norm_nonneg b))
  have hlin : (1 - κ * ‖q - q'‖) * ‖b' - b‖ ≤ ((1 + κ) * ‖q - q'‖) * ‖b‖ := by
    linarith [show ‖b‖ * (‖q - q'‖ * ((1 + κ) + ‖a‖ * ‖b' - b‖)) =
      ((1 + κ) * ‖q - q'‖) * ‖b‖ + (κ * ‖q - q'‖) * ‖b' - b‖ by rw [hκ_eq]; ring]
  rw [div_mul_eq_mul_div]; exact (le_div_iff₀' (one_sub_cond_mul_norm_sub_pos hnorm)).mpr hlin

/-- Relative perturbation bound for $a^{(2, l)}_{p, q'}$ when $\|q - q'\| < (2 + \kappa)^{-1}$. -/
theorem HasPQLOuterInverse.norm_pqlOuterInverse_sub_right_div_le {𝕜 A : Type*} [RCLike 𝕜]
    [NormedRing A] [NormOneClass A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {a p q q' : A}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (ha : HasPQLOuterInverse a p q)
    (hq' : IsIdempotentElem q') (hnorm : ‖q - q'‖ < 1 / (2 + pqlConditionNumber a p q)) :
    ‖pqlOuterInverse a p q' - pqlOuterInverse a p q‖ / ‖pqlOuterInverse a p q‖ ≤
      (1 + pqlConditionNumber a p q) * ‖q - q'‖ /
        (1 - pqlConditionNumber a p q * ‖q - q'‖) := by
  have hκ_nonneg := pqlConditionNumber_nonneg a p q
  exact div_le_of_le_mul₀ (norm_nonneg _) (div_nonneg (mul_nonneg (by linarith) (norm_nonneg _))
    (one_sub_cond_mul_norm_sub_pos hnorm).le)
    (ha.norm_pqlOuterInverse_sub_right_le (𝕜 := 𝕜) hp hq hq' hnorm)

/-- Upper norm bound for $a^{(2, l)}_{p, q'}$ when $\|q - q'\| < (2 + \kappa)^{-1}$. -/
theorem HasPQLOuterInverse.norm_pqlOuterInverse_right_le {𝕜 A : Type*} [RCLike 𝕜]
    [NormedRing A] [NormOneClass A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {a p q q' : A}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (ha : HasPQLOuterInverse a p q)
    (hq' : IsIdempotentElem q') (hnorm : ‖q - q'‖ < 1 / (2 + pqlConditionNumber a p q)) :
    ‖pqlOuterInverse a p q'‖ ≤ (1 + ‖q' - q‖) / (1 - pqlConditionNumber a p q * ‖q' - q‖) *
        ‖pqlOuterInverse a p q‖ := by
  have hden_pos : 0 < 1 - pqlConditionNumber a p q * ‖q' - q‖ := by
    rw [norm_sub_rev q' q]; exact one_sub_cond_mul_norm_sub_pos hnorm
  have hsub := ha.norm_pqlOuterInverse_sub_right_le (𝕜 := 𝕜) hp hq hq' hnorm
  rw [norm_sub_rev q q'] at hsub; set b : A := pqlOuterInverse a p q
  exact ((by simpa only [add_sub_cancel] using norm_add_le b (pqlOuterInverse a p q' - b) :
      ‖pqlOuterInverse a p q'‖ ≤ _).trans (add_le_add_right hsub ‖b‖)).trans_eq
    (by field_simp [hden_pos.ne']; ring)

/-- Combined right-idempotent perturbation theorem when $\|q - q'\| < (2 + \kappa)^{-1}$. -/
theorem HasPQLOuterInverse.perturbation_right {𝕜 A : Type*} [RCLike 𝕜]
    [NormedRing A] [NormOneClass A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {a p q q' : A}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (ha : HasPQLOuterInverse a p q)
    (hq' : IsIdempotentElem q') (hnorm : ‖q - q'‖ < 1 / (2 + pqlConditionNumber a p q)) :
    HasPQLOuterInverse a p q' ∧
      ‖pqlOuterInverse a p q' - pqlOuterInverse a p q‖ / ‖pqlOuterInverse a p q‖ ≤
        (1 + pqlConditionNumber a p q) * ‖q - q'‖ /
          (1 - pqlConditionNumber a p q * ‖q - q'‖) ∧
      ‖pqlOuterInverse a p q'‖ ≤
        (1 + ‖q' - q‖) / (1 - pqlConditionNumber a p q * ‖q' - q‖) * ‖pqlOuterInverse a p q‖ :=
  ⟨ha.hasPQLOuterInverse_of_norm_sub_right_lt (𝕜 := 𝕜) hp hq hq' hnorm,
    ha.norm_pqlOuterInverse_sub_right_div_le (𝕜 := 𝕜) hp hq hq' hnorm,
    ha.norm_pqlOuterInverse_right_le (𝕜 := 𝕜) hp hq hq' hnorm⟩

/-- Repaired $(1, 5)$-inverse perturbation identity for $a^{(2, l)}_{p, q'}$ under
$R_r(w) = R_r(p)$, $K_r(w) = R_r(q)$, $R_r(v) = R_r(p)$, and $K_r(v) = R_r(q')$. -/
theorem HasPQLOuterInverse.pqlOuterInverse_right_eq_add_oneFiveInverse {𝕜 A : Type*} [RCLike 𝕜]
    [NormedRing A] [NormOneClass A] [NormedAlgebra 𝕜 A] [CompleteSpace A] {a p q q' w v : A}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (ha : HasPQLOuterInverse a p q)
    (hq' : IsIdempotentElem q') (hnorm : ‖q - q'‖ < 1 / (2 + pqlConditionNumber a p q))
    (hrw : rightRange 𝕜 w = rightRange 𝕜 p) (hkw : rightKer 𝕜 w = rightRange 𝕜 q)
    (hrv : rightRange 𝕜 v = rightRange 𝕜 p) (hkv : rightKer 𝕜 v = rightRange 𝕜 q') :
    pqlOuterInverse a p q' = pqlOuterInverse a p q + pqlOuterInverse a p q *
      oneFiveInverse (a * v) * a * (v - w) * (1 - a * pqlOuterInverse a p q) := by
  have ha' := ha.hasPQLOuterInverse_of_norm_sub_right_lt (𝕜 := 𝕜) hp hq hq' hnorm
  set b : A := pqlOuterInverse a p q; set b' : A := pqlOuterInverse a p q'
  have haw := ((hasPQLOuterInverse_iff_hasOneFiveInverse_mul hp hq hrw hkw).mp ha).1
  have hb_eq : b = w * oneFiveInverse (a * w) :=
    ha.pqlOuterInverse_eq_of_isOneFiveInverse_mul hrw hkw haw.isOneFiveInverse_oneFiveInverse
  have haw_zero : (a * w) * (1 - a * b) = 0 := by
    rw [mul_sub, mul_one, hb_eq, ← mul_assoc a w (oneFiveInverse (a * w)),
      ← mul_assoc (a * w), haw.isOneFiveInverse_oneFiveInverse.sq_mul_eq_self, sub_self]
  have hav := ((hasPQLOuterInverse_iff_hasOneFiveInverse_mul hp hq' hrv hkv).mp ha').1
  have hb'_eq : b' = v * oneFiveInverse (a * v) :=
    ha'.pqlOuterInverse_eq_of_isOneFiveInverse_mul hrv hkv hav.isOneFiveInverse_oneFiveInverse
  have hav_id : oneFiveInverse (a * v) * (a * v) = a * b' := by
    rw [(commute_oneFiveInverse (a * v)).symm.eq, mul_assoc, ← hb'_eq]
  have hbab' : b * a * b' = b' :=
    ha.isPQLOuterInverse_pqlOuterInverse.mul_left_mul_eq_of_mem_rightRange
      (ha'.isPQLOuterInverse_pqlOuterInverse.rightRange_eq 𝕜 ▸ self_mem_rightRange b')
  have hb'ab : b' * a * b = b :=
    ha'.isPQLOuterInverse_pqlOuterInverse.mul_left_mul_eq_of_mem_rightRange
      (ha.isPQLOuterInverse_pqlOuterInverse.rightRange_eq 𝕜 ▸ self_mem_rightRange b)
  rw [show b * oneFiveInverse (a * v) * a * (v - w) * (1 - a * b) =
    b * (oneFiveInverse (a * v) * (a * v)) * (1 - a * b) -
      b * oneFiveInverse (a * v) * ((a * w) * (1 - a * b)) by
        rw [mul_sub (b * oneFiveInverse (a * v) * a) v w, sub_mul]; simp only [mul_assoc],
    hav_id, haw_zero, mul_zero, sub_zero, ← mul_assoc b a b', hbab', mul_sub, mul_one,
    ← mul_assoc b' a b, hb'ab, add_sub_cancel]

section Counterexample
private abbrev E2 : Type := EuclideanSpace ℂ (Fin 2)
private noncomputable def eVec (i : Fin 2) : E2 := EuclideanSpace.single i (1 : ℂ)
private noncomputable def eProj (j : Fin 2) : E2 →L[ℂ] ℂ := EuclideanSpace.proj j
private noncomputable def matUnit (i j : Fin 2) : E2 →L[ℂ] E2 := (eProj j).smulRight (eVec i)
private lemma matUnit_apply (i j : Fin 2) (x : E2) : matUnit i j x = (eProj j x) • eVec i := rfl
private lemma eProj_eVec (j k : Fin 2) : eProj j (eVec k) = if j = k then 1 else 0 := by
  simp [eProj, eVec, PiLp.single_apply]
private lemma ext_on_eVec {T S : E2 →L[ℂ] E2}
    (h0 : T (eVec 0) = S (eVec 0)) (h1 : T (eVec 1) = S (eVec 1)) : T = S := by
  ext x m; have hx : x = (eProj 0 x) • eVec 0 + (eProj 1 x) • eVec 1 := by
    ext k; fin_cases k <;> simp [eProj, eVec]
  exact congrArg (fun u : E2 ↦ u m)
    (by rw [hx, map_add, map_smul, map_smul, map_add, map_smul, map_smul, h0, h1])
private lemma matUnit_mul (i j k l : Fin 2) :
    matUnit i j * matUnit k l = if j = k then matUnit i l else 0 := by
  refine ext_on_eVec ?_ ?_ <;>
  · change matUnit i j (matUnit k l _) = _
    rw [matUnit_apply, matUnit_apply, map_smul, eProj_eVec, eProj_eVec]
    split_ifs <;> simp_all [matUnit_apply, eProj_eVec]
private lemma matUnit_diag_sum : matUnit 0 0 + matUnit 1 1 = (1 : E2 →L[ℂ] E2) := by
  refine ext_on_eVec ?_ ?_ <;> simp [matUnit_apply, eProj_eVec]
private lemma matUnit_one_sub_zero : (1 : E2 →L[ℂ] E2) - matUnit 0 0 = matUnit 1 1 :=
  sub_eq_of_eq_add' matUnit_diag_sum.symm
private lemma matUnit_one_sub_one : (1 : E2 →L[ℂ] E2) - matUnit 1 1 = matUnit 0 0 :=
  sub_eq_of_eq_add matUnit_diag_sum.symm
private lemma norm_matUnit_le_one (i j : Fin 2) : ‖matUnit i j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  have he : ‖eVec i‖ = 1 := EuclideanSpace.orthonormal_single.1 i
  have hsmul := norm_smul (eProj j x) (eVec i)
  change ‖(eProj j x : ℂ) • eVec i‖ ≤ 1 * ‖x‖
  rw [hsmul, he, mul_one, one_mul]; dsimp [eProj]; exact PiLp.norm_apply_le x j

/-- Counterexample on $\mathcal{B}(\mathbb{C}^2)$ showing that under $K_r(w) = K_r(v) = R_r(q)$ and
$R_r(v) = R_r(q')$, the rank-update formula for $a^{(2, l)}_{p, q'}$ fails. -/
theorem exists_pqlOuterInverse_ne_of_swapped_rightRange_rightKer :
    ∃ a p q q' w v : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      IsIdempotentElem p ∧ IsIdempotentElem q ∧ IsIdempotentElem q' ∧ HasPQLOuterInverse a p q ∧
        ‖q - q'‖ < 1 / (2 + pqlConditionNumber a p q) ∧
        rightRange ℂ w = rightRange ℂ p ∧ rightKer ℂ w = rightRange ℂ q ∧
        rightKer ℂ v = rightRange ℂ q ∧ rightRange ℂ v = rightRange ℂ q' ∧
        HasOneFiveInverse (a * v) ∧ pqlOuterInverse a p q' ≠ pqlOuterInverse a p q +
          pqlOuterInverse a p q * oneFiveInverse (a * v) * a * (v - w) *
            (1 - a * pqlOuterInverse a p q) := by
  let a : E2 →L[ℂ] E2 := 1; let p := matUnit 0 0; let q := matUnit 1 1
  let c : ℂ := 1 / 10; let q' : E2 →L[ℂ] E2 := matUnit 1 1 + c • matUnit 0 1
  let w := matUnit 0 0; let v : E2 →L[ℂ] E2 := c • matUnit 0 0 + matUnit 1 0
  have hp : IsIdempotentElem p := by simp [IsIdempotentElem, p, matUnit_mul]
  have hq : IsIdempotentElem q := by simp [IsIdempotentElem, q, matUnit_mul]
  have hq' : IsIdempotentElem q' := by simp [IsIdempotentElem, q', mul_add, add_mul, matUnit_mul]
  have hpq_b : IsPQOuterInverse a p q (matUnit 0 0) :=
    ⟨by simp [a, matUnit_mul], by simp [a, p], by simp [a, q, matUnit_one_sub_zero]⟩
  have hb_eq : pqlOuterInverse a p q = matUnit 0 0 :=
    hpq_b.isPQLOuterInverse.eq_pqlOuterInverse.symm
  have hκ_le : pqlConditionNumber a p q ≤ 1 := by
    rw [pqlConditionNumber_def, hb_eq]; simpa [a] using norm_matUnit_le_one 0 0
  have hqq'_norm : ‖q - q'‖ < 1 / (2 + pqlConditionNumber a p q) := by
    have hle10 : ‖q - q'‖ ≤ 1 / 10 := by
      rw [show q - q' = -(c • matUnit 0 1) by simp [q, q'], norm_neg, norm_smul,
        show ‖c‖ = (1 / 10 : ℝ) by norm_num [c]]
      exact mul_le_of_le_one_right (by norm_num) (norm_matUnit_le_one 0 1)
    linarith [one_div_le_one_div_of_le (by linarith [pqlConditionNumber_nonneg a p q])
      (show 2 + pqlConditionNumber a p q ≤ 3 by linarith)]
  have hkw : rightKer ℂ w = rightRange ℂ q := by
    simpa only [w, p, q, matUnit_one_sub_zero] using
      IsIdempotentElem.rightKer_eq_rightRange_one_sub (𝕜 := ℂ) hp
  have hv_E22 : v * matUnit 1 1 = 0 := by simp [v, add_mul, matUnit_mul]
  have hE12_v : matUnit 0 1 * v = matUnit 0 0 := by simp [v, mul_add, matUnit_mul]
  have hkv : rightKer ℂ v = rightRange ℂ q := by
    rw [← hkw]; ext x; rw [mem_rightKer_iff, mem_rightKer_iff]
    refine ⟨fun hvx ↦ ?_, fun hwx ↦ ?_⟩
    · rw [show w * x = matUnit 0 1 * (v * x) by rw [← mul_assoc, hE12_v], hvx, mul_zero]
    · have hmem : x ∈ rightRange ℂ q := hkw ▸ mem_rightKer_iff.mpr hwx
      rw [((IsIdempotentElem.mem_rightRange_iff hq).mp hmem).symm, ← mul_assoc, hv_E22, zero_mul]
  have hrv : rightRange ℂ v = rightRange ℂ q' := rightRange_eq_iff.mpr
    ⟨⟨matUnit 1 0, by simp [q', v, add_mul, matUnit_mul, add_comm]⟩,
      ⟨matUnit 0 1, by simp [q', v, add_mul, matUnit_mul, add_comm]⟩⟩
  have hv_sq : v * v = c • v := by simp [v, mul_add, add_mul, matUnit_mul, smul_add, smul_smul]
  have hav : HasOneFiveInverse (a * v) := by
    rw [show a * v = v from one_mul v]
    refine ⟨(100 : ℂ) • v, ?_, by rw [Commute, SemiconjBy, mul_smul_comm, smul_mul_assoc]⟩
    simp only [mul_smul_comm, smul_mul_assoc, hv_sq, smul_smul]; norm_num [c]
  let b' : E2 →L[ℂ] E2 := 1 - q'
  have hb'_sub : b' = matUnit 0 0 - c • matUnit 0 1 := by
    simp [b', q', sub_add_eq_sub_sub, matUnit_one_sub_one]
  have hb'_pql : IsPQLOuterInverse a p q' b' := (isPQLOuterInverse_iff_peirce_eqns hp hq').mpr
    ⟨by simp [hb'_sub, p, mul_sub, matUnit_mul], by simp [hb'_sub, a, p, sub_mul, matUnit_mul],
      hq'.one_sub.eq, by simpa [a, b'] using hq'.one_sub.eq.symm⟩
  have hrhs_eq : pqlOuterInverse a p q + pqlOuterInverse a p q * oneFiveInverse (a * v) * a *
      (v - w) * (1 - a * pqlOuterInverse a p q) = matUnit 0 0 := by
    rw [hb_eq, show (1 : E2 →L[ℂ] E2) - a * matUnit 0 0 = matUnit 1 1 by
      simp [a, matUnit_one_sub_zero], mul_assoc _ (v - w) (matUnit 1 1),
      show (v - w) * matUnit 1 1 = 0 by simp [w, sub_mul, hv_E22, matUnit_mul], mul_zero, add_zero]
  refine ⟨a, p, q, q', w, v, hp, hq, hq', hpq_b.isPQLOuterInverse.hasPQLOuterInverse, hqq'_norm,
    rfl, hkw, hkv, hrv, hav, ?_⟩
  rw [hb'_pql.eq_pqlOuterInverse.symm, hrhs_eq, hb'_sub]; intro heq
  have happly := congrArg (fun T : E2 →L[ℂ] E2 ↦ eProj 0 (T (eVec 1))) (sub_eq_self.mp heq)
  simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_zero, Pi.zero_apply, matUnit_apply,
    eProj_eVec, ↓reduceIte, one_smul, map_smul, map_zero, smul_eq_mul, mul_one] at happly
  norm_num [c] at happly
end Counterexample
end Ring

end Papers.arxiv_1301_4314
