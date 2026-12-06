module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masakazu Muramatsu, Hayato Waki, and Levent
   Tunçel, "A Perturbed Sums of Squares Theorem for Polynomial Optimization and its Applications",
   arXiv:1304.0065 (v2), https://arxiv.org/abs/1304.0065v2, DOI: 10.1080/10556788.2015.1052969.
   Original paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6 of
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_1304_0065.Defs

import PaperLib.Optimization.SumOfSquares.SOSConvex
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Perturbed and Adaptive Sum-of-Squares Theorems and Quadratic Even-Order Redundancy

Main perturbed sum-of-squares theorems, two-sided approximation guarantees, and quadratic
optimization even-order redundancy under standard Lean axioms for Muramatsu, Waki, and Tunçel,
*A Perturbed Sums of Squares Theorem for Polynomial Optimization and its Applications*
(`arXiv:1304.0065v2`):

1. **Perturbed SOS theorem on coordinate boxes**: equivalence between positivity on the truncated
   feasible set `truncFeasibleSet` and strict lower bounds on `popOptVal`
   (`forall_eval_sub_pos_on_truncFeasibleSet_iff_lt_popOptVal`), strict positivity of the box
   penalty perturbation (`exists_boxPenalty_pos`), the perturbed SOS theorem on coordinate boxes
   (`perturbed_sos_box`, `perturbed_sos_of_isPOPMinimizer`), membership of the negated penalty
   polynomial in the truncated quadratic module (`neg_boxPenaltyPoly_mem_inTruncatedQuadraticModule`
   and counterexample `not_neg_boxPenaltyPoly_mem_inTruncatedQuadraticModule_naive`), perturbed
   membership in `InTruncatedQuadraticModule`
   (`mem_inTruncatedQuadraticModule_add_smul_thetaBoxPoly`), and unit-coefficient SOS perturbations
   (`exists_unitCoeff_sos_perturbation`).
2. **Approximation bounds for perturbed sparse SOS**: perturbed Lasserre hierarchy
   (`perturbedLasserreFeasibleSet`, `perturbedLasserreOptVal`), inclusion of the perturbed sparse
   SOS feasible set (`perturbedSparseSOSFeasibleSet_subset_perturbedLasserreFeasibleSet`), and
   two-sided `ε`-approximation bounds without Archimedean assumptions
   (`exists_perturbedSparseSOSOptVal_bounds`, `exists_perturbedSparseSOSOptVal_approx`).
3. **Even-order redundancy for quadratic optimization**: quadratic polynomial constructors
   (`quadFormPoly`, `quadFormLinPoly`) with exact degree characterization for symmetric matrices
   (`totalDegree_quadFormPoly_eq_two_iff_ne_zero`), and equality of order-`r` and order-`(r - 1)`
   Adaptive SOS feasible sets and optimal values at even `r` (`adaptiveSOSFeasibleSet_even_eq_pred`,
   `adaptiveSOSOptVal_even_eq_pred`, `adaptiveSOSOptVal_qop_even_eq_pred`).

## Main declarations

- `Papers.arxiv_1304_0065.exists_boxPenalty_pos`, `perturbed_sos_box`,
  `perturbed_sos_of_isPOPMinimizer`, `neg_boxPenaltyPoly_mem_inTruncatedQuadraticModule`,
  `not_neg_boxPenaltyPoly_mem_inTruncatedQuadraticModule_naive`,
  `mem_inTruncatedQuadraticModule_add_smul_thetaBoxPoly`, `exists_unitCoeff_sos_perturbation`.
- `Papers.arxiv_1304_0065.perturbedLasserreFeasibleSet`, `perturbedLasserreOptVal`,
  `perturbedSparseSOSFeasibleSet_subset_perturbedLasserreFeasibleSet`,
  `exists_perturbedSparseSOSOptVal_bounds`, `exists_perturbedSparseSOSOptVal_approx`.
- `Papers.arxiv_1304_0065.quadFormPoly`, `quadFormLinPoly`,
  `totalDegree_quadFormPoly_eq_two_iff_ne_zero`, `adaptiveSOSFeasibleSet_even_eq_pred`,
  `adaptiveSOSOptVal_even_eq_pred`, `adaptiveSOSOptVal_qop_even_eq_pred`.

## Source correspondence

Corresponds to `newSec2.tex`:
- `newSec2.tex`:
  `forall_eval_sub_pos_on_truncFeasibleSet_iff_lt_popOptVal`, `exists_boxPenalty_pos`,
  `perturbed_sos_box`, `perturbed_sos_of_isPOPMinimizer`,
  `neg_boxPenaltyPoly_mem_inTruncatedQuadraticModule`,
  `not_neg_boxPenaltyPoly_mem_inTruncatedQuadraticModule_naive`,
  `mem_inTruncatedQuadraticModule_add_smul_thetaBoxPoly`, `exists_unitCoeff_sos_perturbation`.
- `newSec2.tex`:
  `perturbedLasserreFeasibleSet`, `perturbedLasserreOptVal`,
  `perturbedSparseSOSFeasibleSet_subset_perturbedLasserreFeasibleSet`,
  `exists_perturbedSparseSOSOptVal_bounds`, `exists_perturbedSparseSOSOptVal_approx`.
- `newSec2.tex`: `quadFormPoly`,
  `quadFormLinPoly`, `totalDegree_quadFormPoly_eq_two_iff_ne_zero`,
  `adaptiveSOSFeasibleSet_even_eq_pred`, `adaptiveSOSOptVal_even_eq_pred`,
  `adaptiveSOSOptVal_qop_even_eq_pred` (all in `Papers.arxiv_1304_0065`).

## Formalization Notes

- **Inline relaxation-order formula in `newSec2.tex:48-49` (`arXiv:1304.0065v2`)**: Following
  Theorem 1 (`newSec2.tex:26-39`), the prose writes that
  $-\psi_{\tilde{r}}(x) \in M_{\bar{r}}(f_1, \ldots, f_m)$ with
  $\bar{r} = \tilde{r}\max_j \deg(f_j)$. Since
  $-\psi_{\tilde{r}} = \sum_{j=1}^m f_j (1 - f_j / R_j)^{2\tilde{r}}$ has multiplier degree
  $2\tilde{r}\deg(f_j)$ and product degree $(2\tilde{r} + 1)\deg(f_j)$, membership in $M_r$ requires
  $r_j = r - \lceil \deg(f_j) / 2 \rceil \ge \tilde{r}\deg(f_j)$, i.e.,
  $r \ge \tilde{r}\deg(f_j) + \lceil \deg(f_j) / 2 \rceil$ for all $j$ (consistent with Eq. (6),
  `newSec2.tex:158-161`). On the valid one-variable instance $f(x) = x^2$, $f_1(x) = x$,
  $x^\ast = 0$ ($b = 1$), and $\tilde{r} = 1$, the naive order gives $\bar{r} = 1 \cdot 1 = 1$,
  whereas $-\psi_1(x) = x(1 - x)^2$ has degree $3 > 2 = 2\bar{r}$ and therefore cannot lie in
  $M_1(f_1)$; see `not_neg_boxPenaltyPoly_mem_inTruncatedQuadraticModule_naive` and the sharp
  sufficient condition `neg_boxPenaltyPoly_mem_inTruncatedQuadraticModule`.
-/

public section

namespace Papers.arxiv_1304_0065

open Filter MvPolynomial Optimization.SumOfSquares Set Topology
open scoped Matrix Pointwise

/-! ### 1. Perturbed SOS theorem on coordinate boxes -/

section PerturbedSOSBox

private lemma totalDegree_neg_eq {σ : Type*} (p : MvPolynomial σ ℝ) :
    (-p).totalDegree = p.totalDegree := by
  have hsupp : (-p).support = p.support := by
    ext α
    have hneg := (lcoeff ℝ α).map_neg p
    rw [lcoeff_apply, lcoeff_apply] at hneg
    rw [mem_support_iff, mem_support_iff, hneg, neg_ne_zero]
  simp only [MvPolynomial.totalDegree, hsupp]

private lemma totalDegree_sub_le {σ : Type*} (p q : MvPolynomial σ ℝ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]; exact (totalDegree_add p (-q)).trans (by rw [totalDegree_neg_eq])

private lemma totalDegree_finset_sum_le {σ κ : Type*} (s : Finset κ)
    (g : κ → MvPolynomial σ ℝ) {d : ℕ} (hg : ∀ i ∈ s, (g i).totalDegree ≤ d) :
    (∑ i ∈ s, g i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (totalDegree_add _ _).trans <|
      max_le (hg a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma continuous_minFeasVal {σ ι : Type*} [Fintype ι] [Nonempty ι]
    (fConstr : ι → MvPolynomial σ ℝ) : Continuous (minFeasVal fConstr) := by
  rw [show minFeasVal fConstr =
    fun x ↦ Finset.univ.inf' Finset.univ_nonempty fun k ↦ eval x (fConstr k) from
    funext (minFeasVal_def fConstr)]
  have hcont : ∀ s : Finset ι, ∀ hs : s.Nonempty,
      Continuous (fun x : σ → ℝ ↦ s.inf' hs fun k ↦ eval x (fConstr k)) := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty => intro hs; exact (Finset.not_nonempty_empty hs).elim
    | insert a s ha ih =>
      intro hs; rcases s.eq_empty_or_nonempty with rfl | hsne
      · rw [show (fun x : σ → ℝ ↦ (insert a (∅ : Finset ι)).inf' hs fun k ↦ eval x (fConstr k)) =
          fun x ↦ eval x (fConstr a) by ext x; simp]
        exact MvPolynomial.continuous_eval (fConstr a)
      · rw [show (fun x : σ → ℝ ↦ (insert a s).inf' hs fun k ↦ eval x (fConstr k)) =
          fun x ↦ eval x (fConstr a) ⊓ s.inf' hsne fun k ↦ eval x (fConstr k) from
          funext fun _ ↦ Finset.inf'_insert hsne _]
        exact (MvPolynomial.continuous_eval (fConstr a)).inf (ih hsne)
  exact hcont Finset.univ Finset.univ_nonempty

/-- In the presence of a global POP minimizer `xStar`, `eval x f - ρ` is strictly positive on the
box-truncated feasible region `truncFeasibleSet fConstr (boxBound xStar)` if and only if
`ρ < popOptVal f fConstr`. -/
theorem forall_eval_sub_pos_on_truncFeasibleSet_iff_lt_popOptVal
    {σ ι : Type*} [Fintype σ] {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ}
    {xStar : σ → ℝ} (hxStar : IsPOPMinimizer f fConstr xStar) {ρ : ℝ} :
    (∀ x ∈ truncFeasibleSet fConstr (boxBound xStar), 0 < eval x f - ρ) ↔
      ρ < popOptVal f fConstr := by
  refine ⟨fun h ↦ ?_, fun hρ x hx ↦ hxStar.sub_pos_of_lt hρ (mem_truncFeasibleSet_iff.mp hx).2⟩
  rw [hxStar.popOptVal_eq]
  exact sub_pos.mp (h xStar
    (mem_truncFeasibleSet_iff.mpr ⟨mem_boxSet_boxBound xStar, hxStar.mem_feasibleSet⟩))

private lemma exists_open_superset_truncFeasibleSet {σ ι : Type*}
    {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ} {b ρ : ℝ}
    (hpos : ∀ x ∈ truncFeasibleSet fConstr b, 0 < eval x f - ρ) :
    ∃ (δ : ℝ) (U : Set (σ → ℝ)), 0 < δ ∧ IsOpen U ∧
      truncFeasibleSet fConstr b ⊆ U ∧ ∀ x ∈ U, δ < eval x f - ρ := by
  rcases (truncFeasibleSet fConstr b).eq_empty_or_nonempty with hemp | hne
  · exact ⟨1, ∅, zero_lt_one, isOpen_empty, hemp ▸ Subset.rfl, fun _ hx ↦ hx.elim⟩
  · obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_truncFeasibleSet fConstr b).exists_isMinOn hne
      ((MvPolynomial.continuous_eval f).sub continuous_const).continuousOn
    refine ⟨(eval x₀ f - ρ) / 2, {x | (eval x₀ f - ρ) / 2 < eval x f - ρ}, half_pos (hpos x₀ hx₀),
      isOpen_lt continuous_const ((MvPolynomial.continuous_eval f).sub continuous_const),
      fun x hx ↦ ?_, fun _ hx ↦ hx⟩
    have hle : eval x₀ f - ρ ≤ eval x f - ρ := isMinOn_iff.mp hmin x hx
    change (eval x₀ f - ρ) / 2 < eval x f - ρ; linarith [hpos x₀ hx₀]

/-- **Box Penalty Positivity Theorem**: if `0 ≤ b` and `eval x f - ρ > 0` for every point `x` in
the truncated feasible region `truncFeasibleSet fConstr b`, then there exists `rTilde ≥ 1` such
that `f - C ρ + boxPenaltyPoly fConstr b r` is strictly positive on the entire hypercube
`boxSet σ b` for every `r ≥ rTilde`. -/
theorem exists_boxPenalty_pos {σ ι : Type*} [Fintype ι]
    {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ} {b : ℝ} (hb : 0 ≤ b) {ρ : ℝ}
    (hpos : ∀ x ∈ truncFeasibleSet fConstr b, 0 < eval x f - ρ) :
    ∃ rTilde : ℕ, 1 ≤ rTilde ∧
      ∀ r ≥ rTilde, ∀ x ∈ boxSet σ b, 0 < eval x (f - C ρ + boxPenaltyPoly fConstr b r) := by
  classical
  suffices hsingle : ∃ rTilde : ℕ, 1 ≤ rTilde ∧
      ∀ x ∈ boxSet σ b, 0 < eval x f - ρ + eval x (boxPenaltyPoly fConstr b rTilde) by
    obtain ⟨rTilde, hr1, hr0⟩ := hsingle
    refine ⟨rTilde, hr1, fun r hr x hx ↦ ?_⟩
    rw [map_add, map_sub, eval_C]; linarith [hr0 x hx, eval_boxPenaltyPoly_mono fConstr hx hr]
  by_cases hι : Nonempty ι
  · obtain ⟨δ, U, hδ, hU_open, hK_sub, hU_gt⟩ := exists_open_superset_truncFeasibleSet hpos
    let Rsum : ℝ := ∑ j : ι, polyBoxMax (fConstr j) b
    have hRsum_nn : 0 ≤ Rsum := Finset.sum_nonneg fun j _ ↦ polyBoxMax_nonneg (fConstr j) hb
    let r₁ : ℕ := ⌈Rsum / δ⌉₊ + 1
    have hpos_on_U : ∀ {r : ℕ}, 1 ≤ r → r₁ ≤ r → ∀ {x : σ → ℝ}, x ∈ boxSet σ b → x ∈ U →
        0 < eval x f - ρ + eval x (boxPenaltyPoly fConstr b r) := by
      intro r hr1 hr_r1 x hx hxU
      have hpen : -(Rsum / (2 * (r : ℝ))) ≤ eval x (boxPenaltyPoly fConstr b r) := by
        rw [eval_boxPenaltyPoly, neg_le_neg_iff]; dsimp [Rsum]; rw [Finset.sum_div]
        exact Finset.sum_le_sum fun j _ ↦ mul_one_sub_inv_polyBoxMax_pow_le (fConstr j) hx hr1
      have hr_gt : Rsum / δ < (r : ℝ) :=
        (by dsimp [r₁]; push_cast; linarith [Nat.le_ceil (Rsum / δ)] : Rsum / δ < (r₁ : ℝ)).trans_le
          (Nat.cast_le.mpr hr_r1)
      have hdiv_lt : Rsum / (2 * (r : ℝ)) < δ := by
        rw [div_lt_iff₀ (by positivity)]; have := (div_lt_iff₀ hδ).mp hr_gt; nlinarith
      linarith [hU_gt x hxU]
    let D : Set (σ → ℝ) := boxSet σ b \ U
    rcases D.eq_empty_or_nonempty with hD_emp | hD_ne
    · refine ⟨max 1 r₁, le_max_left _ _, fun x hx ↦ hpos_on_U (le_max_left _ _) (le_max_right _ _)
        hx ?_⟩
      by_contra hxU; exact Set.eq_empty_iff_forall_notMem.mp hD_emp x ⟨hx, hxU⟩
    · obtain ⟨x₁, hx₁D, hmax⟩ := ((isCompact_boxSet σ b).diff hU_open).exists_isMaxOn hD_ne
        (continuous_minFeasVal fConstr).continuousOn
      have hmin_neg : minFeasVal fConstr x₁ < 0 := by
        by_contra hnn; push Not at hnn
        exact hx₁D.2 (hK_sub (mem_truncFeasibleSet_iff.mpr
          ⟨hx₁D.1, mem_feasibleSet_iff_minFeasVal_nonneg.mpr hnn⟩))
      let α : ℝ := -minFeasVal fConstr x₁
      have hα_pos : 0 < α := neg_pos.mpr hmin_neg
      let Rmax : ℝ := 1 + Rsum
      have hRmax_pos : 0 < Rmax := by dsimp [Rmax]; positivity
      let Mf : ℝ := polyBoxMax (f - C ρ) b
      let slope : ℝ := 2 * α ^ 2 / Rmax
      have hslope_pos : 0 < slope := by dsimp [slope]; positivity
      let r₂ : ℕ := ⌈(Mf + Rsum) / slope⌉₊ + 1
      let rTilde : ℕ := max 1 (max r₁ r₂)
      have hr1 : 1 ≤ rTilde := le_max_left _ _
      refine ⟨rTilde, hr1, fun x hx ↦ ?_⟩
      by_cases hxU : x ∈ U
      · exact hpos_on_U hr1 ((le_max_left r₁ r₂).trans (le_max_right _ _)) hx hxU
      · have hmin_le : minFeasVal fConstr x ≤ -α := by
          dsimp [α]; linarith [isMaxOn_iff.mp hmax x ⟨hx, hxU⟩]
        rw [minFeasVal_def] at hmin_le
        obtain ⟨j₀, -, hj₀_le⟩ : ∃ j₀ ∈ (Finset.univ : Finset ι), eval x (fConstr j₀) ≤ -α := by
          by_contra! hall; linarith [(Finset.lt_inf'_iff Finset.univ_nonempty).mpr hall]
        have hRj₀_ge : α ≤ polyBoxMax (fConstr j₀) b := by
          have habs := abs_eval_le_polyBoxMax (fConstr j₀) hx
          rw [abs_of_neg (by linarith)] at habs; linarith
        have hRj₀_pos : 0 < polyBoxMax (fConstr j₀) b := hα_pos.trans_le hRj₀_ge
        have hRj₀_le : polyBoxMax (fConstr j₀) b ≤ Rmax := by
          have := Finset.single_le_sum (fun j _ ↦ polyBoxMax_nonneg (fConstr j) hb)
            (Finset.mem_univ j₀)
          dsimp [Rmax]; linarith
        have hbase_ge : 1 + α / Rmax ≤
            1 - (polyBoxMax (fConstr j₀) b)⁻¹ * eval x (fConstr j₀) := by
          have hmul : Rmax⁻¹ * α ≤ (polyBoxMax (fConstr j₀) b)⁻¹ * (-eval x (fConstr j₀)) :=
            mul_le_mul (inv_anti₀ hRj₀_pos hRj₀_le) (by linarith) hα_pos.le
              (inv_nonneg.mpr hRj₀_pos.le)
          rw [div_eq_inv_mul]; linarith
        have hpow_ge : 1 + (2 * (rTilde : ℝ)) * (α / Rmax) ≤
            (1 - (polyBoxMax (fConstr j₀) b)⁻¹ * eval x (fConstr j₀)) ^ (2 * rTilde) := by
          have hαR_nn : 0 ≤ α / Rmax := div_nonneg hα_pos.le hRmax_pos.le
          have hbern := one_add_mul_le_pow
            ((by norm_num : (-2 : ℝ) ≤ 0).trans hαR_nn) (2 * rTilde)
          rw [Nat.cast_mul, Nat.cast_ofNat] at hbern
          exact hbern.trans (pow_le_pow_left₀ (add_nonneg zero_le_one hαR_nn) hbase_ge _)
        have hmain_term : eval x (fConstr j₀) *
            (1 - (polyBoxMax (fConstr j₀) b)⁻¹ * eval x (fConstr j₀)) ^ (2 * rTilde) ≤
              -(α + slope * (rTilde : ℝ)) := by
          have hprod := mul_le_mul (by linarith : α ≤ -eval x (fConstr j₀)) hpow_ge
            (by positivity) (by linarith)
          have heq : α * (1 + (2 * (rTilde : ℝ)) * (α / Rmax)) = α + slope * (rTilde : ℝ) := by
            dsimp [slope]; ring
          linarith
        have herase_le : ∑ j ∈ Finset.univ.erase j₀, eval x (fConstr j) *
            (1 - (polyBoxMax (fConstr j) b)⁻¹ * eval x (fConstr j)) ^ (2 * rTilde) ≤ Rsum :=
          (Finset.sum_le_sum fun j _ ↦ (mul_one_sub_inv_polyBoxMax_pow_le (fConstr j) hx hr1).trans
            (div_le_self (polyBoxMax_nonneg (fConstr j) hb)
              (by exact_mod_cast (show 1 ≤ 2 * rTilde by omega)))).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset j₀ Finset.univ)
              fun j _ _ ↦ polyBoxMax_nonneg (fConstr j) hb)
        have hpen_ge : α + slope * (rTilde : ℝ) - Rsum ≤
            eval x (boxPenaltyPoly fConstr b rTilde) := by
          rw [eval_boxPenaltyPoly, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
          linarith
        have hf_ge : -Mf ≤ eval x f - ρ := by
          have habs := abs_eval_le_polyBoxMax (f - C ρ) hx
          rw [map_sub, eval_C] at habs; exact (abs_le.mp habs).1
        have hr_slope : Mf + Rsum < slope * (rTilde : ℝ) := by
          have h1 : (Mf + Rsum) / slope < (r₂ : ℝ) := by
            dsimp [r₂]; push_cast; linarith [Nat.le_ceil ((Mf + Rsum) / slope)]
          have h2 : (r₂ : ℝ) ≤ (rTilde : ℝ) :=
            Nat.cast_le.mpr ((le_max_right r₁ r₂).trans (le_max_right _ _))
          have := (div_lt_iff₀ hslope_pos).mp (h1.trans_le h2)
          linarith
        linarith
  · rw [not_nonempty_iff] at hι
    refine ⟨1, le_rfl, fun x hx ↦ ?_⟩
    have hxK : x ∈ truncFeasibleSet fConstr b :=
      mem_truncFeasibleSet_iff.mpr ⟨hx, mem_feasibleSet_iff.mpr fun j ↦ isEmptyElim j⟩
    rw [eval_boxPenaltyPoly, Finset.sum_eq_zero fun j _ ↦ isEmptyElim j, neg_zero, add_zero]
    exact hpos x hxK

/-- **Perturbed SOS Theorem on Coordinate Boxes** (Theorem 1, `newSec2.tex:26-39`):
if `0 < b` and `eval x f - ρ > 0` on `truncFeasibleSet fConstr b`, then there exists `rTilde ≥ 1`
such that `f - C ρ + boxPenaltyPoly fConstr b r` is strictly positive on `boxSet σ b` for all
`r ≥ rTilde`, and moreover for every `ε > 0` there exists `rHat ≥ 1` such that
`f - C ρ + ε • thetaBoxPoly σ r b + boxPenaltyPoly fConstr b rTilde` is a sum of squares for all
`r ≥ rHat`. -/
theorem perturbed_sos_box {σ ι : Type*} [Fintype σ] [Fintype ι]
    {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ} {b : ℝ} (hb : 0 < b) {ρ : ℝ}
    (hpos : ∀ x ∈ truncFeasibleSet fConstr b, 0 < eval x f - ρ) :
    ∃ rTilde : ℕ, 1 ≤ rTilde ∧
      (∀ r ≥ rTilde, ∀ x ∈ boxSet σ b, 0 < eval x (f - C ρ + boxPenaltyPoly fConstr b r)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ rHat : ℕ, 1 ≤ rHat ∧
        ∀ r ≥ rHat,
          IsSumSq (f - C ρ + ε • thetaBoxPoly σ r b + boxPenaltyPoly fConstr b rTilde) := by
  obtain ⟨rTilde, hr1, hrpos⟩ := exists_boxPenalty_pos hb.le hpos
  refine ⟨rTilde, hr1, hrpos, fun ε hε ↦ ?_⟩
  let g : MvPolynomial σ ℝ := f - C ρ + boxPenaltyPoly fConstr b rTilde
  have hg_nn : ∀ x : σ → ℝ, (∀ i, x i ∈ Set.Icc (-b) b) → 0 ≤ eval x g := fun x hx ↦
    (hrpos rTilde le_rfl x (mem_boxSet_iff.mpr hx)).le
  obtain ⟨rHat, hrHat1, hsos⟩ := exists_isSumSq_add_smul_thetaBoxPoly g hb hg_nn hε
  refine ⟨rHat, hrHat1, fun r hr ↦ ?_⟩
  have hrew : g + ε • thetaBoxPoly σ r b =
      f - C ρ + ε • thetaBoxPoly σ r b + boxPenaltyPoly fConstr b rTilde := by
    dsimp [g]; abel
  exact hrew ▸ hsos r hr

/-- Specialization of Theorem 1 (`newSec2.tex:26-39`) to a POP possessing a global
minimizer `xStar` and any strict lower bound `ρ < popOptVal f fConstr` on the coordinate box of
radius `boxBound xStar`. -/
theorem perturbed_sos_of_isPOPMinimizer {σ ι : Type*} [Fintype σ] [Fintype ι]
    {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ} {xStar : σ → ℝ}
    (hxStar : IsPOPMinimizer f fConstr xStar) {ρ : ℝ} (hρ : ρ < popOptVal f fConstr) :
    ∃ rTilde : ℕ, 1 ≤ rTilde ∧
      (∀ r ≥ rTilde, ∀ x ∈ boxSet σ (boxBound xStar),
        0 < eval x (f - C ρ + boxPenaltyPoly fConstr (boxBound xStar) r)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ rHat : ℕ, 1 ≤ rHat ∧
        ∀ r ≥ rHat,
          IsSumSq (f - C ρ + ε • thetaBoxPoly σ r (boxBound xStar) +
            boxPenaltyPoly fConstr (boxBound xStar) rTilde) :=
  perturbed_sos_box (boxBound_pos xStar)
    ((forall_eval_sub_pos_on_truncFeasibleSet_iff_lt_popOptVal hxStar).mpr hρ)

/-- Sharp truncated quadratic module order (Eq. (6), `newSec2.tex:158-161`,
cf. `newSec2.tex:48-49`): whenever
`rTilde * (fConstr j).totalDegree + ((fConstr j).totalDegree + 1) / 2 ≤ r` for every constraint
`j`, the negated penalty polynomial `-boxPenaltyPoly fConstr b rTilde` belongs to the truncated
quadratic module `InTruncatedQuadraticModule r fConstr`. -/
theorem neg_boxPenaltyPoly_mem_inTruncatedQuadraticModule {σ ι : Type*} [Fintype ι]
    {fConstr : ι → MvPolynomial σ ℝ} {b : ℝ} {rTilde r : ℕ}
    (hr : ∀ j, rTilde * (fConstr j).totalDegree + ((fConstr j).totalDegree + 1) / 2 ≤ r) :
    InTruncatedQuadraticModule r fConstr (-boxPenaltyPoly fConstr b rTilde) := by
  rw [inTruncatedQuadraticModule_iff]
  refine ⟨0, fun j ↦ (1 - C (polyBoxMax (fConstr j) b)⁻¹ * fConstr j) ^ (2 * rTilde),
    isBoundedDegreeSOS_zero r, fun j ↦ ?_, ?_⟩
  · dsimp only
    have hdeg_le : (fConstr j).totalDegree ≤ 2 * r := by have := hr j; omega
    rw [isLasserreMultSOS_of_totalDegree_le hdeg_le]
    have hsq : (1 - C (polyBoxMax (fConstr j) b)⁻¹ * fConstr j) ^ (2 * rTilde) =
        ((1 - C (polyBoxMax (fConstr j) b)⁻¹ * fConstr j) ^ rTilde) ^ 2 := by
      rw [mul_comm 2 rTilde, pow_mul]
    rw [hsq]
    refine isBoundedDegreeSOS_sq ?_
    have h1 : (1 - C (polyBoxMax (fConstr j) b)⁻¹ * fConstr j).totalDegree ≤
        (fConstr j).totalDegree :=
      (totalDegree_sub_le _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans (by simp)))
    calc ((1 - C (polyBoxMax (fConstr j) b)⁻¹ * fConstr j) ^ rTilde).totalDegree
        ≤ rTilde * (1 - C (polyBoxMax (fConstr j) b)⁻¹ * fConstr j).totalDegree :=
          totalDegree_pow _ _
      _ ≤ rTilde * (fConstr j).totalDegree := Nat.mul_le_mul_left rTilde h1
      _ ≤ lasserreOrder r (fConstr j).totalDegree := by
          rw [lasserreOrder_def]; have := hr j; omega
  · rw [boxPenaltyPoly_def, neg_neg, zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm (fConstr j) _

/-- Counterexample witnessing that the naive inline order (`newSec2.tex:48-49`)
`rTilde * max_j (fConstr j).totalDegree` without the `((fConstr j).totalDegree + 1) / 2` term is
insufficient for membership of `-boxPenaltyPoly` in `InTruncatedQuadraticModule`: for `f = X 0 ^ 2`,
`fConstr 0 = X 0`, and `xStar = 0`, `rTilde = 1` gives `1 * (fConstr 0).totalDegree = 1`, while
`-boxPenaltyPoly fConstr (boxBound xStar) 1 = X 0 * (1 - X 0) ^ 2` has degree `3` and does not lie
in `InTruncatedQuadraticModule 1 fConstr` (cf. Eq. (6), `newSec2.tex:158-161`). -/
theorem not_neg_boxPenaltyPoly_mem_inTruncatedQuadraticModule_naive :
    let f : MvPolynomial (Fin 1) ℝ := X 0 ^ 2
    let fConstr : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ X 0
    let xStar : Fin 1 → ℝ := 0
    IsPOPMinimizer f fConstr xStar ∧ boxBound xStar = 1 ∧ 1 * (fConstr 0).totalDegree = 1 ∧
      ¬ InTruncatedQuadraticModule 1 fConstr (-boxPenaltyPoly fConstr (boxBound xStar) 1) := by
  intro f fConstr xStar
  have hmin : IsPOPMinimizer f fConstr xStar := isPOPMinimizer_iff.mpr
    ⟨mem_feasibleSet_iff.mpr fun _ ↦ by simp [fConstr, xStar],
      fun _ _ ↦ by simp [f, xStar, sq_nonneg]⟩
  have hbox : boxBound xStar = 1 := le_antisymm
    (by rw [boxBound_def, Finset.fold_max_le]; exact ⟨le_rfl, fun _ _ ↦ by simp [xStar]⟩)
    (one_le_boxBound xStar)
  refine ⟨hmin, hbox, by simp [fConstr], fun hmem ↦ ?_⟩
  have hR : polyBoxMax (X 0 : MvPolynomial (Fin 1) ℝ) 1 = 1 := le_antisymm
    (by
      rw [polyBoxMax_def]; refine csSup_le ((boxSet_nonempty (Fin 1) zero_le_one).image _) ?_
      rintro _ ⟨x, hx, rfl⟩; simpa only [eval_X] using mem_boxSet_iff_abs_le.mp hx 0)
    (by
      simpa using (abs_eval_le_polyBoxMax (X 0 : MvPolynomial (Fin 1) ℝ)
        (mem_boxSet_iff_abs_le.mpr fun _ : Fin 1 ↦ (by norm_num : |(1 : ℝ)| ≤ 1))))
  let q : MvPolynomial (Fin 1) ℝ := -boxPenaltyPoly fConstr (boxBound xStar) 1
  have hq_deg : q.totalDegree ≤ 2 := hmem.totalDegree_le
  have hdiff_zero : eval ![3] q - 3 * eval ![2] q + 3 * eval ![1] q - eval ![0] q = 0 := by
    classical
    conv_lhs => rw [q.as_sum]
    simp only [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    have hα_le : α 0 ≤ 2 := by
      have hd : (α.sum fun _ e ↦ e) ≤ 2 := (MvPolynomial.le_totalDegree hα).trans hq_deg
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_one] at hd
    simp only [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_one,
      Matrix.cons_val_zero]
    interval_cases α 0 <;> ring
  have hdiff_six : eval ![3] q - 3 * eval ![2] q + 3 * eval ![1] q - eval ![0] q = 6 := by
    simp only [q, hbox, map_neg, eval_boxPenaltyPoly, Fin.sum_univ_one, fConstr, hR, eval_X,
      Matrix.cons_val_zero]
    norm_num
  linarith

/-- For any POP with a global minimizer `xStar`, any strict lower bound `ρ < popOptVal f fConstr`,
and any `ε > 0`, `f - C ρ + ε • thetaBoxPoly σ r (boxBound xStar)` belongs to the truncated
quadratic module `InTruncatedQuadraticModule r fConstr` for all sufficiently large `r`. -/
theorem mem_inTruncatedQuadraticModule_add_smul_thetaBoxPoly
    {σ ι : Type*} [Fintype σ] [Fintype ι]
    {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ} {xStar : σ → ℝ}
    (hxStar : IsPOPMinimizer f fConstr xStar) {ρ : ℝ} (hρ : ρ < popOptVal f fConstr)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀,
      InTruncatedQuadraticModule r fConstr (f - C ρ + ε • thetaBoxPoly σ r (boxBound xStar)) := by
  obtain ⟨rTilde, -, -, hrHat_ex⟩ := perturbed_sos_of_isPOPMinimizer hxStar hρ
  obtain ⟨rHat, -, hsos⟩ := hrHat_ex ε hε
  let rConstr : ℕ := Finset.univ.sup fun j : ι ↦
    rTilde * (fConstr j).totalDegree + ((fConstr j).totalDegree + 1) / 2
  refine ⟨max (max rHat f.totalDegree) rConstr, fun r hr ↦ ?_⟩
  have hr_hat : rHat ≤ r := ((le_max_left _ _).trans (le_max_left _ _)).trans hr
  have hr_f : f.totalDegree ≤ r := ((le_max_right _ _).trans (le_max_left _ _)).trans hr
  have hr_c : ∀ j : ι,
      rTilde * (fConstr j).totalDegree + ((fConstr j).totalDegree + 1) / 2 ≤ r := fun j ↦
    (Finset.le_sup (f := fun j : ι ↦
      rTilde * (fConstr j).totalDegree + ((fConstr j).totalDegree + 1) / 2)
      (Finset.mem_univ j)).trans ((le_max_right _ _).trans hr)
  have hneg_mem := neg_boxPenaltyPoly_mem_inTruncatedQuadraticModule (b := boxBound xStar) hr_c
  let p : MvPolynomial σ ℝ := f - C ρ + ε • thetaBoxPoly σ r (boxBound xStar) +
    boxPenaltyPoly fConstr (boxBound xStar) rTilde
  have hp_deg : p.totalDegree ≤ 2 * r := (totalDegree_add _ _).trans <| max_le
    ((totalDegree_add _ _).trans <| max_le
      ((totalDegree_sub_le _ _).trans <| max_le (hr_f.trans (by omega))
        (by rw [totalDegree_C]; exact Nat.zero_le _))
      ((totalDegree_smul_le _ _).trans (totalDegree_thetaBoxPoly_le σ r _)))
    (by rw [← totalDegree_neg_eq]; exact hneg_mem.totalDegree_le)
  have hp_mem : InTruncatedQuadraticModule r fConstr p := inTruncatedQuadraticModule_iff.mpr
    ⟨p, 0, isBoundedDegreeSOS_of_isSumSq_of_totalDegree_le (hsos r hr_hat) hp_deg,
      fun j ↦ isLasserreMultSOS_zero r (fConstr j), by simp⟩
  have hrew : p + -boxPenaltyPoly fConstr (boxBound xStar) rTilde =
      f - C ρ + ε • thetaBoxPoly σ r (boxBound xStar) := by dsimp [p]; abel
  exact hrew ▸ hp_mem.add hneg_mem

/-- Feasibility of the unit-coefficient SOS perturbation systems Eqs. (3)–(4) (`newSec2.tex:67-81`):
for any global POP minimizer `xStar` and any strict lower bound `ρ < popOptVal f fConstr`, there
exists `rTilde : ℕ` (independent of `ε`) such that for every `ε > 0`, there exist `hPlus` in
`IsUnitCoeffPoly ∩ IsSumSq` and `h` in `IsUnitCoeffPoly` making `f - C ρ + ε • hPlus +
boxPenaltyPoly fConstr (boxBound xStar) rTilde` and `f - C ρ + ε • h + boxPenaltyPoly fConstr
(boxBound xStar) rTilde` sums of squares. -/
theorem exists_unitCoeff_sos_perturbation {σ ι : Type*} [Fintype σ] [Fintype ι]
    {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ} {xStar : σ → ℝ}
    (hxStar : IsPOPMinimizer f fConstr xStar) {ρ : ℝ} (hρ : ρ < popOptVal f fConstr) :
    ∃ rTilde : ℕ, ∀ ε : ℝ, 0 < ε →
      (∃ hPlus : MvPolynomial σ ℝ, IsUnitCoeffPoly hPlus ∧ IsSumSq hPlus ∧
        IsSumSq (f - C ρ + ε • hPlus + boxPenaltyPoly fConstr (boxBound xStar) rTilde)) ∧
      (∃ h : MvPolynomial σ ℝ, IsUnitCoeffPoly h ∧
        IsSumSq (f - C ρ + ε • h + boxPenaltyPoly fConstr (boxBound xStar) rTilde)) := by
  obtain ⟨rTilde, -, -, hrHat_ex⟩ := perturbed_sos_of_isPOPMinimizer hxStar hρ
  refine ⟨rTilde, fun ε hε ↦ ?_⟩
  obtain ⟨rHat, hrHat1, hsos⟩ := hrHat_ex ε hε
  let θ : MvPolynomial σ ℝ := thetaBoxPoly σ rHat (boxBound xStar)
  exact ⟨⟨θ, isUnitCoeffPoly_thetaBoxPoly hrHat1 (one_le_boxBound xStar),
    isSumSq_thetaBoxPoly σ rHat (boxBound xStar), hsos rHat le_rfl⟩,
    ⟨θ, isUnitCoeffPoly_thetaBoxPoly hrHat1 (one_le_boxBound xStar), hsos rHat le_rfl⟩⟩

end PerturbedSOSBox

/-! ### 2. Approximation bounds for perturbed sparse SOS -/

section PerturbedSparseApprox

/-- Feasible set `lasserreSOSFeasibleSet (f + ε • thetaBoxPoly σ r b) fConstr r` of Lasserre's
order-`r` SOS relaxation Eq. (8) (`newSec2.tex:173-178`) applied to the
perturbed POP objective `f + ε • thetaBoxPoly σ r b`. -/
@[expose]
noncomputable def perturbedLasserreFeasibleSet {σ ι : Type*} [Fintype σ] [Fintype ι]
    (f : MvPolynomial σ ℝ) (fConstr : ι → MvPolynomial σ ℝ) (b ε : ℝ) (r : ℕ) : Set ℝ :=
  lasserreSOSFeasibleSet (f + ε • thetaBoxPoly σ r b) fConstr r

theorem perturbedLasserreFeasibleSet_def {σ ι : Type*} [Fintype σ] [Fintype ι]
    (f : MvPolynomial σ ℝ) (fConstr : ι → MvPolynomial σ ℝ) (b ε : ℝ) (r : ℕ) :
    perturbedLasserreFeasibleSet f fConstr b ε r =
      lasserreSOSFeasibleSet (f + ε • thetaBoxPoly σ r b) fConstr r := rfl

@[simp, grind =] theorem mem_perturbedLasserreFeasibleSet_iff {σ ι : Type*} [Fintype σ] [Fintype ι]
    {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ} {b ε : ℝ} {r : ℕ} {ρ : ℝ} :
    ρ ∈ perturbedLasserreFeasibleSet f fConstr b ε r ↔
      InTruncatedQuadraticModule r fConstr (f + ε • thetaBoxPoly σ r b - C ρ) := Iff.rfl

/-- Optimal value `ρ̂(ε, r) = sSup (perturbedLasserreFeasibleSet f fConstr b ε r)` of the order-`r`
Lasserre SOS relaxation Eq. (8) (`newSec2.tex:173-178`) of the `ε`-perturbed
POP. -/
@[expose]
noncomputable def perturbedLasserreOptVal {σ ι : Type*} [Fintype σ] [Fintype ι]
    (f : MvPolynomial σ ℝ) (fConstr : ι → MvPolynomial σ ℝ) (b ε : ℝ) (r : ℕ) : ℝ :=
  sSup (perturbedLasserreFeasibleSet f fConstr b ε r)

theorem perturbedLasserreOptVal_def {σ ι : Type*} [Fintype σ] [Fintype ι]
    (f : MvPolynomial σ ℝ) (fConstr : ι → MvPolynomial σ ℝ) (b ε : ℝ) (r : ℕ) :
    perturbedLasserreOptVal f fConstr b ε r = sSup (perturbedLasserreFeasibleSet f fConstr b ε r) :=
  rfl

/-- Whenever `rTilde * (fConstr j).totalDegree + ((fConstr j).totalDegree + 1) / 2 ≤ r` for all `j`,
every feasible lower bound of the perturbed sparse SOS relaxation is feasible for the perturbed
Lasserre SOS relaxation of the same order `r`. -/
theorem perturbedSparseSOSFeasibleSet_subset_perturbedLasserreFeasibleSet
    {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]
    (f : MvPolynomial σ ℝ) (fConstr : ι → MvPolynomial σ ℝ) (b ε : ℝ) {rTilde r : ℕ}
    (hr : ∀ j, rTilde * (fConstr j).totalDegree + ((fConstr j).totalDegree + 1) / 2 ≤ r) :
    perturbedSparseSOSFeasibleSet f fConstr b ε rTilde r ⊆
      perturbedLasserreFeasibleSet f fConstr b ε r := by
  intro ρ hρ
  obtain ⟨σ₀, σm, hσ₀, hσm, heq⟩ := mem_perturbedSparseSOSFeasibleSet_iff.mp hρ
  refine mem_perturbedLasserreFeasibleSet_iff.mpr (inTruncatedQuadraticModule_iff.mpr
    ⟨σ₀, σm, hσ₀, fun j ↦ ?_, ?_⟩)
  · rw [isLasserreMultSOS_of_totalDegree_le (by have := hr j; omega)]
    refine ((hσm j).isBoundedDegreeSOS fun _ hα ↦
      totalDegree_le_of_mem_nsmul_augSupport hα).mono ?_
    rw [lasserreOrder_def]; have := hr j; omega
  · rw [show ∑ j, σm j * fConstr j = ∑ j, fConstr j * σm j from
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _, ← heq]; abel

/-- **Perturbed Sparse SOS Two-Sided Approximation Theorem** (Theorem 2, `newSec2.tex:149-154`):
without any compactness or Archimedean hypothesis on `feasibleSet fConstr`, if `xStar` is a global
POP minimizer of `f` on `feasibleSet fConstr`, then for every `ε > 0` there exist `rTilde, r : ℕ`
such that `popOptVal f fConstr - ε ≤ perturbedSparseSOSOptVal f fConstr (boxBound xStar) ε rTilde r`
and `perturbedSparseSOSOptVal f fConstr (boxBound xStar) ε rTilde r ≤ popOptVal f fConstr + ε *
((Fintype.card σ : ℝ) + 1)`. -/
theorem exists_perturbedSparseSOSOptVal_bounds
    {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]
    {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ} {xStar : σ → ℝ}
    (hxStar : IsPOPMinimizer f fConstr xStar) {ε : ℝ} (hε : 0 < ε) :
    ∃ rTilde r : ℕ,
      popOptVal f fConstr - ε ≤
        perturbedSparseSOSOptVal f fConstr (boxBound xStar) ε rTilde r ∧
      perturbedSparseSOSOptVal f fConstr (boxBound xStar) ε rTilde r ≤
        popOptVal f fConstr + ε * ((Fintype.card σ : ℝ) + 1) := by
  let fStar : ℝ := popOptVal f fConstr
  let b : ℝ := boxBound xStar
  obtain ⟨rTilde, -, -, hrHat_ex⟩ := perturbed_sos_of_isPOPMinimizer hxStar
    (by dsimp [fStar]; linarith : fStar - ε < popOptVal f fConstr)
  obtain ⟨rHat, -, hsos⟩ := hrHat_ex ε hε
  let rConstr : ℕ := Finset.univ.sup fun j : ι ↦
    rTilde * (fConstr j).totalDegree + ((fConstr j).totalDegree + 1) / 2
  let r : ℕ := max (max rHat f.totalDegree) rConstr
  have hr_hat : rHat ≤ r := (le_max_left _ _).trans (le_max_left _ _)
  have hr_f : f.totalDegree ≤ r := (le_max_right _ _).trans (le_max_left _ _)
  have hr_c : ∀ j : ι,
      rTilde * (fConstr j).totalDegree + ((fConstr j).totalDegree + 1) / 2 ≤ r := fun j ↦
    (Finset.le_sup (f := fun j : ι ↦
      rTilde * (fConstr j).totalDegree + ((fConstr j).totalDegree + 1) / 2)
      (Finset.mem_univ j)).trans (le_max_right _ _)
  let σ₀ : MvPolynomial σ ℝ :=
    f - C (fStar - ε) + ε • thetaBoxPoly σ r b + boxPenaltyPoly fConstr b rTilde
  let σm : ι → MvPolynomial σ ℝ :=
    fun j ↦ (1 - C (polyBoxMax (fConstr j) b)⁻¹ * fConstr j) ^ (2 * rTilde)
  have hneg_mem := neg_boxPenaltyPoly_mem_inTruncatedQuadraticModule (b := b) hr_c
  have hσ₀_deg : σ₀.totalDegree ≤ 2 * r := (totalDegree_add _ _).trans <| max_le
    ((totalDegree_add _ _).trans <| max_le
      ((totalDegree_sub_le _ _).trans <| max_le (hr_f.trans (by omega))
        (by rw [totalDegree_C]; exact Nat.zero_le _))
      ((totalDegree_smul_le _ _).trans (totalDegree_thetaBoxPoly_le σ r b)))
    (by rw [← totalDegree_neg_eq]; exact hneg_mem.totalDegree_le)
  have hfeas_sparse : fStar - ε ∈ perturbedSparseSOSFeasibleSet f fConstr b ε rTilde r := by
    refine mem_perturbedSparseSOSFeasibleSet_iff.mpr
      ⟨σ₀, σm, isBoundedDegreeSOS_of_isSumSq_of_totalDegree_le (hsos r hr_hat) hσ₀_deg,
        fun j ↦ isSupportedSOS_one_sub_C_mul_pow (fConstr j) (polyBoxMax (fConstr j) b)⁻¹ rTilde,
        ?_⟩
    dsimp [σ₀, σm]; rw [boxPenaltyPoly_def]; abel
  have hne_K : (feasibleSet fConstr).Nonempty := ⟨xStar, hxStar.mem_feasibleSet⟩
  refine ⟨rTilde, r, ?_, ?_⟩
  · rw [perturbedSparseSOSOptVal_def]
    exact le_csSup (bddAbove_perturbedSparseSOSFeasibleSet_of_nonempty f hne_K b ε rTilde r)
      hfeas_sparse
  · have hsub :=
      perturbedSparseSOSFeasibleSet_subset_perturbedLasserreFeasibleSet f fConstr b ε hr_c
    have hle_las : perturbedSparseSOSOptVal f fConstr b ε rTilde r ≤
        perturbedLasserreOptVal f fConstr b ε r := by
      rw [perturbedSparseSOSOptVal_def, perturbedLasserreOptVal_def,
        perturbedLasserreFeasibleSet_def]
      exact csSup_le_csSup (bddAbove_lasserreSOSFeasibleSet_of_nonempty _ hne_K r)
        ⟨fStar - ε, hfeas_sparse⟩ hsub
    refine hle_las.trans ?_
    rw [perturbedLasserreOptVal_def]
    refine csSup_le ⟨fStar - ε, hsub hfeas_sparse⟩ fun ρ hρ ↦ ?_
    rw [perturbedLasserreFeasibleSet_def] at hρ
    have hev := le_eval_of_mem_popLowerBoundSet
      (lasserreSOSFeasibleSet_subset_popLowerBoundSet _ fConstr r hρ) hxStar.mem_feasibleSet
    rw [smul_eq_C_mul, map_add, map_mul, eval_C, ← hxStar.popOptVal_eq] at hev
    have hθ := eval_thetaBoxPoly_le_card_add_one r (boxBound_pos xStar)
      (mem_boxSet_iff.mp (mem_boxSet_boxBound xStar))
    dsimp [fStar, b] at *; nlinarith

/-- Arbitrary-precision approximation of `popOptVal f fConstr` by `perturbedSparseSOSOptVal` without
Archimedean assumptions (Theorem 2, `newSec2.tex:149-154`): for every tolerance
`δ > 0`, there exist `ε > 0` and `rTilde, r : ℕ` such that
`|perturbedSparseSOSOptVal f fConstr (boxBound xStar) ε rTilde r - popOptVal f fConstr| ≤ δ`. -/
theorem exists_perturbedSparseSOSOptVal_approx
    {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]
    {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ} {xStar : σ → ℝ}
    (hxStar : IsPOPMinimizer f fConstr xStar) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ rTilde r : ℕ,
      |perturbedSparseSOSOptVal f fConstr (boxBound xStar) ε rTilde r -
        popOptVal f fConstr| ≤ δ := by
  let denom : ℝ := (Fintype.card σ : ℝ) + 1
  have hdenom_ge : 1 ≤ denom := by
    dsimp [denom]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card σ)]
  have hdenom_pos : 0 < denom := zero_lt_one.trans_le hdenom_ge
  let ε : ℝ := δ / denom
  have hε_pos : 0 < ε := div_pos hδ hdenom_pos
  obtain ⟨rTilde, r, hlo, hhi⟩ := exists_perturbedSparseSOSOptVal_bounds hxStar hε_pos
  have hε_le : ε ≤ δ := div_le_self hδ.le hdenom_ge
  have hε_mul : ε * denom = δ := div_mul_cancel₀ δ hdenom_pos.ne'
  exact ⟨ε, hε_pos, rTilde, r, abs_le.mpr ⟨by linarith, by dsimp [denom] at hε_mul; linarith⟩⟩

end PerturbedSparseApprox

/-! ### 3. Even-order redundancy of Adaptive SOS on quadratic optimization -/

section QuadraticEvenOrder

/-- Multivariate quadratic polynomial `xᵀ P x + cᵀ x + γ` represented in `MvPolynomial σ ℝ` as
`(∑ i, ∑ k, C (P i k) * X i * X k) + (∑ i, C (c i) * X i) + C γ`. -/
@[expose]
noncomputable def quadFormPoly {σ : Type*} [Fintype σ]
    (P : Matrix σ σ ℝ) (c : σ → ℝ) (γ : ℝ) : MvPolynomial σ ℝ :=
  (∑ i : σ, ∑ k : σ, C (P i k) * X i * X k) + (∑ i : σ, C (c i) * X i) + C γ

theorem quadFormPoly_def {σ : Type*} [Fintype σ] (P : Matrix σ σ ℝ) (c : σ → ℝ) (γ : ℝ) :
    quadFormPoly P c γ =
      (∑ i : σ, ∑ k : σ, C (P i k) * X i * X k) + (∑ i : σ, C (c i) * X i) + C γ := rfl

@[simp, grind =] theorem eval_quadFormPoly {σ : Type*} [Fintype σ]
    (P : Matrix σ σ ℝ) (c : σ → ℝ) (γ : ℝ) (x : σ → ℝ) :
    eval x (quadFormPoly P c γ) = dotProduct x (P.mulVec x) + dotProduct c x + γ := by
  rw [quadFormPoly_def, map_add, map_add, eval_C]; congr 1; congr 1
  · simp only [map_sum, map_mul, eval_C, eval_X, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp [dotProduct]

/-- Homogeneous-plus-linear quadratic polynomial `xᵀ P x + cᵀ x = quadFormPoly P c 0` without a
constant term. -/
@[expose]
noncomputable def quadFormLinPoly {σ : Type*} [Fintype σ] (P : Matrix σ σ ℝ) (c : σ → ℝ) :
    MvPolynomial σ ℝ := quadFormPoly P c 0

theorem quadFormLinPoly_def {σ : Type*} [Fintype σ] (P : Matrix σ σ ℝ) (c : σ → ℝ) :
    quadFormLinPoly P c = quadFormPoly P c 0 := rfl

@[simp, grind =] theorem eval_quadFormLinPoly {σ : Type*} [Fintype σ]
    (P : Matrix σ σ ℝ) (c : σ → ℝ) (x : σ → ℝ) :
    eval x (quadFormLinPoly P c) = dotProduct x (P.mulVec x) + dotProduct c x := by
  rw [quadFormLinPoly_def, eval_quadFormPoly, add_zero]

/-- Every quadratic polynomial `quadFormPoly P c γ` has total degree at most `2`. -/
theorem totalDegree_quadFormPoly_le {σ : Type*} [Fintype σ]
    (P : Matrix σ σ ℝ) (c : σ → ℝ) (γ : ℝ) : (quadFormPoly P c γ).totalDegree ≤ 2 := by
  rw [quadFormPoly_def]
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) (by simp))
  · refine totalDegree_finset_sum_le Finset.univ _ fun i _ ↦
      totalDegree_finset_sum_le Finset.univ _ fun k _ ↦ ?_
    have h1 : (C (P i k) * (X i : MvPolynomial σ ℝ)).totalDegree ≤ 1 :=
      (totalDegree_mul _ _).trans (by simp)
    exact (totalDegree_mul _ _).trans ((Nat.add_le_add_right h1 _).trans (by simp))
  · exact totalDegree_finset_sum_le Finset.univ _ fun i _ ↦ (totalDegree_mul _ _).trans (by simp)

/-- Every homogeneous-plus-linear quadratic polynomial `quadFormLinPoly P c` has total degree at
most `2`. -/
theorem totalDegree_quadFormLinPoly_le {σ : Type*} [Fintype σ] (P : Matrix σ σ ℝ) (c : σ → ℝ) :
    (quadFormLinPoly P c).totalDegree ≤ 2 := totalDegree_quadFormPoly_le P c 0

private lemma eval_second_diff_eq_zero_of_totalDegree_le_one {σ : Type*}
    {q : MvPolynomial σ ℝ} (hq : q.totalDegree ≤ 1) (v : σ → ℝ) :
    eval ((2 : ℝ) • v) q - 2 * eval v q + eval (0 : σ → ℝ) q = 0 := by
  classical
  have hscale (t : ℝ) (α : σ →₀ ℕ) (r : ℝ) :
      eval (t • v) (monomial α r) = t ^ α.degree * eval v (monomial α r) := by
    simp only [eval_monomial, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    change r * (t ^ α.degree * ∏ x ∈ α.support, v x ^ α x) =
      t ^ α.degree * (r * ∏ x ∈ α.support, v x ^ α x); ring
  rw [show (0 : σ → ℝ) = (0 : ℝ) • v from (zero_smul ℝ v).symm]
  conv_lhs => rw [q.as_sum]
  simp only [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun α hα ↦ ?_
  rw [hscale 2 α, hscale 0 α]
  have hd : α.degree ≤ 1 := (MvPolynomial.le_totalDegree hα).trans hq
  interval_cases α.degree <;> ring

/-- For a symmetric matrix `P : Matrix σ σ ℝ`, `quadFormPoly P c γ` has total degree equal to `2`
if and only if `P ≠ 0`. -/
theorem totalDegree_quadFormPoly_eq_two_iff_ne_zero {σ : Type*} [Fintype σ]
    {P : Matrix σ σ ℝ} (hP : P.IsSymm) (c : σ → ℝ) (γ : ℝ) :
    (quadFormPoly P c γ).totalDegree = 2 ↔ P ≠ 0 := by
  classical
  refine ⟨fun hdeg hP0 ↦ ?_, fun hPne ↦ ?_⟩
  · subst hP0
    have hle1 : (quadFormPoly (0 : Matrix σ σ ℝ) c γ).totalDegree ≤ 1 := by
      rw [quadFormPoly_def, show (∑ i : σ, ∑ k : σ,
        C ((0 : Matrix σ σ ℝ) i k) * (X i : MvPolynomial σ ℝ) * X k) = 0 by simp, zero_add]
      exact (totalDegree_add _ _).trans (max_le
        (totalDegree_finset_sum_le Finset.univ _ fun i _ ↦ (totalDegree_mul _ _).trans (by simp))
        (by simp))
    omega
  · have hdeg_le := totalDegree_quadFormPoly_le P c γ
    by_contra hne2
    have hle1 : (quadFormPoly P c γ).totalDegree ≤ 1 := by omega
    have hquad_zero (v : σ → ℝ) : dotProduct v (P.mulVec v) = 0 := by
      have hz := eval_second_diff_eq_zero_of_totalDegree_le_one hle1 v
      simp only [eval_quadFormPoly, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
        smul_eq_mul, Matrix.mulVec_zero, dotProduct_zero] at hz; linarith
    apply hPne; ext i k; rw [Matrix.zero_apply]
    let e (j : σ) : σ → ℝ := Pi.single j 1
    have hbil (a b : σ) : dotProduct (e a) (P.mulVec (e b)) = P a b := by
      simp [e, Matrix.mulVec, dotProduct, Pi.single_apply]
    have hii : P i i = 0 := hbil i i ▸ hquad_zero (e i)
    have hkk : P k k = 0 := hbil k k ▸ hquad_zero (e k)
    have hik_sum : P i i + P i k + P k i + P k k = 0 := by
      have hz := hquad_zero (e i + e k)
      rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
        hbil, hbil, hbil, hbil] at hz; linarith
    have hsymm : P k i = P i k := by
      simpa only [Matrix.transpose_apply] using congrFun (congrFun hP i) k
    linarith

/-- **Even-Order Redundancy of Adaptive SOS (Feasible Set)** (Proposition 3, `newSec2.tex:319-321`,
Eqs. (11), (13), `newSec2.tex:342-359`): when `1 ≤ r`, `r` is even,
`f.totalDegree ≤ 2 * (r - 1)`, and every constraint `fConstr j` has exact total degree `2`, the
Adaptive SOS feasible set at order `r` coincides with that at order `r - 1`. -/
theorem adaptiveSOSFeasibleSet_even_eq_pred {σ ι : Type*} [DecidableEq σ] [Fintype ι]
    {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ} {r : ℕ} (hr_pos : 1 ≤ r)
    (hr_even : Even r) (hf : f.totalDegree ≤ 2 * (r - 1))
    (hdeg : ∀ j, (fConstr j).totalDegree = 2) :
    adaptiveSOSFeasibleSet f fConstr r = adaptiveSOSFeasibleSet f fConstr (r - 1) := by
  obtain ⟨k, rfl⟩ := hr_even
  have hk1 : 1 ≤ k := by omega
  have hsupp_eq (j : ι) :
      adaptiveSupportSet (k + k) (fConstr j) = adaptiveSupportSet (k + k - 1) (fConstr j) := by
    rw [adaptiveSupportSet_of_totalDegree_le (by rw [hdeg j]; omega),
      adaptiveSupportSet_of_totalDegree_le (by rw [hdeg j]; omega), hdeg j,
      adaptiveOrder_two, adaptiveOrder_two]; congr 1; omega
  ext ρ; simp only [mem_adaptiveSOSFeasibleSet_iff]
  refine ⟨fun ⟨σ₀, σm, hσ₀, hσm, heq⟩ ↦ ?_, fun ⟨σ₀, σm, hσ₀, hσm, heq⟩ ↦ ?_⟩
  · refine ⟨σ₀, σm, ?_, fun j ↦ hsupp_eq j ▸ hσm j, heq⟩
    have hσ₀_deg : σ₀.totalDegree ≤ 2 * (k + k - 1) := by
      rw [← heq]
      refine (totalDegree_sub_le _ _).trans (max_le ((totalDegree_sub_le _ _).trans
        (max_le hf (by simp))) (totalDegree_finset_sum_le Finset.univ _ fun j _ ↦ ?_))
      have hsmj : IsSupportedSOS ((k - 1) • augSupport (fConstr j)) (σm j) := by
        have hord : adaptiveSupportSet (k + k) (fConstr j) = (k - 1) • augSupport (fConstr j) := by
          rw [adaptiveSupportSet_of_totalDegree_le (by rw [hdeg j]; omega), hdeg j,
            adaptiveOrder_two]; congr 1; omega
        exact hord ▸ hσm j
      have hdeg_σm : (σm j).totalDegree ≤ 2 * ((k - 1) * 2) := by
        have := hsmj.totalDegree_le fun _ hα ↦ totalDegree_le_of_mem_nsmul_augSupport hα
        rwa [hdeg j] at this
      exact (totalDegree_mul _ _).trans <|
        (show (fConstr j).totalDegree + (σm j).totalDegree ≤ 2 + 2 * ((k - 1) * 2) by
          rw [hdeg j]; exact Nat.add_le_add_left hdeg_σm 2).trans_eq (by omega)
    exact isBoundedDegreeSOS_of_isSumSq_of_totalDegree_le hσ₀.isSumSq hσ₀_deg
  · exact ⟨σ₀, σm, hσ₀.mono (by omega), fun j ↦ (hsupp_eq j).symm ▸ hσm j, heq⟩

/-- **Even-Order Redundancy of Adaptive SOS (Optimal Value)** (Proposition 3,
`newSec2.tex:319-321`, Eqs. (11), (13), `newSec2.tex:342-359`):
under the hypotheses of `adaptiveSOSFeasibleSet_even_eq_pred`, `adaptiveSOSOptVal f fConstr r`
equals `adaptiveSOSOptVal f fConstr (r - 1)`. -/
theorem adaptiveSOSOptVal_even_eq_pred {σ ι : Type*} [DecidableEq σ] [Fintype ι]
    {f : MvPolynomial σ ℝ} {fConstr : ι → MvPolynomial σ ℝ} {r : ℕ} (hr_pos : 1 ≤ r)
    (hr_even : Even r) (hf : f.totalDegree ≤ 2 * (r - 1))
    (hdeg : ∀ j, (fConstr j).totalDegree = 2) :
    adaptiveSOSOptVal f fConstr r = adaptiveSOSOptVal f fConstr (r - 1) := by
  rw [adaptiveSOSOptVal_def, adaptiveSOSOptVal_def,
    adaptiveSOSFeasibleSet_even_eq_pred hr_pos hr_even hf hdeg]

/-- **Quadratic Optimization Even-Order Redundancy** (Proposition 3, `newSec2.tex:319-321`,
unlabeled in source; QOP Eq. (10), `newSec2.tex:311-317`): for a quadratic optimization
problem with objective `quadFormLinPoly P₀ c₀` and quadratic constraints
`quadFormPoly (P j) (c j) (γ j)` each of total degree `2`, `adaptiveSOSOptVal` at any positive
even relaxation order `r` equals that at `r - 1`. -/
theorem adaptiveSOSOptVal_qop_even_eq_pred {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]
    (P₀ : Matrix σ σ ℝ) (c₀ : σ → ℝ) (P : ι → Matrix σ σ ℝ) (c : ι → σ → ℝ) (γ : ι → ℝ)
    {r : ℕ} (hr_pos : 1 ≤ r) (hr_even : Even r)
    (hdeg : ∀ j, (quadFormPoly (P j) (c j) (γ j)).totalDegree = 2) :
    adaptiveSOSOptVal (quadFormLinPoly P₀ c₀) (fun j ↦ quadFormPoly (P j) (c j) (γ j)) r =
      adaptiveSOSOptVal (quadFormLinPoly P₀ c₀)
        (fun j ↦ quadFormPoly (P j) (c j) (γ j)) (r - 1) := by
  obtain ⟨k, hk⟩ := hr_even
  exact adaptiveSOSOptVal_even_eq_pred hr_pos ⟨k, hk⟩
    ((totalDegree_quadFormLinPoly_le P₀ c₀).trans (by omega)) hdeg

end QuadraticEvenOrder

end Papers.arxiv_1304_0065
