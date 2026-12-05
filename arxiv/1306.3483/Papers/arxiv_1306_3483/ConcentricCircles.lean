module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelito Camacho Calderón, Adriana Ortiz
   Rodríguez, "On the realization problem of plane real algebraic curves as Hessian curves",
   arXiv:1306.3483, https://arxiv.org/abs/1306.3483. Public domain dedication under CC Public
   Domain (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_1306_3483.CurveTopology
public import Papers.arxiv_1306_3483.PolynomialRoots
public import Papers.arxiv_1306_3483.SurfaceContact
public import TauCeti.Analysis.Normed.Module.FilledHull

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Concentric Circles Realized as Hessian Curves (Even and Odd Cases)

Formalization of Sections 2 and 3 (Theorems `\label{teo-par}` and `\label{teo-impar}`) of
`arXiv:1306.3483v1`, realizing any finite number of concentric circles in $\mathbb{R}^2$ as the
non-singular Hessian curve of a polynomial (even number $2(n - 1)$) or a smooth rational radial
function (odd number $2n - 1$), together with the classification of the unbounded complementary
component as elliptic (even case) or hyperbolic (odd case), under standard Lean axioms.

## Main declarations

1. **Unbounded complementary component**:
   `eq_compl_filledHull_of_unbounded_connectedComponent`.
2. **Even case (Section 2, Theorem `\label{teo-par}`)**:
   `evenRadialPoly`, `evenRadialMvPoly`, `evenRadialMvPoly_eval`, `totalDegree_evenRadialMvPoly`,
   `evenRadialG`, `evenRadialS`, `evenRadialT`, `evenRadialFtilde`, `evenRadialStilde`,
   `evenRadialTtilde`, `isHessianCurve_evenRadialPoly`, `hessianFunc_evenRadialPoly`,
   `deriv_evenRadialFtilde`, `iteratedDeriv_two_evenRadialFtilde`,
   `erratum_teoPar_ftilde_second_deriv_counterexample`, `theorem_concentricCircles_even`,
   `concentricCircles_even_witness`.
3. **Odd case (Section 3, Theorem `\label{teo-impar}`)**:
   `oddRadialFunc`, `oddRadialS`, `oddRadialT`, `oddRadialSPoly`, `oddRadialTPoly`,
   `oddRadialFtilde`, `oddRadialStilde`, `oddRadialTtilde`, `isHessianCurve_oddRadialFunc`,
   `hessianFunc_oddRadialFunc`, `deriv_oddRadialFtilde`, `iteratedDeriv_two_oddRadialFtilde`,
   `theorem_concentricCircles_odd`, `concentricCircles_odd_witness`.

## Source correspondence

- Section 2 (`ovalos-anidados-par.tex`, Theorem `\label{teo-par}`):
  `evenRadialPoly`, `evenRadialMvPoly`, `totalDegree_evenRadialMvPoly`, `evenRadialS`,
  `evenRadialT`, `evenRadialFtilde`, `evenRadialStilde`, `evenRadialTtilde`,
  `isHessianCurve_evenRadialPoly`, `hessianFunc_evenRadialPoly`, `deriv_evenRadialFtilde`,
  `iteratedDeriv_two_evenRadialFtilde`, `theorem_concentricCircles_even`.
- Section 3 (`ovalos-anidados-impar.tex`,
  Theorem `\label{teo-impar}`):
  `oddRadialFunc`, `oddRadialS`, `oddRadialT`, `oddRadialStilde`, `oddRadialTtilde`,
  `isHessianCurve_oddRadialFunc`, `hessianFunc_oddRadialFunc`, `deriv_oddRadialFtilde`,
  `iteratedDeriv_two_oddRadialFtilde`, `theorem_concentricCircles_odd`.

## Formalization Notes

- Proof of Theorem `\label{teo-par}`
  (`ovalos-anidados-par.tex:35`):
  the source omits a factor of `2` in stating $\widetilde{f}_{xx}(x) = \widetilde{t}(x)$; the
  exact identity is `iteratedDeriv 2 (evenRadialFtilde m) x = 2 * evenRadialTtilde m x`, and
  `erratum_teoPar_ftilde_second_deriv_counterexample` exhibits the unscaled discrepancy at `n = 2`,
  `m = ![1, 2]`, `x = 0` (`-10 ≠ -5`).
-/

public section

namespace Papers.arxiv_1306_3483

open Filter Function Metric Polynomial Set WithLp
open scoped ContDiff Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Unbounded complementary component and shared interlacing infrastructure -/

/-- Any unbounded connected component of the complement of a bounded set `C ⊆ ℝ²` coincides with
`(TauCeti.filledHull C)ᶜ`. -/
theorem eq_compl_filledHull_of_unbounded_connectedComponent {C U : Set ℝ²}
    (hC : Bornology.IsBounded C) (hU : ∃ p ∈ Cᶜ, U = connectedComponentIn Cᶜ p)
    (_hunbdd : ¬ Bornology.IsBounded U) :
    U = (TauCeti.filledHull C)ᶜ := by
  obtain ⟨p, -, rfl⟩ := hU
  have hp : p ∉ TauCeti.filledHull C := by rwa [TauCeti.mem_filledHull_iff]
  have hrank : 1 < Module.rank ℝ ℝ² := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  exact (TauCeti.compl_filledHull_eq_connectedComponentIn hrank hC hp).symm

private lemma eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (evalRingHom x) f s

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]

private lemma contDiff_eval_poly (P : ℝ[X]) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun x : ℝ ↦ P.eval x) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa [eval_add] using hp.add hq
  | monomial n a => simpa [eval_monomial] using contDiff_const.mul (contDiff_id.pow n)

private lemma normSq2_eq_sq_dist_zero (p : ℝ²) : normSq2 p = dist p 0 ^ 2 := by
  rw [dist_zero_right, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [normSq2_apply]

private lemma prod_linear_eq_of_strictMono_roots {M : ℕ} {s : Fin M → ℝ} (hs : StrictMono s)
    {P : ℝ[X]} (hP : P ≠ 0) (hdeg : P.natDegree ≤ M) (hroots : ∀ k, P.eval (s k) = 0) :
    P = C P.leadingCoeff * ∏ k : Fin M, (X - C (s k)) := by
  classical
  let S : Finset ℝ := Finset.univ.image s
  have hS_card : S.card = M := by
    rw [Finset.card_image_of_injective _ hs.injective, Finset.card_fin]
  have hS_sub : S.val ⊆ P.roots := fun x hx ↦ by
    rcases Finset.mem_image.mp (Finset.mem_def.mpr hx) with ⟨k, -, rfl⟩
    exact (mem_roots hP).mpr (hroots k)
  have hcard_le : S.card ≤ P.roots.card :=
    Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hS_sub)
  have hdeg_eq : P.natDegree = M := le_antisymm hdeg (hS_card ▸ hcard_le.trans P.card_roots')
  have hcard_eq : P.roots.card = P.natDegree := le_antisymm P.card_roots' (by omega)
  have hsplits : P.Splits := splits_iff_card_roots.mpr hcard_eq
  have htoFinset_eq : P.roots.toFinset = S :=
    (Finset.eq_of_subset_of_card_le (fun x hx ↦ Multiset.mem_toFinset.mpr (hS_sub hx))
      (le_trans (Multiset.toFinset_card_le _) (by rw [hS_card]; omega))).symm
  have hnodup : P.roots.Nodup :=
    Multiset.toFinset_card_eq_card_iff_nodup.mp (by rw [htoFinset_eq, hcard_eq, hdeg_eq, hS_card])
  have hroots_val : P.roots = S.val := by rw [← htoFinset_eq]; exact hnodup.dedup.symm
  conv_lhs => rw [hsplits.eq_prod_roots, hroots_val]
  congr 1; rw [← Finset.prod_eq_multiset_prod]
  exact Finset.prod_image (fun i _ j _ hij ↦ hs.injective hij)

private lemma neg_one_pow_mul_eval_lt_pos {M : ℕ} {P : ℝ[X]} {u : Fin M → ℝ}
    (hP : P = C P.leadingCoeff * ∏ k : Fin M, (X - C (u k)))
    (hlc : 0 < P.leadingCoeff) {x : ℝ} (hx : ∀ k : Fin M, x < u k) :
    0 < (-1 : ℝ) ^ M * P.eval x := by
  have heval : P.eval x = P.leadingCoeff * ∏ k : Fin M, (x - u k) := by
    conv_lhs => rw [hP]; simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  have hneg_prod : (-1 : ℝ) ^ M * ∏ k : Fin M, (x - u k) = ∏ k : Fin M, (u k - x) := by
    rw [show (-1 : ℝ) ^ M = ∏ _ : Fin M, (-1 : ℝ) by simp, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ by ring
  rw [heval, show (-1 : ℝ) ^ M * (P.leadingCoeff * ∏ k : Fin M, (x - u k)) =
    P.leadingCoeff * ((-1 : ℝ) ^ M * ∏ k : Fin M, (x - u k)) by ring, hneg_prod]
  exact mul_pos hlc (Finset.prod_pos fun k _ ↦ sub_pos.mpr (hx k))

private lemma neg_one_pow_mul_derivative_eval_root_pos {M : ℕ} {P : ℝ[X]} {u : Fin M → ℝ}
    (hu : StrictMono u) (hP : P = C P.leadingCoeff * ∏ k : Fin M, (X - C (u k)))
    (hlc : 0 < P.leadingCoeff) (j : Fin M) :
    0 < (-1 : ℝ) ^ (M - 1 - j.val) * P.derivative.eval (u j) := by
  classical
  have hderiv : P.derivative =
      C P.leadingCoeff * ∑ i : Fin M, ∏ k ∈ Finset.univ.erase i, (X - C (u k)) := by
    conv_lhs => rw [hP, derivative_C_mul, derivative_prod_finset]
    simp_rw [derivative_X_sub_C, mul_one]
  have heval : P.derivative.eval (u j) =
      P.leadingCoeff * ∏ k ∈ Finset.univ.erase j, (u j - u k) := by
    rw [hderiv, eval_mul, eval_C, eval_finset_sum]; congr 1
    rw [Finset.sum_eq_single j]
    · simp only [eval_prod, eval_sub, eval_X, eval_C]
    · intro i _ hij
      rw [eval_prod, Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      simp
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  let s_gt : Finset (Fin M) := (Finset.univ.erase j).filter (fun k ↦ j < k)
  let s_lt : Finset (Fin M) := (Finset.univ.erase j).filter (fun k ↦ ¬ j < k)
  have hsplit : ∏ k ∈ Finset.univ.erase j, (u j - u k) =
      (∏ k ∈ s_gt, (u j - u k)) * ∏ k ∈ s_lt, (u j - u k) :=
    (Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase j) (fun k ↦ j < k) _).symm
  have hs_gt_eq : s_gt = Finset.univ.filter (fun k : Fin M ↦ j < k) := by
    ext k; simp only [s_gt, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ]
    exact ⟨fun ⟨_, hk⟩ ↦ ⟨trivial, hk⟩, fun ⟨_, hk⟩ ↦ ⟨⟨hk.ne', trivial⟩, hk⟩⟩
  have hs_gt_card : s_gt.card = M - 1 - j.val := by
    have hbij : s_gt.card = (Finset.Ico (j.val + 1) M).card := by
      rw [hs_gt_eq]
      refine Finset.card_bij (fun k _ ↦ k.val)
        (fun k hk ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hk).2, k.isLt⟩)
        (fun a _ b _ h ↦ Fin.ext h) (fun m hm ↦ ?_)
      obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hm
      exact ⟨⟨m, hm2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1⟩, rfl⟩
    rw [hbij, Nat.card_Ico]; omega
  have hs_gt_neg : (-1 : ℝ) ^ (M - 1 - j.val) * ∏ k ∈ s_gt, (u j - u k) =
      ∏ k ∈ s_gt, (u k - u j) := by
    rw [← hs_gt_card, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ by ring
  have hgt_pos : 0 < ∏ k ∈ s_gt, (u k - u j) :=
    Finset.prod_pos fun k hk ↦ sub_pos.mpr (hu (Finset.mem_filter.mp (hs_gt_eq ▸ hk)).2)
  have hlt_pos : 0 < ∏ k ∈ s_lt, (u j - u k) := by
    refine Finset.prod_pos fun k hk ↦ ?_
    obtain ⟨hk_er, hk_not⟩ := Finset.mem_filter.mp hk
    exact sub_pos.mpr (hu (lt_of_le_of_ne (not_lt.mp hk_not) (Finset.mem_erase.mp hk_er).1))
  rw [heval, hsplit]
  calc 0 < P.leadingCoeff * ((∏ k ∈ s_gt, (u k - u j)) * ∏ k ∈ s_lt, (u j - u k)) :=
        mul_pos hlc (mul_pos hgt_pos hlt_pos)
    _ = (-1 : ℝ) ^ (M - 1 - j.val) *
          (P.leadingCoeff * ((∏ k ∈ s_gt, (u j - u k)) * ∏ k ∈ s_lt, (u j - u k))) := by
        rw [← hs_gt_neg]; ring

private lemma eval_pos_of_gt_roots {M : ℕ} {P : ℝ[X]} {u : Fin M → ℝ}
    (hP : P = C P.leadingCoeff * ∏ k : Fin M, (X - C (u k)))
    (hlc : 0 < P.leadingCoeff) {x : ℝ} (hx : ∀ k : Fin M, u k < x) : 0 < P.eval x := by
  rw [hP]; simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  exact mul_pos hlc (Finset.prod_pos fun k _ ↦ sub_pos.mpr (hx k))

private lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (f' : ι → ℝ) {x : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t ↦ ∏ i ∈ s, f i t) (∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j x) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (1 : ℝ)
  | @insert a s ha ih =>
    have hfun : (fun t ↦ ∏ i ∈ insert a s, f i t) = fun t ↦ f a t * ∏ i ∈ s, f i t := by
      ext t; exact Finset.prod_insert ha
    have hmul := (hf a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))
    rw [hfun, Finset.sum_insert ha, Finset.erase_insert ha]
    refine hmul.congr_deriv ?_
    have hterm : f a x * ∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j x =
        ∑ i ∈ s, f' i * ∏ j ∈ (insert a s).erase i, f j x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.erase_insert_of_ne (fun (h : a = i) ↦ ha (h ▸ hi)),
        Finset.prod_insert (fun h ↦ ha (Finset.erase_subset i s h))]; ring
    rw [hterm, add_comm]

private lemma strictMono_fin_of_lt_succ {M : ℕ} (f : Fin M → ℝ)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < M), f ⟨i, by omega⟩ < f ⟨i + 1, hi⟩) :
    StrictMono f := fun a b hab ↦ by
  have key : ∀ n (hn : n < M), a.val < n → f a < f ⟨n, hn⟩ := fun n ↦ by
    induction n with
    | zero => intro _ h; omega
    | succ n ih =>
      intro hn hlt
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with ha | ha
      · rw [show a = ⟨n, by omega⟩ from Fin.ext ha]; exact hstep n hn
      · exact (ih (by omega) ha).trans (hstep n hn)
  exact key b.val b.isLt hab

private lemma alternating_sign_mul_neg {N : ℕ} {P : ℝ[X]} {M : ℕ} (apts : Fin (M + 1) → ℝ)
    (hsign : ∀ i : Fin (M + 1), 0 < (-1 : ℝ) ^ (N + i.val) * P.eval (apts i)) :
    ∀ k : Fin M, P.eval (apts k.castSucc) * P.eval (apts k.succ) < 0 := fun k ↦ by
  have hpar : (-1 : ℝ) ^ (N + k.castSucc.val) * (-1 : ℝ) ^ (N + k.succ.val) = -1 := by
    rw [← pow_add, show N + k.castSucc.val + (N + k.succ.val) = 2 * (N + k.val) + 1 by
      simp [Fin.val_castSucc, Fin.val_succ]; omega, pow_add, pow_mul]; norm_num
  have hprod := mul_pos (hsign k.castSucc) (hsign k.succ)
  have hrew : ((-1 : ℝ) ^ (N + k.castSucc.val) * P.eval (apts k.castSucc)) *
      ((-1 : ℝ) ^ (N + k.succ.val) * P.eval (apts k.succ)) =
      -(P.eval (apts k.castSucc) * P.eval (apts k.succ)) := by
    calc _ = ((-1 : ℝ) ^ (N + k.castSucc.val) * (-1 : ℝ) ^ (N + k.succ.val)) *
          (P.eval (apts k.castSucc) * P.eval (apts k.succ)) := by ring
      _ = _ := by rw [hpar, neg_one_mul]
  linarith

private lemma radial_hessian_concentricCircles_and_nonsing {K₁ K₂ : ℕ}
    (hK : K₂ = K₁ ∨ K₂ = K₁ + 1)
    {f : ℝ² → ℝ} (_hf2 : ∀ p : ℝ², ContDiffAt ℝ 2 f p)
    {S T : ℝ[X]} {u : Fin K₁ → ℝ} {v : Fin K₂ → ℝ}
    (hu_pos : ∀ k, 0 < u k) (hv_pos : ∀ k, 0 < v k)
    (hu_roots : ∀ k, S.eval (u k) = 0) (hv_roots : ∀ k, T.eval (v k) = 0)
    (hu_all : ∀ x, S.eval x = 0 ↔ ∃ k, x = u k)
    (hv_all : ∀ x, T.eval x = 0 ↔ ∃ k, x = v k)
    (hu_simple : ∀ k, S.derivative.eval (u k) ≠ 0)
    (hv_simple : ∀ k, T.derivative.eval (v k) ≠ 0)
    (hvu : ∀ k : Fin K₁, v ⟨k.val, by omega⟩ < u k)
    (huv : ∀ (k : Fin K₁) (hk : k.val + 1 < K₂), u k < v ⟨k.val + 1, hk⟩)
    {D : ℝ → ℝ} (hD_pos : ∀ x, 0 ≤ x → 0 < D x) (hD_diff : ∀ x, 0 ≤ x → DifferentiableAt ℝ D x)
    (hhess : ∀ p : ℝ²,
      hessianFunc f p = 4 * S.eval (normSq2 p) * T.eval (normSq2 p) / D (normSq2 p)) :
    IsNonSingularHessianCurve f ∧ IsFormedByConcentricCircles (hessianCurve f) (K₂ + K₁) ∧
      IsConnected (TauCeti.filledHull (hessianCurve f))ᶜ ∧
      ¬ Bornology.IsBounded (TauCeti.filledHull (hessianCurve f))ᶜ ∧
      (∀ p ∈ (TauCeti.filledHull (hessianCurve f))ᶜ,
        (∀ k, u k < normSq2 p) ∧ (∀ k, v k < normSq2 p)) := by
  let w : Fin (K₂ + K₁) → ℝ := fun i ↦
    if h : i.val % 2 = 0 then v ⟨i.val / 2, by omega⟩ else u ⟨i.val / 2, by omega⟩
  have hw_even : ∀ k : Fin K₂, w ⟨2 * k.val, by omega⟩ = v k := fun k ↦ by
    dsimp [w]; simp only [show (2 * k.val) % 2 = 0 by omega, ↓reduceDIte]
    exact congrArg v (Fin.ext (by simp))
  have hw_odd : ∀ k : Fin K₁, w ⟨2 * k.val + 1, by omega⟩ = u k := fun k ↦ by
    dsimp [w]; simp only [show (2 * k.val + 1) % 2 ≠ 0 by omega, ↓reduceDIte]
    exact congrArg u (Fin.ext (by simp; omega))
  have hw_mono : StrictMono w := by
    refine strictMono_fin_of_lt_succ w fun i hi ↦ ?_
    rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
    · have hk : k < K₁ := by omega
      rw [show (⟨2 * k, by omega⟩ : Fin (K₂ + K₁)) = ⟨2 * (⟨k, by omega⟩ : Fin K₂).val, by omega⟩
          from rfl,
        show (⟨2 * k + 1, hi⟩ : Fin (K₂ + K₁)) = ⟨2 * (⟨k, hk⟩ : Fin K₁).val + 1, by omega⟩
          from rfl,
        hw_even ⟨k, by omega⟩, hw_odd ⟨k, hk⟩]; exact hvu ⟨k, hk⟩
    · have hk : k < K₁ := by omega
      have hk1 : k + 1 < K₂ := by omega
      rw [show (⟨2 * k + 1, by omega⟩ : Fin (K₂ + K₁)) =
          ⟨2 * (⟨k, hk⟩ : Fin K₁).val + 1, by omega⟩ from rfl,
        show (⟨2 * k + 1 + 1, hi⟩ : Fin (K₂ + K₁)) =
          ⟨2 * (⟨k + 1, hk1⟩ : Fin K₂).val, by omega⟩ from Fin.ext (by simp; omega),
        hw_odd ⟨k, hk⟩, hw_even ⟨k + 1, hk1⟩]; exact huv ⟨k, hk⟩ hk1
  have hw_cases : ∀ j : Fin (K₂ + K₁),
      (j.val % 2 = 0 → ∃ k : Fin K₂, w j = v k) ∧ (j.val % 2 ≠ 0 → ∃ k : Fin K₁, w j = u k) :=
    fun j ↦ ⟨fun h ↦ ⟨⟨j.val / 2, by omega⟩, by dsimp [w]; simp [h]⟩,
      fun h ↦ ⟨⟨j.val / 2, by omega⟩, by dsimp [w]; simp [h]⟩⟩
  have hw_pos : ∀ j : Fin (K₂ + K₁), 0 < w j := fun j ↦ by
    by_cases hmod : j.val % 2 = 0
    · obtain ⟨k, hk⟩ := (hw_cases j).1 hmod; exact hk ▸ hv_pos k
    · obtain ⟨k, hk⟩ := (hw_cases j).2 hmod; exact hk ▸ hu_pos k
  let r : Fin (K₂ + K₁) → ℝ := fun j ↦ Real.sqrt (w j)
  have hr_pos : ∀ j, 0 < r j := fun j ↦ Real.sqrt_pos.mpr (hw_pos j)
  have hr_mono : StrictMono r := fun i j hij ↦ Real.sqrt_lt_sqrt (hw_pos i).le (hw_mono hij)
  have hr_sq : ∀ j, r j ^ 2 = w j := fun j ↦ Real.sq_sqrt (hw_pos j).le
  have hcurve : hessianCurve f = ⋃ j : Fin (K₂ + K₁), sphere (0 : ℝ²) (r j) := by
    ext p
    have hD_ne : D (normSq2 p) ≠ 0 := (hD_pos (normSq2 p) (normSq2_nonneg p)).ne'
    rw [mem_hessianCurve_iff, hhess p, div_eq_zero_iff, mem_iUnion]
    simp only [hD_ne, or_false, mem_sphere, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
    constructor
    · rintro (hS0 | hT0)
      · obtain ⟨k, hk⟩ := (hu_all (normSq2 p)).mp hS0
        refine ⟨⟨2 * k.val + 1, by omega⟩, (sq_eq_sq₀ dist_nonneg (hr_pos _).le).mp ?_⟩
        rw [← normSq2_eq_sq_dist_zero, hk, hr_sq, hw_odd k]
      · obtain ⟨k, hk⟩ := (hv_all (normSq2 p)).mp hT0
        refine ⟨⟨2 * k.val, by omega⟩, (sq_eq_sq₀ dist_nonneg (hr_pos _).le).mp ?_⟩
        rw [← normSq2_eq_sq_dist_zero, hk, hr_sq, hw_even k]
    · rintro ⟨j, hj⟩
      have hns : normSq2 p = w j := by rw [normSq2_eq_sq_dist_zero, hj, hr_sq]
      by_cases hmod : j.val % 2 = 0
      · obtain ⟨k, hk⟩ := (hw_cases j).1 hmod; exact Or.inr (by rw [hns, hk]; exact hv_roots k)
      · obtain ⟨k, hk⟩ := (hw_cases j).2 hmod; exact Or.inl (by rw [hns, hk]; exact hu_roots k)
  have hcircles : IsFormedByConcentricCircles (hessianCurve f) (K₂ + K₁) :=
    (isFormedByConcentricCircles_iff _ _).mpr ⟨0, r, hr_mono, hr_pos, hcurve⟩
  have hnonsing : IsNonSingularHessianCurve f := by
    rw [isNonSingularHessianCurve_iff]
    intro p hp
    rw [hcurve, mem_iUnion] at hp
    obtain ⟨j, hj⟩ := hp
    have hns_eq : normSq2 p = w j := by rw [normSq2_eq_sq_dist_zero, mem_sphere.mp hj, hr_sq]
    let H : ℝ → ℝ := fun x ↦ 4 * S.eval x * T.eval x / D x
    have hH_eq : hessianFunc f = fun q : ℝ² ↦ H (normSq2 q) := funext hhess
    have hnum_d : HasDerivAt (fun x ↦ 4 * S.eval x * T.eval x)
        (4 * (S.derivative.eval (normSq2 p) * T.eval (normSq2 p) +
          S.eval (normSq2 p) * T.derivative.eval (normSq2 p))) (normSq2 p) :=
      (((hasDerivAt_const (normSq2 p) (4 : ℝ)).mul (S.hasDerivAt (normSq2 p))).mul
        (T.hasDerivAt (normSq2 p))).congr_deriv
        (by simp only [Pi.mul_apply, zero_mul, zero_add]; ring)
    have hD_ne : D (normSq2 p) ≠ 0 := (hD_pos (normSq2 p) (normSq2_nonneg p)).ne'
    have hH_d : HasDerivAt H _ (normSq2 p) :=
      hnum_d.div (hD_diff (normSq2 p) (normSq2_nonneg p)).hasDerivAt hD_ne
    have hnum0 : 4 * S.eval (normSq2 p) * T.eval (normSq2 p) = 0 := by
      have hp_c : p ∈ hessianCurve f := by rw [hcurve, mem_iUnion]; exact ⟨j, hj⟩
      rw [mem_hessianCurve_iff, hhess p, div_eq_zero_iff] at hp_c
      exact hp_c.resolve_right hD_ne
    have hnum'_ne :
        S.derivative.eval (normSq2 p) * T.eval (normSq2 p) +
          S.eval (normSq2 p) * T.derivative.eval (normSq2 p) ≠ 0 := by
      by_cases hmod : j.val % 2 = 0
      · obtain ⟨k, hjk⟩ := (hw_cases j).1 hmod
        have hns_vk : normSq2 p = v k := hns_eq.trans hjk
        have hS_ne : S.eval (normSq2 p) ≠ 0 := fun h0 ↦ by
          obtain ⟨k', hk'⟩ := (hu_all (normSq2 p)).mp h0
          have hj_eq : j = ⟨2 * k'.val + 1, by omega⟩ :=
            hw_mono.injective (hns_eq.symm.trans (hk'.trans (hw_odd k').symm))
          have hmod' : j.val % 2 ≠ 0 := by rw [hj_eq]; simp
          exact hmod' hmod
        simp only [hns_vk ▸ hv_roots k, mul_zero, zero_add]
        exact mul_ne_zero hS_ne (hns_vk ▸ hv_simple k)
      · obtain ⟨k, hjk⟩ := (hw_cases j).2 hmod
        have hns_uk : normSq2 p = u k := hns_eq.trans hjk
        have hT_ne : T.eval (normSq2 p) ≠ 0 := fun h0 ↦ by
          obtain ⟨k', hk'⟩ := (hv_all (normSq2 p)).mp h0
          have hj_eq : j = ⟨2 * k'.val, by omega⟩ :=
            hw_mono.injective (hns_eq.symm.trans (hk'.trans (hw_even k').symm))
          have hmod' : j.val % 2 = 0 := by rw [hj_eq]; simp
          exact hmod hmod'
        simp only [hns_uk ▸ hu_roots k, zero_mul, add_zero]
        exact mul_ne_zero (hns_uk ▸ hu_simple k) hT_ne
    have hdH_ne : deriv H (normSq2 p) ≠ 0 := by
      rw [hH_d.deriv, hnum0, zero_mul, sub_zero]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hnum'_ne) hD_ne)
        (pow_ne_zero 2 hD_ne)
    rw [hH_eq]
    exact radial_fderiv_ne_zero hH_d.differentiableAt (hns_eq ▸ hw_pos j).ne' hdH_ne
  obtain ⟨hext_eq, hext_conn, hext_unbdd⟩ := compl_filledHull_concentricCircles_eq (0 : ℝ²) r hr_pos
  rw [← hcurve] at hext_eq hext_conn hext_unbdd
  refine ⟨hnonsing, hcircles, hext_conn, hext_unbdd, fun p hp ↦ ?_⟩
  rw [hext_eq] at hp
  have hp_gt_w : ∀ j : Fin (K₂ + K₁), w j < normSq2 p := fun j ↦ by
    rw [normSq2_eq_sq_dist_zero, ← hr_sq j]; exact sq_lt_sq' (by linarith [hp j, hr_pos j]) (hp j)
  exact ⟨fun k ↦ by rw [← hw_odd k]; exact hp_gt_w _, fun k ↦ by rw [← hw_even k]; exact hp_gt_w _⟩

/-! ### 2. Section 2 — Concentric circles, even case (Theorem \label{teo-par}) -/

/-- Family of degree-`2n` radial polynomials
`f(x, y) = ∏ i : Fin n, (x^2 + y^2 - (m i)^2)` from Theorem `\label{teo-par}`. -/
def evenRadialPoly {n : ℕ} (m : Fin n → ℝ) (p : ℝ²) : ℝ :=
  ∏ i : Fin n, (p 0 ^ 2 + p 1 ^ 2 - (m i) ^ 2)

/-- Definitional unfolding of `evenRadialPoly`. -/
theorem evenRadialPoly_def {n : ℕ} (m : Fin n → ℝ) (p : ℝ²) :
    evenRadialPoly m p = ∏ i : Fin n, (p 0 ^ 2 + p 1 ^ 2 - (m i) ^ 2) := by
  unfold evenRadialPoly; rfl

/-- Pointwise evaluation of `evenRadialPoly`. -/
@[simp, grind =] theorem evenRadialPoly_apply {n : ℕ} (m : Fin n → ℝ) (p : ℝ²) :
    evenRadialPoly m p = ∏ i : Fin n, (p 0 ^ 2 + p 1 ^ 2 - (m i) ^ 2) :=
  evenRadialPoly_def m p

/-- Bivariate polynomial `∏ i : Fin n, (X₀^2 + X₁^2 - (m i)^2)` in `MvPolynomial (Fin 2) ℝ`
realizing `evenRadialPoly m`. -/
def evenRadialMvPoly {n : ℕ} (m : Fin n → ℝ) : MvPolynomial (Fin 2) ℝ :=
  ∏ i : Fin n, (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - MvPolynomial.C ((m i) ^ 2))

/-- Evaluation of `evenRadialMvPoly m` at `p : ℝ²` equals `evenRadialPoly m p`. -/
@[simp, grind =] theorem evenRadialMvPoly_eval {n : ℕ} (m : Fin n → ℝ) (p : ℝ²) :
    MvPolynomial.eval (fun k : Fin 2 ↦ p k) (evenRadialMvPoly m) = evenRadialPoly m p := by
  simp [evenRadialMvPoly]

/-- `evenRadialMvPoly m` has total degree `2 * n`. -/
theorem totalDegree_evenRadialMvPoly {n : ℕ} (m : Fin n → ℝ) :
    (evenRadialMvPoly m).totalDegree = 2 * n := by
  have hfac : ∀ r : ℝ,
      (MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.X 1 ^ 2 - MvPolynomial.C r).totalDegree =
        2 := fun r ↦ by
    apply le_antisymm
    · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_pow _ 2).trans (by simp [MvPolynomial.totalDegree_X])
      · exact (MvPolynomial.totalDegree_pow _ 2).trans (by simp [MvPolynomial.totalDegree_X])
    · let s : Fin 2 →₀ ℕ := Finsupp.single 0 2
      have h01 : s ≠ Finsupp.single (1 : Fin 2) 2 := fun h ↦ by simpa [s] using congr_arg (· 0) h
      have hs0 : s ≠ 0 := fun h ↦ by simpa [s] using congr_arg (· 0) h
      have hmem : s ∈ (MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.X 1 ^ 2 -
          MvPolynomial.C r).support := by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial]
        simp [s, MvPolynomial.coeff_C, MvPolynomial.coeff_monomial, h01.symm, hs0.symm]
      simpa [s] using MvPolynomial.le_totalDegree hmem
  have hprod : ∀ s : Finset (Fin n),
      (∏ i ∈ s, (MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.X 1 ^ 2 -
        MvPolynomial.C ((m i) ^ 2))).totalDegree =
        ∑ i ∈ s, (MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.X 1 ^ 2 -
          MvPolynomial.C ((m i) ^ 2)).totalDegree := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hne : ∀ r : ℝ,
          MvPolynomial.X (0 : Fin 2) ^ 2 + MvPolynomial.X 1 ^ 2 - MvPolynomial.C r ≠ 0 :=
        fun r h0 ↦ by have h := hfac r; simp [h0] at h
      rw [Finset.prod_insert ha, Finset.sum_insert ha, MvPolynomial.totalDegree_mul_of_isDomain
        (hne _) (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hne _), ih]
  rw [evenRadialMvPoly, hprod]
  simp_rw [hfac]; simp [mul_comm]

/-- Univariate polynomial `G(r) = ∏ i : Fin n, (r - (m i)^2)` such that
`evenRadialPoly m p = G.eval (p 0 ^ 2 + p 1 ^ 2)`. -/
def evenRadialG {n : ℕ} (m : Fin n → ℝ) : ℝ[X] := ∏ i : Fin n, (X - C ((m i) ^ 2))

/-- Definitional unfolding of `evenRadialG`. -/
theorem evenRadialG_def {n : ℕ} (m : Fin n → ℝ) :
    evenRadialG m = ∏ i : Fin n, (X - C ((m i) ^ 2)) := by unfold evenRadialG; rfl

/-- Evaluation of `evenRadialG`. -/
@[simp, grind =] theorem evenRadialG_eval {n : ℕ} (m : Fin n → ℝ) (r : ℝ) :
    (evenRadialG m).eval r = ∏ i : Fin n, (r - (m i) ^ 2) := by simp [evenRadialG_def, eval_prod]

/-- Factor `s(x, y) = ∑ j, ∏ i ≠ j, (x^2 + y^2 - (m i)^2)` of the Hessian of
`evenRadialPoly m`. -/
def evenRadialS {n : ℕ} (m : Fin n → ℝ) (p : ℝ²) : ℝ :=
  ∑ j : Fin n, ∏ i ∈ Finset.univ.erase j, (p 0 ^ 2 + p 1 ^ 2 - (m i) ^ 2)

/-- Definitional unfolding of `evenRadialS`. -/
theorem evenRadialS_def {n : ℕ} (m : Fin n → ℝ) (p : ℝ²) :
    evenRadialS m p = ∑ j : Fin n, ∏ i ∈ Finset.univ.erase j, (p 0 ^ 2 + p 1 ^ 2 - (m i) ^ 2) := by
  unfold evenRadialS; rfl

/-- Pointwise evaluation of `evenRadialS`. -/
@[simp, grind =] theorem evenRadialS_apply {n : ℕ} (m : Fin n → ℝ) (p : ℝ²) :
    evenRadialS m p = ∑ j : Fin n, ∏ i ∈ Finset.univ.erase j, (p 0 ^ 2 + p 1 ^ 2 - (m i) ^ 2) :=
  evenRadialS_def m p

/-- Factor `t(x, y)` of the Hessian of `evenRadialPoly m`. -/
def evenRadialT {n : ℕ} (m : Fin n → ℝ) (p : ℝ²) : ℝ :=
  evenRadialS m p + 2 * (p 0 ^ 2 + p 1 ^ 2) * ∑ j : Fin n, ∑ l ∈ Finset.univ.erase j,
    ∏ i ∈ (Finset.univ.erase j).erase l, (p 0 ^ 2 + p 1 ^ 2 - (m i) ^ 2)

/-- Definitional unfolding of `evenRadialT`. -/
theorem evenRadialT_def {n : ℕ} (m : Fin n → ℝ) (p : ℝ²) :
    evenRadialT m p = evenRadialS m p + 2 * (p 0 ^ 2 + p 1 ^ 2) *
      ∑ j : Fin n, ∑ l ∈ Finset.univ.erase j,
        ∏ i ∈ (Finset.univ.erase j).erase l, (p 0 ^ 2 + p 1 ^ 2 - (m i) ^ 2) := by
  unfold evenRadialT; rfl

/-- Pointwise evaluation of `evenRadialT`. -/
@[simp, grind =] theorem evenRadialT_apply {n : ℕ} (m : Fin n → ℝ) (p : ℝ²) :
    evenRadialT m p = evenRadialS m p + 2 * (p 0 ^ 2 + p 1 ^ 2) *
      ∑ j : Fin n, ∑ l ∈ Finset.univ.erase j,
        ∏ i ∈ (Finset.univ.erase j).erase l, (p 0 ^ 2 + p 1 ^ 2 - (m i) ^ 2) :=
  evenRadialT_def m p

/-- Univariate slice polynomial `\widetilde{f}(x) = ∏ i, (x^2 - (m i)^2)`. -/
def evenRadialFtilde {n : ℕ} (m : Fin n → ℝ) (x : ℝ) : ℝ := ∏ i : Fin n, (x ^ 2 - (m i) ^ 2)

/-- Definitional unfolding of `evenRadialFtilde`. -/
theorem evenRadialFtilde_def {n : ℕ} (m : Fin n → ℝ) (x : ℝ) :
    evenRadialFtilde m x = ∏ i : Fin n, (x ^ 2 - (m i) ^ 2) := by unfold evenRadialFtilde; rfl

/-- Pointwise evaluation of `evenRadialFtilde`. -/
@[simp, grind =] theorem evenRadialFtilde_apply {n : ℕ} (m : Fin n → ℝ) (x : ℝ) :
    evenRadialFtilde m x = ∏ i : Fin n, (x ^ 2 - (m i) ^ 2) := evenRadialFtilde_def m x

/-- Univariate slice factor `\widetilde{s}(x) = ∑ j, ∏ i ≠ j, (x^2 - (m i)^2)`. -/
def evenRadialStilde {n : ℕ} (m : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin n, ∏ i ∈ Finset.univ.erase j, (x ^ 2 - (m i) ^ 2)

/-- Definitional unfolding of `evenRadialStilde`. -/
theorem evenRadialStilde_def {n : ℕ} (m : Fin n → ℝ) (x : ℝ) :
    evenRadialStilde m x = ∑ j : Fin n, ∏ i ∈ Finset.univ.erase j, (x ^ 2 - (m i) ^ 2) := by
  unfold evenRadialStilde; rfl

/-- Pointwise evaluation of `evenRadialStilde`. -/
@[simp, grind =] theorem evenRadialStilde_apply {n : ℕ} (m : Fin n → ℝ) (x : ℝ) :
    evenRadialStilde m x = ∑ j : Fin n, ∏ i ∈ Finset.univ.erase j, (x ^ 2 - (m i) ^ 2) :=
  evenRadialStilde_def m x

/-- Univariate slice factor `\widetilde{t}(x)` from `ovalos-anidados-par.tex`. -/
def evenRadialTtilde {n : ℕ} (m : Fin n → ℝ) (x : ℝ) : ℝ :=
  evenRadialStilde m x + 2 * x ^ 2 * ∑ j : Fin n, ∑ l ∈ Finset.univ.erase j,
    ∏ i ∈ (Finset.univ.erase j).erase l, (x ^ 2 - (m i) ^ 2)

/-- Definitional unfolding of `evenRadialTtilde`. -/
theorem evenRadialTtilde_def {n : ℕ} (m : Fin n → ℝ) (x : ℝ) :
    evenRadialTtilde m x = evenRadialStilde m x + 2 * x ^ 2 *
      ∑ j : Fin n, ∑ l ∈ Finset.univ.erase j,
        ∏ i ∈ (Finset.univ.erase j).erase l, (x ^ 2 - (m i) ^ 2) := by
  unfold evenRadialTtilde; rfl

/-- Pointwise evaluation of `evenRadialTtilde`. -/
@[simp, grind =] theorem evenRadialTtilde_apply {n : ℕ} (m : Fin n → ℝ) (x : ℝ) :
    evenRadialTtilde m x = evenRadialStilde m x + 2 * x ^ 2 *
      ∑ j : Fin n, ∑ l ∈ Finset.univ.erase j,
        ∏ i ∈ (Finset.univ.erase j).erase l, (x ^ 2 - (m i) ^ 2) :=
  evenRadialTtilde_def m x

private lemma evenRadialPoly_eq_eval_normSq2 {n : ℕ} (m : Fin n → ℝ) :
    evenRadialPoly m = fun p : ℝ² ↦ (evenRadialG m).eval (normSq2 p) := by
  ext p; simp

/-- `evenRadialPoly m` is $C^\infty$ on `ℝ²`. -/
theorem contDiff_evenRadialPoly {n : ℕ} (m : Fin n → ℝ) : ContDiff ℝ ∞ (evenRadialPoly m) := by
  rw [evenRadialPoly_eq_eval_normSq2]
  exact (contDiff_eval_poly (evenRadialG m)).comp contDiff_normSq2

/-- For any `m : Fin n → ℝ`, `hessianCurve (evenRadialPoly m)` is a Hessian curve. -/
theorem isHessianCurve_evenRadialPoly {n : ℕ} (m : Fin n → ℝ) :
    IsHessianCurve (hessianCurve (evenRadialPoly m)) :=
  (isHessianCurve_iff _).mpr ⟨evenRadialPoly m, contDiff_evenRadialPoly m, rfl⟩

private lemma evenRadialG_derivative {n : ℕ} (m : Fin n → ℝ) :
    (evenRadialG m).derivative =
      ∑ j : Fin n, ∏ i ∈ Finset.univ.erase j, (X - C ((m i) ^ 2)) := by
  rw [evenRadialG_def, derivative_prod_finset]; simp_rw [derivative_X_sub_C, mul_one]

private lemma evenRadialG_second_derivative {n : ℕ} (m : Fin n → ℝ) :
    (evenRadialG m).derivative.derivative =
      ∑ j : Fin n, ∑ l ∈ Finset.univ.erase j,
        ∏ i ∈ (Finset.univ.erase j).erase l, (X - C ((m i) ^ 2)) := by
  rw [evenRadialG_derivative, derivative_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [derivative_prod_finset]; simp_rw [derivative_X_sub_C, mul_one]

private lemma eval_evenRadialG_derivative {n : ℕ} (m : Fin n → ℝ) (r : ℝ) :
    (evenRadialG m).derivative.eval r =
      ∑ j : Fin n, ∏ i ∈ Finset.univ.erase j, (r - (m i) ^ 2) := by
  rw [evenRadialG_derivative, eval_finset_sum]; simp [eval_prod]

private lemma eval_evenRadialG_second_derivative {n : ℕ} (m : Fin n → ℝ) (r : ℝ) :
    (evenRadialG m).derivative.derivative.eval r =
      ∑ j : Fin n, ∑ l ∈ Finset.univ.erase j,
        ∏ i ∈ (Finset.univ.erase j).erase l, (r - (m i) ^ 2) := by
  rw [evenRadialG_second_derivative, eval_finset_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [eval_finset_sum]; simp [eval_prod]

private noncomputable def evenRadialTPoly {n : ℕ} (m : Fin n → ℝ) : ℝ[X] :=
  (evenRadialG m).derivative + C 2 * X * (evenRadialG m).derivative.derivative

private lemma evenRadialS_eq_eval {n : ℕ} (m : Fin n → ℝ) (p : ℝ²) :
    evenRadialS m p = (evenRadialG m).derivative.eval (normSq2 p) := by
  rw [evenRadialS_def, eval_evenRadialG_derivative]; simp

private lemma evenRadialT_eq_eval {n : ℕ} (m : Fin n → ℝ) (p : ℝ²) :
    evenRadialT m p = (evenRadialTPoly m).eval (normSq2 p) := by
  rw [evenRadialT_def, evenRadialS_eq_eval, evenRadialTPoly, eval_add, eval_mul, eval_mul,
    eval_C, eval_X, eval_evenRadialG_second_derivative]
  simp

/-- Hessian formula for `evenRadialPoly m`:
`\mathrm{Hess}(f)(x, y) = 4 s(x, y) t(x, y)`. -/
theorem hessianFunc_evenRadialPoly {n : ℕ} (m : Fin n → ℝ) (p : ℝ²) :
    hessianFunc (evenRadialPoly m) p = 4 * evenRadialS m p * evenRadialT m p := by
  rw [hessianFunc_def, evenRadialPoly_eq_eval_normSq2,
    radial_hessian_det (contDiff_eval_poly (evenRadialG m)).contDiffAt,
    show deriv (fun r ↦ (evenRadialG m).eval r) (normSq2 p) =
        (evenRadialG m).derivative.eval (normSq2 p) from
      ((evenRadialG m).hasDerivAt (normSq2 p)).deriv,
    iteratedDeriv_eval_poly 2 (evenRadialG m) (normSq2 p)]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [evenRadialS_eq_eval, evenRadialT_eq_eval, evenRadialTPoly]; simp [mul_assoc]

/-- First derivative of `\widetilde{f}`:
`\widetilde{f}_x(x) = 2 x \widetilde{s}(x)`. -/
theorem deriv_evenRadialFtilde {n : ℕ} (m : Fin n → ℝ) (x : ℝ) :
    deriv (evenRadialFtilde m) x = 2 * x * evenRadialStilde m x := by
  have hfun : evenRadialFtilde m =
      (fun r : ℝ ↦ (evenRadialG m).eval r) ∘ (fun t : ℝ ↦ t ^ 2) := by ext t; simp
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x :=
    ((hasDerivAt_id x).pow 2).congr_deriv (by simp)
  have hcomp := ((evenRadialG m).hasDerivAt (x ^ 2)).comp x hsq
  rw [hfun, hcomp.deriv, evenRadialStilde_def, eval_evenRadialG_derivative]; ring

/-- Second derivative of `\widetilde{f}`:
`\widetilde{f}_{xx}(x) = 2 \widetilde{t}(x)` (correcting the missing factor `2` in
`ovalos-anidados-par.tex:35`). -/
theorem iteratedDeriv_two_evenRadialFtilde {n : ℕ} (m : Fin n → ℝ) (x : ℝ) :
    iteratedDeriv 2 (evenRadialFtilde m) x = 2 * evenRadialTtilde m x := by
  have hd1 : deriv (evenRadialFtilde m) =
      fun t : ℝ ↦ (2 * t) * ((fun r : ℝ ↦ (evenRadialG m).derivative.eval r) ∘
        (fun s : ℝ ↦ s ^ 2)) t := by
    ext t; simp [deriv_evenRadialFtilde, eval_evenRadialG_derivative]
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x :=
    ((hasDerivAt_id x).pow 2).congr_deriv (by simp)
  have h2x : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x :=
    ((hasDerivAt_id x).const_mul (2 : ℝ)).congr_deriv (by simp)
  have hG' := ((evenRadialG m).derivative.hasDerivAt (x ^ 2)).comp x hsq
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, (h2x.fun_mul hG').deriv]
  simp only [Function.comp_apply, evenRadialTtilde_def, evenRadialStilde_def,
    eval_evenRadialG_derivative, eval_evenRadialG_second_derivative]
  ring

/-- Source-discrepancy counterexample for `ovalos-anidados-par.tex:35`: for `n = 2` and
`m = ![1, 2]`, `\widetilde{f}_{xx}(0) = -10 ≠ -5 = \widetilde{t}(0)`, whereas
`\widetilde{f}_{xx}(0) = 2 \widetilde{t}(0)`. -/
theorem erratum_teoPar_ftilde_second_deriv_counterexample :
    let m : Fin 2 → ℝ := ![1, 2]
    (1 ≤ 2) ∧ (∀ i, 0 < m i) ∧ StrictMono m ∧
      evenRadialTtilde m 0 = -5 ∧
      iteratedDeriv 2 (evenRadialFtilde m) 0 = -10 ∧
      iteratedDeriv 2 (evenRadialFtilde m) 0 ≠ evenRadialTtilde m 0 ∧
      iteratedDeriv 2 (evenRadialFtilde m) 0 = 2 * evenRadialTtilde m 0 := by
  intro m
  have hm_pos : ∀ i, 0 < m i := fun i ↦ by fin_cases i <;> norm_num [m]
  have hm_mono : StrictMono m := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [m]
  have hT : evenRadialTtilde m 0 = -5 := by
    simp only [evenRadialTtilde_def, evenRadialStilde_def, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero, Fin.sum_univ_two]
    have h0 : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
    have h1 : (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} := by decide
    rw [h0, h1]; norm_num [m]
  have hF : iteratedDeriv 2 (evenRadialFtilde m) 0 = -10 := by
    rw [iteratedDeriv_two_evenRadialFtilde, hT]; norm_num
  refine ⟨by norm_num, hm_pos, hm_mono, hT, hF, ?_, ?_⟩ <;> linarith

/-- **Theorem `\label{teo-par}` (Concentric circles, even case).** For `1 ≤ n` and
`0 < m 0 < ... < m (n - 1)`, the Hessian curve of `evenRadialPoly m` is non-singular and
formed by `2 * (n - 1)` concentric circles, and the unbounded connected component of its
complement in `ℝ²` consists of elliptic points. -/
theorem theorem_concentricCircles_even {n : ℕ} (hn : 1 ≤ n) {m : Fin n → ℝ}
    (hm_pos : ∀ i, 0 < m i) (hm_mono : StrictMono m) :
    IsNonSingularHessianCurve (evenRadialPoly m) ∧
      IsFormedByConcentricCircles (hessianCurve (evenRadialPoly m)) (2 * (n - 1)) ∧
      (IsConnected (TauCeti.filledHull (hessianCurve (evenRadialPoly m)))ᶜ ∧
        ¬ Bornology.IsBounded (TauCeti.filledHull (hessianCurve (evenRadialPoly m)))ᶜ ∧
        ∀ p ∈ (TauCeti.filledHull (hessianCurve (evenRadialPoly m)))ᶜ,
          IsEllipticPointAt (evenRadialPoly m) p) ∧
      (∀ U : Set ℝ²,
        (∃ p ∈ (hessianCurve (evenRadialPoly m))ᶜ,
          U = connectedComponentIn (hessianCurve (evenRadialPoly m))ᶜ p) →
          ¬ Bornology.IsBounded U →
          ∀ q ∈ U, IsEllipticPointAt (evenRadialPoly m) q) := by
  classical
  have hcd2 : ∀ p : ℝ², ContDiffAt ℝ 2 (evenRadialPoly m) p :=
    fun p ↦ ((contDiff_evenRadialPoly m).of_le (by simp)).contDiffAt
  let G := evenRadialG m
  let Tpoly := evenRadialTPoly m
  have hG_monic : G.Monic := monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C ((m i) ^ 2)
  have hG_ne : G ≠ 0 := hG_monic.ne_zero
  have hG_deg : G.natDegree = n := by
    dsimp [G, evenRadialG]
    rw [natDegree_prod _ _ fun i _ ↦ X_sub_C_ne_zero ((m i) ^ 2)]
    simp_rw [natDegree_X_sub_C, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
  have hhess_eval : ∀ p : ℝ²,
      hessianFunc (evenRadialPoly m) p =
        4 * G.derivative.eval (normSq2 p) * Tpoly.eval (normSq2 p) := fun p ↦ by
    rw [hessianFunc_evenRadialPoly, evenRadialS_eq_eval, evenRadialT_eq_eval]
  rcases eq_or_lt_of_le hn with rfl | hn_gt
  · have hG1 : G = X - C ((m 0) ^ 2) := by simp [G, evenRadialG]
    have hG'1 : G.derivative = 1 := by rw [hG1, derivative_X_sub_C]
    have hT1 : Tpoly = 1 := by
      change G.derivative + C 2 * X * G.derivative.derivative = 1
      rw [hG'1, derivative_one]; simp
    have hhess4 : ∀ p : ℝ², hessianFunc (evenRadialPoly m) p = 4 := fun p ↦ by
      rw [hhess_eval p, hG'1, hT1]; norm_num
    have hcurve : hessianCurve (evenRadialPoly m) = ∅ := by
      ext p; simp [mem_hessianCurve_iff, hhess4 p]
    have hnonsing : IsNonSingularHessianCurve (evenRadialPoly m) := by
      rw [isNonSingularHessianCurve_iff, hcurve]; exact fun p hp ↦ hp.elim
    have hcircles :
        IsFormedByConcentricCircles (hessianCurve (evenRadialPoly m)) (2 * (1 - 1)) := by
      rw [isFormedByConcentricCircles_iff]
      exact ⟨0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp [hcurve]⟩
    have hcompl : (TauCeti.filledHull (hessianCurve (evenRadialPoly m)))ᶜ = univ := by
      rw [hcurve, TauCeti.filledHull_empty, compl_empty]
    have hell : ∀ p ∈ (TauCeti.filledHull (hessianCurve (evenRadialPoly m)))ᶜ,
        IsEllipticPointAt (evenRadialPoly m) p := fun p _ ↦
      (isEllipticPointAt_iff_hessianFunc_pos (hcd2 p)).mpr (by rw [hhess4 p]; norm_num)
    refine ⟨hnonsing, hcircles, ⟨hcompl ▸ isConnected_univ,
        hcompl ▸ NormedSpace.unbounded_univ ℝ ℝ², hell⟩, fun U hU hU_unbdd q hqU ↦
      hell q (eq_compl_filledHull_of_unbounded_connectedComponent
        hcircles.isCompact.isBounded hU hU_unbdd ▸ hqU)⟩
  · obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
    have hN : 1 ≤ N := by omega
    let a : Fin (N + 1) → ℝ := fun i ↦ (m i) ^ 2
    have ha_pos : ∀ i, 0 < a i := fun i ↦ sq_pos_of_pos (hm_pos i)
    have ha_mono : StrictMono a := fun i j hij ↦
      sq_lt_sq' (by linarith [hm_pos i, hm_pos j, hm_mono hij]) (hm_mono hij)
    have ha_roots : ∀ i, G.eval (a i) = 0 := fun i ↦ by
      dsimp [G, a]; rw [evenRadialG_eval, Finset.prod_eq_zero (Finset.mem_univ i)]; ring
    obtain ⟨u, hu_mono, hu_inter, hG'_deg, hu_roots, hu_all, hu_simple⟩ :=
      exists_strictMono_roots_derivative ha_mono hG_ne hG_deg ha_roots
    have hu_pos : ∀ k : Fin N, 0 < u k := fun k ↦ (ha_pos k.castSucc).trans (hu_inter k).1
    have hG'_ne : G.derivative ≠ 0 := by rw [derivative_ne_zero, hG_deg]; omega
    have hG'_lc : G.derivative.leadingCoeff = (N + 1 : ℝ) := by
      rw [leadingCoeff_derivative, hG_monic.leadingCoeff, hG_deg]; push_cast; ring
    have hG'_lc_pos : 0 < G.derivative.leadingCoeff := by rw [hG'_lc]; positivity
    have hG'_prod : G.derivative = C G.derivative.leadingCoeff * ∏ k : Fin N, (X - C (u k)) :=
      prod_linear_eq_of_strictMono_roots hu_mono hG'_ne hG'_deg.le hu_roots
    have hG'_0_sign := neg_one_pow_mul_eval_lt_pos hG'_prod hG'_lc_pos hu_pos
    have hG''_sign : ∀ k : Fin N,
        0 < (-1 : ℝ) ^ (N - 1 - k.val) * G.derivative.derivative.eval (u k) := fun k ↦
      neg_one_pow_mul_derivative_eval_root_pos hu_mono hG'_prod hG'_lc_pos k
    have hT_deg_le : Tpoly.natDegree ≤ N := by
      refine (natDegree_add_le _ _).trans (max_le hG'_deg.le ?_)
      have hG''_deg : G.derivative.derivative.natDegree ≤ N - 1 := by
        rw [natDegree_derivative, hG'_deg]
      have h2X_deg : (C (2 : ℝ) * X).natDegree ≤ 1 :=
        (natDegree_C_mul_le (2 : ℝ) X).trans (by simp [natDegree_X])
      exact (natDegree_mul_le.trans (add_le_add h2X_deg hG''_deg)).trans (by omega)
    have hT_coeffN : Tpoly.coeff N = ((N : ℝ) + 1) * (2 * (N : ℝ) + 1) := by
      change (G.derivative + C 2 * X * G.derivative.derivative).coeff N = _
      have hG'N : G.derivative.coeff N = (N : ℝ) + 1 := by
        rw [show G.derivative.coeff N = G.derivative.leadingCoeff by rw [leadingCoeff, hG'_deg],
          hG'_lc]
      have hG''N : G.derivative.derivative.coeff (N - 1) = (N : ℝ) * ((N : ℝ) + 1) := by
        rw [coeff_derivative, show N - 1 + 1 = N by omega, hG'N, Nat.cast_sub hN, Nat.cast_one]
        ring
      have hX_coeff : (X * G.derivative.derivative).coeff N =
          G.derivative.derivative.coeff (N - 1) := by
        conv_lhs => rw [show N = (N - 1) + 1 by omega, coeff_X_mul]
      rw [coeff_add, mul_assoc, coeff_C_mul, hX_coeff, hG'N, hG''N]; ring
    have hT_lc_pos : 0 < Tpoly.leadingCoeff := by
      have hpos : 0 < Tpoly.coeff N := by rw [hT_coeffN]; positivity
      rwa [leadingCoeff, le_antisymm hT_deg_le (le_natDegree_of_ne_zero hpos.ne')]
    let apts : Fin (N + 1) → ℝ := Fin.cases 0 u
    have hapts_mono : StrictMono apts := by
      refine strictMono_fin_of_lt_succ apts fun i hi ↦ ?_
      cases i with
      | zero => exact hu_pos ⟨0, hN⟩
      | succ j => exact hu_mono (Fin.lt_def.mpr (by simp))
    have hT_sign_all : ∀ i : Fin (N + 1), 0 < (-1 : ℝ) ^ (N + i.val) * Tpoly.eval (apts i) := by
      intro i
      cases i using Fin.cases with
      | zero =>
        change 0 < (-1 : ℝ) ^ (N + 0) * (G.derivative + C 2 * X * G.derivative.derivative).eval 0
        simpa using hG'_0_sign
      | succ k =>
        have hpar : (-1 : ℝ) ^ (N + k.succ.val) = (-1 : ℝ) ^ (N - 1 - k.val) := by
          rw [show N + k.succ.val = (N - 1 - k.val) + 2 * (k.val + 1) by
            simp only [Fin.val_succ]; omega, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
        have hT_uk : Tpoly.eval (u k) = 2 * u k * G.derivative.derivative.eval (u k) := by
          change (G.derivative + C 2 * X * G.derivative.derivative).eval (u k) = _
          simp [hu_roots k]
        rw [show apts k.succ = u k from rfl, hT_uk, hpar]
        calc 0 < (2 * u k) * ((-1 : ℝ) ^ (N - 1 - k.val) * G.derivative.derivative.eval (u k)) :=
              mul_pos (mul_pos two_pos (hu_pos k)) (hG''_sign k)
          _ = _ := by ring
    obtain ⟨hT_ne, hT_deg, v, hv_mono, hv_inter, hv_roots, hv_all, hv_simple⟩ :=
      exists_strictMono_roots_of_alternating_signs hN hapts_mono hT_deg_le
        (alternating_sign_mul_neg apts hT_sign_all)
    have hv_pos : ∀ k : Fin N, 0 < v k := fun k ↦
      (hapts_mono.monotone (Fin.zero_le k.castSucc)).trans_lt (hv_inter k).1
    have hT_prod : Tpoly = C Tpoly.leadingCoeff * ∏ k : Fin N, (X - C (v k)) :=
      prod_linear_eq_of_strictMono_roots hv_mono hT_ne hT_deg.le hv_roots
    obtain ⟨hnonsing, hcircles, hext_conn, hext_unbdd, hp_gt⟩ :=
      radial_hessian_concentricCircles_and_nonsing (Or.inl rfl) hcd2 hu_pos hv_pos hu_roots
        hv_roots hu_all hv_all hu_simple hv_simple (fun k ↦ by simpa [apts] using (hv_inter k).2)
        (fun k hk ↦ by
          have h := (hv_inter ⟨k.val + 1, hk⟩).1
          rwa [show (⟨k.val + 1, hk⟩ : Fin N).castSucc = k.succ from Fin.ext rfl] at h)
        (fun _ _ ↦ zero_lt_one) (fun x _ ↦ differentiableAt_const 1)
        (fun p ↦ by simpa using hhess_eval p)
    have hell : ∀ p ∈ (TauCeti.filledHull (hessianCurve (evenRadialPoly m)))ᶜ,
        IsEllipticPointAt (evenRadialPoly m) p := fun p hp ↦ by
      obtain ⟨hp_u, hp_v⟩ := hp_gt p hp
      have hG'_pos := eval_pos_of_gt_roots hG'_prod hG'_lc_pos hp_u
      have hT_pos := eval_pos_of_gt_roots hT_prod hT_lc_pos hp_v
      rw [isEllipticPointAt_iff_hessianFunc_pos (hcd2 p), hhess_eval p]
      exact mul_pos (mul_pos (by norm_num) hG'_pos) hT_pos
    have hcircles' : IsFormedByConcentricCircles (hessianCurve (evenRadialPoly m))
        (2 * (N + 1 - 1)) := by rwa [show 2 * (N + 1 - 1) = N + N by omega]
    refine ⟨hnonsing, hcircles', ⟨hext_conn, hext_unbdd, hell⟩, fun U hU hU_unbdd q hqU ↦ ?_⟩
    exact hell q (eq_compl_filledHull_of_unbounded_connectedComponent
      hcircles'.isCompact.isBounded hU hU_unbdd ▸ hqU)

/-- Non-vacuity witness for Theorem `\label{teo-par}` at `n = 2`, `m = ![1, 2]`: the Hessian curve
of `evenRadialPoly ![1, 2]` is a non-singular Hessian curve formed by `2` concentric circles with
a connected, unbounded, elliptic exterior. -/
theorem concentricCircles_even_witness :
    let f := evenRadialPoly (![1, 2] : Fin 2 → ℝ)
    IsHessianCurve (hessianCurve f) ∧ IsNonSingularHessianCurve f ∧
      IsFormedByConcentricCircles (hessianCurve f) 2 ∧
      IsConnected (TauCeti.filledHull (hessianCurve f))ᶜ ∧
      ¬ Bornology.IsBounded (TauCeti.filledHull (hessianCurve f))ᶜ ∧
      ∀ p ∈ (TauCeti.filledHull (hessianCurve f))ᶜ, IsEllipticPointAt f p := by
  intro f
  let m : Fin 2 → ℝ := ![1, 2]
  have hm_pos : ∀ i, 0 < m i := fun i ↦ by fin_cases i <;> norm_num [m]
  have hm_mono : StrictMono m := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [m]
  obtain ⟨hns, hcirc, ⟨hconn, hunbdd, hell⟩, _⟩ :=
    theorem_concentricCircles_even (by norm_num : 1 ≤ 2) hm_pos hm_mono
  rw [isHessianCurve_iff]
  exact ⟨⟨f, contDiff_evenRadialPoly m, rfl⟩, hns, hcirc, hconn, hunbdd, hell⟩

/-! ### 3. Section 3 — Concentric circles, odd case (Theorem \label{teo-impar}) -/

/-- Family of smooth radial rational functions
`f(x, y) = ∏ k : Fin n, (x^2 + y^2 - (k + 1)^2) / (x^2 + y^2 + 1)`
from Theorem `\label{teo-impar}`. -/
def oddRadialFunc (n : ℕ) (p : ℝ²) : ℝ :=
  ∏ k : Fin n, ((p 0 ^ 2 + p 1 ^ 2 - ((k : ℕ) + 1 : ℝ) ^ 2) / (p 0 ^ 2 + p 1 ^ 2 + 1))

/-- Definitional unfolding of `oddRadialFunc`. -/
theorem oddRadialFunc_def (n : ℕ) (p : ℝ²) :
    oddRadialFunc n p =
      ∏ k : Fin n, ((p 0 ^ 2 + p 1 ^ 2 - ((k : ℕ) + 1 : ℝ) ^ 2) / (p 0 ^ 2 + p 1 ^ 2 + 1)) := by
  unfold oddRadialFunc; rfl

/-- Pointwise evaluation of `oddRadialFunc`. -/
@[simp, grind =] theorem oddRadialFunc_apply (n : ℕ) (p : ℝ²) :
    oddRadialFunc n p =
      ∏ k : Fin n, ((p 0 ^ 2 + p 1 ^ 2 - ((k : ℕ) + 1 : ℝ) ^ 2) / (p 0 ^ 2 + p 1 ^ 2 + 1)) :=
  oddRadialFunc_def n p

private def oddRadialG (n : ℕ) (r : ℝ) : ℝ :=
  ∏ k : Fin n, ((r - ((k : ℕ) + 1 : ℝ) ^ 2) / (r + 1))

private lemma oddRadialFunc_eq_oddRadialG (n : ℕ) :
    oddRadialFunc n = fun p : ℝ² ↦ oddRadialG n (normSq2 p) := by ext p; simp [oddRadialG]

/-- Factor `s(x, y)` of the Hessian of `oddRadialFunc n`. -/
def oddRadialS (n : ℕ) (p : ℝ²) : ℝ :=
  ∑ j : Fin n, (((j : ℕ) + 1 : ℝ) ^ 2 + 1) *
    ∏ i ∈ Finset.univ.erase j, (p 0 ^ 2 + p 1 ^ 2 - ((i : ℕ) + 1 : ℝ) ^ 2)

/-- Definitional unfolding of `oddRadialS`. -/
theorem oddRadialS_def (n : ℕ) (p : ℝ²) :
    oddRadialS n p =
      ∑ j : Fin n, (((j : ℕ) + 1 : ℝ) ^ 2 + 1) *
        ∏ i ∈ Finset.univ.erase j, (p 0 ^ 2 + p 1 ^ 2 - ((i : ℕ) + 1 : ℝ) ^ 2) := by
  unfold oddRadialS; rfl

/-- Pointwise evaluation of `oddRadialS`. -/
@[simp, grind =] theorem oddRadialS_apply (n : ℕ) (p : ℝ²) :
    oddRadialS n p =
      ∑ j : Fin n, (((j : ℕ) + 1 : ℝ) ^ 2 + 1) *
        ∏ i ∈ Finset.univ.erase j, (p 0 ^ 2 + p 1 ^ 2 - ((i : ℕ) + 1 : ℝ) ^ 2) :=
  oddRadialS_def n p

/-- Factor `t(x, y)` of the Hessian of `oddRadialFunc n`. -/
def oddRadialT (n : ℕ) (p : ℝ²) : ℝ :=
  (1 - 3 * (p 0 ^ 2 + p 1 ^ 2)) * oddRadialS n p +
    2 * (p 0 ^ 2 + p 1 ^ 2) *
      ∑ j : Fin n, (((j : ℕ) + 1 : ℝ) ^ 2 + 1) *
        ∑ l ∈ Finset.univ.erase j, (((l : ℕ) + 1 : ℝ) ^ 2 + 1) *
          ∏ k ∈ (Finset.univ.erase j).erase l,
            (p 0 ^ 2 + p 1 ^ 2 - ((k : ℕ) + 1 : ℝ) ^ 2)

/-- Definitional unfolding of `oddRadialT`. -/
theorem oddRadialT_def (n : ℕ) (p : ℝ²) :
    oddRadialT n p =
      (1 - 3 * (p 0 ^ 2 + p 1 ^ 2)) * oddRadialS n p +
        2 * (p 0 ^ 2 + p 1 ^ 2) *
          ∑ j : Fin n, (((j : ℕ) + 1 : ℝ) ^ 2 + 1) *
            ∑ l ∈ Finset.univ.erase j, (((l : ℕ) + 1 : ℝ) ^ 2 + 1) *
              ∏ k ∈ (Finset.univ.erase j).erase l,
                (p 0 ^ 2 + p 1 ^ 2 - ((k : ℕ) + 1 : ℝ) ^ 2) := by
  unfold oddRadialT; rfl

/-- Pointwise evaluation of `oddRadialT`. -/
@[simp, grind =] theorem oddRadialT_apply (n : ℕ) (p : ℝ²) :
    oddRadialT n p =
      (1 - 3 * (p 0 ^ 2 + p 1 ^ 2)) * oddRadialS n p +
        2 * (p 0 ^ 2 + p 1 ^ 2) *
          ∑ j : Fin n, (((j : ℕ) + 1 : ℝ) ^ 2 + 1) *
            ∑ l ∈ Finset.univ.erase j, (((l : ℕ) + 1 : ℝ) ^ 2 + 1) *
              ∏ k ∈ (Finset.univ.erase j).erase l,
                (p 0 ^ 2 + p 1 ^ 2 - ((k : ℕ) + 1 : ℝ) ^ 2) :=
  oddRadialT_def n p

/-- Univariate polynomial in `r = x^2 + y^2` representing `oddRadialS n`. -/
def oddRadialSPoly (n : ℕ) : ℝ[X] :=
  ∑ j : Fin n, C (((j : ℕ) + 1 : ℝ) ^ 2 + 1) *
    ∏ i ∈ Finset.univ.erase j, (X - C (((i : ℕ) + 1 : ℝ) ^ 2))

/-- Definitional unfolding of `oddRadialSPoly`. -/
theorem oddRadialSPoly_def (n : ℕ) :
    oddRadialSPoly n =
      ∑ j : Fin n, C (((j : ℕ) + 1 : ℝ) ^ 2 + 1) *
        ∏ i ∈ Finset.univ.erase j, (X - C (((i : ℕ) + 1 : ℝ) ^ 2)) := by
  unfold oddRadialSPoly; rfl

private noncomputable def oddRadialUPoly (n : ℕ) : ℝ[X] :=
  ∑ j : Fin n, C (((j : ℕ) + 1 : ℝ) ^ 2 + 1) *
    ∑ l ∈ Finset.univ.erase j, C (((l : ℕ) + 1 : ℝ) ^ 2 + 1) *
      ∏ k ∈ (Finset.univ.erase j).erase l, (X - C (((k : ℕ) + 1 : ℝ) ^ 2))

/-- Univariate polynomial in `r = x^2 + y^2` representing `oddRadialT n`. -/
def oddRadialTPoly (n : ℕ) : ℝ[X] :=
  (C 1 - C 3 * X) * oddRadialSPoly n + C 2 * X * oddRadialUPoly n

/-- Definitional unfolding of `oddRadialTPoly`. -/
theorem oddRadialTPoly_def (n : ℕ) :
    oddRadialTPoly n =
      (C 1 - C 3 * X) * oddRadialSPoly n +
        C 2 * X *
          ∑ j : Fin n, C (((j : ℕ) + 1 : ℝ) ^ 2 + 1) *
            ∑ l ∈ Finset.univ.erase j, C (((l : ℕ) + 1 : ℝ) ^ 2 + 1) *
              ∏ k ∈ (Finset.univ.erase j).erase l, (X - C (((k : ℕ) + 1 : ℝ) ^ 2)) := by
  unfold oddRadialTPoly oddRadialUPoly; rfl

/-- Univariate slice function `\widetilde{f}(x)` from `ovalos-anidados-impar.tex`. -/
def oddRadialFtilde (n : ℕ) (x : ℝ) : ℝ :=
  ∏ k : Fin n, ((x ^ 2 - ((k : ℕ) + 1 : ℝ) ^ 2) / (x ^ 2 + 1))

/-- Definitional unfolding of `oddRadialFtilde`. -/
theorem oddRadialFtilde_def (n : ℕ) (x : ℝ) :
    oddRadialFtilde n x = ∏ k : Fin n, ((x ^ 2 - ((k : ℕ) + 1 : ℝ) ^ 2) / (x ^ 2 + 1)) := by
  unfold oddRadialFtilde; rfl

/-- Pointwise evaluation of `oddRadialFtilde`. -/
@[simp, grind =] theorem oddRadialFtilde_apply (n : ℕ) (x : ℝ) :
    oddRadialFtilde n x = ∏ k : Fin n, ((x ^ 2 - ((k : ℕ) + 1 : ℝ) ^ 2) / (x ^ 2 + 1)) :=
  oddRadialFtilde_def n x

/-- Univariate slice polynomial `\widetilde{s}(x)` from `ovalos-anidados-impar.tex`. -/
def oddRadialStilde (n : ℕ) (x : ℝ) : ℝ :=
  ∑ j : Fin n, (((j : ℕ) + 1 : ℝ) ^ 2 + 1) *
    ∏ k ∈ Finset.univ.erase j, (x ^ 2 - ((k : ℕ) + 1 : ℝ) ^ 2)

/-- Definitional unfolding of `oddRadialStilde`. -/
theorem oddRadialStilde_def (n : ℕ) (x : ℝ) :
    oddRadialStilde n x =
      ∑ j : Fin n, (((j : ℕ) + 1 : ℝ) ^ 2 + 1) *
        ∏ k ∈ Finset.univ.erase j, (x ^ 2 - ((k : ℕ) + 1 : ℝ) ^ 2) := by
  unfold oddRadialStilde; rfl

/-- Pointwise evaluation of `oddRadialStilde`. -/
@[simp, grind =] theorem oddRadialStilde_apply (n : ℕ) (x : ℝ) :
    oddRadialStilde n x =
      ∑ j : Fin n, (((j : ℕ) + 1 : ℝ) ^ 2 + 1) *
        ∏ k ∈ Finset.univ.erase j, (x ^ 2 - ((k : ℕ) + 1 : ℝ) ^ 2) :=
  oddRadialStilde_def n x

/-- Univariate slice polynomial `\widetilde{t}(x)` from `ovalos-anidados-impar.tex`. -/
def oddRadialTtilde (n : ℕ) (x : ℝ) : ℝ :=
  (1 - 3 * x ^ 2) * oddRadialStilde n x + 2 * x ^ 2 *
    ∑ j : Fin n, (((j : ℕ) + 1 : ℝ) ^ 2 + 1) * ∑ l ∈ Finset.univ.erase j,
      (((l : ℕ) + 1 : ℝ) ^ 2 + 1) * ∏ k ∈ (Finset.univ.erase j).erase l,
        (x ^ 2 - ((k : ℕ) + 1 : ℝ) ^ 2)

/-- Definitional unfolding of `oddRadialTtilde`. -/
theorem oddRadialTtilde_def (n : ℕ) (x : ℝ) :
    oddRadialTtilde n x = (1 - 3 * x ^ 2) * oddRadialStilde n x + 2 * x ^ 2 *
      ∑ j : Fin n, (((j : ℕ) + 1 : ℝ) ^ 2 + 1) * ∑ l ∈ Finset.univ.erase j,
        (((l : ℕ) + 1 : ℝ) ^ 2 + 1) * ∏ k ∈ (Finset.univ.erase j).erase l,
          (x ^ 2 - ((k : ℕ) + 1 : ℝ) ^ 2) := by
  unfold oddRadialTtilde; rfl

/-- Pointwise evaluation of `oddRadialTtilde`. -/
@[simp, grind =] theorem oddRadialTtilde_apply (n : ℕ) (x : ℝ) :
    oddRadialTtilde n x = (1 - 3 * x ^ 2) * oddRadialStilde n x + 2 * x ^ 2 *
      ∑ j : Fin n, (((j : ℕ) + 1 : ℝ) ^ 2 + 1) * ∑ l ∈ Finset.univ.erase j,
        (((l : ℕ) + 1 : ℝ) ^ 2 + 1) * ∏ k ∈ (Finset.univ.erase j).erase l,
          (x ^ 2 - ((k : ℕ) + 1 : ℝ) ^ 2) :=
  oddRadialTtilde_def n x

private lemma eval_oddRadialSPoly (n : ℕ) (r : ℝ) :
    (oddRadialSPoly n).eval r =
      ∑ j : Fin n, (((j : ℕ) + 1 : ℝ) ^ 2 + 1) *
        ∏ i ∈ Finset.univ.erase j, (r - ((i : ℕ) + 1 : ℝ) ^ 2) := by
  rw [oddRadialSPoly_def, eval_finset_sum]; simp [eval_prod]

private lemma eval_oddRadialUPoly (n : ℕ) (r : ℝ) :
    (oddRadialUPoly n).eval r =
      ∑ j : Fin n, (((j : ℕ) + 1 : ℝ) ^ 2 + 1) *
        ∑ l ∈ Finset.univ.erase j, (((l : ℕ) + 1 : ℝ) ^ 2 + 1) *
          ∏ k ∈ (Finset.univ.erase j).erase l, (r - ((k : ℕ) + 1 : ℝ) ^ 2) := by
  rw [oddRadialUPoly, eval_finset_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eval_mul, eval_C, eval_finset_sum]
  exact congrArg _ (Finset.sum_congr rfl fun l _ ↦ by simp [eval_prod])

private lemma oddRadialS_eq_eval (n : ℕ) (p : ℝ²) :
    oddRadialS n p = (oddRadialSPoly n).eval (normSq2 p) := by
  rw [oddRadialS_def, eval_oddRadialSPoly]; simp

private lemma oddRadialT_eq_eval (n : ℕ) (p : ℝ²) :
    oddRadialT n p = (oddRadialTPoly n).eval (normSq2 p) := by
  rw [oddRadialT_def, oddRadialS_eq_eval, oddRadialTPoly, eval_add, eval_mul, eval_mul,
    eval_sub, eval_C, eval_mul, eval_C, eval_X, eval_oddRadialUPoly]
  simp

private lemma oddRadialStilde_eq_eval (n : ℕ) (x : ℝ) :
    oddRadialStilde n x = (oddRadialSPoly n).eval (x ^ 2) := by
  rw [oddRadialStilde_def, eval_oddRadialSPoly]

private lemma oddRadialTtilde_eq_eval (n : ℕ) (x : ℝ) :
    oddRadialTtilde n x = (oddRadialTPoly n).eval (x ^ 2) := by
  rw [oddRadialTtilde_def, oddRadialStilde_eq_eval, oddRadialTPoly, eval_add, eval_mul, eval_mul,
    eval_sub, eval_C, eval_mul, eval_C, eval_X, eval_oddRadialUPoly]
  simp

private lemma oddRadialTPoly_eq {n : ℕ} (hn : 1 ≤ n) :
    oddRadialTPoly n = (X + 1) * oddRadialSPoly n + C 2 * X *
      ((X + 1) * (oddRadialSPoly n).derivative - C ((n : ℝ) + 1) * oddRadialSPoly n) := by
  have hS' : (oddRadialSPoly n).derivative =
      ∑ j : Fin n, C (((j : ℕ) + 1 : ℝ) ^ 2 + 1) *
        ∑ l ∈ Finset.univ.erase j,
          ∏ k ∈ (Finset.univ.erase j).erase l, (X - C (((k : ℕ) + 1 : ℝ) ^ 2)) := by
    rw [oddRadialSPoly_def, derivative_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [derivative_C_mul, derivative_prod_finset]; simp_rw [derivative_X_sub_C, mul_one]
  have hU_eq : oddRadialUPoly n =
      (X + 1) * (oddRadialSPoly n).derivative - C ((n : ℝ) - 1) * oddRadialSPoly n := by
    rw [oddRadialUPoly, hS', oddRadialSPoly_def, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcard : ((Finset.univ.erase j : Finset (Fin n)).card : ℝ) = (n : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin, Nat.cast_sub hn,
        Nat.cast_one]
    have hinner :
        ∑ l ∈ Finset.univ.erase j, C (((l : ℕ) + 1 : ℝ) ^ 2 + 1) *
            ∏ k ∈ (Finset.univ.erase j).erase l, (X - C (((k : ℕ) + 1 : ℝ) ^ 2)) =
          (X + 1) * ∑ l ∈ Finset.univ.erase j,
              ∏ k ∈ (Finset.univ.erase j).erase l, (X - C (((k : ℕ) + 1 : ℝ) ^ 2)) -
            C ((n : ℝ) - 1) * ∏ i ∈ Finset.univ.erase j, (X - C (((i : ℕ) + 1 : ℝ) ^ 2)) := by
      rw [Finset.mul_sum, ← hcard,
        show C (((Finset.univ.erase j : Finset (Fin n)).card : ℝ)) =
          ∑ _ ∈ Finset.univ.erase j, (1 : ℝ[X]) by simp,
        Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [← Finset.mul_prod_erase (Finset.univ.erase j)
          (fun k ↦ X - C (((k : ℕ) + 1 : ℝ) ^ 2)) hl,
        show C (((l : ℕ) + 1 : ℝ) ^ 2 + 1) = (X + 1) - (X - C (((l : ℕ) + 1 : ℝ) ^ 2)) by
          simp only [map_add, map_one]; ring]
      ring
    rw [hinner]; ring
  rw [oddRadialTPoly, hU_eq, map_one, map_ofNat, map_ofNat,
    show C ((n : ℝ) - 1) = C (n : ℝ) - 1 by simp, show C ((n : ℝ) + 1) = C (n : ℝ) + 1 by simp]
  ring

private lemma contDiffOn_oddRadialG (n : ℕ) :
    ContDiffOn ℝ ∞ (oddRadialG n) {r : ℝ | -1 < r} := by
  have hprod : ∀ s : Finset (Fin n),
      ContDiffOn ℝ ∞ (fun r : ℝ ↦ ∏ k ∈ s, ((r - ((k : ℕ) + 1 : ℝ) ^ 2) / (r + 1)))
        {r : ℝ | -1 < r} := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using contDiffOn_const
    | @insert a s ha ih =>
      rw [show (fun r : ℝ ↦ ∏ k ∈ insert a s, ((r - ((k : ℕ) + 1 : ℝ) ^ 2) / (r + 1))) =
          fun r : ℝ ↦ ((r - ((a : ℕ) + 1 : ℝ) ^ 2) / (r + 1)) *
            ∏ k ∈ s, ((r - ((k : ℕ) + 1 : ℝ) ^ 2) / (r + 1)) from
        funext fun r ↦ Finset.prod_insert ha]
      exact ((contDiffOn_id.sub contDiffOn_const).div (contDiffOn_id.add contDiffOn_const)
        fun r hr ↦ by change -1 < r at hr; change r + 1 ≠ 0; linarith).mul ih
  exact hprod Finset.univ

/-- `oddRadialFunc n` is $C^\infty$ on `ℝ²`. -/
theorem contDiff_oddRadialFunc (n : ℕ) : ContDiff ℝ ∞ (oddRadialFunc n) := by
  rw [oddRadialFunc_eq_oddRadialG, contDiff_iff_contDiffAt]
  exact fun p ↦ contDiffAt_radial ((contDiffOn_oddRadialG n).contDiffAt
    (isOpen_Ioi.mem_nhds (by change -1 < normSq2 p; linarith [normSq2_nonneg p])))

/-- For every `n : ℕ`, `hessianCurve (oddRadialFunc n)` is a Hessian curve. -/
theorem isHessianCurve_oddRadialFunc (n : ℕ) :
    IsHessianCurve (hessianCurve (oddRadialFunc n)) :=
  (isHessianCurve_iff _).mpr ⟨oddRadialFunc n, contDiff_oddRadialFunc n, rfl⟩

private lemma hasDerivAt_oddRadialG {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : -1 < r) :
    HasDerivAt (oddRadialG n) ((oddRadialSPoly n).eval r / (r + 1) ^ (n + 1)) r := by
  have hr1 : r + 1 ≠ 0 := by linarith
  have hfac : ∀ k : Fin n, HasDerivAt (fun t : ℝ ↦ (t - ((k : ℕ) + 1 : ℝ) ^ 2) / (t + 1))
      ((((k : ℕ) + 1 : ℝ) ^ 2 + 1) / (r + 1) ^ 2) r := fun k ↦ by
    have hd := ((hasDerivAt_id r).sub_const (((k : ℕ) + 1 : ℝ) ^ 2)).div
      ((hasDerivAt_id r).add_const 1) hr1
    refine hd.congr_deriv ?_
    change (1 * (r + 1) - (r - ((k : ℕ) + 1 : ℝ) ^ 2) * 1) / (r + 1) ^ 2 = _
    field_simp [hr1]; ring
  have hprod := hasDerivAt_finset_prod (Finset.univ : Finset (Fin n))
    (fun k t ↦ (t - ((k : ℕ) + 1 : ℝ) ^ 2) / (t + 1))
    (fun k ↦ (((k : ℕ) + 1 : ℝ) ^ 2 + 1) / (r + 1) ^ 2) (fun k _ ↦ hfac k)
  change HasDerivAt (oddRadialG n) _ r
  refine hprod.congr_deriv ?_
  rw [eval_oddRadialSPoly, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcard : (Finset.univ.erase j : Finset (Fin n)).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
  rw [Finset.prod_div_distrib, Finset.prod_const, hcard,
    ← show (r + 1) ^ 2 * (r + 1) ^ (n - 1) = (r + 1) ^ (n + 1) by rw [← pow_add]; congr 1; omega]
  field_simp [hr1]

private lemma deriv_add_two_mul_iteratedDeriv_two_oddRadialG {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr : -1 < r) :
    deriv (oddRadialG n) r + 2 * r * iteratedDeriv 2 (oddRadialG n) r =
      (oddRadialTPoly n).eval r / (r + 1) ^ (n + 2) := by
  have hr1 : r + 1 ≠ 0 := by linarith
  have hev : deriv (oddRadialG n) =ᶠ[𝓝 r]
      fun s : ℝ ↦ (oddRadialSPoly n).eval s / (s + 1) ^ (n + 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs; exact (hasDerivAt_oddRadialG hn hs).deriv
  have hden : HasDerivAt (fun s : ℝ ↦ (s + 1) ^ (n + 1)) (((n : ℝ) + 1) * (r + 1) ^ n) r :=
    (((hasDerivAt_id r).add_const 1).pow (n + 1)).congr_deriv
      (by simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_one, id_eq])
  have hd2 : HasDerivAt (fun s : ℝ ↦ (oddRadialSPoly n).eval s / (s + 1) ^ (n + 1))
      (((oddRadialSPoly n).derivative.eval r * (r + 1) ^ (n + 1) -
          (oddRadialSPoly n).eval r * (((n : ℝ) + 1) * (r + 1) ^ n)) /
        ((r + 1) ^ (n + 1)) ^ 2) r :=
    ((oddRadialSPoly n).hasDerivAt r).div hden (pow_ne_zero (n + 1) hr1)
  have hiter2 : iteratedDeriv 2 (oddRadialG n) r =
      ((r + 1) * (oddRadialSPoly n).derivative.eval r -
          ((n : ℝ) + 1) * (oddRadialSPoly n).eval r) / (r + 1) ^ (n + 2) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hd2.deriv,
      show ((r + 1) ^ (n + 1)) ^ 2 = (r + 1) ^ n * (r + 1) ^ (n + 2) by
        rw [← pow_mul, ← pow_add]; congr 1; omega,
      pow_succ (r + 1) n]
    field_simp [hr1]
  rw [(hasDerivAt_oddRadialG hn hr).deriv, hiter2, oddRadialTPoly_eq hn]
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_sub, eval_one]
  rw [pow_succ (r + 1) (n + 1)]; field_simp [hr1]

/-- Hessian formula for `oddRadialFunc n`:
`\mathrm{Hess}(f)(x, y) = 4 s(x, y) t(x, y) / (x^2 + y^2 + 1)^{2n + 3}`. -/
theorem hessianFunc_oddRadialFunc (n : ℕ) (p : ℝ²) :
    hessianFunc (oddRadialFunc n) p =
      4 * oddRadialS n p * oddRadialT n p / (p 0 ^ 2 + p 1 ^ 2 + 1) ^ (2 * n + 3) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hfn : oddRadialFunc 0 = fun _ ↦ (1 : ℝ) := by ext q; simp
    rw [hessianFunc_def, hfn, funext (WaveFront.partialU_const 1),
      funext (WaveFront.partialV_const 1)]; simp
  · have hr_gt : -1 < normSq2 p := by linarith [normSq2_nonneg p]
    have hcd2 : ContDiffAt ℝ 2 (oddRadialG n) (normSq2 p) :=
      ((contDiffOn_oddRadialG n).contDiffAt (isOpen_Ioi.mem_nhds hr_gt)).of_le (by simp)
    rw [hessianFunc_def, oddRadialFunc_eq_oddRadialG, radial_hessian_det hcd2,
      deriv_add_two_mul_iteratedDeriv_two_oddRadialG hn hr_gt,
      (hasDerivAt_oddRadialG hn hr_gt).deriv, oddRadialS_eq_eval, oddRadialT_eq_eval,
      ← show (normSq2 p + 1) ^ (n + 1) * (normSq2 p + 1) ^ (n + 2) =
          (p 0 ^ 2 + p 1 ^ 2 + 1) ^ (2 * n + 3) by
        rw [← pow_add, normSq2_apply]; congr 1; omega]
    field_simp [show normSq2 p + 1 ≠ 0 by linarith]

private lemma oddRadialFtilde_comp (n : ℕ) :
    oddRadialFtilde n = (oddRadialG n) ∘ (fun t : ℝ ↦ t ^ 2) := by ext t; simp [oddRadialG]

private lemma hasDerivAt_sq (x : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x :=
  ((hasDerivAt_id x).pow 2).congr_deriv (by simp)

/-- First derivative of `\widetilde{f}` in the odd case:
`\widetilde{f}_x(x) = 2 x \widetilde{s}(x) / (x^2 + 1)^{n + 1}`. -/
theorem deriv_oddRadialFtilde (n : ℕ) (x : ℝ) :
    deriv (oddRadialFtilde n) x = 2 * x * oddRadialStilde n x / (x ^ 2 + 1) ^ (n + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show oddRadialFtilde 0 = fun _ ↦ (1 : ℝ) from by ext t; simp]; simp
  · have hcomp := (hasDerivAt_oddRadialG hn (by linarith [sq_nonneg x])).comp x (hasDerivAt_sq x)
    rw [oddRadialFtilde_comp, hcomp.deriv, oddRadialStilde_eq_eval]; ring

/-- Second derivative of `\widetilde{f}` in the odd case:
`\widetilde{f}_{xx}(x) = 2 \widetilde{t}(x) / (x^2 + 1)^{n + 2}`. -/
theorem iteratedDeriv_two_oddRadialFtilde (n : ℕ) (x : ℝ) :
    iteratedDeriv 2 (oddRadialFtilde n) x = 2 * oddRadialTtilde n x / (x ^ 2 + 1) ^ (n + 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [iteratedDeriv_succ, iteratedDeriv_one,
      show oddRadialFtilde 0 = fun _ ↦ (1 : ℝ) from by ext t; simp]; simp
  · have hd1 : deriv (oddRadialFtilde n) =
        fun t : ℝ ↦ (2 * t) * ((deriv (oddRadialG n)) ∘ (fun s : ℝ ↦ s ^ 2)) t := by
      ext t; simp only [Function.comp_apply]
      rw [deriv_oddRadialFtilde, (hasDerivAt_oddRadialG hn (by linarith [sq_nonneg t])).deriv,
        oddRadialStilde_eq_eval]; ring
    have hgt : -1 < x ^ 2 := by linarith [sq_nonneg x]
    have hcd2 : ContDiffAt ℝ 2 (oddRadialG n) (x ^ 2) :=
      ((contDiffOn_oddRadialG n).contDiffAt (isOpen_Ioi.mem_nhds hgt)).of_le (by simp)
    have hdg_d : DifferentiableAt ℝ (deriv (oddRadialG n)) (x ^ 2) :=
      ((hcd2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply
        contDiffAt_const).differentiableAt one_ne_zero
    have h2x : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x :=
      ((hasDerivAt_id x).const_mul (2 : ℝ)).congr_deriv (by simp)
    have hdg_comp : HasDerivAt ((deriv (oddRadialG n)) ∘ (fun t : ℝ ↦ t ^ 2))
        (iteratedDeriv 2 (oddRadialG n) (x ^ 2) * (2 * x)) x :=
      HasDerivAt.comp x (by simpa [iteratedDeriv_succ, iteratedDeriv_one] using hdg_d.hasDerivAt)
        (hasDerivAt_sq x)
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, (h2x.fun_mul hdg_comp).deriv,
      Function.comp_apply,
      show 2 * deriv (oddRadialG n) (x ^ 2) +
            2 * x * (iteratedDeriv 2 (oddRadialG n) (x ^ 2) * (2 * x)) =
          2 * (deriv (oddRadialG n) (x ^ 2) + 2 * x ^ 2 * iteratedDeriv 2 (oddRadialG n) (x ^ 2))
        by ring,
      deriv_add_two_mul_iteratedDeriv_two_oddRadialG hn hgt, oddRadialTtilde_eq_eval]
    ring

/-- **Theorem `\label{teo-impar}` (Concentric circles, odd case).** For every `1 ≤ n`, the
Hessian curve of `oddRadialFunc n` is non-singular and formed by `2 * n - 1` concentric circles,
and the unbounded connected component of its complement in `ℝ²` consists of hyperbolic points. -/
theorem theorem_concentricCircles_odd {n : ℕ} (hn : 1 ≤ n) :
    IsNonSingularHessianCurve (oddRadialFunc n) ∧
      IsFormedByConcentricCircles (hessianCurve (oddRadialFunc n)) (2 * n - 1) ∧
      (IsConnected (TauCeti.filledHull (hessianCurve (oddRadialFunc n)))ᶜ ∧
        ¬ Bornology.IsBounded (TauCeti.filledHull (hessianCurve (oddRadialFunc n)))ᶜ ∧
        ∀ p ∈ (TauCeti.filledHull (hessianCurve (oddRadialFunc n)))ᶜ,
          IsHyperbolicPointAt (oddRadialFunc n) p) ∧
      (∀ U : Set ℝ²,
        (∃ p ∈ (hessianCurve (oddRadialFunc n))ᶜ,
          U = connectedComponentIn (hessianCurve (oddRadialFunc n))ᶜ p) →
          ¬ Bornology.IsBounded U →
          ∀ q ∈ U, IsHyperbolicPointAt (oddRadialFunc n) q) := by
  classical
  have hcd2 : ∀ p : ℝ², ContDiffAt ℝ 2 (oddRadialFunc n) p :=
    fun p ↦ ((contDiff_oddRadialFunc n).of_le (by simp)).contDiffAt
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  let S := oddRadialSPoly (N + 1)
  let T := oddRadialTPoly (N + 1)
  let wts : Fin (N + 1) → ℝ := fun j ↦ ((j : ℕ) + 1 : ℝ) ^ 2 + 1
  have hfac_deg : ∀ j : Fin (N + 1),
      (∏ i ∈ Finset.univ.erase j, (X - C (((i : ℕ) + 1 : ℝ) ^ 2))).natDegree = N := fun j ↦ by
    rw [natDegree_prod _ _ fun i _ ↦ X_sub_C_ne_zero _]
    simp_rw [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin, Nat.add_sub_cancel]
  have hS_deg_le : S.natDegree ≤ N :=
    natDegree_sum_le_of_forall_le _ _ fun j _ ↦ (natDegree_C_mul_le _ _).trans (hfac_deg j).le
  have hS_coeffN : S.coeff N = ∑ j : Fin (N + 1), wts j := by
    dsimp [S, oddRadialSPoly]; rw [coeff_finset_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let Pj : ℝ[X] := ∏ i ∈ Finset.univ.erase j, (X - C (((i : ℕ) + 1 : ℝ) ^ 2))
    have hP_monic : Pj.Monic := monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C _
    have hlc1 : Pj.coeff N = 1 := by rw [← hfac_deg j, ← leadingCoeff, hP_monic.leadingCoeff]
    rw [coeff_C_mul, hlc1, mul_one]
  have hS_lc_pos : 0 < ∑ j : Fin (N + 1), wts j :=
    Finset.sum_pos (fun j _ ↦ by dsimp [wts]; positivity) Finset.univ_nonempty
  have hS_deg : S.natDegree = N :=
    le_antisymm hS_deg_le (le_natDegree_of_ne_zero (hS_coeffN ▸ hS_lc_pos.ne'))
  have hS_ne : S ≠ 0 := fun h ↦ by simp [h] at hS_coeffN; linarith
  have hS_lc_pos' : 0 < S.leadingCoeff := by rwa [leadingCoeff, hS_deg, hS_coeffN]
  have hex_u : ∀ k : Fin N, ∃ z ∈ Ioo (((k.castSucc : ℕ) + 1 : ℝ) ^ 2)
      (((k.succ : ℕ) + 1 : ℝ) ^ 2), S.eval z = 0 := fun k ↦ by
    let a0 : ℝ := ((k.castSucc : ℕ) + 1 : ℝ) ^ 2
    let a1 : ℝ := ((k.succ : ℕ) + 1 : ℝ) ^ 2
    have ha0_pos : (0 : ℝ) < a0 := by dsimp [a0]; positivity
    have ha01 : a0 < a1 := sq_lt_sq' (by nlinarith)
      (by exact_mod_cast (by simp : k.castSucc.val + 1 < k.succ.val + 1))
    have hcont : ContinuousOn (oddRadialG (N + 1)) (Icc a0 a1) :=
      (contDiffOn_oddRadialG (N + 1)).continuousOn.mono fun r hr ↦ by change -1 < r; linarith [hr.1]
    have hg0 : oddRadialG (N + 1) a0 = 0 := by
      dsimp [oddRadialG]; rw [Finset.prod_eq_zero (Finset.mem_univ k.castSucc)]; simp [a0]
    have hg1 : oddRadialG (N + 1) a1 = 0 := by
      dsimp [oddRadialG]; rw [Finset.prod_eq_zero (Finset.mem_univ k.succ)]; simp [a1]
    obtain ⟨z, hz_mem, hz_deriv⟩ := exists_deriv_eq_zero ha01 hcont (hg0.trans hg1.symm)
    have hz_gt : -1 < z := by linarith [hz_mem.1]
    rw [(hasDerivAt_oddRadialG hn hz_gt).deriv, div_eq_zero_iff] at hz_deriv
    exact ⟨z, hz_mem, hz_deriv.resolve_right (pow_ne_zero _ (by linarith))⟩
  choose u hu_mem hu_roots using hex_u
  have hu_mono : StrictMono u := fun i j hij ↦ by
    have hle_r : ((i.succ : ℕ) + 1 : ℝ) ≤ ((j.castSucc : ℕ) + 1 : ℝ) := by
      exact_mod_cast Nat.add_le_add_right (show i.succ.val ≤ j.castSucc.val from hij) 1
    have hi_le : (((i.succ : ℕ) + 1 : ℝ) ^ 2) ≤ (((j.castSucc : ℕ) + 1 : ℝ) ^ 2) := by
      nlinarith [show (0 : ℝ) ≤ ((i.succ : ℕ) + 1 : ℝ) by positivity]
    exact ((hu_mem i).2.trans_le hi_le).trans (hu_mem j).1
  have hu_pos : ∀ k : Fin N, 0 < u k := fun k ↦
    (by positivity : (0 : ℝ) < ((k.castSucc : ℕ) + 1 : ℝ) ^ 2).trans (hu_mem k).1
  obtain ⟨-, hu_all, hu_simple⟩ :=
    eq_natDegree_and_simple_roots_of_strictMono hu_mono hS_ne hS_deg_le hu_roots
  have hS_prod : S = C S.leadingCoeff * ∏ k : Fin N, (X - C (u k)) :=
    prod_linear_eq_of_strictMono_roots hu_mono hS_ne hS_deg_le hu_roots
  have h2XU_deg : (C 2 * X * oddRadialUPoly (N + 1)).natDegree < N + 1 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN_pos
    · simp [oddRadialUPoly]
    · have hU_deg : (oddRadialUPoly (N + 1)).natDegree ≤ N - 1 := by
        dsimp [oddRadialUPoly]
        refine natDegree_sum_le_of_forall_le _ _ fun j _ ↦
          (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ fun l hl ↦
            (natDegree_C_mul_le _ _).trans ?_)
        rw [natDegree_prod _ _ fun k _ ↦ X_sub_C_ne_zero _]
        simp_rw [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
        rw [Finset.card_erase_of_mem hl, Finset.card_erase_of_mem (Finset.mem_univ j),
          Finset.card_fin]; omega
      have h2X_deg : (C (2 : ℝ) * X).natDegree ≤ 1 :=
        (natDegree_C_mul_le (2 : ℝ) X).trans (by simp [natDegree_X])
      exact (natDegree_mul_le.trans (add_le_add h2X_deg hU_deg)).trans_lt (by omega)
  have hlin_eq : (C 1 - C 3 * X : ℝ[X]) = C (-3 : ℝ) * (X - C (1 / 3 : ℝ)) := by
    rw [mul_sub, ← C_mul, show (-3 : ℝ) * (1 / 3 : ℝ) = -1 by norm_num, C_neg, map_one,
      C_neg, sub_neg_eq_add, neg_mul, sub_eq_add_neg, add_comm]; simp only [map_one]
  have hlin_deg : (C 1 - C 3 * X : ℝ[X]).natDegree = 1 := by
    rw [hlin_eq, natDegree_C_mul (by norm_num : (-3 : ℝ) ≠ 0), natDegree_X_sub_C]
  have hlin_lc : (C 1 - C 3 * X : ℝ[X]).leadingCoeff = -3 := by
    rw [hlin_eq, leadingCoeff_mul, leadingCoeff_C, (monic_X_sub_C _).leadingCoeff, mul_one]
  have hlinS_deg : ((C 1 - C 3 * X) * S).natDegree = N + 1 := by
    have hlin_ne : (C 1 - C 3 * X : ℝ[X]) ≠ 0 := fun h ↦ by
      rw [h, natDegree_zero] at hlin_deg; exact one_ne_zero hlin_deg.symm
    rw [natDegree_mul hlin_ne hS_ne, hlin_deg, hS_deg]; ring
  have hT_deg : T.natDegree = N + 1 := by
    dsimp [T, oddRadialTPoly]
    rw [natDegree_add_eq_left_of_natDegree_lt (hlinS_deg.symm ▸ h2XU_deg), hlinS_deg]
  have hT_lc : T.leadingCoeff = -3 * S.leadingCoeff := by
    dsimp [T, oddRadialTPoly]
    rw [add_comm, leadingCoeff_add_of_degree_lt (degree_lt_degree (hlinS_deg.symm ▸ h2XU_deg)),
      leadingCoeff_mul, hlin_lc]
  have hT_lc_neg : T.leadingCoeff < 0 := by rw [hT_lc]; linarith
  have hT_ne : T ≠ 0 := fun h ↦ by simp [h] at hT_lc_neg
  have hT_atBot : Tendsto (fun x ↦ T.eval x) atTop atBot :=
    T.tendsto_atBot_of_leadingCoeff_nonpos
      (by rw [T.degree_eq_natDegree hT_ne, hT_deg]; exact WithBot.coe_pos.mpr (Nat.succ_pos N))
      hT_lc_neg.le
  let M : ℝ := if h : 0 < N then max 1 (u ⟨N - 1, Nat.sub_lt h one_pos⟩ + 1) else 1
  have hM_pos : 0 < M := by dsimp [M]; split_ifs <;> positivity
  have hM_gt_u : ∀ k : Fin N, u k < M := fun k ↦ by
    have hN_pos : 0 < N := Fin.pos k
    dsimp [M]; simp only [hN_pos, ↓reduceDIte]
    have hle := hu_mono.monotone (show k ≤ ⟨N - 1, Nat.sub_lt hN_pos one_pos⟩ from
      Nat.le_pred_of_lt k.isLt)
    linarith [le_max_right (1 : ℝ) (u ⟨N - 1, Nat.sub_lt hN_pos one_pos⟩ + 1)]
  obtain ⟨R, hR_ge, hT_R⟩ : ∃ R : ℝ, M ≤ R ∧ T.eval R < 0 :=
    ((eventually_ge_atTop M).and (hT_atBot.eventually (eventually_lt_atBot 0))).exists
  let apts : Fin (N + 2) → ℝ := fun i ↦
    if h0 : i.val = 0 then 0 else if h : i.val ≤ N then
      u ⟨i.val - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos) h⟩
    else R
  have hapts_0 : apts 0 = 0 := dite_eq_left rfl
  have hapts_mid : ∀ k : Fin N, apts ⟨k.val + 1, by omega⟩ = u k := fun k ↦
    (dite_eq_right (by dsimp; omega)).trans
      ((dite_eq_left k.isLt).trans (congrArg u (Fin.ext (by simp))))
  have hapts_last : apts ⟨N + 1, by omega⟩ = R :=
    (dite_eq_right (by dsimp; omega)).trans (dite_eq_right (by dsimp; omega))
  have hapts_mono : StrictMono apts := by
    refine strictMono_fin_of_lt_succ apts fun i hi ↦ ?_
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [show (⟨0, by omega⟩ : Fin (N + 2)) = 0 from rfl, hapts_0]
      rcases Nat.eq_zero_or_pos N with rfl | hN_pos
      · rw [show (⟨0 + 1, hi⟩ : Fin 2) = ⟨1, by omega⟩ from rfl, hapts_last]
        exact hM_pos.trans_le hR_ge
      · rw [show (⟨0 + 1, hi⟩ : Fin (N + 2)) = ⟨(⟨0, hN_pos⟩ : Fin N).val + 1, by omega⟩ from rfl,
          hapts_mid ⟨0, hN_pos⟩]; exact hu_pos ⟨0, hN_pos⟩
    · rcases lt_or_eq_of_le (show i ≤ N by omega) with hiN | hi_eq
      · rw [show (⟨i, by omega⟩ : Fin (N + 2)) = ⟨(⟨i - 1, by omega⟩ : Fin N).val + 1, by omega⟩
            from Fin.ext (by simp; omega),
          show (⟨i + 1, hi⟩ : Fin (N + 2)) = ⟨(⟨i, by omega⟩ : Fin N).val + 1, by omega⟩ from rfl,
          hapts_mid ⟨i - 1, by omega⟩, hapts_mid ⟨i, by omega⟩]
        exact hu_mono (Fin.lt_def.mpr (by simp; omega))
      · have hN_pos : 0 < N := by omega
        rw [show (⟨i, by omega⟩ : Fin (N + 2)) = ⟨(⟨i - 1, by omega⟩ : Fin N).val + 1, by omega⟩
            from Fin.ext (by simp; omega),
          show (⟨i + 1, hi⟩ : Fin (N + 2)) = ⟨N + 1, by omega⟩ from Fin.ext (by simp; omega),
          hapts_mid ⟨i - 1, by omega⟩, hapts_last]
        exact (hM_gt_u _).trans_le hR_ge
  have hT_sign_all : ∀ i : Fin (N + 2), 0 < (-1 : ℝ) ^ (N + i.val) * T.eval (apts i) := by
    intro i
    rcases eq_or_ne i.val 0 with hi0 | hi_ne
    · rw [show i = 0 from Fin.ext hi0, hapts_0]
      change 0 < (-1 : ℝ) ^ (N + 0) *
        ((C 1 - C 3 * X) * S + C 2 * X * oddRadialUPoly (N + 1)).eval 0
      simpa using neg_one_pow_mul_eval_lt_pos hS_prod hS_lc_pos' hu_pos
    · rcases le_or_gt i.val N with hiN | hi_gt
      · let k : Fin N := ⟨i.val - 1, by omega⟩
        rw [show i = ⟨k.val + 1, by omega⟩ from Fin.ext (by simp [k]; omega), hapts_mid k]
        have hT_u : T.eval (u k) = 2 * u k * (u k + 1) * S.derivative.eval (u k) := by
          have heq := congrArg (Polynomial.eval (u k)) (oddRadialTPoly_eq hn)
          change T.eval (u k) = _ at heq
          rw [heq]; simp only [eval_add, eval_mul, eval_X, eval_one, eval_C, eval_sub]
          rw [show (oddRadialSPoly (N + 1)).eval (u k) = 0 from hu_roots k]
          change _ + 2 * u k * ((u k + 1) * S.derivative.eval (u k) - _ * 0) = _; ring
        rw [hT_u, show N + (k.val + 1) = (N - 1 - k.val) + 2 * (k.val + 1) by omega,
          pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
        have hS'_sign := neg_one_pow_mul_derivative_eval_root_pos hu_mono hS_prod hS_lc_pos' k
        calc 0 < (2 * u k * (u k + 1)) * ((-1 : ℝ) ^ (N - 1 - k.val) * S.derivative.eval (u k)) :=
              mul_pos (mul_pos (mul_pos two_pos (hu_pos k)) (by linarith [hu_pos k])) hS'_sign
          _ = _ := by ring
      · rw [show i = ⟨N + 1, by omega⟩ from Fin.ext (by simp; omega), hapts_last,
          show (-1 : ℝ) ^ (N + (N + 1)) = -1 by
            rw [show N + (N + 1) = 2 * N + 1 by omega, pow_add, pow_mul]; norm_num]
        linarith
  obtain ⟨-, -, v, hv_mono, hv_inter, hv_roots, hv_all, hv_simple⟩ :=
    exists_strictMono_roots_of_alternating_signs (Nat.succ_pos N) hapts_mono hT_deg.le
      (alternating_sign_mul_neg apts hT_sign_all)
  have hv_pos : ∀ k : Fin (N + 1), 0 < v k := fun k ↦
    (hapts_mono.monotone (Fin.zero_le k.castSucc)).trans_lt
      (by simpa [hapts_0] using (hv_inter k).1)
  have hT_prod_neg : -T = C (-T).leadingCoeff * ∏ k : Fin (N + 1), (X - C (v k)) :=
    prod_linear_eq_of_strictMono_roots hv_mono (neg_ne_zero.mpr hT_ne)
      ((natDegree_neg T).trans_le hT_deg.le) (fun k ↦ by simp [hv_roots k])
  have hnegT_lc_pos : 0 < (-T).leadingCoeff := by rw [leadingCoeff_neg]; linarith
  have hhess_eval : ∀ p : ℝ²,
      hessianFunc (oddRadialFunc (N + 1)) p =
        4 * S.eval (normSq2 p) * T.eval (normSq2 p) /
          (normSq2 p + 1) ^ (2 * (N + 1) + 3) := fun p ↦ by
    rw [hessianFunc_oddRadialFunc, oddRadialS_eq_eval, oddRadialT_eq_eval, normSq2_apply]
  obtain ⟨hnonsing, hcircles, hext_conn, hext_unbdd, hp_gt⟩ :=
    radial_hessian_concentricCircles_and_nonsing (Or.inr rfl) hcd2 hu_pos hv_pos hu_roots
      hv_roots hu_all hv_all hu_simple hv_simple
      (fun k ↦ by
        have h := (hv_inter k.castSucc).2
        rwa [show k.castSucc.succ = ⟨k.val + 1, by omega⟩ from rfl, hapts_mid k] at h)
      (fun k _ ↦ by
        have h := (hv_inter ⟨k.val + 1, by omega⟩).1
        rwa [show (⟨k.val + 1, by omega⟩ : Fin (N + 1)).castSucc = ⟨k.val + 1, by omega⟩ from rfl,
          hapts_mid k] at h)
      (fun x hx ↦ pow_pos (by linarith : (0 : ℝ) < x + 1) _)
      (fun x _ ↦ ((differentiableAt_id.add (differentiableAt_const 1)).pow _))
      (D := fun x : ℝ ↦ (x + 1) ^ (2 * (N + 1) + 3)) hhess_eval
  have hhyp : ∀ p ∈ (TauCeti.filledHull (hessianCurve (oddRadialFunc (N + 1))))ᶜ,
      IsHyperbolicPointAt (oddRadialFunc (N + 1)) p := fun p hp ↦ by
    obtain ⟨hp_u, hp_v⟩ := hp_gt p hp
    have hS_pos := eval_pos_of_gt_roots hS_prod hS_lc_pos' hp_u
    have hnegT_pos := eval_pos_of_gt_roots hT_prod_neg hnegT_lc_pos hp_v
    have hT_neg : T.eval (normSq2 p) < 0 := by rw [eval_neg] at hnegT_pos; linarith
    rw [isHyperbolicPointAt_iff_hessianFunc_neg (hcd2 p), hhess_eval p]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (by norm_num) hS_pos) hT_neg)
      (pow_pos (by linarith [normSq2_nonneg p]) _)
  have hcircles' : IsFormedByConcentricCircles (hessianCurve (oddRadialFunc (N + 1)))
      (2 * (N + 1) - 1) := by rwa [show 2 * (N + 1) - 1 = (N + 1) + N by omega]
  refine ⟨hnonsing, hcircles', ⟨hext_conn, hext_unbdd, hhyp⟩, fun U hU hU_unbdd q hqU ↦ ?_⟩
  exact hhyp q (eq_compl_filledHull_of_unbounded_connectedComponent
    hcircles'.isCompact.isBounded hU hU_unbdd ▸ hqU)

/-- Non-vacuity witness for Theorem `\label{teo-impar}` at `n = 1` (`1` circle) and `n = 2`
(`3` concentric circles), each with a non-singular Hessian curve and connected, unbounded,
hyperbolic exterior. -/
theorem concentricCircles_odd_witness :
    (IsHessianCurve (hessianCurve (oddRadialFunc 1)) ∧ IsNonSingularHessianCurve (oddRadialFunc 1) ∧
      IsFormedByConcentricCircles (hessianCurve (oddRadialFunc 1)) 1 ∧
      IsConnected (TauCeti.filledHull (hessianCurve (oddRadialFunc 1)))ᶜ ∧
      ¬ Bornology.IsBounded (TauCeti.filledHull (hessianCurve (oddRadialFunc 1)))ᶜ ∧
      ∀ p ∈ (TauCeti.filledHull (hessianCurve (oddRadialFunc 1)))ᶜ,
        IsHyperbolicPointAt (oddRadialFunc 1) p) ∧
    (IsHessianCurve (hessianCurve (oddRadialFunc 2)) ∧ IsNonSingularHessianCurve (oddRadialFunc 2) ∧
      IsFormedByConcentricCircles (hessianCurve (oddRadialFunc 2)) 3 ∧
      IsConnected (TauCeti.filledHull (hessianCurve (oddRadialFunc 2)))ᶜ ∧
      ¬ Bornology.IsBounded (TauCeti.filledHull (hessianCurve (oddRadialFunc 2)))ᶜ ∧
      ∀ p ∈ (TauCeti.filledHull (hessianCurve (oddRadialFunc 2)))ᶜ,
        IsHyperbolicPointAt (oddRadialFunc 2) p) := by
  obtain ⟨hns1, hcirc1, ⟨hconn1, hunbdd1, hhyp1⟩, _⟩ :=
    theorem_concentricCircles_odd (n := 1) (by norm_num)
  obtain ⟨hns2, hcirc2, ⟨hconn2, hunbdd2, hhyp2⟩, _⟩ :=
    theorem_concentricCircles_odd (n := 2) (by norm_num)
  rw [isHessianCurve_iff]
  refine ⟨⟨⟨oddRadialFunc 1, contDiff_oddRadialFunc 1, rfl⟩, hns1, hcirc1, hconn1, hunbdd1,
    hhyp1⟩, ?_⟩
  rw [isHessianCurve_iff]
  exact ⟨⟨oddRadialFunc 2, contDiff_oddRadialFunc 2, rfl⟩, hns2, hcirc2, hconn2, hunbdd2, hhyp2⟩

end

end Papers.arxiv_1306_3483
