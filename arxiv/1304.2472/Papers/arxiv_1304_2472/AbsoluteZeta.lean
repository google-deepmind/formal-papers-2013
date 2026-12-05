module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nobushige Kurokawa and Hiroyuki Ochiai,
   "Dualities for absolute zeta functions and multiple gamma functions", arXiv:1304.2472 (v1),
   https://arxiv.org/abs/1304.2472v1. Original paper copyright (c) 2013 Nobushige Kurokawa and
   Hiroyuki Ochiai, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import Papers.arxiv_1304_2472.Continuation
public import Papers.arxiv_1304_2472.CountingFunctors

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Absolute Hurwitz Zeta Functions, Absolute Zeta Functions, and Theorems A–B

This module formalizes the canonical Riemann–Hurwitz normalization of absolute zeta functions
from Kurokawa and Ochiai (`arXiv:1304.2472v1`):

1. **Canonical definitions and functorial operations**: `absHurwitzIntegral`, `absHurwitzW`,
   `absHurwitzZeta` ($Z_N(w; s)$), `absZeta` ($\zeta_N(s)$), `schemeAbsHurwitzZeta` ($Z_X(w; s)$),
   `schemeAbsZeta` ($\zeta_X(s)$), `Set.EqOn` invariance on `(1, ∞)`, `countingDirectSum`, and
   `countingTensorProd`.
2. **Monomial lemma and Theorem A**: evaluates $Z_N(w; s) = (s - \alpha)^{-w}$ and
   $\zeta_N(s) = (s - \alpha)^{-1}$ for $N(u) = u^\alpha$, extends to `evalExpPoly` on the
   slit-plane locus and at $w = -k$, and establishes the slit-free `zpow` formula for
   `evalIntExpPoly` (`absZeta_intExpPoly`) across $\mathbb{C} \setminus \mathrm{supp}(m)$.
3. **Examples (`SpecF1` and `SL(2)`)**: computes $Z_X(w; s)$ and $\zeta_X(s)$ for
   $X = \mathrm{Spec}\,\mathbb{F}_1$ (`SpecF1`) and $X = \mathbb{SL}(2)$
   (`Matrix.SpecialLinearGroup (Fin 2)`).
4. **Theorem B ($\oplus$ and $\otimes$ functoriality)**: defines the pointwise
   `Complex.HasRhpContinuation`-based predicates `HasAbsHurwitzAt` and `HasAbsZetaAt`, proves
   `Set.EqOn` invariance on `(1, ∞)` and closure under `countingDirectSum`, deduces additivity of
   $Z_N$ and multiplicativity of $\zeta_N$ under $\oplus$, instantiates both predicates on
   `evalExpPoly` and `evalIntExpPoly` across $\mathbb{C} \setminus \mathrm{supp}(m)$ (evaluated at
   $s = -2$ in `absZeta_countingDirectSum_specF1_sl2_neg_two`), and evaluates
   $Z_{N_1 \otimes N_2}(w; s)$ and $\zeta_{N_1 \otimes N_2}(s)$ for finite exponential sums.

## Main declarations

* `absHurwitzIntegral`, `absHurwitzW`, `absHurwitzZeta`, `absZeta`,
  `absHurwitzIntegral_eq_of_eqOn`, `absHurwitzW_eq_of_eqOn`, `absHurwitzZeta_eq_of_eqOn`,
  `absZeta_eq_of_eqOn`, `schemeAbsHurwitzZeta`, `schemeAbsZeta`, `countingDirectSum`,
  `countingTensorProd`
* `absHurwitzIntegral_monomial`, `absHurwitzW_monomial`, `absHurwitzZeta_monomial`,
  `absHurwitzZeta_monomial_neg_natCast`, `absZeta_monomial`, `absHurwitzW_evalExpPoly`,
  `absHurwitzZeta_evalExpPoly`, `absHurwitzZeta_evalExpPoly_neg_natCast`, `absZeta_evalExpPoly`,
  `evalIntExpPoly`, `evalIntExpPoly_eq_evalExpPoly`, `absZeta_intExpPoly`
* `schemeAbsHurwitzZeta_specF1`, `schemeAbsZeta_specF1`, `schemeAbsHurwitzZeta_sl2`,
  `schemeAbsHurwitzZeta_sl2_ne_mul`, `schemeAbsZeta_sl2`
* `absHurwitzIntegral_countingDirectSum`, `HasAbsHurwitzAt`, `HasAbsHurwitzAt.congr_eqOn`,
  `HasAbsHurwitzAt.countingDirectSum`, `absHurwitzZeta_countingDirectSum`, `HasAbsZetaAt`,
  `HasAbsZetaAt.congr_eqOn`, `HasAbsZetaAt.countingDirectSum`, `absZeta_countingDirectSum`,
  `hasAbsHurwitzAt_evalExpPoly`, `hasAbsHurwitzAt_evalExpPoly_neg_natCast`,
  `hasAbsZetaAt_evalExpPoly`, `hasAbsZetaAt_evalIntExpPoly`,
  `absZeta_countingDirectSum_specF1_sl2_neg_two`
* `absHurwitzZeta_countingTensorProd_evalExpPoly`, `absZeta_countingTensorProd_evalExpPoly`,
  `absZeta_countingTensorProd_evalIntExpPoly`, `absZeta_countingTensorProd_ne_typo`

## Source correspondence

Corresponds to `arXiv:1304.2472v1`: Section 1 (pp. 1–4, definitions of $Z_X, \zeta_X, Z_N, \zeta_N$,
Theorem A, Examples 1–2, Theorem B), Section 3 (pp. 7–8, monomial Lemma and Theorem A), and
Section 4 (p. 8, Theorem B).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_1304_2472

/-! ### 1. Canonical definitions and counting-function operations -/

/-- Defining integral of the absolute Hurwitz zeta function associated to `N : ℝ → ℂ`:
$\Gamma(w)^{-1} \int_1^\infty N(u) u^{-s - 1} (\log u)^{w - 1} \, du$. -/
noncomputable def absHurwitzIntegral (N : ℝ → ℂ) (w s : ℂ) : ℂ :=
  (Complex.Gamma w)⁻¹ * ∫ u : ℝ in Ioi 1, N u * (u : ℂ) ^ (-s - 1) * (Real.log u : ℂ) ^ (w - 1)

theorem absHurwitzIntegral_def (N : ℝ → ℂ) (w s : ℂ) :
    absHurwitzIntegral N w s = (Complex.Gamma w)⁻¹ *
      ∫ u : ℝ in Ioi 1, N u * (u : ℂ) ^ (-s - 1) * (Real.log u : ℂ) ^ (w - 1) := rfl

/-- Analytic continuation in `w` of `absHurwitzIntegral N · s` from a right half-plane. -/
noncomputable def absHurwitzW (N : ℝ → ℂ) (w s : ℂ) : ℂ :=
  Complex.rhpContinuation (fun w' ↦ absHurwitzIntegral N w' s) w

theorem absHurwitzW_def (N : ℝ → ℂ) (w s : ℂ) :
    absHurwitzW N w s = Complex.rhpContinuation (fun w' ↦ absHurwitzIntegral N w' s) w := rfl

/-- The absolute Hurwitz zeta function $Z_N(w; s)$, defined by analytic continuation in `s` after
analytic continuation in `w`. -/
noncomputable def absHurwitzZeta (N : ℝ → ℂ) (w s : ℂ) : ℂ :=
  Complex.rhpContinuation (fun s' ↦ absHurwitzW N w s') s

theorem absHurwitzZeta_def (N : ℝ → ℂ) (w s : ℂ) :
    absHurwitzZeta N w s = Complex.rhpContinuation (fun s' ↦ absHurwitzW N w s') s := rfl

/-- The canonically normalized absolute zeta function
$\zeta_N(s) = \exp(\partial_w Z_N(w; s)|_{w = 0})$, continued meromorphically in `s` from a right
half-plane. -/
noncomputable def absZeta (N : ℝ → ℂ) (s : ℂ) : ℂ :=
  Complex.rhpContinuation (fun s' ↦ Complex.exp (deriv (fun w ↦ absHurwitzZeta N w s') 0)) s

theorem absZeta_def (N : ℝ → ℂ) (s : ℂ) :
    absZeta N s =
      Complex.rhpContinuation (fun s' ↦ Complex.exp (deriv (fun w ↦ absHurwitzZeta N w s') 0)) s :=
  rfl

/-- Functions agreeing on `(1, ∞)` have identical `absHurwitzIntegral`. -/
theorem absHurwitzIntegral_eq_of_eqOn {N₁ N₂ : ℝ → ℂ} (h : Set.EqOn N₁ N₂ (Ioi 1)) :
    absHurwitzIntegral N₁ = absHurwitzIntegral N₂ := by
  funext w s; rw [absHurwitzIntegral_def, absHurwitzIntegral_def]; congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by rw [h hu]

/-- Functions agreeing on `(1, ∞)` have identical `absHurwitzW`. -/
theorem absHurwitzW_eq_of_eqOn {N₁ N₂ : ℝ → ℂ} (h : Set.EqOn N₁ N₂ (Ioi 1)) :
    absHurwitzW N₁ = absHurwitzW N₂ := by
  funext w s; rw [absHurwitzW_def, absHurwitzW_def, absHurwitzIntegral_eq_of_eqOn h]

/-- Functions agreeing on `(1, ∞)` have identical `absHurwitzZeta`. -/
theorem absHurwitzZeta_eq_of_eqOn {N₁ N₂ : ℝ → ℂ} (h : Set.EqOn N₁ N₂ (Ioi 1)) :
    absHurwitzZeta N₁ = absHurwitzZeta N₂ := by
  funext w s; rw [absHurwitzZeta_def, absHurwitzZeta_def, absHurwitzW_eq_of_eqOn h]

/-- Functions agreeing on `(1, ∞)` have identical `absZeta`. -/
theorem absZeta_eq_of_eqOn {N₁ N₂ : ℝ → ℂ} (h : Set.EqOn N₁ N₂ (Ioi 1)) :
    absZeta N₁ = absZeta N₂ := by
  funext s; rw [absZeta_def, absZeta_def, absHurwitzZeta_eq_of_eqOn h]

/-- The absolute Hurwitz zeta function $Z_X(w; s)$ of `X : (R : Type) → [CommRing R] → Type`. -/
noncomputable def schemeAbsHurwitzZeta (X : (R : Type) → [CommRing R] → Type) (w s : ℂ) : ℂ :=
  absHurwitzZeta (countingFunction X) w s

theorem schemeAbsHurwitzZeta_def (X : (R : Type) → [CommRing R] → Type) (w s : ℂ) :
    schemeAbsHurwitzZeta X w s = absHurwitzZeta (countingFunction X) w s := rfl

/-- The absolute zeta function $\zeta_X(s)$ of `X : (R : Type) → [CommRing R] → Type`. -/
noncomputable def schemeAbsZeta (X : (R : Type) → [CommRing R] → Type) (s : ℂ) : ℂ :=
  absZeta (countingFunction X) s

theorem schemeAbsZeta_def (X : (R : Type) → [CommRing R] → Type) (s : ℂ) :
    schemeAbsZeta X s = absZeta (countingFunction X) s := rfl

/-- Pointwise direct sum $(N_1 \oplus N_2)(u) = N_1(u) + N_2(u)$ of counting functions. -/
def countingDirectSum (N₁ N₂ : ℝ → ℂ) (u : ℝ) : ℂ := N₁ u + N₂ u

theorem countingDirectSum_def (N₁ N₂ : ℝ → ℂ) :
    countingDirectSum N₁ N₂ = fun u ↦ N₁ u + N₂ u := rfl

@[simp, grind =] theorem countingDirectSum_apply (N₁ N₂ : ℝ → ℂ) (u : ℝ) :
    countingDirectSum N₁ N₂ u = N₁ u + N₂ u := rfl

/-- Pointwise tensor product $(N_1 \otimes N_2)(u) = N_1(u) N_2(u)$ of counting functions. -/
def countingTensorProd (N₁ N₂ : ℝ → ℂ) (u : ℝ) : ℂ := N₁ u * N₂ u

theorem countingTensorProd_def (N₁ N₂ : ℝ → ℂ) :
    countingTensorProd N₁ N₂ = fun u ↦ N₁ u * N₂ u := rfl

@[simp, grind =] theorem countingTensorProd_apply (N₁ N₂ : ℝ → ℂ) (u : ℝ) :
    countingTensorProd N₁ N₂ u = N₁ u * N₂ u := rfl

/-! ### 2. Monomial lemma -/

private lemma monomial_integrand_eqOn (α w s : ℂ) :
    EqOn (fun u : ℝ ↦ (u : ℂ) ^ α * (u : ℂ) ^ (-s - 1) * (Real.log u : ℂ) ^ (w - 1))
      (fun u : ℝ ↦ (u : ℂ) ^ (-(s - α) - 1) * (Real.log u : ℂ) ^ (w - 1)) (Ioi 1) := by
  intro u (hu : 1 < u)
  have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  dsimp only; rw [← Complex.cpow_add _ _ hu_ne]; congr 2; ring

private lemma integrableOn_monomial_integrand {α w s : ℂ} (hw : 0 < w.re) (hs : α.re < s.re) :
    IntegrableOn
      (fun u : ℝ ↦ (u : ℂ) ^ α * (u : ℂ) ^ (-s - 1) * (Real.log u : ℂ) ^ (w - 1)) (Ioi 1) :=
  (Complex.integrableOn_cpow_mul_log_cpow_Ioi_one hw
    (by simp only [Complex.sub_re]; linarith)).congr_fun
    (fun u hu ↦ (monomial_integrand_eqOn α w s hu).symm) measurableSet_Ioi

private lemma analyticOnNhd_finset_sum_cpow_neg_w {ι : Type*} (S : Finset ι) (c z : ι → ℂ)
    (hz : ∀ i ∈ S, z i ≠ 0) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ ∑ i ∈ S, c i * (z i) ^ (-w)) Set.univ :=
  DifferentiableOn.analyticOnNhd (fun w _ ↦ (DifferentiableAt.fun_sum fun i hi ↦
    ((hasDerivAt_id w).neg.const_cpow (Or.inl (hz i hi))).differentiableAt.const_mul
      (c i)).differentiableWithinAt) isOpen_univ

private lemma exp_deriv_finset_sum_cpow_neg_zero {ι : Type*} (S : Finset ι) (c z : ι → ℂ)
    (hz : ∀ i ∈ S, z i ≠ 0) :
    Complex.exp (deriv (fun w : ℂ ↦ ∑ i ∈ S, c i * (z i) ^ (-w)) 0) =
      ∏ i ∈ S, (z i) ^ (-c i) := by
  have hsum : HasDerivAt (fun w : ℂ ↦ ∑ i ∈ S, c i * (z i) ^ (-w))
      (∑ i ∈ S, -(c i * Complex.log (z i))) 0 :=
    HasDerivAt.fun_sum fun i hi ↦
      (((hasDerivAt_id (0 : ℂ)).neg.const_cpow (Or.inl (hz i hi))).const_mul (c i)).congr_deriv
        (by simp)
  rw [hsum.deriv, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Complex.cpow_def_of_ne_zero (hz i hi)]; congr 1; ring

private lemma differentiableAt_finset_prod {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ) {z : ℂ}
    (hf : ∀ i ∈ S, DifferentiableAt ℂ (f i) z) :
    DifferentiableAt ℂ (fun x ↦ ∏ i ∈ S, f i x) z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | insert a T ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a T)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sub_mem_slitPlane_of_re_gt {α s : ℂ} (hs : α.re < s.re) :
    s - α ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (by simp only [Complex.sub_re]; linarith))

private lemma sub_ne_zero_of_re_gt {α s : ℂ} (hs : α.re < s.re) : s - α ≠ 0 :=
  Complex.slitPlane_ne_zero (sub_mem_slitPlane_of_re_gt hs)

/-- For `0 < w.re` and `α.re < s.re`, the defining integral of `absHurwitzIntegral` for the
monomial $u \mapsto u^\alpha$ evaluates to $(s - \alpha)^{-w}$. -/
theorem absHurwitzIntegral_monomial {α w s : ℂ} (hw : 0 < w.re) (hs : α.re < s.re) :
    absHurwitzIntegral (fun u : ℝ ↦ (u : ℂ) ^ α) w s = (s - α) ^ (-w) := by
  have hsα : 0 < (s - α).re := by simp only [Complex.sub_re]; linarith
  rw [absHurwitzIntegral_def,
    setIntegral_congr_fun measurableSet_Ioi (monomial_integrand_eqOn α w s),
    Complex.integral_cpow_mul_log_cpow_Ioi_one hw hsα, mul_left_comm,
    inv_mul_cancel₀ (Complex.Gamma_ne_zero_of_re_pos hw), mul_one]

/-! ### 2. Monomial lemma and Theorem A for `evalExpPoly` and `evalIntExpPoly` -/

private lemma expPoly_bound_re_lt {m : ℂ →₀ ℂ} {s : ℂ} (hs : (∑ α ∈ m.support, ‖α‖) < s.re)
    {α : ℂ} (hα : α ∈ m.support) : α.re < s.re :=
  lt_of_le_of_lt ((Complex.re_le_norm α).trans
    (Finset.single_le_sum (fun β _ ↦ norm_nonneg β) hα)) hs

private lemma absHurwitzIntegral_evalExpPoly_aux {m : ℂ →₀ ℂ} {w s : ℂ} (hw : 0 < w.re)
    (hs : ∀ α ∈ m.support, α.re < s.re) :
    IntegrableOn
        (fun u : ℝ ↦ evalExpPoly m u * (u : ℂ) ^ (-s - 1) * (Real.log u : ℂ) ^ (w - 1)) (Ioi 1) ∧
      absHurwitzIntegral (evalExpPoly m) w s = ∑ α ∈ m.support, m α * (s - α) ^ (-w) := by
  let term : ℂ → ℝ → ℂ := fun α u ↦
    m α * ((u : ℂ) ^ α * (u : ℂ) ^ (-s - 1) * (Real.log u : ℂ) ^ (w - 1))
  have hterm_int : ∀ α ∈ m.support, IntegrableOn (term α) (Ioi 1) := fun α hα ↦
    (integrableOn_monomial_integrand hw (hs α hα)).const_mul (m α)
  have hfun : (fun u : ℝ ↦ evalExpPoly m u * (u : ℂ) ^ (-s - 1) * (Real.log u : ℂ) ^ (w - 1)) =
      fun u : ℝ ↦ ∑ α ∈ m.support, term α u := by
    ext u; rw [evalExpPoly_def, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [term]; ring
  refine ⟨by rw [hfun]; exact integrable_finsetSum m.support hterm_int, ?_⟩
  rw [absHurwitzIntegral_def, hfun, integral_finsetSum m.support hterm_int, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [integral_const_mul (m α), mul_left_comm (Complex.Gamma w)⁻¹ (m α), ← mul_assoc,
    mul_assoc (m α), ← absHurwitzIntegral_def, absHurwitzIntegral_monomial hw (hs α hα)]

private lemma hasRhpContinuation_absHurwitzIntegral_evalExpPoly (m : ℂ →₀ ℂ) (w : ℂ) {s : ℂ}
    (hs : ∀ α ∈ m.support, α.re < s.re) :
    Complex.HasRhpContinuation (fun w' ↦ absHurwitzIntegral (evalExpPoly m) w' s) w
      (∑ α ∈ m.support, m α * (s - α) ^ (-w)) :=
  Complex.hasRhpContinuation_of_analyticOnNhd (M := 0) Complex.isRightwardDomain_univ finite_empty
    (by
      rw [Set.sdiff_empty]
      exact analyticOnNhd_finset_sum_cpow_neg_w m.support m (fun α ↦ s - α)
        fun _ hα ↦ sub_ne_zero_of_re_gt (hs _ hα))
    (fun _ hw' ↦ (absHurwitzIntegral_evalExpPoly_aux hw' hs).2.symm) ⟨mem_univ w, notMem_empty w⟩

/-- On the right half-plane `∀ α ∈ m.support, α.re < s.re`, `absHurwitzW (evalExpPoly m) w s`
equals $\sum_{\alpha \in \mathrm{supp}(m)} m(\alpha) (s - \alpha)^{-w}$ for all `w : ℂ`. -/
theorem absHurwitzW_evalExpPoly (m : ℂ →₀ ℂ) (w : ℂ) {s : ℂ}
    (hs : ∀ α ∈ m.support, α.re < s.re) :
    absHurwitzW (evalExpPoly m) w s = ∑ α ∈ m.support, m α * (s - α) ^ (-w) := by
  rw [absHurwitzW_def]
  exact (hasRhpContinuation_absHurwitzIntegral_evalExpPoly m w hs).rhpContinuation_eq

private lemma hasRhpContinuation_absHurwitzW_evalExpPoly (m : ℂ →₀ ℂ) (w : ℂ) {s : ℂ}
    (hs : ∀ α ∈ m.support, s - α ∈ Complex.slitPlane) :
    Complex.HasRhpContinuation (fun s' ↦ absHurwitzW (evalExpPoly m) w s') s
      (∑ α ∈ m.support, m α * (s - α) ^ (-w)) := by
  let U : Set ℂ := {s' : ℂ | ∀ α ∈ m.support, s' - α ∈ Complex.slitPlane}
  have hU : Complex.IsRightwardDomain U := Complex.isRightwardDomain_slitPlane_sub m.support
  have hanal : AnalyticOnNhd ℂ (fun s' : ℂ ↦ ∑ α ∈ m.support, m α * (s' - α) ^ (-w)) (U \ ∅) := by
    rw [Set.sdiff_empty]
    exact DifferentiableOn.analyticOnNhd (fun s' hs' ↦ (DifferentiableAt.fun_sum fun α hα ↦
      ((differentiableAt_id.sub_const α).cpow_const (hs' α hα)).const_mul
        (m α)).differentiableWithinAt) hU.isOpen
  exact Complex.hasRhpContinuation_of_analyticOnNhd (M := ∑ α ∈ m.support, ‖α‖) hU finite_empty
    hanal (fun s' hs' ↦ (absHurwitzW_evalExpPoly m w fun _ hα ↦ expPoly_bound_re_lt hs' hα).symm)
    ⟨hs, notMem_empty s⟩

/-- For any finite complex exponential sum `m : ℂ →₀ ℂ`, `w : ℂ`, and `s : ℂ` in the slit-plane
domain `∀ α ∈ m.support, s - α ∈ Complex.slitPlane`,
$Z_N(w; s) = \sum_{\alpha \in \mathrm{supp}(m)} m(\alpha) (s - \alpha)^{-w}$. -/
theorem absHurwitzZeta_evalExpPoly (m : ℂ →₀ ℂ) (w : ℂ) {s : ℂ}
    (hs : ∀ α ∈ m.support, s - α ∈ Complex.slitPlane) :
    absHurwitzZeta (evalExpPoly m) w s = ∑ α ∈ m.support, m α * (s - α) ^ (-w) := by
  rw [absHurwitzZeta_def]
  exact (hasRhpContinuation_absHurwitzW_evalExpPoly m w hs).rhpContinuation_eq

private lemma hasRhpContinuation_absHurwitzW_evalExpPoly_neg_natCast (m : ℂ →₀ ℂ) (s : ℂ) (k : ℕ) :
    Complex.HasRhpContinuation (fun s' ↦ absHurwitzW (evalExpPoly m) (-(k : ℂ)) s') s
      (∑ α ∈ m.support, m α * (s - α) ^ k) := by
  have hanal : AnalyticOnNhd ℂ (fun s' : ℂ ↦ ∑ α ∈ m.support, m α * (s' - α) ^ k)
      (Set.univ \ ∅) := by
    rw [Set.sdiff_empty]
    exact DifferentiableOn.analyticOnNhd (fun s' _ ↦ (DifferentiableAt.fun_sum fun α _ ↦
      ((differentiableAt_id.sub_const α).pow k).const_mul (m α)).differentiableWithinAt) isOpen_univ
  refine Complex.hasRhpContinuation_of_analyticOnNhd (M := ∑ α ∈ m.support, ‖α‖)
    Complex.isRightwardDomain_univ finite_empty hanal (fun s' hs' ↦ ?_) ⟨mem_univ s, notMem_empty s⟩
  rw [absHurwitzW_evalExpPoly m (-(k : ℂ)) fun _ hα ↦ expPoly_bound_re_lt hs' hα]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [neg_neg, Complex.cpow_natCast]

/-- At any non-positive integer `w = -(k : ℂ)` (`k : ℕ`), `absHurwitzZeta (evalExpPoly m)` extends
globally to the entire polynomial $\sum_{\alpha \in \mathrm{supp}(m)} m(\alpha) (s - \alpha)^k$ for
all `s : ℂ`. -/
theorem absHurwitzZeta_evalExpPoly_neg_natCast (m : ℂ →₀ ℂ) (s : ℂ) (k : ℕ) :
    absHurwitzZeta (evalExpPoly m) (-(k : ℂ)) s = ∑ α ∈ m.support, m α * (s - α) ^ k := by
  rw [absHurwitzZeta_def]
  exact (hasRhpContinuation_absHurwitzW_evalExpPoly_neg_natCast m s k).rhpContinuation_eq

private lemma exp_deriv_absHurwitzZeta_evalExpPoly {m : ℂ →₀ ℂ} {s : ℂ}
    (hs : ∀ α ∈ m.support, s - α ∈ Complex.slitPlane) :
    Complex.exp (deriv (fun w ↦ absHurwitzZeta (evalExpPoly m) w s) 0) =
      ∏ α ∈ m.support, (s - α) ^ (-m α) := by
  rw [show (fun w ↦ absHurwitzZeta (evalExpPoly m) w s) =
      fun w ↦ ∑ α ∈ m.support, m α * (s - α) ^ (-w) from funext fun w ↦
    absHurwitzZeta_evalExpPoly m w hs,
    exp_deriv_finset_sum_cpow_neg_zero m.support m (fun α ↦ s - α)
      (fun α hα ↦ Complex.slitPlane_ne_zero (hs α hα))]

private lemma hasRhpContinuation_absZeta_evalExpPoly (m : ℂ →₀ ℂ) {s : ℂ}
    (hs : ∀ α ∈ m.support, s - α ∈ Complex.slitPlane) :
    Complex.HasRhpContinuation
      (fun s' ↦ Complex.exp (deriv (fun w ↦ absHurwitzZeta (evalExpPoly m) w s') 0)) s
      (∏ α ∈ m.support, (s - α) ^ (-m α)) := by
  let U : Set ℂ := {s' : ℂ | ∀ α ∈ m.support, s' - α ∈ Complex.slitPlane}
  have hU : Complex.IsRightwardDomain U := Complex.isRightwardDomain_slitPlane_sub m.support
  have hanal : AnalyticOnNhd ℂ (fun s' : ℂ ↦ ∏ α ∈ m.support, (s' - α) ^ (-m α)) (U \ ∅) := by
    rw [Set.sdiff_empty]
    exact DifferentiableOn.analyticOnNhd (fun s' hs' ↦ (differentiableAt_finset_prod m.support _
      fun α hα ↦ (differentiableAt_id.sub_const α).cpow_const
        (hs' α hα)).differentiableWithinAt) hU.isOpen
  exact Complex.hasRhpContinuation_of_analyticOnNhd (M := ∑ α ∈ m.support, ‖α‖) hU finite_empty
    hanal (fun s' hs' ↦ (exp_deriv_absHurwitzZeta_evalExpPoly fun _ hα ↦
      sub_mem_slitPlane_of_re_gt (expPoly_bound_re_lt hs' hα)).symm) ⟨hs, notMem_empty s⟩

/-- For any finite complex exponential sum `m : ℂ →₀ ℂ` and `s : ℂ` with
`∀ α ∈ m.support, s - α ∈ Complex.slitPlane`,
$\zeta_N(s) = \prod_{\alpha \in \mathrm{supp}(m)} (s - \alpha)^{-m(\alpha)}$. -/
theorem absZeta_evalExpPoly (m : ℂ →₀ ℂ) {s : ℂ}
    (hs : ∀ α ∈ m.support, s - α ∈ Complex.slitPlane) :
    absZeta (evalExpPoly m) s = ∏ α ∈ m.support, (s - α) ^ (-m α) := by
  rw [absZeta_def]; exact (hasRhpContinuation_absZeta_evalExpPoly m hs).rhpContinuation_eq

/-- Evaluates a finite integer-multiplicity exponential polynomial `m : ℂ →₀ ℤ` at `u ∈ ℝ` via
$N(u) = \sum_{\alpha \in \mathrm{supp}(m)} m(\alpha) u^\alpha$. -/
noncomputable def evalIntExpPoly (m : ℂ →₀ ℤ) (u : ℝ) : ℂ :=
  ∑ α ∈ m.support, (m α : ℂ) * (u : ℂ) ^ α

theorem evalIntExpPoly_def (m : ℂ →₀ ℤ) (u : ℝ) :
    evalIntExpPoly m u = ∑ α ∈ m.support, (m α : ℂ) * (u : ℂ) ^ α := rfl

@[simp, grind =] theorem evalIntExpPoly_zero (u : ℝ) : evalIntExpPoly 0 u = 0 := by
  simp [evalIntExpPoly_def]

@[simp, grind =] theorem evalIntExpPoly_single (α : ℂ) (k : ℤ) (u : ℝ) :
    evalIntExpPoly (Finsupp.single α k) u = (k : ℂ) * (u : ℂ) ^ α := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [evalIntExpPoly_def, Finsupp.support_single α hk, Finset.sum_singleton,
      Finsupp.single_eq_same]

@[simp, grind =] theorem evalIntExpPoly_add (m₁ m₂ : ℂ →₀ ℤ) (u : ℝ) :
    evalIntExpPoly (m₁ + m₂) u = evalIntExpPoly m₁ u + evalIntExpPoly m₂ u := by
  change (m₁ + m₂).sum (fun α k ↦ (k : ℂ) * (u : ℂ) ^ α) =
    m₁.sum (fun α k ↦ (k : ℂ) * (u : ℂ) ^ α) + m₂.sum (fun α k ↦ (k : ℂ) * (u : ℂ) ^ α)
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)

/-- Casting integer multiplicities to `ℂ` identifies `evalIntExpPoly m` with `evalExpPoly`. -/
theorem evalIntExpPoly_eq_evalExpPoly (m : ℂ →₀ ℤ) (u : ℝ) :
    evalIntExpPoly m u = evalExpPoly (m.mapRange (Int.cast : ℤ → ℂ) Int.cast_zero) u := by
  have hsupp : (m.mapRange (Int.cast : ℤ → ℂ) Int.cast_zero).support = m.support :=
    Finsupp.support_mapRange_of_injective Int.cast_zero m Int.cast_injective
  rw [evalIntExpPoly_def, evalExpPoly_def, hsupp]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [Finsupp.mapRange_apply]

private lemma hasRhpContinuation_absZeta_intExpPoly (m : ℂ →₀ ℤ) {s : ℂ}
    (hs : ∀ α ∈ m.support, s ≠ α) :
    Complex.HasRhpContinuation
      (fun s' ↦ Complex.exp (deriv (fun w ↦ absHurwitzZeta (evalIntExpPoly m) w s') 0)) s
      (∏ α ∈ m.support, (s - α) ^ (-m α)) := by
  let mC : ℂ →₀ ℂ := m.mapRange (Int.cast : ℤ → ℂ) Int.cast_zero
  have hsupp : mC.support = m.support :=
    Finsupp.support_mapRange_of_injective Int.cast_zero m Int.cast_injective
  have hanal : AnalyticOnNhd ℂ (fun s' : ℂ ↦ ∏ α ∈ m.support, (s' - α) ^ (-m α))
      (Set.univ \ ↑m.support) := by
    refine DifferentiableOn.analyticOnNhd (fun s' hs' ↦ (differentiableAt_finset_prod m.support _
      fun α hα ↦ ?_).differentiableWithinAt)
      (Complex.isRightwardDomain_univ.isOpen_diff_finite m.support.finite_toSet)
    exact (differentiableAt_id.sub_const α).zpow
      (Or.inl (sub_ne_zero.mpr fun (h : s' = α) ↦ hs'.2 (h ▸ hα)))
  refine Complex.hasRhpContinuation_of_analyticOnNhd (M := ∑ α ∈ m.support, ‖α‖)
    Complex.isRightwardDomain_univ m.support.finite_toSet hanal (fun s' hs' ↦ ?_)
    ⟨mem_univ s, fun h ↦ hs s h rfl⟩
  have hs'_slit : ∀ α ∈ mC.support, s' - α ∈ Complex.slitPlane := fun _ hα ↦
    sub_mem_slitPlane_of_re_gt (expPoly_bound_re_lt (by simpa [hsupp] using hs') hα)
  rw [funext (evalIntExpPoly_eq_evalExpPoly m), exp_deriv_absHurwitzZeta_evalExpPoly hs'_slit,
    hsupp]
  exact Finset.prod_congr rfl fun α _ ↦ by
    rw [show -mC α = ((-m α : ℤ) : ℂ) by simp [mC], Complex.cpow_intCast]

/-- For an integer-multiplicity exponential sum `m : ℂ →₀ ℤ`, the absolute zeta function equals
$\prod_{\alpha \in \mathrm{supp}(m)} (s - \alpha)^{-m(\alpha)}$ on the entire punctured plane
$\mathbb{C} \setminus \mathrm{supp}(m)$, with no branch-cut restriction. -/
theorem absZeta_intExpPoly (m : ℂ →₀ ℤ) {s : ℂ} (hs : ∀ α ∈ m.support, s ≠ α) :
    absZeta (evalIntExpPoly m) s = ∏ α ∈ m.support, (s - α) ^ (-m α) := by
  rw [absZeta_def]; exact (hasRhpContinuation_absZeta_intExpPoly m hs).rhpContinuation_eq

private lemma evalExpPoly_single_one (α : ℂ) :
    evalExpPoly (Finsupp.single α 1) = fun u : ℝ ↦ (u : ℂ) ^ α :=
  funext fun u ↦ by rw [evalExpPoly_single, one_mul]

/-- For `α.re < s.re` and every `w : ℂ`, `absHurwitzW` of the monomial $u \mapsto u^\alpha$ equals
$(s - \alpha)^{-w}$. -/
theorem absHurwitzW_monomial {α w s : ℂ} (hs : α.re < s.re) :
    absHurwitzW (fun u : ℝ ↦ (u : ℂ) ^ α) w s = (s - α) ^ (-w) := by
  rw [← evalExpPoly_single_one α, absHurwitzW_evalExpPoly _ w
    (by simpa [Finsupp.support_single α one_ne_zero] using hs),
    Finsupp.support_single α one_ne_zero, Finset.sum_singleton, Finsupp.single_eq_same, one_mul]

/-- For every `α w s : ℂ` with `s - α ∈ Complex.slitPlane`, the absolute Hurwitz zeta function of
$u \mapsto u^\alpha$ is $(s - \alpha)^{-w}$. -/
theorem absHurwitzZeta_monomial {α w s : ℂ} (hs : s - α ∈ Complex.slitPlane) :
    absHurwitzZeta (fun u : ℝ ↦ (u : ℂ) ^ α) w s = (s - α) ^ (-w) := by
  rw [← evalExpPoly_single_one α, absHurwitzZeta_evalExpPoly _ w
    (by simpa [Finsupp.support_single α one_ne_zero] using hs),
    Finsupp.support_single α one_ne_zero, Finset.sum_singleton, Finsupp.single_eq_same, one_mul]

/-- At any non-positive integer `w = -(k : ℂ)` (`k : ℕ`), the absolute Hurwitz zeta function of
$u \mapsto u^\alpha$ extends globally to the entire polynomial $(s - \alpha)^k$ for all
`s : ℂ`. -/
theorem absHurwitzZeta_monomial_neg_natCast (α s : ℂ) (k : ℕ) :
    absHurwitzZeta (fun u : ℝ ↦ (u : ℂ) ^ α) (-(k : ℂ)) s = (s - α) ^ k := by
  rw [← evalExpPoly_single_one α, absHurwitzZeta_evalExpPoly_neg_natCast,
    Finsupp.support_single α one_ne_zero, Finset.sum_singleton, Finsupp.single_eq_same, one_mul]

/-- For every `α s : ℂ` with `s ≠ α`, the absolute zeta function of $u \mapsto u^\alpha$ equals
$1 / (s - \alpha)$. -/
theorem absZeta_monomial {α s : ℂ} (hs : s ≠ α) :
    absZeta (fun u : ℝ ↦ (u : ℂ) ^ α) s = 1 / (s - α) := by
  have heq : (fun u : ℝ ↦ (u : ℂ) ^ α) = evalIntExpPoly (Finsupp.single α 1) :=
    funext fun u ↦ by rw [evalIntExpPoly_single, Int.cast_one, one_mul]
  rw [heq, absZeta_intExpPoly _ (by simpa [Finsupp.support_single α one_ne_zero] using hs),
    Finsupp.support_single α one_ne_zero, Finset.prod_singleton, Finsupp.single_eq_same,
    zpow_neg_one, ← one_div]

/-! ### 3. Examples: $\mathrm{Spec}\,\mathbb{F}_1$ and $\mathbb{SL}(2)$ -/

/-- For $X = \mathrm{Spec}\,\mathbb{F}_1$, $Z_X(w; s) = s^{-w}$ on `Complex.slitPlane`. -/
theorem schemeAbsHurwitzZeta_specF1 (w : ℂ) {s : ℂ} (hs : s ∈ Complex.slitPlane) :
    schemeAbsHurwitzZeta SpecF1 w s = s ^ (-w) := by
  rw [schemeAbsHurwitzZeta_def, absHurwitzZeta_eq_of_eqOn (N₂ := fun u : ℝ ↦ (u : ℂ) ^ (0 : ℂ))
    (fun _ _ ↦ by simp [countingFunction_specF1]),
    absHurwitzZeta_monomial (by simpa using hs), sub_zero]

/-- For $X = \mathrm{Spec}\,\mathbb{F}_1$, $\zeta_X(s) = 1 / s$ for all $s \neq 0$. -/
theorem schemeAbsZeta_specF1 {s : ℂ} (hs : s ≠ 0) :
    schemeAbsZeta SpecF1 s = 1 / s := by
  rw [schemeAbsZeta_def, absZeta_eq_of_eqOn (N₂ := fun u : ℝ ↦ (u : ℂ) ^ (0 : ℂ))
    (fun _ _ ↦ by simp [countingFunction_specF1]), absZeta_monomial hs, sub_zero]

private lemma support_single_add_single {R : Type*} [AddCommMonoid R] {a b : ℂ} {x y : R}
    (hab : a ≠ b) (hx : x ≠ 0) (hy : y ≠ 0) :
    (Finsupp.single a x + Finsupp.single b y).support = {a, b} := by
  have hdisj : Disjoint (Finsupp.single a x).support (Finsupp.single b y).support := by
    rw [Finsupp.support_single a hx, Finsupp.support_single b hy]; simpa using hab
  rw [Finsupp.support_add_eq hdisj, Finsupp.support_single a hx, Finsupp.support_single b hy]; rfl

/-- For $X = \mathbb{SL}(2)$ and $s - 3 \in \mathbb{C} \setminus (-\infty, 0]$,
$Z_{\mathbb{SL}(2)}(w; s) = (s - 3)^{-w} - (s - 1)^{-w}$. -/
theorem schemeAbsHurwitzZeta_sl2 (w : ℂ) {s : ℂ} (hs : s - 3 ∈ Complex.slitPlane) :
    schemeAbsHurwitzZeta (Matrix.SpecialLinearGroup (Fin 2)) w s =
      (s - 3) ^ (-w) - (s - 1) ^ (-w) := by
  let m : ℂ →₀ ℂ := Finsupp.single 3 1 + Finsupp.single 1 (-1)
  have hsupp : m.support = {3, 1} :=
    support_single_add_single (by norm_num) (by norm_num) (by norm_num)
  have hcongr : Set.EqOn (countingFunction (Matrix.SpecialLinearGroup (Fin 2)))
      (evalExpPoly m) (Ioi 1) := fun u _ ↦ by
    rw [countingFunction_specialLinearGroup_two, evalExpPoly_add, evalExpPoly_single,
      evalExpPoly_single]; norm_num; ring
  have hs1 : s - 1 ∈ Complex.slitPlane := by
    have hmem : s - 3 ∈ {z : ℂ | ∀ β ∈ ({0} : Finset ℂ), z - β ∈ Complex.slitPlane} := by
      simpa using hs
    rw [show s - 1 = (s - 3) + ((2 : ℝ) : ℂ) by simp only [Complex.ofReal_ofNat]; ring]
    simpa using (Complex.isRightwardDomain_slitPlane_sub ({0} : Finset ℂ)).add_ofReal_mem hmem
      (by norm_num : (0 : ℝ) ≤ 2)
  have hslit : ∀ α ∈ m.support, s - α ∈ Complex.slitPlane := fun α hα ↦ by
    rw [hsupp] at hα; simp only [Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl <;> assumption
  rw [schemeAbsHurwitzZeta_def, absHurwitzZeta_eq_of_eqOn hcongr,
    absHurwitzZeta_evalExpPoly m w hslit, hsupp, Finset.sum_pair (by norm_num : (3 : ℂ) ≠ 1)]
  simp only [m, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by norm_num : (3 : ℂ) ≠ 1),
    Finsupp.single_eq_of_ne (by norm_num : (1 : ℂ) ≠ 3)]; ring

/-- At $(w, s) = (1, 5)$, $Z_{\mathbb{SL}(2)}(1; 5) = 1 / 4 \neq (5 - 3)^{-1} (5 - 1)^{-1}$. -/
theorem schemeAbsHurwitzZeta_sl2_ne_mul :
    schemeAbsHurwitzZeta (Matrix.SpecialLinearGroup (Fin 2)) 1 5 = 1 / 4 ∧
      schemeAbsHurwitzZeta (Matrix.SpecialLinearGroup (Fin 2)) 1 5 ≠
        (5 - 3 : ℂ) ^ (-(1 : ℂ)) * (5 - 1 : ℂ) ^ (-(1 : ℂ)) := by
  have hs : (5 : ℂ) - 3 ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num))
  have hval : schemeAbsHurwitzZeta (Matrix.SpecialLinearGroup (Fin 2)) 1 5 = 1 / 4 := by
    rw [schemeAbsHurwitzZeta_sl2 1 hs]; norm_num [Complex.cpow_neg_one]
  exact ⟨hval, by rw [hval]; norm_num [Complex.cpow_neg_one]⟩

private noncomputable def sl2IntExpPoly : ℂ →₀ ℤ := Finsupp.single 3 1 + Finsupp.single 1 (-1)

private lemma sl2IntExpPoly_support : sl2IntExpPoly.support = {3, 1} :=
  support_single_add_single (by norm_num) (by norm_num) (by norm_num)

private lemma eqOn_evalIntExpPoly_sl2 :
    Set.EqOn (evalIntExpPoly sl2IntExpPoly)
      (countingFunction (Matrix.SpecialLinearGroup (Fin 2))) (Ioi 1) := fun _ _ ↦ by
  rw [sl2IntExpPoly, countingFunction_specialLinearGroup_two, evalIntExpPoly_add,
    evalIntExpPoly_single, evalIntExpPoly_single]; norm_num; ring

/-- For $X = \mathbb{SL}(2)$ and all $s \in \mathbb{C} \setminus \{1, 3\}$,
$\zeta_{\mathbb{SL}(2)}(s) = (s - 1) / (s - 3)$. -/
theorem schemeAbsZeta_sl2 {s : ℂ} (hs3 : s ≠ 3) (hs1 : s ≠ 1) :
    schemeAbsZeta (Matrix.SpecialLinearGroup (Fin 2)) s = (s - 1) / (s - 3) := by
  have hne : ∀ α ∈ sl2IntExpPoly.support, s ≠ α := fun α hα ↦ by
    rw [sl2IntExpPoly_support] at hα; simp only [Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl <;> assumption
  rw [schemeAbsZeta_def, absZeta_eq_of_eqOn eqOn_evalIntExpPoly_sl2.symm,
    absZeta_intExpPoly _ hne, sl2IntExpPoly_support, Finset.prod_pair (by norm_num : (3 : ℂ) ≠ 1)]
  simp only [sl2IntExpPoly, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by norm_num : (3 : ℂ) ≠ 1),
    Finsupp.single_eq_of_ne (by norm_num : (1 : ℂ) ≠ 3)]; norm_num [div_eq_mul_inv, mul_comm]

/-! ### 4. Theorem B(1): direct sum functoriality and admissibility -/

private lemma countingDirectSum_integrand (N₁ N₂ : ℝ → ℂ) (w s : ℂ) :
    (fun u : ℝ ↦ Papers.arxiv_1304_2472.countingDirectSum N₁ N₂ u * (u : ℂ) ^ (-s - 1) *
        (Real.log u : ℂ) ^ (w - 1)) =
      fun u : ℝ ↦ (N₁ u * (u : ℂ) ^ (-s - 1) * (Real.log u : ℂ) ^ (w - 1)) +
        (N₂ u * (u : ℂ) ^ (-s - 1) * (Real.log u : ℂ) ^ (w - 1)) := by
  ext u; simp only [countingDirectSum_apply]; ring

/-- Additivity of `absHurwitzIntegral` under `countingDirectSum` on the common integrability
domain. -/
theorem absHurwitzIntegral_countingDirectSum {N₁ N₂ : ℝ → ℂ} {w s : ℂ}
    (h₁ : IntegrableOn
      (fun u : ℝ ↦ N₁ u * (u : ℂ) ^ (-s - 1) * (Real.log u : ℂ) ^ (w - 1)) (Ioi 1))
    (h₂ : IntegrableOn
      (fun u : ℝ ↦ N₂ u * (u : ℂ) ^ (-s - 1) * (Real.log u : ℂ) ^ (w - 1)) (Ioi 1)) :
    absHurwitzIntegral (countingDirectSum N₁ N₂) w s =
      absHurwitzIntegral N₁ w s + absHurwitzIntegral N₂ w s := by
  rw [absHurwitzIntegral_def, countingDirectSum_integrand, integral_add h₁ h₂, mul_add,
    absHurwitzIntegral_def, absHurwitzIntegral_def]

/-- Pointwise analytic-continuation admissibility for $Z_N(w; s)$ at `(w, s)`: on some right
half-plane `M_s < s'.re`, the defining integral is integrable on right half-planes in `w'` and
continues analytically in `w'` to `w`, and `absHurwitzW N w ·` continues analytically in `s'` to
`s`. -/
def HasAbsHurwitzAt (N : ℝ → ℂ) (w s : ℂ) : Prop :=
  (∃ M_s : ℝ, ∀ s' : ℂ, M_s < s'.re →
    (∃ M_w : ℝ, ∀ w' : ℂ, M_w < w'.re →
      IntegrableOn (fun u : ℝ ↦ N u * (u : ℂ) ^ (-s' - 1) * (Real.log u : ℂ) ^ (w' - 1)) (Ioi 1)) ∧
    ∃ v : ℂ, Complex.HasRhpContinuation (fun w' ↦ absHurwitzIntegral N w' s') w v) ∧
  ∃ z : ℂ, Complex.HasRhpContinuation (fun s' ↦ absHurwitzW N w s') s z

theorem hasAbsHurwitzAt_def (N : ℝ → ℂ) (w s : ℂ) :
    HasAbsHurwitzAt N w s ↔
      (∃ M_s : ℝ, ∀ s' : ℂ, M_s < s'.re →
        (∃ M_w : ℝ, ∀ w' : ℂ, M_w < w'.re → IntegrableOn
          (fun u : ℝ ↦ N u * (u : ℂ) ^ (-s' - 1) * (Real.log u : ℂ) ^ (w' - 1)) (Ioi 1)) ∧
        ∃ v : ℂ, Complex.HasRhpContinuation (fun w' ↦ absHurwitzIntegral N w' s') w v) ∧
      ∃ z : ℂ, Complex.HasRhpContinuation (fun s' ↦ absHurwitzW N w s') s z := Iff.rfl

/-- `HasAbsHurwitzAt` transfers along counting functions agreeing on `(1, ∞)`. -/
theorem HasAbsHurwitzAt.congr_eqOn {N₁ N₂ : ℝ → ℂ} {w s : ℂ}
    (h : HasAbsHurwitzAt N₁ w s) (hN : Set.EqOn N₁ N₂ (Ioi 1)) :
    HasAbsHurwitzAt N₂ w s := by
  obtain ⟨⟨M_s, hM_s⟩, z, hz⟩ := h
  refine ⟨⟨M_s, fun s' hs' ↦ ?_⟩, z, by rwa [← absHurwitzW_eq_of_eqOn hN]⟩
  obtain ⟨⟨M_w, hM_w⟩, v, hv⟩ := hM_s s' hs'
  refine ⟨⟨M_w, fun w' hw' ↦ (hM_w w' hw').congr_fun
    (fun u hu ↦ by simp only [hN hu]) measurableSet_Ioi⟩, v, ?_⟩
  rwa [← absHurwitzIntegral_eq_of_eqOn hN]

private lemma hasRhpContinuation_absHurwitzIntegral_countingDirectSum {N₁ N₂ : ℝ → ℂ}
    {w s' v₁ v₂ : ℂ} {Mw₁ Mw₂ : ℝ}
    (hInt₁ : ∀ w' : ℂ, Mw₁ < w'.re →
      IntegrableOn (fun u : ℝ ↦ N₁ u * (u : ℂ) ^ (-s' - 1) * (Real.log u : ℂ) ^ (w' - 1)) (Ioi 1))
    (hInt₂ : ∀ w' : ℂ, Mw₂ < w'.re →
      IntegrableOn (fun u : ℝ ↦ N₂ u * (u : ℂ) ^ (-s' - 1) * (Real.log u : ℂ) ^ (w' - 1)) (Ioi 1))
    (hv₁ : Complex.HasRhpContinuation (fun w' ↦ absHurwitzIntegral N₁ w' s') w v₁)
    (hv₂ : Complex.HasRhpContinuation (fun w' ↦ absHurwitzIntegral N₂ w' s') w v₂) :
    Complex.HasRhpContinuation
        (fun w' ↦ absHurwitzIntegral (countingDirectSum N₁ N₂) w' s') w (v₁ + v₂) ∧
      absHurwitzW (countingDirectSum N₁ N₂) w s' = absHurwitzW N₁ w s' + absHurwitzW N₂ w s' := by
  have hsum := (hv₁.add hv₂).congr_re_gt (M := max Mw₁ Mw₂) fun w' hw' ↦
    (absHurwitzIntegral_countingDirectSum
      (hInt₁ w' (max_lt_iff.mp hw').1) (hInt₂ w' (max_lt_iff.mp hw').2)).symm
  refine ⟨hsum, ?_⟩
  rw [absHurwitzW_def, absHurwitzW_def, absHurwitzW_def, hsum.rhpContinuation_eq,
    hv₁.rhpContinuation_eq, hv₂.rhpContinuation_eq]

private lemma countingDirectSum_hurwitz_step {N₁ N₂ : ℝ → ℂ} {w s : ℂ}
    (h₁ : HasAbsHurwitzAt N₁ w s) (h₂ : HasAbsHurwitzAt N₂ w s) :
    HasAbsHurwitzAt (countingDirectSum N₁ N₂) w s ∧
      absHurwitzZeta (countingDirectSum N₁ N₂) w s =
        absHurwitzZeta N₁ w s + absHurwitzZeta N₂ w s := by
  obtain ⟨⟨M₁, hM₁⟩, z₁, hz₁⟩ := h₁
  obtain ⟨⟨M₂, hM₂⟩, z₂, hz₂⟩ := h₂
  have hW_eq : ∀ s' : ℂ, max M₁ M₂ < s'.re →
      absHurwitzW (countingDirectSum N₁ N₂) w s' = absHurwitzW N₁ w s' + absHurwitzW N₂ w s' := by
    intro s' hs'
    obtain ⟨⟨Mw₁, hInt₁⟩, v₁, hv₁⟩ := hM₁ s' (max_lt_iff.mp hs').1
    obtain ⟨⟨Mw₂, hInt₂⟩, v₂, hv₂⟩ := hM₂ s' (max_lt_iff.mp hs').2
    exact (hasRhpContinuation_absHurwitzIntegral_countingDirectSum hInt₁ hInt₂ hv₁ hv₂).2
  have hcont_s := (hz₁.add hz₂).congr_re_gt (M := max M₁ M₂) fun s' hs' ↦ (hW_eq s' hs').symm
  refine ⟨⟨⟨max M₁ M₂, fun s' hs' ↦ ?_⟩, z₁ + z₂, hcont_s⟩, ?_⟩
  · obtain ⟨⟨Mw₁, hInt₁⟩, v₁, hv₁⟩ := hM₁ s' (max_lt_iff.mp hs').1
    obtain ⟨⟨Mw₂, hInt₂⟩, v₂, hv₂⟩ := hM₂ s' (max_lt_iff.mp hs').2
    refine ⟨⟨max Mw₁ Mw₂, fun w' hw' ↦ ?_⟩, v₁ + v₂,
      (hasRhpContinuation_absHurwitzIntegral_countingDirectSum hInt₁ hInt₂ hv₁ hv₂).1⟩
    rw [countingDirectSum_integrand]
    exact (hInt₁ w' (max_lt_iff.mp hw').1).add (hInt₂ w' (max_lt_iff.mp hw').2)
  · rw [absHurwitzZeta_def, absHurwitzZeta_def, absHurwitzZeta_def, hcont_s.rhpContinuation_eq,
      hz₁.rhpContinuation_eq, hz₂.rhpContinuation_eq]

/-- `HasAbsHurwitzAt` is closed under `countingDirectSum`. -/
theorem HasAbsHurwitzAt.countingDirectSum {N₁ N₂ : ℝ → ℂ} {w s : ℂ}
    (h₁ : HasAbsHurwitzAt N₁ w s) (h₂ : HasAbsHurwitzAt N₂ w s) :
    HasAbsHurwitzAt (Papers.arxiv_1304_2472.countingDirectSum N₁ N₂) w s :=
  (countingDirectSum_hurwitz_step h₁ h₂).1

/-- Additivity of the absolute Hurwitz zeta function under direct sum at any `(w, s)` where both
summands satisfy `HasAbsHurwitzAt`: $Z_{N_1 \oplus N_2}(w; s) = Z_{N_1}(w; s) + Z_{N_2}(w; s)$. -/
theorem absHurwitzZeta_countingDirectSum {N₁ N₂ : ℝ → ℂ} {w s : ℂ}
    (h₁ : HasAbsHurwitzAt N₁ w s) (h₂ : HasAbsHurwitzAt N₂ w s) :
    absHurwitzZeta (countingDirectSum N₁ N₂) w s =
      absHurwitzZeta N₁ w s + absHurwitzZeta N₂ w s :=
  (countingDirectSum_hurwitz_step h₁ h₂).2

/-- Pointwise analytic-continuation admissibility for $\zeta_N(s)$ at `s`: on some right half-plane
`M_s < s'.re` and open neighborhood `V` of `w = 0`, the defining integral is integrable on right
half-planes in `w'`, continues analytically in `w'` to every `w' ∈ V` with `absHurwitzW N w' ·`
analytic on `{s' : ℂ | M_s < s'.re}`, and `s' ↦ exp (deriv (absHurwitzZeta N · s') 0)` continues
analytically in `s'` to `s`. -/
def HasAbsZetaAt (N : ℝ → ℂ) (s : ℂ) : Prop :=
  (∃ (M_s : ℝ) (V : Set ℂ), IsOpen V ∧ (0 : ℂ) ∈ V ∧
    (∀ s' : ℂ, M_s < s'.re → ∃ M_w : ℝ, ∀ w' : ℂ, M_w < w'.re →
      IntegrableOn (fun u : ℝ ↦ N u * (u : ℂ) ^ (-s' - 1) * (Real.log u : ℂ) ^ (w' - 1)) (Ioi 1)) ∧
    (∀ w' ∈ V,
      (∀ s' : ℂ, M_s < s'.re →
        ∃ v : ℂ, Complex.HasRhpContinuation (fun u ↦ absHurwitzIntegral N u s') w' v) ∧
      AnalyticOnNhd ℂ (fun s' ↦ absHurwitzW N w' s') {s' : ℂ | M_s < s'.re})) ∧
  ∃ ζ : ℂ, Complex.HasRhpContinuation
    (fun s' ↦ Complex.exp (deriv (fun w ↦ absHurwitzZeta N w s') 0)) s ζ

theorem hasAbsZetaAt_def (N : ℝ → ℂ) (s : ℂ) :
    HasAbsZetaAt N s ↔
      (∃ (M_s : ℝ) (V : Set ℂ), IsOpen V ∧ (0 : ℂ) ∈ V ∧
        (∀ s' : ℂ, M_s < s'.re → ∃ M_w : ℝ, ∀ w' : ℂ, M_w < w'.re → IntegrableOn
          (fun u : ℝ ↦ N u * (u : ℂ) ^ (-s' - 1) * (Real.log u : ℂ) ^ (w' - 1)) (Ioi 1)) ∧
        (∀ w' ∈ V,
          (∀ s' : ℂ, M_s < s'.re →
            ∃ v : ℂ, Complex.HasRhpContinuation (fun u ↦ absHurwitzIntegral N u s') w' v) ∧
          AnalyticOnNhd ℂ (fun s' ↦ absHurwitzW N w' s') {s' : ℂ | M_s < s'.re})) ∧
      ∃ ζ : ℂ, Complex.HasRhpContinuation
        (fun s' ↦ Complex.exp (deriv (fun w ↦ absHurwitzZeta N w s') 0)) s ζ := Iff.rfl

/-- `HasAbsZetaAt` transfers along counting functions agreeing on `(1, ∞)`. -/
theorem HasAbsZetaAt.congr_eqOn {N₁ N₂ : ℝ → ℂ} {s : ℂ}
    (h : HasAbsZetaAt N₁ s) (hN : Set.EqOn N₁ N₂ (Ioi 1)) :
    HasAbsZetaAt N₂ s := by
  obtain ⟨⟨M_s, V, hV_open, h0V, hInt, hV⟩, ζ, hζ⟩ := h
  refine ⟨⟨M_s, V, hV_open, h0V, fun s' hs' ↦ ?_, fun w' hw' ↦ ?_⟩, ζ,
    by rwa [← absHurwitzZeta_eq_of_eqOn hN]⟩
  · obtain ⟨M_w, hM_w⟩ := hInt s' hs'
    exact ⟨M_w, fun w' hw' ↦ (hM_w w' hw').congr_fun
      (fun u hu ↦ by simp only [hN hu]) measurableSet_Ioi⟩
  · rw [← absHurwitzIntegral_eq_of_eqOn hN, ← absHurwitzW_eq_of_eqOn hN]; exact hV w' hw'

private lemma deriv_absHurwitzZeta_zero_eq_deriv_absHurwitzW {N : ℝ → ℂ} {M_s : ℝ} {V : Set ℂ}
    (hV_open : IsOpen V) (h0V : (0 : ℂ) ∈ V)
    (hanal : ∀ w' ∈ V, AnalyticOnNhd ℂ (fun s' ↦ absHurwitzW N w' s') {s' : ℂ | M_s < s'.re})
    {s' : ℂ} (hs' : M_s < s'.re) :
    deriv (fun w ↦ absHurwitzZeta N w s') 0 = deriv (fun w ↦ absHurwitzW N w s') 0 := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [hV_open.mem_nhds h0V] with w' hw'
  rw [absHurwitzZeta_def]
  exact Complex.rhpContinuation_eq_self_of_analyticOnNhd (Complex.isRightwardDomain_re_gt M_s)
    finite_empty (by rw [Set.sdiff_empty]; exact hanal w' hw') ⟨hs', notMem_empty s'⟩

private lemma countingDirectSum_zeta_step {N₁ N₂ : ℝ → ℂ} {s : ℂ}
    (h₁ : HasAbsZetaAt N₁ s) (h₂ : HasAbsZetaAt N₂ s) :
    HasAbsZetaAt (countingDirectSum N₁ N₂) s ∧
      absZeta (countingDirectSum N₁ N₂) s = absZeta N₁ s * absZeta N₂ s := by
  obtain ⟨⟨M₁, V₁, hV₁_open, h0₁, hInt₁, hV₁⟩, ζ₁, hζ₁⟩ := h₁
  obtain ⟨⟨M₂, V₂, hV₂_open, h0₂, hInt₂, hV₂⟩, ζ₂, hζ₂⟩ := h₂
  have hV_open : IsOpen (V₁ ∩ V₂) := hV₁_open.inter hV₂_open
  have h0V : (0 : ℂ) ∈ V₁ ∩ V₂ := ⟨h0₁, h0₂⟩
  have hV_step : ∀ w' ∈ V₁ ∩ V₂, ∀ s' : ℂ, max M₁ M₂ < s'.re →
      (∃ v : ℂ, Complex.HasRhpContinuation
        (fun u ↦ absHurwitzIntegral (countingDirectSum N₁ N₂) u s') w' v) ∧
      absHurwitzW (countingDirectSum N₁ N₂) w' s' =
        absHurwitzW N₁ w' s' + absHurwitzW N₂ w' s' := by
    intro w' hw' s' hs'
    obtain ⟨Mw₁, hMw₁⟩ := hInt₁ s' (max_lt_iff.mp hs').1
    obtain ⟨Mw₂, hMw₂⟩ := hInt₂ s' (max_lt_iff.mp hs').2
    obtain ⟨v₁, hv₁⟩ := (hV₁ w' hw'.1).1 s' (max_lt_iff.mp hs').1
    obtain ⟨v₂, hv₂⟩ := (hV₂ w' hw'.2).1 s' (max_lt_iff.mp hs').2
    obtain ⟨hcont, hw_eq⟩ :=
      hasRhpContinuation_absHurwitzIntegral_countingDirectSum hMw₁ hMw₂ hv₁ hv₂
    exact ⟨⟨v₁ + v₂, hcont⟩, hw_eq⟩
  have hsub₁ : {s' : ℂ | max M₁ M₂ < s'.re} ⊆ {s' : ℂ | M₁ < s'.re} :=
    fun _ hs' ↦ lt_of_le_of_lt (le_max_left M₁ M₂) hs'
  have hsub₂ : {s' : ℂ | max M₁ M₂ < s'.re} ⊆ {s' : ℂ | M₂ < s'.re} :=
    fun _ hs' ↦ lt_of_le_of_lt (le_max_right M₁ M₂) hs'
  have hanal_sum : ∀ w' ∈ V₁ ∩ V₂, AnalyticOnNhd ℂ
      (fun s' ↦ absHurwitzW (countingDirectSum N₁ N₂) w' s') {s' : ℂ | max M₁ M₂ < s'.re} :=
    fun w' hw' ↦ (((hV₁ w' hw'.1).2.mono hsub₁).add ((hV₂ w' hw'.2).2.mono hsub₂)).congr
      (Complex.isRightwardDomain_re_gt (max M₁ M₂)).isOpen
      fun s' hs' ↦ (hV_step w' hw' s' hs').2.symm
  have hcont_zeta : Complex.HasRhpContinuation
      (fun s' ↦ Complex.exp (deriv (fun w ↦ absHurwitzZeta (countingDirectSum N₁ N₂) w s') 0))
      s (ζ₁ * ζ₂) := (hζ₁.mul hζ₂).congr_re_gt (M := max M₁ M₂) fun s' hs' ↦ by
    obtain ⟨v₁, hv₁⟩ := (hV₁ 0 h0₁).1 s' (max_lt_iff.mp hs').1
    obtain ⟨v₂, hv₂⟩ := (hV₂ 0 h0₂).1 s' (max_lt_iff.mp hs').2
    have hd₁ : DifferentiableAt ℂ (fun w ↦ absHurwitzW N₁ w s') 0 := hv₁.differentiableAt
    have hd₂ : DifferentiableAt ℂ (fun w ↦ absHurwitzW N₂ w s') 0 := hv₂.differentiableAt
    have hev_sum : (fun w ↦ absHurwitzW (countingDirectSum N₁ N₂) w s') =ᶠ[𝓝 0]
        fun w ↦ absHurwitzW N₁ w s' + absHurwitzW N₂ w s' :=
      eventuallyEq_of_mem (hV_open.mem_nhds h0V) fun w' hw' ↦ (hV_step w' hw' s' hs').2
    rw [deriv_absHurwitzZeta_zero_eq_deriv_absHurwitzW hV_open h0V hanal_sum hs',
      deriv_absHurwitzZeta_zero_eq_deriv_absHurwitzW hV₁_open h0₁ (fun w' hw' ↦ (hV₁ w' hw').2)
        (max_lt_iff.mp hs').1,
      deriv_absHurwitzZeta_zero_eq_deriv_absHurwitzW hV₂_open h0₂ (fun w' hw' ↦ (hV₂ w' hw').2)
        (max_lt_iff.mp hs').2,
      hev_sum.deriv_eq, deriv_fun_add hd₁ hd₂, Complex.exp_add]
  refine ⟨⟨⟨max M₁ M₂, V₁ ∩ V₂, hV_open, h0V, fun s' hs' ↦ ?_, fun w' hw' ↦
    ⟨fun s' hs' ↦ (hV_step w' hw' s' hs').1, hanal_sum w' hw'⟩⟩, ζ₁ * ζ₂, hcont_zeta⟩, ?_⟩
  · obtain ⟨Mw₁, hMw₁⟩ := hInt₁ s' (max_lt_iff.mp hs').1
    obtain ⟨Mw₂, hMw₂⟩ := hInt₂ s' (max_lt_iff.mp hs').2
    exact ⟨max Mw₁ Mw₂, fun w' hw' ↦ by
      rw [countingDirectSum_integrand]
      exact (hMw₁ w' (max_lt_iff.mp hw').1).add (hMw₂ w' (max_lt_iff.mp hw').2)⟩
  · rw [absZeta_def, absZeta_def, absZeta_def, hcont_zeta.rhpContinuation_eq,
      hζ₁.rhpContinuation_eq, hζ₂.rhpContinuation_eq]

/-- `HasAbsZetaAt` is closed under `countingDirectSum`. -/
theorem HasAbsZetaAt.countingDirectSum {N₁ N₂ : ℝ → ℂ} {s : ℂ}
    (h₁ : HasAbsZetaAt N₁ s) (h₂ : HasAbsZetaAt N₂ s) :
    HasAbsZetaAt (Papers.arxiv_1304_2472.countingDirectSum N₁ N₂) s :=
  (countingDirectSum_zeta_step h₁ h₂).1

/-- Multiplicativity of the absolute zeta function under direct sum at any `s` where both summands
satisfy `HasAbsZetaAt`: $\zeta_{N_1 \oplus N_2}(s) = \zeta_{N_1}(s) \zeta_{N_2}(s)$. -/
theorem absZeta_countingDirectSum {N₁ N₂ : ℝ → ℂ} {s : ℂ}
    (h₁ : HasAbsZetaAt N₁ s) (h₂ : HasAbsZetaAt N₂ s) :
    absZeta (countingDirectSum N₁ N₂) s = absZeta N₁ s * absZeta N₂ s :=
  (countingDirectSum_zeta_step h₁ h₂).2

private lemma exists_slitPlane_for_expPoly (m : ℂ →₀ ℂ) :
    ∃ s₀ : ℂ, ∀ α ∈ m.support, s₀ - α ∈ Complex.slitPlane :=
  ⟨(((∑ α ∈ m.support, ‖α‖) + 1 : ℝ) : ℂ), fun _ hα ↦
    sub_mem_slitPlane_of_re_gt (expPoly_bound_re_lt (by simp) hα)⟩

/-- Every finite complex exponential sum `evalExpPoly m` satisfies `HasAbsHurwitzAt` at any
`(w, s)` with `∀ α ∈ m.support, s - α ∈ Complex.slitPlane`. -/
theorem hasAbsHurwitzAt_evalExpPoly (m : ℂ →₀ ℂ) (w : ℂ) {s : ℂ}
    (hs : ∀ α ∈ m.support, s - α ∈ Complex.slitPlane) :
    HasAbsHurwitzAt (evalExpPoly m) w s := by
  refine ⟨⟨∑ α ∈ m.support, ‖α‖, fun s' hs' ↦ ?_⟩, _,
    hasRhpContinuation_absHurwitzW_evalExpPoly m w hs⟩
  have hs'_re : ∀ α ∈ m.support, α.re < s'.re := fun _ hα ↦ expPoly_bound_re_lt hs' hα
  exact ⟨⟨0, fun _ hw' ↦ (absHurwitzIntegral_evalExpPoly_aux hw' hs'_re).1⟩, _,
    hasRhpContinuation_absHurwitzIntegral_evalExpPoly m w hs'_re⟩

/-- At any non-positive integer `w = -(k : ℂ)` (`k : ℕ`), `evalExpPoly m` satisfies
`HasAbsHurwitzAt` at every `s : ℂ`. -/
theorem hasAbsHurwitzAt_evalExpPoly_neg_natCast (m : ℂ →₀ ℂ) (s : ℂ) (k : ℕ) :
    HasAbsHurwitzAt (evalExpPoly m) (-(k : ℂ)) s := by
  obtain ⟨s₀, hs₀⟩ := exists_slitPlane_for_expPoly m
  exact ⟨(hasAbsHurwitzAt_evalExpPoly m (-(k : ℂ)) hs₀).1, _,
    hasRhpContinuation_absHurwitzW_evalExpPoly_neg_natCast m s k⟩

/-- Every finite complex exponential sum `evalExpPoly m` satisfies `HasAbsZetaAt` on the slit-plane
locus `∀ α ∈ m.support, s - α ∈ Complex.slitPlane`. -/
theorem hasAbsZetaAt_evalExpPoly (m : ℂ →₀ ℂ) {s : ℂ}
    (hs : ∀ α ∈ m.support, s - α ∈ Complex.slitPlane) :
    HasAbsZetaAt (evalExpPoly m) s := by
  let M_s : ℝ := ∑ α ∈ m.support, ‖α‖
  refine ⟨⟨M_s, Set.univ, isOpen_univ, mem_univ 0,
    fun s' hs' ↦ ⟨0, fun _ hw' ↦
      (absHurwitzIntegral_evalExpPoly_aux hw' fun _ hα ↦ expPoly_bound_re_lt hs' hα).1⟩,
    fun w' _ ↦ ⟨fun s' hs' ↦ ⟨_, hasRhpContinuation_absHurwitzIntegral_evalExpPoly m w'
      fun _ hα ↦ expPoly_bound_re_lt hs' hα⟩, ?_⟩⟩,
    _, hasRhpContinuation_absZeta_evalExpPoly m hs⟩
  have hopen : IsOpen {s' : ℂ | M_s < s'.re} := (Complex.isRightwardDomain_re_gt M_s).isOpen
  refine (DifferentiableOn.analyticOnNhd (fun s' hs' ↦ (DifferentiableAt.fun_sum fun α hα ↦
    ((differentiableAt_id.sub_const α).cpow_const
      (sub_mem_slitPlane_of_re_gt (expPoly_bound_re_lt hs' hα))).const_mul
        (m α)).differentiableWithinAt) hopen).congr hopen fun s' hs' ↦
    (absHurwitzW_evalExpPoly m w' fun _ hα ↦ expPoly_bound_re_lt hs' hα).symm

/-- Every integer-multiplicity exponential sum `evalIntExpPoly m` satisfies `HasAbsZetaAt` on the
entire punctured plane $\mathbb{C} \setminus \mathrm{supp}(m)$, with no slit-plane restriction. -/
theorem hasAbsZetaAt_evalIntExpPoly (m : ℂ →₀ ℤ) {s : ℂ} (hs : ∀ α ∈ m.support, s ≠ α) :
    HasAbsZetaAt (evalIntExpPoly m) s := by
  let mC : ℂ →₀ ℂ := m.mapRange (Int.cast : ℤ → ℂ) Int.cast_zero
  obtain ⟨s₀, hs₀⟩ := exists_slitPlane_for_expPoly mC
  exact ⟨(funext (evalIntExpPoly_eq_evalExpPoly m)).symm ▸ (hasAbsZetaAt_evalExpPoly mC hs₀).1, _,
    hasRhpContinuation_absZeta_intExpPoly m hs⟩

/-- At $s = -2$ (on the negative real axis strictly to the left of the poles $0, 1, 3$),
`absZeta_countingDirectSum` evaluates $\zeta_{\mathrm{Spec}\,\mathbb{F}_1 \oplus \mathbb{SL}(2)}(-2)
= (-1 / 2) \cdot (3 / 5) = -3 / 10$. -/
theorem absZeta_countingDirectSum_specF1_sl2_neg_two :
    absZeta (countingDirectSum (countingFunction SpecF1)
      (countingFunction (Matrix.SpecialLinearGroup (Fin 2)))) (-2) = -3 / 10 := by
  have hne₁ : ∀ α ∈ (Finsupp.single (0 : ℂ) (1 : ℤ)).support, (-2 : ℂ) ≠ α := fun α hα ↦ by
    rw [Finsupp.support_single 0 one_ne_zero, Finset.mem_singleton] at hα; subst hα; norm_num
  have h₁ : HasAbsZetaAt (countingFunction SpecF1) (-2) :=
    (hasAbsZetaAt_evalIntExpPoly _ hne₁).congr_eqOn fun _ _ ↦ by simp [countingFunction_specF1]
  have hne₂ : ∀ α ∈ sl2IntExpPoly.support, (-2 : ℂ) ≠ α := fun α hα ↦ by
    rw [sl2IntExpPoly_support] at hα; simp only [Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl <;> norm_num
  have h₂ : HasAbsZetaAt (countingFunction (Matrix.SpecialLinearGroup (Fin 2))) (-2) :=
    (hasAbsZetaAt_evalIntExpPoly sl2IntExpPoly hne₂).congr_eqOn eqOn_evalIntExpPoly_sl2
  rw [absZeta_countingDirectSum h₁ h₂, ← schemeAbsZeta_def, ← schemeAbsZeta_def,
    schemeAbsZeta_specF1 (by norm_num), schemeAbsZeta_sl2 (by norm_num) (by norm_num)]; norm_num

/-! ### 5. Theorem B(2): tensor product of finite exponential sums -/

private noncomputable def coeffConv {R : Type*} [Ring R] (m₁ m₂ : ℂ →₀ R) : ℂ →₀ R :=
  m₁.sum fun α₁ c₁ ↦ m₂.sum fun α₂ c₂ ↦ Finsupp.single (α₁ + α₂) (c₁ * c₂)

private lemma coeffConv_apply {R : Type*} [Ring R] (m₁ m₂ : ℂ →₀ R) (α : ℂ) :
    coeffConv m₁ m₂ α =
      ∑ α₁ ∈ m₁.support, ∑ α₂ ∈ m₂.support, Finsupp.single (α₁ + α₂) (m₁ α₁ * m₂ α₂) α := by
  dsimp only [coeffConv]; rw [Finsupp.sum_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun α₁ _ ↦ by rw [Finsupp.sum_apply, Finsupp.sum]

private lemma coeffConv_support_subset {R : Type*} [Ring R] {m₁ m₂ : ℂ →₀ R} {α : ℂ}
    (hα : α ∈ (coeffConv m₁ m₂).support) :
    ∃ α₁ ∈ m₁.support, ∃ α₂ ∈ m₂.support, α = α₁ + α₂ := by
  rw [Finsupp.mem_support_iff, coeffConv_apply] at hα
  obtain ⟨α₁, hα₁, hne₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
  obtain ⟨α₂, hα₂, hne₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne₁
  exact ⟨α₁, hα₁, α₂, hα₂, by_contra fun hne ↦ hne₂ (Finsupp.single_eq_of_ne hne)⟩

private lemma pow_finset_sum {R ι : Type*} [AddCommMonoid R] (p : ℂ → R → ℂ)
    (hp0 : ∀ z : ℂ, p z 0 = 1) (hp_add : ∀ z : ℂ, z ≠ 0 → ∀ a b : R, p z (a + b) = p z a * p z b)
    (S : Finset ι) {z : ℂ} (hz : z ≠ 0) (f : ι → R) :
    p z (∑ i ∈ S, f i) = ∏ i ∈ S, p z (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hp0]
  | insert a T ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, hp_add z hz, ih]

private lemma prod_coeffConv_eq {R : Type*} [Ring R] (p : ℂ → R → ℂ)
    (hp0 : ∀ z : ℂ, p z 0 = 1) (hp_add : ∀ z : ℂ, z ≠ 0 → ∀ a b : R, p z (a + b) = p z a * p z b)
    (m₁ m₂ : ℂ →₀ R) {s : ℂ} (hs : ∀ α₁ ∈ m₁.support, ∀ α₂ ∈ m₂.support, s ≠ α₁ + α₂) :
    (∏ α ∈ (coeffConv m₁ m₂).support, p (s - α) (-coeffConv m₁ m₂ α)) =
      ∏ α₁ ∈ m₁.support, ∏ α₂ ∈ m₂.support, p (s - (α₁ + α₂)) (-(m₁ α₁ * m₂ α₂)) := by
  let S : Finset ℂ := (m₁.support ×ˢ m₂.support).image (fun q ↦ q.1 + q.2)
  have hsub : (coeffConv m₁ m₂).support ⊆ S := fun α hα ↦ by
    obtain ⟨α₁, hα₁, α₂, hα₂, rfl⟩ := coeffConv_support_subset hα
    exact Finset.mem_image.mpr ⟨(α₁, α₂), Finset.mem_product.mpr ⟨hα₁, hα₂⟩, rfl⟩
  have hS_ne : ∀ α ∈ S, s - α ≠ 0 := fun α hα ↦ by
    obtain ⟨⟨α₁, α₂⟩, hp, rfl⟩ := Finset.mem_image.mp hα
    exact sub_ne_zero.mpr (hs α₁ (Finset.mem_product.mp hp).1 α₂ (Finset.mem_product.mp hp).2)
  rw [Finset.prod_subset hsub fun α _ hnot ↦ by
    rw [Finsupp.notMem_support_iff.mp hnot, neg_zero, hp0]]
  have hinner : ∀ α ∈ S, p (s - α) (-coeffConv m₁ m₂ α) = ∏ α₁ ∈ m₁.support, ∏ α₂ ∈ m₂.support,
      p (s - α) (-Finsupp.single (α₁ + α₂) (m₁ α₁ * m₂ α₂) α) := fun α hα ↦ by
    rw [coeffConv_apply, ← Finset.sum_neg_distrib,
      pow_finset_sum p hp0 hp_add m₁.support (hS_ne α hα)]
    exact Finset.prod_congr rfl fun α₁ _ ↦ by
      rw [← Finset.sum_neg_distrib, pow_finset_sum p hp0 hp_add m₂.support (hS_ne α hα)]
  rw [Finset.prod_congr rfl hinner, Finset.prod_comm]
  refine Finset.prod_congr rfl fun α₁ hα₁ ↦ ?_
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun α₂ hα₂ ↦ ?_
  have hmem : α₁ + α₂ ∈ S := Finset.mem_image.mpr ⟨(α₁, α₂), Finset.mem_product.mpr ⟨hα₁, hα₂⟩, rfl⟩
  rw [Finset.prod_eq_single (α₁ + α₂)
    (fun α _ hne ↦ by rw [Finsupp.single_eq_of_ne hne, neg_zero, hp0])
    (fun hnot ↦ False.elim (hnot hmem)), Finsupp.single_eq_same]

private lemma expPolyConv_slitPlane {m₁ m₂ : ℂ →₀ ℂ} {s : ℂ}
    (hs : ∀ α₁ ∈ m₁.support, ∀ α₂ ∈ m₂.support, s - (α₁ + α₂) ∈ Complex.slitPlane) :
    ∀ α ∈ (expPolyConv m₁ m₂).support, s - α ∈ Complex.slitPlane := fun α hα ↦ by
  rw [show expPolyConv m₁ m₂ = coeffConv m₁ m₂ by rw [expPolyConv_def]; rfl] at hα
  obtain ⟨α₁, hα₁, α₂, hα₂, rfl⟩ := coeffConv_support_subset hα
  exact hs α₁ hα₁ α₂ hα₂

private lemma eqOn_countingTensorProd_evalExpPoly (m₁ m₂ : ℂ →₀ ℂ) :
    Set.EqOn (countingTensorProd (evalExpPoly m₁) (evalExpPoly m₂))
      (evalExpPoly (expPolyConv m₁ m₂)) (Ioi 1) :=
  fun _ (hu : 1 < _) ↦ by rw [countingTensorProd_apply, evalExpPoly_expPolyConv (by linarith)]

/-- For finite complex exponential sums `m₁, m₂ : ℂ →₀ ℂ` and `s : ℂ` with
`∀ α₁ ∈ m₁.support, ∀ α₂ ∈ m₂.support, s - (α₁ + α₂) ∈ Complex.slitPlane`,
$Z_{N_1 \otimes N_2}(w; s) = \sum_{\alpha_1, \alpha_2} m_1(\alpha_1) m_2(\alpha_2)
(s - (\alpha_1 + \alpha_2))^{-w}$. -/
theorem absHurwitzZeta_countingTensorProd_evalExpPoly (m₁ m₂ : ℂ →₀ ℂ) (w : ℂ) {s : ℂ}
    (hs : ∀ α₁ ∈ m₁.support, ∀ α₂ ∈ m₂.support, s - (α₁ + α₂) ∈ Complex.slitPlane) :
    absHurwitzZeta (countingTensorProd (evalExpPoly m₁) (evalExpPoly m₂)) w s =
      ∑ α₁ ∈ m₁.support, ∑ α₂ ∈ m₂.support, m₁ α₁ * m₂ α₂ * (s - (α₁ + α₂)) ^ (-w) := by
  rw [absHurwitzZeta_eq_of_eqOn (eqOn_countingTensorProd_evalExpPoly m₁ m₂),
    absHurwitzZeta_evalExpPoly _ w (expPolyConv_slitPlane hs)]
  change (expPolyConv m₁ m₂).sum (fun α c ↦ c * (s - α) ^ (-w)) = _
  rw [expPolyConv_def, Finsupp.sum_sum_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
    Finsupp.sum]
  refine Finset.sum_congr rfl fun α₁ _ ↦ ?_
  rw [Finsupp.sum_sum_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _), Finsupp.sum]
  exact Finset.sum_congr rfl fun α₂ _ ↦ by rw [Finsupp.sum_single_index (zero_mul _)]

/-- For finite complex exponential sums `m₁, m₂ : ℂ →₀ ℂ` and `s : ℂ` with
`∀ α₁ ∈ m₁.support, ∀ α₂ ∈ m₂.support, s - (α₁ + α₂) ∈ Complex.slitPlane`,
$\zeta_{N_1 \otimes N_2}(s) = \prod_{\alpha_1, \alpha_2}
(s - (\alpha_1 + \alpha_2))^{-m_1(\alpha_1) m_2(\alpha_2)}$. -/
theorem absZeta_countingTensorProd_evalExpPoly (m₁ m₂ : ℂ →₀ ℂ) {s : ℂ}
    (hs : ∀ α₁ ∈ m₁.support, ∀ α₂ ∈ m₂.support, s - (α₁ + α₂) ∈ Complex.slitPlane) :
    absZeta (countingTensorProd (evalExpPoly m₁) (evalExpPoly m₂)) s =
      ∏ α₁ ∈ m₁.support, ∏ α₂ ∈ m₂.support, (s - (α₁ + α₂)) ^ (-(m₁ α₁ * m₂ α₂)) := by
  have hne : ∀ α₁ ∈ m₁.support, ∀ α₂ ∈ m₂.support, s ≠ α₁ + α₂ := fun α₁ hα₁ α₂ hα₂ ↦
    sub_ne_zero.mp (Complex.slitPlane_ne_zero (hs α₁ hα₁ α₂ hα₂))
  rw [absZeta_eq_of_eqOn (eqOn_countingTensorProd_evalExpPoly m₁ m₂),
    absZeta_evalExpPoly _ (expPolyConv_slitPlane hs),
    show expPolyConv m₁ m₂ = coeffConv m₁ m₂ by rw [expPolyConv_def]; rfl]
  exact prod_coeffConv_eq (fun z c ↦ z ^ c) (fun z ↦ Complex.cpow_zero z)
    (fun z hz a b ↦ Complex.cpow_add a b hz) m₁ m₂ hne

private lemma evalIntExpPoly_coeffConv {m₁ m₂ : ℂ →₀ ℤ} {u : ℝ} (hu : u ≠ 0) :
    evalIntExpPoly (coeffConv m₁ m₂) u = evalIntExpPoly m₁ u * evalIntExpPoly m₂ u := by
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  have h0 : ∀ α : ℂ, ((0 : ℤ) : ℂ) * (u : ℂ) ^ α = 0 := fun _ ↦ by simp
  have hadd : ∀ (α : ℂ) (a b : ℤ), ((a + b : ℤ) : ℂ) * (u : ℂ) ^ α =
      (a : ℂ) * (u : ℂ) ^ α + (b : ℂ) * (u : ℂ) ^ α := fun _ _ _ ↦ by push_cast; ring
  change (coeffConv m₁ m₂).sum (fun α k ↦ (k : ℂ) * (u : ℂ) ^ α) =
    (∑ α₁ ∈ m₁.support, (m₁ α₁ : ℂ) * (u : ℂ) ^ α₁) *
      (∑ α₂ ∈ m₂.support, (m₂ α₂ : ℂ) * (u : ℂ) ^ α₂)
  dsimp only [coeffConv]; rw [Finsupp.sum_sum_index h0 hadd, Finsupp.sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α₁ _ ↦ ?_
  rw [Finsupp.sum_sum_index h0 hadd, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α₂ _ ↦ by
    rw [Finsupp.sum_single_index (h0 _), Int.cast_mul, Complex.cpow_add _ _ huC]; ring

/-- For integer-multiplicity exponential sums `m₁, m₂ : ℂ →₀ ℤ` and all `s : ℂ` with
`∀ α₁ ∈ m₁.support, ∀ α₂ ∈ m₂.support, s ≠ α₁ + α₂`,
$\zeta_{N_1 \otimes N_2}(s) = \prod_{\alpha_1, \alpha_2}
(s - (\alpha_1 + \alpha_2))^{-m_1(\alpha_1) m_2(\alpha_2)}$ (with no slit-plane restriction). -/
theorem absZeta_countingTensorProd_evalIntExpPoly (m₁ m₂ : ℂ →₀ ℤ) {s : ℂ}
    (hs : ∀ α₁ ∈ m₁.support, ∀ α₂ ∈ m₂.support, s ≠ α₁ + α₂) :
    absZeta (countingTensorProd (evalIntExpPoly m₁) (evalIntExpPoly m₂)) s =
      ∏ α₁ ∈ m₁.support, ∏ α₂ ∈ m₂.support, (s - (α₁ + α₂)) ^ (-(m₁ α₁ * m₂ α₂)) := by
  have hcongr : Set.EqOn (countingTensorProd (evalIntExpPoly m₁) (evalIntExpPoly m₂))
      (evalIntExpPoly (coeffConv m₁ m₂)) (Ioi 1) :=
    fun _ (hu : 1 < _) ↦ by rw [countingTensorProd_apply, evalIntExpPoly_coeffConv (by linarith)]
  have hne : ∀ α ∈ (coeffConv m₁ m₂).support, s ≠ α := fun α hα ↦ by
    obtain ⟨α₁, hα₁, α₂, hα₂, rfl⟩ := coeffConv_support_subset hα; exact hs α₁ hα₁ α₂ hα₂
  rw [absZeta_eq_of_eqOn hcongr, absZeta_intExpPoly _ hne]
  exact prod_coeffConv_eq (fun z k ↦ z ^ k) (fun z ↦ zpow_zero z)
    (fun z hz a b ↦ zpow_add₀ hz a b) m₁ m₂ hs

/-- Counterexample at $s = 5$ for $N_1(u) = u$ and $N_2(u) = u^2$ showing that
$\zeta_{N_1 \otimes N_2}(5) = 1 / 2$ differs from the misprinted exponent
$m_1(\alpha_2) m_2(\alpha_2)$. -/
theorem absZeta_countingTensorProd_ne_typo :
    let m₁ : ℂ →₀ ℂ := Finsupp.single 1 1
    let m₂ : ℂ →₀ ℂ := Finsupp.single 2 1
    absZeta (countingTensorProd (evalExpPoly m₁) (evalExpPoly m₂)) 5 = 1 / 2 ∧
      absZeta (countingTensorProd (evalExpPoly m₁) (evalExpPoly m₂)) 5 ≠
        ∏ α₁ ∈ m₁.support, ∏ α₂ ∈ m₂.support, (5 - (α₁ + α₂)) ^ (-(m₁ α₂ * m₂ α₂)) := by
  intro m₁ m₂
  have hslit : ∀ α₁ ∈ m₁.support, ∀ α₂ ∈ m₂.support, (5 : ℂ) - (α₁ + α₂) ∈ Complex.slitPlane := by
    intro α₁ hα₁ α₂ hα₂
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hα₁),
      Finset.mem_singleton.mp (Finsupp.support_single_subset hα₂)]
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num))
  have hval : absZeta (countingTensorProd (evalExpPoly m₁) (evalExpPoly m₂)) 5 = 1 / 2 := by
    rw [absZeta_countingTensorProd_evalExpPoly m₁ m₂ hslit,
      Finsupp.support_single 1 (by norm_num), Finsupp.support_single 2 (by norm_num)]
    simp only [m₁, m₂, Finset.prod_singleton, Finsupp.single_eq_same, mul_one]
    norm_num [Complex.cpow_neg_one]
  refine ⟨hval, ?_⟩
  rw [hval, Finsupp.support_single 1 (by norm_num), Finsupp.support_single 2 (by norm_num)]
  simp [m₁, m₂]

end Papers.arxiv_1304_2472

end
