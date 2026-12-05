module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelito Camacho Calderón, Adriana Ortiz
   Rodríguez, "On the realization problem of plane real algebraic curves as Hessian curves",
   arXiv:1306.3483, https://arxiv.org/abs/1306.3483. Public domain dedication under CC Public
   Domain (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1306_3483.OuterOvalsSetup
public import Papers.arxiv_1306_3483.ParabolicClassification

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Parabolic-Inflexion Intersections and Special Parabolic Points for Outer Ovals

Formalization of Lemma `\label{lem3}` and Lemma `\label{lem6}` from Section 1
(`ovalos-exteriores.tex`) of `arXiv:1306.3483v1`, together with a counterexample witnessing the
printed partial derivative coordinate discrepancy at `ovalos-exteriores.tex:206`, proved under
standard Lean axioms.

## Main declarations

1. **Line restrictions and Lemma `\label{lem3}`**:
   `hessianFunc_outerOvalFn_on_vertical`, `hessianFunc_outerOvalFn_on_l0`,
   `hessianFunc_outerOvalFn_on_g0`, `isHyperbolicPointAt_outerOvalFn_on_vertical_ne`,
   `outerOval_midpoint_mem_Ioo`, `exists_strictMono_roots_X_mul_Q_deriv`,
   `mem_hessianCurve_inter_inflexionCurve_outerOvalFn_iff`,
   `hessianCurve_inter_inflexionCurve_outerOvalFn`.
2. **Non-degeneracy of the second fundamental form, Hessian regularity, and source discrepancy**:
   `exists_secondFundForm_ne_zero_on_zeroLocus`, `contDiff_hessianFunc_outerOvalFn`,
   `partialV_hessianFunc_outerOvalFn`, `partialU_hessianFunc_outerOvalFn`,
   `fderiv_hessianFunc_outerOvalFn_ne_zero_on_inter`,
   `erratum_lemma6_partialY_counterexample`.
3. **4-jet non-squareness and Lemma `\label{lem6}`**:
   `isSpecialParabolicPointAt_of_mem_inter_outerOvalFn`,
   `no_degenerateParabolicPoint_on_zeroLocus_outerOvalFn`,
   `specialParabolicPoints_eq_inter_outerOvalFn`, `specialParabolicPoints_outerOvalFn`.

## Source correspondence

- Lemma `\label{lem3}` (`ovalos-exteriores.tex:75-120`):
  `hessianFunc_outerOvalFn_on_vertical`, `hessianFunc_outerOvalFn_on_l0`,
  `hessianFunc_outerOvalFn_on_g0`, `isHyperbolicPointAt_outerOvalFn_on_vertical_ne`,
  `outerOval_midpoint_mem_Ioo`, `exists_strictMono_roots_X_mul_Q_deriv`,
  `hessianCurve_inter_inflexionCurve_outerOvalFn`.
- Lemma `\label{lem6}` (`ovalos-exteriores.tex:122-218`):
  `exists_secondFundForm_ne_zero_on_zeroLocus`, `fderiv_hessianFunc_outerOvalFn_ne_zero_on_inter`,
  `isSpecialParabolicPointAt_of_mem_inter_outerOvalFn`,
  `no_degenerateParabolicPoint_on_zeroLocus_outerOvalFn`, `specialParabolicPoints_outerOvalFn`.

## Formalization Notes

- Lemma `\label{lem6}` (`ovalos-exteriores.tex:206`): at a vertical
  intersection point $p = (x_0, \frac{a+b}{2} x_0)$, the printed text writes the $y$-partial
  derivative $\frac{\partial}{\partial y}\mathrm{Hess}\,f(p) = \alpha'(x_0) \neq 0$, whereas
  $\frac{\partial}{\partial y}\mathrm{Hess}\,f(p) = 0$ and it is the $x$-partial derivative
  $\frac{\partial}{\partial x}\mathrm{Hess}\,f(p) = \alpha'(x_0) \neq 0$ that is nonzero. This
  source discrepancy in the printed partial derivative coordinate is witnessed on a good-position
  arrangement by `erratum_lemma6_partialY_counterexample` and addressed using the $x$-partial
  derivative in `partialU_hessianFunc_outerOvalFn` and
  `fderiv_hessianFunc_outerOvalFn_ne_zero_on_inter` (see `Papers/arxiv_1306_3483/README.md`).
-/

public section

namespace Papers.arxiv_1306_3483

open Filter Polynomial Set WithLp
open scoped ContDiff Matrix Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Line restrictions and Lemma `\label{lem3}` -/

private lemma outerOvalQ_eval_outerOvalRoots {m n : ℕ} (aPts : Fin m → ℝ) (bPts : Fin n → ℝ)
    (k : Fin (m + n)) :
    (outerOvalQ aPts bPts).eval (outerOvalRoots aPts bPts k) = 0 := by
  rw [outerOvalQ_eq_prod_outerOvalRoots, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)

private lemma outerOvalQ_roots_and_simple {m n : ℕ} {aPts : Fin m → ℝ} {bPts : Fin n → ℝ}
    (ha_anti : StrictAnti aPts) (ha_neg : ∀ i, aPts i < 0)
    (hb_mono : StrictMono bPts) (hb_pos : ∀ j, 0 < bPts j) :
    (∀ x : ℝ, (outerOvalQ aPts bPts).eval x = 0 ↔ ∃ k, x = outerOvalRoots aPts bPts k) ∧
      (∀ k : Fin (m + n),
        (outerOvalQ aPts bPts).derivative.eval (outerOvalRoots aPts bPts k) ≠ 0) := by
  obtain ⟨-, hall, hsimple⟩ := eq_natDegree_and_simple_roots_of_strictMono
    (strictMono_outerOvalRoots ha_anti ha_neg hb_mono hb_pos)
    (outerOvalQ_ne_zero aPts bPts) (natDegree_outerOvalQ aPts bPts).le
    (outerOvalQ_eval_outerOvalRoots aPts bPts)
  exact ⟨hall, hsimple⟩

/-- Restriction of `hessianFunc (outerOvalFn a b aPts bPts)` to the vertical line
`x = outerOvalRoots aPts bPts k`. -/
theorem hessianFunc_outerOvalFn_on_vertical (a b : ℝ) {m n : ℕ}
    (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) (k : Fin (m + n)) (y : ℝ) :
    hessianFunc (outerOvalFn a b aPts bPts) (toLp 2 ![outerOvalRoots aPts bPts k, y]) =
      -(2 * y - (a + b) * outerOvalRoots aPts bPts k) ^ 2 *
        ((outerOvalQ aPts bPts).derivative.eval (outerOvalRoots aPts bPts k)) ^ 2 := by
  rw [hessianFunc_outerOvalFn, outerOvalBeta_eval, outerOvalAlpha_eval]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    outerOvalQ_eval_outerOvalRoots]
  ring

/-- Restriction of `hessianFunc (outerOvalFn a b aPts bPts)` to the slanted line `y = a * x`. -/
theorem hessianFunc_outerOvalFn_on_l0 (a b : ℝ) {m n : ℕ}
    (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) (x : ℝ) :
    hessianFunc (outerOvalFn a b aPts bPts) (toLp 2 ![x, a * x]) =
      -(a - b) ^ 2 * ((X * outerOvalQ aPts bPts).derivative.eval x) ^ 2 := by
  rw [hessianFunc_outerOvalFn_shifted]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Restriction of `hessianFunc (outerOvalFn a b aPts bPts)` to the slanted line `y = b * x`. -/
theorem hessianFunc_outerOvalFn_on_g0 (a b : ℝ) {m n : ℕ}
    (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) (x : ℝ) :
    hessianFunc (outerOvalFn a b aPts bPts) (toLp 2 ![x, b * x]) =
      -(a - b) ^ 2 * ((X * outerOvalQ aPts bPts).derivative.eval x) ^ 2 := by
  rw [hessianFunc_outerOvalFn_shifted]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Every point on the vertical line `x = outerOvalRoots aPts bPts k` other than the midpoint
`y = ((a + b) / 2) * x` is a hyperbolic point of `outerOvalFn`. -/
theorem isHyperbolicPointAt_outerOvalFn_on_vertical_ne {m n : ℕ} (a b : ℝ)
    {aPts : Fin m → ℝ} {bPts : Fin n → ℝ}
    (ha_anti : StrictAnti aPts) (ha_neg : ∀ i, aPts i < 0)
    (hb_mono : StrictMono bPts) (hb_pos : ∀ j, 0 < bPts j)
    (k : Fin (m + n)) {y : ℝ} (hy : y ≠ (a + b) / 2 * outerOvalRoots aPts bPts k) :
    IsHyperbolicPointAt (outerOvalFn a b aPts bPts)
      (toLp 2 ![outerOvalRoots aPts bPts k, y]) := by
  rw [isHyperbolicPointAt_iff_hessianFunc_neg (contDiff_outerOvalFn a b aPts bPts).contDiffAt,
    hessianFunc_outerOvalFn_on_vertical]
  have h1 : 2 * y - (a + b) * outerOvalRoots aPts bPts k ≠ 0 := fun h ↦ hy (by linarith)
  have h2 : (outerOvalQ aPts bPts).derivative.eval (outerOvalRoots aPts bPts k) ≠ 0 :=
    (outerOvalQ_roots_and_simple ha_anti ha_neg hb_mono hb_pos).2 k
  have hpos := mul_pos (sq_pos_of_ne_zero h1) (sq_pos_of_ne_zero h2)
  linarith

/-- For each vertical line abscissa `x₀ = outerOvalRoots aPts bPts k`, the parabolic midpoint
`((a + b) / 2) * x₀` lies strictly between `a * x₀` and `b * x₀`. -/
theorem outerOval_midpoint_mem_Ioo {m n : ℕ} {a b : ℝ} (hab : a ≠ b)
    {aPts : Fin m → ℝ} {bPts : Fin n → ℝ}
    (ha_neg : ∀ i, aPts i < 0) (hb_pos : ∀ j, 0 < bPts j) (k : Fin (m + n)) :
    (a + b) / 2 * outerOvalRoots aPts bPts k ∈
      Ioo (min (a * outerOvalRoots aPts bPts k) (b * outerOvalRoots aPts bPts k))
        (max (a * outerOvalRoots aPts bPts k) (b * outerOvalRoots aPts bPts k)) := by
  set x₀ := outerOvalRoots aPts bPts k
  have hx₀ : x₀ ≠ 0 := outerOvalRoots_ne_zero ha_neg hb_pos k
  have hne : a * x₀ ≠ b * x₀ := fun h ↦ mul_ne_zero (sub_ne_zero.mpr hab) hx₀ (by linarith)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le]
    exact ⟨by linarith, by linarith⟩
  · rw [min_eq_right hgt.le, max_eq_left hgt.le]
    exact ⟨by linarith, by linarith⟩

/-- Simple critical points of `X * outerOvalQ aPts bPts`: there exist `m + n` strictly increasing
simple real roots `ξ` of `(X * outerOvalQ aPts bPts).derivative`, all nonzero and disjoint from
`outerOvalRoots aPts bPts`, exhausting all real roots of
`(X * outerOvalQ aPts bPts).derivative`. -/
theorem exists_strictMono_roots_X_mul_Q_deriv {m n : ℕ}
    {aPts : Fin m → ℝ} {bPts : Fin n → ℝ}
    (ha_anti : StrictAnti aPts) (ha_neg : ∀ i, aPts i < 0)
    (hb_mono : StrictMono bPts) (hb_pos : ∀ j, 0 < bPts j) :
    ∃ ξ : Fin (m + n) → ℝ, StrictMono ξ ∧
      (∀ k, ξ k ≠ 0) ∧
      (∀ k j, ξ k ≠ outerOvalRoots aPts bPts j) ∧
      (∀ x, (X * outerOvalQ aPts bPts).derivative.eval x = 0 ↔ ∃ k, x = ξ k) ∧
      (∀ k, (X * outerOvalQ aPts bPts).derivative.derivative.eval (ξ k) ≠ 0) := by
  let bWithZero : Fin (n + 1) → ℝ := Fin.cons (α := fun _ ↦ ℝ) 0 bPts
  let r : Fin (m + n + 1) → ℝ :=
    Fin.append (m := m) (n := n + 1) (fun i : Fin m ↦ aPts i.rev) bWithZero
  have hb0_mono : StrictMono bWithZero := by
    intro j₁ j₂
    refine Fin.cases (fun hlt ↦ ?_) (fun i₁ ↦ ?_) j₁
    · refine Fin.cases (fun hlt ↦ ?_) (fun i₂ _ ↦ ?_) j₂ hlt
      · exact (lt_irrefl _ hlt).elim
      · simpa [bWithZero] using hb_pos i₂
    · refine Fin.cases (fun hlt ↦ ?_) (fun i₂ hlt ↦ ?_) j₂
      · exfalso; exact Nat.not_lt_zero _ hlt
      · simp only [bWithZero, Fin.cons_succ]
        exact hb_mono (Fin.succ_lt_succ_iff.mp hlt)
  have hb0_nonneg : ∀ j : Fin (n + 1), 0 ≤ bWithZero j := fun j ↦
    Fin.cases (by simp [bWithZero]) (fun i ↦ (hb_pos i).le) j
  have hr_mono : StrictMono r := by
    intro k₁ k₂
    refine Fin.addCases (m := m) (n := n + 1) (fun i₁ ↦ ?_) (fun j₁ ↦ ?_) k₁
    · refine Fin.addCases (m := m) (n := n + 1) (fun i₂ hlt ↦ ?_) (fun j₂ _ ↦ ?_) k₂
      · simp only [r, Fin.append_left]
        have hlt' : (i₁ : ℕ) < (i₂ : ℕ) := hlt
        exact ha_anti (Fin.rev_lt_rev.mpr hlt')
      · simp only [r, Fin.append_left, Fin.append_right]
        exact (ha_neg i₁.rev).trans_le (hb0_nonneg j₂)
    · refine Fin.addCases (m := m) (n := n + 1) (fun i₂ hlt ↦ ?_) (fun j₂ hlt ↦ ?_) k₂
      · exfalso
        have hlt' : m + (j₁ : ℕ) < (i₂ : ℕ) := hlt
        omega
      · simp only [r, Fin.append_right]
        have hlt' : m + (j₁ : ℕ) < m + (j₂ : ℕ) := hlt
        exact hb0_mono (show j₁ < j₂ from Nat.lt_of_add_lt_add_left hlt')
  set P : ℝ[X] := X * outerOvalQ aPts bPts
  have hP_monic : P.Monic := monic_X.mul (outerOvalQ_monic aPts bPts)
  have hP_ne : P ≠ 0 := hP_monic.ne_zero
  have hP_deg : P.natDegree = m + n + 1 := by
    rw [monic_X.natDegree_mul (outerOvalQ_monic aPts bPts), natDegree_X, natDegree_outerOvalQ]
    omega
  have hP_roots : ∀ i : Fin (m + n + 1), P.eval (r i) = 0 := by
    intro i
    refine Fin.addCases (m := m) (n := n + 1) (fun i₁ ↦ ?_) (fun j₁ ↦ ?_) i
    · simp only [r, Fin.append_left, P, eval_mul, eval_X]
      have hQ0 : (outerOvalQ aPts bPts).eval (aPts i₁.rev) = 0 := by
        simpa [outerOvalRoots_castAdd] using
          outerOvalQ_eval_outerOvalRoots aPts bPts (Fin.castAdd n i₁)
      rw [hQ0, mul_zero]
    · refine Fin.cases ?_ (fun j ↦ ?_) j₁
      · simp [r, bWithZero, P]
      · simp only [r, Fin.append_right, bWithZero, Fin.cons_succ, P, eval_mul, eval_X]
        have hQ0 : (outerOvalQ aPts bPts).eval (bPts j) = 0 := by
          simpa [outerOvalRoots_natAdd] using
            outerOvalQ_eval_outerOvalRoots aPts bPts (Fin.natAdd m j)
        rw [hQ0, mul_zero]
  obtain ⟨ξ, hξ_mono, hξ_int, -, -, hξ_all, hξ_simple⟩ :=
    exists_strictMono_roots_derivative hr_mono hP_ne hP_deg hP_roots
  have hξ_ne_r : ∀ (k : Fin (m + n)) (i : Fin (m + n + 1)), ξ k ≠ r i := by
    intro k i heq
    have hlt1 : r k.castSucc < r i := heq ▸ (hξ_int k).1
    have hlt2 : r i < r k.succ := heq ▸ (hξ_int k).2
    have h1 : (k.castSucc : ℕ) < (i : ℕ) := hr_mono.lt_iff_lt.mp hlt1
    have h2 : (i : ℕ) < (k.succ : ℕ) := hr_mono.lt_iff_lt.mp hlt2
    simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
    omega
  refine ⟨ξ, hξ_mono, ?_, ?_, hξ_all, hξ_simple⟩
  · intro k
    have h0 : r (Fin.natAdd m (0 : Fin (n + 1))) = 0 := by simp [r, bWithZero]
    exact h0 ▸ hξ_ne_r k (Fin.natAdd m (0 : Fin (n + 1)))
  · intro k j
    refine Fin.addCases (fun i ↦ ?_) (fun j' ↦ ?_) j
    · simp only [outerOvalRoots_castAdd]
      have hi : r (Fin.castAdd (n + 1) i) = aPts i.rev := by simp [r]
      exact hi ▸ hξ_ne_r k (Fin.castAdd (n + 1) i)
    · simp only [outerOvalRoots_natAdd]
      have hj : r (Fin.natAdd m j'.succ) = bPts j' := by simp [r, bWithZero]
      exact hj ▸ hξ_ne_r k (Fin.natAdd m j'.succ)

/-- Explicit point characterization of the intersection of the Hessian curve and the inflexion
curve of `outerOvalFn`. -/
theorem mem_hessianCurve_inter_inflexionCurve_outerOvalFn_iff {m n : ℕ} (hmn : 1 ≤ m + n)
    {a b : ℝ} (hab : a ≠ b) {aPts : Fin m → ℝ} {bPts : Fin n → ℝ}
    (ha_anti : StrictAnti aPts) (ha_neg : ∀ i, aPts i < 0)
    (hb_mono : StrictMono bPts) (hb_pos : ∀ j, 0 < bPts j) (p : ℝ²) :
    p ∈ hessianCurve (outerOvalFn a b aPts bPts) ∩ inflexionCurve (outerOvalFn a b aPts bPts) ↔
      (∃ k : Fin (m + n),
        p = toLp 2 ![outerOvalRoots aPts bPts k, (a + b) / 2 * outerOvalRoots aPts bPts k]) ∨
      ((p 1 = a * p 0 ∨ p 1 = b * p 0) ∧
        (X * outerOvalQ aPts bPts).derivative.eval (p 0) = 0) := by
  rw [inflexionCurve_outerOvalFn hmn hab ha_anti ha_neg hb_mono hb_pos, mem_inter_iff,
    mem_hessianCurve_iff, mem_ofPred_eq, outerOvalFn_apply]
  have ⟨hQ_all, hQ_simple⟩ := outerOvalQ_roots_and_simple ha_anti ha_neg hb_mono hb_pos
  have hab_sq : (a - b) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hab)
  constructor
  · rintro ⟨hp_hess, hp_zero⟩
    rcases mul_eq_zero.mp hp_zero with hlines | hQ0
    · right
      rcases mul_eq_zero.mp hlines with ha0 | hb0
      · have hp1 : p 1 = a * p 0 := sub_eq_zero.mp ha0
        have hpeq : p = toLp 2 ![p 0, a * p 0] := by ext i; fin_cases i <;> simp [hp1]
        rw [hpeq, hessianFunc_outerOvalFn_on_l0] at hp_hess
        have hderiv0 : (X * outerOvalQ aPts bPts).derivative.eval (p 0) = 0 := by
          have hsq : ((X * outerOvalQ aPts bPts).derivative.eval (p 0)) ^ 2 = 0 :=
            (mul_eq_zero.mp (neg_eq_zero.mp (by linarith))).resolve_left hab_sq
          exact pow_eq_zero_iff two_ne_zero |>.mp hsq
        exact ⟨Or.inl hp1, hderiv0⟩
      · have hp1 : p 1 = b * p 0 := sub_eq_zero.mp hb0
        have hpeq : p = toLp 2 ![p 0, b * p 0] := by ext i; fin_cases i <;> simp [hp1]
        rw [hpeq, hessianFunc_outerOvalFn_on_g0] at hp_hess
        have hderiv0 : (X * outerOvalQ aPts bPts).derivative.eval (p 0) = 0 := by
          have hsq : ((X * outerOvalQ aPts bPts).derivative.eval (p 0)) ^ 2 = 0 :=
            (mul_eq_zero.mp (neg_eq_zero.mp (by linarith))).resolve_left hab_sq
          exact pow_eq_zero_iff two_ne_zero |>.mp hsq
        exact ⟨Or.inr hp1, hderiv0⟩
    · left
      obtain ⟨k, hk⟩ := (hQ_all (p 0)).mp hQ0
      have hpeq : p = toLp 2 ![outerOvalRoots aPts bPts k, p 1] := by
        ext i; fin_cases i <;> simp [hk]
      rw [hpeq, hessianFunc_outerOvalFn_on_vertical] at hp_hess
      have hmid : 2 * p 1 - (a + b) * outerOvalRoots aPts bPts k = 0 := by
        have hsq : (2 * p 1 - (a + b) * outerOvalRoots aPts bPts k) ^ 2 = 0 :=
          (mul_eq_zero.mp (neg_eq_zero.mp (by linarith))).resolve_right
            (pow_ne_zero 2 (hQ_simple k))
        exact pow_eq_zero_iff two_ne_zero |>.mp hsq
      refine ⟨k, ?_⟩
      ext i; fin_cases i
      · simp [hk]
      · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linarith
  · rintro (⟨k, rfl⟩ | ⟨ha_or_b, hderiv0⟩)
    · refine ⟨?_, ?_⟩
      · rw [hessianFunc_outerOvalFn_on_vertical]; ring
      · simp only [Matrix.cons_val_zero, outerOvalQ_eval_outerOvalRoots, mul_zero]
    · rcases ha_or_b with hp1 | hp1
      · have hpeq : p = toLp 2 ![p 0, a * p 0] := by ext i; fin_cases i <;> simp [hp1]
        refine ⟨?_, by rw [hp1]; ring⟩
        rw [hpeq, hessianFunc_outerOvalFn_on_l0, hderiv0]; ring
      · have hpeq : p = toLp 2 ![p 0, b * p 0] := by ext i; fin_cases i <;> simp [hp1]
        refine ⟨?_, by rw [hp1]; ring⟩
        rw [hpeq, hessianFunc_outerOvalFn_on_g0, hderiv0]; ring

/-- The intersection of the parabolic curve (`hessianCurve`) with the inflexion curve
(`inflexionCurve`) of `outerOvalFn` is finite and consists of exactly `3 * (m + n)` points. -/
theorem hessianCurve_inter_inflexionCurve_outerOvalFn {m n : ℕ} (hmn : 1 ≤ m + n)
    {a b : ℝ} (hab : a ≠ b) {aPts : Fin m → ℝ} {bPts : Fin n → ℝ}
    (ha_anti : StrictAnti aPts) (ha_neg : ∀ i, aPts i < 0)
    (hb_mono : StrictMono bPts) (hb_pos : ∀ j, 0 < bPts j) :
    (hessianCurve (outerOvalFn a b aPts bPts) ∩
      inflexionCurve (outerOvalFn a b aPts bPts)).Finite ∧
    Nat.card ↥(hessianCurve (outerOvalFn a b aPts bPts) ∩
      inflexionCurve (outerOvalFn a b aPts bPts)) = 3 * (m + n) := by
  set c := outerOvalRoots aPts bPts
  have hc_mono := strictMono_outerOvalRoots ha_anti ha_neg hb_mono hb_pos
  obtain ⟨ξ, hξ_mono, hξ_nz, hξ_ne_c, hξ_all, -⟩ :=
    exists_strictMono_roots_X_mul_Q_deriv ha_anti ha_neg hb_mono hb_pos
  let φ : Fin (m + n) ⊕ (Fin (m + n) ⊕ Fin (m + n)) → ℝ²
    | Sum.inl k => toLp 2 ![c k, (a + b) / 2 * c k]
    | Sum.inr (Sum.inl k) => toLp 2 ![ξ k, a * ξ k]
    | Sum.inr (Sum.inr k) => toLp 2 ![ξ k, b * ξ k]
  have hφ_inj : Function.Injective φ := by
    rintro (k₁ | (k₁ | k₁)) (k₂ | (k₂ | k₂)) h
    · have h0 : c k₁ = c k₂ := by simpa [φ] using congr_arg (fun q : ℝ² ↦ q 0) h
      exact congr_arg Sum.inl (hc_mono.injective h0)
    · exfalso
      have h0 : c k₁ = ξ k₂ := by simpa [φ] using congr_arg (fun q : ℝ² ↦ q 0) h
      exact hξ_ne_c k₂ k₁ h0.symm
    · exfalso
      have h0 : c k₁ = ξ k₂ := by simpa [φ] using congr_arg (fun q : ℝ² ↦ q 0) h
      exact hξ_ne_c k₂ k₁ h0.symm
    · exfalso
      have h0 : ξ k₁ = c k₂ := by simpa [φ] using congr_arg (fun q : ℝ² ↦ q 0) h
      exact hξ_ne_c k₁ k₂ h0
    · have h0 : ξ k₁ = ξ k₂ := by simpa [φ] using congr_arg (fun q : ℝ² ↦ q 0) h
      exact congr_arg (Sum.inr ∘ Sum.inl) (hξ_mono.injective h0)
    · exfalso
      have h0 : ξ k₁ = ξ k₂ := by simpa [φ] using congr_arg (fun q : ℝ² ↦ q 0) h
      have h1 : a * ξ k₁ = b * ξ k₂ := by simpa [φ] using congr_arg (fun q : ℝ² ↦ q 1) h
      rw [h0] at h1
      exact mul_ne_zero (sub_ne_zero.mpr hab) (hξ_nz k₂) (by linarith)
    · exfalso
      have h0 : ξ k₁ = c k₂ := by simpa [φ] using congr_arg (fun q : ℝ² ↦ q 0) h
      exact hξ_ne_c k₁ k₂ h0
    · exfalso
      have h0 : ξ k₁ = ξ k₂ := by simpa [φ] using congr_arg (fun q : ℝ² ↦ q 0) h
      have h1 : b * ξ k₁ = a * ξ k₂ := by simpa [φ] using congr_arg (fun q : ℝ² ↦ q 1) h
      rw [h0] at h1
      exact mul_ne_zero (sub_ne_zero.mpr hab) (hξ_nz k₂) (by linarith)
    · have h0 : ξ k₁ = ξ k₂ := by simpa [φ] using congr_arg (fun q : ℝ² ↦ q 0) h
      exact congr_arg (Sum.inr ∘ Sum.inr) (hξ_mono.injective h0)
  have hset : hessianCurve (outerOvalFn a b aPts bPts) ∩
      inflexionCurve (outerOvalFn a b aPts bPts) = Set.range φ := by
    ext p
    rw [mem_hessianCurve_inter_inflexionCurve_outerOvalFn_iff hmn hab ha_anti ha_neg hb_mono
      hb_pos, Set.mem_range]
    constructor
    · rintro (⟨k, rfl⟩ | ⟨hp1 | hp1, hd0⟩)
      · exact ⟨Sum.inl k, rfl⟩
      · obtain ⟨k, hk⟩ := (hξ_all (p 0)).mp hd0
        refine ⟨Sum.inr (Sum.inl k), ?_⟩
        ext i; fin_cases i <;> simp [φ, hk, hp1]
      · obtain ⟨k, hk⟩ := (hξ_all (p 0)).mp hd0
        refine ⟨Sum.inr (Sum.inr k), ?_⟩
        ext i; fin_cases i <;> simp [φ, hk, hp1]
    · rintro ⟨x, rfl⟩
      rcases x with k | (k | k)
      · exact Or.inl ⟨k, rfl⟩
      · exact Or.inr ⟨Or.inl (by simp [φ]), by simpa [φ] using (hξ_all (ξ k)).mpr ⟨k, rfl⟩⟩
      · exact Or.inr ⟨Or.inr (by simp [φ]), by simpa [φ] using (hξ_all (ξ k)).mpr ⟨k, rfl⟩⟩
  rw [hset]
  refine ⟨Set.finite_range φ, ?_⟩
  rw [Nat.card_congr (Equiv.ofInjective φ hφ_inj).symm, Nat.card_eq_fintype_card]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-! ### 2. Second fundamental form, Hessian regularity, and source-discrepancy witness -/

private lemma contDiff_eval_mvPoly {k : WithTop ℕ∞} (P : MvPolynomial (Fin 2) ℝ) :
    ContDiff ℝ k (fun q : ℝ² ↦ MvPolynomial.eval (fun i : Fin 2 ↦ q i) P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hfun : (fun q : ℝ² ↦ MvPolynomial.eval (fun i : Fin 2 ↦ q i) (MvPolynomial.C c)) =
        fun _ ↦ c := by funext q; simp
    rw [hfun]; exact contDiff_const
  | add P₁ P₂ h₁ h₂ =>
    have hfun : (fun q : ℝ² ↦ MvPolynomial.eval (fun i : Fin 2 ↦ q i) (P₁ + P₂)) =
        fun q ↦ MvPolynomial.eval (fun i : Fin 2 ↦ q i) P₁ +
          MvPolynomial.eval (fun i : Fin 2 ↦ q i) P₂ := by funext q; simp
    rw [hfun]; exact h₁.add h₂
  | mul_X P₁ j h₁ =>
    let pr : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj j
    have hfun : (fun q : ℝ² ↦ MvPolynomial.eval (fun i : Fin 2 ↦ q i) (P₁ * MvPolynomial.X j)) =
        fun q ↦ MvPolynomial.eval (fun i : Fin 2 ↦ q i) P₁ * pr q := by funext q; simp [pr]
    rw [hfun]; exact h₁.mul pr.contDiff

private lemma eval_eq_affine_of_totalDegree_eq_one {P : MvPolynomial (Fin 2) ℝ}
    (hdeg : P.totalDegree = 1) :
    ∃ c₀ c₁ c₂ : ℝ, (c₀ ≠ 0 ∨ c₁ ≠ 0) ∧
      ∀ q : ℝ², MvPolynomial.eval (fun k : Fin 2 ↦ q k) P = c₀ * q 0 + c₁ * q 1 + c₂ := by
  set c₀ : ℝ := P.coeff (Finsupp.single 0 1)
  set c₁ : ℝ := P.coeff (Finsupp.single 1 1)
  set c₂ : ℝ := P.coeff 0
  have hP_eq : P = MvPolynomial.C c₀ * MvPolynomial.X 0 + MvPolynomial.C c₁ * MvPolynomial.X 1 +
      MvPolynomial.C c₂ := by
    have hcoeff_add : ∀ (x y : MvPolynomial (Fin 2) ℝ) (d : Fin 2 →₀ ℕ),
        (x + y).coeff d = x.coeff d + y.coeff d := fun x y d ↦ by
      change (x + y).coeff d = (x.coeff + y.coeff) d
      rw [AddMonoidAlgebra.coeff_add]
    ext m
    rw [hcoeff_add, hcoeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X, MvPolynomial.coeff_X, MvPolynomial.coeff_C]
    have hne01 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 := fun h ↦ by
      have := DFunLike.congr_fun h 0; simp at this
    have hne0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (0 : Fin 2) 1 := fun h ↦ by
      have := DFunLike.congr_fun h 0; simp at this
    have hne1 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (1 : Fin 2) 1 := fun h ↦ by
      have := DFunLike.congr_fun h 1; simp at this
    by_cases hm : m 0 + m 1 ≤ 1
    · have hcases : (m 0 = 0 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) := by omega
      rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
      · have hmeq : m = 0 := by ext i; fin_cases i <;> simp [h0, h1]
        subst hmeq; simp [c₂]
      · have hmeq : m = Finsupp.single 0 1 := by ext i; fin_cases i <;> simp [h0, h1]
        subst hmeq; simp [c₀, hne01.symm, hne0]
      · have hmeq : m = Finsupp.single 1 1 := by ext i; fin_cases i <;> simp [h0, h1]
        subst hmeq; simp [c₁, hne01, hne1]
    · have hsum_m : m.sum (fun _ e ↦ e) = m 0 + m 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
      have hP0 : P.coeff m = 0 := by
        by_contra hne
        have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
        rw [hsum_m, hdeg] at hle
        omega
      have hm0 : Finsupp.single (0 : Fin 2) 1 ≠ m := fun h ↦ by
        subst h; simp at hm
      have hm1 : Finsupp.single (1 : Fin 2) 1 ≠ m := fun h ↦ by
        subst h; simp at hm
      have hm2 : (0 : Fin 2 →₀ ℕ) ≠ m := fun h ↦ by
        subst h; simp at hm
      simp [hP0, hm0, hm1, hm2]
  have hc_ne : c₀ ≠ 0 ∨ c₁ ≠ 0 := by
    by_contra! h0
    have hPC : P = MvPolynomial.C c₂ := by rw [hP_eq, h0.1, h0.2]; simp
    have hdeg0 : P.totalDegree = 0 := by rw [hPC, MvPolynomial.totalDegree_C]
    omega
  refine ⟨c₀, c₁, c₂, hc_ne, fun q ↦ ?_⟩
  rw [hP_eq]
  simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]

private lemma exists_bilinear_ne_zero {α₀ α₁ β₀ β₁ : ℝ}
    (hα : α₀ ≠ 0 ∨ α₁ ≠ 0) (hβ : β₀ ≠ 0 ∨ β₁ ≠ 0) :
    ∃ v : ℝ², (α₀ * v 0 + α₁ * v 1) * (β₀ * v 0 + β₁ * v 1) ≠ 0 := by
  by_cases h0 : α₀ ≠ 0 ∧ β₀ ≠ 0
  · refine ⟨toLp 2 ![1, 0], ?_⟩
    simp [h0.1, h0.2]
  · by_cases h1 : α₁ ≠ 0 ∧ β₁ ≠ 0
    · refine ⟨toLp 2 ![0, 1], ?_⟩
      simp [h1.1, h1.2]
    · refine ⟨toLp 2 ![1, 1], ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one]
      rcases hα with hα0 | hα1
      · have hβ0 : β₀ = 0 := by tauto
        have hβ1 : β₁ ≠ 0 := by tauto
        have hα1 : α₁ = 0 := by tauto
        simp [hα0, hα1, hβ0, hβ1]
      · have hβ1 : β₁ = 0 := by tauto
        have hβ0 : β₀ ≠ 0 := by tauto
        have hα0 : α₀ = 0 := by tauto
        simp [hα0, hα1, hβ0, hβ1]

private lemma exists_secondFundForm_ne_zero_of_inGoodPosition {ι : Type*} [Fintype ι]
    {L : ι → MvPolynomial (Fin 2) ℝ} (hgood : InGoodPosition L) {p : ℝ²}
    (hp : MvPolynomial.eval (fun k : Fin 2 ↦ p k) (∏ i : ι, L i) = 0) :
    ∃ v : ℝ², secondFundForm (fun q : ℝ² ↦ MvPolynomial.eval (fun k : Fin 2 ↦ q k) (∏ i, L i))
      p v ≠ 0 := by
  classical
  have hgood' := (inGoodPosition_iff L).mp hgood
  rw [map_prod, Finset.prod_eq_zero_iff] at hp
  obtain ⟨i, -, hi0⟩ := hp
  obtain ⟨c₀, c₁, c₂, hc_ne, hg_eq⟩ := eval_eq_affine_of_totalDegree_eq_one (hgood'.1 i)
  let g : ℝ² → ℝ := fun q ↦ c₀ * q 0 + c₁ * q 1 + c₂
  let h : ℝ² → ℝ := fun q ↦
    ∏ j ∈ Finset.univ.erase i, MvPolynomial.eval (fun k : Fin 2 ↦ q k) (L j)
  have hprod_eq : (fun q : ℝ² ↦ MvPolynomial.eval (fun k : Fin 2 ↦ q k) (∏ j, L j)) =
      fun q ↦ g q * h q := by
    funext q
    rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hg_eq q]
  have hgp : g p = 0 := by dsimp only [g]; rwa [← hg_eq p]
  have hh_fderiv_ne : fderiv ℝ h p ≠ 0 := by
    have hraw := hgood'.2 i p hi0
    have herase : @Finset.erase ι (Classical.decEq ι) Finset.univ i = Finset.univ.erase i := by
      congr 1
    simpa [h, herase] using hraw
  have hh_cd : ContDiff ℝ 2 h := by
    have hheq : h = fun q : ℝ² ↦
        MvPolynomial.eval (fun k : Fin 2 ↦ q k) (∏ j ∈ Finset.univ.erase i, L j) := by
      funext q; simp [h, map_prod]
    rw [hheq]; exact contDiff_eval_mvPoly _
  have hh_diff : Differentiable ℝ h := hh_cd.differentiable (by norm_num)
  have hhU_diff : Differentiable ℝ (WaveFront.partialU h) :=
    (contDiffOn_univ.mp (hh_cd.contDiffOn (s := univ) |>.partialU isOpen_univ
      (m := 1) (by norm_num))).differentiable one_ne_zero
  have hhV_diff : Differentiable ℝ (WaveFront.partialV h) :=
    (contDiffOn_univ.mp (hh_cd.contDiffOn (s := univ) |>.partialV isOpen_univ
      (m := 1) (by norm_num))).differentiable one_ne_zero
  have hc0_diff : Differentiable ℝ (fun q : ℝ² ↦ q 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).differentiable
  have hc1_diff : Differentiable ℝ (fun q : ℝ² ↦ q 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ).differentiable
  have hg_diff : Differentiable ℝ g :=
    ((hc0_diff.const_mul c₀).add (hc1_diff.const_mul c₁)).add (differentiable_const c₂)
  have hgU : ∀ q : ℝ², WaveFront.partialU g q = c₀ := fun q ↦ by
    rw [WaveFront.partialU_eq_deriv (hg_diff q)]
    have hslice : (fun u : ℝ ↦ g (toLp 2 ![u, q 1])) =
        fun u : ℝ ↦ c₀ * u + (c₁ * q 1 + c₂) := by funext u; simp [g]; ring
    rw [hslice, (((hasDerivAt_id' (q 0)).const_mul c₀).add_const (c₁ * q 1 + c₂)).deriv]
    ring
  have hgV : ∀ q : ℝ², WaveFront.partialV g q = c₁ := fun q ↦ by
    rw [WaveFront.partialV_eq_deriv (hg_diff q)]
    have hslice : (fun v : ℝ ↦ g (toLp 2 ![q 0, v])) =
        fun v : ℝ ↦ c₁ * v + (c₀ * q 0 + c₂) := by funext v; simp [g]; ring
    rw [hslice, (((hasDerivAt_id' (q 1)).const_mul c₁).add_const (c₀ * q 0 + c₂)).deriv]
    ring
  have hmulU : WaveFront.partialU (fun q ↦ g q * h q) =
      fun q ↦ g q * WaveFront.partialU h q + c₀ * h q := by
    funext q
    have hd := ((hg_diff q).hasFDerivAt.fun_mul (hh_diff q).hasFDerivAt).fderiv
    have heval := DFunLike.congr_fun hd (EuclideanSpace.single 0 1)
    simp only [add_apply, smul_apply, smul_eq_mul] at heval
    have hstep : WaveFront.partialU (fun r ↦ g r * h r) q =
        g q * WaveFront.partialU h q + h q * WaveFront.partialU g q := heval
    rw [hstep, hgU q]; ring
  have hmulV : WaveFront.partialV (fun q ↦ g q * h q) =
      fun q ↦ g q * WaveFront.partialV h q + c₁ * h q := by
    funext q
    have hd := ((hg_diff q).hasFDerivAt.fun_mul (hh_diff q).hasFDerivAt).fderiv
    have heval := DFunLike.congr_fun hd (EuclideanSpace.single 1 1)
    simp only [add_apply, smul_apply, smul_eq_mul] at heval
    have hstep : WaveFront.partialV (fun r ↦ g r * h r) q =
        g q * WaveFront.partialV h q + h q * WaveFront.partialV g q := heval
    rw [hstep, hgV q]; ring
  have hUU : WaveFront.partialU (WaveFront.partialU (fun q ↦ g q * h q)) p =
      2 * c₀ * WaveFront.partialU h p := by
    rw [hmulU]
    have hd := (((hg_diff p).hasFDerivAt.fun_mul (hhU_diff p).hasFDerivAt).fun_add
      ((hh_diff p).hasFDerivAt.const_mul c₀)).fderiv
    have heval := DFunLike.congr_fun hd (EuclideanSpace.single 0 1)
    simp only [add_apply, smul_apply, smul_eq_mul] at heval
    have hstep : WaveFront.partialU (fun q ↦ g q * WaveFront.partialU h q + c₀ * h q) p =
        g p * WaveFront.partialU (WaveFront.partialU h) p +
          WaveFront.partialU h p * WaveFront.partialU g p + c₀ * WaveFront.partialU h p := heval
    rw [hstep, hgp, hgU p]; ring
  have hVV : WaveFront.partialV (WaveFront.partialV (fun q ↦ g q * h q)) p =
      2 * c₁ * WaveFront.partialV h p := by
    rw [hmulV]
    have hd := (((hg_diff p).hasFDerivAt.fun_mul (hhV_diff p).hasFDerivAt).fun_add
      ((hh_diff p).hasFDerivAt.const_mul c₁)).fderiv
    have heval := DFunLike.congr_fun hd (EuclideanSpace.single 1 1)
    simp only [add_apply, smul_apply, smul_eq_mul] at heval
    have hstep : WaveFront.partialV (fun q ↦ g q * WaveFront.partialV h q + c₁ * h q) p =
        g p * WaveFront.partialV (WaveFront.partialV h) p +
          WaveFront.partialV h p * WaveFront.partialV g p + c₁ * WaveFront.partialV h p := heval
    rw [hstep, hgp, hgV p]; ring
  have hUV : WaveFront.partialU (WaveFront.partialV (fun q ↦ g q * h q)) p =
      c₀ * WaveFront.partialV h p + c₁ * WaveFront.partialU h p := by
    rw [hmulV]
    have hd := (((hg_diff p).hasFDerivAt.fun_mul (hhV_diff p).hasFDerivAt).fun_add
      ((hh_diff p).hasFDerivAt.const_mul c₁)).fderiv
    have heval := DFunLike.congr_fun hd (EuclideanSpace.single 0 1)
    simp only [add_apply, smul_apply, smul_eq_mul] at heval
    have hstep : WaveFront.partialU (fun q ↦ g q * WaveFront.partialV h q + c₁ * h q) p =
        g p * WaveFront.partialU (WaveFront.partialV h) p +
          WaveFront.partialV h p * WaveFront.partialU g p + c₁ * WaveFront.partialU h p := heval
    rw [hstep, hgp, hgU p]; ring
  have hβ_ne : WaveFront.partialU h p ≠ 0 ∨ WaveFront.partialV h p ≠ 0 :=
    (WaveFront.fderiv_ne_zero_iff_partialU_or_partialV h p).mp hh_fderiv_ne
  obtain ⟨v, hv⟩ := exists_bilinear_ne_zero hc_ne hβ_ne
  refine ⟨v, ?_⟩
  rw [hprod_eq, secondFundForm_def, hUU, hVV, hUV]
  have hfac : 2 * c₀ * WaveFront.partialU h p * v 0 ^ 2 +
      2 * (c₀ * WaveFront.partialV h p + c₁ * WaveFront.partialU h p) * v 0 * v 1 +
      2 * c₁ * WaveFront.partialV h p * v 1 ^ 2 =
      2 * ((c₀ * v 0 + c₁ * v 1) *
        (WaveFront.partialU h p * v 0 + WaveFront.partialV h p * v 1)) := by ring
  rw [hfac]
  exact mul_ne_zero two_ne_zero hv

/-- Under good position, the second fundamental form of `outerOvalFn` does not vanish identically
at any point of its zero locus `{f = 0}`. -/
theorem exists_secondFundForm_ne_zero_on_zeroLocus {m n : ℕ} {a b : ℝ}
    {aPts : Fin m → ℝ} {bPts : Fin n → ℝ}
    (hgood : InGoodPosition (outerOvalLines a b aPts bPts)) {p : ℝ²}
    (hp : outerOvalFn a b aPts bPts p = 0) :
    ∃ v : ℝ², secondFundForm (outerOvalFn a b aPts bPts) p v ≠ 0 := by
  have hfun : outerOvalFn a b aPts bPts = fun q : ℝ² ↦
      MvPolynomial.eval (fun k : Fin 2 ↦ q k) (∏ i, outerOvalLines a b aPts bPts i) := by
    funext q; rw [outerOvalFn_def, outerOvalPoly_def]
  rw [hfun] at hp ⊢
  exact exists_secondFundForm_ne_zero_of_inGoodPosition hgood hp

private lemma contDiff_univariate_poly {k : WithTop ℕ∞} (P : ℝ[X]) :
    ContDiff ℝ k (fun x : ℝ ↦ P.eval x) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => simpa [eval_add] using ihp.add ihq
  | monomial n c =>
    have hfun : (fun x : ℝ ↦ (monomial n c).eval x) = fun x : ℝ ↦ c * x ^ n := by
      funext x; simp [eval_monomial]
    rw [hfun]; exact contDiff_const.mul (contDiff_id.pow n)

/-- The Hessian function `hessianFunc (outerOvalFn a b aPts bPts)` is smooth of arbitrary
order. -/
theorem contDiff_hessianFunc_outerOvalFn {k : WithTop ℕ∞} (a b : ℝ) {m n : ℕ}
    (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) :
    ContDiff ℝ k (hessianFunc (outerOvalFn a b aPts bPts)) := by
  have hfun : hessianFunc (outerOvalFn a b aPts bPts) = fun p : ℝ² ↦
      (outerOvalBeta aPts bPts).eval (EuclideanSpace.proj (0 : Fin 2) p) *
        (EuclideanSpace.proj (1 : Fin 2) p -
          (a + b) / 2 * EuclideanSpace.proj (0 : Fin 2) p) ^ 2 +
        (outerOvalAlpha a b aPts bPts).eval (EuclideanSpace.proj (0 : Fin 2) p) := by
    funext p; exact hessianFunc_outerOvalFn a b aPts bPts p
  rw [hfun]
  have h0 : ContDiff ℝ k (EuclideanSpace.proj (0 : Fin 2) : ℝ² → ℝ) :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ k (EuclideanSpace.proj (1 : Fin 2) : ℝ² → ℝ) :=
    (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ).contDiff
  exact (((contDiff_univariate_poly _).comp h0).mul
    ((h1.sub (contDiff_const.mul h0)).pow 2)).add ((contDiff_univariate_poly _).comp h0)

/-- Exact $y$-partial derivative of `hessianFunc (outerOvalFn a b aPts bPts)`. -/
theorem partialV_hessianFunc_outerOvalFn (a b : ℝ) {m n : ℕ}
    (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) (p : ℝ²) :
    WaveFront.partialV (hessianFunc (outerOvalFn a b aPts bPts)) p =
      2 * (outerOvalBeta aPts bPts).eval (p 0) * (p 1 - (a + b) / 2 * p 0) := by
  have hdiff : Differentiable ℝ (hessianFunc (outerOvalFn a b aPts bPts)) :=
    (contDiff_hessianFunc_outerOvalFn (k := 1) a b aPts bPts).differentiable one_ne_zero
  rw [WaveFront.partialV_eq_deriv (hdiff p)]
  have hslice : (fun v : ℝ ↦ hessianFunc (outerOvalFn a b aPts bPts) (toLp 2 ![p 0, v])) =
      fun v : ℝ ↦ (outerOvalBeta aPts bPts).eval (p 0) * (v - (a + b) / 2 * p 0) ^ 2 +
        (outerOvalAlpha a b aPts bPts).eval (p 0) := by
    funext v; rw [hessianFunc_outerOvalFn]; simp
  rw [hslice]
  have hlin : HasDerivAt (fun v : ℝ ↦ v - (a + b) / 2 * p 0) 1 (p 1) :=
    (hasDerivAt_id (p 1)).sub_const _
  have hsq : HasDerivAt (fun v : ℝ ↦ (v - (a + b) / 2 * p 0) ^ 2)
      (2 * (p 1 - (a + b) / 2 * p 0) ^ (2 - 1) * 1) (p 1) := hlin.fun_pow 2
  rw [((hsq.const_mul ((outerOvalBeta aPts bPts).eval (p 0))).add_const _).deriv]
  ring

/-- Exact $x$-partial derivative of `hessianFunc (outerOvalFn a b aPts bPts)`. -/
theorem partialU_hessianFunc_outerOvalFn (a b : ℝ) {m n : ℕ}
    (aPts : Fin m → ℝ) (bPts : Fin n → ℝ) (p : ℝ²) :
    WaveFront.partialU (hessianFunc (outerOvalFn a b aPts bPts)) p =
      (outerOvalBeta aPts bPts).derivative.eval (p 0) * (p 1 - (a + b) / 2 * p 0) ^ 2 -
        (a + b) * (outerOvalBeta aPts bPts).eval (p 0) * (p 1 - (a + b) / 2 * p 0) +
        (outerOvalAlpha a b aPts bPts).derivative.eval (p 0) := by
  have hdiff : Differentiable ℝ (hessianFunc (outerOvalFn a b aPts bPts)) :=
    (contDiff_hessianFunc_outerOvalFn (k := 1) a b aPts bPts).differentiable one_ne_zero
  rw [WaveFront.partialU_eq_deriv (hdiff p)]
  have hslice : (fun u : ℝ ↦ hessianFunc (outerOvalFn a b aPts bPts) (toLp 2 ![u, p 1])) =
      fun u : ℝ ↦ (outerOvalBeta aPts bPts).eval u * (p 1 - (a + b) / 2 * u) ^ 2 +
        (outerOvalAlpha a b aPts bPts).eval u := by
    funext u; rw [hessianFunc_outerOvalFn]; simp
  rw [hslice]
  have hlin : HasDerivAt (fun u : ℝ ↦ p 1 - (a + b) / 2 * u) (-((a + b) / 2)) (p 0) := by
    simpa using ((hasDerivAt_id (p 0)).const_mul ((a + b) / 2)).const_sub (p 1)
  have hsq : HasDerivAt (fun u : ℝ ↦ (p 1 - (a + b) / 2 * u) ^ 2)
      (2 * (p 1 - (a + b) / 2 * p 0) ^ (2 - 1) * -((a + b) / 2)) (p 0) := hlin.fun_pow 2
  have hmul := ((outerOvalBeta aPts bPts).hasDerivAt (p 0)).fun_mul hsq
  rw [(hmul.fun_add ((outerOvalAlpha a b aPts bPts).hasDerivAt (p 0))).deriv]
  ring

/-- Non-singularity of the Hessian curve at every point of `hessianCurve f ∩ {f = 0}`. -/
theorem fderiv_hessianFunc_outerOvalFn_ne_zero_on_inter {m n : ℕ} (hmn : 1 ≤ m + n)
    {a b : ℝ} (hab : a ≠ b) {aPts : Fin m → ℝ} {bPts : Fin n → ℝ}
    (ha_anti : StrictAnti aPts) (ha_neg : ∀ i, aPts i < 0)
    (hb_mono : StrictMono bPts) (hb_pos : ∀ j, 0 < bPts j)
    (hgood : InGoodPosition (outerOvalLines a b aPts bPts))
    {p : ℝ²} (hp_hess : p ∈ hessianCurve (outerOvalFn a b aPts bPts))
    (hp_zero : outerOvalFn a b aPts bPts p = 0) :
    fderiv ℝ (hessianFunc (outerOvalFn a b aPts bPts)) p ≠ 0 := by
  have hp_inter : p ∈ hessianCurve (outerOvalFn a b aPts bPts) ∩
      inflexionCurve (outerOvalFn a b aPts bPts) := by
    rw [inflexionCurve_outerOvalFn hmn hab ha_anti ha_neg hb_mono hb_pos]
    exact ⟨hp_hess, hp_zero⟩
  rw [mem_hessianCurve_inter_inflexionCurve_outerOvalFn_iff hmn hab ha_anti ha_neg hb_mono hb_pos]
    at hp_inter
  rw [WaveFront.fderiv_ne_zero_iff_partialU_or_partialV]
  rcases hp_inter with ⟨k, rfl⟩ | ⟨hp1, hd0⟩
  · left
    rw [partialU_hessianFunc_outerOvalFn]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_self,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
    have hα_deriv : (outerOvalAlpha a b aPts bPts).derivative.eval (outerOvalRoots aPts bPts k) =
        -((a - b) ^ 2 / 2) *
          (outerOvalQ aPts bPts).derivative.eval (outerOvalRoots aPts bPts k) *
          (X ^ 2 * outerOvalQ aPts bPts).derivative.derivative.eval
            (outerOvalRoots aPts bPts k) := by
      rw [outerOvalAlpha_def, mul_assoc, derivative_mul, derivative_neg, derivative_C, neg_zero,
        zero_mul, zero_add, derivative_mul]
      simp only [eval_mul, eval_neg, eval_C, eval_add, outerOvalQ_eval_outerOvalRoots, zero_mul,
        add_zero]
      ring
    rw [hα_deriv]
    have hc_ne : -((a - b) ^ 2 / 2) ≠ 0 := by
      have hsq : (a - b) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hab)
      intro h0; exact hsq (by linarith)
    have hQd_ne := (outerOvalQ_roots_and_simple ha_anti ha_neg hb_mono hb_pos).2 k
    have hR2_ne :=
      (inGoodPosition_outerOvalLines_iff hab ha_anti ha_neg hb_mono hb_pos).mp hgood k
    exact mul_ne_zero (mul_ne_zero hc_ne hQd_ne) hR2_ne
  · right
    rw [partialV_hessianFunc_outerOvalFn]
    have hβ_ne : (outerOvalBeta aPts bPts).eval (p 0) ≠ 0 :=
      ne_of_lt (outerOvalBeta_neg hmn ha_anti ha_neg hb_mono hb_pos (p 0))
    obtain ⟨ξ, -, hξ_nz, -, hξ_all, -⟩ :=
      exists_strictMono_roots_X_mul_Q_deriv ha_anti ha_neg hb_mono hb_pos
    obtain ⟨k, hk⟩ := (hξ_all (p 0)).mp hd0
    have hp0_ne : p 0 ≠ 0 := hk ▸ hξ_nz k
    have hdiff_ne : p 1 - (a + b) / 2 * p 0 ≠ 0 := by
      rcases hp1 with hp1 | hp1 <;> rw [hp1]
      · have : a * p 0 - (a + b) / 2 * p 0 = (a - b) / 2 * p 0 := by ring
        rw [this]
        exact mul_ne_zero (div_ne_zero (sub_ne_zero.mpr hab) two_ne_zero) hp0_ne
      · have : b * p 0 - (a + b) / 2 * p 0 = -((a - b) / 2 * p 0) := by ring
        rw [this]
        exact neg_ne_zero.mpr (mul_ne_zero (div_ne_zero (sub_ne_zero.mpr hab) two_ne_zero) hp0_ne)
    exact mul_ne_zero (mul_ne_zero two_ne_zero hβ_ne) hdiff_ne

/-- Counterexample showing that at the vertical-line parabolic-inflexion point `p = (1, 0)` of
the good-position outer-oval arrangement `m = 1, n = 1, a = 1, b = -1, a_1 = -1, b_1 = 1`, the
$y$-partial derivative of `hessianFunc f` vanishes while the $x$-partial derivative equals
`α'(1) = -40 ≠ 0`. -/
theorem erratum_lemma6_partialY_counterexample :
    let aPts : Fin 1 → ℝ := ![-1]
    let bPts : Fin 1 → ℝ := ![1]
    let p : ℝ² := toLp 2 ![1, 0]
    1 ≤ 1 + 1 ∧ (1 : ℝ) ≠ -1 ∧ StrictAnti aPts ∧ (∀ i, aPts i < 0) ∧
      StrictMono bPts ∧ (∀ j, 0 < bPts j) ∧
      InGoodPosition (outerOvalLines 1 (-1) aPts bPts) ∧
      p ∈ hessianCurve (outerOvalFn 1 (-1) aPts bPts) ∩
        inflexionCurve (outerOvalFn 1 (-1) aPts bPts) ∧
      WaveFront.partialV (hessianFunc (outerOvalFn 1 (-1) aPts bPts)) p = 0 ∧
      WaveFront.partialU (hessianFunc (outerOvalFn 1 (-1) aPts bPts)) p =
        (outerOvalAlpha 1 (-1) aPts bPts).derivative.eval 1 ∧
      (outerOvalAlpha 1 (-1) aPts bPts).derivative.eval 1 ≠ 0 ∧
      WaveFront.partialV (hessianFunc (outerOvalFn 1 (-1) aPts bPts)) p ≠
        (outerOvalAlpha 1 (-1) aPts bPts).derivative.eval 1 := by
  intro aPts bPts p
  have hab : (1 : ℝ) ≠ -1 := by norm_num
  have ha_anti : StrictAnti aPts := fun i j hij ↦ by omega
  have ha_neg : ∀ i, aPts i < 0 := fun i ↦ by fin_cases i; norm_num [aPts]
  have hb_mono : StrictMono bPts := fun i j hij ↦ by omega
  have hb_pos : ∀ j, 0 < bPts j := fun j ↦ by fin_cases j; norm_num [bPts]
  have hQ_eq : outerOvalQ aPts bPts = (X + 1) * (X - 1) := by
    rw [outerOvalQ_def]; simp [aPts, bPts, sub_neg_eq_add]
  have hQ1 : (outerOvalQ aPts bPts).derivative = C 2 * X := by
    rw [hQ_eq, derivative_mul, derivative_add, derivative_sub, derivative_X, derivative_one]
    have hC2 : (C 2 : ℝ[X]) = 2 := map_ofNat C 2
    rw [hC2]; ring
  have hQ2 : (outerOvalQ aPts bPts).derivative.derivative = C 2 := by
    rw [hQ1, derivative_C_mul, derivative_X, mul_one]
  have hR2 : ∀ x : ℝ, (X ^ 2 * outerOvalQ aPts bPts).derivative.derivative.eval x =
      12 * x ^ 2 - 2 := by
    intro x
    have h := congr_arg (eval x) (second_derivative_X_sq_mul (outerOvalQ aPts bPts))
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow] at h
    rw [h, hQ2, hQ1, hQ_eq]; simp; ring
  have hgp : InGoodPosition (outerOvalLines 1 (-1) aPts bPts) := by
    rw [inGoodPosition_outerOvalLines_iff_aPts_bPts hab ha_anti ha_neg hb_mono hb_pos]
    exact ⟨fun i ↦ by fin_cases i; rw [hR2]; norm_num [aPts],
      fun j ↦ by fin_cases j; rw [hR2]; norm_num [bPts]⟩
  have hp_inter : p ∈ hessianCurve (outerOvalFn 1 (-1) aPts bPts) ∩
      inflexionCurve (outerOvalFn 1 (-1) aPts bPts) := by
    rw [mem_hessianCurve_inter_inflexionCurve_outerOvalFn_iff (by omega) hab ha_anti ha_neg
      hb_mono hb_pos]
    left
    refine ⟨Fin.natAdd 1 0, ?_⟩
    rw [outerOvalRoots_natAdd]
    ext i; fin_cases i <;> simp [p, bPts]
  have hV0 : WaveFront.partialV (hessianFunc (outerOvalFn 1 (-1) aPts bPts)) p = 0 := by
    rw [partialV_hessianFunc_outerOvalFn]
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hU_eq : WaveFront.partialU (hessianFunc (outerOvalFn 1 (-1) aPts bPts)) p =
      (outerOvalAlpha 1 (-1) aPts bPts).derivative.eval 1 := by
    rw [partialU_hessianFunc_outerOvalFn]
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hαd_val : (outerOvalAlpha 1 (-1) aPts bPts).derivative.eval 1 = -40 := by
    rw [outerOvalAlpha_def, mul_assoc, derivative_mul, derivative_neg, derivative_C, neg_zero,
      zero_mul, zero_add, derivative_mul]
    simp only [eval_mul, eval_neg, eval_C, eval_add]
    have hQ_at1 : (outerOvalQ aPts bPts).eval 1 = 0 := by rw [hQ_eq]; simp
    rw [hQ_at1, hQ1, hR2]
    simp; norm_num
  have hαd_ne : (outerOvalAlpha 1 (-1) aPts bPts).derivative.eval 1 ≠ 0 := by
    rw [hαd_val]; norm_num
  refine ⟨by omega, hab, ha_anti, ha_neg, hb_mono, hb_pos, hgp, hp_inter, hV0, hU_eq, hαd_ne, ?_⟩
  rw [hV0, hαd_val]; norm_num

/-! ### 3. Reduced 4-jet non-squareness and Lemma `\label{lem6}` -/

private def shearEquiv (s : ℝ) : ℝ² ≃ᵃ[ℝ] ℝ² :=
  LinearEquiv.toAffineEquiv
    { toFun := fun q ↦ toLp 2 ![q 0, q 1 + s * q 0]
      invFun := fun q ↦ toLp 2 ![q 0, q 1 - s * q 0]
      left_inv := fun q ↦ by ext i; fin_cases i <;> simp
      right_inv := fun q ↦ by ext i; fin_cases i <;> simp
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp; ring }

private lemma not_isSquare_reducedFourJet_of_comp_affineEquiv {f : ℝ² → ℝ} (hf : ContDiff ℝ 4 f)
    (T : ℝ² ≃ᵃ[ℝ] ℝ²) (p : ℝ²)
    (h : ¬ IsSquare (reducedFourJet (fun q ↦ f (T q)) p) ∧
      ¬ IsSquare (-reducedFourJet (fun q ↦ f (T q)) p)) :
    ¬ IsSquare (reducedFourJet f (T p)) ∧ ¬ IsSquare (-reducedFourJet f (T p)) := by
  have heq := reducedFourJet_comp_affineEquiv hf T p
  dsimp only at heq
  refine ⟨fun ⟨R, hR⟩ ↦ h.1 ⟨MvPolynomial.linearSubst _ R, by rw [heq, hR, map_mul]⟩,
    fun ⟨R, hR⟩ ↦ h.2 ⟨MvPolynomial.linearSubst _ R, by rw [heq, ← map_neg, hR, map_mul]⟩⟩

private lemma coeff_reducedFourJet_expFin2 (g : ℝ² → ℝ) (p : ℝ²) {a b : ℕ}
    (h2 : 2 ≤ a + b) (h4 : a + b ≤ 4) :
    (reducedFourJet g p).coeff (expFin2 a b) =
      iterPartialUV a b g p / ((Nat.factorial a * Nat.factorial b : ℕ) : ℝ) := by
  rw [coeff_reducedFourJet]
  have h0 : expFin2 a b 0 = a := by simp [expFin2_def]
  have h1 : expFin2 a b 1 = b := by simp [expFin2_def]
  rw [h0, h1, ite_eq_left_iff.mpr fun h ↦ (h ⟨h2, h4⟩).elim]

private lemma partialU_iterate_quadY (P₂ P₁ P₀ : ℝ[X]) :
    ∀ a : ℕ, WaveFront.partialU^[a]
      (fun q : ℝ² ↦ q 1 ^ 2 * P₂.eval (q 0) + q 1 * P₁.eval (q 0) + P₀.eval (q 0)) =
      fun q : ℝ² ↦ q 1 ^ 2 * (Polynomial.derivative^[a] P₂).eval (q 0) +
        q 1 * (Polynomial.derivative^[a] P₁).eval (q 0) +
        (Polynomial.derivative^[a] P₀).eval (q 0)
  | 0 => rfl
  | a + 1 => by
    rw [Function.iterate_succ_apply', partialU_iterate_quadY P₂ P₁ P₀ a]
    funext q
    set Q₂ := Polynomial.derivative^[a] P₂
    set Q₁ := Polynomial.derivative^[a] P₁
    set Q₀ := Polynomial.derivative^[a] P₀
    have hc0 : Differentiable ℝ (fun r : ℝ² ↦ r 0) :=
      (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).differentiable
    have hc1 : Differentiable ℝ (fun r : ℝ² ↦ r 1) :=
      (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ).differentiable
    have hdiff : Differentiable ℝ
        (fun r : ℝ² ↦ r 1 ^ 2 * Q₂.eval (r 0) + r 1 * Q₁.eval (r 0) + Q₀.eval (r 0)) :=
      (((hc1.pow 2).mul (Q₂.differentiable.comp hc0)).add
        (hc1.mul (Q₁.differentiable.comp hc0))).add (Q₀.differentiable.comp hc0)
    rw [WaveFront.partialU_eq_deriv (hdiff q)]
    have hslice :
        (fun u : ℝ ↦ (toLp 2 ![u, q 1] : ℝ²) 1 ^ 2 * Q₂.eval ((toLp 2 ![u, q 1] : ℝ²) 0) +
          (toLp 2 ![u, q 1] : ℝ²) 1 * Q₁.eval ((toLp 2 ![u, q 1] : ℝ²) 0) +
          Q₀.eval ((toLp 2 ![u, q 1] : ℝ²) 0)) =
        fun u : ℝ ↦ q 1 ^ 2 * Q₂.eval u + q 1 * Q₁.eval u + Q₀.eval u := by
      funext u; simp
    rw [hslice, ((((Q₂.hasDerivAt (q 0)).const_mul (q 1 ^ 2)).fun_add
      ((Q₁.hasDerivAt (q 0)).const_mul (q 1))).fun_add (Q₀.hasDerivAt (q 0))).deriv]
    simp only [Q₂, Q₁, Q₀, Function.iterate_succ_apply']

private lemma partialV_quadY (P₂ P₁ P₀ : ℝ[X]) :
    WaveFront.partialV
      (fun q : ℝ² ↦ q 1 ^ 2 * P₂.eval (q 0) + q 1 * P₁.eval (q 0) + P₀.eval (q 0)) =
      fun q : ℝ² ↦ q 1 ^ 2 * (0 : ℝ[X]).eval (q 0) +
        q 1 * (C 2 * P₂).eval (q 0) + P₁.eval (q 0) := by
  funext q
  have hc0 : Differentiable ℝ (fun r : ℝ² ↦ r 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).differentiable
  have hc1 : Differentiable ℝ (fun r : ℝ² ↦ r 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ).differentiable
  have hdiff : Differentiable ℝ
      (fun r : ℝ² ↦ r 1 ^ 2 * P₂.eval (r 0) + r 1 * P₁.eval (r 0) + P₀.eval (r 0)) :=
    (((hc1.pow 2).mul (P₂.differentiable.comp hc0)).add
      (hc1.mul (P₁.differentiable.comp hc0))).add (P₀.differentiable.comp hc0)
  rw [WaveFront.partialV_eq_deriv (hdiff q)]
  have hslice : (fun v : ℝ ↦ (toLp 2 ![q 0, v] : ℝ²) 1 ^ 2 * P₂.eval ((toLp 2 ![q 0, v] : ℝ²) 0) +
      (toLp 2 ![q 0, v] : ℝ²) 1 * P₁.eval ((toLp 2 ![q 0, v] : ℝ²) 0) +
      P₀.eval ((toLp 2 ![q 0, v] : ℝ²) 0)) =
      fun v : ℝ ↦ v ^ 2 * P₂.eval (q 0) + v * P₁.eval (q 0) + P₀.eval (q 0) := by
    funext v; simp
  rw [hslice]
  have hd1 : HasDerivAt (fun v : ℝ ↦ v ^ 2 * P₂.eval (q 0)) (2 * q 1 * P₂.eval (q 0)) (q 1) := by
    simpa using (hasDerivAt_pow 2 (q 1)).mul_const (P₂.eval (q 0))
  have hd2 : HasDerivAt (fun v : ℝ ↦ v * P₁.eval (q 0)) (P₁.eval (q 0)) (q 1) := by
    simpa using (hasDerivAt_id (q 1)).mul_const (P₁.eval (q 0))
  rw [((hd1.fun_add hd2).add_const (P₀.eval (q 0))).deriv]
  simp; ring

private lemma iterPartialUV_quadY_at_zero (P₂ P₁ P₀ : ℝ[X]) (a : ℕ) (x₀ : ℝ) :
    let g : ℝ² → ℝ := fun q ↦ q 1 ^ 2 * P₂.eval (q 0) + q 1 * P₁.eval (q 0) + P₀.eval (q 0)
    iterPartialUV a 0 g (toLp 2 ![x₀, 0]) = (Polynomial.derivative^[a] P₀).eval x₀ ∧
    iterPartialUV a 1 g (toLp 2 ![x₀, 0]) = (Polynomial.derivative^[a] P₁).eval x₀ ∧
    iterPartialUV a 2 g (toLp 2 ![x₀, 0]) = 2 * (Polynomial.derivative^[a] P₂).eval x₀ ∧
    iterPartialUV a 4 g (toLp 2 ![x₀, 0]) = 0 := by
  intro g
  have hV1 : WaveFront.partialV^[1] g =
      fun q : ℝ² ↦ q 1 ^ 2 * (0 : ℝ[X]).eval (q 0) + q 1 * (C 2 * P₂).eval (q 0) +
        P₁.eval (q 0) := partialV_quadY P₂ P₁ P₀
  have hV2 : WaveFront.partialV^[2] g =
      fun q : ℝ² ↦ q 1 ^ 2 * (0 : ℝ[X]).eval (q 0) + q 1 * (0 : ℝ[X]).eval (q 0) +
        (C 2 * P₂).eval (q 0) := by
    rw [Function.iterate_succ_apply', hV1, partialV_quadY]; simp
  have hV3 : WaveFront.partialV^[3] g =
      fun q : ℝ² ↦ q 1 ^ 2 * (0 : ℝ[X]).eval (q 0) + q 1 * (0 : ℝ[X]).eval (q 0) +
        (0 : ℝ[X]).eval (q 0) := by
    rw [Function.iterate_succ_apply', hV2, partialV_quadY]; simp
  have hV4 : WaveFront.partialV^[4] g =
      fun q : ℝ² ↦ q 1 ^ 2 * (0 : ℝ[X]).eval (q 0) + q 1 * (0 : ℝ[X]).eval (q 0) +
        (0 : ℝ[X]).eval (q 0) := by
    rw [Function.iterate_succ_apply', hV3, partialV_quadY]; simp
  have hderiv_C2 : ∀ k : ℕ, Polynomial.derivative^[k] (C 2 * P₂) =
      C 2 * Polynomial.derivative^[k] P₂ := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, derivative_C_mul, Function.iterate_succ_apply']
  have hderiv_zero : ∀ k : ℕ, Polynomial.derivative^[k] (0 : ℝ[X]) = 0 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, derivative_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [iterPartialUV_def, Function.iterate_zero_apply, partialU_iterate_quadY]; simp
  · rw [iterPartialUV_def, hV1, partialU_iterate_quadY]; simp
  · rw [iterPartialUV_def, hV2, partialU_iterate_quadY, hderiv_C2]; simp
  · rw [iterPartialUV_def, hV4, partialU_iterate_quadY, hderiv_zero]; simp

private lemma not_isSquare_reducedFourJet_vertical {m n : ℕ} {a b : ℝ}
    {aPts : Fin m → ℝ} {bPts : Fin n → ℝ}
    (ha_anti : StrictAnti aPts) (ha_neg : ∀ i, aPts i < 0)
    (hb_mono : StrictMono bPts) (hb_pos : ∀ j, 0 < bPts j) (k : Fin (m + n)) :
    let p : ℝ² := toLp 2 ![outerOvalRoots aPts bPts k, (a + b) / 2 * outerOvalRoots aPts bPts k]
    ¬ IsSquare (reducedFourJet (outerOvalFn a b aPts bPts) p) ∧
      ¬ IsSquare (-reducedFourJet (outerOvalFn a b aPts bPts) p) := by
  intro p
  set x₀ := outerOvalRoots aPts bPts k
  set Q := outerOvalQ aPts bPts
  let T := shearEquiv ((a + b) / 2)
  have hTp : T (toLp 2 ![x₀, 0]) = p := by
    ext i; fin_cases i <;> simp [T, shearEquiv, p, x₀]
  rw [← hTp]
  refine not_isSquare_reducedFourJet_of_comp_affineEquiv
    (contDiff_outerOvalFn a b aPts bPts) T _ ?_
  let P₀ : ℝ[X] := -(C ((a - b) ^ 2 / 4) * X ^ 2 * Q)
  have hg_eq : (fun q : ℝ² ↦ outerOvalFn a b aPts bPts (T q)) =
      fun q : ℝ² ↦ q 1 ^ 2 * Q.eval (q 0) + q 1 * (0 : ℝ[X]).eval (q 0) + P₀.eval (q 0) := by
    funext q
    rw [outerOvalFn_apply]
    simp only [T, shearEquiv, LinearEquiv.coe_toAffineEquiv, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, P₀, eval_zero, eval_neg, eval_mul, eval_C, eval_pow, eval_X, Q]
    ring
  rw [hg_eq]
  have h00 : (reducedFourJet
      (fun q : ℝ² ↦ q 1 ^ 2 * Q.eval (q 0) + q 1 * (0 : ℝ[X]).eval (q 0) + P₀.eval (q 0))
      (toLp 2 ![x₀, 0])).coeff 0 = 0 := by
    rw [coeff_reducedFourJet]; simp
  have h02 : (reducedFourJet
      (fun q : ℝ² ↦ q 1 ^ 2 * Q.eval (q 0) + q 1 * (0 : ℝ[X]).eval (q 0) + P₀.eval (q 0))
      (toLp 2 ![x₀, 0])).coeff (expFin2 0 2) = 0 := by
    rw [coeff_reducedFourJet_expFin2 _ _ (by omega) (by omega),
      (iterPartialUV_quadY_at_zero Q 0 P₀ 0 x₀).2.2.1]
    simp [Q, x₀, outerOvalQ_eval_outerOvalRoots]
  have h04 : (reducedFourJet
      (fun q : ℝ² ↦ q 1 ^ 2 * Q.eval (q 0) + q 1 * (0 : ℝ[X]).eval (q 0) + P₀.eval (q 0))
      (toLp 2 ![x₀, 0])).coeff (expFin2 0 4) = 0 := by
    rw [coeff_reducedFourJet_expFin2 _ _ (by omega) (by omega),
      (iterPartialUV_quadY_at_zero Q 0 P₀ 0 x₀).2.2.2]
    simp
  have h12 : (reducedFourJet
      (fun q : ℝ² ↦ q 1 ^ 2 * Q.eval (q 0) + q 1 * (0 : ℝ[X]).eval (q 0) + P₀.eval (q 0))
      (toLp 2 ![x₀, 0])).coeff (expFin2 1 2) ≠ 0 := by
    rw [coeff_reducedFourJet_expFin2 _ _ (by omega) (by omega),
      (iterPartialUV_quadY_at_zero Q 0 P₀ 1 x₀).2.2.1]
    simp only [Function.iterate_one, Nat.factorial_one, Nat.factorial_two, one_mul,
      Nat.cast_ofNat]
    have hQd_ne : Q.derivative.eval x₀ ≠ 0 :=
      (outerOvalQ_roots_and_simple ha_anti ha_neg hb_mono hb_pos).2 k
    intro h0
    exact hQd_ne (by linarith)
  exact not_isSquare_of_coeff_one_two_ne_zero h00 h02 h04 h12

private lemma not_isSquare_reducedFourJet_slanted {m n : ℕ} {a b : ℝ} (hab : a ≠ b)
    {aPts : Fin m → ℝ} {bPts : Fin n → ℝ} {x₀ : ℝ}
    (hx₀_dd : (X * outerOvalQ aPts bPts).derivative.derivative.eval x₀ ≠ 0) :
    let p : ℝ² := toLp 2 ![x₀, a * x₀]
    ¬ IsSquare (reducedFourJet (outerOvalFn a b aPts bPts) p) ∧
      ¬ IsSquare (-reducedFourJet (outerOvalFn a b aPts bPts) p) := by
  intro p
  set Q := outerOvalQ aPts bPts
  let T := shearEquiv a
  have hTp : T (toLp 2 ![x₀, 0]) = p := by
    ext i; fin_cases i <;> simp [T, shearEquiv, p]
  rw [← hTp]
  refine not_isSquare_reducedFourJet_of_comp_affineEquiv
    (contDiff_outerOvalFn a b aPts bPts) T _ ?_
  let P₁ : ℝ[X] := C (a - b) * (X * Q)
  have hg_eq : (fun q : ℝ² ↦ outerOvalFn a b aPts bPts (T q)) =
      fun q : ℝ² ↦ q 1 ^ 2 * Q.eval (q 0) + q 1 * P₁.eval (q 0) + (0 : ℝ[X]).eval (q 0) := by
    funext q
    rw [outerOvalFn_apply]
    simp only [T, shearEquiv, LinearEquiv.coe_toAffineEquiv, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, P₁, eval_zero, eval_mul, eval_C, eval_X, Q]
    ring
  rw [hg_eq]
  have h00 : (reducedFourJet
      (fun q : ℝ² ↦ q 1 ^ 2 * Q.eval (q 0) + q 1 * P₁.eval (q 0) + (0 : ℝ[X]).eval (q 0))
      (toLp 2 ![x₀, 0])).coeff 0 = 0 := by
    rw [coeff_reducedFourJet]; simp
  have h20 : (reducedFourJet
      (fun q : ℝ² ↦ q 1 ^ 2 * Q.eval (q 0) + q 1 * P₁.eval (q 0) + (0 : ℝ[X]).eval (q 0))
      (toLp 2 ![x₀, 0])).coeff (expFin2 2 0) = 0 := by
    rw [coeff_reducedFourJet_expFin2 _ _ (by omega) (by omega),
      (iterPartialUV_quadY_at_zero Q P₁ 0 2 x₀).1]
    simp
  have h40 : (reducedFourJet
      (fun q : ℝ² ↦ q 1 ^ 2 * Q.eval (q 0) + q 1 * P₁.eval (q 0) + (0 : ℝ[X]).eval (q 0))
      (toLp 2 ![x₀, 0])).coeff (expFin2 4 0) = 0 := by
    rw [coeff_reducedFourJet_expFin2 _ _ (by omega) (by omega),
      (iterPartialUV_quadY_at_zero Q P₁ 0 4 x₀).1]
    simp
  have h21 : (reducedFourJet
      (fun q : ℝ² ↦ q 1 ^ 2 * Q.eval (q 0) + q 1 * P₁.eval (q 0) + (0 : ℝ[X]).eval (q 0))
      (toLp 2 ![x₀, 0])).coeff (expFin2 2 1) ≠ 0 := by
    rw [coeff_reducedFourJet_expFin2 _ _ (by omega) (by omega),
      (iterPartialUV_quadY_at_zero Q P₁ 0 2 x₀).2.1]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, P₁, derivative_C_mul,
      eval_mul, eval_C, Nat.factorial_two, Nat.factorial_one, mul_one, Nat.cast_ofNat]
    exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab) hx₀_dd) two_ne_zero
  exact not_isSquare_of_coeff_two_one_ne_zero h00 h20 h40 h21

/-- Under good position, every point in `hessianCurve f ∩ inflexionCurve f` is a special parabolic
point of `outerOvalFn`. -/
theorem isSpecialParabolicPointAt_of_mem_inter_outerOvalFn {m n : ℕ} (hmn : 1 ≤ m + n)
    {a b : ℝ} (hab : a ≠ b) {aPts : Fin m → ℝ} {bPts : Fin n → ℝ}
    (ha_anti : StrictAnti aPts) (ha_neg : ∀ i, aPts i < 0)
    (hb_mono : StrictMono bPts) (hb_pos : ∀ j, 0 < bPts j)
    (hgood : InGoodPosition (outerOvalLines a b aPts bPts))
    {p : ℝ²} (hp : p ∈ hessianCurve (outerOvalFn a b aPts bPts) ∩
      inflexionCurve (outerOvalFn a b aPts bPts)) :
    IsSpecialParabolicPointAt (outerOvalFn a b aPts bPts) p := by
  set f := outerOvalFn a b aPts bPts
  have hp_hess : p ∈ hessianCurve f := hp.1
  have hp_infl : p ∈ inflexionCurve f := hp.2
  have hp_zero : f p = 0 := by
    rwa [inflexionCurve_outerOvalFn hmn hab ha_anti ha_neg hb_mono hb_pos] at hp_infl
  have hpara : IsParabolicPointAt f p :=
    (isParabolicPointAt_iff_mem_hessianCurve (contDiff_outerOvalFn a b aPts bPts).contDiffAt).mpr
      hp_hess
  have hsmooth : IsLocallySmoothCurveAt (hessianCurve f) p := by
    rw [hessianCurve_def]
    exact isLocallySmoothCurveAt_zeroLocus_of_fderiv_ne_zero isOpen_univ (mem_univ p)
      (contDiff_hessianFunc_outerOvalFn a b aPts bPts).contDiffOn
      ((mem_hessianCurve_iff f p).mp hp_hess)
      (fderiv_hessianFunc_outerOvalFn_ne_zero_on_inter hmn hab ha_anti ha_neg hb_mono hb_pos
        hgood hp_hess hp_zero)
  have hΔ : secondFundDiscriminant f p = 0 := by
    rw [secondFundDiscriminant_eq_neg_hessianFunc, neg_eq_zero]
    exact (mem_hessianCurve_iff f p).mp hp_hess
  obtain ⟨d₀, hd₀_eq⟩ := asymptoticLines_eq_singleton_of_disc_zero_of_ne_zero
    (contDiff_outerOvalFn a b aPts bPts).contDiffAt hΔ
    (exists_secondFundForm_ne_zero_on_zeroLocus hgood hp_zero)
  have hunique : ∃! d : Projectivization ℝ ℝ², d ∈ asymptoticLines f p :=
    ⟨d₀, by rw [hd₀_eq]; simp, fun d hd ↦ by rw [hd₀_eq] at hd; exact hd⟩
  have hcontact4 : ∀ d ∈ asymptoticLines f p, HasAtLeastLineContactAt f p d 4 := by
    obtain ⟨d₁, hd₁_asymp, hd₁_4⟩ := (mem_inflexionCurve_iff f p).mp hp_infl
    intro d hd
    have hdd₁ : d = d₁ := by rw [hd₀_eq] at hd hd₁_asymp; exact hd.trans hd₁_asymp.symm
    exact hdd₁ ▸ hd₁_4
  have hnonsq : ¬ IsSquare (reducedFourJet f p) ∧ ¬ IsSquare (-reducedFourJet f p) := by
    rw [mem_hessianCurve_inter_inflexionCurve_outerOvalFn_iff hmn hab ha_anti ha_neg hb_mono
      hb_pos] at hp
    rcases hp with ⟨k, rfl⟩ | ⟨hp1 | hp1, hd0⟩
    · exact not_isSquare_reducedFourJet_vertical ha_anti ha_neg hb_mono hb_pos k
    · obtain ⟨ξ, -, -, -, hξ_all, hξ_dd⟩ :=
        exists_strictMono_roots_X_mul_Q_deriv ha_anti ha_neg hb_mono hb_pos
      obtain ⟨k, hk⟩ := (hξ_all (p 0)).mp hd0
      have hpeq : p = toLp 2 ![p 0, a * p 0] := by ext i; fin_cases i <;> simp [hp1]
      rw [hpeq]
      exact not_isSquare_reducedFourJet_slanted hab (hk ▸ hξ_dd k)
    · obtain ⟨ξ, -, -, -, hξ_all, hξ_dd⟩ :=
        exists_strictMono_roots_X_mul_Q_deriv ha_anti ha_neg hb_mono hb_pos
      obtain ⟨k, hk⟩ := (hξ_all (p 0)).mp hd0
      have hpeq : p = toLp 2 ![p 0, b * p 0] := by ext i; fin_cases i <;> simp [hp1]
      have hsymm : outerOvalFn a b aPts bPts = outerOvalFn b a aPts bPts := by
        funext q; simp only [outerOvalFn_apply]; ring
      dsimp only [f]
      rw [hpeq, hsymm]
      exact not_isSquare_reducedFourJet_slanted hab.symm (hk ▸ hξ_dd k)
  exact (isSpecialParabolicPointAt_iff f p).mpr
    ⟨hpara, hsmooth, hunique, hcontact4, hnonsq.1, hnonsq.2⟩

/-- If the outer-oval arrangement lines are in good position, then the zero locus `{f(x, y) = 0}`
contains no degenerate parabolic point. -/
theorem no_degenerateParabolicPoint_on_zeroLocus_outerOvalFn {m n : ℕ} (hmn : 1 ≤ m + n)
    {a b : ℝ} (hab : a ≠ b) {aPts : Fin m → ℝ} {bPts : Fin n → ℝ}
    (ha_anti : StrictAnti aPts) (ha_neg : ∀ i, aPts i < 0)
    (hb_mono : StrictMono bPts) (hb_pos : ∀ j, 0 < bPts j)
    (hgood : InGoodPosition (outerOvalLines a b aPts bPts)) :
    ∀ p : ℝ², outerOvalFn a b aPts bPts p = 0 →
      ¬ IsDegenerateParabolicPointAt (outerOvalFn a b aPts bPts) p := by
  intro p hp0 hdeg
  obtain ⟨hpara, -, hnot_spec⟩ := (isDegenerateParabolicPointAt_iff _ p).mp hdeg
  have hp_hess : p ∈ hessianCurve (outerOvalFn a b aPts bPts) :=
    (isParabolicPointAt_iff_mem_hessianCurve (contDiff_outerOvalFn a b aPts bPts).contDiffAt).mp
      hpara
  have hp_infl : p ∈ inflexionCurve (outerOvalFn a b aPts bPts) := by
    rw [inflexionCurve_outerOvalFn hmn hab ha_anti ha_neg hb_mono hb_pos]; exact hp0
  exact hnot_spec (isSpecialParabolicPointAt_of_mem_inter_outerOvalFn hmn hab ha_anti ha_neg
    hb_mono hb_pos hgood ⟨hp_hess, hp_infl⟩)

/-- Under good position, the set of special parabolic points of `outerOvalFn` coincides with
`hessianCurve f ∩ inflexionCurve f`. -/
theorem specialParabolicPoints_eq_inter_outerOvalFn {m n : ℕ} (hmn : 1 ≤ m + n)
    {a b : ℝ} (hab : a ≠ b) {aPts : Fin m → ℝ} {bPts : Fin n → ℝ}
    (ha_anti : StrictAnti aPts) (ha_neg : ∀ i, aPts i < 0)
    (hb_mono : StrictMono bPts) (hb_pos : ∀ j, 0 < bPts j)
    (hgood : InGoodPosition (outerOvalLines a b aPts bPts)) :
    {p | IsSpecialParabolicPointAt (outerOvalFn a b aPts bPts) p} =
      hessianCurve (outerOvalFn a b aPts bPts) ∩ inflexionCurve (outerOvalFn a b aPts bPts) := by
  ext p
  constructor
  · intro hsp
    exact (mem_hessianCurve_inter_inflexionCurve_iff
      (contDiff_outerOvalFn a b aPts bPts).contDiffAt).mpr (Or.inl hsp)
  · intro hp
    exact isSpecialParabolicPointAt_of_mem_inter_outerOvalFn hmn hab ha_anti ha_neg hb_mono
      hb_pos hgood hp

/-- **Special parabolic point count for outer ovals.** Under good position, the set of special
parabolic points of `outerOvalFn` coincides with `hessianCurve f ∩ inflexionCurve f`, is finite,
and has cardinality `3 * (m + n)`. -/
theorem specialParabolicPoints_outerOvalFn {m n : ℕ} (hmn : 1 ≤ m + n)
    {a b : ℝ} (hab : a ≠ b) {aPts : Fin m → ℝ} {bPts : Fin n → ℝ}
    (ha_anti : StrictAnti aPts) (ha_neg : ∀ i, aPts i < 0)
    (hb_mono : StrictMono bPts) (hb_pos : ∀ j, 0 < bPts j)
    (hgood : InGoodPosition (outerOvalLines a b aPts bPts)) :
    {p | IsSpecialParabolicPointAt (outerOvalFn a b aPts bPts) p} =
      hessianCurve (outerOvalFn a b aPts bPts) ∩ inflexionCurve (outerOvalFn a b aPts bPts) ∧
    {p | IsSpecialParabolicPointAt (outerOvalFn a b aPts bPts) p}.Finite ∧
    Nat.card ↥{p | IsSpecialParabolicPointAt (outerOvalFn a b aPts bPts) p} = 3 * (m + n) := by
  have heq := specialParabolicPoints_eq_inter_outerOvalFn hmn hab ha_anti ha_neg hb_mono hb_pos
    hgood
  have ⟨hfin, hcard⟩ :=
    hessianCurve_inter_inflexionCurve_outerOvalFn hmn hab ha_anti ha_neg hb_mono hb_pos
  exact ⟨heq, heq ▸ hfin, heq ▸ hcard⟩

end

end Papers.arxiv_1306_3483
