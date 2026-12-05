module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angelito Camacho Calderón, Adriana Ortiz
   Rodríguez, "On the realization problem of plane real algebraic curves as Hessian curves",
   arXiv:1306.3483, https://arxiv.org/abs/1306.3483. Public domain dedication under CC Public
   Domain (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1306_3483.CurveTopology
public import Papers.arxiv_1306_3483.OuterOvalsParabolic
public import Papers.arxiv_1306_3483.OuterOvalsSetup
public import Papers.arxiv_1306_3483.OuterOvalsTopology
public import Papers.arxiv_1306_3483.ParabolicClassification
public import Papers.arxiv_1306_3483.SurfaceContact

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Main Outer-Oval Realization Theorem and Intended-Domain Witnesses

Assembles Theorem `\label{teo1}` of `arXiv:1306.3483v1` from the algebraic, parabolic, and
topological modules (`OuterOvalsSetup`, `OuterOvalsParabolic`, and `OuterOvalsTopology`), together
with affine-equivalence realization and concrete intended-domain non-vacuity witnesses, under
standard Lean axioms.

## Main declarations

- `theorem_outerOvals`: **Theorem `\label{teo1}`** (`ovalos-exteriores.tex:12-25`): for a family
  of `m + n + 2` lines in good position (`1 ≤ m + n`), the degree-`(m + n + 2)` polynomial
  `outerOvalPoly` defines a smooth non-singular Hessian curve consisting of exactly `m + n` outer
  ovals, its graph has exactly `3 * (m + n)` special parabolic points, and its inflexion curve is
  the zero locus `{f(x, y) = 0}`.
- `isHessianCurve_image_affineEquiv_outerOvalFn`: every planar curve affine-equivalent to an
  outer-oval Hessian curve is also a Hessian curve (combining Theorem `\label{teo1}` and
  Proposition `\label{hessianas-afines}`).
- `outerOvals_witness_one_one`, `outerOvals_witness_one_zero`: concrete intended-domain witnesses
  verifying joint satisfiability of all hypotheses of `theorem_outerOvals` (including
  `InGoodPosition`) for `(m, n) = (1, 1)` (`2` outer ovals, `6` special parabolic points) and
  `(m, n) = (1, 0)` (`1` outer oval, `3` special parabolic points).

## Source correspondence

- Theorem `\label{teo1}` (`ovalos-exteriores.tex:12-25, 290-315`):
  `theorem_outerOvals`.
- Introduction & Proposition `\label{hessianas-afines}`
  (`ACC-AOR.tex:108-111, 178-195`):
  `isHessianCurve_image_affineEquiv_outerOvalFn`.

## Formalization Notes

None in this assembly module; see `OuterOvalsSetup.lean`, `OuterOvalsParabolic.lean`,
`ConcentricCircles.lean`, and `Papers/arxiv_1306_3483/README.md` for minor printed
discrepancies in the source TeX and their exact repairs.
-/

public section

namespace Papers.arxiv_1306_3483

open Polynomial Set
open scoped ContDiff

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- **Theorem `\label{teo1}` (Outer ovals as Hessian curves).** Let `m, n : ℕ` with `1 ≤ m + n`,
`a ≠ b`, and strictly ordered nonzero abscissas `a_m < ... < a_1 < 0 < b_1 < ... < b_n`. If the
`m + n + 2` lines `l_0, ..., l_m, g_0, ..., g_n` are in good position, then the degree-`(m + n + 2)`
polynomial `f = outerOvalFn a b aPts bPts` satisfies:
1. `(outerOvalPoly a b aPts bPts).totalDegree = m + n + 2` and `IsHessianCurve (hessianCurve f)`;
2. `IsNonSingularHessianCurve f` and `ConsistsOfOuterOvals (hessianCurve f) (m + n)`;
3. `{p | IsSpecialParabolicPointAt f p}` is finite of cardinality `3 * (m + n)`;
4. `inflexionCurve f = {p | f p = 0}`. -/
theorem theorem_outerOvals {m n : ℕ} (hmn : 1 ≤ m + n) {a b : ℝ} (hab : a ≠ b)
    {aPts : Fin m → ℝ} {bPts : Fin n → ℝ}
    (ha_anti : StrictAnti aPts) (ha_neg : ∀ i, aPts i < 0)
    (hb_mono : StrictMono bPts) (hb_pos : ∀ j, 0 < bPts j)
    (hgood : InGoodPosition (outerOvalLines a b aPts bPts)) :
    let f := outerOvalFn a b aPts bPts
    (outerOvalPoly a b aPts bPts).totalDegree = m + n + 2 ∧
      IsHessianCurve (hessianCurve f) ∧
      IsNonSingularHessianCurve f ∧
      ConsistsOfOuterOvals (hessianCurve f) (m + n) ∧
      {p | IsSpecialParabolicPointAt f p}.Finite ∧
      Nat.card ↥{p | IsSpecialParabolicPointAt f p} = 3 * (m + n) ∧
      inflexionCurve f = {p | f p = 0} := by
  intro f
  have hdeg : (outerOvalPoly a b aPts bPts).totalDegree = m + n + 2 :=
    totalDegree_outerOvalPoly a b aPts bPts
  have hhc : IsHessianCurve (hessianCurve f) :=
    (isHessianCurve_iff _).mpr ⟨f, contDiff_outerOvalFn a b aPts bPts, rfl⟩
  have hns : IsNonSingularHessianCurve f :=
    isNonSingularHessianCurve_outerOvalFn hmn hab ha_anti ha_neg hb_mono hb_pos hgood
  have hovals : ConsistsOfOuterOvals (hessianCurve f) (m + n) :=
    consistsOfOuterOvals_outerOvalFn hmn hab ha_anti ha_neg hb_mono hb_pos hgood
  obtain ⟨-, hsp_fin, hsp_card⟩ :=
    specialParabolicPoints_outerOvalFn hmn hab ha_anti ha_neg hb_mono hb_pos hgood
  have hinfl : inflexionCurve f = {p | f p = 0} :=
    inflexionCurve_outerOvalFn hmn hab ha_anti ha_neg hb_mono hb_pos
  exact ⟨hdeg, hhc, hns, hovals, hsp_fin, hsp_card, hinfl⟩

/-- Every plane curve equivalent via a planar affine equivalence `T : ℝ² ≃ᵃ[ℝ] ℝ²` to an outer-oval
Hessian curve of Theorem `\label{teo1}` is itself a Hessian curve. -/
theorem isHessianCurve_image_affineEquiv_outerOvalFn {m n : ℕ} {a b : ℝ}
    {aPts : Fin m → ℝ} {bPts : Fin n → ℝ} (T : ℝ² ≃ᵃ[ℝ] ℝ²) :
    IsHessianCurve (T '' hessianCurve (outerOvalFn a b aPts bPts)) :=
  isHessianCurve_image_affineEquiv
    ((isHessianCurve_iff _).mpr
      ⟨outerOvalFn a b aPts bPts, contDiff_outerOvalFn a b aPts bPts, rfl⟩)
    T

/-- Concrete intended-domain non-vacuity witness for Theorem `\label{teo1}` with `(m, n) = (1, 1)`,
`a = 1`, `b = -1`, `aPts = ![-1]`, and `bPts = ![1]`: all hypotheses including `InGoodPosition`
hold jointly, yielding a degree-`4` polynomial whose Hessian curve consists of `2` outer ovals with
`6` special parabolic points and inflexion curve `{f = 0}`. -/
theorem outerOvals_witness_one_one :
    let aPts : Fin 1 → ℝ := ![-1]
    let bPts : Fin 1 → ℝ := ![1]
    let f := outerOvalFn 1 (-1) aPts bPts
    InGoodPosition (outerOvalLines 1 (-1) aPts bPts) ∧
      (outerOvalPoly 1 (-1) aPts bPts).totalDegree = 4 ∧
      IsHessianCurve (hessianCurve f) ∧
      IsNonSingularHessianCurve f ∧
      ConsistsOfOuterOvals (hessianCurve f) 2 ∧
      {p | IsSpecialParabolicPointAt f p}.Finite ∧
      Nat.card ↥{p | IsSpecialParabolicPointAt f p} = 6 ∧
      inflexionCurve f = {p | f p = 0} := by
  intro aPts bPts f
  have hmn : 1 ≤ 1 + 1 := by omega
  have hab : (1 : ℝ) ≠ -1 := by norm_num
  have ha_anti : StrictAnti aPts := fun i j hij ↦ by omega
  have ha_neg : ∀ i, aPts i < 0 := fun i ↦ by fin_cases i; norm_num [aPts]
  have hb_mono : StrictMono bPts := fun i j hij ↦ by omega
  have hb_pos : ∀ j, 0 < bPts j := fun j ↦ by fin_cases j; norm_num [bPts]
  have hgood : InGoodPosition (outerOvalLines 1 (-1) aPts bPts) := by
    rw [inGoodPosition_outerOvalLines_iff hab ha_anti ha_neg hb_mono hb_pos]
    have hQ : outerOvalQ aPts bPts = X ^ 2 - 1 := by
      rw [outerOvalQ_def]; simp [aPts, bPts, sub_neg_eq_add]; ring
    have hR : X ^ 2 * outerOvalQ aPts bPts = X ^ 4 - X ^ 2 := by rw [hQ]; ring
    have hR2 : (X ^ 2 * outerOvalQ aPts bPts).derivative.derivative = 12 * X ^ 2 - 2 := by
      rw [hR, derivative_sub, derivative_X_pow, derivative_X_pow, derivative_sub]
      simp [derivative_mul, map_ofNat]; ring
    intro k
    rw [hR2]
    fin_cases k
    · change (12 * X ^ 2 - 2 : ℝ[X]).eval (outerOvalRoots aPts bPts ⟨0, by omega⟩) ≠ 0
      have hr : outerOvalRoots aPts bPts ⟨0, by omega⟩ = -1 := by
        simpa [aPts] using outerOvalRoots_castAdd aPts bPts (0 : Fin 1)
      rw [hr]; norm_num
    · change (12 * X ^ 2 - 2 : ℝ[X]).eval (outerOvalRoots aPts bPts ⟨1, by omega⟩) ≠ 0
      have hr : outerOvalRoots aPts bPts ⟨1, by omega⟩ = 1 := by
        simpa [bPts] using outerOvalRoots_natAdd aPts bPts (0 : Fin 1)
      rw [hr]; norm_num
  obtain ⟨hdeg, hhc, hns, hovals, hfin, hcard, hinfl⟩ :=
    theorem_outerOvals hmn hab ha_anti ha_neg hb_mono hb_pos hgood
  exact ⟨hgood, hdeg, hhc, hns, hovals, hfin, hcard, hinfl⟩

/-- Concrete intended-domain witness for Theorem `\label{teo1}` with `(m, n) = (1, 0)` (degree `3`,
`1` outer oval, `3` special parabolic points): `a = 1`, `b = -1`, `aPts = ![-1]`, `bPts = ![]`. -/
theorem outerOvals_witness_one_zero :
    let aPts : Fin 1 → ℝ := ![-1]
    let bPts : Fin 0 → ℝ := ![]
    let f := outerOvalFn 1 (-1) aPts bPts
    InGoodPosition (outerOvalLines 1 (-1) aPts bPts) ∧
      (outerOvalPoly 1 (-1) aPts bPts).totalDegree = 3 ∧
      IsNonSingularHessianCurve f ∧
      ConsistsOfOuterOvals (hessianCurve f) 1 ∧
      {p | IsSpecialParabolicPointAt f p}.Finite ∧
      Nat.card ↥{p | IsSpecialParabolicPointAt f p} = 3 ∧
      inflexionCurve f = {p | f p = 0} := by
  intro aPts bPts f
  have hmn : 1 ≤ 1 + 0 := by omega
  have hab : (1 : ℝ) ≠ -1 := by norm_num
  have ha_anti : StrictAnti aPts := fun i j hij ↦ by omega
  have ha_neg : ∀ i, aPts i < 0 := fun i ↦ by fin_cases i; norm_num [aPts]
  have hb_mono : StrictMono bPts := fun i ↦ Fin.elim0 i
  have hb_pos : ∀ j, 0 < bPts j := fun j ↦ Fin.elim0 j
  have hgood : InGoodPosition (outerOvalLines 1 (-1) aPts bPts) := by
    rw [inGoodPosition_outerOvalLines_iff hab ha_anti ha_neg hb_mono hb_pos]
    have hQ : outerOvalQ aPts bPts = X + 1 := by
      rw [outerOvalQ_def]; simp [aPts, sub_neg_eq_add]
    have hR : X ^ 2 * outerOvalQ aPts bPts = X ^ 3 + X ^ 2 := by rw [hQ]; ring
    have hR2 : (X ^ 2 * outerOvalQ aPts bPts).derivative.derivative = 6 * X + 2 := by
      rw [hR, derivative_add, derivative_X_pow, derivative_X_pow, derivative_add]
      simp [derivative_mul, map_ofNat]; ring
    intro k
    rw [hR2]
    fin_cases k
    change (6 * X + 2 : ℝ[X]).eval (outerOvalRoots aPts bPts ⟨0, by omega⟩) ≠ 0
    have hr : outerOvalRoots aPts bPts ⟨0, by omega⟩ = -1 := by
      simpa [aPts] using outerOvalRoots_castAdd aPts bPts (0 : Fin 1)
    rw [hr]; norm_num
  obtain ⟨hdeg, -, hns, hovals, hfin, hcard, hinfl⟩ :=
    theorem_outerOvals hmn hab ha_anti ha_neg hb_mono hb_pos hgood
  exact ⟨hgood, hdeg, hns, hovals, hfin, hcard, hinfl⟩

end

end Papers.arxiv_1306_3483
