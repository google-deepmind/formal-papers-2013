module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João F. C. Mota, "Communication-Efficient
   Algorithms For Distributed Optimization", arXiv:1312.0263 (v1), https://arxiv.org/abs/1312.0263.
   Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Variational.InfimalConvolution
public import PaperLib.Optimization.Conic.SecondOrderCone
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Closed-Form Conjugates, Proximal Operators, and Lorentz Cone Projection (`arXiv:1312.0263v1`)

Formalization of closed-form Legendre–Fenchel conjugates, consensus and sparse proximal
subproblems, and Lorentz second-order cone projections from João F. C. Mota,
*Communication-Efficient Algorithms For Distributed Optimization* (`arXiv:1312.0263v1`), proved
under standard Lean axioms.

## Main declarations

- **Appendix B (`App:ConjugateFunctions`)**: `softThreshVec`,
  `l1QuadObj`, `l1QuadObj_dual_gap`,
  `l1QuadObj_eval_softThreshVec`,
  `isMaxOn_l1QuadObj_iff`,
  `isUniqueMax_l1QuadObj`,
  `fenchelConjugate_l1QuadObj`,
  `isUniqueMax_l1QuadObj_one`,
  `fenchelConjugate_l1QuadObj_one`,
  `l2QuadObj`, `l2ShrinkVec`,
  `l2QuadObj_dual_gap`,
  `l2QuadObj_eval_l2ShrinkVec`,
  `isMaxOn_l2QuadObj_iff`,
  `isUniqueMax_l2QuadObj`,
  `fenchelConjugate_l2QuadObj`.
- **Chapter 3 (§3.2, §3.4 consensus and proximal subproblems)**:
  `consensusObj`, `consensusObj_eq_add_sq`,
  `isMinOn_consensus_iff`,
  `isUniqueMin_consensus`,
  `proximalMap_half_sub_sq`,
  `bpProx_dual_weak_duality`,
  `reversedLassoProx_epigraph_equiv`.
- **Chapter 3 (§3.4 Lorentz cone projection)**: `lorentzSwapEquiv`,
  `lorentzCone`, `lorentzCone_eq_comap`,
  `lorentzCone_proj_eq_swap_secondOrderCone_proj`,
  `lorentzCone_proj_eq`,
  `lorentzCone_proj_of_norm_le`,
  `lorentzCone_proj_of_le_neg_norm`,
  `lorentzCone_proj_of_abs_lt_norm`.

## Source correspondence

- `03-BackMatter/conjugateFunctions.tex` (`\label{App:ConjugateFunctions}`):
  `\label{Eq:AppCVXConjugateSoft}`, `\label{Eq:AppCVXConjugateSoft2}`,
  `\label{Eq:AppCVXConjugateNorm2Regularized}`, `\label{Eq:AppCVXConjugateNorm2Regularized2}`.
- `02-MainMatter/globalClass.tex` (`\label{Ch:GlobalVariable}`): `\label{Eq:Consensus}`;
  `\label{Eq:ConvexConjugateNormPlusNormSquared}`; `\label{Eq:GlobalProxBP}`–
  `\label{Eq:GlobalProxBPDual}` (lines 1259–1270); `\label{Eq:GlobalProxReversedLasso}`–
  `\label{Eq:GlobalProxReversedLasso2}` (lines 1409–1420); Lorentz cone projection formula
  (lines 1421–1430).

## Formalization notes

All formulas in Appendix B and Sections 3.2 and 3.4 are formalized verbatim; see
`Papers/arxiv-1312.0263/README.md`.
-/

@[expose] public section

namespace Papers.arxiv_1312_0263

open Filter Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace Matrix

/-! ### Private Helpers -/

private lemma coe_finset_sum_ereal {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, (f i : EReal)) = ((∑ i ∈ s, f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EReal.coe_add]

private lemma iSup_coe_eq_coe_of_isMax {α : Type*} {f : α → ℝ} {x₀ : α}
    (hmax : ∀ x, f x ≤ f x₀) : (⨆ x : α, (f x : EReal)) = (f x₀ : EReal) :=
  le_antisymm (iSup_le fun x ↦ EReal.coe_le_coe_iff.mpr (hmax x))
    (le_iSup (fun x ↦ (f x : EReal)) x₀)

/-! ### 1. Closed-Form Conjugates and Soft-Thresholding (Appendix B) -/

section L1QuadConjugate

section Pointwise
variable {n : Type*}

/-- Coordinatewise soft-thresholding operator scaled by $1 / c$. -/
noncomputable def softThreshVec (β c : ℝ) (lam : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (fun i ↦ Real.softThreshold β (lam.ofLp i) / c)

/-- Definitional formula for `softThreshVec`. -/
lemma softThreshVec_def (β c : ℝ) (lam : EuclideanSpace ℝ n) :
    softThreshVec β c lam = WithLp.toLp 2 (fun i ↦ Real.softThreshold β (lam.ofLp i) / c) := rfl

@[simp, grind =]
lemma softThreshVec_apply (β c : ℝ) (lam : EuclideanSpace ℝ n) (i : n) :
    (softThreshVec β c lam).ofLp i = Real.softThreshold β (lam.ofLp i) / c := rfl

/-- `softThreshVec β c` equals `c⁻¹ • EuclideanSpace.softThreshold β`. -/
theorem softThreshVec_eq_smul_softThreshold (β c : ℝ) (lam : EuclideanSpace ℝ n) :
    softThreshVec β c lam = c⁻¹ • EuclideanSpace.softThreshold β lam := by
  ext i; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, softThreshVec_apply,
    EuclideanSpace.softThreshold_apply, div_eq_inv_mul]

/-- Upper active branch of `softThreshVec`: `(lam.ofLp i - β) / c` when `0 ≤ β < lam.ofLp i`. -/
theorem softThreshVec_apply_of_gt {β : ℝ} (hβ : 0 ≤ β) (c : ℝ)
    {lam : EuclideanSpace ℝ n} {i : n} (hi : β < lam.ofLp i) :
    (softThreshVec β c lam).ofLp i = (lam.ofLp i - β) / c := by
  rw [softThreshVec_apply, Real.softThreshold_of_ge hβ hi.le]

/-- Lower active branch of `softThreshVec`: `(lam.ofLp i + β) / c` when `lam.ofLp i < -β ≤ 0`. -/
theorem softThreshVec_apply_of_lt_neg {β : ℝ} (hβ : 0 ≤ β) (c : ℝ)
    {lam : EuclideanSpace ℝ n} {i : n} (hi : lam.ofLp i < -β) :
    (softThreshVec β c lam).ofLp i = (lam.ofLp i + β) / c := by
  rw [softThreshVec_apply, Real.softThreshold_of_le_neg hβ hi.le]

/-- Deadzone branch of `softThreshVec`: `0` when `|lam.ofLp i| ≤ β`. -/
theorem softThreshVec_apply_of_abs_le (β c : ℝ) {lam : EuclideanSpace ℝ n} {i : n}
    (hi : |lam.ofLp i| ≤ β) : (softThreshVec β c lam).ofLp i = 0 := by
  rw [softThreshVec_apply, Real.softThreshold_of_abs_le hi, zero_div]

/-- Three-branch piecewise expression for `softThreshVec β c` when `0 ≤ β`. -/
theorem softThreshVec_apply_eq_ite {β : ℝ} (hβ : 0 ≤ β) (c : ℝ)
    (lam : EuclideanSpace ℝ n) (i : n) :
    (softThreshVec β c lam).ofLp i = if β < lam.ofLp i then (lam.ofLp i - β) / c
      else if lam.ofLp i < -β then (lam.ofLp i + β) / c else 0 := by
  split_ifs with h₁ h₂
  · exact softThreshVec_apply_of_gt hβ c h₁
  · exact softThreshVec_apply_of_lt_neg hβ c h₂
  · exact softThreshVec_apply_of_abs_le β c (abs_le.mpr ⟨not_lt.mp h₂, not_lt.mp h₁⟩)

/-- Three-branch piecewise expression for `softThreshVec 1 δ`. -/
theorem softThreshVec_one_apply_eq_ite (δ : ℝ) (lam : EuclideanSpace ℝ n) (i : n) :
    (softThreshVec 1 δ lam).ofLp i = if 1 < lam.ofLp i then (lam.ofLp i - 1) / δ
      else if lam.ofLp i < -1 then (lam.ofLp i + 1) / δ else 0 :=
  softThreshVec_apply_eq_ite zero_le_one δ lam i
end Pointwise

variable {n : Type*} [Fintype n]

/-- Regularized $\ell_1$-quadratic objective $h(x) = \beta \|x\|_1 + \frac{c}{2}\|x\|_2^2$ on
`EuclideanSpace ℝ n`, lifted to `EReal`. -/
noncomputable def l1QuadObj (β c : ℝ) (x : EuclideanSpace ℝ n) : EReal :=
  ((β * (∑ i, |x.ofLp i|) + (c / 2) * ∑ i, (x.ofLp i) ^ 2 : ℝ) : EReal)

/-- Definitional formula for `l1QuadObj`. -/
lemma l1QuadObj_def (β c : ℝ) (x : EuclideanSpace ℝ n) :
    l1QuadObj β c x =
      ((β * (∑ i, |x.ofLp i|) + (c / 2) * ∑ i, (x.ofLp i) ^ 2 : ℝ) : EReal) := rfl

@[simp, grind =]
lemma l1QuadObj_apply (β c : ℝ) (x : EuclideanSpace ℝ n) :
    l1QuadObj β c x =
      ((β * (∑ i, |x.ofLp i|) + (c / 2) * ∑ i, (x.ofLp i) ^ 2 : ℝ) : EReal) := rfl

private lemma scalar_softThreshold_div_eq (β c l : ℝ) (hc : 0 < c) :
    Real.softThreshold (β / c) (l / c) = Real.softThreshold β l / c := by
  have hmax : ∀ a : ℝ, max (a / c) 0 = max a 0 / c := fun a ↦ by
    rcases le_total a 0 with ha | ha
    · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg ha hc.le), max_eq_right ha, zero_div]
    · rw [max_eq_left (div_nonneg ha hc.le), max_eq_left ha]
  rw [Real.softThreshold_def, Real.softThreshold_def, show l / c - β / c = (l - β) / c by ring,
    show -(l / c) - β / c = (-l - β) / c by ring, hmax (l - β), hmax (-l - β), sub_div]

private lemma scalar_l1Quad_dual_gap {β c : ℝ} (hβ : 0 ≤ β) (hc : 0 < c) (l x : ℝ) :
    (c / 2) * (x - Real.softThreshold β l / c) ^ 2 ≤
      (l * (Real.softThreshold β l / c) - (β * |Real.softThreshold β l / c| +
        (c / 2) * (Real.softThreshold β l / c) ^ 2)) - (l * x - (β * |x| + (c / 2) * x ^ 2)) := by
  have hgap := Real.proximal_gap_softThreshold (lam := β / c) (div_nonneg hβ hc.le) (l / c) x
  rw [scalar_softThreshold_div_eq β c l hc] at hgap
  have hmul := mul_le_mul_of_nonneg_left hgap hc.le
  set s := Real.softThreshold β l / c
  have hid1 : c * ((1 / 2) * (l / c - s) ^ 2 + (β / c) * |s| + (1 / 2) * (x - s) ^ 2) =
      (1 / (2 * c)) * l ^ 2 - (l * s - (β * |s| + (c / 2) * s ^ 2)) + (c / 2) * (x - s) ^ 2 := by
    field_simp; ring
  have hid2 : c * ((1 / 2) * (l / c - x) ^ 2 + (β / c) * |x|) =
      (1 / (2 * c)) * l ^ 2 - (l * x - (β * |x| + (c / 2) * x ^ 2)) := by field_simp; ring
  linarith

private lemma scalar_l1Quad_eval_softThresh {β c : ℝ} (hβ : 0 ≤ β) (hc : 0 < c) (l : ℝ) :
    l * (Real.softThreshold β l / c) - (β * |Real.softThreshold β l / c| +
        (c / 2) * (Real.softThreshold β l / c) ^ 2) = (1 / (2 * c)) * (max 0 (|l| - β)) ^ 2 := by
  rcases le_or_gt |l| β with habs | habs
  · rw [Real.softThreshold_of_abs_le habs, zero_div, mul_zero, abs_zero, mul_zero,
      zero_pow two_ne_zero, mul_zero, add_zero, sub_zero, max_eq_left (sub_nonpos.mpr habs),
      zero_pow two_ne_zero, mul_zero]
  · rcases lt_abs.mp habs with hl | hl
    · rw [Real.softThreshold_of_ge hβ hl.le, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hl.le)
        hc.le), abs_of_nonneg (hβ.trans hl.le), max_eq_right (sub_nonneg.mpr hl.le)]
      field_simp; ring
    · rw [Real.softThreshold_of_le_neg hβ (by linarith),
        abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le),
        abs_of_nonpos (by linarith), max_eq_right (by linarith)]
      field_simp; ring

/-- Strong-concavity gap inequality for the $\ell_1$-quadratic conjugate problem ($0 \le \beta$,
$0 < c$). -/
theorem l1QuadObj_dual_gap {β c : ℝ} (hβ : 0 ≤ β) (hc : 0 < c)
    (lam x : EuclideanSpace ℝ n) :
    (⟪lam, x⟫_ℝ - (β * (∑ i, |x.ofLp i|) + (c / 2) * ∑ i, (x.ofLp i) ^ 2)) +
        (c / 2) * ‖x - softThreshVec β c lam‖ ^ 2 ≤
      ⟪lam, softThreshVec β c lam⟫_ℝ - (β * (∑ i, |(softThreshVec β c lam).ofLp i|) +
        (c / 2) * ∑ i, ((softThreshVec β c lam).ofLp i) ^ 2) := by
  set s := softThreshVec β c lam
  have hi : ∀ y : EuclideanSpace ℝ n, ⟪lam, y⟫_ℝ = ∑ i, lam.ofLp i * y.ofLp i := fun y ↦ by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm (y.ofLp i) (lam.ofLp i)
  have hnorm : ‖x - s‖ ^ 2 = ∑ i, (x.ofLp i - s.ofLp i) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; rfl
  rw [hi x, hi s, hnorm, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hg := scalar_l1Quad_dual_gap hβ hc (lam.ofLp i) (x.ofLp i)
  rw [← softThreshVec_apply β c lam i] at hg; linarith

/-- Closed-form value of `x ↦ ⟪lam, x⟫_ℝ - (β ‖x‖₁ + (c/2) ‖x‖₂²)` at `softThreshVec β c lam`. -/
theorem l1QuadObj_eval_softThreshVec {β c : ℝ} (hβ : 0 ≤ β) (hc : 0 < c)
    (lam : EuclideanSpace ℝ n) :
    ⟪lam, softThreshVec β c lam⟫_ℝ - (β * (∑ i, |(softThreshVec β c lam).ofLp i|) +
        (c / 2) * ∑ i, ((softThreshVec β c lam).ofLp i) ^ 2) =
      (1 / (2 * c)) * ∑ i, (max 0 (|lam.ofLp i| - β)) ^ 2 := by
  set s := softThreshVec β c lam
  have hinner_s : ⟪lam, s⟫_ℝ = ∑ i, lam.ofLp i * s.ofLp i := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm (s.ofLp i) (lam.ofLp i)
  rw [hinner_s, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show s.ofLp i = Real.softThreshold β (lam.ofLp i) / c from softThreshVec_apply β c lam i]
  exact scalar_l1Quad_eval_softThresh hβ hc (lam.ofLp i)

/-- Characterization of global maximizers of `y ↦ ⟪lam, y⟫_ℝ - (β ‖y‖₁ + (c/2) ‖y‖₂²)`
($0 \le \beta$, $0 < c$). -/
theorem isMaxOn_l1QuadObj_iff {β c : ℝ} (hβ : 0 ≤ β) (hc : 0 < c)
    (lam x : EuclideanSpace ℝ n) :
    IsMaxOn (fun y : EuclideanSpace ℝ n ↦
          ⟪lam, y⟫_ℝ - (β * (∑ i, |y.ofLp i|) + (c / 2) * ∑ i, (y.ofLp i) ^ 2)) Set.univ x ↔
      x = softThreshVec β c lam := by
  constructor
  · intro hx
    have hle : _ ≤ _ := hx (Set.mem_univ (softThreshVec β c lam)); dsimp only at hle
    have hgap := l1QuadObj_dual_gap hβ hc lam x
    have hsq : (c / 2) * ‖x - softThreshVec β c lam‖ ^ 2 ≤ 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hsq (half_pos hc)) (sq_nonneg _))))
  · rintro rfl; rw [isMaxOn_univ_iff]; intro y
    have hgap := l1QuadObj_dual_gap hβ hc lam y
    linarith [(by positivity : 0 ≤ (c / 2) * ‖y - softThreshVec β c lam‖ ^ 2)]

/-- Unique global optimality of `softThreshVec β c lam` ($0 \le \beta$, $0 < c$). -/
theorem isUniqueMax_l1QuadObj {β c : ℝ} (hβ : 0 ≤ β) (hc : 0 < c)
    (lam : EuclideanSpace ℝ n) :
    IsMaxOn (fun y : EuclideanSpace ℝ n ↦
          ⟪lam, y⟫_ℝ - (β * (∑ i, |y.ofLp i|) + (c / 2) * ∑ i, (y.ofLp i) ^ 2))
        Set.univ (softThreshVec β c lam) ∧
      ∀ x : EuclideanSpace ℝ n, IsMaxOn (fun y : EuclideanSpace ℝ n ↦
          ⟪lam, y⟫_ℝ - (β * (∑ i, |y.ofLp i|) + (c / 2) * ∑ i, (y.ofLp i) ^ 2)) Set.univ x →
        x = softThreshVec β c lam :=
  ⟨(isMaxOn_l1QuadObj_iff hβ hc lam _).mpr rfl,
    fun x hx ↦ (isMaxOn_l1QuadObj_iff hβ hc lam x).mp hx⟩

/-- Closed-form Legendre–Fenchel conjugate of `l1QuadObj β c` ($0 \le \beta$, $0 < c$). -/
theorem fenchelConjugate_l1QuadObj {β c : ℝ} (hβ : 0 ≤ β) (hc : 0 < c)
    (lam : EuclideanSpace ℝ n) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ n)) (l1QuadObj β c) lam =
      (((1 / (2 * c)) * ∑ i, (max 0 (|lam.ofLp i| - β)) ^ 2 : ℝ) : EReal) := by
  rw [TauCeti.fenchelConjugate_apply]
  have hterm : (fun x : EuclideanSpace ℝ n ↦
        (innerₗ (EuclideanSpace ℝ n) x lam : EReal) - l1QuadObj β c x) =
      fun x : EuclideanSpace ℝ n ↦
        ((⟪lam, x⟫_ℝ - (β * (∑ i, |x.ofLp i|) + (c / 2) * ∑ i, (x.ofLp i) ^ 2) : ℝ) : EReal) :=
    funext fun x ↦ by rw [innerₗ_apply_apply, real_inner_comm, l1QuadObj_apply, EReal.coe_sub]
  rw [hterm, iSup_coe_eq_coe_of_isMax (isMaxOn_univ_iff.mp (isUniqueMax_l1QuadObj hβ hc lam).1),
    l1QuadObj_eval_softThreshVec hβ hc lam]

/-- Specialization of `isUniqueMax_l1QuadObj` to unit $\ell_1$ weight $\beta = 1$. -/
theorem isUniqueMax_l1QuadObj_one {c : ℝ} (hc : 0 < c) (lam : EuclideanSpace ℝ n) :
    IsMaxOn (fun y : EuclideanSpace ℝ n ↦
          ⟪lam, y⟫_ℝ - (1 * (∑ i, |y.ofLp i|) + (c / 2) * ∑ i, (y.ofLp i) ^ 2))
        Set.univ (softThreshVec 1 c lam) ∧
      ∀ x : EuclideanSpace ℝ n, IsMaxOn (fun y : EuclideanSpace ℝ n ↦
          ⟪lam, y⟫_ℝ - (1 * (∑ i, |y.ofLp i|) + (c / 2) * ∑ i, (y.ofLp i) ^ 2)) Set.univ x →
        x = softThreshVec 1 c lam :=
  isUniqueMax_l1QuadObj zero_le_one hc lam

/-- Closed-form Legendre–Fenchel conjugate of `l1QuadObj 1 c` ($0 < c$). -/
theorem fenchelConjugate_l1QuadObj_one {c : ℝ} (hc : 0 < c) (lam : EuclideanSpace ℝ n) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ n)) (l1QuadObj 1 c) lam =
      (((1 / (2 * c)) * ∑ i, (max 0 (|lam.ofLp i| - 1)) ^ 2 : ℝ) : EReal) :=
  fenchelConjugate_l1QuadObj zero_le_one hc lam

end L1QuadConjugate

section L2QuadConjugate

section NormedDefs
variable {H : Type*} [NormedAddCommGroup H]

/-- Regularized $\ell_2$-quadratic objective $h(x) = \|x\| + \frac{c}{2}\|x\|^2$ in `EReal`. -/
noncomputable def l2QuadObj (c : ℝ) (x : H) : EReal := ((‖x‖ + (c / 2) * ‖x‖ ^ 2 : ℝ) : EReal)

/-- Definitional formula for `l2QuadObj`. -/
lemma l2QuadObj_def (c : ℝ) (x : H) :
    l2QuadObj c x = ((‖x‖ + (c / 2) * ‖x‖ ^ 2 : ℝ) : EReal) := rfl

@[simp, grind =]
lemma l2QuadObj_apply (c : ℝ) (x : H) :
    l2QuadObj c x = ((‖x‖ + (c / 2) * ‖x‖ ^ 2 : ℝ) : EReal) := rfl

variable [NormedSpace ℝ H]

/-- Block-shrinkage operator mapping `lam` to `0` if `‖lam‖ ≤ 1` and to
`((1 / c) * (1 - 1 / ‖lam‖)) • lam` otherwise. -/
noncomputable def l2ShrinkVec (c : ℝ) (lam : H) : H :=
  if ‖lam‖ ≤ 1 then 0 else ((1 / c) * (1 - 1 / ‖lam‖)) • lam

/-- Definitional formula for `l2ShrinkVec`. -/
lemma l2ShrinkVec_def (c : ℝ) (lam : H) :
    l2ShrinkVec c lam = if ‖lam‖ ≤ 1 then 0 else ((1 / c) * (1 - 1 / ‖lam‖)) • lam := rfl

@[simp, grind =]
theorem l2ShrinkVec_of_norm_le_one (c : ℝ) {lam : H} (h : ‖lam‖ ≤ 1) :
    l2ShrinkVec c lam = 0 := by rw [l2ShrinkVec_def, ite_eq_left h]

theorem l2ShrinkVec_of_one_lt_norm (c : ℝ) {lam : H} (h : 1 < ‖lam‖) :
    l2ShrinkVec c lam = ((1 / c) * (1 - 1 / ‖lam‖)) • lam := by
  rw [l2ShrinkVec_def, ite_eq_right (not_le.mpr h)]
end NormedDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Strong-concavity gap inequality for `x ↦ ⟪lam, x⟫_ℝ - (‖x‖ + (c / 2) ‖x‖²)` on any real
inner product space `H` (`0 < c`). -/
theorem l2QuadObj_dual_gap {c : ℝ} (hc : 0 < c) (lam x : H) :
    (⟪lam, x⟫_ℝ - (‖x‖ + (c / 2) * ‖x‖ ^ 2)) + (c / 2) * ‖x - l2ShrinkVec c lam‖ ^ 2 ≤
      ⟪lam, l2ShrinkVec c lam⟫_ℝ - (‖l2ShrinkVec c lam‖ + (c / 2) * ‖l2ShrinkVec c lam‖ ^ 2) := by
  rcases le_or_gt ‖lam‖ 1 with hle | hlt
  · rw [l2ShrinkVec_of_norm_le_one c hle, sub_zero, inner_zero_right, norm_zero,
      zero_pow two_ne_zero, mul_zero, add_zero, sub_zero]
    linarith [real_inner_le_norm lam x, mul_le_mul_of_nonneg_right hle (norm_nonneg x)]
  · set r : ℝ := ‖lam‖; have hr0 : 0 < r := zero_lt_one.trans hlt
    set xStar : H := ((1 / c) * (1 - 1 / r)) • lam; set u : H := r⁻¹ • lam
    rw [l2ShrinkVec_of_one_lt_norm c hlt]; change _ ≤ _
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le), inv_mul_cancel₀ hr0.ne']
    have hlam_eq : lam = u + c • xStar := by
      rw [smul_smul, show u = r⁻¹ • lam from rfl, ← add_smul,
        show r⁻¹ + c * ((1 / c) * (1 - 1 / r)) = 1 by field_simp [hc.ne', hr0.ne']; ring, one_smul]
    have hxStar_norm : ‖xStar‖ = (r - 1) / c := by
      have hpos : 0 ≤ (1 / c) * (1 - 1 / r) :=
        mul_nonneg (one_div_nonneg.mpr hc.le) (sub_nonneg.mpr ((div_le_one hr0).mpr hlt.le))
      rw [show xStar = ((1 / c) * (1 - 1 / r)) • lam from rfl, norm_smul, Real.norm_of_nonneg hpos]
      change (1 / c) * (1 - 1 / r) * r = (r - 1) / c; field_simp [hc.ne', hr0.ne']
    have hu_inner_xStar : ⟪u, xStar⟫_ℝ = ‖xStar‖ := by
      have hxu : xStar = ((r - 1) / c) • u := by
        rw [show xStar = ((1 / c) * (1 - 1 / r)) • lam from rfl, show u = r⁻¹ • lam from rfl,
          smul_smul]; congr 1; field_simp [hc.ne', hr0.ne']
      conv_lhs => rw [hxu]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one, hxStar_norm]
    have hu_inner_x : ⟪u, x⟫_ℝ ≤ ‖x‖ := by
      simpa only [hu_norm, one_mul] using real_inner_le_norm u x
    have hquad_id : (c / 2) * ‖x - xStar‖ ^ 2 =
        (c / 2) * ‖x‖ ^ 2 - c * ⟪xStar, x⟫_ℝ + (c / 2) * ‖xStar‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm x xStar]; ring
    have hinner_diff : ⟪lam, x⟫_ℝ - ⟪lam, xStar⟫_ℝ =
        (⟪u, x⟫_ℝ - ‖xStar‖) + (c * ⟪xStar, x⟫_ℝ - c * ‖xStar‖ ^ 2) := by
      conv_lhs => rw [hlam_eq]
      rw [inner_add_left, inner_add_left, real_inner_smul_left (x := xStar),
        real_inner_smul_left (x := xStar), hu_inner_xStar, real_inner_self_eq_norm_sq]; ring
    linarith

/-- Closed-form value of `x ↦ ⟪lam, x⟫_ℝ - (‖x‖ + (c / 2) ‖x‖²)` at `l2ShrinkVec c lam`. -/
theorem l2QuadObj_eval_l2ShrinkVec {c : ℝ} (hc : 0 < c) (lam : H) :
    ⟪lam, l2ShrinkVec c lam⟫_ℝ - (‖l2ShrinkVec c lam‖ + (c / 2) * ‖l2ShrinkVec c lam‖ ^ 2) =
      if ‖lam‖ ≤ 1 then 0 else (1 / (2 * c)) * (‖lam‖ ^ 2 - 2 * ‖lam‖ + 1) := by
  split_ifs with hle
  · rw [l2ShrinkVec_of_norm_le_one c hle, inner_zero_right, norm_zero, zero_pow two_ne_zero,
      mul_zero, add_zero, sub_zero]
  · have hlt : 1 < ‖lam‖ := lt_of_not_ge hle; have hr0 : 0 < ‖lam‖ := zero_lt_one.trans hlt
    have hcoeff : 0 ≤ (1 / c) * (1 - 1 / ‖lam‖) :=
      mul_nonneg (one_div_nonneg.mpr hc.le) (sub_nonneg.mpr ((div_le_one hr0).mpr hlt.le))
    rw [l2ShrinkVec_of_one_lt_norm c hlt, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_smul, Real.norm_of_nonneg hcoeff]
    field_simp [hc.ne', hr0.ne']; ring

/-- Characterization of global maximizers of `y ↦ ⟪lam, y⟫_ℝ - (‖y‖ + (c / 2) ‖y‖²)` (`0 < c`). -/
theorem isMaxOn_l2QuadObj_iff {c : ℝ} (hc : 0 < c) (lam x : H) :
    IsMaxOn (fun y : H ↦ ⟪lam, y⟫_ℝ - (‖y‖ + (c / 2) * ‖y‖ ^ 2)) Set.univ x ↔
      x = l2ShrinkVec c lam := by
  constructor
  · intro hx
    have hle : _ ≤ _ := hx (Set.mem_univ (l2ShrinkVec c lam)); dsimp only at hle
    have hgap := l2QuadObj_dual_gap hc lam x
    have hsq : (c / 2) * ‖x - l2ShrinkVec c lam‖ ^ 2 ≤ 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hsq (half_pos hc)) (sq_nonneg _))))
  · rintro rfl; rw [isMaxOn_univ_iff]; intro y
    have hgap := l2QuadObj_dual_gap hc lam y
    linarith [(by positivity : 0 ≤ (c / 2) * ‖y - l2ShrinkVec c lam‖ ^ 2)]

/-- Unique global optimality of `l2ShrinkVec c lam` (`0 < c`). -/
theorem isUniqueMax_l2QuadObj {c : ℝ} (hc : 0 < c) (lam : H) :
    IsMaxOn (fun y : H ↦ ⟪lam, y⟫_ℝ - (‖y‖ + (c / 2) * ‖y‖ ^ 2)) Set.univ (l2ShrinkVec c lam) ∧
      ∀ x : H, IsMaxOn (fun y : H ↦ ⟪lam, y⟫_ℝ - (‖y‖ + (c / 2) * ‖y‖ ^ 2)) Set.univ x →
        x = l2ShrinkVec c lam :=
  ⟨(isMaxOn_l2QuadObj_iff hc lam _).mpr rfl, fun x hx ↦ (isMaxOn_l2QuadObj_iff hc lam x).mp hx⟩

/-- Closed-form Legendre–Fenchel conjugate of `l2QuadObj c` on any real inner product space `H`
(`0 < c`). -/
theorem fenchelConjugate_l2QuadObj {c : ℝ} (hc : 0 < c) (lam : H) :
    TauCeti.fenchelConjugate (innerₗ H) (l2QuadObj c) lam =
      if ‖lam‖ ≤ 1 then (0 : EReal)
      else (((1 / (2 * c)) * (‖lam‖ ^ 2 - 2 * ‖lam‖ + 1) : ℝ) : EReal) := by
  rw [TauCeti.fenchelConjugate_apply]
  have hterm : (fun x : H ↦ (innerₗ H x lam : EReal) - l2QuadObj c x) =
      fun x : H ↦ ((⟪lam, x⟫_ℝ - (‖x‖ + (c / 2) * ‖x‖ ^ 2) : ℝ) : EReal) :=
    funext fun x ↦ by rw [innerₗ_apply_apply, real_inner_comm, l2QuadObj_apply, EReal.coe_sub]
  rw [hterm, iSup_coe_eq_coe_of_isMax (isMaxOn_univ_iff.mp (isUniqueMax_l2QuadObj hc lam).1),
    l2QuadObj_eval_l2ShrinkVec hc lam]
  split_ifs <;> rfl

end L2QuadConjugate

/-! ### 2. Average Consensus and Closed-Form Prox Operators (Chapter 3 §3.2, §3.4) -/

section AverageConsensus

variable {P : Type*} [Fintype P]

/-- Distributed average-consensus objective `∑ p, (1 / 2) * (x - θ p) ^ 2`. -/
noncomputable def consensusObj (θ : P → ℝ) (x : ℝ) : ℝ := ∑ p : P, (1 / 2 : ℝ) * (x - θ p) ^ 2

/-- Definitional formula for `consensusObj`. -/
lemma consensusObj_def (θ : P → ℝ) (x : ℝ) :
    consensusObj θ x = ∑ p : P, (1 / 2 : ℝ) * (x - θ p) ^ 2 := rfl

@[simp, grind =]
lemma consensusObj_apply (θ : P → ℝ) (x : ℝ) :
    consensusObj θ x = ∑ p : P, (1 / 2 : ℝ) * (x - θ p) ^ 2 := rfl

/-- Quadratic bias–variance decomposition of `consensusObj` around the sample mean. -/
theorem consensusObj_eq_add_sq [Nonempty P] (θ : P → ℝ) (x : ℝ) :
    let xStar : ℝ := (Fintype.card P : ℝ)⁻¹ * ∑ p : P, θ p
    consensusObj θ x = consensusObj θ xStar + ((Fintype.card P : ℝ) / 2) * (x - xStar) ^ 2 := by
  intro xStar
  have hcard : (Fintype.card P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum_zero : ∑ p : P, (xStar - θ p) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [xStar]; rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul, sub_self]
  calc
    consensusObj θ x = ∑ p : P, ((1 / 2 : ℝ) * (xStar - θ p) ^ 2 +
        (1 / 2 : ℝ) * (x - xStar) ^ 2 + (x - xStar) * (xStar - θ p)) :=
      Finset.sum_congr rfl fun p _ ↦ by ring
    _ = consensusObj θ xStar + (∑ _p : P, (1 / 2 : ℝ) * (x - xStar) ^ 2) +
          (x - xStar) * ∑ p : P, (xStar - θ p) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, consensusObj_apply]; congr 1
        exact (Finset.mul_sum ..).symm
    _ = consensusObj θ xStar + ((Fintype.card P : ℝ) / 2) * (x - xStar) ^ 2 := by
        rw [hsum_zero, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Characterization of global minimizers of `consensusObj` for nonempty `P`. -/
theorem isMinOn_consensus_iff [Nonempty P] (θ : P → ℝ) (x : ℝ) :
    IsMinOn (consensusObj θ) Set.univ x ↔ x = (Fintype.card P : ℝ)⁻¹ * ∑ p : P, θ p := by
  set xStar : ℝ := (Fintype.card P : ℝ)⁻¹ * ∑ p : P, θ p
  have hcard_pos : (0 : ℝ) < Fintype.card P := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · intro hx; have hle : consensusObj θ x ≤ consensusObj θ xStar := hx (Set.mem_univ xStar)
    rw [consensusObj_eq_add_sq θ x] at hle
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      (nonpos_of_mul_nonpos_right (by linarith) (half_pos hcard_pos)) (sq_nonneg _)))
  · rintro rfl; rw [isMinOn_univ_iff]; intro y
    rw [consensusObj_eq_add_sq θ y]; exact le_add_of_nonneg_right (by positivity)

/-- Unique global optimality of `(Fintype.card P : ℝ)⁻¹ * ∑ p, θ p` for `consensusObj`. -/
theorem isUniqueMin_consensus [Nonempty P] (θ : P → ℝ) :
    IsMinOn (consensusObj θ) Set.univ ((Fintype.card P : ℝ)⁻¹ * ∑ p : P, θ p) ∧
      ∀ x : ℝ, IsMinOn (consensusObj θ) Set.univ x →
        x = (Fintype.card P : ℝ)⁻¹ * ∑ p : P, θ p :=
  ⟨(isMinOn_consensus_iff θ _).mpr rfl, fun x hx ↦ (isMinOn_consensus_iff θ x).mp hx⟩

end AverageConsensus

section ProxSubproblems

/-- Closed-form proximal operator of `x ↦ (1 / 2) * (x - θ) ^ 2` for `0 < τ`. -/
theorem proximalMap_half_sub_sq {τ : ℝ≥0} (hτ : 0 < τ) (θ η : ℝ) :
    TauCeti.proximalMap (fun x : ℝ ↦ (((1 / 2 : ℝ) * (x - θ) ^ 2 : ℝ) : EReal)) τ η =
      ((τ : ℝ) * θ + η) / (1 + (τ : ℝ)) := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.mpr hτ
  have h1τ : (0 : ℝ) < 1 + (τ : ℝ) := by positivity
  set p : ℝ := ((τ : ℝ) * θ + η) / (1 + (τ : ℝ))
  have hsq : ∀ z : ℝ, (1 / 2 : ℝ) * (z - θ) ^ 2 + (η - z) ^ 2 / (2 * (τ : ℝ)) =
      ((1 + (τ : ℝ)) / (2 * (τ : ℝ))) * (z - p) ^ 2 + (θ - η) ^ 2 / (2 * (1 + (τ : ℝ))) :=
    fun z ↦ by dsimp [p]; field_simp [hτ'.ne', h1τ.ne']; ring
  have hrew : ∀ z : ℝ, (((1 / 2 : ℝ) * (z - θ) ^ 2 : ℝ) : EReal) +
        ((edist η z ^ 2 / (2 * (τ : ℝ≥0∞)) : ℝ≥0∞) : EReal) =
      (((1 / 2 : ℝ) * (z - θ) ^ 2 + (η - z) ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) := fun z ↦ by
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, Real.norm_eq_abs, sq_abs,
      EReal.coe_add]
  have hmin : IsMinOn (fun z : ℝ ↦ (((1 / 2 : ℝ) * (z - θ) ^ 2 : ℝ) : EReal) +
      ((edist η z ^ 2 / (2 * (τ : ℝ≥0∞)) : ℝ≥0∞) : EReal)) Set.univ p :=
    isMinOn_univ_iff.mpr fun z ↦ by
      rw [hrew p, hrew z, EReal.coe_le_coe_iff, hsq p, hsq z, sub_self, zero_pow two_ne_zero,
        mul_zero, zero_add]
      exact le_add_of_nonneg_left (by positivity)
  have hprox_mem := TauCeti.proximalMap_mem_of_nonempty
    ⟨p, TauCeti.mem_moreauYosidaResolvent_iff_isMinOn.mpr hmin⟩
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff] at hprox_mem
  have hle := hprox_mem p
  rw [hrew _, hrew p, EReal.coe_le_coe_iff, hsq _, hsq p, sub_self, zero_pow two_ne_zero,
    mul_zero, zero_add] at hle
  have hle0 : ((1 + (τ : ℝ)) / (2 * (τ : ℝ))) *
      (TauCeti.proximalMap (fun z : ℝ ↦ (((1 / 2 : ℝ) * (z - θ) ^ 2 : ℝ) : EReal)) τ η - p) ^ 2 ≤
      0 := by linarith
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (nonpos_of_mul_nonpos_right hle0 (by positivity)) (sq_nonneg _)))

/-- Weak duality for the row-partition Basis Pursuit proximal subproblem: for any feasible
`x` (`A *ᵥ x.ofLp = b`) and dual multiplier `lam`, the separable dual objective with
`u = v - Aᵀ *ᵥ lam.ofLp` lower-bounds `‖x‖₁ + vᵀ x + c ‖x‖²`. -/
theorem bpProx_dual_weak_duality {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (v : n → ℝ) (c : ℝ)
    {x : EuclideanSpace ℝ n} (hx : A *ᵥ x.ofLp = b) (lam : EuclideanSpace ℝ m) :
    let u : n → ℝ := v - Aᵀ *ᵥ lam.ofLp
    ((b ⬝ᵥ lam.ofLp : ℝ) : EReal) +
        ∑ i : n, ⨅ t : ℝ, ((|t| + u i * t + c * t ^ 2 : ℝ) : EReal) ≤
      ((∑ i : n, |x.ofLp i| + v ⬝ᵥ x.ofLp + c * ‖x‖ ^ 2 : ℝ) : EReal) := by
  intro u
  have hsum_le : (∑ i : n, ⨅ t : ℝ, ((|t| + u i * t + c * t ^ 2 : ℝ) : EReal)) ≤
      ∑ i : n, ((|x.ofLp i| + u i * x.ofLp i + c * (x.ofLp i) ^ 2 : ℝ) : EReal) :=
    Finset.sum_le_sum fun i _ ↦ iInf_le (fun t : ℝ ↦ ((|t| + u i * t + c * t ^ 2 : ℝ) : EReal))
      (x.ofLp i)
  calc
    ((b ⬝ᵥ lam.ofLp : ℝ) : EReal) + _ ≤ ((b ⬝ᵥ lam.ofLp : ℝ) : EReal) +
        ∑ i : n, ((|x.ofLp i| + u i * x.ofLp i + c * (x.ofLp i) ^ 2 : ℝ) : EReal) :=
      add_le_add le_rfl hsum_le
    _ = ((∑ i : n, |x.ofLp i| + v ⬝ᵥ x.ofLp + c * ‖x‖ ^ 2 : ℝ) : EReal) := by
      rw [coe_finset_sum_ereal, ← EReal.coe_add, EReal.coe_eq_coe_iff,
        EuclideanSpace.real_norm_sq_eq]
      have hu : ∑ i : n, u i * x.ofLp i = v ⬝ᵥ x.ofLp - b ⬝ᵥ lam.ofLp := by
        change u ⬝ᵥ x.ofLp = v ⬝ᵥ x.ofLp - b ⬝ᵥ lam.ofLp
        rw [show u = v - Aᵀ *ᵥ lam.ofLp from rfl, sub_dotProduct, Matrix.mulVec_transpose,
          ← Matrix.dotProduct_mulVec, hx, dotProduct_comm lam.ofLp b]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hu]; ring

end ProxSubproblems

/-! ### 3. Lorentz Second-Order Cone Projection in `(λ, t)` Coordinates (Chapter 3 §3.4) -/

section LorentzConeProjection

section Normed
variable (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Linear isometric coordinate swap `WithLp 2 (H × ℝ) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × H)` sending
`(lam, t)` to `(t, lam)`. -/
noncomputable def lorentzSwapEquiv : WithLp 2 (H × ℝ) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × H) where
  toFun z := WithLp.toLp 2 (z.snd, z.fst)
  invFun w := WithLp.toLp 2 (w.snd, w.fst)
  left_inv z := (WithLp.equiv 2 (H × ℝ)).injective (Prod.ext rfl rfl)
  right_inv w := (WithLp.equiv 2 (ℝ × H)).injective (Prod.ext rfl rfl)
  map_add' _ _ := (WithLp.equiv 2 (ℝ × H)).injective (Prod.ext rfl rfl)
  map_smul' _ _ := (WithLp.equiv 2 (ℝ × H)).injective (Prod.ext rfl rfl)
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    change ‖z.snd‖ ^ 2 + ‖z.fst‖ ^ 2 = ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2; ring

/-- Definitional formula for `lorentzSwapEquiv`. -/
lemma lorentzSwapEquiv_def (z : WithLp 2 (H × ℝ)) :
    lorentzSwapEquiv H z = WithLp.toLp 2 (z.snd, z.fst) := rfl

@[simp, grind =] lemma lorentzSwapEquiv_fst (z : WithLp 2 (H × ℝ)) :
    (lorentzSwapEquiv H z).fst = z.snd := rfl
@[simp, grind =] lemma lorentzSwapEquiv_snd (z : WithLp 2 (H × ℝ)) :
    (lorentzSwapEquiv H z).snd = z.fst := rfl
@[simp, grind =] lemma lorentzSwapEquiv_symm_fst (w : WithLp 2 (ℝ × H)) :
    ((lorentzSwapEquiv H).symm w).fst = w.snd := rfl
@[simp, grind =] lemma lorentzSwapEquiv_symm_snd (w : WithLp 2 (ℝ × H)) :
    ((lorentzSwapEquiv H).symm w).snd = w.fst := rfl

/-- The Lorentz cone `{(lam, t) : WithLp 2 (H × ℝ) | ‖lam‖ ≤ t}` in `(lam, t)` coordinate order. -/
def lorentzCone : ProperCone ℝ (WithLp 2 (H × ℝ)) where
  carrier := {z | ‖z.fst‖ ≤ z.snd}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, WithLp.add_fst, WithLp.add_snd] at ha hb ⊢
    exact (norm_add_le a.fst b.fst).trans (add_le_add ha hb)
  zero_mem' := by simp
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    change ‖c.1 • a.fst‖ ≤ c.1 * a.snd; rw [norm_smul, Real.norm_of_nonneg c.2]
    exact mul_le_mul_of_nonneg_left ha c.2
  isClosed' := isClosed_le (by fun_prop) (by fun_prop)

/-- Definitional carrier equality for `lorentzCone`. -/
lemma lorentzCone_def : (lorentzCone H : Set (WithLp 2 (H × ℝ))) = {z | ‖z.fst‖ ≤ z.snd} := rfl

@[simp, grind =]
lemma mem_lorentzCone_iff {z : WithLp 2 (H × ℝ)} : z ∈ lorentzCone H ↔ ‖z.fst‖ ≤ z.snd := .rfl

/-- `lorentzCone H` is the preimage of `ProperCone.secondOrderCone H` under `lorentzSwapEquiv H`. -/
theorem lorentzCone_eq_comap :
    lorentzCone H = (ProperCone.secondOrderCone H).comap
      (lorentzSwapEquiv H).toContinuousLinearEquiv.toContinuousLinearMap := by
  ext z; rw [mem_lorentzCone_iff, ProperCone.mem_comap, ProperCone.mem_secondOrderCone_iff]; rfl
end Normed

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Metric projection onto `lorentzCone H` pulls back `ProperCone.secondOrderCone H`'s projection
along `lorentzSwapEquiv H`. -/
theorem lorentzCone_proj_eq_swap_secondOrderCone_proj (z : WithLp 2 (H × ℝ)) :
    (lorentzCone H).proj z =
      (lorentzSwapEquiv H).symm ((ProperCone.secondOrderCone H).proj (lorentzSwapEquiv H z)) := by
  symm; rw [ProperCone.eq_proj_iff_inner_le_zero]
  set Φ := lorentzSwapEquiv H; set q := (ProperCone.secondOrderCone H).proj (Φ z)
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rw [mem_lorentzCone_iff, lorentzSwapEquiv_symm_fst, lorentzSwapEquiv_symm_snd]
    exact ProperCone.mem_secondOrderCone_iff.mp (ProperCone.proj_mem _ (Φ z))
  · have hm₁ : Φ (z - Φ.symm q) = Φ z - q := by rw [map_sub, LinearIsometryEquiv.apply_symm_apply]
    have hm₂ : Φ (y - Φ.symm q) = Φ y - q := by rw [map_sub, LinearIsometryEquiv.apply_symm_apply]
    rw [← Φ.inner_map_map, hm₁, hm₂]
    refine ProperCone.inner_sub_proj_le_zero ?_
    rw [ProperCone.mem_secondOrderCone_iff, lorentzSwapEquiv_snd, lorentzSwapEquiv_fst]
    exact (mem_lorentzCone_iff H).mp hy

/-- Closed-form projection onto `{(lam, t) | ‖lam‖ ≤ t}` in `(lam, t)` coordinate order, bridged
directly to `ProperCone.secondOrderCone_proj_eq`. -/
theorem lorentzCone_proj_eq (lam : H) (t : ℝ) :
    (lorentzCone H).proj (WithLp.toLp 2 (lam, t)) =
      if ‖lam‖ ≤ t then WithLp.toLp 2 (lam, t)
      else if t ≤ -‖lam‖ then 0
      else ((t + ‖lam‖) / 2) • WithLp.toLp 2 (‖lam‖⁻¹ • lam, 1) := by
  rw [lorentzCone_proj_eq_swap_secondOrderCone_proj, ProperCone.secondOrderCone_proj_eq]
  by_cases h₁ : ‖lam‖ ≤ t
  · rw [ite_eq_left h₁, ite_eq_left (by simpa using h₁), LinearIsometryEquiv.symm_apply_apply]
  · rw [ite_eq_right h₁, ite_eq_right (by simpa using h₁)]
    by_cases h₂ : t ≤ -‖lam‖
    · rw [ite_eq_left h₂, ite_eq_left (by simpa using h₂), map_zero]
    · rw [ite_eq_right h₂, ite_eq_right (by simpa using h₂), map_smul]
      exact congrArg (((t + ‖lam‖) / 2) • ·) ((WithLp.equiv 2 (H × ℝ)).injective (Prod.ext rfl rfl))

/-- Branch 1 of Lorentz cone projection (`t ≥ ‖lam‖`): `(lam, t)` is fixed. -/
theorem lorentzCone_proj_of_norm_le {lam : H} {t : ℝ} (h : ‖lam‖ ≤ t) :
    (lorentzCone H).proj (WithLp.toLp 2 (lam, t)) = WithLp.toLp 2 (lam, t) := by
  rw [lorentzCone_proj_eq, ite_eq_left h]

/-- Branch 2 of Lorentz cone projection (`t ≤ -‖lam‖`): the projection is `0`. -/
theorem lorentzCone_proj_of_le_neg_norm {lam : H} {t : ℝ} (h : t ≤ -‖lam‖) :
    (lorentzCone H).proj (WithLp.toLp 2 (lam, t)) = 0 := by
  rcases eq_or_lt_of_le (norm_nonneg lam) with h0 | hpos
  · have hlam0 : lam = 0 := norm_eq_zero.mp h0.symm
    rcases eq_or_lt_of_le (show t ≤ 0 by linarith) with rfl | htneg
    · rw [lorentzCone_proj_eq, ite_eq_left (by simp [hlam0])]
      exact (WithLp.equiv 2 (H × ℝ)).injective (Prod.ext hlam0 rfl)
    · rw [lorentzCone_proj_eq, ite_eq_right (by rw [← h0]; linarith), ite_eq_left h]
  · rw [lorentzCone_proj_eq, ite_eq_right (by linarith), ite_eq_left h]

/-- Branch 3 of Lorentz cone projection (`-‖lam‖ < t < ‖lam‖`): radial boundary projection. -/
theorem lorentzCone_proj_of_abs_lt_norm {lam : H} {t : ℝ} (h₁ : -‖lam‖ < t) (h₂ : t < ‖lam‖) :
    (lorentzCone H).proj (WithLp.toLp 2 (lam, t)) =
      ((t + ‖lam‖) / 2) • WithLp.toLp 2 (‖lam‖⁻¹ • lam, 1) := by
  rw [lorentzCone_proj_eq, ite_eq_right (not_le.mpr h₂), ite_eq_right (not_le.mpr h₁)]
end Hilbert

section ReversedLassoProxEpigraph

/-- Epigraph equivalence for the column-partition reversed-lasso proximal subproblem (`0 ≤ σ`,
`0 < δ`, `0 < P`): minimizing `h_p⋆(A_pᵀ λ) + (σ / P) ‖λ‖ - (1 / P) bᵀ λ + vᵀ λ + c ‖λ‖²` over
`λ` has the same infimum and minimizers as minimizing
`h_p⋆(A_pᵀ λ) + (σ / P) t - (1 / P) bᵀ λ + vᵀ λ + c ‖λ‖²` over `(λ, t) ∈ lorentzCone`, with
`t = ‖λ‖` forced at every minimizer whenever `0 < σ`. -/
theorem reversedLassoProx_epigraph_equiv {m n_p : Type*} [Fintype m] [Fintype n_p]
    (A_p : Matrix m n_p ℝ) (b v : m → ℝ) {σ δ : ℝ} (hσ : 0 ≤ σ) (hδ : 0 < δ)
    (P : ℕ) (hP : 0 < P) (c : ℝ) :
    let F : EuclideanSpace ℝ m → EReal := fun lam ↦
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ n_p)) (l1QuadObj 1 δ)
          (WithLp.toLp 2 (A_pᵀ *ᵥ lam.ofLp)) +
        (((σ / (P : ℝ)) * ‖lam‖ - (1 / (P : ℝ)) * (b ⬝ᵥ lam.ofLp) +
          v ⬝ᵥ lam.ofLp + c * ‖lam‖ ^ 2 : ℝ) : EReal)
    let G : WithLp 2 (EuclideanSpace ℝ m × ℝ) → EReal := fun z ↦
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ n_p)) (l1QuadObj 1 δ)
          (WithLp.toLp 2 (A_pᵀ *ᵥ z.fst.ofLp)) +
        (((σ / (P : ℝ)) * z.snd - (1 / (P : ℝ)) * (b ⬝ᵥ z.fst.ofLp) +
          v ⬝ᵥ z.fst.ofLp + c * ‖z.fst‖ ^ 2 : ℝ) : EReal)
    (⨅ lam : EuclideanSpace ℝ m, F lam) =
        (⨅ z : ↥(lorentzCone (EuclideanSpace ℝ m) : Set _), G z.1) ∧
      (∀ lam : EuclideanSpace ℝ m,
        IsMinOn F Set.univ lam ↔
          IsMinOn G (lorentzCone (EuclideanSpace ℝ m) : Set _) (WithLp.toLp 2 (lam, ‖lam‖))) ∧
      (∀ z ∈ (lorentzCone (EuclideanSpace ℝ m) : Set _),
        IsMinOn G (lorentzCone (EuclideanSpace ℝ m) : Set _) z →
          IsMinOn F Set.univ z.fst ∧ (0 < σ → z.snd = ‖z.fst‖)) := by
  intro F G
  have hP' : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  have hF_le_G : ∀ z : WithLp 2 (EuclideanSpace ℝ m × ℝ),
      z ∈ (lorentzCone (EuclideanSpace ℝ m) : Set _) → F z.fst ≤ G z := fun z hz ↦ by
    have hle : ‖z.fst‖ ≤ z.snd := (mem_lorentzCone_iff (EuclideanSpace ℝ m)).mp hz
    refine add_le_add le_rfl (EReal.coe_le_coe_iff.mpr ?_)
    have hmul : (σ / (P : ℝ)) * ‖z.fst‖ ≤ (σ / (P : ℝ)) * z.snd :=
      mul_le_mul_of_nonneg_left hle (div_nonneg hσ hP'.le)
    linarith
  have hG_eq_F : ∀ lam : EuclideanSpace ℝ m, G (WithLp.toLp 2 (lam, ‖lam‖)) = F lam := fun _ ↦ rfl
  have hmem_lift : ∀ lam : EuclideanSpace ℝ m,
      WithLp.toLp 2 (lam, ‖lam‖) ∈ (lorentzCone (EuclideanSpace ℝ m) : Set _) := fun _ ↦
    (mem_lorentzCone_iff (EuclideanSpace ℝ m)).mpr le_rfl
  refine ⟨le_antisymm ?_ ?_, fun lam ↦ ⟨fun hlam z hz ↦ ?_, fun hmin ↦ ?_⟩, fun z hz hzmin ↦ ?_⟩
  · exact le_iInf fun z ↦ (iInf_le F z.1.fst).trans (hF_le_G z.1 z.2)
  · exact le_iInf fun lam ↦
      (iInf_le (fun z : ↥(lorentzCone (EuclideanSpace ℝ m) : Set _) ↦ G z.1)
        ⟨WithLp.toLp 2 (lam, ‖lam‖), hmem_lift lam⟩).trans (hG_eq_F lam).le
  · change G (WithLp.toLp 2 (lam, ‖lam‖)) ≤ G z
    rw [hG_eq_F lam]
    exact (hlam (Set.mem_univ z.fst)).trans (hF_le_G z hz)
  · rw [isMinOn_univ_iff]; intro lam'
    have h : G (WithLp.toLp 2 (lam, ‖lam‖)) ≤ G (WithLp.toLp 2 (lam', ‖lam'‖)) :=
      hmin (hmem_lift lam')
    rwa [hG_eq_F lam, hG_eq_F lam'] at h
  · refine ⟨isMinOn_univ_iff.mpr fun lam' ↦ ?_, fun hσpos ↦ ?_⟩
    · have h : G z ≤ G (WithLp.toLp 2 (lam', ‖lam'‖)) := hzmin (hmem_lift lam')
      rw [hG_eq_F lam'] at h
      exact (hF_le_G z hz).trans h
    · have hle_z : ‖z.fst‖ ≤ z.snd := (mem_lorentzCone_iff (EuclideanSpace ℝ m)).mp hz
      have hge := hzmin (hmem_lift z.fst)
      change G z ≤ G (WithLp.toLp 2 (z.fst, ‖z.fst‖)) at hge
      rw [hG_eq_F z.fst] at hge
      dsimp only [F, G] at hge
      rw [fenchelConjugate_l1QuadObj_one hδ, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hge
      have hmul : (σ / (P : ℝ)) * z.snd ≤ (σ / (P : ℝ)) * ‖z.fst‖ := by linarith
      exact le_antisymm (le_of_mul_le_mul_left hmul (div_pos hσpos hP')) hle_z

end ReversedLassoProxEpigraph

end LorentzConeProjection

end Papers.arxiv_1312_0263
