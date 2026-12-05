module

public import PaperLib.Algebra.Lie.SemisimpleProduct
public import PaperLib.Analysis.Matrix.TransientGrowth.Basic
public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Analysis.ODE.PeanoBaker.Caratheodory
public import PaperLib.Optimization.Control.Controllability.PiecewiseConstant
public import TauCeti.Algebra.Lie.LeviDecomposition.Solvable
public import TauCeti.Analysis.Matrix.EuclideanLin

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Linear Switched Systems, Levi–Malcev Decompositions, and Topological Entropy Definitions

Core definitions and foundational API for the formalization of G. K. Befekadu,
*A brief remark on the topological entropy for linear switched systems* (`arXiv:1310.5351`),
verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1310_5351.IsAdmissibleSwitching`: piecewise-constant switching functions on every
  compact prefix `[0, T]` (`Dynamics.IsPiecewiseConstantOn`).
- `Papers.arxiv_1310_5351.evolOp`: Carathéodory evolution operator $\Phi(t)$ for
  $\dot{\Phi}(t) = A_{\sigma(t)} \Phi(t)$, $\Phi(0) = I$, defined via `TauCeti.dysonSeriesLeft`,
  with integral equation, invertibility, Liouville–Jacobi determinant, and piecewise exponential
  API.
- `Papers.arxiv_1310_5351.generatedLieAlgebra`,
  `Papers.arxiv_1310_5351.IsLeviMalcevDecomp`,
  `Papers.arxiv_1310_5351.exists_leviMalcevDecomp`, `Papers.arxiv_1310_5351.evolOpM`:
  matrix Lie algebra $\mathfrak{g} = \{A_p\}_{LA}$, Levi–Malcev splitting
  $\mathfrak{g} = \mathfrak{m} \oplus \mathfrak{h}$, and the conjugated radical evolution
  $\Phi^{\mathfrak{m}}(t)$.
- `Papers.arxiv_1310_5351.IsGUES`, `Papers.arxiv_1310_5351.IsSpanningSet`,
  `Papers.arxiv_1310_5351.spanningMincard`, `Papers.arxiv_1310_5351.entropyAtScale`,
  `Papers.arxiv_1310_5351.topologicalEntropy`, `Papers.arxiv_1310_5351.charLyapunovExp`:
  global uniform exponential stability, $(T, \epsilon)$-spanning sets, minimal spanning cardinality
  $r(T, \epsilon, \mathscr{K}, \Phi_t)$, topological entropy $h(\mathscr{K}, \Phi_t)$, and the
  determinant-based Lyapunov exponent ${\lambda_p^{\mathfrak{h}}}^*$.

## Source correspondence

Corresponds to Section 2 (`sec:prelim`, `Eq2.1`–`Eq2.11`) and Equations (`Eq3.2`), (`Eq3.4`) of
`main.tex` (`arXiv:1310.5351`).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for discrepancies in Section 3.
-/

public section

namespace Papers.arxiv_1310_5351

open Filter MeasureTheory Set
open scoped Matrix Topology

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Admissible switching signals and evolution operators -/

section SwitchedSystem

/-- A switching signal `σ : ℝ → P` is admissible (piecewise constant without infinitely fast
chattering) if it is piecewise constant on `(0, T)` for every `T ≥ 0`. -/
def IsAdmissibleSwitching {P : Type*} (σ : ℝ → P) : Prop :=
  ∀ T : ℝ, 0 ≤ T → Dynamics.IsPiecewiseConstantOn σ 0 T

/-- Definitional unfolding of `IsAdmissibleSwitching`. -/
theorem isAdmissibleSwitching_def {P : Type*} (σ : ℝ → P) :
    IsAdmissibleSwitching σ = ∀ T : ℝ, 0 ≤ T → Dynamics.IsPiecewiseConstantOn σ 0 T := by
  rfl

/-- Characterization of `IsAdmissibleSwitching`. -/
@[simp, grind =]
theorem isAdmissibleSwitching_iff {P : Type*} {σ : ℝ → P} :
    IsAdmissibleSwitching σ ↔ ∀ T : ℝ, 0 ≤ T → Dynamics.IsPiecewiseConstantOn σ 0 T :=
  Iff.rfl

/-- Every constant switching function is admissible. -/
theorem isAdmissibleSwitching_const {P : Type*} (p : P) :
    IsAdmissibleSwitching (fun _ : ℝ ↦ p) :=
  fun T _ ↦ Dynamics.isPiecewiseConstantOn_const p 0 T

/-- The switched matrix generator path `t ↦ A (σ t)`. -/
def switchedMatrixPath {P ι : Type*} (A : P → Matrix ι ι ℝ) (σ : ℝ → P) (t : ℝ) :
    Matrix ι ι ℝ :=
  A (σ t)

/-- Definitional unfolding of `switchedMatrixPath`. -/
theorem switchedMatrixPath_def {P ι : Type*} (A : P → Matrix ι ι ℝ) (σ : ℝ → P) (t : ℝ) :
    switchedMatrixPath A σ t = A (σ t) := by
  rfl

/-- Evaluation of `switchedMatrixPath`. -/
@[simp, grind =]
theorem switchedMatrixPath_apply {P ι : Type*} (A : P → Matrix ι ι ℝ) (σ : ℝ → P) (t : ℝ) :
    switchedMatrixPath A σ t = A (σ t) := by
  rfl

section EvolOp

open scoped Matrix.Norms.Operator

variable {P ι : Type*} [Fintype ι]

/-- Along an admissible switching signal `σ` and a finite mode set `P`, the switched matrix
generator path `t ↦ A (σ t)` is bounded and integrable on `[0, b]` for every `b ≥ 0`. -/
theorem isBoundedIntegrableOn_switchedMatrixPath [Finite P]
    (A : P → Matrix ι ι ℝ) {σ : ℝ → P} (hσ : IsAdmissibleSwitching σ) {b : ℝ} (hb : 0 ≤ b) :
    PeanoBaker.IsBoundedIntegrableOn (switchedMatrixPath A σ) 0 b := by
  classical
  refine PeanoBaker.isBoundedIntegrableOn_matrix_iff_entrywise.mpr ⟨hb, fun i j ↦ ?_⟩
  have hint_iv : IntervalIntegrable (fun t ↦ A (σ t) i j) volume 0 b :=
    (hσ b hb).intervalIntegrable hb fun p ↦ continuousOn_const (c := A p i j)
  have hint : IntegrableOn (fun t ↦ A (σ t) i j) (Icc 0 b) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hb).mp hint_iv
  rcases isEmpty_or_nonempty P with hP | _
  · refine ⟨hb, hint, 0, fun t _ ↦ (hP.false (σ t)).elim⟩
  · let _ := Fintype.ofFinite P
    let C : ℝ := Finset.univ.sup' Finset.univ_nonempty fun p : P ↦ ‖A p i j‖
    refine ⟨hb, hint, C, fun t _ ↦ ?_⟩
    exact Finset.le_sup' (fun p : P ↦ ‖A p i j‖) (Finset.mem_univ (σ t))

variable [DecidableEq ι]

/-- The evolution operator $\Phi(t)$ of $\dot{\Phi}(t) = A_{\sigma(t)} \Phi(t)$, $\Phi(0) = I$,
defined via the Carathéodory left Dyson series `TauCeti.dysonSeriesLeft`. -/
noncomputable def evolOp (A : P → Matrix ι ι ℝ) (σ : ℝ → P) (t : ℝ) : Matrix ι ι ℝ :=
  TauCeti.dysonSeriesLeft (switchedMatrixPath A σ) t

/-- Definitional unfolding of `evolOp`. -/
theorem evolOp_def (A : P → Matrix ι ι ℝ) (σ : ℝ → P) (t : ℝ) :
    evolOp A σ t = TauCeti.dysonSeriesLeft (switchedMatrixPath A σ) t := by
  rfl

/-- At `t = 0`, the evolution operator equals the identity matrix. -/
@[simp, grind =]
theorem evolOp_zero (A : P → Matrix ι ι ℝ) (σ : ℝ → P) : evolOp A σ 0 = 1 :=
  TauCeti.dysonSeriesLeft_zero _

/-- The evolution operator is continuous on `[0, b]` for every `b ≥ 0`. -/
theorem continuousOn_evolOp [Finite P] (A : P → Matrix ι ι ℝ) {σ : ℝ → P}
    (hσ : IsAdmissibleSwitching σ) {b : ℝ} (hb : 0 ≤ b) :
    ContinuousOn (evolOp A σ) (Icc 0 b) := by
  have heq : evolOp A σ = TauCeti.dysonSeriesLeft (switchedMatrixPath A σ) :=
    funext (evolOp_def A σ)
  rw [heq]
  convert PeanoBaker.continuousOn_dysonSeriesLeft_of_isBoundedIntegrableOn
    (isBoundedIntegrableOn_switchedMatrixPath A hσ hb)
  exact (Matrix.linftyOpTopologicalSpace_eq ι ι ℝ).symm

/-- The evolution operator is continuous on `[0, ∞)`. -/
theorem continuousOn_Ici_evolOp [Finite P] (A : P → Matrix ι ι ℝ) {σ : ℝ → P}
    (hσ : IsAdmissibleSwitching σ) :
    ContinuousOn (evolOp A σ) (Ici 0) := by
  intro t ht
  have hb : 0 ≤ t + 1 := by linarith [Set.mem_Ici.mp ht]
  have hc := continuousOn_evolOp A hσ hb
  have hnhds : Icc 0 (t + 1) ∈ 𝓝[Ici 0] t := by
    refine mem_nhdsWithin.mpr ⟨Set.Iio (t + 1), isOpen_Iio, by simp, fun x hx ↦ ?_⟩
    exact ⟨Set.mem_Ici.mp hx.2, le_of_lt (Set.mem_Iio.mp hx.1)⟩
  exact (hc.continuousWithinAt ⟨Set.mem_Ici.mp ht, by linarith⟩).mono_of_mem_nhdsWithin hnhds

/-- Integral equation for `evolOp` on `[0, b]`:
`evolOp A σ t = 1 + ∫ s in 0..t, A (σ s) * evolOp A σ s`. -/
theorem evolOp_eq_one_add_integral [Finite P] (A : P → Matrix ι ι ℝ) {σ : ℝ → P}
    (hσ : IsAdmissibleSwitching σ) {b t : ℝ} (hb : 0 ≤ b) (ht : t ∈ Icc 0 b) :
    evolOp A σ t = 1 + ∫ s in (0 : ℝ)..t, A (σ s) * evolOp A σ s :=
  PeanoBaker.dysonSeriesLeft_eq_one_add_integral_of_isBoundedIntegrableOn
    (isBoundedIntegrableOn_switchedMatrixPath A hσ hb) ht

private lemma continuousOn_evolOp_linfty [Finite P] (A : P → Matrix ι ι ℝ) {σ : ℝ → P}
    (hσ : IsAdmissibleSwitching σ) {b : ℝ} (hb : 0 ≤ b) :
    @ContinuousOn ℝ (Matrix ι ι ℝ) _ (Matrix.linftyOpTopologicalSpace ι ι ℝ)
      (evolOp A σ) (Icc 0 b) :=
  PeanoBaker.continuousOn_dysonSeriesLeft_of_isBoundedIntegrableOn
    (isBoundedIntegrableOn_switchedMatrixPath A hσ hb)

/-- At every point `t ∈ (0, b)` where `σ` is locally constant, `evolOp A σ` is classically
differentiable with derivative `A (σ t) * evolOp A σ t`. -/
theorem hasDerivAt_evolOp_of_eventuallyEq_const [Finite P] (A : P → Matrix ι ι ℝ)
    {σ : ℝ → P} (hσ : IsAdmissibleSwitching σ) {b t : ℝ} (ht : t ∈ Ioo 0 b)
    (hloc : σ =ᶠ[nhds t] Function.const ℝ (σ t)) :
    HasDerivAt (evolOp A σ) (A (σ t) * evolOp A σ t) t := by
  have hb : 0 ≤ b := (ht.1.trans ht.2).le
  have hbp := isBoundedIntegrableOn_switchedMatrixPath A hσ hb
  let _ : TopologicalSpace (Matrix ι ι ℝ) := Matrix.linftyOpTopologicalSpace ι ι ℝ
  have hcont_ev_l : ContinuousOn (evolOp A σ) (Icc 0 b) :=
    continuousOn_evolOp_linfty A hσ hb
  have hmul_cont : ContinuousAt (fun s ↦ A (σ s) * evolOp A σ s) t := by
    have hcont_at : ContinuousAt (evolOp A σ) t :=
      hcont_ev_l.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hconst_mul : ContinuousAt (fun s ↦ A (σ t) * evolOp A σ s) t :=
      continuousAt_const.mul hcont_at
    refine hconst_mul.congr ?_
    filter_upwards [hloc] with s hs
    simp [hs]
  have hcont_b := PeanoBaker.isBoundedIntegrableOn_of_continuousOn hb hcont_ev_l
  have hint_ab := (hbp.mul hcont_b).intervalIntegrable
  have hd_int : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, A (σ s) * evolOp A σ s)
      (A (σ t) * evolOp A σ t) t := by
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ hmul_cont
    · exact hint_ab.mono_set
        (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hb ▸ Ioo_subset_Icc_self ht))
    · have hint_ioo : IntegrableOn (fun s ↦ A (σ s) * evolOp A σ s) (Ioo 0 b) volume :=
        hint_ab.1.mono_set Ioo_subset_Ioc_self
      exact AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hint_ioo.aestronglyMeasurable
        (isOpen_Ioo.mem_nhds ht)
  refine (hd_int.const_add (1 : Matrix ι ι ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
  exact evolOp_eq_one_add_integral A hσ hb hr

/-- Invertibility of `evolOp A σ t` for every `t ≥ 0`. -/
theorem isUnit_evolOp [Finite P] (A : P → Matrix ι ι ℝ) {σ : ℝ → P}
    (hσ : IsAdmissibleSwitching σ) {t : ℝ} (ht : 0 ≤ t) :
    IsUnit (evolOp A σ t) :=
  PeanoBaker.isUnit_dysonSeriesLeft_of_isBoundedIntegrableOn
    (isBoundedIntegrableOn_switchedMatrixPath A hσ ht) ⟨ht, le_rfl⟩

/-- The determinant of `evolOp A σ t` is nonzero for every `t ≥ 0`. -/
theorem det_evolOp_ne_zero [Finite P] (A : P → Matrix ι ι ℝ) {σ : ℝ → P}
    (hσ : IsAdmissibleSwitching σ) {t : ℝ} (ht : 0 ≤ t) :
    (evolOp A σ t).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_evolOp A hσ ht)).ne_zero

/-- Explicit inverse identity: `(evolOp A σ t)⁻¹ = TauCeti.dysonSeries (-switchedMatrixPath A σ) t`.
-/
theorem inv_evolOp_eq_dysonSeries [Finite P] (A : P → Matrix ι ι ℝ) {σ : ℝ → P}
    (hσ : IsAdmissibleSwitching σ) {t : ℝ} (ht : 0 ≤ t) :
    (evolOp A σ t)⁻¹ = TauCeti.dysonSeries (-switchedMatrixPath A σ) t := by
  have hbp := isBoundedIntegrableOn_switchedMatrixPath A hσ ht
  have hright := PeanoBaker.dysonSeriesLeft_mul_dysonSeries_neg_of_isBoundedIntegrableOn
    hbp ⟨ht, le_rfl⟩
  exact Matrix.inv_eq_right_inv hright

/-- Right-inverse identity for `evolOp` when `0 ≤ t`. -/
theorem evolOp_mul_inv [Finite P] (A : P → Matrix ι ι ℝ) {σ : ℝ → P}
    (hσ : IsAdmissibleSwitching σ) {t : ℝ} (ht : 0 ≤ t) :
    evolOp A σ t * (evolOp A σ t)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_evolOp A hσ ht))

/-- Left-inverse identity for `evolOp` when `0 ≤ t`. -/
theorem inv_mul_evolOp [Finite P] (A : P → Matrix ι ι ℝ) {σ : ℝ → P}
    (hσ : IsAdmissibleSwitching σ) {t : ℝ} (ht : 0 ≤ t) :
    (evolOp A σ t)⁻¹ * evolOp A σ t = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_evolOp A hσ ht))

/-- Continuity of `t ↦ (evolOp A σ t)⁻¹` on `[0, b]`. -/
theorem continuousOn_inv_evolOp [Finite P] (A : P → Matrix ι ι ℝ) {σ : ℝ → P}
    (hσ : IsAdmissibleSwitching σ) {b : ℝ} (hb : 0 ≤ b) :
    ContinuousOn (fun t ↦ (evolOp A σ t)⁻¹) (Icc 0 b) := by
  have hbp := isBoundedIntegrableOn_switchedMatrixPath A hσ hb
  have hc := PeanoBaker.continuousOn_dysonSeries_of_isBoundedIntegrableOn hbp.neg
  convert hc.congr fun t ht ↦ inv_evolOp_eq_dysonSeries A hσ ht.1
  exact (Matrix.linftyOpTopologicalSpace_eq ι ι ℝ).symm

/-- Liouville–Jacobi determinant formula for `evolOp`:
`(evolOp A σ t).det = Real.exp (∫ s in 0..t, (A (σ s)).trace)` for `t ≥ 0`. -/
theorem det_evolOp_eq_exp_integral_trace [Finite P] (A : P → Matrix ι ι ℝ) {σ : ℝ → P}
    (hσ : IsAdmissibleSwitching σ) {t : ℝ} (ht : 0 ≤ t) :
    (evolOp A σ t).det = Real.exp (∫ s in (0 : ℝ)..t, (A (σ s)).trace) := by
  have h := Matrix.det_dysonSeriesLeft_of_isBoundedIntegrableOn
    (isBoundedIntegrableOn_switchedMatrixPath A hσ ht) ⟨ht, le_rfl⟩
  simpa [evolOp_def, switchedMatrixPath_apply, Real.exp_eq_exp_ℝ] using h

/-- For a constant switching signal `σ ≡ p`, `evolOp A (fun _ ↦ p) t = NormedSpace.exp (t • A p)`.
-/
theorem evolOp_const (A : P → Matrix ι ι ℝ) (p : P) (t : ℝ) :
    evolOp A (fun _ ↦ p) t = NormedSpace.exp (t • A p) :=
  TauCeti.dysonSeriesLeft_const (A p) t

private lemma evolOp_add_eq_exp_mul_of_const_on_Ioo_linfty [Finite P] (A : P → Matrix ι ι ℝ)
    {σ : ℝ → P} (hσ : IsAdmissibleSwitching σ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p₀ : P)
    (hconst : ∀ s ∈ Ioo a (a + b), σ s = p₀) :
    let _ : TopologicalSpace (Matrix ι ι ℝ) := Matrix.linftyOpTopologicalSpace ι ι ℝ
    evolOp A σ (a + b) = NormedSpace.exp (b • A p₀) * evolOp A σ a := by
  let _ : TopologicalSpace (Matrix ι ι ℝ) := Matrix.linftyOpTopologicalSpace ι ι ℝ
  have hab : 0 ≤ a + b := add_nonneg ha hb
  have hbp := isBoundedIntegrableOn_switchedMatrixPath A hσ hab
  have hbp_sub : PeanoBaker.IsBoundedIntegrableOn (switchedMatrixPath A σ) a (a + b) :=
    hbp.mono_Icc (by linarith) (Icc_subset_Icc_left ha)
  have hev_cont_all : ContinuousOn (evolOp A σ) (Icc 0 (a + b)) :=
    continuousOn_evolOp_linfty A hσ hab
  have hev_cont : ContinuousOn (evolOp A σ) (Icc a (a + b)) :=
    hev_cont_all.mono (Icc_subset_Icc_left ha)
  have hev_int : ∀ t ∈ Icc a (a + b),
      evolOp A σ t = evolOp A σ a + ∫ s in a..t, switchedMatrixPath A σ s * evolOp A σ s := by
    intro t ht
    have ht0 : t ∈ Icc 0 (a + b) := ⟨ha.trans ht.1, ht.2⟩
    have ha0 : a ∈ Icc 0 (a + b) := ⟨ha, by linarith⟩
    have hprod_bp := hbp.mul (PeanoBaker.isBoundedIntegrableOn_of_continuousOn hab hev_cont_all)
    have hint_0a := (hprod_bp.mono_Icc ha (Icc_subset_Icc_right (by linarith))).intervalIntegrable
    have hint_at := (hprod_bp.mono_Icc ht.1 (Icc_subset_Icc ha ht.2)).intervalIntegrable
    change IntervalIntegrable (fun s ↦ A (σ s) * evolOp A σ s) volume 0 a at hint_0a
    change IntervalIntegrable (fun s ↦ A (σ s) * evolOp A σ s) volume a t at hint_at
    change evolOp A σ t = evolOp A σ a + ∫ s in a..t, A (σ s) * evolOp A σ s
    rw [evolOp_eq_one_add_integral A hσ hab ht0, evolOp_eq_one_add_integral A hσ hab ha0,
      add_assoc, ← intervalIntegral.integral_add_adjacent_intervals hint_0a hint_at]
  let Z : ℝ → Matrix ι ι ℝ := fun t ↦ NormedSpace.exp ((t - a) • A p₀) * evolOp A σ a
  have hZ_cont : ContinuousOn Z (Icc a (a + b)) := by
    have hcont_exp : Continuous (fun t : ℝ ↦ NormedSpace.exp ((t - a) • A p₀)) :=
      NormedSpace.exp_continuous.comp ((continuous_id.sub continuous_const).smul continuous_const)
    exact (hcont_exp.mul continuous_const).continuousOn
  have hZ0 : Z a = evolOp A σ a := by simp [Z]
  have hZ_int : ∀ t ∈ Icc a (a + b),
      Z t = Z a + ∫ s in a..t, switchedMatrixPath A σ s * Z s := by
    intro t ht
    have hd : ∀ s ∈ Ioo a t, HasDerivAt Z (A p₀ * Z s) s := fun s _ ↦ by
      have hexp := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (A p₀) (s - a)).scomp s
        ((hasDerivAt_id s).sub_const a)
      simpa only [Z, id_eq, Function.comp_def, one_smul, mul_assoc] using
        hexp.mul_const (evolOp A σ a)
    have hderiv_cont : ContinuousOn (fun s ↦ A p₀ * Z s) (Icc a t) :=
      continuousOn_const.mul (hZ_cont.mono (Icc_subset_Icc_right ht.2))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hZ_cont.mono (Icc_subset_Icc_right ht.2)) hd
      ((hderiv_cont.mono (by rw [uIcc_of_le ht.1])).intervalIntegrable)
    have hcongr : ∫ s in a..t, A p₀ * Z s = ∫ s in a..t, switchedMatrixPath A σ s * Z s := by
      refine intervalIntegral.integral_congr_uIoo fun s hs ↦ ?_
      rw [uIoo_of_le ht.1] at hs
      rw [switchedMatrixPath_apply, hconst s ⟨hs.1, hs.2.trans_le ht.2⟩]
    rw [← hcongr, hftc]
    abel
  have heq := PeanoBaker.eqOn_of_hasDeriv_mul_left_of_isBoundedIntegrableOn hbp_sub hev_cont
    hZ_cont hZ0.symm hev_int hZ_int ⟨by linarith, le_rfl⟩
  simpa [Z] using heq

/-- Over a subinterval `[a, a + b]` (`0 ≤ a`, `0 ≤ b`) where `σ` equals `p₀` on `(a, a + b)`,
the evolution operator multiplies on the left by `NormedSpace.exp (b • A p₀)`. -/
theorem evolOp_add_eq_exp_mul_of_const_on_Ioo [Finite P] (A : P → Matrix ι ι ℝ) {σ : ℝ → P}
    (hσ : IsAdmissibleSwitching σ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p₀ : P)
    (hconst : ∀ s ∈ Ioo a (a + b), σ s = p₀) :
    evolOp A σ (a + b) = NormedSpace.exp (b • A p₀) * evolOp A σ a := by
  convert evolOp_add_eq_exp_mul_of_const_on_Ioo_linfty A hσ ha hb p₀ hconst
  exact (Matrix.linftyOpTopologicalSpace_eq ι ι ℝ).symm

end EvolOp

end SwitchedSystem

/-! ### 2. Levi–Malcev decomposition and conjugated radical evolution -/

section LeviMalcev

variable {P ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The real matrix Lie subalgebra $\mathfrak{g} = \{A_p : p \in \mathcal{P}\}_{LA}$ generated by
the mode matrices inside $\mathfrak{gl}_n(\mathbb{R})$. -/
def generatedLieAlgebra (A : P → Matrix ι ι ℝ) : LieSubalgebra ℝ (Matrix ι ι ℝ) :=
  LieSubalgebra.lieSpan ℝ (Matrix ι ι ℝ) (Set.range A)

/-- Definitional unfolding of `generatedLieAlgebra`. -/
theorem generatedLieAlgebra_def (A : P → Matrix ι ι ℝ) :
    generatedLieAlgebra A = LieSubalgebra.lieSpan ℝ (Matrix ι ι ℝ) (Set.range A) := by
  rfl

/-- Every mode matrix `A p` belongs to `generatedLieAlgebra A`. -/
theorem mem_generatedLieAlgebra (A : P → Matrix ι ι ℝ) (p : P) :
    A p ∈ generatedLieAlgebra A :=
  LieSubalgebra.subset_lieSpan (Set.mem_range_self p)

/-- A Levi–Malcev decomposition of the matrix Lie algebra $\mathfrak{g} = \{A_p\}_{LA}$:
a splitting $\mathfrak{g} = \mathfrak{m} \oplus \mathfrak{h}$ where $\mathfrak{m}$ is the solvable
radical `LieAlgebra.radical ℝ 𝔤`, $\mathfrak{h}$ is a semisimple Lie subalgebra of $\mathfrak{g}$,
and each $A_p = A_p^{\mathfrak{m}} + A_p^{\mathfrak{h}}$ with $A_p^{\mathfrak{m}} \in \mathfrak{m}$
and $A_p^{\mathfrak{h}} \in \mathfrak{h}$. -/
def IsLeviMalcevDecomp (A A_m A_h : P → Matrix ι ι ℝ) : Prop :=
  ∃ h : LieSubalgebra ℝ (generatedLieAlgebra A),
    LieAlgebra.IsSemisimple ℝ h ∧
    IsCompl (LieAlgebra.radical ℝ (generatedLieAlgebra A)).toSubmodule h.toSubmodule ∧
    (∀ p, A p = A_m p + A_h p) ∧
    (∀ p, ∃ x : LieAlgebra.radical ℝ (generatedLieAlgebra A), (x : Matrix ι ι ℝ) = A_m p) ∧
    (∀ p, ∃ y : h, (y : Matrix ι ι ℝ) = A_h p)

/-- Definitional unfolding of `IsLeviMalcevDecomp`. -/
theorem isLeviMalcevDecomp_def (A A_m A_h : P → Matrix ι ι ℝ) :
    IsLeviMalcevDecomp A A_m A_h =
      ∃ h : LieSubalgebra ℝ (generatedLieAlgebra A),
        LieAlgebra.IsSemisimple ℝ h ∧
        IsCompl (LieAlgebra.radical ℝ (generatedLieAlgebra A)).toSubmodule h.toSubmodule ∧
        (∀ p, A p = A_m p + A_h p) ∧
        (∀ p, ∃ x : LieAlgebra.radical ℝ (generatedLieAlgebra A), (x : Matrix ι ι ℝ) = A_m p) ∧
        (∀ p, ∃ y : h, (y : Matrix ι ι ℝ) = A_h p) := by
  rfl

/-- Every finite-dimensional real matrix Lie algebra admits a Levi–Malcev decomposition via
`TauCeti.exists_leviComplement`. -/
theorem exists_leviMalcevDecomp (A : P → Matrix ι ι ℝ) :
    ∃ A_m A_h : P → Matrix ι ι ℝ, IsLeviMalcevDecomp A A_m A_h := by
  classical
  let 𝔤 := generatedLieAlgebra A
  have _inst_fin : FiniteDimensional ℝ 𝔤 := inferInstance
  obtain ⟨h, hcomp⟩ := TauCeti.exists_leviComplement ℝ 𝔤
  have hkill : LieAlgebra.IsKilling ℝ h :=
    LieAlgebra.isKilling_of_equiv ((LieAlgebra.radical ℝ 𝔤).quotientEquivOfIsCompl h hcomp)
  have hss : LieAlgebra.IsSemisimple ℝ h :=
    (LieAlgebra.isKilling_iff_isSemisimple ℝ h).mp hkill
  have hsplit : ∀ p : P, ∃ (x : LieAlgebra.radical ℝ 𝔤) (y : h),
      ((x : 𝔤) : Matrix ι ι ℝ) + ((y : 𝔤) : Matrix ι ι ℝ) = A p := by
    intro p
    have hp_top : (⟨A p, mem_generatedLieAlgebra A p⟩ : 𝔤) ∈
        (LieAlgebra.radical ℝ 𝔤).toSubmodule ⊔ h.toSubmodule := by
      rw [hcomp.codisjoint.eq_top]
      exact Submodule.mem_top
    obtain ⟨x0, hx0, y0, hy0, hxy⟩ := Submodule.mem_sup.mp hp_top
    refine ⟨⟨x0, hx0⟩, ⟨y0, hy0⟩, ?_⟩
    exact congrArg Subtype.val hxy
  choose x y hxy using hsplit
  exact ⟨fun p ↦ (x p : Matrix ι ι ℝ), fun p ↦ (y p : Matrix ι ι ℝ),
    h, hss, hcomp, fun p ↦ (hxy p).symm, fun p ↦ ⟨x p, rfl⟩, fun p ↦ ⟨y p, rfl⟩⟩

section RadicalEvol

open scoped Matrix.Norms.Operator

/-- The conjugated radical generator path
$t \mapsto (\Phi^{\mathfrak{h}}(t))^{-1} A_{\sigma(t)}^{\mathfrak{m}} \Phi^{\mathfrak{h}}(t)$
appearing in Equation (`Eq2.7`). -/
noncomputable def conjRadicalPath (A_m A_h : P → Matrix ι ι ℝ) (σ : ℝ → P) (t : ℝ) :
    Matrix ι ι ℝ :=
  (evolOp A_h σ t)⁻¹ * A_m (σ t) * evolOp A_h σ t

/-- Definitional unfolding of `conjRadicalPath`. -/
theorem conjRadicalPath_def (A_m A_h : P → Matrix ι ι ℝ) (σ : ℝ → P) (t : ℝ) :
    conjRadicalPath A_m A_h σ t = (evolOp A_h σ t)⁻¹ * A_m (σ t) * evolOp A_h σ t := by
  rfl

/-- Evaluation of `conjRadicalPath`. -/
@[simp, grind =]
theorem conjRadicalPath_apply (A_m A_h : P → Matrix ι ι ℝ) (σ : ℝ → P) (t : ℝ) :
    conjRadicalPath A_m A_h σ t = (evolOp A_h σ t)⁻¹ * A_m (σ t) * evolOp A_h σ t := by
  rfl

private lemma continuousOn_inv_evolOp_linfty [Finite P] (A : P → Matrix ι ι ℝ) {σ : ℝ → P}
    (hσ : IsAdmissibleSwitching σ) {b : ℝ} (hb : 0 ≤ b) :
    @ContinuousOn ℝ (Matrix ι ι ℝ) _ (Matrix.linftyOpTopologicalSpace ι ι ℝ)
      (fun t ↦ (evolOp A σ t)⁻¹) (Icc 0 b) := by
  have hbp := isBoundedIntegrableOn_switchedMatrixPath A hσ hb
  have hc := PeanoBaker.continuousOn_dysonSeries_of_isBoundedIntegrableOn hbp.neg
  exact hc.congr fun t ht ↦ inv_evolOp_eq_dysonSeries A hσ ht.1

/-- The conjugated radical generator path `conjRadicalPath A_m A_h σ` is bounded and integrable on
`[0, b]` for every `b ≥ 0`. -/
theorem isBoundedIntegrableOn_conjRadicalPath [Finite P] (A_m A_h : P → Matrix ι ι ℝ)
    {σ : ℝ → P} (hσ : IsAdmissibleSwitching σ) {b : ℝ} (hb : 0 ≤ b) :
    PeanoBaker.IsBoundedIntegrableOn (conjRadicalPath A_m A_h σ) 0 b := by
  let _ : TopologicalSpace (Matrix ι ι ℝ) := Matrix.linftyOpTopologicalSpace ι ι ℝ
  have hm := isBoundedIntegrableOn_switchedMatrixPath A_m hσ hb
  have hh := PeanoBaker.isBoundedIntegrableOn_of_continuousOn hb
    (continuousOn_evolOp_linfty A_h hσ hb)
  have hinv := PeanoBaker.isBoundedIntegrableOn_of_continuousOn hb
    (continuousOn_inv_evolOp_linfty A_h hσ hb)
  exact (hinv.mul hm).mul hh

/-- The conjugated radical evolution operator $\Phi^{\mathfrak{m}}(t)$ solving (`Eq2.7`) with
$\Phi^{\mathfrak{m}}(0) = I$. -/
noncomputable def evolOpM (A_m A_h : P → Matrix ι ι ℝ) (σ : ℝ → P) (t : ℝ) : Matrix ι ι ℝ :=
  TauCeti.dysonSeriesLeft (conjRadicalPath A_m A_h σ) t

/-- Definitional unfolding of `evolOpM`. -/
theorem evolOpM_def (A_m A_h : P → Matrix ι ι ℝ) (σ : ℝ → P) (t : ℝ) :
    evolOpM A_m A_h σ t = TauCeti.dysonSeriesLeft (conjRadicalPath A_m A_h σ) t := by
  rfl

/-- At `t = 0`, `evolOpM` equals the identity matrix. -/
@[simp, grind =]
theorem evolOpM_zero (A_m A_h : P → Matrix ι ι ℝ) (σ : ℝ → P) : evolOpM A_m A_h σ 0 = 1 :=
  TauCeti.dysonSeriesLeft_zero _

/-- Continuity of `evolOpM` on `[0, b]`. -/
theorem continuousOn_evolOpM [Finite P] (A_m A_h : P → Matrix ι ι ℝ) {σ : ℝ → P}
    (hσ : IsAdmissibleSwitching σ) {b : ℝ} (hb : 0 ≤ b) :
    ContinuousOn (evolOpM A_m A_h σ) (Icc 0 b) := by
  have heq : evolOpM A_m A_h σ = TauCeti.dysonSeriesLeft (conjRadicalPath A_m A_h σ) :=
    funext (evolOpM_def A_m A_h σ)
  rw [heq]
  convert PeanoBaker.continuousOn_dysonSeriesLeft_of_isBoundedIntegrableOn
    (isBoundedIntegrableOn_conjRadicalPath A_m A_h hσ hb)
  exact (Matrix.linftyOpTopologicalSpace_eq ι ι ℝ).symm

/-- Volterra integral equation for `evolOpM` on `[0, b]`. -/
theorem evolOpM_eq_one_add_integral [Finite P] (A_m A_h : P → Matrix ι ι ℝ) {σ : ℝ → P}
    (hσ : IsAdmissibleSwitching σ) {b t : ℝ} (hb : 0 ≤ b) (ht : t ∈ Icc 0 b) :
    evolOpM A_m A_h σ t =
      1 + ∫ s in (0 : ℝ)..t, conjRadicalPath A_m A_h σ s * evolOpM A_m A_h σ s :=
  PeanoBaker.dysonSeriesLeft_eq_one_add_integral_of_isBoundedIntegrableOn
    (isBoundedIntegrableOn_conjRadicalPath A_m A_h hσ hb) ht

private lemma continuousOn_evolOpM_linfty [Finite P] (A_m A_h : P → Matrix ι ι ℝ) {σ : ℝ → P}
    (hσ : IsAdmissibleSwitching σ) {b : ℝ} (hb : 0 ≤ b) :
    @ContinuousOn ℝ (Matrix ι ι ℝ) _ (Matrix.linftyOpTopologicalSpace ι ι ℝ)
      (evolOpM A_m A_h σ) (Icc 0 b) :=
  PeanoBaker.continuousOn_dysonSeriesLeft_of_isBoundedIntegrableOn
    (isBoundedIntegrableOn_conjRadicalPath A_m A_h hσ hb)

/-- Classical differentiability of `evolOpM` at every `t ∈ (0, b)` where `σ` is locally constant.
-/
theorem hasDerivAt_evolOpM_of_eventuallyEq_const [Finite P] (A_m A_h : P → Matrix ι ι ℝ)
    {σ : ℝ → P} (hσ : IsAdmissibleSwitching σ) {b t : ℝ} (ht : t ∈ Ioo 0 b)
    (hloc : σ =ᶠ[nhds t] Function.const ℝ (σ t)) :
    HasDerivAt (evolOpM A_m A_h σ) (conjRadicalPath A_m A_h σ t * evolOpM A_m A_h σ t) t := by
  have hb : 0 ≤ b := (ht.1.trans ht.2).le
  have hbp := isBoundedIntegrableOn_conjRadicalPath A_m A_h hσ hb
  let _ : TopologicalSpace (Matrix ι ι ℝ) := Matrix.linftyOpTopologicalSpace ι ι ℝ
  have hcont_m := continuousOn_evolOpM_linfty A_m A_h hσ hb
  have hcont_h := continuousOn_evolOp_linfty A_h hσ hb
  have hcont_inv := continuousOn_inv_evolOp_linfty A_h hσ hb
  have hmul_cont : ContinuousAt (fun s ↦ conjRadicalPath A_m A_h σ s * evolOpM A_m A_h σ s) t := by
    have ht_nhds : Icc 0 b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hconst_cont : ContinuousAt
        (fun s ↦ ((evolOp A_h σ s)⁻¹ * A_m (σ t) * evolOp A_h σ s) * evolOpM A_m A_h σ s) t :=
      (((hcont_inv.continuousAt ht_nhds).mul continuousAt_const).mul
        (hcont_h.continuousAt ht_nhds)).mul (hcont_m.continuousAt ht_nhds)
    refine hconst_cont.congr ?_
    filter_upwards [hloc] with s hs
    simp [conjRadicalPath_apply, hs]
  have hcont_b := PeanoBaker.isBoundedIntegrableOn_of_continuousOn hb hcont_m
  have hint_ab := (hbp.mul hcont_b).intervalIntegrable
  have hd_int :
      HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, conjRadicalPath A_m A_h σ s * evolOpM A_m A_h σ s)
        (conjRadicalPath A_m A_h σ t * evolOpM A_m A_h σ t) t := by
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ hmul_cont
    · exact hint_ab.mono_set
        (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hb ▸ Ioo_subset_Icc_self ht))
    · have hint_ioo : IntegrableOn
          (fun s ↦ conjRadicalPath A_m A_h σ s * evolOpM A_m A_h σ s) (Ioo 0 b) volume :=
        hint_ab.1.mono_set Ioo_subset_Ioc_self
      exact AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hint_ioo.aestronglyMeasurable
        (isOpen_Ioo.mem_nhds ht)
  refine (hd_int.const_add (1 : Matrix ι ι ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
  exact evolOpM_eq_one_add_integral A_m A_h hσ hb hr

end RadicalEvol

end LeviMalcev

/-! ### 3. GUES, spanning sets, topological entropy, and Lyapunov determinant exponent -/

section EntropyAndStability

variable {P ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Global uniform exponential stability (GUES) for a switched linear system
$\dot{x} = A_{\sigma(t)} x$ over all admissible piecewise-constant switching signals $\sigma$:
there exist $M > 0$ and $\lambda > 0$ such that every trajectory $x(t) = \Phi_\sigma(t) x_0$
satisfies $\|x(t)\| \le M e^{-\lambda t} \|x_0\|$ for all $t \ge 0$. -/
def IsGUES (A : P → Matrix ι ι ℝ) : Prop :=
  ∃ M lam : ℝ, 0 < M ∧ 0 < lam ∧
    ∀ (σ : ℝ → P), IsAdmissibleSwitching σ →
      ∀ (x₀ : EuclideanSpace ℝ ι) (t : ℝ), 0 ≤ t →
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (evolOp A σ t) x₀‖ ≤
          M * Real.exp (-lam * t) * ‖x₀‖

/-- Definitional unfolding of `IsGUES`. -/
theorem isGUES_def (A : P → Matrix ι ι ℝ) :
    IsGUES A =
      (∃ M lam : ℝ, 0 < M ∧ 0 < lam ∧
        ∀ (σ : ℝ → P), IsAdmissibleSwitching σ →
          ∀ (x₀ : EuclideanSpace ℝ ι) (t : ℝ), 0 ≤ t →
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (evolOp A σ t) x₀‖ ≤
              M * Real.exp (-lam * t) * ‖x₀‖) := by
  rfl

/-- Characterization of `IsGUES`. -/
@[simp, grind =]
theorem isGUES_iff {A : P → Matrix ι ι ℝ} :
    IsGUES A ↔
      ∃ M lam : ℝ, 0 < M ∧ 0 < lam ∧
        ∀ (σ : ℝ → P), IsAdmissibleSwitching σ →
          ∀ (x₀ : EuclideanSpace ℝ ι) (t : ℝ), 0 ≤ t →
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (evolOp A σ t) x₀‖ ≤
              M * Real.exp (-lam * t) * ‖x₀‖ :=
  Iff.rfl

/-- A subset `F ⊆ X` is `(T, ε)`-spanning for `K` with respect to `Φ : ℝ → Matrix ι ι ℝ` if for
every `x ∈ K` there exists `y ∈ F` with `‖Φ(t) x - Φ(t) y‖ ≤ ε` for all `t ∈ [0, T]`. -/
def IsSpanningSet (Φ : ℝ → Matrix ι ι ℝ) (X K : Set (EuclideanSpace ℝ ι))
    (T ε : ℝ) (F : Set (EuclideanSpace ℝ ι)) : Prop :=
  F ⊆ X ∧ ∀ x ∈ K, ∃ y ∈ F, ∀ t ∈ Icc 0 T,
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Φ t) x - Matrix.toEuclideanCLM (𝕜 := ℝ) (Φ t) y‖ ≤ ε

/-- Definitional unfolding of `IsSpanningSet`. -/
theorem isSpanningSet_def (Φ : ℝ → Matrix ι ι ℝ) (X K : Set (EuclideanSpace ℝ ι))
    (T ε : ℝ) (F : Set (EuclideanSpace ℝ ι)) :
    IsSpanningSet Φ X K T ε F =
      (F ⊆ X ∧ ∀ x ∈ K, ∃ y ∈ F, ∀ t ∈ Icc 0 T,
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Φ t) x - Matrix.toEuclideanCLM (𝕜 := ℝ) (Φ t) y‖ ≤ ε) := by
  rfl

/-- Characterization of `IsSpanningSet`. -/
@[simp, grind =]
theorem isSpanningSet_iff {Φ : ℝ → Matrix ι ι ℝ} {X K : Set (EuclideanSpace ℝ ι)}
    {T ε : ℝ} {F : Set (EuclideanSpace ℝ ι)} :
    IsSpanningSet Φ X K T ε F ↔
      F ⊆ X ∧ ∀ x ∈ K, ∃ y ∈ F, ∀ t ∈ Icc 0 T,
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Φ t) x - Matrix.toEuclideanCLM (𝕜 := ℝ) (Φ t) y‖ ≤ ε :=
  Iff.rfl

/-- Equivalence between `IsSpanningSet` and the supremum formulation in (`Eq2.10`) when `0 ≤ T`
and `Φ` is continuous on `[0, T]`. -/
theorem isSpanningSet_iff_sSup {Φ : ℝ → Matrix ι ι ℝ} {X K : Set (EuclideanSpace ℝ ι)}
    {T ε : ℝ} (hT : 0 ≤ T) (hΦ : ContinuousOn Φ (Icc 0 T))
    {F : Set (EuclideanSpace ℝ ι)} :
    IsSpanningSet Φ X K T ε F ↔
      F ⊆ X ∧ ∀ x ∈ K, ∃ y ∈ F,
        sSup ((fun t : ℝ ↦
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Φ t) x -
            Matrix.toEuclideanCLM (𝕜 := ℝ) (Φ t) y‖) '' Icc 0 T) ≤ ε := by
  refine and_congr_right' (forall₂_congr fun x _ ↦ exists_congr fun y ↦ and_congr_right fun _ ↦ ?_)
  have hne : (Icc (0 : ℝ) T).Nonempty := ⟨0, ⟨le_rfl, hT⟩⟩
  have hcont : ContinuousOn (fun t : ℝ ↦
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Φ t) x -
        Matrix.toEuclideanCLM (𝕜 := ℝ) (Φ t) y‖) (Icc 0 T) := by
    have hclm : ContinuousOn (fun t : ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Φ t)) (Icc 0 T) :=
      Matrix.continuous_toEuclideanCLM.comp_continuousOn hΦ
    exact ((hclm.clm_apply continuousOn_const).sub (hclm.clm_apply continuousOn_const)).norm
  have hbdd : BddAbove ((fun t : ℝ ↦
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Φ t) x -
        Matrix.toEuclideanCLM (𝕜 := ℝ) (Φ t) y‖) '' Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  constructor
  · intro h
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact h t ht
  · intro h t ht
    exact (le_csSup hbdd (mem_image_of_mem _ ht)).trans h

/-- Minimal cardinality $r(T, \epsilon, \mathscr{K}, \Phi_t)$ in `ℕ∞` of a finite `(T, ε)`-spanning
subset `F ⊆ X` for `K`. -/
noncomputable def spanningMincard (Φ : ℝ → Matrix ι ι ℝ) (X K : Set (EuclideanSpace ℝ ι))
    (T ε : ℝ) : ℕ∞ :=
  ⨅ (F : Finset (EuclideanSpace ℝ ι)) (_ : IsSpanningSet Φ X K T ε (F : Set (EuclideanSpace ℝ ι))),
    (F.card : ℕ∞)

/-- Definitional unfolding of `spanningMincard`. -/
theorem spanningMincard_def (Φ : ℝ → Matrix ι ι ℝ) (X K : Set (EuclideanSpace ℝ ι))
    (T ε : ℝ) :
    spanningMincard Φ X K T ε =
      ⨅ (F : Finset (EuclideanSpace ℝ ι))
        (_ : IsSpanningSet Φ X K T ε (F : Set (EuclideanSpace ℝ ι))), (F.card : ℕ∞) := by
  rfl

/-- Any finite `(T, ε)`-spanning set upper-bounds `spanningMincard`. -/
theorem spanningMincard_le_card {Φ : ℝ → Matrix ι ι ℝ} {X K : Set (EuclideanSpace ℝ ι)}
    {T ε : ℝ} {F : Finset (EuclideanSpace ℝ ι)}
    (hF : IsSpanningSet Φ X K T ε (F : Set (EuclideanSpace ℝ ι))) :
    spanningMincard Φ X K T ε ≤ (F.card : ℕ∞) :=
  iInf₂_le F hF

/-- Helper mapping a cardinality `r : ℕ∞` and horizon `T : ℝ` to `(log r / T : EReal)`,
preserving `⊤ ↦ ⊤` and `0 ↦ ⊥` so empty covers and missing finite covers never collapse to
Mathlib's `Real.log 0 = 0`. -/
noncomputable def enatLogDiv (r : ℕ∞) (T : ℝ) : EReal :=
  match r with
  | ⊤ => ⊤
  | (k : ℕ) => if k = 0 then ⊥ else ((Real.log (k : ℝ) / T : ℝ) : EReal)

/-- Definitional unfolding of `enatLogDiv`. -/
theorem enatLogDiv_def (r : ℕ∞) (T : ℝ) :
    enatLogDiv r T = match r with
      | ⊤ => ⊤
      | (k : ℕ) => if k = 0 then ⊥ else ((Real.log (k : ℝ) / T : ℝ) : EReal) := by
  rfl

/-- Evaluation of `enatLogDiv` at `0`. -/
@[simp, grind =]
theorem enatLogDiv_zero (T : ℝ) : enatLogDiv 0 T = ⊥ := by
  change (if (0 : ℕ) = 0 then (⊥ : EReal) else _) = ⊥
  simp

/-- Evaluation of `enatLogDiv` at a positive natural number `k > 0`. -/
theorem enatLogDiv_natCast_of_pos {k : ℕ} (hk : 0 < k) (T : ℝ) :
    enatLogDiv (k : ℕ∞) T = ((Real.log (k : ℝ) / T : ℝ) : EReal) := by
  simp [enatLogDiv, hk.ne']

/-- Evaluation of `enatLogDiv` at `⊤`. -/
@[simp, grind =]
theorem enatLogDiv_top (T : ℝ) : enatLogDiv ⊤ T = ⊤ := by
  rfl

/-- Scale-`ε` growth rate
$\limsup_{T \to \infty} \frac{1}{T} \log r(T, \epsilon, \mathscr{K}, \Phi_t)$ in `EReal`. -/
noncomputable def entropyAtScale (Φ : ℝ → Matrix ι ι ℝ) (X K : Set (EuclideanSpace ℝ ι))
    (ε : ℝ) : EReal :=
  Filter.limsup (fun T : ℝ ↦ enatLogDiv (spanningMincard Φ X K T ε) T) Filter.atTop

/-- Definitional unfolding of `entropyAtScale`. -/
theorem entropyAtScale_def (Φ : ℝ → Matrix ι ι ℝ) (X K : Set (EuclideanSpace ℝ ι)) (ε : ℝ) :
    entropyAtScale Φ X K ε =
      Filter.limsup (fun T : ℝ ↦ enatLogDiv (spanningMincard Φ X K T ε) T) Filter.atTop := by
  rfl

/-- Topological entropy $h(\mathscr{K}, \Phi_t) = \lim_{\epsilon \searrow 0} \limsup_{T \to \infty}
\frac{1}{T} \log r(T, \epsilon, \mathscr{K}, \Phi_t)$ in (`Eq2.11`), defined via the monotone
supremum over `ε > 0` (and proved equal to the right limit `𝓝[>] 0` in `LeviAndEntropy.lean`). -/
noncomputable def topologicalEntropy (Φ : ℝ → Matrix ι ι ℝ)
    (X K : Set (EuclideanSpace ℝ ι)) : EReal :=
  ⨆ (ε : ℝ) (_ : 0 < ε), entropyAtScale Φ X K ε

/-- Definitional unfolding of `topologicalEntropy`. -/
theorem topologicalEntropy_def (Φ : ℝ → Matrix ι ι ℝ) (X K : Set (EuclideanSpace ℝ ι)) :
    topologicalEntropy Φ X K = ⨆ (ε : ℝ) (_ : 0 < ε), entropyAtScale Φ X K ε := by
  rfl

/-- Characteristic Lyapunov determinant exponent
$\limsup_{t \to \infty} \frac{1}{t} \log |\det(\Phi(t))|$ from (`Eq3.4`), guarding
$\det(\Phi(t)) = 0$ to `⊥` rather than using Mathlib's totalized `Real.log 0 = 0`. -/
noncomputable def charLyapunovExp (Φ : ℝ → Matrix ι ι ℝ) : EReal :=
  Filter.limsup
    (fun t : ℝ ↦ if (Φ t).det = 0 then ⊥ else ((Real.log |(Φ t).det| / t : ℝ) : EReal))
    Filter.atTop

/-- Definitional unfolding of `charLyapunovExp`. -/
theorem charLyapunovExp_def (Φ : ℝ → Matrix ι ι ℝ) :
    charLyapunovExp Φ =
      Filter.limsup
        (fun t : ℝ ↦ if (Φ t).det = 0 then ⊥ else ((Real.log |(Φ t).det| / t : ℝ) : EReal))
        Filter.atTop := by
  rfl

end EntropyAndStability

end Papers.arxiv_1310_5351
