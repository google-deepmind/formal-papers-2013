module

public import Papers.arxiv_1311_6900.Advection

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 1D Advection: Semi-Discrete Lagrangian, Discrete Adjoint, and Consistency

Section 3.1 (lines 1057–1153) of Wilcox, Stadler, Bui-Thanh, and
Ghattas, *Discretely exact derivatives for hyperbolic PDE-constrained optimization problems
discretized by the discontinuous Galerkin method* (`arXiv:1311.6900`, `dggradient_clean.tex`;
public domain `http://creativecommons.org/publicdomain/`).

All results are proven under standard Lean axioms building on `Papers.«arxiv-1311.6900».Advection`.
The discrete gradient, formalization note counterexamples, and concrete two-element witness are
formalized in `Papers.«arxiv-1311.6900».AdvectionGradient`.

- **Main declarations**: `advCostFunctional`, `advLagrangian`, `advAdjWeakLeftBCRHS`,
  `advAdjWeakRHS`, `advAdjStrongLeftBCRHS`, `advAdjStrongRHS`, `advLagrangian_eq_advStrongRHS`,
  `adv_lagrangian_var_p`, `adv_lagrangian_var_u`, `adv_adjweak_eq_adjstrong_exact`,
  `adv_adjstrong_consistent`, `adv_adjweak_consistent_exact`.
- **Source correspondence**: lines 1057–1095 (Eq. (19)); lines 1096–1153
  (Eqs. (20a)–(20c), Eq. (21), Remark 1).
-/

public section

open MeasureTheory Set
open scoped BigOperators Interval

namespace Papers.arxiv_1311_6900.Advection

/-! ### Lagrangian, discrete adjoint, and consistency (Eq. (19), Eq. (20)) -/

section LagrangianAndAdjoint
noncomputable section

/-- Semi-discrete cost functional Eq. (19) (lines 1059--1061). -/
@[expose] def advCostFunctional {M : ℕ} (m : Mesh1D M) (T : ℝ) (Q : Fin (M + 1) → (ℝ → ℝ) → ℝ)
    (jOmega jGamma r : ℝ → ℝ → ℝ) (a : ℝ → ℝ) (u : Fin (M + 1) → ℝ → ℝ → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, ∑ e : Fin (M + 1), Q e (fun x ↦ jOmega x (u e x t))) +
    (∫ t in (0 : ℝ)..T, jGamma m.leftBoundary (u 0 m.leftBoundary t) +
      jGamma m.rightBoundary (u (Fin.last M) m.rightBoundary t)) +
    ∑ e : Fin (M + 1), Q e (fun x ↦ r x (a x))
theorem advCostFunctional_def {M : ℕ} (m : Mesh1D M) (T : ℝ) (Q : Fin (M + 1) → (ℝ → ℝ) → ℝ)
    (jOmega jGamma r : ℝ → ℝ → ℝ) (a : ℝ → ℝ) (u : Fin (M + 1) → ℝ → ℝ → ℝ) :
    advCostFunctional m T Q jOmega jGamma r a u =
      (∫ t in (0 : ℝ)..T, ∑ e : Fin (M + 1), Q e (fun x ↦ jOmega x (u e x t))) +
        (∫ t in (0 : ℝ)..T, jGamma m.leftBoundary (u 0 m.leftBoundary t) +
          jGamma m.rightBoundary (u (Fin.last M) m.rightBoundary t)) +
        ∑ e : Fin (M + 1), Q e (fun x ↦ r x (a x)) := rfl

/-- Semi-discrete Lagrangian combining Eq. (19) and Eq. (18). -/
@[expose] def advLagrangian {M : ℕ} (m : Mesh1D M) (T α : ℝ) (Q : Fin (M + 1) → (ℝ → ℝ) → ℝ)
    (jOmega jGamma r : ℝ → ℝ → ℝ) (a uIn : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (u p : Fin (M + 1) → ℝ → ℝ → ℝ) : ℝ :=
  advCostFunctional m T Q jOmega jGamma r a u +
    (∫ t in (0 : ℝ)..T, ∑ e : Fin (M + 1), Q e (fun x ↦
      (deriv (fun s ↦ u e x s) t + deriv (fun y ↦ a y * u e y t) x - f x t) * p e x t)) -
    (∫ t in (0 : ℝ)..T, advStrong1InteriorRHS (fun k ↦ a (m.nodes k)) α
      (fun e ↦ u e (m.elemLeft e) t) (fun e ↦ u e (m.elemRight e) t)
      (fun e ↦ p e (m.elemLeft e) t) (fun e ↦ p e (m.elemRight e) t)) -
    (∫ t in (0 : ℝ)..T, advStrong1LeftBCRHS (a m.leftBoundary) α (uIn t)
      (u 0 m.leftBoundary t) (p 0 m.leftBoundary t))
theorem advLagrangian_def {M : ℕ} (m : Mesh1D M) (T α : ℝ) (Q : Fin (M + 1) → (ℝ → ℝ) → ℝ)
    (jOmega jGamma r : ℝ → ℝ → ℝ) (a uIn : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (u p : Fin (M + 1) → ℝ → ℝ → ℝ) : advLagrangian m T α Q jOmega jGamma r a uIn f u p =
      advCostFunctional m T Q jOmega jGamma r a u +
        (∫ t in (0 : ℝ)..T, ∑ e : Fin (M + 1), Q e (fun x ↦
          (deriv (fun s ↦ u e x s) t + deriv (fun y ↦ a y * u e y t) x - f x t) * p e x t)) -
        (∫ t in (0 : ℝ)..T, advStrong1InteriorRHS (fun k ↦ a (m.nodes k)) α
          (fun e ↦ u e (m.elemLeft e) t) (fun e ↦ u e (m.elemRight e) t)
          (fun e ↦ p e (m.elemLeft e) t) (fun e ↦ p e (m.elemRight e) t)) -
        (∫ t in (0 : ℝ)..T, advStrong1LeftBCRHS (a m.leftBoundary) α (uIn t)
          (u 0 m.leftBoundary t) (p 0 m.leftBoundary t)) := rfl

/-- Time-continuity of the left trace `t ↦ v e (m.elemLeft e) t` of an `IsRectC1` field. -/
theorem traceL_continuousOn {M : ℕ} (m : Mesh1D M) {T : ℝ} {v : Fin (M + 1) → ℝ → ℝ → ℝ}
    (hv : ∀ e, IsRectC1 (m.elemLeft e) (m.elemRight e) T (v e)) (e : Fin (M + 1)) :
    ContinuousOn (fun t ↦ v e (m.elemLeft e) t) (Set.Icc 0 T) :=
  (hv e).1.comp (continuousOn_const.prodMk continuousOn_id)
    fun _ ht ↦ ⟨Set.left_mem_Icc.mpr (m.elemLeft_le_elemRight e), ht⟩

/-- Time-continuity of the right trace `t ↦ v e (m.elemRight e) t` of an `IsRectC1` field. -/
theorem traceR_continuousOn {M : ℕ} (m : Mesh1D M) {T : ℝ} {v : Fin (M + 1) → ℝ → ℝ → ℝ}
    (hv : ∀ e, IsRectC1 (m.elemLeft e) (m.elemRight e) T (v e)) (e : Fin (M + 1)) :
    ContinuousOn (fun t ↦ v e (m.elemRight e) t) (Set.Icc 0 T) :=
  (hv e).1.comp (continuousOn_const.prodMk continuousOn_id)
    fun _ ht ↦ ⟨Set.right_mem_Icc.mpr (m.elemLeft_le_elemRight e), ht⟩

/-- Interval integrability in time of `advStrong1InteriorRHS` for `IsRectC1` fields. -/
theorem strong1Int_ii {M : ℕ} (m : Mesh1D M) {T : ℝ} (hT : 0 ≤ T) (α : ℝ)
    (bNode : Fin (M + 2) → ℝ) {u v : Fin (M + 1) → ℝ → ℝ → ℝ}
    (hu : ∀ e, IsRectC1 (m.elemLeft e) (m.elemRight e) T (u e))
    (hv : ∀ e, IsRectC1 (m.elemLeft e) (m.elemRight e) T (v e)) :
    IntervalIntegrable (fun t ↦ advStrong1InteriorRHS bNode α
      (fun e ↦ u e (m.elemLeft e) t) (fun e ↦ u e (m.elemRight e) t)
      (fun e ↦ v e (m.elemLeft e) t) (fun e ↦ v e (m.elemRight e) t)) volume 0 T := by
  refine ContinuousOn.intervalIntegrable_of_Icc hT ?_; simp_rw [advStrong1InteriorRHS_eq_faceSum]
  refine continuousOn_finsetSum _ fun i _ ↦ ?_; simp only [jump1D_pos_one, mean1D_apply]
  have huL := traceR_continuousOn m hu i.castSucc; have huR := traceL_continuousOn m hu i.succ
  have hvL := traceR_continuousOn m hv i.castSucc; have hvR := traceL_continuousOn m hv i.succ
  simp only [Mesh1D.elemRight_castSucc_eq_interiorNode,
    Mesh1D.elemLeft_succ_eq_interiorNode] at huL huR hvL hvR
  exact (((((continuousOn_const.mul continuousOn_const).mul continuousOn_const).mul
    (huL.sub huR)).mul (hvL.sub hvR)).add
    ((continuousOn_const.mul (huL.sub huR)).mul ((hvL.add hvR).div_const 2)))

/-- Interval integrability in time of `advStrong1LeftBCRHS` for `IsRectC1` fields. -/
theorem strong1LeftBC_ii {M : ℕ} (m : Mesh1D M) {T : ℝ} (hT : 0 ≤ T) (b α : ℝ)
    {uIn : ℝ → ℝ} (huIn : ContinuousOn uIn (Set.Icc 0 T)) {u v : Fin (M + 1) → ℝ → ℝ → ℝ}
    (hu : ∀ e, IsRectC1 (m.elemLeft e) (m.elemRight e) T (u e))
    (hv : ∀ e, IsRectC1 (m.elemLeft e) (m.elemRight e) T (v e)) :
    IntervalIntegrable (fun t ↦ advStrong1LeftBCRHS b α (uIn t)
      (u 0 m.leftBoundary t) (v 0 m.leftBoundary t)) volume 0 T := by
  have h0 := traceL_continuousOn m hu 0; have hv0 := traceL_continuousOn m hv 0
  simp only [Mesh1D.elemLeft_zero] at h0 hv0
  exact ((((continuousOn_const.mul hv0).add (continuousOn_const.mul hv0)).const_mul _).mul
    (h0.sub huIn)).intervalIntegrable_of_Icc hT

private lemma advStrong1InteriorRHS_split_p {M : ℕ} (aNode : Fin (M + 2) → ℝ) (α ε : ℝ)
    (uL uR pL pR pTL pTR : Fin (M + 1) → ℝ) :
    advStrong1InteriorRHS aNode α uL uR (fun e ↦ pL e + ε * pTL e)
        (fun e ↦ pR e + ε * pTR e) =
      advStrong1InteriorRHS aNode α uL uR pL pR +
        ε * advStrong1InteriorRHS aNode α uL uR pTL pTR := by
  simp only [advStrong1InteriorRHS_eq_faceSum, jump1D_pos_one, mean1D_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma advStrong1InteriorRHS_split_u {M : ℕ} (aNode : Fin (M + 2) → ℝ) (α ε : ℝ)
    (uL uR uTL uTR pL pR : Fin (M + 1) → ℝ) :
    advStrong1InteriorRHS aNode α (fun e ↦ uL e + ε * uTL e) (fun e ↦ uR e + ε * uTR e) pL pR =
      advStrong1InteriorRHS aNode α uL uR pL pR +
        ε * advStrong1InteriorRHS aNode α uTL uTR pL pR := by
  simp only [advStrong1InteriorRHS_eq_faceSum, jump1D_pos_one, mean1D_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Linearity of `advStrong1InteriorRHS` in the advection speed `aNode`. -/
theorem advStrong1InteriorRHS_split_a {M : ℕ} (aNode aTildeNode : Fin (M + 2) → ℝ)
    (α ε : ℝ) (uL uR pL pR : Fin (M + 1) → ℝ) :
    advStrong1InteriorRHS (fun k ↦ aNode k + ε * aTildeNode k) α uL uR pL pR =
      advStrong1InteriorRHS aNode α uL uR pL pR +
        ε * advStrong1InteriorRHS aTildeNode α uL uR pL pR := by
  simp only [advStrong1InteriorRHS_eq_faceSum, jump1D_pos_one, mean1D_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- When `0 ≤ a` at all mesh nodes, `advLagrangian` equals the strong-form Lagrangian. -/
theorem advLagrangian_eq_advStrongRHS {M : ℕ} (m : Mesh1D M) {T : ℝ} (hT : 0 ≤ T) (α : ℝ)
    (Q : Fin (M + 1) → (ℝ → ℝ) → ℝ) (jOmega jGamma r : ℝ → ℝ → ℝ)
    {a : ℝ → ℝ} (ha_nonneg : ∀ k : Fin (M + 2), 0 ≤ a (m.nodes k))
    {uIn : ℝ → ℝ} (huIn : ContinuousOn uIn (Set.Icc 0 T)) (f : ℝ → ℝ → ℝ)
    {u p : Fin (M + 1) → ℝ → ℝ → ℝ}
    (hu : ∀ e : Fin (M + 1), IsRectC1 (m.elemLeft e) (m.elemRight e) T (u e))
    (hp : ∀ e : Fin (M + 1), IsRectC1 (m.elemLeft e) (m.elemRight e) T (p e)) :
    advLagrangian m T α Q jOmega jGamma r a uIn f u p =
      advCostFunctional m T Q jOmega jGamma r a u +
        (∫ t in (0 : ℝ)..T, ∑ e : Fin (M + 1), Q e (fun x ↦
          (deriv (fun s ↦ u e x s) t + deriv (fun y ↦ a y * u e y t) x - f x t) * p e x t)) -
        (∫ t in (0 : ℝ)..T, advStrongRHS (fun k ↦ a (m.nodes k)) α (uIn t)
          (fun e ↦ u e (m.elemLeft e) t) (fun e ↦ u e (m.elemRight e) t)
          (fun e ↦ p e (m.elemLeft e) t) (fun e ↦ p e (m.elemRight e) t)) := by
  have hRHS : ∀ t, advStrongRHS (fun k ↦ a (m.nodes k)) α (uIn t)
      (fun e ↦ u e (m.elemLeft e) t) (fun e ↦ u e (m.elemRight e) t)
      (fun e ↦ p e (m.elemLeft e) t) (fun e ↦ p e (m.elemRight e) t) =
      advStrong1InteriorRHS (fun k ↦ a (m.nodes k)) α (fun e ↦ u e (m.elemLeft e) t)
        (fun e ↦ u e (m.elemRight e) t) (fun e ↦ p e (m.elemLeft e) t)
        (fun e ↦ p e (m.elemRight e) t) + advStrong1LeftBCRHS (a m.leftBoundary) α (uIn t)
        (u 0 m.leftBoundary t) (p 0 m.leftBoundary t) := fun t ↦ by
    simpa only [advStrong1RHS_def, Mesh1D.leftBoundary_def, Mesh1D.elemLeft_zero] using
      (adv_strongRHS_eq_strong1RHS ha_nonneg α (uIn t) (fun e ↦ u e (m.elemLeft e) t)
        (fun e ↦ u e (m.elemRight e) t) (fun e ↦ p e (m.elemLeft e) t)
        (fun e ↦ p e (m.elemRight e) t)).1
  simp only [advLagrangian_def]
  simp_rw [hRHS, intervalIntegral.integral_add (strong1Int_ii m hT α _ hu hp)
    (strong1LeftBC_ii m hT (a m.leftBoundary) α huIn hu hp)]; ring

/-- Derivative of the affine map `ε ↦ c + ε * d` at `x`. -/
theorem hasDerivAt_const_add_mul (c d x : ℝ) : HasDerivAt (fun ε ↦ c + ε * d) d x := by
  have h := (hasDerivAt_const x c).add ((hasDerivAt_id x).mul_const d)
  convert h using 1 <;> (try funext ε) <;> simp

/-- Linearity of `∫ t in 0..T, ∑ e, Q e (fun x ↦ A e x t + ε * B e x t)` in `ε`. -/
theorem quad_time_sum_affine {M : ℕ} (m : Mesh1D M) {T : ℝ} (hT : 0 ≤ T)
    (Q : Fin (M + 1) → (ℝ → ℝ) → ℝ) [IsLinearQuad m Q] {A B : Fin (M + 1) → ℝ → ℝ → ℝ}
    (F : ℝ → Fin (M + 1) → ℝ → ℝ → ℝ)
    (hA : ∀ e, ContinuousOn (fun z : ℝ × ℝ ↦ A e z.1 z.2)
      (Set.Icc (m.elemLeft e) (m.elemRight e) ×ˢ Set.Icc 0 T))
    (hB : ∀ e, ContinuousOn (fun z : ℝ × ℝ ↦ B e z.1 z.2)
      (Set.Icc (m.elemLeft e) (m.elemRight e) ×ˢ Set.Icc 0 T))
    (hF : ∀ ε e, ContinuousOn (fun z : ℝ × ℝ ↦ F ε e z.1 z.2)
      (Set.Icc (m.elemLeft e) (m.elemRight e) ×ˢ Set.Icc 0 T))
    (hEq : ∀ ε e, ∀ x ∈ Set.Icc (m.elemLeft e) (m.elemRight e), ∀ t ∈ Set.Icc 0 T,
      F ε e x t = A e x t + ε * B e x t) (ε : ℝ) :
    (∫ t in (0 : ℝ)..T, ∑ e : Fin (M + 1), Q e (fun x ↦ F ε e x t)) =
      (∫ t in (0 : ℝ)..T, ∑ e : Fin (M + 1), Q e (fun x ↦ A e x t)) +
        ε * (∫ t in (0 : ℝ)..T, ∑ e : Fin (M + 1), Q e (fun x ↦ B e x t)) := by
  have hIntA : IntervalIntegrable (fun t ↦ ∑ e : Fin (M + 1), Q e (fun x ↦ A e x t))
      volume 0 T :=
    (continuousOn_finsetSum Finset.univ fun e _ ↦
      continuousOn_quad_time (m := m) (Q := Q) e (hA e)).intervalIntegrable_of_Icc hT
  have hIntB : IntervalIntegrable (fun t ↦ ∑ e : Fin (M + 1), Q e (fun x ↦ B e x t))
      volume 0 T :=
    (continuousOn_finsetSum Finset.univ fun e _ ↦
      continuousOn_quad_time (m := m) (Q := Q) e (hB e)).intervalIntegrable_of_Icc hT
  have hcongr : ∀ t ∈ Set.uIcc 0 T, (∑ e : Fin (M + 1), Q e (fun x ↦ F ε e x t)) =
      (∑ e : Fin (M + 1), Q e (fun x ↦ A e x t)) +
        ε * (∑ e : Fin (M + 1), Q e (fun x ↦ B e x t)) := fun t ht ↦ by
    rw [Set.uIcc_of_le hT] at ht
    have hsum : ∀ e, Q e (fun x ↦ F ε e x t) = Q e (fun x ↦ A e x t) + ε * Q e (fun x ↦ B e x t) :=
      fun e ↦ by
        have hAs := continuousOn_slice_x (hA e) ht; have hBs := continuousOn_slice_x (hB e) ht
        have hBs_s := hBs.const_mul ε
        rw [IsLinearQuad.congr (Q := Q) e (continuousOn_slice_x (hF ε e) ht)
            (g := fun x ↦ A e x t + ε * B e x t) (hAs.add hBs_s) (fun x hx ↦ hEq ε e x hx t ht),
          IsLinearQuad.map_add (Q := Q) e (fun x ↦ A e x t) (fun x ↦ ε * B e x t) hAs hBs_s,
          IsLinearQuad.map_smul (Q := Q) e ε (fun x ↦ B e x t) hBs]
    simp_rw [hsum, Finset.sum_add_distrib, Finset.mul_sum]
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_add hIntA (hIntB.const_mul ε), intervalIntegral.integral_const_mul]

/-- Left inflow boundary term in Eq. (20a) (line 1121). -/
@[expose] def advAdjWeakLeftBCRHS (aL α jGDL pLM uTLM : ℝ) : ℝ :=
  (-1) * ((aL * (2 - α) / 2) * pLM + jGDL) * uTLM
theorem advAdjWeakLeftBCRHS_def (aL α jGDL pLM uTLM : ℝ) :
    advAdjWeakLeftBCRHS aL α jGDL pLM uTLM = (-1) * ((aL * (2 - α) / 2) * pLM + jGDL) * uTLM := rfl

/-- Total RHS of the weak discrete adjoint Eq. (20a) (lines 1118--1121). -/
@[expose] def advAdjWeakRHS {M : ℕ} (aNode : Fin (M + 2) → ℝ) (α jGDL jGDR : ℝ)
    (pL pR uTL uTR : Fin (M + 1) → ℝ) : ℝ :=
  (∑ e : Fin (M + 1), (Fin.cases 0 (fun i ↦ (-1) * advAdjNumFlux (aNode i.succ.castSucc) α
        (pL i.succ) (pR i.castSucc) (-1) * uTL i.succ) e +
      Fin.lastCases (1 * advAdjNumFlux (aNode (Fin.last (M + 1))) α (pR (Fin.last M))
          (advAdjOutflowExt (aNode (Fin.last (M + 1))) α jGDR (pR (Fin.last M))) 1 *
          uTR (Fin.last M))
        (fun i ↦ 1 * advAdjNumFlux (aNode i.castSucc.succ) α
          (pR i.castSucc) (pL i.succ) 1 * uTR i.castSucc) e)) +
    advAdjWeakLeftBCRHS (aNode 0) α jGDL (pL 0) (uTL 0)
theorem advAdjWeakRHS_def {M : ℕ} (aNode : Fin (M + 2) → ℝ) (α jGDL jGDR : ℝ)
    (pL pR uTL uTR : Fin (M + 1) → ℝ) : advAdjWeakRHS aNode α jGDL jGDR pL pR uTL uTR =
      (∑ e : Fin (M + 1), (Fin.cases 0 (fun i ↦ (-1) * advAdjNumFlux (aNode i.succ.castSucc) α
            (pL i.succ) (pR i.castSucc) (-1) * uTL i.succ) e +
          Fin.lastCases (1 * advAdjNumFlux (aNode (Fin.last (M + 1))) α (pR (Fin.last M))
              (advAdjOutflowExt (aNode (Fin.last (M + 1))) α jGDR (pR (Fin.last M))) 1 *
              uTR (Fin.last M))
            (fun i ↦ 1 * advAdjNumFlux (aNode i.castSucc.succ) α
              (pR i.castSucc) (pL i.succ) 1 * uTR i.castSucc) e)) +
        advAdjWeakLeftBCRHS (aNode 0) α jGDL (pL 0) (uTL 0) := rfl

/-- Left inflow boundary term in Eq. (21) (line 1147). -/
@[expose] def advAdjStrongLeftBCRHS (aL α jGDL pLM uTLM : ℝ) : ℝ :=
  (-1) * (-(aL * α / 2) * pLM + jGDL) * uTLM
theorem advAdjStrongLeftBCRHS_def (aL α jGDL pLM uTLM : ℝ) :
    advAdjStrongLeftBCRHS aL α jGDL pLM uTLM = (-1) * (-(aL * α / 2) * pLM + jGDL) * uTLM := rfl

/-- Total RHS of the strong discrete adjoint Eq. (21) (lines 1145--1147). -/
@[expose] def advAdjStrongRHS {M : ℕ} (aNode : Fin (M + 2) → ℝ) (α jGDL jGDR : ℝ)
    (pL pR uTL uTR : Fin (M + 1) → ℝ) : ℝ :=
  -(∑ e : Fin (M + 1), (Fin.cases 0 (fun i ↦ (-1) * (aNode i.succ.castSucc * pL i.succ -
        advAdjNumFlux (aNode i.succ.castSucc) α (pL i.succ) (pR i.castSucc) (-1)) *
        uTL i.succ) e +
      Fin.lastCases (1 * (aNode (Fin.last (M + 1)) * pR (Fin.last M) -
          advAdjNumFlux (aNode (Fin.last (M + 1))) α (pR (Fin.last M))
            (advAdjOutflowExt (aNode (Fin.last (M + 1))) α jGDR (pR (Fin.last M))) 1) *
          uTR (Fin.last M))
        (fun i ↦ 1 * (aNode i.castSucc.succ * pR i.castSucc -
          advAdjNumFlux (aNode i.castSucc.succ) α (pR i.castSucc) (pL i.succ) 1) *
          uTR i.castSucc) e)) +
    advAdjStrongLeftBCRHS (aNode 0) α jGDL (pL 0) (uTL 0)
theorem advAdjStrongRHS_def {M : ℕ} (aNode : Fin (M + 2) → ℝ) (α jGDL jGDR : ℝ)
    (pL pR uTL uTR : Fin (M + 1) → ℝ) : advAdjStrongRHS aNode α jGDL jGDR pL pR uTL uTR =
      -(∑ e : Fin (M + 1), (Fin.cases 0 (fun i ↦ (-1) * (aNode i.succ.castSucc * pL i.succ -
            advAdjNumFlux (aNode i.succ.castSucc) α (pL i.succ) (pR i.castSucc) (-1)) *
            uTL i.succ) e +
          Fin.lastCases (1 * (aNode (Fin.last (M + 1)) * pR (Fin.last M) -
              advAdjNumFlux (aNode (Fin.last (M + 1))) α (pR (Fin.last M))
                (advAdjOutflowExt (aNode (Fin.last (M + 1))) α jGDR (pR (Fin.last M))) 1) *
              uTR (Fin.last M))
            (fun i ↦ 1 * (aNode i.castSucc.succ * pR i.castSucc -
              advAdjNumFlux (aNode i.castSucc.succ) α (pR i.castSucc) (pL i.succ) 1) *
              uTR i.castSucc) e)) +
        advAdjStrongLeftBCRHS (aNode 0) α jGDL (pL 0) (uTL 0) := rfl

/-- Exact variation of `advLagrangian` with respect to `p_h` recovers Eq. (18). -/
theorem adv_lagrangian_var_p {M : ℕ} (m : Mesh1D M) {T : ℝ} (hT : 0 ≤ T) (α : ℝ)
    (Q : Fin (M + 1) → (ℝ → ℝ) → ℝ) [IsLinearQuad m Q] (jOmega jGamma r : ℝ → ℝ → ℝ)
    {a uIn : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {u p pTilde : Fin (M + 1) → ℝ → ℝ → ℝ}
    (ha : ∀ e : Fin (M + 1), IsElemC1 (m.elemLeft e) (m.elemRight e) a)
    (hu : ∀ e : Fin (M + 1), IsRectC1 (m.elemLeft e) (m.elemRight e) T (u e))
    (hp : ∀ e : Fin (M + 1), IsRectC1 (m.elemLeft e) (m.elemRight e) T (p e))
    (hpTilde : ∀ e : Fin (M + 1), IsRectC1 (m.elemLeft e) (m.elemRight e) T (pTilde e))
    (hf : ∀ e : Fin (M + 1), ContinuousOn (fun z : ℝ × ℝ ↦ f z.1 z.2)
      (Set.Icc (m.elemLeft e) (m.elemRight e) ×ˢ Set.Icc 0 T))
    (huIn : ContinuousOn uIn (Set.Icc 0 T)) :
    HasDerivAt (fun ε ↦ advLagrangian m T α Q jOmega jGamma r a uIn f u
        (fun e x t ↦ p e x t + ε * pTilde e x t))
      ((∫ t in (0 : ℝ)..T, ∑ e : Fin (M + 1), Q e (fun x ↦
          (deriv (fun s ↦ u e x s) t + deriv (fun y ↦ a y * u e y t) x - f x t) * pTilde e x t)) -
        (∫ t in (0 : ℝ)..T, advStrong1RHS (fun k ↦ a (m.nodes k)) α (uIn t)
          (fun e ↦ u e (m.elemLeft e) t) (fun e ↦ u e (m.elemRight e) t)
          (fun e ↦ pTilde e (m.elemLeft e) t) (fun e ↦ pTilde e (m.elemRight e) t))) 0 := by
  have hres : ∀ e, ContinuousOn (fun z : ℝ × ℝ ↦
      deriv (fun s ↦ u e z.1 s) z.2 + deriv (fun y ↦ a y * u e y z.2) z.1 - f z.1 z.2)
      (Set.Icc (m.elemLeft e) (m.elemRight e) ×ˢ Set.Icc 0 T) := fun e ↦
    ((hu e).2.2.1.add (isRectC1_flux (ha e) (hu e)).2.2.2).sub (hf e)
  have hvol := quad_time_sum_affine m hT Q
    (A := fun e x t ↦ (deriv (fun s ↦ u e x s) t + deriv (fun y ↦ a y * u e y t) x - f x t) *
      p e x t)
    (B := fun e x t ↦ (deriv (fun s ↦ u e x s) t + deriv (fun y ↦ a y * u e y t) x - f x t) *
      pTilde e x t)
    (fun ε e x t ↦ (deriv (fun s ↦ u e x s) t + deriv (fun y ↦ a y * u e y t) x - f x t) *
      (p e x t + ε * pTilde e x t))
    (fun e ↦ (hres e).mul (hp e).1) (fun e ↦ (hres e).mul (hpTilde e).1)
    (fun ε e ↦ (hres e).mul ((hp e).1.add ((hpTilde e).1.const_mul ε)))
    (fun _ _ _ _ _ _ ↦ by ring)
  have h_eq : (fun ε ↦ advLagrangian m T α Q jOmega jGamma r a uIn f u
      (fun e x t ↦ p e x t + ε * pTilde e x t)) =
      (fun ε ↦ advLagrangian m T α Q jOmega jGamma r a uIn f u p +
        ε * ((∫ t in (0 : ℝ)..T, ∑ e : Fin (M + 1), Q e (fun x ↦
            (deriv (fun s ↦ u e x s) t + deriv (fun y ↦ a y * u e y t) x - f x t) *
              pTilde e x t)) -
          (∫ t in (0 : ℝ)..T, advStrong1RHS (fun k ↦ a (m.nodes k)) α (uIn t)
            (fun e ↦ u e (m.elemLeft e) t) (fun e ↦ u e (m.elemRight e) t)
            (fun e ↦ pTilde e (m.elemLeft e) t) (fun e ↦ pTilde e (m.elemRight e) t)))) := by
    have hL_p : IntervalIntegrable (fun t ↦ advStrong1LeftBCRHS (a (m.nodes 0)) α (uIn t)
        (u 0 (m.nodes 0) t) (p 0 (m.nodes 0) t)) volume 0 T := by
      simpa only [Mesh1D.leftBoundary_def] using
        strong1LeftBC_ii m hT (a m.leftBoundary) α huIn hu hp
    have hL_pT : IntervalIntegrable (fun t ↦ advStrong1LeftBCRHS (a (m.nodes 0)) α (uIn t)
        (u 0 (m.nodes 0) t) (pTilde 0 (m.nodes 0) t)) volume 0 T := by
      simpa only [Mesh1D.leftBoundary_def] using
        strong1LeftBC_ii m hT (a m.leftBoundary) α huIn hu hpTilde
    ext ε
    simp only [advLagrangian_def, advStrong1RHS_def, Mesh1D.leftBoundary_def,
      Mesh1D.elemLeft_zero]
    simp_rw [advStrong1InteriorRHS_split_p, show ∀ t, advStrong1LeftBCRHS (a (m.nodes 0)) α
        (uIn t) (u 0 (m.nodes 0) t) (p 0 (m.nodes 0) t + ε * pTilde 0 (m.nodes 0) t) =
        advStrong1LeftBCRHS (a (m.nodes 0)) α (uIn t) (u 0 (m.nodes 0) t) (p 0 (m.nodes 0) t) +
        ε * advStrong1LeftBCRHS (a (m.nodes 0)) α (uIn t) (u 0 (m.nodes 0) t)
          (pTilde 0 (m.nodes 0) t) from fun t ↦ by simp only [advStrong1LeftBCRHS_def]; ring]
    rw [hvol ε, intervalIntegral.integral_add (strong1Int_ii m hT α _ hu hp)
        ((strong1Int_ii m hT α _ hu hpTilde).const_mul ε), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hL_p (hL_pT.const_mul ε), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (strong1Int_ii m hT α _ hu hpTilde) hL_pT]; ring
  rw [h_eq]; exact hasDerivAt_const_add_mul _ _ 0

/-- Derivative of a linear combination `y ↦ f y + ε * g y` at `x`. -/
theorem deriv_add_smul {f g : ℝ → ℝ} {ε x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    deriv (fun y ↦ f y + ε * g y) x = deriv f x + ε * deriv g x :=
  (hf.hasDerivAt.add (hg.hasDerivAt.const_mul ε)).deriv

private lemma isRectC1_add_smul {xL xR T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : IsRectC1 xL xR T u) (hv : IsRectC1 xL xR T v) (ε : ℝ) :
    IsRectC1 xL xR T (fun x t ↦ u x t + ε * v x t) :=
  ⟨hu.1.add (hv.1.const_mul ε), fun x hx t ht ↦
    ⟨(hu.2.1 x hx t ht).1.add ((hv.2.1 x hx t ht).1.const_mul ε),
      (hu.2.1 x hx t ht).2.add ((hv.2.1 x hx t ht).2.const_mul ε)⟩,
    (hu.2.2.1.add (hv.2.2.1.const_mul ε)).congr fun z hz ↦
      deriv_add_smul (hu.2.1 z.1 hz.1 z.2 hz.2).1 (hv.2.1 z.1 hz.1 z.2 hz.2).1,
    (hu.2.2.2.add (hv.2.2.2.const_mul ε)).congr fun z hz ↦
      deriv_add_smul (hu.2.1 z.1 hz.1 z.2 hz.2).2 (hv.2.1 z.1 hz.1 z.2 hz.2).2⟩

private lemma quad_time_sum_add {M : ℕ} (m : Mesh1D M) {T : ℝ} (hT : 0 ≤ T)
    (Q : Fin (M + 1) → (ℝ → ℝ) → ℝ) [IsLinearQuad m Q] (A B : Fin (M + 1) → ℝ → ℝ → ℝ)
    (hA : ∀ e, ContinuousOn (fun z : ℝ × ℝ ↦ A e z.1 z.2)
      (Set.Icc (m.elemLeft e) (m.elemRight e) ×ˢ Set.Icc 0 T))
    (hB : ∀ e, ContinuousOn (fun z : ℝ × ℝ ↦ B e z.1 z.2)
      (Set.Icc (m.elemLeft e) (m.elemRight e) ×ˢ Set.Icc 0 T)) :
    (∫ t in (0 : ℝ)..T, ∑ e : Fin (M + 1), Q e (fun x ↦ A e x t + B e x t)) =
      (∑ e : Fin (M + 1), ∫ t in (0 : ℝ)..T, Q e (fun x ↦ A e x t)) +
        (∑ e : Fin (M + 1), ∫ t in (0 : ℝ)..T, Q e (fun x ↦ B e x t)) := by
  have hiA : ∀ e, IntervalIntegrable (fun t ↦ Q e (fun x ↦ A e x t)) volume 0 T := fun e ↦
    (continuousOn_quad_time (m := m) (Q := Q) e (hA e)).intervalIntegrable_of_Icc hT
  have hiB : ∀ e, IntervalIntegrable (fun t ↦ Q e (fun x ↦ B e x t)) volume 0 T := fun e ↦
    (continuousOn_quad_time (m := m) (Q := Q) e (hB e)).intervalIntegrable_of_Icc hT
  rw [intervalIntegral.integral_congr fun t ht ↦ Finset.sum_congr rfl fun e _ ↦
      IsLinearQuad.map_add (Q := Q) e _ _ (continuousOn_slice_x (F := A e) (hA e)
        (Set.uIcc_of_le hT ▸ ht)) (continuousOn_slice_x (F := B e) (hB e)
        (Set.uIcc_of_le hT ▸ ht)),
    intervalIntegral.integral_finsetSum fun e _ ↦ (hiA e).add (hiB e)]
  simp_rw [intervalIntegral.integral_add (hiA _) (hiB _), Finset.sum_add_distrib]

private lemma hasDerivAt_jGamma_term {T : ℝ} (hT : 0 ≤ T) {j j' : ℝ → ℝ} {v vt : ℝ → ℝ}
    (hj : Continuous j) (hj' : Continuous j') (hderiv : ∀ y, HasDerivAt j (j' y) y)
    (hv : ContinuousOn v (Set.Icc 0 T)) (hvt : ContinuousOn vt (Set.Icc 0 T)) :
    HasDerivAt (fun ε ↦ ∫ t in (0 : ℝ)..T, j (v t + ε * vt t))
      (∫ t in (0 : ℝ)..T, j' (v t) * vt t) 0 := by
  have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ v p.1 + p.2 * vt p.1)
      (Set.Icc 0 T ×ˢ Set.Icc (-1 : ℝ) 1) :=
    (hv.comp continuousOn_fst fun z (hz : z ∈ Set.Icc 0 T ×ˢ Set.Icc (-1 : ℝ) 1) ↦ hz.1).add
      (continuousOn_snd.mul (hvt.comp continuousOn_fst
        fun z (hz : z ∈ Set.Icc 0 T ×ˢ Set.Icc (-1 : ℝ) 1) ↦ hz.1))
  simpa only [zero_mul, add_zero, Function.comp_def] using hasDerivAt_integral_time_param hT
    (hj.comp_continuousOn h1) ((hj'.comp_continuousOn h1).mul (hvt.comp continuousOn_fst
      fun z (hz : z ∈ Set.Icc 0 T ×ˢ Set.Icc (-1 : ℝ) 1) ↦ hz.1))
    fun t _ r _ ↦ (hderiv _).comp r (hasDerivAt_const_add_mul _ _ r)

private lemma hasDerivAt_jOmega_term {M : ℕ} (m : Mesh1D M) {T : ℝ} (hT : 0 ≤ T)
    (Q : Fin (M + 1) → (ℝ → ℝ) → ℝ) [IsLinearQuad m Q] {jOmega jOmega' : ℝ → ℝ → ℝ}
    (hjO_c : ContinuousOn (fun z : ℝ × ℝ ↦ jOmega z.1 z.2)
      (Set.Icc m.leftBoundary m.rightBoundary ×ˢ Set.univ))
    (hjO'_c : ContinuousOn (fun z : ℝ × ℝ ↦ jOmega' z.1 z.2)
      (Set.Icc m.leftBoundary m.rightBoundary ×ˢ Set.univ))
    (hjO_d : ∀ x ∈ Set.Icc m.leftBoundary m.rightBoundary, ∀ y : ℝ,
      HasDerivAt (jOmega x) (jOmega' x y) y) {u uTilde : Fin (M + 1) → ℝ → ℝ → ℝ}
    (hu : ∀ e, IsRectC1 (m.elemLeft e) (m.elemRight e) T (u e))
    (huTilde : ∀ e, IsRectC1 (m.elemLeft e) (m.elemRight e) T (uTilde e)) :
    HasDerivAt (fun ε ↦ ∫ t in (0 : ℝ)..T, ∑ e : Fin (M + 1),
        Q e (fun x ↦ jOmega x (u e x t + ε * uTilde e x t)))
      (∫ t in (0 : ℝ)..T, ∑ e : Fin (M + 1), Q e (fun x ↦ jOmega' x (u e x t) * uTilde e x t))
      0 := by
  have hsum_fn : ∀ ε : ℝ, (∫ t in (0 : ℝ)..T, ∑ e : Fin (M + 1),
      Q e (fun x ↦ jOmega x (u e x t + ε * uTilde e x t))) = ∑ e : Fin (M + 1),
      ∫ t in (0 : ℝ)..T, Q e (fun x ↦ jOmega x (u e x t + ε * uTilde e x t)) := fun ε ↦
    intervalIntegral.integral_finsetSum fun e _ ↦ (continuousOn_quad_time (m := m) (Q := Q) e
      (hjO_c.comp (f := fun z : ℝ × ℝ ↦ (z.1, u e z.1 z.2 + ε * uTilde e z.1 z.2))
        (continuousOn_fst.prodMk (isRectC1_add_smul (hu e) (huTilde e) ε).1)
        fun z hz ↦ ⟨m.elem_subset_domain e hz.1, Set.mem_univ _⟩)).intervalIntegrable_of_Icc hT
  have hsum_d : (∫ t in (0 : ℝ)..T, ∑ e : Fin (M + 1),
      Q e (fun x ↦ jOmega' x (u e x t) * uTilde e x t)) = ∑ e : Fin (M + 1),
      ∫ t in (0 : ℝ)..T, Q e (fun x ↦ jOmega' x (u e x t) * uTilde e x t) :=
    intervalIntegral.integral_finsetSum fun e _ ↦ (continuousOn_quad_time (m := m) (Q := Q) e
      ((hjO'_c.comp (continuousOn_fst.prodMk (hu e).1) fun z hz ↦
        ⟨m.elem_subset_domain e hz.1, Set.mem_univ _⟩).mul (huTilde e).1)).intervalIntegrable_of_Icc
      hT
  rw [funext hsum_fn, hsum_d]; refine HasDerivAt.fun_sum fun e _ ↦ ?_
  have hZ : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ u e p.1.1 p.1.2 + p.2 * uTilde e p.1.1 p.1.2)
      ((Set.Icc (m.elemLeft e) (m.elemRight e) ×ˢ Set.Icc 0 T) ×ˢ Set.Icc (-1 : ℝ) 1) :=
    ((hu e).1.comp continuousOn_fst (fun z (hz : z ∈ (Set.Icc (m.elemLeft e) (m.elemRight e) ×ˢ
      Set.Icc 0 T) ×ˢ Set.Icc (-1 : ℝ) 1) ↦ hz.1)).add (continuousOn_snd.mul
      ((huTilde e).1.comp continuousOn_fst (fun z (hz : z ∈ (Set.Icc (m.elemLeft e)
        (m.elemRight e) ×ˢ Set.Icc 0 T) ×ˢ Set.Icc (-1 : ℝ) 1) ↦ hz.1)))
  convert hasDerivAt_integral_quad_param (m := m) (Q := Q) e hT
    (hjO_c.comp ((continuousOn_fst.fst).prodMk hZ) fun z (hz : z ∈ (Set.Icc (m.elemLeft e)
      (m.elemRight e) ×ˢ Set.Icc 0 T) ×ˢ Set.Icc (-1 : ℝ) 1) ↦
        ⟨m.elem_subset_domain e hz.1.1, Set.mem_univ _⟩)
    ((hjO'_c.comp ((continuousOn_fst.fst).prodMk hZ) fun z (hz : z ∈ (Set.Icc (m.elemLeft e)
      (m.elemRight e) ×ˢ Set.Icc 0 T) ×ˢ Set.Icc (-1 : ℝ) 1) ↦
        ⟨m.elem_subset_domain e hz.1.1, Set.mem_univ _⟩).mul ((huTilde e).1.comp continuousOn_fst
      (fun z (hz : z ∈ (Set.Icc (m.elemLeft e) (m.elemRight e) ×ˢ Set.Icc 0 T) ×ˢ
        Set.Icc (-1 : ℝ) 1) ↦ hz.1)))
    fun x hx t _ r _ ↦ by
      simpa [Function.comp_def] using (hjO_d x (m.elem_subset_domain e hx)
        (u e x t + r * uTilde e x t)).comp r (hasDerivAt_const_add_mul (u e x t) (uTilde e x t) r)
    using 2
  simp

private lemma isRectC1_mul {xL xR T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : IsRectC1 xL xR T u) (hv : IsRectC1 xL xR T v) :
    IsRectC1 xL xR T (fun x t ↦ u x t * v x t) :=
  ⟨hu.1.mul hv.1, fun x hx t ht ↦ ⟨(hu.2.1 x hx t ht).1.mul (hv.2.1 x hx t ht).1,
      (hu.2.1 x hx t ht).2.mul (hv.2.1 x hx t ht).2⟩,
    ((hu.2.2.1.mul hv.1).add (hu.1.mul hv.2.2.1)).congr fun z hz ↦
      deriv_mul (hu.2.1 z.1 hz.1 z.2 hz.2).1 (hv.2.1 z.1 hz.1 z.2 hz.2).1,
    ((hu.2.2.2.mul hv.1).add (hu.1.mul hv.2.2.2)).congr fun z hz ↦
      deriv_mul (hu.2.1 z.1 hz.1 z.2 hz.2).2 (hv.2.1 z.1 hz.1 z.2 hz.2).2⟩

private lemma quad_time_ibp {M : ℕ} {m : Mesh1D M} {Q : Fin (M + 1) → (ℝ → ℝ) → ℝ}
    [IsLinearQuad m Q] (e : Fin (M + 1)) {T : ℝ} (hT : 0 ≤ T) {u p : ℝ → ℝ → ℝ}
    (hu : IsRectC1 (m.elemLeft e) (m.elemRight e) T u)
    (hp : IsRectC1 (m.elemLeft e) (m.elemRight e) T p) :
    ∫ t in (0 : ℝ)..T, Q e (fun x ↦ deriv (fun s ↦ u x s) t * p x t) =
      Q e (fun x ↦ u x T * p x T) - Q e (fun x ↦ u x 0 * p x 0) -
        ∫ t in (0 : ℝ)..T, Q e (fun x ↦ u x t * deriv (fun s ↦ p x s) t) := by
  have hup := isRectC1_mul hu hp
  have hDt : ContinuousOn (fun z : ℝ × ℝ ↦ deriv (fun r ↦ u z.1 r) z.2 * p z.1 z.2 +
      u z.1 z.2 * deriv (fun r ↦ p z.1 r) z.2)
      (Set.Icc (m.elemLeft e) (m.elemRight e) ×ˢ Set.Icc 0 T) :=
    (hu.2.2.1.mul hp.1).add (hu.1.mul hp.2.2.1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
    (continuousOn_quad_time (m := m) (Q := Q) e hup.1)
    (fun t ht ↦ hasDerivAt_quad_time e ht hup.1 hDt fun x hx s hs ↦
      (hu.2.1 x hx s hs).1.hasDerivAt.mul (hp.2.1 x hx s hs).1.hasDerivAt)
    ((continuousOn_quad_time (m := m) (Q := Q) e hDt).intervalIntegrable_of_Icc hT)
  rw [intervalIntegral.integral_congr fun t ht ↦ IsLinearQuad.map_add (Q := Q) e _ _
      (continuousOn_slice_x (F := fun x t ↦ deriv (fun r ↦ u x r) t * p x t)
        (hu.2.2.1.mul hp.1) (Set.uIcc_of_le hT ▸ ht))
      (continuousOn_slice_x (F := fun x t ↦ u x t * deriv (fun r ↦ p x r) t)
        (hu.1.mul hp.2.2.1) (Set.uIcc_of_le hT ▸ ht)),
    intervalIntegral.integral_add
      ((continuousOn_quad_time e (hu.2.2.1.mul hp.1)).intervalIntegrable_of_Icc hT)
      ((continuousOn_quad_time e (hu.1.mul hp.2.2.1)).intervalIntegrable_of_Icc hT)] at hftc
  dsimp only [Pi.mul_apply] at hftc; linarith

private lemma quad_time_ibp_sum {M : ℕ} (m : Mesh1D M) {T : ℝ} (hT : 0 ≤ T)
    (Q : Fin (M + 1) → (ℝ → ℝ) → ℝ) [IsLinearQuad m Q] {a : ℝ → ℝ}
    {uTilde p : Fin (M + 1) → ℝ → ℝ → ℝ} (ha : ∀ e, IsElemC1 (m.elemLeft e) (m.elemRight e) a)
    (huT : ∀ e, IsRectC1 (m.elemLeft e) (m.elemRight e) T (uTilde e))
    (huT0 : ∀ e, ∀ x ∈ Set.Icc (m.elemLeft e) (m.elemRight e), uTilde e x 0 = 0)
    (hp : ∀ e, IsRectC1 (m.elemLeft e) (m.elemRight e) T (p e)) :
    (∫ t in (0 : ℝ)..T, ∑ e : Fin (M + 1), Q e (fun x ↦
        (deriv (fun s ↦ uTilde e x s) t + deriv (fun y ↦ a y * uTilde e y t) x) * p e x t)) =
      (∑ e : Fin (M + 1), Q e (fun x ↦ p e x T * uTilde e x T)) +
      (∫ t in (0 : ℝ)..T, ∑ e : Fin (M + 1), Q e (fun x ↦
        (-deriv (fun s ↦ p e x s) t) * uTilde e x t +
          deriv (fun y ↦ a y * uTilde e y t) x * p e x t)) := by
  have hflux := fun e ↦ isRectC1_flux (ha e) (huT e)
  have hs1 : (∫ t in (0 : ℝ)..T, ∑ e : Fin (M + 1), Q e (fun x ↦
      (deriv (fun s ↦ uTilde e x s) t + deriv (fun y ↦ a y * uTilde e y t) x) * p e x t)) =
      (∑ e : Fin (M + 1), ∫ t in (0 : ℝ)..T, Q e (fun x ↦
        deriv (fun s ↦ uTilde e x s) t * p e x t)) +
      (∑ e : Fin (M + 1), ∫ t in (0 : ℝ)..T, Q e (fun x ↦
        deriv (fun y ↦ a y * uTilde e y t) x * p e x t)) := by
    have hc : ∀ t e, Q e (fun x ↦ (deriv (fun s ↦ uTilde e x s) t +
        deriv (fun y ↦ a y * uTilde e y t) x) * p e x t) = Q e (fun x ↦
        deriv (fun s ↦ uTilde e x s) t * p e x t +
          deriv (fun y ↦ a y * uTilde e y t) x * p e x t) :=
      fun _ _ ↦ congrArg (Q _) (funext fun _ ↦ by ring)
    simp_rw [hc]; exact quad_time_sum_add m hT Q _ _ (fun e ↦ (huT e).2.2.1.mul (hp e).1)
      (fun e ↦ (hflux e).2.2.2.mul (hp e).1)
  have hs2 : (∫ t in (0 : ℝ)..T, ∑ e : Fin (M + 1), Q e (fun x ↦
      (-deriv (fun s ↦ p e x s) t) * uTilde e x t +
        deriv (fun y ↦ a y * uTilde e y t) x * p e x t)) =
      (∑ e : Fin (M + 1), ∫ t in (0 : ℝ)..T, Q e (fun x ↦
        -(uTilde e x t * deriv (fun s ↦ p e x s) t))) +
      (∑ e : Fin (M + 1), ∫ t in (0 : ℝ)..T, Q e (fun x ↦
        deriv (fun y ↦ a y * uTilde e y t) x * p e x t)) := by
    have hc : ∀ t e, Q e (fun x ↦ (-deriv (fun s ↦ p e x s) t) * uTilde e x t +
        deriv (fun y ↦ a y * uTilde e y t) x * p e x t) = Q e (fun x ↦
        -(uTilde e x t * deriv (fun s ↦ p e x s) t) +
          deriv (fun y ↦ a y * uTilde e y t) x * p e x t) :=
      fun _ _ ↦ congrArg (Q _) (funext fun _ ↦ by ring)
    simp_rw [hc]; exact quad_time_sum_add m hT Q _ _ (fun e ↦ ((huT e).1.mul (hp e).2.2.1).neg)
      (fun e ↦ (hflux e).2.2.2.mul (hp e).1)
  have hneg : (∑ e : Fin (M + 1), ∫ t in (0 : ℝ)..T, Q e (fun x ↦
      -(uTilde e x t * deriv (fun s ↦ p e x s) t))) = -(∑ e : Fin (M + 1), ∫ t in (0 : ℝ)..T,
        Q e (fun x ↦ uTilde e x t * deriv (fun s ↦ p e x s) t)) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun e _ ↦ by
      rw [intervalIntegral.integral_congr fun t ht ↦ IsLinearQuad.map_neg (Q := Q) e
          (continuousOn_slice_x (F := fun x t ↦ uTilde e x t * deriv (fun s ↦ p e x s) t)
            ((huT e).1.mul (hp e).2.2.1) (Set.uIcc_of_le hT ▸ ht)),
        intervalIntegral.integral_neg]
  have hibp_sum : (∑ e : Fin (M + 1), ∫ t in (0 : ℝ)..T, Q e (fun x ↦
      deriv (fun s ↦ uTilde e x s) t * p e x t)) = (∑ e : Fin (M + 1), Q e (fun x ↦
      p e x T * uTilde e x T)) - (∑ e : Fin (M + 1), ∫ t in (0 : ℝ)..T, Q e (fun x ↦
        uTilde e x t * deriv (fun s ↦ p e x s) t)) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [quad_time_ibp (m := m) (Q := Q) e hT (huT e) (hp e), IsLinearQuad.congr (m := m) (Q := Q)
        e (continuousOn_slice_x (F := fun x t ↦ uTilde e x t * p e x t) ((huT e).1.mul (hp e).1)
          (Set.left_mem_Icc.mpr hT)) (continuousOn_const (c := (0 : ℝ)))
        (fun x hx ↦ by simp [huT0 e x hx]), IsLinearQuad.map_zero (m := m) (Q := Q) e,
      IsLinearQuad.congr (m := m) (Q := Q) e (continuousOn_slice_x
          (F := fun x t ↦ uTilde e x t * p e x t) ((huT e).1.mul (hp e).1)
          (Set.right_mem_Icc.mpr hT))
        (continuousOn_slice_x (F := fun x t ↦ p e x t * uTilde e x t)
          ((hp e).1.mul (huT e).1) (Set.right_mem_Icc.mpr hT)) (fun _ _ ↦ by ring), sub_zero]
  rw [hs1, hs2, hneg, hibp_sum]; ring

private lemma advAdjWeakRHS_split_t {M : ℕ} (m : Mesh1D M) (α : ℝ) {a : ℝ → ℝ}
    (haR : a m.rightBoundary ≠ 0) (hα : α ≠ 2) (jGL jGR : ℝ) (pL pR uTL uTR : Fin (M + 1) → ℝ) :
    advAdjWeakRHS (fun k ↦ a (m.nodes k)) α jGL jGR pL pR uTL uTR =
      advStrong1InteriorRHS (fun k ↦ a (m.nodes k)) α uTL uTR pL pR -
        (jGL * uTL 0 + jGR * uTR (Fin.last M)) +
        (-(a m.leftBoundary * (2 - α) / 2) * pL 0 * uTL 0) := by
  simp only [advAdjWeakRHS_def, advAdjWeakLeftBCRHS_def, advStrong1InteriorRHS_def,
    Finset.sum_add_distrib]
  have hL : (∑ e : Fin (M + 1), Fin.lastCases (motive := fun _ ↦ ℝ)
      (1 * advAdjNumFlux (a (m.nodes (Fin.last (M + 1)))) α (pR (Fin.last M))
        (advAdjOutflowExt (a (m.nodes (Fin.last (M + 1)))) α jGR (pR (Fin.last M))) 1 *
        uTR (Fin.last M))
      (fun i ↦ 1 * advAdjNumFlux (a (m.nodes i.castSucc.succ)) α (pR i.castSucc) (pL i.succ) 1 *
        uTR i.castSucc) e) =
      (∑ e : Fin (M + 1), Fin.lastCases (motive := fun _ ↦ ℝ) 0
        (fun i ↦ 1 * advAdjNumFlux (a (m.nodes i.castSucc.succ)) α (pR i.castSucc) (pL i.succ) 1 *
          uTR i.castSucc) e) - jGR * uTR (Fin.last M) := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc, add_zero]
    rw [advAdjNumFlux_outflowBC (by simpa [Mesh1D.rightBoundary_def] using haR) hα]; ring
  rw [hL]; simp only [Mesh1D.leftBoundary_def]; ring

/-- Exact variation of `advLagrangian` with respect to `u_h` in direction `ũ_h` satisfying
`ũ_h(·, 0) = 0` (lines 1096--1138): yields the terminal term `p_h(·, T)` plus the weak-form
discrete adjoint Eq. (20a) for any linear quadrature `Q`
(Remark 2). -/
theorem adv_lagrangian_var_u {M : ℕ} (m : Mesh1D M) {T : ℝ} (hT : 0 ≤ T) (α : ℝ)
    (Q : Fin (M + 1) → (ℝ → ℝ) → ℝ) [IsLinearQuad m Q]
    {jOmega jOmega' jGamma jGamma' r : ℝ → ℝ → ℝ}
    (hjO_cont : ContinuousOn (fun z : ℝ × ℝ ↦ jOmega z.1 z.2)
      (Set.Icc m.leftBoundary m.rightBoundary ×ˢ Set.univ))
    (hjO'_cont : ContinuousOn (fun z : ℝ × ℝ ↦ jOmega' z.1 z.2)
      (Set.Icc m.leftBoundary m.rightBoundary ×ˢ Set.univ))
    (hjO_deriv : ∀ x ∈ Set.Icc m.leftBoundary m.rightBoundary, ∀ y : ℝ,
      HasDerivAt (jOmega x) (jOmega' x y) y)
    (hjG_L_cont : Continuous (jGamma m.leftBoundary))
    (hjG_L'_cont : Continuous (jGamma' m.leftBoundary))
    (hjG_L_deriv : ∀ y : ℝ, HasDerivAt (jGamma m.leftBoundary) (jGamma' m.leftBoundary y) y)
    (hjG_R_cont : Continuous (jGamma m.rightBoundary))
    (hjG_R'_cont : Continuous (jGamma' m.rightBoundary))
    (hjG_R_deriv : ∀ y : ℝ, HasDerivAt (jGamma m.rightBoundary) (jGamma' m.rightBoundary y) y)
    {a uIn : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {u uTilde p : Fin (M + 1) → ℝ → ℝ → ℝ}
    (ha : ∀ e : Fin (M + 1), IsElemC1 (m.elemLeft e) (m.elemRight e) a)
    (haR : a m.rightBoundary ≠ 0) (hα : α ≠ 2)
    (hu : ∀ e : Fin (M + 1), IsRectC1 (m.elemLeft e) (m.elemRight e) T (u e))
    (huTilde : ∀ e : Fin (M + 1), IsRectC1 (m.elemLeft e) (m.elemRight e) T (uTilde e))
    (huTilde0 : ∀ e : Fin (M + 1), ∀ x ∈ Set.Icc (m.elemLeft e) (m.elemRight e), uTilde e x 0 = 0)
    (hp : ∀ e : Fin (M + 1), IsRectC1 (m.elemLeft e) (m.elemRight e) T (p e))
    (hf : ∀ e : Fin (M + 1), ContinuousOn (fun z : ℝ × ℝ ↦ f z.1 z.2)
      (Set.Icc (m.elemLeft e) (m.elemRight e) ×ˢ Set.Icc 0 T))
    (huIn : ContinuousOn uIn (Set.Icc 0 T)) :
    HasDerivAt (fun ε ↦ advLagrangian m T α Q jOmega jGamma r a uIn f
        (fun e x t ↦ u e x t + ε * uTilde e x t) p)
      ((∑ e : Fin (M + 1), Q e (fun x ↦ p e x T * uTilde e x T)) +
        (∫ t in (0 : ℝ)..T, ∑ e : Fin (M + 1), Q e (fun x ↦
          (-deriv (fun s ↦ p e x s) t) * uTilde e x t +
            deriv (fun y ↦ a y * uTilde e y t) x * p e x t + jOmega' x (u e x t) * uTilde e x t)) -
        (∫ t in (0 : ℝ)..T, advAdjWeakRHS (fun k ↦ a (m.nodes k)) α
          (jGamma' m.leftBoundary (u 0 m.leftBoundary t))
          (jGamma' m.rightBoundary (u (Fin.last M) m.rightBoundary t))
          (fun e ↦ p e (m.elemLeft e) t) (fun e ↦ p e (m.elemRight e) t)
          (fun e ↦ uTilde e (m.elemLeft e) t) (fun e ↦ uTilde e (m.elemRight e) t))) 0 := by
  have hjO_term := hasDerivAt_jOmega_term m hT Q hjO_cont hjO'_cont hjO_deriv hu huTilde
  have hL_c := traceL_continuousOn m hu 0; have hLT_c := traceL_continuousOn m huTilde 0
  have hR_c := traceR_continuousOn m hu (Fin.last M)
  have hRT_c := traceR_continuousOn m huTilde (Fin.last M)
  have hp0L := traceL_continuousOn m hp 0
  simp only [Mesh1D.elemLeft_zero, Mesh1D.elemRight_last] at hL_c hLT_c hR_c hRT_c hp0L
  have hjG_sum : HasDerivAt (fun ε ↦ ∫ t in (0 : ℝ)..T,
        jGamma m.leftBoundary (u 0 m.leftBoundary t + ε * uTilde 0 m.leftBoundary t) +
        jGamma m.rightBoundary (u (Fin.last M) m.rightBoundary t +
          ε * uTilde (Fin.last M) m.rightBoundary t))
      (∫ t in (0 : ℝ)..T,
        jGamma' m.leftBoundary (u 0 m.leftBoundary t) * uTilde 0 m.leftBoundary t +
        jGamma' m.rightBoundary (u (Fin.last M) m.rightBoundary t) *
          uTilde (Fin.last M) m.rightBoundary t) 0 := by
    have h1 : ∀ ε : ℝ, (∫ t in (0 : ℝ)..T,
        jGamma m.leftBoundary (u 0 m.leftBoundary t + ε * uTilde 0 m.leftBoundary t) +
        jGamma m.rightBoundary (u (Fin.last M) m.rightBoundary t +
          ε * uTilde (Fin.last M) m.rightBoundary t)) =
        (∫ t in (0 : ℝ)..T, jGamma m.leftBoundary (u 0 m.leftBoundary t +
          ε * uTilde 0 m.leftBoundary t)) +
        (∫ t in (0 : ℝ)..T, jGamma m.rightBoundary (u (Fin.last M) m.rightBoundary t +
          ε * uTilde (Fin.last M) m.rightBoundary t)) := fun ε ↦ intervalIntegral.integral_add
        ((hjG_L_cont.comp_continuousOn (hL_c.add (hLT_c.const_mul ε))).intervalIntegrable_of_Icc hT)
        ((hjG_R_cont.comp_continuousOn (hR_c.add (hRT_c.const_mul ε))).intervalIntegrable_of_Icc hT)
    have h2 : (∫ t in (0 : ℝ)..T, jGamma' m.leftBoundary (u 0 m.leftBoundary t) *
          uTilde 0 m.leftBoundary t +
        jGamma' m.rightBoundary (u (Fin.last M) m.rightBoundary t) *
          uTilde (Fin.last M) m.rightBoundary t) =
        (∫ t in (0 : ℝ)..T, jGamma' m.leftBoundary (u 0 m.leftBoundary t) *
          uTilde 0 m.leftBoundary t) +
        (∫ t in (0 : ℝ)..T, jGamma' m.rightBoundary (u (Fin.last M) m.rightBoundary t) *
          uTilde (Fin.last M) m.rightBoundary t) := intervalIntegral.integral_add
      (((hjG_L'_cont.comp_continuousOn hL_c).mul hLT_c).intervalIntegrable_of_Icc hT)
      (((hjG_R'_cont.comp_continuousOn hR_c).mul hRT_c).intervalIntegrable_of_Icc hT)
    rw [funext h1, h2]
    exact (hasDerivAt_jGamma_term hT hjG_L_cont hjG_L'_cont hjG_L_deriv hL_c hLT_c).add
      (hasDerivAt_jGamma_term hT hjG_R_cont hjG_R'_cont hjG_R_deriv hR_c hRT_c)
  have hvol_pde := quad_time_sum_affine m hT Q
    (A := fun e x t ↦ (deriv (fun s ↦ u e x s) t + deriv (fun y ↦ a y * u e y t) x - f x t) *
      p e x t)
    (B := fun e x t ↦ (deriv (fun s ↦ uTilde e x s) t +
      deriv (fun y ↦ a y * uTilde e y t) x) * p e x t)
    (fun ε e x t ↦ (deriv (fun s ↦ u e x s + ε * uTilde e x s) t +
      deriv (fun y ↦ a y * (u e y t + ε * uTilde e y t)) x - f x t) * p e x t)
    (fun e ↦ (((hu e).2.2.1.add (isRectC1_flux (ha e) (hu e)).2.2.2).sub (hf e)).mul (hp e).1)
    (fun e ↦ ((huTilde e).2.2.1.add (isRectC1_flux (ha e) (huTilde e)).2.2.2).mul (hp e).1)
    (fun ε e ↦ (((isRectC1_add_smul (hu e) (huTilde e) ε).2.2.1.add
      (isRectC1_flux (ha e) (isRectC1_add_smul (hu e) (huTilde e) ε)).2.2.2).sub (hf e)).mul
      (hp e).1)
    (fun ε e x hx t ht ↦ by
      have hdt := deriv_add_smul ((hu e).2.1 x hx t ht).1 ((huTilde e).2.1 x hx t ht).1 (ε := ε)
      have hdx : deriv (fun y ↦ a y * (u e y t + ε * uTilde e y t)) x =
          deriv (fun y ↦ a y * u e y t) x + ε * deriv (fun y ↦ a y * uTilde e y t) x := by
        rw [show (fun y ↦ a y * (u e y t + ε * uTilde e y t)) =
          fun y ↦ a y * u e y t + ε * (a y * uTilde e y t) from funext fun _ ↦ by ring]
        exact deriv_add_smul (((ha e).1 x hx).mul ((hu e).2.1 x hx t ht).2)
          (((ha e).1 x hx).mul ((huTilde e).2.1 x hx t ht).2)
      rw [hdt, hdx]; ring)
  have hbc_uT : IntervalIntegrable (fun t ↦ -(a m.leftBoundary * (2 - α) / 2) *
      p 0 m.leftBoundary t * uTilde 0 m.leftBoundary t) volume 0 T :=
    ((continuousOn_const.mul hp0L).mul hLT_c).intervalIntegrable_of_Icc hT
  have hpde_der : HasDerivAt (fun ε ↦ ∫ t in (0 : ℝ)..T, ∑ e : Fin (M + 1), Q e (fun x ↦
      (deriv (fun s ↦ u e x s + ε * uTilde e x s) t +
        deriv (fun y ↦ a y * (u e y t + ε * uTilde e y t)) x - f x t) * p e x t))
      (∫ t in (0 : ℝ)..T, ∑ e : Fin (M + 1), Q e (fun x ↦
        (deriv (fun s ↦ uTilde e x s) t + deriv (fun y ↦ a y * uTilde e y t) x) * p e x t)) 0 := by
    rw [funext hvol_pde]; exact hasDerivAt_const_add_mul _ _ 0
  have hint_der : HasDerivAt (fun ε ↦ ∫ t in (0 : ℝ)..T,
      advStrong1InteriorRHS (fun k ↦ a (m.nodes k)) α
        (fun e ↦ u e (m.elemLeft e) t + ε * uTilde e (m.elemLeft e) t)
        (fun e ↦ u e (m.elemRight e) t + ε * uTilde e (m.elemRight e) t)
        (fun e ↦ p e (m.elemLeft e) t) (fun e ↦ p e (m.elemRight e) t))
      (∫ t in (0 : ℝ)..T, advStrong1InteriorRHS (fun k ↦ a (m.nodes k)) α
        (fun e ↦ uTilde e (m.elemLeft e) t) (fun e ↦ uTilde e (m.elemRight e) t)
        (fun e ↦ p e (m.elemLeft e) t) (fun e ↦ p e (m.elemRight e) t)) 0 := by
    have h_eq : (fun ε ↦ ∫ t in (0 : ℝ)..T, advStrong1InteriorRHS (fun k ↦ a (m.nodes k)) α
        (fun e ↦ u e (m.elemLeft e) t + ε * uTilde e (m.elemLeft e) t)
        (fun e ↦ u e (m.elemRight e) t + ε * uTilde e (m.elemRight e) t)
        (fun e ↦ p e (m.elemLeft e) t) (fun e ↦ p e (m.elemRight e) t)) =
        fun ε ↦ (∫ t in (0 : ℝ)..T, advStrong1InteriorRHS (fun k ↦ a (m.nodes k)) α
          (fun e ↦ u e (m.elemLeft e) t) (fun e ↦ u e (m.elemRight e) t)
          (fun e ↦ p e (m.elemLeft e) t) (fun e ↦ p e (m.elemRight e) t)) +
        ε * (∫ t in (0 : ℝ)..T, advStrong1InteriorRHS (fun k ↦ a (m.nodes k)) α
          (fun e ↦ uTilde e (m.elemLeft e) t) (fun e ↦ uTilde e (m.elemRight e) t)
          (fun e ↦ p e (m.elemLeft e) t) (fun e ↦ p e (m.elemRight e) t)) := funext fun ε ↦ by
      simp_rw [advStrong1InteriorRHS_split_u]
      rw [intervalIntegral.integral_add (strong1Int_ii m hT α _ hu hp)
        ((strong1Int_ii m hT α _ huTilde hp).const_mul ε), intervalIntegral.integral_const_mul]
    rw [h_eq]; exact hasDerivAt_const_add_mul _ _ 0
  have hbc_der : HasDerivAt (fun ε ↦ ∫ t in (0 : ℝ)..T,
      advStrong1LeftBCRHS (a m.leftBoundary) α (uIn t)
        (u 0 m.leftBoundary t + ε * uTilde 0 m.leftBoundary t) (p 0 m.leftBoundary t))
      (∫ t in (0 : ℝ)..T, -(a m.leftBoundary * (2 - α) / 2) *
        p 0 m.leftBoundary t * uTilde 0 m.leftBoundary t) 0 := by
    have h_eq : (fun ε ↦ ∫ t in (0 : ℝ)..T, advStrong1LeftBCRHS (a m.leftBoundary) α (uIn t)
        (u 0 m.leftBoundary t + ε * uTilde 0 m.leftBoundary t) (p 0 m.leftBoundary t)) =
        fun ε ↦ (∫ t in (0 : ℝ)..T, advStrong1LeftBCRHS (a m.leftBoundary) α (uIn t)
          (u 0 m.leftBoundary t) (p 0 m.leftBoundary t)) +
        ε * (∫ t in (0 : ℝ)..T, -(a m.leftBoundary * (2 - α) / 2) *
          p 0 m.leftBoundary t * uTilde 0 m.leftBoundary t) := funext fun ε ↦ by
      simp_rw [show ∀ t, advStrong1LeftBCRHS (a m.leftBoundary) α (uIn t)
          (u 0 m.leftBoundary t + ε * uTilde 0 m.leftBoundary t) (p 0 m.leftBoundary t) =
          advStrong1LeftBCRHS (a m.leftBoundary) α (uIn t) (u 0 m.leftBoundary t)
            (p 0 m.leftBoundary t) + ε * (-(a m.leftBoundary * (2 - α) / 2) *
            p 0 m.leftBoundary t * uTilde 0 m.leftBoundary t) from
        fun t ↦ by simp only [advStrong1LeftBCRHS_def]; ring]
      rw [intervalIntegral.integral_add (strong1LeftBC_ii m hT (a m.leftBoundary) α huIn hu hp)
        (hbc_uT.const_mul ε), intervalIntegral.integral_const_mul]
    rw [h_eq]; exact hasDerivAt_const_add_mul _ _ 0
  have hjO_c : ∀ e, ContinuousOn (fun z : ℝ × ℝ ↦ jOmega' z.1 (u e z.1 z.2) * uTilde e z.1 z.2)
      (Set.Icc (m.elemLeft e) (m.elemRight e) ×ˢ Set.Icc 0 T) := fun e ↦
    (hjO'_cont.comp (continuousOn_fst.prodMk (hu e).1)
      fun z hz ↦ ⟨m.elem_subset_domain e hz.1, Set.mem_univ _⟩).mul (huTilde e).1
  have hp_c : ∀ e, ContinuousOn (fun z : ℝ × ℝ ↦ (-deriv (fun s ↦ p e z.1 s) z.2) *
      uTilde e z.1 z.2 + deriv (fun y ↦ a y * uTilde e y z.2) z.1 * p e z.1 z.2)
      (Set.Icc (m.elemLeft e) (m.elemRight e) ×ˢ Set.Icc 0 T) := fun e ↦
    ((hp e).2.2.1.neg.mul (huTilde e).1).add ((isRectC1_flux (ha e) (huTilde e)).2.2.2.mul (hp e).1)
  have hsum_vol : (∫ t in (0 : ℝ)..T, ∑ e : Fin (M + 1), Q e (fun x ↦
        jOmega' x (u e x t) * uTilde e x t)) +
      (∫ t in (0 : ℝ)..T, ∑ e : Fin (M + 1), Q e (fun x ↦
        (-deriv (fun s ↦ p e x s) t) * uTilde e x t +
          deriv (fun y ↦ a y * uTilde e y t) x * p e x t)) =
      ∫ t in (0 : ℝ)..T, ∑ e : Fin (M + 1), Q e (fun x ↦
        (-deriv (fun s ↦ p e x s) t) * uTilde e x t +
          deriv (fun y ↦ a y * uTilde e y t) x * p e x t + jOmega' x (u e x t) * uTilde e x t) := by
    rw [← intervalIntegral.integral_add
      ((continuousOn_finsetSum _ fun e _ ↦
        continuousOn_quad_time (m := m) (Q := Q) e (hjO_c e)).intervalIntegrable_of_Icc hT)
      ((continuousOn_finsetSum _ fun e _ ↦
        continuousOn_quad_time (m := m) (Q := Q) e (hp_c e)).intervalIntegrable_of_Icc hT)]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT] at ht; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ by
      rw [add_comm (Q e _) _, ← IsLinearQuad.map_add (Q := Q) e _ _
        (continuousOn_slice_x (F := fun x t ↦ (-deriv (fun s ↦ p e x s) t) * uTilde e x t +
          deriv (fun y ↦ a y * uTilde e y t) x * p e x t) (hp_c e) ht)
        (continuousOn_slice_x (F := fun x t ↦ jOmega' x (u e x t) * uTilde e x t) (hjO_c e) ht)]
  have hadj_int : (∫ t in (0 : ℝ)..T, advAdjWeakRHS (fun k ↦ a (m.nodes k)) α
        (jGamma' m.leftBoundary (u 0 m.leftBoundary t))
        (jGamma' m.rightBoundary (u (Fin.last M) m.rightBoundary t))
        (fun e ↦ p e (m.elemLeft e) t) (fun e ↦ p e (m.elemRight e) t)
        (fun e ↦ uTilde e (m.elemLeft e) t) (fun e ↦ uTilde e (m.elemRight e) t)) =
      (∫ t in (0 : ℝ)..T, advStrong1InteriorRHS (fun k ↦ a (m.nodes k)) α
        (fun e ↦ uTilde e (m.elemLeft e) t) (fun e ↦ uTilde e (m.elemRight e) t)
        (fun e ↦ p e (m.elemLeft e) t) (fun e ↦ p e (m.elemRight e) t)) -
      (∫ t in (0 : ℝ)..T, jGamma' m.leftBoundary (u 0 m.leftBoundary t) *
          uTilde 0 m.leftBoundary t +
        jGamma' m.rightBoundary (u (Fin.last M) m.rightBoundary t) *
          uTilde (Fin.last M) m.rightBoundary t) +
      (∫ t in (0 : ℝ)..T, -(a m.leftBoundary * (2 - α) / 2) *
        p 0 m.leftBoundary t * uTilde 0 m.leftBoundary t) := by
    have hsplit : ∀ t, advAdjWeakRHS (fun k ↦ a (m.nodes k)) α
        (jGamma' m.leftBoundary (u 0 m.leftBoundary t))
        (jGamma' m.rightBoundary (u (Fin.last M) m.rightBoundary t))
        (fun e ↦ p e (m.elemLeft e) t) (fun e ↦ p e (m.elemRight e) t)
        (fun e ↦ uTilde e (m.elemLeft e) t) (fun e ↦ uTilde e (m.elemRight e) t) =
        advStrong1InteriorRHS (fun k ↦ a (m.nodes k)) α
          (fun e ↦ uTilde e (m.elemLeft e) t) (fun e ↦ uTilde e (m.elemRight e) t)
          (fun e ↦ p e (m.elemLeft e) t) (fun e ↦ p e (m.elemRight e) t) -
        (jGamma' m.leftBoundary (u 0 m.leftBoundary t) * uTilde 0 m.leftBoundary t +
          jGamma' m.rightBoundary (u (Fin.last M) m.rightBoundary t) *
            uTilde (Fin.last M) m.rightBoundary t) +
        (-(a m.leftBoundary * (2 - α) / 2) * p 0 m.leftBoundary t * uTilde 0 m.leftBoundary t) :=
      fun t ↦ by
        simpa only [Mesh1D.elemLeft_zero, Mesh1D.elemRight_last] using
          advAdjWeakRHS_split_t m α haR hα (jGamma' m.leftBoundary (u 0 m.leftBoundary t))
            (jGamma' m.rightBoundary (u (Fin.last M) m.rightBoundary t))
            (fun e ↦ p e (m.elemLeft e) t) (fun e ↦ p e (m.elemRight e) t)
            (fun e ↦ uTilde e (m.elemLeft e) t) (fun e ↦ uTilde e (m.elemRight e) t)
    simp_rw [hsplit]
    have hi2 : IntervalIntegrable (fun t ↦
        jGamma' m.leftBoundary (u 0 m.leftBoundary t) * uTilde 0 m.leftBoundary t +
        jGamma' m.rightBoundary (u (Fin.last M) m.rightBoundary t) *
          uTilde (Fin.last M) m.rightBoundary t) volume 0 T :=
      (((hjG_L'_cont.comp_continuousOn hL_c).mul hLT_c).add
        ((hjG_R'_cont.comp_continuousOn hR_c).mul hRT_c)).intervalIntegrable_of_Icc hT
    rw [intervalIntegral.integral_add ((strong1Int_ii m hT α _ huTilde hp).sub hi2) hbc_uT,
      intervalIntegral.integral_sub (strong1Int_ii m hT α _ huTilde hp) hi2]
  convert (((hjO_term.add hjG_sum).add (hasDerivAt_const 0
    (∑ e : Fin (M + 1), Q e (fun x ↦ r x (a x))))).add hpde_der).sub hint_der |>.sub hbc_der
    using 1
  · funext ε; simp only [advLagrangian_def, advCostFunctional_def, Pi.add_apply, Pi.sub_apply]
  · rw [quad_time_ibp_sum m hT Q ha huTilde huTilde0 hp, hadj_int]; linarith [hsum_vol]

/-- Exact equivalence between Eq. (20a) and Eq. (21). -/
theorem adv_adjweak_eq_adjstrong_exact {M : ℕ} (m : Mesh1D M) (α jGammaDL jGammaDR : ℝ)
    {a jOmegaD : ℝ → ℝ} {pt p uTilde : Fin (M + 1) → ℝ → ℝ}
    (ha : ∀ e : Fin (M + 1), IsElemC1 (m.elemLeft e) (m.elemRight e) a)
    (hp : ∀ e : Fin (M + 1), IsElemC1 (m.elemLeft e) (m.elemRight e) (p e))
    (huTilde : ∀ e : Fin (M + 1), IsElemC1 (m.elemLeft e) (m.elemRight e) (uTilde e))
    (hpt : ∀ e : Fin (M + 1), ContinuousOn (pt e) (Set.Icc (m.elemLeft e) (m.elemRight e)))
    (hjO : ∀ e : Fin (M + 1), ContinuousOn jOmegaD (Set.Icc (m.elemLeft e) (m.elemRight e))) :
    (∑ e : Fin (M + 1), ∫ x in m.elemLeft e..m.elemRight e,
        (-pt e x * uTilde e x + deriv (fun y ↦ a y * uTilde e y) x * p e x +
          jOmegaD x * uTilde e x)) -
      advAdjWeakRHS (fun k ↦ a (m.nodes k)) α jGammaDL jGammaDR
        (fun e ↦ p e (m.elemLeft e)) (fun e ↦ p e (m.elemRight e))
        (fun e ↦ uTilde e (m.elemLeft e)) (fun e ↦ uTilde e (m.elemRight e)) =
    (∑ e : Fin (M + 1), ∫ x in m.elemLeft e..m.elemRight e,
        (-pt e x - a x * deriv (p e) x + jOmegaD x) * uTilde e x) -
      advAdjStrongRHS (fun k ↦ a (m.nodes k)) α jGammaDL jGammaDR
        (fun e ↦ p e (m.elemLeft e)) (fun e ↦ p e (m.elemRight e))
        (fun e ↦ uTilde e (m.elemLeft e)) (fun e ↦ uTilde e (m.elemRight e)) := by
  have hibp_sum : (∑ e : Fin (M + 1), ∫ x in m.elemLeft e..m.elemRight e,
        (-pt e x * uTilde e x + deriv (fun y ↦ a y * uTilde e y) x * p e x +
          jOmegaD x * uTilde e x)) -
      (∑ e : Fin (M + 1), ∫ x in m.elemLeft e..m.elemRight e,
        (-pt e x - a x * deriv (p e) x + jOmegaD x) * uTilde e x) =
      ∑ e : Fin (M + 1), (p e (m.elemRight e) * (a (m.elemRight e) * uTilde e (m.elemRight e)) -
        p e (m.elemLeft e) * (a (m.elemLeft e) * uTilde e (m.elemLeft e))) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hibp := exactQuad_flux_ibp m e (ha e) (huTilde e) (hp e)
      (g := fun x ↦ (-pt e x + jOmegaD x) * uTilde e x)
      (((hpt e).neg.add (hjO e)).mul (isElemC1_continuousOn (huTilde e)))
    simpa only [show ∀ x, (-pt e x + jOmegaD x) * uTilde e x +
        deriv (fun y ↦ a y * uTilde e y) x * p e x =
        -pt e x * uTilde e x + deriv (fun y ↦ a y * uTilde e y) x * p e x +
          jOmegaD x * uTilde e x from fun _ ↦ by ring,
      show ∀ x, (-pt e x + jOmegaD x) * uTilde e x - a x * uTilde e x * deriv (p e) x =
        (-pt e x - a x * deriv (p e) x + jOmegaD x) * uTilde e x from fun _ ↦ by ring] using hibp
  have hrhs_diff : advAdjWeakRHS (fun k ↦ a (m.nodes k)) α jGammaDL jGammaDR
        (fun e ↦ p e (m.elemLeft e)) (fun e ↦ p e (m.elemRight e))
        (fun e ↦ uTilde e (m.elemLeft e)) (fun e ↦ uTilde e (m.elemRight e)) -
      advAdjStrongRHS (fun k ↦ a (m.nodes k)) α jGammaDL jGammaDR
        (fun e ↦ p e (m.elemLeft e)) (fun e ↦ p e (m.elemRight e))
        (fun e ↦ uTilde e (m.elemLeft e)) (fun e ↦ uTilde e (m.elemRight e)) =
      ∑ e : Fin (M + 1), (p e (m.elemRight e) * (a (m.elemRight e) * uTilde e (m.elemRight e)) -
        p e (m.elemLeft e) * (a (m.elemLeft e) * uTilde e (m.elemLeft e))) := by
    simp only [advAdjWeakRHS_def, advAdjStrongRHS_def, advAdjStrongLeftBCRHS_def,
      Finset.sum_add_distrib]
    have hsum_add : (∑ e : Fin (M + 1), Fin.cases (motive := fun _ ↦ ℝ) 0 (fun i ↦ (-1) *
        advAdjNumFlux (a (m.nodes i.succ.castSucc)) α (p i.succ (m.elemLeft i.succ))
          (p i.castSucc (m.elemRight i.castSucc)) (-1) * uTilde i.succ (m.elemLeft i.succ)) e) +
      (∑ e : Fin (M + 1), Fin.cases (motive := fun _ ↦ ℝ) 0 (fun i ↦ (-1) *
        (a (m.nodes i.succ.castSucc) * p i.succ (m.elemLeft i.succ) -
          advAdjNumFlux (a (m.nodes i.succ.castSucc)) α (p i.succ (m.elemLeft i.succ))
            (p i.castSucc (m.elemRight i.castSucc)) (-1)) *
        uTilde i.succ (m.elemLeft i.succ)) e) =
      ∑ i : Fin M, -(p i.succ (m.elemLeft i.succ) *
        (a (m.elemLeft i.succ) * uTilde i.succ (m.elemLeft i.succ))) := by
      rw [← Finset.sum_add_distrib, Fin.sum_univ_succ]
      simp only [Fin.cases_zero, Fin.cases_succ, zero_add, Mesh1D.elemLeft_def, Fin.castSucc_succ]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum_R : (∑ e : Fin (M + 1), Fin.lastCases (motive := fun _ ↦ ℝ)
        (1 * advAdjNumFlux (a (m.nodes (Fin.last (M + 1)))) α
          (p (Fin.last M) (m.elemRight (Fin.last M)))
          (advAdjOutflowExt (a (m.nodes (Fin.last (M + 1)))) α jGammaDR
            (p (Fin.last M) (m.elemRight (Fin.last M)))) 1 *
          uTilde (Fin.last M) (m.elemRight (Fin.last M)))
        (fun i ↦ 1 * advAdjNumFlux (a (m.nodes i.castSucc.succ)) α
          (p i.castSucc (m.elemRight i.castSucc)) (p i.succ (m.elemLeft i.succ)) 1 *
          uTilde i.castSucc (m.elemRight i.castSucc)) e) +
      (∑ e : Fin (M + 1), Fin.lastCases (motive := fun _ ↦ ℝ)
        (1 * (a (m.nodes (Fin.last (M + 1))) * p (Fin.last M) (m.elemRight (Fin.last M)) -
          advAdjNumFlux (a (m.nodes (Fin.last (M + 1)))) α
            (p (Fin.last M) (m.elemRight (Fin.last M)))
            (advAdjOutflowExt (a (m.nodes (Fin.last (M + 1)))) α jGammaDR
              (p (Fin.last M) (m.elemRight (Fin.last M)))) 1) *
          uTilde (Fin.last M) (m.elemRight (Fin.last M)))
        (fun i ↦ 1 * (a (m.nodes i.castSucc.succ) * p i.castSucc (m.elemRight i.castSucc) -
          advAdjNumFlux (a (m.nodes i.castSucc.succ)) α
            (p i.castSucc (m.elemRight i.castSucc)) (p i.succ (m.elemLeft i.succ)) 1) *
          uTilde i.castSucc (m.elemRight i.castSucc)) e) =
      (∑ i : Fin M, p i.castSucc (m.elemRight i.castSucc) *
        (a (m.elemRight i.castSucc) * uTilde i.castSucc (m.elemRight i.castSucc))) +
        p (Fin.last M) (m.elemRight (Fin.last M)) *
          (a (m.elemRight (Fin.last M)) * uTilde (Fin.last M) (m.elemRight (Fin.last M))) := by
      rw [← Finset.sum_add_distrib, Fin.sum_univ_castSucc]
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Mesh1D.elemRight_def, Fin.succ_last]
      congr 1; · exact Finset.sum_congr rfl fun _ _ ↦ by ring
      ring
    have hR_split : (∑ e : Fin (M + 1), p e (m.elemRight e) * (a (m.elemRight e) *
        uTilde e (m.elemRight e))) = (∑ i : Fin M, p i.castSucc (m.elemRight i.castSucc) *
        (a (m.elemRight i.castSucc) * uTilde i.castSucc (m.elemRight i.castSucc))) +
        p (Fin.last M) (m.elemRight (Fin.last M)) *
          (a (m.elemRight (Fin.last M)) * uTilde (Fin.last M) (m.elemRight (Fin.last M))) :=
      Fin.sum_univ_castSucc _
    have hL_split : (∑ e : Fin (M + 1), p e (m.elemLeft e) * (a (m.elemLeft e) *
        uTilde e (m.elemLeft e))) = p 0 (m.elemLeft 0) * (a (m.elemLeft 0) *
        uTilde 0 (m.elemLeft 0)) - (∑ i : Fin M, -(p i.succ (m.elemLeft i.succ) *
        (a (m.elemLeft i.succ) * uTilde i.succ (m.elemLeft i.succ)))) := by
      rw [Fin.sum_univ_succ, Finset.sum_neg_distrib]; ring
    rw [Finset.sum_sub_distrib, hR_split, hL_split, ← hsum_add, ← hsum_R]
    simp only [advAdjWeakLeftBCRHS_def, Mesh1D.elemLeft_def, Fin.castSucc_zero]; ring
  linarith

/-- Remark 1 (lines 1193--1212): for upwind flux (`α = 0`), a continuous
adjoint solution solves the strong discrete adjoint Eq. (21) identically. -/
theorem adv_adjstrong_consistent {M : ℕ} (m : Mesh1D M) {jGammaDR : ℝ}
    {a jOmegaD : ℝ → ℝ} {pt p px uTilde : Fin (M + 1) → ℝ → ℝ} (haR : a m.rightBoundary ≠ 0)
    (hp_cont_faces : ∀ i : Fin M,
      p i.castSucc (m.elemRight i.castSucc) = p i.succ (m.elemLeft i.succ))
    (hp_pde : ∀ e : Fin (M + 1), ∀ x ∈ Set.Icc (m.elemLeft e) (m.elemRight e),
      -pt e x - a x * px e x + jOmegaD x = 0)
    (hp_inflowBC : a m.rightBoundary * p (Fin.last M) (m.elemRight (Fin.last M)) = -jGammaDR) :
    (∑ e : Fin (M + 1), ∫ x in m.elemLeft e..m.elemRight e,
        (-pt e x - a x * px e x + jOmegaD x) * uTilde e x) =
      advAdjStrongRHS (fun k ↦ a (m.nodes k)) 0 0 jGammaDR
        (fun e ↦ p e (m.elemLeft e)) (fun e ↦ p e (m.elemRight e))
        (fun e ↦ uTilde e (m.elemLeft e)) (fun e ↦ uTilde e (m.elemRight e)) := by
  have hLHS : (∑ e : Fin (M + 1), ∫ x in m.elemLeft e..m.elemRight e,
      (-pt e x - a x * px e x + jOmegaD x) * uTilde e x) = 0 := Finset.sum_eq_zero fun e _ ↦ by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun x hx ↦ by
      rw [Set.uIcc_of_le (m.elemLeft_le_elemRight e)] at hx; simp [hp_pde e x hx]),
      intervalIntegral.integral_zero]
  have hS1 : (∑ e : Fin (M + 1), Fin.cases (motive := fun _ ↦ ℝ) 0 (fun i ↦ (-1) *
      (a (m.nodes i.succ.castSucc) * p i.succ (m.elemLeft i.succ) -
        advAdjNumFlux (a (m.nodes i.succ.castSucc)) 0 (p i.succ (m.elemLeft i.succ))
          (p i.castSucc (m.elemRight i.castSucc)) (-1)) *
      uTilde i.succ (m.elemLeft i.succ)) e) = (0 : ℝ) := by
    rw [Fin.sum_univ_succ]; simp only [Fin.cases_zero, Fin.cases_succ, zero_add]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [hp_cont_faces i, advAdjNumFlux_self, sub_self, mul_zero, zero_mul]
  have hS2 : (∑ e : Fin (M + 1), Fin.lastCases (motive := fun _ ↦ ℝ)
      (1 * (a (m.nodes (Fin.last (M + 1))) * p (Fin.last M) (m.elemRight (Fin.last M)) -
        advAdjNumFlux (a (m.nodes (Fin.last (M + 1)))) 0
          (p (Fin.last M) (m.elemRight (Fin.last M)))
          (advAdjOutflowExt (a (m.nodes (Fin.last (M + 1)))) 0 jGammaDR
            (p (Fin.last M) (m.elemRight (Fin.last M)))) 1) *
        uTilde (Fin.last M) (m.elemRight (Fin.last M)))
      (fun i ↦ 1 * (a (m.nodes i.castSucc.succ) * p i.castSucc (m.elemRight i.castSucc) -
        advAdjNumFlux (a (m.nodes i.castSucc.succ)) 0 (p i.castSucc (m.elemRight i.castSucc))
          (p i.succ (m.elemLeft i.succ)) 1) * uTilde i.castSucc (m.elemRight i.castSucc)) e) =
      (0 : ℝ) := by
    rw [Fin.sum_univ_castSucc]; simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
    have hInt : ∑ i : Fin M, 1 * (a (m.nodes i.castSucc.succ) *
        p i.castSucc (m.elemRight i.castSucc) - advAdjNumFlux (a (m.nodes i.castSucc.succ)) 0
          (p i.castSucc (m.elemRight i.castSucc)) (p i.succ (m.elemLeft i.succ)) 1) *
        uTilde i.castSucc (m.elemRight i.castSucc) = 0 := Finset.sum_eq_zero fun i _ ↦ by
      rw [← hp_cont_faces i, advAdjNumFlux_self, sub_self, mul_zero, zero_mul]
    have hOut : advAdjNumFlux (a (m.nodes (Fin.last (M + 1)))) 0
        (p (Fin.last M) (m.elemRight (Fin.last M)))
        (advAdjOutflowExt (a (m.nodes (Fin.last (M + 1)))) 0 jGammaDR
          (p (Fin.last M) (m.elemRight (Fin.last M)))) 1 = -jGammaDR := by
      linarith [advAdjNumFlux_outflowBC (a := a (m.nodes (Fin.last (M + 1)))) (α := 0)
        (jGD := jGammaDR) (pM := p (Fin.last M) (m.elemRight (Fin.last M)))
        (by simpa [Mesh1D.rightBoundary_def] using haR) (by norm_num)]
    rw [hInt, zero_add, hOut, ← Mesh1D.rightBoundary_def, hp_inflowBC]; ring
  rw [hLHS, advAdjStrongRHS_def, Finset.sum_add_distrib, hS1, hS2, advAdjStrongLeftBCRHS_def]; ring

/-- Remark 1 weak-form consequence when `α = 0` and `j'_Γ(x_l) = 0`. -/
theorem adv_adjweak_consistent_exact {M : ℕ} (m : Mesh1D M) {jGammaDR : ℝ}
    {a jOmegaD : ℝ → ℝ} {pt p uTilde : Fin (M + 1) → ℝ → ℝ}
    (ha : ∀ e : Fin (M + 1), IsElemC1 (m.elemLeft e) (m.elemRight e) a)
    (haR : a m.rightBoundary ≠ 0)
    (hp : ∀ e : Fin (M + 1), IsElemC1 (m.elemLeft e) (m.elemRight e) (p e))
    (huTilde : ∀ e : Fin (M + 1), IsElemC1 (m.elemLeft e) (m.elemRight e) (uTilde e))
    (hpt : ∀ e : Fin (M + 1), ContinuousOn (pt e) (Set.Icc (m.elemLeft e) (m.elemRight e)))
    (hjO : ∀ e : Fin (M + 1), ContinuousOn jOmegaD (Set.Icc (m.elemLeft e) (m.elemRight e)))
    (hp_cont_faces : ∀ i : Fin M,
      p i.castSucc (m.elemRight i.castSucc) = p i.succ (m.elemLeft i.succ))
    (hp_pde : ∀ e : Fin (M + 1), ∀ x ∈ Set.Icc (m.elemLeft e) (m.elemRight e),
      -pt e x - a x * deriv (p e) x + jOmegaD x = 0)
    (hp_inflowBC : a m.rightBoundary * p (Fin.last M) (m.elemRight (Fin.last M)) = -jGammaDR) :
    (∑ e : Fin (M + 1), ∫ x in m.elemLeft e..m.elemRight e,
        (-pt e x * uTilde e x + deriv (fun y ↦ a y * uTilde e y) x * p e x +
          jOmegaD x * uTilde e x)) =
      advAdjWeakRHS (fun k ↦ a (m.nodes k)) 0 0 jGammaDR
        (fun e ↦ p e (m.elemLeft e)) (fun e ↦ p e (m.elemRight e))
        (fun e ↦ uTilde e (m.elemLeft e)) (fun e ↦ uTilde e (m.elemRight e)) := by
  have heq := adv_adjweak_eq_adjstrong_exact m 0 0 jGammaDR ha hp huTilde hpt hjO
  have hcon := adv_adjstrong_consistent m haR hp_cont_faces hp_pde hp_inflowBC (uTilde := uTilde)
  linarith

end
end LagrangianAndAdjoint

end Papers.arxiv_1311_6900.Advection
