module

public import Papers.arxiv_1311_6900.AdvectionAdjoint

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 1D Advection: Discrete Gradient, Formalization Note Counterexamples, and Two-Element Witness

Section 3.1 (lines 1154–1233) of Wilcox, Stadler, Bui-Thanh, and
Ghattas, *Discretely exact derivatives for hyperbolic PDE-constrained optimization problems
discretized by the discontinuous Galerkin method* (`arXiv:1311.6900`, `dggradient_clean.tex`;
public domain `http://creativecommons.org/publicdomain/`).

All results are proven under standard Lean axioms building on `Papers.«arxiv-1311.6900».Advection`
and `Papers.«arxiv-1311.6900».AdvectionAdjoint`.

- **Main declarations**: `advGradInteriorWeight`, `advGradLeftBoundaryWeight`,
  `advGradPaperInteriorWeight`, `advGradPaperLeftBoundaryWeight`, `advGradPaperRHS`,
  `adv_lagrangian_var_a_eq`, `mesh1D_twoElem`, `adv_adjstrong_inconsistent_central`,
  `adv_adjstrong_inconsistent_inflow_cost`, `adv_grad_interior_sign_counterexample`,
  `adv_grad_left_boundary_counterexample`, `witness_twoElem_state_adjoint_grad`.
- **Source correspondence**: lines 1154–1233 (Eq. (22), Remarks 1–3).
- **Formalization notes**: (1) line 1180 (Eq. (22)) flips the interior-face sign
  (`adv_grad_interior_sign_counterexample`); (2) line 1181 prints `(1/2) α` instead of
  `(1/2)(2 - α)` on `Γ_l` (`adv_grad_left_boundary_counterexample`).
-/

public section

open MeasureTheory Set
open scoped BigOperators Interval

namespace Papers.arxiv_1311_6900.Advection

/-! ### Discrete gradient (Eq. (22)), verified errata, and joint witness -/

section DiscreteGradientAndErrata

noncomputable section

/-- Exact interior-face gradient weight `g_int` (opposite sign to paper line 1180). -/
@[expose] def advGradInteriorWeight (α uL uR pL pR : ℝ) : ℝ :=
  -((1 / 2) * (α - 1) * jump1D uL uR 1 * jump1D pL pR 1 + jump1D uL uR 1 * mean1D pL pR)
theorem advGradInteriorWeight_def : advGradInteriorWeight = fun α uL uR pL pR ↦
    -((1 / 2) * (α - 1) * jump1D uL uR 1 * jump1D pL pR 1 + jump1D uL uR 1 * mean1D pL pR) := rfl
@[simp, grind =] theorem advGradInteriorWeight_apply (α uL uR pL pR : ℝ) :
    advGradInteriorWeight α uL uR pL pR = -((1 / 2) * (α - 1) * jump1D uL uR 1 *
      jump1D pL pR 1 + jump1D uL uR 1 * mean1D pL pR) := rfl

/-- Exact inflow-boundary `Γ_l` gradient weight `g_l = (1/2)(2 - α) p_l⁻ (u_l⁻ - u_l)`. -/
@[expose] def advGradLeftBoundaryWeight (α uIn uMinus pMinus : ℝ) : ℝ :=
  (1 / 2) * (2 - α) * pMinus * (uMinus - uIn)
theorem advGradLeftBoundaryWeight_def : advGradLeftBoundaryWeight = fun α uIn uMinus pMinus ↦
    (1 / 2) * (2 - α) * pMinus * (uMinus - uIn) := rfl
@[simp, grind =] theorem advGradLeftBoundaryWeight_apply (α uIn uMinus pMinus : ℝ) :
    advGradLeftBoundaryWeight α uIn uMinus pMinus =
      (1 / 2) * (2 - α) * pMinus * (uMinus - uIn) := rfl

/-- Printed interior-face weight from paper line 1180 (missing overall minus sign). -/
@[expose] def advGradPaperInteriorWeight (α uL uR pL pR : ℝ) : ℝ :=
  (1 / 2) * (α - 1) * jump1D uL uR 1 * jump1D pL pR 1 + jump1D uL uR 1 * mean1D pL pR
theorem advGradPaperInteriorWeight_def : advGradPaperInteriorWeight = fun α uL uR pL pR ↦
    (1 / 2) * (α - 1) * jump1D uL uR 1 * jump1D pL pR 1 + jump1D uL uR 1 * mean1D pL pR := rfl
@[simp, grind =] theorem advGradPaperInteriorWeight_apply (α uL uR pL pR : ℝ) :
    advGradPaperInteriorWeight α uL uR pL pR =
      (1 / 2) * (α - 1) * jump1D uL uR 1 * jump1D pL pR 1 + jump1D uL uR 1 * mean1D pL pR := rfl

/-- Printed inflow-boundary weight from paper line 1181 (`(1/2) α` instead of `(1/2)(2 - α)`). -/
@[expose] def advGradPaperLeftBoundaryWeight (α uIn uMinus pMinus : ℝ) : ℝ :=
  (1 / 2) * α * pMinus * (uMinus - uIn)
theorem advGradPaperLeftBoundaryWeight_def : advGradPaperLeftBoundaryWeight =
    fun α uIn uMinus pMinus ↦ (1 / 2) * α * pMinus * (uMinus - uIn) := rfl
@[simp, grind =] theorem advGradPaperLeftBoundaryWeight_apply (α uIn uMinus pMinus : ℝ) :
    advGradPaperLeftBoundaryWeight α uIn uMinus pMinus =
      (1 / 2) * α * pMinus * (uMinus - uIn) := rfl

/-- Printed discrete gradient formula from Eq. (22) (lines 1171--1183). -/
@[expose] def advGradPaperRHS {M : ℕ} (m : Mesh1D M) (T α : ℝ) (Q : Fin (M + 1) → (ℝ → ℝ) → ℝ)
    (r' : ℝ → ℝ → ℝ) (a aTilde uIn : ℝ → ℝ) (u p : Fin (M + 1) → ℝ → ℝ → ℝ) : ℝ :=
  (∑ e : Fin (M + 1), Q e (fun x ↦ r' x (a x) * aTilde x)) +
    (∫ t in (0 : ℝ)..T, ∑ e : Fin (M + 1),
      Q e (fun x ↦ p e x t * deriv (fun y ↦ aTilde y * u e y t) x)) +
    (∑ i : Fin M, ∫ t in (0 : ℝ)..T, advGradPaperInteriorWeight α
      (u i.castSucc (m.interiorNode i) t) (u i.succ (m.interiorNode i) t)
      (p i.castSucc (m.interiorNode i) t) (p i.succ (m.interiorNode i) t) *
      aTilde (m.interiorNode i)) +
    (∫ t in (0 : ℝ)..T, advGradPaperLeftBoundaryWeight α (uIn t)
      (u 0 m.leftBoundary t) (p 0 m.leftBoundary t) * aTilde m.leftBoundary) +
    (∫ _ in (0 : ℝ)..T, (0 : ℝ) * aTilde m.rightBoundary)

theorem advGradPaperRHS_def {M : ℕ} (m : Mesh1D M) (T α : ℝ)
    (Q : Fin (M + 1) → (ℝ → ℝ) → ℝ) (r' : ℝ → ℝ → ℝ) (a aTilde uIn : ℝ → ℝ)
    (u p : Fin (M + 1) → ℝ → ℝ → ℝ) : advGradPaperRHS m T α Q r' a aTilde uIn u p =
      (∑ e : Fin (M + 1), Q e (fun x ↦ r' x (a x) * aTilde x)) +
        (∫ t in (0 : ℝ)..T, ∑ e : Fin (M + 1),
          Q e (fun x ↦ p e x t * deriv (fun y ↦ aTilde y * u e y t) x)) +
        (∑ i : Fin M, ∫ t in (0 : ℝ)..T, advGradPaperInteriorWeight α
          (u i.castSucc (m.interiorNode i) t) (u i.succ (m.interiorNode i) t)
          (p i.castSucc (m.interiorNode i) t) (p i.succ (m.interiorNode i) t) *
          aTilde (m.interiorNode i)) +
        (∫ t in (0 : ℝ)..T, advGradPaperLeftBoundaryWeight α (uIn t)
          (u 0 m.leftBoundary t) (p 0 m.leftBoundary t) * aTilde m.leftBoundary) +
        (∫ _ in (0 : ℝ)..T, (0 : ℝ) * aTilde m.rightBoundary) := rfl

private lemma isElemC1_add_smul {xL xR : ℝ} {a aT : ℝ → ℝ}
    (ha : IsElemC1 xL xR a) (haT : IsElemC1 xL xR aT) (ε : ℝ) :
    IsElemC1 xL xR (fun x ↦ a x + ε * aT x) :=
  ⟨fun x hx ↦ (ha.1 x hx).add ((haT.1 x hx).const_mul ε),
    (ha.2.add (haT.2.const_mul ε)).congr fun x hx ↦ deriv_add_smul (ha.1 x hx) (haT.1 x hx)⟩

/-- Exact directional derivative `L_a(a, u_h, p_h)(ã)` of `advLagrangian` with respect to `a`
(corrected Eq. (22), lines 1159--1184). -/
theorem adv_lagrangian_var_a_eq {M : ℕ} (m : Mesh1D M) {T : ℝ} (hT : 0 ≤ T) (α : ℝ)
    (Q : Fin (M + 1) → (ℝ → ℝ) → ℝ) [IsLinearQuad m Q] {jOmega jGamma r r' : ℝ → ℝ → ℝ}
    (hr_cont : ContinuousOn (fun z : ℝ × ℝ ↦ r z.1 z.2)
      (Set.Icc m.leftBoundary m.rightBoundary ×ˢ Set.univ))
    (hr'_cont : ContinuousOn (fun z : ℝ × ℝ ↦ r' z.1 z.2)
      (Set.Icc m.leftBoundary m.rightBoundary ×ˢ Set.univ))
    (hr_deriv : ∀ x ∈ Set.Icc m.leftBoundary m.rightBoundary, ∀ y : ℝ, HasDerivAt (r x) (r' x y) y)
    {a aTilde uIn : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {u p : Fin (M + 1) → ℝ → ℝ → ℝ}
    (ha : ∀ e : Fin (M + 1), IsElemC1 (m.elemLeft e) (m.elemRight e) a)
    (haT : ∀ e : Fin (M + 1), IsElemC1 (m.elemLeft e) (m.elemRight e) aTilde)
    (hu : ∀ e : Fin (M + 1), IsRectC1 (m.elemLeft e) (m.elemRight e) T (u e))
    (hp : ∀ e : Fin (M + 1), IsRectC1 (m.elemLeft e) (m.elemRight e) T (p e))
    (hf : ∀ e : Fin (M + 1), ContinuousOn (fun z : ℝ × ℝ ↦ f z.1 z.2)
      (Set.Icc (m.elemLeft e) (m.elemRight e) ×ˢ Set.Icc 0 T))
    (huIn : ContinuousOn uIn (Set.Icc 0 T)) :
    HasDerivAt
      (fun ε ↦ advLagrangian m T α Q jOmega jGamma r (fun x ↦ a x + ε * aTilde x) uIn f u p)
      ((∑ e : Fin (M + 1), Q e (fun x ↦ r' x (a x) * aTilde x)) +
        (∫ t in (0 : ℝ)..T, ∑ e : Fin (M + 1),
          Q e (fun x ↦ p e x t * deriv (fun y ↦ aTilde y * u e y t) x)) +
        (∑ i : Fin M, ∫ t in (0 : ℝ)..T, advGradInteriorWeight α
          (u i.castSucc (m.interiorNode i) t) (u i.succ (m.interiorNode i) t)
          (p i.castSucc (m.interiorNode i) t) (p i.succ (m.interiorNode i) t) *
          aTilde (m.interiorNode i)) +
        (∫ t in (0 : ℝ)..T, advGradLeftBoundaryWeight α (uIn t)
          (u 0 m.leftBoundary t) (p 0 m.leftBoundary t) * aTilde m.leftBoundary) +
        (∫ _ in (0 : ℝ)..T, (0 : ℝ) * aTilde m.rightBoundary)) 0 := by
  have hr_term : HasDerivAt (fun ε ↦ ∑ e : Fin (M + 1), Q e (fun x ↦ r x (a x + ε * aTilde x)))
      (∑ e : Fin (M + 1), Q e (fun x ↦ r' x (a x) * aTilde x)) 0 := by
    refine HasDerivAt.fun_sum fun e _ ↦ ?_
    have hZ : ContinuousOn (fun z : ℝ × ℝ ↦ a z.1 + z.2 * aTilde z.1)
        (Set.Icc (m.elemLeft e) (m.elemRight e) ×ˢ Set.Icc (-1 : ℝ) 1) :=
      ((isElemC1_continuousOn (ha e)).comp continuousOn_fst fun z (hz : z ∈ Set.Icc (m.elemLeft e)
        (m.elemRight e) ×ˢ Set.Icc (-1 : ℝ) 1) ↦ hz.1).add
        (continuousOn_snd.mul ((isElemC1_continuousOn (haT e)).comp continuousOn_fst fun z
          (hz : z ∈ Set.Icc (m.elemLeft e) (m.elemRight e) ×ˢ Set.Icc (-1 : ℝ) 1) ↦ hz.1))
    simpa only [zero_mul, add_zero] using hasDerivAt_quad_time (m := m) (Q := Q) e (a := -1)
      (b := 1) (t := 0) ⟨by norm_num, by norm_num⟩ (F := fun x s ↦ r x (a x + s * aTilde x))
      (Ft := fun x s ↦ r' x (a x + s * aTilde x) * aTilde x)
      (hr_cont.comp (f := fun z : ℝ × ℝ ↦ (z.1, a z.1 + z.2 * aTilde z.1))
        (continuousOn_fst.prodMk hZ) fun z (hz : z ∈ Set.Icc (m.elemLeft e) (m.elemRight e) ×ˢ
          Set.Icc (-1 : ℝ) 1) ↦ ⟨m.elem_subset_domain e hz.1, Set.mem_univ _⟩)
      ((hr'_cont.comp (f := fun z : ℝ × ℝ ↦ (z.1, a z.1 + z.2 * aTilde z.1))
        (continuousOn_fst.prodMk hZ) fun z (hz : z ∈ Set.Icc (m.elemLeft e) (m.elemRight e) ×ˢ
          Set.Icc (-1 : ℝ) 1) ↦ ⟨m.elem_subset_domain e hz.1, Set.mem_univ _⟩).mul
        ((isElemC1_continuousOn (haT e)).comp continuousOn_fst fun z (hz : z ∈ Set.Icc
          (m.elemLeft e) (m.elemRight e) ×ˢ Set.Icc (-1 : ℝ) 1) ↦ hz.1))
      fun x hx s _ ↦ by
        simpa [Function.comp_def] using (hr_deriv x (m.elem_subset_domain e hx)
          (a x + s * aTilde x)).comp s (hasDerivAt_const_add_mul (a x) (aTilde x) s)
  have hvol_pde := quad_time_sum_affine m hT Q
    (A := fun e x t ↦ (deriv (fun s ↦ u e x s) t + deriv (fun y ↦ a y * u e y t) x - f x t) *
      p e x t)
    (B := fun e x t ↦ p e x t * deriv (fun y ↦ aTilde y * u e y t) x)
    (fun ε e x t ↦ (deriv (fun s ↦ u e x s) t +
      deriv (fun y ↦ (a y + ε * aTilde y) * u e y t) x - f x t) * p e x t)
    (fun e ↦ (((hu e).2.2.1.add (isRectC1_flux (ha e) (hu e)).2.2.2).sub (hf e)).mul (hp e).1)
    (fun e ↦ (hp e).1.mul (isRectC1_flux (haT e) (hu e)).2.2.2)
    (fun ε e ↦ (((hu e).2.2.1.add
      (isRectC1_flux (isElemC1_add_smul (ha e) (haT e) ε) (hu e)).2.2.2).sub (hf e)).mul (hp e).1)
    (fun ε e x hx t ht ↦ by
      have h1 : DifferentiableAt ℝ (fun y ↦ a y * u e y t) x :=
        ((ha e).1 x hx).mul ((hu e).2.1 x hx t ht).2
      have h2 : DifferentiableAt ℝ (fun y ↦ aTilde y * u e y t) x :=
        ((haT e).1 x hx).mul ((hu e).2.1 x hx t ht).2
      have hd := deriv_add_smul h1 h2 (ε := ε)
      rw [show (fun y ↦ (a y + ε * aTilde y) * u e y t) =
        fun y ↦ a y * u e y t + ε * (aTilde y * u e y t) from funext fun _ ↦ by ring, hd]; ring)
  have hint_neg_eq : -(∫ t in (0 : ℝ)..T, advStrong1InteriorRHS (fun k ↦ aTilde (m.nodes k)) α
        (fun e ↦ u e (m.elemLeft e) t) (fun e ↦ u e (m.elemRight e) t)
        (fun e ↦ p e (m.elemLeft e) t) (fun e ↦ p e (m.elemRight e) t)) =
      ∑ i : Fin M, ∫ t in (0 : ℝ)..T, advGradInteriorWeight α
        (u i.castSucc (m.interiorNode i) t) (u i.succ (m.interiorNode i) t)
        (p i.castSucc (m.interiorNode i) t) (p i.succ (m.interiorNode i) t) *
        aTilde (m.interiorNode i) := by
    have hcongr : ∀ t, -advStrong1InteriorRHS (fun k ↦ aTilde (m.nodes k)) α
        (fun e ↦ u e (m.elemLeft e) t) (fun e ↦ u e (m.elemRight e) t)
        (fun e ↦ p e (m.elemLeft e) t) (fun e ↦ p e (m.elemRight e) t) =
        ∑ i : Fin M, advGradInteriorWeight α
          (u i.castSucc (m.interiorNode i) t) (u i.succ (m.interiorNode i) t)
          (p i.castSucc (m.interiorNode i) t) (p i.succ (m.interiorNode i) t) *
          aTilde (m.interiorNode i) := fun t ↦ by
      rw [advStrong1InteriorRHS_eq_faceSum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Mesh1D.elemRight_castSucc_eq_interiorNode, Mesh1D.elemLeft_succ_eq_interiorNode,
        Mesh1D.interiorNode_def, advGradInteriorWeight_apply, jump1D_pos_one, mean1D_apply]; ring
    rw [← intervalIntegral.integral_neg]; simp_rw [hcongr]
    refine intervalIntegral.integral_finsetSum fun i _ ↦
      ContinuousOn.intervalIntegrable_of_Icc hT ?_
    have huL := traceR_continuousOn m hu i.castSucc; have huR := traceL_continuousOn m hu i.succ
    have hpL := traceR_continuousOn m hp i.castSucc; have hpR := traceL_continuousOn m hp i.succ
    simp only [Mesh1D.elemRight_castSucc_eq_interiorNode,
      Mesh1D.elemLeft_succ_eq_interiorNode] at huL huR hpL hpR
    simp only [advGradInteriorWeight_apply, jump1D_pos_one, mean1D_apply]
    exact (((((continuousOn_const.mul (huL.sub huR)).mul (hpL.sub hpR)).add
      ((huL.sub huR).mul ((hpL.add hpR).div_const 2))).neg).mul continuousOn_const)
  have hbc_grad_eq : -(∫ t in (0 : ℝ)..T, advStrong1LeftBCRHS (aTilde m.leftBoundary) α (uIn t)
        (u 0 m.leftBoundary t) (p 0 m.leftBoundary t)) =
      ∫ t in (0 : ℝ)..T, advGradLeftBoundaryWeight α (uIn t)
        (u 0 m.leftBoundary t) (p 0 m.leftBoundary t) * aTilde m.leftBoundary := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      simp only [advStrong1LeftBCRHS_def, advGradLeftBoundaryWeight_apply]; ring
  have h_eq : (fun ε ↦ advLagrangian m T α Q jOmega jGamma r
      (fun x ↦ a x + ε * aTilde x) uIn f u p) =
      (fun ε ↦ (advCostFunctional m T Q jOmega jGamma r a u -
          ∑ e : Fin (M + 1), Q e (fun x ↦ r x (a x)) +
          ∑ e : Fin (M + 1), Q e (fun x ↦ r x (a x + ε * aTilde x))) +
        ((∫ t in (0 : ℝ)..T, ∑ e : Fin (M + 1), Q e (fun x ↦
            (deriv (fun s ↦ u e x s) t + deriv (fun y ↦ a y * u e y t) x - f x t) * p e x t)) -
          (∫ t in (0 : ℝ)..T, advStrong1InteriorRHS (fun k ↦ a (m.nodes k)) α
            (fun e ↦ u e (m.elemLeft e) t) (fun e ↦ u e (m.elemRight e) t)
            (fun e ↦ p e (m.elemLeft e) t) (fun e ↦ p e (m.elemRight e) t)) -
          (∫ t in (0 : ℝ)..T, advStrong1LeftBCRHS (a m.leftBoundary) α (uIn t)
            (u 0 m.leftBoundary t) (p 0 m.leftBoundary t)) +
          ε * ((∫ t in (0 : ℝ)..T, ∑ e : Fin (M + 1),
              Q e (fun x ↦ p e x t * deriv (fun y ↦ aTilde y * u e y t) x)) +
            (∑ i : Fin M, ∫ t in (0 : ℝ)..T, advGradInteriorWeight α
              (u i.castSucc (m.interiorNode i) t) (u i.succ (m.interiorNode i) t)
              (p i.castSucc (m.interiorNode i) t) (p i.succ (m.interiorNode i) t) *
              aTilde (m.interiorNode i)) +
            (∫ t in (0 : ℝ)..T, advGradLeftBoundaryWeight α (uIn t)
              (u 0 m.leftBoundary t) (p 0 m.leftBoundary t) * aTilde m.leftBoundary) +
            (∫ _ in (0 : ℝ)..T, (0 : ℝ) * aTilde m.rightBoundary)))) := by
    ext ε; simp only [advLagrangian_def, advCostFunctional_def]
    simp_rw [advStrong1InteriorRHS_split_a, show ∀ t, advStrong1LeftBCRHS
        (a m.leftBoundary + ε * aTilde m.leftBoundary) α (uIn t) (u 0 m.leftBoundary t)
        (p 0 m.leftBoundary t) = advStrong1LeftBCRHS (a m.leftBoundary) α (uIn t)
        (u 0 m.leftBoundary t) (p 0 m.leftBoundary t) + ε * advStrong1LeftBCRHS
        (aTilde m.leftBoundary) α (uIn t) (u 0 m.leftBoundary t) (p 0 m.leftBoundary t) from
      fun t ↦ by simp only [advStrong1LeftBCRHS_def]; ring]
    rw [hvol_pde ε, intervalIntegral.integral_add (strong1Int_ii m hT α _ hu hp)
        ((strong1Int_ii m hT α _ hu hp).const_mul ε), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (strong1LeftBC_ii m hT (a m.leftBoundary) α huIn hu hp)
        ((strong1LeftBC_ii m hT (aTilde m.leftBoundary) α huIn hu hp).const_mul ε),
      intervalIntegral.integral_const_mul, ← hint_neg_eq, ← hbc_grad_eq]
    simp only [zero_mul, intervalIntegral.integral_zero]; ring
  rw [h_eq]
  convert ((hasDerivAt_const 0 _).add hr_term).add (hasDerivAt_const_add_mul _ _ 0) using 1
  simp only [zero_add, add_assoc]

private lemma fin2_lastCases_zero {α : Type*} (a : α) (f : Fin 1 → α) :
    Fin.lastCases a f 0 = f 0 := rfl
private lemma fin2_lastCases_one {α : Type*} (a : α) (f : Fin 1 → α) :
    Fin.lastCases a f 1 = a := rfl
private lemma fin2_cases_one {α : Type*} (a : α) (f : Fin 1 → α) :
    Fin.cases a f 1 = f 0 := rfl

/-- Concrete two-element mesh on `[0, 1] ∪ [1, 2]` (`M = 1`). -/
@[expose] def mesh1D_twoElem : Mesh1D 1 where
  nodes := ![0, 1, 2]
  strictMono i j hij := by fin_cases i <;> fin_cases j <;> simp_all

@[simp] theorem mesh1D_twoElem_leftBoundary : mesh1D_twoElem.leftBoundary = 0 := rfl
@[simp] theorem mesh1D_twoElem_rightBoundary : mesh1D_twoElem.rightBoundary = 2 := rfl
@[simp] theorem mesh1D_twoElem_interiorNode : mesh1D_twoElem.interiorNode 0 = 1 := rfl

/-- Sharpness counterexample 1 for Remark 1 (`α = 1` central flux). -/
theorem adv_adjstrong_inconsistent_central :
    advAdjStrongLeftBCRHS 1 1 0 1 1 = 1 / 2 ∧
      ((∑ e : Fin 2, ∫ _ in mesh1D_twoElem.elemLeft e..mesh1D_twoElem.elemRight e,
          (-(0 : ℝ) - 1 * 0 + 0) * 1) = 0 ∧
        advAdjStrongRHS (M := 1) (fun _ ↦ 1) 1 0 (-1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
          (fun _ ↦ 1) = 1 / 2) ∧
      ((∑ e : Fin 2, ∫ _ in mesh1D_twoElem.elemLeft e..mesh1D_twoElem.elemRight e,
          (-(0 : ℝ) * 1 + deriv (fun _ : ℝ ↦ (1 : ℝ)) 0 * 1 + 0 * 1)) = 0 ∧
        advAdjWeakRHS (M := 1) (fun _ ↦ 1) 1 0 (-1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
          (fun _ ↦ 1) = 1 / 2) := by
  refine ⟨by simp [advAdjStrongLeftBCRHS_def], ⟨by simp, ?_⟩, ⟨by simp [deriv_const'], ?_⟩⟩
  · simp only [advAdjStrongRHS_def, advAdjStrongLeftBCRHS_def]; rw [Fin.sum_univ_two]
    simp only [Fin.cases_zero, fin2_cases_one, fin2_lastCases_zero, fin2_lastCases_one,
      advAdjNumFlux_apply, mean1D_apply, jump1D_apply, advAdjOutflowExt_apply]; norm_num
  · simp only [advAdjWeakRHS_def, advAdjWeakLeftBCRHS_def]; rw [Fin.sum_univ_two]
    simp only [Fin.cases_zero, fin2_cases_one, fin2_lastCases_zero, fin2_lastCases_one,
      advAdjNumFlux_apply, mean1D_apply, jump1D_apply, advAdjOutflowExt_apply]; norm_num

/-- Sharpness counterexample 2 for Remark 1 (`j'_Γ(x_l) = 1 ≠ 0`). -/
theorem adv_adjstrong_inconsistent_inflow_cost :
    advAdjStrongLeftBCRHS 1 0 1 1 1 = -1 ∧
      ((∑ e : Fin 2, ∫ _ in mesh1D_twoElem.elemLeft e..mesh1D_twoElem.elemRight e,
          (-(0 : ℝ) - 1 * 0 + 0) * 1) = 0 ∧
        advAdjStrongRHS (M := 1) (fun _ ↦ 1) 0 1 (-1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
          (fun _ ↦ 1) = -1) ∧
      ((∑ e : Fin 2, ∫ _ in mesh1D_twoElem.elemLeft e..mesh1D_twoElem.elemRight e,
          (-(0 : ℝ) * 1 + deriv (fun _ : ℝ ↦ (1 : ℝ)) 0 * 1 + 0 * 1)) = 0 ∧
        advAdjWeakRHS (M := 1) (fun _ ↦ 1) 0 1 (-1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
          (fun _ ↦ 1) = -1) := by
  refine ⟨by simp [advAdjStrongLeftBCRHS_def], ⟨by simp, ?_⟩, ⟨by simp [deriv_const'], ?_⟩⟩
  · simp only [advAdjStrongRHS_def, advAdjStrongLeftBCRHS_def]; rw [Fin.sum_univ_two]
    simp only [Fin.cases_zero, fin2_cases_one, fin2_lastCases_zero, fin2_lastCases_one,
      advAdjNumFlux_apply, mean1D_apply, jump1D_apply, advAdjOutflowExt_apply]; norm_num
  · simp only [advAdjWeakRHS_def, advAdjWeakLeftBCRHS_def]; rw [Fin.sum_univ_two]
    simp only [Fin.cases_zero, fin2_cases_one, fin2_lastCases_zero, fin2_lastCases_one,
      advAdjNumFlux_apply, mean1D_apply, jump1D_apply, advAdjOutflowExt_apply]; norm_num

private lemma isRectC1_const_val (xL xR T c : ℝ) : IsRectC1 xL xR T (fun _ _ ↦ c) := by
  refine ⟨continuousOn_const, fun _ _ _ _ ↦ ⟨differentiableAt_const c, differentiableAt_const c⟩,
    ?_, ?_⟩ <;> simpa only [deriv_const'] using continuousOn_const

private lemma twoElem_var_a_const_zero (u p : Fin 2 → ℝ → ℝ → ℝ) (val : ℝ)
    (hu : ∀ e, IsRectC1 (mesh1D_twoElem.elemLeft e) (mesh1D_twoElem.elemRight e) 1 (u e))
    (hp : ∀ e, IsRectC1 (mesh1D_twoElem.elemLeft e) (mesh1D_twoElem.elemRight e) 1 (p e))
    (hval : (0 + (∫ t in (0 : ℝ)..1, ∑ e : Fin 2, exactSpatialQuad mesh1D_twoElem e
          (fun x ↦ p e x t * deriv (fun y ↦ 1 * u e y t) x)) +
        (∑ i : Fin 1, ∫ t in (0 : ℝ)..1, advGradInteriorWeight 0
          (u i.castSucc (mesh1D_twoElem.interiorNode i) t)
          (u i.succ (mesh1D_twoElem.interiorNode i) t)
          (p i.castSucc (mesh1D_twoElem.interiorNode i) t)
          (p i.succ (mesh1D_twoElem.interiorNode i) t) * 1) +
        (∫ t in (0 : ℝ)..1, advGradLeftBoundaryWeight 0 0
          (u 0 mesh1D_twoElem.leftBoundary t) (p 0 mesh1D_twoElem.leftBoundary t) * 1) +
        (∫ _ in (0 : ℝ)..1, (0 : ℝ) * 1)) = val) :
    let z : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    HasDerivAt (fun ε ↦ advLagrangian mesh1D_twoElem 1 0 (exactSpatialQuad mesh1D_twoElem)
        z z z (fun _ ↦ 1 + ε * 1) (fun _ ↦ 0) z u p) val 0 := by
  have hvar := adv_lagrangian_var_a_eq mesh1D_twoElem zero_le_one 0
    (exactSpatialQuad mesh1D_twoElem) (jOmega := fun _ _ ↦ 0) (jGamma := fun _ _ ↦ 0)
    (r := fun _ _ ↦ 0) (r' := fun _ _ ↦ 0) (uIn := fun _ ↦ 0) (f := fun _ _ ↦ 0)
    continuousOn_const continuousOn_const (fun _ _ _ ↦ hasDerivAt_const _ 0)
    (fun _ ↦ ⟨fun _ _ ↦ differentiableAt_const 1, by simpa only [deriv_const'] using
      continuousOn_const⟩)
    (fun _ ↦ ⟨fun _ _ ↦ differentiableAt_const 1, by simpa only [deriv_const'] using
      continuousOn_const⟩) hu hp (fun _ ↦ continuousOn_const) continuousOn_const
  rw [show (∑ e : Fin 2, exactSpatialQuad mesh1D_twoElem e (fun _ ↦ (0 : ℝ) * 1)) = 0 from
    by simp] at hvar
  exact hval ▸ hvar

/-- Erratum counterexample 1 for Eq. (22) (line 1180): interior-face sign flip. -/
theorem adv_grad_interior_sign_counterexample :
    let u : Fin 2 → ℝ → ℝ → ℝ := fun e _ _ ↦ if e = 0 then 1 else 0
    let p : Fin 2 → ℝ → ℝ → ℝ := fun e _ _ ↦ if e = 0 then 0 else 1
    let z : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    HasDerivAt (fun ε ↦ advLagrangian mesh1D_twoElem 1 0 (exactSpatialQuad mesh1D_twoElem)
        z z z (fun _ ↦ 1 + ε * 1) (fun _ ↦ 0) z u p) (-1) 0 ∧
      advGradPaperRHS mesh1D_twoElem 1 0 (exactSpatialQuad mesh1D_twoElem) z
        (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) u p = 1 ∧
      advGradInteriorWeight 0 1 0 0 1 = -1 ∧ advGradPaperInteriorWeight 0 1 0 0 1 = 1 := by
  intro u p z
  refine ⟨twoElem_var_a_const_zero u p (-1)
      (fun e ↦ by fin_cases e <;> exact isRectC1_const_val _ _ _ _)
      (fun e ↦ by fin_cases e <;> exact isRectC1_const_val _ _ _ _) (by
        simp [u, p, deriv_const', advGradInteriorWeight_apply, advGradLeftBoundaryWeight_apply,
          mean1D_apply]; norm_num), ?_, ?_, ?_⟩
  · simp [advGradPaperRHS_def, u, p, z, deriv_const', advGradPaperInteriorWeight_apply,
      advGradPaperLeftBoundaryWeight_apply, mean1D_apply]; norm_num
  · simp [advGradInteriorWeight_apply, mean1D_apply]; norm_num
  · simp [advGradPaperInteriorWeight_apply, mean1D_apply]; norm_num

/-- Erratum counterexample 2 for Eq. (22) (line 1181): `Γ_l` coefficient error. -/
theorem adv_grad_left_boundary_counterexample :
    let u : Fin 2 → ℝ → ℝ → ℝ := fun _ _ _ ↦ 1
    let p : Fin 2 → ℝ → ℝ → ℝ := fun _ _ _ ↦ 1
    let z : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    HasDerivAt (fun ε ↦ advLagrangian mesh1D_twoElem 1 0 (exactSpatialQuad mesh1D_twoElem)
        z z z (fun _ ↦ 1 + ε * 1) (fun _ ↦ 0) z u p) 1 0 ∧
      advGradPaperRHS mesh1D_twoElem 1 0 (exactSpatialQuad mesh1D_twoElem) z
        (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) u p = 0 ∧
      advGradLeftBoundaryWeight 0 0 1 1 = 1 ∧ advGradPaperLeftBoundaryWeight 0 0 1 1 = 0 := by
  intro u p z
  refine ⟨twoElem_var_a_const_zero u p 1 (fun _ ↦ isRectC1_const_val _ _ _ _)
      (fun _ ↦ isRectC1_const_val _ _ _ _) (by
        simp [u, p, deriv_const', advGradInteriorWeight_apply, advGradLeftBoundaryWeight_apply,
          mean1D_apply]), ?_,
    by simp [advGradLeftBoundaryWeight_apply], by simp [advGradPaperLeftBoundaryWeight_apply]⟩
  simp [advGradPaperRHS_def, u, p, z, deriv_const', advGradPaperInteriorWeight_apply,
    advGradPaperLeftBoundaryWeight_apply, mean1D_apply]

private lemma hasDerivAt_half_sq (y : ℝ) : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) y y := by
  convert ((hasDerivAt_id y).mul (hasDerivAt_id y)).div_const 2 using 1
  · funext s; simp only [Pi.mul_apply, id_eq]; ring
  · simp only [id_eq]; ring

private lemma integral_lin_ab (a b : ℝ) : ∫ x in a..b, x = (b ^ 2 - a ^ 2) / 2 := by
  simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (f := fun x ↦ x ^ 2 / 2) (f' := fun x ↦ x) (fun x _ ↦ hasDerivAt_half_sq x)
    (continuous_id.intervalIntegrable a b)).trans (by ring)

private lemma integral_t_one_sub_t : ∫ t in (0 : ℝ)..1, (1 - t) * t = 1 / 6 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (f := fun t ↦ t ^ 2 / 2 - t ^ 3 / 3) (f' := fun t ↦ (1 - t) * t) (fun t _ ↦ by
      have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t := by
        convert ((hasDerivAt_id t).mul ((hasDerivAt_id t).mul (hasDerivAt_id t))).div_const 3
          using 1
        · funext s; simp only [Pi.mul_apply, id_eq]; ring
        · simp only [Pi.mul_apply, id_eq]; ring
      exact (hasDerivAt_half_sq t).sub h3 |>.congr_deriv (by ring))
    (((continuous_const.sub continuous_id).mul continuous_id).intervalIntegrable 0 1)
  simpa using h.trans (by norm_num)

/-- Joint intended-domain witness on `mesh1D_twoElem` (`M = 1`, `[0, 1] ∪ [1, 2]`, `T = 1`,
`α = 0`, `a ≡ 1`, `u(x, t) = t`, `p(x, t) = (1 - t)(2 - x)`, `j_Ω(x, y) = y^2/2 + (x - 3) y`,
`j_Γ ≡ 0`, `r(x, a) = a^2/2`): simultaneously verifies state, weak/strong adjoint consistency,
discrete adjoint `u`-variation (under `midpointSpatialQuad`), and exact gradient `7/3`. -/
theorem witness_twoElem_state_adjoint_grad :
    let u : Fin 2 → ℝ → ℝ → ℝ := fun _ _ t ↦ t
    let p : Fin 2 → ℝ → ℝ → ℝ := fun _ x t ↦ (1 - t) * (2 - x)
    let jO : ℝ → ℝ → ℝ := fun x y ↦ y ^ 2 / 2 + (x - 3) * y
    let jO' : ℝ → ℝ → ℝ := fun x y ↦ y + (x - 3)
    let jG : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let r : ℝ → ℝ → ℝ := fun _ y ↦ y ^ 2 / 2
    (∀ t (pT : Fin 2 → ℝ → ℝ),
      (∀ e, IsElemC1 (mesh1D_twoElem.elemLeft e) (mesh1D_twoElem.elemRight e) (pT e)) →
      (∑ e : Fin 2, ∫ x in mesh1D_twoElem.elemLeft e..mesh1D_twoElem.elemRight e,
          ((1 : ℝ) + deriv (fun y ↦ 1 * u e y t) x - 1) * pT e x) =
        advStrongRHS (fun _ ↦ 1) 0 t (fun e ↦ u e (mesh1D_twoElem.elemLeft e) t)
          (fun e ↦ u e (mesh1D_twoElem.elemRight e) t)
          (fun e ↦ pT e (mesh1D_twoElem.elemLeft e))
          (fun e ↦ pT e (mesh1D_twoElem.elemRight e))) ∧
      (∀ t (uT : Fin 2 → ℝ → ℝ),
        (∀ e, IsElemC1 (mesh1D_twoElem.elemLeft e) (mesh1D_twoElem.elemRight e) (uT e)) →
        (∑ e : Fin 2, ∫ x in mesh1D_twoElem.elemLeft e..mesh1D_twoElem.elemRight e,
            ((2 - x) * uT e x + deriv (fun y ↦ 1 * uT e y) x * p e x t +
              jO' x (u e x t) * uT e x)) =
          advAdjWeakRHS (fun _ ↦ 1) 0 0 0
            (fun e ↦ p e (mesh1D_twoElem.elemLeft e) t)
            (fun e ↦ p e (mesh1D_twoElem.elemRight e) t)
            (fun e ↦ uT e (mesh1D_twoElem.elemLeft e))
            (fun e ↦ uT e (mesh1D_twoElem.elemRight e))) ∧
      HasDerivAt (fun ε ↦ advLagrangian mesh1D_twoElem 1 0 (exactSpatialQuad mesh1D_twoElem)
          jO jG r (fun x ↦ 1 + ε * x) id (fun _ _ ↦ 1) u p) (7 / 3) 0 ∧
      HasDerivAt (fun ε ↦ advLagrangian mesh1D_twoElem 1 0 (midpointSpatialQuad mesh1D_twoElem)
          jO jG r (fun _ ↦ 1) id (fun _ _ ↦ 1) (fun e x t ↦ u e x t + ε * t) p) 0 0 := by
  intro u p jO jO' jG r
  have ha : ∀ e, IsElemC1 (mesh1D_twoElem.elemLeft e) (mesh1D_twoElem.elemRight e)
      (fun _ ↦ 1) := fun _ ↦ ⟨fun _ _ ↦ differentiableAt_const 1,
    by simpa only [deriv_const'] using continuousOn_const⟩
  have haT : ∀ e, IsElemC1 (mesh1D_twoElem.elemLeft e) (mesh1D_twoElem.elemRight e) id :=
    fun _ ↦ ⟨fun _ _ ↦ differentiableAt_id,
      by rw [show deriv (id : ℝ → ℝ) = fun _ ↦ 1 from funext fun x ↦ (hasDerivAt_id x).deriv]
         exact continuousOn_const⟩
  have hu : ∀ e, IsRectC1 (mesh1D_twoElem.elemLeft e) (mesh1D_twoElem.elemRight e) 1 (u e) :=
    fun e ↦ ⟨continuousOn_snd (α := ℝ) (β := ℝ) (s :=
        Set.Icc (mesh1D_twoElem.elemLeft e) (mesh1D_twoElem.elemRight e) ×ˢ Set.Icc (0 : ℝ) 1),
      fun _ _ _ _ ↦ ⟨differentiableAt_id, differentiableAt_const _⟩,
      by rw [show (fun z : ℝ × ℝ ↦ deriv (fun s : ℝ ↦ s) z.2) = fun _ ↦ (1 : ℝ) from
           funext fun z ↦ (hasDerivAt_id z.2).deriv]; exact continuousOn_const,
      by rw [show (fun z : ℝ × ℝ ↦ deriv (fun _ : ℝ ↦ z.2) z.1) = fun _ ↦ (0 : ℝ) from
           funext fun z ↦ (hasDerivAt_const z.1 z.2).deriv]; exact continuousOn_const⟩
  have hp_t_d : ∀ x t : ℝ, deriv (fun s ↦ (1 - s) * (2 - x)) t = -(2 - x) := fun x t ↦
    ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (2 - x)).congr_deriv
      (by simp)).deriv
  have hp_x_d : ∀ x t : ℝ, deriv (fun y ↦ (1 - t) * (2 - y)) x = -(1 - t) := fun x t ↦
    ((((hasDerivAt_const x (2 : ℝ)).sub (hasDerivAt_id x)).const_mul (1 - t)).congr_deriv
      (by simp)).deriv
  have hp : ∀ e, IsRectC1 (mesh1D_twoElem.elemLeft e) (mesh1D_twoElem.elemRight e) 1 (p e) :=
    fun e ↦ ⟨(continuousOn_const.sub continuousOn_snd).mul
        (continuousOn_const.sub continuousOn_fst),
      fun x _ t _ ↦ ⟨((differentiableAt_const (1 : ℝ)).sub differentiableAt_id).mul_const (2 - x),
        ((differentiableAt_const (2 : ℝ)).sub differentiableAt_id).const_mul (1 - t)⟩,
      (continuousOn_const.sub continuousOn_fst).neg.congr fun z _ ↦ hp_t_d z.1 z.2,
      (continuousOn_const.sub continuousOn_snd).neg.congr fun z _ ↦ hp_x_d z.1 z.2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t pT _
    rw [Finset.sum_eq_zero fun e _ ↦ by simp [u, deriv_const'], advStrongRHS_def, Fin.sum_univ_two]
    simp only [Fin.cases_zero, fin2_cases_one, fin2_lastCases_zero, fin2_lastCases_one,
      advNumFlux_apply, mean1D_apply, jump1D_apply, u]; norm_num
  · intro t uT huT
    have hcon := adv_adjweak_consistent_exact mesh1D_twoElem (jGammaDR := 0) ha one_ne_zero
      (pt := fun _ x ↦ -(2 - x)) (p := fun e x ↦ p e x t) (uTilde := uT)
      (jOmegaD := fun x ↦ jO' x (u 0 x t))
      (fun e ↦ ⟨fun x _ ↦ ((differentiableAt_const (2 : ℝ)).sub differentiableAt_id).const_mul
        (1 - t), continuousOn_const.congr fun x _ ↦ hp_x_d x t⟩)
      huT (fun _ ↦ (continuousOn_const.sub continuousOn_id).neg)
      (fun _ ↦ continuousOn_const.add (continuousOn_id.sub continuousOn_const))
      (fun i ↦ by fin_cases i; rfl)
      (fun e x _ ↦ by dsimp only [p, u, jO']; rw [hp_x_d x t]; ring)
      (by simp [p, mesh1D_twoElem, Mesh1D.elemRight_def])
    simpa only [u, neg_neg] using hcon
  · have hvar := adv_lagrangian_var_a_eq mesh1D_twoElem zero_le_one 0
      (exactSpatialQuad mesh1D_twoElem) (jOmega := jO) (jGamma := jG)
      ((continuous_snd.pow 2 |>.div_const 2).continuousOn) continuous_snd.continuousOn
      (fun _ _ y ↦ hasDerivAt_half_sq y) (f := fun _ _ ↦ (1 : ℝ)) ha haT hu hp
      (fun _ ↦ continuousOn_const) continuousOn_id
    have hx_sub : ∀ a b : ℝ, ∫ x in a..b, (2 - x) = 2 * (b - a) - (b ^ 2 - a ^ 2) / 2 := fun a b ↦
      by rw [intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (2 : ℝ)) (g := fun x : ℝ ↦ x)
          (continuous_const.intervalIntegrable a b) (continuous_id.intervalIntegrable a b),
          intervalIntegral.integral_const, smul_eq_mul, integral_lin_ab]; ring
    have hvol_int : (∫ t in (0 : ℝ)..1, ∑ e : Fin 2, exactSpatialQuad mesh1D_twoElem e
        (fun x ↦ p e x t * deriv (fun y ↦ id y * u e y t) x)) = 1 / 3 := by
      simp_rw [show ∀ t, (∑ e : Fin 2, exactSpatialQuad mesh1D_twoElem e
          (fun x ↦ p e x t * deriv (fun y ↦ id y * u e y t) x)) = 2 * ((1 - t) * t) from fun t ↦ by
        have hd : ∀ x : ℝ, deriv (fun y : ℝ ↦ id y * t) x = t := fun x ↦
          (((hasDerivAt_id x).mul_const t).congr_deriv (by simp)).deriv
        simp only [exactSpatialQuad_apply, Fin.sum_univ_two, u, hd, p, mesh1D_twoElem,
          Mesh1D.elemLeft_def, Mesh1D.elemRight_def, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Fin.castSucc_zero, Fin.succ_zero_eq_one,
          Fin.castSucc_one, Fin.succ_one_eq_two, Matrix.vecHead]
        simp_rw [show ∀ x, (1 - t) * (2 - x) * t = ((1 - t) * t) * (2 - x) from fun _ ↦ by ring,
          intervalIntegral.integral_const_mul, hx_sub]; ring,
        intervalIntegral.integral_const_mul, integral_t_one_sub_t]; norm_num
    rw [show ((∑ e : Fin 2, exactSpatialQuad mesh1D_twoElem e (fun x ↦ 1 * id x)) +
        (∫ t in (0 : ℝ)..1, ∑ e : Fin 2, exactSpatialQuad mesh1D_twoElem e
          (fun x ↦ p e x t * deriv (fun y ↦ id y * u e y t) x)) + _ + _ + _) = 7 / 3 from by
      have hr_id : (∑ e : Fin 2, exactSpatialQuad mesh1D_twoElem e (fun x ↦ (1 : ℝ) * id x)) =
          2 := by
        simp only [exactSpatialQuad_apply, id_eq, one_mul, Fin.sum_univ_two, mesh1D_twoElem,
          Mesh1D.elemLeft_def, Mesh1D.elemRight_def, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Fin.castSucc_zero, Fin.succ_zero_eq_one,
          Fin.castSucc_one, Fin.succ_one_eq_two, Matrix.vecHead]
        rw [integral_lin_ab, integral_lin_ab]; norm_num
      rw [hr_id, hvol_int]; simp [u, advGradInteriorWeight_apply, advGradLeftBoundaryWeight_apply]
      norm_num] at hvar
    exact hvar
  · have hvar := adv_lagrangian_var_u mesh1D_twoElem zero_le_one 0
      (midpointSpatialQuad mesh1D_twoElem) (jOmega := jO) (jOmega' := jO')
      (jGamma := jG) (jGamma' := jG) (r := r)
      (((continuous_snd : Continuous fun z : ℝ × ℝ ↦ z.2).pow 2 |>.div_const 2).add
        (((continuous_fst : Continuous fun z : ℝ × ℝ ↦ z.1).sub continuous_const).mul
          continuous_snd)).continuousOn
      ((continuous_snd : Continuous fun z : ℝ × ℝ ↦ z.2).add
        ((continuous_fst : Continuous fun z : ℝ × ℝ ↦ z.1).sub continuous_const)).continuousOn
      (fun x _ y ↦ ((hasDerivAt_half_sq y).add
        (((hasDerivAt_id y).const_mul (x - 3)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl))).congr_deriv (by simp [jO']))
      continuous_const continuous_const (fun y ↦ hasDerivAt_const y (0 : ℝ))
      continuous_const continuous_const (fun y ↦ hasDerivAt_const y (0 : ℝ))
      (f := fun _ _ ↦ (1 : ℝ)) ha one_ne_zero (by norm_num) hu hu (fun _ _ _ ↦ rfl) hp
      (fun _ ↦ continuousOn_const) continuousOn_id
    have hvol : (∫ t in (0 : ℝ)..1, ∑ e : Fin 2, midpointSpatialQuad mesh1D_twoElem e
        (fun x ↦ (-deriv (fun s ↦ p e x s) t) * u e x t +
          deriv (fun y ↦ 1 * u e y t) x * p e x t + jO' x (u e x t) * u e x t)) = -1 / 3 := by
      simp_rw [show ∀ t, (∑ e : Fin 2, midpointSpatialQuad mesh1D_twoElem e
          (fun x ↦ (-deriv (fun s ↦ p e x s) t) * u e x t +
            deriv (fun y ↦ 1 * u e y t) x * p e x t + jO' x (u e x t) * u e x t)) =
          -2 * ((1 - t) * t) from fun t ↦ by
        simp only [midpointSpatialQuad_apply, Fin.sum_univ_two, p, u, jO', hp_t_d, deriv_const',
          mesh1D_twoElem, Mesh1D.elemLeft_def, Mesh1D.elemRight_def, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Fin.castSucc_zero,
          Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two, Matrix.vecHead]; ring,
        intervalIntegral.integral_const_mul, integral_t_one_sub_t]; norm_num
    have hadj : (∫ t in (0 : ℝ)..1, advAdjWeakRHS (fun _ ↦ 1) 0 (jG 0 (u 0 0 t)) (jG 2 (u 1 2 t))
        (fun e ↦ p e (mesh1D_twoElem.elemLeft e) t) (fun e ↦ p e (mesh1D_twoElem.elemRight e) t)
        (fun e ↦ u e (mesh1D_twoElem.elemLeft e) t)
        (fun e ↦ u e (mesh1D_twoElem.elemRight e) t)) = -1 / 3 := by
      simp_rw [show ∀ t, advAdjWeakRHS (fun _ ↦ 1) 0 (jG 0 (u 0 0 t)) (jG 2 (u 1 2 t))
          (fun e ↦ p e (mesh1D_twoElem.elemLeft e) t) (fun e ↦ p e (mesh1D_twoElem.elemRight e) t)
          (fun e ↦ u e (mesh1D_twoElem.elemLeft e) t)
          (fun e ↦ u e (mesh1D_twoElem.elemRight e) t) = -2 * ((1 - t) * t) from fun t ↦ by
        simp only [advAdjWeakRHS_def, advAdjWeakLeftBCRHS_def]; rw [Fin.sum_univ_two]
        simp only [Fin.cases_zero, fin2_cases_one, fin2_lastCases_zero, fin2_lastCases_one,
          advAdjNumFlux_apply, mean1D_apply, jump1D_apply, advAdjOutflowExt_apply, p, u, jG,
          mesh1D_twoElem, Mesh1D.elemLeft_def, Mesh1D.elemRight_def, Matrix.cons_val_zero,
          Matrix.cons_val_one, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one]; ring,
        intervalIntegral.integral_const_mul, integral_t_one_sub_t]; norm_num
    rw [show (∑ e : Fin 2, midpointSpatialQuad mesh1D_twoElem e (fun x ↦ p e x 1 * u e x 1)) = 0
      from by simp [p], hvol, hadj] at hvar
    simpa only [jG, zero_add, sub_self] using hvar

end

end DiscreteGradientAndErrata

end Papers.arxiv_1311_6900.Advection
