module

public import Papers.arxiv_1311_6900.MaxwellAdjoint

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Discretely Exact Adjoint Gradients and Witnesses for DG-Discretized Maxwell's Equations

Formalization of the discrete adjoint gradient identities (Eqs. (44a)–(44b), Remark 5) and
concrete mesh witnesses from Section 3.3 (*Maxwell's equations*) of L. C. Wilcox, G. Stadler,
T. Bui-Thanh, and O. Ghattas, *Discretely exact derivatives for hyperbolic PDE-constrained
optimization problems discretized by the discontinuous Galerkin method* (`arXiv:1311.6900v1`,
`dggradient_clean.tex`, lines 1630–1665; public domain dedication
`http://creativecommons.org/publicdomain/`).

All results are proven under standard Lean axioms building on `Papers.arxiv_1311_6900.Maxwell`
and `Papers.arxiv_1311_6900.MaxwellAdjoint`.

## Main declarations

- **Discrete adjoint gradients (Eqs. (44a)–(44b), Remark 5, lines 1646–1664)**:
  `maxwell_grad_eq`, `maxwell_grad_repaired_eq`, `maxwell_reduced_grad_eq` (showing no
  element-boundary jump terms enter the boundary-control gradient because `J_s` enters linearly).
- **Concrete mesh witnesses & sign counterexample**: `witnessMesh`, `witnessMesh_valid`,
  `odeWitnessMesh`, `maxwell_adjweak_paper_sign_counterexample`.

## Formalization Notes

- Line 1648 (Eq. (44a)) omits `dt` in the first time-boundary integral.
- Line 1603 (Eq. (40)) prints `-∫_Ω j'_Ω(E_h) · Ẽ_h dx` on the RHS while keeping `+μ G_t`,
  `+ε F_t` on the LHS and `+g · J̃_s` in Eq. (44a); consistency with
  `L = J̃ + LHS_strong - RHS_strong` and Eq. (44) requires `+∫_Ω j'_Ω(E_h) · Ẽ_h dx`.
- Differentiating the printed ghost state `H⁺ = -H⁻ + 2 J_s` (Eq. (38a)) yields Eq. (44b)
  (`maxwell_grad_eq`), whereas differentiating the repaired ghost state
  `H⁺ = -H⁻ + 2 (n⁻ × J_s)` enforcing `n⁻ × H⁻ = -J_s` yields the companion gradient
  `g_repaired = -n⁻ × (n⁻ × F_h) + (1 / Y) (n⁻ × G_h)` (`maxwell_grad_repaired_eq`).
-/

public section

namespace Papers.arxiv_1311_6900.Maxwell

open MeasureTheory Set
open scoped ContDiff Gradient InnerProductSpace Interval Topology
private lemma continuousOn_sum_pt {ι : Type*} {s : Set ℝ} (S : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ S, ContinuousOn (f i) s) : ContinuousOn (fun t ↦ ∑ i ∈ S, f i t) s := by
  classical induction S using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a S)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma continuousOn_smul_pt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) {f : ℝ → E} {s : Set ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (fun t ↦ c • f t) s := hf.const_smul c
private lemma continuousOn_mul_pt (c : ℝ) {f : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (fun t ↦ c * f t) s := continuousOn_const.mul hf

private noncomputable def cross3CLM (n : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := cross3 n, map_add' := cross3_add_right n, map_smul' := fun c v ↦ by simp }
private lemma continuousOn_cross3 {n : EuclideanSpace ℝ (Fin 3)}
    {f : ℝ → EuclideanSpace ℝ (Fin 3)} {s : Set ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (fun t ↦ cross3 n (f t)) s := (cross3CLM n).continuous.comp_continuousOn hf

private lemma hasDerivAt_cost_node (f : EuclideanSpace ℝ (Fin 3) → ℝ) (hf : ContDiff ℝ 1 f)
    (T : ℝ) (u utilde : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (hu_cont : ContinuousOn (u x) (uIcc 0 T))
    (hut_cont : ContinuousOn (utilde x) (uIcc 0 T)) :
    HasDerivAt (fun s : ℝ ↦ ∫ t in (0 : ℝ)..T, f (u x t + s • utilde x t))
      (∫ t in (0 : ℝ)..T, ⟪gradient f (u x t), utilde x t⟫_ℝ) 0 := by
  let F : ℝ → ℝ → ℝ := fun s t ↦ f (u x t + s • utilde x t)
  have harg : ContinuousOn (fun p : ℝ × ℝ ↦ u x p.2 + p.1 • utilde x p.2)
      (Set.univ ×ˢ uIcc 0 T) :=
    (hu_cont.comp continuousOn_snd Set.mapsTo_snd_prod).add
      (continuousOn_fst.smul (hut_cont.comp continuousOn_snd Set.mapsTo_snd_prod))
  have hF₁ : ContinuousOn F.uncurry (Set.univ ×ˢ uIcc 0 T) := hf.continuous.comp_continuousOn harg
  have hF₂ : ∀ t ∈ uIcc 0 T, DifferentiableOn ℝ (fun s ↦ F s t) Set.univ := fun t _ ↦
    ((hf.differentiable one_ne_zero).comp
      (differentiable_const _ |>.add (differentiable_id.smul_const (utilde x t)))).differentiableOn
  have hfderiv_eq (s t : ℝ) : fderiv ℝ (fun y ↦ F y t) s =
      (fderiv ℝ f (u x t + s • utilde x t)).comp
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (utilde x t)) :=
    ((hf.differentiable one_ne_zero _).hasFDerivAt.comp s
      (((hasFDerivAt_id s).smul_const (utilde x t)).const_add (u x t))).fderiv
  have hF₃ : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (fun y ↦ F y p.2) p.1)
      (Set.univ ×ˢ uIcc 0 T) := by
    rw [show (fun p : ℝ × ℝ ↦ fderiv ℝ (fun y ↦ F y p.2) p.1) = fun p ↦
        (fderiv ℝ f (u x p.2 + p.1 • utilde x p.2)).comp
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (utilde x p.2)) from
        funext fun p ↦ hfderiv_eq p.1 p.2]
    exact (ContinuousLinearMap.compL ℝ ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).continuous₂.comp_continuousOn
      (((hf.continuous_fderiv one_ne_zero).comp_continuousOn harg).prodMk
        ((ContinuousLinearMap.smulRightL ℝ ℝ (EuclideanSpace ℝ (Fin 3))
          (ContinuousLinearMap.id ℝ ℝ)).continuous.comp_continuousOn
          (hut_cont.comp continuousOn_snd Set.mapsTo_snd_prod)))
  have hda := (intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (μ := volume) (x₀ := (0 : ℝ)) (a := 0) (b := T) Filter.univ_mem hF₁ hF₂ hF₃).hasDerivAt
  have hint_f : IntervalIntegrable (fun t ↦ fderiv ℝ (fun y ↦ F y t) 0) volume 0 T :=
    ContinuousOn.intervalIntegrable
      (hF₃.comp (continuous_const.prodMk continuous_id).continuousOn fun _ ht ↦ ⟨trivial, ht⟩)
  rw [ContinuousLinearMap.intervalIntegral_apply hint_f (1 : ℝ)] at hda
  refine hda.congr_deriv (intervalIntegral.integral_congr fun t _ ↦ ?_)
  rw [hfderiv_eq 0 t, zero_smul, add_zero, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul,
    ← toDual_gradient, InnerProductSpace.toDual_apply_apply]

private lemma intervalIntegrable_sum_pt {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i ∈ S, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ S, f i t) volume a b := by
  classical induction S using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | @insert i S hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i S)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_quad_sum {ι : Type*} [Fintype ι] (Q : ι → SpatialQuad) (T : ℝ)
    (g : ι → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (hg : ∀ i k, IntervalIntegrable (g i ((Q i).points k)) volume 0 T) :
    (∫ t in (0 : ℝ)..T, ∑ i : ι, (Q i).eval fun x ↦ g i x t) =
      ∑ i : ι, ∑ k : Fin (Q i).numNodes, (Q i).weights k *
        ∫ t in (0 : ℝ)..T, g i ((Q i).points k) t := by
  have hi (i : ι) : IntervalIntegrable (fun t ↦ ∑ k : Fin (Q i).numNodes,
      (Q i).weights k * g i ((Q i).points k) t) volume 0 T :=
    intervalIntegrable_sum_pt Finset.univ _ fun k _ ↦ (hg i k).const_mul ((Q i).weights k)
  simp only [SpatialQuad.eval_apply]
  rw [intervalIntegral.integral_finsetSum (s := Finset.univ)
    (f := fun i t ↦ ∑ k : Fin (Q i).numNodes, (Q i).weights k * g i ((Q i).points k) t)
    fun i _ ↦ hi i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum (s := Finset.univ)
    (f := fun k t ↦ (Q i).weights k * g i ((Q i).points k) t) fun k _ ↦ (hg i k).const_mul _]
  exact Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _

private lemma hasDerivAt_quad_cost_sum {ι : Type*} [Fintype ι] (Q : ι → SpatialQuad)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (hf : ContDiff ℝ 1 f) (T : ℝ)
    (u utilde : ι → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (hu : ∀ i k, ContinuousOn (u i ((Q i).points k)) (uIcc 0 T))
    (hut : ∀ i k, ContinuousOn (utilde i ((Q i).points k)) (uIcc 0 T)) :
    HasDerivAt (fun s : ℝ ↦ ∫ t in (0 : ℝ)..T, ∑ i : ι, (Q i).eval fun x ↦
        f (u i x t + s • utilde i x t))
      (∫ t in (0 : ℝ)..T, ∑ i : ι, (Q i).eval fun x ↦
        ⟪gradient f (u i x t), utilde i x t⟫_ℝ) 0 := by
  have hcg (i : ι) (k : Fin (Q i).numNodes) : ContinuousOn (fun t ↦
      ⟪gradient f (u i ((Q i).points k) t), utilde i ((Q i).points k) t⟫_ℝ) (uIcc 0 T) :=
    (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.comp
      (hf.continuous_fderiv one_ne_zero)).comp_continuousOn (hu i k)).inner (hut i k)
  have hi_s (s : ℝ) : (∫ t in (0 : ℝ)..T, ∑ i : ι, (Q i).eval fun x ↦
      f (u i x t + s • utilde i x t)) = ∑ i : ι, ∑ k : Fin (Q i).numNodes,
      (Q i).weights k * ∫ t in (0 : ℝ)..T, f (u i ((Q i).points k) t +
        s • utilde i ((Q i).points k) t) :=
    integral_quad_sum Q T (fun i x t ↦ f (u i x t + s • utilde i x t)) fun i k ↦
      (hf.continuous.comp_continuousOn ((hu i k).add (continuousOn_smul_pt s (hut i k)))
        |>.intervalIntegrable)
  rw [funext hi_s, integral_quad_sum Q T
      (fun i x t ↦ ⟪gradient f (u i x t), utilde i x t⟫_ℝ) fun i k ↦ (hcg i k).intervalIntegrable]
  exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun k _ ↦
    (hasDerivAt_cost_node f hf T (u i) (utilde i) ((Q i).points k) (hu i k) (hut i k)).const_mul _

private lemma maxwellStrongResidualAt_Js_linear (M : MaxwellMesh) (hmat : IsValidMaxwellMaterial M)
    (Js Jtilde : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (H E G F : DGField3 M) (s t : ℝ) :
    maxwellStrongResidualAt M (fun x τ ↦ Js x τ + s • Jtilde x τ) H E G F t =
      maxwellStrongResidualAt M Js H E G F t +
        s * ∑ b : Fin M.numBdyFaces, (M.bdyQuad b).eval fun x ↦
          ⟪maxwellBoundaryGrad (M.bdyNormal b x) (elemY M (M.bdyElem b) x)
            (G (M.bdyElem b) x t) (F (M.bdyElem b) x t), Jtilde x t⟫_ℝ := by
  simp only [maxwellStrongResidualAt_def, maxwellStateRhsAt_def]
  have hbdy : -maxwellStateBdyRhsAt M (fun x τ ↦ Js x τ + s • Jtilde x τ) H E G F t =
      -maxwellStateBdyRhsAt M Js H E G F t + s * ∑ b : Fin M.numBdyFaces, (M.bdyQuad b).eval
        fun x ↦ ⟪maxwellBoundaryGrad (M.bdyNormal b x) (elemY M (M.bdyElem b) x)
          (G (M.bdyElem b) x t) (F (M.bdyElem b) x t), Jtilde x t⟫_ℝ := by
    simp only [maxwellStateBdyRhsAt_def, SpatialQuad.eval_apply, Finset.mul_sum]
    simp_rw [← Finset.sum_neg_distrib]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let x := (M.bdyQuad b).points k; let e := M.bdyElem b
    have hYZ := conductance_mul_impedance (hmat e x).1 (hmat e x).2
    have h1 := maxwell_boundary_face_duality (M.bdyNormal b x) hYZ (H e x t) (E e x t)
      (Js x t + s • Jtilde x t) (G e x t) (F e x t)
    have h2 := maxwell_boundary_face_duality (M.bdyNormal b x) hYZ (H e x t) (E e x t)
      (Js x t) (G e x t) (F e x t)
    rw [inner_add_right, inner_smul_right] at h1
    rw [← elemY_def M e x, ← elemZ_def M e x] at h1 h2
    have hdiff : -maxwellFaceStrongTerm (M.bdyNormal b x) (elemY M e x) (elemY M e x)
        (elemZ M e x) (elemZ M e x) (H e x t) (maxwellBoundaryHPlus (H e x t)
          (Js x t + s • Jtilde x t)) (E e x t) (maxwellBoundaryEPlus (E e x t))
        (G e x t) (F e x t) =
        -maxwellFaceStrongTerm (M.bdyNormal b x) (elemY M e x) (elemY M e x) (elemZ M e x)
          (elemZ M e x) (H e x t) (maxwellBoundaryHPlus (H e x t) (Js x t))
          (E e x t) (maxwellBoundaryEPlus (E e x t)) (G e x t) (F e x t) +
        s * ⟪maxwellBoundaryGrad (M.bdyNormal b x) (elemY M e x) (G e x t) (F e x t),
          Jtilde x t⟫_ℝ := by linarith
    have hmul : (M.bdyQuad b).weights k * -maxwellFaceStrongTerm (M.bdyNormal b x) (elemY M e x)
        (elemY M e x) (elemZ M e x) (elemZ M e x) (H e x t) (maxwellBoundaryHPlus (H e x t)
          (Js x t + s • Jtilde x t)) (E e x t) (maxwellBoundaryEPlus (E e x t))
        (G e x t) (F e x t) =
        (M.bdyQuad b).weights k * -maxwellFaceStrongTerm (M.bdyNormal b x) (elemY M e x)
          (elemY M e x) (elemZ M e x) (elemZ M e x) (H e x t) (maxwellBoundaryHPlus (H e x t)
            (Js x t)) (E e x t) (maxwellBoundaryEPlus (E e x t)) (G e x t) (F e x t) +
        s * ((M.bdyQuad b).weights k * ⟪maxwellBoundaryGrad (M.bdyNormal b x) (elemY M e x)
          (G e x t) (F e x t), Jtilde x t⟫_ℝ) := by rw [hdiff]; ring
    simpa [mul_neg] using hmul
  linarith

theorem maxwell_grad_eq (M : MaxwellMesh) (hmat : IsValidMaxwellMaterial M)
    (jOmega r : EuclideanSpace ℝ (Fin 3) → ℝ) (hr : ContDiff ℝ 1 r) (T : ℝ)
    (Js Jtilde : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (H E G F : DGField3 M)
    (hJs_cont : ∀ b k, ContinuousOn (fun t ↦ Js ((M.bdyQuad b).points k) t) (uIcc 0 T))
    (hJt_cont : ∀ b k, ContinuousOn (fun t ↦ Jtilde ((M.bdyQuad b).points k) t) (uIcc 0 T))
    (hG_bdy : ∀ b k, ContinuousOn (G (M.bdyElem b) ((M.bdyQuad b).points k)) (uIcc 0 T))
    (hF_bdy : ∀ b k, ContinuousOn (F (M.bdyElem b) ((M.bdyQuad b).points k)) (uIcc 0 T))
    (hres_int : IntervalIntegrable (maxwellStrongResidualAt M Js H E G F) volume 0 T) :
    HasDerivAt (fun s : ℝ ↦ maxwellLagrangian M jOmega r T
        (fun x t ↦ Js x t + s • Jtilde x t) H E G F)
      (∫ t in (0 : ℝ)..T, maxwellGradIntegrandAt M r Js G F Jtilde t) 0 := by
  have hcost_da : HasDerivAt (fun s : ℝ ↦ maxwellCost M jOmega r T
        (fun x t ↦ Js x t + s • Jtilde x t) E)
      (∫ t in (0 : ℝ)..T, ∑ b : Fin M.numBdyFaces, (M.bdyQuad b).eval fun x ↦
        ⟪gradient r (Js x t), Jtilde x t⟫_ℝ) 0 := by
    simp only [maxwellCost_def]
    exact (hasDerivAt_quad_cost_sum M.bdyQuad r hr T (fun _ ↦ Js) (fun _ ↦ Jtilde)
      (fun b k ↦ hJs_cont b k) (fun b k ↦ hJt_cont b k)).const_add _
  have hg_cont : ContinuousOn (fun t ↦ ∑ b : Fin M.numBdyFaces, (M.bdyQuad b).eval fun x ↦
      ⟪maxwellBoundaryGrad (M.bdyNormal b x) (elemY M (M.bdyElem b) x)
        (G (M.bdyElem b) x t) (F (M.bdyElem b) x t), Jtilde x t⟫_ℝ) (uIcc 0 T) :=
    continuousOn_sum_pt Finset.univ _ fun b _ ↦ continuousOn_sum_pt Finset.univ _ fun k _ ↦
      continuousOn_mul_pt _ (((continuousOn_cross3 (hF_bdy b k)).add
        (continuousOn_smul_pt _ (continuousOn_cross3 (continuousOn_cross3
          (hG_bdy b k))))).inner (hJt_cont b k))
  have hres_eq : (fun s : ℝ ↦ ∫ t in (0 : ℝ)..T, maxwellStrongResidualAt M
        (fun x t ↦ Js x t + s • Jtilde x t) H E G F t) =
      fun s : ℝ ↦ (∫ t in (0 : ℝ)..T, maxwellStrongResidualAt M Js H E G F t) +
        s * ∫ t in (0 : ℝ)..T, ∑ b : Fin M.numBdyFaces, (M.bdyQuad b).eval fun x ↦
          ⟪maxwellBoundaryGrad (M.bdyNormal b x) (elemY M (M.bdyElem b) x)
            (G (M.bdyElem b) x t) (F (M.bdyElem b) x t), Jtilde x t⟫_ℝ := by
    ext s; simp only [maxwellStrongResidualAt_Js_linear M hmat Js Jtilde H E G F]
    rw [intervalIntegral.integral_add hres_int (hg_cont.intervalIntegrable.const_mul s),
      intervalIntegral.integral_const_mul]
  have hres_da : HasDerivAt (fun s : ℝ ↦ ∫ t in (0 : ℝ)..T, maxwellStrongResidualAt M
        (fun x t ↦ Js x t + s • Jtilde x t) H E G F t)
      (∫ t in (0 : ℝ)..T, ∑ b : Fin M.numBdyFaces, (M.bdyQuad b).eval fun x ↦
        ⟪maxwellBoundaryGrad (M.bdyNormal b x) (elemY M (M.bdyElem b) x)
          (G (M.bdyElem b) x t) (F (M.bdyElem b) x t), Jtilde x t⟫_ℝ) 0 := by
    rw [hres_eq]; simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
      (∫ t in (0 : ℝ)..T, ∑ b : Fin M.numBdyFaces, (M.bdyQuad b).eval fun x ↦
        ⟪maxwellBoundaryGrad (M.bdyNormal b x) (elemY M (M.bdyElem b) x)
          (G (M.bdyElem b) x t) (F (M.bdyElem b) x t), Jtilde x t⟫_ℝ)).const_add
      (∫ t in (0 : ℝ)..T, maxwellStrongResidualAt M Js H E G F t)
  have hr_int : IntervalIntegrable (fun t ↦ ∑ b : Fin M.numBdyFaces, (M.bdyQuad b).eval fun x ↦
      ⟪gradient r (Js x t), Jtilde x t⟫_ℝ) volume 0 T :=
    ContinuousOn.intervalIntegrable (continuousOn_sum_pt Finset.univ _ fun b _ ↦
      continuousOn_sum_pt Finset.univ _ fun k _ ↦ continuousOn_mul_pt _
        ((((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.comp
          (hr.continuous_fderiv one_ne_zero)).comp_continuousOn (hJs_cont b k)).inner
          (hJt_cont b k)))
  have hsum := hcost_da.add hres_da
  rwa [← intervalIntegral.integral_add hr_int hg_cont.intervalIntegrable] at hsum

private lemma maxwellStrongResidualAtRepaired_Js_linear (M : MaxwellMesh)
    (hmat : IsValidMaxwellMaterial M) (hnorm : ∀ b x, ‖M.bdyNormal b x‖ = 1)
    (Js Jtilde : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (H E G F : DGField3 M) (s t : ℝ) :
    maxwellStrongResidualAtRepaired M (fun x τ ↦ Js x τ + s • Jtilde x τ) H E G F t =
      maxwellStrongResidualAtRepaired M Js H E G F t +
        s * ∑ b : Fin M.numBdyFaces, (M.bdyQuad b).eval fun x ↦
          ⟪maxwellBoundaryGradRepaired (M.bdyNormal b x) (elemY M (M.bdyElem b) x)
            (G (M.bdyElem b) x t) (F (M.bdyElem b) x t), Jtilde x t⟫_ℝ := by
  simp only [maxwellStrongResidualAtRepaired_def]
  have hbdy : -maxwellStateBdyRhsAtRepaired M (fun x τ ↦ Js x τ + s • Jtilde x τ) H E G F t =
      -maxwellStateBdyRhsAtRepaired M Js H E G F t + s * ∑ b : Fin M.numBdyFaces,
        (M.bdyQuad b).eval fun x ↦
          ⟪maxwellBoundaryGradRepaired (M.bdyNormal b x) (elemY M (M.bdyElem b) x)
            (G (M.bdyElem b) x t) (F (M.bdyElem b) x t), Jtilde x t⟫_ℝ := by
    simp only [maxwellStateBdyRhsAtRepaired_def, SpatialQuad.eval_apply, Finset.mul_sum]
    simp_rw [← Finset.sum_neg_distrib]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let x := (M.bdyQuad b).points k; let e := M.bdyElem b
    have hYZ := conductance_mul_impedance (hmat e x).1 (hmat e x).2
    have h1 := maxwell_boundary_face_duality_repaired (hnorm b x) hYZ (H e x t) (E e x t)
      (Js x t + s • Jtilde x t) (G e x t) (F e x t)
    have h2 := maxwell_boundary_face_duality_repaired (hnorm b x) hYZ (H e x t) (E e x t)
      (Js x t) (G e x t) (F e x t)
    rw [inner_add_right, inner_smul_right] at h1
    rw [← elemY_def M e x, ← elemZ_def M e x] at h1 h2
    have hdiff : -maxwellFaceStrongTerm (M.bdyNormal b x) (elemY M e x) (elemY M e x)
        (elemZ M e x) (elemZ M e x) (H e x t)
        (maxwellBoundaryHPlusRepaired (M.bdyNormal b x) (H e x t) (Js x t + s • Jtilde x t))
        (E e x t) (maxwellBoundaryEPlus (E e x t)) (G e x t) (F e x t) =
        -maxwellFaceStrongTerm (M.bdyNormal b x) (elemY M e x) (elemY M e x) (elemZ M e x)
          (elemZ M e x) (H e x t)
          (maxwellBoundaryHPlusRepaired (M.bdyNormal b x) (H e x t) (Js x t))
          (E e x t) (maxwellBoundaryEPlus (E e x t)) (G e x t) (F e x t) +
        s * ⟪maxwellBoundaryGradRepaired (M.bdyNormal b x) (elemY M e x) (G e x t) (F e x t),
          Jtilde x t⟫_ℝ := by linarith
    have hmul : (M.bdyQuad b).weights k * -maxwellFaceStrongTerm (M.bdyNormal b x) (elemY M e x)
        (elemY M e x) (elemZ M e x) (elemZ M e x) (H e x t)
        (maxwellBoundaryHPlusRepaired (M.bdyNormal b x) (H e x t) (Js x t + s • Jtilde x t))
        (E e x t) (maxwellBoundaryEPlus (E e x t)) (G e x t) (F e x t) =
        (M.bdyQuad b).weights k * -maxwellFaceStrongTerm (M.bdyNormal b x) (elemY M e x)
          (elemY M e x) (elemZ M e x) (elemZ M e x) (H e x t)
          (maxwellBoundaryHPlusRepaired (M.bdyNormal b x) (H e x t) (Js x t))
          (E e x t) (maxwellBoundaryEPlus (E e x t)) (G e x t) (F e x t) +
        s * ((M.bdyQuad b).weights k * ⟪maxwellBoundaryGradRepaired (M.bdyNormal b x)
          (elemY M e x) (G e x t) (F e x t), Jtilde x t⟫_ℝ) := by rw [hdiff]; ring
    simpa [mul_neg] using hmul
  linarith

/-- Companion directional boundary-control gradient theorem for the repaired magnetic ghost state
`H⁺ = -H⁻ + 2 (n⁻ × J_s)`: differentiating `maxwellLagrangianRepaired` in direction `Jtilde`
yields `maxwellGradIntegrandAtRepaired` with kernel
`g_repaired = -n⁻ × (n⁻ × F⁻) + (1 / Y) (n⁻ × G⁻)`. -/
theorem maxwell_grad_repaired_eq (M : MaxwellMesh) (hmat : IsValidMaxwellMaterial M)
    (hnorm : ∀ b x, ‖M.bdyNormal b x‖ = 1)
    (jOmega r : EuclideanSpace ℝ (Fin 3) → ℝ) (hr : ContDiff ℝ 1 r) (T : ℝ)
    (Js Jtilde : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (H E G F : DGField3 M)
    (hJs_cont : ∀ b k, ContinuousOn (fun t ↦ Js ((M.bdyQuad b).points k) t) (uIcc 0 T))
    (hJt_cont : ∀ b k, ContinuousOn (fun t ↦ Jtilde ((M.bdyQuad b).points k) t) (uIcc 0 T))
    (hG_bdy : ∀ b k, ContinuousOn (G (M.bdyElem b) ((M.bdyQuad b).points k)) (uIcc 0 T))
    (hF_bdy : ∀ b k, ContinuousOn (F (M.bdyElem b) ((M.bdyQuad b).points k)) (uIcc 0 T))
    (hres_int : IntervalIntegrable (maxwellStrongResidualAtRepaired M Js H E G F) volume 0 T) :
    HasDerivAt (fun s : ℝ ↦ maxwellLagrangianRepaired M jOmega r T
        (fun x t ↦ Js x t + s • Jtilde x t) H E G F)
      (∫ t in (0 : ℝ)..T, maxwellGradIntegrandAtRepaired M r Js G F Jtilde t) 0 := by
  have hcost_da : HasDerivAt (fun s : ℝ ↦ maxwellCost M jOmega r T
        (fun x t ↦ Js x t + s • Jtilde x t) E)
      (∫ t in (0 : ℝ)..T, ∑ b : Fin M.numBdyFaces, (M.bdyQuad b).eval fun x ↦
        ⟪gradient r (Js x t), Jtilde x t⟫_ℝ) 0 := by
    simp only [maxwellCost_def]
    exact (hasDerivAt_quad_cost_sum M.bdyQuad r hr T (fun _ ↦ Js) (fun _ ↦ Jtilde)
      (fun b k ↦ hJs_cont b k) (fun b k ↦ hJt_cont b k)).const_add _
  have hg_cont : ContinuousOn (fun t ↦ ∑ b : Fin M.numBdyFaces, (M.bdyQuad b).eval fun x ↦
      ⟪maxwellBoundaryGradRepaired (M.bdyNormal b x) (elemY M (M.bdyElem b) x)
        (G (M.bdyElem b) x t) (F (M.bdyElem b) x t), Jtilde x t⟫_ℝ) (uIcc 0 T) :=
    continuousOn_sum_pt Finset.univ _ fun b _ ↦ continuousOn_sum_pt Finset.univ _ fun k _ ↦
      continuousOn_mul_pt _ ((((continuousOn_cross3 (continuousOn_cross3 (hF_bdy b k))).neg).add
        (continuousOn_smul_pt _ (continuousOn_cross3 (hG_bdy b k)))).inner (hJt_cont b k))
  have hres_eq : (fun s : ℝ ↦ ∫ t in (0 : ℝ)..T, maxwellStrongResidualAtRepaired M
        (fun x t ↦ Js x t + s • Jtilde x t) H E G F t) =
      fun s : ℝ ↦ (∫ t in (0 : ℝ)..T, maxwellStrongResidualAtRepaired M Js H E G F t) +
        s * ∫ t in (0 : ℝ)..T, ∑ b : Fin M.numBdyFaces, (M.bdyQuad b).eval fun x ↦
          ⟪maxwellBoundaryGradRepaired (M.bdyNormal b x) (elemY M (M.bdyElem b) x)
            (G (M.bdyElem b) x t) (F (M.bdyElem b) x t), Jtilde x t⟫_ℝ := by
    ext s
    simp only [maxwellStrongResidualAtRepaired_Js_linear M hmat hnorm Js Jtilde H E G F]
    rw [intervalIntegral.integral_add hres_int (hg_cont.intervalIntegrable.const_mul s),
      intervalIntegral.integral_const_mul]
  have hres_da : HasDerivAt (fun s : ℝ ↦ ∫ t in (0 : ℝ)..T, maxwellStrongResidualAtRepaired M
        (fun x t ↦ Js x t + s • Jtilde x t) H E G F t)
      (∫ t in (0 : ℝ)..T, ∑ b : Fin M.numBdyFaces, (M.bdyQuad b).eval fun x ↦
        ⟪maxwellBoundaryGradRepaired (M.bdyNormal b x) (elemY M (M.bdyElem b) x)
          (G (M.bdyElem b) x t) (F (M.bdyElem b) x t), Jtilde x t⟫_ℝ) 0 := by
    rw [hres_eq]; simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
      (∫ t in (0 : ℝ)..T, ∑ b : Fin M.numBdyFaces, (M.bdyQuad b).eval fun x ↦
        ⟪maxwellBoundaryGradRepaired (M.bdyNormal b x) (elemY M (M.bdyElem b) x)
          (G (M.bdyElem b) x t) (F (M.bdyElem b) x t), Jtilde x t⟫_ℝ)).const_add
      (∫ t in (0 : ℝ)..T, maxwellStrongResidualAtRepaired M Js H E G F t)
  have hr_int : IntervalIntegrable (fun t ↦ ∑ b : Fin M.numBdyFaces, (M.bdyQuad b).eval fun x ↦
      ⟪gradient r (Js x t), Jtilde x t⟫_ℝ) volume 0 T :=
    ContinuousOn.intervalIntegrable (continuousOn_sum_pt Finset.univ _ fun b _ ↦
      continuousOn_sum_pt Finset.univ _ fun k _ ↦ continuousOn_mul_pt _
        ((((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.comp
          (hr.continuous_fderiv one_ne_zero)).comp_continuousOn (hJs_cont b k)).inner
          (hJt_cont b k)))
  have hsum := hcost_da.add hres_da
  rwa [← intervalIntegral.integral_add hr_int hg_cont.intervalIntegrable] at hsum

theorem maxwell_reduced_grad_eq (M : MaxwellMesh) (hmat : IsValidMaxwellMaterial M)
    (jOmega r : EuclideanSpace ℝ (Fin 3) → ℝ) (hj : ContDiff ℝ 1 jOmega) (hr : ContDiff ℝ 1 r)
    (T : ℝ) (Js₀ Jtilde : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (H₀ E₀ Htilde Etilde G F : DGField3 M) (hreg : IsMaxwellFieldReg M T H₀ E₀ G F)
    (hvar : IsMaxwellStateVar M T Htilde Etilde)
    (hJs_cont : ∀ b k, ContinuousOn (fun t ↦ Js₀ ((M.bdyQuad b).points k) t) (uIcc 0 T))
    (hJt_cont : ∀ b k, ContinuousOn (fun t ↦ Jtilde ((M.bdyQuad b).points k) t) (uIcc 0 T))
    (hstate_sol : ∀ s : ℝ, ∀ t ∈ uIcc 0 T, maxwellStrongResidualAt M
      (fun x τ ↦ Js₀ x τ + s • Jtilde x τ) (fun e x τ ↦ H₀ e x τ + s • Htilde e x τ)
      (fun e x τ ↦ E₀ e x τ + s • Etilde e x τ) G F t = 0)
    (hFT0 : ∀ e k, G e ((M.elemQuad e).points k) T = 0 ∧ F e ((M.elemQuad e).points k) T = 0)
    (hadj_sol : ∀ t ∈ uIcc 0 T, maxwellAdjResidualAt M jOmega E₀ G F Htilde Etilde t = 0) :
    HasDerivAt (fun s : ℝ ↦ maxwellCost M jOmega r T (fun x τ ↦ Js₀ x τ + s • Jtilde x τ)
        (fun e x τ ↦ E₀ e x τ + s • Etilde e x τ))
      (∫ t in (0 : ℝ)..T, maxwellGradIntegrandAt M r Js₀ G F Jtilde t) 0 := by
  have heq_L : (fun s : ℝ ↦ maxwellCost M jOmega r T (fun x τ ↦ Js₀ x τ + s • Jtilde x τ)
      (fun e x τ ↦ E₀ e x τ + s • Etilde e x τ)) =
      fun s : ℝ ↦ maxwellLagrangian M jOmega r T (fun x τ ↦ Js₀ x τ + s • Jtilde x τ)
        (fun e x τ ↦ H₀ e x τ + s • Htilde e x τ)
        (fun e x τ ↦ E₀ e x τ + s • Etilde e x τ) G F := by
    ext s; simp only [maxwellLagrangian_def]
    rw [intervalIntegral.integral_congr (fun t ht ↦ hstate_sol s t ht),
      intervalIntegral.integral_zero, add_zero]
  rw [heq_L]
  have hres0_int : IntervalIntegrable (maxwellStrongResidualAt M Js₀ H₀ E₀ G F) volume 0 T := by
    rw [intervalIntegrable_iff]
    exact integrableOn_zero.congr_fun
      (fun t ht ↦ by simpa using (hstate_sol 0 t (Set.uIoc_subset_uIcc ht)).symm)
      measurableSet_uIoc
  have hda_state := maxwell_lagrangian_var_state_deriv M hmat jOmega r hj T Js₀ H₀ E₀ G F
    Htilde Etilde hreg hvar hres0_int
  have hFT_zero : maxwellAdjFinalTerm M G F Htilde Etilde T = 0 := by
    simp only [maxwellAdjFinalTerm_def, SpatialQuad.eval_apply]
    exact Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun k _ ↦ by
      simp [(hFT0 e k).1, (hFT0 e k).2]
  have hadj_zero :
      (∫ t in (0 : ℝ)..T, maxwellAdjResidualAt M jOmega E₀ G F Htilde Etilde t) = 0 := by
    rw [intervalIntegral.integral_congr hadj_sol, intervalIntegral.integral_zero]
  rw [hFT_zero, hadj_zero, sub_zero] at hda_state
  have hda_Js := maxwell_grad_eq M hmat jOmega r hr T Js₀ Jtilde H₀ E₀ G F hJs_cont hJt_cont
    (fun b k ↦ (hreg.2.2.2.2 b k).1) (fun b k ↦ (hreg.2.2.2.2 b k).2) hres0_int
  have hg_cont : ContinuousOn (fun t ↦ ∑ b : Fin M.numBdyFaces, (M.bdyQuad b).eval fun x ↦
      ⟪maxwellBoundaryGrad (M.bdyNormal b x) (elemY M (M.bdyElem b) x)
        (G (M.bdyElem b) x t) (F (M.bdyElem b) x t), Jtilde x t⟫_ℝ) (uIcc 0 T) :=
    continuousOn_sum_pt Finset.univ _ fun b _ ↦ continuousOn_sum_pt Finset.univ _ fun k _ ↦
      continuousOn_mul_pt _ (((continuousOn_cross3 (hreg.2.2.2.2 b k).2).add
        (continuousOn_smul_pt _ (continuousOn_cross3 (continuousOn_cross3
          (hreg.2.2.2.2 b k).1)))).inner (hJt_cont b k))
  have hsplit : (fun s : ℝ ↦ maxwellLagrangian M jOmega r T (fun x τ ↦ Js₀ x τ + s • Jtilde x τ)
        (fun e x τ ↦ H₀ e x τ + s • Htilde e x τ) (fun e x τ ↦ E₀ e x τ + s • Etilde e x τ) G F) =
      fun s : ℝ ↦ maxwellLagrangian M jOmega r T Js₀
          (fun e x τ ↦ H₀ e x τ + s • Htilde e x τ) (fun e x τ ↦ E₀ e x τ + s • Etilde e x τ) G F +
        (maxwellLagrangian M jOmega r T (fun x τ ↦ Js₀ x τ + s • Jtilde x τ) H₀ E₀ G F -
          maxwellLagrangian M jOmega r T Js₀ H₀ E₀ G F) := by
    ext s
    have hstate_res_s : (∫ t in (0 : ℝ)..T, maxwellStrongResidualAt M Js₀
        (fun e x τ ↦ H₀ e x τ + s • Htilde e x τ)
        (fun e x τ ↦ E₀ e x τ + s • Etilde e x τ) G F t) =
        -(s * ∫ t in (0 : ℝ)..T, ∑ b : Fin M.numBdyFaces, (M.bdyQuad b).eval fun x ↦
          ⟪maxwellBoundaryGrad (M.bdyNormal b x) (elemY M (M.bdyElem b) x)
            (G (M.bdyElem b) x t) (F (M.bdyElem b) x t), Jtilde x t⟫_ℝ) := by
      have hsub : Set.EqOn (maxwellStrongResidualAt M Js₀ (fun e x τ ↦ H₀ e x τ + s • Htilde e x τ)
          (fun e x τ ↦ E₀ e x τ + s • Etilde e x τ) G F)
          (fun t ↦ -(s * ∑ b : Fin M.numBdyFaces, (M.bdyQuad b).eval fun x ↦
            ⟪maxwellBoundaryGrad (M.bdyNormal b x) (elemY M (M.bdyElem b) x)
              (G (M.bdyElem b) x t) (F (M.bdyElem b) x t), Jtilde x t⟫_ℝ))
          (uIcc 0 T) := fun t ht ↦ by
        have hs := hstate_sol s t ht
        rw [maxwellStrongResidualAt_Js_linear M hmat Js₀ Jtilde _ _ G F] at hs; linarith
      rw [intervalIntegral.integral_congr hsub, intervalIntegral.integral_neg,
        intervalIntegral.integral_const_mul]
    have hJs_res : (∫ t in (0 : ℝ)..T, maxwellStrongResidualAt M
          (fun x τ ↦ Js₀ x τ + s • Jtilde x τ) H₀ E₀ G F t) =
        (∫ t in (0 : ℝ)..T, maxwellStrongResidualAt M Js₀ H₀ E₀ G F t) +
          s * ∫ t in (0 : ℝ)..T, ∑ b : Fin M.numBdyFaces, (M.bdyQuad b).eval fun x ↦
            ⟪maxwellBoundaryGrad (M.bdyNormal b x) (elemY M (M.bdyElem b) x)
              (G (M.bdyElem b) x t) (F (M.bdyElem b) x t), Jtilde x t⟫_ℝ := by
      rw [intervalIntegral.integral_congr (fun t _ ↦
          maxwellStrongResidualAt_Js_linear M hmat Js₀ Jtilde H₀ E₀ G F s t),
        intervalIntegral.integral_add hres0_int (hg_cont.intervalIntegrable.const_mul s),
        intervalIntegral.integral_const_mul]
    have h0_eq : Set.EqOn (maxwellStrongResidualAt M Js₀ H₀ E₀ G F) (fun _ ↦ 0) (uIcc 0 T) :=
      fun t ht ↦ by simpa using hstate_sol 0 t ht
    simp only [maxwellLagrangian_def, maxwellCost_def]
    rw [intervalIntegral.integral_congr (fun t ht ↦ hstate_sol s t ht),
      intervalIntegral.integral_zero, hstate_res_s, hJs_res,
      intervalIntegral.integral_congr h0_eq, intervalIntegral.integral_zero]; ring
  rw [hsplit]
  have hsum := hda_state.add (hda_Js.sub_const (maxwellLagrangian M jOmega r T Js₀ H₀ E₀ G F))
  rw [zero_add] at hsum
  exact hsum

/-! ### 6. Concrete DG mesh witnesses and paper adjoint sign counterexample -/

section Witnesses

/-- Concrete 2-element heterogeneous 3D DG mesh with 1 interior face and 1 boundary face. -/
@[expose] noncomputable def witnessMesh : MaxwellMesh where
  numElems := 2
  numIntFaces := 1
  numBdyFaces := 1
  elemQuad e := ⟨1, fun _ ↦ if e = 0 then 0 else EuclideanSpace.single 2 1, fun _ ↦ 1⟩
  intQuad _ := ⟨1, fun _ ↦ EuclideanSpace.single 2 (1 / 2), fun _ ↦ 1⟩
  bdyQuad _ := ⟨1, fun _ ↦ EuclideanSpace.single 2 1, fun _ ↦ 1⟩
  intLeft _ := 0
  intRight _ := 1
  intNormal _ _ := EuclideanSpace.single 2 1
  bdyElem _ := 1
  bdyNormal _ _ := EuclideanSpace.single 2 1
  mu e _ := if e = 0 then 1 else 4
  eps e _ := if e = 0 then 1 else 9

theorem witnessMesh_valid : IsValidMaxwellMaterial witnessMesh ∧ HasPosElemWeights witnessMesh := by
  refine ⟨fun e _ ↦ ?_, fun e _ ↦ by simp [witnessMesh]⟩
  fin_cases e <;> simp [witnessMesh]

/-- Concrete 1-element ODE witness mesh on `ℝ³` with `μ = 1, ε = 1` and outer normal `e_z`. -/
@[expose] noncomputable def odeWitnessMesh : MaxwellMesh where
  numElems := 1
  numIntFaces := 0
  numBdyFaces := 1
  elemQuad _ := ⟨1, fun _ ↦ 0, fun _ ↦ 1⟩
  intQuad f := Fin.elim0 f
  bdyQuad _ := ⟨1, fun _ ↦ 0, fun _ ↦ 1⟩
  intLeft f := Fin.elim0 f
  intRight f := Fin.elim0 f
  intNormal f := Fin.elim0 f
  bdyElem _ := 0
  bdyNormal _ _ := EuclideanSpace.single 2 1
  mu _ _ := 1
  eps _ _ := 1

private instance : NeZero odeWitnessMesh.numElems := ⟨Nat.one_ne_zero⟩
private instance : NeZero odeWitnessMesh.numBdyFaces := ⟨Nat.one_ne_zero⟩
private instance (e : Fin odeWitnessMesh.numElems) :
    NeZero (odeWitnessMesh.elemQuad e).numNodes := ⟨Nat.one_ne_zero⟩
private instance (b : Fin odeWitnessMesh.numBdyFaces) :
    NeZero (odeWitnessMesh.bdyQuad b).numNodes := ⟨Nat.one_ne_zero⟩

private lemma sum_ode_elems (f : Fin odeWitnessMesh.numElems → ℝ) :
    (∑ e, f e) = f 0 := Fin.sum_univ_one f

private lemma sum_ode_elem_nodes (e : Fin odeWitnessMesh.numElems)
    (f : Fin (odeWitnessMesh.elemQuad e).numNodes → ℝ) :
    (∑ k, f k) = f 0 := Fin.sum_univ_one f

private lemma sum_ode_bdy (f : Fin odeWitnessMesh.numBdyFaces → ℝ) :
    (∑ b, f b) = f 0 := Fin.sum_univ_one f

private lemma sum_ode_bdy_nodes (b : Fin odeWitnessMesh.numBdyFaces)
    (f : Fin (odeWitnessMesh.bdyQuad b).numNodes → ℝ) :
    (∑ k, f k) = f 0 := Fin.sum_univ_one f

private lemma sum_ode_int (f : Fin odeWitnessMesh.numIntFaces → ℝ) :
    (∑ f', f f') = 0 := Fin.sum_univ_zero f

private lemma classicalCurl3_const (v : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    classicalCurl3 (fun _ ↦ v) x = 0 := by
  ext j; fin_cases j <;> simp

private lemma odeWitness_grad_norm_sq (v : EuclideanSpace ℝ (Fin 3)) :
    gradient (fun w : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) v = v := by
  have h0 := ((hasFDerivAt_id v).inner ℝ (hasFDerivAt_id v)).const_smul (1 / 2 : ℝ)
  have hf : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2)
      (innerSL ℝ v) v := by
    convert h0 using 1
    · ext w; simp
    · ext w; simp [real_inner_comm]; ring
  rw [gradient, hf.fderiv]; refine ext_inner_right ℝ fun w ↦ ?_
  rw [InnerProductSpace.toDual_symm_apply]; simp

private lemma odeWitness_state_zero (s t : ℝ) (G F : DGField3 odeWitnessMesh) :
    let eX : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let eY : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
    maxwellStrongResidualAt odeWitnessMesh (fun _ _ ↦ s • eY)
      (fun _ _ τ ↦ s • ((1 - Real.exp (-τ)) • eY))
      (fun _ _ τ ↦ eX + s • (-(1 - Real.exp (-τ)) • eX)) G F t = 0 := by
  intro eX eY
  have hc_eZ_eY : cross3 (EuclideanSpace.single 2 (1 : ℝ)) eY = -eX := by
    ext j; fin_cases j <;> simp [eX, eY]
  have hc_eZ_eX : cross3 (EuclideanSpace.single 2 (1 : ℝ)) eX = eY := by
    ext j; fin_cases j <;> simp [eX, eY]
  have hY0 : elemY odeWitnessMesh 0 0 = 1 := by
    rw [elemY_def]; change Real.sqrt (1 / 1) = 1; simp
  have hZ0 : elemZ odeWitnessMesh 0 0 = 1 := by
    rw [elemZ_def]; change Real.sqrt (1 / 1) = 1; simp
  have htdH : timeDeriv3 (fun _ τ ↦ s • ((1 - Real.exp (-τ)) • eY)) 0 t =
      (s * Real.exp (-t)) • eY := by
    have h1 : HasDerivAt (fun τ ↦ s * (1 - Real.exp (-τ))) (s * Real.exp (-t)) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_neg' t).exp).const_mul s).congr_deriv
        (by ring)
    simpa [timeDeriv3_apply, smul_smul] using (h1.smul_const eY).deriv
  have htdE : timeDeriv3 (fun _ τ ↦ eX + s • (-(1 - Real.exp (-τ)) • eX)) 0 t =
      -(s * Real.exp (-t)) • eX := by
    have h1 : HasDerivAt (fun τ ↦ -(s * (1 - Real.exp (-τ)))) (-(s * Real.exp (-t))) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_neg' t).exp).const_mul s).neg.congr_deriv
        (by ring)
    have h2 : HasDerivAt (fun τ ↦ eX + s • (-(1 - Real.exp (-τ)) • eX))
        (-(s * Real.exp (-t)) • eX) t := by
      have h0 := (h1.smul_const eX).const_add eX
      have heq : (fun τ ↦ eX + (-(s * (1 - Real.exp (-τ)))) • eX) =
          fun τ ↦ eX + s • (-(1 - Real.exp (-τ)) • eX) := by
        ext τ; rw [smul_smul, mul_neg]
      rw [heq] at h0
      exact h0
    exact h2.deriv
  have hL : maxwellStateLhsAt odeWitnessMesh (fun _ _ τ ↦ s • ((1 - Real.exp (-τ)) • eY))
      (fun _ _ τ ↦ eX + s • (-(1 - Real.exp (-τ)) • eX)) G F t =
      (s * Real.exp (-t)) * ⟪eY, G 0 0 t⟫_ℝ - (s * Real.exp (-t)) * ⟪eX, F 0 0 t⟫_ℝ := by
    change (∑ e : Fin odeWitnessMesh.numElems, (odeWitnessMesh.elemQuad e).eval fun x ↦
      ⟪odeWitnessMesh.mu e x • timeDeriv3 (fun _ τ ↦ s • ((1 - Real.exp (-τ)) • eY)) x t +
          classicalCurl3 (fun _ ↦ eX + s • (-(1 - Real.exp (-t)) • eX)) x, G e x t⟫_ℝ +
        ⟪odeWitnessMesh.eps e x •
            timeDeriv3 (fun _ τ ↦ eX + s • (-(1 - Real.exp (-τ)) • eX)) x t -
          classicalCurl3 (fun _ ↦ s • ((1 - Real.exp (-t)) • eY)) x, F e x t⟫_ℝ) = _
    rw [sum_ode_elems, SpatialQuad.eval_apply, sum_ode_elem_nodes]
    change (1 : ℝ) * (⟪(1 : ℝ) • timeDeriv3 (fun _ τ ↦ s • ((1 - Real.exp (-τ)) • eY)) 0 t +
        classicalCurl3 (fun _ ↦ eX + s • (-(1 - Real.exp (-t)) • eX)) 0, G 0 0 t⟫_ℝ +
      ⟪(1 : ℝ) • timeDeriv3 (fun _ τ ↦ eX + s • (-(1 - Real.exp (-τ)) • eX)) 0 t -
        classicalCurl3 (fun _ ↦ s • ((1 - Real.exp (-t)) • eY)) 0, F 0 0 t⟫_ℝ) = _
    rw [htdH, htdE, classicalCurl3_const, classicalCurl3_const]
    simp only [one_mul, one_smul, add_zero, sub_zero, inner_smul_left,
      starRingEnd_apply, star_trivial]; ring
  have hR : maxwellStateRhsAt odeWitnessMesh (fun _ _ ↦ s • eY)
      (fun _ _ τ ↦ s • ((1 - Real.exp (-τ)) • eY))
      (fun _ _ τ ↦ eX + s • (-(1 - Real.exp (-τ)) • eX)) G F t =
      (s * Real.exp (-t)) * ⟪eY, G 0 0 t⟫_ℝ - (s * Real.exp (-t)) * ⟪eX, F 0 0 t⟫_ℝ := by
    rw [maxwellStateRhsAt_def, maxwellStateBdyRhsAt_def,
      show maxwellStateIntRhsAt odeWitnessMesh (fun _ _ τ ↦ s • ((1 - Real.exp (-τ)) • eY))
        (fun _ _ τ ↦ eX + s • (-(1 - Real.exp (-τ)) • eX)) G F t = 0 from sum_ode_int _,
      zero_add, sum_ode_bdy, SpatialQuad.eval_apply, sum_ode_bdy_nodes]
    change (1 : ℝ) * maxwellFaceStrongTerm (EuclideanSpace.single 2 1)
        (elemY odeWitnessMesh 0 0) (elemY odeWitnessMesh 0 0)
        (elemZ odeWitnessMesh 0 0) (elemZ odeWitnessMesh 0 0)
        (s • ((1 - Real.exp (-t)) • eY))
        (maxwellBoundaryHPlus (s • ((1 - Real.exp (-t)) • eY)) (s • eY))
        (eX + s • (-(1 - Real.exp (-t)) • eX))
        (maxwellBoundaryEPlus (eX + s • (-(1 - Real.exp (-t)) • eX)))
        (G 0 0 t) (F 0 0 t) = _
    rw [one_mul, hY0, hZ0, maxwellFaceStrongTerm_def, maxwellFluxE_def, maxwellFluxH_def,
      maxwellBoundaryHPlus_def, maxwellBoundaryEPlus_def]
    have hdE : jumpDiff (eX + s • (-(1 - Real.exp (-t)) • eX))
        (eX + s • (-(1 - Real.exp (-t)) • eX)) = 0 := by simp [jumpDiff_apply]
    have hdH : jumpDiff (s • ((1 - Real.exp (-t)) • eY))
        (-(s • ((1 - Real.exp (-t)) • eY)) + (2 : ℝ) • (s • eY)) =
        -(2 * s * Real.exp (-t)) • eY := by ext j; simp [jumpDiff_apply]; ring
    rw [hdE, hdH, show faceMean (1 : ℝ) 1 = 1 from by rw [faceMean_real_eq]; ring,
      smul_zero, zero_add, cross3_zero_right, sub_zero, cross3_smul_right, hc_eZ_eY,
      cross3_smul_right, cross3_neg_right, hc_eZ_eX, cross3_smul_right, smul_smul, smul_smul]
    simp only [cross3_smul_right, hc_eZ_eY, inner_neg_left, inner_smul_left, starRingEnd_apply,
      star_trivial]; ring
  rw [maxwellStrongResidualAt_def, hL, hR, sub_self]

/-- Counterexample demonstrating the Section 3.3 Eq. (40) adjoint sign note (line 1603). -/
theorem maxwell_adjweak_paper_sign_counterexample :
    let jOmega : EuclideanSpace ℝ (Fin 3) → ℝ := fun v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2
    let r : EuclideanSpace ℝ (Fin 3) → ℝ := fun v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2
    let eX : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let eY : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
    let Js₀ : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) := 0
    let Jtilde : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) := fun _ _ ↦ eY
    let H₀ : DGField3 odeWitnessMesh := fun _ _ _ ↦ 0
    let E₀ : DGField3 odeWitnessMesh := fun _ _ _ ↦ eX
    let Htilde : DGField3 odeWitnessMesh := fun _ _ t ↦ (1 - Real.exp (-t)) • eY
    let Etilde : DGField3 odeWitnessMesh := fun _ _ t ↦ -(1 - Real.exp (-t)) • eX
    let G : DGField3 odeWitnessMesh := fun _ _ t ↦ (t - Real.exp (t - 1)) • eY
    let F : DGField3 odeWitnessMesh := fun _ _ t ↦ (t - 1) • eX
    let Etilde₀ : DGField3 odeWitnessMesh := fun _ _ t ↦ t • eX
    (∀ s t : ℝ, maxwellStrongResidualAt odeWitnessMesh (fun x τ ↦ Js₀ x τ + s • Jtilde x τ)
      (fun e x τ ↦ H₀ e x τ + s • Htilde e x τ)
      (fun e x τ ↦ E₀ e x τ + s • Etilde e x τ) G F t = 0) ∧
    (∀ e k, G e ((odeWitnessMesh.elemQuad e).points k) 1 = 0 ∧
      F e ((odeWitnessMesh.elemQuad e).points k) 1 = 0) ∧
    (∀ t, maxwellAdjResidualAt odeWitnessMesh jOmega E₀ G F Htilde Etilde t = 0) ∧
    HasDerivAt (fun s : ℝ ↦ maxwellCost odeWitnessMesh jOmega r 1
        (fun x τ ↦ Js₀ x τ + s • Jtilde x τ) (fun e x τ ↦ E₀ e x τ + s • Etilde e x τ))
      (-Real.exp (-1)) 0 ∧
    (∫ t in (0 : ℝ)..1, maxwellAdjLhsAt odeWitnessMesh G F 0 Etilde₀ t -
      (maxwellAdjIntRhsAt odeWitnessMesh G F 0 Etilde₀ t +
        maxwellAdjBdyRhsAt odeWitnessMesh G F 0 Etilde₀ t -
        ∑ e : Fin odeWitnessMesh.numElems, (odeWitnessMesh.elemQuad e).eval fun x ↦
          ⟪gradient jOmega (E₀ e x t), Etilde₀ e x t⟫_ℝ)) ≠ 0 := by
  intro jOmega r eX eY Js₀ Jtilde H₀ E₀ Htilde Etilde G F Etilde₀
  have hnorm_eX : ‖eX‖ = 1 := by simp [eX]
  have hnorm_eY : ‖eY‖ = 1 := by simp [eY]
  have hY0 : elemY odeWitnessMesh 0 0 = 1 := by
    rw [elemY_def]; change Real.sqrt (1 / 1) = 1; simp
  have hZ0 : elemZ odeWitnessMesh 0 0 = 1 := by
    rw [elemZ_def]; change Real.sqrt (1 / 1) = 1; simp
  have hc_eZ_eY : cross3 (EuclideanSpace.single 2 (1 : ℝ)) eY = -eX := by
    ext j; fin_cases j <;> simp [eX, eY]
  have hc_eZ_eX : cross3 (EuclideanSpace.single 2 (1 : ℝ)) eX = eY := by
    ext j; fin_cases j <;> simp [eX, eY]
  have hstate : ∀ s t, maxwellStrongResidualAt odeWitnessMesh (fun x τ ↦ Js₀ x τ + s • Jtilde x τ)
      (fun e x τ ↦ H₀ e x τ + s • Htilde e x τ)
      (fun e x τ ↦ E₀ e x τ + s • Etilde e x τ) G F t = 0 := fun s t ↦ by
    simpa [Js₀, Jtilde, H₀, E₀, Htilde, Etilde] using odeWitness_state_zero s t G F
  have hFT : ∀ e k, G e ((odeWitnessMesh.elemQuad e).points k) 1 = 0 ∧
      F e ((odeWitnessMesh.elemQuad e).points k) 1 = 0 := fun e k ↦ by simp [G, F, sub_self]
  have htdF (t : ℝ) : timeDeriv3 (F 0) 0 t = eX := by
    simpa [timeDeriv3_apply, F] using (((hasDerivAt_id t).sub_const 1).smul_const eX).deriv
  have hadj : ∀ t, maxwellAdjResidualAt odeWitnessMesh jOmega E₀ G F Htilde Etilde t = 0 := by
    intro t
    have htdG : timeDeriv3 (G 0) 0 t = (1 - Real.exp (t - 1)) • eY := by
      have h1 : HasDerivAt (fun τ ↦ τ - Real.exp (τ - 1)) (1 - Real.exp (t - 1)) t :=
        ((hasDerivAt_id' t).fun_sub ((hasDerivAt_id' t).sub_const 1).exp).congr_deriv (by simp)
      simpa [timeDeriv3_apply, G] using (h1.smul_const eY).deriv
    have hL : maxwellAdjLhsAt odeWitnessMesh G F Htilde Etilde t =
        (1 - Real.exp (t - 1)) * (1 - Real.exp (-t)) - (1 - Real.exp (-t)) := by
      change (∑ e : Fin odeWitnessMesh.numElems, (odeWitnessMesh.elemQuad e).eval fun x ↦
        ⟪odeWitnessMesh.mu e x • timeDeriv3 (G e) x t, Htilde e x t⟫_ℝ +
          ⟪F e x t, classicalCurl3 (fun y ↦ Htilde e y t) x⟫_ℝ +
          ⟪odeWitnessMesh.eps e x • timeDeriv3 (F e) x t, Etilde e x t⟫_ℝ -
          ⟪G e x t, classicalCurl3 (fun y ↦ Etilde e y t) x⟫_ℝ) = _
      rw [sum_ode_elems, SpatialQuad.eval_apply, sum_ode_elem_nodes]
      change (1 : ℝ) * (⟪(1 : ℝ) • timeDeriv3 (G 0) 0 t, Htilde 0 0 t⟫_ℝ +
        ⟪F 0 0 t, classicalCurl3 (fun y ↦ Htilde 0 y t) 0⟫_ℝ +
        ⟪(1 : ℝ) • timeDeriv3 (F 0) 0 t, Etilde 0 0 t⟫_ℝ -
        ⟪G 0 0 t, classicalCurl3 (fun y ↦ Etilde 0 y t) 0⟫_ℝ) = _
      rw [htdG, htdF]
      simp only [one_mul, one_smul, classicalCurl3_const, inner_zero_right, add_zero, sub_zero,
        Htilde, Etilde, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
        real_inner_self_eq_norm_sq, hnorm_eX, hnorm_eY, one_pow, mul_one]; ring
    have hR : maxwellAdjRhsAt odeWitnessMesh jOmega E₀ G F Htilde Etilde t =
        (1 - Real.exp (t - 1)) * (1 - Real.exp (-t)) - (1 - Real.exp (-t)) := by
      have hbdy_eq : maxwellAdjBdyRhsAt odeWitnessMesh G F Htilde Etilde t =
          (1 : ℝ) * (-⟪cross3 (EuclideanSpace.single 2 1) (maxwellAdjFluxF
              (EuclideanSpace.single 2 1) (elemY odeWitnessMesh 0 0) (elemY odeWitnessMesh 0 0)
              (G 0 0 t) (maxwellAdjBoundaryGPlus (G 0 0 t)) (F 0 0 t)
              (maxwellAdjBoundaryFPlus (F 0 0 t))), Htilde 0 0 t⟫_ℝ +
            ⟪cross3 (EuclideanSpace.single 2 1) (maxwellAdjFluxG (EuclideanSpace.single 2 1)
              (elemZ odeWitnessMesh 0 0) (elemZ odeWitnessMesh 0 0) (G 0 0 t)
              (maxwellAdjBoundaryGPlus (G 0 0 t)) (F 0 0 t)
              (maxwellAdjBoundaryFPlus (F 0 0 t))), Etilde 0 0 t⟫_ℝ) := by
        change (∑ b : Fin odeWitnessMesh.numBdyFaces, (odeWitnessMesh.bdyQuad b).eval fun x ↦
          let e := odeWitnessMesh.bdyElem b; let n := odeWitnessMesh.bdyNormal b x
          let Fstar := maxwellAdjFluxF n (elemY odeWitnessMesh e x) (elemY odeWitnessMesh e x)
            (G e x t) (maxwellAdjBoundaryGPlus (G e x t)) (F e x t)
            (maxwellAdjBoundaryFPlus (F e x t))
          let Gstar := maxwellAdjFluxG n (elemZ odeWitnessMesh e x) (elemZ odeWitnessMesh e x)
            (G e x t) (maxwellAdjBoundaryGPlus (G e x t)) (F e x t)
            (maxwellAdjBoundaryFPlus (F e x t))
          (-⟪cross3 n Fstar, Htilde e x t⟫_ℝ + ⟪cross3 n Gstar, Etilde e x t⟫_ℝ)) = _
        rw [sum_ode_bdy, SpatialQuad.eval_apply, sum_ode_bdy_nodes]; rfl
      change maxwellAdjIntRhsAt odeWitnessMesh G F Htilde Etilde t +
          maxwellAdjBdyRhsAt odeWitnessMesh G F Htilde Etilde t +
          (∑ e : Fin odeWitnessMesh.numElems, (odeWitnessMesh.elemQuad e).eval fun x ↦
            ⟪gradient jOmega (E₀ e x t), Etilde e x t⟫_ℝ) = _
      rw [show maxwellAdjIntRhsAt odeWitnessMesh G F Htilde Etilde t = 0 from sum_ode_int _,
        zero_add, hbdy_eq, sum_ode_elems, SpatialQuad.eval_apply, sum_ode_elem_nodes]
      change (1 : ℝ) * (-⟪cross3 (EuclideanSpace.single 2 1) (maxwellAdjFluxF
          (EuclideanSpace.single 2 1) (elemY odeWitnessMesh 0 0) (elemY odeWitnessMesh 0 0)
          (G 0 0 t) (maxwellAdjBoundaryGPlus (G 0 0 t)) (F 0 0 t)
          (maxwellAdjBoundaryFPlus (F 0 0 t))), Htilde 0 0 t⟫_ℝ +
        ⟪cross3 (EuclideanSpace.single 2 1) (maxwellAdjFluxG (EuclideanSpace.single 2 1)
          (elemZ odeWitnessMesh 0 0) (elemZ odeWitnessMesh 0 0) (G 0 0 t)
          (maxwellAdjBoundaryGPlus (G 0 0 t)) (F 0 0 t)
          (maxwellAdjBoundaryFPlus (F 0 0 t))), Etilde 0 0 t⟫_ℝ) +
        (1 : ℝ) * ⟪gradient jOmega (E₀ 0 0 t), Etilde 0 0 t⟫_ℝ = _
      rw [one_mul, one_mul, hY0, hZ0, maxwellAdjFluxF_boundary _ one_ne_zero,
        maxwellAdjFluxG_boundary, cross3_zero_right, inner_zero_left, add_zero, cross3_add_right,
        cross3_smul_right, hc_eZ_eX]
      rw [show gradient jOmega (E₀ 0 0 t) = E₀ 0 0 t from odeWitness_grad_norm_sq _]
      simp only [G, Htilde, Etilde, E₀, one_div, inv_one, one_smul, cross3_smul_right,
        cross3_neg_right, hc_eZ_eX, hc_eZ_eY, inner_neg_left, inner_add_left, inner_smul_left,
        inner_smul_right, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq, hnorm_eX,
        hnorm_eY, one_pow, mul_one]; ring
    change maxwellAdjLhsAt odeWitnessMesh G F Htilde Etilde t -
        maxwellAdjRhsAt odeWitnessMesh jOmega E₀ G F Htilde Etilde t = 0
    rw [hL, hR, sub_self]
  have hcost_da : HasDerivAt (fun s : ℝ ↦ maxwellCost odeWitnessMesh jOmega r 1
        (fun x τ ↦ Js₀ x τ + s • Jtilde x τ) (fun e x τ ↦ E₀ e x τ + s • Etilde e x τ))
      (-Real.exp (-1)) 0 := by
    have hcost_eq : (fun s : ℝ ↦ maxwellCost odeWitnessMesh jOmega r 1
        (fun x τ ↦ Js₀ x τ + s • Jtilde x τ) (fun e x τ ↦ E₀ e x τ + s • Etilde e x τ)) =
        fun s : ℝ ↦ (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, (1 - s * (1 - Real.exp (-t))) ^ 2) +
          (1 / 2 : ℝ) * s ^ 2 := by
      ext s; rw [maxwellCost_def]
      have hvol_pt (t : ℝ) : maxwellVolumeCostAt odeWitnessMesh jOmega
            (fun e x τ ↦ E₀ e x τ + s • Etilde e x τ) t =
          (1 / 2 : ℝ) * (1 - s * (1 - Real.exp (-t))) ^ 2 := by
        change (∑ e : Fin odeWitnessMesh.numElems, (odeWitnessMesh.elemQuad e).eval fun x ↦
          jOmega (E₀ e x t + s • Etilde e x t)) = _
        rw [sum_ode_elems, SpatialQuad.eval_apply, sum_ode_elem_nodes]
        simp only [odeWitnessMesh, one_mul, jOmega, E₀, Etilde]
        rw [show eX + s • (-(1 - Real.exp (-t)) • eX) = (1 - s * (1 - Real.exp (-t))) • eX
            by module, norm_smul, hnorm_eX, Real.norm_eq_abs, mul_one, sq_abs]
      have hbdy_pt (t : ℝ) : maxwellBdyCostAt odeWitnessMesh r
            (fun x τ ↦ Js₀ x τ + s • Jtilde x τ) t = (1 / 2 : ℝ) * s ^ 2 := by
        change (∑ b : Fin odeWitnessMesh.numBdyFaces, (odeWitnessMesh.bdyQuad b).eval fun x ↦
          r (Js₀ x t + s • Jtilde x t)) = _
        rw [sum_ode_bdy, SpatialQuad.eval_apply, sum_ode_bdy_nodes]
        simp [odeWitnessMesh, r, Js₀, Jtilde, norm_smul, hnorm_eY, Real.norm_eq_abs, sq_abs]
      rw [intervalIntegral.integral_congr (fun t _ ↦ hvol_pt t),
        intervalIntegral.integral_congr (fun t _ ↦ hbdy_pt t),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
      simp
    have hpoly (s : ℝ) : (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, (1 - s * (1 - Real.exp (-t))) ^ 2) +
        (1 / 2 : ℝ) * s ^ 2 = (1 / 2 : ℝ) * (∫ _t in (0 : ℝ)..1, (1 : ℝ)) -
        s * (∫ t in (0 : ℝ)..1, (1 - Real.exp (-t))) +
        s ^ 2 * ((1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, (1 - Real.exp (-t)) ^ 2) + 1 / 2) := by
      have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 := intervalIntegrable_const
      have hi2 : IntervalIntegrable (fun t : ℝ ↦ 1 - Real.exp (-t)) volume 0 1 :=
        (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).continuousOn
          |>.intervalIntegrable
      have hi3 : IntervalIntegrable (fun t : ℝ ↦ (1 - Real.exp (-t)) ^ 2) volume 0 1 :=
        ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).pow 2).continuousOn
          |>.intervalIntegrable
      have hexp : (∫ t in (0 : ℝ)..1, (1 - s * (1 - Real.exp (-t))) ^ 2) =
          ∫ t in (0 : ℝ)..1, ((1 : ℝ) + (-2 * s) * (1 - Real.exp (-t)) +
            s ^ 2 * (1 - Real.exp (-t)) ^ 2) :=
        intervalIntegral.integral_congr fun t _ ↦ by ring
      rw [hexp, intervalIntegral.integral_add (hi1.add (hi2.const_mul (-2 * s))) (hi3.const_mul _),
        intervalIntegral.integral_add hi1 (hi2.const_mul (-2 * s)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
    have hint_e : (∫ t in (0 : ℝ)..1, (1 - Real.exp (-t))) = Real.exp (-1) := by
      have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun τ ↦ τ + Real.exp (-τ))
          (1 - Real.exp (-t)) t := fun t _ ↦
        ((hasDerivAt_id' t).fun_add (hasDerivAt_neg' t).exp).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).continuousOn
          |>.intervalIntegrable)]; norm_num
    rw [hcost_eq, funext hpoly]; simp_rw [hint_e]
    have hda := (((hasDerivAt_id' (0 : ℝ)).mul_const (Real.exp (-1))).const_sub
      ((1 / 2 : ℝ) * (∫ _t in (0 : ℝ)..1, (1 : ℝ)))).fun_add
      (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const
        ((1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, (1 - Real.exp (-t)) ^ 2) + 1 / 2))
    exact hda.congr_deriv (by simp)
  have hpaper : (∫ t in (0 : ℝ)..1, maxwellAdjLhsAt odeWitnessMesh G F 0 Etilde₀ t -
      (maxwellAdjIntRhsAt odeWitnessMesh G F 0 Etilde₀ t +
        maxwellAdjBdyRhsAt odeWitnessMesh G F 0 Etilde₀ t -
        ∑ e : Fin odeWitnessMesh.numElems, (odeWitnessMesh.elemQuad e).eval fun x ↦
          ⟪gradient jOmega (E₀ e x t), Etilde₀ e x t⟫_ℝ)) ≠ 0 := by
    have hpt (t : ℝ) : maxwellAdjLhsAt odeWitnessMesh G F 0 Etilde₀ t -
        (maxwellAdjIntRhsAt odeWitnessMesh G F 0 Etilde₀ t +
          maxwellAdjBdyRhsAt odeWitnessMesh G F 0 Etilde₀ t -
          ∑ e : Fin odeWitnessMesh.numElems, (odeWitnessMesh.elemQuad e).eval fun x ↦
            ⟪gradient jOmega (E₀ e x t), Etilde₀ e x t⟫_ℝ) = 2 * t := by
      have hlhs_eq : maxwellAdjLhsAt odeWitnessMesh G F 0 Etilde₀ t =
          (1 : ℝ) * (⟪(1 : ℝ) • timeDeriv3 (G 0) 0 t, 0⟫_ℝ +
            ⟪F 0 0 t, classicalCurl3 (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 3))) 0⟫_ℝ +
            ⟪(1 : ℝ) • timeDeriv3 (F 0) 0 t, Etilde₀ 0 0 t⟫_ℝ -
            ⟪G 0 0 t, classicalCurl3 (fun y ↦ Etilde₀ 0 y t) 0⟫_ℝ) := by
        change (∑ e : Fin odeWitnessMesh.numElems, (odeWitnessMesh.elemQuad e).eval fun x ↦
          ⟪odeWitnessMesh.mu e x • timeDeriv3 (G e) x t, (0 : DGField3 odeWitnessMesh) e x t⟫_ℝ +
            ⟪F e x t, classicalCurl3 (fun y ↦ (0 : DGField3 odeWitnessMesh) e y t) x⟫_ℝ +
            ⟪odeWitnessMesh.eps e x • timeDeriv3 (F e) x t, Etilde₀ e x t⟫_ℝ -
            ⟪G e x t, classicalCurl3 (fun y ↦ Etilde₀ e y t) x⟫_ℝ) = _
        rw [sum_ode_elems, SpatialQuad.eval_apply, sum_ode_elem_nodes]; rfl
      have hbdy_eq : maxwellAdjBdyRhsAt odeWitnessMesh G F 0 Etilde₀ t =
          (1 : ℝ) * (-⟪cross3 (EuclideanSpace.single 2 1) (maxwellAdjFluxF
              (EuclideanSpace.single 2 1) (elemY odeWitnessMesh 0 0) (elemY odeWitnessMesh 0 0)
              (G 0 0 t) (maxwellAdjBoundaryGPlus (G 0 0 t)) (F 0 0 t)
              (maxwellAdjBoundaryFPlus (F 0 0 t))), 0⟫_ℝ +
            ⟪cross3 (EuclideanSpace.single 2 1) (maxwellAdjFluxG (EuclideanSpace.single 2 1)
              (elemZ odeWitnessMesh 0 0) (elemZ odeWitnessMesh 0 0) (G 0 0 t)
              (maxwellAdjBoundaryGPlus (G 0 0 t)) (F 0 0 t)
              (maxwellAdjBoundaryFPlus (F 0 0 t))), Etilde₀ 0 0 t⟫_ℝ) := by
        change (∑ b : Fin odeWitnessMesh.numBdyFaces, (odeWitnessMesh.bdyQuad b).eval fun x ↦
          let e := odeWitnessMesh.bdyElem b; let n := odeWitnessMesh.bdyNormal b x
          let Fstar := maxwellAdjFluxF n (elemY odeWitnessMesh e x) (elemY odeWitnessMesh e x)
            (G e x t) (maxwellAdjBoundaryGPlus (G e x t)) (F e x t)
            (maxwellAdjBoundaryFPlus (F e x t))
          let Gstar := maxwellAdjFluxG n (elemZ odeWitnessMesh e x) (elemZ odeWitnessMesh e x)
            (G e x t) (maxwellAdjBoundaryGPlus (G e x t)) (F e x t)
            (maxwellAdjBoundaryFPlus (F e x t))
          (-⟪cross3 n Fstar, (0 : DGField3 odeWitnessMesh) e x t⟫_ℝ +
            ⟪cross3 n Gstar, Etilde₀ e x t⟫_ℝ)) = _
        rw [sum_ode_bdy, SpatialQuad.eval_apply, sum_ode_bdy_nodes]; rfl
      rw [hlhs_eq, show maxwellAdjIntRhsAt odeWitnessMesh G F 0 Etilde₀ t = 0 from sum_ode_int _,
        hbdy_eq, sum_ode_elems, SpatialQuad.eval_apply, sum_ode_elem_nodes]
      change (1 : ℝ) * (⟪(1 : ℝ) • timeDeriv3 (G 0) 0 t, 0⟫_ℝ +
          ⟪F 0 0 t, classicalCurl3 (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 3))) 0⟫_ℝ +
          ⟪(1 : ℝ) • timeDeriv3 (F 0) 0 t, Etilde₀ 0 0 t⟫_ℝ -
          ⟪G 0 0 t, classicalCurl3 (fun y ↦ Etilde₀ 0 y t) 0⟫_ℝ) -
        (0 + (1 : ℝ) * (-⟪cross3 (EuclideanSpace.single 2 1) (maxwellAdjFluxF
            (EuclideanSpace.single 2 1) (elemY odeWitnessMesh 0 0) (elemY odeWitnessMesh 0 0)
            (G 0 0 t) (maxwellAdjBoundaryGPlus (G 0 0 t)) (F 0 0 t)
            (maxwellAdjBoundaryFPlus (F 0 0 t))), 0⟫_ℝ +
          ⟪cross3 (EuclideanSpace.single 2 1) (maxwellAdjFluxG (EuclideanSpace.single 2 1)
            (elemZ odeWitnessMesh 0 0) (elemZ odeWitnessMesh 0 0) (G 0 0 t)
            (maxwellAdjBoundaryGPlus (G 0 0 t)) (F 0 0 t)
            (maxwellAdjBoundaryFPlus (F 0 0 t))), Etilde₀ 0 0 t⟫_ℝ) -
          (1 : ℝ) * ⟪gradient jOmega (E₀ 0 0 t), Etilde₀ 0 0 t⟫_ℝ) = 2 * t
      simp only [one_mul, one_smul, inner_zero_right, classicalCurl3_const, add_zero, sub_zero,
        zero_add, maxwellAdjFluxG_boundary, cross3_zero_right, inner_zero_left, Etilde₀, E₀,
        jOmega, odeWitness_grad_norm_sq, htdF, inner_smul_right, real_inner_self_eq_norm_sq,
        hnorm_eX, one_pow, mul_one]; ring
    rw [intervalIntegral.integral_congr (fun t _ ↦ hpt t)]
    have hint : (∫ t in (0 : ℝ)..1, (2 : ℝ) * t) = 1 := by
      have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun τ ↦ τ ^ 2) ((2 : ℝ) * t) t := fun t _ ↦
        ((hasDerivAt_id' t).pow 2).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.mul continuous_id).continuousOn.intervalIntegrable)]; norm_num
    rw [hint]; norm_num
  exact ⟨hstate, hFT, hadj, hcost_da, hpaper⟩

end Witnesses

end Papers.arxiv_1311_6900.Maxwell
