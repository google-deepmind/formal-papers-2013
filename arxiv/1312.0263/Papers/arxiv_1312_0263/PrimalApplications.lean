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
public import Papers.arxiv_1312_0263.GraphSetup

/-!
# Primal Distributed Optimization Applications (`arXiv:1312.0263v1`)

Primal distributed optimization reformulations from Chapters 3 and 4 of João F. C. Mota,
*Communication-Efficient Algorithms For Distributed Optimization* (`arXiv:1312.0263v1`, Public
Domain), proved under standard Lean axioms: linear support vector machines under a sample-row
partition, distributed model predictive control (general nonlinear formulation, star-shaped
dependency structure, and linear-quadratic state elimination), and linearized power-grid state
estimation.

## Main declarations

- **Linear SVM row-partition slack elimination**:
  `svmNodeFeasible`, `svmSlack`, `svmHingeNodeObj`, `svmNodeObj`, `svmGlobalFeasible`,
  `svmGlobalObj`, `isMinOn_svmSlack`, `isUniqueMinOn_svmSlack`, `svmNodeObj_eq_hinge`,
  `convexOn_svmHingeNodeObj`, `sum_svmNodeObj_eq_svmGlobalObj`.
- **Distributed Model Predictive Control (D-MPC)**:
  `IsDmpcFeasible`, `dmpcNodeObj`, `dmpcGlobalObj`, `sum_dmpcNodeObj_eq_dmpcGlobalObj`,
  `isStarShapedVariable_dmpc`, `dmpcLinearStep`, `dmpcLinearRollout`,
  `isFeasible_dmpcLinear_iff_eq_rollout`, `dmpcControlMatrix`, `dmpcInitVec`,
  `dmpcLinearRollout_eq_controlMatrix_mulVec_add_initVec`, `dmpcStateCostMatrix`,
  `dmpcInputCostMatrix`, `dmpcLiftInputMatrix`, `dmpcElimMatrix`, `dmpcElimLinear`,
  `dmpcElimConst`, `dmpcSimpleModelObj`, `dmpcFinalObj`, `dmpcSimpleModel_equiv_final`,
  `isMinOn_dmpcSimpleModel_iff_final`.
- **Power-grid linearized state estimation**:
  `powerEstimationNodeObj`, `powerEstimationObj`, `powerEstimationObj_eq_primalObjective`,
  `convexOn_powerEstimationNodeObj`, `convexOn_powerEstimationObj`,
  `isStarShapedVariable_powerEstimation`.

## Source correspondence

- `02-MainMatter/globalClass.tex`: Section `Sec:GC:Applications` (`Eq:SVM`,
  `Eq:GlobalFunctionNodeSVM`).
- `02-MainMatter/partialClass.tex`: Section `Sec:PartialApplications`, Subsection `SubSec:DMPC`
  (`Eq:DMPCFunction`, `Eq:D-MPC`, `SubFig:PPMPCStar`), power-grid state estimation
  (`Eq:PowerEstimationNolinear`, `Eq:PowerEstimationConvex`), and Section `Sec:PartialExpResults`
  (`Eq:DistributedMPC_SimpleModel`, `Eq:DistributedMPC_SimpleModelFinal`).

## Formalization notes

All formulations in Sections 3.2, 4.2, and 4.4 are formalized verbatim; see
`Papers/arxiv-1312.0263/README.md`.
-/

@[expose] public section

namespace Papers.arxiv_1312_0263

open Finset Matrix SimpleGraph
open scoped InnerProductSpace

/-! ### Private Helpers -/

private lemma coe_finset_sum_ereal {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, (f i : EReal)) = ((∑ i ∈ s, f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EReal.coe_add]

private lemma sum_ne_bot_of_forall {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hf : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.mpr
      ⟨hf a (Finset.mem_insert_self a s), ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)⟩

private lemma iInf_coe_eq_coe_of_isMin {α : Type*} {f : α → ℝ} {x₀ : α}
    (hmin : ∀ x, f x₀ ≤ f x) : (⨅ x : α, (f x : EReal)) = (f x₀ : EReal) :=
  le_antisymm (iInf_le (fun x ↦ (f x : EReal)) x₀)
    (le_iInf fun x ↦ EReal.coe_le_coe_iff.mpr (hmin x))

private lemma convexOn_norm_sq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    ConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    simpa [smul_eq_mul] using convexOn_univ_norm.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have h0 : 0 ≤ ‖a • x + b • y‖ := norm_nonneg _
  have hsq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 := by nlinarith
  have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 = a * b * (‖x‖ - ‖y‖) ^ 2 := by
    have ha1 : a = 1 - b := by linarith
    rw [ha1]; ring
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))]

/-! ### 1. Support Vector Machine (SVM) Row-Partition Reformulation -/

section SVMRowPartition

section NodeSlack
variable {m H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Nodewise feasible slack set `{ξ | (∀ k, 0 ≤ ξ k) ∧ ∀ k, 1 - ξ k ≤ y_k (⟨x_k, s⟩ - r)}` for
hyperplane parameters `sr = (s, r) : H × ℝ` and local labeled samples `(x, y)`. -/
def svmNodeFeasible (x : m → H) (y : m → ℝ) (sr : H × ℝ) : Set (m → ℝ) :=
  {ξ | (∀ k, 0 ≤ ξ k) ∧ ∀ k, 1 - ξ k ≤ y k * (⟪x k, sr.1⟫_ℝ - sr.2)}

@[simp, grind =] lemma mem_svmNodeFeasible (x : m → H) (y : m → ℝ) (sr : H × ℝ) (ξ : m → ℝ) :
    ξ ∈ svmNodeFeasible x y sr ↔
      (∀ k, 0 ≤ ξ k) ∧ ∀ k, 1 - ξ k ≤ y k * (⟪x k, sr.1⟫_ℝ - sr.2) :=
  Iff.rfl

/-- Canonical optimal hinge slack vector `k ↦ max 0 (1 - y_k (⟨x_k, s⟩ - r))`. -/
def svmSlack (x : m → H) (y : m → ℝ) (sr : H × ℝ) : m → ℝ :=
  fun k ↦ max 0 (1 - y k * (⟪x k, sr.1⟫_ℝ - sr.2))

@[simp, grind =] lemma svmSlack_apply (x : m → H) (y : m → ℝ) (sr : H × ℝ) (k : m) :
    svmSlack x y sr k = max 0 (1 - y k * (⟪x k, sr.1⟫_ℝ - sr.2)) :=
  rfl

/-- `svmSlack` always belongs to the local feasible slack set `svmNodeFeasible`. -/
lemma svmSlack_mem_svmNodeFeasible (x : m → H) (y : m → ℝ) (sr : H × ℝ) :
    svmSlack x y sr ∈ svmNodeFeasible x y sr :=
  ⟨fun k ↦ le_max_left 0 _, fun k ↦ by
    change 1 - max 0 (1 - y k * (⟪x k, sr.1⟫_ℝ - sr.2)) ≤ y k * (⟪x k, sr.1⟫_ℝ - sr.2)
    linarith [le_max_right (0 : ℝ) (1 - y k * (⟪x k, sr.1⟫_ℝ - sr.2))]⟩

end NodeSlack

section NodeObj
variable {m H : Type*} [Fintype m] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Closed-form hinge-loss node objective
`(1 / (2 * nNodes)) * ‖s‖ ^ 2 + β * ∑ k, max 0 (1 - y_k (⟨x_k, s⟩ - r))`. -/
noncomputable def svmHingeNodeObj (nNodes : ℝ) (x : m → H) (y : m → ℝ) (β : ℝ) (sr : H × ℝ) : ℝ :=
  (1 / (2 * nNodes)) * ‖sr.1‖ ^ 2 + β * ∑ k : m, max 0 (1 - y k * (⟪x k, sr.1⟫_ℝ - sr.2))

lemma svmHingeNodeObj_def (nNodes : ℝ) (x : m → H) (y : m → ℝ) (β : ℝ) (sr : H × ℝ) :
    svmHingeNodeObj nNodes x y β sr =
      (1 / (2 * nNodes)) * ‖sr.1‖ ^ 2 + β * ∑ k : m, max 0 (1 - y k * (⟪x k, sr.1⟫_ℝ - sr.2)) :=
  rfl

/-- Nodewise slack-infimal SVM objective taking the infimum of
`(1 / (2 * nNodes)) * ‖s‖ ^ 2 + β * ∑ k, ξ_k` over `ξ : svmNodeFeasible x y sr`. -/
noncomputable def svmNodeObj (nNodes : ℝ) (x : m → H) (y : m → ℝ) (β : ℝ) (sr : H × ℝ) : EReal :=
  ⨅ ξ : svmNodeFeasible x y sr,
    (((1 / (2 * nNodes)) * ‖sr.1‖ ^ 2 + β * ∑ k : m, ξ.1 k : ℝ) : EReal)

lemma svmNodeObj_def (nNodes : ℝ) (x : m → H) (y : m → ℝ) (β : ℝ) (sr : H × ℝ) :
    svmNodeObj nNodes x y β sr = ⨅ ξ : svmNodeFeasible x y sr,
      (((1 / (2 * nNodes)) * ‖sr.1‖ ^ 2 + β * ∑ k : m, ξ.1 k : ℝ) : EReal) := rfl

/-- Global minimality of `svmSlack` over `svmNodeFeasible` whenever `0 ≤ β`. -/
theorem isMinOn_svmSlack (nNodes : ℝ) (x : m → H) (y : m → ℝ) {β : ℝ} (hβ : 0 ≤ β) (sr : H × ℝ) :
    IsMinOn (fun ξ : m → ℝ ↦ (1 / (2 * nNodes)) * ‖sr.1‖ ^ 2 + β * ∑ k : m, ξ k)
      (svmNodeFeasible x y sr) (svmSlack x y sr) := fun _ hξ ↦
  add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun k _ ↦ max_le (hξ.1 k) (by linarith [hξ.2 k])) hβ)

/-- Uniqueness of `svmSlack` as minimizer over `svmNodeFeasible` whenever `0 < β`. -/
theorem isUniqueMinOn_svmSlack (nNodes : ℝ) (x : m → H) (y : m → ℝ) {β : ℝ} (hβ : 0 < β)
    (sr : H × ℝ) :
    IsMinOn (fun ξ : m → ℝ ↦ (1 / (2 * nNodes)) * ‖sr.1‖ ^ 2 + β * ∑ k : m, ξ k)
      (svmNodeFeasible x y sr) (svmSlack x y sr) ∧
      ∀ ξ ∈ svmNodeFeasible x y sr,
        IsMinOn (fun η : m → ℝ ↦ (1 / (2 * nNodes)) * ‖sr.1‖ ^ 2 + β * ∑ k : m, η k)
          (svmNodeFeasible x y sr) ξ → ξ = svmSlack x y sr := by
  refine ⟨isMinOn_svmSlack nNodes x y hβ.le sr, fun ξ hξ hmin ↦ ?_⟩
  have hle := hmin (svmSlack_mem_svmNodeFeasible x y sr)
  have hnonneg : ∀ k : m, 0 ≤ ξ k - svmSlack x y sr k :=
    fun k ↦ sub_nonneg.mpr (max_le (hξ.1 k) (by linarith [hξ.2 k]))
  have hsum_eq : ∑ k : m, (ξ k - svmSlack x y sr k) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right
      (by rw [Finset.sum_sub_distrib, mul_sub]; change _ ≤ _ at hle; linarith) hβ)
      (Finset.sum_nonneg fun k _ ↦ hnonneg k)
  ext k; exact sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnonneg i).mp hsum_eq k
    (Finset.mem_univ k))

/-- Exact equality between the slack-infimal objective `svmNodeObj` and the closed-form hinge
objective `svmHingeNodeObj` when `0 ≤ β`. -/
theorem svmNodeObj_eq_hinge (nNodes : ℝ) (x : m → H) (y : m → ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (sr : H × ℝ) : svmNodeObj nNodes x y β sr = (svmHingeNodeObj nNodes x y β sr : EReal) := by
  rw [svmNodeObj_def, svmHingeNodeObj_def]
  exact iInf_coe_eq_coe_of_isMin
    (f := fun ξ : svmNodeFeasible x y sr ↦ (1 / (2 * nNodes)) * ‖sr.1‖ ^ 2 + β * ∑ k : m, ξ.1 k)
    (x₀ := ⟨svmSlack x y sr, svmSlack_mem_svmNodeFeasible x y sr⟩)
    fun ξ ↦ isMinOn_svmSlack nNodes x y hβ sr ξ.2

/-- Joint convexity of `svmHingeNodeObj` on `H × ℝ` for `0 < nNodes` and `0 ≤ β`. -/
theorem convexOn_svmHingeNodeObj {nNodes β : ℝ} (hn : 0 < nNodes) (hβ : 0 ≤ β)
    (x : m → H) (y : m → ℝ) : ConvexOn ℝ Set.univ (svmHingeNodeObj nNodes x y β) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  simp only [svmHingeNodeObj_def, Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add,
    smul_eq_mul]
  have hnorm : ‖a • p.1 + b • q.1‖ ^ 2 ≤ a * ‖p.1‖ ^ 2 + b * ‖q.1‖ ^ 2 := by
    simpa [smul_eq_mul] using convexOn_norm_sq.2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
  have hreg : (1 / (2 * nNodes)) * ‖a • p.1 + b • q.1‖ ^ 2 ≤
      a * ((1 / (2 * nNodes)) * ‖p.1‖ ^ 2) + b * ((1 / (2 * nNodes)) * ‖q.1‖ ^ 2) := by
    linarith [mul_le_mul_of_nonneg_left hnorm (one_div_nonneg.mpr (mul_pos two_pos hn).le)]
  have hhinge : ∀ k : m, max 0 (1 - y k * (⟪x k, a • p.1 + b • q.1⟫_ℝ - (a * p.2 + b * q.2))) ≤
      a * max 0 (1 - y k * (⟪x k, p.1⟫_ℝ - p.2)) +
        b * max 0 (1 - y k * (⟪x k, q.1⟫_ℝ - q.2)) := fun k ↦ by
    have hlin : 1 - y k * (⟪x k, a • p.1 + b • q.1⟫_ℝ - (a * p.2 + b * q.2)) =
        a * (1 - y k * (⟪x k, p.1⟫_ℝ - p.2)) + b * (1 - y k * (⟪x k, q.1⟫_ℝ - q.2)) := by
      rw [inner_add_right, inner_smul_right, inner_smul_right]; linear_combination -hab
    rw [hlin]
    refine max_le (add_nonneg (mul_nonneg ha (le_max_left _ _))
      (mul_nonneg hb (le_max_left _ _))) ?_
    gcongr <;> exact le_max_right _ _
  have hsum : β * ∑ k : m, max 0 (1 - y k * (⟪x k, a • p.1 + b • q.1⟫_ℝ - (a * p.2 + b * q.2))) ≤
      β * ∑ k : m, (a * max 0 (1 - y k * (⟪x k, p.1⟫_ℝ - p.2)) +
        b * max 0 (1 - y k * (⟪x k, q.1⟫_ℝ - q.2))) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hhinge k) hβ
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add] at hsum; linarith

end NodeObj

section GlobalEquiv
variable {P H : Type*} {m_p : P → Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Centralized feasible slack set across all sample blocks `p : P` and local sample indices
`k : m_p p`. -/
def svmGlobalFeasible (x : ∀ p, m_p p → H) (y : ∀ p, m_p p → ℝ) (sr : H × ℝ) :
    Set (∀ p, m_p p → ℝ) :=
  {ξ | (∀ p k, 0 ≤ ξ p k) ∧ ∀ p k, 1 - ξ p k ≤ y p k * (⟪x p k, sr.1⟫_ℝ - sr.2)}

@[simp, grind =] lemma mem_svmGlobalFeasible (x : ∀ p, m_p p → H) (y : ∀ p, m_p p → ℝ)
    (sr : H × ℝ) (ξ : ∀ p, m_p p → ℝ) :
    ξ ∈ svmGlobalFeasible x y sr ↔
      (∀ p k, 0 ≤ ξ p k) ∧ ∀ p k, 1 - ξ p k ≤ y p k * (⟪x p k, sr.1⟫_ℝ - sr.2) :=
  Iff.rfl

variable [Fintype P] [∀ p, Fintype (m_p p)]

/-- Centralized SVM objective after minimizing over all slack variables across all sample blocks. -/
noncomputable def svmGlobalObj (x : ∀ p, m_p p → H) (y : ∀ p, m_p p → ℝ) (β : ℝ)
    (sr : H × ℝ) : EReal :=
  ⨅ ξ : svmGlobalFeasible x y sr,
    (((1 / 2 : ℝ) * ‖sr.1‖ ^ 2 + β * ∑ p : P, ∑ k : m_p p, ξ.1 p k : ℝ) : EReal)

lemma svmGlobalObj_def (x : ∀ p, m_p p → H) (y : ∀ p, m_p p → ℝ) (β : ℝ) (sr : H × ℝ) :
    svmGlobalObj x y β sr = ⨅ ξ : svmGlobalFeasible x y sr,
      (((1 / 2 : ℝ) * ‖sr.1‖ ^ 2 + β * ∑ p : P, ∑ k : m_p p, ξ.1 p k : ℝ) : EReal) := rfl

/-- Exact global sum equivalence between the distributed nodewise SVM objectives `svmNodeObj` and
the centralized SVM objective `svmGlobalObj` for nonempty `P` and `0 ≤ β`. -/
theorem sum_svmNodeObj_eq_svmGlobalObj [Nonempty P] (x : ∀ p, m_p p → H)
    (y : ∀ p, m_p p → ℝ) {β : ℝ} (hβ : 0 ≤ β) (sr : H × ℝ) :
    ∑ p : P, svmNodeObj (Fintype.card P : ℝ) (x p) (y p) β sr = svmGlobalObj x y β sr := by
  have hcard : (Fintype.card P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hLHS : ∑ p : P, svmNodeObj (Fintype.card P : ℝ) (x p) (y p) β sr =
      (((1 / 2 : ℝ) * ‖sr.1‖ ^ 2 +
        β * ∑ p : P, ∑ k : m_p p, svmSlack (x p) (y p) sr k : ℝ) : EReal) := by
    simp_rw [svmNodeObj_eq_hinge _ _ _ hβ, coe_finset_sum_ereal, EReal.coe_eq_coe_iff,
      svmHingeNodeObj_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.mul_sum]
    congr 1; field_simp [hcard]
  have hSlackMem : (fun p ↦ svmSlack (x p) (y p) sr) ∈ svmGlobalFeasible x y sr :=
    ⟨fun p k ↦ (svmSlack_mem_svmNodeFeasible (x p) (y p) sr).1 k,
      fun p k ↦ (svmSlack_mem_svmNodeFeasible (x p) (y p) sr).2 k⟩
  have hEq := iInf_coe_eq_coe_of_isMin
    (f := fun ξ : svmGlobalFeasible x y sr ↦
      (1 / 2 : ℝ) * ‖sr.1‖ ^ 2 + β * ∑ p : P, ∑ k : m_p p, ξ.1 p k)
    (x₀ := ⟨fun p ↦ svmSlack (x p) (y p) sr, hSlackMem⟩) fun ξ ↦
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦
      Finset.sum_le_sum fun k _ ↦ max_le (ξ.2.1 p k) (by linarith [ξ.2.2 p k])) hβ)
  rw [hLHS, svmGlobalObj_def, hEq]

end GlobalEquiv

end SVMRowPartition

/-! ### 2. Distributed Model Predictive Control (D-MPC) -/

section DMPC

section GeneralDMPC
variable {V : Type*} (Ω : V → Finset V)

/-- When each subsystem `p` belongs to its own interaction neighborhood `Ω p` and `Ω p` lies
within `insert p (G.neighborFinset p)`, the dependency family `Ω` is star-shaped on `G`. -/
theorem isStarShapedVariable_dmpc [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hΩ : ∀ p : V, p ∈ Ω p)
    (hsub : ∀ p : V, Ω p ⊆ insert p (G.neighborFinset p)) : IsStarShapedVariable G Ω := by
  rw [isStarShapedVariable_iff]; intro l; refine ⟨l, hΩ l, fun v hv hne ↦ ?_⟩
  have hmem := hsub v hv; rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hmem
  exact (hmem.resolve_left (Ne.symm hne)).symm

variable {X U : V → Type*} {T : ℕ}

/-- Trajectory feasibility predicate for coupled discrete-time D-MPC over horizon `T`:
`x_p[0] = x0_p` and `x_p[t + 1] = Θ_p(t, {x_j[t]}_{j ∈ Ω_p}, {u_j[t]}_{j ∈ Ω_p})` for all `p, t`. -/
def IsDmpcFeasible (Θ : ∀ p : V, Fin T → (∀ j : Ω p, X j.1) → (∀ j : Ω p, U j.1) → X p)
    (x0 : ∀ p : V, X p) (x : ∀ p : V, Fin (T + 1) → X p) (u : ∀ p : V, Fin T → U p) : Prop :=
  (∀ p : V, x p 0 = x0 p) ∧
    ∀ p : V, ∀ t : Fin T, x p t.succ = Θ p t (fun j ↦ x j.1 t.castSucc) (fun j ↦ u j.1 t)

@[simp, grind =] lemma isDmpcFeasible_iff
    (Θ : ∀ p : V, Fin T → (∀ j : Ω p, X j.1) → (∀ j : Ω p, U j.1) → X p)
    (x0 : ∀ p : V, X p) (x : ∀ p : V, Fin (T + 1) → X p) (u : ∀ p : V, Fin T → U p) :
    IsDmpcFeasible Ω Θ x0 x u ↔ (∀ p : V, x p 0 = x0 p) ∧
      ∀ p : V, ∀ t : Fin T, x p t.succ = Θ p t (fun j ↦ x j.1 t.castSucc) (fun j ↦ u j.1 t) :=
  Iff.rfl

/-- Local subsystem-`p` extended-real objective combining terminal cost `Φ_p`, stage costs `Ψ_p`,
and `EReal` indicators of the initial condition and one-step state dynamics at subsystem `p`. -/
noncomputable def dmpcNodeObj (Φ : ∀ p : V, (∀ j : Ω p, X j.1) → ℝ)
    (Ψ : ∀ p : V, Fin T → (∀ j : Ω p, X j.1) → (∀ j : Ω p, U j.1) → ℝ)
    (Θ : ∀ p : V, Fin T → (∀ j : Ω p, X j.1) → (∀ j : Ω p, U j.1) → X p)
    (x0 : ∀ p : V, X p) (hΩ : ∀ p : V, p ∈ Ω p) (p : V)
    (xLoc : ∀ j : Ω p, Fin (T + 1) → X j.1) (uLoc : ∀ j : Ω p, Fin T → U j.1) : EReal :=
  ((Φ p (fun j ↦ xLoc j (Fin.last T)) : ℝ) : EReal) +
    TauCeti.erealIndicator {z | z ⟨p, hΩ p⟩ 0 = x0 p} xLoc +
    ∑ t : Fin T, (((Ψ p t (fun j ↦ xLoc j t.castSucc) (fun j ↦ uLoc j t) : ℝ) : EReal) +
      TauCeti.erealIndicator {z : (∀ j : Ω p, Fin (T + 1) → X j.1) × (∀ j : Ω p, Fin T → U j.1) |
        z.1 ⟨p, hΩ p⟩ t.succ = Θ p t (fun j ↦ z.1 j t.castSucc) (fun j ↦ z.2 j t)} (xLoc, uLoc))

lemma dmpcNodeObj_def (Φ : ∀ p : V, (∀ j : Ω p, X j.1) → ℝ)
    (Ψ : ∀ p : V, Fin T → (∀ j : Ω p, X j.1) → (∀ j : Ω p, U j.1) → ℝ)
    (Θ : ∀ p : V, Fin T → (∀ j : Ω p, X j.1) → (∀ j : Ω p, U j.1) → X p)
    (x0 : ∀ p : V, X p) (hΩ : ∀ p : V, p ∈ Ω p) (p : V)
    (xLoc : ∀ j : Ω p, Fin (T + 1) → X j.1) (uLoc : ∀ j : Ω p, Fin T → U j.1) :
    dmpcNodeObj Ω Φ Ψ Θ x0 hΩ p xLoc uLoc =
      ((Φ p (fun j ↦ xLoc j (Fin.last T)) : ℝ) : EReal) +
        TauCeti.erealIndicator {z | z ⟨p, hΩ p⟩ 0 = x0 p} xLoc +
        ∑ t : Fin T, (((Ψ p t (fun j ↦ xLoc j t.castSucc) (fun j ↦ uLoc j t) : ℝ) : EReal) +
          TauCeti.erealIndicator
            {z : (∀ j : Ω p, Fin (T + 1) → X j.1) × (∀ j : Ω p, Fin T → U j.1) |
              z.1 ⟨p, hΩ p⟩ t.succ = Θ p t (fun j ↦ z.1 j t.castSucc) (fun j ↦ z.2 j t)}
            (xLoc, uLoc)) := rfl

/-- Centralized extended-real D-MPC objective summing terminal and stage costs across all
subsystems plus the global feasibility indicator of `IsDmpcFeasible`. -/
noncomputable def dmpcGlobalObj [Fintype V] (Φ : ∀ p : V, (∀ j : Ω p, X j.1) → ℝ)
    (Ψ : ∀ p : V, Fin T → (∀ j : Ω p, X j.1) → (∀ j : Ω p, U j.1) → ℝ)
    (Θ : ∀ p : V, Fin T → (∀ j : Ω p, X j.1) → (∀ j : Ω p, U j.1) → X p)
    (x0 : ∀ p : V, X p) (x : ∀ p : V, Fin (T + 1) → X p) (u : ∀ p : V, Fin T → U p) : EReal :=
  ((∑ p : V, (Φ p (fun j ↦ x j.1 (Fin.last T)) +
      ∑ t : Fin T, Ψ p t (fun j ↦ x j.1 t.castSucc) (fun j ↦ u j.1 t)) : ℝ) : EReal) +
    TauCeti.erealIndicator {xu | IsDmpcFeasible Ω Θ x0 xu.1 xu.2} (x, u)

lemma dmpcGlobalObj_def [Fintype V] (Φ : ∀ p : V, (∀ j : Ω p, X j.1) → ℝ)
    (Ψ : ∀ p : V, Fin T → (∀ j : Ω p, X j.1) → (∀ j : Ω p, U j.1) → ℝ)
    (Θ : ∀ p : V, Fin T → (∀ j : Ω p, X j.1) → (∀ j : Ω p, U j.1) → X p)
    (x0 : ∀ p : V, X p) (x : ∀ p : V, Fin (T + 1) → X p) (u : ∀ p : V, Fin T → U p) :
    dmpcGlobalObj Ω Φ Ψ Θ x0 x u = ((∑ p : V, (Φ p (fun j ↦ x j.1 (Fin.last T)) +
        ∑ t : Fin T, Ψ p t (fun j ↦ x j.1 t.castSucc) (fun j ↦ u j.1 t)) : ℝ) : EReal) +
      TauCeti.erealIndicator {xu | IsDmpcFeasible Ω Θ x0 xu.1 xu.2} (x, u) := rfl

private lemma dmpcNodeObj_ne_bot (Φ : ∀ p : V, (∀ j : Ω p, X j.1) → ℝ)
    (Ψ : ∀ p : V, Fin T → (∀ j : Ω p, X j.1) → (∀ j : Ω p, U j.1) → ℝ)
    (Θ : ∀ p : V, Fin T → (∀ j : Ω p, X j.1) → (∀ j : Ω p, U j.1) → X p)
    (x0 : ∀ p : V, X p) (hΩ : ∀ p : V, p ∈ Ω p) (p : V)
    (xLoc : ∀ j : Ω p, Fin (T + 1) → X j.1) (uLoc : ∀ j : Ω p, Fin T → U j.1) :
    dmpcNodeObj Ω Φ Ψ Θ x0 hΩ p xLoc uLoc ≠ ⊥ := by
  rw [dmpcNodeObj_def]
  exact EReal.add_ne_bot_iff.mpr
    ⟨EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, TauCeti.erealIndicator_ne_bot _ _⟩,
      sum_ne_bot_of_forall _ _ fun t _ ↦
        EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, TauCeti.erealIndicator_ne_bot _ _⟩⟩

/-- Exact extended-real equality between the sum of local subsystem objectives `dmpcNodeObj` and
the centralized objective `dmpcGlobalObj` when `∀ p, p ∈ Ω p`. -/
theorem sum_dmpcNodeObj_eq_dmpcGlobalObj [Fintype V]
    (Φ : ∀ p : V, (∀ j : Ω p, X j.1) → ℝ)
    (Ψ : ∀ p : V, Fin T → (∀ j : Ω p, X j.1) → (∀ j : Ω p, U j.1) → ℝ)
    (Θ : ∀ p : V, Fin T → (∀ j : Ω p, X j.1) → (∀ j : Ω p, U j.1) → X p)
    (x0 : ∀ p : V, X p) (hΩ : ∀ p : V, p ∈ Ω p)
    (x : ∀ p : V, Fin (T + 1) → X p) (u : ∀ p : V, Fin T → U p) :
    ∑ p : V, dmpcNodeObj Ω Φ Ψ Θ x0 hΩ p (fun j ↦ x j.1) (fun j ↦ u j.1) =
      dmpcGlobalObj Ω Φ Ψ Θ x0 x u := by
  classical
  by_cases hfeas : IsDmpcFeasible Ω Θ x0 x u
  · have hnode : ∀ p : V, dmpcNodeObj Ω Φ Ψ Θ x0 hΩ p (fun j ↦ x j.1) (fun j ↦ u j.1) =
        ((Φ p (fun j ↦ x j.1 (Fin.last T)) +
          ∑ t : Fin T, Ψ p t (fun j ↦ x j.1 t.castSucc) (fun j ↦ u j.1 t) : ℝ) : EReal) :=
      fun p ↦ by
        rw [dmpcNodeObj_def, TauCeti.erealIndicator_of_mem (by simpa using hfeas.1 p), add_zero]
        have htsum : (∑ t : Fin T, (((Ψ p t (fun j ↦ x j.1 t.castSucc) (fun j ↦ u j.1 t) : ℝ) :
              EReal) + TauCeti.erealIndicator
                {z : (∀ j : Ω p, Fin (T + 1) → X j.1) × (∀ j : Ω p, Fin T → U j.1) |
                  z.1 ⟨p, hΩ p⟩ t.succ = Θ p t (fun j ↦ z.1 j t.castSucc) (fun j ↦ z.2 j t)}
                (fun j ↦ x j.1, fun j ↦ u j.1))) =
            ∑ t : Fin T, ((Ψ p t (fun j ↦ x j.1 t.castSucc) (fun j ↦ u j.1 t) : ℝ) : EReal) :=
          Finset.sum_congr rfl fun t _ ↦ by
            rw [TauCeti.erealIndicator_of_mem (by simpa using hfeas.2 p t), add_zero]
        rw [htsum, coe_finset_sum_ereal, EReal.coe_add]
    rw [Finset.sum_congr rfl fun p _ ↦ hnode p, coe_finset_sum_ereal, dmpcGlobalObj_def,
      TauCeti.erealIndicator_of_mem (by simpa using hfeas), add_zero]
  · rw [dmpcGlobalObj_def, TauCeti.erealIndicator_of_notMem (by simpa using hfeas),
      EReal.coe_add_top]
    have hnot : ∃ p₀ : V, dmpcNodeObj Ω Φ Ψ Θ x0 hΩ p₀ (fun j ↦ x j.1) (fun j ↦ u j.1) = ⊤ := by
      by_contra hall; push Not at hall
      refine hfeas ⟨fun p ↦ by_contra fun hne ↦ hall p ?_,
          fun p t ↦ by_contra fun hne ↦ hall p ?_⟩
      · rw [dmpcNodeObj_def, TauCeti.erealIndicator_of_notMem (by simpa using hne),
          EReal.coe_add_top, EReal.top_add_of_ne_bot]
        exact sum_ne_bot_of_forall _ _ fun t _ ↦
          EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, TauCeti.erealIndicator_ne_bot _ _⟩
      · have ht : (((Ψ p t (fun j ↦ x j.1 t.castSucc) (fun j ↦ u j.1 t) : ℝ) : EReal) +
            TauCeti.erealIndicator
              {z : (∀ j : Ω p, Fin (T + 1) → X j.1) × (∀ j : Ω p, Fin T → U j.1) |
                z.1 ⟨p, hΩ p⟩ t.succ = Θ p t (fun j ↦ z.1 j t.castSucc) (fun j ↦ z.2 j t)}
              (fun j ↦ x j.1, fun j ↦ u j.1)) = ⊤ := by
          rw [TauCeti.erealIndicator_of_notMem (by simpa using hne), EReal.coe_add_top]
        rw [dmpcNodeObj_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t), ht,
          EReal.top_add_of_ne_bot (sum_ne_bot_of_forall _ _ fun s _ ↦
            EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, TauCeti.erealIndicator_ne_bot _ _⟩),
          EReal.add_top_of_ne_bot]
        exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, TauCeti.erealIndicator_ne_bot _ _⟩
    obtain ⟨p₀, hp₀⟩ := hnot
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p₀), hp₀, EReal.top_add_of_ne_bot]
    exact sum_ne_bot_of_forall _ _ fun p _ ↦ dmpcNodeObj_ne_bot Ω Φ Ψ Θ x0 hΩ p _ _

end GeneralDMPC

section LinearQuadraticDMPC

section Rollout
variable {V : Type*} {m_p : V → Type*} [∀ p, Fintype (m_p p)] {T : ℕ}

/-- Exact linear state trajectory at a subsystem by recursion on `t : Fin (T + 1)` from `x0_p`. -/
def dmpcLinearRollout {n : Type*} [Fintype n] (A_p : Matrix n n ℝ)
    (B_p : ∀ j : V, Matrix n (m_p j) ℝ) (Ωp : Finset V)
    (x0_p : n → ℝ) (uLoc : ∀ j : Ωp, Fin T → m_p j.1 → ℝ) : Fin (T + 1) → (n → ℝ) :=
  Fin.induction x0_p fun t prev ↦ A_p *ᵥ prev + ∑ j : Ωp, B_p j.1 *ᵥ uLoc j t

@[simp, grind =] lemma dmpcLinearRollout_zero {n : Type*} [Fintype n] (A_p : Matrix n n ℝ)
    (B_p : ∀ j : V, Matrix n (m_p j) ℝ) (Ωp : Finset V) (x0_p : n → ℝ)
    (uLoc : ∀ j : Ωp, Fin T → m_p j.1 → ℝ) :
    dmpcLinearRollout A_p B_p Ωp x0_p uLoc 0 = x0_p := Fin.induction_zero _ _

@[simp, grind =] lemma dmpcLinearRollout_succ {n : Type*} [Fintype n] (A_p : Matrix n n ℝ)
    (B_p : ∀ j : V, Matrix n (m_p j) ℝ) (Ωp : Finset V) (x0_p : n → ℝ)
    (uLoc : ∀ j : Ωp, Fin T → m_p j.1 → ℝ) (t : Fin T) :
    dmpcLinearRollout A_p B_p Ωp x0_p uLoc t.succ =
      A_p *ᵥ dmpcLinearRollout A_p B_p Ωp x0_p uLoc t.castSucc +
        ∑ j : Ωp, B_p j.1 *ᵥ uLoc j t := Fin.induction_succ _ _ t

variable {n_p : V → Type*} [∀ p, Fintype (n_p p)]

/-- Time-invariant linear discrete-time state-transition map
`x_p[t + 1] = A_p x_p[t] + ∑ j ∈ Ω_p, B_{pj} u_j[t]` at subsystem `p`. -/
def dmpcLinearStep (Ω : V → Finset V) (A : ∀ p : V, Matrix (n_p p) (n_p p) ℝ)
    (B : ∀ p j : V, Matrix (n_p p) (m_p j) ℝ) (hΩ : ∀ p : V, p ∈ Ω p) (p : V) :
    Fin T → (∀ j : Ω p, n_p j.1 → ℝ) → (∀ j : Ω p, m_p j.1 → ℝ) → n_p p → ℝ :=
  fun _ xLoc uLoc ↦ A p *ᵥ xLoc ⟨p, hΩ p⟩ + ∑ j : Ω p, B p j.1 *ᵥ uLoc j

lemma dmpcLinearStep_def (Ω : V → Finset V) (A : ∀ p : V, Matrix (n_p p) (n_p p) ℝ)
    (B : ∀ p j : V, Matrix (n_p p) (m_p j) ℝ) (hΩ : ∀ p : V, p ∈ Ω p) (p : V) :
    dmpcLinearStep (T := T) Ω A B hΩ p =
      fun _ xLoc uLoc ↦ A p *ᵥ xLoc ⟨p, hΩ p⟩ + ∑ j : Ω p, B p j.1 *ᵥ uLoc j :=
  rfl

@[simp, grind =] lemma dmpcLinearStep_apply (Ω : V → Finset V)
    (A : ∀ p : V, Matrix (n_p p) (n_p p) ℝ) (B : ∀ p j : V, Matrix (n_p p) (m_p j) ℝ)
    (hΩ : ∀ p : V, p ∈ Ω p) (p : V) (t : Fin T)
    (xLoc : ∀ j : Ω p, n_p j.1 → ℝ) (uLoc : ∀ j : Ω p, m_p j.1 → ℝ) :
    dmpcLinearStep Ω A B hΩ p t xLoc uLoc =
      A p *ᵥ xLoc ⟨p, hΩ p⟩ + ∑ j : Ω p, B p j.1 *ᵥ uLoc j :=
  rfl

/-- Linear D-MPC feasibility holds if and only if every subsystem trajectory equals
`dmpcLinearRollout`. -/
theorem isFeasible_dmpcLinear_iff_eq_rollout (Ω : V → Finset V)
    (A : ∀ p : V, Matrix (n_p p) (n_p p) ℝ) (B : ∀ p j : V, Matrix (n_p p) (m_p j) ℝ)
    (hΩ : ∀ p : V, p ∈ Ω p) (x0 : ∀ p : V, n_p p → ℝ)
    (x : ∀ p : V, Fin (T + 1) → n_p p → ℝ) (u : ∀ p : V, Fin T → m_p p → ℝ) :
    IsDmpcFeasible Ω (dmpcLinearStep Ω A B hΩ) x0 x u ↔
      ∀ p : V, ∀ t : Fin (T + 1),
        x p t = dmpcLinearRollout (A p) (B p) (Ω p) (x0 p) (fun j ↦ u j.1) t := by
  constructor
  · rintro ⟨hx0, hstep⟩ p t; induction t using Fin.induction with
    | zero => exact hx0 p
    | succ t ih => rw [hstep p t, dmpcLinearStep_apply, dmpcLinearRollout_succ, ih]
  · intro hroll; refine ⟨fun p ↦ by rw [hroll p 0, dmpcLinearRollout_zero], fun p t ↦ ?_⟩
    rw [hroll p t.succ, dmpcLinearRollout_succ, dmpcLinearStep_apply, ← hroll p t.castSucc]

end Rollout

section Matrices

/-- Strictly block-lower-triangular control-to-state convolution matrix mapping stacked local
control sequences `{u_j}_{j ∈ Ωp}` to the state trajectory over `Fin (T + 1) × n`. -/
def dmpcControlMatrix {V : Type*} {m_p : V → Type*} (T : ℕ) {n : Type*} [Fintype n]
    [DecidableEq n] (A_p : Matrix n n ℝ) (B_p : ∀ j : V, Matrix n (m_p j) ℝ) (Ωp : Finset V) :
    Matrix (Fin (T + 1) × n) ((j : Ωp) × Fin T × m_p j.1) ℝ :=
  Matrix.of fun tr jsc ↦ if jsc.2.1.1 < tr.1.1 then
    (A_p ^ (tr.1.1 - 1 - jsc.2.1.1) * B_p jsc.1.1) tr.2 jsc.2.2 else 0

@[simp, grind =] lemma dmpcControlMatrix_apply {V : Type*} {m_p : V → Type*} (T : ℕ)
    {n : Type*} [Fintype n] [DecidableEq n] (A_p : Matrix n n ℝ)
    (B_p : ∀ j : V, Matrix n (m_p j) ℝ) (Ωp : Finset V)
    (tr : Fin (T + 1) × n) (jsc : (j : Ωp) × Fin T × m_p j.1) :
    dmpcControlMatrix T A_p B_p Ωp tr jsc =
      if jsc.2.1.1 < tr.1.1 then
        (A_p ^ (tr.1.1 - 1 - jsc.2.1.1) * B_p jsc.1.1) tr.2 jsc.2.2 else 0 :=
  rfl

/-- Free-response initial-state trajectory vector `(t, r) ↦ (A_p ^ t *ᵥ x0_p) r`. -/
def dmpcInitVec (T : ℕ) {n : Type*} [Fintype n] [DecidableEq n] (A_p : Matrix n n ℝ)
    (x0_p : n → ℝ) : Fin (T + 1) × n → ℝ := fun tr ↦ (A_p ^ tr.1.1 *ᵥ x0_p) tr.2

@[simp, grind =] lemma dmpcInitVec_apply (T : ℕ) {n : Type*} [Fintype n] [DecidableEq n]
    (A_p : Matrix n n ℝ) (x0_p : n → ℝ) (tr : Fin (T + 1) × n) :
    dmpcInitVec T A_p x0_p tr = (A_p ^ tr.1.1 *ᵥ x0_p) tr.2 :=
  rfl

/-- Exact affine matrix representation of `dmpcLinearRollout` as
`dmpcControlMatrix *ᵥ uFlat + dmpcInitVec`. -/
theorem dmpcLinearRollout_eq_controlMatrix_mulVec_add_initVec
    {V : Type*} {m_p : V → Type*} [∀ p, Fintype (m_p p)] {T : ℕ}
    {n : Type*} [Fintype n] [DecidableEq n]
    (A_p : Matrix n n ℝ) (B_p : ∀ j : V, Matrix n (m_p j) ℝ) (Ωp : Finset V)
    (x0_p : n → ℝ) (uLoc : ∀ j : Ωp, Fin T → m_p j.1 → ℝ) (t : Fin (T + 1)) (r : n) :
    dmpcLinearRollout A_p B_p Ωp x0_p uLoc t r =
      (dmpcControlMatrix T A_p B_p Ωp *ᵥ (fun jsc ↦ uLoc jsc.1 jsc.2.1 jsc.2.2) +
        dmpcInitVec T A_p x0_p) (t, r) := by
  let uFlat : ((j : Ωp) × Fin T × m_p j.1) → ℝ := fun jsc ↦ uLoc jsc.1 jsc.2.1 jsc.2.2
  induction t using Fin.induction generalizing r with
  | zero =>
    rw [dmpcLinearRollout_zero, Pi.add_apply, dmpcInitVec_apply, Fin.val_zero, pow_zero,
      Matrix.one_mulVec]
    have h0 : (dmpcControlMatrix T A_p B_p Ωp *ᵥ uFlat) (0, r) = 0 := by
      simp [Matrix.mulVec, dotProduct]
    linarith
  | succ t ih =>
    rw [dmpcLinearRollout_succ, Pi.add_apply, Pi.add_apply, dmpcInitVec_apply, Fin.val_succ,
      pow_succ', ← Matrix.mulVec_mulVec]
    have hAx : (A_p *ᵥ dmpcLinearRollout A_p B_p Ωp x0_p uLoc t.castSucc) r =
        (A_p *ᵥ (fun r' ↦ (dmpcControlMatrix T A_p B_p Ωp *ᵥ uFlat) (t.castSucc, r'))) r +
          (A_p *ᵥ (A_p ^ t.1 *ᵥ x0_p)) r := by
      simp_rw [Matrix.mulVec, dotProduct, ih, Pi.add_apply, dmpcInitVec_apply, Fin.val_castSucc,
        mul_add, Finset.sum_add_distrib]; rfl
    have hL : (dmpcControlMatrix T A_p B_p Ωp *ᵥ uFlat) (t.succ, r) =
        ∑ j : Ωp, ∑ s : Fin T, if s.1 < t.1 + 1 then
          ∑ c : m_p j.1, (A_p ^ (t.1 + 1 - 1 - s.1) * B_p j.1) r c * uLoc j s c else 0 := by
      simp only [Matrix.mulVec, dotProduct, dmpcControlMatrix_apply, Fin.val_succ, uFlat,
        Fintype.sum_sigma, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hlt : s.1 < t.1 + 1 <;> simp [hlt]
    have hR1 : (A_p *ᵥ (fun r' ↦ (dmpcControlMatrix T A_p B_p Ωp *ᵥ uFlat) (t.castSucc, r'))) r =
        ∑ j : Ωp, ∑ s : Fin T, if s.1 < t.1 then
          ∑ c : m_p j.1, (A_p * (A_p ^ (t.1 - 1 - s.1) * B_p j.1)) r c * uLoc j s c else 0 := by
      simp only [Matrix.mulVec, dotProduct, dmpcControlMatrix_apply, Fin.val_castSucc,
        uFlat, Fintype.sum_sigma, Fintype.sum_prod_type, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hlt : s.1 < t.1
      · simp only [hlt, ↓reduceIte]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ ↦ by simp [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
      · simp [hlt]
    have hR2 : (∑ j : Ωp, B_p j.1 *ᵥ uLoc j t) r = ∑ j : Ωp, ∑ s : Fin T,
        if s = t then ∑ c : m_p j.1, B_p j.1 r c * uLoc j t c else 0 := by
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply]
    have hsplit : (dmpcControlMatrix T A_p B_p Ωp *ᵥ uFlat) (t.succ, r) =
        (A_p *ᵥ (fun r' ↦ (dmpcControlMatrix T A_p B_p Ωp *ᵥ uFlat) (t.castSucc, r'))) r +
          (∑ j : Ωp, B_p j.1 *ᵥ uLoc j t) r := by
      rw [hL, hR1, hR2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rcases Nat.lt_trichotomy s.1 t.1 with hlt | heq | hgt
      · have hne : s ≠ t := Fin.ne_of_lt hlt
        have hpow : t.1 - s.1 = (t.1 - 1 - s.1) + 1 := by omega
        simp [Nat.lt_succ_of_lt hlt, hlt, hne, hpow, pow_succ', Matrix.mul_assoc]
      · have hst : s = t := Fin.ext heq; subst hst; simp
      · have hne : s ≠ t := fun hs ↦ by simp [hs] at hgt
        simp [show ¬ s.1 < t.1 + 1 by omega, show ¬ s.1 < t.1 by omega, hne]
    linarith

/-- Block-diagonal state cost matrix placing stage weight `Qb` on `t < T` and terminal weight `Qfb`
at `t = T`. -/
def dmpcStateCostMatrix (T : ℕ) {n : Type*} (Qb Qfb : Matrix n n ℝ) :
    Matrix (Fin (T + 1) × n) (Fin (T + 1) × n) ℝ := Matrix.of fun ti₁ ti₂ ↦
  if ti₁.1 = ti₂.1 then (if ti₁.1.1 < T then Qb ti₁.2 ti₂.2 else Qfb ti₁.2 ti₂.2) else 0

@[simp, grind =] lemma dmpcStateCostMatrix_apply (T : ℕ) {n : Type*} (Qb Qfb : Matrix n n ℝ)
    (ti₁ ti₂ : Fin (T + 1) × n) :
    dmpcStateCostMatrix T Qb Qfb ti₁ ti₂ =
      if ti₁.1 = ti₂.1 then (if ti₁.1.1 < T then Qb ti₁.2 ti₂.2 else Qfb ti₁.2 ti₂.2) else 0 :=
  rfl

/-- Block-diagonal control cost matrix repeating stage input weight `Rb` across `Fin T`. -/
def dmpcInputCostMatrix (T : ℕ) {m : Type*} (Rb : Matrix m m ℝ) :
    Matrix (Fin T × m) (Fin T × m) ℝ :=
  Matrix.of fun tc₁ tc₂ ↦ if tc₁.1 = tc₂.1 then Rb tc₁.2 tc₂.2 else 0

@[simp, grind =] lemma dmpcInputCostMatrix_apply (T : ℕ) {m : Type*} (Rb : Matrix m m ℝ)
    (tc₁ tc₂ : Fin T × m) :
    dmpcInputCostMatrix T Rb tc₁ tc₂ = if tc₁.1 = tc₂.1 then Rb tc₁.2 tc₂.2 else 0 :=
  rfl

private lemma dmpcStateCostMatrix_transpose {T : ℕ} {n : Type*}
    {Qb Qfb : Matrix n n ℝ} (hQ : Qbᵀ = Qb) (hQf : Qfbᵀ = Qfb) :
    (dmpcStateCostMatrix T Qb Qfb)ᵀ = dmpcStateCostMatrix T Qb Qfb := by
  ext ⟨t₁, i₁⟩ ⟨t₂, i₂⟩
  simp only [Matrix.transpose_apply, dmpcStateCostMatrix_apply]
  by_cases ht : t₂ = t₁
  · subst ht; simp only [↓reduceIte]; split_ifs
    · exact congrFun (congrFun hQ i₁) i₂
    · exact congrFun (congrFun hQf i₁) i₂
  · simp [ht, Ne.symm ht]

/-- Coordinate restriction matrix selecting subsystem `p`'s own control trajectory from the stacked
neighborhood control vector `{u_j}_{j ∈ Ωp}`. -/
def dmpcLiftInputMatrix {V : Type*} {m_p : V → Type*} (T : ℕ) (Ωp : Finset V) (p : V)
    [DecidableEq V] [∀ j, DecidableEq (m_p j)] :
    Matrix (Fin T × m_p p) ((j : Ωp) × Fin T × m_p j.1) ℝ :=
  Matrix.of fun tc jsc ↦ if h : jsc.1.1 = p then
    if tc.1 = jsc.2.1 then if h ▸ jsc.2.2 = tc.2 then 1 else 0 else 0 else 0

@[simp, grind =] lemma dmpcLiftInputMatrix_apply {V : Type*} {m_p : V → Type*} (T : ℕ)
    (Ωp : Finset V) (p : V) [DecidableEq V] [∀ j, DecidableEq (m_p j)]
    (tc : Fin T × m_p p) (jsc : (j : Ωp) × Fin T × m_p j.1) :
    dmpcLiftInputMatrix (m_p := m_p) T Ωp p tc jsc =
      if h : jsc.1.1 = p then
        if tc.1 = jsc.2.1 then if h ▸ jsc.2.2 = tc.2 then 1 else 0 else 0 else 0 :=
  rfl

private lemma dmpcLiftInputMatrix_mulVec {V : Type*} {m_p : V → Type*} [∀ p, Fintype (m_p p)]
    (T : ℕ) (Ωp : Finset V) (p : V) (hp : p ∈ Ωp)
    [DecidableEq V] [∀ j, DecidableEq (m_p j)] (u : ∀ j : V, Fin T → m_p j → ℝ)
    (tc : Fin T × m_p p) :
    (dmpcLiftInputMatrix (m_p := m_p) T Ωp p *ᵥ
      (fun jsc : (j : Ωp) × Fin T × m_p j.1 ↦ u jsc.1.1 jsc.2.1 jsc.2.2)) tc = u p tc.1 tc.2 := by
  simp only [Matrix.mulVec, dotProduct, dmpcLiftInputMatrix_apply, Fintype.sum_sigma]
  rw [Finset.sum_eq_single ⟨p, hp⟩]
  · simp only [↓reduceDIte, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single tc.1]
    · simp only [↓reduceIte]; rw [Finset.sum_eq_single tc.2] <;> simp +contextual
    · intro s _ hs; simp [hs.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · intro j _ hj; have hne : j.1 ≠ p := fun h ↦ hj (Subtype.ext h); simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma dmpcQuad_conj {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (S : Matrix α α ℝ) (v : β → ℝ) (w : α → ℝ) :
    (M *ᵥ v) ⬝ᵥ (S *ᵥ w) = v ⬝ᵥ (Mᵀ *ᵥ (S *ᵥ w)) := by
  calc (M *ᵥ v) ⬝ᵥ (S *ᵥ w) = (v ᵥ* Mᵀ) ⬝ᵥ (S *ᵥ w) := by rw [Matrix.vecMul_transpose]
    _ = v ⬝ᵥ (Mᵀ *ᵥ (S *ᵥ w)) := (Matrix.dotProduct_mulVec v Mᵀ (S *ᵥ w)).symm

end Matrices

section ElimDefs
variable {V : Type*} {n_p m_p : V → Type*} [∀ p, Fintype (n_p p)] [∀ j, DecidableEq (n_p j)]

/-- Constant initial-state cost offset `(D_p^0)ᵀ Q_p D_p^0` at subsystem `p`. -/
def dmpcElimConst (T : ℕ) (A : ∀ p : V, Matrix (n_p p) (n_p p) ℝ)
    (Qb Qfb : ∀ p : V, Matrix (n_p p) (n_p p) ℝ) (x0 : ∀ p : V, n_p p → ℝ) (p : V) : ℝ :=
  dmpcInitVec T (A p) (x0 p) ⬝ᵥ
    (dmpcStateCostMatrix T (Qb p) (Qfb p) *ᵥ dmpcInitVec T (A p) (x0 p))

lemma dmpcElimConst_def (T : ℕ) (A : ∀ p : V, Matrix (n_p p) (n_p p) ℝ)
    (Qb Qfb : ∀ p : V, Matrix (n_p p) (n_p p) ℝ) (x0 : ∀ p : V, n_p p → ℝ) (p : V) :
    dmpcElimConst T A Qb Qfb x0 p =
      dmpcInitVec T (A p) (x0 p) ⬝ᵥ
        (dmpcStateCostMatrix T (Qb p) (Qfb p) *ᵥ dmpcInitVec T (A p) (x0 p)) :=
  rfl

/-- State-eliminated linear cost vector `2 C_pᵀ Q_p D_p^0` at subsystem `p`. -/
def dmpcElimLinear (T : ℕ) (Ω : V → Finset V) (A : ∀ p : V, Matrix (n_p p) (n_p p) ℝ)
    (B : ∀ p j : V, Matrix (n_p p) (m_p j) ℝ) (Qb Qfb : ∀ p : V, Matrix (n_p p) (n_p p) ℝ)
    (x0 : ∀ p : V, n_p p → ℝ) (p : V) : ((j : Ω p) × Fin T × m_p j.1) → ℝ :=
  (2 : ℝ) • ((dmpcControlMatrix T (A p) (B p) (Ω p))ᵀ *ᵥ
    (dmpcStateCostMatrix T (Qb p) (Qfb p) *ᵥ dmpcInitVec T (A p) (x0 p)))

lemma dmpcElimLinear_def (T : ℕ) (Ω : V → Finset V) (A : ∀ p : V, Matrix (n_p p) (n_p p) ℝ)
    (B : ∀ p j : V, Matrix (n_p p) (m_p j) ℝ) (Qb Qfb : ∀ p : V, Matrix (n_p p) (n_p p) ℝ)
    (x0 : ∀ p : V, n_p p → ℝ) (p : V) :
    dmpcElimLinear T Ω A B Qb Qfb x0 p =
      (2 : ℝ) • ((dmpcControlMatrix T (A p) (B p) (Ω p))ᵀ *ᵥ
        (dmpcStateCostMatrix T (Qb p) (Qfb p) *ᵥ dmpcInitVec T (A p) (x0 p))) :=
  rfl

variable [DecidableEq V] [∀ p, Fintype (m_p p)] [∀ j, DecidableEq (m_p j)]

/-- State-eliminated quadratic matrix `P_pᵀ R_p P_p + C_pᵀ Q_p C_p` at subsystem `p`. -/
def dmpcElimMatrix (T : ℕ) (Ω : V → Finset V) (A : ∀ p : V, Matrix (n_p p) (n_p p) ℝ)
    (B : ∀ p j : V, Matrix (n_p p) (m_p j) ℝ) (Qb Qfb : ∀ p : V, Matrix (n_p p) (n_p p) ℝ)
    (Rb : ∀ p : V, Matrix (m_p p) (m_p p) ℝ) (p : V) :
    Matrix ((j : Ω p) × Fin T × m_p j.1) ((j : Ω p) × Fin T × m_p j.1) ℝ :=
  (dmpcLiftInputMatrix (m_p := m_p) T (Ω p) p)ᵀ * dmpcInputCostMatrix T (Rb p) *
      dmpcLiftInputMatrix (m_p := m_p) T (Ω p) p +
    (dmpcControlMatrix T (A p) (B p) (Ω p))ᵀ * dmpcStateCostMatrix T (Qb p) (Qfb p) *
      dmpcControlMatrix T (A p) (B p) (Ω p)

lemma dmpcElimMatrix_def (T : ℕ) (Ω : V → Finset V) (A : ∀ p : V, Matrix (n_p p) (n_p p) ℝ)
    (B : ∀ p j : V, Matrix (n_p p) (m_p j) ℝ) (Qb Qfb : ∀ p : V, Matrix (n_p p) (n_p p) ℝ)
    (Rb : ∀ p : V, Matrix (m_p p) (m_p p) ℝ) (p : V) :
    dmpcElimMatrix T Ω A B Qb Qfb Rb p =
      (dmpcLiftInputMatrix (m_p := m_p) T (Ω p) p)ᵀ * dmpcInputCostMatrix T (Rb p) *
          dmpcLiftInputMatrix (m_p := m_p) T (Ω p) p +
        (dmpcControlMatrix T (A p) (B p) (Ω p))ᵀ * dmpcStateCostMatrix T (Qb p) (Qfb p) *
          dmpcControlMatrix T (A p) (B p) (Ω p) :=
  rfl

end ElimDefs

section ElimSystem
variable {V : Type*} [Fintype V] {n_p m_p : V → Type*}
variable [∀ p, Fintype (n_p p)] [∀ j, DecidableEq (n_p j)] [∀ p, Fintype (m_p p)] {T : ℕ}

/-- Constrained linear-quadratic D-MPC objective combining quadratic input/state costs with the
`EReal` indicator of the affine state-rollout equations `x_p = C_p u_{Ω_p} + D_p^0`. -/
noncomputable def dmpcSimpleModelObj (Ω : V → Finset V) (A : ∀ p : V, Matrix (n_p p) (n_p p) ℝ)
    (B : ∀ p j : V, Matrix (n_p p) (m_p j) ℝ) (Qb Qfb : ∀ p : V, Matrix (n_p p) (n_p p) ℝ)
    (Rb : ∀ p : V, Matrix (m_p p) (m_p p) ℝ) (x0 : ∀ p : V, n_p p → ℝ)
    (x : ∀ p : V, Fin (T + 1) → n_p p → ℝ) (u : ∀ p : V, Fin T → m_p p → ℝ) : EReal :=
  ((∑ p : V, ((fun tc : Fin T × m_p p ↦ u p tc.1 tc.2) ⬝ᵥ
      (dmpcInputCostMatrix T (Rb p) *ᵥ fun tc ↦ u p tc.1 tc.2) +
    (fun tr : Fin (T + 1) × n_p p ↦ x p tr.1 tr.2) ⬝ᵥ
      (dmpcStateCostMatrix T (Qb p) (Qfb p) *ᵥ fun tr ↦ x p tr.1 tr.2)) : ℝ) : EReal) +
    TauCeti.erealIndicator
      {xu : (∀ p : V, Fin (T + 1) → n_p p → ℝ) × (∀ p : V, Fin T → m_p p → ℝ) |
        ∀ p : V, (fun tr : Fin (T + 1) × n_p p ↦ xu.1 p tr.1 tr.2) =
          dmpcControlMatrix T (A p) (B p) (Ω p) *ᵥ
            (fun jsc : (j : Ω p) × Fin T × m_p j.1 ↦ xu.2 jsc.1.1 jsc.2.1 jsc.2.2) +
          dmpcInitVec T (A p) (x0 p)}
      (x, u)

lemma dmpcSimpleModelObj_def (Ω : V → Finset V) (A : ∀ p : V, Matrix (n_p p) (n_p p) ℝ)
    (B : ∀ p j : V, Matrix (n_p p) (m_p j) ℝ) (Qb Qfb : ∀ p : V, Matrix (n_p p) (n_p p) ℝ)
    (Rb : ∀ p : V, Matrix (m_p p) (m_p p) ℝ) (x0 : ∀ p : V, n_p p → ℝ)
    (x : ∀ p : V, Fin (T + 1) → n_p p → ℝ) (u : ∀ p : V, Fin T → m_p p → ℝ) :
    dmpcSimpleModelObj Ω A B Qb Qfb Rb x0 x u =
      ((∑ p : V, ((fun tc : Fin T × m_p p ↦ u p tc.1 tc.2) ⬝ᵥ
          (dmpcInputCostMatrix T (Rb p) *ᵥ fun tc ↦ u p tc.1 tc.2) +
        (fun tr : Fin (T + 1) × n_p p ↦ x p tr.1 tr.2) ⬝ᵥ
          (dmpcStateCostMatrix T (Qb p) (Qfb p) *ᵥ fun tr ↦ x p tr.1 tr.2)) : ℝ) : EReal) +
        TauCeti.erealIndicator
          {xu : (∀ p : V, Fin (T + 1) → n_p p → ℝ) × (∀ p : V, Fin T → m_p p → ℝ) |
            ∀ p : V, (fun tr : Fin (T + 1) × n_p p ↦ xu.1 p tr.1 tr.2) =
              dmpcControlMatrix T (A p) (B p) (Ω p) *ᵥ
                (fun jsc : (j : Ω p) × Fin T × m_p j.1 ↦ xu.2 jsc.1.1 jsc.2.1 jsc.2.2) +
              dmpcInitVec T (A p) (x0 p)}
          (x, u) :=
  rfl

private def dmpcSimpleRoll (T : ℕ) (Ω : V → Finset V) (A : ∀ p : V, Matrix (n_p p) (n_p p) ℝ)
    (B : ∀ p j : V, Matrix (n_p p) (m_p j) ℝ) (x0 : ∀ p : V, n_p p → ℝ)
    (u : ∀ p : V, Fin T → m_p p → ℝ) (p : V) (t : Fin (T + 1)) (r : n_p p) : ℝ :=
  (dmpcControlMatrix T (A p) (B p) (Ω p) *ᵥ
      (fun jsc : (j : Ω p) × Fin T × m_p j.1 ↦ u jsc.1.1 jsc.2.1 jsc.2.2) +
    dmpcInitVec T (A p) (x0 p)) (t, r)

variable [DecidableEq V] [∀ j, DecidableEq (m_p j)]

/-- Unconstrained state-eliminated quadratic D-MPC objective in the control trajectories `u`. -/
def dmpcFinalObj (Ω : V → Finset V) (A : ∀ p : V, Matrix (n_p p) (n_p p) ℝ)
    (B : ∀ p j : V, Matrix (n_p p) (m_p j) ℝ) (Qb Qfb : ∀ p : V, Matrix (n_p p) (n_p p) ℝ)
    (Rb : ∀ p : V, Matrix (m_p p) (m_p p) ℝ) (x0 : ∀ p : V, n_p p → ℝ)
    (u : ∀ p : V, Fin T → m_p p → ℝ) : ℝ :=
  ∑ p : V,
    let uLoc : ((j : Ω p) × Fin T × m_p j.1) → ℝ := fun jsc ↦ u jsc.1.1 jsc.2.1 jsc.2.2
    uLoc ⬝ᵥ (dmpcElimMatrix T Ω A B Qb Qfb Rb p *ᵥ uLoc) +
      dmpcElimLinear T Ω A B Qb Qfb x0 p ⬝ᵥ uLoc

lemma dmpcFinalObj_def (Ω : V → Finset V) (A : ∀ p : V, Matrix (n_p p) (n_p p) ℝ)
    (B : ∀ p j : V, Matrix (n_p p) (m_p j) ℝ) (Qb Qfb : ∀ p : V, Matrix (n_p p) (n_p p) ℝ)
    (Rb : ∀ p : V, Matrix (m_p p) (m_p p) ℝ) (x0 : ∀ p : V, n_p p → ℝ)
    (u : ∀ p : V, Fin T → m_p p → ℝ) :
    dmpcFinalObj Ω A B Qb Qfb Rb x0 u =
      ∑ p : V,
        let uLoc : ((j : Ω p) × Fin T × m_p j.1) → ℝ := fun jsc ↦ u jsc.1.1 jsc.2.1 jsc.2.2
        uLoc ⬝ᵥ (dmpcElimMatrix T Ω A B Qb Qfb Rb p *ᵥ uLoc) +
          dmpcElimLinear T Ω A B Qb Qfb x0 p ⬝ᵥ uLoc :=
  rfl

private lemma dmpcSimpleModelObj_roll_eq (Ω : V → Finset V) (hΩ : ∀ p : V, p ∈ Ω p)
    (A : ∀ p : V, Matrix (n_p p) (n_p p) ℝ) (B : ∀ p j : V, Matrix (n_p p) (m_p j) ℝ)
    (Qb Qfb : ∀ p : V, Matrix (n_p p) (n_p p) ℝ) (Rb : ∀ p : V, Matrix (m_p p) (m_p p) ℝ)
    (hQ : ∀ p, (Qb p)ᵀ = Qb p) (hQf : ∀ p, (Qfb p)ᵀ = Qfb p)
    (x0 : ∀ p : V, n_p p → ℝ) (u : ∀ p : V, Fin T → m_p p → ℝ) :
    dmpcSimpleModelObj Ω A B Qb Qfb Rb x0 (dmpcSimpleRoll T Ω A B x0 u) u =
      ((dmpcFinalObj Ω A B Qb Qfb Rb x0 u + ∑ p : V, dmpcElimConst T A Qb Qfb x0 p : ℝ) :
        EReal) := by
  have hmem : ∀ p : V, (fun tr : Fin (T + 1) × n_p p ↦ dmpcSimpleRoll T Ω A B x0 u p tr.1 tr.2) =
      dmpcControlMatrix T (A p) (B p) (Ω p) *ᵥ
        (fun jsc : (j : Ω p) × Fin T × m_p j.1 ↦ u jsc.1.1 jsc.2.1 jsc.2.2) +
      dmpcInitVec T (A p) (x0 p) := fun _ ↦ rfl
  rw [dmpcSimpleModelObj_def, TauCeti.erealIndicator_of_mem (by simpa using hmem), add_zero,
    EReal.coe_eq_coe_iff, dmpcFinalObj_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  set P := dmpcLiftInputMatrix (m_p := m_p) T (Ω p) p
  set C := dmpcControlMatrix T (A p) (B p) (Ω p)
  set Q := dmpcStateCostMatrix T (Qb p) (Qfb p)
  set R := dmpcInputCostMatrix T (Rb p)
  set D := dmpcInitVec T (A p) (x0 p)
  let uLoc : ((j : Ω p) × Fin T × m_p j.1) → ℝ := fun jsc ↦ u jsc.1.1 jsc.2.1 jsc.2.2
  have hPu : P *ᵥ uLoc = fun tc : Fin T × m_p p ↦ u p tc.1 tc.2 :=
    funext fun tc ↦ dmpcLiftInputMatrix_mulVec T (Ω p) p (hΩ p) u tc
  have hR : (fun tc : Fin T × m_p p ↦ u p tc.1 tc.2) ⬝ᵥ (R *ᵥ fun tc ↦ u p tc.1 tc.2) =
      uLoc ⬝ᵥ ((Pᵀ * R * P) *ᵥ uLoc) := by
    rw [← hPu, dmpcQuad_conj, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hsym : D ⬝ᵥ (Q *ᵥ (C *ᵥ uLoc)) = (C *ᵥ uLoc) ⬝ᵥ (Q *ᵥ D) := by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose,
      dmpcStateCostMatrix_transpose (hQ p) (hQf p)]
  have hC : (C *ᵥ uLoc) ⬝ᵥ (Q *ᵥ (C *ᵥ uLoc)) = uLoc ⬝ᵥ ((Cᵀ * Q * C) *ᵥ uLoc) := by
    rw [dmpcQuad_conj, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hw : (2 : ℝ) * ((C *ᵥ uLoc) ⬝ᵥ (Q *ᵥ D)) = dmpcElimLinear T Ω A B Qb Qfb x0 p ⬝ᵥ uLoc := by
    rw [dmpcQuad_conj, dmpcElimLinear_def, dotProduct_comm, smul_dotProduct, smul_eq_mul]
  change (fun tc : Fin T × m_p p ↦ u p tc.1 tc.2) ⬝ᵥ (R *ᵥ fun tc ↦ u p tc.1 tc.2) +
      (C *ᵥ uLoc + D) ⬝ᵥ (Q *ᵥ (C *ᵥ uLoc + D)) =
    uLoc ⬝ᵥ (dmpcElimMatrix T Ω A B Qb Qfb Rb p *ᵥ uLoc) +
      dmpcElimLinear T Ω A B Qb Qfb x0 p ⬝ᵥ uLoc + dmpcElimConst T A Qb Qfb x0 p
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, dmpcElimMatrix_def,
    dmpcElimConst_def, Matrix.add_mulVec]
  rw [hR, hC, ← hw, hsym]; ring

/-- Exact infimal-value equivalence: eliminating the state trajectories reduces `dmpcSimpleModelObj`
to `dmpcFinalObj` plus the constant offset `∑ p, dmpcElimConst T A Qb Qfb x0 p` when `Qb`, `Qfb`
are symmetric and `∀ p, p ∈ Ω p`. -/
theorem dmpcSimpleModel_equiv_final (Ω : V → Finset V) (hΩ : ∀ p : V, p ∈ Ω p)
    (A : ∀ p : V, Matrix (n_p p) (n_p p) ℝ) (B : ∀ p j : V, Matrix (n_p p) (m_p j) ℝ)
    (Qb Qfb : ∀ p : V, Matrix (n_p p) (n_p p) ℝ) (Rb : ∀ p : V, Matrix (m_p p) (m_p p) ℝ)
    (hQ : ∀ p, (Qb p)ᵀ = Qb p) (hQf : ∀ p, (Qfb p)ᵀ = Qfb p) (x0 : ∀ p : V, n_p p → ℝ) :
    (⨅ xu : (∀ p : V, Fin (T + 1) → n_p p → ℝ) × (∀ p : V, Fin T → m_p p → ℝ),
        dmpcSimpleModelObj Ω A B Qb Qfb Rb x0 xu.1 xu.2) =
      (⨅ u : (∀ p : V, Fin T → m_p p → ℝ),
        ((dmpcFinalObj Ω A B Qb Qfb Rb x0 u + ∑ p : V, dmpcElimConst T A Qb Qfb x0 p : ℝ) :
          EReal)) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun u ↦ ?_
    rw [← dmpcSimpleModelObj_roll_eq Ω hΩ A B Qb Qfb Rb hQ hQf x0 u]
    exact iInf_le _ (dmpcSimpleRoll T Ω A B x0 u, u)
  · refine le_iInf fun ⟨x, u⟩ ↦ ?_
    by_cases hfeas : ∀ p : V, (fun tr : Fin (T + 1) × n_p p ↦ x p tr.1 tr.2) =
        dmpcControlMatrix T (A p) (B p) (Ω p) *ᵥ
          (fun jsc : (j : Ω p) × Fin T × m_p j.1 ↦ u jsc.1.1 jsc.2.1 jsc.2.2) +
        dmpcInitVec T (A p) (x0 p)
    · have hxeq : x = dmpcSimpleRoll T Ω A B x0 u := by ext p t r; exact congrFun (hfeas p) (t, r)
      rw [hxeq, dmpcSimpleModelObj_roll_eq Ω hΩ A B Qb Qfb Rb hQ hQf x0 u]; exact iInf_le _ u
    · rw [dmpcSimpleModelObj_def, TauCeti.erealIndicator_of_notMem (by simpa using hfeas),
        EReal.coe_add_top]; exact le_top

/-- Minimizers `(x, u)` of `dmpcSimpleModelObj` correspond bijectively to `x = dmpcLinearRollout`
paired with unconstrained minimizers `u` of `dmpcFinalObj` when `Qb`, `Qfb` are symmetric and
`∀ p, p ∈ Ω p`. -/
theorem isMinOn_dmpcSimpleModel_iff_final (Ω : V → Finset V) (hΩ : ∀ p : V, p ∈ Ω p)
    (A : ∀ p : V, Matrix (n_p p) (n_p p) ℝ) (B : ∀ p j : V, Matrix (n_p p) (m_p j) ℝ)
    (Qb Qfb : ∀ p : V, Matrix (n_p p) (n_p p) ℝ) (Rb : ∀ p : V, Matrix (m_p p) (m_p p) ℝ)
    (hQ : ∀ p, (Qb p)ᵀ = Qb p) (hQf : ∀ p, (Qfb p)ᵀ = Qfb p) (x0 : ∀ p : V, n_p p → ℝ)
    (x : ∀ p : V, Fin (T + 1) → n_p p → ℝ) (u : ∀ p : V, Fin T → m_p p → ℝ) :
    IsMinOn (fun xu : (∀ p : V, Fin (T + 1) → n_p p → ℝ) × (∀ p : V, Fin T → m_p p → ℝ) ↦
        dmpcSimpleModelObj Ω A B Qb Qfb Rb x0 xu.1 xu.2) Set.univ (x, u) ↔
      (∀ p t, x p t = dmpcLinearRollout (A p) (B p) (Ω p) (x0 p) (fun j ↦ u j.1) t) ∧
        IsMinOn (dmpcFinalObj Ω A B Qb Qfb Rb x0) Set.univ u := by
  have hxRoll : ∀ (u' : ∀ p : V, Fin T → m_p p → ℝ) (p : V) (t : Fin (T + 1)),
      dmpcSimpleRoll T Ω A B x0 u' p t =
        dmpcLinearRollout (A p) (B p) (Ω p) (x0 p) (fun j ↦ u' j.1) t :=
    fun u' p t ↦ funext fun r ↦
      (dmpcLinearRollout_eq_controlMatrix_mulVec_add_initVec (A p) (B p) (Ω p) (x0 p)
        (fun j ↦ u' j.1) t r).symm
  constructor
  · intro hmin
    have hle := hmin (Set.mem_univ (dmpcSimpleRoll T Ω A B x0 u, u))
    have hfeas : ∀ p : V, (fun tr : Fin (T + 1) × n_p p ↦ x p tr.1 tr.2) =
        dmpcControlMatrix T (A p) (B p) (Ω p) *ᵥ
          (fun jsc : (j : Ω p) × Fin T × m_p j.1 ↦ u jsc.1.1 jsc.2.1 jsc.2.2) +
        dmpcInitVec T (A p) (x0 p) := by
      by_contra hnot
      change dmpcSimpleModelObj Ω A B Qb Qfb Rb x0 x u ≤
        dmpcSimpleModelObj Ω A B Qb Qfb Rb x0 (dmpcSimpleRoll T Ω A B x0 u) u at hle
      rw [dmpcSimpleModelObj_def, TauCeti.erealIndicator_of_notMem (by simpa using hnot),
        EReal.coe_add_top, dmpcSimpleModelObj_roll_eq Ω hΩ A B Qb Qfb Rb hQ hQf x0 u] at hle
      exact (EReal.coe_ne_top _) (top_le_iff.mp hle)
    have hxeq : x = dmpcSimpleRoll T Ω A B x0 u := by ext p t r; exact congrFun (hfeas p) (t, r)
    refine ⟨fun p t ↦ by rw [hxeq, hxRoll], fun u' _ ↦ ?_⟩
    have hle' := hmin (Set.mem_univ (dmpcSimpleRoll T Ω A B x0 u', u'))
    change dmpcSimpleModelObj Ω A B Qb Qfb Rb x0 x u ≤
      dmpcSimpleModelObj Ω A B Qb Qfb Rb x0 (dmpcSimpleRoll T Ω A B x0 u') u' at hle'
    rw [hxeq, dmpcSimpleModelObj_roll_eq Ω hΩ A B Qb Qfb Rb hQ hQf x0 u,
      dmpcSimpleModelObj_roll_eq Ω hΩ A B Qb Qfb Rb hQ hQf x0 u', EReal.coe_le_coe_iff] at hle'
    change dmpcFinalObj Ω A B Qb Qfb Rb x0 u ≤ dmpcFinalObj Ω A B Qb Qfb Rb x0 u'; linarith
  · rintro ⟨hroll, hmin_u⟩ ⟨x', u'⟩ _
    change dmpcSimpleModelObj Ω A B Qb Qfb Rb x0 x u ≤
      dmpcSimpleModelObj Ω A B Qb Qfb Rb x0 x' u'
    have hxeq : x = dmpcSimpleRoll T Ω A B x0 u := by ext p t r; rw [hroll p t, ← hxRoll u p t]
    rw [hxeq, dmpcSimpleModelObj_roll_eq Ω hΩ A B Qb Qfb Rb hQ hQf x0 u]
    by_cases hfeas' : ∀ p : V, (fun tr : Fin (T + 1) × n_p p ↦ x' p tr.1 tr.2) =
        dmpcControlMatrix T (A p) (B p) (Ω p) *ᵥ
          (fun jsc : (j : Ω p) × Fin T × m_p j.1 ↦ u' jsc.1.1 jsc.2.1 jsc.2.2) +
        dmpcInitVec T (A p) (x0 p)
    · have hx'eq : x' = dmpcSimpleRoll T Ω A B x0 u' := by
        ext p t r; exact congrFun (hfeas' p) (t, r)
      rw [hx'eq, dmpcSimpleModelObj_roll_eq Ω hΩ A B Qb Qfb Rb hQ hQf x0 u', EReal.coe_le_coe_iff]
      have hle_u : dmpcFinalObj Ω A B Qb Qfb Rb x0 u ≤ dmpcFinalObj Ω A B Qb Qfb Rb x0 u' :=
        hmin_u (Set.mem_univ u')
      linarith
    · rw [dmpcSimpleModelObj_def, TauCeti.erealIndicator_of_notMem (by simpa using hfeas'),
        EReal.coe_add_top]; exact le_top

end ElimSystem

end LinearQuadraticDMPC

end DMPC

/-! ### 3. Power Grid Linearized State Estimation -/

section PowerGridStateEstimation

/-- Local quadratic measurement-residual objective `(1 / 2) * ‖y_p - H_p *ᵥ xLoc‖ ^ 2` in the
Euclidean `L²` norm. -/
noncomputable def powerEstimationNodeObj {m ι : Type*} [Fintype m]
    (S_p : Finset ι) (y_p : m → ℝ) (H_p : Matrix m S_p ℝ) (xLoc : S_p → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖WithLp.toLp 2 (y_p - H_p *ᵥ xLoc)‖ ^ 2

lemma powerEstimationNodeObj_def {m ι : Type*} [Fintype m]
    (S_p : Finset ι) (y_p : m → ℝ) (H_p : Matrix m S_p ℝ) (xLoc : S_p → ℝ) :
    powerEstimationNodeObj S_p y_p H_p xLoc =
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (y_p - H_p *ᵥ xLoc)‖ ^ 2 := rfl

/-- Global linearized power-grid state estimation objective
`∑ p, (1 / 2) * ‖y_p - H_p *ᵥ x_{S_p}‖ ^ 2`. -/
noncomputable def powerEstimationObj {V ι : Type*} [Fintype V] {m_p : V → Type*}
    [∀ p, Fintype (m_p p)] (S : V → Finset ι) (y : ∀ p : V, m_p p → ℝ)
    (H : ∀ p : V, Matrix (m_p p) (S p) ℝ) (x : ι → ℝ) : ℝ :=
  ∑ p : V, (1 / 2 : ℝ) * ‖WithLp.toLp 2 (y p - H p *ᵥ fun l : S p ↦ x l.1)‖ ^ 2

lemma powerEstimationObj_def {V ι : Type*} [Fintype V] {m_p : V → Type*}
    [∀ p, Fintype (m_p p)] (S : V → Finset ι) (y : ∀ p : V, m_p p → ℝ)
    (H : ∀ p : V, Matrix (m_p p) (S p) ℝ) (x : ι → ℝ) :
    powerEstimationObj S y H x =
      ∑ p : V, (1 / 2 : ℝ) * ‖WithLp.toLp 2 (y p - H p *ᵥ fun l : S p ↦ x l.1)‖ ^ 2 := rfl

/-- `powerEstimationObj` coincides with `primalObjective S` applied to `powerEstimationNodeObj`. -/
theorem powerEstimationObj_eq_primalObjective {V ι : Type*} [Fintype V] {m_p : V → Type*}
    [∀ p, Fintype (m_p p)] (S : V → Finset ι) (y : ∀ p : V, m_p p → ℝ)
    (H : ∀ p : V, Matrix (m_p p) (S p) ℝ) (x : ι → ℝ) :
    powerEstimationObj S y H x =
      primalObjective S (fun p ↦ powerEstimationNodeObj (S p) (y p) (H p)) x := by
  rw [powerEstimationObj_def, primalObjective_def]; rfl

/-- Convexity of each area's quadratic residual objective `powerEstimationNodeObj`. -/
theorem convexOn_powerEstimationNodeObj {m ι : Type*} [Fintype m]
    (S_p : Finset ι) (y_p : m → ℝ) (H_p : Matrix m S_p ℝ) :
    ConvexOn ℝ Set.univ (powerEstimationNodeObj S_p y_p H_p) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [powerEstimationNodeObj_def, smul_eq_mul]
  have hlin : WithLp.toLp 2 (y_p - H_p *ᵥ (a • u + b • v)) =
      a • WithLp.toLp 2 (y_p - H_p *ᵥ u) + b • WithLp.toLp 2 (y_p - H_p *ᵥ v) := by
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, Pi.sub_apply, Matrix.mulVec_add, Matrix.mulVec_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -(y_p i) * hab
  rw [hlin]
  have hnorm := convexOn_norm_sq.2 (Set.mem_univ (WithLp.toLp 2 (y_p - H_p *ᵥ u)))
    (Set.mem_univ (WithLp.toLp 2 (y_p - H_p *ᵥ v))) ha hb hab
  simp only [smul_eq_mul] at hnorm
  linarith [mul_le_mul_of_nonneg_left hnorm (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- Convexity of the global linearized power-grid state estimation objective
`powerEstimationObj`. -/
theorem convexOn_powerEstimationObj {V ι : Type*} [Fintype V] {m_p : V → Type*}
    [∀ p, Fintype (m_p p)] (S : V → Finset ι) (y : ∀ p : V, m_p p → ℝ)
    (H : ∀ p : V, Matrix (m_p p) (S p) ℝ) :
    ConvexOn ℝ Set.univ (powerEstimationObj S y H) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  simp only [powerEstimationObj_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have hres : (fun l : S p ↦ (a • x₁ + b • x₂) l.1) =
      a • (fun l : S p ↦ x₁ l.1) + b • (fun l : S p ↦ x₂ l.1) := rfl
  have hnode := (convexOn_powerEstimationNodeObj (S p) (y p) (H p)).2
    (Set.mem_univ (fun l : S p ↦ x₁ l.1)) (Set.mem_univ (fun l : S p ↦ x₂ l.1)) ha hb hab
  simp only [powerEstimationNodeObj_def, smul_eq_mul] at hnode
  rw [hres]; exact hnode

/-- When each state component `l` is owned by area `owner l` (`l ∈ S (owner l)`) and every area
depending on `l` is either `owner l` or adjacent to `owner l` in `G`, the variable family `S` is
star-shaped. -/
theorem isStarShapedVariable_powerEstimation {V ι : Type*} [Fintype V]
    (G : SimpleGraph V) (S : V → Finset ι) (owner : ι → V)
    (hown : ∀ l : ι, l ∈ S (owner l))
    (hadj : ∀ p : V, ∀ l : ι, l ∈ S p → p = owner l ∨ G.Adj (owner l) p) :
    IsStarShapedVariable G S := by
  rw [isStarShapedVariable_iff]; intro l
  refine ⟨owner l, hown l, fun v hv hne ↦ (hadj v l hv).resolve_left hne⟩

end PowerGridStateEstimation

end Papers.arxiv_1312_0263
