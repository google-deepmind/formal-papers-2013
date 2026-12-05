module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# 1D Advection: DG Mesh, Numerical Fluxes, Strong/Weak Forms, and Quadrature

Section 3 and Section 3.1 (lines 931--1055) of Wilcox, Stadler, Bui-Thanh, and Ghattas,
*Discretely exact derivatives for hyperbolic PDE-constrained optimization problems discretized by
the discontinuous Galerkin method* (`arXiv:1311.6900`, `dggradient_clean.tex`; public domain
`http://creativecommons.org/publicdomain/`).

All results are proven under standard Lean axioms. The semi-discrete Lagrangian, discrete adjoint,
and consistency results are formalized in `Papers.«arxiv-1311.6900».AdvectionAdjoint`, and the
discrete gradient, formalization note counterexamples, and two-element witness are formalized in
`Papers.«arxiv-1311.6900».AdvectionGradient`.

- **Main declarations**: `Mesh1D`, `jump1D`, `diff1D`, `mean1D`, `advNumFlux`, `advAdjNumFlux`,
  `advAdjOutflowExt`, `advStrongRHS`, `advStrong1RHS`, `advWeakRHS`, `IsLinearQuad`,
  `exactSpatialQuad`, `discreteSpatialQuad`, `midpointSpatialQuad`, `IsElemC1`, `IsRectC1`,
  `adv_strongRHS_eq_strong1RHS`, `adv_strong_eq_weak_exact`.
- **Source correspondence**: lines 943–995 (Eqs. (15)–(17)); lines 1036–1055 (Eq. (18)).
-/

public section

open MeasureTheory Set
open scoped BigOperators Interval

namespace Papers.arxiv_1311_6900.Advection

/-! ### 1D DG mesh and element geometry -/

/-- One-dimensional mesh on `[nodes 0, nodes (Fin.last (M + 1))]` with `M + 1` elements. -/
@[ext] structure Mesh1D (M : ℕ) where
  /-- Strictly increasing mesh nodes `x₀ < x₁ < ⋯ < x_{M+1}`. -/
  nodes : Fin (M + 2) → ℝ
  /-- Strict monotonicity of the mesh nodes. -/
  strictMono : StrictMono nodes

namespace Mesh1D
variable {M : ℕ} (m : Mesh1D M)
/-- Left domain boundary `x_l = nodes 0`. -/
@[expose] def leftBoundary : ℝ := m.nodes 0
theorem leftBoundary_def : m.leftBoundary = m.nodes 0 := rfl
/-- Right domain boundary `x_r = nodes (Fin.last (M + 1))`. -/
@[expose] def rightBoundary : ℝ := m.nodes (Fin.last (M + 1))
theorem rightBoundary_def : m.rightBoundary = m.nodes (Fin.last (M + 1)) := rfl
/-- Left endpoint of element `e : Fin (M + 1)`. -/
@[expose] def elemLeft (e : Fin (M + 1)) : ℝ := m.nodes e.castSucc
theorem elemLeft_def (e : Fin (M + 1)) : m.elemLeft e = m.nodes e.castSucc := rfl
/-- Right endpoint of element `e : Fin (M + 1)`. -/
@[expose] def elemRight (e : Fin (M + 1)) : ℝ := m.nodes e.succ
theorem elemRight_def (e : Fin (M + 1)) : m.elemRight e = m.nodes e.succ := rfl
/-- Interior face node `i : Fin M`, shared between element `i.castSucc` and `i.succ`. -/
@[expose] def interiorNode (i : Fin M) : ℝ := m.nodes i.succ.castSucc
theorem interiorNode_def (i : Fin M) : m.interiorNode i = m.nodes i.succ.castSucc := rfl
@[simp, grind =] theorem elemLeft_zero : m.elemLeft 0 = m.leftBoundary := rfl
@[simp, grind =] theorem elemRight_last : m.elemRight (Fin.last M) = m.rightBoundary := by
  simp only [elemRight_def, rightBoundary_def, Fin.succ_last]
@[simp, grind =] theorem elemRight_castSucc_eq_interiorNode (i : Fin M) :
    m.elemRight i.castSucc = m.interiorNode i := by
  simp only [elemRight_def, interiorNode_def, Fin.castSucc_succ]
@[simp, grind =] theorem elemLeft_succ_eq_interiorNode (i : Fin M) :
    m.elemLeft i.succ = m.interiorNode i := rfl
/-- Every element has positive length: `elemLeft e < elemRight e`. -/
theorem elemLeft_lt_elemRight (e : Fin (M + 1)) : m.elemLeft e < m.elemRight e :=
  m.strictMono Fin.castSucc_lt_succ
/-- Every element has ordered endpoints: `elemLeft e ≤ elemRight e`. -/
theorem elemLeft_le_elemRight (e : Fin (M + 1)) : m.elemLeft e ≤ m.elemRight e :=
  (m.elemLeft_lt_elemRight e).le
/-- Every mesh node lies in `[leftBoundary, rightBoundary]`. -/
theorem node_mem_domain (k : Fin (M + 2)) :
    m.nodes k ∈ Set.Icc m.leftBoundary m.rightBoundary :=
  ⟨m.strictMono.monotone (Fin.zero_le k), m.strictMono.monotone (Fin.le_last k)⟩
/-- Every element `[elemLeft e, elemRight e]` is contained in `[leftBoundary, rightBoundary]`. -/
theorem elem_subset_domain (e : Fin (M + 1)) :
    Set.Icc (m.elemLeft e) (m.elemRight e) ⊆ Set.Icc m.leftBoundary m.rightBoundary :=
  fun _ hx ↦ ⟨(m.node_mem_domain e.castSucc).1.trans hx.1, hx.2.trans (m.node_mem_domain e.succ).2⟩
end Mesh1D

/-! ### 1D scalar DG interface operators and numerical fluxes -/

section InterfaceAndFlux
noncomputable section
/-- 1D scalar jump operator `⟦u_h⟧ = u_h⁻ n⁻ + u_h⁺ (-n⁻)` (line 944). -/
@[expose] def jump1D (uMinus uPlus nMinus : ℝ) : ℝ := uMinus * nMinus + uPlus * (-nMinus)
theorem jump1D_def : jump1D = fun uM uP nM ↦ uM * nM + uP * (-nM) := rfl
@[simp, grind =] theorem jump1D_apply (uM uP nM : ℝ) :
    jump1D uM uP nM = uM * nM + uP * (-nM) := rfl
@[grind =] theorem jump1D_pos_one (uL uR : ℝ) :
    jump1D uL uR 1 = uL - uR := by simp; ring
@[grind =] theorem jump1D_neg_one (uL uR : ℝ) :
    jump1D uR uL (-1) = uL - uR := by simp; ring
@[grind =] theorem jump1D_self (u nM : ℝ) : jump1D u u nM = 0 := by simp
/-- `jump1D` is symmetric when swapping traces and negating `n⁻`. -/
theorem jump1D_swap (uM uP nM : ℝ) : jump1D uP uM (-nM) = jump1D uM uP nM := by simp; ring

/-- 1D scalar difference operator `[u_h] = u_h⁻ - u_h⁺` (line 945). -/
@[expose] def diff1D (uMinus uPlus : ℝ) : ℝ := uMinus - uPlus
theorem diff1D_def : diff1D = fun uM uP ↦ uM - uP := rfl
@[simp, grind =] theorem diff1D_apply (uM uP : ℝ) : diff1D uM uP = uM - uP := rfl

/-- 1D scalar mean operator `{{u_h}} = (u_h⁻ + u_h⁺) / 2` (line 946). -/
@[expose] def mean1D (uMinus uPlus : ℝ) : ℝ := (uMinus + uPlus) / 2
theorem mean1D_def : mean1D = fun uM uP ↦ (uM + uP) / 2 := rfl
@[simp, grind =] theorem mean1D_apply (uM uP : ℝ) : mean1D uM uP = (uM + uP) / 2 := rfl
/-- `mean1D` is symmetric in its two arguments. -/
theorem mean1D_comm (uL uR : ℝ) : mean1D uL uR = mean1D uR uL := by simp; ring
@[grind =] theorem mean1D_self (u : ℝ) : mean1D u u = u := by simp

/-- State numerical flux `(a u_h)† = a {{u_h}} + (1/2) |a| (1 - α) ⟦u_h⟧` (Eq. (17)). -/
@[expose] def advNumFlux (a α uM uP nM : ℝ) : ℝ :=
  a * mean1D uM uP + (1 / 2) * |a| * (1 - α) * jump1D uM uP nM
theorem advNumFlux_def : advNumFlux = fun a α uM uP nM ↦
    a * mean1D uM uP + (1 / 2) * |a| * (1 - α) * jump1D uM uP nM := rfl
@[simp, grind =] theorem advNumFlux_apply (a α uM uP nM : ℝ) :
    advNumFlux a α uM uP nM = a * mean1D uM uP + (1 / 2) * |a| * (1 - α) * jump1D uM uP nM := rfl
@[grind =] theorem advNumFlux_self (a α u nM : ℝ) : advNumFlux a α u u nM = a * u := by simp
/-- `advNumFlux` is single-valued across a shared interior interface. -/
theorem advNumFlux_swap (a α uM uP nM : ℝ) :
    advNumFlux a α uP uM (-nM) = advNumFlux a α uM uP nM := by
  simp only [advNumFlux_apply, mean1D_comm, jump1D_swap]
/-- For `α = 0` and `0 ≤ a`, `advNumFlux` is upwind (`a * uM` at `1`, `a * uP` at `-1`). -/
theorem advNumFlux_upwind_pos {a : ℝ} (ha : 0 ≤ a) (uM uP : ℝ) :
    advNumFlux a 0 uM uP 1 = a * uM ∧ advNumFlux a 0 uM uP (-1) = a * uP := by
  simp only [advNumFlux_apply, mean1D_apply, jump1D_apply, abs_of_nonneg ha]; constructor <;> ring

/-- Adjoint numerical flux `(a p_h)†` (Eq. (20b), line 1125). -/
@[expose] def advAdjNumFlux (a α pM pP nM : ℝ) : ℝ :=
  a * mean1D pM pP + (1 / 2) * a * (α - 1) * jump1D pM pP nM
theorem advAdjNumFlux_def : advAdjNumFlux = fun a α pM pP nM ↦
    a * mean1D pM pP + (1 / 2) * a * (α - 1) * jump1D pM pP nM := rfl
@[simp, grind =] theorem advAdjNumFlux_apply (a α pM pP nM : ℝ) :
    advAdjNumFlux a α pM pP nM = a * mean1D pM pP + (1 / 2) * a * (α - 1) * jump1D pM pP nM := rfl
@[grind =] theorem advAdjNumFlux_self (a α p nM : ℝ) : advAdjNumFlux a α p p nM = a * p := by
  simp
/-- `advAdjNumFlux` is single-valued across a shared interior interface. -/
theorem advAdjNumFlux_swap (a α pM pP nM : ℝ) :
    advAdjNumFlux a α pP pM (-nM) = advAdjNumFlux a α pM pP nM := by
  simp only [advAdjNumFlux_apply, mean1D_comm, jump1D_swap]

/-- Outflow exterior adjoint value `p_h^+` on `Γ_r` (Eq. (20c), line 1129). -/
@[expose] def advAdjOutflowExt (a α jGD pM : ℝ) : ℝ :=
  -jGD / (a * (1 - α / 2)) - (α / (2 - α)) * pM
theorem advAdjOutflowExt_def : advAdjOutflowExt = fun a α jGD pM ↦
    -jGD / (a * (1 - α / 2)) - (α / (2 - α)) * pM := rfl
@[simp, grind =] theorem advAdjOutflowExt_apply (a α jGD pM : ℝ) :
    advAdjOutflowExt a α jGD pM = -jGD / (a * (1 - α / 2)) - (α / (2 - α)) * pM := rfl

/-- On `Γ_r` (`n⁻ = 1`), `advAdjOutflowExt` gives `1 * (a p_h)† = -j'_Γ(u_h)`. -/
theorem advAdjNumFlux_outflowBC {a α jGD pM : ℝ} (ha : a ≠ 0) (hα : α ≠ 2) :
    1 * advAdjNumFlux a α pM (advAdjOutflowExt a α jGD pM) 1 = -jGD := by
  have h2α : 2 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have h1α : 1 - α / 2 ≠ 0 := fun h ↦ h2α (by linarith)
  simp [mean1D_apply, advAdjOutflowExt_apply]; field_simp [ha, h2α, h1α]; ring

/-- Explicit discrepancy witness for prose line 1134 (`-1 ≠ 1`). -/
theorem advAdjNumFlux_outflowBC_prose_discrepancy :
    1 * advAdjNumFlux 1 0 0 (advAdjOutflowExt 1 0 1 0) 1 = -1 ∧
      1 * advAdjNumFlux 1 0 0 (advAdjOutflowExt 1 0 1 0) 1 ≠ (1 : ℝ) := by
  have h := advAdjNumFlux_outflowBC (a := 1) (α := 0) (jGD := 1) (pM := 0) one_ne_zero (by norm_num)
  exact ⟨h, by rw [h]; norm_num⟩

/-- Remark 3: for `0 ≤ a`, `advAdjNumFlux` equals `-advNumFlux (-a) ...`. -/
theorem advAdjNumFlux_eq_reversed_advNumFlux {a : ℝ} (ha : 0 ≤ a) (α pM pP nM : ℝ) :
    advAdjNumFlux a α pM pP nM = -(advNumFlux (-a) α pM pP nM) := by
  simp only [advAdjNumFlux_apply, advNumFlux_apply, abs_neg, abs_of_nonneg ha]; ring
end
end InterfaceAndFlux

/-! ### Strong form, interior-face pairing, rewritten strong form, and weak form -/

section StrongAndWeakForms
noncomputable section
/-- Interior-face pairing identity (line 1047). -/
theorem adv_interior_face_pairing (a α uL uR pL pR : ℝ) :
    1 * (a * uL - advNumFlux a α uL uR 1) * pL +
      (-1) * (a * uR - advNumFlux a α uR uL (-1)) * pR =
      (1 / 2) * |a| * (α - 1) * jump1D uL uR 1 * jump1D pL pR 1 +
        a * jump1D uL uR 1 * mean1D pL pR := by simp; ring

/-- Nonnegative-velocity variant of `adv_interior_face_pairing`. -/
theorem adv_interior_face_pairing_of_nonneg {a : ℝ} (ha : 0 ≤ a) (α uL uR pL pR : ℝ) :
    1 * (a * uL - advNumFlux a α uL uR 1) * pL +
      (-1) * (a * uR - advNumFlux a α uR uL (-1)) * pR =
      (1 / 2) * a * (α - 1) * jump1D uL uR 1 * jump1D pL pR 1 +
        a * jump1D uL uR 1 * mean1D pL pR := by rw [adv_interior_face_pairing, abs_of_nonneg ha]

/-- Left inflow boundary (`Γ_l`, `n⁻ = -1`, `u⁺ = u_l`) identity (lines 986, 1053--1054). -/
theorem adv_boundary_left_term {a : ℝ} (ha : 0 ≤ a) (α uM uIn pM : ℝ) :
    (-1) * (a * uM - advNumFlux a α uM uIn (-1)) * pM =
        (-1) * (a * (1 / 2) * pM + a * (1 / 2) * (α - 1) * (-1) * pM) * (uM - uIn) ∧
      (-1) * (a * uM - advNumFlux a α uM uIn (-1)) * pM =
        -(a * (2 - α) / 2) * pM * (uM - uIn) := by
  simp only [advNumFlux_apply, mean1D_apply, jump1D_apply, abs_of_nonneg ha]; constructor <;> ring

/-- Right outflow boundary (`Γ_r`, `n⁻ = 1`, `u⁺ = u⁻`) term vanishes identically. -/
theorem adv_boundary_right_term (a α uM pM : ℝ) :
    1 * (a * uM - advNumFlux a α uM uM 1) * pM = 0 := by simp

/-- Total strong-form boundary RHS (Eq. (16), line 986). -/
@[expose] def advStrongRHS {M : ℕ} (aNode : Fin (M + 2) → ℝ) (α uIn : ℝ)
    (uL uR pL pR : Fin (M + 1) → ℝ) : ℝ :=
  ∑ e : Fin (M + 1), ((-1) * (aNode e.castSucc * uL e - advNumFlux (aNode e.castSucc) α
      (uL e) (Fin.cases uIn (fun i ↦ uR i.castSucc) e) (-1)) * pL e +
    1 * (aNode e.succ * uR e - advNumFlux (aNode e.succ) α (uR e)
      (Fin.lastCases (uR (Fin.last M)) (fun i ↦ uL i.succ) e) 1) * pR e)
theorem advStrongRHS_def {M : ℕ} (aNode : Fin (M + 2) → ℝ) (α uIn : ℝ)
    (uL uR pL pR : Fin (M + 1) → ℝ) : advStrongRHS aNode α uIn uL uR pL pR =
      ∑ e : Fin (M + 1), ((-1) * (aNode e.castSucc * uL e - advNumFlux (aNode e.castSucc) α
          (uL e) (Fin.cases uIn (fun i ↦ uR i.castSucc) e) (-1)) * pL e +
        1 * (aNode e.succ * uR e - advNumFlux (aNode e.succ) α (uR e)
          (Fin.lastCases (uR (Fin.last M)) (fun i ↦ uL i.succ) e) 1) * pR e) := rfl

/-- Interior-face sum in Eq. (18) (lines 1051--1052). -/
@[expose] def advStrong1InteriorRHS {M : ℕ} (aNode : Fin (M + 2) → ℝ) (α : ℝ)
    (uL uR pL pR : Fin (M + 1) → ℝ) : ℝ :=
  ∑ e : Fin (M + 1), (Fin.cases 0 (fun i ↦ (-1) * advAdjNumFlux (aNode i.succ.castSucc) α
        (pL i.succ) (pR i.castSucc) (-1) * uL i.succ) e +
      Fin.lastCases 0 (fun i ↦ 1 * advAdjNumFlux (aNode i.castSucc.succ) α
        (pR i.castSucc) (pL i.succ) 1 * uR i.castSucc) e)
theorem advStrong1InteriorRHS_def {M : ℕ} (aNode : Fin (M + 2) → ℝ) (α : ℝ)
    (uL uR pL pR : Fin (M + 1) → ℝ) : advStrong1InteriorRHS aNode α uL uR pL pR =
      ∑ e : Fin (M + 1), (Fin.cases 0 (fun i ↦ (-1) * advAdjNumFlux (aNode i.succ.castSucc) α
          (pL i.succ) (pR i.castSucc) (-1) * uL i.succ) e +
        Fin.lastCases 0 (fun i ↦ 1 * advAdjNumFlux (aNode i.castSucc.succ) α
          (pR i.castSucc) (pL i.succ) 1 * uR i.castSucc) e) := rfl

/-- Left inflow boundary term in Eq. (18) (lines 1053--1054). -/
@[expose] def advStrong1LeftBCRHS (aL α uIn uLM pLM : ℝ) : ℝ :=
  (-1) * (aL * (1 / 2) * pLM + aL * (1 / 2) * (α - 1) * (-1) * pLM) * (uLM - uIn)
theorem advStrong1LeftBCRHS_def (aL α uIn uLM pLM : ℝ) : advStrong1LeftBCRHS aL α uIn uLM pLM =
    (-1) * (aL * (1 / 2) * pLM + aL * (1 / 2) * (α - 1) * (-1) * pLM) * (uLM - uIn) := rfl

/-- Total RHS of the rewritten strong form Eq. (18) (lines 1051--1054). -/
@[expose] def advStrong1RHS {M : ℕ} (aNode : Fin (M + 2) → ℝ) (α uIn : ℝ)
    (uL uR pL pR : Fin (M + 1) → ℝ) : ℝ :=
  advStrong1InteriorRHS aNode α uL uR pL pR + advStrong1LeftBCRHS (aNode 0) α uIn (uL 0) (pL 0)
theorem advStrong1RHS_def {M : ℕ} (aNode : Fin (M + 2) → ℝ) (α uIn : ℝ)
    (uL uR pL pR : Fin (M + 1) → ℝ) : advStrong1RHS aNode α uIn uL uR pL pR =
      advStrong1InteriorRHS aNode α uL uR pL pR +
        advStrong1LeftBCRHS (aNode 0) α uIn (uL 0) (pL 0) := rfl

/-- Rearranging elementwise interior contributions into a sum over interior faces `Fin M`. -/
theorem advStrong1InteriorRHS_eq_faceSum {M : ℕ} (aNode : Fin (M + 2) → ℝ) (α : ℝ)
    (uL uR pL pR : Fin (M + 1) → ℝ) : advStrong1InteriorRHS aNode α uL uR pL pR = ∑ i : Fin M,
      ((1 / 2) * aNode i.succ.castSucc * (α - 1) * jump1D (uR i.castSucc) (uL i.succ) 1 *
          jump1D (pR i.castSucc) (pL i.succ) 1 +
        aNode i.succ.castSucc * jump1D (uR i.castSucc) (uL i.succ) 1 *
          mean1D (pR i.castSucc) (pL i.succ)) := by
  have h1 : (∑ e : Fin (M + 1), Fin.cases (motive := fun _ ↦ ℝ) 0 (fun i ↦ (-1) *
      advAdjNumFlux (aNode i.succ.castSucc) α (pL i.succ) (pR i.castSucc) (-1) *
      uL i.succ) e) = ∑ i : Fin M, (-1) * advAdjNumFlux (aNode i.succ.castSucc) α
        (pL i.succ) (pR i.castSucc) (-1) * uL i.succ := by rw [Fin.sum_univ_succ]; simp
  have h2 : (∑ e : Fin (M + 1), Fin.lastCases (motive := fun _ ↦ ℝ) 0 (fun i ↦ 1 *
      advAdjNumFlux (aNode i.castSucc.succ) α (pR i.castSucc) (pL i.succ) 1 *
      uR i.castSucc) e) = ∑ i : Fin M, 1 * advAdjNumFlux (aNode i.castSucc.succ) α
        (pR i.castSucc) (pL i.succ) 1 * uR i.castSucc := by rw [Fin.sum_univ_castSucc]; simp
  rw [advStrong1InteriorRHS_def, Finset.sum_add_distrib, h1, h2, add_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Fin.castSucc_succ i,
    advAdjNumFlux_swap (aNode i.succ.castSucc) α (pR i.castSucc) (pL i.succ) 1]
  simp only [advAdjNumFlux_apply, mean1D_apply, jump1D_pos_one]; ring

/-- Global equivalence between Eq. (16) and Eq. (18) for all `M : ℕ`. -/
theorem adv_strongRHS_eq_strong1RHS {M : ℕ} {aNode : Fin (M + 2) → ℝ}
    (ha : ∀ k : Fin (M + 2), 0 ≤ aNode k) (α uIn : ℝ) (uL uR pL pR : Fin (M + 1) → ℝ) :
    advStrongRHS aNode α uIn uL uR pL pR = advStrong1RHS aNode α uIn uL uR pL pR ∧
      advStrong1RHS aNode α uIn uL uR pL pR = (∑ i : Fin M, ((1 / 2) * aNode i.succ.castSucc *
        (α - 1) * jump1D (uR i.castSucc) (uL i.succ) 1 * jump1D (pR i.castSucc) (pL i.succ) 1 +
        aNode i.succ.castSucc * jump1D (uR i.castSucc) (uL i.succ) 1 *
          mean1D (pR i.castSucc) (pL i.succ))) +
        advStrong1LeftBCRHS (aNode 0) α uIn (uL 0) (pL 0) := by
  have hface : advStrong1RHS aNode α uIn uL uR pL pR = (∑ i : Fin M, ((1 / 2) *
      aNode i.succ.castSucc * (α - 1) * jump1D (uR i.castSucc) (uL i.succ) 1 *
      jump1D (pR i.castSucc) (pL i.succ) 1 + aNode i.succ.castSucc *
      jump1D (uR i.castSucc) (uL i.succ) 1 * mean1D (pR i.castSucc) (pL i.succ))) +
      advStrong1LeftBCRHS (aNode 0) α uIn (uL 0) (pL 0) := by
    simp only [advStrong1RHS_def, advStrong1InteriorRHS_eq_faceSum]
  refine ⟨?_, hface⟩; rw [hface, advStrongRHS_def, Finset.sum_add_distrib]
  conv_lhs => arg 1; rw [Fin.sum_univ_succ]
  conv_lhs => arg 2; rw [Fin.sum_univ_castSucc]
  simp only [Fin.cases_zero, Fin.cases_succ, Fin.lastCases_last, Fin.lastCases_castSucc,
    Fin.castSucc_zero, Fin.succ_last, adv_boundary_right_term, add_zero]
  have hleft := (adv_boundary_left_term (ha 0) α (uL 0) uIn (pL 0)).1
  have hsum : (∑ x : Fin M, (-1) * (aNode x.succ.castSucc * uL x.succ -
        advNumFlux (aNode x.succ.castSucc) α (uL x.succ) (uR x.castSucc) (-1)) * pL x.succ) +
      (∑ x : Fin M, 1 * (aNode x.castSucc.succ * uR x.castSucc -
        advNumFlux (aNode x.castSucc.succ) α (uR x.castSucc) (uL x.succ) 1) * pR x.castSucc) =
      ∑ i : Fin M, ((1 / 2) * aNode i.succ.castSucc * (α - 1) *
        jump1D (uR i.castSucc) (uL i.succ) 1 * jump1D (pR i.castSucc) (pL i.succ) 1 +
        aNode i.succ.castSucc * jump1D (uR i.castSucc) (uL i.succ) 1 *
          mean1D (pR i.castSucc) (pL i.succ)) := by
    rw [add_comm, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Fin.castSucc_succ i]
    exact adv_interior_face_pairing_of_nonneg (ha i.succ.castSucc) α _ _ _ _
  rw [advStrong1LeftBCRHS_def]; linarith

/-- Total weak-form boundary RHS (line 1037). -/
@[expose] def advWeakRHS {M : ℕ} (aNode : Fin (M + 2) → ℝ) (α uIn : ℝ)
    (uL uR pL pR : Fin (M + 1) → ℝ) : ℝ :=
  ∑ e : Fin (M + 1), -(((-1) * advNumFlux (aNode e.castSucc) α (uL e)
      (Fin.cases uIn (fun i ↦ uR i.castSucc) e) (-1) * pL e) +
    1 * advNumFlux (aNode e.succ) α (uR e)
      (Fin.lastCases (uR (Fin.last M)) (fun i ↦ uL i.succ) e) 1 * pR e)
theorem advWeakRHS_def {M : ℕ} (aNode : Fin (M + 2) → ℝ) (α uIn : ℝ)
    (uL uR pL pR : Fin (M + 1) → ℝ) : advWeakRHS aNode α uIn uL uR pL pR =
      ∑ e : Fin (M + 1), -(((-1) * advNumFlux (aNode e.castSucc) α (uL e)
          (Fin.cases uIn (fun i ↦ uR i.castSucc) e) (-1) * pL e) +
        1 * advNumFlux (aNode e.succ) α (uR e)
          (Fin.lastCases (uR (Fin.last M)) (fun i ↦ uL i.succ) e) 1 * pR e) := rfl
end

/-- Elementwise `C¹` spatial regularity on `[xL, xR]`. -/
@[expose] def IsElemC1 (xL xR : ℝ) (v : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc xL xR, DifferentiableAt ℝ v x) ∧ ContinuousOn (deriv v) (Set.Icc xL xR)
theorem isElemC1_def (xL xR : ℝ) (v : ℝ → ℝ) : IsElemC1 xL xR v ↔
    (∀ x ∈ Set.Icc xL xR, DifferentiableAt ℝ v x) ∧ ContinuousOn (deriv v) (Set.Icc xL xR) :=
  Iff.rfl

/-- An `IsElemC1` function is continuous on `[xL, xR]`. -/
theorem isElemC1_continuousOn {xL xR : ℝ} {v : ℝ → ℝ} (hv : IsElemC1 xL xR v) :
    ContinuousOn v (Set.Icc xL xR) := fun x hx ↦ (hv.1 x hx).continuousAt.continuousWithinAt

private lemma isElemC1_mul {xL xR : ℝ} {a u : ℝ → ℝ}
    (ha : IsElemC1 xL xR a) (hu : IsElemC1 xL xR u) :
    IsElemC1 xL xR (fun x ↦ a x * u x) :=
  ⟨fun x hx ↦ (ha.1 x hx).mul (hu.1 x hx), ((ha.2.mul (isElemC1_continuousOn hu)).add
    ((isElemC1_continuousOn ha).mul hu.2)).congr fun x hx ↦ deriv_mul (ha.1 x hx) (hu.1 x hx)⟩

/-- Integration-by-parts identity for the advective flux `a * u` against test function `p`. -/
theorem exactQuad_flux_ibp {M : ℕ} (m : Mesh1D M) (e : Fin (M + 1)) {a u p g : ℝ → ℝ}
    (ha : IsElemC1 (m.elemLeft e) (m.elemRight e) a)
    (hu : IsElemC1 (m.elemLeft e) (m.elemRight e) u)
    (hp : IsElemC1 (m.elemLeft e) (m.elemRight e) p)
    (hg : ContinuousOn g (Set.Icc (m.elemLeft e) (m.elemRight e))) :
    (∫ x in m.elemLeft e..m.elemRight e, (g x + deriv (fun y ↦ a y * u y) x * p x)) -
      (∫ x in m.elemLeft e..m.elemRight e, (g x - a x * u x * deriv p x)) =
      p (m.elemRight e) * (a (m.elemRight e) * u (m.elemRight e)) -
        p (m.elemLeft e) * (a (m.elemLeft e) * u (m.elemLeft e)) := by
  have hau := isElemC1_mul ha hu; have hle := m.elemLeft_le_elemRight e
  have h_uIcc := Set.uIcc_of_le hle
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := p) (v := fun y ↦ a y * u y) (u' := deriv p) (v' := deriv (fun y ↦ a y * u y))
    (fun x hx ↦ (hp.1 x (h_uIcc ▸ hx)).hasDerivAt) (fun x hx ↦ (hau.1 x (h_uIcc ▸ hx)).hasDerivAt)
    (hp.2.intervalIntegrable_of_Icc hle) (hau.2.intervalIntegrable_of_Icc hle)
  have h_add : (∫ x in m.elemLeft e..m.elemRight e, g x + deriv (fun y ↦ a y * u y) x * p x) =
      (∫ x in m.elemLeft e..m.elemRight e, g x) +
        (∫ x in m.elemLeft e..m.elemRight e, p x * deriv (fun y ↦ a y * u y) x) := by
    rw [show (fun x ↦ g x + deriv (fun y ↦ a y * u y) x * p x) =
        fun x ↦ g x + p x * deriv (fun y ↦ a y * u y) x from funext fun _ ↦ by ring]
    exact intervalIntegral.integral_add (hg.intervalIntegrable_of_Icc hle)
      (((isElemC1_continuousOn hp).mul hau.2).intervalIntegrable_of_Icc hle)
  have h_sub : (∫ x in m.elemLeft e..m.elemRight e, g x - a x * u x * deriv p x) =
      (∫ x in m.elemLeft e..m.elemRight e, g x) -
        (∫ x in m.elemLeft e..m.elemRight e, deriv p x * (a x * u x)) := by
    rw [show (fun x ↦ g x - a x * u x * deriv p x) =
        fun x ↦ g x - deriv p x * (a x * u x) from funext fun _ ↦ by ring]
    exact intervalIntegral.integral_sub (hg.intervalIntegrable_of_Icc hle)
      ((hp.2.mul ((isElemC1_continuousOn ha).mul
        (isElemC1_continuousOn hu))).intervalIntegrable_of_Icc hle)
  rw [h_add, h_sub, hibp]; ring

/-- Exact equivalence between strong form (Eq. (16)) and weak form (line 1037). -/
theorem adv_strong_eq_weak_exact {M : ℕ} (m : Mesh1D M) (α uIn : ℝ)
    {a : ℝ → ℝ} {ut u p : Fin (M + 1) → ℝ → ℝ} {f : ℝ → ℝ}
    (ha : ∀ e : Fin (M + 1), IsElemC1 (m.elemLeft e) (m.elemRight e) a)
    (hu : ∀ e : Fin (M + 1), IsElemC1 (m.elemLeft e) (m.elemRight e) (u e))
    (hp : ∀ e : Fin (M + 1), IsElemC1 (m.elemLeft e) (m.elemRight e) (p e))
    (hut : ∀ e : Fin (M + 1), ContinuousOn (ut e) (Set.Icc (m.elemLeft e) (m.elemRight e)))
    (hf : ∀ e : Fin (M + 1), ContinuousOn f (Set.Icc (m.elemLeft e) (m.elemRight e))) :
    (∑ e : Fin (M + 1), ∫ x in m.elemLeft e..m.elemRight e,
        (ut e x + deriv (fun y ↦ a y * u e y) x - f x) * p e x) -
      advStrongRHS (fun k ↦ a (m.nodes k)) α uIn (fun e ↦ u e (m.elemLeft e))
        (fun e ↦ u e (m.elemRight e)) (fun e ↦ p e (m.elemLeft e))
        (fun e ↦ p e (m.elemRight e)) =
    (∑ e : Fin (M + 1), ∫ x in m.elemLeft e..m.elemRight e,
        ((ut e x - f x) * p e x - a x * u e x * deriv (p e) x)) -
      advWeakRHS (fun k ↦ a (m.nodes k)) α uIn (fun e ↦ u e (m.elemLeft e))
        (fun e ↦ u e (m.elemRight e)) (fun e ↦ p e (m.elemLeft e))
        (fun e ↦ p e (m.elemRight e)) := by
  simp only [advStrongRHS_def, advWeakRHS_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hibp := exactQuad_flux_ibp m e (ha e) (hu e) (hp e)
    (g := fun x ↦ (ut e x - f x) * p e x) (((hut e).sub (hf e)).mul (isElemC1_continuousOn (hp e)))
  simp only [show ∀ x, (ut e x - f x) * p e x + deriv (fun y ↦ a y * u e y) x * p e x =
      (ut e x + deriv (fun y ↦ a y * u e y) x - f x) * p e x from fun _ ↦ by ring] at hibp
  have hbd : (-1) * (a (m.nodes e.castSucc) * u e (m.elemLeft e) -
        advNumFlux (a (m.nodes e.castSucc)) α (u e (m.elemLeft e))
          (Fin.cases uIn (fun i ↦ u i.castSucc (m.elemRight i.castSucc)) e) (-1)) *
        p e (m.elemLeft e) + 1 * (a (m.nodes e.succ) * u e (m.elemRight e) -
        advNumFlux (a (m.nodes e.succ)) α (u e (m.elemRight e))
          (Fin.lastCases (u (Fin.last M) (m.elemRight (Fin.last M)))
            (fun i ↦ u i.succ (m.elemLeft i.succ)) e) 1) * p e (m.elemRight e) -
      (-((-1) * advNumFlux (a (m.nodes e.castSucc)) α (u e (m.elemLeft e))
          (Fin.cases uIn (fun i ↦ u i.castSucc (m.elemRight i.castSucc)) e) (-1) *
          p e (m.elemLeft e) + 1 * advNumFlux (a (m.nodes e.succ)) α (u e (m.elemRight e))
          (Fin.lastCases (u (Fin.last M) (m.elemRight (Fin.last M)))
            (fun i ↦ u i.succ (m.elemLeft i.succ)) e) 1 * p e (m.elemRight e))) =
      p e (m.elemRight e) * (a (m.elemRight e) * u e (m.elemRight e)) -
        p e (m.elemLeft e) * (a (m.elemLeft e) * u e (m.elemLeft e)) := by
    simp only [Mesh1D.elemLeft_def, Mesh1D.elemRight_def]; ring
  linarith
end StrongAndWeakForms

/-! ### Spatial quadrature, spacetime regularity, and calculus helpers -/

section QuadratureAndRegularity

/-- A spatial quadrature family `Q : Fin (M + 1) → (ℝ → ℝ) → ℝ` on `m : Mesh1D M` is linear
and sup-norm bounded on continuous functions over each element `[m.elemLeft e, m.elemRight e]`. -/
class IsLinearQuad {M : ℕ} (m : Mesh1D M) (Q : Fin (M + 1) → (ℝ → ℝ) → ℝ) : Prop where
  /-- Additivity on continuous element functions. -/
  map_add : ∀ (e : Fin (M + 1)) (f g : ℝ → ℝ),
    ContinuousOn f (Set.Icc (m.elemLeft e) (m.elemRight e)) →
    ContinuousOn g (Set.Icc (m.elemLeft e) (m.elemRight e)) →
    Q e (fun x ↦ f x + g x) = Q e f + Q e g
  /-- Homogeneity on continuous element functions. -/
  map_smul : ∀ (e : Fin (M + 1)) (c : ℝ) (f : ℝ → ℝ),
    ContinuousOn f (Set.Icc (m.elemLeft e) (m.elemRight e)) → Q e (fun x ↦ c * f x) = c * Q e f
  /-- Sup-norm boundedness on each element `[m.elemLeft e, m.elemRight e]`. -/
  bounded : ∀ (e : Fin (M + 1)), ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℝ → ℝ) (B : ℝ),
    ContinuousOn f (Set.Icc (m.elemLeft e) (m.elemRight e)) →
    (∀ x ∈ Set.Icc (m.elemLeft e) (m.elemRight e), |f x| ≤ B) → |Q e f| ≤ C * B

namespace IsLinearQuad
/-- `Q e` maps the zero function to `0`. -/
theorem map_zero {M : ℕ} {m : Mesh1D M} {Q : Fin (M + 1) → (ℝ → ℝ) → ℝ} [IsLinearQuad m Q]
    (e : Fin (M + 1)) : Q e (fun _ ↦ 0) = 0 := by
  have h := IsLinearQuad.map_smul (m := m) (Q := Q) e 0 (fun _ ↦ 0) continuousOn_const
  simpa using h
variable {M : ℕ} {m : Mesh1D M} {Q : Fin (M + 1) → (ℝ → ℝ) → ℝ} [IsLinearQuad m Q]
/-- `Q e` preserves negation on continuous element functions. -/
theorem map_neg (e : Fin (M + 1)) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (m.elemLeft e) (m.elemRight e))) : Q e (fun x ↦ -f x) = -Q e f :=
  by simpa using IsLinearQuad.map_smul (m := m) (Q := Q) e (-1) f hf
/-- `Q e` preserves subtraction on continuous element functions. -/
theorem map_sub (e : Fin (M + 1)) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (m.elemLeft e) (m.elemRight e)))
    (hg : ContinuousOn g (Set.Icc (m.elemLeft e) (m.elemRight e))) :
    Q e (fun x ↦ f x - g x) = Q e f - Q e g := by
  simpa [sub_eq_add_neg, map_neg (Q := Q) e hg] using
    IsLinearQuad.map_add (m := m) (Q := Q) e f (fun x ↦ -g x) hf hg.neg
/-- Two continuous functions agreeing on `[m.elemLeft e, m.elemRight e]` have equal `Q e`. -/
theorem congr (e : Fin (M + 1)) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (m.elemLeft e) (m.elemRight e)))
    (hg : ContinuousOn g (Set.Icc (m.elemLeft e) (m.elemRight e)))
    (hfg : ∀ x ∈ Set.Icc (m.elemLeft e) (m.elemRight e), f x = g x) : Q e f = Q e g := by
  obtain ⟨C, _, hC⟩ := IsLinearQuad.bounded (m := m) (Q := Q) e
  have h0 := hC (fun x ↦ f x - g x) 0 (hf.sub hg) fun x hx ↦ by simp [hfg x hx]
  rw [mul_zero, abs_nonpos_iff, map_sub (Q := Q) e hf hg] at h0; exact sub_eq_zero.mp h0
end IsLinearQuad

/-- Exact spatial `intervalIntegral` quadrature on each element of `m : Mesh1D M`. -/
@[expose]
noncomputable def exactSpatialQuad {M : ℕ} (m : Mesh1D M) (e : Fin (M + 1)) (f : ℝ → ℝ) : ℝ :=
  ∫ x in m.elemLeft e..m.elemRight e, f x
theorem exactSpatialQuad_def {M : ℕ} (m : Mesh1D M) (e : Fin (M + 1)) :
    exactSpatialQuad m e = fun f ↦ ∫ x in m.elemLeft e..m.elemRight e, f x := rfl
@[simp, grind =] theorem exactSpatialQuad_apply {M : ℕ} (m : Mesh1D M) (e : Fin (M + 1))
    (f : ℝ → ℝ) : exactSpatialQuad m e f = ∫ x in m.elemLeft e..m.elemRight e, f x := rfl

/-- Exact spatial `intervalIntegral` satisfies `IsLinearQuad`. -/
instance instIsLinearQuadExactSpatialQuad {M : ℕ} (m : Mesh1D M) :
    IsLinearQuad m (exactSpatialQuad m) where
  map_add e _ _ hf hg := intervalIntegral.integral_add
    (hf.intervalIntegrable_of_Icc (m.elemLeft_le_elemRight e))
    (hg.intervalIntegrable_of_Icc (m.elemLeft_le_elemRight e))
  map_smul _ c f _ := intervalIntegral.integral_const_mul c f
  bounded e := ⟨m.elemRight e - m.elemLeft e, sub_nonneg.mpr (m.elemLeft_le_elemRight e),
    fun f B hf hB ↦ by
      have hle := m.elemLeft_le_elemRight e
      have h2 := intervalIntegral.integral_mono_on hle (hf.abs.intervalIntegrable_of_Icc hle)
        (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ B) volume _ _) hB
      rw [intervalIntegral.integral_const, smul_eq_mul] at h2
      exact (intervalIntegral.abs_integral_le_integral_abs (f := f) (μ := volume) hle).trans h2⟩

/-- Finite-node discrete quadrature rule `∑ k, wts e k * f (pts e k)` on each element. -/
@[expose] def discreteSpatialQuad {M K : ℕ} (pts wts : Fin (M + 1) → Fin K → ℝ)
    (e : Fin (M + 1)) (f : ℝ → ℝ) : ℝ := ∑ k : Fin K, wts e k * f (pts e k)
theorem discreteSpatialQuad_def {M K : ℕ} (pts wts : Fin (M + 1) → Fin K → ℝ) (e : Fin (M + 1)) :
    discreteSpatialQuad pts wts e = fun f ↦ ∑ k : Fin K, wts e k * f (pts e k) := rfl
@[simp, grind =] theorem discreteSpatialQuad_apply {M K : ℕ} (pts wts : Fin (M + 1) → Fin K → ℝ)
    (e : Fin (M + 1)) (f : ℝ → ℝ) :
    discreteSpatialQuad pts wts e f = ∑ k : Fin K, wts e k * f (pts e k) := rfl

/-- Any finite-node quadrature with nodes in `[m.elemLeft e, m.elemRight e]` is `IsLinearQuad`. -/
theorem isLinearQuad_discreteSpatialQuad {M K : ℕ} (m : Mesh1D M)
    (pts wts : Fin (M + 1) → Fin K → ℝ)
    (hpts : ∀ e k, pts e k ∈ Set.Icc (m.elemLeft e) (m.elemRight e)) :
    IsLinearQuad m (discreteSpatialQuad pts wts) where
  map_add _ _ _ _ _ := by simp only [discreteSpatialQuad_apply, mul_add, Finset.sum_add_distrib]
  map_smul _ _ _ _ := by
    simp only [discreteSpatialQuad_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  bounded e := ⟨∑ k : Fin K, |wts e k|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _,
    fun f B _ hB ↦ calc
      |∑ k : Fin K, wts e k * f (pts e k)| ≤ ∑ k : Fin K, |wts e k * f (pts e k)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin K, |wts e k| * |f (pts e k)| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
      _ ≤ ∑ k : Fin K, |wts e k| * B := Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (hB (pts e k) (hpts e k)) (abs_nonneg _)
      _ = (∑ k : Fin K, |wts e k|) * B := (Finset.sum_mul _ _ _).symm⟩

/-- Composite midpoint rule on `m : Mesh1D M`, an explicit non-exact discrete quadrature rule. -/
@[expose]
noncomputable def midpointSpatialQuad {M : ℕ} (m : Mesh1D M) : Fin (M + 1) → (ℝ → ℝ) → ℝ :=
  discreteSpatialQuad (fun e _ ↦ (m.elemLeft e + m.elemRight e) / 2)
    (fun e (_ : Fin 1) ↦ m.elemRight e - m.elemLeft e)
theorem midpointSpatialQuad_def {M : ℕ} (m : Mesh1D M) : midpointSpatialQuad m =
    discreteSpatialQuad (fun e _ ↦ (m.elemLeft e + m.elemRight e) / 2)
      (fun e (_ : Fin 1) ↦ m.elemRight e - m.elemLeft e) := rfl
@[simp, grind =] theorem midpointSpatialQuad_apply {M : ℕ} (m : Mesh1D M) (e : Fin (M + 1))
    (f : ℝ → ℝ) : midpointSpatialQuad m e f =
      (m.elemRight e - m.elemLeft e) * f ((m.elemLeft e + m.elemRight e) / 2) := by
  simp only [midpointSpatialQuad_def, discreteSpatialQuad_apply, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton]

/-- `midpointSpatialQuad m` satisfies `IsLinearQuad m`. -/
instance instIsLinearQuadMidpointSpatialQuad {M : ℕ} (m : Mesh1D M) :
    IsLinearQuad m (midpointSpatialQuad m) :=
  isLinearQuad_discreteSpatialQuad m _ _ fun e _ ↦
    ⟨by linarith [m.elemLeft_le_elemRight e], by linarith [m.elemLeft_le_elemRight e]⟩

/-- Spacetime `C¹` regularity on a rectangle `[xL, xR] × [0, T]`. -/
@[expose] def IsRectC1 (xL xR T : ℝ) (v : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun z : ℝ × ℝ ↦ v z.1 z.2) (Set.Icc xL xR ×ˢ Set.Icc 0 T) ∧
  (∀ x ∈ Set.Icc xL xR, ∀ t ∈ Set.Icc 0 T,
    DifferentiableAt ℝ (fun s ↦ v x s) t ∧ DifferentiableAt ℝ (fun y ↦ v y t) x) ∧
  ContinuousOn (fun z : ℝ × ℝ ↦ deriv (fun s ↦ v z.1 s) z.2) (Set.Icc xL xR ×ˢ Set.Icc 0 T) ∧
  ContinuousOn (fun z : ℝ × ℝ ↦ deriv (fun y ↦ v y z.2) z.1) (Set.Icc xL xR ×ˢ Set.Icc 0 T)
theorem isRectC1_def (xL xR T : ℝ) (v : ℝ → ℝ → ℝ) : IsRectC1 xL xR T v ↔
    ContinuousOn (fun z : ℝ × ℝ ↦ v z.1 z.2) (Set.Icc xL xR ×ˢ Set.Icc 0 T) ∧
    (∀ x ∈ Set.Icc xL xR, ∀ t ∈ Set.Icc 0 T,
      DifferentiableAt ℝ (fun s ↦ v x s) t ∧ DifferentiableAt ℝ (fun y ↦ v y t) x) ∧
    ContinuousOn (fun z : ℝ × ℝ ↦ deriv (fun s ↦ v z.1 s) z.2) (Set.Icc xL xR ×ˢ Set.Icc 0 T) ∧
    ContinuousOn (fun z : ℝ × ℝ ↦ deriv (fun y ↦ v y z.2) z.1)
      (Set.Icc xL xR ×ˢ Set.Icc 0 T) := Iff.rfl

private lemma isRectC1_mul {xL xR T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : IsRectC1 xL xR T u) (hv : IsRectC1 xL xR T v) :
    IsRectC1 xL xR T (fun x t ↦ u x t * v x t) :=
  ⟨hu.1.mul hv.1, fun x hx t ht ↦ ⟨(hu.2.1 x hx t ht).1.mul (hv.2.1 x hx t ht).1,
      (hu.2.1 x hx t ht).2.mul (hv.2.1 x hx t ht).2⟩,
    ((hu.2.2.1.mul hv.1).add (hu.1.mul hv.2.2.1)).congr fun z hz ↦
      deriv_mul (hu.2.1 z.1 hz.1 z.2 hz.2).1 (hv.2.1 z.1 hz.1 z.2 hz.2).1,
    ((hu.2.2.2.mul hv.1).add (hu.1.mul hv.2.2.2)).congr fun z hz ↦
      deriv_mul (hu.2.1 z.1 hz.1 z.2 hz.2).2 (hv.2.1 z.1 hz.1 z.2 hz.2).2⟩

/-- Product of a spatially `IsElemC1` coefficient `a(x)` with a spacetime `IsRectC1` field `u(x, t)`
is `IsRectC1`. -/
theorem isRectC1_flux {xL xR T : ℝ} {a : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (ha : IsElemC1 xL xR a) (hu : IsRectC1 xL xR T u) :
    IsRectC1 xL xR T (fun x t ↦ a x * u x t) :=
  isRectC1_mul ⟨(isElemC1_continuousOn ha).comp continuousOn_fst fun _ hz ↦ hz.1,
    fun x hx _ _ ↦ ⟨differentiableAt_const (a x), ha.1 x hx⟩,
    by simpa only [deriv_const'] using continuousOn_const,
    ha.2.comp continuousOn_fst fun _ hz ↦ hz.1⟩ hu

/-- Spatial restriction `x ↦ F x t` of a jointly continuous function on `[xL, xR] × [a, b]`. -/
theorem continuousOn_slice_x {xL xR a b : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun z : ℝ × ℝ ↦ F z.1 z.2) (Set.Icc xL xR ×ˢ Set.Icc a b))
    {t : ℝ} (ht : t ∈ Set.Icc a b) : ContinuousOn (fun x ↦ F x t) (Set.Icc xL xR) :=
  hF.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hx, ht⟩

/-- Time-continuity of `t ↦ Q e (fun x ↦ F x t)` for any linear quadrature `Q`. -/
theorem continuousOn_quad_time {M : ℕ} {m : Mesh1D M}
    {Q : Fin (M + 1) → (ℝ → ℝ) → ℝ} [IsLinearQuad m Q] (e : Fin (M + 1)) {a b : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun z : ℝ × ℝ ↦ F z.1 z.2)
      (Set.Icc (m.elemLeft e) (m.elemRight e) ×ˢ Set.Icc a b)) :
    ContinuousOn (fun t ↦ Q e (fun x ↦ F x t)) (Set.Icc a b) := by
  obtain ⟨C, _, hC⟩ := IsLinearQuad.bounded (m := m) (Q := Q) e
  have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF
  rw [Metric.continuousOn_iff]; intro t ht ε hε
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (C + 1)) (by positivity)
  refine ⟨δ, hδ, fun s hs hst ↦ ?_⟩
  have hFs := continuousOn_slice_x hF hs; have hFt := continuousOn_slice_x hF ht
  rw [Real.dist_eq, ← IsLinearQuad.map_sub (Q := Q) e hFs hFt]
  have hQ := hC (fun x ↦ F x s - F x t) (ε / (C + 1)) (hFs.sub hFt) fun x hx ↦ by
    rw [← Real.dist_eq]
    exact (hδ_uc (x, s) ⟨hx, hs⟩ (x, t) ⟨hx, ht⟩ (by
      simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using hst)).le
  exact hQ.trans_lt (by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith)

private lemma uniform_mvt_diff_quot {α : Type*} [PseudoMetricSpace α] {S : Set α}
    (hS : IsCompact S) {a b t B : ℝ} (ht : t ∈ Set.Ioo a b) (hB : 0 < B) {F Ft : α → ℝ → ℝ}
    (hF_cont : ContinuousOn (fun p : α × ℝ ↦ F p.1 p.2) (S ×ˢ Set.Icc a b))
    (hFt_cont : ContinuousOn (fun p : α × ℝ ↦ Ft p.1 p.2) (S ×ˢ Set.Icc a b))
    (hF_deriv : ∀ z ∈ S, ∀ s ∈ Set.Icc a b, HasDerivAt (F z) (Ft z s) s) :
    ∃ δ > 0, ∀ s, s ≠ t → dist s t < δ → s ∈ Set.Icc a b ∧
      ∀ z ∈ S, |(s - t)⁻¹ * (F z s - F z t) - Ft z t| ≤ B := by
  obtain ⟨δ₀, hδ₀, huc_b⟩ := Metric.uniformContinuousOn_iff.mp
    ((hS.prod isCompact_Icc).uniformContinuousOn_of_continuous hFt_cont) B hB
  refine ⟨min δ₀ (min (t - a) (b - t)), lt_min hδ₀ (lt_min (sub_pos.mpr ht.1)
    (sub_pos.mpr ht.2)), fun s hs hdist ↦ ?_⟩
  have hne : s - t ≠ 0 := sub_ne_zero.mpr hs
  have hs_mem : s ∈ Set.Icc a b := by
    have hd1 : |s - t| < min (t - a) (b - t) :=
      (Real.dist_eq s t ▸ hdist).trans_le (min_le_right _ _)
    exact ⟨by linarith [(abs_lt.mp hd1).1, min_le_left (t - a) (b - t)],
      by linarith [(abs_lt.mp hd1).2, min_le_right (t - a) (b - t)]⟩
  refine ⟨hs_mem, fun z hz ↦ ?_⟩
  have hsub : Set.Icc (min t s) (max t s) ⊆ Set.Icc a b :=
    Set.Icc_subset_Icc (le_min ht.1.le hs_mem.1) (max_le ht.2.le hs_mem.2)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (F z) (Ft z) (min_lt_max.mpr hs.symm)
    ((hF_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hr ↦ ⟨hz, hr⟩).mono hsub)
    fun r hr ↦ hF_deriv z hz r (hsub (Set.Ioo_subset_Icc_self hr))
  have hst : |s - t| < δ₀ := (Real.dist_eq s t ▸ hdist).trans_le (min_le_left _ _)
  have hEq : (s - t)⁻¹ * (F z s - F z t) = Ft z c ∧ |c - t| < δ₀ := by
    rw [hslope]; rcases lt_or_gt_of_ne hne with hn | hp
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)] at hc ⊢
      exact ⟨by field_simp [hne]; ring,
        abs_lt.mpr ⟨by linarith [(abs_lt.mp hst).1, hc.1], by linarith [hc.2]⟩⟩
    · rw [min_eq_left (by linarith), max_eq_right (by linarith)] at hc ⊢
      exact ⟨by field_simp [hne],
        abs_lt.mpr ⟨by linarith [hc.1], by linarith [(abs_lt.mp hst).2, hc.2]⟩⟩
  rw [hEq.1]; exact (huc_b (z, c) ⟨hz, hsub (Set.Ioo_subset_Icc_self hc)⟩ (z, t)
    ⟨hz, Set.Ioo_subset_Icc_self ht⟩ (by simpa only [Prod.dist_eq, dist_self, Real.dist_eq,
      (max_eq_right (abs_nonneg (c - t)))] using hEq.2)).le

private lemma quad_slope_bound {M : ℕ} {m : Mesh1D M} {Q : Fin (M + 1) → (ℝ → ℝ) → ℝ}
    [IsLinearQuad m Q] (e : Fin (M + 1)) {f_s f_t g_t : ℝ → ℝ} (h1 B : ℝ)
    (hfs : ContinuousOn f_s (Set.Icc (m.elemLeft e) (m.elemRight e)))
    (hft : ContinuousOn f_t (Set.Icc (m.elemLeft e) (m.elemRight e)))
    (hgt : ContinuousOn g_t (Set.Icc (m.elemLeft e) (m.elemRight e)))
    (C : ℝ) (hC : ∀ (f : ℝ → ℝ) (B : ℝ), ContinuousOn f (Set.Icc (m.elemLeft e) (m.elemRight e)) →
      (∀ x ∈ Set.Icc (m.elemLeft e) (m.elemRight e), |f x| ≤ B) → |Q e f| ≤ C * B)
    (hpt : ∀ x ∈ Set.Icc (m.elemLeft e) (m.elemRight e), |h1 * (f_s x - f_t x) - g_t x| ≤ B) :
    |h1 * (Q e f_s - Q e f_t) - Q e g_t| ≤ C * B := by
  have hsub : ContinuousOn (fun x ↦ f_s x - f_t x) (Set.Icc (m.elemLeft e) (m.elemRight e)) :=
    hfs.sub hft
  have hsmul : ContinuousOn (fun x ↦ h1 * (f_s x - f_t x))
      (Set.Icc (m.elemLeft e) (m.elemRight e)) := hsub.const_mul h1
  have h1s : Q e (fun x ↦ h1 * (f_s x - f_t x)) = h1 * (Q e f_s - Q e f_t) := by
    rw [IsLinearQuad.map_smul (Q := Q) e h1 _ hsub, IsLinearQuad.map_sub (Q := Q) e hfs hft]
  have hEq : h1 * (Q e f_s - Q e f_t) - Q e g_t = Q e (fun x ↦ h1 * (f_s x - f_t x) - g_t x) := by
    rw [IsLinearQuad.map_sub (Q := Q) e hsmul hgt, h1s]
  rw [hEq]; exact hC _ B (hsmul.sub hgt) hpt

/-- Differentiation under a linear spatial quadrature `Q e` with respect to a parameter `s`. -/
theorem hasDerivAt_quad_time {M : ℕ} {m : Mesh1D M}
    {Q : Fin (M + 1) → (ℝ → ℝ) → ℝ} [IsLinearQuad m Q] (e : Fin (M + 1)) {a b t : ℝ}
    (ht : t ∈ Set.Ioo a b) {F Ft : ℝ → ℝ → ℝ}
    (hF_cont : ContinuousOn (fun z : ℝ × ℝ ↦ F z.1 z.2)
      (Set.Icc (m.elemLeft e) (m.elemRight e) ×ˢ Set.Icc a b))
    (hFt_cont : ContinuousOn (fun z : ℝ × ℝ ↦ Ft z.1 z.2)
      (Set.Icc (m.elemLeft e) (m.elemRight e) ×ˢ Set.Icc a b))
    (hF_deriv : ∀ x ∈ Set.Icc (m.elemLeft e) (m.elemRight e), ∀ s ∈ Set.Icc a b,
      HasDerivAt (fun r ↦ F x r) (Ft x s) s) :
    HasDerivAt (fun s ↦ Q e (fun x ↦ F x s)) (Q e (fun x ↦ Ft x t)) t := by
  obtain ⟨C, _, hC⟩ := IsLinearQuad.bounded (m := m) (Q := Q) e
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := uniform_mvt_diff_quot isCompact_Icc ht (B := ε / (C + 1))
    (by positivity) hF_cont hFt_cont hF_deriv
  refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩; obtain ⟨hs_mem, hpt⟩ := hbound s hs hdist
  rw [Real.dist_eq, slope_def_field, div_eq_inv_mul]
  exact (quad_slope_bound e (s - t)⁻¹ (ε / (C + 1)) (continuousOn_slice_x hF_cont hs_mem)
    (continuousOn_slice_x hF_cont (Set.Ioo_subset_Icc_self ht))
    (continuousOn_slice_x hFt_cont (Set.Ioo_subset_Icc_self ht)) C hC hpt).trans_lt
    (by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith)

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

/-- Differentiation at `r = 0` of `r ↦ ∫ t in 0..T, Q e (fun x ↦ G x t r)`. -/
theorem hasDerivAt_integral_quad_param {M : ℕ} {m : Mesh1D M}
    {Q : Fin (M + 1) → (ℝ → ℝ) → ℝ} [IsLinearQuad m Q] (e : Fin (M + 1)) {T : ℝ} (hT : 0 ≤ T)
    {G Gr : ℝ → ℝ → ℝ → ℝ}
    (hG_cont : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ G p.1.1 p.1.2 p.2)
      ((Set.Icc (m.elemLeft e) (m.elemRight e) ×ˢ Set.Icc 0 T) ×ˢ Set.Icc (-1 : ℝ) 1))
    (hGr_cont : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ Gr p.1.1 p.1.2 p.2)
      ((Set.Icc (m.elemLeft e) (m.elemRight e) ×ˢ Set.Icc 0 T) ×ˢ Set.Icc (-1 : ℝ) 1))
    (hG_deriv : ∀ x ∈ Set.Icc (m.elemLeft e) (m.elemRight e), ∀ t ∈ Set.Icc 0 T,
      ∀ r ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt (G x t) (Gr x t r) r) :
    HasDerivAt (fun r ↦ ∫ t in (0 : ℝ)..T, Q e (fun x ↦ G x t r))
      (∫ t in (0 : ℝ)..T, Q e (fun x ↦ Gr x t 0)) 0 := by
  obtain ⟨C, hC0, hC⟩ := IsLinearQuad.bounded (m := m) (Q := Q) e
  have hG_int : ∀ r ∈ Set.Icc (-1 : ℝ) 1, IntervalIntegrable (fun t ↦ Q e (fun x ↦ G x t r))
      volume 0 T := fun r hr ↦ (continuousOn_quad_time (m := m) (Q := Q) e (hG_cont.comp
    (continuousOn_id.prodMk continuousOn_const) fun _ hz ↦ ⟨hz, hr⟩)).intervalIntegrable_of_Icc hT
  have hGr_int : IntervalIntegrable (fun t ↦ Q e (fun x ↦ Gr x t 0)) volume 0 T :=
    (continuousOn_quad_time (m := m) (Q := Q) e (hGr_cont.comp
      (continuousOn_id.prodMk continuousOn_const)
      fun _ hz ↦ ⟨hz, ⟨by norm_num, by norm_num⟩⟩)).intervalIntegrable_of_Icc hT
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  let B : ℝ := ε / ((T + 1) * (C + 1))
  obtain ⟨δ, hδ, hbound⟩ := uniform_mvt_diff_quot (isCompact_Icc.prod isCompact_Icc)
    (a := -1) (b := 1) (t := 0) ⟨by norm_num, by norm_num⟩ (B := B) (by positivity)
    (F := fun z : ℝ × ℝ ↦ G z.1 z.2) (Ft := fun z : ℝ × ℝ ↦ Gr z.1 z.2)
    hG_cont hGr_cont (fun z hz r hr ↦ hG_deriv z.1 hz.1 z.2 hz.2 r hr)
  refine ⟨δ, hδ, fun h hh hdist ↦ ?_⟩; obtain ⟨hmem, hpt⟩ := hbound h hh hdist
  have hslope_int : slope (fun r ↦ ∫ t in (0 : ℝ)..T, Q e (fun x ↦ G x t r)) 0 h -
      ∫ t in (0 : ℝ)..T, Q e (fun x ↦ Gr x t 0) = ∫ t in (0 : ℝ)..T,
        (h⁻¹ * (Q e (fun x ↦ G x t h) - Q e (fun x ↦ G x t 0)) - Q e (fun x ↦ Gr x t 0)) := by
    rw [slope_def_field, sub_zero, div_eq_inv_mul,
      ← intervalIntegral.integral_sub (hG_int h hmem) (hG_int 0 ⟨by norm_num, by norm_num⟩),
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
        (((hG_int h hmem).sub (hG_int 0 ⟨by norm_num, by norm_num⟩)).const_mul h⁻¹) hGr_int]
  rw [Real.dist_eq, hslope_int]
  have hint_diff := (((hG_int h hmem).sub
    (hG_int 0 ⟨by norm_num, by norm_num⟩)).const_mul h⁻¹).sub hGr_int
  have h2 := intervalIntegral.integral_mono_on hT hint_diff.abs intervalIntegrable_const
    fun t ht ↦ quad_slope_bound e h⁻¹ B
      (hG_cont.comp ((continuousOn_id.prodMk continuousOn_const).prodMk continuousOn_const)
        fun _ hx ↦ ⟨⟨hx, ht⟩, hmem⟩)
      (hG_cont.comp ((continuousOn_id.prodMk continuousOn_const).prodMk continuousOn_const)
        fun _ hx ↦ ⟨⟨hx, ht⟩, ⟨by norm_num, by norm_num⟩⟩)
      (hGr_cont.comp ((continuousOn_id.prodMk continuousOn_const).prodMk continuousOn_const)
        fun _ hx ↦ ⟨⟨hx, ht⟩, ⟨by norm_num, by norm_num⟩⟩)
      C hC fun x hx ↦ by simpa using hpt (x, t) ⟨hx, ht⟩
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h2
  have h3 : T * (C * B) < ε := by
    dsimp only [B]
    rw [mul_div_assoc', mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [hC0]
  exact ((intervalIntegral.abs_integral_le_integral_abs (μ := volume) hT (f := fun t ↦
    h⁻¹ * (Q e (fun x ↦ G x t h) - Q e (fun x ↦ G x t 0)) -
      Q e (fun x ↦ Gr x t 0))).trans h2).trans_lt h3

private def unitMesh0 : Mesh1D 0 where
  nodes := ![0, 1]
  strictMono i j hij := by fin_cases i <;> fin_cases j <;> simp_all

private lemma isLinearQuad_pointZero : IsLinearQuad unitMesh0 (fun (_ : Fin 1) f ↦ f 0) where
  map_add _ _ _ _ _ := rfl; map_smul _ _ _ _ := rfl
  bounded e := ⟨1, zero_le_one, fun f _ _ hB ↦ by
    simpa using hB 0 (by fin_cases e; exact ⟨le_rfl, zero_le_one⟩)⟩

/-- Differentiation at `r = 0` of `r ↦ ∫ t in 0..T, g t r`. -/
theorem hasDerivAt_integral_time_param {T : ℝ} (hT : 0 ≤ T) {g gr : ℝ → ℝ → ℝ}
    (hg_cont : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Set.Icc 0 T ×ˢ Set.Icc (-1 : ℝ) 1))
    (hgr_cont : ContinuousOn (fun p : ℝ × ℝ ↦ gr p.1 p.2) (Set.Icc 0 T ×ˢ Set.Icc (-1 : ℝ) 1))
    (hg_deriv : ∀ t ∈ Set.Icc 0 T, ∀ r ∈ Set.Icc (-1 : ℝ) 1, HasDerivAt (g t) (gr t r) r) :
    HasDerivAt (fun r ↦ ∫ t in (0 : ℝ)..T, g t r) (∫ t in (0 : ℝ)..T, gr t 0) 0 :=
  @hasDerivAt_integral_quad_param 0 unitMesh0 (fun _ f ↦ f 0) isLinearQuad_pointZero 0 T hT
    (fun _ ↦ g) (fun _ ↦ gr)
    (hg_cont.comp (continuousOn_fst.snd.prodMk continuousOn_snd) fun _ hz ↦ ⟨hz.1.2, hz.2⟩)
    (hgr_cont.comp (continuousOn_fst.snd.prodMk continuousOn_snd) fun _ hz ↦ ⟨hz.1.2, hz.2⟩)
    (fun _ _ t ht r hr ↦ hg_deriv t ht r hr)

end QuadratureAndRegularity

end Papers.arxiv_1311_6900.Advection
