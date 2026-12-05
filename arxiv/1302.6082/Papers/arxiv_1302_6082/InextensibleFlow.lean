module

public import Papers.arxiv_1302_6082.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Speed Evolution, Arclength Preservation, and Inextensibility Conditions

Speed smoothness, Leibniz differentiation of the arclength variation, the speed evolution equation,
and necessary and sufficient conditions for inextensible flows of non-null curves in Minkowski
$n$-space $E_1^n$ (`Fin (m + 2) → ℝ` with signature $(-, +, \dots, +)$), formalizing Section 3 of
Önder Gökmen Yıldız and Murat Tosun, *A Note on Inextensible Flows of Curves in $E_1^n$*,
`arXiv:1302.6082v1`:

1. **Speed regularity on $[0, l] \times [0, w)$**: joint smoothness
   `Papers.arxiv_1302_6082.IsSmoothFrenetFlowOn.contDiffAt_flowSpeed` and slice differentiability
   `Papers.arxiv_1302_6082.IsSmoothFrenetFlowOn.differentiableAt_flowSpeed_t`,
   `Papers.arxiv_1302_6082.IsSmoothFrenetFlowOn.differentiableAt_flowSpeed_u`.
2. **Arclength variation differentiation**: Leibniz differentiation under the interval integral
   (`Papers.arxiv_1302_6082.IsSmoothFrenetFlowOn.hasDerivAt_arcLengthVar_t`,
   `Papers.arxiv_1302_6082.IsSmoothFrenetFlowOn.deriv_arcLengthVar_t`) and equivalence between
   inextensibility and time-constancy of `Papers.arxiv_1302_6082.arcLengthVar`
   (`Papers.arxiv_1302_6082.isInextensibleFlowOn_iff_deriv_arcLengthVar_eq_zero`).
3. **Speed evolution identity**: derivation of the repaired time-evolution formula for `flowSpeed`
   (`Papers.arxiv_1302_6082.IsSmoothFrenetFlowOn.deriv_flowSpeed_eq`,
   `Papers.arxiv_1302_6082.IsSmoothFrenetFlowOn.sign_mul_deriv_flowSpeed_eq`), its literal
   agreement with the printed equation in the spacelike regime
   (`Papers.arxiv_1302_6082.IsSmoothFrenetFlowOn.deriv_flowSpeed_eq_of_spacelike`), and its
   intrinsic arclength-derivative form
   (`Papers.arxiv_1302_6082.IsSmoothFrenetFlowOn.deriv_flowSpeed_eq_arcDerivScalar`).
4. **Inextensibility characterization and unit-speed persistence**: necessary and sufficient PDE
   condition $\partial f_1 / \partial s = \varepsilon_0 \varepsilon_1 f_2 k_1$
   (`Papers.arxiv_1302_6082.isInextensibleFlowOn_iff_arcDerivScalar_eq`,
   `Papers.arxiv_1302_6082.deriv_arcLengthVar_eq_zero_iff_arcDerivScalar_eq`), preservation of
   initial speed along inextensible flows
   (`Papers.arxiv_1302_6082.IsSmoothFrenetFlowOn.flowSpeed_eq_initial_of_isInextensibleFlowOn`),
   and unit-speed persistence (`Papers.arxiv_1302_6082.isInextensibleFlowOn_of_flowSpeed_const`,
   `Papers.arxiv_1302_6082.isInextensibleFlowOn_of_flowSpeed_eq_one`,
   `Papers.arxiv_1302_6082.IsSmoothFrenetFlowOn.isInextensibleFlowOn_iff_flowSpeed_eq_one`,
   `Papers.arxiv_1302_6082.IsSmoothFrenetFlowOn.hasUnitFrenetFrameOn_of_isInextensibleFlowOn`).

## Main declarations

- `Papers.arxiv_1302_6082.IsSmoothFrenetFlowOn.contDiffAt_flowSpeed`,
  `Papers.arxiv_1302_6082.IsSmoothFrenetFlowOn.differentiableAt_flowSpeed_t`,
  `Papers.arxiv_1302_6082.IsSmoothFrenetFlowOn.differentiableAt_flowSpeed_u`
- `Papers.arxiv_1302_6082.IsSmoothFrenetFlowOn.hasDerivAt_arcLengthVar_t`,
  `Papers.arxiv_1302_6082.IsSmoothFrenetFlowOn.deriv_arcLengthVar_t`,
  `Papers.arxiv_1302_6082.isInextensibleFlowOn_iff_deriv_arcLengthVar_eq_zero`
- `Papers.arxiv_1302_6082.IsSmoothFrenetFlowOn.deriv_flowSpeed_eq`,
  `Papers.arxiv_1302_6082.IsSmoothFrenetFlowOn.sign_mul_deriv_flowSpeed_eq`,
  `Papers.arxiv_1302_6082.IsSmoothFrenetFlowOn.deriv_flowSpeed_eq_of_spacelike`,
  `Papers.arxiv_1302_6082.IsSmoothFrenetFlowOn.deriv_flowSpeed_eq_arcDerivScalar`
- `Papers.arxiv_1302_6082.isInextensibleFlowOn_iff_arcDerivScalar_eq`,
  `Papers.arxiv_1302_6082.deriv_arcLengthVar_eq_zero_iff_arcDerivScalar_eq`,
  `Papers.arxiv_1302_6082.IsSmoothFrenetFlowOn.flowSpeed_eq_initial_of_isInextensibleFlowOn`,
  `Papers.arxiv_1302_6082.isInextensibleFlowOn_of_flowSpeed_const`,
  `Papers.arxiv_1302_6082.isInextensibleFlowOn_of_flowSpeed_eq_one`,
  `Papers.arxiv_1302_6082.IsSmoothFrenetFlowOn.isInextensibleFlowOn_iff_flowSpeed_eq_one`,
  `Papers.arxiv_1302_6082.IsSmoothFrenetFlowOn.hasUnitFrenetFrameOn_of_isInextensibleFlowOn`,
  `Papers.arxiv_1302_6082.exists_timelike_isSmoothFrenetFlowOn_deriv_flowSpeed_ne`

## Source correspondence

- `arXiv:1302.6082v1`, Section 3 (`main.tex`, Equation `(3.2)`, lines 194–224):
  `Papers.arxiv_1302_6082.IsSmoothFrenetFlowOn.hasDerivAt_arcLengthVar_t`,
  `Papers.arxiv_1302_6082.IsSmoothFrenetFlowOn.deriv_arcLengthVar_t`,
  `Papers.arxiv_1302_6082.isInextensibleFlowOn_iff_deriv_arcLengthVar_eq_zero`.
- `arXiv:1302.6082v1`, Section 3 (`main.tex`, Equation `(3.3)`, lines 227–284):
  `Papers.arxiv_1302_6082.IsSmoothFrenetFlowOn.deriv_flowSpeed_eq`,
  `Papers.arxiv_1302_6082.IsSmoothFrenetFlowOn.sign_mul_deriv_flowSpeed_eq`,
  `Papers.arxiv_1302_6082.IsSmoothFrenetFlowOn.deriv_flowSpeed_eq_of_spacelike`,
  `Papers.arxiv_1302_6082.IsSmoothFrenetFlowOn.deriv_flowSpeed_eq_arcDerivScalar`.
- `arXiv:1302.6082v1`, Section 3 (`main.tex`, Theorem 3.4, Equation `(3.4)`, lines 287–334):
  `Papers.arxiv_1302_6082.isInextensibleFlowOn_iff_arcDerivScalar_eq`,
  `Papers.arxiv_1302_6082.deriv_arcLengthVar_eq_zero_iff_arcDerivScalar_eq`,
  `Papers.arxiv_1302_6082.IsSmoothFrenetFlowOn.flowSpeed_eq_initial_of_isInextensibleFlowOn`,
  `Papers.arxiv_1302_6082.isInextensibleFlowOn_of_flowSpeed_const`,
  `Papers.arxiv_1302_6082.isInextensibleFlowOn_of_flowSpeed_eq_one`,
  `Papers.arxiv_1302_6082.IsSmoothFrenetFlowOn.isInextensibleFlowOn_iff_flowSpeed_eq_one`,
  `Papers.arxiv_1302_6082.IsSmoothFrenetFlowOn.hasUnitFrenetFrameOn_of_isInextensibleFlowOn`.

## Formalization notes

1. In `arXiv:1302.6082v1`, Section 3 (`main.tex`, Equation `(3.3)`, lines 237–238 and 274–281),
   the speed evolution identity is printed as
   $\partial v / \partial t = \varepsilon_0 \, \partial f_1 / \partial u - \varepsilon_1 f_2 v k_1$.
   Differentiating $\langle \alpha_u, \alpha_u \rangle = \varepsilon_0 v^2$ with respect to $t$
   produces the factor $\varepsilon_0$ on the left-hand side (`2 * ε 0 * v * ∂v/∂t`), and pairing
   $\alpha_u = v V_1$ with $\partial_u (\sum_i f_i V_i)$ retains a factor of $v$ on the right-hand
   side (omitted on line 274 of `main.tex`). Cancelling $2v \ne 0$ yields the corrected identity
   $\varepsilon_0 \, \partial v / \partial t = \varepsilon_0 \, \partial f_1 / \partial u -
   \varepsilon_1 f_2 v k_1$, equivalently
   $\partial v / \partial t = \partial f_1 / \partial u - \varepsilon_0 \varepsilon_1 f_2 v k_1$
   (`Papers.arxiv_1302_6082.IsSmoothFrenetFlowOn.deriv_flowSpeed_eq`,
   `Papers.arxiv_1302_6082.IsSmoothFrenetFlowOn.sign_mul_deriv_flowSpeed_eq`). For spacelike
   curves ($\varepsilon_0 = 1$), the printed Equation `(3.3)` holds verbatim
   (`Papers.arxiv_1302_6082.IsSmoothFrenetFlowOn.deriv_flowSpeed_eq_of_spacelike`), while for
   timelike curves ($\varepsilon_0 = -1$) the printed right-hand side equals
   $-\partial v / \partial t$. Setting $\partial v / \partial t = 0$ and multiplying by
   $\varepsilon_0 / v$ still yields the exact characterization
   $\partial f_1 / \partial s = \varepsilon_0 \varepsilon_1 f_2 k_1$ of Equation `(3.4)` in both
   causal regimes; the timelike separation witness
   `Papers.arxiv_1302_6082.exists_timelike_isSmoothFrenetFlowOn_deriv_flowSpeed_ne` exhibits a
   smooth timelike flow (`ε 0 = -1`) on which the two sides differ (`1 ≠ -1`).
-/

@[expose] public section

open scoped BigOperators Interval Topology

namespace Papers.arxiv_1302_6082

open PseudoEuclidean

/-! ### 1. Smoothness & Derivative Helpers on $[0, l] \times [0, w)$ -/

section SmoothnessHelpers

private lemma contDiffAt_minkowski1Inner {n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g₁ g₂ : E → Fin n → ℝ} {x : E}
    (hg₁ : ContDiffAt ℝ ⊤ g₁ x) (hg₂ : ContDiffAt ℝ ⊤ g₂ x) :
    ContDiffAt ℝ ⊤ (fun p ↦ minkowski1Inner (g₁ p) (g₂ p)) x := by
  have hsum : ContDiffAt ℝ ⊤
      (fun p ↦ ∑ i : Fin n, singleTimelikeSign (0 : Fin n) i * g₁ p i * g₂ p i) x := by
    refine ContDiffAt.sum fun i _ ↦ ?_
    have hi₁ : ContDiffAt ℝ ⊤ (fun p ↦ g₁ p i) x := (contDiffAt_pi.mp hg₁) i
    have hi₂ : ContDiffAt ℝ ⊤ (fun p ↦ g₂ p i) x := (contDiffAt_pi.mp hg₂) i
    exact (contDiffAt_const.mul hi₁).mul hi₂
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only
  rw [minkowski1Inner_def, signedInner_apply]

private lemma deriv_eq_of_eqOn_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g₁ g₂ : ℝ → E} {l u : ℝ} (hl : 0 < l) (hu : u ∈ Set.Icc 0 l)
    (hg₁ : DifferentiableAt ℝ g₁ u) (hg₂ : DifferentiableAt ℝ g₂ u)
    (heq : ∀ ξ ∈ Set.Icc 0 l, g₁ ξ = g₂ ξ) :
    deriv g₁ u = deriv g₂ u := by
  have hud : UniqueDiffWithinAt ℝ (Set.Icc 0 l) u := uniqueDiffOn_Icc hl u hu
  have h1 : HasDerivWithinAt g₁ (deriv g₁ u) (Set.Icc 0 l) u := hg₁.hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt g₁ (deriv g₂ u) (Set.Icc 0 l) u :=
    hg₂.hasDerivAt.hasDerivWithinAt.congr (fun ξ hξ ↦ heq ξ hξ) (heq u hu)
  exact hud.eq_deriv (Set.Icc 0 l) h1 h2

private lemma deriv_eq_of_eqOn_Ico {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g₁ g₂ : ℝ → E} {w t : ℝ} (ht : t ∈ Set.Ico 0 w)
    (hg₁ : DifferentiableAt ℝ g₁ t) (hg₂ : DifferentiableAt ℝ g₂ t)
    (heq : ∀ τ ∈ Set.Ico 0 w, g₁ τ = g₂ τ) :
    deriv g₁ t = deriv g₂ t := by
  have hud : UniqueDiffWithinAt ℝ (Set.Ico 0 w) t := uniqueDiffOn_Ico 0 w t ht
  have h1 : HasDerivWithinAt g₁ (deriv g₁ t) (Set.Ico 0 w) t := hg₁.hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt g₁ (deriv g₂ t) (Set.Ico 0 w) t :=
    hg₂.hasDerivAt.hasDerivWithinAt.congr (fun τ hτ ↦ heq τ hτ) (heq t ht)
  exact hud.eq_deriv (Set.Ico 0 w) h1 h2

namespace IsSmoothFrenetFlowOn
variable {m : ℕ} {ε : Fin (m + 2) → ℝ} {α : ℝ → ℝ → Fin (m + 2) → ℝ}
  {V : ℝ → ℝ → Fin (m + 2) → Fin (m + 2) → ℝ} {k : Fin (m + 1) → ℝ → ℝ → ℝ}
  {f : Fin (m + 2) → ℝ → ℝ → ℝ} {l w u t : ℝ}
  (hflow : IsSmoothFrenetFlowOn ε α V k f l w)
include hflow

/-- Joint smoothness `ContDiffAt ℝ ⊤` of `Function.uncurry (flowSpeed α)` at every point
`(u, t) ∈ [0, l] × [0, w)`. -/
theorem contDiffAt_flowSpeed (hu : u ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) :
    ContDiffAt ℝ ⊤ (Function.uncurry (flowSpeed α)) (u, t) := by
  let d : ℝ × ℝ → Fin (m + 2) → ℝ := fun p ↦ deriv (fun u' ↦ α u' p.2) p.1
  let q : ℝ × ℝ → ℝ := fun p ↦ minkowski1Inner (d p) (d p)
  have hd : ContDiffAt ℝ ⊤ d (u, t) := contDiffAt_deriv_u (hflow.contDiffAt_curve hu ht)
  have hq : ContDiffAt ℝ ⊤ q (u, t) := contDiffAt_minkowski1Inner hd hd
  have hsign : ε 0 = 1 ∨ ε 0 = -1 :=
    isCausalSignVec_iff_eq_one_or_neg_one.mp (hflow.isCausalSignVec hu ht) 0
  have hq_ut : ε 0 * q (u, t) = flowSpeed α u t ^ 2 := by
    dsimp only [q, d]
    rw [hflow.minkowski1Inner_deriv_u_self hu ht, ← mul_assoc,
      (hflow.isCausalSignVec hu ht).mul_self 0, one_mul]
  have hpos_ut : 0 < ε 0 * q (u, t) := by
    rw [hq_ut]; exact sq_pos_of_pos (hflow.flowSpeed_pos hu ht)
  have hcont_eq : ContinuousAt (fun p ↦ ε 0 * q p) (u, t) :=
    continuousAt_const.mul hq.continuousAt
  have hev_pos : ∀ᶠ p in 𝓝 (u, t), 0 < ε 0 * q p :=
    hcont_eq.eventually (Ioi_mem_nhds hpos_ut)
  have hev_eq : Function.uncurry (flowSpeed α) =ᶠ[𝓝 (u, t)] fun p ↦ Real.sqrt (ε 0 * q p) := by
    refine hev_pos.mono fun p hp ↦ ?_
    change flowSpeed α p.1 p.2 = Real.sqrt (ε 0 * q p)
    rw [flowSpeed_def, minkowski1Norm_eq_sqrt]
    congr 1
    rcases hsign with h1 | hneg1
    · rw [h1, one_mul] at hp ⊢; exact abs_of_pos hp
    · rw [hneg1, neg_one_mul] at hp ⊢
      exact abs_of_neg (neg_pos.mp hp)
  have hsqrt : ContDiffAt ℝ ⊤ (fun p ↦ Real.sqrt (ε 0 * q p)) (u, t) :=
    (contDiffAt_const.mul hq).sqrt hpos_ut.ne'
  exact hsqrt.congr_of_eventuallyEq hev_eq

/-- Time-slice differentiability `DifferentiableAt ℝ (fun t' ↦ flowSpeed α u t') t` at
`(u, t) ∈ [0, l] × [0, w)`. -/
theorem differentiableAt_flowSpeed_t (hu : u ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) :
    DifferentiableAt ℝ (fun t' ↦ flowSpeed α u t') t :=
  differentiableAt_t_of_contDiffAt (hflow.contDiffAt_flowSpeed hu ht)

/-- Spatial-slice differentiability `DifferentiableAt ℝ (fun u' ↦ flowSpeed α u' t) u` at
`(u, t) ∈ [0, l] × [0, w)`. -/
theorem differentiableAt_flowSpeed_u (hu : u ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) :
    DifferentiableAt ℝ (fun u' ↦ flowSpeed α u' t) u :=
  differentiableAt_u_of_contDiffAt (hflow.contDiffAt_flowSpeed hu ht)

end IsSmoothFrenetFlowOn

end SmoothnessHelpers

/-! ### 2. Leibniz Differentiation of Arclength & Equivalence with Inextensibility -/

section ArclengthVariation

namespace IsSmoothFrenetFlowOn
variable {m : ℕ} {ε : Fin (m + 2) → ℝ} {α : ℝ → ℝ → Fin (m + 2) → ℝ}
  {V : ℝ → ℝ → Fin (m + 2) → Fin (m + 2) → ℝ} {k : Fin (m + 1) → ℝ → ℝ → ℝ}
  {f : Fin (m + 2) → ℝ → ℝ → ℝ} {l w u t : ℝ}
  (hflow : IsSmoothFrenetFlowOn ε α V k f l w)
include hflow

/-- Leibniz differentiation under the integral sign for the arclength variation `arcLengthVar α u`
in time `t ∈ [0, w)` (including the boundary `t = 0`), producing a `HasDerivAt` witness. -/
theorem hasDerivAt_arcLengthVar_t (hu : u ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) :
    HasDerivAt (fun t' ↦ arcLengthVar α u t')
      (∫ ξ in (0 : ℝ)..u, deriv (fun t' ↦ flowSpeed α ξ t') t) t := by
  let F : ℝ → ℝ → ℝ := fun t' ξ ↦ flowSpeed α ξ t'
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | ContDiffAt ℝ 1 (Function.uncurry F) p}
  have hsub : {t} ×ˢ [[(0 : ℝ), u]] ⊆ interior S := by
    rintro ⟨t', ξ⟩ ⟨ht', hξ⟩
    dsimp only at ht' hξ
    rw [Set.mem_singleton_iff] at ht'
    rw [ht']
    have hξ_mem : ξ ∈ Set.Icc 0 l :=
      Set.uIcc_subset_Icc ⟨le_rfl, hu.1.trans hu.2⟩ hu hξ
    have hcd_top : ContDiffAt ℝ ⊤ (Function.uncurry F) (t, ξ) :=
      ((hflow.contDiffAt_flowSpeed hξ_mem ht).comp (t, ξ)
        (contDiffAt_snd.prodMk contDiffAt_fst)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hcd1 : ContDiffAt ℝ 1 (Function.uncurry F) (t, ξ) := hcd_top.of_le (by simp)
    exact mem_interior_iff_mem_nhds.mpr (hcd1.eventually (by simp))
  obtain ⟨U, V₀, hUopen, _, htU, hV₀, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_uIcc isOpen_interior hsub
  have hU_mem : U ∈ 𝓝 t := hUopen.mem_nhds (htU rfl)
  have hCD : ContDiffOn ℝ 1 (Function.uncurry F) (U ×ˢ [[(0 : ℝ), u]]) := by
    intro p hp
    have hpS : p ∈ S := interior_subset (hUV ⟨hp.1, hV₀ hp.2⟩)
    exact hpS.contDiffWithinAt
  have hfderiv := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := MeasureTheory.volume) hU_mem hCD
  have hderiv : HasDerivAt (fun t' ↦ ∫ ξ in (0 : ℝ)..u, flowSpeed α ξ t')
      ((∫ ξ in (0 : ℝ)..u, fderiv ℝ (fun t' ↦ flowSpeed α ξ t') t) (1 : ℝ)) t :=
    hfderiv.hasDerivAt
  have hcont_dt : ContinuousOn (fun ξ ↦ deriv (fun t' ↦ flowSpeed α ξ t') t) [[(0 : ℝ), u]] := by
    intro ξ hξ
    have hξ_mem : ξ ∈ Set.Icc 0 l :=
      Set.uIcc_subset_Icc ⟨le_rfl, hu.1.trans hu.2⟩ hu hξ
    have hdt : ContDiffAt ℝ ⊤ (fun ξ' ↦ deriv (fun t' ↦ flowSpeed α ξ' t') t) ξ :=
      (contDiffAt_deriv_t (hflow.contDiffAt_flowSpeed hξ_mem ht)).comp ξ
        (contDiffAt_id.prodMk contDiffAt_const)
    exact hdt.continuousAt.continuousWithinAt
  have hcont_fd : ContinuousOn (fun ξ ↦ fderiv ℝ (fun t' ↦ flowSpeed α ξ t') t) [[(0 : ℝ), u]] := by
    have heq : (fun ξ ↦ fderiv ℝ (fun t' ↦ flowSpeed α ξ t') t) =
        fun ξ ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (deriv (fun t' ↦ flowSpeed α ξ t') t) := by
      refine funext fun ξ ↦ ContinuousLinearMap.ext fun x ↦ ?_
      calc (fderiv ℝ (fun t' ↦ flowSpeed α ξ t') t) x
          = (fderiv ℝ (fun t' ↦ flowSpeed α ξ t') t) (x • (1 : ℝ)) := by
            rw [smul_eq_mul, mul_one]
        _ = x * deriv (fun t' ↦ flowSpeed α ξ t') t := by
            rw [map_smul, fderiv_apply_one_eq_deriv, smul_eq_mul]
        _ = (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
              (deriv (fun t' ↦ flowSpeed α ξ t') t)) x := by
            simp [ContinuousLinearMap.smulRight_apply]
    rw [heq]
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp_continuousOn
      hcont_dt
  have hint_fd : IntervalIntegrable (fun ξ ↦ fderiv ℝ (fun t' ↦ flowSpeed α ξ t') t)
      MeasureTheory.volume 0 u :=
    hcont_fd.intervalIntegrable
  have heval : (∫ ξ in (0 : ℝ)..u, fderiv ℝ (fun t' ↦ flowSpeed α ξ t') t) (1 : ℝ) =
      ∫ ξ in (0 : ℝ)..u, deriv (fun t' ↦ flowSpeed α ξ t') t := by
    let L : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
    change L (∫ ξ in (0 : ℝ)..u, fderiv ℝ (fun t' ↦ flowSpeed α ξ t') t) = _
    rw [← L.intervalIntegral_comp_comm hint_fd]
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    exact fderiv_apply_one_eq_deriv
  rw [heval] at hderiv
  refine hderiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t' ↦ ?_)
  exact arcLengthVar_def α u t'

/-- Time derivative of the arclength variation `arcLengthVar α u` at `(u, t) ∈ [0, l] × [0, w)`:
`deriv (fun t' ↦ arcLengthVar α u t') t = ∫ ξ in 0..u, deriv (fun t' ↦ flowSpeed α ξ t') t`. -/
theorem deriv_arcLengthVar_t (hu : u ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) :
    deriv (fun t' ↦ arcLengthVar α u t') t =
      ∫ ξ in (0 : ℝ)..u, deriv (fun t' ↦ flowSpeed α ξ t') t :=
  (hflow.hasDerivAt_arcLengthVar_t hu ht).deriv

end IsSmoothFrenetFlowOn

/-- A smooth Frenet curve flow on `[0, l] × [0, w)` (`0 < l`) is inextensible if and only if
the time derivative of `arcLengthVar α u` vanishes identically on `[0, l] × [0, w)`. -/
theorem isInextensibleFlowOn_iff_deriv_arcLengthVar_eq_zero {m : ℕ} {ε : Fin (m + 2) → ℝ}
    {α : ℝ → ℝ → Fin (m + 2) → ℝ} {V : ℝ → ℝ → Fin (m + 2) → Fin (m + 2) → ℝ}
    {k : Fin (m + 1) → ℝ → ℝ → ℝ} {f : Fin (m + 2) → ℝ → ℝ → ℝ} {l w : ℝ}
    (hl : 0 < l) (hflow : IsSmoothFrenetFlowOn ε α V k f l w) :
    IsInextensibleFlowOn α l w ↔
      ∀ u ∈ Set.Icc 0 l, ∀ t ∈ Set.Ico 0 w, deriv (fun t' ↦ arcLengthVar α u t') t = 0 := by
  constructor
  · intro hinext u hu t ht
    rw [hflow.deriv_arcLengthVar_t hu ht]
    have hzero : ∫ ξ in (0 : ℝ)..u, deriv (fun t' ↦ flowSpeed α ξ t') t =
        ∫ _ in (0 : ℝ)..u, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      have hξ_mem : ξ ∈ Set.Icc 0 l :=
        Set.uIcc_subset_Icc ⟨le_rfl, hl.le⟩ hu hξ
      exact isInextensibleFlowOn_iff.mp hinext ξ hξ_mem t ht
    rw [hzero, intervalIntegral.integral_zero]
  · intro hzero
    rw [isInextensibleFlowOn_iff]
    intro u hu t ht
    let g : ℝ → ℝ := fun ξ ↦ deriv (fun t' ↦ flowSpeed α ξ t') t
    have hcont : ContinuousOn g (Set.Icc 0 l) := fun ξ hξ ↦ by
      have hcd : ContDiffAt ℝ ⊤ g ξ :=
        (contDiffAt_deriv_t (hflow.contDiffAt_flowSpeed hξ ht)).comp ξ
          (contDiffAt_id.prodMk contDiffAt_const)
      exact hcd.continuousAt.continuousWithinAt
    have hint : IntervalIntegrable g MeasureTheory.volume 0 u :=
      (hcont.mono (Set.uIcc_subset_Icc ⟨le_rfl, hl.le⟩ hu)).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter g (𝓝[Set.Icc 0 l] u) MeasureTheory.volume :=
      hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc u
    have hftc : HasDerivWithinAt (fun u' ↦ ∫ ξ in (0 : ℝ)..u', g ξ) (g u) (Set.Icc 0 l) u := by
      have : Fact (u ∈ Set.Icc 0 l) := ⟨hu⟩
      exact intervalIntegral.integral_hasDerivWithinAt_right hint hmeas (hcont u hu)
    have hconst : HasDerivWithinAt (fun u' ↦ ∫ ξ in (0 : ℝ)..u', g ξ) 0 (Set.Icc 0 l) u := by
      refine (hasDerivWithinAt_const u (Set.Icc 0 l) 0).congr (fun u' hu' ↦ ?_) ?_
      · rw [← hflow.deriv_arcLengthVar_t hu' ht]; exact hzero u' hu' t ht
      · rw [← hflow.deriv_arcLengthVar_t hu ht]; exact hzero u hu t ht
    exact (uniqueDiffOn_Icc hl u hu).eq_deriv (Set.Icc 0 l) hftc hconst

end ArclengthVariation

/-! ### 3. Speed Evolution Identity -/

section SpeedEvolution

private lemma minkowski1Inner_frame0_deriv_frame_u {m : ℕ} {ε : Fin (m + 2) → ℝ}
    {α : ℝ → ℝ → Fin (m + 2) → ℝ} {V : ℝ → ℝ → Fin (m + 2) → Fin (m + 2) → ℝ}
    {k : Fin (m + 1) → ℝ → ℝ → ℝ} {f : Fin (m + 2) → ℝ → ℝ → ℝ} {l w u t : ℝ}
    (hflow : IsSmoothFrenetFlowOn ε α V k f l w)
    (hu : u ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) (i : Fin (m + 2)) :
    minkowski1Inner (V u t 0) (deriv (fun u' ↦ V u' t i) u) =
      if i = 1 then -(ε 1 * flowSpeed α u t * k 0 u t) else 0 := by
  have hf := hflow.hasFrenetFrameAt hu ht
  have hfr := hf.isPseudoOrthonormalFrame
  have hnorm : minkowski1Norm (deriv (fun u' ↦ α u' t) u) = flowSpeed α u t :=
    (flowSpeed_def α u t).symm
  rcases eq_or_ne i 1 with rfl | hi1
  · simp only [ite_true]
    cases m with
    | zero =>
      have hlast := hf.deriv_last
      have h1 : (1 : Fin 2) = Fin.last (0 + 1) := rfl
      have h0 : (0 : Fin 2) = (Fin.last 0).castSucc := rfl
      have h0' : (0 : Fin 1) = Fin.last 0 := rfl
      rw [h1, hlast, hnorm, ← h0, ← h0', minkowski1Inner_smul_right, minkowski1Inner_def,
        hfr.signedInner_self 0]
      have h1' : Fin.last (0 + 1) = (1 : Fin 2) := rfl
      rw [h1']
      linear_combination -(flowSpeed α u t * ε 1 * k 0 u t) * hf.isCausalSignVec.mul_self 0
    | succ m' =>
      have hint := hf.deriv_interior (0 : Fin (m' + 1))
      have h1 : (1 : Fin (m' + 3)) = (0 : Fin (m' + 1)).castSucc.succ := rfl
      have h0 : (0 : Fin (m' + 3)) = (0 : Fin (m' + 1)).castSucc.castSucc := rfl
      have h0' : (0 : Fin (m' + 2)) = (0 : Fin (m' + 1)).castSucc := rfl
      have h2ne : (0 : Fin (m' + 3)) ≠ (0 : Fin (m' + 1)).succ.succ :=
        (Fin.succ_ne_zero _).symm
      rw [h1, hint, hnorm, minkowski1Inner_smul_right, minkowski1Inner_add_right,
        minkowski1Inner_smul_right, minkowski1Inner_smul_right, ← h0, ← h0',
        minkowski1Inner_def, hfr.signedInner_self 0, minkowski1Inner_def,
        hfr.signedInner_of_ne h2ne, mul_zero, add_zero]
      have h1s : Fin.succ (0 : Fin (m' + 2)) = (1 : Fin (m' + 3)) := rfl
      rw [h1s]
      linear_combination -(flowSpeed α u t * ε 1 * k 0 u t) * hf.isCausalSignVec.mul_self 0
  · simp only [hi1, ite_false]
    rcases eq_or_ne i 0 with rfl | hi0
    · have h01 : (0 : Fin (m + 2)) ≠ 1 := by
        intro h; have hv := congr_arg Fin.val h; simp at hv
      rw [hf.deriv_zero, minkowski1Inner_smul_right, minkowski1Inner_def,
        hfr.signedInner_of_ne h01, mul_zero]
    · rcases eq_or_ne i (Fin.last (m + 1)) with rfl | hiL
      · have h0P : (0 : Fin (m + 2)) ≠ (Fin.last m).castSucc := by
          intro h
          cases m with
          | zero => exact hi1 rfl
          | succ m' => have hv := congr_arg Fin.val h; simp at hv
        rw [hf.deriv_last, minkowski1Inner_smul_right, minkowski1Inner_def,
          hfr.signedInner_of_ne h0P, mul_zero]
      · have hi_lt : i.val < m + 1 :=
          lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) fun hv ↦ hiL (Fin.ext hv)
        have hi_gt1 : 1 < i.val := by
          have : i.val ≠ 0 := fun hv ↦ hi0 (Fin.ext hv)
          have : i.val ≠ 1 := fun hv ↦ hi1 (Fin.ext hv)
          omega
        let j : Fin m := ⟨i.val - 1, by omega⟩
        have hj_eq : j.castSucc.succ = i := Fin.ext (by simp [j]; omega)
        have h0p : (0 : Fin (m + 2)) ≠ j.castSucc.castSucc := by
          intro h; have hv := congr_arg Fin.val h; simp [j] at hv; omega
        have h0n : (0 : Fin (m + 2)) ≠ j.succ.succ := (Fin.succ_ne_zero _).symm
        rw [← hj_eq, hf.deriv_interior j, minkowski1Inner_smul_right, minkowski1Inner_add_right,
          minkowski1Inner_smul_right, minkowski1Inner_smul_right, minkowski1Inner_def,
          hfr.signedInner_of_ne h0p, minkowski1Inner_def, hfr.signedInner_of_ne h0n,
          mul_zero, mul_zero, add_zero, mul_zero]

namespace IsSmoothFrenetFlowOn
variable {m : ℕ} {ε : Fin (m + 2) → ℝ} {α : ℝ → ℝ → Fin (m + 2) → ℝ}
  {V : ℝ → ℝ → Fin (m + 2) → Fin (m + 2) → ℝ} {k : Fin (m + 1) → ℝ → ℝ → ℝ}
  {f : Fin (m + 2) → ℝ → ℝ → ℝ} {l w u t : ℝ}
  (hflow : IsSmoothFrenetFlowOn ε α V k f l w)
include hflow

/-- Speed evolution identity along a smooth Frenet curve flow on `[0, l] × [0, w)` (`0 < l`):
`deriv (fun t' ↦ flowSpeed α u t') t =`
`deriv (fun u' ↦ f 0 u' t) u - ε 0 * ε 1 * f 1 u t * flowSpeed α u t * k 0 u t`. -/
theorem deriv_flowSpeed_eq (hl : 0 < l) (hu : u ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) :
    deriv (fun t' ↦ flowSpeed α u t') t =
      deriv (fun u' ↦ f 0 u' t) u - ε 0 * ε 1 * f 1 u t * flowSpeed α u t * k 0 u t := by
  have hdu_cd : ContDiffAt ℝ ⊤ (Function.uncurry fun u' t' ↦ deriv (fun ξ ↦ α ξ t') u') (u, t) :=
    contDiffAt_deriv_u (hflow.contDiffAt_curve hu ht)
  have hdu_diff_t : DifferentiableAt ℝ (fun t' ↦ deriv (fun u' ↦ α u' t') u) t :=
    differentiableAt_t_of_contDiffAt hdu_cd
  have hinner_diff : DifferentiableAt ℝ
      (fun t' ↦ minkowski1Inner (deriv (fun u' ↦ α u' t') u) (deriv (fun u' ↦ α u' t') u)) t :=
    (hasDerivAt_minkowski1Inner hdu_diff_t.hasDerivAt hdu_diff_t.hasDerivAt).differentiableAt
  have hv_diff : DifferentiableAt ℝ (fun t' ↦ flowSpeed α u t') t :=
    hflow.differentiableAt_flowSpeed_t hu ht
  have hsq_diff : DifferentiableAt ℝ (fun t' ↦ ε 0 * flowSpeed α u t' ^ 2) t :=
    ((hv_diff.hasDerivAt.pow 2).const_mul (ε 0)).differentiableAt
  have hdt_eq : deriv (fun t' ↦ minkowski1Inner (deriv (fun u' ↦ α u' t') u)
        (deriv (fun u' ↦ α u' t') u)) t =
      deriv (fun t' ↦ ε 0 * flowSpeed α u t' ^ 2) t :=
    deriv_eq_of_eqOn_Ico ht hinner_diff hsq_diff fun τ hτ ↦
      hflow.minkowski1Inner_deriv_u_self hu hτ
  have hlhs : deriv (fun t' ↦ minkowski1Inner (deriv (fun u' ↦ α u' t') u)
        (deriv (fun u' ↦ α u' t') u)) t =
      2 * minkowski1Inner (deriv (fun u' ↦ α u' t) u)
        (deriv (fun t' ↦ deriv (fun u' ↦ α u' t') u) t) := by
    rw [(hasDerivAt_minkowski1Inner hdu_diff_t.hasDerivAt hdu_diff_t.hasDerivAt).deriv,
      minkowski1Inner_comm (deriv (fun u' ↦ α u' t) u)]
    ring
  have hrhs : deriv (fun t' ↦ ε 0 * flowSpeed α u t' ^ 2) t =
      2 * ε 0 * flowSpeed α u t * deriv (fun t' ↦ flowSpeed α u t') t := by
    have hsq : HasDerivAt (fun t' ↦ ε 0 * flowSpeed α u t' ^ 2)
        (ε 0 * (2 * flowSpeed α u t ^ (2 - 1) * deriv (fun t' ↦ flowSpeed α u t') t)) t :=
      (hv_diff.hasDerivAt.pow 2).const_mul (ε 0)
    rw [hsq.deriv]
    ring
  have hschwarz : deriv (fun t' ↦ deriv (fun u' ↦ α u' t') u) t =
      deriv (fun u' ↦ deriv (fun t' ↦ α u' t') t) u :=
    (deriv_u_deriv_t_eq_vec (hflow.contDiffAt_curve hu ht)).symm
  have hdt_diff_u : DifferentiableAt ℝ (fun u' ↦ deriv (fun t' ↦ α u' t') t) u :=
    differentiableAt_u_of_contDiffAt (contDiffAt_deriv_t (hflow.contDiffAt_curve hu ht))
  have hsum_hd : HasDerivAt (fun u' ↦ ∑ i : Fin (m + 2), f i u' t • V u' t i)
      (∑ i : Fin (m + 2),
        (deriv (fun u' ↦ f i u' t) u • V u t i + f i u t • deriv (fun u' ↦ V u' t i) u)) u := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hf_i := (hflow.differentiableAt_speed_u hu ht i).hasDerivAt
    have hV_i := (hflow.differentiableAt_frame_u hu ht i).hasDerivAt
    exact (hf_i.fun_smul hV_i).congr_deriv (add_comm _ _)
  have hdu_eq : deriv (fun u' ↦ deriv (fun t' ↦ α u' t') t) u =
      ∑ i : Fin (m + 2),
        (deriv (fun u' ↦ f i u' t) u • V u t i + f i u t • deriv (fun u' ↦ V u' t i) u) := by
    rw [← hsum_hd.deriv]
    exact deriv_eq_of_eqOn_Icc hl hu hdt_diff_u hsum_hd.differentiableAt fun ξ hξ ↦
      hflow.deriv_curve_t hξ ht
  have hpair : minkowski1Inner (deriv (fun u' ↦ α u' t) u)
        (deriv (fun u' ↦ deriv (fun t' ↦ α u' t') t) u) =
      flowSpeed α u t * (ε 0 * deriv (fun u' ↦ f 0 u' t) u -
        ε 1 * f 1 u t * flowSpeed α u t * k 0 u t) := by
    have hfr := hflow.isPseudoOrthonormalFrame hu ht
    rw [hflow.deriv_curve_u hu ht, hdu_eq, minkowski1Inner_smul_left, minkowski1Inner_sum_right]
    have hterm : ∀ i : Fin (m + 2),
        minkowski1Inner (V u t 0)
          (deriv (fun u' ↦ f i u' t) u • V u t i + f i u t • deriv (fun u' ↦ V u' t i) u) =
        (if i = 0 then ε 0 * deriv (fun u' ↦ f 0 u' t) u else 0) +
          (if i = 1 then -(ε 1 * f 1 u t * flowSpeed α u t * k 0 u t) else 0) := fun i ↦ by
      rw [minkowski1Inner_add_right, minkowski1Inner_smul_right, minkowski1Inner_smul_right,
        minkowski1Inner_def, hfr.signedInner_eq 0 i,
        minkowski1Inner_frame0_deriv_frame_u hflow hu ht i]
      congr 1
      · by_cases hi0 : i = 0
        · subst hi0; simp [mul_comm]
        · simp [hi0, Ne.symm hi0]
      · by_cases hi1 : i = 1
        · subst hi1; simp; ring
        · simp [hi1]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have h2v : 2 * ε 0 * flowSpeed α u t * deriv (fun t' ↦ flowSpeed α u t') t =
      2 * flowSpeed α u t * (ε 0 * deriv (fun u' ↦ f 0 u' t) u -
        ε 1 * f 1 u t * flowSpeed α u t * k 0 u t) := by
    calc 2 * ε 0 * flowSpeed α u t * deriv (fun t' ↦ flowSpeed α u t') t
        = deriv (fun t' ↦ ε 0 * flowSpeed α u t' ^ 2) t := hrhs.symm
      _ = deriv (fun t' ↦ minkowski1Inner (deriv (fun u' ↦ α u' t') u)
            (deriv (fun u' ↦ α u' t') u)) t := hdt_eq.symm
      _ = 2 * minkowski1Inner (deriv (fun u' ↦ α u' t) u)
            (deriv (fun u' ↦ deriv (fun t' ↦ α u' t') t) u) := by rw [hlhs, hschwarz]
      _ = 2 * flowSpeed α u t * (ε 0 * deriv (fun u' ↦ f 0 u' t) u -
            ε 1 * f 1 u t * flowSpeed α u t * k 0 u t) := by rw [hpair]; ring
  have hv_ne : 2 * flowSpeed α u t ≠ 0 := mul_ne_zero two_ne_zero (hflow.flowSpeed_ne_zero hu ht)
  have hscaled : ε 0 * deriv (fun t' ↦ flowSpeed α u t') t =
      ε 0 * deriv (fun u' ↦ f 0 u' t) u - ε 1 * f 1 u t * flowSpeed α u t * k 0 u t := by
    apply mul_left_cancel₀ hv_ne
    linear_combination h2v
  have hmul := congr_arg (ε 0 * ·) hscaled
  have hε0 := (hflow.isCausalSignVec hu ht).mul_self 0
  linear_combination hmul - deriv (fun t' ↦ flowSpeed α u t') t * hε0 +
    deriv (fun u' ↦ f 0 u' t) u * hε0

/-- Causal-sign form of the speed evolution identity:
`ε 0 * deriv (fun t' ↦ flowSpeed α u t') t =`
`ε 0 * deriv (fun u' ↦ f 0 u' t) u - ε 1 * f 1 u t * flowSpeed α u t * k 0 u t`. -/
theorem sign_mul_deriv_flowSpeed_eq (hl : 0 < l) (hu : u ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) :
    ε 0 * deriv (fun t' ↦ flowSpeed α u t') t =
      ε 0 * deriv (fun u' ↦ f 0 u' t) u - ε 1 * f 1 u t * flowSpeed α u t * k 0 u t := by
  have hε0 := (hflow.isCausalSignVec hu ht).mul_self 0
  have h := hflow.deriv_flowSpeed_eq hl hu ht
  linear_combination ε 0 * h - (ε 1 * f 1 u t * flowSpeed α u t * k 0 u t) * hε0

/-- In the spacelike regime (`ε 0 = 1`), the speed evolution identity matches the literal form
`deriv (fun t' ↦ flowSpeed α u t') t =`
`ε 0 * deriv (fun u' ↦ f 0 u' t) u - ε 1 * f 1 u t * flowSpeed α u t * k 0 u t`. -/
theorem deriv_flowSpeed_eq_of_spacelike (hl : 0 < l) (hu : u ∈ Set.Icc 0 l)
    (ht : t ∈ Set.Ico 0 w) (hsp : ε 0 = 1) :
    deriv (fun t' ↦ flowSpeed α u t') t =
      ε 0 * deriv (fun u' ↦ f 0 u' t) u - ε 1 * f 1 u t * flowSpeed α u t * k 0 u t := by
  have h := hflow.sign_mul_deriv_flowSpeed_eq hl hu ht
  conv_lhs at h => rw [hsp, one_mul]
  exact h

/-- Intrinsic arclength-derivative form of the speed evolution identity:
`deriv (fun t' ↦ flowSpeed α u t') t =`
`flowSpeed α u t * (arcDerivScalar α (f 0) u t - ε 0 * ε 1 * f 1 u t * k 0 u t)`. -/
theorem deriv_flowSpeed_eq_arcDerivScalar (hl : 0 < l) (hu : u ∈ Set.Icc 0 l)
    (ht : t ∈ Set.Ico 0 w) :
    deriv (fun t' ↦ flowSpeed α u t') t =
      flowSpeed α u t * (arcDerivScalar α (f 0) u t - ε 0 * ε 1 * f 1 u t * k 0 u t) := by
  rw [hflow.deriv_flowSpeed_eq hl hu ht, arcDerivScalar_def, mul_sub,
    ← mul_assoc (flowSpeed α u t), mul_inv_cancel₀ (hflow.flowSpeed_ne_zero hu ht), one_mul]
  ring

end IsSmoothFrenetFlowOn

end SpeedEvolution

/-! ### 4. Necessary and Sufficient Inextensibility Condition & Speed Persistence -/

section InextensibilityCharacterization

/-- Necessary and sufficient condition for inextensibility of a smooth Frenet flow on
`[0, l] × [0, w)` (`0 < l`) in $E_1^{m+2}$: the flow is inextensible if and only if
`arcDerivScalar α (f 0) u t = ε 0 * ε 1 * f 1 u t * k 0 u t` on `[0, l] × [0, w)`. -/
theorem isInextensibleFlowOn_iff_arcDerivScalar_eq {m : ℕ} {ε : Fin (m + 2) → ℝ}
    {α : ℝ → ℝ → Fin (m + 2) → ℝ} {V : ℝ → ℝ → Fin (m + 2) → Fin (m + 2) → ℝ}
    {k : Fin (m + 1) → ℝ → ℝ → ℝ} {f : Fin (m + 2) → ℝ → ℝ → ℝ} {l w : ℝ}
    (hl : 0 < l) (hflow : IsSmoothFrenetFlowOn ε α V k f l w) :
    IsInextensibleFlowOn α l w ↔
      ∀ u ∈ Set.Icc 0 l, ∀ t ∈ Set.Ico 0 w,
        arcDerivScalar α (f 0) u t = ε 0 * ε 1 * f 1 u t * k 0 u t := by
  rw [isInextensibleFlowOn_iff]
  refine forall₂_congr fun u hu ↦ forall₂_congr fun t ht ↦ ?_
  rw [hflow.deriv_flowSpeed_eq_arcDerivScalar hl hu ht, mul_eq_zero,
    or_iff_right (hflow.flowSpeed_ne_zero hu ht), sub_eq_zero]

/-- Arclength-preservation corollary: time-constancy of `arcLengthVar α u` on `[0, l] × [0, w)`
(`0 < l`) is equivalent to `arcDerivScalar α (f 0) u t = ε 0 * ε 1 * f 1 u t * k 0 u t`. -/
theorem deriv_arcLengthVar_eq_zero_iff_arcDerivScalar_eq {m : ℕ} {ε : Fin (m + 2) → ℝ}
    {α : ℝ → ℝ → Fin (m + 2) → ℝ} {V : ℝ → ℝ → Fin (m + 2) → Fin (m + 2) → ℝ}
    {k : Fin (m + 1) → ℝ → ℝ → ℝ} {f : Fin (m + 2) → ℝ → ℝ → ℝ} {l w : ℝ}
    (hl : 0 < l) (hflow : IsSmoothFrenetFlowOn ε α V k f l w) :
    (∀ u ∈ Set.Icc 0 l, ∀ t ∈ Set.Ico 0 w, deriv (fun t' ↦ arcLengthVar α u t') t = 0) ↔
      ∀ u ∈ Set.Icc 0 l, ∀ t ∈ Set.Ico 0 w,
        arcDerivScalar α (f 0) u t = ε 0 * ε 1 * f 1 u t * k 0 u t :=
  (isInextensibleFlowOn_iff_deriv_arcLengthVar_eq_zero hl hflow).symm.trans
    (isInextensibleFlowOn_iff_arcDerivScalar_eq hl hflow)

/-- Any curve flow whose parametric speed `flowSpeed α u t` is time-differentiable and
independent of `t ∈ [0, w)` at each `u ∈ [0, l]` is inextensible on `[0, l] × [0, w)`. -/
theorem isInextensibleFlowOn_of_flowSpeed_const {n : ℕ} [NeZero n]
    {α : ℝ → ℝ → Fin n → ℝ} {l w : ℝ} {c : ℝ → ℝ}
    (hdiff : ∀ u ∈ Set.Icc 0 l, ∀ t ∈ Set.Ico 0 w,
      DifferentiableAt ℝ (fun t' ↦ flowSpeed α u t') t)
    (hconst : ∀ u ∈ Set.Icc 0 l, ∀ t ∈ Set.Ico 0 w, flowSpeed α u t = c u) :
    IsInextensibleFlowOn α l w := by
  rw [isInextensibleFlowOn_iff]
  intro u hu t ht
  rw [deriv_eq_of_eqOn_Ico ht (hdiff u hu t ht) (differentiableAt_const (c u)) (hconst u hu),
    deriv_const]

/-- Any curve flow whose parametric speed is time-differentiable and satisfies
`flowSpeed α u t = 1` on `[0, l] × [0, w)` is inextensible on `[0, l] × [0, w)`. -/
theorem isInextensibleFlowOn_of_flowSpeed_eq_one {n : ℕ} [NeZero n]
    {α : ℝ → ℝ → Fin n → ℝ} {l w : ℝ}
    (hdiff : ∀ u ∈ Set.Icc 0 l, ∀ t ∈ Set.Ico 0 w,
      DifferentiableAt ℝ (fun t' ↦ flowSpeed α u t') t)
    (hunit : ∀ u ∈ Set.Icc 0 l, ∀ t ∈ Set.Ico 0 w, flowSpeed α u t = 1) :
    IsInextensibleFlowOn α l w :=
  isInextensibleFlowOn_of_flowSpeed_const (c := fun _ ↦ 1) hdiff hunit

namespace IsSmoothFrenetFlowOn
variable {m : ℕ} {ε : Fin (m + 2) → ℝ} {α : ℝ → ℝ → Fin (m + 2) → ℝ}
  {V : ℝ → ℝ → Fin (m + 2) → Fin (m + 2) → ℝ} {k : Fin (m + 1) → ℝ → ℝ → ℝ}
  {f : Fin (m + 2) → ℝ → ℝ → ℝ} {l w u t : ℝ}
  (hflow : IsSmoothFrenetFlowOn ε α V k f l w)
include hflow

/-- Along an inextensible smooth Frenet flow on `[0, l] × [0, w)`, the curve speed at any time
`t ∈ [0, w)` equals its initial speed `flowSpeed α u 0`. -/
theorem flowSpeed_eq_initial_of_isInextensibleFlowOn (hinext : IsInextensibleFlowOn α l w)
    (hu : u ∈ Set.Icc 0 l) (ht : t ∈ Set.Ico 0 w) :
    flowSpeed α u t = flowSpeed α u 0 := by
  have h0 : (0 : ℝ) ∈ Set.Ico 0 w := ⟨le_rfl, ht.1.trans_lt ht.2⟩
  refine (convex_Ico 0 w).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (f := fun t' ↦ flowSpeed α u t') ?_ ?_ ht h0
  · exact fun τ hτ ↦ (hflow.differentiableAt_flowSpeed_t hu hτ).differentiableWithinAt
  · intro τ hτ
    have hderiv : deriv (fun t' ↦ flowSpeed α u t') τ = 0 :=
      isInextensibleFlowOn_iff.mp hinext u hu τ hτ
    have hfd : HasFDerivWithinAt (fun t' ↦ flowSpeed α u t') (0 : ℝ →L[ℝ] ℝ)
        (Set.Ico 0 w) τ := by
      have hda : HasDerivAt (fun t' ↦ flowSpeed α u t') 0 τ :=
        hderiv ▸ (hflow.differentiableAt_flowSpeed_t hu hτ).hasDerivAt
      simpa using hda.hasFDerivAt.hasFDerivWithinAt
    exact hfd.fderivWithin (uniqueDiffOn_Ico 0 w τ hτ)

/-- A smooth Frenet flow whose initial curve is unit-speed (`flowSpeed α u 0 = 1` on `[0, l]`) is
inextensible on `[0, l] × [0, w)` if and only if every time slice remains unit-speed. -/
theorem isInextensibleFlowOn_iff_flowSpeed_eq_one
    (hunit : ∀ u ∈ Set.Icc 0 l, flowSpeed α u 0 = 1) :
    IsInextensibleFlowOn α l w ↔
      ∀ u ∈ Set.Icc 0 l, ∀ t ∈ Set.Ico 0 w, flowSpeed α u t = 1 :=
  ⟨fun hinext u hu _ ht ↦
      (hflow.flowSpeed_eq_initial_of_isInextensibleFlowOn hinext hu ht).trans (hunit u hu),
    fun hv ↦ isInextensibleFlowOn_of_flowSpeed_eq_one
      (fun _ hu _ ht ↦ hflow.differentiableAt_flowSpeed_t hu ht) hv⟩

/-- Along an inextensible smooth Frenet flow starting from a unit-speed curve
(`flowSpeed α u 0 = 1` on `[0, l]`), every spatial curve `s ↦ α s t` (`t ∈ [0, w)`) carries a
unit-speed moving Frenet frame `HasUnitFrenetFrameOn` on `[0, l]`. -/
theorem hasUnitFrenetFrameOn_of_isInextensibleFlowOn (hinext : IsInextensibleFlowOn α l w)
    (hunit : ∀ u ∈ Set.Icc 0 l, flowSpeed α u 0 = 1) (ht : t ∈ Set.Ico 0 w) :
    HasUnitFrenetFrameOn ε (fun s ↦ α s t) (fun s ↦ V s t) (fun j s ↦ k j s t)
      (Set.Icc 0 l) := by
  have hspeed : ∀ s ∈ Set.Icc 0 l, minkowski1Norm (deriv (fun u' ↦ α u' t) s) = 1 := fun s hs ↦ by
    rw [← flowSpeed_def α s t]
    exact (hflow.isInextensibleFlowOn_iff_flowSpeed_eq_one hunit).mp hinext s hs t ht
  exact (hasFrenetFrameOn_iff_hasUnitFrenetFrameOn hspeed).mp (hflow.hasFrenetFrameOn ht)

end IsSmoothFrenetFlowOn

end InextensibilityCharacterization

/-! ### 5. Timelike Sign Separation Witness -/

section TimelikeSeparation

/-- Non-vacuity and timelike sign-separation witness in $E_1^2$ (`m = 0`): the smooth timelike
scaling flow `α u t = ![(1 + t) * u, 0]` on `[0, 1] × [0, 1)` satisfies
`IsSmoothFrenetFlowOn` with `ε 0 = -1`, while at `(0, 0)` its speed derivative equals `1 ≠ -1`,
separating `IsSmoothFrenetFlowOn.deriv_flowSpeed_eq` from the expression
`ε 0 * deriv (fun u' ↦ f 0 u' 0) 0 - ε 1 * f 1 0 0 * flowSpeed α 0 0 * k 0 0 0`. -/
theorem exists_timelike_isSmoothFrenetFlowOn_deriv_flowSpeed_ne :
    ∃ (ε : Fin 2 → ℝ) (α : ℝ → ℝ → Fin 2 → ℝ) (V : ℝ → ℝ → Fin 2 → Fin 2 → ℝ)
      (k : Fin 1 → ℝ → ℝ → ℝ) (f : Fin 2 → ℝ → ℝ → ℝ),
      IsSmoothFrenetFlowOn ε α V k f 1 1 ∧ ε 0 = -1 ∧
        deriv (fun t' ↦ flowSpeed α 0 t') 0 ≠
          ε 0 * deriv (fun u' ↦ f 0 u' 0) 0 - ε 1 * f 1 0 0 * flowSpeed α 0 0 * k 0 0 0 := by
  let ε : Fin 2 → ℝ := singleTimelikeSign 0
  let α : ℝ → ℝ → Fin 2 → ℝ := fun u t ↦ ![(1 + t) * u, 0]
  let V : ℝ → ℝ → Fin 2 → Fin 2 → ℝ := fun _ _ i ↦ Pi.single i 1
  let k : Fin 1 → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
  let f : Fin 2 → ℝ → ℝ → ℝ := fun i u _ ↦ if i = 0 then u else 0
  have hfr : IsPseudoOrthonormalFrame (singleTimelikeSign 0) ε (V 0 0) :=
    isPseudoOrthonormalFrame_stdBasis (isCausalSignVec_singleTimelikeSign 0)
  have hdu (u t : ℝ) : HasDerivAt (fun u' ↦ α u' t) ![1 + t, 0] u := by
    rw [hasDerivAt_pi]; intro i
    fin_cases i
    · simpa [α] using (hasDerivAt_id u).const_mul (1 + t)
    · simpa [α] using hasDerivAt_const u (0 : ℝ)
  have hnorm {t : ℝ} (ht : t ∈ Set.Ico 0 1) (u : ℝ) :
      minkowski1Norm (deriv (fun u' ↦ α u' t) u) = 1 + t := by
    have ht0 : 0 < 1 + t := by linarith [ht.1]
    have hsucc : (Fin.succ 0 : Fin 2) = 1 := rfl
    rw [(hdu u t).deriv, minkowski1Norm_eq_sqrt, minkowski1Inner_succ, Fin.sum_univ_one]
    simp only [hsucc, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
    rw [show -(1 + t) * (1 + t) = -((1 + t) ^ 2) by ring, abs_neg,
      abs_of_nonneg (sq_nonneg _), Real.sqrt_sq ht0.le]
  have hsff : IsSmoothFrenetFlowOn ε α V k f 1 1 := by
    refine ⟨fun t ht u _ ↦ ?_, fun u _ t _ ↦ ?_, fun u _ t _ ↦ ?_⟩
    · have ht0 : 0 < 1 + t := by linarith [ht.1]
      refine ⟨hfr, ?_, ?_, ?_, fun j ↦ Fin.elim0 j, ?_⟩
      · rw [hnorm ht u]; exact ht0
      · rw [hnorm ht u]
        refine (hdu u t).congr_deriv ?_
        ext i; fin_cases i <;> simp [V]
      · simpa [V, k] using hasDerivAt_const u (V u t 0)
      · simpa [V, k, Fin.last] using hasDerivAt_const u (V u t 1)
    · refine HasDerivAt.congr_deriv (f' := ![u, 0]) ?_ ?_
      · rw [hasDerivAt_pi]; intro i
        fin_cases i
        · simpa [α] using ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).mul_const u
        · simpa [α] using hasDerivAt_const t (0 : ℝ)
      · ext i; fin_cases i <;> simp [V, f, Fin.sum_univ_two]
    · refine ⟨?_, fun _ ↦ contDiffAt_const, fun _ ↦ contDiffAt_const, fun i ↦ ?_⟩
      · refine (contDiff_pi.mpr fun i ↦ ?_).contDiffAt
        fin_cases i
        · exact (contDiff_const.add contDiff_snd).mul contDiff_fst
        · exact contDiff_const
      · fin_cases i
        · change ContDiffAt ℝ ⊤ Prod.fst (u, t); exact contDiff_fst.contDiffAt
        · change ContDiffAt ℝ ⊤ (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (u, t); exact contDiffAt_const
  have hdv : deriv (fun t' ↦ flowSpeed α 0 t') 0 = 1 := by
    have hev : (fun t' ↦ flowSpeed α 0 t') =ᶠ[𝓝 (0 : ℝ)] fun t' ↦ 1 + t' := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t' ht'
      have hpos : 0 ≤ 1 + t' := by linarith [Set.mem_Ioi.mp ht']
      have hsucc : (Fin.succ 0 : Fin 2) = 1 := rfl
      rw [flowSpeed_def, (hdu 0 t').deriv, minkowski1Norm_eq_sqrt, minkowski1Inner_succ,
        Fin.sum_univ_one]
      simp only [hsucc, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
      rw [show -(1 + t') * (1 + t') = -((1 + t') ^ 2) by ring, abs_neg,
        abs_of_nonneg (sq_nonneg _), Real.sqrt_sq hpos]
    rw [hev.deriv_eq]
    simp
  have hdf : deriv (fun u' ↦ f 0 u' 0) 0 = 1 := by
    simp [f]
  refine ⟨ε, α, V, k, f, hsff, by simp [ε], ?_⟩
  rw [hdv, hdf]
  norm_num [ε, f, k]

end TimelikeSeparation

end Papers.arxiv_1302_6082
