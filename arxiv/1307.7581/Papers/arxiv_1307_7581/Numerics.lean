module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Stochastic Switching in Slow-Fast Systems: Appendix A (Numerical Discretization)

This file formalizes Appendix A ("Stochastic simulations") of Heckman and Schwartz,
*Stochastic switching in slow-fast systems: a large fluctuation approach* (`arXiv:1307.7581v2`),
analyzing explicit Euler stiffness, implicit Euler–Milstein contraction solvability and
unconditional A-stability, and exact $\epsilon$-independent well-posedness of the nonlinear
implicit step for the stochastic damped Duffing oscillator.

## Main declarations

- `Papers.arxiv_1307_7581.explicitEulerStep`,
  `Papers.arxiv_1307_7581.explicitEulerStep_linear_fast_iterate`: explicit Euler map for the
  deterministic slow-fast system $\dot{x} = F(x, y)$, $\epsilon \dot{y} = G(x, y)$ with step
  size $\nu$ and its $k$-step iteration for linear fast drift.
- `Papers.arxiv_1307_7581.explicitEulerFDeriv`,
  `Papers.arxiv_1307_7581.hasFDerivAt_explicitEulerStep`,
  `Papers.arxiv_1307_7581.fderiv_explicitEulerStep`: exact Fréchet derivative of the explicit
  Euler step, exhibiting the $\nu / \epsilon$ fast-component Jacobian scaling.
- `Papers.arxiv_1307_7581.abs_explicitEuler_amp_lt_one_iff`,
  `Papers.arxiv_1307_7581.one_lt_abs_explicitEuler_amp_iff`,
  `Papers.arxiv_1307_7581.abs_explicitEuler_amp_duffing_lt_one_iff`: sharp linear stability
  threshold $|1 + (\nu / \epsilon) \lambda| < 1 \iff \nu < 2\epsilon / (-\lambda)$ (and
  $\nu < 2\epsilon$ for Duffing fast damping $\lambda = -1$).
- `Papers.arxiv_1307_7581.tendsto_explicitEuler_amp_decay`,
  `Papers.arxiv_1307_7581.tendsto_explicitEuler_linear_decay`,
  `Papers.arxiv_1307_7581.tendsto_explicitEuler_amp_blowup`: geometric decay below the stiffness
  threshold and geometric divergence above it.
- `Papers.arxiv_1307_7581.IsImplicitStep`, `Papers.arxiv_1307_7581.implicitStepMap`,
  `Papers.arxiv_1307_7581.isImplicitStep_iff_isFixedPt`: the implicit Euler–Milstein update
  relation and associated fixed-point map.
- `Papers.arxiv_1307_7581.contractingWith_implicitStepMap`,
  `Papers.arxiv_1307_7581.existsUnique_isImplicitStep_of_lipschitz`,
  `Papers.arxiv_1307_7581.picard_converges_isImplicitStep_of_lipschitz`: Banach contraction
  existence, uniqueness, and geometric Picard convergence on complete normed spaces.
- `Papers.arxiv_1307_7581.one_lt_implicitFast_denom`,
  `Papers.arxiv_1307_7581.implicitFast_step_iff`,
  `Papers.arxiv_1307_7581.abs_implicitFast_amp_lt_one`,
  `Papers.arxiv_1307_7581.tendsto_implicitFast_decay`,
  `Papers.arxiv_1307_7581.tendsto_implicitFast_iterate_zero`,
  `Papers.arxiv_1307_7581.abs_implicitFast_duffing_amp_lt_one`: unconditional A-stability and
  geometric decay of the implicit fast step for all $\epsilon > 0$, $\nu > 0$, and $\lambda < 0$.
- `Papers.arxiv_1307_7581.duffingSlowF`, `Papers.arxiv_1307_7581.duffingFastG`,
  `Papers.arxiv_1307_7581.duffingImplicitCubic`,
  `Papers.arxiv_1307_7581.duffing_isImplicitStep_iff`,
  `Papers.arxiv_1307_7581.continuous_duffingImplicitCubic`,
  `Papers.arxiv_1307_7581.strictMono_duffingImplicitCubic`,
  `Papers.arxiv_1307_7581.surjective_duffingImplicitCubic`,
  `Papers.arxiv_1307_7581.bijective_duffingImplicitCubic`,
  `Papers.arxiv_1307_7581.existsUnique_duffing_isImplicitStep`: exact algebraic elimination and
  $\epsilon$-independent existence and uniqueness of the nonlinear damped Duffing implicit step
  for all $\epsilon > 0$ and $0 \le \nu \le 1$.

## Source correspondence

- Appendix A, Eqs. `(A1)`–`(A2)` and `(A3)`–`(A4)` (lines 988–1036, `arXiv:1307.7581v2`):
  explicit Euler map, Jacobian scaling, and $O(\epsilon)$ stiffness threshold.
- Appendix A, Eqs. `(A5)`–`(A6)` (lines 1037–1060, `arXiv:1307.7581v2`):
  implicit Euler–Milstein scheme, contraction solvability, and unconditional stability.
- Section 3, Eqs. `(22)`–`(23)` (lines 520–523) and Appendix A (lines
  1061–1071, `arXiv:1307.7581v2`): stochastic damped Duffing oscillator $F(x, y) = y$,
  $G(x, y) = x - x^3 - y$.

## Formalization notes

- In Appendix A, Eqs. `(A5)` and `(A6)` (lines 1045 and 1048 of `arXiv:1307.7581v2`),
  the leading base-state term on the right-hand side of both updates is
  printed as $(\bm{x}_k, \bm{y}_k)$ rather than $\bm{x}_k$ in Eq. `(A5)` and
  $\bm{y}_k$ in Eq. `(A6)`. This is a typographical slip: matching the explicit Euler
  updates `(A3)`–`(A4)` and dimension compatibility
  ($\bm{x}_k \in \mathbb{R}^m$, $\bm{y}_k \in \mathbb{R}^n$), the formalization uses the
  intended componentwise base states $\bm{x}_k$ and $\bm{y}_k$.
-/

@[expose] public section

namespace Papers.arxiv_1307_7581

open Filter Topology

/-! ### Explicit Euler discretization and stiffness analysis -/

section ExplicitEulerAlgebra

variable {Ex Ey : Type*} [AddCommGroup Ex] [Module ℝ Ex] [AddCommGroup Ey] [Module ℝ Ey]

/-- One step of the explicit Euler discretization for the deterministic slow-fast system
$\dot{x} = F(x, y)$, $\epsilon \dot{y} = G(x, y)$ with uniform step size $\nu$. -/
noncomputable def explicitEulerStep (F : Ex × Ey → Ex) (G : Ex × Ey → Ey) (ε ν : ℝ)
    (z : Ex × Ey) : Ex × Ey :=
  (z.1 + ν • F z, z.2 + (ν / ε) • G z)

/-- Definitional unfolding of `explicitEulerStep`. -/
theorem explicitEulerStep_def (F : Ex × Ey → Ex) (G : Ex × Ey → Ey) (ε ν : ℝ) (z : Ex × Ey) :
    explicitEulerStep F G ε ν z = (z.1 + ν • F z, z.2 + (ν / ε) • G z) := rfl

@[simp, grind =]
theorem explicitEulerStep_fst (F : Ex × Ey → Ex) (G : Ex × Ey → Ey) (ε ν : ℝ) (z : Ex × Ey) :
    (explicitEulerStep F G ε ν z).1 = z.1 + ν • F z := rfl

@[simp, grind =]
theorem explicitEulerStep_snd (F : Ex × Ey → Ex) (G : Ex × Ey → Ey) (ε ν : ℝ) (z : Ex × Ey) :
    (explicitEulerStep F G ε ν z).2 = z.2 + (ν / ε) • G z := rfl

@[simp, grind =]
theorem explicitEulerStep_zero_step (F : Ex × Ey → Ex) (G : Ex × Ey → Ey) (ε : ℝ) (z : Ex × Ey) :
    explicitEulerStep F G ε 0 z = z := by
  ext <;> simp [explicitEulerStep_def]

/-- Iterating the explicit Euler step when the fast vector field is linear,
$G(x, y) = \lambda y$, multiplies the fast component by $(1 + (\nu / \epsilon) \lambda)^k$
after $k$ steps. -/
theorem explicitEulerStep_linear_fast_iterate (F : Ex × Ey → Ex) (ε ν lam : ℝ)
    (z : Ex × Ey) (k : ℕ) :
    ((explicitEulerStep F (fun w ↦ lam • w.2) ε ν)^[k] z).2 =
      (1 + (ν / ε) * lam) ^ k • z.2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', explicitEulerStep_snd, ih, pow_succ', mul_smul,
      add_smul, one_smul, smul_smul]

end ExplicitEulerAlgebra

section ExplicitEulerDerivative

variable {Ex Ey : Type*} [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]
  [NormedAddCommGroup Ey] [NormedSpace ℝ Ey]

/-- Exact Fréchet derivative of the explicit Euler map `explicitEulerStep` built from the
Fréchet derivatives `DF` and `DG` of the slow and fast vector fields. -/
noncomputable def explicitEulerFDeriv (DF : Ex × Ey →L[ℝ] Ex) (DG : Ex × Ey →L[ℝ] Ey)
    (ε ν : ℝ) : Ex × Ey →L[ℝ] Ex × Ey :=
  (ContinuousLinearMap.fst ℝ Ex Ey + ν • DF).prod
    (ContinuousLinearMap.snd ℝ Ex Ey + (ν / ε) • DG)

/-- Definitional unfolding of `explicitEulerFDeriv`. -/
theorem explicitEulerFDeriv_def (DF : Ex × Ey →L[ℝ] Ex) (DG : Ex × Ey →L[ℝ] Ey) (ε ν : ℝ) :
    explicitEulerFDeriv DF DG ε ν =
      (ContinuousLinearMap.fst ℝ Ex Ey + ν • DF).prod
        (ContinuousLinearMap.snd ℝ Ex Ey + (ν / ε) • DG) := rfl

@[simp, grind =]
theorem explicitEulerFDeriv_apply (DF : Ex × Ey →L[ℝ] Ex) (DG : Ex × Ey →L[ℝ] Ey)
    (ε ν : ℝ) (v : Ex × Ey) :
    explicitEulerFDeriv DF DG ε ν v = (v.1 + ν • DF v, v.2 + (ν / ε) • DG v) := rfl

/-- If `F` and `G` have Fréchet derivatives `DF` and `DG` at `z`, then `explicitEulerStep F G ε ν`
has exact Fréchet derivative `explicitEulerFDeriv DF DG ε ν` at `z`. -/
theorem hasFDerivAt_explicitEulerStep {F : Ex × Ey → Ex} {G : Ex × Ey → Ey}
    {DF : Ex × Ey →L[ℝ] Ex} {DG : Ex × Ey →L[ℝ] Ey} {z : Ex × Ey}
    (hF : HasFDerivAt F DF z) (hG : HasFDerivAt G DG z) (ε ν : ℝ) :
    HasFDerivAt (explicitEulerStep F G ε ν) (explicitEulerFDeriv DF DG ε ν) z := by
  have h1 : HasFDerivAt (fun w : Ex × Ey ↦ w.1 + ν • F w)
      (ContinuousLinearMap.fst ℝ Ex Ey + ν • DF) z :=
    hasFDerivAt_fst.add (hF.const_smul ν)
  have h2 : HasFDerivAt (fun w : Ex × Ey ↦ w.2 + (ν / ε) • G w)
      (ContinuousLinearMap.snd ℝ Ex Ey + (ν / ε) • DG) z :=
    hasFDerivAt_snd.add (hG.const_smul (ν / ε))
  exact h1.prodMk h2

/-- Formula for `fderiv ℝ (explicitEulerStep F G ε ν) z` when `F` and `G` are differentiable
at `z`. -/
theorem fderiv_explicitEulerStep {F : Ex × Ey → Ex} {G : Ex × Ey → Ey}
    {DF : Ex × Ey →L[ℝ] Ex} {DG : Ex × Ey →L[ℝ] Ey} {z : Ex × Ey}
    (hF : HasFDerivAt F DF z) (hG : HasFDerivAt G DG z) (ε ν : ℝ) :
    fderiv ℝ (explicitEulerStep F G ε ν) z = explicitEulerFDeriv DF DG ε ν :=
  (hasFDerivAt_explicitEulerStep hF hG ε ν).fderiv

end ExplicitEulerDerivative

section ExplicitEulerStiffness

/-- Exact linear stability threshold for the explicit Euler fast amplification factor: for
$\epsilon > 0$, $\nu > 0$, and $\lambda < 0$, the amplification factor satisfies
$|1 + (\nu / \epsilon)\lambda| < 1$ if and only if $\nu < 2\epsilon / (-\lambda)$. -/
theorem abs_explicitEuler_amp_lt_one_iff {ε ν lam : ℝ}
    (hε : 0 < ε) (hν : 0 < ν) (hlam : lam < 0) :
    |1 + (ν / ε) * lam| < 1 ↔ ν < 2 * ε / (-lam) := by
  have hpos : 0 < -lam := neg_pos.mpr hlam
  have hdiv : 0 < ν / ε := div_pos hν hε
  have hlt1 : 1 + (ν / ε) * lam < 1 := by
    have : (ν / ε) * lam < 0 := mul_neg_of_pos_of_neg hdiv hlam
    linarith
  rw [abs_lt, and_iff_left hlt1, lt_div_iff₀ hpos]
  constructor
  · intro h
    have hmul : (ν / ε) * (-lam) < 2 := by linarith
    have hmul' : ν * (-lam) / ε < 2 := by rwa [← div_mul_eq_mul_div]
    exact (div_lt_iff₀ hε).mp hmul'
  · intro h
    have hmul' : ν * (-lam) / ε < 2 := (div_lt_iff₀ hε).mpr h
    have hmul : (ν / ε) * (-lam) < 2 := by rwa [div_mul_eq_mul_div]
    linarith

/-- Exact linear instability threshold for the explicit Euler fast amplification factor: for
$\epsilon > 0$, $\nu > 0$, and $\lambda < 0$, we have $1 < |1 + (\nu / \epsilon)\lambda|$
if and only if $2\epsilon / (-\lambda) < \nu$. -/
theorem one_lt_abs_explicitEuler_amp_iff {ε ν lam : ℝ}
    (hε : 0 < ε) (hν : 0 < ν) (hlam : lam < 0) :
    1 < |1 + (ν / ε) * lam| ↔ 2 * ε / (-lam) < ν := by
  have hpos : 0 < -lam := neg_pos.mpr hlam
  have hdiv : 0 < ν / ε := div_pos hν hε
  have hlt1 : 1 + (ν / ε) * lam < 1 := by
    have : (ν / ε) * lam < 0 := mul_neg_of_pos_of_neg hdiv hlam
    linarith
  rw [lt_abs, or_iff_right (not_lt.mpr hlt1.le), div_lt_iff₀ hpos]
  constructor
  · intro h
    have hmul : 2 < (ν / ε) * (-lam) := by linarith
    have hmul' : 2 < ν * (-lam) / ε := by rwa [← div_mul_eq_mul_div]
    exact (lt_div_iff₀ hε).mp hmul'
  · intro h
    have hmul' : 2 < ν * (-lam) / ε := (lt_div_iff₀ hε).mpr h
    have hmul : 2 < (ν / ε) * (-lam) := by rwa [div_mul_eq_mul_div]
    linarith

/-- Specialization of the explicit Euler stability threshold to the damped Duffing fast mode
$\lambda = -1$: for $\epsilon > 0$ and $\nu > 0$, $|1 - \nu / \epsilon| < 1$ if and only if
$\nu < 2\epsilon$. -/
theorem abs_explicitEuler_amp_duffing_lt_one_iff {ε ν : ℝ} (hε : 0 < ε) (hν : 0 < ν) :
    |1 - ν / ε| < 1 ↔ ν < 2 * ε := by
  have h := abs_explicitEuler_amp_lt_one_iff hε hν (lam := -1) (by norm_num)
  simpa [sub_eq_add_neg] using h

/-- Below the stiffness threshold $\nu < 2\epsilon / (-\lambda)$, the explicit Euler fast
amplitudes $|1 + (\nu / \epsilon)\lambda|^k |y_0|$ decay geometrically to $0$. -/
theorem tendsto_explicitEuler_amp_decay {ε ν lam : ℝ} (y₀ : ℝ)
    (hε : 0 < ε) (hν : 0 < ν) (hlam : lam < 0) (hstab : ν < 2 * ε / (-lam)) :
    Tendsto (fun k : ℕ ↦ |1 + (ν / ε) * lam| ^ k * |y₀|) atTop (𝓝 0) := by
  have hlt : |1 + (ν / ε) * lam| < 1 :=
    (abs_explicitEuler_amp_lt_one_iff hε hν hlam).mpr hstab
  have hpow : Tendsto (fun k : ℕ ↦ |1 + (ν / ε) * lam| ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) hlt
  simpa using hpow.mul_const |y₀|

/-- Below the stiffness threshold $\nu < 2\epsilon / (-\lambda)$, the signed explicit Euler fast
iterates $(1 + (\nu / \epsilon)\lambda)^k y_0$ converge to $0$. -/
theorem tendsto_explicitEuler_linear_decay {ε ν lam : ℝ} (y₀ : ℝ)
    (hε : 0 < ε) (hν : 0 < ν) (hlam : lam < 0) (hstab : ν < 2 * ε / (-lam)) :
    Tendsto (fun k : ℕ ↦ (1 + (ν / ε) * lam) ^ k * y₀) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := tendsto_explicitEuler_amp_decay y₀ hε hν hlam hstab
  simpa [Real.norm_eq_abs, abs_mul, abs_pow] using h

/-- Above the stiffness threshold $\nu > 2\epsilon / (-\lambda)$, any nonzero initial fast state
$y_0 \ne 0$ exhibits geometric blow-up under explicit Euler iteration. -/
theorem tendsto_explicitEuler_amp_blowup {ε ν lam : ℝ} {y₀ : ℝ}
    (hε : 0 < ε) (hν : 0 < ν) (hlam : lam < 0)
    (hinstab : 2 * ε / (-lam) < ν) (hy₀ : y₀ ≠ 0) :
    Tendsto (fun k : ℕ ↦ |(1 + (ν / ε) * lam) ^ k * y₀|) atTop atTop := by
  have hgt : 1 < |1 + (ν / ε) * lam| :=
    (one_lt_abs_explicitEuler_amp_iff hε hν hlam).mpr hinstab
  have hpow : Tendsto (fun k : ℕ ↦ |1 + (ν / ε) * lam| ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hgt
  have hmul := hpow.atTop_mul_const (abs_pos.mpr hy₀)
  simpa [abs_mul, abs_pow] using hmul

end ExplicitEulerStiffness

/-! ### Implicit Euler–Milstein scheme, contraction solvability, and A-stability -/

section ImplicitSchemeAlgebra

variable {Ex Ey : Type*} [AddCommGroup Ex] [Module ℝ Ex] [AddCommGroup Ey] [Module ℝ Ey]

/-- Implicit Euler–Milstein step relation for the stochastic slow-fast system with slow noise
increment `W`, time step `ν`, and timescale ratio `ε`. -/
def IsImplicitStep (F : Ex × Ey → Ex) (G : Ex × Ey → Ey) (ε ν : ℝ)
    (W x_k : Ex) (y_k : Ey) (x_next : Ex) (y_next : Ey) : Prop :=
  x_next = x_k + ν • F (x_next, y_next) + Real.sqrt ν • W ∧
    y_next = y_k + (ν / ε) • G (x_next, y_next)

/-- Definitional unfolding of `IsImplicitStep`. -/
theorem isImplicitStep_def (F : Ex × Ey → Ex) (G : Ex × Ey → Ey) (ε ν : ℝ)
    (W x_k : Ex) (y_k : Ey) (x_next : Ex) (y_next : Ey) :
    IsImplicitStep F G ε ν W x_k y_k x_next y_next =
      (x_next = x_k + ν • F (x_next, y_next) + Real.sqrt ν • W ∧
        y_next = y_k + (ν / ε) • G (x_next, y_next)) := rfl

@[simp, grind =]
theorem isImplicitStep_iff (F : Ex × Ey → Ex) (G : Ex × Ey → Ey) (ε ν : ℝ)
    (W x_k : Ex) (y_k : Ey) (x_next : Ex) (y_next : Ey) :
    IsImplicitStep F G ε ν W x_k y_k x_next y_next ↔
      x_next = x_k + ν • F (x_next, y_next) + Real.sqrt ν • W ∧
        y_next = y_k + (ν / ε) • G (x_next, y_next) := Iff.rfl

/-- Fixed-point iteration map whose fixed points are the solutions of `IsImplicitStep`. -/
noncomputable def implicitStepMap (F : Ex × Ey → Ex) (G : Ex × Ey → Ey) (ε ν : ℝ)
    (W x_k : Ex) (y_k : Ey) (z : Ex × Ey) : Ex × Ey :=
  (x_k + ν • F z + Real.sqrt ν • W, y_k + (ν / ε) • G z)

/-- Definitional unfolding of `implicitStepMap`. -/
theorem implicitStepMap_def (F : Ex × Ey → Ex) (G : Ex × Ey → Ey) (ε ν : ℝ)
    (W x_k : Ex) (y_k : Ey) (z : Ex × Ey) :
    implicitStepMap F G ε ν W x_k y_k z =
      (x_k + ν • F z + Real.sqrt ν • W, y_k + (ν / ε) • G z) := rfl

@[simp, grind =]
theorem implicitStepMap_fst (F : Ex × Ey → Ex) (G : Ex × Ey → Ey) (ε ν : ℝ)
    (W x_k : Ex) (y_k : Ey) (z : Ex × Ey) :
    (implicitStepMap F G ε ν W x_k y_k z).1 = x_k + ν • F z + Real.sqrt ν • W := rfl

@[simp, grind =]
theorem implicitStepMap_snd (F : Ex × Ey → Ex) (G : Ex × Ey → Ey) (ε ν : ℝ)
    (W x_k : Ex) (y_k : Ey) (z : Ex × Ey) :
    (implicitStepMap F G ε ν W x_k y_k z).2 = y_k + (ν / ε) • G z := rfl

/-- A pair `z` satisfies `IsImplicitStep` if and only if it is a fixed point of
`implicitStepMap`. -/
theorem isImplicitStep_iff_isFixedPt (F : Ex × Ey → Ex) (G : Ex × Ey → Ey) (ε ν : ℝ)
    (W x_k : Ex) (y_k : Ey) (z : Ex × Ey) :
    IsImplicitStep F G ε ν W x_k y_k z.1 z.2 ↔
      Function.IsFixedPt (implicitStepMap F G ε ν W x_k y_k) z := by
  rw [isImplicitStep_iff, Function.IsFixedPt, Prod.ext_iff, implicitStepMap_fst,
    implicitStepMap_snd, eq_comm (a := z.1), eq_comm (a := z.2)]

end ImplicitSchemeAlgebra

section ImplicitBanachContraction

variable {Ex Ey : Type*} [NormedAddCommGroup Ex] [NormedSpace ℝ Ex]
  [NormedAddCommGroup Ey] [NormedSpace ℝ Ey]

/-- Under global Lipschitz bounds `L_F` on `F` and `L_G` on `G`, if $\epsilon > 0$, $\nu \ge 0$,
and $\max(\nu L_F, (\nu / \epsilon) L_G) < 1$, then `implicitStepMap` is a strict contraction
with contraction factor $\max(\nu L_F, (\nu / \epsilon) L_G)$ in the product norm. -/
theorem contractingWith_implicitStepMap {F : Ex × Ey → Ex} {G : Ex × Ey → Ey}
    {L_F L_G : NNReal} (hF : LipschitzWith L_F F) (hG : LipschitzWith L_G G)
    {ε ν : ℝ} (hε : 0 < ε) (hν : 0 ≤ ν)
    (hK : max (ν * (L_F : ℝ)) ((ν / ε) * (L_G : ℝ)) < 1)
    (W x_k : Ex) (y_k : Ey) :
    ContractingWith
      ⟨max (ν * (L_F : ℝ)) ((ν / ε) * (L_G : ℝ)),
        le_max_of_le_left (mul_nonneg hν L_F.coe_nonneg)⟩
      (implicitStepMap F G ε ν W x_k y_k) := by
  set K : NNReal :=
    ⟨max (ν * (L_F : ℝ)) ((ν / ε) * (L_G : ℝ)),
      le_max_of_le_left (mul_nonneg hν L_F.coe_nonneg)⟩
  refine ⟨by exact_mod_cast hK, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
  have h1 : dist (implicitStepMap F G ε ν W x_k y_k z₁).1
      (implicitStepMap F G ε ν W x_k y_k z₂).1 ≤ (K : ℝ) * dist z₁ z₂ := by
    rw [implicitStepMap_fst, implicitStepMap_fst, dist_add_right, dist_add_left,
      dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hν]
    calc
      ν * ‖F z₁ - F z₂‖ = ν * dist (F z₁) (F z₂) := by rw [dist_eq_norm]
      _ ≤ ν * ((L_F : ℝ) * dist z₁ z₂) := mul_le_mul_of_nonneg_left (hF.dist_le_mul z₁ z₂) hν
      _ = (ν * (L_F : ℝ)) * dist z₁ z₂ := (mul_assoc _ _ _).symm
      _ ≤ (K : ℝ) * dist z₁ z₂ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
  have h2 : dist (implicitStepMap F G ε ν W x_k y_k z₁).2
      (implicitStepMap F G ε ν W x_k y_k z₂).2 ≤ (K : ℝ) * dist z₁ z₂ := by
    have hdiv : 0 ≤ ν / ε := div_nonneg hν hε.le
    rw [implicitStepMap_snd, implicitStepMap_snd, dist_add_left,
      dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hdiv]
    calc
      (ν / ε) * ‖G z₁ - G z₂‖ = (ν / ε) * dist (G z₁) (G z₂) := by rw [dist_eq_norm]
      _ ≤ (ν / ε) * ((L_G : ℝ) * dist z₁ z₂) :=
        mul_le_mul_of_nonneg_left (hG.dist_le_mul z₁ z₂) hdiv
      _ = ((ν / ε) * (L_G : ℝ)) * dist z₁ z₂ := (mul_assoc _ _ _).symm
      _ ≤ (K : ℝ) * dist z₁ z₂ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
  rw [Prod.dist_eq]
  exact max_le h1 h2

variable [CompleteSpace Ex] [CompleteSpace Ey]

/-- Banach contraction existence and uniqueness for the implicit Euler–Milstein step: on complete
normed spaces `Ex` and `Ey`, if `F` is `L_F`-Lipschitz, `G` is `L_G`-Lipschitz, $\epsilon > 0$,
$\nu \ge 0$, and $\max(\nu L_F, (\nu / \epsilon) L_G) < 1$, then there exists a unique
`(x_next, y_next)` satisfying `IsImplicitStep`. -/
theorem existsUnique_isImplicitStep_of_lipschitz {F : Ex × Ey → Ex} {G : Ex × Ey → Ey}
    {L_F L_G : NNReal} (hF : LipschitzWith L_F F) (hG : LipschitzWith L_G G)
    {ε ν : ℝ} (hε : 0 < ε) (hν : 0 ≤ ν)
    (hK : max (ν * (L_F : ℝ)) ((ν / ε) * (L_G : ℝ)) < 1)
    (W x_k : Ex) (y_k : Ey) :
    ∃! z : Ex × Ey, IsImplicitStep F G ε ν W x_k y_k z.1 z.2 := by
  have hcontr := contractingWith_implicitStepMap hF hG hε hν hK W x_k y_k
  refine ⟨hcontr.fixedPoint _,
    (isImplicitStep_iff_isFixedPt F G ε ν W x_k y_k _).mpr hcontr.fixedPoint_isFixedPt, ?_⟩
  intro z hz
  exact hcontr.fixedPoint_unique ((isImplicitStep_iff_isFixedPt F G ε ν W x_k y_k z).mp hz)

/-- Geometric convergence of Picard iteration to the unique solution of `IsImplicitStep` under
the Banach contraction condition $\max(\nu L_F, (\nu / \epsilon) L_G) < 1$. -/
theorem picard_converges_isImplicitStep_of_lipschitz {F : Ex × Ey → Ex} {G : Ex × Ey → Ey}
    {L_F L_G : NNReal} (hF : LipschitzWith L_F F) (hG : LipschitzWith L_G G)
    {ε ν : ℝ} (hε : 0 < ε) (hν : 0 ≤ ν)
    (hK : max (ν * (L_F : ℝ)) ((ν / ε) * (L_G : ℝ)) < 1)
    (W x_k : Ex) (y_k : Ey) {z_star : Ex × Ey}
    (hz : IsImplicitStep F G ε ν W x_k y_k z_star.1 z_star.2) (z₀ : Ex × Ey) :
    Tendsto (fun n : ℕ ↦ (implicitStepMap F G ε ν W x_k y_k)^[n] z₀) atTop (𝓝 z_star) ∧
      ∀ n : ℕ, dist ((implicitStepMap F G ε ν W x_k y_k)^[n] z₀) z_star ≤
        (max (ν * (L_F : ℝ)) ((ν / ε) * (L_G : ℝ))) ^ n * dist z₀ z_star := by
  have hcontr := contractingWith_implicitStepMap hF hG hε hν hK W x_k y_k
  have hfix : Function.IsFixedPt (implicitStepMap F G ε ν W x_k y_k) z_star :=
    (isImplicitStep_iff_isFixedPt F G ε ν W x_k y_k z_star).mp hz
  have hEq : z_star = hcontr.fixedPoint _ := hcontr.fixedPoint_unique hfix
  refine ⟨?_, ?_⟩
  · rw [hEq]
    exact hcontr.tendsto_iterate_fixedPoint z₀
  · intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ, mul_assoc]
      calc
        dist (implicitStepMap F G ε ν W x_k y_k ((implicitStepMap F G ε ν W x_k y_k)^[n] z₀))
            z_star
          = dist (implicitStepMap F G ε ν W x_k y_k ((implicitStepMap F G ε ν W x_k y_k)^[n] z₀))
              (implicitStepMap F G ε ν W x_k y_k z_star) := by rw [hfix.eq]
        _ ≤ max (ν * (L_F : ℝ)) ((ν / ε) * (L_G : ℝ)) *
              dist ((implicitStepMap F G ε ν W x_k y_k)^[n] z₀) z_star :=
          hcontr.dist_le_mul _ _
        _ ≤ max (ν * (L_F : ℝ)) ((ν / ε) * (L_G : ℝ)) *
              ((max (ν * (L_F : ℝ)) ((ν / ε) * (L_G : ℝ))) ^ n * dist z₀ z_star) := by
          gcongr
        _ = (max (ν * (L_F : ℝ)) ((ν / ε) * (L_G : ℝ))) ^ n *
              (max (ν * (L_F : ℝ)) ((ν / ε) * (L_G : ℝ)) * dist z₀ z_star) := by ring

end ImplicitBanachContraction

section ImplicitAStability

/-- For any $\epsilon > 0$, $\nu > 0$, and $\lambda < 0$, the implicit fast denominator
$1 - (\nu / \epsilon)\lambda$ strictly exceeds $1$. -/
theorem one_lt_implicitFast_denom {ε ν lam : ℝ}
    (hε : 0 < ε) (hν : 0 < ν) (hlam : lam < 0) :
    1 < 1 - (ν / ε) * lam := by
  have hneg : (ν / ε) * lam < 0 := mul_neg_of_pos_of_neg (div_pos hν hε) hlam
  linarith

/-- Exact algebraic resolution of the scalar implicit linear fast equation
$y_{\mathrm{next}} = y_k + (\nu / \epsilon) \lambda y_{\mathrm{next}}$ for any $\epsilon > 0$,
$\nu > 0$, and $\lambda < 0$. -/
theorem implicitFast_step_iff {ε ν lam : ℝ} (y_k y_next : ℝ)
    (hε : 0 < ε) (hν : 0 < ν) (hlam : lam < 0) :
    y_next = y_k + (ν / ε) * lam * y_next ↔ y_next = (1 - (ν / ε) * lam)⁻¹ * y_k := by
  have hden : 1 - (ν / ε) * lam ≠ 0 :=
    (zero_lt_one.trans (one_lt_implicitFast_denom hε hν hlam)).ne'
  constructor
  · intro h
    have hmul : (1 - (ν / ε) * lam) * y_next = y_k := by linarith
    calc
      y_next = (1 - (ν / ε) * lam)⁻¹ * ((1 - (ν / ε) * lam) * y_next) := by
        rw [inv_mul_cancel_left₀ hden]
      _ = (1 - (ν / ε) * lam)⁻¹ * y_k := by rw [hmul]
  · intro h
    have hmul : (1 - (ν / ε) * lam) * y_next = y_k := by
      rw [h, mul_inv_cancel_left₀ hden]
    linarith

/-- Unconditional A-stability of the implicit linear fast step: for all $\epsilon > 0$,
all $\nu > 0$, and all $\lambda < 0$, the implicit amplification factor satisfies
$|(1 - (\nu / \epsilon)\lambda)^{-1}| < 1$ with no step-size restriction on $\nu$. -/
theorem abs_implicitFast_amp_lt_one {ε ν lam : ℝ}
    (hε : 0 < ε) (hν : 0 < ν) (hlam : lam < 0) :
    |(1 - (ν / ε) * lam)⁻¹| < 1 := by
  have hgt : 1 < 1 - (ν / ε) * lam := one_lt_implicitFast_denom hε hν hlam
  have hpos : 0 < (1 - (ν / ε) * lam)⁻¹ := inv_pos.mpr (zero_lt_one.trans hgt)
  rw [abs_of_pos hpos]
  exact inv_lt_one_of_one_lt₀ hgt

/-- Unconditional geometric decay of the implicit linear fast amplitudes for all $\epsilon > 0$,
$\nu > 0$, and $\lambda < 0$. -/
theorem tendsto_implicitFast_decay {ε ν lam : ℝ} (y₀ : ℝ)
    (hε : 0 < ε) (hν : 0 < ν) (hlam : lam < 0) :
    Tendsto (fun k : ℕ ↦ |(1 - (ν / ε) * lam)⁻¹| ^ k * |y₀|) atTop (𝓝 0) := by
  have hpow : Tendsto (fun k : ℕ ↦ |(1 - (ν / ε) * lam)⁻¹| ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) (abs_implicitFast_amp_lt_one hε hν hlam)
  simpa using hpow.mul_const |y₀|

/-- Unconditional geometric convergence to $0$ of the signed implicit linear fast iterates for
all $\epsilon > 0$, $\nu > 0$, and $\lambda < 0$. -/
theorem tendsto_implicitFast_iterate_zero {ε ν lam : ℝ} (y₀ : ℝ)
    (hε : 0 < ε) (hν : 0 < ν) (hlam : lam < 0) :
    Tendsto (fun k : ℕ ↦ (1 - (ν / ε) * lam)⁻¹ ^ k * y₀) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := tendsto_implicitFast_decay y₀ hε hν hlam
  simpa [Real.norm_eq_abs, abs_mul, abs_pow] using h

/-- Specialization of unconditional A-stability to the damped Duffing fast damping
$\lambda = -1$: $|(1 + \nu / \epsilon)^{-1}| < 1$ for every $\epsilon > 0$ and $\nu > 0$. -/
theorem abs_implicitFast_duffing_amp_lt_one {ε ν : ℝ} (hε : 0 < ε) (hν : 0 < ν) :
    |(1 + ν / ε)⁻¹| < 1 := by
  have h := abs_implicitFast_amp_lt_one hε hν (lam := -1) (by norm_num)
  simpa [sub_neg_eq_add] using h

end ImplicitAStability

/-! ### Exact $\epsilon$-independent implicit well-posedness for the damped Duffing oscillator -/

section DuffingImplicitStep

/-- Slow drift $F(x, y) = y$ of the damped Duffing oscillator. -/
def duffingSlowF (z : ℝ × ℝ) : ℝ := z.2

/-- Fast drift $G(x, y) = x - x^3 - y$ of the damped Duffing oscillator. -/
def duffingFastG (z : ℝ × ℝ) : ℝ := z.1 - z.1 ^ 3 - z.2

/-- Reduced scalar cubic $u \mapsto \nu^2 u^3 + (\epsilon + \nu - \nu^2) u$ obtained by
eliminating $y_{\mathrm{next}}$ from the implicit Euler–Milstein step for the damped Duffing
oscillator. -/
def duffingImplicitCubic (ε ν u : ℝ) : ℝ :=
  ν ^ 2 * u ^ 3 + (ε + ν - ν ^ 2) * u

/-- Definitional unfolding of `duffingSlowF`. -/
theorem duffingSlowF_def (z : ℝ × ℝ) : duffingSlowF z = z.2 := rfl

@[simp, grind =]
theorem duffingSlowF_apply (x y : ℝ) : duffingSlowF (x, y) = y := rfl

/-- Definitional unfolding of `duffingFastG`. -/
theorem duffingFastG_def (z : ℝ × ℝ) : duffingFastG z = z.1 - z.1 ^ 3 - z.2 := rfl

@[simp, grind =]
theorem duffingFastG_apply (x y : ℝ) : duffingFastG (x, y) = x - x ^ 3 - y := rfl

/-- Definitional unfolding of `duffingImplicitCubic`. -/
theorem duffingImplicitCubic_def (ε ν u : ℝ) :
    duffingImplicitCubic ε ν u = ν ^ 2 * u ^ 3 + (ε + ν - ν ^ 2) * u := rfl

/-- Exact algebraic elimination of the fast variable $y_{\mathrm{next}}$ in the implicit
Euler–Milstein step for the damped Duffing oscillator: for any $\epsilon > 0$ and $\nu \ge 0$,
the two-dimensional implicit system is equivalent to a scalar cubic equation for
$x_{\mathrm{next}}$ together with the explicit formula
$y_{\mathrm{next}} = (\epsilon y_k + \nu (x_{\mathrm{next}} - x_{\mathrm{next}}^3))
  / (\epsilon + \nu)$. -/
theorem duffing_isImplicitStep_iff {ε ν : ℝ} (hε : 0 < ε) (hν : 0 ≤ ν)
    (W x_k y_k x_next y_next : ℝ) :
    IsImplicitStep duffingSlowF duffingFastG ε ν W x_k y_k x_next y_next ↔
      duffingImplicitCubic ε ν x_next =
          (ε + ν) * (x_k + Real.sqrt ν * W) + ε * ν * y_k ∧
        y_next = (ε * y_k + ν * (x_next - x_next ^ 3)) / (ε + ν) := by
  have hε0 : ε ≠ 0 := hε.ne'
  have hsum : ε + ν ≠ 0 := (add_pos_of_pos_of_nonneg hε hν).ne'
  rw [isImplicitStep_iff, duffingImplicitCubic_def]
  simp only [duffingSlowF_apply, duffingFastG_apply, smul_eq_mul]
  constructor
  · rintro ⟨hx, hy⟩
    have hy_mul : (ε + ν) * y_next = ε * y_k + ν * (x_next - x_next ^ 3) := by
      have h1 : ε * y_next = ε * (y_k + ν / ε * (x_next - x_next ^ 3 - y_next)) :=
        congrArg (ε * ·) hy
      have h2 : ε * (ν / ε * (x_next - x_next ^ 3 - y_next)) =
          ν * (x_next - x_next ^ 3 - y_next) := by
        field_simp [hε0]
      linarith
    have hy_eq : y_next = (ε * y_k + ν * (x_next - x_next ^ 3)) / (ε + ν) :=
      eq_div_of_mul_eq hsum (by linarith)
    refine ⟨?_, hy_eq⟩
    have hx_mul : (ε + ν) * x_next = (ε + ν) * (x_k + ν * y_next + Real.sqrt ν * W) :=
      congrArg ((ε + ν) * ·) hx
    have hny : (ε + ν) * (ν * y_next) = ν * (ε * y_k + ν * (x_next - x_next ^ 3)) := by
      calc
        (ε + ν) * (ν * y_next) = ν * ((ε + ν) * y_next) := by ring
        _ = ν * (ε * y_k + ν * (x_next - x_next ^ 3)) := by rw [hy_mul]
    nlinarith
  · rintro ⟨hcubic, hy_eq⟩
    have hy_mul : (ε + ν) * y_next = ε * y_k + ν * (x_next - x_next ^ 3) := by
      rw [hy_eq, mul_div_cancel₀ _ hsum]
    constructor
    · apply mul_left_cancel₀ hsum
      have hny : (ε + ν) * (ν * y_next) = ν * (ε * y_k + ν * (x_next - x_next ^ 3)) := by
        calc
          (ε + ν) * (ν * y_next) = ν * ((ε + ν) * y_next) := by ring
          _ = ν * (ε * y_k + ν * (x_next - x_next ^ 3)) := by rw [hy_mul]
      nlinarith
    · apply mul_left_cancel₀ hε0
      have h2 : ε * (ν / ε * (x_next - x_next ^ 3 - y_next)) =
          ν * (x_next - x_next ^ 3 - y_next) := by
        field_simp [hε0]
      linarith

/-- For every $\epsilon > 0$ and $0 \le \nu \le 1$, the reduced Duffing implicit cubic
$u \mapsto \nu^2 u^3 + (\epsilon + \nu - \nu^2) u$ is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_duffingImplicitCubic {ε ν : ℝ}
    (hε : 0 < ε) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) :
    StrictMono (duffingImplicitCubic ε ν) := by
  intro u v huv
  rw [duffingImplicitCubic_def, duffingImplicitCubic_def]
  have hc : 0 < ε + ν - ν ^ 2 := by nlinarith
  have hdiff :
      ν ^ 2 * v ^ 3 + (ε + ν - ν ^ 2) * v - (ν ^ 2 * u ^ 3 + (ε + ν - ν ^ 2) * u) =
        (v - u) * (ν ^ 2 * ((v + u / 2) ^ 2 + 3 / 4 * u ^ 2) + (ε + ν - ν ^ 2)) := by
    ring
  have hquad : 0 ≤ (v + u / 2) ^ 2 + 3 / 4 * u ^ 2 := by positivity
  have hfac : 0 < ν ^ 2 * ((v + u / 2) ^ 2 + 3 / 4 * u ^ 2) + (ε + ν - ν ^ 2) := by
    nlinarith [sq_nonneg ν]
  have hpos : 0 < (v - u) * (ν ^ 2 * ((v + u / 2) ^ 2 + 3 / 4 * u ^ 2) + (ε + ν - ν ^ 2)) :=
    mul_pos (sub_pos.mpr huv) hfac
  linarith

/-- The reduced Duffing implicit cubic is continuous on $\mathbb{R}$ for any parameters
$\epsilon, \nu \in \mathbb{R}$. -/
theorem continuous_duffingImplicitCubic (ε ν : ℝ) :
    Continuous (duffingImplicitCubic ε ν) := by
  have h : duffingImplicitCubic ε ν =
      fun u : ℝ ↦ ν ^ 2 * u ^ 3 + (ε + ν - ν ^ 2) * u := by
    funext u
    exact duffingImplicitCubic_def ε ν u
  rw [h]
  fun_prop

/-- For every $\epsilon > 0$ and $0 \le \nu \le 1$, the reduced Duffing implicit cubic is
surjective onto $\mathbb{R}$. -/
theorem surjective_duffingImplicitCubic {ε ν : ℝ}
    (hε : 0 < ε) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) :
    Function.Surjective (duffingImplicitCubic ε ν) := by
  intro y
  have hc : 0 < ε + ν - ν ^ 2 := by nlinarith
  set R : ℝ := |y| / (ε + ν - ν ^ 2) + 1
  have hR : 0 < R := by positivity
  have hcont : Continuous (duffingImplicitCubic ε ν) := continuous_duffingImplicitCubic ε ν
  have hneg : duffingImplicitCubic ε ν (-R) ≤ y := by
    rw [duffingImplicitCubic_def]
    have hcub : 0 ≤ ν ^ 2 * R ^ 3 := by positivity
    have hcR : (ε + ν - ν ^ 2) * R = |y| + (ε + ν - ν ^ 2) := by
      dsimp only [R]
      field_simp [hc.ne']
    have hle : -|y| ≤ y := neg_abs_le y
    have hsign : ν ^ 2 * (-R) ^ 3 + (ε + ν - ν ^ 2) * (-R) =
        -(ν ^ 2 * R ^ 3) - (ε + ν - ν ^ 2) * R := by ring
    linarith
  have hpos : y ≤ duffingImplicitCubic ε ν R := by
    rw [duffingImplicitCubic_def]
    have hcub : 0 ≤ ν ^ 2 * R ^ 3 := by positivity
    have hcR : (ε + ν - ν ^ 2) * R = |y| + (ε + ν - ν ^ 2) := by
      dsimp only [R]
      field_simp [hc.ne']
    have hle : y ≤ |y| := le_abs_self y
    linarith
  have hmem : y ∈ Set.Icc (duffingImplicitCubic ε ν (-R)) (duffingImplicitCubic ε ν R) :=
    ⟨hneg, hpos⟩
  rcases intermediate_value_Icc (by linarith : -R ≤ R) hcont.continuousOn hmem with
    ⟨u, -, hu⟩
  exact ⟨u, hu⟩

/-- For every $\epsilon > 0$ and $0 \le \nu \le 1$, the reduced Duffing implicit cubic is
bijective on $\mathbb{R}$. -/
theorem bijective_duffingImplicitCubic {ε ν : ℝ}
    (hε : 0 < ε) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) :
    Function.Bijective (duffingImplicitCubic ε ν) :=
  ⟨(strictMono_duffingImplicitCubic hε hν₀ hν₁).injective,
    surjective_duffingImplicitCubic hε hν₀ hν₁⟩

/-- Exact $\epsilon$-independent well-posedness of the nonlinear implicit Euler–Milstein step
for the damped Duffing oscillator: for any $\epsilon > 0$ and any step size $0 \le \nu \le 1$
(in particular for any $0 < \nu \le 1$ completely independent of how small $\epsilon$ is), and
for every $(x_k, y_k, W) \in \mathbb{R}^3$, there exists a unique $(x_{\mathrm{next}},
y_{\mathrm{next}}) \in \mathbb{R} \times \mathbb{R}$ satisfying `IsImplicitStep`. -/
theorem existsUnique_duffing_isImplicitStep {ε ν : ℝ}
    (hε : 0 < ε) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (W x_k y_k : ℝ) :
    ∃! z : ℝ × ℝ, IsImplicitStep duffingSlowF duffingFastG ε ν W x_k y_k z.1 z.2 := by
  have hbij := bijective_duffingImplicitCubic hε hν₀ hν₁
  rcases hbij.existsUnique ((ε + ν) * (x_k + Real.sqrt ν * W) + ε * ν * y_k) with
    ⟨x_next, hx_eq, hx_uniq⟩
  refine ⟨(x_next, (ε * y_k + ν * (x_next - x_next ^ 3)) / (ε + ν)), ?_, ?_⟩
  · exact (duffing_isImplicitStep_iff hε hν₀ W x_k y_k _ _).mpr ⟨hx_eq, rfl⟩
  · rintro ⟨x', y'⟩ h'
    rcases (duffing_isImplicitStep_iff hε hν₀ W x_k y_k x' y').mp h' with ⟨hx', hy'⟩
    have hxeq : x' = x_next := hx_uniq x' hx'
    subst hxeq
    exact Prod.ext rfl hy'

end DuffingImplicitStep

end Papers.arxiv_1307_7581
