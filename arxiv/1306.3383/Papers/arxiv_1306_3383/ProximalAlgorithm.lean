module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: He Chen, Yonghui Li, Raymond H. Y. Louie,
   Branka Vucetic, "Autonomous Demand Side Management Based on Energy Consumption Scheduling and
   Instantaneous Load Billing: An Aggregative Game Approach", arXiv:1306.3383 (v1),
   https://arxiv.org/abs/1306.3383, DOI: https://doi.org/10.1109/TSG.2014.2311122. Original
   paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.StepSize
public import Papers.arxiv_1306_3383.Defs
public import Papers.arxiv_1306_3383.NashEquilibrium

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Distributed Iterative Proximal-Point Algorithm with a Central Unit

This module formalizes Section IV and Appendix C of Chen, Li, Louie, and Vucetic
(`arXiv:1306.3383v1`), developing the single-timescale distributed iterative proximal-point
algorithm with a central unit and proving its convergence to the Nash equilibrium (variational
inequality solution) of the demand side management aggregative game:

1. **Feasible set convexity, compactness, and diameter bounds**
   (`convex_individualFeasibleSet`, `isComplete_individualFeasibleSet`,
   `isCompact_individualFeasibleSet`, `convex_jointFeasibleSet`, `isComplete_jointFeasibleSet`,
   `isCompact_jointFeasibleSet`, `exists_norm_sub_le_of_mem_jointFeasibleSet`): convexity,
   completeness, compactness, and uniform diameter bounds of individual feasible sets
   $\mathcal{Q}_n$ and the product feasible set $\mathcal{Q} = \prod_{n=1}^N \mathcal{Q}_n$.
2. **Individual and joint Euclidean projections** (`individualProj`, `jointProj`,
   `jointProj_apply`): Hilbert metric projections onto $\mathcal{Q}_n$ and $\mathcal{Q}$,
   together with block-coordinate decomposition showing that joint projection onto
   $\mathcal{Q}$ splits into independent per-consumer projections onto $\mathcal{Q}_n$.
3. **Distributed iterative proximal-point algorithm** (`proximalStep`, `proximalIter`,
   `proximalStep_eq_jointProj`, `proximalIter_mem_jointFeasibleSet`): single-timescale
   inertial proximal update
   $$\mathbf{q}_n(t+1) = \bigl[\mathbf{q}_n(t) - \gamma(t)\bigl(
     \mathbf{F}_n(\mathbf{q}_n(t), \mathbf{q}_\Sigma(t)) +
     \theta(\mathbf{q}_n(t) - \mathbf{q}_n(t-1))\bigr)\bigr]_{\mathcal{Q}_n},$$
   equivalence to global projected inertial updates on $\mathcal{Q}$, and feasibility invariance.
4. **Lipschitz continuity and convergence analysis** (`lipschitzOnWith_gamePseudogradient`,
   `exists_norm_gamePseudogradient_le`, `tendsto_proximalIter_of_stronglyMonotone`,
   `tendsto_proximalIter`): coordinatewise and joint Lipschitz continuity of the pseudogradient
   operator $\mathbf{F}$ on $\mathcal{Q}$, boundedness of $\mathbf{F}$ on $\mathcal{Q}$, and
   convergence $\mathbf{q}(t) \to \mathbf{q}^*$ under strong monotonicity and Robbins–Monro
   step sizes $\sum_{t=0}^\infty \gamma(t) = \infty$, $\sum_{t=0}^\infty \gamma(t)^2 < \infty$.

## Main declarations

- `Papers.arxiv_1306_3383.individualProj`, `Papers.arxiv_1306_3383.jointProj`,
  `Papers.arxiv_1306_3383.jointProj_apply`: Euclidean metric projections onto individual and
  joint feasible energy consumption sets and their block-coordinate decomposition.
- `Papers.arxiv_1306_3383.proximalStep`, `Papers.arxiv_1306_3383.proximalStep_eq_jointProj`,
  `Papers.arxiv_1306_3383.proximalIter`,
  `Papers.arxiv_1306_3383.proximalIter_mem_jointFeasibleSet`: distributed iterative
  proximal-point algorithm step, trajectory, joint-projection identity, and feasibility invariance.
- `Papers.arxiv_1306_3383.lipschitzOnWith_gamePseudogradient`,
  `Papers.arxiv_1306_3383.exists_norm_gamePseudogradient_le`: Lipschitz continuity and uniform
  norm boundedness of `gamePseudogradient` on `jointFeasibleSet`.
- `Papers.arxiv_1306_3383.tendsto_proximalIter_of_stronglyMonotone`,
  `Papers.arxiv_1306_3383.tendsto_proximalIter`: convergence of the proximal-point algorithm to
  the variational inequality solution (Nash equilibrium) under strong monotonicity and
  Robbins–Monro step sizes.

## Source correspondence

Anchored to `algorithm_1.tex` and
`appendix_C.tex`:

- `algorithm_1.tex`: `individualProj`, `jointProj`, `jointProj_apply`,
  `proximalStep`, `proximalStep_eq_jointProj`, `proximalIter`,
  `proximalIter_mem_jointFeasibleSet`.
- `algorithm_1.tex` and
  `appendix_C.tex` (`\label{appen:proof of prop2}`, `\label{eq:lc_condition_1}`–
  `\label{eq:lc_condition_5}`): `isCompact_individualFeasibleSet`, `isCompact_jointFeasibleSet`,
  `exists_norm_sub_le_of_mem_jointFeasibleSet`, `lipschitzOnWith_gamePseudogradient`,
  `exists_norm_gamePseudogradient_le`, `tendsto_proximalIter_of_stronglyMonotone`,
  `tendsto_proximalIter`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_1306_3383

noncomputable section

section FeasibleSetGeometry

variable {N H : ℕ}

/-- Every coordinate feasible set `individualFeasibleSet cfg n` is nonempty whenever
`jointFeasibleSet cfg` is nonempty. -/
theorem nonempty_individualFeasibleSet_of_joint {cfg : DsmConfig N H}
    (hne : (jointFeasibleSet cfg).Nonempty) (n : Fin N) :
    (individualFeasibleSet cfg n).Nonempty :=
  ⟨hne.some n, mem_jointFeasibleSet_iff.mp hne.some_mem n⟩

/-- Each individual feasible set $\mathcal{Q}_n$ is convex over `ℝ`. -/
theorem convex_individualFeasibleSet (cfg : DsmConfig N H) (n : Fin N) :
    Convex ℝ (individualFeasibleSet cfg n) := by
  intro x hx y hy a b ha hb hab
  rw [mem_individualFeasibleSet_iff] at hx hy ⊢
  refine ⟨?_, fun h ↦ ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.1, hy.1]
    calc a * cfg.totalEnergy n + b * cfg.totalEnergy n
        = (a + b) * cfg.totalEnergy n := by ring
      _ = cfg.totalEnergy n := by rw [hab, one_mul]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_⟩
    · calc cfg.qMin n h = (a + b) * cfg.qMin n h := by rw [hab, one_mul]
        _ = a * cfg.qMin n h + b * cfg.qMin n h := by ring
        _ ≤ a * x h + b * y h := by
            gcongr
            · exact (hx.2 h).1
            · exact (hy.2 h).1
    · calc a * x h + b * y h
          ≤ a * cfg.qMax n h + b * cfg.qMax n h := by
            gcongr
            · exact (hx.2 h).2
            · exact (hy.2 h).2
        _ = (a + b) * cfg.qMax n h := by ring
        _ = cfg.qMax n h := by rw [hab, one_mul]

/-- Each individual feasible set $\mathcal{Q}_n$ is closed in `Profile H`. -/
theorem isClosed_individualFeasibleSet (cfg : DsmConfig N H) (n : Fin N) :
    IsClosed (individualFeasibleSet cfg n) := by
  have heq : individualFeasibleSet cfg n =
      {qn : Profile H | (∑ h, qn h) = cfg.totalEnergy n} ∩
        ⋂ h : Fin H, {qn : Profile H | qn h ∈ Set.Icc (cfg.qMin n h) (cfg.qMax n h)} := by
    ext qn
    simp [mem_individualFeasibleSet_iff]
  rw [heq]
  refine IsClosed.inter ?_
    (isClosed_iInter fun h ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ h))
  have hcont : Continuous (fun qn : Profile H ↦ ∑ h, qn h) := by
    have hcoord : ∀ h : Fin H, Continuous (fun qn : Profile H ↦ qn h) :=
      fun h ↦ PiLp.continuous_apply 2 _ h
    fun_prop
  exact isClosed_eq hcont continuous_const

/-- Each individual feasible set $\mathcal{Q}_n$ is complete in `Profile H`. -/
theorem isComplete_individualFeasibleSet (cfg : DsmConfig N H) (n : Fin N) :
    IsComplete (individualFeasibleSet cfg n) :=
  (isClosed_individualFeasibleSet cfg n).isComplete

/-- Each individual feasible set $\mathcal{Q}_n$ is compact in `Profile H`. -/
theorem isCompact_individualFeasibleSet (cfg : DsmConfig N H) (n : Fin N) :
    IsCompact (individualFeasibleSet cfg n) := by
  let box : Set (Profile H) :=
    WithLp.toLp 2 '' Set.pi Set.univ fun h : Fin H ↦ Set.Icc (cfg.qMin n h) (cfg.qMax n h)
  have hbox : IsCompact box :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  refine hbox.of_isClosed_subset (isClosed_individualFeasibleSet cfg n) fun qn hqn ↦ ?_
  refine ⟨WithLp.ofLp qn, fun h _ ↦ (mem_individualFeasibleSet_iff.mp hqn).2 h, ?_⟩
  exact WithLp.toLp_ofLp 2 qn

/-- The joint feasible set $\mathcal{Q} = \prod_{n=1}^N \mathcal{Q}_n$ is convex over `ℝ`. -/
theorem convex_jointFeasibleSet (cfg : DsmConfig N H) :
    Convex ℝ (jointFeasibleSet cfg) :=
  GameTheory.convex_piLpStrategySet (convex_individualFeasibleSet cfg)

/-- The joint feasible set $\mathcal{Q} = \prod_{n=1}^N \mathcal{Q}_n$ is complete in
`JointProfile N H`. -/
theorem isComplete_jointFeasibleSet (cfg : DsmConfig N H) :
    IsComplete (jointFeasibleSet cfg) :=
  GameTheory.isComplete_piLpStrategySet (isClosed_individualFeasibleSet cfg)

/-- The joint feasible set $\mathcal{Q} = \prod_{n=1}^N \mathcal{Q}_n$ is compact in
`JointProfile N H`. -/
theorem isCompact_jointFeasibleSet (cfg : DsmConfig N H) :
    IsCompact (jointFeasibleSet cfg) :=
  GameTheory.isCompact_piLpStrategySet (isCompact_individualFeasibleSet cfg)

/-- The joint feasible set $\mathcal{Q}$ has finite diameter: there exists `D ≥ 0` such that
`‖q - s‖ ≤ D` for all `q, s ∈ jointFeasibleSet cfg`. -/
theorem exists_norm_sub_le_of_mem_jointFeasibleSet (cfg : DsmConfig N H) :
    ∃ D ≥ 0, ∀ q ∈ jointFeasibleSet cfg, ∀ s ∈ jointFeasibleSet cfg, ‖q - s‖ ≤ D := by
  obtain ⟨R, hR⟩ := (isCompact_jointFeasibleSet cfg).isBounded.subset_closedBall 0
  refine ⟨max (2 * R) 0, le_max_right _ _, fun q hq s hs ↦ ?_⟩
  have hqR : ‖q‖ ≤ R := by simpa [dist_zero_right] using hR hq
  have hsR : ‖s‖ ≤ R := by simpa [dist_zero_right] using hR hs
  calc ‖q - s‖ ≤ ‖q‖ + ‖s‖ := norm_sub_le q s
    _ ≤ R + R := add_le_add hqR hsR
    _ = 2 * R := by ring
    _ ≤ max (2 * R) 0 := le_max_left _ _

end FeasibleSetGeometry

section EuclideanProjections

variable {N H : ℕ}

/-- Euclidean projection $[\mathbf{v}]_{\mathcal{Q}_n}$ of an individual consumption profile
$\mathbf{v} \in \mathbb{R}^H$ onto consumer `n`'s feasible set $\mathcal{Q}_n$. -/
def individualProj (cfg : DsmConfig N H) (n : Fin N)
    (hne : (individualFeasibleSet cfg n).Nonempty)
    (hcomp : IsComplete (individualFeasibleSet cfg n))
    (hconv : Convex ℝ (individualFeasibleSet cfg n)) (v : Profile H) : Profile H :=
  GameTheory.hilbertProjection (individualFeasibleSet cfg n) hne hcomp hconv v

/-- Definitional unfolding of `individualProj`. -/
theorem individualProj_def (cfg : DsmConfig N H) (n : Fin N)
    (hne : (individualFeasibleSet cfg n).Nonempty)
    (hcomp : IsComplete (individualFeasibleSet cfg n))
    (hconv : Convex ℝ (individualFeasibleSet cfg n)) (v : Profile H) :
    individualProj cfg n hne hcomp hconv v =
      GameTheory.hilbertProjection (individualFeasibleSet cfg n) hne hcomp hconv v :=
  rfl

/-- The Euclidean projection `individualProj cfg n hne hcomp hconv v` lies in
`individualFeasibleSet cfg n`. -/
theorem individualProj_mem (cfg : DsmConfig N H) (n : Fin N)
    {hne : (individualFeasibleSet cfg n).Nonempty}
    {hcomp : IsComplete (individualFeasibleSet cfg n)}
    {hconv : Convex ℝ (individualFeasibleSet cfg n)} (v : Profile H) :
    individualProj cfg n hne hcomp hconv v ∈ individualFeasibleSet cfg n :=
  GameTheory.hilbertProjection_mem (individualFeasibleSet cfg n) hne hcomp hconv v

/-- Euclidean projection $[\mathbf{q}]_{\mathcal{Q}}$ of a joint consumption profile
$\mathbf{q} \in (\mathbb{R}^H)^N$ onto the joint feasible set
$\mathcal{Q} = \mathcal{Q}_1 \times \dots \times \mathcal{Q}_N$. -/
def jointProj (cfg : DsmConfig N H)
    (hne : (jointFeasibleSet cfg).Nonempty)
    (hcomp : IsComplete (jointFeasibleSet cfg))
    (hconv : Convex ℝ (jointFeasibleSet cfg)) (q : JointProfile N H) : JointProfile N H :=
  GameTheory.hilbertProjection (jointFeasibleSet cfg) hne hcomp hconv q

/-- Definitional unfolding of `jointProj`. -/
theorem jointProj_def (cfg : DsmConfig N H)
    (hne : (jointFeasibleSet cfg).Nonempty)
    (hcomp : IsComplete (jointFeasibleSet cfg))
    (hconv : Convex ℝ (jointFeasibleSet cfg)) (q : JointProfile N H) :
    jointProj cfg hne hcomp hconv q =
      GameTheory.hilbertProjection (jointFeasibleSet cfg) hne hcomp hconv q :=
  rfl

/-- The joint Euclidean projection `jointProj cfg hne hcomp hconv q` lies in
`jointFeasibleSet cfg`. -/
theorem jointProj_mem (cfg : DsmConfig N H)
    {hne : (jointFeasibleSet cfg).Nonempty}
    {hcomp : IsComplete (jointFeasibleSet cfg)}
    {hconv : Convex ℝ (jointFeasibleSet cfg)} (q : JointProfile N H) :
    jointProj cfg hne hcomp hconv q ∈ jointFeasibleSet cfg :=
  GameTheory.hilbertProjection_mem (jointFeasibleSet cfg) hne hcomp hconv q

/-- Product-set decomposition of `jointProj`: projecting $\mathbf{q}$ onto
$\mathcal{Q} = \mathcal{Q}_1 \times \dots \times \mathcal{Q}_N$ coincides blockwise with
projecting each consumer's profile $\mathbf{q}_n$ onto $\mathcal{Q}_n$. -/
@[simp, grind =]
theorem jointProj_apply (cfg : DsmConfig N H)
    (hne : (jointFeasibleSet cfg).Nonempty)
    (hcomp : IsComplete (jointFeasibleSet cfg))
    (hconv : Convex ℝ (jointFeasibleSet cfg))
    (q : JointProfile N H) (n : Fin N) :
    (jointProj cfg hne hcomp hconv q) n =
      individualProj cfg n (nonempty_individualFeasibleSet_of_joint hne n)
        (isComplete_individualFeasibleSet cfg n) (convex_individualFeasibleSet cfg n) (q n) := by
  let p : JointProfile N H := WithLp.toLp 2 fun m ↦
    individualProj cfg m (nonempty_individualFeasibleSet_of_joint hne m)
      (isComplete_individualFeasibleSet cfg m) (convex_individualFeasibleSet cfg m) (q m)
  have hp_eq : p = jointProj cfg hne hcomp hconv q := by
    rw [jointProj_def, GameTheory.eq_hilbertProjection_iff hne hcomp hconv]
    refine ⟨mem_jointFeasibleSet_iff.mpr fun m ↦ individualProj_mem cfg m
      (hne := nonempty_individualFeasibleSet_of_joint hne m)
      (hcomp := isComplete_individualFeasibleSet cfg m)
      (hconv := convex_individualFeasibleSet cfg m) (q m), ?_⟩
    intro y hy
    rw [PiLp.inner_apply]
    refine Finset.sum_nonpos fun m _ ↦ ?_
    exact GameTheory.inner_hilbertProjection_le_zero (nonempty_individualFeasibleSet_of_joint hne m)
      (isComplete_individualFeasibleSet cfg m) (convex_individualFeasibleSet cfg m) (q m)
      (mem_jointFeasibleSet_iff.mp hy m)
  exact congrArg (fun x : JointProfile N H ↦ x n) hp_eq.symm

end EuclideanProjections

section Algorithm1

variable {N H : ℕ}

/-- Completeness of each individual feasible set `individualFeasibleSet cfg n` packaged alongside
a joint-feasibility completeness hypothesis. -/
theorem isComplete_individualFeasibleSet_of_joint {cfg : DsmConfig N H}
    (_hcomp : IsComplete (jointFeasibleSet cfg)) (n : Fin N) :
    IsComplete (individualFeasibleSet cfg n) :=
  isComplete_individualFeasibleSet cfg n

/-- Convexity of each individual feasible set `individualFeasibleSet cfg n` packaged alongside
a joint-feasibility convexity hypothesis. -/
theorem convex_individualFeasibleSet_of_joint {cfg : DsmConfig N H}
    (_hconv : Convex ℝ (jointFeasibleSet cfg)) (n : Fin N) :
    Convex ℝ (individualFeasibleSet cfg n) :=
  convex_individualFeasibleSet cfg n

/-- One synchronous iteration of the distributed iterative proximal-point algorithm (`Algorithm 1`)
with regularization parameter `θ` and step size `γt`: each consumer `n` updates its profile via
$$\mathbf{q}_n(t+1) = \bigl[\mathbf{q}_n(t) - \gamma(t)\bigl(
  \mathbf{F}_n(\mathbf{q}_n(t), \mathbf{q}_\Sigma(t)) +
  \theta(\mathbf{q}_n(t) - \mathbf{q}_n(t-1))\bigr)\bigr]_{\mathcal{Q}_n}.$$ -/
def proximalStep (cfg : DsmConfig N H)
    (hne : (jointFeasibleSet cfg).Nonempty)
    (hcomp : IsComplete (jointFeasibleSet cfg))
    (hconv : Convex ℝ (jointFeasibleSet cfg))
    (θ γt : ℝ) (qCurr qPrev : JointProfile N H) : JointProfile N H :=
  WithLp.toLp 2 fun n ↦
    individualProj cfg n (nonempty_individualFeasibleSet_of_joint hne n)
      (isComplete_individualFeasibleSet_of_joint hcomp n)
      (convex_individualFeasibleSet_of_joint hconv n)
      (qCurr n - γt • (playerPseudogradient cfg (qCurr n) (aggregatedLoad qCurr) +
        θ • (qCurr n - qPrev n)))

/-- Definitional unfolding of `proximalStep`. -/
theorem proximalStep_def (cfg : DsmConfig N H)
    (hne : (jointFeasibleSet cfg).Nonempty)
    (hcomp : IsComplete (jointFeasibleSet cfg))
    (hconv : Convex ℝ (jointFeasibleSet cfg))
    (θ γt : ℝ) (qCurr qPrev : JointProfile N H) :
    proximalStep cfg hne hcomp hconv θ γt qCurr qPrev =
      WithLp.toLp 2 fun n ↦
        individualProj cfg n (nonempty_individualFeasibleSet_of_joint hne n)
          (isComplete_individualFeasibleSet_of_joint hcomp n)
          (convex_individualFeasibleSet_of_joint hconv n)
          (qCurr n - γt • (playerPseudogradient cfg (qCurr n) (aggregatedLoad qCurr) +
            θ • (qCurr n - qPrev n))) :=
  rfl

/-- Per-consumer evaluation of `proximalStep`. -/
@[simp, grind =]
theorem proximalStep_apply (cfg : DsmConfig N H)
    (hne : (jointFeasibleSet cfg).Nonempty)
    (hcomp : IsComplete (jointFeasibleSet cfg))
    (hconv : Convex ℝ (jointFeasibleSet cfg))
    (θ γt : ℝ) (qCurr qPrev : JointProfile N H) (n : Fin N) :
    (proximalStep cfg hne hcomp hconv θ γt qCurr qPrev) n =
      individualProj cfg n (nonempty_individualFeasibleSet_of_joint hne n)
        (isComplete_individualFeasibleSet_of_joint hcomp n)
        (convex_individualFeasibleSet_of_joint hconv n)
        (qCurr n - γt • (playerPseudogradient cfg (qCurr n) (aggregatedLoad qCurr) +
          θ • (qCurr n - qPrev n))) :=
  rfl

/-- Every output of `proximalStep` lies in `jointFeasibleSet cfg`. -/
theorem proximalStep_mem (cfg : DsmConfig N H)
    (hne : (jointFeasibleSet cfg).Nonempty)
    (hcomp : IsComplete (jointFeasibleSet cfg))
    (hconv : Convex ℝ (jointFeasibleSet cfg))
    (θ γt : ℝ) (qCurr qPrev : JointProfile N H) :
    proximalStep cfg hne hcomp hconv θ γt qCurr qPrev ∈ jointFeasibleSet cfg :=
  mem_jointFeasibleSet_iff.mpr fun n ↦ individualProj_mem cfg n
    (hne := nonempty_individualFeasibleSet_of_joint hne n)
    (hcomp := isComplete_individualFeasibleSet_of_joint hcomp n)
    (hconv := convex_individualFeasibleSet_of_joint hconv n) _

/-- Joint-projection characterization of `proximalStep`: the distributed per-consumer updates
coincide with the global Euclidean projection onto `jointFeasibleSet cfg` of the inertial
pseudogradient step. -/
theorem proximalStep_eq_jointProj (cfg : DsmConfig N H)
    (hne : (jointFeasibleSet cfg).Nonempty)
    (hcomp : IsComplete (jointFeasibleSet cfg))
    (hconv : Convex ℝ (jointFeasibleSet cfg))
    (θ γt : ℝ) (qCurr qPrev : JointProfile N H) :
    proximalStep cfg hne hcomp hconv θ γt qCurr qPrev =
      jointProj cfg hne hcomp hconv
        (qCurr - γt • (gamePseudogradient cfg qCurr + θ • (qCurr - qPrev))) := by
  ext n h
  rw [proximalStep_apply, jointProj_apply]
  simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, gamePseudogradient_apply]

/-- Trajectory $\{\mathbf{q}(t)\}_{t \ge 0}$ generated by `Algorithm 1` starting from
$\mathbf{q}(0) = \mathbf{q}(1) = \mathbf{q}_0$ (so that the inertial term
$\mathbf{q}(1) - \mathbf{q}(0)$ vanishes at $t = 1$) and updating
$\mathbf{q}(t+1) = \mathrm{proximalStep}(\gamma(t), \mathbf{q}(t), \mathbf{q}(t-1))$ for
$t \ge 1$. -/
def proximalIter (cfg : DsmConfig N H)
    (hne : (jointFeasibleSet cfg).Nonempty)
    (hcomp : IsComplete (jointFeasibleSet cfg))
    (hconv : Convex ℝ (jointFeasibleSet cfg))
    (θ : ℝ) (γ : ℕ → ℝ) (q0 : JointProfile N H) : ℕ → JointProfile N H
  | 0 => q0
  | 1 => q0
  | t + 2 =>
      proximalStep cfg hne hcomp hconv θ (γ (t + 1))
        (proximalIter cfg hne hcomp hconv θ γ q0 (t + 1))
        (proximalIter cfg hne hcomp hconv θ γ q0 t)

/-- Initial iterate at `t = 0`. -/
@[simp, grind =]
theorem proximalIter_zero (cfg : DsmConfig N H)
    (hne : (jointFeasibleSet cfg).Nonempty)
    (hcomp : IsComplete (jointFeasibleSet cfg))
    (hconv : Convex ℝ (jointFeasibleSet cfg))
    (θ : ℝ) (γ : ℕ → ℝ) (q0 : JointProfile N H) :
    proximalIter cfg hne hcomp hconv θ γ q0 0 = q0 :=
  rfl

/-- Initial iterate at `t = 1`. -/
@[simp, grind =]
theorem proximalIter_one (cfg : DsmConfig N H)
    (hne : (jointFeasibleSet cfg).Nonempty)
    (hcomp : IsComplete (jointFeasibleSet cfg))
    (hconv : Convex ℝ (jointFeasibleSet cfg))
    (θ : ℝ) (γ : ℕ → ℝ) (q0 : JointProfile N H) :
    proximalIter cfg hne hcomp hconv θ γ q0 1 = q0 :=
  rfl

/-- Two-step recurrence of `proximalIter` at `t + 2`. -/
@[simp, grind =]
theorem proximalIter_add_two (cfg : DsmConfig N H)
    (hne : (jointFeasibleSet cfg).Nonempty)
    (hcomp : IsComplete (jointFeasibleSet cfg))
    (hconv : Convex ℝ (jointFeasibleSet cfg))
    (θ : ℝ) (γ : ℕ → ℝ) (q0 : JointProfile N H) (t : ℕ) :
    proximalIter cfg hne hcomp hconv θ γ q0 (t + 2) =
      proximalStep cfg hne hcomp hconv θ (γ (t + 1))
        (proximalIter cfg hne hcomp hconv θ γ q0 (t + 1))
        (proximalIter cfg hne hcomp hconv θ γ q0 t) :=
  rfl

/-- Recurrence of `proximalIter` for every `t ≥ 1`. -/
theorem proximalIter_succ_of_one_le (cfg : DsmConfig N H)
    (hne : (jointFeasibleSet cfg).Nonempty)
    (hcomp : IsComplete (jointFeasibleSet cfg))
    (hconv : Convex ℝ (jointFeasibleSet cfg))
    (θ : ℝ) (γ : ℕ → ℝ) (q0 : JointProfile N H) {t : ℕ} (ht : 1 ≤ t) :
    proximalIter cfg hne hcomp hconv θ γ q0 (t + 1) =
      proximalStep cfg hne hcomp hconv θ (γ t)
        (proximalIter cfg hne hcomp hconv θ γ q0 t)
        (proximalIter cfg hne hcomp hconv θ γ q0 (t - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp ht)
  rfl

/-- Feasibility invariance of `Algorithm 1`: if `q0 ∈ jointFeasibleSet cfg`, then every iterate
`proximalIter cfg hne hcomp hconv θ γ q0 t` belongs to `jointFeasibleSet cfg`. -/
theorem proximalIter_mem_jointFeasibleSet (cfg : DsmConfig N H)
    (hne : (jointFeasibleSet cfg).Nonempty)
    (hcomp : IsComplete (jointFeasibleSet cfg))
    (hconv : Convex ℝ (jointFeasibleSet cfg))
    (θ : ℝ) (γ : ℕ → ℝ) {q0 : JointProfile N H} (hq0 : q0 ∈ jointFeasibleSet cfg)
    (t : ℕ) :
    proximalIter cfg hne hcomp hconv θ γ q0 t ∈ jointFeasibleSet cfg := by
  match t with
  | 0 => exact hq0
  | 1 => exact hq0
  | k + 2 => exact proximalStep_mem cfg hne hcomp hconv θ (γ (k + 1)) _ _

end Algorithm1

section AppendixCLipschitzAndBounds

variable {N H : ℕ}

private lemma norm_piLp_two_le_sum {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] (x : PiLp 2 E) :
    ‖x‖ ≤ ∑ i : ι, ‖x i‖ := by
  have hsq : ‖x‖ ^ 2 ≤ (∑ i : ι, ‖x i‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg (x i)
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg x),
    Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ norm_nonneg (x i))] at hsqrt

private lemma exists_lipschitz_rpow_Icc {a b p : ℝ} (ha : 0 < a) :
    ∃ K ≥ 0, ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |x ^ p - y ^ p| ≤ K * |x - y| := by
  have hderiv : ∀ x ∈ Set.Icc a b,
      HasDerivWithinAt (fun t : ℝ ↦ t ^ p) (p * x ^ (p - 1)) (Set.Icc a b) x := by
    intro x hx
    exact (Real.hasDerivAt_rpow_const (Or.inl (ha.trans_le hx.1).ne')).hasDerivWithinAt
  have hcont : ContinuousOn (fun x : ℝ ↦ ‖p * x ^ (p - 1)‖) (Set.Icc a b) := by
    refine ContinuousOn.norm (continuousOn_const.mul ?_)
    exact ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (ha.trans_le hx.1).ne'
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let K : ℝ := max K₀ 0
  have hK_nn : 0 ≤ K := le_max_right _ _
  have hlip := (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (f := fun t : ℝ ↦ t ^ p) (f' := fun x : ℝ ↦ p * x ^ (p - 1)) (C := Real.toNNReal K) hderiv
    fun x hx ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal K hK_nn]
      exact (le_abs_self _).trans ((hK₀ x hx).trans (le_max_left _ _))
  refine ⟨K, hK_nn, fun x hx y hy ↦ ?_⟩
  have hdist := hlip.dist_le_mul x hx y hy
  simpa only [Real.dist_eq, Real.coe_toNNReal K hK_nn] using hdist

private lemma exists_lipschitz_slotPseudogradient (cfg : DsmConfig N H) (n : Fin N) (h : Fin H) :
    ∃ L ≥ 0, ∀ q ∈ jointFeasibleSet cfg, ∀ s ∈ jointFeasibleSet cfg,
      |slotPseudogradient cfg h (q n h) (aggregatedLoad q h) -
        slotPseudogradient cfg h (s n h) (aggregatedLoad s h)| ≤ L * ‖q - s‖ := by
  let Lmin : ℝ := ∑ m, cfg.qMin m h
  let Lmax : ℝ := ∑ m, cfg.qMax m h
  have hLmin_pos : 0 < Lmin := cfg.pos_sum_qMin h
  have hLmin_le_max : Lmin ≤ Lmax := Finset.sum_le_sum fun m _ ↦ cfg.qMin_le_qMax m h
  obtain ⟨K₁, hK₁_nn, hK₁⟩ :=
    exists_lipschitz_rpow_Icc (a := Lmin) (b := Lmax) (p := cfg.priceExpB h - 1) hLmin_pos
  obtain ⟨K₂, hK₂_nn, hK₂⟩ :=
    exists_lipschitz_rpow_Icc (a := Lmin) (b := Lmax) (p := cfg.priceExpB h) hLmin_pos
  let c₁ : ℝ := cfg.priceCoeffA h * Lmax ^ (cfg.priceExpB h - 1) * cfg.priceExpB h
  let c₂ : ℝ := cfg.priceCoeffA h * cfg.priceExpB h * cfg.qMax n h * K₁ +
    cfg.priceCoeffA h * K₂
  have hc₁_nn : 0 ≤ c₁ := by
    have ha := (cfg.pos_priceCoeffA h).le
    have hp := Real.rpow_nonneg (hLmin_pos.le.trans hLmin_le_max) (cfg.priceExpB h - 1)
    have hb : 0 ≤ cfg.priceExpB h := zero_le_one.trans (cfg.one_le_priceExpB h)
    positivity
  have hc₂_nn : 0 ≤ c₂ := by
    have ha := (cfg.pos_priceCoeffA h).le
    have hb : 0 ≤ cfg.priceExpB h := zero_le_one.trans (cfg.one_le_priceExpB h)
    have hqmax : 0 ≤ cfg.qMax n h := (cfg.nonneg_qMin n h).trans (cfg.qMin_le_qMax n h)
    positivity
  refine ⟨c₁ + c₂ * (N : ℝ), by positivity, fun q hq s hs ↦ ?_⟩
  have hq_mem : ∀ m k, q m k ∈ Set.Icc (cfg.qMin m k) (cfg.qMax m k) :=
    fun m k ↦ (mem_individualFeasibleSet_iff.mp (mem_jointFeasibleSet_iff.mp hq m)).2 k
  have hs_mem : ∀ m k, s m k ∈ Set.Icc (cfg.qMin m k) (cfg.qMax m k) :=
    fun m k ↦ (mem_individualFeasibleSet_iff.mp (mem_jointFeasibleSet_iff.mp hs m)).2 k
  have hqSum_mem : aggregatedLoad q h ∈ Set.Icc Lmin Lmax := by
    rw [aggregatedLoad_apply]
    exact ⟨Finset.sum_le_sum fun m _ ↦ (hq_mem m h).1,
      Finset.sum_le_sum fun m _ ↦ (hq_mem m h).2⟩
  have hsSum_mem : aggregatedLoad s h ∈ Set.Icc Lmin Lmax := by
    rw [aggregatedLoad_apply]
    exact ⟨Finset.sum_le_sum fun m _ ↦ (hs_mem m h).1,
      Finset.sum_le_sum fun m _ ↦ (hs_mem m h).2⟩
  have hterm1 :
      |slotPseudogradient cfg h (q n h) (aggregatedLoad q h) -
        slotPseudogradient cfg h (s n h) (aggregatedLoad q h)| ≤ c₁ * |q n h - s n h| := by
    have hdiff :
        slotPseudogradient cfg h (q n h) (aggregatedLoad q h) -
          slotPseudogradient cfg h (s n h) (aggregatedLoad q h) =
        c₁ * ((aggregatedLoad q h / Lmax) ^ (cfg.priceExpB h - 1) * (q n h - s n h)) := by
      simp only [slotPseudogradient_apply, c₁]
      rw [Real.div_rpow (hLmin_pos.le.trans hqSum_mem.1) (hLmin_pos.le.trans hLmin_le_max)]
      have hLmax_ne : Lmax ^ (cfg.priceExpB h - 1) ≠ 0 :=
        (Real.rpow_pos_of_pos (hLmin_pos.trans_le hLmin_le_max) _).ne'
      field_simp [hLmax_ne]
      ring
    have hratio_le : (aggregatedLoad q h / Lmax) ^ (cfg.priceExpB h - 1) ≤ 1 :=
      Real.rpow_le_one (div_nonneg (hLmin_pos.le.trans hqSum_mem.1)
          (hLmin_pos.le.trans hLmin_le_max))
        ((div_le_one (hLmin_pos.trans_le hLmin_le_max)).mpr hqSum_mem.2)
        (sub_nonneg.mpr (cfg.one_le_priceExpB h))
    have hratio_nn : 0 ≤ (aggregatedLoad q h / Lmax) ^ (cfg.priceExpB h - 1) :=
      Real.rpow_nonneg (div_nonneg (hLmin_pos.le.trans hqSum_mem.1)
        (hLmin_pos.le.trans hLmin_le_max)) _
    rw [hdiff, abs_mul, abs_of_nonneg hc₁_nn, abs_mul, abs_of_nonneg hratio_nn]
    calc c₁ * ((aggregatedLoad q h / Lmax) ^ (cfg.priceExpB h - 1) * |q n h - s n h|)
        ≤ c₁ * (1 * |q n h - s n h|) := by gcongr
      _ = c₁ * |q n h - s n h| := by ring
  have hterm2 :
      |slotPseudogradient cfg h (s n h) (aggregatedLoad q h) -
        slotPseudogradient cfg h (s n h) (aggregatedLoad s h)| ≤
      c₂ * |aggregatedLoad q h - aggregatedLoad s h| := by
    have hsplit :
        slotPseudogradient cfg h (s n h) (aggregatedLoad q h) -
          slotPseudogradient cfg h (s n h) (aggregatedLoad s h) =
        cfg.priceCoeffA h * cfg.priceExpB h * s n h *
            (aggregatedLoad q h ^ (cfg.priceExpB h - 1) -
              aggregatedLoad s h ^ (cfg.priceExpB h - 1)) +
          cfg.priceCoeffA h *
            (aggregatedLoad q h ^ cfg.priceExpB h - aggregatedLoad s h ^ cfg.priceExpB h) := by
      simp only [slotPseudogradient_apply]
      have hq_rpow :
          aggregatedLoad q h ^ (cfg.priceExpB h - 1) * aggregatedLoad q h =
            aggregatedLoad q h ^ cfg.priceExpB h := by
        rw [mul_comm, ← Real.rpow_one_add' (hLmin_pos.le.trans hqSum_mem.1)]
        · congr 1
          ring
        · linarith [cfg.one_le_priceExpB h]
      have hs_rpow :
          aggregatedLoad s h ^ (cfg.priceExpB h - 1) * aggregatedLoad s h =
            aggregatedLoad s h ^ cfg.priceExpB h := by
        rw [mul_comm, ← Real.rpow_one_add' (hLmin_pos.le.trans hsSum_mem.1)]
        · congr 1
          ring
        · linarith [cfg.one_le_priceExpB h]
      linear_combination
        cfg.priceCoeffA h * hq_rpow - cfg.priceCoeffA h * hs_rpow
    have hcoeff_nn : 0 ≤ cfg.priceCoeffA h * cfg.priceExpB h * s n h := by
      have ha := (cfg.pos_priceCoeffA h).le
      have hb : 0 ≤ cfg.priceExpB h := zero_le_one.trans (cfg.one_le_priceExpB h)
      have hs_nn : 0 ≤ s n h := (cfg.nonneg_qMin n h).trans (hs_mem n h).1
      positivity
    have hpart1 :
        cfg.priceCoeffA h * cfg.priceExpB h * s n h *
            |aggregatedLoad q h ^ (cfg.priceExpB h - 1) -
              aggregatedLoad s h ^ (cfg.priceExpB h - 1)| ≤
          cfg.priceCoeffA h * cfg.priceExpB h * cfg.qMax n h *
            (K₁ * |aggregatedLoad q h - aggregatedLoad s h|) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left (hs_mem n h).2
          (mul_nonneg (cfg.pos_priceCoeffA h).le (zero_le_one.trans (cfg.one_le_priceExpB h))))
        (hK₁ _ hqSum_mem _ hsSum_mem) (abs_nonneg _)
        (mul_nonneg
          (mul_nonneg (cfg.pos_priceCoeffA h).le (zero_le_one.trans (cfg.one_le_priceExpB h)))
          ((cfg.nonneg_qMin n h).trans (cfg.qMin_le_qMax n h)))
    have hpart2 :
        cfg.priceCoeffA h *
            |aggregatedLoad q h ^ cfg.priceExpB h - aggregatedLoad s h ^ cfg.priceExpB h| ≤
          cfg.priceCoeffA h * (K₂ * |aggregatedLoad q h - aggregatedLoad s h|) :=
      mul_le_mul_of_nonneg_left (hK₂ _ hqSum_mem _ hsSum_mem) (cfg.pos_priceCoeffA h).le
    rw [hsplit]
    calc |cfg.priceCoeffA h * cfg.priceExpB h * s n h *
            (aggregatedLoad q h ^ (cfg.priceExpB h - 1) -
              aggregatedLoad s h ^ (cfg.priceExpB h - 1)) +
          cfg.priceCoeffA h *
            (aggregatedLoad q h ^ cfg.priceExpB h - aggregatedLoad s h ^ cfg.priceExpB h)|
        ≤ |cfg.priceCoeffA h * cfg.priceExpB h * s n h *
            (aggregatedLoad q h ^ (cfg.priceExpB h - 1) -
              aggregatedLoad s h ^ (cfg.priceExpB h - 1))| +
          |cfg.priceCoeffA h *
            (aggregatedLoad q h ^ cfg.priceExpB h - aggregatedLoad s h ^ cfg.priceExpB h)| :=
          abs_add_le _ _
      _ = cfg.priceCoeffA h * cfg.priceExpB h * s n h *
            |aggregatedLoad q h ^ (cfg.priceExpB h - 1) -
              aggregatedLoad s h ^ (cfg.priceExpB h - 1)| +
          cfg.priceCoeffA h *
            |aggregatedLoad q h ^ cfg.priceExpB h - aggregatedLoad s h ^ cfg.priceExpB h| := by
          rw [abs_mul, abs_of_nonneg hcoeff_nn, abs_mul, abs_of_nonneg (cfg.pos_priceCoeffA h).le]
      _ ≤ cfg.priceCoeffA h * cfg.priceExpB h * cfg.qMax n h *
            (K₁ * |aggregatedLoad q h - aggregatedLoad s h|) +
          cfg.priceCoeffA h * (K₂ * |aggregatedLoad q h - aggregatedLoad s h|) :=
          add_le_add hpart1 hpart2
      _ = c₂ * |aggregatedLoad q h - aggregatedLoad s h| := by
          dsimp only [c₂]
          ring
  have hcoord : ∀ m, |q m h - s m h| ≤ ‖q - s‖ := fun m ↦ by
    have h1 : |q m h - s m h| ≤ ‖(q - s) m‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((q - s) m) h
    exact h1.trans (PiLp.norm_apply_le (q - s) m)
  have hsum_le : |aggregatedLoad q h - aggregatedLoad s h| ≤ (N : ℝ) * ‖q - s‖ := by
    rw [aggregatedLoad_apply, aggregatedLoad_apply, ← Finset.sum_sub_distrib]
    calc |∑ m : Fin N, (q m h - s m h)|
        ≤ ∑ m : Fin N, |q m h - s m h| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m : Fin N, ‖q - s‖ := Finset.sum_le_sum fun m _ ↦ hcoord m
      _ = (N : ℝ) * ‖q - s‖ := by simp
  calc |slotPseudogradient cfg h (q n h) (aggregatedLoad q h) -
        slotPseudogradient cfg h (s n h) (aggregatedLoad s h)|
      ≤ |slotPseudogradient cfg h (q n h) (aggregatedLoad q h) -
          slotPseudogradient cfg h (s n h) (aggregatedLoad q h)| +
        |slotPseudogradient cfg h (s n h) (aggregatedLoad q h) -
          slotPseudogradient cfg h (s n h) (aggregatedLoad s h)| := abs_sub_le _ _ _
    _ ≤ c₁ * |q n h - s n h| + c₂ * |aggregatedLoad q h - aggregatedLoad s h| :=
        add_le_add hterm1 hterm2
    _ ≤ c₁ * ‖q - s‖ + c₂ * ((N : ℝ) * ‖q - s‖) := by
        gcongr
        exact hcoord n
    _ = (c₁ + c₂ * (N : ℝ)) * ‖q - s‖ := by ring

/-- Lipschitz continuity of the joint pseudogradient operator `gamePseudogradient cfg` on the
joint feasible set `jointFeasibleSet cfg` (`Appendix C`). -/
theorem lipschitzOnWith_gamePseudogradient (cfg : DsmConfig N H) :
    ∃ L ≥ 0, LipschitzOnWith (Real.toNNReal L) (gamePseudogradient cfg) (jointFeasibleSet cfg) := by
  classical
  choose Lnh hLnh_nn hLnh using exists_lipschitz_slotPseudogradient cfg
  let L : ℝ := ∑ n : Fin N, ∑ h : Fin H, Lnh n h
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun n _ ↦ Finset.sum_nonneg fun h _ ↦ hLnh_nn n h
  refine ⟨L, hL_nn, LipschitzOnWith.of_dist_le_mul fun q hq s hs ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL_nn]
  have hnorm_sum : ‖gamePseudogradient cfg q - gamePseudogradient cfg s‖ ≤
      ∑ n : Fin N, ∑ h : Fin H,
        |slotPseudogradient cfg h (q n h) (aggregatedLoad q h) -
          slotPseudogradient cfg h (s n h) (aggregatedLoad s h)| := by
    calc ‖gamePseudogradient cfg q - gamePseudogradient cfg s‖
        ≤ ∑ n : Fin N, ‖(gamePseudogradient cfg q - gamePseudogradient cfg s) n‖ :=
          norm_piLp_two_le_sum _
      _ ≤ ∑ n : Fin N, ∑ h : Fin H, ‖(gamePseudogradient cfg q - gamePseudogradient cfg s) n h‖ :=
          Finset.sum_le_sum fun n _ ↦ norm_piLp_two_le_sum _
      _ = ∑ n : Fin N, ∑ h : Fin H,
            |slotPseudogradient cfg h (q n h) (aggregatedLoad q h) -
              slotPseudogradient cfg h (s n h) (aggregatedLoad s h)| := by
          simp [Real.norm_eq_abs]
  calc ‖gamePseudogradient cfg q - gamePseudogradient cfg s‖
      ≤ ∑ n : Fin N, ∑ h : Fin H,
          |slotPseudogradient cfg h (q n h) (aggregatedLoad q h) -
            slotPseudogradient cfg h (s n h) (aggregatedLoad s h)| := hnorm_sum
    _ ≤ ∑ n : Fin N, ∑ h : Fin H, Lnh n h * ‖q - s‖ :=
        Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun h _ ↦ hLnh n h q hq s hs
    _ = L * ‖q - s‖ := by
        simp only [L, Finset.sum_mul]

/-- Uniform norm boundedness of `gamePseudogradient cfg` on `jointFeasibleSet cfg`
(`Appendix C`). -/
theorem exists_norm_gamePseudogradient_le (cfg : DsmConfig N H) :
    ∃ M ≥ 0, ∀ q ∈ jointFeasibleSet cfg, ‖gamePseudogradient cfg q‖ ≤ M := by
  rcases (jointFeasibleSet cfg).eq_empty_or_nonempty with hemp | ⟨q0, hq0⟩
  · exact ⟨0, le_rfl, fun q hq ↦ by simp [hemp] at hq⟩
  · obtain ⟨L, hL_nn, hlip⟩ := lipschitzOnWith_gamePseudogradient cfg
    obtain ⟨D, hD_nn, hdiam⟩ := exists_norm_sub_le_of_mem_jointFeasibleSet cfg
    refine ⟨‖gamePseudogradient cfg q0‖ + L * D, by positivity, fun q hq ↦ ?_⟩
    have hdist := hlip.dist_le_mul q hq q0 hq0
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL_nn] at hdist
    have htri : ‖gamePseudogradient cfg q‖ ≤
        ‖gamePseudogradient cfg q - gamePseudogradient cfg q0‖ + ‖gamePseudogradient cfg q0‖ := by
      simpa only [sub_add_cancel] using
        norm_add_le (gamePseudogradient cfg q - gamePseudogradient cfg q0)
          (gamePseudogradient cfg q0)
    have hstep : ‖gamePseudogradient cfg q - gamePseudogradient cfg q0‖ ≤ L * D :=
      hdist.trans (mul_le_mul_of_nonneg_left (hdiam q hq q0 hq0) hL_nn)
    linarith

end AppendixCLipschitzAndBounds

section Convergence

variable {N H : ℕ}

private lemma norm_proximalIter_succ_sub_le (cfg : DsmConfig N H)
    (hne : (jointFeasibleSet cfg).Nonempty)
    (hcomp : IsComplete (jointFeasibleSet cfg))
    (hconv : Convex ℝ (jointFeasibleSet cfg))
    {θ M D : ℝ} (hθ : 0 < θ) {γ : ℕ → ℝ} (hγ_pos : ∀ t, 0 < γ t)
    {q0 : JointProfile N H} (hq0 : q0 ∈ jointFeasibleSet cfg)
    (hF_bdd : ∀ q ∈ jointFeasibleSet cfg, ‖gamePseudogradient cfg q‖ ≤ M)
    (hQ_diam : ∀ q ∈ jointFeasibleSet cfg, ∀ s ∈ jointFeasibleSet cfg, ‖q - s‖ ≤ D)
    (t : ℕ) :
    ‖proximalIter cfg hne hcomp hconv θ γ q0 (t + 1) -
      proximalIter cfg hne hcomp hconv θ γ q0 t‖ ≤ γ t * (M + θ * D) := by
  let q := proximalIter cfg hne hcomp hconv θ γ q0
  have hq_mem : ∀ k, q k ∈ jointFeasibleSet cfg :=
    proximalIter_mem_jointFeasibleSet cfg hne hcomp hconv θ γ hq0
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hF_bdd q0 hq0)
  have hD_nn : 0 ≤ D := (norm_nonneg _).trans (hQ_diam q0 hq0 q0 hq0)
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [proximalIter_one, proximalIter_zero, sub_self, norm_zero]
    exact mul_nonneg (hγ_pos 0).le (add_nonneg hM_nn (mul_nonneg hθ.le hD_nn))
  · have hstep : q (t + 1) =
        jointProj cfg hne hcomp hconv
          (q t - γ t • (gamePseudogradient cfg (q t) + θ • (q t - q (t - 1)))) := by
      rw [show q (t + 1) = proximalIter cfg hne hcomp hconv θ γ q0 (t + 1) from rfl,
        proximalIter_succ_of_one_le cfg hne hcomp hconv θ γ q0 ht,
        proximalStep_eq_jointProj]
    have hfix : jointProj cfg hne hcomp hconv (q t) = q t :=
      GameTheory.hilbertProjection_eq_self hne hcomp hconv (hq_mem t)
    have hlip :=
      LipschitzWith.dist_le_mul
        (GameTheory.lipschitzWith_one_hilbertProjection (jointFeasibleSet cfg) hne hcomp hconv)
        (q t - γ t • (gamePseudogradient cfg (q t) + θ • (q t - q (t - 1)))) (q t)
    rw [← jointProj_def, ← jointProj_def, ← hstep, hfix, dist_eq_norm, dist_eq_norm,
      NNReal.coe_one, one_mul, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (hγ_pos t)] at hlip
    have hg_norm : ‖gamePseudogradient cfg (q t) + θ • (q t - q (t - 1))‖ ≤ M + θ * D := by
      calc ‖gamePseudogradient cfg (q t) + θ • (q t - q (t - 1))‖
          ≤ ‖gamePseudogradient cfg (q t)‖ + ‖θ • (q t - q (t - 1))‖ := norm_add_le _ _
        _ = ‖gamePseudogradient cfg (q t)‖ + θ * ‖q t - q (t - 1)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hθ]
        _ ≤ M + θ * D :=
            add_le_add (hF_bdd (q t) (hq_mem t))
              (mul_le_mul_of_nonneg_left (hQ_diam (q t) (hq_mem t) (q (t - 1)) (hq_mem (t - 1)))
                hθ.le)
    exact hlip.trans (mul_le_mul_of_nonneg_left hg_norm (hγ_pos t).le)

private lemma norm_proximalIter_succ_sub_sq_le (cfg : DsmConfig N H)
    (hne : (jointFeasibleSet cfg).Nonempty)
    (hcomp : IsComplete (jointFeasibleSet cfg))
    (hconv : Convex ℝ (jointFeasibleSet cfg))
    {θ μ M D : ℝ} (hθ : 0 < θ) {γ : ℕ → ℝ} (hγ_pos : ∀ t, 0 < γ t)
    {q0 qStar : JointProfile N H} (hq0 : q0 ∈ jointFeasibleSet cfg)
    (hqStar : GameTheory.IsVariationalInequalitySol (jointFeasibleSet cfg)
      (gamePseudogradient cfg) qStar)
    (hmono : GameTheory.IsStronglyMonotoneOperatorOn (jointFeasibleSet cfg) μ
      (gamePseudogradient cfg))
    (hF_bdd : ∀ q ∈ jointFeasibleSet cfg, ‖gamePseudogradient cfg q‖ ≤ M)
    (hQ_diam : ∀ q ∈ jointFeasibleSet cfg, ∀ s ∈ jointFeasibleSet cfg, ‖q - s‖ ≤ D)
    {t : ℕ} (ht : 1 ≤ t) :
    ‖proximalIter cfg hne hcomp hconv θ γ q0 (t + 1) - qStar‖ ^ 2 ≤
      (1 - 2 * μ * γ t) * ‖proximalIter cfg hne hcomp hconv θ γ q0 t - qStar‖ ^ 2 +
        ((M + θ * D) ^ 2 + θ * (M + θ * D) * D) * γ t ^ 2 +
        (θ * (M + θ * D) * D) * γ (t - 1) ^ 2 := by
  let q := proximalIter cfg hne hcomp hconv θ γ q0
  have hq_mem : ∀ k, q k ∈ jointFeasibleSet cfg :=
    proximalIter_mem_jointFeasibleSet cfg hne hcomp hconv θ γ hq0
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hF_bdd q0 hq0)
  have hD_nn : 0 ≤ D := (norm_nonneg _).trans (hQ_diam q0 hq0 q0 hq0)
  let C : ℝ := M + θ * D
  have hC_nn : 0 ≤ C := add_nonneg hM_nn (mul_nonneg hθ.le hD_nn)
  let g : JointProfile N H := gamePseudogradient cfg (q t) + θ • (q t - q (t - 1))
  let z : JointProfile N H := q t - γ t • g
  have hstep : q (t + 1) = jointProj cfg hne hcomp hconv z := by
    rw [show q (t + 1) = proximalIter cfg hne hcomp hconv θ γ q0 (t + 1) from rfl,
      proximalIter_succ_of_one_le cfg hne hcomp hconv θ γ q0 ht,
      proximalStep_eq_jointProj]
  have hfixStar : jointProj cfg hne hcomp hconv qStar = qStar :=
    GameTheory.hilbertProjection_eq_self hne hcomp hconv hqStar.mem
  have hproj_le : ‖q (t + 1) - qStar‖ ≤ ‖z - qStar‖ := by
    have hlip :=
      LipschitzWith.dist_le_mul
        (GameTheory.lipschitzWith_one_hilbertProjection (jointFeasibleSet cfg) hne hcomp hconv)
        z qStar
    simpa only [← jointProj_def, hstep, hfixStar, dist_eq_norm, NNReal.coe_one, one_mul] using hlip
  have hsq_le : ‖q (t + 1) - qStar‖ ^ 2 ≤ ‖z - qStar‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hproj_le 2
  have hexpand :
      ‖z - qStar‖ ^ 2 =
        ‖q t - qStar‖ ^ 2 - 2 * γ t * inner ℝ (gamePseudogradient cfg (q t)) (q t - qStar) -
          2 * γ t * θ * inner ℝ (q t - q (t - 1)) (q t - qStar) + γ t ^ 2 * ‖g‖ ^ 2 := by
    have hz_sub : z - qStar = (q t - qStar) - γ t • g := sub_right_comm (q t) (γ t • g) qStar
    rw [hz_sub, norm_sub_sq_real, real_inner_smul_right, real_inner_comm g (q t - qStar),
      norm_smul, Real.norm_eq_abs, abs_of_pos (hγ_pos t), mul_pow]
    dsimp only [g]
    rw [inner_add_left, real_inner_smul_left]
    ring
  have hmono_term :
      μ * ‖q t - qStar‖ ^ 2 ≤ inner ℝ (gamePseudogradient cfg (q t)) (q t - qStar) := by
    have hm := hmono (q t) (hq_mem t) qStar hqStar.mem
    have hvi := hqStar.inner_nonneg (hq_mem t)
    rw [inner_sub_left] at hm
    linarith
  have hstep_prev : ‖q t - q (t - 1)‖ ≤ γ (t - 1) * C := by
    have h := norm_proximalIter_succ_sub_le cfg hne hcomp hconv hθ hγ_pos hq0 hF_bdd hQ_diam
      (t - 1)
    rwa [Nat.sub_add_cancel ht] at h
  have hinertial_bound :
      -inner ℝ (q t - q (t - 1)) (q t - qStar) ≤ γ (t - 1) * C * D := by
    calc -inner ℝ (q t - q (t - 1)) (q t - qStar)
        ≤ |inner ℝ (q t - q (t - 1)) (q t - qStar)| := neg_le_abs _
      _ ≤ ‖q t - q (t - 1)‖ * ‖q t - qStar‖ := abs_real_inner_le_norm _ _
      _ ≤ (γ (t - 1) * C) * D :=
          mul_le_mul hstep_prev (hQ_diam (q t) (hq_mem t) qStar hqStar.mem)
            (norm_nonneg _) (mul_nonneg (hγ_pos (t - 1)).le hC_nn)
      _ = γ (t - 1) * C * D := by ring
  have hg_norm : ‖g‖ ≤ C := by
    dsimp only [g, C]
    calc ‖gamePseudogradient cfg (q t) + θ • (q t - q (t - 1))‖
        ≤ ‖gamePseudogradient cfg (q t)‖ + ‖θ • (q t - q (t - 1))‖ := norm_add_le _ _
      _ = ‖gamePseudogradient cfg (q t)‖ + θ * ‖q t - q (t - 1)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hθ]
      _ ≤ M + θ * D :=
          add_le_add (hF_bdd (q t) (hq_mem t))
            (mul_le_mul_of_nonneg_left (hQ_diam (q t) (hq_mem t) (q (t - 1)) (hq_mem (t - 1)))
              hθ.le)
  have h2gg : 2 * γ t * γ (t - 1) ≤ γ t ^ 2 + γ (t - 1) ^ 2 := by
    nlinarith [sq_nonneg (γ t - γ (t - 1))]
  have h1 :
      -2 * γ t * inner ℝ (gamePseudogradient cfg (q t)) (q t - qStar) ≤
        -2 * μ * γ t * ‖q t - qStar‖ ^ 2 := by
    nlinarith [hγ_pos t, hmono_term]
  have h2 :
      -2 * γ t * θ * inner ℝ (q t - q (t - 1)) (q t - qStar) ≤
        (θ * C * D) * (γ t ^ 2 + γ (t - 1) ^ 2) := by
    have h2γθ : 0 ≤ 2 * γ t * θ := mul_nonneg (mul_nonneg zero_le_two (hγ_pos t).le) hθ.le
    have hθCD : 0 ≤ θ * C * D := mul_nonneg (mul_nonneg hθ.le hC_nn) hD_nn
    have hmul1 :
        2 * γ t * θ * (-inner ℝ (q t - q (t - 1)) (q t - qStar)) ≤
          2 * γ t * θ * (γ (t - 1) * C * D) :=
      mul_le_mul_of_nonneg_left hinertial_bound h2γθ
    have hmul2 :
        (θ * C * D) * (2 * γ t * γ (t - 1)) ≤ (θ * C * D) * (γ t ^ 2 + γ (t - 1) ^ 2) :=
      mul_le_mul_of_nonneg_left h2gg hθCD
    linarith
  have h3 : γ t ^ 2 * ‖g‖ ^ 2 ≤ C ^ 2 * γ t ^ 2 := by
    have hgsq : ‖g‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hg_norm 2
    nlinarith [sq_nonneg (γ t)]
  calc ‖q (t + 1) - qStar‖ ^ 2
      ≤ ‖z - qStar‖ ^ 2 := hsq_le
    _ = ‖q t - qStar‖ ^ 2 - 2 * γ t * inner ℝ (gamePseudogradient cfg (q t)) (q t - qStar) -
          2 * γ t * θ * inner ℝ (q t - q (t - 1)) (q t - qStar) + γ t ^ 2 * ‖g‖ ^ 2 := hexpand
    _ ≤ (1 - 2 * μ * γ t) * ‖q t - qStar‖ ^ 2 +
          (C ^ 2 + θ * C * D) * γ t ^ 2 + (θ * C * D) * γ (t - 1) ^ 2 := by
        linarith

/-- Convergence of `Algorithm 1` (`Proposition 2`): when `gamePseudogradient cfg` is
`μ`-strongly monotone on `jointFeasibleSet cfg` (`μ > 0`), `θ > 0`, and `γ` is a positive
Robbins–Monro step-size schedule ($\sum_{t=0}^\infty \gamma(t) = \infty$,
$\sum_{t=0}^\infty \gamma(t)^2 < \infty$), the sequence generated by `proximalIter` from any
feasible initial profile `q0 ∈ jointFeasibleSet cfg` converges to the variational inequality
solution (Nash equilibrium) `qStar`. -/
theorem tendsto_proximalIter_of_stronglyMonotone (cfg : DsmConfig N H)
    (hne : (jointFeasibleSet cfg).Nonempty)
    (hcomp : IsComplete (jointFeasibleSet cfg))
    (hconv : Convex ℝ (jointFeasibleSet cfg))
    {θ μ : ℝ} {γ : ℕ → ℝ} {q0 qStar : JointProfile N H}
    (hq0 : q0 ∈ jointFeasibleSet cfg)
    (hqStar : GameTheory.IsVariationalInequalitySol (jointFeasibleSet cfg)
      (gamePseudogradient cfg) qStar)
    (hθ : 0 < θ) (hγ_pos : ∀ t, 0 < γ t)
    (hγ_rm : ProbabilityTheory.IsRobbinsMonroStepSize γ)
    (hμ : 0 < μ)
    (hmono : GameTheory.IsStronglyMonotoneOperatorOn (jointFeasibleSet cfg) μ
      (gamePseudogradient cfg))
    (hF_bdd : ∃ M ≥ 0, ∀ q ∈ jointFeasibleSet cfg, ‖gamePseudogradient cfg q‖ ≤ M)
    (hQ_diam : ∃ D ≥ 0, ∀ q ∈ jointFeasibleSet cfg, ∀ s ∈ jointFeasibleSet cfg, ‖q - s‖ ≤ D) :
    Tendsto (proximalIter cfg hne hcomp hconv θ γ q0) atTop (𝓝 qStar) := by
  obtain ⟨M, hM_nn, hM⟩ := hF_bdd
  obtain ⟨D, hD_nn, hD⟩ := hQ_diam
  let C : ℝ := M + θ * D
  have hC_nn : 0 ≤ C := add_nonneg hM_nn (mul_nonneg hθ.le hD_nn)
  have hθCD_nn : 0 ≤ θ * C * D := mul_nonneg (mul_nonneg hθ.le hC_nn) hD_nn
  let u : ℕ → ℝ := fun t ↦ ‖proximalIter cfg hne hcomp hconv θ γ q0 t - qStar‖ ^ 2
  let α : ℕ → ℝ := fun t ↦ 2 * μ * γ t
  let noise : ℕ → ℝ := fun t ↦ (C ^ 2 + θ * C * D) * γ t ^ 2 + (θ * C * D) * γ (t - 1) ^ 2
  have hα_ns : ¬ Summable α :=
    (hγ_rm.const_mul (by positivity : 0 < 2 * μ)).not_summable
  have hα_le : ∀ᶠ t in atTop, α t ≤ 1 := by
    have hlim : Tendsto α atTop (𝓝 0) := by
      simpa only [α, mul_zero] using hγ_rm.tendsto_zero.const_mul (2 * μ)
    filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one)] with t ht using ht.le
  have hshift_sum : Summable (fun t : ℕ ↦ γ (t - 1) ^ 2) := by
    rw [← summable_nat_add_iff 1]
    simpa only [Nat.add_sub_cancel] using hγ_rm.summable_sq
  have hnoise_sum : Summable noise :=
    (hγ_rm.summable_sq.mul_left (C ^ 2 + θ * C * D)).add (hshift_sum.mul_left (θ * C * D))
  have hnoise_nn : ∀ t, 0 ≤ noise t := fun t ↦
    add_nonneg (mul_nonneg (add_nonneg (sq_nonneg C) hθCD_nn) (sq_nonneg (γ t)))
      (mul_nonneg hθCD_nn (sq_nonneg (γ (t - 1))))
  have hrec : ∀ᶠ t in atTop, u (t + 1) ≤ (1 - α t) * u t + α t * 0 + noise t := by
    filter_upwards [eventually_ge_atTop 1] with t ht
    have hstep := norm_proximalIter_succ_sub_sq_le cfg hne hcomp hconv hθ hγ_pos hq0 hqStar
      hmono hM hD ht
    dsimp only [u, α, noise, C]
    linarith
  have hu_tendsto : Tendsto u atTop (𝓝 0) :=
    ProbabilityTheory.tendsto_zero_of_contraction_perturbation
      (fun t ↦ sq_nonneg _) (fun t ↦ mul_nonneg (by positivity) (hγ_pos t).le) hnoise_nn
      hα_ns hα_le tendsto_const_nhds hnoise_sum hrec
  have hnorm_tendsto :
      Tendsto (fun t ↦ ‖proximalIter cfg hne hcomp hconv θ γ q0 t - qStar‖) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun t ↦ √(u t)) atTop (𝓝 √0) :=
      (Real.continuous_sqrt.tendsto 0).comp hu_tendsto
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_tendsto

/-- Convergence of `Algorithm 1` (`Proposition 2`) using the automatic compactness and
pseudogradient norm bounds established on `jointFeasibleSet cfg`. -/
theorem tendsto_proximalIter (cfg : DsmConfig N H)
    (hne : (jointFeasibleSet cfg).Nonempty)
    (hcomp : IsComplete (jointFeasibleSet cfg))
    (hconv : Convex ℝ (jointFeasibleSet cfg))
    {θ μ : ℝ} {γ : ℕ → ℝ} {q0 qStar : JointProfile N H}
    (hq0 : q0 ∈ jointFeasibleSet cfg)
    (hqStar : GameTheory.IsVariationalInequalitySol (jointFeasibleSet cfg)
      (gamePseudogradient cfg) qStar)
    (hθ : 0 < θ) (hγ_pos : ∀ t, 0 < γ t)
    (hγ_rm : ProbabilityTheory.IsRobbinsMonroStepSize γ)
    (hμ : 0 < μ)
    (hmono : GameTheory.IsStronglyMonotoneOperatorOn (jointFeasibleSet cfg) μ
      (gamePseudogradient cfg)) :
    Tendsto (proximalIter cfg hne hcomp hconv θ γ q0) atTop (𝓝 qStar) :=
  tendsto_proximalIter_of_stronglyMonotone cfg hne hcomp hconv hq0 hqStar hθ hγ_pos hγ_rm
    hμ hmono (exists_norm_gamePseudogradient_le cfg)
    (exists_norm_sub_le_of_mem_jointFeasibleSet cfg)

/-- Convergence of `Algorithm 1` (`Proposition 2`, `prop:convergence_alg_1`) under the price
exponent condition $2 \le N$ and $b_h < 3 + 4 / (N - 1)$ of Proposition 1: from any feasible
initial profile `q0`, the iterates converge to the unique Nash equilibrium of the game. -/
theorem tendsto_proximalIter_of_priceExpB (cfg : DsmConfig N H)
    (hN : 2 ≤ N) (hb : ∀ h, cfg.priceExpB h < 3 + 4 / ((N : ℝ) - 1))
    {θ : ℝ} {γ : ℕ → ℝ} {q0 : JointProfile N H}
    (hq0 : q0 ∈ jointFeasibleSet cfg)
    (hθ : 0 < θ) (hγ_pos : ∀ t, 0 < γ t)
    (hγ_rm : ProbabilityTheory.IsRobbinsMonroStepSize γ) :
    ∃! qStar, IsDsmNashEquilibrium cfg qStar ∧
      Tendsto
        (proximalIter cfg (jointFeasibleSet_nonempty cfg) (jointFeasibleSet_isComplete cfg)
          (jointFeasibleSet_convex cfg) θ γ q0)
        atTop (𝓝 qStar) := by
  obtain ⟨qStar, hqStar_ne, huniq⟩ := existsUnique_isDsmNashEquilibrium cfg hN hb
  obtain ⟨μ, hμ, hmono⟩ := exists_strongMonotoneConst_gamePseudogradient cfg hN hb
  have hqStar_vi :
      GameTheory.IsVariationalInequalitySol (jointFeasibleSet cfg)
        (gamePseudogradient cfg) qStar :=
    (isDsmNashEquilibrium_iff_isVariationalInequalitySol cfg qStar).mp hqStar_ne
  refine ⟨qStar, ⟨hqStar_ne, tendsto_proximalIter cfg (jointFeasibleSet_nonempty cfg)
    (jointFeasibleSet_isComplete cfg) (jointFeasibleSet_convex cfg)
    hq0 hqStar_vi hθ hγ_pos hγ_rm hμ hmono⟩, ?_⟩
  intro q' hq'
  exact huniq q' hq'.1

end Convergence

end

end Papers.arxiv_1306_3383
