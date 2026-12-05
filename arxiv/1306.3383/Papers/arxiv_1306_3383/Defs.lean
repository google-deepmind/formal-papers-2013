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

public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Optimization.GameTheory.ConcaveGame
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Demand Side Management System Model and Aggregative Game Formulation

This module formalizes the system model, instantaneous load billing mechanism, and aggregative
game formulation of Chen, Li, Louie, and Vucetic (`arXiv:1306.3383v1`):

1. **Energy consumption spaces and feasibility constraints**: individual consumption profiles
   `Profile H := EuclideanSpace ℝ (Fin H)` over `H` future time slots, joint strategy profiles
   `JointProfile N H := PiLp 2 (fun _ : Fin N ↦ Profile H)` over `N` consumers, configuration
   data `DsmConfig N H` bundling slot bounds, daily energy requirements, positive minimum slot
   demands, and polynomial price parameters `(a_h, b_h, c_h)` with `a_h > 0`, `b_h ≥ 1`, `c_h ≥ 0`,
   individual feasible sets `individualFeasibleSet cfg n`, and product feasible set
   `jointFeasibleSet cfg`.
2. **Instantaneous load billing, total load billing, PAR, and social welfare**: polynomial slot
   price `slotPrice cfg h L = a_h * L ^ b_h + c_h`, individual instantaneous load bill
   `instantaneousBill cfg n q` and its aggregative representation `aggregativeBill cfg n q_n q_Σ`,
   total load billing `totalLoadBill cfg n q` together with budget-balance equivalence,
   peak-to-average ratio `peakToAverageRatio q`, and social welfare cost `socialWelfareCost cfg q`.
3. **Aggregative Nash equilibrium and pseudogradient operator**: payoff maximization formulation
   `dsmPayoff cfg n q = -instantaneousBill cfg n (WithLp.toLp 2 q)`, Nash equilibrium predicate
   `IsDsmNashEquilibrium cfg qStar`, and component/joint pseudogradient operators
   `slotPseudogradient`, `playerPseudogradient`, and `gamePseudogradient`.

## Main declarations

- `Papers.arxiv_1306_3383.Profile`, `Papers.arxiv_1306_3383.JointProfile`: Euclidean spaces of
  individual and joint energy consumption schedules.
- `Papers.arxiv_1306_3383.DsmConfig`: network parameters, consumption bounds, total energy
  requirements, and polynomial spot-price parameters.
- `Papers.arxiv_1306_3383.individualFeasibleSet`, `Papers.arxiv_1306_3383.jointFeasibleSet`:
  individual and joint feasible energy consumption sets.
- `Papers.arxiv_1306_3383.aggregatedLoad`, `Papers.arxiv_1306_3383.slotPrice`,
  `Papers.arxiv_1306_3383.instantaneousBill`, `Papers.arxiv_1306_3383.aggregativeBill`,
  `Papers.arxiv_1306_3383.totalLoadBill`, `Papers.arxiv_1306_3383.peakToAverageRatio`,
  `Papers.arxiv_1306_3383.socialWelfareCost`: load aggregation, billing, and grid metrics.
- `Papers.arxiv_1306_3383.dsmPayoff`, `Papers.arxiv_1306_3383.IsDsmNashEquilibrium`,
  `Papers.arxiv_1306_3383.slotPseudogradient`, `Papers.arxiv_1306_3383.playerPseudogradient`,
  `Papers.arxiv_1306_3383.gamePseudogradient`: aggregative game payoff, Nash equilibrium, and
  variational inequality pseudogradient operator.

## Source correspondence

Anchored to `sysmodel.tex`, `game.tex`, and `numerical_result.tex`:

- `sysmodel.tex` eq. `(1)`–`(4)`: `Profile`, `JointProfile`, `DsmConfig`,
  `individualFeasibleSet`, `jointFeasibleSet`.
- `sysmodel.tex` eq. `(5)`–`(8)`: `slotPrice`,
  `instantaneousBill`, `totalLoadBill`, `aggregativeBill`, `aggregatedLoad`.
- `game.tex` eq. `(9)`–`(11)`: `dsmPayoff`, `IsDsmNashEquilibrium`, `slotPseudogradient`,
  `playerPseudogradient`, `gamePseudogradient`.
- `numerical_result.tex` eq. `(30)`–`(31)`: `peakToAverageRatio`,
  `socialWelfareCost`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1306_3383

noncomputable section

section SpacesAndConfig

/-- Euclidean space $\mathbb{R}^H$ of a single consumer's energy consumption schedule over `H`
future time slots. -/
abbrev Profile (H : ℕ) := EuclideanSpace ℝ (Fin H)

/-- $\ell^2$-product Euclidean space $(\mathbb{R}^H)^N$ of joint energy consumption profiles across
`N` consumers. -/
abbrev JointProfile (N H : ℕ) := PiLp 2 (fun _ : Fin N ↦ Profile H)

/-- Parameters of a demand side management network with `N` consumers and `H` time slots,
encoding per-slot consumption bounds, daily energy requirements, positive baseline demand, and
polynomial instantaneous price coefficients $p_h(L) = a_h L^{b_h} + c_h$. -/
@[ext]
structure DsmConfig (N H : ℕ) where
  /-- Minimum energy consumption $q_n^{h,\min}$ of consumer `n` in slot `h`. -/
  qMin : Fin N → Fin H → ℝ
  /-- Maximum energy consumption $q_n^{h,\max}$ of consumer `n` in slot `h`. -/
  qMax : Fin N → Fin H → ℝ
  /-- Total energy requirement $E_n$ of consumer `n` across all `H` time slots. -/
  totalEnergy : Fin N → ℝ
  /-- Leading coefficient $a_h > 0$ of the slot-`h` polynomial price function. -/
  priceCoeffA : Fin H → ℝ
  /-- Exponent parameter $b_h \ge 1$ of the slot-`h` polynomial price function. -/
  priceExpB : Fin H → ℝ
  /-- Base price offset $c_h \ge 0$ of the slot-`h` polynomial price function. -/
  priceBaseC : Fin H → ℝ
  /-- Nonnegativity of every minimum consumption bound. -/
  nonneg_qMin : ∀ n h, 0 ≤ qMin n h
  /-- Ordering $q_n^{h,\min} \le q_n^{h,\max}$ in every slot. -/
  qMin_le_qMax : ∀ n h, qMin n h ≤ qMax n h
  /-- Feasibility of total energy requirement $E_n$ within slot-bound sums. -/
  totalEnergy_mem_Icc : ∀ n, (∑ h, qMin n h) ≤ totalEnergy n ∧ totalEnergy n ≤ ∑ h, qMax n h
  /-- Strict positivity of aggregate minimum demand in every slot. -/
  pos_sum_qMin : ∀ h, 0 < ∑ n, qMin n h
  /-- Positivity of leading price coefficients $a_h > 0$. -/
  pos_priceCoeffA : ∀ h, 0 < priceCoeffA h
  /-- Convexity exponent condition $b_h \ge 1$. -/
  one_le_priceExpB : ∀ h, 1 ≤ priceExpB h
  /-- Nonnegativity of base price offsets $c_h \ge 0$. -/
  nonneg_priceBaseC : ∀ h, 0 ≤ priceBaseC h

end SpacesAndConfig

section FeasibleSets

variable {N H : ℕ}

/-- Individual feasible energy consumption set $\mathcal{Q}_n \subseteq \mathbb{R}^H$ of consumer
`n`, consisting of profiles summing to $E_n$ and lying in $[q_n^{h,\min}, q_n^{h,\max}]$ in every
slot `h`. -/
def individualFeasibleSet (cfg : DsmConfig N H) (n : Fin N) : Set (Profile H) :=
  {qn : Profile H | (∑ h, qn h) = cfg.totalEnergy n ∧
    ∀ h, qn h ∈ Set.Icc (cfg.qMin n h) (cfg.qMax n h)}

/-- Definitional unfolding of `individualFeasibleSet`. -/
theorem individualFeasibleSet_def (cfg : DsmConfig N H) (n : Fin N) :
    individualFeasibleSet cfg n =
      {qn : Profile H | (∑ h, qn h) = cfg.totalEnergy n ∧
        ∀ h, qn h ∈ Set.Icc (cfg.qMin n h) (cfg.qMax n h)} :=
  rfl

/-- Membership characterization for `individualFeasibleSet`. -/
@[simp, grind =]
theorem mem_individualFeasibleSet_iff {cfg : DsmConfig N H} {n : Fin N} {qn : Profile H} :
    qn ∈ individualFeasibleSet cfg n ↔
      (∑ h, qn h) = cfg.totalEnergy n ∧ ∀ h, cfg.qMin n h ≤ qn h ∧ qn h ≤ cfg.qMax n h :=
  Iff.rfl

/-- Joint feasible energy consumption set $\mathcal{Q} = \mathcal{Q}_1 \times \dots \times
\mathcal{Q}_N$ embedded into `JointProfile N H`. -/
def jointFeasibleSet (cfg : DsmConfig N H) : Set (JointProfile N H) :=
  GameTheory.piLpStrategySet (individualFeasibleSet cfg)

/-- Definitional unfolding of `jointFeasibleSet`. -/
theorem jointFeasibleSet_def (cfg : DsmConfig N H) :
    jointFeasibleSet cfg = GameTheory.piLpStrategySet (individualFeasibleSet cfg) :=
  rfl

/-- Membership characterization for `jointFeasibleSet`. -/
@[simp, grind =]
theorem mem_jointFeasibleSet_iff {cfg : DsmConfig N H} {q : JointProfile N H} :
    q ∈ jointFeasibleSet cfg ↔ ∀ n, q n ∈ individualFeasibleSet cfg n :=
  Iff.rfl

/-- Nonnegativity of every coordinate of a feasible individual profile. -/
theorem nonneg_apply_of_mem_individualFeasibleSet {cfg : DsmConfig N H} {n : Fin N}
    {qn : Profile H} (hqn : qn ∈ individualFeasibleSet cfg n) (h : Fin H) : 0 ≤ qn h :=
  (cfg.nonneg_qMin n h).trans ((mem_individualFeasibleSet_iff.mp hqn).2 h).1

/-- Strict positivity of the total load in slot `h` for any joint profile whose coordinates are
bounded below by `cfg.qMin`. -/
theorem pos_sum_of_qMin_le {cfg : DsmConfig N H} {q : JointProfile N H}
    (hq : ∀ n h, cfg.qMin n h ≤ q n h) (h : Fin H) : 0 < ∑ n, q n h :=
  (cfg.pos_sum_qMin h).trans_le (Finset.sum_le_sum fun n _ ↦ hq n h)

end FeasibleSets

section BillingAndMetrics

variable {N H : ℕ}

/-- Aggregated energy consumption profile $\mathbf{q}_\Sigma = \sum_{m=1}^N \mathbf{q}_m$ across
all consumers. -/
def aggregatedLoad (q : JointProfile N H) : Profile H :=
  ∑ m, q m

/-- Definitional unfolding of `aggregatedLoad`. -/
theorem aggregatedLoad_def (q : JointProfile N H) :
    aggregatedLoad q = ∑ m, q m :=
  rfl

/-- Coordinate evaluation of `aggregatedLoad`. -/
@[simp, grind =]
theorem aggregatedLoad_apply (q : JointProfile N H) (h : Fin H) :
    aggregatedLoad q h = ∑ m, q m h := by
  simp [aggregatedLoad_def]

/-- Strict positivity of `aggregatedLoad q h` on `jointFeasibleSet cfg`. -/
theorem pos_aggregatedLoad_of_mem_jointFeasibleSet {cfg : DsmConfig N H} {q : JointProfile N H}
    (hq : q ∈ jointFeasibleSet cfg) (h : Fin H) : 0 < aggregatedLoad q h := by
  rw [aggregatedLoad_apply]
  exact pos_sum_of_qMin_le (fun n k ↦ ((mem_individualFeasibleSet_iff.mp (hq n)).2 k).1) h

/-- Polynomial energy price $p_h(L) = a_h L^{b_h} + c_h$ in time slot `h`. -/
def slotPrice (cfg : DsmConfig N H) (h : Fin H) (load : ℝ) : ℝ :=
  cfg.priceCoeffA h * load ^ cfg.priceExpB h + cfg.priceBaseC h

/-- Definitional unfolding of `slotPrice`. -/
theorem slotPrice_def (cfg : DsmConfig N H) (h : Fin H) (load : ℝ) :
    slotPrice cfg h load = cfg.priceCoeffA h * load ^ cfg.priceExpB h + cfg.priceBaseC h :=
  rfl

/-- Evaluation of `slotPrice`. -/
@[simp, grind =]
theorem slotPrice_apply (cfg : DsmConfig N H) (h : Fin H) (load : ℝ) :
    slotPrice cfg h load = cfg.priceCoeffA h * load ^ cfg.priceExpB h + cfg.priceBaseC h :=
  rfl

/-- Strict positivity of `slotPrice` for positive load. -/
theorem pos_slotPrice (cfg : DsmConfig N H) (h : Fin H) {load : ℝ} (hload : 0 < load) :
    0 < slotPrice cfg h load := by
  rw [slotPrice_apply]
  have hpow : 0 < load ^ cfg.priceExpB h := Real.rpow_pos_of_pos hload _
  have hmul : 0 < cfg.priceCoeffA h * load ^ cfg.priceExpB h :=
    mul_pos (cfg.pos_priceCoeffA h) hpow
  linarith [cfg.nonneg_priceBaseC h]

/-- Instantaneous load billing cost $\mathcal{B}_n(\mathbf{q}_n, \mathbf{q}_{-n}) =
\sum_{h=1}^H p_h(\sum_{m=1}^N q_m^h) q_n^h$ for consumer `n`. -/
def instantaneousBill (cfg : DsmConfig N H) (n : Fin N) (q : JointProfile N H) : ℝ :=
  ∑ h, slotPrice cfg h (∑ m, q m h) * q n h

/-- Definitional unfolding of `instantaneousBill`. -/
theorem instantaneousBill_def (cfg : DsmConfig N H) (n : Fin N) (q : JointProfile N H) :
    instantaneousBill cfg n q = ∑ h, slotPrice cfg h (∑ m, q m h) * q n h :=
  rfl

/-- Evaluation of `instantaneousBill`. -/
@[simp, grind =]
theorem instantaneousBill_apply (cfg : DsmConfig N H) (n : Fin N) (q : JointProfile N H) :
    instantaneousBill cfg n q = ∑ h, slotPrice cfg h (∑ m, q m h) * q n h :=
  rfl

/-- Aggregative form $\mathcal{B}_n(\mathbf{q}_n, \mathbf{q}_\Sigma) =
\sum_{h=1}^H p_h(q_\Sigma^h) q_n^h$ of consumer `n`'s instantaneous load bill. -/
def aggregativeBill (cfg : DsmConfig N H) (qn qSigma : Profile H) : ℝ :=
  ∑ h, slotPrice cfg h (qSigma h) * qn h

/-- Definitional unfolding of `aggregativeBill`. -/
theorem aggregativeBill_def (cfg : DsmConfig N H) (qn qSigma : Profile H) :
    aggregativeBill cfg qn qSigma = ∑ h, slotPrice cfg h (qSigma h) * qn h :=
  rfl

/-- Evaluation of `aggregativeBill`. -/
@[simp, grind =]
theorem aggregativeBill_apply (cfg : DsmConfig N H) (qn qSigma : Profile H) :
    aggregativeBill cfg qn qSigma = ∑ h, slotPrice cfg h (qSigma h) * qn h :=
  rfl

/-- Equivalence between `instantaneousBill` and `aggregativeBill` evaluated at
`aggregatedLoad q`. -/
theorem instantaneousBill_eq_aggregativeBill (cfg : DsmConfig N H) (n : Fin N)
    (q : JointProfile N H) :
    instantaneousBill cfg n q = aggregativeBill cfg (q n) (aggregatedLoad q) := by
  simp [instantaneousBill_apply, aggregativeBill_apply, aggregatedLoad_apply]

/-- Total load billing benchmark $\mathcal{B}_n^{\mathrm{TLB}}(\mathbf{q}) =
\frac{E_n}{\sum_{m=1}^N E_m} \sum_{h=1}^H p_h(q_\Sigma^h) q_\Sigma^h$. -/
def totalLoadBill (cfg : DsmConfig N H) (n : Fin N) (q : JointProfile N H) : ℝ :=
  (cfg.totalEnergy n / ∑ m, cfg.totalEnergy m) *
    ∑ h, slotPrice cfg h (aggregatedLoad q h) * aggregatedLoad q h

/-- Definitional unfolding of `totalLoadBill`. -/
theorem totalLoadBill_def (cfg : DsmConfig N H) (n : Fin N) (q : JointProfile N H) :
    totalLoadBill cfg n q =
      (cfg.totalEnergy n / ∑ m, cfg.totalEnergy m) *
        ∑ h, slotPrice cfg h (aggregatedLoad q h) * aggregatedLoad q h :=
  rfl

/-- Evaluation of `totalLoadBill`. -/
@[simp, grind =]
theorem totalLoadBill_apply (cfg : DsmConfig N H) (n : Fin N) (q : JointProfile N H) :
    totalLoadBill cfg n q =
      (cfg.totalEnergy n / ∑ m, cfg.totalEnergy m) *
        ∑ h, slotPrice cfg h (aggregatedLoad q h) * aggregatedLoad q h :=
  rfl

/-- Social welfare cost $\sum_{n=1}^N \mathcal{B}_n(\mathbf{q})$ across all consumers. -/
def socialWelfareCost (cfg : DsmConfig N H) (q : JointProfile N H) : ℝ :=
  ∑ n, instantaneousBill cfg n q

/-- Definitional unfolding of `socialWelfareCost`. -/
theorem socialWelfareCost_def (cfg : DsmConfig N H) (q : JointProfile N H) :
    socialWelfareCost cfg q = ∑ n, instantaneousBill cfg n q :=
  rfl

/-- Evaluation of `socialWelfareCost`. -/
@[simp, grind =]
theorem socialWelfareCost_apply (cfg : DsmConfig N H) (q : JointProfile N H) :
    socialWelfareCost cfg q = ∑ n, instantaneousBill cfg n q :=
  rfl

/-- Total instantaneous bill across all consumers equals the total grid energy cost
$\sum_{h=1}^H p_h(q_\Sigma^h) q_\Sigma^h$. -/
theorem socialWelfareCost_eq_sum_slotPrice_mul_aggregatedLoad (cfg : DsmConfig N H)
    (q : JointProfile N H) :
    socialWelfareCost cfg q = ∑ h, slotPrice cfg h (aggregatedLoad q h) * aggregatedLoad q h := by
  rw [socialWelfareCost_apply]
  simp only [instantaneousBill_apply, aggregatedLoad_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [← Finset.mul_sum]

/-- Budget balance: when $\sum_m E_m \ne 0$, total load billing and instantaneous load billing
recover the exact same total grid revenue. -/
theorem sum_totalLoadBill_eq_socialWelfareCost (cfg : DsmConfig N H)
    (hE : (∑ m, cfg.totalEnergy m) ≠ 0) (q : JointProfile N H) :
    (∑ n, totalLoadBill cfg n q) = socialWelfareCost cfg q := by
  simp only [totalLoadBill_apply, ← Finset.sum_mul, ← Finset.sum_div, div_self hE, one_mul]
  exact (socialWelfareCost_eq_sum_slotPrice_mul_aggregatedLoad cfg q).symm

/-- Peak-to-average ratio $\mathrm{PAR}(\mathbf{q}) =
\frac{H \max_{h \in \mathcal{H}} q_\Sigma^h}{\sum_{h=1}^H q_\Sigma^h}$ of the aggregated load. -/
def peakToAverageRatio (q : JointProfile N H) : ℝ :=
  ((H : ℝ) * sSup (Set.range fun h : Fin H ↦ aggregatedLoad q h)) / ∑ h, aggregatedLoad q h

/-- Definitional unfolding of `peakToAverageRatio`. -/
theorem peakToAverageRatio_def (q : JointProfile N H) :
    peakToAverageRatio q =
      ((H : ℝ) * sSup (Set.range fun h : Fin H ↦ aggregatedLoad q h)) / ∑ h, aggregatedLoad q h :=
  rfl

end BillingAndMetrics

section GameAndPseudogradient

variable {N H : ℕ}

/-- Payoff function $u_n(\mathbf{q}) = -\mathcal{B}_n(\mathbf{q})$ for consumer `n` in the
non-cooperative aggregative DSM game, so maximizing $u_n$ is equivalent to minimizing cost
$\mathcal{B}_n$. -/
def dsmPayoff (cfg : DsmConfig N H) (n : Fin N) (q : Fin N → Profile H) : ℝ :=
  -instantaneousBill cfg n (WithLp.toLp 2 q)

/-- Definitional unfolding of `dsmPayoff`. -/
theorem dsmPayoff_def (cfg : DsmConfig N H) (n : Fin N) (q : Fin N → Profile H) :
    dsmPayoff cfg n q = -instantaneousBill cfg n (WithLp.toLp 2 q) :=
  rfl

/-- Evaluation of `dsmPayoff`. -/
@[simp, grind =]
theorem dsmPayoff_apply (cfg : DsmConfig N H) (n : Fin N) (q : Fin N → Profile H) :
    dsmPayoff cfg n q = -instantaneousBill cfg n (WithLp.toLp 2 q) :=
  rfl

/-- Pure Nash equilibrium of the DSM aggregative game $\mathcal{G} = \langle \mathcal{N},
\{\mathcal{Q}_n\}, \{\mathcal{B}_n\} \rangle$, expressed via `GameTheory.IsNashEquilibriumOn`
with negated cost payoffs. -/
def IsDsmNashEquilibrium (cfg : DsmConfig N H) (qStar : JointProfile N H) : Prop :=
  GameTheory.IsNashEquilibriumOn (individualFeasibleSet cfg) (dsmPayoff cfg) (WithLp.ofLp qStar)

/-- Definitional unfolding of `IsDsmNashEquilibrium`. -/
theorem isDsmNashEquilibrium_def (cfg : DsmConfig N H) (qStar : JointProfile N H) :
    IsDsmNashEquilibrium cfg qStar =
      GameTheory.IsNashEquilibriumOn (individualFeasibleSet cfg) (dsmPayoff cfg)
        (WithLp.ofLp qStar) :=
  rfl

/-- Cost-minimization characterization of `IsDsmNashEquilibrium`: `qStar` is feasible and no
consumer `n` can strictly reduce `instantaneousBill cfg n` by deviating unilaterally in
`individualFeasibleSet cfg n`. -/
theorem isDsmNashEquilibrium_iff {cfg : DsmConfig N H} {qStar : JointProfile N H} :
    IsDsmNashEquilibrium cfg qStar ↔
      qStar ∈ jointFeasibleSet cfg ∧
        ∀ (n : Fin N) (yn : Profile H), yn ∈ individualFeasibleSet cfg n →
          instantaneousBill cfg n qStar ≤
            instantaneousBill cfg n (WithLp.toLp 2 (Function.update (WithLp.ofLp qStar) n yn)) := by
  rw [isDsmNashEquilibrium_def, GameTheory.isNashEquilibriumOn_iff, mem_jointFeasibleSet_iff]
  simp only [dsmPayoff_apply, neg_le_neg_iff]

/-- Slot-`h` partial derivative
$f_n^h(q_n^h, q_\Sigma^h) = a_h (q_\Sigma^h)^{b_h - 1}(b_h q_n^h + q_\Sigma^h) + c_h$
of consumer `n`'s energy cost with respect to $q_n^h$. -/
def slotPseudogradient (cfg : DsmConfig N H) (h : Fin H) (qnh qSigmaH : ℝ) : ℝ :=
  cfg.priceCoeffA h * qSigmaH ^ (cfg.priceExpB h - 1) * (cfg.priceExpB h * qnh + qSigmaH) +
    cfg.priceBaseC h

/-- Definitional unfolding of `slotPseudogradient`. -/
theorem slotPseudogradient_def (cfg : DsmConfig N H) (h : Fin H) (qnh qSigmaH : ℝ) :
    slotPseudogradient cfg h qnh qSigmaH =
      cfg.priceCoeffA h * qSigmaH ^ (cfg.priceExpB h - 1) * (cfg.priceExpB h * qnh + qSigmaH) +
        cfg.priceBaseC h :=
  rfl

/-- Evaluation of `slotPseudogradient`. -/
@[simp, grind =]
theorem slotPseudogradient_apply (cfg : DsmConfig N H) (h : Fin H) (qnh qSigmaH : ℝ) :
    slotPseudogradient cfg h qnh qSigmaH =
      cfg.priceCoeffA h * qSigmaH ^ (cfg.priceExpB h - 1) * (cfg.priceExpB h * qnh + qSigmaH) +
        cfg.priceBaseC h :=
  rfl

/-- Player pseudogradient mapping $\mathbf{F}_n(\mathbf{q}_n, \mathbf{q}_\Sigma) =
\nabla_{\mathbf{q}_n}\mathcal{B}_n(\mathbf{q}_n, \mathbf{q}_\Sigma) \in \mathbb{R}^H$. -/
def playerPseudogradient (cfg : DsmConfig N H) (qn qSigma : Profile H) : Profile H :=
  WithLp.toLp 2 (fun h ↦ slotPseudogradient cfg h (qn h) (qSigma h))

/-- Definitional unfolding of `playerPseudogradient`. -/
theorem playerPseudogradient_def (cfg : DsmConfig N H) (qn qSigma : Profile H) :
    playerPseudogradient cfg qn qSigma =
      WithLp.toLp 2 (fun h ↦ slotPseudogradient cfg h (qn h) (qSigma h)) :=
  rfl

/-- Coordinate evaluation of `playerPseudogradient`. -/
@[simp, grind =]
theorem playerPseudogradient_apply (cfg : DsmConfig N H) (qn qSigma : Profile H) (h : Fin H) :
    playerPseudogradient cfg qn qSigma h = slotPseudogradient cfg h (qn h) (qSigma h) :=
  rfl

/-- Joint pseudogradient operator $\mathbf{F}(\mathbf{q}) =
(\mathbf{F}_n(\mathbf{q}_n, \mathbf{q}_\Sigma))_{n=1}^N$ on `JointProfile N H`. -/
def gamePseudogradient (cfg : DsmConfig N H) (q : JointProfile N H) : JointProfile N H :=
  WithLp.toLp 2 (fun n ↦ playerPseudogradient cfg (q n) (aggregatedLoad q))

/-- Definitional unfolding of `gamePseudogradient`. -/
theorem gamePseudogradient_def (cfg : DsmConfig N H) (q : JointProfile N H) :
    gamePseudogradient cfg q =
      WithLp.toLp 2 (fun n ↦ playerPseudogradient cfg (q n) (aggregatedLoad q)) :=
  rfl

/-- Player-block evaluation of `gamePseudogradient`. -/
@[simp, grind =]
theorem gamePseudogradient_apply (cfg : DsmConfig N H) (q : JointProfile N H) (n : Fin N) :
    gamePseudogradient cfg q n = playerPseudogradient cfg (q n) (aggregatedLoad q) :=
  rfl

/-- Coordinatewise projection of an estimated aggregate load profile `y : Profile H` onto the
feasible aggregate load box $\prod_{h=1}^H [\sum_m q_m^{h,\min}, \sum_m q_m^{h,\max}]$. -/
def clampAggLoad (cfg : DsmConfig N H) (y : Profile H) : Profile H :=
  WithLp.toLp 2 (fun h ↦ max (∑ m, cfg.qMin m h) (min (∑ m, cfg.qMax m h) (y h)))

/-- Coordinate evaluation of `clampAggLoad`. -/
@[simp, grind =]
theorem clampAggLoad_apply (cfg : DsmConfig N H) (y : Profile H) (h : Fin H) :
    clampAggLoad cfg y h = max (∑ m, cfg.qMin m h) (min (∑ m, cfg.qMax m h) (y h)) :=
  rfl

/-- Every coordinate of `clampAggLoad cfg y` lies in the feasible aggregate load interval
$[\sum_m q_m^{h,\min}, \sum_m q_m^{h,\max}]$. -/
theorem mem_box_clampAggLoad (cfg : DsmConfig N H) (y : Profile H) (h : Fin H) :
    (∑ m, cfg.qMin m h) ≤ clampAggLoad cfg y h ∧ clampAggLoad cfg y h ≤ ∑ m, cfg.qMax m h := by
  have hmin_le_max : (∑ m, cfg.qMin m h) ≤ ∑ m, cfg.qMax m h :=
    Finset.sum_le_sum fun m _ ↦ cfg.qMin_le_qMax m h
  exact ⟨le_max_left _ _, max_le hmin_le_max (min_le_left _ _)⟩

/-- `clampAggLoad cfg` acts as the identity on `aggregatedLoad q` for every feasible profile
`q ∈ jointFeasibleSet cfg`. -/
theorem clampAggLoad_aggregatedLoad {cfg : DsmConfig N H} {q : JointProfile N H}
    (hq : q ∈ jointFeasibleSet cfg) :
    clampAggLoad cfg (aggregatedLoad q) = aggregatedLoad q := by
  ext h
  rw [aggregatedLoad_apply]
  have hlo : (∑ m, cfg.qMin m h) ≤ ∑ m, q m h :=
    Finset.sum_le_sum fun m _ ↦ ((mem_individualFeasibleSet_iff.mp (hq m)).2 h).1
  have hhi : (∑ m, q m h) ≤ ∑ m, cfg.qMax m h :=
    Finset.sum_le_sum fun m _ ↦ ((mem_individualFeasibleSet_iff.mp (hq m)).2 h).2
  simp [min_eq_right hhi, max_eq_right hlo]

/-- `clampAggLoad cfg` is globally `1`-Lipschitz on `Profile H`. -/
theorem norm_clampAggLoad_sub_le (cfg : DsmConfig N H) (y₁ y₂ : Profile H) :
    ‖clampAggLoad cfg y₁ - clampAggLoad cfg y₂‖ ≤ ‖y₁ - y₂‖ := by
  have hsq : ‖clampAggLoad cfg y₁ - clampAggLoad cfg y₂‖ ^ 2 ≤ ‖y₁ - y₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun h _ ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    simp only [PiLp.sub_apply, clampAggLoad_apply]
    set a := ∑ m, cfg.qMin m h
    set b := ∑ m, cfg.qMax m h
    have hab : a ≤ b := Finset.sum_le_sum fun m _ ↦ cfg.qMin_le_qMax m h
    have hcoord : |max a (min b (y₁ h)) - max a (min b (y₂ h))| ≤ |y₁ h - y₂ h| := by
      rw [abs_le]
      constructor
      · have h1 : min b (y₂ h) ≤ max a (min b (y₂ h)) := le_max_right _ _
        have h2 : a ≤ max a (min b (y₁ h)) := le_max_left _ _
        have h3 : min b (y₁ h) ≤ max a (min b (y₁ h)) := le_max_right _ _
        rcases le_total b (y₁ h) with hb1 | hb1 <;>
          rcases le_total b (y₂ h) with hb2 | hb2 <;>
          rcases le_total a (y₁ h) with ha1 | ha1 <;>
          rcases le_total a (y₂ h) with ha2 | ha2 <;>
          simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, *] at * <;>
          linarith [abs_nonneg (y₁ h - y₂ h), neg_abs_le (y₁ h - y₂ h), le_abs_self (y₁ h - y₂ h)]
      · rcases le_total b (y₁ h) with hb1 | hb1 <;>
          rcases le_total b (y₂ h) with hb2 | hb2 <;>
          rcases le_total a (y₁ h) with ha1 | ha1 <;>
          rcases le_total a (y₂ h) with ha2 | ha2 <;>
          simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, *] at * <;>
          linarith [abs_nonneg (y₁ h - y₂ h), neg_abs_le (y₁ h - y₂ h), le_abs_self (y₁ h - y₂ h)]
    exact sq_le_sq.mpr (by simpa [abs_abs] using hcoord)
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (y₁ - y₂))]
  exact Real.sqrt_le_sqrt hsq

end GameAndPseudogradient

end

end Papers.arxiv_1306_3383
