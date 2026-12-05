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

public import Papers.arxiv_1306_3383.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure

import PaperLib.Probability.Martingale.VanRyzin
import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.StrongLaw

/-!
# Distributed Asynchronous Gossip-Based Aggregative Game Algorithm (Algorithm 3 & Proposition 4)

This module formalizes Section VI (`Algorithm 3` and `Proposition 4`, `prop:convergence_gossip_alg`)
of Chen, Li, Louie, and Vucetic (`arXiv:1306.3383v1`):

1. **Discrete-time pairwise gossip probability space (`algorithm_3.tex:29`)**:
   - Directed edges `GossipEdge G := {e : Fin N × Fin N // G.Adj e.1 e.2}` of a connected
     communication graph `G : SimpleGraph (Fin N)` with `2 ≤ N`.
   - Uniform-neighbor edge selection weights `gossipEdgeWeight G e = 1 / (N * G.degree e.1.1)`,
     one-step probability distribution `gossipStepPMF` / `gossipStepMeasure`, infinite-horizon
     i.i.d. trajectory probability space `gossipMeasure G hN hconn`, and positive vertex
     participation probabilities `gossipVertexProb G n`.
2. **Algorithm 3 asynchronous gossip iteration (`algorithm_3.tex:7-27`)**:
   - Consumer-local update counter `gossipUpdateCount ω n t`, uncoordinated reciprocal step size
     `gossipStepSize ω n t = 1 / gossipUpdateCount ω n (t + 1)`, single-step transition
     `asyncGossipStep`, and trajectory `asyncGossipIter`.
   - Pathwise feasibility preservation (`asyncGossipIter_fst_mem_jointFeasibleSet`) and exact
     conservation of the average load estimator sum (`sum_asyncGossipIter_snd_eq_aggregatedLoad`).
3. **Almost-sure convergence to the unique Nash equilibrium (`prop:convergence_gossip_alg`)**:
   - `ae_tendsto_asyncGossipIter_of_stronglyMonotone`: when `2 ≤ N`, `G.Connected`, and
     `gamePseudogradient cfg` is strongly monotone on `jointFeasibleSet cfg` with unique
     variational inequality solution `qStar`, the iterates `(asyncGossipIter ... ω t).1` converge
     to `qStar` almost surely under `gossipMeasure G hN hconn`.

## Main declarations

- `Papers.arxiv_1306_3383.GossipEdge`, `Papers.arxiv_1306_3383.gossipEdgeWeight`,
  `Papers.arxiv_1306_3383.gossipStepPMF`, `Papers.arxiv_1306_3383.gossipStepMeasure`,
  `Papers.arxiv_1306_3383.gossipMeasure`, `Papers.arxiv_1306_3383.gossipVertexProb`:
  discrete-time pairwise gossip probability model on a connected communication graph.
- `Papers.arxiv_1306_3383.gossipUpdateCount`, `Papers.arxiv_1306_3383.gossipStepSize`,
  `Papers.arxiv_1306_3383.asyncGossipStep`, `Papers.arxiv_1306_3383.asyncGossipIter`:
  Algorithm 3 asynchronous gossip update rule and uncoordinated frequency-based step sizes.
- `Papers.arxiv_1306_3383.asyncGossipIter_fst_mem_jointFeasibleSet`,
  `Papers.arxiv_1306_3383.sum_asyncGossipIter_snd_eq_aggregatedLoad`: deterministic pathwise
  feasibility and load-estimator conservation invariants.
- `Papers.arxiv_1306_3383.ae_tendsto_asyncGossipIter_of_stronglyMonotone`: almost-sure
  convergence of Algorithm 3 to the unique Nash equilibrium (`Proposition 4`).

## Source correspondence

Anchored to `algorithm_3.tex`:

- `algorithm_3.tex:29`: `GossipEdge`, `gossipEdgeWeight`, `gossipStepPMF`, `gossipStepMeasure`,
  `gossipMeasure`, `gossipVertexProb`.
- `algorithm_3.tex:7-27` (`Algorithm 3`): `gossipUpdateCount`, `gossipStepSize`,
  `asyncGossipStep`, `asyncGossipIter`, `asyncGossipIter_fst_mem_jointFeasibleSet`,
  `sum_asyncGossipIter_snd_eq_aggregatedLoad`.
- `algorithm_3.tex:32-34` (`Proposition 4`):
  `ae_tendsto_asyncGossipIter_of_stronglyMonotone`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1306_3383

noncomputable section

section GossipProbabilitySpace

variable {N : ℕ}

/-- Directed communication edges `(i, j)` of an undirected graph `G : SimpleGraph (Fin N)` along
which pairwise gossip exchanges occur. -/
abbrev GossipEdge (G : SimpleGraph (Fin N)) :=
  {e : Fin N × Fin N // G.Adj e.1 e.2}

/-- Selection probability `1 / (N * deg_G(i))` of a directed edge `e = (i, j)` under uniform
Poisson clock ticks and uniform neighbor selection. -/
@[expose] def gossipEdgeWeight (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (e : GossipEdge G) : ℝ :=
  1 / ((N : ℝ) * (G.degree e.1.1 : ℝ))

/-- Definitional unfolding of `gossipEdgeWeight`. -/
theorem gossipEdgeWeight_def (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (e : GossipEdge G) :
    gossipEdgeWeight G e = 1 / ((N : ℝ) * (G.degree e.1.1 : ℝ)) :=
  rfl

/-- Every vertex in a connected graph on `2 ≤ N` vertices has strictly positive degree. -/
theorem pos_degree_of_connected {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (hN : 2 ≤ N) (hconn : G.Connected) (i : Fin N) :
    0 < G.degree i := by
  have h1 : 1 < Fintype.card (Fin N) := by simp; omega
  obtain ⟨j, hij⟩ := Fintype.exists_ne_of_one_lt_card h1 i
  obtain ⟨p⟩ := hconn i j
  rcases p with _ | ⟨hadj, _⟩
  · exact (hij rfl).elim
  · exact Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset i _).mpr hadj⟩

/-- Every directed edge in a connected graph on `2 ≤ N` vertices has strictly positive selection
weight. -/
theorem pos_gossipEdgeWeight {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (hN : 2 ≤ N) (hconn : G.Connected) (e : GossipEdge G) :
    0 < gossipEdgeWeight G e := by
  rw [gossipEdgeWeight_def]
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hd_pos : (0 : ℝ) < G.degree e.1.1 :=
    Nat.cast_pos.mpr (pos_degree_of_connected hN hconn e.1.1)
  positivity

/-- The directed edge weights `gossipEdgeWeight G e` sum to `1` over all `e : GossipEdge G`. -/
theorem sum_gossipEdgeWeight_eq_one {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (hN : 2 ≤ N) (hconn : G.Connected) :
    ∑ e : GossipEdge G, gossipEdgeWeight G e = 1 := by
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have hsub :
      ∑ e : GossipEdge G, gossipEdgeWeight G e =
        ∑ p : Fin N × Fin N, if G.Adj p.1 p.2 then 1 / ((N : ℝ) * (G.degree p.1 : ℝ)) else 0 := by
    simp only [gossipEdgeWeight_def]
    rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin N × Fin N ↦ G.Adj p.1 p.2)
      (fun p ↦ by simp) (fun p ↦ 1 / ((N : ℝ) * (G.degree p.1 : ℝ)))]
    rw [Finset.sum_filter]
  rw [hsub, Fintype.sum_prod_type]
  have hrow : ∀ i : Fin N,
      (∑ j : Fin N, if G.Adj i j then 1 / ((N : ℝ) * (G.degree i : ℝ)) else 0) =
        1 / (N : ℝ) := by
    intro i
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun j : Fin N ↦ G.Adj i j)).card = G.degree i := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1
      ext j
      simp [SimpleGraph.mem_neighborFinset]
    have hd_ne : (G.degree i : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pos_degree_of_connected hN hconn i).ne'
    rw [hcard]
    field_simp [hN_ne, hd_ne]
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN_ne]

/-- One-step probability mass function selecting a directed gossip edge `e : GossipEdge G`. -/
def gossipStepPMF (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hN : 2 ≤ N) (hconn : G.Connected) : PMF (GossipEdge G) :=
  PMF.ofFintype (fun e ↦ ENNReal.ofReal (gossipEdgeWeight G e)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ ↦ (pos_gossipEdgeWeight hN hconn e).le),
      sum_gossipEdgeWeight_eq_one hN hconn, ENNReal.ofReal_one])

/-- One-step probability measure on `GossipEdge G` induced by `gossipStepPMF`. -/
def gossipStepMeasure (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hN : 2 ≤ N) (hconn : G.Connected) : Measure (GossipEdge G) :=
  (gossipStepPMF G hN hconn).toMeasure

instance instIsProbabilityMeasureGossipStepMeasure (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hN : 2 ≤ N) (hconn : G.Connected) :
    MeasureTheory.IsProbabilityMeasure (gossipStepMeasure G hN hconn) :=
  PMF.toMeasure.isProbabilityMeasure _

/-- Infinite-horizon i.i.d. pairwise gossip trajectory probability measure on `ℕ → GossipEdge G`. -/
def gossipMeasure (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hN : 2 ≤ N) (hconn : G.Connected) : Measure (ℕ → GossipEdge G) :=
  MeasureTheory.Measure.infinitePi (fun _ ↦ gossipStepMeasure G hN hconn)

/-- Definitional unfolding of `gossipMeasure`. -/
theorem gossipMeasure_def (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hN : 2 ≤ N) (hconn : G.Connected) :
    gossipMeasure G hN hconn =
      MeasureTheory.Measure.infinitePi (fun _ ↦ gossipStepMeasure G hN hconn) := by
  unfold gossipMeasure
  rfl

instance instIsProbabilityMeasureGossipMeasure (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hN : 2 ≤ N) (hconn : G.Connected) :
    MeasureTheory.IsProbabilityMeasure (gossipMeasure G hN hconn) := by
  unfold gossipMeasure
  infer_instance

/-- Marginal probability `p_n` that consumer `n` participates in a gossip exchange at a given
step (`n ∈ {I^t, J^t}`). -/
@[expose] def gossipVertexProb (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (n : Fin N) : ℝ :=
  ∑ e : GossipEdge G, if n = e.1.1 ∨ n = e.1.2 then gossipEdgeWeight G e else 0

/-- Definitional unfolding of `gossipVertexProb`. -/
theorem gossipVertexProb_def (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (n : Fin N) :
    gossipVertexProb G n =
      ∑ e : GossipEdge G, if n = e.1.1 ∨ n = e.1.2 then gossipEdgeWeight G e else 0 :=
  rfl

/-- Every consumer `n` participates in pairwise gossip with strictly positive probability `p_n > 0`
whenever `2 ≤ N` and `G` is connected. -/
theorem pos_gossipVertexProb {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (hN : 2 ≤ N) (hconn : G.Connected) (n : Fin N) :
    0 < gossipVertexProb G n := by
  rw [gossipVertexProb_def]
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (pos_degree_of_connected hN hconn n)
  have hadj : G.Adj n j := (G.mem_neighborFinset n j).mp hj
  let e₀ : GossipEdge G := ⟨(n, j), hadj⟩
  refine Finset.sum_pos' (fun e _ ↦ ?_) ⟨e₀, Finset.mem_univ e₀, ?_⟩
  · split_ifs
    · exact (pos_gossipEdgeWeight hN hconn e).le
    · exact le_rfl
  · simp [e₀, pos_gossipEdgeWeight hN hconn e₀]

/-- Every consumer's gossip participation probability satisfies `gossipVertexProb G n ≤ 1`. -/
theorem gossipVertexProb_le_one {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (hN : 2 ≤ N) (hconn : G.Connected) (n : Fin N) :
    gossipVertexProb G n ≤ 1 := by
  rw [gossipVertexProb_def, ← sum_gossipEdgeWeight_eq_one hN hconn]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact (pos_gossipEdgeWeight hN hconn e).le

end GossipProbabilitySpace

section Algorithm3Iteration

variable {N H : ℕ}

/-- Cumulative number of updates performed by consumer `n` during the first `t` steps
`0, 1, ..., t - 1` of trajectory `ω`. At step `t`, when `n ∈ {(ω t).1.1, (ω t).1.2}`, the
inclusive update count `ε_n(t)` is `gossipUpdateCount ω n (t + 1)`. -/
@[expose] def gossipUpdateCount {G : SimpleGraph (Fin N)} (ω : ℕ → GossipEdge G) (n : Fin N) :
    ℕ → ℕ
  | 0 => 0
  | t + 1 => gossipUpdateCount ω n t + if n = (ω t).1.1 ∨ n = (ω t).1.2 then 1 else 0

/-- Zero-step base value of `gossipUpdateCount`. -/
@[simp]
theorem gossipUpdateCount_zero {G : SimpleGraph (Fin N)} (ω : ℕ → GossipEdge G) (n : Fin N) :
    gossipUpdateCount ω n 0 = 0 :=
  rfl

/-- Recurrence step for `gossipUpdateCount`. -/
@[simp]
theorem gossipUpdateCount_succ {G : SimpleGraph (Fin N)} (ω : ℕ → GossipEdge G) (n : Fin N)
    (t : ℕ) :
    gossipUpdateCount ω n (t + 1) =
      gossipUpdateCount ω n t + if n = (ω t).1.1 ∨ n = (ω t).1.2 then 1 else 0 :=
  rfl

/-- Uncoordinated frequency-based step size `α_n(t) = 1 / ε_n(t)` used by consumer `n` when
activated at step `t`. -/
@[expose] def gossipStepSize {G : SimpleGraph (Fin N)} (ω : ℕ → GossipEdge G) (n : Fin N)
    (t : ℕ) : ℝ :=
  1 / (gossipUpdateCount ω n (t + 1) : ℝ)

/-- Definitional unfolding of `gossipStepSize`. -/
theorem gossipStepSize_def {G : SimpleGraph (Fin N)} (ω : ℕ → GossipEdge G) (n : Fin N) (t : ℕ) :
    gossipStepSize ω n t = 1 / (gossipUpdateCount ω n (t + 1) : ℝ) :=
  rfl

/-- Single asynchronous gossip transition `(q(t), q̂^A(t)) ↦ (q(t + 1), q̂^A(t + 1))` of
`Algorithm 3` (`algorithm_3.tex:13-20`) along active edge `ω t = (I^t, J^t)`. -/
def asyncGossipStep (cfg : DsmConfig N H) (G : SimpleGraph (Fin N))
    (hne : ∀ n, (individualFeasibleSet cfg n).Nonempty)
    (hcomp : ∀ n, IsComplete (individualFeasibleSet cfg n))
    (hconv : ∀ n, Convex ℝ (individualFeasibleSet cfg n))
    (ω : ℕ → GossipEdge G) (t : ℕ)
    (state : JointProfile N H × JointProfile N H) :
    JointProfile N H × JointProfile N H :=
  let e := ω t
  let i := e.1.1
  let j := e.1.2
  let avgEst : Profile H := (1 / 2 : ℝ) • (state.2 i + state.2 j)
  let qNext : Fin N → Profile H := fun n ↦
    if n = i ∨ n = j then
      GameTheory.hilbertProjection (individualFeasibleSet cfg n) (hne n) (hcomp n) (hconv n)
        (state.1 n - gossipStepSize ω n t •
          playerPseudogradient cfg (state.1 n) (clampAggLoad cfg ((N : ℝ) • avgEst)))
    else state.1 n
  let qHatNext : Fin N → Profile H := fun n ↦
    if n = i ∨ n = j then avgEst + qNext n - state.1 n else state.2 n
  (WithLp.toLp 2 qNext, WithLp.toLp 2 qHatNext)

/-- Definitional unfolding of `asyncGossipStep`. -/
theorem asyncGossipStep_def (cfg : DsmConfig N H) (G : SimpleGraph (Fin N))
    (hne : ∀ n, (individualFeasibleSet cfg n).Nonempty)
    (hcomp : ∀ n, IsComplete (individualFeasibleSet cfg n))
    (hconv : ∀ n, Convex ℝ (individualFeasibleSet cfg n))
    (ω : ℕ → GossipEdge G) (t : ℕ)
    (state : JointProfile N H × JointProfile N H) :
    asyncGossipStep cfg G hne hcomp hconv ω t state =
      let e := ω t
      let i := e.1.1
      let j := e.1.2
      let avgEst : Profile H := (1 / 2 : ℝ) • (state.2 i + state.2 j)
      let qNext : Fin N → Profile H := fun n ↦
        if n = i ∨ n = j then
          GameTheory.hilbertProjection (individualFeasibleSet cfg n) (hne n) (hcomp n) (hconv n)
            (state.1 n - gossipStepSize ω n t •
              playerPseudogradient cfg (state.1 n) (clampAggLoad cfg ((N : ℝ) • avgEst)))
        else state.1 n
      let qHatNext : Fin N → Profile H := fun n ↦
        if n = i ∨ n = j then avgEst + qNext n - state.1 n else state.2 n
      (WithLp.toLp 2 qNext, WithLp.toLp 2 qHatNext) := by
  unfold asyncGossipStep
  rfl

/-- Sequence of joint consumption profiles and average-load estimates `(q(t), q̂^A(t))` generated
by `Algorithm 3` from initial profile `q0` along gossip trajectory `ω`. -/
def asyncGossipIter (cfg : DsmConfig N H) (G : SimpleGraph (Fin N))
    (hne : ∀ n, (individualFeasibleSet cfg n).Nonempty)
    (hcomp : ∀ n, IsComplete (individualFeasibleSet cfg n))
    (hconv : ∀ n, Convex ℝ (individualFeasibleSet cfg n))
    (q0 : JointProfile N H) (ω : ℕ → GossipEdge G) :
    ℕ → JointProfile N H × JointProfile N H
  | 0 => (q0, q0)
  | t + 1 =>
    asyncGossipStep cfg G hne hcomp hconv ω t
      (asyncGossipIter cfg G hne hcomp hconv q0 ω t)

/-- One-step unfolding of `asyncGossipIter` at `t + 1`. -/
theorem asyncGossipIter_succ (cfg : DsmConfig N H) (G : SimpleGraph (Fin N))
    (hne : ∀ n, (individualFeasibleSet cfg n).Nonempty)
    (hcomp : ∀ n, IsComplete (individualFeasibleSet cfg n))
    (hconv : ∀ n, Convex ℝ (individualFeasibleSet cfg n))
    (q0 : JointProfile N H) (ω : ℕ → GossipEdge G) (t : ℕ) :
    asyncGossipIter cfg G hne hcomp hconv q0 ω (t + 1) =
      asyncGossipStep cfg G hne hcomp hconv ω t
        (asyncGossipIter cfg G hne hcomp hconv q0 ω t) := by
  rw [asyncGossipIter]

/-- Every iterate `(asyncGossipIter ... ω t).1` remains in `jointFeasibleSet cfg` for all
trajectories `ω` and all steps `t`. -/
theorem asyncGossipIter_fst_mem_jointFeasibleSet (cfg : DsmConfig N H) (G : SimpleGraph (Fin N))
    (hne : ∀ n, (individualFeasibleSet cfg n).Nonempty)
    (hcomp : ∀ n, IsComplete (individualFeasibleSet cfg n))
    (hconv : ∀ n, Convex ℝ (individualFeasibleSet cfg n))
    {q0 : JointProfile N H} (hq0 : q0 ∈ jointFeasibleSet cfg)
    (ω : ℕ → GossipEdge G) (t : ℕ) :
    (asyncGossipIter cfg G hne hcomp hconv q0 ω t).1 ∈ jointFeasibleSet cfg := by
  induction t with
  | zero => exact hq0
  | succ k ih =>
    rw [mem_jointFeasibleSet_iff] at ih ⊢
    intro n
    dsimp only [asyncGossipIter, asyncGossipStep, WithLp.ofLp_toLp]
    split_ifs
    · exact GameTheory.hilbertProjection_mem _ _ _ _ _
    · exact ih n

/-- Pathwise conservation of average-load estimates: for every trajectory `ω` and every step `t`,
the sum of local estimates `∑ n, q̂_n^A(t)` equals the true aggregated load
`aggregatedLoad q(t)`. -/
theorem sum_asyncGossipIter_snd_eq_aggregatedLoad (cfg : DsmConfig N H) (G : SimpleGraph (Fin N))
    (hne : ∀ n, (individualFeasibleSet cfg n).Nonempty)
    (hcomp : ∀ n, IsComplete (individualFeasibleSet cfg n))
    (hconv : ∀ n, Convex ℝ (individualFeasibleSet cfg n))
    (q0 : JointProfile N H) (ω : ℕ → GossipEdge G) (t : ℕ) :
    ∑ n, (asyncGossipIter cfg G hne hcomp hconv q0 ω t).2 n =
      aggregatedLoad (asyncGossipIter cfg G hne hcomp hconv q0 ω t).1 := by
  induction t with
  | zero =>
    rw [aggregatedLoad_def]
    rfl
  | succ k ih =>
    have hdiff_prev :
        ∑ n, ((asyncGossipIter cfg G hne hcomp hconv q0 ω k).2 n -
          (asyncGossipIter cfg G hne hcomp hconv q0 ω k).1 n) = 0 := by
      rw [Finset.sum_sub_distrib, ih, aggregatedLoad_def, sub_self]
    rw [aggregatedLoad_def, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← hdiff_prev]
    set st := asyncGossipIter cfg G hne hcomp hconv q0 ω k
    set i := (ω k).1.1
    set j := (ω k).1.2
    have hij : i ≠ j := G.ne_of_adj (ω k).2
    set avg : Profile H := (1 / 2 : ℝ) • (st.2 i + st.2 j)
    have hterm : ∀ n : Fin N,
        (asyncGossipIter cfg G hne hcomp hconv q0 ω (k + 1)).2 n -
          (asyncGossipIter cfg G hne hcomp hconv q0 ω (k + 1)).1 n =
        (st.2 n - st.1 n) +
          (if n = i then avg - st.2 i else 0) +
          (if n = j then avg - st.2 j else 0) := by
      intro n
      dsimp only [asyncGossipIter, asyncGossipStep, WithLp.ofLp_toLp]
      by_cases hni : n = i
      · subst hni
        simp [st, i, j, avg, hij]
        abel
      · by_cases hnj : n = j
        · subst hnj
          simp [st, i, j, avg, hni]
          abel
        · simp [st, i, j, hni, hnj]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have havg : avg + avg = st.2 i + st.2 j := by
      dsimp only [avg]
      rw [← add_smul]
      norm_num
    calc
      (∑ n, (st.2 n - st.1 n)) + (avg - st.2 i) + (avg - st.2 j)
        = (∑ n, (st.2 n - st.1 n)) + ((avg + avg) - (st.2 i + st.2 j)) := by abel
      _ = ∑ n, (st.2 n - st.1 n) := by rw [havg, sub_self, add_zero]

/-- Deterministic square-summability of each consumer's active step sizes
`α_n(t) 1_{n ∈ {I^t, J^t}}` along every gossip trajectory `ω`. -/
theorem summable_sq_activeStepSize {G : SimpleGraph (Fin N)} (ω : ℕ → GossipEdge G) (n : Fin N) :
    Summable (fun t ↦
      (if n = (ω t).1.1 ∨ n = (ω t).1.2 then gossipStepSize ω n t else 0) ^ 2) := by
  let f : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) ^ 2
  have hf_sum : Summable f := by
    have h := (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
    refine h.congr fun k ↦ ?_
    have hk : 0 < (k : ℝ) + 1 := by positivity
    simp [f, abs_of_pos hk]
  have hpart : ∀ T : ℕ,
      (∑ t ∈ Finset.range T,
        (if n = (ω t).1.1 ∨ n = (ω t).1.2 then gossipStepSize ω n t else 0) ^ 2) =
      ∑ k ∈ Finset.range (gossipUpdateCount ω n T), f k := by
    intro T
    induction T with
    | zero => simp [gossipUpdateCount]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, gossipUpdateCount_succ]
      by_cases hact : n = (ω m).1.1 ∨ n = (ω m).1.2
      · simp [hact, Finset.sum_range_succ, gossipStepSize_def, f]
      · simp [hact]
  refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _) (c := ∑' k, f k) fun T ↦ ?_
  rw [hpart T]
  exact hf_sum.sum_le_tsum _ fun _ _ ↦ by dsimp [f]; positivity

end Algorithm3Iteration

section GossipConvergence

variable {N H : ℕ}

/-- Finite-horizon prefix projection `ω ↦ (ω(0), ..., ω(t-1))` on gossip trajectories. -/
@[expose] def prefixProj {G : SimpleGraph (Fin N)} (t : ℕ) (ω : ℕ → GossipEdge G) :
    Fin t → GossipEdge G :=
  fun k ↦ ω k.1

@[instance_reducible]
private def gossipFiltrationAux (G : SimpleGraph (Fin N)) :
    ℕ → MeasurableSpace (ℕ → GossipEdge G)
  | 0 => ⊥
  | t + 1 =>
    gossipFiltrationAux G t ⊔ MeasurableSpace.comap (fun ω : ℕ → GossipEdge G ↦ ω t) inferInstance

private lemma gossipFiltrationAux_mono (G : SimpleGraph (Fin N)) :
    Monotone (gossipFiltrationAux G) := by
  intro i j hij
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans le_sup_left

private lemma gossipFiltrationAux_le (G : SimpleGraph (Fin N)) (t : ℕ) :
    gossipFiltrationAux G t ≤ (inferInstance : MeasurableSpace (ℕ → GossipEdge G)) := by
  induction t with
  | zero => exact bot_le
  | succ t ih => exact sup_le ih (measurable_pi_apply t).comap_le

/-- Natural discrete-time filtration generated by the gossip edge selections up to step `t - 1`. -/
def gossipFiltration (G : SimpleGraph (Fin N)) :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → GossipEdge G)) where
  seq := gossipFiltrationAux G
  mono' := gossipFiltrationAux_mono G
  le' := gossipFiltrationAux_le G

private lemma gossipFiltration_le_comap_prefixProj {G : SimpleGraph (Fin N)} (t : ℕ) :
    gossipFiltration G t ≤ MeasurableSpace.comap (prefixProj t) inferInstance := by
  induction t with
  | zero => exact (bot_le : (⊥ : MeasurableSpace (ℕ → GossipEdge G)) ≤ _)
  | succ t ih =>
    change gossipFiltrationAux G t ⊔
        MeasurableSpace.comap (fun ω : ℕ → GossipEdge G ↦ ω t) inferInstance ≤
      MeasurableSpace.comap (prefixProj (t + 1)) inferInstance
    refine sup_le (ih.trans ?_) ?_
    · have hcomp : prefixProj t =
          (fun y : Fin (t + 1) → GossipEdge G ↦ fun k : Fin t ↦ y k.castSucc) ∘
            prefixProj (t + 1) := rfl
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_of_finite _).comap_le
    · have hcomp : (fun ω : ℕ → GossipEdge G ↦ ω t) =
          (fun y : Fin (t + 1) → GossipEdge G ↦ y (Fin.last t)) ∘ prefixProj (t + 1) := rfl
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_of_finite _).comap_le

/-- Measurability of `prefixProj t` with respect to `gossipFiltration G t`. -/
theorem measurable_prefixProj {G : SimpleGraph (Fin N)} (t : ℕ) :
    Measurable[gossipFiltration G t] (prefixProj t) := by
  suffices h : ∀ (s : ℕ) (y : Fin s → GossipEdge G),
      MeasurableSet[gossipFiltration G s] (prefixProj s ⁻¹' {y}) by
    intro A _
    rw [← Set.biUnion_of_singleton A, Set.preimage_iUnion₂]
    exact A.toFinite.measurableSet_biUnion fun y _ ↦ h t y
  intro s
  induction s with
  | zero =>
    intro y
    have huniv : prefixProj 0 ⁻¹' {y} = Set.univ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      exact Subsingleton.elim _ _
    rw [huniv]
    exact MeasurableSet.univ
  | succ s ih =>
    intro y
    let yPrev : Fin s → GossipEdge G := fun k ↦ y k.castSucc
    have heq : prefixProj (s + 1) ⁻¹' {y} =
        prefixProj s ⁻¹' {yPrev} ∩ (fun ω : ℕ → GossipEdge G ↦ ω s) ⁻¹' {y (Fin.last s)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, funext_iff,
        Fin.forall_fin_succ']
      rfl
    rw [heq]
    refine MeasurableSet.inter ?_ ?_
    · exact (gossipFiltration G).mono (Nat.le_succ s) _ (ih yPrev)
    · have hle : MeasurableSpace.comap (fun ω : ℕ → GossipEdge G ↦ ω s) inferInstance ≤
          gossipFiltrationAux G (s + 1) := le_sup_right
      exact hle _ ⟨{y (Fin.last s)}, MeasurableSet.of_discrete, rfl⟩

/-- Strong measurability wrt `gossipFiltration G t` for any function factoring through
`prefixProj t`. -/
theorem stronglyMeasurable_of_factors_prefix {G : SimpleGraph (Fin N)} {t : ℕ}
    {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {f : (ℕ → GossipEdge G) → E}
    (hf : ∃ g : (Fin t → GossipEdge G) → E, ∀ ω, f ω = g (prefixProj t ω)) :
    StronglyMeasurable[gossipFiltration G t] f := by
  obtain ⟨g, hg⟩ := hf
  have heq : f = g ∘ prefixProj t := funext hg
  rw [heq]
  exact ((continuous_of_discreteTopology (f := g)).measurable.comp
    (measurable_prefixProj t)).stronglyMeasurable

/-- Integrability under any finite measure for a function factoring through `prefixProj t`. -/
theorem integrable_of_factors_prefix {G : SimpleGraph (Fin N)}
    {P : Measure (ℕ → GossipEdge G)} [IsFiniteMeasure P] {t : ℕ}
    {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {f : (ℕ → GossipEdge G) → E}
    (hf : ∃ g : (Fin t → GossipEdge G) → E, ∀ ω, f ω = g (prefixProj t ω)) :
    Integrable f P := by
  obtain ⟨g, hg⟩ := hf
  have hmeas : AEStronglyMeasurable f P :=
    ((stronglyMeasurable_of_factors_prefix ⟨g, hg⟩).mono
      ((gossipFiltration G).le t)).aestronglyMeasurable
  let _ : Fintype (Fin t → GossipEdge G) := Fintype.ofFinite _
  refine Integrable.of_bound hmeas (∑ y : Fin t → GossipEdge G, ‖g y‖)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [hg ω]
  exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ _)

/-- Factorization of `gossipUpdateCount ω n t` through `prefixProj t`. -/
theorem gossipUpdateCount_factors_prefix {G : SimpleGraph (Fin N)} (n : Fin N) (t : ℕ) :
    ∃ g : (Fin t → GossipEdge G) → ℕ, ∀ ω, gossipUpdateCount ω n t = g (prefixProj t ω) := by
  induction t with
  | zero => exact ⟨fun _ ↦ 0, fun _ ↦ rfl⟩
  | succ t ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨fun y ↦ g (fun k ↦ y k.castSucc) +
      if n = (y (Fin.last t)).1.1 ∨ n = (y (Fin.last t)).1.2 then 1 else 0, fun ω ↦ ?_⟩
    rw [gossipUpdateCount_succ, hg ω]
    rfl

/-- Factorization of `asyncGossipIter ... ω t` through `prefixProj t`. -/
theorem asyncGossipIter_factors_prefix (cfg : DsmConfig N H) (G : SimpleGraph (Fin N))
    (hne : ∀ n, (individualFeasibleSet cfg n).Nonempty)
    (hcomp : ∀ n, IsComplete (individualFeasibleSet cfg n))
    (hconv : ∀ n, Convex ℝ (individualFeasibleSet cfg n))
    (q0 : JointProfile N H) (t : ℕ) :
    ∃ g : (Fin t → GossipEdge G) → JointProfile N H × JointProfile N H,
      ∀ ω, asyncGossipIter cfg G hne hcomp hconv q0 ω t = g (prefixProj t ω) := by
  induction t with
  | zero => exact ⟨fun _ ↦ (q0, q0), fun _ ↦ rfl⟩
  | succ t ih =>
    obtain ⟨g, hg⟩ := ih
    choose gc hgc using fun n ↦ gossipUpdateCount_factors_prefix (G := G) n (t + 1)
    let stepFn : (Fin (t + 1) → GossipEdge G) → JointProfile N H × JointProfile N H := fun y ↦
      let state := g (fun k ↦ y k.castSucc)
      let e := y (Fin.last t)
      let i := e.1.1
      let j := e.1.2
      let avgEst : Profile H := (1 / 2 : ℝ) • (state.2 i + state.2 j)
      let qNext : Fin N → Profile H := fun n ↦
        if n = i ∨ n = j then
          GameTheory.hilbertProjection (individualFeasibleSet cfg n) (hne n) (hcomp n) (hconv n)
            (state.1 n - (1 / (gc n y : ℝ)) •
              playerPseudogradient cfg (state.1 n) (clampAggLoad cfg ((N : ℝ) • avgEst)))
        else state.1 n
      let qHatNext : Fin N → Profile H := fun n ↦
        if n = i ∨ n = j then avgEst + qNext n - state.1 n else state.2 n
      (WithLp.toLp 2 qNext, WithLp.toLp 2 qHatNext)
    refine ⟨stepFn, fun ω ↦ ?_⟩
    change asyncGossipStep cfg G hne hcomp hconv ω t
        (asyncGossipIter cfg G hne hcomp hconv q0 ω t) = stepFn (prefixProj (t + 1) ω)
    dsimp only [asyncGossipStep, stepFn, gossipStepSize]
    rw [hg ω]
    simp_rw [hgc _ ω]
    rfl

/-- Independence of the `t`-th gossip edge `ω t` from the past filtration `gossipFiltration G t`. -/
theorem indep_eval_gossipFiltration {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (hN : 2 ≤ N) (hconn : G.Connected) (t : ℕ) :
    ProbabilityTheory.Indep
      (MeasurableSpace.comap (fun ω : ℕ → GossipEdge G ↦ ω t) inferInstance)
      (gossipFiltration G t) (gossipMeasure G hN hconn) := by
  rw [ProbabilityTheory.Indep_iff]
  intro s u hs hu
  obtain ⟨B, _, rfl⟩ := hs
  obtain ⟨A, _, rfl⟩ := gossipFiltration_le_comap_prefixProj t u hu
  let P := gossipMeasure G hN hconn
  let μ₀ := gossipStepMeasure G hN hconn
  have hsingle : ∀ y : Fin t → GossipEdge G,
      P ((fun ω : ℕ → GossipEdge G ↦ ω t) ⁻¹' B ∩ prefixProj t ⁻¹' {y}) =
        P ((fun ω : ℕ → GossipEdge G ↦ ω t) ⁻¹' B) * P (prefixProj t ⁻¹' {y}) := by
    intro y
    let idxPrev : Finset ℕ := (Finset.univ : Finset (Fin t)).map ⟨Fin.val, Fin.val_injective⟩
    have ht_notMem : t ∉ idxPrev := by
      simp only [idxPrev, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
        not_exists]
      intro k hk
      omega
    let box : ℕ → Set (GossipEdge G) := fun k ↦
      if k = t then B else if hk : k < t then {y ⟨k, hk⟩} else Set.univ
    have hinter_eq : (fun ω : ℕ → GossipEdge G ↦ ω t) ⁻¹' B ∩ prefixProj t ⁻¹' {y} =
        Set.pi (insert t idxPrev) box := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi,
        Set.mem_insert_iff, Finset.mem_coe, idxPrev, Finset.mem_map,
        Finset.mem_univ, Function.Embedding.coeFn_mk, true_and, forall_eq_or_imp,
        forall_exists_index, forall_apply_eq_imp_iff, box, ↓reduceIte, funext_iff, prefixProj]
      refine and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
      simp [k.2, k.2.ne]
    have hprev_eq : prefixProj t ⁻¹' {y} = Set.pi idxPrev box := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.mem_coe, idxPrev,
        Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
        forall_exists_index, forall_apply_eq_imp_iff, box, funext_iff, prefixProj]
      refine forall_congr' fun k ↦ ?_
      simp [k.2, k.2.ne]
    have heval : P ((fun ω : ℕ → GossipEdge G ↦ ω t) ⁻¹' B) = μ₀ B := by
      change (Measure.infinitePi (fun _ ↦ μ₀)) ((fun ω : ℕ → GossipEdge G ↦ ω t) ⁻¹' B) = μ₀ B
      rw [← Measure.map_apply (measurable_pi_apply t) MeasurableSet.of_discrete,
        Measure.infinitePi_map_eval]
    rw [hinter_eq, hprev_eq, heval]
    change (Measure.infinitePi (fun _ ↦ μ₀)) (Set.pi (insert t (idxPrev : Set ℕ)) box) =
      μ₀ B * (Measure.infinitePi (fun _ ↦ μ₀)) (Set.pi (idxPrev : Set ℕ) box)
    rw [← Finset.coe_insert, Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete),
      Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete),
      Finset.prod_insert ht_notMem]
    simp [box]
  have hA_eq : prefixProj t ⁻¹' A =
      ⋃ y ∈ A.toFinite.toFinset, prefixProj t ⁻¹' {y} := by
    ext ω
    simp [Set.Finite.mem_toFinset]
  have hinter_union : (fun ω : ℕ → GossipEdge G ↦ ω t) ⁻¹' B ∩ prefixProj t ⁻¹' A =
      ⋃ y ∈ A.toFinite.toFinset,
        ((fun ω : ℕ → GossipEdge G ↦ ω t) ⁻¹' B ∩ prefixProj t ⁻¹' {y}) := by
    rw [hA_eq, Set.inter_iUnion₂]
  have hdisj1 : (A.toFinite.toFinset : Set (Fin t → GossipEdge G)).PairwiseDisjoint
      (fun y ↦ prefixProj t ⁻¹' {y}) := by
    intro y₁ _ y₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    exact hne (h1.symm.trans h2)
  have hdisj2 : (A.toFinite.toFinset : Set (Fin t → GossipEdge G)).PairwiseDisjoint
      (fun y ↦ (fun ω : ℕ → GossipEdge G ↦ ω t) ⁻¹' B ∩ prefixProj t ⁻¹' {y}) :=
    hdisj1.mono fun _ ↦ Set.inter_subset_right
  have hmeas_sing : ∀ y : Fin t → GossipEdge G, MeasurableSet (prefixProj t ⁻¹' {y}) :=
    fun y ↦ gossipFiltrationAux_le G t _
      (measurable_prefixProj t (MeasurableSet.of_discrete (s := {y})))
  rw [hinter_union, measure_biUnion_finset hdisj2
      (fun y _ ↦ MeasurableSet.inter ((measurable_pi_apply t) MeasurableSet.of_discrete)
        (hmeas_sing y))]
  conv_rhs =>
    rw [hA_eq, measure_biUnion_finset hdisj1 (fun y _ ↦ hmeas_sing y)]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ hsingle y

/-- Expectation of a function of the `t`-th gossip edge `ω t` under `gossipMeasure G hN hconn`. -/
theorem integral_eval_gossipMeasure {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (hN : 2 ≤ N) (hconn : G.Connected) (t : ℕ) (φ : GossipEdge G → ℝ) :
    ∫ ω, φ (ω t) ∂(gossipMeasure G hN hconn) =
      ∑ e : GossipEdge G, gossipEdgeWeight G e * φ e := by
  have hmp : MeasurePreserving (Function.eval t) (gossipMeasure G hN hconn)
      (gossipStepMeasure G hN hconn) :=
    measurePreserving_eval_infinitePi (fun _ ↦ gossipStepMeasure G hN hconn) t
  have hmeas : AEStronglyMeasurable φ (gossipStepMeasure G hN hconn) :=
    (continuous_of_discreteTopology (f := φ)).measurable.aestronglyMeasurable
  rw [← MeasureTheory.integral_map (measurable_pi_apply t).aemeasurable
    (hmp.map_eq.symm ▸ hmeas), hmp.map_eq,
    MeasureTheory.integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [smul_eq_mul]
  congr 1
  rw [Measure.real, gossipStepMeasure,
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton e),
    gossipStepPMF, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (pos_gossipEdgeWeight hN hconn e).le]

/-- One-step conditional expectation formula given `gossipFiltration G t` for any functional
`Φ ω (ω t)` whose first argument factors through `prefixProj t`. -/
theorem condExp_gossipStep {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (hN : 2 ≤ N) (hconn : G.Connected) (t : ℕ)
    (Φ : (ℕ → GossipEdge G) → GossipEdge G → ℝ)
    (hΦ : ∀ e, ∃ g : (Fin t → GossipEdge G) → ℝ, ∀ ω, Φ ω e = g (prefixProj t ω)) :
    (gossipMeasure G hN hconn)[fun ω ↦ Φ ω (ω t) | gossipFiltration G t] =ᵐ[
        gossipMeasure G hN hconn]
      fun ω ↦ ∑ e : GossipEdge G, gossipEdgeWeight G e * Φ ω e := by
  let P := gossipMeasure G hN hconn
  have hsplit : (fun ω ↦ Φ ω (ω t)) =
      ∑ e : GossipEdge G, fun ω ↦ Φ ω e * (if ω t = e then (1 : ℝ) else 0) := by
    ext ω
    rw [Finset.sum_apply]
    simp
  rw [hsplit]
  have hint_term : ∀ e : GossipEdge G,
      Integrable (fun ω ↦ Φ ω e * (if ω t = e then (1 : ℝ) else 0)) P := by
    intro e
    obtain ⟨g, hg⟩ := hΦ e
    refine integrable_of_factors_prefix (t := t + 1) ⟨fun y ↦
      g (fun k ↦ y k.castSucc) * (if y (Fin.last t) = e then 1 else 0), fun ω ↦ ?_⟩
    rw [hg ω]
    rfl
  have hsum_ce := condExp_finsetSum (μ := P) (m := gossipFiltration G t)
    (fun e (_ : e ∈ Finset.univ) ↦ hint_term e)
  have hterm_ce : ∀ e : GossipEdge G,
      P[(fun ω ↦ Φ ω e * (if ω t = e then (1 : ℝ) else 0)) | gossipFiltration G t] =ᵐ[P]
        fun ω ↦ gossipEdgeWeight G e * Φ ω e := by
    intro e
    let indE : GossipEdge G → ℝ := fun x ↦ if x = e then 1 else 0
    have hind_meas : StronglyMeasurable[MeasurableSpace.comap
        (fun ω : ℕ → GossipEdge G ↦ ω t) inferInstance] (fun ω ↦ indE (ω t)) :=
      ((continuous_of_discreteTopology (f := indE)).measurable.comp
        (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
    have hind_int : Integrable (fun ω ↦ indE (ω t)) P :=
      integrable_of_factors_prefix (t := t + 1)
        ⟨fun y ↦ indE (y (Fin.last t)), fun _ ↦ rfl⟩
    have hmul := condExp_mul_of_stronglyMeasurable_left (μ := P) (m := gossipFiltration G t)
      (stronglyMeasurable_of_factors_prefix (hΦ e)) (hint_term e) hind_int
    have hindep := condExp_indep_eq (μ := P)
      (m₁ := MeasurableSpace.comap (fun ω : ℕ → GossipEdge G ↦ ω t) inferInstance)
      (m₂ := gossipFiltration G t) (m := (inferInstance : MeasurableSpace (ℕ → GossipEdge G)))
      (measurable_pi_apply t).comap_le ((gossipFiltration G).le t)
      hind_meas (indep_eval_gossipFiltration hN hconn t)
    have hint_val : ∫ ω, indE (ω t) ∂P = gossipEdgeWeight G e := by
      rw [integral_eval_gossipMeasure hN hconn t indE]
      simp [indE]
    filter_upwards [hmul, hindep] with ω h1 h2
    dsimp only [indE] at h2 hint_val
    simp only [Pi.mul_apply, h2, hint_val, mul_comm (Φ ω e)] at h1
    exact h1
  have hall : ∀ᵐ ω ∂P, ∀ e ∈ (Finset.univ : Finset (GossipEdge G)),
      P[(fun ω ↦ Φ ω e * (if ω t = e then (1 : ℝ) else 0)) | gossipFiltration G t] ω =
        gossipEdgeWeight G e * Φ ω e :=
    (Filter.eventually_all.mpr hterm_ce).mono fun _ h e _ ↦ h e
  filter_upwards [hsum_ce, hall] with ω h1 h2
  rw [h1, Finset.sum_apply]
  exact Finset.sum_congr rfl h2

/-- Almost-sure $\ell^1$ summability of the discrepancy between consumer `n`'s uncoordinated
frequency step size `gossipStepSize ω n t = 1 / ε_n(t)` and the deterministic rate
`1 / (gossipVertexProb G n * (t + 1))`. -/
theorem ae_summable_stepSize_sub_inv_prob_mul {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (hN : 2 ≤ N) (hconn : G.Connected) (n : Fin N) :
    ∀ᵐ ω ∂(gossipMeasure G hN hconn),
      Summable (fun t : ℕ ↦
        |gossipStepSize ω n t - 1 / (gossipVertexProb G n * ((t : ℝ) + 1))|) := by
  let P := gossipMeasure G hN hconn
  let p : ℝ := gossipVertexProb G n
  have hp_pos : 0 < p := pos_gossipVertexProb hN hconn n
  let act : GossipEdge G → ℝ := fun e ↦ if n = e.1.1 ∨ n = e.1.2 then 1 else 0
  let X : ℕ → (ℕ → GossipEdge G) → ℝ := fun s ω ↦ act (ω s)
  have hX_int : ∀ s, Integrable (X s) P := fun s ↦
    integrable_of_factors_prefix (t := s + 1) ⟨fun y ↦ act (y (Fin.last s)), fun _ ↦ rfl⟩
  have hX_mean : ∀ s, ∫ ω, X s ω ∂P = p := by
    intro s
    rw [integral_eval_gossipMeasure hN hconn s act]
    dsimp [p]
    rw [gossipVertexProb_def]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    dsimp [act]
    split_ifs <;> ring
  have hX_indep : ∀ {s₁ s₂ : ℕ}, s₁ < s₂ → ProbabilityTheory.IndepFun (X s₁) (X s₂) P := by
    intro s₁ s₂ hlt
    have hm₁ : Measurable[gossipFiltration G s₂] (X s₁) := by
      have hfac : ∃ g : (Fin s₂ → GossipEdge G) → ℝ, ∀ ω, X s₁ ω = g (prefixProj s₂ ω) :=
        ⟨fun y ↦ act (y ⟨s₁, hlt⟩), fun _ ↦ rfl⟩
      exact (stronglyMeasurable_of_factors_prefix hfac).measurable
    have hm₂ : Measurable[MeasurableSpace.comap
        (fun ω : ℕ → GossipEdge G ↦ ω s₂) inferInstance] (X s₂) :=
      (continuous_of_discreteTopology (f := act)).measurable.comp
        (measurable_iff_comap_le.mpr le_rfl)
    rw [ProbabilityTheory.IndepFun_iff_Indep]
    exact ProbabilityTheory.indep_of_indep_of_le
      ((indep_eval_gossipFiltration hN hconn s₂).symm) hm₁.comap_le hm₂.comap_le
  have hX_pair : Pairwise (Function.onFun (fun x₁ x₂ ↦ ProbabilityTheory.IndepFun x₁ x₂ P) X) := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hX_indep hlt
    · exact absurd rfl hij
    · exact (hX_indep hgt).symm
  have hX_ident : ∀ s, ProbabilityTheory.IdentDistrib (X s) (X 0) P P := by
    intro s
    have hcoord : ProbabilityTheory.IdentDistrib
        (fun ω : ℕ → GossipEdge G ↦ ω s) (fun ω : ℕ → GossipEdge G ↦ ω 0) P P :=
      { aemeasurable_fst := (measurable_pi_apply s).aemeasurable
        aemeasurable_snd := (measurable_pi_apply 0).aemeasurable
        map_eq := by
          change (Measure.infinitePi (fun _ ↦ gossipStepMeasure G hN hconn)).map (fun ω ↦ ω s) =
            (Measure.infinitePi (fun _ ↦ gossipStepMeasure G hN hconn)).map (fun ω ↦ ω 0)
          rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval] }
    exact hcoord.comp (continuous_of_discreteTopology (f := act)).measurable
  have hslln := ProbabilityTheory.strong_law_ae_real X (hX_int 0) hX_pair hX_ident
  rw [hX_mean 0] at hslln
  have hcount_sum : ∀ (m : ℕ) (ω : ℕ → GossipEdge G),
      (gossipUpdateCount ω n m : ℝ) = ∑ s ∈ Finset.range m, X s ω := by
    intro m ω
    induction m with
    | zero => simp [gossipUpdateCount]
    | succ m ih =>
      rw [gossipUpdateCount_succ, Nat.cast_add, ih, Finset.sum_range_succ]
      congr 1
      dsimp [X, act]
      split_ifs <;> norm_num
  let S : ℕ → (ℕ → GossipEdge G) → ℝ := fun t ω ↦
    (gossipUpdateCount ω n (t + 1) : ℝ) - ((t : ℝ) + 1) * p
  have hS_int : ∀ t, Integrable (fun ω ↦ |S t ω| / ((t : ℝ) + 1) ^ 2) P := by
    intro t
    obtain ⟨gc, hgc⟩ := gossipUpdateCount_factors_prefix (G := G) n (t + 1)
    exact integrable_of_factors_prefix (t := t + 1)
      ⟨fun y ↦ |(gc y : ℝ) - ((t : ℝ) + 1) * p| / ((t : ℝ) + 1) ^ 2, fun ω ↦ by
        dsimp only [S]
        rw [hgc ω]⟩
  have hS_sq_int : ∀ t, ∫ ω, (S t ω) ^ 2 ∂P ≤ (t : ℝ) + 1 := by
    intro t
    let Y : ℕ → (ℕ → GossipEdge G) → ℝ := fun s ω ↦ X s ω - p
    have hS_eq : ∀ ω, S t ω = ∑ s ∈ Finset.range (t + 1), Y s ω := by
      intro ω
      dsimp only [S, Y]
      rw [hcount_sum (t + 1) ω, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hY_int : ∀ s, Integrable (Y s) P := fun s ↦ (hX_int s).sub (integrable_const p)
    have hY_sq_int : ∀ s, Integrable (fun ω ↦ (Y s ω) ^ 2) P := fun s ↦
      integrable_of_factors_prefix (t := s + 1)
        ⟨fun y ↦ (act (y (Fin.last s)) - p) ^ 2, fun _ ↦ rfl⟩
    have hY_mul_int : ∀ s₁ s₂, Integrable (fun ω ↦ Y s₁ ω * Y s₂ ω) P := by
      intro s₁ s₂
      obtain ⟨g₁, hg₁⟩ : ∃ g : (Fin (max s₁ s₂ + 1) → GossipEdge G) → ℝ,
          ∀ ω, Y s₁ ω = g (prefixProj _ ω) :=
        ⟨fun y ↦ act (y ⟨s₁, by omega⟩) - p, fun _ ↦ rfl⟩
      obtain ⟨g₂, hg₂⟩ : ∃ g : (Fin (max s₁ s₂ + 1) → GossipEdge G) → ℝ,
          ∀ ω, Y s₂ ω = g (prefixProj _ ω) :=
        ⟨fun y ↦ act (y ⟨s₂, by omega⟩) - p, fun _ ↦ rfl⟩
      exact integrable_of_factors_prefix (t := max s₁ s₂ + 1)
        ⟨fun y ↦ g₁ y * g₂ y, fun ω ↦ by rw [hg₁ ω, hg₂ ω]⟩
    have hY_mean : ∀ s, ∫ ω, Y s ω ∂P = 0 := by
      intro s
      rw [integral_sub (hX_int s) (integrable_const p), hX_mean s, integral_const]
      simp [P, probReal_univ]
    have hY_orth_lt : ∀ {s₁ s₂ : ℕ}, s₁ < s₂ → ∫ ω, Y s₁ ω * Y s₂ ω ∂P = 0 := by
      intro s₁ s₂ hlt
      have hm₁ : ∃ g : (Fin s₂ → GossipEdge G) → ℝ, ∀ ω, Y s₁ ω = g (prefixProj s₂ ω) :=
        ⟨fun y ↦ act (y ⟨s₁, hlt⟩) - p, fun _ ↦ rfl⟩
      have hm₂ : StronglyMeasurable[MeasurableSpace.comap
          (fun ω : ℕ → GossipEdge G ↦ ω s₂) inferInstance] (Y s₂) :=
        ((continuous_of_discreteTopology (f := fun e ↦ act e - p)).measurable.comp
          (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
      have hmul := condExp_mul_of_stronglyMeasurable_left (μ := P) (m := gossipFiltration G s₂)
        (stronglyMeasurable_of_factors_prefix hm₁) (hY_mul_int s₁ s₂) (hY_int s₂)
      have hindep := condExp_indep_eq (μ := P)
        (m₁ := MeasurableSpace.comap (fun ω : ℕ → GossipEdge G ↦ ω s₂) inferInstance)
        (m₂ := gossipFiltration G s₂) (m := (inferInstance : MeasurableSpace (ℕ → GossipEdge G)))
        (measurable_pi_apply s₂).comap_le ((gossipFiltration G).le s₂)
        hm₂ (indep_eval_gossipFiltration hN hconn s₂)
      have hce0 : P[fun ω ↦ Y s₁ ω * Y s₂ ω | gossipFiltration G s₂] =ᵐ[P] 0 := by
        filter_upwards [hmul, hindep] with ω h1 h2
        simp only [Pi.mul_apply, h2, hY_mean s₂, mul_zero, Pi.zero_apply] at h1 ⊢
        exact h1
      rw [← integral_condExp ((gossipFiltration G).le s₂), integral_congr_ae hce0]
      simp only [Pi.zero_apply, integral_zero]
    have hY_orth : ∀ {s₁ s₂ : ℕ}, s₁ ≠ s₂ → ∫ ω, Y s₁ ω * Y s₂ ω ∂P = 0 := by
      intro s₁ s₂ hne
      rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
      · exact hY_orth_lt hlt
      · exact absurd rfl hne
      · simp_rw [mul_comm (Y s₁ _)]
        exact hY_orth_lt hgt
    have hY_sq_le : ∀ s, ∫ ω, (Y s ω) ^ 2 ∂P ≤ 1 := by
      intro s
      have hbnd : ∫ ω, (Y s ω) ^ 2 ∂P ≤ ∫ _ω, (1 : ℝ) ∂P := by
        refine integral_mono (hY_sq_int s) (integrable_const 1) fun ω ↦ ?_
        have hY_abs : |Y s ω| ≤ 1 := by
          dsimp [Y, X, act]
          split_ifs <;> rw [abs_le] <;> constructor <;>
            linarith [gossipVertexProb_le_one hN hconn n]
        have hsq_le : |Y s ω| ^ 2 ≤ 1 ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hY_abs 2
        simpa only [sq_abs, one_pow] using hsq_le
      simpa [P, probReal_univ] using hbnd
    have hexp : ∀ ω, (S t ω) ^ 2 =
        ∑ s₁ ∈ Finset.range (t + 1), ∑ s₂ ∈ Finset.range (t + 1), Y s₁ ω * Y s₂ ω := by
      intro ω
      rw [hS_eq ω, sq, Finset.sum_mul_sum]
    simp_rw [hexp]
    rw [MeasureTheory.integral_finsetSum _
      fun s₁ _ ↦ integrable_finsetSum _ fun s₂ _ ↦ hY_mul_int s₁ s₂]
    simp_rw [MeasureTheory.integral_finsetSum _ fun s₂ _ ↦ hY_mul_int _ s₂]
    calc ∑ s₁ ∈ Finset.range (t + 1), ∑ s₂ ∈ Finset.range (t + 1), ∫ ω, Y s₁ ω * Y s₂ ω ∂P
        = ∑ s₁ ∈ Finset.range (t + 1), ∫ ω, (Y s₁ ω) ^ 2 ∂P := by
          refine Finset.sum_congr rfl fun s₁ hs₁ ↦ ?_
          rw [Finset.sum_eq_single s₁ (fun s₂ _ hne ↦ hY_orth hne.symm)
            (fun hnot ↦ absurd hs₁ hnot)]
          simp_rw [← sq]
      _ ≤ ∑ _s₁ ∈ Finset.range (t + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun s₁ _ ↦ hY_sq_le s₁
      _ = (t : ℝ) + 1 := by simp
  have hS_norm_sum : Summable (fun t : ℕ ↦ ∫ ω, |S t ω| / ((t : ℝ) + 1) ^ 2 ∂P) := by
    have hp_sum : Summable (fun t : ℕ ↦ 1 / ((t : ℝ) + 1) ^ (3 / 2 : ℝ)) := by
      have h := (Real.summable_one_div_nat_add_rpow 1 (3 / 2 : ℝ)).mpr (by norm_num)
      refine h.congr fun t ↦ ?_
      have ht : 0 < (t : ℝ) + 1 := by positivity
      simp [abs_of_pos ht]
    refine Summable.of_nonneg_of_le (fun t ↦ integral_nonneg fun ω ↦ by positivity)
      (fun t ↦ ?_) hp_sum
    have ht_pos : 0 < (t : ℝ) + 1 := by positivity
    let c : ℝ := Real.sqrt ((t : ℝ) + 1)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr ht_pos
    have hpt : ∀ ω, |S t ω| ≤ (1 / 2 : ℝ) * ((S t ω) ^ 2 / c + c) := by
      intro ω
      have hsq : 0 ≤ (|S t ω| - c) ^ 2 := sq_nonneg _
      have habs_sq : |S t ω| ^ 2 = (S t ω) ^ 2 := sq_abs _
      rw [div_add' _ _ _ hc_pos.ne', mul_div_assoc', le_div_iff₀ hc_pos]
      nlinarith
    have hS2_int : Integrable (fun ω ↦ (S t ω) ^ 2) P := by
      obtain ⟨gc, hgc⟩ := gossipUpdateCount_factors_prefix (G := G) n (t + 1)
      exact integrable_of_factors_prefix (t := t + 1)
        ⟨fun y ↦ ((gc y : ℝ) - ((t : ℝ) + 1) * p) ^ 2, fun ω ↦ by
          dsimp only [S]
          rw [hgc ω]⟩
    have hint_le : ∫ ω, |S t ω| ∂P ≤ c := by
      have h1 : ∫ ω, |S t ω| ∂P ≤ ∫ ω, (1 / 2 : ℝ) * ((S t ω) ^ 2 / c + c) ∂P :=
        integral_mono (Integrable.abs (by
          obtain ⟨gc, hgc⟩ := gossipUpdateCount_factors_prefix (G := G) n (t + 1)
          exact integrable_of_factors_prefix (t := t + 1)
            ⟨fun y ↦ (gc y : ℝ) - ((t : ℝ) + 1) * p, fun ω ↦ by
              dsimp only [S]
              rw [hgc ω]⟩))
          (((hS2_int.div_const c).add (integrable_const c)).const_mul (1 / 2)) hpt
      rw [integral_const_mul, integral_add (hS2_int.div_const c) (integrable_const c),
        integral_div, integral_const] at h1
      simp only [P, probReal_univ, one_smul] at h1
      have h2 : (∫ ω, (S t ω) ^ 2 ∂P) / c ≤ ((t : ℝ) + 1) / c :=
        div_le_div_of_nonneg_right (hS_sq_int t) hc_pos.le
      have h3 : ((t : ℝ) + 1) / c = c := by
        dsimp [c]
        rw [div_eq_iff hc_pos.ne', Real.mul_self_sqrt ht_pos.le]
      linarith
    rw [integral_div]
    calc (∫ ω, |S t ω| ∂P) / ((t : ℝ) + 1) ^ 2
        ≤ c / ((t : ℝ) + 1) ^ 2 := div_le_div_of_nonneg_right hint_le (sq_nonneg _)
      _ = 1 / ((t : ℝ) + 1) ^ (3 / 2 : ℝ) := by
          dsimp [c]
          rw [Real.sqrt_eq_rpow, div_eq_div_iff (pow_ne_zero 2 ht_pos.ne')
            (Real.rpow_pos_of_pos ht_pos _).ne', one_mul, ← Real.rpow_natCast ((t : ℝ) + 1) 2,
            ← Real.rpow_add ht_pos]
          congr 1
          norm_num
  have hae_S := MeasureTheory.ae_summable_of_nonneg_of_summable_integral hS_int
    (fun t ↦ Filter.Eventually.of_forall fun ω ↦ by positivity) hS_norm_sum
  filter_upwards [hslln, hae_S] with ω hlim hsumS
  have hlim_succ : Filter.Tendsto
      (fun t : ℕ ↦ (gossipUpdateCount ω n (t + 1) : ℝ) / ((t : ℝ) + 1)) Filter.atTop (𝓝 p) := by
    have h1 := hlim.comp (Filter.tendsto_add_atTop_nat 1)
    refine h1.congr fun t ↦ ?_
    rw [Function.comp_apply, hcount_sum (t + 1) ω]
    push_cast
    rfl
  have hev : ∀ᶠ t : ℕ in Filter.atTop,
      p / 2 ≤ (gossipUpdateCount ω n (t + 1) : ℝ) / ((t : ℝ) + 1) :=
    hlim_succ.eventually (le_mem_nhds (by linarith))
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hev
  rw [← summable_nat_add_iff T]
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (f := fun k ↦ (2 / p ^ 2) * (|S (k + T) ω| / (((k + T : ℕ) : ℝ) + 1) ^ 2)) (fun k ↦ ?_)
    ((hsumS.comp_injective (add_left_injective T)).mul_left (2 / p ^ 2))
  have hkT : T ≤ k + T := Nat.le_add_left T k
  have hlow := hT (k + T) hkT
  let t := k + T
  have ht_pos : 0 < (t : ℝ) + 1 := by positivity
  have heps_lb : (p / 2) * ((t : ℝ) + 1) ≤ (gossipUpdateCount ω n (t + 1) : ℝ) := by
    rwa [le_div_iff₀ ht_pos] at hlow
  have heps_pos : 0 < (gossipUpdateCount ω n (t + 1) : ℝ) :=
    lt_of_lt_of_le (mul_pos (half_pos hp_pos) ht_pos) heps_lb
  have hden_pos : 0 < (gossipUpdateCount ω n (t + 1) : ℝ) * (p * ((t : ℝ) + 1)) :=
    mul_pos heps_pos (mul_pos hp_pos ht_pos)
  rw [gossipStepSize_def, div_sub_div _ _ heps_pos.ne' (mul_pos hp_pos ht_pos).ne',
    one_mul, mul_one, abs_div, abs_of_pos hden_pos]
  have hnum : |p * ((t : ℝ) + 1) - (gossipUpdateCount ω n (t + 1) : ℝ)| = |S t ω| := by
    rw [abs_sub_comm]
    dsimp [S, p]
    ring_nf
  rw [hnum, div_le_iff₀ hden_pos]
  have hp2_pos : 0 < p ^ 2 := sq_pos_of_pos hp_pos
  have hden_lb : (p / 2) * ((t : ℝ) + 1) * (p * ((t : ℝ) + 1)) ≤
      (gossipUpdateCount ω n (t + 1) : ℝ) * (p * ((t : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_right heps_lb (mul_pos hp_pos ht_pos).le
  calc |S t ω|
      = (2 / p ^ 2) * (|S t ω| / ((t : ℝ) + 1) ^ 2) * ((p / 2) * ((t : ℝ) + 1) *
          (p * ((t : ℝ) + 1))) := by
        field_simp [hp_pos.ne', ht_pos.ne']
    _ ≤ (2 / p ^ 2) * (|S t ω| / ((t : ℝ) + 1) ^ 2) *
          ((gossipUpdateCount ω n (t + 1) : ℝ) * (p * ((t : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hden_lb (by positivity)

private lemma walk_norm_sub_le_gossip {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (z : Fin N → Profile H) {u v : Fin N} (w : G.Walk u v) :
    ‖z u - z v‖ ≤
      (w.length : ℝ) *
        Real.sqrt (∑ e : GossipEdge G, ‖z e.1.1 - z e.1.2‖ ^ 2) := by
  let U : Finset (GossipEdge G) := Finset.univ
  let f : GossipEdge G → ℝ := fun e ↦ ‖z e.1.1 - z e.1.2‖ ^ 2
  let S : ℝ := Real.sqrt (∑ e ∈ U, f e)
  change ‖z u - z v‖ ≤ (w.length : ℝ) * S
  induction w with
  | nil =>
    simp only [SimpleGraph.Walk.length_nil, Nat.cast_zero, zero_mul, sub_self, norm_zero, le_rfl]
  | @cons a b c hadj w ih =>
    let e0 : GossipEdge G := ⟨(a, b), hadj⟩
    have hedge_sq : f e0 ≤ ∑ e ∈ U, f e :=
      Finset.single_le_sum (f := f) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ e0)
    have hedge : ‖z a - z b‖ ≤ S := by
      rw [← Real.sqrt_sq (norm_nonneg (z a - z b))]
      exact Real.sqrt_le_sqrt hedge_sq
    calc ‖z a - z c‖ = ‖(z a - z b) + (z b - z c)‖ := by abel_nf
      _ ≤ ‖z a - z b‖ + ‖z b - z c‖ := norm_add_le _ _
      _ ≤ S + (w.length : ℝ) * S := add_le_add hedge ih
      _ = (((w.cons hadj).length : ℕ) : ℝ) * S := by
          simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
          ring

/-- Discrete Poincaré inequality on a connected graph `G : SimpleGraph (Fin N)` with `2 ≤ N`. -/
theorem sum_norm_sq_le_poincare_gossip {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (hN : 2 ≤ N) (hconn : G.Connected) {z : Fin N → Profile H} (hsum : ∑ m, z m = 0) :
    ∑ n, ‖z n‖ ^ 2 ≤
      (N : ℝ) ^ 3 * ∑ e : GossipEdge G, ‖z e.1.1 - z e.1.2‖ ^ 2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega) hN)
  let Eedge : ℝ := ∑ e : GossipEdge G, ‖z e.1.1 - z e.1.2‖ ^ 2
  have hE_nonneg : 0 ≤ Eedge := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hpair : ∀ n m : Fin N, ‖z n - z m‖ ^ 2 ≤ (N : ℝ) ^ 2 * Eedge := by
    intro n m
    obtain ⟨p⟩ := (hconn.preconnected n m).elim_path (p := Nonempty (G.Path n m)) (fun p ↦ ⟨p⟩)
    have hlen_nat : p.1.length ≤ N := by
      have hnd := p.2.support_nodup.length_le_card
      simp only [SimpleGraph.Walk.length_support, Fintype.card_fin] at hnd
      omega
    have hlen : (p.1.length : ℝ) ≤ (N : ℝ) := by exact_mod_cast hlen_nat
    have hw : ‖z n - z m‖ ≤ (p.1.length : ℝ) * Real.sqrt Eedge := walk_norm_sub_le_gossip z p.1
    have hle : ‖z n - z m‖ ≤ (N : ℝ) * Real.sqrt Eedge :=
      hw.trans (mul_le_mul_of_nonneg_right hlen (Real.sqrt_nonneg _))
    calc ‖z n - z m‖ ^ 2 ≤ ((N : ℝ) * Real.sqrt Eedge) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = (N : ℝ) ^ 2 * (Real.sqrt Eedge) ^ 2 := by ring
      _ = (N : ℝ) ^ 2 * Eedge := by rw [Real.sq_sqrt hE_nonneg]
  have hpoint : ∀ n : Fin N, (N : ℝ) ^ 2 * ‖z n‖ ^ 2 ≤ (N : ℝ) ^ 4 * Eedge := by
    intro n
    have hzn : (N : ℝ) • z n = ∑ m : Fin N, (z n - z m) := by
      simp [Finset.sum_sub_distrib, hsum, Nat.cast_smul_eq_nsmul]
    have hnorm : (N : ℝ) * ‖z n‖ ≤ ∑ m : Fin N, ‖z n - z m‖ := by
      have h1 : ‖(N : ℝ) • z n‖ = (N : ℝ) * ‖z n‖ := by
        rw [norm_smul, Real.norm_of_nonneg hN_pos.le]
      rw [← h1, hzn]
      exact norm_sum_le _ _
    have hsum_pair : ∑ m : Fin N, ‖z n - z m‖ ≤ (N : ℝ) * ((N : ℝ) * Real.sqrt Eedge) := by
      calc ∑ m : Fin N, ‖z n - z m‖ ≤ ∑ _m : Fin N, ((N : ℝ) * Real.sqrt Eedge) := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            rw [← Real.sqrt_sq (norm_nonneg (z n - z m)),
              ← Real.sqrt_sq (mul_nonneg hN_pos.le (Real.sqrt_nonneg Eedge)),
              mul_pow, Real.sq_sqrt hE_nonneg]
            exact Real.sqrt_le_sqrt (hpair n m)
        _ = (N : ℝ) * ((N : ℝ) * Real.sqrt Eedge) := by simp
    have hzn_le : ‖z n‖ ≤ (N : ℝ) * Real.sqrt Eedge := by nlinarith
    calc (N : ℝ) ^ 2 * ‖z n‖ ^ 2 ≤ (N : ℝ) ^ 2 * ((N : ℝ) * Real.sqrt Eedge) ^ 2 := by gcongr
      _ = (N : ℝ) ^ 4 * (Real.sqrt Eedge) ^ 2 := by ring
      _ = (N : ℝ) ^ 4 * Eedge := by rw [Real.sq_sqrt hE_nonneg]
  have htot : (N : ℝ) ^ 2 * ∑ n, ‖z n‖ ^ 2 ≤ (N : ℝ) ^ 5 * Eedge := by
    rw [Finset.mul_sum]
    calc ∑ n : Fin N, (N : ℝ) ^ 2 * ‖z n‖ ^ 2 ≤ ∑ _n : Fin N, (N : ℝ) ^ 4 * Eedge :=
          Finset.sum_le_sum fun n _ ↦ hpoint n
      _ = (N : ℝ) ^ 5 * Eedge := by simp; ring
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hN_pos
  change ∑ n, ‖z n‖ ^ 2 ≤ (N : ℝ) ^ 3 * Eedge
  nlinarith

/-- Quadratic energy drop `(1 / 2) * ‖z i - z j‖ ^ 2` of pairwise averaging at distinct indices
`i ≠ j`. -/
theorem pair_avg_sq_drop {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z : Fin N → E) {i j : Fin N} (hij : i ≠ j) :
    (∑ n : Fin N, ‖z n‖ ^ 2) -
      (∑ n : Fin N, ‖if n = i ∨ n = j then (1 / 2 : ℝ) • (z i + z j) else z n‖ ^ 2) =
      (1 / 2 : ℝ) * ‖z i - z j‖ ^ 2 := by
  have hpar : ‖z i + z j‖ ^ 2 + ‖z i - z j‖ ^ 2 = 2 * (‖z i‖ ^ 2 + ‖z j‖ ^ 2) :=
    parallelogram_law_with_norm ℝ (z i) (z j)
  have hhalf : ‖(1 / 2 : ℝ) • (z i + z j)‖ ^ 2 = (1 / 4 : ℝ) * ‖z i + z j‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]
    ring
  have hsplit1 : ∑ n : Fin N, ‖z n‖ ^ 2 =
      ‖z i‖ ^ 2 + ‖z j‖ ^ 2 + ∑ n ∈ (Finset.univ.erase i).erase j, ‖z n‖ ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    ring
  have hsplit2 :
      (∑ n : Fin N, ‖if n = i ∨ n = j then (1 / 2 : ℝ) • (z i + z j) else z n‖ ^ 2) =
        2 * ‖(1 / 2 : ℝ) • (z i + z j)‖ ^ 2 +
          ∑ n ∈ (Finset.univ.erase i).erase j, ‖z n‖ ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    simp only [true_or, or_true, ↓reduceIte]
    have hrest : ∀ n ∈ (Finset.univ.erase i).erase j,
        ‖if n = i ∨ n = j then (1 / 2 : ℝ) • (z i + z j) else z n‖ ^ 2 = ‖z n‖ ^ 2 := by
      intro n hn
      have hnj : n ≠ j := (Finset.mem_erase.mp hn).1
      have hni : n ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hn).2).1
      simp [hni, hnj]
    rw [Finset.sum_congr rfl hrest]
    ring
  rw [hsplit1, hsplit2, hhalf]
  linarith

/-- Summability of expected squared active step sizes across time `t`. -/
theorem summable_integral_activeStepSize_sq {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (hN : 2 ≤ N) (hconn : G.Connected) (n : Fin N) :
    Summable (fun t : ℕ ↦
      ∫ ω, (if n = (ω t).1.1 ∨ n = (ω t).1.2 then gossipStepSize ω n t else 0) ^ 2
        ∂(gossipMeasure G hN hconn)) := by
  let P := gossipMeasure G hN hconn
  let f : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) ^ 2
  have hf_sum : Summable f := by
    have h := (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
    refine h.congr fun k ↦ ?_
    have hk : 0 < (k : ℝ) + 1 := by positivity
    simp [f, abs_of_pos hk]
  have hint_term : ∀ t : ℕ, Integrable
      (fun ω ↦ (if n = (ω t).1.1 ∨ n = (ω t).1.2 then gossipStepSize ω n t else 0) ^ 2) P := by
    intro t
    obtain ⟨gc, hgc⟩ := gossipUpdateCount_factors_prefix (G := G) n (t + 1)
    exact integrable_of_factors_prefix (t := t + 1)
      ⟨fun y ↦ (if n = (y (Fin.last t)).1.1 ∨ n = (y (Fin.last t)).1.2
        then 1 / (gc y : ℝ) else 0) ^ 2, fun ω ↦ by
        simp only [gossipStepSize_def]
        rw [hgc ω]
        rfl⟩
  refine summable_of_sum_range_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (c := ∑' k, f k) fun T ↦ ?_
  rw [← MeasureTheory.integral_finsetSum _ fun t _ ↦ hint_term t]
  have hle : ∫ ω, (∑ t ∈ Finset.range T,
      (if n = (ω t).1.1 ∨ n = (ω t).1.2 then gossipStepSize ω n t else 0) ^ 2) ∂P ≤
      ∫ _ω, (∑' k, f k) ∂P := by
    refine integral_mono (integrable_finsetSum _ fun t _ ↦ hint_term t)
      (integrable_const _) fun ω ↦ ?_
    have hpart : ∀ M : ℕ,
        (∑ t ∈ Finset.range M,
          (if n = (ω t).1.1 ∨ n = (ω t).1.2 then gossipStepSize ω n t else 0) ^ 2) =
        ∑ k ∈ Finset.range (gossipUpdateCount ω n M), f k := by
      intro M
      induction M with
      | zero => simp [gossipUpdateCount]
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, gossipUpdateCount_succ]
        by_cases hact : n = (ω m).1.1 ∨ n = (ω m).1.2
        · simp [hact, Finset.sum_range_succ, gossipStepSize_def, f]
        · simp [hact]
    rw [hpart T]
    exact hf_sum.sum_le_tsum _ fun _ _ ↦ by dsimp [f]; positivity
  simpa [P, probReal_univ] using hle

end GossipConvergence

end

end Papers.arxiv_1306_3383
