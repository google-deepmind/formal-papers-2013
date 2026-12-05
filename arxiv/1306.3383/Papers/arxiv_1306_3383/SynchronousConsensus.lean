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
public import Papers.arxiv_1306_3383.NashEquilibrium
public import PaperLib.Probability.StochasticApproximation.StepSize
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Topology.Defs.Filter

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Distributed Synchronous Agreement-Based Algorithm without a Central Unit

This module formalizes Section V and Appendix D of Chen, Li, Louie, and Vucetic
(`arXiv:1306.3383v1`), establishing the synchronous consensus-based projected pseudogradient
algorithm (Algorithm 2) for computing the unique Nash equilibrium of the demand side management
aggregative game without a central coordinator:

1. **Graph-compatible doubly stochastic consensus weights**: predicate
   `IsGraphConsensusWeight G W` requiring double stochasticity, zero weight on non-adjacent
   distinct pairs, and strict positivity on self-loops and graph edges, together with the
   maximum-degree weight matrix `degreeBasedConsensusWeight G τ` and proof that it satisfies
   `IsGraphConsensusWeight` on any connected graph with `N ≥ 2` and `0 < τ < 1`.
2. **Synchronous consensus-based iteration (Algorithm 2)**: local consensus mixing
   `consensusMix W qHat`, single-step update `syncConsensusStep`, full trajectory
   `syncConsensusIter`, feasibility preservation of the strategy iterates, and the exact
   conservation invariant `∑ n, (syncConsensusIter ... t).2 n = aggregatedLoad ...`.
3. **Disagreement contraction and convergence (Proposition 3)**: geometric contraction factor
   `ρ ∈ [0, 1)` of consensus mixing on connected graphs (`exists_disagreement_contraction`) and
   convergence of `(syncConsensusIter ... t).1` to the unique variational inequality solution
   `qStar` under Robbins-Monro step sizes, strong monotonicity, Lipschitz continuity in the
   aggregate load, and bounded pseudogradients (`tendsto_syncConsensusIter_of_stronglyMonotone`).

## Main declarations

- `Papers.arxiv_1306_3383.IsGraphConsensusWeight`,
  `Papers.arxiv_1306_3383.degreeBasedConsensusWeight`,
  `Papers.arxiv_1306_3383.isGraphConsensusWeight_degreeBasedConsensusWeight`:
  graph-compatible consensus weight matrices and maximum-degree weight construction.
- `Papers.arxiv_1306_3383.consensusMix`,
  `Papers.arxiv_1306_3383.syncConsensusStep`,
  `Papers.arxiv_1306_3383.syncConsensusIter`,
  `Papers.arxiv_1306_3383.sum_syncConsensusIter_snd_eq_aggregatedLoad`:
  Algorithm 2 state evolution, feasibility, and average-estimate conservation law.
- `Papers.arxiv_1306_3383.exists_disagreement_contraction`,
  `Papers.arxiv_1306_3383.tendsto_syncConsensusIter_of_stronglyMonotone`:
  disagreement contraction on connected communication graphs and convergence of Algorithm 2.

## Source correspondence

Anchored to `algorithm_2.tex` and
`appendix_D.tex`:

- `algorithm_2.tex` eq. `(19)`: `IsGraphConsensusWeight`.
- `algorithm_2.tex` Remark, eq. `(20)`: `degreeBasedConsensusWeight`,
  `isGraphConsensusWeight_degreeBasedConsensusWeight`.
- `algorithm_2.tex` Algorithm 2 (`algorithm_2.tex:14-35`): `consensusMix`, `syncConsensusStep`,
  `syncConsensusIter`, `sum_syncConsensusIter_snd_eq_aggregatedLoad`.
- `algorithm_2.tex` Proposition 3 & `appendix_D.tex`: `exists_disagreement_contraction`,
  `tendsto_syncConsensusIter_of_stronglyMonotone`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1306_3383

open scoped Topology

noncomputable section

section ConsensusWeights

variable {N : ℕ}

/-- A weight matrix `W` on `Fin N` is graph-compatible with an undirected simple graph `G` if `W`
is doubly stochastic, assigns zero weight to distinct non-adjacent vertices, and assigns strictly
positive weights to every diagonal entry and every edge of `G`. -/
def IsGraphConsensusWeight (G : SimpleGraph (Fin N)) (W : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  W ∈ doublyStochastic ℝ (Fin N) ∧
    (∀ n k, n ≠ k → ¬ G.Adj n k → W n k = 0) ∧
    (∀ n, 0 < W n n) ∧
    (∀ n k, G.Adj n k → 0 < W n k)

/-- Definitional unfolding of `IsGraphConsensusWeight`. -/
theorem isGraphConsensusWeight_def (G : SimpleGraph (Fin N)) (W : Matrix (Fin N) (Fin N) ℝ) :
    IsGraphConsensusWeight G W =
      (W ∈ doublyStochastic ℝ (Fin N) ∧
        (∀ n k, n ≠ k → ¬ G.Adj n k → W n k = 0) ∧
        (∀ n, 0 < W n n) ∧
        (∀ n k, G.Adj n k → 0 < W n k)) :=
  rfl

/-- Characterization of `IsGraphConsensusWeight`. -/
@[simp, grind =]
theorem isGraphConsensusWeight_iff {G : SimpleGraph (Fin N)} {W : Matrix (Fin N) (Fin N) ℝ} :
    IsGraphConsensusWeight G W ↔
      W ∈ doublyStochastic ℝ (Fin N) ∧
        (∀ n k, n ≠ k → ¬ G.Adj n k → W n k = 0) ∧
        (∀ n, 0 < W n n) ∧
        (∀ n k, G.Adj n k → 0 < W n k) :=
  Iff.rfl

theorem IsGraphConsensusWeight.mem_doublyStochastic {G : SimpleGraph (Fin N)}
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : IsGraphConsensusWeight G W) :
    W ∈ doublyStochastic ℝ (Fin N) :=
  hW.1

theorem IsGraphConsensusWeight.nonneg {G : SimpleGraph (Fin N)}
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : IsGraphConsensusWeight G W) (n k : Fin N) :
    0 ≤ W n k :=
  nonneg_of_mem_doublyStochastic hW.1

theorem IsGraphConsensusWeight.sum_row {G : SimpleGraph (Fin N)}
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : IsGraphConsensusWeight G W) (n : Fin N) :
    ∑ k, W n k = 1 :=
  sum_row_of_mem_doublyStochastic hW.1 n

theorem IsGraphConsensusWeight.sum_col {G : SimpleGraph (Fin N)}
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : IsGraphConsensusWeight G W) (k : Fin N) :
    ∑ n, W n k = 1 :=
  sum_col_of_mem_doublyStochastic hW.1 k

theorem IsGraphConsensusWeight.pos_diag {G : SimpleGraph (Fin N)}
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : IsGraphConsensusWeight G W) (n : Fin N) :
    0 < W n n :=
  hW.2.2.1 n

theorem IsGraphConsensusWeight.pos_of_adj {G : SimpleGraph (Fin N)}
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : IsGraphConsensusWeight G W) {n k : Fin N}
    (hadj : G.Adj n k) : 0 < W n k :=
  hW.2.2.2 n k hadj

/-- Maximum-degree consensus weight matrix on `G` with neighbor mixing parameter `τ`:
off-diagonal entries equal `τ / dMax` on edges of `G` and `0` otherwise, and diagonal entries
equal `1 - deg(n) * τ / dMax`, where `dMax = max_m deg(m)`. -/
def degreeBasedConsensusWeight (G : SimpleGraph (Fin N)) (τ : ℝ) :
    Matrix (Fin N) (Fin N) ℝ := by
  classical
  exact fun n k ↦
    let dMax : ℕ := Finset.sup Finset.univ (fun m : Fin N ↦ G.degree m)
    if n = k then 1 - (G.degree n : ℝ) * τ / (dMax : ℝ)
    else if G.Adj n k then τ / (dMax : ℝ)
    else 0

/-- Diagonal entry of `degreeBasedConsensusWeight`. -/
theorem degreeBasedConsensusWeight_diag (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (τ : ℝ) (n : Fin N) :
    degreeBasedConsensusWeight G τ n n =
      1 - (G.degree n : ℝ) * τ /
        ((Finset.sup Finset.univ (fun m : Fin N ↦ G.degree m) : ℕ) : ℝ) := by
  unfold degreeBasedConsensusWeight
  simp only [↓reduceIte]
  convert rfl

/-- Off-diagonal entry of `degreeBasedConsensusWeight`. -/
theorem degreeBasedConsensusWeight_of_ne (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (τ : ℝ) {n k : Fin N} (hnk : n ≠ k) :
    degreeBasedConsensusWeight G τ n k =
      if G.Adj n k then
        τ / ((Finset.sup Finset.univ (fun m : Fin N ↦ G.degree m) : ℕ) : ℝ)
      else 0 := by
  unfold degreeBasedConsensusWeight
  simp only [hnk, ↓reduceIte]
  convert rfl

private lemma degreeBasedConsensusWeight_symm (G : SimpleGraph (Fin N))
    (τ : ℝ) (n k : Fin N) :
    degreeBasedConsensusWeight G τ n k = degreeBasedConsensusWeight G τ k n := by
  classical
  by_cases hnk : n = k
  · subst hnk; rfl
  · rw [degreeBasedConsensusWeight_of_ne G τ hnk,
      degreeBasedConsensusWeight_of_ne G τ (Ne.symm hnk)]
    simp only [G.adj_comm]

private lemma exists_adj_of_connected {G : SimpleGraph (Fin N)} (hN : 2 ≤ N)
    (hconn : G.Connected) :
    ∃ u : Fin N, G.Adj ⟨0, by omega⟩ u := by
  obtain ⟨w⟩ := hconn.preconnected ⟨0, by omega⟩ ⟨1, by omega⟩
  match w with
  | .cons hadj _ => exact ⟨_, hadj⟩

/-- For any connected graph on `N ≥ 2` vertices and `0 < τ < 1`, the maximum-degree weight matrix
`degreeBasedConsensusWeight G τ` satisfies `IsGraphConsensusWeight G`. -/
theorem isGraphConsensusWeight_degreeBasedConsensusWeight {G : SimpleGraph (Fin N)}
    (hN : 2 ≤ N) (hconn : G.Connected) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    IsGraphConsensusWeight G (degreeBasedConsensusWeight G τ) := by
  classical
  let dMax : ℕ := Finset.sup Finset.univ (fun m : Fin N ↦ G.degree m)
  obtain ⟨u0, hadj0⟩ := exists_adj_of_connected hN hconn
  have hdMax_pos_nat : 1 ≤ dMax :=
    (Nat.succ_le_of_lt hadj0.degree_pos_left).trans
      (Finset.le_sup (f := fun m : Fin N ↦ G.degree m) (Finset.mem_univ (⟨0, by omega⟩ : Fin N)))
  have hdMax_pos : (0 : ℝ) < (dMax : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hdMax_pos_nat)
  have hdiag_pos : ∀ n, 0 < degreeBasedConsensusWeight G τ n n := by
    intro n
    rw [degreeBasedConsensusWeight_diag]
    have hdeg_le : (G.degree n : ℝ) ≤ (dMax : ℝ) := by
      exact_mod_cast (Finset.le_sup (f := fun m : Fin N ↦ G.degree m) (Finset.mem_univ n))
    have hmul_le : (G.degree n : ℝ) * τ ≤ (dMax : ℝ) * τ :=
      mul_le_mul_of_nonneg_right hdeg_le hτ0.le
    have hdiv_le : (G.degree n : ℝ) * τ / (dMax : ℝ) ≤ τ := by
      rw [div_le_iff₀ hdMax_pos]
      linarith
    change 0 < 1 - (G.degree n : ℝ) * τ / (dMax : ℝ)
    linarith
  have hadj_pos : ∀ n k, G.Adj n k → 0 < degreeBasedConsensusWeight G τ n k := by
    intro n k hadj
    rw [degreeBasedConsensusWeight_of_ne G τ (G.ne_of_adj hadj), ite_eq_left_iff.mpr (by tauto)]
    exact div_pos hτ0 hdMax_pos
  have hzero : ∀ n k, n ≠ k → ¬ G.Adj n k → degreeBasedConsensusWeight G τ n k = 0 := by
    intro n k hnk hnadj
    rw [degreeBasedConsensusWeight_of_ne G τ hnk, ite_eq_right_iff.mpr (fun h ↦ absurd h hnadj)]
  have hnonneg : ∀ n k, 0 ≤ degreeBasedConsensusWeight G τ n k := by
    intro n k
    by_cases hnk : n = k
    · subst hnk; exact (hdiag_pos n).le
    · by_cases hadj : G.Adj n k
      · exact (hadj_pos n k hadj).le
      · exact (hzero n k hnk hadj).ge
  have hrow : ∀ n, ∑ k, degreeBasedConsensusWeight G τ n k = 1 := by
    intro n
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n)]
    have hoff : ∑ k ∈ Finset.univ.erase n, degreeBasedConsensusWeight G τ n k =
        (G.degree n : ℝ) * τ / (dMax : ℝ) := by
      have hrewrite : ∀ k ∈ Finset.univ.erase n,
          degreeBasedConsensusWeight G τ n k =
            if k ∈ G.neighborFinset n then τ / (dMax : ℝ) else 0 := by
        intro k hk
        have hnk : n ≠ k := (Finset.ne_of_mem_erase hk).symm
        rw [degreeBasedConsensusWeight_of_ne G τ hnk]
        simp [SimpleGraph.mem_neighborFinset, dMax]
      have hsub : G.neighborFinset n ⊆ Finset.univ.erase n := by
        intro k hk
        rw [Finset.mem_erase]
        have hadj_nk : G.Adj n k := by simpa [SimpleGraph.mem_neighborFinset] using hk
        exact ⟨(G.ne_of_adj hadj_nk).symm, Finset.mem_univ k⟩
      rw [Finset.sum_congr rfl hrewrite, ← Finset.sum_subset hsub]
      · simp only [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const,
          SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
        ring
      · intro k _ hk
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hk
    rw [hoff, degreeBasedConsensusWeight_diag]
    change 1 - (G.degree n : ℝ) * τ / (dMax : ℝ) + (G.degree n : ℝ) * τ / (dMax : ℝ) = 1
    ring
  have hcol : ∀ k, ∑ n, degreeBasedConsensusWeight G τ n k = 1 := by
    intro k
    simp_rw [degreeBasedConsensusWeight_symm G τ _ k]
    exact hrow k
  exact ⟨mem_doublyStochastic_iff_sum.mpr ⟨hnonneg, hrow, hcol⟩, hzero, hdiag_pos, hadj_pos⟩

end ConsensusWeights

section SynchronousAlgorithm

variable {N H : ℕ}

/-- Single-step consensus mixing `(W qHat)_n = ∑_k W_{n,k} • qHat_k` on `JointProfile N H`. -/
def consensusMix (W : Matrix (Fin N) (Fin N) ℝ) (qHat : JointProfile N H) : JointProfile N H :=
  WithLp.toLp 2 (fun n ↦ ∑ k, W n k • qHat k)

/-- Definitional unfolding of `consensusMix`. -/
theorem consensusMix_def (W : Matrix (Fin N) (Fin N) ℝ) (qHat : JointProfile N H) :
    consensusMix W qHat = WithLp.toLp 2 (fun n ↦ ∑ k, W n k • qHat k) :=
  rfl

/-- Player-block evaluation of `consensusMix`. -/
@[simp, grind =]
theorem consensusMix_apply (W : Matrix (Fin N) (Fin N) ℝ) (qHat : JointProfile N H) (n : Fin N) :
    consensusMix W qHat n = ∑ k, W n k • qHat k :=
  rfl

/-- A doubly stochastic weight matrix preserves the sum of player profiles under `consensusMix`. -/
theorem sum_consensusMix {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    (qHat : JointProfile N H) :
    ∑ n, consensusMix W qHat n = ∑ n, qHat n := by
  simp only [consensusMix_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_smul, sum_col_of_mem_doublyStochastic hW k, one_smul]

/-- Single iteration of Algorithm 2 updating `(q(t), qHat(t))` to `(q(t+1), qHat(t+1))` with
step size `αt` and consensus weight matrix `W`. -/
def syncConsensusStep (cfg : DsmConfig N H)
    (hne : ∀ n, (individualFeasibleSet cfg n).Nonempty)
    (hcomp : ∀ n, IsComplete (individualFeasibleSet cfg n))
    (hconv : ∀ n, Convex ℝ (individualFeasibleSet cfg n))
    (W : Matrix (Fin N) (Fin N) ℝ) (αt : ℝ)
    (state : JointProfile N H × JointProfile N H) :
    JointProfile N H × JointProfile N H :=
  let qCurr := state.1
  let qHatCurr := state.2
  let qTilde := consensusMix W qHatCurr
  let qNext : JointProfile N H :=
    WithLp.toLp 2 (fun n ↦
      GameTheory.hilbertProjection (individualFeasibleSet cfg n) (hne n) (hcomp n) (hconv n)
        (qCurr n - αt • playerPseudogradient cfg (qCurr n) (clampAggLoad cfg ((N : ℝ) • qTilde n))))
  let qHatNext : JointProfile N H :=
    WithLp.toLp 2 (fun n ↦ qTilde n + qNext n - qCurr n)
  (qNext, qHatNext)

/-- Sequence of state pairs `(q(t), qHat(t))` generated by Algorithm 2 starting from `(q0, q0)`
with step-size schedule `α` and consensus weight matrix `W`. -/
def syncConsensusIter (cfg : DsmConfig N H)
    (hne : ∀ n, (individualFeasibleSet cfg n).Nonempty)
    (hcomp : ∀ n, IsComplete (individualFeasibleSet cfg n))
    (hconv : ∀ n, Convex ℝ (individualFeasibleSet cfg n))
    (W : Matrix (Fin N) (Fin N) ℝ) (α : ℕ → ℝ) (q0 : JointProfile N H) :
    ℕ → JointProfile N H × JointProfile N H
  | 0 => (q0, q0)
  | t + 1 =>
      syncConsensusStep cfg hne hcomp hconv W (α t)
        (syncConsensusIter cfg hne hcomp hconv W α q0 t)

/-- Initial state of `syncConsensusIter`. -/
@[simp]
theorem syncConsensusIter_zero (cfg : DsmConfig N H)
    (hne : ∀ n, (individualFeasibleSet cfg n).Nonempty)
    (hcomp : ∀ n, IsComplete (individualFeasibleSet cfg n))
    (hconv : ∀ n, Convex ℝ (individualFeasibleSet cfg n))
    (W : Matrix (Fin N) (Fin N) ℝ) (α : ℕ → ℝ) (q0 : JointProfile N H) :
    syncConsensusIter cfg hne hcomp hconv W α q0 0 = (q0, q0) :=
  rfl

/-- Inductive step of `syncConsensusIter`. -/
@[simp]
theorem syncConsensusIter_succ (cfg : DsmConfig N H)
    (hne : ∀ n, (individualFeasibleSet cfg n).Nonempty)
    (hcomp : ∀ n, IsComplete (individualFeasibleSet cfg n))
    (hconv : ∀ n, Convex ℝ (individualFeasibleSet cfg n))
    (W : Matrix (Fin N) (Fin N) ℝ) (α : ℕ → ℝ) (q0 : JointProfile N H) (t : ℕ) :
    syncConsensusIter cfg hne hcomp hconv W α q0 (t + 1) =
      syncConsensusStep cfg hne hcomp hconv W (α t)
        (syncConsensusIter cfg hne hcomp hconv W α q0 t) :=
  rfl

/-- Every strategy iterate `(syncConsensusIter ... t).1` remains in `jointFeasibleSet cfg`. -/
theorem syncConsensusIter_fst_mem_jointFeasibleSet (cfg : DsmConfig N H)
    (hne : ∀ n, (individualFeasibleSet cfg n).Nonempty)
    (hcomp : ∀ n, IsComplete (individualFeasibleSet cfg n))
    (hconv : ∀ n, Convex ℝ (individualFeasibleSet cfg n))
    (W : Matrix (Fin N) (Fin N) ℝ) (α : ℕ → ℝ) {q0 : JointProfile N H}
    (hq0 : q0 ∈ jointFeasibleSet cfg) (t : ℕ) :
    (syncConsensusIter cfg hne hcomp hconv W α q0 t).1 ∈ jointFeasibleSet cfg := by
  induction t with
  | zero => exact hq0
  | succ t _ =>
      rw [mem_jointFeasibleSet_iff]
      intro n
      exact GameTheory.hilbertProjection_mem (individualFeasibleSet cfg n)
        (hne n) (hcomp n) (hconv n) _

/-- Conservation of average load estimates: for doubly stochastic `W`, the sum of consumers'
estimates `(syncConsensusIter ... t).2` equals `aggregatedLoad (syncConsensusIter ... t).1` at
every iteration `t`. -/
theorem sum_syncConsensusIter_snd_eq_aggregatedLoad (cfg : DsmConfig N H)
    (hne : ∀ n, (individualFeasibleSet cfg n).Nonempty)
    (hcomp : ∀ n, IsComplete (individualFeasibleSet cfg n))
    (hconv : ∀ n, Convex ℝ (individualFeasibleSet cfg n))
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin N))
    (α : ℕ → ℝ) (q0 : JointProfile N H) (t : ℕ) :
    ∑ n, (syncConsensusIter cfg hne hcomp hconv W α q0 t).2 n =
      aggregatedLoad (syncConsensusIter cfg hne hcomp hconv W α q0 t).1 := by
  induction t with
  | zero =>
      simp [aggregatedLoad_def]
  | succ t ih =>
      simp only [syncConsensusIter_succ, syncConsensusStep, aggregatedLoad_def]
      calc
        ∑ n, (consensusMix W (syncConsensusIter cfg hne hcomp hconv W α q0 t).2 n +
            GameTheory.hilbertProjection (individualFeasibleSet cfg n) (hne n) (hcomp n) (hconv n)
              ((syncConsensusIter cfg hne hcomp hconv W α q0 t).1 n -
                α t • playerPseudogradient cfg
                  ((syncConsensusIter cfg hne hcomp hconv W α q0 t).1 n)
                  (clampAggLoad cfg
                    ((N : ℝ) • consensusMix W
                      (syncConsensusIter cfg hne hcomp hconv W α q0 t).2 n))) -
            (syncConsensusIter cfg hne hcomp hconv W α q0 t).1 n)
          = (∑ n, consensusMix W (syncConsensusIter cfg hne hcomp hconv W α q0 t).2 n) +
              (∑ n, GameTheory.hilbertProjection (individualFeasibleSet cfg n)
                (hne n) (hcomp n) (hconv n)
                ((syncConsensusIter cfg hne hcomp hconv W α q0 t).1 n -
                  α t • playerPseudogradient cfg
                    ((syncConsensusIter cfg hne hcomp hconv W α q0 t).1 n)
                    (clampAggLoad cfg
                      ((N : ℝ) • consensusMix W
                        (syncConsensusIter cfg hne hcomp hconv W α q0 t).2 n)))) -
              (∑ n, (syncConsensusIter cfg hne hcomp hconv W α q0 t).1 n) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        _ = (∑ n, (syncConsensusIter cfg hne hcomp hconv W α q0 t).2 n) +
              (∑ n, GameTheory.hilbertProjection (individualFeasibleSet cfg n)
                (hne n) (hcomp n) (hconv n)
                ((syncConsensusIter cfg hne hcomp hconv W α q0 t).1 n -
                  α t • playerPseudogradient cfg
                    ((syncConsensusIter cfg hne hcomp hconv W α q0 t).1 n)
                    (clampAggLoad cfg
                      ((N : ℝ) • consensusMix W
                        (syncConsensusIter cfg hne hcomp hconv W α q0 t).2 n)))) -
              (∑ n, (syncConsensusIter cfg hne hcomp hconv W α q0 t).1 n) := by
            rw [sum_consensusMix hW]
        _ = ∑ n, GameTheory.hilbertProjection (individualFeasibleSet cfg n)
              (hne n) (hcomp n) (hconv n)
              ((syncConsensusIter cfg hne hcomp hconv W α q0 t).1 n -
                α t • playerPseudogradient cfg
                  ((syncConsensusIter cfg hne hcomp hconv W α q0 t).1 n)
                  (clampAggLoad cfg
                    ((N : ℝ) • consensusMix W
                      (syncConsensusIter cfg hne hcomp hconv W α q0 t).2 n))) := by
            rw [ih, aggregatedLoad_def]
            abel

end SynchronousAlgorithm

section DisagreementContraction

variable {N H : ℕ}

private lemma dirichlet_energy_drop {W : Matrix (Fin N) (Fin N) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin N)) (z : Fin N → Profile H) :
    (∑ n, ‖z n‖ ^ 2) - (∑ n, ‖∑ k, W n k • z k‖ ^ 2) =
      (1 / 2 : ℝ) * ∑ k, ∑ l, (∑ n, W n k * W n l) * ‖z k - z l‖ ^ 2 := by
  let M : Fin N → Fin N → ℝ := fun k l ↦ ∑ n, W n k * W n l
  have hM_symm : ∀ k l, M k l = M l k := fun k l ↦ by simp only [M, mul_comm]
  have hM_row : ∀ k, ∑ l, M k l = 1 := by
    intro k
    simp only [M]
    rw [Finset.sum_comm]
    have hinner : ∀ n, ∑ l, W n k * W n l = W n k := by
      intro n
      rw [← Finset.mul_sum, sum_row_of_mem_doublyStochastic hW n, mul_one]
    simp_rw [hinner]
    exact sum_col_of_mem_doublyStochastic hW k
  have hmix_sq :
      ∑ n, ‖∑ k, W n k • z k‖ ^ 2 = ∑ k, ∑ l, M k l * inner ℝ (z k) (z l) := by
    have hterm : ∀ n, ‖∑ k, W n k • z k‖ ^ 2 =
        ∑ k, ∑ l, W n k * W n l * inner ℝ (z k) (z l) := by
      intro n
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [inner_sum, real_inner_smul_left, real_inner_smul_right]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [M, Finset.sum_mul]
  have hdiff_sq :
      ∑ k, ∑ l, M k l * ‖z k - z l‖ ^ 2 =
        2 * (∑ n, ‖z n‖ ^ 2) - 2 * ∑ k, ∑ l, M k l * inner ℝ (z k) (z l) := by
    have hterm : ∀ k l, M k l * ‖z k - z l‖ ^ 2 =
        M k l * ‖z k‖ ^ 2 + M k l * ‖z l‖ ^ 2 - 2 * (M k l * inner ℝ (z k) (z l)) := by
      intro k l
      rw [norm_sub_sq_real]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs1 : ∑ k, ∑ l, M k l * ‖z k‖ ^ 2 = ∑ n, ‖z n‖ ^ 2 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_mul, hM_row k, one_mul]
    have hs2 : ∑ k, ∑ l, M k l * ‖z l‖ ^ 2 = ∑ n, ‖z n‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp_rw [hM_symm _ l]
      rw [← Finset.sum_mul, hM_row l, one_mul]
    have hs3 : ∑ k, ∑ l, 2 * (M k l * inner ℝ (z k) (z l)) =
        2 * ∑ k, ∑ l, M k l * inner ℝ (z k) (z l) := by
      simp_rw [← Finset.mul_sum]
    rw [hs1, hs2, hs3]
    ring
  rw [hmix_sq, hdiff_sq]
  ring

private lemma walk_norm_sub_le {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (z : Fin N → Profile H) {u v : Fin N} (w : G.Walk u v) :
    ‖z u - z v‖ ≤
      (w.length : ℝ) *
        Real.sqrt (∑ a, ∑ b, if G.Adj a b then ‖z a - z b‖ ^ 2 else 0) := by
  let Eedge : ℝ := ∑ a, ∑ b, if G.Adj a b then ‖z a - z b‖ ^ 2 else 0
  let S : ℝ := Real.sqrt Eedge
  change ‖z u - z v‖ ≤ (w.length : ℝ) * S
  induction w with
  | nil => simp [S]
  | @cons a b c hadj w ih =>
      have hedge_sq : ‖z a - z b‖ ^ 2 ≤ Eedge := by
        let f : Fin N → Fin N → ℝ := fun x y ↦ if G.Adj x y then ‖z x - z y‖ ^ 2 else 0
        have hinner : ‖z a - z b‖ ^ 2 ≤ ∑ y, f a y := by
          calc
            ‖z a - z b‖ ^ 2 = f a b := (ite_eq_left_iff.mpr fun h ↦ absurd hadj h).symm
            _ ≤ ∑ y, f a y :=
              Finset.single_le_sum (f := f a) (fun y _ ↦ by dsimp [f]; split_ifs <;> positivity)
                (Finset.mem_univ b)
        exact hinner.trans
          (Finset.single_le_sum (f := fun x ↦ ∑ y, f x y)
            (fun x _ ↦ Finset.sum_nonneg fun y _ ↦ by dsimp [f]; split_ifs <;> positivity)
            (Finset.mem_univ a))
      have hedge : ‖z a - z b‖ ≤ S := by
        rw [← Real.sqrt_sq (norm_nonneg (z a - z b))]
        exact Real.sqrt_le_sqrt hedge_sq
      calc
        ‖z a - z c‖ = ‖(z a - z b) + (z b - z c)‖ := by abel_nf
        _ ≤ ‖z a - z b‖ + ‖z b - z c‖ := norm_add_le _ _
        _ ≤ S + (w.length : ℝ) * S := add_le_add hedge ih
        _ = (((w.cons hadj).length : ℕ) : ℝ) * S := by
            simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
            ring

private lemma sum_norm_sq_le_poincare {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (hN : 2 ≤ N) (hconn : G.Connected) {z : Fin N → Profile H} (hsum : ∑ m, z m = 0) :
    ∑ n, ‖z n‖ ^ 2 ≤
      (N : ℝ) ^ 3 * ∑ a, ∑ b, if G.Adj a b then ‖z a - z b‖ ^ 2 else 0 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega) hN)
  let Eedge : ℝ := ∑ a, ∑ b, if G.Adj a b then ‖z a - z b‖ ^ 2 else 0
  have hE_nonneg : 0 ≤ Eedge :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ by split_ifs <;> positivity
  have hpair : ∀ n m : Fin N, ‖z n - z m‖ ^ 2 ≤ (N : ℝ) ^ 2 * Eedge := by
    intro n m
    obtain ⟨p⟩ := (hconn.preconnected n m).elim_path (p := Nonempty (G.Path n m)) (fun p ↦ ⟨p⟩)
    have hlen_nat : p.1.length ≤ N := by
      have hnd := p.2.support_nodup.length_le_card
      simp only [SimpleGraph.Walk.length_support, Fintype.card_fin] at hnd
      omega
    have hlen : (p.1.length : ℝ) ≤ (N : ℝ) := by exact_mod_cast hlen_nat
    have hw : ‖z n - z m‖ ≤ (p.1.length : ℝ) * Real.sqrt Eedge := walk_norm_sub_le z p.1
    have hle : ‖z n - z m‖ ≤ (N : ℝ) * Real.sqrt Eedge :=
      hw.trans (mul_le_mul_of_nonneg_right hlen (Real.sqrt_nonneg _))
    calc
      ‖z n - z m‖ ^ 2 ≤ ((N : ℝ) * Real.sqrt Eedge) ^ 2 :=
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
      calc
        ∑ m : Fin N, ‖z n - z m‖ ≤ ∑ _m : Fin N, ((N : ℝ) * Real.sqrt Eedge) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          rw [← Real.sqrt_sq (norm_nonneg (z n - z m)),
            ← Real.sqrt_sq (mul_nonneg hN_pos.le (Real.sqrt_nonneg Eedge)),
            mul_pow, Real.sq_sqrt hE_nonneg]
          exact Real.sqrt_le_sqrt (hpair n m)
        _ = (N : ℝ) * ((N : ℝ) * Real.sqrt Eedge) := by simp
    have hzn_le : ‖z n‖ ≤ (N : ℝ) * Real.sqrt Eedge := by nlinarith
    calc
      (N : ℝ) ^ 2 * ‖z n‖ ^ 2 ≤ (N : ℝ) ^ 2 * ((N : ℝ) * Real.sqrt Eedge) ^ 2 := by gcongr
      _ = (N : ℝ) ^ 4 * (Real.sqrt Eedge) ^ 2 := by ring
      _ = (N : ℝ) ^ 4 * Eedge := by rw [Real.sq_sqrt hE_nonneg]
  have htot : (N : ℝ) ^ 2 * ∑ n, ‖z n‖ ^ 2 ≤ (N : ℝ) ^ 5 * Eedge := by
    rw [Finset.mul_sum]
    calc
      ∑ n : Fin N, (N : ℝ) ^ 2 * ‖z n‖ ^ 2 ≤ ∑ _n : Fin N, (N : ℝ) ^ 4 * Eedge :=
        Finset.sum_le_sum fun n _ ↦ hpoint n
      _ = (N : ℝ) ^ 5 * Eedge := by simp; ring
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos hN_pos
  change ∑ n, ‖z n‖ ^ 2 ≤ (N : ℝ) ^ 3 * Eedge
  nlinarith

/-- Geometric disagreement contraction of consensus mixing on any connected communication graph
with `N ≥ 2` and graph-compatible doubly stochastic weights `W`. -/
theorem exists_disagreement_contraction {G : SimpleGraph (Fin N)} (hN : 2 ≤ N)
    (hconn : G.Connected) {W : Matrix (Fin N) (Fin N) ℝ} (hW : IsGraphConsensusWeight G W) :
    ∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∀ y : Fin N → Profile H,
      let yBar : Profile H := (N : ℝ)⁻¹ • ∑ n, y n
      ∑ n, ‖(∑ k, W n k • y k) - yBar‖ ^ 2 ≤ ρ ^ 2 * ∑ n, ‖y n - yBar‖ ^ 2 := by
  classical
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega) hN)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  let adjPairs : Finset (Fin N × Fin N) :=
    Finset.univ.filter (fun p : Fin N × Fin N ↦ G.Adj p.1 p.2)
  have hadj_nonempty : adjPairs.Nonempty := by
    obtain ⟨u0, hadj0⟩ := exists_adj_of_connected hN hconn
    exact ⟨(⟨0, by omega⟩, u0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj0⟩⟩
  let M : Fin N × Fin N → ℝ := fun p ↦ ∑ n, W n p.1 * W n p.2
  have hM_pos : ∀ p ∈ adjPairs, 0 < M p := by
    intro p hp
    have hadj : G.Adj p.1 p.2 := (Finset.mem_filter.mp hp).2
    have hterm : 0 < W p.1 p.1 * W p.1 p.2 :=
      mul_pos (hW.pos_diag p.1) (hW.pos_of_adj hadj)
    have hle : W p.1 p.1 * W p.1 p.2 ≤ M p :=
      Finset.single_le_sum
        (fun n _ ↦ mul_nonneg (hW.nonneg n p.1) (hW.nonneg n p.2))
        (Finset.mem_univ p.1)
    exact lt_of_lt_of_le hterm hle
  let η : ℝ := adjPairs.inf' hadj_nonempty M
  have hη_pos : 0 < η := (Finset.lt_inf'_iff hadj_nonempty).mpr hM_pos
  let c : ℝ := min (1 / 2 : ℝ) (η / (2 * (N : ℝ) ^ 3))
  have hc_pos : 0 < c := lt_min (by norm_num) (div_pos hη_pos (by positivity))
  have hc_le : c ≤ 1 / 2 := min_le_left _ _
  refine ⟨Real.sqrt (1 - c), ⟨Real.sqrt_nonneg _, ?_⟩, ?_⟩
  · rw [Real.sqrt_lt' zero_lt_one]
    linarith
  · intro y yBar
    rw [Real.sq_sqrt (by linarith)]
    let z : Fin N → Profile H := fun n ↦ y n - yBar
    have hz_sum : ∑ n, z n = 0 := by
      simp only [z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hN_ne, one_smul, sub_self]
    have hmix_eq : ∀ n, (∑ k, W n k • y k) - yBar = ∑ k, W n k • z k := by
      intro n
      have h1 : (∑ k, W n k) • yBar = yBar := by rw [hW.sum_row n, one_smul]
      calc
        (∑ k, W n k • y k) - yBar = (∑ k, W n k • y k) - (∑ k, W n k) • yBar := by rw [h1]
        _ = ∑ k, W n k • (y k - yBar) := by
            rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [smul_sub]
    simp_rw [hmix_eq]
    have hdrop := dirichlet_energy_drop hW.mem_doublyStochastic z
    have hpoinc := sum_norm_sq_le_poincare hN hconn hz_sum
    have hdrop_lb : (η / 2) * (∑ a, ∑ b, if G.Adj a b then ‖z a - z b‖ ^ 2 else 0) ≤
        (1 / 2 : ℝ) * ∑ k, ∑ l, (∑ n, W n k * W n l) * ‖z k - z l‖ ^ 2 := by
      have hterm : ∀ k l,
          η * (if G.Adj k l then ‖z k - z l‖ ^ 2 else 0) ≤
            (∑ n, W n k * W n l) * ‖z k - z l‖ ^ 2 := by
        intro k l
        by_cases hadj : G.Adj k l
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hadj h]
          have hmem : (k, l) ∈ adjPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
          exact mul_le_mul_of_nonneg_right (Finset.inf'_le M hmem) (sq_nonneg _)
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hadj, mul_zero]
          exact mul_nonneg
            (Finset.sum_nonneg fun n _ ↦ mul_nonneg (hW.nonneg n k) (hW.nonneg n l))
            (sq_nonneg _)
      have hsum_le :
          η * (∑ k, ∑ l, if G.Adj k l then ‖z k - z l‖ ^ 2 else 0) ≤
            ∑ k, ∑ l, (∑ n, W n k * W n l) * ‖z k - z l‖ ^ 2 := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ hterm k l
      linarith
    have hc_bound : c * ∑ n, ‖z n‖ ^ 2 ≤
        (η / 2) * (∑ a, ∑ b, if G.Adj a b then ‖z a - z b‖ ^ 2 else 0) := by
      have hc_le2 : c ≤ η / (2 * (N : ℝ) ^ 3) := min_le_right _ _
      have hN3_pos : (0 : ℝ) < (N : ℝ) ^ 3 := by positivity
      calc
        c * ∑ n, ‖z n‖ ^ 2 ≤ (η / (2 * (N : ℝ) ^ 3)) * ∑ n, ‖z n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hc_le2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        _ ≤ (η / (2 * (N : ℝ) ^ 3)) *
              ((N : ℝ) ^ 3 * ∑ a, ∑ b, if G.Adj a b then ‖z a - z b‖ ^ 2 else 0) :=
          mul_le_mul_of_nonneg_left hpoinc (by positivity)
        _ = (η / 2) * (∑ a, ∑ b, if G.Adj a b then ‖z a - z b‖ ^ 2 else 0) := by
          field_simp
    linarith

end DisagreementContraction

section Convergence

variable {N H : ℕ}

private lemma summable_mul_of_linear_contraction {E α : ℕ → ℝ} {ρ C1 : ℝ}
    (hE : ∀ t, 0 ≤ E t) (hα : ∀ t, 0 ≤ α t) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hα_sq : Summable (fun t ↦ α t ^ 2)) (hrec : ∀ t, E (t + 1) ≤ ρ * E t + C1 * α t) :
    Summable (fun t ↦ α t * E t) := by
  let r : ℝ := (1 + ρ) / 2
  have hr_lt : r < 1 := by simp [r]; linarith
  have hδ_pos : 0 < r - ρ ^ 2 := by
    have : ρ ^ 2 ≤ ρ := by nlinarith
    simp [r]; linarith
  let C2 : ℝ := (1 + ρ ^ 2 / (r - ρ ^ 2)) * C1 ^ 2
  have hC2_nonneg : 0 ≤ C2 := by positivity
  have hsq_rec : ∀ t, E (t + 1) ^ 2 ≤ r * E t ^ 2 + C2 * α t ^ 2 := by
    intro t
    have hstep1 : E (t + 1) ^ 2 ≤ (ρ * E t + C1 * α t) ^ 2 :=
      pow_le_pow_left₀ (hE (t + 1)) (hrec t) 2
    have hcs : 2 * ρ * E t * (C1 * α t) ≤
        (r - ρ ^ 2) * E t ^ 2 + (ρ ^ 2 / (r - ρ ^ 2)) * (C1 * α t) ^ 2 := by
      have hsq : 0 ≤ (Real.sqrt (r - ρ ^ 2) * E t -
          (ρ / Real.sqrt (r - ρ ^ 2)) * (C1 * α t)) ^ 2 := sq_nonneg _
      have hsqrt_ne : Real.sqrt (r - ρ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hδ_pos).ne'
      have hsq_id :
          (Real.sqrt (r - ρ ^ 2) * E t - (ρ / Real.sqrt (r - ρ ^ 2)) * (C1 * α t)) ^ 2 =
            (r - ρ ^ 2) * E t ^ 2 + (ρ ^ 2 / (r - ρ ^ 2)) * (C1 * α t) ^ 2 -
              2 * ρ * E t * (C1 * α t) := by
        calc
          (Real.sqrt (r - ρ ^ 2) * E t - (ρ / Real.sqrt (r - ρ ^ 2)) * (C1 * α t)) ^ 2
            = (Real.sqrt (r - ρ ^ 2)) ^ 2 * E t ^ 2 +
                (ρ ^ 2 / (Real.sqrt (r - ρ ^ 2)) ^ 2) * (C1 * α t) ^ 2 -
                2 * ρ * (Real.sqrt (r - ρ ^ 2) / Real.sqrt (r - ρ ^ 2)) * E t * (C1 * α t) := by
              ring
          _ = (r - ρ ^ 2) * E t ^ 2 + (ρ ^ 2 / (r - ρ ^ 2)) * (C1 * α t) ^ 2 -
                2 * ρ * E t * (C1 * α t) := by
              rw [Real.sq_sqrt hδ_pos.le, div_self hsqrt_ne]
              ring
      linarith
    calc
      E (t + 1) ^ 2 ≤ (ρ * E t + C1 * α t) ^ 2 := hstep1
      _ = ρ ^ 2 * E t ^ 2 + 2 * ρ * E t * (C1 * α t) + (C1 * α t) ^ 2 := by ring
      _ ≤ ρ ^ 2 * E t ^ 2 + ((r - ρ ^ 2) * E t ^ 2 +
            (ρ ^ 2 / (r - ρ ^ 2)) * (C1 * α t) ^ 2) + (C1 * α t) ^ 2 := by linarith
      _ = r * E t ^ 2 + C2 * α t ^ 2 := by simp [C2]; ring
  have hE_sq : Summable (fun t ↦ E t ^ 2) := by
    refine summable_of_sum_range_le (fun t ↦ sq_nonneg _)
      (c := (E 0 ^ 2 + C2 * ∑' t, α t ^ 2) / (1 - r)) ?_
    intro T
    have hsum_step : ∑ t ∈ Finset.range T, E (t + 1) ^ 2 ≤
        r * ∑ t ∈ Finset.range T, E t ^ 2 + C2 * ∑ t ∈ Finset.range T, α t ^ 2 := by
      calc
        ∑ t ∈ Finset.range T, E (t + 1) ^ 2
          ≤ ∑ t ∈ Finset.range T, (r * E t ^ 2 + C2 * α t ^ 2) :=
            Finset.sum_le_sum fun t _ ↦ hsq_rec t
        _ = r * ∑ t ∈ Finset.range T, E t ^ 2 + C2 * ∑ t ∈ Finset.range T, α t ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hshift : ∑ t ∈ Finset.range T, E t ^ 2 ≤
        E 0 ^ 2 + ∑ t ∈ Finset.range T, E (t + 1) ^ 2 := by
      have h1 : ∑ t ∈ Finset.range T, E t ^ 2 ≤ ∑ t ∈ Finset.range (T + 1), E t ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ T))
          (fun _ _ _ ↦ sq_nonneg _)
      rw [Finset.sum_range_succ'] at h1
      linarith
    have hα_part : ∑ t ∈ Finset.range T, α t ^ 2 ≤ ∑' t, α t ^ 2 :=
      hα_sq.sum_le_tsum (Finset.range T) (fun t _ ↦ sq_nonneg _)
    have h1r : 0 < 1 - r := sub_pos.mpr hr_lt
    rw [le_div_iff₀ h1r]
    nlinarith
  refine Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (hα t) (hE t)) (fun t ↦ ?_)
    ((hα_sq.mul_left (1 / 2)).add (hE_sq.mul_left (1 / 2)))
  have hsq : 0 ≤ (α t - E t) ^ 2 := sq_nonneg _
  linarith

/-- Convergence of Algorithm 2 (`syncConsensusIter`) to the unique variational inequality
solution `qStar` under connected graph-compatible doubly stochastic weights, Robbins-Monro
monotone decreasing step sizes, strong monotonicity of `gamePseudogradient`, uniform Lipschitz
continuity of `playerPseudogradient` in the aggregate load, and bounded pseudogradients. -/
theorem tendsto_syncConsensusIter_of_stronglyMonotone (cfg : DsmConfig N H)
    (hne : ∀ n, (individualFeasibleSet cfg n).Nonempty)
    (hcomp : ∀ n, IsComplete (individualFeasibleSet cfg n))
    (hconv : ∀ n, Convex ℝ (individualFeasibleSet cfg n))
    {G : SimpleGraph (Fin N)} (hN : 2 ≤ N) (hconn : G.Connected)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : IsGraphConsensusWeight G W)
    {α : ℕ → ℝ} (hα_pos : ∀ t, 0 < α t) (_hα_anti : Antitone α)
    (hα_rm : ProbabilityTheory.IsRobbinsMonroStepSize α)
    {q0 qStar : JointProfile N H} (hq0 : q0 ∈ jointFeasibleSet cfg)
    (hqStar : GameTheory.IsVariationalInequalitySol (jointFeasibleSet cfg)
      (gamePseudogradient cfg) qStar)
    {μ : ℝ} (hμ : 0 < μ)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn (jointFeasibleSet cfg) μ
      (gamePseudogradient cfg))
    {B Lagg D : ℝ} (hB : 0 ≤ B) (hLagg : 0 ≤ Lagg) (hD : 0 ≤ D)
    (hgrad_bdd : ∀ t n,
      ‖playerPseudogradient cfg ((syncConsensusIter cfg hne hcomp hconv W α q0 t).1 n)
        (clampAggLoad cfg
          ((N : ℝ) • consensusMix W (syncConsensusIter cfg hne hcomp hconv W α q0 t).2 n))‖ ≤ B)
    (hlip : ∀ (t : ℕ) (n : Fin N),
      ‖playerPseudogradient cfg ((syncConsensusIter cfg hne hcomp hconv W α q0 t).1 n)
          (clampAggLoad cfg
            ((N : ℝ) • consensusMix W (syncConsensusIter cfg hne hcomp hconv W α q0 t).2 n)) -
        playerPseudogradient cfg ((syncConsensusIter cfg hne hcomp hconv W α q0 t).1 n)
          (aggregatedLoad (syncConsensusIter cfg hne hcomp hconv W α q0 t).1)‖ ≤
      Lagg *
        ‖clampAggLoad cfg
            ((N : ℝ) • consensusMix W (syncConsensusIter cfg hne hcomp hconv W α q0 t).2 n) -
          aggregatedLoad (syncConsensusIter cfg hne hcomp hconv W α q0 t).1‖)
    (hdiam : ∀ q₁ ∈ jointFeasibleSet cfg, ∀ q₂ ∈ jointFeasibleSet cfg, ‖q₁ - q₂‖ ≤ D) :
    Filter.Tendsto (fun t ↦ (syncConsensusIter cfg hne hcomp hconv W α q0 t).1)
      Filter.atTop (𝓝 qStar) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega) hN)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  obtain ⟨ρ, ⟨hρ0, hρ1⟩, hcontr⟩ := exists_disagreement_contraction (H := H) hN hconn hW
  let q : ℕ → JointProfile N H := fun t ↦ (syncConsensusIter cfg hne hcomp hconv W α q0 t).1
  let qHat : ℕ → JointProfile N H := fun t ↦ (syncConsensusIter cfg hne hcomp hconv W α q0 t).2
  let qBar : ℕ → Profile H := fun t ↦ (N : ℝ)⁻¹ • ∑ n, q t n
  have hq_mem : ∀ t, q t ∈ jointFeasibleSet cfg :=
    syncConsensusIter_fst_mem_jointFeasibleSet cfg hne hcomp hconv W α hq0
  have hqHat_avg : ∀ t, (N : ℝ)⁻¹ • ∑ n, qHat t n = qBar t := by
    intro t
    have hsum := sum_syncConsensusIter_snd_eq_aggregatedLoad cfg hne hcomp hconv
      hW.mem_doublyStochastic α q0 t
    simp only [qBar, qHat, q, hsum, aggregatedLoad_def]
  let E : ℕ → ℝ := fun t ↦ Real.sqrt (∑ n, ‖qHat t n - qBar t‖ ^ 2)
  have hE_nonneg : ∀ t, 0 ≤ E t := fun _ ↦ Real.sqrt_nonneg _
  have hE_sq : ∀ t, E t ^ 2 = ∑ n, ‖qHat t n - qBar t‖ ^ 2 := fun t ↦
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hstep_norm : ∀ t n, ‖q (t + 1) n - q t n‖ ≤ α t * B := by
    intro t n
    have hqn_mem : q t n ∈ individualFeasibleSet cfg n :=
      (mem_jointFeasibleSet_iff.mp (hq_mem t)) n
    have hproj_self : GameTheory.hilbertProjection (individualFeasibleSet cfg n)
        (hne n) (hcomp n) (hconv n) (q t n) = q t n :=
      GameTheory.hilbertProjection_eq_self (hne n) (hcomp n) (hconv n) hqn_mem
    have hlip_proj := GameTheory.lipschitzWith_one_hilbertProjection
      (individualFeasibleSet cfg n) (hne n) (hcomp n) (hconv n)
    have hdist := hlip_proj.dist_le_mul
      (q t n - α t • playerPseudogradient cfg (q t n)
        (clampAggLoad cfg ((N : ℝ) • consensusMix W (qHat t) n)))
      (q t n)
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, hproj_self, sub_sub_cancel_left,
      norm_neg, norm_smul, Real.norm_of_nonneg (hα_pos t).le] at hdist
    exact hdist.trans (mul_le_mul_of_nonneg_left (hgrad_bdd t n) (hα_pos t).le)
  have hE_rec : ∀ t, E (t + 1) ≤ ρ * E t + (Real.sqrt (N : ℝ) * B) * α t := by
    intro t
    let v : JointProfile N H := WithLp.toLp 2 (fun n ↦ consensusMix W (qHat t) n - qBar t)
    let d : JointProfile N H := WithLp.toLp 2 (fun n ↦ q (t + 1) n - q t n)
    let dBar : Profile H := (N : ℝ)⁻¹ • ∑ n, d n
    let dCent : JointProfile N H := WithLp.toLp 2 (fun n ↦ d n - dBar)
    have hqBar_step : qBar (t + 1) = qBar t + dBar := by
      simp only [qBar, dBar, d, Finset.sum_sub_distrib, smul_sub]
      abel
    have hdecomp : WithLp.toLp 2 (fun n ↦ qHat (t + 1) n - qBar (t + 1)) = v + dCent := by
      ext n h
      change (consensusMix W (qHat t) n + q (t + 1) n - q t n - qBar (t + 1)) h =
        ((consensusMix W (qHat t) n - qBar t) + (q (t + 1) n - q t n - dBar)) h
      rw [hqBar_step]
      have hvec : consensusMix W (qHat t) n + q (t + 1) n - q t n - (qBar t + dBar) =
          (consensusMix W (qHat t) n - qBar t) + (q (t + 1) n - q t n - dBar) := by abel
      rw [hvec]
    have hEnext_eq : E (t + 1) = ‖WithLp.toLp 2 (fun n ↦ qHat (t + 1) n - qBar (t + 1))‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _),
        PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin N ↦ Profile H)]
    have hv_le : ‖v‖ ≤ ρ * E t := by
      have hv_sq : ‖v‖ ^ 2 ≤ (ρ * E t) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin N ↦ Profile H), mul_pow, hE_sq t]
        have hc := hcontr (qHat t)
        dsimp only at hc
        rw [hqHat_avg t] at hc
        exact hc
      rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_sq (mul_nonneg hρ0 (hE_nonneg t))]
      exact Real.sqrt_le_sqrt hv_sq
    have hd_le : ‖d‖ ≤ Real.sqrt (N : ℝ) * B * α t := by
      have hd_sq : ‖d‖ ^ 2 ≤ (Real.sqrt (N : ℝ) * B * α t) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin N ↦ Profile H)]
        calc
          ∑ n : Fin N, ‖d n‖ ^ 2 ≤ ∑ _n : Fin N, (α t * B) ^ 2 :=
            Finset.sum_le_sum fun n _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hstep_norm t n) 2
          _ = (N : ℝ) * (α t * B) ^ 2 := by simp
          _ = (Real.sqrt (N : ℝ)) ^ 2 * (α t * B) ^ 2 := by rw [Real.sq_sqrt hN_pos.le]
          _ = (Real.sqrt (N : ℝ) * B * α t) ^ 2 := by ring
      rw [← Real.sqrt_sq (norm_nonneg d),
        ← Real.sqrt_sq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hB) (hα_pos t).le)]
      exact Real.sqrt_le_sqrt hd_sq
    have hdCent_le : ‖dCent‖ ≤ ‖d‖ := by
      have hd_sum : ∑ n, d n = (N : ℝ) • dBar := by
        simp only [dBar, smul_smul, mul_inv_cancel₀ hN_ne, one_smul]
      have hsq : ‖dCent‖ ^ 2 ≤ ‖d‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin N ↦ Profile H),
          PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin N ↦ Profile H)]
        change ∑ n, ‖d n - dBar‖ ^ 2 ≤ ∑ n, ‖d n‖ ^ 2
        have hterm : ∀ n, ‖d n - dBar‖ ^ 2 =
            ‖d n‖ ^ 2 - 2 * inner ℝ (d n) dBar + ‖dBar‖ ^ 2 := fun n ↦ norm_sub_sq_real _ _
        simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← sum_inner, hd_sum, real_inner_smul_left, real_inner_self_eq_norm_sq,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        rw [← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul]
        nlinarith [sq_nonneg ‖dBar‖]
      rw [← Real.sqrt_sq (norm_nonneg dCent), ← Real.sqrt_sq (norm_nonneg d)]
      exact Real.sqrt_le_sqrt hsq
    calc
      E (t + 1) = ‖v + dCent‖ := by rw [hEnext_eq, hdecomp]
      _ ≤ ‖v‖ + ‖dCent‖ := norm_add_le _ _
      _ ≤ ρ * E t + Real.sqrt (N : ℝ) * B * α t := by linarith
  have hαE_sum : Summable (fun t ↦ α t * E t) :=
    summable_mul_of_linear_contraction hE_nonneg (fun t ↦ (hα_pos t).le) hρ0 hρ1
      hα_rm.summable_sq hE_rec
  let u : ℕ → ℝ := fun t ↦ ‖q t - qStar‖ ^ 2
  let γ : ℕ → ℝ := fun t ↦
    2 * Lagg * (N : ℝ) * Real.sqrt (N : ℝ) * D * (α t * E t) +
      (N : ℝ) * B ^ 2 * α t ^ 2
  have hu_rec : ∀ t, u (t + 1) ≤ (1 - 2 * μ * α t) * u t + (2 * μ * α t) * 0 + γ t := by
    intro t
    let g : Fin N → Profile H := fun n ↦
      playerPseudogradient cfg (q t n) (clampAggLoad cfg ((N : ℝ) • consensusMix W (qHat t) n))
    have hcoord_sq : ∀ n, ‖q (t + 1) n - qStar n‖ ^ 2 ≤
        ‖q t n - qStar n‖ ^ 2 - 2 * α t * inner ℝ (g n) (q t n - qStar n) +
          α t ^ 2 * ‖g n‖ ^ 2 := by
      intro n
      have hqStar_mem : qStar n ∈ individualFeasibleSet cfg n :=
        (mem_jointFeasibleSet_iff.mp hqStar.mem) n
      have hproj_star : GameTheory.hilbertProjection (individualFeasibleSet cfg n)
          (hne n) (hcomp n) (hconv n) (qStar n) = qStar n :=
        GameTheory.hilbertProjection_eq_self (hne n) (hcomp n) (hconv n) hqStar_mem
      have hlip_proj := GameTheory.lipschitzWith_one_hilbertProjection
        (individualFeasibleSet cfg n) (hne n) (hcomp n) (hconv n)
      have hdist := hlip_proj.dist_le_mul (q t n - α t • g n) (qStar n)
      simp only [NNReal.coe_one, one_mul, dist_eq_norm, hproj_star] at hdist
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hdist 2
      have hexp : ‖q t n - α t • g n - qStar n‖ ^ 2 =
          ‖q t n - qStar n‖ ^ 2 - 2 * α t * inner ℝ (g n) (q t n - qStar n) +
            α t ^ 2 * ‖g n‖ ^ 2 := by
        have hrearr : q t n - α t • g n - qStar n = (q t n - qStar n) - α t • g n := by abel
        rw [hrearr, norm_sub_sq_real, inner_smul_right, real_inner_comm (q t n - qStar n) (g n),
          norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      exact hsq.trans_eq hexp
    have hsum_sq : u (t + 1) ≤
        u t - 2 * α t * ∑ n, inner ℝ (g n) (q t n - qStar n) +
          α t ^ 2 * ∑ n, ‖g n‖ ^ 2 := by
      simp only [u, PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin N ↦ Profile H), PiLp.sub_apply]
      calc
        ∑ n, ‖q (t + 1) n - qStar n‖ ^ 2
          ≤ ∑ n, (‖q t n - qStar n‖ ^ 2 - 2 * α t * inner ℝ (g n) (q t n - qStar n) +
              α t ^ 2 * ‖g n‖ ^ 2) := Finset.sum_le_sum fun n _ ↦ hcoord_sq n
        _ = (∑ n, ‖q t n - qStar n‖ ^ 2) - 2 * α t * ∑ n, inner ℝ (g n) (q t n - qStar n) +
              α t ^ 2 * ∑ n, ‖g n‖ ^ 2 := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hvi : μ * u t ≤ inner ℝ (gamePseudogradient cfg (q t)) (q t - qStar) := by
      have hs := (GameTheory.isStronglyMonotoneOperatorOn_iff.mp hstrong) (q t) (hq_mem t)
        qStar hqStar.mem
      have hv := hqStar.inner_nonneg (hq_mem t)
      rw [inner_sub_left] at hs
      linarith
    have hinner_split :
        ∑ n, inner ℝ (g n) (q t n - qStar n) =
          inner ℝ (gamePseudogradient cfg (q t)) (q t - qStar) +
            ∑ n, inner ℝ (g n - gamePseudogradient cfg (q t) n) (q t n - qStar n) := by
      rw [PiLp.inner_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      change inner ℝ (g n) (q t n - qStar n) =
        inner ℝ (gamePseudogradient cfg (q t) n) (q t n - qStar n) +
          inner ℝ (g n - gamePseudogradient cfg (q t) n) (q t n - qStar n)
      rw [← inner_add_left, add_sub_cancel]
    have herr_sum :
        |∑ n, inner ℝ (g n - gamePseudogradient cfg (q t) n) (q t n - qStar n)| ≤
          Lagg * (N : ℝ) * Real.sqrt (N : ℝ) * D * E t := by
      have hcoord_err : ∀ n,
          ‖g n - gamePseudogradient cfg (q t) n‖ ≤
            Lagg * (N : ℝ) * ∑ k, W n k * ‖qHat t k - qBar t‖ := by
        intro n
        rw [gamePseudogradient_apply]
        have h1 := hlip t n
        have hagg_eq : aggregatedLoad (q t) = (N : ℝ) • qBar t := by
          simp [qBar, aggregatedLoad_def, smul_smul, mul_inv_cancel₀ hN_ne]
        have hmix_diff : (N : ℝ) • consensusMix W (qHat t) n - aggregatedLoad (q t) =
            (N : ℝ) • ∑ k, W n k • (qHat t k - qBar t) := by
          rw [hagg_eq, ← smul_sub]
          congr 1
          have hrow1 : (∑ k, W n k) • qBar t = qBar t := by
            rw [hW.sum_row n, one_smul]
          calc
            consensusMix W (qHat t) n - qBar t
              = (∑ k, W n k • qHat t k) - (∑ k, W n k) • qBar t := by rw [consensusMix_apply, hrow1]
            _ = ∑ k, W n k • (qHat t k - qBar t) := by
                rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [smul_sub]
        have hnorm_diff : ‖(N : ℝ) • consensusMix W (qHat t) n - aggregatedLoad (q t)‖ ≤
            (N : ℝ) * ∑ k, W n k * ‖qHat t k - qBar t‖ := by
          rw [hmix_diff, norm_smul, Real.norm_of_nonneg hN_pos.le]
          gcongr
          calc
            ‖∑ k, W n k • (qHat t k - qBar t)‖ ≤ ∑ k, ‖W n k • (qHat t k - qBar t)‖ :=
              norm_sum_le _ _
            _ = ∑ k, W n k * ‖qHat t k - qBar t‖ := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [norm_smul, Real.norm_of_nonneg (hW.nonneg n k)]
        calc
          ‖g n - playerPseudogradient cfg (q t n) (aggregatedLoad (q t))‖
            ≤ Lagg *
                ‖clampAggLoad cfg ((N : ℝ) • consensusMix W (qHat t) n) -
                  aggregatedLoad (q t)‖ := h1
          _ = Lagg *
                ‖clampAggLoad cfg ((N : ℝ) • consensusMix W (qHat t) n) -
                  clampAggLoad cfg (aggregatedLoad (q t))‖ := by
              rw [clampAggLoad_aggregatedLoad (hq_mem t)]
          _ ≤ Lagg * ‖(N : ℝ) • consensusMix W (qHat t) n - aggregatedLoad (q t)‖ :=
              mul_le_mul_of_nonneg_left (norm_clampAggLoad_sub_le cfg _ _) hLagg
          _ ≤ Lagg * ((N : ℝ) * ∑ k, W n k * ‖qHat t k - qBar t‖) :=
              mul_le_mul_of_nonneg_left hnorm_diff hLagg
          _ = Lagg * (N : ℝ) * ∑ k, W n k * ‖qHat t k - qBar t‖ := by ring
      have hq_coord_le : ∀ n, ‖q t n - qStar n‖ ≤ D := by
        intro n
        have h1 : ‖q t n - qStar n‖ ≤ ‖q t - qStar‖ := by
          rw [← Real.sqrt_sq (norm_nonneg (q t n - qStar n)),
            ← Real.sqrt_sq (norm_nonneg (q t - qStar)),
            PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin N ↦ Profile H)]
          exact Real.sqrt_le_sqrt
            (Finset.single_le_sum (f := fun i : Fin N ↦ ‖(q t - qStar).ofLp i‖ ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ n))
        exact h1.trans (hdiam (q t) (hq_mem t) qStar hqStar.mem)
      have hsum_z_le : ∑ k, ‖qHat t k - qBar t‖ ≤ Real.sqrt (N : ℝ) * E t := by
        let a : Fin N → ℝ := fun k ↦ ‖qHat t k - qBar t‖
        have hcs_fin : (∑ k : Fin N, a k) ^ 2 ≤ (N : ℝ) * ∑ k : Fin N, a k ^ 2 := by
          have hnonneg : 0 ≤ ∑ j : Fin N, ∑ k : Fin N, (a j - a k) ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          have hexp : ∑ j : Fin N, ∑ k : Fin N, (a j - a k) ^ 2 =
              2 * (N : ℝ) * ∑ k : Fin N, a k ^ 2 - 2 * (∑ k : Fin N, a k) ^ 2 := by
            have hterm : ∀ j k : Fin N, (a j - a k) ^ 2 = a j ^ 2 + a k ^ 2 - 2 * (a j * a k) :=
              fun j k ↦ by ring
            simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
              ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            simp_rw [← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul, ← Finset.mul_sum, sq]
            ring
          linarith
        have hsq : (∑ k, a k) ^ 2 ≤ (Real.sqrt (N : ℝ) * E t) ^ 2 := by
          calc
            (∑ k, a k) ^ 2 ≤ (N : ℝ) * ∑ k, a k ^ 2 := hcs_fin
            _ = (N : ℝ) * E t ^ 2 := by simp [a, hE_sq t]
            _ = (Real.sqrt (N : ℝ)) ^ 2 * E t ^ 2 := by rw [Real.sq_sqrt hN_pos.le]
            _ = (Real.sqrt (N : ℝ) * E t) ^ 2 := by ring
        rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
          ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (hE_nonneg t))]
        exact Real.sqrt_le_sqrt hsq
      have hLND_nonneg : 0 ≤ Lagg * (N : ℝ) * D :=
        mul_nonneg (mul_nonneg hLagg hN_pos.le) hD
      calc
        |∑ n, inner ℝ (g n - gamePseudogradient cfg (q t) n) (q t n - qStar n)|
          ≤ ∑ n, |inner ℝ (g n - gamePseudogradient cfg (q t) n) (q t n - qStar n)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n, ‖g n - gamePseudogradient cfg (q t) n‖ * ‖q t n - qStar n‖ :=
            Finset.sum_le_sum fun n _ ↦ abs_real_inner_le_norm _ _
        _ ≤ ∑ n, (Lagg * (N : ℝ) * ∑ k, W n k * ‖qHat t k - qBar t‖) * D := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            have hleft_nonneg : 0 ≤ Lagg * (N : ℝ) * ∑ k, W n k * ‖qHat t k - qBar t‖ :=
              mul_nonneg (mul_nonneg hLagg hN_pos.le)
                (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hW.nonneg n k) (norm_nonneg _))
            exact mul_le_mul (hcoord_err n) (hq_coord_le n) (norm_nonneg _) hleft_nonneg
        _ = Lagg * (N : ℝ) * D * ∑ n, ∑ k, W n k * ‖qHat t k - qBar t‖ := by
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
            ring
        _ = Lagg * (N : ℝ) * D * ∑ k, ‖qHat t k - qBar t‖ := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← Finset.sum_mul, hW.sum_col k, one_mul]
        _ ≤ Lagg * (N : ℝ) * D * (Real.sqrt (N : ℝ) * E t) :=
            mul_le_mul_of_nonneg_left hsum_z_le hLND_nonneg
        _ = Lagg * (N : ℝ) * Real.sqrt (N : ℝ) * D * E t := by ring
    have hgrad_sum : ∑ n, ‖g n‖ ^ 2 ≤ (N : ℝ) * B ^ 2 := by
      calc
        ∑ n : Fin N, ‖g n‖ ^ 2 ≤ ∑ _n : Fin N, B ^ 2 :=
          Finset.sum_le_sum fun n _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hgrad_bdd t n) 2
        _ = (N : ℝ) * B ^ 2 := by simp
    have hneg_err : -∑ n, inner ℝ (g n - gamePseudogradient cfg (q t) n) (q t n - qStar n) ≤
        Lagg * (N : ℝ) * Real.sqrt (N : ℝ) * D * E t :=
      (neg_le_abs _).trans herr_sum
    have hαt_nonneg : 0 ≤ α t := (hα_pos t).le
    have h1 : u (t + 1) ≤ u t - 2 * α t * (μ * u t -
        Lagg * (N : ℝ) * Real.sqrt (N : ℝ) * D * E t) + α t ^ 2 * ((N : ℝ) * B ^ 2) := by
      have hinner_lb : μ * u t - Lagg * (N : ℝ) * Real.sqrt (N : ℝ) * D * E t ≤
          ∑ n, inner ℝ (g n) (q t n - qStar n) := by
        linarith [hinner_split, hvi, hneg_err]
      have hmul1 : 2 * α t * (μ * u t - Lagg * (N : ℝ) * Real.sqrt (N : ℝ) * D * E t) ≤
          2 * α t * ∑ n, inner ℝ (g n) (q t n - qStar n) :=
        mul_le_mul_of_nonneg_left hinner_lb (by positivity)
      have hmul2 : α t ^ 2 * ∑ n, ‖g n‖ ^ 2 ≤ α t ^ 2 * ((N : ℝ) * B ^ 2) :=
        mul_le_mul_of_nonneg_left hgrad_sum (sq_nonneg _)
      linarith
    calc
      u (t + 1) ≤ u t - 2 * α t * (μ * u t -
          Lagg * (N : ℝ) * Real.sqrt (N : ℝ) * D * E t) + α t ^ 2 * ((N : ℝ) * B ^ 2) := h1
      _ = (1 - 2 * μ * α t) * u t + (2 * μ * α t) * 0 + γ t := by
          simp only [γ]
          ring
  have hα_scaled_ns : ¬ Summable (fun t ↦ 2 * μ * α t) :=
    (hα_rm.const_mul (by linarith : 0 < 2 * μ)).not_summable
  have hα_scaled_le : ∀ᶠ t in Filter.atTop, 2 * μ * α t ≤ 1 := by
    have hlim : Filter.Tendsto (fun t ↦ 2 * μ * α t) Filter.atTop (𝓝 0) := by
      simpa using hα_rm.tendsto_zero.const_mul (2 * μ)
    filter_upwards [hlim.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t ht
    exact ht.le
  have hγ_sum : Summable γ :=
    (hαE_sum.mul_left (2 * Lagg * (N : ℝ) * Real.sqrt (N : ℝ) * D)).add
      (hα_rm.summable_sq.mul_left ((N : ℝ) * B ^ 2))
  have hu_tendsto : Filter.Tendsto u Filter.atTop (𝓝 0) :=
    ProbabilityTheory.tendsto_zero_of_contraction_perturbation
      (fun _ ↦ sq_nonneg _)
      (fun t ↦ mul_nonneg (by positivity) (hα_pos t).le)
      (fun t ↦ add_nonneg
        (mul_nonneg (by positivity) (mul_nonneg (hα_pos t).le (hE_nonneg t)))
        (mul_nonneg (by positivity) (sq_nonneg _)))
      hα_scaled_ns
      hα_scaled_le
      tendsto_const_nhds
      hγ_sum
      (Filter.Eventually.of_forall hu_rec)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_tendsto : Filter.Tendsto (fun t ↦ Real.sqrt (u t)) Filter.atTop (𝓝 (Real.sqrt 0)) :=
    hu_tendsto.sqrt
  rw [Real.sqrt_zero] at hnorm_tendsto
  refine hnorm_tendsto.congr fun t ↦ ?_
  exact Real.sqrt_sq (norm_nonneg _)

/-- Convergence of `Algorithm 2` (`Proposition 3`) under the
price exponent condition $2 \le N$ and $b_h < 3 + 4 / (N - 1)$ of Proposition 1, connected graph
weights `IsGraphConsensusWeight G W`, and Robbins–Monro step sizes. -/
theorem tendsto_syncConsensusIter_of_priceExpB (cfg : DsmConfig N H)
    (hN : 2 ≤ N) (hb : ∀ h, cfg.priceExpB h < 3 + 4 / ((N : ℝ) - 1))
    {G : SimpleGraph (Fin N)} (hconn : G.Connected)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : IsGraphConsensusWeight G W)
    {α : ℕ → ℝ} (hα_pos : ∀ t, 0 < α t) (hα_anti : Antitone α)
    (hα_rm : ProbabilityTheory.IsRobbinsMonroStepSize α)
    {q0 : JointProfile N H} (hq0 : q0 ∈ jointFeasibleSet cfg) :
    ∃! qStar, IsDsmNashEquilibrium cfg qStar ∧
      Filter.Tendsto
        (fun t ↦ (syncConsensusIter cfg (individualFeasibleSet_nonempty cfg)
          (fun n ↦ (individualFeasibleSet_isClosed cfg n).isComplete)
          (individualFeasibleSet_convex cfg) W α q0 t).1)
        Filter.atTop (𝓝 qStar) := by
  have hne := individualFeasibleSet_nonempty cfg
  have hcomp : ∀ n, IsComplete (individualFeasibleSet cfg n) :=
    fun n ↦ (individualFeasibleSet_isClosed cfg n).isComplete
  have hconv := individualFeasibleSet_convex cfg
  obtain ⟨qStar, hqStar_ne, huniq⟩ := existsUnique_isDsmNashEquilibrium cfg hN hb
  obtain ⟨μ, hμ, hstrong⟩ := exists_strongMonotoneConst_gamePseudogradient cfg hN hb
  have hqStar_vi :
      GameTheory.IsVariationalInequalitySol (jointFeasibleSet cfg)
        (gamePseudogradient cfg) qStar :=
    (isDsmNashEquilibrium_iff_isVariationalInequalitySol cfg qStar).mp hqStar_ne
  obtain ⟨R, hR⟩ := (jointFeasibleSet_isCompact cfg).isBounded.subset_closedBall 0
  let D : ℝ := max (2 * R) 0
  have hD : 0 ≤ D := le_max_right _ _
  have hdiam : ∀ q₁ ∈ jointFeasibleSet cfg, ∀ q₂ ∈ jointFeasibleSet cfg, ‖q₁ - q₂‖ ≤ D := by
    intro q₁ hq₁ q₂ hq₂
    have h1 : ‖q₁‖ ≤ R := by simpa [dist_zero_right] using hR hq₁
    have h2 : ‖q₂‖ ≤ R := by simpa [dist_zero_right] using hR hq₂
    calc ‖q₁ - q₂‖ ≤ ‖q₁‖ + ‖q₂‖ := norm_sub_le q₁ q₂
      _ ≤ R + R := add_le_add h1 h2
      _ = 2 * R := by ring
      _ ≤ D := le_max_left _ _
  let q : ℕ → JointProfile N H := fun t ↦ (syncConsensusIter cfg hne hcomp hconv W α q0 t).1
  let qHat : ℕ → JointProfile N H := fun t ↦ (syncConsensusIter cfg hne hcomp hconv W α q0 t).2
  have hq_mem : ∀ t, q t ∈ jointFeasibleSet cfg :=
    syncConsensusIter_fst_mem_jointFeasibleSet cfg hne hcomp hconv W α hq0
  let Rq : ℝ := max R 0
  have hq_norm : ∀ t n, ‖q t n‖ ≤ Rq := by
    intro t n
    have h1 : ‖q t‖ ≤ Rq :=
      (by simpa [dist_zero_right] using hR (hq_mem t) : ‖q t‖ ≤ R).trans (le_max_left _ _)
    exact (PiLp.norm_apply_le (q t) n).trans h1
  let Rbox : ℝ := Real.sqrt (∑ h : Fin H, (∑ m, cfg.qMax m h) ^ 2)
  have hclamp_norm : ∀ y : Profile H, ‖clampAggLoad cfg y‖ ≤ Rbox := by
    intro y
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun h _ ↦ ?_)
    have hbox := mem_box_clampAggLoad cfg y h
    have hmin_nn : 0 ≤ ∑ m, cfg.qMin m h :=
      Finset.sum_nonneg fun m _ ↦ cfg.nonneg_qMin m h
    have h0 : 0 ≤ clampAggLoad cfg y h := hmin_nn.trans hbox.1
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact pow_le_pow_left₀ h0 hbox.2 2
  let Rbig : ℝ := max Rq Rbox
  have hcont_F : Continuous (fun p : Profile H × Profile H ↦
      ‖playerPseudogradient cfg p.1 p.2‖) := by
    refine Continuous.norm ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun h ↦ ?_))
    simp only [slotPseudogradient_apply]
    have hp_nn : 0 ≤ cfg.priceExpB h - 1 := sub_nonneg.mpr (cfg.one_le_priceExpB h)
    exact (continuous_const.mul
      ((Real.continuous_rpow_const hp_nn).comp
        ((PiLp.continuous_apply 2 _ h).comp continuous_snd))).mul
      ((continuous_const.mul ((PiLp.continuous_apply 2 _ h).comp continuous_fst)).add
        ((PiLp.continuous_apply 2 _ h).comp continuous_snd)) |>.add continuous_const
  obtain ⟨B₀, hB₀⟩ :=
    (isCompact_closedBall (0 : Profile H × Profile H) Rbig).exists_bound_of_continuousOn
      hcont_F.continuousOn
  let B : ℝ := max B₀ 0
  have hB : 0 ≤ B := le_max_right _ _
  have hgrad_bdd : ∀ t n,
      ‖playerPseudogradient cfg ((syncConsensusIter cfg hne hcomp hconv W α q0 t).1 n)
        (clampAggLoad cfg
          ((N : ℝ) • consensusMix W
            (syncConsensusIter cfg hne hcomp hconv W α q0 t).2 n))‖ ≤ B := by
    intro t n
    have hp1 : ‖q t n‖ ≤ Rbig := (hq_norm t n).trans (le_max_left _ _)
    have hp2 : ‖clampAggLoad cfg ((N : ℝ) • consensusMix W (qHat t) n)‖ ≤ Rbig :=
      (hclamp_norm _).trans (le_max_right _ _)
    have hmem : (q t n, clampAggLoad cfg ((N : ℝ) • consensusMix W (qHat t) n)) ∈
        Metric.closedBall (0 : Profile H × Profile H) Rbig := by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      exact max_le hp1 hp2
    have hbnd := hB₀ _ hmem
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hbnd
    exact hbnd.trans (le_max_left _ _)
  obtain ⟨Lagg, hLagg, hlip_box⟩ := exists_lipschitzConst_playerPseudogradient_agg cfg
  have hlip_traj : ∀ (t : ℕ) (n : Fin N),
      ‖playerPseudogradient cfg ((syncConsensusIter cfg hne hcomp hconv W α q0 t).1 n)
          (clampAggLoad cfg
            ((N : ℝ) • consensusMix W (syncConsensusIter cfg hne hcomp hconv W α q0 t).2 n)) -
        playerPseudogradient cfg ((syncConsensusIter cfg hne hcomp hconv W α q0 t).1 n)
          (aggregatedLoad (syncConsensusIter cfg hne hcomp hconv W α q0 t).1)‖ ≤
      Lagg *
        ‖clampAggLoad cfg
            ((N : ℝ) • consensusMix W (syncConsensusIter cfg hne hcomp hconv W α q0 t).2 n) -
          aggregatedLoad (syncConsensusIter cfg hne hcomp hconv W α q0 t).1‖ := by
    intro t n
    have hqn_mem : (syncConsensusIter cfg hne hcomp hconv W α q0 t).1 n ∈
        individualFeasibleSet cfg n :=
      (mem_jointFeasibleSet_iff.mp (hq_mem t)) n
    have hagg_box : ∀ h, (∑ m, cfg.qMin m h) ≤ aggregatedLoad (q t) h ∧
        aggregatedLoad (q t) h ≤ ∑ m, cfg.qMax m h := by
      rw [← clampAggLoad_aggregatedLoad (hq_mem t)]
      exact mem_box_clampAggLoad cfg _
    exact hlip_box n _ hqn_mem _ (mem_box_clampAggLoad cfg _) _ hagg_box
  refine ⟨qStar, ⟨hqStar_ne, tendsto_syncConsensusIter_of_stronglyMonotone cfg hne hcomp hconv
    hN hconn hW hα_pos hα_anti hα_rm hq0 hqStar_vi hμ hstrong hB hLagg.le hD
    hgrad_bdd hlip_traj hdiam⟩, ?_⟩
  intro q' hq'
  exact huniq q' hq'.1

end Convergence

end

end Papers.arxiv_1306_3383
