module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinglei Song, "On the Independent Set and
   Common Subgraph Problems in Random Graphs", arXiv:1308.1556, https://arxiv.org/abs/1308.1556.
   Original paper copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1308_1556.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Probability.Concentration
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree Concentration in Erdős–Rényi Random Graphs (Lemmas 2.1 and 3.1)

Formalizes the two degree-concentration lemmas of `arXiv:1308.1556` using Hoeffding's inequality
on `Cslib.Probability.PMF.pi` (`CslibFrontier.Probability.Concentration`) combined with the
handshaking identity `SimpleGraph.sum_degrees_eq_twice_card_edges`:

- **Lemma 2.1** (`\label{lm1}`, `main.tex:170-203`): `lemma_2_1`, proving that for sufficiently
  large `n`, a random graph $G(n, p)$ contains a vertex of degree at least $(p - \varepsilon) n$
  with probability at least $1 - 2^{-\mu n^2}$, together with `lemma_2_1_small_n_counterexample`
  showing why the large-`n` condition (used in the paper's proof at `main.tex:188`) is necessary
  at $n = 1$.
- **Lemma 3.1** (`\label{lm2}`, `main.tex:335-355`): `lemma_3_1`, proving that for every `n`, a
  random graph $G(n, p)$ contains a vertex of degree at most $(p + \varepsilon) n$ with probability
  at least $1 - 2^{-\mu n^2}$.

We also export induced-subgraph corollaries (`prob_induce_no_high_deg_le` and
`prob_induce_no_low_deg_le`) used by the unconditioned subgraph-decomposition proofs of Theorems
2.1 and 3.1.
-/

public section

namespace Papers.arxiv_1308_1556

open Cslib.Probability.PMF
open scoped BigOperators ENNReal NNReal

/-! ### Helper identities for edge counts and binomial cardinalities -/

private lemma card_nonDiag_fin (n : ℕ) :
    (Fintype.card {e : Sym2 (Fin n) // ¬ e.IsDiag} : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have hcard : Fintype.card {e : Sym2 (Fin n) // ¬ e.IsDiag} = n.choose 2 := by
    simpa [Fintype.card_fin] using Sym2.card_subtype_not_diag (α := Fin n)
  rw [hcard, Nat.choose_two_right]
  cases n with
  | zero => simp
  | succ k =>
    have hmul : (k + 1) * k = 2 * ((k + 1) * k / 2) := by
      have heven : 2 ∣ (k + 1) * k := by
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨(m + m + 1) * m, by ring⟩
        · exact ⟨(m + 1) * (2 * m + 1), by ring⟩
      exact (Nat.mul_div_cancel' heven).symm
    have hcast : ((k + 1 : ℕ) : ℝ) * (k : ℝ) = 2 * (((k + 1) * k / 2 : ℕ) : ℝ) := by
      exact_mod_cast hmul
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hcast ⊢
    linarith

private lemma mean_edgeIndicator (n : ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    (∑ _e : {e : Sym2 (Fin n) // ¬ e.IsDiag},
      ∑ b : Bool, (bernoulliPMF p hp b).toReal * (if b then (1 : ℝ) else 0)) =
      (p : ℝ) * (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have hcoord : ∀ _e : {e : Sym2 (Fin n) // ¬ e.IsDiag},
      (∑ b : Bool, (bernoulliPMF p hp b).toReal * (if b then (1 : ℝ) else 0)) = (p : ℝ) := by
    intro _
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero,
      bernoulliPMF_true_toReal]
  rw [Finset.sum_congr rfl (fun e _ ↦ hcoord e), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    card_nonDiag_fin]
  ring

private lemma exp_neg_eq_two_rpow (x : ℝ) :
    Real.exp (-x) = (2 : ℝ) ^ (-(x / Real.log 2)) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp

/-! ### 1. Lower-tail Degree Concentration (Lemma 2.1) -/

/-- Explicit upper bound on the probability that `G(Fin n, p)` has no vertex of degree at least
`(p - ε) * n`, valid for all `n ≥ max 2 ⌈2p/ε⌉`. -/
theorem prob_no_high_degree_le {p : ℝ≥0} (hp : p ≤ 1) {ε : ℝ}
    (hε0 : 0 < ε) {n : ℕ} (hn2 : 2 ≤ n) (hnp : 2 * (p : ℝ) ≤ ε * (n : ℝ)) :
    ((erdosRenyiPMF (Fin n) p hp).toOuterMeasure
      {G : SimpleGraph (Fin n) |
        ∀ v : Fin n, (graphDeg G v : ℝ) < ((p : ℝ) - ε) * (n : ℝ)}).toReal ≤
      (2 : ℝ) ^ (-((ε ^ 2 / (4 * Real.log 2)) * (n : ℝ) ^ 2)) := by
  classical
  set ι := {e : Sym2 (Fin n) // ¬ e.IsDiag}
  set t : ℝ := ε * (n : ℝ) ^ 2 / 4
  have ht0 : 0 ≤ t := by positivity
  have hsub : (edgeBoolEquiv (Fin n)) ⁻¹'
      {G : SimpleGraph (Fin n) |
        ∀ v : Fin n, (graphDeg G v : ℝ) < ((p : ℝ) - ε) * (n : ℝ)} ⊆
      {ω : ι → Bool |
        (∑ e : ι, if ω e then (1 : ℝ) else 0) ≤
          (∑ _e : ι, ∑ b : Bool,
            (bernoulliPMF p hp b).toReal * (if b then (1 : ℝ) else 0)) - t} := by
    intro ω hω
    change ∀ v : Fin n, (graphDeg (edgeBoolEquiv (Fin n) ω) v : ℝ) <
      ((p : ℝ) - ε) * (n : ℝ) at hω
    change (∑ e : ι, if ω e then (1 : ℝ) else 0) ≤
      (∑ _e : ι, ∑ b : Bool,
        (bernoulliPMF p hp b).toReal * (if b then (1 : ℝ) else 0)) - t
    let G := edgeBoolEquiv (Fin n) ω
    have hdeg_le : ∀ v : Fin n, (G.degree v : ℝ) ≤ ((p : ℝ) - ε) * (n : ℝ) := fun v ↦ by
      have hv := hω v
      rw [graphDeg_eq_degree] at hv
      linarith
    have hhand : (∑ v : Fin n, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have hsum_deg : (∑ v : Fin n, (G.degree v : ℝ)) ≤ (n : ℝ) * (((p : ℝ) - ε) * (n : ℝ)) := by
      calc
        ∑ v : Fin n, (G.degree v : ℝ) ≤ ∑ _v : Fin n, ((p : ℝ) - ε) * (n : ℝ) :=
          Finset.sum_le_sum fun v _ ↦ hdeg_le v
        _ = (n : ℝ) * (((p : ℝ) - ε) * (n : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    have hedge : (∑ e : ι, if ω e then (1 : ℝ) else 0) = (G.edgeFinset.card : ℝ) :=
      (card_edgeFinset_edgeBoolEquiv ω).symm
    rw [hedge, mean_edgeIndicator n p hp]
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hnp' : (p : ℝ) * (n : ℝ) ≤ ε * (n : ℝ) ^ 2 / 2 := by nlinarith
    dsimp only [t]
    linarith
  have hmono : ((erdosRenyiPMF (Fin n) p hp).toOuterMeasure
      {G : SimpleGraph (Fin n) |
        ∀ v : Fin n, (graphDeg G v : ℝ) < ((p : ℝ) - ε) * (n : ℝ)}).toReal ≤
      ((edgePMF (Fin n) p hp).toOuterMeasure
        {ω : ι → Bool |
          (∑ e : ι, if ω e then (1 : ℝ) else 0) ≤
            (∑ _e : ι, ∑ b : Bool,
              (bernoulliPMF p hp b).toReal * (if b then (1 : ℝ) else 0)) - t}).toReal := by
    rw [erdosRenyiPMF_toOuterMeasure]
    exact ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono (μ := (edgePMF (Fin n) p hp).toOuterMeasure) hsub)
  have hhoeff := pi_sum_le_mean_sub
    (p := fun _ : ι ↦ bernoulliPMF p hp)
    (score := fun _ b ↦ if b then (1 : ℝ) else 0)
    (bound := 1) (ε := t) zero_le_one
    (fun _ b _ ↦ by cases b <;> simp) ht0
  rw [← edgePMF_eq_pi (Fin n) p hp] at hhoeff
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    rw [card_nonDiag_fin]
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    nlinarith
  have hcard_le : (Fintype.card ι : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    rw [card_nonDiag_fin]
    have hnR : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hexp_le : -2 * t ^ 2 / ((Fintype.card ι : ℝ) * 1 ^ 2) ≤ -(ε ^ 2 * (n : ℝ) ^ 2 / 4) := by
    rw [one_pow, mul_one, div_le_iff₀ hcard_pos]
    dsimp only [t]
    have hεsq : 0 ≤ ε ^ 2 * (n : ℝ) ^ 2 / 4 := by positivity
    nlinarith
  calc
    _ ≤ ((edgePMF (Fin n) p hp).toOuterMeasure _).toReal := hmono
    _ ≤ Real.exp (-2 * t ^ 2 / ((Fintype.card ι : ℝ) * 1 ^ 2)) := hhoeff
    _ ≤ Real.exp (-(ε ^ 2 * (n : ℝ) ^ 2 / 4)) := Real.exp_le_exp.mpr hexp_le
    _ = (2 : ℝ) ^ (-((ε ^ 2 / (4 * Real.log 2)) * (n : ℝ) ^ 2)) := by
      rw [exp_neg_eq_two_rpow]
      congr 1
      ring

/-- **Lemma 2.1** (`\label{lm1}`, `main.tex:170-203`): Given $0 < p < 1$ and $0 < \varepsilon < p$,
there exist $\mu > 0$ and $N_0 \in \mathbb{N}$ depending only on $p$ and $\varepsilon$ such that
for every $n \ge N_0$, a random graph $G \sim G(\mathrm{Fin}\, n, p)$ contains a vertex $v$ with
$\deg_G(v) \ge (p - \varepsilon) n$ with probability at least $1 - 2^{-\mu n^2}$. -/
theorem lemma_2_1 {p : ℝ≥0} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {ε : ℝ}
    (hε0 : 0 < ε) (hεp : ε < (p : ℝ)) :
    ∃ μ > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      1 - (2 : ℝ) ^ (-(μ * (n : ℝ) ^ 2)) ≤
        ((erdosRenyiPMF (Fin n) p (le_of_lt hp1)).toOuterMeasure
          {G : SimpleGraph (Fin n) |
            ∃ v : Fin n, ((p : ℝ) - ε) * (n : ℝ) ≤ (graphDeg G v : ℝ)}).toReal := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpe_pos : 0 < (p : ℝ) - ε := by linarith
  set μ : ℝ := (p : ℝ) * ((p : ℝ) - ε) * ε ^ 2 / (4 * Real.log 2)
  have hμ_pos : 0 < μ := by positivity
  have hμ_le : μ ≤ ε ^ 2 / (4 * Real.log 2) := by
    have hprod : (p : ℝ) * ((p : ℝ) - ε) ≤ 1 := by nlinarith
    have hbase : 0 ≤ ε ^ 2 / (4 * Real.log 2) := by positivity
    calc
      μ = ((p : ℝ) * ((p : ℝ) - ε)) * (ε ^ 2 / (4 * Real.log 2)) := by ring
      _ ≤ 1 * (ε ^ 2 / (4 * Real.log 2)) := mul_le_mul_of_nonneg_right hprod hbase
      _ = ε ^ 2 / (4 * Real.log 2) := one_mul _
  refine ⟨μ, hμ_pos, max 2 (Nat.ceil (2 * (p : ℝ) / ε)), ?_⟩
  intro n hn
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hceil : Nat.ceil (2 * (p : ℝ) / ε) ≤ n := le_trans (le_max_right _ _) hn
  have hnp : 2 * (p : ℝ) ≤ ε * (n : ℝ) := by
    have h1 : 2 * (p : ℝ) / ε ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
    linarith [(div_le_iff₀ hε0).mp h1]
  set A : Set (SimpleGraph (Fin n)) :=
    {G | ∃ v : Fin n, ((p : ℝ) - ε) * (n : ℝ) ≤ (graphDeg G v : ℝ)}
  have hcompl : Aᶜ =
      {G : SimpleGraph (Fin n) |
        ∀ v : Fin n, (graphDeg G v : ℝ) < ((p : ℝ) - ε) * (n : ℝ)} := by
    ext G
    simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_le]
  have hadd := toOuterMeasure_toReal_add_compl (erdosRenyiPMF (Fin n) p (le_of_lt hp1)) A
  have hfail := prob_no_high_degree_le (le_of_lt hp1) hε0 hn2 hnp
  rw [← hcompl] at hfail
  have hpow : (2 : ℝ) ^ (-((ε ^ 2 / (4 * Real.log 2)) * (n : ℝ) ^ 2)) ≤
      (2 : ℝ) ^ (-(μ * (n : ℝ) ^ 2)) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
    have hnsq : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  linarith

/-- Small-`n` counterexample to omitting the large-`n` condition in Lemma 2.1 (`main.tex:173-175`,
where the paper's proof explicitly invokes "For sufficiently large $n$" at `main.tex:188`): at
$n = 1$, every simple graph on $\mathrm{Fin}\, 1$ has unique vertex of degree $0 < (p - \varepsilon)
\cdot 1$, so the event probability is $0$, strictly less than $1 - 2^{-\mu \cdot 1^2}$ for every
$\mu > 0$. -/
theorem lemma_2_1_small_n_counterexample {p : ℝ≥0} (hp1 : (p : ℝ) < 1) {ε : ℝ}
    (hεp : ε < (p : ℝ)) (μ : ℝ) (hμ : 0 < μ) :
    ((erdosRenyiPMF (Fin 1) p (le_of_lt hp1)).toOuterMeasure
      {G : SimpleGraph (Fin 1) |
        ∃ v : Fin 1, ((p : ℝ) - ε) * (1 : ℝ) ≤ (graphDeg G v : ℝ)}).toReal <
      1 - (2 : ℝ) ^ (-(μ * (1 : ℝ) ^ 2)) := by
  classical
  have hempty :
      {G : SimpleGraph (Fin 1) |
        ∃ v : Fin 1, ((p : ℝ) - ε) * (1 : ℝ) ≤ (graphDeg G v : ℝ)} = ∅ := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_le]
    intro v
    have hdeg0 : graphDeg G v = 0 := by
      rw [graphDeg_eq_degree]
      have hlt : G.degree v < Fintype.card (Fin 1) := G.degree_lt_card_verts v
      simp only [Fintype.card_fin] at hlt
      omega
    rw [hdeg0]
    simp only [Nat.cast_zero, mul_one]
    linarith
  rw [hempty]
  have hzero : (erdosRenyiPMF (Fin 1) p (by exact_mod_cast le_of_lt hp1)).toOuterMeasure ∅ = 0 := by
    simp
  rw [hzero, ENNReal.toReal_zero]
  have hlt1 : (2 : ℝ) ^ (-(μ * (1 : ℝ) ^ 2)) < 1 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hneg : Real.log 2 * -(μ * (1 : ℝ) ^ 2) < 0 := by nlinarith
    exact Real.exp_lt_one_iff.mpr hneg
  linarith

/-! ### 2. Upper-tail Degree Concentration (Lemma 3.1) -/

/-- Explicit upper bound on the probability that `G(Fin n, p)` has no vertex of degree at most
`(p + ε) * n`, valid for all `n ≥ 1`. -/
theorem prob_no_low_degree_le {p : ℝ≥0} (hp : p ≤ 1) {ε : ℝ}
    (hε0 : 0 < ε) {n : ℕ} (hn1 : 1 ≤ n) :
    ((erdosRenyiPMF (Fin n) p hp).toOuterMeasure
      {G : SimpleGraph (Fin n) |
        ∀ u : Fin n, ((p : ℝ) + ε) * (n : ℝ) < (graphDeg G u : ℝ)}).toReal ≤
      (2 : ℝ) ^ (-((ε ^ 2 / Real.log 2) * (n : ℝ) ^ 2)) := by
  classical
  rcases Nat.eq_or_lt_of_le hn1 with rfl | hn2
  · have hempty :
        {G : SimpleGraph (Fin 1) |
          ∀ u : Fin 1, ((p : ℝ) + ε) * (1 : ℝ) < (graphDeg G u : ℝ)} = ∅ := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall, not_lt]
      refine ⟨0, ?_⟩
      have hdeg0 : graphDeg G 0 = 0 := by
        rw [graphDeg_eq_degree]
        have hlt : G.degree 0 < Fintype.card (Fin 1) := G.degree_lt_card_verts 0
        simp only [Fintype.card_fin] at hlt
        omega
      rw [hdeg0]
      have hp0 : (0 : ℝ) ≤ (p : ℝ) := NNReal.coe_nonneg p
      simp only [Nat.cast_zero, mul_one]
      linarith
    simp only [Nat.cast_one]
    rw [hempty]
    have hzero : (erdosRenyiPMF (Fin 1) p hp).toOuterMeasure ∅ = 0 := by simp
    rw [hzero, ENNReal.toReal_zero]
    positivity
  set ι := {e : Sym2 (Fin n) // ¬ e.IsDiag}
  set t : ℝ := ε * (n : ℝ) ^ 2 / 2
  have ht0 : 0 ≤ t := by positivity
  have hsub : (edgeBoolEquiv (Fin n)) ⁻¹'
      {G : SimpleGraph (Fin n) |
        ∀ u : Fin n, ((p : ℝ) + ε) * (n : ℝ) < (graphDeg G u : ℝ)} ⊆
      {ω : ι → Bool |
        (∑ _e : ι, ∑ b : Bool,
          (bernoulliPMF p hp b).toReal * (if b then (1 : ℝ) else 0)) + t ≤
          ∑ e : ι, if ω e then (1 : ℝ) else 0} := by
    intro ω hω
    change ∀ u : Fin n, ((p : ℝ) + ε) * (n : ℝ) <
      (graphDeg (edgeBoolEquiv (Fin n) ω) u : ℝ) at hω
    change (∑ _e : ι, ∑ b : Bool,
      (bernoulliPMF p hp b).toReal * (if b then (1 : ℝ) else 0)) + t ≤
      ∑ e : ι, if ω e then (1 : ℝ) else 0
    let G := edgeBoolEquiv (Fin n) ω
    have hdeg_ge : ∀ u : Fin n, ((p : ℝ) + ε) * (n : ℝ) ≤ (G.degree u : ℝ) := fun u ↦ by
      have hu := hω u
      rw [graphDeg_eq_degree] at hu
      linarith
    have hhand : (∑ u : Fin n, (G.degree u : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have hsum_deg : (n : ℝ) * (((p : ℝ) + ε) * (n : ℝ)) ≤ ∑ u : Fin n, (G.degree u : ℝ) := by
      calc
        (n : ℝ) * (((p : ℝ) + ε) * (n : ℝ)) = ∑ _u : Fin n, ((p : ℝ) + ε) * (n : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ u : Fin n, (G.degree u : ℝ) := Finset.sum_le_sum fun u _ ↦ hdeg_ge u
    have hedge : (∑ e : ι, if ω e then (1 : ℝ) else 0) = (G.edgeFinset.card : ℝ) :=
      (card_edgeFinset_edgeBoolEquiv ω).symm
    rw [hedge, mean_edgeIndicator n p hp]
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := NNReal.coe_nonneg p
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    dsimp only [t]
    nlinarith
  have hmono : ((erdosRenyiPMF (Fin n) p hp).toOuterMeasure
      {G : SimpleGraph (Fin n) |
        ∀ u : Fin n, ((p : ℝ) + ε) * (n : ℝ) < (graphDeg G u : ℝ)}).toReal ≤
      ((edgePMF (Fin n) p hp).toOuterMeasure
        {ω : ι → Bool |
          (∑ _e : ι, ∑ b : Bool,
            (bernoulliPMF p hp b).toReal * (if b then (1 : ℝ) else 0)) + t ≤
            ∑ e : ι, if ω e then (1 : ℝ) else 0}).toReal := by
    rw [erdosRenyiPMF_toOuterMeasure]
    exact ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono (μ := (edgePMF (Fin n) p hp).toOuterMeasure) hsub)
  have hhoeff := pi_sum_ge_mean_add
    (p := fun _ : ι ↦ bernoulliPMF p hp)
    (score := fun _ b ↦ if b then (1 : ℝ) else 0)
    (bound := 1) (ε := t) zero_le_one
    (fun _ b _ ↦ by cases b <;> simp) ht0
  rw [← edgePMF_eq_pi (Fin n) p hp] at hhoeff
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    rw [card_nonDiag_fin]
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    nlinarith
  have hcard_le : (Fintype.card ι : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    rw [card_nonDiag_fin]
    have hnR : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hexp_le : -2 * t ^ 2 / ((Fintype.card ι : ℝ) * 1 ^ 2) ≤ -(ε ^ 2 * (n : ℝ) ^ 2) := by
    rw [one_pow, mul_one, div_le_iff₀ hcard_pos]
    dsimp only [t]
    have hεsq : 0 ≤ ε ^ 2 * (n : ℝ) ^ 2 := by positivity
    nlinarith
  calc
    _ ≤ ((edgePMF (Fin n) p hp).toOuterMeasure _).toReal := hmono
    _ ≤ Real.exp (-2 * t ^ 2 / ((Fintype.card ι : ℝ) * 1 ^ 2)) := hhoeff
    _ ≤ Real.exp (-(ε ^ 2 * (n : ℝ) ^ 2)) := Real.exp_le_exp.mpr hexp_le
    _ = (2 : ℝ) ^ (-((ε ^ 2 / Real.log 2) * (n : ℝ) ^ 2)) := by
      rw [exp_neg_eq_two_rpow]
      congr 1
      ring

/-- **Lemma 3.1** (`\label{lm2}`, `main.tex:335-355`): Given $0 < p < 1$ and $\varepsilon > 0$ with
$p + \varepsilon < 1$, there exists $\mu > 0$ depending only on $\varepsilon$ and $p$ such that
for every $n \in \mathbb{N}$, a random graph $G \sim G(\mathrm{Fin}\, n, p)$ contains a vertex $u$
with $\deg_G(u) \le (p + \varepsilon) n$ with probability at least $1 - 2^{-\mu n^2}$. -/
theorem lemma_3_1 {p : ℝ≥0} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {ε : ℝ}
    (hε0 : 0 < ε) (hpe : (p : ℝ) + ε < 1) :
    ∃ μ > 0, ∀ n : ℕ,
      1 - (2 : ℝ) ^ (-(μ * (n : ℝ) ^ 2)) ≤
        ((erdosRenyiPMF (Fin n) p (le_of_lt hp1)).toOuterMeasure
          {G : SimpleGraph (Fin n) |
            ∃ u : Fin n, (graphDeg G u : ℝ) ≤ ((p : ℝ) + ε) * (n : ℝ)}).toReal := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrem_pos : 0 < 1 - ((p : ℝ) + ε) := by linarith
  set μ : ℝ := (p : ℝ) * (1 - ((p : ℝ) + ε)) * ε ^ 2 / Real.log 2
  have hμ_pos : 0 < μ := by positivity
  have hμ_le : μ ≤ ε ^ 2 / Real.log 2 := by
    have hprod : (p : ℝ) * (1 - ((p : ℝ) + ε)) ≤ 1 := by nlinarith
    have hbase : 0 ≤ ε ^ 2 / Real.log 2 := by positivity
    calc
      μ = ((p : ℝ) * (1 - ((p : ℝ) + ε))) * (ε ^ 2 / Real.log 2) := by ring
      _ ≤ 1 * (ε ^ 2 / Real.log 2) := mul_le_mul_of_nonneg_right hprod hbase
      _ = ε ^ 2 / Real.log 2 := one_mul _
  refine ⟨μ, hμ_pos, ?_⟩
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      neg_zero, Real.rpow_zero, sub_self]
    exact ENNReal.toReal_nonneg
  set A : Set (SimpleGraph (Fin n)) :=
    {G | ∃ u : Fin n, (graphDeg G u : ℝ) ≤ ((p : ℝ) + ε) * (n : ℝ)}
  have hcompl : Aᶜ =
      {G : SimpleGraph (Fin n) |
        ∀ u : Fin n, ((p : ℝ) + ε) * (n : ℝ) < (graphDeg G u : ℝ)} := by
    ext G
    simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_le]
  have hadd := toOuterMeasure_toReal_add_compl (erdosRenyiPMF (Fin n) p (le_of_lt hp1)) A
  have hfail := prob_no_low_degree_le (le_of_lt hp1) hε0 hn1
  rw [← hcompl] at hfail
  have hpow : (2 : ℝ) ^ (-((ε ^ 2 / Real.log 2) * (n : ℝ) ^ 2)) ≤
      (2 : ℝ) ^ (-(μ * (n : ℝ) ^ 2)) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
    have hnsq : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  linarith

/-! ### 3. Induced-Subgraph Marginal Corollaries -/

/-- Pullback of event probability under `PMF.map` equals the preimage probability. -/
theorem toOuterMeasure_map_preimage {α β : Type*} (μ : PMF α) (f : α → β) (A : Set β) :
    (μ.map f).toOuterMeasure A = μ.toOuterMeasure (f ⁻¹' A) := by
  classical
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  have h1 : ∑' b, A.indicator (μ.map f) b = ∑' b, (μ.map f b) * A.indicator 1 b :=
    tsum_congr fun b ↦ by by_cases hb : b ∈ A <;> simp [hb]
  have h2 : ∑' a, (f ⁻¹' A).indicator μ a = ∑' a, μ a * A.indicator 1 (f a) :=
    tsum_congr fun a ↦ by by_cases ha : f a ∈ A <;> simp [ha]
  rw [h1, h2, tsum_map_mul]

/-- Induced-subgraph high-degree failure bound: for any fixed vertex subset `S : Finset (Fin n)` of
size `m ≥ max 2 ⌈2p/ε⌉`, the probability that `G[S]` has no vertex of induced degree at least
`(p - ε) * m` is at most `2 ^ (-(ε^2 / (4 log 2)) * m^2)`. -/
theorem prob_induce_no_high_deg_le {n m : ℕ} {p : ℝ≥0} (hp : p ≤ 1) {ε : ℝ}
    (hε0 : 0 < ε) (S : Finset (Fin n)) (hcard : S.card = m) (hm2 : 2 ≤ m)
    (hmp : 2 * (p : ℝ) ≤ ε * (m : ℝ)) :
    ((erdosRenyiPMF (Fin n) p hp).toOuterMeasure
      {G : SimpleGraph (Fin n) |
        ∀ v ∈ S, ((S.filter fun w ↦ @decide (G.Adj v w) (Classical.propDecidable _)).card : ℝ) <
          ((p : ℝ) - ε) * (m : ℝ)}).toReal ≤
      (2 : ℝ) ^ (-((ε ^ 2 / (4 * Real.log 2)) * (m : ℝ) ^ 2)) := by
  classical
  let e : Fin m ↪ Fin n := (S.orderEmbOfFin hcard).toEmbedding
  have hrange : ∀ v : Fin n, v ∈ S ↔ ∃ i : Fin m, e i = v := fun v ↦ by
    constructor
    · intro hv
      have hmem : v ∈ Set.range (S.orderEmbOfFin hcard) := by
        rw [Finset.range_orderEmbOfFin]; exact hv
      exact hmem
    · rintro ⟨i, rfl⟩
      exact Finset.orderEmbOfFin_mem S hcard i
  have hdeg_eq : ∀ (G : SimpleGraph (Fin n)) (i : Fin m),
      graphDeg (G.comap e) i =
        (S.filter fun w ↦ @decide (G.Adj (e i) w) (Classical.propDecidable _)).card := by
    intro G i
    rw [graphDeg_eq_degree, SimpleGraph.degree]
    refine Finset.card_bij (fun j _ ↦ e j) ?_ ?_ ?_
    · intro j hj
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj] at hj
      rw [Finset.mem_filter]
      exact ⟨(hrange _).mpr ⟨j, rfl⟩, decide_eq_true hj⟩
    · intro j₁ _ j₂ _ h
      exact e.injective h
    · intro w hw
      rw [Finset.mem_filter] at hw
      rcases (hrange w).mp hw.1 with ⟨j, rfl⟩
      refine ⟨j, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj]
      exact of_decide_eq_true hw.2
  have hpre :
      {G : SimpleGraph (Fin n) |
        ∀ v ∈ S, ((S.filter fun w ↦ @decide (G.Adj v w) (Classical.propDecidable _)).card : ℝ) <
          ((p : ℝ) - ε) * (m : ℝ)} =
      (fun G : SimpleGraph (Fin n) ↦ G.comap e) ⁻¹'
        {H : SimpleGraph (Fin m) |
          ∀ i : Fin m, (graphDeg H i : ℝ) < ((p : ℝ) - ε) * (m : ℝ)} := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · intro h i
      rw [hdeg_eq G i]
      exact h (e i) ((hrange _).mpr ⟨i, rfl⟩)
    · intro h v hv
      rcases (hrange v).mp hv with ⟨i, rfl⟩
      rw [← hdeg_eq G i]
      exact h i
  rw [hpre, ← toOuterMeasure_map_preimage, erdosRenyiPMF_map_comap p hp e]
  exact prob_no_high_degree_le hp hε0 hm2 hmp

/-- Induced-subgraph low-degree failure bound: for any fixed vertex subset `S : Finset (Fin n)` of
size `m ≥ 1`, the probability that `G[S]` has no vertex of induced degree at most `(p + ε) * m` is
at most `2 ^ (-(ε^2 / log 2) * m^2)`. -/
theorem prob_induce_no_low_deg_le {n m : ℕ} {p : ℝ≥0} (hp : p ≤ 1) {ε : ℝ}
    (hε0 : 0 < ε) (S : Finset (Fin n)) (hcard : S.card = m) (hm1 : 1 ≤ m) :
    ((erdosRenyiPMF (Fin n) p hp).toOuterMeasure
      {G : SimpleGraph (Fin n) |
        ∀ u ∈ S, ((p : ℝ) + ε) * (m : ℝ) <
          ((S.filter fun w ↦ @decide (G.Adj u w) (Classical.propDecidable _)).card : ℝ)}).toReal ≤
      (2 : ℝ) ^ (-((ε ^ 2 / Real.log 2) * (m : ℝ) ^ 2)) := by
  classical
  let e : Fin m ↪ Fin n := (S.orderEmbOfFin hcard).toEmbedding
  have hrange : ∀ v : Fin n, v ∈ S ↔ ∃ i : Fin m, e i = v := fun v ↦ by
    constructor
    · intro hv
      have hmem : v ∈ Set.range (S.orderEmbOfFin hcard) := by
        rw [Finset.range_orderEmbOfFin]; exact hv
      exact hmem
    · rintro ⟨i, rfl⟩
      exact Finset.orderEmbOfFin_mem S hcard i
  have hdeg_eq : ∀ (G : SimpleGraph (Fin n)) (i : Fin m),
      graphDeg (G.comap e) i =
        (S.filter fun w ↦ @decide (G.Adj (e i) w) (Classical.propDecidable _)).card := by
    intro G i
    rw [graphDeg_eq_degree, SimpleGraph.degree]
    refine Finset.card_bij (fun j _ ↦ e j) ?_ ?_ ?_
    · intro j hj
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj] at hj
      rw [Finset.mem_filter]
      exact ⟨(hrange _).mpr ⟨j, rfl⟩, decide_eq_true hj⟩
    · intro j₁ _ j₂ _ h
      exact e.injective h
    · intro w hw
      rw [Finset.mem_filter] at hw
      rcases (hrange w).mp hw.1 with ⟨j, rfl⟩
      refine ⟨j, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj]
      exact of_decide_eq_true hw.2
  have hpre :
      {G : SimpleGraph (Fin n) |
        ∀ u ∈ S, ((p : ℝ) + ε) * (m : ℝ) <
          ((S.filter fun w ↦ @decide (G.Adj u w) (Classical.propDecidable _)).card : ℝ)} =
      (fun G : SimpleGraph (Fin n) ↦ G.comap e) ⁻¹'
        {H : SimpleGraph (Fin m) |
          ∀ i : Fin m, ((p : ℝ) + ε) * (m : ℝ) < (graphDeg H i : ℝ)} := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · intro h i
      rw [hdeg_eq G i]
      exact h (e i) ((hrange _).mpr ⟨i, rfl⟩)
    · intro h u hu
      rcases (hrange u).mp hu with ⟨i, rfl⟩
      rw [← hdeg_eq G i]
      exact h i
  rw [hpre, ← toOuterMeasure_map_preimage, erdosRenyiPMF_map_comap p hp e]
  exact prob_no_low_degree_le hp hε0 hm1

end Papers.arxiv_1308_1556
