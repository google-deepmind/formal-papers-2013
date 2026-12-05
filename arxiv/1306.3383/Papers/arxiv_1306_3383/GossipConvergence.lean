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

public import Papers.arxiv_1306_3383.AsynchronousGossip
public import Papers.arxiv_1306_3383.NashEquilibrium

import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import Mathlib.Analysis.PSeries
import Mathlib.Probability.StrongLaw

/-!
# Almost-Sure Convergence of Algorithm 3 (`Proposition 4`)

This module completes the formalization of Section VI (`Proposition 4`) of Chen, Li, Louie, and
Vucetic (`arXiv:1306.3383v1`),
proving that the asynchronous gossip-based aggregative game iterates `(q(t), q̂^A(t))` of
`Algorithm 3` converge almost surely to the unique pure Nash equilibrium `qStar` under the
gossip trajectory measure `gossipMeasure G hN hconn`.

## Main declarations

- `Papers.arxiv_1306_3383.ae_tendsto_asyncGossipIter_of_stronglyMonotone`: almost-sure
  convergence of `Algorithm 3` (`asyncGossipIter`) to the unique variational inequality solution
  `qStar` whenever `2 ≤ N`, `G.Connected`, `gamePseudogradient cfg` is strongly monotone on
  `jointFeasibleSet cfg`, and each player's pseudogradient is Lipschitz in the estimated
  aggregate load.
- `Papers.arxiv_1306_3383.ae_tendsto_asyncGossipIter_of_priceExpB`: specialization of
  `Proposition 4` under the price exponent condition
  $2 \le N$ and $b_h < 3 + 4 / (N - 1)$ on any connected communication graph.

## Source correspondence

Anchored to `algorithm_3.tex` and `appendix_D.tex`:

- `algorithm_3.tex:31-34` (`Proposition 4`) and
  `appendix_D.tex:1-5`:
  `ae_tendsto_asyncGossipIter_of_stronglyMonotone`, `ae_tendsto_asyncGossipIter_of_priceExpB`.

## Formalization Notes

See `README.md#formalization-notes` regarding `appendix_D.tex:4` (`b_h > 1` global Lipschitz).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1306_3383

noncomputable section

section GossipProposition4

variable {N H : ℕ}

private lemma young_sq_add {E : Type*} [NormedAddCommGroup E] (a b : E) {ε : ℝ} (hε : 0 < ε) :
    ‖a + b‖ ^ 2 ≤ (1 + ε) * ‖a‖ ^ 2 + (1 + 1 / ε) * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  have h2 : 0 ≤ (Real.sqrt ε * ‖a‖ - (1 / Real.sqrt ε) * ‖b‖) ^ 2 := sq_nonneg _
  have hs_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hs_sq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
  have hinv_sq : (1 / Real.sqrt ε) ^ 2 = 1 / ε := by rw [div_pow, one_pow, hs_sq]
  have hcross : Real.sqrt ε * ‖a‖ * ((1 / Real.sqrt ε) * ‖b‖) = ‖a‖ * ‖b‖ := by
    field_simp [hs_pos.ne']
  nlinarith

private lemma sum_sub_mean_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hN : 2 ≤ N) (d : Fin N → E) :
    ∑ n : Fin N, ‖d n - (N : ℝ)⁻¹ • ∑ m : Fin N, d m‖ ^ 2 ≤ ∑ n : Fin N, ‖d n‖ ^ 2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega) hN)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  let dBar : E := (N : ℝ)⁻¹ • ∑ m : Fin N, d m
  have hd_sum : ∑ n : Fin N, d n = (N : ℝ) • dBar := by
    simp only [dBar, smul_smul, mul_inv_cancel₀ hN_ne, one_smul]
  have hterm : ∀ n : Fin N,
      ‖d n - dBar‖ ^ 2 = ‖d n‖ ^ 2 - 2 * inner ℝ (d n) dBar + ‖dBar‖ ^ 2 :=
    fun n ↦ norm_sub_sq_real (d n) dBar
  change ∑ n : Fin N, ‖d n - dBar‖ ^ 2 ≤ ∑ n : Fin N, ‖d n‖ ^ 2
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← sum_inner, hd_sum, real_inner_smul_left, real_inner_self_eq_norm_sq,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul]
  nlinarith [sq_nonneg ‖dBar‖]

private lemma gossipEdgeWeight_ge_inv_sq {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (hN : 2 ≤ N) (hconn : G.Connected) (e : GossipEdge G) :
    1 / (N : ℝ) ^ 2 ≤ gossipEdgeWeight G e := by
  rw [gossipEdgeWeight_def]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega) hN)
  have hd_pos : (0 : ℝ) < (G.degree e.1.1 : ℝ) :=
    Nat.cast_pos.mpr (pos_degree_of_connected hN hconn e.1.1)
  have hd_le : (G.degree e.1.1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (by simpa using (G.neighborFinset e.1.1).card_le_univ : G.degree e.1.1 ≤ N)
  refine one_div_le_one_div_of_le (mul_pos hN_pos hd_pos) ?_
  calc (N : ℝ) * (G.degree e.1.1 : ℝ) ≤ (N : ℝ) * (N : ℝ) :=
        mul_le_mul_of_nonneg_left hd_le hN_pos.le
    _ = (N : ℝ) ^ 2 := by ring

private lemma summable_finsetSum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Summable (f i)) :
    Summable (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    exact ((hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr fun t ↦ by
        simp [Finset.sum_insert ha]

private lemma ae_summable_updateCount_rate {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (hN : 2 ≤ N) (hconn : G.Connected) (n : Fin N) :
    ∀ᵐ ω ∂(gossipMeasure G hN hconn),
      Summable (fun t : ℕ ↦
        |1 / ((gossipUpdateCount ω n t : ℝ) + 1) -
          1 / (gossipVertexProb G n * ((t : ℝ) + 1))|) ∧
      Summable (fun t : ℕ ↦ (1 / ((gossipUpdateCount ω n t : ℝ) + 1)) ^ 2) := by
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
    have hm₁ : Measurable[gossipFiltration G s₂] (X s₁) :=
      (stronglyMeasurable_of_factors_prefix
        ⟨fun y ↦ act (y ⟨s₁, hlt⟩), fun _ ↦ rfl⟩).measurable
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
          dsimp only [P]
          rw [gossipMeasure_def, Measure.infinitePi_map_eval, Measure.infinitePi_map_eval] }
    exact hcoord.comp (continuous_of_discreteTopology (f := act)).measurable
  have hslln := ProbabilityTheory.strong_law_ae_real X (hX_int 0) hX_pair hX_ident
  rw [hX_mean 0] at hslln
  have hcount_sum : ∀ (m : ℕ) (ω : ℕ → GossipEdge G),
      (gossipUpdateCount ω n m : ℝ) = ∑ s ∈ Finset.range m, X s ω := by
    intro m ω; induction m with
    | zero => simp
    | succ m ih =>
      rw [gossipUpdateCount_succ, Nat.cast_add, ih, Finset.sum_range_succ]
      congr 1; dsimp [X, act]; split_ifs <;> norm_num
  have hp2_sum : Summable (fun t : ℕ ↦ 1 / ((t : ℝ) + 1) ^ 2) :=
    ((Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)).congr fun t ↦ by
      have ht : 0 < (t : ℝ) + 1 := by positivity
      simp [abs_of_pos ht]
  simp_rw [← hcount_sum] at hslln
  filter_upwards [ae_summable_stepSize_sub_inv_prob_mul hN hconn n, hslln] with ω hstep hlim
  have hev : ∀ᶠ t : ℕ in Filter.atTop, p / 2 ≤ (gossipUpdateCount ω n t : ℝ) / (t : ℝ) :=
    hlim.eventually (le_mem_nhds (by linarith))
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hev
  let T := max T₀ 1
  have hsq_sum : Summable (fun t : ℕ ↦ (1 / ((gossipUpdateCount ω n t : ℝ) + 1)) ^ 2) := by
    rw [← summable_nat_add_iff T]
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (f := fun k ↦ (4 / p ^ 2) * (1 / (((k + T : ℕ) : ℝ) + 1) ^ 2)) (fun k ↦ ?_)
      ((hp2_sum.comp_injective (add_left_injective T)).mul_left (4 / p ^ 2))
    let t := k + T
    have ht_ge1 : 1 ≤ t := (le_max_right T₀ 1).trans (Nat.le_add_left T k)
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlow := hT₀ t ((le_max_left T₀ 1).trans (Nat.le_add_left T k))
    have hc_lb : (p / 2) * (t : ℝ) ≤ (gossipUpdateCount ω n t : ℝ) := by
      rwa [le_div_iff₀ ht_pos] at hlow
    have hc1_lb : (p / 2) * ((t : ℝ) + 1) ≤ (gossipUpdateCount ω n t : ℝ) + 1 := by
      have hp_le1 : p / 2 ≤ 1 := by linarith [gossipVertexProb_le_one hN hconn n]
      nlinarith
    have hc1_pos : 0 < (gossipUpdateCount ω n t : ℝ) + 1 := by positivity
    have hinv_le : 1 / ((gossipUpdateCount ω n t : ℝ) + 1) ≤ (2 / p) * (1 / ((t : ℝ) + 1)) := by
      rw [div_le_iff₀ hc1_pos]
      have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      calc (1 : ℝ) = (2 / p) * (1 / ((t : ℝ) + 1)) * ((p / 2) * ((t : ℝ) + 1)) := by
            field_simp [hp_pos.ne', ht1_pos.ne']
        _ ≤ (2 / p) * (1 / ((t : ℝ) + 1)) * ((gossipUpdateCount ω n t : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hc1_lb (by positivity)
    calc (1 / ((gossipUpdateCount ω n t : ℝ) + 1)) ^ 2
        ≤ ((2 / p) * (1 / ((t : ℝ) + 1))) ^ 2 := pow_le_pow_left₀ (by positivity) hinv_le 2
      _ = (4 / p ^ 2) * (1 / ((t : ℝ) + 1) ^ 2) := by rw [mul_pow, div_pow, div_pow, one_pow]; ring
  refine ⟨?_, hsq_sum⟩
  have hdiff_le : ∀ t : ℕ, |1 / ((gossipUpdateCount ω n t : ℝ) + 1) - 1 / (p * ((t : ℝ) + 1))| ≤
      2 * (1 / ((gossipUpdateCount ω n t : ℝ) + 1)) ^ 2 +
        |gossipStepSize ω n t - 1 / (p * ((t : ℝ) + 1))| := by
    intro t
    refine (abs_sub_le _ (gossipStepSize ω n t) _).trans (add_le_add_left ?_ _)
    rw [gossipStepSize_def, gossipUpdateCount_succ, Nat.cast_add]
    by_cases hact : n = (ω t).1.1 ∨ n = (ω t).1.2
    · simp only [hact, ↓reduceIte, Nat.cast_one, sub_self, abs_zero]; positivity
    · simp only [hact, ↓reduceIte, Nat.cast_zero, add_zero]
      cases hc : gossipUpdateCount ω n t with
      | zero => norm_num
      | succ m =>
        have hc_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hc1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 := by positivity
        rw [div_sub_div _ _ hc1_pos.ne' hc_pos.ne', one_mul, mul_one, abs_div,
          abs_of_pos (mul_pos hc1_pos hc_pos),
          show |((m + 1 : ℕ) : ℝ) - (((m + 1 : ℕ) : ℝ) + 1)| = 1 by rw [abs_sub_comm]; norm_num,
          div_pow, one_pow, mul_div_assoc', mul_one,
          div_le_div_iff₀ (mul_pos hc1_pos hc_pos) (sq_pos_of_pos hc1_pos)]
        push_cast; nlinarith
  exact Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hdiff_le ((hsq_sum.mul_left 2).add hstep)
/-- One-step gossip transition parameterized by an arbitrary edge `e : GossipEdge G` and step-size
vector `αVec : Fin N → ℝ`. -/
private def gossipEdgeStep (cfg : DsmConfig N H) (G : SimpleGraph (Fin N))
    (hne : ∀ n, (individualFeasibleSet cfg n).Nonempty)
    (hcomp : ∀ n, IsComplete (individualFeasibleSet cfg n))
    (hconv : ∀ n, Convex ℝ (individualFeasibleSet cfg n))
    (αVec : Fin N → ℝ) (e : GossipEdge G)
    (state : JointProfile N H × JointProfile N H) :
    JointProfile N H × JointProfile N H :=
  let i := e.1.1
  let j := e.1.2
  let avgEst : Profile H := (1 / 2 : ℝ) • (state.2 i + state.2 j)
  let qNext : Fin N → Profile H := fun n ↦
    if n = i ∨ n = j then
      GameTheory.hilbertProjection (individualFeasibleSet cfg n) (hne n) (hcomp n) (hconv n)
        (state.1 n - αVec n •
          playerPseudogradient cfg (state.1 n) (clampAggLoad cfg ((N : ℝ) • avgEst)))
    else state.1 n
  let qHatNext : Fin N → Profile H := fun n ↦
    if n = i ∨ n = j then avgEst + qNext n - state.1 n else state.2 n
  (WithLp.toLp 2 qNext, WithLp.toLp 2 qHatNext)

private lemma asyncGossipStep_eq_gossipEdgeStep (cfg : DsmConfig N H) (G : SimpleGraph (Fin N))
    (hne : ∀ n, (individualFeasibleSet cfg n).Nonempty)
    (hcomp : ∀ n, IsComplete (individualFeasibleSet cfg n))
    (hconv : ∀ n, Convex ℝ (individualFeasibleSet cfg n))
    (ω : ℕ → GossipEdge G) (t : ℕ) (state : JointProfile N H × JointProfile N H) :
    asyncGossipStep cfg G hne hcomp hconv ω t state =
      gossipEdgeStep cfg G hne hcomp hconv
        (fun n ↦ 1 / ((gossipUpdateCount ω n t : ℝ) + 1)) (ω t) state := by
  simp only [asyncGossipStep_def, gossipEdgeStep, gossipStepSize_def, gossipUpdateCount_succ,
    Nat.cast_add]
  congr 2 <;> ext n h <;>
    by_cases hact : n = (ω t).1.1 ∨ n = (ω t).1.2 <;>
    simp [hact]

private lemma gossipEdgeStep_coord_sq_le (cfg : DsmConfig N H) (G : SimpleGraph (Fin N))
    (hN : 2 ≤ N)
    (hne : ∀ n, (individualFeasibleSet cfg n).Nonempty)
    (hcomp : ∀ n, IsComplete (individualFeasibleSet cfg n))
    (hconv : ∀ n, Convex ℝ (individualFeasibleSet cfg n))
    {B₀ Lagg : ℝ} (hLagg : 0 ≤ Lagg)
    (hgrad0 : ∀ q ∈ jointFeasibleSet cfg, ∀ n : Fin N,
      ‖playerPseudogradient cfg (q n) (aggregatedLoad q)‖ ≤ B₀)
    (hlip : ∀ (n : Fin N) (qn : Profile H), qn ∈ individualFeasibleSet cfg n →
      ∀ y₁ ∈ {y : Profile H |
          ∀ h, (∑ m, cfg.qMin m h) ≤ y h ∧ y h ≤ ∑ m, cfg.qMax m h},
        ∀ y₂ ∈ {y : Profile H |
            ∀ h, (∑ m, cfg.qMin m h) ≤ y h ∧ y h ≤ ∑ m, cfg.qMax m h},
          ‖playerPseudogradient cfg qn y₁ - playerPseudogradient cfg qn y₂‖ ≤
            Lagg * ‖y₁ - y₂‖)
    {state : JointProfile N H × JointProfile N H}
    (hq : state.1 ∈ jointFeasibleSet cfg)
    {αVec : Fin N → ℝ} (hα : ∀ n, 0 ≤ αVec n)
    (e : GossipEdge G) (n : Fin N) :
    let qBar : Profile H := (N : ℝ)⁻¹ • ∑ m, state.1 m
    let E : ℝ := ∑ m : Fin N, ‖state.2 m - qBar‖ ^ 2
    ‖(gossipEdgeStep cfg G hne hcomp hconv αVec e state).1 n - state.1 n‖ ^ 2 ≤
      (if n = e.1.1 ∨ n = e.1.2 then (αVec n) ^ 2 else 0) *
        (2 * B₀ ^ 2 + 2 * Lagg ^ 2 * (N : ℝ) ^ 2 * E) := by
  intro qBar E
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega) hN)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hE_nonneg : 0 ≤ E := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hagg_eq : aggregatedLoad state.1 = (N : ℝ) • qBar := by
    simp [qBar, aggregatedLoad_def, smul_smul, mul_inv_cancel₀ hN_ne]
  simp only [gossipEdgeStep, WithLp.ofLp_toLp]
  by_cases hact : n = e.1.1 ∨ n = e.1.2
  · simp only [hact, ↓reduceIte]
    have hqn_mem : state.1 n ∈ individualFeasibleSet cfg n :=
      (mem_jointFeasibleSet_iff.mp hq) n
    set projN : Profile H → Profile H :=
      GameTheory.hilbertProjection (individualFeasibleSet cfg n) (hne n) (hcomp n) (hconv n)
    set yRaw : Profile H := (N : ℝ) • ((1 / 2 : ℝ) • (state.2 e.1.1 + state.2 e.1.2))
    set yAvg : Profile H := clampAggLoad cfg yRaw
    set gVal : Profile H := playerPseudogradient cfg (state.1 n) yAvg
    have hproj_fixed : projN (state.1 n) = state.1 n :=
      GameTheory.hilbertProjection_eq_self (hne n) (hcomp n) (hconv n) hqn_mem
    have hnonexp : ‖projN (state.1 n - αVec n • gVal) - state.1 n‖ ≤ αVec n * ‖gVal‖ := by
      have hdist : ‖projN (state.1 n - αVec n • gVal) - projN (state.1 n)‖ ≤
          1 * ‖(state.1 n - αVec n • gVal) - state.1 n‖ :=
        (GameTheory.lipschitzWith_one_hilbertProjection
          (individualFeasibleSet cfg n) (hne n) (hcomp n) (hconv n)).dist_le_mul _ _
      rwa [hproj_fixed, one_mul, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (hα n)] at hdist
    have hgrad_le : ‖gVal‖ ≤ B₀ + Lagg * (N : ℝ) * Real.sqrt E := by
      let z : Fin N → Profile H := fun m ↦ state.2 m - qBar
      have hy_diff : yRaw - aggregatedLoad state.1 =
          (N : ℝ) • ((1 / 2 : ℝ) • (z e.1.1 + z e.1.2)) := by
        dsimp only [yRaw, z]
        rw [hagg_eq, ← smul_sub]
        congr 1
        module
      have hzi : ‖z e.1.1‖ ≤ Real.sqrt E := by
        rw [← Real.sqrt_sq (norm_nonneg (z e.1.1))]
        exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun m : Fin N ↦ ‖z m‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ e.1.1))
      have hzj : ‖z e.1.2‖ ≤ Real.sqrt E := by
        rw [← Real.sqrt_sq (norm_nonneg (z e.1.2))]
        exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun m : Fin N ↦ ‖z m‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ e.1.2))
      have hy_norm : ‖yAvg - aggregatedLoad state.1‖ ≤ (N : ℝ) * Real.sqrt E := by
        dsimp only [yAvg]
        rw [← clampAggLoad_aggregatedLoad hq]
        refine (norm_clampAggLoad_sub_le cfg _ _).trans ?_
        rw [hy_diff, norm_smul, Real.norm_of_nonneg hN_pos.le, norm_smul,
          Real.norm_of_nonneg (by norm_num)]
        have htri := norm_add_le (z e.1.1) (z e.1.2)
        nlinarith
      have hagg_box : ∀ h, (∑ m, cfg.qMin m h) ≤ aggregatedLoad state.1 h ∧
          aggregatedLoad state.1 h ≤ ∑ m, cfg.qMax m h := by
        rw [← clampAggLoad_aggregatedLoad hq]
        exact mem_box_clampAggLoad cfg _
      calc ‖gVal‖
          ≤ ‖playerPseudogradient cfg (state.1 n) (aggregatedLoad state.1)‖ +
              ‖gVal - playerPseudogradient cfg (state.1 n) (aggregatedLoad state.1)‖ := by
            simpa using norm_add_le
              (playerPseudogradient cfg (state.1 n) (aggregatedLoad state.1))
              (gVal - playerPseudogradient cfg (state.1 n) (aggregatedLoad state.1))
        _ ≤ B₀ + Lagg * ‖yAvg - aggregatedLoad state.1‖ :=
            add_le_add (hgrad0 state.1 hq n)
              (hlip n (state.1 n) hqn_mem yAvg (mem_box_clampAggLoad cfg _)
                (aggregatedLoad state.1) hagg_box)
        _ ≤ B₀ + Lagg * ((N : ℝ) * Real.sqrt E) := by gcongr
        _ = B₀ + Lagg * (N : ℝ) * Real.sqrt E := by ring
    have hgrad_sq : ‖gVal‖ ^ 2 ≤ 2 * B₀ ^ 2 + 2 * Lagg ^ 2 * (N : ℝ) ^ 2 * E := by
      have hsq1 : ‖gVal‖ ^ 2 ≤ (B₀ + Lagg * (N : ℝ) * Real.sqrt E) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hgrad_le 2
      have hsq2 : 0 ≤ (B₀ - Lagg * (N : ℝ) * Real.sqrt E) ^ 2 := sq_nonneg _
      have hrsq : (Real.sqrt E) ^ 2 = E := Real.sq_sqrt hE_nonneg
      have hsq_id : (B₀ + Lagg * (N : ℝ) * Real.sqrt E) ^ 2 +
          (B₀ - Lagg * (N : ℝ) * Real.sqrt E) ^ 2 =
          2 * B₀ ^ 2 + 2 * Lagg ^ 2 * (N : ℝ) ^ 2 * E := by
        linear_combination 2 * Lagg ^ 2 * (N : ℝ) ^ 2 * hrsq
      linarith
    calc ‖projN (state.1 n - αVec n • gVal) - state.1 n‖ ^ 2
        ≤ (αVec n * ‖gVal‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnonexp 2
      _ = (αVec n) ^ 2 * ‖gVal‖ ^ 2 := by ring
      _ ≤ (αVec n) ^ 2 * (2 * B₀ ^ 2 + 2 * Lagg ^ 2 * (N : ℝ) ^ 2 * E) :=
          mul_le_mul_of_nonneg_left hgrad_sq (sq_nonneg _)
  · simp [hact]

private lemma expected_gossipEdgeStep_consensus_le (cfg : DsmConfig N H)
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] (hN : 2 ≤ N) (hconn : G.Connected)
    (hne : ∀ n, (individualFeasibleSet cfg n).Nonempty)
    (hcomp : ∀ n, IsComplete (individualFeasibleSet cfg n))
    (hconv : ∀ n, Convex ℝ (individualFeasibleSet cfg n))
    {B₀ Lagg : ℝ} (hLagg : 0 ≤ Lagg)
    (hgrad0 : ∀ q ∈ jointFeasibleSet cfg, ∀ n : Fin N,
      ‖playerPseudogradient cfg (q n) (aggregatedLoad q)‖ ≤ B₀)
    (hlip : ∀ (n : Fin N) (qn : Profile H), qn ∈ individualFeasibleSet cfg n →
      ∀ y₁ ∈ {y : Profile H |
          ∀ h, (∑ m, cfg.qMin m h) ≤ y h ∧ y h ≤ ∑ m, cfg.qMax m h},
        ∀ y₂ ∈ {y : Profile H |
            ∀ h, (∑ m, cfg.qMin m h) ≤ y h ∧ y h ≤ ∑ m, cfg.qMax m h},
          ‖playerPseudogradient cfg qn y₁ - playerPseudogradient cfg qn y₂‖ ≤
            Lagg * ‖y₁ - y₂‖)
    {state : JointProfile N H × JointProfile N H}
    (hq : state.1 ∈ jointFeasibleSet cfg)
    (hsum : ∑ n, state.2 n = aggregatedLoad state.1)
    {αVec : Fin N → ℝ} (hα : ∀ n, 0 ≤ αVec n) :
    let qBar : Profile H := (N : ℝ)⁻¹ • ∑ n, state.1 n
    let E : ℝ := ∑ n : Fin N, ‖state.2 n - qBar‖ ^ 2
    let c₁ : ℝ := 1 / (2 * (N : ℝ) ^ 5)
    let ε : ℝ := c₁ / (2 * (1 - c₁))
    let Ψ : ℝ := ∑ n : Fin N, gossipVertexProb G n * (αVec n) ^ 2
    ∑ e : GossipEdge G, gossipEdgeWeight G e *
      (∑ n : Fin N,
        ‖(gossipEdgeStep cfg G hne hcomp hconv αVec e state).2 n -
          (N : ℝ)⁻¹ • ∑ m : Fin N, (gossipEdgeStep cfg G hne hcomp hconv αVec e state).1 m‖ ^ 2) ≤
      (1 - c₁ / 2) * E +
        (1 + 1 / ε) * Ψ * (2 * B₀ ^ 2 + 2 * Lagg ^ 2 * (N : ℝ) ^ 2 * E) := by
  intro qBar E c₁ ε Ψ
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega) hN)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₁_lt : c₁ < 1 / 2 := by
    dsimp [c₁]
    have h25 : (2 : ℝ) ^ 5 ≤ (N : ℝ) ^ 5 :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hN : (2 : ℝ) ≤ (N : ℝ)) 5
    have hN5 : (32 : ℝ) ≤ (N : ℝ) ^ 5 := by linarith [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hε_pos : 0 < ε := by
    dsimp [ε]
    have : 0 < 1 - c₁ := by linarith
    positivity
  let z : Fin N → Profile H := fun n ↦ state.2 n - qBar
  have hz_sum : ∑ n, z n = 0 := by
    simp only [z, Finset.sum_sub_distrib, hsum, qBar, aggregatedLoad_def, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ hN_ne, one_smul, sub_self]
  have hE_eq : E = ∑ n, ‖z n‖ ^ 2 := rfl
  have hE_nonneg : 0 ≤ E := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hagg_eq : aggregatedLoad state.1 = (N : ℝ) • qBar := by
    simp [qBar, aggregatedLoad_def, smul_smul, mul_inv_cancel₀ hN_ne]
  have hedge_bound : ∀ e : GossipEdge G,
      (∑ n : Fin N,
        ‖(gossipEdgeStep cfg G hne hcomp hconv αVec e state).2 n -
          (N : ℝ)⁻¹ • ∑ m : Fin N, (gossipEdgeStep cfg G hne hcomp hconv αVec e state).1 m‖ ^ 2) ≤
      (1 + ε) * (E - (1 / 2 : ℝ) * ‖z e.1.1 - z e.1.2‖ ^ 2) +
        (1 + 1 / ε) * (∑ n : Fin N, if n = e.1.1 ∨ n = e.1.2 then (αVec n) ^ 2 else 0) *
          (2 * B₀ ^ 2 + 2 * Lagg ^ 2 * (N : ℝ) ^ 2 * E) := by
    intro e
    let i := e.1.1
    let j := e.1.2
    have hij : i ≠ j := G.ne_of_adj e.2
    let stNext := gossipEdgeStep cfg G hne hcomp hconv αVec e state
    let d : Fin N → Profile H := fun n ↦ stNext.1 n - state.1 n
    let dBar : Profile H := (N : ℝ)⁻¹ • ∑ m, d m
    let zAvg : Fin N → Profile H := fun n ↦
      if n = i ∨ n = j then (1 / 2 : ℝ) • (z i + z j) else z n
    have hqBarNext : (N : ℝ)⁻¹ • ∑ m, stNext.1 m = qBar + dBar := by
      simp only [qBar, dBar, d, Finset.sum_sub_distrib, smul_sub]; abel
    have hzNext : ∀ n : Fin N, stNext.2 n - (N : ℝ)⁻¹ • ∑ m, stNext.1 m =
        zAvg n + (d n - dBar) := by
      intro n
      rw [hqBarNext]
      simp only [stNext, gossipEdgeStep, d, zAvg, z, i, j, WithLp.ofLp_toLp]
      by_cases hact : n = e.1.1 ∨ n = e.1.2 <;> simp only [hact, ↓reduceIte] <;> module
    have hquad : ∑ n, ‖stNext.2 n - (N : ℝ)⁻¹ • ∑ m, stNext.1 m‖ ^ 2 ≤
        (1 + ε) * ∑ n, ‖zAvg n‖ ^ 2 + (1 + 1 / ε) * ∑ n, ‖d n - dBar‖ ^ 2 := by
      calc ∑ n, ‖stNext.2 n - (N : ℝ)⁻¹ • ∑ m, stNext.1 m‖ ^ 2
          = ∑ n, ‖zAvg n + (d n - dBar)‖ ^ 2 :=
            Finset.sum_congr rfl fun n _ ↦ by rw [hzNext n]
        _ ≤ ∑ n, ((1 + ε) * ‖zAvg n‖ ^ 2 + (1 + 1 / ε) * ‖d n - dBar‖ ^ 2) :=
            Finset.sum_le_sum fun n _ ↦ young_sq_add _ _ hε_pos
        _ = (1 + ε) * ∑ n, ‖zAvg n‖ ^ 2 + (1 + 1 / ε) * ∑ n, ‖d n - dBar‖ ^ 2 := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hzAvg_sum : ∑ n, ‖zAvg n‖ ^ 2 = E - (1 / 2 : ℝ) * ‖z i - z j‖ ^ 2 := by
      have hdrop := pair_avg_sq_drop z hij; dsimp only [E, zAvg]; linarith
    have hd_coord : ∀ n : Fin N,
        ‖d n‖ ^ 2 ≤ (if n = i ∨ n = j then (αVec n) ^ 2 else 0) *
          (2 * B₀ ^ 2 + 2 * Lagg ^ 2 * (N : ℝ) ^ 2 * E) :=
      gossipEdgeStep_coord_sq_le cfg G hN hne hcomp hconv hLagg hgrad0 hlip hq hα e
    have hd_sum : ∑ n, ‖d n - dBar‖ ^ 2 ≤
        (∑ n : Fin N, if n = i ∨ n = j then (αVec n) ^ 2 else 0) *
          (2 * B₀ ^ 2 + 2 * Lagg ^ 2 * (N : ℝ) ^ 2 * E) := by
      calc ∑ n, ‖d n - dBar‖ ^ 2 ≤ ∑ n, ‖d n‖ ^ 2 := sum_sub_mean_sq_le hN d
        _ ≤ ∑ n, (if n = i ∨ n = j then (αVec n) ^ 2 else 0) *
              (2 * B₀ ^ 2 + 2 * Lagg ^ 2 * (N : ℝ) ^ 2 * E) :=
            Finset.sum_le_sum fun n _ ↦ hd_coord n
        _ = (∑ n : Fin N, if n = i ∨ n = j then (αVec n) ^ 2 else 0) *
              (2 * B₀ ^ 2 + 2 * Lagg ^ 2 * (N : ℝ) ^ 2 * E) := by rw [Finset.sum_mul]
    rw [hzAvg_sum] at hquad
    have hmul_d : (1 + 1 / ε) * ∑ n, ‖d n - dBar‖ ^ 2 ≤
        (1 + 1 / ε) * (∑ n : Fin N, if n = i ∨ n = j then (αVec n) ^ 2 else 0) *
          (2 * B₀ ^ 2 + 2 * Lagg ^ 2 * (N : ℝ) ^ 2 * E) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hd_sum (by positivity)
    linarith
  have hsum_w := sum_gossipEdgeWeight_eq_one hN hconn
  have hpoinc := sum_norm_sq_le_poincare_gossip hN hconn hz_sum
  have hdrop_avg :
      (1 / 2 : ℝ) * ∑ e : GossipEdge G, gossipEdgeWeight G e * ‖z e.1.1 - z e.1.2‖ ^ 2 ≥
        c₁ * E := by
    have hmin_le :
        (1 / (N : ℝ) ^ 2) * ∑ e : GossipEdge G, ‖z e.1.1 - z e.1.2‖ ^ 2 ≤
          ∑ e : GossipEdge G, gossipEdgeWeight G e * ‖z e.1.1 - z e.1.2‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun e _ ↦
        mul_le_mul_of_nonneg_right (gossipEdgeWeight_ge_inv_sq hN hconn e) (sq_nonneg _)
    have hN3_pos : (0 : ℝ) < (N : ℝ) ^ 3 := pow_pos hN_pos 3
    have hE_div : E / (N : ℝ) ^ 3 ≤ ∑ e : GossipEdge G, ‖z e.1.1 - z e.1.2‖ ^ 2 :=
      (div_le_iff₀ hN3_pos).mpr (by simpa [hE_eq, mul_comm] using hpoinc)
    calc c₁ * E = (1 / 2 : ℝ) * ((1 / (N : ℝ) ^ 2) * (E / (N : ℝ) ^ 3)) := by dsimp [c₁]; ring
      _ ≤ (1 / 2 : ℝ) * ((1 / (N : ℝ) ^ 2) * ∑ e : GossipEdge G, ‖z e.1.1 - z e.1.2‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE_div (by positivity)) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * ∑ e : GossipEdge G, gossipEdgeWeight G e * ‖z e.1.1 - z e.1.2‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hmin_le (by norm_num)
  have hΨ_eq :
      ∑ e : GossipEdge G, gossipEdgeWeight G e *
        (∑ n : Fin N, if n = e.1.1 ∨ n = e.1.2 then (αVec n) ^ 2 else 0) = Ψ := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; dsimp only [Ψ]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [gossipVertexProb_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> ring
  let A : ℝ := 1 + ε
  let B : ℝ := (1 + 1 / ε) * (2 * B₀ ^ 2 + 2 * Lagg ^ 2 * (N : ℝ) ^ 2 * E)
  calc ∑ e : GossipEdge G, gossipEdgeWeight G e *
        (∑ n : Fin N,
          ‖(gossipEdgeStep cfg G hne hcomp hconv αVec e state).2 n -
            (N : ℝ)⁻¹ • ∑ m : Fin N, (gossipEdgeStep cfg G hne hcomp hconv αVec e state).1 m‖ ^ 2)
      ≤ ∑ e : GossipEdge G, gossipEdgeWeight G e *
          (A * (E - (1 / 2 : ℝ) * ‖z e.1.1 - z e.1.2‖ ^ 2) +
            B * (∑ n : Fin N, if n = e.1.1 ∨ n = e.1.2 then (αVec n) ^ 2 else 0)) := by
        refine Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left ?_
          (pos_gossipEdgeWeight hN hconn e).le
        exact (hedge_bound e).trans_eq (by dsimp only [A, B]; ring)
    _ = A * ((∑ e : GossipEdge G, gossipEdgeWeight G e) * E -
          (1 / 2 : ℝ) * ∑ e : GossipEdge G, gossipEdgeWeight G e * ‖z e.1.1 - z e.1.2‖ ^ 2) +
          B * (∑ e : GossipEdge G, gossipEdgeWeight G e *
            (∑ n : Fin N, if n = e.1.1 ∨ n = e.1.2 then (αVec n) ^ 2 else 0)) := by
        have hterm_eq : ∀ e : GossipEdge G,
            gossipEdgeWeight G e *
              (A * (E - (1 / 2 : ℝ) * ‖z e.1.1 - z e.1.2‖ ^ 2) +
                B * (∑ n : Fin N, if n = e.1.1 ∨ n = e.1.2 then (αVec n) ^ 2 else 0)) =
            (A * E) * gossipEdgeWeight G e -
              (A * (1 / 2 : ℝ)) * (gossipEdgeWeight G e * ‖z e.1.1 - z e.1.2‖ ^ 2) +
              B * (gossipEdgeWeight G e *
                (∑ n : Fin N, if n = e.1.1 ∨ n = e.1.2 then (αVec n) ^ 2 else 0)) :=
          fun e ↦ by ring
        simp only [hterm_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        ring
    _ ≤ (1 + ε) * (1 * E - c₁ * E) +
          (1 + 1 / ε) * Ψ * (2 * B₀ ^ 2 + 2 * Lagg ^ 2 * (N : ℝ) ^ 2 * E) := by
        rw [hsum_w, hΨ_eq]; dsimp only [A, B]
        have hA_nn : 0 ≤ 1 + ε := by linarith
        nlinarith [hdrop_avg]
    _ = (1 - c₁ / 2) * E +
          (1 + 1 / ε) * Ψ * (2 * B₀ ^ 2 + 2 * Lagg ^ 2 * (N : ℝ) ^ 2 * E) := by
        have h1ε : (1 + ε) * (1 - c₁) = 1 - c₁ / 2 := by
          dsimp [ε]
          have hsub_ne : 1 - c₁ ≠ 0 := by linarith
          field_simp [hsub_ne]
          linarith
        have hmain : (1 + ε) * (1 * E - c₁ * E) = (1 - c₁ / 2) * E := by
          linear_combination E * h1ε
        rw [hmain]

private lemma ae_summable_gossip_consensus_sq (cfg : DsmConfig N H)
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] (hN : 2 ≤ N) (hconn : G.Connected)
    (hne : ∀ n, (individualFeasibleSet cfg n).Nonempty)
    (hcomp : ∀ n, IsComplete (individualFeasibleSet cfg n))
    (hconv : ∀ n, Convex ℝ (individualFeasibleSet cfg n))
    {q0 : JointProfile N H} (hq0 : q0 ∈ jointFeasibleSet cfg)
    {B₀ Lagg : ℝ} (hLagg : 0 ≤ Lagg)
    (hgrad0 : ∀ q ∈ jointFeasibleSet cfg, ∀ n : Fin N,
      ‖playerPseudogradient cfg (q n) (aggregatedLoad q)‖ ≤ B₀)
    (hlip : ∀ (n : Fin N) (qn : Profile H), qn ∈ individualFeasibleSet cfg n →
      ∀ y₁ ∈ {y : Profile H |
          ∀ h, (∑ m, cfg.qMin m h) ≤ y h ∧ y h ≤ ∑ m, cfg.qMax m h},
        ∀ y₂ ∈ {y : Profile H |
            ∀ h, (∑ m, cfg.qMin m h) ≤ y h ∧ y h ≤ ∑ m, cfg.qMax m h},
          ‖playerPseudogradient cfg qn y₁ - playerPseudogradient cfg qn y₂‖ ≤
            Lagg * ‖y₁ - y₂‖) :
    ∀ᵐ ω ∂(gossipMeasure G hN hconn),
      Summable (fun t : ℕ ↦
        ∑ n : Fin N,
          ‖(asyncGossipIter cfg G hne hcomp hconv q0 ω t).2 n -
            (N : ℝ)⁻¹ • ∑ m : Fin N, (asyncGossipIter cfg G hne hcomp hconv q0 ω t).1 m‖ ^ 2) := by
  let P := gossipMeasure G hN hconn
  let ℱ := gossipFiltration G
  let q : ℕ → (ℕ → GossipEdge G) → JointProfile N H :=
    fun t ω ↦ (asyncGossipIter cfg G hne hcomp hconv q0 ω t).1
  let qHat : ℕ → (ℕ → GossipEdge G) → JointProfile N H :=
    fun t ω ↦ (asyncGossipIter cfg G hne hcomp hconv q0 ω t).2
  let E : ℕ → (ℕ → GossipEdge G) → ℝ := fun t ω ↦
    ∑ n : Fin N, ‖qHat t ω n - (N : ℝ)⁻¹ • ∑ m : Fin N, q t ω m‖ ^ 2
  let c₁ : ℝ := 1 / (2 * (N : ℝ) ^ 5)
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  have hc₁_lt : c₁ < 1 / 2 := by
    dsimp [c₁]
    have h25 : (2 : ℝ) ^ 5 ≤ (N : ℝ) ^ 5 :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hN : (2 : ℝ) ≤ (N : ℝ)) 5
    have hN5 : (32 : ℝ) ≤ (N : ℝ) ^ 5 := by linarith [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  let ε : ℝ := c₁ / (2 * (1 - c₁))
  have hε_pos : 0 < ε := by
    dsimp [ε]; have : 0 < 1 - c₁ := by linarith
    positivity
  let Ψ : ℕ → (ℕ → GossipEdge G) → ℝ := fun t ω ↦
    ∑ n : Fin N, gossipVertexProb G n * (1 / ((gossipUpdateCount ω n t : ℝ) + 1)) ^ 2
  let βE : ℕ → (ℕ → GossipEdge G) → ℝ := fun t ω ↦
    (1 + 1 / ε) * (2 * Lagg ^ 2 * (N : ℝ) ^ 2) * Ψ t ω
  let DE : ℕ → (ℕ → GossipEdge G) → ℝ := fun t ω ↦ (c₁ / 2) * E t ω
  let ξE : ℕ → (ℕ → GossipEdge G) → ℝ := fun t ω ↦
    (1 + 1 / ε) * (2 * B₀ ^ 2) * Ψ t ω
  have hE_fac : ∀ t : ℕ, ∃ g : (Fin t → GossipEdge G) → ℝ, ∀ ω, E t ω = g (prefixProj t ω) := by
    intro t
    obtain ⟨gs, hgs⟩ := asyncGossipIter_factors_prefix cfg G hne hcomp hconv q0 t
    refine ⟨fun y ↦ ∑ n : Fin N, ‖(gs y).2 n - (N : ℝ)⁻¹ • ∑ m : Fin N, (gs y).1 m‖ ^ 2,
      fun ω ↦ ?_⟩
    dsimp only [E, q, qHat]
    rw [hgs ω]
  have hΨ_fac : ∀ t : ℕ, ∃ g : (Fin t → GossipEdge G) → ℝ, ∀ ω, Ψ t ω = g (prefixProj t ω) := by
    intro t
    choose gc hgc using fun n : Fin N ↦ gossipUpdateCount_factors_prefix (G := G) n t
    refine ⟨fun y ↦ ∑ n : Fin N, gossipVertexProb G n * (1 / ((gc n y : ℝ) + 1)) ^ 2,
      fun ω ↦ ?_⟩
    dsimp only [Ψ]
    simp_rw [hgc _ ω]
  have hasm : MeasureTheory.IsAlmostSupermartingale E βE DE ξE ℱ P := by
    rw [MeasureTheory.isAlmostSupermartingale_iff]
    refine ⟨fun t ↦ stronglyMeasurable_of_factors_prefix (hE_fac t),
      fun t ↦ (stronglyMeasurable_of_factors_prefix (hΨ_fac t)).const_mul _,
      fun t ↦ (stronglyMeasurable_of_factors_prefix (hE_fac t)).const_mul _,
      fun t ↦ (stronglyMeasurable_of_factors_prefix (hΨ_fac t)).const_mul _,
      fun t ↦ integrable_of_factors_prefix (hE_fac t),
      fun t ↦ Filter.Eventually.of_forall fun ω ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _,
      fun t ↦ Filter.Eventually.of_forall fun ω ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun n _ ↦ mul_nonneg (pos_gossipVertexProb hN hconn n).le (sq_nonneg _)),
      fun t ↦ Filter.Eventually.of_forall fun ω ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      fun t ↦ Filter.Eventually.of_forall fun ω ↦ mul_nonneg (by positivity)
        (Finset.sum_nonneg fun n _ ↦ mul_nonneg (pos_gossipVertexProb hN hconn n).le (sq_nonneg _)),
      fun t ↦ ?_⟩
    let Φ : (ℕ → GossipEdge G) → GossipEdge G → ℝ := fun ω e ↦
      let stNext := gossipEdgeStep cfg G hne hcomp hconv
        (fun n ↦ 1 / ((gossipUpdateCount ω n t : ℝ) + 1)) e
        (asyncGossipIter cfg G hne hcomp hconv q0 ω t)
      ∑ n : Fin N, ‖stNext.2 n - (N : ℝ)⁻¹ • ∑ m : Fin N, stNext.1 m‖ ^ 2
    have hΦ_fac : ∀ e : GossipEdge G,
        ∃ g : (Fin t → GossipEdge G) → ℝ, ∀ ω, Φ ω e = g (prefixProj t ω) := by
      intro e
      obtain ⟨gs, hgs⟩ := asyncGossipIter_factors_prefix cfg G hne hcomp hconv q0 t
      choose gc hgc using fun n : Fin N ↦ gossipUpdateCount_factors_prefix (G := G) n t
      refine ⟨fun y ↦
        let stNext := gossipEdgeStep cfg G hne hcomp hconv
          (fun n ↦ 1 / ((gc n y : ℝ) + 1)) e (gs y)
        ∑ n : Fin N, ‖stNext.2 n - (N : ℝ)⁻¹ • ∑ m : Fin N, stNext.1 m‖ ^ 2, fun ω ↦ ?_⟩
      dsimp only [Φ]
      rw [hgs ω]
      simp_rw [hgc _ ω]
    have hE_succ : E (t + 1) = fun ω ↦ Φ ω (ω t) := by
      ext ω
      dsimp only [E, q, qHat, Φ]
      rw [asyncGossipIter_succ, asyncGossipStep_eq_gossipEdgeStep]
    rw [hE_succ]
    filter_upwards [condExp_gossipStep hN hconn t Φ hΦ_fac] with ω hce
    rw [hce]
    have hstep_le := expected_gossipEdgeStep_consensus_le cfg hN hconn hne hcomp hconv
      hLagg hgrad0 hlip
      (asyncGossipIter_fst_mem_jointFeasibleSet cfg G hne hcomp hconv hq0 ω t)
      (sum_asyncGossipIter_snd_eq_aggregatedLoad cfg G hne hcomp hconv q0 ω t)
      (αVec := fun n ↦ 1 / ((gossipUpdateCount ω n t : ℝ) + 1))
      (fun n ↦ by positivity)
    have hcoeffs :
        (1 + 1 / (1 / (2 * (N : ℝ) ^ 5) / (2 * (1 - 1 / (2 * (N : ℝ) ^ 5))))) *
          (∑ n : Fin N, gossipVertexProb G n *
            (1 / ((gossipUpdateCount ω n t : ℝ) + 1)) ^ 2) *
          (2 * B₀ ^ 2 + 2 * Lagg ^ 2 * (N : ℝ) ^ 2 * E t ω) =
        βE t ω * E t ω + ξE t ω := by
      dsimp only [βE, ξE, Ψ, c₁, ε]
      simp only [one_div]
      ring
    dsimp only [DE, E, q, qHat, c₁] at hstep_le hcoeffs ⊢
    linarith
  have hΨ_ae : ∀ᵐ ω ∂P, Summable (fun t : ℕ ↦ Ψ t ω) := by
    have hall := ae_all_iff.mpr fun n : Fin N ↦ ae_summable_updateCount_rate hN hconn n
    filter_upwards [hall] with ω hω
    dsimp only [Ψ]
    exact summable_finsetSum Finset.univ fun n _ ↦ (hω n).2.mul_left _
  have hβ_ae : ∀ᵐ ω ∂P, Summable (fun t : ℕ ↦ βE t ω) := by
    filter_upwards [hΨ_ae] with ω hΨω using hΨω.mul_left _
  have hξ_ae : ∀ᵐ ω ∂P, Summable (fun t : ℕ ↦ ξE t ω) := by
    filter_upwards [hΨ_ae] with ω hΨω using hΨω.mul_left _
  obtain ⟨hD_ae, _⟩ := hasm.ae_summable_and_exists_tendsto hβ_ae hξ_ae
  filter_upwards [hD_ae] with ω hD_sum
  have hc2_pos : 0 < c₁ / 2 := half_pos hc₁_pos
  exact (hD_sum.mul_left (c₁ / 2)⁻¹).congr fun t ↦ by
    dsimp only [DE, E, q, qHat]
    rw [← one_div]
    field_simp [hc2_pos.ne']

private lemma summable_gossip_noise {Ccons Cstep Csq : ℝ}
    (hCstep : 0 ≤ Cstep) (hCsq : 0 ≤ Csq)
    {E stepErr stepSq : ℕ → ℝ}
    (hE_nn : ∀ t, 0 ≤ E t) (hse_nn : ∀ t, 0 ≤ stepErr t) (hss_nn : ∀ t, 0 ≤ stepSq t)
    (hE : Summable E) (hse : Summable stepErr) (hss : Summable stepSq) :
    Summable (fun t : ℕ ↦
      Ccons * (1 / ((t : ℝ) + 1) ^ 2 + E t) +
        Cstep * stepErr t * (1 + E t) +
        Csq * stepSq t * (1 + E t)) := by
  have hp2 : Summable (fun t : ℕ ↦ 1 / ((t : ℝ) + 1) ^ 2) := by
    have h := (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
    refine h.congr fun t ↦ ?_
    have ht : 0 < (t : ℝ) + 1 := by positivity
    simp [abs_of_pos ht]
  obtain ⟨ME, hME⟩ := hE.tendsto_atTop_zero.bddAbove_range
  have h1 : Summable (fun t : ℕ ↦ Ccons * (1 / ((t : ℝ) + 1) ^ 2 + E t)) :=
    (hp2.add hE).mul_left Ccons
  have h2 : Summable (fun t : ℕ ↦ Cstep * stepErr t * (1 + E t)) :=
    Summable.of_nonneg_of_le
      (fun t ↦ mul_nonneg (mul_nonneg hCstep (hse_nn t)) (add_nonneg zero_le_one (hE_nn t)))
      (fun t ↦ mul_le_mul_of_nonneg_left
        (add_le_add_right (hME (Set.mem_range_self t)) 1)
        (mul_nonneg hCstep (hse_nn t)))
      ((hse.mul_left Cstep).mul_right (1 + ME))
  have h3 : Summable (fun t : ℕ ↦ Csq * stepSq t * (1 + E t)) :=
    Summable.of_nonneg_of_le
      (fun t ↦ mul_nonneg (mul_nonneg hCsq (hss_nn t)) (add_nonneg zero_le_one (hE_nn t)))
      (fun t ↦ mul_le_mul_of_nonneg_left
        (add_le_add_right (hME (Set.mem_range_self t)) 1)
        (mul_nonneg hCsq (hss_nn t)))
      ((hss.mul_left Csq).mul_right (1 + ME))
  exact (h1.add h2).add h3

private lemma ae_tendsto_zero_of_almostSupermartingale_harmonic
    {Ω : Type*} {m0 : MeasurableSpace Ω} {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsFiniteMeasure P] {ℱ : MeasureTheory.Filtration ℕ m0}
    {V ξ : ℕ → Ω → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hasm : MeasureTheory.IsAlmostSupermartingale V (fun _ _ ↦ 0)
      (fun t ω ↦ (2 * μ / ((t : ℝ) + 1)) * V t ω) ξ ℱ P)
    (hξ : ∀ᵐ ω ∂P, Summable (fun t : ℕ ↦ ξ t ω)) :
    ∀ᵐ ω ∂P, Filter.Tendsto (fun t : ℕ ↦ V t ω) Filter.atTop (𝓝 0) := by
  obtain ⟨hD_ae, hv_ae⟩ :=
    hasm.ae_summable_and_exists_tendsto (Filter.Eventually.of_forall fun _ ↦ summable_zero) hξ
  filter_upwards [hD_ae, hv_ae] with ω hD_sum ⟨v, hv_nn, hv_lim⟩
  have hv_zero : v = 0 := by
    by_contra hv_ne
    have hv_pos : 0 < v := lt_of_le_of_ne hv_nn (Ne.symm hv_ne)
    obtain ⟨T, hT⟩ :=
      Filter.eventually_atTop.mp (hv_lim.eventually (le_mem_nhds (half_lt_self hv_pos)))
    have hharm : Summable (fun t : ℕ ↦ 1 / ((t : ℝ) + 1)) := by
      rw [← summable_nat_add_iff T]
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (f := fun k ↦ (1 / (μ * v)) * ((2 * μ / (((k + T : ℕ) : ℝ) + 1)) * V (k + T) ω))
        (fun k ↦ ?_) ((hD_sum.comp_injective (add_left_injective T)).mul_left (1 / (μ * v)))
      have hk := hT (k + T) (Nat.le_add_left T k)
      have ht_pos : 0 < ((k + T : ℕ) : ℝ) + 1 := by positivity
      calc 1 / (((k + T : ℕ) : ℝ) + 1)
          = (1 / (μ * v)) * ((2 * μ / (((k + T : ℕ) : ℝ) + 1)) * (v / 2)) := by
            field_simp [hμ.ne', hv_pos.ne', ht_pos.ne']
        _ ≤ (1 / (μ * v)) * ((2 * μ / (((k + T : ℕ) : ℝ) + 1)) * V (k + T) ω) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk (by positivity))
              (by positivity)
    have hnot_harm : ¬ Summable (fun t : ℕ ↦ 1 / ((t : ℝ) + 1)) := by
      have h := (Real.summable_one_div_nat_add_rpow 1 1).not.mpr (by norm_num)
      refine fun hs ↦ h (hs.congr fun t ↦ ?_)
      have ht : 0 < (t : ℝ) + 1 := by positivity
      simp [abs_of_pos ht]
    exact hnot_harm hharm
  rwa [hv_zero] at hv_lim

/-- Almost-sure convergence of `Algorithm 3` (`Proposition 4`) to the unique variational
inequality solution `qStar`
under strong monotonicity of `gamePseudogradient cfg` on `jointFeasibleSet cfg`. -/
theorem ae_tendsto_asyncGossipIter_of_stronglyMonotone (cfg : DsmConfig N H)
    (hne : ∀ n, (individualFeasibleSet cfg n).Nonempty)
    (hcomp : ∀ n, IsComplete (individualFeasibleSet cfg n))
    (hconv : ∀ n, Convex ℝ (individualFeasibleSet cfg n))
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] (hN : 2 ≤ N) (hconn : G.Connected)
    {q0 : JointProfile N H} (hq0 : q0 ∈ jointFeasibleSet cfg)
    {qStar : JointProfile N H}
    (hqStar : GameTheory.IsVariationalInequalitySol (jointFeasibleSet cfg)
      (gamePseudogradient cfg) qStar)
    {μ : ℝ} (hμ : 0 < μ)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn (jointFeasibleSet cfg) μ
      (gamePseudogradient cfg))
    {Lagg : ℝ} (hLagg : 0 ≤ Lagg)
    (hlip : ∀ (n : Fin N) (qn : Profile H), qn ∈ individualFeasibleSet cfg n →
      ∀ y₁ ∈ {y : Profile H | ∀ h, (∑ m, cfg.qMin m h) ≤ y h ∧ y h ≤ ∑ m, cfg.qMax m h},
        ∀ y₂ ∈ {y : Profile H | ∀ h, (∑ m, cfg.qMin m h) ≤ y h ∧ y h ≤ ∑ m, cfg.qMax m h},
          ‖playerPseudogradient cfg qn y₁ - playerPseudogradient cfg qn y₂‖ ≤ Lagg * ‖y₁ - y₂‖) :
    ∀ᵐ ω ∂(gossipMeasure G hN hconn),
      Filter.Tendsto
        (fun t ↦ (asyncGossipIter cfg G hne hcomp hconv q0 ω t).1)
        Filter.atTop (𝓝 qStar) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega) hN)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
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
  have hcont_F : Continuous (fun q : JointProfile N H ↦ ‖gamePseudogradient cfg q‖) := by
    refine Continuous.norm ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun n ↦
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun h ↦ ?_)))
    simp only [slotPseudogradient_apply, aggregatedLoad_apply]
    have hp_nn : 0 ≤ cfg.priceExpB h - 1 := sub_nonneg.mpr (cfg.one_le_priceExpB h)
    have hagg_cont : Continuous (fun q : JointProfile N H ↦ ∑ m : Fin N, q m h) := by
      classical
      induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        refine (((PiLp.continuous_apply 2 (fun _ : Fin H ↦ ℝ) h).comp
          (PiLp.continuous_apply 2 (fun _ : Fin N ↦ Profile H) a)).add ih).congr fun q ↦ ?_
        simp [Finset.sum_insert ha]
    have hqn_cont : Continuous (fun q : JointProfile N H ↦ q n h) :=
      (PiLp.continuous_apply 2 (fun _ : Fin H ↦ ℝ) h).comp
        (PiLp.continuous_apply 2 (fun _ : Fin N ↦ Profile H) n)
    exact ((continuous_const.mul ((Real.continuous_rpow_const hp_nn).comp hagg_cont)).mul
      ((continuous_const.mul hqn_cont).add hagg_cont)).add continuous_const
  obtain ⟨B₀', hB₀'⟩ :=
    (jointFeasibleSet_isCompact cfg).exists_bound_of_continuousOn hcont_F.continuousOn
  let B₀ : ℝ := max B₀' 0
  have hB₀ : 0 ≤ B₀ := le_max_right _ _
  have hgrad0 : ∀ q ∈ jointFeasibleSet cfg, ∀ n : Fin N,
      ‖playerPseudogradient cfg (q n) (aggregatedLoad q)‖ ≤ B₀ := fun q hq n ↦
    (PiLp.norm_apply_le (gamePseudogradient cfg q) n).trans
      ((by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hB₀' q hq :
        ‖gamePseudogradient cfg q‖ ≤ B₀').trans (le_max_left _ _))
  let q : ℕ → (ℕ → GossipEdge G) → JointProfile N H :=
    fun t ω ↦ (asyncGossipIter cfg G hne hcomp hconv q0 ω t).1
  let qHat : ℕ → (ℕ → GossipEdge G) → JointProfile N H :=
    fun t ω ↦ (asyncGossipIter cfg G hne hcomp hconv q0 ω t).2
  let V : ℕ → (ℕ → GossipEdge G) → ℝ := fun t ω ↦ ∑ n : Fin N, ‖q t ω n - qStar n‖ ^ 2
  let E : ℕ → (ℕ → GossipEdge G) → ℝ := fun t ω ↦
    ∑ n : Fin N, ‖qHat t ω n - (N : ℝ)⁻¹ • ∑ m : Fin N, q t ω m‖ ^ 2
  let αTilde : ℕ → (ℕ → GossipEdge G) → Fin N → ℝ :=
    fun t ω n ↦ 1 / ((gossipUpdateCount ω n t : ℝ) + 1)
  let stepErr : ℕ → (ℕ → GossipEdge G) → ℝ :=
    fun t ω ↦ ∑ n : Fin N, |αTilde t ω n - 1 / (gossipVertexProb G n * ((t : ℝ) + 1))|
  let stepSq : ℕ → (ℕ → GossipEdge G) → ℝ :=
    fun t ω ↦ ∑ n : Fin N, gossipVertexProb G n * (αTilde t ω n) ^ 2
  let Ccons : ℝ := Lagg * (N : ℝ) ^ 2 * D
  let Cstep : ℝ := 2 * D * (B₀ + Lagg * (N : ℝ))
  let Csq : ℝ := 2 * B₀ ^ 2 + 2 * Lagg ^ 2 * (N : ℝ) ^ 2
  let ξ : ℕ → (ℕ → GossipEdge G) → ℝ := fun t ω ↦
    Ccons * (1 / ((t : ℝ) + 1) ^ 2 + E t ω) +
      Cstep * stepErr t ω * (1 + E t ω) + Csq * stepSq t ω * (1 + E t ω)
  have hV_fac : ∀ t : ℕ, ∃ g : (Fin t → GossipEdge G) → ℝ, ∀ ω, V t ω = g (prefixProj t ω) := by
    intro t; obtain ⟨gs, hgs⟩ := asyncGossipIter_factors_prefix cfg G hne hcomp hconv q0 t
    exact ⟨fun y ↦ ∑ n : Fin N, ‖(gs y).1 n - qStar n‖ ^ 2, fun ω ↦ by dsimp [V, q]; rw [hgs ω]⟩
  have hE_fac : ∀ t : ℕ, ∃ g : (Fin t → GossipEdge G) → ℝ, ∀ ω, E t ω = g (prefixProj t ω) := by
    intro t; obtain ⟨gs, hgs⟩ := asyncGossipIter_factors_prefix cfg G hne hcomp hconv q0 t
    refine ⟨fun y ↦ ∑ n : Fin N, ‖(gs y).2 n - (N : ℝ)⁻¹ • ∑ m : Fin N, (gs y).1 m‖ ^ 2,
      fun ω ↦ by dsimp [E, q, qHat]; rw [hgs ω]⟩
  have hα_fac : ∀ (t : ℕ) (n : Fin N),
      ∃ g : (Fin t → GossipEdge G) → ℝ, ∀ ω, αTilde t ω n = g (prefixProj t ω) := by
    intro t n
    obtain ⟨gc, hgc⟩ := gossipUpdateCount_factors_prefix (G := G) n t
    refine ⟨fun y ↦ 1 / ((gc y : ℝ) + 1), fun ω ↦ ?_⟩
    dsimp only [αTilde]
    rw [hgc ω]
  have hξ_fac : ∀ t : ℕ, ∃ g : (Fin t → GossipEdge G) → ℝ, ∀ ω, ξ t ω = g (prefixProj t ω) := by
    intro t
    obtain ⟨gE, hgE⟩ := hE_fac t
    choose gα hgα using fun n : Fin N ↦ hα_fac t n
    refine ⟨fun y ↦
      Ccons * (1 / ((t : ℝ) + 1) ^ 2 + gE y) +
        Cstep * (∑ n : Fin N, |gα n y - 1 / (gossipVertexProb G n * ((t : ℝ) + 1))|) *
          (1 + gE y) +
        Csq * (∑ n : Fin N, gossipVertexProb G n * (gα n y) ^ 2) * (1 + gE y), fun ω ↦ ?_⟩
    dsimp only [ξ, stepErr, stepSq]
    rw [hgE ω]
    simp_rw [hgα _ ω]
  have hasm : MeasureTheory.IsAlmostSupermartingale V (fun _ _ ↦ 0)
      (fun t ω ↦ (2 * μ / ((t : ℝ) + 1)) * V t ω) ξ
      (gossipFiltration G) (gossipMeasure G hN hconn) := by
    rw [MeasureTheory.isAlmostSupermartingale_iff]
    refine ⟨fun t ↦ stronglyMeasurable_of_factors_prefix (hV_fac t),
      fun _ ↦ stronglyMeasurable_const,
      fun t ↦ (stronglyMeasurable_of_factors_prefix (hV_fac t)).const_mul _,
      fun t ↦ stronglyMeasurable_of_factors_prefix (hξ_fac t),
      fun t ↦ integrable_of_factors_prefix (hV_fac t),
      fun t ↦ Filter.Eventually.of_forall fun ω ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _,
      fun _ ↦ Filter.Eventually.of_forall fun _ ↦ le_rfl,
      fun t ↦ Filter.Eventually.of_forall fun ω ↦
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      fun t ↦ Filter.Eventually.of_forall fun ω ↦ ?_,
      fun t ↦ ?_⟩
    · have hE0 : 0 ≤ E t ω := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hse0 : 0 ≤ stepErr t ω := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hss0 : 0 ≤ stepSq t ω := Finset.sum_nonneg fun n _ ↦
        mul_nonneg (pos_gossipVertexProb hN hconn n).le (sq_nonneg _)
      change (0 : ℝ) ≤ ξ t ω
      dsimp only [ξ]
      have h1 : 0 ≤ Ccons * (1 / ((t : ℝ) + 1) ^ 2 + E t ω) :=
        mul_nonneg (by dsimp [Ccons]; positivity) (by positivity)
      have h2 : 0 ≤ Cstep * stepErr t ω * (1 + E t ω) :=
        mul_nonneg (mul_nonneg (by dsimp [Cstep]; positivity) hse0) (by linarith)
      have h3 : 0 ≤ Csq * stepSq t ω * (1 + E t ω) :=
        mul_nonneg (mul_nonneg (by dsimp [Csq]; positivity) hss0) (by linarith)
      linarith
    · let Φ : (ℕ → GossipEdge G) → GossipEdge G → ℝ := fun ω e ↦
        let stNext := gossipEdgeStep cfg G hne hcomp hconv (αTilde t ω) e
          (asyncGossipIter cfg G hne hcomp hconv q0 ω t)
        ∑ n : Fin N, ‖stNext.1 n - qStar n‖ ^ 2
      have hΦ_fac : ∀ e : GossipEdge G,
          ∃ g : (Fin t → GossipEdge G) → ℝ, ∀ ω, Φ ω e = g (prefixProj t ω) := by
        intro e
        obtain ⟨gs, hgs⟩ := asyncGossipIter_factors_prefix cfg G hne hcomp hconv q0 t
        choose gα hgα using fun n : Fin N ↦ hα_fac t n
        refine ⟨fun y ↦
          let stNext := gossipEdgeStep cfg G hne hcomp hconv (fun n ↦ gα n y) e (gs y)
          ∑ n : Fin N, ‖stNext.1 n - qStar n‖ ^ 2, fun ω ↦ ?_⟩
        have hα_eq : αTilde t ω = fun n ↦ gα n (prefixProj t ω) := funext fun n ↦ hgα n ω
        dsimp only [Φ]
        rw [hgs ω, hα_eq]
      have hV_succ : V (t + 1) = fun ω ↦ Φ ω (ω t) := by
        ext ω
        dsimp only [V, q, Φ]
        rw [asyncGossipIter_succ, asyncGossipStep_eq_gossipEdgeStep]
      rw [hV_succ]
      filter_upwards [condExp_gossipStep hN hconn t Φ hΦ_fac] with ω hce
      rw [hce, add_zero, one_mul]
      have hqt_mem : q t ω ∈ jointFeasibleSet cfg :=
        asyncGossipIter_fst_mem_jointFeasibleSet cfg G hne hcomp hconv hq0 ω t
      have hsum_t : ∑ n, qHat t ω n = aggregatedLoad (q t ω) :=
        sum_asyncGossipIter_snd_eq_aggregatedLoad cfg G hne hcomp hconv q0 ω t
      let qBar : Profile H := (N : ℝ)⁻¹ • ∑ m, q t ω m
      have hagg_eq : aggregatedLoad (q t ω) = (N : ℝ) • qBar := by
        simp [qBar, aggregatedLoad_def, smul_smul, mul_inv_cancel₀ hN_ne]
      let z : Fin N → Profile H := fun n ↦ qHat t ω n - qBar
      have hE_nonneg : 0 ≤ E t ω := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hzi_le : ∀ m : Fin N, ‖z m‖ ≤ Real.sqrt (E t ω) := by
        intro m
        rw [← Real.sqrt_sq (norm_nonneg (z m))]
        exact Real.sqrt_le_sqrt
          (Finset.single_le_sum (f := fun k : Fin N ↦ ‖z k‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ m))
      have hq_coord_le : ∀ n : Fin N, ‖q t ω n - qStar n‖ ≤ D := by
        intro n
        exact (PiLp.norm_apply_le (q t ω - qStar) n).trans
          (hdiam (q t ω) hqt_mem qStar hqStar.mem)
      let yEst : GossipEdge G → Profile H := fun e ↦
        clampAggLoad cfg ((N : ℝ) • ((1 / 2 : ℝ) • (qHat t ω e.1.1 + qHat t ω e.1.2)))
      have hedge_expand : ∀ e : GossipEdge G,
          Φ ω e ≤ V t ω +
            ∑ n : Fin N, if n = e.1.1 ∨ n = e.1.2 then
              (- 2 * αTilde t ω n *
                  inner ℝ (playerPseudogradient cfg (q t ω n) (yEst e)) (q t ω n - qStar n) +
                (αTilde t ω n) ^ 2 * ‖playerPseudogradient cfg (q t ω n) (yEst e)‖ ^ 2)
            else 0 := by
        intro e
        dsimp only [Φ, V, q, yEst, gossipEdgeStep, WithLp.ofLp_toLp]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun n _ ↦ ?_
        by_cases hact : n = e.1.1 ∨ n = e.1.2
        · simp only [hact, ↓reduceIte]
          have hqStar_n : GameTheory.hilbertProjection (individualFeasibleSet cfg n)
              (hne n) (hcomp n) (hconv n) (qStar n) = qStar n :=
            GameTheory.hilbertProjection_eq_self (hne n) (hcomp n) (hconv n)
              ((mem_jointFeasibleSet_iff.mp hqStar.mem) n)
          let g_en := playerPseudogradient cfg ((asyncGossipIter cfg G hne hcomp hconv q0 ω t).1 n)
            (clampAggLoad cfg ((N : ℝ) • ((1 / 2 : ℝ) • (qHat t ω e.1.1 + qHat t ω e.1.2))))
          have hnonexp :
              ‖GameTheory.hilbertProjection (individualFeasibleSet cfg n)
                (hne n) (hcomp n) (hconv n)
                ((asyncGossipIter cfg G hne hcomp hconv q0 ω t).1 n - αTilde t ω n • g_en) -
                qStar n‖ ≤
              ‖((asyncGossipIter cfg G hne hcomp hconv q0 ω t).1 n - qStar n) -
                αTilde t ω n • g_en‖ := by
            conv_lhs => rw [← hqStar_n]
            have hlip_p :=
              (GameTheory.lipschitzWith_one_hilbertProjection
                (individualFeasibleSet cfg n) (hne n) (hcomp n) (hconv n)).dist_le_mul
                ((asyncGossipIter cfg G hne hcomp hconv q0 ω t).1 n - αTilde t ω n • g_en)
                (qStar n)
            simpa only [dist_eq_norm, NNReal.coe_one, one_mul, sub_right_comm] using hlip_p
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hnonexp 2
          have hexp :
              ‖((asyncGossipIter cfg G hne hcomp hconv q0 ω t).1 n - qStar n) -
                αTilde t ω n • g_en‖ ^ 2 =
              ‖(asyncGossipIter cfg G hne hcomp hconv q0 ω t).1 n - qStar n‖ ^ 2 -
                2 * αTilde t ω n *
                  inner ℝ g_en ((asyncGossipIter cfg G hne hcomp hconv q0 ω t).1 n - qStar n) +
                (αTilde t ω n) ^ 2 * ‖g_en‖ ^ 2 := by
            rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul,
              Real.norm_of_nonneg (by dsimp [αTilde]; positivity)]
            ring
          linarith
        · simp [hact]
      have hgrad_err : ∀ (n : Fin N) (e : GossipEdge G),
          ‖playerPseudogradient cfg (q t ω n) (yEst e) - gamePseudogradient cfg (q t ω) n‖ ≤
            Lagg * (N : ℝ) * Real.sqrt (E t ω) := by
        intro n e
        have hqn_mem : q t ω n ∈ individualFeasibleSet cfg n :=
          (mem_jointFeasibleSet_iff.mp hqt_mem) n
        rw [gamePseudogradient_apply]
        let yRaw := (N : ℝ) • ((1 / 2 : ℝ) • (qHat t ω e.1.1 + qHat t ω e.1.2))
        have hyRaw_diff : yRaw - aggregatedLoad (q t ω) =
            (N : ℝ) • ((1 / 2 : ℝ) • (z e.1.1 + z e.1.2)) := by
          dsimp only [yRaw, z, qBar]
          rw [hagg_eq, ← smul_sub]
          congr 1
          dsimp only [qBar]
          module
        have hy_norm : ‖yEst e - aggregatedLoad (q t ω)‖ ≤ (N : ℝ) * Real.sqrt (E t ω) := by
          rw [← clampAggLoad_aggregatedLoad hqt_mem]
          refine (norm_clampAggLoad_sub_le cfg yRaw (aggregatedLoad (q t ω))).trans ?_
          rw [hyRaw_diff, norm_smul, Real.norm_of_nonneg hN_pos.le, norm_smul,
            Real.norm_of_nonneg (by norm_num)]
          have htri := norm_add_le (z e.1.1) (z e.1.2)
          have h1 := hzi_le e.1.1
          have h2 := hzi_le e.1.2
          nlinarith
        have hagg_box : aggregatedLoad (q t ω) ∈
            {y : Profile H | ∀ h, (∑ m, cfg.qMin m h) ≤ y h ∧ y h ≤ ∑ m, cfg.qMax m h} := by
          rw [← clampAggLoad_aggregatedLoad hqt_mem]
          exact fun h ↦ mem_box_clampAggLoad cfg _ h
        calc ‖playerPseudogradient cfg (q t ω n) (yEst e) -
              playerPseudogradient cfg (q t ω n) (aggregatedLoad (q t ω))‖
            ≤ Lagg * ‖yEst e - aggregatedLoad (q t ω)‖ :=
              hlip n (q t ω n) hqn_mem (yEst e) (fun h ↦ mem_box_clampAggLoad cfg yRaw h)
                (aggregatedLoad (q t ω)) hagg_box
          _ ≤ Lagg * ((N : ℝ) * Real.sqrt (E t ω)) :=
              mul_le_mul_of_nonneg_left hy_norm hLagg
          _ = Lagg * (N : ℝ) * Real.sqrt (E t ω) := by ring
      have hgrad_norm : ∀ (n : Fin N) (e : GossipEdge G),
          ‖playerPseudogradient cfg (q t ω n) (yEst e)‖ ≤
            B₀ + Lagg * (N : ℝ) * Real.sqrt (E t ω) := by
        intro n e
        calc ‖playerPseudogradient cfg (q t ω n) (yEst e)‖
            ≤ ‖playerPseudogradient cfg (q t ω n) (aggregatedLoad (q t ω))‖ +
                ‖playerPseudogradient cfg (q t ω n) (yEst e) -
                  playerPseudogradient cfg (q t ω n) (aggregatedLoad (q t ω))‖ := by
              simpa using norm_add_le (playerPseudogradient cfg (q t ω n) (aggregatedLoad (q t ω)))
                (playerPseudogradient cfg (q t ω n) (yEst e) -
                  playerPseudogradient cfg (q t ω n) (aggregatedLoad (q t ω)))
          _ ≤ B₀ + Lagg * (N : ℝ) * Real.sqrt (E t ω) := by
              have hge := hgrad_err n e
              rw [gamePseudogradient_apply] at hge
              exact add_le_add (hgrad0 (q t ω) hqt_mem n) hge
      have hgrad_sq : ∀ (n : Fin N) (e : GossipEdge G),
          ‖playerPseudogradient cfg (q t ω n) (yEst e)‖ ^ 2 ≤ Csq * (1 + E t ω) := by
        intro n e
        have hsq1 :
            ‖playerPseudogradient cfg (q t ω n) (yEst e)‖ ^ 2 ≤
            (B₀ + Lagg * (N : ℝ) * Real.sqrt (E t ω)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hgrad_norm n e) 2
        have hsq2 : 0 ≤ (B₀ - Lagg * (N : ℝ) * Real.sqrt (E t ω)) ^ 2 := sq_nonneg _
        have hrsq : (Real.sqrt (E t ω)) ^ 2 = E t ω := Real.sq_sqrt hE_nonneg
        dsimp only [Csq]
        nlinarith [show (Lagg * (N : ℝ) * Real.sqrt (E t ω)) ^ 2 =
          Lagg ^ 2 * (N : ℝ) ^ 2 * (Real.sqrt (E t ω)) ^ 2 by ring,
          show 0 ≤ Lagg ^ 2 * (N : ℝ) ^ 2 by positivity]
      have hvi : μ * V t ω ≤ inner ℝ (gamePseudogradient cfg (q t ω)) (q t ω - qStar) := by
        have hs := (GameTheory.isStronglyMonotoneOperatorOn_iff.mp hstrong) (q t ω) hqt_mem
          qStar hqStar.mem
        have hv := hqStar.inner_nonneg hqt_mem
        rw [inner_sub_left] at hs
        change μ * ‖q t ω - qStar‖ ^ 2 ≤ _ at hs
        have hV_norm : V t ω = ‖q t ω - qStar‖ ^ 2 := by
          simp only [V, PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin N ↦ Profile H), PiLp.sub_apply]
        rw [hV_norm]
        linarith
      have hsum_w := sum_gossipEdgeWeight_eq_one hN hconn
      let T1 : ℝ := ∑ e : GossipEdge G, gossipEdgeWeight G e *
        ∑ n : Fin N, if n = e.1.1 ∨ n = e.1.2 then
          - 2 * αTilde t ω n *
            inner ℝ (playerPseudogradient cfg (q t ω n) (yEst e)) (q t ω n - qStar n)
        else 0
      let T2 : ℝ := ∑ e : GossipEdge G, gossipEdgeWeight G e *
        ∑ n : Fin N, if n = e.1.1 ∨ n = e.1.2 then
          (αTilde t ω n) ^ 2 * ‖playerPseudogradient cfg (q t ω n) (yEst e)‖ ^ 2
        else 0
      have hT2_le : T2 ≤ Csq * stepSq t ω * (1 + E t ω) := by
        dsimp only [T2]
        calc (∑ e : GossipEdge G, gossipEdgeWeight G e *
              ∑ n : Fin N, if n = e.1.1 ∨ n = e.1.2 then
                (αTilde t ω n) ^ 2 * ‖playerPseudogradient cfg (q t ω n) (yEst e)‖ ^ 2
              else 0)
            ≤ ∑ e : GossipEdge G, gossipEdgeWeight G e *
                ∑ n : Fin N, if n = e.1.1 ∨ n = e.1.2 then
                  (αTilde t ω n) ^ 2 * (Csq * (1 + E t ω))
                else 0 := by
              refine Finset.sum_le_sum fun e _ ↦
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_)
                  (pos_gossipEdgeWeight hN hconn e).le
              split_ifs
              · exact mul_le_mul_of_nonneg_left (hgrad_sq n e) (sq_nonneg _)
              · exact le_rfl
          _ = Csq * stepSq t ω * (1 + E t ω) := by
              simp only [stepSq, gossipVertexProb_def, Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              refine Finset.sum_congr rfl fun e _ ↦ ?_
              split_ifs <;> ring
      have hT1_le : T1 ≤
          - (2 * μ / ((t : ℝ) + 1)) * V t ω +
            Ccons * (1 / ((t : ℝ) + 1) ^ 2 + E t ω) +
            Cstep * stepErr t ω * (1 + E t ω) := by
        let inner_term : Fin N → GossipEdge G → ℝ := fun n e ↦
          inner ℝ (playerPseudogradient cfg (q t ω n) (yEst e)) (q t ω n - qStar n)
        have hT1_swap : T1 =
            ∑ n : Fin N, (- 2 * αTilde t ω n) *
              ∑ e : GossipEdge G, gossipEdgeWeight G e *
                if n = e.1.1 ∨ n = e.1.2 then inner_term n e else 0 := by
          dsimp only [T1, inner_term]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          split_ifs <;> ring
        have hT1_split : T1 =
            (∑ n : Fin N, (- 2 / (gossipVertexProb G n * ((t : ℝ) + 1))) *
              ∑ e : GossipEdge G, gossipEdgeWeight G e *
                if n = e.1.1 ∨ n = e.1.2 then inner_term n e else 0) +
            (∑ n : Fin N, (- 2 * (αTilde t ω n - 1 / (gossipVertexProb G n * ((t : ℝ) + 1)))) *
              ∑ e : GossipEdge G, gossipEdgeWeight G e *
                if n = e.1.1 ∨ n = e.1.2 then inner_term n e else 0) := by
          rw [hT1_swap, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          ring
        let S_main : ℝ := ∑ n : Fin N, (- 2 / (gossipVertexProb G n * ((t : ℝ) + 1))) *
          ∑ e : GossipEdge G, gossipEdgeWeight G e *
            if n = e.1.1 ∨ n = e.1.2 then inner_term n e else 0
        let S_err : ℝ := ∑ n : Fin N,
          (- 2 * (αTilde t ω n - 1 / (gossipVertexProb G n * ((t : ℝ) + 1)))) *
            ∑ e : GossipEdge G, gossipEdgeWeight G e *
              if n = e.1.1 ∨ n = e.1.2 then inner_term n e else 0
        have hS_main_le : S_main ≤
            - (2 * μ / ((t : ℝ) + 1)) * V t ω + Ccons * (1 / ((t : ℝ) + 1) ^ 2 + E t ω) := by
          have hdecomp_n : ∀ n : Fin N,
              (- 2 / (gossipVertexProb G n * ((t : ℝ) + 1))) *
                (∑ e : GossipEdge G, gossipEdgeWeight G e *
                  if n = e.1.1 ∨ n = e.1.2 then inner_term n e else 0) =
              - (2 / ((t : ℝ) + 1)) *
                  inner ℝ (gamePseudogradient cfg (q t ω) n) (q t ω n - qStar n) +
                (- 2 / (gossipVertexProb G n * ((t : ℝ) + 1))) *
                  ∑ e : GossipEdge G, gossipEdgeWeight G e *
                    if n = e.1.1 ∨ n = e.1.2 then
                      inner ℝ (playerPseudogradient cfg (q t ω n) (yEst e) -
                        gamePseudogradient cfg (q t ω) n) (q t ω n - qStar n)
                    else 0 := by
            intro n
            have hp_ne : gossipVertexProb G n ≠ 0 := (pos_gossipVertexProb hN hconn n).ne'
            have hlin : ∀ e : GossipEdge G,
                inner_term n e =
                  inner ℝ (gamePseudogradient cfg (q t ω) n) (q t ω n - qStar n) +
                  inner ℝ (playerPseudogradient cfg (q t ω n) (yEst e) -
                    gamePseudogradient cfg (q t ω) n) (q t ω n - qStar n) := by
              intro e
              dsimp only [inner_term]
              rw [← inner_add_left, add_sub_cancel]
            have hsum_e :
                (∑ e : GossipEdge G, gossipEdgeWeight G e *
                  if n = e.1.1 ∨ n = e.1.2 then inner_term n e else 0) =
                gossipVertexProb G n *
                  inner ℝ (gamePseudogradient cfg (q t ω) n) (q t ω n - qStar n) +
                ∑ e : GossipEdge G, gossipEdgeWeight G e *
                  if n = e.1.1 ∨ n = e.1.2 then
                    inner ℝ (playerPseudogradient cfg (q t ω n) (yEst e) -
                      gamePseudogradient cfg (q t ω) n) (q t ω n - qStar n)
                  else 0 := by
              have hterm_e : ∀ e : GossipEdge G,
                  gossipEdgeWeight G e *
                    (if n = e.1.1 ∨ n = e.1.2 then inner_term n e else 0) =
                  (if n = e.1.1 ∨ n = e.1.2 then gossipEdgeWeight G e else 0) *
                    inner ℝ (gamePseudogradient cfg (q t ω) n) (q t ω n - qStar n) +
                  gossipEdgeWeight G e *
                    (if n = e.1.1 ∨ n = e.1.2 then
                      inner ℝ (playerPseudogradient cfg (q t ω n) (yEst e) -
                        gamePseudogradient cfg (q t ω) n) (q t ω n - qStar n)
                    else 0) := by
                intro e
                rw [hlin e]
                split_ifs <;> ring
              simp_rw [hterm_e, Finset.sum_add_distrib, ← Finset.sum_mul, ← gossipVertexProb_def]
            rw [hsum_e]
            field_simp [hp_ne]
            ring
          have hcons_term : ∀ n : Fin N,
              (- 2 / (gossipVertexProb G n * ((t : ℝ) + 1))) *
                (∑ e : GossipEdge G, gossipEdgeWeight G e *
                  if n = e.1.1 ∨ n = e.1.2 then
                    inner ℝ (playerPseudogradient cfg (q t ω n) (yEst e) -
                      gamePseudogradient cfg (q t ω) n) (q t ω n - qStar n)
                  else 0) ≤
              2 * Lagg * (N : ℝ) * D * (1 / ((t : ℝ) + 1)) * Real.sqrt (E t ω) := by
            intro n
            have hp_pos := pos_gossipVertexProb hN hconn n
            have hbound_e :
                |∑ e : GossipEdge G, gossipEdgeWeight G e *
                  if n = e.1.1 ∨ n = e.1.2 then
                    inner ℝ (playerPseudogradient cfg (q t ω n) (yEst e) -
                      gamePseudogradient cfg (q t ω) n) (q t ω n - qStar n)
                  else 0| ≤
                gossipVertexProb G n * (Lagg * (N : ℝ) * Real.sqrt (E t ω) * D) := by
              calc |∑ e : GossipEdge G, gossipEdgeWeight G e *
                    if n = e.1.1 ∨ n = e.1.2 then
                      inner ℝ (playerPseudogradient cfg (q t ω n) (yEst e) -
                        gamePseudogradient cfg (q t ω) n) (q t ω n - qStar n)
                    else 0|
                  ≤ ∑ e : GossipEdge G, |gossipEdgeWeight G e *
                      if n = e.1.1 ∨ n = e.1.2 then
                        inner ℝ (playerPseudogradient cfg (q t ω n) (yEst e) -
                          gamePseudogradient cfg (q t ω) n) (q t ω n - qStar n)
                      else 0| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ e : GossipEdge G,
                      (if n = e.1.1 ∨ n = e.1.2 then gossipEdgeWeight G e else 0) *
                        (Lagg * (N : ℝ) * Real.sqrt (E t ω) * D) := by
                    refine Finset.sum_le_sum fun e _ ↦ ?_
                    have hw_nn := (pos_gossipEdgeWeight hN hconn e).le
                    split_ifs
                    · rw [abs_mul, abs_of_nonneg hw_nn]
                      refine mul_le_mul_of_nonneg_left ?_ hw_nn
                      exact (abs_real_inner_le_norm _ _).trans
                        (mul_le_mul (hgrad_err n e) (hq_coord_le n) (norm_nonneg _)
                          (by positivity))
                    · simp
                _ = gossipVertexProb G n * (Lagg * (N : ℝ) * Real.sqrt (E t ω) * D) := by
                    rw [← Finset.sum_mul, ← gossipVertexProb_def]
            have hneg_le :
                (- 2 / (gossipVertexProb G n * ((t : ℝ) + 1))) *
                  (∑ e : GossipEdge G, gossipEdgeWeight G e *
                    if n = e.1.1 ∨ n = e.1.2 then
                      inner ℝ (playerPseudogradient cfg (q t ω n) (yEst e) -
                        gamePseudogradient cfg (q t ω) n) (q t ω n - qStar n)
                    else 0) ≤
                (2 / (gossipVertexProb G n * ((t : ℝ) + 1))) *
                  (gossipVertexProb G n * (Lagg * (N : ℝ) * Real.sqrt (E t ω) * D)) := by
              have hfac_nn : 0 ≤ 2 / (gossipVertexProb G n * ((t : ℝ) + 1)) := by positivity
              have h1 := neg_le_abs
                (∑ e : GossipEdge G, gossipEdgeWeight G e *
                  if n = e.1.1 ∨ n = e.1.2 then
                    inner ℝ (playerPseudogradient cfg (q t ω n) (yEst e) -
                      gamePseudogradient cfg (q t ω) n) (q t ω n - qStar n)
                  else 0)
              have h2 := mul_le_mul_of_nonneg_left (h1.trans hbound_e) hfac_nn
              linarith [show (- 2 / (gossipVertexProb G n * ((t : ℝ) + 1))) *
                  (∑ e : GossipEdge G, gossipEdgeWeight G e *
                    if n = e.1.1 ∨ n = e.1.2 then
                      inner ℝ (playerPseudogradient cfg (q t ω n) (yEst e) -
                        gamePseudogradient cfg (q t ω) n) (q t ω n - qStar n)
                    else 0) =
                (2 / (gossipVertexProb G n * ((t : ℝ) + 1))) *
                  -(∑ e : GossipEdge G, gossipEdgeWeight G e *
                    if n = e.1.1 ∨ n = e.1.2 then
                      inner ℝ (playerPseudogradient cfg (q t ω n) (yEst e) -
                        gamePseudogradient cfg (q t ω) n) (q t ω n - qStar n)
                    else 0) by ring]
            refine hneg_le.trans_eq ?_
            field_simp [hp_pos.ne']
          have hsum_inner :
              ∑ n : Fin N, inner ℝ (gamePseudogradient cfg (q t ω) n) (q t ω n - qStar n) =
                inner ℝ (gamePseudogradient cfg (q t ω)) (q t ω - qStar) := by
            rw [PiLp.inner_apply]
            rfl
          have hamgm :
              (N : ℝ) * (2 * Lagg * (N : ℝ) * D * (1 / ((t : ℝ) + 1)) * Real.sqrt (E t ω)) ≤
                Ccons * (1 / ((t : ℝ) + 1) ^ 2 + E t ω) := by
            have hsq : 0 ≤ (1 / ((t : ℝ) + 1) - Real.sqrt (E t ω)) ^ 2 := sq_nonneg _
            have hrsq : (Real.sqrt (E t ω)) ^ 2 = E t ω := Real.sq_sqrt hE_nonneg
            have hdivsq : (1 / ((t : ℝ) + 1)) ^ 2 = 1 / ((t : ℝ) + 1) ^ 2 := one_div_pow _ 2
            dsimp only [Ccons]
            nlinarith [show 0 ≤ Lagg * (N : ℝ) ^ 2 * D by positivity]
          calc S_main
              = ∑ n : Fin N,
                  (- (2 / ((t : ℝ) + 1)) *
                    inner ℝ (gamePseudogradient cfg (q t ω) n) (q t ω n - qStar n) +
                  (- 2 / (gossipVertexProb G n * ((t : ℝ) + 1))) *
                    ∑ e : GossipEdge G, gossipEdgeWeight G e *
                      if n = e.1.1 ∨ n = e.1.2 then
                        inner ℝ (playerPseudogradient cfg (q t ω n) (yEst e) -
                          gamePseudogradient cfg (q t ω) n) (q t ω n - qStar n)
                      else 0) := Finset.sum_congr rfl fun n _ ↦ hdecomp_n n
            _ ≤ ∑ n : Fin N,
                  (- (2 / ((t : ℝ) + 1)) *
                    inner ℝ (gamePseudogradient cfg (q t ω) n) (q t ω n - qStar n) +
                  2 * Lagg * (N : ℝ) * D * (1 / ((t : ℝ) + 1)) * Real.sqrt (E t ω)) :=
                Finset.sum_le_sum fun n _ ↦ add_le_add_right (hcons_term n) _
            _ = - (2 / ((t : ℝ) + 1)) *
                  inner ℝ (gamePseudogradient cfg (q t ω)) (q t ω - qStar) +
                (N : ℝ) * (2 * Lagg * (N : ℝ) * D * (1 / ((t : ℝ) + 1)) * Real.sqrt (E t ω)) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_inner, Finset.sum_const,
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ ≤ - (2 * μ / ((t : ℝ) + 1)) * V t ω +
                  Ccons * (1 / ((t : ℝ) + 1) ^ 2 + E t ω) := by
                have hvi_mul : (2 / ((t : ℝ) + 1)) * (μ * V t ω) ≤
                    (2 / ((t : ℝ) + 1)) *
                      inner ℝ (gamePseudogradient cfg (q t ω)) (q t ω - qStar) :=
                  mul_le_mul_of_nonneg_left hvi (by positivity)
                have heq : (2 / ((t : ℝ) + 1)) * (μ * V t ω) =
                    (2 * μ / ((t : ℝ) + 1)) * V t ω := by ring
                linarith
        have hS_err_le : S_err ≤ Cstep * stepErr t ω * (1 + E t ω) := by
          dsimp only [S_err, stepErr, Cstep]
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_le_sum fun n _ ↦ ?_
          have hinner_abs :
              |∑ e : GossipEdge G, gossipEdgeWeight G e *
                if n = e.1.1 ∨ n = e.1.2 then inner_term n e else 0| ≤
              D * (B₀ + Lagg * (N : ℝ)) * (1 + E t ω) := by
            have h1 :
                |∑ e : GossipEdge G, gossipEdgeWeight G e *
                  if n = e.1.1 ∨ n = e.1.2 then inner_term n e else 0| ≤
                ∑ e : GossipEdge G, gossipEdgeWeight G e *
                  ((B₀ + Lagg * (N : ℝ) * Real.sqrt (E t ω)) * D) := by
              calc |∑ e : GossipEdge G, gossipEdgeWeight G e *
                    if n = e.1.1 ∨ n = e.1.2 then inner_term n e else 0|
                  ≤ ∑ e : GossipEdge G, |gossipEdgeWeight G e *
                      if n = e.1.1 ∨ n = e.1.2 then inner_term n e else 0| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ e : GossipEdge G, gossipEdgeWeight G e *
                      ((B₀ + Lagg * (N : ℝ) * Real.sqrt (E t ω)) * D) := by
                    refine Finset.sum_le_sum fun e _ ↦ ?_
                    have hw_nn := (pos_gossipEdgeWeight hN hconn e).le
                    rw [abs_mul, abs_of_nonneg hw_nn]
                    refine mul_le_mul_of_nonneg_left ?_ hw_nn
                    split_ifs
                    · exact (abs_real_inner_le_norm _ _).trans
                        (mul_le_mul (hgrad_norm n e) (hq_coord_le n) (norm_nonneg _)
                          (by positivity))
                    · simp only [abs_zero]
                      positivity
            rw [← Finset.sum_mul, hsum_w, one_mul] at h1
            have hsqrt_le : Real.sqrt (E t ω) ≤ 1 + E t ω := by
              have hsq : 0 ≤ (Real.sqrt (E t ω) - 1) ^ 2 := sq_nonneg _
              have hrsq : (Real.sqrt (E t ω)) ^ 2 = E t ω := Real.sq_sqrt hE_nonneg
              nlinarith
            have h2 : (B₀ + Lagg * (N : ℝ) * Real.sqrt (E t ω)) * D ≤
                D * (B₀ + Lagg * (N : ℝ)) * (1 + E t ω) := by
              have hLN_nn : 0 ≤ Lagg * (N : ℝ) := by positivity
              have hB₀_le : B₀ ≤ B₀ * (1 + E t ω) := by nlinarith
              have hLN_le : Lagg * (N : ℝ) * Real.sqrt (E t ω) ≤
                  Lagg * (N : ℝ) * (1 + E t ω) :=
                mul_le_mul_of_nonneg_left hsqrt_le hLN_nn
              nlinarith
            exact h1.trans h2
          calc (- 2 * (αTilde t ω n - 1 / (gossipVertexProb G n * ((t : ℝ) + 1)))) *
                (∑ e : GossipEdge G, gossipEdgeWeight G e *
                  if n = e.1.1 ∨ n = e.1.2 then inner_term n e else 0)
              ≤ |(- 2 * (αTilde t ω n - 1 / (gossipVertexProb G n * ((t : ℝ) + 1)))) *
                  (∑ e : GossipEdge G, gossipEdgeWeight G e *
                    if n = e.1.1 ∨ n = e.1.2 then inner_term n e else 0)| := le_abs_self _
            _ = 2 * |αTilde t ω n - 1 / (gossipVertexProb G n * ((t : ℝ) + 1))| *
                  |∑ e : GossipEdge G, gossipEdgeWeight G e *
                    if n = e.1.1 ∨ n = e.1.2 then inner_term n e else 0| := by
                rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            _ ≤ 2 * |αTilde t ω n - 1 / (gossipVertexProb G n * ((t : ℝ) + 1))| *
                  (D * (B₀ + Lagg * (N : ℝ)) * (1 + E t ω)) :=
                mul_le_mul_of_nonneg_left hinner_abs (by positivity)
            _ = 2 * D * (B₀ + Lagg * (N : ℝ)) *
                  |αTilde t ω n - 1 / (gossipVertexProb G n * ((t : ℝ) + 1))| * (1 + E t ω) := by
                ring
        rw [hT1_split]
        linarith
      calc ∑ e : GossipEdge G, gossipEdgeWeight G e * Φ ω e
          ≤ ∑ e : GossipEdge G, gossipEdgeWeight G e *
              (V t ω +
                (∑ n : Fin N, if n = e.1.1 ∨ n = e.1.2 then
                  - 2 * αTilde t ω n *
                    inner ℝ (playerPseudogradient cfg (q t ω n) (yEst e)) (q t ω n - qStar n)
                else 0) +
                (∑ n : Fin N, if n = e.1.1 ∨ n = e.1.2 then
                  (αTilde t ω n) ^ 2 * ‖playerPseudogradient cfg (q t ω n) (yEst e)‖ ^ 2
                else 0)) := by
            refine Finset.sum_le_sum fun e _ ↦ ?_
            refine mul_le_mul_of_nonneg_left ?_ (pos_gossipEdgeWeight hN hconn e).le
            have hsplit_n :
                (∑ n : Fin N, if n = e.1.1 ∨ n = e.1.2 then
                  (- 2 * αTilde t ω n *
                      inner ℝ (playerPseudogradient cfg (q t ω n) (yEst e)) (q t ω n - qStar n) +
                    (αTilde t ω n) ^ 2 * ‖playerPseudogradient cfg (q t ω n) (yEst e)‖ ^ 2)
                else 0) =
                (∑ n : Fin N, if n = e.1.1 ∨ n = e.1.2 then
                  - 2 * αTilde t ω n *
                    inner ℝ (playerPseudogradient cfg (q t ω n) (yEst e)) (q t ω n - qStar n)
                else 0) +
                (∑ n : Fin N, if n = e.1.1 ∨ n = e.1.2 then
                  (αTilde t ω n) ^ 2 * ‖playerPseudogradient cfg (q t ω n) (yEst e)‖ ^ 2
                else 0) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun n _ ↦ ?_
              split_ifs <;> ring
            linarith [hedge_expand e]
        _ = (∑ e : GossipEdge G, gossipEdgeWeight G e) * V t ω + T1 + T2 := by
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, T1, T2]
        _ = V t ω + T1 + T2 := by rw [hsum_w, one_mul]
        _ ≤ V t ω - (2 * μ / ((t : ℝ) + 1)) * V t ω + ξ t ω := by dsimp only [ξ]; linarith
  have hE_ae : ∀ᵐ ω ∂(gossipMeasure G hN hconn), Summable (fun t : ℕ ↦ E t ω) :=
    ae_summable_gossip_consensus_sq cfg hN hconn hne hcomp hconv hq0 hLagg hgrad0 hlip
  have hrate_ae : ∀ᵐ ω ∂(gossipMeasure G hN hconn),
      Summable (fun t ↦ stepErr t ω) ∧ Summable (fun t ↦ stepSq t ω) := by
    filter_upwards [ae_all_iff.mpr fun n : Fin N ↦ ae_summable_updateCount_rate hN hconn n] with
      ω hω
    exact ⟨summable_finsetSum Finset.univ fun n _ ↦ (hω n).1,
      summable_finsetSum Finset.univ fun n _ ↦ (hω n).2.mul_left _⟩
  have hξ_ae : ∀ᵐ ω ∂(gossipMeasure G hN hconn), Summable (fun t : ℕ ↦ ξ t ω) := by
    filter_upwards [hE_ae, hrate_ae] with ω hEω hrateω
    exact summable_gossip_noise (by dsimp [Cstep]; positivity) (by dsimp [Csq]; positivity)
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (fun _ ↦ Finset.sum_nonneg fun n _ ↦
        mul_nonneg (pos_gossipVertexProb hN hconn n).le (sq_nonneg _))
      hEω hrateω.1 hrateω.2
  filter_upwards [ae_tendsto_zero_of_almostSupermartingale_harmonic hμ hasm hξ_ae] with
    ω hv_lim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_lim := hv_lim.sqrt
  rw [Real.sqrt_zero] at hnorm_lim
  refine hnorm_lim.congr fun t ↦ ?_
  have hV_norm : V t ω = ‖q t ω - qStar‖ ^ 2 := by
    simp only [V, PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin N ↦ Profile H), PiLp.sub_apply]
  rw [hV_norm, Real.sqrt_sq (norm_nonneg _)]

/-- Almost-sure convergence of `Algorithm 3` (`Proposition 4`) under `2 ≤ N` and `b_h < 3 + 4 /
(N - 1)` on connected
graphs. -/
theorem ae_tendsto_asyncGossipIter_of_priceExpB (cfg : DsmConfig N H)
    (hN : 2 ≤ N) (hb : ∀ h, cfg.priceExpB h < 3 + 4 / ((N : ℝ) - 1))
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] (hconn : G.Connected)
    {q0 : JointProfile N H} (hq0 : q0 ∈ jointFeasibleSet cfg) :
    ∃! qStar, IsDsmNashEquilibrium cfg qStar ∧
      ∀ᵐ ω ∂(gossipMeasure G hN hconn),
        Filter.Tendsto
          (fun t ↦ (asyncGossipIter cfg G (individualFeasibleSet_nonempty cfg)
            (fun n ↦ (individualFeasibleSet_isClosed cfg n).isComplete)
            (individualFeasibleSet_convex cfg) q0 ω t).1)
          Filter.atTop (𝓝 qStar) := by
  obtain ⟨qStar, hqStar_ne, huniq⟩ := existsUnique_isDsmNashEquilibrium cfg hN hb
  obtain ⟨μ, hμ, hstrong⟩ := exists_strongMonotoneConst_gamePseudogradient cfg hN hb
  obtain ⟨Lagg, hLagg, hlip⟩ := exists_lipschitzConst_playerPseudogradient_agg cfg
  exact ⟨qStar, ⟨hqStar_ne, ae_tendsto_asyncGossipIter_of_stronglyMonotone cfg
    (individualFeasibleSet_nonempty cfg) (fun n ↦ (individualFeasibleSet_isClosed cfg n).isComplete)
    (individualFeasibleSet_convex cfg) hN hconn hq0
    ((isDsmNashEquilibrium_iff_isVariationalInequalitySol cfg qStar).mp hqStar_ne)
    hμ hstrong hLagg.le hlip⟩, fun _ hq' ↦ huniq _ hq'.1⟩

end GossipProposition4
end
end Papers.arxiv_1306_3383
