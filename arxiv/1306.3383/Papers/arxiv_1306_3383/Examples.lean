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
public import Papers.arxiv_1306_3383.ProximalAlgorithm
public import Papers.arxiv_1306_3383.SynchronousConsensus
public import Papers.arxiv_1306_3383.AsynchronousGossip
public import Papers.arxiv_1306_3383.GossipConvergence

import Mathlib.Analysis.Convex.Jensen

/-!
# Residential DSM Instantiation, Joint Non-Vacuity, and Billing Comparisons

This module formalizes the Section VII (`numerical_result.tex`)
residential demand side management configuration, joint non-vacuity witnesses for Propositions
1–4, and analytical comparisons of peak-to-average ratio, centralized social welfare optimization,
and instantaneous versus total load billing:

1. **Global Lipschitz continuity for affine spot pricing (`b_h = 1`)**:
   `lipschitz_playerPseudogradient_of_priceExpB_eq_one` establishes global Lipschitz continuity of
   `playerPseudogradient cfg qn` in the aggregate profile argument when `∀ h, cfg.priceExpB h = 1`.
2. **Section VII residential setup (`N = 50`, `H = 24`) and joint non-vacuity**:
   - `residentialPriceCoeffA`: three-tier time-of-use price coefficients `0.003` (off-peak,
     12 AM–7 AM), `0.004` (mid-peak, 7 AM–4 PM and 10 PM–12 AM), and `0.005` (on-peak, 4 PM–10 PM).
   - `residentialDsmConfig` (`b_h = 1.2`) and `residentialLinearDsmConfig` (`b_h = 1`), feasible
     initial schedule `residentialInitProfile`, and connected 50-consumer cycle communication
     graph `residentialCycleGraph`.
   - `residential_nash_and_proximal_converge` and `residential_all_propositions_joint_witness`:
     joint verification that Propositions 1–4 hold simultaneously on non-degenerate 50-consumer,
     24-slot residential DSM instances.
3. **Grid metrics and billing fairness (`numerical_result.tex` eq. `(17)`–`(18)`, Fig. 4–6)**:
   - `one_le_peakToAverageRatio` and `peakToAverageRatio_eq_one_of_flat`: sharp lower bound
     $\mathrm{PAR}(\mathbf{q}) \ge 1$ with equality on flat demand profiles.
   - `socialWelfareCost_flat_le_of_uniform_price`: convexity proof via Jensen's inequality that
     load flattening minimizes total system energy cost under uniform polynomial pricing.
   - `exists_instantaneousBill_lt_of_totalLoadBill_gt`: two-consumer, two-slot fairness witness
     showing that a consumer with strictly higher daily energy requirement ($E_0 > E_1$, hence
     higher total load bill) can incur a strictly lower instantaneous load bill when shifting
     consumption from peak to off-peak hours.

## Main declarations

- `Papers.arxiv_1306_3383.lipschitz_playerPseudogradient_of_priceExpB_eq_one`:
  global aggregate-load Lipschitz bound for affine spot prices.
- `Papers.arxiv_1306_3383.residentialDsmConfig`,
  `Papers.arxiv_1306_3383.residentialLinearDsmConfig`,
  `Papers.arxiv_1306_3383.residentialCycleGraph`,
  `Papers.arxiv_1306_3383.residential_all_propositions_joint_witness`:
  Section VII residential DSM configurations and joint non-vacuity witness for Propositions 1–4.
- `Papers.arxiv_1306_3383.one_le_peakToAverageRatio`,
  `Papers.arxiv_1306_3383.peakToAverageRatio_eq_one_of_flat`,
  `Papers.arxiv_1306_3383.socialWelfareCost_flat_le_of_uniform_price`,
  `Papers.arxiv_1306_3383.exists_instantaneousBill_lt_of_totalLoadBill_gt`:
  PAR minimization, social welfare convexity bound, and instantaneous-vs-total billing fairness.

## Source correspondence

Anchored to `numerical_result.tex`:

- `numerical_result.tex:5-16`: `residentialPriceCoeffA`, `residentialDsmConfig`,
  `residentialLinearDsmConfig`, `residentialCycleGraph`, `residentialInitProfile`.
- `numerical_result.tex:34-41`, eq. `(17)`: `one_le_peakToAverageRatio`,
  `peakToAverageRatio_eq_one_of_flat`.
- `numerical_result.tex:42`: `exists_instantaneousBill_lt_of_totalLoadBill_gt`.
- `numerical_result.tex:44-51`, eq. `(18)` (`eq:centralized_opt`):
  `socialWelfareCost_flat_le_of_uniform_price`.

See `Papers/arxiv_1306_3383/README.md#formalization-notes` regarding Appendix D (`appendix_D.tex`,
line 4; `b_h > 1` global Lipschitz continuity in the aggregate load argument), witnessed by
`not_globally_lipschitz_playerPseudogradient_of_one_lt_priceExpB` and
`not_globally_lipschitz_residentialDsmConfig`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace Papers.arxiv_1306_3383

noncomputable section

section AffinePriceLipschitz

variable {N H : ℕ}

/-- When every slot uses an affine spot price (`b_h = 1`), `playerPseudogradient cfg qn` is
globally Lipschitz in the aggregate load argument `y : Profile H` with constant
`∑ h, cfg.priceCoeffA h`. -/
theorem lipschitz_playerPseudogradient_of_priceExpB_eq_one (cfg : DsmConfig N H)
    (hb1 : ∀ h, cfg.priceExpB h = 1) (qn y₁ y₂ : Profile H) :
    ‖playerPseudogradient cfg qn y₁ - playerPseudogradient cfg qn y₂‖ ≤
      (∑ h, cfg.priceCoeffA h) * ‖y₁ - y₂‖ := by
  have hsq : ‖playerPseudogradient cfg qn y₁ - playerPseudogradient cfg qn y₂‖ ^ 2 ≤
      ((∑ h, cfg.priceCoeffA h) * ‖y₁ - y₂‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow]
    have hsum_sq : ∑ h : Fin H, (cfg.priceCoeffA h) ^ 2 ≤ (∑ h : Fin H, cfg.priceCoeffA h) ^ 2 := by
      induction (Finset.univ : Finset (Fin H)) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha, add_sq]
        have ha_nn : 0 ≤ cfg.priceCoeffA a := (cfg.pos_priceCoeffA a).le
        have hs_nn : 0 ≤ ∑ i ∈ s, cfg.priceCoeffA i :=
          Finset.sum_nonneg fun i _ ↦ (cfg.pos_priceCoeffA i).le
        nlinarith
    calc ∑ h : Fin H, ‖(playerPseudogradient cfg qn y₁ - playerPseudogradient cfg qn y₂) h‖ ^ 2
        = ∑ h : Fin H, (cfg.priceCoeffA h * (y₁ h - y₂ h)) ^ 2 := by
            refine Finset.sum_congr rfl fun h _ ↦ ?_
            simp only [PiLp.sub_apply, playerPseudogradient_apply, slotPseudogradient_apply,
              hb1 h, sub_self, Real.rpow_zero, mul_one, Real.norm_eq_abs, sq_abs]
            ring_nf
      _ ≤ ∑ h : Fin H, (cfg.priceCoeffA h) ^ 2 * ‖y₁ - y₂‖ ^ 2 := by
            refine Finset.sum_le_sum fun h _ ↦ ?_
            rw [mul_pow]
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            have hcoord : |y₁ h - y₂ h| ≤ ‖y₁ - y₂‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y₁ - y₂) h
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcoord 2
      _ = (∑ h : Fin H, (cfg.priceCoeffA h) ^ 2) * ‖y₁ - y₂‖ ^ 2 := by rw [← Finset.sum_mul]
      _ ≤ (∑ h : Fin H, cfg.priceCoeffA h) ^ 2 * ‖y₁ - y₂‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hsum_sq (sq_nonneg _)
  have hrhs_nn : 0 ≤ (∑ h, cfg.priceCoeffA h) * ‖y₁ - y₂‖ :=
    mul_nonneg (Finset.sum_nonneg fun h _ ↦ (cfg.pos_priceCoeffA h).le) (norm_nonneg _)
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hrhs_nn]
  exact Real.sqrt_le_sqrt hsq

end AffinePriceLipschitz

section ResidentialSetup

/-- Section VII three-tier spot-price coefficients $a_h$ over 24 hourly slots starting at 8 AM:
`0.005` during on-peak hours (4 PM–10 PM, slots `8..13`), `0.003` during off-peak hours
(12 AM–7 AM, slots `16..22`), and `0.004` during mid-peak hours. -/
def residentialPriceCoeffA (h : Fin 24) : ℝ :=
  if 8 ≤ h.val ∧ h.val < 14 then 5 / 1000
  else if 16 ≤ h.val ∧ h.val < 23 then 3 / 1000
  else 4 / 1000

theorem pos_residentialPriceCoeffA (h : Fin 24) : 0 < residentialPriceCoeffA h := by
  unfold residentialPriceCoeffA
  split_ifs <;> norm_num

/-- Section VII residential configuration with `N = 50` consumers, `H = 24` hourly slots,
minimum slot demand `0.25` kWh, maximum slot demand `1.5` kWh, daily energy requirement `18` kWh,
three-tier `residentialPriceCoeffA`, exponent `b_h = 1.2`, and base price `c_h = 0`. -/
def residentialDsmConfig : DsmConfig 50 24 where
  qMin := fun _ _ ↦ 1 / 4
  qMax := fun _ _ ↦ 3 / 2
  totalEnergy := fun _ ↦ 18
  priceCoeffA := residentialPriceCoeffA
  priceExpB := fun _ ↦ 6 / 5
  priceBaseC := fun _ ↦ 0
  nonneg_qMin := fun _ _ ↦ by norm_num
  qMin_le_qMax := fun _ _ ↦ by norm_num
  totalEnergy_mem_Icc := fun _ ↦ by simp; norm_num
  pos_sum_qMin := fun _ ↦ by simp
  pos_priceCoeffA := pos_residentialPriceCoeffA
  one_le_priceExpB := fun _ ↦ by norm_num
  nonneg_priceBaseC := fun _ ↦ le_rfl

/-- Affine-price variant (`b_h = 1`) of `residentialDsmConfig` on the same `N = 50, H = 24`
residential network. -/
def residentialLinearDsmConfig : DsmConfig 50 24 where
  qMin := fun _ _ ↦ 1 / 4
  qMax := fun _ _ ↦ 3 / 2
  totalEnergy := fun _ ↦ 18
  priceCoeffA := residentialPriceCoeffA
  priceExpB := fun _ ↦ 1
  priceBaseC := fun _ ↦ 0
  nonneg_qMin := fun _ _ ↦ by norm_num
  qMin_le_qMax := fun _ _ ↦ by norm_num
  totalEnergy_mem_Icc := fun _ ↦ by simp; norm_num
  pos_sum_qMin := fun _ ↦ by simp
  pos_priceCoeffA := pos_residentialPriceCoeffA
  one_le_priceExpB := fun _ ↦ le_rfl
  nonneg_priceBaseC := fun _ ↦ le_rfl

/-- Feasible initial consumption schedule assigning `18 / 24 = 3 / 4` kWh per hour to each of the
50 residential consumers. -/
def residentialInitProfile : JointProfile 50 24 :=
  WithLp.toLp 2 (fun _ : Fin 50 ↦ WithLp.toLp 2 (fun _ : Fin 24 ↦ (3 / 4 : ℝ)))

theorem residentialInitProfile_mem_residentialDsmConfig :
    residentialInitProfile ∈ jointFeasibleSet residentialDsmConfig := by
  intro n
  rw [mem_individualFeasibleSet_iff]
  refine ⟨?_, fun h ↦ ⟨?_, ?_⟩⟩
  · dsimp only [residentialInitProfile, residentialDsmConfig]; simp; norm_num
  · dsimp only [residentialInitProfile, residentialDsmConfig]; norm_num
  · dsimp only [residentialInitProfile, residentialDsmConfig]; norm_num

theorem residentialInitProfile_mem_residentialLinearDsmConfig :
    residentialInitProfile ∈ jointFeasibleSet residentialLinearDsmConfig := by
  intro n
  rw [mem_individualFeasibleSet_iff]
  refine ⟨?_, fun h ↦ ⟨?_, ?_⟩⟩
  · dsimp only [residentialInitProfile, residentialLinearDsmConfig]; simp; norm_num
  · dsimp only [residentialInitProfile, residentialLinearDsmConfig]; norm_num
  · dsimp only [residentialInitProfile, residentialLinearDsmConfig]; norm_num

/-- Connected undirected cycle communication graph on `Fin 50` for distributed consensus and
asynchronous gossip algorithms. -/
def residentialCycleGraph : SimpleGraph (Fin 50) where
  Adj i j := i ≠ j ∧ (j.val = (i.val + 1) % 50 ∨ i.val = (j.val + 1) % 50)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance : DecidableRel residentialCycleGraph.Adj := fun i j ↦
  inferInstanceAs (Decidable (i ≠ j ∧ (j.val = (i.val + 1) % 50 ∨ i.val = (j.val + 1) % 50)))

theorem residentialCycleGraph_connected : residentialCycleGraph.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨0, by omega⟩, fun v ↦ ?_⟩
  rcases v with ⟨k, hk⟩
  induction k with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ m ih =>
    have hm : m < 50 := by omega
    have hadj : residentialCycleGraph.Adj ⟨m, hm⟩ ⟨m + 1, hk⟩ := by
      refine ⟨by simp [Fin.ext_iff], Or.inl ?_⟩
      simp [Nat.mod_eq_of_lt hk]
    exact (ih hm).trans hadj.reachable

/-- Joint non-vacuity of Propositions 1 and 2 on the exact Section VII `50`-consumer, `24`-slot
residential DSM configuration (`b_h = 1.2`): unique Nash equilibrium existence and convergence of
Algorithm 1 from `residentialInitProfile`. -/
theorem residential_nash_and_proximal_converge :
    ∃! qStar, IsDsmNashEquilibrium residentialDsmConfig qStar ∧
      Tendsto
        (proximalIter residentialDsmConfig (jointFeasibleSet_nonempty residentialDsmConfig)
          (jointFeasibleSet_isComplete residentialDsmConfig)
          (jointFeasibleSet_convex residentialDsmConfig) (1 / 5)
          (fun t ↦ 1 / ((t : ℝ) + 1)) residentialInitProfile)
        atTop (𝓝 qStar) :=
  tendsto_proximalIter_of_priceExpB residentialDsmConfig (by omega)
    (fun _ ↦ by dsimp only [residentialDsmConfig]; norm_num)
    residentialInitProfile_mem_residentialDsmConfig
    (θ := 1 / 5) (γ := fun t ↦ 1 / ((t : ℝ) + 1)) (by norm_num)
    (fun _ ↦ by positivity) ProbabilityTheory.isRobbinsMonroStepSize_one_div_succ

/-- Joint non-vacuity of Propositions 1, 2, 3, and 4 simultaneously on the Section VII
`50`-consumer, `24`-slot three-tier residential network `residentialDsmConfig` (`b_h = 1.2`) and
connected cycle graph `residentialCycleGraph`: there is a unique Nash equilibrium `qStar` to which
Algorithm 1 converges, Algorithm 2 converges under degree-based consensus weights, and Algorithm 3
converges almost surely under `gossipMeasure`. -/
theorem residential_all_propositions_joint_witness :
    ∃! qStar, IsDsmNashEquilibrium residentialDsmConfig qStar ∧
      Tendsto
        (proximalIter residentialDsmConfig
          (jointFeasibleSet_nonempty residentialDsmConfig)
          (jointFeasibleSet_isComplete residentialDsmConfig)
          (jointFeasibleSet_convex residentialDsmConfig) (1 / 5)
          (fun t ↦ 1 / ((t : ℝ) + 1)) residentialInitProfile)
        atTop (𝓝 qStar) ∧
      Tendsto
        (fun t ↦ (syncConsensusIter residentialDsmConfig
          (individualFeasibleSet_nonempty residentialDsmConfig)
          (fun n ↦ (individualFeasibleSet_isClosed residentialDsmConfig n).isComplete)
          (individualFeasibleSet_convex residentialDsmConfig)
          (degreeBasedConsensusWeight residentialCycleGraph (1 / 2))
          (fun t ↦ 1 / ((t : ℝ) + 1)) residentialInitProfile t).1)
        atTop (𝓝 qStar) ∧
      ∀ᵐ ω ∂(gossipMeasure residentialCycleGraph (by omega : 2 ≤ 50)
          residentialCycleGraph_connected),
        Tendsto
          (fun t ↦ (asyncGossipIter residentialDsmConfig residentialCycleGraph
            (individualFeasibleSet_nonempty residentialDsmConfig)
            (fun n ↦ (individualFeasibleSet_isClosed residentialDsmConfig n).isComplete)
            (individualFeasibleSet_convex residentialDsmConfig)
            residentialInitProfile ω t).1)
          atTop (𝓝 qStar) := by
  have hb : ∀ h, residentialDsmConfig.priceExpB h < 3 + 4 / ((50 : ℝ) - 1) :=
    fun _ ↦ by dsimp only [residentialDsmConfig]; norm_num
  have hinit := residentialInitProfile_mem_residentialDsmConfig
  have hrm := ProbabilityTheory.isRobbinsMonroStepSize_one_div_succ
  have hα_pos : ∀ t : ℕ, 0 < 1 / ((t : ℝ) + 1) := fun _ ↦ by positivity
  have hα_anti : Antitone (fun t : ℕ ↦ 1 / ((t : ℝ) + 1)) := by
    intro i j hij
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hW : IsGraphConsensusWeight residentialCycleGraph
      (degreeBasedConsensusWeight residentialCycleGraph (1 / 2)) :=
    isGraphConsensusWeight_degreeBasedConsensusWeight (by omega)
      residentialCycleGraph_connected (by norm_num) (by norm_num)
  obtain ⟨qStar, ⟨hqStar, hp2⟩, huniq⟩ :=
    tendsto_proximalIter_of_priceExpB residentialDsmConfig (by omega) hb hinit
      (θ := 1 / 5) (γ := fun t ↦ 1 / ((t : ℝ) + 1)) (by norm_num) hα_pos hrm
  obtain ⟨qStar2, ⟨hqStar2, hp3⟩, _⟩ :=
    tendsto_syncConsensusIter_of_priceExpB residentialDsmConfig (by omega) hb
      residentialCycleGraph_connected hW hα_pos hα_anti hrm hinit
  obtain ⟨qStar3, ⟨hqStar3, hp4⟩, _⟩ :=
    ae_tendsto_asyncGossipIter_of_priceExpB residentialDsmConfig (by omega) hb
      residentialCycleGraph_connected hinit
  obtain ⟨qU, _, huniqU⟩ :=
    existsUnique_isDsmNashEquilibrium residentialDsmConfig (by omega) hb
  have hq2_eq : qStar2 = qStar := (huniqU qStar2 hqStar2).trans (huniqU qStar hqStar).symm
  have hq3_eq : qStar3 = qStar := (huniqU qStar3 hqStar3).trans (huniqU qStar hqStar).symm
  rw [hq2_eq] at hp3
  rw [hq3_eq] at hp4
  exact ⟨qStar, ⟨hqStar, hp2, hp3, hp4⟩, fun q' ⟨hq', hp2', _, _⟩ ↦ huniq q' ⟨hq', hp2'⟩⟩

/-- Nonlinear quadratic spot-price variant (`b_h = 2 < 3 + 4 / 49`) on the same `50`-consumer,
`24`-slot residential network, witnessing nonlinear Propositions 1, 2, 3, and 4 jointly. -/
def residentialQuadraticDsmConfig : DsmConfig 50 24 where
  qMin := fun _ _ ↦ 1 / 4
  qMax := fun _ _ ↦ 3 / 2
  totalEnergy := fun _ ↦ 18
  priceCoeffA := residentialPriceCoeffA
  priceExpB := fun _ ↦ 2
  priceBaseC := fun _ ↦ 0
  nonneg_qMin := fun _ _ ↦ by norm_num
  qMin_le_qMax := fun _ _ ↦ by norm_num
  totalEnergy_mem_Icc := fun _ ↦ by simp; norm_num
  pos_sum_qMin := fun _ ↦ by simp
  pos_priceCoeffA := pos_residentialPriceCoeffA
  one_le_priceExpB := fun _ ↦ by norm_num
  nonneg_priceBaseC := fun _ ↦ le_rfl

theorem residentialInitProfile_mem_residentialQuadraticDsmConfig :
    residentialInitProfile ∈ jointFeasibleSet residentialQuadraticDsmConfig := by
  intro n
  rw [mem_individualFeasibleSet_iff]
  refine ⟨?_, fun h ↦ ⟨?_, ?_⟩⟩
  · dsimp only [residentialInitProfile, residentialQuadraticDsmConfig]; simp; norm_num
  · dsimp only [residentialInitProfile, residentialQuadraticDsmConfig]; norm_num
  · dsimp only [residentialInitProfile, residentialQuadraticDsmConfig]; norm_num

/-- Joint non-vacuity of Propositions 1, 2, and 3 on the nonlinear quadratic-price residential
network `residentialQuadraticDsmConfig` (`b_h = 2`). -/
theorem residential_quadratic_consensus_converge :
    ∃! qStar, IsDsmNashEquilibrium residentialQuadraticDsmConfig qStar ∧
      Tendsto
        (proximalIter residentialQuadraticDsmConfig
          (jointFeasibleSet_nonempty residentialQuadraticDsmConfig)
          (jointFeasibleSet_isComplete residentialQuadraticDsmConfig)
          (jointFeasibleSet_convex residentialQuadraticDsmConfig) (1 / 5)
          (fun t ↦ 1 / ((t : ℝ) + 1)) residentialInitProfile)
        atTop (𝓝 qStar) ∧
      Tendsto
        (fun t ↦ (syncConsensusIter residentialQuadraticDsmConfig
          (individualFeasibleSet_nonempty residentialQuadraticDsmConfig)
          (fun n ↦ (individualFeasibleSet_isClosed residentialQuadraticDsmConfig n).isComplete)
          (individualFeasibleSet_convex residentialQuadraticDsmConfig)
          (degreeBasedConsensusWeight residentialCycleGraph (1 / 2))
          (fun t ↦ 1 / ((t : ℝ) + 1)) residentialInitProfile t).1)
        atTop (𝓝 qStar) := by
  have hb : ∀ h, residentialQuadraticDsmConfig.priceExpB h < 3 + 4 / ((50 : ℝ) - 1) :=
    fun _ ↦ by dsimp only [residentialQuadraticDsmConfig]; norm_num
  have hinit := residentialInitProfile_mem_residentialQuadraticDsmConfig
  have hrm := ProbabilityTheory.isRobbinsMonroStepSize_one_div_succ
  have hα_pos : ∀ t : ℕ, 0 < 1 / ((t : ℝ) + 1) := fun _ ↦ by positivity
  have hα_anti : Antitone (fun t : ℕ ↦ 1 / ((t : ℝ) + 1)) := by
    intro i j hij
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hW : IsGraphConsensusWeight residentialCycleGraph
      (degreeBasedConsensusWeight residentialCycleGraph (1 / 2)) :=
    isGraphConsensusWeight_degreeBasedConsensusWeight (by omega)
      residentialCycleGraph_connected (by norm_num) (by norm_num)
  obtain ⟨qStar, ⟨hqStar, hp2⟩, huniq⟩ :=
    tendsto_proximalIter_of_priceExpB residentialQuadraticDsmConfig (by omega) hb hinit
      (θ := 1 / 5) (γ := fun t ↦ 1 / ((t : ℝ) + 1)) (by norm_num) hα_pos hrm
  obtain ⟨qStar2, ⟨hqStar2, hp3⟩, _⟩ :=
    tendsto_syncConsensusIter_of_priceExpB residentialQuadraticDsmConfig (by omega) hb
      residentialCycleGraph_connected hW hα_pos hα_anti hrm hinit
  obtain ⟨qU, _, huniqU⟩ :=
    existsUnique_isDsmNashEquilibrium residentialQuadraticDsmConfig (by omega) hb
  have hq2_eq : qStar2 = qStar := (huniqU qStar2 hqStar2).trans (huniqU qStar hqStar).symm
  rw [hq2_eq] at hp3
  exact ⟨qStar, ⟨hqStar, hp2, hp3⟩, fun q' ⟨hq', hp2', _⟩ ↦ huniq q' ⟨hq', hp2'⟩⟩

/-- Counterexample to global Lipschitz continuity in `appendix_D.tex:4`: whenever `1 ≤ N` and any
slot has superlinear price exponent `1 < cfg.priceExpB h`, `playerPseudogradient cfg qn` is NOT
globally Lipschitz in the aggregate load argument on `Profile H`. -/
theorem not_globally_lipschitz_playerPseudogradient_of_one_lt_priceExpB
    {N H : ℕ} (hN : 1 ≤ N) (cfg : DsmConfig N H) (h0 : Fin H) (hb : 1 < cfg.priceExpB h0) :
    ¬ ∃ L ≥ 0, ∀ (n : Fin N) (qn : Profile H), qn ∈ individualFeasibleSet cfg n →
      ∀ y₁ y₂ : Profile H,
        ‖playerPseudogradient cfg qn y₁ - playerPseudogradient cfg qn y₂‖ ≤ L * ‖y₁ - y₂‖ := by
  rintro ⟨L, _, hlip⟩
  obtain ⟨q, hq⟩ := jointFeasibleSet_nonempty cfg
  let n0 : Fin N := ⟨0, by omega⟩
  have hqn : q n0 ∈ individualFeasibleSet cfg n0 := (mem_jointFeasibleSet_iff.mp hq) n0
  have hqn_nn : 0 ≤ q n0 h0 := nonneg_apply_of_mem_individualFeasibleSet hqn h0
  set a := cfg.priceCoeffA h0
  set b := cfg.priceExpB h0
  have ha : 0 < a := cfg.pos_priceCoeffA h0
  have hb_pos : 0 < b := lt_trans zero_lt_one hb
  have hb_sub : 0 < b - 1 := sub_pos.mpr hb
  let R : ℝ := max 1 (((L + 1) / a) ^ (1 / (b - 1)))
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let y₁ : Profile H := WithLp.toLp 2 (fun h ↦ if h = h0 then R else 0)
  let y₂ : Profile H := 0
  have hy₁_norm : ‖y₁ - y₂‖ = R := by
    have hsq : ‖y₁ - y₂‖ ^ 2 = R ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [y₁, y₂, Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (y₁ - y₂)]
  have hdiff_h0 : (playerPseudogradient cfg (q n0) y₁ - playerPseudogradient cfg (q n0) y₂) h0 =
      a * R ^ (b - 1) * (b * q n0 h0 + R) := by
    simp only [PiLp.sub_apply, playerPseudogradient_apply, slotPseudogradient_apply,
      y₁, y₂, ↓reduceIte, PiLp.zero_apply]
    have h0pow : (0 : ℝ) ^ (b - 1) = 0 := Real.zero_rpow hb_sub.ne'
    rw [h0pow]
    ring
  have hbound := hlip n0 (q n0) hqn y₁ y₂
  rw [hy₁_norm] at hbound
  have hcoord_le : a * R ^ (b - 1) * (b * q n0 h0 + R) ≤ L * R := by
    have h1 : |(playerPseudogradient cfg (q n0) y₁ - playerPseudogradient cfg (q n0) y₂) h0| ≤
        ‖playerPseudogradient cfg (q n0) y₁ - playerPseudogradient cfg (q n0) y₂‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le
        (playerPseudogradient cfg (q n0) y₁ - playerPseudogradient cfg (q n0) y₂) h0
    rw [hdiff_h0, abs_of_pos (by positivity)] at h1
    exact h1.trans hbound
  have hR_ge : ((L + 1) / a) ^ (1 / (b - 1)) ≤ R := le_max_right _ _
  have hpow_ge : (L + 1) / a ≤ R ^ (b - 1) := by
    have h1 := Real.rpow_le_rpow (by positivity) hR_ge hb_sub.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hb_sub.ne', Real.rpow_one] at h1
    exact h1
  have haR_ge : L + 1 ≤ a * R ^ (b - 1) := by
    rwa [div_le_iff₀ ha, mul_comm] at hpow_ge
  have hlin_ge : R ≤ b * q n0 h0 + R := le_add_of_nonneg_left (mul_nonneg hb_pos.le hqn_nn)
  have hprod_ge : (L + 1) * R ≤ a * R ^ (b - 1) * (b * q n0 h0 + R) :=
    mul_le_mul haR_ge hlin_ge hR_pos.le (by positivity)
  nlinarith

/-- Specialization of `not_globally_lipschitz_playerPseudogradient_of_one_lt_priceExpB` to the
paper's Section VII residential DSM configuration (`b_h = 1.2`). -/
theorem not_globally_lipschitz_residentialDsmConfig :
    ¬ ∃ L ≥ 0, ∀ (n : Fin 50) (qn : Profile 24),
      qn ∈ individualFeasibleSet residentialDsmConfig n →
      ∀ y₁ y₂ : Profile 24,
        ‖playerPseudogradient residentialDsmConfig qn y₁ -
          playerPseudogradient residentialDsmConfig qn y₂‖ ≤ L * ‖y₁ - y₂‖ :=
  not_globally_lipschitz_playerPseudogradient_of_one_lt_priceExpB (by omega)
    residentialDsmConfig ⟨0, by omega⟩ (by dsimp only [residentialDsmConfig]; norm_num)

end ResidentialSetup

section GridMetricsAndFairness

variable {N H : ℕ}

/-- Peak-to-average ratio (`peakToAverageRatio q`, Eq. (17)) is always at least `1` whenever
the total daily load is strictly positive. -/
theorem one_le_peakToAverageRatio {q : JointProfile N H}
    (hsum_pos : 0 < ∑ h, aggregatedLoad q h) :
    1 ≤ peakToAverageRatio q := by
  rw [peakToAverageRatio_def, one_le_div hsum_pos]
  have hle : ∀ h ∈ (Finset.univ : Finset (Fin H)),
      aggregatedLoad q h ≤ sSup (Set.range fun k : Fin H ↦ aggregatedLoad q k) :=
    fun h _ ↦ le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self h)
  calc ∑ h : Fin H, aggregatedLoad q h
      ≤ ∑ _h : Fin H, sSup (Set.range fun k : Fin H ↦ aggregatedLoad q k) :=
        Finset.sum_le_sum hle
    _ = (H : ℝ) * sSup (Set.range fun k : Fin H ↦ aggregatedLoad q k) := by simp

/-- A flat aggregated load profile achieves the global minimum `peakToAverageRatio q = 1`
(Section VII, Fig. 4). -/
theorem peakToAverageRatio_eq_one_of_flat (hH : 0 < H) {q : JointProfile N H}
    {L : ℝ} (hL : 0 < L) (hflat : ∀ h, aggregatedLoad q h = L) :
    peakToAverageRatio q = 1 := by
  have hH_ne : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH.ne'
  have hrange : (Set.range fun k : Fin H ↦ aggregatedLoad q k) = {L} := by
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff]
    refine ⟨fun ⟨h, hh⟩ ↦ hh ▸ hflat h, fun hx ↦ ⟨⟨0, hH⟩, hx ▸ hflat ⟨0, hH⟩⟩⟩
  rw [peakToAverageRatio_def, hrange, csSup_singleton]
  have hsum : ∑ h : Fin H, aggregatedLoad q h = (H : ℝ) * L := by
    simp_rw [hflat]
    simp
  rw [hsum]
  exact div_self (mul_ne_zero hH_ne hL.ne')

/-- Under uniform polynomial pricing (`a_h = a`, `b_h = b ≥ 1`, `c_h = 0`) and `0 < H`, a flat
aggregated load profile minimizes `socialWelfareCost` (Eq. (18), `eq:centralized_opt`)
among all nonnegatively loaded profiles with the same total system energy. -/
theorem socialWelfareCost_flat_le_of_uniform_price (cfg : DsmConfig N H) (hH : 0 < H)
    {a b : ℝ} (ha : ∀ h, cfg.priceCoeffA h = a) (hb : ∀ h, cfg.priceExpB h = b)
    (hc : ∀ h, cfg.priceBaseC h = 0)
    {q qFlat : JointProfile N H}
    (hq_nn : ∀ h, 0 ≤ aggregatedLoad q h)
    (hflat : ∀ h, aggregatedLoad qFlat h = (∑ k, aggregatedLoad q k) / (H : ℝ)) :
    socialWelfareCost cfg qFlat ≤ socialWelfareCost cfg q := by
  have hb1 : 1 ≤ b := hb ⟨0, hH⟩ ▸ cfg.one_le_priceExpB ⟨0, hH⟩
  have hb1_ne : b + 1 ≠ 0 := by linarith
  have ha_pos : 0 < a := ha ⟨0, hH⟩ ▸ cfg.pos_priceCoeffA ⟨0, hH⟩
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hH_ne : (H : ℝ) ≠ 0 := hH_pos.ne'
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ (b + 1)) :=
    convexOn_rpow (by linarith)
  have hjensen := hconv.map_sum_le
    (t := (Finset.univ : Finset (Fin H)))
    (w := fun _ : Fin H ↦ (1 / (H : ℝ)))
    (p := fun h : Fin H ↦ aggregatedLoad q h)
    (fun _ _ ↦ by positivity)
    (by simp [hH_ne])
    (fun h _ ↦ hq_nn h)
  simp only [smul_eq_mul, one_div, inv_mul_eq_div, ← Finset.sum_div] at hjensen
  have hterm_eq : ∀ p : JointProfile N H, (∀ h, 0 ≤ aggregatedLoad p h) →
      socialWelfareCost cfg p = a * ∑ h, (aggregatedLoad p h) ^ (b + 1) := by
    intro p hp_nn
    rw [socialWelfareCost_eq_sum_slotPrice_mul_aggregatedLoad, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    simp only [slotPrice_apply, ha h, hb h, hc h, add_zero]
    rw [mul_assoc, ← Real.rpow_add_one' (hp_nn h) hb1_ne]
  have hqFlat_nn : ∀ h, 0 ≤ aggregatedLoad qFlat h := fun h ↦ by
    rw [hflat h]
    exact div_nonneg (Finset.sum_nonneg fun k _ ↦ hq_nn k) hH_pos.le
  rw [hterm_eq qFlat hqFlat_nn, hterm_eq q hq_nn]
  refine mul_le_mul_of_nonneg_left ?_ ha_pos.le
  calc ∑ h : Fin H, (aggregatedLoad qFlat h) ^ (b + 1)
      = ∑ _h : Fin H, ((∑ k, aggregatedLoad q k) / (H : ℝ)) ^ (b + 1) :=
        Finset.sum_congr rfl fun h _ ↦ by rw [hflat h]
    _ = (H : ℝ) * ((∑ k, aggregatedLoad q k) / (H : ℝ)) ^ (b + 1) := by simp
    _ ≤ (H : ℝ) * ((∑ h, (aggregatedLoad q h) ^ (b + 1)) / (H : ℝ)) :=
        mul_le_mul_of_nonneg_left hjensen hH_pos.le
    _ = ∑ h, (aggregatedLoad q h) ^ (b + 1) := mul_div_cancel₀ _ hH_ne

/-- Fairness of instantaneous load billing over total load billing (Section VII, Fig. 5):
there exists a feasible two-consumer, two-slot DSM network and profile `q ∈ jointFeasibleSet cfg`
such that consumer `0` has strictly larger total daily consumption (`cfg.totalEnergy 0 >
cfg.totalEnergy 1`, hence `totalLoadBill cfg 1 q < totalLoadBill cfg 0 q`), yet consumer `0`
incurs a strictly lower instantaneous bill (`instantaneousBill cfg 0 q < instantaneousBill cfg 1 q`)
by shifting consumption from peak to off-peak hours. -/
theorem exists_instantaneousBill_lt_of_totalLoadBill_gt :
    ∃ (cfg : DsmConfig 2 2) (q : JointProfile 2 2),
      q ∈ jointFeasibleSet cfg ∧
      cfg.totalEnergy 1 < cfg.totalEnergy 0 ∧
      totalLoadBill cfg 1 q < totalLoadBill cfg 0 q ∧
      instantaneousBill cfg 0 q < instantaneousBill cfg 1 q := by
  let cfg : DsmConfig 2 2 :=
    { qMin := fun _ _ ↦ 1 / 10
      qMax := fun _ _ ↦ 10
      totalEnergy := ![4, 3]
      priceCoeffA := ![1, 10]
      priceExpB := ![1, 1]
      priceBaseC := ![0, 0]
      nonneg_qMin := fun _ _ ↦ by norm_num
      qMin_le_qMax := fun _ _ ↦ by norm_num
      totalEnergy_mem_Icc := fun n ↦ by fin_cases n <;> simp <;> norm_num
      pos_sum_qMin := fun h ↦ by fin_cases h <;> simp
      pos_priceCoeffA := fun h ↦ by fin_cases h <;> simp
      one_le_priceExpB := fun h ↦ by fin_cases h <;> simp
      nonneg_priceBaseC := fun h ↦ by fin_cases h <;> simp }
  let q : JointProfile 2 2 :=
    WithLp.toLp 2 ![WithLp.toLp 2 ![39 / 10, 1 / 10], WithLp.toLp 2 ![1 / 10, 29 / 10]]
  refine ⟨cfg, q, ?_, ?_, ?_, ?_⟩
  · intro n
    rw [mem_individualFeasibleSet_iff]
    fin_cases n <;> refine ⟨?_, fun h ↦ ?_⟩
    · simp [cfg, q]; norm_num
    · fin_cases h <;> simp [cfg, q] <;> norm_num
    · simp [cfg, q]; norm_num
    · fin_cases h <;> simp [cfg, q] <;> norm_num
  · simp [cfg]; norm_num
  · simp [cfg, q, totalLoadBill_apply, aggregatedLoad_apply, slotPrice_apply,
      Fin.sum_univ_two]
    norm_num
  · simp [cfg, q, instantaneousBill_apply, slotPrice_apply, Fin.sum_univ_two]
    norm_num

end GridMetricsAndFairness

end

end Papers.arxiv_1306_3383
