module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoming Chen, Lei Lei, "Energy-Efficient
   Optimization for Physical Layer Security in Multi-Antenna Downlink Networks with QoS
   Guarantee", arXiv:1302.4805 (v1), https://arxiv.org/abs/1302.4805. Original paper copyright
   (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1302_4805.PowerAllocation
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Section IV Comparative Statics, Non-Vacuity KKT Realization, and Numerical Verification

Formalizes the Section IV analytical comparisons, non-vacuity KKT realization, and parameter
discrepancy verification of Xiaoming Chen and Lei Lei, *Energy-Efficient Optimization for
Physical Layer Security in Multi-Antenna Downlink Networks with QoS Guarantee*
(`arXiv:1302.4805v1`).

## Main declarations

- `secrecyOutageCapacity_max_at_Pmax`: $P_{\max}$ uniquely maximizes the secrecy outage capacity
  $G^{-1}(\varepsilon, P)$ on $(0, P_{\max}]$, justifying the fixed-power baseline $P = P_{\max}$
  (Section IV, Fig. 2).
- `fixedPower_le_optimal_ee`: adaptive power allocation dominates fixed-power allocation
  $P = P_{\max}$ in secrecy energy efficiency, with strict improvement whenever $P^\star < P_{\max}$
  (Section IV, Fig. 2).
- `secrecyEnergyEfficiency_strictMono_eps`, `secrecyEnergyEfficiency_strictAnti_alpha_e`:
  tightening the outage requirement $\varepsilon$ or strengthening the eavesdropper large-scale
  fading $\alpha_e$ (increasing $\rho = \alpha_e^2 / \alpha_s^2$) shrinks the feasible set and
  strictly decreases secrecy energy efficiency (Section IV, Fig. 3).
- `nonvacuity_singleAntenna_J1_and_KKT`: concrete interior KKT realization and strict gain over
  fixed maximum power $P = P_{\max}$.
- `sectionIV_counterexample_Cmin_0_8`: under the literally printed rate threshold
  $C_{\min} = 0.8\text{ Kb/s}$ at $N_t = 4$, $W = 10\text{ KHz}$, $P_0 = 0.5\text{ W}$,
  $P_{\max} = 10\text{ W}$, $\alpha_s^2 = 1$, $\rho = 0.25$, and $\varepsilon = 0.05$, problem
  $J_1$ is strictly feasible and achieves positive secrecy energy efficiency.
- `sectionIV_infeasible_Cmin_8`: under the repaired rate threshold $C_{\min} = 8\text{ Kb/s}$
  matching Figs. 2–3, problem $J_1$ is infeasible at $\rho = 0.25$, confirming that zero secrecy
  energy efficiency at $\rho = 0.25$ holds for $C_{\min} = 8\text{ Kb/s}$.

## Source correspondence

- `Section IV`, Fig. 2: `secrecyOutageCapacity_max_at_Pmax`, `fixedPower_le_optimal_ee`,
  `sectionIV_counterexample_Cmin_0_8`, `sectionIV_infeasible_Cmin_8`.
- `Section IV`, Fig. 3: `secrecyEnergyEfficiency_strictMono_eps`,
  `secrecyEnergyEfficiency_strictAnti_alpha_e`.
- `\label{eqn14}`–`\label{eqn23}` non-vacuity: `nonvacuity_singleAntenna_J1_and_KKT`.

## Formalization notes

- Section IV (`Energy-Efficient_Physical_Layer_Security.tex:365`, `383`) prints
  $C_{\min} = 0.8\text{ Kb/s}$ while stating that at $\rho = 0.25$ ($\varepsilon = 0.05$) the
  secrecy energy efficiency reduces to zero due to infeasibility. As proved in
  `sectionIV_counterexample_Cmin_0_8` and `sectionIV_infeasible_Cmin_8`,
  $C_{\min} = 0.8\text{ Kb/s}$ is strictly feasible at $\rho = 0.25$, whereas the plotted curves
  in Figs. 2–3 correspond to $C_{\min} = 8\text{ Kb/s}$, which is indeed infeasible at
  $\rho = 0.25$.
-/

public section

namespace Papers.arxiv_1302_4805

open Set Filter
open scoped Topology

section ComparativeStatics

/-- Optimality of $P = P_{\max}$ for maximizing secrecy outage capacity on $(0, P_{\max}]$
(Section IV, Fig. 2 baseline): whenever $G(0, 1) < \varepsilon < 1$, every $P \in (0, P_{\max}]$
satisfies $G^{-1}(\varepsilon, P) \le G^{-1}(\varepsilon, P_{\max})$, strictly for
$P < P_{\max}$. -/
theorem secrecyOutageCapacity_max_at_Pmax {N_t : ℕ} [NeZero N_t]
    {W_bw α_s α_e ε P_max P : ℝ}
    (hWbw : 0 < W_bw) (hαs : 0 < α_s) (hαe : 0 < α_e)
    (hε_lo : outageProb N_t W_bw α_s α_e 0 1 < ε) (hε_hi : ε < 1)
    (hP : 0 < P) (hP_le : P ≤ P_max) :
    secrecyOutageCapacity N_t W_bw α_s α_e ε P ≤
      secrecyOutageCapacity N_t W_bw α_s α_e ε P_max ∧
    (P < P_max → secrecyOutageCapacity N_t W_bw α_s α_e ε P <
      secrecyOutageCapacity N_t W_bw α_s α_e ε P_max) := by
  have hPmax : 0 < P_max := hP.trans_le hP_le
  have hmono := strictMonoOn_secrecyOutageCapacity_power (N_t := N_t) hWbw hαs hαe hε_hi
  have hmP : P ∈ {Q : ℝ | 0 < Q ∧ outageProb N_t W_bw α_s α_e 0 Q < ε} :=
    ⟨hP, by rwa [outageProb_zero_indep_power N_t W_bw α_s α_e P 1]⟩
  have hmM : P_max ∈ {Q : ℝ | 0 < Q ∧ outageProb N_t W_bw α_s α_e 0 Q < ε} :=
    ⟨hPmax, by rwa [outageProb_zero_indep_power N_t W_bw α_s α_e P_max 1]⟩
  exact ⟨hmono.monotoneOn hmP hmM hP_le, fun hlt ↦ hmono hmP hmM hlt⟩

/-- Adaptive power allocation vs. fixed maximum power $P = P_{\max}$ (Section IV, Fig. 2): when
$P_{\max}$ is feasible and $P^\star \in S$ maximizes secrecy energy efficiency with
$G(0, 1) < \varepsilon < 1$, adaptive power allocation achieves at least the efficiency of fixed
power $P_{\max}$, with **strict** gain whenever $P^\star < P_{\max}$. -/
theorem fixedPower_le_optimal_ee {N_t : ℕ} [NeZero N_t]
    {W_bw α_s α_e ε C_min P_0 P_max P_star : ℝ}
    (hWbw : 0 < W_bw) (hαs : 0 < α_s) (hαe : 0 < α_e) (hP0 : 0 ≤ P_0)
    (hε_lo : outageProb N_t W_bw α_s α_e 0 1 < ε) (hε_hi : ε < 1)
    (hPmax_feas : isFeasiblePower N_t W_bw α_s α_e ε C_min P_max P_max)
    (hPstar_feas : isFeasiblePower N_t W_bw α_s α_e ε C_min P_max P_star)
    (hopt : ∀ P, isFeasiblePower N_t W_bw α_s α_e ε C_min P_max P →
      secrecyEnergyEfficiency (secrecyOutageCapacity N_t W_bw α_s α_e ε P) P_0 P ≤
        secrecyEnergyEfficiency (secrecyOutageCapacity N_t W_bw α_s α_e ε P_star) P_0 P_star) :
    secrecyEnergyEfficiency (secrecyOutageCapacity N_t W_bw α_s α_e ε P_max) P_0 P_max ≤
      secrecyEnergyEfficiency (secrecyOutageCapacity N_t W_bw α_s α_e ε P_star) P_0 P_star ∧
    (P_star < P_max →
      secrecyEnergyEfficiency (secrecyOutageCapacity N_t W_bw α_s α_e ε P_max) P_0 P_max <
        secrecyEnergyEfficiency (secrecyOutageCapacity N_t W_bw α_s α_e ε P_star) P_0 P_star) := by
  refine ⟨hopt P_max hPmax_feas, fun hlt ↦ ?_⟩
  refine lt_of_le_of_ne (hopt P_max hPmax_feas) fun heq ↦ ?_
  let q_star :=
    secrecyEnergyEfficiency (secrecyOutageCapacity N_t W_bw α_s α_e ε P_star) P_0 P_star
  obtain ⟨hdink_le, hdink_star⟩ := (dinkelbach_eq_zero_iff hP0 hPstar_feas).mp hopt
  have hden_max : 0 < P_0 + P_max := by
    linarith [((isFeasiblePower_iff N_t W_bw α_s α_e ε C_min P_max P_max).mp hPmax_feas).1]
  have hdink_max : dinkelbachObj N_t W_bw α_s α_e ε P_0 q_star P_max = 0 := by
    rw [dinkelbachObj_apply]
    have hmul : secrecyOutageCapacity N_t W_bw α_s α_e ε P_max = q_star * (P_0 + P_max) := by
      have h1 : secrecyOutageCapacity N_t W_bw α_s α_e ε P_max / (P_0 + P_max) = q_star := by
        rwa [← secrecyEnergyEfficiency_apply]
      exact (div_eq_iff hden_max.ne').mp h1
    linarith
  have huniq := unique_maximizer_J2 (P_0 := P_0) (q := q_star) hWbw hαs hαe hε_lo hε_hi
    hPstar_feas hPmax_feas
    (fun P hP ↦ (hdink_le P hP).trans_eq hdink_star.symm)
    (fun P hP ↦ (hdink_le P hP).trans_eq hdink_max.symm)
  exact hlt.ne huniq

/-- Effect of secrecy outage requirement $\varepsilon$ on feasibility and secrecy energy efficiency
(Section IV, Fig. 3): for $G(0, 1) \le \varepsilon_1 < \varepsilon_2 < 1$, any power $P$ feasible
under $\varepsilon_1$ remains feasible under $\varepsilon_2$ and achieves strictly higher secrecy
energy efficiency under $\varepsilon_2$. -/
theorem secrecyEnergyEfficiency_strictMono_eps {N_t : ℕ} [NeZero N_t]
    {W_bw α_s α_e ε₁ ε₂ C_min P_0 P_max P : ℝ}
    (hWbw : 0 < W_bw) (hαs : 0 < α_s) (hαe : 0 < α_e) (hP0 : 0 ≤ P_0)
    (hε_lt : ε₁ < ε₂) (hε₂_hi : ε₂ < 1)
    (hfeas₁ : isFeasiblePower N_t W_bw α_s α_e ε₁ C_min P_max P) :
    isFeasiblePower N_t W_bw α_s α_e ε₂ C_min P_max P ∧
      secrecyEnergyEfficiency (secrecyOutageCapacity N_t W_bw α_s α_e ε₁ P) P_0 P <
        secrecyEnergyEfficiency (secrecyOutageCapacity N_t W_bw α_s α_e ε₂ P) P_0 P := by
  rcases (isFeasiblePower_iff N_t W_bw α_s α_e ε₁ C_min P_max P).mp hfeas₁ with
    ⟨hP_pos, hP_max, hG0_le, hC_le⟩
  have hR_lt : secrecyOutageCapacity N_t W_bw α_s α_e ε₁ P <
      secrecyOutageCapacity N_t W_bw α_s α_e ε₂ P :=
    strictMonoOn_secrecyOutageCapacity_eps (N_t := N_t) hWbw hP_pos hαs hαe
      ⟨hG0_le, hε_lt.trans hε₂_hi⟩ ⟨hG0_le.trans hε_lt.le, hε₂_hi⟩ hε_lt
  have hden : 0 < P_0 + P := by linarith
  refine ⟨(isFeasiblePower_iff N_t W_bw α_s α_e ε₂ C_min P_max P).mpr
    ⟨hP_pos, hP_max, hG0_le.trans hε_lt.le, hC_le.trans hR_lt.le⟩, ?_⟩
  rw [secrecyEnergyEfficiency_apply, secrecyEnergyEfficiency_apply]
  exact div_lt_div_of_pos_right hR_lt hden

/-- Effect of relative eavesdropper channel fading $\rho = \alpha_e^2 / \alpha_s^2$ on feasibility
and secrecy energy efficiency (Section IV, Fig. 3): for $0 < \alpha_{e,1} < \alpha_{e,2}$, any
power $P$ feasible under stronger eavesdropper fading $\alpha_{e,2}$ with
$G_{\alpha_{e,2}}(0, P) < \varepsilon < 1$ is also feasible under $\alpha_{e,1}$ and achieves
strictly smaller secrecy energy efficiency under $\alpha_{e,2}$. -/
theorem secrecyEnergyEfficiency_strictAnti_alpha_e {N_t : ℕ} [NeZero N_t]
    {W_bw α_s e₁ e₂ ε C_min P_0 P_max P : ℝ}
    (hWbw : 0 < W_bw) (hαs : 0 < α_s) (he₁ : 0 < e₁) (he_lt : e₁ < e₂) (hP0 : 0 ≤ P_0)
    (hG0_lt : outageProb N_t W_bw α_s e₂ 0 P < ε) (hε_hi : ε < 1)
    (hfeas₂ : isFeasiblePower N_t W_bw α_s e₂ ε C_min P_max P) :
    isFeasiblePower N_t W_bw α_s e₁ ε C_min P_max P ∧
      secrecyEnergyEfficiency (secrecyOutageCapacity N_t W_bw α_s e₂ ε P) P_0 P <
        secrecyEnergyEfficiency (secrecyOutageCapacity N_t W_bw α_s e₁ ε P) P_0 P := by
  have he₂ : 0 < e₂ := he₁.trans he_lt
  rcases (isFeasiblePower_iff N_t W_bw α_s e₂ ε C_min P_max P).mp hfeas₂ with
    ⟨hP_pos, hP_max, _, hC_le⟩
  have hG0_1_lt : outageProb N_t W_bw α_s e₁ 0 P < ε :=
    (strictMonoOn_outageProb_alpha_e (N_t := N_t) hWbw hP_pos hαs le_rfl
      (mem_Ioi.mpr he₁) (mem_Ioi.mpr he₂) he_lt).trans hG0_lt
  have hR_lt : secrecyOutageCapacity N_t W_bw α_s e₂ ε P <
      secrecyOutageCapacity N_t W_bw α_s e₁ ε P :=
    strictAntiOn_secrecyOutageCapacity_alpha_e (N_t := N_t) hWbw hP_pos hαs hε_hi
      ⟨he₁, hG0_1_lt⟩ ⟨he₂, hG0_lt⟩ he_lt
  have hden : 0 < P_0 + P := by linarith
  refine ⟨(isFeasiblePower_iff N_t W_bw α_s e₁ ε C_min P_max P).mpr
    ⟨hP_pos, hP_max, hG0_1_lt.le, hC_le.trans hR_lt.le⟩, ?_⟩
  rw [secrecyEnergyEfficiency_apply, secrecyEnergyEfficiency_apply]
  exact div_lt_div_of_pos_right hR_lt hden

end ComparativeStatics

section NonVacuityAndNumericalCheck

private noncomputable def singleAntennaPowerOfRate
    (W_bw α_s α_e ε R : ℝ) : ℝ :=
  ((2 : ℝ) ^ (R / W_bw) - 1) /
    (α_s ^ 2 * (-Real.log (1 - ε) -
      Real.log (1 + (α_e ^ 2 / α_s ^ 2) * (2 : ℝ) ^ (R / W_bw))))

private lemma singleAntennaPowerOfRate_eq_of_outageProb_eq
    {W_bw α_s α_e ε R P : ℝ}
    (hWbw : 0 < W_bw) (hP : 0 < P) (hαs : 0 < α_s) (hαe : 0 < α_e)
    (hR : 0 < R) (hG : outageProb 1 W_bw α_s α_e R P = ε) :
    singleAntennaPowerOfRate W_bw α_s α_e ε R = P := by
  have hPs_pos : 0 < P * α_s ^ 2 := mul_pos hP (sq_pos_of_pos hαs)
  set a : ℝ := (2 : ℝ) ^ (R / W_bw)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have ha_gt1 : 1 < a := Real.one_lt_rpow (by norm_num) (div_pos hR hWbw)
  have hρ_pos : 0 < α_e ^ 2 / α_s ^ 2 := div_pos (sq_pos_of_pos hαe) (sq_pos_of_pos hαs)
  have hden_pos : 0 < 1 + a * (α_e ^ 2 / α_s ^ 2) := by
    have := mul_pos ha_pos hρ_pos
    linarith
  have h1_sub : 1 - ε = (1 / (1 + a * (α_e ^ 2 / α_s ^ 2))) *
      Real.exp (-((a - 1) / (P * α_s ^ 2))) := by
    rw [← hG, outageProb_apply]
    have hIcc : Finset.Icc 1 1 = {1} := rfl
    rw [hIcc, Finset.sum_singleton]
    simp only [Nat.choose_self, Nat.cast_one, pow_one, one_mul, one_div]
    ring
  have hlog : Real.log (1 - ε) =
      -Real.log (1 + (α_e ^ 2 / α_s ^ 2) * a) - (a - 1) / (P * α_s ^ 2) := by
    rw [h1_sub, Real.log_mul (one_div_ne_zero hden_pos.ne') (Real.exp_ne_zero _),
      one_div, Real.log_inv, Real.log_exp, mul_comm a (α_e ^ 2 / α_s ^ 2)]
    ring
  have hdiff_eq : -Real.log (1 - ε) - Real.log (1 + (α_e ^ 2 / α_s ^ 2) * a) =
      (a - 1) / (P * α_s ^ 2) := by
    linarith
  simp only [singleAntennaPowerOfRate]
  change (a - 1) / (α_s ^ 2 * (-Real.log (1 - ε) - Real.log (1 + (α_e ^ 2 / α_s ^ 2) * a))) = P
  rw [hdiff_eq]
  have hPne : P ≠ 0 := hP.ne'
  have hαsne : α_s ^ 2 ≠ 0 := (sq_pos_of_pos hαs).ne'
  field_simp [hPne, hαsne]

/-- Non-vacuity and Slater strict feasibility for $N_t = 1$: when $\alpha_s = \alpha_e = 1$,
$W_{bw} = 1$, $\varepsilon = 3/4 > 1/2 = G(0, 1)$, $C_{\min} = 0$, $P_0 = 1$, and $P_{\max} = 8$,
the feasible set is nonempty, $P \mapsto G^{-1}(\varepsilon, P)$ is strictly concave on
$(0, \infty)$, and the KKT stationarity system is realized at an interior
global maximizer $P^\star < P_{\max}$ that strictly beats fixed maximum power $P = 8$. -/
theorem nonvacuity_singleAntenna_J1_and_KKT :
    ∃ (P_star q_star dR : ℝ),
      isFeasiblePower 1 1 1 1 (3 / 4) 0 8 P_star ∧
      P_star < 8 ∧
      StrictConcaveOn ℝ (Ioi (0 : ℝ))
        (fun P ↦ secrecyOutageCapacity 1 1 1 1 (3 / 4) P) ∧
      HasDerivAt (fun P ↦ secrecyOutageCapacity 1 1 1 1 (3 / 4) P) dR P_star ∧
      dR - q_star = 0 ∧
      secrecyEnergyEfficiency (secrecyOutageCapacity 1 1 1 1 (3 / 4) 8) 1 8 < q_star ∧
      (∀ P, isFeasiblePower 1 1 1 1 (3 / 4) 0 8 P →
        secrecyEnergyEfficiency (secrecyOutageCapacity 1 1 1 1 (3 / 4) P) 1 P ≤ q_star) := by
  have hG0 : outageProb 1 1 1 1 0 1 = 1 / 2 := by
    rw [outageProb_apply]
    have hIcc : Finset.Icc 1 1 = {1} := rfl
    rw [hIcc, Finset.sum_singleton]
    norm_num
  have hε_lo : outageProb 1 1 1 1 0 1 < (3 / 4 : ℝ) := by linarith
  have hε_hi : (3 / 4 : ℝ) < 1 := by norm_num
  have hconc := strictConcaveOn_secrecyOutageCapacity_one
    (W_bw := 1) (α_s := 1) (α_e := 1) (ε := 3 / 4)
    zero_lt_one zero_lt_one zero_lt_one hε_lo hε_hi
  let R_fn : ℝ → ℝ := fun P ↦ secrecyOutageCapacity 1 1 1 1 (3 / 4) P
  let obj : ℝ → ℝ := fun P ↦ secrecyEnergyEfficiency (R_fn P) 1 P
  have hR_cont : ContinuousOn R_fn (Ioi (0 : ℝ)) := by
    intro P₀ hP₀
    have hP₀_pos : 0 < P₀ := mem_Ioi.mp hP₀
    refine ContinuousAt.continuousWithinAt ?_
    rw [Metric.continuousAt_iff]
    intro δ hδ
    have hG0₀ : outageProb 1 1 1 1 0 P₀ ≤ 3 / 4 := by
      rw [outageProb_zero_indep_power 1 1 1 1 P₀ 1]; exact hε_lo.le
    have hspec₀ := outageProb_secrecyOutageCapacity (N_t := 1) zero_lt_one hP₀_pos
      zero_lt_one zero_lt_one hG0₀ hε_hi
    have hR₀_pos : 0 < R_fn P₀ := by
      refine lt_of_le_of_ne hspec₀.1 ?_
      intro h0
      have hGeq : outageProb 1 1 1 1 (R_fn P₀) P₀ = 3 / 4 := hspec₀.2
      rw [← h0, outageProb_zero_indep_power 1 1 1 1 P₀ 1, hG0] at hGeq
      norm_num at hGeq
    let η : ℝ := min (δ / 2) (R_fn P₀ / 2)
    have hη_pos : 0 < η := lt_min (half_pos hδ) (half_pos hR₀_pos)
    have hR_lo_nn : 0 ≤ R_fn P₀ - η := by
      have : η ≤ R_fn P₀ / 2 := min_le_right _ _
      linarith
    have hG_lo_lt : outageProb 1 1 1 1 (R_fn P₀ - η) P₀ < 3 / 4 := by
      have hmono := strictMonoOn_outageProb_rate (N_t := 1) zero_lt_one hP₀_pos
        zero_lt_one zero_lt_one
      have := hmono (mem_Ici.mpr hR_lo_nn) (mem_Ici.mpr hspec₀.1) (sub_lt_self (R_fn P₀) hη_pos)
      linarith [hspec₀.2]
    have hG_hi_gt : 3 / 4 < outageProb 1 1 1 1 (R_fn P₀ + η) P₀ := by
      have hmono := strictMonoOn_outageProb_rate (N_t := 1) zero_lt_one hP₀_pos
        zero_lt_one zero_lt_one
      have hR_hi_nn : 0 ≤ R_fn P₀ + η := add_nonneg hspec₀.1 hη_pos.le
      have hR_hi_gt : R_fn P₀ < R_fn P₀ + η := lt_add_of_pos_right (R_fn P₀) hη_pos
      have := hmono (mem_Ici.mpr hspec₀.1) (mem_Ici.mpr hR_hi_nn) hR_hi_gt
      linarith [hspec₀.2]
    have hcont_P_lo : ContinuousAt (fun P ↦ outageProb 1 1 1 1 (R_fn P₀ - η) P) P₀ := by
      have hfun : (fun P ↦ outageProb 1 1 1 1 (R_fn P₀ - η) P) =
          fun P ↦ 1 - (1 / (1 + (2 : ℝ) ^ (R_fn P₀ - η))) *
            Real.exp (-(((2 : ℝ) ^ (R_fn P₀ - η) - 1) / P)) := by
        ext P
        rw [outageProb_apply]
        have hIcc : Finset.Icc 1 1 = {1} := rfl
        rw [hIcc, Finset.sum_singleton]
        simp only [Nat.choose_self, Nat.cast_one, pow_one, one_mul, div_one, one_pow, mul_one]
        ring
      rw [hfun]
      fun_prop (disch := exact hP₀_pos.ne')
    have hcont_P_hi : ContinuousAt (fun P ↦ outageProb 1 1 1 1 (R_fn P₀ + η) P) P₀ := by
      have hfun : (fun P ↦ outageProb 1 1 1 1 (R_fn P₀ + η) P) =
          fun P ↦ 1 - (1 / (1 + (2 : ℝ) ^ (R_fn P₀ + η))) *
            Real.exp (-(((2 : ℝ) ^ (R_fn P₀ + η) - 1) / P)) := by
        ext P
        rw [outageProb_apply]
        have hIcc : Finset.Icc 1 1 = {1} := rfl
        rw [hIcc, Finset.sum_singleton]
        simp only [Nat.choose_self, Nat.cast_one, pow_one, one_mul, div_one, one_pow, mul_one]
        ring
      rw [hfun]
      fun_prop (disch := exact hP₀_pos.ne')
    have hev_lo := hcont_P_lo.eventually (gt_mem_nhds hG_lo_lt)
    have hev_hi := hcont_P_hi.eventually (lt_mem_nhds hG_hi_gt)
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp
      (hev_lo.and (hev_hi.and (Ioi_mem_nhds hP₀_pos)))
    refine ⟨r₁, hr₁_pos, fun P hP_dist ↦ ?_⟩
    obtain ⟨hlo_P, hhi_P, hP_pos'⟩ := hr₁ hP_dist
    have hP_pos : 0 < P := mem_Ioi.mp hP_pos'
    have hG0P : outageProb 1 1 1 1 0 P ≤ 3 / 4 := by
      rw [outageProb_zero_indep_power 1 1 1 1 P 1]; exact hε_lo.le
    have hspecP := outageProb_secrecyOutageCapacity (N_t := 1) zero_lt_one hP_pos
      zero_lt_one zero_lt_one hG0P hε_hi
    have hmonoP := strictMonoOn_outageProb_rate (N_t := 1) zero_lt_one hP_pos
      zero_lt_one zero_lt_one
    have hgt_lo : R_fn P₀ - η < R_fn P := by
      by_contra! hle
      have := hmonoP.monotoneOn (mem_Ici.mpr hspecP.1) (mem_Ici.mpr hR_lo_nn) hle
      change outageProb 1 1 1 1 (R_fn P) P ≤ outageProb 1 1 1 1 (R_fn P₀ - η) P at this
      linarith [hspecP.2]
    have hlt_hi : R_fn P < R_fn P₀ + η := by
      by_contra! hge
      have := hmonoP.monotoneOn (mem_Ici.mpr (by linarith)) (mem_Ici.mpr hspecP.1) hge
      change outageProb 1 1 1 1 (R_fn P₀ + η) P ≤ outageProb 1 1 1 1 (R_fn P) P at this
      linarith [hspecP.2]
    rw [Real.dist_eq, abs_lt]
    have hη_le : η ≤ δ / 2 := min_le_left _ _
    constructor <;> linarith
  have hR_le_two : ∀ P > 0, R_fn P ≤ 2 := by
    intro P hP
    have hG0P : outageProb 1 1 1 1 0 P ≤ 3 / 4 := by
      rw [outageProb_zero_indep_power 1 1 1 1 P 1]; exact hε_lo.le
    have hspec := outageProb_secrecyOutageCapacity (N_t := 1) zero_lt_one hP
      zero_lt_one zero_lt_one hG0P hε_hi
    have hG_eq : outageProb 1 1 1 1 (R_fn P) P = 3 / 4 := hspec.2
    rw [outageProb_apply] at hG_eq
    have hIcc : Finset.Icc 1 1 = {1} := rfl
    rw [hIcc, Finset.sum_singleton] at hG_eq
    simp only [Nat.choose_self, Nat.cast_one, pow_one, one_mul, one_div, div_one,
      one_pow, mul_one] at hG_eq
    have hexp_le : Real.exp (-(((2 : ℝ) ^ R_fn P - 1) / P)) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg ?_ hP.le))
      have : (1 : ℝ) ≤ (2 : ℝ) ^ R_fn P := Real.one_le_rpow (by norm_num) hspec.1
      linarith
    have hden_pos : 0 < 1 + (2 : ℝ) ^ R_fn P := by positivity
    have hinv_ge : 1 / 4 ≤ (1 + (2 : ℝ) ^ R_fn P)⁻¹ := by
      have hexp_nonneg : 0 ≤ Real.exp (-(((2 : ℝ) ^ R_fn P - 1) / P)) := Real.exp_nonneg _
      have hinv_nonneg : 0 ≤ (1 + (2 : ℝ) ^ R_fn P)⁻¹ := inv_nonneg.mpr hden_pos.le
      nlinarith
    have h2pow_le : (2 : ℝ) ^ R_fn P ≤ 3 := by
      have hle4 : 1 + (2 : ℝ) ^ R_fn P ≤ 4 := by
        rw [one_div, inv_le_inv₀ (by norm_num : (0 : ℝ) < 4) hden_pos] at hinv_ge
        linarith
      linarith
    by_contra! hgt2
    have hgt4 : (4 : ℝ) < (2 : ℝ) ^ R_fn P := by
      calc
        (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ < (2 : ℝ) ^ R_fn P := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hgt2
    linarith
  have hR1_ge : (1 / 2 : ℝ) ≤ R_fn 1 := by
    have hG_half : outageProb 1 1 1 1 (1 / 2) 1 ≤ 3 / 4 := by
      rw [outageProb_apply]
      have hIcc : Finset.Icc 1 1 = {1} := rfl
      rw [hIcc, Finset.sum_singleton]
      simp only [Nat.choose_self, Nat.cast_one, pow_one, one_mul, one_div, div_one,
        one_pow, mul_one]
      have h2_le : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 142 / 100 := by
        have hpow2 : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) ≤ (142 / 100 : ℝ) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
          norm_num
        exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hpow2
      have h2_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) :=
        Real.one_le_rpow (by norm_num) (by norm_num)
      have hexp_ge : (624 / 1000 : ℝ) ≤ Real.exp (-(((2 : ℝ) ^ (1 / 2 : ℝ) - 1) / 1)) := by
        set u : ℝ := -(((2 : ℝ) ^ (1 / 2 : ℝ) - 1) / 1)
        have hu_half : (79 / 100 : ℝ) ≤ Real.exp (u / 2) := by
          have h1 := Real.add_one_le_exp (u / 2)
          have h2 : (79 / 100 : ℝ) ≤ u / 2 + 1 := by dsimp [u]; linarith
          exact h2.trans h1
        have hexp_sq : Real.exp u = Real.exp (u / 2) ^ 2 := by
          rw [sq, ← Real.exp_add]
          ring_nf
        rw [hexp_sq]
        have hsq_le : (79 / 100 : ℝ) ^ 2 ≤ Real.exp (u / 2) ^ 2 := by
          nlinarith
        linarith
      have hden_pos : 0 < 1 + (2 : ℝ) ^ (1 / 2 : ℝ) := by positivity
      have hinv_ge : (100 / 242 : ℝ) ≤ (1 + (2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
        rw [show (100 / 242 : ℝ) = (242 / 100 : ℝ)⁻¹ by norm_num]
        exact inv_anti₀ hden_pos (by linarith)
      have hexp_nonneg : 0 ≤ Real.exp (-(((2 : ℝ) ^ (1 / 2 : ℝ) - 1) / 1)) := Real.exp_nonneg _
      have hprod_ge : (1 / 4 : ℝ) ≤ (1 + (2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ *
          Real.exp (-(((2 : ℝ) ^ (1 / 2 : ℝ) - 1) / 1)) := by
        have hmul := mul_le_mul hinv_ge hexp_ge (by norm_num) (inv_nonneg.mpr hden_pos.le)
        linarith
      convert (show 1 + -1 * ((1 + (2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ *
          Real.exp (-(((2 : ℝ) ^ (1 / 2 : ℝ) - 1) / 1))) ≤ 3 / 4 by linarith) using 1
      norm_num
    have hspec := outageProb_secrecyOutageCapacity (N_t := 1) zero_lt_one zero_lt_one
      zero_lt_one zero_lt_one hε_lo.le hε_hi
    by_contra! hlt
    have hmono := strictMonoOn_outageProb_rate (N_t := 1) zero_lt_one zero_lt_one
      zero_lt_one zero_lt_one
    have hltG := hmono (mem_Ici.mpr hspec.1) (mem_Ici.mpr (by norm_num)) hlt
    change outageProb 1 1 1 1 (R_fn 1) 1 < outageProb 1 1 1 1 (1 / 2) 1 at hltG
    linarith [hspec.2, hG_half]
  have hobj_cont_8 : ContinuousOn obj (Icc (1 / 4 : ℝ) 8) := by
    refine (hR_cont.mono (Icc_subset_Ioi_iff (by norm_num : (1 / 4 : ℝ) ≤ 8) |>.mpr
      (by norm_num))).div
      (continuous_const.add continuous_id).continuousOn ?_
    intro P hP
    have := (mem_Icc.mp hP).1
    linarith
  obtain ⟨P_opt, hPopt_mem, hPopt_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (1 / 4 : ℝ) ≤ 8)) hobj_cont_8
  have hobj1 : (1 / 4 : ℝ) ≤ obj 1 := by
    dsimp only [obj]
    rw [secrecyEnergyEfficiency_apply]
    linarith
  have hobj1_le : obj 1 ≤ obj P_opt :=
    hPopt_max ⟨by norm_num, by norm_num⟩
  have hobj8_bound : obj 8 ≤ 2 / 9 := by
    have hR8 : R_fn 8 ≤ 2 := hR_le_two 8 (by norm_num)
    dsimp only [obj]
    rw [secrecyEnergyEfficiency_apply, div_le_div_iff₀ (by norm_num) (by norm_num)]
    linarith
  have hPopt_lt_8 : P_opt < 8 := by
    by_contra! hge8
    have hR8 : R_fn P_opt ≤ 2 := hR_le_two P_opt (by linarith)
    have hobj8 : obj P_opt ≤ 2 / 9 := by
      dsimp only [obj]
      rw [secrecyEnergyEfficiency_apply, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hR_quarter : R_fn (1 / 4) < 1 / 4 := by
    have hG_q : (3 / 4 : ℝ) < outageProb 1 1 1 1 (1 / 4) (1 / 4) := by
      rw [outageProb_apply]
      have hIcc : Finset.Icc 1 1 = {1} := rfl
      rw [hIcc, Finset.sum_singleton]
      simp only [Nat.choose_self, Nat.cast_one, pow_one, one_mul, one_div, div_one,
        one_pow, mul_one]
      have h2_ge : (1189 / 1000 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := by
        have hpow4 : (1189 / 1000 : ℝ) ^ (4 : ℕ) ≤ ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]
          norm_num
        exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow4
      have hexp_lt : Real.exp (-(((2 : ℝ) ^ (1 / 4 : ℝ) - 1) / (1 / 4))) ≤ 100 / 189 := by
        set u : ℝ := ((2 : ℝ) ^ (1 / 4 : ℝ) - 1) / (1 / 4)
        have hu_half : (1378 / 1000 : ℝ) ≤ Real.exp (u / 2) := by
          have h1 := Real.add_one_le_exp (u / 2)
          have h2 : (1378 / 1000 : ℝ) ≤ u / 2 + 1 := by dsimp [u]; linarith
          exact h2.trans h1
        have hexp_sq : Real.exp u = Real.exp (u / 2) ^ 2 := by
          rw [sq, ← Real.exp_add]
          ring_nf
        have hexp_ge : (189 / 100 : ℝ) ≤ Real.exp u := by
          rw [hexp_sq]
          nlinarith
        rw [Real.exp_neg, show (100 / 189 : ℝ) = (189 / 100 : ℝ)⁻¹ by norm_num]
        exact inv_anti₀ (by norm_num) hexp_ge
      have hden_pos : 0 < 1 + (2 : ℝ) ^ (1 / 4 : ℝ) := by positivity
      have hinv_le : (1 + (2 : ℝ) ^ (1 / 4 : ℝ))⁻¹ ≤ 1000 / 2189 := by
        rw [show (1000 / 2189 : ℝ) = (2189 / 1000 : ℝ)⁻¹ by norm_num]
        exact inv_anti₀ (by norm_num) (by linarith)
      have hinv_nonneg : 0 ≤ (1 + (2 : ℝ) ^ (1 / 4 : ℝ))⁻¹ := inv_nonneg.mpr hden_pos.le
      have hexp_nonneg : 0 ≤ Real.exp (-(((2 : ℝ) ^ (1 / 4 : ℝ) - 1) / (1 / 4))) :=
        Real.exp_nonneg _
      have hprod_lt : (1 + (2 : ℝ) ^ (1 / 4 : ℝ))⁻¹ *
          Real.exp (-(((2 : ℝ) ^ (1 / 4 : ℝ) - 1) / (1 / 4))) < 1 / 4 := by
        have hmul := mul_le_mul hinv_le hexp_lt hexp_nonneg (by norm_num)
        linarith
      convert (show (3 / 4 : ℝ) < 1 + -1 * ((1 + (2 : ℝ) ^ (1 / 4 : ℝ))⁻¹ *
          Real.exp (-(((2 : ℝ) ^ (1 / 4 : ℝ) - 1) / (1 / 4)))) by linarith) using 1
      norm_num
    have hG0q : outageProb 1 1 1 1 0 (1 / 4) ≤ 3 / 4 := by
      rw [outageProb_zero_indep_power 1 1 1 1 (1 / 4) 1]; exact hε_lo.le
    have hspec := outageProb_secrecyOutageCapacity (N_t := 1) zero_lt_one
      (by norm_num : (0 : ℝ) < 1 / 4) zero_lt_one zero_lt_one hG0q hε_hi
    by_contra! hge
    have hmono := strictMonoOn_outageProb_rate (N_t := 1) zero_lt_one
      (by norm_num : (0 : ℝ) < 1 / 4) zero_lt_one zero_lt_one
    have hleG := hmono.monotoneOn (mem_Ici.mpr (by norm_num)) (mem_Ici.mpr hspec.1) hge
    change outageProb 1 1 1 1 (1 / 4) (1 / 4) ≤ outageProb 1 1 1 1 (R_fn (1 / 4)) (1 / 4) at hleG
    linarith [hspec.2, hG_q]
  have hPopt_gt_quarter : (1 / 4 : ℝ) < P_opt := by
    refine lt_of_le_of_ne (mem_Icc.mp hPopt_mem).1 ?_
    intro heq
    have hobj_q : obj P_opt < 1 / 4 := by
      rw [← heq]
      dsimp only [obj]
      rw [secrecyEnergyEfficiency_apply, div_lt_div_iff₀ (by norm_num) (by norm_num)]
      linarith
    linarith
  have hloc_max : IsLocalMax obj P_opt := by
    have hnhds : Icc (1 / 4 : ℝ) 8 ∈ 𝓝 P_opt :=
      Icc_mem_nhds hPopt_gt_quarter hPopt_lt_8
    exact Filter.eventually_of_mem hnhds fun P hP ↦ hPopt_max hP
  let P_fn : ℝ → ℝ := singleAntennaPowerOfRate 1 1 1 (3 / 4)
  have hP_pos : 0 < P_opt := by linarith
  have hG0_opt : outageProb 1 1 1 1 0 P_opt ≤ 3 / 4 := by
    rw [outageProb_zero_indep_power 1 1 1 1 P_opt 1]; exact hε_lo.le
  have hspec_opt := outageProb_secrecyOutageCapacity (N_t := 1) zero_lt_one hP_pos
    zero_lt_one zero_lt_one hG0_opt hε_hi
  have hR_opt_pos : 0 < R_fn P_opt := by
    refine lt_of_le_of_ne hspec_opt.1 ?_
    intro h0
    have hGeq : outageProb 1 1 1 1 (R_fn P_opt) P_opt = 3 / 4 := hspec_opt.2
    rw [← h0, outageProb_zero_indep_power 1 1 1 1 P_opt 1, hG0] at hGeq
    norm_num at hGeq
  have hlog_opt : Real.log (1 + (1 ^ 2 / 1 ^ 2) * (2 : ℝ) ^ (R_fn P_opt / 1)) <
      -Real.log (1 - (3 / 4 : ℝ)) := by
    have hG_eq : outageProb 1 1 1 1 (R_fn P_opt) P_opt = 3 / 4 := hspec_opt.2
    rw [outageProb_apply] at hG_eq
    have hIcc : Finset.Icc 1 1 = {1} := rfl
    rw [hIcc, Finset.sum_singleton] at hG_eq
    simp only [Nat.choose_self, Nat.cast_one, pow_one, one_mul, one_div, div_one,
      one_pow, mul_one] at hG_eq
    set a : ℝ := (2 : ℝ) ^ R_fn P_opt
    have ha_gt1 : 1 < a := Real.one_lt_rpow (by norm_num) hR_opt_pos
    have hexp_lt1 : Real.exp (-((a - 1) / P_opt)) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos (by linarith) hP_pos))
    have hden_pos : 0 < 1 + a := by linarith
    have hinv_gt : (1 / 4 : ℝ) < (1 + a)⁻¹ := by
      have hinv_pos : 0 < (1 + a)⁻¹ := inv_pos.mpr hden_pos
      nlinarith
    have ha_lt3 : 1 + a < 4 := by
      rw [one_div, inv_lt_inv₀ (by norm_num : (0 : ℝ) < 4) hden_pos] at hinv_gt
      linarith
    have hlog_lt : Real.log (1 + a) < Real.log 4 := Real.log_lt_log hden_pos ha_lt3
    have hlog4 : -Real.log (1 - (3 / 4 : ℝ)) = Real.log 4 := by
      have : (1 - (3 / 4 : ℝ))⁻¹ = 4 := by norm_num
      rw [← Real.log_inv, this]
    simpa [a] using hlog_lt.trans_eq hlog4.symm
  let c : ℝ := -Real.log (1 - (3 / 4 : ℝ))
  let a0 : ℝ := (2 : ℝ) ^ (R_fn P_opt)
  let g0 : ℝ := c - Real.log (1 + a0)
  have hg0_pos : 0 < g0 := by
    dsimp [g0, c, a0]
    simpa using sub_pos.mpr hlog_opt
  let p_deriv : ℝ :=
    ((Real.log 2 * a0) * g0 - (a0 - 1) * (-(a0 * Real.log 2) / (1 + a0))) / g0 ^ 2
  have hp_deriv_pos : 0 < p_deriv := by
    have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have ha0_gt1 : 1 < a0 := Real.one_lt_rpow (by norm_num) hR_opt_pos
    have h1a0 : 0 < 1 + a0 := by linarith
    dsimp [p_deriv]
    refine div_pos ?_ (sq_pos_of_pos hg0_pos)
    have ht1 : 0 < (Real.log 2 * a0) * g0 := by positivity
    have ht2 : 0 < (a0 - 1) * (a0 * Real.log 2 / (1 + a0)) := by positivity
    rw [neg_div]
    linarith
  have hP_hasDeriv : HasDerivAt P_fn p_deriv (R_fn P_opt) := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (2 : ℝ) ^ x - 1) (a0 * Real.log 2) (R_fn P_opt) := by
      simpa [a0, mul_comm] using
        ((hasDerivAt_id (R_fn P_opt)).const_rpow (by norm_num : (0 : ℝ) < 2)).sub_const 1
    have h2 : HasDerivAt (fun x : ℝ ↦ c - Real.log (1 + (2 : ℝ) ^ x))
        (-(a0 * Real.log 2 / (1 + a0))) (R_fn P_opt) := by
      have ha : HasDerivAt (fun x : ℝ ↦ 1 + (2 : ℝ) ^ x) (a0 * Real.log 2) (R_fn P_opt) := by
        simpa [a0, mul_comm] using
          ((hasDerivAt_id (R_fn P_opt)).const_rpow (by norm_num : (0 : ℝ) < 2)).const_add 1
      have hl := ha.log (by positivity : 1 + a0 ≠ 0)
      simpa [c] using hl.const_sub c
    have hdiv := h1.div h2 hg0_pos.ne'
    have hfun : P_fn = fun x : ℝ ↦ ((2 : ℝ) ^ x - 1) / (c - Real.log (1 + (2 : ℝ) ^ x)) := by
      ext x
      simp [P_fn, singleAntennaPowerOfRate, c]
    rw [hfun]
    convert hdiv using 1
    dsimp [p_deriv, g0]
    ring
  have hR_hasDeriv : HasDerivAt R_fn p_deriv⁻¹ P_opt := by
    refine HasDerivAt.of_local_left_inverse
      (hR_cont.continuousAt (Ioi_mem_nhds hP_pos))
      hP_hasDeriv hp_deriv_pos.ne' ?_
    filter_upwards [Ioi_mem_nhds hP_pos] with P hP
    have hP' : 0 < P := mem_Ioi.mp hP
    have hG0' : outageProb 1 1 1 1 0 P ≤ 3 / 4 := by
      rw [outageProb_zero_indep_power 1 1 1 1 P 1]; exact hε_lo.le
    have hspec' := outageProb_secrecyOutageCapacity (N_t := 1) zero_lt_one hP'
      zero_lt_one zero_lt_one hG0' hε_hi
    have hR' : 0 < R_fn P := by
      refine lt_of_le_of_ne hspec'.1 ?_
      intro h0
      have hGeq : outageProb 1 1 1 1 (R_fn P) P = 3 / 4 := hspec'.2
      rw [← h0, outageProb_zero_indep_power 1 1 1 1 P 1, hG0] at hGeq
      norm_num at hGeq
    exact singleAntennaPowerOfRate_eq_of_outageProb_eq zero_lt_one hP' zero_lt_one zero_lt_one
      hR' hspec'.2
  have hobj_deriv : HasDerivAt obj
      ((p_deriv⁻¹ * (1 + P_opt) - R_fn P_opt * 1) / (1 + P_opt) ^ 2) P_opt := by
    have hden : HasDerivAt (fun P : ℝ ↦ 1 + P) 1 P_opt := by
      simpa using (hasDerivAt_id P_opt).const_add 1
    exact hR_hasDeriv.div hden (by linarith)
  have hobj_zero : (p_deriv⁻¹ * (1 + P_opt) - R_fn P_opt * 1) / (1 + P_opt) ^ 2 = 0 :=
    hobj_deriv.deriv.symm.trans hloc_max.deriv_eq_zero
  have hstat : p_deriv⁻¹ - secrecyEnergyEfficiency (R_fn P_opt) 1 P_opt = 0 := by
    have hnum : p_deriv⁻¹ * (1 + P_opt) - R_fn P_opt = 0 := by
      have hd2 : (1 + P_opt) ^ 2 ≠ 0 := by positivity
      have := (div_eq_zero_iff.mp hobj_zero).resolve_right hd2
      linarith
    simp only [secrecyEnergyEfficiency_apply]
    have hd1 : 1 + P_opt ≠ 0 := by linarith
    field_simp [hd1, hp_deriv_pos.ne']
    nlinarith [inv_mul_cancel₀ hp_deriv_pos.ne']
  have hfeas_opt : isFeasiblePower 1 1 1 1 (3 / 4) 0 8 P_opt :=
    (isFeasiblePower_iff 1 1 1 1 (3 / 4) 0 8 P_opt).mpr
      ⟨hP_pos, hPopt_lt_8.le, hG0_opt, hspec_opt.1⟩
  have hkkt := kkt_stationarity_sufficient hconc.concaveOn hfeas_opt
    (P_0 := 1) (q_star := secrecyEnergyEfficiency (R_fn P_opt) 1 P_opt) (mu := 0) (nu := 0)
    le_rfl le_rfl hR_hasDeriv (by linarith) (by simp) (by simp)
  have hstrict_8 : secrecyEnergyEfficiency (R_fn 8) 1 8 <
      secrecyEnergyEfficiency (R_fn P_opt) 1 P_opt := by
    change obj 8 < obj P_opt
    linarith [hobj8_bound, hobj1, hobj1_le]
  refine ⟨P_opt, secrecyEnergyEfficiency (R_fn P_opt) 1 P_opt, p_deriv⁻¹,
    hfeas_opt, hPopt_lt_8, hconc, hR_hasDeriv, hstat, hstrict_8, fun P hP ↦ ?_⟩
  have hle := hkkt.2 P hP
  have hP_pos_i : 0 < P := ((isFeasiblePower_iff 1 1 1 1 (3 / 4) 0 8 P).mp hP).1
  simp only [dinkelbachObj_apply, secrecyEnergyEfficiency_apply] at hle ⊢
  have hden : 0 < 1 + P := by linarith
  have hrhs : secrecyOutageCapacity 1 1 1 1 (3 / 4) P_opt -
      R_fn P_opt / (1 + P_opt) * (1 + P_opt) = 0 := by
    change R_fn P_opt - R_fn P_opt / (1 + P_opt) * (1 + P_opt) = 0
    rw [div_mul_cancel₀ _ (by linarith)]
    ring
  exact (div_le_iff₀ hden).mpr (by linarith)

/-- Section IV numerical counterexample (`Energy-Efficient_Physical_Layer_Security.tex:365`, `383`):
under the literally printed parameters $N_t = 4$, $W = 10\text{ KHz}$, $C_{\min} = 0.8\text{ Kb/s}$,
$P_0 = 0.5\text{ W}$, $P_{\max} = 10\text{ W}$, $\alpha_s^2 = 1$,
$\rho = \alpha_e^2 / \alpha_s^2 = 0.25$ ($\alpha_e = 1/2$), and $\varepsilon = 0.05$, problem $J_1$
is strictly feasible and achieves positive secrecy energy efficiency (contra the prose claim that
secrecy energy efficiency reduces to zero at $\rho = 0.25$ due to no nonzero feasible secrecy
outage capacity; Figs. 2–3 instead correspond to $C_{\min} = 8\text{ Kb/s}$, verified in
`sectionIV_infeasible_Cmin_8`). -/
theorem sectionIV_counterexample_Cmin_0_8 :
    ∃ (R_sec P : ℝ),
      isFeasibleJ1 4 10 1 (1 / 2) (1 / 20) (4 / 5) 10 R_sec P ∧
      0 < secrecyEnergyEfficiency R_sec (1 / 2) P := by
  refine ⟨4 / 5, 10, (isFeasibleJ1_iff 4 10 1 (1 / 2) (1 / 20) (4 / 5) 10 (4 / 5) 10).mpr
    ⟨by norm_num, le_rfl, by norm_num, ?_, le_rfl⟩, ?_⟩
  · rw [outageProb_apply]
    have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
    rw [hIcc]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
    set a : ℝ := (2 : ℝ) ^ ((4 / 5 : ℝ) / 10)
    have ha_ge1 : 1 ≤ a := Real.one_le_rpow (by norm_num) (by norm_num)
    have ha_le : a ≤ 106 / 100 := by
      have hpow25 : a ^ (25 : ℕ) ≤ (106 / 100 : ℝ) ^ (25 : ℕ) := by
        have ha25 : a ^ (25 : ℕ) = 4 := by
          dsimp [a]
          rw [← Real.rpow_natCast ((2 : ℝ) ^ ((4 / 5 : ℝ) / 10)) 25,
            ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [ha25]
        norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hpow25
    have hexp_lo : ∀ n : ℕ, 1 - (n : ℝ) * (a - 1) / 10 ≤
        Real.exp (-((n : ℝ) * (a - 1) / (10 * (1 : ℝ) ^ 2))) := by
      intro n
      have h1 := Real.add_one_le_exp (-((n : ℝ) * (a - 1) / (10 * (1 : ℝ) ^ 2)))
      linarith
    have he1_lo : 1 - (1 : ℝ) * (a - 1) / 10 ≤
        Real.exp (-((1 : ℝ) * (a - 1) / (10 * (1 : ℝ) ^ 2))) := by
      simpa using hexp_lo 1
    have he3_lo : 1 - (3 : ℝ) * (a - 1) / 10 ≤
        Real.exp (-((3 : ℝ) * (a - 1) / (10 * (1 : ℝ) ^ 2))) := by
      simpa using hexp_lo 3
    have hd1_hi : 1 + (1 : ℝ) * a * ((1 / 2 : ℝ) ^ 2 / 1 ^ 2) ≤ 127 / 100 := by linarith
    have hd3_hi : 1 + (3 : ℝ) * a * ((1 / 2 : ℝ) ^ 2 / 1 ^ 2) ≤ 180 / 100 := by linarith
    have hinv1_lo : 100 / 127 ≤ 1 / (1 + (1 : ℝ) * a * ((1 / 2 : ℝ) ^ 2 / 1 ^ 2)) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    have hinv3_lo : 100 / 180 ≤ 1 / (1 + (3 : ℝ) * a * ((1 / 2 : ℝ) ^ 2 / 1 ^ 2)) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    have he1_num : 994 / 1000 ≤ Real.exp (-((1 : ℝ) * (a - 1) / (10 * (1 : ℝ) ^ 2))) := by
      have : (994 / 1000 : ℝ) ≤ 1 - (1 : ℝ) * (a - 1) / 10 := by linarith
      exact this.trans he1_lo
    have he3_num : 982 / 1000 ≤ Real.exp (-((3 : ℝ) * (a - 1) / (10 * (1 : ℝ) ^ 2))) := by
      have : (982 / 1000 : ℝ) ≤ 1 - (3 : ℝ) * (a - 1) / 10 := by linarith
      exact this.trans he3_lo
    have he2_nonneg : 0 ≤ Real.exp (-((2 : ℝ) * (a - 1) / (10 * (1 : ℝ) ^ 2))) :=
      Real.exp_nonneg _
    have he4_nonneg : 0 ≤ Real.exp (-((4 : ℝ) * (a - 1) / (10 * (1 : ℝ) ^ 2))) :=
      Real.exp_nonneg _
    have hc1 : Nat.choose 4 1 = 4 := by decide
    have hc2 : Nat.choose 4 2 = 6 := by decide
    have hc3 : Nat.choose 4 3 = 4 := by decide
    have hc4 : Nat.choose 4 4 = 1 := by decide
    simp only [hc1, hc2, hc3, hc4, Nat.cast_ofNat]
    have ha_ge : (1057 / 1000 : ℝ) ≤ a := by
      have hpow25 : (1057 / 1000 : ℝ) ^ (25 : ℕ) ≤ a ^ (25 : ℕ) := by
        have ha25 : a ^ (25 : ℕ) = 4 := by
          dsimp [a]
          rw [← Real.rpow_natCast ((2 : ℝ) ^ ((4 / 5 : ℝ) / 10)) 25,
            ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [ha25]
        norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num) (by linarith) hpow25
    have hinv2_hi' : 1 / (1 + (2 : ℝ) * a * ((1 / 2 : ℝ) ^ 2 / 1 ^ 2)) ≤ 2000 / 3057 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hinv4_hi' : 1 / (1 + (4 : ℝ) * a * ((1 / 2 : ℝ) ^ 2 / 1 ^ 2)) ≤ 1000 / 2057 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have he2_hi' : Real.exp (-((2 : ℝ) * (a - 1) / (10 * (1 : ℝ) ^ 2))) ≤ 10000 / 10114 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith [Real.add_one_le_exp ((2 : ℝ) * (a - 1) / (10 * (1 : ℝ) ^ 2))]
    have he4_hi' : Real.exp (-((4 : ℝ) * (a - 1) / (10 * (1 : ℝ) ^ 2))) ≤ 10000 / 10228 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith [Real.add_one_le_exp ((4 : ℝ) * (a - 1) / (10 * (1 : ℝ) ^ 2))]
    have hinv1_nonneg : 0 ≤ 1 / (1 + (1 : ℝ) * a * ((1 / 2 : ℝ) ^ 2 / 1 ^ 2)) :=
      div_nonneg zero_le_one (by linarith)
    have hinv3_nonneg : 0 ≤ 1 / (1 + (3 : ℝ) * a * ((1 / 2 : ℝ) ^ 2 / 1 ^ 2)) :=
      div_nonneg zero_le_one (by linarith)
    have hp1 : (100 / 127 : ℝ) * (994 / 1000) ≤
        (1 / (1 + (1 : ℝ) * a * ((1 / 2 : ℝ) ^ 2 / 1 ^ 2))) *
          Real.exp (-((1 : ℝ) * (a - 1) / (10 * (1 : ℝ) ^ 2))) :=
      mul_le_mul hinv1_lo he1_num (by norm_num) hinv1_nonneg
    have hp2 : (1 / (1 + (2 : ℝ) * a * ((1 / 2 : ℝ) ^ 2 / 1 ^ 2))) *
        Real.exp (-((2 : ℝ) * (a - 1) / (10 * (1 : ℝ) ^ 2))) ≤
        (2000 / 3057 : ℝ) * (10000 / 10114) :=
      mul_le_mul hinv2_hi' he2_hi' he2_nonneg (by norm_num)
    have hp3 : (100 / 180 : ℝ) * (982 / 1000) ≤
        (1 / (1 + (3 : ℝ) * a * ((1 / 2 : ℝ) ^ 2 / 1 ^ 2))) *
          Real.exp (-((3 : ℝ) * (a - 1) / (10 * (1 : ℝ) ^ 2))) :=
      mul_le_mul hinv3_lo he3_num (by norm_num) hinv3_nonneg
    have hp4 : (1 / (1 + (4 : ℝ) * a * ((1 / 2 : ℝ) ^ 2 / 1 ^ 2))) *
        Real.exp (-((4 : ℝ) * (a - 1) / (10 * (1 : ℝ) ^ 2))) ≤
        (1000 / 2057 : ℝ) * (10000 / 10228) :=
      mul_le_mul hinv4_hi' he4_hi' he4_nonneg (by norm_num)
    linarith
  · simp only [secrecyEnergyEfficiency_apply]
    norm_num

private lemma exp_neg_le_of_le {u u_lo : ℝ} (hu_lo : 0 ≤ u_lo) (hle : u_lo ≤ u) :
    Real.exp (-u) ≤ ((1 + u_lo / 10) ^ (10 : ℕ))⁻¹ := by
  have h1 : 1 + u_lo / 10 ≤ Real.exp (u / 10) :=
    (show 1 + u_lo / 10 ≤ u / 10 + 1 by linarith).trans (Real.add_one_le_exp (u / 10))
  have hpow : (1 + u_lo / 10) ^ (10 : ℕ) ≤ Real.exp u := by
    calc
      (1 + u_lo / 10) ^ (10 : ℕ) ≤ (Real.exp (u / 10)) ^ (10 : ℕ) :=
        pow_le_pow_left₀ (by positivity) h1 10
      _ = Real.exp u := by rw [← Real.exp_nat_mul]; ring_nf
  rw [Real.exp_neg]
  exact inv_anti₀ (by positivity) hpow

private lemma exp_neg_ge_of_le {u u_hi : ℝ} (hle : u ≤ u_hi) (h10 : u_hi ≤ 10) :
    (1 - u_hi / 10) ^ (10 : ℕ) ≤ Real.exp (-u) := by
  have h1 : 1 - u_hi / 10 ≤ Real.exp (-(u / 10)) :=
    (show 1 - u_hi / 10 ≤ -(u / 10) + 1 by linarith).trans (Real.add_one_le_exp (-(u / 10)))
  calc
    (1 - u_hi / 10) ^ (10 : ℕ) ≤ (Real.exp (-(u / 10))) ^ (10 : ℕ) :=
      pow_le_pow_left₀ (by linarith) h1 10
    _ = Real.exp (-u) := by rw [← Real.exp_nat_mul]; ring_nf

/-- Repaired Section IV infeasibility at $\rho = 0.25$ under $C_{\min} = 8\text{ Kb/s}$
(`Energy-Efficient_Physical_Layer_Security.tex:383`–`385`, Figs. 2–3): with $N_t = 4$,
$W = 10\text{ KHz}$, $C_{\min} = 8\text{ Kb/s}$, $P_{\max} = 10\text{ W}$, $\alpha_s = 1$,
$\alpha_e = 1/2$ ($\rho = 0.25$), and $\varepsilon = 0.05$, problem $J_1$ admits no feasible
solution because $G(8, 10) \approx 0.0602 > 0.05$. -/
theorem sectionIV_infeasible_Cmin_8 :
    ¬ ∃ (R_sec P : ℝ), isFeasibleJ1 4 10 1 (1 / 2) (1 / 20) 8 10 R_sec P := by
  rw [isFeasibleJ1_iff_outageProb_le (by norm_num) zero_lt_one (by norm_num)
    (by norm_num) (by norm_num) (by norm_num), not_le]
  rw [outageProb_apply]
  have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [hIcc]
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  set a : ℝ := (2 : ℝ) ^ ((8 : ℝ) / 10)
  have ha5 : a ^ (5 : ℕ) = 16 := by
    dsimp [a]
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((8 : ℝ) / 10)) 5, ← Real.rpow_mul (by norm_num)]
    norm_num
  have ha_pos : 0 ≤ a := Real.rpow_nonneg (by norm_num) _
  have ha_ge : (17411 / 10000 : ℝ) ≤ a := by
    refine le_of_pow_le_pow_left₀ (by norm_num) ha_pos (n := 5) ?_
    rw [ha5]; norm_num
  have ha_le : a ≤ 17412 / 10000 := by
    refine le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) (n := 5) ?_
    rw [ha5]; norm_num
  have hc1 : Nat.choose 4 1 = 4 := by decide
  have hc2 : Nat.choose 4 2 = 6 := by decide
  have hc3 : Nat.choose 4 3 = 4 := by decide
  have hc4 : Nat.choose 4 4 = 1 := by decide
  simp only [hc1, hc2, hc3, hc4, Nat.cast_ofNat]
  have he1_hi : Real.exp (-((1 : ℝ) * (a - 1) / (10 * (1 : ℝ) ^ 2))) ≤ 92883 / 100000 := by
    refine (exp_neg_le_of_le (u_lo := 7411 / 100000) (by norm_num) (by linarith)).trans ?_
    norm_num
  have he3_hi : Real.exp (-((3 : ℝ) * (a - 1) / (10 * (1 : ℝ) ^ 2))) ≤ 80261 / 100000 := by
    refine (exp_neg_le_of_le (u_lo := 22233 / 100000) (by norm_num) (by linarith)).trans ?_
    norm_num
  have he2_lo : (43063 / 50000 : ℝ) ≤ Real.exp (-((2 : ℝ) * (a - 1) / (10 * (1 : ℝ) ^ 2))) := by
    refine (show (43063 / 50000 : ℝ) ≤ (1 - (14824 / 100000) / 10) ^ (10 : ℕ) by norm_num).trans ?_
    exact exp_neg_ge_of_le (by linarith) (by norm_num)
  have he4_lo : (7401 / 10000 : ℝ) ≤ Real.exp (-((4 : ℝ) * (a - 1) / (10 * (1 : ℝ) ^ 2))) := by
    refine (show (7401 / 10000 : ℝ) ≤ (1 - (29648 / 100000) / 10) ^ (10 : ℕ) by norm_num).trans ?_
    exact exp_neg_ge_of_le (by linarith) (by norm_num)
  have hinv1_hi : 1 / (1 + (1 : ℝ) * a * ((1 / 2 : ℝ) ^ 2 / 1 ^ 2)) ≤ 40000 / 57411 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hinv3_hi : 1 / (1 + (3 : ℝ) * a * ((1 / 2 : ℝ) ^ 2 / 1 ^ 2)) ≤ 40000 / 92233 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hinv2_lo : 40000 / 74824 ≤ 1 / (1 + (2 : ℝ) * a * ((1 / 2 : ℝ) ^ 2 / 1 ^ 2)) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hinv4_lo : 10000 / 27412 ≤ 1 / (1 + (4 : ℝ) * a * ((1 / 2 : ℝ) ^ 2 / 1 ^ 2)) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have he1_nn : 0 ≤ Real.exp (-((1 : ℝ) * (a - 1) / (10 * (1 : ℝ) ^ 2))) := Real.exp_nonneg _
  have he3_nn : 0 ≤ Real.exp (-((3 : ℝ) * (a - 1) / (10 * (1 : ℝ) ^ 2))) := Real.exp_nonneg _
  have hi2_nn : 0 ≤ 1 / (1 + (2 : ℝ) * a * ((1 / 2 : ℝ) ^ 2 / 1 ^ 2)) :=
    div_nonneg zero_le_one (by linarith)
  have hi4_nn : 0 ≤ 1 / (1 + (4 : ℝ) * a * ((1 / 2 : ℝ) ^ 2 / 1 ^ 2)) :=
    div_nonneg zero_le_one (by linarith)
  have hp1 : (1 / (1 + (1 : ℝ) * a * ((1 / 2 : ℝ) ^ 2 / 1 ^ 2))) *
      Real.exp (-((1 : ℝ) * (a - 1) / (10 * (1 : ℝ) ^ 2))) ≤
      (40000 / 57411 : ℝ) * (92883 / 100000) :=
    mul_le_mul hinv1_hi he1_hi he1_nn (by norm_num)
  have hp3 : (1 / (1 + (3 : ℝ) * a * ((1 / 2 : ℝ) ^ 2 / 1 ^ 2))) *
      Real.exp (-((3 : ℝ) * (a - 1) / (10 * (1 : ℝ) ^ 2))) ≤
      (40000 / 92233 : ℝ) * (80261 / 100000) :=
    mul_le_mul hinv3_hi he3_hi he3_nn (by norm_num)
  have hp2 : (40000 / 74824 : ℝ) * (43063 / 50000) ≤
      (1 / (1 + (2 : ℝ) * a * ((1 / 2 : ℝ) ^ 2 / 1 ^ 2))) *
        Real.exp (-((2 : ℝ) * (a - 1) / (10 * (1 : ℝ) ^ 2))) :=
    mul_le_mul hinv2_lo he2_lo (by norm_num) hi2_nn
  have hp4 : (10000 / 27412 : ℝ) * (7401 / 10000) ≤
      (1 / (1 + (4 : ℝ) * a * ((1 / 2 : ℝ) ^ 2 / 1 ^ 2))) *
        Real.exp (-((4 : ℝ) * (a - 1) / (10 * (1 : ℝ) ^ 2))) :=
    mul_le_mul hinv4_lo he4_lo (by norm_num) hi4_nn
  linarith

end NonVacuityAndNumericalCheck

end Papers.arxiv_1302_4805
