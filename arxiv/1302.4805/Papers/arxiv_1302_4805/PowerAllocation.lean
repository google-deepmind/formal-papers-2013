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

public import Mathlib.Analysis.Convex.Deriv
public import Papers.arxiv_1302_4805.OutageCapacity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic

/-!
# Energy-Efficient Power Allocation via Fractional Programming and Dinkelbach Iteration

Formalizes Section III (`\label{eqn14}`–`\label{eqn25}` and Algorithm 1) of Xiaoming Chen and
Lei Lei, *Energy-Efficient Optimization for Physical Layer Security in Multi-Antenna Downlink
Networks with QoS Guarantee* (`arXiv:1302.4805v1`).

## Main declarations

- `secrecyEnergyEfficiency`: secrecy energy efficiency $R_{sec} / (P_0 + P)$.
- `isFeasibleJ1`, `isFeasiblePower`: feasible sets of $J_1$ (`\label{eqn15}`–`\label{eqn17}`).
- `secrecyOutageCapacity_improves_feasible`, `outageProb_eq_eps_of_isMax_J1`,
  `isFeasibleJ1_iff_outageProb_le`: outage-constraint binding $G(R_{sec}, P) = \varepsilon$ at
  any maximizer and exact feasibility criterion.
- `dinkelbachObj`, `dinkelbach_eq_zero_iff`: Dinkelbach transformed objective $J_2$
  (`\label{eqn18}`–`\label{eqn20}`) and equivalence with $J_1$.
- `strictConcaveOn_secrecyOutageCapacity`, `strictConcaveOn_secrecyOutageCapacity_one`,
  `strictConcaveOn_dinkelbachObj`, `convex_isFeasiblePower`, `unique_maximizer_J2`: strict
  concavity of $P \mapsto G^{-1}(\varepsilon, P)$ for **every** multi-antenna count $N_t \ge 1$,
  convexity of the feasible region of $J_2$, and uniqueness of its global maximizer.
- `powerAllocLagrangian`, `powerAllocDualFun`, `convexOn_powerAllocDualFun`, `weak_duality_J2`,
  `strong_duality_J2`, `kkt_stationarity_sufficient`, `kkt_stationarity_sufficient_multiAntenna`,
  `kkt_stationarity_necessary`: Lagrangian, dual problem,
  weak/strong duality, and KKT stationarity.
- `dualStepMu`, `dualStepNu`, `dualFun_subgradient_ineq`, `dual_subgradient_step_sq_le`: projected
  dual subgradient updates (`\label{eqn24}`–`\label{eqn25}`).
- `dinkelbachUpdate`, `dinkelbachUpdate_strict_mono`, `dinkelbach_suboptimality_bound`,
  `dinkelbach_finite_termination`: Algorithm 1 outer-loop monotonicity, suboptimality guarantee,
  and finite-step termination.

## Source correspondence

- `\label{eqn14}`–`\label{eqn17}`: `secrecyEnergyEfficiency`, `isFeasibleJ1`, `isFeasiblePower`,
  `secrecyOutageCapacity_improves_feasible`, `outageProb_eq_eps_of_isMax_J1`,
  `isFeasibleJ1_iff_outageProb_le`.
- `\label{eqn18}`–`\label{eqn20}`: `dinkelbachObj`, `dinkelbach_eq_zero_iff`,
  `strictConcaveOn_secrecyOutageCapacity`, `strictConcaveOn_dinkelbachObj`,
  `convex_isFeasiblePower`, `unique_maximizer_J2`.
- `\label{eqn21}`–`\label{eqn23}`: `powerAllocLagrangian`, `powerAllocDualFun`,
  `convexOn_powerAllocDualFun`, `weak_duality_J2`, `strong_duality_J2`,
  `kkt_stationarity_sufficient`, `kkt_stationarity_sufficient_multiAntenna`,
  `kkt_stationarity_necessary`.
- `\label{eqn24}`–`\label{eqn25}`: `dualStepMu`, `dualStepNu`, `dualFun_subgradient_ineq`,
  `dual_subgradient_step_sq_le`.
- `Algorithm 1`: `dinkelbachUpdate`, `dinkelbachUpdate_strict_mono`,
  `dinkelbach_suboptimality_bound`, `dinkelbach_finite_termination`.

## Formalization Notes

None (see `Papers.arxiv_1302_4805.NumericalResults` for Section IV numerical verification).
-/

public section

namespace Papers.arxiv_1302_4805

open MeasureTheory Set Filter
open scoped Topology ENNReal

section FractionalProblemJ1

/-- Secrecy energy efficiency $\eta_{EE}(R_{sec}, P) = R_{sec} / (P_0 + P)$ in bits per Joule. -/
@[expose] noncomputable def secrecyEnergyEfficiency (R_sec P_0 P : ℝ) : ℝ :=
  R_sec / (P_0 + P)

lemma secrecyEnergyEfficiency_def :
    @secrecyEnergyEfficiency = fun R_sec P_0 P ↦ R_sec / (P_0 + P) := rfl

@[simp]
lemma secrecyEnergyEfficiency_apply (R_sec P_0 P : ℝ) :
    secrecyEnergyEfficiency R_sec P_0 P = R_sec / (P_0 + P) := rfl

/-- Feasibility predicate for the original joint optimization problem $J_1$
(`\label{eqn15}`–`\label{eqn17}`) over $(R_{sec}, P)$ with $R_{sec} \ge 0$ and $P > 0$. -/
def isFeasibleJ1 (N_t : ℕ) (W_bw α_s α_e ε C_min P_max R_sec P : ℝ) : Prop :=
  0 < P ∧ P ≤ P_max ∧ 0 ≤ R_sec ∧
    outageProb N_t W_bw α_s α_e R_sec P ≤ ε ∧ C_min ≤ R_sec

@[simp]
lemma isFeasibleJ1_iff (N_t : ℕ) (W_bw α_s α_e ε C_min P_max R_sec P : ℝ) :
    isFeasibleJ1 N_t W_bw α_s α_e ε C_min P_max R_sec P ↔
      0 < P ∧ P ≤ P_max ∧ 0 ≤ R_sec ∧
        outageProb N_t W_bw α_s α_e R_sec P ≤ ε ∧ C_min ≤ R_sec := Iff.rfl

/-- Reduced power-only feasible set $S = \{P \in (0, P_{\max}] \mid G(0, P) \le \varepsilon \wedge
C_{\min} \le G^{-1}(\varepsilon, P)\}$ obtained by eliminating $R_{sec} = G^{-1}(\varepsilon, P)$
(`\label{eqn19}`–`\label{eqn20}`). -/
def isFeasiblePower (N_t : ℕ) (W_bw α_s α_e ε C_min P_max P : ℝ) : Prop :=
  0 < P ∧ P ≤ P_max ∧ outageProb N_t W_bw α_s α_e 0 P ≤ ε ∧
    C_min ≤ secrecyOutageCapacity N_t W_bw α_s α_e ε P

@[simp]
lemma isFeasiblePower_iff (N_t : ℕ) (W_bw α_s α_e ε C_min P_max P : ℝ) :
    isFeasiblePower N_t W_bw α_s α_e ε C_min P_max P ↔
      0 < P ∧ P ≤ P_max ∧ outageProb N_t W_bw α_s α_e 0 P ≤ ε ∧
        C_min ≤ secrecyOutageCapacity N_t W_bw α_s α_e ε P := Iff.rfl

/-- Bindingness of the outage probability constraint: for any feasible
$(R_{sec}, P)$ of $J_1$, replacing $R_{sec}$ by $G^{-1}(\varepsilon, P)$ preserves feasibility
and does not decrease secrecy energy efficiency. -/
theorem secrecyOutageCapacity_improves_feasible {N_t : ℕ} [NeZero N_t]
    {W_bw α_s α_e ε C_min P_0 P_max R_sec P : ℝ}
    (hWbw : 0 < W_bw) (hαs : 0 < α_s) (hαe : 0 < α_e) (hP0 : 0 ≤ P_0) (hε_hi : ε < 1)
    (hfeas : isFeasibleJ1 N_t W_bw α_s α_e ε C_min P_max R_sec P) :
    isFeasiblePower N_t W_bw α_s α_e ε C_min P_max P ∧
      R_sec ≤ secrecyOutageCapacity N_t W_bw α_s α_e ε P ∧
      secrecyEnergyEfficiency R_sec P_0 P ≤
        secrecyEnergyEfficiency (secrecyOutageCapacity N_t W_bw α_s α_e ε P) P_0 P := by
  rcases hfeas with ⟨hP_pos, hP_max, hR0, hG_le, hC_le⟩
  have hmono := strictMonoOn_outageProb_rate (N_t := N_t) hWbw hP_pos hαs hαe
  have hG0_le : outageProb N_t W_bw α_s α_e 0 P ≤ ε :=
    (hmono.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hR0) hR0).trans hG_le
  have hspec := outageProb_secrecyOutageCapacity (N_t := N_t) hWbw hP_pos hαs hαe hG0_le hε_hi
  have hR_le : R_sec ≤ secrecyOutageCapacity N_t W_bw α_s α_e ε P := by
    by_contra! hgt
    have hlt := hmono (mem_Ici.mpr hspec.1) (mem_Ici.mpr hR0) hgt
    linarith [hspec.2, hG_le]
  have hden_pos : 0 < P_0 + P := by linarith
  refine ⟨⟨hP_pos, hP_max, hG0_le, hC_le.trans hR_le⟩, hR_le, ?_⟩
  simp only [secrecyEnergyEfficiency_apply]
  exact div_le_div_of_nonneg_right hR_le hden_pos.le

/-- Any global maximizer $(R_{sec}^\star, P^\star)$ of $J_1$ binds the secrecy outage constraint
with equality $G(R_{sec}^\star, P^\star) = \varepsilon$ and $R_{sec}^\star =
G^{-1}(\varepsilon, P^\star)$. -/
theorem outageProb_eq_eps_of_isMax_J1 {N_t : ℕ} [NeZero N_t]
    {W_bw α_s α_e ε C_min P_0 P_max R_star P_star : ℝ}
    (hWbw : 0 < W_bw) (hαs : 0 < α_s) (hαe : 0 < α_e) (hP0 : 0 ≤ P_0) (hε_hi : ε < 1)
    (hfeas : isFeasibleJ1 N_t W_bw α_s α_e ε C_min P_max R_star P_star)
    (hmax : ∀ R P, isFeasibleJ1 N_t W_bw α_s α_e ε C_min P_max R P →
      secrecyEnergyEfficiency R P_0 P ≤ secrecyEnergyEfficiency R_star P_0 P_star) :
    R_star = secrecyOutageCapacity N_t W_bw α_s α_e ε P_star ∧
      outageProb N_t W_bw α_s α_e R_star P_star = ε := by
  obtain ⟨hP_feas, hR_le, _⟩ :=
    secrecyOutageCapacity_improves_feasible hWbw hαs hαe hP0 hε_hi hfeas
  have hspec := outageProb_secrecyOutageCapacity (N_t := N_t) hWbw hP_feas.1 hαs hαe
    hP_feas.2.2.1 hε_hi
  have hcap_feas : isFeasibleJ1 N_t W_bw α_s α_e ε C_min P_max
      (secrecyOutageCapacity N_t W_bw α_s α_e ε P_star) P_star :=
    ⟨hP_feas.1, hP_feas.2.1, hspec.1, hspec.2.le, hP_feas.2.2.2⟩
  have hee_le := hmax _ P_star hcap_feas
  simp only [secrecyEnergyEfficiency_apply] at hee_le
  have hden : 0 < P_0 + P_star := by linarith [hP_feas.1]
  have hcap_le : secrecyOutageCapacity N_t W_bw α_s α_e ε P_star ≤ R_star :=
    (div_le_div_iff_of_pos_right hden).mp hee_le
  have hEq : R_star = secrecyOutageCapacity N_t W_bw α_s α_e ε P_star :=
    le_antisymm hR_le hcap_le
  exact ⟨hEq, hEq ▸ hspec.2⟩

/-- Exact feasibility criterion for $J_1$ and its reduced form: when $P_{\max} > 0$,
$C_{\min} \ge 0$, and $\varepsilon < 1$, a feasible point exists if and only if
$G(C_{\min}, P_{\max}) \le \varepsilon$. -/
theorem isFeasibleJ1_iff_outageProb_le {N_t : ℕ} [NeZero N_t]
    {W_bw α_s α_e ε C_min P_max : ℝ}
    (hWbw : 0 < W_bw) (hαs : 0 < α_s) (hαe : 0 < α_e)
    (hPmax : 0 < P_max) (hCmin : 0 ≤ C_min) (hε_hi : ε < 1) :
    (∃ R_sec P, isFeasibleJ1 N_t W_bw α_s α_e ε C_min P_max R_sec P) ↔
      outageProb N_t W_bw α_s α_e C_min P_max ≤ ε := by
  have _ := hε_hi
  constructor
  · rintro ⟨R_sec, P, hP_pos, hP_max, _, hG_le, hC_le⟩
    have hG_C_P : outageProb N_t W_bw α_s α_e C_min P ≤ ε :=
      ((strictMonoOn_outageProb_rate (N_t := N_t) hWbw hP_pos hαs hαe).monotoneOn
        (mem_Ici.mpr hCmin) (mem_Ici.mpr (hCmin.trans hC_le)) hC_le).trans hG_le
    rcases eq_or_lt_of_le hP_max with rfl | hP_lt
    · exact hG_C_P
    · rcases eq_or_lt_of_le hCmin with rfl | hC_pos
      · have h0 : outageProb N_t W_bw α_s α_e 0 P = outageProb N_t W_bw α_s α_e 0 P_max :=
          outageProb_zero_indep_power N_t W_bw α_s α_e P P_max
        rwa [← h0]
      · have hanti := strictAntiOn_outageProb_power (N_t := N_t) hWbw hαs hαe hC_pos
          (mem_Ioi.mpr hP_pos) (mem_Ioi.mpr hPmax) hP_lt
        exact hanti.le.trans hG_C_P
  · intro hG_le
    exact ⟨C_min, P_max, hPmax, le_rfl, hCmin, hG_le, le_rfl⟩

end FractionalProblemJ1

section DinkelbachTransform

/-- Parametric Dinkelbach objective $F_P(q) = G^{-1}(\varepsilon, P) - q(P_0 + P)$ of problem
$J_2$. -/
@[expose] noncomputable def dinkelbachObj
    (N_t : ℕ) (W_bw α_s α_e ε P_0 q P : ℝ) : ℝ :=
  secrecyOutageCapacity N_t W_bw α_s α_e ε P - q * (P_0 + P)

lemma dinkelbachObj_def :
    @dinkelbachObj = fun (N_t : ℕ) W_bw α_s α_e ε P_0 q P ↦
      secrecyOutageCapacity N_t W_bw α_s α_e ε P - q * (P_0 + P) := rfl

@[simp]
lemma dinkelbachObj_apply (N_t : ℕ) (W_bw α_s α_e ε P_0 q P : ℝ) :
    dinkelbachObj N_t W_bw α_s α_e ε P_0 q P =
      secrecyOutageCapacity N_t W_bw α_s α_e ε P - q * (P_0 + P) := rfl

/-- Dinkelbach's fundamental fractional-programming equivalence (`\label{eqn18}`–`\label{eqn20}`):
for $P^\star \in S$ with $q^\star = G^{-1}(\varepsilon, P^\star) / (P_0 + P^\star)$,
$P^\star$ maximizes secrecy energy efficiency over $S$ if and only if
$\max_{P \in S} \bigl(G^{-1}(\varepsilon, P) - q^\star (P_0 + P)\bigr) = 0$. -/
theorem dinkelbach_eq_zero_iff {N_t : ℕ}
    {W_bw α_s α_e ε C_min P_0 P_max P_star : ℝ} (hP0 : 0 ≤ P_0)
    (hstar : isFeasiblePower N_t W_bw α_s α_e ε C_min P_max P_star) :
    let q_star :=
      secrecyEnergyEfficiency (secrecyOutageCapacity N_t W_bw α_s α_e ε P_star) P_0 P_star
    (∀ P, isFeasiblePower N_t W_bw α_s α_e ε C_min P_max P →
      secrecyEnergyEfficiency (secrecyOutageCapacity N_t W_bw α_s α_e ε P) P_0 P ≤ q_star) ↔
    (∀ P, isFeasiblePower N_t W_bw α_s α_e ε C_min P_max P →
      dinkelbachObj N_t W_bw α_s α_e ε P_0 q_star P ≤ 0) ∧
      dinkelbachObj N_t W_bw α_s α_e ε P_0 q_star P_star = 0 := by
  intro q_star
  have hden_star : 0 < P_0 + P_star := by linarith [hstar.1]
  have hzero_star : dinkelbachObj N_t W_bw α_s α_e ε P_0 q_star P_star = 0 := by
    simp only [dinkelbachObj_apply, q_star, secrecyEnergyEfficiency_apply]
    field_simp [hden_star.ne']
    ring
  constructor
  · intro hmax
    refine ⟨fun P hP ↦ ?_, hzero_star⟩
    have hden_P : 0 < P_0 + P := by linarith [hP.1]
    have hle := hmax P hP
    simp only [secrecyEnergyEfficiency_apply] at hle
    have hmul : secrecyOutageCapacity N_t W_bw α_s α_e ε P ≤ q_star * (P_0 + P) :=
      (div_le_iff₀ hden_P).mp hle
    simp only [dinkelbachObj_apply]
    linarith
  · rintro ⟨hdink, _⟩ P hP
    have hden_P : 0 < P_0 + P := by linarith [hP.1]
    have hle := hdink P hP
    simp only [dinkelbachObj_apply] at hle
    simp only [secrecyEnergyEfficiency_apply]
    exact (div_le_iff₀ hden_P).mpr (by linarith)

end DinkelbachTransform

section ConcavityAndKKT

private lemma one_sub_mul_sum_range_pow (r : ℝ) (N : ℕ) :
    (1 - r) * ∑ k ∈ Finset.range N, r ^ k = 1 - r ^ N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma sum_inv_pow_mul_pow_eq {u : ℝ} (hu : u ≠ 0) (N : ℕ) :
    (∑ k ∈ Finset.range N, (u⁻¹) ^ (N - 1 - k)) * u ^ (N - 1) =
      ∑ k ∈ Finset.range N, u ^ k := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < N := Finset.mem_range.mp hk
  have hsplit : N - 1 = (N - 1 - k) + k := by omega
  calc (u⁻¹) ^ (N - 1 - k) * u ^ (N - 1)
    _ = (u⁻¹) ^ (N - 1 - k) * u ^ ((N - 1 - k) + k) := by rw [← hsplit]
    _ = ((u ^ (N - 1 - k))⁻¹ * u ^ (N - 1 - k)) * u ^ k := by rw [pow_add, inv_pow, ← mul_assoc]
    _ = u ^ k := by rw [inv_mul_cancel₀ (pow_ne_zero _ hu), one_mul]

private lemma concaveOn_log_survival_maxExp (N_t : ℕ) [NeZero N_t] :
    ConcaveOn ℝ (Ioi (0 : ℝ)) (fun x ↦ Real.log (1 - (1 - Real.exp (-x)) ^ N_t)) ∧
      AntitoneOn (fun x ↦ Real.log (1 - (1 - Real.exp (-x)) ^ N_t)) (Ioi (0 : ℝ)) := by
  let u : ℝ → ℝ := fun x ↦ 1 - Real.exp (-x)
  let φ : ℝ → ℝ := fun x ↦ Real.log (1 - u x ^ N_t)
  let S : ℝ → ℝ := fun x ↦ ∑ k ∈ Finset.range N_t, (u x)⁻¹ ^ (N_t - 1 - k)
  let φ' : ℝ → ℝ := fun x ↦ -(N_t : ℝ) / S x
  have hu_bounds : ∀ x > 0, 0 < u x ∧ u x < 1 ∧ 0 < 1 - u x ^ N_t := by
    intro x hx
    have hu0 : 0 < u x := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))
    have hu1 : u x < 1 := sub_lt_self 1 (Real.exp_pos (-x))
    exact ⟨hu0, hu1, sub_pos.mpr (pow_lt_one₀ hu0.le hu1 (NeZero.ne N_t))⟩
  have hS_pos : ∀ x > 0, 0 < S x := by
    intro x hx
    have hu0 := (hu_bounds x hx).1
    refine Finset.sum_pos (fun k _ ↦ pow_pos (inv_pos.mpr hu0) _) ?_
    exact ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero (NeZero.ne N_t))⟩
  have hφ_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt φ (φ' x) x := by
    intro x hx
    have hx_pos : 0 < x := mem_Ioi.mp hx
    obtain ⟨hu0, hu1, h1u⟩ := hu_bounds x hx_pos
    have hdu : HasDerivAt u (Real.exp (-x)) x := by
      convert ((hasDerivAt_neg x).exp).const_sub 1 using 1
      ring
    have hdpow : HasDerivAt (fun t ↦ 1 - u t ^ N_t)
        (-(N_t : ℝ) * u x ^ (N_t - 1) * Real.exp (-x)) x := by
      convert (hdu.pow N_t).const_sub 1 using 1
      ring
    have hdlog := hdpow.log h1u.ne'
    convert hdlog using 1
    have hexp_u : Real.exp (-x) = 1 - u x := by dsimp [u]; ring
    have h1u_ne : 1 - u x ≠ 0 := sub_ne_zero.mpr hu1.ne.symm
    have hgeom : 1 - u x ^ N_t = (1 - u x) * (S x * u x ^ (N_t - 1)) := by
      rw [sum_inv_pow_mul_pow_eq hu0.ne' N_t, one_sub_mul_sum_range_pow]
    have hSne : S x ≠ 0 := (hS_pos x hx_pos).ne'
    have hpow_ne : u x ^ (N_t - 1) ≠ 0 := pow_ne_zero _ hu0.ne'
    dsimp [φ']
    rw [hexp_u, hgeom]
    field_simp [hSne, h1u_ne, hpow_ne]
  have hanti_φ : AntitoneOn φ (Ioi (0 : ℝ)) := by
    intro x₁ hx₁ x₂ hx₂ hle
    obtain ⟨hu1_0, _, h1_pos⟩ := hu_bounds x₁ (mem_Ioi.mp hx₁)
    obtain ⟨hu2_0, _, h2_pos⟩ := hu_bounds x₂ (mem_Ioi.mp hx₂)
    have hu_le : u x₁ ≤ u x₂ := by
      dsimp [u]
      linarith [Real.exp_le_exp.mpr (neg_le_neg hle)]
    exact Real.log_le_log h2_pos (by linarith [pow_le_pow_left₀ hu1_0.le hu_le N_t])
  have hanti_φ' : AntitoneOn φ' (interior (Ioi (0 : ℝ))) := by
    rw [isOpen_Ioi.interior_eq]
    intro x₁ hx₁ x₂ hx₂ hle
    have hx₁_pos : 0 < x₁ := mem_Ioi.mp hx₁
    have hx₂_pos : 0 < x₂ := mem_Ioi.mp hx₂
    have hu1_pos : 0 < u x₁ := (hu_bounds x₁ hx₁_pos).1
    have hu2_pos : 0 < u x₂ := (hu_bounds x₂ hx₂_pos).1
    have hu_le : u x₁ ≤ u x₂ := by
      dsimp [u]
      linarith [Real.exp_le_exp.mpr (neg_le_neg hle)]
    have hinv_le : (u x₂)⁻¹ ≤ (u x₁)⁻¹ := inv_anti₀ hu1_pos hu_le
    have hS_le : S x₂ ≤ S x₁ :=
      Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (inv_nonneg.mpr hu2_pos.le) hinv_le _
    have hdiv_le : (N_t : ℝ) / S x₁ ≤ (N_t : ℝ) / S x₂ :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg N_t) (hS_pos x₂ hx₂_pos) hS_le
    dsimp [φ']
    rw [neg_div, neg_div]
    exact neg_le_neg hdiv_le
  have hcont_φ : ContinuousOn φ (Ioi (0 : ℝ)) :=
    fun x hx ↦ (hφ_deriv x hx).continuousAt.continuousWithinAt
  have hdiff_φ : DifferentiableOn ℝ φ (interior (Ioi (0 : ℝ))) := by
    rw [isOpen_Ioi.interior_eq]
    exact fun x hx ↦ (hφ_deriv x hx).differentiableAt.differentiableWithinAt
  have heq_deriv : (interior (Ioi (0 : ℝ))).EqOn (deriv φ) φ' := by
    rw [isOpen_Ioi.interior_eq]
    exact fun x hx ↦ (hφ_deriv x hx).deriv
  exact ⟨(hanti_φ'.congr heq_deriv.symm).concaveOn_of_deriv (convex_Ioi 0) hcont_φ hdiff_φ,
    hanti_φ⟩

private lemma setIntegral_Ioi_lt_of_ptwise_lt {f₁ f₂ : ℝ → ℝ}
    (hf₁ : IntegrableOn f₁ (Ioi (0 : ℝ))) (hf₂ : IntegrableOn f₂ (Ioi (0 : ℝ)))
    (hlt : ∀ u ∈ Ioi (0 : ℝ), f₁ u < f₂ u) :
    ∫ u in Ioi (0 : ℝ), f₁ u < ∫ u in Ioi (0 : ℝ), f₂ u := by
  have hdiff_pos : 0 < ∫ u in Ioi (0 : ℝ), (f₂ u - f₁ u) := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (hf₂.sub hf₁)).mpr ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact sub_nonneg.mpr (hlt u hu).le
    · have hsup : Ioi (0 : ℝ) ⊆ Function.support (f₂ - f₁) :=
        fun u hu ↦ ne_of_gt (sub_pos.mpr (hlt u hu))
      rw [inter_eq_right.mpr hsup, Real.volume_Ioi]
      exact WithTop.top_pos
  rw [integral_sub hf₂ hf₁] at hdiff_pos
  linarith

/-- Strict concavity of the secrecy outage capacity $P \mapsto G^{-1}(\varepsilon, P)$ on
$(0, \infty)$ for **every** multi-antenna count $N_t \ge 1$ whenever $G(0, 1) < \varepsilon < 1$
(`\label{eqn18}`–`\label{eqn21}`). -/
theorem strictConcaveOn_secrecyOutageCapacity {N_t : ℕ} [NeZero N_t]
    {W_bw α_s α_e ε : ℝ} (hWbw : 0 < W_bw) (hαs : 0 < α_s) (hαe : 0 < α_e)
    (hε_lo : outageProb N_t W_bw α_s α_e 0 1 < ε) (hε_hi : ε < 1) :
    StrictConcaveOn ℝ (Ioi (0 : ℝ))
      (fun P ↦ secrecyOutageCapacity N_t W_bw α_s α_e ε P) := by
  let ρ : ℝ := α_e ^ 2 / α_s ^ 2
  let κ : ℝ := Real.log 2 / W_bw
  have hρ_pos : 0 < ρ := div_pos (sq_pos_of_pos hαe) (sq_pos_of_pos hαs)
  have hαs2_pos : 0 < α_s ^ 2 := sq_pos_of_pos hαs
  obtain ⟨hφ_conc, hφ_anti⟩ := concaveOn_log_survival_maxExp N_t
  let φ : ℝ → ℝ := fun x ↦ Real.log (1 - (1 - Real.exp (-x)) ^ N_t)
  let ψ : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ max q.1.1 0 + ρ * Real.exp (κ * q.1.2 + q.2)
  have hψ_pos : ∀ q, 0 < ψ q := fun q ↦
    add_pos_of_nonneg_of_pos (le_max_right _ _) (mul_pos hρ_pos (Real.exp_pos _))
  have hψ_conv : ∀ q₁ q₂ : (ℝ × ℝ) × ℝ, ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ψ (a • q₁ + b • q₂) ≤ a * ψ q₁ + b * ψ q₂ := by
    intro q₁ q₂ a b ha hb hab
    have hmax : max (a * q₁.1.1 + b * q₂.1.1) 0 ≤ a * max q₁.1.1 0 + b * max q₂.1.1 0 := by
      refine max_le ?_ (add_nonneg (mul_nonneg ha (le_max_right _ _))
        (mul_nonneg hb (le_max_right _ _)))
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
    have hexp : Real.exp (κ * (a * q₁.1.2 + b * q₂.1.2) + (a * q₁.2 + b * q₂.2)) ≤
        a * Real.exp (κ * q₁.1.2 + q₁.2) + b * Real.exp (κ * q₂.1.2 + q₂.2) := by
      have hlin : κ * (a * q₁.1.2 + b * q₂.1.2) + (a * q₁.2 + b * q₂.2) =
          a * (κ * q₁.1.2 + q₁.2) + b * (κ * q₂.1.2 + q₂.2) := by ring
      rw [hlin]
      simpa [smul_eq_mul] using convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab
    dsimp [ψ]
    nlinarith [mul_le_mul_of_nonneg_left hexp hρ_pos.le]
  let F₁ : (ℝ × ℝ) × ℝ → ℝ≥0∞ :=
    fun q ↦ ENNReal.ofReal (1 - (1 - Real.exp (-ψ q)) ^ N_t)
  have hF₁_lc : TauCeti.LogConcave F₁ := by
    have heq : F₁ = fun q ↦ ENNReal.ofReal (Real.exp (φ (ψ q))) := by
      ext q
      have hx := hψ_pos q
      have hu0 : 0 < 1 - Real.exp (-ψ q) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))
      have hu1 : 1 - Real.exp (-ψ q) < 1 := sub_lt_self 1 (Real.exp_pos _)
      have hpos : 0 < 1 - (1 - Real.exp (-ψ q)) ^ N_t :=
        sub_pos.mpr (pow_lt_one₀ hu0.le hu1 (NeZero.ne N_t))
      dsimp [F₁, φ]
      rw [Real.exp_log hpos]
    rw [heq, TauCeti.logConcave_ofReal_exp_iff]
    refine ⟨convex_univ, fun q₁ _ q₂ _ a b ha hb hab ↦ ?_⟩
    have hmid_pos : 0 < a * ψ q₁ + b * ψ q₂ := by
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · simp only [zero_mul, zero_add] at hab ⊢
        rw [hab, one_mul]
        exact hψ_pos q₂
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hψ_pos q₁))
          (mul_nonneg hb (hψ_pos q₂).le)
    have h1 := hφ_anti (mem_Ioi.mpr (hψ_pos (a • q₁ + b • q₂))) (mem_Ioi.mpr hmid_pos)
      (hψ_conv q₁ q₂ ha hb hab)
    have h2 := hφ_conc.2 (mem_Ioi.mpr (hψ_pos q₁)) (mem_Ioi.mpr (hψ_pos q₂)) ha hb hab
    simp only [smul_eq_mul] at h2 ⊢
    exact h2.trans h1
  let F₂ : (ℝ × ℝ) × ℝ → ℝ≥0∞ :=
    fun q ↦ ENNReal.ofReal (Real.exp (q.2 - Real.exp q.2))
  have hF₂_lc : TauCeti.LogConcave F₂ := by
    rw [TauCeti.logConcave_ofReal_exp_iff]
    refine ⟨convex_univ, fun q₁ _ q₂ _ a b ha hb hab ↦ ?_⟩
    have hexp : Real.exp (a * q₁.2 + b * q₂.2) ≤ a * Real.exp q₁.2 + b * Real.exp q₂.2 := by
      simpa [smul_eq_mul] using convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab
    dsimp only
    rw [Prod.snd_add, Prod.smul_snd, Prod.smul_snd,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    linarith
  let F : (ℝ × ℝ) × ℝ → ℝ≥0∞ := F₁ * F₂
  have hF_meas : Measurable F := by
    dsimp [F, F₁, F₂, ψ]
    fun_prop
  let M : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ∫⁻ w : ℝ, F (p, w)
  have hM_lc : TauCeti.LogConcave M :=
    (hF₁_lc.mul hF₂_lc).lintegral_prod_right
      (fun _ h0 h1 ↦ TauCeti.Real.hasPrekopaLeindler_volume h0 h1) hF_meas
  let Φ : ℝ → ℝ → ℝ := fun s R ↦
    ∫ u in Ioi (0 : ℝ),
      (1 - Real.exp (-(s + ρ * (2 : ℝ) ^ (R / W_bw) * u))) ^ N_t * Real.exp (-u)
  have hΦ_int : ∀ {s R : ℝ}, 0 ≤ s → IntegrableOn
      (fun u : ℝ ↦ (1 - Real.exp (-(s + ρ * (2 : ℝ) ^ (R / W_bw) * u))) ^ N_t * Real.exp (-u))
      (Ioi (0 : ℝ)) := by
    intro s R hs
    refine (integrableOn_exp_neg_Ioi 0).bdd_mul (c := 1) (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 ≤ u := (mem_Ioi.mp hu).le
    have harg : 0 ≤ s + ρ * (2 : ℝ) ^ (R / W_bw) * u :=
      add_nonneg hs (mul_nonneg (mul_nonneg hρ_pos.le (Real.rpow_nonneg (by norm_num) _)) hu0)
    have hexp_le : Real.exp (-(s + ρ * (2 : ℝ) ^ (R / W_bw) * u)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr harg)
    have hexp_nn : 0 ≤ Real.exp (-(s + ρ * (2 : ℝ) ^ (R / W_bw) * u)) := Real.exp_nonneg _
    rw [Real.norm_of_nonneg (pow_nonneg (by linarith) _)]
    exact pow_le_one₀ (by linarith) (by linarith)
  have hM_eq : ∀ {s R : ℝ}, 0 ≤ s → M (s, R) = ENNReal.ofReal (1 - Φ s R) := by
    intro s R hs
    have h2pow : (2 : ℝ) ^ (R / W_bw) = Real.exp (κ * R) := by
      dsimp [κ]
      rw [Real.rpow_def_of_pos (by norm_num)]
      ring_nf
    let g_surv : ℝ → ℝ := fun u ↦
      (1 - (1 - Real.exp (-(s + ρ * (2 : ℝ) ^ (R / W_bw) * u))) ^ N_t) * Real.exp (-u)
    have hg_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ g_surv u := by
      intro u hu
      have hu0 : 0 ≤ u := (mem_Ioi.mp hu).le
      have harg : 0 ≤ s + ρ * (2 : ℝ) ^ (R / W_bw) * u :=
        add_nonneg hs (mul_nonneg (mul_nonneg hρ_pos.le (Real.rpow_nonneg (by norm_num) _)) hu0)
      have hexp_le : Real.exp (-(s + ρ * (2 : ℝ) ^ (R / W_bw) * u)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr harg)
      have hexp_nn : 0 ≤ Real.exp (-(s + ρ * (2 : ℝ) ^ (R / W_bw) * u)) := Real.exp_nonneg _
      exact mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith)))
        (Real.exp_nonneg _)
    have hg_eq : g_surv = fun u ↦ Real.exp (-u) -
        (1 - Real.exp (-(s + ρ * (2 : ℝ) ^ (R / W_bw) * u))) ^ N_t * Real.exp (-u) := by
      ext u
      dsimp [g_surv]
      ring
    have hg_int : IntegrableOn g_surv (Ioi (0 : ℝ)) := by
      rw [hg_eq]
      exact (integrableOn_exp_neg_Ioi 0).sub (hΦ_int hs)
    have hint_eq : 1 - Φ s R = ∫ u in Ioi (0 : ℝ), g_surv u := by
      rw [hg_eq, integral_sub (integrableOn_exp_neg_Ioi 0) (hΦ_int hs), integral_exp_neg_Ioi_zero]
    rw [hint_eq, ofReal_integral_eq_lintegral_ofReal hg_int
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall hg_nn))]
    have hcov := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
      (fun w _ ↦ (Real.hasDerivAt_exp w).hasDerivWithinAt) Real.exp_injective.injOn
      (fun u ↦ ENNReal.ofReal (g_surv u))
    rw [image_univ, Real.range_exp, setLIntegral_univ] at hcov
    rw [hcov]
    refine lintegral_congr fun w ↦ ?_
    dsimp [M, F, F₁, F₂, ψ, g_surv]
    rw [max_eq_left hs, h2pow, abs_of_pos (Real.exp_pos w)]
    have h1_nn : 0 ≤ 1 - (1 - Real.exp (-(s + ρ * Real.exp (κ * R + w)))) ^ N_t := by
      have harg : 0 ≤ s + ρ * Real.exp (κ * R + w) :=
        add_nonneg hs (mul_nonneg hρ_pos.le (Real.exp_nonneg _))
      have hexp_le : Real.exp (-(s + ρ * Real.exp (κ * R + w))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr harg)
      have hexp_nn : 0 ≤ Real.exp (-(s + ρ * Real.exp (κ * R + w))) := Real.exp_nonneg _
      exact sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul h1_nn]
    congr 1
    rw [mul_assoc ρ, ← Real.exp_add (κ * R) w,
      sub_eq_add_neg w (Real.exp w), Real.exp_add w (-Real.exp w)]
    ring
  have hΦ_G : ∀ {P R : ℝ}, 0 < P → 0 ≤ R →
      Φ (((2 : ℝ) ^ (R / W_bw) - 1) / (P * α_s ^ 2)) R = outageProb N_t W_bw α_s α_e R P := by
    intro P R hP hR
    rw [outageProb_eq_integral_stdExp hWbw hP hαs hαe hR]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    have hsplit : -(((2 : ℝ) ^ (R / W_bw) - 1) / (P * α_s ^ 2) +
          ρ * (2 : ℝ) ^ (R / W_bw) * u) =
        -((2 : ℝ) ^ (R / W_bw) * (1 + P * α_e ^ 2 * u) - 1) / (P * α_s ^ 2) := by
      dsimp [ρ]
      have hPne : P ≠ 0 := hP.ne'
      have hαne : α_s ^ 2 ≠ 0 := hαs2_pos.ne'
      field_simp [hPne, hαne]
      ring
    rw [hsplit]
  let R_fn : ℝ → ℝ := fun P ↦ secrecyOutageCapacity N_t W_bw α_s α_e ε P
  have hR_mono : StrictMonoOn R_fn (Ioi (0 : ℝ)) := by
    refine (strictMonoOn_secrecyOutageCapacity_power (N_t := N_t) hWbw hαs hαe hε_hi).mono ?_
    intro P hP
    refine ⟨mem_Ioi.mp hP, ?_⟩
    rwa [outageProb_zero_indep_power N_t W_bw α_s α_e P 1]
  refine ⟨convex_Ioi (0 : ℝ), fun P₁ hP₁ P₂ hP₂ hne a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hP₁_pos : 0 < P₁ := mem_Ioi.mp hP₁
  have hP₂_pos : 0 < P₂ := mem_Ioi.mp hP₂
  have hP_mid_pos : 0 < a * P₁ + b * P₂ := add_pos (mul_pos ha hP₁_pos) (mul_pos hb hP₂_pos)
  have hG0_1 : outageProb N_t W_bw α_s α_e 0 P₁ ≤ ε := by
    rw [outageProb_zero_indep_power N_t W_bw α_s α_e P₁ 1]; exact hε_lo.le
  have hG0_2 : outageProb N_t W_bw α_s α_e 0 P₂ ≤ ε := by
    rw [outageProb_zero_indep_power N_t W_bw α_s α_e P₂ 1]; exact hε_lo.le
  have hG0_m : outageProb N_t W_bw α_s α_e 0 (a * P₁ + b * P₂) ≤ ε := by
    rw [outageProb_zero_indep_power N_t W_bw α_s α_e (a * P₁ + b * P₂) 1]; exact hε_lo.le
  have hspec₁ := outageProb_secrecyOutageCapacity (N_t := N_t) hWbw hP₁_pos hαs hαe hG0_1 hε_hi
  have hspec₂ := outageProb_secrecyOutageCapacity (N_t := N_t) hWbw hP₂_pos hαs hαe hG0_2 hε_hi
  have hspec_m := outageProb_secrecyOutageCapacity (N_t := N_t) hWbw hP_mid_pos hαs hαe hG0_m hε_hi
  let f : ℝ → ℝ := fun R ↦ (2 : ℝ) ^ (R / W_bw) - 1
  let s₁ : ℝ := f (R_fn P₁) / (P₁ * α_s ^ 2)
  let s₂ : ℝ := f (R_fn P₂) / (P₂ * α_s ^ 2)
  have hs₁_nn : 0 ≤ s₁ := div_nonneg
    (sub_nonneg.mpr (Real.one_le_rpow (by norm_num) (div_nonneg hspec₁.1 hWbw.le)))
    (mul_nonneg hP₁_pos.le hαs2_pos.le)
  have hs₂_nn : 0 ≤ s₂ := div_nonneg
    (sub_nonneg.mpr (Real.one_le_rpow (by norm_num) (div_nonneg hspec₂.1 hWbw.le)))
    (mul_nonneg hP₂_pos.le hαs2_pos.le)
  have hΦ₁ : Φ s₁ (R_fn P₁) = ε := (hΦ_G hP₁_pos hspec₁.1).trans hspec₁.2
  have hΦ₂ : Φ s₂ (R_fn P₂) = ε := (hΦ_G hP₂_pos hspec₂.1).trans hspec₂.2
  have hanti_pair : (P₁ - P₂) * (s₁ - s₂) ≤ 0 := by
    have h_order : ∀ {q₁ q₂ r₁ r₂ : ℝ}, 0 ≤ q₁ → q₁ < q₂ → r₁ < r₂ → Φ q₁ r₁ < Φ q₂ r₂ := by
      intro q₁ q₂ r₁ r₂ hq₁ hq hr
      have hpow_lt : (2 : ℝ) ^ (r₁ / W_bw) < (2 : ℝ) ^ (r₂ / W_bw) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (div_lt_div_of_pos_right hr hWbw)
      refine setIntegral_Ioi_lt_of_ptwise_lt (hΦ_int hq₁) (hΦ_int (hq₁.trans hq.le)) fun u hu ↦ ?_
      have hu_pos : 0 < u := mem_Ioi.mp hu
      have harg_lt : q₁ + ρ * (2 : ℝ) ^ (r₁ / W_bw) * u < q₂ + ρ * (2 : ℝ) ^ (r₂ / W_bw) * u :=
        add_lt_add hq (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hpow_lt hρ_pos) hu_pos)
      have hexp_lt : Real.exp (-(q₂ + ρ * (2 : ℝ) ^ (r₂ / W_bw) * u)) <
          Real.exp (-(q₁ + ρ * (2 : ℝ) ^ (r₁ / W_bw) * u)) :=
        Real.exp_lt_exp.mpr (neg_lt_neg harg_lt)
      have hbase_nn : 0 ≤ 1 - Real.exp (-(q₁ + ρ * (2 : ℝ) ^ (r₁ / W_bw) * u)) := by
        have harg1 : 0 ≤ q₁ + ρ * (2 : ℝ) ^ (r₁ / W_bw) * u :=
          add_nonneg hq₁ (mul_nonneg (mul_nonneg hρ_pos.le (Real.rpow_nonneg (by norm_num) _))
            hu_pos.le)
        linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr harg1)]
      exact mul_lt_mul_of_pos_right
        (pow_lt_pow_left₀ (by linarith) hbase_nn (NeZero.ne N_t)) (Real.exp_pos (-u))
    rcases lt_or_gt_of_ne hne with hPlt | hPgt
    · have hRlt : R_fn P₁ < R_fn P₂ := hR_mono hP₁ hP₂ hPlt
      have hs_ge : s₂ ≤ s₁ := by
        by_contra! hslt
        exact absurd (hΦ₁.trans hΦ₂.symm) (h_order hs₁_nn hslt hRlt).ne
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    · have hRgt : R_fn P₂ < R_fn P₁ := hR_mono hP₂ hP₁ hPgt
      have hs_ge : s₁ ≤ s₂ := by
        by_contra! hslt
        exact absurd (hΦ₂.trans hΦ₁.symm) (h_order hs₂_nn hslt hRgt).ne
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hf_strictConv : StrictConvexOn ℝ univ f := by
    have hf_eq : f = fun R : ℝ ↦ Real.exp (κ * R) - 1 := by
      ext R
      dsimp [f, κ]
      rw [Real.rpow_def_of_pos (by norm_num)]
      ring_nf
    rw [hf_eq]
    have hκ_pos : 0 < κ := div_pos (Real.log_pos (by norm_num)) hWbw
    have hmono_d : StrictMono fun R : ℝ ↦ κ * Real.exp (κ * R) := fun x y hxy ↦
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hxy hκ_pos)) hκ_pos
    have hderiv_f : ∀ R : ℝ,
        HasDerivAt (fun x ↦ Real.exp (κ * x) - 1) (κ * Real.exp (κ * R)) R := by
      intro R
      convert (((hasDerivAt_id' R).const_mul κ).exp).sub_const 1 using 1
      ring
    have heq_d : deriv (fun x ↦ Real.exp (κ * x) - 1) = fun R ↦ κ * Real.exp (κ * R) :=
      funext fun R ↦ (hderiv_f R).deriv
    exact StrictMono.strictConvexOn_univ_of_deriv (by fun_prop) (heq_d.symm ▸ hmono_d)
  have hR_ne : R_fn P₁ ≠ R_fn P₂ := hR_mono.injOn.ne hP₁ hP₂ hne
  have hf_mid_lt : f (a * R_fn P₁ + b * R_fn P₂) < a * f (R_fn P₁) + b * f (R_fn P₂) := by
    simpa [smul_eq_mul] using hf_strictConv.2 (mem_univ _) (mem_univ _) hR_ne ha hb hab
  have hf1_eq : f (R_fn P₁) = P₁ * α_s ^ 2 * s₁ := by
    dsimp [s₁]; rw [mul_div_cancel₀ _ (mul_pos hP₁_pos hαs2_pos).ne']
  have hf2_eq : f (R_fn P₂) = P₂ * α_s ^ 2 * s₂ := by
    dsimp [s₂]; rw [mul_div_cancel₀ _ (mul_pos hP₂_pos hαs2_pos).ne']
  have hcheb : a * (P₁ * α_s ^ 2 * s₁) + b * (P₂ * α_s ^ 2 * s₂) ≤
      (a * P₁ + b * P₂) * α_s ^ 2 * (a * s₁ + b * s₂) := by
    have hid : a * (P₁ * α_s ^ 2 * s₁) + b * (P₂ * α_s ^ 2 * s₂) -
        (a * P₁ + b * P₂) * α_s ^ 2 * (a * s₁ + b * s₂) =
        α_s ^ 2 * (a * b) * ((P₁ - P₂) * (s₁ - s₂)) := by
      calc
        a * (P₁ * α_s ^ 2 * s₁) + b * (P₂ * α_s ^ 2 * s₂) -
            (a * P₁ + b * P₂) * α_s ^ 2 * (a * s₁ + b * s₂)
            = (a + b) * (a * P₁ * s₁ + b * P₂ * s₂) * α_s ^ 2 -
              (a * P₁ + b * P₂) * α_s ^ 2 * (a * s₁ + b * s₂) := by rw [hab, one_mul]; ring
        _ = α_s ^ 2 * (a * b) * ((P₁ - P₂) * (s₁ - s₂)) := by ring
    linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hαs2_pos.le (mul_nonneg ha.le hb.le))
      hanti_pair]
  let R_mid : ℝ := a * R_fn P₁ + b * R_fn P₂
  let P_mid : ℝ := a * P₁ + b * P₂
  let s_mid : ℝ := f R_mid / (P_mid * α_s ^ 2)
  have hR_mid_nn : 0 ≤ R_mid := add_nonneg (mul_nonneg ha.le hspec₁.1) (mul_nonneg hb.le hspec₂.1)
  have hs_mid_nn : 0 ≤ s_mid := div_nonneg
    (sub_nonneg.mpr (Real.one_le_rpow (by norm_num) (div_nonneg hR_mid_nn hWbw.le)))
    (mul_nonneg hP_mid_pos.le hαs2_pos.le)
  have hs_mid_lt : s_mid < a * s₁ + b * s₂ := by
    dsimp [s_mid, R_mid, P_mid]
    rw [div_lt_iff₀ (mul_pos hP_mid_pos hαs2_pos)]
    have hlt1 : f (a * R_fn P₁ + b * R_fn P₂) <
        (a * P₁ + b * P₂) * α_s ^ 2 * (a * s₁ + b * s₂) := by
      rw [hf1_eq, hf2_eq] at hf_mid_lt
      exact hf_mid_lt.trans_le hcheb
    linarith
  have hconv_lvl := hM_lc.convex_ge (ENNReal.ofReal (1 - ε))
    (show ENNReal.ofReal (1 - ε) ≤ M (s₁, R_fn P₁) by rw [hM_eq hs₁_nn, hΦ₁])
    (show ENNReal.ofReal (1 - ε) ≤ M (s₂, R_fn P₂) by rw [hM_eq hs₂_nn, hΦ₂])
    ha.le hb.le hab
  change ENNReal.ofReal (1 - ε) ≤ M (a • (s₁, R_fn P₁) + b • (s₂, R_fn P₂)) at hconv_lvl
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hconv_lvl
  have hs_comb_nn : 0 ≤ a * s₁ + b * s₂ := add_nonneg (mul_nonneg ha.le hs₁_nn)
    (mul_nonneg hb.le hs₂_nn)
  rw [hM_eq hs_comb_nn] at hconv_lvl
  have h1_sub_pos : 0 < 1 - ε := sub_pos.mpr hε_hi
  have hΦ_comb_le : Φ (a * s₁ + b * s₂) R_mid ≤ ε := by
    have h1_nn : 0 ≤ 1 - Φ (a * s₁ + b * s₂) R_mid := by
      by_contra! hneg
      rw [ENNReal.ofReal_of_nonpos hneg.le] at hconv_lvl
      exact absurd hconv_lvl (not_le.mpr (ENNReal.ofReal_pos.mpr h1_sub_pos))
    have hle := (ENNReal.ofReal_le_ofReal_iff h1_nn).mp hconv_lvl
    linarith
  have hΦ_mid_lt : Φ s_mid R_mid < Φ (a * s₁ + b * s₂) R_mid := by
    refine setIntegral_Ioi_lt_of_ptwise_lt (hΦ_int hs_mid_nn) (hΦ_int hs_comb_nn) fun u hu ↦ ?_
    have hu_pos : 0 < u := mem_Ioi.mp hu
    have harg_lt : s_mid + ρ * (2 : ℝ) ^ (R_mid / W_bw) * u <
        (a * s₁ + b * s₂) + ρ * (2 : ℝ) ^ (R_mid / W_bw) * u := by linarith
    have hexp_lt : Real.exp (-((a * s₁ + b * s₂) + ρ * (2 : ℝ) ^ (R_mid / W_bw) * u)) <
        Real.exp (-(s_mid + ρ * (2 : ℝ) ^ (R_mid / W_bw) * u)) :=
      Real.exp_lt_exp.mpr (neg_lt_neg harg_lt)
    have hbase_nn : 0 ≤ 1 - Real.exp (-(s_mid + ρ * (2 : ℝ) ^ (R_mid / W_bw) * u)) := by
      have harg : 0 ≤ s_mid + ρ * (2 : ℝ) ^ (R_mid / W_bw) * u :=
        add_nonneg hs_mid_nn (mul_nonneg (mul_nonneg hρ_pos.le (Real.rpow_nonneg (by norm_num) _))
          hu_pos.le)
      linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr harg)]
    exact mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ (by linarith) hbase_nn (NeZero.ne N_t)) (Real.exp_pos (-u))
  have hG_mid_lt : outageProb N_t W_bw α_s α_e R_mid P_mid < ε := by
    rw [← hΦ_G hP_mid_pos hR_mid_nn]
    exact hΦ_mid_lt.trans_le hΦ_comb_le
  by_contra! hle
  have hmono_G := (strictMonoOn_outageProb_rate (N_t := N_t) hWbw hP_mid_pos hαs hαe).monotoneOn
    (mem_Ici.mpr hspec_m.1) (mem_Ici.mpr hR_mid_nn) hle
  change outageProb N_t W_bw α_s α_e (R_fn P_mid) P_mid ≤
    outageProb N_t W_bw α_s α_e R_mid P_mid at hmono_G
  linarith [hspec_m.2, hG_mid_lt]

/-- Single-antenna ($N_t = 1$) specialization of `strictConcaveOn_secrecyOutageCapacity`
(`\label{eqn18}`–`\label{eqn21}`). -/
theorem strictConcaveOn_secrecyOutageCapacity_one
    {W_bw α_s α_e ε : ℝ} (hWbw : 0 < W_bw) (hαs : 0 < α_s) (hαe : 0 < α_e)
    (hε_lo : outageProb 1 W_bw α_s α_e 0 1 < ε) (hε_hi : ε < 1) :
    StrictConcaveOn ℝ (Ioi (0 : ℝ))
      (fun P ↦ secrecyOutageCapacity 1 W_bw α_s α_e ε P) :=
  strictConcaveOn_secrecyOutageCapacity hWbw hαs hαe hε_lo hε_hi

/-- Strict concavity of the parametric Dinkelbach objective $J_2$ on $(0, \infty)$
for every multi-antenna count $N_t \ge 1$ whenever $G(0, 1) < \varepsilon < 1$. -/
theorem strictConcaveOn_dinkelbachObj {N_t : ℕ} [NeZero N_t]
    {W_bw α_s α_e ε P_0 q : ℝ} (hWbw : 0 < W_bw) (hαs : 0 < α_s) (hαe : 0 < α_e)
    (hε_lo : outageProb N_t W_bw α_s α_e 0 1 < ε) (hε_hi : ε < 1) :
    StrictConcaveOn ℝ (Ioi (0 : ℝ))
      (fun P ↦ dinkelbachObj N_t W_bw α_s α_e ε P_0 q P) := by
  have hconc := strictConcaveOn_secrecyOutageCapacity hWbw hαs hαe hε_lo hε_hi
  refine ⟨convex_Ioi (0 : ℝ), fun P₁ hP₁ P₂ hP₂ hne a b ha hb hab ↦ ?_⟩
  have hstep := hconc.2 hP₁ hP₂ hne ha hb hab
  simp only [smul_eq_mul, dinkelbachObj_apply] at hstep ⊢
  have hlin : a * (q * (P_0 + P₁)) + b * (q * (P_0 + P₂)) =
      q * (P_0 + (a * P₁ + b * P₂)) := by
    calc
      a * (q * (P_0 + P₁)) + b * (q * (P_0 + P₂))
          = q * ((a + b) * P_0 + (a * P₁ + b * P₂)) := by ring
      _ = q * (P_0 + (a * P₁ + b * P₂)) := by rw [hab, one_mul]
  linarith

/-- Convexity of the reduced feasible region $S$ of $J_2$ (`\label{eqn19}`–`\label{eqn20}`) for
every multi-antenna count $N_t \ge 1$. -/
theorem convex_isFeasiblePower {N_t : ℕ} [NeZero N_t]
    {W_bw α_s α_e ε C_min P_max : ℝ} (hWbw : 0 < W_bw) (hαs : 0 < α_s) (hαe : 0 < α_e)
    (hε_hi : ε < 1) :
    Convex ℝ {P : ℝ | isFeasiblePower N_t W_bw α_s α_e ε C_min P_max P} := by
  intro P₁ hP₁ P₂ hP₂ a b ha hb hab
  change isFeasiblePower N_t W_bw α_s α_e ε C_min P_max P₁ at hP₁
  change isFeasiblePower N_t W_bw α_s α_e ε C_min P_max P₂ at hP₂
  change isFeasiblePower N_t W_bw α_s α_e ε C_min P_max (a • P₁ + b • P₂)
  simp only [smul_eq_mul]
  have hPm_pos : 0 < a * P₁ + b * P₂ := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_mul, zero_add] at hab ⊢
      rw [hab, one_mul]
      exact hP₂.1
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hP₁.1) (mul_nonneg hb hP₂.1.le)
  have hPm_max : a * P₁ + b * P₂ ≤ P_max := by
    calc
      a * P₁ + b * P₂ ≤ a * P_max + b * P_max :=
        add_le_add (mul_le_mul_of_nonneg_left hP₁.2.1 ha) (mul_le_mul_of_nonneg_left hP₂.2.1 hb)
      _ = (a + b) * P_max := by ring
      _ = P_max := by rw [hab, one_mul]
  have hG0_m : outageProb N_t W_bw α_s α_e 0 (a * P₁ + b * P₂) ≤ ε := by
    rw [outageProb_zero_indep_power N_t W_bw α_s α_e (a * P₁ + b * P₂) P₁]
    exact hP₁.2.2.1
  refine ⟨hPm_pos, hPm_max, hG0_m, ?_⟩
  rcases eq_or_lt_of_le hP₁.2.2.1 with hG0_eq | hG0_lt
  · have hspec₁ := outageProb_secrecyOutageCapacity (N_t := N_t) hWbw hP₁.1 hαs hαe
      hP₁.2.2.1 hε_hi
    have hR₁_zero : secrecyOutageCapacity N_t W_bw α_s α_e ε P₁ = 0 :=
      (secrecyOutageCapacity_eq_iff hWbw hP₁.1 hαs hαe hP₁.2.2.1 hε_hi le_rfl).mpr hG0_eq
    have hC_nonpos : C_min ≤ 0 := hR₁_zero ▸ hP₁.2.2.2
    have hspec_m := outageProb_secrecyOutageCapacity (N_t := N_t) hWbw hPm_pos hαs hαe hG0_m hε_hi
    exact hC_nonpos.trans hspec_m.1
  · have hε_lo1 : outageProb N_t W_bw α_s α_e 0 1 < ε := by
      rwa [outageProb_zero_indep_power N_t W_bw α_s α_e 1 P₁]
    have hconc := (strictConcaveOn_secrecyOutageCapacity hWbw hαs hαe hε_lo1 hε_hi).concaveOn
    have hstep := hconc.2 (mem_Ioi.mpr hP₁.1) (mem_Ioi.mpr hP₂.1) ha hb hab
    simp only [smul_eq_mul] at hstep
    have hcomb : C_min ≤ a * secrecyOutageCapacity N_t W_bw α_s α_e ε P₁ +
        b * secrecyOutageCapacity N_t W_bw α_s α_e ε P₂ := by
      calc
        C_min = (a + b) * C_min := by rw [hab, one_mul]
        _ = a * C_min + b * C_min := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hP₁.2.2.2 ha)
          (mul_le_mul_of_nonneg_left hP₂.2.2.2 hb)
    exact hcomb.trans hstep

/-- Uniqueness of the global maximizer of $J_2$ on the feasible region $S$ whenever
$G(0, 1) < \varepsilon < 1$ (`\label{eqn18}`–`\label{eqn20}`). -/
theorem unique_maximizer_J2 {N_t : ℕ} [NeZero N_t]
    {W_bw α_s α_e ε C_min P_0 P_max q P₁ P₂ : ℝ}
    (hWbw : 0 < W_bw) (hαs : 0 < α_s) (hαe : 0 < α_e)
    (hε_lo : outageProb N_t W_bw α_s α_e 0 1 < ε) (hε_hi : ε < 1)
    (hP₁ : isFeasiblePower N_t W_bw α_s α_e ε C_min P_max P₁)
    (hP₂ : isFeasiblePower N_t W_bw α_s α_e ε C_min P_max P₂)
    (hmax₁ : ∀ P, isFeasiblePower N_t W_bw α_s α_e ε C_min P_max P →
      dinkelbachObj N_t W_bw α_s α_e ε P_0 q P ≤ dinkelbachObj N_t W_bw α_s α_e ε P_0 q P₁)
    (hmax₂ : ∀ P, isFeasiblePower N_t W_bw α_s α_e ε C_min P_max P →
      dinkelbachObj N_t W_bw α_s α_e ε P_0 q P ≤ dinkelbachObj N_t W_bw α_s α_e ε P_0 q P₂) :
    P₁ = P₂ := by
  by_contra hne
  have ha : (0 : ℝ) < 1 / 2 := by norm_num
  have hab : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hmid_feas : isFeasiblePower N_t W_bw α_s α_e ε C_min P_max ((1 / 2) * P₁ + (1 / 2) * P₂) :=
    convex_isFeasiblePower hWbw hαs hαe hε_hi hP₁ hP₂ ha.le ha.le hab
  have hsc := strictConcaveOn_dinkelbachObj (P_0 := P_0) (q := q) hWbw hαs hαe hε_lo hε_hi
  have hstrict := hsc.2 (mem_Ioi.mpr hP₁.1) (mem_Ioi.mpr hP₂.1) hne ha ha hab
  simp only [smul_eq_mul] at hstrict
  linarith [hmax₁ ((1 / 2) * P₁ + (1 / 2) * P₂) hmid_feas, hmax₁ P₂ hP₂, hmax₂ P₁ hP₁]

/-- Lagrangian function $\mathcal{L}(\mu, \nu, P) = G^{-1}(\varepsilon, P) - q^\star(P_0 + P)
+ \mu(G^{-1}(\varepsilon, P) - C_{\min}) + \nu(P_{\max} - P)$ of problem $J_2$. -/
@[expose] noncomputable def powerAllocLagrangian
    (N_t : ℕ) (W_bw α_s α_e ε C_min P_0 P_max q_star mu nu P : ℝ) : ℝ :=
  secrecyOutageCapacity N_t W_bw α_s α_e ε P - q_star * (P_0 + P) +
    mu * secrecyOutageCapacity N_t W_bw α_s α_e ε P - mu * C_min -
    nu * P + nu * P_max

lemma powerAllocLagrangian_def :
    @powerAllocLagrangian = fun (N_t : ℕ) W_bw α_s α_e ε C_min P_0 P_max q_star mu nu P ↦
      secrecyOutageCapacity N_t W_bw α_s α_e ε P - q_star * (P_0 + P) +
        mu * secrecyOutageCapacity N_t W_bw α_s α_e ε P - mu * C_min -
        nu * P + nu * P_max := rfl

@[simp]
lemma powerAllocLagrangian_apply
    (N_t : ℕ) (W_bw α_s α_e ε C_min P_0 P_max q_star mu nu P : ℝ) :
    powerAllocLagrangian N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu nu P =
      secrecyOutageCapacity N_t W_bw α_s α_e ε P - q_star * (P_0 + P) +
        mu * secrecyOutageCapacity N_t W_bw α_s α_e ε P - mu * C_min -
        nu * P + nu * P_max := rfl

lemma powerAllocLagrangian_eq_dinkelbach_add (N_t : ℕ)
    (W_bw α_s α_e ε C_min P_0 P_max q_star mu nu P : ℝ) :
    powerAllocLagrangian N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu nu P =
      dinkelbachObj N_t W_bw α_s α_e ε P_0 q_star P +
        mu * (secrecyOutageCapacity N_t W_bw α_s α_e ε P - C_min) +
        nu * (P_max - P) := by
  simp only [powerAllocLagrangian_apply, dinkelbachObj_apply]
  ring

/-- Dual function $g(\mu, \nu) = \sup_{P > 0} \mathcal{L}(\mu, \nu, P)$. -/
noncomputable def powerAllocDualFun
    (N_t : ℕ) (W_bw α_s α_e ε C_min P_0 P_max q_star mu nu : ℝ) : ℝ :=
  sSup (Set.range fun P : Ioi (0 : ℝ) ↦
    powerAllocLagrangian N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu nu P.1)

/-- Joint convexity of the Lagrange dual function $(\mu, \nu) \mapsto g(\mu, \nu)$
on any convex set $U \subseteq \mathbb{R}^2$ where the Lagrangian is bounded above in $P > 0$. -/
theorem convexOn_powerAllocDualFun {N_t : ℕ}
    {W_bw α_s α_e ε C_min P_0 P_max q_star : ℝ} {U : Set (ℝ × ℝ)} (hU : Convex ℝ U)
    (hbdd : ∀ p ∈ U, BddAbove (Set.range fun Q : Ioi (0 : ℝ) ↦
      powerAllocLagrangian N_t W_bw α_s α_e ε C_min P_0 P_max q_star p.1 p.2 Q.1)) :
    ConvexOn ℝ U (fun p : ℝ × ℝ ↦
      powerAllocDualFun N_t W_bw α_s α_e ε C_min P_0 P_max q_star p.1 p.2) := by
  refine ⟨hU, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  have hp_mid : a • p₁ + b • p₂ ∈ U := hU hp₁ hp₂ ha hb hab
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨Q, rfl⟩
  have haff : powerAllocLagrangian N_t W_bw α_s α_e ε C_min P_0 P_max q_star
        (a • p₁ + b • p₂).1 (a • p₁ + b • p₂).2 Q.1 =
      a * powerAllocLagrangian N_t W_bw α_s α_e ε C_min P_0 P_max q_star p₁.1 p₁.2 Q.1 +
      b * powerAllocLagrangian N_t W_bw α_s α_e ε C_min P_0 P_max q_star p₂.1 p₂.2 Q.1 := by
    rw [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_fst, Prod.smul_snd, Prod.smul_snd,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    simp only [powerAllocLagrangian_apply]
    calc
      secrecyOutageCapacity N_t W_bw α_s α_e ε Q.1 - q_star * (P_0 + Q.1) +
          (a * p₁.1 + b * p₂.1) * secrecyOutageCapacity N_t W_bw α_s α_e ε Q.1 -
          (a * p₁.1 + b * p₂.1) * C_min - (a * p₁.2 + b * p₂.2) * Q.1 +
          (a * p₁.2 + b * p₂.2) * P_max
          = (a + b) * (secrecyOutageCapacity N_t W_bw α_s α_e ε Q.1 - q_star * (P_0 + Q.1)) +
            (a * p₁.1 + b * p₂.1) * secrecyOutageCapacity N_t W_bw α_s α_e ε Q.1 -
            (a * p₁.1 + b * p₂.1) * C_min - (a * p₁.2 + b * p₂.2) * Q.1 +
            (a * p₁.2 + b * p₂.2) * P_max := by rw [hab, one_mul]
      _ = _ := by ring
  dsimp only
  rw [haff]
  simp only [smul_eq_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (le_csSup (hbdd p₁ hp₁) ⟨Q, rfl⟩) ha)
    (mul_le_mul_of_nonneg_left (le_csSup (hbdd p₂ hp₂) ⟨Q, rfl⟩) hb)

/-- Weak Lagrangian duality for $J_2$ (`\label{eqn21}`–`\label{eqn22}`): for any feasible
$P \in S$ and any dual multipliers $\mu \ge 0, \nu \ge 0$,
$F_P(q^\star) \le \mathcal{L}(\mu, \nu, P) \le g(\mu, \nu)$
whenever the Lagrangian is bounded above on $(0, \infty)$. -/
theorem weak_duality_J2 {N_t : ℕ}
    {W_bw α_s α_e ε C_min P_0 P_max q_star mu nu P : ℝ}
    (hmu : 0 ≤ mu) (hnu : 0 ≤ nu)
    (hP : isFeasiblePower N_t W_bw α_s α_e ε C_min P_max P)
    (hbdd : BddAbove (Set.range fun Q : Ioi (0 : ℝ) ↦
      powerAllocLagrangian N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu nu Q.1)) :
    dinkelbachObj N_t W_bw α_s α_e ε P_0 q_star P ≤
      powerAllocLagrangian N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu nu P ∧
    powerAllocLagrangian N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu nu P ≤
      powerAllocDualFun N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu nu := by
  have h1 : dinkelbachObj N_t W_bw α_s α_e ε P_0 q_star P ≤
      powerAllocLagrangian N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu nu P := by
    rw [powerAllocLagrangian_eq_dinkelbach_add]
    have hC : 0 ≤ secrecyOutageCapacity N_t W_bw α_s α_e ε P - C_min := sub_nonneg.mpr hP.2.2.2
    have hPm : 0 ≤ P_max - P := sub_nonneg.mpr hP.2.1
    nlinarith
  have h2 : powerAllocLagrangian N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu nu P ≤
      powerAllocDualFun N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu nu :=
    le_csSup hbdd ⟨⟨P, mem_Ioi.mpr hP.1⟩, rfl⟩
  exact ⟨h1, h2⟩

/-- KKT optimality sufficiency: when $P \mapsto G^{-1}(\varepsilon, P)$ is
concave on $(0, \infty)$, any feasible $P^\star > 0$ with multipliers $\mu \ge 0, \nu \ge 0$
satisfying the KKT stationarity equation
$(1 + \mu)\,\partial_P G^{-1}(\varepsilon, P^\star) - q^\star - \nu = 0$ and complementary
slackness maximizes both $\mathcal{L}(\mu, \nu, \cdot)$ on $(0, \infty)$ and $J_2$ on $S$. -/
theorem kkt_stationarity_sufficient {N_t : ℕ}
    {W_bw α_s α_e ε C_min P_0 P_max q_star mu nu P_star dR : ℝ}
    (hconc : ConcaveOn ℝ (Ioi (0 : ℝ))
      (fun P ↦ secrecyOutageCapacity N_t W_bw α_s α_e ε P))
    (hPstar : isFeasiblePower N_t W_bw α_s α_e ε C_min P_max P_star)
    (hmu : 0 ≤ mu) (hnu : 0 ≤ nu)
    (hderiv : HasDerivAt (fun P ↦ secrecyOutageCapacity N_t W_bw α_s α_e ε P) dR P_star)
    (hkkt : (1 + mu) * dR - q_star - nu = 0)
    (hcs_mu : mu * (secrecyOutageCapacity N_t W_bw α_s α_e ε P_star - C_min) = 0)
    (hcs_nu : nu * (P_max - P_star) = 0) :
    (∀ P ∈ Ioi (0 : ℝ),
      powerAllocLagrangian N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu nu P ≤
        powerAllocLagrangian N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu nu P_star) ∧
    (∀ P, isFeasiblePower N_t W_bw α_s α_e ε C_min P_max P →
      dinkelbachObj N_t W_bw α_s α_e ε P_0 q_star P ≤
        dinkelbachObj N_t W_bw α_s α_e ε P_0 q_star P_star) := by
  let R_fn : ℝ → ℝ := fun P ↦ secrecyOutageCapacity N_t W_bw α_s α_e ε P
  have hlag_le : ∀ P ∈ Ioi (0 : ℝ),
      powerAllocLagrangian N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu nu P ≤
        powerAllocLagrangian N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu nu P_star := by
    intro P hP
    have hR_bound : R_fn P - R_fn P_star ≤ dR * (P - P_star) := by
      rcases lt_trichotomy P P_star with hlt | rfl | hgt
      · have hsl := hconc.le_slope_of_hasDerivAt hP (mem_Ioi.mpr hPstar.1) hlt hderiv
        rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at hsl
        linarith
      · simp
      · have hsl := hconc.slope_le_of_hasDerivAt (mem_Ioi.mpr hPstar.1) hP hgt hderiv
        rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hgt)] at hsl
        linarith
    have hdiff : powerAllocLagrangian N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu nu P -
        powerAllocLagrangian N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu nu P_star =
        (1 + mu) * (R_fn P - R_fn P_star) - (q_star + nu) * (P - P_star) := by
      simp only [powerAllocLagrangian_apply, R_fn]
      ring
    have h1mu : 0 ≤ 1 + mu := by linarith
    have hqnu : q_star + nu = (1 + mu) * dR := by linarith
    rw [← sub_nonpos, hdiff, hqnu]
    nlinarith
  refine ⟨hlag_le, fun P hP ↦ ?_⟩
  have h1 := hlag_le P (mem_Ioi.mpr hP.1)
  have hL_star : powerAllocLagrangian N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu nu P_star =
      dinkelbachObj N_t W_bw α_s α_e ε P_0 q_star P_star := by
    rw [powerAllocLagrangian_eq_dinkelbach_add, hcs_mu, hcs_nu]
    ring
  have hL_P : dinkelbachObj N_t W_bw α_s α_e ε P_0 q_star P ≤
      powerAllocLagrangian N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu nu P := by
    rw [powerAllocLagrangian_eq_dinkelbach_add]
    have hC : 0 ≤ secrecyOutageCapacity N_t W_bw α_s α_e ε P - C_min := sub_nonneg.mpr hP.2.2.2
    have hPm : 0 ≤ P_max - P := sub_nonneg.mpr hP.2.1
    nlinarith
  linarith

/-- Multi-antenna unconditional KKT sufficiency (`\label{eqn21}`–`\label{eqn23}`): for **every**
$N_t \ge 1$ with $G(0, 1) < \varepsilon < 1$, concavity holds automatically by
`strictConcaveOn_secrecyOutageCapacity`, so KKT stationarity and complementary slackness imply
global optimality of $P^\star$ for $J_2$ and zero duality gap $g(\mu, \nu) = F_{P^\star}(q^\star)$
(`strong_duality_J2`). -/
theorem kkt_stationarity_sufficient_multiAntenna {N_t : ℕ} [NeZero N_t]
    {W_bw α_s α_e ε C_min P_0 P_max q_star mu nu P_star dR : ℝ}
    (hWbw : 0 < W_bw) (hαs : 0 < α_s) (hαe : 0 < α_e)
    (hε_lo : outageProb N_t W_bw α_s α_e 0 1 < ε) (hε_hi : ε < 1)
    (hPstar : isFeasiblePower N_t W_bw α_s α_e ε C_min P_max P_star)
    (hmu : 0 ≤ mu) (hnu : 0 ≤ nu)
    (hderiv : HasDerivAt (fun P ↦ secrecyOutageCapacity N_t W_bw α_s α_e ε P) dR P_star)
    (hkkt : (1 + mu) * dR - q_star - nu = 0)
    (hcs_mu : mu * (secrecyOutageCapacity N_t W_bw α_s α_e ε P_star - C_min) = 0)
    (hcs_nu : nu * (P_max - P_star) = 0) :
    (∀ P, isFeasiblePower N_t W_bw α_s α_e ε C_min P_max P →
      dinkelbachObj N_t W_bw α_s α_e ε P_0 q_star P ≤
        dinkelbachObj N_t W_bw α_s α_e ε P_0 q_star P_star) ∧
    powerAllocDualFun N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu nu =
      dinkelbachObj N_t W_bw α_s α_e ε P_0 q_star P_star := by
  have hconc := (strictConcaveOn_secrecyOutageCapacity hWbw hαs hαe hε_lo hε_hi).concaveOn
  obtain ⟨hlag, hprim⟩ :=
    kkt_stationarity_sufficient hconc hPstar hmu hnu hderiv hkkt hcs_mu hcs_nu
  refine ⟨hprim, ?_⟩
  have hL_eq : powerAllocLagrangian N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu nu P_star =
      dinkelbachObj N_t W_bw α_s α_e ε P_0 q_star P_star := by
    rw [powerAllocLagrangian_eq_dinkelbach_add, hcs_mu, hcs_nu]
    ring
  rw [← hL_eq]
  apply le_antisymm
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨Q, rfl⟩
    exact hlag Q.1 Q.2
  · refine le_csSup ?_ ⟨⟨P_star, mem_Ioi.mpr hPstar.1⟩, rfl⟩
    exact ⟨powerAllocLagrangian N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu nu P_star, by
      rintro _ ⟨Q, rfl⟩; exact hlag Q.1 Q.2⟩

/-- KKT stationarity necessity: any interior maximizer $P^\star > 0$ of
$P \mapsto \mathcal{L}(\mu, \nu, P)$ at which $G^{-1}(\varepsilon, \cdot)$ is differentiable
satisfies $(1 + \mu)\,\partial_P G^{-1}(\varepsilon, P^\star) - q^\star - \nu = 0$. -/
theorem kkt_stationarity_necessary {N_t : ℕ}
    {W_bw α_s α_e ε C_min P_0 P_max q_star mu nu P_star dR : ℝ}
    (hPstar : 0 < P_star)
    (hderiv : HasDerivAt (fun P ↦ secrecyOutageCapacity N_t W_bw α_s α_e ε P) dR P_star)
    (hmax : IsMaxFilter
      (powerAllocLagrangian N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu nu)
      (nhdsWithin P_star (Ioi (0 : ℝ))) P_star) :
    (1 + mu) * dR - q_star - nu = 0 := by
  have hmax_nhds : IsLocalMax
      (powerAllocLagrangian N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu nu) P_star := by
    rwa [IsLocalMax, ← nhdsWithin_eq_nhds.mpr (Ioi_mem_nhds hPstar)]
  have hlin : HasDerivAt (fun P : ℝ ↦ P_0 + P) 1 P_star := by
    simpa using (hasDerivAt_id P_star).const_add P_0
  have hnu_d : HasDerivAt (fun P : ℝ ↦ nu * P) nu P_star := by
    simpa using (hasDerivAt_id P_star).const_mul nu
  have h1 : HasDerivAt
      (fun P ↦ secrecyOutageCapacity N_t W_bw α_s α_e ε P - q_star * (P_0 + P) +
        mu * secrecyOutageCapacity N_t W_bw α_s α_e ε P - mu * C_min -
        nu * P + nu * P_max)
      (dR - q_star * 1 + mu * dR - nu) P_star :=
    ((((hderiv.sub (hlin.const_mul q_star)).add
      (hderiv.const_mul mu)).sub_const (mu * C_min)).sub hnu_d).add_const (nu * P_max)
  have hL_deriv : HasDerivAt
      (powerAllocLagrangian N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu nu)
      ((1 + mu) * dR - q_star - nu) P_star := by
    have hfun : powerAllocLagrangian N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu nu =
        fun P ↦ secrecyOutageCapacity N_t W_bw α_s α_e ε P - q_star * (P_0 + P) +
          mu * secrecyOutageCapacity N_t W_bw α_s α_e ε P - mu * C_min -
          nu * P + nu * P_max := by
      ext P
      simp only [powerAllocLagrangian_apply]
    rw [hfun]
    convert h1 using 1
    ring
  exact hmax_nhds.hasDerivAt_eq_zero hL_deriv

end ConcavityAndKKT

section DualSubgradientAndAlgorithm

/-- Projected dual subgradient update for $\mu$:
$\mu(n+1) = [\mu(n) - \Delta_\mu (G^{-1}(\varepsilon, P) - C_{\min})]^+$. -/
@[expose] noncomputable def dualStepMu
    (N_t : ℕ) (W_bw α_s α_e ε C_min delta_mu mu P : ℝ) : ℝ :=
  max 0 (mu - delta_mu * (secrecyOutageCapacity N_t W_bw α_s α_e ε P - C_min))

/-- Projected dual subgradient update for $\nu$:
$\nu(n+1) = [\nu(n) - \Delta_\nu (P_{\max} - P)]^+$. -/
@[expose] def dualStepNu
    (P_max delta_nu nu P : ℝ) : ℝ :=
  max 0 (nu - delta_nu * (P_max - P))

lemma dualStepMu_nonneg (N_t : ℕ) (W_bw α_s α_e ε C_min delta_mu mu P : ℝ) :
    0 ≤ dualStepMu N_t W_bw α_s α_e ε C_min delta_mu mu P := le_max_left 0 _

lemma dualStepNu_nonneg (P_max delta_nu nu P : ℝ) :
    0 ≤ dualStepNu P_max delta_nu nu P := le_max_left 0 _

/-- Subgradient property of $P \mapsto \mathcal{L}(\mu, \nu, P)$ for the convex dual function
$g(\mu, \nu)$ (`\label{eqn22}`, `\label{eqn24}`–`\label{eqn25}`): if $P$ maximizes
$\mathcal{L}(\mu, \nu, \cdot)$ on $(0, \infty)$, then
$s = \bigl(G^{-1}(\varepsilon, P) - C_{\min},\, P_{\max} - P\bigr)$ is a subgradient of $g$
at $(\mu, \nu)$. -/
theorem dualFun_subgradient_ineq {N_t : ℕ}
    {W_bw α_s α_e ε C_min P_0 P_max q_star mu nu mu' nu' P : ℝ}
    (hP : 0 < P)
    (hmax : ∀ Q ∈ Ioi (0 : ℝ),
      powerAllocLagrangian N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu nu Q ≤
        powerAllocLagrangian N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu nu P)
    (hbdd' : BddAbove (Set.range fun Q : Ioi (0 : ℝ) ↦
      powerAllocLagrangian N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu' nu' Q.1)) :
    powerAllocDualFun N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu nu +
      (secrecyOutageCapacity N_t W_bw α_s α_e ε P - C_min) * (mu' - mu) +
      (P_max - P) * (nu' - nu) ≤
    powerAllocDualFun N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu' nu' := by
  have hg_eq : powerAllocDualFun N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu nu =
      powerAllocLagrangian N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu nu P := by
    apply le_antisymm
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨Q, rfl⟩
      exact hmax Q.1 Q.2
    · refine le_csSup ?_ ⟨⟨P, mem_Ioi.mpr hP⟩, rfl⟩
      exact ⟨powerAllocLagrangian N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu nu P, by
        rintro _ ⟨Q, rfl⟩; exact hmax Q.1 Q.2⟩
  have hL'_eq : powerAllocLagrangian N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu' nu' P =
      powerAllocLagrangian N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu nu P +
        (secrecyOutageCapacity N_t W_bw α_s α_e ε P - C_min) * (mu' - mu) +
        (P_max - P) * (nu' - nu) := by
    dsimp [powerAllocLagrangian]
    ring
  rw [hg_eq, ← hL'_eq]
  exact le_csSup hbdd' ⟨⟨P, mem_Ioi.mpr hP⟩, rfl⟩

/-- Projected dual subgradient descent Lyapunov bound (`\label{eqn24}`–`\label{eqn25}`):
for any reference multipliers $\mu^\star \ge 0, \nu^\star \ge 0$ and step sizes
$\Delta_\mu, \Delta_\nu > 0$, one projected step reduces the squared dual distance up to the
dual gap and squared subgradient norm. -/
theorem dual_subgradient_step_sq_le {N_t : ℕ}
    {W_bw α_s α_e ε C_min P_0 P_max q_star delta_mu delta_nu mu nu mu_star nu_star P : ℝ}
    (hP : 0 < P) (hdelta_mu : 0 < delta_mu)
    (hmu_star : 0 ≤ mu_star) (hnu_star : 0 ≤ nu_star)
    (hmax : ∀ Q ∈ Ioi (0 : ℝ),
      powerAllocLagrangian N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu nu Q ≤
        powerAllocLagrangian N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu nu P)
    (hbdd_star : BddAbove (Set.range fun Q : Ioi (0 : ℝ) ↦
      powerAllocLagrangian N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu_star nu_star Q.1)) :
    let mu_next := dualStepMu N_t W_bw α_s α_e ε C_min delta_mu mu P
    let nu_next := dualStepNu P_max delta_nu nu P
    let s_mu := secrecyOutageCapacity N_t W_bw α_s α_e ε P - C_min
    let s_nu := P_max - P
    (mu_next - mu_star) ^ 2 + (nu_next - nu_star) ^ 2 ≤
      (mu - mu_star) ^ 2 + (nu - nu_star) ^ 2 -
        2 * delta_mu * (powerAllocDualFun N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu nu -
          powerAllocDualFun N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu_star nu_star) +
        2 * (delta_mu - delta_nu) * s_nu * (nu - nu_star) +
        delta_mu ^ 2 * s_mu ^ 2 + delta_nu ^ 2 * s_nu ^ 2 := by
  intro mu_next nu_next s_mu s_nu
  have hproj_mu : (mu_next - mu_star) ^ 2 ≤ (mu - delta_mu * s_mu - mu_star) ^ 2 := by
    dsimp [mu_next, dualStepMu, s_mu]
    rcases le_total 0 (mu - delta_mu * (secrecyOutageCapacity N_t W_bw α_s α_e ε P - C_min)) with
      hpos | hneg
    · rw [max_eq_right hpos]
    · rw [max_eq_left hneg]
      nlinarith
  have hproj_nu : (nu_next - nu_star) ^ 2 ≤ (nu - delta_nu * s_nu - nu_star) ^ 2 := by
    dsimp [nu_next, dualStepNu, s_nu]
    rcases le_total 0 (nu - delta_nu * (P_max - P)) with hpos | hneg
    · rw [max_eq_right hpos]
    · rw [max_eq_left hneg]
      nlinarith
  have hsubg := dualFun_subgradient_ineq hP hmax hbdd_star
  change powerAllocDualFun N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu nu +
    s_mu * (mu_star - mu) + s_nu * (nu_star - nu) ≤
    powerAllocDualFun N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu_star nu_star at hsubg
  have hdot : powerAllocDualFun N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu nu -
      powerAllocDualFun N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu_star nu_star ≤
      s_mu * (mu - mu_star) + s_nu * (nu - nu_star) := by
    linarith
  have hscaled : 2 * delta_mu *
      (powerAllocDualFun N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu nu -
        powerAllocDualFun N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu_star nu_star) ≤
      2 * delta_mu * (s_mu * (mu - mu_star) + s_nu * (nu - nu_star)) :=
    mul_le_mul_of_nonneg_left hdot (by linarith)
  calc
    (mu_next - mu_star) ^ 2 + (nu_next - nu_star) ^ 2
        ≤ (mu - delta_mu * s_mu - mu_star) ^ 2 + (nu - delta_nu * s_nu - nu_star) ^ 2 :=
          add_le_add hproj_mu hproj_nu
    _ = (mu - mu_star) ^ 2 + (nu - nu_star) ^ 2 -
          2 * delta_mu * (s_mu * (mu - mu_star) + s_nu * (nu - nu_star)) +
          2 * (delta_mu - delta_nu) * s_nu * (nu - nu_star) +
          delta_mu ^ 2 * s_mu ^ 2 + delta_nu ^ 2 * s_nu ^ 2 := by ring
    _ ≤ (mu - mu_star) ^ 2 + (nu - nu_star) ^ 2 -
          2 * delta_mu * (powerAllocDualFun N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu nu -
            powerAllocDualFun N_t W_bw α_s α_e ε C_min P_0 P_max q_star mu_star nu_star) +
          2 * (delta_mu - delta_nu) * s_nu * (nu - nu_star) +
          delta_mu ^ 2 * s_mu ^ 2 + delta_nu ^ 2 * s_nu ^ 2 := by linarith

/-- One outer Dinkelbach iteration update (Algorithm 1, Step 4): given candidate power
$P^\star > 0$, returns $q_{\mathrm{next}} = G^{-1}(\varepsilon, P^\star) / (P_0 + P^\star)$. -/
@[expose] noncomputable def dinkelbachUpdate
    (N_t : ℕ) (W_bw α_s α_e ε P_0 P_star : ℝ) : ℝ :=
  secrecyEnergyEfficiency (secrecyOutageCapacity N_t W_bw α_s α_e ε P_star) P_0 P_star

@[simp]
lemma dinkelbachUpdate_apply (N_t : ℕ) (W_bw α_s α_e ε P_0 P_star : ℝ) :
    dinkelbachUpdate N_t W_bw α_s α_e ε P_0 P_star =
      secrecyEnergyEfficiency (secrecyOutageCapacity N_t W_bw α_s α_e ε P_star) P_0 P_star := rfl

/-- Strict monotonicity of the Dinkelbach outer loop (Algorithm 1, Steps 3–4): whenever the
subproblem value satisfies $G^{-1}(\varepsilon, P^\star) - q^\star (P_0 + P^\star) > 0$,
the updated efficiency strictly improves: $q_{\mathrm{next}} > q^\star$. -/
theorem dinkelbachUpdate_strict_mono {N_t : ℕ}
    {W_bw α_s α_e ε P_0 q_star P_star : ℝ}
    (hP0 : 0 ≤ P_0) (hPstar : 0 < P_star)
    (hpos : 0 < dinkelbachObj N_t W_bw α_s α_e ε P_0 q_star P_star) :
    q_star < dinkelbachUpdate N_t W_bw α_s α_e ε P_0 P_star := by
  have hden : 0 < P_0 + P_star := by linarith
  simp only [dinkelbachObj_apply] at hpos
  simp only [dinkelbachUpdate_apply, secrecyEnergyEfficiency_apply]
  exact (lt_div_iff₀ hden).mpr (by linarith)

/-- Termination optimality gap of Algorithm 1 (Step 4): when
$\max_{P \in S} \bigl(G^{-1}(\varepsilon, P) - q^\star (P_0 + P)\bigr) \le \epsilon_{\mathrm{tol}}$
and $P_0 > 0$, every feasible power $P \in S$ satisfies
$\eta_{EE}(P) - q^\star \le \epsilon_{\mathrm{tol}} / P_0$. -/
theorem dinkelbach_suboptimality_bound {N_t : ℕ}
    {W_bw α_s α_e ε C_min P_0 P_max q_star eps_tol : ℝ}
    (hP0 : 0 < P_0) (heps_tol : 0 ≤ eps_tol)
    (hterm : ∀ P, isFeasiblePower N_t W_bw α_s α_e ε C_min P_max P →
      dinkelbachObj N_t W_bw α_s α_e ε P_0 q_star P ≤ eps_tol) :
    ∀ P, isFeasiblePower N_t W_bw α_s α_e ε C_min P_max P →
      secrecyEnergyEfficiency (secrecyOutageCapacity N_t W_bw α_s α_e ε P) P_0 P - q_star ≤
        eps_tol / P_0 := by
  intro P hP
  have hden : 0 < P_0 + P := by linarith [hP.1]
  have hle := hterm P hP
  simp only [dinkelbachObj_apply] at hle
  simp only [secrecyEnergyEfficiency_apply]
  have h1 : secrecyOutageCapacity N_t W_bw α_s α_e ε P / (P_0 + P) - q_star ≤
      eps_tol / (P_0 + P) := by
    rw [div_sub' hden.ne', div_le_div_iff₀ hden hden]
    nlinarith
  have h2 : eps_tol / (P_0 + P) ≤ eps_tol / P_0 :=
    div_le_div_of_nonneg_left heps_tol hP0 (by linarith [hP.1])
  exact h1.trans h2

/-- Finite-step termination of Algorithm 1's outer Dinkelbach iteration (Steps 3–4): for any
sequence $(q_k, P_k)_{k \in \mathbb{N}}$ with $P_k \in S$, $q_{k+1} = \eta_{EE}(P_k) \le q_{opt}$,
and $P_0 \ge 0$, $P_{\max} > 0$, every tolerance $\epsilon_{\mathrm{tol}} > 0$ is met within
finitely many iterations: $\exists k,\; F_{P_k}(q_k) \le \epsilon_{\mathrm{tol}}$. -/
theorem dinkelbach_finite_termination {N_t : ℕ}
    {W_bw α_s α_e ε C_min P_0 P_max q_opt eps_tol : ℝ}
    {q_seq P_seq : ℕ → ℝ}
    (hP0 : 0 ≤ P_0) (hPmax : 0 < P_max) (heps_tol : 0 < eps_tol)
    (hfeas : ∀ k, isFeasiblePower N_t W_bw α_s α_e ε C_min P_max (P_seq k))
    (hstep : ∀ k, q_seq (k + 1) = dinkelbachUpdate N_t W_bw α_s α_e ε P_0 (P_seq k))
    (hbdd : ∀ k, q_seq k ≤ q_opt) :
    ∃ k : ℕ, dinkelbachObj N_t W_bw α_s α_e ε P_0 (q_seq k) (P_seq k) ≤ eps_tol := by
  by_contra! hgt
  have hden_max : 0 < P_0 + P_max := by linarith
  have hinc : ∀ k, eps_tol / (P_0 + P_max) ≤ q_seq (k + 1) - q_seq k := by
    intro k
    have hk_feas := hfeas k
    have hden_k : 0 < P_0 + P_seq k := by linarith [hk_feas.1]
    have hden_le : P_0 + P_seq k ≤ P_0 + P_max := by linarith [hk_feas.2.1]
    have hpos_k : eps_tol < dinkelbachObj N_t W_bw α_s α_e ε P_0 (q_seq k) (P_seq k) := hgt k
    have hrem : dinkelbachObj N_t W_bw α_s α_e ε P_0 (q_seq k) (P_seq k) =
        (q_seq (k + 1) - q_seq k) * (P_0 + P_seq k) := by
      rw [hstep k, dinkelbachUpdate_apply, secrecyEnergyEfficiency_apply, dinkelbachObj_apply,
        sub_mul, div_mul_cancel₀ _ hden_k.ne']
    have hdiff_pos : 0 ≤ q_seq (k + 1) - q_seq k := by
      nlinarith [heps_tol, hpos_k, hrem]
    rw [div_le_iff₀ hden_max]
    nlinarith
  let step_min : ℝ := eps_tol / (P_0 + P_max)
  have hstep_pos : 0 < step_min := div_pos heps_tol hden_max
  have htele : ∀ K : ℕ, (K : ℝ) * step_min ≤ q_seq K - q_seq 0 := by
    intro K
    induction K with
    | zero => simp
    | succ m ih =>
      have hm := hinc m
      push_cast
      linarith
  obtain ⟨K, hK⟩ := exists_nat_gt ((q_opt - q_seq 0) / step_min)
  have h1 : q_opt - q_seq 0 < (K : ℝ) * step_min := (div_lt_iff₀ hstep_pos).mp hK
  linarith [htele K, hbdd K]

end DualSubgradientAndAlgorithm

end Papers.arxiv_1302_4805
