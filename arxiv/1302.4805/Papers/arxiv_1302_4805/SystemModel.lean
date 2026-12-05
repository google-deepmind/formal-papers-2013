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

public import PaperLib.Probability.Distributions.MonotonePushforward
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Relations

/-!
# Multi-Antenna Wiretap Downlink System Model with Switched-Beam Beamforming

Formalizes the physical-layer security system model and statistical SNR characterization from
Section II (`\label{eqn1}`–`\label{eqn10}`) of Xiaoming Chen and Lei Lei,
*Energy-Efficient Optimization for Physical Layer Security in Multi-Antenna Downlink Networks
with QoS Guarantee* (`arXiv:1302.4805v1`).

## Main declarations

- `beamGain` & `selectedBeamIndex`: switched-beam beamforming gain $|\mathbf{h}^H \mathbf{w}_i|^2$
  and optimal beam selection $i^\star = \arg\max_{1 \le i \le N_t} |\mathbf{h}^H \mathbf{w}_i|^2$.
- `legitimateReceivedSignal` & `eavesdropperReceivedSignal`: baseband received signals $y_s, y_e$
  (`\label{eqn2}`–`\label{eqn3}`) and signal-to-noise power identities.
- `legitimateSNR`, `eavesdropperSNR`, `channelCapacity`, `secrecyCapacity`: instantaneous SNRs
  $\gamma_s, \gamma_e$, channel capacities $C_s, C_e$, and secrecy capacity
  $C_{sec} = [C_s - C_e]^+$.
- `hasLaw_eavesdropperSNR` & `pdf_eavesdropperSNR_eq`: exponential law and PDF of $\gamma_e$.
- `probReal_legitimateSNR_le`, `legitimateSNRCdf`, & `legitimateSNRPdf`: order-statistic CDF
  $(1 - e^{-x/(P\alpha_s^2)})^{N_t}$ and PDF $f_{\gamma_s}(x)$ of $\gamma_s$.
- `indepFun_legitimateSNR_eavesdropperSNR`, `probReal_outageEvent_eq_double_integral`, &
  `probReal_outageEvent_eq_integral`: independence of $\gamma_s$ and $\gamma_e$ and double/single
  integral representations of the secrecy outage probability.
- `exists_wiretap_channel_realization`: canonical probability-space realization of the i.i.d.
  CSCG wiretap channel model for any $N_t \ge 1$.

## Source correspondence

- `\label{eqn1}`: `beamGain`, `selectedBeamIndex`, `beamGain_selectedBeamIndex_eq_sup'`.
- `\label{eqn2}`–`\label{eqn3}`: `legitimateReceivedSignal`, `eavesdropperReceivedSignal`,
  `norm_sq_legitimateSignalComponent`, `norm_sq_eavesdropperSignalComponent`,
  `legitimateSNR`, `eavesdropperSNR`.
- `\label{eqn4}`–`\label{eqn5}`: `channelCapacity`, `secrecyCapacity`.
- `\label{eqn7}`–`\label{eqn8}`: `outageThresholdSNR`, `outage_rate_gt_iff_snr_lt`,
  `probReal_outageEvent_eq_double_integral`, `probReal_outageEvent_eq_integral`.
- `\label{eqn9}`: `hasLaw_eavesdropperSNR`, `pdf_eavesdropperSNR_eq`.
- `\label{eqn10}`: `legitimateSNRCdf`, `legitimateSNRPdf`, `probReal_legitimateSNR_le`,
  `hasDerivAt_legitimateSNRCdf`, `integral_legitimateSNRPdf_eq_cdf`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1302_4805

open MeasureTheory ProbabilityTheory Set
open scoped Matrix ENNReal ComplexOrder

section Beamforming

variable {N_t : ℕ}

/-- Beamforming power gain $|\mathbf{h}^H \mathbf{w}_i|^2$ along the $i$-th column $\mathbf{w}_i$
of the $N_t \times N_t$ beamforming matrix $W$, realized as $\|(W^H \mathbf{h})_i\|^2$. -/
@[expose] noncomputable def beamGain
    (W : Matrix (Fin N_t) (Fin N_t) ℂ) (h : Fin N_t → ℂ) (i : Fin N_t) : ℝ :=
  ‖(Wᴴ *ᵥ h) i‖ ^ 2

lemma beamGain_def :
    (beamGain : Matrix (Fin N_t) (Fin N_t) ℂ → (Fin N_t → ℂ) → Fin N_t → ℝ) =
      fun W h i ↦ ‖(Wᴴ *ᵥ h) i‖ ^ 2 := rfl

@[simp]
lemma beamGain_apply (W : Matrix (Fin N_t) (Fin N_t) ℂ) (h : Fin N_t → ℂ) (i : Fin N_t) :
    beamGain W h i = ‖(Wᴴ *ᵥ h) i‖ ^ 2 := rfl

lemma beamGain_nonneg (W : Matrix (Fin N_t) (Fin N_t) ℂ) (h : Fin N_t → ℂ) (i : Fin N_t) :
    0 ≤ beamGain W h i := sq_nonneg _

/-- Algebraic equivalence between $\|(W^H \mathbf{h})_i\|^2$ and $|\mathbf{h}^H \mathbf{w}_i|^2$
where $\mathbf{w}_i$ is the $i$-th column of $W$. -/
lemma beamGain_eq_norm_star_dotProduct
    (W : Matrix (Fin N_t) (Fin N_t) ℂ) (h : Fin N_t → ℂ) (i : Fin N_t) :
    beamGain W h i = ‖star h ⬝ᵥ fun k ↦ W k i‖ ^ 2 := by
  rw [beamGain_apply]
  have hconj : star ((Wᴴ *ᵥ h) i) = star h ⬝ᵥ fun k ↦ W k i := by
    simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
  rw [← hconj, norm_star]

lemma measurable_beamGain (W : Matrix (Fin N_t) (Fin N_t) ℂ) (i : Fin N_t) :
    Measurable fun h : Fin N_t → ℂ ↦ beamGain W h i := by
  have hlin : Continuous fun h : Fin N_t → ℂ ↦ (Wᴴ *ᵥ h) i := by
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  exact ((continuous_norm.comp hlin).pow 2).measurable

/-- Optimal switched-beam index
$i^\star = \arg\max_{1 \le i \le N_t} |\mathbf{h}^H \mathbf{w}_i|^2$, breaking ties canonically
by choosing the smallest maximizing index in `Fin N_t`. -/
noncomputable def selectedBeamIndex [NeZero N_t]
    (W : Matrix (Fin N_t) (Fin N_t) ℂ) (h : Fin N_t → ℂ) : Fin N_t := by
  classical
  have hex : (Finset.univ.filter fun idx : Fin N_t ↦
      ∀ j : Fin N_t, beamGain W h j ≤ beamGain W h idx).Nonempty := by
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_max_image Finset.univ (beamGain W h) Finset.univ_nonempty
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, fun j ↦ hi₀ j (Finset.mem_univ j)⟩⟩
  exact (Finset.univ.filter fun idx : Fin N_t ↦
    ∀ j : Fin N_t, beamGain W h j ≤ beamGain W h idx).min' hex

lemma beamGain_le_selectedBeamIndex [NeZero N_t]
    (W : Matrix (Fin N_t) (Fin N_t) ℂ) (h : Fin N_t → ℂ) (j : Fin N_t) :
    beamGain W h j ≤ beamGain W h (selectedBeamIndex W h) := by
  classical
  have hex : (Finset.univ.filter fun idx : Fin N_t ↦
      ∀ k : Fin N_t, beamGain W h k ≤ beamGain W h idx).Nonempty := by
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_max_image Finset.univ (beamGain W h) Finset.univ_nonempty
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, fun k ↦ hi₀ k (Finset.mem_univ k)⟩⟩
  have hmem := Finset.min'_mem
    (Finset.univ.filter fun idx : Fin N_t ↦ ∀ k : Fin N_t, beamGain W h k ≤ beamGain W h idx) hex
  exact (Finset.mem_filter.mp hmem).2 j

lemma beamGain_selectedBeamIndex_eq_sup' [NeZero N_t]
    (W : Matrix (Fin N_t) (Fin N_t) ℂ) (h : Fin N_t → ℂ) :
    beamGain W h (selectedBeamIndex W h) =
      Finset.univ.sup' Finset.univ_nonempty (fun idx ↦ beamGain W h idx) := by
  apply le_antisymm
  · exact Finset.le_sup' (fun idx ↦ beamGain W h idx) (Finset.mem_univ _)
  · exact Finset.sup'_le _ _ fun j _ ↦ beamGain_le_selectedBeamIndex W h j

lemma selectedBeamIndex_eq_iff [NeZero N_t]
    (W : Matrix (Fin N_t) (Fin N_t) ℂ) (h : Fin N_t → ℂ) (i : Fin N_t) :
    selectedBeamIndex W h = i ↔
      (∀ j : Fin N_t, beamGain W h j ≤ beamGain W h i) ∧
        ∀ k < i, ¬ ∀ j : Fin N_t, beamGain W h j ≤ beamGain W h k := by
  classical
  set S := Finset.univ.filter fun idx : Fin N_t ↦
    ∀ j : Fin N_t, beamGain W h j ≤ beamGain W h idx
  have hex : S.Nonempty := by
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_max_image Finset.univ (beamGain W h) Finset.univ_nonempty
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, fun j ↦ hi₀ j (Finset.mem_univ j)⟩⟩
  change S.min' hex = i ↔ _
  constructor
  · rintro rfl
    refine ⟨(Finset.mem_filter.mp (Finset.min'_mem S hex)).2, fun k hk hmax ↦ ?_⟩
    have hkmem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hmax⟩
    exact not_lt_of_ge (Finset.min'_le S k hkmem) hk
  · rintro ⟨hmax, hmin⟩
    have himem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmax⟩
    apply le_antisymm (Finset.min'_le S i himem)
    by_contra! hlt
    exact hmin (S.min' hex) hlt (Finset.mem_filter.mp (Finset.min'_mem S hex)).2

lemma measurable_selectedBeamIndex [NeZero N_t] (W : Matrix (Fin N_t) (Fin N_t) ℂ) :
    Measurable (selectedBeamIndex W) := by
  classical
  refine measurable_to_countable fun (x₀ : Fin N_t → ℂ) ↦ ?_
  set i := selectedBeamIndex W x₀
  have hpre : selectedBeamIndex W ⁻¹' ({i} : Set (Fin N_t)) =
      (⋂ j : Fin N_t, {x : Fin N_t → ℂ | beamGain W x j ≤ beamGain W x i}) ∩
        ⋂ (k : Fin N_t) (_ : k < i),
          (⋂ j : Fin N_t, {x : Fin N_t → ℂ | beamGain W x j ≤ beamGain W x k})ᶜ := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, selectedBeamIndex_eq_iff, mem_inter_iff,
      mem_iInter, mem_ofPred_eq, mem_compl_iff]
  rw [hpre]
  refine MeasurableSet.inter (MeasurableSet.iInter fun j ↦ ?_) (MeasurableSet.iInter fun k ↦ ?_)
  · exact measurableSet_le (measurable_beamGain W j) (measurable_beamGain W i)
  · refine MeasurableSet.iInter fun _ ↦ (MeasurableSet.iInter fun j ↦ ?_).compl
    exact measurableSet_le (measurable_beamGain W j) (measurable_beamGain W k)

attribute [local irreducible] selectedBeamIndex

/-- Baseband received signal $y_s = \sqrt{P}\alpha_s \mathbf{h}^H \mathbf{w}_{i^\star} x + n_s$
at the secure user. -/
@[expose] noncomputable def legitimateReceivedSignal [NeZero N_t] (P α_s : ℝ)
    (W : Matrix (Fin N_t) (Fin N_t) ℂ) (h : Fin N_t → ℂ) (x n_s : ℂ) : ℂ :=
  ((Real.sqrt P : ℂ) * (α_s : ℂ) * (star h ⬝ᵥ fun k ↦ W k (selectedBeamIndex W h))) * x + n_s

lemma legitimateReceivedSignal_def [NeZero N_t] :
    @legitimateReceivedSignal N_t _ =
      fun (P α_s : ℝ) (W : Matrix (Fin N_t) (Fin N_t) ℂ) (h : Fin N_t → ℂ) (x n_s : ℂ) ↦
        ((Real.sqrt P : ℂ) * (α_s : ℂ) * (star h ⬝ᵥ fun k ↦ W k (selectedBeamIndex W h))) * x +
          n_s := rfl

@[simp]
lemma legitimateReceivedSignal_apply [NeZero N_t] (P α_s : ℝ)
    (W : Matrix (Fin N_t) (Fin N_t) ℂ) (h : Fin N_t → ℂ) (x n_s : ℂ) :
    legitimateReceivedSignal P α_s W h x n_s =
      ((Real.sqrt P : ℂ) * (α_s : ℂ) * (star h ⬝ᵥ fun k ↦ W k (selectedBeamIndex W h))) * x +
        n_s := rfl

/-- Baseband received signal $y_e = \sqrt{P}\alpha_e \mathbf{g}^H \mathbf{w}_{i^\star} x + n_e$
at the passive eavesdropper. -/
@[expose] noncomputable def eavesdropperReceivedSignal [NeZero N_t] (P α_e : ℝ)
    (W : Matrix (Fin N_t) (Fin N_t) ℂ) (h g : Fin N_t → ℂ) (x n_e : ℂ) : ℂ :=
  ((Real.sqrt P : ℂ) * (α_e : ℂ) * (star g ⬝ᵥ fun k ↦ W k (selectedBeamIndex W h))) * x + n_e

lemma eavesdropperReceivedSignal_def [NeZero N_t] :
    @eavesdropperReceivedSignal N_t _ =
      fun (P α_e : ℝ) (W : Matrix (Fin N_t) (Fin N_t) ℂ) (h g : Fin N_t → ℂ) (x n_e : ℂ) ↦
        ((Real.sqrt P : ℂ) * (α_e : ℂ) * (star g ⬝ᵥ fun k ↦ W k (selectedBeamIndex W h))) * x +
          n_e := rfl

@[simp]
lemma eavesdropperReceivedSignal_apply [NeZero N_t] (P α_e : ℝ)
    (W : Matrix (Fin N_t) (Fin N_t) ℂ) (h g : Fin N_t → ℂ) (x n_e : ℂ) :
    eavesdropperReceivedSignal P α_e W h g x n_e =
      ((Real.sqrt P : ℂ) * (α_e : ℂ) * (star g ⬝ᵥ fun k ↦ W k (selectedBeamIndex W h))) * x +
        n_e := rfl

/-- Instantaneous legitimate SNR $\gamma_s = P \alpha_s^2 |\mathbf{h}^H \mathbf{w}_{i^\star}|^2$
at the secure user (`\label{eqn2}`–`\label{eqn4}`). -/
@[expose] noncomputable def legitimateSNR [NeZero N_t] (P α_s : ℝ)
    (W : Matrix (Fin N_t) (Fin N_t) ℂ) (h : Fin N_t → ℂ) : ℝ :=
  P * α_s ^ 2 * beamGain W h (selectedBeamIndex W h)

lemma legitimateSNR_def [NeZero N_t] :
    @legitimateSNR N_t _ = fun P α_s W h ↦ P * α_s ^ 2 * beamGain W h (selectedBeamIndex W h) :=
  rfl

@[simp]
lemma legitimateSNR_apply [NeZero N_t] (P α_s : ℝ)
    (W : Matrix (Fin N_t) (Fin N_t) ℂ) (h : Fin N_t → ℂ) :
    legitimateSNR P α_s W h = P * α_s ^ 2 * beamGain W h (selectedBeamIndex W h) := rfl

lemma legitimateSNR_nonneg [NeZero N_t] {P : ℝ} (hP : 0 ≤ P) (α_s : ℝ)
    (W : Matrix (Fin N_t) (Fin N_t) ℂ) (h : Fin N_t → ℂ) :
    0 ≤ legitimateSNR P α_s W h :=
  mul_nonneg (mul_nonneg hP (sq_nonneg α_s)) (beamGain_nonneg W h _)

lemma measurable_legitimateSNR [NeZero N_t] (P α_s : ℝ) (W : Matrix (Fin N_t) (Fin N_t) ℂ) :
    Measurable (legitimateSNR P α_s W) := by
  have heq : legitimateSNR P α_s W =
      fun x : Fin N_t → ℂ ↦ P * α_s ^ 2 *
        Finset.univ.sup' Finset.univ_nonempty (fun idx x ↦ beamGain W x idx) x := by
    ext x
    rw [legitimateSNR_apply, beamGain_selectedBeamIndex_eq_sup', Finset.sup'_apply]
  rw [heq]
  exact measurable_const.mul (Finset.measurable_sup' Finset.univ_nonempty
    fun idx _ ↦ measurable_beamGain W idx)

/-- Instantaneous eavesdropper SNR $\gamma_e = P \alpha_e^2 |\mathbf{g}^H \mathbf{w}_{i^\star}|^2$
(`\label{eqn3}`–`\label{eqn5}`). -/
@[expose] noncomputable def eavesdropperSNR [NeZero N_t] (P α_e : ℝ)
    (W : Matrix (Fin N_t) (Fin N_t) ℂ) (h g : Fin N_t → ℂ) : ℝ :=
  P * α_e ^ 2 * beamGain W g (selectedBeamIndex W h)

lemma eavesdropperSNR_def [NeZero N_t] :
    @eavesdropperSNR N_t _ =
      fun P α_e W h g ↦ P * α_e ^ 2 * beamGain W g (selectedBeamIndex W h) := rfl

@[simp]
lemma eavesdropperSNR_apply [NeZero N_t] (P α_e : ℝ)
    (W : Matrix (Fin N_t) (Fin N_t) ℂ) (h g : Fin N_t → ℂ) :
    eavesdropperSNR P α_e W h g = P * α_e ^ 2 * beamGain W g (selectedBeamIndex W h) := rfl

lemma eavesdropperSNR_nonneg [NeZero N_t] {P : ℝ} (hP : 0 ≤ P) (α_e : ℝ)
    (W : Matrix (Fin N_t) (Fin N_t) ℂ) (h g : Fin N_t → ℂ) :
    0 ≤ eavesdropperSNR P α_e W h g :=
  mul_nonneg (mul_nonneg hP (sq_nonneg α_e)) (beamGain_nonneg W g _)

lemma measurable_eavesdropperSNR [NeZero N_t] (P α_e : ℝ) (W : Matrix (Fin N_t) (Fin N_t) ℂ)
    {Ω : Type*} [MeasurableSpace Ω] {h g : Ω → Fin N_t → ℂ}
    (hh : Measurable h) (hg : Measurable g) :
    Measurable fun ω ↦ eavesdropperSNR P α_e W (h ω) (g ω) := by
  have heq : (fun ω ↦ eavesdropperSNR P α_e W (h ω) (g ω)) =
      fun ω ↦ ∑ i : Fin N_t,
        Set.indicator {x : Fin N_t → ℂ | selectedBeamIndex W x = i} (fun _ ↦ (1 : ℝ)) (h ω) *
          (P * α_e ^ 2 * beamGain W (g ω) i) := by
    ext ω
    simp only [eavesdropperSNR_apply, indicator, mem_ofPred_eq, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (selectedBeamIndex W (h ω))]
    · simp
    · intro b _ hb
      simp [hb.symm]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.mul ?_ ?_
  · exact (measurable_const.indicator
      (measurable_selectedBeamIndex W (measurableSet_singleton i))).comp hh
  · exact (measurable_const.mul (measurable_beamGain W i)).comp hg

/-- Channel capacity $C(\gamma) = W_{bw} \log_2(1 + \gamma)$. -/
@[expose] noncomputable def channelCapacity (W_bw γ : ℝ) : ℝ :=
  W_bw * Real.logb 2 (1 + γ)

lemma channelCapacity_def :
    @channelCapacity = fun W_bw γ ↦ W_bw * Real.logb 2 (1 + γ) := rfl

@[simp]
lemma channelCapacity_apply (W_bw γ : ℝ) :
    channelCapacity W_bw γ = W_bw * Real.logb 2 (1 + γ) := rfl

/-- Secrecy capacity $C_{sec} = [C_s - C_e]^+ = \max(C_s - C_e, 0)$. -/
@[expose] noncomputable def secrecyCapacity (W_bw γ_s γ_e : ℝ) : ℝ :=
  max (channelCapacity W_bw γ_s - channelCapacity W_bw γ_e) 0

lemma secrecyCapacity_def :
    @secrecyCapacity = fun W_bw γ_s γ_e ↦
      max (channelCapacity W_bw γ_s - channelCapacity W_bw γ_e) 0 := rfl

@[simp]
lemma secrecyCapacity_apply (W_bw γ_s γ_e : ℝ) :
    secrecyCapacity W_bw γ_s γ_e =
      max (channelCapacity W_bw γ_s - channelCapacity W_bw γ_e) 0 := rfl

lemma secrecyCapacity_pos_iff (W_bw γ_s γ_e : ℝ) :
    0 < secrecyCapacity W_bw γ_s γ_e ↔
      0 < channelCapacity W_bw γ_s - channelCapacity W_bw γ_e := by
  simp [secrecyCapacity_apply]

/-- SNR threshold $2^{R_{sec}/W_{bw}}(1 + y) - 1$ appearing in the outage probability integral. -/
@[expose] noncomputable def outageThresholdSNR (W_bw R_sec y : ℝ) : ℝ :=
  (2 : ℝ) ^ (R_sec / W_bw) * (1 + y) - 1

lemma outageThresholdSNR_def :
    @outageThresholdSNR = fun W_bw R_sec y ↦ (2 : ℝ) ^ (R_sec / W_bw) * (1 + y) - 1 := rfl

@[simp]
lemma outageThresholdSNR_apply (W_bw R_sec y : ℝ) :
    outageThresholdSNR W_bw R_sec y = (2 : ℝ) ^ (R_sec / W_bw) * (1 + y) - 1 := rfl

lemma outageThresholdSNR_nonneg {W_bw R_sec y : ℝ}
    (hW : 0 < W_bw) (hR : 0 ≤ R_sec) (hy : 0 ≤ y) :
    0 ≤ outageThresholdSNR W_bw R_sec y := by
  rw [outageThresholdSNR_apply]
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (R_sec / W_bw) :=
    Real.one_le_rpow (by norm_num) (div_nonneg hR hW.le)
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (R_sec / W_bw) * (1 + y) := by
    nlinarith
  linarith

/-- Equivalence between $R_{sec} > C_s - C_e$ and $\gamma_s < 2^{R_{sec}/W_{bw}}(1 + \gamma_e) - 1$
(`\label{eqn7}` to `\label{eqn8}`). -/
theorem outage_rate_gt_iff_snr_lt {W_bw γ_s γ_e R_sec : ℝ}
    (hW : 0 < W_bw) (hγs : -1 < γ_s) (hγe : -1 < γ_e) :
    channelCapacity W_bw γ_s - channelCapacity W_bw γ_e < R_sec ↔
      γ_s < outageThresholdSNR W_bw R_sec γ_e := by
  have h1s : 0 < 1 + γ_s := by linarith
  have h1e : 0 < 1 + γ_e := by linarith
  have htwo : (1 : ℝ) < 2 := by norm_num
  rw [channelCapacity_apply, channelCapacity_apply, outageThresholdSNR_apply,
    ← mul_sub, ← Real.logb_div h1s.ne' h1e.ne', mul_comm W_bw, ← lt_div_iff₀ hW]
  have hdivpos : 0 < (1 + γ_s) / (1 + γ_e) := div_pos h1s h1e
  rw [Real.logb_lt_iff_lt_rpow htwo hdivpos, div_lt_iff₀ h1e]
  constructor <;> intro h <;> linarith

/-- Cumulative distribution function $F_{\gamma_s}(x) = (1 - \exp(-x/(P\alpha_s^2)))^{N_t}$ for
$x \ge 0$. -/
@[expose] noncomputable def legitimateSNRCdf (N_t : ℕ) (P α_s x : ℝ) : ℝ :=
  if 0 ≤ x then (1 - Real.exp (-(x / (P * α_s ^ 2)))) ^ N_t else 0

lemma legitimateSNRCdf_def :
    @legitimateSNRCdf = fun N_t P α_s x ↦
      if 0 ≤ x then (1 - Real.exp (-(x / (P * α_s ^ 2)))) ^ N_t else 0 := rfl

lemma legitimateSNRCdf_of_nonneg (N_t : ℕ) (P α_s : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    legitimateSNRCdf N_t P α_s x = (1 - Real.exp (-(x / (P * α_s ^ 2)))) ^ N_t := by
  simp [legitimateSNRCdf, hx]

lemma legitimateSNRCdf_of_neg (N_t : ℕ) (P α_s : ℝ) {x : ℝ} (hx : x < 0) :
    legitimateSNRCdf N_t P α_s x = 0 := by
  simp [legitimateSNRCdf, not_le.mpr hx]

/-- Probability density function
$f_{\gamma_s}(x) = \frac{N_t}{P\alpha_s^2}(1 - e^{-x/(P\alpha_s^2)})^{N_t - 1}
e^{-x/(P\alpha_s^2)}$ of the legitimate SNR $\gamma_s$ for $x \ge 0$. -/
@[expose] noncomputable def legitimateSNRPdf (N_t : ℕ) (P α_s x : ℝ) : ℝ :=
  if 0 ≤ x then
    (N_t : ℝ) / (P * α_s ^ 2) *
      (1 - Real.exp (-(x / (P * α_s ^ 2)))) ^ (N_t - 1) *
      Real.exp (-(x / (P * α_s ^ 2)))
  else 0

lemma legitimateSNRPdf_def :
    @legitimateSNRPdf = fun (N_t : ℕ) P α_s x ↦
      if 0 ≤ x then
        (N_t : ℝ) / (P * α_s ^ 2) *
          (1 - Real.exp (-(x / (P * α_s ^ 2)))) ^ (N_t - 1) *
          Real.exp (-(x / (P * α_s ^ 2)))
      else 0 := rfl

lemma legitimateSNRPdf_of_nonneg (N_t : ℕ) (P α_s : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    legitimateSNRPdf N_t P α_s x =
      (N_t : ℝ) / (P * α_s ^ 2) *
        (1 - Real.exp (-(x / (P * α_s ^ 2)))) ^ (N_t - 1) *
        Real.exp (-(x / (P * α_s ^ 2))) := by
  simp [legitimateSNRPdf, hx]

lemma legitimateSNRPdf_of_neg (N_t : ℕ) (P α_s : ℝ) {x : ℝ} (hx : x < 0) :
    legitimateSNRPdf N_t P α_s x = 0 := by
  simp [legitimateSNRPdf, not_le.mpr hx]

/-- Instantaneous signal component norm-squared identity $|y_s - n_s|^2 = \gamma_s |x|^2$
linking `\label{eqn2}` to `\label{eqn4}`. -/
theorem norm_sq_legitimateSignalComponent [NeZero N_t] {P : ℝ} (hP : 0 ≤ P) (α_s : ℝ)
    (W : Matrix (Fin N_t) (Fin N_t) ℂ) (h : Fin N_t → ℂ) (x n_s : ℂ) :
    ‖legitimateReceivedSignal P α_s W h x n_s - n_s‖ ^ 2 =
      legitimateSNR P α_s W h * ‖x‖ ^ 2 := by
  rw [legitimateReceivedSignal_apply, add_sub_cancel_right, norm_mul, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_real, mul_pow, mul_pow, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt hP,
    ← beamGain_eq_norm_star_dotProduct, legitimateSNR_apply]

/-- Instantaneous signal component norm-squared identity $|y_e - n_e|^2 = \gamma_e |x|^2$
linking `\label{eqn3}` to `\label{eqn5}`. -/
theorem norm_sq_eavesdropperSignalComponent [NeZero N_t] {P : ℝ} (hP : 0 ≤ P) (α_e : ℝ)
    (W : Matrix (Fin N_t) (Fin N_t) ℂ) (h g : Fin N_t → ℂ) (x n_e : ℂ) :
    ‖eavesdropperReceivedSignal P α_e W h g x n_e - n_e‖ ^ 2 =
      eavesdropperSNR P α_e W h g * ‖x‖ ^ 2 := by
  rw [eavesdropperReceivedSignal_apply, add_sub_cancel_right, norm_mul, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_real, mul_pow, mul_pow, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt hP,
    ← beamGain_eq_norm_star_dotProduct, eavesdropperSNR_apply]

private lemma hasDerivAt_orderStatCdfAux (N_t : ℕ) (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 - Real.exp (-(t / c))) ^ N_t)
      ((N_t : ℝ) / c * (1 - Real.exp (-(x / c))) ^ (N_t - 1) * Real.exp (-(x / c))) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -(t / c)) (-(1 / c)) x :=
    ((hasDerivAt_id' x).div_const c).neg
  have h2 : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-(t / c)))
      (Real.exp (-(x / c)) * (1 / c)) x := by
    convert (hasDerivAt_const x (1 : ℝ)).sub h1.exp using 1
    ring
  convert h2.pow N_t using 1
  ring

/-- Derivative of the legitimate SNR CDF $F_{\gamma_s}$ on $(0, \infty)$ equals $f_{\gamma_s}$. -/
theorem hasDerivAt_legitimateSNRCdf {N_t : ℕ} {P α_s x : ℝ} (hx : 0 < x) :
    HasDerivAt (legitimateSNRCdf N_t P α_s) (legitimateSNRPdf N_t P α_s x) x := by
  rw [legitimateSNRPdf_of_nonneg N_t P α_s hx.le]
  refine (hasDerivAt_orderStatCdfAux N_t (P * α_s ^ 2) x).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with t ht
  exact legitimateSNRCdf_of_nonneg N_t P α_s (mem_Ioi.mp ht).le

/-- Fundamental theorem of calculus linking $f_{\gamma_s}$ and $F_{\gamma_s}$ on $[0, t]$:
$\int_0^t f_{\gamma_s}(x)\,dx = F_{\gamma_s}(t)$ for $t \ge 0$. -/
theorem integral_legitimateSNRPdf_eq_cdf {N_t : ℕ} [NeZero N_t]
    {P α_s t : ℝ} (ht : 0 ≤ t) :
    ∫ x in Ioc 0 t, legitimateSNRPdf N_t P α_s x = legitimateSNRCdf N_t P α_s t := by
  set c : ℝ := P * α_s ^ 2
  let F₀ : ℝ → ℝ := fun x ↦ (1 - Real.exp (-(x / c))) ^ N_t
  let f₀ : ℝ → ℝ := fun x ↦
    (N_t : ℝ) / c * (1 - Real.exp (-(x / c))) ^ (N_t - 1) * Real.exp (-(x / c))
  have hderiv : ∀ x ∈ uIcc 0 t, HasDerivAt F₀ (f₀ x) x :=
    fun x _ ↦ hasDerivAt_orderStatCdfAux N_t c x
  have hcont : Continuous f₀ := by
    dsimp [f₀]
    fun_prop
  have hftc : ∫ x in (0 : ℝ)..t, f₀ x = F₀ t - F₀ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 t)
  have hF0 : F₀ 0 = 0 := by
    simp [F₀, zero_pow (NeZero.ne N_t)]
  rw [intervalIntegral.integral_of_le ht, hF0, sub_zero] at hftc
  have hcongr : ∫ x in Ioc 0 t, legitimateSNRPdf N_t P α_s x = ∫ x in Ioc 0 t, f₀ x := by
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    exact legitimateSNRPdf_of_nonneg N_t P α_s (mem_Ioc.mp hx).1.le
  rw [hcongr, hftc, legitimateSNRCdf_of_nonneg N_t P α_s ht]

end Beamforming

section StatisticalLaws

private noncomputable def stdCSCGMeasure (N_t : ℕ) : Measure (Fin N_t → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure
    (0 : Fin N_t → ℂ) (1 : Matrix (Fin N_t) (Fin N_t) ℂ)

private lemma unitary_conjTranspose_mul_self {N_t : ℕ}
    {W : Matrix (Fin N_t) (Fin N_t) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin N_t) ℂ) :
    Wᴴ * W = 1 :=
  (Matrix.mem_unitaryGroup_iff').mp hW

private lemma posSemidef_one_complex (N_t : ℕ) :
    (1 : Matrix (Fin N_t) (Fin N_t) ℂ).PosSemidef :=
  Matrix.PosSemidef.one

private lemma mul_sup'_eq_sup'_mul {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {c : ℝ} (hc : 0 ≤ c) (f : ι → ℝ) :
    c * s.sup' hs f = s.sup' hs (fun i ↦ c * f i) := by
  apply le_antisymm
  · obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup' hs f
    rw [hmax]
    exact Finset.le_sup' (fun i ↦ c * f i) hi₀
  · refine Finset.sup'_le hs _ fun i hi ↦ ?_
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' f hi) hc

private lemma hasLaw_row_of_unitary {N_t : ℕ}
    {W : Matrix (Fin N_t) (Fin N_t) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin N_t) ℂ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → Fin N_t → ℂ} (hZ : HasLaw Z (stdCSCGMeasure N_t) μ)
    (i : Fin N_t) :
    HasLaw (fun ω ↦ (Wᴴ *ᵥ Z ω) i) stdComplexGaussianMeasure μ := by
  have haff := hZ.affine_properComplexGaussianMeasure (posSemidef_one_complex N_t) Wᴴ
    (0 : Fin N_t → ℂ)
  have hcov : Wᴴ * (1 : Matrix (Fin N_t) (Fin N_t) ℂ) * Wᴴᴴ = 1 := by
    rw [Matrix.mul_one, Matrix.conjTranspose_conjTranspose, unitary_conjTranspose_mul_self hW]
  simp only [Matrix.mulVec_zero, add_zero, hcov] at haff
  have hpi : TauCeti.Probability.properComplexGaussianMeasure
      (0 : Fin N_t → ℂ) (1 : Matrix (Fin N_t) (Fin N_t) ℂ) =
      Measure.pi (fun _ : Fin N_t ↦ stdComplexGaussianMeasure) :=
    properComplexGaussianMeasure_zero_one_eq_pi (Fin N_t)
  rw [hpi] at haff
  have heval : Measurable (fun v : Fin N_t → ℂ ↦ v i) := measurable_pi_apply i
  refine ⟨heval.comp_aemeasurable haff.aemeasurable, ?_⟩
  change Measure.map ((fun v ↦ v i) ∘ fun ω ↦ Wᴴ *ᵥ Z ω) μ = stdComplexGaussianMeasure
  rw [← AEMeasurable.map_map_of_aemeasurable heval.aemeasurable haff.aemeasurable, haff.map_eq,
    (measurePreserving_eval (fun _ : Fin N_t ↦ stdComplexGaussianMeasure) i).map_eq]

private lemma hasLaw_scaled_beamGain_fixed {N_t : ℕ}
    {W : Matrix (Fin N_t) (Fin N_t) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin N_t) ℂ)
    {c : ℝ} (hc : 0 < c)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → Fin N_t → ℂ} (hZ : HasLaw Z (stdCSCGMeasure N_t) μ)
    (i : Fin N_t) :
    HasLaw (fun ω ↦ c * beamGain W (Z ω) i) (expMeasure c⁻¹) μ := by
  simpa only [beamGain_apply] using
    hasLaw_mul_norm_sq_of_stdComplexGaussian (hasLaw_row_of_unitary hW hZ i) hc

private lemma indepFun_selectedBeamIndex_beamGain {N_t : ℕ} [NeZero N_t]
    (W : Matrix (Fin N_t) (Fin N_t) ℂ) (c : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {h g : Ω → Fin N_t → ℂ} (hind : IndepFun h g μ) (i : Fin N_t) :
    IndepFun (fun ω ↦ selectedBeamIndex W (h ω))
      (fun ω ↦ c * beamGain W (g ω) i) μ :=
  hind.comp (measurable_selectedBeamIndex W)
    (measurable_const.mul (measurable_beamGain W i))

/-- Distribution of the eavesdropper SNR $\gamma_e \sim \mathrm{Exp}((P\alpha_e^2)^{-1})$. -/
theorem hasLaw_eavesdropperSNR {N_t : ℕ} [NeZero N_t]
    {W : Matrix (Fin N_t) (Fin N_t) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin N_t) ℂ)
    {P α_e : ℝ} (hP : 0 < P) (hαe : 0 < α_e)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h g : Ω → Fin N_t → ℂ} (hh_meas : Measurable h) (hg_meas : Measurable g)
    (hind : IndepFun h g μ)
    (hg : HasLaw g (TauCeti.Probability.properComplexGaussianMeasure
      (0 : Fin N_t → ℂ) (1 : Matrix (Fin N_t) (Fin N_t) ℂ)) μ) :
    HasLaw (fun ω ↦ eavesdropperSNR P α_e W (h ω) (g ω))
      (expMeasure ((P * α_e ^ 2)⁻¹)) μ := by
  have hc : 0 < P * α_e ^ 2 := mul_pos hP (sq_pos_of_pos hαe)
  have hg' : HasLaw g (stdCSCGMeasure N_t) μ := hg
  have hmeas_ge : Measurable fun ω ↦ eavesdropperSNR P α_e W (h ω) (g ω) :=
    measurable_eavesdropperSNR P α_e W hh_meas hg_meas
  refine ⟨hmeas_ge.aemeasurable, ?_⟩
  ext A hA
  rw [Measure.map_apply hmeas_ge hA]
  have hpart : (fun ω ↦ eavesdropperSNR P α_e W (h ω) (g ω)) ⁻¹' A =
      ⋃ i ∈ (Finset.univ : Finset (Fin N_t)),
        ({ω | selectedBeamIndex W (h ω) = i} ∩
          {ω | P * α_e ^ 2 * beamGain W (g ω) i ∈ A}) := by
    ext ω
    simp [eavesdropperSNR_apply]
  rw [hpart, measure_biUnion_finset]
  · have hterm : ∀ i : Fin N_t,
        μ ({ω | selectedBeamIndex W (h ω) = i} ∩ {ω | P * α_e ^ 2 * beamGain W (g ω) i ∈ A}) =
          μ {ω | selectedBeamIndex W (h ω) = i} * expMeasure ((P * α_e ^ 2)⁻¹) A := by
      intro i
      have hmeas_i : Measurable fun ω ↦ P * α_e ^ 2 * beamGain W (g ω) i :=
        (measurable_const.mul (measurable_beamGain W i)).comp hg_meas
      have hind_i := indepFun_iff_measure_inter_preimage_eq_mul.mp
        (indepFun_selectedBeamIndex_beamGain W (P * α_e ^ 2) hind i)
        {i} A (measurableSet_singleton i) hA
      have heq1 : (fun ω ↦ selectedBeamIndex W (h ω)) ⁻¹' {i} =
          {ω | selectedBeamIndex W (h ω) = i} := rfl
      have heq2 : (fun ω ↦ P * α_e ^ 2 * beamGain W (g ω) i) ⁻¹' A =
          {ω | P * α_e ^ 2 * beamGain W (g ω) i ∈ A} := rfl
      rw [← heq1, ← heq2, hind_i]
      have hlaw_i := hasLaw_scaled_beamGain_fixed hW hc hg' i
      rw [← Measure.map_apply hmeas_i hA, hlaw_i.map_eq]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_mul]
    have hsum_one : ∑ i ∈ (Finset.univ : Finset (Fin N_t)),
        μ {ω | selectedBeamIndex W (h ω) = i} = 1 := by
      have hunion_univ : (⋃ i ∈ (Finset.univ : Finset (Fin N_t)),
          {ω | selectedBeamIndex W (h ω) = i}) = univ := by
        ext ω
        simp
      have hbi := measure_biUnion_finset (μ := μ)
        (s := (Finset.univ : Finset (Fin N_t)))
        (f := fun i ↦ {ω | selectedBeamIndex W (h ω) = i})
        (fun i _ j _ hij ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hij (h1.symm.trans h2))
        (fun i _ ↦ (measurable_selectedBeamIndex W).comp hh_meas (measurableSet_singleton i))
      rw [hunion_univ, measure_univ] at hbi
      exact hbi.symm
    rw [hsum_one, one_mul]
  · intro i _ j _ hij
    exact Set.disjoint_left.mpr fun ω h1 h2 ↦ hij (h1.1.symm.trans h2.1)
  · intro i _
    refine ((measurable_selectedBeamIndex W).comp hh_meas (measurableSet_singleton i)).inter ?_
    exact (measurable_const.mul (measurable_beamGain W i)).comp hg_meas hA

/-- Explicit PDF $f_{\gamma_e}(y) = \frac{1}{P\alpha_e^2}\exp(-y/(P\alpha_e^2))$ for $y \ge 0$. -/
theorem pdf_eavesdropperSNR_eq {P α_e y : ℝ} (hy : 0 ≤ y) :
    exponentialPDFReal ((P * α_e ^ 2)⁻¹) y =
      1 / (P * α_e ^ 2) * Real.exp (-(y / (P * α_e ^ 2))) := by
  simp [exponentialPDFReal, gammaPDFReal, hy, div_eq_mul_inv, mul_comm y]

/-- Cumulative distribution function of $\gamma_s$ under switched-beam selection. -/
theorem probReal_legitimateSNR_le {N_t : ℕ} [NeZero N_t]
    {W : Matrix (Fin N_t) (Fin N_t) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin N_t) ℂ)
    {P α_s : ℝ} (hP : 0 < P) (hαs : 0 < α_s)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h : Ω → Fin N_t → ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure
      (0 : Fin N_t → ℂ) (1 : Matrix (Fin N_t) (Fin N_t) ℂ)) μ)
    (x : ℝ) :
    μ.real {ω | legitimateSNR P α_s W (h ω) ≤ x} = legitimateSNRCdf N_t P α_s x := by
  have hc : 0 < P * α_s ^ 2 := mul_pos hP (sq_pos_of_pos hαs)
  have hh' : HasLaw h (stdCSCGMeasure N_t) μ := hh
  let X : Fin N_t → Ω → ℝ := fun i ω ↦ P * α_s ^ 2 * beamGain W (h ω) i
  have hX_law : ∀ i : Fin N_t, HasLaw (X i) (expMeasure ((P * α_s ^ 2)⁻¹)) μ :=
    fun i ↦ hasLaw_scaled_beamGain_fixed hW hc hh' i
  have haff := hh'.affine_properComplexGaussianMeasure (posSemidef_one_complex N_t) Wᴴ
    (0 : Fin N_t → ℂ)
  have hcov : Wᴴ * (1 : Matrix (Fin N_t) (Fin N_t) ℂ) * Wᴴᴴ = 1 := by
    rw [Matrix.mul_one, Matrix.conjTranspose_conjTranspose, unitary_conjTranspose_mul_self hW]
  simp only [Matrix.mulVec_zero, add_zero, hcov,
    properComplexGaussianMeasure_zero_one_eq_pi] at haff
  have hind_Z : iIndepFun (fun (i : Fin N_t) (ω : Ω) ↦ (Wᴴ *ᵥ h ω) i) μ := by
    rw [iIndepFun_iff_map_fun_eq_pi_map
      (fun i ↦ (hasLaw_row_of_unitary hW hh' i).aemeasurable)]
    have hmap_eq : μ.map (fun ω (i : Fin N_t) ↦ (Wᴴ *ᵥ h ω) i) =
        Measure.pi (fun _ : Fin N_t ↦ stdComplexGaussianMeasure) := haff.map_eq
    rw [hmap_eq]
    congr 1
    funext i
    exact (hasLaw_row_of_unitary hW hh' i).map_eq.symm
  have hind_X : iIndepFun X μ := by
    refine hind_Z.comp (fun (_ : Fin N_t) (z : ℂ) ↦ P * α_s ^ 2 * ‖z‖ ^ 2) fun _ ↦ ?_
    exact (continuous_const.mul (continuous_norm.pow 2)).measurable
  have hmax_eq : ∀ ω, legitimateSNR P α_s W (h ω) =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ X i ω) := by
    intro ω
    simp only [X, legitimateSNR_apply, beamGain_selectedBeamIndex_eq_sup',
      mul_sup'_eq_sup'_mul Finset.univ Finset.univ_nonempty hc.le]
  simp_rw [hmax_eq]
  rw [TauCeti.Probability.measureReal_setOf_max_le_iid hind_X hX_law x,
    cdf_expMeasure_eq (inv_pos.mpr hc) x, Fintype.card_fin]
  by_cases hx : 0 ≤ x
  · simp [legitimateSNRCdf_of_nonneg _ _ _ hx, hx, div_eq_mul_inv, mul_comm x]
  · simp [legitimateSNRCdf_of_neg _ _ _ (not_le.mp hx), hx, NeZero.ne N_t]

/-- Strict-inequality CDF of $\gamma_s$ coincides with the non-strict CDF because $\gamma_s$ has
a continuous atomless distribution. -/
theorem probReal_legitimateSNR_lt {N_t : ℕ} [NeZero N_t]
    {W : Matrix (Fin N_t) (Fin N_t) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin N_t) ℂ)
    {P α_s : ℝ} (hP : 0 < P) (hαs : 0 < α_s)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h : Ω → Fin N_t → ℂ} (hh_meas : Measurable h)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure
      (0 : Fin N_t → ℂ) (1 : Matrix (Fin N_t) (Fin N_t) ℂ)) μ)
    (x : ℝ) :
    μ.real {ω | legitimateSNR P α_s W (h ω) < x} = legitimateSNRCdf N_t P α_s x := by
  have hc : 0 < P * α_s ^ 2 := mul_pos hP (sq_pos_of_pos hαs)
  have hh' : HasLaw h (stdCSCGMeasure N_t) μ := hh
  have hatom : μ {ω | legitimateSNR P α_s W (h ω) = x} = 0 := by
    have hsub : {ω | legitimateSNR P α_s W (h ω) = x} ⊆
        ⋃ i ∈ (Finset.univ : Finset (Fin N_t)),
          {ω | P * α_s ^ 2 * beamGain W (h ω) i = x} := by
      intro ω hω
      simp only [mem_ofPred_eq, legitimateSNR_apply] at hω
      exact mem_biUnion (Finset.mem_univ (selectedBeamIndex W (h ω))) hω
    refine measure_mono_null hsub
      (nonpos_iff_eq_zero.mp ((measure_biUnion_finset_le _ _).trans_eq ?_))
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hlaw_i := hasLaw_scaled_beamGain_fixed hW hc hh' i
    have hmeas_i : Measurable fun ω ↦ P * α_s ^ 2 * beamGain W (h ω) i :=
      (measurable_const.mul (measurable_beamGain W i)).comp hh_meas
    have hpre_x : {ω | P * α_s ^ 2 * beamGain W (h ω) i = x} =
        (fun ω ↦ P * α_s ^ 2 * beamGain W (h ω) i) ⁻¹' {x} := rfl
    rw [hpre_x, ← Measure.map_apply hmeas_i (measurableSet_singleton x), hlaw_i.map_eq,
      expMeasure, gammaMeasure, withDensity_apply _ (measurableSet_singleton x)]
    simp
  have hdiff : {ω | legitimateSNR P α_s W (h ω) ≤ x} \ {ω | legitimateSNR P α_s W (h ω) < x} =
      {ω | legitimateSNR P α_s W (h ω) = x} := by
    ext ω
    simp only [mem_sdiff, mem_ofPred_eq]
    exact ⟨fun ⟨hle, hnlt⟩ ↦ le_antisymm hle (not_lt.mp hnlt),
      fun heq ↦ ⟨heq.le, not_lt.mpr heq.ge⟩⟩
  have hlt_eq_le : μ.real {ω | legitimateSNR P α_s W (h ω) < x} =
      μ.real {ω | legitimateSNR P α_s W (h ω) ≤ x} := by
    have hsub : {ω | legitimateSNR P α_s W (h ω) < x} ⊆ {ω | legitimateSNR P α_s W (h ω) ≤ x} :=
      fun _ hω ↦ le_of_lt (by simpa using hω)
    have hnull : μ ({ω | legitimateSNR P α_s W (h ω) ≤ x} \
        {ω | legitimateSNR P α_s W (h ω) < x}) = 0 := by
      rw [hdiff]; exact hatom
    exact (measureReal_congr (ae_eq_set.mpr
      ⟨hnull, measure_mono_null (sdiff_eq_empty.mpr hsub).subset (by simp)⟩)).symm
  rw [hlt_eq_le]
  exact probReal_legitimateSNR_le hW hP hαs hh x

/-- Independence of the legitimate SNR $\gamma_s$ and eavesdropper SNR $\gamma_e$. -/
theorem indepFun_legitimateSNR_eavesdropperSNR {N_t : ℕ} [NeZero N_t]
    {W : Matrix (Fin N_t) (Fin N_t) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin N_t) ℂ)
    {P α_s α_e : ℝ} (hP : 0 < P) (hαe : 0 < α_e)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h g : Ω → Fin N_t → ℂ} (hh_meas : Measurable h) (hg_meas : Measurable g)
    (hind : IndepFun h g μ)
    (hg : HasLaw g (TauCeti.Probability.properComplexGaussianMeasure
      (0 : Fin N_t → ℂ) (1 : Matrix (Fin N_t) (Fin N_t) ℂ)) μ) :
    IndepFun (fun ω ↦ legitimateSNR P α_s W (h ω))
      (fun ω ↦ eavesdropperSNR P α_e W (h ω) (g ω)) μ := by
  have hc : 0 < P * α_e ^ 2 := mul_pos hP (sq_pos_of_pos hαe)
  have hg' : HasLaw g (stdCSCGMeasure N_t) μ := hg
  have hmeas_gs : Measurable fun ω ↦ legitimateSNR P α_s W (h ω) :=
    (measurable_legitimateSNR P α_s W).comp hh_meas
  have hmeas_ge : Measurable fun ω ↦ eavesdropperSNR P α_e W (h ω) (g ω) :=
    measurable_eavesdropperSNR P α_e W hh_meas hg_meas
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B hA hB
  have hlaw_ge := hasLaw_eavesdropperSNR hW hP hαe hh_meas hg_meas hind hg
  rw [← Measure.map_apply hmeas_ge hB, hlaw_ge.map_eq]
  have hpart : (fun ω ↦ legitimateSNR P α_s W (h ω)) ⁻¹' A ∩
      (fun ω ↦ eavesdropperSNR P α_e W (h ω) (g ω)) ⁻¹' B =
      ⋃ i ∈ (Finset.univ : Finset (Fin N_t)),
        (({ω | legitimateSNR P α_s W (h ω) ∈ A} ∩
          {ω | selectedBeamIndex W (h ω) = i}) ∩
          {ω | P * α_e ^ 2 * beamGain W (g ω) i ∈ B}) := by
    ext ω
    simp [eavesdropperSNR_apply]
  rw [hpart, measure_biUnion_finset]
  · have hterm : ∀ i : Fin N_t,
        μ (({ω | legitimateSNR P α_s W (h ω) ∈ A} ∩ {ω | selectedBeamIndex W (h ω) = i}) ∩
          {ω | P * α_e ^ 2 * beamGain W (g ω) i ∈ B}) =
          μ ({ω | legitimateSNR P α_s W (h ω) ∈ A} ∩ {ω | selectedBeamIndex W (h ω) = i}) *
            expMeasure ((P * α_e ^ 2)⁻¹) B := by
      intro i
      have hmeas_i : Measurable fun ω ↦ P * α_e ^ 2 * beamGain W (g ω) i :=
        (measurable_const.mul (measurable_beamGain W i)).comp hg_meas
      have hind_pair : IndepFun (fun ω ↦ (legitimateSNR P α_s W (h ω), selectedBeamIndex W (h ω)))
          (fun ω ↦ P * α_e ^ 2 * beamGain W (g ω) i) μ :=
        hind.comp ((measurable_legitimateSNR P α_s W).prodMk (measurable_selectedBeamIndex W))
          (measurable_const.mul (measurable_beamGain W i))
      have hind_i := indepFun_iff_measure_inter_preimage_eq_mul.mp hind_pair
        (A ×ˢ {i}) B (hA.prod (measurableSet_singleton i)) hB
      have heq1 :
          (fun ω ↦ (legitimateSNR P α_s W (h ω), selectedBeamIndex W (h ω))) ⁻¹' (A ×ˢ {i}) =
          {ω | legitimateSNR P α_s W (h ω) ∈ A} ∩ {ω | selectedBeamIndex W (h ω) = i} := rfl
      have heq2 : (fun ω ↦ P * α_e ^ 2 * beamGain W (g ω) i) ⁻¹' B =
          {ω | P * α_e ^ 2 * beamGain W (g ω) i ∈ B} := rfl
      rw [← heq1, ← heq2, hind_i]
      have hlaw_i := hasLaw_scaled_beamGain_fixed hW hc hg' i
      rw [← Measure.map_apply hmeas_i hB, hlaw_i.map_eq]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_mul]
    have hsum_A : ∑ i ∈ (Finset.univ : Finset (Fin N_t)),
        μ ({ω | legitimateSNR P α_s W (h ω) ∈ A} ∩ {ω | selectedBeamIndex W (h ω) = i}) =
        μ ((fun ω ↦ legitimateSNR P α_s W (h ω)) ⁻¹' A) := by
      have hunion_A : (⋃ i ∈ (Finset.univ : Finset (Fin N_t)),
          ({ω | legitimateSNR P α_s W (h ω) ∈ A} ∩
            {ω | selectedBeamIndex W (h ω) = i})) =
          (fun ω ↦ legitimateSNR P α_s W (h ω)) ⁻¹' A := by
        ext ω
        simp
      have hbi := measure_biUnion_finset (μ := μ)
        (s := (Finset.univ : Finset (Fin N_t)))
        (f := fun i ↦ {ω | legitimateSNR P α_s W (h ω) ∈ A} ∩
          {ω | selectedBeamIndex W (h ω) = i})
        (fun i _ j _ hij ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hij (h1.2.symm.trans h2.2))
        (fun i _ ↦ (hmeas_gs hA).inter
          ((measurable_selectedBeamIndex W).comp hh_meas (measurableSet_singleton i)))
      rw [hunion_A] at hbi
      exact hbi.symm
    rw [hsum_A, mul_comm]
  · intro i _ j _ hij
    exact Set.disjoint_left.mpr fun ω h1 h2 ↦ hij (h1.1.2.symm.trans h2.1.2)
  · intro i _
    refine ((hmeas_gs hA).inter
      ((measurable_selectedBeamIndex W).comp hh_meas (measurableSet_singleton i))).inter ?_
    exact (measurable_const.mul (measurable_beamGain W i)).comp hg_meas hB

/-- Integral expression for the secrecy outage probability
$P_r(R_{sec} > C_s - C_e) = \int_0^\infty F_{\gamma_s}(2^{R_{sec}/W_{bw}}(1 + y) - 1)
f_{\gamma_e}(y)\,dy$. -/
theorem probReal_outageEvent_eq_integral {N_t : ℕ} [NeZero N_t]
    {W : Matrix (Fin N_t) (Fin N_t) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin N_t) ℂ)
    {W_bw P α_s α_e R_sec : ℝ} (hWbw : 0 < W_bw) (hP : 0 < P) (hαs : 0 < α_s) (hαe : 0 < α_e)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h g : Ω → Fin N_t → ℂ} (hh_meas : Measurable h) (hg_meas : Measurable g)
    (hind : IndepFun h g μ)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure
      (0 : Fin N_t → ℂ) (1 : Matrix (Fin N_t) (Fin N_t) ℂ)) μ)
    (hg : HasLaw g (TauCeti.Probability.properComplexGaussianMeasure
      (0 : Fin N_t → ℂ) (1 : Matrix (Fin N_t) (Fin N_t) ℂ)) μ) :
    μ.real {ω | channelCapacity W_bw (legitimateSNR P α_s W (h ω)) -
        channelCapacity W_bw (eavesdropperSNR P α_e W (h ω) (g ω)) < R_sec} =
      ∫ y in Ioi (0 : ℝ), legitimateSNRCdf N_t P α_s (outageThresholdSNR W_bw R_sec y) *
        exponentialPDFReal ((P * α_e ^ 2)⁻¹) y := by
  let γ_s : Ω → ℝ := fun ω ↦ legitimateSNR P α_s W (h ω)
  let γ_e : Ω → ℝ := fun ω ↦ eavesdropperSNR P α_e W (h ω) (g ω)
  have hmeas_gs : Measurable γ_s := (measurable_legitimateSNR P α_s W).comp hh_meas
  have hmeas_ge : Measurable γ_e :=
    measurable_eavesdropperSNR P α_e W hh_meas hg_meas
  have hind_snr : IndepFun γ_s γ_e μ :=
    indepFun_legitimateSNR_eavesdropperSNR hW hP hαe hh_meas hg_meas hind hg
  have hlaw_ge : HasLaw γ_e (expMeasure ((P * α_e ^ 2)⁻¹)) μ :=
    hasLaw_eavesdropperSNR hW hP hαe hh_meas hg_meas hind hg
  have hev : {ω | channelCapacity W_bw (γ_s ω) - channelCapacity W_bw (γ_e ω) < R_sec} =
      {ω | γ_s ω < outageThresholdSNR W_bw R_sec (γ_e ω)} := by
    ext ω
    have h1 : -1 < γ_s ω := by linarith [legitimateSNR_nonneg hP.le α_s W (h ω)]
    have h2 : -1 < γ_e ω := by linarith [eavesdropperSNR_nonneg hP.le α_e W (h ω) (g ω)]
    exact outage_rate_gt_iff_snr_lt hWbw h1 h2
  rw [hev]
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 < outageThresholdSNR W_bw R_sec q.2}
  have hS_meas : MeasurableSet S := by
    have hcont : Continuous fun y : ℝ ↦ outageThresholdSNR W_bw R_sec y := by
      simp only [outageThresholdSNR_def]
      fun_prop
    exact measurableSet_lt measurable_fst (hcont.measurable.comp measurable_snd)
  have hjoint : μ.map (fun ω ↦ (γ_s ω, γ_e ω)) = (μ.map γ_s).prod (μ.map γ_e) :=
    (indepFun_iff_map_prod_eq_prod_map_map hmeas_gs.aemeasurable hmeas_ge.aemeasurable).mp
      hind_snr
  have hprob_S : μ {ω | γ_s ω < outageThresholdSNR W_bw R_sec (γ_e ω)} =
      ((μ.map γ_s).prod (μ.map γ_e)) S := by
    rw [← hjoint, Measure.map_apply (hmeas_gs.prodMk hmeas_ge) hS_meas]
    rfl
  have hslice : ∀ y : ℝ, (μ.map γ_s).real ((fun x ↦ (x, y)) ⁻¹' S) =
      legitimateSNRCdf N_t P α_s (outageThresholdSNR W_bw R_sec y) := by
    intro y
    have hpre : (fun x ↦ (x, y)) ⁻¹' S = Iio (outageThresholdSNR W_bw R_sec y) := rfl
    rw [hpre, Measure.real, Measure.map_apply hmeas_gs measurableSet_Iio]
    exact probReal_legitimateSNR_lt hW hP hαs hh_meas hh (outageThresholdSNR W_bw R_sec y)
  have hcdf_meas :
      Measurable fun y ↦ legitimateSNRCdf N_t P α_s (outageThresholdSNR W_bw R_sec y) := by
    have h1 : Measurable fun x ↦ legitimateSNRCdf N_t P α_s x := by
      simp only [legitimateSNRCdf_def]
      exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const
    have h2 : Continuous fun y ↦ outageThresholdSNR W_bw R_sec y := by
      simp only [outageThresholdSNR_def]
      fun_prop
    exact h1.comp h2.measurable
  rw [Measure.real, hprob_S, hlaw_ge.map_eq]
  have : IsProbabilityMeasure (expMeasure ((P * α_e ^ 2)⁻¹)) :=
    isProbabilityMeasure_expMeasure (inv_pos.mpr (mul_pos hP (sq_pos_of_pos hαe)))
  have hprod_real : (((μ.map γ_s).prod (expMeasure ((P * α_e ^ 2)⁻¹))) S).toReal =
      ∫ y, (μ.map γ_s).real ((fun x ↦ (x, y)) ⁻¹' S) ∂(expMeasure ((P * α_e ^ 2)⁻¹)) := by
    rw [Measure.prod_apply_symm hS_meas]
    have hfin : ∀ y, (μ.map γ_s) ((fun x ↦ (x, y)) ⁻¹' S) ≠ ⊤ := fun y ↦ measure_ne_top _ _
    have hint : Integrable (fun y ↦ ((μ.map γ_s) ((fun x ↦ (x, y)) ⁻¹' S)).toReal)
        (expMeasure ((P * α_e ^ 2)⁻¹)) := by
      have heq_slice : (fun y ↦ ((μ.map γ_s) ((fun x ↦ (x, y)) ⁻¹' S)).toReal) =
          fun y ↦ legitimateSNRCdf N_t P α_s (outageThresholdSNR W_bw R_sec y) :=
        funext hslice
      rw [heq_slice]
      refine Integrable.of_bound hcdf_meas.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg]
      · simp only [legitimateSNRCdf_def]
        split_ifs with hy
        · exact pow_le_one₀ (by
            have hexp : Real.exp (-(outageThresholdSNR W_bw R_sec y / (P * α_s ^ 2))) ≤ 1 :=
              Real.exp_le_one_iff.mpr
                (neg_nonpos.mpr (div_nonneg hy (mul_nonneg hP.le (sq_nonneg α_s))))
            linarith) (by
            have hexp : 0 ≤ Real.exp (-(outageThresholdSNR W_bw R_sec y / (P * α_s ^ 2))) :=
              Real.exp_nonneg _
            linarith)
        · exact zero_le_one
      · simp only [legitimateSNRCdf_def]
        split_ifs with hy
        · exact pow_nonneg (by
            have hexp : Real.exp (-(outageThresholdSNR W_bw R_sec y / (P * α_s ^ 2))) ≤ 1 :=
              Real.exp_le_one_iff.mpr
                (neg_nonpos.mpr (div_nonneg hy (mul_nonneg hP.le (sq_nonneg α_s))))
            linarith) _
        · exact le_rfl
    conv_rhs =>
      simp only [Measure.real]
      rw [integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) hint.aestronglyMeasurable]
    have hfun : (fun y ↦ ENNReal.ofReal ((μ.map γ_s) ((fun x ↦ (x, y)) ⁻¹' S)).toReal) =
        fun y ↦ (μ.map γ_s) ((fun x ↦ (x, y)) ⁻¹' S) :=
      funext fun y ↦ ENNReal.ofReal_toReal (hfin y)
    rw [hfun]
  rw [hprod_real]
  have hslice_fun : (fun y ↦ (μ.map γ_s).real ((fun x ↦ (x, y)) ⁻¹' S)) =
      fun y ↦ legitimateSNRCdf N_t P α_s (outageThresholdSNR W_bw R_sec y) :=
    funext hslice
  have hnonneg : ∀ y, 0 ≤ exponentialPDFReal ((P * α_e ^ 2)⁻¹) y :=
    exponentialPDFReal_nonneg (inv_pos.mpr (mul_pos hP (sq_pos_of_pos hαe)))
  have hexp_dens : expMeasure ((P * α_e ^ 2)⁻¹) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (exponentialPDFReal ((P * α_e ^ 2)⁻¹) y)) := by
    rw [expMeasure, gammaMeasure]
    refine congrArg (volume.withDensity) (funext fun y ↦ ?_)
    simp [gammaPDF, exponentialPDFReal]
  rw [hslice_fun, hexp_dens, integral_withDensity_eq_integral_toReal_smul
    (measurable_exponentialPDFReal _).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have htoReal : (fun y ↦ (ENNReal.ofReal (exponentialPDFReal ((P * α_e ^ 2)⁻¹) y)).toReal •
      legitimateSNRCdf N_t P α_s (outageThresholdSNR W_bw R_sec y)) =
      fun y ↦ legitimateSNRCdf N_t P α_s (outageThresholdSNR W_bw R_sec y) *
        exponentialPDFReal ((P * α_e ^ 2)⁻¹) y := by
    ext y
    rw [ENNReal.toReal_ofReal (hnonneg y), smul_eq_mul, mul_comm]
  rw [htoReal]
  have hpdf_int : Integrable (exponentialPDFReal ((P * α_e ^ 2)⁻¹)) volume := by
    have hpdf_eq : (fun y ↦ 1 * (ENNReal.ofReal (exponentialPDFReal ((P * α_e ^ 2)⁻¹) y)).toReal) =
        exponentialPDFReal ((P * α_e ^ 2)⁻¹) := by
      ext y
      rw [one_mul, ENNReal.toReal_ofReal (hnonneg y)]
    rw [← hpdf_eq]
    refine (integrable_withDensity_iff (measurable_exponentialPDFReal _).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp ?_
    rw [← hexp_dens]
    exact integrable_const (1 : ℝ)
  have hint_all : Integrable
      (fun y ↦ legitimateSNRCdf N_t P α_s (outageThresholdSNR W_bw R_sec y) *
        exponentialPDFReal ((P * α_e ^ 2)⁻¹) y) volume := by
    refine hpdf_int.bdd_mul (c := 1) hcdf_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg]
    · simp only [legitimateSNRCdf_def]
      split_ifs with hy
      · exact pow_le_one₀ (by
          have hexp : Real.exp (-(outageThresholdSNR W_bw R_sec y / (P * α_s ^ 2))) ≤ 1 :=
            Real.exp_le_one_iff.mpr
              (neg_nonpos.mpr (div_nonneg hy (mul_nonneg hP.le (sq_nonneg α_s))))
          linarith) (by
          have hexp : 0 ≤ Real.exp (-(outageThresholdSNR W_bw R_sec y / (P * α_s ^ 2))) :=
            Real.exp_nonneg _
          linarith)
      · exact zero_le_one
    · simp only [legitimateSNRCdf_def]
      split_ifs with hy
      · exact pow_nonneg (by
          have hexp : Real.exp (-(outageThresholdSNR W_bw R_sec y / (P * α_s ^ 2))) ≤ 1 :=
            Real.exp_le_one_iff.mpr
              (neg_nonpos.mpr (div_nonneg hy (mul_nonneg hP.le (sq_nonneg α_s))))
          linarith) _
      · exact le_rfl
  rw [← integral_add_compl measurableSet_Ioi hint_all]
  · have hcompl_zero : ∫ y in (Ioi (0 : ℝ))ᶜ,
        legitimateSNRCdf N_t P α_s (outageThresholdSNR W_bw R_sec y) *
          exponentialPDFReal ((P * α_e ^ 2)⁻¹) y = 0 := by
      have hcompl_eq : (Ioi (0 : ℝ))ᶜ = Iio (0 : ℝ) ∪ {0} := by
        ext y
        simp [le_iff_lt_or_eq]
      rw [hcompl_eq, setIntegral_union (by simp) (measurableSet_singleton 0)
        (hint_all.integrableOn) (hint_all.integrableOn),
        setIntegral_measure_zero _ (measure_singleton 0), add_zero]
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
      simp [exponentialPDFReal, gammaPDFReal, not_le.mpr (mem_Iio.mp hy)]
    rw [hcompl_zero, add_zero]

/-- Iterated double-integral expression for the secrecy outage probability
$P_r(R_{sec} > C_s - C_e) = \int_0^\infty \int_0^{2^{R_{sec}/W_{bw}}(1 + y) - 1}
f_{\gamma_s}(x) f_{\gamma_e}(y)\,dx\,dy$ for $R_{sec} \ge 0$. -/
theorem probReal_outageEvent_eq_double_integral {N_t : ℕ} [NeZero N_t]
    {W : Matrix (Fin N_t) (Fin N_t) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin N_t) ℂ)
    {W_bw P α_s α_e R_sec : ℝ} (hWbw : 0 < W_bw) (hP : 0 < P) (hαs : 0 < α_s) (hαe : 0 < α_e)
    (hR : 0 ≤ R_sec)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {h g : Ω → Fin N_t → ℂ} (hh_meas : Measurable h) (hg_meas : Measurable g)
    (hind : IndepFun h g μ)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure
      (0 : Fin N_t → ℂ) (1 : Matrix (Fin N_t) (Fin N_t) ℂ)) μ)
    (hg : HasLaw g (TauCeti.Probability.properComplexGaussianMeasure
      (0 : Fin N_t → ℂ) (1 : Matrix (Fin N_t) (Fin N_t) ℂ)) μ) :
    μ.real {ω | channelCapacity W_bw (legitimateSNR P α_s W (h ω)) -
        channelCapacity W_bw (eavesdropperSNR P α_e W (h ω) (g ω)) < R_sec} =
      ∫ y in Ioi (0 : ℝ),
        ∫ x in Ioc 0 (outageThresholdSNR W_bw R_sec y),
          legitimateSNRPdf N_t P α_s x * exponentialPDFReal ((P * α_e ^ 2)⁻¹) y := by
  rw [probReal_outageEvent_eq_integral hW hWbw hP hαs hαe hh_meas hg_meas hind hh hg]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  have hy0 : 0 ≤ y := (mem_Ioi.mp hy).le
  have hth : 0 ≤ outageThresholdSNR W_bw R_sec y := outageThresholdSNR_nonneg hWbw hR hy0
  rw [MeasureTheory.integral_mul_const, integral_legitimateSNRPdf_eq_cdf hth]

/-- Expected signal-to-noise power ratio at the secure user (`\label{eqn2}` to `\label{eqn4}`):
when the transmit symbol $x \sim \mathcal{CN}(0, 1)$ and noise $n_s \sim \mathcal{CN}(0, 1)$
have unit variance, the expected squared signal power divided by noise power equals $\gamma_s$. -/
theorem expected_snr_legitimateReceivedSignal {N_t : ℕ} [NeZero N_t]
    {P : ℝ} (hP : 0 ≤ P) (α_s : ℝ) (W : Matrix (Fin N_t) (Fin N_t) ℂ) (h : Fin N_t → ℂ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {x n_s : Ω → ℂ} (hx : HasLaw x stdComplexGaussianMeasure μ)
    (hns : HasLaw n_s stdComplexGaussianMeasure μ) :
    (∫ ω, ‖legitimateReceivedSignal P α_s W h (x ω) (n_s ω) - n_s ω‖ ^ 2 ∂μ) /
        (∫ ω, ‖n_s ω‖ ^ 2 ∂μ) =
      legitimateSNR P α_s W h := by
  have hsig : (fun ω ↦ ‖legitimateReceivedSignal P α_s W h (x ω) (n_s ω) - n_s ω‖ ^ 2) =
      fun ω ↦ legitimateSNR P α_s W h * ‖x ω‖ ^ 2 :=
    funext fun ω ↦ norm_sq_legitimateSignalComponent hP α_s W h (x ω) (n_s ω)
  have hint_x : ∫ ω, ‖x ω‖ ^ 2 ∂μ = 1 := by
    have hmap := integral_map hx.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun z : ℂ ↦ ‖z‖ ^ 2) _)
    rw [hx.map_eq] at hmap
    exact hmap.symm.trans integral_norm_sq_stdComplexGaussianMeasure
  have hint_n : ∫ ω, ‖n_s ω‖ ^ 2 ∂μ = 1 := by
    have hmap := integral_map hns.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun z : ℂ ↦ ‖z‖ ^ 2) _)
    rw [hns.map_eq] at hmap
    exact hmap.symm.trans integral_norm_sq_stdComplexGaussianMeasure
  rw [hsig, MeasureTheory.integral_const_mul, hint_x, hint_n, mul_one, div_one]

/-- Expected signal-to-noise power ratio at the eavesdropper (`\label{eqn3}` to `\label{eqn5}`). -/
theorem expected_snr_eavesdropperReceivedSignal {N_t : ℕ} [NeZero N_t]
    {P : ℝ} (hP : 0 ≤ P) (α_e : ℝ) (W : Matrix (Fin N_t) (Fin N_t) ℂ) (h g : Fin N_t → ℂ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {x n_e : Ω → ℂ} (hx : HasLaw x stdComplexGaussianMeasure μ)
    (hne : HasLaw n_e stdComplexGaussianMeasure μ) :
    (∫ ω, ‖eavesdropperReceivedSignal P α_e W h g (x ω) (n_e ω) - n_e ω‖ ^ 2 ∂μ) /
        (∫ ω, ‖n_e ω‖ ^ 2 ∂μ) =
      eavesdropperSNR P α_e W h g := by
  have hsig : (fun ω ↦ ‖eavesdropperReceivedSignal P α_e W h g (x ω) (n_e ω) - n_e ω‖ ^ 2) =
      fun ω ↦ eavesdropperSNR P α_e W h g * ‖x ω‖ ^ 2 :=
    funext fun ω ↦ norm_sq_eavesdropperSignalComponent hP α_e W h g (x ω) (n_e ω)
  have hint_x : ∫ ω, ‖x ω‖ ^ 2 ∂μ = 1 := by
    have hmap := integral_map hx.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun z : ℂ ↦ ‖z‖ ^ 2) _)
    rw [hx.map_eq] at hmap
    exact hmap.symm.trans integral_norm_sq_stdComplexGaussianMeasure
  have hint_n : ∫ ω, ‖n_e ω‖ ^ 2 ∂μ = 1 := by
    have hmap := integral_map hne.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun z : ℂ ↦ ‖z‖ ^ 2) _)
    rw [hne.map_eq] at hmap
    exact hmap.symm.trans integral_norm_sq_stdComplexGaussianMeasure
  rw [hsig, MeasureTheory.integral_const_mul, hint_x, hint_n, mul_one, div_one]

/-- Canonical probability-space realization of the multi-antenna CSCG wiretap channel model for
every antenna count $N_t \ge 1$, witnessing joint non-vacuity of all distributional hypotheses in
`hasLaw_eavesdropperSNR`, `probReal_legitimateSNR_le`, `indepFun_legitimateSNR_eavesdropperSNR`,
and `probReal_outageEvent_eq_integral`. -/
theorem exists_wiretap_channel_realization (N_t : ℕ) :
    ∃ (W : Matrix (Fin N_t) (Fin N_t) ℂ)
      (μ : Measure ((Fin N_t → ℂ) × (Fin N_t → ℂ)))
      (_ : IsProbabilityMeasure μ)
      (h g : (Fin N_t → ℂ) × (Fin N_t → ℂ) → Fin N_t → ℂ),
      W ∈ Matrix.unitaryGroup (Fin N_t) ℂ ∧
      Measurable h ∧ Measurable g ∧ IndepFun h g μ ∧
      HasLaw h (TauCeti.Probability.properComplexGaussianMeasure
        (0 : Fin N_t → ℂ) (1 : Matrix (Fin N_t) (Fin N_t) ℂ)) μ ∧
      HasLaw g (TauCeti.Probability.properComplexGaussianMeasure
        (0 : Fin N_t → ℂ) (1 : Matrix (Fin N_t) (Fin N_t) ℂ)) μ := by
  let ν : Measure (Fin N_t → ℂ) := TauCeti.Probability.properComplexGaussianMeasure
    (0 : Fin N_t → ℂ) (1 : Matrix (Fin N_t) (Fin N_t) ℂ)
  refine ⟨1, ν.prod ν, inferInstance, Prod.fst, Prod.snd, Submonoid.one_mem _,
    measurable_fst, measurable_snd, ?_, ?_, ?_⟩
  · rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    have hid : (fun ω : (Fin N_t → ℂ) × (Fin N_t → ℂ) ↦ (ω.1, ω.2)) = id := rfl
    rw [hid, Measure.map_id, Measure.map_fst_prod, Measure.map_snd_prod]
    simp
  · refine ⟨measurable_fst.aemeasurable, ?_⟩
    simp [Measure.map_fst_prod]
    rfl
  · refine ⟨measurable_snd.aemeasurable, ?_⟩
    simp [Measure.map_snd_prod]
    rfl

end StatisticalLaws

end Papers.arxiv_1302_4805
