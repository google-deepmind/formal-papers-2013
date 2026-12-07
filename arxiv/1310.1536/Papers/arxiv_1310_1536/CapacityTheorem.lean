module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Ma, Lei Lin, Chulong Liang, Xiujie
   Huang, Baoming Bai, "An information spectrum approach to the capacity region of GIFC",
   arXiv:1310.1536 (v1), https://arxiv.org/abs/1310.1536. Original paper copyright (c) 2013 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1310_1536.CodingBounds

import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Lattice.Nat
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Capacity Region Characterization for General Two-User Interference Channels

Formalizes Section III.A Theorem 1 of Xiao Ma, Lei Lin, Chulong Liang, Xiujie Huang, and
Baoming Bai, *"An Information-Spectrum Approach to the Capacity Region of the Interference
Channel"* (`arXiv:1310.1536v1`, Theorem 1):

- **Converse** (`exists_inputProcess_of_mem_capacityRegion`): every achievable rate pair
  $(R_1, R_2) \in \mathcal{C}(\mathbf{W})$ belongs to the information-spectrum rectangle
  $\mathcal{R}_{\mathbf{W}}(\mathbf{X}_1, \mathbf{X}_2)$ induced by the uniform codebook input
  processes of a sequence of achieving codes.
- **Direct achievability** (`achievableRect_subset_capacityRegion`): for any independent input
  process pair $(\mathbf{X}_1, \mathbf{X}_2) \in S_I$, every rate pair in
  $\mathcal{R}_{\mathbf{W}}(\mathbf{X}_1, \mathbf{X}_2)$ is achievable.
- **Main Theorem 1** (`capacityRegion_eq_iUnion_achievableRect`):
  $$\mathcal{C}(\mathbf{W}) = \bigcup_{(\mathbf{X}_1, \mathbf{X}_2) \in S_I}
    \mathcal{R}_{\mathbf{W}}(\mathbf{X}_1, \mathbf{X}_2).$$
- **Concrete evaluation** (`capacityRegion_orthogonalBoolIC`): exact determination of the
  capacity region $[0, \log 2]^2$ for the noiseless orthogonal binary interference channel.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_1310_1536

section ConversePart

private def codeInputProcess₁ {X₁ X₂ Y₁ Y₂ : Type*}
    {M₁ M₂ : ℕ → ℕ} (hM₁ : ∀ n, 0 < M₁ n)
    (C : ∀ n, InterferenceChannelCode X₁ X₂ Y₁ Y₂ n (M₁ n) (M₂ n)) :
    InputProcess X₁
  | 0 => PMF.pure Fin.elim0
  | n + 1 => uniformCodebookPMF (hM₁ (n + 1)) (C (n + 1)).enc₁

private def codeInputProcess₂ {X₁ X₂ Y₁ Y₂ : Type*}
    {M₁ M₂ : ℕ → ℕ} (hM₂ : ∀ n, 0 < M₂ n)
    (C : ∀ n, InterferenceChannelCode X₁ X₂ Y₁ Y₂ n (M₁ n) (M₂ n)) :
    InputProcess X₂
  | 0 => PMF.pure Fin.elim0
  | n + 1 => uniformCodebookPMF (hM₂ (n + 1)) (C (n + 1)).enc₂

private lemma tendsto_exp_neg_mul_nat {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) * γ)) atTop (𝓝 0) := by
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-γ * (n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ)
        tendsto_natCast_atTop_atTop)
  exact hexp.congr fun n ↦ by ring_nf

/-- Product joint input process $\mathbf{X}_1 \otimes \mathbf{X}_2$ formed from two marginal
input processes $\mathbf{X}_1$ and $\mathbf{X}_2$. -/
def prodInputProcess {X₁ X₂ : Type*}
    (X₁_proc : InputProcess X₁) (X₂_proc : InputProcess X₂) :
    InputProcess (X₁ × X₂) :=
  fun n ↦ (X₁_proc n).bind fun x₁ ↦ (X₂_proc n).map fun x₂ i ↦ (x₁ i, x₂ i)

private lemma prodInputProcess_def {X₁ X₂ : Type*}
    (X₁_proc : InputProcess X₁) (X₂_proc : InputProcess X₂) :
    prodInputProcess X₁_proc X₂_proc =
      fun n ↦ (X₁_proc n).bind fun x₁ ↦ (X₂_proc n).map fun x₂ i ↦ (x₁ i, x₂ i) := by rfl

/-- Pointwise product factorization of `prodInputProcess` (Definition 5, eq. (3)). -/
theorem areIndependentProcesses_prodInputProcess {X₁ X₂ : Type*}
    (X₁_proc : InputProcess X₁) (X₂_proc : InputProcess X₂) :
    AreIndependentProcesses (prodInputProcess X₁_proc X₂_proc) X₁_proc X₂_proc := by
  classical
  rw [AreIndependentProcesses_def]
  intro n x₁ x₂
  rw [prodInputProcess_def, PMF.bind_apply, tsum_eq_single x₁]
  · rw [PMF.map_apply, tsum_eq_single x₂]
    · simp
    · intro x₂' hx₂'
      have hne : (fun i ↦ (x₁ i, x₂ i)) ≠ (fun i ↦ (x₁ i, x₂' i)) := by
        intro h
        apply hx₂'
        ext i
        exact congrArg Prod.snd (congrFun h i).symm
      simp [hne]
  · intro x₁' hx₁'
    have hzero : ((X₂_proc n).map fun x₂ i ↦ (x₁' i, x₂ i)) (fun i ↦ (x₁ i, x₂ i)) = 0 := by
      rw [PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun x₂' ↦ ?_
      have hne : (fun i ↦ (x₁ i, x₂ i)) ≠ (fun i ↦ (x₁' i, x₂' i)) := by
        intro h
        apply hx₁'
        ext i
        exact congrArg Prod.fst (congrFun h i).symm
      simp [hne]
    simp [hzero]

/-- First marginal of `prodInputProcess X₁_proc X₂_proc` recovers `X₁_proc`. -/
@[simp] theorem jointProcessMarginal₁_prodInputProcess {X₁ X₂ : Type*}
    (X₁_proc : InputProcess X₁) (X₂_proc : InputProcess X₂) :
    jointProcessMarginal₁ (prodInputProcess X₁_proc X₂_proc) = X₁_proc := by
  ext n x₁
  rw [jointProcessMarginal₁_def, prodInputProcess_def]
  dsimp only
  rw [PMF.map_bind]
  have hinner : ∀ x₁' : Fin n → X₁,
      (((X₂_proc n).map fun x₂ i ↦ (x₁' i, x₂ i)).map fun z i ↦ (z i).1) =
        PMF.pure x₁' := by
    intro x₁'
    rw [PMF.map_comp]
    change PMF.map (Function.const _ x₁') (X₂_proc n) = PMF.pure x₁'
    exact PMF.map_const _ _
  simp_rw [hinner]
  rw [PMF.bind_pure]

/-- Second marginal of `prodInputProcess X₁_proc X₂_proc` recovers `X₂_proc`. -/
@[simp] theorem jointProcessMarginal₂_prodInputProcess {X₁ X₂ : Type*}
    (X₁_proc : InputProcess X₁) (X₂_proc : InputProcess X₂) :
    jointProcessMarginal₂ (prodInputProcess X₁_proc X₂_proc) = X₂_proc := by
  ext n x₂
  rw [jointProcessMarginal₂_def, prodInputProcess_def]
  dsimp only
  rw [PMF.map_bind]
  have hinner : ∀ x₁' : Fin n → X₁,
      (((X₂_proc n).map fun x₂' i ↦ (x₁' i, x₂' i)).map fun z i ↦ (z i).2) =
        X₂_proc n := by
    intro _
    rw [PMF.map_comp]
    exact PMF.map_id _
  simp_rw [hinner]
  rw [PMF.bind_const]

/-- Every product process `prodInputProcess X₁_proc X₂_proc` belongs to `indepProcessPairSet`. -/
theorem prodInputProcess_mem_indepProcessPairSet {X₁ X₂ : Type*}
    (X₁_proc : InputProcess X₁) (X₂_proc : InputProcess X₂) :
    prodInputProcess X₁_proc X₂_proc ∈ indepProcessPairSet X₁ X₂ := by
  rw [mem_indepProcessPairSet_iff, jointProcessMarginal₁_prodInputProcess,
    jointProcessMarginal₂_prodInputProcess]
  exact areIndependentProcesses_prodInputProcess X₁_proc X₂_proc

/-- Every pair of input processes `(X₁_proc, X₂_proc)` is the marginal pair of a jointly
independent product process `P₁₂ : InputProcess (X₁ × X₂)` satisfying
`AreIndependentProcesses P₁₂ X₁_proc X₂_proc` (Definition 5). -/
theorem exists_joint_independentProcess {X₁ X₂ : Type*}
    (X₁_proc : InputProcess X₁) (X₂_proc : InputProcess X₂) :
    ∃ P₁₂ : InputProcess (X₁ × X₂), AreIndependentProcesses P₁₂ X₁_proc X₂_proc :=
  ⟨prodInputProcess X₁_proc X₂_proc, areIndependentProcesses_prodInputProcess X₁_proc X₂_proc⟩

/-- **Converse part of Theorem 1**: every achievable rate pair
$(R_1, R_2) \in \mathcal{C}(\mathbf{W})$ lies in
$\mathcal{R}_{\mathbf{W}}(\mathbf{X}_1, \mathbf{X}_2)$ for the codebook-induced input processes
$(\mathbf{X}_1, \mathbf{X}_2) \in S_I$. -/
theorem exists_inputProcess_of_mem_capacityRegion {X₁ X₂ Y₁ Y₂ : Type*}
    [Finite X₁] [Finite X₂] [Fintype Y₁] [Fintype Y₂]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂) {R : ℝ × ℝ}
    (hR : R ∈ capacityRegion W) :
    ∃ P₁₂ ∈ indepProcessPairSet X₁ X₂,
      R ∈ achievableRect W (jointProcessMarginal₁ P₁₂) (jointProcessMarginal₂ P₁₂) := by
  let _ := Fintype.ofFinite X₁
  let _ := Fintype.ofFinite X₂
  rw [mem_capacityRegion_iff, isAchievableRatePair_def] at hR
  obtain ⟨hR1_0, hR2_0, M₁, M₂, C, hM_pos, herr₁, herr₂, hrate₁, hrate₂⟩ := hR
  let X₁_proc : InputProcess X₁ := codeInputProcess₁ (fun n ↦ (hM_pos n).1) C
  let X₂_proc : InputProcess X₂ := codeInputProcess₂ (fun n ↦ (hM_pos n).2) C
  have hle₁ : R.1 ≤ spectralInfMutualInfo₁ W X₁_proc X₂_proc := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let γ : ℝ := ε / 2
    have hγ : 0 < γ := half_pos hε
    have hsub : R.1 - 2 * γ ≤ spectralInfMutualInfo₁ W X₁_proc X₂_proc := by
      rw [spectralInfMutualInfo₁_def]
      refine le_spectralInfMutualInfo_of_tendsto_le ?_
      refine squeeze_zero'
        (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by
          split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
        ?_ (by simpa using herr₁.add (tendsto_exp_neg_mul_nat hγ))
      filter_upwards [eventually_ge_atTop 1, hrate₁ γ hγ] with n hn hrn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hX₁ : X₁_proc (m + 1) = uniformCodebookPMF (hM_pos (m + 1)).1 (C (m + 1)).enc₁ := rfl
      have hX₂ : X₂_proc (m + 1) = uniformCodebookPMF (hM_pos (m + 1)).2 (C (m + 1)).enc₂ := rfl
      have hsum_le :
          (∑ z : (Fin (m + 1) → X₁) × (Fin (m + 1) → Y₁),
            if generalInfoDensity (effectiveChannel₁ W X₂_proc) X₁_proc (m + 1) z ≤
              R.1 - 2 * γ
            then (channelJointPMF (X₁_proc (m + 1))
              (effectiveChannel₁ W X₂_proc (m + 1)) z).toReal else 0) ≤
          ∑ z : (Fin (m + 1) → X₁) × (Fin (m + 1) → Y₁),
            if generalInfoDensity (effectiveChannel₁ W X₂_proc) X₁_proc (m + 1) z ≤
              Real.log (M₁ (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) - γ
            then (channelJointPMF (X₁_proc (m + 1))
              (effectiveChannel₁ W X₂_proc (m + 1)) z).toReal else 0 := by
        refine Finset.sum_le_sum fun z _ ↦ ?_
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exfalso; apply h2; dsimp [γ] at h1 hrn ⊢; linarith
        · exact ENNReal.toReal_nonneg
        · exact le_rfl
      have hconv := converse_error_lower_bound₁ W hn (hM_pos (m + 1)).1 (hM_pos (m + 1)).2
        (C (m + 1)) X₁_proc X₂_proc hX₁ hX₂ γ
      simp only [Nat.succ_eq_add_one, neg_mul] at *
      linarith
    dsimp [γ] at hsub
    linarith
  have hle₂ : R.2 ≤ spectralInfMutualInfo₂ W X₁_proc X₂_proc := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let γ : ℝ := ε / 2
    have hγ : 0 < γ := half_pos hε
    have hsub : R.2 - 2 * γ ≤ spectralInfMutualInfo₂ W X₁_proc X₂_proc := by
      rw [spectralInfMutualInfo₂_def]
      refine le_spectralInfMutualInfo_of_tendsto_le ?_
      refine squeeze_zero'
        (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by
          split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
        ?_ (by simpa using herr₂.add (tendsto_exp_neg_mul_nat hγ))
      filter_upwards [eventually_ge_atTop 1, hrate₂ γ hγ] with n hn hrn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hX₁ : X₁_proc (m + 1) = uniformCodebookPMF (hM_pos (m + 1)).1 (C (m + 1)).enc₁ := rfl
      have hX₂ : X₂_proc (m + 1) = uniformCodebookPMF (hM_pos (m + 1)).2 (C (m + 1)).enc₂ := rfl
      have hsum_le :
          (∑ z : (Fin (m + 1) → X₂) × (Fin (m + 1) → Y₂),
            if generalInfoDensity (effectiveChannel₂ W X₁_proc) X₂_proc (m + 1) z ≤
              R.2 - 2 * γ
            then (channelJointPMF (X₂_proc (m + 1))
              (effectiveChannel₂ W X₁_proc (m + 1)) z).toReal else 0) ≤
          ∑ z : (Fin (m + 1) → X₂) × (Fin (m + 1) → Y₂),
            if generalInfoDensity (effectiveChannel₂ W X₁_proc) X₂_proc (m + 1) z ≤
              Real.log (M₂ (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) - γ
            then (channelJointPMF (X₂_proc (m + 1))
              (effectiveChannel₂ W X₁_proc (m + 1)) z).toReal else 0 := by
        refine Finset.sum_le_sum fun z _ ↦ ?_
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exfalso; apply h2; dsimp [γ] at h1 hrn ⊢; linarith
        · exact ENNReal.toReal_nonneg
        · exact le_rfl
      have hconv := converse_error_lower_bound₂ W hn (hM_pos (m + 1)).1 (hM_pos (m + 1)).2
        (C (m + 1)) X₁_proc X₂_proc hX₁ hX₂ γ
      simp only [Nat.succ_eq_add_one, neg_mul] at *
      linarith
    dsimp [γ] at hsub
    linarith
  refine ⟨prodInputProcess X₁_proc X₂_proc,
    prodInputProcess_mem_indepProcessPairSet X₁_proc X₂_proc, ?_⟩
  rw [mem_achievableRect_iff, jointProcessMarginal₁_prodInputProcess,
    jointProcessMarginal₂_prodInputProcess]
  exact ⟨⟨hR1_0, hle₁⟩, ⟨hR2_0, hle₂⟩⟩

end ConversePart

section DirectPart

private def trivialOneCode {X₁ X₂ Y₁ Y₂ : Type*} {n : ℕ}
    (x₁ : Fin n → X₁) (x₂ : Fin n → X₂) :
    InterferenceChannelCode X₁ X₂ Y₁ Y₂ n 1 1 where
  enc₁ _ := x₁
  enc₂ _ := x₂
  decSet₁ _ := Set.univ
  decSet₂ _ := Set.univ
  pairwiseDisjoint_decSet₁ i _ j _ hij := absurd (Subsingleton.elim i j) hij
  iUnion_decSet₁ := by
    ext y
    simp
  pairwiseDisjoint_decSet₂ i _ j _ hij := absurd (Subsingleton.elim i j) hij
  iUnion_decSet₂ := by
    ext y
    simp

private lemma err₁_trivialOneCode {X₁ X₂ Y₁ Y₂ : Type*} [Fintype Y₁]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂) {n : ℕ}
    (x₁ : Fin n → X₁) (x₂ : Fin n → X₂) :
    err₁ W (trivialOneCode x₁ x₂) = 0 := by
  rw [err₁_def]
  simp [trivialOneCode]

private lemma err₂_trivialOneCode {X₁ X₂ Y₁ Y₂ : Type*} [Fintype Y₂]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂) {n : ℕ}
    (x₁ : Fin n → X₁) (x₂ : Fin n → X₂) :
    err₂ W (trivialOneCode x₁ x₂) = 0 := by
  rw [err₂_def]
  simp [trivialOneCode]

private def unifBoolVecPMF (n : ℕ) : PMF (Fin n → Bool) :=
  PMF.ofFintype (fun _ : Fin n → Bool ↦ ((Fintype.card (Fin n → Bool) : ℝ≥0∞))⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (Fin n → Bool) : ℝ≥0∞) ≠ 0 := by simp
    have htop : (Fintype.card (Fin n → Bool) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    exact ENNReal.mul_inv_cancel hcard htop)

private lemma unifBoolVecPMF_apply (n : ℕ) (b : Fin n → Bool) :
    unifBoolVecPMF n b = ((2 ^ n : ℝ≥0∞))⁻¹ := by
  simp [unifBoolVecPMF]

private lemma floor_exp_pos {n : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    0 < Nat.floor (Real.exp ((n : ℝ) * r)) := by
  rw [Nat.floor_pos]
  exact Real.one_le_exp (mul_nonneg (Nat.cast_nonneg n) hr)

private lemma log_floor_exp_div_le {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    Real.log (Nat.floor (Real.exp ((n : ℝ) * r)) : ℝ) / (n : ℝ) ≤ r := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hM_pos : (0 : ℝ) < Nat.floor (Real.exp ((n : ℝ) * r)) := by
    exact_mod_cast floor_exp_pos hr
  have hM_le : (Nat.floor (Real.exp ((n : ℝ) * r)) : ℝ) ≤ Real.exp ((n : ℝ) * r) :=
    Nat.floor_le (Real.exp_nonneg _)
  have hlog_le : Real.log (Nat.floor (Real.exp ((n : ℝ) * r)) : ℝ) ≤ (n : ℝ) * r :=
    (Real.log_le_iff_le_exp hM_pos).mpr hM_le
  exact (div_le_iff₀ hn_pos).mpr (by linarith)

private lemma eventually_sub_le_log_floor_exp_div (r γ : ℝ) (hγ : 0 < γ) (hr : 3 * γ ≤ r) :
    ∀ᶠ n : ℕ in atTop,
      r - 3 * γ ≤ Real.log (Nat.floor (Real.exp ((n : ℝ) * (r - 2 * γ))) : ℝ) / (n : ℝ) := by
  have hexp_tendsto : Tendsto (fun n : ℕ ↦ Real.exp ((n : ℝ) * γ)) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      (Filter.Tendsto.atTop_mul_const hγ tendsto_natCast_atTop_atTop)
  have hev2 : ∀ᶠ n : ℕ in atTop, 2 ≤ Real.exp ((n : ℝ) * γ) :=
    tendsto_atTop.mp hexp_tendsto 2
  filter_upwards [eventually_ge_atTop 1, hev2] with n hn hexp2
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hbase_le : Real.exp ((n : ℝ) * γ) ≤ Real.exp ((n : ℝ) * (r - 2 * γ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hn_pos.le)
  have hexp_split :
      Real.exp ((n : ℝ) * (r - 3 * γ)) * Real.exp ((n : ℝ) * γ) =
        Real.exp ((n : ℝ) * (r - 2 * γ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h1 : Real.exp ((n : ℝ) * (r - 3 * γ)) ≤ (1 / 2) * Real.exp ((n : ℝ) * (r - 2 * γ)) := by
    have hmul : Real.exp ((n : ℝ) * (r - 3 * γ)) * 2 ≤
        Real.exp ((n : ℝ) * (r - 3 * γ)) * Real.exp ((n : ℝ) * γ) :=
      mul_le_mul_of_nonneg_left hexp2 (Real.exp_pos _).le
    linarith
  have h2 : (1 : ℝ) ≤ (1 / 2) * Real.exp ((n : ℝ) * (r - 2 * γ)) := by linarith
  have hlt_floor :
      Real.exp ((n : ℝ) * (r - 3 * γ)) < (Nat.floor (Real.exp ((n : ℝ) * (r - 2 * γ))) : ℝ) := by
    have hsub_lt := Nat.sub_one_lt_floor (Real.exp ((n : ℝ) * (r - 2 * γ)))
    linarith
  have hlog_le : (n : ℝ) * (r - 3 * γ) ≤
      Real.log (Nat.floor (Real.exp ((n : ℝ) * (r - 2 * γ))) : ℝ) :=
    (Real.le_log_iff_exp_le (by exact_mod_cast floor_exp_pos (by linarith : 0 ≤ r - 2 * γ))).mpr
      hlt_floor.le
  exact (le_div_iff₀ hn_pos).mpr (by linarith)

private lemma tendsto_probThresholdTypicalCompl₁_floor {X₁ X₂ Y₁ Y₂ : Type*}
    [Fintype X₁] [Fintype Y₁]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂)
    (X₁_proc : InputProcess X₁) (X₂_proc : InputProcess X₂)
    (r γ : ℝ) (hr_nonneg : 0 ≤ r - 2 * γ)
    (hr_lt : r - γ < spectralInfMutualInfo₁ W X₁_proc X₂_proc) :
    Tendsto (fun n : ℕ ↦
      probThresholdTypicalCompl₁ W X₁_proc X₂_proc n
        (Nat.floor (Real.exp ((n : ℝ) * (r - 2 * γ)))) γ) atTop (𝓝 0) := by
  rw [spectralInfMutualInfo₁_def] at hr_lt
  have ht := tendsto_le_of_lt_spectralInfMutualInfo hr_lt
  refine squeeze_zero'
    (Eventually.of_forall fun n ↦ by
      rw [probThresholdTypicalCompl₁_def]
      exact Finset.sum_nonneg fun _ _ ↦ by
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
    ?_ ht
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [probThresholdTypicalCompl₁_def]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  have hdiv := log_floor_exp_div_le hn hr_nonneg
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exfalso; apply h2; linarith
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

private lemma tendsto_probThresholdTypicalCompl₂_floor {X₁ X₂ Y₁ Y₂ : Type*}
    [Fintype X₂] [Fintype Y₂]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂)
    (X₁_proc : InputProcess X₁) (X₂_proc : InputProcess X₂)
    (r γ : ℝ) (hr_nonneg : 0 ≤ r - 2 * γ)
    (hr_lt : r - γ < spectralInfMutualInfo₂ W X₁_proc X₂_proc) :
    Tendsto (fun n : ℕ ↦
      probThresholdTypicalCompl₂ W X₁_proc X₂_proc n
        (Nat.floor (Real.exp ((n : ℝ) * (r - 2 * γ)))) γ) atTop (𝓝 0) := by
  rw [spectralInfMutualInfo₂_def] at hr_lt
  have ht := tendsto_le_of_lt_spectralInfMutualInfo hr_lt
  refine squeeze_zero'
    (Eventually.of_forall fun n ↦ by
      rw [probThresholdTypicalCompl₂_def]
      exact Finset.sum_nonneg fun _ _ ↦ by
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
    ?_ ht
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [probThresholdTypicalCompl₂_def]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  have hdiv := log_floor_exp_div_le hn hr_nonneg
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exfalso; apply h2; linarith
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

private def augLeftChannel {X₁ X₂ Y₁ Y₂ : Type*}
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂) :
    GeneralInterferenceChannel (X₁ × Bool) X₂ Bool Y₂ := fun n x ↦
  (marginalChannel₂ W n (fun t ↦ (x t).1.1) (fun t ↦ (x t).2)).map
    (fun y₂ t ↦ ((x t).1.2, y₂ t))

private def augLeftInput {X₁ : Type*} (X₁_proc : InputProcess X₁) :
    InputProcess (X₁ × Bool) := fun n ↦
  (X₁_proc n).bind fun x₁ ↦
    (unifBoolVecPMF n).map fun b t ↦ (x₁ t, b t)

private lemma augLeft_marginalChannel₁ {X₁ X₂ Y₁ Y₂ : Type*}
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂) (n : ℕ)
    (x₁b : Fin n → X₁ × Bool) (x₂ : Fin n → X₂) :
    marginalChannel₁ (augLeftChannel W) n x₁b x₂ = PMF.pure (fun t ↦ (x₁b t).2) := by
  rw [marginalChannel₁_def]
  dsimp [augLeftChannel]
  rw [PMF.map_comp]
  have hfn :
      ((fun z : Fin n → Bool × Y₂ ↦ fun i ↦ (z i).1) ∘
        fun (y₂ : Fin n → Y₂) (t : Fin n) ↦ ((x₁b t).2, y₂ t)) =
      Function.const _ (fun t ↦ (x₁b t).2) := by
    ext y₂ t
    rfl
  rw [hfn]
  exact PMF.map_const _ _

private lemma augLeft_marginalChannel₂ {X₁ X₂ Y₁ Y₂ : Type*}
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂) (n : ℕ)
    (x₁b : Fin n → X₁ × Bool) (x₂ : Fin n → X₂) :
    marginalChannel₂ (augLeftChannel W) n x₁b x₂ =
      marginalChannel₂ W n (fun t ↦ (x₁b t).1) x₂ := by
  rw [marginalChannel₂_def]
  dsimp [augLeftChannel]
  rw [PMF.map_comp]
  exact PMF.map_id _

private lemma augLeft_effectiveChannel₁ {X₁ X₂ Y₁ Y₂ : Type*}
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂)
    (X₂_proc : InputProcess X₂) (n : ℕ) (x₁b : Fin n → X₁ × Bool) :
    effectiveChannel₁ (augLeftChannel W) X₂_proc n x₁b = PMF.pure (fun t ↦ (x₁b t).2) := by
  rw [effectiveChannel₁_def]
  simp_rw [augLeft_marginalChannel₁]
  exact PMF.bind_const _ _

private lemma augLeft_effectiveChannel₂ {X₁ X₂ Y₁ Y₂ : Type*}
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂)
    (X₁_proc : InputProcess X₁) (n : ℕ) :
    effectiveChannel₂ (augLeftChannel W) (augLeftInput X₁_proc) n =
      effectiveChannel₂ W X₁_proc n := by
  ext x₂ y₂
  rw [effectiveChannel₂_def, effectiveChannel₂_def]
  have hbind : (augLeftInput X₁_proc n).bind
      (fun x₁b ↦ marginalChannel₂ (augLeftChannel W) n x₁b x₂) =
      (X₁_proc n).bind fun x₁ ↦ marginalChannel₂ W n x₁ x₂ := by
    dsimp [augLeftInput]
    rw [PMF.bind_bind]
    congr 1
    funext x₁
    rw [PMF.bind_map]
    simp only [Function.comp_def]
    simp_rw [augLeft_marginalChannel₂]
    exact PMF.bind_const _ _
  exact congrFun (congrArg DFunLike.coe hbind) y₂

private lemma augLeft_probThresholdTypicalCompl₁_eq_zero {X₁ X₂ Y₁ Y₂ : Type*}
    [Fintype X₁] (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂)
    (X₁_proc : InputProcess X₁) (X₂_proc : InputProcess X₂)
    {n : ℕ} (hn : 1 ≤ n) {γ : ℝ} (hγ : γ < Real.log 2) :
    probThresholdTypicalCompl₁ (augLeftChannel W) (augLeftInput X₁_proc) X₂_proc n 1 γ = 0 := by
  rw [probThresholdTypicalCompl₁_def]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  have hout :
      channelOutputPMF (augLeftInput X₁_proc n)
        (effectiveChannel₁ (augLeftChannel W) X₂_proc n) =
        unifBoolVecPMF n := by
    rw [channelOutputPMF_def]
    dsimp [augLeftInput]
    rw [PMF.bind_bind]
    have hinner : ∀ x₁ : Fin n → X₁,
        (((unifBoolVecPMF n).map fun b t ↦ (x₁ t, b t)).bind
          (effectiveChannel₁ (augLeftChannel W) X₂_proc n)) =
          unifBoolVecPMF n := by
      intro x₁
      rw [PMF.bind_map]
      simp only [Function.comp_def, augLeft_effectiveChannel₁]
      exact PMF.bind_pure _
    simp_rw [hinner]
    exact PMF.bind_const _ _
  by_cases hz : z.2 = fun t ↦ (z.1 t).2
  · have hpos : ¬ generalInfoDensity (effectiveChannel₁ (augLeftChannel W) X₂_proc)
        (augLeftInput X₁_proc) n z ≤ γ := by
      rw [generalInfoDensity_def, augLeft_effectiveChannel₁, hout, hz, PMF.pure_apply_self,
        unifBoolVecPMF_apply, ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_pow,
        ENNReal.toReal_ofNat, div_inv_eq_mul, one_mul, Real.log_pow]
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hdens : (1 / (n : ℝ)) * ((n : ℝ) * Real.log 2) = Real.log 2 := by
        field_simp [hn_pos.ne']
      rw [hdens]
      linarith
    simp [hpos]
  · have hjoint : (channelJointPMF (augLeftInput X₁_proc n)
        (effectiveChannel₁ (augLeftChannel W) X₂_proc n) z).toReal = 0 := by
      rw [channelJointPMF_apply_prod, augLeft_effectiveChannel₁,
        PMF.pure_apply_of_ne _ _ hz, mul_zero, ENNReal.toReal_zero]
    simp [hjoint]

private def augRightChannel {X₁ X₂ Y₁ Y₂ : Type*}
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂) :
    GeneralInterferenceChannel X₁ (X₂ × Bool) Y₁ Bool := fun n x ↦
  (marginalChannel₁ W n (fun t ↦ (x t).1) (fun t ↦ (x t).2.1)).map
    (fun y₁ t ↦ (y₁ t, (x t).2.2))

private def augRightInput {X₂ : Type*} (X₂_proc : InputProcess X₂) :
    InputProcess (X₂ × Bool) := fun n ↦
  (X₂_proc n).bind fun x₂ ↦
    (unifBoolVecPMF n).map fun b t ↦ (x₂ t, b t)

private lemma augRight_marginalChannel₂ {X₁ X₂ Y₁ Y₂ : Type*}
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂) (n : ℕ)
    (x₁ : Fin n → X₁) (x₂b : Fin n → X₂ × Bool) :
    marginalChannel₂ (augRightChannel W) n x₁ x₂b = PMF.pure (fun t ↦ (x₂b t).2) := by
  rw [marginalChannel₂_def]
  dsimp [augRightChannel]
  rw [PMF.map_comp]
  have hfn :
      ((fun z : Fin n → Y₁ × Bool ↦ fun i ↦ (z i).2) ∘
        fun (y₁ : Fin n → Y₁) (t : Fin n) ↦ (y₁ t, (x₂b t).2)) =
      Function.const _ (fun t ↦ (x₂b t).2) := by
    ext y₁ t
    rfl
  rw [hfn]
  exact PMF.map_const _ _

private lemma augRight_marginalChannel₁ {X₁ X₂ Y₁ Y₂ : Type*}
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂) (n : ℕ)
    (x₁ : Fin n → X₁) (x₂b : Fin n → X₂ × Bool) :
    marginalChannel₁ (augRightChannel W) n x₁ x₂b =
      marginalChannel₁ W n x₁ (fun t ↦ (x₂b t).1) := by
  rw [marginalChannel₁_def]
  dsimp [augRightChannel]
  rw [PMF.map_comp]
  exact PMF.map_id _

private lemma augRight_effectiveChannel₂ {X₁ X₂ Y₁ Y₂ : Type*}
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂)
    (X₁_proc : InputProcess X₁) (n : ℕ) (x₂b : Fin n → X₂ × Bool) :
    effectiveChannel₂ (augRightChannel W) X₁_proc n x₂b = PMF.pure (fun t ↦ (x₂b t).2) := by
  rw [effectiveChannel₂_def]
  simp_rw [augRight_marginalChannel₂]
  exact PMF.bind_const _ _

private lemma augRight_effectiveChannel₁ {X₁ X₂ Y₁ Y₂ : Type*}
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂)
    (X₂_proc : InputProcess X₂) (n : ℕ) :
    effectiveChannel₁ (augRightChannel W) (augRightInput X₂_proc) n =
      effectiveChannel₁ W X₂_proc n := by
  ext x₁ y₁
  rw [effectiveChannel₁_def, effectiveChannel₁_def]
  have hbind : (augRightInput X₂_proc n).bind
      (fun x₂b ↦ marginalChannel₁ (augRightChannel W) n x₁ x₂b) =
      (X₂_proc n).bind fun x₂ ↦ marginalChannel₁ W n x₁ x₂ := by
    dsimp [augRightInput]
    rw [PMF.bind_bind]
    congr 1
    funext x₂
    rw [PMF.bind_map]
    simp only [Function.comp_def]
    simp_rw [augRight_marginalChannel₁]
    exact PMF.bind_const _ _
  exact congrFun (congrArg DFunLike.coe hbind) y₁

private lemma augRight_probThresholdTypicalCompl₂_eq_zero {X₁ X₂ Y₁ Y₂ : Type*}
    [Fintype X₂] (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂)
    (X₁_proc : InputProcess X₁) (X₂_proc : InputProcess X₂)
    {n : ℕ} (hn : 1 ≤ n) {γ : ℝ} (hγ : γ < Real.log 2) :
    probThresholdTypicalCompl₂ (augRightChannel W) X₁_proc (augRightInput X₂_proc) n 1 γ = 0 := by
  rw [probThresholdTypicalCompl₂_def]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  have hout :
      channelOutputPMF (augRightInput X₂_proc n)
        (effectiveChannel₂ (augRightChannel W) X₁_proc n) =
        unifBoolVecPMF n := by
    rw [channelOutputPMF_def]
    dsimp [augRightInput]
    rw [PMF.bind_bind]
    have hinner : ∀ x₂ : Fin n → X₂,
        (((unifBoolVecPMF n).map fun b t ↦ (x₂ t, b t)).bind
          (effectiveChannel₂ (augRightChannel W) X₁_proc n)) =
          unifBoolVecPMF n := by
      intro x₂
      rw [PMF.bind_map]
      simp only [Function.comp_def, augRight_effectiveChannel₂]
      exact PMF.bind_pure _
    simp_rw [hinner]
    exact PMF.bind_const _ _
  by_cases hz : z.2 = fun t ↦ (z.1 t).2
  · have hpos : ¬ generalInfoDensity (effectiveChannel₂ (augRightChannel W) X₁_proc)
        (augRightInput X₂_proc) n z ≤ γ := by
      rw [generalInfoDensity_def, augRight_effectiveChannel₂, hout, hz, PMF.pure_apply_self,
        unifBoolVecPMF_apply, ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_pow,
        ENNReal.toReal_ofNat, div_inv_eq_mul, one_mul, Real.log_pow]
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hdens : (1 / (n : ℝ)) * ((n : ℝ) * Real.log 2) = Real.log 2 := by
        field_simp [hn_pos.ne']
      rw [hdens]
      linarith
    simp [hpos]
  · have hjoint : (channelJointPMF (augRightInput X₂_proc n)
        (effectiveChannel₂ (augRightChannel W) X₁_proc n) z).toReal = 0 := by
      rw [channelJointPMF_apply_prod, augRight_effectiveChannel₂,
        PMF.pure_apply_of_ne _ _ hz, mul_zero, ENNReal.toReal_zero]
    simp [hjoint]

private lemma exists_sequence_codes_for_margin {X₁ X₂ Y₁ Y₂ : Type*}
    [Finite X₁] [Finite X₂] [Fintype Y₁] [Fintype Y₂]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂)
    (X₁_proc : InputProcess X₁) (X₂_proc : InputProcess X₂)
    {R : ℝ × ℝ} (hR : R ∈ achievableRect W X₁_proc X₂_proc)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (M₁ M₂ : ℕ → ℕ)
      (C : ∀ n, InterferenceChannelCode X₁ X₂ Y₁ Y₂ n (M₁ n) (M₂ n)) (N : ℕ),
      (∀ n, 0 < M₁ n ∧ 0 < M₂ n) ∧
      (∀ n ≥ N,
        err₁ W (C n) ≤ δ ∧ err₂ W (C n) ≤ δ ∧
        R.1 - δ ≤ Real.log (M₁ n : ℝ) / (n : ℝ) ∧
        R.2 - δ ≤ Real.log (M₂ n : ℝ) / (n : ℝ)) := by
  let _ := Fintype.ofFinite X₁
  let _ := Fintype.ofFinite X₂
  rw [mem_achievableRect_iff] at hR
  obtain ⟨⟨hR1_0, hR1_le⟩, ⟨hR2_0, hR2_le⟩⟩ := hR
  let x₁_base : ∀ n, Fin n → X₁ := fun n ↦ (X₁_proc n).support_nonempty.choose
  let x₂_base : ∀ n, Fin n → X₂ := fun n ↦ (X₂_proc n).support_nonempty.choose
  rcases eq_or_lt_of_le hR1_0 with hR1_eq | hR1_pos <;>
    rcases eq_or_lt_of_le hR2_0 with hR2_eq | hR2_pos
  · refine ⟨fun _ ↦ 1, fun _ ↦ 1, fun n ↦ trivialOneCode (x₁_base n) (x₂_base n), 1,
      fun _ ↦ ⟨Nat.one_pos, Nat.one_pos⟩, fun n _ ↦ ?_⟩
    rw [err₁_trivialOneCode, err₂_trivialOneCode]
    simp only [Nat.cast_one, Real.log_one, zero_div]
    exact ⟨hδ.le, hδ.le, by linarith, by linarith⟩
  · let γ : ℝ := min (δ / 3) (min (R.2 / 3) (Real.log 2 / 2))
    have hγ : 0 < γ :=
      lt_min (div_pos hδ three_pos)
        (lt_min (div_pos hR2_pos three_pos) (half_pos (Real.log_pos one_lt_two)))
    have hγ_δ : 3 * γ ≤ δ := by
      have h1 : γ ≤ δ / 3 := min_le_left _ _
      linarith
    have hγ_R2 : 3 * γ ≤ R.2 := by
      have h1 : γ ≤ R.2 / 3 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hγ_log2 : γ < Real.log 2 := by
      have h1 : γ ≤ Real.log 2 / 2 := (min_le_right _ _).trans (min_le_right _ _)
      have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      linarith
    let M₂ : ℕ → ℕ := fun n ↦ Nat.floor (Real.exp ((n : ℝ) * (R.2 - 2 * γ)))
    have hM₂_pos : ∀ n, 0 < M₂ n := fun _ ↦ floor_exp_pos (by linarith)
    have hex_aug : ∀ n : ℕ, 1 ≤ n →
        ∃ C_aug : InterferenceChannelCode (X₁ × Bool) X₂ Bool Y₂ n 1 (M₂ n),
          err₁ (augLeftChannel W) C_aug + err₂ (augLeftChannel W) C_aug ≤
            probThresholdTypicalCompl₁ (augLeftChannel W) (augLeftInput X₁_proc) X₂_proc n 1 γ +
            probThresholdTypicalCompl₂ (augLeftChannel W) (augLeftInput X₁_proc) X₂_proc n
              (M₂ n) γ +
            2 * Real.exp (-(n : ℝ) * γ) :=
      fun n hn ↦ exists_code_err_add_le (augLeftChannel W) (augLeftInput X₁_proc) X₂_proc
        hn Nat.one_pos (hM₂_pos n) hγ
    let projCode : ∀ n, InterferenceChannelCode X₁ X₂ Y₁ Y₂ n 1 (M₂ n) := fun n ↦
      if hn : 1 ≤ n then
        let C_aug := (hex_aug n hn).choose
        { enc₁ := fun i t ↦ (C_aug.enc₁ i t).1
          enc₂ := C_aug.enc₂
          decSet₁ := fun _ ↦ Set.univ
          decSet₂ := C_aug.decSet₂
          pairwiseDisjoint_decSet₁ := fun i _ j _ hij ↦ absurd (Subsingleton.elim i j) hij
          iUnion_decSet₁ := by ext y; simp
          pairwiseDisjoint_decSet₂ := C_aug.pairwiseDisjoint_decSet₂
          iUnion_decSet₂ := C_aug.iUnion_decSet₂ }
      else
        { enc₁ := fun _ ↦ x₁_base n
          enc₂ := fun _ ↦ x₂_base n
          decSet₁ := fun _ ↦ Set.univ
          decSet₂ := fun j ↦ if j = ⟨0, hM₂_pos n⟩ then Set.univ else ∅
          pairwiseDisjoint_decSet₁ := fun i _ j _ hij ↦ absurd (Subsingleton.elim i j) hij
          iUnion_decSet₁ := by ext y; simp
          pairwiseDisjoint_decSet₂ := fun i _ j _ hij ↦ by
            rw [Function.onFun, Set.disjoint_left]
            intro y hyi hyj
            by_cases hi0 : i = ⟨0, hM₂_pos n⟩ <;> by_cases hj0 : j = ⟨0, hM₂_pos n⟩
            · exact hij (hi0.trans hj0.symm)
            · simp [hj0] at hyj
            · simp [hi0] at hyi
            · simp [hi0] at hyi
          iUnion_decSet₂ := by
            ext y
            simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
            exact ⟨⟨0, hM₂_pos n⟩, by simp⟩ }
    have hI2_aug : spectralInfMutualInfo₂ (augLeftChannel W) (augLeftInput X₁_proc) X₂_proc =
        spectralInfMutualInfo₂ W X₁_proc X₂_proc := by
      rw [spectralInfMutualInfo₂_def, spectralInfMutualInfo₂_def]
      congr 1
      funext n
      exact augLeft_effectiveChannel₂ W X₁_proc n
    have hpt2 := tendsto_probThresholdTypicalCompl₂_floor (augLeftChannel W)
      (augLeftInput X₁_proc) X₂_proc R.2 γ (by linarith) (by linarith)
    have herr_bnd : Tendsto (fun n : ℕ ↦
        probThresholdTypicalCompl₂ (augLeftChannel W) (augLeftInput X₁_proc) X₂_proc n (M₂ n) γ +
          2 * Real.exp (-(n : ℝ) * γ)) atTop (𝓝 0) := by
      simpa using hpt2.add (tendsto_const_nhds.mul (tendsto_exp_neg_mul_nat hγ))
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp herr_bnd δ hδ
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
      (eventually_sub_le_log_floor_exp_div R.2 γ hγ hγ_R2)
    refine ⟨fun _ ↦ 1, M₂, projCode, max 1 (max N₁ N₂),
      fun n ↦ ⟨Nat.one_pos, hM₂_pos n⟩, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
    have hnN₁ : N₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have hnN₂ : N₂ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    have herr₁_eq : err₁ W (projCode n) = 0 := by
      rw [err₁_def]
      simp [projCode, hn1]
    have herr₂_eq : err₂ W (projCode n) = err₂ (augLeftChannel W) (hex_aug n hn1).choose := by
      rw [err₂_def, err₂_def]
      simp only [projCode, hn1, ↓reduceDIte]
      refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun y₂ _ ↦ ?_)
      rw [augLeft_marginalChannel₂]
    have hsum_le := (hex_aug n hn1).choose_spec
    have hzero := augLeft_probThresholdTypicalCompl₁_eq_zero W X₁_proc X₂_proc hn1 hγ_log2
    have hdist := hN₁ n hnN₁
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
      rw [probThresholdTypicalCompl₂_def]
      have h1 : 0 ≤ ∑ z : (Fin n → X₂) × (Fin n → Y₂),
          if generalInfoDensity (effectiveChannel₂ (augLeftChannel W) (augLeftInput X₁_proc))
              X₂_proc n z ≤ Real.log (M₂ n : ℝ) / (n : ℝ) + γ
          then (channelJointPMF (X₂_proc n)
            (effectiveChannel₂ (augLeftChannel W) (augLeftInput X₁_proc) n) z).toReal else 0 :=
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
      linarith [Real.exp_pos (-(n : ℝ) * γ)])] at hdist
    have herr₁_aug_nn := err₁_nonneg (augLeftChannel W) (hex_aug n hn1).choose
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · simp only [Nat.cast_one, Real.log_one, zero_div]
      linarith
    · have hrate := hN₂ n hnN₂
      linarith
  · let γ : ℝ := min (δ / 3) (min (R.1 / 3) (Real.log 2 / 2))
    have hγ : 0 < γ :=
      lt_min (div_pos hδ three_pos)
        (lt_min (div_pos hR1_pos three_pos) (half_pos (Real.log_pos one_lt_two)))
    have hγ_δ : 3 * γ ≤ δ := by
      have h1 : γ ≤ δ / 3 := min_le_left _ _
      linarith
    have hγ_R1 : 3 * γ ≤ R.1 := by
      have h1 : γ ≤ R.1 / 3 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hγ_log2 : γ < Real.log 2 := by
      have h1 : γ ≤ Real.log 2 / 2 := (min_le_right _ _).trans (min_le_right _ _)
      have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      linarith
    let M₁ : ℕ → ℕ := fun n ↦ Nat.floor (Real.exp ((n : ℝ) * (R.1 - 2 * γ)))
    have hM₁_pos : ∀ n, 0 < M₁ n := fun _ ↦ floor_exp_pos (by linarith)
    have hex_aug : ∀ n : ℕ, 1 ≤ n →
        ∃ C_aug : InterferenceChannelCode X₁ (X₂ × Bool) Y₁ Bool n (M₁ n) 1,
          err₁ (augRightChannel W) C_aug + err₂ (augRightChannel W) C_aug ≤
            probThresholdTypicalCompl₁ (augRightChannel W) X₁_proc (augRightInput X₂_proc) n
              (M₁ n) γ +
            probThresholdTypicalCompl₂ (augRightChannel W) X₁_proc (augRightInput X₂_proc) n 1 γ +
            2 * Real.exp (-(n : ℝ) * γ) :=
      fun n hn ↦ exists_code_err_add_le (augRightChannel W) X₁_proc (augRightInput X₂_proc)
        hn (hM₁_pos n) Nat.one_pos hγ
    let projCode : ∀ n, InterferenceChannelCode X₁ X₂ Y₁ Y₂ n (M₁ n) 1 := fun n ↦
      if hn : 1 ≤ n then
        let C_aug := (hex_aug n hn).choose
        { enc₁ := C_aug.enc₁
          enc₂ := fun j t ↦ (C_aug.enc₂ j t).1
          decSet₁ := C_aug.decSet₁
          decSet₂ := fun _ ↦ Set.univ
          pairwiseDisjoint_decSet₁ := C_aug.pairwiseDisjoint_decSet₁
          iUnion_decSet₁ := C_aug.iUnion_decSet₁
          pairwiseDisjoint_decSet₂ := fun i _ j _ hij ↦ absurd (Subsingleton.elim i j) hij
          iUnion_decSet₂ := by ext y; simp }
      else
        { enc₁ := fun _ ↦ x₁_base n
          enc₂ := fun _ ↦ x₂_base n
          decSet₁ := fun i ↦ if i = ⟨0, hM₁_pos n⟩ then Set.univ else ∅
          decSet₂ := fun _ ↦ Set.univ
          pairwiseDisjoint_decSet₁ := fun i _ j _ hij ↦ by
            rw [Function.onFun, Set.disjoint_left]
            intro y hyi hyj
            by_cases hi0 : i = ⟨0, hM₁_pos n⟩ <;> by_cases hj0 : j = ⟨0, hM₁_pos n⟩
            · exact hij (hi0.trans hj0.symm)
            · simp [hj0] at hyj
            · simp [hi0] at hyi
            · simp [hi0] at hyi
          iUnion_decSet₁ := by
            ext y
            simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
            exact ⟨⟨0, hM₁_pos n⟩, by simp⟩
          pairwiseDisjoint_decSet₂ := fun i _ j _ hij ↦ absurd (Subsingleton.elim i j) hij
          iUnion_decSet₂ := by ext y; simp }
    have hI1_aug : spectralInfMutualInfo₁ (augRightChannel W) X₁_proc (augRightInput X₂_proc) =
        spectralInfMutualInfo₁ W X₁_proc X₂_proc := by
      rw [spectralInfMutualInfo₁_def, spectralInfMutualInfo₁_def]
      congr 1
      funext n
      exact augRight_effectiveChannel₁ W X₂_proc n
    have hpt1 := tendsto_probThresholdTypicalCompl₁_floor (augRightChannel W)
      X₁_proc (augRightInput X₂_proc) R.1 γ (by linarith) (by linarith)
    have herr_bnd : Tendsto (fun n : ℕ ↦
        probThresholdTypicalCompl₁ (augRightChannel W) X₁_proc (augRightInput X₂_proc) n (M₁ n) γ +
          2 * Real.exp (-(n : ℝ) * γ)) atTop (𝓝 0) := by
      simpa using hpt1.add (tendsto_const_nhds.mul (tendsto_exp_neg_mul_nat hγ))
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp herr_bnd δ hδ
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
      (eventually_sub_le_log_floor_exp_div R.1 γ hγ hγ_R1)
    refine ⟨M₁, fun _ ↦ 1, projCode, max 1 (max N₁ N₂),
      fun n ↦ ⟨hM₁_pos n, Nat.one_pos⟩, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
    have hnN₁ : N₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have hnN₂ : N₂ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    have herr₂_eq : err₂ W (projCode n) = 0 := by
      rw [err₂_def]
      simp [projCode, hn1]
    have herr₁_eq : err₁ W (projCode n) = err₁ (augRightChannel W) (hex_aug n hn1).choose := by
      rw [err₁_def, err₁_def]
      simp only [projCode, hn1, ↓reduceDIte]
      refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun y₁ _ ↦ ?_)
      rw [augRight_marginalChannel₁]
    have hsum_le := (hex_aug n hn1).choose_spec
    have hzero := augRight_probThresholdTypicalCompl₂_eq_zero W X₁_proc X₂_proc hn1 hγ_log2
    have hdist := hN₁ n hnN₁
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
      rw [probThresholdTypicalCompl₁_def]
      have h1 : 0 ≤ ∑ z : (Fin n → X₁) × (Fin n → Y₁),
          if generalInfoDensity (effectiveChannel₁ (augRightChannel W) (augRightInput X₂_proc))
              X₁_proc n z ≤ Real.log (M₁ n : ℝ) / (n : ℝ) + γ
          then (channelJointPMF (X₁_proc n)
            (effectiveChannel₁ (augRightChannel W) (augRightInput X₂_proc) n) z).toReal else 0 :=
        Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
      linarith [Real.exp_pos (-(n : ℝ) * γ)])] at hdist
    have herr₂_aug_nn := err₂_nonneg (augRightChannel W) (hex_aug n hn1).choose
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · have hrate := hN₂ n hnN₂
      linarith
    · simp only [Nat.cast_one, Real.log_one, zero_div]
      linarith
  · let γ : ℝ := min (δ / 3) (min (R.1 / 3) (R.2 / 3))
    have hγ : 0 < γ :=
      lt_min (div_pos hδ three_pos)
        (lt_min (div_pos hR1_pos three_pos) (div_pos hR2_pos three_pos))
    have hγ_δ : 3 * γ ≤ δ := by
      have h1 : γ ≤ δ / 3 := min_le_left _ _
      linarith
    have hγ_R1 : 3 * γ ≤ R.1 := by
      have h1 : γ ≤ R.1 / 3 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hγ_R2 : 3 * γ ≤ R.2 := by
      have h1 : γ ≤ R.2 / 3 := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    let M₁ : ℕ → ℕ := fun n ↦ Nat.floor (Real.exp ((n : ℝ) * (R.1 - 2 * γ)))
    let M₂ : ℕ → ℕ := fun n ↦ Nat.floor (Real.exp ((n : ℝ) * (R.2 - 2 * γ)))
    have hM₁_pos : ∀ n, 0 < M₁ n := fun _ ↦ floor_exp_pos (by linarith)
    have hM₂_pos : ∀ n, 0 < M₂ n := fun _ ↦ floor_exp_pos (by linarith)
    have hex_c : ∀ n : ℕ, 1 ≤ n →
        ∃ C : InterferenceChannelCode X₁ X₂ Y₁ Y₂ n (M₁ n) (M₂ n),
          err₁ W C + err₂ W C ≤
            probThresholdTypicalCompl₁ W X₁_proc X₂_proc n (M₁ n) γ +
            probThresholdTypicalCompl₂ W X₁_proc X₂_proc n (M₂ n) γ +
            2 * Real.exp (-(n : ℝ) * γ) :=
      fun n hn ↦ exists_code_err_add_le W X₁_proc X₂_proc hn (hM₁_pos n) (hM₂_pos n) hγ
    let C_seq : ∀ n, InterferenceChannelCode X₁ X₂ Y₁ Y₂ n (M₁ n) (M₂ n) := fun n ↦
      if hn : 1 ≤ n then
        (hex_c n hn).choose
      else
        { enc₁ := fun _ ↦ x₁_base n
          enc₂ := fun _ ↦ x₂_base n
          decSet₁ := fun i ↦ if i = ⟨0, hM₁_pos n⟩ then Set.univ else ∅
          decSet₂ := fun j ↦ if j = ⟨0, hM₂_pos n⟩ then Set.univ else ∅
          pairwiseDisjoint_decSet₁ := fun i _ j _ hij ↦ by
            rw [Function.onFun, Set.disjoint_left]
            intro y hyi hyj
            by_cases hi0 : i = ⟨0, hM₁_pos n⟩ <;> by_cases hj0 : j = ⟨0, hM₁_pos n⟩
            · exact hij (hi0.trans hj0.symm)
            · simp [hj0] at hyj
            · simp [hi0] at hyi
            · simp [hi0] at hyi
          iUnion_decSet₁ := by
            ext y
            simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
            exact ⟨⟨0, hM₁_pos n⟩, by simp⟩
          pairwiseDisjoint_decSet₂ := fun i _ j _ hij ↦ by
            rw [Function.onFun, Set.disjoint_left]
            intro y hyi hyj
            by_cases hi0 : i = ⟨0, hM₂_pos n⟩ <;> by_cases hj0 : j = ⟨0, hM₂_pos n⟩
            · exact hij (hi0.trans hj0.symm)
            · simp [hj0] at hyj
            · simp [hi0] at hyi
            · simp [hi0] at hyi
          iUnion_decSet₂ := by
            ext y
            simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
            exact ⟨⟨0, hM₂_pos n⟩, by simp⟩ }
    have hpt1 := tendsto_probThresholdTypicalCompl₁_floor W X₁_proc X₂_proc R.1 γ
      (by linarith) (by linarith)
    have hpt2 := tendsto_probThresholdTypicalCompl₂_floor W X₁_proc X₂_proc R.2 γ
      (by linarith) (by linarith)
    have herr_bnd : Tendsto (fun n : ℕ ↦
        probThresholdTypicalCompl₁ W X₁_proc X₂_proc n (M₁ n) γ +
        probThresholdTypicalCompl₂ W X₁_proc X₂_proc n (M₂ n) γ +
        2 * Real.exp (-(n : ℝ) * γ)) atTop (𝓝 0) := by
      simpa using (hpt1.add hpt2).add (tendsto_const_nhds.mul (tendsto_exp_neg_mul_nat hγ))
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp herr_bnd δ hδ
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
      (eventually_sub_le_log_floor_exp_div R.1 γ hγ hγ_R1)
    obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp
      (eventually_sub_le_log_floor_exp_div R.2 γ hγ hγ_R2)
    refine ⟨M₁, M₂, C_seq, max 1 (max N₁ (max N₂ N₃)),
      fun n ↦ ⟨hM₁_pos n, hM₂_pos n⟩, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
    have hnN₁ : N₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have hnN₂ : N₂ ≤ n :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn
    have hnN₃ : N₃ ≤ n :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn
    have hC_eq : C_seq n = (hex_c n hn1).choose := by
      simp only [C_seq, hn1, ↓reduceDIte]
    have hsum_le := (hex_c n hn1).choose_spec
    rw [← hC_eq] at hsum_le
    have hdist := hN₁ n hnN₁
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
      have hp1 : 0 ≤ probThresholdTypicalCompl₁ W X₁_proc X₂_proc n (M₁ n) γ := by
        rw [probThresholdTypicalCompl₁_def]
        exact Finset.sum_nonneg fun _ _ ↦ by
          split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
      have hp2 : 0 ≤ probThresholdTypicalCompl₂ W X₁_proc X₂_proc n (M₂ n) γ := by
        rw [probThresholdTypicalCompl₂_def]
        exact Finset.sum_nonneg fun _ _ ↦ by
          split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
      linarith [Real.exp_pos (-(n : ℝ) * γ)])] at hdist
    have herr1_nn := err₁_nonneg W (C_seq n)
    have herr2_nn := err₂_nonneg W (C_seq n)
    have hr1 := hN₂ n hnN₂
    have hr2 := hN₃ n hnN₃
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **Direct achievability part of Theorem 1**: for every independent input process pair
$(\mathbf{X}_1, \mathbf{X}_2) \in S_I$, every rate pair in
$\mathcal{R}_{\mathbf{W}}(\mathbf{X}_1, \mathbf{X}_2)$ is achievable. -/
theorem achievableRect_subset_capacityRegion {X₁ X₂ Y₁ Y₂ : Type*}
    [Finite X₁] [Finite X₂] [Fintype Y₁] [Fintype Y₂]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂)
    (X₁_proc : InputProcess X₁) (X₂_proc : InputProcess X₂) :
    achievableRect W X₁_proc X₂_proc ⊆ capacityRegion W := by
  intro R hR
  rw [mem_capacityRegion_iff, isAchievableRatePair_def]
  have hR_rect := (mem_achievableRect_iff W X₁_proc X₂_proc R).mp hR
  let δ : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  have hδ_pos : ∀ m, 0 < δ m := fun m ↦ by dsimp [δ]; positivity
  have hex_seq : ∀ m : ℕ, ∃ (M₁ M₂ : ℕ → ℕ)
      (C : ∀ n, InterferenceChannelCode X₁ X₂ Y₁ Y₂ n (M₁ n) (M₂ n)) (N : ℕ),
      (∀ n, 0 < M₁ n ∧ 0 < M₂ n) ∧
      (∀ n ≥ N,
        err₁ W (C n) ≤ δ m ∧ err₂ W (C n) ≤ δ m ∧
        R.1 - δ m ≤ Real.log (M₁ n : ℝ) / (n : ℝ) ∧
        R.2 - δ m ≤ Real.log (M₂ n : ℝ) / (n : ℝ)) :=
    fun m ↦ exists_sequence_codes_for_margin W X₁_proc X₂_proc hR (hδ_pos m)
  let M₁_seq : ℕ → ℕ → ℕ := fun m ↦ (hex_seq m).choose
  let M₂_seq : ℕ → ℕ → ℕ := fun m ↦ (hex_seq m).choose_spec.choose
  let C_seq : ∀ m n, InterferenceChannelCode X₁ X₂ Y₁ Y₂ n (M₁_seq m n) (M₂_seq m n) :=
    fun m ↦ (hex_seq m).choose_spec.choose_spec.choose
  let rawN : ℕ → ℕ := fun m ↦ (hex_seq m).choose_spec.choose_spec.choose_spec.choose
  have hM_seq_pos : ∀ m n, 0 < M₁_seq m n ∧ 0 < M₂_seq m n :=
    fun m ↦ (hex_seq m).choose_spec.choose_spec.choose_spec.choose_spec.1
  have hbound_seq : ∀ m n, rawN m ≤ n →
      err₁ W (C_seq m n) ≤ δ m ∧ err₂ W (C_seq m n) ≤ δ m ∧
      R.1 - δ m ≤ Real.log (M₁_seq m n : ℝ) / (n : ℝ) ∧
      R.2 - δ m ≤ Real.log (M₂_seq m n : ℝ) / (n : ℝ) :=
    fun m ↦ (hex_seq m).choose_spec.choose_spec.choose_spec.choose_spec.2
  let N : ℕ → ℕ := Nat.rec (rawN 0) (fun m prev ↦ max (prev + 1) (rawN (m + 1)))
  have hN_ge_self : ∀ m, m ≤ N m := by
    intro m
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      dsimp [N]
      exact le_trans (Nat.succ_le_succ ih) (le_max_left _ _)
  have hrawN_le : ∀ m, rawN m ≤ N m := by
    intro m
    cases m with
    | zero => exact le_rfl
    | succ m => exact le_max_right _ _
  let activeSet : ℕ → Finset ℕ := fun n ↦
    @Finset.filter ℕ (fun m ↦ N m ≤ n) (fun m ↦ Nat.decLe (N m) n) (Finset.range (n + 1))
  have h0_mem : ∀ {n : ℕ}, N 0 ≤ n → 0 ∈ activeSet n := fun {n} hn0 ↦
    (@Finset.mem_filter ℕ (fun m ↦ N m ≤ n) (fun m ↦ Nat.decLe (N m) n)
      (Finset.range (n + 1)) 0).mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n), hn0⟩
  let idx : ℕ → ℕ := fun n ↦
    @dite ℕ (N 0 ≤ n) (Nat.decLe (N 0) n)
      (fun hn0 ↦ (activeSet n).max' ⟨0, h0_mem hn0⟩) (fun _ ↦ 0)
  have hidx_spec : ∀ {k n : ℕ}, N k ≤ n →
      k ≤ idx n ∧ rawN (idx n) ≤ n := by
    intro k n hnk
    have hk_le_n : k ≤ n := (hN_ge_self k).trans hnk
    have hn0 : N 0 ≤ n := le_trans (by
      clear hnk hk_le_n
      induction k with
      | zero => exact le_rfl
      | succ k ih => exact ih.trans (le_trans (Nat.le_succ _) (le_max_left _ _))) hnk
    have hk_mem : k ∈ activeSet n :=
      (@Finset.mem_filter ℕ (fun m ↦ N m ≤ n) (fun m ↦ Nat.decLe (N m) n)
        (Finset.range (n + 1)) k).mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le_n), hnk⟩
    have hidx_eq : idx n = (activeSet n).max' ⟨0, h0_mem hn0⟩ := by
      simp only [idx, hn0, ↓reduceDIte]
    have hidx_mem : idx n ∈ activeSet n := by
      rw [hidx_eq]
      exact Finset.max'_mem _ _
    have hN_idx : N (idx n) ≤ n :=
      ((@Finset.mem_filter ℕ (fun m ↦ N m ≤ n) (fun m ↦ Nat.decLe (N m) n)
        (Finset.range (n + 1)) (idx n)).mp hidx_mem).2
    refine ⟨?_, (hrawN_le (idx n)).trans hN_idx⟩
    rw [hidx_eq]
    exact Finset.le_max' _ k hk_mem
  have hδ_anti : ∀ {a b : ℕ}, a ≤ b → δ b ≤ δ a := fun hab ↦ by
    dsimp [δ]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
  refine ⟨hR_rect.1.1, hR_rect.2.1,
    fun n ↦ M₁_seq (idx n) n, fun n ↦ M₂_seq (idx n) n, fun n ↦ C_seq (idx n) n,
    fun n ↦ hM_seq_pos (idx n) n, ?_, ?_, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine ⟨N k, fun n hn ↦ ?_⟩
    obtain ⟨hk_le, hraw_le⟩ := hidx_spec hn
    have h1 := (hbound_seq (idx n) n hraw_le).1
    have h2 := hδ_anti hk_le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (err₁_nonneg W (C_seq (idx n) n))]
    dsimp [δ] at h1 h2
    linarith
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine ⟨N k, fun n hn ↦ ?_⟩
    obtain ⟨hk_le, hraw_le⟩ := hidx_spec hn
    have h1 := (hbound_seq (idx n) n hraw_le).2.1
    have h2 := hδ_anti hk_le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (err₂_nonneg W (C_seq (idx n) n))]
    dsimp [δ] at h1 h2
    linarith
  · intro γ hγ
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hγ
    rw [eventually_atTop]
    refine ⟨N k, fun n hn ↦ ?_⟩
    obtain ⟨hk_le, hraw_le⟩ := hidx_spec hn
    have h1 := (hbound_seq (idx n) n hraw_le).2.2.1
    have h2 := hδ_anti hk_le
    dsimp [δ] at h1 h2
    linarith
  · intro γ hγ
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hγ
    rw [eventually_atTop]
    refine ⟨N k, fun n hn ↦ ?_⟩
    obtain ⟨hk_le, hraw_le⟩ := hidx_spec hn
    have h1 := (hbound_seq (idx n) n hraw_le).2.2.2
    have h2 := hδ_anti hk_le
    dsimp [δ] at h1 h2
    linarith

end DirectPart

section MainCapacityTheorem

/-- **Theorem 1** (Section III.A, eqs. (8)–(10),
`An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:328-338`):
the capacity region $\mathcal{C}(\mathbf{W})$ of a general two-user interference channel equals
the union of the information-spectrum achievable rate rectangles
$\mathcal{R}_{\mathbf{W}}(\mathbf{X}_1, \mathbf{X}_2)$ over all independent input process
pairs $(\mathbf{X}_1, \mathbf{X}_2) \in S_I$. -/
theorem capacityRegion_eq_iUnion_achievableRect {X₁ X₂ Y₁ Y₂ : Type*}
    [Finite X₁] [Finite X₂] [Fintype Y₁] [Fintype Y₂]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂) :
    capacityRegion W =
      ⋃ P₁₂ ∈ indepProcessPairSet X₁ X₂,
        achievableRect W (jointProcessMarginal₁ P₁₂) (jointProcessMarginal₂ P₁₂) := by
  refine Subset.antisymm ?_ ?_
  · intro R hR
    obtain ⟨P₁₂, hP, hRP⟩ := exists_inputProcess_of_mem_capacityRegion W hR
    exact Set.mem_biUnion hP hRP
  · refine Set.iUnion₂_subset fun P₁₂ _ ↦ ?_
    exact achievableRect_subset_capacityRegion W
      (jointProcessMarginal₁ P₁₂) (jointProcessMarginal₂ P₁₂)

/-- Explicit joint-process formulation of **Theorem 1** (Section III.A, eqs. (8)–(10),
`An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:328-338`) quantifying over all
joint input processes $\mathbf{P}_{12}$ witnessing $\mathbf{X}_1 \perp \mathbf{X}_2$ via
`AreIndependentProcesses`. -/
theorem capacityRegion_eq_biUnion_areIndependentProcesses {X₁ X₂ Y₁ Y₂ : Type*}
    [Finite X₁] [Finite X₂] [Fintype Y₁] [Fintype Y₂]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂) :
    capacityRegion W =
      ⋃ (P₁₂ : InputProcess (X₁ × X₂)) (X₁_proc : InputProcess X₁)
        (X₂_proc : InputProcess X₂)
        (_ : AreIndependentProcesses P₁₂ X₁_proc X₂_proc),
        achievableRect W X₁_proc X₂_proc := by
  rw [capacityRegion_eq_iUnion_achievableRect]
  ext R
  simp only [mem_indepProcessPairSet_iff, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨P₁₂, hP₁₂, hR⟩
    exact ⟨P₁₂, jointProcessMarginal₁ P₁₂, jointProcessMarginal₂ P₁₂, hP₁₂, hR⟩
  · rintro ⟨_, X₁_proc, X₂_proc, _, hR⟩
    refine ⟨prodInputProcess X₁_proc X₂_proc, ?_, ?_⟩
    · simpa only [jointProcessMarginal₁_prodInputProcess,
        jointProcessMarginal₂_prodInputProcess] using
        areIndependentProcesses_prodInputProcess X₁_proc X₂_proc
    · simpa [jointProcessMarginal₁_prodInputProcess,
        jointProcessMarginal₂_prodInputProcess] using hR

end MainCapacityTheorem

section NonVacuityOrthogonalBoolIC

/-- The noiseless orthogonal binary interference channel on `Bool × Bool`, delivering
$(x_1, x_2)$ without noise or cross-interference at every blocklength $n$. -/
def orthogonalBoolIC : GeneralInterferenceChannel Bool Bool Bool Bool :=
  fun _ x ↦ PMF.pure x

/-- Definitional unfolding of `orthogonalBoolIC`. -/
lemma orthogonalBoolIC_def :
    orthogonalBoolIC = fun _ x ↦ PMF.pure x := by rfl

private def unifBoolProcess : InputProcess Bool :=
  fun n ↦ unifBoolVecPMF n

private lemma pmf_map_pure {α β : Type*} (a : α) (f : α → β) :
    (PMF.pure a).map f = PMF.pure (f a) := by
  ext y
  rw [PMF.map_apply, tsum_eq_single a]
  · simp [PMF.pure_apply]
  · intro b hb
    simp [PMF.pure_apply, hb]

/-- Non-triviality of `indepProcessPairSet Bool Bool`: the maximally correlated binary joint
process $X_{1,t} = X_{2,t} \sim \mathrm{Unif}(\mathrm{Bool})$ does not lie in $S_I$. -/
theorem exists_not_mem_indepProcessPairSet_bool :
    ∃ P₁₂ : InputProcess (Bool × Bool), P₁₂ ∉ indepProcessPairSet Bool Bool := by
  let P_corr : InputProcess (Bool × Bool) := fun n ↦
    (unifBoolVecPMF n).map fun b i ↦ (b i, b i)
  refine ⟨P_corr, fun hmem ↦ ?_⟩
  rw [mem_indepProcessPairSet_iff, AreIndependentProcesses_def] at hmem
  have h1 := hmem 1 (fun _ ↦ true) (fun _ ↦ true)
  have hjoint : P_corr 1 (fun _ ↦ (true, true)) = (2 : ℝ≥0∞)⁻¹ := by
    dsimp [P_corr]
    rw [PMF.map_apply, tsum_eq_single (fun _ : Fin 1 ↦ true)]
    · simp [unifBoolVecPMF_apply]
    · intro b hb
      have hne : (fun _ : Fin 1 ↦ (true, true)) ≠ (fun i : Fin 1 ↦ (b i, b i)) := by
        intro h
        apply hb
        ext i
        exact (congrArg Prod.fst (congrFun h i)).symm
      simp [hne]
  have hmarg1 : jointProcessMarginal₁ P_corr 1 (fun _ ↦ true) = (2 : ℝ≥0∞)⁻¹ := by
    rw [jointProcessMarginal₁_def]
    dsimp [P_corr]
    rw [PMF.map_comp, show ((fun z : Fin 1 → Bool × Bool ↦ fun i ↦ (z i).1) ∘
        fun (b : Fin 1 → Bool) (i : Fin 1) ↦ (b i, b i)) = id from rfl,
      PMF.map_id, unifBoolVecPMF_apply]
    simp
  have hmarg2 : jointProcessMarginal₂ P_corr 1 (fun _ ↦ true) = (2 : ℝ≥0∞)⁻¹ := by
    rw [jointProcessMarginal₂_def]
    dsimp [P_corr]
    rw [PMF.map_comp, show ((fun z : Fin 1 → Bool × Bool ↦ fun i ↦ (z i).2) ∘
        fun (b : Fin 1 → Bool) (i : Fin 1) ↦ (b i, b i)) = id from rfl,
      PMF.map_id, unifBoolVecPMF_apply]
    simp
  rw [hjoint, hmarg1, hmarg2] at h1
  have h1_real := congrArg ENNReal.toReal h1
  norm_num at h1_real

private lemma effectiveChannel₁_orthogonalBoolIC_unif (n : ℕ) (x₁ : Fin n → Bool) :
    effectiveChannel₁ orthogonalBoolIC unifBoolProcess n x₁ = PMF.pure x₁ := by
  rw [effectiveChannel₁_def]
  have hmarg : ∀ x₂ : Fin n → Bool,
      marginalChannel₁ orthogonalBoolIC n x₁ x₂ = PMF.pure x₁ := by
    intro x₂
    rw [marginalChannel₁_def, orthogonalBoolIC_def]
    exact pmf_map_pure _ _
  simp_rw [hmarg]
  exact PMF.bind_const _ _

private lemma effectiveChannel₂_orthogonalBoolIC_unif (n : ℕ) (x₂ : Fin n → Bool) :
    effectiveChannel₂ orthogonalBoolIC unifBoolProcess n x₂ = PMF.pure x₂ := by
  rw [effectiveChannel₂_def]
  have hmarg : ∀ x₁ : Fin n → Bool,
      marginalChannel₂ orthogonalBoolIC n x₁ x₂ = PMF.pure x₂ := by
    intro x₁
    rw [marginalChannel₂_def, orthogonalBoolIC_def]
    exact pmf_map_pure _ _
  simp_rw [hmarg]
  exact PMF.bind_const _ _

private lemma spectralInfMutualInfo₁_orthogonalBoolIC_unif :
    spectralInfMutualInfo₁ orthogonalBoolIC unifBoolProcess unifBoolProcess = Real.log 2 := by
  rw [spectralInfMutualInfo₁_def]
  refine le_antisymm ?_ ?_
  · have h := spectralInfMutualInfo_le_log_card_left (X := Bool) (Y := Bool)
      (effectiveChannel₁ orthogonalBoolIC unifBoolProcess) unifBoolProcess
    exact h.trans_eq (by rw [Fintype.card_bool]; norm_num)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hsub : Real.log 2 - ε ≤
        spectralInfMutualInfo (effectiveChannel₁ orthogonalBoolIC unifBoolProcess)
          unifBoolProcess := by
      refine le_spectralInfMutualInfo_of_tendsto (X := Bool) (Y := Bool) ?_
      refine tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ ?_
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      have hout : channelOutputPMF (unifBoolProcess n)
          (effectiveChannel₁ orthogonalBoolIC unifBoolProcess n) = unifBoolProcess n := by
        rw [channelOutputPMF_def,
          show effectiveChannel₁ orthogonalBoolIC unifBoolProcess n = PMF.pure from
            funext (effectiveChannel₁_orthogonalBoolIC_unif n),
          PMF.bind_pure]
      by_cases hz : z.1 = z.2
      · have hdens : generalInfoDensity (effectiveChannel₁ orthogonalBoolIC unifBoolProcess)
            unifBoolProcess n z = Real.log 2 := by
          rw [generalInfoDensity_def, effectiveChannel₁_orthogonalBoolIC_unif, hout, hz,
            PMF.pure_apply_self]
          dsimp [unifBoolProcess]
          rw [unifBoolVecPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_pow,
            ENNReal.toReal_ofNat, div_inv_eq_mul, one_mul, Real.log_pow]
          have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
          field_simp [hn_pos.ne']
        simp [hdens, not_lt.mpr (sub_le_self _ hε.le)]
      · have hjoint : (channelJointPMF (unifBoolProcess n)
            (effectiveChannel₁ orthogonalBoolIC unifBoolProcess n) z).toReal = 0 := by
          rw [channelJointPMF_apply_prod, effectiveChannel₁_orthogonalBoolIC_unif,
            PMF.pure_apply_of_ne _ _ (Ne.symm hz), mul_zero, ENNReal.toReal_zero]
        simp [hjoint]
    linarith

private lemma spectralInfMutualInfo₂_orthogonalBoolIC_unif :
    spectralInfMutualInfo₂ orthogonalBoolIC unifBoolProcess unifBoolProcess = Real.log 2 := by
  rw [spectralInfMutualInfo₂_def]
  refine le_antisymm ?_ ?_
  · have h := spectralInfMutualInfo_le_log_card_left (X := Bool) (Y := Bool)
      (effectiveChannel₂ orthogonalBoolIC unifBoolProcess) unifBoolProcess
    exact h.trans_eq (by rw [Fintype.card_bool]; norm_num)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hsub : Real.log 2 - ε ≤
        spectralInfMutualInfo (effectiveChannel₂ orthogonalBoolIC unifBoolProcess)
          unifBoolProcess := by
      refine le_spectralInfMutualInfo_of_tendsto (X := Bool) (Y := Bool) ?_
      refine tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ ?_
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      have hout : channelOutputPMF (unifBoolProcess n)
          (effectiveChannel₂ orthogonalBoolIC unifBoolProcess n) = unifBoolProcess n := by
        rw [channelOutputPMF_def,
          show effectiveChannel₂ orthogonalBoolIC unifBoolProcess n = PMF.pure from
            funext (effectiveChannel₂_orthogonalBoolIC_unif n),
          PMF.bind_pure]
      by_cases hz : z.1 = z.2
      · have hdens : generalInfoDensity (effectiveChannel₂ orthogonalBoolIC unifBoolProcess)
            unifBoolProcess n z = Real.log 2 := by
          rw [generalInfoDensity_def, effectiveChannel₂_orthogonalBoolIC_unif, hout, hz,
            PMF.pure_apply_self]
          dsimp [unifBoolProcess]
          rw [unifBoolVecPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_pow,
            ENNReal.toReal_ofNat, div_inv_eq_mul, one_mul, Real.log_pow]
          have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
          field_simp [hn_pos.ne']
        simp [hdens, not_lt.mpr (sub_le_self _ hε.le)]
      · have hjoint : (channelJointPMF (unifBoolProcess n)
            (effectiveChannel₂ orthogonalBoolIC unifBoolProcess n) z).toReal = 0 := by
          rw [channelJointPMF_apply_prod, effectiveChannel₂_orthogonalBoolIC_unif,
            PMF.pure_apply_of_ne _ _ (Ne.symm hz), mul_zero, ENNReal.toReal_zero]
        simp [hjoint]
    linarith

/-- **Non-vacuity and exact capacity evaluation**: the noiseless orthogonal binary
interference channel has capacity region $\mathcal{C}(\mathbf{W}) = [0, \log 2] \times [0, \log 2]$,
attained at the corner point $(\log 2, \log 2)$ by i.i.d. uniform binary inputs. -/
theorem capacityRegion_orthogonalBoolIC :
    capacityRegion orthogonalBoolIC = Set.Icc 0 (Real.log 2) ×ˢ Set.Icc 0 (Real.log 2) := by
  refine Subset.antisymm ?_ ?_
  · intro R hR
    obtain ⟨P₁₂, _, hRP⟩ := exists_inputProcess_of_mem_capacityRegion orthogonalBoolIC hR
    rw [mem_achievableRect_iff] at hRP
    have hI1 : spectralInfMutualInfo₁ orthogonalBoolIC
        (jointProcessMarginal₁ P₁₂) (jointProcessMarginal₂ P₁₂) ≤ Real.log 2 := by
      rw [spectralInfMutualInfo₁_def]
      exact (spectralInfMutualInfo_le_log_card_left (X := Bool) (Y := Bool)
        (effectiveChannel₁ orthogonalBoolIC (jointProcessMarginal₂ P₁₂))
        (jointProcessMarginal₁ P₁₂)).trans_eq (by rw [Fintype.card_bool]; norm_num)
    have hI2 : spectralInfMutualInfo₂ orthogonalBoolIC
        (jointProcessMarginal₁ P₁₂) (jointProcessMarginal₂ P₁₂) ≤ Real.log 2 := by
      rw [spectralInfMutualInfo₂_def]
      exact (spectralInfMutualInfo_le_log_card_left (X := Bool) (Y := Bool)
        (effectiveChannel₂ orthogonalBoolIC (jointProcessMarginal₁ P₁₂))
        (jointProcessMarginal₂ P₁₂)).trans_eq (by rw [Fintype.card_bool]; norm_num)
    exact ⟨⟨hRP.1.1, hRP.1.2.trans hI1⟩, ⟨hRP.2.1, hRP.2.2.trans hI2⟩⟩
  · intro R hR
    have hrect : R ∈ achievableRect orthogonalBoolIC unifBoolProcess unifBoolProcess := by
      rw [mem_achievableRect_iff, spectralInfMutualInfo₁_orthogonalBoolIC_unif,
        spectralInfMutualInfo₂_orthogonalBoolIC_unif]
      exact ⟨⟨hR.1.1, hR.1.2⟩, ⟨hR.2.1, hR.2.2⟩⟩
    exact achievableRect_subset_capacityRegion orthogonalBoolIC
      unifBoolProcess unifBoolProcess hrect

end NonVacuityOrthogonalBoolIC

end Papers.arxiv_1310_1536
