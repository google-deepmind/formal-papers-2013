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

public import Papers.arxiv_1310_1536.Defs

import PaperLib.InformationTheory.Entropy.Shannon
import PaperLib.InformationTheory.Entropy.SourceCoding
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Feinstein Random-Coding and Verdú–Han Converse Bounds for General Interference Channels

Formalizes Section III.A Lemmas 1 and 2 of Xiao Ma, Lei Lin, Chulong Liang, Xiujie Huang, and
Baoming Bai, *"An Information-Spectrum Approach to the Capacity Region of the Interference
Channel"* (`arXiv:1310.1536v1`):

- **Lemma 1** (`exists_code_err_add_le`, eq. (11)): for any independent input process pair
  $(\mathbf{X}_1, \mathbf{X}_2) \in S_I$, positive message sizes $M_n^{(1)}, M_n^{(2)} \ge 1$,
  blocklength $n \ge 1$, and $\gamma > 0$, random codebook generation and threshold typical-set
  decoding yield an $(n, M_n^{(1)}, M_n^{(2)}, \varepsilon_n^{(1)}, \varepsilon_n^{(2)})$ code
  satisfying
  $$\varepsilon_n^{(1)} + \varepsilon_n^{(2)} \le
    \Pr\{T_n^c(1)\} + \Pr\{T_n^c(2)\} + 2 e^{-n\gamma}.$$
- **Lemma 2** (`converse_error_lower_bound₁`, `converse_error_lower_bound₂`, eq. (13)): for any
  $(n, M_n^{(1)}, M_n^{(2)}, \varepsilon_n^{(1)}, \varepsilon_n^{(2)})$ code with
  $M_n^{(1)}, M_n^{(2)} \ge 1$, $n \ge 1$, and $\gamma > 0$, letting $X_1^n, X_2^n$ be the
  induced uniform codebook input distributions,
  $$\varepsilon_n^{(1)} \ge \Pr\Bigl\{i_n(X_1^n; Y_1^n) \le
    \frac{1}{n}\log M_n^{(1)} - \gamma\Bigr\} - e^{-n\gamma},$$
  and symmetrically for $\varepsilon_n^{(2)}$.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_1310_1536

section Lemma1DirectBound

/-- Typical threshold set $T_n(1)$ for Receiver 1 (Lemma 1): pairs $({\bf x}_1, {\bf y}_1)$ whose
normalized information density strictly exceeds $\frac{1}{n} \log M_n^{(1)} + \gamma$. -/
def thresholdTypicalSet₁ {X₁ X₂ Y₁ Y₂ : Type*}
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂)
    (X₁_proc : InputProcess X₁) (X₂_proc : InputProcess X₂)
    (n M₁ : ℕ) (γ : ℝ) : Set ((Fin n → X₁) × (Fin n → Y₁)) :=
  {z | Real.log (M₁ : ℝ) / (n : ℝ) + γ <
    generalInfoDensity (effectiveChannel₁ W X₂_proc) X₁_proc n z}

/-- Definitional unfolding of `thresholdTypicalSet₁`. -/
lemma thresholdTypicalSet₁_def {X₁ X₂ Y₁ Y₂ : Type*}
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂)
    (X₁_proc : InputProcess X₁) (X₂_proc : InputProcess X₂)
    (n M₁ : ℕ) (γ : ℝ) :
    thresholdTypicalSet₁ W X₁_proc X₂_proc n M₁ γ =
      {z | Real.log (M₁ : ℝ) / (n : ℝ) + γ <
        generalInfoDensity (effectiveChannel₁ W X₂_proc) X₁_proc n z} := by rfl

/-- Typical threshold set $T_n(2)$ for Receiver 2 (Lemma 1): pairs $({\bf x}_2, {\bf y}_2)$ whose
normalized information density strictly exceeds $\frac{1}{n} \log M_n^{(2)} + \gamma$. -/
def thresholdTypicalSet₂ {X₁ X₂ Y₁ Y₂ : Type*}
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂)
    (X₁_proc : InputProcess X₁) (X₂_proc : InputProcess X₂)
    (n M₂ : ℕ) (γ : ℝ) : Set ((Fin n → X₂) × (Fin n → Y₂)) :=
  {z | Real.log (M₂ : ℝ) / (n : ℝ) + γ <
    generalInfoDensity (effectiveChannel₂ W X₁_proc) X₂_proc n z}

/-- Definitional unfolding of `thresholdTypicalSet₂`. -/
lemma thresholdTypicalSet₂_def {X₁ X₂ Y₁ Y₂ : Type*}
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂)
    (X₁_proc : InputProcess X₁) (X₂_proc : InputProcess X₂)
    (n M₂ : ℕ) (γ : ℝ) :
    thresholdTypicalSet₂ W X₁_proc X₂_proc n M₂ γ =
      {z | Real.log (M₂ : ℝ) / (n : ℝ) + γ <
        generalInfoDensity (effectiveChannel₂ W X₁_proc) X₂_proc n z} := by rfl

/-- Complement probability $\Pr\{T_n^c(1)\}$ under $(X_1^n, Y_1^n)$ (Lemma 1). -/
def probThresholdTypicalCompl₁ {X₁ X₂ Y₁ Y₂ : Type*} [Fintype X₁] [Fintype Y₁]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂)
    (X₁_proc : InputProcess X₁) (X₂_proc : InputProcess X₂)
    (n M₁ : ℕ) (γ : ℝ) : ℝ :=
  ∑ z : (Fin n → X₁) × (Fin n → Y₁),
    if generalInfoDensity (effectiveChannel₁ W X₂_proc) X₁_proc n z ≤
        Real.log (M₁ : ℝ) / (n : ℝ) + γ
    then (channelJointPMF (X₁_proc n) (effectiveChannel₁ W X₂_proc n) z).toReal
    else 0

/-- Definitional unfolding of `probThresholdTypicalCompl₁`. -/
lemma probThresholdTypicalCompl₁_def {X₁ X₂ Y₁ Y₂ : Type*} [Fintype X₁] [Fintype Y₁]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂)
    (X₁_proc : InputProcess X₁) (X₂_proc : InputProcess X₂)
    (n M₁ : ℕ) (γ : ℝ) :
    probThresholdTypicalCompl₁ W X₁_proc X₂_proc n M₁ γ =
      ∑ z : (Fin n → X₁) × (Fin n → Y₁),
        if generalInfoDensity (effectiveChannel₁ W X₂_proc) X₁_proc n z ≤
            Real.log (M₁ : ℝ) / (n : ℝ) + γ
        then (channelJointPMF (X₁_proc n) (effectiveChannel₁ W X₂_proc n) z).toReal
        else 0 := by rfl

/-- Complement probability $\Pr\{T_n^c(2)\}$ under $(X_2^n, Y_2^n)$ (Lemma 1). -/
def probThresholdTypicalCompl₂ {X₁ X₂ Y₁ Y₂ : Type*} [Fintype X₂] [Fintype Y₂]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂)
    (X₁_proc : InputProcess X₁) (X₂_proc : InputProcess X₂)
    (n M₂ : ℕ) (γ : ℝ) : ℝ :=
  ∑ z : (Fin n → X₂) × (Fin n → Y₂),
    if generalInfoDensity (effectiveChannel₂ W X₁_proc) X₂_proc n z ≤
        Real.log (M₂ : ℝ) / (n : ℝ) + γ
    then (channelJointPMF (X₂_proc n) (effectiveChannel₂ W X₁_proc n) z).toReal
    else 0

/-- Definitional unfolding of `probThresholdTypicalCompl₂`. -/
lemma probThresholdTypicalCompl₂_def {X₁ X₂ Y₁ Y₂ : Type*} [Fintype X₂] [Fintype Y₂]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂)
    (X₁_proc : InputProcess X₁) (X₂_proc : InputProcess X₂)
    (n M₂ : ℕ) (γ : ℝ) :
    probThresholdTypicalCompl₂ W X₁_proc X₂_proc n M₂ γ =
      ∑ z : (Fin n → X₂) × (Fin n → Y₂),
        if generalInfoDensity (effectiveChannel₂ W X₁_proc) X₂_proc n z ≤
            Real.log (M₂ : ℝ) / (n : ℝ) + γ
        then (channelJointPMF (X₂_proc n) (effectiveChannel₂ W X₁_proc n) z).toReal
        else 0 := by rfl

private def uniqueThresholdDecSet {X Y : Type*} {M : ℕ} (hM : 0 < M)
    (T : Set (X × Y)) (enc : Fin M → X) (i : Fin M) : Set Y :=
  if i = ⟨0, hM⟩ then
    {y | ((enc ⟨0, hM⟩, y) ∈ T ∧ ∀ k : Fin M, k ≠ ⟨0, hM⟩ → (enc k, y) ∉ T) ∨
      ¬ ∃ i' : Fin M, (enc i', y) ∈ T ∧ ∀ k : Fin M, k ≠ i' → (enc k, y) ∉ T}
  else
    {y | (enc i, y) ∈ T ∧ ∀ k : Fin M, k ≠ i → (enc k, y) ∉ T}

private lemma pairwiseDisjoint_uniqueThresholdDecSet {X Y : Type*} {M : ℕ} (hM : 0 < M)
    (T : Set (X × Y)) (enc : Fin M → X) :
    (Set.univ : Set (Fin M)).PairwiseDisjoint (uniqueThresholdDecSet hM T enc) := by
  intro i₁ _ i₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro y hy₁ hy₂
  have huniq : ∀ {a b : Fin M}, a ≠ b →
      ((enc a, y) ∈ T ∧ ∀ k : Fin M, k ≠ a → (enc k, y) ∉ T) →
      ((enc b, y) ∈ T ∧ ∀ k : Fin M, k ≠ b → (enc k, y) ∉ T) → False :=
    fun hab ha hb ↦ ha.2 _ hab.symm hb.1
  by_cases h1 : i₁ = ⟨0, hM⟩
  · have h2 : i₂ ≠ ⟨0, hM⟩ := fun h ↦ hne (h1.trans h.symm)
    simp only [uniqueThresholdDecSet, h1, ↓reduceIte, h2, Set.mem_ofPred_eq] at hy₁ hy₂
    rcases hy₁ with hgood | hnone
    · exact huniq (h1 ▸ hne) (h1 ▸ hgood) hy₂
    · exact hnone ⟨i₂, hy₂⟩
  · simp only [uniqueThresholdDecSet, h1, ↓reduceIte, Set.mem_ofPred_eq] at hy₁
    by_cases h2 : i₂ = ⟨0, hM⟩
    · simp only [uniqueThresholdDecSet, h2, ↓reduceIte, Set.mem_ofPred_eq] at hy₂
      rcases hy₂ with hgood | hnone
      · exact huniq (h2 ▸ hne) hy₁ (h2 ▸ hgood)
      · exact hnone ⟨i₁, hy₁⟩
    · simp only [uniqueThresholdDecSet, h2, ↓reduceIte, Set.mem_ofPred_eq] at hy₂
      exact huniq hne hy₁ hy₂

private lemma iUnion_uniqueThresholdDecSet {X Y : Type*} {M : ℕ} (hM : 0 < M)
    (T : Set (X × Y)) (enc : Fin M → X) :
    (⋃ i : Fin M, uniqueThresholdDecSet hM T enc i) = Set.univ := by
  classical
  ext y
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  by_cases hex : ∃ i' : Fin M, (enc i', y) ∈ T ∧ ∀ k : Fin M, k ≠ i' → (enc k, y) ∉ T
  · obtain ⟨i', hi'⟩ := hex
    refine ⟨i', ?_⟩
    by_cases h0 : i' = ⟨0, hM⟩
    · subst h0
      simp only [uniqueThresholdDecSet, ↓reduceIte, Set.mem_ofPred_eq]
      exact Or.inl hi'
    · simp only [uniqueThresholdDecSet, h0, ↓reduceIte, Set.mem_ofPred_eq]
      exact hi'
  · refine ⟨⟨0, hM⟩, ?_⟩
    simp only [uniqueThresholdDecSet, ↓reduceIte, Set.mem_ofPred_eq]
    exact Or.inr hex

private lemma not_mem_uniqueThresholdDecSet_imp {X Y : Type*} {M : ℕ} (hM : 0 < M)
    {T : Set (X × Y)} {enc : Fin M → X} {i : Fin M} {y : Y}
    (hy : y ∉ uniqueThresholdDecSet hM T enc i) :
    (enc i, y) ∉ T ∨ ∃ k : Fin M, k ≠ i ∧ (enc k, y) ∈ T := by
  classical
  by_cases hi0 : i = ⟨0, hM⟩
  · subst hi0
    simp only [uniqueThresholdDecSet, ↓reduceIte, Set.mem_ofPred_eq, not_or, not_and_or,
      not_forall, Classical.not_not] at hy
    rcases hy.1 with hnot | ⟨k, hk_ne, hk_in⟩
    · exact Or.inl hnot
    · exact Or.inr ⟨k, hk_ne, hk_in⟩
  · simp only [uniqueThresholdDecSet, hi0, ↓reduceIte, Set.mem_ofPred_eq, not_and_or,
      not_forall, Classical.not_not] at hy
    rcases hy with hnot | ⟨k, hk_ne, hk_in⟩
    · exact Or.inl hnot
    · exact Or.inr ⟨k, hk_ne, hk_in⟩

private lemma pi_pmf_split_single {I α : Type*} [Fintype I] [DecidableEq I]
    [Fintype α] [DecidableEq α] (p : PMF α)
    (i : I) (x : α) (f : ({m : I // m ≠ i} → α) → ℝ) :
    (∑ c : I → α, if c i = x then
      (PMF.pi (fun _ : I ↦ p) c).toReal * f (fun m ↦ c m.1) else 0) =
      (p x).toReal * ∑ c' : {m : I // m ≠ i} → α,
        (PMF.pi (fun _ : {m : I // m ≠ i} ↦ p) c').toReal * f c' := by
  classical
  let eqv := (Equiv.piSplitAt i (fun _ : I ↦ α)).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single x]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    have hi_eq : eqv (x, c') i = x := by simp [eqv]
    have hrest_eq : (fun m : {m : I // m ≠ i} ↦ eqv (x, c') m.1) = c' := by
      ext m; simp [eqv, m.2]
    have hpmf : (PMF.pi (fun _ : I ↦ p) (eqv (x, c'))).toReal =
        (p x).toReal * (PMF.pi (fun _ : {m : I // m ≠ i} ↦ p) c').toReal := by
      rw [PMF.pi_apply, PMF.pi_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        hi_eq, ENNReal.toReal_mul]
      congr 1
      rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
      let esub : ↥(Finset.univ.erase i) ≃ {m : I // m ≠ i} :=
        { toFun := fun m ↦ ⟨m.1, (Finset.mem_erase.mp m.2).1⟩
          invFun := fun m ↦ ⟨m.1, Finset.mem_erase.mpr ⟨m.2, Finset.mem_univ _⟩⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [← esub.symm.prod_comp]
      have hc : (∏ m : {m : I // m ≠ i}, p (eqv (x, c') (esub.symm m).1)) =
          ∏ m : {m : I // m ≠ i}, p (c' m) := by
        refine Finset.prod_congr rfl fun m _ ↦ ?_
        have hm : eqv (x, c') m.1 = c' m := by simp [eqv, m.2]
        change p (eqv (x, c') m.1) = p (c' m)
        rw [hm]
      rw [hc]
    rw [hi_eq, ite_eq_left rfl, hrest_eq, hpmf]
    ring
  · intro x' _ hx'
    refine Finset.sum_eq_zero fun c' _ ↦ ?_
    have hi_eq : eqv (x', c') i = x' := by simp [eqv]
    rw [hi_eq, ite_eq_right hx']
  · intro hx; exact False.elim (hx (Finset.mem_univ x))

private lemma pi_pmf_marginal_single {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ} (p : PMF α)
    (i : Fin M) (x : α) :
    (∑ c : Fin M → α, if c i = x then (PMF.pi (fun _ : Fin M ↦ p) c).toReal else 0) =
      (p x).toReal := by
  have h := pi_pmf_split_single p i x (fun _ ↦ 1)
  simp only [mul_one] at h
  rw [h, PMF.sum_toReal_eq_one (PMF.pi fun _ : {m : Fin M // m ≠ i} ↦ p), mul_one]

private lemma pi_pmf_marginal_pair {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ} (p : PMF α)
    {i k : Fin M} (hik : k ≠ i) (x₁ x₂ : α) :
    (∑ c : Fin M → α, if c i = x₁ ∧ c k = x₂ then
      (PMF.pi (fun _ : Fin M ↦ p) c).toReal else 0) =
      (p x₁).toReal * (p x₂).toReal := by
  have hrew : (∑ c : Fin M → α, if c i = x₁ ∧ c k = x₂ then
      (PMF.pi (fun _ : Fin M ↦ p) c).toReal else 0) =
      ∑ c : Fin M → α, if c i = x₁ then
        (PMF.pi (fun _ : Fin M ↦ p) c).toReal *
          (if (fun m : {m : Fin M // m ≠ i} ↦ c m.1) ⟨k, hik⟩ = x₂ then 1 else 0)
      else 0 := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases h1 : c i = x₁ <;> by_cases h2 : c k = x₂ <;> simp [h1, h2]
  rw [hrew, pi_pmf_split_single p i x₁ (fun c' ↦ if c' ⟨k, hik⟩ = x₂ then 1 else 0)]
  congr 1
  have h2 := pi_pmf_split_single (I := {m : Fin M // m ≠ i}) p ⟨k, hik⟩ x₂ (fun _ ↦ 1)
  simp only [mul_one] at h2
  rw [show (∑ c' : {m : Fin M // m ≠ i} → α,
      (PMF.pi (fun _ : {m : Fin M // m ≠ i} ↦ p) c').toReal *
        if c' ⟨k, hik⟩ = x₂ then 1 else 0) =
      ∑ c' : {m : Fin M // m ≠ i} → α,
        if c' ⟨k, hik⟩ = x₂ then (PMF.pi (fun _ : {m : Fin M // m ≠ i} ↦ p) c').toReal else 0 by
      refine Finset.sum_congr rfl fun c' _ ↦ ?_; split_ifs <;> ring,
    h2, PMF.sum_toReal_eq_one (PMF.pi fun _ : {u : {m : Fin M // m ≠ i} // u ≠ ⟨k, hik⟩} ↦ p),
    mul_one]

private lemma random_code_user_avg_le {U V Y : Type*} [Fintype U] [Fintype V] [Fintype Y]
    {M₁ M₂ n : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hn : 1 ≤ n)
    (p₁ : PMF U) (p₂ : PMF V) (K : U → V → PMF Y) {γ : ℝ} (hγ : 0 < γ) :
    let K_eff : DiscreteChannel U Y := fun u ↦ p₂.bind fun v ↦ K u v
    let τ : ℝ := Real.log (M₁ : ℝ) / (n : ℝ) + γ
    let T : Set (U × Y) := {z | τ < (1 / (n : ℝ)) *
      Real.log ((K_eff z.1 z.2).toReal / (channelOutputPMF p₁ K_eff z.2).toReal)}
    (∑ c₁ : Fin M₁ → U, ∑ c₂ : Fin M₂ → V,
      (PMF.pi (fun _ : Fin M₁ ↦ p₁) c₁).toReal *
      (PMF.pi (fun _ : Fin M₂ ↦ p₂) c₂).toReal *
      ((1 / ((M₁ : ℝ) * (M₂ : ℝ))) * ∑ i : Fin M₁, ∑ j : Fin M₂,
        ∑ y : Y, (uniqueThresholdDecSet hM₁ T c₁ i)ᶜ.indicator
          (fun y ↦ (K (c₁ i) (c₂ j) y).toReal) y)) ≤
    (∑ z : U × Y, if (1 / (n : ℝ)) *
        Real.log ((K_eff z.1 z.2).toReal / (channelOutputPMF p₁ K_eff z.2).toReal) ≤ τ
      then (channelJointPMF p₁ K_eff z).toReal else 0) +
      Real.exp (-(n : ℝ) * γ) := by
  classical
  intro K_eff τ T
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hM₁_pos : (0 : ℝ) < M₁ := by exact_mod_cast hM₁
  have hτ_pos : 0 < τ := by
    dsimp [τ]
    have hlog_nonneg : 0 ≤ Real.log (M₁ : ℝ) := Real.log_nonneg (by exact_mod_cast hM₁)
    have hdiv_nonneg : 0 ≤ Real.log (M₁ : ℝ) / (n : ℝ) := div_nonneg hlog_nonneg hn_pos.le
    linarith
  have hkeff_apply : ∀ u y, (K_eff u y).toReal =
      ∑ v : V, (p₂ v).toReal * (K u v y).toReal := fun u y ↦ by
    dsimp [K_eff]
    rw [tsum_fintype, ENNReal.toReal_sum fun v _ ↦
      ENNReal.mul_ne_top (p₂.apply_ne_top v) ((K u v).apply_ne_top y)]
    refine Finset.sum_congr rfl fun v _ ↦ ENNReal.toReal_mul
  have hpoint : ∀ (c₁ : Fin M₁ → U) (i : Fin M₁) (y : Y),
      (uniqueThresholdDecSet hM₁ T c₁ i)ᶜ.indicator (fun _ ↦ (1 : ℝ)) y ≤
        (if (c₁ i, y) ∉ T then (1 : ℝ) else 0) +
          ∑ k ∈ Finset.univ.erase i, if (c₁ k, y) ∈ T then (1 : ℝ) else 0 := by
    intro c₁ i y
    by_cases hy : y ∉ uniqueThresholdDecSet hM₁ T c₁ i
    · rw [Set.indicator_of_mem hy]
      rcases not_mem_uniqueThresholdDecSet_imp hM₁ hy with hnot | ⟨k, hk_ne, hk_in⟩
      · have hnonneg : (0 : ℝ) ≤ ∑ k ∈ Finset.univ.erase i, if (c₁ k, y) ∈ T then 1 else 0 :=
          Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> linarith
        rw [ite_eq_left hnot]
        linarith
      · have hle1 : (1 : ℝ) ≤ ∑ k' ∈ Finset.univ.erase i, if (c₁ k', y) ∈ T then 1 else 0 := by
          have hmem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hk_ne, Finset.mem_univ k⟩
          have hsingle := Finset.single_le_sum
            (f := fun k' ↦ if (c₁ k', y) ∈ T then (1 : ℝ) else 0)
            (fun _ _ ↦ by split_ifs <;> linarith) hmem
          simpa [hk_in] using hsingle
        have h0 : (0 : ℝ) ≤ if (c₁ i, y) ∉ T then 1 else 0 := by split_ifs <;> linarith
        linarith
    · rw [Set.indicator_of_notMem hy]
      positivity
  have havg_c₂ : ∀ (c₁ : Fin M₁ → U) (i : Fin M₁) (j : Fin M₂) (y : Y),
      (∑ c₂ : Fin M₂ → V, (PMF.pi (fun _ : Fin M₂ ↦ p₂) c₂).toReal *
        (K (c₁ i) (c₂ j) y).toReal) = (K_eff (c₁ i) y).toReal := by
    intro c₁ i j y
    rw [hkeff_apply]
    have hpart : (∑ c₂ : Fin M₂ → V, (PMF.pi (fun _ : Fin M₂ ↦ p₂) c₂).toReal *
        (K (c₁ i) (c₂ j) y).toReal) =
        ∑ v : V, (∑ c₂ : Fin M₂ → V, if c₂ j = v then
          (PMF.pi (fun _ : Fin M₂ ↦ p₂) c₂).toReal else 0) * (K (c₁ i) v y).toReal := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
      rw [Finset.sum_eq_single (c₂ j)]
      · simp
      · intro v _ hv; simp [hv.symm]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hpart]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [pi_pmf_marginal_single p₂ j v]
  have hfirst_step :
      (∑ c₁ : Fin M₁ → U, ∑ c₂ : Fin M₂ → V,
        (PMF.pi (fun _ : Fin M₁ ↦ p₁) c₁).toReal *
        (PMF.pi (fun _ : Fin M₂ ↦ p₂) c₂).toReal *
        ((1 / ((M₁ : ℝ) * (M₂ : ℝ))) * ∑ i : Fin M₁, ∑ j : Fin M₂,
          ∑ y : Y, (uniqueThresholdDecSet hM₁ T c₁ i)ᶜ.indicator
            (fun y ↦ (K (c₁ i) (c₂ j) y).toReal) y)) =
      (1 / (M₁ : ℝ)) * ∑ i : Fin M₁, ∑ y : Y, ∑ c₁ : Fin M₁ → U,
        (PMF.pi (fun _ : Fin M₁ ↦ p₁) c₁).toReal *
          ((uniqueThresholdDecSet hM₁ T c₁ i)ᶜ.indicator (fun _ ↦ (1 : ℝ)) y *
            (K_eff (c₁ i) y).toReal) := by
    calc
      _ = (1 / ((M₁ : ℝ) * (M₂ : ℝ))) * ∑ i : Fin M₁, ∑ j : Fin M₂, ∑ y : Y,
            ∑ c₁ : Fin M₁ → U, (PMF.pi (fun _ : Fin M₁ ↦ p₁) c₁).toReal *
              (uniqueThresholdDecSet hM₁ T c₁ i)ᶜ.indicator (fun _ ↦ (1 : ℝ)) y *
              ∑ c₂ : Fin M₂ → V, (PMF.pi (fun _ : Fin M₂ ↦ p₂) c₂).toReal *
                (K (c₁ i) (c₂ j) y).toReal := by
            simp_rw [Finset.mul_sum]
            have hswap_i : ∀ (f : (Fin M₁ → U) → (Fin M₂ → V) → Fin M₁ → ℝ),
                (∑ c₁ : Fin M₁ → U, ∑ c₂ : Fin M₂ → V, ∑ i : Fin M₁, f c₁ c₂ i) =
                ∑ i : Fin M₁, ∑ c₁ : Fin M₁ → U, ∑ c₂ : Fin M₂ → V, f c₁ c₂ i := by
              intro f
              calc (∑ c₁, ∑ c₂, ∑ i, f c₁ c₂ i)
                  = ∑ c₁, ∑ i, ∑ c₂, f c₁ c₂ i :=
                      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
                _ = _ := Finset.sum_comm
            have hswap_j : ∀ (f : (Fin M₁ → U) → (Fin M₂ → V) → Fin M₂ → ℝ),
                (∑ c₁ : Fin M₁ → U, ∑ c₂ : Fin M₂ → V, ∑ j : Fin M₂, f c₁ c₂ j) =
                ∑ j : Fin M₂, ∑ c₁ : Fin M₁ → U, ∑ c₂ : Fin M₂ → V, f c₁ c₂ j := by
              intro f
              calc (∑ c₁, ∑ c₂, ∑ j, f c₁ c₂ j)
                  = ∑ c₁, ∑ j, ∑ c₂, f c₁ c₂ j :=
                      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
                _ = _ := Finset.sum_comm
            have hswap_y : ∀ (f : (Fin M₁ → U) → (Fin M₂ → V) → Y → ℝ),
                (∑ c₁ : Fin M₁ → U, ∑ c₂ : Fin M₂ → V, ∑ y : Y, f c₁ c₂ y) =
                ∑ y : Y, ∑ c₁ : Fin M₁ → U, ∑ c₂ : Fin M₂ → V, f c₁ c₂ y := by
              intro f
              calc (∑ c₁, ∑ c₂, ∑ y, f c₁ c₂ y)
                  = ∑ c₁, ∑ y, ∑ c₂, f c₁ c₂ y :=
                      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
                _ = _ := Finset.sum_comm
            rw [hswap_i]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hswap_j]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hswap_y]
            refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun c₁ _ ↦
              Finset.sum_congr rfl fun c₂ _ ↦ ?_
            by_cases hy : y ∈ (uniqueThresholdDecSet hM₁ T c₁ i)ᶜ <;> simp [hy]; ring
      _ = (1 / ((M₁ : ℝ) * (M₂ : ℝ))) * ∑ i : Fin M₁, ∑ _j : Fin M₂, ∑ y : Y,
            ∑ c₁ : Fin M₁ → U, (PMF.pi (fun _ : Fin M₁ ↦ p₁) c₁).toReal *
              ((uniqueThresholdDecSet hM₁ T c₁ i)ᶜ.indicator (fun _ ↦ (1 : ℝ)) y *
                (K_eff (c₁ i) y).toReal) := by
            simp_rw [havg_c₂]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
              Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun c₁ _ ↦ by ring
      _ = _ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [← Finset.mul_sum]
            have hM₂_ne : (M₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM₂.ne'
            field_simp [hM₂_ne]
  rw [hfirst_step]
  have hterm_i : ∀ i : Fin M₁,
      (∑ y : Y, ∑ c₁ : Fin M₁ → U,
        (PMF.pi (fun _ : Fin M₁ ↦ p₁) c₁).toReal *
          ((uniqueThresholdDecSet hM₁ T c₁ i)ᶜ.indicator (fun _ ↦ (1 : ℝ)) y *
            (K_eff (c₁ i) y).toReal)) ≤
      (∑ z : U × Y, if (1 / (n : ℝ)) *
          Real.log ((K_eff z.1 z.2).toReal / (channelOutputPMF p₁ K_eff z.2).toReal) ≤ τ
        then (channelJointPMF p₁ K_eff z).toReal else 0) +
        Real.exp (-(n : ℝ) * γ) := by
    intro i
    have hrhs_swap : (∑ k ∈ Finset.univ.erase i, ∑ y : Y, ∑ c₁ : Fin M₁ → U,
        (PMF.pi (fun _ : Fin M₁ ↦ p₁) c₁).toReal *
          (if (c₁ k, y) ∈ T then (K_eff (c₁ i) y).toReal else 0)) =
        ∑ y : Y, ∑ c₁ : Fin M₁ → U, ∑ k ∈ Finset.univ.erase i,
          (PMF.pi (fun _ : Fin M₁ ↦ p₁) c₁).toReal *
            (if (c₁ k, y) ∈ T then (K_eff (c₁ i) y).toReal else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm
    have hub : (∑ y : Y, ∑ c₁ : Fin M₁ → U,
        (PMF.pi (fun _ : Fin M₁ ↦ p₁) c₁).toReal *
          ((uniqueThresholdDecSet hM₁ T c₁ i)ᶜ.indicator (fun _ ↦ (1 : ℝ)) y *
            (K_eff (c₁ i) y).toReal)) ≤
        (∑ y : Y, ∑ c₁ : Fin M₁ → U,
          (PMF.pi (fun _ : Fin M₁ ↦ p₁) c₁).toReal *
            (if (c₁ i, y) ∉ T then (K_eff (c₁ i) y).toReal else 0)) +
        ∑ k ∈ Finset.univ.erase i, ∑ y : Y, ∑ c₁ : Fin M₁ → U,
          (PMF.pi (fun _ : Fin M₁ ↦ p₁) c₁).toReal *
            (if (c₁ k, y) ∈ T then (K_eff (c₁ i) y).toReal else 0) := by
      rw [hrhs_swap, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun c₁ _ ↦ ?_
      have hp_le := mul_le_mul_of_nonneg_right (hpoint c₁ i y)
        (mul_nonneg (ENNReal.toReal_nonneg (a := PMF.pi (fun _ : Fin M₁ ↦ p₁) c₁))
          (ENNReal.toReal_nonneg (a := K_eff (c₁ i) y)))
      have rhs_eq : ((if (c₁ i, y) ∉ T then (1 : ℝ) else 0) +
          ∑ k ∈ Finset.univ.erase i, if (c₁ k, y) ∈ T then (1 : ℝ) else 0) *
          ((PMF.pi (fun _ : Fin M₁ ↦ p₁) c₁).toReal * (K_eff (c₁ i) y).toReal) =
          (PMF.pi (fun _ : Fin M₁ ↦ p₁) c₁).toReal *
            (if (c₁ i, y) ∉ T then (K_eff (c₁ i) y).toReal else 0) +
          ∑ k ∈ Finset.univ.erase i, (PMF.pi (fun _ : Fin M₁ ↦ p₁) c₁).toReal *
            (if (c₁ k, y) ∈ T then (K_eff (c₁ i) y).toReal else 0) := by
        rw [add_mul, Finset.sum_mul]
        congr 1
        · split_ifs <;> ring
        · refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> ring
      have lhs_eq : (uniqueThresholdDecSet hM₁ T c₁ i)ᶜ.indicator (fun _ ↦ (1 : ℝ)) y *
          ((PMF.pi (fun _ : Fin M₁ ↦ p₁) c₁).toReal * (K_eff (c₁ i) y).toReal) =
          (PMF.pi (fun _ : Fin M₁ ↦ p₁) c₁).toReal *
            ((uniqueThresholdDecSet hM₁ T c₁ i)ᶜ.indicator (fun _ ↦ (1 : ℝ)) y *
              (K_eff (c₁ i) y).toReal) := by ring
      linarith
    have hterm1 : (∑ y : Y, ∑ c₁ : Fin M₁ → U,
        (PMF.pi (fun _ : Fin M₁ ↦ p₁) c₁).toReal *
          (if (c₁ i, y) ∉ T then (K_eff (c₁ i) y).toReal else 0)) =
        ∑ z : U × Y, if (1 / (n : ℝ)) *
          Real.log ((K_eff z.1 z.2).toReal / (channelOutputPMF p₁ K_eff z.2).toReal) ≤ τ
        then (channelJointPMF p₁ K_eff z).toReal else 0 := by
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hpart : (∑ c₁ : Fin M₁ → U, (PMF.pi (fun _ : Fin M₁ ↦ p₁) c₁).toReal *
          (if (c₁ i, y) ∉ T then (K_eff (c₁ i) y).toReal else 0)) =
          ∑ u : U, (∑ c₁ : Fin M₁ → U, if c₁ i = u then
            (PMF.pi (fun _ : Fin M₁ ↦ p₁) c₁).toReal else 0) *
            (if (u, y) ∉ T then (K_eff u y).toReal else 0) := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
        rw [Finset.sum_eq_single (c₁ i)]
        · simp
        · intro u _ hu; simp [hu.symm]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hpart]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [pi_pmf_marginal_single p₁ i u, channelJointPMF_apply, ENNReal.toReal_mul]
      by_cases hT : (u, y) ∈ T
      · have hgt : τ < (1 / (n : ℝ)) *
            Real.log ((K_eff u y).toReal / (channelOutputPMF p₁ K_eff y).toReal) := hT
        simp [hT, not_le.mpr (by simpa using hgt)]
      · have hle : (1 / (n : ℝ)) *
            Real.log ((K_eff u y).toReal / (channelOutputPMF p₁ K_eff y).toReal) ≤ τ :=
          not_lt.mp hT
        have hle' : (n : ℝ)⁻¹ *
            Real.log ((K_eff u y).toReal / (channelOutputPMF p₁ K_eff y).toReal) ≤ τ := by
          simpa using hle
        simp [hT, hle']
    have hterm2_each : ∀ k ∈ Finset.univ.erase i,
        (∑ y : Y, ∑ c₁ : Fin M₁ → U,
          (PMF.pi (fun _ : Fin M₁ ↦ p₁) c₁).toReal *
            (if (c₁ k, y) ∈ T then (K_eff (c₁ i) y).toReal else 0)) ≤
        Real.exp (-(n : ℝ) * γ) / (M₁ : ℝ) := by
      intro k hk
      have hik : k ≠ i := (Finset.mem_erase.mp hk).1
      have hpair_sum : (∑ y : Y, ∑ c₁ : Fin M₁ → U,
          (PMF.pi (fun _ : Fin M₁ ↦ p₁) c₁).toReal *
            (if (c₁ k, y) ∈ T then (K_eff (c₁ i) y).toReal else 0)) =
          ∑ z : U × Y, if z ∈ T then
            (p₁ z.1).toReal * (channelOutputPMF p₁ K_eff z.2).toReal else 0 := by
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hpart2 : (∑ c₁ : Fin M₁ → U,
            (PMF.pi (fun _ : Fin M₁ ↦ p₁) c₁).toReal *
              (if (c₁ k, y) ∈ T then (K_eff (c₁ i) y).toReal else 0)) =
            ∑ u_k : U, ∑ u_i : U,
              (∑ c₁ : Fin M₁ → U, if c₁ i = u_i ∧ c₁ k = u_k then
                (PMF.pi (fun _ : Fin M₁ ↦ p₁) c₁).toReal else 0) *
              (if (u_k, y) ∈ T then (K_eff u_i y).toReal else 0) := by
          simp_rw [Finset.sum_mul]
          have hrhs_c1 : (∑ u_k : U, ∑ u_i : U, ∑ c₁ : Fin M₁ → U,
              (if c₁ i = u_i ∧ c₁ k = u_k then (PMF.pi (fun _ : Fin M₁ ↦ p₁) c₁).toReal else 0) *
                (if (u_k, y) ∈ T then (K_eff u_i y).toReal else 0)) =
              ∑ c₁ : Fin M₁ → U, ∑ u_k : U, ∑ u_i : U,
                (if c₁ i = u_i ∧ c₁ k = u_k then
                  (PMF.pi (fun _ : Fin M₁ ↦ p₁) c₁).toReal else 0) *
                  (if (u_k, y) ∈ T then (K_eff u_i y).toReal else 0) := by
            calc (∑ u_k : U, ∑ u_i : U, ∑ c₁ : Fin M₁ → U, _)
                = ∑ u_k : U, ∑ c₁ : Fin M₁ → U, ∑ u_i : U, _ :=
                    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
              _ = _ := Finset.sum_comm
          rw [hrhs_c1]
          refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
          rw [Finset.sum_eq_single (c₁ k)]
          · rw [Finset.sum_eq_single (c₁ i)]
            · simp
            · intro u_i _ hui; simp [hui.symm]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          · intro u_k _ huk
            refine Finset.sum_eq_zero fun u_i _ ↦ ?_
            simp [huk.symm]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        rw [hpart2]
        refine Finset.sum_congr rfl fun u_k _ ↦ ?_
        simp_rw [pi_pmf_marginal_pair p₁ hik _ u_k]
        by_cases hT : (u_k, y) ∈ T
        · simp only [hT, ↓reduceIte]
          calc (∑ u_i : U, ((p₁ u_i).toReal * (p₁ u_k).toReal) * (K_eff u_i y).toReal)
              = (p₁ u_k).toReal * ∑ u_i : U, (p₁ u_i).toReal * (K_eff u_i y).toReal := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
            _ = (p₁ u_k).toReal * (channelOutputPMF p₁ K_eff y).toReal := by
                  rw [toReal_channelOutputPMF_apply]
        · simp only [hT, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      rw [hpair_sum]
      have hcom : (∑ z : U × Y, if z ∈ T then
          (p₁ z.1).toReal * (channelOutputPMF p₁ K_eff z.2).toReal else 0) ≤
          Real.exp (-((n : ℝ) * τ)) := by
        refine (Finset.sum_le_sum fun z _ ↦ ?_).trans
          (changeOfMeasure_threshold_le p₁ K_eff ((n : ℝ) * τ))
        split_ifs with hz hthr hthr
        · exact le_rfl
        · by_cases hq0 : (channelOutputPMF p₁ K_eff z.2).toReal = 0
          · rw [hq0, mul_zero]
          · exfalso; apply hthr
            have hq_pos : 0 < (channelOutputPMF p₁ K_eff z.2).toReal :=
              lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hq0)
            have hmul : (n : ℝ) * τ <
                Real.log ((K_eff z.1 z.2).toReal / (channelOutputPMF p₁ K_eff z.2).toReal) := by
              have h := mul_lt_mul_of_pos_left (Set.mem_ofPred_eq.mp hz) hn_pos
              field_simp [hn_pos.ne'] at h
              exact h
            have hnt_pos : 0 < (n : ℝ) * τ := mul_pos hn_pos hτ_pos
            have hk_pos : 0 < (K_eff z.1 z.2).toReal := by
              by_contra hk0
              have hkz : (K_eff z.1 z.2).toReal = 0 :=
                le_antisymm (not_lt.mp hk0) ENNReal.toReal_nonneg
              rw [hkz, zero_div, Real.log_zero] at hmul
              linarith
            have hexp_div : Real.exp ((n : ℝ) * τ) *
                (channelOutputPMF p₁ K_eff z.2).toReal < (K_eff z.1 z.2).toReal :=
              (lt_div_iff₀ hq_pos).mp ((Real.lt_log_iff_exp_lt (div_pos hk_pos hq_pos)).mp hmul)
            linarith [mul_comm (Real.exp ((n : ℝ) * τ)) (channelOutputPMF p₁ K_eff z.2).toReal]
        · exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        · exact le_rfl
      have hexp_eq : Real.exp (-((n : ℝ) * τ)) = Real.exp (-(n : ℝ) * γ) / (M₁ : ℝ) := by
        dsimp [τ]
        have hlin : -((n : ℝ) * (Real.log (M₁ : ℝ) / (n : ℝ) + γ)) =
            -(n : ℝ) * γ - Real.log (M₁ : ℝ) := by
          field_simp [hn_pos.ne']
          ring
        rw [hlin, Real.exp_sub, Real.exp_log hM₁_pos]
      exact hcom.trans_eq hexp_eq
    have hterm2 : (∑ k ∈ Finset.univ.erase i, ∑ y : Y, ∑ c₁ : Fin M₁ → U,
        (PMF.pi (fun _ : Fin M₁ ↦ p₁) c₁).toReal *
          (if (c₁ k, y) ∈ T then (K_eff (c₁ i) y).toReal else 0)) ≤
        Real.exp (-(n : ℝ) * γ) := by
      calc
        _ ≤ ∑ _k ∈ Finset.univ.erase i, (Real.exp (-(n : ℝ) * γ) / (M₁ : ℝ)) :=
              Finset.sum_le_sum hterm2_each
        _ = ((Finset.univ.erase i).card : ℝ) * (Real.exp (-(n : ℝ) * γ) / (M₁ : ℝ)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (M₁ : ℝ) * (Real.exp (-(n : ℝ) * γ) / (M₁ : ℝ)) := by
              have hcard : ((Finset.univ.erase i).card : ℝ) ≤ M₁ := by
                exact_mod_cast (Finset.card_erase_le (s := Finset.univ) (a := i)).trans_eq
                  (by simp)
              exact mul_le_mul_of_nonneg_right hcard (div_nonneg (Real.exp_pos _).le hM₁_pos.le)
        _ = Real.exp (-(n : ℝ) * γ) := mul_div_cancel₀ _ hM₁_pos.ne'
    linarith
  calc
    _ ≤ (1 / (M₁ : ℝ)) * ∑ _i : Fin M₁,
          ((∑ z : U × Y, if (1 / (n : ℝ)) *
              Real.log ((K_eff z.1 z.2).toReal / (channelOutputPMF p₁ K_eff z.2).toReal) ≤ τ
            then (channelJointPMF p₁ K_eff z).toReal else 0) +
            Real.exp (-(n : ℝ) * γ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm_i i)
          (one_div_nonneg.mpr hM₁_pos.le)
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hM₁_pos.ne']

/-- **Lemma 1** (Section III.A, eq. (11),
`An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:342-362`):
for any independent input process pair $(\mathbf{X}_1, \mathbf{X}_2) \in S_I$, blocklength
$n \ge 1$, message sizes $M_n^{(1)}, M_n^{(2)} \ge 1$, and $\gamma > 0$, there exists an
$(n, M_n^{(1)}, M_n^{(2)}, \varepsilon_n^{(1)}, \varepsilon_n^{(2)})$ code whose average error
probabilities satisfy
$$\varepsilon_n^{(1)} + \varepsilon_n^{(2)} \le
  \Pr\{T_n^c(1)\} + \Pr\{T_n^c(2)\} + 2 e^{-n\gamma}.$$ -/
theorem exists_code_err_add_le {X₁ X₂ Y₁ Y₂ : Type*}
    [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂)
    (X₁_proc : InputProcess X₁) (X₂_proc : InputProcess X₂)
    {n M₁ M₂ : ℕ} (hn : 1 ≤ n) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) {γ : ℝ} (hγ : 0 < γ) :
    ∃ C : InterferenceChannelCode X₁ X₂ Y₁ Y₂ n M₁ M₂,
      err₁ W C + err₂ W C ≤
        probThresholdTypicalCompl₁ W X₁_proc X₂_proc n M₁ γ +
        probThresholdTypicalCompl₂ W X₁_proc X₂_proc n M₂ γ +
        2 * Real.exp (-(n : ℝ) * γ) := by
  classical
  let T₁ := thresholdTypicalSet₁ W X₁_proc X₂_proc n M₁ γ
  let T₂ := thresholdTypicalSet₂ W X₁_proc X₂_proc n M₂ γ
  let mkCode : (Fin M₁ → (Fin n → X₁)) → (Fin M₂ → (Fin n → X₂)) →
      InterferenceChannelCode X₁ X₂ Y₁ Y₂ n M₁ M₂ := fun c₁ c₂ ↦
    { enc₁ := c₁
      enc₂ := c₂
      decSet₁ := uniqueThresholdDecSet hM₁ T₁ c₁
      decSet₂ := uniqueThresholdDecSet hM₂ T₂ c₂
      pairwiseDisjoint_decSet₁ := pairwiseDisjoint_uniqueThresholdDecSet hM₁ T₁ c₁
      iUnion_decSet₁ := iUnion_uniqueThresholdDecSet hM₁ T₁ c₁
      pairwiseDisjoint_decSet₂ := pairwiseDisjoint_uniqueThresholdDecSet hM₂ T₂ c₂
      iUnion_decSet₂ := iUnion_uniqueThresholdDecSet hM₂ T₂ c₂ }
  have havg1 : (∑ c₁ : Fin M₁ → (Fin n → X₁), ∑ c₂ : Fin M₂ → (Fin n → X₂),
      (PMF.pi (fun _ : Fin M₁ ↦ X₁_proc n) c₁).toReal *
      (PMF.pi (fun _ : Fin M₂ ↦ X₂_proc n) c₂).toReal *
      err₁ W (mkCode c₁ c₂)) ≤
      probThresholdTypicalCompl₁ W X₁_proc X₂_proc n M₁ γ + Real.exp (-(n : ℝ) * γ) := by
    simpa [err₁_def, mkCode, T₁, thresholdTypicalSet₁, probThresholdTypicalCompl₁,
      effectiveChannel₁_def, generalInfoDensity_def] using
      random_code_user_avg_le hM₁ hM₂ hn (X₁_proc n) (X₂_proc n) (marginalChannel₁ W n) hγ
  have havg2 : (∑ c₁ : Fin M₁ → (Fin n → X₁), ∑ c₂ : Fin M₂ → (Fin n → X₂),
      (PMF.pi (fun _ : Fin M₁ ↦ X₁_proc n) c₁).toReal *
      (PMF.pi (fun _ : Fin M₂ ↦ X₂_proc n) c₂).toReal *
      err₂ W (mkCode c₁ c₂)) ≤
      probThresholdTypicalCompl₂ W X₁_proc X₂_proc n M₂ γ + Real.exp (-(n : ℝ) * γ) := by
    have hswap : (∑ c₁ : Fin M₁ → (Fin n → X₁), ∑ c₂ : Fin M₂ → (Fin n → X₂),
        (PMF.pi (fun _ : Fin M₁ ↦ X₁_proc n) c₁).toReal *
        (PMF.pi (fun _ : Fin M₂ ↦ X₂_proc n) c₂).toReal *
        err₂ W (mkCode c₁ c₂)) =
        ∑ c₂ : Fin M₂ → (Fin n → X₂), ∑ c₁ : Fin M₁ → (Fin n → X₁),
          (PMF.pi (fun _ : Fin M₂ ↦ X₂_proc n) c₂).toReal *
          (PMF.pi (fun _ : Fin M₁ ↦ X₁_proc n) c₁).toReal *
          ((1 / ((M₂ : ℝ) * (M₁ : ℝ))) * ∑ j : Fin M₂, ∑ i : Fin M₁,
            ∑ y₂ : Fin n → Y₂, (uniqueThresholdDecSet hM₂ T₂ c₂ j)ᶜ.indicator
              (fun y₂ ↦ (marginalChannel₂ W n (c₁ i) (c₂ j) y₂).toReal) y₂) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c₂ _ ↦ Finset.sum_congr rfl fun c₁ _ ↦ ?_
      rw [err₂_def]
      dsimp [mkCode]
      rw [Finset.sum_comm, mul_comm (M₁ : ℝ) (M₂ : ℝ)]
      ring
    rw [hswap]
    simpa [T₂, thresholdTypicalSet₂, probThresholdTypicalCompl₂, effectiveChannel₂_def,
      generalInfoDensity_def] using
      random_code_user_avg_le hM₂ hM₁ hn (X₂_proc n) (X₁_proc n)
        (fun x₂ x₁ ↦ marginalChannel₂ W n x₁ x₂) hγ
  let Bnd : ℝ := probThresholdTypicalCompl₁ W X₁_proc X₂_proc n M₁ γ +
    probThresholdTypicalCompl₂ W X₁_proc X₂_proc n M₂ γ + 2 * Real.exp (-(n : ℝ) * γ)
  have havg_tot : (∑ p : (Fin M₁ → (Fin n → X₁)) × (Fin M₂ → (Fin n → X₂)),
      ((PMF.pi (fun _ : Fin M₁ ↦ X₁_proc n) p.1).toReal *
        (PMF.pi (fun _ : Fin M₂ ↦ X₂_proc n) p.2).toReal) *
      (err₁ W (mkCode p.1 p.2) + err₂ W (mkCode p.1 p.2))) ≤ Bnd := by
    rw [Fintype.sum_prod_type]
    have hsplit_sum : (∑ c₁ : Fin M₁ → (Fin n → X₁), ∑ c₂ : Fin M₂ → (Fin n → X₂),
        ((PMF.pi (fun _ : Fin M₁ ↦ X₁_proc n) c₁).toReal *
          (PMF.pi (fun _ : Fin M₂ ↦ X₂_proc n) c₂).toReal) *
        (err₁ W (mkCode c₁ c₂) + err₂ W (mkCode c₁ c₂))) =
        (∑ c₁, ∑ c₂, (PMF.pi (fun _ ↦ X₁_proc n) c₁).toReal *
          (PMF.pi (fun _ ↦ X₂_proc n) c₂).toReal * err₁ W (mkCode c₁ c₂)) +
        (∑ c₁, ∑ c₂, (PMF.pi (fun _ ↦ X₁_proc n) c₁).toReal *
          (PMF.pi (fun _ ↦ X₂_proc n) c₂).toReal * err₂ W (mkCode c₁ c₂)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c₂ _ ↦ by ring
    rw [hsplit_sum]
    linarith [havg1, havg2]
  have hw_sum_one : (∑ p : (Fin M₁ → (Fin n → X₁)) × (Fin M₂ → (Fin n → X₂)),
      (PMF.pi (fun _ : Fin M₁ ↦ X₁_proc n) p.1).toReal *
        (PMF.pi (fun _ : Fin M₂ ↦ X₂_proc n) p.2).toReal) = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum,
      PMF.sum_toReal_eq_one (PMF.pi fun _ : Fin M₂ ↦ X₂_proc n),
      mul_one, PMF.sum_toReal_eq_one (PMF.pi fun _ : Fin M₁ ↦ X₁_proc n)]
  by_contra! hgt
  have hstrict : Bnd < ∑ p : (Fin M₁ → (Fin n → X₁)) × (Fin M₂ → (Fin n → X₂)),
      ((PMF.pi (fun _ : Fin M₁ ↦ X₁_proc n) p.1).toReal *
        (PMF.pi (fun _ : Fin M₂ ↦ X₂_proc n) p.2).toReal) *
      (err₁ W (mkCode p.1 p.2) + err₂ W (mkCode p.1 p.2)) := by
    have hex_pos : ∃ p : (Fin M₁ → (Fin n → X₁)) × (Fin M₂ → (Fin n → X₂)),
        0 < (PMF.pi (fun _ : Fin M₁ ↦ X₁_proc n) p.1).toReal *
          (PMF.pi (fun _ : Fin M₂ ↦ X₂_proc n) p.2).toReal := by
      by_contra! hle0
      have h0 : (∑ p : (Fin M₁ → (Fin n → X₁)) × (Fin M₂ → (Fin n → X₂)),
          (PMF.pi (fun _ : Fin M₁ ↦ X₁_proc n) p.1).toReal *
            (PMF.pi (fun _ : Fin M₂ ↦ X₂_proc n) p.2).toReal) = 0 :=
        Finset.sum_eq_zero fun p _ ↦ le_antisymm (hle0 p)
          (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      linarith
    obtain ⟨p₀, hp₀⟩ := hex_pos
    calc Bnd = Bnd * 1 := (mul_one Bnd).symm
      _ = ∑ p : (Fin M₁ → (Fin n → X₁)) × (Fin M₂ → (Fin n → X₂)),
            ((PMF.pi (fun _ : Fin M₁ ↦ X₁_proc n) p.1).toReal *
              (PMF.pi (fun _ : Fin M₂ ↦ X₂_proc n) p.2).toReal) * Bnd := by
          rw [← hw_sum_one, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
      _ < _ := Finset.sum_lt_sum
          (fun p _ ↦ mul_le_mul_of_nonneg_left (hgt (mkCode p.1 p.2)).le
            (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
          ⟨p₀, Finset.mem_univ p₀, mul_lt_mul_of_pos_left (hgt (mkCode p₀.1 p₀.2)) hp₀⟩
  linarith

end Lemma1DirectBound

section Lemma2ConverseBound

/-- Uniform distribution on `Fin M` for `0 < M`. -/
def uniformFinPMF {M : ℕ} (hM : 0 < M) : PMF (Fin M) :=
  ⟨fun _ ↦ (M : ℝ≥0∞)⁻¹, by
    simpa [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hM.ne') (ENNReal.natCast_ne_top M)] using
      hasSum_fintype (fun _ : Fin M ↦ (M : ℝ≥0∞)⁻¹)⟩

/-- Pointwise evaluation of `uniformFinPMF`. -/
@[simp] theorem uniformFinPMF_apply {M : ℕ} (hM : 0 < M) (i : Fin M) :
    uniformFinPMF hM i = (M : ℝ≥0∞)⁻¹ := by rfl

/-- Codebook-induced uniform input distribution on $\mathcal{X}^n$ placing probability mass
$1/M$ on each codeword index $i \in \mathrm{Fin}\, M$ (Lemma 2). -/
def uniformCodebookPMF {X : Type*} {n M : ℕ} (hM : 0 < M)
    (enc : Fin M → (Fin n → X)) : PMF (Fin n → X) :=
  (uniformFinPMF hM).map enc

/-- Definitional unfolding of `uniformCodebookPMF`. -/
lemma uniformCodebookPMF_def {X : Type*} {n M : ℕ} (hM : 0 < M)
    (enc : Fin M → (Fin n → X)) :
    uniformCodebookPMF hM enc = (uniformFinPMF hM).map enc := by rfl

/-- Pointwise evaluation of `uniformCodebookPMF`. -/
@[simp] theorem toReal_uniformCodebookPMF_apply {X : Type*} [DecidableEq X] {n M : ℕ}
    (hM : 0 < M) (enc : Fin M → (Fin n → X)) (x : Fin n → X) :
    (uniformCodebookPMF hM enc x).toReal =
      (1 / (M : ℝ)) * ∑ i : Fin M, if enc i = x then (1 : ℝ) else 0 := by
  classical
  rw [uniformCodebookPMF_def, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun i _ ↦ by
    split_ifs <;> simp [ENNReal.inv_eq_top, hM.ne']]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hix : x = enc i
  · subst hix
    simp [one_div]
  · have hne : enc i ≠ x := Ne.symm hix
    simp [hix, hne]

private lemma single_user_converse_bound {U V Y : Type*} [Fintype U] [Fintype Y]
    {n M₁ M₂ : ℕ} (hn : 1 ≤ n) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (enc₁ : Fin M₁ → (Fin n → U)) (enc₂ : Fin M₂ → (Fin n → V))
    (decSet₁ : Fin M₁ → Set (Fin n → Y))
    (hdisj₁ : (Set.univ : Set (Fin M₁)).PairwiseDisjoint decSet₁)
    (K : (Fin n → U) → (Fin n → V) → PMF (Fin n → Y)) {γ : ℝ} :
    let p₁ := uniformCodebookPMF hM₁ enc₁
    let p₂ := uniformCodebookPMF hM₂ enc₂
    let K_eff : DiscreteChannel (Fin n → U) (Fin n → Y) := fun u ↦ p₂.bind fun v ↦ K u v
    (∑ z : (Fin n → U) × (Fin n → Y),
      if (1 / (n : ℝ)) * Real.log ((K_eff z.1 z.2).toReal /
          (channelOutputPMF p₁ K_eff z.2).toReal) ≤
        Real.log (M₁ : ℝ) / (n : ℝ) - γ
      then (channelJointPMF p₁ K_eff z).toReal else 0) - Real.exp (-(n : ℝ) * γ) ≤
    (1 / ((M₁ : ℝ) * (M₂ : ℝ))) * ∑ i : Fin M₁, ∑ j : Fin M₂,
      ∑ y : Fin n → Y, (decSet₁ i)ᶜ.indicator (fun y ↦ (K (enc₁ i) (enc₂ j) y).toReal) y := by
  classical
  intro p₁ p₂ K_eff
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hM₁_pos : (0 : ℝ) < M₁ := by exact_mod_cast hM₁
  have _hM₂_pos : (0 : ℝ) < M₂ := by exact_mod_cast hM₂
  have hkeff_eq : ∀ u y, (K_eff u y).toReal =
      (1 / (M₂ : ℝ)) * ∑ j : Fin M₂, (K u (enc₂ j) y).toReal := fun u y ↦ by
    have hbind : K_eff u = (uniformFinPMF hM₂).bind fun j ↦ K u (enc₂ j) := by
      dsimp [K_eff, p₂]
      rw [uniformCodebookPMF_def, PMF.bind_map]
      rfl
    rw [hbind, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun j _ ↦
      ENNReal.mul_ne_top ((uniformFinPMF hM₂).apply_ne_top j) ((K u (enc₂ j)).apply_ne_top y),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ENNReal.toReal_mul]
    simp [one_div]
  let Low : Set ((Fin n → U) × (Fin n → Y)) :=
    {z | (1 / (n : ℝ)) * Real.log ((K_eff z.1 z.2).toReal /
        (channelOutputPMF p₁ K_eff z.2).toReal) ≤
      Real.log (M₁ : ℝ) / (n : ℝ) - γ}
  have hp₁_pos_enc : ∀ i : Fin M₁, (1 / (M₁ : ℝ)) ≤ (p₁ (enc₁ i)).toReal := fun i ↦ by
    dsimp [p₁]
    rw [toReal_uniformCodebookPMF_apply]
    have h1 : (1 : ℝ) ≤ ∑ i' : Fin M₁, if enc₁ i' = enc₁ i then (1 : ℝ) else 0 := by
      have hle := Finset.single_le_sum
        (f := fun i' : Fin M₁ ↦ if enc₁ i' = enc₁ i then (1 : ℝ) else 0)
        (fun _ _ ↦ by split_ifs <;> linarith) (Finset.mem_univ i)
      simpa using hle
    have hnonneg : (0 : ℝ) ≤ 1 / (M₁ : ℝ) := one_div_nonneg.mpr hM₁_pos.le
    nlinarith
  have hlow_codeword : ∀ (i : Fin M₁) (y : Fin n → Y), (enc₁ i, y) ∈ Low →
      (1 / (M₁ : ℝ)) * (K_eff (enc₁ i) y).toReal ≤
        Real.exp (-(n : ℝ) * γ) * (channelOutputPMF p₁ K_eff y).toReal := by
    intro i y hz
    by_cases hk0 : (K_eff (enc₁ i) y).toReal = 0
    · rw [hk0, mul_zero]; positivity
    · have hk_pos : 0 < (K_eff (enc₁ i) y).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hk0)
      have hp_pos : 0 < (p₁ (enc₁ i)).toReal :=
        (one_div_pos.mpr hM₁_pos).trans_le (hp₁_pos_enc i)
      have hq_pos : 0 < (channelOutputPMF p₁ K_eff y).toReal := by
        rw [toReal_channelOutputPMF_apply]
        exact (mul_pos hp_pos hk_pos).trans_le
          (Finset.single_le_sum (f := fun u ↦ (p₁ u).toReal * (K_eff u y).toReal)
            (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            (Finset.mem_univ (enc₁ i)))
      have hlog_le : Real.log ((K_eff (enc₁ i) y).toReal /
          (channelOutputPMF p₁ K_eff y).toReal) ≤
          Real.log (M₁ : ℝ) - (n : ℝ) * γ := by
        have h := mul_le_mul_of_nonneg_left (Set.mem_ofPred_eq.mp hz) hn_pos.le
        have hlhs : (n : ℝ) * ((1 / (n : ℝ)) * Real.log ((K_eff (enc₁ i) y).toReal /
            (channelOutputPMF p₁ K_eff y).toReal)) =
            Real.log ((K_eff (enc₁ i) y).toReal / (channelOutputPMF p₁ K_eff y).toReal) := by
          field_simp [hn_pos.ne']
        have hrhs : (n : ℝ) * (Real.log (M₁ : ℝ) / (n : ℝ) - γ) =
            Real.log (M₁ : ℝ) - (n : ℝ) * γ := by
          field_simp [hn_pos.ne']
        linarith
      have hexp_le : (K_eff (enc₁ i) y).toReal / (channelOutputPMF p₁ K_eff y).toReal ≤
          (M₁ : ℝ) * Real.exp (-(n : ℝ) * γ) := by
        have h := (Real.log_le_iff_le_exp (div_pos hk_pos hq_pos)).mp hlog_le
        have hr : Real.exp (Real.log (M₁ : ℝ) - (n : ℝ) * γ) =
            (M₁ : ℝ) * Real.exp (-(n : ℝ) * γ) := by
          rw [sub_eq_add_neg, ← neg_mul, Real.exp_add, Real.exp_log hM₁_pos]
        exact h.trans_eq hr
      have hk_le : (K_eff (enc₁ i) y).toReal ≤
          (M₁ : ℝ) * Real.exp (-(n : ℝ) * γ) * (channelOutputPMF p₁ K_eff y).toReal :=
        (div_le_iff₀ hq_pos).mp hexp_le
      have hdiv := mul_le_mul_of_nonneg_left hk_le (one_div_nonneg.mpr hM₁_pos.le)
      have hr : (1 / (M₁ : ℝ)) * ((M₁ : ℝ) * Real.exp (-(n : ℝ) * γ) *
          (channelOutputPMF p₁ K_eff y).toReal) =
          Real.exp (-(n : ℝ) * γ) * (channelOutputPMF p₁ K_eff y).toReal := by
        field_simp [hM₁_pos.ne']
      exact hdiv.trans_eq hr
  have hlhs_expand : (∑ z : (Fin n → U) × (Fin n → Y),
      if z ∈ Low then (channelJointPMF p₁ K_eff z).toReal else 0) =
      (1 / (M₁ : ℝ)) * ∑ i : Fin M₁, ∑ y : Fin n → Y,
        if (enc₁ i, y) ∈ Low then (K_eff (enc₁ i) y).toReal else 0 := by
    rw [Fintype.sum_prod_type]
    simp_rw [channelJointPMF_apply, ENNReal.toReal_mul]
    have hrew : (∑ u : Fin n → U, ∑ y : Fin n → Y,
        if (u, y) ∈ Low then (p₁ u).toReal * (K_eff u y).toReal else 0) =
        (1 / (M₁ : ℝ)) * ∑ u : Fin n → U, ∑ y : Fin n → Y, ∑ i : Fin M₁,
          (if enc₁ i = u then (1 : ℝ) else 0) *
            (if (u, y) ∈ Low then (K_eff u y).toReal else 0) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp [p₁]
      simp only [toReal_uniformCodebookPMF_apply]
      by_cases hl : (u, y) ∈ Low
      · simp only [hl, ↓reduceIte]
        rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      · simp [hl]
    rw [hrew]
    congr 1
    have hperm : (∑ u : Fin n → U, ∑ y : Fin n → Y, ∑ i : Fin M₁,
        (if enc₁ i = u then (1 : ℝ) else 0) *
          (if (u, y) ∈ Low then (K_eff u y).toReal else 0)) =
        ∑ i : Fin M₁, ∑ y : Fin n → Y, ∑ u : Fin n → U,
          (if enc₁ i = u then (1 : ℝ) else 0) *
            (if (u, y) ∈ Low then (K_eff u y).toReal else 0) := by
      calc (∑ u : Fin n → U, ∑ y : Fin n → Y, ∑ i : Fin M₁,
            (if enc₁ i = u then (1 : ℝ) else 0) *
              (if (u, y) ∈ Low then (K_eff u y).toReal else 0))
          = ∑ u : Fin n → U, ∑ i : Fin M₁, ∑ y : Fin n → Y,
              (if enc₁ i = u then (1 : ℝ) else 0) *
                (if (u, y) ∈ Low then (K_eff u y).toReal else 0) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i : Fin M₁, ∑ u : Fin n → U, ∑ y : Fin n → Y,
              (if enc₁ i = u then (1 : ℝ) else 0) *
                (if (u, y) ∈ Low then (K_eff u y).toReal else 0) :=
              Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hperm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_eq_single (enc₁ i)]
    · simp
    · intro u _ hu; simp [hu.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hrhs_expand : (1 / ((M₁ : ℝ) * (M₂ : ℝ))) * ∑ i : Fin M₁, ∑ j : Fin M₂,
      ∑ y : Fin n → Y, (decSet₁ i)ᶜ.indicator (fun y ↦ (K (enc₁ i) (enc₂ j) y).toReal) y =
      (1 / (M₁ : ℝ)) * ∑ i : Fin M₁, ∑ y : Fin n → Y,
        (decSet₁ i)ᶜ.indicator (fun y ↦ (K_eff (enc₁ i) y).toReal) y := by
    have hswap_i : ∀ i : Fin M₁,
        (1 / (M₂ : ℝ)) * (∑ j : Fin M₂, ∑ y : Fin n → Y,
          (decSet₁ i)ᶜ.indicator (fun y ↦ (K (enc₁ i) (enc₂ j) y).toReal) y) =
        ∑ y : Fin n → Y, (decSet₁ i)ᶜ.indicator (fun y ↦ (K_eff (enc₁ i) y).toReal) y := by
      intro i
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : y ∈ decSet₁ i
      · simp [hy]
      · simp [hy, hkeff_eq]
    have hfactor : (1 / ((M₁ : ℝ) * (M₂ : ℝ))) * ∑ i : Fin M₁, ∑ j : Fin M₂,
        ∑ y : Fin n → Y, (decSet₁ i)ᶜ.indicator (fun y ↦ (K (enc₁ i) (enc₂ j) y).toReal) y =
        (1 / (M₁ : ℝ)) * ∑ i : Fin M₁, (1 / (M₂ : ℝ)) * ∑ j : Fin M₂,
          ∑ y : Fin n → Y,
            (decSet₁ i)ᶜ.indicator (fun y ↦ (K (enc₁ i) (enc₂ j) y).toReal) y := by
      rw [← Finset.mul_sum]
      ring
    rw [hfactor]
    simp_rw [hswap_i]
  change (∑ z : (Fin n → U) × (Fin n → Y),
      if z ∈ Low then (channelJointPMF p₁ K_eff z).toReal else 0) -
      Real.exp (-(n : ℝ) * γ) ≤ _
  rw [hlhs_expand, hrhs_expand]
  have hsplit_dec : (1 / (M₁ : ℝ)) * (∑ i : Fin M₁, ∑ y : Fin n → Y,
      if (enc₁ i, y) ∈ Low then (K_eff (enc₁ i) y).toReal else 0) ≤
      (∑ i : Fin M₁, ∑ y : Fin n → Y,
        (decSet₁ i).indicator (fun y ↦
          if (enc₁ i, y) ∈ Low then (1 / (M₁ : ℝ)) * (K_eff (enc₁ i) y).toReal else 0) y) +
      (1 / (M₁ : ℝ)) * ∑ i : Fin M₁, ∑ y : Fin n → Y,
        (decSet₁ i)ᶜ.indicator (fun y ↦ (K_eff (enc₁ i) y).toReal) y := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    rw [Set.indicator_apply, Set.indicator_apply]
    by_cases hy : y ∈ decSet₁ i
    · by_cases hl : (enc₁ i, y) ∈ Low
      · simp only [hy, Set.mem_compl_iff, not_true_eq_false, ↓reduceIte, hl, mul_zero, add_zero,
          le_refl]
      · simp only [hy, Set.mem_compl_iff, not_true_eq_false, ↓reduceIte, hl, mul_zero, add_zero,
          le_refl]
    · by_cases hl : (enc₁ i, y) ∈ Low
      · simp only [hy, Set.mem_compl_iff, not_false_eq_true, ↓reduceIte, hl, zero_add, le_refl]
      · simp only [hy, Set.mem_compl_iff, not_false_eq_true, ↓reduceIte, hl, mul_zero, zero_add]
        exact mul_nonneg (one_div_nonneg.mpr hM₁_pos.le) ENNReal.toReal_nonneg
  have hdec_part_le : (∑ i : Fin M₁, ∑ y : Fin n → Y,
      (decSet₁ i).indicator (fun y ↦
        if (enc₁ i, y) ∈ Low then (1 / (M₁ : ℝ)) * (K_eff (enc₁ i) y).toReal else 0) y) ≤
      Real.exp (-(n : ℝ) * γ) := by
    calc
      _ ≤ ∑ i : Fin M₁, ∑ y : Fin n → Y,
            (decSet₁ i).indicator
              (fun y ↦ Real.exp (-(n : ℝ) * γ) * (channelOutputPMF p₁ K_eff y).toReal) y := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
          by_cases hy : y ∈ decSet₁ i
          · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
            split_ifs with hl
            · exact hlow_codeword i y hl
            · exact mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
          · simp [hy]
      _ = Real.exp (-(n : ℝ) * γ) * ∑ y : Fin n → Y, ∑ i : Fin M₁,
            (decSet₁ i).indicator (fun _ ↦ (channelOutputPMF p₁ K_eff y).toReal) y := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hy : y ∈ decSet₁ i <;> simp [hy]
      _ ≤ Real.exp (-(n : ℝ) * γ) * ∑ y : Fin n → Y, (channelOutputPMF p₁ K_eff y).toReal := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ ?_) (Real.exp_pos _).le
          by_cases hex : ∃ i₀ : Fin M₁, y ∈ decSet₁ i₀
          · obtain ⟨i₀, hi₀⟩ := hex
            rw [Finset.sum_eq_single i₀]
            · simp [hi₀]
            · intro i _ hi_ne
              have hd := hdisj₁ trivial trivial hi_ne
              have hnot : y ∉ decSet₁ i := fun hi ↦ Set.disjoint_left.mp hd hi hi₀
              simp [hnot]
            · intro h; exact False.elim (h (Finset.mem_univ i₀))
          · push Not at hex
            rw [Finset.sum_eq_zero fun i _ ↦ by simp [hex i]]
            exact ENNReal.toReal_nonneg
      _ = Real.exp (-(n : ℝ) * γ) := by
          rw [PMF.sum_toReal_eq_one (channelOutputPMF p₁ K_eff), mul_one]
  linarith

/-- **Lemma 2** (Section III.A, eq. (13), User 1,
`An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:404-413`):
for any blocklength $n \ge 1$, message sizes $M_n^{(1)}, M_n^{(2)} \ge 1$, code $C$, and
$\gamma > 0$, letting $X_1^n, X_2^n$ place uniform probability mass $1/M_n^{(1)}, 1/M_n^{(2)}$
on the codebooks of Encoder 1 and Encoder 2,
$\varepsilon_n^{(1)} \ge \Pr\{i_n(X_1^n; Y_1^n) \le \frac{1}{n}\log M_n^{(1)} - \gamma\}
  - e^{-n\gamma}$. -/
theorem converse_error_lower_bound₁ {X₁ X₂ Y₁ Y₂ : Type*}
    [Fintype X₁] [Fintype Y₁]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂)
    {n M₁ M₂ : ℕ} (hn : 1 ≤ n) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (C : InterferenceChannelCode X₁ X₂ Y₁ Y₂ n M₁ M₂)
    (X₁_proc : InputProcess X₁) (X₂_proc : InputProcess X₂)
    (hX₁ : X₁_proc n = uniformCodebookPMF hM₁ C.enc₁)
    (hX₂ : X₂_proc n = uniformCodebookPMF hM₂ C.enc₂) (γ : ℝ) :
    (∑ z : (Fin n → X₁) × (Fin n → Y₁),
      if generalInfoDensity (effectiveChannel₁ W X₂_proc) X₁_proc n z ≤
        Real.log (M₁ : ℝ) / (n : ℝ) - γ
      then (channelJointPMF (X₁_proc n) (effectiveChannel₁ W X₂_proc n) z).toReal else 0) -
      Real.exp (-(n : ℝ) * γ) ≤ err₁ W C := by
  have h := single_user_converse_bound hn hM₁ hM₂ C.enc₁ C.enc₂ C.decSet₁
    C.pairwiseDisjoint_decSet₁ (marginalChannel₁ W n) (γ := γ)
  simpa [err₁_def, generalInfoDensity_def, effectiveChannel₁_def, hX₁, hX₂] using h

/-- **Lemma 2** (Section III.A, eq. (13), User 2,
`An_information_spectrum_approach_to_the_capacity_region_of_GIFC.tex:404-413`):
symmetric Verdú–Han converse bound for Receiver 2:
$\varepsilon_n^{(2)} \ge \Pr\{i_n(X_2^n; Y_2^n) \le \frac{1}{n}\log M_n^{(2)} - \gamma\}
  - e^{-n\gamma}$. -/
theorem converse_error_lower_bound₂ {X₁ X₂ Y₁ Y₂ : Type*}
    [Fintype X₂] [Fintype Y₂]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂)
    {n M₁ M₂ : ℕ} (hn : 1 ≤ n) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (C : InterferenceChannelCode X₁ X₂ Y₁ Y₂ n M₁ M₂)
    (X₁_proc : InputProcess X₁) (X₂_proc : InputProcess X₂)
    (hX₁ : X₁_proc n = uniformCodebookPMF hM₁ C.enc₁)
    (hX₂ : X₂_proc n = uniformCodebookPMF hM₂ C.enc₂) (γ : ℝ) :
    (∑ z : (Fin n → X₂) × (Fin n → Y₂),
      if generalInfoDensity (effectiveChannel₂ W X₁_proc) X₂_proc n z ≤
        Real.log (M₂ : ℝ) / (n : ℝ) - γ
      then (channelJointPMF (X₂_proc n) (effectiveChannel₂ W X₁_proc n) z).toReal else 0) -
      Real.exp (-(n : ℝ) * γ) ≤ err₂ W C := by
  have h := single_user_converse_bound hn hM₂ hM₁ C.enc₂ C.enc₁ C.decSet₂
    C.pairwiseDisjoint_decSet₂ (fun x₂ x₁ ↦ marginalChannel₂ W n x₁ x₂) (γ := γ)
  have herr_swap : (1 / ((M₂ : ℝ) * (M₁ : ℝ))) * ∑ j : Fin M₂, ∑ i : Fin M₁,
      ∑ y₂ : Fin n → Y₂, (C.decSet₂ j)ᶜ.indicator
        (fun y₂ ↦ (marginalChannel₂ W n (C.enc₁ i) (C.enc₂ j) y₂).toReal) y₂ = err₂ W C := by
    rw [err₂_def, Finset.sum_comm, mul_comm (M₂ : ℝ) (M₁ : ℝ)]
  rw [← herr_swap]
  simpa [generalInfoDensity_def, effectiveChannel₂_def, hX₁, hX₂] using h

/-- Equivalence between `probThresholdTypicalCompl₁` and the joint probability measure
`(channelJointPMF (X₁_proc n) (effectiveChannel₁ W X₂_proc n)).toMeasure.real
(thresholdTypicalSet₁ W X₁_proc X₂_proc n M₁ γ)ᶜ` (Lemma 1). -/
theorem probThresholdTypicalCompl₁_eq_measureReal_compl {X₁ X₂ Y₁ Y₂ : Type*}
    [Fintype X₁] [Fintype Y₁]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂)
    (X₁_proc : InputProcess X₁) (X₂_proc : InputProcess X₂)
    (n M₁ : ℕ) (γ : ℝ) :
    probThresholdTypicalCompl₁ W X₁_proc X₂_proc n M₁ γ =
      let _ : MeasurableSpace ((Fin n → X₁) × (Fin n → Y₁)) := ⊤
      (channelJointPMF (X₁_proc n) (effectiveChannel₁ W X₂_proc n)).toMeasure.real
        (thresholdTypicalSet₁ W X₁_proc X₂_proc n M₁ γ)ᶜ := by
  classical
  let m : MeasurableSpace ((Fin n → X₁) × (Fin n → Y₁)) := ⊤
  have _ : MeasurableSingletonClass ((Fin n → X₁) × (Fin n → Y₁)) := ⟨fun _ ↦ trivial⟩
  rw [probThresholdTypicalCompl₁_def, @measureReal_channelJointPMF_eq_sum _ _ _ _ m _]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : generalInfoDensity (effectiveChannel₁ W X₂_proc) X₁_proc n z ≤
      Real.log (M₁ : ℝ) / (n : ℝ) + γ
  · have hmem : z ∈ (thresholdTypicalSet₁ W X₁_proc X₂_proc n M₁ γ)ᶜ := by
      simp [thresholdTypicalSet₁, not_lt.mpr hz]
    simp [hz, hmem]
  · have hnot : z ∉ (thresholdTypicalSet₁ W X₁_proc X₂_proc n M₁ γ)ᶜ := by
      simp [thresholdTypicalSet₁, lt_of_not_ge hz]
    simp [hz, hnot]

/-- Equivalence between `probThresholdTypicalCompl₂` and the joint probability measure
`(channelJointPMF (X₂_proc n) (effectiveChannel₂ W X₁_proc n)).toMeasure.real
(thresholdTypicalSet₂ W X₁_proc X₂_proc n M₂ γ)ᶜ` (Lemma 1). -/
theorem probThresholdTypicalCompl₂_eq_measureReal_compl {X₁ X₂ Y₁ Y₂ : Type*}
    [Fintype X₂] [Fintype Y₂]
    (W : GeneralInterferenceChannel X₁ X₂ Y₁ Y₂)
    (X₁_proc : InputProcess X₁) (X₂_proc : InputProcess X₂)
    (n M₂ : ℕ) (γ : ℝ) :
    probThresholdTypicalCompl₂ W X₁_proc X₂_proc n M₂ γ =
      let _ : MeasurableSpace ((Fin n → X₂) × (Fin n → Y₂)) := ⊤
      (channelJointPMF (X₂_proc n) (effectiveChannel₂ W X₁_proc n)).toMeasure.real
        (thresholdTypicalSet₂ W X₁_proc X₂_proc n M₂ γ)ᶜ := by
  classical
  let m : MeasurableSpace ((Fin n → X₂) × (Fin n → Y₂)) := ⊤
  have _ : MeasurableSingletonClass ((Fin n → X₂) × (Fin n → Y₂)) := ⟨fun _ ↦ trivial⟩
  rw [probThresholdTypicalCompl₂_def, @measureReal_channelJointPMF_eq_sum _ _ _ _ m _]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : generalInfoDensity (effectiveChannel₂ W X₁_proc) X₂_proc n z ≤
      Real.log (M₂ : ℝ) / (n : ℝ) + γ
  · have hmem : z ∈ (thresholdTypicalSet₂ W X₁_proc X₂_proc n M₂ γ)ᶜ := by
      simp [thresholdTypicalSet₂, not_lt.mpr hz]
    simp [hz, hmem]
  · have hnot : z ∉ (thresholdTypicalSet₂ W X₁_proc X₂_proc n M₂ γ)ᶜ := by
      simp [thresholdTypicalSet₂, lt_of_not_ge hz]
    simp [hz, hnot]

/-- **Non-vacuity witness for Lemma 1 and Lemma 2**: exhibits a nontrivial `(2, 2, 2, 0, 0)` code
over `Bool` with distinct codewords and nontrivial disjoint decoding partitions on the noiseless
orthogonal binary interference channel. -/
theorem nonvacuity_codingBounds_bool :
    ∃ (W : GeneralInterferenceChannel Bool Bool Bool Bool)
      (C : InterferenceChannelCode Bool Bool Bool Bool 2 2 2)
      (X₁_proc X₂_proc : InputProcess Bool),
      C.enc₁ 0 ≠ C.enc₁ 1 ∧
      C.enc₂ 0 ≠ C.enc₂ 1 ∧
      err₁ W C = 0 ∧
      err₂ W C = 0 ∧
      X₁_proc 2 = uniformCodebookPMF (by omega : 0 < 2) C.enc₁ ∧
      X₂_proc 2 = uniformCodebookPMF (by omega : 0 < 2) C.enc₂ := by
  let W : GeneralInterferenceChannel Bool Bool Bool Bool := fun _ x ↦ PMF.pure x
  let enc : Fin 2 → (Fin 2 → Bool) := fun i t ↦ decide (i.1 ≠ t.1)
  let decSet : Fin 2 → Set (Fin 2 → Bool) := fun i ↦ {y | y 0 = decide (i.1 ≠ 0)}
  have hdisj : (Set.univ : Set (Fin 2)).PairwiseDisjoint decSet := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro y hyi hyj
    fin_cases i <;> fin_cases j <;> simp_all [decSet]
  have hcov : (⋃ i : Fin 2, decSet i) = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, decSet, Set.mem_ofPred_eq]
    cases hy0 : y 0
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  let C : InterferenceChannelCode Bool Bool Bool Bool 2 2 2 :=
    ⟨enc, enc, decSet, decSet, hdisj, hcov, hdisj, hcov⟩
  let X_proc : InputProcess Bool := fun n ↦
    if hn : n = 2 then hn ▸ uniformCodebookPMF (by omega : 0 < 2) enc
    else PMF.pure (fun _ ↦ false)
  have herr₁ : err₁ W C = 0 := by
    rw [err₁_def]
    have hzero : ∀ (i j : Fin 2) (y₁ : Fin 2 → Bool),
        (C.decSet₁ i)ᶜ.indicator
          (fun y₁ ↦ (marginalChannel₁ W 2 (C.enc₁ i) (C.enc₂ j) y₁).toReal) y₁ = 0 := by
      intro i j y₁
      by_cases hy : y₁ ∈ C.decSet₁ i
      · simp [hy]
      · rw [Set.indicator_of_mem hy]
        have hm : marginalChannel₁ W 2 (C.enc₁ i) (C.enc₂ j) = PMF.pure (C.enc₁ i) := by
          ext y
          rw [marginalChannel₁_def, PMF.map_apply,
            tsum_eq_single (fun t ↦ (C.enc₁ i t, C.enc₂ j t))]
          · simp [W, PMF.pure_apply]
          · intro z hz
            have hp : W 2 (fun t ↦ (C.enc₁ i t, C.enc₂ j t)) z = 0 :=
              PMF.pure_apply_of_ne _ _ hz
            simp [hp]
        have hmem : C.enc₁ i ∈ C.decSet₁ i := by
          fin_cases i <;> simp [C, enc, decSet]
        have hne : y₁ ≠ C.enc₁ i := fun h ↦ hy (h ▸ hmem)
        simp [hm, PMF.pure_apply_of_ne _ _ hne]
    simp_rw [hzero]
    simp
  have herr₂ : err₂ W C = 0 := by
    rw [err₂_def]
    have hzero : ∀ (i j : Fin 2) (y₂ : Fin 2 → Bool),
        (C.decSet₂ j)ᶜ.indicator
          (fun y₂ ↦ (marginalChannel₂ W 2 (C.enc₁ i) (C.enc₂ j) y₂).toReal) y₂ = 0 := by
      intro i j y₂
      by_cases hy : y₂ ∈ C.decSet₂ j
      · simp [hy]
      · rw [Set.indicator_of_mem hy]
        have hm : marginalChannel₂ W 2 (C.enc₁ i) (C.enc₂ j) = PMF.pure (C.enc₂ j) := by
          ext y
          rw [marginalChannel₂_def, PMF.map_apply,
            tsum_eq_single (fun t ↦ (C.enc₁ i t, C.enc₂ j t))]
          · simp [W, PMF.pure_apply]
          · intro z hz
            have hp : W 2 (fun t ↦ (C.enc₁ i t, C.enc₂ j t)) z = 0 :=
              PMF.pure_apply_of_ne _ _ hz
            simp [hp]
        have hmem : C.enc₂ j ∈ C.decSet₂ j := by
          fin_cases j <;> simp [C, enc, decSet]
        have hne : y₂ ≠ C.enc₂ j := fun h ↦ hy (h ▸ hmem)
        simp [hm, PMF.pure_apply_of_ne _ _ hne]
    simp_rw [hzero]
    simp
  refine ⟨W, C, X_proc, X_proc, ?_, ?_, herr₁, herr₂, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp [C, enc] at h0
  · intro h
    have h0 := congrFun h 0
    simp [C, enc] at h0
  · simp [X_proc, C]
  · simp [X_proc, C]

end Lemma2ConverseBound

end Papers.arxiv_1310_1536
