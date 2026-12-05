module

public import PaperLib.Probability.RandomMatrix.WishartHouseholderChart
public import Papers.arxiv_1302_4618.Basic

/-!
# Worst-Case Stability of Real Phase Retrieval

Formalization of worst-case stability for real phase retrieval (`arXiv:1302.4618`, Section 3.1):

- Scale-invariant worst-case stability `Papers.«arxiv-1302.4618».IsWorstCaseStable`
  (`C`-stability under adversarial noise bounded by signal-to-noise ratio) and its invariance
  under nonzero scaling.
- Bilipschitz maps on `ℝ^M / {±1}` (`Papers.«arxiv-1302.4618».IsBilipschitzPhase`), closedness of
  their range, and stability of the project-and-invert estimator (`2 * β / α`).
- Failure of any Hölder continuity condition for the quadratic intensity map
  `intensityQuotientReal`.
- Exact upper Lipschitz constant `‖analysisContinuousMap Φ‖` for the amplitude map
  `sqrtIntensityQuotientReal`.
- Subframe Gram matrices `subframeGramSym`, the `σ`-strong complement property
  `IsStrongComplementProperty`, the lower Lipschitz constant `lowerLipschitzSqrtIntensity`, the
  optimal SCP constant `maxStrongComplementConst`, and the bounds `σ ≤ α ≤ √2 * σ`.
  (The self-localized finite frame example is formalized in
  `Papers.«arxiv-1302.4618».SelfLocalizedFrame`.)

## Main declarations

* `Papers.«arxiv-1302.4618».IsWorstCaseStable`,
  `Papers.«arxiv-1302.4618».isWorstCaseStable_smul_iff`.
* `Papers.«arxiv-1302.4618».IsBilipschitzPhase`,
  `Papers.«arxiv-1302.4618».isClosed_range_of_isBilipschitzPhase`,
  `Papers.«arxiv-1302.4618».isWorstCaseStable_of_isBilipschitzPhase`.
* `Papers.«arxiv-1302.4618».holder_ratio_intensityQuotientReal`,
  `Papers.«arxiv-1302.4618».not_holder_intensityQuotientReal`.
* `Papers.«arxiv-1302.4618».norm_sqrtIntensityQuotientReal_sub_le`,
  `Papers.«arxiv-1302.4618».exists_norm_sqrtIntensityQuotientReal_eq`,
  `Papers.«arxiv-1302.4618».isLeast_upperLipschitz_sqrtIntensityQuotientReal`.
* `Papers.«arxiv-1302.4618».subframeGramSym`,
  `Papers.«arxiv-1302.4618».dotProduct_subframeGramSym_mulVec`,
  `Papers.«arxiv-1302.4618».wishartMinEigenvalue_subframeGramSym_mono`,
  `Papers.«arxiv-1302.4618».wishartMinEigenvalue_subframeGramSym_eq_zero_of_card_lt`.
* `Papers.«arxiv-1302.4618».IsStrongComplementProperty`,
  `Papers.«arxiv-1302.4618».lowerLipschitzSqrtIntensity`,
  `Papers.«arxiv-1302.4618».maxStrongComplementConst`,
  `Papers.«arxiv-1302.4618».isGreatest_lowerLipschitzSqrtIntensity`,
  `Papers.«arxiv-1302.4618».isGreatest_maxStrongComplementConst`,
  `Papers.«arxiv-1302.4618».maxStrongComplementConst_le_lowerLipschitzSqrtIntensity`,
  `Papers.«arxiv-1302.4618».lowerLipschitzSqrtIntensity_le_sqrt_two_mul_maxStrongComplementConst`,
  `Papers.«arxiv-1302.4618».lowerLipschitzSqrtIntensity_bounds`,
`Papers.«arxiv-1302.4618».isWorstCaseStable_sqrtIntensityQuotientReal_of_isStrongComplementProperty`
  (worst-case stability from `σ`-SCP).

## Source correspondence

* `stability_acha_2013_10_11_mixon.tex` (Section 3.1):
  - `\label{definition.worst-case stability}`: `IsWorstCaseStable`,
    `isWorstCaseStable_smul_iff`.
  - `\label{thm.bilipschitz}`: `IsBilipschitzPhase`, `isClosed_range_of_isBilipschitzPhase`,
    `isWorstCaseStable_of_isBilipschitzPhase`.
  - Failure of Hölder continuity for `𝒜`: `holder_ratio_intensityQuotientReal`,
    `not_holder_intensityQuotientReal`.
  - `\label{lemma.beta expression}`: `norm_sqrtIntensityQuotientReal_sub_le`,
    `exists_norm_sqrtIntensityQuotientReal_eq`,
    `isLeast_upperLipschitz_sqrtIntensityQuotientReal`.
  - `σ`-SCP and `\label{thm.bounding alpha}`: `IsStrongComplementProperty`,
    `maxStrongComplementConst_le_lowerLipschitzSqrtIntensity`,
    `lowerLipschitzSqrtIntensity_le_sqrt_two_mul_maxStrongComplementConst`,
    `lowerLipschitzSqrtIntensity_bounds`,
    `isWorstCaseStable_sqrtIntensityQuotientReal_of_isStrongComplementProperty`.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace RealInnerProductSpace Matrix Topology

namespace Papers.arxiv_1302_4618

private lemma exists_mkRealPhase {M : ℕ} (x : RealPhaseQuotient M) :
    ∃ u : EuclideanSpace ℝ (Fin M), mkRealPhase u = x :=
  Quotient.inductionOn' x fun u ↦ ⟨u, by rw [mkRealPhase_def]⟩

/-! ### Definition of Worst-Case Stability and Scale Invariance -/

section WorstCaseStabilityDef

/-- A measurement map `f : ℝ^M / {±1} → ℝ^N` is `C`-worst-case stable if for every `snr > 0`
there exists a reconstruction estimator `g : ℝ^N → ℝ^M / {±1}` whose relative error under any
adversarial noise `z` satisfying `‖z‖² ≤ ‖f x‖² / snr` is at most `C / √snr`. -/
def IsWorstCaseStable {M N : ℕ} (C : ℝ)
    (f : RealPhaseQuotient M → EuclideanSpace ℝ (Fin N)) : Prop :=
  ∀ snr : ℝ, 0 < snr →
    ∃ g : EuclideanSpace ℝ (Fin N) → RealPhaseQuotient M,
      ∀ (x : RealPhaseQuotient M), x ≠ 0 →
        ∀ (z : EuclideanSpace ℝ (Fin N)), ‖z‖ ^ 2 ≤ ‖f x‖ ^ 2 / snr →
          dist (g (f x + z)) x / normRealPhase x ≤ C / Real.sqrt snr

/-- Definitional unfolding of `IsWorstCaseStable`. -/
theorem isWorstCaseStable_def {M N : ℕ} (C : ℝ)
    (f : RealPhaseQuotient M → EuclideanSpace ℝ (Fin N)) :
    IsWorstCaseStable C f =
      ∀ snr : ℝ, 0 < snr →
        ∃ g : EuclideanSpace ℝ (Fin N) → RealPhaseQuotient M,
          ∀ (x : RealPhaseQuotient M), x ≠ 0 →
            ∀ (z : EuclideanSpace ℝ (Fin N)), ‖z‖ ^ 2 ≤ ‖f x‖ ^ 2 / snr →
              dist (g (f x + z)) x / normRealPhase x ≤ C / Real.sqrt snr := by
  rfl

private lemma isWorstCaseStable_smul_of_isWorstCaseStable {M N : ℕ} {C c : ℝ} (hc : c ≠ 0)
    {f : RealPhaseQuotient M → EuclideanSpace ℝ (Fin N)} (hf : IsWorstCaseStable C f) :
    IsWorstCaseStable C (fun x ↦ c • f x) := by
  intro snr hsnr
  obtain ⟨g, hg⟩ := hf snr hsnr
  refine ⟨fun y ↦ g (c⁻¹ • y), fun x hx z hz ↦ ?_⟩
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hz' : ‖c⁻¹ • z‖ ^ 2 ≤ ‖f x‖ ^ 2 / snr := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, mul_pow, inv_pow, sq_abs]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hz
    have hdiv : (c ^ 2)⁻¹ * ‖z‖ ^ 2 ≤ (c ^ 2)⁻¹ * (c ^ 2 * ‖f x‖ ^ 2 / snr) :=
      mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hc2.le)
    refine hdiv.trans_eq ?_
    field_simp [hc]
  have hrec : c⁻¹ • (c • f x + z) = f x + c⁻¹ • z := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul]
  dsimp only
  rw [hrec]
  exact hg x hx (c⁻¹ • z) hz'

/-- Worst-case `C`-stability is invariant under scaling the measurement map by any nonzero real
scalar. -/
theorem isWorstCaseStable_smul_iff {M N : ℕ} {C c : ℝ} (hc : c ≠ 0)
    (f : RealPhaseQuotient M → EuclideanSpace ℝ (Fin N)) :
    IsWorstCaseStable C (fun x ↦ c • f x) ↔ IsWorstCaseStable C f := by
  constructor
  · intro hcf
    have hfinv := isWorstCaseStable_smul_of_isWorstCaseStable (inv_ne_zero hc) hcf
    have heq : (fun x ↦ c⁻¹ • (c • f x)) = f := by
      funext x
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    rwa [heq] at hfinv
  · exact isWorstCaseStable_smul_of_isWorstCaseStable hc

end WorstCaseStabilityDef

/-! ### Bilipschitz Maps and Stability of Project-and-Invert -/

section BilipschitzStability

/-- A map `f : ℝ^M / {±1} → ℝ^N` is `(α, β)`-bilipschitz if `0 < α ≤ β` and
`α * d(x, y) ≤ ‖f x - f y‖ ≤ β * d(x, y)` for all `x, y`. -/
def IsBilipschitzPhase {M N : ℕ} (α β : ℝ)
    (f : RealPhaseQuotient M → EuclideanSpace ℝ (Fin N)) : Prop :=
  0 < α ∧ α ≤ β ∧
    ∀ x y : RealPhaseQuotient M, α * dist x y ≤ ‖f x - f y‖ ∧ ‖f x - f y‖ ≤ β * dist x y

/-- Definitional unfolding of `IsBilipschitzPhase`. -/
theorem isBilipschitzPhase_def {M N : ℕ} (α β : ℝ)
    (f : RealPhaseQuotient M → EuclideanSpace ℝ (Fin N)) :
    IsBilipschitzPhase α β f =
      (0 < α ∧ α ≤ β ∧
        ∀ x y : RealPhaseQuotient M,
          α * dist x y ≤ ‖f x - f y‖ ∧ ‖f x - f y‖ ≤ β * dist x y) := by
  rfl

/-- The range of any bilipschitz map `f : ℝ^M / {±1} → ℝ^N` is closed in `ℝ^N`. -/
theorem isClosed_range_of_isBilipschitzPhase {M N : ℕ} {α β : ℝ}
    {f : RealPhaseQuotient M → EuclideanSpace ℝ (Fin N)}
    (hbi : IsBilipschitzPhase α β f) :
    IsClosed (Set.range f) := by
  rcases hbi with ⟨hα, hαβ, hlip⟩
  refine isSeqClosed_iff_isClosed.mp fun u y hu_mem hy_lim ↦ ?_
  choose x hx using fun k ↦ hu_mem k
  have hu_eq : u = fun k ↦ f (x k) := funext fun k ↦ (hx k).symm
  have hfcau : CauchySeq (fun k ↦ f (x k)) := by
    rw [← hu_eq]
    exact hy_lim.cauchySeq
  have hxcau : CauchySeq x := by
    rw [Metric.cauchySeq_iff] at hfcau ⊢
    intro ε hε
    obtain ⟨K, hK⟩ := hfcau (α * ε) (mul_pos hα hε)
    refine ⟨K, fun m hm n hn ↦ ?_⟩
    have hdist : dist (f (x m)) (f (x n)) < α * ε := hK m hm n hn
    rw [dist_eq_norm] at hdist
    have hlow := (hlip (x m) (x n)).1
    nlinarith
  choose z hz using fun k ↦ exists_mkRealPhase (x k)
  have hbdd : ∃ B : ℝ, ∀ k : ℕ, dist (x k) (x 0) ≤ B := by
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hxcau 1 one_pos
    let s : Finset ℝ := (Finset.range (K + 1)).image fun i ↦ dist (x i) (x 0)
    have hs : s.Nonempty :=
      ⟨dist (x 0) (x 0), Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.succ_pos K))⟩
    refine ⟨s.max' hs + 1 + dist (x K) (x 0), fun k ↦ ?_⟩
    rcases lt_or_ge k K with hk | hk
    · have hle : dist (x k) (x 0) ≤ s.max' hs :=
        Finset.le_max' s _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_lt hk)))
      linarith [dist_nonneg (x := x K) (y := x 0)]
    · have hkK : dist (x k) (x K) < 1 := hK k hk K le_rfl
      have htri : dist (x k) (x 0) ≤ dist (x k) (x K) + dist (x K) (x 0) := dist_triangle _ _ _
      have h0 : 0 ≤ s.max' hs := by
        have hmem : dist (x 0) (x 0) ∈ s :=
          Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.succ_pos K))
        simpa using Finset.le_max' s _ hmem
      linarith
  obtain ⟨B, hB⟩ := hbdd
  let R : ℝ := B + dist (x 0) 0
  have hz_mem : ∀ k : ℕ, z k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin M)) R := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm : ‖z k‖ = dist (x k) 0 := by
      rw [← normRealPhase_mk (z k), hz k, normRealPhase_eq_dist_zero]
    rw [hnorm]
    calc
      dist (x k) 0 ≤ dist (x k) (x 0) + dist (x 0) 0 := dist_triangle _ _ _
      _ ≤ B + dist (x 0) 0 := by linarith [hB k]
  obtain ⟨z₀, -, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin M)) R).tendsto_subseq hz_mem
  have hx_sub_lim : ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, dist (x (φ k)) (mkRealPhase z₀) < ε := by
    rw [Metric.tendsto_atTop] at hφ_lim
    intro ε hε
    obtain ⟨K, hK⟩ := hφ_lim ε hε
    refine ⟨K, fun k hk ↦ ?_⟩
    have hzk : dist (z (φ k)) z₀ < ε := hK k hk
    rw [dist_eq_norm] at hzk
    have hle : dist (x (φ k)) (mkRealPhase z₀) ≤ ‖z (φ k) - z₀‖ := by
      rw [← hz (φ k), dist_mkRealPhase_eq]
      exact min_le_left _ _
    exact hle.trans_lt hzk
  have hx_dist_lim : ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, dist (x k) (mkRealPhase z₀) < ε := by
    intro ε hε
    obtain ⟨K₁, hK₁⟩ := Metric.cauchySeq_iff.mp hxcau (ε / 2) (half_pos hε)
    obtain ⟨K₂, hK₂⟩ := hx_sub_lim (ε / 2) (half_pos hε)
    let K : ℕ := max K₁ K₂
    refine ⟨K, fun k hk ↦ ?_⟩
    have hK_ge : K ≤ φ K := hφ_mono.id_le K
    have h1 : dist (x k) (x (φ K)) < ε / 2 :=
      hK₁ k (le_trans (le_max_left _ _) hk) (φ K) (le_trans (le_max_left _ _) hK_ge)
    have h2 : dist (x (φ K)) (mkRealPhase z₀) < ε / 2 :=
      hK₂ K (le_max_right _ _)
    calc
      dist (x k) (mkRealPhase z₀)
        ≤ dist (x k) (x (φ K)) + dist (x (φ K)) (mkRealPhase z₀) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  have hfx_lim : Filter.Tendsto (fun k ↦ f (x k)) Filter.atTop (𝓝 (f (mkRealPhase z₀))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hβ_pos : 0 < β := hα.trans_le hαβ
    obtain ⟨K, hK⟩ := hx_dist_lim (ε / β) (div_pos hε hβ_pos)
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [dist_eq_norm]
    calc
      ‖f (x k) - f (mkRealPhase z₀)‖ ≤ β * dist (x k) (mkRealPhase z₀) :=
        (hlip (x k) (mkRealPhase z₀)).2
      _ < β * (ε / β) := mul_lt_mul_of_pos_left (hK k hk) hβ_pos
      _ = ε := mul_div_cancel₀ ε hβ_pos.ne'
  rw [hu_eq] at hy_lim
  exact ⟨mkRealPhase z₀, (tendsto_nhds_unique hy_lim hfx_lim).symm⟩

/-- Every `(α, β)`-bilipschitz map `f : ℝ^M / {±1} → ℝ^N` with `f 0 = 0` is `(2 * β / α)`-stable
via the project-and-invert estimator. -/
theorem isWorstCaseStable_of_isBilipschitzPhase {M N : ℕ} {α β : ℝ}
    {f : RealPhaseQuotient M → EuclideanSpace ℝ (Fin N)}
    (hbi : IsBilipschitzPhase α β f) (hf0 : f 0 = 0) :
    IsWorstCaseStable (2 * β / α) f := by
  have hclosed : IsClosed (Set.range f) := isClosed_range_of_isBilipschitzPhase hbi
  rcases hbi with ⟨hα, _, hlip⟩
  have hne : (Set.range f).Nonempty := ⟨f 0, 0, rfl⟩
  intro snr hsnr
  choose P hPrange hPdist using fun y : EuclideanSpace ℝ (Fin N) ↦
    hclosed.exists_infDist_eq_dist hne y
  let g : EuclideanSpace ℝ (Fin N) → RealPhaseQuotient M := fun y ↦ (hPrange y).choose
  have hfg : ∀ y, f (g y) = P y := fun y ↦ (hPrange y).choose_spec
  refine ⟨g, fun x hx z hz ↦ ?_⟩
  have hnorm_pos : 0 < normRealPhase x := normRealPhase_pos_iff.mpr hx
  have hP_proj : dist (P (f x + z)) (f x + z) ≤ ‖z‖ := by
    rw [dist_comm, ← hPdist (f x + z)]
    have hle : Metric.infDist (f x + z) (Set.range f) ≤ dist (f x + z) (f x) :=
      Metric.infDist_le_dist_of_mem ⟨x, rfl⟩
    simpa [dist_eq_norm] using hle
  have hP_tri : ‖P (f x + z) - f x‖ ≤ 2 * ‖z‖ := by
    rw [← dist_eq_norm]
    calc
      dist (P (f x + z)) (f x) ≤ dist (P (f x + z)) (f x + z) + dist (f x + z) (f x) :=
        dist_triangle _ _ _
      _ ≤ ‖z‖ + ‖z‖ := add_le_add hP_proj (by simp [dist_eq_norm])
      _ = 2 * ‖z‖ := by ring
  have hdist_le : dist (g (f x + z)) x ≤ 2 * ‖z‖ / α := by
    have hlow : α * dist (g (f x + z)) x ≤ ‖f (g (f x + z)) - f x‖ :=
      (hlip (g (f x + z)) x).1
    rw [hfg] at hlow
    exact (le_div_iff₀ hα).mpr (by rw [mul_comm]; exact hlow.trans hP_tri)
  have hsqrt_pos : 0 < Real.sqrt snr := Real.sqrt_pos.mpr hsnr
  have hz_le : ‖z‖ ≤ ‖f x‖ / Real.sqrt snr := by
    have hsq : ‖z‖ ^ 2 ≤ (‖f x‖ / Real.sqrt snr) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hsnr.le]
      exact hz
    exact le_of_sq_le_sq hsq (div_nonneg (norm_nonneg _) hsqrt_pos.le)
  have hfx_le : ‖f x‖ ≤ β * normRealPhase x := by
    have hup := (hlip x 0).2
    rwa [hf0, sub_zero, ← normRealPhase_eq_dist_zero] at hup
  have hmain : dist (g (f x + z)) x ≤ (2 * β / α) * normRealPhase x / Real.sqrt snr := by
    calc
      dist (g (f x + z)) x ≤ 2 * ‖z‖ / α := hdist_le
      _ ≤ 2 * (‖f x‖ / Real.sqrt snr) / α := by gcongr
      _ ≤ 2 * ((β * normRealPhase x) / Real.sqrt snr) / α := by gcongr
      _ = (2 * β / α) * normRealPhase x / Real.sqrt snr := by ring
  rw [div_le_iff₀ hnorm_pos]
  calc
    dist (g (f x + z)) x ≤ (2 * β / α) * normRealPhase x / Real.sqrt snr := hmain
    _ = (2 * β / α) / Real.sqrt snr * normRealPhase x := by ring

end BilipschitzStability

/-! ### Failure of Hölder Continuity for `intensityQuotientReal` -/

section NonHolderIntensity

private lemma dist_mkRealPhase_add_one_smul {M : ℕ} (C : ℝ) (hC : 0 < C)
    (v : EuclideanSpace ℝ (Fin M)) :
    dist (mkRealPhase ((C + 1) • v)) (mkRealPhase v) = C * ‖v‖ := by
  rw [dist_mkRealPhase_eq]
  have hsub : (C + 1) • v - v = C • v := by
    rw [add_smul, one_smul, add_sub_cancel_right]
  have hadd : (C + 1) • v + v = (C + 2) • v := by
    calc
      (C + 1) • v + v = (C + 1) • v + (1 : ℝ) • v := by rw [one_smul]
      _ = (C + 1 + 1) • v := (add_smul _ _ _).symm
      _ = (C + 2) • v := by rw [add_assoc]; norm_num
  rw [hsub, hadd, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hC, abs_of_pos (by linarith)]
  exact min_eq_left (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v))

/-- Exact Hölder ratio identity along a measurement vector `Φ n ≠ 0`, showing that
`intensityQuotientReal Φ` cannot satisfy any Hölder bound. -/
theorem holder_ratio_intensityQuotientReal {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) (n : Fin N) (hn : Φ n ≠ 0)
    {C α : ℝ} (hC : 0 < C) (hα : 0 ≤ α) :
    ‖intensityQuotientReal Φ (mkRealPhase ((C + 1) • Φ n)) -
        intensityQuotientReal Φ (mkRealPhase (Φ n))‖ /
      (dist (mkRealPhase ((C + 1) • Φ n)) (mkRealPhase (Φ n))) ^ α =
      (((C + 1) ^ 2 - 1) / C ^ α) * (‖intensityMap Φ (Φ n)‖ / ‖Φ n‖ ^ α) := by
  have hΦpos : 0 < ‖Φ n‖ := norm_pos_iff.mpr hn
  have hdist := dist_mkRealPhase_add_one_smul C hC (Φ n)
  have hnum :
      ‖intensityQuotientReal Φ (mkRealPhase ((C + 1) • Φ n)) -
          intensityQuotientReal Φ (mkRealPhase (Φ n))‖ =
        ((C + 1) ^ 2 - 1) * ‖intensityMap Φ (Φ n)‖ := by
    rw [intensityQuotientReal_mk, intensityQuotientReal_mk, intensityMap_smul,
      Real.norm_eq_abs, sq_abs]
    have hdiff : ((C + 1) ^ 2) • intensityMap Φ (Φ n) - intensityMap Φ (Φ n) =
        ((C + 1) ^ 2 - 1) • intensityMap Φ (Φ n) := by
      rw [sub_smul, one_smul]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by nlinarith)]
  rw [hdist, hnum]
  rcases eq_or_lt_of_le hα with rfl | _
  · simp only [Real.rpow_zero, div_one]
  · rw [Real.mul_rpow hC.le hΦpos.le]
    have hCpow : C ^ α ≠ 0 := (Real.rpow_pos_of_pos hC α).ne'
    have hΦpow : ‖Φ n‖ ^ α ≠ 0 := (Real.rpow_pos_of_pos hΦpos α).ne'
    field_simp [hCpow, hΦpow]

/-- If `Φ` has at least one nonzero vector, then `intensityQuotientReal Φ` fails every Hölder
condition of exponent `α ≥ 0`. -/
theorem not_holder_intensityQuotientReal {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) {α : ℝ} (hα : 0 ≤ α) (L : ℝ)
    (hΦ : ∃ n : Fin N, Φ n ≠ 0) :
    ¬ ∀ x y : RealPhaseQuotient M,
      ‖intensityQuotientReal Φ x - intensityQuotientReal Φ y‖ ≤ L * (dist x y) ^ α := by
  intro hhold
  obtain ⟨n, hn⟩ := hΦ
  have hΦpos : 0 < ‖Φ n‖ := norm_pos_iff.mpr hn
  have hImap : 0 < ‖intensityMap Φ (Φ n)‖ := by
    have hcomp : |intensityMap Φ (Φ n) n| ≤ ‖intensityMap Φ (Φ n)‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (intensityMap Φ (Φ n)) n
    have hval : intensityMap Φ (Φ n) n = ‖Φ n‖ ^ 4 := by
      rw [intensityMap_apply, real_inner_self_eq_norm_sq, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg _)]
      ring
    rw [hval, abs_of_nonneg (by positivity)] at hcomp
    exact lt_of_lt_of_le (pow_pos hΦpos 4) hcomp
  let K : ℝ := ‖intensityMap Φ (Φ n)‖ / ‖Φ n‖ ^ α
  have hK : 0 < K := div_pos hImap (Real.rpow_pos_of_pos hΦpos α)
  have hbound : ∀ C : ℝ, 0 < C → (((C + 1) ^ 2 - 1) / C ^ α) * K ≤ L := by
    intro C hC
    have hratio := holder_ratio_intensityQuotientReal Φ n hn hC hα
    have hxy := hhold (mkRealPhase ((C + 1) • Φ n)) (mkRealPhase (Φ n))
    have hdist_pos : 0 < dist (mkRealPhase ((C + 1) • Φ n)) (mkRealPhase (Φ n)) := by
      rw [dist_mkRealPhase_add_one_smul C hC (Φ n)]
      exact mul_pos hC hΦpos
    have hdpow : 0 < (dist (mkRealPhase ((C + 1) • Φ n)) (mkRealPhase (Φ n))) ^ α :=
      Real.rpow_pos_of_pos hdist_pos α
    rw [← hratio]
    exact (div_le_iff₀ hdpow).mpr hxy
  rcases le_or_gt α 1 with hα1 | hα1
  · let C : ℝ := max 1 (L / K)
    have hC1 : 1 ≤ C := le_max_left _ _
    have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC1
    have hCpow : C ^ α ≤ C := by
      calc
        C ^ α ≤ C ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hC1 hα1
        _ = C := Real.rpow_one C
    have h1 : C + 2 ≤ ((C + 1) ^ 2 - 1) / C ^ α := by
      have hdiv : (C * (C + 2)) / C ≤ (C * (C + 2)) / C ^ α :=
        div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hC0 α) hCpow
      have halg : (C + 1) ^ 2 - 1 = C * (C + 2) := by ring
      rw [halg]
      calc
        C + 2 = (C * (C + 2)) / C := by field_simp [hC0.ne']
        _ ≤ (C * (C + 2)) / C ^ α := hdiv
    have h2 : L < (C + 2) * K := by
      have hLK : L / K ≤ C := le_max_right _ _
      nlinarith [(div_le_iff₀ hK).mp hLK]
    have h3 : (C + 2) * K ≤ L :=
      (mul_le_mul_of_nonneg_right h1 hK.le).trans (hbound C hC0)
    linarith
  · have hα_pos : 0 < α - 1 := sub_pos.mpr hα1
    let M : ℝ := max 1 (L / (2 * K) + 1)
    have hM1 : 1 ≤ M := le_max_left _ _
    have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM1
    let T : ℝ := M ^ (α - 1)⁻¹
    have hT1 : 1 ≤ T := Real.one_le_rpow hM1 (inv_nonneg.mpr hα_pos.le)
    have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one hT1
    let C : ℝ := T⁻¹
    have hC0 : 0 < C := inv_pos.mpr hT0
    have hC_pow : C ^ α = C * M⁻¹ := by
      rw [show α = 1 + (α - 1) by ring, Real.rpow_add hC0, Real.rpow_one]
      congr 1
      dsimp [C, T]
      rw [Real.inv_rpow hT0.le, ← Real.rpow_mul hM0.le, inv_mul_cancel₀ hα_pos.ne',
        Real.rpow_one]
    have hval : (((C + 1) ^ 2 - 1) / C ^ α) * K = (C + 2) * M * K := by
      rw [hC_pow, show (C + 1) ^ 2 - 1 = C * (C + 2) by ring]
      field_simp [hC0.ne', hM0.ne']
    have hbig : L < (C + 2) * M * K := by
      have hLM : L / (2 * K) + 1 ≤ M := le_max_right _ _
      have h2M : 2 * M < (C + 2) * M := by nlinarith
      have hLM2 : L < 2 * M * K := by
        have h1 : L + 2 * K ≤ 2 * K * M := by
          have := mul_le_mul_of_nonneg_left hLM (by positivity : 0 ≤ 2 * K)
          have hK' : 2 * K * (L / (2 * K) + 1) = L + 2 * K := by field_simp [hK.ne']
          linarith
        linarith
      nlinarith
    linarith [hbound C hC0]

end NonHolderIntensity

/-! ### Upper Lipschitz Constant of `sqrtIntensityQuotientReal` -/

section UpperLipschitzSqrtIntensity

/-- Upper Lipschitz bound for `sqrtIntensityQuotientReal Φ` with constant
`‖analysisContinuousMap Φ‖`. -/
theorem norm_sqrtIntensityQuotientReal_sub_le {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) (x y : RealPhaseQuotient M) :
    ‖sqrtIntensityQuotientReal Φ x - sqrtIntensityQuotientReal Φ y‖ ≤
      ‖analysisContinuousMap Φ‖ * dist x y := by
  obtain ⟨u, rfl⟩ := exists_mkRealPhase x
  obtain ⟨v, rfl⟩ := exists_mkRealPhase y
  rw [sqrtIntensityQuotientReal_mk, sqrtIntensityQuotientReal_mk, dist_mkRealPhase_eq]
  have hbound : ∀ s ∈ ({u - v, u + v} : Set (EuclideanSpace ℝ (Fin M))),
      ‖sqrtIntensityMap Φ u - sqrtIntensityMap Φ v‖ ≤ ‖analysisContinuousMap Φ‖ * ‖s‖ := by
    intro s hs
    have hsq : ‖sqrtIntensityMap Φ u - sqrtIntensityMap Φ v‖ ^ 2 ≤
        ‖analysisContinuousMap Φ s‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      simp only [PiLp.sub_apply, sqrtIntensityMap_apply, analysisContinuousMap_apply,
        Real.norm_eq_abs, sq_abs]
      rcases hs with rfl | rfl
      · rw [inner_sub_right]
        exact sq_le_sq.mpr (abs_abs_sub_abs_le_abs_sub _ _)
      · rw [inner_add_right]
        have h1 : |(|⟪Φ n, u⟫_ℝ| - |⟪Φ n, v⟫_ℝ|)| ≤ |⟪Φ n, u⟫_ℝ + ⟪Φ n, v⟫_ℝ| := by
          simpa [sub_neg_eq_add, abs_neg] using
            abs_abs_sub_abs_le_abs_sub (⟪Φ n, u⟫_ℝ) (-⟪Φ n, v⟫_ℝ)
        exact sq_le_sq.mpr h1
    have hnorm_le : ‖sqrtIntensityMap Φ u - sqrtIntensityMap Φ v‖ ≤
        ‖analysisContinuousMap Φ s‖ :=
      le_of_sq_le_sq hsq (norm_nonneg _)
    exact hnorm_le.trans ((analysisContinuousMap Φ).le_opNorm s)
  have h1 := hbound (u - v) (by simp)
  have h2 := hbound (u + v) (by simp)
  rw [mul_min_of_nonneg _ _ (norm_nonneg _)]
  exact le_min h1 h2

/-- In positive dimension `1 ≤ M`, the upper Lipschitz bound `‖analysisContinuousMap Φ‖` of
`sqrtIntensityQuotientReal Φ` is attained on a nonzero point `(x, 0)`. -/
theorem exists_norm_sqrtIntensityQuotientReal_eq {M N : ℕ} (hM : 1 ≤ M)
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) :
    ∃ x : RealPhaseQuotient M, x ≠ 0 ∧
      ‖sqrtIntensityQuotientReal Φ x - sqrtIntensityQuotientReal Φ 0‖ =
        ‖analysisContinuousMap Φ‖ * dist x 0 := by
  let e₀ : EuclideanSpace ℝ (Fin M) := EuclideanSpace.single ⟨0, hM⟩ 1
  have he₀ : e₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin M)) 1 := by
    simp [e₀, PiLp.norm_single]
  have hcont : ContinuousOn (fun u : EuclideanSpace ℝ (Fin M) ↦ ‖analysisContinuousMap Φ u‖)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin M)) 1) :=
    (analysisContinuousMap Φ).continuous.norm.continuousOn
  obtain ⟨u₀, hu₀_mem, hu₀_max⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin M)) 1).exists_isMaxOn ⟨e₀, he₀⟩ hcont
  have hu₀_norm : ‖u₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu₀_mem
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    simp [h0] at hu₀_norm
  have hop_le : ‖analysisContinuousMap Φ‖ ≤ ‖analysisContinuousMap Φ u₀‖ := by
    refine (analysisContinuousMap Φ).opNorm_le_bound (norm_nonneg _) fun v ↦ ?_
    by_cases hv : v = 0
    · simp [hv]
    · have hv_mem : (‖v‖⁻¹ • v) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin M)) 1 := by
        simp [norm_smul, norm_ne_zero_iff.mpr hv]
      have hmax : ‖analysisContinuousMap Φ (‖v‖⁻¹ • v)‖ ≤ ‖analysisContinuousMap Φ u₀‖ :=
        hu₀_max hv_mem
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
        at hmax
      have hmul := mul_le_mul_of_nonneg_left hmax (norm_nonneg v)
      rwa [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_mul,
        mul_comm ‖v‖] at hmul
  have hop_eq : ‖analysisContinuousMap Φ u₀‖ = ‖analysisContinuousMap Φ‖ :=
    le_antisymm (by simpa [hu₀_norm] using (analysisContinuousMap Φ).le_opNorm u₀) hop_le
  refine ⟨mkRealPhase u₀, by simpa [mkRealPhase_eq_zero_iff] using hu₀_ne, ?_⟩
  rw [sqrtIntensityQuotientReal_mk, sqrtIntensityQuotientReal_zero, sub_zero,
    norm_sqrtIntensityMap_eq_norm_analysisContinuousMap, hop_eq,
    ← normRealPhase_eq_dist_zero, normRealPhase_mk, hu₀_norm, mul_one]

/-- In positive dimension `1 ≤ M`, `‖analysisContinuousMap Φ‖` is the least upper Lipschitz
constant for `sqrtIntensityQuotientReal Φ`. -/
theorem isLeast_upperLipschitz_sqrtIntensityQuotientReal {M N : ℕ} (hM : 1 ≤ M)
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) :
    IsLeast
      {β : ℝ | 0 ≤ β ∧ ∀ x y : RealPhaseQuotient M,
        ‖sqrtIntensityQuotientReal Φ x - sqrtIntensityQuotientReal Φ y‖ ≤ β * dist x y}
      ‖analysisContinuousMap Φ‖ := by
  refine ⟨⟨norm_nonneg _, norm_sqrtIntensityQuotientReal_sub_le Φ⟩, ?_⟩
  rintro β ⟨_, hβ⟩
  obtain ⟨x, hx0, hxeq⟩ := exists_norm_sqrtIntensityQuotientReal_eq hM Φ
  have hdist : 0 < dist x 0 := dist_pos.mpr hx0
  have hle : ‖analysisContinuousMap Φ‖ * dist x 0 ≤ β * dist x 0 := by
    rw [← hxeq]
    exact hβ x 0
  exact le_of_mul_le_mul_right hle hdist

end UpperLipschitzSqrtIntensity

/-! ### Strong Complement Property and Lower Lipschitz Bounds -/

section StrongComplementProperty

/-- Symmetric subframe Gram matrix `Φ_S Φ_S^* = ∑_{n ∈ S} φ_n φ_n^*` as an element of the real
symmetric matrix subspace. -/
def subframeGramSym {M N : ℕ} (Φ : Fin N → EuclideanSpace ℝ (Fin M)) (S : Finset (Fin N)) :
    selfAdjoint.submodule ℝ (Matrix (Fin M) (Fin M) ℝ) :=
  ⟨Matrix.of fun i j ↦ ∑ n ∈ S, Φ n i * Φ n j, by
    change (Matrix.of fun i j ↦ ∑ n ∈ S, Φ n i * Φ n j) ∈
      selfAdjoint (Matrix (Fin M) (Fin M) ℝ)
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
    ext i j
    simp [mul_comm]⟩

/-- Definitional unfolding of `subframeGramSym`. -/
theorem subframeGramSym_def {M N : ℕ} (Φ : Fin N → EuclideanSpace ℝ (Fin M))
    (S : Finset (Fin N)) :
    (subframeGramSym Φ S : Matrix (Fin M) (Fin M) ℝ) =
      Matrix.of fun i j ↦ ∑ n ∈ S, Φ n i * Φ n j := by
  rfl

@[simp, grind =]
theorem coe_subframeGramSym_apply {M N : ℕ} (Φ : Fin N → EuclideanSpace ℝ (Fin M))
    (S : Finset (Fin N)) (i j : Fin M) :
    (subframeGramSym Φ S : Matrix (Fin M) (Fin M) ℝ) i j = ∑ n ∈ S, Φ n i * Φ n j := by
  rfl

/-- Quadratic form identity `uᵀ (Φ_S Φ_S^*) u = ∑_{n ∈ S} ⟪φ_n, u⟫²`. -/
theorem dotProduct_subframeGramSym_mulVec {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) (S : Finset (Fin N))
    (u : EuclideanSpace ℝ (Fin M)) :
    dotProduct u.ofLp ((subframeGramSym Φ S : Matrix (Fin M) (Fin M) ℝ) *ᵥ u.ofLp) =
      ∑ n ∈ S, ⟪Φ n, u⟫_ℝ ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, coe_subframeGramSym_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  calc
    ∑ i : Fin M, u i * ∑ j : Fin M, (∑ n ∈ S, Φ n i * Φ n j) * u j
      = ∑ i : Fin M, ∑ j : Fin M, ∑ n ∈ S, (u i * Φ n i) * (u j * Φ n j) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        ring
    _ = ∑ i : Fin M, ∑ n ∈ S, ∑ j : Fin M, (u i * Φ n i) * (u j * Φ n j) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact Finset.sum_comm
    _ = ∑ n ∈ S, ∑ i : Fin M, ∑ j : Fin M, (u i * Φ n i) * (u j * Φ n j) :=
        Finset.sum_comm
    _ = ∑ n ∈ S, (∑ i : Fin M, u i * Φ n i) ^ 2 := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [sq, Finset.sum_mul_sum]

/-- The smallest eigenvalue of `Φ_S Φ_S^*` is nonnegative. -/
theorem wishartMinEigenvalue_subframeGramSym_nonneg {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) (S : Finset (Fin N)) :
    0 ≤ TauCeti.Probability.wishartMinEigenvalue (subframeGramSym Φ S) := by
  cases M with
  | zero => simp
  | succ m =>
    refine (TauCeti.Probability.le_wishartMinEigenvalue_iff (subframeGramSym Φ S) 0).mpr ?_
    intro x
    rw [zero_mul]
    let u : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 x
    have hu : dotProduct u.ofLp ((subframeGramSym Φ S : Matrix _ _ ℝ) *ᵥ u.ofLp) =
        ∑ n ∈ S, ⟪Φ n, u⟫_ℝ ^ 2 :=
      dotProduct_subframeGramSym_mulVec Φ S u
    rw [show x = u.ofLp from rfl, hu]
    exact Finset.sum_nonneg fun (n : Fin N) _ ↦ sq_nonneg (⟪Φ n, u⟫_ℝ)

/-- Monotonicity of `λ_min(Φ_S Φ_S^*)` with respect to subset inclusion `S ⊆ T`. -/
theorem wishartMinEigenvalue_subframeGramSym_mono {M N : ℕ} (hM : 1 ≤ M)
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) {S T : Finset (Fin N)} (hST : S ⊆ T) :
    TauCeti.Probability.wishartMinEigenvalue (subframeGramSym Φ S) ≤
      TauCeti.Probability.wishartMinEigenvalue (subframeGramSym Φ T) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  refine (TauCeti.Probability.le_wishartMinEigenvalue_iff (subframeGramSym Φ T) _).mpr fun x ↦ ?_
  let u : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 x
  have h1 := TauCeti.Probability.wishartMinEigenvalue_mul_dotProduct_le (subframeGramSym Φ S) x
  have h2 : dotProduct u.ofLp ((subframeGramSym Φ S : Matrix _ _ ℝ) *ᵥ u.ofLp) ≤
      dotProduct u.ofLp ((subframeGramSym Φ T : Matrix _ _ ℝ) *ᵥ u.ofLp) := by
    rw [dotProduct_subframeGramSym_mulVec, dotProduct_subframeGramSym_mulVec]
    exact Finset.sum_le_sum_of_subset_of_nonneg hST fun _ _ _ ↦ sq_nonneg _
  exact h1.trans (by simpa [u] using h2)

/-- Rank deficiency: if `S.card < M` in positive dimension `1 ≤ M`, then
`λ_min(Φ_S Φ_S^*) = 0`. -/
theorem wishartMinEigenvalue_subframeGramSym_eq_zero_of_card_lt {M N : ℕ} (hM : 1 ≤ M)
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) {S : Finset (Fin N)} (hS : S.card < M) :
    TauCeti.Probability.wishartMinEigenvalue (subframeGramSym Φ S) = 0 := by
  refine le_antisymm ?_ (wishartMinEigenvalue_subframeGramSym_nonneg Φ S)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin (m + 1))) :=
    Submodule.span ℝ ((S.image Φ : Finset _) : Set (EuclideanSpace ℝ (Fin (m + 1))))
  have hV_fin : Module.finrank ℝ V ≤ S.card := by
    refine (finrank_span_finset_le_card (S.image Φ)).trans ?_
    exact Finset.card_image_le
  have hV_ne_top : V ≠ ⊤ := by
    intro htop
    have hfr : Module.finrank ℝ V = m + 1 := by
      rw [htop, finrank_top, finrank_euclideanSpace_fin]
    omega
  have hV_orth_ne_bot : Vᗮ ≠ ⊥ := by
    intro hbot
    apply hV_ne_top
    calc
      V = Vᗮᗮ := (Submodule.orthogonal_orthogonal V).symm
      _ = (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin (m + 1))))ᗮ := by rw [hbot]
      _ = ⊤ := Submodule.bot_orthogonal_eq_top
  obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV_orth_ne_bot
  have hu_orth : ∀ n ∈ S, ⟪Φ n, u⟫_ℝ = 0 := fun n hn ↦
    (Submodule.mem_orthogonal V u).mp hu_mem (Φ n)
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem Φ hn)))
  have hquad : dotProduct u.ofLp ((subframeGramSym Φ S : Matrix _ _ ℝ) *ᵥ u.ofLp) = 0 := by
    rw [dotProduct_subframeGramSym_mulVec]
    exact Finset.sum_eq_zero fun n hn ↦ by rw [hu_orth n hn, sq, mul_zero]
  have hray := TauCeti.Probability.wishartMinEigenvalue_mul_dotProduct_le
    (subframeGramSym Φ S) u.ofLp
  rw [hquad] at hray
  have hdot_pos : 0 < dotProduct u.ofLp u.ofLp := by
    have hsq : dotProduct u.ofLp u.ofLp = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, sq]
    rw [hsq]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu_ne)
  exact nonpos_of_mul_nonpos_left hray hdot_pos

/-- A frame `Φ` satisfies the `σ`-strong complement property (`σ`-SCP) if for every subset
`S : Finset (Fin N)`, `max {λ_min(Φ_S Φ_S^*), λ_min(Φ_{Sᶜ} Φ_{Sᶜ}^*)} ≥ σ²`. -/
def IsStrongComplementProperty {M N : ℕ} (σ : ℝ)
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) : Prop :=
  ∀ S : Finset (Fin N),
    σ ^ 2 ≤ max (TauCeti.Probability.wishartMinEigenvalue (subframeGramSym Φ S))
      (TauCeti.Probability.wishartMinEigenvalue (subframeGramSym Φ Sᶜ))

/-- Definitional unfolding of `IsStrongComplementProperty`. -/
theorem isStrongComplementProperty_def {M N : ℕ} (σ : ℝ)
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) :
    IsStrongComplementProperty σ Φ =
      ∀ S : Finset (Fin N),
        σ ^ 2 ≤ max (TauCeti.Probability.wishartMinEigenvalue (subframeGramSym Φ S))
          (TauCeti.Probability.wishartMinEigenvalue (subframeGramSym Φ Sᶜ)) := by
  rfl

/-- The optimal lower Lipschitz constant `α` for `sqrtIntensityQuotientReal Φ`. -/
def lowerLipschitzSqrtIntensity {M N : ℕ} (Φ : Fin N → EuclideanSpace ℝ (Fin M)) : ℝ :=
  sSup {α : ℝ | ∀ x y : RealPhaseQuotient M,
    α * dist x y ≤ ‖sqrtIntensityQuotientReal Φ x - sqrtIntensityQuotientReal Φ y‖}

/-- Definitional unfolding of `lowerLipschitzSqrtIntensity`. -/
theorem lowerLipschitzSqrtIntensity_def {M N : ℕ} (Φ : Fin N → EuclideanSpace ℝ (Fin M)) :
    lowerLipschitzSqrtIntensity Φ =
      sSup {α : ℝ | ∀ x y : RealPhaseQuotient M,
        α * dist x y ≤ ‖sqrtIntensityQuotientReal Φ x - sqrtIntensityQuotientReal Φ y‖} := by
  rfl

/-- The largest scalar `σ ≥ 0` for which `Φ` satisfies the `σ`-strong complement property. -/
def maxStrongComplementConst {M N : ℕ} (Φ : Fin N → EuclideanSpace ℝ (Fin M)) : ℝ :=
  sSup {σ : ℝ | 0 ≤ σ ∧ IsStrongComplementProperty σ Φ}

/-- Definitional unfolding of `maxStrongComplementConst`. -/
theorem maxStrongComplementConst_def {M N : ℕ} (Φ : Fin N → EuclideanSpace ℝ (Fin M)) :
    maxStrongComplementConst Φ =
      sSup {σ : ℝ | 0 ≤ σ ∧ IsStrongComplementProperty σ Φ} := by
  rfl

/-- In positive dimension `1 ≤ M`, `lowerLipschitzSqrtIntensity Φ` is attained as the greatest
element of the set of lower Lipschitz constants for `sqrtIntensityQuotientReal Φ`. -/
theorem isGreatest_lowerLipschitzSqrtIntensity {M N : ℕ} (hM : 1 ≤ M)
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) :
    IsGreatest
      {α : ℝ | ∀ x y : RealPhaseQuotient M,
        α * dist x y ≤ ‖sqrtIntensityQuotientReal Φ x - sqrtIntensityQuotientReal Φ y‖}
      (lowerLipschitzSqrtIntensity Φ) := by
  let A : Set ℝ := {α : ℝ | ∀ x y : RealPhaseQuotient M,
    α * dist x y ≤ ‖sqrtIntensityQuotientReal Φ x - sqrtIntensityQuotientReal Φ y‖}
  have hne : A.Nonempty := ⟨0, fun x y ↦ by simp⟩
  have hbdd : BddAbove A := by
    refine ⟨‖analysisContinuousMap Φ‖, fun α hα ↦ ?_⟩
    let x₀ : RealPhaseQuotient M := mkRealPhase (EuclideanSpace.single ⟨0, hM⟩ 1)
    have hx₀ : x₀ ≠ 0 := by
      simp only [x₀, ne_eq, mkRealPhase_eq_zero_iff]
      intro h0
      have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin M) ↦ v ⟨0, hM⟩) h0
      simp at h00
    have hdist_pos : 0 < dist x₀ 0 := dist_pos.mpr hx₀
    have h1 := hα x₀ 0
    have h2 := norm_sqrtIntensityQuotientReal_sub_le Φ x₀ 0
    exact le_of_mul_le_mul_right (h1.trans h2) hdist_pos
  have hmem : lowerLipschitzSqrtIntensity Φ ∈ A := by
    intro x y
    rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist x y) with h0 | hpos
    · rw [← h0, mul_zero]
      exact norm_nonneg _
    · rw [← le_div_iff₀ hpos, lowerLipschitzSqrtIntensity_def]
      refine csSup_le hne fun α hα ↦ ?_
      exact (le_div_iff₀ hpos).mpr (hα x y)
  exact ⟨hmem, fun α hα ↦ le_csSup hbdd hα⟩

/-- In positive dimension `1 ≤ M`, `maxStrongComplementConst Φ` is attained as the greatest
nonnegative scalar satisfying `IsStrongComplementProperty σ Φ`. -/
theorem isGreatest_maxStrongComplementConst {M N : ℕ} (hM : 1 ≤ M)
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) :
    IsGreatest {σ : ℝ | 0 ≤ σ ∧ IsStrongComplementProperty σ Φ}
      (maxStrongComplementConst Φ) := by
  let μ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun S : Finset (Fin N) ↦
    max (TauCeti.Probability.wishartMinEigenvalue (subframeGramSym Φ S))
      (TauCeti.Probability.wishartMinEigenvalue (subframeGramSym Φ Sᶜ))
  have hμ_nonneg : 0 ≤ μ := by
    rw [Finset.le_inf'_iff]
    intro S _
    have hempty :
        TauCeti.Probability.wishartMinEigenvalue (subframeGramSym Φ ∅) = 0 :=
      wishartMinEigenvalue_subframeGramSym_eq_zero_of_card_lt hM Φ
        (by simp; omega)
    have hle : 0 ≤ TauCeti.Probability.wishartMinEigenvalue (subframeGramSym Φ S) := by
      rw [← hempty]
      exact wishartMinEigenvalue_subframeGramSym_mono hM Φ (Finset.empty_subset S)
    exact le_max_of_le_left hle
  have hset_eq : {σ : ℝ | 0 ≤ σ ∧ IsStrongComplementProperty σ Φ} = Set.Icc 0 (Real.sqrt μ) := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, isStrongComplementProperty_def]
    constructor
    · rintro ⟨hσ0, hσ⟩
      refine ⟨hσ0, ?_⟩
      have hsq : σ ^ 2 ≤ μ := (Finset.le_inf'_iff _ _).mpr fun S _ ↦ hσ S
      exact Real.le_sqrt_of_sq_le hsq
    · rintro ⟨hσ0, hσμ⟩
      refine ⟨hσ0, fun S ↦ ?_⟩
      have hsq : σ ^ 2 ≤ μ := by
        calc
          σ ^ 2 ≤ (Real.sqrt μ) ^ 2 := pow_le_pow_left₀ hσ0 hσμ 2
          _ = μ := Real.sq_sqrt hμ_nonneg
      exact hsq.trans (Finset.inf'_le _ (Finset.mem_univ S))
  have hsSup_eq : maxStrongComplementConst Φ = Real.sqrt μ := by
    rw [maxStrongComplementConst_def, hset_eq, csSup_Icc (Real.sqrt_nonneg μ)]
  rw [hset_eq, hsSup_eq]
  exact isGreatest_Icc (Real.sqrt_nonneg μ)

/-- Every `σ : ℝ` satisfying `IsStrongComplementProperty σ Φ` yields a lower Lipschitz bound `σ`
for `sqrtIntensityQuotientReal Φ` in positive dimension `1 ≤ M`. -/
theorem lower_lipschitz_sqrtIntensityQuotientReal_of_isStrongComplementProperty
    {M N : ℕ} (hM : 1 ≤ M) {σ : ℝ}
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) (hσ : IsStrongComplementProperty σ Φ)
    (x y : RealPhaseQuotient M) :
    σ * dist x y ≤ ‖sqrtIntensityQuotientReal Φ x - sqrtIntensityQuotientReal Φ y‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  obtain ⟨a, rfl⟩ := exists_mkRealPhase x
  obtain ⟨b, rfl⟩ := exists_mkRealPhase y
  rw [sqrtIntensityQuotientReal_mk, sqrtIntensityQuotientReal_mk, dist_mkRealPhase_eq]
  let S : Finset (Fin N) := Finset.univ.filter fun n ↦ ⟪Φ n, a⟫_ℝ * ⟪Φ n, b⟫_ℝ ≤ 0
  let u : EuclideanSpace ℝ (Fin (m + 1)) := a + b
  let v : EuclideanSpace ℝ (Fin (m + 1)) := a - b
  have hsplit : ‖sqrtIntensityMap Φ a - sqrtIntensityMap Φ b‖ ^ 2 =
      ∑ n ∈ S, ⟪Φ n, u⟫_ℝ ^ 2 + ∑ n ∈ Sᶜ, ⟪Φ n, v⟫_ℝ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcomp : ∀ n : Fin N,
        ‖(sqrtIntensityMap Φ a - sqrtIntensityMap Φ b) n‖ ^ 2 =
          (|⟪Φ n, a⟫_ℝ| - |⟪Φ n, b⟫_ℝ|) ^ 2 := fun n ↦ by
      simp [Real.norm_eq_abs, sq_abs]
    simp_rw [hcomp]
    rw [← Finset.sum_add_sum_compl S]
    congr 1
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hle : ⟪Φ n, a⟫_ℝ * ⟪Φ n, b⟫_ℝ ≤ 0 := (Finset.mem_filter.mp hn).2
      rw [inner_add_right, sub_sq, sq_abs, sq_abs, add_sq, mul_assoc,
        ← abs_mul, abs_of_nonpos hle]
      ring
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hgt : 0 < ⟪Φ n, a⟫_ℝ * ⟪Φ n, b⟫_ℝ := by
        simpa [S, Finset.mem_compl, Finset.mem_filter] using hn
      rw [inner_sub_right, sub_sq, sq_abs, sq_abs, sub_sq, mul_assoc,
        ← abs_mul, abs_of_pos hgt]
      ring
  have hS_ray : TauCeti.Probability.wishartMinEigenvalue (subframeGramSym Φ S) * ‖u‖ ^ 2 ≤
      ∑ n ∈ S, ⟪Φ n, u⟫_ℝ ^ 2 := by
    have hray := TauCeti.Probability.wishartMinEigenvalue_mul_dotProduct_le
      (subframeGramSym Φ S) u.ofLp
    have hu_norm : dotProduct u.ofLp u.ofLp = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, sq]
    rwa [hu_norm, dotProduct_subframeGramSym_mulVec] at hray
  have hSc_ray : TauCeti.Probability.wishartMinEigenvalue (subframeGramSym Φ Sᶜ) * ‖v‖ ^ 2 ≤
      ∑ n ∈ Sᶜ, ⟪Φ n, v⟫_ℝ ^ 2 := by
    have hray := TauCeti.Probability.wishartMinEigenvalue_mul_dotProduct_le
      (subframeGramSym Φ Sᶜ) v.ofLp
    have hv_norm : dotProduct v.ofLp v.ofLp = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, sq]
    rwa [hv_norm, dotProduct_subframeGramSym_mulVec] at hray
  have hS_nn : 0 ≤ TauCeti.Probability.wishartMinEigenvalue (subframeGramSym Φ S) :=
    wishartMinEigenvalue_subframeGramSym_nonneg Φ S
  have hSc_nn : 0 ≤ TauCeti.Probability.wishartMinEigenvalue (subframeGramSym Φ Sᶜ) :=
    wishartMinEigenvalue_subframeGramSym_nonneg Φ Sᶜ
  have hu_dist : (min ‖a - b‖ ‖a + b‖) ^ 2 ≤ ‖u‖ ^ 2 :=
    pow_le_pow_left₀ (le_min (norm_nonneg _) (norm_nonneg _)) (min_le_right _ _) 2
  have hv_dist : (min ‖a - b‖ ‖a + b‖) ^ 2 ≤ ‖v‖ ^ 2 :=
    pow_le_pow_left₀ (le_min (norm_nonneg _) (norm_nonneg _)) (min_le_left _ _) 2
  have hsq_le : (σ * min ‖a - b‖ ‖a + b‖) ^ 2 ≤
      ‖sqrtIntensityMap Φ a - sqrtIntensityMap Φ b‖ ^ 2 := by
    rw [hsplit, mul_pow]
    rcases le_max_iff.mp (hσ S) with hS | hSc
    · calc
        σ ^ 2 * (min ‖a - b‖ ‖a + b‖) ^ 2
          ≤ TauCeti.Probability.wishartMinEigenvalue (subframeGramSym Φ S) * ‖u‖ ^ 2 + 0 := by
            rw [add_zero]
            exact mul_le_mul hS hu_dist (sq_nonneg _) hS_nn
        _ ≤ ∑ n ∈ S, ⟪Φ n, u⟫_ℝ ^ 2 + ∑ n ∈ Sᶜ, ⟪Φ n, v⟫_ℝ ^ 2 :=
          add_le_add hS_ray (hSc_ray.trans' (mul_nonneg hSc_nn (sq_nonneg _)))
    · calc
        σ ^ 2 * (min ‖a - b‖ ‖a + b‖) ^ 2
          ≤ 0 + TauCeti.Probability.wishartMinEigenvalue (subframeGramSym Φ Sᶜ) * ‖v‖ ^ 2 := by
            rw [zero_add]
            exact mul_le_mul hSc hv_dist (sq_nonneg _) hSc_nn
        _ ≤ ∑ n ∈ S, ⟪Φ n, u⟫_ℝ ^ 2 + ∑ n ∈ Sᶜ, ⟪Φ n, v⟫_ℝ ^ 2 :=
          add_le_add (hS_ray.trans' (mul_nonneg hS_nn (sq_nonneg _))) hSc_ray
  exact le_of_sq_le_sq hsq_le (norm_nonneg _)

/-- Lower Lipschitz bound from the strong complement property:
`maxStrongComplementConst Φ ≤ lowerLipschitzSqrtIntensity Φ`. -/
theorem maxStrongComplementConst_le_lowerLipschitzSqrtIntensity {M N : ℕ} (hM : 1 ≤ M)
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) :
    maxStrongComplementConst Φ ≤ lowerLipschitzSqrtIntensity Φ := by
  have hmax := isGreatest_maxStrongComplementConst hM Φ
  have hlow := isGreatest_lowerLipschitzSqrtIntensity hM Φ
  exact hlow.2 (lower_lipschitz_sqrtIntensityQuotientReal_of_isStrongComplementProperty
    hM Φ hmax.1.2)

/-- Upper bound on the lower Lipschitz constant in terms of the optimal strong complement constant:
`lowerLipschitzSqrtIntensity Φ ≤ √2 * maxStrongComplementConst Φ`. -/
theorem lowerLipschitzSqrtIntensity_le_sqrt_two_mul_maxStrongComplementConst {M N : ℕ}
    (hM : 1 ≤ M) (Φ : Fin N → EuclideanSpace ℝ (Fin M)) :
    lowerLipschitzSqrtIntensity Φ ≤ Real.sqrt 2 * maxStrongComplementConst Φ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  have hmax := isGreatest_maxStrongComplementConst hM Φ
  have hlow := isGreatest_lowerLipschitzSqrtIntensity hM Φ
  set σ := maxStrongComplementConst Φ
  set α := lowerLipschitzSqrtIntensity Φ
  have hα0 : 0 ≤ α := hlow.2 fun x y ↦ by simp
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let δ : ℝ := ε / Real.sqrt 2
  have hδ : 0 < δ := div_pos hε (Real.sqrt_pos.mpr zero_lt_two)
  have hnot : ¬ IsStrongComplementProperty (σ + δ) Φ := by
    intro hscp
    have hle : σ + δ ≤ σ := hmax.2 ⟨add_nonneg hmax.1.1 hδ.le, hscp⟩
    linarith
  rw [isStrongComplementProperty_def] at hnot
  push Not at hnot
  obtain ⟨S, hS_max⟩ := hnot
  rcases max_lt_iff.mp hS_max with ⟨hS_lt, hSc_lt⟩
  obtain ⟨u₀, hu₀_unit, hu₀_eig⟩ :=
    TauCeti.Probability.exists_unit_eigenvector_wishartMinEigenvalue (subframeGramSym Φ S)
  obtain ⟨v₀, hv₀_unit, hv₀_eig⟩ :=
    TauCeti.Probability.exists_unit_eigenvector_wishartMinEigenvalue (subframeGramSym Φ Sᶜ)
  let u : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 u₀
  let v : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 v₀
  have hu_norm : ‖u‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
    simpa [u, dotProduct, sq] using hu₀_unit
  have hv_norm : ‖v‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
    simpa [v, dotProduct, sq] using hv₀_unit
  have hu_sum : ∑ n ∈ S, ⟪Φ n, u⟫_ℝ ^ 2 < (σ + δ) ^ 2 := by
    rw [← dotProduct_subframeGramSym_mulVec]
    change dotProduct u₀ ((subframeGramSym Φ S : Matrix _ _ ℝ) *ᵥ u₀) < (σ + δ) ^ 2
    rw [hu₀_eig, dotProduct_smul, smul_eq_mul, hu₀_unit, mul_one]
    exact hS_lt
  have hv_sum : ∑ n ∈ Sᶜ, ⟪Φ n, v⟫_ℝ ^ 2 < (σ + δ) ^ 2 := by
    rw [← dotProduct_subframeGramSym_mulVec]
    change dotProduct v₀ ((subframeGramSym Φ Sᶜ : Matrix _ _ ℝ) *ᵥ v₀) < (σ + δ) ^ 2
    rw [hv₀_eig, dotProduct_smul, smul_eq_mul, hv₀_unit, mul_one]
    exact hSc_lt
  let x : RealPhaseQuotient (m + 1) := mkRealPhase (u + v)
  let y : RealPhaseQuotient (m + 1) := mkRealPhase (u - v)
  have hdist : dist x y = 2 := by
    rw [dist_mkRealPhase_eq]
    have hsub : (u + v) - (u - v) = (2 : ℝ) • v := by
      rw [two_smul]
      abel
    have hadd : (u + v) + (u - v) = (2 : ℝ) • u := by
      rw [two_smul]
      abel
    rw [hsub, hadd, norm_smul, norm_smul, hu_norm, hv_norm, Real.norm_of_nonneg (by norm_num)]
    simp
  have hupper : ‖sqrtIntensityQuotientReal Φ x - sqrtIntensityQuotientReal Φ y‖ ^ 2 <
      8 * (σ + δ) ^ 2 := by
    rw [sqrtIntensityQuotientReal_mk, sqrtIntensityQuotientReal_mk, EuclideanSpace.norm_sq_eq]
    have hterm : ∀ n : Fin N,
        ‖(sqrtIntensityMap Φ (u + v) - sqrtIntensityMap Φ (u - v)) n‖ ^ 2 =
          (|⟪Φ n, u⟫_ℝ + ⟪Φ n, v⟫_ℝ| - |⟪Φ n, u⟫_ℝ - ⟪Φ n, v⟫_ℝ|) ^ 2 := fun n ↦ by
      simp [Real.norm_eq_abs, sq_abs, inner_add_right, inner_sub_right]
    simp_rw [hterm]
    rw [← Finset.sum_add_sum_compl S]
    have hS_bound : ∑ n ∈ S,
        (|⟪Φ n, u⟫_ℝ + ⟪Φ n, v⟫_ℝ| - |⟪Φ n, u⟫_ℝ - ⟪Φ n, v⟫_ℝ|) ^ 2 ≤
        4 * ∑ n ∈ S, ⟪Φ n, u⟫_ℝ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      have hab : |(|⟪Φ n, u⟫_ℝ + ⟪Φ n, v⟫_ℝ| - |⟪Φ n, u⟫_ℝ - ⟪Φ n, v⟫_ℝ|)| ≤
          |2 * ⟪Φ n, u⟫_ℝ| := by
        have h1 : |(|⟪Φ n, u⟫_ℝ + ⟪Φ n, v⟫_ℝ| - |⟪Φ n, v⟫_ℝ - ⟪Φ n, u⟫_ℝ|)| ≤
            |(⟪Φ n, u⟫_ℝ + ⟪Φ n, v⟫_ℝ) - (⟪Φ n, v⟫_ℝ - ⟪Φ n, u⟫_ℝ)| :=
          abs_abs_sub_abs_le_abs_sub _ _
        rwa [abs_sub_comm (⟪Φ n, v⟫_ℝ),
          show (⟪Φ n, u⟫_ℝ + ⟪Φ n, v⟫_ℝ) - (⟪Φ n, v⟫_ℝ - ⟪Φ n, u⟫_ℝ) = 2 * ⟪Φ n, u⟫_ℝ by ring]
          at h1
      have hsq := sq_le_sq.mpr hab
      simpa [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using hsq
    have hSc_bound : ∑ n ∈ Sᶜ,
        (|⟪Φ n, u⟫_ℝ + ⟪Φ n, v⟫_ℝ| - |⟪Φ n, u⟫_ℝ - ⟪Φ n, v⟫_ℝ|) ^ 2 ≤
        4 * ∑ n ∈ Sᶜ, ⟪Φ n, v⟫_ℝ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      have hab : |(|⟪Φ n, u⟫_ℝ + ⟪Φ n, v⟫_ℝ| - |⟪Φ n, u⟫_ℝ - ⟪Φ n, v⟫_ℝ|)| ≤
          |2 * ⟪Φ n, v⟫_ℝ| := by
        have h1 : |(|⟪Φ n, u⟫_ℝ + ⟪Φ n, v⟫_ℝ| - |⟪Φ n, u⟫_ℝ - ⟪Φ n, v⟫_ℝ|)| ≤
            |(⟪Φ n, u⟫_ℝ + ⟪Φ n, v⟫_ℝ) - (⟪Φ n, u⟫_ℝ - ⟪Φ n, v⟫_ℝ)| :=
          abs_abs_sub_abs_le_abs_sub _ _
        rwa [show (⟪Φ n, u⟫_ℝ + ⟪Φ n, v⟫_ℝ) - (⟪Φ n, u⟫_ℝ - ⟪Φ n, v⟫_ℝ) = 2 * ⟪Φ n, v⟫_ℝ by ring]
          at h1
      have hsq := sq_le_sq.mpr hab
      simpa [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using hsq
    linarith [hS_bound, hSc_bound, hu_sum, hv_sum]
  have hlower :
      (α * 2) ^ 2 ≤ ‖sqrtIntensityQuotientReal Φ x - sqrtIntensityQuotientReal Φ y‖ ^ 2 := by
    have hxy := hlow.1 x y
    rw [hdist] at hxy
    exact pow_le_pow_left₀ (mul_nonneg hα0 zero_le_two) hxy 2
  have hsq_lt : (α * 2) ^ 2 < (Real.sqrt 2 * (σ + δ) * 2) ^ 2 := by
    calc
      (α * 2) ^ 2 < 8 * (σ + δ) ^ 2 := hlower.trans_lt hupper
      _ = (Real.sqrt 2 * (σ + δ) * 2) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
        ring
  have hlt_mul : α * 2 < Real.sqrt 2 * (σ + δ) * 2 :=
    lt_of_pow_lt_pow_left₀ 2
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg hmax.1.1 hδ.le)) zero_le_two) hsq_lt
  have hlt : α < Real.sqrt 2 * (σ + δ) := by linarith
  have hcancel : Real.sqrt 2 * (σ + δ) = Real.sqrt 2 * σ + ε := by
    dsimp [δ]
    rw [mul_add, mul_div_cancel₀ _ (Real.sqrt_pos.mpr zero_lt_two).ne']
  rwa [hcancel] at hlt

/-- Two-sided equivalence between the lower Lipschitz constant and the strong complement constant:
in positive dimension `1 ≤ M`, the optimal lower Lipschitz constant `α` of
`sqrtIntensityQuotientReal Φ` satisfies `σ ≤ α ≤ √2 * σ`, where `σ` is the largest nonnegative
scalar for which `Φ` satisfies the `σ`-strong complement property. -/
theorem lowerLipschitzSqrtIntensity_bounds {M N : ℕ} (hM : 1 ≤ M)
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) :
    maxStrongComplementConst Φ ≤ lowerLipschitzSqrtIntensity Φ ∧
      lowerLipschitzSqrtIntensity Φ ≤ Real.sqrt 2 * maxStrongComplementConst Φ :=
  ⟨maxStrongComplementConst_le_lowerLipschitzSqrtIntensity hM Φ,
    lowerLipschitzSqrtIntensity_le_sqrt_two_mul_maxStrongComplementConst hM Φ⟩

/-- Any frame `Φ` in positive dimension `1 ≤ M` satisfying `IsStrongComplementProperty σ Φ` with
`0 < σ` yields worst-case `(2 * ‖analysisContinuousMap Φ‖ / σ)`-stability for
`sqrtIntensityQuotientReal Φ`. -/
theorem isWorstCaseStable_sqrtIntensityQuotientReal_of_isStrongComplementProperty
    {M N : ℕ} (hM : 1 ≤ M) {σ : ℝ} (hσ : 0 < σ)
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) (hscp : IsStrongComplementProperty σ Φ) :
    IsWorstCaseStable (2 * ‖analysisContinuousMap Φ‖ / σ) (sqrtIntensityQuotientReal Φ) := by
  have hσ_le : σ ≤ ‖analysisContinuousMap Φ‖ := by
    let x₀ : RealPhaseQuotient M := mkRealPhase (EuclideanSpace.single ⟨0, hM⟩ 1)
    have hx₀ : x₀ ≠ 0 := by
      simp only [x₀, ne_eq, mkRealPhase_eq_zero_iff]
      intro h0
      have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin M) ↦ v ⟨0, hM⟩) h0
      simp at h00
    have hdist_pos : 0 < dist x₀ 0 := dist_pos.mpr hx₀
    have hlow := lower_lipschitz_sqrtIntensityQuotientReal_of_isStrongComplementProperty
      hM Φ hscp x₀ 0
    have hup := norm_sqrtIntensityQuotientReal_sub_le Φ x₀ 0
    exact le_of_mul_le_mul_right (hlow.trans hup) hdist_pos
  have hbi : IsBilipschitzPhase σ ‖analysisContinuousMap Φ‖ (sqrtIntensityQuotientReal Φ) :=
    ⟨hσ, hσ_le, fun x y ↦
      ⟨lower_lipschitz_sqrtIntensityQuotientReal_of_isStrongComplementProperty
        hM Φ hscp x y, norm_sqrtIntensityQuotientReal_sub_le Φ x y⟩⟩
  exact isWorstCaseStable_of_isBilipschitzPhase hbi (sqrtIntensityQuotientReal_zero Φ)

end StrongComplementProperty

end Papers.arxiv_1302_4618

end
