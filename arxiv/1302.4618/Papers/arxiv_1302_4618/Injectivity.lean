module

public import PaperLib.Analysis.EquiangularTightFrame.Spark
public import PaperLib.LinearAlgebra.Matrix.Spark
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Papers.arxiv_1302_4618.Basic

/-!
# Phase Retrieval Injectivity: Real Complement Property and Complex Phase-Only Equivalence

Injectivity characterizations for real and complex finite-dimensional phase retrieval
(`arXiv:1302.4618`, Section 2.1):

- Real injectivity equals the complement property
  (`injective_intensityQuotientReal_iff_isComplementProperty`) and equivalently full real rank-one
  span `realRankOneSpan Φ u = ⊤` for all nonzero `u`
  (`isComplementProperty_real_iff_span_rankOne`,
  `injective_intensityQuotientReal_iff_span_rankOne`), together with the sharp `2M - 1` full-spark
  sufficiency and `2M - 2` failure threshold (`isComplementProperty_of_isFullSpark`,
  `not_injective_intensityQuotientReal_of_lt`, `injective_intensityQuotientReal_iff_isFullSpark`)
  and canonical bridges to `Matrix.InGeneralLinearPosition` and `Matrix.IsFullSpark`
  (`frameMatrix`, `inGeneralLinearPosition_frameMatrix_iff_isFullSpark`,
  `isFullSpark_frameMatrix_iff`).
- Complex injectivity characterized by realified rank-one spans
  `measurementSpanReal Φ u = span ℝ {realImagStack M (⟪φ_n, u⟫ • φ_n)}`
  (`mulVec_rankOneHermitian`, `injective_intensityQuotientComplex_tfae`,
  `injective_intensityQuotientComplex_iff_finrank_ge`,
  `injective_intensityQuotientComplex_iff_measurementSpanReal_eq`,
  `finrank_measurementSpanReal_ge_iff_eq`).
- Algebraic-polar characterization and phase-only injectivity equivalence
  (`arg_sq_eq_or_zero_iff_im_mul_star_eq_zero`, `arg_inner_sq_eq_iff`,
  `injective_intensityQuotientComplex_iff_phaseOnly`).
- Necessity of the complex complement property via injectivity of `sqInnerQuotient`
  (`injective_sqInnerQuotient_of_injective_intensityQuotientComplex`,
  `isComplementProperty_of_injective_intensityQuotientComplex`), the `u + v = i(u - v)` phase
  ambiguity obstruction (`mkComplexPhase_add_eq_sub_of_eq_I_smul_sub`,
  `exists_add_ne_pm_sub_and_mkComplexPhase_eq`), and insufficiency of the complex complement
  property (`realThreeFrame2D`, `isComplementProperty_realThreeFrame2D`,
  `not_injective_intensityQuotientComplex_realThreeFrame2D`,
  `exists_isComplementProperty_and_not_injective_intensityQuotientComplex`).

## Main declarations

* `Papers.«arxiv-1302.4618».injective_intensityQuotientReal_iff_isComplementProperty`.
* `Papers.«arxiv-1302.4618».realRankOneSpan`,
  `Papers.«arxiv-1302.4618».realRankOneSpan_def`,
  `Papers.«arxiv-1302.4618».isComplementProperty_real_iff_span_rankOne`,
  `Papers.«arxiv-1302.4618».injective_intensityQuotientReal_iff_span_rankOne`.
* `Papers.«arxiv-1302.4618».isComplementProperty_of_isFullSpark`,
  `Papers.«arxiv-1302.4618».not_injective_intensityQuotientReal_of_lt`,
  `Papers.«arxiv-1302.4618».injective_intensityQuotientReal_iff_isFullSpark`.
* `Papers.«arxiv-1302.4618».frameMatrix`,
  `Papers.«arxiv-1302.4618».frameMatrix_def`,
  `Papers.«arxiv-1302.4618».frameMatrix_apply`,
  `Papers.«arxiv-1302.4618».inGeneralLinearPosition_frameMatrix_iff_isFullSpark`,
  `Papers.«arxiv-1302.4618».isFullSpark_frameMatrix_iff`.
* `Papers.«arxiv-1302.4618».measurementSpanReal`,
  `Papers.«arxiv-1302.4618».measurementSpanReal_def`,
  `Papers.«arxiv-1302.4618».mulVec_rankOneHermitian`.
* `Papers.«arxiv-1302.4618».injective_intensityQuotientComplex_tfae`,
  `Papers.«arxiv-1302.4618».injective_intensityQuotientComplex_iff_finrank_ge`,
  `Papers.«arxiv-1302.4618».injective_intensityQuotientComplex_iff_measurementSpanReal_eq`,
  `Papers.«arxiv-1302.4618».finrank_measurementSpanReal_ge_iff_eq`.
* `Papers.«arxiv-1302.4618».arg_sq_eq_or_zero_iff_im_mul_star_eq_zero`,
  `Papers.«arxiv-1302.4618».arg_inner_sq_eq_iff`,
  `Papers.«arxiv-1302.4618».injective_intensityQuotientComplex_iff_phaseOnly`.
* `Papers.«arxiv-1302.4618».injective_sqInnerQuotient_of_injective_intensityQuotientComplex`,
  `Papers.«arxiv-1302.4618».mkComplexPhase_add_eq_sub_of_eq_I_smul_sub`,
  `Papers.«arxiv-1302.4618».exists_add_ne_pm_sub_and_mkComplexPhase_eq`,
  `Papers.«arxiv-1302.4618».isComplementProperty_of_injective_intensityQuotientComplex`.
* `Papers.«arxiv-1302.4618».realThreeFrame2D`,
  `Papers.«arxiv-1302.4618».realThreeFrame2D_def`,
  `Papers.«arxiv-1302.4618».isComplementProperty_realThreeFrame2D`,
  `Papers.«arxiv-1302.4618».not_injective_intensityQuotientComplex_realThreeFrame2D`, and
`Papers.«arxiv-1302.4618».exists_isComplementProperty_and_not_injective_intensityQuotientComplex`
  (complement property is insufficient in `ℂ^M`).

## Source correspondence

* `stability_acha_2013_10_11_mixon.tex`:
  - Section 2.1 (`\label{thm.complement property characterization}`, L241–270).
  - Section 2.1 (`\label{thm.complex injective}`, L277–363; real rank-one span remark, L291).
  - Section 2.1 (`\label{thm.complex phase only}`, L370–405).
  - Section 2.1 (`\label{lem.injectivity of B}`, L411–430).
  - Section 2.1 (`\label{thm.complex complement property}`, L432–462; `u + v = i(u - v)`, L439).
  - Section 2.1–2.2 (`IsFullSpark` and sharp real thresholds, L464–466, L481–482).
-/

public section

noncomputable section

open scoped InnerProductSpace RealInnerProductSpace Matrix

namespace Papers.arxiv_1302_4618

/-! ### Real Injectivity and the Complement Property -/

section RealInjectivity

private lemma mkRealPhase_surjective {M : ℕ} :
    Function.Surjective (mkRealPhase (M := M)) := fun q ↦
  Quotient.inductionOn q fun x ↦ ⟨x, mkRealPhase_def x⟩

private lemma mkComplexPhase_surjective {M : ℕ} :
    Function.Surjective (mkComplexPhase (M := M)) := fun q ↦
  Quotient.inductionOn q fun x ↦ ⟨x, mkComplexPhase_def x⟩

private lemma mkComplexSign_surjective {M : ℕ} :
    Function.Surjective (mkComplexSign (M := M)) := fun q ↦
  Quotient.inductionOn q fun x ↦ ⟨x, mkComplexSign_def x⟩

/-- Real intensity measurements on `ℝ^M / {±1}` are injective if and only if the measurement
family satisfies the real complement property. -/
theorem injective_intensityQuotientReal_iff_isComplementProperty {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) :
    Function.Injective (intensityQuotientReal Φ) ↔ IsComplementProperty (𝕜 := ℝ) Φ := by
  rw [← not_iff_not, not_isComplementProperty_iff]
  constructor
  · intro hnot
    simp only [Function.Injective, not_forall] at hnot
    obtain ⟨q₁, q₂, hEq, hne⟩ := hnot
    obtain ⟨x, rfl⟩ := mkRealPhase_surjective q₁
    obtain ⟨y, rfl⟩ := mkRealPhase_surjective q₂
    rw [intensityQuotientReal_mk, intensityQuotientReal_mk] at hEq
    rw [mkRealPhase_eq_iff, not_or] at hne
    refine ⟨Finset.univ.filter (fun n : Fin N ↦ ⟪Φ n, x⟫_ℝ = -⟪Φ n, y⟫_ℝ),
      x + y, ?_, x - y, ?_, ?_, ?_⟩
    · intro h0
      exact hne.2 (eq_neg_of_add_eq_zero_left h0)
    · intro h0
      exact hne.1 (sub_eq_zero.mp h0)
    · intro n hn
      rw [Finset.mem_filter] at hn
      rw [inner_add_right, hn.2, neg_add_cancel]
    · intro n hn
      rw [Finset.mem_compl, Finset.mem_filter, not_and] at hn
      have hnotneg : ⟪Φ n, x⟫_ℝ ≠ -⟪Φ n, y⟫_ℝ := hn (Finset.mem_univ n)
      have hnEq : ‖⟪Φ n, x⟫_ℝ‖ ^ 2 = ‖⟪Φ n, y⟫_ℝ‖ ^ 2 := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v n) hEq
        simpa [intensityMap_apply] using this
      rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs] at hnEq
      have hpm : ⟪Φ n, x⟫_ℝ = ⟪Φ n, y⟫_ℝ ∨ ⟪Φ n, x⟫_ℝ = -⟪Φ n, y⟫_ℝ :=
        sq_eq_sq_iff_eq_or_eq_neg.mp hnEq
      rcases hpm with hpos | hneg
      · rw [inner_sub_right, hpos, sub_self]
      · exact (hnotneg hneg).elim
  · rintro ⟨S, u, hu, v, hv, hSu, hSv⟩
    intro hinj
    have hmap : intensityQuotientReal Φ (mkRealPhase (u + v)) =
        intensityQuotientReal Φ (mkRealPhase (u - v)) := by
      rw [intensityQuotientReal_mk, intensityQuotientReal_mk]
      ext n
      rw [intensityMap_apply, intensityMap_apply]
      by_cases hn : n ∈ S
      · have hun : ⟪Φ n, u⟫_ℝ = 0 := hSu n hn
        rw [inner_add_right, inner_sub_right, hun, zero_add, zero_sub, norm_neg]
      · have hvn : ⟪Φ n, v⟫_ℝ = 0 := hSv n (Finset.mem_compl.mpr hn)
        rw [inner_add_right, inner_sub_right, hvn, add_zero, sub_zero]
    have hmk : mkRealPhase (u + v) = mkRealPhase (u - v) := hinj hmap
    rw [mkRealPhase_eq_iff] at hmk
    rcases hmk with hpos | hneg
    · have hv0 : v + v = 0 := by
        have : u + v - (u - v) = 0 := by rw [hpos, sub_self]
        abel_nf at this ⊢
        exact this
      have h2v : (2 : ℝ) • v = 0 := by
        rw [two_smul]
        exact hv0
      rcases smul_eq_zero.mp h2v with h2 | hvz
      · norm_num at h2
      · exact hv hvz
    · have hu0 : u + u = 0 := by
        have : u + v + (u - v) = 0 := by rw [hneg, neg_add_cancel]
        abel_nf at this ⊢
        exact this
      have h2u : (2 : ℝ) • u = 0 := by
        rw [two_smul]
        exact hu0
      rcases smul_eq_zero.mp h2u with h2 | huz
      · norm_num at h2
      · exact hu huz

/-- The real subspace of `ℝ^M` spanned by the rank-one measurements `φ_n φ_n^* u = ⟪φ_n, u⟫ φ_n`
as `n` ranges over `Fin N`. -/
def realRankOneSpan {M N : ℕ} (Φ : Fin N → EuclideanSpace ℝ (Fin M))
    (u : EuclideanSpace ℝ (Fin M)) : Submodule ℝ (EuclideanSpace ℝ (Fin M)) :=
  Submodule.span ℝ (Set.range fun n : Fin N ↦ ⟪Φ n, u⟫_ℝ • Φ n)

/-- Definitional unfolding of `realRankOneSpan`. -/
theorem realRankOneSpan_def {M N : ℕ} (Φ : Fin N → EuclideanSpace ℝ (Fin M))
    (u : EuclideanSpace ℝ (Fin M)) :
    realRankOneSpan Φ u = Submodule.span ℝ (Set.range fun n : Fin N ↦ ⟪Φ n, u⟫_ℝ • Φ n) := by
  rfl

/-- In the real case, the complement property holds if and only if
`span ℝ {⟪φ_n, u⟫ φ_n} = ℝ^M` for every nonzero `u ∈ ℝ^M`. -/
theorem isComplementProperty_real_iff_span_rankOne {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) :
    IsComplementProperty (𝕜 := ℝ) Φ ↔
      ∀ u : EuclideanSpace ℝ (Fin M), u ≠ 0 → realRankOneSpan Φ u = ⊤ := by
  have horth : ∀ u v : EuclideanSpace ℝ (Fin M),
      v ∈ (realRankOneSpan Φ u)ᗮ ↔ ∀ n : Fin N, ⟪Φ n, u⟫_ℝ = 0 ∨ ⟪Φ n, v⟫_ℝ = 0 := by
    intro u v
    rw [Submodule.mem_orthogonal]
    constructor
    · intro hv n
      have h0 : ⟪⟪Φ n, u⟫_ℝ • Φ n, v⟫_ℝ = 0 :=
        hv _ (by rw [realRankOneSpan_def]; exact Submodule.subset_span ⟨n, rfl⟩)
      rw [real_inner_smul_left] at h0
      exact mul_eq_zero.mp h0
    · intro h w hw
      rw [realRankOneSpan_def] at hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨n, rfl⟩
        rw [real_inner_smul_left]
        exact mul_eq_zero.mpr (h n)
      · simp
      · intro x y _ _ hx hy
        rw [inner_add_left, hx, hy, add_zero]
      · intro c x _ hx
        rw [real_inner_smul_left, hx, mul_zero]
  constructor
  · intro hCP u hu
    have horth_bot : (realRankOneSpan Φ u)ᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      by_contra hv0
      have hmul := (horth u v).mp hv
      let S : Finset (Fin N) := Finset.univ.filter fun n ↦ ⟪Φ n, u⟫_ℝ = 0
      have hnot : ¬ IsComplementProperty (𝕜 := ℝ) Φ := (not_isComplementProperty_iff Φ).mpr ?_
      · exact hnot hCP
      refine ⟨S, u, hu, v, hv0, ?_, ?_⟩
      · intro n hn
        exact (Finset.mem_filter.mp hn).2
      · intro n hn
        have hne : ⟪Φ n, u⟫_ℝ ≠ 0 := by
          intro h0
          exact (Finset.mem_compl.mp hn) (Finset.mem_filter.mpr ⟨Finset.mem_univ n, h0⟩)
        exact (hmul n).resolve_left hne
    calc
      realRankOneSpan Φ u = (realRankOneSpan Φ u)ᗮᗮ :=
        (Submodule.orthogonal_orthogonal _).symm
      _ = (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin M)))ᗮ := by rw [horth_bot]
      _ = ⊤ := Submodule.bot_orthogonal_eq_top
  · intro hspan
    by_contra hnot
    obtain ⟨S, u, hu, v, hv, hSu, hSv⟩ := (not_isComplementProperty_iff Φ).mp hnot
    have hv_orth : v ∈ (realRankOneSpan Φ u)ᗮ := by
      rw [horth]
      intro n
      by_cases hn : n ∈ S
      · exact Or.inl (hSu n hn)
      · exact Or.inr (hSv n (Finset.mem_compl.mpr hn))
    rw [hspan u hu, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hv_orth
    exact hv hv_orth

/-- Real intensity measurements on `ℝ^M / {±1}` are injective if and only if
`realRankOneSpan Φ u = ⊤` for every nonzero `u ∈ ℝ^M`. -/
theorem injective_intensityQuotientReal_iff_span_rankOne {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℝ (Fin M)) :
    Function.Injective (intensityQuotientReal Φ) ↔
      ∀ u : EuclideanSpace ℝ (Fin M), u ≠ 0 → realRankOneSpan Φ u = ⊤ :=
  (injective_intensityQuotientReal_iff_isComplementProperty Φ).trans
    (isComplementProperty_real_iff_span_rankOne Φ)

/-- Any full-spark ensemble in dimension `M` with at least `2 * M - 1` vectors satisfies the
complement property over `𝕜`. -/
theorem isComplementProperty_of_isFullSpark {𝕜 V ι : Type*} [Field 𝕜] [AddCommGroup V]
    [Module 𝕜 V] [Fintype ι] [DecidableEq ι] {M : ℕ} {Φ : ι → V}
    (hN : 2 * M - 1 ≤ Fintype.card ι) (hFS : IsFullSpark (𝕜 := 𝕜) M Φ) :
    IsComplementProperty (𝕜 := 𝕜) Φ := by
  rw [isComplementProperty_def]
  rw [isFullSpark_def] at hFS
  intro S
  have hsum : S.card + Sᶜ.card = Fintype.card ι := Finset.card_add_card_compl S
  have hcases : M ≤ S.card ∨ M ≤ Sᶜ.card := by omega
  rcases hcases with hS | hSc
  · left
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hS
    have hTspan : Submodule.span 𝕜 (Φ '' (T : Set ι)) = ⊤ := hFS T hTcard
    exact top_unique (hTspan ▸ Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hTS)))
  · right
    obtain ⟨T, hTSc, hTcard⟩ := Finset.exists_subset_card_eq hSc
    have hTspan : Submodule.span 𝕜 (Φ '' (T : Set ι)) = ⊤ := hFS T hTcard
    exact top_unique (hTspan ▸ Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hTSc)))

private lemma span_finset_ne_top_of_card_lt {M N : ℕ} (Φ : Fin N → EuclideanSpace ℝ (Fin M))
    {T : Finset (Fin N)} (hT : T.card < M) :
    Submodule.span ℝ (Φ '' (T : Set (Fin N))) ≠ ⊤ := by
  classical
  intro htop
  have hrank_top : Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin M))) = M := by
    rw [finrank_top, finrank_euclideanSpace_fin]
  have hrank_le : Module.finrank ℝ (Submodule.span ℝ (Φ '' (T : Set (Fin N)))) ≤ T.card := by
    have hset : (Φ '' (T : Set (Fin N))).toFinset = T.image Φ := by
      ext x
      simp
    calc
      Module.finrank ℝ (Submodule.span ℝ (Φ '' (T : Set (Fin N))))
        ≤ (Φ '' (T : Set (Fin N))).toFinset.card := finrank_span_le_card _
      _ = (T.image Φ).card := by rw [hset]
      _ ≤ T.card := Finset.card_image_le
  rw [htop, hrank_top] at hrank_le
  omega

/-- Strictly fewer than `2 * M - 1` real measurements cannot yield injective intensity
measurements when `1 ≤ M`. -/
theorem not_injective_intensityQuotientReal_of_lt {M N : ℕ} (hM : 1 ≤ M)
    (hN : N < 2 * M - 1) (Φ : Fin N → EuclideanSpace ℝ (Fin M)) :
    ¬ Function.Injective (intensityQuotientReal Φ) := by
  rw [injective_intensityQuotientReal_iff_isComplementProperty, isComplementProperty_def]
  push Not
  have hk : min N (M - 1) ≤ (Finset.univ : Finset (Fin N)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact min_le_left N (M - 1)
  obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq hk
  have hsum : S.card + Sᶜ.card = N := by
    simp
  have hS_lt : S.card < M := by omega
  have hSc_lt : Sᶜ.card < M := by omega
  exact ⟨S, span_finset_ne_top_of_card_lt Φ hS_lt, span_finset_ne_top_of_card_lt Φ hSc_lt⟩

/-- For `N = 2 * M - 1` with `1 ≤ M`, real intensity measurements are injective if and only if
the measurement family is full spark. -/
theorem injective_intensityQuotientReal_iff_isFullSpark {M : ℕ} (hM : 1 ≤ M)
    (Φ : Fin (2 * M - 1) → EuclideanSpace ℝ (Fin M)) :
    Function.Injective (intensityQuotientReal Φ) ↔ IsFullSpark (𝕜 := ℝ) M Φ := by
  rw [injective_intensityQuotientReal_iff_isComplementProperty]
  constructor
  · intro hCP
    rw [isComplementProperty_def] at hCP
    rw [isFullSpark_def]
    intro S hS
    have hsum : S.card + Sᶜ.card = 2 * M - 1 := by
      simp
    have hSc_lt : Sᶜ.card < M := by omega
    rcases hCP S with hSpan | hScSpan
    · exact hSpan
    · exact (span_finset_ne_top_of_card_lt Φ hSc_lt hScSpan).elim
  · intro hFS
    exact isComplementProperty_of_isFullSpark (by simp) hFS

end RealInjectivity

/-! ### Canonical Spark Bridges -/

section SparkBridges

/-- The `M × N` matrix whose `n`-th column is the vector `Φ n`. -/
def frameMatrix {𝕜 : Type*} {M N : ℕ} (Φ : Fin N → EuclideanSpace 𝕜 (Fin M)) :
    Matrix (Fin M) (Fin N) 𝕜 :=
  Matrix.of fun i n ↦ Φ n i

/-- Definitional unfolding of `frameMatrix`. -/
theorem frameMatrix_def {𝕜 : Type*} {M N : ℕ} (Φ : Fin N → EuclideanSpace 𝕜 (Fin M)) :
    frameMatrix Φ = Matrix.of fun i n ↦ Φ n i := by
  rfl

@[simp, grind =]
theorem frameMatrix_apply {𝕜 : Type*} {M N : ℕ} (Φ : Fin N → EuclideanSpace 𝕜 (Fin M))
    (i : Fin M) (n : Fin N) : frameMatrix Φ i n = Φ n i := by
  rfl

/-- An ensemble `Φ : Fin N → 𝕜^M` with `M ≤ N` has its column matrix in General Linear Position
(`Matrix.InGeneralLinearPosition`) if and only if `IsFullSpark (𝕜 := 𝕜) M Φ`. -/
theorem inGeneralLinearPosition_frameMatrix_iff_isFullSpark {𝕜 : Type*} [Field 𝕜]
    {M N : ℕ} (hMN : M ≤ N) (Φ : Fin N → EuclideanSpace 𝕜 (Fin M)) :
    (frameMatrix Φ).InGeneralLinearPosition ↔ IsFullSpark (𝕜 := 𝕜) M Φ := by
  classical
  rw [Matrix.inGeneralLinearPosition_iff_card_eq_min, isFullSpark_def]
  simp only [Fintype.card_fin, min_eq_left hMN]
  refine forall_congr' fun s ↦ imp_congr_right fun hs ↦ ?_
  let e : (Fin M → 𝕜) ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin M) :=
    (WithLp.linearEquiv 2 𝕜 (Fin M → 𝕜)).symm
  have hcol : (fun j : s ↦ Φ j.1) = e.toLinearMap ∘ fun j : s ↦ (frameMatrix Φ).col j := by
    funext j
    ext i
    rfl
  have hli_iff : LinearIndependent 𝕜 (fun j : s ↦ (frameMatrix Φ).col j) ↔
      LinearIndependent 𝕜 (fun j : s ↦ Φ j.1) := by
    rw [hcol]
    exact (e.toLinearMap.linearIndependent_iff e.ker).symm
  have hfin : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin M)) = M := by
    rw [e.symm.finrank_eq, Module.finrank_fin_fun]
  have : FiniteDimensional 𝕜 (EuclideanSpace 𝕜 (Fin M)) := Module.Finite.equiv e
  have hcard : Fintype.card s = Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin M)) := by
    rw [Fintype.card_coe, hs, hfin]
  rw [hli_iff, Set.image_eq_range]
  refine ⟨fun hli ↦ hli.span_eq_top_of_card_eq_finrank' hcard, fun hsp ↦ ?_⟩
  exact linearIndependent_of_top_le_span_of_card_eq_finrank hsp.ge hcard

/-- A measurement family `Φ : Fin N → 𝕜^M` yields a full-spark matrix `frameMatrix Φ` (in the
sense of `Matrix.IsFullSpark`) if and only if `M < N` and `IsFullSpark (𝕜 := 𝕜) M Φ`. -/
theorem isFullSpark_frameMatrix_iff {𝕜 : Type*} [Field 𝕜] {M N : ℕ}
    (Φ : Fin N → EuclideanSpace 𝕜 (Fin M)) :
    Matrix.IsFullSpark (frameMatrix Φ) ↔ M < N ∧ IsFullSpark (𝕜 := 𝕜) M Φ := by
  rw [Matrix.isFullSpark_iff_inGeneralLinearPosition, Fintype.card_fin, Fintype.card_fin]
  exact and_congr_right fun hMN ↦ inGeneralLinearPosition_frameMatrix_iff_isFullSpark hMN.le Φ

end SparkBridges

/-! ### Complex Injectivity via Realified Rank-One Spans -/

section ComplexInjectivity

/-- The real subspace of `ℝ^{2M}` spanned by the realifications of `φ_n φ_n^* u = ⟪φ_n, u⟫ φ_n`
as `n` ranges over `Fin N`. -/
def measurementSpanReal {M N : ℕ} (Φ : Fin N → EuclideanSpace ℂ (Fin M))
    (u : EuclideanSpace ℂ (Fin M)) : Submodule ℝ (EuclideanSpace ℝ (Fin (2 * M))) :=
  Submodule.span ℝ (Set.range fun n : Fin N ↦ realImagStack M (⟪Φ n, u⟫_ℂ • Φ n))

/-- Definitional unfolding of `measurementSpanReal`. -/
theorem measurementSpanReal_def {M N : ℕ} (Φ : Fin N → EuclideanSpace ℂ (Fin M))
    (u : EuclideanSpace ℂ (Fin M)) :
    measurementSpanReal Φ u =
      Submodule.span ℝ (Set.range fun n : Fin N ↦ realImagStack M (⟪Φ n, u⟫_ℂ • Φ n)) := by
  rfl

/-- Applying the rank-one Hermitian matrix `v v*` to `u` yields `⟪v, u⟫ • v`. -/
@[simp, grind =]
theorem mulVec_rankOneHermitian {M : ℕ} (v u : EuclideanSpace ℂ (Fin M)) :
    WithLp.toLp 2 ((rankOneHermitian v : Matrix (Fin M) (Fin M) ℂ) *ᵥ u.ofLp) =
      ⟪v, u⟫_ℂ • v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, coe_rankOneHermitian, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct]
  calc
    ∑ j : Fin M, (v i * star (v j)) * u j
      = (∑ j : Fin M, u j * star (v j)) * v i := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    _ = (u.ofLp ⬝ᵥ star v.ofLp) * v i := rfl

private lemma intensityMap_add_sub_eq_four_mul_inner {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℂ (Fin M)) (u v : EuclideanSpace ℂ (Fin M)) (n : Fin N) :
    intensityMap Φ (u + v) n - intensityMap Φ (u - v) n =
      4 * ⟪realImagStack M (⟪Φ n, u⟫_ℂ • Φ n), realImagStack M v⟫_ℝ := by
  rw [intensityMap_apply, intensityMap_apply, inner_realImagStack, inner_add_right,
    inner_sub_right, inner_smul_left]
  set a : ℂ := ⟪Φ n, u⟫_ℂ
  set b : ℂ := ⟪Φ n, v⟫_ℂ
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

private lemma span_realImagStack_I_smul_le_orthogonal_measurementSpanReal {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℂ (Fin M)) (u : EuclideanSpace ℂ (Fin M)) :
    Submodule.span ℝ {realImagStack M (Complex.I • u)} ≤ (measurementSpanReal Φ u)ᗮ := by
  rw [Submodule.span_le]
  rintro _ rfl
  rw [SetLike.mem_coe, Submodule.mem_orthogonal]
  intro w hw
  rw [measurementSpanReal_def] at hw
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨n, rfl⟩
    rw [inner_realImagStack, inner_smul_left, inner_smul_right, ← Complex.star_def,
      show star ⟪Φ n, u⟫_ℂ * (Complex.I * ⟪Φ n, u⟫_ℂ) =
        Complex.I * (⟪Φ n, u⟫_ℂ * star ⟪Φ n, u⟫_ℂ) by ring,
      Complex.star_def, Complex.mul_conj']
    simp [Complex.mul_re, sq, Complex.mul_im]
  · simp
  · intro x y _ _ hx hy
    rw [inner_add_left, hx, hy, add_zero]
  · intro c x _ hx
    rw [inner_smul_left, hx, mul_zero]

private lemma finrank_span_realImagStack_I_smul {M : ℕ} {u : EuclideanSpace ℂ (Fin M)}
    (hu : u ≠ 0) :
    Module.finrank ℝ (Submodule.span ℝ {realImagStack M (Complex.I • u)}) = 1 := by
  refine finrank_span_singleton ?_
  intro h0
  have hIu : Complex.I • u = 0 := (realImagStack M).injective (by simpa using h0)
  rcases smul_eq_zero.mp hIu with hI | hu0
  · exact Complex.I_ne_zero hI
  · exact hu hu0

private lemma measurementSpanReal_eq_of_finrank_ge {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℂ (Fin M)) {u : EuclideanSpace ℂ (Fin M)} (hu : u ≠ 0)
    (hdim : 2 * M - 1 ≤ Module.finrank ℝ (measurementSpanReal Φ u)) :
    measurementSpanReal Φ u = (Submodule.span ℝ {realImagStack M (Complex.I • u)})ᗮ := by
  have hle_orth : Submodule.span ℝ {realImagStack M (Complex.I • u)} ≤
      (measurementSpanReal Φ u)ᗮ :=
    span_realImagStack_I_smul_le_orthogonal_measurementSpanReal Φ u
  have hle : measurementSpanReal Φ u ≤
      (Submodule.span ℝ {realImagStack M (Complex.I • u)})ᗮ := by
    calc
      measurementSpanReal Φ u ≤ (measurementSpanReal Φ u)ᗮᗮ :=
        Submodule.le_orthogonal_orthogonal _
      _ ≤ (Submodule.span ℝ {realImagStack M (Complex.I • u)})ᗮ :=
        Submodule.orthogonal_le hle_orth
  have hfin_orth :
      Module.finrank ℝ (Submodule.span ℝ {realImagStack M (Complex.I • u)})ᗮ = 2 * M - 1 := by
    have hsum := (Submodule.span ℝ {realImagStack M (Complex.I • u)}).finrank_add_finrank_orthogonal
    rw [finrank_span_realImagStack_I_smul hu, finrank_euclideanSpace_fin] at hsum
    omega
  exact Submodule.eq_of_le_of_finrank_le hle (hfin_orth.symm ▸ hdim)

private lemma measurementSpanReal_eq_of_injective_intensityQuotientComplex {M N : ℕ}
    {Φ : Fin N → EuclideanSpace ℂ (Fin M)}
    (hinj : Function.Injective (intensityQuotientComplex Φ))
    {u : EuclideanSpace ℂ (Fin M)} (hu : u ≠ 0) :
    measurementSpanReal Φ u = (Submodule.span ℝ {realImagStack M (Complex.I • u)})ᗮ := by
  have horth_eq :
      (measurementSpanReal Φ u)ᗮ = Submodule.span ℝ {realImagStack M (Complex.I • u)} := by
    refine le_antisymm ?_ (span_realImagStack_I_smul_le_orthogonal_measurementSpanReal Φ u)
    intro w hw
    obtain ⟨v, rfl⟩ := (realImagStack M).surjective w
    have hmap : intensityQuotientComplex Φ (mkComplexPhase (u + v)) =
        intensityQuotientComplex Φ (mkComplexPhase (u - v)) := by
      rw [intensityQuotientComplex_mk, intensityQuotientComplex_mk]
      ext n
      have hperp : ⟪realImagStack M (⟪Φ n, u⟫_ℂ • Φ n), realImagStack M v⟫_ℝ = 0 := by
        rw [Submodule.mem_orthogonal] at hw
        exact hw _ (by
          rw [measurementSpanReal_def]
          exact Submodule.subset_span ⟨n, rfl⟩)
      have hdiff := intensityMap_add_sub_eq_four_mul_inner Φ u v n
      rw [hperp, mul_zero] at hdiff
      exact sub_eq_zero.mp hdiff
    have hmk : mkComplexPhase (u + v) = mkComplexPhase (u - v) := hinj hmap
    rw [eq_comm, mkComplexPhase_eq_iff] at hmk
    obtain ⟨ω, hω, huv⟩ := hmk
    have hω_ne : ω ≠ -1 := by
      intro hneg
      rw [hneg, neg_one_smul] at huv
      have hu2 : (2 : ℂ) • u = 0 := by
        rw [two_smul]
        have : u + v + (u - v) = 0 := by
          rw [huv, neg_add_cancel]
        abel_nf at this ⊢
        exact this
      rcases smul_eq_zero.mp hu2 with h2 | hu0
      · norm_num at h2
      · exact hu hu0
    have h1ω : 1 + ω ≠ 0 := by
      intro h0
      exact hω_ne (eq_neg_of_add_eq_zero_right h0)
    have hrel : (1 + ω) • v = (ω - 1) • u := by
      calc
        (1 + ω) • v = v + ω • v := by rw [add_smul, one_smul]
        _ = (u + v) - (u - ω • v) := by abel
        _ = (ω • (u - v)) - (u - ω • v) := by rw [huv]
        _ = (ω • u - ω • v) - (u - ω • v) := by rw [smul_sub]
        _ = ω • u - u := by abel
        _ = (ω - 1) • u := by rw [sub_smul, one_smul]
    set z : ℂ := (ω - 1) / (1 + ω)
    have hvz : v = z • u := by
      calc
        v = (1 + ω)⁻¹ • ((1 + ω) • v) := by
          rw [smul_smul, inv_mul_cancel₀ h1ω, one_smul]
        _ = (1 + ω)⁻¹ • ((ω - 1) • u) := by rw [hrel]
        _ = z • u := by
          rw [smul_smul]
          simp [z, div_eq_inv_mul]
    have hre : z.re = 0 := by
      have hnormSq : ω.re * ω.re + ω.im * ω.im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hω, one_pow]
      dsimp [z]
      rw [Complex.div_re, ← add_div]
      have hnum : (ω - 1).re * (1 + ω).re + (ω - 1).im * (1 + ω).im = 0 := by
        simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.sub_im,
          Complex.one_im, sub_zero, Complex.add_im, zero_add]
        linarith [hnormSq]
      rw [hnum, zero_div]
    have hz_eq : z = (z.im : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [hre]
      · simp
    set α : ℝ := z.im
    have hvw : v = α • (Complex.I • u) := by
      rw [hvz, hz_eq, ← smul_smul]
      rfl
    rw [hvw, (realImagStack M).map_smul α (Complex.I • u)]
    exact Submodule.smul_mem _ α (Submodule.subset_span (Set.mem_singleton _))
  calc
    measurementSpanReal Φ u = (measurementSpanReal Φ u)ᗮᗮ :=
      (Submodule.orthogonal_orthogonal _).symm
    _ = (Submodule.span ℝ {realImagStack M (Complex.I • u)})ᗮ := by rw [horth_eq]

private lemma injective_intensityQuotientComplex_of_measurementSpanReal_eq {M N : ℕ}
    {Φ : Fin N → EuclideanSpace ℂ (Fin M)}
    (hspan : ∀ u : EuclideanSpace ℂ (Fin M), u ≠ 0 →
      measurementSpanReal Φ u = (Submodule.span ℝ {realImagStack M (Complex.I • u)})ᗮ) :
    Function.Injective (intensityQuotientComplex Φ) := by
  intro q₁ q₂ hEq
  obtain ⟨x, rfl⟩ := mkComplexPhase_surjective q₁
  obtain ⟨y, rfl⟩ := mkComplexPhase_surjective q₂
  rw [intensityQuotientComplex_mk, intensityQuotientComplex_mk] at hEq
  by_cases hxy : x = y
  · rw [hxy]
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hsp := hspan (x - y) hsub
  have horth : (measurementSpanReal Φ (x - y))ᗮ =
      Submodule.span ℝ {realImagStack M (Complex.I • (x - y))} := by
    rw [hsp, Submodule.orthogonal_orthogonal]
  have hmem : realImagStack M (x + y) ∈ (measurementSpanReal Φ (x - y))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [measurementSpanReal_def] at hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨n, rfl⟩
      have hdiff := intensityMap_add_sub_eq_four_mul_inner Φ (x - y) (x + y) n
      have hsum_xy : (x - y) + (x + y) = (2 : ℂ) • x := by
        rw [two_smul]
        abel
      have hsub_xy : (x - y) - (x + y) = (-2 : ℂ) • y := by
        rw [neg_smul, two_smul]
        abel
      rw [hsum_xy, hsub_xy, intensityMap_apply, intensityMap_apply, inner_smul_right,
        inner_smul_right, norm_mul, norm_mul, mul_pow, mul_pow] at hdiff
      have h2norm : ‖(2 : ℂ)‖ ^ 2 = 4 := by norm_num
      have hm2norm : ‖(-2 : ℂ)‖ ^ 2 = 4 := by norm_num
      have hIm : ‖⟪Φ n, x⟫_ℂ‖ ^ 2 = ‖⟪Φ n, y⟫_ℂ‖ ^ 2 := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v n) hEq
        simpa [intensityMap_apply] using this
      rw [h2norm, hm2norm, hIm, sub_self] at hdiff
      linarith
    · simp
    · intro a b _ _ ha hb
      rw [inner_add_left, ha, hb, add_zero]
    · intro c a _ ha
      rw [inner_smul_left, ha, mul_zero]
  rw [horth, Submodule.mem_span_singleton] at hmem
  obtain ⟨α, hα⟩ := hmem
  have hα' : realImagStack M ((α : ℂ) • (Complex.I • (x - y))) = realImagStack M (x + y) := by
    change realImagStack M (α • (Complex.I • (x - y))) = realImagStack M (x + y)
    rw [(realImagStack M).map_smul α (Complex.I • (x - y)), hα]
  have hvec : (α : ℂ) • (Complex.I • (x - y)) = x + y :=
    (realImagStack M).injective hα'
  set t : ℂ := (α : ℂ) * Complex.I
  have h1t : 1 + t ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [t] at hre
  have hrel : (1 + t) • y = (t - 1) • x := by
    have hxy_t : x + y = t • (x - y) := by
      simpa [t, smul_smul] using hvec.symm
    calc
      (1 + t) • y = y + t • y := by rw [add_smul, one_smul]
      _ = (x + y) - (x - t • y) := by abel
      _ = t • (x - y) - (x - t • y) := by rw [hxy_t]
      _ = (t • x - t • y) - (x - t • y) := by rw [smul_sub]
      _ = t • x - x := by abel
      _ = (t - 1) • x := by rw [sub_smul, one_smul]
  set ω : ℂ := (t - 1) / (1 + t)
  have hω_norm : ‖ω‖ = 1 := by
    have hsq : ‖t - 1‖ ^ 2 = ‖1 + t‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.normSq_apply]
      simp [t]
    have heq_norm : ‖t - 1‖ = ‖1 + t‖ :=
      (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq
    rw [norm_div, heq_norm, div_self (norm_ne_zero_iff.mpr h1t)]
  have hyx : y = ω • x := by
    calc
      y = (1 + t)⁻¹ • ((1 + t) • y) := by rw [smul_smul, inv_mul_cancel₀ h1t, one_smul]
      _ = (1 + t)⁻¹ • ((t - 1) • x) := by rw [hrel]
      _ = ω • x := by
        rw [smul_smul]
        simp [ω, div_eq_inv_mul]
  exact mkComplexPhase_eq_iff.mpr ⟨ω, hω_norm, hyx⟩

/-- Three-way characterization of injectivity for complex intensity measurements:
`(a)` injectivity on `ℂ^M / 𝕋`,
`(b)` `dim_ℝ S(u) ≥ 2M - 1` for all `u ≠ 0`, and
`(c)` `S(u) = span_ℝ {i u}ᗮ` for all `u ≠ 0`. -/
theorem injective_intensityQuotientComplex_tfae {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℂ (Fin M)) :
    List.TFAE
      [ Function.Injective (intensityQuotientComplex Φ),
        ∀ u : EuclideanSpace ℂ (Fin M), u ≠ 0 →
          2 * M - 1 ≤ Module.finrank ℝ (measurementSpanReal Φ u),
        ∀ u : EuclideanSpace ℂ (Fin M), u ≠ 0 →
          measurementSpanReal Φ u = (Submodule.span ℝ {realImagStack M (Complex.I • u)})ᗮ ] := by
  tfae_have 1 → 3 := fun h u hu ↦
    measurementSpanReal_eq_of_injective_intensityQuotientComplex h hu
  tfae_have 3 → 2 := fun h u hu ↦ by
    rw [h u hu]
    have hsum := (Submodule.span ℝ {realImagStack M (Complex.I • u)}).finrank_add_finrank_orthogonal
    rw [finrank_span_realImagStack_I_smul hu, finrank_euclideanSpace_fin] at hsum
    omega
  tfae_have 2 → 3 := fun h u hu ↦
    measurementSpanReal_eq_of_finrank_ge Φ hu (h u hu)
  tfae_have 3 → 1 := fun h ↦
    injective_intensityQuotientComplex_of_measurementSpanReal_eq h
  tfae_finish

/-- Complex intensity measurements are injective if and only if `measurementSpanReal Φ u` has
real dimension at least `2 * M - 1` for every nonzero `u`. -/
theorem injective_intensityQuotientComplex_iff_finrank_ge {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℂ (Fin M)) :
    Function.Injective (intensityQuotientComplex Φ) ↔
      ∀ u : EuclideanSpace ℂ (Fin M), u ≠ 0 →
        2 * M - 1 ≤ Module.finrank ℝ (measurementSpanReal Φ u) :=
  (injective_intensityQuotientComplex_tfae Φ).out 1 2

/-- Complex intensity measurements are injective if and only if `measurementSpanReal Φ u` equals
the real orthogonal complement of `i u` for every nonzero `u`. -/
theorem injective_intensityQuotientComplex_iff_measurementSpanReal_eq {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℂ (Fin M)) :
    Function.Injective (intensityQuotientComplex Φ) ↔
      ∀ u : EuclideanSpace ℂ (Fin M), u ≠ 0 →
        measurementSpanReal Φ u = (Submodule.span ℝ {realImagStack M (Complex.I • u)})ᗮ :=
  (injective_intensityQuotientComplex_tfae Φ).out 1 3

/-- For nonzero vectors `u`, having real dimension at least `2 * M - 1` in
`measurementSpanReal Φ u` is equivalent to equaling `(span ℝ {realImagStack M (i u)})ᗮ`. -/
theorem finrank_measurementSpanReal_ge_iff_eq {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℂ (Fin M)) :
    (∀ u : EuclideanSpace ℂ (Fin M), u ≠ 0 →
      2 * M - 1 ≤ Module.finrank ℝ (measurementSpanReal Φ u)) ↔
    (∀ u : EuclideanSpace ℂ (Fin M), u ≠ 0 →
      measurementSpanReal Φ u = (Submodule.span ℝ {realImagStack M (Complex.I • u)})ᗮ) :=
  (injective_intensityQuotientComplex_tfae Φ).out 2 3

end ComplexInjectivity

/-! ### Phase-Only Injectivity Equivalence -/

section PhaseOnly

/-- Algebraic-polar equivalence for two complex numbers: `arg (a²) = arg (b²) ∨ a = 0 ∨ b = 0`
holds if and only if `Im (a * conj b) = 0`. -/
theorem arg_sq_eq_or_zero_iff_im_mul_star_eq_zero (a b : ℂ) :
    Complex.arg (a ^ 2) = Complex.arg (b ^ 2) ∨ a = 0 ∨ b = 0 ↔ (a * star b).im = 0 := by
  by_cases ha : a = 0
  · subst ha
    simp
  by_cases hb : b = 0
  · subst hb
    simp
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hnb : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  simp only [ha, hb, or_false]
  rw [Complex.arg_eq_arg_iff ha2 hb2]
  constructor
  · intro harg
    have hmul : (‖b ^ 2‖ / ‖a ^ 2‖ : ℂ) * a ^ 2 * (star b) ^ 2 = b ^ 2 * (star b) ^ 2 := by
      rw [harg]
    have hLHS : (‖b ^ 2‖ / ‖a ^ 2‖ : ℂ) * a ^ 2 * (star b) ^ 2 =
        (‖b‖ ^ 2 / ‖a‖ ^ 2 : ℂ) * (a * star b) ^ 2 := by
      rw [norm_pow, norm_pow]
      push_cast
      ring
    have hRHS : b ^ 2 * (star b) ^ 2 = ((‖b‖ ^ 4 : ℝ) : ℂ) := by
      calc
        b ^ 2 * (star b) ^ 2 = (b * star b) ^ 2 := by ring
        _ = ((‖b‖ ^ 2 : ℝ) : ℂ) ^ 2 := by
          rw [Complex.star_def, Complex.mul_conj']
          push_cast
          rfl
        _ = ((‖b‖ ^ 4 : ℝ) : ℂ) := by
          push_cast
          ring
    rw [hLHS, hRHS] at hmul
    set z : ℂ := a * star b
    have hz_sq : z ^ 2 = ((‖a‖ ^ 2 * ‖b‖ ^ 2 : ℝ) : ℂ) := by
      have hne : (‖b‖ ^ 2 / ‖a‖ ^ 2 : ℂ) ≠ 0 := by
        have hr : ‖b‖ ^ 2 / ‖a‖ ^ 2 ≠ 0 := div_ne_zero (pow_ne_zero 2 hnb) (pow_ne_zero 2 hna)
        exact_mod_cast hr
      apply mul_left_cancel₀ hne
      rw [hmul]
      push_cast
      field_simp [hna, hnb]
    have him : (z ^ 2).im = 0 := by
      rw [hz_sq, Complex.ofReal_im]
    have hre : (z ^ 2).re = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
      rw [hz_sq, Complex.ofReal_re]
    have him' : z.re * z.im = 0 := by
      have h2 : 2 * (z.re * z.im) = 0 := by
        calc
          2 * (z.re * z.im) = (z * z).im := by simp [Complex.mul_im]; ring
          _ = (z ^ 2).im := by rw [sq]
          _ = 0 := him
      linarith
    have hre' : z.re ^ 2 - z.im ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
      calc
        z.re ^ 2 - z.im ^ 2 = (z * z).re := by simp [Complex.mul_re]; ring
        _ = (z ^ 2).re := by rw [sq]
        _ = ‖a‖ ^ 2 * ‖b‖ ^ 2 := hre
    by_contra hzim
    have hzre : z.re = 0 := by
      rcases mul_eq_zero.mp him' with hzr | hzim'
      · exact hzr
      · exact (hzim hzim').elim
    rw [hzre] at hre'
    have hpos : 0 < ‖a‖ ^ 2 * ‖b‖ ^ 2 :=
      mul_pos (pow_pos (norm_pos_iff.mpr ha) 2) (pow_pos (norm_pos_iff.mpr hb) 2)
    nlinarith [sq_nonneg z.im]
  · intro him
    set z : ℂ := a * star b
    have hz_real : z = (z.re : ℂ) := by
      apply Complex.ext <;> simp [him]
    have hz_sq : z ^ 2 = ((‖a‖ ^ 2 * ‖b‖ ^ 2 : ℝ) : ℂ) := by
      have hnorm : z.re ^ 2 = ‖z‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him]
        ring
      have hnorm2 : ‖z‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
        simp [z, mul_pow]
      calc
        z ^ 2 = (z.re : ℂ) ^ 2 := by rw [← hz_real]
        _ = ((z.re ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        _ = ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [hnorm]
        _ = ((‖a‖ ^ 2 * ‖b‖ ^ 2 : ℝ) : ℂ) := by rw [hnorm2]
    have hmul : z ^ 2 * b ^ 2 = ((‖b‖ ^ 4 : ℝ) : ℂ) * a ^ 2 := by
      calc
        z ^ 2 * b ^ 2 = a ^ 2 * (star b * b) ^ 2 := by dsimp [z]; ring
        _ = a ^ 2 * ((‖b‖ ^ 2 : ℝ) : ℂ) ^ 2 := by
          rw [mul_comm (star b) b, Complex.star_def, Complex.mul_conj']
          push_cast
          rfl
        _ = ((‖b‖ ^ 4 : ℝ) : ℂ) * a ^ 2 := by
          push_cast
          ring
    rw [hz_sq] at hmul
    have hne : ((‖a‖ ^ 2 * ‖b‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast mul_ne_zero (pow_ne_zero 2 hna) (pow_ne_zero 2 hnb)
    rw [norm_pow, norm_pow]
    push_cast
    apply mul_left_cancel₀ hne
    calc
      ((‖a‖ ^ 2 * ‖b‖ ^ 2 : ℝ) : ℂ) * ((‖b‖ ^ 2 / ‖a‖ ^ 2 : ℂ) * a ^ 2)
        = ((‖b‖ ^ 4 : ℝ) : ℂ) * a ^ 2 := by
          push_cast
          field_simp [hna, hnb]
      _ = ((‖a‖ ^ 2 * ‖b‖ ^ 2 : ℝ) : ℂ) * b ^ 2 := hmul.symm

private lemma arg_starRingEnd_eq_iff {z w : ℂ} :
    Complex.arg (starRingEnd ℂ z) = Complex.arg (starRingEnd ℂ w) ↔
      Complex.arg z = Complex.arg w := by
  simp only [Complex.arg_conj]
  by_cases hz : Complex.arg z = Real.pi <;> by_cases hw : Complex.arg w = Real.pi
  · simp [hz, hw]
  · simp only [hz, hw, ↓reduceIte]
    exact ⟨fun h ↦ by linarith [Complex.neg_pi_lt_arg w], fun h ↦ (hw h.symm).elim⟩
  · simp only [hz, hw, ↓reduceIte]
    exact ⟨fun h ↦ by linarith [Complex.neg_pi_lt_arg z], fun h ↦ h.elim⟩
  · simp [hz, hw]

/-- Swapping inner-product arguments preserves equality of squared-inner-product arguments. -/
theorem arg_inner_sq_eq_iff {M N : ℕ} (Φ : Fin N → EuclideanSpace ℂ (Fin M))
    (x y : EuclideanSpace ℂ (Fin M)) (n : Fin N) :
    Complex.arg (⟪x, Φ n⟫_ℂ ^ 2) = Complex.arg (⟪y, Φ n⟫_ℂ ^ 2) ↔
      Complex.arg (⟪Φ n, x⟫_ℂ ^ 2) = Complex.arg (⟪Φ n, y⟫_ℂ ^ 2) := by
  rw [← inner_conj_symm x (Φ n), ← inner_conj_symm y (Φ n), ← map_pow (starRingEnd ℂ),
    ← map_pow (starRingEnd ℂ), arg_starRingEnd_eq_iff]

/-- **Phase-only injectivity equivalence**: complex intensity measurements are injective on
`ℂ^M / 𝕋` if and only if equal squared-inner-product phases (modulo zeros) uniquely determine
any signal up to a nonzero real scalar factor. -/
theorem injective_intensityQuotientComplex_iff_phaseOnly {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℂ (Fin M)) :
    Function.Injective (intensityQuotientComplex Φ) ↔
      ∀ x y : EuclideanSpace ℂ (Fin M),
        (∀ n : Fin N, Complex.arg (⟪x, Φ n⟫_ℂ ^ 2) = Complex.arg (⟪y, Φ n⟫_ℂ ^ 2) ∨
          ⟪x, Φ n⟫_ℂ = 0 ∨ ⟪y, Φ n⟫_ℂ = 0) →
        x = 0 ∨ y = 0 ∨ mkComplexRealRay x = mkComplexRealRay y := by
  rw [injective_intensityQuotientComplex_iff_measurementSpanReal_eq]
  have hkey :
      (∀ x : EuclideanSpace ℂ (Fin M), x ≠ 0 →
        measurementSpanReal Φ x = (Submodule.span ℝ {realImagStack M (Complex.I • x)})ᗮ) ↔
      (∀ x : EuclideanSpace ℂ (Fin M), x ≠ 0 → ∀ y : EuclideanSpace ℂ (Fin M),
        (∀ n : Fin N, (⟪x, Φ n⟫_ℂ * star ⟪y, Φ n⟫_ℂ).im = 0) →
        y = 0 ∨ mkComplexRealRay x = mkComplexRealRay y) := by
    refine forall₂_congr fun x hx ↦ ?_
    have hsub : (measurementSpanReal Φ x = (Submodule.span ℝ {realImagStack M (Complex.I • x)})ᗮ) ↔
        (measurementSpanReal Φ x)ᗮ ≤ Submodule.span ℝ {realImagStack M (Complex.I • x)} := by
      constructor
      · intro heq
        rw [heq, Submodule.orthogonal_orthogonal]
      · intro hle
        have heq_orth :
            (measurementSpanReal Φ x)ᗮ = Submodule.span ℝ {realImagStack M (Complex.I • x)} :=
          le_antisymm hle (span_realImagStack_I_smul_le_orthogonal_measurementSpanReal Φ x)
        calc
          measurementSpanReal Φ x = (measurementSpanReal Φ x)ᗮᗮ :=
            (Submodule.orthogonal_orthogonal _).symm
          _ = (Submodule.span ℝ {realImagStack M (Complex.I • x)})ᗮ := by rw [heq_orth]
    rw [hsub]
    constructor
    · intro hle y hy
      have hmem_orth : realImagStack M (Complex.I • y) ∈ (measurementSpanReal Φ x)ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro w hw
        rw [measurementSpanReal_def] at hw
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
        · rintro _ ⟨n, rfl⟩
          rw [inner_realImagStack, inner_smul_left, inner_smul_right, inner_conj_symm,
            ← inner_conj_symm (Φ n) y]
          have hprod : ⟪x, Φ n⟫_ℂ * (Complex.I * starRingEnd ℂ ⟪y, Φ n⟫_ℂ) =
              Complex.I * (⟪x, Φ n⟫_ℂ * star ⟪y, Φ n⟫_ℂ) := by
            rw [Complex.star_def]
            ring
          rw [hprod]
          have hre_I : (Complex.I * (⟪x, Φ n⟫_ℂ * star ⟪y, Φ n⟫_ℂ)).re =
              -(⟪x, Φ n⟫_ℂ * star ⟪y, Φ n⟫_ℂ).im := by
            simp [Complex.mul_re]
          rw [hre_I, hy n, neg_zero]
        · simp
        · intro a b _ _ ha hb
          rw [inner_add_left, ha, hb, add_zero]
        · intro c a _ ha
          rw [inner_smul_left, ha, mul_zero]
      have hmem_span := hle hmem_orth
      rw [Submodule.mem_span_singleton] at hmem_span
      obtain ⟨r, hr⟩ := hmem_span
      have hsm : realImagStack M ((r : ℂ) • (Complex.I • x)) = realImagStack M (Complex.I • y) := by
        change realImagStack M (r • (Complex.I • x)) = realImagStack M (Complex.I • y)
        rw [(realImagStack M).map_smul r (Complex.I • x), hr]
      have hIy : Complex.I • ((r : ℂ) • x) = Complex.I • y := by
        rw [smul_smul, mul_comm Complex.I (r : ℂ), ← smul_smul]
        exact (realImagStack M).injective hsm
      have hy_eq : y = (r : ℂ) • x := by
        have h' := congrArg (fun v ↦ (-Complex.I) • v) hIy
        simpa [smul_smul] using h'.symm
      by_cases hr0 : r = 0
      · left
        rw [hy_eq, hr0, Complex.ofReal_zero, zero_smul]
      · right
        exact mkComplexRealRay_eq_iff.mpr ⟨r, hr0, hy_eq⟩
    · intro hforall w hw
      obtain ⟨z, hz⟩ := (realImagStack M).surjective w
      set y : EuclideanSpace ℂ (Fin M) := (-Complex.I) • z
      have hw_eq : w = realImagStack M (Complex.I • y) := by
        rw [← hz]
        congr 1
        simp [y, smul_smul]
      have hy : ∀ n : Fin N, (⟪x, Φ n⟫_ℂ * star ⟪y, Φ n⟫_ℂ).im = 0 := by
        intro n
        have hperp : ⟪realImagStack M (⟪Φ n, x⟫_ℂ • Φ n), realImagStack M (Complex.I • y)⟫_ℝ =
            0 := by
          rw [← hw_eq]
          rw [Submodule.mem_orthogonal] at hw
          exact hw _ (by
            rw [measurementSpanReal_def]
            exact Submodule.subset_span ⟨n, rfl⟩)
        rw [inner_realImagStack, inner_smul_left, inner_smul_right, inner_conj_symm,
          ← inner_conj_symm (Φ n) y,
          show ⟪x, Φ n⟫_ℂ * (Complex.I * starRingEnd ℂ ⟪y, Φ n⟫_ℂ) =
            Complex.I * (⟪x, Φ n⟫_ℂ * star ⟪y, Φ n⟫_ℂ) by
              rw [Complex.star_def]
              ring] at hperp
        have hre_I : (Complex.I * (⟪x, Φ n⟫_ℂ * star ⟪y, Φ n⟫_ℂ)).re =
            -(⟪x, Φ n⟫_ℂ * star ⟪y, Φ n⟫_ℂ).im := by
          simp [Complex.mul_re]
        linarith
      rcases hforall y hy with hy0 | hray
      · rw [hw_eq, hy0, smul_zero, map_zero]
        exact Submodule.zero_mem _
      · rw [mkComplexRealRay_eq_iff] at hray
        obtain ⟨r, -, hy_eq⟩ := hray
        have hvw : Complex.I • y = r • (Complex.I • x) := by
          rw [hy_eq, smul_smul, mul_comm Complex.I (r : ℂ), ← smul_smul]
          rfl
        rw [hw_eq, hvw, (realImagStack M).map_smul r (Complex.I • x)]
        exact Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_singleton _))
  rw [hkey]
  simp only [arg_sq_eq_or_zero_iff_im_mul_star_eq_zero]
  constructor
  · intro h x y hxy
    by_cases hx : x = 0
    · exact Or.inl hx
    · exact Or.inr (h x hx y hxy)
  · intro h x hx y hxy
    rcases h x y hxy with hx0 | hy0 | hray
    · exact (hx hx0).elim
    · exact Or.inl hy0
    · exact Or.inr hray

end PhaseOnly

/-! ### Complex Complement Property and Counterexample -/

section ComplexComplementProperty

/-- If complex intensity measurements `𝒜` are injective on `ℂ^M / 𝕋`, then the squared
inner-product map `ℬ : ℂ^M / {±1} → ℂ^N` is also injective. -/
theorem injective_sqInnerQuotient_of_injective_intensityQuotientComplex {M N : ℕ}
    {Φ : Fin N → EuclideanSpace ℂ (Fin M)}
    (h : Function.Injective (intensityQuotientComplex Φ)) :
    Function.Injective (sqInnerQuotient Φ) := by
  intro q₁ q₂ hEq
  obtain ⟨x, rfl⟩ := mkComplexSign_surjective q₁
  obtain ⟨y, rfl⟩ := mkComplexSign_surjective q₂
  have hsq : ∀ n : Fin N, ⟪Φ n, x⟫_ℂ ^ 2 = ⟪Φ n, y⟫_ℂ ^ 2 := by
    intro n
    have := congrArg (fun v : EuclideanSpace ℂ (Fin N) ↦ v n) hEq
    simpa [sqInnerQuotient_mk] using this
  have hA : intensityQuotientComplex Φ (mkComplexPhase x) =
      intensityQuotientComplex Φ (mkComplexPhase y) := by
    rw [intensityQuotientComplex_mk, intensityQuotientComplex_mk]
    ext n
    rw [intensityMap_apply, intensityMap_apply]
    have hnorm : ‖⟪Φ n, x⟫_ℂ ^ 2‖ = ‖⟪Φ n, y⟫_ℂ ^ 2‖ := congrArg norm (hsq n)
    simpa [norm_pow] using hnorm
  obtain ⟨ω, hω, hy_ω⟩ := mkComplexPhase_eq_iff.mp (h hA)
  have harg : ∀ n : Fin N, Complex.arg (⟪x, Φ n⟫_ℂ ^ 2) = Complex.arg (⟪y, Φ n⟫_ℂ ^ 2) ∨
      ⟪x, Φ n⟫_ℂ = 0 ∨ ⟪y, Φ n⟫_ℂ = 0 := by
    intro n
    left
    rw [arg_inner_sq_eq_iff, hsq n]
  have hray := (injective_intensityQuotientComplex_iff_phaseOnly Φ).mp h x y harg
  rw [mkComplexSign_eq_iff]
  rcases hray with rfl | rfl | hmk_ray
  · left
    rw [hy_ω, smul_zero]
  · left
    have hω0 : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω]; exact one_ne_zero)
    exact (smul_eq_zero.mp hy_ω.symm).resolve_left hω0
  · obtain ⟨r, -, hy_r⟩ := mkComplexRealRay_eq_iff.mp hmk_ray
    by_cases hx0 : x = 0
    · left
      rw [hy_ω, hx0, smul_zero]
    · have hωr : ω = (r : ℂ) := smul_left_injective ℂ hx0 (hy_ω.symm.trans hy_r)
      have hr_abs : |r| = 1 := by
        simpa [hωr, Real.norm_eq_abs] using hω
      rcases abs_eq zero_le_one |>.mp hr_abs with rfl | rfl
      · left
        rw [hy_r, Complex.ofReal_one, one_smul]
      · right
        rw [hy_r, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, neg_neg]

/-- If `u + v = i(u - v)`, then `u + v` and `u - v` define the same equivalence class modulo
the complex unit circle `𝕋`. -/
theorem mkComplexPhase_add_eq_sub_of_eq_I_smul_sub {M : ℕ}
    {u v : EuclideanSpace ℂ (Fin M)} (h : u + v = Complex.I • (u - v)) :
    mkComplexPhase (u + v) = mkComplexPhase (u - v) :=
  (mkComplexPhase_eq_iff.mpr ⟨Complex.I, Complex.norm_I, h⟩).symm

/-- For every `1 ≤ M`, there exist nonzero vectors `u, v ∈ ℂ^M` satisfying `u + v = i(u - v)`
(hence `u + v ≠ ±(u - v)` yet `u + v ≡ u - v mod 𝕋`), illustrating why the real complement
property argument does not directly extend to `ℂ^M / 𝕋`. -/
theorem exists_add_ne_pm_sub_and_mkComplexPhase_eq {M : ℕ} (hM : 1 ≤ M) :
    ∃ u v : EuclideanSpace ℂ (Fin M),
      u ≠ 0 ∧ v ≠ 0 ∧ u + v = Complex.I • (u - v) ∧
        u + v ≠ u - v ∧ u + v ≠ -(u - v) ∧
        mkComplexPhase (u + v) = mkComplexPhase (u - v) := by
  let i₀ : Fin M := ⟨0, hM⟩
  let u : EuclideanSpace ℂ (Fin M) := EuclideanSpace.single i₀ 1
  let v : EuclideanSpace ℂ (Fin M) := EuclideanSpace.single i₀ Complex.I
  have hu : u ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun w : EuclideanSpace ℂ (Fin M) ↦ w i₀) h0
    simp [u] at hcoord
  have hv : v ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun w : EuclideanSpace ℂ (Fin M) ↦ w i₀) h0
    simp [v] at hcoord
  have hI : u + v = Complex.I • (u - v) := by
    ext j
    simp only [u, v, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.single_apply,
      smul_eq_mul]
    split_ifs
    · rw [mul_sub, mul_one, Complex.I_mul_I]
      ring
    · simp
  refine ⟨u, v, hu, hv, hI, ?_, ?_, mkComplexPhase_add_eq_sub_of_eq_I_smul_sub hI⟩
  · intro heq
    have hv2 : (2 : ℂ) • v = 0 := by
      have h0 : u + v - (u - v) = 0 := by rw [heq, sub_self]
      rw [two_smul]
      abel_nf at h0 ⊢
      exact h0
    rcases smul_eq_zero.mp hv2 with h2 | hv0
    · norm_num at h2
    · exact hv hv0
  · intro heq
    have hu2 : (2 : ℂ) • u = 0 := by
      have h0 : u + v + (u - v) = 0 := by rw [heq, neg_add_cancel]
      rw [two_smul]
      abel_nf at h0 ⊢
      exact h0
    rcases smul_eq_zero.mp hu2 with h2 | hu0
    · norm_num at h2
    · exact hu hu0

/-- The complex complement property is necessary for complex intensity measurements to be
injective. -/
theorem isComplementProperty_of_injective_intensityQuotientComplex {M N : ℕ}
    {Φ : Fin N → EuclideanSpace ℂ (Fin M)}
    (h : Function.Injective (intensityQuotientComplex Φ)) :
    IsComplementProperty (𝕜 := ℂ) Φ := by
  have hB := injective_sqInnerQuotient_of_injective_intensityQuotientComplex h
  by_contra hnot
  obtain ⟨S, u, hu, v, hv, hSu, hSv⟩ := (not_isComplementProperty_iff Φ).mp hnot
  have hB_eq : sqInnerQuotient Φ (mkComplexSign (u + v)) =
      sqInnerQuotient Φ (mkComplexSign (u - v)) := by
    ext n
    rw [sqInnerQuotient_mk, sqInnerQuotient_mk]
    by_cases hn : n ∈ S
    · have hun : ⟪Φ n, u⟫_ℂ = 0 := hSu n hn
      rw [inner_add_right, inner_sub_right, hun, zero_add, zero_sub, neg_sq]
    · have hvn : ⟪Φ n, v⟫_ℂ = 0 := hSv n (Finset.mem_compl.mpr hn)
      rw [inner_add_right, inner_sub_right, hvn, add_zero, sub_zero]
  have hmk : mkComplexSign (u + v) = mkComplexSign (u - v) := hB hB_eq
  rw [mkComplexSign_eq_iff] at hmk
  rcases hmk with hpos | hneg
  · have hv0 : (2 : ℂ) • v = 0 := by
      have h' : u + v - (u - v) = 0 := by rw [hpos, sub_self]
      rw [two_smul]
      abel_nf at h' ⊢
      exact h'
    rcases smul_eq_zero.mp hv0 with h2 | hvz
    · norm_num at h2
    · exact hv hvz
  · have hu0 : (2 : ℂ) • u = 0 := by
      have h' : u + v + (u - v) = 0 := by rw [hneg, neg_add_cancel]
      rw [two_smul]
      abel_nf at h' ⊢
      exact h'
    rcases smul_eq_zero.mp hu0 with h2 | huz
    · norm_num at h2
    · exact hu huz

/-- The real three-vector ensemble `(1, 0), (0, 1), (1, 1)` in `ℂ²`, witnessing that the
complex complement property does not imply complex injectivity. -/
def realThreeFrame2D : Fin 3 → EuclideanSpace ℂ (Fin 2) := fun n ↦
  match n with
  | 0 => WithLp.toLp 2 fun j ↦ if j = 0 then 1 else 0
  | 1 => WithLp.toLp 2 fun j ↦ if j = 0 then 0 else 1
  | 2 => WithLp.toLp 2 fun _ ↦ 1

/-- Definitional unfolding of `realThreeFrame2D`. -/
theorem realThreeFrame2D_def :
    realThreeFrame2D = fun n : Fin 3 ↦
      match n with
      | 0 => WithLp.toLp 2 fun j : Fin 2 ↦ if j = 0 then 1 else 0
      | 1 => WithLp.toLp 2 fun j : Fin 2 ↦ if j = 0 then 0 else 1
      | 2 => WithLp.toLp 2 fun _ : Fin 2 ↦ 1 := by
  rfl

@[simp, grind =]
theorem realThreeFrame2D_zero (j : Fin 2) :
    realThreeFrame2D 0 j = if j = 0 then 1 else 0 := by
  rfl

@[simp, grind =]
theorem realThreeFrame2D_one (j : Fin 2) :
    realThreeFrame2D 1 j = if j = 0 then 0 else 1 := by
  rfl

@[simp, grind =]
theorem realThreeFrame2D_two (j : Fin 2) :
    realThreeFrame2D 2 j = 1 := by
  rfl

private lemma inner_realThreeFrame2D_zero (w : EuclideanSpace ℂ (Fin 2)) :
    ⟪realThreeFrame2D 0, w⟫_ℂ = w 0 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]

private lemma inner_realThreeFrame2D_one (w : EuclideanSpace ℂ (Fin 2)) :
    ⟪realThreeFrame2D 1, w⟫_ℂ = w 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]

private lemma inner_realThreeFrame2D_two (w : EuclideanSpace ℂ (Fin 2)) :
    ⟪realThreeFrame2D 2, w⟫_ℂ = w 0 + w 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]

private lemma eq_zero_of_two_inner_realThreeFrame2D_zero {T : Finset (Fin 3)}
    {w : EuclideanSpace ℂ (Fin 2)} (hTw : ∀ n ∈ T, ⟪realThreeFrame2D n, w⟫_ℂ = 0)
    (hcard : 2 ≤ T.card) : w = 0 := by
  have h01 : 0 ∈ T ∧ 1 ∈ T ∨ 0 ∈ T ∧ 2 ∈ T ∨ 1 ∈ T ∧ 2 ∈ T := by
    by_cases h0 : (0 : Fin 3) ∈ T <;> by_cases h1 : (1 : Fin 3) ∈ T <;>
      by_cases h2 : (2 : Fin 3) ∈ T
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr (Or.inl ⟨h0, h2⟩)
    · have hsub : T ⊆ {(0 : Fin 3)} := fun i hi ↦ by
        fin_cases i <;> simp_all
      have hle : T.card ≤ 1 := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
      omega
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
    · have hsub : T ⊆ {(1 : Fin 3)} := fun i hi ↦ by
        fin_cases i <;> simp_all
      have hle : T.card ≤ 1 := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
      omega
    · have hsub : T ⊆ {(2 : Fin 3)} := fun i hi ↦ by
        fin_cases i <;> simp_all
      have hle : T.card ≤ 1 := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
      omega
    · have hsub : T ⊆ ∅ := fun i hi ↦ by
        fin_cases i <;> simp_all
      have hle : T.card ≤ 0 := (Finset.card_le_card hsub).trans_eq Finset.card_empty
      omega
  have hw01 : w 0 = 0 ∧ w 1 = 0 := by
    rcases h01 with ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
    · have e0 := hTw 0 h0
      have e1 := hTw 1 h1
      rw [inner_realThreeFrame2D_zero] at e0
      rw [inner_realThreeFrame2D_one] at e1
      exact ⟨e0, e1⟩
    · have e0 := hTw 0 h0
      have e2 := hTw 2 h2
      rw [inner_realThreeFrame2D_zero] at e0
      rw [inner_realThreeFrame2D_two, e0, zero_add] at e2
      exact ⟨e0, e2⟩
    · have e1 := hTw 1 h1
      have e2 := hTw 2 h2
      rw [inner_realThreeFrame2D_one] at e1
      rw [inner_realThreeFrame2D_two, e1, add_zero] at e2
      exact ⟨e2, e1⟩
  ext j
  fin_cases j
  · exact hw01.1
  · exact hw01.2

/-- The ensemble `realThreeFrame2D` satisfies the complex complement property. -/
theorem isComplementProperty_realThreeFrame2D :
    IsComplementProperty (𝕜 := ℂ) realThreeFrame2D := by
  by_contra hnot
  obtain ⟨S, u, hu, v, hv, hSu, hSv⟩ := (not_isComplementProperty_iff realThreeFrame2D).mp hnot
  have hsum : S.card + Sᶜ.card = 3 := by
    simp
  have hge : 2 ≤ S.card ∨ 2 ≤ Sᶜ.card := by omega
  rcases hge with hS | hSc
  · exact hu (eq_zero_of_two_inner_realThreeFrame2D_zero hSu hS)
  · exact hv (eq_zero_of_two_inner_realThreeFrame2D_zero hSv hSc)

/-- The ensemble `realThreeFrame2D` fails to yield injective complex intensity measurements:
`(1, i)` and `(1, -i)` have identical intensities `(1, 1, 2)`. -/
theorem not_injective_intensityQuotientComplex_realThreeFrame2D :
    ¬ Function.Injective (intensityQuotientComplex realThreeFrame2D) := by
  intro hinj
  let x : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun j : Fin 2 ↦ if j = 0 then 1 else Complex.I
  let y : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun j : Fin 2 ↦ if j = 0 then 1 else -Complex.I
  have hmap : intensityQuotientComplex realThreeFrame2D (mkComplexPhase x) =
      intensityQuotientComplex realThreeFrame2D (mkComplexPhase y) := by
    rw [intensityQuotientComplex_mk, intensityQuotientComplex_mk]
    ext n
    rw [intensityMap_apply, intensityMap_apply]
    fin_cases n <;> dsimp
    · rw [inner_realThreeFrame2D_zero, inner_realThreeFrame2D_zero]
      simp [x, y]
    · rw [inner_realThreeFrame2D_one, inner_realThreeFrame2D_one]
      simp [x, y]
    · rw [inner_realThreeFrame2D_two, inner_realThreeFrame2D_two]
      have hx0 : x 0 = 1 := rfl
      have hx1 : x 1 = Complex.I := rfl
      have hy0 : y 0 = 1 := rfl
      have hy1 : y 1 = -Complex.I := rfl
      rw [hx0, hx1, hy0, hy1, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.normSq_apply]
      simp
  obtain ⟨c, -, hycx⟩ := mkComplexPhase_eq_iff.mp (hinj hmap)
  have h0 : y 0 = c * x 0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hycx
  have h1 : y 1 = c * x 1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hycx
  have hc : c = 1 := by
    simpa [x, y] using h0.symm
  have hI : -Complex.I = Complex.I := by
    simpa [x, y, hc] using h1
  have hI0 : (2 : ℂ) * Complex.I = 0 := by
    calc
      (2 : ℂ) * Complex.I = Complex.I - (-Complex.I) := by ring
      _ = Complex.I - Complex.I := by rw [hI]
      _ = 0 := sub_self _
  have h20 : (2 : ℂ) ≠ 0 := by norm_num
  exact Complex.I_ne_zero ((mul_eq_zero.mp hI0).resolve_left h20)

/-- The complex complement property does not suffice for injectivity of complex intensity
measurements. -/
theorem exists_isComplementProperty_and_not_injective_intensityQuotientComplex :
    ∃ (M N : ℕ) (Φ : Fin N → EuclideanSpace ℂ (Fin M)),
      IsComplementProperty (𝕜 := ℂ) Φ ∧ ¬ Function.Injective (intensityQuotientComplex Φ) :=
  ⟨2, 3, realThreeFrame2D, isComplementProperty_realThreeFrame2D,
    not_injective_intensityQuotientComplex_realThreeFrame2D⟩

end ComplexComplementProperty

end Papers.arxiv_1302_4618

end
