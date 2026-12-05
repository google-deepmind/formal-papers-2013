module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_1302_4618.Injectivity
public import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

import PaperLib.LinearAlgebra.Matrix.Spark
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Rank-Nullity, the HMW Test, and the 4M - 4 Conjecture

Complex phase retrieval rank-nullity, Zariski-open genericity, real full-spark genericity,
the smallest injective measurement counts `N^*(M)` and `N^*_ℝ(M)`, the `4M - 4` conjecture for
`M = 2` and `M = 3`, the HMW injectivity test, and unitary column pruning (`arXiv:1302.4618`,
§2.2). (The `3 × 3` DFrFT counterexample is formalized in `Papers.«arxiv-1302.4618».DFrFT3`.)

## Main declarations

* `Papers.«arxiv-1302.4618».smallestInjectiveCount`,
  `Papers.«arxiv-1302.4618».smallestInjectiveCountReal`,
  `Papers.«arxiv-1302.4618».smallestInjectiveCount_two`,
  `Papers.«arxiv-1302.4618».smallestInjectiveCount_three`,
  `Papers.«arxiv-1302.4618».smallestInjectiveCountReal_eq`.
* `Papers.«arxiv-1302.4618».rankOneHermitian_eq_iff`,
  `Papers.«arxiv-1302.4618».not_injective_intensityQuotientComplex_iff_exists_rank_one_or_two`,
  `Papers.«arxiv-1302.4618».injective_intensityQuotientComplex_iff_forall_ker_rank`,
  `Papers.«arxiv-1302.4618».rank_le_two_iff_forall_submatrix_three_det_eq_zero`.
* `Papers.«arxiv-1302.4618».ensembleOfRealCoords`,
  `Papers.«arxiv-1302.4618».realCoordsOfEnsemble`,
  `Papers.«arxiv-1302.4618».ensembleOfRealCoordsEquiv`,
  `Papers.«arxiv-1302.4618».surjective_ensembleOfRealCoords`,
  `Papers.«arxiv-1302.4618».IsNonemptyZariskiOpen`,
  `Papers.«arxiv-1302.4618».IsGenericEnsembleProp`,
  `Papers.«arxiv-1302.4618».IsNonemptyZariskiOpen.isOpen`,
  `Papers.«arxiv-1302.4618».IsNonemptyZariskiOpen.dense`,
  `Papers.«arxiv-1302.4618».IsNonemptyZariskiOpen.volume_compl_eq_zero`,
  `Papers.«arxiv-1302.4618».Conjecture4M4At`,
  `Papers.«arxiv-1302.4618».Conjecture4M4`,
  `Papers.«arxiv-1302.4618».realFrameOfCoords`,
  `Papers.«arxiv-1302.4618».isNonemptyZariskiOpen_isFullSpark_real`,
  `Papers.«arxiv-1302.4618».measure_not_isFullSpark_real_eq_zero`,
  `Papers.«arxiv-1302.4618».isGeneric_isFullSpark_and_injective_real`.
* `Papers.«arxiv-1302.4618».balanFourFrame2D`,
  `Papers.«arxiv-1302.4618».ker_superAnalysisOp_balanFourFrame2D`,
  `Papers.«arxiv-1302.4618».injective_intensityQuotientComplex_balanFourFrame2D`,
  `Papers.«arxiv-1302.4618».conjecture4M4At_two`.
* `Papers.«arxiv-1302.4618».PassesHMWTest`,
  `Papers.«arxiv-1302.4618».passesHMWTest_iff_exists`,
  `Papers.«arxiv-1302.4618».injective_intensityQuotientComplex_iff_passesHMWTest`,
  `Papers.«arxiv-1302.4618».cahillFrame3x8`,
  `Papers.«arxiv-1302.4618».passesHMWTest_cahillFrame3x8`,
  `Papers.«arxiv-1302.4618».injective_intensityQuotientComplex_cahillFrame3x8`,
  `Papers.«arxiv-1302.4618».conjecture4M4At_three`,
  `Papers.«arxiv-1302.4618».concatMatrixCols`,
  `Papers.«arxiv-1302.4618».dropLastMatrixCols`,
  `Papers.«arxiv-1302.4618».injective_of_unitary_drop_last_cols`,
  `Papers.«arxiv-1302.4618».smallestInjectiveCount_le_of_unitary_triple`,
  `Papers.«arxiv-1302.4618».not_wrights_conjecture_dim_three`.

## Source correspondence

* `stability_acha_2013_10_11_mixon.tex` (§2.2, L476–801):
  `\label{prob.n star}`, real threshold `N^*_ℝ(M) = 2M - 1`, unitary column pruning (L488),
  `\label{lem.not injective rank 2}`, `3 × 3` minor characterization of rank `≤ 2` (L590–594),
  `\label{conjecture4M4}`, real full-spark genericity (L617–618), `\label{thm.4M4 true 2}`,
  `Algorithm 1`, `\label{eq.random cahill example}`, `\label{thm.4M4 true 3}`, and Wright's
  conjecture in dimension `3`.
-/

public section
noncomputable section
open scoped InnerProductSpace RealInnerProductSpace Matrix
namespace Papers.arxiv_1302_4618

/-! ### Rank-1 / Rank-2 Null-Space Characterization -/
section RankTwoCharacterization

private lemma mulVec_rankOneHermitian' {M : ℕ} (v u : EuclideanSpace ℂ (Fin M)) :
    WithLp.toLp 2 ((rankOneHermitian v : Matrix (Fin M) (Fin M) ℂ) *ᵥ u.ofLp) = ⟪v, u⟫_ℂ • v := by
  ext i; simp only [Matrix.mulVec, dotProduct, coe_rankOneHermitian, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, Pi.star_apply]
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Two rank-one Hermitian lifts `x x*` and `y y*` are equal iff `x` and `y` agree modulo `𝕋`. -/
theorem rankOneHermitian_eq_iff {M : ℕ} (x y : EuclideanSpace ℂ (Fin M)) :
    rankOneHermitian x = rankOneHermitian y ↔ mkComplexPhase x = mkComplexPhase y := by
  rw [mkComplexPhase_eq_iff]; constructor
  · intro hxy; by_cases hx : x = 0
    · refine ⟨1, by simp, ?_⟩
      have hy0 : y = 0 := by
        ext i; have hii := congrArg (fun H : HermitianMat M ↦
          (H : Matrix (Fin M) (Fin M) ℂ) i i) hxy
        simp only [hx, coe_rankOneHermitian, PiLp.zero_apply, zero_mul, star_zero] at hii
        by_contra hyi; exact mul_ne_zero hyi (star_ne_zero.mpr hyi) hii.symm
      simp [hx, hy0]
    · have hnorm_sq : ‖x‖ ^ 2 = ‖y‖ ^ 2 := by
        have hsum := congrArg (fun H : HermitianMat M ↦
          ∑ i, (H : Matrix (Fin M) (Fin M) ℂ) i i) hxy
        simp only [coe_rankOneHermitian, Complex.mul_conj', Complex.star_def,
          ← Complex.ofReal_pow] at hsum
        have hre := congrArg Complex.re hsum; simp only [Complex.re_sum, Complex.ofReal_re] at hre
        simpa [EuclideanSpace.norm_sq_eq] using hre
      have hy0 : y ≠ 0 := fun h0 ↦ hx (by
        rw [h0, norm_zero, zero_pow two_ne_zero, sq_eq_zero_iff, norm_eq_zero] at hnorm_sq
        exact hnorm_sq)
      have hmul : ⟪x, y⟫_ℂ • x = (‖y‖ ^ 2 : ℂ) • y := by
        have h1 : ⟪x, y⟫_ℂ • x = ⟪y, y⟫_ℂ • y :=
          (by rw [← mulVec_rankOneHermitian' x y, ← mulVec_rankOneHermitian' y y, hxy])
        have hiyy : ⟪y, y⟫_ℂ = (‖y‖ ^ 2 : ℂ) := (by rw [inner_self_eq_norm_sq_to_K]; norm_cast)
        rwa [hiyy] at h1
      have hyn2 : (‖y‖ ^ 2 : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hy0)
      set c : ℂ := ⟪x, y⟫_ℂ / (‖y‖ ^ 2 : ℂ)
      have hycx : y = c • x := by
        calc y = ((‖y‖ ^ 2 : ℂ)⁻¹ * (‖y‖ ^ 2 : ℂ)) • y := by rw [inv_mul_cancel₀ hyn2, one_smul]
          _ = (‖y‖ ^ 2 : ℂ)⁻¹ • (⟪x, y⟫_ℂ • x) := by rw [← smul_smul, ← hmul]
          _ = c • x := by dsimp only [c]; rw [smul_smul, div_eq_inv_mul, mul_comm]
      have hxy_n : ‖x‖ = ‖y‖ := (by nlinarith [norm_nonneg x, norm_nonneg y])
      have hc_norm : ‖c‖ = 1 := by
        have h1 : ‖y‖ = ‖c‖ * ‖x‖ := (by rw [hycx, norm_smul])
        rw [← hxy_n] at h1; exact (mul_eq_right₀ (norm_ne_zero_iff.mpr hx)).mp h1.symm
      exact ⟨c, hc_norm, hycx⟩
  · rintro ⟨c, hc, rfl⟩; ext i j; simp only [coe_rankOneHermitian, PiLp.smul_apply, smul_eq_mul,
      star_mul']
    have hcc : star c * c = 1 := (by rw [mul_comm, Complex.star_def, Complex.mul_conj', hc]; simp)
    calc x i * star (x j) = (star c * c) * (x i * star (x j)) := by rw [hcc, one_mul]
      _ = c * x i * (star c * star (x j)) := by ring

private lemma hermitianMat_eq_sum_eigenvalues {M : ℕ} (H : HermitianMat M) :
    H = ∑ k : Fin M, (Matrix.isHermitian_iff_isSelfAdjoint.mpr H.2).eigenvalues k •
      rankOneHermitian ((Matrix.isHermitian_iff_isSelfAdjoint.mpr H.2).eigenvectorBasis k) := by
  classical
  let hA := Matrix.isHermitian_iff_isSelfAdjoint.mpr H.2
  have hspec := hA.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hspec
  apply Subtype.ext; ext i j; conv_lhs => rw [hspec]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Matrix.star_apply, Matrix.IsHermitian.eigenvectorUnitary_apply,
    Submodule.coe_sum, SetLike.val_smul, Matrix.sum_apply, Matrix.smul_apply,
    coe_rankOneHermitian, Complex.real_smul, Function.comp_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [hA]; ring

private lemma det_hermitianMat_im_eq_zero {M : ℕ} (H : HermitianMat M) :
    ((H : Matrix (Fin M) (Fin M) ℂ).det).im = 0 := by
  have hstar : star (H : Matrix (Fin M) (Fin M) ℂ).det = (H : Matrix (Fin M) (Fin M) ℂ).det :=
    (by rw [← Matrix.det_conjTranspose, (Matrix.isHermitian_iff_isSelfAdjoint.mpr H.2).eq])
  have him := congrArg Complex.im hstar; simp only [Complex.star_def, Complex.conj_im] at him
  linarith

private lemma one_le_rank_of_ne_zero {M : ℕ} {H : HermitianMat M} (hH : H ≠ 0) :
    1 ≤ (H : Matrix (Fin M) (Fin M) ℂ).rank := by
  classical
  have hHerm := Matrix.isHermitian_iff_isSelfAdjoint.mpr H.2
  obtain ⟨k, hk⟩ := Function.ne_iff.mp
    (fun h0 ↦ hH (Subtype.ext (hHerm.eigenvalues_eq_zero_iff.mp h0)))
  rw [hHerm.rank_eq_card_non_zero_eigs]; exact Fintype.card_pos_iff.mpr ⟨⟨k, hk⟩⟩

private lemma det_hermitianMat_eq_zero_iff_rank_lt {M : ℕ} (H : HermitianMat M) :
    (H : Matrix (Fin M) (Fin M) ℂ).det = 0 ↔ (H : Matrix (Fin M) (Fin M) ℂ).rank < M := by
  classical
  have hHerm := Matrix.isHermitian_iff_isSelfAdjoint.mpr H.2
  rw [hHerm.det_eq_prod_eigenvalues, Finset.prod_eq_zero_iff, hHerm.rank_eq_card_non_zero_eigs,
    Fintype.card_subtype]; constructor
  · rintro ⟨i, _, hi⟩; have hi0 : hHerm.eigenvalues i = 0 := (by simpa using hi)
    have hss : (Finset.univ.filter fun j : Fin M ↦ hHerm.eigenvalues j ≠ 0) ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq ↦
        (Finset.mem_filter.mp (show i ∈ Finset.univ.filter (fun j : Fin M ↦
          hHerm.eigenvalues j ≠ 0) from by rw [heq]; exact Finset.mem_univ i)).2 hi0⟩
    simpa [Finset.card_univ] using Finset.card_lt_card hss
  · intro hlt; by_contra hne; push Not at hne
    have hfilt : (Finset.univ.filter fun i : Fin M ↦ hHerm.eigenvalues i ≠ 0) = Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact fun h0 ↦ hne i (Finset.mem_univ i) (by simp [h0])
    rw [hfilt, Finset.card_univ, Fintype.card_fin] at hlt; exact (lt_irrefl M) hlt

/-- **Rank-1 / Rank-2 Null-Space Characterization**: complex intensity measurements `𝒜` fail to
be injective iff `ker (superAnalysisOp Φ)` contains a Hermitian matrix of rank `1` or `2`. -/
theorem not_injective_intensityQuotientComplex_iff_exists_rank_one_or_two {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℂ (Fin M)) : ¬ Function.Injective (intensityQuotientComplex Φ) ↔
      ∃ H ∈ LinearMap.ker (superAnalysisOp Φ),
        (H : Matrix (Fin M) (Fin M) ℂ).rank = 1 ∨ (H : Matrix (Fin M) (Fin M) ℂ).rank = 2 := by
  classical
  constructor
  · intro hnot; simp only [Function.Injective, not_forall] at hnot
    obtain ⟨q₁, q₂, hEq, hne⟩ := hnot
    obtain ⟨x, rfl⟩ : ∃ x, mkComplexPhase x = q₁ :=
      Quotient.inductionOn q₁ fun x ↦ ⟨x, mkComplexPhase_def x⟩
    obtain ⟨y, rfl⟩ : ∃ y, mkComplexPhase y = q₂ :=
      Quotient.inductionOn q₂ fun y ↦ ⟨y, mkComplexPhase_def y⟩
    rw [intensityQuotientComplex_mk, intensityQuotientComplex_mk] at hEq
    let H : HermitianMat M := rankOneHermitian x - rankOneHermitian y
    have hHker : H ∈ LinearMap.ker (superAnalysisOp Φ) := by
      rw [LinearMap.mem_ker]; simp only [H, superAnalysisOp_rankOneHermitian_sub, hEq, sub_self]
    have hHne : H ≠ 0 := fun h0 ↦ hne ((rankOneHermitian_eq_iff x y).mp (sub_eq_zero.mp h0))
    have hle1 := one_le_rank_of_ne_zero hHne
    have hle2 : (H : Matrix (Fin M) (Fin M) ℂ).rank ≤ 2 := by
      have hrange : LinearMap.range (H : Matrix (Fin M) (Fin M) ℂ).mulVecLin ≤
          Submodule.span ℂ ({x.ofLp, y.ofLp} : Set (Fin M → ℂ)) := by
        rintro _ ⟨v, rfl⟩
        have hmul : (H : Matrix (Fin M) (Fin M) ℂ) *ᵥ v = (∑ j : Fin M, star (x j) * v j) •
            x.ofLp - (∑ j : Fin M, star (y j) * v j) • y.ofLp := by
          ext i; dsimp [H]; simp only [Matrix.sub_apply, Matrix.mulVec, dotProduct,
            coe_rankOneHermitian, sub_mul, Complex.star_def]
          rw [Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
          congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [Matrix.mulVecLin_apply, hmul]; exact Submodule.sub_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
      refine (Submodule.finrank_mono hrange).trans ((finrank_span_le_card _).trans ?_)
      calc ({x.ofLp, y.ofLp} : Set (Fin M → ℂ)).toFinset.card
          = ({x.ofLp, y.ofLp} : Finset (Fin M → ℂ)).card := by simp
        _ ≤ 2 := Finset.card_le_two
    exact ⟨H, hHker, by omega⟩
  · rintro ⟨H, hHker, hrank⟩ hinj; rw [LinearMap.mem_ker] at hHker
    have hHerm := Matrix.isHermitian_iff_isSelfAdjoint.mpr H.2
    have hsum_A : ∑ k : Fin M,
        hHerm.eigenvalues k • intensityMap Φ (hHerm.eigenvectorBasis k) = 0 := by
      have hmap := congrArg (superAnalysisOp Φ) (hermitianMat_eq_sum_eigenvalues H)
      rw [hHker, map_sum] at hmap
      simp only [map_smul, superAnalysisOp_rankOneHermitian] at hmap; exact hmap.symm
    let S : Finset (Fin M) := Finset.univ.filter fun k : Fin M ↦ hHerm.eigenvalues k ≠ 0
    have hS_sum : ∑ k ∈ S, hHerm.eigenvalues k • intensityMap Φ (hHerm.eigenvectorBasis k) = 0 := by
      rw [← hsum_A, Finset.sum_filter]
      exact Finset.sum_congr rfl fun k _ ↦ by by_cases hk : hHerm.eigenvalues k = 0 <;> simp [hk]
    have hScard : S.card = (H : Matrix (Fin M) (Fin M) ℂ).rank :=
      (by rw [hHerm.rank_eq_card_non_zero_eigs, Fintype.card_subtype])
    rcases hrank with hr1 | hr2
    · rw [← hScard, Finset.card_eq_one] at hr1; obtain ⟨k, hk⟩ := hr1
      have hm : k ∈ S := (by rw [hk]; exact Finset.mem_singleton_self k)
      rw [hk, Finset.sum_singleton] at hS_sum
      have hAk := (smul_eq_zero.mp hS_sum).resolve_left (Finset.mem_filter.mp hm).2
      have hq : mkComplexPhase (hHerm.eigenvectorBasis k) = mkComplexPhase 0 := by
        apply hinj
        rw [intensityQuotientComplex_mk, intensityQuotientComplex_mk, hAk, intensityMap_zero]
      exact hHerm.eigenvectorBasis.orthonormal.ne_zero k
        (mkComplexPhase_eq_zero_iff.mp (hq.trans (zero_complexPhaseQuotient_def M).symm))
    · rw [← hScard, Finset.card_eq_two] at hr2; obtain ⟨k₁, k₂, hne, hk⟩ := hr2
      have hm₁ : k₁ ∈ S := (by rw [hk]; exact Finset.mem_insert_self k₁ {k₂})
      have hm₂ : k₂ ∈ S := (by
        rw [hk]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self k₂))
      have hlam₁ := (Finset.mem_filter.mp hm₁).2; have hlam₂ := (Finset.mem_filter.mp hm₂).2
      rw [hk, Finset.sum_pair hne] at hS_sum
      let u₁ := hHerm.eigenvectorBasis k₁; let u₂ := hHerm.eigenvectorBasis k₂
      let x : EuclideanSpace ℂ (Fin M) := (√|hHerm.eigenvalues k₁| : ℂ) • u₁
      let y : EuclideanSpace ℂ (Fin M) := (√|hHerm.eigenvalues k₂| : ℂ) • u₂
      have hA_scale : ∀ k : Fin M, intensityMap Φ ((√|hHerm.eigenvalues k| : ℂ) •
          hHerm.eigenvectorBasis k) = |hHerm.eigenvalues k| •
            intensityMap Φ (hHerm.eigenvectorBasis k) := fun k ↦ by
        rw [intensityMap_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (abs_nonneg _)]
      have hA_x := hA_scale k₁; have hA_y := hA_scale k₂
      have hsame : (0 < hHerm.eigenvalues k₁ ∧ 0 < hHerm.eigenvalues k₂) ∨
          (hHerm.eigenvalues k₁ < 0 ∧ hHerm.eigenvalues k₂ < 0) →
          intensityMap Φ x = intensityMap Φ y := fun hs ↦ by
        ext n; have hSn := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v n) hS_sum
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hSn
        have hnn₁ : 0 ≤ intensityMap Φ u₁ n := (by rw [intensityMap_apply]; positivity)
        have hnn₂ : 0 ≤ intensityMap Φ u₂ n := (by rw [intensityMap_apply]; positivity)
        have hb : intensityMap Φ u₁ n = 0 ∧ intensityMap Φ u₂ n = 0 := by
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by nlinarith, by nlinarith⟩
        rw [hA_x, hA_y, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
          hb.1, hb.2, mul_zero, mul_zero]
      have hA_eq : intensityMap Φ x = intensityMap Φ y := by
        rcases lt_or_gt_of_ne hlam₁ with h1 | h1 <;> rcases lt_or_gt_of_ne hlam₂ with h2 | h2
        · exact hsame (Or.inr ⟨h1, h2⟩)
        · rw [hA_x, hA_y, abs_of_neg h1, abs_of_pos h2]
          simpa [neg_smul] using neg_eq_of_add_eq_zero_right hS_sum
        · rw [hA_x, hA_y, abs_of_pos h1, abs_of_neg h2]
          simpa [neg_smul] using (neg_eq_of_add_eq_zero_left hS_sum).symm
        · exact hsame (Or.inl ⟨h1, h2⟩)
      have hq : mkComplexPhase x = mkComplexPhase y :=
        hinj (by rw [intensityQuotientComplex_mk, intensityQuotientComplex_mk, hA_eq])
      obtain ⟨c, hc, hycx⟩ := mkComplexPhase_eq_iff.mp hq
      have hinner := congrArg (fun v ↦ ⟪u₁, v⟫_ℂ) hycx
      rw [inner_smul_right, hHerm.eigenvectorBasis.orthonormal.2 hne, mul_zero, inner_smul_right,
        inner_smul_right, inner_self_eq_norm_sq_to_K, hHerm.eigenvectorBasis.orthonormal.1 k₁]
        at hinner
      simp only [one_pow, RCLike.ofReal_one, mul_one] at hinner
      exact mul_ne_zero (norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero))
        (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (abs_pos.mpr hlam₁)))) hinner.symm

/-- Contrapositive of the rank-1/rank-2 characterization. -/
theorem injective_intensityQuotientComplex_iff_forall_ker_rank {M N : ℕ}
    (Φ : Fin N → EuclideanSpace ℂ (Fin M)) : Function.Injective (intensityQuotientComplex Φ) ↔
      ∀ H ∈ LinearMap.ker (superAnalysisOp Φ),
        (H : Matrix (Fin M) (Fin M) ℂ).rank ≠ 1 ∧ (H : Matrix (Fin M) (Fin M) ℂ).rank ≠ 2 := by
  rw [← not_not (a := Function.Injective (intensityQuotientComplex Φ)),
    not_injective_intensityQuotientComplex_iff_exists_rank_one_or_two]; push Not; rfl

private lemma injective_intensityQuotientComplex_of_comp {M N K : ℕ}
    {Φ : Fin N → EuclideanSpace ℂ (Fin M)} (f : Fin K → Fin N)
    (hinj : Function.Injective (intensityQuotientComplex (Φ ∘ f))) :
    Function.Injective (intensityQuotientComplex Φ) := by
  intro q₁ q₂ hEq
  obtain ⟨x, rfl⟩ : ∃ x, mkComplexPhase x = q₁ :=
    Quotient.inductionOn q₁ fun x ↦ ⟨x, mkComplexPhase_def x⟩
  obtain ⟨y, rfl⟩ : ∃ y, mkComplexPhase y = q₂ :=
    Quotient.inductionOn q₂ fun y ↦ ⟨y, mkComplexPhase_def y⟩
  rw [intensityQuotientComplex_mk, intensityQuotientComplex_mk] at hEq
  apply hinj; rw [intensityQuotientComplex_mk, intensityQuotientComplex_mk]
  ext k; simpa [intensityMap_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v (f k)) hEq

end RankTwoCharacterization

/-! ### Real Coordinates, Zariski-Open Genericity, and the 4M - 4 Conjecture -/
section ZariskiAndConjecture4M4

/-- Parameterize an `N`-vector complex ensemble in `ℂ^M` by `2MN` real coordinates. -/
def ensembleOfRealCoords {M N : ℕ} (x : Fin N × Fin (2 * M) → ℝ) :
    Fin N → EuclideanSpace ℂ (Fin M) :=
  fun n ↦ (realImagStack M).symm (WithLp.toLp 2 fun k ↦ x (n, k))

/-- Definitional unfolding of `ensembleOfRealCoords`. -/
theorem ensembleOfRealCoords_def {M N : ℕ} (x : Fin N × Fin (2 * M) → ℝ) : ensembleOfRealCoords x =
    fun n ↦ (realImagStack M).symm (WithLp.toLp 2 fun k ↦ x (n, k)) := by rfl

@[simp, grind =]
theorem ensembleOfRealCoords_apply {M N : ℕ} (x : Fin N × Fin (2 * M) → ℝ) (n : Fin N)
    (m : Fin M) : ensembleOfRealCoords x n m =
      ⟨x (n, Fin.cast (two_mul M).symm (Fin.castAdd M m)),
       x (n, Fin.cast (two_mul M).symm (Fin.natAdd M m))⟩ := by
  rw [ensembleOfRealCoords_def, realImagStack_symm_apply]

/-- Extract the `2MN` real coordinates of an `N`-vector complex ensemble in `ℂ^M`. -/
def realCoordsOfEnsemble {M N : ℕ} (Φ : Fin N → EuclideanSpace ℂ (Fin M)) :
    Fin N × Fin (2 * M) → ℝ := fun nk ↦ realImagStack M (Φ nk.1) nk.2

/-- Definitional unfolding of `realCoordsOfEnsemble`. -/
theorem realCoordsOfEnsemble_def {M N : ℕ} (Φ : Fin N → EuclideanSpace ℂ (Fin M)) :
    realCoordsOfEnsemble Φ = fun nk ↦ realImagStack M (Φ nk.1) nk.2 := by rfl

@[simp, grind =]
theorem realCoordsOfEnsemble_apply {M N : ℕ} (Φ : Fin N → EuclideanSpace ℂ (Fin M))
    (n : Fin N) (k : Fin (2 * M)) :
    realCoordsOfEnsemble Φ (n, k) = realImagStack M (Φ n) k := by rfl

/-- Equivalence between `2MN` real coordinates and `N`-vector ensembles in `ℂ^M`. -/
def ensembleOfRealCoordsEquiv (M N : ℕ) :
    (Fin N × Fin (2 * M) → ℝ) ≃ (Fin N → EuclideanSpace ℂ (Fin M)) where
  toFun := ensembleOfRealCoords; invFun := realCoordsOfEnsemble
  left_inv x := by ext ⟨n, k⟩; simp [ensembleOfRealCoords_def]
  right_inv Φ := by ext n m; rw [ensembleOfRealCoords_apply, realCoordsOfEnsemble_apply,
    realCoordsOfEnsemble_apply, realImagStack_apply_castAdd, realImagStack_apply_natAdd]

@[simp, grind =]
theorem ensembleOfRealCoordsEquiv_apply {M N : ℕ} (x : Fin N × Fin (2 * M) → ℝ) :
    ensembleOfRealCoordsEquiv M N x = ensembleOfRealCoords x := by rfl

@[simp, grind =]
theorem ensembleOfRealCoordsEquiv_symm_apply {M N : ℕ} (Φ : Fin N → EuclideanSpace ℂ (Fin M)) :
    (ensembleOfRealCoordsEquiv M N).symm Φ = realCoordsOfEnsemble Φ := by rfl

/-- Every `N`-vector complex ensemble in `ℂ^M` arises from real coordinates. -/
theorem surjective_ensembleOfRealCoords (M N : ℕ) :
    Function.Surjective (ensembleOfRealCoords (M := M) (N := N)) :=
  (ensembleOfRealCoordsEquiv M N).surjective

/-- A subset `U ⊆ (ι → ℝ)` is **nonempty Zariski-open** if it is the complement of a proper
real algebraic variety defined by a finite set `S` of real multivariate polynomials. -/
def IsNonemptyZariskiOpen {ι : Type*} (U : Set (ι → ℝ)) : Prop :=
  ∃ S : Finset (MvPolynomial ι ℝ), (∃ x : ι → ℝ, ∃ P ∈ S, MvPolynomial.eval x P ≠ 0) ∧
    U = {x : ι → ℝ | ∃ P ∈ S, MvPolynomial.eval x P ≠ 0}

/-- Definitional unfolding of `IsNonemptyZariskiOpen`. -/
theorem isNonemptyZariskiOpen_def {ι : Type*} (U : Set (ι → ℝ)) : IsNonemptyZariskiOpen U =
    ∃ S : Finset (MvPolynomial ι ℝ), (∃ x : ι → ℝ, ∃ P ∈ S, MvPolynomial.eval x P ≠ 0) ∧
      U = {x : ι → ℝ | ∃ P ∈ S, MvPolynomial.eval x P ≠ 0} := by rfl

/-- The nonvanishing locus of a non-identically-zero polynomial is nonempty Zariski-open. -/
theorem isNonemptyZariskiOpen_setOf_eval_ne_zero {ι : Type*} (P : MvPolynomial ι ℝ)
    (hP : ∃ x : ι → ℝ, MvPolynomial.eval x P ≠ 0) :
    IsNonemptyZariskiOpen {x : ι → ℝ | MvPolynomial.eval x P ≠ 0} := by
  obtain ⟨x, hx⟩ := hP; exact ⟨{P}, ⟨x, P, Finset.mem_singleton_self P, hx⟩, by ext y; simp⟩

/-- Any nonempty Zariski-open set is nonempty. -/
theorem IsNonemptyZariskiOpen.nonempty {ι : Type*} {U : Set (ι → ℝ)}
    (hU : IsNonemptyZariskiOpen U) : U.Nonempty := by
  obtain ⟨_, ⟨x, P, hPS, hx⟩, rfl⟩ := hU; exact ⟨x, P, hPS, hx⟩

/-- Every nonempty Zariski-open subset of `ι → ℝ` is open in the product topology. -/
theorem IsNonemptyZariskiOpen.isOpen {ι : Type*} {U : Set (ι → ℝ)}
    (hU : IsNonemptyZariskiOpen U) : IsOpen U := by
  obtain ⟨S, -, rfl⟩ := hU
  have heq : {x : ι → ℝ | ∃ P ∈ S, MvPolynomial.eval x P ≠ 0} =
      ⋃ P ∈ S, (fun x : ι → ℝ ↦ MvPolynomial.eval x P) ⁻¹' ({0}ᶜ : Set ℝ) := by ext x; simp
  rw [heq]; exact isOpen_biUnion fun P _ ↦
    isClosed_singleton.isOpen_compl.preimage P.continuous_eval

/-- The complement of a nonempty Zariski-open subset of `ι → ℝ` (`ι` finite) has measure zero. -/
theorem IsNonemptyZariskiOpen.volume_compl_eq_zero {ι : Type*} [Fintype ι] {U : Set (ι → ℝ)}
    (hU : IsNonemptyZariskiOpen U) : MeasureTheory.volume Uᶜ = 0 := by
  obtain ⟨S, ⟨_, P₀, hP₀S, hx₀⟩, rfl⟩ := hU
  have hP₀ : P₀ ≠ 0 := fun h0 ↦ hx₀ (by rw [h0, map_zero])
  have hsub : {x : ι → ℝ | ∃ P ∈ S, MvPolynomial.eval x P ≠ 0}ᶜ ⊆
      {x : ι → ℝ | MvPolynomial.eval x P₀ = 0} := fun x hx ↦ by
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and, not_not] at hx ⊢
    exact hx P₀ hP₀S
  exact MeasureTheory.measure_mono_null hsub (MvPolynomial.volume_setOfPred_eval_eq_zero P₀ hP₀)

/-- Every nonempty Zariski-open subset of `ι → ℝ` (`ι` finite) is dense. -/
theorem IsNonemptyZariskiOpen.dense {ι : Type*} [Finite ι] {U : Set (ι → ℝ)}
    (hU : IsNonemptyZariskiOpen U) : Dense U := by
  have : Fintype ι := Fintype.ofFinite ι
  exact MeasureTheory.Measure.dense_of_ae (μ := MeasureTheory.volume)
    (MeasureTheory.ae_iff.mpr hU.volume_compl_eq_zero)

/-- A property `P` holds **generically** if it holds on a nonempty Zariski-open subset. -/
def IsGenericEnsembleProp (M N : ℕ) (P : (Fin N → EuclideanSpace ℂ (Fin M)) → Prop) : Prop :=
  ∃ U : Set (Fin N × Fin (2 * M) → ℝ), IsNonemptyZariskiOpen U ∧ ∀ x ∈ U, P (ensembleOfRealCoords x)

/-- Definitional unfolding of `IsGenericEnsembleProp`. -/
theorem isGenericEnsembleProp_def (M N : ℕ) (P : (Fin N → EuclideanSpace ℂ (Fin M)) → Prop) :
    IsGenericEnsembleProp M N P = ∃ U : Set (Fin N × Fin (2 * M) → ℝ),
      IsNonemptyZariskiOpen U ∧ ∀ x ∈ U, P (ensembleOfRealCoords x) := by rfl

/-- The `4M - 4` conjecture at complex dimension `M`. -/
def Conjecture4M4At (M : ℕ) : Prop :=
  (∀ N < 4 * M - 4, ∀ Φ : Fin N → EuclideanSpace ℂ (Fin M),
    ¬ Function.Injective (intensityQuotientComplex Φ)) ∧
  (∀ N ≥ 4 * M - 4, ∃ U : Set (Fin N × Fin (2 * M) → ℝ), IsNonemptyZariskiOpen U ∧
    ∀ x ∈ U, Function.Injective (intensityQuotientComplex (ensembleOfRealCoords x)))

/-- Definitional unfolding of `Conjecture4M4At`. -/
theorem conjecture4M4At_def (M : ℕ) : Conjecture4M4At M =
    ((∀ N < 4 * M - 4, ∀ Φ : Fin N → EuclideanSpace ℂ (Fin M),
      ¬ Function.Injective (intensityQuotientComplex Φ)) ∧
    (∀ N ≥ 4 * M - 4, ∃ U : Set (Fin N × Fin (2 * M) → ℝ), IsNonemptyZariskiOpen U ∧
      ∀ x ∈ U, Function.Injective (intensityQuotientComplex (ensembleOfRealCoords x)))) := by rfl

/-- The `4M - 4` conjecture for all complex dimensions `M ≥ 2`. -/
def Conjecture4M4 : Prop := ∀ M ≥ 2, Conjecture4M4At M

/-- Definitional unfolding of `Conjecture4M4`. -/
theorem conjecture4M4_def : Conjecture4M4 = ∀ M ≥ 2, Conjecture4M4At M := by rfl

end ZariskiAndConjecture4M4

/-! ### Polynomial Representations and Cofactor Kernel Criterion -/
section PolynomialAndCofactorHelpers

private def superAnalysisEntryPoly {M N : ℕ} (H : HermitianMat M) (n : Fin N) :
    MvPolynomial (Fin N × Fin (2 * M)) ℝ :=
  ∑ a : Fin M, ∑ b : Fin M,
    let A := (H : Matrix (Fin M) (Fin M) ℂ) a b
    let xr := fun k ↦ MvPolynomial.X (R := ℝ) (n, Fin.cast (two_mul M).symm (Fin.castAdd M k))
    let xi := fun k ↦ MvPolynomial.X (R := ℝ) (n, Fin.cast (two_mul M).symm (Fin.natAdd M k))
    MvPolynomial.C A.re * (xr a * xr b + xi a * xi b) -
      MvPolynomial.C A.im * (xr a * xi b - xi a * xr b)

private lemma eval_superAnalysisEntryPoly {M N : ℕ} (H : HermitianMat M) (n : Fin N)
    (x : Fin N × Fin (2 * M) → ℝ) : MvPolynomial.eval x (superAnalysisEntryPoly H n) =
      superAnalysisOp (ensembleOfRealCoords x) H n := by
  rw [superAnalysisOp_apply]; dsimp only [superAnalysisEntryPoly]
  simp only [map_sum, map_sub, map_mul, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X,
    dotProduct, Matrix.mulVec, Complex.re_sum, Finset.mul_sum, Pi.star_apply,
    ensembleOfRealCoords_apply]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private def mvPolyRe {ι : Type*} (P : MvPolynomial ι ℂ) : MvPolynomial ι ℝ :=
  ∑ d ∈ P.support, MvPolynomial.monomial d (P.coeff d).re

private lemma eval_mvPolyRe {ι : Type*} (P : MvPolynomial ι ℂ) (x : ι → ℝ) :
    MvPolynomial.eval x (mvPolyRe P) = (MvPolynomial.eval (fun k ↦ (x k : ℂ)) P).re := by
  rw [mvPolyRe, map_sum, MvPolynomial.eval_eq, Complex.re_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_; rw [MvPolynomial.eval_monomial]
  have hprod : ∏ i ∈ d.support, ((x i : ℂ) ^ d i) =
      ((∏ i ∈ d.support, x i ^ d i : ℝ) : ℂ) := (by push_cast; rfl)
  rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]; rfl

private def hermitianBasis (M : ℕ) : Module.Basis (Fin (M ^ 2)) ℝ (HermitianMat M) :=
  Module.finBasisOfFinrankEq ℝ (HermitianMat M) (finrank_hermitianMat M)

private def superAnalysisMatPoly {M K N : ℕ} (hKN : K ≤ N) :
    Matrix (Fin K) (Fin (M ^ 2)) (MvPolynomial (Fin N × Fin (2 * M)) ℝ) :=
  Matrix.of fun i j ↦ superAnalysisEntryPoly (hermitianBasis M j) (Fin.castLE hKN i)

private def superAnalysisMat {M K N : ℕ} (hKN : K ≤ N) (x : Fin N × Fin (2 * M) → ℝ) :
    Matrix (Fin K) (Fin (M ^ 2)) ℝ :=
  Matrix.of fun i j ↦
    superAnalysisOp (ensembleOfRealCoords x) (hermitianBasis M j) (Fin.castLE hKN i)

private lemma map_superAnalysisMatPoly {M K N : ℕ} (hKN : K ≤ N) (x : Fin N × Fin (2 * M) → ℝ) :
    (superAnalysisMatPoly hKN).map (MvPolynomial.eval x) = superAnalysisMat hKN x := by
  ext i j; exact eval_superAnalysisEntryPoly _ (Fin.castLE hKN i) x

private lemma mulVec_superAnalysisMat {M K N : ℕ} (hKN : K ≤ N) (x : Fin N × Fin (2 * M) → ℝ)
    (H : HermitianMat M) (i : Fin K) :
    (superAnalysisMat hKN x *ᵥ (hermitianBasis M).equivFun H) i =
      superAnalysisOp (ensembleOfRealCoords x ∘ Fin.castLE hKN) H i := by
  have hsum := (hermitianBasis M).sum_equivFun H
  have hsum_apply : ∀ (S : Finset (Fin (M ^ 2))) (g : Fin (M ^ 2) → EuclideanSpace ℝ (Fin N)),
      (∑ j ∈ S, g j) (Fin.castLE hKN i) = ∑ j ∈ S, g j (Fin.castLE hKN i) := fun S g ↦ by
    induction S using Finset.induction with
    | empty => simp | @insert a s ha ih => simp [ha, ih]
  calc (superAnalysisMat hKN x *ᵥ (hermitianBasis M).equivFun H) i
      = ∑ j : Fin (M ^ 2), (hermitianBasis M).equivFun H j *
          superAnalysisOp (ensembleOfRealCoords x) (hermitianBasis M j) (Fin.castLE hKN i) := by
        simp only [Matrix.mulVec, dotProduct, superAnalysisMat, Matrix.of_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ = (∑ j : Fin (M ^ 2), (hermitianBasis M).equivFun H j •
          superAnalysisOp (ensembleOfRealCoords x) (hermitianBasis M j)) (Fin.castLE hKN i) := by
        rw [hsum_apply]; rfl
    _ = superAnalysisOp (ensembleOfRealCoords x)
          (∑ j : Fin (M ^ 2), (hermitianBasis M).equivFun H j • hermitianBasis M j)
          (Fin.castLE hKN i) := by simp only [map_sum, LinearMap.map_smul]
    _ = superAnalysisOp (ensembleOfRealCoords x ∘ Fin.castLE hKN) H i := by
        rw [hsum]; simp [superAnalysisOp_apply]

private lemma finrank_ker_superAnalysisOp_comp_eq {M K N : ℕ} (hKN : K ≤ N)
    (x : Fin N × Fin (2 * M) → ℝ) :
    Module.finrank ℝ (LinearMap.ker (superAnalysisOp (ensembleOfRealCoords x ∘ Fin.castLE hKN))) =
      Module.finrank ℝ (LinearMap.ker (superAnalysisMat (M := M) hKN x).mulVecLin) := by
  let e := (hermitianBasis M).equivFun
  refine LinearEquiv.finrank_eq (LinearEquiv.ofLinearMap
    { toFun := fun H ↦ ⟨e H.1, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; ext i
        rw [mulVec_superAnalysisMat hKN x H.1 i]; simp [LinearMap.mem_ker.mp H.2]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _)
      map_smul' := fun c _ ↦ Subtype.ext (map_smul e c _) }
    { toFun := fun v ↦ ⟨e.symm v.1, by
        rw [LinearMap.mem_ker]; ext i
        have hi := congrArg (fun w : Fin K → ℝ ↦ w i) (LinearMap.mem_ker.mp v.2)
        have hmul := mulVec_superAnalysisMat hKN x (e.symm v.1) i
        rw [e.apply_symm_apply] at hmul; rw [Matrix.mulVecLin_apply] at hi
        exact hmul.symm.trans hi⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add e.symm _ _)
      map_smul' := fun c _ ↦ Subtype.ext (map_smul e.symm c _) }
    (by ext v i; simp) (by ext H i j; simp))

private lemma extendFrame_realCoords {M K N : ℕ} (hKN : K ≤ N)
    (Φ₀ : Fin K → EuclideanSpace ℂ (Fin M)) :
    ∃ x₀ : Fin N × Fin (2 * M) → ℝ, ensembleOfRealCoords x₀ ∘ Fin.castLE hKN = Φ₀ := by
  let Ψ : Fin N → EuclideanSpace ℂ (Fin M) := fun n ↦ if h : (n : ℕ) < K then Φ₀ ⟨n, h⟩ else 0
  refine ⟨realCoordsOfEnsemble Ψ, ?_⟩
  have hΨ : ensembleOfRealCoords (realCoordsOfEnsemble Ψ) = Ψ :=
    (ensembleOfRealCoordsEquiv M N).right_inv Ψ
  ext i j; simp [Function.comp_apply, hΨ, Ψ, i.isLt]

private lemma finrank_ker_superAnalysisOp_ge {M N : ℕ} (Φ : Fin N → EuclideanSpace ℂ (Fin M)) :
    M ^ 2 ≤ N + Module.finrank ℝ (LinearMap.ker (superAnalysisOp Φ)) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (superAnalysisOp Φ)
  rw [finrank_hermitianMat] at hrn
  have hle : Module.finrank ℝ (LinearMap.range (superAnalysisOp Φ)) ≤ N := by
    simpa [finrank_euclideanSpace_fin] using
      Submodule.finrank_le (LinearMap.range (superAnalysisOp Φ))
  omega

private def cofactorVec {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin (n + 1)) R) (j : Fin (n + 1)) : R :=
  (-1 : R) ^ (j : ℕ) * (A.submatrix id j.succAbove).det

private def borderedMat {R : Type*} {n : ℕ} (A : Matrix (Fin n) (Fin (n + 1)) R)
    (y : Fin (n + 1) → R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦ Fin.cases (y j) (fun i' ↦ A i' j) i

private lemma det_borderedMat {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin (n + 1)) R) (y : Fin (n + 1) → R) :
    (borderedMat A y).det = ∑ j : Fin (n + 1), y j * cofactorVec A j := by
  rw [Matrix.det_succ_row_zero]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : (borderedMat A y).submatrix Fin.succ j.succAbove = A.submatrix id j.succAbove :=
    (by ext i k; rfl)
  rw [hsub]; simp only [borderedMat, Matrix.of_apply, Fin.cases_zero, cofactorVec]; ring

private lemma mulVec_cofactorVec {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin (n + 1)) R) : A *ᵥ cofactorVec A = 0 := by
  ext i
  have hrow : (A *ᵥ cofactorVec A) i = (borderedMat A (A i)).det := (by rw [det_borderedMat]; rfl)
  rw [hrow]; exact Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm rfl

private lemma cofactorVec_ne_zero_iff_finrank_ker_eq_one {n : ℕ}
    (A : Matrix (Fin n) (Fin (n + 1)) ℝ) :
    cofactorVec A ≠ 0 ↔ Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 1 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  have hle_n : Module.finrank ℝ (LinearMap.range A.mulVecLin) ≤ n := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range A.mulVecLin)
  constructor
  · intro hne; obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hne
    have hdet0 : (A.submatrix id j₀.succAbove).det ≠ 0 := fun h0 ↦ hj₀ (by simp [cofactorVec, h0])
    have hrank_ge : n ≤ A.rank := (by simpa using Matrix.rank_of_det_ne_zero hdet0 :
      (A.submatrix id j₀.succAbove).rank = n).symm.trans_le (Matrix.rank_submatrix_le A _ _)
    change n ≤ Module.finrank ℝ (LinearMap.range A.mulVecLin) at hrank_ge; omega
  · intro hker1 hzero
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show LinearMap.ker A.mulVecLin ≠ ⊥ from fun hbot ↦ by rw [hbot, finrank_bot] at hker1; omega)
    have hAu : A *ᵥ u = 0 := LinearMap.mem_ker.mp hu
    obtain ⟨w, hw0, hwB⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr
      (show (borderedMat A u).det = 0 by rw [det_borderedMat, hzero]; simp)
    let c : ℝ := w 0; let w' : Fin n → ℝ := fun i ↦ w i.succ
    have hsplit : c • u + w' ᵥ* A = 0 := by
      ext j; have hwj := congrFun hwB j
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, borderedMat, Matrix.of_apply,
        Fin.cases_zero, Fin.cases_succ, Pi.zero_apply] at hwj
      simp only [c, w', Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.vecMul,
        dotProduct]; linarith
    have hdot : (c • u + w' ᵥ* A) ⬝ᵥ u = 0 := (by rw [hsplit, zero_dotProduct])
    rw [add_dotProduct, smul_dotProduct, ← Matrix.dotProduct_mulVec, hAu, dotProduct_zero,
      add_zero, smul_eq_mul] at hdot
    have huu : 0 < u ⬝ᵥ u := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hu0
      exact Finset.sum_pos' (fun k _ ↦ mul_self_nonneg (u k))
        ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩
    have hc0 : c = 0 := (mul_eq_zero.mp hdot).resolve_right (ne_of_gt huu)
    have hw'_eq : w' ᵥ* A = 0 := (by simpa [hc0] using hsplit)
    have hw'0 : w' ≠ 0 := fun h0 ↦ hw0 (funext fun i ↦ Fin.cases hc0 (fun i' ↦ congrFun h0 i') i)
    have hrange_top : LinearMap.range A.mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
    obtain ⟨v, hv⟩ := hrange_top ▸ (Submodule.mem_top : w' ∈ (⊤ : Submodule ℝ (Fin n → ℝ)))
    rw [Matrix.mulVecLin_apply] at hv
    have hww : w' ⬝ᵥ w' = 0 := by
      calc w' ⬝ᵥ w' = w' ⬝ᵥ (A *ᵥ v) := by rw [hv]
        _ = (w' ᵥ* A) ⬝ᵥ v := Matrix.dotProduct_mulVec w' A v
        _ = 0 := by rw [hw'_eq, zero_dotProduct]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hw'0
    exact (ne_of_gt (Finset.sum_pos' (fun k _ ↦ mul_self_nonneg (w' k))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩)) hww

end PolynomialAndCofactorHelpers

/-! ### The 4M - 4 Conjecture for M = 2 -/
section DimTwo

/-- Explicit `2 × 4` complex measurement ensemble `[(1, 0), (0, 1), (1, 1), (1, i)]`. -/
def balanFourFrame2D : Fin 4 → EuclideanSpace ℂ (Fin 2)
  | 0 => WithLp.toLp 2 fun j : Fin 2 ↦ match j with | 0 => 1 | 1 => 0
  | 1 => WithLp.toLp 2 fun j : Fin 2 ↦ match j with | 0 => 0 | 1 => 1
  | 2 => WithLp.toLp 2 fun _ : Fin 2 ↦ 1
  | 3 => WithLp.toLp 2 fun j : Fin 2 ↦ match j with | 0 => 1 | 1 => Complex.I

/-- Definitional unfolding of `balanFourFrame2D`. -/
theorem balanFourFrame2D_def : balanFourFrame2D = fun n : Fin 4 ↦ match n with
    | 0 => WithLp.toLp 2 fun j : Fin 2 ↦ match j with | 0 => 1 | 1 => 0
    | 1 => WithLp.toLp 2 fun j : Fin 2 ↦ match j with | 0 => 0 | 1 => 1
    | 2 => WithLp.toLp 2 fun _ : Fin 2 ↦ 1
    | 3 => WithLp.toLp 2 fun j : Fin 2 ↦ match j with | 0 => 1 | 1 => Complex.I := by
  ext n j; fin_cases n <;> rfl

@[simp, grind =]
theorem balanFourFrame2D_apply (n : Fin 4) (j : Fin 2) : balanFourFrame2D n j = match n, j with
    | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1
    | 2, _ => 1 | 3, 0 => 1 | 3, 1 => Complex.I := by fin_cases n <;> fin_cases j <;> rfl

/-- The super-analysis operator of `balanFourFrame2D` has trivial kernel. -/
theorem ker_superAnalysisOp_balanFourFrame2D :
    LinearMap.ker (superAnalysisOp balanFourFrame2D) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro H hH; rw [LinearMap.mem_ker] at hH
  have hH_eq : ∀ n : Fin 4, superAnalysisOp balanFourFrame2D H n = 0 := fun n ↦ by rw [hH]; rfl
  have hHerm := Matrix.isHermitian_iff_isSelfAdjoint.mpr H.2
  have him : ∀ i : Fin 2, ((H : Matrix (Fin 2) (Fin 2) ℂ) i i).im = 0 := fun i ↦ by
    have hd := congr_fun (congr_fun hHerm.eq i) i
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.ext_iff, Complex.conj_im] at hd
    linarith
  have h10 : (H : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = star ((H : Matrix (Fin 2) (Fin 2) ℂ) 0 1) :=
    (by simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hHerm.eq 1) 0).symm)
  have e0 := hH_eq 0; have e1 := hH_eq 1; have e2 := hH_eq 2; have e3 := hH_eq 3
  simp only [superAnalysisOp_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
    balanFourFrame2D_apply, h10, Complex.star_def, Complex.add_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.add_im,
    Complex.mul_im, Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im,
    mul_zero, mul_one, add_zero, zero_add] at e0 e1 e2 e3
  have h00 : (H : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 :=
    Complex.ext (by simp only [Complex.zero_re]; linarith) (him 0)
  have h01 : (H : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := Complex.ext
    (by simp only [Complex.zero_re]; linarith) (by simp only [Complex.zero_im]; linarith)
  have h10' : (H : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := (by rw [h10, h01, star_zero])
  have h11 : (H : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 :=
    Complex.ext (by simp only [Complex.zero_re]; linarith) (him 1)
  ext i j; fin_cases i <;> fin_cases j <;> first | exact h00 | exact h01 | exact h10' | exact h11

/-- The `2 × 4` ensemble `balanFourFrame2D` yields injective complex intensity measurements. -/
theorem injective_intensityQuotientComplex_balanFourFrame2D :
    Function.Injective (intensityQuotientComplex balanFourFrame2D) := by
  rw [injective_intensityQuotientComplex_iff_forall_ker_rank]; intro H hH
  have h0 : H = 0 := (Submodule.eq_bot_iff _).mp ker_superAnalysisOp_balanFourFrame2D H hH
  subst h0; simp

/-- The `4M - 4` conjecture holds when `M = 2`. -/
theorem conjecture4M4At_two : Conjecture4M4At 2 := by
  rw [conjecture4M4At_def]; constructor
  · intro N hN Φ; rw [not_injective_intensityQuotientComplex_iff_exists_rank_one_or_two]
    have hge := finrank_ker_superAnalysisOp_ge Φ
    obtain ⟨H, hHker, hHne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show LinearMap.ker (superAnalysisOp Φ) ≠ ⊥ from
        fun hbot ↦ by rw [hbot, finrank_bot] at hge; omega)
    have hr1 := one_le_rank_of_ne_zero hHne
    have hr2 := (H : Matrix (Fin 2) (Fin 2) ℂ).rank_le_width
    exact ⟨H, hHker, by omega⟩
  · intro N hN; have h4N : 4 ≤ N := by omega
    let P : MvPolynomial (Fin N × Fin (2 * 2)) ℝ := (superAnalysisMatPoly (M := 2) h4N).det
    have hP_eval : ∀ x, MvPolynomial.eval x P = (superAnalysisMat (M := 2) h4N x).det := fun x ↦ by
      dsimp [P]; rw [RingHom.map_det, RingHom.mapMatrix_apply, map_superAnalysisMatPoly]
    obtain ⟨x₀, hx₀_comp⟩ := extendFrame_realCoords h4N balanFourFrame2D
    have hP_nonempty : ∃ x, MvPolynomial.eval x P ≠ 0 := by
      refine ⟨x₀, ?_⟩; rw [hP_eval x₀]; intro hdet0
      obtain ⟨v, hv0, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      let H := (hermitianBasis 2).equivFun.symm v
      have hHker : H ∈ LinearMap.ker (superAnalysisOp balanFourFrame2D) := by
        rw [LinearMap.mem_ker, ← hx₀_comp]; ext r
        have hmul := mulVec_superAnalysisMat h4N x₀ H r
        rw [(hermitianBasis 2).equivFun.apply_symm_apply] at hmul
        simpa [← hmul] using congrFun hAv r
      have hH0 : H = 0 := (Submodule.eq_bot_iff _).mp ker_superAnalysisOp_balanFourFrame2D H hHker
      exact hv0 (by
        calc v = (hermitianBasis 2).equivFun H :=
              ((hermitianBasis 2).equivFun.apply_symm_apply v).symm
          _ = 0 := by rw [hH0, map_zero])
    refine ⟨{x : Fin N × Fin (2 * 2) → ℝ | MvPolynomial.eval x P ≠ 0},
      isNonemptyZariskiOpen_setOf_eval_ne_zero P hP_nonempty, fun x hx ↦ ?_⟩
    rw [Set.mem_ofPred_eq, hP_eval x] at hx
    refine injective_intensityQuotientComplex_of_comp (Fin.castLE h4N) ?_
    rw [injective_intensityQuotientComplex_iff_forall_ker_rank]; intro H hH
    rw [LinearMap.mem_ker] at hH
    have hAv : superAnalysisMat (M := 2) h4N x *ᵥ (hermitianBasis 2).equivFun H = 0 := by
      ext r; rw [mulVec_superAnalysisMat h4N x H r]
      simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 4) ↦ w r) hH
    have hH0 : H = 0 := (hermitianBasis 2).equivFun.injective
      (by simpa using Matrix.eq_zero_of_mulVec_eq_zero hx hAv)
    subst hH0; simp

end DimTwo

/-! ### The HMW Test, Cahill's 3x8 Example, and the 4M - 4 Conjecture for M = 3 -/
section DimThreeAndHMW

/-- The Heinosaari–Mazzarella–Wolf (HMW) test for injectivity in complex dimension `3`. -/
def PassesHMWTest {N : ℕ} (Φ : Fin N → EuclideanSpace ℂ (Fin 3)) : Prop :=
  LinearMap.ker (superAnalysisOp Φ) = ⊥ ∨
    (Module.finrank ℝ (LinearMap.ker (superAnalysisOp Φ)) = 1 ∧
      ∀ H ∈ LinearMap.ker (superAnalysisOp Φ), H ≠ 0 →
        (H : Matrix (Fin 3) (Fin 3) ℂ).det ≠ 0)

/-- Definitional unfolding of `PassesHMWTest`. -/
theorem passesHMWTest_def {N : ℕ} (Φ : Fin N → EuclideanSpace ℂ (Fin 3)) : PassesHMWTest Φ =
    (LinearMap.ker (superAnalysisOp Φ) = ⊥ ∨
      (Module.finrank ℝ (LinearMap.ker (superAnalysisOp Φ)) = 1 ∧
        ∀ H ∈ LinearMap.ker (superAnalysisOp Φ), H ≠ 0 →
          (H : Matrix (Fin 3) (Fin 3) ℂ).det ≠ 0)) := by rfl

/-- In complex dimension `3`, intensity measurements `𝒜` are injective iff `Φ` passes HMW. -/
theorem injective_intensityQuotientComplex_iff_passesHMWTest {N : ℕ}
    (Φ : Fin N → EuclideanSpace ℂ (Fin 3)) :
    Function.Injective (intensityQuotientComplex Φ) ↔ PassesHMWTest Φ := by
  have hdet_iff : Function.Injective (intensityQuotientComplex Φ) ↔
      ∀ H ∈ LinearMap.ker (superAnalysisOp Φ), H ≠ 0 →
        (H : Matrix (Fin 3) (Fin 3) ℂ).det ≠ 0 := by
    rw [injective_intensityQuotientComplex_iff_forall_ker_rank]; constructor
    · intro h H hHker hH0 hdet
      have := one_le_rank_of_ne_zero hH0; have := (det_hermitianMat_eq_zero_iff_rank_lt H).mp hdet
      have := h H hHker; omega
    · intro h H hHker; by_cases hH0 : H = 0
      · subst hH0; simp
      · have hdet_ne := h H hHker hH0
        have hr_ge3 : 3 ≤ (H : Matrix (Fin 3) (Fin 3) ℂ).rank := by
          by_contra hlt; push Not at hlt
          exact hdet_ne ((det_hermitianMat_eq_zero_iff_rank_lt H).mpr hlt)
        omega
  rw [hdet_iff, passesHMWTest_def]; constructor
  · intro hdet; by_cases h0 : Module.finrank ℝ (LinearMap.ker (superAnalysisOp Φ)) = 0
    · exact Or.inl ((Submodule.finrank_eq_zero).mp h0)
    · by_cases h1 : Module.finrank ℝ (LinearMap.ker (superAnalysisOp Φ)) = 1
      · exact Or.inr ⟨h1, hdet⟩
      · exfalso
        obtain ⟨A, hAker, hA0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
          (show LinearMap.ker (superAnalysisOp Φ) ≠ ⊥ from
            fun hbot ↦ by rw [hbot, finrank_bot] at h0; exact h0 rfl)
        have hnot_top : Submodule.span ℝ {(⟨A, hAker⟩ : LinearMap.ker (superAnalysisOp Φ))} ≠ ⊤ :=
          fun htop ↦ by
            have hle1 : Module.finrank ℝ (Submodule.span ℝ
                {(⟨A, hAker⟩ : LinearMap.ker (superAnalysisOp Φ))}) ≤ 1 :=
              (finrank_span_le_card _).trans (by simp)
            have heq := congrArg (fun S : Submodule ℝ _ ↦ Module.finrank ℝ S) htop
            rw [finrank_top] at heq; omega
        obtain ⟨Bsub, hBnot⟩ : ∃ Bsub : LinearMap.ker (superAnalysisOp Φ),
            Bsub ∉ Submodule.span ℝ {(⟨A, hAker⟩ : LinearMap.ker (superAnalysisOp Φ))} := by
          by_contra h; push Not at h; exact hnot_top (Submodule.eq_top_iff'.mpr h)
        have hlin : ∀ a b : ℝ, a • A + b • (Bsub : HermitianMat 3) = 0 → a = 0 ∧ b = 0 := by
          intro a b hab; have hb0 : b = 0 := by
            by_contra hb; apply hBnot
            have h1 : b • (Bsub : HermitianMat 3) = (-a) • A :=
              (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hab)
            have hBeq : Bsub = (-a / b) • ⟨A, hAker⟩ := Subtype.ext (by
              calc (Bsub : HermitianMat 3) = (b⁻¹ * b) • (Bsub : HermitianMat 3) := by
                    rw [inv_mul_cancel₀ hb, one_smul]
                _ = b⁻¹ • ((-a) • A) := by rw [← smul_smul, h1]
                _ = (-a / b) • A := by rw [smul_smul, div_eq_inv_mul, mul_comm])
            exact hBeq ▸ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
          rw [hb0, zero_smul, add_zero] at hab; exact ⟨(smul_eq_zero.mp hab).resolve_right hA0, hb0⟩
        let H_of : ℝ → HermitianMat 3 :=
          fun t ↦ Real.cos t • A + Real.sin t • (Bsub : HermitianMat 3)
        let f : ℝ → ℝ := fun t ↦ ((H_of t : Matrix (Fin 3) (Fin 3) ℂ).det).re
        have hf_cont : Continuous f := by
          refine Complex.continuous_re.comp (Continuous.matrix_det (continuous_pi fun i ↦
            continuous_pi fun j ↦ ?_))
          have hcoe : ∀ t, (H_of t : Matrix (Fin 3) (Fin 3) ℂ) i j =
              (Real.cos t : ℂ) * (A : Matrix (Fin 3) (Fin 3) ℂ) i j +
                (Real.sin t : ℂ) * (Bsub : Matrix (Fin 3) (Fin 3) ℂ) i j := fun t ↦ by
            simp [H_of, Complex.real_smul]
          simp_rw [hcoe]; fun_prop
        have hf0 : f 0 = ((A : Matrix (Fin 3) (Fin 3) ℂ).det).re := (by simp [f, H_of])
        have hfpi : f Real.pi = -f 0 := by
          have hHpi : (H_of Real.pi : Matrix (Fin 3) (Fin 3) ℂ) =
              -(A : Matrix (Fin 3) (Fin 3) ℂ) := by ext i j; simp [H_of, Real.cos_pi, Real.sin_pi]
          have hdet_pi : (H_of Real.pi : Matrix (Fin 3) (Fin 3) ℂ).det =
              -(A : Matrix (Fin 3) (Fin 3) ℂ).det :=
            (by rw [hHpi, Matrix.det_neg, Fintype.card_fin]; ring)
          simp [f, hdet_pi, hf0]
        have hf0_ne : f 0 ≠ 0 := fun hz ↦ hdet A hAker hA0
          (Complex.ext (by simpa [hf0] using hz) (det_hermitianMat_im_eq_zero A))
        obtain ⟨t₀, -, ht₀⟩ : ∃ t₀ ∈ Set.Icc 0 Real.pi, f t₀ = 0 := by
          rcases lt_or_gt_of_ne hf0_ne with hlt | hgt
          · exact intermediate_value_Icc Real.pi_pos.le hf_cont.continuousOn
              ⟨hlt.le, by rw [hfpi]; linarith⟩
          · exact intermediate_value_Icc' Real.pi_pos.le hf_cont.continuousOn
              ⟨by rw [hfpi]; linarith, hgt.le⟩
        have hHt₀_ne : H_of t₀ ≠ 0 := fun h0 ↦ by
          obtain ⟨hc0, hs0⟩ := hlin (Real.cos t₀) (Real.sin t₀) h0
          have hcs := Real.cos_sq_add_sin_sq t₀; rw [hc0, hs0] at hcs; norm_num at hcs
        exact hdet (H_of t₀)
          (Submodule.add_mem _ (Submodule.smul_mem _ _ hAker) (Submodule.smul_mem _ _ Bsub.2))
          hHt₀_ne (Complex.ext ht₀ (det_hermitianMat_im_eq_zero (H_of t₀)))
  · rintro (hbot | ⟨-, hdet⟩) H hHker hH0
    · rw [hbot, Submodule.mem_bot] at hHker; exact (hH0 hHker).elim
    · exact hdet H hHker hH0

/-- Cahill's `3 × 8` complex measurement ensemble witnessing `4 * 3 - 4 = 8` injectivity. -/
def cahillFrame3x8 : Fin 8 → EuclideanSpace ℂ (Fin 3) := fun n ↦
  WithLp.toLp 2 fun i : Fin 3 ↦ match n, i with
    | 0, 0 => 2 | 0, 1 => -1 | 0, 2 => 0 | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 1
    | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => -1 | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 1
    | 4, 0 => 0 | 4, 1 => 1 | 4, 2 => -1 | 5, 0 => 0 | 5, 1 => -1 | 5, 2 => 2 * Complex.I
    | 6, 0 => 1 | 6, 1 => -2 | 6, 2 => Complex.I | 7, 0 => Complex.I | 7, 1 => 2 | 7, 2 => -1

/-- Definitional unfolding of `cahillFrame3x8`. -/
theorem cahillFrame3x8_def : cahillFrame3x8 = fun n : Fin 8 ↦ WithLp.toLp 2 fun i : Fin 3 ↦
    match n, i with
      | 0, 0 => 2 | 0, 1 => -1 | 0, 2 => 0 | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 1
      | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => -1 | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 1
      | 4, 0 => 0 | 4, 1 => 1 | 4, 2 => -1 | 5, 0 => 0 | 5, 1 => -1 | 5, 2 => 2 * Complex.I
      | 6, 0 => 1 | 6, 1 => -2 | 6, 2 => Complex.I
      | 7, 0 => Complex.I | 7, 1 => 2 | 7, 2 => -1 := by rfl

@[simp, grind =]
theorem cahillFrame3x8_apply (n : Fin 8) (i : Fin 3) : cahillFrame3x8 n i = match n, i with
    | 0, 0 => 2 | 0, 1 => -1 | 0, 2 => 0 | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 1
    | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => -1 | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 1
    | 4, 0 => 0 | 4, 1 => 1 | 4, 2 => -1 | 5, 0 => 0 | 5, 1 => -1 | 5, 2 => 2 * Complex.I
    | 6, 0 => 1 | 6, 1 => -2 | 6, 2 => Complex.I | 7, 0 => Complex.I | 7, 1 => 2 | 7, 2 => -1 := by
  fin_cases n <;> fin_cases i <;> rfl

private def cahillNullMat : HermitianMat 3 :=
  ⟨Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 4 | 0, 1 => 5 - 2 * Complex.I | 0, 2 => 4 * Complex.I
    | 1, 0 => 5 + 2 * Complex.I | 1, 1 => 4 | 1, 2 => 3 * Complex.I
    | 2, 0 => -4 * Complex.I | 2, 1 => -3 * Complex.I | 2, 2 => -4, by
    change _ ∈ selfAdjoint (Matrix (Fin 3) (Fin 3) ℂ)
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff]⟩

private lemma det_cahillNullMat : (cahillNullMat : Matrix (Fin 3) (Fin 3) ℂ).det = 72 := by
  rw [Matrix.det_fin_three]; simp [cahillNullMat]; ring_nf; simp [Complex.I_sq]; norm_num

private lemma cahillNullMat_mem_ker :
    cahillNullMat ∈ LinearMap.ker (superAnalysisOp cahillFrame3x8) := by
  rw [LinearMap.mem_ker]; ext n; rw [superAnalysisOp_apply]
  fin_cases n <;>
    (simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.star_apply,
      cahillNullMat, cahillFrame3x8_apply, Matrix.of_apply, PiLp.zero_apply, Fin.isValue,
      Complex.star_def, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
      Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.re_ofNat,
      Complex.im_ofNat, Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im,
      Complex.conj_I, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_im]
     norm_num)

private lemma mem_span_cahillNullMat_of_mem_ker {H : HermitianMat 3}
    (hH : H ∈ LinearMap.ker (superAnalysisOp cahillFrame3x8)) :
    H ∈ Submodule.span ℝ {cahillNullMat} := by
  rw [LinearMap.mem_ker] at hH
  have hH_eq : ∀ n : Fin 8, superAnalysisOp cahillFrame3x8 H n = 0 := fun n ↦ by rw [hH]; rfl
  have hHerm := Matrix.isHermitian_iff_isSelfAdjoint.mpr H.2
  have him : ∀ i : Fin 3, ((H : Matrix (Fin 3) (Fin 3) ℂ) i i).im = 0 := fun i ↦ by
    have hd := congr_fun (congr_fun hHerm.eq i) i
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.ext_iff, Complex.conj_im] at hd
    linarith
  have hconj : ∀ i j : Fin 3,
      (H : Matrix (Fin 3) (Fin 3) ℂ) i j = star ((H : Matrix (Fin 3) (Fin 3) ℂ) j i) :=
    fun i j ↦ by simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hHerm.eq i) j).symm
  have h10 := hconj 1 0; have h20 := hconj 2 0; have h21 := hconj 2 1
  have e0 := hH_eq 0; have e1 := hH_eq 1; have e2 := hH_eq 2; have e3 := hH_eq 3
  have e4 := hH_eq 4; have e5 := hH_eq 5; have e6 := hH_eq 6; have e7 := hH_eq 7
  simp only [superAnalysisOp_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Pi.star_apply,
    cahillFrame3x8_apply, h10, h20, h21, him 0, him 1, him 2, Complex.star_def, Complex.conj_I,
    Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.I_im,
    Complex.conj_re, Complex.conj_im, Complex.add_im, Complex.mul_im, Complex.neg_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.zero_re, Complex.zero_im, Complex.one_re,
    Complex.one_im] at e0 e1 e2 e3 e4 e5 e6 e7
  ring_nf at e0 e1 e2 e3 e4 e5 e6 e7
  set a := ((H : Matrix (Fin 3) (Fin 3) ℂ) 0 0).re; set b := ((H : Matrix (Fin 3) (Fin 3) ℂ) 1 1).re
  set c := ((H : Matrix (Fin 3) (Fin 3) ℂ) 2 2).re; set d := ((H : Matrix (Fin 3) (Fin 3) ℂ) 0 1).re
  set e := ((H : Matrix (Fin 3) (Fin 3) ℂ) 0 1).im; set f := ((H : Matrix (Fin 3) (Fin 3) ℂ) 0 2).re
  set g := ((H : Matrix (Fin 3) (Fin 3) ℂ) 0 2).im; set p := ((H : Matrix (Fin 3) (Fin 3) ℂ) 1 2).re
  set q := ((H : Matrix (Fin 3) (Fin 3) ℂ) 1 2).im
  have hb : b = a := (by linarith); have hc : c = -a := (by linarith)
  have hf : f = 0 := (by linarith); have hp : p = 0 := (by linarith)
  have hd : 4 * d = 5 * a := (by linarith); have hq : 4 * q = 3 * a := (by linarith)
  have hg : g = a := (by linarith); have he : 2 * e = -a := (by linarith)
  rw [Submodule.mem_span_singleton]; refine ⟨a / 4, Subtype.ext ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext
  all_goals simp [cahillNullMat, Complex.real_smul, h10, h20, h21, him 0, him 1, him 2]
  all_goals linarith

/-- Cahill's `3 × 8` ensemble passes the HMW test. -/
theorem passesHMWTest_cahillFrame3x8 : PassesHMWTest cahillFrame3x8 := by
  have hne0 : cahillNullMat ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun H : HermitianMat 3 ↦ (H : Matrix (Fin 3) (Fin 3) ℂ) 0 0) h0
    simp [cahillNullMat] at h
  have hker_eq : LinearMap.ker (superAnalysisOp cahillFrame3x8) =
      Submodule.span ℝ {cahillNullMat} :=
    le_antisymm (fun _ hH ↦ mem_span_cahillNullMat_of_mem_ker hH)
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr cahillNullMat_mem_ker))
  refine Or.inr ⟨by rw [hker_eq]; exact finrank_span_singleton hne0, fun H hH hH0 ↦ ?_⟩
  rw [hker_eq, Submodule.mem_span_singleton] at hH; obtain ⟨c, rfl⟩ := hH
  have hc : c ≠ 0 := fun h0 ↦ hH0 (by rw [h0, zero_smul])
  have hdet : ((c • cahillNullMat : HermitianMat 3) : Matrix (Fin 3) (Fin 3) ℂ).det =
      (c : ℂ) ^ 3 * 72 := by
    change ((c : ℂ) • (cahillNullMat : Matrix (Fin 3) (Fin 3) ℂ)).det = (c : ℂ) ^ 3 * 72
    rw [Matrix.det_smul, Fintype.card_fin, det_cahillNullMat]
  rw [hdet]; exact mul_ne_zero (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr hc)) (by norm_num)

/-- Cahill's `3 × 8` ensemble yields injective complex intensity measurements. -/
theorem injective_intensityQuotientComplex_cahillFrame3x8 :
    Function.Injective (intensityQuotientComplex cahillFrame3x8) :=
  (injective_intensityQuotientComplex_iff_passesHMWTest cahillFrame3x8).mpr
    passesHMWTest_cahillFrame3x8

/-- The `4M - 4` conjecture holds when `M = 3`. -/
theorem conjecture4M4At_three : Conjecture4M4At 3 := by
  rw [conjecture4M4At_def]; constructor
  · intro N hN Φ
    rw [injective_intensityQuotientComplex_iff_passesHMWTest, passesHMWTest_def]; push Not
    have hge := finrank_ker_superAnalysisOp_ge Φ
    exact ⟨fun hbot ↦ by rw [hbot, finrank_bot] at hge; omega, fun h1 ↦ by omega⟩
  · intro N hN; have h8N : 8 ≤ N := by omega
    let B := hermitianBasis 3
    let u_poly := cofactorVec (R := MvPolynomial (Fin N × Fin (2 * 3)) ℝ)
      (superAnalysisMatPoly (M := 3) h8N)
    let P_mat : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin N × Fin (2 * 3)) ℂ) :=
      ∑ j : Fin 9, Matrix.of fun a b ↦ MvPolynomial.map Complex.ofRealHom (u_poly j) *
        MvPolynomial.C ((B j : Matrix (Fin 3) (Fin 3) ℂ) a b)
    let P := mvPolyRe P_mat.det
    let U : (Fin N × Fin (2 * 3) → ℝ) → HermitianMat 3 := fun x ↦
      B.equivFun.symm (cofactorVec (R := ℝ) (superAnalysisMat (M := 3) h8N x))
    have hu_eval : ∀ x j, MvPolynomial.eval x (u_poly j) =
        cofactorVec (R := ℝ) (superAnalysisMat (M := 3) h8N x) j := fun x j ↦ by
      dsimp only [u_poly, cofactorVec]; rw [map_mul, map_pow, map_neg, map_one]; congr 1
      have hsub : ((superAnalysisMatPoly (M := 3) h8N).submatrix id j.succAbove).map
          (MvPolynomial.eval x) = (superAnalysisMat (M := 3) h8N x).submatrix id j.succAbove :=
        (by rw [← map_superAnalysisMatPoly h8N x]; ext a b; rfl)
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hsub]
    have hP_eval : ∀ x, MvPolynomial.eval x P = ((U x : Matrix (Fin 3) (Fin 3) ℂ).det).re :=
      fun x ↦ by
      rw [show P = mvPolyRe P_mat.det by rfl, eval_mvPolyRe]
      have hU_herm : U x = ∑ j : Fin 9,
          cofactorVec (R := ℝ) (superAnalysisMat (M := 3) h8N x) j • B j := B.equivFun_symm_apply _
      have hU_sum : (U x : Matrix (Fin 3) (Fin 3) ℂ) = ∑ j : Fin 9,
          (cofactorVec (R := ℝ) (superAnalysisMat (M := 3) h8N x) j : ℂ) •
            (B j : Matrix (Fin 3) (Fin 3) ℂ) := by
        simpa [Submodule.coe_sum, SetLike.val_smul, Complex.real_smul] using
          congrArg (fun H : HermitianMat 3 ↦ (H : Matrix (Fin 3) (Fin 3) ℂ)) hU_herm
      have hmap : P_mat.map (MvPolynomial.eval fun k ↦ (x k : ℂ)) =
          (U x : Matrix (Fin 3) (Fin 3) ℂ) := by
        rw [hU_sum]; ext a b
        simp only [P_mat, Matrix.map_apply, Matrix.sum_apply, Matrix.of_apply, map_sum, map_mul,
          MvPolynomial.eval_C, MvPolynomial.eval_map, Matrix.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h1 : MvPolynomial.eval₂ Complex.ofRealHom (fun k ↦ (x k : ℂ)) (u_poly j) =
            Complex.ofRealHom (MvPolynomial.eval x (u_poly j)) := by
          simpa [Function.comp_def] using (MvPolynomial.hom_eval₂ (u_poly j)
            (RingHom.id ℝ) Complex.ofRealHom x).symm
        rw [h1, hu_eval x j]; rfl
      have hdet := (MvPolynomial.eval fun k ↦ (x k : ℂ)).map_det P_mat
      rw [RingHom.mapMatrix_apply, hmap] at hdet; rw [hdet]
    have hU_ker : ∀ x,
        U x ∈ LinearMap.ker (superAnalysisOp (ensembleOfRealCoords x ∘ Fin.castLE h8N)) :=
      fun x ↦ by
      rw [LinearMap.mem_ker]; ext i
      have hi := congrFun (mulVec_cofactorVec (R := ℝ) (superAnalysisMat (M := 3) h8N x)) i
      have hmul := mulVec_superAnalysisMat h8N x (U x) i
      dsimp only [U] at hmul ⊢; rw [B.equivFun.apply_symm_apply] at hmul; simpa [hmul] using hi
    obtain ⟨x₀, hx₀_comp⟩ := extendFrame_realCoords h8N cahillFrame3x8
    have hP_nonempty : ∃ x, MvPolynomial.eval x P ≠ 0 := by
      refine ⟨x₀, ?_⟩; rw [hP_eval x₀]
      have hnot_bot : LinearMap.ker (superAnalysisOp cahillFrame3x8) ≠ ⊥ := fun hbot ↦ by
        have h0 := hbot ▸ cahillNullMat_mem_ker
        have h := congrArg (fun H : HermitianMat 3 ↦ (H : Matrix (Fin 3) (Fin 3) ℂ) 0 0) h0
        simp [cahillNullMat] at h
      obtain ⟨hfin1, hdet_all⟩ := passesHMWTest_cahillFrame3x8.resolve_left hnot_bot
      have hker1 : Module.finrank ℝ (LinearMap.ker
          (superAnalysisMat (M := 3) h8N x₀).mulVecLin) = 1 :=
        (by rw [← finrank_ker_superAnalysisOp_comp_eq (M := 3) h8N x₀, hx₀_comp]; exact hfin1)
      have hcof_ne := (cofactorVec_ne_zero_iff_finrank_ker_eq_one _).mpr hker1
      have hU0 : U x₀ ≠ 0 := fun h0 ↦ hcof_ne (by
        calc cofactorVec (R := ℝ) (superAnalysisMat (M := 3) h8N x₀) = B.equivFun (U x₀) :=
              (B.equivFun.apply_symm_apply _).symm
          _ = 0 := by rw [h0, map_zero])
      have hdet_ne := hdet_all (U x₀) (by rw [← hx₀_comp]; exact hU_ker x₀) hU0
      exact fun hre0 ↦ hdet_ne (Complex.ext hre0 (det_hermitianMat_im_eq_zero (U x₀)))
    refine ⟨{x : Fin N × Fin (2 * 3) → ℝ | MvPolynomial.eval x P ≠ 0},
      isNonemptyZariskiOpen_setOf_eval_ne_zero P hP_nonempty, fun x hx ↦ ?_⟩
    rw [Set.mem_ofPred_eq, hP_eval x] at hx
    have hU_det : (U x : Matrix (Fin 3) (Fin 3) ℂ).det ≠ 0 :=
      fun h0 ↦ hx (by rw [h0, Complex.zero_re])
    have hU_ne : U x ≠ 0 := fun h0 ↦ hU_det (by simp [h0])
    have hcof_ne : cofactorVec (R := ℝ) (superAnalysisMat (M := 3) h8N x) ≠ 0 :=
      fun h0 ↦ hU_ne (by simp [U, h0])
    have hker1 : Module.finrank ℝ (LinearMap.ker (superAnalysisOp
        (ensembleOfRealCoords x ∘ Fin.castLE h8N))) = 1 := by
      rw [finrank_ker_superAnalysisOp_comp_eq (M := 3)]
      exact (cofactorVec_ne_zero_iff_finrank_ker_eq_one _).mp hcof_ne
    refine injective_intensityQuotientComplex_of_comp (Fin.castLE h8N) ?_
    rw [injective_intensityQuotientComplex_iff_passesHMWTest]
    refine Or.inr ⟨hker1, fun H hHker hH0 ↦ ?_⟩
    have hspan_eq : Submodule.span ℝ {U x} =
        LinearMap.ker (superAnalysisOp (ensembleOfRealCoords x ∘ Fin.castLE h8N)) :=
      Submodule.eq_of_le_of_finrank_le
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hU_ker x)))
        (by rw [hker1, finrank_span_singleton hU_ne])
    rw [← hspan_eq, Submodule.mem_span_singleton] at hHker; obtain ⟨c, rfl⟩ := hHker
    have hc : c ≠ 0 := fun h0 ↦ hH0 (by rw [h0, zero_smul])
    have hdet_c : ((c • U x : HermitianMat 3) : Matrix (Fin 3) (Fin 3) ℂ).det =
        (c : ℂ) ^ 3 * (U x : Matrix (Fin 3) (Fin 3) ℂ).det := by
      change ((c : ℂ) • (U x : Matrix (Fin 3) (Fin 3) ℂ)).det = _
      rw [Matrix.det_smul, Fintype.card_fin]
    rw [hdet_c]; exact mul_ne_zero (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr hc)) hU_det

/-- Concatenate the columns of `K` complex `M × M` matrices into an `(K * M)`-vector ensemble. -/
def concatMatrixCols {M K : ℕ} (U : Fin K → Matrix (Fin M) (Fin M) ℂ) :
    Fin (K * M) → EuclideanSpace ℂ (Fin M) := fun n ↦
  let kj := finProdFinEquiv.symm n; WithLp.toLp 2 fun i ↦ U kj.1 i kj.2

/-- Definitional unfolding of `concatMatrixCols`. -/
theorem concatMatrixCols_def {M K : ℕ} (U : Fin K → Matrix (Fin M) (Fin M) ℂ) :
    concatMatrixCols U = fun n ↦
      let kj := finProdFinEquiv.symm n; WithLp.toLp 2 fun i ↦ U kj.1 i kj.2 := by rfl

@[simp, grind =]
theorem concatMatrixCols_apply {M K : ℕ} (U : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (k : Fin K) (j i : Fin M) :
    concatMatrixCols U (finProdFinEquiv (k, j)) i = U k i j := by simp [concatMatrixCols_def]

private lemma sum_superAnalysisOp_unitary {M : ℕ} (U : Matrix.unitaryGroup (Fin M) ℂ)
    (H : HermitianMat M) :
    (∑ j : Fin M, superAnalysisOp
      (fun j ↦ WithLp.toLp 2 fun i ↦ (U : Matrix (Fin M) (Fin M) ℂ) i j) H j) =
      ((H : Matrix (Fin M) (Fin M) ℂ).trace).re := by
  simp only [superAnalysisOp_apply, ← Complex.re_sum, dotProduct, Matrix.mulVec]; congr 1
  have hUU : (U : Matrix (Fin M) (Fin M) ℂ) * (U : Matrix (Fin M) (Fin M) ℂ)ᴴ = 1 :=
    (by rw [← Matrix.star_eq_conjTranspose]; exact (Matrix.mem_unitaryGroup_iff).mp U.2)
  calc ∑ j : Fin M, ∑ i : Fin M, star ((U : Matrix (Fin M) (Fin M) ℂ) i j) *
          ∑ l : Fin M, (H : Matrix (Fin M) (Fin M) ℂ) i l * (U : Matrix (Fin M) (Fin M) ℂ) l j
      = ∑ i : Fin M, ∑ l : Fin M, (H : Matrix (Fin M) (Fin M) ℂ) i l *
          ∑ j : Fin M, (U : Matrix (Fin M) (Fin M) ℂ) l j *
            star ((U : Matrix (Fin M) (Fin M) ℂ) i j) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ i : Fin M, ∑ l : Fin M, (H : Matrix (Fin M) (Fin M) ℂ) i l *
          (1 : Matrix (Fin M) (Fin M) ℂ) l i := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using
          congrArg ((H : Matrix (Fin M) (Fin M) ℂ) i l * ·) (congr_fun (congr_fun hUU l) i)
    _ = (H : Matrix (Fin M) (Fin M) ℂ).trace := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [Matrix.one_apply]

/-- Disproof of Wright's conjecture in complex dimension `3`: no ensemble of three `3 × 3`
unitary matrices yields injective intensity measurements. -/
theorem not_wrights_conjecture_dim_three (U₁ U₂ U₃ : Matrix.unitaryGroup (Fin 3) ℂ) :
    ¬ Function.Injective (intensityQuotientComplex
      (concatMatrixCols ![(U₁ : Matrix (Fin 3) (Fin 3) ℂ),
        (U₂ : Matrix (Fin 3) (Fin 3) ℂ), (U₃ : Matrix (Fin 3) (Fin 3) ℂ)])) := by
  let U_gp : Fin 3 → Matrix.unitaryGroup (Fin 3) ℂ := ![U₁, U₂, U₃]
  let U_mat : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ := ![(U₁ : Matrix (Fin 3) (Fin 3) ℂ),
    (U₂ : Matrix (Fin 3) (Fin 3) ℂ), (U₃ : Matrix (Fin 3) (Fin 3) ℂ)]
  have hU_eq : ∀ k : Fin 3, U_mat k = (U_gp k : Matrix (Fin 3) (Fin 3) ℂ) :=
    fun k ↦ by fin_cases k <;> rfl
  let Φ := concatMatrixCols U_mat
  rw [injective_intensityQuotientComplex_iff_passesHMWTest, passesHMWTest_def]; push Not
  let L : EuclideanSpace ℝ (Fin (3 * 3)) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun w c ↦ match c with
        | 0 => ∑ j : Fin 3, w (finProdFinEquiv (0, j)) - ∑ j : Fin 3, w (finProdFinEquiv (1, j))
        | 1 => ∑ j : Fin 3, w (finProdFinEquiv (0, j)) - ∑ j : Fin 3, w (finProdFinEquiv (2, j))
      map_add' := fun _ _ ↦ by ext c; fin_cases c <;> simp [Finset.sum_add_distrib] <;> ring
      map_smul' := fun _ _ ↦ by
        ext c; fin_cases c <;>
          simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, PiLp.smul_apply] <;>
          rw [mul_sub, Finset.mul_sum, Finset.mul_sum] }
  have hrange_le : LinearMap.range (superAnalysisOp Φ) ≤ LinearMap.ker L := by
    rintro _ ⟨H, rfl⟩; rw [LinearMap.mem_ker]
    have hblock : ∀ k : Fin 3, (∑ j : Fin 3, superAnalysisOp Φ H (finProdFinEquiv (k, j))) =
        ((H : Matrix (Fin 3) (Fin 3) ℂ).trace).re := fun k ↦ by
      rw [← sum_superAnalysisOp_unitary (U_gp k) H]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp [superAnalysisOp_apply, Φ, concatMatrixCols_def, hU_eq k]
    ext c; fin_cases c <;> dsimp [L] <;> rw [hblock 0, hblock _, sub_self]
  have hL_range : LinearMap.range L = ⊤ := by
    rw [LinearMap.range_eq_top]; intro v
    refine ⟨WithLp.toLp 2 fun n ↦
      if n = finProdFinEquiv (1, 0) then -v 0 else if n = finProdFinEquiv (2, 0) then -v 1 else 0,
      ?_⟩
    ext c; fin_cases c <;> simp [L, Fin.sum_univ_three, finProdFinEquiv.apply_eq_iff_eq]
  have hL_rn := LinearMap.finrank_range_add_finrank_ker L
  rw [finrank_euclideanSpace_fin, hL_range, finrank_top, Module.finrank_fin_fun] at hL_rn
  have hmono := Submodule.finrank_mono hrange_le
  have hrange_le7 : Module.finrank ℝ (LinearMap.range (superAnalysisOp Φ)) ≤ 7 := (by omega)
  have hrn := LinearMap.finrank_range_add_finrank_ker (superAnalysisOp Φ)
  rw [finrank_hermitianMat] at hrn
  have hker_ge2 : 2 ≤ Module.finrank ℝ (LinearMap.ker (superAnalysisOp Φ)) := (by omega)
  exact ⟨fun hbot ↦ by
      change LinearMap.ker (superAnalysisOp Φ) = ⊥ at hbot
      rw [hbot, finrank_bot] at hker_ge2; omega,
    fun h1 ↦ False.elim (by
      change Module.finrank ℝ (LinearMap.ker (superAnalysisOp Φ)) = 1 at h1; omega)⟩

end DimThreeAndHMW

/-! ### Smallest Injective Counts, 3x3 Minor Rank, HMW Variant, and Unitary Pruning -/
section InjectiveCountsAndPruning

/-- The smallest number `N^*(M)` of complex measurement vectors in `ℂ^M` yielding injective
intensity measurements. -/
def smallestInjectiveCount (M : ℕ) : ℕ :=
  sInf {N : ℕ | ∃ Φ : Fin N → EuclideanSpace ℂ (Fin M),
    Function.Injective (intensityQuotientComplex Φ)}

/-- Definitional unfolding of `smallestInjectiveCount`. -/
theorem smallestInjectiveCount_def (M : ℕ) :
    smallestInjectiveCount M =
      sInf {N : ℕ | ∃ Φ : Fin N → EuclideanSpace ℂ (Fin M),
        Function.Injective (intensityQuotientComplex Φ)} := by rfl

/-- The smallest number `N^*_ℝ(M)` of real measurement vectors in `ℝ^M` yielding injective
intensity measurements. -/
def smallestInjectiveCountReal (M : ℕ) : ℕ :=
  sInf {N : ℕ | ∃ Φ : Fin N → EuclideanSpace ℝ (Fin M),
    Function.Injective (intensityQuotientReal Φ)}

/-- Definitional unfolding of `smallestInjectiveCountReal`. -/
theorem smallestInjectiveCountReal_def (M : ℕ) :
    smallestInjectiveCountReal M =
      sInf {N : ℕ | ∃ Φ : Fin N → EuclideanSpace ℝ (Fin M),
        Function.Injective (intensityQuotientReal Φ)} := by rfl

/-- In complex dimension `2`, the smallest injective measurement count is `N^*(2) = 4`. -/
theorem smallestInjectiveCount_two : smallestInjectiveCount 2 = 4 := by
  rw [smallestInjectiveCount_def]
  refine le_antisymm
    (Nat.sInf_le ⟨balanFourFrame2D, injective_intensityQuotientComplex_balanFourFrame2D⟩)
    (le_csInf ⟨4, balanFourFrame2D, injective_intensityQuotientComplex_balanFourFrame2D⟩ ?_)
  rintro N ⟨Φ, hΦ⟩; by_contra hlt; exact conjecture4M4At_two.1 N (by omega) Φ hΦ

/-- In complex dimension `3`, the smallest injective measurement count is `N^*(3) = 8`. -/
theorem smallestInjectiveCount_three : smallestInjectiveCount 3 = 8 := by
  rw [smallestInjectiveCount_def]
  refine le_antisymm
    (Nat.sInf_le ⟨cahillFrame3x8, injective_intensityQuotientComplex_cahillFrame3x8⟩)
    (le_csInf ⟨8, cahillFrame3x8, injective_intensityQuotientComplex_cahillFrame3x8⟩ ?_)
  rintro N ⟨Φ, hΦ⟩; by_contra hlt; exact conjecture4M4At_three.1 N (by omega) Φ hΦ

private lemma isFullSpark_vandermondeReal {M N : ℕ} (hMN : M ≤ N) :
    IsFullSpark (𝕜 := ℝ) M
      (fun n : Fin N ↦ WithLp.toLp 2 fun m : Fin M ↦ (n : ℝ) ^ (m : ℕ)) := by
  let Φ : Fin N → EuclideanSpace ℝ (Fin M) :=
    fun n ↦ WithLp.toLp 2 fun m : Fin M ↦ (n : ℝ) ^ (m : ℕ)
  rw [← inGeneralLinearPosition_frameMatrix_iff_isFullSpark hMN Φ,
    Matrix.inGeneralLinearPosition_iff_forall_submatrix_det_ne_zero (by simpa using hMN)]
  intro c
  have hT : ((frameMatrix Φ).submatrix id c)ᵀ =
      Matrix.vandermonde (fun j : Fin M ↦ ((c j : ℕ) : ℝ)) := by
    ext j i; simp [frameMatrix_apply, Φ]
  rw [← Matrix.det_transpose, hT, Matrix.det_vandermonde_ne_zero_iff]
  exact Nat.cast_injective.comp (Fin.val_injective.comp c.injective)

/-- In real dimension `M ≥ 1`, the smallest injective measurement count is `N^*_ℝ(M) = 2M - 1`. -/
theorem smallestInjectiveCountReal_eq {M : ℕ} (hM : 1 ≤ M) :
    smallestInjectiveCountReal M = 2 * M - 1 := by
  let Φ : Fin (2 * M - 1) → EuclideanSpace ℝ (Fin M) :=
    fun n ↦ WithLp.toLp 2 fun m : Fin M ↦ (n : ℝ) ^ (m : ℕ)
  have hΦ : Function.Injective (intensityQuotientReal Φ) :=
    (injective_intensityQuotientReal_iff_isFullSpark hM Φ).mpr
      (isFullSpark_vandermondeReal (by omega))
  rw [smallestInjectiveCountReal_def]
  refine le_antisymm (Nat.sInf_le ⟨Φ, hΦ⟩) (le_csInf ⟨2 * M - 1, Φ, hΦ⟩ ?_)
  rintro N ⟨Ψ, hΨ⟩; by_contra hlt
  exact not_injective_intensityQuotientReal_of_lt hM (by omega) Ψ hΨ

/-- An `M × M` matrix over a field has rank at most `2` iff all of its `3 × 3` minors vanish. -/
theorem rank_le_two_iff_forall_submatrix_three_det_eq_zero {K : Type*} [Field K] {M : ℕ}
    (A : Matrix (Fin M) (Fin M) K) :
    A.rank ≤ 2 ↔ ∀ (r c : Fin 3 ↪ Fin M), (A.submatrix r c).det = 0 :=
  Matrix.rank_le_iff_forall_det_submatrix_eq_zero (A := A) (p := 2)

/-- Existence form of the HMW test: when `ker (superAnalysisOp Φ)` has dimension `1`, checking
a single nonzero kernel element for nonsingularity suffices. -/
theorem passesHMWTest_iff_exists {N : ℕ} (Φ : Fin N → EuclideanSpace ℂ (Fin 3)) :
    PassesHMWTest Φ ↔ LinearMap.ker (superAnalysisOp Φ) = ⊥ ∨
      (Module.finrank ℝ (LinearMap.ker (superAnalysisOp Φ)) = 1 ∧
        ∃ H ∈ LinearMap.ker (superAnalysisOp Φ), H ≠ 0 ∧
          (H : Matrix (Fin 3) (Fin 3) ℂ).det ≠ 0) := by
  rw [passesHMWTest_def]; constructor
  · rintro (hbot | ⟨h1, hall⟩)
    · exact Or.inl hbot
    · refine Or.inr ⟨h1, ?_⟩
      obtain ⟨H, hHker, hH0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (show LinearMap.ker (superAnalysisOp Φ) ≠ ⊥ from fun hbot ↦ by
          rw [hbot, finrank_bot] at h1; omega)
      exact ⟨H, hHker, hH0, hall H hHker hH0⟩
  · rintro (hbot | ⟨h1, H₀, hH₀ker, hH₀ne, hdet₀⟩)
    · exact Or.inl hbot
    · refine Or.inr ⟨h1, fun H hHker hH0 ↦ ?_⟩
      have hspan : Submodule.span ℝ {H₀} = LinearMap.ker (superAnalysisOp Φ) :=
        Submodule.eq_of_le_of_finrank_le
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hH₀ker))
          (by rw [h1, finrank_span_singleton hH₀ne])
      rw [← hspan, Submodule.mem_span_singleton] at hHker; obtain ⟨c, rfl⟩ := hHker
      have hc : c ≠ 0 := fun h0 ↦ hH0 (by rw [h0, zero_smul])
      have hdet_c : ((c • H₀ : HermitianMat 3) : Matrix (Fin 3) (Fin 3) ℂ).det =
          (c : ℂ) ^ 3 * (H₀ : Matrix (Fin 3) (Fin 3) ℂ).det := by
        change ((c : ℂ) • (H₀ : Matrix (Fin 3) (Fin 3) ℂ)).det = _
        rw [Matrix.det_smul, Fintype.card_fin]
      rw [hdet_c]; exact mul_ne_zero (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr hc)) hdet₀

/-- Pruned column ensemble from `K` `M × M` matrices (`1 ≤ K`, `1 ≤ M`), keeping all `M` columns
of `U 0` and the first `M - 1` columns of `U k` for `1 ≤ k`. -/
def dropLastMatrixCols {M K : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M)
    (U : Fin K → Matrix (Fin M) (Fin M) ℂ) :
    Fin (M + (K - 1) * (M - 1)) → EuclideanSpace ℂ (Fin M) :=
  Fin.addCases (fun j : Fin M ↦ WithLp.toLp 2 fun i ↦ U ⟨0, hK⟩ i j)
    (fun r : Fin ((K - 1) * (M - 1)) ↦
      let kj := finProdFinEquiv.symm r
      WithLp.toLp 2 fun i ↦
        U (Fin.cast (Nat.sub_add_cancel hK) kj.1.succ) i
          (Fin.cast (Nat.sub_add_cancel hM) kj.2.castSucc))

/-- Definitional unfolding of `dropLastMatrixCols`. -/
theorem dropLastMatrixCols_def {M K : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M)
    (U : Fin K → Matrix (Fin M) (Fin M) ℂ) :
    dropLastMatrixCols hK hM U =
      Fin.addCases (fun j : Fin M ↦ WithLp.toLp 2 fun i ↦ U ⟨0, hK⟩ i j)
        (fun r : Fin ((K - 1) * (M - 1)) ↦
          let kj := finProdFinEquiv.symm r
          WithLp.toLp 2 fun i ↦
            U (Fin.cast (Nat.sub_add_cancel hK) kj.1.succ) i
              (Fin.cast (Nat.sub_add_cancel hM) kj.2.castSucc)) := by rfl

@[simp, grind =]
theorem dropLastMatrixCols_castAdd {M K : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M)
    (U : Fin K → Matrix (Fin M) (Fin M) ℂ) (j : Fin M) (i : Fin M) :
    dropLastMatrixCols hK hM U (Fin.castAdd ((K - 1) * (M - 1)) j) i = U ⟨0, hK⟩ i j := by
  simp [dropLastMatrixCols_def]

@[simp, grind =]
theorem dropLastMatrixCols_natAdd {M K : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M)
    (U : Fin K → Matrix (Fin M) (Fin M) ℂ) (k : Fin (K - 1)) (j : Fin (M - 1)) (i : Fin M) :
    dropLastMatrixCols hK hM U (Fin.natAdd M (finProdFinEquiv (k, j))) i =
      U (Fin.cast (Nat.sub_add_cancel hK) k.succ) i
        (Fin.cast (Nat.sub_add_cancel hM) j.castSucc) := by
  simp only [dropLastMatrixCols_def, Fin.addCases_right, Equiv.symm_apply_apply]

/-- Dropping the last column from each unitary matrix after the first preserves injectivity of
complex intensity measurements, leaving `M + (K - 1) * (M - 1)` (`= K * M - (K - 1)`)
vectors. -/
theorem injective_of_unitary_drop_last_cols {M K : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M)
    (U : Fin K → Matrix.unitaryGroup (Fin M) ℂ)
    (hinj : Function.Injective (intensityQuotientComplex
      (concatMatrixCols fun k ↦ (U k : Matrix (Fin M) (Fin M) ℂ)))) :
    Function.Injective (intensityQuotientComplex
      (dropLastMatrixCols hK hM fun k ↦ (U k : Matrix (Fin M) (Fin M) ℂ))) := by
  let Umat : Fin K → Matrix (Fin M) (Fin M) ℂ := fun k ↦ (U k : Matrix (Fin M) (Fin M) ℂ)
  let Φ := concatMatrixCols Umat
  let Ψ := dropLastMatrixCols hK hM Umat
  rw [injective_intensityQuotientComplex_iff_forall_ker_rank]; intro H hH
  rw [LinearMap.mem_ker] at hH
  have hΨ_zero : ∀ n, superAnalysisOp Ψ H n = 0 := fun n ↦ by rw [hH]; rfl
  have hΦ_unitary_sum : ∀ k : Fin K,
      (∑ j : Fin M, superAnalysisOp Φ H (finProdFinEquiv (k, j))) =
        ((H : Matrix (Fin M) (Fin M) ℂ).trace).re := fun k ↦ by
    rw [← sum_superAnalysisOp_unitary (U k) H]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [superAnalysisOp_apply]
    have hvec : Φ (finProdFinEquiv (k, j)) =
        WithLp.toLp 2 fun i ↦ (U k : Matrix (Fin M) (Fin M) ℂ) i j := by
      ext i; simp [Φ, concatMatrixCols_apply, Umat]
    rw [hvec]
  have hΦ_0 : ∀ j : Fin M, superAnalysisOp Φ H (finProdFinEquiv (⟨0, hK⟩, j)) = 0 := fun j ↦ by
    have hvec : Φ (finProdFinEquiv (⟨0, hK⟩, j)) = Ψ (Fin.castAdd ((K - 1) * (M - 1)) j) := by
      ext i; simp [Φ, Ψ]
    rw [superAnalysisOp_apply, hvec, ← superAnalysisOp_apply, hΨ_zero]
  have htr : ((H : Matrix (Fin M) (Fin M) ℂ).trace).re = 0 := by
    rw [← hΦ_unitary_sum ⟨0, hK⟩]; exact Finset.sum_eq_zero fun j _ ↦ hΦ_0 j
  have hH_Φ : H ∈ LinearMap.ker (superAnalysisOp Φ) := by
    rw [LinearMap.mem_ker]; ext n
    obtain ⟨⟨k, j⟩, rfl⟩ := finProdFinEquiv.surjective n; rw [PiLp.zero_apply]
    by_cases hk0 : (k : ℕ) = 0
    · have hk : k = ⟨0, hK⟩ := Fin.ext hk0
      rw [hk]; exact hΦ_0 j
    · let k' : Fin (K - 1) := ⟨k.1 - 1, by omega⟩
      have hk_eq : Fin.cast (Nat.sub_add_cancel hK) k'.succ = k := by ext; simp [k']; omega
      have hΦ_lt : ∀ j' : Fin (M - 1),
          superAnalysisOp Φ H
            (finProdFinEquiv (k, Fin.cast (Nat.sub_add_cancel hM) j'.castSucc)) = 0 := by
        intro j'
        have hvec : Φ (finProdFinEquiv (k, Fin.cast (Nat.sub_add_cancel hM) j'.castSucc)) =
            Ψ (Fin.natAdd M (finProdFinEquiv (k', j'))) := by ext i; simp [Φ, Ψ, hk_eq]
        rw [superAnalysisOp_apply, hvec, ← superAnalysisOp_apply, hΨ_zero]
      by_cases hj : (j : ℕ) < M - 1
      · have hj_eq : Fin.cast (Nat.sub_add_cancel hM) (⟨j.1, hj⟩ : Fin (M - 1)).castSucc = j := by
          ext; simp
        rw [← hj_eq]; exact hΦ_lt ⟨j.1, hj⟩
      · have hsum_k := hΦ_unitary_sum k; rw [htr] at hsum_k
        have heq_sum :
            (∑ j' : Fin ((M - 1) + 1),
              superAnalysisOp Φ H (finProdFinEquiv (k, Fin.cast (Nat.sub_add_cancel hM) j'))) =
              ∑ j' : Fin M, superAnalysisOp Φ H (finProdFinEquiv (k, j')) :=
          Fintype.sum_equiv (finCongr (Nat.sub_add_cancel hM)) _ _ fun _ ↦ rfl
        rw [Fin.sum_univ_castSucc] at heq_sum
        have hsum_zero : (∑ j' : Fin (M - 1), superAnalysisOp Φ H
            (finProdFinEquiv (k, Fin.cast (Nat.sub_add_cancel hM) j'.castSucc))) = 0 :=
          Finset.sum_eq_zero fun j' _ ↦ hΦ_lt j'
        have hj_last : Fin.cast (Nat.sub_add_cancel hM) (Fin.last (M - 1)) = j := by
          ext; simp; omega
        rw [← hj_last]; linarith [hsum_k, heq_sum, hsum_zero]
  exact (injective_intensityQuotientComplex_iff_forall_ker_rank Φ).mp hinj H hH_Φ

/-- If three `M × M` unitary matrices (`1 ≤ M`) yield an injective measurement ensemble, then
dropping the last column of the second and third matrices shows `N^*(M) ≤ 3 * M - 2`. -/
theorem smallestInjectiveCount_le_of_unitary_triple {M : ℕ} (hM : 1 ≤ M)
    (U₁ U₂ U₃ : Matrix.unitaryGroup (Fin M) ℂ)
    (hinj : Function.Injective (intensityQuotientComplex
      (concatMatrixCols ![(U₁ : Matrix (Fin M) (Fin M) ℂ),
        (U₂ : Matrix (Fin M) (Fin M) ℂ), (U₃ : Matrix (Fin M) (Fin M) ℂ)]))) :
    smallestInjectiveCount M ≤ 3 * M - 2 := by
  let U : Fin 3 → Matrix.unitaryGroup (Fin M) ℂ := ![U₁, U₂, U₃]
  have hU_eq : (fun k : Fin 3 ↦ (U k : Matrix (Fin M) (Fin M) ℂ)) =
      ![(U₁ : Matrix (Fin M) (Fin M) ℂ), (U₂ : Matrix (Fin M) (Fin M) ℂ),
        (U₃ : Matrix (Fin M) (Fin M) ℂ)] := by ext k i j; fin_cases k <;> rfl
  have hpruned := injective_of_unitary_drop_last_cols (by omega : 1 ≤ 3) hM U
    (by simpa [hU_eq] using hinj)
  let e : Fin (3 * M - 2) ≃ Fin (M + (3 - 1) * (M - 1)) := finCongr (by omega)
  let Ψ : Fin (3 * M - 2) → EuclideanSpace ℂ (Fin M) :=
    dropLastMatrixCols (by omega : 1 ≤ 3) hM (fun k ↦ (U k : Matrix (Fin M) (Fin M) ℂ)) ∘ e
  have hΨ : Function.Injective (intensityQuotientComplex Ψ) := by
    intro q₁ q₂ hEq; apply hpruned
    obtain ⟨x, rfl⟩ : ∃ x, mkComplexPhase x = q₁ :=
      Quotient.inductionOn q₁ fun x ↦ ⟨x, mkComplexPhase_def x⟩
    obtain ⟨y, rfl⟩ : ∃ y, mkComplexPhase y = q₂ :=
      Quotient.inductionOn q₂ fun y ↦ ⟨y, mkComplexPhase_def y⟩
    rw [intensityQuotientComplex_mk, intensityQuotientComplex_mk] at hEq ⊢; ext n
    simpa [Ψ, intensityMap_apply] using
      congrArg (fun v : EuclideanSpace ℝ (Fin (3 * M - 2)) ↦ v (e.symm n)) hEq
  rw [smallestInjectiveCount_def]; exact Nat.sInf_le ⟨Ψ, hΨ⟩

end InjectiveCountsAndPruning

/-! ### Real Full-Spark Genericity -/
section RealFullSparkGenericity

/-- Parameterize an `N`-vector real ensemble in `ℝ^M` by `MN` real coordinates. -/
def realFrameOfCoords {M N : ℕ} (x : Fin N × Fin M → ℝ) :
    Fin N → EuclideanSpace ℝ (Fin M) :=
  fun n ↦ WithLp.toLp 2 fun m ↦ x (n, m)

/-- Definitional unfolding of `realFrameOfCoords`. -/
theorem realFrameOfCoords_def {M N : ℕ} (x : Fin N × Fin M → ℝ) :
    realFrameOfCoords x = fun n ↦ WithLp.toLp 2 fun m ↦ x (n, m) := by rfl

@[simp, grind =]
theorem realFrameOfCoords_apply {M N : ℕ} (x : Fin N × Fin M → ℝ) (n : Fin N) (m : Fin M) :
    realFrameOfCoords x n m = x (n, m) := by rfl

/-- For `M ≤ N`, real full-spark ensembles form a nonempty Zariski-open subset of
`Fin N × Fin M → ℝ`. -/
theorem isNonemptyZariskiOpen_isFullSpark_real {M N : ℕ} (hMN : M ≤ N) :
    IsNonemptyZariskiOpen {x : Fin N × Fin M → ℝ |
      IsFullSpark (𝕜 := ℝ) M (realFrameOfCoords x)} := by
  classical
  let P : MvPolynomial (Fin N × Fin M) ℝ :=
    ∏ c : Fin M ↪ Fin N, (Matrix.of fun i j ↦ MvPolynomial.X (c j, i)).det
  have hP_eval : ∀ x : Fin N × Fin M → ℝ, MvPolynomial.eval x P =
      ∏ c : Fin M ↪ Fin N, ((frameMatrix (realFrameOfCoords x)).submatrix id c).det := by
    intro x; dsimp [P]; rw [map_prod]; refine Finset.prod_congr rfl fun c _ ↦ ?_
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    congr 1; ext i j; simp [frameMatrix_apply, realFrameOfCoords_apply]
  have hset : {x : Fin N × Fin M → ℝ | IsFullSpark (𝕜 := ℝ) M (realFrameOfCoords x)} =
      {x : Fin N × Fin M → ℝ | MvPolynomial.eval x P ≠ 0} := by
    ext x; simp only [Set.mem_ofPred_eq, hP_eval x, Finset.prod_ne_zero_iff, Finset.mem_univ,
      forall_true_left]
    rw [← inGeneralLinearPosition_frameMatrix_iff_isFullSpark hMN,
      Matrix.inGeneralLinearPosition_iff_forall_submatrix_det_ne_zero (by simpa using hMN)]
  rw [hset]
  refine isNonemptyZariskiOpen_setOf_eval_ne_zero P ⟨fun nm ↦ (nm.1 : ℝ) ^ (nm.2 : ℕ), ?_⟩
  rw [hP_eval, Finset.prod_ne_zero_iff]; intro c _
  have hT : ((frameMatrix (realFrameOfCoords fun nm : Fin N × Fin M ↦
        (nm.1 : ℝ) ^ (nm.2 : ℕ))).submatrix id c)ᵀ =
      Matrix.vandermonde (fun j : Fin M ↦ ((c j : ℕ) : ℝ)) := by
    ext j i; simp [frameMatrix_apply, realFrameOfCoords_apply]
  rw [← Matrix.det_transpose, hT, Matrix.det_vandermonde_ne_zero_iff]
  exact Nat.cast_injective.comp (Fin.val_injective.comp c.injective)

/-- For `M ≤ N`, real full-spark ensembles form an open subset of `Fin N × Fin M → ℝ`. -/
theorem isOpen_isFullSpark_real {M N : ℕ} (hMN : M ≤ N) :
    IsOpen {x : Fin N × Fin M → ℝ | IsFullSpark (𝕜 := ℝ) M (realFrameOfCoords x)} :=
  (isNonemptyZariskiOpen_isFullSpark_real hMN).isOpen

/-- For `M ≤ N`, real full-spark ensembles form a dense subset of `Fin N × Fin M → ℝ`. -/
theorem dense_isFullSpark_real {M N : ℕ} (hMN : M ≤ N) :
    Dense {x : Fin N × Fin M → ℝ | IsFullSpark (𝕜 := ℝ) M (realFrameOfCoords x)} :=
  (isNonemptyZariskiOpen_isFullSpark_real hMN).dense

/-- For `M ≤ N`, non-full-spark real coordinate ensembles have Lebesgue measure zero, bridged
via `Matrix.measure_not_inGeneralLinearPosition_eq_zero`. -/
theorem measure_not_isFullSpark_real_eq_zero {M N : ℕ} (hMN : M ≤ N) :
    (MeasureTheory.volume : MeasureTheory.Measure (Fin N × Fin M → ℝ))
      {x : Fin N × Fin M → ℝ | ¬ IsFullSpark (𝕜 := ℝ) M (realFrameOfCoords x)} = 0 := by
  let eMat : Matrix (Fin M) (Fin N) ℝ ≃ᵐ (Fin N × Fin M → ℝ) :=
    (TauCeti.matrixVecMeasurableEquiv (m := Fin M) (n := Fin N) (α := ℝ) 2).trans
      (MeasurableEquiv.toLp 2 (Fin N × Fin M → ℝ)).symm
  have hmp : MeasureTheory.MeasurePreserving eMat MeasureTheory.volume MeasureTheory.volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin N × Fin M)).comp
      (TauCeti.volume_preserving_matrixVecMeasurableEquiv (m := Fin M) (n := Fin N))
  have hpre : eMat ⁻¹'
        {x : Fin N × Fin M → ℝ | ¬ IsFullSpark (𝕜 := ℝ) M (realFrameOfCoords x)} =
      {A : Matrix (Fin M) (Fin N) ℝ | ¬ A.InGeneralLinearPosition} := by
    ext A
    have hframe : frameMatrix (realFrameOfCoords (eMat A)) = A := by
      ext i j; simp [eMat, frameMatrix_apply, realFrameOfCoords_apply, Matrix.vec]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq,
      ← inGeneralLinearPosition_frameMatrix_iff_isFullSpark hMN, hframe]
  have hmeas : MeasurableSet
      {x : Fin N × Fin M → ℝ | ¬ IsFullSpark (𝕜 := ℝ) M (realFrameOfCoords x)} :=
    (isOpen_isFullSpark_real hMN).isClosed_compl.measurableSet
  rw [← hmp.measure_preimage hmeas.nullMeasurableSet, hpre]
  exact Matrix.measure_not_inGeneralLinearPosition_eq_zero

/-- When `2 * M - 1 ≤ N`, generic real ensembles are full spark, satisfy the real complement
property, and yield injective real intensity measurements. -/
theorem isGeneric_isFullSpark_and_injective_real {M N : ℕ} (hN : 2 * M - 1 ≤ N) :
    ∃ U : Set (Fin N × Fin M → ℝ), IsNonemptyZariskiOpen U ∧
      ∀ x ∈ U, IsFullSpark (𝕜 := ℝ) M (realFrameOfCoords x) ∧
        IsComplementProperty (𝕜 := ℝ) (realFrameOfCoords x) ∧
        Function.Injective (intensityQuotientReal (realFrameOfCoords x)) := by
  have hMN : M ≤ N := by omega
  refine ⟨{x : Fin N × Fin M → ℝ | IsFullSpark (𝕜 := ℝ) M (realFrameOfCoords x)},
    isNonemptyZariskiOpen_isFullSpark_real hMN, fun x hx ↦ ?_⟩
  have hCP : IsComplementProperty (𝕜 := ℝ) (realFrameOfCoords x) :=
    isComplementProperty_of_isFullSpark (by simpa using hN) hx
  exact ⟨hx, hCP, (injective_intensityQuotientReal_iff_isComplementProperty _).mpr hCP⟩

end RealFullSparkGenericity
end Papers.arxiv_1302_4618
end
