module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Iwen, Felix Krahmer, "Fast Subspace
   Approximation via Greedy Least-Squares", arXiv:1312.1413 (v1),
   https://arxiv.org/abs/1312.1413. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1312_1413.WidthOpt
public import PaperLib.Geometry.Convex.Busemann.Basic
public import PaperLib.Analysis.Matrix.MatrixSign.EckartYoung
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Fin.Tuple.Sort

import PaperLib.Analysis.Matrix.SchattenNorm
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Spectrum

/-!
# John's Ellipsoid Containment Theorem and Properties of $n$-Widths

Formalization of Section 2.2 (`thm:John` and `lem:widthBasics`) and Appendix A (`lem1Appendix`)
of Mark Iwen and Felix Krahmer, *Fast Subspace Approximation via Greedy Least-Squares*
(`arXiv:1312.1413v1`):

* **Theorem 2 (`thm:John`)**: Fritz John's ellipsoid containment theorem
  `john_ellipsoid_containment` producing a symmetric positive-definite matrix `Q` with
  `psdEllipsoid Q ⊆ K ⊆ √N • psdEllipsoid Q`.
* **Lemma 1 (parts 1–6)**: Translation invariance (`widthBasics_part1`),
  existence of an optimal `n`-dimensional linear subspace for `symmetrizeFinset P`
  (`widthBasics_part2`), the symmetrization width bound `d^{(∞)}_n(P̄) ≤ 2 d^{(∞)}_n(P)`
  (`widthBasics_part3`), monotonicity under bounded inclusion (`widthBasics_part4`), convex-hull
  invariance (`widthBasics_part5`), and the exact Kolmogorov `n`-width of a centered ellipsoid
  (`widthBasics_part6`, `widthBasics_part6_eigenvectorSpan`).

## Main declarations

* `Papers.«arxiv-1312.1413».john_ellipsoid_containment`
* `Papers.«arxiv-1312.1413».widthBasics_part1`
* `Papers.«arxiv-1312.1413».widthBasics_part2`
* `Papers.«arxiv-1312.1413».widthBasics_part3`
* `Papers.«arxiv-1312.1413».widthBasics_part4`
* `Papers.«arxiv-1312.1413».widthBasics_part5`
* `Papers.«arxiv-1312.1413».widthBasics_part6`
* `Papers.«arxiv-1312.1413».widthBasics_part6_eigenvectorSpan`

## Source correspondence

* `Kolm_Width_JVer_SUBMITTED.tex`:
  - Theorem 2 -> `john_ellipsoid_containment`
  - Lemma 1 & Appendix A ->
    `widthBasics_part1` .. `widthBasics_part6`, `widthBasics_part6_eigenvectorSpan`

## Formalization notes

* In Lemma 1(6) (Section 2.2 of `Kolm_Width_JVer_SUBMITTED.tex`), the 1-indexed singular value
  index is printed as `σ_{N - n + 1}(Q)` instead of `σ_{N - n}(Q)` (0-indexed `N - n - 1`
  for `n < N`, and `0` for `n = N`). `widthBasics_part6` states the corrected formula; see
  `Papers/arxiv-1312.1413/README.md` (`## Formalization Notes`) and
  `Papers/arxiv-1312.1413/Errata.lean`.
-/

public section

open scoped InnerProductSpace Matrix Pointwise Topology

namespace Papers.arxiv_1312_1413

open scoped Papers.arxiv_1312_1413

/-! ### 1. John's Ellipsoid Containment Theorem (Theorem 2) -/

private lemma isCenteredSymmetricConvexBody_of_symmetric_interior {N : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin N))}
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K)
    (hK_symm : ∀ x ∈ K, -x ∈ K) (hK_int : (interior K).Nonempty) :
    Convex.IsCenteredSymmetricConvexBody K := by
  refine ⟨hK_convex, hK_compact.isClosed, hK_compact.isBounded, ?_, hK_symm⟩
  obtain ⟨y, hy⟩ := hK_int
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hy ⊢
  obtain ⟨r, hr_pos, hr_sub⟩ := hy
  refine ⟨r / 2, half_pos hr_pos, fun z hz ↦ ?_⟩
  have hy2z : y + (2 : ℝ) • z ∈ Metric.ball y r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by norm_num)]
    rw [Metric.mem_ball, dist_zero_right] at hz
    linarith
  have h1 : y + (2 : ℝ) • z ∈ K := hr_sub hy2z
  have h2 : -y ∈ K := hK_symm y (hr_sub (Metric.mem_ball_self hr_pos))
  have hz_eq : z = (1 / 2 : ℝ) • (y + (2 : ℝ) • z) + (1 / 2 : ℝ) • (-y) := by
    module
  rw [hz_eq]
  exact hK_convex h1 h2 (by norm_num) (by norm_num) (by norm_num)

/-- **Theorem 2 (`thm:John`, John's ellipsoid containment theorem)**: for any compact, convex,
origin-symmetric body `K ⊆ ℝ^N` with nonempty interior, there exists a symmetric
positive-definite matrix `Q ∈ ℝ^{N × N}` whose ellipsoid `E = { x | xᵀ Q x ≤ 1 }` satisfies
`E ⊆ K ⊆ √N • E`. -/
theorem john_ellipsoid_containment {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))}
    (hK_compact : IsCompact K) (hK_convex : Convex ℝ K)
    (hK_symm : ∀ x ∈ K, -x ∈ K) (hK_int : (interior K).Nonempty) :
    ∃ Q : Matrix (Fin N) (Fin N) ℝ,
      Q.IsSymm ∧ Q.PosDef ∧
      psdEllipsoid Q ⊆ K ∧ K ⊆ Real.sqrt N • psdEllipsoid Q := by
  have hK : Convex.IsCenteredSymmetricConvexBody K :=
    isCenteredSymmetricConvexBody_of_symmetric_interior hK_compact hK_convex hK_symm hK_int
  let X := Convex.MinkowskiNormedSpace K hK
  let e : X ≃L[ℝ] EuclideanSpace ℝ (Fin N) :=
    Convex.MinkowskiNormedSpace.continuousLinearEquiv K hK
  have hdim : Module.finrank ℝ X = N := by
    rw [Convex.MinkowskiNormedSpace.finrank_eq, finrank_euclideanSpace_fin]
  obtain ⟨T₀, hT₀⟩ := Convex.exists_isMaxVolumeEllipsoid_fin (d := N) (X := X) hdim
  let T : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N) := T₀.trans e
  let M : Matrix (Fin N) (Fin N) ℝ :=
    (Matrix.GeneralLinearGroup.ofEuclideanCLE T.symm : Matrix (Fin N) (Fin N) ℝ)
  let Q : Matrix (Fin N) (Fin N) ℝ := Mᴴ * M
  have hM_apply : ∀ x : EuclideanSpace ℝ (Fin N), M.toEuclideanLin x = T.symm x := by
    intro x
    have hclm := Matrix.GeneralLinearGroup.toEuclideanCLM_ofEuclideanCLE T.symm
    exact DFunLike.congr_fun hclm x
  have hQ_quad : ∀ x : EuclideanSpace ℝ (Fin N),
      ⟪x, Q.toEuclideanLin x⟫_ℝ = ‖T.symm x‖ ^ 2 := by
    intro x
    calc
      ⟪x, Q.toEuclideanLin x⟫_ℝ =
          ⟪M.toEuclideanLin x, (1 : Matrix (Fin N) (Fin N) ℝ).toEuclideanLin
            (M.toEuclideanLin x)⟫_ℝ := by
        simpa [Q] using (Matrix.inner_toEuclideanLin_toEuclideanLin M
          (1 : Matrix (Fin N) (Fin N) ℝ) x).symm
      _ = ⟪T.symm x, T.symm x⟫_ℝ := by simp [hM_apply]
      _ = ‖T.symm x‖ ^ 2 := real_inner_self_eq_norm_sq _
  have hQ_herm : Q.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self M
  have hQ_symm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ_herm
  have hQ_posDef : Q.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hQ_herm, fun v hv ↦ ?_⟩
    let x : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 v
    have hx : x ≠ 0 := by
      intro h
      dsimp [x] at h
      exact hv (by simpa using congrArg (WithLp.ofLp : WithLp 2 (Fin N → ℝ) → Fin N → ℝ) h)
    have hTsym_ne : T.symm x ≠ 0 := by
      intro h0
      exact hx (T.symm.injective (by simpa using h0))
    have hdot : star v ⬝ᵥ (Q *ᵥ v) = ⟪x, Q.toEuclideanLin x⟫_ℝ := by
      simp [x, Matrix.toEuclideanLin, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct_comm]
    rw [hdot, hQ_quad]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hTsym_ne)
  refine ⟨Q, hQ_symm, hQ_posDef, ?_, ?_⟩
  · intro x hx
    rw [mem_psdEllipsoid_iff, hQ_quad] at hx
    have hnorm_le : ‖T.symm x‖ ≤ 1 := by
      nlinarith [norm_nonneg (T.symm x)]
    have hT₀_eq : T₀ (T.symm x) = e.symm x := by
      dsimp [T]
      simp
    have hgauge : gauge K x ≤ 1 := by
      have hn1 : ‖T₀ (T.symm x)‖ ≤ 1 :=
        ((T₀ : EuclideanSpace ℝ (Fin N) →L[ℝ] X).le_of_opNorm_le hT₀.norm_le_one _).trans
          (by simpa using hnorm_le)
      rw [hT₀_eq, Convex.MinkowskiNormedSpace.norm_eq_gauge,
        Convex.MinkowskiNormedSpace.continuousLinearEquiv_symm_apply,
        Convex.MinkowskiNormedSpace.ofMinkowski_toMinkowski] at hn1
      exact hn1
    exact hK.mem_iff_gauge_le_one.mpr hgauge
  · intro x hx
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have hx0 : x = 0 := Subsingleton.elim _ _
      subst hx0
      refine ⟨0, ?_, by simp⟩
      simp [mem_psdEllipsoid_iff]
    · have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
      have hbound : ‖T.symm x‖ ≤ Real.sqrt N := by
        have hb := hT₀.norm_le_sqrt_finrank_mul_norm_apply (T.symm x)
        have hT₀_eq : T₀ (T.symm x) = e.symm x := by dsimp [T]; simp
        rw [finrank_euclideanSpace_fin, hT₀_eq, Convex.MinkowskiNormedSpace.norm_eq_gauge,
          Convex.MinkowskiNormedSpace.continuousLinearEquiv_symm_apply,
          Convex.MinkowskiNormedSpace.ofMinkowski_toMinkowski] at hb
        calc
          ‖T.symm x‖ ≤ Real.sqrt N * gauge K x := hb
          _ ≤ Real.sqrt N * 1 :=
            mul_le_mul_of_nonneg_left (hK.mem_iff_gauge_le_one.mp hx) hsqrt_pos.le
          _ = Real.sqrt N := mul_one _
      let y : EuclideanSpace ℝ (Fin N) := (Real.sqrt N)⁻¹ • x
      refine ⟨y, ?_, ?_⟩
      · rw [mem_psdEllipsoid_iff, hQ_quad]
        dsimp [y]
        rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)]
        have h1 : (Real.sqrt N)⁻¹ * ‖T.symm x‖ ≤ 1 := by
          rw [inv_mul_le_iff₀ hsqrt_pos, mul_one]
          exact hbound
        calc
          ((Real.sqrt N)⁻¹ * ‖T.symm x‖) ^ 2 ≤ 1 ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
          _ = 1 := one_pow 2
      · dsimp [y]
        rw [smul_smul, mul_inv_cancel₀ hsqrt_pos.ne', one_smul]

private lemma sub_sub_proj_eq {G : Type*} [AddCommGroup G] (y z py pz a : G) :
    (y - z) - ((py - pz) + (a - z - (0 - pz))) = y - (py + a) := by
  abel

private lemma mean_sub_proj_eq {G : Type*} [AddCommGroup G] [Module ℝ G]
    {c : ℝ} (hc : c ≠ 0) (sx sp a : G) :
    c • sx - (c • sp + a) = c • (sx - (sp + c⁻¹ • a)) := by
  rw [smul_sub, smul_add, smul_smul, mul_inv_cancel₀ hc, one_smul]

private lemma diff_sub_proj_eq {G : Type*} [AddCommGroup G] (y m py pm a : G) :
    (y - m) - (py - pm) = (y - (py + a)) - (m - (pm + a)) := by
  abel

private lemma neg_sub_proj_eq {G : Type*} [AddCommGroup G] (y m py pm : G) :
    (m - y) - (pm - py) = -((y - m) - (py - pm)) := by
  abel

private noncomputable def translateGamma {N n : ℕ} (A : Gamma N n ⊤)
    (v : EuclideanSpace ℝ (Fin N)) : Gamma N n ⊤ where
  toAffineSubspace := AffineSubspace.mk'
    (affineOffset A.toAffineSubspace + v) (affineParallelSubspace A.toAffineSubspace)
  nonempty := ⟨⟨affineOffset A.toAffineSubspace + v, AffineSubspace.self_mem_mk' _ _⟩⟩
  le_subspace := le_top
  finrank_eq := by
    rw [AffineSubspace.direction_mk', affineParallelSubspace_def]
    exact A.finrank_eq

private lemma dInfty_image_sub_translateGamma {N n : ℕ}
    (T : Set (EuclideanSpace ℝ (Fin N))) (A : Gamma N n ⊤)
    (z : EuclideanSpace ℝ (Fin N)) :
    dInfty ((fun y ↦ y - z) '' T) (translateGamma A (-z)).toAffineSubspace =
      dInfty T A.toAffineSubspace := by
  have hproj_eq : ∀ y : EuclideanSpace ℝ (Fin N),
      ‖(y - z) - affineProj (translateGamma A (-z)).toAffineSubspace (y - z)‖ =
        ‖y - affineProj A.toAffineSubspace y‖ := by
    intro y
    have ha_proj : (affineParallelSubspace A.toAffineSubspace).starProjection
        (affineOffset A.toAffineSubspace) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff _).mpr
        (affineOffset_mem_orthogonal A.toAffineSubspace)
    have hvec : (y - z) - affineProj (translateGamma A (-z)).toAffineSubspace (y - z) =
        y - affineProj A.toAffineSubspace y := by
      dsimp [translateGamma]
      rw [affineProj_mk'_eq, affineProj_def, map_sub, map_add, ha_proj, ← sub_eq_add_neg,
        map_neg]
      exact sub_sub_proj_eq y z
        ((affineParallelSubspace A.toAffineSubspace).starProjection y)
        ((affineParallelSubspace A.toAffineSubspace).starProjection z)
        (affineOffset A.toAffineSubspace)
    rw [hvec]
  rw [dInfty_def, dInfty_def]
  congr 1
  ext r
  simp only [Set.mem_image, exists_exists_and_eq_and]
  exact exists_congr fun y ↦ and_congr_right fun _ ↦ by rw [hproj_eq y]

/-- **Lemma 1(1) (`lem:widthBasics`)**: Translation invariance of the Euclidean Kolmogorov
`n`-width: `d^{(∞)}_n(P - x, ℝ^N) = d^{(∞)}_n(P, ℝ^N)`. -/
theorem widthBasics_part1 {N n : ℕ} (P : Finset (EuclideanSpace ℝ (Fin N)))
    (x : EuclideanSpace ℝ (Fin N)) (hn : n ≤ N) :
    dInftyWidth n ((fun y ↦ y - x) '' (P : Set (EuclideanSpace ℝ (Fin N)))) ⊤ =
      dInftyWidth n (P : Set (EuclideanSpace ℝ (Fin N))) ⊤ := by
  let Pset : Set (EuclideanSpace ℝ (Fin N)) := (P : Set (EuclideanSpace ℝ (Fin N)))
  have htrans : ∀ (T : Set (EuclideanSpace ℝ (Fin N))) (z : EuclideanSpace ℝ (Fin N)),
      dInftyWidth n ((fun y ↦ y - z) '' T) ⊤ ≤ dInftyWidth n T ⊤ := by
    intro T z
    rw [dInftyWidth_def]
    have hne : ((fun A : Gamma N n ⊤ ↦ dInfty T A.toAffineSubspace) '' Set.univ).Nonempty := by
      obtain ⟨A₀⟩ := exists_gamma (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (by simpa using hn)
      exact ⟨_, ⟨A₀, Set.mem_univ A₀, rfl⟩⟩
    refine le_csInf hne ?_
    rintro _ ⟨A, _, rfl⟩
    calc
      dInftyWidth n ((fun y ↦ y - z) '' T) ⊤
        ≤ dInfty ((fun y ↦ y - z) '' T) (translateGamma A (-z)).toAffineSubspace :=
          dInftyWidth_le_dInfty (translateGamma A (-z))
      _ = dInfty T A.toAffineSubspace := dInfty_image_sub_translateGamma T A z
  refine le_antisymm (htrans Pset x) ?_
  have hback : Pset = (fun y ↦ y - (-x)) '' ((fun y ↦ y - x) '' Pset) := by
    ext y
    simp only [Set.mem_image, exists_exists_and_eq_and, sub_neg_eq_add, sub_add_cancel,
      exists_eq_right]
  calc
    dInftyWidth n Pset ⊤ =
        dInftyWidth n ((fun y ↦ y - (-x)) '' ((fun y ↦ y - x) '' Pset)) ⊤ := by
      conv_lhs => rw [hback]
    _ ≤ dInftyWidth n ((fun y ↦ y - x) '' Pset) ⊤ := htrans _ (-x)

/-- **Lemma 1(2) (`lem:widthBasics`)**: The symmetrized point set `P̄` admits an optimal
`n`-dimensional linear subspace `W` (`a_{A_opt} = 0`) achieving
`d^{(∞)}(P̄, W) = d^{(∞)}_n(P̄, ℝ^N)`. -/
theorem widthBasics_part2 {N n : ℕ} (P : Finset (EuclideanSpace ℝ (Fin N))) (hn : n ≤ N) :
    ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
      Module.finrank ℝ W = n ∧
      dInfty (symmetrizeFinset P : Set (EuclideanSpace ℝ (Fin N))) W.toAffineSubspace =
        dInftyWidth n (symmetrizeFinset P : Set (EuclideanSpace ℝ (Fin N))) ⊤ := by
  have hsymm : IsSymmetricPointSet (symmetrizeFinset P) := by
    rw [isSymmetricPointSet_iff]
    refine ⟨?_, ?_⟩
    · simp [symmetrizeFinset_def]
    · intro x hx
      simp only [symmetrizeFinset_def, Finset.mem_union, Finset.mem_image,
        Finset.mem_singleton] at hx ⊢
      rcases hx with (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | rfl
      · left; right; exact ⟨y, hy, (neg_sub _ _).symm⟩
      · left; left; exact ⟨y, hy, (neg_sub _ _).symm⟩
      · right; simp
  obtain ⟨h0, hneg⟩ := (isSymmetricPointSet_iff _).mp hsymm
  exact exists_optimal_submodule_dInfty_of_symmetric h0 hneg hn

/-- **Lemma 1(3) (`lem:widthBasics`)**: The Kolmogorov `n`-width of the symmetrized point set
`P̄` satisfies `d^{(∞)}_n(P̄, ℝ^N) ≤ 2 d^{(∞)}_n(P, ℝ^N)`. -/
theorem widthBasics_part3 {N n : ℕ} (P : Finset (EuclideanSpace ℝ (Fin N)))
    (hP : P.Nonempty) (hn : n ≤ N) :
    dInftyWidth n (symmetrizeFinset P : Set (EuclideanSpace ℝ (Fin N))) ⊤ ≤
      2 * dInftyWidth n (P : Set (EuclideanSpace ℝ (Fin N))) ⊤ := by
  let Pset : Set (EuclideanSpace ℝ (Fin N)) := (P : Set (EuclideanSpace ℝ (Fin N)))
  let PbarSet : Set (EuclideanSpace ℝ (Fin N)) :=
    (symmetrizeFinset P : Set (EuclideanSpace ℝ (Fin N)))
  obtain ⟨A, hA⟩ := exists_optimal_affineSubspace_dInfty P ⊤ (by simpa using hn)
  let W_gamma : Gamma N n ⊤ := Gamma.ofSubmodule (affineParallelSubspace A.toAffineSubspace) le_top
    (by rw [affineParallelSubspace_def]; exact A.finrank_eq)
  let d := dInfty Pset A.toAffineSubspace
  have hd_nonneg : 0 ≤ d := dInfty_nonneg _ _
  have hbdd : BddAbove ((fun x ↦ ‖x - affineProj A.toAffineSubspace x‖) '' Pset) :=
    bddAbove_residual_of_isBounded P.finite_toSet.isBounded A.toAffineSubspace
  have hcard_pos : (0 : ℝ) < P.card := Nat.cast_pos.mpr hP.card_pos
  have hmean_res : ‖pointMean P - affineProj A.toAffineSubspace (pointMean P)‖ ≤ d := by
    have hmean_eq : pointMean P - affineProj A.toAffineSubspace (pointMean P) =
        (1 / (P.card : ℝ)) • ∑ y ∈ P, (y - affineProj A.toAffineSubspace y) := by
      have hsum_proj : ∑ y ∈ P, affineProj A.toAffineSubspace y =
          (∑ y ∈ P, (affineParallelSubspace A.toAffineSubspace).starProjection y) +
            (P.card : ℝ) • affineOffset A.toAffineSubspace := by
        calc
          ∑ y ∈ P, affineProj A.toAffineSubspace y
            = ∑ y ∈ P, ((affineParallelSubspace A.toAffineSubspace).starProjection y +
                affineOffset A.toAffineSubspace) := by
                refine Finset.sum_congr rfl fun y _ ↦ ?_
                rw [affineProj_def]
          _ = (∑ y ∈ P, (affineParallelSubspace A.toAffineSubspace).starProjection y) +
                ∑ _y ∈ P, affineOffset A.toAffineSubspace := Finset.sum_add_distrib
          _ = (∑ y ∈ P, (affineParallelSubspace A.toAffineSubspace).starProjection y) +
                (P.card : ℝ) • affineOffset A.toAffineSubspace := by
                rw [Finset.sum_const, Nat.cast_smul_eq_nsmul]
      rw [pointMean_def, affineProj_def, map_smul, map_sum, Finset.sum_sub_distrib, hsum_proj,
        one_div]
      have h1 := mean_sub_proj_eq (inv_ne_zero hcard_pos.ne') (∑ x ∈ P, x)
        (∑ y ∈ P, (affineParallelSubspace A.toAffineSubspace).starProjection y)
        (affineOffset A.toAffineSubspace)
      rwa [inv_inv] at h1
    rw [hmean_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc
      1 / (P.card : ℝ) * ‖∑ y ∈ P, (y - affineProj A.toAffineSubspace y)‖
        ≤ 1 / (P.card : ℝ) * ∑ y ∈ P, ‖y - affineProj A.toAffineSubspace y‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ 1 / (P.card : ℝ) * ∑ _y ∈ P, d :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y hy ↦ le_dInfty_of_bddAbove hbdd hy)
          (by positivity)
      _ = d := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hcard_pos.ne', one_mul]
  have hW_bound : dInfty PbarSet
      (affineParallelSubspace A.toAffineSubspace).toAffineSubspace ≤ 2 * d := by
    refine dInfty_le_of_forall (by positivity) fun z hz ↦ ?_
    rw [affineProj_toAffineSubspace]
    have hdiff : ∀ y ∈ P,
        ‖(y - pointMean P) -
          (affineParallelSubspace A.toAffineSubspace).starProjection (y - pointMean P)‖ ≤
          2 * d := by
      intro y hy
      have heq : (y - pointMean P) -
          (affineParallelSubspace A.toAffineSubspace).starProjection (y - pointMean P) =
          (y - affineProj A.toAffineSubspace y) -
            (pointMean P - affineProj A.toAffineSubspace (pointMean P)) := by
        rw [affineProj_def, affineProj_def, map_sub]
        exact diff_sub_proj_eq y (pointMean P)
          ((affineParallelSubspace A.toAffineSubspace).starProjection y)
          ((affineParallelSubspace A.toAffineSubspace).starProjection (pointMean P))
          (affineOffset A.toAffineSubspace)
      calc
        ‖(y - pointMean P) -
            (affineParallelSubspace A.toAffineSubspace).starProjection (y - pointMean P)‖
          = ‖(y - affineProj A.toAffineSubspace y) -
              (pointMean P - affineProj A.toAffineSubspace (pointMean P))‖ := by rw [heq]
        _ ≤ ‖y - affineProj A.toAffineSubspace y‖ +
              ‖pointMean P - affineProj A.toAffineSubspace (pointMean P)‖ := norm_sub_le _ _
        _ ≤ d + d := add_le_add (le_dInfty_of_bddAbove hbdd hy) hmean_res
        _ = 2 * d := by ring
    simp only [PbarSet, Finset.mem_coe, symmetrizeFinset_def, Finset.mem_union, Finset.mem_image,
      Finset.mem_singleton] at hz
    rcases hz with (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | rfl
    · exact hdiff y hy
    · have hneg_eq : (pointMean P - y) -
          (affineParallelSubspace A.toAffineSubspace).starProjection (pointMean P - y) =
          -((y - pointMean P) -
            (affineParallelSubspace A.toAffineSubspace).starProjection (y - pointMean P)) := by
        rw [map_sub, map_sub]
        exact neg_sub_proj_eq y (pointMean P)
          ((affineParallelSubspace A.toAffineSubspace).starProjection y)
          ((affineParallelSubspace A.toAffineSubspace).starProjection (pointMean P))
      rw [hneg_eq, norm_neg]
      exact hdiff y hy
    · simp only [map_zero, sub_self, norm_zero]; positivity
  calc
    dInftyWidth n PbarSet ⊤
      ≤ dInfty PbarSet
          (affineParallelSubspace A.toAffineSubspace).toAffineSubspace :=
        dInftyWidth_le_dInfty W_gamma
    _ ≤ 2 * d := hW_bound
    _ = 2 * dInftyWidth n Pset ⊤ := by dsimp [d, Pset]; rw [hA]

/-- **Lemma 1(4) (`lem:widthBasics`)**: Monotonicity of Kolmogorov `n`-widths under inclusion:
`d^{(∞)}_n(B, ℝ^N) ≤ d^{(∞)}_n(C, ℝ^N)` whenever `B ⊆ C` and `C` is bounded. -/
theorem widthBasics_part4 {N n : ℕ} {B C : Set (EuclideanSpace ℝ (Fin N))}
    (hBC : B ⊆ C) (hC : Bornology.IsBounded C) (hn : n ≤ N) :
    dInftyWidth n B ⊤ ≤ dInftyWidth n C ⊤ := by
  rw [dInftyWidth_def, dInftyWidth_def]
  have hne : ((fun A : Gamma N n ⊤ ↦ dInfty C A.toAffineSubspace) '' Set.univ).Nonempty := by
    obtain ⟨A₀⟩ := exists_gamma (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (by simpa using hn)
    exact ⟨_, ⟨A₀, Set.mem_univ A₀, rfl⟩⟩
  refine le_csInf hne ?_
  rintro _ ⟨A, _, rfl⟩
  have hd_le : dInfty B A.toAffineSubspace ≤ dInfty C A.toAffineSubspace := by
    rcases B.eq_empty_or_nonempty with rfl | hB
    · have : dInfty (∅ : Set (EuclideanSpace ℝ (Fin N))) A.toAffineSubspace = 0 := by
        simp [dInfty_def]
      rw [this]
      exact dInfty_nonneg C A.toAffineSubspace
    · rw [dInfty_def, dInfty_def]
      exact csSup_le_csSup (bddAbove_residual_of_isBounded hC A.toAffineSubspace)
        (hB.image _) (Set.image_mono hBC)
  have hmem : dInfty B A.toAffineSubspace ∈
      (fun A' : Gamma N n ⊤ ↦ dInfty B A'.toAffineSubspace) '' Set.univ :=
    ⟨A, Set.mem_univ A, rfl⟩
  exact (csInf_le ⟨0, by rintro _ ⟨A', _, rfl⟩; exact dInfty_nonneg B A'.toAffineSubspace⟩
    hmem).trans hd_le

/-- **Lemma 1(5) (`lem:widthBasics`)**: Convex-hull invariance of Kolmogorov `n`-widths:
`d^{(∞)}_n(CH(P), ℝ^N) = d^{(∞)}_n(P, ℝ^N)`. -/
theorem widthBasics_part5 {N n : ℕ} (P : Finset (EuclideanSpace ℝ (Fin N))) (hn : n ≤ N) :
    dInftyWidth n (convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin N)))) ⊤ =
      dInftyWidth n (P : Set (EuclideanSpace ℝ (Fin N))) ⊤ := by
  let Pset : Set (EuclideanSpace ℝ (Fin N)) := (P : Set (EuclideanSpace ℝ (Fin N)))
  have hle1 : dInftyWidth n Pset ⊤ ≤ dInftyWidth n (convexHull ℝ Pset) ⊤ :=
    widthBasics_part4 (subset_convexHull ℝ Pset)
      (P.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isBounded hn
  have hle2 : dInftyWidth n (convexHull ℝ Pset) ⊤ ≤ dInftyWidth n Pset ⊤ := by
    rw [dInftyWidth_def, dInftyWidth_def]
    let topSub : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := ⊤
    have hne : ((fun A : Gamma N n topSub ↦ dInfty Pset A.toAffineSubspace) ''
        Set.univ).Nonempty := by
      obtain ⟨A₀⟩ := exists_gamma topSub (by simpa [topSub] using hn)
      exact ⟨_, ⟨A₀, Set.mem_univ A₀, rfl⟩⟩
    refine le_csInf hne ?_
    rintro _ ⟨A, _, rfl⟩
    let r := dInfty Pset A.toAffineSubspace
    have hr_nonneg : 0 ≤ r := dInfty_nonneg _ _
    have hbdd := bddAbove_residual_of_isBounded P.finite_toSet.isBounded A.toAffineSubspace
    have hconv : Convex ℝ
        { x : EuclideanSpace ℝ (Fin N) | ‖x - affineProj A.toAffineSubspace x‖ ≤ r } := by
      intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      have haff : (a • x + b • y) - affineProj A.toAffineSubspace (a • x + b • y) =
          a • (x - affineProj A.toAffineSubspace x) +
            b • (y - affineProj A.toAffineSubspace y) := by
        rw [affineProj_def, affineParallelSubspace_def, map_add, map_smul, map_smul,
          smul_sub, smul_sub]
        have hsum_a : a • affineOffset A.toAffineSubspace + b • affineOffset A.toAffineSubspace =
            affineOffset A.toAffineSubspace := by
          rw [← add_smul, hab, one_smul]
        calc
          a • x + b • y - ((a • A.toAffineSubspace.direction.starProjection x +
              b • A.toAffineSubspace.direction.starProjection y) + affineOffset A.toAffineSubspace)
            = a • x + b • y - ((a • A.toAffineSubspace.direction.starProjection x +
                b • A.toAffineSubspace.direction.starProjection y) +
                (a • affineOffset A.toAffineSubspace + b • affineOffset A.toAffineSubspace)) := by
              rw [hsum_a]
          _ = a • x - a • (A.toAffineSubspace.direction.starProjection x +
                affineOffset A.toAffineSubspace) +
              (b • y - b • (A.toAffineSubspace.direction.starProjection y +
                affineOffset A.toAffineSubspace)) := by
              rw [smul_add, smul_add]; abel
      rw [haff]
      calc
        ‖a • (x - affineProj A.toAffineSubspace x) +
            b • (y - affineProj A.toAffineSubspace y)‖
          ≤ ‖a • (x - affineProj A.toAffineSubspace x)‖ +
              ‖b • (y - affineProj A.toAffineSubspace y)‖ := norm_add_le _ _
        _ = a * ‖x - affineProj A.toAffineSubspace x‖ +
              b * ‖y - affineProj A.toAffineSubspace y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * r + b * r :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
        _ = r := by rw [← add_mul, hab, one_mul]
    have hsub : convexHull ℝ Pset ⊆
        { x : EuclideanSpace ℝ (Fin N) | ‖x - affineProj A.toAffineSubspace x‖ ≤ r } :=
      convexHull_min (fun x hx ↦ le_dInfty_of_bddAbove hbdd hx) hconv
    have hd_le : dInfty (convexHull ℝ Pset) A.toAffineSubspace ≤ r :=
      dInfty_le_of_forall hr_nonneg fun x hx ↦ hsub hx
    have hcs : sInf ((fun B : Gamma N n topSub ↦ dInfty (convexHull ℝ Pset) B.toAffineSubspace) ''
        Set.univ) ≤ dInfty (convexHull ℝ Pset) A.toAffineSubspace :=
      csInf_le ⟨0, by rintro _ ⟨B, _, rfl⟩; exact dInfty_nonneg _ B.toAffineSubspace⟩
        ⟨A, Set.mem_univ A, rfl⟩
    exact hcs.trans hd_le
  exact le_antisymm hle2 hle1

private lemma inner_toEuclideanLin_isHermitian_eq_sum {N : ℕ}
    {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q.IsHermitian)
    (x : EuclideanSpace ℝ (Fin N)) :
    ⟪x, Q.toEuclideanLin x⟫_ℝ =
      ∑ i : Fin N,
        Matrix.IsHermitian.eigenvalues hQ i *
          ⟪Matrix.IsHermitian.eigenvectorBasis hQ i, x⟫_ℝ ^ 2 := by
  let b := Matrix.IsHermitian.eigenvectorBasis hQ
  let ev := Matrix.IsHermitian.eigenvalues hQ
  have hx : x = ∑ i, ⟪b i, x⟫_ℝ • b i := by
    simpa [OrthonormalBasis.repr_apply_apply] using (b.sum_repr x).symm
  have hQx : Q.toEuclideanLin x = ∑ j, (ev j * ⟪b j, x⟫_ℝ) • b j := by
    calc
      Q.toEuclideanLin x = Q.toEuclideanLin (∑ j, ⟪b j, x⟫_ℝ • b j) := by rw [← hx]
      _ = ∑ j, ⟪b j, x⟫_ℝ • Q.toEuclideanLin (b j) := by
        rw [map_sum]; simp_rw [map_smul]
      _ = ∑ j, (ev j * ⟪b j, x⟫_ℝ) • b j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [ev, b, Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis,
          RCLike.ofReal_real_eq_id, id_eq, smul_smul, mul_comm]
  have h1 : ⟪x, Q.toEuclideanLin x⟫_ℝ =
      ⟪∑ i, ⟪b i, x⟫_ℝ • b i, Q.toEuclideanLin x⟫_ℝ :=
    congrArg (fun u ↦ ⟪u, Q.toEuclideanLin x⟫_ℝ) hx
  calc
    ⟪x, Q.toEuclideanLin x⟫_ℝ
      = ⟪∑ i, ⟪b i, x⟫_ℝ • b i, ∑ j, (ev j * ⟪b j, x⟫_ℝ) • b j⟫_ℝ := by
        rw [h1, hQx]
    _ = ∑ i, ∑ j, ⟪b i, x⟫_ℝ * (ev j * ⟪b j, x⟫_ℝ) * ⟪b i, b j⟫_ℝ := by
        simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i, ev i * ⟪b i, x⟫_ℝ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [orthonormal_iff_ite.mp b.orthonormal, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        ring

/-- **Lemma 1(6) (`lem:widthBasics`, explicit eigenvector subspace)**: for symmetric
positive-definite `Q ∈ ℝ^{N × N}` and `1 ≤ n ≤ N`, the `n`-dimensional subspace `W` spanned by
the eigenvectors of `Q` corresponding to its `n` smallest eigenvalues/singular values satisfies
`d^{(∞)}(E, W) = d^{(∞)}_n(E, ℝ^N) = √(1 / σ_{N - n}(Q))` (0-indexed `N - n - 1` when `n < N`,
and `0` when `n = N`). -/
theorem widthBasics_part6_eigenvectorSpan {N n : ℕ}
    {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q.PosDef) (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    let hHerm := hQ.isHermitian
    let perm := Tuple.sort (fun i : Fin N ↦ -Matrix.IsHermitian.eigenvalues hHerm i)
    let W := Submodule.span ℝ
      (Set.range fun k : Fin n ↦
        Matrix.IsHermitian.eigenvectorBasis hHerm (perm ⟨N - n + k.1, by omega⟩))
    Module.finrank ℝ W = n ∧
      dInfty (psdEllipsoid Q) W.toAffineSubspace =
        (if h : n < N then Real.sqrt (1 / Q.singularValue (N - n - 1)) else 0) ∧
      dInftyWidth n (psdEllipsoid Q) ⊤ =
        (if h : n < N then Real.sqrt (1 / Q.singularValue (N - n - 1)) else 0) := by
  intro hHerm perm W
  let b : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)) :=
    (Matrix.IsHermitian.eigenvectorBasis hHerm).reindex perm.symm
  have hb_apply : ∀ i : Fin N, b i = Matrix.IsHermitian.eigenvectorBasis hHerm (perm i) := by
    intro i; simp [b]
  let ev : Fin N → ℝ := fun i ↦ Matrix.IsHermitian.eigenvalues hHerm (perm i)
  let v : Fin n → EuclideanSpace ℝ (Fin N) := fun k ↦ b ⟨N - n + k.1, by omega⟩
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    dsimp [v]
    rw [orthonormal_iff_ite.mp b.orthonormal]
    simp only [Fin.ext_iff]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; omega
    · exfalso; omega
    · rfl
  have hW_dim : Module.finrank ℝ W = n := by
    have hW_eq : W = Submodule.span ℝ (Set.range v) := by
      simp only [W, v, hb_apply]
    rw [hW_eq]
    simpa using finrank_span_eq_card hv_ortho.linearIndependent
  let W_gamma : Gamma N n ⊤ := Gamma.ofSubmodule W le_top hW_dim
  have hev_pos : ∀ i : Fin N, 0 < ev i := fun i ↦
    (Matrix.IsHermitian.posDef_iff_eigenvalues_pos hHerm).mp hQ (perm i)
  have hev_anti : Antitone ev := by
    intro i j hij
    have hsort := Tuple.monotone_sort
      (fun k : Fin N ↦ -Matrix.IsHermitian.eigenvalues hHerm k) hij
    dsimp [perm, ev] at hsort ⊢
    linarith
  have hquad_eq : ∀ x : EuclideanSpace ℝ (Fin N),
      ⟪x, Q.toEuclideanLin x⟫_ℝ = ∑ i : Fin N, ev i * ⟪b i, x⟫_ℝ ^ 2 := by
    intro x
    rw [inner_toEuclideanLin_isHermitian_eq_sum hHerm x]
    exact (Equiv.sum_comp perm (fun i ↦
      Matrix.IsHermitian.eigenvalues hHerm i *
        ⟪Matrix.IsHermitian.eigenvectorBasis hHerm i, x⟫_ℝ ^ 2)).symm.trans
      (Finset.sum_congr rfl fun i _ ↦ by simp [ev, hb_apply])
  have hbddE : Bornology.IsBounded (psdEllipsoid Q) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin N))]
    have hNpos : 0 < N := by omega
    let μ : ℝ := ev ⟨N - 1, Nat.sub_lt hNpos zero_lt_one⟩
    have hμ_pos : 0 < μ := hev_pos ⟨N - 1, Nat.sub_lt hNpos zero_lt_one⟩
    refine ⟨Real.sqrt (1 / μ), fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [mem_psdEllipsoid_iff, hquad_eq] at hx
    have hsum_ge : μ * ‖x‖ ^ 2 ≤ ∑ i : Fin N, ev i * ⟪b i, x⟫_ℝ ^ 2 := by
      have hparseval : ∑ i : Fin N, ⟪b i, x⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs] using b.sum_sq_norm_inner_right x
      calc
        μ * ‖x‖ ^ 2 = μ * ∑ i : Fin N, ⟪b i, x⟫_ℝ ^ 2 := by rw [hparseval]
        _ = ∑ i : Fin N, μ * ⟪b i, x⟫_ℝ ^ 2 := Finset.mul_sum _ _ _
        _ ≤ ∑ i : Fin N, ev i * ⟪b i, x⟫_ℝ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hle : i ≤ ⟨N - 1, Nat.sub_lt hNpos zero_lt_one⟩ := by
            rw [Fin.le_def]; dsimp only; omega
          exact mul_le_mul_of_nonneg_right (hev_anti hle) (sq_nonneg _)
    have hnorm_sq : ‖x‖ ^ 2 ≤ 1 / μ := by
      rw [le_div_iff₀ hμ_pos, mul_comm]
      linarith
    calc
      ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (1 / μ) := Real.sqrt_le_sqrt hnorm_sq
  have hres_sq : ∀ x : EuclideanSpace ℝ (Fin N),
      ‖x - W.starProjection x‖ ^ 2 =
        ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < N - n), ⟪b i, x⟫_ℝ ^ 2 := by
    intro x
    have hx : x = ∑ i : Fin N, ⟪b i, x⟫_ℝ • b i := by
      simpa [OrthonormalBasis.repr_apply_apply] using (b.sum_repr x).symm
    have hW_eq : W = Submodule.span ℝ (Set.range v) := by
      simp only [W, v, hb_apply]
    have hWx : W.starProjection x = ∑ k : Fin n, ⟪v k, x⟫_ℝ • v k := by
      rw [hW_eq]
      exact starProjection_span_orthonormal hv_ortho x
    let e : Fin n ↪ Fin N := ⟨fun k ↦ ⟨N - n + k.1, by omega⟩, fun i j h ↦ by
      simp only [Fin.ext_iff] at h ⊢; omega⟩
    have hWx_map : W.starProjection x =
        ∑ i ∈ Finset.univ.map e, ⟪b i, x⟫_ℝ • b i := by
      rw [hWx, Finset.sum_map]
      rfl
    have hsplit : (∑ i : Fin N, ⟪b i, x⟫_ℝ • b i) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < N - n), ⟪b i, x⟫_ℝ • b i) +
        (∑ i ∈ Finset.univ.map e, ⟪b i, x⟫_ℝ • b i) := by
      have hdisj : Disjoint (Finset.univ.filter (fun i : Fin N ↦ i.1 < N - n))
          (Finset.univ.map e) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map] at hi1 hi2
        rcases hi2 with ⟨k, _, rfl⟩
        change N - n + k.1 < N - n at hi1
        omega
      have hunion : Finset.univ.filter (fun i : Fin N ↦ i.1 < N - n) ∪ Finset.univ.map e =
          Finset.univ := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_map, iff_true]
        by_cases hi : i.1 < N - n
        · left; exact hi
        · right
          refine ⟨⟨i.1 - (N - n), by omega⟩, ?_⟩
          ext
          change N - n + (i.1 - (N - n)) = i.1
          omega
      rw [← Finset.sum_union hdisj, hunion]
    have hdiff : x - W.starProjection x =
        ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < N - n), ⟪b i, x⟫_ℝ • b i := by
      have h1 : x - W.starProjection x =
          (∑ i : Fin N, ⟪b i, x⟫_ℝ • b i) - ∑ i ∈ Finset.univ.map e, ⟪b i, x⟫_ℝ • b i := by
        rw [hWx_map]
        exact congrArg (fun u ↦ u - ∑ i ∈ Finset.univ.map e, ⟪b i, x⟫_ℝ • b i) hx
      rw [h1, hsplit]
      exact add_sub_cancel_right _ _
    rw [hdiff, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [inner_sum]
    simp_rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      orthonormal_iff_ite.mp b.orthonormal]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_filter, Finset.mem_univ, true_and, hi, ite_true]
    ring
  by_cases hnlt : n < N
  · simp only [hnlt, ↓reduceDIte]
    let m : ℕ := N - n - 1
    have hmN : m < N := by omega
    let σ : ℝ := ev ⟨m, hmN⟩
    have hσ_eq : Q.singularValue m = σ := by
      have hadj : LinearMap.adjoint Q.toEuclideanLin = Q.toEuclideanLin := by
        apply LinearMap.ext_iff.mpr fun x ↦ ?_
        apply ext_inner_right ℝ fun y ↦ ?_
        rw [LinearMap.adjoint_inner_left]
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        calc
          (Q *ᵥ y.ofLp) ⬝ᵥ x.ofLp
            = x.ofLp ⬝ᵥ (Q *ᵥ y.ofLp) := dotProduct_comm _ _
          _ = (x.ofLp ᵥ* Q) ⬝ᵥ y.ofLp := Matrix.dotProduct_mulVec x.ofLp Q y.ofLp
          _ = (Qᵀ *ᵥ x.ofLp) ⬝ᵥ y.ofLp := by rw [Matrix.mulVec_transpose]
          _ = (Q *ᵥ x.ofLp) ⬝ᵥ y.ofLp := by rw [(Matrix.isHermitian_iff_isSymm.mp hHerm).eq]
          _ = y.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) := dotProduct_comm _ _
      have heig_sq : ∀ i : Fin N,
          (LinearMap.adjoint Q.toEuclideanLin ∘ₗ Q.toEuclideanLin) (b i) = (ev i ^ 2) • b i := by
        intro i
        rw [LinearMap.comp_apply, hadj, hb_apply,
          Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis hHerm (perm i),
          map_smul, Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis hHerm (perm i),
          smul_smul]
        simp only [ev, RCLike.ofReal_real_eq_id, id_eq, sq]
      have hsq_eq := LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
        Q.toEuclideanLin b
        (fun i j hij ↦ by
          have h1 : ev j ≤ ev i := hev_anti hij
          have h2 : 0 < ev j := hev_pos j
          change ev j ^ 2 ≤ ev i ^ 2
          nlinarith)
        heig_sq ⟨m, hmN⟩
      rw [Matrix.singularValue_def]
      have hs_nn : 0 ≤ Q.toEuclideanLin.singularValues m :=
        LinearMap.singularValues_nonneg _ _
      have hev_nn : 0 ≤ ev ⟨m, hmN⟩ := (hev_pos ⟨m, hmN⟩).le
      change Q.toEuclideanLin.singularValues m ^ 2 = ev ⟨m, hmN⟩ ^ 2 at hsq_eq
      change Q.toEuclideanLin.singularValues m = ev ⟨m, hmN⟩
      nlinarith
    have hσ_pos : 0 < σ := hev_pos ⟨m, hmN⟩
    have hupper : dInfty (psdEllipsoid Q) W.toAffineSubspace ≤
        Real.sqrt (1 / Q.singularValue m) := by
      rw [hσ_eq]
      refine dInfty_le_of_forall (Real.sqrt_nonneg _) fun x hx ↦ ?_
      rw [affineProj_toAffineSubspace]
      rw [mem_psdEllipsoid_iff, hquad_eq] at hx
      have hsum_le : σ * ‖x - W.starProjection x‖ ^ 2 ≤ 1 := by
        rw [hres_sq, Finset.mul_sum]
        calc
          ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < N - n), σ * ⟪b i, x⟫_ℝ ^ 2
            ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < N - n), ev i * ⟪b i, x⟫_ℝ ^ 2 := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              have hle_idx : i ≤ (⟨m, hmN⟩ : Fin N) := Fin.le_def.mpr (by change i.1 ≤ m; omega)
              exact mul_le_mul_of_nonneg_right (hev_anti hle_idx) (sq_nonneg _)
          _ ≤ ∑ i : Fin N, ev i * ⟪b i, x⟫_ℝ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun i _ _ ↦ mul_nonneg (hev_pos i).le (sq_nonneg _))
          _ ≤ 1 := hx
      have hnorm_sq : ‖x - W.starProjection x‖ ^ 2 ≤ 1 / σ := by
        rw [le_div_iff₀ hσ_pos, mul_comm]
        exact hsum_le
      calc
        ‖x - W.starProjection x‖ = Real.sqrt (‖x - W.starProjection x‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (1 / σ) := Real.sqrt_le_sqrt hnorm_sq
    have hlower : Real.sqrt (1 / Q.singularValue m) ≤ dInftyWidth n (psdEllipsoid Q) ⊤ := by
      rw [hσ_eq, dInftyWidth_def]
      let topSub : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := ⊤
      have hne : ((fun A : Gamma N n topSub ↦ dInfty (psdEllipsoid Q) A.toAffineSubspace) ''
          Set.univ).Nonempty := ⟨_, ⟨W_gamma, Set.mem_univ W_gamma, rfl⟩⟩
      refine le_csInf hne ?_
      rintro _ ⟨A, _, rfl⟩
      let U : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := A.toAffineSubspace.direction
      let V_bot : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
        Submodule.span ℝ (Set.range fun k : Fin (n + 1) ↦ b ⟨m + k.1, by omega⟩)
      have hV_ortho : Orthonormal ℝ (fun k : Fin (n + 1) ↦ b ⟨m + k.1, by omega⟩) := by
        rw [orthonormal_iff_ite]
        intro i j
        rw [orthonormal_iff_ite.mp b.orthonormal]
        simp only [Fin.ext_iff]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; omega
        · exfalso; omega
        · rfl
      have hV_dim : Module.finrank ℝ V_bot = n + 1 := by
        simpa [V_bot] using finrank_span_eq_card hV_ortho.linearIndependent
      have hU_orth_dim : Module.finrank ℝ Uᗮ = N - n := by
        have hsum := Submodule.finrank_add_finrank_orthogonal U
        rw [finrank_euclideanSpace_fin, A.finrank_eq] at hsum
        omega
      have hinter_pos : 0 < Module.finrank ℝ (V_bot ⊓ Uᗮ : Submodule ℝ _) := by
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq V_bot Uᗮ
        have hleN : Module.finrank ℝ (V_bot ⊔ Uᗮ : Submodule ℝ _) ≤ N := by
          simpa using Submodule.finrank_le (V_bot ⊔ Uᗮ : Submodule ℝ _)
        omega
      have hne_bot : V_bot ⊓ Uᗮ ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at hinter_pos
        omega
      obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      let u : EuclideanSpace ℝ (Fin N) := ‖w‖⁻¹ • w
      have hu_norm : ‖u‖ = 1 := by
        dsimp [u]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
      have hu_V : u ∈ V_bot := V_bot.smul_mem _ hw_mem.1
      have hu_Uorth : u ∈ Uᗮ := Uᗮ.smul_mem _ hw_mem.2
      have hu_coord_zero : ∀ i : Fin N, i.1 < m → ⟪b i, u⟫_ℝ = 0 := by
        intro i hi
        have horth_V : b i ∈ V_botᗮ := by
          rw [Submodule.mem_orthogonal]
          intro y hy
          induction hy using Submodule.span_induction with
          | mem z hz =>
            rcases hz with ⟨k, rfl⟩
            rw [orthonormal_iff_ite.mp b.orthonormal]
            have hne : (⟨m + k.1, by omega⟩ : Fin N) ≠ i := by
              intro h; simp only [Fin.ext_iff] at h; omega
            simp [hne]
          | zero => simp
          | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
          | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
        rw [real_inner_comm, Submodule.mem_orthogonal] at *
        exact horth_V u hu_V
      have hu_quad : ⟪u, Q.toEuclideanLin u⟫_ℝ ≤ σ := by
        rw [hquad_eq]
        have hparseval_u : ∑ i : Fin N, ⟪b i, u⟫_ℝ ^ 2 = ‖u‖ ^ 2 := by
          simpa [Real.norm_eq_abs, sq_abs] using b.sum_sq_norm_inner_right u
        calc
          ∑ i : Fin N, ev i * ⟪b i, u⟫_ℝ ^ 2
            ≤ ∑ i : Fin N, σ * ⟪b i, u⟫_ℝ ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              by_cases hi : i.1 < m
              · simp [hu_coord_zero i hi]
              · have hle_idx : (⟨m, hmN⟩ : Fin N) ≤ i := Fin.le_def.mpr (by change m ≤ i.1; omega)
                exact mul_le_mul_of_nonneg_right (hev_anti hle_idx) (sq_nonneg _)
          _ = σ * ∑ i : Fin N, ⟪b i, u⟫_ℝ ^ 2 := by rw [← Finset.mul_sum]
          _ = σ * ‖u‖ ^ 2 := by rw [hparseval_u]
          _ = σ := by rw [hu_norm, one_pow, mul_one]
      let c : ℝ := Real.sqrt (1 / σ)
      have hc_nonneg : 0 ≤ c := Real.sqrt_nonneg _
      have hc_sq : c ^ 2 = 1 / σ := Real.sq_sqrt (by positivity)
      let z : EuclideanSpace ℝ (Fin N) := c • u
      have hz_ell : z ∈ psdEllipsoid Q := by
        rw [mem_psdEllipsoid_iff]
        dsimp [z]
        rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real, ← mul_assoc, ← sq,
          hc_sq]
        calc
          1 / σ * ⟪u, Q.toEuclideanLin u⟫_ℝ ≤ 1 / σ * σ :=
            mul_le_mul_of_nonneg_left hu_quad (by positivity)
          _ = 1 := one_div_mul_cancel hσ_pos.ne'
      have hnegz_ell : -z ∈ psdEllipsoid Q := by
        rw [mem_psdEllipsoid_iff, map_neg, inner_neg_left, inner_neg_right, neg_neg]
        exact hz_ell
      have hz_proj : U.starProjection z = 0 :=
        (Submodule.starProjection_apply_eq_zero_iff U).mpr (Uᗮ.smul_mem c hu_Uorth)
      have hz_norm : ‖z‖ = c := by
        dsimp [z]
        rw [norm_smul, Real.norm_of_nonneg hc_nonneg, hu_norm, mul_one]
      have hid := norm_sub_starProjection_sq_add_norm_affineOffset_sq A.toAffineSubspace z
      change ‖z - U.starProjection z‖ ^ 2 + ‖affineOffset A.toAffineSubspace‖ ^ 2 =
        (‖z - affineProj A.toAffineSubspace z‖ ^ 2 +
          ‖(-z) - affineProj A.toAffineSubspace (-z)‖ ^ 2) / 2 at hid
      rw [hz_proj, sub_zero, hz_norm] at hid
      have hbddA : BddAbove ((fun x ↦ ‖x - affineProj A.toAffineSubspace x‖) '' psdEllipsoid Q) :=
        bddAbove_residual_of_isBounded hbddE A.toAffineSubspace
      have hd1 : ‖z - affineProj A.toAffineSubspace z‖ ≤
          dInfty (psdEllipsoid Q) A.toAffineSubspace :=
        le_dInfty_of_bddAbove hbddA hz_ell
      have hd2 : ‖(-z) - affineProj A.toAffineSubspace (-z)‖ ≤
          dInfty (psdEllipsoid Q) A.toAffineSubspace :=
        le_dInfty_of_bddAbove hbddA hnegz_ell
      have hcsq : c ^ 2 ≤ dInfty (psdEllipsoid Q) A.toAffineSubspace ^ 2 := by
        have h1 : ‖z - affineProj A.toAffineSubspace z‖ ^ 2 ≤
            dInfty (psdEllipsoid Q) A.toAffineSubspace ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hd1 2
        have h2 : ‖(-z) - affineProj A.toAffineSubspace (-z)‖ ^ 2 ≤
            dInfty (psdEllipsoid Q) A.toAffineSubspace ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hd2 2
        have hoff : 0 ≤ ‖affineOffset A.toAffineSubspace‖ ^ 2 := sq_nonneg _
        linarith
      exact (abs_le_of_sq_le_sq' (by linarith [sq_nonneg c])
        (dInfty_nonneg _ _)).2
    refine ⟨hW_dim, ?_, ?_⟩
    · exact le_antisymm hupper (hlower.trans (dInftyWidth_le_dInfty W_gamma))
    · exact le_antisymm ((dInftyWidth_le_dInfty W_gamma).trans hupper) hlower
  · simp only [hnlt, ↓reduceDIte]
    have hNeq : N - n = 0 := by omega
    have hd_zero : dInfty (psdEllipsoid Q) W.toAffineSubspace = 0 := by
      refine le_antisymm ?_ (dInfty_nonneg _ _)
      refine dInfty_le_of_forall le_rfl fun x _ ↦ ?_
      rw [affineProj_toAffineSubspace]
      have hsq := hres_sq x
      rw [hNeq] at hsq
      simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, sq_eq_zero_iff,
        norm_eq_zero] at hsq
      rw [hsq, norm_zero]
    have hw_zero : dInftyWidth n (psdEllipsoid Q) ⊤ = 0 := by
      refine le_antisymm ?_ ?_
      · rw [← hd_zero]; exact dInftyWidth_le_dInfty W_gamma
      · rw [dInftyWidth_def]
        exact Real.sInf_nonneg
          (by rintro _ ⟨B, _, rfl⟩; exact dInfty_nonneg _ B.toAffineSubspace)
    exact ⟨hW_dim, hd_zero, hw_zero⟩

/-- **Lemma 1(6) (`lem:widthBasics`)**: For a symmetric positive-definite matrix `Q ∈ ℝ^{N × N}`
and `1 ≤ n ≤ N`, the Kolmogorov `n`-width of `E = { x | xᵀ Q x ≤ 1 }` is
`√(1 / σ_{N - n}(Q))` (0-indexed `N - n - 1` when `n < N`, and `0` when `n = N`), and is
attained by an `n`-dimensional linear subspace `W`. -/
theorem widthBasics_part6 {N n : ℕ}
    {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q.PosDef) (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    dInftyWidth n (psdEllipsoid Q) ⊤ =
      (if _h : n < N then Real.sqrt (1 / Q.singularValue (N - n - 1)) else 0) ∧
    ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
      Module.finrank ℝ W = n ∧
      dInfty (psdEllipsoid Q) W.toAffineSubspace = dInftyWidth n (psdEllipsoid Q) ⊤ := by
  obtain ⟨hdim, hdW, hwidth⟩ := widthBasics_part6_eigenvectorSpan hQ hn1 hnN
  exact ⟨hwidth, _, hdim, hdW.trans hwidth.symm⟩

end Papers.arxiv_1312_1413
