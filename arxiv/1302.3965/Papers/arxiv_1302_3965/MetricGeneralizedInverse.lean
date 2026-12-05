module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianbing Cao and Yifeng Xue,
   "Perturbation analysis of bounded homogeneous generalized inverses on Banach spaces",
   arXiv:1302.3965 (v1, 2013-02-16), https://arxiv.org/abs/1302.3965.
   Original paper copyright (c) 2013 Jianbing Cao and Yifeng Xue, licensed under
   Creative Commons Attribution 3.0 Unported (CC BY 3.0,
   https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or licensor is implied.
   See README.md. -/

public import PaperLib.Analysis.Normed.HomogeneousOperator.Projector
public import PaperLib.Analysis.Normed.HomogeneousOperator.ReducedModulus
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_1302_3965.HomogeneousPerturbation

import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Moore--Penrose Metric Generalized Inverses and Perturbation Analysis

This module formalizes existence, uniqueness, explicit projection representations, and perturbation
bounds for bounded homogeneous generalized inverses and the Moore--Penrose metric generalized
inverse `T^M` of a continuous linear operator between Banach spaces over `ℝ` or `ℂ` (`[RCLike 𝕜]`),
following Jianbing Cao and Yifeng Xue (`arXiv:1302.3965v1`).

## Main declarations

- Existence & characterization: `inv_opNorm_le_reducedMinModulus_of_isHomogeneousGenInv`,
  `isClosed_range_of_isHomogeneousGenInv`, `exists_isHomogeneousGenInv_of_projectors`,
  `exists_isHomogeneousGenInv_iff`.
- Moore--Penrose metric generalized inverse `T^M`: `IsMoorePenroseMetricInv`
  (`isMoorePenroseMetricInv_def`, `isMoorePenroseMetricInv_iff`),
  `existsUnique_isMoorePenroseMetricInv`, `moorePenroseMetricInv` (`moorePenroseMetricInv_spec`,
  `isHomogeneousGenInv_moorePenroseMetricInv`, `comp_moorePenroseMetricInv`,
  `moorePenroseMetricInv_comp`, `eq_moorePenroseMetricInv_of_isMoorePenroseMetricInv`,
  `moorePenroseMetricInv_zero`, `moorePenroseMetricInv_ne_zero_of_ne_zero`,
  `moorePenroseMetricInv_eq_comp_of_isHomogeneousGenInv`).
- Stable perturbation: `isClosed_range_add_of_stable_moorePenrose`,
  `isChebyshev_range_add_of_stable_moorePenrose`, `moorePenroseMetricInv_add_eq`,
  `opNorm_moorePenroseMetricInv_add_le`.
- Subspace-preserving perturbation: `range_add_eq_of_sub_moorePenrose`,
  `ker_add_eq_of_sub_moorePenrose`, `isChebyshev_ker_add_of_sub_moorePenrose`,
  `isChebyshev_range_add_of_sub_moorePenrose`,
  `moorePenroseMetricInv_add_eq_perturbedHomogeneousInv`,
  `opNorm_moorePenroseMetricInv_add_sub_le`, `opNorm_moorePenroseMetricInv_add_sub_div_le`.
- Infinite-dimensional Hilbert witness: `infiniteDim_lpTwo_moorePenrose_perturbation_witness`.

## Source correspondence (`arXiv:1302.3965v1`, in `Papers.arxiv_1302_3965`)

- `\label{prop11.7}` (lines 191–237): `inv_opNorm_le_reducedMinModulus_of_isHomogeneousGenInv`,
  `isClosed_range_of_isHomogeneousGenInv`, `exists_isHomogeneousGenInv_of_projectors`,
  `exists_isHomogeneousGenInv_iff`.
- `\label{cor2a}` (lines 245–254): `IsMoorePenroseMetricInv`,
  `existsUnique_isMoorePenroseMetricInv`, `moorePenroseMetricInv` and its API.
- `\label{cor2b}` (lines 256–268): `moorePenroseMetricInv_eq_comp_of_isHomogeneousGenInv`.
- Unlabeled proposition (lines 457–482): `isClosed_range_add_of_stable_moorePenrose`,
  `isChebyshev_range_add_of_stable_moorePenrose`, `moorePenroseMetricInv_add_eq`,
  `opNorm_moorePenroseMetricInv_add_le`.
- Unlabeled corollary (lines 646–671): `range_add_eq_of_sub_moorePenrose`,
  `ker_add_eq_of_sub_moorePenrose`, `isChebyshev_ker_add_of_sub_moorePenrose`,
  `isChebyshev_range_add_of_sub_moorePenrose`,
  `moorePenroseMetricInv_add_eq_perturbedHomogeneousInv`,
  `opNorm_moorePenroseMetricInv_add_sub_le`, `opNorm_moorePenroseMetricInv_add_sub_div_le`.
-/

@[expose] public section

namespace Papers.arxiv_1302_3965

open ContinuousLinearMap
open BoundedHomogeneousMap (ofContinuousLinearMap)

/-! ### Existence and characterization of bounded homogeneous generalized inverses -/

section Existence

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- If `Th` is a bounded homogeneous generalized inverse of a nonzero operator `T : X →L[𝕜] Y`,
then `0 < ‖Th‖` and `(‖Th‖)⁻¹ ≤ T.reducedMinModulus`. -/
theorem inv_opNorm_le_reducedMinModulus_of_isHomogeneousGenInv
    {T : X →L[𝕜] Y} {Th : BoundedHomogeneousMap 𝕜 Y X}
    (hT : T ≠ 0) (hTh : IsHomogeneousGenInv T Th) :
    0 < ‖Th‖ ∧ (‖Th‖)⁻¹ ≤ T.reducedMinModulus := by
  have hTh_pos : 0 < ‖Th‖ :=
    lt_of_le_of_ne (BoundedHomogeneousMap.opNorm_nonneg Th)
      (Ne.symm (mt BoundedHomogeneousMap.opNorm_zero_iff.mp (hTh.ne_zero_of_ne_zero hT)))
  refine ⟨hTh_pos, le_reducedMinModulus_of_forall_mul_infDist_le hT fun x ↦ ?_⟩
  have hx_ker : x - Th (T x) ∈ (T.ker : Set X) := by
    rw [SetLike.mem_coe, LinearMap.mem_ker, coe_coe, map_sub, hTh.apply_inner x, sub_self]
  refine (inv_mul_le_iff₀ hTh_pos).mpr ?_
  calc Metric.infDist x (T.ker : Set X)
      ≤ dist x (x - Th (T x)) := Metric.infDist_le_dist_of_mem hx_ker
    _ = ‖Th (T x)‖ := by rw [dist_eq_norm, sub_sub_cancel]
    _ ≤ ‖Th‖ * ‖T x‖ := Th.le_opNorm (T x)

private lemma isQuasiLinearProjector_id_sub_comp
    {T : X →L[𝕜] Y} {Th : BoundedHomogeneousMap 𝕜 Y X} (hTh : IsHomogeneousGenInv T Th) :
    (BoundedHomogeneousMap.id 𝕜 X - Th.comp (ofContinuousLinearMap T)).IsQuasiLinearProjector := by
  rw [BoundedHomogeneousMap.isQuasiLinearProjector_iff, BoundedHomogeneousMap.isProjector_iff]
  refine ⟨fun x ↦ ?_, fun x z hz ↦ ?_⟩
  · simp only [BoundedHomogeneousMap.sub_apply, BoundedHomogeneousMap.id_apply,
      BoundedHomogeneousMap.comp_apply, BoundedHomogeneousMap.ofContinuousLinearMap_apply]
    rw [show T (x - Th (T x)) = 0 by rw [map_sub, hTh.apply_inner x, sub_self], Th.map_zero,
      sub_zero]
  · rw [← hTh.ker_eq_range_id_sub, SetLike.mem_coe, LinearMap.mem_ker, coe_coe] at hz
    simp only [BoundedHomogeneousMap.sub_apply, BoundedHomogeneousMap.id_apply,
      BoundedHomogeneousMap.comp_apply, BoundedHomogeneousMap.ofContinuousLinearMap_apply]
    rw [map_add, hz, add_zero, Th.map_zero, sub_zero]; abel

private lemma isProjector_comp_of_isHomogeneousGenInv
    {T : X →L[𝕜] Y} {Th : BoundedHomogeneousMap 𝕜 Y X} (hTh : IsHomogeneousGenInv T Th) :
    ((ofContinuousLinearMap T).comp Th).IsProjector := by
  rw [BoundedHomogeneousMap.isProjector_iff]
  intro y; simp [hTh.apply_outer y]

section Banach

variable [CompleteSpace X] [CompleteSpace Y]

/-- Every operator between Banach spaces admitting a bounded homogeneous generalized inverse has
closed range. -/
theorem isClosed_range_of_isHomogeneousGenInv
    {T : X →L[𝕜] Y} {Th : BoundedHomogeneousMap 𝕜 Y X} (hTh : IsHomogeneousGenInv T Th) :
    IsClosed (T.range : Set Y) := by
  rcases eq_or_ne T 0 with rfl | hT
  · rw [show ((0 : X →L[𝕜] Y).range : Set Y) = {0} from by ext y; simp]
    exact isClosed_singleton
  · obtain ⟨hpos, hle⟩ := inv_opNorm_le_reducedMinModulus_of_isHomogeneousGenInv hT hTh
    exact (isClosed_range_iff_reducedMinModulus_pos hT).mpr ((inv_pos.mpr hpos).trans_le hle)

/-- Constructive existence of a bounded homogeneous generalized inverse satisfying all four
projector equations from closedness of `T.range`, a bounded quasi-linear projector `P` onto
`T.ker`, and a bounded homogeneous projector `Q` onto `T.range`. -/
theorem exists_isHomogeneousGenInv_of_projectors
    {T : X →L[𝕜] Y} {P : BoundedHomogeneousMap 𝕜 X X} {Q : BoundedHomogeneousMap 𝕜 Y Y}
    (hclosed : IsClosed (T.range : Set Y))
    (hP : P.IsQuasiLinearProjector) (hPrange : Set.range P = (T.ker : Set X))
    (hQ : Q.IsProjector) (hQrange : Set.range Q = (T.range : Set Y)) :
    ∃ Th : BoundedHomogeneousMap 𝕜 Y X,
      IsHomogeneousGenInv T Th ∧ (ofContinuousLinearMap T).comp Th = Q ∧
        Th.comp (ofContinuousLinearMap T) = BoundedHomogeneousMap.id 𝕜 X - P := by
  rcases eq_or_ne T 0 with rfl | hT
  · refine ⟨0, isHomogeneousGenInv_zero, ?_, ?_⟩
    · ext y
      have hy : Q y ∈ ((0 : X →L[𝕜] Y).range : Set Y) := hQrange ▸ Set.mem_range_self y
      simp only [SetLike.mem_coe, LinearMap.mem_range, coe_coe, zero_apply, exists_const] at hy
      simp [← hy]
    · ext x
      exact by simp [hP.isProjector.mem_range_iff.mp (by rw [hPrange]; simp : x ∈ Set.range P)]
  · have hγ : 0 < T.reducedMinModulus := (T.isClosed_range_iff_reducedMinModulus_pos hT).mp hclosed
    have hq_ex : ∀ y : Y, ∃ q : X ⧸ T.ker, T.quotKerLift q = Q y := fun y ↦ by
      change Q y ∈ Set.range T.quotKerLift
      rw [T.range_quotKerLift, ← coe_coe, ← LinearMap.coe_range, ← hQrange]
      exact Set.mem_range_self y
    let qFun : Y → X ⧸ T.ker := fun y ↦ Classical.choose (hq_ex y)
    have hqFun_eq : ∀ y : Y, T.quotKerLift (qFun y) = Q y :=
      fun y ↦ Classical.choose_spec (hq_ex y)
    let qHom : BoundedHomogeneousMap 𝕜 Y (X ⧸ T.ker) :=
      { toFun := qFun
        map_smul' := fun r y ↦ T.injective_quotKerLift (by
          rw [hqFun_eq (r • y), Q.map_smul, map_smul, hqFun_eq y])
        bound' := ⟨T.reducedMinModulus⁻¹ * ‖Q‖, fun y ↦ by
          have hmul := T.reducedMinModulus_mul_norm_le_quotKerLift (qFun y)
          rw [hqFun_eq y] at hmul
          calc ‖qFun y‖
              = T.reducedMinModulus⁻¹ * (T.reducedMinModulus * ‖qFun y‖) := by
                rw [← mul_assoc, inv_mul_cancel₀ hγ.ne', one_mul]
            _ ≤ T.reducedMinModulus⁻¹ * (‖Q‖ * ‖y‖) :=
                mul_le_mul_of_nonneg_left (hmul.trans (Q.le_opNorm y)) (inv_nonneg.mpr hγ.le)
            _ = (T.reducedMinModulus⁻¹ * ‖Q‖) * ‖y‖ := (mul_assoc _ _ _).symm⟩ }
    let Th : BoundedHomogeneousMap 𝕜 Y X := (hP.quotComplementLift hPrange).comp qHom
    have hQ_fix : ∀ x : X, Q (T x) = T x := fun x ↦
      hQ.mem_range_iff.mp (by rw [hQrange]; exact T.mem_range_self x)
    have hTQ : (ofContinuousLinearMap T).comp Th = Q := by
      ext y
      simp only [BoundedHomogeneousMap.comp_apply,
        BoundedHomogeneousMap.ofContinuousLinearMap_apply, Th, qHom,
        BoundedHomogeneousMap.coe_mk, HomogeneousMap.coe_mk]
      rw [← T.quotKerLift_mk (hP.quotComplementLift hPrange (qFun y)),
        hP.mk_quotComplementLift hPrange, hqFun_eq y]
    have hThT : Th.comp (ofContinuousLinearMap T) = BoundedHomogeneousMap.id 𝕜 X - P := by
      ext x
      have hqTx : qFun (T x) = Submodule.Quotient.mk x :=
        T.injective_quotKerLift (by rw [hqFun_eq, hQ_fix x, T.quotKerLift_mk])
      change hP.quotComplementLift hPrange (qFun (T x)) = x - P x
      rw [hqTx, hP.quotComplementLift_mk]
    refine ⟨Th, isHomogeneousGenInv_iff.mpr ⟨fun x ↦ ?_, fun y ↦ ?_⟩, hTQ, hThT⟩
    · simpa [hQ_fix x] using DFunLike.congr_fun hTQ (T x)
    · have hP_null : Th y ∈ P.nullSet := by
        rw [← hP.range_id_sub_eq_nullSet]
        obtain ⟨x₀, hx₀⟩ := Submodule.Quotient.mk_surjective T.ker (qFun y)
        exact ⟨x₀, by
          change x₀ - P x₀ = hP.quotComplementLift hPrange (qFun y)
          rw [← hx₀, hP.quotComplementLift_mk]⟩
      rw [BoundedHomogeneousMap.mem_nullSet_iff] at hP_null
      simpa [hP_null] using DFunLike.congr_fun hThT (Th y)

/-- A bounded linear operator `T : X →L[𝕜] Y` between Banach spaces admits a bounded homogeneous
generalized inverse if and only if `T.range` is closed, `T.ker` is the range of a bounded
quasi-linear projector, and `T.range` is the range of a bounded homogeneous projector. -/
theorem exists_isHomogeneousGenInv_iff (T : X →L[𝕜] Y) :
    (∃ Th : BoundedHomogeneousMap 𝕜 Y X, IsHomogeneousGenInv T Th) ↔
      IsClosed (T.range : Set Y) ∧
        (∃ P : BoundedHomogeneousMap 𝕜 X X,
          P.IsQuasiLinearProjector ∧ Set.range P = (T.ker : Set X)) ∧
        (∃ Q : BoundedHomogeneousMap 𝕜 Y Y,
          Q.IsProjector ∧ Set.range Q = (T.range : Set Y)) := by
  refine ⟨fun ⟨Th, hTh⟩ ↦ ?_, fun ⟨hclosed, ⟨P, hP, hPrange⟩, ⟨Q, hQ, hQrange⟩⟩ ↦ ?_⟩
  · exact ⟨isClosed_range_of_isHomogeneousGenInv hTh,
      ⟨BoundedHomogeneousMap.id 𝕜 X - Th.comp (ofContinuousLinearMap T),
        isQuasiLinearProjector_id_sub_comp hTh, hTh.ker_eq_range_id_sub.symm⟩,
      ⟨(ofContinuousLinearMap T).comp Th, isProjector_comp_of_isHomogeneousGenInv hTh,
        hTh.range_eq_range_comp.symm⟩⟩
  · obtain ⟨Th, hTh, -⟩ := exists_isHomogeneousGenInv_of_projectors hclosed hP hPrange hQ hQrange
    exact ⟨Th, hTh⟩

end Banach

end Existence

/-! ### Moore--Penrose metric generalized inverse -/

section MoorePenrose

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- A bounded degree-`1` homogeneous operator `TM : BoundedHomogeneousMap 𝕜 Y X` is a
*Moore--Penrose metric generalized inverse* of `T : X →L[𝕜] Y` (with Chebyshev kernel and range)
if it is a bounded homogeneous generalized inverse satisfying `T ∘ TM = π_{R(T)}` and
`TM ∘ T = I_X - π_{N(T)}`. -/
def IsMoorePenroseMetricInv (T : X →L[𝕜] Y)
    (hker : NormedSpace.IsChebyshev (T.ker : Set X))
    (hrange : NormedSpace.IsChebyshev (T.range : Set Y))
    (TM : BoundedHomogeneousMap 𝕜 Y X) : Prop :=
  IsHomogeneousGenInv T TM ∧
    (ofContinuousLinearMap T).comp TM = T.range.chebyshevHomogeneousProj hrange ∧
    TM.comp (ofContinuousLinearMap T) =
      BoundedHomogeneousMap.id 𝕜 X - T.ker.chebyshevHomogeneousProj hker

/-- Definitional unfolding of `IsMoorePenroseMetricInv`. -/
theorem isMoorePenroseMetricInv_def {T : X →L[𝕜] Y}
    {hker : NormedSpace.IsChebyshev (T.ker : Set X)}
    {hrange : NormedSpace.IsChebyshev (T.range : Set Y)}
    {TM : BoundedHomogeneousMap 𝕜 Y X} :
    IsMoorePenroseMetricInv T hker hrange TM ↔
      IsHomogeneousGenInv T TM ∧
        (ofContinuousLinearMap T).comp TM = T.range.chebyshevHomogeneousProj hrange ∧
        TM.comp (ofContinuousLinearMap T) =
          BoundedHomogeneousMap.id 𝕜 X - T.ker.chebyshevHomogeneousProj hker :=
  Iff.rfl

/-- Pointwise characterization of `IsMoorePenroseMetricInv`. -/
@[simp, grind =]
theorem isMoorePenroseMetricInv_iff {T : X →L[𝕜] Y}
    {hker : NormedSpace.IsChebyshev (T.ker : Set X)}
    {hrange : NormedSpace.IsChebyshev (T.range : Set Y)}
    {TM : BoundedHomogeneousMap 𝕜 Y X} :
    IsMoorePenroseMetricInv T hker hrange TM ↔
      (∀ x : X, T (TM (T x)) = T x) ∧
        (∀ y : Y, TM (T (TM y)) = TM y) ∧
        (∀ y : Y, T (TM y) = NormedSpace.chebyshevProj hrange y) ∧
        (∀ x : X, TM (T x) = x - NormedSpace.chebyshevProj hker x) := by
  rw [isMoorePenroseMetricInv_def, isHomogeneousGenInv_iff, BoundedHomogeneousMap.ext_iff,
    BoundedHomogeneousMap.ext_iff]
  simp only [BoundedHomogeneousMap.comp_apply, BoundedHomogeneousMap.ofContinuousLinearMap_apply,
    BoundedHomogeneousMap.sub_apply, BoundedHomogeneousMap.id_apply,
    Submodule.chebyshevHomogeneousProj_apply, and_assoc]

private lemma isMoorePenroseMetricInv_unique {T : X →L[𝕜] Y}
    {hker : NormedSpace.IsChebyshev (T.ker : Set X)}
    {hrange : NormedSpace.IsChebyshev (T.range : Set Y)}
    {G₁ G₂ : BoundedHomogeneousMap 𝕜 Y X}
    (h₁ : IsMoorePenroseMetricInv T hker hrange G₁)
    (h₂ : IsMoorePenroseMetricInv T hker hrange G₂) : G₁ = G₂ := by
  calc G₁ = (G₁.comp (ofContinuousLinearMap T)).comp G₁ := h₁.1.2.symm
    _ = G₂.comp ((ofContinuousLinearMap T).comp G₁) := by rw [h₁.2.2, ← h₂.2.2]; rfl
    _ = G₂ := by rw [h₁.2.1, ← h₂.2.1]; exact h₂.1.2

section Banach

variable [CompleteSpace X] [CompleteSpace Y]

/-- Every continuous linear operator `T : X →L[𝕜] Y` between Banach spaces whose kernel and range
are Chebyshev subspaces admits a unique Moore--Penrose metric generalized inverse. -/
theorem existsUnique_isMoorePenroseMetricInv (T : X →L[𝕜] Y)
    (hker : NormedSpace.IsChebyshev (T.ker : Set X))
    (hrange : NormedSpace.IsChebyshev (T.range : Set Y)) :
    ∃! TM : BoundedHomogeneousMap 𝕜 Y X, IsMoorePenroseMetricInv T hker hrange TM := by
  obtain ⟨TM, hTM⟩ := exists_isHomogeneousGenInv_of_projectors
    (Submodule.isClosed_of_isChebyshev T.range hrange)
    (T.ker.isQuasiLinearProjector_chebyshevHomogeneousProj hker)
    (T.ker.range_chebyshevHomogeneousProj hker)
    (T.range.isQuasiLinearProjector_chebyshevHomogeneousProj hrange).isProjector
    (T.range.range_chebyshevHomogeneousProj hrange)
  exact ⟨TM, hTM, fun G hG ↦ isMoorePenroseMetricInv_unique hG hTM⟩

/-- The unique **Moore--Penrose metric generalized inverse** `T^M : BoundedHomogeneousMap 𝕜 Y X` of
a continuous linear operator `T : X →L[𝕜] Y` between Banach spaces whose kernel and range are
Chebyshev subspaces. -/
noncomputable def moorePenroseMetricInv (T : X →L[𝕜] Y)
    (hker : NormedSpace.IsChebyshev (T.ker : Set X))
    (hrange : NormedSpace.IsChebyshev (T.range : Set Y)) : BoundedHomogeneousMap 𝕜 Y X :=
  Classical.choose (existsUnique_isMoorePenroseMetricInv T hker hrange).exists

/-- The canonical `moorePenroseMetricInv T hker hrange` satisfies `IsMoorePenroseMetricInv`. -/
theorem moorePenroseMetricInv_spec (T : X →L[𝕜] Y)
    (hker : NormedSpace.IsChebyshev (T.ker : Set X))
    (hrange : NormedSpace.IsChebyshev (T.range : Set Y)) :
    IsMoorePenroseMetricInv T hker hrange (moorePenroseMetricInv T hker hrange) :=
  Classical.choose_spec (existsUnique_isMoorePenroseMetricInv T hker hrange).exists

/-- `moorePenroseMetricInv T hker hrange` is a bounded homogeneous generalized inverse of `T`. -/
theorem isHomogeneousGenInv_moorePenroseMetricInv (T : X →L[𝕜] Y)
    (hker : NormedSpace.IsChebyshev (T.ker : Set X))
    (hrange : NormedSpace.IsChebyshev (T.range : Set Y)) :
    IsHomogeneousGenInv T (moorePenroseMetricInv T hker hrange) :=
  (moorePenroseMetricInv_spec T hker hrange).1

/-- Right projector equation `T ∘ T^M = π_{R(T)}` for the Moore--Penrose metric generalized
inverse. -/
@[simp, grind =]
theorem comp_moorePenroseMetricInv (T : X →L[𝕜] Y)
    (hker : NormedSpace.IsChebyshev (T.ker : Set X))
    (hrange : NormedSpace.IsChebyshev (T.range : Set Y)) :
    (ofContinuousLinearMap T).comp (moorePenroseMetricInv T hker hrange) =
      T.range.chebyshevHomogeneousProj hrange :=
  (moorePenroseMetricInv_spec T hker hrange).2.1

/-- Left projector equation `T^M ∘ T = I_X - π_{N(T)}` for the Moore--Penrose metric generalized
inverse. -/
@[simp, grind =]
theorem moorePenroseMetricInv_comp (T : X →L[𝕜] Y)
    (hker : NormedSpace.IsChebyshev (T.ker : Set X))
    (hrange : NormedSpace.IsChebyshev (T.range : Set Y)) :
    (moorePenroseMetricInv T hker hrange).comp (ofContinuousLinearMap T) =
      BoundedHomogeneousMap.id 𝕜 X - T.ker.chebyshevHomogeneousProj hker :=
  (moorePenroseMetricInv_spec T hker hrange).2.2

/-- Uniqueness characterization: any `TM` satisfying `IsMoorePenroseMetricInv T hker hrange TM`
equals `moorePenroseMetricInv T hker hrange`. -/
theorem eq_moorePenroseMetricInv_of_isMoorePenroseMetricInv {T : X →L[𝕜] Y}
    {hker : NormedSpace.IsChebyshev (T.ker : Set X)}
    {hrange : NormedSpace.IsChebyshev (T.range : Set Y)}
    {TM : BoundedHomogeneousMap 𝕜 Y X} (h : IsMoorePenroseMetricInv T hker hrange TM) :
    TM = moorePenroseMetricInv T hker hrange :=
  isMoorePenroseMetricInv_unique h (moorePenroseMetricInv_spec T hker hrange)

/-- The Moore--Penrose metric generalized inverse of the zero operator is `0`. -/
@[simp]
theorem moorePenroseMetricInv_zero
    (hker : NormedSpace.IsChebyshev ((0 : X →L[𝕜] Y).ker : Set X))
    (hrange : NormedSpace.IsChebyshev ((0 : X →L[𝕜] Y).range : Set Y)) :
    moorePenroseMetricInv (0 : X →L[𝕜] Y) hker hrange = 0 := by
  symm; refine eq_moorePenroseMetricInv_of_isMoorePenroseMetricInv ?_
  rw [isMoorePenroseMetricInv_iff]
  refine ⟨fun _ ↦ by simp, fun _ ↦ by simp, fun y ↦ ?_, fun x ↦ ?_⟩
  · have hy := NormedSpace.chebyshevProj_mem hrange y
    simp only [SetLike.mem_coe, LinearMap.mem_range, coe_coe, zero_apply, exists_const] at hy
    exact hy
  · rw [NormedSpace.chebyshevProj_eq_self_of_mem hker (by simp), sub_self]; rfl

/-- For a nonzero operator `T : X →L[𝕜] Y`, the Moore--Penrose metric generalized inverse `T^M`
has strictly positive operator norm. -/
theorem moorePenroseMetricInv_ne_zero_of_ne_zero {T : X →L[𝕜] Y} (hT : T ≠ 0)
    (hker : NormedSpace.IsChebyshev (T.ker : Set X))
    (hrange : NormedSpace.IsChebyshev (T.range : Set Y)) :
    0 < ‖moorePenroseMetricInv T hker hrange‖ :=
  (inv_opNorm_le_reducedMinModulus_of_isHomogeneousGenInv hT
    (isHomogeneousGenInv_moorePenroseMetricInv T hker hrange)).1

/-- Projection representation of the Moore--Penrose metric generalized inverse in terms of any
bounded homogeneous generalized inverse `Th` of `T`:
`T^M = (I_X - π_{N(T)}) ∘ Th ∘ π_{R(T)}`. -/
theorem moorePenroseMetricInv_eq_comp_of_isHomogeneousGenInv
    {T : X →L[𝕜] Y} {Th : BoundedHomogeneousMap 𝕜 Y X} (hTh : IsHomogeneousGenInv T Th)
    (hker : NormedSpace.IsChebyshev (T.ker : Set X))
    (hrange : NormedSpace.IsChebyshev (T.range : Set Y)) :
    moorePenroseMetricInv T hker hrange =
      ((BoundedHomogeneousMap.id 𝕜 X - T.ker.chebyshevHomogeneousProj hker).comp Th).comp
        (T.range.chebyshevHomogeneousProj hrange) := by
  let TM := moorePenroseMetricInv T hker hrange
  calc TM
      = TM.comp ((ofContinuousLinearMap T).comp TM) :=
          (isHomogeneousGenInv_moorePenroseMetricInv T hker hrange).2.symm
    _ = ((TM.comp (ofContinuousLinearMap T)).comp Th).comp
          ((ofContinuousLinearMap T).comp TM) := by
          change _ = TM.comp ((((ofContinuousLinearMap T).comp Th).comp
            (ofContinuousLinearMap T)).comp TM)
          rw [hTh.1]
    _ = ((BoundedHomogeneousMap.id 𝕜 X - T.ker.chebyshevHomogeneousProj hker).comp Th).comp
          (T.range.chebyshevHomogeneousProj hrange) := by
          rw [moorePenroseMetricInv_comp T hker hrange, comp_moorePenroseMetricInv T hker hrange]

end Banach

end MoorePenrose

/-! ### Perturbation of the Moore--Penrose metric generalized inverse -/

section Perturbation

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]

/-- Under a stable perturbation `T + δT` with respect to `T^M` such that `T^M` is quasi-additive
on `Set.range δT` and `‖T^M ∘ δT‖ < 1`, the perturbed range `(T + δT).range` is closed in `Y`. -/
theorem isClosed_range_add_of_stable_moorePenrose {T δT : X →L[𝕜] Y}
    {hker : NormedSpace.IsChebyshev (T.ker : Set X)}
    {hrange : NormedSpace.IsChebyshev (T.range : Set Y)}
    (hqa : IsQuasiAdditiveOn (Set.range δT) (moorePenroseMetricInv T hker hrange))
    (hnorm : ‖(moorePenroseMetricInv T hker hrange).comp (ofContinuousLinearMap δT)‖ < 1)
    (hstab : IsStableHomogeneousPerturbation (T + δT) (moorePenroseMetricInv T hker hrange)) :
    IsClosed (((T + δT).range : Submodule 𝕜 Y) : Set Y) := by
  have hunit := isUnit_idAddCompHomogeneous_of_norm_lt_one hqa hnorm
  exact isClosed_range_of_isHomogeneousGenInv
    ((isHomogeneousGenInv_perturbedHomogeneousInv_iff_stable
      (isHomogeneousGenInv_moorePenroseMetricInv T hker hrange) hqa hunit).mpr hstab)

/-- Under a stable perturbation `T + δT` with respect to `T^M` such that `T^M` is quasi-additive
on `Set.range δT`, `‖T^M ∘ δT‖ < 1`, and `closure (T + δT).range` is Chebyshev, `(T + δT).range`
itself is Chebyshev. -/
theorem isChebyshev_range_add_of_stable_moorePenrose {T δT : X →L[𝕜] Y}
    {hker : NormedSpace.IsChebyshev (T.ker : Set X)}
    {hrange : NormedSpace.IsChebyshev (T.range : Set Y)}
    (hqa : IsQuasiAdditiveOn (Set.range δT) (moorePenroseMetricInv T hker hrange))
    (hnorm : ‖(moorePenroseMetricInv T hker hrange).comp (ofContinuousLinearMap δT)‖ < 1)
    (hcl_bar : NormedSpace.IsChebyshev (closure (((T + δT).range : Submodule 𝕜 Y) : Set Y)))
    (hstab : IsStableHomogeneousPerturbation (T + δT) (moorePenroseMetricInv T hker hrange)) :
    NormedSpace.IsChebyshev (((T + δT).range : Submodule 𝕜 Y) : Set Y) := by
  rwa [← (isClosed_range_add_of_stable_moorePenrose hqa hnorm hstab).closure_eq]

/-- Explicit representation of `(T + δT)^M` under a stable perturbation with `‖T^M ∘ δT‖ < 1`,
Chebyshev `(T + δT).ker`, and Chebyshev `closure (T + δT).range`:
`(T + δT)^M = (I_X - π_{N(T + δT)}) ∘ (I_X + T^M ∘ δT)⁻¹ ∘ T^M ∘ π_{R(T + δT)}`. -/
theorem moorePenroseMetricInv_add_eq {T δT : X →L[𝕜] Y}
    {hker : NormedSpace.IsChebyshev (T.ker : Set X)}
    {hrange : NormedSpace.IsChebyshev (T.range : Set Y)}
    (hqa : IsQuasiAdditiveOn (Set.range δT) (moorePenroseMetricInv T hker hrange))
    (hnorm : ‖(moorePenroseMetricInv T hker hrange).comp (ofContinuousLinearMap δT)‖ < 1)
    (hker_bar : NormedSpace.IsChebyshev (((T + δT).ker : Submodule 𝕜 X) : Set X))
    (hcl_bar : NormedSpace.IsChebyshev (closure (((T + δT).range : Submodule 𝕜 Y) : Set Y)))
    (hstab : IsStableHomogeneousPerturbation (T + δT) (moorePenroseMetricInv T hker hrange)) :
    moorePenroseMetricInv (T + δT) hker_bar
        (isChebyshev_range_add_of_stable_moorePenrose hqa hnorm hcl_bar hstab) =
      ((BoundedHomogeneousMap.id 𝕜 X - (T + δT).ker.chebyshevHomogeneousProj hker_bar).comp
        ((ofContinuousLinearMap (Ring.inverse (idAddCompHomogeneous δT
          (moorePenroseMetricInv T hker hrange) hqa))).comp
          (moorePenroseMetricInv T hker hrange))).comp
        ((T + δT).range.chebyshevHomogeneousProj
          (isChebyshev_range_add_of_stable_moorePenrose hqa hnorm hcl_bar hstab)) := by
  let TM := moorePenroseMetricInv T hker hrange
  have hunit := isUnit_idAddCompHomogeneous_of_norm_lt_one hqa hnorm
  have hgen := (isHomogeneousGenInv_perturbedHomogeneousInv_iff_stable
    (isHomogeneousGenInv_moorePenroseMetricInv T hker hrange) hqa hunit).mpr hstab
  rw [moorePenroseMetricInv_eq_comp_of_isHomogeneousGenInv hgen hker_bar
    (isChebyshev_range_add_of_stable_moorePenrose hqa hnorm hcl_bar hstab),
    perturbedHomogeneousInv_eq_ringInverse_comp]

/-- Operator-norm upper bound for `(T + δT)^M` under a stable perturbation with `‖T^M ∘ δT‖ < 1`:
`‖(T + δT)^M‖ ≤ 2 * ‖T^M‖ / (1 - ‖T^M ∘ δT‖)`. -/
theorem opNorm_moorePenroseMetricInv_add_le {T δT : X →L[𝕜] Y}
    {hker : NormedSpace.IsChebyshev (T.ker : Set X)}
    {hrange : NormedSpace.IsChebyshev (T.range : Set Y)}
    (hqa : IsQuasiAdditiveOn (Set.range δT) (moorePenroseMetricInv T hker hrange))
    (hnorm : ‖(moorePenroseMetricInv T hker hrange).comp (ofContinuousLinearMap δT)‖ < 1)
    (hker_bar : NormedSpace.IsChebyshev (((T + δT).ker : Submodule 𝕜 X) : Set X))
    (hcl_bar : NormedSpace.IsChebyshev (closure (((T + δT).range : Submodule 𝕜 Y) : Set Y)))
    (hstab : IsStableHomogeneousPerturbation (T + δT) (moorePenroseMetricInv T hker hrange)) :
    ‖moorePenroseMetricInv (T + δT) hker_bar
        (isChebyshev_range_add_of_stable_moorePenrose hqa hnorm hcl_bar hstab)‖ ≤
      2 * ‖moorePenroseMetricInv T hker hrange‖ /
        (1 - ‖(moorePenroseMetricInv T hker hrange).comp (ofContinuousLinearMap δT)‖) := by
  let TM := moorePenroseMetricInv T hker hrange
  let hrange_bar := isChebyshev_range_add_of_stable_moorePenrose hqa hnorm hcl_bar hstab
  let Ainv := Ring.inverse (idAddCompHomogeneous δT TM hqa)
  rw [moorePenroseMetricInv_add_eq hqa hnorm hker_bar hcl_bar hstab]
  calc ‖((BoundedHomogeneousMap.id 𝕜 X - (T + δT).ker.chebyshevHomogeneousProj hker_bar).comp
          ((ofContinuousLinearMap Ainv).comp TM)).comp
          ((T + δT).range.chebyshevHomogeneousProj hrange_bar)‖
      ≤ (‖BoundedHomogeneousMap.id 𝕜 X - (T + δT).ker.chebyshevHomogeneousProj hker_bar‖ *
          (‖ofContinuousLinearMap Ainv‖ * ‖TM‖)) *
          ‖(T + δT).range.chebyshevHomogeneousProj hrange_bar‖ :=
          (BoundedHomogeneousMap.opNorm_comp_le _ _).trans <| mul_le_mul_of_nonneg_right
            ((BoundedHomogeneousMap.opNorm_comp_le _ _).trans <| mul_le_mul_of_nonneg_left
              (BoundedHomogeneousMap.opNorm_comp_le _ _) (BoundedHomogeneousMap.opNorm_nonneg _))
            (BoundedHomogeneousMap.opNorm_nonneg _)
    _ ≤ (1 * (1 / (1 - ‖TM.comp (ofContinuousLinearMap δT)‖) * ‖TM‖)) * 2 := by
          gcongr
          · exact (T + δT).ker.opNorm_id_sub_chebyshevHomogeneousProj_le_one hker_bar
          · rw [BoundedHomogeneousMap.norm_ofContinuousLinearMap]
            exact opNorm_ringInverse_idAddCompHomogeneous_le hqa hnorm
          · exact (T + δT).range.opNorm_chebyshevHomogeneousProj_le_two hrange_bar
    _ = 2 * ‖TM‖ / (1 - ‖TM.comp (ofContinuousLinearMap δT)‖) := by ring

private lemma isQuasiAdditiveOn_range_of_range_le {T δT : X →L[𝕜] Y}
    {hker : NormedSpace.IsChebyshev (T.ker : Set X)}
    {hrange : NormedSpace.IsChebyshev (T.range : Set Y)}
    (hrange_sub : δT.range ≤ T.range)
    (hqaT : IsQuasiAdditiveOn (T.range : Set Y) (moorePenroseMetricInv T hker hrange)) :
    IsQuasiAdditiveOn (Set.range δT) (moorePenroseMetricInv T hker hrange) :=
  hqaT.mono fun _ ⟨x, hx⟩ ↦ hx ▸ hrange_sub (δT.mem_range_self x)

private lemma chebyshevHomogeneousProj_congr {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    {V₁ V₂ : Submodule 𝕜 Z} (h : V₁ = V₂)
    (h₁ : NormedSpace.IsChebyshev (V₁ : Set Z)) (h₂ : NormedSpace.IsChebyshev (V₂ : Set Z)) :
    V₁.chebyshevHomogeneousProj h₁ = V₂.chebyshevHomogeneousProj h₂ := by
  subst h; rfl

/-- Under `δT.range ≤ T.range`, `‖T^M ∘ δT‖ < 1`, and quasi-additivity of `T^M` on `T.range`,
perturbing `T` by `δT` preserves the range: `(T + δT).range = T.range`. -/
theorem range_add_eq_of_sub_moorePenrose {T δT : X →L[𝕜] Y}
    {hker : NormedSpace.IsChebyshev (T.ker : Set X)}
    {hrange : NormedSpace.IsChebyshev (T.range : Set Y)}
    (hrange_sub : δT.range ≤ T.range)
    (hnorm : ‖(moorePenroseMetricInv T hker hrange).comp (ofContinuousLinearMap δT)‖ < 1)
    (hqaT : IsQuasiAdditiveOn (T.range : Set Y) (moorePenroseMetricInv T hker hrange)) :
    (T + δT).range = T.range := by
  let TM := moorePenroseMetricInv T hker hrange
  let hqa_δ := isQuasiAdditiveOn_range_of_range_le hrange_sub hqaT
  let A := idAddCompHomogeneous δT TM hqa_δ
  have hunit : IsUnit A := isUnit_idAddCompHomogeneous_of_norm_lt_one hqa_δ hnorm
  have hfactor : ∀ x : X, (T + δT) x = T (A x) := fun x ↦ by
    have hcomp := DFunLike.congr_fun (comp_moorePenroseMetricInv T hker hrange) (δT x)
    simp only [BoundedHomogeneousMap.comp_apply,
      BoundedHomogeneousMap.ofContinuousLinearMap_apply] at hcomp
    have hδx : T (TM (δT x)) = δT x := hcomp.trans
      (T.range.chebyshevHomogeneousProj_eq_self_of_mem hrange (hrange_sub (δT.mem_range_self x)))
    calc (T + δT) x = T x + δT x := add_apply T δT x
      _ = T x + T (TM (δT x)) := by rw [hδx]
      _ = T (A x) := (map_add T x (TM (δT x))).symm
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact T.range.add_mem (T.mem_range_self x) (hrange_sub (δT.mem_range_self x))
  · rintro _ ⟨z, rfl⟩
    exact ⟨Ring.inverse A z,
      (hfactor (Ring.inverse A z)).trans (congrArg T (apply_ringInverse_apply hunit z))⟩

/-- Under `δT.range ≤ T.range`, `T.ker ≤ δT.ker`, `‖T^M ∘ δT‖ < 1`, and quasi-additivity of `T^M`
on `T.range`, perturbing `T` by `δT` preserves the kernel: `(T + δT).ker = T.ker`. -/
theorem ker_add_eq_of_sub_moorePenrose {T δT : X →L[𝕜] Y}
    {hker : NormedSpace.IsChebyshev (T.ker : Set X)}
    {hrange : NormedSpace.IsChebyshev (T.range : Set Y)}
    (hrange_sub : δT.range ≤ T.range) (hker_sub : T.ker ≤ δT.ker)
    (hnorm : ‖(moorePenroseMetricInv T hker hrange).comp (ofContinuousLinearMap δT)‖ < 1)
    (hqaT : IsQuasiAdditiveOn (T.range : Set Y) (moorePenroseMetricInv T hker hrange)) :
    (T + δT).ker = T.ker := by
  let TM := moorePenroseMetricInv T hker hrange
  let hqa_δ := isQuasiAdditiveOn_range_of_range_le hrange_sub hqaT
  have hB := isInvertible_idAddLinearComp hqa_δ
    (isUnit_idAddCompHomogeneous_of_norm_lt_one hqa_δ hnorm)
  have hfactor : ∀ x : X, (T + δT) x = idAddLinearComp δT TM (T x) := fun x ↦ by
    have hcomp := DFunLike.congr_fun (moorePenroseMetricInv_comp T hker hrange) x
    simp only [BoundedHomogeneousMap.comp_apply,
      BoundedHomogeneousMap.ofContinuousLinearMap_apply, BoundedHomogeneousMap.sub_apply,
      BoundedHomogeneousMap.id_apply] at hcomp
    have hker0 : δT (T.ker.chebyshevHomogeneousProj hker x) = 0 :=
      LinearMap.mem_ker.mp (hker_sub (NormedSpace.chebyshevProj_mem hker x))
    rw [add_apply, idAddLinearComp_apply, hcomp, map_sub, hker0, sub_zero]
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [LinearMap.mem_ker, coe_coe, hfactor x] at hx
    exact LinearMap.mem_ker.mpr (hB.bijective.1 (hx.trans (BoundedHomogeneousMap.map_zero _).symm))
  · intro x hx
    have hTx0 : T x = 0 := hx
    have hδx0 : δT x = 0 := hker_sub hx
    rw [LinearMap.mem_ker, coe_coe, add_apply, hTx0, hδx0, add_zero]

/-- Chebyshev transfer for `(T + δT).ker` under `δT.range ≤ T.range`, `T.ker ≤ δT.ker`,
`‖T^M ∘ δT‖ < 1`, and quasi-additivity of `T^M` on `T.range`. -/
theorem isChebyshev_ker_add_of_sub_moorePenrose {T δT : X →L[𝕜] Y}
    {hker : NormedSpace.IsChebyshev (T.ker : Set X)}
    {hrange : NormedSpace.IsChebyshev (T.range : Set Y)}
    (hrange_sub : δT.range ≤ T.range) (hker_sub : T.ker ≤ δT.ker)
    (hnorm : ‖(moorePenroseMetricInv T hker hrange).comp (ofContinuousLinearMap δT)‖ < 1)
    (hqaT : IsQuasiAdditiveOn (T.range : Set Y) (moorePenroseMetricInv T hker hrange)) :
    NormedSpace.IsChebyshev (((T + δT).ker : Submodule 𝕜 X) : Set X) := by
  rwa [ker_add_eq_of_sub_moorePenrose hrange_sub hker_sub hnorm hqaT]

/-- Chebyshev transfer for `(T + δT).range` under `δT.range ≤ T.range`, `‖T^M ∘ δT‖ < 1`, and
quasi-additivity of `T^M` on `T.range`. -/
theorem isChebyshev_range_add_of_sub_moorePenrose {T δT : X →L[𝕜] Y}
    {hker : NormedSpace.IsChebyshev (T.ker : Set X)}
    {hrange : NormedSpace.IsChebyshev (T.range : Set Y)}
    (hrange_sub : δT.range ≤ T.range)
    (hnorm : ‖(moorePenroseMetricInv T hker hrange).comp (ofContinuousLinearMap δT)‖ < 1)
    (hqaT : IsQuasiAdditiveOn (T.range : Set Y) (moorePenroseMetricInv T hker hrange)) :
    NormedSpace.IsChebyshev (((T + δT).range : Submodule 𝕜 Y) : Set Y) := by
  rwa [range_add_eq_of_sub_moorePenrose hrange_sub hnorm hqaT]

/-- Exact perturbed Moore--Penrose inverse representation
`(T + δT)^M = T^M ∘ (I_Y + δT ∘ T^M)⁻¹ = (I_X + T^M ∘ δT)⁻¹ ∘ T^M` when `δT.range ≤ T.range`,
`T.ker ≤ δT.ker`, `‖T^M ∘ δT‖ < 1`, and `T^M` is quasi-additive on `T.range`. -/
theorem moorePenroseMetricInv_add_eq_perturbedHomogeneousInv {T δT : X →L[𝕜] Y}
    {hker : NormedSpace.IsChebyshev (T.ker : Set X)}
    {hrange : NormedSpace.IsChebyshev (T.range : Set Y)}
    (hrange_sub : δT.range ≤ T.range) (hker_sub : T.ker ≤ δT.ker)
    (hnorm : ‖(moorePenroseMetricInv T hker hrange).comp (ofContinuousLinearMap δT)‖ < 1)
    (hqaT : IsQuasiAdditiveOn (T.range : Set Y) (moorePenroseMetricInv T hker hrange)) :
    moorePenroseMetricInv (T + δT)
        (isChebyshev_ker_add_of_sub_moorePenrose hrange_sub hker_sub hnorm hqaT)
        (isChebyshev_range_add_of_sub_moorePenrose hrange_sub hnorm hqaT) =
      perturbedHomogeneousInv δT (moorePenroseMetricInv T hker hrange)
        (hqaT.mono fun _ ⟨x, hx⟩ ↦ hx ▸ hrange_sub (δT.mem_range_self x))
        (isUnit_idAddCompHomogeneous_of_norm_lt_one
          (hqaT.mono fun _ ⟨x, hx⟩ ↦ hx ▸ hrange_sub (δT.mem_range_self x)) hnorm) ∧
      moorePenroseMetricInv (T + δT)
          (isChebyshev_ker_add_of_sub_moorePenrose hrange_sub hker_sub hnorm hqaT)
          (isChebyshev_range_add_of_sub_moorePenrose hrange_sub hnorm hqaT) =
        (ofContinuousLinearMap (Ring.inverse (idAddCompHomogeneous δT
          (moorePenroseMetricInv T hker hrange)
          (hqaT.mono fun _ ⟨x, hx⟩ ↦ hx ▸ hrange_sub (δT.mem_range_self x))))).comp
          (moorePenroseMetricInv T hker hrange) := by
  let TM := moorePenroseMetricInv T hker hrange
  let hqa_δ := isQuasiAdditiveOn_range_of_range_le hrange_sub hqaT
  let hunit := isUnit_idAddCompHomogeneous_of_norm_lt_one hqa_δ hnorm
  let hker_bar := isChebyshev_ker_add_of_sub_moorePenrose hrange_sub hker_sub hnorm hqaT
  let hrange_bar := isChebyshev_range_add_of_sub_moorePenrose hrange_sub hnorm hqaT
  let Φ := perturbedHomogeneousInv δT TM hqa_δ hunit
  have hΦ_gen : IsHomogeneousGenInv (T + δT) Φ :=
    isHomogeneousGenInv_perturbed_of_ker_le_or_range_le
      (isHomogeneousGenInv_moorePenroseMetricInv T hker hrange) hqa_δ hnorm (Or.inr hrange_sub)
  have hproj_ker := chebyshevHomogeneousProj_congr
    (ker_add_eq_of_sub_moorePenrose hrange_sub hker_sub hnorm hqaT) hker_bar hker
  have hproj_range := chebyshevHomogeneousProj_congr
    (range_add_eq_of_sub_moorePenrose hrange_sub hnorm hqaT) hrange_bar hrange
  have hleft : (BoundedHomogeneousMap.id 𝕜 X - T.ker.chebyshevHomogeneousProj hker).comp Φ = Φ := by
    rw [← moorePenroseMetricInv_comp T hker hrange]
    change (TM.comp (ofContinuousLinearMap T)).comp
      (TM.comp (isInvertible_idAddLinearComp hqa_δ hunit).inv) = Φ
    rw [← BoundedHomogeneousMap.comp_assoc,
      (isHomogeneousGenInv_moorePenroseMetricInv T hker hrange).2]; rfl
  have hPhi_eq : Φ = (ofContinuousLinearMap
      (Ring.inverse (idAddCompHomogeneous δT TM hqa_δ))).comp TM :=
    perturbedHomogeneousInv_eq_ringInverse_comp δT TM hqa_δ hunit
  have hmain : moorePenroseMetricInv (T + δT) hker_bar hrange_bar = Φ := by
    rw [moorePenroseMetricInv_eq_comp_of_isHomogeneousGenInv hΦ_gen hker_bar hrange_bar,
      hproj_ker, hproj_range, hleft, hPhi_eq, ← comp_moorePenroseMetricInv T hker hrange,
      BoundedHomogeneousMap.comp_assoc,
      ← BoundedHomogeneousMap.comp_assoc (moorePenroseMetricInv T hker hrange)
        (ofContinuousLinearMap T) (moorePenroseMetricInv T hker hrange),
      (isHomogeneousGenInv_moorePenroseMetricInv T hker hrange).2]
  exact ⟨hmain, hmain.trans hPhi_eq⟩

/-- Operator-norm error bound `‖(T + δT)^M - T^M‖ ≤ (‖T^M ∘ δT‖ / (1 - ‖T^M ∘ δT‖)) * ‖T^M‖`
when `δT.range ≤ T.range`, `T.ker ≤ δT.ker`, `‖T^M ∘ δT‖ < 1`, and `T^M` is quasi-additive on
`T.range`. -/
theorem opNorm_moorePenroseMetricInv_add_sub_le {T δT : X →L[𝕜] Y}
    {hker : NormedSpace.IsChebyshev (T.ker : Set X)}
    {hrange : NormedSpace.IsChebyshev (T.range : Set Y)}
    (hrange_sub : δT.range ≤ T.range) (hker_sub : T.ker ≤ δT.ker)
    (hnorm : ‖(moorePenroseMetricInv T hker hrange).comp (ofContinuousLinearMap δT)‖ < 1)
    (hqaT : IsQuasiAdditiveOn (T.range : Set Y) (moorePenroseMetricInv T hker hrange)) :
    ‖moorePenroseMetricInv (T + δT)
        (isChebyshev_ker_add_of_sub_moorePenrose hrange_sub hker_sub hnorm hqaT)
        (isChebyshev_range_add_of_sub_moorePenrose hrange_sub hnorm hqaT) -
        moorePenroseMetricInv T hker hrange‖ ≤
      ‖(moorePenroseMetricInv T hker hrange).comp (ofContinuousLinearMap δT)‖ /
        (1 - ‖(moorePenroseMetricInv T hker hrange).comp (ofContinuousLinearMap δT)‖) *
        ‖moorePenroseMetricInv T hker hrange‖ := by
  let TM := moorePenroseMetricInv T hker hrange
  let hqa_δ := isQuasiAdditiveOn_range_of_range_le hrange_sub hqaT
  let A := idAddCompHomogeneous δT TM hqa_δ
  have hdiff : (ofContinuousLinearMap (Ring.inverse A)).comp TM - TM =
      (ofContinuousLinearMap (Ring.inverse A - ContinuousLinearMap.id 𝕜 X)).comp TM := by
    ext y; simp
  rw [(moorePenroseMetricInv_add_eq_perturbedHomogeneousInv hrange_sub hker_sub hnorm hqaT).2,
    hdiff]
  calc ‖(ofContinuousLinearMap (Ring.inverse A - ContinuousLinearMap.id 𝕜 X)).comp TM‖
      ≤ ‖Ring.inverse A - ContinuousLinearMap.id 𝕜 X‖ * ‖TM‖ :=
        (BoundedHomogeneousMap.opNorm_comp_le _ _).trans_eq
          (by rw [BoundedHomogeneousMap.norm_ofContinuousLinearMap])
    _ ≤ (‖TM.comp (ofContinuousLinearMap δT)‖ / (1 - ‖TM.comp (ofContinuousLinearMap δT)‖)) *
          ‖TM‖ := by gcongr; exact opNorm_ringInverse_idAddCompHomogeneous_sub_id_le hqa_δ hnorm

/-- Relative operator-norm error bound
`‖(T + δT)^M - T^M‖ / ‖T^M‖ ≤ ‖T^M ∘ δT‖ / (1 - ‖T^M ∘ δT‖)` when `δT.range ≤ T.range`,
`T.ker ≤ δT.ker`, `‖T^M ∘ δT‖ < 1`, and `T^M` is quasi-additive on `T.range`. -/
theorem opNorm_moorePenroseMetricInv_add_sub_div_le {T δT : X →L[𝕜] Y}
    {hker : NormedSpace.IsChebyshev (T.ker : Set X)}
    {hrange : NormedSpace.IsChebyshev (T.range : Set Y)}
    (hrange_sub : δT.range ≤ T.range) (hker_sub : T.ker ≤ δT.ker)
    (hnorm : ‖(moorePenroseMetricInv T hker hrange).comp (ofContinuousLinearMap δT)‖ < 1)
    (hqaT : IsQuasiAdditiveOn (T.range : Set Y) (moorePenroseMetricInv T hker hrange)) :
    ‖moorePenroseMetricInv (T + δT)
        (isChebyshev_ker_add_of_sub_moorePenrose hrange_sub hker_sub hnorm hqaT)
        (isChebyshev_range_add_of_sub_moorePenrose hrange_sub hnorm hqaT) -
        moorePenroseMetricInv T hker hrange‖ /
        ‖moorePenroseMetricInv T hker hrange‖ ≤
      ‖(moorePenroseMetricInv T hker hrange).comp (ofContinuousLinearMap δT)‖ /
        (1 - ‖(moorePenroseMetricInv T hker hrange).comp (ofContinuousLinearMap δT)‖) := by
  rcases eq_or_lt_of_le (BoundedHomogeneousMap.opNorm_nonneg
      (moorePenroseMetricInv T hker hrange)) with h0 | hpos
  · rw [← h0, div_zero]
    exact div_nonneg (BoundedHomogeneousMap.opNorm_nonneg _) (sub_pos.mpr hnorm).le
  · rw [div_le_iff₀ hpos]
    exact opNorm_moorePenroseMetricInv_add_sub_le hrange_sub hker_sub hnorm hqaT

end Perturbation

/-! ### Infinite-dimensional intended-domain witness -/

section Witness

/-- Intended-domain non-vacuity witness on the infinite-dimensional Hilbert space
`H = lp (fun _ : ℕ ↦ ℝ) 2`: the rank-`1` coordinate projection `T : H →L[ℝ] H` onto index `0` and
its perturbation `δT = (1 / 3 : ℝ) • T` simultaneously satisfy `¬ FiniteDimensional ℝ H`,
`T ≠ 0`, `δT ≠ 0`, `T.ker ≠ ⊥`, `T.range ≠ ⊤`, Chebyshev kernel and range, `0 < ‖T^M‖`,
`0 < ‖T^M ∘ δT‖ < 1`, and all stability, inclusion, and quasi-additivity hypotheses for the
perturbed Moore--Penrose metric generalized inverse. -/
theorem infiniteDim_lpTwo_moorePenrose_perturbation_witness :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let T : H →L[ℝ] H :=
      (lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 2 0).comp
        (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0)
    let δT : H →L[ℝ] H := (1 / 3 : ℝ) • T
    ∃ (hker : NormedSpace.IsChebyshev (T.ker : Set H))
      (hrange : NormedSpace.IsChebyshev (T.range : Set H)),
      ¬ FiniteDimensional ℝ H ∧ T ≠ 0 ∧ δT ≠ 0 ∧ T.ker ≠ ⊥ ∧ T.range ≠ ⊤ ∧
        0 < ‖moorePenroseMetricInv T hker hrange‖ ∧
        0 < ‖(moorePenroseMetricInv T hker hrange).comp (ofContinuousLinearMap δT)‖ ∧
        ‖(moorePenroseMetricInv T hker hrange).comp (ofContinuousLinearMap δT)‖ < 1 ∧
        IsQuasiAdditiveOn (T.range : Set H) (moorePenroseMetricInv T hker hrange) ∧
        IsQuasiAdditiveOn (Set.range δT) (moorePenroseMetricInv T hker hrange) ∧
        δT.range ≤ T.range ∧ T.ker ≤ δT.ker ∧
        NormedSpace.IsChebyshev (((T + δT).ker : Submodule ℝ H) : Set H) ∧
        NormedSpace.IsChebyshev (closure (((T + δT).range : Submodule ℝ H) : Set H)) ∧
        IsStableHomogeneousPerturbation (T + δT) (moorePenroseMetricInv T hker hrange) := by
  intro H T δT
  let e : ℕ → H := fun n ↦ lp.single 2 n (1 : ℝ)
  have he_norm (n : ℕ) : ‖e n‖ = 1 := by
    rw [show e n = lp.single 2 n (1 : ℝ) from rfl, lp.norm_single (by positivity), norm_one]
  have he_ne (n : ℕ) : e n ≠ 0 := fun h0 ↦ by simpa [he_norm n] using congrArg norm h0
  have hli : LinearIndependent ℝ e := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    have hcoord := congrArg (fun f : H ↦ f i) hsum
    rw [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_zero, Pi.zero_apply] at hcoord
    have hterm : ∑ j ∈ s, (g j • e j) i = g i := by
      rw [Finset.sum_eq_single i]
      · rw [lp.coeFn_smul, Pi.smul_apply, lp.single_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      · intro j _ hji
        rw [lp.coeFn_smul, Pi.smul_apply, lp.single_apply, Pi.single_eq_of_ne hji.symm, smul_zero]
      · exact fun hi' ↦ absurd hi hi'
    exact hterm.symm.trans hcoord
  have hnotfin : ¬ FiniteDimensional ℝ H := fun _ ↦
    Module.Finite.not_linearIndependent_of_infinite e hli
  have hT_apply (x : H) : T x = lp.single 2 0 (x 0) := rfl
  have hT_idem (x : H) : T (T x) = T x := by rw [hT_apply, hT_apply, lp.single_apply_self]
  have he0_mem : T (e 0) = e 0 := by rw [hT_apply]; simp [e]
  have hT_ne : T ≠ 0 := fun h0 ↦ he_ne 0 (by simpa [h0] using he0_mem.symm)
  have hδT_ne : δT ≠ 0 := fun h0 ↦ (smul_eq_zero.mp h0).elim (by norm_num) hT_ne
  have hker_iff (x : H) : x ∈ T.ker ↔ x 0 = 0 := by
    rw [LinearMap.mem_ker, coe_coe, hT_apply]
    exact ⟨fun h ↦ by simpa [lp.single_apply_self] using congrArg (fun f : H ↦ f 0) h,
      fun h ↦ by simp [h]⟩
  have hker_ne_bot : T.ker ≠ ⊥ := fun hbot ↦ he_ne 1 <| by
    have he1_ker : e 1 ∈ T.ker := (hker_iff (e 1)).mpr (by simp [e])
    rwa [hbot, Submodule.mem_bot] at he1_ker
  have hrange_iff (y : H) : y ∈ T.range ↔ T y = y :=
    ⟨fun ⟨x, hx⟩ ↦ hx ▸ hT_idem x, fun h ↦ ⟨y, h⟩⟩
  have hrange_ne_top : T.range ≠ ⊤ := fun htop ↦ by
    have he1_range : e 1 ∈ T.range := htop ▸ Submodule.mem_top
    rw [hrange_iff] at he1_range
    have h0 := congrArg (fun f : H ↦ f 1) he1_range
    rw [hT_apply, lp.single_apply_ne _ _ _ one_ne_zero] at h0; simp [e] at h0
  have hrange_closed : IsClosed (T.range : Set H) :=
    (show (T.range : Set H) = {y : H | T y = y} from Set.ext hrange_iff) ▸
      isClosed_eq T.continuous continuous_id
  have hker_complete : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
  have hrange_complete : CompleteSpace T.range := hrange_closed.completeSpace_coe
  have hker : NormedSpace.IsChebyshev (T.ker : Set H) :=
    T.ker.isChebyshev_of_hasOrthogonalProjection
  have hrange : NormedSpace.IsChebyshev (T.range : Set H) :=
    T.range.isChebyshev_of_hasOrthogonalProjection
  have hTM_spec : IsMoorePenroseMetricInv T hker hrange (ofContinuousLinearMap T) := by
    rw [isMoorePenroseMetricInv_iff]
    simp only [BoundedHomogeneousMap.ofContinuousLinearMap_apply]
    refine ⟨fun _ ↦ by rw [hT_idem, hT_idem], fun _ ↦ by rw [hT_idem, hT_idem],
      fun y ↦ ?_, fun x ↦ ?_⟩
    · rw [T.range.chebyshevProj_eq_starProjection hrange y, hT_idem]
      refine (T.range.eq_starProjection_of_mem_of_inner_eq_zero (T.mem_range_self y) ?_).symm
      rintro w ⟨z, rfl⟩; change inner ℝ (y - T y) (T z) = 0
      rw [hT_apply z, lp.inner_single_right, RCLike.inner_apply, conj_trivial, lp.coeFn_sub,
        Pi.sub_apply, hT_apply y, lp.single_apply_self, sub_self, mul_zero]
    · rw [T.ker.chebyshevProj_eq_starProjection hker x, hT_idem]
      have hx_sub : x - T x ∈ T.ker := by
        rw [LinearMap.mem_ker, coe_coe, map_sub, hT_idem, sub_self]
      have hproj := T.ker.eq_starProjection_of_mem_of_inner_eq_zero hx_sub fun w hw ↦ by
        rw [sub_sub_cancel, hT_apply x, lp.inner_single_left, RCLike.inner_apply, conj_trivial,
          (hker_iff w).mp hw, zero_mul]
      rw [hproj, sub_sub_cancel]
  have hTM : moorePenroseMetricInv T hker hrange = ofContinuousLinearMap T :=
    (eq_moorePenroseMetricInv_of_isMoorePenroseMetricInv hTM_spec).symm
  have hT_norm : ‖T‖ = 1 := le_antisymm (T.opNorm_le_bound zero_le_one fun x ↦ by
    rw [one_mul, hT_apply, lp.norm_single (by positivity)]
    exact lp.norm_apply_le_norm (by positivity) x 0)
    (by simpa [he0_mem, he_norm 0] using T.le_opNorm (e 0))
  have hcomp_norm : ‖(moorePenroseMetricInv T hker hrange).comp (ofContinuousLinearMap δT)‖ =
      1 / 3 := by
    have hcomp_eq : (moorePenroseMetricInv T hker hrange).comp (ofContinuousLinearMap δT) =
        ofContinuousLinearMap δT := by
      rw [hTM, ← BoundedHomogeneousMap.ofContinuousLinearMap_comp]
      congr 1; ext x; simp [δT, hT_idem]
    rw [hcomp_eq, BoundedHomogeneousMap.norm_ofContinuousLinearMap]
    simp only [δT, norm_smul, Real.norm_eq_abs, hT_norm, mul_one]; norm_num
  have hqaT : IsQuasiAdditiveOn (T.range : Set H) (moorePenroseMetricInv T hker hrange) := by
    rw [hTM]; exact T.isQuasiAdditiveOn _
  have hrange_sub : δT.range ≤ T.range := fun _ ⟨x, hx⟩ ↦
    ⟨(1 / 3 : ℝ) • x, by rw [← hx]; simp [δT]⟩
  have hker_sub : T.ker ≤ δT.ker := fun x hx ↦ by
    rw [LinearMap.mem_ker, coe_coe] at hx ⊢; simp [δT, hx]
  have hcomp_lt : ‖(moorePenroseMetricInv T hker hrange).comp (ofContinuousLinearMap δT)‖ < 1 :=
    hcomp_norm.symm ▸ by norm_num
  have hcl_bar : NormedSpace.IsChebyshev (closure (((T + δT).range : Submodule ℝ H) : Set H)) := by
    rwa [range_add_eq_of_sub_moorePenrose hrange_sub hcomp_lt hqaT, hrange_closed.closure_eq]
  have hstab : IsStableHomogeneousPerturbation (T + δT) (moorePenroseMetricInv T hker hrange) := by
    rw [isStableHomogeneousPerturbation_iff]; intro x hx
    have hmem : (T + δT) x ∈ (T.range : Set H) := by
      rw [add_apply]; exact T.range.add_mem (T.mem_range_self x) (hrange_sub (δT.mem_range_self x))
    have hinter : (T + δT) x ∈
        (T.range : Set H) ∩ (moorePenroseMetricInv T hker hrange).nullSet := ⟨hmem, hx⟩
    rwa [(isHomogeneousGenInv_moorePenroseMetricInv T hker hrange).range_inter_nullSet,
      Set.mem_singleton_iff] at hinter
  exact ⟨hker, hrange, hnotfin, hT_ne, hδT_ne, hker_ne_bot, hrange_ne_top,
    by rw [hTM, BoundedHomogeneousMap.norm_ofContinuousLinearMap, hT_norm]; exact zero_lt_one,
    hcomp_norm.symm ▸ by norm_num, hcomp_lt, hqaT, by rw [hTM]; exact T.isQuasiAdditiveOn _,
    hrange_sub, hker_sub, isChebyshev_ker_add_of_sub_moorePenrose hrange_sub hker_sub hcomp_lt hqaT,
    hcl_bar, hstab⟩

end Witness

end Papers.arxiv_1302_3965

end
