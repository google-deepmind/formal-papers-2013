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
public import Papers.arxiv_1302_3965.HomogeneousPerturbation

import PaperLib.Analysis.Normed.HomogeneousOperator.ReducedModulus

/-!
# Perturbation Analysis of Quasi-Linear Projector Generalized Inverses

This module formalizes Section 4 of Jianbing Cao and Yifeng Xue (`arXiv:1302.3965v1`), developing
the existence criterion, projector characterization, direct-sum perturbation equivalence, and
Casazza–Christensen quantitative perturbation bounds for quasi-linear projector generalized inverses
of bounded linear operators on Banach spaces.

## Main declarations (in `Papers.arxiv_1302_3965`)

- `IsQuasiLinearProjGenInv`, `isQuasiLinearProjGenInv_def`,
  `isQuasiLinearProjGenInv_iff_isQuasiLinearGenInv`,
  `IsQuasiLinearProjGenInv.isQuasiAdditiveOn_range`,
  `IsQuasiLinearProjGenInv.isClosed_range`: quasi-linear projector generalized
  inverses, equivalence with `IsQuasiLinearGenInv`, and closedness of range.
- `exists_isQuasiLinearGenInv_iff`: Banach-space existence criterion.
- `isUnit_idAddCompHomogeneous_of_directSum`,
  `isInvertible_and_quasiAdditive_idAddLinearComp_of_directSum`,
  `perturbedHomogeneousInv_eq_ringInverse_comp_of_directSum`: invertibility and
  quasi-additivity on `(T + δT).range` under homogeneous direct-sum decompositions.
- `quasiLinearProjGenInv_perturbation_tfae` and pairwise equivalences
  `isQuasiLinearProjGenInv_perturbed_iff_unit_and_stable`,
  `unit_and_stable_iff_directSum`,
  `isQuasiLinearProjGenInv_perturbed_iff_directSum`,
  `directSum_iff_exists_proj_pair`: four-way perturbation equivalence.
- `cor46_unconditional_counterexample`,
  `isUnit_idAddCompHomogeneous_of_norm_apply_le`,
  `isQuasiLinearProjGenInv_and_norm_sub_div_le_of_norm_apply_le`:
  unconditional counterexample on `EuclideanSpace ℝ (Fin 2)` and sharp repaired theorem.
- `infiniteDim_nonlinear_quasiLinearProjGenInv_witness`: joint witness on
  `EuclideanSpace ℝ (Fin 3) × C₀(ℕ, ℝ)` with nonlinear `TH` and `perturbedHomogeneousInv`.

## Source correspondence

- `arXiv:1302.3965v1`, Section 4: `\label{corfj11.7}` (`exists_isQuasiLinearGenInv_iff`),
  `\label{quasidef1.1}` & lines 503–505 (`IsQuasiLinearProjGenInv` and range closedness),
  `\label{mplem2.1}` (`*_of_directSum`),
  `\label{fmthm1.21}` (`quasiLinearProjGenInv_perturbation_tfae`),
  `\label{qlem2.9}` (`bijective_one_add_of_norm_apply_le`, `norm_one_add_apply_bounds`,
  `norm_ringInverse_one_add_apply_bounds`), and `\label{mplemfj2.1}`
  (`cor46_unconditional_counterexample`,
  `isQuasiLinearProjGenInv_and_norm_sub_div_le_of_norm_apply_le`).
-/

@[expose] public section

namespace Papers.arxiv_1302_3965

open ContinuousLinearMap
open _root_.BoundedHomogeneousMap (ofContinuousLinearMap)

/-! ### Quasi-linear projector generalized inverses and characterization -/

section ProjGenInv

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- A bounded degree-`1` homogeneous operator `TH : BoundedHomogeneousMap 𝕜 Y X` is a
*quasi-linear projector generalized inverse* of `T : X →L[𝕜] Y` if there exist a bounded linear
idempotent `P : X →L[𝕜] X` with range `T.ker` and a bounded quasi-linear projector `Q` on `Y`
with range `T.range` such that `TH` is a bounded homogeneous generalized inverse of `T` satisfying
`TH ∘ T = I_X - P` and `T ∘ TH = Q`. -/
def IsQuasiLinearProjGenInv (T : X →L[𝕜] Y) (TH : BoundedHomogeneousMap 𝕜 Y X) : Prop :=
  ∃ (P : X →L[𝕜] X) (Q : BoundedHomogeneousMap 𝕜 Y Y),
    P.comp P = P ∧ Set.range P = (T.ker : Set X) ∧
      Q.IsQuasiLinearProjector ∧ Set.range Q = (T.range : Set Y) ∧
      IsHomogeneousGenInv T TH ∧
      TH.comp (ofContinuousLinearMap T) =
        BoundedHomogeneousMap.id 𝕜 X - ofContinuousLinearMap P ∧
      (ofContinuousLinearMap T).comp TH = Q

/-- Definitional unfolding of `IsQuasiLinearProjGenInv`. -/
theorem isQuasiLinearProjGenInv_def {T : X →L[𝕜] Y} {TH : BoundedHomogeneousMap 𝕜 Y X} :
    IsQuasiLinearProjGenInv T TH ↔
      ∃ (P : X →L[𝕜] X) (Q : BoundedHomogeneousMap 𝕜 Y Y),
        P.comp P = P ∧ Set.range P = (T.ker : Set X) ∧
          Q.IsQuasiLinearProjector ∧ Set.range Q = (T.range : Set Y) ∧
          IsHomogeneousGenInv T TH ∧
          TH.comp (ofContinuousLinearMap T) =
            BoundedHomogeneousMap.id 𝕜 X - ofContinuousLinearMap P ∧
          (ofContinuousLinearMap T).comp TH = Q :=
  Iff.rfl

/-- Every quasi-linear projector generalized inverse `TH` of `T` is quasi-additive on
`(T.range : Set Y)`. -/
theorem IsQuasiLinearProjGenInv.isQuasiAdditiveOn_range {T : X →L[𝕜] Y}
    {TH : BoundedHomogeneousMap 𝕜 Y X} (h : IsQuasiLinearProjGenInv T TH) :
    IsQuasiAdditiveOn (T.range : Set Y) TH := by
  obtain ⟨P, Q, -, -, hQ_proj, hQ_range, hTH_gen, hTH_T, hT_TH⟩ := h; intro y z hz
  have hQadd : Q (y + z) = Q y + z := hQ_proj.map_add_of_mem_range y (hQ_range.symm ▸ hz)
  obtain ⟨x₁, hx₁⟩ := show Q y ∈ (T.range : Set Y) from hQ_range ▸ Set.mem_range_self y
  obtain ⟨x₂, hx₂⟩ := hz; change T x₁ = Q y at hx₁; change T x₂ = z at hx₂
  have hT_TH_apply : ∀ w : Y, T (TH w) = Q w := fun w ↦ by
    simpa [BoundedHomogeneousMap.comp_apply, BoundedHomogeneousMap.ofContinuousLinearMap_apply]
      using DFunLike.congr_fun hT_TH w
  have hTH_T_apply : ∀ x : X, TH (T x) = x - P x := fun x ↦ by
    simpa [BoundedHomogeneousMap.comp_apply, BoundedHomogeneousMap.sub_apply,
      BoundedHomogeneousMap.id_apply, BoundedHomogeneousMap.ofContinuousLinearMap_apply]
      using DFunLike.congr_fun hTH_T x
  calc TH (y + z) = TH (T (TH (y + z))) := (hTH_gen.apply_outer (y + z)).symm
    _ = TH (Q (y + z)) := by rw [hT_TH_apply]
    _ = TH (T (x₁ + x₂)) := by rw [hQadd, ← hx₁, ← hx₂, T.map_add]
    _ = (x₁ + x₂) - P (x₁ + x₂) := hTH_T_apply (x₁ + x₂)
    _ = (x₁ - P x₁) + (x₂ - P x₂) := by rw [map_add]; abel
    _ = TH (T x₁) + TH (T x₂) := by rw [hTH_T_apply x₁, hTH_T_apply x₂]
    _ = TH y + TH z := by rw [hx₁, hx₂, ← hT_TH_apply y, hTH_gen.apply_outer y]

/-- `TH` is a quasi-linear projector generalized inverse of `T` if and only if `TH` is a bounded
quasi-linear generalized inverse of `T`. -/
theorem isQuasiLinearProjGenInv_iff_isQuasiLinearGenInv {T : X →L[𝕜] Y}
    {TH : BoundedHomogeneousMap 𝕜 Y X} :
    IsQuasiLinearProjGenInv T TH ↔ IsQuasiLinearGenInv T TH := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hqa := IsQuasiLinearProjGenInv.isQuasiAdditiveOn_range h
    obtain ⟨-, -, -, -, -, -, hTH_gen, -, -⟩ := h; exact ⟨hTH_gen, hqa⟩
  · have hqa : IsQuasiAdditiveOn (Set.range T) TH := by
      simpa [LinearMap.coe_range, coe_coe] using h.isQuasiAdditiveOn_range
    refine ⟨ContinuousLinearMap.id 𝕜 X - TH.compContinuousLinearMap T hqa,
      (ofContinuousLinearMap T).comp TH, ?_, ?_, ?_, ?_, h.isHomogeneousGenInv, ?_, rfl⟩
    · ext x; simp only [comp_apply, sub_apply, id_apply,
        BoundedHomogeneousMap.compContinuousLinearMap_apply]
      rw [map_sub, h.isHomogeneousGenInv.apply_inner x, sub_self, TH.map_zero, sub_zero]
    · ext x; simp only [Set.mem_range, sub_apply, id_apply,
        BoundedHomogeneousMap.compContinuousLinearMap_apply, SetLike.mem_coe, LinearMap.mem_ker,
        coe_coe]
      refine ⟨?_, fun hx ↦ ⟨x, by rw [hx, TH.map_zero, sub_zero]⟩⟩
      rintro ⟨z, rfl⟩; rw [map_sub, h.isHomogeneousGenInv.apply_inner z, sub_self]
    · rw [BoundedHomogeneousMap.isQuasiLinearProjector_iff, BoundedHomogeneousMap.isProjector_iff]
      refine ⟨fun y ↦ ?_, fun y z hz ↦ ?_⟩
      · simp only [BoundedHomogeneousMap.comp_apply,
          BoundedHomogeneousMap.ofContinuousLinearMap_apply, h.isHomogeneousGenInv.apply_outer]
      · have hzT : z ∈ (T.range : Set Y) := by rwa [h.isHomogeneousGenInv.range_eq_range_comp]
        simp only [BoundedHomogeneousMap.comp_apply,
          BoundedHomogeneousMap.ofContinuousLinearMap_apply]
        rw [h.isQuasiAdditiveOn_range y z hzT, map_add]
    · exact h.isHomogeneousGenInv.range_eq_range_comp.symm
    · ext x; simp only [BoundedHomogeneousMap.comp_apply, BoundedHomogeneousMap.sub_apply,
        BoundedHomogeneousMap.id_apply, BoundedHomogeneousMap.ofContinuousLinearMap_apply,
        sub_apply, id_apply, BoundedHomogeneousMap.compContinuousLinearMap_apply]; abel

/-- Forget projector witnesses to obtain `IsQuasiLinearGenInv T TH`. -/
theorem IsQuasiLinearProjGenInv.isQuasiLinearGenInv {T : X →L[𝕜] Y}
    {TH : BoundedHomogeneousMap 𝕜 Y X} (h : IsQuasiLinearProjGenInv T TH) :
    IsQuasiLinearGenInv T TH :=
  isQuasiLinearProjGenInv_iff_isQuasiLinearGenInv.mp h

/-- Forget quasi-linearity and projector witnesses to obtain `IsHomogeneousGenInv T TH`. -/
theorem IsQuasiLinearProjGenInv.isHomogeneousGenInv {T : X →L[𝕜] Y}
    {TH : BoundedHomogeneousMap 𝕜 Y X} (h : IsQuasiLinearProjGenInv T TH) :
    IsHomogeneousGenInv T TH :=
  h.isQuasiLinearGenInv.isHomogeneousGenInv

/-- If `TH` is a quasi-linear projector generalized inverse of `T` and is quasi-additive on
`Set.range δT`, then `TH` is quasi-additive on `((T + δT).range : Set Y)`. -/
theorem IsQuasiLinearProjGenInv.isQuasiAdditiveOn_range_add {T δT : X →L[𝕜] Y}
    {TH : BoundedHomogeneousMap 𝕜 Y X} (hTH : IsQuasiLinearProjGenInv T TH)
    (hqa : IsQuasiAdditiveOn (Set.range δT) TH) :
    IsQuasiAdditiveOn ((T + δT).range : Set Y) TH :=
  hTH.isQuasiAdditiveOn_range.of_subset_add hqa <| by
    rintro _ ⟨x, rfl⟩
    exact ⟨T x, Set.mem_range_self x, δT x, Set.mem_range_self x, add_apply T δT x⟩

end ProjGenInv

/-- If `T` admits a quasi-linear projector generalized inverse into a separated normed space `Y`,
then `(T.range : Set Y)` is closed in `Y`. -/
theorem IsQuasiLinearProjGenInv.isClosed_range {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {T : X →L[𝕜] Y} {TH : BoundedHomogeneousMap 𝕜 Y X} (h : IsQuasiLinearProjGenInv T TH) :
    IsClosed (T.range : Set Y) := by
  obtain ⟨_, Q, -, -, hQ_proj, hQ_range, -, -, -⟩ := h
  exact hQ_range ▸ hQ_proj.isClosed_range

/-! ### Banach-space existence criterion -/

section ExistenceCriterion

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]

/-- A bounded linear operator `T : X →L[𝕜] Y` between Banach spaces over `ℝ` or `ℂ` admits a
bounded quasi-linear generalized inverse if and only if `T.ker` is the range of a bounded linear
idempotent on `X` and `T.range` is the range of a bounded quasi-linear projector on `Y`. -/
theorem exists_isQuasiLinearGenInv_iff (T : X →L[𝕜] Y) :
    (∃ Th : BoundedHomogeneousMap 𝕜 Y X, IsQuasiLinearGenInv T Th) ↔
      (∃ P : X →L[𝕜] X, P.comp P = P ∧ Set.range P = (T.ker : Set X)) ∧
        (∃ Q : BoundedHomogeneousMap 𝕜 Y Y,
          Q.IsQuasiLinearProjector ∧ Set.range Q = (T.range : Set Y)) := by
  constructor
  · rintro ⟨Th, hTh⟩
    obtain ⟨P, Q, hP_idem, hP_range, hQ_proj, hQ_range, -, -, -⟩ :=
      isQuasiLinearProjGenInv_iff_isQuasiLinearGenInv.mpr hTh
    exact ⟨⟨P, hP_idem, hP_range⟩, ⟨Q, hQ_proj, hQ_range⟩⟩
  · rintro ⟨⟨P, hP_idem, hP_range⟩, ⟨Q, hQ_proj, hQ_range⟩⟩
    rcases eq_or_ne T 0 with rfl | hT
    · exact ⟨0, isQuasiLinearGenInv_zero⟩
    · have hγ_pos : 0 < T.reducedMinModulus :=
        (T.isClosed_range_iff_reducedMinModulus_pos hT).mp (hQ_range ▸ hQ_proj.isClosed_range)
      have hQ_mem : ∀ w : Y, Q w ∈ T.range := fun w ↦ by
        rw [← SetLike.mem_coe, ← hQ_range]; exact Set.mem_range_self w
      have hPx_zero : ∀ x : X, T (P x) = 0 := fun x ↦ LinearMap.mem_ker.mp
        (show P x ∈ T.ker by rw [← SetLike.mem_coe, ← hP_range]; exact ⟨x, rfl⟩)
      have hker_le : T.ker ≤ (ContinuousLinearMap.id 𝕜 X - P).ker := fun x hx ↦ by
        obtain ⟨u, rfl⟩ := show x ∈ Set.range P from hP_range.symm ▸ hx
        have hPu : P (P u) = P u := DFunLike.congr_fun hP_idem u
        simp only [LinearMap.mem_ker, coe_coe, sub_apply, id_apply]; rw [hPu, sub_self]
      let ψ : (X ⧸ T.ker) →L[𝕜] X := T.ker.liftQL (ContinuousLinearMap.id 𝕜 X - P) hker_le
      have hψ_mk : ∀ x : X, ψ (Submodule.Quotient.mk x) = x - P x := fun _ ↦ rfl
      let qmap : (X ⧸ T.ker) →ₗ[𝕜] T.range := T.quotKerLift.toLinearMap.codRestrict T.range
        fun q ↦ by rw [← SetLike.mem_coe, LinearMap.coe_range, coe_coe, ← T.range_quotKerLift]
                   exact Set.mem_range_self q
      let e : (X ⧸ T.ker) ≃ₗ[𝕜] T.range := LinearEquiv.ofBijective qmap
        ⟨fun _ _ hq ↦ T.injective_quotKerLift (congrArg Subtype.val hq),
          fun ⟨_, x, rfl⟩ ↦ ⟨Submodule.Quotient.mk x, Subtype.ext (T.quotKerLift_mk x)⟩⟩
      have he_val : ∀ z : T.range, T.quotKerLift (e.symm z) = (z : Y) := fun z ↦
        congrArg Subtype.val (e.apply_symm_apply z)
      have he_symm_mk : ∀ x : X, e.symm ⟨T x, x, rfl⟩ = Submodule.Quotient.mk x := fun x ↦
        e.injective (by rw [e.apply_symm_apply]; exact Subtype.ext (T.quotKerLift_mk x))
      let L₀ : T.range →L[𝕜] X :=
        (ψ.toLinearMap.comp e.symm.toLinearMap).mkContinuous (‖ψ‖ * T.reducedMinModulus⁻¹)
          fun z ↦ by
            have hmul := T.reducedMinModulus_mul_norm_le_quotKerLift (e.symm z)
            rw [he_val z, show ‖(z : Y)‖ = ‖z‖ from rfl] at hmul
            exact (ψ.le_opNorm _).trans <| (mul_le_mul_of_nonneg_left
              ((le_inv_mul_iff₀ hγ_pos).mpr hmul) (norm_nonneg ψ)).trans_eq (mul_assoc _ _ _).symm
      have hT_L₀ : ∀ z : T.range, T (L₀ z) = (z : Y) := fun z ↦ by
        obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective T.ker (e.symm z)
        have hL₀z : L₀ z = x - P x := by change ψ (e.symm z) = x - P x; rw [← hx, hψ_mk]
        rw [hL₀z, map_sub, hPx_zero x, sub_zero,
          (T.quotKerLift_mk x).symm.trans (by rw [hx, he_val z])]
      let Th : BoundedHomogeneousMap 𝕜 Y X :=
        { toFun := fun y ↦ L₀ ⟨Q y, hQ_mem y⟩
          map_smul' := fun r y ↦ by rw [show (⟨Q (r • y), hQ_mem (r • y)⟩ : T.range) =
            r • ⟨Q y, hQ_mem y⟩ from Subtype.ext (Q.map_smul r y), map_smul]
          bound' := ⟨‖L₀‖ * ‖Q‖, fun y ↦ (L₀.le_opNorm _).trans <| (mul_le_mul_of_nonneg_left
            (Q.le_opNorm y) (norm_nonneg L₀)).trans_eq (mul_assoc _ _ _).symm⟩ }
      refine ⟨Th, isQuasiLinearGenInv_iff.mpr ⟨fun x ↦ ?_, fun y ↦ ?_, fun y z hz ↦ ?_⟩⟩
      · have hQTx : Q (T x) = T x := hQ_proj.isProjector.mem_range_iff.mp (hQ_range ▸ ⟨x, rfl⟩)
        have hThTx : Th (T x) = x - P x := by
          change L₀ ⟨Q (T x), hQ_mem (T x)⟩ = x - P x
          rw [show (⟨Q (T x), hQ_mem (T x)⟩ : T.range) = ⟨T x, x, rfl⟩ from Subtype.ext hQTx]
          change ψ (e.symm ⟨T x, x, rfl⟩) = x - P x; rw [he_symm_mk x, hψ_mk]
        rw [hThTx, map_sub, hPx_zero x, sub_zero]
      · have hTTh : T (Th y) = Q y := hT_L₀ ⟨Q y, hQ_mem y⟩
        change L₀ ⟨Q (T (Th y)), hQ_mem _⟩ = L₀ ⟨Q y, hQ_mem y⟩
        rw [hTTh, show (⟨Q (Q y), hQ_mem (Q y)⟩ : T.range) = ⟨Q y, hQ_mem y⟩ from
          Subtype.ext (hQ_proj.isProjector.apply_self y)]
      · change L₀ ⟨Q (y + z), hQ_mem _⟩ = L₀ ⟨Q y, hQ_mem y⟩ + L₀ ⟨Q z, hQ_mem z⟩
        rw [show (⟨Q (y + z), hQ_mem (y + z)⟩ : T.range) = ⟨Q y, hQ_mem y⟩ + ⟨Q z, hQ_mem z⟩ from
          Subtype.ext (hQ_proj.isQuasiAdditiveOn_range y z (hQ_range.symm ▸ hz)), map_add]

end ExistenceCriterion

/-! ### Direct-sum invertibility and perturbation equivalence for `IsQuasiLinearProjGenInv` -/

section DirectSumAndTFAE

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Under `X = (T + δT).ker ⊕ Set.range TH` and `Y = (T + δT).range ⊕ TH.nullSet`, the linear
endomorphism `I_X + TH ∘ δT` is a unit in `X →L[𝕜] X`. -/
theorem isUnit_idAddCompHomogeneous_of_directSum {T δT : X →L[𝕜] Y}
    {TH : BoundedHomogeneousMap 𝕜 Y X} (hTH : IsQuasiLinearProjGenInv T TH)
    (hqa : IsQuasiAdditiveOn (Set.range δT) TH)
    (hX : IsHomogeneousDirectSum (((T + δT).ker : Submodule 𝕜 X) : Set X) (Set.range TH))
    (hY : IsHomogeneousDirectSum (((T + δT).range : Submodule 𝕜 Y) : Set Y) TH.nullSet) :
    IsUnit (idAddCompHomogeneous δT TH hqa) := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  set A := idAddCompHomogeneous δT TH hqa
  have hqa_bar := hTH.isQuasiAdditiveOn_range_add hqa; have hTH_gen := hTH.isHomogeneousGenInv
  have hA_split : ∀ x : X, A x = (x - TH (T x)) + TH ((T + δT) x) := fun x ↦ by
    rw [idAddCompHomogeneous_apply, add_apply, hqa (T x) (δT x) (Set.mem_range_self x)]; abel
  refine ⟨(injective_iff_map_eq_zero A).mpr fun x hx ↦ ?_, fun x ↦ ?_⟩
  · have hsum0 : (x - TH (T x)) + TH ((T + δT) x) = 0 := (hA_split x).symm.trans hx
    have hTH_bar : TH ((T + δT) x) = -(x - TH (T x)) := eq_neg_of_add_eq_zero_right hsum0
    have hT_sub : T (x - TH (T x)) = 0 := by rw [map_sub, hTH_gen.apply_inner x, sub_self]
    have hTH_bar0 : TH ((T + δT) x) = 0 := by
      rw [← hTH_gen.apply_outer ((T + δT) x), hTH_bar, map_neg, hT_sub, neg_zero, TH.map_zero]
    have hTbar_mem : (T + δT) x ∈ (((T + δT).range : Submodule 𝕜 Y) : Set Y) ∩ TH.nullSet :=
      ⟨⟨x, rfl⟩, hTH_bar0⟩
    rw [hY.1, Set.mem_singleton_iff] at hTbar_mem
    have hx_sub0 : x - TH (T x) = 0 := by rw [hTH_bar0, add_zero] at hsum0; exact hsum0
    have hx_mem : x ∈ (((T + δT).ker : Submodule 𝕜 X) : Set X) ∩ Set.range TH :=
      ⟨hTbar_mem, ⟨T x, (sub_eq_zero.mp hx_sub0).symm⟩⟩
    rwa [hX.1, Set.mem_singleton_iff] at hx_mem
  · have hrange_eq : ∀ w ∈ Set.range TH, ∃ z : Y, w = TH ((T + δT) (TH z)) := by
      rintro _ ⟨u, rfl⟩; obtain ⟨r, hr, n, hn, hu⟩ := hY.2 u
      have hTHu : TH u = TH r := by
        rw [hu, add_comm, hqa_bar n r hr, BoundedHomogeneousMap.mem_nullSet_iff.mp hn, zero_add]
      obtain ⟨v, hv⟩ := hr; change (T + δT) v = r at hv
      obtain ⟨k, hk, s, ⟨z, rfl⟩, hv_eq⟩ := hX.2 v; have hk0 : (T + δT) k = 0 := hk
      exact ⟨z, by rw [hTHu, ← hv, hv_eq, map_add, hk0, zero_add]⟩
    set x₁ := x - TH (T x); set x₂ := TH (T x)
    obtain ⟨z, hz⟩ := hrange_eq (TH (T x₂ - (T + δT) x₁)) (Set.mem_range_self _); let y := x₁ + TH z
    have hTH_Ty : TH (T y) = TH z := by
      have hTx₁ : T x₁ = 0 := by dsimp only [x₁]; rw [map_sub, hTH_gen.apply_inner x, sub_self]
      rw [show y = x₁ + TH z from rfl, map_add, hTx₁, zero_add, hTH_gen.apply_outer z]
    have hTH_Tbary : TH ((T + δT) y) = x₂ := by
      have hsub : TH (T x₂ - (T + δT) x₁) = TH (T x₂) - TH ((T + δT) x₁) :=
        hqa_bar.map_sub TH.isHomogeneousMap (T + δT).range.isHomogeneousSet (T x₂) ⟨x₁, rfl⟩
      rw [show y = x₁ + TH z from rfl, map_add,
        hqa_bar ((T + δT) x₁) ((T + δT) (TH z)) ⟨TH z, rfl⟩, ← hz, hsub, add_sub_cancel,
        show x₂ = TH (T x) from rfl, hTH_gen.apply_outer (T x)]
    refine ⟨y, ?_⟩
    rw [hA_split y, show y - TH (T y) = x₁ by rw [hTH_Ty]; dsimp only [y]; abel, hTH_Tbary]
    dsimp only [x₁, x₂]; abel

/-- Under the direct-sum decompositions of `X` and `Y`, `I_Y + δT ∘ TH` is invertible in
`BoundedHomogeneousMap 𝕜 Y Y`, and both `I_Y + δT ∘ TH` and its inverse are quasi-additive on
`((T + δT).range : Set Y)`. -/
theorem isInvertible_and_quasiAdditive_idAddLinearComp_of_directSum {T δT : X →L[𝕜] Y}
    {TH : BoundedHomogeneousMap 𝕜 Y X} (hTH : IsQuasiLinearProjGenInv T TH)
    (hqa : IsQuasiAdditiveOn (Set.range δT) TH)
    (hX : IsHomogeneousDirectSum (((T + δT).ker : Submodule 𝕜 X) : Set X) (Set.range TH))
    (hY : IsHomogeneousDirectSum (((T + δT).range : Submodule 𝕜 Y) : Set Y) TH.nullSet) :
    (idAddLinearComp δT TH).IsInvertible ∧
      IsQuasiAdditiveOn (((T + δT).range : Submodule 𝕜 Y) : Set Y) (idAddLinearComp δT TH) ∧
      IsQuasiAdditiveOn (((T + δT).range : Submodule 𝕜 Y) : Set Y)
        (isInvertible_idAddLinearComp hqa
          (isUnit_idAddCompHomogeneous_of_directSum hTH hqa hX hY)).inv := by
  have hunit := isUnit_idAddCompHomogeneous_of_directSum hTH hqa hX hY
  have hB := isInvertible_idAddLinearComp hqa hunit
  have hqa_bar := hTH.isQuasiAdditiveOn_range_add hqa
  refine ⟨hB, ?_, ?_⟩
  · rw [idAddLinearComp_def]
    exact (ContinuousLinearMap.id 𝕜 Y).isQuasiAdditiveOn _ |>.add
      (hqa_bar.comp_linearMap_left δT.toLinearMap)
  · have hX0 := BoundedHomogeneousMap.isInvertible_ofContinuousLinearMap_of_isUnit hunit
    have hXinv : (BoundedHomogeneousMap.id 𝕜 X + TH.comp (ofContinuousLinearMap δT)).IsInvertible :=
      by rwa [← ofContinuousLinearMap_idAddCompHomogeneous δT TH hqa]
    have hXinv_eq : hXinv.inv =
        ofContinuousLinearMap (Ring.inverse (idAddCompHomogeneous δT TH hqa)) := by
      rw [← BoundedHomogeneousMap.inv_ofContinuousLinearMap_eq_ringInverse hunit]
      refine hXinv.inv_unique ?_
      rw [← ofContinuousLinearMap_idAddCompHomogeneous δT TH hqa]
      exact ⟨hX0.comp_inv, hX0.inv_comp⟩
    have hqa_δT : IsQuasiAdditiveOn (Set.range (ofContinuousLinearMap δT)) TH := by
      rw [BoundedHomogeneousMap.range_ofContinuousLinearMap, LinearMap.coe_range, coe_coe]
      exact hqa
    have hB' : (BoundedHomogeneousMap.id 𝕜 Y + (ofContinuousLinearMap δT).comp TH).IsInvertible :=
      by rwa [← idAddLinearComp_def]
    have hB_inv_eq : hB.inv = hB'.inv := hB.inv_unique ⟨hB'.comp_inv, hB'.inv_comp⟩
    have hinv := BoundedHomogeneousMap.inv_id_add_comp_eq hqa_δT hXinv hB'
    rw [← hB_inv_eq, hXinv_eq, ← BoundedHomogeneousMap.ofContinuousLinearMap_comp] at hinv
    rw [hinv]
    exact (ContinuousLinearMap.id 𝕜 Y).isQuasiAdditiveOn _ |>.sub
      (hqa_bar.comp_linearMap_left
        (δT.comp (Ring.inverse (idAddCompHomogeneous δT TH hqa))).toLinearMap)

/-- Specialization of `perturbedHomogeneousInv_eq_ringInverse_comp` under the direct-sum
hypotheses. -/
theorem perturbedHomogeneousInv_eq_ringInverse_comp_of_directSum {T δT : X →L[𝕜] Y}
    {TH : BoundedHomogeneousMap 𝕜 Y X} (hTH : IsQuasiLinearProjGenInv T TH)
    (hqa : IsQuasiAdditiveOn (Set.range δT) TH)
    (hX : IsHomogeneousDirectSum (((T + δT).ker : Submodule 𝕜 X) : Set X) (Set.range TH))
    (hY : IsHomogeneousDirectSum (((T + δT).range : Submodule 𝕜 Y) : Set Y) TH.nullSet) :
    perturbedHomogeneousInv δT TH hqa
        (isUnit_idAddCompHomogeneous_of_directSum hTH hqa hX hY) =
      (ofContinuousLinearMap (Ring.inverse (idAddCompHomogeneous δT TH hqa))).comp TH :=
  perturbedHomogeneousInv_eq_ringInverse_comp δT TH hqa _

omit [CompleteSpace X] in
/-- When `I_X + TH ∘ δT` is a unit and `T + δT` is a stable perturbation with respect to `TH`,
`perturbedHomogeneousInv δT TH hqa hunit` is a quasi-linear projector generalized inverse of
`T + δT`. -/
theorem isQuasiLinearProjGenInv_perturbed_of_unit_and_stable {T δT : X →L[𝕜] Y}
    {TH : BoundedHomogeneousMap 𝕜 Y X} (hTH : IsQuasiLinearProjGenInv T TH)
    (hqa : IsQuasiAdditiveOn (Set.range δT) TH)
    (hunit : IsUnit (idAddCompHomogeneous δT TH hqa))
    (hstab : IsStableHomogeneousPerturbation (T + δT) TH) :
    IsQuasiLinearProjGenInv (T + δT) (perturbedHomogeneousInv δT TH hqa hunit) := by
  rw [isQuasiLinearProjGenInv_iff_isQuasiLinearGenInv, isQuasiLinearGenInv_def]
  refine ⟨(isHomogeneousGenInv_perturbedHomogeneousInv_iff_stable
      hTH.isHomogeneousGenInv hqa hunit).mpr hstab, ?_⟩
  rw [perturbedHomogeneousInv_eq_ringInverse_comp]
  exact (hTH.isQuasiAdditiveOn_range_add hqa).comp_linearMap_left
    (Ring.inverse (idAddCompHomogeneous δT TH hqa)).toLinearMap

/-- Four-way equivalence for perturbations of a quasi-linear projector generalized inverse over a
Banach space `X`. -/
theorem quasiLinearProjGenInv_perturbation_tfae {T δT : X →L[𝕜] Y}
    {TH : BoundedHomogeneousMap 𝕜 Y X} (hTH : IsQuasiLinearProjGenInv T TH)
    (hqa : IsQuasiAdditiveOn (Set.range δT) TH) :
    List.TFAE
      [ IsUnit (idAddCompHomogeneous δT TH hqa) ∧
          IsStableHomogeneousPerturbation (T + δT) TH,
        ∃ hunit : IsUnit (idAddCompHomogeneous δT TH hqa),
          IsQuasiLinearProjGenInv (T + δT) (perturbedHomogeneousInv δT TH hqa hunit),
        IsHomogeneousDirectSum (((T + δT).ker : Submodule 𝕜 X) : Set X) (Set.range TH) ∧
          IsHomogeneousDirectSum (((T + δT).range : Submodule 𝕜 Y) : Set Y) TH.nullSet,
        (∃ Pbar : X →L[𝕜] X, Pbar.comp Pbar = Pbar ∧
            Set.range Pbar = (((T + δT).ker : Submodule 𝕜 X) : Set X) ∧
            (Pbar.ker : Set X) = Set.range TH) ∧
          (∃ Qbar : BoundedHomogeneousMap 𝕜 Y Y, Qbar.IsQuasiLinearProjector ∧
            Set.range Qbar = (((T + δT).range : Submodule 𝕜 Y) : Set Y) ∧
            Qbar.nullSet = TH.nullSet) ] := by
  tfae_have 1 → 2 := fun ⟨hunit, hstab⟩ ↦
    ⟨hunit, isQuasiLinearProjGenInv_perturbed_of_unit_and_stable hTH hqa hunit hstab⟩
  tfae_have 2 → 4 := by
    rintro ⟨hunit, hΦ⟩; set Φ := perturbedHomogeneousInv δT TH hqa hunit
    obtain ⟨Pbar, Qbar, hPbar_idem, hPbar_range, hQbar_proj, hQbar_range, hΦ_gen, hΦ_Tbar,
      hTbar_Φ⟩ := hΦ
    refine ⟨⟨Pbar, hPbar_idem, hPbar_range, ?_⟩, ⟨Qbar, hQbar_proj, hQbar_range, ?_⟩⟩
    · have hPbar_eq : ∀ x : X, Pbar x = x - Φ ((T + δT) x) := fun x ↦ by
        have hx := DFunLike.congr_fun hΦ_Tbar x
        simp only [BoundedHomogeneousMap.comp_apply, BoundedHomogeneousMap.sub_apply,
          BoundedHomogeneousMap.id_apply, BoundedHomogeneousMap.ofContinuousLinearMap_apply] at hx
        rw [hx]; abel
      ext x; rw [SetLike.mem_coe, LinearMap.mem_ker, coe_coe, hPbar_eq x, sub_eq_zero]
      exact ⟨fun hx ↦ range_perturbedHomogeneousInv δT TH hqa hunit ▸ ⟨(T + δT) x, hx.symm⟩,
        fun hx ↦ by obtain ⟨y, rfl⟩ := (range_perturbedHomogeneousInv δT TH hqa hunit).symm ▸ hx
                    exact (hΦ_gen.apply_outer y).symm⟩
    · have hQbar_eq : ∀ y : Y, Qbar y = (T + δT) (Φ y) := fun y ↦ by
        simpa [BoundedHomogeneousMap.comp_apply, BoundedHomogeneousMap.ofContinuousLinearMap_apply]
          using (DFunLike.congr_fun hTbar_Φ y).symm
      ext y; rw [BoundedHomogeneousMap.mem_nullSet_iff, hQbar_eq y,
        ← nullSet_perturbedHomogeneousInv δT TH hqa hunit, BoundedHomogeneousMap.mem_nullSet_iff]
      exact ⟨fun hy ↦ by rw [← hΦ_gen.apply_outer y, hy, Φ.map_zero],
        fun hy ↦ by rw [hy, map_zero]⟩
  tfae_have 4 → 3 := by
    rintro ⟨⟨Pbar, hPbar_idem, hPbar_range, hPbar_ker⟩, ⟨Qbar, hQbar_proj, hQbar_range, hQbar_null⟩⟩
    have hPbar_ds := (BoundedHomogeneousMap.isQuasiLinearProjector_ofContinuousLinearMap
      hPbar_idem).isHomogeneousDirectSum
    rw [BoundedHomogeneousMap.range_ofContinuousLinearMap,
      BoundedHomogeneousMap.nullSet_ofContinuousLinearMap, LinearMap.coe_range, coe_coe,
      hPbar_range, hPbar_ker] at hPbar_ds
    have hQbar_ds := hQbar_proj.isHomogeneousDirectSum; rw [hQbar_range, hQbar_null] at hQbar_ds
    exact ⟨hPbar_ds, hQbar_ds⟩
  tfae_have 3 → 1 := fun ⟨hX, hY⟩ ↦
    ⟨isUnit_idAddCompHomogeneous_of_directSum hTH hqa hX hY, hY.1⟩
  tfae_finish

/-- Equivalence `(2) ↔ (1)` from `quasiLinearProjGenInv_perturbation_tfae`. -/
theorem isQuasiLinearProjGenInv_perturbed_iff_unit_and_stable {T δT : X →L[𝕜] Y}
    {TH : BoundedHomogeneousMap 𝕜 Y X} (hTH : IsQuasiLinearProjGenInv T TH)
    (hqa : IsQuasiAdditiveOn (Set.range δT) TH) :
    (∃ hunit : IsUnit (idAddCompHomogeneous δT TH hqa),
        IsQuasiLinearProjGenInv (T + δT) (perturbedHomogeneousInv δT TH hqa hunit)) ↔
      IsUnit (idAddCompHomogeneous δT TH hqa) ∧
        IsStableHomogeneousPerturbation (T + δT) TH :=
  (quasiLinearProjGenInv_perturbation_tfae hTH hqa).out 2 1

/-- Equivalence `(1) ↔ (3)` from `quasiLinearProjGenInv_perturbation_tfae`. -/
theorem unit_and_stable_iff_directSum {T δT : X →L[𝕜] Y}
    {TH : BoundedHomogeneousMap 𝕜 Y X} (hTH : IsQuasiLinearProjGenInv T TH)
    (hqa : IsQuasiAdditiveOn (Set.range δT) TH) :
    (IsUnit (idAddCompHomogeneous δT TH hqa) ∧
        IsStableHomogeneousPerturbation (T + δT) TH) ↔
      IsHomogeneousDirectSum (((T + δT).ker : Submodule 𝕜 X) : Set X) (Set.range TH) ∧
        IsHomogeneousDirectSum (((T + δT).range : Submodule 𝕜 Y) : Set Y) TH.nullSet :=
  (quasiLinearProjGenInv_perturbation_tfae hTH hqa).out 1 3

/-- Equivalence `(2) ↔ (3)` from `quasiLinearProjGenInv_perturbation_tfae`. -/
theorem isQuasiLinearProjGenInv_perturbed_iff_directSum {T δT : X →L[𝕜] Y}
    {TH : BoundedHomogeneousMap 𝕜 Y X} (hTH : IsQuasiLinearProjGenInv T TH)
    (hqa : IsQuasiAdditiveOn (Set.range δT) TH) :
    (∃ hunit : IsUnit (idAddCompHomogeneous δT TH hqa),
        IsQuasiLinearProjGenInv (T + δT) (perturbedHomogeneousInv δT TH hqa hunit)) ↔
      IsHomogeneousDirectSum (((T + δT).ker : Submodule 𝕜 X) : Set X) (Set.range TH) ∧
        IsHomogeneousDirectSum (((T + δT).range : Submodule 𝕜 Y) : Set Y) TH.nullSet :=
  (quasiLinearProjGenInv_perturbation_tfae hTH hqa).out 2 3

/-- Equivalence `(3) ↔ (4)` from `quasiLinearProjGenInv_perturbation_tfae`. -/
theorem directSum_iff_exists_proj_pair {T δT : X →L[𝕜] Y}
    {TH : BoundedHomogeneousMap 𝕜 Y X} (hTH : IsQuasiLinearProjGenInv T TH)
    (hqa : IsQuasiAdditiveOn (Set.range δT) TH) :
    (IsHomogeneousDirectSum (((T + δT).ker : Submodule 𝕜 X) : Set X) (Set.range TH) ∧
        IsHomogeneousDirectSum (((T + δT).range : Submodule 𝕜 Y) : Set Y) TH.nullSet) ↔
      (∃ Pbar : X →L[𝕜] X, Pbar.comp Pbar = Pbar ∧
          Set.range Pbar = (((T + δT).ker : Submodule 𝕜 X) : Set X) ∧
          (Pbar.ker : Set X) = Set.range TH) ∧
        (∃ Qbar : BoundedHomogeneousMap 𝕜 Y Y, Qbar.IsQuasiLinearProjector ∧
          Set.range Qbar = (((T + δT).range : Submodule 𝕜 Y) : Set Y) ∧
          Qbar.nullSet = TH.nullSet) :=
  (quasiLinearProjGenInv_perturbation_tfae hTH hqa).out 3 4

end DirectSumAndTFAE

/-! ### Counterexample to the unconditional relative-bound corollary and sharp repair -/

section CasazzaChristensenPerturbation

/-- Counterexample on `EuclideanSpace ℝ (Fin 2)` showing that the unconditional relative-bound
statement in `arXiv:1302.3965v1` fails without `(T + δT).range ∩ TH.nullSet = {0}`:
`I_X + TH ∘ δT` is a unit, yet `perturbedHomogeneousInv` is not a generalized inverse of `T + δT`,
and although `T + δT` admits a quasi-linear projector generalized inverse `G`, every homogeneous
generalized inverse of `T + δT` violates the claimed relative norm estimate. -/
theorem cor46_unconditional_counterexample :
    ∃ (T δT : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (TH : BoundedHomogeneousMap ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
      (μ₁ μ₂ : ℝ)
      (hqa : IsQuasiAdditiveOn (Set.range δT) TH)
      (hunit : IsUnit (idAddCompHomogeneous δT TH hqa)),
      0 ≤ μ₁ ∧ μ₁ < 1 ∧ 0 ≤ μ₂ ∧ μ₂ < 1 ∧
      T ≠ 0 ∧ TH ≠ 0 ∧ ‖TH‖ = 1 ∧ δT ≠ 0 ∧
      IsQuasiLinearProjGenInv T TH ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        ‖(TH.comp (ofContinuousLinearMap δT)) x‖ ≤
          μ₁ * ‖x‖ + μ₂ * ‖idAddCompHomogeneous δT TH hqa x‖) ∧
      ¬ IsHomogeneousGenInv (T + δT) (perturbedHomogeneousInv δT TH hqa hunit) ∧
      (∃ G : BoundedHomogeneousMap ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)),
        IsQuasiLinearProjGenInv (T + δT) G) ∧
      (∀ G : BoundedHomogeneousMap ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)),
        IsHomogeneousGenInv (T + δT) G →
          ¬ (‖G - TH‖ / ‖TH‖ ≤ (2 + μ₁) * (1 + μ₂) / ((1 - μ₁) * (1 - μ₂)))) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let e₀ : E := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : E := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  have he₁_norm : ‖e₁‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 1
  have he₀_01 : e₀ 0 = 1 ∧ e₀ 1 = 0 := by simp [e₀, EuclideanSpace.single]
  have he₁_01 : e₁ 0 = 0 ∧ e₁ 1 = 1 := by simp [e₁, EuclideanSpace.single]
  let T : E →L[ℝ] E := ContinuousLinearMap.smulRight (EuclideanSpace.proj (0 : Fin 2)) e₀
  let S₁ : E →L[ℝ] E := ContinuousLinearMap.smulRight (EuclideanSpace.proj (1 : Fin 2)) e₁
  let δT : E →L[ℝ] E := (1 / 10 : ℝ) • S₁
  let TH : BoundedHomogeneousMap ℝ E E := ofContinuousLinearMap T
  let G₀ : E →L[ℝ] E := T + (10 : ℝ) • S₁
  have hT_apply : ∀ x : E, T x = x 0 • e₀ := fun _ ↦ rfl
  have hS₁_apply : ∀ x : E, S₁ x = x 1 • e₁ := fun _ ↦ rfl
  have hTT : ∀ x : E, T (T x) = T x := fun x ↦ by
    rw [hT_apply, hT_apply, PiLp.smul_apply, smul_eq_mul, he₀_01.1, mul_one]
  have hT_norm : ‖T‖ = 1 := le_antisymm (T.opNorm_le_bound zero_le_one fun x ↦ by
      rw [hT_apply, norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, one_mul]
      exact (Real.norm_eq_abs (x 0)).symm ▸ PiLp.norm_apply_le x 0)
    (by have hle := T.le_opNorm e₀; rwa [hT_apply, he₀_01.1, one_smul, he₀_norm, mul_one] at hle)
  have hTH_norm : ‖TH‖ = 1 := (BoundedHomogeneousMap.norm_ofContinuousLinearMap T).trans hT_norm
  have hT_ne : T ≠ 0 := fun h ↦ by have hn := hT_norm; rw [h, norm_zero] at hn; linarith
  have hTH_ne : TH ≠ 0 := fun h ↦ by
    have hn := hTH_norm; rw [h, BoundedHomogeneousMap.opNorm_zero] at hn; linarith
  have hδT_e₁ : δT e₁ = (1 / 10 : ℝ) • e₁ := by
    change (1 / 10 : ℝ) • S₁ e₁ = (1 / 10 : ℝ) • e₁; rw [hS₁_apply, he₁_01.2, one_smul]
  have hδT_ne : δT ≠ 0 := fun h ↦ by
    have hn := congrArg norm hδT_e₁
    rw [h, zero_apply, norm_zero, norm_smul, he₁_norm, mul_one, Real.norm_of_nonneg (by positivity)]
      at hn; linarith
  have hTH_proj : IsQuasiLinearProjGenInv T TH :=
    isQuasiLinearProjGenInv_iff_isQuasiLinearGenInv.mpr <| isQuasiLinearGenInv_iff.mpr
      ⟨fun x ↦ by change T (T (T x)) = T x; rw [hTT, hTT],
        fun y ↦ by change T (T (T y)) = T y; rw [hTT, hTT], T.isQuasiAdditiveOn _⟩
  have hqa : IsQuasiAdditiveOn (Set.range δT) TH := T.isQuasiAdditiveOn _
  have hT_smul_e₁ : ∀ c : ℝ, T (c • e₁) = 0 := fun c ↦ by
    rw [hT_apply, PiLp.smul_apply, smul_eq_mul, he₁_01.1, mul_zero, zero_smul]
  have hTH_δT_zero : ∀ x : E, TH (δT x) = 0 := fun x ↦ by
    change T ((1 / 10 : ℝ) • S₁ x) = 0; rw [hS₁_apply, smul_smul]; exact hT_smul_e₁ _
  have hA_eq_id : idAddCompHomogeneous δT TH hqa = ContinuousLinearMap.id ℝ E := by
    ext x; rw [idAddCompHomogeneous_apply, hTH_δT_zero x, add_zero, id_apply]
  have hunit : IsUnit (idAddCompHomogeneous δT TH hqa) := by
    rw [hA_eq_id, ← ContinuousLinearMap.one_def]; exact isUnit_one
  have hΦ_eq_TH : perturbedHomogeneousInv δT TH hqa hunit = TH := by
    rw [perturbedHomogeneousInv_eq_ringInverse_comp]; refine BoundedHomogeneousMap.ext fun y ↦ ?_
    simp only [BoundedHomogeneousMap.comp_apply, BoundedHomogeneousMap.ofContinuousLinearMap_apply]
    rw [hA_eq_id, ← ContinuousLinearMap.one_def, Ring.inverse_one, ContinuousLinearMap.one_def,
      id_apply]
  have hTbar_e₁ : (T + δT) e₁ = (1 / 10 : ℝ) • e₁ := by
    have hTe₁ : T e₁ = 0 := by rw [hT_apply, he₁_01.1, zero_smul]
    rw [add_apply, hTe₁, zero_add, hδT_e₁]
  have hnot_gen : ¬ IsHomogeneousGenInv (T + δT) (perturbedHomogeneousInv δT TH hqa hunit) := by
    rw [hΦ_eq_TH, isHomogeneousGenInv_iff]; rintro ⟨hinner, -⟩; have h1 := hinner e₁
    rw [hTbar_e₁, show TH ((1 / 10 : ℝ) • e₁) = 0 from hT_smul_e₁ _, map_zero] at h1
    have hn := congrArg norm h1
    rw [norm_zero, norm_smul, he₁_norm, mul_one, Real.norm_of_nonneg (by positivity)] at hn
    linarith
  have hTbar_apply : ∀ x : E, (T + δT) x = x 0 • e₀ + ((1 / 10 : ℝ) * x 1) • e₁ := fun x ↦ by
    change x 0 • e₀ + (1 / 10 : ℝ) • (x 1 • e₁) = _; rw [smul_smul]
  have hG₀_apply : ∀ y : E, G₀ y = y 0 • e₀ + ((10 : ℝ) * y 1) • e₁ := fun y ↦ by
    change y 0 • e₀ + (10 : ℝ) • (y 1 • e₁) = _; rw [smul_smul]
  have hTS : ∀ x : E, x 0 • e₀ + x 1 • e₁ = x := fun x ↦ PiLp.ext fun i ↦
    show (x 0 • e₀ + x 1 • e₁) i = x i by
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      fin_cases i <;> simp [he₀_01.1, he₀_01.2, he₁_01.1, he₁_01.2]
  have hTS_01 : ∀ a b : ℝ, (a • e₀ + b • e₁) 0 = a ∧ (a • e₀ + b • e₁) 1 = b := fun a b ↦
    ⟨by rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
        he₀_01.1, he₁_01.1]; ring,
     by rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
        he₀_01.2, he₁_01.2]; ring⟩
  have hG₀_Tbar : ∀ x : E, G₀ ((T + δT) x) = x := fun x ↦ by
    rw [hG₀_apply, hTbar_apply, (hTS_01 _ _).1, (hTS_01 _ _).2,
      show (10 : ℝ) * (1 / 10 * x 1) = x 1 by ring, hTS]
  have hTbar_G₀ : ∀ y : E, (T + δT) (G₀ y) = y := fun y ↦ by
    rw [hTbar_apply, hG₀_apply, (hTS_01 _ _).1, (hTS_01 _ _).2,
      show (1 / 10 : ℝ) * (10 * y 1) = y 1 by ring, hTS]
  have hG_exists : ∃ G : BoundedHomogeneousMap ℝ E E, IsQuasiLinearProjGenInv (T + δT) G := by
    refine ⟨ofContinuousLinearMap G₀, isQuasiLinearProjGenInv_iff_isQuasiLinearGenInv.mpr <|
      isQuasiLinearGenInv_iff.mpr ⟨fun x ↦ ?_, fun y ↦ ?_, G₀.isQuasiAdditiveOn _⟩⟩
    · simpa [BoundedHomogeneousMap.ofContinuousLinearMap_apply] using congrArg (T + δT) (hG₀_Tbar x)
    · simpa [BoundedHomogeneousMap.ofContinuousLinearMap_apply] using congrArg G₀ (hTbar_G₀ y)
  have hG_bound : ∀ G : BoundedHomogeneousMap ℝ E E, IsHomogeneousGenInv (T + δT) G →
      ¬ (‖G - TH‖ / ‖TH‖ ≤ (2 + (1 / 4 : ℝ)) * (1 + (1 / 4 : ℝ)) /
        ((1 - (1 / 4 : ℝ)) * (1 - (1 / 4 : ℝ)))) := by
    intro G hG hle
    have hTbar_ten : (T + δT) ((10 : ℝ) • e₁) = e₁ := by
      rw [map_smul, hTbar_e₁, smul_smul]; norm_num
    have hGe₁ : G e₁ = (10 : ℝ) • e₁ := (Function.LeftInverse.injective hG₀_Tbar)
      (by simpa [hTbar_ten] using hG.apply_inner ((10 : ℝ) • e₁))
    have hdiff_norm : ‖(G - TH) e₁‖ = 10 := by
      rw [BoundedHomogeneousMap.sub_apply, hGe₁, show TH e₁ = 0 from by
          change T e₁ = 0; rw [hT_apply, he₁_01.1, zero_smul],
        sub_zero, norm_smul, he₁_norm, mul_one, Real.norm_of_nonneg (by positivity)]
    have hnorm_ge : 10 ≤ ‖G - TH‖ := by
      have h1 := (G - TH).le_opNorm e₁; rwa [hdiff_norm, he₁_norm, mul_one] at h1
    rw [hTH_norm, div_one] at hle; linarith
  refine ⟨T, δT, TH, 1 / 4, 1 / 4, hqa, hunit, by norm_num, by norm_num, by norm_num, by norm_num,
    hT_ne, hTH_ne, hTH_norm, hδT_ne, hTH_proj, fun x ↦ ?_, hnot_gen, hG_exists, hG_bound⟩
  simp only [BoundedHomogeneousMap.comp_apply, BoundedHomogeneousMap.ofContinuousLinearMap_apply,
    hTH_δT_zero x, norm_zero]; positivity

section RepairedCorollary

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Over a Banach space `X` over `ℝ` or `ℂ`, if `TH` is quasi-additive on `Set.range δT` and
satisfies `‖TH (δT x)‖ ≤ μ₁ * ‖x‖ + μ₂ * ‖(I_X + TH ∘ δT) x‖` with `μ₁ < 1` and `0 ≤ μ₂ < 1`,
then `I_X + TH ∘ δT` is a unit in `X →L[𝕜] X`. -/
theorem isUnit_idAddCompHomogeneous_of_norm_apply_le {δT : X →L[𝕜] Y}
    {TH : BoundedHomogeneousMap 𝕜 Y X} (hqa : IsQuasiAdditiveOn (Set.range δT) TH)
    {μ₁ μ₂ : ℝ} (h₁₁ : μ₁ < 1) (h₂₀ : 0 ≤ μ₂) (h₂₁ : μ₂ < 1)
    (hbound : ∀ x : X,
      ‖(TH.comp (ofContinuousLinearMap δT)) x‖ ≤
        μ₁ * ‖x‖ + μ₂ * ‖idAddCompHomogeneous δT TH hqa x‖) :
    IsUnit (idAddCompHomogeneous δT TH hqa) := by
  have hA : ∀ x : X, ‖(TH.compContinuousLinearMap δT hqa) x‖ ≤
      μ₁ * ‖x‖ + μ₂ * ‖((1 : X →L[𝕜] X) + TH.compContinuousLinearMap δT hqa) x‖ := fun x ↦ by
    simpa [idAddCompHomogeneous_def, ContinuousLinearMap.one_def,
      BoundedHomogeneousMap.compContinuousLinearMap_apply, BoundedHomogeneousMap.comp_apply,
      BoundedHomogeneousMap.ofContinuousLinearMap_apply] using hbound x
  simpa [idAddCompHomogeneous_def, ContinuousLinearMap.one_def] using
    ContinuousLinearMap.isUnit_one_add_of_norm_apply_le h₁₁ h₂₀ h₂₁ hA

/-- **Repaired Casazza–Christensen perturbation theorem for `IsQuasiLinearProjGenInv`**: over a
Banach space `X` over `ℝ` or `ℂ`, assuming quasi-additivity of `TH` on `Set.range δT`, the
Casazza–Christensen bound with `0 ≤ μ₁ < 1` and `0 ≤ μ₂ < 1`, and
`(T + δT).IsStableHomogeneousPerturbation TH`, `I_X + TH ∘ δT` is invertible in both
`BoundedHomogeneousMap 𝕜 X X` and `X →L[𝕜] X`, `perturbedHomogeneousInv` is a quasi-linear
projector generalized inverse of `T + δT`, and both the multiplicative and relative norm bounds
hold with constant `(2 + μ₁) * (1 + μ₂) / ((1 - μ₁) * (1 - μ₂))`. -/
theorem isQuasiLinearProjGenInv_and_norm_sub_div_le_of_norm_apply_le {T δT : X →L[𝕜] Y}
    {TH : BoundedHomogeneousMap 𝕜 Y X} {μ₁ μ₂ : ℝ}
    (hTH : IsQuasiLinearProjGenInv T TH) (hqa : IsQuasiAdditiveOn (Set.range δT) TH)
    (h₁₀ : 0 ≤ μ₁) (h₁₁ : μ₁ < 1) (h₂₀ : 0 ≤ μ₂) (h₂₁ : μ₂ < 1)
    (hbound : ∀ x : X,
      ‖(TH.comp (ofContinuousLinearMap δT)) x‖ ≤
        μ₁ * ‖x‖ + μ₂ * ‖idAddCompHomogeneous δT TH hqa x‖)
    (hstab : IsStableHomogeneousPerturbation (T + δT) TH) :
    (ofContinuousLinearMap (idAddCompHomogeneous δT TH hqa)).IsInvertible ∧
      ∃ hunit : IsUnit (idAddCompHomogeneous δT TH hqa),
        IsQuasiLinearProjGenInv (T + δT) (perturbedHomogeneousInv δT TH hqa hunit) ∧
        ‖perturbedHomogeneousInv δT TH hqa hunit - TH‖ ≤
          (2 + μ₁) * (1 + μ₂) / ((1 - μ₁) * (1 - μ₂)) * ‖TH‖ ∧
        ‖perturbedHomogeneousInv δT TH hqa hunit - TH‖ / ‖TH‖ ≤
          (2 + μ₁) * (1 + μ₂) / ((1 - μ₁) * (1 - μ₂)) := by
  have hunit := isUnit_idAddCompHomogeneous_of_norm_apply_le hqa h₁₁ h₂₀ h₂₁ hbound
  refine ⟨BoundedHomogeneousMap.isInvertible_ofContinuousLinearMap_of_isUnit hunit, hunit,
    isQuasiLinearProjGenInv_perturbed_of_unit_and_stable hTH hqa hunit hstab, ?_⟩
  set L := TH.compContinuousLinearMap δT hqa
  have hL : ∀ x : X, ‖L x‖ ≤ μ₁ * ‖x‖ + μ₂ * ‖((1 : X →L[𝕜] X) + L) x‖ := fun x ↦ by
    simpa [L, idAddCompHomogeneous_def, ContinuousLinearMap.one_def,
      BoundedHomogeneousMap.compContinuousLinearMap_apply, BoundedHomogeneousMap.comp_apply,
      BoundedHomogeneousMap.ofContinuousLinearMap_apply] using hbound x
  have h1L_eq : (1 : X →L[𝕜] X) + L = idAddCompHomogeneous δT TH hqa := by
    rw [idAddCompHomogeneous_def, ContinuousLinearMap.one_def]
  have hL_norm : ‖L‖ ≤ (2 + μ₁) / (1 - μ₂) :=
    ContinuousLinearMap.opNorm_le_two_add_div_of_norm_apply_le h₁₀ h₂₀ h₂₁ hL
  have hinv_norm : ‖Ring.inverse (idAddCompHomogeneous δT TH hqa)‖ ≤ (1 + μ₂) / (1 - μ₁) := by
    rw [← h1L_eq]
    exact ContinuousLinearMap.opNorm_ringInverse_one_add_le_of_norm_apply_le h₁₁ h₂₀ h₂₁ hL
  have hdiff_clm : Ring.inverse (idAddCompHomogeneous δT TH hqa) - ContinuousLinearMap.id 𝕜 X =
      -(Ring.inverse (idAddCompHomogeneous δT TH hqa) * L) := by
    have hmul : Ring.inverse (idAddCompHomogeneous δT TH hqa) *
        idAddCompHomogeneous δT TH hqa = 1 := Ring.inverse_mul_cancel _ hunit
    rw [← ContinuousLinearMap.one_def, ← hmul]
    rw [idAddCompHomogeneous_def, ← ContinuousLinearMap.one_def, mul_add, mul_one]; abel
  have hC_nonneg : 0 ≤ (2 + μ₁) * (1 + μ₂) / ((1 - μ₁) * (1 - μ₂)) :=
    div_nonneg (by positivity) (mul_pos (sub_pos.mpr h₁₁) (sub_pos.mpr h₂₁)).le
  have hmul_bound : ‖perturbedHomogeneousInv δT TH hqa hunit - TH‖ ≤
      (2 + μ₁) * (1 + μ₂) / ((1 - μ₁) * (1 - μ₂)) * ‖TH‖ := by
    refine (perturbedHomogeneousInv δT TH hqa hunit - TH).opNorm_le_bound
      (mul_nonneg hC_nonneg TH.opNorm_nonneg) fun y ↦ ?_
    have hdiff_apply : (perturbedHomogeneousInv δT TH hqa hunit - TH) y =
        -(Ring.inverse (idAddCompHomogeneous δT TH hqa) (L (TH y))) := by
      rw [BoundedHomogeneousMap.sub_apply, perturbedHomogeneousInv_eq_ringInverse_comp,
        BoundedHomogeneousMap.comp_apply, BoundedHomogeneousMap.ofContinuousLinearMap_apply]
      simpa [sub_apply, id_apply, neg_apply, ContinuousLinearMap.mul_def, comp_apply] using
        DFunLike.congr_fun hdiff_clm (TH y)
    have hprod_le : ‖Ring.inverse (idAddCompHomogeneous δT TH hqa)‖ * ‖L‖ ≤
        (2 + μ₁) * (1 + μ₂) / ((1 - μ₁) * (1 - μ₂)) :=
      (mul_le_mul hinv_norm hL_norm (norm_nonneg L)
        (div_nonneg (by linarith) (sub_pos.mpr h₁₁).le)).trans_eq
        (by rw [div_mul_div_comm, mul_comm (1 + μ₂) (2 + μ₁)])
    have hstep : ‖Ring.inverse (idAddCompHomogeneous δT TH hqa) (L (TH y))‖ ≤
        ‖Ring.inverse (idAddCompHomogeneous δT TH hqa)‖ * ‖L‖ * ‖TH‖ * ‖y‖ :=
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
        ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (TH.le_opNorm y) (norm_nonneg L)))
        (norm_nonneg _))).trans_eq (by ring)
    rw [hdiff_apply, norm_neg]
    exact hstep.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hprod_le TH.opNorm_nonneg) (norm_nonneg y))
  refine ⟨hmul_bound, ?_⟩
  rcases eq_or_lt_of_le TH.opNorm_nonneg with hTH0 | hTHpos
  · rw [← hTH0, div_zero]; exact hC_nonneg
  · exact (div_le_iff₀ hTHpos).mpr hmul_bound

end RepairedCorollary

end CasazzaChristensenPerturbation

/-! ### Infinite-dimensional nonlinear intended-domain witness -/

section InfiniteDimWitness

open scoped ZeroAtInfty

/-- Joint intended-domain witness on `X = EuclideanSpace ℝ (Fin 3) × C₀(ℕ, ℝ)`: explicit nonzero
bounded linear `T, δT` (`δT = (1 / 3 : ℝ) • T`) and nonlinear `TH` satisfying
`T.IsQuasiLinearProjGenInv TH`, all perturbation hypotheses (`0 < ‖TH ∘ δT‖ < 1`, `T.ker ≤ δT.ker`,
`δT.range ≤ T.range`, stability, and Casazza–Christensen bound with `μ₁ = 1 / 2, μ₂ = 0`), and
producing a nonlinear perturbed inverse `perturbedHomogeneousInv`. -/
theorem infiniteDim_nonlinear_quasiLinearProjGenInv_witness :
    let X := EuclideanSpace ℝ (Fin 3) × C₀(ℕ, ℝ)
    ¬ FiniteDimensional ℝ X ∧
      ∃ (T δT : X →L[ℝ] X) (TH : BoundedHomogeneousMap ℝ X X)
        (hqa : IsQuasiAdditiveOn (Set.range δT) TH)
        (hunit : IsUnit (idAddCompHomogeneous δT TH hqa)),
        (∀ u f, T (u, f) = (u 0 • EuclideanSpace.single 0 1, 0)) ∧
        (∀ v g, TH (v, g) = (BoundedHomogeneousMap.cubicProjectorFinThree v, 0)) ∧
        δT = (1 / 3 : ℝ) • T ∧ T ≠ 0 ∧ δT ≠ 0 ∧ IsQuasiLinearProjGenInv T TH ∧
        (¬ ∀ y₁ y₂ : X, TH (y₁ + y₂) = TH y₁ + TH y₂) ∧
        0 < ‖TH.comp (ofContinuousLinearMap δT)‖ ∧ ‖TH.comp (ofContinuousLinearMap δT)‖ < 1 ∧
        T.ker ≤ δT.ker ∧ δT.range ≤ T.range ∧
        IsStableHomogeneousPerturbation (T + δT) TH ∧
        (∀ x : X, ‖(TH.comp (ofContinuousLinearMap δT)) x‖ ≤
          (1 / 2 : ℝ) * ‖x‖ + (0 : ℝ) * ‖idAddCompHomogeneous δT TH hqa x‖) ∧
        IsQuasiLinearProjGenInv (T + δT) (perturbedHomogeneousInv δT TH hqa hunit) ∧
        (¬ ∀ y₁ y₂ : X,
          perturbedHomogeneousInv δT TH hqa hunit (y₁ + y₂) =
            perturbedHomogeneousInv δT TH hqa hunit y₁ +
              perturbedHomogeneousInv δT TH hqa hunit y₂) := by
  intro X
  have hnot_fd : ¬ FiniteDimensional ℝ X := fun hfd ↦ by
    have hfd_c0 : Module.Finite ℝ C₀(ℕ, ℝ) := Module.Finite.of_surjective
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) C₀(ℕ, ℝ)).toLinearMap
      (fun f ↦ ⟨(0, f), rfl⟩)
    have hfin := ZeroAtInftyContinuousMap.finite_setOf_single_one_mem (I := ℕ) (R := ℝ)
      (Q := (⊤ : Submodule ℝ C₀(ℕ, ℝ))) Module.Finite.fg_top
    rw [show {i : ℕ | ZeroAtInftyContinuousMap.single i (1 : ℝ) ∈
        (⊤ : Submodule ℝ C₀(ℕ, ℝ))} = Set.univ from Set.eq_univ_iff_forall.mpr fun _ ↦ trivial]
      at hfin
    exact Set.infinite_univ hfin
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 0
  have he₀_012 : e₀ 0 = 1 ∧ e₀ 1 = 0 ∧ e₀ 2 = 0 := by simp [e₀, EuclideanSpace.single]
  let T₀ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearMap.smulRight (EuclideanSpace.proj (0 : Fin 3)) e₀
  let T : X →L[ℝ] X := (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 3)) C₀(ℕ, ℝ)).comp
    (T₀.comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) C₀(ℕ, ℝ)))
  have hT_apply : ∀ u f, T (u, f) = (u 0 • e₀, 0) := fun _ _ ↦ rfl
  let TH : BoundedHomogeneousMap ℝ X X :=
    { toFun := fun p ↦ (BoundedHomogeneousMap.cubicProjectorFinThree p.1, 0)
      map_smul' := fun r p ↦ Prod.ext
        (BoundedHomogeneousMap.cubicProjectorFinThree.map_smul r p.1) (smul_zero r).symm
      bound' := ⟨Real.sqrt 2, fun p ↦ by
        change ‖(BoundedHomogeneousMap.cubicProjectorFinThree p.1, (0 : C₀(ℕ, ℝ)))‖ ≤
          Real.sqrt 2 * ‖p‖
        rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
        exact (BoundedHomogeneousMap.cubicProjectorFinThree.le_of_opNorm_le
          BoundedHomogeneousMap.opNorm_cubicProjectorFinThree_le_sqrt_two p.1).trans
          (mul_le_mul_of_nonneg_left (le_max_left ‖p.1‖ ‖p.2‖) (Real.sqrt_nonneg 2))⟩ }
  have hTH_apply : ∀ v g, TH (v, g) = (BoundedHomogeneousMap.cubicProjectorFinThree v, 0) :=
    fun _ _ ↦ rfl
  let δT : X →L[ℝ] X := (1 / 3 : ℝ) • T
  have hTH_smul_e₀ : ∀ c : ℝ, TH (c • e₀, 0) = (c • e₀, 0) := fun c ↦ by
    rw [hTH_apply]
    exact Prod.ext (by rw [BoundedHomogeneousMap.cubicProjectorFinThree_apply_yz_zero
      (by rw [PiLp.smul_apply, smul_eq_mul, he₀_012.2.1, mul_zero])
      (by rw [PiLp.smul_apply, smul_eq_mul, he₀_012.2.2, mul_zero]),
      PiLp.smul_apply, smul_eq_mul, he₀_012.1, mul_one]) rfl
  have hT_smul_e₀ : ∀ c : ℝ, T (c • e₀, 0) = (c • e₀, 0) := fun c ↦ by
    rw [hT_apply, PiLp.smul_apply, smul_eq_mul, he₀_012.1, mul_one]
  have hTT : ∀ x : X, T (T x) = T x := fun ⟨u, f⟩ ↦ by rw [hT_apply u f, hT_smul_e₀]
  have hTH_T : ∀ x : X, TH (T x) = T x := fun ⟨u, f⟩ ↦ by rw [hT_apply, hTH_smul_e₀]
  have hδT_apply : ∀ u f, δT (u, f) = ((1 / 3 * u 0) • e₀, 0) := fun u f ↦ by
    change (1 / 3 : ℝ) • T (u, f) = _; rw [hT_apply, Prod.smul_mk, smul_zero, smul_smul]
  have hTH_δT : ∀ x : X, TH (δT x) = δT x := fun ⟨u, f⟩ ↦ by rw [hδT_apply, hTH_smul_e₀]
  have hδT_norm : ‖δT‖ = 1 / 3 := le_antisymm
    (δT.opNorm_le_bound (by positivity) fun ⟨u, f⟩ ↦ by
      rw [hδT_apply, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), norm_smul,
        Real.norm_eq_abs, he₀_norm, mul_one, abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (((Real.norm_eq_abs (u 0)).symm ▸
        PiLp.norm_apply_le u 0).trans (le_max_left ‖u‖ ‖f‖)) (by positivity))
    (by have hx₀ : ‖(e₀, (0 : C₀(ℕ, ℝ)))‖ = 1 := by
          rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), he₀_norm]
        have hle := δT.le_opNorm (e₀, (0 : C₀(ℕ, ℝ)))
        rwa [hδT_apply, he₀_012.1, mul_one, hx₀, mul_one, Prod.norm_def, norm_zero,
          max_eq_left (norm_nonneg _), norm_smul, he₀_norm, mul_one,
          Real.norm_of_nonneg (by positivity)] at hle)
  have hT_ne : T ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun f : X →L[ℝ] X ↦ (f (e₀, 0)).1 0) h; simp [hT_apply, he₀_012.1] at h1
  have hδT_ne : δT ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun f : X →L[ℝ] X ↦ (f (e₀, 0)).1 0) h; simp [hδT_apply, he₀_012.1] at h1
  have hTH_qa_range : IsQuasiAdditiveOn (T.range : Set X) TH := by
    rintro ⟨v, g⟩ z ⟨⟨u, f⟩, hz⟩; change T (u, f) = z at hz; rw [← hz, hT_apply]
    have hc : u 0 • e₀ ∈ Set.range BoundedHomogeneousMap.cubicProjectorFinThree := by
      rw [BoundedHomogeneousMap.range_cubicProjectorFinThree]
      exact Submodule.mem_span_singleton.mpr ⟨u 0, rfl⟩
    rw [Prod.mk_add_mk, add_zero, hTH_apply, hTH_apply, hTH_smul_e₀,
      BoundedHomogeneousMap.isQuasiLinearProjector_cubicProjectorFinThree.map_add_of_mem_range v hc,
      Prod.mk_add_mk, add_zero]
  have hTH_proj : IsQuasiLinearProjGenInv T TH := by
    rw [isQuasiLinearProjGenInv_iff_isQuasiLinearGenInv, isQuasiLinearGenInv_iff]
    refine ⟨fun x ↦ by rw [hTH_T x, hTT x], fun ⟨v, g⟩ ↦ ?_, hTH_qa_range⟩
    have hmem : BoundedHomogeneousMap.cubicProjectorFinThree v ∈
        (ℝ ∙ e₀ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) := by
      rw [← SetLike.mem_coe, ← BoundedHomogeneousMap.range_cubicProjectorFinThree]
      exact Set.mem_range_self v
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    rw [hTH_apply v g, ← hc, hT_smul_e₀, hTH_smul_e₀]
  have hTH_nonadd : ¬ ∀ y₁ y₂ : X, TH (y₁ + y₂) = TH y₁ + TH y₂ := fun hadd ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0)
      (congrArg Prod.fst (hadd (e₁, 0) (e₂, 0)))
    rw [Prod.fst_add, hTH_apply, hTH_apply, Prod.mk_add_mk, add_zero, hTH_apply] at h0
    classical
    rw [PiLp.add_apply, BoundedHomogeneousMap.cubicProjectorFinThree_apply,
      BoundedHomogeneousMap.cubicProjectorFinThree_apply,
      BoundedHomogeneousMap.cubicProjectorFinThree_apply] at h0
    simp [e₁, e₂, EuclideanSpace.single] at h0
  have hker_le : T.ker ≤ δT.ker := fun x hx ↦ by
    rw [LinearMap.mem_ker, coe_coe] at hx ⊢; change ((1 / 3 : ℝ) • T) x = 0
    rw [smul_apply, hx, smul_zero]
  have hrange_le : δT.range ≤ T.range := fun _ ⟨x, hx⟩ ↦
    ⟨(1 / 3 : ℝ) • x, by change T ((1 / 3 : ℝ) • x) = _; rw [map_smul]; exact hx⟩
  have hqa : IsQuasiAdditiveOn (Set.range δT) TH := hTH_qa_range.mono fun _ hx ↦ hrange_le hx
  have hcomp_eq : TH.comp (ofContinuousLinearMap δT) = ofContinuousLinearMap δT :=
    BoundedHomogeneousMap.ext fun x ↦ by simp only [BoundedHomogeneousMap.comp_apply,
      BoundedHomogeneousMap.ofContinuousLinearMap_apply, hTH_δT]
  have hcomp_norm : ‖TH.comp (ofContinuousLinearMap δT)‖ = 1 / 3 := by
    rw [hcomp_eq, BoundedHomogeneousMap.norm_ofContinuousLinearMap, hδT_norm]
  have hunit : IsUnit (idAddCompHomogeneous δT TH hqa) :=
    isUnit_idAddCompHomogeneous_of_norm_lt_one hqa (by linarith [hcomp_norm])
  have hstab : IsStableHomogeneousPerturbation (T + δT) TH := by
    rw [isStableHomogeneousPerturbation_iff]; intro x hx
    have hTbar : T + δT = (4 / 3 : ℝ) • T := ContinuousLinearMap.ext fun z ↦ by
      rw [add_apply, smul_apply]; change T z + (1 / 3 : ℝ) • T z = (4 / 3 : ℝ) • T z; module
    rw [hTbar, smul_apply] at hx ⊢; rwa [TH.map_smul, hTH_T x] at hx
  have hcc_bound : ∀ x : X, ‖(TH.comp (ofContinuousLinearMap δT)) x‖ ≤
      (1 / 2 : ℝ) * ‖x‖ + (0 : ℝ) * ‖idAddCompHomogeneous δT TH hqa x‖ := fun x ↦ by
    rw [zero_mul, add_zero]; exact ((TH.comp (ofContinuousLinearMap δT)).le_opNorm x).trans <|
      by rw [hcomp_norm]; exact mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg x)
  have hΦ_proj : IsQuasiLinearProjGenInv (T + δT) (perturbedHomogeneousInv δT TH hqa hunit) :=
    isQuasiLinearProjGenInv_perturbed_of_unit_and_stable hTH_proj hqa hunit hstab
  have hΦ_nonadd : ¬ ∀ y₁ y₂ : X, perturbedHomogeneousInv δT TH hqa hunit (y₁ + y₂) =
      perturbedHomogeneousInv δT TH hqa hunit y₁ +
        perturbedHomogeneousInv δT TH hqa hunit y₂ := fun hadd ↦ hTH_nonadd fun y₁ y₂ ↦ by
    have hA_Phi : ∀ y : X, idAddCompHomogeneous δT TH hqa
        (perturbedHomogeneousInv δT TH hqa hunit y) = TH y := fun y ↦ by
      rw [perturbedHomogeneousInv_eq_ringInverse_comp, BoundedHomogeneousMap.comp_apply,
        BoundedHomogeneousMap.ofContinuousLinearMap_apply]
      exact ContinuousLinearMap.apply_ringInverse_apply hunit (TH y)
    rw [← hA_Phi (y₁ + y₂), hadd y₁ y₂, map_add, hA_Phi y₁, hA_Phi y₂]
  exact ⟨hnot_fd, T, δT, TH, hqa, hunit, hT_apply, hTH_apply, rfl, hT_ne, hδT_ne, hTH_proj,
    hTH_nonadd, by rw [hcomp_norm]; norm_num, by rw [hcomp_norm]; norm_num, hker_le, hrange_le,
    hstab, hcc_bound, hΦ_proj, hΦ_nonadd⟩
end InfiniteDimWitness
end Papers.arxiv_1302_3965
end
