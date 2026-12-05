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

public import PaperLib.Analysis.Normed.HomogeneousOperator.Basic

/-!
# Perturbation Analysis of Bounded Homogeneous Generalized Inverses

This module formalizes bounded homogeneous and quasi-linear generalized inverses and their
perturbation theory following Jianbing Cao and Yifeng Xue (`arXiv:1302.3965v1`), over a
nontrivially normed field `𝕜` (specializing to `ℝ` and `[RCLike 𝕜]`).

## Main declarations (in `Papers.arxiv_1302_3965`)

- `IsHomogeneousGenInv`, `IsQuasiLinearGenInv`:
  bounded homogeneous and quasi-linear generalized inverses with evaluation, kernel, range,
  null-set, and nonzero lemmas.
- `idAddCompHomogeneous`, `idAddLinearComp`,
  `isInvertible_idAddLinearComp`,
  `perturbedHomogeneousInv`,
  `perturbedHomogeneousInv_eq_ringInverse_comp`,
  `range_perturbedHomogeneousInv`,
  `nullSet_perturbedHomogeneousInv`: perturbed endomorphisms, invertibility
  transfer, and explicit inverse `Φ = Th (I_Y + δT Th)⁻¹ = (I_X + Th δT)⁻¹ Th`.
- `IsStableHomogeneousPerturbation`,
  `ker_add_eq_image_ringInverse`,
  `range_add_eq_image_idAddLinearComp`,
  `homogeneousGenInv_perturbation_tfae`, and pairwise equivalences:
  stable perturbations, kernel/range formulas, and five-way equivalence.
- `isUnit_idAddCompHomogeneous_of_norm_lt_one`,
  `opNorm_ringInverse_idAddCompHomogeneous_le`,
  `opNorm_ringInverse_idAddCompHomogeneous_sub_id_le`,
  `isHomogeneousGenInv_perturbed_of_ker_le_or_range_le`:
  Neumann-series invertibility, quantitative bounds, and existence under `T.ker ≤ δT.ker` or
  `δT.range ≤ T.range`.

## Source correspondence

- `arXiv:1302.3965v1`:
  - `\label{maindef11.7}`: `Papers.arxiv_1302_3965.IsHomogeneousGenInv`,
    `Papers.arxiv_1302_3965.IsQuasiLinearGenInv`.
  - `\label{qlem2.8}`: `BoundedHomogeneousMap.isInvertible_id_add_comp_iff`.
  - `\label{qlem11.3}`: `Papers.arxiv_1302_3965.idAddCompHomogeneous`,
    `Papers.arxiv_1302_3965.idAddLinearComp`, `Papers.arxiv_1302_3965.isInvertible_idAddLinearComp`,
    `Papers.arxiv_1302_3965.perturbedHomogeneousInv`,
    `Papers.arxiv_1302_3965.perturbedHomogeneousInv_eq_ringInverse_comp`,
    `Papers.arxiv_1302_3965.range_perturbedHomogeneousInv`,
    `Papers.arxiv_1302_3965.nullSet_perturbedHomogeneousInv`.
  - Stable perturbation (lines 320–321): `Papers.arxiv_1302_3965.IsStableHomogeneousPerturbation`.
  - `\label{lem1.14}`: `Papers.arxiv_1302_3965.ker_add_eq_image_ringInverse`,
    `Papers.arxiv_1302_3965.range_add_eq_image_idAddLinearComp`.
  - `\label{mthm1.15}`: `Papers.arxiv_1302_3965.homogeneousGenInv_perturbation_tfae`,
    `Papers.arxiv_1302_3965.isHomogeneousGenInv_perturbedHomogeneousInv_iff_stable`,
    `Papers.arxiv_1302_3965.isHomogeneousGenInv_perturbedHomogeneousInv_iff_range`,
    `Papers.arxiv_1302_3965.isStableHomogeneousPerturbation_iff_range_add_eq`,
    `Papers.arxiv_1302_3965.isStableHomogeneousPerturbation_iff_image_ker`,
    `Papers.arxiv_1302_3965.isStableHomogeneousPerturbation_iff_preimage_ker_subset_range`.
  - `\label{corth3.6}`: `Papers.arxiv_1302_3965.isUnit_idAddCompHomogeneous_of_norm_lt_one`,
    `Papers.arxiv_1302_3965.opNorm_ringInverse_idAddCompHomogeneous_le`,
    `Papers.arxiv_1302_3965.opNorm_ringInverse_idAddCompHomogeneous_sub_id_le`,
    `Papers.arxiv_1302_3965.isHomogeneousGenInv_perturbed_of_ker_le_or_range_le`.
-/

@[expose] public section

namespace Papers.arxiv_1302_3965

open ContinuousLinearMap
open BoundedHomogeneousMap (ofContinuousLinearMap)

section SeminormedTheory

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-! ### Bounded homogeneous and quasi-linear generalized inverses -/

/-- A bounded degree-`1` homogeneous operator `Th : BoundedHomogeneousMap 𝕜 Y X` is a *bounded
homogeneous generalized inverse* of `T : X →L[𝕜] Y` if `T ∘ Th ∘ T = T` and `Th ∘ T ∘ Th = Th`. -/
def IsHomogeneousGenInv (T : X →L[𝕜] Y) (Th : BoundedHomogeneousMap 𝕜 Y X) : Prop :=
  ((ofContinuousLinearMap T).comp Th).comp (ofContinuousLinearMap T) = ofContinuousLinearMap T ∧
    (Th.comp (ofContinuousLinearMap T)).comp Th = Th

/-- Definitional unfolding of `IsHomogeneousGenInv`. -/
theorem isHomogeneousGenInv_def {T : X →L[𝕜] Y} {Th : BoundedHomogeneousMap 𝕜 Y X} :
    IsHomogeneousGenInv T Th ↔
      ((ofContinuousLinearMap T).comp Th).comp (ofContinuousLinearMap T) =
        ofContinuousLinearMap T ∧ (Th.comp (ofContinuousLinearMap T)).comp Th = Th :=
  Iff.rfl

/-- Pointwise characterization of a bounded homogeneous generalized inverse. -/
@[simp, grind =]
theorem isHomogeneousGenInv_iff {T : X →L[𝕜] Y} {Th : BoundedHomogeneousMap 𝕜 Y X} :
    IsHomogeneousGenInv T Th ↔
      (∀ x : X, T (Th (T x)) = T x) ∧ (∀ y : Y, Th (T (Th y)) = Th y) := by
  rw [isHomogeneousGenInv_def, BoundedHomogeneousMap.ext_iff, BoundedHomogeneousMap.ext_iff]
  simp only [BoundedHomogeneousMap.comp_apply, BoundedHomogeneousMap.ofContinuousLinearMap_apply]

namespace IsHomogeneousGenInv

/-- Inner generalized-inverse identity `T (Th (T x)) = T x`. -/
theorem apply_inner {T : X →L[𝕜] Y} {Th : BoundedHomogeneousMap 𝕜 Y X}
    (h : IsHomogeneousGenInv T Th) (x : X) : T (Th (T x)) = T x :=
  (isHomogeneousGenInv_iff.mp h).1 x

/-- Outer generalized-inverse identity `Th (T (Th y)) = Th y`. -/
theorem apply_outer {T : X →L[𝕜] Y} {Th : BoundedHomogeneousMap 𝕜 Y X}
    (h : IsHomogeneousGenInv T Th) (y : Y) : Th (T (Th y)) = Th y :=
  (isHomogeneousGenInv_iff.mp h).2 y

/-- The kernel of `T` equals the range of the bounded homogeneous projector `I_X - Th ∘ T`. -/
theorem ker_eq_range_id_sub {T : X →L[𝕜] Y} {Th : BoundedHomogeneousMap 𝕜 Y X}
    (h : IsHomogeneousGenInv T Th) :
    (T.ker : Set X) =
      Set.range (BoundedHomogeneousMap.id 𝕜 X - Th.comp (ofContinuousLinearMap T)) := by
  ext x
  simp only [SetLike.mem_coe, LinearMap.mem_ker, coe_coe, Set.mem_range,
    BoundedHomogeneousMap.sub_apply, BoundedHomogeneousMap.id_apply,
    BoundedHomogeneousMap.comp_apply, BoundedHomogeneousMap.ofContinuousLinearMap_apply]
  refine ⟨fun hx ↦ ⟨x, by simp [hx]⟩, ?_⟩
  rintro ⟨z, rfl⟩; rw [map_sub, h.apply_inner z, sub_self]

/-- The range of `T` equals the range of `T ∘ Th`. -/
theorem range_eq_range_comp {T : X →L[𝕜] Y} {Th : BoundedHomogeneousMap 𝕜 Y X}
    (h : IsHomogeneousGenInv T Th) :
    (T.range : Set Y) = Set.range ((ofContinuousLinearMap T).comp Th) := by
  ext y
  simp only [SetLike.mem_coe, LinearMap.mem_range, coe_coe, Set.mem_range,
    BoundedHomogeneousMap.comp_apply, BoundedHomogeneousMap.ofContinuousLinearMap_apply]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨T x, hx ▸ h.apply_inner x⟩, fun ⟨z, hz⟩ ↦ ⟨Th z, hz⟩⟩

/-- The range of `T` and the null set of `Th` intersect only at `0`. -/
theorem range_inter_nullSet {T : X →L[𝕜] Y} {Th : BoundedHomogeneousMap 𝕜 Y X}
    (h : IsHomogeneousGenInv T Th) : (T.range : Set Y) ∩ Th.nullSet = {0} := by
  ext y
  simp only [Set.mem_inter_iff, SetLike.mem_coe, LinearMap.mem_range, coe_coe,
    BoundedHomogeneousMap.mem_nullSet_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun hy ↦ hy ▸ ⟨⟨0, map_zero T⟩, Th.map_zero⟩⟩
  rintro ⟨⟨x, rfl⟩, hTh⟩; rw [← h.apply_inner x, hTh, map_zero]

/-- A nonzero operator cannot have `0` as a bounded homogeneous generalized inverse. -/
theorem ne_zero_of_ne_zero {T : X →L[𝕜] Y} {Th : BoundedHomogeneousMap 𝕜 Y X}
    (h : IsHomogeneousGenInv T Th) (hT : T ≠ 0) : Th ≠ 0 := by
  intro hTh; apply hT; ext x
  rw [← h.apply_inner x, hTh, BoundedHomogeneousMap.zero_apply, map_zero, zero_apply]

end IsHomogeneousGenInv

/-- The zero bounded homogeneous operator is a bounded homogeneous generalized inverse of `0`. -/
theorem isHomogeneousGenInv_zero :
    IsHomogeneousGenInv (0 : X →L[𝕜] Y) (0 : BoundedHomogeneousMap 𝕜 Y X) :=
  isHomogeneousGenInv_iff.mpr ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- A bounded homogeneous generalized inverse `Th` of `T` is a *bounded quasi-linear generalized
inverse* of `T` if `Th` is quasi-additive on `(T.range : Set Y)`. -/
def IsQuasiLinearGenInv (T : X →L[𝕜] Y) (Th : BoundedHomogeneousMap 𝕜 Y X) : Prop :=
  IsHomogeneousGenInv T Th ∧ IsQuasiAdditiveOn (T.range : Set Y) Th

/-- Definitional unfolding of `IsQuasiLinearGenInv`. -/
theorem isQuasiLinearGenInv_def {T : X →L[𝕜] Y} {Th : BoundedHomogeneousMap 𝕜 Y X} :
    IsQuasiLinearGenInv T Th ↔
      IsHomogeneousGenInv T Th ∧ IsQuasiAdditiveOn (T.range : Set Y) Th := Iff.rfl

/-- Pointwise characterization of a bounded quasi-linear generalized inverse. -/
@[simp, grind =]
theorem isQuasiLinearGenInv_iff {T : X →L[𝕜] Y} {Th : BoundedHomogeneousMap 𝕜 Y X} :
    IsQuasiLinearGenInv T Th ↔
      (∀ x : X, T (Th (T x)) = T x) ∧ (∀ y : Y, Th (T (Th y)) = Th y) ∧
        IsQuasiAdditiveOn (T.range : Set Y) Th := by
  rw [isQuasiLinearGenInv_def, isHomogeneousGenInv_iff, and_assoc]

namespace IsQuasiLinearGenInv

/-- Forget quasi-additivity on `T.range` to obtain a bounded homogeneous generalized inverse. -/
theorem isHomogeneousGenInv {T : X →L[𝕜] Y} {Th : BoundedHomogeneousMap 𝕜 Y X}
    (h : IsQuasiLinearGenInv T Th) : Papers.arxiv_1302_3965.IsHomogeneousGenInv T Th := h.1

/-- Extract quasi-additivity of `Th` on the range of `T`. -/
theorem isQuasiAdditiveOn_range {T : X →L[𝕜] Y} {Th : BoundedHomogeneousMap 𝕜 Y X}
    (h : IsQuasiLinearGenInv T Th) : IsQuasiAdditiveOn (T.range : Set Y) Th := h.2

end IsQuasiLinearGenInv

/-- The zero bounded homogeneous operator is a bounded quasi-linear generalized inverse of `0`. -/
theorem isQuasiLinearGenInv_zero :
    IsQuasiLinearGenInv (0 : X →L[𝕜] Y) (0 : BoundedHomogeneousMap 𝕜 Y X) :=
  ⟨isHomogeneousGenInv_zero, IsQuasiAdditiveOn.zero _⟩

/-! ### Perturbed endomorphisms and explicit inverse formula -/

/-- The bounded linear endomorphism `I_X + Th ∘ δT : X →L[𝕜] X` when `Th` is quasi-additive on
`Set.range δT`. -/
def idAddCompHomogeneous (δT : X →L[𝕜] Y) (Th : BoundedHomogeneousMap 𝕜 Y X)
    (hqa : IsQuasiAdditiveOn (Set.range δT) Th) : X →L[𝕜] X :=
  ContinuousLinearMap.id 𝕜 X + Th.compContinuousLinearMap δT hqa

/-- Definitional unfolding of `idAddCompHomogeneous`. -/
theorem idAddCompHomogeneous_def (δT : X →L[𝕜] Y) (Th : BoundedHomogeneousMap 𝕜 Y X)
    (hqa : IsQuasiAdditiveOn (Set.range δT) Th) :
    idAddCompHomogeneous δT Th hqa =
      ContinuousLinearMap.id 𝕜 X + Th.compContinuousLinearMap δT hqa := rfl

/-- Evaluation of `idAddCompHomogeneous δT Th hqa` at `x : X`. -/
@[simp, grind =]
theorem idAddCompHomogeneous_apply (δT : X →L[𝕜] Y) (Th : BoundedHomogeneousMap 𝕜 Y X)
    (hqa : IsQuasiAdditiveOn (Set.range δT) Th) (x : X) :
    idAddCompHomogeneous δT Th hqa x = x + Th (δT x) := rfl

/-- Embedding `idAddCompHomogeneous δT Th hqa` into `BoundedHomogeneousMap 𝕜 X X` recovers
`I_X + Th ∘ δT`. -/
@[simp]
theorem ofContinuousLinearMap_idAddCompHomogeneous (δT : X →L[𝕜] Y)
    (Th : BoundedHomogeneousMap 𝕜 Y X) (hqa : IsQuasiAdditiveOn (Set.range δT) Th) :
    ofContinuousLinearMap (idAddCompHomogeneous δT Th hqa) =
      BoundedHomogeneousMap.id 𝕜 X + Th.comp (ofContinuousLinearMap δT) := by
  rw [idAddCompHomogeneous_def, BoundedHomogeneousMap.ofContinuousLinearMap_add,
    BoundedHomogeneousMap.ofContinuousLinearMap_id,
    BoundedHomogeneousMap.ofContinuousLinearMap_compContinuousLinearMap]

/-- The bounded degree-`1` homogeneous endomorphism `I_Y + δT ∘ Th` on `Y`. -/
def idAddLinearComp (δT : X →L[𝕜] Y) (Th : BoundedHomogeneousMap 𝕜 Y X) :
    BoundedHomogeneousMap 𝕜 Y Y :=
  BoundedHomogeneousMap.id 𝕜 Y + (ofContinuousLinearMap δT).comp Th

/-- Definitional unfolding of `idAddLinearComp`. -/
theorem idAddLinearComp_def (δT : X →L[𝕜] Y) (Th : BoundedHomogeneousMap 𝕜 Y X) :
    idAddLinearComp δT Th =
      BoundedHomogeneousMap.id 𝕜 Y + (ofContinuousLinearMap δT).comp Th := rfl

/-- Evaluation of `idAddLinearComp δT Th` at `y : Y`. -/
@[simp, grind =]
theorem idAddLinearComp_apply (δT : X →L[𝕜] Y) (Th : BoundedHomogeneousMap 𝕜 Y X) (y : Y) :
    idAddLinearComp δT Th y = y + δT (Th y) := rfl

private lemma isQuasiAdditiveOn_ofContinuousLinearMap (δT : X →L[𝕜] Y)
    {Th : BoundedHomogeneousMap 𝕜 Y X} (hqa : IsQuasiAdditiveOn (Set.range δT) Th) :
    IsQuasiAdditiveOn (Set.range (ofContinuousLinearMap δT)) Th := by
  rw [BoundedHomogeneousMap.range_ofContinuousLinearMap, LinearMap.coe_range, coe_coe]
  exact hqa

private lemma ringInverse_apply_idAddComp {δT : X →L[𝕜] Y} {Th : BoundedHomogeneousMap 𝕜 Y X}
    {hqa : IsQuasiAdditiveOn (Set.range δT) Th} (hunit : IsUnit (idAddCompHomogeneous δT Th hqa))
    (x : X) :
    Ring.inverse (idAddCompHomogeneous δT Th hqa) (idAddCompHomogeneous δT Th hqa x) = x := by
  have h : (Ring.inverse (idAddCompHomogeneous δT Th hqa)).comp (idAddCompHomogeneous δT Th hqa) =
      ContinuousLinearMap.id 𝕜 X := by
    rw [← ContinuousLinearMap.mul_def, Ring.inverse_mul_cancel _ hunit, ContinuousLinearMap.one_def]
  exact DFunLike.congr_fun h x

private lemma idAddComp_apply_ringInverse {δT : X →L[𝕜] Y} {Th : BoundedHomogeneousMap 𝕜 Y X}
    {hqa : IsQuasiAdditiveOn (Set.range δT) Th} (hunit : IsUnit (idAddCompHomogeneous δT Th hqa))
    (x : X) :
    idAddCompHomogeneous δT Th hqa (Ring.inverse (idAddCompHomogeneous δT Th hqa) x) = x := by
  have h : (idAddCompHomogeneous δT Th hqa).comp (Ring.inverse (idAddCompHomogeneous δT Th hqa)) =
      ContinuousLinearMap.id 𝕜 X := by
    rw [← ContinuousLinearMap.mul_def, Ring.mul_inverse_cancel _ hunit, ContinuousLinearMap.one_def]
  exact DFunLike.congr_fun h x

/-- When `Th` is quasi-additive on `Set.range δT` and `I_X + Th ∘ δT` is a unit in `X →L[𝕜] X`,
`I_Y + δT ∘ Th` is invertible in `BoundedHomogeneousMap 𝕜 Y Y`. -/
theorem isInvertible_idAddLinearComp {δT : X →L[𝕜] Y} {Th : BoundedHomogeneousMap 𝕜 Y X}
    (hqa : IsQuasiAdditiveOn (Set.range δT) Th) (hunit : IsUnit (idAddCompHomogeneous δT Th hqa)) :
    (idAddLinearComp δT Th).IsInvertible := by
  have hX : (BoundedHomogeneousMap.id 𝕜 X + Th.comp (ofContinuousLinearMap δT)).IsInvertible := by
    rw [← ofContinuousLinearMap_idAddCompHomogeneous δT Th hqa]
    exact BoundedHomogeneousMap.isInvertible_ofContinuousLinearMap_of_isUnit hunit
  rw [idAddLinearComp_def]
  have hδT : IsQuasiAdditiveOn (Set.range Th) (ofContinuousLinearMap δT) := fun x z _ ↦ by
    simp only [BoundedHomogeneousMap.ofContinuousLinearMap_apply, map_add]
  exact (BoundedHomogeneousMap.isInvertible_id_add_comp_iff hδT
    (isQuasiAdditiveOn_ofContinuousLinearMap δT hqa)).mpr hX

/-- The candidate perturbed bounded homogeneous generalized inverse
`Φ = Th ∘ (I_Y + δT ∘ Th)⁻¹ : BoundedHomogeneousMap 𝕜 Y X`. -/
noncomputable def perturbedHomogeneousInv (δT : X →L[𝕜] Y) (Th : BoundedHomogeneousMap 𝕜 Y X)
    (hqa : IsQuasiAdditiveOn (Set.range δT) Th)
    (hunit : IsUnit (idAddCompHomogeneous δT Th hqa)) : BoundedHomogeneousMap 𝕜 Y X :=
  Th.comp (isInvertible_idAddLinearComp hqa hunit).inv

/-- Definitional unfolding of `ContinuousLinearMap.perturbedHomogeneousInv`. -/
theorem perturbedHomogeneousInv_def (δT : X →L[𝕜] Y) (Th : BoundedHomogeneousMap 𝕜 Y X)
    (hqa : IsQuasiAdditiveOn (Set.range δT) Th) (hunit : IsUnit (idAddCompHomogeneous δT Th hqa)) :
    perturbedHomogeneousInv δT Th hqa hunit =
      Th.comp (isInvertible_idAddLinearComp hqa hunit).inv := rfl

/-- Evaluation of `perturbedHomogeneousInv δT Th hqa hunit` at `y : Y`. -/
@[simp, grind =]
theorem perturbedHomogeneousInv_apply (δT : X →L[𝕜] Y) (Th : BoundedHomogeneousMap 𝕜 Y X)
    (hqa : IsQuasiAdditiveOn (Set.range δT) Th)
    (hunit : IsUnit (idAddCompHomogeneous δT Th hqa)) (y : Y) :
    perturbedHomogeneousInv δT Th hqa hunit y =
      Th ((isInvertible_idAddLinearComp hqa hunit).inv y) := rfl

/-- Intertwining identity `Th ∘ (I_Y + δT ∘ Th)⁻¹ = (I_X + Th ∘ δT)⁻¹ ∘ Th`. -/
theorem perturbedHomogeneousInv_eq_ringInverse_comp (δT : X →L[𝕜] Y)
    (Th : BoundedHomogeneousMap 𝕜 Y X) (hqa : IsQuasiAdditiveOn (Set.range δT) Th)
    (hunit : IsUnit (idAddCompHomogeneous δT Th hqa)) :
    perturbedHomogeneousInv δT Th hqa hunit =
      (ofContinuousLinearMap (Ring.inverse (idAddCompHomogeneous δT Th hqa))).comp Th := by
  have hX0 := BoundedHomogeneousMap.isInvertible_ofContinuousLinearMap_of_isUnit hunit
  have hX : (BoundedHomogeneousMap.id 𝕜 X + Th.comp (ofContinuousLinearMap δT)).IsInvertible := by
    rwa [← ofContinuousLinearMap_idAddCompHomogeneous δT Th hqa]
  have hinter := BoundedHomogeneousMap.comp_inv_id_add_comp_eq_inv_id_add_comp_comp
    (isQuasiAdditiveOn_ofContinuousLinearMap δT hqa) (isInvertible_idAddLinearComp hqa hunit) hX
  have hinv_eq : hX.inv =
      ofContinuousLinearMap (Ring.inverse (idAddCompHomogeneous δT Th hqa)) := by
    rw [← BoundedHomogeneousMap.inv_ofContinuousLinearMap_eq_ringInverse hunit]
    refine hX.inv_unique ?_
    rw [← ofContinuousLinearMap_idAddCompHomogeneous δT Th hqa]
    exact ⟨BoundedHomogeneousMap.IsInvertible.comp_inv hX0,
      BoundedHomogeneousMap.IsInvertible.inv_comp hX0⟩
  simpa [perturbedHomogeneousInv_def, idAddLinearComp_def, hinv_eq]
    using hinter

/-- The perturbed operator `Φ = Th ∘ (I_Y + δT ∘ Th)⁻¹` has the same range as `Th`. -/
@[simp]
theorem range_perturbedHomogeneousInv (δT : X →L[𝕜] Y) (Th : BoundedHomogeneousMap 𝕜 Y X)
    (hqa : IsQuasiAdditiveOn (Set.range δT) Th) (hunit : IsUnit (idAddCompHomogeneous δT Th hqa)) :
    Set.range (perturbedHomogeneousInv δT Th hqa hunit) = Set.range Th := by
  have hinv := isInvertible_idAddLinearComp hqa hunit
  ext x; refine ⟨fun ⟨y, hy⟩ ↦ ⟨hinv.inv y, hy⟩, fun ⟨y, hy⟩ ↦ ⟨idAddLinearComp δT Th y, ?_⟩⟩
  rw [perturbedHomogeneousInv_apply, hinv.inv_apply, hy]

/-- The perturbed operator `Φ = Th ∘ (I_Y + δT ∘ Th)⁻¹` has the same null set as `Th`. -/
@[simp]
theorem nullSet_perturbedHomogeneousInv (δT : X →L[𝕜] Y) (Th : BoundedHomogeneousMap 𝕜 Y X)
    (hqa : IsQuasiAdditiveOn (Set.range δT) Th) (hunit : IsUnit (idAddCompHomogeneous δT Th hqa)) :
    (perturbedHomogeneousInv δT Th hqa hunit).nullSet = Th.nullSet := by
  ext y
  rw [BoundedHomogeneousMap.mem_nullSet_iff, BoundedHomogeneousMap.mem_nullSet_iff,
    perturbedHomogeneousInv_eq_ringInverse_comp]
  simp only [BoundedHomogeneousMap.comp_apply, BoundedHomogeneousMap.ofContinuousLinearMap_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  calc Th y
      = idAddCompHomogeneous δT Th hqa (Ring.inverse (idAddCompHomogeneous δT Th hqa) (Th y)) :=
        (idAddComp_apply_ringInverse hunit (Th y)).symm
    _ = 0 := by simp [h]

/-! ### Stable perturbations, kernel/range formulas, and main equivalence -/

/-- A bounded linear operator `Tbar : X →L[𝕜] Y` is a *stable perturbation* with respect to
`Th : BoundedHomogeneousMap 𝕜 Y X` if `(Tbar.range : Set Y) ∩ Th.nullSet = {0}`. -/
def IsStableHomogeneousPerturbation (Tbar : X →L[𝕜] Y) (Th : BoundedHomogeneousMap 𝕜 Y X) : Prop :=
  (Tbar.range : Set Y) ∩ Th.nullSet = {0}

/-- Definitional unfolding of `IsStableHomogeneousPerturbation`. -/
theorem isStableHomogeneousPerturbation_def {Tbar : X →L[𝕜] Y} {Th : BoundedHomogeneousMap 𝕜 Y X} :
    IsStableHomogeneousPerturbation Tbar Th ↔ (Tbar.range : Set Y) ∩ Th.nullSet = {0} := Iff.rfl

/-- Pointwise characterization of a stable perturbation with respect to `Th`. -/
@[simp, grind =]
theorem isStableHomogeneousPerturbation_iff {Tbar : X →L[𝕜] Y}
    {Th : BoundedHomogeneousMap 𝕜 Y X} :
    IsStableHomogeneousPerturbation Tbar Th ↔ ∀ x : X, Th (Tbar x) = 0 → Tbar x = 0 := by
  rw [isStableHomogeneousPerturbation_def, Set.ext_iff]
  simp only [Set.mem_inter_iff, SetLike.mem_coe, LinearMap.mem_range, coe_coe,
    BoundedHomogeneousMap.mem_nullSet_iff, Set.mem_singleton_iff]
  refine ⟨fun h x hx ↦ (h (Tbar x)).mp ⟨⟨x, rfl⟩, hx⟩, fun h y ↦ ?_⟩
  exact ⟨fun ⟨⟨x, hx⟩, hTh⟩ ↦ hx ▸ h x (hx ▸ hTh),
    fun hy ↦ hy ▸ ⟨⟨0, map_zero Tbar⟩, Th.map_zero⟩⟩

private lemma map_add_of_quasiAdditive {T δT : X →L[𝕜] Y} {Th : BoundedHomogeneousMap 𝕜 Y X}
    (hqa : IsQuasiAdditiveOn (Set.range δT) Th) (x : X) :
    Th ((T + δT) x) = Th (T x) + Th (δT x) := hqa (T x) (δT x) (Set.mem_range_self x)

private lemma idAddComp_sub_map_add (T : X →L[𝕜] Y) {δT : X →L[𝕜] Y}
    {Th : BoundedHomogeneousMap 𝕜 Y X} (hqa : IsQuasiAdditiveOn (Set.range δT) Th) (x : X) :
    idAddCompHomogeneous δT Th hqa x - Th ((T + δT) x) = x - Th (T x) := by
  rw [idAddCompHomogeneous_apply, map_add_of_quasiAdditive hqa x]; abel

private lemma idAddComp_mem_ker_of_mem_ker_add {T δT : X →L[𝕜] Y}
    {Th : BoundedHomogeneousMap 𝕜 Y X} (hT : IsHomogeneousGenInv T Th)
    (hqa : IsQuasiAdditiveOn (Set.range δT) Th) {x : X} (hx : x ∈ (T + δT).ker) :
    idAddCompHomogeneous δT Th hqa x ∈ T.ker := by
  rw [LinearMap.mem_ker, coe_coe]
  have hxbar : (T + δT) x = 0 := hx
  have hsub := idAddComp_sub_map_add T hqa x
  rw [hxbar, Th.map_zero, sub_zero] at hsub
  rw [hsub, map_sub, hT.apply_inner x, sub_self]

private lemma idAddLinearComp_map_eq {T δT : X →L[𝕜] Y} {Th : BoundedHomogeneousMap 𝕜 Y X}
    (hT : IsHomogeneousGenInv T Th) (x : X) :
    idAddLinearComp δT Th (T x) = (T + δT) (Th (T x)) := by
  rw [idAddLinearComp_apply, add_apply, hT.apply_inner x]

private lemma image_idAddLinearComp_subset_range_add {T δT : X →L[𝕜] Y}
    {Th : BoundedHomogeneousMap 𝕜 Y X} (hT : IsHomogeneousGenInv T Th) :
    idAddLinearComp δT Th '' (T.range : Set Y) ⊆ ((T + δT).range : Set Y) := by
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨Th (T x), (idAddLinearComp_map_eq hT x).symm⟩

private lemma phi_comp_add_comp_phi {T δT : X →L[𝕜] Y} {Th : BoundedHomogeneousMap 𝕜 Y X}
    (hT : IsHomogeneousGenInv T Th) (hqa : IsQuasiAdditiveOn (Set.range δT) Th)
    (hunit : IsUnit (idAddCompHomogeneous δT Th hqa)) (y : Y) :
    (perturbedHomogeneousInv δT Th hqa hunit)
      ((T + δT) (perturbedHomogeneousInv δT Th hqa hunit y)) =
      perturbedHomogeneousInv δT Th hqa hunit y := by
  set Binv := (isInvertible_idAddLinearComp hqa hunit).inv
  change perturbedHomogeneousInv δT Th hqa hunit ((T + δT) (Th (Binv y))) = Th (Binv y)
  have hinner : Th ((T + δT) (Th (Binv y))) = idAddCompHomogeneous δT Th hqa (Th (Binv y)) := by
    rw [map_add_of_quasiAdditive hqa, hT.apply_outer, idAddCompHomogeneous_apply]
  have hPhi : perturbedHomogeneousInv δT Th hqa hunit ((T + δT) (Th (Binv y))) =
      Ring.inverse (idAddCompHomogeneous δT Th hqa) (Th ((T + δT) (Th (Binv y)))) := by
    rw [perturbedHomogeneousInv_eq_ringInverse_comp]; rfl
  rw [hPhi, hinner, ringInverse_apply_idAddComp hunit]

private lemma mem_ker_add_of_ringInverse_mem_ker {T δT : X →L[𝕜] Y}
    {Th : BoundedHomogeneousMap 𝕜 Y X} (hT : IsHomogeneousGenInv T Th)
    (hqa : IsQuasiAdditiveOn (Set.range δT) Th) (hunit : IsUnit (idAddCompHomogeneous δT Th hqa))
    (hstab : IsStableHomogeneousPerturbation (T + δT) Th) {u : X} (hu : u ∈ T.ker) :
    Ring.inverse (idAddCompHomogeneous δT Th hqa) u ∈ (T + δT).ker := by
  set z := Ring.inverse (idAddCompHomogeneous δT Th hqa) u
  have hTu : T u = 0 := hu
  have hz_eq : z + Th (δT z) = u := by
    simpa [idAddCompHomogeneous_apply] using idAddComp_apply_ringInverse hunit u
  have hTz : T z + T (Th (δT z)) = 0 := by have h1 := congrArg T hz_eq; rwa [map_add, hTu] at h1
  have hTz_eq : T z = T (-Th (δT z)) := by rw [map_neg]; exact eq_neg_of_add_eq_zero_left hTz
  have hThTz : Th (T z) = -Th (δT z) := by
    calc Th (T z) = Th (T (-Th (δT z))) := congrArg Th hTz_eq
      _ = Th (T (Th (-δT z))) := by rw [Th.map_neg]
      _ = Th (-δT z) := hT.apply_outer (-δT z)
      _ = -Th (δT z) := Th.map_neg (δT z)
  have hTh_bar : Th ((T + δT) z) = 0 := by
    rw [map_add_of_quasiAdditive hqa z, hThTz, neg_add_cancel]
  exact LinearMap.mem_ker.mpr (isStableHomogeneousPerturbation_iff.mp hstab z hTh_bar)

/-- Under a stable perturbation `T + δT`, `(T + δT).ker = (I_X + Th ∘ δT)⁻¹ '' T.ker`. -/
theorem ker_add_eq_image_ringInverse {T δT : X →L[𝕜] Y} {Th : BoundedHomogeneousMap 𝕜 Y X}
    (hT : IsHomogeneousGenInv T Th) (hqa : IsQuasiAdditiveOn (Set.range δT) Th)
    (hunit : IsUnit (idAddCompHomogeneous δT Th hqa))
    (hstab : IsStableHomogeneousPerturbation (T + δT) Th) :
    ((T + δT).ker : Set X) =
      ⇑(Ring.inverse (idAddCompHomogeneous δT Th hqa)) '' (T.ker : Set X) := by
  ext x; rw [SetLike.mem_coe, Set.mem_image]
  refine ⟨fun hx ↦ ⟨_, idAddComp_mem_ker_of_mem_ker_add hT hqa hx,
    ringInverse_apply_idAddComp hunit x⟩, ?_⟩
  rintro ⟨u, hu, rfl⟩; exact mem_ker_add_of_ringInverse_mem_ker hT hqa hunit hstab hu

/-- Under a stable perturbation `T + δT`, `(T + δT).range = (I_Y + δT ∘ Th) '' T.range`. -/
theorem range_add_eq_image_idAddLinearComp {T δT : X →L[𝕜] Y} {Th : BoundedHomogeneousMap 𝕜 Y X}
    (hT : IsHomogeneousGenInv T Th) (hqa : IsQuasiAdditiveOn (Set.range δT) Th)
    (hunit : IsUnit (idAddCompHomogeneous δT Th hqa))
    (hstab : IsStableHomogeneousPerturbation (T + δT) Th) :
    ((T + δT).range : Set Y) = idAddLinearComp δT Th '' (T.range : Set Y) := by
  refine Set.Subset.antisymm ?_ (image_idAddLinearComp_subset_range_add hT)
  rintro _ ⟨x, rfl⟩
  set B := idAddLinearComp δT Th; set hB := isInvertible_idAddLinearComp hqa hunit
  set v := hB.inv ((T + δT) x)
  have hu_ker : x - Th (T x) ∈ T.ker := by
    rw [LinearMap.mem_ker, coe_coe, map_sub, hT.apply_inner x, sub_self]
  have hz_ker := mem_ker_add_of_ringInverse_mem_ker hT hqa hunit hstab hu_ker
  have hz_eq : Ring.inverse (idAddCompHomogeneous δT Th hqa) (x - Th (T x)) = x - Th v := by
    rw [← idAddComp_sub_map_add T hqa x, map_sub, ringInverse_apply_idAddComp hunit x]
    have hphi : Ring.inverse (idAddCompHomogeneous δT Th hqa) (Th ((T + δT) x)) = Th v :=
      (DFunLike.congr_fun (perturbedHomogeneousInv_eq_ringInverse_comp δT Th hqa hunit)
        ((T + δT) x)).symm
    rw [hphi]
  have hTbar_eq : (T + δT) x = (T + δT) (Th v) := by
    have h0 : (T + δT) (x - Th v) = 0 := by rw [← hz_eq]; exact hz_ker
    rwa [map_sub, sub_eq_zero] at h0
  have hv_mem : v ∈ (T.range : Set Y) := by
    have hBv : B v = (T + δT) x := hB.apply_inv ((T + δT) x)
    rw [hTbar_eq, idAddLinearComp_apply, add_apply] at hBv
    exact ⟨Th v, (add_right_cancel hBv).symm⟩
  exact ⟨v, hv_mem, hB.apply_inv ((T + δT) x)⟩

/-- Five-way equivalence characterizing when `Φ = Th ∘ (I_Y + δT ∘ Th)⁻¹` is a bounded homogeneous
generalized inverse of `T + δT`, assuming `Th` is quasi-additive on `Set.range δT` and
`I_X + Th ∘ δT` is a unit. -/
theorem homogeneousGenInv_perturbation_tfae {T δT : X →L[𝕜] Y}
    {Th : BoundedHomogeneousMap 𝕜 Y X} (hT : IsHomogeneousGenInv T Th)
    (hqa : IsQuasiAdditiveOn (Set.range δT) Th) (hunit : IsUnit (idAddCompHomogeneous δT Th hqa)) :
    List.TFAE
      [ IsHomogeneousGenInv (T + δT) (perturbedHomogeneousInv δT Th hqa hunit),
        IsStableHomogeneousPerturbation (T + δT) Th,
        ((T + δT).range : Set Y) = idAddLinearComp δT Th '' (T.range : Set Y),
        (idAddCompHomogeneous δT Th hqa) '' ((T + δT).ker : Set X) = (T.ker : Set X),
        (isInvertible_idAddLinearComp hqa hunit).inv '' ((T + δT) '' (T.ker : Set X)) ⊆
          (T.range : Set Y) ] := by
  set A := idAddCompHomogeneous δT Th hqa; set B := idAddLinearComp δT Th
  set hB := isInvertible_idAddLinearComp hqa hunit
  tfae_have 3 → 5 := by
    rintro h3 _ ⟨_, ⟨u, _, rfl⟩, rfl⟩
    have hmem : (T + δT) u ∈ B '' (T.range : Set Y) := by rw [← h3]; exact ⟨u, rfl⟩
    obtain ⟨v, hv, hBv⟩ := hmem; rwa [← hBv, hB.inv_apply]
  tfae_have 5 → 4 := by
    intro h5; ext u; rw [SetLike.mem_coe, Set.mem_image]; constructor
    · rintro ⟨x, hx, rfl⟩; exact idAddComp_mem_ker_of_mem_ker_add hT hqa hx
    · intro hu; have hTu : T u = 0 := hu
      obtain ⟨z, hz⟩ := h5 ⟨(T + δT) u, ⟨u, hu, rfl⟩, rfl⟩
      have hTbar_u : (T + δT) u = (T + δT) (Th (T z)) := by
        calc (T + δT) u = B (hB.inv ((T + δT) u)) := (hB.apply_inv _).symm
          _ = B (T z) := congrArg B hz.symm
          _ = (T + δT) (Th (T z)) := idAddLinearComp_map_eq hT z
      let x := u - Th (T z)
      have hx_ker : x ∈ (T + δT).ker := by
        rw [LinearMap.mem_ker, coe_coe, map_sub, hTbar_u, sub_self]
      have hTx : T x = -T z := by rw [map_sub, hTu, hT.apply_inner z, zero_sub]
      have hAx : A x = u := by
        have hxbar : (T + δT) x = 0 := hx_ker
        have hsub := idAddComp_sub_map_add T hqa x
        rw [hxbar, Th.map_zero, sub_zero] at hsub; rw [hsub, hTx, Th.map_neg]; dsimp only [x]; abel
      exact ⟨x, hx_ker, hAx⟩
  tfae_have 4 → 2 := by
    intro h4; rw [isStableHomogeneousPerturbation_iff]; intro x hTh
    have hTh_neg : Th (δT x) = -Th (T x) :=
      eq_neg_of_add_eq_zero_right ((map_add_of_quasiAdditive hqa x).symm.trans hTh)
    have hAx_ker : A x ∈ (T.ker : Set X) := by
      rw [SetLike.mem_coe, LinearMap.mem_ker, coe_coe, idAddCompHomogeneous_apply,
        map_add, hTh_neg, map_neg, hT.apply_inner x, add_neg_cancel]
    rw [← h4] at hAx_ker; obtain ⟨x', hx', hAx'⟩ := hAx_ker
    have hxx' : x = x' := by
      calc x = Ring.inverse A (A x) := (ringInverse_apply_idAddComp hunit x).symm
        _ = Ring.inverse A (A x') := by rw [hAx']
        _ = x' := ringInverse_apply_idAddComp hunit x'
    exact hxx' ▸ LinearMap.mem_ker.mp hx'
  tfae_have 2 → 3 := range_add_eq_image_idAddLinearComp hT hqa hunit
  tfae_have 3 → 1 := by
    intro h3; rw [isHomogeneousGenInv_iff]; refine ⟨fun x ↦ ?_, phi_comp_add_comp_phi hT hqa hunit⟩
    have hmem : (T + δT) x ∈ B '' (T.range : Set Y) := by rw [← h3]; exact ⟨x, rfl⟩
    obtain ⟨_, ⟨z, rfl⟩, hBz⟩ := hmem
    have hBinv : hB.inv ((T + δT) x) = T z := (congrArg hB.inv hBz.symm).trans (hB.inv_apply (T z))
    change (T + δT) (Th (hB.inv ((T + δT) x))) = (T + δT) x
    rw [hBinv, ← idAddLinearComp_map_eq hT z]; exact hBz
  tfae_have 1 → 3 := by
    intro h1; refine Set.Subset.antisymm ?_ (image_idAddLinearComp_subset_range_add hT)
    rintro _ ⟨x, rfl⟩
    have hv : B (hB.inv ((T + δT) x)) = (T + δT) (Th (hB.inv ((T + δT) x))) :=
      (hB.apply_inv _).trans (h1.apply_inner x).symm
    rw [idAddLinearComp_apply, add_apply, add_apply] at hv
    exact ⟨hB.inv ((T + δT) x), ⟨Th (hB.inv ((T + δT) x)), (add_right_cancel hv).symm⟩,
      hB.apply_inv _⟩
  tfae_finish

/-- Equivalence between `Φ` being a bounded homogeneous generalized inverse of `T + δT` and
`T + δT` being a stable perturbation with respect to `Th`. -/
theorem isHomogeneousGenInv_perturbedHomogeneousInv_iff_stable {T δT : X →L[𝕜] Y}
    {Th : BoundedHomogeneousMap 𝕜 Y X} (hT : IsHomogeneousGenInv T Th)
    (hqa : IsQuasiAdditiveOn (Set.range δT) Th) (hunit : IsUnit (idAddCompHomogeneous δT Th hqa)) :
    IsHomogeneousGenInv (T + δT) (perturbedHomogeneousInv δT Th hqa hunit) ↔
      IsStableHomogeneousPerturbation (T + δT) Th :=
  (homogeneousGenInv_perturbation_tfae hT hqa hunit).out 1 2

/-- Equivalence between `Φ` being a bounded homogeneous generalized inverse of `T + δT` and
`(T + δT).range = (I_Y + δT ∘ Th) '' T.range`. -/
theorem isHomogeneousGenInv_perturbedHomogeneousInv_iff_range {T δT : X →L[𝕜] Y}
    {Th : BoundedHomogeneousMap 𝕜 Y X} (hT : IsHomogeneousGenInv T Th)
    (hqa : IsQuasiAdditiveOn (Set.range δT) Th) (hunit : IsUnit (idAddCompHomogeneous δT Th hqa)) :
    IsHomogeneousGenInv (T + δT) (perturbedHomogeneousInv δT Th hqa hunit) ↔
      ((T + δT).range : Set Y) = idAddLinearComp δT Th '' (T.range : Set Y) :=
  (homogeneousGenInv_perturbation_tfae hT hqa hunit).out 1 3

/-- Equivalence between stability of `T + δT` and `(T + δT).range = (I_Y + δT ∘ Th) '' T.range`. -/
theorem isStableHomogeneousPerturbation_iff_range_add_eq {T δT : X →L[𝕜] Y}
    {Th : BoundedHomogeneousMap 𝕜 Y X} (hT : IsHomogeneousGenInv T Th)
    (hqa : IsQuasiAdditiveOn (Set.range δT) Th) (hunit : IsUnit (idAddCompHomogeneous δT Th hqa)) :
    IsStableHomogeneousPerturbation (T + δT) Th ↔
      ((T + δT).range : Set Y) = idAddLinearComp δT Th '' (T.range : Set Y) :=
  (homogeneousGenInv_perturbation_tfae hT hqa hunit).out 2 3

/-- Equivalence between stability of `T + δT` and `(I_X + Th ∘ δT) '' (T + δT).ker = T.ker`. -/
theorem isStableHomogeneousPerturbation_iff_image_ker {T δT : X →L[𝕜] Y}
    {Th : BoundedHomogeneousMap 𝕜 Y X} (hT : IsHomogeneousGenInv T Th)
    (hqa : IsQuasiAdditiveOn (Set.range δT) Th) (hunit : IsUnit (idAddCompHomogeneous δT Th hqa)) :
    IsStableHomogeneousPerturbation (T + δT) Th ↔
      (idAddCompHomogeneous δT Th hqa) '' ((T + δT).ker : Set X) = (T.ker : Set X) :=
  (homogeneousGenInv_perturbation_tfae hT hqa hunit).out 2 4

/-- Equivalence between stability of `T + δT` and
`(I_Y + δT ∘ Th)⁻¹ '' ((T + δT) '' T.ker) ⊆ T.range`. -/
theorem isStableHomogeneousPerturbation_iff_preimage_ker_subset_range {T δT : X →L[𝕜] Y}
    {Th : BoundedHomogeneousMap 𝕜 Y X} (hT : IsHomogeneousGenInv T Th)
    (hqa : IsQuasiAdditiveOn (Set.range δT) Th) (hunit : IsUnit (idAddCompHomogeneous δT Th hqa)) :
    IsStableHomogeneousPerturbation (T + δT) Th ↔
      (isInvertible_idAddLinearComp hqa hunit).inv '' ((T + δT) '' (T.ker : Set X)) ⊆
        (T.range : Set Y) :=
  (homogeneousGenInv_perturbation_tfae hT hqa hunit).out 2 5

end SeminormedTheory

/-! ### Neumann-series invertibility and quantitative perturbation bounds -/

section BanachPerturbation

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

omit [CompleteSpace X] in
private lemma idAddCompHomogeneous_eq_one_sub (δT : X →L[𝕜] Y)
    (Th : BoundedHomogeneousMap 𝕜 Y X) (hqa : IsQuasiAdditiveOn (Set.range δT) Th) :
    idAddCompHomogeneous δT Th hqa = 1 - (-Th.compContinuousLinearMap δT hqa) := by
  rw [idAddCompHomogeneous_def, ContinuousLinearMap.one_def, sub_neg_eq_add]

/-- Over a Banach space `X`, if `‖Th ∘ δT‖ < 1` and `Th` is quasi-additive on `Set.range δT`,
then `I_X + Th ∘ δT` is a unit in `X →L[𝕜] X`. -/
theorem isUnit_idAddCompHomogeneous_of_norm_lt_one {δT : X →L[𝕜] Y}
    {Th : BoundedHomogeneousMap 𝕜 Y X} (hqa : IsQuasiAdditiveOn (Set.range δT) Th)
    (hnorm : ‖Th.comp (ofContinuousLinearMap δT)‖ < 1) :
    IsUnit (idAddCompHomogeneous δT Th hqa) := by
  rw [idAddCompHomogeneous_eq_one_sub]
  exact IsUnit.one_sub_of_norm_lt_one
    (by rwa [norm_neg, BoundedHomogeneousMap.norm_compContinuousLinearMap])

/-- Quantitative Neumann bound `‖(I_X + Th ∘ δT)⁻¹‖ ≤ 1 / (1 - ‖Th ∘ δT‖)`, valid for all
Banach spaces `X` (both subsingleton and nontrivial). -/
theorem opNorm_ringInverse_idAddCompHomogeneous_le {δT : X →L[𝕜] Y}
    {Th : BoundedHomogeneousMap 𝕜 Y X} (hqa : IsQuasiAdditiveOn (Set.range δT) Th)
    (hnorm : ‖Th.comp (ofContinuousLinearMap δT)‖ < 1) :
    ‖Ring.inverse (idAddCompHomogeneous δT Th hqa)‖ ≤
      1 / (1 - ‖Th.comp (ofContinuousLinearMap δT)‖) := by
  set L := Th.compContinuousLinearMap δT hqa
  have hL : ‖-L‖ < 1 := by rwa [norm_neg, BoundedHomogeneousMap.norm_compContinuousLinearMap]
  have hsub_pos : 0 < 1 - ‖Th.comp (ofContinuousLinearMap δT)‖ := sub_pos.mpr hnorm
  rcases subsingleton_or_nontrivial X with hX | hX
  · have hzero : Ring.inverse (idAddCompHomogeneous δT Th hqa) = 0 := Subsingleton.elim _ _
    rw [hzero, norm_zero]; positivity
  · rw [idAddCompHomogeneous_eq_one_sub, ← geom_series_eq_inverse (-L) hL]
    refine (tsum_geometric_le_of_norm_lt_one (-L) hL).trans_eq ?_
    have hone : ‖(1 : X →L[𝕜] X)‖ = 1 := by
      rw [ContinuousLinearMap.one_def, ContinuousLinearMap.norm_id]
    rw [hone, sub_self, zero_add, norm_neg, BoundedHomogeneousMap.norm_compContinuousLinearMap,
      one_div]

/-- Quantitative Neumann perturbation bound
`‖(I_X + Th ∘ δT)⁻¹ - I_X‖ ≤ ‖Th ∘ δT‖ / (1 - ‖Th ∘ δT‖)`, valid for all Banach spaces `X`. -/
theorem opNorm_ringInverse_idAddCompHomogeneous_sub_id_le {δT : X →L[𝕜] Y}
    {Th : BoundedHomogeneousMap 𝕜 Y X} (hqa : IsQuasiAdditiveOn (Set.range δT) Th)
    (hnorm : ‖Th.comp (ofContinuousLinearMap δT)‖ < 1) :
    ‖Ring.inverse (idAddCompHomogeneous δT Th hqa) - ContinuousLinearMap.id 𝕜 X‖ ≤
      ‖Th.comp (ofContinuousLinearMap δT)‖ / (1 - ‖Th.comp (ofContinuousLinearMap δT)‖) := by
  set A := idAddCompHomogeneous δT Th hqa; set L := Th.compContinuousLinearMap δT hqa
  have hunit : IsUnit A := isUnit_idAddCompHomogeneous_of_norm_lt_one hqa hnorm
  have hdiff : Ring.inverse A - ContinuousLinearMap.id 𝕜 X = -(Ring.inverse A * L) := by
    have hmul : Ring.inverse A * A = 1 := Ring.inverse_mul_cancel A hunit
    have hA : A = 1 + L := by
      dsimp only [A]; rw [idAddCompHomogeneous_def, ContinuousLinearMap.one_def]
    calc Ring.inverse A - ContinuousLinearMap.id 𝕜 X
        = Ring.inverse A - Ring.inverse A * A := by rw [hmul, ContinuousLinearMap.one_def]
      _ = Ring.inverse A - (Ring.inverse A + Ring.inverse A * L) := by rw [hA, mul_add, mul_one]
      _ = -(Ring.inverse A * L) := by abel
  rw [hdiff, norm_neg]
  calc ‖Ring.inverse A * L‖ ≤ ‖Ring.inverse A‖ * ‖L‖ := opNorm_comp_le _ _
    _ ≤ (1 / (1 - ‖Th.comp (ofContinuousLinearMap δT)‖)) *
          ‖Th.comp (ofContinuousLinearMap δT)‖ := by
        rw [BoundedHomogeneousMap.norm_compContinuousLinearMap]
        exact mul_le_mul_of_nonneg_right
          (opNorm_ringInverse_idAddCompHomogeneous_le hqa hnorm)
          (BoundedHomogeneousMap.opNorm_nonneg _)
    _ = ‖Th.comp (ofContinuousLinearMap δT)‖ /
          (1 - ‖Th.comp (ofContinuousLinearMap δT)‖) := by rw [one_div, inv_mul_eq_div]

/-- Over a Banach space `X`, if `Th` is a bounded homogeneous generalized inverse of `T`, `Th` is
quasi-additive on `Set.range δT`, `‖Th ∘ δT‖ < 1`, and either `T.ker ≤ δT.ker` or
`δT.range ≤ T.range`, then `Th ∘ (I_Y + δT ∘ Th)⁻¹` is a bounded homogeneous generalized inverse of
`T + δT`. -/
theorem isHomogeneousGenInv_perturbed_of_ker_le_or_range_le {T δT : X →L[𝕜] Y}
    {Th : BoundedHomogeneousMap 𝕜 Y X} (hT : IsHomogeneousGenInv T Th)
    (hqa : IsQuasiAdditiveOn (Set.range δT) Th)
    (hnorm : ‖Th.comp (ofContinuousLinearMap δT)‖ < 1)
    (hsub : T.ker ≤ δT.ker ∨ δT.range ≤ T.range) :
    IsHomogeneousGenInv (T + δT)
      (perturbedHomogeneousInv δT Th hqa
        (isUnit_idAddCompHomogeneous_of_norm_lt_one hqa hnorm)) := by
  have hunit := isUnit_idAddCompHomogeneous_of_norm_lt_one hqa hnorm
  rcases hsub with hker | hrange
  · refine ((homogeneousGenInv_perturbation_tfae hT hqa hunit).out 1 5).mpr ?_
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have hδu : δT u = 0 := LinearMap.mem_ker.mp (hker hu)
    have hTu : T u = 0 := LinearMap.mem_ker.mp hu
    have hTbaru : (T + δT) u = 0 := by rw [add_apply, hTu, hδu, add_zero]
    rw [hTbaru, BoundedHomogeneousMap.map_zero]; exact T.range.zero_mem
  · refine (isHomogeneousGenInv_perturbedHomogeneousInv_iff_stable hT hqa hunit).mpr ?_
    rw [isStableHomogeneousPerturbation_iff]; intro x hx
    have hmem : (T + δT) x ∈ (T.range : Set Y) := by
      rw [add_apply]; exact T.range.add_mem (T.mem_range_self x) (hrange (δT.mem_range_self x))
    have hinter : (T + δT) x ∈ (T.range : Set Y) ∩ Th.nullSet := ⟨hmem, hx⟩
    rw [hT.range_inter_nullSet, Set.mem_singleton_iff] at hinter; exact hinter

end BanachPerturbation

end Papers.arxiv_1302_3965

end
