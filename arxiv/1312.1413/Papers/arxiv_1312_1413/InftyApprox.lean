module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Iwen, Felix Krahmer, "Fast Subspace
   Approximation via Greedy Least-Squares", arXiv:1312.1413 (v1),
   https://arxiv.org/abs/1312.1413. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1312_1413.EmbedWidth
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Fast `p = ∞` Subspace Approximation via John Ellipsoids and Dimensionality Reduction

Formalization of Section 4 and Section 2.2 of Mark Iwen and Felix
Krahmer, *Fast Subspace Approximation via Greedy Least-Squares* (`arXiv:1312.1413v1`):

* **Parametric John Ellipsoid + Dimensionality Reduction (`theorem_ellipsPlusDimReduct_parametric`,
  Remark 4, Eq. (65))**: Combining `theorem_embedWidth` (Theorem 3) with
  `john_ellipsoid_containment` (Theorem 2) and `widthBasics_part4`–`widthBasics_part6` (Lemma 1)
  yields an `n`-dimensional subspace `A_E ⊆ ℝ^N` satisfying
  `d^{(∞)}(Pset, A_E) ≤ √((1 + ε)(1 + √ξ)^2 m + ξ) · d^{(∞)}_n(Pset, ℝ^N)`
  where `m = n · ⌈log_ξ M⌉`, for all `ξ ∈ (1, ∞)` and `ε ∈ (0, ∞)`.
* **Theorem 5 (Eqs. (54)–(64))**: `theorem_ellipsPlusDimReduct`,
  specializing to `ξ = e` and `ε = 1` with explicit constant `C = 10` (`< 10` as noted in
  Remark 4): `d^{(∞)}(Pset, A_E) ≤ 10 √(n · log M) · d^{(∞)}_n(Pset, ℝ^N)`.
* **General Non-Symmetric Point Sets (Section 2.2)**: `theorem_ellipsPlusDimReduct_general`,
  combining symmetrization (`symmetrizeFinset P`), translation by `pointMean P`, and Parts (1)–(4)
  of Lemma 1 (`widthBasics_part1`–`widthBasics_part4`) to produce an `n`-dimensional affine
  subspace `A_aff` approximating an arbitrary nonempty finite point set `P ⊂ ℝ^N` within
  `20 √(n · log |P̄ \ {0}|) · d^{(∞)}_n(P, ℝ^N)`.

## Main declarations

* `Papers.«arxiv-1312.1413».theorem_ellipsPlusDimReduct_parametric`
* `Papers.«arxiv-1312.1413».theorem_ellipsPlusDimReduct`
* `Papers.«arxiv-1312.1413».theorem_ellipsPlusDimReduct_general`

## Source correspondence

* `Kolm_Width_JVer_SUBMITTED.tex`, Section 4 and Section 2.2:
  - Remark 4 (Eq. (65)) -> `theorem_ellipsPlusDimReduct_parametric`
  - Theorem 5 (Eqs. (54)–(64)) -> `theorem_ellipsPlusDimReduct`
  - Section 2.2 general point-set reduction -> `theorem_ellipsPlusDimReduct_general`
-/

public section

open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_1312_1413

open scoped Papers.arxiv_1312_1413

/-! ### 1. Isometry Lifting and Coordinate-Space Subspace Reduction -/

private theorem norm_sub_affineProj_le_of_mem {N : ℕ}
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin N))) [Nonempty A]
    (x : EuclideanSpace ℝ (Fin N)) {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ A) :
    ‖x - affineProj A x‖ ≤ ‖x - y‖ := by
  have hy_dir : affineProj A x - y ∈ affineParallelSubspace A := by
    have h1 : affineProj A x -ᵥ y ∈ A.direction :=
      AffineSubspace.vsub_mem_direction (affineProj_mem A x) hy
    simpa [vsub_eq_sub, affineParallelSubspace_def] using h1
  have horth : ⟪affineProj A x - y, x - affineProj A x⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal hy_dir (sub_affineProj_mem_orthogonal A x)
  have hpyth : ‖x - y‖ ^ 2 =
      ‖x - affineProj A x‖ ^ 2 + ‖affineProj A x - y‖ ^ 2 := by
    have hsplit : x - y = (x - affineProj A x) + (affineProj A x - y) := by abel
    rw [hsplit, norm_add_sq_real, real_inner_comm, horth]
    ring
  have hsq : ‖x - affineProj A x‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    linarith [sq_nonneg ‖affineProj A x - y‖]
  nlinarith [norm_nonneg (x - affineProj A x), norm_nonneg (x - y)]

private theorem exists_sup_submodule_finrank_eq_top {N n : ℕ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (hWn : Module.finrank ℝ W ≤ n) (hnN : n ≤ N) :
    ∃ U : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
      W ≤ U ∧ Module.finrank ℝ U = n := by
  have horth_sum := Submodule.finrank_add_finrank_orthogonal W
  have hN : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := finrank_euclideanSpace_fin
  set k := n - Module.finrank ℝ W
  have hk_le : k ≤ Module.finrank ℝ Wᗮ := by omega
  let b := Module.finBasis ℝ Wᗮ
  let v : Fin k → EuclideanSpace ℝ (Fin N) := fun i ↦ (b (Fin.castLE hk_le i) : _)
  have hv_lin : LinearIndependent ℝ v := by
    have hb_lin : LinearIndependent ℝ (fun i : Fin k ↦ b (Fin.castLE hk_le i)) :=
      b.linearIndependent.comp _ (Fin.castLE_injective hk_le)
    exact (Wᗮ.subtype.linearIndependent_iff (Submodule.ker_subtype Wᗮ)).mpr hb_lin
  set V := Submodule.span ℝ (Set.range v)
  have hV_le : V ≤ Wᗮ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact (b (Fin.castLE hk_le i)).2
  have hV_dim : Module.finrank ℝ V = k := by
    rw [finrank_span_eq_card hv_lin, Fintype.card_fin]
  have hdisj : Disjoint W V := by
    rw [Submodule.disjoint_def]
    intro x hxW hxV
    exact inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hxW (hV_le hxV))
  have hsup_dim : Module.finrank ℝ (W ⊔ V : Submodule ℝ (EuclideanSpace ℝ (Fin N))) = n := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq W V
    rw [hdisj.eq_bot, finrank_bot, add_zero, hV_dim] at hsup
    omega
  exact ⟨W ⊔ V, le_sup_left, hsup_dim⟩

private noncomputable def liftSubspace {N m : ℕ}
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (φ : S ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (U' : Submodule ℝ (EuclideanSpace ℝ (Fin m))) :
    Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  (U'.map φ.symm.toLinearEquiv.toLinearMap).map S.subtype

private theorem liftSubspace_le {N m : ℕ}
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (φ : S ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (U' : Submodule ℝ (EuclideanSpace ℝ (Fin m))) :
    liftSubspace φ U' ≤ S :=
  Submodule.map_subtype_le S _

private theorem finrank_liftSubspace {N m : ℕ}
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (φ : S ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (U' : Submodule ℝ (EuclideanSpace ℝ (Fin m))) :
    Module.finrank ℝ (liftSubspace φ U') = Module.finrank ℝ U' := by
  dsimp [liftSubspace]
  have e1 := Submodule.equivMapOfInjective S.subtype Subtype.val_injective
    (U'.map φ.symm.toLinearEquiv.toLinearMap)
  have e2 := Submodule.equivMapOfInjective φ.symm.toLinearEquiv.toLinearMap
    φ.symm.injective U'
  exact (LinearEquiv.finrank_eq e1).symm.trans (LinearEquiv.finrank_eq e2).symm

private theorem exists_sup_submodule_finrank_eq_in_s4 {N n : ℕ}
    {W S : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (hWS : W ≤ S) (hWn : Module.finrank ℝ W ≤ n) (hnS : n ≤ Module.finrank ℝ S) :
    ∃ U : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
      W ≤ U ∧ U ≤ S ∧ Module.finrank ℝ U = n := by
  let d := Module.finrank ℝ S
  let φ : S ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (stdOrthonormalBasis ℝ S).repr
  let W' : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    (W.comap S.subtype).map φ.toLinearEquiv.toLinearMap
  have hW_map : (W.comap S.subtype).map S.subtype = W :=
    Submodule.map_comap_eq_of_le (by rwa [Submodule.range_subtype])
  have hW'_dim : Module.finrank ℝ W' = Module.finrank ℝ W := by
    have e1 := Submodule.equivMapOfInjective φ.toLinearEquiv.toLinearMap φ.injective
      (W.comap S.subtype)
    have e2 := Submodule.equivMapOfInjective S.subtype Subtype.val_injective (W.comap S.subtype)
    rw [hW_map] at e2
    exact (LinearEquiv.finrank_eq e1).symm.trans (LinearEquiv.finrank_eq e2)
  obtain ⟨U', hW'U', hU'_dim⟩ := exists_sup_submodule_finrank_eq_top
    (hW'_dim.le.trans hWn) hnS
  refine ⟨liftSubspace φ U', ?_, liftSubspace_le φ U',
    (finrank_liftSubspace φ U').trans hU'_dim⟩
  rw [← hW_map]
  rintro _ ⟨s, hs, rfl⟩
  have hs' : φ s ∈ U' := hW'U' ⟨s, hs, rfl⟩
  exact ⟨φ.symm (φ s), ⟨φ s, hs', rfl⟩, by simp⟩

private theorem norm_proj_liftSubspace_eq {N m : ℕ}
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (φ : S ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (U' : Submodule ℝ (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin N)) :
    ‖S.starProjection x - (liftSubspace φ U').starProjection x‖ =
      ‖φ ⟨S.starProjection x, Submodule.starProjection_apply_mem S x⟩ -
        U'.starProjection (φ ⟨S.starProjection x, Submodule.starProjection_apply_mem S x⟩)‖ := by
  let sx : S := ⟨S.starProjection x, Submodule.starProjection_apply_mem S x⟩
  let z : EuclideanSpace ℝ (Fin m) := φ sx
  let A := liftSubspace φ U'
  have hAS : A ≤ S := liftSubspace_le φ U'
  have hA_proj : A.starProjection (S.starProjection x) = A.starProjection x := by
    have horth_S : x - S.starProjection x ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal x
    have horth_A : x - S.starProjection x ∈ Aᗮ := Submodule.orthogonal_le hAS horth_S
    have hzero : A.starProjection (x - S.starProjection x) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff A).mpr horth_A
    calc
      A.starProjection (S.starProjection x)
        = A.starProjection (S.starProjection x) + A.starProjection (x - S.starProjection x) := by
            rw [hzero, add_zero]
      _ = A.starProjection (S.starProjection x + (x - S.starProjection x)) :=
            (map_add _ _ _).symm
      _ = A.starProjection x := by rw [add_sub_cancel]
  have hle1 : ‖S.starProjection x - A.starProjection x‖ ≤ ‖z - U'.starProjection z‖ := by
    let w : EuclideanSpace ℝ (Fin m) := U'.starProjection z
    have hw_mem : (S.subtype (φ.symm w)) ∈ A.toAffineSubspace :=
      ⟨φ.symm w, ⟨w, Submodule.starProjection_apply_mem U' z, rfl⟩, rfl⟩
    have hproj_le : ‖S.starProjection x - A.starProjection (S.starProjection x)‖ ≤
        ‖S.starProjection x - S.subtype (φ.symm w)‖ := by
      have h1 := norm_sub_affineProj_le_of_mem A.toAffineSubspace (S.starProjection x) hw_mem
      simpa only [affineProj_toAffineSubspace] using h1
    calc
      ‖S.starProjection x - A.starProjection x‖
        = ‖S.starProjection x - A.starProjection (S.starProjection x)‖ := by rw [hA_proj]
      _ ≤ ‖S.starProjection x - S.subtype (φ.symm w)‖ := hproj_le
      _ = ‖(sx - φ.symm w : S)‖ := rfl
      _ = ‖φ (sx - φ.symm w)‖ := (φ.norm_map _).symm
      _ = ‖z - w‖ := by simp [z, w, map_sub]
  have hle2 : ‖z - U'.starProjection z‖ ≤ ‖S.starProjection x - A.starProjection x‖ := by
    have hAx_mem : A.starProjection x ∈ S := hAS (Submodule.starProjection_apply_mem A x)
    let uS : S := ⟨A.starProjection x, hAx_mem⟩
    have hu_mem : φ uS ∈ U' := by
      obtain ⟨s, ⟨w, hw, rfl⟩, hseq⟩ := Submodule.starProjection_apply_mem A x
      have : uS = φ.symm w := Subtype.ext hseq.symm
      rw [this, φ.apply_symm_apply]
      exact hw
    have hproj_le : ‖z - U'.starProjection z‖ ≤ ‖z - φ uS‖ := by
      rw [← affineProj_toAffineSubspace]
      exact norm_sub_affineProj_le_of_mem U'.toAffineSubspace z hu_mem
    calc
      ‖z - U'.starProjection z‖
        ≤ ‖z - φ uS‖ := hproj_le
      _ = ‖φ (sx - uS)‖ := by rw [map_sub]
      _ = ‖(sx - uS : S)‖ := φ.norm_map _
      _ = ‖S.starProjection x - A.starProjection x‖ := rfl
  exact le_antisymm hle1 hle2

private theorem dInftyWidth_submodule_le_top_of_subset {N n : ℕ}
    (Pset : Finset (EuclideanSpace ℝ (Fin N)))
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (hPV : ∀ x ∈ Pset, x ∈ V) (hnV : n ≤ Module.finrank ℝ V) :
    dInftyWidth n (Pset : Set (EuclideanSpace ℝ (Fin N))) V ≤
      dInftyWidth n (Pset : Set (EuclideanSpace ℝ (Fin N))) ⊤ := by
  have hnN : n ≤ N := by
    have hVN : Module.finrank ℝ V ≤ N := by
      simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le V
    omega
  rw [dInftyWidth_def, dInftyWidth_def]
  have hne : ((fun A : Gamma N n ⊤ ↦
      dInfty (Pset : Set (EuclideanSpace ℝ (Fin N))) A.toAffineSubspace) '' Set.univ).Nonempty := by
    obtain ⟨A₀⟩ := exists_gamma (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (by simpa using hnN)
    exact ⟨_, ⟨A₀, Set.mem_univ A₀, rfl⟩⟩
  refine le_csInf hne ?_
  rintro _ ⟨A, _, rfl⟩
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := affineParallelSubspace A.toAffineSubspace
  let U_V : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := U.map V.starProjection.toLinearMap
  have hUV_le_V : U_V ≤ V := by
    rintro _ ⟨u, _, rfl⟩
    exact Submodule.starProjection_apply_mem V u
  have hU_dim : Module.finrank ℝ U = n :=
    (LinearEquiv.finrank_eq (LinearEquiv.ofEq U _ (affineParallelSubspace_def _))).trans
      A.finrank_eq
  have hUV_dim : Module.finrank ℝ U_V ≤ n :=
    (Submodule.finrank_map_le _ U).trans hU_dim.le
  obtain ⟨W_V, hUV_le_WV, hWV_le_V, hWV_dim⟩ :=
    exists_sup_submodule_finrank_eq_in_s4 hUV_le_V hUV_dim hnV
  let a_V : EuclideanSpace ℝ (Fin N) := V.starProjection (affineOffset A.toAffineSubspace)
  have haV_mem : a_V ∈ V := Submodule.starProjection_apply_mem V _
  let B_aff : AffineSubspace ℝ (EuclideanSpace ℝ (Fin N)) := AffineSubspace.mk' a_V W_V
  have hB_ne : Nonempty B_aff := ⟨⟨a_V, AffineSubspace.self_mem_mk' a_V W_V⟩⟩
  have hB_le : B_aff ≤ V.toAffineSubspace := by
    intro y hy
    rw [AffineSubspace.mem_mk', vsub_eq_sub] at hy
    have hsub : y - a_V ∈ V := hWV_le_V hy
    have heq : y = (y - a_V) + a_V := (sub_add_cancel y a_V).symm
    rw [heq]
    exact V.add_mem hsub haV_mem
  let B : Gamma N n V := {
    toAffineSubspace := B_aff
    nonempty := hB_ne
    le_subspace := hB_le
    finrank_eq := by dsimp [B_aff]; rw [AffineSubspace.direction_mk']; exact hWV_dim
  }
  have hbddA : BddAbove ((fun x ↦ ‖x - affineProj A.toAffineSubspace x‖) ''
      (Pset : Set (EuclideanSpace ℝ (Fin N)))) :=
    (Pset.finite_toSet.image _).bddAbove
  have hd_le : dInfty (Pset : Set (EuclideanSpace ℝ (Fin N))) B.toAffineSubspace ≤
      dInfty (Pset : Set (EuclideanSpace ℝ (Fin N))) A.toAffineSubspace := by
    refine dInfty_le_of_forall (dInfty_nonneg _ _) fun x hx ↦ ?_
    have hxV : x ∈ V := hPV x (Finset.mem_coe.mp hx)
    have hVx : V.starProjection x = x := Submodule.starProjection_eq_self_iff.mpr hxV
    let y : EuclideanSpace ℝ (Fin N) := V.starProjection (affineProj A.toAffineSubspace x)
    have hy_mem : y ∈ B.toAffineSubspace := by
      dsimp [B, B_aff, y]
      rw [AffineSubspace.mem_mk', vsub_eq_sub, affineProj_def, map_add, add_sub_cancel_right]
      exact hUV_le_WV ⟨U.starProjection x, Submodule.starProjection_apply_mem U x, rfl⟩
    calc
      ‖x - affineProj B.toAffineSubspace x‖
        ≤ ‖x - y‖ := norm_sub_affineProj_le_of_mem B.toAffineSubspace x hy_mem
      _ = ‖V.starProjection (x - affineProj A.toAffineSubspace x)‖ := by
          dsimp [y]; rw [map_sub, hVx]
      _ ≤ ‖x - affineProj A.toAffineSubspace x‖ := Submodule.norm_starProjection_apply_le V _
      _ ≤ dInfty (Pset : Set (EuclideanSpace ℝ (Fin N))) A.toAffineSubspace :=
          le_dInfty_of_bddAbove hbddA hx
  exact (dInftyWidth_le_dInfty B).trans hd_le

private theorem dInftyWidth_image_isometry_le {N m : ℕ}
    (Pset : Finset (EuclideanSpace ℝ (Fin N)))
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (φ : S ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    {n : ℕ} (hnS : n ≤ Module.finrank ℝ S) :
    dInftyWidth n ((Pset.image (fun x ↦
      φ ⟨S.starProjection x, Submodule.starProjection_apply_mem S x⟩) :
      Finset (EuclideanSpace ℝ (Fin m))) : Set (EuclideanSpace ℝ (Fin m))) ⊤ ≤
      dInftyWidth n (Pset : Set (EuclideanSpace ℝ (Fin N))) S := by
  set P'' : Finset (EuclideanSpace ℝ (Fin m)) :=
    Pset.image (fun x ↦ φ ⟨S.starProjection x, Submodule.starProjection_apply_mem S x⟩)
  have hm : Module.finrank ℝ S = m := by
    rw [LinearEquiv.finrank_eq φ.toLinearEquiv, finrank_euclideanSpace_fin]
  have hnm : n ≤ m := by omega
  rw [dInftyWidth_def, dInftyWidth_def]
  have hne : ((fun A : Gamma N n S ↦
      dInfty (Pset : Set (EuclideanSpace ℝ (Fin N))) A.toAffineSubspace) '' Set.univ).Nonempty := by
    obtain ⟨A₀⟩ := exists_gamma S hnS
    exact ⟨_, ⟨A₀, Set.mem_univ A₀, rfl⟩⟩
  refine le_csInf hne ?_
  rintro _ ⟨A, _, rfl⟩
  let a_dir : Submodule ℝ S := (affineParallelSubspace A.toAffineSubspace).comap S.subtype
  let U' : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
    a_dir.map φ.toLinearEquiv.toLinearMap
  have hA_le_S : affineParallelSubspace A.toAffineSubspace ≤ S := by
    rw [affineParallelSubspace_def]
    intro v hv
    obtain ⟨y, hyA⟩ := A.nonempty
    have hvy : v +ᵥ y ∈ A.toAffineSubspace := AffineSubspace.vadd_mem_of_mem_direction hv hyA
    have hyS : y ∈ S := A.le_subspace hyA
    have hvyS : v +ᵥ y ∈ S := A.le_subspace hvy
    rw [vadd_eq_add] at hvyS
    simpa using S.sub_mem hvyS hyS
  have hadir_map : a_dir.map S.subtype = affineParallelSubspace A.toAffineSubspace :=
    Submodule.map_comap_eq_of_le (by rwa [Submodule.range_subtype])
  have hU'_dim : Module.finrank ℝ U' = n := by
    have e1 := Submodule.equivMapOfInjective φ.toLinearEquiv.toLinearMap φ.injective a_dir
    have e2 := Submodule.equivMapOfInjective S.subtype Subtype.val_injective a_dir
    have h1 := (LinearEquiv.finrank_eq e1).symm.trans (LinearEquiv.finrank_eq e2)
    rw [hadir_map] at h1
    exact h1.trans ((LinearEquiv.finrank_eq
      (LinearEquiv.ofEq _ _ (affineParallelSubspace_def _))).trans A.finrank_eq)
  have ha_mem : affineOffset A.toAffineSubspace ∈ S := by
    have hoff : affineOffset A.toAffineSubspace ∈ A.toAffineSubspace :=
      affineOffset_mem A.toAffineSubspace
    exact A.le_subspace hoff
  let a' : EuclideanSpace ℝ (Fin m) := φ ⟨affineOffset A.toAffineSubspace, ha_mem⟩
  let B' : Gamma m n ⊤ := {
    toAffineSubspace := AffineSubspace.mk' a' U'
    nonempty := ⟨⟨a', AffineSubspace.self_mem_mk' a' U'⟩⟩
    le_subspace := le_top
    finrank_eq := by rw [AffineSubspace.direction_mk']; exact hU'_dim
  }
  have hbdd : BddAbove ((fun x ↦ ‖x - affineProj A.toAffineSubspace x‖) ''
      (Pset : Set (EuclideanSpace ℝ (Fin N)))) :=
    (Pset.finite_toSet.image _).bddAbove
  have hd_le : dInfty (P'' : Set (EuclideanSpace ℝ (Fin m))) B'.toAffineSubspace ≤
      dInfty (Pset : Set (EuclideanSpace ℝ (Fin N))) A.toAffineSubspace := by
    refine dInfty_le_of_forall (dInfty_nonneg _ _) fun z hz ↦ ?_
    rw [Finset.mem_coe, Finset.mem_image] at hz
    obtain ⟨x, hxP, rfl⟩ := hz
    let sx : S := ⟨S.starProjection x, Submodule.starProjection_apply_mem S x⟩
    let uA : S := ⟨(affineParallelSubspace A.toAffineSubspace).starProjection x,
      hA_le_S (Submodule.starProjection_apply_mem _ x)⟩
    have huA_mem : φ uA ∈ U' :=
      ⟨uA, Submodule.mem_comap.mpr (Submodule.starProjection_apply_mem _ x), rfl⟩
    let y' : EuclideanSpace ℝ (Fin m) := φ uA + a'
    have hy'_mem : y' ∈ B'.toAffineSubspace := by
      dsimp [B', y']
      rw [AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_right]
      exact huA_mem
    have hproj_Sx : S.starProjection (affineProj A.toAffineSubspace x) =
        affineProj A.toAffineSubspace x :=
      Submodule.starProjection_eq_self_iff.mpr (A.le_subspace (affineProj_mem A.toAffineSubspace x))
    have hdiff_eq : ((sx - (uA + ⟨affineOffset A.toAffineSubspace, ha_mem⟩) : S) :
        EuclideanSpace ℝ (Fin N)) = S.starProjection (x - affineProj A.toAffineSubspace x) := by
      change S.starProjection x -
          ((affineParallelSubspace A.toAffineSubspace).starProjection x +
            affineOffset A.toAffineSubspace) =
        S.starProjection (x - affineProj A.toAffineSubspace x)
      rw [map_sub, hproj_Sx, affineProj_def]
    have hpt_le : ‖x - affineProj A.toAffineSubspace x‖ ≤
        dInfty (Pset : Set (EuclideanSpace ℝ (Fin N))) A.toAffineSubspace :=
      le_dInfty_of_bddAbove hbdd hxP
    calc
      ‖φ sx - affineProj B'.toAffineSubspace (φ sx)‖
        ≤ ‖φ sx - y'‖ := norm_sub_affineProj_le_of_mem B'.toAffineSubspace (φ sx) hy'_mem
      _ = ‖φ (sx - (uA + ⟨affineOffset A.toAffineSubspace, ha_mem⟩))‖ := by
          simp [y', a', map_sub, map_add]
      _ = ‖(sx - (uA + ⟨affineOffset A.toAffineSubspace, ha_mem⟩) : S)‖ := φ.norm_map _
      _ = ‖S.starProjection (x - affineProj A.toAffineSubspace x)‖ :=
          congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ ‖v‖) hdiff_eq
      _ ≤ ‖x - affineProj A.toAffineSubspace x‖ :=
          Submodule.norm_starProjection_apply_le S _
      _ ≤ dInfty (Pset : Set (EuclideanSpace ℝ (Fin N))) A.toAffineSubspace := hpt_le
  exact (dInftyWidth_le_dInfty B').trans hd_le

/-! ### 2. John Ellipsoid Subspace Approximation in Coordinate Space -/

private theorem exists_john_subspace_coord :
    ∀ (m : ℕ) (P'' : Finset (EuclideanSpace ℝ (Fin m)))
      (_h0 : (0 : EuclideanSpace ℝ (Fin m)) ∈ P'')
      (_hsym : ∀ z ∈ P'', -z ∈ P'')
      {n : ℕ} (_hn1 : 1 ≤ n) (_hnm : n ≤ m),
      ∃ A'_E : Submodule ℝ (EuclideanSpace ℝ (Fin m)),
        Module.finrank ℝ A'_E = n ∧
        dInfty (P'' : Set (EuclideanSpace ℝ (Fin m))) A'_E.toAffineSubspace ≤
          Real.sqrt m * dInftyWidth n (P'' : Set (EuclideanSpace ℝ (Fin m))) ⊤ := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro P'' h0 hsym n hn1 hnm
    let Pset : Set (EuclideanSpace ℝ (Fin m)) := (P'' : Set (EuclideanSpace ℝ (Fin m)))
    let K : Set (EuclideanSpace ℝ (Fin m)) := convexHull ℝ Pset
    have hK_compact : IsCompact K := P''.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
    have hK_convex : Convex ℝ K := convex_convexHull ℝ Pset
    have hK_symm : ∀ z ∈ K, -z ∈ K := by
      have hneg_conv : Convex ℝ {z : EuclideanSpace ℝ (Fin m) | -z ∈ K} := by
        intro x hx y hy a b ha hb hab
        change -(a • x + b • y) ∈ K
        rw [neg_add, ← smul_neg, ← smul_neg]
        exact hK_convex hx hy ha hb hab
      have hsub : Pset ⊆ {z : EuclideanSpace ℝ (Fin m) | -z ∈ K} := by
        intro z hz
        exact subset_convexHull ℝ Pset (hsym z hz)
      exact convexHull_min hsub hneg_conv
    by_cases hInt : (interior K).Nonempty
    · obtain ⟨Q, _, hQ_pos, hQ_sub, hK_sub⟩ :=
        john_ellipsoid_containment hK_compact hK_convex hK_symm hInt
      have hspec := widthBasics_part6_eigenvectorSpan hQ_pos hn1 hnm
      let hHerm := hQ_pos.isHermitian
      let perm := Tuple.sort (fun i : Fin m ↦ -Matrix.IsHermitian.eigenvalues hHerm i)
      let W := Submodule.span ℝ
        (Set.range fun k : Fin n ↦
          Matrix.IsHermitian.eigenvectorBasis hHerm (perm ⟨m - n + k.1, by omega⟩))
      obtain ⟨hW_dim, hd_ell, hw_ell⟩ := hspec
      have hW_eq : dInfty (psdEllipsoid Q) W.toAffineSubspace =
          dInftyWidth n (psdEllipsoid Q) ⊤ := hd_ell.trans hw_ell.symm
      have hw_mono : dInftyWidth n (psdEllipsoid Q) ⊤ ≤ dInftyWidth n Pset ⊤ := by
        calc
          dInftyWidth n (psdEllipsoid Q) ⊤
            ≤ dInftyWidth n K ⊤ := widthBasics_part4 hQ_sub hK_compact.isBounded hnm
          _ = dInftyWidth n Pset ⊤ := widthBasics_part5 P'' hnm
      have hd_pt : dInfty Pset W.toAffineSubspace ≤
          Real.sqrt m * dInfty (psdEllipsoid Q) W.toAffineSubspace := by
        refine dInfty_le_of_forall
          (mul_nonneg (Real.sqrt_nonneg _) (dInfty_nonneg _ _)) fun z hz ↦ ?_
        rw [affineProj_toAffineSubspace]
        have hzK : z ∈ K := subset_convexHull ℝ Pset hz
        have hz_smul : z ∈ Real.sqrt m • psdEllipsoid Q := hK_sub hzK
        obtain ⟨e, he_mem, rfl⟩ := Set.mem_smul_set.mp hz_smul
        have hbdd_ell : BddAbove ((fun u ↦ ‖u - affineProj W.toAffineSubspace u‖) ''
            psdEllipsoid Q) :=
          bddAbove_residual_of_isBounded (hK_compact.isBounded.subset hQ_sub) W.toAffineSubspace
        have he_le : ‖e - W.starProjection e‖ ≤
            dInfty (psdEllipsoid Q) W.toAffineSubspace := by
          have h1 := le_dInfty_of_bddAbove hbdd_ell he_mem
          rwa [affineProj_toAffineSubspace] at h1
        have hnorm_smul : ‖(Real.sqrt m • e) - W.starProjection (Real.sqrt m • e)‖ =
            Real.sqrt m * ‖e - W.starProjection e‖ := by
          rw [map_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        rw [hnorm_smul]
        exact mul_le_mul_of_nonneg_left he_le (Real.sqrt_nonneg _)
      refine ⟨W, hW_dim, ?_⟩
      calc
        dInfty Pset W.toAffineSubspace
          ≤ Real.sqrt m * dInfty (psdEllipsoid Q) W.toAffineSubspace := hd_pt
        _ = Real.sqrt m * dInftyWidth n (psdEllipsoid Q) ⊤ := by rw [hW_eq]
        _ ≤ Real.sqrt m * dInftyWidth n Pset ⊤ :=
            mul_le_mul_of_nonneg_left hw_mono (Real.sqrt_nonneg _)
    · have haff_ne : affineSpan ℝ K ≠ ⊤ :=
        mt hK_convex.interior_nonempty_iff_affineSpan_eq_top.mpr hInt
      rw [affineSpan_convexHull] at haff_ne
      let V : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := Submodule.span ℝ Pset
      have haff_eq_V : affineSpan ℝ Pset = V.toAffineSubspace := by
        refine le_antisymm ?_ ?_
        · refine affineSpan_le.mpr fun z hz ↦ ?_
          exact Submodule.subset_span hz
        · intro z hz
          have h0_aff : (0 : EuclideanSpace ℝ (Fin m)) ∈ affineSpan ℝ Pset :=
            subset_affineSpan ℝ Pset h0
          have hdir : V ≤ (affineSpan ℝ Pset).direction := by
            refine Submodule.span_le.mpr fun w hw ↦ ?_
            have h1 := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ Pset hw) h0_aff
            simpa [vsub_eq_sub] using h1
          have hvadd := AffineSubspace.vadd_mem_of_mem_direction (hdir hz) h0_aff
          simpa using hvadd
      have hV_ne_top : V ≠ ⊤ := by
        intro htop
        apply haff_ne
        rw [haff_eq_V, htop]
        rfl
      have hV_lt : Module.finrank ℝ V < m := by
        have hlt := Submodule.finrank_lt hV_ne_top
        rwa [finrank_euclideanSpace_fin] at hlt
      by_cases hVn : Module.finrank ℝ V ≤ n
      · obtain ⟨A'_E, hV_le, hA_dim⟩ := exists_sup_submodule_finrank_eq_top hVn hnm
        have hd_zero : dInfty Pset A'_E.toAffineSubspace = 0 := by
          refine le_antisymm ?_ (dInfty_nonneg _ _)
          refine dInfty_le_of_forall le_rfl fun z hz ↦ ?_
          rw [affineProj_toAffineSubspace]
          have hzA : z ∈ A'_E := hV_le (Submodule.subset_span hz)
          rw [Submodule.starProjection_eq_self_iff.mpr hzA, sub_self, norm_zero]
        refine ⟨A'_E, hA_dim, ?_⟩
        rw [hd_zero]
        have hd_nn : 0 ≤ dInftyWidth n Pset ⊤ := by
          rw [dInftyWidth_def]
          exact Real.sInf_nonneg (by rintro _ ⟨A, _, rfl⟩; exact dInfty_nonneg _ A.toAffineSubspace)
        exact mul_nonneg (Real.sqrt_nonneg _) hd_nn
      · push Not at hVn
        let d' := Module.finrank ℝ V
        let bV := stdOrthonormalBasis ℝ V
        let φV : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d') := bV.repr
        let PV : Finset (EuclideanSpace ℝ (Fin d')) :=
          P''.image (fun z ↦ φV ⟨V.starProjection z, Submodule.starProjection_apply_mem V z⟩)
        have h0_PV : (0 : EuclideanSpace ℝ (Fin d')) ∈ PV := by
          refine Finset.mem_image.mpr ⟨0, h0, ?_⟩
          simp
        have hsym_PV : ∀ w ∈ PV, -w ∈ PV := by
          intro w hw
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
          refine Finset.mem_image.mpr ⟨-z, hsym z hz, ?_⟩
          have hsub_neg : (⟨V.starProjection (-z), Submodule.starProjection_apply_mem V (-z)⟩ : V) =
              -⟨V.starProjection z, Submodule.starProjection_apply_mem V z⟩ := by
            ext; simp [map_neg]
          rw [hsub_neg, map_neg]
        obtain ⟨AV, hAV_dim, hAV_bound⟩ :=
          ih d' hV_lt PV h0_PV hsym_PV hn1 (by omega : n ≤ d')
        let A'_E := liftSubspace φV AV
        have hA_dim : Module.finrank ℝ A'_E = n := (finrank_liftSubspace φV AV).trans hAV_dim
        have hd_nn_PV : 0 ≤ dInftyWidth n (PV : Set (EuclideanSpace ℝ (Fin d'))) ⊤ := by
          rw [dInftyWidth_def]
          exact Real.sInf_nonneg (by rintro _ ⟨A, _, rfl⟩; exact dInfty_nonneg _ A.toAffineSubspace)
        have hd_le : dInfty Pset A'_E.toAffineSubspace ≤
            Real.sqrt m * dInftyWidth n Pset ⊤ := by
          have hbdd_PV : BddAbove ((fun w ↦ ‖w - affineProj AV.toAffineSubspace w‖) ''
              (PV : Set (EuclideanSpace ℝ (Fin d')))) :=
            (PV.finite_toSet.image _).bddAbove
          have hw_le : dInftyWidth n (PV : Set (EuclideanSpace ℝ (Fin d'))) ⊤ ≤
              dInftyWidth n Pset ⊤ :=
            (dInftyWidth_image_isometry_le P'' φV (by omega : n ≤ Module.finrank ℝ V)).trans
              (dInftyWidth_submodule_le_top_of_subset P'' (fun z hz ↦ Submodule.subset_span hz)
                (by omega : n ≤ Module.finrank ℝ V))
          refine dInfty_le_of_forall
            ((mul_nonneg (Real.sqrt_nonneg _) hd_nn_PV).trans
              (mul_le_mul_of_nonneg_left hw_le (Real.sqrt_nonneg _))) fun z hz ↦ ?_
          rw [affineProj_toAffineSubspace]
          have hzV : z ∈ V := Submodule.subset_span hz
          have hVz : V.starProjection z = z := Submodule.starProjection_eq_self_iff.mpr hzV
          have hnorm_eq : ‖z - A'_E.starProjection z‖ =
              ‖φV ⟨V.starProjection z, Submodule.starProjection_apply_mem V z⟩ -
                AV.starProjection
                  (φV ⟨V.starProjection z, Submodule.starProjection_apply_mem V z⟩)‖ := by
            have h1 := norm_proj_liftSubspace_eq φV AV z
            calc
              ‖z - A'_E.starProjection z‖
                = ‖V.starProjection z - (liftSubspace φV AV).starProjection z‖ := by rw [hVz]
              _ = ‖φV ⟨V.starProjection z, Submodule.starProjection_apply_mem V z⟩ -
                    AV.starProjection
                      (φV ⟨V.starProjection z, Submodule.starProjection_apply_mem V z⟩)‖ := h1
          have hw_mem : φV ⟨V.starProjection z, Submodule.starProjection_apply_mem V z⟩ ∈
              (PV : Set (EuclideanSpace ℝ (Fin d'))) :=
            Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨z, hz, rfl⟩)
          have h1 : ‖z - A'_E.starProjection z‖ ≤
              dInfty (PV : Set (EuclideanSpace ℝ (Fin d'))) AV.toAffineSubspace := by
            rw [hnorm_eq]
            have h2 := le_dInfty_of_bddAbove hbdd_PV hw_mem
            rwa [affineProj_toAffineSubspace] at h2
          calc
            ‖z - A'_E.starProjection z‖
              ≤ dInfty (PV : Set (EuclideanSpace ℝ (Fin d'))) AV.toAffineSubspace := h1
            _ ≤ Real.sqrt d' * dInftyWidth n (PV : Set (EuclideanSpace ℝ (Fin d'))) ⊤ := hAV_bound
            _ ≤ Real.sqrt m * dInftyWidth n Pset ⊤ :=
                mul_le_mul (Real.sqrt_le_sqrt (by exact_mod_cast hV_lt.le)) hw_le
                  hd_nn_PV (Real.sqrt_nonneg _)
        exact ⟨A'_E, hA_dim, hd_le⟩

private theorem symmetric_erase_zero_card_ne_one_s4 {N : ℕ}
    {R : Finset (EuclideanSpace ℝ (Fin N))} (hsym : IsSymmetricPointSet R) :
    (R.erase 0).card ≠ 1 := by
  intro hcard
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hcard
  have hx_mem : x ∈ R.erase 0 := by rw [hx_eq]; exact Finset.mem_singleton_self x
  have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx_mem).1
  have hxR : x ∈ R := (Finset.mem_erase.mp hx_mem).2
  obtain ⟨_, hneg⟩ := (isSymmetricPointSet_iff R).mp hsym
  have hneg_mem : -x ∈ R.erase 0 :=
    Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hx0, hneg x hxR⟩
  rw [hx_eq, Finset.mem_singleton] at hneg_mem
  have h2x : (2 : ℝ) • x = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr hneg_mem.symm
  rcases smul_eq_zero.mp h2x with h2 | hx0'
  · norm_num at h2
  · exact hx0 hx0'

private theorem symmetrizeFinset_isSymmetric_s4 {N : ℕ}
    (P : Finset (EuclideanSpace ℝ (Fin N))) :
    IsSymmetricPointSet (symmetrizeFinset P) := by
  rw [isSymmetricPointSet_iff]
  refine ⟨by simp [symmetrizeFinset_def], fun x hx ↦ ?_⟩
  simp only [symmetrizeFinset_def, Finset.mem_union, Finset.mem_image,
    Finset.mem_singleton] at hx ⊢
  rcases hx with (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | rfl
  · left; right; exact ⟨y, hy, (neg_sub _ _).symm⟩
  · left; left; exact ⟨y, hy, (neg_sub _ _).symm⟩
  · right; simp

private theorem exp_one_lt_four_s4 : Real.exp 1 < 4 := by
  have hhalf : (1 : ℝ) / 2 < Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_lt_exp (show (-(1 / 2 : ℝ)) ≠ 0 by norm_num)]
  have hsq : ((1 : ℝ) / 2) ^ 2 < Real.exp (-(1 / 2 : ℝ)) ^ 2 :=
    pow_lt_pow_left₀ hhalf (by norm_num) (by norm_num)
  have hexp_sq : Real.exp (-(1 / 2 : ℝ)) ^ 2 = (Real.exp 1)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1
    norm_num
  rw [hexp_sq] at hsq
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  have h2 := mul_lt_mul_of_pos_left hsq hpos
  rw [mul_inv_cancel₀ hpos.ne'] at h2
  norm_num at h2
  linarith

/-! ### 3. Main Subspace Approximation Theorems (Theorem 5 & Remark 4) -/

/-- **Remark 4 (Eq. (65))**: Combining iterated greedy least-squares (`theorem_embedWidth`)
with the John ellipsoid (`john_ellipsoid_containment`) and Lemma 1 produces, for any symmetric
finite point set `Pset = {0, p_1, …, p_M} ⊂ ℝ^N`, `1 ≤ n ≤ N`, `ξ ∈ (1, ∞)`, and `ε ∈ (0, ∞)`,
an `n`-dimensional subspace `A_E ⊆ ℝ^N` satisfying
`d^{(∞)}(Pset, A_E) ≤ √((1 + ε)(1 + √ξ)^2 m + ξ) · d^{(∞)}_n(Pset, ℝ^N)`, where
`m = n · ⌈log_ξ M⌉`. -/
theorem theorem_ellipsPlusDimReduct_parametric {N n : ℕ}
    (Pset : Finset (EuclideanSpace ℝ (Fin N))) (hsym : IsSymmetricPointSet Pset)
    (hn1 : 1 ≤ n) (hnN : n ≤ N) {ξ ε : ℝ} (hξ : 1 < ξ) (hε : 0 < ε) :
    let m := n * ⌈Real.logb ξ ((Pset.erase 0).card : ℝ)⌉₊
    ∃ A_E : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
      Module.finrank ℝ A_E = n ∧
      dInfty (Pset : Set (EuclideanSpace ℝ (Fin N))) A_E.toAffineSubspace ≤
        Real.sqrt ((1 + ε) * (1 + Real.sqrt ξ) ^ 2 * (m : ℝ) + ξ) *
          dInftyWidth n (Pset : Set (EuclideanSpace ℝ (Fin N))) ⊤ := by
  intro m
  set M := (Pset.erase 0).card
  let PsetS : Set (EuclideanSpace ℝ (Fin N)) := (Pset : Set (EuclideanSpace ℝ (Fin N)))
  let d := dInftyWidth n PsetS ⊤
  have hd_nn : 0 ≤ d := by
    dsimp [d]; rw [dInftyWidth_def]
    exact Real.sInf_nonneg (by rintro _ ⟨A, _, rfl⟩; exact dInfty_nonneg _ A.toAffineSubspace)
  have hξ_pos : 0 < ξ := by linarith
  by_cases hM2 : 2 ≤ M
  · obtain ⟨S, hnS, _, hmS_prod, hS_pt, hS_width⟩ :=
      theorem_embedWidth Pset hsym hn1 hnN hξ
    have hmS_le : Module.finrank ℝ S ≤ m := hmS_prod hM2
    let mTilde := Module.finrank ℝ S
    let bS := stdOrthonormalBasis ℝ S
    let φ : S ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin mTilde) := bS.repr
    let P'' : Finset (EuclideanSpace ℝ (Fin mTilde)) :=
      Pset.image (fun x ↦ φ ⟨S.starProjection x, Submodule.starProjection_apply_mem S x⟩)
    obtain ⟨h0_Pset, hneg_Pset⟩ := (isSymmetricPointSet_iff Pset).mp hsym
    have h0_P'' : (0 : EuclideanSpace ℝ (Fin mTilde)) ∈ P'' :=
      Finset.mem_image.mpr ⟨0, h0_Pset, by simp⟩
    have hsym_P'' : ∀ z ∈ P'', -z ∈ P'' := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      refine Finset.mem_image.mpr ⟨-x, hneg_Pset x hx, ?_⟩
      have hsub_neg : (⟨S.starProjection (-x), Submodule.starProjection_apply_mem S (-x)⟩ : S) =
          -⟨S.starProjection x, Submodule.starProjection_apply_mem S x⟩ := by
        ext; simp [map_neg]
      rw [hsub_neg, map_neg]
    obtain ⟨A'_E, hA'_dim, hA'_bound⟩ :=
      exists_john_subspace_coord mTilde P'' h0_P'' hsym_P'' hn1 hnS
    let A_E := liftSubspace φ A'_E
    have hA_dim : Module.finrank ℝ A_E = n := (finrank_liftSubspace φ A'_E).trans hA'_dim
    have hA_le_S : A_E ≤ S := liftSubspace_le φ A'_E
    have hw_P'' : dInftyWidth n (P'' : Set (EuclideanSpace ℝ (Fin mTilde))) ⊤ ≤
        dInftyWidth n PsetS S := dInftyWidth_image_isometry_le Pset φ hnS
    have hd_nn_P'' : 0 ≤ dInftyWidth n (P'' : Set (EuclideanSpace ℝ (Fin mTilde))) ⊤ := by
      rw [dInftyWidth_def]
      exact Real.sInf_nonneg (by rintro _ ⟨A, _, rfl⟩; exact dInfty_nonneg _ A.toAffineSubspace)
    have hbdd_P'' : BddAbove ((fun z ↦ ‖z - affineProj A'_E.toAffineSubspace z‖) ''
        (P'' : Set (EuclideanSpace ℝ (Fin mTilde)))) :=
      (P''.finite_toSet.image _).bddAbove
    have hpt_bound : ∀ x ∈ PsetS,
        ‖x - A_E.starProjection x‖ ≤
          Real.sqrt ((1 + ε) * (1 + Real.sqrt ξ) ^ 2 * (m : ℝ) + ξ) * d := by
      intro x hx
      have horth : ⟪S.starProjection x - A_E.starProjection x, x - S.starProjection x⟫_ℝ = 0 := by
        have hmemA : S.starProjection x - A_E.starProjection x ∈ S :=
          S.sub_mem (Submodule.starProjection_apply_mem S x)
            (hA_le_S (Submodule.starProjection_apply_mem A_E x))
        exact Submodule.inner_right_of_mem_orthogonal hmemA
          (Submodule.sub_starProjection_mem_orthogonal x)
      have hpyth : ‖x - A_E.starProjection x‖ ^ 2 =
          ‖S.starProjection x - A_E.starProjection x‖ ^ 2 + ‖x - S.starProjection x‖ ^ 2 := by
        have hsplit : x - A_E.starProjection x =
            (S.starProjection x - A_E.starProjection x) + (x - S.starProjection x) := by abel
        rw [hsplit, norm_add_sq_real, horth]
        ring
      have hS_part : ‖S.starProjection x - A_E.starProjection x‖ ≤
          Real.sqrt m * ((1 + Real.sqrt ξ) * d) := by
        have h1 : ‖S.starProjection x - A_E.starProjection x‖ ≤
            dInfty (P'' : Set (EuclideanSpace ℝ (Fin mTilde))) A'_E.toAffineSubspace := by
          rw [norm_proj_liftSubspace_eq φ A'_E x]
          have h2 := le_dInfty_of_bddAbove hbdd_P''
            (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
          rwa [affineProj_toAffineSubspace] at h2
        have hsqrt_m : Real.sqrt (mTilde : ℝ) ≤ Real.sqrt (m : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast hmS_le)
        calc
          ‖S.starProjection x - A_E.starProjection x‖
            ≤ dInfty (P'' : Set (EuclideanSpace ℝ (Fin mTilde))) A'_E.toAffineSubspace := h1
          _ ≤ Real.sqrt mTilde *
                dInftyWidth n (P'' : Set (EuclideanSpace ℝ (Fin mTilde))) ⊤ := hA'_bound
          _ ≤ Real.sqrt m * ((1 + Real.sqrt ξ) * d) :=
              mul_le_mul hsqrt_m (hw_P''.trans hS_width) hd_nn_P'' (Real.sqrt_nonneg _)
      have hperp_part : ‖x - S.starProjection x‖ ≤ Real.sqrt ξ * d := by
        have hbddS : BddAbove ((fun y ↦ ‖y - affineProj S.toAffineSubspace y‖) '' PsetS) :=
          (Pset.finite_toSet.image _).bddAbove
        have h1 := le_dInfty_of_bddAbove hbddS hx
        rw [affineProj_toAffineSubspace] at h1
        exact h1.trans hS_pt
      have hsq1 : ‖S.starProjection x - A_E.starProjection x‖ ^ 2 ≤
          (1 + ε) * (1 + Real.sqrt ξ) ^ 2 * (m : ℝ) * d ^ 2 := by
        calc
          ‖S.starProjection x - A_E.starProjection x‖ ^ 2
            ≤ (Real.sqrt m * ((1 + Real.sqrt ξ) * d)) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hS_part 2
          _ = (Real.sqrt m ^ 2) * (1 + Real.sqrt ξ) ^ 2 * d ^ 2 := by ring
          _ = (m : ℝ) * (1 + Real.sqrt ξ) ^ 2 * d ^ 2 := by
                rw [Real.sq_sqrt (Nat.cast_nonneg m)]
          _ = 1 * ((1 + Real.sqrt ξ) ^ 2 * (m : ℝ) * d ^ 2) := by ring
          _ ≤ (1 + ε) * ((1 + Real.sqrt ξ) ^ 2 * (m : ℝ) * d ^ 2) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = (1 + ε) * (1 + Real.sqrt ξ) ^ 2 * (m : ℝ) * d ^ 2 := by ring
      have hsq2 : ‖x - S.starProjection x‖ ^ 2 ≤ ξ * d ^ 2 := by
        calc
          ‖x - S.starProjection x‖ ^ 2
            ≤ (Real.sqrt ξ * d) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hperp_part 2
          _ = Real.sqrt ξ ^ 2 * d ^ 2 := by ring
          _ = ξ * d ^ 2 := by rw [Real.sq_sqrt hξ_pos.le]
      have hsq_tot : ‖x - A_E.starProjection x‖ ^ 2 ≤
          (Real.sqrt ((1 + ε) * (1 + Real.sqrt ξ) ^ 2 * (m : ℝ) + ξ) * d) ^ 2 := by
        calc
          ‖x - A_E.starProjection x‖ ^ 2
            ≤ ((1 + ε) * (1 + Real.sqrt ξ) ^ 2 * (m : ℝ) + ξ) * d ^ 2 := by linarith
          _ = (Real.sqrt ((1 + ε) * (1 + Real.sqrt ξ) ^ 2 * (m : ℝ) + ξ) ^ 2) * d ^ 2 := by
                rw [Real.sq_sqrt (by positivity)]
          _ = (Real.sqrt ((1 + ε) * (1 + Real.sqrt ξ) ^ 2 * (m : ℝ) + ξ) * d) ^ 2 := by ring
      nlinarith [norm_nonneg (x - A_E.starProjection x),
        mul_nonneg (Real.sqrt_nonneg ((1 + ε) * (1 + Real.sqrt ξ) ^ 2 * (m : ℝ) + ξ)) hd_nn]
    refine ⟨A_E, hA_dim, dInfty_le_of_forall (by positivity) fun x hx ↦ ?_⟩
    rw [affineProj_toAffineSubspace]
    exact hpt_bound x hx
  · have hM_ne1 : M ≠ 1 := symmetric_erase_zero_card_ne_one_s4 hsym
    have hM0 : M = 0 := by omega
    obtain ⟨A_E, _, hA_dim⟩ := exists_sup_submodule_finrank_eq_top (W := ⊥) (by simp) hnN
    refine ⟨A_E, hA_dim, dInfty_le_of_forall (by positivity) fun x hx ↦ ?_⟩
    rw [affineProj_toAffineSubspace]
    have hx0 : x = 0 := by
      by_contra hx_ne
      have : x ∈ Pset.erase 0 := Finset.mem_erase.mpr ⟨hx_ne, hx⟩
      have hemp : Pset.erase 0 = ∅ := Finset.card_eq_zero.mp hM0
      rw [hemp] at this
      exact Finset.notMem_empty x this
    subst hx0
    simp only [map_zero, sub_self, norm_zero]
    positivity

/-- **Theorem 5 (Eqs. (54)–(64))**: For any symmetric finite point set
`Pset = {0, p_1, …, p_M} ⊂ ℝ^N` and `1 ≤ n ≤ N`, there exists an `n`-dimensional subspace
`A_E ⊆ ℝ^N` satisfying
`d^{(∞)}(Pset, A_E) ≤ 10 √(n · log M) · d^{(∞)}_n(Pset, ℝ^N)`. -/
theorem theorem_ellipsPlusDimReduct {N n : ℕ}
    (Pset : Finset (EuclideanSpace ℝ (Fin N))) (hsym : IsSymmetricPointSet Pset)
    (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    ∃ A_E : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
      Module.finrank ℝ A_E = n ∧
      dInfty (Pset : Set (EuclideanSpace ℝ (Fin N))) A_E.toAffineSubspace ≤
        10 * Real.sqrt ((n : ℝ) * Real.log ((Pset.erase 0).card : ℝ)) *
          dInftyWidth n (Pset : Set (EuclideanSpace ℝ (Fin N))) ⊤ := by
  have he_gt1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  obtain ⟨A_E, hA_dim, hbound⟩ :=
    theorem_ellipsPlusDimReduct_parametric Pset hsym hn1 hnN he_gt1 zero_lt_one
  set M := (Pset.erase 0).card
  let PsetS : Set (EuclideanSpace ℝ (Fin N)) := (Pset : Set (EuclideanSpace ℝ (Fin N)))
  let d := dInftyWidth n PsetS ⊤
  have hd_nn : 0 ≤ d := by
    dsimp [d]; rw [dInftyWidth_def]
    exact Real.sInf_nonneg (by rintro _ ⟨A, _, rfl⟩; exact dInfty_nonneg _ A.toAffineSubspace)
  refine ⟨A_E, hA_dim, ?_⟩
  by_cases hM2 : 2 ≤ M
  · refine hbound.trans (mul_le_mul_of_nonneg_right ?_ hd_nn)
    have hM_ge2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
    have hlogb_eq : Real.logb (Real.exp 1) (M : ℝ) = Real.log (M : ℝ) := by
      rw [Real.logb, Real.log_exp, div_one]
    have he_lt4 : Real.exp 1 < 4 := exp_one_lt_four_s4
    have hlog2_gt_half : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have h4 : Real.exp 1 < (2 : ℝ) ^ (2 : ℕ) := by linarith
      have hlog4 := Real.log_lt_log (Real.exp_pos 1) h4
      rw [Real.log_exp, Real.log_pow] at hlog4
      norm_num at hlog4
      linarith
    have hlogM_ge_half : (1 : ℝ) / 2 ≤ Real.log (M : ℝ) :=
      hlog2_gt_half.trans (Real.log_le_log (by norm_num) hM_ge2)
    have hceil_le : (⌈Real.log (M : ℝ)⌉₊ : ℝ) ≤ 3 * Real.log (M : ℝ) := by
      have h1 : (⌈Real.log (M : ℝ)⌉₊ : ℝ) < Real.log (M : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by linarith)
      linarith
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hsqrt_e : Real.sqrt (Real.exp 1) < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    have hsq_factor : (1 + Real.sqrt (Real.exp 1)) ^ 2 ≤ 9 := by
      nlinarith [Real.sqrt_nonneg (Real.exp 1)]
    have hm_le : ((n * ⌈Real.logb (Real.exp 1) (M : ℝ)⌉₊ : ℕ) : ℝ) ≤
        3 * ((n : ℝ) * Real.log (M : ℝ)) := by
      rw [Nat.cast_mul, hlogb_eq]
      calc
        (n : ℝ) * (⌈Real.log (M : ℝ)⌉₊ : ℝ)
          ≤ (n : ℝ) * (3 * Real.log (M : ℝ)) :=
              mul_le_mul_of_nonneg_left hceil_le (Nat.cast_nonneg n)
        _ = 3 * ((n : ℝ) * Real.log (M : ℝ)) := by ring
    have he_le_nlog : Real.exp 1 ≤ 8 * ((n : ℝ) * Real.log (M : ℝ)) := by
      have h1 : 1 ≤ 2 * ((n : ℝ) * Real.log (M : ℝ)) := by nlinarith
      linarith
    have hrad_le : (1 + 1) * (1 + Real.sqrt (Real.exp 1)) ^ 2 *
        ((n * ⌈Real.logb (Real.exp 1) (M : ℝ)⌉₊ : ℕ) : ℝ) + Real.exp 1 ≤
        100 * ((n : ℝ) * Real.log (M : ℝ)) := by
      nlinarith [mul_nonneg (Nat.cast_nonneg n) (show (0 : ℝ) ≤ Real.log (M : ℝ) by linarith)]
    calc
      Real.sqrt ((1 + 1) * (1 + Real.sqrt (Real.exp 1)) ^ 2 *
          ((n * ⌈Real.logb (Real.exp 1) (M : ℝ)⌉₊ : ℕ) : ℝ) + Real.exp 1)
        ≤ Real.sqrt (100 * ((n : ℝ) * Real.log (M : ℝ))) := Real.sqrt_le_sqrt hrad_le
      _ = Real.sqrt 100 * Real.sqrt ((n : ℝ) * Real.log (M : ℝ)) :=
          Real.sqrt_mul (by norm_num) _
      _ = 10 * Real.sqrt ((n : ℝ) * Real.log (M : ℝ)) := by
          have h100 : Real.sqrt 100 = 10 := by
            rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [h100]
  · have hM_ne1 : M ≠ 1 := symmetric_erase_zero_card_ne_one_s4 hsym
    have hM0 : M = 0 := by omega
    refine dInfty_le_of_forall (by positivity) fun x hx ↦ ?_
    rw [affineProj_toAffineSubspace]
    have hx0 : x = 0 := by
      by_contra hx_ne
      have : x ∈ Pset.erase 0 := Finset.mem_erase.mpr ⟨hx_ne, hx⟩
      have hemp : Pset.erase 0 = ∅ := Finset.card_eq_zero.mp hM0
      rw [hemp] at this
      exact Finset.notMem_empty x this
    subst hx0
    simp only [map_zero, sub_self, norm_zero]
    positivity

/-- **Section 2.2 (Reduction for General Non-Symmetric Point Sets)**: Given any nonempty finite
point set `P ⊂ ℝ^N` (not necessarily symmetric or containing `0`) and `1 ≤ n ≤ N`, applying
Theorem 5 to the symmetrized point set `P̄ = symmetrizeFinset P` and translating by the centroid
`p̄ = pointMean P` produces an `n`-dimensional affine subspace `A_aff` satisfying
`d^{(∞)}(P, A_aff) ≤ 20 √(n · log |P̄ \ {0}|) · d^{(∞)}_n(P, ℝ^N)`. -/
theorem theorem_ellipsPlusDimReduct_general {N n : ℕ}
    (P : Finset (EuclideanSpace ℝ (Fin N))) (hP : P.Nonempty)
    (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    ∃ (A_aff : AffineSubspace ℝ (EuclideanSpace ℝ (Fin N))) (_ : Nonempty A_aff),
      Module.finrank ℝ A_aff.direction = n ∧
      dInfty (P : Set (EuclideanSpace ℝ (Fin N))) A_aff ≤
        20 * Real.sqrt ((n : ℝ) * Real.log (((symmetrizeFinset P).erase 0).card : ℝ)) *
          dInftyWidth n (P : Set (EuclideanSpace ℝ (Fin N))) ⊤ := by
  let Pbar := symmetrizeFinset P
  have hsym : IsSymmetricPointSet Pbar := symmetrizeFinset_isSymmetric_s4 P
  obtain ⟨A_E, hA_dim, hbound_bar⟩ := theorem_ellipsPlusDimReduct Pbar hsym hn1 hnN
  let A_aff : AffineSubspace ℝ (EuclideanSpace ℝ (Fin N)) :=
    AffineSubspace.mk' (pointMean P) A_E
  have : Nonempty A_aff := ⟨⟨pointMean P, AffineSubspace.self_mem_mk' _ _⟩⟩
  have hA_dir : Module.finrank ℝ A_aff.direction = n := by
    rw [AffineSubspace.direction_mk']; exact hA_dim
  have hshift_sub : (fun y ↦ y - pointMean P) '' (P : Set (EuclideanSpace ℝ (Fin N))) ⊆
      (Pbar : Set (EuclideanSpace ℝ (Fin N))) := by
    rintro _ ⟨y, hyP, rfl⟩
    rw [Finset.mem_coe]
    simp only [Pbar, symmetrizeFinset_def, Finset.mem_union, Finset.mem_image,
      Finset.mem_singleton]
    exact Or.inl (Or.inl ⟨y, hyP, rfl⟩)
  have hproj_trans : ∀ y : EuclideanSpace ℝ (Fin N),
      ‖y - affineProj A_aff y‖ = ‖(y - pointMean P) - A_E.starProjection (y - pointMean P)‖ := by
    intro y
    rw [affineProj_mk'_eq]
    have heq : y - (A_E.starProjection y + (pointMean P - A_E.starProjection (pointMean P))) =
        (y - pointMean P) - A_E.starProjection (y - pointMean P) := by
      rw [map_sub]; abel
    rw [heq]
  have hd_shift : dInfty (P : Set (EuclideanSpace ℝ (Fin N))) A_aff ≤
      dInfty (Pbar : Set (EuclideanSpace ℝ (Fin N))) A_E.toAffineSubspace := by
    refine dInfty_le_of_forall (dInfty_nonneg _ _) fun y hyP ↦ ?_
    rw [hproj_trans y, ← affineProj_toAffineSubspace]
    have hbdd : BddAbove ((fun z ↦ ‖z - affineProj A_E.toAffineSubspace z‖) ''
        (Pbar : Set (EuclideanSpace ℝ (Fin N)))) :=
      (Pbar.finite_toSet.image _).bddAbove
    exact le_dInfty_of_bddAbove hbdd (hshift_sub ⟨y, hyP, rfl⟩)
  have hw_bar : dInftyWidth n (Pbar : Set (EuclideanSpace ℝ (Fin N))) ⊤ ≤
      2 * dInftyWidth n (P : Set (EuclideanSpace ℝ (Fin N))) ⊤ :=
    widthBasics_part3 P hP hnN
  refine ⟨A_aff, ‹Nonempty A_aff›, hA_dir, ?_⟩
  calc
    dInfty (P : Set (EuclideanSpace ℝ (Fin N))) A_aff
      ≤ dInfty (Pbar : Set (EuclideanSpace ℝ (Fin N))) A_E.toAffineSubspace := hd_shift
    _ ≤ 10 * Real.sqrt ((n : ℝ) * Real.log ((Pbar.erase 0).card : ℝ)) *
          dInftyWidth n (Pbar : Set (EuclideanSpace ℝ (Fin N))) ⊤ := hbound_bar
    _ ≤ 10 * Real.sqrt ((n : ℝ) * Real.log ((Pbar.erase 0).card : ℝ)) *
          (2 * dInftyWidth n (P : Set (EuclideanSpace ℝ (Fin N))) ⊤) :=
        mul_le_mul_of_nonneg_left hw_bar (by positivity)
    _ = 20 * Real.sqrt ((n : ℝ) * Real.log ((Pbar.erase 0).card : ℝ)) *
          dInftyWidth n (P : Set (EuclideanSpace ℝ (Fin N))) ⊤ := by ring

end Papers.arxiv_1312_1413
