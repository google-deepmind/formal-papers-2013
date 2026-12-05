module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Iwen, Felix Krahmer, "Fast Subspace
   Approximation via Greedy Least-Squares", arXiv:1312.1413 (v1),
   https://arxiv.org/abs/1312.1413. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_1312_1413.DimReduction
public import Papers.arxiv_1312_1413.WidthBasics
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Dimensionality-Reducing Subspace Embedding via Iterated Greedy Least-Squares

Formalization of Theorems 3 and 4 (Eqs. (45)–(53)) of Mark Iwen and Felix Krahmer,
*Fast Subspace Approximation via Greedy Least-Squares* (`arXiv:1312.1413v1`):

* **Joint Subspace Construction (`theorem_embedWidth_joint`)**: Iterating `greedySubset` for
  `K = ⌈log_ξ M⌉` rounds on a symmetric finite point set `Pset ⊂ ℝ^N` with `M = |Pset \ {0}|`
  and taking the span of the resulting `n`-dimensional subspaces (padded to dimension at least `n`
  when `K = 0`) produces a subspace `S ⊆ ℝ^N` of dimension `n ≤ dim S ≤ max n (n · ⌈log_ξ M⌉)`
  (in particular `dim S ≤ n · ⌈log_ξ M⌉` whenever `M ≥ 2`) that simultaneously satisfies both
  the `p = ∞` and `2 < p < ∞` approximation bounds.
* **Theorem 3 (Eqs. (45)–(49))**: `theorem_embedWidth`, proving
  `d^{(∞)}(Pset, S) ≤ √ξ · d^{(∞)}_n(Pset, ℝ^N)` and
  `d^{(∞)}_n(Pset, S) ≤ (1 + √ξ) · d^{(∞)}_n(Pset, ℝ^N)`.
* **Theorem 4 (Eqs. (50)–(53))**: `theorem_embedWidthlp`, proving
  simultaneously for all `p ∈ (2, ∞)` with explicit constant `C = 4` that
  `d^{(p)}(Pset, S) ≤ 4 ⌈log_ξ M⌉^{1/p} √ξ · d^{(p)}_n(Pset, ℝ^N)` and
  `d^{(p)}_n(Pset, S) ≤ (1 + 4 ⌈log_ξ M⌉^{1/p} √ξ) · d^{(p)}_n(Pset, ℝ^N)`.

## Main declarations

* `Papers.«arxiv-1312.1413».theorem_embedWidth_joint`
* `Papers.«arxiv-1312.1413».theorem_embedWidth`
* `Papers.«arxiv-1312.1413».theorem_embedWidthlp`

## Source correspondence

* `Kolm_Width_JVer_SUBMITTED.tex`, Section 3:
  - Theorem 3 -> `theorem_embedWidth`
  - Theorem 4 -> `theorem_embedWidthlp`
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_1312_1413

open scoped Papers.arxiv_1312_1413

/-! ### 1. Helper Lemmas for Subspace Projection and Width Comparison (Eqs. (47) & (51)) -/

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

private theorem exists_sup_submodule_finrank_eq_in {N n : ℕ}
    {W S : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (hWS : W ≤ S) (hWn : Module.finrank ℝ W ≤ n) (hnS : n ≤ Module.finrank ℝ S) :
    ∃ U : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
      W ≤ U ∧ U ≤ S ∧ Module.finrank ℝ U = n := by
  let W₀ : Submodule ℝ S := W.comap S.subtype
  have hW₀_map : W₀.map S.subtype = W :=
    Submodule.map_comap_eq_of_le (by rwa [Submodule.range_subtype])
  have hW₀_dim : Module.finrank ℝ W₀ = Module.finrank ℝ W := by
    rw [← hW₀_map]
    exact LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective S.subtype Subtype.val_injective W₀)
  have horth_sum := Submodule.finrank_add_finrank_orthogonal W₀
  set k := n - Module.finrank ℝ W
  have hk_le : k ≤ Module.finrank ℝ W₀ᗮ := by omega
  let b := Module.finBasis ℝ W₀ᗮ
  let v : Fin k → S := fun i ↦ (b (Fin.castLE hk_le i) : S)
  have hv_lin : LinearIndependent ℝ v := by
    have hb_lin : LinearIndependent ℝ (fun i : Fin k ↦ b (Fin.castLE hk_le i)) :=
      b.linearIndependent.comp _ (Fin.castLE_injective hk_le)
    exact (W₀ᗮ.subtype.linearIndependent_iff (Submodule.ker_subtype W₀ᗮ)).mpr hb_lin
  set V₀ := Submodule.span ℝ (Set.range v)
  have hV₀_le : V₀ ≤ W₀ᗮ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact (b (Fin.castLE hk_le i)).2
  have hV₀_dim : Module.finrank ℝ V₀ = k := by
    rw [finrank_span_eq_card hv_lin, Fintype.card_fin]
  have hdisj : Disjoint W₀ V₀ := by
    rw [Submodule.disjoint_def]
    intro x hxW hxV
    have h0 := Submodule.inner_right_of_mem_orthogonal hxW (hV₀_le hxV)
    exact inner_self_eq_zero.mp h0
  have hsup_dim : Module.finrank ℝ (W₀ ⊔ V₀ : Submodule ℝ S) = n := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq W₀ V₀
    rw [hdisj.eq_bot, finrank_bot, add_zero, hW₀_dim, hV₀_dim] at hsup
    omega
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := (W₀ ⊔ V₀).map S.subtype
  refine ⟨U, ?_, Submodule.map_subtype_le _ _, ?_⟩
  · rw [← hW₀_map]
    exact Submodule.map_mono le_sup_left
  · rw [← hsup_dim]
    exact LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective S.subtype Subtype.val_injective (W₀ ⊔ V₀)).symm

private theorem exists_gamma_projected_residual_le {N n : ℕ}
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin N))} (hnS : n ≤ Module.finrank ℝ S)
    (A : Gamma N n ⊤) :
    ∃ B : Gamma N n S, ∀ x : EuclideanSpace ℝ (Fin N),
      ‖x - affineProj B.toAffineSubspace x‖ ≤
        ‖x - S.starProjection x‖ + ‖x - affineProj A.toAffineSubspace x‖ := by
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := affineParallelSubspace A.toAffineSubspace
  let U_S : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := U.map S.starProjection.toLinearMap
  have hUS_le_S : U_S ≤ S := by
    rintro _ ⟨u, _, rfl⟩
    exact Submodule.starProjection_apply_mem S u
  have hU_dim : Module.finrank ℝ U = n :=
    (LinearEquiv.finrank_eq (LinearEquiv.ofEq U _ (affineParallelSubspace_def _))).trans
      A.finrank_eq
  have hUS_dim : Module.finrank ℝ U_S ≤ n :=
    (Submodule.finrank_map_le _ U).trans hU_dim.le
  obtain ⟨W_S, hUS_le_WS, hWS_le_S, hWS_dim⟩ :=
    exists_sup_submodule_finrank_eq_in hUS_le_S hUS_dim hnS
  let a_S : EuclideanSpace ℝ (Fin N) := S.starProjection (affineOffset A.toAffineSubspace)
  have haS_mem : a_S ∈ S := Submodule.starProjection_apply_mem S _
  let B_aff : AffineSubspace ℝ (EuclideanSpace ℝ (Fin N)) := AffineSubspace.mk' a_S W_S
  have hB_ne : Nonempty B_aff := ⟨⟨a_S, AffineSubspace.self_mem_mk' a_S W_S⟩⟩
  have hB_le : B_aff ≤ S.toAffineSubspace := by
    intro y hy
    rw [AffineSubspace.mem_mk', vsub_eq_sub] at hy
    have hsub : y - a_S ∈ S := hWS_le_S hy
    have heq : y = (y - a_S) + a_S := (sub_add_cancel y a_S).symm
    rw [heq]
    exact S.add_mem hsub haS_mem
  let B : Gamma N n S := {
    toAffineSubspace := B_aff
    nonempty := hB_ne
    le_subspace := hB_le
    finrank_eq := by dsimp [B_aff]; rw [AffineSubspace.direction_mk']; exact hWS_dim
  }
  refine ⟨B, fun x ↦ ?_⟩
  let y : EuclideanSpace ℝ (Fin N) := S.starProjection (affineProj A.toAffineSubspace x)
  have hy_mem : y ∈ B.toAffineSubspace := by
    dsimp [B, B_aff, y]
    rw [AffineSubspace.mem_mk', vsub_eq_sub, affineProj_def, map_add, add_sub_cancel_right]
    exact hUS_le_WS ⟨U.starProjection x, Submodule.starProjection_apply_mem U x, rfl⟩
  have hproj_dist : ‖S.starProjection x - y‖ ≤ ‖x - affineProj A.toAffineSubspace x‖ := by
    dsimp [y]
    rw [← map_sub]
    exact Submodule.norm_starProjection_apply_le S (x - affineProj A.toAffineSubspace x)
  calc
    ‖x - affineProj B.toAffineSubspace x‖
      ≤ ‖x - y‖ := norm_sub_affineProj_le_of_mem B.toAffineSubspace x hy_mem
    _ ≤ ‖x - S.starProjection x‖ + ‖S.starProjection x - y‖ :=
        norm_sub_le_norm_sub_add_norm_sub x (S.starProjection x) y
    _ ≤ ‖x - S.starProjection x‖ + ‖x - affineProj A.toAffineSubspace x‖ :=
        add_le_add_right hproj_dist _

/-- **Eq. (47)**: For any subspace `S ⊆ ℝ^N` of dimension `≥ n`,
`d^{(∞)}_n(Pset, S) ≤ d^{(∞)}(Pset, S) + d^{(∞)}_n(Pset, ℝ^N)`. -/
theorem dInftyWidth_le_dInfty_add_dInftyWidth {N n : ℕ}
    (Pset : Finset (EuclideanSpace ℝ (Fin N)))
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin N))} (hnS : n ≤ Module.finrank ℝ S) :
    dInftyWidth n (Pset : Set (EuclideanSpace ℝ (Fin N))) S ≤
      dInfty (Pset : Set (EuclideanSpace ℝ (Fin N))) S.toAffineSubspace +
        dInftyWidth n (Pset : Set (EuclideanSpace ℝ (Fin N))) ⊤ := by
  have hnN : n ≤ N := by
    have hSN : Module.finrank ℝ S ≤ N := by
      simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le S
    omega
  rw [← sub_le_iff_le_add', dInftyWidth_def]
  have hne : ((fun A : Gamma N n ⊤ ↦
      dInfty (Pset : Set (EuclideanSpace ℝ (Fin N))) A.toAffineSubspace) '' Set.univ).Nonempty := by
    obtain ⟨A₀⟩ := exists_gamma (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (by simpa using hnN)
    exact ⟨_, ⟨A₀, Set.mem_univ A₀, rfl⟩⟩
  refine le_csInf hne ?_
  rintro _ ⟨A, _, rfl⟩
  rw [sub_le_iff_le_add']
  obtain ⟨B, hB⟩ := exists_gamma_projected_residual_le hnS A
  have hbddS : BddAbove ((fun x ↦ ‖x - affineProj S.toAffineSubspace x‖) ''
      (Pset : Set (EuclideanSpace ℝ (Fin N)))) :=
    (Pset.finite_toSet.image _).bddAbove
  have hbddA : BddAbove ((fun x ↦ ‖x - affineProj A.toAffineSubspace x‖) ''
      (Pset : Set (EuclideanSpace ℝ (Fin N)))) :=
    (Pset.finite_toSet.image _).bddAbove
  have hd_le : dInfty (Pset : Set (EuclideanSpace ℝ (Fin N))) B.toAffineSubspace ≤
      dInfty (Pset : Set (EuclideanSpace ℝ (Fin N))) S.toAffineSubspace +
        dInfty (Pset : Set (EuclideanSpace ℝ (Fin N))) A.toAffineSubspace := by
    refine dInfty_le_of_forall
      (add_nonneg (dInfty_nonneg _ _) (dInfty_nonneg _ _)) fun x hx ↦ ?_
    calc
      ‖x - affineProj B.toAffineSubspace x‖
        ≤ ‖x - S.starProjection x‖ + ‖x - affineProj A.toAffineSubspace x‖ := hB x
      _ = ‖x - affineProj S.toAffineSubspace x‖ + ‖x - affineProj A.toAffineSubspace x‖ := by
          rw [affineProj_toAffineSubspace]
      _ ≤ dInfty (Pset : Set (EuclideanSpace ℝ (Fin N))) S.toAffineSubspace +
            dInfty (Pset : Set (EuclideanSpace ℝ (Fin N))) A.toAffineSubspace :=
          add_le_add (le_dInfty_of_bddAbove hbddS hx) (le_dInfty_of_bddAbove hbddA hx)
  exact (dInftyWidth_le_dInfty B).trans hd_le

/-- **Eq. (51)**: For any subspace `S ⊆ ℝ^N` of dimension `≥ n` and `1 ≤ p`,
`d^{(p)}_n(Pset, S) ≤ d^{(p)}(Pset, S) + d^{(p)}_n(Pset, ℝ^N)`. -/
theorem finsetDLpWidth_le_finsetDLp_add_finsetDLpWidth {N n : ℕ}
    (Pset : Finset (EuclideanSpace ℝ (Fin N)))
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin N))} (hnS : n ≤ Module.finrank ℝ S)
    {p : ℝ} (hp : 1 ≤ p) :
    finsetDLpWidth n Pset S p ≤
      finsetDLp Pset S.toAffineSubspace p + finsetDLpWidth n Pset ⊤ p := by
  have hnN : n ≤ N := by
    have hSN : Module.finrank ℝ S ≤ N := by
      simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le S
    omega
  rw [← sub_le_iff_le_add', finsetDLpWidth_def]
  have hne : ((fun A : Gamma N n ⊤ ↦
      finsetDLp Pset A.toAffineSubspace p) '' Set.univ).Nonempty := by
    obtain ⟨A₀⟩ := exists_gamma (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (by simpa using hnN)
    exact ⟨_, ⟨A₀, Set.mem_univ A₀, rfl⟩⟩
  refine le_csInf hne ?_
  rintro _ ⟨A, _, rfl⟩
  rw [sub_le_iff_le_add']
  obtain ⟨B, hB⟩ := exists_gamma_projected_residual_le hnS A
  have hp_pos : 0 < p := by linarith
  have hmink := Real.Lp_add_le Pset
    (fun x ↦ ‖x - affineProj S.toAffineSubspace x‖)
    (fun x ↦ ‖x - affineProj A.toAffineSubspace x‖) hp
  have hmono : finsetDLp Pset B.toAffineSubspace p ≤
      (∑ x ∈ Pset,
        |‖x - affineProj S.toAffineSubspace x‖ +
          ‖x - affineProj A.toAffineSubspace x‖| ^ p) ^ (1 / p) := by
    rw [finsetDLp_def]
    refine Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) ?_ (by positivity)
    refine Finset.sum_le_sum fun x _ ↦ Real.rpow_le_rpow (norm_nonneg _) ?_ hp_pos.le
    rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
      affineProj_toAffineSubspace]
    exact hB x
  have hsum_eq : (∑ x ∈ Pset,
      |‖x - affineProj S.toAffineSubspace x‖ +
        ‖x - affineProj A.toAffineSubspace x‖| ^ p) ^ (1 / p) ≤
      finsetDLp Pset S.toAffineSubspace p + finsetDLp Pset A.toAffineSubspace p := by
    have hs1 : (∑ x ∈ Pset, |‖x - affineProj S.toAffineSubspace x‖| ^ p) ^ (1 / p) =
        finsetDLp Pset S.toAffineSubspace p := by
      rw [finsetDLp_def]
      simp_rw [abs_of_nonneg (norm_nonneg _)]
    have hs2 : (∑ x ∈ Pset, |‖x - affineProj A.toAffineSubspace x‖| ^ p) ^ (1 / p) =
        finsetDLp Pset A.toAffineSubspace p := by
      rw [finsetDLp_def]
      simp_rw [abs_of_nonneg (norm_nonneg _)]
    rwa [hs1, hs2] at hmink
  exact (finsetDLpWidth_le_finsetDLp B).trans (hmono.trans hsum_eq)

private theorem finsetDLpWidth_mono_of_subset {N n : ℕ}
    {R Pset : Finset (EuclideanSpace ℝ (Fin N))} (hRP : R ⊆ Pset)
    {p : ℝ} (hp : 0 < p) (hnN : n ≤ N) :
    finsetDLpWidth n R ⊤ p ≤ finsetDLpWidth n Pset ⊤ p := by
  rw [finsetDLpWidth_def, finsetDLpWidth_def]
  have hne : ((fun A : Gamma N n ⊤ ↦
      finsetDLp Pset A.toAffineSubspace p) '' Set.univ).Nonempty := by
    obtain ⟨A₀⟩ := exists_gamma (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (by simpa using hnN)
    exact ⟨_, ⟨A₀, Set.mem_univ A₀, rfl⟩⟩
  refine le_csInf hne ?_
  rintro _ ⟨A, _, rfl⟩
  have hd_le : finsetDLp R A.toAffineSubspace p ≤ finsetDLp Pset A.toAffineSubspace p := by
    rw [finsetDLp_def, finsetDLp_def]
    exact Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (Finset.sum_le_sum_of_subset_of_nonneg hRP
        (fun _ _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
      (by positivity)
  exact (finsetDLpWidth_le_finsetDLp A).trans hd_le

/-! ### 2. Symmetric Point-Set Enumeration and Greedy Iteration -/

private theorem symmetric_erase_zero_card_ne_one {N : ℕ}
    {R : Finset (EuclideanSpace ℝ (Fin N))} (hsym : IsSymmetricPointSet R) :
    (R.erase 0).card ≠ 1 := by
  intro hcard
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hcard
  have hx_mem : x ∈ R.erase 0 := by rw [hx_eq]; exact Finset.mem_singleton_self x
  have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx_mem).1
  have hxR : x ∈ R := (Finset.mem_erase.mp hx_mem).2
  obtain ⟨_, hneg⟩ := (isSymmetricPointSet_iff R).mp hsym
  have hnegR : -x ∈ R := hneg x hxR
  have hneg0 : -x ≠ 0 := neg_ne_zero.mpr hx0
  have hneg_mem : -x ∈ R.erase 0 := Finset.mem_erase.mpr ⟨hneg0, hnegR⟩
  rw [hx_eq, Finset.mem_singleton] at hneg_mem
  have h2x : (2 : ℝ) • x = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr hneg_mem.symm
  rcases smul_eq_zero.mp h2x with h2 | hx0'
  · norm_num at h2
  · exact hx0 hx0'

private noncomputable def enumEraseZero {N : ℕ}
    (R : Finset (EuclideanSpace ℝ (Fin N))) :
    Fin (R.erase 0).card → EuclideanSpace ℝ (Fin N) :=
  fun j ↦ ((R.erase 0).equivFin.symm j).1

private theorem enumEraseZero_injective {N : ℕ}
    (R : Finset (EuclideanSpace ℝ (Fin N))) :
    Function.Injective (enumEraseZero R) := by
  intro i j hij
  exact (R.erase 0).equivFin.symm.injective (Subtype.ext hij)

private theorem enumEraseZero_ne_zero {N : ℕ}
    (R : Finset (EuclideanSpace ℝ (Fin N))) (j : Fin (R.erase 0).card) :
    enumEraseZero R j ≠ 0 :=
  (Finset.mem_erase.mp ((R.erase 0).equivFin.symm j).2).1

private theorem insert_zero_image_enumEraseZero {N : ℕ}
    {R : Finset (EuclideanSpace ℝ (Fin N))} (h0 : (0 : EuclideanSpace ℝ (Fin N)) ∈ R) :
    R = insert 0 (Finset.univ.image (enumEraseZero R)) := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, enumEraseZero]
  constructor
  · intro hx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · right
      let y : R.erase 0 := ⟨x, Finset.mem_erase.mpr ⟨hx0, hx⟩⟩
      exact ⟨(R.erase 0).equivFin y, by simp [y]⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · exact h0
    · exact (Finset.mem_erase.mp ((R.erase 0).equivFin.symm j).2).2

private structure GreedyStepState (N : ℕ) where
  rem : Finset (EuclideanSpace ℝ (Fin N))
  subspace : Submodule ℝ (EuclideanSpace ℝ (Fin N))
  selected : Finset (EuclideanSpace ℝ (Fin N))

private noncomputable def greedyAdvance {N : ℕ} (n : ℕ) (hnN : n ≤ N) (ξ : ℝ)
    (st : GreedyStepState N) : GreedyStepState N :=
  let P := enumEraseZero st.rem
  let S := svdSubspace P n hnN
  let P' := greedySubset P n hnN ξ
  { rem := insert 0 (st.rem \ P')
    subspace := S
    selected := P' }

private noncomputable def greedyIter {N : ℕ} (Pset : Finset (EuclideanSpace ℝ (Fin N)))
    (n : ℕ) (hnN : n ≤ N) (ξ : ℝ) : ℕ → GreedyStepState N
  | 0 => { rem := Pset, subspace := ⊥, selected := {0} }
  | k + 1 => greedyAdvance n hnN ξ (greedyIter Pset n hnN ξ k)

private theorem greedyIter_rem_isSymmetric {N : ℕ}
    {Pset : Finset (EuclideanSpace ℝ (Fin N))} (hsym : IsSymmetricPointSet Pset)
    (n : ℕ) (hnN : n ≤ N) (ξ : ℝ) (k : ℕ) :
    IsSymmetricPointSet (greedyIter Pset n hnN ξ k).rem := by
  induction k with
  | zero => exact hsym
  | succ k ih =>
    rw [isSymmetricPointSet_iff]
    refine ⟨Finset.mem_insert_self 0 _, fun x hx ↦ ?_⟩
    simp only [greedyIter, greedyAdvance, Finset.mem_insert, Finset.mem_sdiff] at hx ⊢
    rcases hx with rfl | ⟨hx_rem, hx_not⟩
    · left; simp
    · right
      obtain ⟨_, hneg_rem⟩ := (isSymmetricPointSet_iff _).mp ih
      obtain ⟨_, hneg_sel⟩ := (isSymmetricPointSet_iff _).mp
        (greedySubset_isSymmetric (enumEraseZero (greedyIter Pset n hnN ξ k).rem) hnN ξ)
      refine ⟨hneg_rem x hx_rem, fun hneg_mem ↦ hx_not ?_⟩
      simpa using hneg_sel (-x) hneg_mem

private theorem greedyIter_rem_subset {N : ℕ}
    {Pset : Finset (EuclideanSpace ℝ (Fin N))}
    (h0 : (0 : EuclideanSpace ℝ (Fin N)) ∈ Pset)
    (n : ℕ) (hnN : n ≤ N) (ξ : ℝ) (k : ℕ) :
    (greedyIter Pset n hnN ξ k).rem ⊆ Pset := by
  induction k with
  | zero => exact Finset.Subset.rfl
  | succ k ih =>
    intro x hx
    simp only [greedyIter, greedyAdvance, Finset.mem_insert, Finset.mem_sdiff] at hx
    rcases hx with rfl | ⟨hx_rem, _⟩
    · exact h0
    · exact ih hx_rem

private theorem greedyIter_rem_erase_card_step {N : ℕ}
    {Pset : Finset (EuclideanSpace ℝ (Fin N))} (hsym : IsSymmetricPointSet Pset)
    (n : ℕ) (hnN : n ≤ N) {ξ : ℝ} (hξ : 1 < ξ) (k : ℕ) :
    (((greedyIter Pset n hnN ξ (k + 1)).rem.erase 0).card : ℝ) ≤
      (((greedyIter Pset n hnN ξ k).rem.erase 0).card : ℝ) / ξ := by
  let R := (greedyIter Pset n hnN ξ k).rem
  have hR_sym : IsSymmetricPointSet R := greedyIter_rem_isSymmetric hsym n hnN ξ k
  obtain ⟨h0R, _⟩ := (isSymmetricPointSet_iff R).mp hR_sym
  let P := enumEraseZero R
  let P' := greedySubset P n hnN ξ
  have hR_eq : R = insert 0 (Finset.univ.image P) := insert_zero_image_enumEraseZero h0R
  have hP'_sub : P' ⊆ R :=
    greedySubset_subset hR_eq hR_sym hnN ξ
  have h0_P' : (0 : EuclideanSpace ℝ (Fin N)) ∈ P' :=
    ((isSymmetricPointSet_iff P').mp (greedySubset_isSymmetric P hnN ξ)).1
  have hcard_P' : ⌈(1 - 1 / ξ) * ((R.erase 0).card : ℝ)⌉₊ + 1 ≤ P'.card :=
    card_greedySubset_ge (enumEraseZero_injective R) (enumEraseZero_ne_zero R) hnN hξ
  have herase_next : (greedyIter Pset n hnN ξ (k + 1)).rem.erase 0 = R \ P' := by
    ext x
    simp only [greedyIter, greedyAdvance, R, P, P', Finset.mem_erase, Finset.mem_insert,
      Finset.mem_sdiff]
    constructor
    · rintro ⟨hx0, rfl | ⟨hxR, hxP'⟩⟩
      · exact (hx0 rfl).elim
      · exact ⟨hxR, hxP'⟩
    · rintro ⟨hxR, hxP'⟩
      exact ⟨fun h ↦ hxP' (by rw [h]; exact h0_P'), Or.inr ⟨hxR, hxP'⟩⟩
  have hR_card : R.card = (R.erase 0).card + 1 :=
    (Finset.card_erase_add_one h0R).symm
  have hdiff_card := Finset.card_sdiff_add_card_eq_card hP'_sub
  have hnext_nat : ((greedyIter Pset n hnN ξ (k + 1)).rem.erase 0).card ≤
      (R.erase 0).card - ⌈(1 - 1 / ξ) * ((R.erase 0).card : ℝ)⌉₊ := by
    rw [herase_next]
    omega
  have hceil_le : ⌈(1 - 1 / ξ) * ((R.erase 0).card : ℝ)⌉₊ ≤ (R.erase 0).card := by
    rw [Nat.ceil_le]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _)
      (by have : 0 < 1 / ξ := one_div_pos.mpr (by linarith); linarith)
  have hξ_pos : 0 < ξ := by linarith
  calc
    (((greedyIter Pset n hnN ξ (k + 1)).rem.erase 0).card : ℝ)
      ≤ (((R.erase 0).card - ⌈(1 - 1 / ξ) * ((R.erase 0).card : ℝ)⌉₊ : ℕ) : ℝ) := by
          exact_mod_cast hnext_nat
    _ = ((R.erase 0).card : ℝ) - (⌈(1 - 1 / ξ) * ((R.erase 0).card : ℝ)⌉₊ : ℝ) :=
          Nat.cast_sub hceil_le
    _ ≤ ((R.erase 0).card : ℝ) - (1 - 1 / ξ) * ((R.erase 0).card : ℝ) := by
          linarith [Nat.le_ceil ((1 - 1 / ξ) * ((R.erase 0).card : ℝ))]
    _ = ((R.erase 0).card : ℝ) / ξ := by ring

private theorem greedyIter_rem_erase_card_le {N : ℕ}
    {Pset : Finset (EuclideanSpace ℝ (Fin N))} (hsym : IsSymmetricPointSet Pset)
    (n : ℕ) (hnN : n ≤ N) {ξ : ℝ} (hξ : 1 < ξ) (k : ℕ) :
    (((greedyIter Pset n hnN ξ k).rem.erase 0).card : ℝ) ≤
      ((Pset.erase 0).card : ℝ) / ξ ^ k := by
  induction k with
  | zero => simp [greedyIter]
  | succ k ih =>
    have hξ_pos : 0 < ξ := by linarith
    calc
      (((greedyIter Pset n hnN ξ (k + 1)).rem.erase 0).card : ℝ)
        ≤ (((greedyIter Pset n hnN ξ k).rem.erase 0).card : ℝ) / ξ :=
            greedyIter_rem_erase_card_step hsym n hnN hξ k
      _ ≤ (((Pset.erase 0).card : ℝ) / ξ ^ k) / ξ :=
            div_le_div_of_nonneg_right ih hξ_pos.le
      _ = ((Pset.erase 0).card : ℝ) / ξ ^ (k + 1) := by
            rw [div_div, pow_succ]

private theorem greedyIter_rem_K_eq_singleton {N : ℕ}
    {Pset : Finset (EuclideanSpace ℝ (Fin N))} (hsym : IsSymmetricPointSet Pset)
    (n : ℕ) (hnN : n ≤ N) {ξ : ℝ} (hξ : 1 < ξ) :
    (greedyIter Pset n hnN ξ ⌈Real.logb ξ ((Pset.erase 0).card : ℝ)⌉₊).rem = {0} := by
  set M := (Pset.erase 0).card
  set K := ⌈Real.logb ξ (M : ℝ)⌉₊
  let RK := (greedyIter Pset n hnN ξ K).rem
  have hRK_sym : IsSymmetricPointSet RK := greedyIter_rem_isSymmetric hsym n hnN ξ K
  obtain ⟨h0_RK, _⟩ := (isSymmetricPointSet_iff RK).mp hRK_sym
  have herase_zero : (RK.erase 0).card = 0 := by
    by_cases hM0 : M = 0
    · have hle : ((RK.erase 0).card : ℝ) ≤ (M : ℝ) / ξ ^ K :=
        greedyIter_rem_erase_card_le hsym n hnN hξ K
      rw [hM0, Nat.cast_zero, zero_div] at hle
      exact Nat.eq_zero_of_le_zero (by exact_mod_cast hle)
    · have hM_ne1 : M ≠ 1 := symmetric_erase_zero_card_ne_one hsym
      have hM_ge2 : 2 ≤ M := by omega
      have hM_gt1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
      have hξ_pos : 0 < ξ := by linarith
      have hlog_le : Real.logb ξ (M : ℝ) ≤ (K : ℝ) := Nat.le_ceil _
      have hM_le_pow : (M : ℝ) ≤ ξ ^ K := by
        calc
          (M : ℝ) = ξ ^ Real.logb ξ (M : ℝ) :=
            (Real.rpow_logb hξ_pos hξ.ne' (show (0 : ℝ) < (M : ℝ) by linarith)).symm
          _ ≤ ξ ^ (K : ℝ) := Real.rpow_le_rpow_of_exponent_le hξ.le hlog_le
          _ = ξ ^ K := Real.rpow_natCast ξ K
      have hle1 : ((RK.erase 0).card : ℝ) ≤ 1 := by
        calc
          ((RK.erase 0).card : ℝ) ≤ (M : ℝ) / ξ ^ K :=
            greedyIter_rem_erase_card_le hsym n hnN hξ K
          _ ≤ 1 := (div_le_one (pow_pos hξ_pos K)).mpr hM_le_pow
      have hnat_le1 : (RK.erase 0).card ≤ 1 := by exact_mod_cast hle1
      have hne1 : (RK.erase 0).card ≠ 1 := symmetric_erase_zero_card_ne_one hRK_sym
      omega
  have herase_empty : RK.erase 0 = ∅ := Finset.card_eq_zero.mp herase_zero
  ext x
  simp only [Finset.mem_singleton]
  constructor
  · intro hx
    by_contra hx0
    have : x ∈ RK.erase 0 := Finset.mem_erase.mpr ⟨hx0, hx⟩
    rw [herase_empty] at this
    exact Finset.notMem_empty x this
  · rintro rfl
    exact h0_RK

private theorem exists_mem_greedyIter_selected_of_ne_zero {N : ℕ}
    {Pset : Finset (EuclideanSpace ℝ (Fin N))} (hsym : IsSymmetricPointSet Pset)
    (n : ℕ) (hnN : n ≤ N) {ξ : ℝ} (hξ : 1 < ξ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ Pset) (hx0 : x ≠ 0) :
    ∃ k ∈ Finset.Icc 1 ⌈Real.logb ξ ((Pset.erase 0).card : ℝ)⌉₊,
      x ∈ (greedyIter Pset n hnN ξ (k - 1)).rem ∧
      x ∈ (greedyIter Pset n hnN ξ k).selected := by
  set K := ⌈Real.logb ξ ((Pset.erase 0).card : ℝ)⌉₊
  have hnot_K : x ∉ (greedyIter Pset n hnN ξ K).rem := by
    rw [greedyIter_rem_K_eq_singleton hsym n hnN hξ, Finset.mem_singleton]
    exact hx0
  have hstep : ∀ m : ℕ, x ∈ (greedyIter Pset n hnN ξ 0).rem →
      x ∉ (greedyIter Pset n hnN ξ m).rem →
      ∃ k ∈ Finset.Icc 1 m,
        x ∈ (greedyIter Pset n hnN ξ (k - 1)).rem ∧
        x ∈ (greedyIter Pset n hnN ξ k).selected := by
    intro m hx_start hx_end
    induction m with
    | zero => exact (hx_end hx_start).elim
    | succ m ih =>
      by_cases hxm : x ∈ (greedyIter Pset n hnN ξ m).rem
      · refine ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hxm, ?_⟩
        simp only [greedyIter, greedyAdvance, Finset.mem_insert, Finset.mem_sdiff] at hx_end
        push Not at hx_end
        exact hx_end.2 hxm
      · obtain ⟨k, hk_mem, hk_rem, hk_sel⟩ := ih hxm
        rw [Finset.mem_Icc] at hk_mem
        exact ⟨k, Finset.mem_Icc.mpr ⟨hk_mem.1, by omega⟩, hk_rem, hk_sel⟩
  exact hstep K hx hnot_K

private theorem finrank_iSup_Icc_le {N n : ℕ}
    (f : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    (hf : ∀ k : ℕ, 1 ≤ k → Module.finrank ℝ (f k) ≤ n) (K : ℕ) :
    Module.finrank ℝ
      (⨆ k ∈ Finset.Icc 1 K, f k : Submodule ℝ (EuclideanSpace ℝ (Fin N))) ≤ n * K := by
  induction K with
  | zero =>
    have hempty : Finset.Icc 1 0 = ∅ := by decide
    have hbot : (⨆ k ∈ Finset.Icc 1 0, f k : Submodule ℝ (EuclideanSpace ℝ (Fin N))) = ⊥ :=
      le_antisymm (iSup₂_le fun k hk ↦ by rw [hempty] at hk; exact (Finset.notMem_empty k hk).elim)
        bot_le
    rw [hbot, finrank_bot, mul_zero]
  | succ K ih =>
    have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hsup_eq : (⨆ k ∈ Finset.Icc 1 (K + 1), f k : Submodule ℝ (EuclideanSpace ℝ (Fin N))) =
        f (K + 1) ⊔ (⨆ k ∈ Finset.Icc 1 K, f k : Submodule ℝ (EuclideanSpace ℝ (Fin N))) := by
      rw [hIcc, Finset.iSup_insert]
    rw [hsup_eq]
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq
      (f (K + 1)) (⨆ k ∈ Finset.Icc 1 K, f k : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
    have hfk := hf (K + 1) (by omega)
    nlinarith

private theorem finset_sum_biUnion_le {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) {g : β → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ∑ x ∈ s.biUnion t, g x ≤ ∑ a ∈ s, ∑ x ∈ t a, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := g)
    have hinter : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, g x := Finset.sum_nonneg fun x _ ↦ hg x
    linarith

private theorem norm_sub_starProjection_le_of_le {N : ℕ}
    {W S : Submodule ℝ (EuclideanSpace ℝ (Fin N))} (hWS : W ≤ S)
    (x : EuclideanSpace ℝ (Fin N)) :
    ‖x - S.starProjection x‖ ≤ ‖x - W.starProjection x‖ := by
  rw [← affineProj_toAffineSubspace]
  refine norm_sub_affineProj_le_of_mem S.toAffineSubspace x ?_
  exact hWS (Submodule.starProjection_apply_mem W x)

/-! ### 3. Main Subspace Embedding Theorems (Theorems 3 and 4) -/

private noncomputable def embedSubspaceRaw {N : ℕ}
    (Pset : Finset (EuclideanSpace ℝ (Fin N))) (n : ℕ) (hnN : n ≤ N) (ξ : ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  ⨆ k ∈ Finset.Icc 1 ⌈Real.logb ξ ((Pset.erase 0).card : ℝ)⌉₊,
    (greedyIter Pset n hnN ξ k).subspace

private noncomputable def embedSubspace {N : ℕ}
    (Pset : Finset (EuclideanSpace ℝ (Fin N))) (n : ℕ) (hnN : n ≤ N) (ξ : ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  let S₀ := embedSubspaceRaw Pset n hnN ξ
  if h : n ≤ Module.finrank ℝ S₀ then S₀
  else (exists_sup_submodule_finrank_eq_in (le_top : S₀ ≤ ⊤) (Nat.le_of_not_ge h)
    (by simp only [finrank_top, finrank_euclideanSpace_fin]; exact hnN)).choose

private theorem embedSubspace_spec {N : ℕ}
    (Pset : Finset (EuclideanSpace ℝ (Fin N))) (n : ℕ) (hnN : n ≤ N) (ξ : ℝ) :
    let S := embedSubspace Pset n hnN ξ
    n ≤ Module.finrank ℝ S ∧
    Module.finrank ℝ S ≤ max n (n * ⌈Real.logb ξ ((Pset.erase 0).card : ℝ)⌉₊) ∧
    ∀ k ∈ Finset.Icc 1 ⌈Real.logb ξ ((Pset.erase 0).card : ℝ)⌉₊,
      (greedyIter Pset n hnN ξ k).subspace ≤ S := by
  set K := ⌈Real.logb ξ ((Pset.erase 0).card : ℝ)⌉₊
  let S₀ := embedSubspaceRaw Pset n hnN ξ
  have hS₀_dim : Module.finrank ℝ S₀ ≤ n * K := by
    refine finrank_iSup_Icc_le (fun k ↦ (greedyIter Pset n hnN ξ k).subspace) (fun k hk ↦ ?_) K
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [greedyIter, greedyAdvance]
    exact (finrank_svdSubspace _ n hnN).le
  have hle_S₀ : ∀ k ∈ Finset.Icc 1 K, (greedyIter Pset n hnN ξ k).subspace ≤ S₀ := by
    intro k hk
    exact le_iSup₂ (f := fun k (_ : k ∈ Finset.Icc 1 K) ↦
      (greedyIter Pset n hnN ξ k).subspace) k hk
  by_cases h : n ≤ Module.finrank ℝ S₀
  · have hS_eq : embedSubspace Pset n hnN ξ = S₀ := dite_eq_left h
    have hdim_eq : Module.finrank ℝ (embedSubspace Pset n hnN ξ) = Module.finrank ℝ S₀ :=
      LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ hS_eq)
    refine ⟨?_, ?_, fun k hk ↦ hS_eq ▸ hle_S₀ k hk⟩
    · omega
    · rw [hdim_eq]; exact hS₀_dim.trans (le_max_right _ _)
  · have hS_eq : embedSubspace Pset n hnN ξ =
        (exists_sup_submodule_finrank_eq_in (le_top : S₀ ≤ ⊤) (Nat.le_of_not_ge h)
          (by simp only [finrank_top, finrank_euclideanSpace_fin]; exact hnN)).choose :=
      dite_eq_right h
    have hex := (exists_sup_submodule_finrank_eq_in (le_top : S₀ ≤ ⊤) (Nat.le_of_not_ge h)
      (by simp only [finrank_top, finrank_euclideanSpace_fin]; exact hnN)).choose_spec
    have hdim_eq : Module.finrank ℝ (embedSubspace Pset n hnN ξ) = n :=
      (LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ hS_eq)).trans hex.2.2
    refine ⟨by omega, ?_, fun k hk ↦ hS_eq ▸ (hle_S₀ k hk).trans hex.1⟩
    rw [hdim_eq]
    exact le_max_left _ _

/-- **Joint Subspace Embedding (Theorems 3 and 4, Eqs. (45)–(53))**:
For a symmetric finite point set `Pset = {0, p_1, …, p_M} ⊂ ℝ^N`, `1 ≤ n ≤ N`, and `ξ ∈ (1, ∞)`,
there exists a single subspace `S ⊆ ℝ^N` of dimension `n ≤ dim S ≤ max n (n · ⌈log_ξ M⌉)` (so
`dim S ≤ n · ⌈log_ξ M⌉` whenever `M ≥ 2`) that simultaneously satisfies the `p = ∞` bounds of
Theorem 3 and, for every `p ∈ (2, ∞)`, the `ℓ^p` bounds of Theorem 4 with explicit constant
`C = 4`. -/
theorem theorem_embedWidth_joint {N n : ℕ}
    (Pset : Finset (EuclideanSpace ℝ (Fin N))) (hsym : IsSymmetricPointSet Pset)
    (_hn1 : 1 ≤ n) (hnN : n ≤ N) {ξ : ℝ} (hξ : 1 < ξ) :
    ∃ S : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
      n ≤ Module.finrank ℝ S ∧
      Module.finrank ℝ S ≤ max n (n * ⌈Real.logb ξ ((Pset.erase 0).card : ℝ)⌉₊) ∧
      (2 ≤ (Pset.erase 0).card →
        Module.finrank ℝ S ≤ n * ⌈Real.logb ξ ((Pset.erase 0).card : ℝ)⌉₊) ∧
      dInfty (Pset : Set (EuclideanSpace ℝ (Fin N))) S.toAffineSubspace ≤
        Real.sqrt ξ * dInftyWidth n (Pset : Set (EuclideanSpace ℝ (Fin N))) ⊤ ∧
      dInftyWidth n (Pset : Set (EuclideanSpace ℝ (Fin N))) S ≤
        (1 + Real.sqrt ξ) * dInftyWidth n (Pset : Set (EuclideanSpace ℝ (Fin N))) ⊤ ∧
      ∀ p : ℝ, 2 < p →
        finsetDLp Pset S.toAffineSubspace p ≤
          4 * (⌈Real.logb ξ ((Pset.erase 0).card : ℝ)⌉₊ : ℝ) ^ (1 / p) * Real.sqrt ξ *
            finsetDLpWidth n Pset ⊤ p ∧
        finsetDLpWidth n Pset S p ≤
          (1 + 4 * (⌈Real.logb ξ ((Pset.erase 0).card : ℝ)⌉₊ : ℝ) ^ (1 / p) * Real.sqrt ξ) *
            finsetDLpWidth n Pset ⊤ p := by
  let S := embedSubspace Pset n hnN ξ
  obtain ⟨hdim_ge, hdim_le_max, hsub_le⟩ := embedSubspace_spec Pset n hnN ξ
  set M := (Pset.erase 0).card
  set K := ⌈Real.logb ξ (M : ℝ)⌉₊
  obtain ⟨h0_Pset, _⟩ := (isSymmetricPointSet_iff Pset).mp hsym
  have hξ_pos : 0 < ξ := by linarith
  have hdim_le_prod : 2 ≤ M → Module.finrank ℝ S ≤ n * K := by
    intro hM2
    have hM_gt1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
    have hlog_pos : 0 < Real.logb ξ (M : ℝ) := Real.logb_pos hξ hM_gt1
    have hK_pos : 1 ≤ K := Nat.one_le_ceil_iff.mpr hlog_pos
    have hmax : max n (n * K) = n * K := max_eq_right (Nat.le_mul_of_pos_right n hK_pos)
    rwa [hmax] at hdim_le_max
  have hd_infty_nn : 0 ≤ dInftyWidth n (Pset : Set (EuclideanSpace ℝ (Fin N))) ⊤ := by
    rw [dInftyWidth_def]
    exact Real.sInf_nonneg (by rintro _ ⟨A, _, rfl⟩; exact dInfty_nonneg _ A.toAffineSubspace)
  have hinfty_pt : dInfty (Pset : Set (EuclideanSpace ℝ (Fin N))) S.toAffineSubspace ≤
      Real.sqrt ξ * dInftyWidth n (Pset : Set (EuclideanSpace ℝ (Fin N))) ⊤ := by
    refine dInfty_le_of_forall (mul_nonneg (Real.sqrt_nonneg ξ) hd_infty_nn) fun x hx ↦ ?_
    rw [affineProj_toAffineSubspace]
    by_cases hx0 : x = 0
    · subst hx0
      simp only [map_zero, sub_self, norm_zero]
      exact mul_nonneg (Real.sqrt_nonneg ξ) hd_infty_nn
    · obtain ⟨k, hk_mem, _, hk_sel⟩ :=
        exists_mem_greedyIter_selected_of_ne_zero hsym n hnN hξ hx hx0
      rw [Finset.mem_Icc] at hk_mem
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      let R := (greedyIter Pset n hnN ξ m).rem
      have hR_sym : IsSymmetricPointSet R := greedyIter_rem_isSymmetric hsym n hnN ξ m
      obtain ⟨h0_R, _⟩ := (isSymmetricPointSet_iff R).mp hR_sym
      have hR_eq : R = insert 0 (Finset.univ.image (enumEraseZero R)) :=
        insert_zero_image_enumEraseZero h0_R
      have hR_sub : R ⊆ Pset := greedyIter_rem_subset h0_Pset n hnN ξ m
      have hfrob := lemma_froblem hR_eq (enumEraseZero_injective R)
        (enumEraseZero_ne_zero R) hR_sym hnN hξ
      dsimp only at hfrob
      have hstep_le : ‖x - (greedyIter Pset n hnN ξ (m + 1)).subspace.starProjection x‖ ≤
          Real.sqrt ξ * dInftyWidth n (R : Set (EuclideanSpace ℝ (Fin N))) ⊤ := by
        have h1 : x ∈ greedySubset (enumEraseZero R) n hnN ξ := hk_sel
        have hbdd := (greedySubset (enumEraseZero R) n hnN ξ).finite_toSet.image
          (fun y ↦ ‖y - affineProj (svdSubspace (enumEraseZero R) n hnN).toAffineSubspace y‖)
        have h2 := le_dInfty_of_bddAbove hbdd.bddAbove h1
        rw [affineProj_toAffineSubspace] at h2
        exact h2.trans hfrob.2.2.2.2.1
      have hwidth_mono : dInftyWidth n (R : Set (EuclideanSpace ℝ (Fin N))) ⊤ ≤
          dInftyWidth n (Pset : Set (EuclideanSpace ℝ (Fin N))) ⊤ :=
        widthBasics_part4 (Finset.coe_subset.mpr hR_sub) Pset.finite_toSet.isBounded hnN
      calc
        ‖x - S.starProjection x‖
          ≤ ‖x - (greedyIter Pset n hnN ξ (m + 1)).subspace.starProjection x‖ :=
              norm_sub_starProjection_le_of_le (hsub_le (m + 1) (Finset.mem_Icc.mpr hk_mem)) x
        _ ≤ Real.sqrt ξ * dInftyWidth n (R : Set (EuclideanSpace ℝ (Fin N))) ⊤ := hstep_le
        _ ≤ Real.sqrt ξ * dInftyWidth n (Pset : Set (EuclideanSpace ℝ (Fin N))) ⊤ :=
              mul_le_mul_of_nonneg_left hwidth_mono (Real.sqrt_nonneg ξ)
  have hinfty_width : dInftyWidth n (Pset : Set (EuclideanSpace ℝ (Fin N))) S ≤
      (1 + Real.sqrt ξ) * dInftyWidth n (Pset : Set (EuclideanSpace ℝ (Fin N))) ⊤ := by
    have htri := dInftyWidth_le_dInfty_add_dInftyWidth Pset hdim_ge
    linarith [hinfty_pt]
  refine ⟨S, hdim_ge, hdim_le_max, hdim_le_prod, hinfty_pt, hinfty_width, fun p hp ↦ ?_⟩
  have hp_pos : 0 < p := by linarith
  let W := finsetDLpWidth n Pset ⊤ p
  have hW_nonneg : 0 ≤ W := by
    dsimp [W]
    rw [finsetDLpWidth_def]
    exact Real.sInf_nonneg (by rintro _ ⟨A, _, rfl⟩; exact finsetDLp_nonneg _ A.toAffineSubspace p)
  let piece : ℕ → Finset (EuclideanSpace ℝ (Fin N)) := fun k ↦
    (greedyIter Pset n hnN ξ (k - 1)).rem ∩ (greedyIter Pset n hnN ξ k).selected
  have hpiece_le : ∀ k ∈ Finset.Icc 1 K,
      ∑ x ∈ piece k, ‖x - S.starProjection x‖ ^ p ≤ (4 * Real.sqrt ξ * W) ^ p := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    let R := (greedyIter Pset n hnN ξ m).rem
    have hR_sym : IsSymmetricPointSet R := greedyIter_rem_isSymmetric hsym n hnN ξ m
    obtain ⟨h0_R, _⟩ := (isSymmetricPointSet_iff R).mp hR_sym
    have hR_eq : R = insert 0 (Finset.univ.image (enumEraseZero R)) :=
      insert_zero_image_enumEraseZero h0_R
    have hR_sub : R ⊆ Pset := greedyIter_rem_subset h0_Pset n hnN ξ m
    have hfrob_lp := finsetDLp_greedySubset_le_of_step hR_eq (enumEraseZero_injective R)
      (enumEraseZero_ne_zero R) hR_sym hnN hp hξ
    have hw_mono : finsetDLpWidth n R ⊤ p ≤ W :=
      finsetDLpWidth_mono_of_subset hR_sub hp_pos hnN
    let Sk := (greedyIter Pset n hnN ξ (m + 1)).subspace
    have hsub_sel : piece (m + 1) ⊆ greedySubset (enumEraseZero R) n hnN ξ :=
      Finset.inter_subset_right
    have hsum_step : ∑ x ∈ greedySubset (enumEraseZero R) n hnN ξ,
        ‖x - Sk.starProjection x‖ ^ p ≤ (4 * Real.sqrt ξ * W) ^ p := by
      have h1 : finsetDLp (greedySubset (enumEraseZero R) n hnN ξ) Sk.toAffineSubspace p ≤
          4 * Real.sqrt ξ * W :=
        hfrob_lp.trans (mul_le_mul_of_nonneg_left hw_mono (by positivity))
      rw [finsetDLp_def] at h1
      simp only [affineProj_toAffineSubspace] at h1
      calc
        ∑ x ∈ greedySubset (enumEraseZero R) n hnN ξ, ‖x - Sk.starProjection x‖ ^ p
          = ((∑ x ∈ greedySubset (enumEraseZero R) n hnN ξ,
              ‖x - Sk.starProjection x‖ ^ p) ^ (1 / p)) ^ p := by
            rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
              one_div_mul_cancel hp_pos.ne', Real.rpow_one]
        _ ≤ (4 * Real.sqrt ξ * W) ^ p :=
            Real.rpow_le_rpow (Real.rpow_nonneg
              (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _) h1 hp_pos.le
    calc
      ∑ x ∈ piece (m + 1), ‖x - S.starProjection x‖ ^ p
        ≤ ∑ x ∈ piece (m + 1), ‖x - Sk.starProjection x‖ ^ p :=
            Finset.sum_le_sum fun x _ ↦ Real.rpow_le_rpow (norm_nonneg _)
              (norm_sub_starProjection_le_of_le (hsub_le (m + 1) (Finset.mem_Icc.mpr hk)) x)
              hp_pos.le
      _ ≤ ∑ x ∈ greedySubset (enumEraseZero R) n hnN ξ, ‖x - Sk.starProjection x‖ ^ p :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_sel
              (fun _ _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      _ ≤ (4 * Real.sqrt ξ * W) ^ p := hsum_step
  have htotal_lp : ∑ x ∈ Pset, ‖x - S.starProjection x‖ ^ p ≤
      (K : ℝ) * (4 * Real.sqrt ξ * W) ^ p := by
    by_cases hK0 : K = 0
    · have hM0 : M = 0 := by
        by_contra hM_ne
        have hM_ne1 : M ≠ 1 := symmetric_erase_zero_card_ne_one hsym
        have hM_gt1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
        have hK_pos : 1 ≤ K := Nat.one_le_ceil_iff.mpr (Real.logb_pos hξ hM_gt1)
        omega
      have herase_empty : Pset.erase 0 = ∅ := Finset.card_eq_zero.mp hM0
      have hsum0 : ∑ x ∈ Pset, ‖x - S.starProjection x‖ ^ p = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hx0 : x = 0 := by
          by_contra hx_ne
          have : x ∈ Pset.erase 0 := Finset.mem_erase.mpr ⟨hx_ne, hx⟩
          rw [herase_empty] at this
          exact Finset.notMem_empty x this
        subst hx0
        simp only [map_zero, sub_self, norm_zero, Real.zero_rpow hp_pos.ne']
      rw [hsum0, hK0, Nat.cast_zero, zero_mul]
    · have hcover : Pset ⊆ (Finset.Icc 1 K).biUnion piece := by
        intro x hx
        by_cases hx0 : x = 0
        · subst hx0
          refine Finset.mem_biUnion.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
          refine Finset.mem_inter.mpr ⟨h0_Pset, ?_⟩
          exact ((isSymmetricPointSet_iff _).mp
            (greedySubset_isSymmetric (enumEraseZero Pset) hnN ξ)).1
        · obtain ⟨k, hk_mem, hk_rem, hk_sel⟩ :=
            exists_mem_greedyIter_selected_of_ne_zero hsym n hnN hξ hx hx0
          exact Finset.mem_biUnion.mpr ⟨k, hk_mem, Finset.mem_inter.mpr ⟨hk_rem, hk_sel⟩⟩
      calc
        ∑ x ∈ Pset, ‖x - S.starProjection x‖ ^ p
          ≤ ∑ x ∈ (Finset.Icc 1 K).biUnion piece, ‖x - S.starProjection x‖ ^ p :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover
              (fun _ _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        _ ≤ ∑ k ∈ Finset.Icc 1 K, ∑ x ∈ piece k, ‖x - S.starProjection x‖ ^ p :=
            finset_sum_biUnion_le _ _ (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
        _ ≤ ∑ _k ∈ Finset.Icc 1 K, (4 * Real.sqrt ξ * W) ^ p := Finset.sum_le_sum hpiece_le
        _ = ((Finset.Icc 1 K).card : ℝ) * (4 * Real.sqrt ξ * W) ^ p := by
            simp only [Finset.sum_const, nsmul_eq_mul]
        _ = (K : ℝ) * (4 * Real.sqrt ξ * W) ^ p := by
            have : (Finset.Icc 1 K).card = K := by simp only [Nat.card_Icc, add_tsub_cancel_right]
            rw [this]
  have hlp_pt : finsetDLp Pset S.toAffineSubspace p ≤
      4 * (K : ℝ) ^ (1 / p) * Real.sqrt ξ * W := by
    rw [finsetDLp_def]
    simp only [affineProj_toAffineSubspace]
    calc
      (∑ x ∈ Pset, ‖x - S.starProjection x‖ ^ p) ^ (1 / p)
        ≤ ((K : ℝ) * (4 * Real.sqrt ξ * W) ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            htotal_lp (by positivity)
      _ = (K : ℝ) ^ (1 / p) * ((4 * Real.sqrt ξ * W) ^ p) ^ (1 / p) :=
          Real.mul_rpow (Nat.cast_nonneg K) (Real.rpow_nonneg (by positivity) p)
      _ = (K : ℝ) ^ (1 / p) * (4 * Real.sqrt ξ * W) := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      _ = 4 * (K : ℝ) ^ (1 / p) * Real.sqrt ξ * W := by ring
  have hlp_width : finsetDLpWidth n Pset S p ≤
      (1 + 4 * (K : ℝ) ^ (1 / p) * Real.sqrt ξ) * W := by
    have htri :=
      finsetDLpWidth_le_finsetDLp_add_finsetDLpWidth Pset hdim_ge (show (1 : ℝ) ≤ p by linarith)
    linarith [hlp_pt]
  exact ⟨hlp_pt, hlp_width⟩

/-- **Theorem 3 (Eqs. (45)–(49))**: For `ξ ∈ (1, ∞)`, a symmetric finite point
set `Pset = {0, p_1, …, p_M} ⊂ ℝ^N`, and `1 ≤ n ≤ N`, iterated greedy least-squares produces a
subspace `S ⊆ ℝ^N` of dimension `n ≤ dim S ≤ max n (n · ⌈log_ξ M⌉)` (so `dim S ≤ n · ⌈log_ξ M⌉`
whenever `M ≥ 2`) satisfying `d^{(∞)}(Pset, S) ≤ √ξ · d^{(∞)}_n(Pset, ℝ^N)` and
`d^{(∞)}_n(Pset, S) ≤ (1 + √ξ) · d^{(∞)}_n(Pset, ℝ^N)`. -/
theorem theorem_embedWidth {N n : ℕ}
    (Pset : Finset (EuclideanSpace ℝ (Fin N))) (hsym : IsSymmetricPointSet Pset)
    (hn1 : 1 ≤ n) (hnN : n ≤ N) {ξ : ℝ} (hξ : 1 < ξ) :
    ∃ S : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
      n ≤ Module.finrank ℝ S ∧
      Module.finrank ℝ S ≤ max n (n * ⌈Real.logb ξ ((Pset.erase 0).card : ℝ)⌉₊) ∧
      (2 ≤ (Pset.erase 0).card →
        Module.finrank ℝ S ≤ n * ⌈Real.logb ξ ((Pset.erase 0).card : ℝ)⌉₊) ∧
      dInfty (Pset : Set (EuclideanSpace ℝ (Fin N))) S.toAffineSubspace ≤
        Real.sqrt ξ * dInftyWidth n (Pset : Set (EuclideanSpace ℝ (Fin N))) ⊤ ∧
      dInftyWidth n (Pset : Set (EuclideanSpace ℝ (Fin N))) S ≤
        (1 + Real.sqrt ξ) * dInftyWidth n (Pset : Set (EuclideanSpace ℝ (Fin N))) ⊤ := by
  obtain ⟨S, h1, h2, h3, h4, h5, _⟩ := theorem_embedWidth_joint Pset hsym hn1 hnN hξ
  exact ⟨S, h1, h2, h3, h4, h5⟩

/-- **Theorem 4 (Eqs. (50)–(53))**: For `ξ ∈ (1, ∞)`, a symmetric finite point
set `Pset = {0, p_1, …, p_M} ⊂ ℝ^N`, and `1 ≤ n ≤ N`, the exact same subspace `S ⊆ ℝ^N` of
dimension `n ≤ dim S ≤ max n (n · ⌈log_ξ M⌉)` (so `dim S ≤ n · ⌈log_ξ M⌉` whenever `M ≥ 2`)
satisfies, simultaneously for all `p ∈ (2, ∞)` with explicit constant `C = 4`,
`d^{(p)}(Pset, S) ≤ 4 ⌈log_ξ M⌉^{1/p} √ξ · d^{(p)}_n(Pset, ℝ^N)` and
`d^{(p)}_n(Pset, S) ≤ (1 + 4 ⌈log_ξ M⌉^{1/p} √ξ) · d^{(p)}_n(Pset, ℝ^N)`. -/
theorem theorem_embedWidthlp {N n : ℕ}
    (Pset : Finset (EuclideanSpace ℝ (Fin N))) (hsym : IsSymmetricPointSet Pset)
    (hn1 : 1 ≤ n) (hnN : n ≤ N) {ξ : ℝ} (hξ : 1 < ξ) :
    ∃ S : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
      n ≤ Module.finrank ℝ S ∧
      Module.finrank ℝ S ≤ max n (n * ⌈Real.logb ξ ((Pset.erase 0).card : ℝ)⌉₊) ∧
      (2 ≤ (Pset.erase 0).card →
        Module.finrank ℝ S ≤ n * ⌈Real.logb ξ ((Pset.erase 0).card : ℝ)⌉₊) ∧
      ∀ p : ℝ, 2 < p →
        finsetDLp Pset S.toAffineSubspace p ≤
          4 * (⌈Real.logb ξ ((Pset.erase 0).card : ℝ)⌉₊ : ℝ) ^ (1 / p) * Real.sqrt ξ *
            finsetDLpWidth n Pset ⊤ p ∧
        finsetDLpWidth n Pset S p ≤
          (1 + 4 * (⌈Real.logb ξ ((Pset.erase 0).card : ℝ)⌉₊ : ℝ) ^ (1 / p) * Real.sqrt ξ) *
            finsetDLpWidth n Pset ⊤ p := by
  obtain ⟨S, h1, h2, h3, _, _, h6⟩ := theorem_embedWidth_joint Pset hsym hn1 hnN hξ
  exact ⟨S, h1, h2, h3, h6⟩

end Papers.arxiv_1312_1413
