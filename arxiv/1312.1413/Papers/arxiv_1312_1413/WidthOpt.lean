module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Iwen, Felix Krahmer, "Fast Subspace
   Approximation via Greedy Least-Squares", arXiv:1312.1413 (v1),
   https://arxiv.org/abs/1312.1413. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1312_1413.Defs
public import PaperLib.Analysis.Matrix.WeylSingularValue

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Weyl Perturbation Bounds, Optimal Affine Subspaces, and Symmetric Subspace Optimality

Formalization of Section 2 (`sec:Prelim`, Theorem 1, Eqs. (7) and (14), and Section 2.2 symmetry
optimality) of Mark Iwen and Felix Krahmer, *Fast Subspace Approximation via Greedy Least-Squares*
(`arXiv:1312.1413v1`):

* **Theorem 1 (`Thm:WBounds`)**: Weyl's additive singular value perturbation bound
  `weyl_singularValue_bound` (0-indexed) and `weyl_singularValue_bound_oneIndexed` (1-indexed).
* **Optimal affine subspaces (Eqs. (7) and (14))**: Compactness-based attainment of
  `dInftyWidth`, `finsetDLpWidth`, and `dLpWidth` over `Gamma N n S`
  (`exists_optimal_affineSubspace_dInfty`, `exists_optimal_affineSubspace_finsetDLp`,
  `exists_optimal_affineSubspace_dLp`).
* **Symmetrization & linear-subspace optimality**: Characterization `isSymmetricPointSet_iff`
  and proof that symmetric finite point sets admit optimal linear subspaces through the origin
  for `p = ∞` (`exists_optimal_submodule_dInfty_of_symmetric`) and `2 ≤ p < ∞`
  (`exists_optimal_submodule_finsetDLp_of_symmetric`).

## Main declarations

* `Papers.«arxiv-1312.1413».weyl_singularValue_bound`
* `Papers.«arxiv-1312.1413».weyl_singularValue_bound_oneIndexed`
* `Papers.«arxiv-1312.1413».exists_optimal_affineSubspace_dInfty`
* `Papers.«arxiv-1312.1413».exists_optimal_affineSubspace_finsetDLp`
* `Papers.«arxiv-1312.1413».exists_optimal_affineSubspace_dLp`
* `Papers.«arxiv-1312.1413».isSymmetricPointSet_iff`
* `Papers.«arxiv-1312.1413».exists_optimal_submodule_dInfty_of_symmetric`
* `Papers.«arxiv-1312.1413».exists_optimal_submodule_finsetDLp_of_symmetric`

## Source correspondence

* `Kolm_Width_JVer_SUBMITTED.tex`:
  - Theorem 1 -> `weyl_singularValue_bound`,
    `weyl_singularValue_bound_oneIndexed`
  - Eqs. (7) and (14) -> `exists_optimal_affineSubspace_dInfty`,
    `exists_optimal_affineSubspace_finsetDLp`, `exists_optimal_affineSubspace_dLp`
  - Section 2.2 symmetry -> `isSymmetricPointSet_iff`,
    `exists_optimal_submodule_dInfty_of_symmetric`,
    `exists_optimal_submodule_finsetDLp_of_symmetric`
-/

public section

open scoped InnerProductSpace Matrix Pointwise Topology

namespace Papers.arxiv_1312_1413

open scoped Papers.arxiv_1312_1413

/-! ### 1. Weyl's Singular Value Perturbation Bound (Theorem 1) -/

/-- **Theorem 1 (`Thm:WBounds`, 0-indexed)**: Weyl's additive singular value perturbation bound
`σ_{i + j}(A + B) ≤ σ_i(A) + σ_j(B)` for real `M × N` matrices. -/
theorem weyl_singularValue_bound {M N : ℕ} (A B : Matrix (Fin M) (Fin N) ℝ) (i j : ℕ) :
    (A + B).singularValue (i + j) ≤ A.singularValue i + B.singularValue j :=
  Matrix.singularValue_add_le A B i j

/-- **Theorem 1 (`Thm:WBounds`, 1-indexed)**: Weyl's additive singular value perturbation bound
`σ_{i + j - 1}(A + B) ≤ σ_i(A) + σ_j(B)` for `1 ≤ i`, `1 ≤ j`, and `i + j ≤ min M N + 1`. -/
theorem weyl_singularValue_bound_oneIndexed {M N : ℕ} (A B : Matrix (Fin M) (Fin N) ℝ)
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (_hij : i + j ≤ min M N + 1) :
    (A + B).singularValue (i + j - 2) ≤
      A.singularValue (i - 1) + B.singularValue (j - 1) := by
  have hidx : i + j - 2 = (i - 1) + (j - 1) := by omega
  rw [hidx]
  exact weyl_singularValue_bound A B (i - 1) (j - 1)

/-! ### 2. Basic Properties of Distances, Widths, and Affine Projections -/

theorem dInfty_nonneg {N : ℕ} (T : Set (EuclideanSpace ℝ (Fin N)))
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin N))) [Nonempty A] :
    0 ≤ dInfty T A := by
  rw [dInfty_def]
  exact Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact norm_nonneg _)

theorem finsetDLp_nonneg {N : ℕ} (T : Finset (EuclideanSpace ℝ (Fin N)))
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin N))) [Nonempty A] (p : ℝ) :
    0 ≤ finsetDLp T A p := by
  rw [finsetDLp_def]
  exact Real.rpow_nonneg
    (Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

theorem dLp_nonneg {N M : ℕ} (P : Fin M → EuclideanSpace ℝ (Fin N))
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin N))) [Nonempty A] (p : ℝ) :
    0 ≤ dLp P A p := by
  rw [dLp_def]
  exact Real.rpow_nonneg
    (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

theorem dInfty_le_of_forall {N : ℕ} {T : Set (EuclideanSpace ℝ (Fin N))}
    {A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin N))} [Nonempty A]
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ x ∈ T, ‖x - affineProj A x‖ ≤ r) :
    dInfty T A ≤ r := by
  rw [dInfty_def]
  exact Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) hr

theorem le_dInfty_of_bddAbove {N : ℕ} {T : Set (EuclideanSpace ℝ (Fin N))}
    {A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin N))} [Nonempty A]
    (hbdd : BddAbove ((fun x ↦ ‖x - affineProj A x‖) '' T))
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ T) :
    ‖x - affineProj A x‖ ≤ dInfty T A := by
  rw [dInfty_def]
  exact le_csSup hbdd ⟨x, hx, rfl⟩

theorem bddAbove_residual_of_isBounded {N : ℕ} {T : Set (EuclideanSpace ℝ (Fin N))}
    (hT : Bornology.IsBounded T)
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin N))) [Nonempty A] :
    BddAbove ((fun x ↦ ‖x - affineProj A x‖) '' T) := by
  obtain ⟨R, hR⟩ := hT.subset_closedBall 0
  refine ⟨R + ‖affineOffset A‖, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hxR : ‖x‖ ≤ R := by simpa using hR hx
  have hproj : ‖x - A.direction.starProjection x‖ ≤ ‖x‖ := by
    have hsum : A.direction.starProjection x + A.directionᗮ.starProjection x = x :=
      Submodule.starProjection_add_starProjection_orthogonal x
    have heq : x - A.direction.starProjection x = A.directionᗮ.starProjection x :=
      (eq_sub_of_add_eq' hsum).symm
    rw [heq]
    exact Submodule.norm_starProjection_apply_le A.directionᗮ x
  have hres : x - affineProj A x = (x - A.direction.starProjection x) - affineOffset A := by
    rw [affineProj_def, affineParallelSubspace_def, sub_add_eq_sub_sub]
  calc
    ‖x - affineProj A x‖ = ‖(x - A.direction.starProjection x) - affineOffset A‖ := by rw [hres]
    _ ≤ ‖x - A.direction.starProjection x‖ + ‖affineOffset A‖ := norm_sub_le _ _
    _ ≤ R + ‖affineOffset A‖ := add_le_add_left (hproj.trans hxR) _

theorem dInftyWidth_le_dInfty {N n : ℕ} {T : Set (EuclideanSpace ℝ (Fin N))}
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin N))} (A : Gamma N n S) :
    dInftyWidth n T S ≤ dInfty T A.toAffineSubspace := by
  rw [dInftyWidth_def]
  exact csInf_le ⟨0, by rintro _ ⟨B, _, rfl⟩; exact dInfty_nonneg T B.toAffineSubspace⟩
    ⟨A, Set.mem_univ A, rfl⟩

theorem finsetDLpWidth_le_finsetDLp {N n : ℕ} {T : Finset (EuclideanSpace ℝ (Fin N))}
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin N))} {p : ℝ} (A : Gamma N n S) :
    finsetDLpWidth n T S p ≤ finsetDLp T A.toAffineSubspace p := by
  rw [finsetDLpWidth_def]
  exact csInf_le ⟨0, by rintro _ ⟨B, _, rfl⟩; exact finsetDLp_nonneg T B.toAffineSubspace p⟩
    ⟨A, Set.mem_univ A, rfl⟩

theorem dLpWidth_le_dLp {N M n : ℕ} {P : Fin M → EuclideanSpace ℝ (Fin N)}
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin N))} {p : ℝ} (A : Gamma N n S) :
    dLpWidth n P S p ≤ dLp P A.toAffineSubspace p := by
  rw [dLpWidth_def]
  exact csInf_le ⟨0, by rintro _ ⟨B, _, rfl⟩; exact dLp_nonneg P B.toAffineSubspace p⟩
    ⟨A, Set.mem_univ A, rfl⟩

theorem exists_orthonormal_in_submodule {N n : ℕ}
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (hn : n ≤ Module.finrank ℝ S) :
    ∃ v : Fin n → EuclideanSpace ℝ (Fin N), Orthonormal ℝ v ∧ ∀ i, v i ∈ S := by
  let b := stdOrthonormalBasis ℝ S
  refine ⟨fun i ↦ (b (Fin.castLE hn i) : EuclideanSpace ℝ (Fin N)), ?_, fun i ↦ (b _).2⟩
  rw [orthonormal_iff_ite]
  intro i j
  rw [← Submodule.coe_inner, orthonormal_iff_ite.mp b.orthonormal]
  simp [Fin.castLE_inj]

theorem exists_gamma {N n : ℕ}
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (hn : n ≤ Module.finrank ℝ S) :
    Nonempty (Gamma N n S) := by
  obtain ⟨v, hv, hvS⟩ := exists_orthonormal_in_submodule S hn
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := Submodule.span ℝ (Set.range v)
  have hWS : W ≤ S := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hvS i)
  have hdim : Module.finrank ℝ W = n := by
    simpa [W] using finrank_span_eq_card hv.linearIndependent
  exact ⟨Gamma.ofSubmodule W hWS hdim⟩

theorem starProjection_span_orthonormal {N n : ℕ}
    {v : Fin n → EuclideanSpace ℝ (Fin N)} (hv : Orthonormal ℝ v)
    (x : EuclideanSpace ℝ (Fin N)) :
    (Submodule.span ℝ (Set.range v)).starProjection x = ∑ i : Fin n, ⟪v i, x⟫_ℝ • v i := by
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := Submodule.span ℝ (Set.range v)
  let y : EuclideanSpace ℝ (Fin N) := ∑ i : Fin n, ⟪v i, x⟫_ℝ • v i
  have hy : y ∈ W := Submodule.sum_mem W fun i _ ↦ W.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  have hxy : x - y ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal]
    intro z hz
    induction hz using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨j, rfl⟩
      rw [inner_sub_right, inner_sum]
      have hsum : (∑ i : Fin n, ⟪v j, ⟪v i, x⟫_ℝ • v i⟫_ℝ) = ⟪v j, x⟫_ℝ := by
        simp_rw [inner_smul_right, orthonormal_iff_ite.mp hv, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ]
        simp
      rw [hsum, sub_self]
    | zero => simp
    | add u w _ _ hu hw => rw [inner_add_left, hu, hw, add_zero]
    | smul c u _ hu => rw [inner_smul_left, hu, mul_zero]
  have hx : x = y + (x - y) := (add_sub_cancel y x).symm
  calc
    W.starProjection x = W.starProjection (y + (x - y)) := by rw [← hx]
    _ = W.starProjection y + W.starProjection (x - y) := map_add _ _ _
    _ = y + 0 := by
      rw [Submodule.starProjection_eq_self_iff.mpr hy,
        (Submodule.starProjection_apply_eq_zero_iff W).mpr hxy]
    _ = y := add_zero y

theorem affineProj_mk'_eq {N : ℕ} (a : EuclideanSpace ℝ (Fin N))
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) :
    have : Nonempty (AffineSubspace.mk' a W) := ⟨⟨a, AffineSubspace.self_mem_mk' a W⟩⟩
    affineProj (AffineSubspace.mk' a W) x = W.starProjection x + (a - W.starProjection a) := by
  intro _
  have hdir : (AffineSubspace.mk' a W).direction = W := AffineSubspace.direction_mk' a W
  have hoff : affineOffset (AffineSubspace.mk' a W) = Wᗮ.starProjection a := by
    rw [affineOffset_eq_starProjection_of_mem (AffineSubspace.self_mem_mk' a W), hdir]
  have horth : Wᗮ.starProjection a = a - W.starProjection a :=
    eq_sub_of_add_eq' (W.starProjection_add_starProjection_orthogonal a)
  rw [affineProj_def, affineParallelSubspace_def, hdir, hoff, horth]

theorem affineSubspace_eq_mk'_affineOffset {N : ℕ}
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin N))) [Nonempty A] :
    A = AffineSubspace.mk' (affineOffset A) A.direction := by
  apply AffineSubspace.ext_of_direction_eq
  · rw [AffineSubspace.direction_mk']
  · exact ⟨affineOffset A, affineOffset_mem A, AffineSubspace.self_mem_mk' _ _⟩

/-! ### 3. Existence of Optimal Affine Subspaces (Eqs. (7) and (14)) -/

private lemma continuous_finset_sum' {α β M : Type*} [TopologicalSpace α]
    [TopologicalSpace M] [AddCommMonoid M] [ContinuousAdd M] (s : Finset β) (f : β → α → M)
    (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun a ↦ ∑ b ∈ s, f b a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuousOn_finset_sum' {α β M : Type*} [TopologicalSpace α]
    [TopologicalSpace M] [AddCommMonoid M] [ContinuousAdd M] {S : Set α} (s : Finset β)
    (f : β → α → M) (hf : ∀ b ∈ s, ContinuousOn (f b) S) :
    ContinuousOn (fun a ↦ ∑ b ∈ s, f b a) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private noncomputable def frameProjVal {N n : ℕ}
    (p : (Fin n → EuclideanSpace ℝ (Fin N)) × EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  (∑ i : Fin n, ⟪p.1 i, x⟫_ℝ • p.1 i) + (p.2 - ∑ i : Fin n, ⟪p.1 i, p.2⟫_ℝ • p.1 i)

private lemma continuous_frameResidual {N n : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    Continuous (fun p : (Fin n → EuclideanSpace ℝ (Fin N)) × EuclideanSpace ℝ (Fin N) ↦
      ‖x - frameProjVal p x‖) := by
  refine Continuous.norm (continuous_const.sub (Continuous.add ?_ (continuous_snd.sub ?_)))
  · refine continuous_finset_sum' Finset.univ _ fun i _ ↦ ?_
    have hi : Continuous (fun p : (Fin n → EuclideanSpace ℝ (Fin N)) ×
        EuclideanSpace ℝ (Fin N) ↦ p.1 i) :=
      (continuous_apply i).comp continuous_fst
    exact (Continuous.inner (𝕜 := ℝ) hi continuous_const).smul hi
  · refine continuous_finset_sum' Finset.univ _ fun i _ ↦ ?_
    have hi : Continuous (fun p : (Fin n → EuclideanSpace ℝ (Fin N)) ×
        EuclideanSpace ℝ (Fin N) ↦ p.1 i) :=
      (continuous_apply i).comp continuous_fst
    exact (Continuous.inner (𝕜 := ℝ) hi continuous_snd).smul hi

private lemma continuous_finset_sup'_frameResidual {N n : ℕ}
    (T : Finset (EuclideanSpace ℝ (Fin N))) (hT : T.Nonempty) :
    Continuous (fun p : (Fin n → EuclideanSpace ℝ (Fin N)) × EuclideanSpace ℝ (Fin N) ↦
      T.sup' hT (fun x ↦ ‖x - frameProjVal p x‖)) := by
  induction hT using Finset.Nonempty.cons_induction with
  | singleton x =>
    simpa using continuous_frameResidual x
  | cons x s hx hs ih =>
    have heq : (fun p : (Fin n → EuclideanSpace ℝ (Fin N)) × EuclideanSpace ℝ (Fin N) ↦
        (Finset.cons x s hx).sup' (Finset.cons_nonempty hx)
          (fun y ↦ ‖y - frameProjVal p y‖)) =
        fun p ↦ max ‖x - frameProjVal p x‖
          (s.sup' hs (fun y ↦ ‖y - frameProjVal p y‖)) := by
      ext p; exact Finset.sup'_cons hs _
    rw [heq]
    exact (continuous_frameResidual x).max ih

private def gammaParamSet {N : ℕ} (n : ℕ)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (R : ℝ) :
    Set ((Fin n → EuclideanSpace ℝ (Fin N)) × EuclideanSpace ℝ (Fin N)) :=
  { v | Orthonormal ℝ v ∧ ∀ i, v i ∈ S } ×ˢ { a | a ∈ S ∧ ‖a‖ ≤ R }

private lemma isCompact_gammaParamSet {N : ℕ} (n : ℕ)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (R : ℝ) :
    IsCompact (gammaParamSet n S R) := by
  refine IsCompact.prod ?_ ?_
  · rw [Metric.isCompact_iff_isClosed_bounded]
    refine ⟨?_, ?_⟩
    · have heq : { v : Fin n → EuclideanSpace ℝ (Fin N) | Orthonormal ℝ v ∧ ∀ i, v i ∈ S } =
          (⋂ i : Fin n, { v | ‖v i‖ = 1 }) ∩
          (⋂ (i : Fin n) (j : Fin n), { v | i ≠ j → ⟪v i, v j⟫_ℝ = 0 }) ∩
          (⋂ i : Fin n, { v | v i ∈ S }) := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨⟨h1, fun _ _ hij ↦ h2 hij⟩, h3⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨⟨h1, fun {i j} hij ↦ h2 i j hij⟩, h3⟩
      rw [heq]
      refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
      · exact isClosed_iInter fun i ↦ isClosed_eq (continuous_norm.comp (continuous_apply i))
          continuous_const
      · refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
        by_cases hij : i = j
        · subst hij; simp
        · have : { v : Fin n → EuclideanSpace ℝ (Fin N) | i ≠ j → ⟪v i, v j⟫_ℝ = 0 } =
              { v | ⟪v i, v j⟫_ℝ = 0 } := by ext v; simp [hij]
          rw [this]
          exact isClosed_eq ((continuous_apply i).inner (continuous_apply j)) continuous_const
      · exact isClosed_iInter fun i ↦ S.isClosed_of_finiteDimensional.preimage (continuous_apply i)
    · rw [Metric.isBounded_iff]
      refine ⟨2, fun u hu v hv ↦ ?_⟩
      rw [dist_pi_le_iff zero_le_two]
      intro i
      calc
        dist (u i) (v i) ≤ ‖u i‖ + ‖v i‖ := dist_le_norm_add_norm (u i) (v i)
        _ = 1 + 1 := by rw [hu.1.norm_eq_one i, hv.1.norm_eq_one i]
        _ = 2 := by norm_num
  · have : { a : EuclideanSpace ℝ (Fin N) | a ∈ S ∧ ‖a‖ ≤ R } =
        (S : Set _) ∩ Metric.closedBall 0 R := by
      ext a; simp [Metric.mem_closedBall, dist_zero_right]
    rw [this]
    exact (isCompact_closedBall 0 R).inter_left S.isClosed_of_finiteDimensional

private noncomputable def gammaOfParam {N n : ℕ} {R : ℝ}
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin N))} (_hn : n ≤ Module.finrank ℝ S)
    (p : (Fin n → EuclideanSpace ℝ (Fin N)) × EuclideanSpace ℝ (Fin N))
    (hp : p ∈ gammaParamSet n S R) : Gamma N n S where
  toAffineSubspace := AffineSubspace.mk' p.2 (Submodule.span ℝ (Set.range p.1))
  nonempty := ⟨⟨p.2, AffineSubspace.self_mem_mk' p.2 _⟩⟩
  le_subspace := by
    rintro x hx
    rw [AffineSubspace.mem_mk'] at hx
    have hdir : x -ᵥ p.2 ∈ S :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hp.1.2 i) hx
    rw [vsub_eq_sub] at hdir
    simpa using S.add_mem hdir hp.2.1
  finrank_eq := by
    rw [AffineSubspace.direction_mk']
    simpa using finrank_span_eq_card hp.1.1.linearIndependent

private lemma affineProj_gammaOfParam_eq {N n : ℕ} {R : ℝ}
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin N))} (hn : n ≤ Module.finrank ℝ S)
    (p : (Fin n → EuclideanSpace ℝ (Fin N)) × EuclideanSpace ℝ (Fin N))
    (hp : p ∈ gammaParamSet n S R) (x : EuclideanSpace ℝ (Fin N)) :
    affineProj (gammaOfParam hn p hp).toAffineSubspace x = frameProjVal p x := by
  change affineProj (AffineSubspace.mk' p.2 (Submodule.span ℝ (Set.range p.1))) x = _
  rw [affineProj_mk'_eq, starProjection_span_orthonormal hp.1.1 x,
    starProjection_span_orthonormal hp.1.1 p.2]
  rfl

private lemma exists_param_of_gamma {N n : ℕ}
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin N))} (A : Gamma N n S) :
    ∃ (v : Fin n → EuclideanSpace ℝ (Fin N)),
      Orthonormal ℝ v ∧ (∀ i, v i ∈ S) ∧
      A.toAffineSubspace =
        AffineSubspace.mk' (affineOffset A.toAffineSubspace) (Submodule.span ℝ (Set.range v)) := by
  have hWS : A.toAffineSubspace.direction ≤ S := by
    simpa using AffineSubspace.direction_le A.le_subspace
  obtain ⟨v, hv, hvW⟩ := exists_orthonormal_in_submodule A.toAffineSubspace.direction
    (by rw [A.finrank_eq])
  have hvS : ∀ i, v i ∈ S := fun i ↦ hWS (hvW i)
  have hspan : Submodule.span ℝ (Set.range v) = A.toAffineSubspace.direction := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hvW i)
    · rw [finrank_span_eq_card hv.linearIndependent, Fintype.card_fin, A.finrank_eq]
  refine ⟨v, hv, hvS, ?_⟩
  rw [hspan]
  exact affineSubspace_eq_mk'_affineOffset A.toAffineSubspace

private lemma gammaOfParam_mem_of_norm_affineOffset_le {N n : ℕ}
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin N))} (hn : n ≤ Module.finrank ℝ S)
    {R : ℝ} (B : Gamma N n S) (hB_off : ‖affineOffset B.toAffineSubspace‖ ≤ R) :
    ∃ (q : (Fin n → EuclideanSpace ℝ (Fin N)) × EuclideanSpace ℝ (Fin N))
      (hq : q ∈ gammaParamSet n S R),
      (gammaOfParam hn q hq).toAffineSubspace = B.toAffineSubspace := by
  obtain ⟨vB, hvB, hvBS, hBeq⟩ := exists_param_of_gamma B
  have hB_mem : (vB, affineOffset B.toAffineSubspace) ∈ gammaParamSet n S R :=
    ⟨⟨hvB, hvBS⟩, ⟨B.le_subspace (affineOffset_mem B.toAffineSubspace), hB_off⟩⟩
  exact ⟨(vB, affineOffset B.toAffineSubspace), hB_mem, hBeq.symm⟩

/-- **Existence of an optimal affine subspace for `d^{(∞)}_n(T, S)` (Eq. (7))**: for any finite
point set `T` and subspace `S` with `n ≤ dim S`, there exists `A ∈ Γ_n(S)` achieving
`d^{(∞)}(T, A) = d^{(∞)}_n(T, S)`. -/
theorem exists_optimal_affineSubspace_dInfty {N n : ℕ}
    (T : Finset (EuclideanSpace ℝ (Fin N)))
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (hn : n ≤ Module.finrank ℝ S) :
    ∃ A : Gamma N n S,
      dInfty (T : Set _) A.toAffineSubspace = dInftyWidth n (T : Set _) S := by
  obtain ⟨A₀⟩ := exists_gamma S hn
  rcases T.eq_empty_or_nonempty with rfl | hT
  · refine ⟨A₀, le_antisymm ?_ (dInftyWidth_le_dInfty A₀)⟩
    have h0 : dInfty ((∅ : Finset (EuclideanSpace ℝ (Fin N))) : Set _) A₀.toAffineSubspace = 0 := by
      simp [dInfty_def]
    rw [h0, dInftyWidth_def]
    exact Real.sInf_nonneg (by rintro _ ⟨B, _, rfl⟩; exact dInfty_nonneg _ B.toAffineSubspace)
  · let R₀ : ℝ := ∑ x ∈ T, ‖x‖
    have hR₀_nonneg : 0 ≤ R₀ := Finset.sum_nonneg fun x _ ↦ norm_nonneg x
    have hx_le_R₀ : ∀ x ∈ T, ‖x‖ ≤ R₀ := fun x hx ↦
      Finset.single_le_sum (fun y _ ↦ norm_nonneg y) hx
    let R : ℝ := 2 * R₀
    have hR_nonneg : 0 ≤ R := by positivity
    let obj : (Fin n → EuclideanSpace ℝ (Fin N)) × EuclideanSpace ℝ (Fin N) → ℝ :=
      fun p ↦ T.sup' hT (fun x ↦ ‖x - frameProjVal p x‖)
    have hobj_cont : ContinuousOn obj (gammaParamSet n S R) :=
      (continuous_finset_sup'_frameResidual T hT).continuousOn
    have hA_obj : ∀ (p : (Fin n → EuclideanSpace ℝ (Fin N)) × EuclideanSpace ℝ (Fin N))
        (hp : p ∈ gammaParamSet n S R),
        dInfty (T : Set _) (gammaOfParam hn p hp).toAffineSubspace = obj p := by
      intro p hp
      apply le_antisymm
      · refine dInfty_le_of_forall ?_ fun x hx ↦ ?_
        · obtain ⟨x₀, hx₀⟩ := hT
          exact (norm_nonneg _).trans (Finset.le_sup' (fun y ↦ ‖y - frameProjVal p y‖) hx₀)
        · rw [affineProj_gammaOfParam_eq]
          exact Finset.le_sup' (fun y ↦ ‖y - frameProjVal p y‖) hx
      · refine Finset.sup'_le hT _ fun x hx ↦ ?_
        rw [← affineProj_gammaOfParam_eq hn p hp x]
        exact le_dInfty_of_bddAbove
          (bddAbove_residual_of_isBounded T.finite_toSet.isBounded _) hx
    obtain ⟨v₀, hv₀, hv₀S⟩ := exists_orthonormal_in_submodule S hn
    have hp₀_mem : (v₀, (0 : EuclideanSpace ℝ (Fin N))) ∈ gammaParamSet n S R :=
      ⟨⟨hv₀, hv₀S⟩, ⟨S.zero_mem, by simpa using hR_nonneg⟩⟩
    obtain ⟨p_opt, hp_opt_mem, hp_opt_min⟩ :=
      (isCompact_gammaParamSet n S R).exists_isMinOn ⟨(v₀, 0), hp₀_mem⟩ hobj_cont
    let A_opt : Gamma N n S := gammaOfParam hn p_opt hp_opt_mem
    have hp₀_le_R₀ : obj (v₀, 0) ≤ R₀ := by
      rw [← hA_obj (v₀, 0) hp₀_mem]
      refine dInfty_le_of_forall hR₀_nonneg fun x hx ↦ ?_
      rw [affineProj_gammaOfParam_eq]
      dsimp [frameProjVal]
      simp only [inner_zero_right, zero_smul, Finset.sum_const_zero, sub_self, add_zero]
      rw [← starProjection_span_orthonormal hv₀ x]
      have hsum : (Submodule.span ℝ (Set.range v₀)).starProjection x +
          (Submodule.span ℝ (Set.range v₀))ᗮ.starProjection x = x :=
        Submodule.starProjection_add_starProjection_orthogonal x
      rw [← eq_sub_of_add_eq' hsum]
      exact (Submodule.norm_starProjection_apply_le _ x).trans (hx_le_R₀ x hx)
    refine ⟨A_opt, le_antisymm ?_ (dInftyWidth_le_dInfty A_opt)⟩
    rw [dInftyWidth_def]
    refine le_csInf ⟨dInfty (T : Set _) A₀.toAffineSubspace, ⟨A₀, Set.mem_univ A₀, rfl⟩⟩ ?_
    rintro _ ⟨B, _, rfl⟩
    rw [hA_obj p_opt hp_opt_mem]
    by_cases hB_off : ‖affineOffset B.toAffineSubspace‖ ≤ R
    · obtain ⟨qB, hB_mem, hB_eq⟩ := gammaOfParam_mem_of_norm_affineOffset_le hn B hB_off
      calc
        obj p_opt ≤ obj qB := hp_opt_min hB_mem
        _ = dInfty (T : Set _) (gammaOfParam hn qB hB_mem).toAffineSubspace :=
            (hA_obj _ hB_mem).symm
        _ = dInfty (T : Set _) B.toAffineSubspace := by congr 1
    · push Not at hB_off
      obtain ⟨x₀, hx₀⟩ := hT
      have hproj_le : ‖x₀ - B.toAffineSubspace.direction.starProjection x₀‖ ≤ R₀ := by
        have hsum : B.toAffineSubspace.direction.starProjection x₀ +
            B.toAffineSubspace.directionᗮ.starProjection x₀ = x₀ :=
          Submodule.starProjection_add_starProjection_orthogonal x₀
        rw [← eq_sub_of_add_eq' hsum]
        exact (Submodule.norm_starProjection_apply_le _ x₀).trans (hx_le_R₀ x₀ hx₀)
      have hres_B : ‖x₀ - affineProj B.toAffineSubspace x₀‖ ≥ R₀ := by
        have hres : x₀ - affineProj B.toAffineSubspace x₀ =
            (x₀ - B.toAffineSubspace.direction.starProjection x₀) -
              affineOffset B.toAffineSubspace := by
          rw [affineProj_def, affineParallelSubspace_def, sub_add_eq_sub_sub]
        have htri : ‖affineOffset B.toAffineSubspace‖ ≤
            ‖x₀ - affineProj B.toAffineSubspace x₀‖ +
              ‖x₀ - B.toAffineSubspace.direction.starProjection x₀‖ := by
          calc
            ‖affineOffset B.toAffineSubspace‖ =
                ‖(x₀ - B.toAffineSubspace.direction.starProjection x₀) -
                  (x₀ - affineProj B.toAffineSubspace x₀)‖ := by
              rw [hres, sub_sub_cancel]
            _ ≤ ‖x₀ - B.toAffineSubspace.direction.starProjection x₀‖ +
                  ‖x₀ - affineProj B.toAffineSubspace x₀‖ := norm_sub_le _ _
            _ = ‖x₀ - affineProj B.toAffineSubspace x₀‖ +
                  ‖x₀ - B.toAffineSubspace.direction.starProjection x₀‖ := add_comm _ _
        linarith
      calc
        obj p_opt ≤ obj (v₀, 0) := hp_opt_min hp₀_mem
        _ ≤ R₀ := hp₀_le_R₀
        _ ≤ ‖x₀ - affineProj B.toAffineSubspace x₀‖ := hres_B
        _ ≤ dInfty (T : Set _) B.toAffineSubspace :=
          le_dInfty_of_bddAbove (bddAbove_residual_of_isBounded T.finite_toSet.isBounded _) hx₀

/-- **Existence of an optimal affine subspace for `finsetDLpWidth` (Eq. (14))**: for `1 ≤ p`,
finite `T`, and `n ≤ dim S`, there exists `A ∈ Γ_n(S)` achieving
`finsetDLp T A p = finsetDLpWidth n T S p`. -/
theorem exists_optimal_affineSubspace_finsetDLp {N n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (T : Finset (EuclideanSpace ℝ (Fin N)))
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (hn : n ≤ Module.finrank ℝ S) :
    ∃ A : Gamma N n S,
      finsetDLp T A.toAffineSubspace p = finsetDLpWidth n T S p := by
  have hp_pos : 0 < p := by linarith
  have hinv_pos : 0 < 1 / p := one_div_pos.mpr hp_pos
  obtain ⟨A₀⟩ := exists_gamma S hn
  rcases T.eq_empty_or_nonempty with rfl | hT
  · refine ⟨A₀, le_antisymm ?_ (finsetDLpWidth_le_finsetDLp A₀)⟩
    have h0 : finsetDLp (∅ : Finset (EuclideanSpace ℝ (Fin N))) A₀.toAffineSubspace p = 0 := by
      rw [finsetDLp_def]
      simp only [Finset.sum_empty]
      exact Real.zero_rpow (one_div_ne_zero hp_pos.ne')
    rw [h0, finsetDLpWidth_def]
    exact Real.sInf_nonneg
      (by rintro _ ⟨B, _, rfl⟩; exact finsetDLp_nonneg _ B.toAffineSubspace p)
  · let R₀ : ℝ := ∑ x ∈ T, ‖x‖
    have hR₀_nonneg : 0 ≤ R₀ := Finset.sum_nonneg fun x _ ↦ norm_nonneg x
    have hx_le_R₀ : ∀ x ∈ T, ‖x‖ ≤ R₀ := fun x hx ↦
      Finset.single_le_sum (fun y _ ↦ norm_nonneg y) hx
    let R : ℝ := ((T.card : ℝ) ^ (1 / p) + 1) * R₀
    have hR_nonneg : 0 ≤ R := by positivity
    let obj : (Fin n → EuclideanSpace ℝ (Fin N)) × EuclideanSpace ℝ (Fin N) → ℝ :=
      fun q ↦ (∑ x ∈ T, ‖x - frameProjVal q x‖ ^ p) ^ (1 / p)
    have hobj_cont : ContinuousOn obj (gammaParamSet n S R) := by
      have hcont : Continuous obj := by
        refine Continuous.rpow_const ?_ (fun _ ↦ Or.inr hinv_pos.le)
        refine continuous_finset_sum' T _ fun x _ ↦ ?_
        exact (continuous_frameResidual x).rpow_const (fun _ ↦ Or.inr hp_pos.le)
      exact hcont.continuousOn
    have hA_obj : ∀ (q : (Fin n → EuclideanSpace ℝ (Fin N)) × EuclideanSpace ℝ (Fin N))
        (hq : q ∈ gammaParamSet n S R),
        finsetDLp T (gammaOfParam hn q hq).toAffineSubspace p = obj q := by
      intro q hq
      rw [finsetDLp_def]
      simp only [affineProj_gammaOfParam_eq, obj]
    obtain ⟨v₀, hv₀, hv₀S⟩ := exists_orthonormal_in_submodule S hn
    have hq₀_mem : (v₀, (0 : EuclideanSpace ℝ (Fin N))) ∈ gammaParamSet n S R :=
      ⟨⟨hv₀, hv₀S⟩, ⟨S.zero_mem, by simpa using hR_nonneg⟩⟩
    obtain ⟨q_opt, hq_opt_mem, hq_opt_min⟩ :=
      (isCompact_gammaParamSet n S R).exists_isMinOn ⟨(v₀, 0), hq₀_mem⟩ hobj_cont
    let A_opt : Gamma N n S := gammaOfParam hn q_opt hq_opt_mem
    have hq₀_le : obj (v₀, 0) ≤ (T.card : ℝ) ^ (1 / p) * R₀ := by
      dsimp [obj]
      have hterm : ∀ x ∈ T, ‖x - frameProjVal (v₀, 0) x‖ ^ p ≤ R₀ ^ p := by
        intro x hx
        refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp_pos.le
        dsimp [frameProjVal]
        simp only [inner_zero_right, zero_smul, Finset.sum_const_zero, sub_self, add_zero]
        rw [← starProjection_span_orthonormal hv₀ x]
        have hsum :=
          (Submodule.span ℝ (Set.range v₀)).starProjection_add_starProjection_orthogonal x
        rw [← eq_sub_of_add_eq' hsum]
        exact (Submodule.norm_starProjection_apply_le _ x).trans (hx_le_R₀ x hx)
      calc
        (∑ x ∈ T, ‖x - frameProjVal (v₀, 0) x‖ ^ p) ^ (1 / p)
          ≤ (∑ _x ∈ T, R₀ ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              (Finset.sum_le_sum hterm) hinv_pos.le
        _ = ((T.card : ℝ) * R₀ ^ p) ^ (1 / p) := by simp
        _ = (T.card : ℝ) ^ (1 / p) * (R₀ ^ p) ^ (1 / p) :=
          Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hR₀_nonneg _)
        _ = (T.card : ℝ) ^ (1 / p) * R₀ := by
          rw [← Real.rpow_mul hR₀_nonneg, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    refine ⟨A_opt, le_antisymm ?_ (finsetDLpWidth_le_finsetDLp A_opt)⟩
    rw [finsetDLpWidth_def]
    refine le_csInf ⟨finsetDLp T A₀.toAffineSubspace p, ⟨A₀, Set.mem_univ A₀, rfl⟩⟩ ?_
    rintro _ ⟨B, _, rfl⟩
    rw [hA_obj q_opt hq_opt_mem]
    by_cases hB_off : ‖affineOffset B.toAffineSubspace‖ ≤ R
    · obtain ⟨qB, hB_mem, hB_eq⟩ := gammaOfParam_mem_of_norm_affineOffset_le hn B hB_off
      calc
        obj q_opt ≤ obj qB := hq_opt_min hB_mem
        _ = finsetDLp T (gammaOfParam hn qB hB_mem).toAffineSubspace p :=
            (hA_obj _ hB_mem).symm
        _ = finsetDLp T B.toAffineSubspace p := by congr 1
    · push Not at hB_off
      obtain ⟨x₀, hx₀⟩ := hT
      have hproj_le : ‖x₀ - B.toAffineSubspace.direction.starProjection x₀‖ ≤ R₀ := by
        have hsum :=
          B.toAffineSubspace.direction.starProjection_add_starProjection_orthogonal x₀
        rw [← eq_sub_of_add_eq' hsum]
        exact (Submodule.norm_starProjection_apply_le _ x₀).trans (hx_le_R₀ x₀ hx₀)
      have hres_B : (T.card : ℝ) ^ (1 / p) * R₀ ≤ ‖x₀ - affineProj B.toAffineSubspace x₀‖ := by
        have hres : x₀ - affineProj B.toAffineSubspace x₀ =
            (x₀ - B.toAffineSubspace.direction.starProjection x₀) -
              affineOffset B.toAffineSubspace := by
          rw [affineProj_def, affineParallelSubspace_def, sub_add_eq_sub_sub]
        have htri : ‖affineOffset B.toAffineSubspace‖ ≤
            ‖x₀ - affineProj B.toAffineSubspace x₀‖ +
              ‖x₀ - B.toAffineSubspace.direction.starProjection x₀‖ := by
          calc
            ‖affineOffset B.toAffineSubspace‖ =
                ‖(x₀ - B.toAffineSubspace.direction.starProjection x₀) -
                  (x₀ - affineProj B.toAffineSubspace x₀)‖ := by rw [hres, sub_sub_cancel]
            _ ≤ ‖x₀ - B.toAffineSubspace.direction.starProjection x₀‖ +
                  ‖x₀ - affineProj B.toAffineSubspace x₀‖ := norm_sub_le _ _
            _ = ‖x₀ - affineProj B.toAffineSubspace x₀‖ +
                  ‖x₀ - B.toAffineSubspace.direction.starProjection x₀‖ := add_comm _ _
        dsimp [R] at hB_off
        linarith
      have hle_lp : ‖x₀ - affineProj B.toAffineSubspace x₀‖ ≤ finsetDLp T B.toAffineSubspace p := by
        rw [finsetDLp_def]
        have hsing : ‖x₀ - affineProj B.toAffineSubspace x₀‖ ^ p ≤
            ∑ x ∈ T, ‖x - affineProj B.toAffineSubspace x‖ ^ p :=
          Finset.single_le_sum (f := fun y ↦ ‖y - affineProj B.toAffineSubspace y‖ ^ p)
            (fun y _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hx₀
        calc
          ‖x₀ - affineProj B.toAffineSubspace x₀‖ =
              (‖x₀ - affineProj B.toAffineSubspace x₀‖ ^ p) ^ (1 / p) := by
            rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
          _ ≤ (∑ x ∈ T, ‖x - affineProj B.toAffineSubspace x‖ ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hsing hinv_pos.le
      calc
        obj q_opt ≤ obj (v₀, 0) := hq_opt_min hq₀_mem
        _ ≤ (T.card : ℝ) ^ (1 / p) * R₀ := hq₀_le
        _ ≤ ‖x₀ - affineProj B.toAffineSubspace x₀‖ := hres_B
        _ ≤ finsetDLp T B.toAffineSubspace p := hle_lp

/-- **Existence of an optimal affine subspace for `dLpWidth` (Eq. (14))**: for `1 ≤ p`, an
indexed family `P : Fin M → ℝ^N`, and `n ≤ dim S`, there exists `A ∈ Γ_n(S)` achieving
`dLp P A p = dLpWidth n P S p`. -/
theorem exists_optimal_affineSubspace_dLp {N M n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (P : Fin M → EuclideanSpace ℝ (Fin N))
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (hn : n ≤ Module.finrank ℝ S) :
    ∃ A : Gamma N n S,
      dLp P A.toAffineSubspace p = dLpWidth n P S p := by
  have hp_pos : 0 < p := by linarith
  have hinv_pos : 0 < 1 / p := one_div_pos.mpr hp_pos
  obtain ⟨A₀⟩ := exists_gamma S hn
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine ⟨A₀, le_antisymm ?_ (dLpWidth_le_dLp A₀)⟩
    have h0 : dLp P A₀.toAffineSubspace p = 0 := by
      rw [dLp_def]
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact Real.zero_rpow (one_div_ne_zero hp_pos.ne')
    rw [h0, dLpWidth_def]
    exact Real.sInf_nonneg
      (by rintro _ ⟨B, _, rfl⟩; exact dLp_nonneg _ B.toAffineSubspace p)
  · have hM_ne : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    let R₀ : ℝ := ∑ j : Fin M, ‖P j‖
    have hR₀_nonneg : 0 ≤ R₀ := Finset.sum_nonneg fun j _ ↦ norm_nonneg _
    have hj_le_R₀ : ∀ j : Fin M, ‖P j‖ ≤ R₀ := fun j ↦
      Finset.single_le_sum (fun i _ ↦ norm_nonneg _) (Finset.mem_univ j)
    let R : ℝ := ((M : ℝ) ^ (1 / p) + 1) * R₀
    have hR_nonneg : 0 ≤ R := by positivity
    let obj : (Fin n → EuclideanSpace ℝ (Fin N)) × EuclideanSpace ℝ (Fin N) → ℝ :=
      fun q ↦ (∑ j : Fin M, ‖P j - frameProjVal q (P j)‖ ^ p) ^ (1 / p)
    have hobj_cont : ContinuousOn obj (gammaParamSet n S R) := by
      have hcont : Continuous obj := by
        refine Continuous.rpow_const ?_ (fun _ ↦ Or.inr hinv_pos.le)
        refine continuous_finset_sum' Finset.univ _ fun j _ ↦ ?_
        exact (continuous_frameResidual (P j)).rpow_const (fun _ ↦ Or.inr hp_pos.le)
      exact hcont.continuousOn
    have hA_obj : ∀ (q : (Fin n → EuclideanSpace ℝ (Fin N)) × EuclideanSpace ℝ (Fin N))
        (hq : q ∈ gammaParamSet n S R),
        dLp P (gammaOfParam hn q hq).toAffineSubspace p = obj q := by
      intro q hq
      rw [dLp_def]
      simp only [affineProj_gammaOfParam_eq, obj]
    obtain ⟨v₀, hv₀, hv₀S⟩ := exists_orthonormal_in_submodule S hn
    have hq₀_mem : (v₀, (0 : EuclideanSpace ℝ (Fin N))) ∈ gammaParamSet n S R :=
      ⟨⟨hv₀, hv₀S⟩, ⟨S.zero_mem, by simpa using hR_nonneg⟩⟩
    obtain ⟨q_opt, hq_opt_mem, hq_opt_min⟩ :=
      (isCompact_gammaParamSet n S R).exists_isMinOn ⟨(v₀, 0), hq₀_mem⟩ hobj_cont
    let A_opt : Gamma N n S := gammaOfParam hn q_opt hq_opt_mem
    have hq₀_le : obj (v₀, 0) ≤ (M : ℝ) ^ (1 / p) * R₀ := by
      dsimp [obj]
      have hterm : ∀ j : Fin M, ‖P j - frameProjVal (v₀, 0) (P j)‖ ^ p ≤ R₀ ^ p := by
        intro j
        refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp_pos.le
        dsimp [frameProjVal]
        simp only [inner_zero_right, zero_smul, Finset.sum_const_zero, sub_self, add_zero]
        rw [← starProjection_span_orthonormal hv₀ (P j)]
        have hsum :=
          (Submodule.span ℝ (Set.range v₀)).starProjection_add_starProjection_orthogonal (P j)
        rw [← eq_sub_of_add_eq' hsum]
        exact (Submodule.norm_starProjection_apply_le _ (P j)).trans (hj_le_R₀ j)
      calc
        (∑ j : Fin M, ‖P j - frameProjVal (v₀, 0) (P j)‖ ^ p) ^ (1 / p)
          ≤ (∑ _j : Fin M, R₀ ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
              (Finset.sum_le_sum fun j _ ↦ hterm j) hinv_pos.le
        _ = ((M : ℝ) * R₀ ^ p) ^ (1 / p) := by simp
        _ = (M : ℝ) ^ (1 / p) * (R₀ ^ p) ^ (1 / p) :=
          Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hR₀_nonneg _)
        _ = (M : ℝ) ^ (1 / p) * R₀ := by
          rw [← Real.rpow_mul hR₀_nonneg, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    refine ⟨A_opt, le_antisymm ?_ (dLpWidth_le_dLp A_opt)⟩
    rw [dLpWidth_def]
    refine le_csInf ⟨dLp P A₀.toAffineSubspace p, ⟨A₀, Set.mem_univ A₀, rfl⟩⟩ ?_
    rintro _ ⟨B, _, rfl⟩
    rw [hA_obj q_opt hq_opt_mem]
    by_cases hB_off : ‖affineOffset B.toAffineSubspace‖ ≤ R
    · obtain ⟨qB, hB_mem, hB_eq⟩ := gammaOfParam_mem_of_norm_affineOffset_le hn B hB_off
      calc
        obj q_opt ≤ obj qB := hq_opt_min hB_mem
        _ = dLp P (gammaOfParam hn qB hB_mem).toAffineSubspace p :=
            (hA_obj _ hB_mem).symm
        _ = dLp P B.toAffineSubspace p := by congr 1
    · push Not at hB_off
      obtain ⟨j₀⟩ := hM_ne
      have hproj_le : ‖P j₀ - B.toAffineSubspace.direction.starProjection (P j₀)‖ ≤ R₀ := by
        have hsum :=
          B.toAffineSubspace.direction.starProjection_add_starProjection_orthogonal (P j₀)
        rw [← eq_sub_of_add_eq' hsum]
        exact (Submodule.norm_starProjection_apply_le _ (P j₀)).trans (hj_le_R₀ j₀)
      have hres_B : (M : ℝ) ^ (1 / p) * R₀ ≤ ‖P j₀ - affineProj B.toAffineSubspace (P j₀)‖ := by
        have hres : P j₀ - affineProj B.toAffineSubspace (P j₀) =
            (P j₀ - B.toAffineSubspace.direction.starProjection (P j₀)) -
              affineOffset B.toAffineSubspace := by
          rw [affineProj_def, affineParallelSubspace_def, sub_add_eq_sub_sub]
        have htri : ‖affineOffset B.toAffineSubspace‖ ≤
            ‖P j₀ - affineProj B.toAffineSubspace (P j₀)‖ +
              ‖P j₀ - B.toAffineSubspace.direction.starProjection (P j₀)‖ := by
          calc
            ‖affineOffset B.toAffineSubspace‖ =
                ‖(P j₀ - B.toAffineSubspace.direction.starProjection (P j₀)) -
                  (P j₀ - affineProj B.toAffineSubspace (P j₀))‖ := by rw [hres, sub_sub_cancel]
            _ ≤ ‖P j₀ - B.toAffineSubspace.direction.starProjection (P j₀)‖ +
                  ‖P j₀ - affineProj B.toAffineSubspace (P j₀)‖ := norm_sub_le _ _
            _ = ‖P j₀ - affineProj B.toAffineSubspace (P j₀)‖ +
                  ‖P j₀ - B.toAffineSubspace.direction.starProjection (P j₀)‖ := add_comm _ _
        dsimp [R] at hB_off
        linarith
      have hle_lp : ‖P j₀ - affineProj B.toAffineSubspace (P j₀)‖ ≤ dLp P B.toAffineSubspace p := by
        rw [dLp_def]
        have hsing : ‖P j₀ - affineProj B.toAffineSubspace (P j₀)‖ ^ p ≤
            ∑ j : Fin M, ‖P j - affineProj B.toAffineSubspace (P j)‖ ^ p :=
          Finset.single_le_sum (f := fun i ↦ ‖P i - affineProj B.toAffineSubspace (P i)‖ ^ p)
            (fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ j₀)
        calc
          ‖P j₀ - affineProj B.toAffineSubspace (P j₀)‖ =
              (‖P j₀ - affineProj B.toAffineSubspace (P j₀)‖ ^ p) ^ (1 / p) := by
            rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
          _ ≤ (∑ j : Fin M, ‖P j - affineProj B.toAffineSubspace (P j)‖ ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hsing hinv_pos.le
      calc
        obj q_opt ≤ obj (v₀, 0) := hq_opt_min hq₀_mem
        _ ≤ (M : ℝ) ^ (1 / p) * R₀ := hq₀_le
        _ ≤ ‖P j₀ - affineProj B.toAffineSubspace (P j₀)‖ := hres_B
        _ ≤ dLp P B.toAffineSubspace p := hle_lp

/-! ### 4. Symmetrization and Linear-Subspace Optimality -/

/-- A finite point set `P` is symmetric (`P = P̄`) if and only if `0 ∈ P` and `P` is closed
under negation (`∀ x ∈ P, -x ∈ P`). -/
theorem isSymmetricPointSet_iff {N : ℕ} (P : Finset (EuclideanSpace ℝ (Fin N))) :
    IsSymmetricPointSet P ↔
      (0 : EuclideanSpace ℝ (Fin N)) ∈ P ∧ ∀ x ∈ P, -x ∈ P := by
  rw [isSymmetricPointSet_def, symmetrizeFinset_def]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [h]; simp
    · intro x hx
      have hx' : x ∈ (P.image (fun y ↦ y - pointMean P)) ∪
          (P.image (fun y ↦ pointMean P - y)) ∪ {0} := h ▸ hx
      rw [h]
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hx' ⊢
      rcases hx' with (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | rfl
      · left; right; exact ⟨y, hy, (neg_sub _ _).symm⟩
      · left; left; exact ⟨y, hy, (neg_sub _ _).symm⟩
      · right; simp
  · rintro ⟨h0, hneg⟩
    have hsum_zero : ∑ x ∈ P, x = 0 := by
      have hbij : ∑ x ∈ P, (-x) = ∑ x ∈ P, x := by
        refine Finset.sum_bij (fun x _ ↦ -x) (fun x hx ↦ hneg x hx)
          (fun _ _ _ _ h ↦ neg_injective h)
          (fun y hy ↦ ⟨-y, hneg y hy, neg_neg y⟩)
          (fun _ _ ↦ rfl)
      rw [Finset.sum_neg_distrib, neg_eq_iff_add_eq_zero, ← two_smul ℝ] at hbij
      exact (smul_eq_zero.mp hbij).resolve_left two_ne_zero
    have hmean : pointMean P = 0 := by
      rw [pointMean_def, hsum_zero, smul_zero]
    ext x
    simp only [hmean, sub_zero, zero_sub, Finset.mem_union, Finset.mem_image,
      Finset.mem_singleton]
    constructor
    · intro hx; left; left; exact ⟨x, hx, rfl⟩
    · rintro ((⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | rfl)
      · exact hy
      · exact hneg y hy
      · exact h0

theorem norm_sub_starProjection_sq_add_norm_affineOffset_sq {N : ℕ}
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin N))) [Nonempty A]
    (x : EuclideanSpace ℝ (Fin N)) :
    ‖x - A.direction.starProjection x‖ ^ 2 + ‖affineOffset A‖ ^ 2 =
      (‖x - affineProj A x‖ ^ 2 + ‖(-x) - affineProj A (-x)‖ ^ 2) / 2 := by
  let u : EuclideanSpace ℝ (Fin N) := x - A.direction.starProjection x
  let a : EuclideanSpace ℝ (Fin N) := affineOffset A
  have h1 : x - affineProj A x = u - a := by
    dsimp [u, a]
    rw [affineProj_def, affineParallelSubspace_def, sub_add_eq_sub_sub]
  have h2 : (-x) - affineProj A (-x) = -(u + a) := by
    dsimp [u, a]
    rw [affineProj_def, affineParallelSubspace_def, map_neg, sub_add_eq_sub_sub]
    abel
  change ‖u‖ ^ 2 + ‖a‖ ^ 2 = (‖x - affineProj A x‖ ^ 2 + ‖(-x) - affineProj A (-x)‖ ^ 2) / 2
  rw [h1, h2, norm_neg, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    real_inner_sub_sub_self, real_inner_sub_sub_self, real_inner_add_add_self]
  dsimp [u]
  rw [real_inner_sub_sub_self]
  ring

/-- **Linear-subspace optimality for symmetric sets (`p = ∞`, Section 2.2)**: if `P` is a
symmetric finite point set (`0 ∈ P` and `∀ x ∈ P, -x ∈ P`) and `n ≤ N`, there exists an
`n`-dimensional linear subspace `W` achieving `d^{(∞)}(P, W) = d^{(∞)}_n(P, ℝ^N)`. -/
theorem exists_optimal_submodule_dInfty_of_symmetric {N n : ℕ}
    {P : Finset (EuclideanSpace ℝ (Fin N))}
    (_h0 : (0 : EuclideanSpace ℝ (Fin N)) ∈ P) (hneg : ∀ x ∈ P, -x ∈ P) (hn : n ≤ N) :
    ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
      Module.finrank ℝ W = n ∧
      dInfty (P : Set (EuclideanSpace ℝ (Fin N))) W.toAffineSubspace =
        dInftyWidth n (P : Set (EuclideanSpace ℝ (Fin N))) ⊤ := by
  have hn_top : n ≤ Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin N))) := by
    simpa using hn
  obtain ⟨A, hA⟩ := exists_optimal_affineSubspace_dInfty P ⊤ hn_top
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := A.toAffineSubspace.direction
  have hW_dim : Module.finrank ℝ W = n := A.finrank_eq
  let W_gamma : Gamma N n ⊤ := Gamma.ofSubmodule W le_top hW_dim
  have hbdd : BddAbove ((fun x ↦ ‖x - affineProj A.toAffineSubspace x‖) '' (P : Set _)) :=
    bddAbove_residual_of_isBounded P.finite_toSet.isBounded A.toAffineSubspace
  have hW_le : dInfty (P : Set _) W.toAffineSubspace ≤ dInfty (P : Set _) A.toAffineSubspace := by
    refine dInfty_le_of_forall (dInfty_nonneg _ _) fun x hx ↦ ?_
    rw [affineProj_toAffineSubspace]
    have hx1 : ‖x - affineProj A.toAffineSubspace x‖ ≤ dInfty (P : Set _) A.toAffineSubspace :=
      le_dInfty_of_bddAbove hbdd hx
    have hx2 : ‖(-x) - affineProj A.toAffineSubspace (-x)‖ ≤
        dInfty (P : Set _) A.toAffineSubspace :=
      le_dInfty_of_bddAbove hbdd (hneg x hx)
    have hsq : ‖x - W.starProjection x‖ ^ 2 ≤ dInfty (P : Set _) A.toAffineSubspace ^ 2 := by
      have hid := norm_sub_starProjection_sq_add_norm_affineOffset_sq A.toAffineSubspace x
      have h1 : ‖x - affineProj A.toAffineSubspace x‖ ^ 2 ≤
          dInfty (P : Set _) A.toAffineSubspace ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hx1 2
      have h2 : ‖(-x) - affineProj A.toAffineSubspace (-x)‖ ^ 2 ≤
          dInfty (P : Set _) A.toAffineSubspace ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hx2 2
      have hoff : 0 ≤ ‖affineOffset A.toAffineSubspace‖ ^ 2 := sq_nonneg _
      dsimp [W]
      linarith
    exact (abs_le_of_sq_le_sq' (by linarith [sq_nonneg ‖x - W.starProjection x‖])
      (dInfty_nonneg _ _)).2
  refine ⟨W, hW_dim, le_antisymm (hW_le.trans hA.le) (dInftyWidth_le_dInfty W_gamma)⟩

/-- **Linear-subspace optimality for symmetric sets (`2 ≤ p < ∞`, Section 2.2)**: if `2 ≤ p`,
`P` is a symmetric finite point set, and `n ≤ N`, there exists an `n`-dimensional linear
subspace `W` achieving `d^{(p)}(P, W) = d^{(p)}_n(P, ℝ^N)`. -/
theorem exists_optimal_submodule_finsetDLp_of_symmetric {N n : ℕ} {p : ℝ} (hp : 2 ≤ p)
    {P : Finset (EuclideanSpace ℝ (Fin N))}
    (_h0 : (0 : EuclideanSpace ℝ (Fin N)) ∈ P) (hneg : ∀ x ∈ P, -x ∈ P) (hn : n ≤ N) :
    ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin N)),
      Module.finrank ℝ W = n ∧
      finsetDLp P W.toAffineSubspace p = finsetDLpWidth n P ⊤ p := by
  have hp_pos : 0 < p := by linarith
  have hinv_pos : 0 < 1 / p := one_div_pos.mpr hp_pos
  have hp2 : 1 ≤ p / 2 := by linarith
  have hn_top : n ≤ Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin N))) := by
    simpa using hn
  obtain ⟨A, hA⟩ := exists_optimal_affineSubspace_finsetDLp (by linarith : 1 ≤ p) P ⊤ hn_top
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := A.toAffineSubspace.direction
  have hW_dim : Module.finrank ℝ W = n := A.finrank_eq
  let W_gamma : Gamma N n ⊤ := Gamma.ofSubmodule W le_top hW_dim
  have hconv := convexOn_rpow hp2
  have hterm : ∀ x ∈ P, ‖x - affineProj W.toAffineSubspace x‖ ^ p ≤
      (‖x - affineProj A.toAffineSubspace x‖ ^ p +
        ‖(-x) - affineProj A.toAffineSubspace (-x)‖ ^ p) / 2 := by
    intro x _
    rw [affineProj_toAffineSubspace]
    have hid := norm_sub_starProjection_sq_add_norm_affineOffset_sq A.toAffineSubspace x
    have hsq_le : ‖x - W.starProjection x‖ ^ 2 ≤
        (‖x - affineProj A.toAffineSubspace x‖ ^ 2 +
          ‖(-x) - affineProj A.toAffineSubspace (-x)‖ ^ 2) / 2 := by
      have : 0 ≤ ‖affineOffset A.toAffineSubspace‖ ^ 2 := sq_nonneg _
      dsimp [W]; linarith
    have hrpow1 : ‖x - W.starProjection x‖ ^ p = (‖x - W.starProjection x‖ ^ 2) ^ (p / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      congr 1
      ring
    have hrpow2 : (‖x - affineProj A.toAffineSubspace x‖ ^ 2) ^ (p / 2) =
        ‖x - affineProj A.toAffineSubspace x‖ ^ p := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      congr 1
      ring
    have hrpow3 : (‖(-x) - affineProj A.toAffineSubspace (-x)‖ ^ 2) ^ (p / 2) =
        ‖(-x) - affineProj A.toAffineSubspace (-x)‖ ^ p := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      congr 1
      ring
    calc
      ‖x - W.starProjection x‖ ^ p = (‖x - W.starProjection x‖ ^ 2) ^ (p / 2) := hrpow1
      _ ≤ ((‖x - affineProj A.toAffineSubspace x‖ ^ 2 +
            ‖(-x) - affineProj A.toAffineSubspace (-x)‖ ^ 2) / 2) ^ (p / 2) :=
        Real.rpow_le_rpow (sq_nonneg _) hsq_le (by linarith)
      _ = ((1 / 2 : ℝ) * ‖x - affineProj A.toAffineSubspace x‖ ^ 2 +
            (1 / 2 : ℝ) * ‖(-x) - affineProj A.toAffineSubspace (-x)‖ ^ 2) ^ (p / 2) := by
        ring_nf
      _ ≤ (1 / 2 : ℝ) * (‖x - affineProj A.toAffineSubspace x‖ ^ 2) ^ (p / 2) +
            (1 / 2 : ℝ) * (‖(-x) - affineProj A.toAffineSubspace (-x)‖ ^ 2) ^ (p / 2) :=
        hconv.2 (Set.mem_Ici.mpr (sq_nonneg _)) (Set.mem_Ici.mpr (sq_nonneg _))
          (by norm_num) (by norm_num) (by norm_num)
      _ = (‖x - affineProj A.toAffineSubspace x‖ ^ p +
            ‖(-x) - affineProj A.toAffineSubspace (-x)‖ ^ p) / 2 := by
        rw [hrpow2, hrpow3]; ring
  have hsum_neg : ∑ x ∈ P, ‖(-x) - affineProj A.toAffineSubspace (-x)‖ ^ p =
      ∑ x ∈ P, ‖x - affineProj A.toAffineSubspace x‖ ^ p := by
    refine Finset.sum_bij (fun x _ ↦ -x) (fun x hx ↦ hneg x hx)
      (fun _ _ _ _ h ↦ neg_injective h)
      (fun y hy ↦ ⟨-y, hneg y hy, neg_neg y⟩)
      (fun _ _ ↦ rfl)
  have hsum_le : ∑ x ∈ P, ‖x - affineProj W.toAffineSubspace x‖ ^ p ≤
      ∑ x ∈ P, ‖x - affineProj A.toAffineSubspace x‖ ^ p := by
    calc
      ∑ x ∈ P, ‖x - affineProj W.toAffineSubspace x‖ ^ p
        ≤ ∑ x ∈ P, (‖x - affineProj A.toAffineSubspace x‖ ^ p +
            ‖(-x) - affineProj A.toAffineSubspace (-x)‖ ^ p) / 2 :=
        Finset.sum_le_sum hterm
      _ = ((∑ x ∈ P, ‖x - affineProj A.toAffineSubspace x‖ ^ p) +
            ∑ x ∈ P, ‖(-x) - affineProj A.toAffineSubspace (-x)‖ ^ p) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ = ∑ x ∈ P, ‖x - affineProj A.toAffineSubspace x‖ ^ p := by
        rw [hsum_neg]; ring
  have hW_le : finsetDLp P W.toAffineSubspace p ≤ finsetDLp P A.toAffineSubspace p := by
    rw [finsetDLp_def, finsetDLp_def]
    exact Real.rpow_le_rpow
      (Finset.sum_nonneg fun x _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsum_le hinv_pos.le
  refine ⟨W, hW_dim, le_antisymm (hW_le.trans hA.le) (finsetDLpWidth_le_finsetDLp W_gamma)⟩

end Papers.arxiv_1312_1413
