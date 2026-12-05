module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Iwen, Felix Krahmer, "Fast Subspace
   Approximation via Greedy Least-Squares", arXiv:1312.1413 (v1),
   https://arxiv.org/abs/1312.1413. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Definitions for Fast Subspace Approximation via Greedy Least-Squares

Core definitions from Section 2 (`sec:Prelim`) of Mark Iwen and Felix Krahmer,
*Fast Subspace Approximation via Greedy Least-Squares* (`arXiv:1312.1413v1`):

* Affine subspaces `Gamma N n S` of dimension `n` inside a subspace `S ≤ ℝ^N`, minimum-norm
  offset `affineOffset`, parallel linear subspace `affineParallelSubspace`, and orthogonal
  projection `affineProj`.
* Point-set approximation errors `dInfty`, `dLp`, `finsetDLp` and Kolmogorov-type `n`-widths
  `dInftyWidth`, `dLpWidth`, `finsetDLpWidth`.
* Symmetrized translation `symmetrizeFinset`, symmetric point sets `IsSymmetricPointSet`,
  centered positive-definite ellipsoids `psdEllipsoid`, and column-point matrix `pointMatrix`.

## Main declarations

* `Papers.«arxiv-1312.1413».Gamma`
* `Papers.«arxiv-1312.1413».affineOffset`
* `Papers.«arxiv-1312.1413».affineParallelSubspace`
* `Papers.«arxiv-1312.1413».affineProj`
* `Papers.«arxiv-1312.1413».dInfty`
* `Papers.«arxiv-1312.1413».dInftyWidth`
* `Papers.«arxiv-1312.1413».errorVec`
* `Papers.«arxiv-1312.1413».lpVecNorm`
* `Papers.«arxiv-1312.1413».dLp`
* `Papers.«arxiv-1312.1413».dLpWidth`
* `Papers.«arxiv-1312.1413».finsetDLp`
* `Papers.«arxiv-1312.1413».finsetDLpWidth`
* `Papers.«arxiv-1312.1413».pointMean`
* `Papers.«arxiv-1312.1413».symmetrizeFinset`
* `Papers.«arxiv-1312.1413».IsSymmetricPointSet`
* `Papers.«arxiv-1312.1413».psdEllipsoid`
* `Papers.«arxiv-1312.1413».pointMatrix`

## Source correspondence

* `Kolm_Width_JVer_SUBMITTED.tex`, Section 2 and Section 3:
  - Eqs. (2)–(4) -> `affineOffset`, `affineParallelSubspace`, `affineProj`
  - Eqs. (5)–(6) -> `dInfty`, `dInftyWidth`
  - Eqs. (8)–(13) -> `errorVec`, `lpVecNorm`, `dLp`, `dLpWidth`, `finsetDLp`, `finsetDLpWidth`
  - Eqs. (15)–(16) -> `pointMean`, `symmetrizeFinset`, `IsSymmetricPointSet`
  - Lemma 1 -> `psdEllipsoid`
  - Eq. (19) -> `pointMatrix`

## Formalization notes

None in definitions; see `Papers/arxiv-1312.1413/README.md` (`## Formalization Notes`) and
`Papers/arxiv-1312.1413/Errata.lean` for discrepancies in Lemma 1(6) and Lemma 3.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_1312_1413

/-! ### 1. Affine Subspaces and Orthogonal Projections -/

/-- The family `Γ_n(S)` of nonempty `n`-dimensional affine subspaces contained in a linear
subspace `S ≤ EuclideanSpace ℝ (Fin N)`. -/
@[ext]
structure Gamma (N n : ℕ) (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) : Type where
  /-- The underlying affine subspace of `ℝ^N`. -/
  toAffineSubspace : AffineSubspace ℝ (EuclideanSpace ℝ (Fin N))
  /-- Nonemptiness of the affine subspace. -/
  nonempty : Nonempty toAffineSubspace
  /-- Containment inside the ambient subspace `S`. -/
  le_subspace : toAffineSubspace ≤ S.toAffineSubspace
  /-- Dimension `n` of the parallel direction subspace. -/
  finrank_eq : Module.finrank ℝ toAffineSubspace.direction = n

instance {N n : ℕ} {S : Submodule ℝ (EuclideanSpace ℝ (Fin N))} (A : Gamma N n S) :
    Nonempty A.toAffineSubspace := A.nonempty

scoped instance {N : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    Nonempty W.toAffineSubspace :=
  ⟨⟨0, Submodule.mem_toAffineSubspace.mpr W.zero_mem⟩⟩

/-- Embed a linear subspace `W ≤ S` of dimension `n` as an element of `Gamma N n S`. -/
def Gamma.ofSubmodule {N n : ℕ} {S : Submodule ℝ (EuclideanSpace ℝ (Fin N))}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (hWS : W ≤ S)
    (hdim : Module.finrank ℝ W = n) : Gamma N n S where
  toAffineSubspace := W.toAffineSubspace
  nonempty := ⟨⟨0, Submodule.zero_mem W⟩⟩
  le_subspace := fun _ hx ↦ hWS hx
  finrank_eq := by rw [Submodule.toAffineSubspace_direction]; exact hdim

/-- The linear subspace `S_A` parallel to an affine subspace `A` (Eq. (3)). -/
noncomputable def affineParallelSubspace {N : ℕ}
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin N))) :
    Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  A.direction

/-- Definitional unfolding of `affineParallelSubspace`. -/
theorem affineParallelSubspace_def {N : ℕ}
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin N))) :
    affineParallelSubspace A = A.direction := rfl

/-- The minimum-Euclidean-norm offset `a_A := argmin_{x ∈ A} ‖x‖_2` of a nonempty affine
subspace `A`, given by projecting any basepoint of `A` onto `A.directionᗮ` (Eq. (2)). -/
noncomputable def affineOffset {N : ℕ}
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin N))) [Nonempty A] :
    EuclideanSpace ℝ (Fin N) :=
  A.directionᗮ.starProjection (Classical.arbitrary A).1

/-- Definitional unfolding of `affineOffset`. -/
theorem affineOffset_def {N : ℕ}
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin N))) [Nonempty A] :
    affineOffset A = A.directionᗮ.starProjection (Classical.arbitrary A).1 := rfl

/-- `affineOffset A` is independent of the choice of point `p ∈ A`. -/
theorem affineOffset_eq_starProjection_of_mem {N : ℕ}
    {A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin N))} [Nonempty A]
    {p : EuclideanSpace ℝ (Fin N)} (hp : p ∈ A) :
    affineOffset A = A.directionᗮ.starProjection p := by
  rw [affineOffset_def, ← sub_eq_zero, ← map_sub, Submodule.starProjection_apply_eq_zero_iff,
    Submodule.orthogonal_orthogonal]
  have hsub : (Classical.arbitrary A).1 -ᵥ p ∈ A.direction :=
    AffineSubspace.vsub_mem_direction (Classical.arbitrary A).2 hp
  simpa [vsub_eq_sub] using hsub

/-- `affineOffset A` lies in `A`. -/
theorem affineOffset_mem {N : ℕ}
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin N))) [Nonempty A] :
    affineOffset A ∈ A := by
  have hsum : A.direction.starProjection (Classical.arbitrary A).1 +
      A.directionᗮ.starProjection (Classical.arbitrary A).1 =
      (Classical.arbitrary A).1 :=
    Submodule.starProjection_add_starProjection_orthogonal (Classical.arbitrary A).1
  have hdiff : affineOffset A -ᵥ (Classical.arbitrary A).1 ∈ A.direction := by
    have heq : affineOffset A -ᵥ (Classical.arbitrary A).1 =
        -(A.direction.starProjection (Classical.arbitrary A).1) := by
      rw [vsub_eq_sub, affineOffset_def, sub_eq_iff_eq_add, neg_add_eq_sub]
      exact eq_sub_of_add_eq' hsum
    rw [heq]
    exact A.direction.neg_mem (Submodule.starProjection_apply_mem _ _)
  simpa only [vsub_vadd] using
    AffineSubspace.vadd_mem_of_mem_direction hdiff (Classical.arbitrary A).2

/-- `affineOffset A` is orthogonal to `affineParallelSubspace A` (`a_A ∈ S_A^⊥`). -/
theorem affineOffset_mem_orthogonal {N : ℕ}
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin N))) [Nonempty A] :
    affineOffset A ∈ (affineParallelSubspace A)ᗮ :=
  Submodule.starProjection_apply_mem A.directionᗮ _

/-- Orthogonal projection `Π_A : ℝ^N → ℝ^N` onto a nonempty affine subspace `A`, defined via
`Π_A x := Π_{S_A} x + a_A` (Eq. (4)). -/
noncomputable def affineProj {N : ℕ}
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin N))) [Nonempty A]
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  (affineParallelSubspace A).starProjection x + affineOffset A

/-- Definitional unfolding of `affineProj`. -/
theorem affineProj_def {N : ℕ}
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin N))) [Nonempty A]
    (x : EuclideanSpace ℝ (Fin N)) :
    affineProj A x = (affineParallelSubspace A).starProjection x + affineOffset A := rfl

/-- Decomposition `Π_A x = Π_{S_A} x + a_A` (Eq. (4)). -/
theorem affineProj_eq_starProjection_add_offset {N : ℕ}
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin N))) [Nonempty A]
    (x : EuclideanSpace ℝ (Fin N)) :
    affineProj A x = (affineParallelSubspace A).starProjection x + affineOffset A := rfl

/-- `affineProj A x` lies in `A`. -/
theorem affineProj_mem {N : ℕ}
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin N))) [Nonempty A]
    (x : EuclideanSpace ℝ (Fin N)) :
    affineProj A x ∈ A := by
  have hdiff : affineProj A x -ᵥ affineOffset A ∈ A.direction := by
    rw [vsub_eq_sub, affineProj_def, add_sub_cancel_right]
    exact Submodule.starProjection_apply_mem _ _
  simpa only [vsub_vadd] using
    AffineSubspace.vadd_mem_of_mem_direction hdiff (affineOffset_mem A)

/-- Residual `x - Π_A x` is orthogonal to `affineParallelSubspace A`. -/
theorem sub_affineProj_mem_orthogonal {N : ℕ}
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin N))) [Nonempty A]
    (x : EuclideanSpace ℝ (Fin N)) :
    x - affineProj A x ∈ (affineParallelSubspace A)ᗮ := by
  have hsum : A.direction.starProjection x + A.directionᗮ.starProjection x = x :=
    Submodule.starProjection_add_starProjection_orthogonal x
  have heq : x - affineProj A x =
      A.directionᗮ.starProjection x - affineOffset A := by
    rw [affineProj_def, affineParallelSubspace_def, ← sub_sub, sub_eq_iff_eq_add,
      sub_add_cancel]
    exact (eq_sub_of_add_eq' hsum).symm
  rw [heq, affineParallelSubspace_def]
  exact A.directionᗮ.sub_mem (Submodule.starProjection_apply_mem _ _)
    (affineOffset_mem_orthogonal A)

/-- On a linear subspace `W.toAffineSubspace`, `affineOffset` is `0`. -/
@[simp]
theorem affineOffset_toAffineSubspace {N : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin N))) [Nonempty W.toAffineSubspace] :
    affineOffset W.toAffineSubspace = 0 := by
  rw [affineOffset_eq_starProjection_of_mem (p := 0) (Submodule.zero_mem W), map_zero]

/-- On a linear subspace `W.toAffineSubspace`, `affineProj` coincides with `W.starProjection`. -/
@[simp]
theorem affineProj_toAffineSubspace {N : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin N))) [Nonempty W.toAffineSubspace]
    (x : EuclideanSpace ℝ (Fin N)) :
    affineProj W.toAffineSubspace x = W.starProjection x := by
  rw [affineProj_def, affineOffset_toAffineSubspace, add_zero,
    affineParallelSubspace_def, Submodule.toAffineSubspace_direction]

/-! ### 2. Approximation Distances and Kolmogorov Widths -/

/-- Worst-case Euclidean approximation error `d^{(∞)}(T, A) := sup_{x ∈ T} ‖x - Π_A x‖_2`
(Eq. (5)). -/
noncomputable def dInfty {N : ℕ} (T : Set (EuclideanSpace ℝ (Fin N)))
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin N))) [Nonempty A] : ℝ :=
  sSup ((fun x ↦ ‖x - affineProj A x‖) '' T)

/-- Definitional unfolding of `dInfty`. -/
theorem dInfty_def {N : ℕ} (T : Set (EuclideanSpace ℝ (Fin N)))
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin N))) [Nonempty A] :
    dInfty T A = sSup ((fun x ↦ ‖x - affineProj A x‖) '' T) := rfl

/-- Euclidean Kolmogorov `n`-width `d^{(∞)}_n(T, S) := inf_{A ∈ Γ_n(S)} d^{(∞)}(T, A)`
(Eq. (6)). -/
noncomputable def dInftyWidth {N : ℕ} (n : ℕ) (T : Set (EuclideanSpace ℝ (Fin N)))
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) : ℝ :=
  sInf ((fun A : Gamma N n S ↦ dInfty T A.toAffineSubspace) '' Set.univ)

/-- Definitional unfolding of `dInftyWidth`. -/
theorem dInftyWidth_def {N : ℕ} (n : ℕ) (T : Set (EuclideanSpace ℝ (Fin N)))
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    dInftyWidth n T S =
      sInf ((fun A : Gamma N n S ↦ dInfty T A.toAffineSubspace) '' Set.univ) := rfl

/-- Pointwise Euclidean residual vector `(e_A)_j := ‖P j - Π_A(P j)‖_2` (Eq. (8)). -/
noncomputable def errorVec {N M : ℕ} (P : Fin M → EuclideanSpace ℝ (Fin N))
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin N))) [Nonempty A] : Fin M → ℝ :=
  fun j ↦ ‖P j - affineProj A (P j)‖

/-- Definitional unfolding of `errorVec`. -/
theorem errorVec_def {N M : ℕ} (P : Fin M → EuclideanSpace ℝ (Fin N))
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin N))) [Nonempty A] :
    errorVec P A = fun j ↦ ‖P j - affineProj A (P j)‖ := rfl

/-- Entry evaluation of `errorVec`. -/
@[simp]
theorem errorVec_apply {N M : ℕ} (P : Fin M → EuclideanSpace ℝ (Fin N))
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin N))) [Nonempty A] (j : Fin M) :
    errorVec P A j = ‖P j - affineProj A (P j)‖ := rfl

/-- Finite-dimensional `ℓ_p` norm `(∑_j |e_j|^p)^{1/p}` for real `p > 0`. -/
noncomputable def lpVecNorm {M : ℕ} (p : ℝ) (e : Fin M → ℝ) : ℝ :=
  (∑ j : Fin M, |e j| ^ p) ^ (1 / p)

/-- Definitional unfolding of `lpVecNorm`. -/
theorem lpVecNorm_def {M : ℕ} (p : ℝ) (e : Fin M → ℝ) :
    lpVecNorm p e = (∑ j : Fin M, |e j| ^ p) ^ (1 / p) := rfl

/-- Cumulative `ℓ_p` subspace approximation error `d^{(p)}(P, A) := ‖e_A‖_p` (Eq. (13)). -/
noncomputable def dLp {N M : ℕ} (P : Fin M → EuclideanSpace ℝ (Fin N))
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin N))) [Nonempty A] (p : ℝ) : ℝ :=
  lpVecNorm p (errorVec P A)

/-- Definitional unfolding of `dLp`. -/
theorem dLp_def {N M : ℕ} (P : Fin M → EuclideanSpace ℝ (Fin N))
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin N))) [Nonempty A] (p : ℝ) :
    dLp P A p = (∑ j : Fin M, ‖P j - affineProj A (P j)‖ ^ p) ^ (1 / p) := by
  simp [dLp, lpVecNorm, errorVec, abs_of_nonneg (norm_nonneg _)]

/-- Optimal `n`-dimensional `ℓ_p` subspace approximation error
`d^{(p)}_n(P, S) := inf_{A ∈ Γ_n(S)} d^{(p)}(P, A)` (Eq. (11)). -/
noncomputable def dLpWidth {N M : ℕ} (n : ℕ) (P : Fin M → EuclideanSpace ℝ (Fin N))
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (p : ℝ) : ℝ :=
  sInf ((fun A : Gamma N n S ↦ dLp P A.toAffineSubspace p) '' Set.univ)

/-- Definitional unfolding of `dLpWidth`. -/
theorem dLpWidth_def {N M : ℕ} (n : ℕ) (P : Fin M → EuclideanSpace ℝ (Fin N))
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (p : ℝ) :
    dLpWidth n P S p =
      sInf ((fun A : Gamma N n S ↦ dLp P A.toAffineSubspace p) '' Set.univ) := rfl

/-- Cumulative `ℓ_p` approximation error `d^{(p)}(T, A) := (∑_{x ∈ T} ‖x - Π_A x‖_2^p)^{1/p}`
for a finite point set `T : Finset (EuclideanSpace ℝ (Fin N))`. -/
noncomputable def finsetDLp {N : ℕ} (T : Finset (EuclideanSpace ℝ (Fin N)))
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin N))) [Nonempty A] (p : ℝ) : ℝ :=
  (∑ x ∈ T, ‖x - affineProj A x‖ ^ p) ^ (1 / p)

/-- Definitional unfolding of `finsetDLp`. -/
theorem finsetDLp_def {N : ℕ} (T : Finset (EuclideanSpace ℝ (Fin N)))
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin N))) [Nonempty A] (p : ℝ) :
    finsetDLp T A p = (∑ x ∈ T, ‖x - affineProj A x‖ ^ p) ^ (1 / p) := rfl

/-- Optimal `n`-dimensional `ℓ_p` subspace approximation error
`d^{(p)}_n(T, S) := inf_{A ∈ Γ_n(S)} d^{(p)}(T, A)` for a finite point set `T`. -/
noncomputable def finsetDLpWidth {N : ℕ} (n : ℕ) (T : Finset (EuclideanSpace ℝ (Fin N)))
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (p : ℝ) : ℝ :=
  sInf ((fun A : Gamma N n S ↦ finsetDLp T A.toAffineSubspace p) '' Set.univ)

/-- Definitional unfolding of `finsetDLpWidth`. -/
theorem finsetDLpWidth_def {N : ℕ} (n : ℕ) (T : Finset (EuclideanSpace ℝ (Fin N)))
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (p : ℝ) :
    finsetDLpWidth n T S p =
      sInf ((fun A : Gamma N n S ↦ finsetDLp T A.toAffineSubspace p) '' Set.univ) := rfl

/-! ### 3. Symmetrization, Ellipsoids, and Data Matrix -/

/-- Centroid `p̄ := (1 / |T|) ∑_{x ∈ T} x` of a finite point set `T` (Eq. (15)). -/
noncomputable def pointMean {N : ℕ} (T : Finset (EuclideanSpace ℝ (Fin N))) :
    EuclideanSpace ℝ (Fin N) :=
  (1 / (T.card : ℝ)) • ∑ x ∈ T, x

/-- Definitional unfolding of `pointMean`. -/
theorem pointMean_def {N : ℕ} (T : Finset (EuclideanSpace ℝ (Fin N))) :
    pointMean T = (1 / (T.card : ℝ)) • ∑ x ∈ T, x := rfl

/-- Symmetrized translation `P̄ := (P - p̄) ∪ (p̄ - P) ∪ {0}` of a finite point set `P`
(Eq. (16)). -/
noncomputable def symmetrizeFinset {N : ℕ} (P : Finset (EuclideanSpace ℝ (Fin N))) :
    Finset (EuclideanSpace ℝ (Fin N)) :=
  let pbar := pointMean P
  (P.image (fun x ↦ x - pbar)) ∪ (P.image (fun x ↦ pbar - x)) ∪ {0}

/-- Definitional unfolding of `symmetrizeFinset`. -/
theorem symmetrizeFinset_def {N : ℕ} (P : Finset (EuclideanSpace ℝ (Fin N))) :
    symmetrizeFinset P =
      (P.image (fun x ↦ x - pointMean P)) ∪ (P.image (fun x ↦ pointMean P - x)) ∪ {0} := rfl

/-- A finite point set `P` is symmetric if `P = P̄` (Section 2.2). -/
def IsSymmetricPointSet {N : ℕ} (P : Finset (EuclideanSpace ℝ (Fin N))) : Prop :=
  P = symmetrizeFinset P

/-- Definitional unfolding of `IsSymmetricPointSet`. -/
theorem isSymmetricPointSet_def {N : ℕ} (P : Finset (EuclideanSpace ℝ (Fin N))) :
    IsSymmetricPointSet P ↔ P = symmetrizeFinset P := Iff.rfl

/-- Origin-centered ellipsoid `E = { x ∈ ℝ^N | xᵀ Q x ≤ 1 }` defined by a matrix `Q`
(Lemma 1). -/
def psdEllipsoid {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) :
    Set (EuclideanSpace ℝ (Fin N)) :=
  { x | ⟪x, Q.toEuclideanLin x⟫_ℝ ≤ 1 }

/-- Membership characterization for `psdEllipsoid`. -/
@[simp]
theorem mem_psdEllipsoid_iff {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    x ∈ psdEllipsoid Q ↔ ⟪x, Q.toEuclideanLin x⟫_ℝ ≤ 1 := Iff.rfl

/-- Matrix `X = (p_1, …, p_M) ∈ ℝ^{N × M}` whose columns are the indexed points `P`
(Eq. (19)). -/
def pointMatrix {N M : ℕ} (P : Fin M → EuclideanSpace ℝ (Fin N)) :
    Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun i j ↦ (P j).ofLp i

/-- Entry evaluation of `pointMatrix`. -/
@[simp]
theorem pointMatrix_apply {N M : ℕ} (P : Fin M → EuclideanSpace ℝ (Fin N))
    (i : Fin N) (j : Fin M) :
    pointMatrix P i j = (P j).ofLp i := rfl

end Papers.arxiv_1312_1413
