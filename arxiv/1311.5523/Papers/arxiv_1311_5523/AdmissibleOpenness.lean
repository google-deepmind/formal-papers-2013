module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexisz Tamás Gaál, "Long range order in a hard disk model in statistical mechanics",
arXiv:1311.5523 (v1), https://arxiv.org/abs/1311.5523, DOI: 10.1214/ECP.v19-3047.
Original paper copyright (c) 2013 Alexisz Tamás Gaál, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import PaperLib.Analysis.Sobolev.GeometricRigidity
public import Papers.arxiv_1311_5523.PiecewiseAffine

import PaperLib.Topology.BorsukUlam.InvarianceDomain

/-!
# Admissible Configurations, Topological Bijectivity, Openness, and Area Invariance

This module formalizes the admissibility conditions `(Ω1)`–`(Ω3)` and configuration spaces
`Ω_∞`, `Ω^{per}_{N, l}`, and `Ω_{N, l}` from Section 3 of arXiv:1311.5523v1, together with:
- equivalence of the constant per-triangle Jacobian condition `(Ω3)` and pointwise positivity of
  `det(∇ω̂(p))` on all open lattice triangles;
- `SO(2)` rotational invariance of `Ω_∞` (Section 4) and admissibility/nonemptiness witnessed by
  the scaled standard lattice configuration `ω_l` (Section 3);
- equivalence of global injectivity `(Ω2)` and bijectivity (hence homeomorphism) of `ω̂` for
  periodic configurations via Brouwer's invariance of domain (Section 3);
- global antilipschitzness of `ω̂` on `ℝ²` and openness of `Ω_{N, l}` in `(ℝ²)^{I_N}` (Section 3);
- topological invariance of the deformed box area (`\label{maxarea1}`, Section 5).

## Main declarations

- `HasBondLengthBounds`, `HasInjectiveExtension`,
  `IsOrientationPreserving`, `IsAdmissible`: admissibility
  conditions `(Ω1)`, `(Ω2)`, `(Ω3)`, and their conjunction.
- `isOrientationPreserving_iff_forall_allTriangles`: equivalence of `(Ω3)` with
  pointwise Fréchet Jacobian determinant positivity on all `T ∈ allTriangles`.
- `admissibleConfigs`, `periodicConfigs`,
  `admissiblePeriodicConfigs`, `admissibleBoxConfigs`:
  configuration spaces `Ω_∞`, `Ω^{per}_{N, l}`, `Ω_{N, l}`, and its `(ℝ²)^{I_N}` model.
- `rotate_mem_admissibleConfigs`,
  `scaledStandardConfig_mem_admissibleConfigs`,
  `admissibleBoxConfigs_nonempty`: `SO(2)` invariance of `Ω_∞` and nonemptiness
  of `Ω_{N, l}`.
- `hasInjectiveExtension_iff_bijective_of_isPeriodic`,
  `affineExtHomeomorph`: bijectivity and global homeomorphism induced by `ω̂`.
- `exists_pos_mul_norm_sub_le_affineExt`,
  `isOpen_admissibleBoxConfigs`: global antilipschitz lower bound for `ω̂` and
  openness of `admissibleBoxConfigs N hN ε l`.
- `sum_boxTriangles_volume_real_image_sub`: topological area invariance identity.

## Source correspondence

Corresponds to Section 3 (definitions of `(Ω1)`–`(Ω3)`, `Ω_{N, l}`, `Ω_∞`, bijectivity of `ω̂` on
`Ω^{per}_{N, l}`, nonemptiness and openness of `Ω_{N, l}`), Section 4 (`SO(2)` rotational
invariance of `Ω_∞`), and Section 5 of arXiv:1311.5523v1.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped Pointwise Matrix NNReal ENNReal

namespace Papers.arxiv_1311_5523

/-! ### 1. Admissibility conditions `(Ω1)`–`(Ω3)` and configuration spaces -/

/-- Bond-length condition `(Ω1)`: for every unit lattice bond `(x, y) ∈ E`, the Euclidean distance
`‖ω x - ω y‖` lies strictly between `1` and `1 + ε`. -/
def HasBondLengthBounds (ε : ℝ) (ω : Config) : Prop :=
  ∀ x y : triangularLattice, IsBond x y → 1 < ‖ω x - ω y‖ ∧ ‖ω x - ω y‖ < 1 + ε
/-- Definitional unfolding of `HasBondLengthBounds`. -/
theorem hasBondLengthBounds_def (ε : ℝ) (ω : Config) :
    HasBondLengthBounds ε ω ↔
      ∀ x y : triangularLattice, IsBond x y → 1 < ‖ω x - ω y‖ ∧ ‖ω x - ω y‖ < 1 + ε := Iff.rfl
@[simp, grind =] theorem hasBondLengthBounds_iff {ε : ℝ} {ω : Config} :
    HasBondLengthBounds ε ω ↔
      ∀ x y : triangularLattice, IsBond x y → 1 < ‖ω x - ω y‖ ∧ ‖ω x - ω y‖ < 1 + ε := Iff.rfl

/-- Global injectivity condition `(Ω2)`: the piecewise-affine extension
`affineExt ω : Plane → Plane` is injective. -/
def HasInjectiveExtension (ω : Config) : Prop := Function.Injective (affineExt ω)
/-- Definitional unfolding of `HasInjectiveExtension`. -/
theorem hasInjectiveExtension_def (ω : Config) :
    HasInjectiveExtension ω ↔ Function.Injective (affineExt ω) := Iff.rfl
@[simp, grind =] theorem hasInjectiveExtension_iff {ω : Config} :
    HasInjectiveExtension ω ↔ Function.Injective (affineExt ω) := Iff.rfl

/-- Orientation-preservation condition `(Ω3)`: on every lattice triangle `△_{x, z}` (`x ∈ I`,
`z ∈ {e1, tau}`), the constant Jacobian matrix `triJacobian ω x z` has positive determinant. -/
def IsOrientationPreserving (ω : Config) : Prop :=
  ∀ x : triangularLattice, ∀ z ∈ ({e1, tau} : Set Plane), 0 < (triJacobian ω x z).det
/-- Definitional unfolding of `IsOrientationPreserving`. -/
theorem isOrientationPreserving_def (ω : Config) :
    IsOrientationPreserving ω ↔
      ∀ x : triangularLattice, ∀ z ∈ ({e1, tau} : Set Plane), 0 < (triJacobian ω x z).det :=
  Iff.rfl
@[simp, grind =] theorem isOrientationPreserving_iff {ω : Config} :
    IsOrientationPreserving ω ↔
      ∀ x : triangularLattice, ∀ z ∈ ({e1, tau} : Set Plane), 0 < (triJacobian ω x z).det :=
  Iff.rfl

/-- Equivalence of `IsOrientationPreserving` with pointwise positivity of the Fréchet Jacobian
determinant `(GeometricRigidity.fderivMatrix (fderiv ℝ (affineExt ω) p)).det` on every open lattice
triangle `T ∈ allTriangles`. -/
theorem isOrientationPreserving_iff_forall_allTriangles (ω : Config) :
    IsOrientationPreserving ω ↔
      ∀ T ∈ allTriangles, ∀ p ∈ T,
        0 < (GeometricRigidity.fderivMatrix (fderiv ℝ (affineExt ω) p)).det := by
  rw [isOrientationPreserving_iff]
  refine ⟨fun hor T hT p hp ↦ ?_, fun hall x z hz ↦ ?_⟩
  · rcases (mem_allTriangles_iff T).mp hT with ⟨x, z, hz, rfl⟩
    rw [(hasFDerivAt_affineExt ω x hz hp).fderiv, GeometricRigidity.fderivMatrix_toEuclideanLin]
    exact hor x z hz
  · obtain ⟨p, hp⟩ := openTriangle_nonempty x z
    have hpos := hall (openTriangle x z) ⟨x, z, hz, rfl⟩ p hp
    rwa [(hasFDerivAt_affineExt ω x hz hp).fderiv,
      GeometricRigidity.fderivMatrix_toEuclideanLin] at hpos

/-- Full admissibility predicate `(Ω1)`–`(Ω3)` for a point configuration `ω : Config` with
bond-length parameter `ε`. -/
def IsAdmissible (ε : ℝ) (ω : Config) : Prop :=
  HasBondLengthBounds ε ω ∧ HasInjectiveExtension ω ∧ IsOrientationPreserving ω
/-- Definitional unfolding of `IsAdmissible`. -/
theorem isAdmissible_def (ε : ℝ) (ω : Config) :
    IsAdmissible ε ω ↔
      HasBondLengthBounds ε ω ∧ HasInjectiveExtension ω ∧ IsOrientationPreserving ω := Iff.rfl
@[simp, grind =] theorem isAdmissible_iff {ε : ℝ} {ω : Config} :
    IsAdmissible ε ω ↔
      HasBondLengthBounds ε ω ∧ HasInjectiveExtension ω ∧ IsOrientationPreserving ω := Iff.rfl

/-- Projection from `IsAdmissible` to `(Ω1)` (`HasBondLengthBounds`). -/
theorem IsAdmissible.hasBondLengthBounds {ε : ℝ} {ω : Config} (h : IsAdmissible ε ω) :
    HasBondLengthBounds ε ω := h.1

/-- Projection from `IsAdmissible` to `(Ω2)` (`HasInjectiveExtension`). -/
theorem IsAdmissible.hasInjectiveExtension {ε : ℝ} {ω : Config} (h : IsAdmissible ε ω) :
    HasInjectiveExtension ω := h.2.1

/-- Projection from `IsAdmissible` to `(Ω3)` (`IsOrientationPreserving`). -/
theorem IsAdmissible.isOrientationPreserving {ε : ℝ} {ω : Config} (h : IsAdmissible ε ω) :
    IsOrientationPreserving ω := h.2.2

/-- Infinite-volume admissible configuration space `Ω_∞ = {ω ∈ Ω | IsAdmissible ε ω}`. -/
def admissibleConfigs (ε : ℝ) : Set Config := {ω | IsAdmissible ε ω}
/-- Definitional unfolding of `admissibleConfigs`. -/
theorem admissibleConfigs_def (ε : ℝ) : admissibleConfigs ε = {ω | IsAdmissible ε ω} := rfl
@[simp, grind =] theorem mem_admissibleConfigs_iff {ε : ℝ} {ω : Config} :
    ω ∈ admissibleConfigs ε ↔ IsAdmissible ε ω := Iff.rfl

/-- Periodic configuration space `Ω^{per}_{N, l} = {ω ∈ Ω | IsPeriodic N l ω}`. -/
def periodicConfigs (N : ℕ) (l : ℝ) : Set Config := {ω | IsPeriodic N l ω}
/-- Definitional unfolding of `periodicConfigs`. -/
theorem periodicConfigs_def (N : ℕ) (l : ℝ) : periodicConfigs N l = {ω | IsPeriodic N l ω} := rfl
@[simp, grind =] theorem mem_periodicConfigs_iff {N : ℕ} {l : ℝ} {ω : Config} :
    ω ∈ periodicConfigs N l ↔ IsPeriodic N l ω := Iff.rfl

/-- Admissible `N`-periodic configuration space
`Ω_{N, l} = {ω ∈ Ω | IsPeriodic N l ω ∧ IsAdmissible ε ω}`. -/
def admissiblePeriodicConfigs (N : ℕ) (ε l : ℝ) : Set Config :=
  {ω | IsPeriodic N l ω ∧ IsAdmissible ε ω}
/-- Definitional unfolding of `admissiblePeriodicConfigs`. -/
theorem admissiblePeriodicConfigs_def (N : ℕ) (ε l : ℝ) :
    admissiblePeriodicConfigs N ε l = {ω | IsPeriodic N l ω ∧ IsAdmissible ε ω} := rfl
@[simp, grind =] theorem mem_admissiblePeriodicConfigs_iff {N : ℕ} {ε l : ℝ} {ω : Config} :
    ω ∈ admissiblePeriodicConfigs N ε l ↔ IsPeriodic N l ω ∧ IsAdmissible ε ω := Iff.rfl

/-- Finite-box representation of `Ω_{N, l}` in `BoxConfig N = (ℝ²)^{I_N}` (`1 ≤ N`). -/
def admissibleBoxConfigs (N : ℕ) (hN : 1 ≤ N) (ε l : ℝ) : Set (BoxConfig N) :=
  {ω₀ | IsAdmissible ε (periodicExtend N hN l ω₀)}
/-- Definitional unfolding of `admissibleBoxConfigs`. -/
theorem admissibleBoxConfigs_def (N : ℕ) (hN : 1 ≤ N) (ε l : ℝ) :
    admissibleBoxConfigs N hN ε l = {ω₀ | IsAdmissible ε (periodicExtend N hN l ω₀)} := rfl
@[simp, grind =] theorem mem_admissibleBoxConfigs_iff {N : ℕ} {hN : 1 ≤ N} {ε l : ℝ}
    {ω₀ : BoxConfig N} :
    ω₀ ∈ admissibleBoxConfigs N hN ε l ↔ IsAdmissible ε (periodicExtend N hN l ω₀) := Iff.rfl

/-- `periodicExtend N hN l ω₀` belongs to `admissiblePeriodicConfigs N ε l` if and only if `ω₀`
belongs to `admissibleBoxConfigs N hN ε l`. -/
@[grind =] theorem periodicExtend_mem_admissiblePeriodicConfigs_iff {N : ℕ} (hN : 1 ≤ N)
    {ε l : ℝ} {ω₀ : BoxConfig N} :
    periodicExtend N hN l ω₀ ∈ admissiblePeriodicConfigs N ε l ↔
      ω₀ ∈ admissibleBoxConfigs N hN ε l := by
  rw [mem_admissiblePeriodicConfigs_iff, mem_admissibleBoxConfigs_iff]
  exact ⟨And.right, fun h ↦ ⟨isPeriodic_periodicExtend N hN l ω₀, h⟩⟩

/-- Under `IsPeriodic N l ω`, `boxRestrict N ω` belongs to `admissibleBoxConfigs N hN ε l` if and
only if `ω` belongs to `admissiblePeriodicConfigs N ε l`. -/
theorem boxRestrict_mem_admissibleBoxConfigs_iff {N : ℕ} (hN : 1 ≤ N) {ε l : ℝ} {ω : Config}
    (hω : IsPeriodic N l ω) :
    boxRestrict N ω ∈ admissibleBoxConfigs N hN ε l ↔ ω ∈ admissiblePeriodicConfigs N ε l := by
  rw [mem_admissibleBoxConfigs_iff, periodicExtend_boxRestrict hN hω,
    mem_admissiblePeriodicConfigs_iff]
  exact ⟨fun h ↦ ⟨hω, h⟩, And.right⟩

/-! ### 2. `SO(2)` rotational invariance of `Ω_∞` and admissibility of `ω_l` -/

private lemma plane_linearMap_eq_of_eq_on_pair {z : Plane} (hz : z ∈ ({e1, tau} : Set Plane))
    {L₁ L₂ : Plane →ₗ[ℝ] Plane} (h1 : L₁ z = L₂ z)
    (h2 : L₁ (planeMul tau z) = L₂ (planeMul tau z)) :
    L₁ = L₂ := by
  have hbasis : L₁ e1 = L₂ e1 ∧ L₁ tau = L₂ tau := by
    rcases hz with rfl | rfl
    · exact ⟨h1, by simpa only [planeMul_e1] using h2⟩
    · rw [planeMul_tau_tau, map_sub, map_sub, h1, sub_right_inj] at h2
      exact ⟨h2, h1⟩
  ext v i
  have hv : v = (latticeCoordEquiv v).1 • e1 + (latticeCoordEquiv v).2 • tau := by
    simpa only [latticeCoordEquiv_symm_apply] using (latticeCoordEquiv.symm_apply_apply v).symm
  rw [hv, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hbasis.1, hbasis.2]

private lemma norm_toEuclideanLin_of_mem_orthogonalGroup {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin Q v‖ = ‖v‖ := by
  have hQTQ : Qᵀ * Q = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff' (A := Q)).mp hQ
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply]
  change (Q *ᵥ v.ofLp) ⬝ᵥ (Q *ᵥ v.ofLp) = v.ofLp ⬝ᵥ v.ofLp
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hQTQ, Matrix.vecMul_one]

/-- `affineExt` commutes with post-composition by any linear map `L : Plane →ₗ[ℝ] Plane`. -/
theorem affineExt_comp_linearMap (L : Plane →ₗ[ℝ] Plane) (ω : Config) (p : Plane) :
    affineExt (fun x ↦ L (ω x)) p = L (affineExt ω p) := by
  rw [affineExt_def, affineExt_def]; dsimp only
  split_ifs <;> simp [map_add, map_smul]

/-- Post-composing `ω` with `Matrix.toEuclideanLin M` left-multiplies `triJacobian ω x z` by `M`
for `z ∈ {e1, tau}`. -/
theorem triJacobian_comp_matrix (M : Matrix (Fin 2) (Fin 2) ℝ) (ω : Config)
    (x : triangularLattice) {z : Plane} (hz : z ∈ ({e1, tau} : Set Plane)) :
    triJacobian (fun y ↦ Matrix.toEuclideanLin M (ω y)) x z = M * triJacobian ω x z := by
  apply Matrix.toEuclideanLin.injective
  refine plane_linearMap_eq_of_eq_on_pair hz ?_ ?_
  · rw [toEuclideanLin_triJacobian_self _ x hz, Matrix.toLpLin_mul, LinearMap.comp_apply,
      toEuclideanLin_triJacobian_self ω x hz, map_sub]
  · rw [toEuclideanLin_triJacobian_tau_mul _ x hz, Matrix.toLpLin_mul, LinearMap.comp_apply,
      toEuclideanLin_triJacobian_tau_mul ω x hz, map_sub]

/-- `SO(2)` rotational invariance of `admissibleConfigs ε`: for any `R ∈ SO(2)` and
`ω ∈ admissibleConfigs ε`, the rotated configuration `x ↦ R (ω x)` belongs to
`admissibleConfigs ε`. -/
theorem rotate_mem_admissibleConfigs {ε : ℝ} {R : Matrix (Fin 2) (Fin 2) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) {ω : Config}
    (hω : ω ∈ admissibleConfigs ε) :
    (fun x ↦ Matrix.toEuclideanLin R (ω x)) ∈ admissibleConfigs ε := by
  rcases Matrix.mem_specialOrthogonalGroup_iff.mp hR with ⟨hR_orth, hR_det⟩
  rw [mem_admissibleConfigs_iff] at hω
  rw [mem_admissibleConfigs_iff, isAdmissible_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [hasBondLengthBounds_iff]; intro x y hxy
    rw [← map_sub, norm_toEuclideanLin_of_mem_orthogonalGroup hR_orth]
    exact hω.hasBondLengthBounds x y hxy
  · rw [hasInjectiveExtension_iff]; intro p q hpq
    rw [affineExt_comp_linearMap, affineExt_comp_linearMap] at hpq
    have hinjR : Function.Injective (Matrix.toEuclideanLin R) := fun u v huv ↦ by
      have h0 : ‖u - v‖ = 0 := by
        rw [← norm_toEuclideanLin_of_mem_orthogonalGroup hR_orth (u - v), map_sub, huv, sub_self,
          norm_zero]
      exact sub_eq_zero.mp (norm_eq_zero.mp h0)
    exact hω.hasInjectiveExtension (hinjR hpq)
  · rw [isOrientationPreserving_iff]; intro x z hz
    rw [triJacobian_comp_matrix R ω x hz, Matrix.det_mul, hR_det, one_mul]
    exact hω.isOrientationPreserving x z hz

/-- For `1 < l` and `l < 1 + ε`, the scaled standard lattice `scaledStandardConfig l` belongs to
`admissibleConfigs ε`. -/
theorem scaledStandardConfig_mem_admissibleConfigs {ε l : ℝ} (hl1 : 1 < l) (hl2 : l < 1 + ε) :
    scaledStandardConfig l ∈ admissibleConfigs ε := by
  have hl0 : 0 < l := by linarith
  rw [mem_admissibleConfigs_iff, isAdmissible_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [hasBondLengthBounds_iff]; intro x y hxy
    rw [scaledStandardConfig_apply, scaledStandardConfig_apply, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hl0.le, (isBond_iff x y).mp hxy, mul_one]
    exact ⟨hl1, hl2⟩
  · rw [hasInjectiveExtension_iff]; intro p q hpq
    rw [affineExt_scaledStandardConfig, affineExt_scaledStandardConfig] at hpq
    exact smul_right_injective Plane hl0.ne' hpq
  · rw [isOrientationPreserving_iff]; intro x z hz
    rw [triJacobian_scaledStandardConfig l x hz, Matrix.det_smul, Fintype.card_fin,
      Matrix.det_one, mul_one]
    exact sq_pos_of_pos hl0

/-- For `1 < l` and `l < 1 + ε`, `scaledStandardConfig l` belongs to
`admissiblePeriodicConfigs N ε l`. -/
theorem scaledStandardConfig_mem_admissiblePeriodicConfigs (N : ℕ) {ε l : ℝ} (hl1 : 1 < l)
    (hl2 : l < 1 + ε) :
    scaledStandardConfig l ∈ admissiblePeriodicConfigs N ε l :=
  ⟨isPeriodic_scaledStandardConfig N l, scaledStandardConfig_mem_admissibleConfigs hl1 hl2⟩

/-- For `1 ≤ N`, `1 < l`, and `l < 1 + ε`, `boxRestrict N (scaledStandardConfig l)` belongs to
`admissibleBoxConfigs N hN ε l`. -/
theorem boxRestrict_scaledStandardConfig_mem_admissibleBoxConfigs {N : ℕ} (hN : 1 ≤ N) {ε l : ℝ}
    (hl1 : 1 < l) (hl2 : l < 1 + ε) :
    boxRestrict N (scaledStandardConfig l) ∈ admissibleBoxConfigs N hN ε l :=
  (boxRestrict_mem_admissibleBoxConfigs_iff hN (isPeriodic_scaledStandardConfig N l)).mpr
    (scaledStandardConfig_mem_admissiblePeriodicConfigs N hl1 hl2)

/-- Nonemptiness of `admissibleBoxConfigs N hN ε l` whenever `1 ≤ N`, `1 < l`, and `l < 1 + ε`. -/
theorem admissibleBoxConfigs_nonempty {N : ℕ} (hN : 1 ≤ N) {ε l : ℝ} (hl1 : 1 < l)
    (hl2 : l < 1 + ε) :
    (admissibleBoxConfigs N hN ε l).Nonempty :=
  ⟨boxRestrict N (scaledStandardConfig l),
    boxRestrict_scaledStandardConfig_mem_admissibleBoxConfigs hN hl1 hl2⟩

/-! ### 3. Fundamental parallelogram tiling and bijection equivalence for `(Ω2)` -/

/-- Half-open fundamental parallelogram `F_N = latticeCoordEquiv.symm '' ([0, N) × [0, N))`. -/
private noncomputable def halfOpenBox (N : ℕ) : Set Plane :=
  latticeCoordEquiv.symm '' (Ico (0 : ℝ) N ×ˢ Ico (0 : ℝ) N)

private lemma halfOpenBox_subset_closedBoxHull (N : ℕ) :
    halfOpenBox N ⊆ closedBoxHull N := by
  rw [halfOpenBox, closedBoxHull_eq_image_Icc]
  exact image_mono (prod_mono Ico_subset_Icc_self Ico_subset_Icc_self)

private lemma exists_sub_nsmul_mem_halfOpenBox {N : ℕ} (hN : 1 ≤ N) (p : Plane) :
    ∃ y : triangularLattice, p - (N : ℝ) • (y : Plane) ∈ halfOpenBox N := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hrem (w : ℝ) : 0 ≤ w - N * (⌊w / N⌋ : ℤ) ∧ w - N * (⌊w / N⌋ : ℤ) < N := by
    have h1 := mul_le_mul_of_nonneg_left (Int.floor_le (w / N)) hNR.le
    have h2 := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (w / N)) hNR
    rw [mul_div_cancel₀ _ hNR.ne'] at h1 h2; exact ⟨by linarith, by linarith⟩
  set uv := latticeCoordEquiv p
  refine ⟨latticeElem ⌊uv.1 / N⌋ ⌊uv.2 / N⌋, (uv.1 - N * ⌊uv.1 / N⌋, uv.2 - N * ⌊uv.2 / N⌋),
    ⟨hrem uv.1, hrem uv.2⟩, latticeCoordEquiv.injective ?_⟩
  rw [latticeCoordEquiv.apply_symm_apply, map_sub, map_smul, coe_latticeElem,
    latticeCoordEquiv_latticePt]
  ext <;> simp [uv]

private lemma pairwise_disjoint_translate_halfOpenBox (N : ℕ) :
    Pairwise fun y₁ y₂ : triangularLattice ↦
      Disjoint (((N : ℝ) • (y₁ : Plane) + ·) '' halfOpenBox N)
        (((N : ℝ) • (y₂ : Plane) + ·) '' halfOpenBox N) := by
  intro y₁ y₂ hne
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨_, ⟨⟨u₁, v₁⟩, ⟨⟨hu₁0, hu₁N⟩, ⟨hv₁0, hv₁N⟩⟩, rfl⟩, rfl⟩
    ⟨_, ⟨⟨u₂, v₂⟩, ⟨⟨hu₂0, hu₂N⟩, ⟨hv₂0, hv₂N⟩⟩, rfl⟩, heq⟩
  apply hne; apply latticeCoordInt.injective
  have hc := congrArg latticeCoordEquiv heq
  simp only [map_add, map_smul, latticeCoordEquiv_coe_lattice,
    latticeCoordEquiv.apply_symm_apply, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
    Prod.mk.injEq] at hc
  have coord_eq (a₁ a₂ : ℤ) (w₁ w₂ : ℝ) (hw₁0 : 0 ≤ w₁) (hw₁N : w₁ < N)
      (hw₂0 : 0 ≤ w₂) (hw₂N : w₂ < N) (h : (N : ℝ) * a₁ + w₁ = (N : ℝ) * a₂ + w₂) : a₁ = a₂ := by
    by_contra hab
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hle : (a₁ : ℝ) + 1 ≤ a₂ := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      have := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg N); linarith
    · have hle : (a₂ : ℝ) + 1 ≤ a₁ := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      have := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg N); linarith
  exact Prod.ext (coord_eq _ _ u₁ u₂ hu₁0 hu₁N hu₂0 hu₂N hc.1.symm)
    (coord_eq _ _ v₁ v₂ hv₁0 hv₁N hv₂0 hv₂N hc.2.symm)

private lemma iUnion_translate_halfOpenBox {N : ℕ} (hN : 1 ≤ N) :
    (⋃ y : triangularLattice, ((N : ℝ) • (y : Plane) + ·) '' halfOpenBox N) = Set.univ := by
  ext p; simp only [mem_iUnion, mem_image, mem_univ, iff_true]
  obtain ⟨y, hy⟩ := exists_sub_nsmul_mem_halfOpenBox hN p
  exact ⟨y, p - (N : ℝ) • (y : Plane), hy, add_sub_cancel _ _⟩

private lemma isCompact_closedBoxHull (N : ℕ) : IsCompact (closedBoxHull N) :=
  closedBoxHull_eq_image_Icc N ▸
    (isCompact_Icc.prod isCompact_Icc).image latticeCoordEquiv.symm.continuous

private lemma zero_mem_closedBoxHull (N : ℕ) : (0 : Plane) ∈ closedBoxHull N :=
  closedBoxHull_eq_image_Icc N ▸
    ⟨(0, 0), ⟨⟨le_rfl, Nat.cast_nonneg N⟩, ⟨le_rfl, Nat.cast_nonneg N⟩⟩, by simp⟩

private lemma exists_norm_affineExt_sub_smul_le {N : ℕ} (hN : 1 ≤ N) {l : ℝ} {ω : Config}
    (hω : IsPeriodic N l ω) :
    ∃ B ≥ 0, ∀ p : Plane, ‖affineExt ω p - l • p‖ ≤ B := by
  set g : Plane → ℝ := fun p ↦ ‖affineExt ω p - l • p‖
  have hcont_aff : Continuous (affineExt ω) := continuous_affineExt ω
  have hg_cont : Continuous g := by fun_prop
  obtain ⟨p₀, _, hp₀⟩ := (isCompact_closedBoxHull N).exists_isMaxOn
    ⟨0, zero_mem_closedBoxHull N⟩ hg_cont.continuousOn
  refine ⟨g p₀, norm_nonneg _, fun p ↦ ?_⟩
  obtain ⟨y, hy⟩ := exists_sub_nsmul_mem_halfOpenBox hN p
  have hq_mem : p + (N : ℝ) • ((-y : triangularLattice) : Plane) ∈ closedBoxHull N := by
    rw [AddSubgroup.coe_neg, smul_neg, ← sub_eq_add_neg]
    exact halfOpenBox_subset_closedBoxHull N hy
  have hper : g (p + (N : ℝ) • ((-y : triangularLattice) : Plane)) = g p :=
    congrArg norm (affineExt_periodic_sub_smul hω p (-y))
  exact hper.symm.trans_le (hp₀ hq_mem)

private lemma ne_zero_of_isPeriodic_of_injective {N : ℕ} (hN : 1 ≤ N) {l : ℝ} {ω : Config}
    (hω : IsPeriodic N l ω) (hinj : Function.Injective (affineExt ω)) : l ≠ 0 := by
  rintro rfl
  have hper := hω 0 (latticeElem 1 0)
  rw [zero_add, zero_mul, zero_smul, add_zero, ← affineExt_coe_lattice ω,
    ← affineExt_coe_lattice ω] at hper
  have hel : N • latticeElem 1 0 = latticeElem 0 0 :=
    Subtype.ext ((hinj hper).trans latticePt_zero.symm)
  have hc := congrArg (fun x ↦ (latticeCoordInt x).1) hel
  rw [latticeCoordInt_nsmul, latticeCoordInt_latticeElem, latticeCoordInt_latticeElem] at hc
  change (N : ℤ) * 1 = 0 at hc
  omega

/-- On `Ω^{per}_{N, l}` (`1 ≤ N`), `(Ω2)` (`HasInjectiveExtension ω`) holds if and only if
`affineExt ω : Plane → Plane` is bijective. -/
theorem hasInjectiveExtension_iff_bijective_of_isPeriodic {N : ℕ} (hN : 1 ≤ N) {l : ℝ}
    {ω : Config} (hω : IsPeriodic N l ω) :
    HasInjectiveExtension ω ↔ Function.Bijective (affineExt ω) := by
  rw [hasInjectiveExtension_iff]
  refine ⟨fun hinj ↦ ⟨hinj, ?_⟩, Function.Bijective.injective⟩
  have hl : l ≠ 0 := ne_zero_of_isPeriodic_of_injective hN hω hinj
  have hl_abs : 0 < |l| := abs_pos.mpr hl
  obtain ⟨B, _, hB⟩ := exists_norm_affineExt_sub_smul_le hN hω
  have hop : IsOpen (Set.range (affineExt ω)) :=
    (isOpenMap_of_continuous_injective (continuous_affineExt ω) hinj).isOpen_range
  have hcl : IsClosed (Set.range (affineExt ω)) := by
    refine IsSeqClosed.isClosed fun wSeq w hw_mem hw_lim ↦ ?_
    choose pSeq hpSeq using hw_mem
    have hfp : Tendsto (fun k ↦ affineExt ω (pSeq k)) atTop (nhds w) := by
      simpa only [hpSeq] using hw_lim
    obtain ⟨R, hR⟩ := (isBounded_range_of_tendsto _ hfp).subset_closedBall 0
    have hp_ball : ∀ k : ℕ, pSeq k ∈ closedBall (0 : Plane) ((max R 0 + B) / |l|) := fun k ↦ by
      rw [mem_closedBall_zero_iff, le_div_iff₀ hl_abs, mul_comm]
      have hfk : ‖affineExt ω (pSeq k)‖ ≤ max R 0 :=
        (mem_closedBall_zero_iff.mp (hR ⟨k, rfl⟩)).trans (le_max_left R 0)
      have htri : ‖l • pSeq k‖ ≤ ‖affineExt ω (pSeq k)‖ + ‖affineExt ω (pSeq k) - l • pSeq k‖ := by
        calc ‖l • pSeq k‖ = ‖affineExt ω (pSeq k) - (affineExt ω (pSeq k) - l • pSeq k)‖ := by
              congr 1; abel
          _ ≤ ‖affineExt ω (pSeq k)‖ + ‖affineExt ω (pSeq k) - l • pSeq k‖ := norm_sub_le _ _
      rw [norm_smul, Real.norm_eq_abs] at htri
      linarith [hB (pSeq k)]
    obtain ⟨p₀, _, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : Plane) ((max R 0 + B) / |l|)).tendsto_subseq hp_ball
    exact ⟨p₀, tendsto_nhds_unique
      (((continuous_affineExt ω).tendsto p₀).comp hφ_lim) (hfp.comp hφ_mono.tendsto_atTop)⟩
  rw [← Set.range_eq_univ]
  exact IsClopen.eq_univ ⟨hcl, hop⟩ ⟨affineExt ω 0, 0, rfl⟩

/-- Global homeomorphism `Plane ≃ₜ Plane` induced by `affineExt ω` for a periodic configuration
`ω` (`IsPeriodic N l ω`, `1 ≤ N`) satisfying `HasInjectiveExtension ω`. -/
noncomputable def affineExtHomeomorph {N : ℕ} (hN : 1 ≤ N) {l : ℝ} {ω : Config}
    (hω : IsPeriodic N l ω) (hinj : HasInjectiveExtension ω) : Plane ≃ₜ Plane :=
  let e := Equiv.ofBijective (affineExt ω)
    ((hasInjectiveExtension_iff_bijective_of_isPeriodic hN hω).mp hinj)
  { toEquiv := e
    continuous_toFun := continuous_affineExt ω
    continuous_invFun := by
      change Continuous e.symm
      rw [continuous_def]; intro U hU; rw [← e.image_eq_preimage_symm]
      exact isOpenMap_of_continuous_injective (continuous_affineExt ω) hinj U hU }

@[simp, grind =] theorem affineExtHomeomorph_apply {N : ℕ} (hN : 1 ≤ N) {l : ℝ} {ω : Config}
    (hω : IsPeriodic N l ω) (hinj : HasInjectiveExtension ω) (p : Plane) :
    affineExtHomeomorph hN hω hinj p = affineExt ω p := rfl
@[simp, grind =] theorem affineExt_affineExtHomeomorph_symm {N : ℕ} (hN : 1 ≤ N) {l : ℝ}
    {ω : Config} (hω : IsPeriodic N l ω) (hinj : HasInjectiveExtension ω) (q : Plane) :
    affineExt ω ((affineExtHomeomorph hN hω hinj).symm q) = q :=
  (affineExtHomeomorph hN hω hinj).apply_symm_apply q
@[simp, grind =] theorem affineExtHomeomorph_symm_affineExt {N : ℕ} (hN : 1 ≤ N) {l : ℝ}
    {ω : Config} (hω : IsPeriodic N l ω) (hinj : HasInjectiveExtension ω) (p : Plane) :
    (affineExtHomeomorph hN hω hinj).symm (affineExt ω p) = p :=
  (affineExtHomeomorph hN hω hinj).symm_apply_apply p

/-! ### 4. Global antilipschitzness of `ω̂` and openness of `Ω_{N, l}` -/

private lemma isCompact_closedTriangle (x : triangularLattice) (z : Plane) :
    IsCompact (closedTriangle x z) := by
  have heq : closedTriangle x z =
      (fun st : ℝ × ℝ ↦ (x : Plane) + st.1 • z + st.2 • planeMul tau z) ''
        ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ {st | st.1 + st.2 ≤ 1}) := by
    ext p; simp only [mem_closedTriangle_iff, mem_image, Prod.exists, mem_inter_iff, mem_prod,
      mem_Icc, mem_ofPred]
    exact ⟨fun ⟨s, t, hs, ht, hst, hp⟩ ↦
        ⟨s, t, ⟨⟨⟨hs, by linarith⟩, ⟨ht, by linarith⟩⟩, hst⟩, hp.symm⟩,
      fun ⟨s, t, ⟨⟨⟨hs, _⟩, ⟨ht, _⟩⟩, hst⟩, hp⟩ ↦ ⟨s, t, hs, ht, hst, hp.symm⟩⟩
  rw [heq]
  exact ((isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le (continuous_fst.add continuous_snd) continuous_const)).image (by fun_prop)

private lemma exists_mem_grid_closedTriangle {M : ℕ} {q : Plane}
    (hu : |(latticeCoordEquiv q).1| ≤ M) (hv : |(latticeCoordEquiv q).2| ≤ M) :
    ∃ i ∈ Finset.Icc (-(M : ℤ)) ((M : ℤ) + 1), ∃ j ∈ Finset.Icc (-(M : ℤ)) ((M : ℤ) + 1),
      ∃ z ∈ ({e1, tau} : Set Plane), q ∈ closedTriangle (latticeElem i j) z := by
  set u := (latticeCoordEquiv q).1; set v := (latticeCoordEquiv q).2
  set i := ⌊u⌋; set j := ⌊v⌋
  have hi_l : -(M : ℤ) ≤ i := Int.le_floor.mpr (by exact_mod_cast (abs_le.mp hu).1)
  have hi_u : i ≤ M := by exact_mod_cast (Int.floor_le u).trans (abs_le.mp hu).2
  have hj_l : -(M : ℤ) ≤ j := Int.le_floor.mpr (by exact_mod_cast (abs_le.mp hv).1)
  have hj_u : j ≤ M := by
    have : (j : ℝ) ≤ M := (Int.floor_le v).trans (abs_le.mp hv).2
    exact_mod_cast this
  have hu1 : (i : ℝ) ≤ u := Int.floor_le u
  have hu2 : u ≤ i + 1 := (Int.lt_floor_add_one u).le
  have hv1 : (j : ℝ) ≤ v := Int.floor_le v
  have hv2 : v ≤ j + 1 := (Int.lt_floor_add_one v).le
  have hq_eq : q = u • e1 + v • tau := by
    simpa only [latticeCoordEquiv_symm_apply] using (latticeCoordEquiv.symm_apply_apply q).symm
  rcases le_or_gt ((u - i) + (v - j)) 1 with hle | hgt
  · refine ⟨i, Finset.mem_Icc.mpr ⟨hi_l, by omega⟩, j, Finset.mem_Icc.mpr ⟨hj_l, by omega⟩,
      e1, by simp, ?_⟩
    rw [mem_closedTriangle_iff, planeMul_e1, coe_latticeElem, latticePt_def]
    refine ⟨u - i, v - j, by linarith, by linarith, hle, ?_⟩
    rw [hq_eq]; module
  · refine ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, j, Finset.mem_Icc.mpr ⟨hj_l, by omega⟩,
      tau, by simp, ?_⟩
    rw [mem_closedTriangle_iff, planeMul_tau_tau, coe_latticeElem, latticePt_def]
    refine ⟨(u - i) + (v - j) - 1, 1 - (u - i), by linarith, by linarith, by linarith, ?_⟩
    rw [hq_eq]; push_cast; module

private lemma norm_sub_le_of_finite_closed_cover_Icc {ι : Type*} {h : ℝ → Plane} {M : ℝ} :
    ∀ (F : Finset ι) (C : ι → Set ℝ),
      (∀ α ∈ F, IsClosed (C α)) →
      (∀ α ∈ F, ∀ s ∈ C α, ∀ t ∈ C α, ‖h t - h s‖ ≤ M * |t - s|) →
      ∀ {a b : ℝ}, a ≤ b → Icc a b ⊆ (⋃ α ∈ F, C α) → ‖h b - h a‖ ≤ M * (b - a) := by
  classical
  intro F
  induction hn : F.card using Nat.strong_induction_on generalizing F with
  | _ k ih =>
    intro C hcl hlip a b hab hcov
    have ha_mem := hcov ⟨le_rfl, hab⟩
    rw [mem_iUnion₂] at ha_mem
    rcases ha_mem with ⟨α₀, hα₀, ha_C⟩
    set S := C α₀ ∩ Icc a b
    have hS_comp : IsCompact S := isCompact_Icc.inter_left (hcl α₀ hα₀)
    set m := sSup S
    have hm_S : m ∈ S := hS_comp.sSup_mem ⟨a, ha_C, le_rfl, hab⟩
    have ham : a ≤ m := hm_S.2.1
    have h_am : ‖h m - h a‖ ≤ M * (m - a) := by
      simpa only [abs_of_nonneg (sub_nonneg.mpr ham)] using hlip α₀ hα₀ a ha_C m hm_S.1
    rcases eq_or_lt_of_le hm_S.2.2 with heq | hlt
    · rwa [← heq]
    · have hcl_rem : IsClosed (⋃ α ∈ F.erase α₀, C α) :=
        isClosed_biUnion_finset fun α hα ↦ hcl α (Finset.mem_of_mem_erase hα)
      have hcov_rem : Icc m b ⊆ ⋃ α ∈ F.erase α₀, C α := by
        rw [← closure_Ioo hlt.ne, hcl_rem.closure_subset_iff]
        intro t ⟨hmt, htb⟩
        have ht_mem := hcov ⟨ham.trans hmt.le, htb.le⟩
        rw [mem_iUnion₂] at ht_mem ⊢
        rcases ht_mem with ⟨α, hα, htC⟩
        have hne_α : α ≠ α₀ := fun heq ↦ by
          subst heq
          linarith [le_csSup hS_comp.bddAbove ⟨htC, ham.trans hmt.le, htb.le⟩]
        exact ⟨α, Finset.mem_erase.mpr ⟨hne_α, hα⟩, htC⟩
      have hcard : (F.erase α₀).card < k := hn ▸ Finset.card_erase_lt_of_mem hα₀
      have h_mb : ‖h b - h m‖ ≤ M * (b - m) :=
        ih _ hcard (F.erase α₀) rfl C
          (fun α hα ↦ hcl α (Finset.mem_of_mem_erase hα))
          (fun α hα ↦ hlip α (Finset.mem_of_mem_erase hα)) hlt.le hcov_rem
      calc ‖h b - h a‖ = ‖(h b - h m) + (h m - h a)‖ := by congr 1; abel
        _ ≤ ‖h b - h m‖ + ‖h m - h a‖ := norm_add_le _ _
        _ ≤ M * (b - m) + M * (m - a) := add_le_add h_mb h_am
        _ = M * (b - a) := by ring

private noncomputable def matInvConst (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (‖(Matrix.toEuclideanLin A⁻¹).toContinuousLinearMap‖ + 1)⁻¹

private lemma matInvConst_pos (A : Matrix (Fin 2) (Fin 2) ℝ) : 0 < matInvConst A :=
  inv_pos.mpr (by positivity)

private lemma matInvConst_mul_norm_sub_le (ω : Config) (x : triangularLattice) {z : Plane}
    (hz : z ∈ ({e1, tau} : Set Plane)) (hdet : 0 < (triJacobian ω x z).det)
    {p q : Plane} (hp : p ∈ closedTriangle x z) (hq : q ∈ closedTriangle x z) :
    matInvConst (triJacobian ω x z) * ‖p - q‖ ≤ ‖affineExt ω p - affineExt ω q‖ := by
  set M := triJacobian ω x z
  have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet.ne')
  set B := (Matrix.toEuclideanLin M⁻¹).toContinuousLinearMap
  have hdiff : affineExt ω p - affineExt ω q = Matrix.toEuclideanLin M (p - q) := by
    rw [affineExt_eq_affine_on_closedTriangle ω x hz hp,
      affineExt_eq_affine_on_closedTriangle ω x hz hq, add_sub_add_left_eq_sub, ← map_sub,
      sub_sub_sub_cancel_right]
  rw [hdiff, matInvConst, inv_mul_le_iff₀ (by positivity)]
  have hBL : B (Matrix.toEuclideanLin M (p - q)) = p - q := by
    change Matrix.toEuclideanLin M⁻¹ (Matrix.toEuclideanLin M (p - q)) = p - q
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul, hinv, Matrix.toLpLin_one, LinearMap.id_apply]
  calc ‖p - q‖ = ‖B (Matrix.toEuclideanLin M (p - q))‖ := by rw [hBL]
    _ ≤ ‖B‖ * ‖Matrix.toEuclideanLin M (p - q)‖ := B.le_opNorm _
    _ ≤ (‖B‖ + 1) * ‖Matrix.toEuclideanLin M (p - q)‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

private lemma triJacobian_add_nsmul {N : ℕ} {l : ℝ} {ω : Config} (hper : IsPeriodic N l ω)
    (x q : triangularLattice) {z : Plane} (hz : z ∈ ({e1, tau} : Set Plane)) :
    triJacobian ω (x + N • q) z = triJacobian ω x z := by
  apply Matrix.toEuclideanLin.injective
  refine plane_linearMap_eq_of_eq_on_pair hz ?_ ?_
  · rw [toEuclideanLin_triJacobian_self ω _ hz, toEuclideanLin_triJacobian_self ω x hz,
      show (x + N • q) + ⟨z, mem_triangularLattice_of_mem_pair hz⟩ =
        (x + ⟨z, mem_triangularLattice_of_mem_pair hz⟩) + N • q by abel,
      hper.sub_add_nsmul_eq]
  · rw [toEuclideanLin_triJacobian_tau_mul ω _ hz, toEuclideanLin_triJacobian_tau_mul ω x hz,
      show (x + N • q) + ⟨planeMul tau z, _⟩ = (x + ⟨planeMul tau z, _⟩) + N • q by abel,
      hper.sub_add_nsmul_eq]

private lemma exists_triJacobian_eq_box {N : ℕ} (hN : 1 ≤ N) {l : ℝ} {ω : Config}
    (hper : IsPeriodic N l ω) (x : triangularLattice) {z : Plane}
    (hz : z ∈ ({e1, tau} : Set Plane)) :
    ∃ a ∈ Finset.range N, ∃ b ∈ Finset.range N,
      triJacobian ω x z = triJacobian ω (latticeElem a b) e1 ∨
        triJacobian ω x z = triJacobian ω (latticeElem (a + 1) b) tau := by
  have he1 : e1 ∈ ({e1, tau} : Set Plane) := by simp
  have htau : tau ∈ ({e1, tau} : Set Plane) := by simp
  obtain ⟨T₀, ⟨hT₀_box, _, x₁, x₂, z', hz', h1, h2, q, hq⟩, _⟩ :=
    existsUnique_boxTriangles_equiv hN ⟨openTriangle x z, x, z, hz, rfl⟩
  obtain ⟨hx₁, hz'⟩ := (openTriangle_inj hz hz').mp h1
  subst hx₁ hz'
  have hper_eq := hq ▸ triJacobian_add_nsmul hper x₂ q hz
  rcases (mem_boxTriangles_iff N T₀).mp hT₀_box with ⟨a, b, ha, hb, hT₀_eq | hT₀_eq⟩
  · obtain ⟨hx₂, hze⟩ := (openTriangle_inj hz he1).mp (h2.symm.trans hT₀_eq)
    rw [hx₂] at hper_eq; rw [hze] at hper_eq ⊢
    exact ⟨a, Finset.mem_range.mpr ha, b, Finset.mem_range.mpr hb, Or.inl hper_eq⟩
  · obtain ⟨hx₂, hzt⟩ := (openTriangle_inj hz htau).mp (h2.symm.trans hT₀_eq)
    rw [hx₂] at hper_eq; rw [hzt] at hper_eq ⊢
    exact ⟨a, Finset.mem_range.mpr ha, b, Finset.mem_range.mpr hb, Or.inr hper_eq⟩

/-- Global antilipschitzness of `affineExt ω` for any `ω` satisfying `IsPeriodic N l ω` (`1 ≤ N`),
`HasInjectiveExtension ω`, and `IsOrientationPreserving ω`: there exists `c₀ > 0` such that
`c₀ * ‖p - q‖ ≤ ‖affineExt ω p - affineExt ω q‖` for all `p, q : Plane`. -/
theorem exists_pos_mul_norm_sub_le_affineExt {N : ℕ} (hN : 1 ≤ N) {l : ℝ} {ω : Config}
    (hper : IsPeriodic N l ω) (hinj : HasInjectiveExtension ω) (hor : IsOrientationPreserving ω) :
    ∃ c₀ > 0, ∀ p q : Plane, c₀ * ‖p - q‖ ≤ ‖affineExt ω p - affineExt ω q‖ := by
  classical
  set cells := Finset.range N ×ˢ Finset.range N
  have hcells_ne : cells.Nonempty :=
    ⟨(0, 0), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hN, Finset.mem_range.mpr hN⟩⟩
  set fCell : ℕ × ℕ → ℝ := fun ab ↦
    min (matInvConst (triJacobian ω (latticeElem ab.1 ab.2) e1))
      (matInvConst (triJacobian ω (latticeElem (ab.1 + 1) ab.2) tau))
  set c₀ := cells.inf' hcells_ne fCell
  have hc₀_pos : 0 < c₀ :=
    (Finset.lt_inf'_iff _).mpr fun ab _ ↦ lt_min (matInvConst_pos _) (matInvConst_pos _)
  have htri_bound (x : triangularLattice) {z : Plane} (hz : z ∈ ({e1, tau} : Set Plane))
      {u v : Plane} (hu : u ∈ closedTriangle x z) (hv : v ∈ closedTriangle x z) :
      c₀ * ‖u - v‖ ≤ ‖affineExt ω u - affineExt ω v‖ := by
    obtain ⟨a, ha, b, hb, hM | hM⟩ := exists_triJacobian_eq_box hN hper x hz
    · have hab_mem : (a, b) ∈ cells := Finset.mem_product.mpr ⟨ha, hb⟩
      have hle : c₀ ≤ matInvConst (triJacobian ω x z) := by
        rw [hM]; exact (Finset.inf'_le fCell hab_mem).trans (min_le_left _ _)
      exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans
        (matInvConst_mul_norm_sub_le ω x hz (hor x z hz) hu hv)
    · have hab_mem : (a, b) ∈ cells := Finset.mem_product.mpr ⟨ha, hb⟩
      have hle : c₀ ≤ matInvConst (triJacobian ω x z) := by
        rw [hM]; exact (Finset.inf'_le fCell hab_mem).trans (min_le_right _ _)
      exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans
        (matInvConst_mul_norm_sub_le ω x hz (hor x z hz) hu hv)
  set e := affineExtHomeomorph hN hper hinj
  refine ⟨c₀, hc₀_pos, fun p q ↦ ?_⟩
  set w₀ := affineExt ω p; set w₁ := affineExt ω q
  set γ : ℝ → Plane := fun t ↦ w₀ + t • (w₁ - w₀)
  set h : ℝ → Plane := fun t ↦ e.symm (γ t)
  have hh_cont : Continuous h := e.symm.continuous.comp (by fun_prop)
  have hh0 : h 0 = p := by simp [h, γ, w₀, e]
  have hh1 : h 1 = q := by simp [h, γ, w₁, e]
  obtain ⟨R, hR⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image
    (latticeCoordEquiv.continuous.comp hh_cont)).isBounded.subset_closedBall 0
  set M_nat : ℕ := ⌈max R 0⌉₊
  set I_grid := Finset.Icc (-(M_nat : ℤ)) ((M_nat : ℤ) + 1)
  set Z_fin : Finset Plane := {e1, tau}
  set idx := (I_grid ×ˢ I_grid) ×ˢ Z_fin
  set C : (ℤ × ℤ) × Plane → Set ℝ := fun α ↦ h ⁻¹' closedTriangle (latticeElem α.1.1 α.1.2) α.2
  have hcl : ∀ α ∈ idx, IsClosed (C α) := fun α _ ↦
    (isCompact_closedTriangle _ _).isClosed.preimage hh_cont
  have hlip : ∀ α ∈ idx, ∀ s ∈ C α, ∀ t ∈ C α, ‖h t - h s‖ ≤ (‖w₁ - w₀‖ / c₀) * |t - s| := by
    intro α hα s hs t ht
    have hz : α.2 ∈ ({e1, tau} : Set Plane) := by
      simpa [Z_fin] using (Finset.mem_product.mp hα).2
    have hb := htri_bound (latticeElem α.1.1 α.1.2) hz ht hs
    have hft : affineExt ω (h t) = γ t := affineExt_affineExtHomeomorph_symm hN hper hinj (γ t)
    have hfs : affineExt ω (h s) = γ s := affineExt_affineExtHomeomorph_symm hN hper hinj (γ s)
    rw [hft, hfs, show γ t - γ s = (t - s) • (w₁ - w₀) by simp only [γ]; module,
      norm_smul, Real.norm_eq_abs] at hb
    rw [div_mul_eq_mul_div, le_div_iff₀ hc₀_pos]; linarith
  have hcov : Icc (0 : ℝ) 1 ⊆ ⋃ α ∈ idx, C α := by
    intro t ht
    have hnorm : ‖latticeCoordEquiv (h t)‖ ≤ M_nat :=
      ((mem_closedBall_zero_iff.mp (hR ⟨t, ht, rfl⟩)).trans (le_max_left R 0)).trans (Nat.le_ceil _)
    have hu : |(latticeCoordEquiv (h t)).1| ≤ M_nat := by
      rw [Prod.norm_def, Real.norm_eq_abs] at hnorm; exact (le_max_left _ _).trans hnorm
    have hv : |(latticeCoordEquiv (h t)).2| ≤ M_nat := by
      rw [Prod.norm_def, Real.norm_eq_abs] at hnorm; exact (le_max_right _ _).trans hnorm
    obtain ⟨i, hi, j, hj, z, hz, hmem⟩ := exists_mem_grid_closedTriangle hu hv
    rw [mem_iUnion₂]
    exact ⟨((i, j), z), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩,
      by simpa [Z_fin] using hz⟩, hmem⟩
  have hmain := norm_sub_le_of_finite_closed_cover_Icc idx C hcl hlip zero_le_one hcov
  rw [hh1, hh0, sub_zero, mul_one, norm_sub_rev q p, norm_sub_rev w₁ w₀] at hmain
  exact (le_div_iff₀' hc₀_pos).mp hmain

private lemma hasBondLengthBounds_iff_box {N : ℕ} (hN : 1 ≤ N) {ε l : ℝ} {ω : Config}
    (hper : IsPeriodic N l ω) :
    HasBondLengthBounds ε ω ↔
      ∀ r ∈ boxLattice N, ∀ d ∈ unitBondDirs,
        1 < ‖ω r - ω (r + d)‖ ∧ ‖ω r - ω (r + d)‖ < 1 + ε := by
  rw [hasBondLengthBounds_iff]
  refine ⟨fun h r _ d hd ↦ h r (r + d) ?_, fun h x y hxy ↦ ?_⟩
  · rw [isBond_iff, AddSubgroup.coe_add, sub_add_cancel_left, norm_neg]
    exact (mem_unitBondDirs_iff d).mp hd
  · set r := (modBoxLattice N hN x).1
    set q := divBoxLattice N x
    have hx : x = r + N • q := eq_modBoxLattice_add_nsmul_divBoxLattice N hN x
    set d := y - x
    have hd : d ∈ unitBondDirs := by
      rw [mem_unitBondDirs_iff, AddSubgroup.coe_sub, norm_sub_rev]
      exact (isBond_iff x y).mp hxy
    have hy : y = (r + d) + N • q := by
      calc y = x + d := (add_sub_cancel x y).symm
        _ = (r + N • q) + d := by rw [hx]
        _ = (r + d) + N • q := by abel
    rw [hx, hy, hper.sub_add_nsmul_eq r (r + d) q]
    exact h r (modBoxLattice N hN x).2 d hd

private lemma isOrientationPreserving_iff_box {N : ℕ} (hN : 1 ≤ N) {l : ℝ} {ω : Config}
    (hper : IsPeriodic N l ω) :
    IsOrientationPreserving ω ↔
      ∀ a ∈ Finset.range N, ∀ b ∈ Finset.range N,
        0 < (triJacobian ω (latticeElem a b) e1).det ∧
          0 < (triJacobian ω (latticeElem (a + 1) b) tau).det := by
  rw [isOrientationPreserving_iff]
  refine ⟨fun hor a _ b _ ↦ ⟨hor _ e1 (by simp), hor _ tau (by simp)⟩, fun hbox x z hz ↦ ?_⟩
  obtain ⟨a, ha, b, hb, hM | hM⟩ := exists_triJacobian_eq_box hN hper x hz
  · rw [hM]; exact (hbox a ha b hb).1
  · rw [hM]; exact (hbox a ha b hb).2

/-- Openness of `Ω_{N, l}` in `(ℝ²)^{I_N}`: for `1 ≤ N` and any `ε, l : ℝ`,
`admissibleBoxConfigs N hN ε l` is an open subset of `BoxConfig N`. -/
theorem isOpen_admissibleBoxConfigs {N : ℕ} (hN : 1 ≤ N) (ε l : ℝ) :
    IsOpen (admissibleBoxConfigs N hN ε l) := by
  have hcont_ext (x : triangularLattice) :
      Continuous fun ω₀ : BoxConfig N ↦ periodicExtend N hN l ω₀ x := by
    simp only [periodicExtend_def]
    exact (continuous_apply (modBoxLattice N hN x)).add continuous_const
  have hcont_det (x : triangularLattice) {z : Plane} (hz : z ∈ ({e1, tau} : Set Plane)) :
      Continuous fun ω₀ : BoxConfig N ↦ (triJacobian (periodicExtend N hN l ω₀) x z).det := by
    have h3 : (√3 / 2 : ℝ) ≠ 0 := by positivity
    have heq : (fun ω₀ : BoxConfig N ↦ (triJacobian (periodicExtend N hN l ω₀) x z).det) =
        fun ω₀ ↦
          let ω := periodicExtend N hN l ω₀
          let u₁ := ω (x + ⟨z, mem_triangularLattice_of_mem_pair hz⟩) - ω x
          let u₂ := ω (x + ⟨planeMul tau z,
            planeMul_mem_triangularLattice_of_mem tau_mem_triangularLattice
              (mem_triangularLattice_of_mem_pair hz)⟩) - ω x
          (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) / (√3 / 2) := by
      ext ω₀
      exact eq_div_of_mul_eq h3
        (det_triJacobian_mul_sqrt3_div_two (periodicExtend N hN l ω₀) x hz)
    rw [heq]
    have hc0 (y : triangularLattice) (i : Fin 2) :
        Continuous fun ω₀ : BoxConfig N ↦ periodicExtend N hN l ω₀ y i :=
      (PiLp.continuous_apply 2 _ i).comp (hcont_ext y)
    dsimp only; fun_prop
  set S₁ : Set (BoxConfig N) := {ω₀ | HasBondLengthBounds ε (periodicExtend N hN l ω₀)}
  have hS₁_open : IsOpen S₁ := by
    have heq : S₁ = ⋂ r ∈ boxLattice N, ⋂ d ∈ unitBondDirs,
        {ω₀ : BoxConfig N | 1 < ‖periodicExtend N hN l ω₀ r - periodicExtend N hN l ω₀ (r + d)‖ ∧
          ‖periodicExtend N hN l ω₀ r - periodicExtend N hN l ω₀ (r + d)‖ < 1 + ε} := by
      ext ω₀; simp only [S₁, mem_ofPred, mem_iInter]
      exact hasBondLengthBounds_iff_box hN (isPeriodic_periodicExtend N hN l ω₀)
    rw [heq]
    refine isOpen_biInter_finset fun r _ ↦ isOpen_biInter_finset fun d _ ↦ ?_
    have hc : Continuous fun ω₀ : BoxConfig N ↦
        ‖periodicExtend N hN l ω₀ r - periodicExtend N hN l ω₀ (r + d)‖ :=
      ((hcont_ext r).sub (hcont_ext (r + d))).norm
    exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  set S₃ : Set (BoxConfig N) := {ω₀ | IsOrientationPreserving (periodicExtend N hN l ω₀)}
  have hS₃_open : IsOpen S₃ := by
    have heq : S₃ = ⋂ a ∈ Finset.range N, ⋂ b ∈ Finset.range N,
        {ω₀ : BoxConfig N |
          0 < (triJacobian (periodicExtend N hN l ω₀) (latticeElem a b) e1).det ∧
            0 < (triJacobian (periodicExtend N hN l ω₀) (latticeElem (a + 1) b) tau).det} := by
      ext ω₀; simp only [S₃, mem_ofPred, mem_iInter]
      exact isOrientationPreserving_iff_box hN (isPeriodic_periodicExtend N hN l ω₀)
    rw [heq]
    refine isOpen_biInter_finset fun a _ ↦ isOpen_biInter_finset fun b _ ↦ ?_
    exact (isOpen_lt continuous_const (hcont_det _ (by simp))).inter
      (isOpen_lt continuous_const (hcont_det _ (by simp)))
  rw [isOpen_iff_mem_nhds]
  intro ω₀ hω₀
  rw [mem_admissibleBoxConfigs_iff, isAdmissible_iff] at hω₀
  rcases hω₀ with ⟨hbnd, hinj, hor⟩
  set ω := periodicExtend N hN l ω₀
  have hper : IsPeriodic N l ω := isPeriodic_periodicExtend N hN l ω₀
  obtain ⟨c₀, hc₀_pos, hanti⟩ := exists_pos_mul_norm_sub_le_affineExt hN hper hinj hor
  obtain ⟨C_lip, hC_lip, hlip0⟩ := exists_lip_bound_periodic_zero hN
  set U₂ : Set (BoxConfig N) :=
    {ω₀' | ∑ r : boxLattice N, ‖ω₀' r - ω₀ r‖ < c₀ / (2 * C_lip)}
  have hU₂_open : IsOpen U₂ := isOpen_lt (by fun_prop) continuous_const
  have hω₀_U₂ : ω₀ ∈ U₂ := by
    simp only [U₂, mem_ofPred, sub_self, norm_zero, Finset.sum_const_zero]
    exact div_pos hc₀_pos (by positivity)
  refine Filter.mem_of_superset ((hS₁_open.inter (hS₃_open.inter hU₂_open)).mem_nhds
    ⟨hbnd, hor, hω₀_U₂⟩) ?_
  rintro ω₀' ⟨hbnd', hor', hω₀'_U₂⟩
  rw [mem_admissibleBoxConfigs_iff, isAdmissible_iff]
  refine ⟨hbnd', ?_, hor'⟩
  rw [hasInjectiveExtension_iff]
  intro p q hpq
  by_contra hne
  set δ : Config := periodicExtend N hN l ω₀' - ω
  have hδ_per : IsPeriodic N 0 δ := fun x y ↦ by
    simp only [δ, Pi.sub_apply, isPeriodic_periodicExtend N hN l ω₀' x y, hper x y, zero_mul,
      zero_smul, add_zero]; abel
  have hsum_eq : ∑ x ∈ boxLattice N, ‖δ x‖ = ∑ r : boxLattice N, ‖ω₀' r - ω₀ r‖ := by
    rw [← Finset.sum_attach (boxLattice N) (fun x ↦ ‖δ x‖)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h1 : periodicExtend N hN l ω₀' r.1 = ω₀' r := by
      simpa only [boxRestrict_apply] using congrFun (boxRestrict_periodicExtend N hN l ω₀') r
    have h2 : ω r.1 = ω₀ r := by
      simpa only [boxRestrict_apply] using congrFun (boxRestrict_periodicExtend N hN l ω₀) r
    simp only [δ, Pi.sub_apply, h1, h2]
  have hlip_pq : ‖affineExt δ p - affineExt δ q‖ ≤ (c₀ / 2) * ‖p - q‖ := by
    have h1 := hlip0 δ hδ_per p q
    rw [hsum_eq] at h1
    have h2 : C_lip * (∑ r : boxLattice N, ‖ω₀' r - ω₀ r‖) ≤ c₀ / 2 := by
      have := (lt_div_iff₀ (by positivity : 0 < 2 * C_lip)).mp hω₀'_U₂; linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  have hsplit : (affineExt ω p - affineExt ω q) + (affineExt δ p - affineExt δ q) = 0 := by
    calc (affineExt ω p - affineExt ω q) + (affineExt δ p - affineExt δ q)
        = affineExt (ω + δ) p - affineExt (ω + δ) q := by rw [affineExt_add, affineExt_add]; abel
      _ = affineExt (periodicExtend N hN l ω₀') p - affineExt (periodicExtend N hN l ω₀') q := by
          rw [show ω + δ = periodicExtend N hN l ω₀' by ext x; simp [δ]]
      _ = 0 := sub_eq_zero.mpr hpq
  have heq_norm : ‖affineExt ω p - affineExt ω q‖ = ‖affineExt δ p - affineExt δ q‖ := by
    rw [eq_neg_of_add_eq_zero_left hsplit, norm_neg]
  have hpos_pq : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  nlinarith [hanti p q]

/-! ### 5. Topological area invariance -/

private lemma measurableSet_halfOpenBox (N : ℕ) : MeasurableSet (halfOpenBox N) :=
  latticeCoordEquiv.symm.toHomeomorph.measurableEmbedding.measurableSet_image.mpr
    (measurableSet_Ico.prod measurableSet_Ico)

private lemma volume_eq_of_lattice_tiling (c : ℝ) {A B : Set Plane}
    (hA_meas : MeasurableSet A) (hB_meas : MeasurableSet B)
    (hA_disj : Pairwise fun y₁ y₂ : triangularLattice ↦
      Disjoint ((c • (y₁ : Plane) + ·) '' A) ((c • (y₂ : Plane) + ·) '' A))
    (hA_cov : (⋃ y : triangularLattice, (c • (y : Plane) + ·) '' A) = Set.univ)
    (hB_disj : Pairwise fun y₁ y₂ : triangularLattice ↦
      Disjoint ((c • (y₁ : Plane) + ·) '' B) ((c • (y₂ : Plane) + ·) '' B))
    (hB_cov : (⋃ y : triangularLattice, (c • (y : Plane) + ·) '' B) = Set.univ) :
    volume A = volume B := by
  set T : triangularLattice → Set Plane → Set Plane := fun y S ↦ (c • (y : Plane) + ·) '' S
  have hT_meas (y : triangularLattice) {S : Set Plane} (hS : MeasurableSet S) :
      MeasurableSet (T y S) :=
    (Homeomorph.addLeft (c • (y : Plane))).measurableEmbedding.measurableSet_image.mpr hS
  have hA_eq : A = ⋃ z : triangularLattice, A ∩ T z B := by
    rw [← inter_iUnion, hB_cov, inter_univ]
  have hB_eq : B = ⋃ y : triangularLattice, T y A ∩ B := by
    rw [← iUnion_inter, hA_cov, univ_inter]
  have hshift (z : triangularLattice) :
      (c • ((-z : triangularLattice) : Plane) + ·) '' (A ∩ T z B) = T (-z) A ∩ B := by
    ext w; simp only [T, mem_image, mem_inter_iff, AddSubgroup.coe_neg, smul_neg]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ⟨haA, ⟨b, hbB, rfl⟩⟩, rfl⟩
      exact ⟨⟨c • (z : Plane) + b, haA, rfl⟩, by rwa [neg_add_cancel_left]⟩
    · rintro ⟨⟨a, haA, rfl⟩, hwB⟩
      exact ⟨a, ⟨haA, ⟨-(c • (z : Plane)) + a, hwB, by abel⟩⟩, rfl⟩
  calc volume A
      = volume (⋃ z : triangularLattice, A ∩ T z B) := by rw [← hA_eq]
    _ = ∑' z : triangularLattice, volume (A ∩ T z B) :=
        measure_iUnion (fun z₁ z₂ hne ↦ (hB_disj hne).mono inter_subset_right inter_subset_right)
          (fun z ↦ hA_meas.inter (hT_meas z hB_meas))
    _ = ∑' z : triangularLattice, volume (T (-z) A ∩ B) := by
        refine tsum_congr fun z ↦ ?_
        rw [← hshift z, image_add_left, measure_preimage_add]
    _ = ∑' y : triangularLattice, volume (T y A ∩ B) :=
        (Equiv.neg triangularLattice).tsum_eq (fun y ↦ volume (T y A ∩ B))
    _ = volume (⋃ y : triangularLattice, T y A ∩ B) :=
        (measure_iUnion (fun y₁ y₂ hne ↦ (hA_disj hne).mono inter_subset_left inter_subset_left)
          (fun y ↦ (hT_meas y hA_meas).inter hB_meas)).symm
    _ = volume B := by rw [← hB_eq]

/-- Topological area invariance: for `1 ≤ N`, `0 < l`, and any periodic
configuration `ω` (`IsPeriodic N l ω`) satisfying `HasInjectiveExtension ω`, the total area excess
of `affineExt ω` over `boxTriangles N` equals
`(boxTriangles N).card * area(△_{0, 1}) * (l^2 - 1)`. -/
theorem sum_boxTriangles_volume_real_image_sub {N : ℕ} (hN : 1 ≤ N) {l : ℝ} (hl : 0 < l)
    {ω : Config} (hper : IsPeriodic N l ω) (hinj : HasInjectiveExtension ω) :
    ∑ T ∈ boxTriangles N, (volume.real (affineExt ω '' T) - volume.real (openTriangle 0 e1)) =
      (boxTriangles N).card * volume.real (openTriangle 0 e1) * (l ^ 2 - 1) := by
  have hbij : Function.Bijective (affineExt ω) :=
    (hasInjectiveExtension_iff_bijective_of_isPeriodic hN hper).mp hinj
  set e := affineExtHomeomorph hN hper hinj
  set A := affineExt ω '' halfOpenBox N
  set B := l • halfOpenBox N
  have hA_meas : MeasurableSet A := by
    have hAe : A = ⇑e '' halfOpenBox N := rfl
    rw [hAe]
    exact e.measurableEmbedding.measurableSet_image.mpr (measurableSet_halfOpenBox N)
  have hB_eq : B = latticeCoordEquiv.symm '' (Ico (0 : ℝ) (l * N) ×ˢ Ico (0 : ℝ) (l * N)) := by
    ext p; simp only [B, halfOpenBox, mem_smul_set, mem_image, Prod.exists, mem_prod, mem_Ico]
    refine ⟨fun ⟨_, ⟨u, v, ⟨⟨hu0, huN⟩, ⟨hv0, hvN⟩⟩, rfl⟩, hp⟩ ↦
        ⟨l * u, l * v, ⟨⟨mul_nonneg hl.le hu0, mul_lt_mul_of_pos_left huN hl⟩,
          ⟨mul_nonneg hl.le hv0, mul_lt_mul_of_pos_left hvN hl⟩⟩, by rw [← hp, ← map_smul]; rfl⟩,
      fun ⟨u, v, ⟨⟨hu0, huN⟩, ⟨hv0, hvN⟩⟩, hp⟩ ↦
        ⟨latticeCoordEquiv.symm (u / l, v / l),
          ⟨u / l, v / l, ⟨⟨div_nonneg hu0 hl.le, (div_lt_iff₀' hl).mpr huN⟩,
            ⟨div_nonneg hv0 hl.le, (div_lt_iff₀' hl).mpr hvN⟩⟩, rfl⟩,
          by rw [← hp, ← map_smul]; congr 1; ext <;> simp [mul_div_cancel₀ _ hl.ne']⟩⟩
  have hB_meas : MeasurableSet B := by
    rw [hB_eq]
    exact latticeCoordEquiv.symm.toHomeomorph.measurableEmbedding.measurableSet_image.mpr
      (measurableSet_Ico.prod measurableSet_Ico)
  have hA_shift (y : triangularLattice) :
      ((l * N : ℝ) • (y : Plane) + ·) '' A =
        affineExt ω '' (((N : ℝ) • (y : Plane) + ·) '' halfOpenBox N) := by
    have hper_q (q : Plane) :
        affineExt ω ((N : ℝ) • (y : Plane) + q) = (l * N : ℝ) • (y : Plane) + affineExt ω q := by
      rw [add_comm ((N : ℝ) • (y : Plane)) q, affineExt_periodic_add_nsmul hper q y, add_comm]
    ext w; simp only [A, mem_image]
    exact ⟨fun ⟨_, ⟨q, hq, rfl⟩, hw⟩ ↦
        ⟨(N : ℝ) • (y : Plane) + q, ⟨q, hq, rfl⟩, (hper_q q).trans hw⟩,
      fun ⟨_, ⟨q, hq, rfl⟩, hw⟩ ↦
        ⟨affineExt ω q, ⟨q, hq, rfl⟩, (hper_q q).symm.trans hw⟩⟩
  have hB_shift (y : triangularLattice) :
      ((l * N : ℝ) • (y : Plane) + ·) '' B =
        (fun p : Plane ↦ l • p) '' (((N : ℝ) • (y : Plane) + ·) '' halfOpenBox N) := by
    ext w; simp only [B, mem_image, mem_smul_set]
    exact ⟨fun ⟨_, ⟨q, hq, rfl⟩, hw⟩ ↦
        ⟨(N : ℝ) • (y : Plane) + q, ⟨q, hq, rfl⟩,
          (by rw [smul_add, mul_smul] : l • _ = _).trans hw⟩,
      fun ⟨_, ⟨q, hq, rfl⟩, hw⟩ ↦
        ⟨l • q, ⟨q, hq, rfl⟩, (by rw [smul_add, mul_smul] : _ = l • _).trans hw⟩⟩
  have hvol_AB : volume A = volume B := by
    refine volume_eq_of_lattice_tiling (l * N) hA_meas hB_meas ?_ ?_ ?_ ?_
    · intro y₁ y₂ hne; rw [hA_shift, hA_shift]
      exact Set.disjoint_image_of_injective hinj (pairwise_disjoint_translate_halfOpenBox N hne)
    · simp_rw [hA_shift, ← image_iUnion, iUnion_translate_halfOpenBox hN, image_univ]
      exact hbij.surjective.range_eq
    · intro y₁ y₂ hne; rw [hB_shift, hB_shift]
      exact Set.disjoint_image_of_injective (smul_right_injective Plane hl.ne')
        (pairwise_disjoint_translate_halfOpenBox N hne)
    · simp_rw [hB_shift, ← image_iUnion, iUnion_translate_halfOpenBox hN, image_univ]
      exact (Homeomorph.smulOfNeZero l hl.ne').surjective.range_eq
  have hvol_B : volume B = ENNReal.ofReal (l ^ 2 * ((√3 / 2) * (N : ℝ) ^ 2)) := by
    have hln : 0 ≤ l * (N : ℝ) := mul_nonneg hl.le (Nat.cast_nonneg N)
    rw [hB_eq, abs_det_latticeCoordEquiv_symm, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ico, sub_zero, ← ENNReal.ofReal_mul hln, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hvol_A : volume A = ENNReal.ofReal (l ^ 2 * ((√3 / 2) * (N : ℝ) ^ 2)) :=
    hvol_AB.trans hvol_B
  set U := ⋃ T ∈ boxTriangles N, T
  have himgU_sub : affineExt ω '' U ⊆ A := image_mono <|
    (biUnion_boxTriangles_subset_openBoxDomain N).trans <| by
      rw [coe_openBoxDomain, halfOpenBox]
      exact image_mono (prod_mono Ioo_subset_Ico_self Ioo_subset_Ico_self)
  have hop_map : IsOpenMap (affineExt ω) :=
    isOpenMap_of_continuous_injective (continuous_affineExt ω) hinj
  have himgT_open (T : Set Plane) (hT : T ∈ boxTriangles N) : IsOpen (affineExt ω '' T) := by
    rcases boxTriangles_subset_allTriangles N hT with ⟨x, z, hz, rfl⟩
    exact hop_map _ (isOpen_openTriangle x hz)
  have himgU_open : IsOpen (affineExt ω '' U) := by
    rw [image_iUnion₂]; exact isOpen_biUnion himgT_open
  have hdiff_null : volume (A \ (affineExt ω '' U)) = 0 := by
    have hsub_diff : A \ (affineExt ω '' U) ⊆
        ⋃ T ∈ boxTriangles N, affineExt ω '' (closure T \ T) := by
      rw [← image_sdiff hinj, ← image_iUnion₂]
      refine image_mono fun p ⟨hpF, hpU⟩ ↦ ?_
      have hp_cl : p ∈ ⋃ T ∈ boxTriangles N, closure T := by
        rw [biUnion_closure_boxTriangles hN]; exact halfOpenBox_subset_closedBoxHull N hpF
      simp only [mem_iUnion, exists_prop] at hp_cl ⊢
      rcases hp_cl with ⟨T, hT, hpT_cl⟩
      exact ⟨T, hT, hpT_cl, fun hpT ↦ hpU (mem_biUnion hT hpT)⟩
    refine measure_mono_null hsub_diff
      ((measure_biUnion_null_iff (boxTriangles N).countable_toSet).mpr fun T hT ↦ ?_)
    have hbd_null : volume (closure T \ T) = 0 := by
      have hsub_bd : closure T \ T ⊆ closedBoxHull N \ U := fun p ⟨hp_cl, hpT⟩ ↦
        ⟨by rw [← biUnion_closure_boxTriangles hN]; exact mem_biUnion hT hp_cl, fun hpU ↦ by
          rw [mem_iUnion₂] at hpU
          rcases hpU with ⟨T', hT', hpT'⟩
          have hne : T' ≠ T := fun h ↦ hpT (h ▸ hpT')
          rcases boxTriangles_subset_allTriangles N hT' with ⟨x', z', hz', hT'_eq⟩
          obtain ⟨q, hqT', hqT⟩ :=
            mem_closure_iff.mp hp_cl T' (hT'_eq ▸ isOpen_openTriangle x' hz') hpT'
          exact Set.disjoint_left.mp (disjoint_of_mem_boxTriangles hT' hT hne) hqT' hqT⟩
      exact measure_mono_null hsub_bd (volume_closedBoxHull_diff_biUnion_boxTriangles N)
    rcases boxTriangles_subset_allTriangles N hT with ⟨x, z, hz, rfl⟩
    rw [closure_openTriangle x hz] at hbd_null ⊢
    set L := Matrix.toEuclideanLin (triJacobian ω x z)
    have himg_eq : affineExt ω '' (closedTriangle x z \ openTriangle x z) =
        ((ω x - L (x : Plane)) + ·) '' (L '' (closedTriangle x z \ openTriangle x z)) := by
      rw [image_image]; refine image_congr fun q hq ↦ ?_
      rw [affineExt_eq_affine_on_closedTriangle ω x hz hq.1, map_sub]; abel
    rw [himg_eq, image_add_left, measure_preimage_add, volume.addHaar_image_linearMap,
      hbd_null, mul_zero]
  have hsum_vol : ∑ T ∈ boxTriangles N, volume (affineExt ω '' T) = volume A := by
    have hs := measure_sdiff_add_inter (μ := volume) A himgU_open.measurableSet
    rw [inter_eq_self_of_subset_right himgU_sub, hdiff_null, zero_add] at hs
    rw [← hs, image_iUnion₂, measure_biUnion_finset
      (fun T₁ h₁ T₂ h₂ hne ↦ Set.disjoint_image_of_injective hinj
        (disjoint_of_mem_boxTriangles h₁ h₂ hne))
      (fun T hT ↦ (himgT_open T hT).measurableSet)]
  have hfin_T (T : Set Plane) (hT : T ∈ boxTriangles N) : volume (affineExt ω '' T) ≠ ⊤ := by
    rcases boxTriangles_subset_allTriangles N hT with ⟨x, z, hz, rfl⟩
    rw [volume_image_affineExt_openTriangle ω x hz]; exact ENNReal.ofReal_ne_top
  have hsum_real : ∑ T ∈ boxTriangles N, volume.real (affineExt ω '' T) =
      l ^ 2 * ((√3 / 2) * (N : ℝ) ^ 2) := by
    simp only [Measure.real]
    rw [← ENNReal.toReal_sum fun T hT ↦ hfin_T T hT, hsum_vol, hvol_A,
      ENNReal.toReal_ofReal (by positivity)]
  rw [Finset.sum_sub_distrib, hsum_real, Finset.sum_const, nsmul_eq_mul,
    volume_real_openTriangle 0 (by simp), card_boxTriangles]
  push_cast; ring

end Papers.arxiv_1311_5523

end
