module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexisz Tamás Gaál, "Long range order in a hard disk model in statistical mechanics",
arXiv:1311.5523 (v1), https://arxiv.org/abs/1311.5523, DOI: 10.1214/ECP.v19-3047.
Original paper copyright (c) 2013 Alexisz Tamás Gaál, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.SpecialOrthogonalDistance
public import PaperLib.Analysis.Sobolev.GeometricRigidity
public import Papers.arxiv_1311_5523.PiecewiseAffine

import PaperLib.Analysis.Sobolev.FrieseckeJamesMueller

/-!
# Deterministic Geometric Rigidity and Side-Length Deviation Bounds

This module formalizes the deterministic geometric-rigidity estimates on the finite-box domain
`U_N` from Section 5 of arXiv:1311.5523v1:

1. **Sobolev regularity and scale-free Friesecke–James–Müller rigidity on `openBoxDomain N`**
   (`memVectorW12_affineExt_openBoxDomain`,
   `exists_uniform_geometricRigidity_openBoxDomain`): for `1 ≤ N`, the piecewise
   affine extension `affineExt ω` of any `(N, l)`-periodic configuration belongs to
   `W^{1,2}(openBoxDomain N, ℝ²)`, and a single rigidity constant `C > 0` serves uniformly for all
   `openBoxDomain N` (`1 ≤ N`).
2. **Piecewise-constant `L²(U_N)` Jacobian identities, orthogonality, and Pythagoras**
   (`fderivMatrix_affineExt_eq_triJacobian`,
   `setIntegral_openBoxDomain_fderivMatrix_eq_sum_boxTriangles`,
   `setIntegral_closedBoxHull_inner_sub_smul_one_eq_zero`,
   `setIntegral_closedBoxHull_pythagoras`): exact reduction of integrals over
   `closedBoxHull N` and `openBoxDomain N` to sums over `boxTriangles N`, `L²(U_N)` orthogonality
   of `∇ω̂ - l • 1` against constant `2 × 2` matrices, and the `L²(U_N)` Pythagoras identity.
3. **Periodic bond displacements, triangle-edge double counting, local simplex bounds, and the
   deterministic side-length rigidity estimate** (`boxBondDisp`,
   `sum_boxTriangles_equilateralEdge_sq_eq_sum_boxBond`,
   `abs_det_triJacobianSet_mul_area_eq_heronArea_equilateral`,
   `exists_pos_l2_grad_sub_smul_le_sum_boxBond`,
   `norm_triJacobianSet_le_of_bond_bound`).

## Main declarations

- `memVectorW12_affineExt_openBoxDomain`: `W^{1,2}` membership of `affineExt ω` on
  `openBoxDomain N` for `(N, l)`-periodic `ω`.
- `exists_uniform_geometricRigidity_openBoxDomain`: scale-free `N`-uniform
  Friesecke–James–Müller geometric rigidity constant on `openBoxDomain N` (`1 ≤ N`).
- `fderivMatrix_affineExt_eq_triJacobian`,
  `fderivMatrix_affineExt_eq_triJacobianSet`: pointwise Jacobian matrix agreement on
  open lattice triangles.
- `setIntegral_openBoxDomain_fderivMatrix_eq_sum_boxTriangles`,
  `setIntegral_closedBoxHull_fderivMatrix_eq_openBoxDomain`,
  `setIntegral_openBoxDomain_norm_sub_sq`,
  `setIntegral_closedBoxHull_norm_sub_sq`,
  `setIntegral_openBoxDomain_distSpecialOrthogonal_sq`: piecewise-constant `L²`
  integral identities over `openBoxDomain N` and `closedBoxHull N`.
- `setIntegral_closedBoxHull_inner_sub_smul_one_eq_zero`,
  `setIntegral_closedBoxHull_pythagoras`: `L²(U_N)` orthogonality and Pythagoras
  identities for `∇ω̂ - l • 1`.
- `boxBondDisp`, `measurable_boxBondDisp`,
  `norm_boxBondDisp_mk_of_isPeriodic`: canonical bond displacement on `BoxBond N`.
- `sum_boxTriangles_equilateralEdge_sq_eq_sum_boxBond`: exact double-counting
  identity between triangle side-length deviations on `boxTriangles N` and bond deviations on
  `BoxBond N`.
- `abs_det_triJacobianSet_mul_area_eq_heronArea_equilateral`: Heron area identity on
  `triJacobianSet ω T` along `(e1, tau, e3)`.
- `distSpecialOrthogonal_triJacobianSet_sq_le_sup`,
  `distSpecialOrthogonal_triJacobianSet_sq_le_sum`: local equilateral-triangle
  `SO(2)` distance bounds on `triJacobianSet ω T`.
- `exists_pos_l2_grad_sub_smul_le_sum_boxBond`: deterministic `L²(U_N)` side-length
  rigidity bound.
- `norm_triJacobianSet_le_of_bond_bound`: uniform Frobenius norm bound on
  `triJacobianSet ω T` from a bond-length bound.

## Source correspondence

Corresponds to Section 5 (`\label{fries}`, and
the uniform gradient bound at the end of Section 5) of arXiv:1311.5523v1.
-/

@[expose] public section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal Pointwise

namespace Papers.arxiv_1311_5523

/-! ### 1. `W^{1,2}` Regularity of `affineExt ω` and Scale-Free Rigidity on `openBoxDomain N` -/

/-- For `1 ≤ N` and any `(N, l)`-periodic configuration `ω`, the piecewise-affine extension
`affineExt ω` belongs to `W^{1,2}(openBoxDomain N, ℝ²)` with classical a.e. Fréchet derivative
`fderiv ℝ (affineExt ω)`. -/
theorem memVectorW12_affineExt_openBoxDomain {N : ℕ} (hN : 1 ≤ N) {l : ℝ} {ω : Config}
    (hω : IsPeriodic N l ω) :
    GeometricRigidity.MemVectorW12 (openBoxDomain N) (affineExt ω) (fderiv ℝ (affineExt ω)) := by
  obtain ⟨K, hlip⟩ := lipschitz_affineExt_of_isPeriodic hN hω
  exact GeometricRigidity.memVectorW12_of_lipschitzOnWith
    (isBounded_openBoxDomain N) hlip.lipschitzOnWith

/-- Uniform scale-free Friesecke–James–Müller geometric rigidity on `openBoxDomain N`: a single
constant `C > 0` satisfies
`GeometricRigidity.HasGeometricRigidityBound (openBoxDomain N) C` for all `N ≥ 1`. -/
theorem exists_uniform_geometricRigidity_openBoxDomain :
    ∃ C > 0, ∀ (N : ℕ), 1 ≤ N →
      GeometricRigidity.HasGeometricRigidityBound (openBoxDomain N) C := by
  obtain ⟨C, hCpos, hC⟩ :=
    GeometricRigidity.exists_uniform_geometricRigidity_smul_of_convex (by omega) (openBoxDomain 1)
      openBoxDomain_one_nonempty (isBounded_openBoxDomain 1) (convex_openBoxDomain 1)
  refine ⟨C, hCpos, fun N hN ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have heq : openBoxDomain N = Opens.smulPos hNpos (openBoxDomain 1) :=
    Opens.ext <| (openBoxDomain_eq_smul_one hN).trans
      (Opens.coe_smulPos hNpos (openBoxDomain 1)).symm
  rw [heq]
  exact hC N hNpos

/-! ### 2. Piecewise-Constant `L²` Jacobian Identities, Orthogonality, and Pythagoras on `U_N` -/

/-- On any open lattice triangle `openTriangle x z` (`z ∈ {e1, tau}`), the Jacobian matrix
`GeometricRigidity.fderivMatrix (fderiv ℝ (affineExt ω) p)` equals `triJacobian ω x z`. -/
theorem fderivMatrix_affineExt_eq_triJacobian (ω : Config) (x : triangularLattice) {z : Plane}
    (hz : z ∈ ({e1, tau} : Set Plane)) {p : Plane} (hp : p ∈ openTriangle x z) :
    GeometricRigidity.fderivMatrix (fderiv ℝ (affineExt ω) p) = triJacobian ω x z := by
  rw [(hasFDerivAt_affineExt ω x hz hp).fderiv, GeometricRigidity.fderivMatrix_toEuclideanLin]

/-- On any open lattice triangle `T ∈ allTriangles`, the Jacobian matrix
`GeometricRigidity.fderivMatrix (fderiv ℝ (affineExt ω) p)` at `p ∈ T` equals
`triJacobianSet ω T`. -/
theorem fderivMatrix_affineExt_eq_triJacobianSet (ω : Config) {T : Set Plane}
    (hT : T ∈ allTriangles) {p : Plane} (hp : p ∈ T) :
    GeometricRigidity.fderivMatrix (fderiv ℝ (affineExt ω) p) = triJacobianSet ω T := by
  rcases (mem_allTriangles_iff T).mp hT with ⟨x, z, hz, rfl⟩
  rw [triJacobianSet_openTriangle ω x hz, fderivMatrix_affineExt_eq_triJacobian ω x hz hp]

/-- Integrating any continuous function `F` of the Jacobian matrix of `affineExt ω` over
`openBoxDomain N` yields the area-weighted sum over `boxTriangles N`. -/
theorem setIntegral_openBoxDomain_fderivMatrix_eq_sum_boxTriangles (N : ℕ) (ω : Config)
    {F : Matrix (Fin 2) (Fin 2) ℝ → ℝ} (hF : Continuous F) :
    ∫ p in (openBoxDomain N : Set Plane),
        F (GeometricRigidity.fderivMatrix (fderiv ℝ (affineExt ω) p)) =
      ∑ T ∈ boxTriangles N, (√3 / 4) * F (triJacobianSet ω T) := by
  set g : Plane → ℝ := fun p ↦ F (GeometricRigidity.fderivMatrix (fderiv ℝ (affineExt ω) p))
  set U_tri : Set Plane := ⋃ T ∈ boxTriangles N, T
  have hsub : U_tri ⊆ (openBoxDomain N : Set Plane) := biUnion_boxTriangles_subset_openBoxDomain N
  have hae : (openBoxDomain N : Set Plane) =ᵐ[volume] U_tri :=
    ae_eq_set.mpr ⟨volume_openBoxDomain_diff_biUnion_boxTriangles N,
      by rw [sdiff_eq_empty.mpr hsub, measure_empty]⟩
  have hg_meas : Measurable g := by
    have hg_eq : g = F ∘ GeometricRigidity.fderivMatrixCLE (n := 2) ∘ fderiv ℝ (affineExt ω) := by
      ext p; simp [g]
    rw [hg_eq]
    exact hF.measurable.comp <|
      (GeometricRigidity.fderivMatrixCLE (n := 2)).continuous.measurable.comp
        (measurable_fderiv ℝ (affineExt ω))
  have hT_open : ∀ T ∈ boxTriangles N, IsOpen T := fun T hT ↦ by
    rcases (mem_allTriangles_iff T).mp (boxTriangles_subset_allTriangles N hT) with ⟨x, z, hz, rfl⟩
    exact isOpen_openTriangle x hz
  have hT_vol : ∀ T ∈ boxTriangles N, volume T = ENNReal.ofReal (√3 / 4) := fun T hT ↦ by
    rcases (mem_allTriangles_iff T).mp (boxTriangles_subset_allTriangles N hT) with ⟨x, z, hz, rfl⟩
    exact volume_openTriangle x hz
  have hT_int : ∀ T ∈ boxTriangles N, IntegrableOn g T volume := fun T hT ↦ by
    have hlt : volume T < ⊤ := by rw [hT_vol T hT]; exact ENNReal.ofReal_lt_top
    refine (integrableOn_const (C := ‖F (triJacobianSet ω T)‖) hlt.ne).mono'
      hg_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (hT_open T hT).measurableSet] with p hp
    rw [show g p = F (triJacobianSet ω T) from
      congrArg F (fderivMatrix_affineExt_eq_triJacobianSet ω
        (boxTriangles_subset_allTriangles N hT) hp)]
  rw [setIntegral_congr_set hae,
    integral_biUnion_finset (boxTriangles N) (fun T hT ↦ (hT_open T hT).measurableSet)
      (fun _ h₁ _ h₂ hne ↦ disjoint_of_mem_boxTriangles h₁ h₂ hne) hT_int]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hcongr : ∫ p in T, g p = ∫ _p in T, F (triJacobianSet ω T) :=
    setIntegral_congr_fun (hT_open T hT).measurableSet fun p hp ↦
      congrArg F (fderivMatrix_affineExt_eq_triJacobianSet ω
        (boxTriangles_subset_allTriangles N hT) hp)
  rcases (mem_allTriangles_iff T).mp (boxTriangles_subset_allTriangles N hT) with ⟨x, z, hz, rfl⟩
  rw [hcongr, setIntegral_const, volume_real_openTriangle x hz, smul_eq_mul]

/-- Set integrals of functions of the Jacobian matrix of `affineExt ω` agree on `closedBoxHull N`
and `openBoxDomain N` because `closedBoxHull N \ openBoxDomain N` has Lebesgue measure zero. -/
theorem setIntegral_closedBoxHull_fderivMatrix_eq_openBoxDomain (N : ℕ) (ω : Config)
    {F : Matrix (Fin 2) (Fin 2) ℝ → ℝ} :
    ∫ p in closedBoxHull N, F (GeometricRigidity.fderivMatrix (fderiv ℝ (affineExt ω) p)) =
      ∫ p in (openBoxDomain N : Set Plane),
        F (GeometricRigidity.fderivMatrix (fderiv ℝ (affineExt ω) p)) := by
  have hsub : (openBoxDomain N : Set Plane) ⊆ closedBoxHull N := by
    rw [← interior_closedBoxHull]; exact interior_subset
  refine setIntegral_congr_set (ae_eq_set.mpr ⟨volume_closedBoxHull_diff_openBoxDomain N, ?_⟩)
  rw [sdiff_eq_empty.mpr hsub, measure_empty]

/-- Exact piecewise-constant `L²` identity on `openBoxDomain N` for `‖∇ω̂ - M‖²`. -/
theorem setIntegral_openBoxDomain_norm_sub_sq (N : ℕ) (ω : Config)
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ∫ p in (openBoxDomain N : Set Plane),
        ‖GeometricRigidity.fderivMatrix (fderiv ℝ (affineExt ω) p) - M‖ ^ 2 =
      ∑ T ∈ boxTriangles N, (√3 / 4) * ‖triJacobianSet ω T - M‖ ^ 2 :=
  setIntegral_openBoxDomain_fderivMatrix_eq_sum_boxTriangles N ω
    (F := fun X ↦ ‖X - M‖ ^ 2) ((continuous_id.sub continuous_const).norm.pow 2)

/-- Exact piecewise-constant `L²` identity on `closedBoxHull N` for `‖∇ω̂ - M‖²`. -/
theorem setIntegral_closedBoxHull_norm_sub_sq (N : ℕ) (ω : Config)
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ∫ p in closedBoxHull N,
        ‖GeometricRigidity.fderivMatrix (fderiv ℝ (affineExt ω) p) - M‖ ^ 2 =
      ∑ T ∈ boxTriangles N, (√3 / 4) * ‖triJacobianSet ω T - M‖ ^ 2 := by
  rw [setIntegral_closedBoxHull_fderivMatrix_eq_openBoxDomain N ω (F := fun X ↦ ‖X - M‖ ^ 2),
    setIntegral_openBoxDomain_norm_sub_sq N ω M]

/-- Exact piecewise-constant `L²` identity on `openBoxDomain N` for
`(Matrix.distSpecialOrthogonal (∇ω̂))²`. -/
theorem setIntegral_openBoxDomain_distSpecialOrthogonal_sq (N : ℕ) (ω : Config) :
    ∫ p in (openBoxDomain N : Set Plane),
        (Matrix.distSpecialOrthogonal
          (GeometricRigidity.fderivMatrix (fderiv ℝ (affineExt ω) p))) ^ 2 =
      ∑ T ∈ boxTriangles N, (√3 / 4) * (Matrix.distSpecialOrthogonal (triJacobianSet ω T)) ^ 2 :=
  setIntegral_openBoxDomain_fderivMatrix_eq_sum_boxTriangles N ω
    (F := fun X ↦ (Matrix.distSpecialOrthogonal X) ^ 2)
    (Matrix.continuous_distSpecialOrthogonal.pow 2)

/-- `L²(U_N)` orthogonality of `∇ω̂ - l • 1` to every constant matrix `A ∈ ℝ^{2 × 2}` under
periodic boundary conditions `IsPeriodic N l ω` (Section 5). -/
theorem setIntegral_closedBoxHull_inner_sub_smul_one_eq_zero {N : ℕ} {l : ℝ} {ω : Config}
    (hω : IsPeriodic N l ω) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ∫ p in closedBoxHull N,
      @inner ℝ (Matrix (Fin 2) (Fin 2) ℝ) _
        (GeometricRigidity.fderivMatrix (fderiv ℝ (affineExt ω) p) - l • 1) A = 0 := by
  have hcont : Continuous (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦
      @inner ℝ (Matrix (Fin 2) (Fin 2) ℝ) _ (X - l • 1) A) :=
    (continuous_id.sub continuous_const).inner continuous_const
  rw [setIntegral_closedBoxHull_fderivMatrix_eq_openBoxDomain N ω
      (F := fun X ↦ @inner ℝ (Matrix (Fin 2) (Fin 2) ℝ) _ (X - l • 1) A),
    setIntegral_openBoxDomain_fderivMatrix_eq_sum_boxTriangles N ω hcont,
    ← Finset.mul_sum, ← sum_inner, sum_boxTriangles_triJacobianSet_sub_smul_one hω,
    inner_zero_left, mul_zero]

/-- `L²(U_N)` Pythagoras identity for `∇ω̂ - R = (∇ω̂ - l • 1) + (l • 1 - R)` under periodic
boundary conditions `IsPeriodic N l ω` (Section 5). -/
theorem setIntegral_closedBoxHull_pythagoras {N : ℕ} {l : ℝ} {ω : Config}
    (hω : IsPeriodic N l ω) (R : Matrix (Fin 2) (Fin 2) ℝ) :
    (∫ p in closedBoxHull N,
        ‖GeometricRigidity.fderivMatrix (fderiv ℝ (affineExt ω) p) - l • 1‖ ^ 2) +
      (∫ _p in closedBoxHull N, ‖(l • (1 : Matrix (Fin 2) (Fin 2) ℝ)) - R‖ ^ 2) =
      ∫ p in closedBoxHull N,
        ‖GeometricRigidity.fderivMatrix (fderiv ℝ (affineExt ω) p) - R‖ ^ 2 := by
  have hconst :
      ∫ _p in closedBoxHull N, ‖(l • (1 : Matrix (Fin 2) (Fin 2) ℝ)) - R‖ ^ 2 =
        ∑ _T ∈ boxTriangles N, (√3 / 4) * ‖(l • (1 : Matrix (Fin 2) (Fin 2) ℝ)) - R‖ ^ 2 := by
    rw [setIntegral_closedBoxHull_fderivMatrix_eq_openBoxDomain N ω
        (F := fun _ ↦ ‖(l • (1 : Matrix (Fin 2) (Fin 2) ℝ)) - R‖ ^ 2),
      setIntegral_openBoxDomain_fderivMatrix_eq_sum_boxTriangles N ω
        (F := fun _ ↦ ‖(l • (1 : Matrix (Fin 2) (Fin 2) ℝ)) - R‖ ^ 2) continuous_const]
  rw [setIntegral_closedBoxHull_norm_sub_sq N ω (l • 1), hconst,
    setIntegral_closedBoxHull_norm_sub_sq N ω R]
  have horth :
      ∑ T ∈ boxTriangles N,
          (√3 / 2) * @inner ℝ (Matrix (Fin 2) (Fin 2) ℝ) _
            (triJacobianSet ω T - l • 1) ((l • (1 : Matrix (Fin 2) (Fin 2) ℝ)) - R) = 0 := by
    rw [← Finset.mul_sum, ← sum_inner, sum_boxTriangles_triJacobianSet_sub_smul_one hω,
      inner_zero_left, mul_zero]
  have hterm : ∀ T ∈ boxTriangles N,
      (√3 / 4) * ‖triJacobianSet ω T - R‖ ^ 2 =
        ((√3 / 4) * ‖triJacobianSet ω T - l • 1‖ ^ 2 +
          (√3 / 4) * ‖(l • (1 : Matrix (Fin 2) (Fin 2) ℝ)) - R‖ ^ 2) +
        (√3 / 2) * @inner ℝ (Matrix (Fin 2) (Fin 2) ℝ) _
          (triJacobianSet ω T - l • 1) ((l • (1 : Matrix (Fin 2) (Fin 2) ℝ)) - R) := fun T _ ↦ by
    have hsplit : triJacobianSet ω T - R =
        (triJacobianSet ω T - l • 1) + ((l • (1 : Matrix (Fin 2) (Fin 2) ℝ)) - R) := by abel
    rw [hsplit, norm_add_sq_real]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib, horth, add_zero]

/-! ### 3. Quotient Bond Displacements, Triangle-Edge Sum Identity, and Side-Length Rigidity -/

/-- Canonical displacement vector `ω(r + d) - ω(r)` of a periodic bond class `b : BoxBond N`
(`1 ≤ N`), evaluated at `(r, d) = boxBondEquiv N hN b`. -/
noncomputable def boxBondDisp (N : ℕ) (hN : 1 ≤ N) (ω : Config) (b : BoxBond N) : Plane :=
  let rd := boxBondEquiv N hN b; ω (rd.1.1 + rd.2.1) - ω rd.1.1

/-- Definitional unfolding of `boxBondDisp`. -/
theorem boxBondDisp_def (N : ℕ) (hN : 1 ≤ N) (ω : Config) (b : BoxBond N) :
    boxBondDisp N hN ω b =
      let rd := boxBondEquiv N hN b; ω (rd.1.1 + rd.2.1) - ω rd.1.1 := by rfl

/-- For fixed `N`, `hN`, and `b : BoxBond N`, `ω ↦ boxBondDisp N hN ω b` is Borel measurable on the
product σ-algebra of `Config`. -/
@[fun_prop]
theorem measurable_boxBondDisp (N : ℕ) (hN : 1 ≤ N) (b : BoxBond N) :
    Measurable (fun ω : Config ↦ boxBondDisp N hN ω b) :=
  (measurable_pi_apply _).sub (measurable_pi_apply _)

/-- Under `IsPeriodic N l ω`, `boxBondDisp N hN ω` on the equivalence class of `e : Bond` equals
`ω e.1.2 - ω e.1.1`. -/
theorem boxBondDisp_mk_of_isPeriodic {N : ℕ} (hN : 1 ≤ N) {l : ℝ} {ω : Config}
    (hω : IsPeriodic N l ω) (e : Bond) :
    boxBondDisp N hN ω (Quotient.mk (bondSetoid N) e) = ω e.1.2 - ω e.1.1 := by
  rw [boxBondDisp_def, boxBondEquiv_mk]
  set r := (modBoxLattice N hN e.1.1).1
  set q := divBoxLattice N e.1.1
  have hx1 : e.1.1 = r + N • q := eq_modBoxLattice_add_nsmul_divBoxLattice N hN e.1.1
  have hx2 : e.1.2 = (r + (e.1.2 - e.1.1)) + N • q := by
    calc e.1.2 = e.1.1 + (e.1.2 - e.1.1) := by abel
      _ = (r + N • q) + (e.1.2 - e.1.1) := by rw [← hx1]
      _ = (r + (e.1.2 - e.1.1)) + N • q := by abel
  calc ω (r + (e.1.2 - e.1.1)) - ω r
      = ω ((r + (e.1.2 - e.1.1)) + N • q) - ω (r + N • q) :=
        (hω.sub_add_nsmul_eq _ _ _).symm
    _ = ω e.1.2 - ω e.1.1 := by rw [← hx1, ← hx2]

/-- Under `IsPeriodic N l ω`, the Euclidean norm of `boxBondDisp N hN ω` on the quotient class of
`e : Bond` equals `‖ω e.1.1 - ω e.1.2‖`. -/
theorem norm_boxBondDisp_mk_of_isPeriodic {N : ℕ} (hN : 1 ≤ N) {l : ℝ} {ω : Config}
    (hω : IsPeriodic N l ω) (e : Bond) :
    ‖boxBondDisp N hN ω (Quotient.mk (bondSetoid N) e)‖ = ‖ω e.1.1 - ω e.1.2‖ := by
  rw [boxBondDisp_mk_of_isPeriodic hN hω e, norm_sub_rev]

/-- `Matrix.equilateralEdge₁` coincides with `e1`. -/
@[grind =]
theorem equilateralEdge₁_eq_e1 : Matrix.equilateralEdge₁ = e1 := by
  rw [Matrix.equilateralEdge₁_def, e1_def, mkPlane_def]

/-- `Matrix.equilateralEdge₂` coincides with `tau`. -/
@[grind =]
theorem equilateralEdge₂_eq_tau : Matrix.equilateralEdge₂ = tau := by
  rw [Matrix.equilateralEdge₂_def, tau_def, mkPlane_def]

/-- `Matrix.equilateralEdge₃` coincides with `e3`. -/
@[grind =]
theorem equilateralEdge₃_eq_e3 : Matrix.equilateralEdge₃ = e3 := by
  rw [Matrix.equilateralEdge₃_def, equilateralEdge₁_eq_e1, equilateralEdge₂_eq_tau, e3_def]

private lemma sum_range_shift_int {N : ℕ} (f : ℤ → ℝ) (hper : f N = f 0) :
    ∑ k ∈ Finset.range N, f ((k : ℤ) + 1) = ∑ k ∈ Finset.range N, f k := by
  have hcast : ∀ k : ℕ, f ((k : ℤ) + 1) = f ((k + 1 : ℕ) : ℤ) := fun k ↦ by push_cast; rfl
  simp_rw [hcast]
  have hsub := Finset.sum_range_sub (fun k : ℕ ↦ f k) N
  rw [Finset.sum_sub_distrib, hper, Nat.cast_zero, sub_self] at hsub
  linarith

private lemma sum_boxLattice_eq_range (N : ℕ) (f : triangularLattice → ℝ) :
    ∑ r ∈ boxLattice N, f r =
      ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, f (latticeElem a b) := by
  have heq : boxLattice N =
      (Finset.range N ×ˢ Finset.range N).image (fun ab : ℕ × ℕ ↦ latticeElem ab.1 ab.2) := by
    ext x
    rw [mem_boxLattice_iff, Finset.mem_image]
    simp only [Finset.mem_product, Finset.mem_range, Prod.exists]
    exact ⟨fun ⟨a, b, ha, hb, hx⟩ ↦ ⟨a, b, ⟨ha, hb⟩, Subtype.ext hx.symm⟩,
      fun ⟨a, b, ⟨ha, hb⟩, hx⟩ ↦ ⟨a, b, ha, hb, congrArg Subtype.val hx.symm⟩⟩
  rw [heq, Finset.sum_image, Finset.sum_product]
  intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
  have hc := congrArg latticeCoordInt h
  simp only [latticeCoordInt_latticeElem, Prod.mk.injEq, Nat.cast_inj] at hc
  exact Prod.ext hc.1 hc.2

private lemma modBoxLattice_add_right {N : ℕ} (hN : 1 ≤ N) (x y : triangularLattice) :
    modBoxLattice N hN ((modBoxLattice N hN x).1 + y) = modBoxLattice N hN (x + y) := by
  have hx : x + y = ((modBoxLattice N hN x).1 + y) + N • divBoxLattice N x := by
    conv_lhs => rw [eq_modBoxLattice_add_nsmul_divBoxLattice N hN x]
    abel
  rw [hx, modBoxLattice_add_nsmul]

private lemma sum_boxLattice_neg_dir {N : ℕ} (hN : 1 ≤ N) {l : ℝ} {ω : Config}
    (hω : IsPeriodic N l ω) (d : triangularLattice) :
    ∑ r ∈ boxLattice N, (‖ω (r + (-d)) - ω r‖ - 1) ^ 2 =
      ∑ r ∈ boxLattice N, (‖ω (r + d) - ω r‖ - 1) ^ 2 := by
  refine Finset.sum_bij'
    (fun r _ ↦ (modBoxLattice N hN (r - d)).1)
    (fun r' _ ↦ (modBoxLattice N hN (r' + d)).1)
    (fun r _ ↦ (modBoxLattice N hN (r - d)).2)
    (fun r' _ ↦ (modBoxLattice N hN (r' + d)).2)
    (fun r hr ↦ ?_) (fun r' hr' ↦ ?_) (fun r _ ↦ ?_)
  · have h := congrArg Subtype.val (modBoxLattice_add_right hN (r - d) d)
    simpa only [sub_add_cancel, coe_modBoxLattice_of_mem hN hr] using h
  · have h := congrArg Subtype.val (modBoxLattice_add_right hN (r' + d) (-d))
    simpa only [← sub_eq_add_neg, add_sub_cancel_right, coe_modBoxLattice_of_mem hN hr'] using h
  · set r' := (modBoxLattice N hN (r - d)).1
    set q := divBoxLattice N (r - d)
    have h1 : r + (-d) = r' + N • q := by
      rw [← sub_eq_add_neg]; exact eq_modBoxLattice_add_nsmul_divBoxLattice N hN (r - d)
    have h2 : r = (r' + d) + N • q := by
      calc r = (r - d) + d := by abel
        _ = (r' + N • q) + d := by rw [eq_modBoxLattice_add_nsmul_divBoxLattice N hN (r - d)]
        _ = (r' + d) + N • q := by abel
    have hdisp : ω (r + (-d)) - ω r = ω r' - ω (r' + d) := by
      rw [h1, h2, hω.sub_add_nsmul_eq]
    rw [hdisp, norm_sub_rev]

private lemma unitBondDirs_eq_six :
    unitBondDirs =
      {latticeElem 1 0, latticeElem (-1) 0, latticeElem 0 1, latticeElem 0 (-1),
        latticeElem 1 (-1), latticeElem (-1) 1} := by
  ext d
  rw [mem_unitBondDirs_iff, coe_eq_latticePt_latticeCoordInt d, norm_latticePt_eq_one_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have hiff (a b : ℤ) : latticeCoordInt d = (a, b) ↔ d = latticeElem a b :=
    ⟨fun h ↦ latticeCoordInt.injective (h.trans (latticeCoordInt_latticeElem a b).symm),
      fun h ↦ h ▸ latticeCoordInt_latticeElem a b⟩
  simp only [hiff]

private lemma sum_unitBondDirs (f : triangularLattice → ℝ) :
    ∑ d ∈ unitBondDirs, f d =
      f (latticeElem 1 0) + f (latticeElem (-1) 0) + f (latticeElem 0 1) +
        f (latticeElem 0 (-1)) + f (latticeElem 1 (-1)) + f (latticeElem (-1) 1) := by
  have hne {a₁ b₁ a₂ b₂ : ℤ} (h : a₁ ≠ a₂ ∨ b₁ ≠ b₂) :
      latticeElem a₁ b₁ ≠ latticeElem a₂ b₂ := fun heq ↦ by
    have hc := congrArg latticeCoordInt heq
    rw [latticeCoordInt_latticeElem, latticeCoordInt_latticeElem, Prod.mk.injEq] at hc
    rcases h with h1 | h2; exacts [h1 hc.1, h2 hc.2]
  have h1 : latticeElem 1 0 ∉ ({latticeElem (-1) 0, latticeElem 0 1, latticeElem 0 (-1),
      latticeElem 1 (-1), latticeElem (-1) 1} : Finset triangularLattice) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne (by omega), hne (by omega), hne (by omega), hne (by omega), hne (by omega)⟩
  have h2 : latticeElem (-1) 0 ∉ ({latticeElem 0 1, latticeElem 0 (-1),
      latticeElem 1 (-1), latticeElem (-1) 1} : Finset triangularLattice) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne (by omega), hne (by omega), hne (by omega), hne (by omega)⟩
  have h3 : latticeElem 0 1 ∉ ({latticeElem 0 (-1), latticeElem 1 (-1),
      latticeElem (-1) 1} : Finset triangularLattice) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne (by omega), hne (by omega), hne (by omega)⟩
  have h4 : latticeElem 0 (-1) ∉
      ({latticeElem 1 (-1), latticeElem (-1) 1} : Finset triangularLattice) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne (by omega), hne (by omega)⟩
  have h5 : latticeElem 1 (-1) ∉ ({latticeElem (-1) 1} : Finset triangularLattice) :=
    Finset.notMem_singleton.mpr (hne (by omega))
  rw [unitBondDirs_eq_six, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_insert h4, Finset.sum_insert h5, Finset.sum_singleton]
  ring

/-- Exact periodic edge-sum double-counting identity (`1 ≤ N`): summing the squared equilateral
edge-length deviations over `T ∈ boxTriangles N` and `i : Fin 3` equals summing the squared bond
length deviations over `b : BoxBond N` (Section 5, proof of `\label{sideeq}`). -/
theorem sum_boxTriangles_equilateralEdge_sq_eq_sum_boxBond {N : ℕ} (hN : 1 ≤ N) {l : ℝ}
    {ω : Config} (hω : IsPeriodic N l ω) :
    have : NeZero N := ⟨by omega⟩
    ∑ T ∈ boxTriangles N, ∑ i : Fin 3,
        (‖Matrix.toEuclideanLin (triJacobianSet ω T) (Matrix.equilateralEdge i)‖ - 1) ^ 2 =
      ∑ b : BoxBond N, (‖boxBondDisp N hN ω b‖ - 1) ^ 2 := by
  dsimp only
  let _ : NeZero N := ⟨by omega⟩
  set g : triangularLattice → triangularLattice → ℝ :=
    fun x d ↦ (‖ω (x + d) - ω x‖ - 1) ^ 2
  have hg_per : ∀ (x q d : triangularLattice), g (x + N • q) d = g x d := fun x q d ↦ by
    dsimp only [g]
    rw [show x + N • q + d = (x + d) + N • q by abel, hω.sub_add_nsmul_eq]
  set d₁ := latticeElem 1 0
  set d₂ := latticeElem 0 1
  set d₃ := latticeElem 1 (-1)
  have hrhs : ∑ b : BoxBond N, (‖boxBondDisp N hN ω b‖ - 1) ^ 2 =
      2 * (∑ r ∈ boxLattice N, g r d₁ + ∑ r ∈ boxLattice N, g r d₂ +
        ∑ r ∈ boxLattice N, g r d₃) := by
    have hcomp : ∑ b : BoxBond N, (‖boxBondDisp N hN ω b‖ - 1) ^ 2 =
        ∑ rd : boxLattice N × unitBondDirs, g rd.1.1 rd.2.1 :=
      (boxBondEquiv N hN).sum_comp (fun rd : boxLattice N × unitBondDirs ↦ g rd.1.1 rd.2.1)
    rw [hcomp, Fintype.sum_prod_type, Finset.univ_eq_attach, Finset.sum_attach (boxLattice N)
      (fun r ↦ ∑ d : unitBondDirs, g r d.1)]
    have hinner : ∀ r ∈ boxLattice N, ∑ d : unitBondDirs, g r d.1 =
        g r d₁ + g r (-d₁) + g r d₂ + g r (-d₂) + g r d₃ + g r (-d₃) := fun r _ ↦ by
      rw [Finset.univ_eq_attach, Finset.sum_attach unitBondDirs (fun d ↦ g r d),
        sum_unitBondDirs]
      have hn1 : -d₁ = latticeElem (-1) 0 :=
        Subtype.ext (by simpa [d₁] using (latticePt_neg 1 0).symm)
      have hn2 : -d₂ = latticeElem 0 (-1) :=
        Subtype.ext (by simpa [d₂] using (latticePt_neg 0 1).symm)
      have hn3 : -d₃ = latticeElem (-1) 1 :=
        Subtype.ext (by simpa [d₃] using (latticePt_neg 1 (-1)).symm)
      rw [hn1, hn2, hn3]
    rw [Finset.sum_congr rfl hinner]
    simp only [Finset.sum_add_distrib]
    dsimp only [g]
    rw [sum_boxLattice_neg_dir hN hω d₁, sum_boxLattice_neg_dir hN hω d₂,
      sum_boxLattice_neg_dir hN hω d₃]
    ring
  have he1 : e1 ∈ ({e1, tau} : Set Plane) := by simp
  have htau : tau ∈ ({e1, tau} : Set Plane) := by simp
  have hcell : ∀ a b : ℕ,
      (∑ i : Fin 3,
          (‖Matrix.toEuclideanLin (triJacobianSet ω (openTriangle (latticeElem a b) e1))
              (Matrix.equilateralEdge i)‖ - 1) ^ 2) +
        (∑ i : Fin 3,
          (‖Matrix.toEuclideanLin (triJacobianSet ω (openTriangle (latticeElem (a + 1) b) tau))
              (Matrix.equilateralEdge i)‖ - 1) ^ 2) =
      (g (latticeElem a b) d₁ + g (latticeElem a (b + 1)) d₁) +
        (g (latticeElem a b) d₂ + g (latticeElem (a + 1) b) d₂) +
        2 * g (latticeElem a (b + 1)) d₃ := fun a b ↦ by
    rw [triJacobianSet_openTriangle _ _ he1, triJacobianSet_openTriangle _ _ htau,
      Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Matrix.equilateralEdge_zero, Matrix.equilateralEdge_one,
      Matrix.equilateralEdge_two, equilateralEdge₁_eq_e1, equilateralEdge₂_eq_tau,
      equilateralEdge₃_eq_e3]
    have h_e1_0 : Matrix.toEuclideanLin (triJacobian ω (latticeElem a b) e1) e1 =
        ω (latticeElem a b + d₁) - ω (latticeElem a b) := by
      rw [toEuclideanLin_triJacobian_self _ _ he1]
      congr 2; exact Subtype.ext (by simp [d₁, latticePt_def])
    have h_e1_1 : Matrix.toEuclideanLin (triJacobian ω (latticeElem a b) e1) tau =
        ω (latticeElem a b + d₂) - ω (latticeElem a b) := by
      conv_lhs => rw [(planeMul_e1 tau).symm]
      rw [toEuclideanLin_triJacobian_tau_mul _ _ he1]
      congr 2; exact Subtype.ext (by simp [d₂, planeMul_e1, latticePt_def])
    have h_e1_2 : Matrix.toEuclideanLin (triJacobian ω (latticeElem a b) e1) e3 =
        ω (latticeElem a (b + 1) + d₃) - ω (latticeElem a (b + 1)) := by
      rw [e3_def, show e1 - tau = e1 - planeMul tau e1 by rw [planeMul_e1],
        toEuclideanLin_triJacobian_sub _ _ he1]
      congr 1 <;> congr 1 <;> apply Subtype.ext <;>
        simp [d₃, planeMul_e1, latticePt_def, add_smul] <;> abel
    have h_tau_0 : Matrix.toEuclideanLin (triJacobian ω (latticeElem (a + 1) b) tau) e1 =
        ω (latticeElem a (b + 1) + d₁) - ω (latticeElem a (b + 1)) := by
      rw [show e1 = tau - planeMul tau tau by rw [planeMul_tau_tau]; abel,
        toEuclideanLin_triJacobian_sub _ _ htau]
      congr 1 <;> congr 1 <;> apply Subtype.ext <;>
        simp [d₁, planeMul_tau_tau, latticePt_def, add_smul] <;> abel
    have h_tau_1 : Matrix.toEuclideanLin (triJacobian ω (latticeElem (a + 1) b) tau) tau =
        ω (latticeElem (a + 1) b + d₂) - ω (latticeElem (a + 1) b) := by
      rw [toEuclideanLin_triJacobian_self _ _ htau]
      congr 2; exact Subtype.ext (by simp [d₂, latticePt_def])
    have h_tau_2 : ‖Matrix.toEuclideanLin (triJacobian ω (latticeElem (a + 1) b) tau) e3‖ =
        ‖ω (latticeElem a (b + 1) + d₃) - ω (latticeElem a (b + 1))‖ := by
      rw [show e3 = -planeMul tau tau by rw [planeMul_tau_tau_eq_neg_e3, neg_neg],
        map_neg, norm_neg, toEuclideanLin_triJacobian_tau_mul _ _ htau, norm_sub_rev]
      congr 1; congr 1 <;> congr 1 <;> apply Subtype.ext <;>
        simp [d₃, planeMul_tau_tau, latticePt_def, add_smul] <;> abel
    rw [h_e1_0, h_e1_1, h_e1_2, h_tau_0, h_tau_1, h_tau_2]
    dsimp only [g]
    ring
  have hshift_b : ∀ d : triangularLattice,
      ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, g (latticeElem a (b + 1)) d =
        ∑ r ∈ boxLattice N, g r d := fun d ↦ by
    rw [sum_boxLattice_eq_range]
    refine Finset.sum_congr rfl fun a _ ↦
      sum_range_shift_int (fun y : ℤ ↦ g (latticeElem a y) d) ?_
    have heq : latticeElem a N = latticeElem a 0 + N • d₂ := by
      apply latticeCoordInt.injective
      rw [latticeCoordInt_add, latticeCoordInt_nsmul]
      simp [d₂]
    rw [heq, hg_per]
  have hshift_a : ∀ d : triangularLattice,
      ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, g (latticeElem (a + 1) b) d =
        ∑ r ∈ boxLattice N, g r d := fun d ↦ by
    calc ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, g (latticeElem (a + 1) b) d
        = ∑ b ∈ Finset.range N, ∑ a ∈ Finset.range N, g (latticeElem (a + 1) b) d :=
          Finset.sum_comm
      _ = ∑ b ∈ Finset.range N, ∑ a ∈ Finset.range N, g (latticeElem a b) d := by
          refine Finset.sum_congr rfl fun b _ ↦
            sum_range_shift_int (fun x : ℤ ↦ g (latticeElem x b) d) ?_
          have heq : latticeElem N b = latticeElem 0 b + N • d₁ := by
            apply latticeCoordInt.injective
            rw [latticeCoordInt_add, latticeCoordInt_nsmul]
            simp [d₁]
          rw [heq, hg_per]
      _ = ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, g (latticeElem a b) d := Finset.sum_comm
      _ = ∑ r ∈ boxLattice N, g r d := (sum_boxLattice_eq_range N (fun r ↦ g r d)).symm
  rw [sum_boxTriangles, hrhs,
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ hcell a b]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← sum_boxLattice_eq_range N (fun r ↦ g r d₁),
    ← sum_boxLattice_eq_range N (fun r ↦ g r d₂),
    hshift_b d₁, hshift_a d₂, hshift_b d₃]
  ring

/-- Every equilateral edge image
`Matrix.toEuclideanLin (triJacobianSet ω T) (Matrix.equilateralEdge i)` (`T ∈ allTriangles`,
`i : Fin 3`) equals a lattice bond displacement `ω u - ω v` with `IsBond u v`. -/
theorem exists_isBond_toEuclideanLin_triJacobianSet_equilateralEdge (ω : Config)
    {T : Set Plane} (hT : T ∈ allTriangles) (i : Fin 3) :
    ∃ u v : triangularLattice, IsBond u v ∧
      Matrix.toEuclideanLin (triJacobianSet ω T) (Matrix.equilateralEdge i) = ω u - ω v := by
  rcases (mem_allTriangles_iff T).mp hT with ⟨x, z, hz, rfl⟩
  rw [triJacobianSet_openTriangle _ x hz]
  have he1 : e1 ∈ ({e1, tau} : Set Plane) := by simp
  have htau : tau ∈ ({e1, tau} : Set Plane) := by simp
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hz with rfl | rfl
  · rcases hi with rfl | rfl | rfl
    · refine ⟨x + ⟨e1, e1_mem_triangularLattice⟩, x, ?_, ?_⟩
      · simp [isBond_iff]
      · simp [equilateralEdge₁_eq_e1, toEuclideanLin_triJacobian_self ω x he1]
    · refine ⟨x + ⟨planeMul tau e1, planeMul_mem_triangularLattice_of_mem
        tau_mem_triangularLattice e1_mem_triangularLattice⟩, x, ?_, ?_⟩
      · simp [isBond_iff]
      · simp only [Matrix.equilateralEdge_one, equilateralEdge₂_eq_tau]
        conv_lhs => rw [(planeMul_e1 tau).symm]
        exact toEuclideanLin_triJacobian_tau_mul ω x he1
    · refine ⟨x + ⟨e1, e1_mem_triangularLattice⟩,
        x + ⟨planeMul tau e1, planeMul_mem_triangularLattice_of_mem
          tau_mem_triangularLattice e1_mem_triangularLattice⟩, ?_, ?_⟩
      · rw [isBond_iff]
        change ‖((x : Plane) + e1) - ((x : Plane) + planeMul tau e1)‖ = 1
        rw [planeMul_e1, add_sub_add_left_eq_sub, ← e3_def, norm_e3]
      · simp only [Matrix.equilateralEdge_two, equilateralEdge₃_eq_e3, e3_def]
        rw [show e1 - tau = e1 - planeMul tau e1 by rw [planeMul_e1]]
        exact toEuclideanLin_triJacobian_sub ω x he1
  · rcases hi with rfl | rfl | rfl
    · refine ⟨x + ⟨tau, tau_mem_triangularLattice⟩,
        x + ⟨planeMul tau tau, planeMul_mem_triangularLattice_of_mem
          tau_mem_triangularLattice tau_mem_triangularLattice⟩, ?_, ?_⟩
      · rw [isBond_iff]
        change ‖((x : Plane) + tau) - ((x : Plane) + planeMul tau tau)‖ = 1
        rw [planeMul_tau_tau, add_sub_add_left_eq_sub, sub_sub_cancel, norm_e1]
      · simp only [Matrix.equilateralEdge_zero, equilateralEdge₁_eq_e1]
        rw [show e1 = tau - planeMul tau tau by rw [planeMul_tau_tau]; abel]
        exact toEuclideanLin_triJacobian_sub ω x htau
    · refine ⟨x + ⟨tau, tau_mem_triangularLattice⟩, x, ?_, ?_⟩
      · simp [isBond_iff]
      · simp [equilateralEdge₂_eq_tau, toEuclideanLin_triJacobian_self ω x htau]
    · refine ⟨x, x + ⟨planeMul tau tau, planeMul_mem_triangularLattice_of_mem
        tau_mem_triangularLattice tau_mem_triangularLattice⟩, ?_, ?_⟩
      · rw [isBond_iff]
        change ‖(x : Plane) - ((x : Plane) + planeMul tau tau)‖ = 1
        rw [planeMul_tau_tau_eq_neg_e3, sub_add_cancel_left, neg_neg, norm_e3]
      · simp only [Matrix.equilateralEdge_two, equilateralEdge₃_eq_e3]
        rw [show e3 = -planeMul tau tau by rw [planeMul_tau_tau_eq_neg_e3, neg_neg],
          map_neg, toEuclideanLin_triJacobian_tau_mul ω x htau, neg_sub]

/-- Under condition `(Ω1)` (`1 < ‖ω x - ω y‖ < 1 + ε` on bonds), all three equilateral edge
images of `triJacobianSet ω T` (`T ∈ allTriangles`) have norm in `(1, 1 + ε)`. -/
theorem norm_toEuclideanLin_triJacobianSet_equilateralEdge_mem_Ioo {ε : ℝ} {ω : Config}
    (hbond : ∀ x y : triangularLattice, IsBond x y → 1 < ‖ω x - ω y‖ ∧ ‖ω x - ω y‖ < 1 + ε)
    {T : Set Plane} (hT : T ∈ allTriangles) (i : Fin 3) :
    1 < ‖Matrix.toEuclideanLin (triJacobianSet ω T) (Matrix.equilateralEdge i)‖ ∧
      ‖Matrix.toEuclideanLin (triJacobianSet ω T) (Matrix.equilateralEdge i)‖ < 1 + ε := by
  obtain ⟨u, v, huv, heq⟩ := exists_isBond_toEuclideanLin_triJacobianSet_equilateralEdge ω hT i
  rw [heq]
  exact hbond u v huv

/-- Heron area identity on `triJacobianSet ω T` (`T ∈ allTriangles`) along the three unit
equilateral edge vectors `e1`, `tau`, and `e3`. -/
theorem abs_det_triJacobianSet_mul_area_eq_heronArea_equilateral {T : Set Plane}
    (hT : T ∈ allTriangles) (ω : Config) :
    |(triJacobianSet ω T).det| * (√3 / 4) =
      heronArea ‖Matrix.toEuclideanLin (triJacobianSet ω T) e1‖
        ‖Matrix.toEuclideanLin (triJacobianSet ω T) tau‖
        ‖Matrix.toEuclideanLin (triJacobianSet ω T) e3‖ := by
  rcases (mem_allTriangles_iff T).mp hT with ⟨x, z, hz, rfl⟩
  rw [triJacobianSet_openTriangle ω x hz]
  set A := triJacobian ω x z
  set u := Matrix.toEuclideanLin A e1
  set v := Matrix.toEuclideanLin A tau
  have he3 : Matrix.toEuclideanLin A e3 = u - v := by rw [e3_def, map_sub]
  rw [he3, heronArea_eq_half_abs_det u v]
  have hcross : u 0 * v 1 - u 1 * v 0 = A.det * (√3 / 2) := by
    have hu0 : u 0 = A 0 0 := by
      change (A *ᵥ e1.ofLp) 0 = _; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hu1 : u 1 = A 1 0 := by
      change (A *ᵥ e1.ofLp) 1 = _; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hv0 : v 0 = A 0 0 * (1 / 2) + A 0 1 * (√3 / 2) := by
      change (A *ᵥ tau.ofLp) 0 = _; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hv1 : v 1 = A 1 0 * (1 / 2) + A 1 1 * (√3 / 2) := by
      change (A *ᵥ tau.ofLp) 1 = _; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hu0, hu1, hv0, hv1, Matrix.det_fin_two]
    ring
  rw [hcross, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ √3 / 2)]
  ring

/-- Local equilateral-triangle `SO(2)` distance bound in `sup` form on `triJacobianSet ω T`
(`T ∈ allTriangles`) under `ε ≤ 1`, bond bounds `(Ω1)`, and positive orientation `(Ω3)`. -/
theorem distSpecialOrthogonal_triJacobianSet_sq_le_sup {ε : ℝ} (hε1 : ε ≤ 1) {ω : Config}
    (hbond : ∀ x y : triangularLattice, IsBond x y → 1 < ‖ω x - ω y‖ ∧ ‖ω x - ω y‖ < 1 + ε)
    (hdet : ∀ x : triangularLattice, ∀ z ∈ ({e1, tau} : Set Plane), 0 < (triJacobian ω x z).det)
    {T : Set Plane} (hT : T ∈ allTriangles) :
    (Matrix.distSpecialOrthogonal (triJacobianSet ω T)) ^ 2 ≤
      58 * Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 3 ↦
        |‖Matrix.toEuclideanLin (triJacobianSet ω T) (Matrix.equilateralEdge i)‖ - 1| ^ 2) := by
  have hdetT : 0 ≤ (triJacobianSet ω T).det := by
    rcases (mem_allTriangles_iff T).mp hT with ⟨x, z, hz, rfl⟩
    rw [triJacobianSet_openTriangle ω x hz]
    exact (hdet x z hz).le
  refine Matrix.distSpecialOrthogonal_sq_le_fifty_eight_mul_equilateral hdetT fun i ↦ ?_
  obtain ⟨hl, hu⟩ := norm_toEuclideanLin_triJacobianSet_equilateralEdge_mem_Ioo hbond hT i
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Local equilateral-triangle `SO(2)` distance bound in sum-of-squares form on
`triJacobianSet ω T` (`T ∈ allTriangles`) under `ε ≤ 1`, bond bounds `(Ω1)`, and positive
orientation `(Ω3)` (Section 5, proof of `\label{sideeq}`). -/
theorem distSpecialOrthogonal_triJacobianSet_sq_le_sum {ε : ℝ} (hε1 : ε ≤ 1) {ω : Config}
    (hbond : ∀ x y : triangularLattice, IsBond x y → 1 < ‖ω x - ω y‖ ∧ ‖ω x - ω y‖ < 1 + ε)
    (hdet : ∀ x : triangularLattice, ∀ z ∈ ({e1, tau} : Set Plane), 0 < (triJacobian ω x z).det)
    {T : Set Plane} (hT : T ∈ allTriangles) :
    (Matrix.distSpecialOrthogonal (triJacobianSet ω T)) ^ 2 ≤
      58 * ∑ i : Fin 3,
        (‖Matrix.toEuclideanLin (triJacobianSet ω T) (Matrix.equilateralEdge i)‖ - 1) ^ 2 := by
  have hdetT : 0 ≤ (triJacobianSet ω T).det := by
    rcases (mem_allTriangles_iff T).mp hT with ⟨x, z, hz, rfl⟩
    rw [triJacobianSet_openTriangle ω x hz]
    exact (hdet x z hz).le
  refine Matrix.distSpecialOrthogonal_sq_le_fifty_eight_mul_sum_equilateral hdetT fun i ↦ ?_
  obtain ⟨hl, hu⟩ := norm_toEuclideanLin_triJacobianSet_equilateralEdge_mem_Ioo hbond hT i
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Deterministic `L²(U_N)` side-length rigidity bound: there
exists a universal constant `c > 0` independent of `N`, `l`, `ε`, and `ω` such that for all
`ε ∈ (0, 1]`, `N ≥ 1`, `l ∈ (1, 1 + ε)`, and `(N, l)`-periodic orientation-preserving
configurations `ω` with bond lengths in `(1, 1 + ε)`, `‖∇ω̂ - l • 1‖²_{L²(U_N)}` is bounded by
`c * ∑ b : BoxBond N, (‖boxBondDisp N hN ω b‖ - 1)²`. -/
theorem exists_pos_l2_grad_sub_smul_le_sum_boxBond :
    ∃ c > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (N : ℕ) (hN : 1 ≤ N) {l : ℝ}, 1 < l → l < 1 + ε →
      ∀ {ω : Config}, IsPeriodic N l ω →
        (∀ x y : triangularLattice, IsBond x y → 1 < ‖ω x - ω y‖ ∧ ‖ω x - ω y‖ < 1 + ε) →
        (∀ x : triangularLattice, ∀ z ∈ ({e1, tau} : Set Plane), 0 < (triJacobian ω x z).det) →
        (have : NeZero N := ⟨by omega⟩
         ∫ p in closedBoxHull N,
             ‖GeometricRigidity.fderivMatrix (fderiv ℝ (affineExt ω) p) - l • 1‖ ^ 2 ≤
           c * ∑ b : BoxBond N, (‖boxBondDisp N hN ω b‖ - 1) ^ 2) := by
  obtain ⟨C_fjm, hC_fjm_pos, hC_fjm⟩ := exists_uniform_geometricRigidity_openBoxDomain
  refine ⟨C_fjm ^ 2 * (58 * (√3 / 4)), by positivity, ?_⟩
  intro ε _ hε1 N hN l _ _ ω hω hbond hdet
  dsimp only
  let _ : NeZero N := ⟨by omega⟩
  have hw12 := memVectorW12_affineExt_openBoxDomain hN hω
  obtain ⟨R, _, hR_bound⟩ := (hC_fjm N hN).exists_integral_le hw12
  have hpyth := setIntegral_closedBoxHull_pythagoras hω R
  have hnonneg : 0 ≤ ∫ _p in closedBoxHull N, ‖(l • (1 : Matrix (Fin 2) (Fin 2) ℝ)) - R‖ ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hle_R :
      ∫ p in closedBoxHull N,
          ‖GeometricRigidity.fderivMatrix (fderiv ℝ (affineExt ω) p) - l • 1‖ ^ 2 ≤
        ∫ p in (openBoxDomain N : Set Plane),
          ‖GeometricRigidity.fderivMatrix (fderiv ℝ (affineExt ω) p) - R‖ ^ 2 := by
    rw [← setIntegral_closedBoxHull_fderivMatrix_eq_openBoxDomain N ω (F := fun X ↦ ‖X - R‖ ^ 2)]
    linarith
  have hbond_sum :
      ∑ T ∈ boxTriangles N, ∑ i : Fin 3,
          (‖Matrix.toEuclideanLin (triJacobianSet ω T) (Matrix.equilateralEdge i)‖ - 1) ^ 2 =
        ∑ b : BoxBond N, (‖boxBondDisp N hN ω b‖ - 1) ^ 2 :=
    sum_boxTriangles_equilateralEdge_sq_eq_sum_boxBond hN hω
  have hdist_le :
      ∫ p in (openBoxDomain N : Set Plane),
          (Matrix.distSpecialOrthogonal
            (GeometricRigidity.fderivMatrix (fderiv ℝ (affineExt ω) p))) ^ 2 ≤
        (58 * (√3 / 4)) * ∑ b : BoxBond N, (‖boxBondDisp N hN ω b‖ - 1) ^ 2 := by
    rw [setIntegral_openBoxDomain_distSpecialOrthogonal_sq N ω, ← hbond_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun T hT ↦ ?_
    have hloc := distSpecialOrthogonal_triJacobianSet_sq_le_sum hε1 hbond hdet
      (boxTriangles_subset_allTriangles N hT)
    calc (√3 / 4) * (Matrix.distSpecialOrthogonal (triJacobianSet ω T)) ^ 2
        ≤ (√3 / 4) * (58 * ∑ i : Fin 3,
            (‖Matrix.toEuclideanLin (triJacobianSet ω T) (Matrix.equilateralEdge i)‖ - 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hloc (by positivity)
      _ = 58 * (√3 / 4) * ∑ i : Fin 3,
            (‖Matrix.toEuclideanLin (triJacobianSet ω T) (Matrix.equilateralEdge i)‖ - 1) ^ 2 := by
          ring
  calc ∫ p in closedBoxHull N,
        ‖GeometricRigidity.fderivMatrix (fderiv ℝ (affineExt ω) p) - l • 1‖ ^ 2
      ≤ ∫ p in (openBoxDomain N : Set Plane),
          ‖GeometricRigidity.fderivMatrix (fderiv ℝ (affineExt ω) p) - R‖ ^ 2 := hle_R
    _ ≤ C_fjm ^ 2 * ∫ p in (openBoxDomain N : Set Plane),
          (Matrix.distSpecialOrthogonal
            (GeometricRigidity.fderivMatrix (fderiv ℝ (affineExt ω) p))) ^ 2 :=
        hR_bound
    _ ≤ C_fjm ^ 2 * ((58 * (√3 / 4)) * ∑ b : BoxBond N, (‖boxBondDisp N hN ω b‖ - 1) ^ 2) :=
        mul_le_mul_of_nonneg_left hdist_le (sq_nonneg C_fjm)
    _ = C_fjm ^ 2 * (58 * (√3 / 4)) * ∑ b : BoxBond N, (‖boxBondDisp N hN ω b‖ - 1) ^ 2 := by
        ring

/-- Uniform Frobenius norm bound on `triJacobianSet ω T` (`T ∈ allTriangles`) whenever every bond
displacement `ω x - ω y` (`IsBond x y`) has norm at most `B ≥ 0` (Section 5). -/
theorem norm_triJacobianSet_le_of_bond_bound {B : ℝ} (hB : 0 ≤ B) {ω : Config}
    (hbond : ∀ x y : triangularLattice, IsBond x y → ‖ω x - ω y‖ ≤ B)
    {T : Set Plane} (hT : T ∈ allTriangles) :
    ‖triJacobianSet ω T‖ ≤ 4 * B := by
  set A := triJacobianSet ω T
  have hedge : ∀ i : Fin 3,
      ‖Matrix.toEuclideanLin A (Matrix.equilateralEdge i)‖ ^ 2 ≤ B ^ 2 := fun i ↦ by
    obtain ⟨u, v, huv, heq⟩ := exists_isBond_toEuclideanLin_triJacobianSet_equilateralEdge ω hT i
    rw [heq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbond u v huv) 2
  have h0 := hedge 0
  have h1 := hedge 1
  have h2 := hedge 2
  simp only [Matrix.equilateralEdge_zero, Matrix.equilateralEdge_one,
    Matrix.equilateralEdge_two, equilateralEdge₁_eq_e1, equilateralEdge₂_eq_tau,
    equilateralEdge₃_eq_e3] at h0 h1 h2
  have he1_sq : ‖Matrix.toEuclideanLin A e1‖ ^ 2 = A 0 0 ^ 2 + A 1 0 ^ 2 := by
    rw [plane_norm_sq]
    change (A *ᵥ e1.ofLp) 0 ^ 2 + (A *ᵥ e1.ofLp) 1 ^ 2 = _
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have htau_sq : ‖Matrix.toEuclideanLin A tau‖ ^ 2 =
      (A 0 0 * (1 / 2) + A 0 1 * (√3 / 2)) ^ 2 +
        (A 1 0 * (1 / 2) + A 1 1 * (√3 / 2)) ^ 2 := by
    rw [plane_norm_sq]
    change (A *ᵥ tau.ofLp) 0 ^ 2 + (A *ᵥ tau.ofLp) 1 ^ 2 = _
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have he3_sq : ‖Matrix.toEuclideanLin A e3‖ ^ 2 =
      (A 0 0 * (1 / 2) - A 0 1 * (√3 / 2)) ^ 2 +
        (A 1 0 * (1 / 2) - A 1 1 * (√3 / 2)) ^ 2 := by
    rw [plane_norm_sq]
    change (A *ᵥ e3.ofLp) 0 ^ 2 + (A *ᵥ e3.ofLp) 1 ^ 2 = _
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, e3_zero, e3_one]
    ring
  have hid : ‖A‖ ^ 2 =
      (2 / 3) * (‖Matrix.toEuclideanLin A e1‖ ^ 2 +
        ‖Matrix.toEuclideanLin A tau‖ ^ 2 + ‖Matrix.toEuclideanLin A e3‖ ^ 2) := by
    have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    rw [Matrix.frobenius_norm_sq_fin_two, he1_sq, htau_sq, he3_sq]
    nlinarith
  refine (sq_le_sq₀ (norm_nonneg A) (mul_nonneg (by norm_num) hB)).mp ?_
  nlinarith

end Papers.arxiv_1311_5523

end
