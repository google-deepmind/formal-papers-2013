module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexisz Tamás Gaál, "Long range order in a hard disk model in statistical mechanics",
arXiv:1311.5523 (v1), https://arxiv.org/abs/1311.5523, DOI: 10.1214/ECP.v19-3047.
Original paper copyright (c) 2013 Alexisz Tamás Gaál, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Configuration Space of the Hard Disk Model

This module formalizes Section 2 ("Configuration space") of arXiv:1311.5523v1: the Euclidean
plane with complex-planar multiplication, the standard triangular lattice `I = ℤ + τ ℤ`, box
representatives `I_N`, unit-distance bonds `E` and periodic bond classes `E_N = E / ~_N`,
open and closed lattice triangles `△_{x, z}`, triangle families `T` and `T_N`, the convex-hull
domain `U_N` and its interior, and periodic point configurations `Ω^{per}_{N, l}`.

## Main declarations

- `Plane`, `mkPlane`, `planeMul`: Euclidean
  plane `EuclideanSpace ℝ (Fin 2)` and complex-planar multiplication `(x, y) ↦ x + i y`.
- `e1`, `tau`, `e3`,
  `latticeCoordEquiv`: triangular lattice basis vectors and `Plane ≃L[ℝ] ℝ × ℝ`.
- `latticePt`, `triangularLattice`,
  `latticeCoordInt`: standard triangular lattice `I = ℤ + τ ℤ` and `I ≃ ℤ × ℤ`.
- `boxLattice`, `modBoxLattice`,
  `divBoxLattice`: box representatives `I_N` and Euclidean division modulo `N I`.
- `IsBond`, `unitBondDirs`, `Bond`,
  `bondSetoid`, `BoxBond`, `boxBondEquiv`:
  unit lattice bonds `E`, the six unit bond directions, and quotient bonds `E_N = E / ~_N`.
- `openTriangle`, `closedTriangle`,
  `triangleCorners`, `allTriangles`,
  `boxTriangles`: open/closed lattice triangles, `T`, and `T_N`.
- `closedBoxHull`, `openBoxDomain`: convex hull `U_N` and its
  open parallelogram interior.
- `Config`, `BoxConfig`, `IsPeriodic`,
  `periodicExtend`, `periodicConfigEquiv`,
  `scaledStandardConfig`: point configurations and periodic boundary conditions.

## Source correspondence

Corresponds to Section 2 of arXiv:1311.5523v1.
-/

@[expose] public section

open MeasureTheory Set
open scoped Pointwise

namespace Papers.arxiv_1311_5523

/-! ### Plane coordinates, basis vectors, and complex-planar multiplication -/

/-- The Euclidean plane `ℝ²` equipped with the standard `L²` inner product and norm. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Construct a point `(x, y)` in `Plane`. -/
noncomputable def mkPlane (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

/-- Definitional unfolding of `mkPlane`. -/
theorem mkPlane_def (x y : ℝ) : mkPlane x y = WithLp.toLp 2 ![x, y] := by rfl
@[simp, grind =] theorem mkPlane_apply_zero (x y : ℝ) : mkPlane x y 0 = x := by rfl
@[simp, grind =] theorem mkPlane_apply_one (x y : ℝ) : mkPlane x y 1 = y := by rfl
@[simp, grind =] theorem mkPlane_zero : mkPlane 0 0 = 0 := by ext i; fin_cases i <;> simp
@[simp, grind =] theorem mkPlane_eta (p : Plane) : mkPlane (p 0) (p 1) = p := by
  ext i; fin_cases i <;> simp
@[simp, grind =] theorem mkPlane_add (x₁ y₁ x₂ y₂ : ℝ) :
    mkPlane (x₁ + x₂) (y₁ + y₂) = mkPlane x₁ y₁ + mkPlane x₂ y₂ := by ext i; fin_cases i <;> simp
@[simp, grind =] theorem mkPlane_sub (x₁ y₁ x₂ y₂ : ℝ) :
    mkPlane (x₁ - x₂) (y₁ - y₂) = mkPlane x₁ y₁ - mkPlane x₂ y₂ := by ext i; fin_cases i <;> simp
@[simp, grind =] theorem mkPlane_neg (x y : ℝ) :
    mkPlane (-x) (-y) = -mkPlane x y := by ext i; fin_cases i <;> simp
@[simp, grind =] theorem mkPlane_smul (c x y : ℝ) :
    mkPlane (c * x) (c * y) = c • mkPlane x y := by ext i; fin_cases i <;> simp

/-- Coordinate extensionality for `Plane`. -/
theorem plane_ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i; exacts [h0, h1]

/-- Squared Euclidean norm on `Plane` in terms of coordinates. -/
theorem plane_norm_sq (p : Plane) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- Euclidean inner product on `Plane` in terms of coordinates. -/
theorem plane_inner (p q : Plane) : @inner ℝ Plane _ p q = p 0 * q 0 + p 1 * q 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-- First standard lattice basis vector `e₁ = (1, 0)`. -/
noncomputable def e1 : Plane := mkPlane 1 0
/-- Definitional unfolding of `e1`. -/
theorem e1_def : e1 = mkPlane 1 0 := by rfl
@[simp, grind =] theorem e1_zero : e1 0 = 1 := by rfl
@[simp, grind =] theorem e1_one : e1 1 = 0 := by rfl

/-- Second triangular lattice basis vector `τ = (1/2, √3/2) = e^{iπ/3}`. -/
noncomputable def tau : Plane := mkPlane (1 / 2) (√3 / 2)
/-- Definitional unfolding of `tau`. -/
theorem tau_def : tau = mkPlane (1 / 2) (√3 / 2) := by rfl
@[simp, grind =] theorem tau_zero : tau 0 = 1 / 2 := by rfl
@[simp, grind =] theorem tau_one : tau 1 = √3 / 2 := by rfl

/-- Third unit edge vector `e₃ = e₁ - τ = (1/2, -√3/2)` of the standard triangular lattice. -/
noncomputable def e3 : Plane := e1 - tau
/-- Definitional unfolding of `e3`. -/
theorem e3_def : e3 = e1 - tau := by rfl
@[simp, grind =] theorem e3_zero : e3 0 = 1 / 2 := by rw [e3_def]; simp; norm_num
@[simp, grind =] theorem e3_one : e3 1 = -(√3 / 2) := by rw [e3_def]; simp

@[simp, grind =] theorem norm_e1 : ‖e1‖ = 1 := by
  have : ‖e1‖ ^ 2 = 1 := by rw [plane_norm_sq]; simp
  nlinarith [norm_nonneg e1]

@[simp, grind =] theorem norm_tau : ‖tau‖ = 1 := by
  have : ‖tau‖ ^ 2 = 1 := by
    rw [plane_norm_sq]; simp only [tau_zero, tau_one]
    have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3); nlinarith
  nlinarith [norm_nonneg tau]

@[simp, grind =] theorem norm_e3 : ‖e3‖ = 1 := by
  have : ‖e3‖ ^ 2 = 1 := by
    rw [plane_norm_sq]; simp only [e3_zero, e3_one]
    have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3); nlinarith
  nlinarith [norm_nonneg e3]

@[simp, grind =] theorem inner_e1_tau : @inner ℝ Plane _ e1 tau = 1 / 2 := by rw [plane_inner]; simp
/-- Cross-product determinant `e₁ 0 * τ 1 - e₁ 1 * τ 0 = √3 / 2`. -/
@[grind =] theorem det_e1_tau : e1 0 * tau 1 - e1 1 * tau 0 = √3 / 2 := by simp

/-- Complex-planar multiplication on `Plane` corresponding to `(x, y) ↦ x + i y`. -/
noncomputable def planeMul (u v : Plane) : Plane :=
  mkPlane (u 0 * v 0 - u 1 * v 1) (u 0 * v 1 + u 1 * v 0)

/-- Definitional unfolding of `planeMul`. -/
theorem planeMul_def (u v : Plane) :
    planeMul u v = mkPlane (u 0 * v 0 - u 1 * v 1) (u 0 * v 1 + u 1 * v 0) := by rfl
@[simp, grind =] theorem planeMul_apply_zero (u v : Plane) :
    planeMul u v 0 = u 0 * v 0 - u 1 * v 1 := by rfl
@[simp, grind =] theorem planeMul_apply_one (u v : Plane) :
    planeMul u v 1 = u 0 * v 1 + u 1 * v 0 := by rfl

/-- `planeMul` is commutative. -/
theorem planeMul_comm (u v : Plane) : planeMul u v = planeMul v u := by
  apply plane_ext <;> simp <;> ring

@[simp, grind =] theorem planeMul_add (u v w : Plane) :
    planeMul u (v + w) = planeMul u v + planeMul u w := by apply plane_ext <;> simp <;> ring
@[simp, grind =] theorem add_planeMul (u v w : Plane) :
    planeMul (u + v) w = planeMul u w + planeMul v w := by apply plane_ext <;> simp <;> ring
@[simp, grind =] theorem planeMul_smul (c : ℝ) (u v : Plane) :
    planeMul u (c • v) = c • planeMul u v := by apply plane_ext <;> simp <;> ring
@[simp, grind =] theorem smul_planeMul (c : ℝ) (u v : Plane) :
    planeMul (c • u) v = c • planeMul u v := by apply plane_ext <;> simp <;> ring
@[simp, grind =] theorem e1_planeMul (v : Plane) : planeMul e1 v = v := by apply plane_ext <;> simp
@[simp, grind =] theorem planeMul_e1 (v : Plane) : planeMul v e1 = v := by apply plane_ext <;> simp

@[simp, grind =] theorem planeMul_tau_tau : planeMul tau tau = tau - e1 := by
  have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  apply plane_ext
  · simp only [planeMul_apply_zero, tau_zero, tau_one, PiLp.sub_apply, e1_zero]; nlinarith
  · simp only [planeMul_apply_one, tau_zero, tau_one, PiLp.sub_apply, e1_one]; ring

/-- Cyclotomic identity `τ² = -e₃`. -/
theorem planeMul_tau_tau_eq_neg_e3 : planeMul tau tau = -e3 := by
  rw [planeMul_tau_tau, e3_def, neg_sub]

@[simp, grind =] theorem norm_planeMul (u v : Plane) : ‖planeMul u v‖ = ‖u‖ * ‖v‖ := by
  have : ‖planeMul u v‖ ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    rw [plane_norm_sq, mul_pow, plane_norm_sq, plane_norm_sq]
    simp only [planeMul_apply_zero, planeMul_apply_one]; ring
  nlinarith [norm_nonneg (planeMul u v), mul_nonneg (norm_nonneg u) (norm_nonneg v)]

/-- Linear isometry equivalence `v ↦ planeMul z v` for any unit vector `z ∈ Plane`. -/
noncomputable def planeMulIsometryEquiv {z : Plane} (hz : ‖z‖ = 1) : Plane ≃ₗᵢ[ℝ] Plane where
  toFun := planeMul z
  map_add' := planeMul_add z
  map_smul' c v := planeMul_smul c z v
  invFun := planeMul (mkPlane (z 0) (-z 1))
  left_inv v := by
    have hsq : z 0 ^ 2 + z 1 ^ 2 = 1 := by rw [← plane_norm_sq, hz, one_pow]
    apply plane_ext <;> simp only [planeMul_apply_zero, planeMul_apply_one, mkPlane_apply_zero,
      mkPlane_apply_one]
    · linear_combination v 0 * hsq
    · linear_combination v 1 * hsq
  right_inv v := by
    have hsq : z 0 ^ 2 + z 1 ^ 2 = 1 := by rw [← plane_norm_sq, hz, one_pow]
    apply plane_ext <;> simp only [planeMul_apply_zero, planeMul_apply_one, mkPlane_apply_zero,
      mkPlane_apply_one]
    · linear_combination v 0 * hsq
    · linear_combination v 1 * hsq
  norm_map' v := by change ‖planeMul z v‖ = ‖v‖; rw [norm_planeMul, hz, one_mul]

@[simp, grind =] theorem planeMulIsometryEquiv_apply {z : Plane} (hz : ‖z‖ = 1) (v : Plane) :
    planeMulIsometryEquiv hz v = planeMul z v := by rfl

/-! ### Continuous linear equivalence with triangular lattice coordinates -/

/-- Continuous linear equivalence between `Plane` and triangular lattice coordinates `ℝ × ℝ`,
mapping `a • e₁ + b • τ` to `(a, b)`. -/
noncomputable def latticeCoordEquiv : Plane ≃L[ℝ] ℝ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ (p 0 - p 1 / √3, 2 * p 1 / √3)
      map_add' := fun p q ↦ by ext <;> simp <;> ring
      map_smul' := fun c p ↦ by ext <;> simp <;> ring
      invFun := fun ab ↦ ab.1 • e1 + ab.2 • tau
      left_inv := fun p ↦ by
        have h3 : √3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
        apply plane_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e1_zero,
          e1_one, tau_zero, tau_one] <;> field_simp [h3] <;> ring
      right_inv := fun ab ↦ by
        have h3 : √3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
        ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e1_zero, e1_one,
          tau_zero, tau_one] <;> field_simp [h3] <;> ring }

/-- Definitional unfolding of `latticeCoordEquiv`. -/
theorem latticeCoordEquiv_def (p : Plane) :
    latticeCoordEquiv p = (p 0 - p 1 / √3, 2 * p 1 / √3) := by rfl
/-- Evaluation of `latticeCoordEquiv` on a planar vector `p`. -/
theorem latticeCoordEquiv_apply (p : Plane) :
    latticeCoordEquiv p = (p 0 - p 1 / √3, 2 * p 1 / √3) := by rfl
@[simp, grind =] theorem latticeCoordEquiv_symm_apply (ab : ℝ × ℝ) :
    latticeCoordEquiv.symm ab = ab.1 • e1 + ab.2 • tau := by rfl
@[simp, grind =] theorem latticeCoordEquiv_e1 : latticeCoordEquiv e1 = (1, 0) := by
  simp [latticeCoordEquiv_def]
@[simp, grind =] theorem latticeCoordEquiv_tau : latticeCoordEquiv tau = (0, 1) := by
  have h3 : √3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  rw [latticeCoordEquiv_def]; ext; · simp; field_simp [h3]; ring
  · simp; field_simp [h3]
@[simp, grind =] theorem latticeCoordEquiv_e3 : latticeCoordEquiv e3 = (1, -1) := by
  rw [e3_def, map_sub, latticeCoordEquiv_e1, latticeCoordEquiv_tau]; ext <;> norm_num

/-- Explicit coordinate formula for `latticeCoordEquiv.symm`. -/
theorem latticeCoordEquiv_symm_eq_mkPlane (ab : ℝ × ℝ) :
    latticeCoordEquiv.symm ab = mkPlane (ab.1 + ab.2 / 2) (ab.2 * (√3 / 2)) := by
  apply plane_ext; · simp; ring
  · simp

/-- Linear map matrix sending `(x, y)` to `x • e₁ + y • τ`. -/
noncomputable def shearMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => 1 / 2 | 1, 0 => 0 | 1, 1 => √3 / 2

/-- Definitional unfolding of `shearMatrix`. -/
theorem shearMatrix_def :
    shearMatrix = Matrix.of fun i j ↦
      match i, j with | 0, 0 => 1 | 0, 1 => 1 / 2 | 1, 0 => 0 | 1, 1 => √3 / 2 := by rfl
@[simp, grind =] theorem det_shearMatrix : shearMatrix.det = √3 / 2 := by
  rw [Matrix.det_fin_two, shearMatrix_def]; simp

/-- `shearMatrix` maps `mkPlane a b` to `latticeCoordEquiv.symm (a, b)`. -/
theorem toEuclideanLin_shearMatrix_mkPlane (a b : ℝ) :
    Matrix.toEuclideanLin shearMatrix (mkPlane a b) = latticeCoordEquiv.symm (a, b) := by
  apply plane_ext <;>
    · simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, shearMatrix_def]
      ring

private lemma measurePreserving_image_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hmp : MeasurePreserving f μ ν)
    (hemb : MeasurableEmbedding f) (s : Set α) : ν (f '' s) = μ s := by
  rw [← hmp.map_eq, hemb.map_apply, preimage_image_eq _ hemb.injective]

/-- Volume scaling of `latticeCoordEquiv.symm` on any set `s ⊆ ℝ × ℝ`. -/
theorem abs_det_latticeCoordEquiv_symm (s : Set (ℝ × ℝ)) :
    volume (latticeCoordEquiv.symm '' s) = ENNReal.ofReal (√3 / 2) * volume s := by
  let e : (ℝ × ℝ) ≃ᵐ Plane :=
    (MeasurableEquiv.finTwoArrow.symm).trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have happ (ab : ℝ × ℝ) : e ab = mkPlane ab.1 ab.2 := by apply plane_ext <;> simp [e]
  have himg : latticeCoordEquiv.symm '' s = Matrix.toEuclideanLin shearMatrix '' (e '' s) := by
    rw [← image_image]; ext p; simp [happ, toEuclideanLin_shearMatrix_mkPlane]
  have hmp : MeasurePreserving e volume volume :=
    ((volume_preserving_finTwoArrow ℝ).symm).trans (PiLp.volume_preserving_toLp (Fin 2))
  have hdet : LinearMap.det (Matrix.toEuclideanLin shearMatrix) = √3 / 2 := by
    rw [LinearMap.det_toLpLin, det_shearMatrix]
  rw [himg, volume.addHaar_image_linearMap, hdet, abs_of_nonneg (by positivity),
    measurePreserving_image_eq hmp e.measurableEmbedding]

/-! ### Standard triangular lattice `I = ℤ + τ ℤ` -/

/-- Lattice point `a • e₁ + b • τ ∈ Plane` for `(a, b) ∈ ℤ × ℤ`. -/
noncomputable def latticePt (a b : ℤ) : Plane := (a : ℝ) • e1 + (b : ℝ) • tau
/-- Definitional unfolding of `latticePt`. -/
theorem latticePt_def (a b : ℤ) : latticePt a b = (a : ℝ) • e1 + (b : ℝ) • tau := by rfl
/-- `latticeCoordEquiv.symm` sends integer coordinates `(a, b)` to `latticePt a b`. -/
@[grind =] theorem latticeCoordEquiv_symm_intCast (a b : ℤ) :
    latticeCoordEquiv.symm ((a : ℝ), (b : ℝ)) = latticePt a b := by rfl
@[simp, grind =] theorem latticeCoordEquiv_latticePt (a b : ℤ) :
    latticeCoordEquiv (latticePt a b) = ((a : ℝ), (b : ℝ)) :=
  latticeCoordEquiv.apply_symm_apply ((a : ℝ), (b : ℝ))
@[simp, grind =] theorem latticePt_zero : latticePt 0 0 = 0 := by simp [latticePt_def]

/-- `latticePt` preserves addition. -/
theorem latticePt_add (a₁ b₁ a₂ b₂ : ℤ) :
    latticePt (a₁ + a₂) (b₁ + b₂) = latticePt a₁ b₁ + latticePt a₂ b₂ := by
  simp only [latticePt_def, Int.cast_add, add_smul]; abel

/-- `latticePt` preserves subtraction. -/
theorem latticePt_sub (a₁ b₁ a₂ b₂ : ℤ) :
    latticePt (a₁ - a₂) (b₁ - b₂) = latticePt a₁ b₁ - latticePt a₂ b₂ := by
  simp only [latticePt_def, Int.cast_sub, sub_smul]; abel

/-- `latticePt` preserves negation. -/
theorem latticePt_neg (a b : ℤ) : latticePt (-a) (-b) = -latticePt a b := by
  simp only [latticePt_def, Int.cast_neg, neg_smul, neg_add_rev]; abel

/-- `latticePt` commutes with `ℕ`-scalar multiplication. -/
theorem latticePt_nsmul (n : ℕ) (a b : ℤ) :
    latticePt (n * a) (n * b) = n • latticePt a b := by
  simp only [latticePt_def, Int.cast_mul, Int.cast_natCast, smul_add, mul_smul,
    Nat.cast_smul_eq_nsmul]

/-- `latticePt` is injective in its two integer coordinates. -/
theorem latticePt_inj {a₁ b₁ a₂ b₂ : ℤ} :
    latticePt a₁ b₁ = latticePt a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨fun h ↦ by have h' := congrArg latticeCoordEquiv h; simpa [Prod.mk.injEq] using h',
    fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩

/-- The standard triangular lattice `I = ℤ + τ ℤ` as an additive subgroup of `Plane`. -/
noncomputable def triangularLattice : AddSubgroup Plane where
  carrier := {p : Plane | ∃ a b : ℤ, p = latticePt a b}
  add_mem' := by rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩; exact ⟨_, _, (latticePt_add ..).symm⟩
  zero_mem' := ⟨0, 0, latticePt_zero.symm⟩
  neg_mem' := by rintro _ ⟨a, b, rfl⟩; exact ⟨-a, -b, (latticePt_neg a b).symm⟩

/-- Membership characterization for `triangularLattice`. -/
@[grind =] theorem mem_triangularLattice_iff (p : Plane) :
    p ∈ triangularLattice ↔ ∃ a b : ℤ, p = latticePt a b := Iff.rfl
@[simp] theorem latticePt_mem_triangularLattice (a b : ℤ) :
    latticePt a b ∈ triangularLattice := ⟨a, b, rfl⟩
@[simp] theorem e1_mem_triangularLattice : e1 ∈ triangularLattice := ⟨1, 0, by simp [latticePt_def]⟩
@[simp] theorem tau_mem_triangularLattice : tau ∈ triangularLattice :=
  ⟨0, 1, by simp [latticePt_def]⟩
@[simp] theorem e3_mem_triangularLattice : e3 ∈ triangularLattice :=
  ⟨1, -1, by simp [latticePt_def, e3_def, sub_eq_add_neg]⟩

/-- Construct an element of `triangularLattice` from integer coordinates `(a, b)`. -/
noncomputable def latticeElem (a b : ℤ) : triangularLattice :=
  ⟨latticePt a b, latticePt_mem_triangularLattice a b⟩

@[simp, grind =] theorem coe_latticeElem (a b : ℤ) :
    (latticeElem a b : Plane) = latticePt a b := by rfl

/-- `latticeElem` preserves addition. -/
theorem latticeElem_add (a₁ b₁ a₂ b₂ : ℤ) :
    latticeElem (a₁ + a₂) (b₁ + b₂) = latticeElem a₁ b₁ + latticeElem a₂ b₂ :=
  Subtype.ext (latticePt_add a₁ b₁ a₂ b₂)

/-- `latticeElem` preserves subtraction. -/
theorem latticeElem_sub (a₁ b₁ a₂ b₂ : ℤ) :
    latticeElem (a₁ - a₂) (b₁ - b₂) = latticeElem a₁ b₁ - latticeElem a₂ b₂ :=
  Subtype.ext (latticePt_sub a₁ b₁ a₂ b₂)

/-- Closure of `triangularLattice` under `ℕ`-scalar multiplication. -/
theorem nsmul_mem_triangularLattice (N : ℕ) {p : Plane} (hp : p ∈ triangularLattice) :
    N • p ∈ triangularLattice := triangularLattice.nsmul_mem hp N

/-- Closure of `triangularLattice` under `ℤ`-scalar multiplication. -/
theorem zsmul_mem_triangularLattice (k : ℤ) {p : Plane} (hp : p ∈ triangularLattice) :
    k • p ∈ triangularLattice := triangularLattice.zsmul_mem hp k

/-- `triangularLattice` is closed under complex-planar multiplication `planeMul`. -/
theorem planeMul_mem_triangularLattice_of_mem {u v : Plane}
    (hu : u ∈ triangularLattice) (hv : v ∈ triangularLattice) :
    planeMul u v ∈ triangularLattice := by
  rcases hu with ⟨a₁, b₁, rfl⟩; rcases hv with ⟨a₂, b₂, rfl⟩
  refine ⟨a₁ * a₂ - b₁ * b₂, a₁ * b₂ + b₁ * a₂ + b₁ * b₂, ?_⟩
  simp only [latticePt_def, add_planeMul, planeMul_add, smul_planeMul, planeMul_smul, e1_planeMul,
    planeMul_e1, planeMul_tau_tau, Int.cast_sub, Int.cast_add, Int.cast_mul]; module

/-- Closure of `triangularLattice` under `planeMul z` for `z ∈ {e1, tau}`. -/
theorem planeMul_mem_triangularLattice {z p : Plane}
    (hz : z ∈ ({e1, tau} : Set Plane)) (hp : p ∈ triangularLattice) :
    planeMul z p ∈ triangularLattice := by
  rcases hz with rfl | rfl
  · exact planeMul_mem_triangularLattice_of_mem e1_mem_triangularLattice hp
  · exact planeMul_mem_triangularLattice_of_mem tau_mem_triangularLattice hp

/-- Explicit integer coordinate equivalence `triangularLattice ≃ ℤ × ℤ`. -/
noncomputable def latticeCoordInt : triangularLattice ≃ ℤ × ℤ where
  toFun x := (⌊(latticeCoordEquiv (x : Plane)).1⌋, ⌊(latticeCoordEquiv (x : Plane)).2⌋)
  invFun ab := latticeElem ab.1 ab.2
  left_inv x := by rcases x.2 with ⟨a, b, hx⟩; ext1; simp [hx, latticeElem]
  right_inv ab := by simp [coe_latticeElem]

/-- Definitional unfolding of `latticeCoordInt`. -/
theorem latticeCoordInt_def (x : triangularLattice) :
    latticeCoordInt x =
      (⌊(latticeCoordEquiv (x : Plane)).1⌋, ⌊(latticeCoordEquiv (x : Plane)).2⌋) := by rfl
@[simp, grind =] theorem latticeCoordInt_symm_apply (ab : ℤ × ℤ) :
    latticeCoordInt.symm ab = latticeElem ab.1 ab.2 := by rfl
@[simp, grind =] theorem latticeCoordInt_latticeElem (a b : ℤ) :
    latticeCoordInt (latticeElem a b) = (a, b) := latticeCoordInt.apply_symm_apply (a, b)

/-- Every lattice point equals `latticePt` of its `latticeCoordInt` coordinates. -/
theorem coe_eq_latticePt_latticeCoordInt (x : triangularLattice) :
    (x : Plane) = latticePt (latticeCoordInt x).1 (latticeCoordInt x).2 :=
  congrArg Subtype.val (latticeCoordInt.symm_apply_apply x).symm

/-- Uniqueness of coordinates: `(x : Plane) = latticePt a b ↔ latticeCoordInt x = (a, b)`. -/
theorem coe_eq_latticePt_iff (x : triangularLattice) (a b : ℤ) :
    (x : Plane) = latticePt a b ↔ latticeCoordInt x = (a, b) := by
  rw [coe_eq_latticePt_latticeCoordInt x, latticePt_inj, Prod.ext_iff]

@[simp, grind =] theorem latticeCoordEquiv_coe_lattice (x : triangularLattice) :
    latticeCoordEquiv (x : Plane) =
      (((latticeCoordInt x).1 : ℝ), ((latticeCoordInt x).2 : ℝ)) := by
  conv_lhs => rw [coe_eq_latticePt_latticeCoordInt x]
  exact latticeCoordEquiv_latticePt _ _

@[simp, grind =] theorem latticeCoordInt_add (x y : triangularLattice) :
    latticeCoordInt (x + y) = latticeCoordInt x + latticeCoordInt y := by
  rw [← coe_eq_latticePt_iff, AddSubgroup.coe_add, coe_eq_latticePt_latticeCoordInt x,
    coe_eq_latticePt_latticeCoordInt y, ← latticePt_add]; rfl

@[simp, grind =] theorem latticeCoordInt_nsmul (n : ℕ) (x : triangularLattice) :
    latticeCoordInt (n • x) = n • latticeCoordInt x := by
  rw [← coe_eq_latticePt_iff, AddSubmonoidClass.coe_nsmul, coe_eq_latticePt_latticeCoordInt x,
    ← latticePt_nsmul]; rfl

/-- `triangularLattice` is countable. -/
instance instCountableTriangularLattice : Countable triangularLattice :=
  latticeCoordInt.injective.countable

/-! ### Box representatives `I_N` and Euclidean division modulo `N I` -/

/-- Fundamental box representatives `I_N = {a + b τ | a, b ∈ {0, ..., N - 1}}`. -/
noncomputable def boxLattice (N : ℕ) : Finset triangularLattice :=
  (Finset.range N ×ˢ Finset.range N).map
    ⟨fun ab : ℕ × ℕ ↦ latticeElem ab.1 ab.2, fun ab₁ ab₂ h ↦ by
      have h' := congrArg latticeCoordInt h
      simp only [latticeCoordInt_latticeElem, Prod.mk.injEq, Nat.cast_inj] at h'
      exact Prod.ext h'.1 h'.2⟩

@[simp, grind =] theorem mem_boxLattice_iff (N : ℕ) (x : triangularLattice) :
    x ∈ boxLattice N ↔ ∃ a b : ℕ, a < N ∧ b < N ∧ (x : Plane) = latticePt a b := by
  simp only [boxLattice, Finset.mem_map, Finset.mem_product, Finset.mem_range, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, b, ha, hb, congrArg Subtype.val h.symm⟩,
    fun ⟨a, b, ha, hb, hx⟩ ↦ ⟨a, b, ⟨ha, hb⟩, Subtype.ext hx.symm⟩⟩

/-- Membership in `boxLattice N` via integer lattice coordinates in `[0, N) × [0, N)`. -/
theorem mem_boxLattice_iff_coord (N : ℕ) (x : triangularLattice) :
    x ∈ boxLattice N ↔
      0 ≤ (latticeCoordInt x).1 ∧ (latticeCoordInt x).1 < N ∧
        0 ≤ (latticeCoordInt x).2 ∧ (latticeCoordInt x).2 < N := by
  rw [mem_boxLattice_iff]
  refine ⟨fun ⟨a, b, ha, hb, hx⟩ ↦ ?_, fun ⟨ha0, haN, hb0, hbN⟩ ↦
    ⟨(latticeCoordInt x).1.toNat, (latticeCoordInt x).2.toNat, by omega, by omega, ?_⟩⟩
  · rw [(coe_eq_latticePt_iff x a b).mp hx]
    exact ⟨Nat.cast_nonneg a, Nat.cast_lt.mpr ha, Nat.cast_nonneg b, Nat.cast_lt.mpr hb⟩
  · rw [coe_eq_latticePt_iff, Int.toNat_of_nonneg ha0, Int.toNat_of_nonneg hb0]

@[simp, grind =] theorem card_boxLattice (N : ℕ) : (boxLattice N).card = N ^ 2 := by
  simp [boxLattice, sq]

/-- `0` belongs to `boxLattice N` whenever `1 ≤ N`. -/
theorem zero_mem_boxLattice {N : ℕ} (hN : 1 ≤ N) : (0 : triangularLattice) ∈ boxLattice N :=
  (mem_boxLattice_iff N 0).mpr ⟨0, 0, by omega, by omega, by simp⟩

/-- Canonical representative of `x ∈ I` modulo `N I` in `boxLattice N` (`1 ≤ N`). -/
noncomputable def modBoxLattice (N : ℕ) (hN : 1 ≤ N) (x : triangularLattice) : boxLattice N :=
  ⟨latticeElem ((latticeCoordInt x).1 % (N : ℤ)) ((latticeCoordInt x).2 % (N : ℤ)), by
    have hNpos : (0 : ℤ) < N := by omega
    rw [mem_boxLattice_iff_coord, latticeCoordInt_latticeElem]
    exact ⟨Int.emod_nonneg _ hNpos.ne', Int.emod_lt_of_pos _ hNpos,
      Int.emod_nonneg _ hNpos.ne', Int.emod_lt_of_pos _ hNpos⟩⟩

/-- Quotient part `q ∈ I` in `x = r + N • q` (`r ∈ boxLattice N`). -/
noncomputable def divBoxLattice (N : ℕ) (x : triangularLattice) : triangularLattice :=
  latticeElem ((latticeCoordInt x).1 / (N : ℤ)) ((latticeCoordInt x).2 / (N : ℤ))

/-- Euclidean division identity `x = (modBoxLattice N hN x).1 + N • divBoxLattice N x`. -/
theorem eq_modBoxLattice_add_nsmul_divBoxLattice (N : ℕ) (hN : 1 ≤ N) (x : triangularLattice) :
    x = (modBoxLattice N hN x).1 + N • divBoxLattice N x := by
  apply latticeCoordInt.injective
  rw [latticeCoordInt_add, latticeCoordInt_nsmul]
  simp only [modBoxLattice, divBoxLattice, latticeCoordInt_latticeElem]
  ext <;> exact (Int.emod_add_mul_ediv _ _).symm

/-- Uniqueness of Euclidean division modulo `N I` with remainder in `boxLattice N`. -/
theorem eq_modBoxLattice_and_divBoxLattice {N : ℕ} (hN : 1 ≤ N) {x r q : triangularLattice}
    (hr : r ∈ boxLattice N) (hx : x = r + N • q) :
    r = (modBoxLattice N hN x).1 ∧ q = divBoxLattice N x := by
  have hNpos : (0 : ℤ) < N := by omega
  rcases (mem_boxLattice_iff_coord N r).mp hr with ⟨hr10, hr1N, hr20, hr2N⟩
  have hcoord : latticeCoordInt x =
      ((latticeCoordInt r).1 + N * (latticeCoordInt q).1,
        (latticeCoordInt r).2 + N * (latticeCoordInt q).2) := by
    rw [hx, latticeCoordInt_add, latticeCoordInt_nsmul]; rfl
  have h1 := congrArg Prod.fst hcoord; have h2 := congrArg Prod.snd hcoord
  constructor <;> apply latticeCoordInt.injective
  · simp only [modBoxLattice, latticeCoordInt_latticeElem, Prod.ext_iff, h1, h2]
    rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr10 hr1N,
      Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr20 hr2N]; exact ⟨rfl, rfl⟩
  · simp only [divBoxLattice, latticeCoordInt_latticeElem, Prod.ext_iff, h1, h2]
    rw [Int.add_mul_ediv_left _ _ hNpos.ne', Int.ediv_eq_zero_of_lt hr10 hr1N, zero_add,
      Int.add_mul_ediv_left _ _ hNpos.ne', Int.ediv_eq_zero_of_lt hr20 hr2N, zero_add]
    exact ⟨rfl, rfl⟩

@[simp, grind =] theorem coe_modBoxLattice_of_mem {N : ℕ} (hN : 1 ≤ N) {r : triangularLattice}
    (hr : r ∈ boxLattice N) : (modBoxLattice N hN r).1 = r :=
  ((eq_modBoxLattice_and_divBoxLattice hN hr (q := 0) (by simp)).1).symm
@[simp, grind =] theorem divBoxLattice_of_mem {N : ℕ} (hN : 1 ≤ N) {r : triangularLattice}
    (hr : r ∈ boxLattice N) : divBoxLattice N r = 0 :=
  ((eq_modBoxLattice_and_divBoxLattice hN hr (q := 0) (by simp)).2).symm
@[simp, grind =] theorem modBoxLattice_add_nsmul (N : ℕ) (hN : 1 ≤ N) (x y : triangularLattice) :
    modBoxLattice N hN (x + N • y) = modBoxLattice N hN x := by
  apply Subtype.ext
  have hd : x + N • y = (modBoxLattice N hN x).1 + N • (divBoxLattice N x + y) := by
    conv_lhs => rw [eq_modBoxLattice_add_nsmul_divBoxLattice N hN x]
    rw [smul_add, add_assoc]
  exact ((eq_modBoxLattice_and_divBoxLattice hN (modBoxLattice N hN x).2 hd).1).symm
@[simp, grind =] theorem divBoxLattice_add_nsmul (N : ℕ) (hN : 1 ≤ N) (x y : triangularLattice) :
    divBoxLattice N (x + N • y) = divBoxLattice N x + y := by
  have hd : x + N • y = (modBoxLattice N hN x).1 + N • (divBoxLattice N x + y) := by
    conv_lhs => rw [eq_modBoxLattice_add_nsmul_divBoxLattice N hN x]
    rw [smul_add, add_assoc]
  exact ((eq_modBoxLattice_and_divBoxLattice hN (modBoxLattice N hN x).2 hd).2).symm

/-! ### Unit bonds `E` and periodic bond classes `E_N = E / ~_N` -/

/-- Two lattice sites `x, y ∈ I` form a bond `(x, y) ∈ E` if `‖x - y‖ = 1`. -/
def IsBond (x y : triangularLattice) : Prop := ‖(x : Plane) - (y : Plane)‖ = 1
/-- Definitional unfolding of `IsBond`. -/
theorem isBond_def (x y : triangularLattice) :
    IsBond x y ↔ ‖(x : Plane) - (y : Plane)‖ = 1 := by rfl
@[simp, grind =] theorem isBond_iff (x y : triangularLattice) :
    IsBond x y ↔ ‖(x : Plane) - (y : Plane)‖ = 1 := by rfl

/-- Symmetry of `IsBond`. -/
theorem IsBond.symm {x y : triangularLattice} (h : IsBond x y) : IsBond y x := by
  rwa [isBond_iff, norm_sub_rev]

/-- Squared Euclidean norm of `latticePt a b` equals `a^2 + a * b + b^2`. -/
theorem norm_latticePt_sq (a b : ℤ) :
    ‖latticePt a b‖ ^ 2 = (a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 := by
  rw [← latticeCoordEquiv_symm_intCast, latticeCoordEquiv_symm_eq_mkPlane, plane_norm_sq]
  simp only [mkPlane_apply_zero, mkPlane_apply_one]
  have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3); nlinarith

/-- Classification of unit-norm points in `triangularLattice`. -/
theorem norm_latticePt_eq_one_iff (a b : ℤ) :
    ‖latticePt a b‖ = 1 ↔
      (a, b) = (1, 0) ∨ (a, b) = (-1, 0) ∨ (a, b) = (0, 1) ∨
        (a, b) = (0, -1) ∨ (a, b) = (1, -1) ∨ (a, b) = (-1, 1) := by
  have hsq : ‖latticePt a b‖ = 1 ↔ a ^ 2 + a * b + b ^ 2 = 1 :=
    ⟨fun h ↦ by
      have hR : (a : ℝ) ^ 2 + (a : ℝ) * (b : ℝ) + (b : ℝ) ^ 2 = 1 := by
        rw [← norm_latticePt_sq, h, one_pow]
      exact_mod_cast hR,
    fun h ↦ by
      have hR : ‖latticePt a b‖ ^ 2 = 1 := by rw [norm_latticePt_sq]; exact_mod_cast h
      nlinarith [norm_nonneg (latticePt a b)]⟩
  rw [hsq]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hb : -1 ≤ b ∧ b ≤ 1 := by
      have h4 : (2 * a + b) ^ 2 + 3 * b ^ 2 = 4 := by linear_combination 4 * h
      have := sq_nonneg (2 * a + b); constructor <;> nlinarith
    have ha : -1 ≤ a ∧ a ≤ 1 := by
      have h4 : (a + 2 * b) ^ 2 + 3 * a ^ 2 = 4 := by linear_combination 4 * h
      have := sq_nonneg (a + 2 * b); constructor <;> nlinarith
    simp only [Prod.mk.injEq]
    rcases (show a = -1 ∨ a = 0 ∨ a = 1 by omega) with rfl | rfl | rfl <;>
      rcases (show b = -1 ∨ b = 0 ∨ b = 1 by omega) with rfl | rfl | rfl <;> omega
  · rcases h with h | h | h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
      rcases h with ⟨rfl, rfl⟩ <;> norm_num

/-- The six unit bond directions `±e₁, ±τ, ±e₃` in `triangularLattice`. -/
noncomputable def unitBondDirs : Finset triangularLattice :=
  ({(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)} : Finset (ℤ × ℤ)).map
    latticeCoordInt.symm.toEmbedding

@[simp, grind =] theorem card_unitBondDirs : unitBondDirs.card = 6 := by
  rw [unitBondDirs, Finset.card_map]; decide
@[simp, grind =] theorem mem_unitBondDirs_iff (d : triangularLattice) :
    d ∈ unitBondDirs ↔ ‖(d : Plane)‖ = 1 := by
  rw [unitBondDirs, Finset.mem_map_equiv, coe_eq_latticePt_latticeCoordInt d,
    norm_latticePt_eq_one_iff]; simp

/-- The bond set `E = {(x, y) ∈ I × I | ‖x - y‖ = 1}`. -/
abbrev Bond := {p : triangularLattice × triangularLattice // IsBond p.1 p.2}

/-- Equivalence relation `~_N` on `Bond`. -/
def bondSetoid (N : ℕ) : Setoid Bond where
  r b₁ b₂ := ∃ q : triangularLattice, b₁.1.1 = b₂.1.1 + N • q ∧ b₁.1.2 = b₂.1.2 + N • q
  iseqv :=
    { refl := fun _ ↦ ⟨0, by simp, by simp⟩
      symm := fun ⟨q, h1, h2⟩ ↦
        ⟨-q, by rw [h1, smul_neg, add_neg_cancel_right],
          by rw [h2, smul_neg, add_neg_cancel_right]⟩
      trans := fun ⟨q₁, h1, h2⟩ ⟨q₂, k1, k2⟩ ↦
        ⟨q₂ + q₁, by rw [h1, k1, smul_add, add_assoc],
          by rw [h2, k2, smul_add, add_assoc]⟩ }

/-- Quotient bond set `E_N = E / ~_N`. -/
abbrev BoxBond (N : ℕ) := Quotient (bondSetoid N)

/-- Canonical equivalence `BoxBond N ≃ boxLattice N × unitBondDirs` (`1 ≤ N`). -/
noncomputable def boxBondEquiv (N : ℕ) (hN : 1 ≤ N) :
    BoxBond N ≃ boxLattice N × unitBondDirs where
  toFun := Quotient.lift
    (fun b : Bond ↦ (modBoxLattice N hN b.1.1,
      ⟨b.1.2 - b.1.1, by rw [mem_unitBondDirs_iff, AddSubgroup.coe_sub, norm_sub_rev]; exact b.2⟩))
    (fun _ _ ⟨q, h1, h2⟩ ↦ Prod.ext (by dsimp only; rw [h1, modBoxLattice_add_nsmul])
      (Subtype.ext (by dsimp only; rw [h1, h2]; abel)))
  invFun rd := Quotient.mk (bondSetoid N) ⟨(rd.1.1, rd.1.1 + rd.2.1), by
    rw [isBond_iff, AddSubgroup.coe_add, sub_add_cancel_left, norm_neg]
    exact (mem_unitBondDirs_iff rd.2.1).mp rd.2.2⟩
  left_inv := Quotient.ind fun b ↦ Quotient.sound <| by
    change ∃ q : triangularLattice, (modBoxLattice N hN b.1.1).1 = b.1.1 + N • q ∧
      (modBoxLattice N hN b.1.1).1 + (b.1.2 - b.1.1) = b.1.2 + N • q
    have hx := eq_modBoxLattice_add_nsmul_divBoxLattice N hN b.1.1
    refine ⟨-divBoxLattice N b.1.1, ?_, ?_⟩
    · calc (modBoxLattice N hN b.1.1).1
          = ((modBoxLattice N hN b.1.1).1 + N • divBoxLattice N b.1.1) +
              -(N • divBoxLattice N b.1.1) := by abel
        _ = b.1.1 + N • (-divBoxLattice N b.1.1) := by rw [← hx, smul_neg]
    · calc (modBoxLattice N hN b.1.1).1 + (b.1.2 - b.1.1)
          = ((modBoxLattice N hN b.1.1).1 + N • divBoxLattice N b.1.1) +
              (b.1.2 - b.1.1) + -(N • divBoxLattice N b.1.1) := by abel
        _ = b.1.1 + (b.1.2 - b.1.1) + -(N • divBoxLattice N b.1.1) := by rw [← hx]
        _ = b.1.2 + N • (-divBoxLattice N b.1.1) := by rw [smul_neg]; abel
  right_inv rd := Prod.ext (Subtype.ext (coe_modBoxLattice_of_mem hN rd.1.2))
    (Subtype.ext (add_sub_cancel_left rd.1.1 rd.2.1))

@[simp, grind =] theorem boxBondEquiv_mk (N : ℕ) (hN : 1 ≤ N) (b : Bond) :
    boxBondEquiv N hN (Quotient.mk (bondSetoid N) b) =
      (modBoxLattice N hN b.1.1,
        ⟨b.1.2 - b.1.1, by
          rw [mem_unitBondDirs_iff, AddSubgroup.coe_sub, norm_sub_rev]; exact b.2⟩) := by rfl

/-- `BoxBond N` is finite whenever `N ≠ 0`. -/
noncomputable instance instFintypeBoxBond (N : ℕ) [NeZero N] : Fintype (BoxBond N) :=
  Fintype.ofEquiv (boxLattice N × unitBondDirs)
    (boxBondEquiv N (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))).symm

@[simp] theorem card_boxBond (N : ℕ) [NeZero N] : Fintype.card (BoxBond N) = 6 * N ^ 2 := by
  rw [Fintype.card_congr (boxBondEquiv N (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))),
    Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, card_boxLattice, card_unitBondDirs]; ring

/-! ### Open and closed lattice triangles, `T`, `T_N`, and domain `U_N` -/

/-- Open lattice triangle `△_{x, z} = {x + s z + t (τ z) | 0 < s, 0 < t, s + t < 1}`. -/
def openTriangle (x : triangularLattice) (z : Plane) : Set Plane :=
  {p : Plane | ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t < 1 ∧
    p = (x : Plane) + s • z + t • planeMul tau z}

/-- Definitional unfolding of `openTriangle`. -/
theorem openTriangle_def (x : triangularLattice) (z : Plane) :
    openTriangle x z = {p : Plane | ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t < 1 ∧
      p = (x : Plane) + s • z + t • planeMul tau z} := by rfl
@[simp, grind =] theorem mem_openTriangle_iff (x : triangularLattice) (z p : Plane) :
    p ∈ openTriangle x z ↔
      ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t < 1 ∧ p = (x : Plane) + s • z + t • planeMul tau z :=
  Iff.rfl

/-- Closed lattice triangle `{x + s z + t (τ z) | 0 ≤ s, 0 ≤ t, s + t ≤ 1}`. -/
def closedTriangle (x : triangularLattice) (z : Plane) : Set Plane :=
  {p : Plane | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧
    p = (x : Plane) + s • z + t • planeMul tau z}

/-- Definitional unfolding of `closedTriangle`. -/
theorem closedTriangle_def (x : triangularLattice) (z : Plane) :
    closedTriangle x z = {p : Plane | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧
      p = (x : Plane) + s • z + t • planeMul tau z} := by rfl
@[simp, grind =] theorem mem_closedTriangle_iff (x : triangularLattice) (z p : Plane) :
    p ∈ closedTriangle x z ↔
      ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1 ∧ p = (x : Plane) + s • z + t • planeMul tau z :=
  Iff.rfl

/-- `openTriangle x z` is contained in `closedTriangle x z`. -/
theorem openTriangle_subset_closedTriangle (x : triangularLattice) (z : Plane) :
    openTriangle x z ⊆ closedTriangle x z :=
  fun _ ⟨s, t, hs, ht, hst, hp⟩ ↦ ⟨s, t, hs.le, ht.le, hst.le, hp⟩

/-- `openTriangle x z` is nonempty. -/
theorem openTriangle_nonempty (x : triangularLattice) (z : Plane) :
    (openTriangle x z).Nonempty :=
  ⟨(x : Plane) + (1 / 3 : ℝ) • z + (1 / 3 : ℝ) • planeMul tau z,
    1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, rfl⟩

private noncomputable def triRigidHomeomorph (x : Plane) {z : Plane} (hz : ‖z‖ = 1) :
    Plane ≃ₜ Plane := (planeMulIsometryEquiv hz).toHomeomorph.trans (Homeomorph.addLeft x)

private lemma norm_eq_one_of_mem_pair {z : Plane} (hz : z ∈ ({e1, tau} : Set Plane)) :
    ‖z‖ = 1 := by rcases hz with rfl | rfl; exacts [norm_e1, norm_tau]

private lemma openSimplex_isOpen :
    IsOpen {ab : ℝ × ℝ | 0 < ab.1 ∧ 0 < ab.2 ∧ ab.1 + ab.2 < 1} :=
  (isOpen_lt continuous_const continuous_fst).inter <|
    (isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const)

private lemma closure_openSimplex :
    closure {ab : ℝ × ℝ | 0 < ab.1 ∧ 0 < ab.2 ∧ ab.1 + ab.2 < 1} =
      {ab : ℝ × ℝ | 0 ≤ ab.1 ∧ 0 ≤ ab.2 ∧ ab.1 + ab.2 ≤ 1} := by
  refine Subset.antisymm (closure_minimal (fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1.le, h2.le, h3.le⟩)
    ((isClosed_le continuous_const continuous_fst).inter <|
      (isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))) ?_
  rintro ⟨s, t⟩ ⟨hs, ht, hst⟩; dsimp only at hs ht hst; rw [Metric.mem_closure_iff]; intro ε hε
  set δ := min (1 / 2 : ℝ) (ε / 4)
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
  have h1d : 0 ≤ 1 - δ := by have := min_le_left (1 / 2 : ℝ) (ε / 4); linarith
  have hδε : δ ≤ ε / 4 := min_le_right _ _
  refine ⟨((1 - δ) * s + δ / 3, (1 - δ) * t + δ / 3),
    ⟨by dsimp only; nlinarith, by dsimp only; nlinarith, ?_⟩, ?_⟩
  · dsimp only; have := mul_le_mul_of_nonneg_left hst h1d; linarith
  · rw [Prod.dist_eq, max_lt_iff]
    constructor <;> · rw [Real.dist_eq, abs_lt]; dsimp only; constructor <;> nlinarith

private lemma openTriangle_eq_image_homeomorph (x : triangularLattice) {z : Plane} (hz : ‖z‖ = 1) :
    openTriangle x z =
      (latticeCoordEquiv.symm.toHomeomorph.trans (triRigidHomeomorph (x : Plane) hz)) ''
        {ab : ℝ × ℝ | 0 < ab.1 ∧ 0 < ab.2 ∧ ab.1 + ab.2 < 1} := by
  ext p; simp only [mem_openTriangle_iff, mem_image, mem_ofPred, Prod.exists,
    Homeomorph.trans_apply, ContinuousLinearEquiv.coe_toHomeomorph, latticeCoordEquiv_symm_apply,
    triRigidHomeomorph, LinearIsometryEquiv.coe_toHomeomorph, planeMulIsometryEquiv_apply,
    Homeomorph.coe_addLeft]
  refine ⟨fun ⟨s, t, hs, ht, hst, hp⟩ ↦ ⟨s, t, ⟨hs, ht, hst⟩, ?_⟩,
    fun ⟨s, t, ⟨hs, ht, hst⟩, hp⟩ ↦ ⟨s, t, hs, ht, hst, ?_⟩⟩
  · rw [hp, planeMul_add, planeMul_smul, planeMul_smul, planeMul_e1, planeMul_comm z tau, add_assoc]
  · rw [← hp, planeMul_add, planeMul_smul, planeMul_smul, planeMul_e1, planeMul_comm z tau,
      add_assoc]

private lemma closedTriangle_eq_image_homeomorph (x : triangularLattice) {z : Plane}
    (hz : ‖z‖ = 1) :
    closedTriangle x z =
      (latticeCoordEquiv.symm.toHomeomorph.trans (triRigidHomeomorph (x : Plane) hz)) ''
        {ab : ℝ × ℝ | 0 ≤ ab.1 ∧ 0 ≤ ab.2 ∧ ab.1 + ab.2 ≤ 1} := by
  ext p; simp only [mem_closedTriangle_iff, mem_image, mem_ofPred, Prod.exists,
    Homeomorph.trans_apply, ContinuousLinearEquiv.coe_toHomeomorph, latticeCoordEquiv_symm_apply,
    triRigidHomeomorph, LinearIsometryEquiv.coe_toHomeomorph, planeMulIsometryEquiv_apply,
    Homeomorph.coe_addLeft]
  refine ⟨fun ⟨s, t, hs, ht, hst, hp⟩ ↦ ⟨s, t, ⟨hs, ht, hst⟩, ?_⟩,
    fun ⟨s, t, ⟨hs, ht, hst⟩, hp⟩ ↦ ⟨s, t, hs, ht, hst, ?_⟩⟩
  · rw [hp, planeMul_add, planeMul_smul, planeMul_smul, planeMul_e1, planeMul_comm z tau, add_assoc]
  · rw [← hp, planeMul_add, planeMul_smul, planeMul_smul, planeMul_e1, planeMul_comm z tau,
      add_assoc]

/-- `openTriangle x z` is open in `Plane` for `z ∈ {e1, tau}`. -/
theorem isOpen_openTriangle (x : triangularLattice) {z : Plane}
    (hz : z ∈ ({e1, tau} : Set Plane)) : IsOpen (openTriangle x z) := by
  rw [openTriangle_eq_image_homeomorph x (norm_eq_one_of_mem_pair hz)]
  exact (latticeCoordEquiv.symm.toHomeomorph.trans
    (triRigidHomeomorph (x : Plane) (norm_eq_one_of_mem_pair hz))).isOpenMap _ openSimplex_isOpen

@[simp, grind =] theorem closure_openTriangle (x : triangularLattice) {z : Plane}
    (hz : z ∈ ({e1, tau} : Set Plane)) : closure (openTriangle x z) = closedTriangle x z := by
  have hz1 := norm_eq_one_of_mem_pair hz
  rw [openTriangle_eq_image_homeomorph x hz1, closedTriangle_eq_image_homeomorph x hz1,
    ← Homeomorph.image_closure, closure_openSimplex]

private lemma volume_image_openSimplex :
    volume (latticeCoordEquiv.symm '' {ab : ℝ × ℝ | 0 < ab.1 ∧ 0 < ab.2 ∧ ab.1 + ab.2 < 1}) =
      ENNReal.ofReal (√3 / 4) := by
  set S₁ : Set (ℝ × ℝ) := {ab | 0 < ab.1 ∧ 0 < ab.2 ∧ ab.1 + ab.2 < 1}
  set S₂ : Set (ℝ × ℝ) := {ab | ab.1 < 1 ∧ ab.2 < 1 ∧ 1 < ab.1 + ab.2}
  set D : Set (ℝ × ℝ) := {ab | ab.1 + ab.2 = 1}
  set T₁ : Set Plane := latticeCoordEquiv.symm '' S₁
  set T₂ : Set Plane := latticeCoordEquiv.symm '' S₂
  set P : Set Plane := latticeCoordEquiv.symm '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
  have hP : volume P = ENNReal.ofReal (√3 / 2) := by
    rw [abs_det_latticeCoordEquiv_symm, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one, mul_one]
  have hD_meas : MeasurableSet D :=
    (isClosed_eq (continuous_fst.add continuous_snd) continuous_const).measurableSet
  have hD_zero : volume (latticeCoordEquiv.symm '' D) = 0 := by
    rw [abs_det_latticeCoordEquiv_symm, Measure.volume_eq_prod, Measure.prod_apply hD_meas]
    have hsec (s : ℝ) : Prod.mk s ⁻¹' D = {1 - s} := by
      ext t; simp only [D, mem_preimage, mem_ofPred, mem_singleton_iff]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    simp [hsec]
  have hT₂_img : T₂ = ((e1 + tau) + ·) '' ((-1 : ℝ) • T₁) := by
    ext p; simp only [T₁, T₂, S₁, S₂, mem_image, mem_smul_set, mem_ofPred, Prod.exists]
    refine ⟨fun ⟨s, t, ⟨h1, h2, h3⟩, hp⟩ ↦ ⟨-(latticeCoordEquiv.symm (1 - s, 1 - t)),
      ⟨latticeCoordEquiv.symm (1 - s, 1 - t), ⟨1 - s, 1 - t,
        ⟨by linarith, by linarith, by linarith⟩, rfl⟩, by simp; abel⟩,
      by rw [← hp]; simp only [latticeCoordEquiv_symm_apply]; module⟩,
      fun ⟨_, ⟨_, ⟨s, t, ⟨h1, h2, h3⟩, rfl⟩, rfl⟩, hp⟩ ↦ ⟨1 - s, 1 - t,
        ⟨by linarith, by linarith, by linarith⟩,
        by rw [← hp]; simp only [latticeCoordEquiv_symm_apply]; module⟩⟩
  have hvol_T₂ : volume T₂ = volume T₁ := by
    rw [hT₂_img, image_add_left, measure_preimage_add, Measure.addHaar_smul]; simp
  have hdisj : Disjoint T₁ T₂ := Set.disjoint_left.mpr fun _ ⟨ab₁, h1, hp1⟩ ⟨ab₂, h2, hp2⟩ ↦ by
    obtain rfl := latticeCoordEquiv.symm.injective (hp1.trans hp2.symm); linarith [h1.2.2, h2.2.2]
  have hT₁_open : IsOpen T₁ := latticeCoordEquiv.symm.toHomeomorph.isOpenMap _ openSimplex_isOpen
  have hT₂_open : IsOpen T₂ := latticeCoordEquiv.symm.toHomeomorph.isOpenMap _ <|
    (isOpen_lt continuous_fst continuous_const).inter <|
      (isOpen_lt continuous_snd continuous_const).inter
        (isOpen_lt continuous_const (continuous_fst.add continuous_snd))
  have hsub : T₁ ∪ T₂ ⊆ P := by
    rw [← image_union]; refine image_mono fun ⟨s, t⟩ h ↦ ?_
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hdiff : P \ (T₁ ∪ T₂) ⊆ latticeCoordEquiv.symm '' D := by
    rw [← image_union, ← image_sdiff latticeCoordEquiv.symm.injective]
    refine image_mono fun ⟨s, t⟩ ⟨⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩⟩, hnot⟩ ↦ ?_
    simp only [mem_union, S₁, S₂, mem_ofPred, not_or, not_and_or, not_lt] at hnot
    change s + t = 1
    rcases hnot.1 with h | h | h; · linarith
    · linarith
    · rcases hnot.2 with k | k | k <;> linarith
  have hPT : volume P = volume (T₁ ∪ T₂) := by
    have := measure_sdiff_add_inter (μ := volume) P (hT₁_open.union hT₂_open).measurableSet
    rw [inter_eq_self_of_subset_right hsub, measure_mono_null hdiff hD_zero, zero_add] at this
    exact this.symm
  rw [hP, measure_union hdisj hT₂_open.measurableSet, hvol_T₂, ← mul_two] at hPT
  have h2 : ENNReal.ofReal (√3 / 4) * 2 = ENNReal.ofReal (√3 / 2) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]; ring_nf
  exact (ENNReal.mul_left_inj (by norm_num : (2 : ENNReal) ≠ 0) (by simp)).mp
    (hPT.symm.trans h2.symm)

@[simp, grind =] theorem volume_openTriangle (x : triangularLattice) {z : Plane}
    (hz : z ∈ ({e1, tau} : Set Plane)) :
    volume (openTriangle x z) = ENNReal.ofReal (√3 / 4) := by
  have hz1 := norm_eq_one_of_mem_pair hz
  have himg : openTriangle x z =
      ((x : Plane) + ·) '' (planeMulIsometryEquiv hz1 ''
        (latticeCoordEquiv.symm '' {ab : ℝ × ℝ | 0 < ab.1 ∧ 0 < ab.2 ∧ ab.1 + ab.2 < 1})) := by
    rw [openTriangle_eq_image_homeomorph x hz1, image_image, image_image]; rfl
  rw [himg, image_add_left, measure_preimage_add,
    measurePreserving_image_eq (planeMulIsometryEquiv hz1).measurePreserving
      (planeMulIsometryEquiv hz1).toHomeomorph.measurableEmbedding,
    volume_image_openSimplex]

@[simp, grind =] theorem volume_real_openTriangle (x : triangularLattice) {z : Plane}
    (hz : z ∈ ({e1, tau} : Set Plane)) : volume.real (openTriangle x z) = √3 / 4 := by
  rw [Measure.real, volume_openTriangle x hz, ENNReal.toReal_ofReal (by positivity)]

/-- Corner set `S(△_{x, z}) = {x, x + z, x + τ z}` of `openTriangle x z`. -/
noncomputable def triangleCorners (x : triangularLattice) (z : Plane) : Set Plane :=
  {(x : Plane), (x : Plane) + z, (x : Plane) + planeMul tau z}

/-- Definitional unfolding of `triangleCorners`. -/
theorem triangleCorners_def (x : triangularLattice) (z : Plane) :
    triangleCorners x z = {(x : Plane), (x : Plane) + z, (x : Plane) + planeMul tau z} := by rfl

/-- Family `T` of all open lattice triangles `△_{x, z}` (`x ∈ I`, `z ∈ {e1, tau}`). -/
def allTriangles : Set (Set Plane) :=
  {T | ∃ x : triangularLattice, ∃ z ∈ ({e1, tau} : Set Plane), T = openTriangle x z}

@[simp, grind =] theorem mem_allTriangles_iff (T : Set Plane) :
    T ∈ allTriangles ↔
      ∃ x : triangularLattice, ∃ z ∈ ({e1, tau} : Set Plane), T = openTriangle x z := Iff.rfl

private lemma coord_of_mem_openTriangle {x : triangularLattice} {z p : Plane}
    (hz : z ∈ ({e1, tau} : Set Plane)) (hp : p ∈ openTriangle x z) :
    let uv := latticeCoordEquiv p
    (z = e1 ∧ latticeCoordInt x = (⌊uv.1⌋, ⌊uv.2⌋) ∧ (uv.1 - ⌊uv.1⌋) + (uv.2 - ⌊uv.2⌋) < 1) ∨
      (z = tau ∧ latticeCoordInt x = (⌊uv.1⌋ + 1, ⌊uv.2⌋) ∧
        1 < (uv.1 - ⌊uv.1⌋) + (uv.2 - ⌊uv.2⌋)) := by
  rcases hp with ⟨s, t, hs, ht, hst, rfl⟩; rcases hz with rfl | rfl
  · left
    have huv : latticeCoordEquiv ((x : Plane) + s • e1 + t • planeMul tau e1) =
        (((latticeCoordInt x).1 : ℝ) + s, ((latticeCoordInt x).2 : ℝ) + t) := by
      simp only [planeMul_e1, map_add, map_smul, latticeCoordEquiv_coe_lattice,
        latticeCoordEquiv_e1, latticeCoordEquiv_tau]; ext <;> simp
    have hfl1 : ⌊((latticeCoordInt x).1 : ℝ) + s⌋ = (latticeCoordInt x).1 :=
      Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have hfl2 : ⌊((latticeCoordInt x).2 : ℝ) + t⌋ = (latticeCoordInt x).2 :=
      Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    exact ⟨rfl, by rw [huv, hfl1, hfl2], by rw [huv, hfl1, hfl2]; linarith⟩
  · right
    have huv : latticeCoordEquiv ((x : Plane) + s • tau + t • planeMul tau tau) =
        ((((latticeCoordInt x).1 - 1 : ℤ) : ℝ) + (1 - t),
          ((latticeCoordInt x).2 : ℝ) + (s + t)) := by
      simp only [planeMul_tau_tau, map_add, map_sub, map_smul, latticeCoordEquiv_coe_lattice,
        latticeCoordEquiv_e1, latticeCoordEquiv_tau, Int.cast_sub, Int.cast_one]
      ext <;> simp <;> ring
    have hfl1 : ⌊(((latticeCoordInt x).1 - 1 : ℤ) : ℝ) + (1 - t)⌋ = (latticeCoordInt x).1 - 1 :=
      Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have hfl2 : ⌊((latticeCoordInt x).2 : ℝ) + (s + t)⌋ = (latticeCoordInt x).2 :=
      Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    exact ⟨rfl, by rw [huv, hfl1, hfl2]; ext <;> omega,
      by rw [huv, hfl1, hfl2]; push_cast; linarith⟩

/-- Overlap of open triangles forces equal parameters. -/
theorem eq_of_openTriangle_not_disjoint {x₁ x₂ : triangularLattice} {z₁ z₂ : Plane}
    (hz₁ : z₁ ∈ ({e1, tau} : Set Plane)) (hz₂ : z₂ ∈ ({e1, tau} : Set Plane))
    {p : Plane} (hp₁ : p ∈ openTriangle x₁ z₁) (hp₂ : p ∈ openTriangle x₂ z₂) :
    x₁ = x₂ ∧ z₁ = z₂ := by
  rcases coord_of_mem_openTriangle hz₁ hp₁ with ⟨rfl, hx₁, hlt₁⟩ | ⟨rfl, hx₁, hgt₁⟩ <;>
    rcases coord_of_mem_openTriangle hz₂ hp₂ with ⟨rfl, hx₂, hlt₂⟩ | ⟨rfl, hx₂, hgt₂⟩
  · exact ⟨latticeCoordInt.injective (hx₁.trans hx₂.symm), rfl⟩
  · linarith
  · linarith
  · exact ⟨latticeCoordInt.injective (hx₁.trans hx₂.symm), rfl⟩

/-- Injectivity of `(x, z) ↦ openTriangle x z` on `triangularLattice × {e1, tau}`. -/
theorem openTriangle_inj {x₁ x₂ : triangularLattice} {z₁ z₂ : Plane}
    (hz₁ : z₁ ∈ ({e1, tau} : Set Plane)) (hz₂ : z₂ ∈ ({e1, tau} : Set Plane)) :
    openTriangle x₁ z₁ = openTriangle x₂ z₂ ↔ x₁ = x₂ ∧ z₁ = z₂ :=
  ⟨fun h ↦ let ⟨_, hp⟩ := openTriangle_nonempty x₁ z₁
    eq_of_openTriangle_not_disjoint hz₁ hz₂ hp (h ▸ hp), fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩

/-- Distinct open triangles in `allTriangles` are pairwise disjoint. -/
theorem pairwiseDisjoint_allTriangles :
    ∀ T₁ ∈ allTriangles, ∀ T₂ ∈ allTriangles, T₁ ≠ T₂ → Disjoint T₁ T₂ := by
  rintro T₁ ⟨x₁, z₁, hz₁, rfl⟩ T₂ ⟨x₂, z₂, hz₂, rfl⟩ hne
  exact Set.disjoint_left.mpr fun _ hp₁ hp₂ ↦
    hne (by rcases eq_of_openTriangle_not_disjoint hz₁ hz₂ hp₁ hp₂ with ⟨rfl, rfl⟩; rfl)

/-- Fundamental box triangles `T_N`. -/
noncomputable def boxTriangles (N : ℕ) : Finset (Set Plane) :=
  ((Finset.range N ×ˢ Finset.range N).disjSum (Finset.range N ×ˢ Finset.range N)).map
    ⟨fun s ↦ match s with
      | Sum.inl ab => openTriangle (latticeElem ab.1 ab.2) e1
      | Sum.inr ab => openTriangle (latticeElem (ab.1 + 1) ab.2) tau, by
        have he1 : e1 ∈ ({e1, tau} : Set Plane) := by simp
        have htau : tau ∈ ({e1, tau} : Set Plane) := by simp
        have hne : e1 ≠ tau := fun h ↦ by have := congrArg (· 0) h; norm_num at this
        rintro (⟨a₁, b₁⟩ | ⟨a₁, b₁⟩) (⟨a₂, b₂⟩ | ⟨a₂, b₂⟩) h
        · have hc := congrArg latticeCoordInt ((openTriangle_inj he1 he1).mp h).1
          simp only [latticeCoordInt_latticeElem, Prod.mk.injEq, Nat.cast_inj] at hc
          exact congrArg Sum.inl (Prod.ext hc.1 hc.2)
        · exact absurd ((openTriangle_inj he1 htau).mp h).2 hne
        · exact absurd ((openTriangle_inj htau he1).mp h).2.symm hne
        · have hc := congrArg latticeCoordInt ((openTriangle_inj htau htau).mp h).1
          simp only [latticeCoordInt_latticeElem, Prod.mk.injEq] at hc
          exact congrArg Sum.inr (Prod.ext (by omega) (by omega))⟩

@[simp, grind =] theorem mem_boxTriangles_iff (N : ℕ) (T : Set Plane) :
    T ∈ boxTriangles N ↔ ∃ a b : ℕ, a < N ∧ b < N ∧
      (T = openTriangle (latticeElem a b) e1 ∨ T = openTriangle (latticeElem (a + 1) b) tau) := by
  simp only [boxTriangles, Finset.mem_map, Finset.mem_disjSum, Finset.mem_product,
    Finset.mem_range, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨_, h, hT⟩ ↦ by
    rcases h with ⟨ab, ⟨ha, hb⟩, rfl⟩ | ⟨ab, ⟨ha, hb⟩, rfl⟩
    · exact ⟨ab.1, ab.2, ha, hb, Or.inl hT.symm⟩
    · exact ⟨ab.1, ab.2, ha, hb, Or.inr hT.symm⟩,
  fun ⟨a, b, ha, hb, h⟩ ↦ by
    rcases h with rfl | rfl
    · exact ⟨Sum.inl (a, b), Or.inl ⟨(a, b), ⟨ha, hb⟩, rfl⟩, rfl⟩
    · exact ⟨Sum.inr (a, b), Or.inr ⟨(a, b), ⟨ha, hb⟩, rfl⟩, rfl⟩⟩

@[simp, grind =] theorem card_boxTriangles (N : ℕ) : (boxTriangles N).card = 2 * N ^ 2 := by
  simp only [boxTriangles, Finset.card_map, Finset.card_disjSum, Finset.card_product,
    Finset.card_range]; ring

/-- Splitting a sum over `boxTriangles N` by lattice cell `(a, b)` and orientation. -/
theorem sum_boxTriangles {M : Type*} [AddCommMonoid M] (N : ℕ) (f : Set Plane → M) :
    ∑ T ∈ boxTriangles N, f T =
      ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
        (f (openTriangle (latticeElem a b) e1) + f (openTriangle (latticeElem (a + 1) b) tau)) := by
  rw [boxTriangles, Finset.sum_map, Finset.sum_disjSum]
  simp only [Function.Embedding.coeFn_mk]
  rw [← Finset.sum_add_distrib, Finset.sum_product]

/-- Every `T ∈ boxTriangles N` belongs to `allTriangles`. -/
theorem boxTriangles_subset_allTriangles (N : ℕ) :
    (boxTriangles N : Set (Set Plane)) ⊆ allTriangles := by
  intro T hT; rcases (mem_boxTriangles_iff N T).mp hT with ⟨a, b, _, _, rfl | rfl⟩
  · exact ⟨latticeElem a b, e1, by simp, rfl⟩
  · exact ⟨latticeElem (a + 1) b, tau, by simp, rfl⟩

/-- Distinct triangles in `boxTriangles N` are pairwise disjoint. -/
theorem disjoint_of_mem_boxTriangles {N : ℕ} {T₁ T₂ : Set Plane}
    (h₁ : T₁ ∈ boxTriangles N) (h₂ : T₂ ∈ boxTriangles N) (hne : T₁ ≠ T₂) : Disjoint T₁ T₂ :=
  pairwiseDisjoint_allTriangles T₁ (boxTriangles_subset_allTriangles N h₁)
    T₂ (boxTriangles_subset_allTriangles N h₂) hne

/-- Characterization of `boxTriangles N` via corner containment in `{0, ..., N} + τ {0, ..., N}`. -/
theorem mem_boxTriangles_iff_corners_subset (N : ℕ) (T : Set Plane) :
    T ∈ boxTriangles N ↔
      ∃ x : triangularLattice, ∃ z ∈ ({e1, tau} : Set Plane), T = openTriangle x z ∧
        triangleCorners x z ⊆ {p : Plane | ∃ a b : ℕ, a ≤ N ∧ b ≤ N ∧ p = latticePt a b} := by
  rw [mem_boxTriangles_iff]; constructor
  · rintro ⟨a, b, ha, hb, rfl | rfl⟩
    · refine ⟨latticeElem a b, e1, by simp, rfl, ?_⟩; rintro p (rfl | rfl | rfl)
      · exact ⟨a, b, by omega, by omega, rfl⟩
      · exact ⟨a + 1, b, by omega, by omega, by simp [latticePt_def, add_smul]; abel⟩
      · exact ⟨a, b + 1, by omega, by omega, by simp [latticePt_def, add_smul]; abel⟩
    · refine ⟨latticeElem (a + 1) b, tau, by simp, rfl, ?_⟩; rintro p (rfl | rfl | rfl)
      · exact ⟨a + 1, b, by omega, by omega, by push_cast; rfl⟩
      · exact ⟨a + 1, b + 1, by omega, by omega, by simp [latticePt_def, add_smul]; abel⟩
      · exact ⟨a, b + 1, by omega, by omega,
          by simp [planeMul_tau_tau, latticePt_def, add_smul]; abel⟩
  · rintro ⟨x, z, hz, rfl, hsub⟩
    rcases hsub (by simp [triangleCorners] : (x : Plane) ∈ _) with ⟨a₀, b₀, ha₀, hb₀, hx₀⟩
    rcases hsub (by simp [triangleCorners] : (x : Plane) + z ∈ _) with ⟨a₁, b₁, ha₁, hb₁, hx₁⟩
    rcases hsub (by simp [triangleCorners] : (x : Plane) + planeMul tau z ∈ _) with
      ⟨a₂, b₂, ha₂, hb₂, hx₂⟩
    rcases hz with rfl | rfl
    · have h1 := (latticePt_inj (a₁ := a₀ + 1) (b₁ := b₀) (a₂ := a₁) (b₂ := b₁)).mp
        (by rw [← hx₁, hx₀]; simp [latticePt_def, add_smul]; abel)
      have h2 := (latticePt_inj (a₁ := a₀) (b₁ := b₀ + 1) (a₂ := a₂) (b₂ := b₂)).mp
        (by rw [← hx₂, hx₀, planeMul_e1]; simp [latticePt_def, add_smul]; abel)
      exact ⟨a₀, b₀, by omega, by omega, Or.inl (congrArg (openTriangle · e1) (Subtype.ext hx₀))⟩
    · have h1 := (latticePt_inj (a₁ := a₀) (b₁ := b₀ + 1) (a₂ := a₁) (b₂ := b₁)).mp
        (by rw [← hx₁, hx₀]; simp [latticePt_def, add_smul]; abel)
      have h2 := (latticePt_inj (a₁ := (a₀ : ℤ) - 1) (b₁ := b₀ + 1) (a₂ := a₂) (b₂ := b₂)).mp
        (by rw [← hx₂, hx₀, planeMul_tau_tau]; simp [latticePt_def, add_smul, sub_smul]; abel)
      refine ⟨a₀ - 1, b₀, by omega, by omega, Or.inr (congrArg (openTriangle · tau) ?_)⟩
      apply Subtype.ext; rw [hx₀, coe_latticeElem]; congr 1; omega

/-- Equivalence relation `~_N` on `allTriangles`. -/
def triSetoid (N : ℕ) : Setoid allTriangles where
  r T₁ T₂ := ∃ x₁ x₂ : triangularLattice, ∃ z ∈ ({e1, tau} : Set Plane),
    T₁.1 = openTriangle x₁ z ∧ T₂.1 = openTriangle x₂ z ∧ ∃ q : triangularLattice, x₁ = x₂ + N • q
  iseqv :=
    { refl := fun ⟨_, x, z, hz, hT⟩ ↦ ⟨x, x, z, hz, hT, hT, 0, by simp⟩
      symm := fun ⟨x₁, x₂, z, hz, h1, h2, q, hq⟩ ↦
        ⟨x₂, x₁, z, hz, h2, h1, -q, by rw [hq, smul_neg, add_neg_cancel_right]⟩
      trans := fun ⟨x₁, x₂, z, hz, h1, h2, q₁, hq₁⟩ ⟨x₂', x₃, z', hz', h2', h3, q₂, hq₂⟩ ↦ by
        rcases (openTriangle_inj hz hz').mp (h2.symm.trans h2') with ⟨rfl, rfl⟩
        exact ⟨x₁, x₃, z, hz, h1, h3, q₂ + q₁, by rw [hq₁, hq₂, smul_add, add_assoc]⟩ }

/-- Every triangle in `allTriangles` has a unique `~_N`-representative (`1 ≤ N`) in
`boxTriangles N`. -/
theorem existsUnique_boxTriangles_equiv {N : ℕ} (hN : 1 ≤ N) (T : allTriangles) :
    ∃! T₀ : Set Plane, T₀ ∈ boxTriangles N ∧
      ∃ hT₀ : T₀ ∈ allTriangles, (triSetoid N).r T ⟨T₀, hT₀⟩ := by
  rcases T with ⟨_, x, z, hz, rfl⟩
  have he1 : e1 ∈ ({e1, tau} : Set Plane) := by simp
  have htau : tau ∈ ({e1, tau} : Set Plane) := by simp
  have hne : e1 ≠ tau := fun h ↦ by have := congrArg (· 0) h; norm_num at this
  rcases hz with rfl | rfl
  · rcases (mem_boxLattice_iff N (modBoxLattice N hN x).1).mp (modBoxLattice N hN x).2 with
      ⟨a, b, ha, hb, hr⟩
    have hr_el : (modBoxLattice N hN x).1 = latticeElem a b := Subtype.ext hr
    refine ⟨openTriangle (latticeElem a b) e1,
      ⟨(mem_boxTriangles_iff N _).mpr ⟨a, b, ha, hb, Or.inl rfl⟩, ⟨_, e1, he1, rfl⟩,
        ⟨x, latticeElem a b, e1, he1, rfl, rfl, divBoxLattice N x,
          hr_el ▸ eq_modBoxLattice_add_nsmul_divBoxLattice N hN x⟩⟩, ?_⟩
    rintro T' ⟨hT'box, _, x₁, x₂, z', hz', h1, rfl, q, hq⟩
    rcases (openTriangle_inj he1 hz').mp h1 with ⟨rfl, rfl⟩
    rcases (mem_boxTriangles_iff N _).mp hT'box with ⟨a', b', ha', hb', hc | hc⟩
    · rcases (openTriangle_inj he1 he1).mp hc with ⟨rfl, _⟩
      rw [(eq_modBoxLattice_and_divBoxLattice hN
        ((mem_boxLattice_iff N _).mpr ⟨a', b', ha', hb', rfl⟩) hq).1, hr_el]
    · exact absurd ((openTriangle_inj he1 htau).mp hc).2 hne
  · set x' := x - latticeElem 1 0
    rcases (mem_boxLattice_iff N (modBoxLattice N hN x').1).mp (modBoxLattice N hN x').2 with
      ⟨a, b, ha, hb, hr⟩
    have hr_el : (modBoxLattice N hN x').1 = latticeElem a b := Subtype.ext hr
    refine ⟨openTriangle (latticeElem (a + 1) b) tau,
      ⟨(mem_boxTriangles_iff N _).mpr ⟨a, b, ha, hb, Or.inr rfl⟩, ⟨_, tau, htau, rfl⟩,
        ⟨x, latticeElem (a + 1) b, tau, htau, rfl, rfl, divBoxLattice N x', ?_⟩⟩, ?_⟩
    · have hadd : (modBoxLattice N hN x').1 + latticeElem 1 0 = latticeElem (a + 1) b := by
        rw [hr_el, ← latticeElem_add, add_zero]
      calc x = ((modBoxLattice N hN x').1 + N • divBoxLattice N x') + latticeElem 1 0 := by
            rw [← eq_modBoxLattice_add_nsmul_divBoxLattice N hN x', sub_add_cancel]
        _ = latticeElem (a + 1) b + N • divBoxLattice N x' := by rw [← hadd]; abel
    · rintro T' ⟨hT'box, _, x₁, x₂, z', hz', h1, rfl, q, hq⟩
      rcases (openTriangle_inj htau hz').mp h1 with ⟨rfl, rfl⟩
      rcases (mem_boxTriangles_iff N _).mp hT'box with ⟨a', b', ha', hb', hc | hc⟩
      · exact absurd ((openTriangle_inj htau he1).mp hc).2.symm hne
      · rcases (openTriangle_inj htau htau).mp hc with ⟨rfl, _⟩
        have hsub : latticeElem (a' + 1) b' - latticeElem 1 0 = latticeElem a' b' := by
          rw [← latticeElem_sub]; congr 1; omega
        have hx' : x' = latticeElem a' b' + N • q := by simp only [x', hq, ← hsub]; abel
        have huniq := (eq_modBoxLattice_and_divBoxLattice hN
          ((mem_boxLattice_iff N _).mpr ⟨a', b', ha', hb', rfl⟩) hx').1
        have hcd := congrArg latticeCoordInt (huniq.trans hr_el)
        simp only [latticeCoordInt_latticeElem, Prod.mk.injEq, Nat.cast_inj] at hcd
        rw [hcd.1, hcd.2]

/-- Closed convex-hull domain `U_N = conv({a + b τ | a, b ∈ {0, ..., N}})` (Section 2). -/
def closedBoxHull (N : ℕ) : Set Plane :=
  convexHull ℝ {p : Plane | ∃ a b : ℕ, a ≤ N ∧ b ≤ N ∧ p = latticePt a b}

/-- Open parallelogram domain `interior(U_N) = latticeCoordEquiv.symm '' ((0, N) × (0, N))`. -/
noncomputable def openBoxDomain (N : ℕ) : TopologicalSpace.Opens Plane :=
  ⟨latticeCoordEquiv.symm '' (Ioo (0 : ℝ) N ×ˢ Ioo (0 : ℝ) N),
    latticeCoordEquiv.symm.toHomeomorph.isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo)⟩

@[simp, grind =] theorem coe_openBoxDomain (N : ℕ) :
    (openBoxDomain N : Set Plane) =
      latticeCoordEquiv.symm '' (Ioo (0 : ℝ) N ×ˢ Ioo (0 : ℝ) N) := by rfl

/-- `closedBoxHull N` equals `latticeCoordEquiv.symm '' ([0, N] × [0, N])`. -/
theorem closedBoxHull_eq_image_Icc (N : ℕ) :
    closedBoxHull N = latticeCoordEquiv.symm '' (Icc (0 : ℝ) N ×ˢ Icc (0 : ℝ) N) := by
  refine Subset.antisymm (convexHull_min (fun _ ⟨a, b, ha, hb, hp⟩ ↦
      ⟨(a, b), ⟨⟨Nat.cast_nonneg a, Nat.cast_le.mpr ha⟩,
        ⟨Nat.cast_nonneg b, Nat.cast_le.mpr hb⟩⟩, hp.symm⟩)
      (((convex_Icc (0 : ℝ) N).prod (convex_Icc (0 : ℝ) N)).linear_image
        latticeCoordEquiv.symm.toLinearMap)) ?_
  rintro _ ⟨⟨u, v⟩, ⟨⟨hu0, huN⟩, ⟨hv0, hvN⟩⟩, rfl⟩
  have hconv : Convex ℝ (latticeCoordEquiv '' closedBoxHull N) :=
    (convex_convexHull ℝ _).linear_image latticeCoordEquiv.toLinearMap
  have hmem (a b : ℕ) (ha : a ≤ N) (hb : b ≤ N) :
      ((a : ℝ), (b : ℝ)) ∈ latticeCoordEquiv '' closedBoxHull N :=
    ⟨latticePt a b, subset_convexHull ℝ _ ⟨a, b, ha, hb, rfl⟩, latticeCoordEquiv_latticePt a b⟩
  suffices h : (u, v) ∈ latticeCoordEquiv '' closedBoxHull N by
    rcases h with ⟨q, hq, hqe⟩; rwa [← hqe, latticeCoordEquiv.symm_apply_apply]
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp only [Nat.cast_zero] at huN hvN
    simpa [le_antisymm huN hu0, le_antisymm hvN hv0] using hmem 0 0 le_rfl le_rfl
  · have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    have hα0 : 0 ≤ u / N := div_nonneg hu0 hNR.le
    have hα1 : 0 ≤ 1 - u / N := sub_nonneg.mpr ((div_le_one hNR).mpr huN)
    have hbot : (u, (0 : ℝ)) ∈ latticeCoordEquiv '' closedBoxHull N := by
      convert hconv (hmem 0 0 (Nat.zero_le N) (Nat.zero_le N))
        (hmem N 0 le_rfl (Nat.zero_le N)) hα1 hα0 (by ring) using 1
      ext; · simp; field_simp [hNR.ne']
      · simp
    have htop : (u, (N : ℝ)) ∈ latticeCoordEquiv '' closedBoxHull N := by
      convert hconv (hmem 0 N (Nat.zero_le N) le_rfl)
        (hmem N N le_rfl le_rfl) hα1 hα0 (by ring) using 1
      ext; · simp; field_simp [hNR.ne']
      · simp; ring
    convert hconv hbot htop (sub_nonneg.mpr ((div_le_one hNR).mpr hvN))
      (div_nonneg hv0 hNR.le) (by ring) using 1
    ext; · simp; ring
    · simp; field_simp [hNR.ne']

/-- The closures of `boxTriangles N` cover `closedBoxHull N` (`1 ≤ N`). -/
theorem biUnion_closure_boxTriangles {N : ℕ} (hN : 1 ≤ N) :
    (⋃ T ∈ boxTriangles N, closure T) = closedBoxHull N := by
  have he1 : e1 ∈ ({e1, tau} : Set Plane) := by simp
  have htau : tau ∈ ({e1, tau} : Set Plane) := by simp
  apply Subset.antisymm
  · rw [iUnion₂_subset_iff]; intro T hT
    rcases (mem_boxTriangles_iff_corners_subset N T).mp hT with ⟨x, z, hz, rfl, hsub⟩
    rw [closure_openTriangle x hz]; rintro _ ⟨s, t, hs, ht, hst, rfl⟩
    have hc0 : (x : Plane) ∈ closedBoxHull N :=
      subset_convexHull ℝ _ (hsub (by simp [triangleCorners]))
    have hc1 : (x : Plane) + z ∈ closedBoxHull N :=
      subset_convexHull ℝ _ (hsub (by simp [triangleCorners]))
    have hc2 : (x : Plane) + planeMul tau z ∈ closedBoxHull N :=
      subset_convexHull ℝ _ (hsub (by simp [triangleCorners]))
    rcases eq_or_lt_of_le (add_nonneg hs ht) with h0 | hpos
    · rw [show s = 0 by linarith, show t = 0 by linarith, zero_smul, zero_smul, add_zero, add_zero]
      exact hc0
    · have hconv : Convex ℝ (closedBoxHull N) := convex_convexHull ℝ _
      have hw := hconv hc1 hc2 (div_nonneg hs hpos.le) (div_nonneg ht hpos.le)
        (by rw [← add_div, div_self hpos.ne'])
      convert hconv hc0 hw (by linarith : 0 ≤ 1 - (s + t)) hpos.le (by ring) using 1
      simp only [smul_add, smul_smul, mul_div_cancel₀ _ hpos.ne']; module
  · rw [closedBoxHull_eq_image_Icc]
    rintro _ ⟨⟨u, v⟩, ⟨⟨hu0, huN⟩, ⟨hv0, hvN⟩⟩, rfl⟩
    have hcell (w : ℝ) (hw0 : 0 ≤ w) (hwN : w ≤ N) :
        min ⌊w⌋.toNat (N - 1) < N ∧
          ((min ⌊w⌋.toNat (N - 1) : ℕ) : ℝ) ≤ w ∧ w ≤ (min ⌊w⌋.toNat (N - 1) : ℕ) + 1 := by
      refine ⟨lt_of_le_of_lt (Nat.min_le_right _ _) (by omega), ?_⟩
      have := Int.floor_nonneg.mpr hw0
      rcases lt_or_eq_of_le hwN with hlt | rfl
      · have := Int.floor_lt.mpr hlt
        rw [show ((min ⌊w⌋.toNat (N - 1) : ℕ) : ℝ) = (⌊w⌋ : ℝ) by
          exact_mod_cast (show (min ⌊w⌋.toNat (N - 1) : ℤ) = ⌊w⌋ by omega)]
        exact ⟨Int.floor_le w, (Int.lt_floor_add_one w).le⟩
      · rw [show min ⌊(N : ℝ)⌋.toNat (N - 1) = N - 1 by rw [Int.floor_natCast]; omega,
          Nat.cast_sub hN, Nat.cast_one]; exact ⟨by linarith, by linarith⟩
    rcases hcell u hu0 huN with ⟨haN, hua0, hua1⟩; rcases hcell v hv0 hvN with ⟨hbN, hvb0, hvb1⟩
    set a := min ⌊u⌋.toNat (N - 1); set b := min ⌊v⌋.toNat (N - 1)
    set s := u - a; set t := v - b; rw [mem_iUnion₂]
    rcases le_or_gt (s + t) 1 with hst | hst
    · refine ⟨openTriangle (latticeElem a b) e1,
        (mem_boxTriangles_iff N _).mpr ⟨a, b, haN, hbN, Or.inl rfl⟩, ?_⟩
      rw [closure_openTriangle _ he1, mem_closedTriangle_iff]
      refine ⟨s, t, by linarith, by linarith, hst, ?_⟩
      simp only [coe_latticeElem, latticePt_def, planeMul_e1, latticeCoordEquiv_symm_apply, s, t]
      push_cast; module
    · refine ⟨openTriangle (latticeElem (a + 1) b) tau,
        (mem_boxTriangles_iff N _).mpr ⟨a, b, haN, hbN, Or.inr rfl⟩, ?_⟩
      rw [closure_openTriangle _ htau, mem_closedTriangle_iff]
      refine ⟨s + t - 1, 1 - s, by linarith, by linarith, by linarith, ?_⟩
      simp only [coe_latticeElem, latticePt_def, planeMul_tau_tau, latticeCoordEquiv_symm_apply,
        s, t]; push_cast; module

@[simp, grind =] theorem interior_closedBoxHull (N : ℕ) :
    interior (closedBoxHull N) = (openBoxDomain N : Set Plane) := by
  rw [closedBoxHull_eq_image_Icc]; change interior (latticeCoordEquiv.symm.toHomeomorph '' _) = _
  rw [← Homeomorph.image_interior, interior_prod_eq, interior_Icc]; rfl

/-- `openBoxDomain N` is convex. -/
theorem convex_openBoxDomain (N : ℕ) : Convex ℝ (openBoxDomain N : Set Plane) :=
  ((convex_Ioo (0 : ℝ) N).prod (convex_Ioo (0 : ℝ) N)).linear_image
    latticeCoordEquiv.symm.toLinearMap

/-- `openBoxDomain N` is bounded in `Plane`. -/
theorem isBounded_openBoxDomain (N : ℕ) : Bornology.IsBounded (openBoxDomain N : Set Plane) := by
  have hcomp : IsCompact (closedBoxHull N) := by
    rw [closedBoxHull_eq_image_Icc]
    exact (isCompact_Icc.prod isCompact_Icc).image latticeCoordEquiv.symm.continuous
  exact hcomp.isBounded.subset (by rw [← interior_closedBoxHull]; exact interior_subset)

/-- `openBoxDomain 1` is nonempty. -/
theorem openBoxDomain_one_nonempty : (openBoxDomain 1 : Set Plane).Nonempty :=
  ⟨latticeCoordEquiv.symm (1 / 2, 1 / 2), (1 / 2, 1 / 2),
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, rfl⟩

/-- `openBoxDomain N` equals the dilation `(N : ℝ) • openBoxDomain 1` for `1 ≤ N`. -/
theorem openBoxDomain_eq_smul_one {N : ℕ} (hN : 1 ≤ N) :
    (openBoxDomain N : Set Plane) = (N : ℝ) • (openBoxDomain 1 : Set Plane) := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  ext p; simp only [coe_openBoxDomain, mem_smul_set, mem_image, Prod.exists, mem_prod, mem_Ioo,
    Nat.cast_one]
  refine ⟨fun ⟨u, v, ⟨⟨hu0, huN⟩, ⟨hv0, hvN⟩⟩, hp⟩ ↦
    ⟨latticeCoordEquiv.symm (u / N, v / N),
      ⟨u / N, v / N, ⟨⟨div_pos hu0 hNR, (div_lt_one hNR).mpr huN⟩,
        ⟨div_pos hv0 hNR, (div_lt_one hNR).mpr hvN⟩⟩, rfl⟩,
      by rw [← hp, ← map_smul]; congr 1; ext <;> simp [mul_div_cancel₀ _ hNR.ne']⟩,
    fun ⟨_, ⟨u, v, ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩, rfl⟩, hp⟩ ↦
      ⟨N * u, N * v, ⟨⟨mul_pos hNR hu0, by nlinarith⟩, ⟨mul_pos hNR hv0, by nlinarith⟩⟩,
        by rw [← hp, ← map_smul]; rfl⟩⟩

@[simp, grind =] theorem volume_closedBoxHull (N : ℕ) :
    volume (closedBoxHull N) = ENNReal.ofReal ((√3 / 2) * (N : ℝ) ^ 2) := by
  rw [closedBoxHull_eq_image_Icc, abs_det_latticeCoordEquiv_symm, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
    ← sq, ← ENNReal.ofReal_mul (by positivity)]

/-- Lebesgue area of `openBoxDomain N` equals `(√3 / 2) * N^2`. -/
@[grind =] theorem volume_openBoxDomain (N : ℕ) :
    volume (openBoxDomain N : Set Plane) = ENNReal.ofReal ((√3 / 2) * (N : ℝ) ^ 2) := by
  rw [coe_openBoxDomain, abs_det_latticeCoordEquiv_symm, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
    ← sq, ← ENNReal.ofReal_mul (by positivity)]

/-- Every open triangle in `boxTriangles N` is contained in `openBoxDomain N`. -/
theorem biUnion_boxTriangles_subset_openBoxDomain (N : ℕ) :
    (⋃ T ∈ boxTriangles N, T) ⊆ (openBoxDomain N : Set Plane) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [boxTriangles]
  · rw [← interior_closedBoxHull]
    refine interior_maximal ((biUnion_mono rfl.subset fun _ _ ↦ subset_closure).trans
      (biUnion_closure_boxTriangles hN).subset) (isOpen_biUnion fun T hT ↦ ?_)
    rcases boxTriangles_subset_allTriangles N hT with ⟨x, z, hz, rfl⟩
    exact isOpen_openTriangle x hz

/-- The complement of `openBoxDomain N` inside `closedBoxHull N` has measure zero. -/
theorem volume_closedBoxHull_diff_openBoxDomain (N : ℕ) :
    volume (closedBoxHull N \ (openBoxDomain N : Set Plane)) = 0 := by
  have hsub : (openBoxDomain N : Set Plane) ⊆ closedBoxHull N := by
    rw [← interior_closedBoxHull]; exact interior_subset
  rw [measure_sdiff hsub (openBoxDomain N).isOpen.nullMeasurableSet
      (by rw [volume_openBoxDomain]; exact ENNReal.ofReal_ne_top),
    volume_closedBoxHull, volume_openBoxDomain, tsub_self]

/-- The complement of `⋃ T ∈ boxTriangles N, T` inside `closedBoxHull N` has measure zero. -/
theorem volume_closedBoxHull_diff_biUnion_boxTriangles (N : ℕ) :
    volume (closedBoxHull N \ (⋃ T ∈ boxTriangles N, T)) = 0 := by
  set U := ⋃ T ∈ boxTriangles N, T
  have hsub : U ⊆ closedBoxHull N :=
    (biUnion_boxTriangles_subset_openBoxDomain N).trans
      (by rw [← interior_closedBoxHull]; exact interior_subset)
  have hopen : IsOpen U := isOpen_biUnion fun T hT ↦ by
    rcases boxTriangles_subset_allTriangles N hT with ⟨x, z, hz, rfl⟩
    exact isOpen_openTriangle x hz
  have hsum : ∑ T ∈ boxTriangles N, volume T =
      ∑ _T ∈ boxTriangles N, ENNReal.ofReal (√3 / 4) := Finset.sum_congr rfl fun T hT ↦ by
    rcases boxTriangles_subset_allTriangles N hT with ⟨x, z, hz, rfl⟩
    exact volume_openTriangle x hz
  have hvolU : volume U = ENNReal.ofReal ((√3 / 2) * (N : ℝ) ^ 2) := by
    rw [measure_biUnion_finset (fun _ h₁ _ h₂ hne ↦ disjoint_of_mem_boxTriangles h₁ h₂ hne)
      (fun T hT ↦ by
        rcases boxTriangles_subset_allTriangles N hT with ⟨x, z, hz, rfl⟩
        exact (isOpen_openTriangle x hz).measurableSet),
      hsum, Finset.sum_const, card_boxTriangles, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; push_cast; ring
  rw [measure_sdiff hsub hopen.nullMeasurableSet (by rw [hvolU]; exact ENNReal.ofReal_ne_top),
    volume_closedBoxHull, hvolU, tsub_self]

/-- The complement of `⋃ T ∈ boxTriangles N, T` inside `openBoxDomain N` has measure zero. -/
theorem volume_openBoxDomain_diff_biUnion_boxTriangles (N : ℕ) :
    volume ((openBoxDomain N : Set Plane) \ (⋃ T ∈ boxTriangles N, T)) = 0 :=
  measure_mono_null
    (sdiff_subset_sdiff_left (by rw [← interior_closedBoxHull]; exact interior_subset))
    (volume_closedBoxHull_diff_biUnion_boxTriangles N)

/-! ### Configurations `Ω`, `BoxConfig N`, and periodic boundary conditions -/

/-- A parametrized point configuration `ω : I → ℝ²` (`Ω`). -/
abbrev Config := triangularLattice → Plane

/-- A finite-box point configuration `ω₀ : I_N → ℝ²`. -/
abbrev BoxConfig (N : ℕ) := boxLattice N → Plane

/-- Periodic boundary condition: `ω (x + N • y) = ω x + (l * N) • y`. -/
def IsPeriodic (N : ℕ) (l : ℝ) (ω : Config) : Prop :=
  ∀ x y : triangularLattice, ω (x + N • y) = ω x + (l * N : ℝ) • (y : Plane)

/-- Definitional unfolding of `IsPeriodic`. -/
theorem isPeriodic_def (N : ℕ) (l : ℝ) (ω : Config) :
    IsPeriodic N l ω ↔
      ∀ x y : triangularLattice, ω (x + N • y) = ω x + (l * N : ℝ) • (y : Plane) := by rfl
@[simp, grind =] theorem isPeriodic_iff (N : ℕ) (l : ℝ) (ω : Config) :
    IsPeriodic N l ω ↔
      ∀ x y : triangularLattice, ω (x + N • y) = ω x + (l * N : ℝ) • (y : Plane) := by rfl

/-- Periodic extension of a finite-box configuration `ω₀ : BoxConfig N` (`1 ≤ N`) to `Config`. -/
noncomputable def periodicExtend (N : ℕ) (hN : 1 ≤ N) (l : ℝ) (ω₀ : BoxConfig N) : Config :=
  fun x ↦ ω₀ (modBoxLattice N hN x) + (l * N : ℝ) • (divBoxLattice N x : Plane)

/-- Definitional unfolding of `periodicExtend`. -/
theorem periodicExtend_def (N : ℕ) (hN : 1 ≤ N) (l : ℝ) (ω₀ : BoxConfig N)
    (x : triangularLattice) :
    periodicExtend N hN l ω₀ x =
      ω₀ (modBoxLattice N hN x) + (l * N : ℝ) • (divBoxLattice N x : Plane) := by rfl

/-- Restriction of a configuration `ω : Config` to `boxLattice N`. -/
def boxRestrict (N : ℕ) (ω : Config) : BoxConfig N := fun r ↦ ω r.1
@[simp, grind =] theorem boxRestrict_apply (N : ℕ) (ω : Config) (r : boxLattice N) :
    boxRestrict N ω r = ω r.1 := by rfl

/-- `periodicExtend N hN l ω₀` satisfies `IsPeriodic N l`. -/
theorem isPeriodic_periodicExtend (N : ℕ) (hN : 1 ≤ N) (l : ℝ) (ω₀ : BoxConfig N) :
    IsPeriodic N l (periodicExtend N hN l ω₀) := fun x y ↦ by
  rw [periodicExtend_def, periodicExtend_def, modBoxLattice_add_nsmul,
    divBoxLattice_add_nsmul N hN, AddSubgroup.coe_add, smul_add, add_assoc]

@[simp, grind =] theorem boxRestrict_periodicExtend (N : ℕ) (hN : 1 ≤ N) (l : ℝ)
    (ω₀ : BoxConfig N) : boxRestrict N (periodicExtend N hN l ω₀) = ω₀ := by
  ext r
  have hmod : modBoxLattice N hN r.1 = r := Subtype.ext (coe_modBoxLattice_of_mem hN r.2)
  simp [boxRestrict, periodicExtend_def, hmod, divBoxLattice_of_mem hN r.2]

/-- Extending the restriction of a periodic configuration recovers the configuration. -/
theorem periodicExtend_boxRestrict {N : ℕ} (hN : 1 ≤ N) {l : ℝ} {ω : Config}
    (hω : IsPeriodic N l ω) : periodicExtend N hN l (boxRestrict N ω) = ω := by
  ext x; conv_rhs => rw [eq_modBoxLattice_add_nsmul_divBoxLattice N hN x,
    hω (modBoxLattice N hN x).1 (divBoxLattice N x)]
  rfl

/-- Canonical equivalence `{ω : Config // IsPeriodic N l ω} ≃ BoxConfig N` (`1 ≤ N`). -/
noncomputable def periodicConfigEquiv (N : ℕ) (hN : 1 ≤ N) (l : ℝ) :
    {ω : Config // IsPeriodic N l ω} ≃ BoxConfig N where
  toFun ω := boxRestrict N ω.1
  invFun ω₀ := ⟨periodicExtend N hN l ω₀, isPeriodic_periodicExtend N hN l ω₀⟩
  left_inv ω := Subtype.ext (periodicExtend_boxRestrict hN ω.2)
  right_inv ω₀ := boxRestrict_periodicExtend N hN l ω₀

@[simp, grind =] theorem periodicConfigEquiv_apply (N : ℕ) (hN : 1 ≤ N) (l : ℝ)
    (ω : {ω : Config // IsPeriodic N l ω}) :
    periodicConfigEquiv N hN l ω = boxRestrict N ω.1 := by rfl
@[simp, grind =] theorem periodicConfigEquiv_symm_coe (N : ℕ) (hN : 1 ≤ N) (l : ℝ)
    (ω₀ : BoxConfig N) :
    ((periodicConfigEquiv N hN l).symm ω₀ : Config) = periodicExtend N hN l ω₀ := by rfl

/-- `periodicExtend N hN l` is measurable on the product Borel σ-fields. -/
theorem measurable_periodicExtend (N : ℕ) (hN : 1 ≤ N) (l : ℝ) :
    Measurable (periodicExtend N hN l) :=
  measurable_pi_iff.mpr fun x ↦ (measurable_pi_apply (modBoxLattice N hN x)).add measurable_const

/-- Scaled standard lattice configuration `ω_l(x) = l • x` (Section 3). -/
noncomputable def scaledStandardConfig (l : ℝ) : Config := fun x ↦ l • (x : Plane)
/-- Definitional unfolding of `scaledStandardConfig`. -/
theorem scaledStandardConfig_def (l : ℝ) (x : triangularLattice) :
    scaledStandardConfig l x = l • (x : Plane) := by rfl
@[simp, grind =] theorem scaledStandardConfig_apply (l : ℝ) (x : triangularLattice) :
    scaledStandardConfig l x = l • (x : Plane) := by rfl

/-- `scaledStandardConfig l` satisfies `IsPeriodic N l` for every `N` and `l`. -/
theorem isPeriodic_scaledStandardConfig (N : ℕ) (l : ℝ) :
    IsPeriodic N l (scaledStandardConfig l) := fun x y ↦ by
  simp only [scaledStandardConfig_apply, AddSubgroup.coe_add, AddSubmonoidClass.coe_nsmul,
    smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]

/-- Under `IsPeriodic N l ω`, bond displacements `ω x - ω y` are invariant under `N • q` shifts. -/
theorem IsPeriodic.sub_add_nsmul_eq {N : ℕ} {l : ℝ} {ω : Config} (hω : IsPeriodic N l ω)
    (x y q : triangularLattice) :
    ω (x + N • q) - ω (y + N • q) = ω x - ω y := by rw [hω x q, hω y q]; abel

end Papers.arxiv_1311_5523

end
