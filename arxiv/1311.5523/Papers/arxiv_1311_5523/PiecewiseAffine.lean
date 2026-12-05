module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexisz Tamás Gaál, "Long range order in a hard disk model in statistical mechanics",
arXiv:1311.5523 (v1), https://arxiv.org/abs/1311.5523, DOI: 10.1214/ECP.v19-3047.
Original paper copyright (c) 2013 Alexisz Tamás Gaál, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_1311_5523.ConfigSpace
public import Papers.arxiv_1311_5523.HeronBound
public import TauCeti.Analysis.Matrix.Frobenius
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Piecewise-Affine Extension and Per-Triangle Jacobian

This module formalizes the deterministic piecewise-affine extension `ω̂ : ℝ² → ℝ²` and the
constant per-triangle Jacobian matrix `∇ω̂(△)` from Sections 3 and 5 of arXiv:1311.5523v1:
lattice interpolation, exact barycentric formulas on closed lattice triangles, uniqueness of the
piecewise-affine extension, continuity, periodicity, Fréchet
differentiability on open triangles, edge-action and Heron image-area formulas, global and
quantitative Lipschitz bounds for periodic configurations, and the exact discrete telescoping
identity over `boxTriangles N`.

## Main declarations

- `affineExt`: continuous piecewise-affine extension `ω̂ : Plane → Plane` of a
  configuration `ω : Config`.
- `affineExt_closedTriangle`: barycentric affine formula on `closedTriangle x z`
  for `z ∈ {e1, tau}`.
- `existsUnique_affineExt`: uniqueness of `affineExt ω` among maps agreeing with
  `ω` on `triangularLattice` and affine on every closed lattice triangle.
- `continuous_affineExt`: continuity of `affineExt ω` on `Plane`.
- `affineExt_periodic_sub_smul`: periodicity of `ω̂(p) - l • p`.
- `triJacobian`, `triJacobianSet`: constant `2 × 2` Jacobian
  matrix `∇ω̂(△)` indexed by `(x, z)` or by `T : Set Plane`.
- `hasFDerivAt_affineExt`: Fréchet derivative of `affineExt ω` on
  `openTriangle x z`.
- `volume_image_affineExt_openTriangle`,
  `abs_det_triJacobian_mul_area_eq_heronArea`: image measure and Heron area
  identities on `openTriangle x z`.
- `exists_lip_bound_periodic_zero`,
  `lipschitz_affineExt_of_isPeriodic`: quantitative and global Lipschitz bounds.
- `sum_boxTriangles_triJacobianSet_sub_smul_one`: exact discrete telescoping sum
  `∑ T ∈ boxTriangles N, (∇ω̂(T) - l • 1) = 0`.

## Source correspondence

Corresponds to Section 3 (definition of `ω̂` and `∇ω̂`) and Section 5 (`\label{Nperiodic}`, and
discrete gradient mean identity) of arXiv:1311.5523v1.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Frobenius NNReal

namespace Papers.arxiv_1311_5523

/-! ### Piecewise-affine extension `ω̂` in lattice coordinates -/

/-- Piecewise-affine extension `ω̂ : Plane → Plane` of `ω : Config`, defined in triangular
lattice coordinates `(u, v) = latticeCoordEquiv p` (`i = ⌊u⌋`, `j = ⌊v⌋`, `s = u - i`,
`t = v - j`) on the lower-left (`s + t ≤ 1`) and upper-right (`1 < s + t`) unit triangles. -/
noncomputable def affineExt (ω : Config) (p : Plane) : Plane :=
  let uv := latticeCoordEquiv p
  let i : ℤ := ⌊uv.1⌋
  let j : ℤ := ⌊uv.2⌋
  let s : ℝ := uv.1 - i
  let t : ℝ := uv.2 - j
  if s + t ≤ 1 then
    (1 - s - t) • ω (latticeElem i j) + s • ω (latticeElem (i + 1) j) +
      t • ω (latticeElem i (j + 1))
  else
    (1 - t) • ω (latticeElem (i + 1) j) + (1 - s) • ω (latticeElem i (j + 1)) +
      (s + t - 1) • ω (latticeElem (i + 1) (j + 1))

/-- Definitional unfolding of the piecewise-affine extension `affineExt`. -/
theorem affineExt_def (ω : Config) (p : Plane) :
    affineExt ω p =
      let uv := latticeCoordEquiv p
      let i : ℤ := ⌊uv.1⌋
      let j : ℤ := ⌊uv.2⌋
      let s : ℝ := uv.1 - i
      let t : ℝ := uv.2 - j
      if s + t ≤ 1 then
        (1 - s - t) • ω (latticeElem i j) + s • ω (latticeElem (i + 1) j) +
          t • ω (latticeElem i (j + 1))
      else
        (1 - t) • ω (latticeElem (i + 1) j) + (1 - s) • ω (latticeElem i (j + 1)) +
          (s + t - 1) • ω (latticeElem (i + 1) (j + 1)) := by rfl

private lemma affineExt_unit_square (ω : Config) (i j : ℤ) {s t : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    affineExt ω (latticeCoordEquiv.symm ((i : ℝ) + s, (j : ℝ) + t)) =
      if s + t ≤ 1 then
        (1 - s - t) • ω (latticeElem i j) + s • ω (latticeElem (i + 1) j) +
          t • ω (latticeElem i (j + 1))
      else
        (1 - t) • ω (latticeElem (i + 1) j) + (1 - s) • ω (latticeElem i (j + 1)) +
          (s + t - 1) • ω (latticeElem (i + 1) (j + 1)) := by
  rw [affineExt_def]; simp only [latticeCoordEquiv.apply_symm_apply]
  rcases lt_or_eq_of_le hs1 with hs_lt | rfl <;> rcases lt_or_eq_of_le ht1 with ht_lt | rfl
  · have hi : ⌊(i : ℝ) + s⌋ = i := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have hj : ⌊(j : ℝ) + t⌋ = j := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    simp only [hi, hj, add_sub_cancel_left]
  · have hi : ⌊(i : ℝ) + s⌋ = i := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    have hj : ⌊(j : ℝ) + 1⌋ = j + 1 := by exact_mod_cast Int.floor_intCast (j + 1)
    simp only [hi, hj, Int.cast_add, Int.cast_one, add_sub_cancel_left, sub_self]
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · norm_num
    · simp only [show s + 0 ≤ 1 by linarith, show ¬(s + 1 ≤ 1) by linarith, ↓reduceIte]
      simp only [sub_zero, zero_smul, add_zero, zero_add, add_sub_cancel_right]
  · have hi : ⌊(i : ℝ) + 1⌋ = i + 1 := by exact_mod_cast Int.floor_intCast (i + 1)
    have hj : ⌊(j : ℝ) + t⌋ = j := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    simp only [hi, hj, Int.cast_add, Int.cast_one, add_sub_cancel_left, sub_self]
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · norm_num
    · simp only [show 0 + t ≤ 1 by linarith, show ¬(1 + t ≤ 1) by linarith, ↓reduceIte]
      simp only [sub_zero, zero_smul, add_zero]
  · have hi : ⌊(i : ℝ) + 1⌋ = i + 1 := by exact_mod_cast Int.floor_intCast (i + 1)
    have hj : ⌊(j : ℝ) + 1⌋ = j + 1 := by exact_mod_cast Int.floor_intCast (j + 1)
    simp only [hi, hj, Int.cast_add, Int.cast_one, sub_self]; norm_num

@[simp, grind =] theorem affineExt_coe_lattice (ω : Config) (x : triangularLattice) :
    affineExt ω (x : Plane) = ω x := by
  have hx : (x : Plane) =
      latticeCoordEquiv.symm (((latticeCoordInt x).1 : ℝ) + 0,
        ((latticeCoordInt x).2 : ℝ) + 0) := by
    rw [coe_eq_latticePt_latticeCoordInt x]; simp [latticePt_def]
  rw [hx, affineExt_unit_square ω _ _ le_rfl zero_le_one le_rfl zero_le_one]
  simp only [add_zero, zero_le_one, ↓reduceIte, sub_zero, one_smul, zero_smul]
  exact congrArg ω (latticeCoordInt.symm_apply_apply x)

/-- Membership helper: `z ∈ {e1, tau}` implies `z ∈ triangularLattice`. -/
theorem mem_triangularLattice_of_mem_pair {z : Plane} (hz : z ∈ ({e1, tau} : Set Plane)) :
    z ∈ triangularLattice := by
  rcases hz with rfl | rfl; exacts [e1_mem_triangularLattice, tau_mem_triangularLattice]

/-- Exact barycentric formula for `affineExt ω` on `closedTriangle x z` for `z ∈ {e1, tau}`. -/
theorem affineExt_closedTriangle (ω : Config) (x : triangularLattice) {z : Plane}
    (hz : z ∈ ({e1, tau} : Set Plane)) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t ≤ 1) :
    affineExt ω ((x : Plane) + s • z + t • planeMul tau z) =
      ω x + s • (ω (x + ⟨z, mem_triangularLattice_of_mem_pair hz⟩) - ω x) +
        t • (ω (x + ⟨planeMul tau z,
          planeMul_mem_triangularLattice_of_mem tau_mem_triangularLattice
            (mem_triangularLattice_of_mem_pair hz)⟩) - ω x) := by
  set a := (latticeCoordInt x).1; set b := (latticeCoordInt x).2
  have hx_el : x = latticeElem a b := (latticeCoordInt.symm_apply_apply x).symm
  rcases hz with rfl | rfl
  · have hp : (x : Plane) + s • e1 + t • planeMul tau e1 =
        latticeCoordEquiv.symm ((a : ℝ) + s, (b : ℝ) + t) := by
      rw [coe_eq_latticePt_latticeCoordInt x, planeMul_e1]
      simp only [latticePt_def, latticeCoordEquiv_symm_apply, a, b]; module
    rw [hp, affineExt_unit_square ω a b hs (by linarith) ht (by linarith)]
    simp only [hst, ↓reduceIte]
    have h1 (hmem) : x + ⟨e1, hmem⟩ = latticeElem (a + 1) b := Subtype.ext <| by
      simp only [AddSubgroup.coe_add, coe_eq_latticePt_latticeCoordInt x, coe_latticeElem,
        latticePt_def, Int.cast_add, Int.cast_one, a, b]; module
    have h2 (hmem) : x + ⟨planeMul tau e1, hmem⟩ = latticeElem a (b + 1) := Subtype.ext <| by
      simp only [AddSubgroup.coe_add, planeMul_e1, coe_eq_latticePt_latticeCoordInt x,
        coe_latticeElem, latticePt_def, Int.cast_add, Int.cast_one, a, b]; module
    rw [h1, h2, ← hx_el]; module
  · have hp : (x : Plane) + s • tau + t • planeMul tau tau =
        latticeCoordEquiv.symm (((a - 1 : ℤ) : ℝ) + (1 - t), (b : ℝ) + (s + t)) := by
      rw [coe_eq_latticePt_latticeCoordInt x, planeMul_tau_tau]
      simp only [latticePt_def, latticeCoordEquiv_symm_apply, Int.cast_sub, Int.cast_one, a, b]
      module
    rw [hp, affineExt_unit_square ω (a - 1) b (by linarith) (by linarith) (add_nonneg hs ht) hst]
    have hx' : latticeElem (a - 1 + 1) b = x := by rw [sub_add_cancel, ← hx_el]
    have h1 (hmem) : x + ⟨tau, hmem⟩ = latticeElem (a - 1 + 1) (b + 1) := Subtype.ext <| by
      rw [sub_add_cancel]; simp only [AddSubgroup.coe_add, coe_eq_latticePt_latticeCoordInt x,
        coe_latticeElem, latticePt_def, Int.cast_add, Int.cast_one, a, b]; module
    have h2 (hmem) : x + ⟨planeMul tau tau, hmem⟩ = latticeElem (a - 1) (b + 1) :=
      Subtype.ext <| by
        simp only [AddSubgroup.coe_add, planeMul_tau_tau, coe_eq_latticePt_latticeCoordInt x,
          coe_latticeElem, latticePt_def, Int.cast_add, Int.cast_sub, Int.cast_one, a, b]; module
    split_ifs with hdiag
    · obtain rfl : s = 0 := by linarith
      rw [show (1 - (1 - t) - (0 + t) : ℝ) = 0 by ring, zero_smul, zero_add, zero_add, hx', h2]
      module
    · rw [hx', h1, h2, show (1 - (s + t) : ℝ) = 1 - s - t by ring,
        show (1 - (1 - t) : ℝ) = t by ring, show ((1 - t) + (s + t) - 1 : ℝ) = s by ring]; module

/-- The closed lattice triangles `closedTriangle x z` (`x ∈ I`, `z ∈ {e1, tau}`) cover `Plane`. -/
theorem iUnion_closedTriangle :
    (⋃ (x : triangularLattice) (z ∈ ({e1, tau} : Set Plane)), closedTriangle x z) = Set.univ := by
  ext p; simp only [mem_iUnion, mem_univ, iff_true]
  set uv := latticeCoordEquiv p; set i := ⌊uv.1⌋; set j := ⌊uv.2⌋
  set s := uv.1 - i; set t := uv.2 - j
  have hp : p = latticeCoordEquiv.symm ((i : ℝ) + s, (j : ℝ) + t) := by
    conv_lhs => rw [← latticeCoordEquiv.symm_apply_apply p]
    congr 1; ext <;> simp [uv, i, j, s, t]
  rcases le_or_gt (s + t) 1 with hst | hst
  · refine ⟨latticeElem i j, e1, by simp, s, t, sub_nonneg.mpr (Int.floor_le uv.1),
      sub_nonneg.mpr (Int.floor_le uv.2), hst, ?_⟩
    rw [hp, planeMul_e1]; simp only [coe_latticeElem, latticePt_def, latticeCoordEquiv_symm_apply]
    module
  · refine ⟨latticeElem (i + 1) j, tau, by simp, s + t - 1, 1 - s, by linarith,
      by linarith [Int.lt_floor_add_one uv.1], by linarith [Int.lt_floor_add_one uv.2], ?_⟩
    rw [hp, planeMul_tau_tau]; simp only [coe_latticeElem, latticePt_def,
      latticeCoordEquiv_symm_apply, Int.cast_add, Int.cast_one]; module

@[simp, grind =] theorem affineExt_scaledStandardConfig (l : ℝ) (p : Plane) :
    affineExt (scaledStandardConfig l) p = l • p := by
  rcases mem_iUnion.mp (by rw [iUnion_closedTriangle]; trivial : p ∈ _) with ⟨x, hp⟩
  rcases mem_iUnion₂.mp hp with ⟨z, hz, s, t, hs, ht, hst, rfl⟩
  rw [affineExt_closedTriangle _ x hz hs ht hst]
  simp only [scaledStandardConfig_apply, AddSubgroup.coe_add]; module

@[simp, grind =] theorem affineExt_add (ω₁ ω₂ : Config) (p : Plane) :
    affineExt (ω₁ + ω₂) p = affineExt ω₁ p + affineExt ω₂ p := by
  simp only [affineExt_def, Pi.add_apply]; split_ifs <;> module

@[simp, grind =] theorem affineExt_sub (ω₁ ω₂ : Config) (p : Plane) :
    affineExt (ω₁ - ω₂) p = affineExt ω₁ p - affineExt ω₂ p := by
  simp only [affineExt_def, Pi.sub_apply]; split_ifs <;> module

@[simp, grind =] theorem affineExt_smul (c : ℝ) (ω : Config) (p : Plane) :
    affineExt (c • ω) p = c • affineExt ω p := by
  simp only [affineExt_def, Pi.smul_apply]; split_ifs <;> module

@[simp, grind =] theorem affineExt_zero (p : Plane) : affineExt 0 p = 0 := by
  simpa [show scaledStandardConfig 0 = 0 by ext x; simp] using affineExt_scaledStandardConfig 0 p

@[simp, grind =] theorem affineExt_neg (ω : Config) (p : Plane) :
    affineExt (-ω) p = -affineExt ω p := by simpa using affineExt_smul (-1 : ℝ) ω p

/-- Periodicity of `affineExt ω` under `IsPeriodic N l ω`. -/
theorem affineExt_periodic_add_nsmul {N : ℕ} {l : ℝ} {ω : Config} (hω : IsPeriodic N l ω)
    (p : Plane) (y : triangularLattice) :
    affineExt ω (p + (N : ℝ) • (y : Plane)) = affineExt ω p + (l * N : ℝ) • (y : Plane) := by
  set a := (latticeCoordInt y).1; set b := (latticeCoordInt y).2
  have huv : latticeCoordEquiv (p + (N : ℝ) • (y : Plane)) =
      ((latticeCoordEquiv p).1 + ((N : ℤ) * a : ℤ),
        (latticeCoordEquiv p).2 + ((N : ℤ) * b : ℤ)) := by
    rw [map_add, map_smul, latticeCoordEquiv_coe_lattice]; ext <;> simp [a, b]
  have hshift (i j : ℤ) : ω (latticeElem (i + (N : ℤ) * a) (j + (N : ℤ) * b)) =
      ω (latticeElem i j) + (l * N : ℝ) • (y : Plane) := by
    have heq : latticeElem (i + (N : ℤ) * a) (j + (N : ℤ) * b) = latticeElem i j + N • y := by
      apply latticeCoordInt.injective
      rw [latticeCoordInt_add, latticeCoordInt_nsmul, latticeCoordInt_latticeElem,
        latticeCoordInt_latticeElem]; ext <;> simp [a, b]
    rw [heq, hω _ y]
  rw [affineExt_def, affineExt_def]; simp only [huv, Int.floor_add_intCast, Int.cast_add]
  rw [show (latticeCoordEquiv p).1 + (((N : ℤ) * a : ℤ) : ℝ) -
        ((⌊(latticeCoordEquiv p).1⌋ : ℝ) + (((N : ℤ) * a : ℤ) : ℝ)) =
        (latticeCoordEquiv p).1 - ⌊(latticeCoordEquiv p).1⌋ by ring,
      show (latticeCoordEquiv p).2 + (((N : ℤ) * b : ℤ) : ℝ) -
        ((⌊(latticeCoordEquiv p).2⌋ : ℝ) + (((N : ℤ) * b : ℤ) : ℝ)) =
        (latticeCoordEquiv p).2 - ⌊(latticeCoordEquiv p).2⌋ by ring,
      show ⌊(latticeCoordEquiv p).1⌋ + (N : ℤ) * a + 1 =
        (⌊(latticeCoordEquiv p).1⌋ + 1) + (N : ℤ) * a by ring,
      show ⌊(latticeCoordEquiv p).2⌋ + (N : ℤ) * b + 1 =
        (⌊(latticeCoordEquiv p).2⌋ + 1) + (N : ℤ) * b by ring]
  simp only [hshift]; split_ifs <;> module

/-- Equation: `p ↦ affineExt ω p - l • p` is `N I`-periodic under
`IsPeriodic N l ω`. -/
theorem affineExt_periodic_sub_smul {N : ℕ} {l : ℝ} {ω : Config} (hω : IsPeriodic N l ω)
    (p : Plane) (y : triangularLattice) :
    affineExt ω (p + (N : ℝ) • (y : Plane)) - l • (p + (N : ℝ) • (y : Plane)) =
      affineExt ω p - l • p := by
  rw [affineExt_periodic_add_nsmul hω p y, smul_add, smul_smul]; abel

/-! ### Constant per-triangle Jacobian matrix `triJacobian` and uniqueness of `ω̂` -/

/-- Linear map `v ↦ conj(z) * v` on `Plane`, inverse to `planeMul z` when `‖z‖ = 1`. -/
noncomputable def conjPlaneMulLin (z : Plane) : Plane →ₗ[ℝ] Plane where
  toFun v := mkPlane (z 0 * v 0 + z 1 * v 1) (z 0 * v 1 - z 1 * v 0)
  map_add' u v := by apply plane_ext <;> simp <;> ring
  map_smul' c v := by apply plane_ext <;> simp <;> ring

private lemma conjPlaneMulLin_self {z : Plane} (hz : z ∈ ({e1, tau} : Set Plane)) :
    conjPlaneMulLin z z = e1 := by
  have hsq : z 0 ^ 2 + z 1 ^ 2 = 1 := by rw [← plane_norm_sq]; rcases hz with rfl | rfl <;> simp
  apply plane_ext
  · simp only [conjPlaneMulLin, LinearMap.coe_mk, AddHom.coe_mk, mkPlane_apply_zero, e1_zero]
    linear_combination hsq
  · simp only [conjPlaneMulLin, LinearMap.coe_mk, AddHom.coe_mk, mkPlane_apply_one, e1_one]; ring

private lemma conjPlaneMulLin_tau_mul {z : Plane} (hz : z ∈ ({e1, tau} : Set Plane)) :
    conjPlaneMulLin z (planeMul tau z) = tau := by
  have hsq : z 0 ^ 2 + z 1 ^ 2 = 1 := by rw [← plane_norm_sq]; rcases hz with rfl | rfl <;> simp
  apply plane_ext
  · simp only [conjPlaneMulLin, LinearMap.coe_mk, AddHom.coe_mk, mkPlane_apply_zero,
      planeMul_apply_zero, planeMul_apply_one, tau_zero]; linear_combination (1 / 2) * hsq
  · simp only [conjPlaneMulLin, LinearMap.coe_mk, AddHom.coe_mk, mkPlane_apply_one,
      planeMul_apply_zero, planeMul_apply_one, tau_one]; linear_combination (√3 / 2) * hsq

private lemma eq_coord_span_of_mem_pair {z : Plane} (hz : z ∈ ({e1, tau} : Set Plane))
    (v : Plane) :
    v = (latticeCoordEquiv (conjPlaneMulLin z v)).1 • z +
      (latticeCoordEquiv (conjPlaneMulLin z v)).2 • planeMul tau z := by
  have hsq : z 0 ^ 2 + z 1 ^ 2 = 1 := by rw [← plane_norm_sq]; rcases hz with rfl | rfl <;> simp
  have hv : planeMul z (conjPlaneMulLin z v) = v := by
    apply plane_ext
    · simp only [planeMul_apply_zero, conjPlaneMulLin, LinearMap.coe_mk, AddHom.coe_mk,
        mkPlane_apply_zero, mkPlane_apply_one]; linear_combination v 0 * hsq
    · simp only [planeMul_apply_one, conjPlaneMulLin, LinearMap.coe_mk, AddHom.coe_mk,
        mkPlane_apply_zero, mkPlane_apply_one]; linear_combination v 1 * hsq
  conv_lhs => rw [← hv, ← latticeCoordEquiv.symm_apply_apply (conjPlaneMulLin z v)]
  rw [latticeCoordEquiv_symm_apply, planeMul_add, planeMul_smul, planeMul_smul, planeMul_e1,
    planeMul_comm z tau]

/-- Linear map representing the constant derivative of `affineExt ω` on `openTriangle x z`. -/
noncomputable def triLinMap (ω : Config) (x : triangularLattice) (z : Plane) :
    Plane →ₗ[ℝ] Plane where
  toFun v :=
    let ab := latticeCoordEquiv (conjPlaneMulLin z v)
    ab.1 • (affineExt ω ((x : Plane) + z) - ω x) +
      ab.2 • (affineExt ω ((x : Plane) + planeMul tau z) - ω x)
  map_add' u v := by simp only [map_add, Prod.fst_add, Prod.snd_add]; module
  map_smul' c v := by
    simp only [map_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; module

/-- Constant `2 × 2` Jacobian matrix `∇ω̂(△_{x, z})` of `affineExt ω` on `openTriangle x z`. -/
noncomputable def triJacobian (ω : Config) (x : triangularLattice) (z : Plane) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.toEuclideanLin.symm (triLinMap ω x z)

@[simp, grind =] theorem toEuclideanLin_triJacobian_self (ω : Config) (x : triangularLattice)
    {z : Plane} (hz : z ∈ ({e1, tau} : Set Plane)) :
    Matrix.toEuclideanLin (triJacobian ω x z) z =
      ω (x + ⟨z, mem_triangularLattice_of_mem_pair hz⟩) - ω x := by
  rw [triJacobian, LinearEquiv.apply_symm_apply]
  change (latticeCoordEquiv (conjPlaneMulLin z z)).1 • (affineExt ω ((x : Plane) + z) - ω x) +
    (latticeCoordEquiv (conjPlaneMulLin z z)).2 •
      (affineExt ω ((x : Plane) + planeMul tau z) - ω x) = _
  rw [conjPlaneMulLin_self hz, latticeCoordEquiv_e1, one_smul, zero_smul, add_zero]
  have hcoe : (x : Plane) + z =
      ((x + ⟨z, mem_triangularLattice_of_mem_pair hz⟩ : triangularLattice) : Plane) := rfl
  rw [hcoe, affineExt_coe_lattice]

@[simp, grind =] theorem toEuclideanLin_triJacobian_tau_mul (ω : Config) (x : triangularLattice)
    {z : Plane} (hz : z ∈ ({e1, tau} : Set Plane)) :
    Matrix.toEuclideanLin (triJacobian ω x z) (planeMul tau z) =
      ω (x + ⟨planeMul tau z,
        planeMul_mem_triangularLattice_of_mem tau_mem_triangularLattice
          (mem_triangularLattice_of_mem_pair hz)⟩) - ω x := by
  rw [triJacobian, LinearEquiv.apply_symm_apply]
  change (latticeCoordEquiv (conjPlaneMulLin z (planeMul tau z))).1 •
      (affineExt ω ((x : Plane) + z) - ω x) +
    (latticeCoordEquiv (conjPlaneMulLin z (planeMul tau z))).2 •
      (affineExt ω ((x : Plane) + planeMul tau z) - ω x) = _
  rw [conjPlaneMulLin_tau_mul hz, latticeCoordEquiv_tau, zero_smul, one_smul, zero_add]
  have hcoe : (x : Plane) + planeMul tau z =
      ((x + ⟨planeMul tau z, planeMul_mem_triangularLattice_of_mem tau_mem_triangularLattice
        (mem_triangularLattice_of_mem_pair hz)⟩ : triangularLattice) : Plane) := rfl
  rw [hcoe, affineExt_coe_lattice]

/-- Edge-action identity of `triJacobian ω x z` along `z - τ z` (`z ∈ {e1, tau}`). -/
theorem toEuclideanLin_triJacobian_sub (ω : Config) (x : triangularLattice)
    {z : Plane} (hz : z ∈ ({e1, tau} : Set Plane)) :
    Matrix.toEuclideanLin (triJacobian ω x z) (z - planeMul tau z) =
      ω (x + ⟨z, mem_triangularLattice_of_mem_pair hz⟩) -
        ω (x + ⟨planeMul tau z,
          planeMul_mem_triangularLattice_of_mem tau_mem_triangularLattice
            (mem_triangularLattice_of_mem_pair hz)⟩) := by
  rw [map_sub, toEuclideanLin_triJacobian_self ω x hz, toEuclideanLin_triJacobian_tau_mul ω x hz]
  abel

/-- On `closedTriangle x z` (`z ∈ {e1, tau}`), `affineExt ω` coincides with
`q ↦ ω x + Matrix.toEuclideanLin (triJacobian ω x z) (q - x)`. -/
theorem affineExt_eq_affine_on_closedTriangle (ω : Config) (x : triangularLattice)
    {z : Plane} (hz : z ∈ ({e1, tau} : Set Plane)) {q : Plane} (hq : q ∈ closedTriangle x z) :
    affineExt ω q = ω x + Matrix.toEuclideanLin (triJacobian ω x z) (q - (x : Plane)) := by
  rcases hq with ⟨s, t, hs, ht, hst, rfl⟩
  rw [affineExt_closedTriangle ω x hz hs ht hst, add_assoc (x : Plane), add_sub_cancel_left,
    map_add, map_smul, map_smul, toEuclideanLin_triJacobian_self ω x hz,
    toEuclideanLin_triJacobian_tau_mul ω x hz, add_assoc]

/-- Canonical `AffineMap` agreeing with `affineExt ω` on `closedTriangle x z`. -/
noncomputable def triAffineMap (ω : Config) (x : triangularLattice) (z : Plane) :
    Plane →ᵃ[ℝ] Plane where
  toFun q := ω x + Matrix.toEuclideanLin (triJacobian ω x z) (q - (x : Plane))
  linear := Matrix.toEuclideanLin (triJacobian ω x z)
  map_vadd' q v := by simp only [vadd_eq_add]; rw [add_sub_assoc, map_add]; abel

/-- Uniqueness characterization of `affineExt ω`: `affineExt ω` is the unique map `Plane → Plane`
agreeing with `ω` on `triangularLattice` and affine on `closedTriangle x z` for every `x ∈ I`
and `z ∈ {e1, tau}`. -/
theorem existsUnique_affineExt (ω : Config) :
    ∃! f : Plane → Plane,
      (∀ x : triangularLattice, f x = ω x) ∧
        ∀ x : triangularLattice, ∀ z ∈ ({e1, tau} : Set Plane),
          ∃ A : Plane →ᵃ[ℝ] Plane, Set.EqOn f A (closedTriangle x z) := by
  refine ⟨affineExt ω, ⟨affineExt_coe_lattice ω, fun x z hz ↦
    ⟨triAffineMap ω x z, fun q hq ↦ affineExt_eq_affine_on_closedTriangle ω x hz hq⟩⟩, ?_⟩
  rintro f ⟨hlat, haff⟩; funext p
  rcases mem_iUnion.mp (by rw [iUnion_closedTriangle]; trivial : p ∈ _) with ⟨x, hp⟩
  rcases mem_iUnion₂.mp hp with ⟨z, hz, s, t, hs, ht, hst, rfl⟩
  rcases haff x z hz with ⟨A, hEq⟩
  have hA0 : A (x : Plane) = ω x :=
    (hEq ⟨0, 0, le_rfl, le_rfl, by norm_num, by simp⟩).symm.trans (hlat x)
  have hA_edge {v : Plane} (hv : v ∈ triangularLattice)
      (hmem : (x : Plane) + v ∈ closedTriangle x z) :
      A.linear v = ω (x + ⟨v, hv⟩) - ω x := by
    have := A.map_vadd (x : Plane) v; simp only [vadd_eq_add] at this
    have hf_edge : f ((x : Plane) + v) = ω (x + ⟨v, hv⟩) := hlat (x + ⟨v, hv⟩)
    rw [add_comm v (x : Plane), ← hEq hmem, hf_edge, hA0] at this
    exact eq_sub_of_add_eq this.symm
  have hA1 := hA_edge (mem_triangularLattice_of_mem_pair hz)
    ⟨1, 0, zero_le_one, le_rfl, by norm_num, by simp⟩
  have hA2 := hA_edge (planeMul_mem_triangularLattice_of_mem tau_mem_triangularLattice
    (mem_triangularLattice_of_mem_pair hz)) ⟨0, 1, le_rfl, zero_le_one, by norm_num, by simp⟩
  rw [hEq ⟨s, t, hs, ht, hst, rfl⟩, affineExt_closedTriangle ω x hz hs ht hst]
  have hvadd := A.map_vadd (x : Plane) (s • z + t • planeMul tau z)
  simp only [vadd_eq_add, map_add, map_smul, hA0, hA1, hA2] at hvadd
  calc A ((x : Plane) + s • z + t • planeMul tau z)
      = A ((s • z + t • planeMul tau z) + (x : Plane)) := by congr 1; abel
    _ = _ := by rw [hvadd]; abel

/-- Fréchet derivative of `affineExt ω` at any interior point `p ∈ openTriangle x z`
(`z ∈ {e1, tau}`). -/
theorem hasFDerivAt_affineExt (ω : Config) (x : triangularLattice) {z : Plane}
    (hz : z ∈ ({e1, tau} : Set Plane)) {p : Plane} (hp : p ∈ openTriangle x z) :
    HasFDerivAt (affineExt ω)
      (Matrix.toEuclideanLin (triJacobian ω x z)).toContinuousLinearMap p := by
  set A := (Matrix.toEuclideanLin (triJacobian ω x z)).toContinuousLinearMap
  refine ((hasFDerivAt_const_add_iff (ω x - A (x : Plane))).mpr
    A.hasFDerivAt).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_openTriangle x hz).mem_nhds hp] with q hq
  rw [affineExt_eq_affine_on_closedTriangle ω x hz (openTriangle_subset_closedTriangle x z hq)]
  change ω x + A (q - (x : Plane)) = (ω x - A (x : Plane)) + A q
  rw [map_sub]; abel

/-- Constant Jacobian matrix `∇ω̂(T)` indexed by a triangle set `T : Set Plane`. -/
noncomputable def triJacobianSet (ω : Config) (T : Set Plane) : Matrix (Fin 2) (Fin 2) ℝ := by
  classical
  exact if h : ∃ xz : triangularLattice × Plane,
      xz.2 ∈ ({e1, tau} : Set Plane) ∧ T = openTriangle xz.1 xz.2 then
    triJacobian ω h.choose.1 h.choose.2
  else 0

@[simp, grind =] theorem triJacobianSet_openTriangle (ω : Config) (x : triangularLattice)
    {z : Plane} (hz : z ∈ ({e1, tau} : Set Plane)) :
    triJacobianSet ω (openTriangle x z) = triJacobian ω x z := by
  classical
  have hex : ∃ xz : triangularLattice × Plane,
      xz.2 ∈ ({e1, tau} : Set Plane) ∧ openTriangle x z = openTriangle xz.1 xz.2 :=
    ⟨(x, z), hz, rfl⟩
  simp only [triJacobianSet, hex, ↓reduceDIte]
  rcases (openTriangle_inj hz hex.choose_spec.1).mp hex.choose_spec.2 with ⟨hx, hzeq⟩
  rw [← hx, ← hzeq]

@[simp, grind =] theorem triJacobian_scaledStandardConfig (l : ℝ) (x : triangularLattice)
    {z : Plane} (hz : z ∈ ({e1, tau} : Set Plane)) :
    triJacobian (scaledStandardConfig l) x z = l • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  apply Matrix.toEuclideanLin.injective; refine LinearMap.ext fun v ↦ ?_
  rw [eq_coord_span_of_mem_pair hz v]
  simp only [map_add, map_smul, toEuclideanLin_triJacobian_self _ x hz,
    toEuclideanLin_triJacobian_tau_mul _ x hz, scaledStandardConfig_apply, AddSubgroup.coe_add,
    Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply]; module

/-! ### Image-area and Heron identities on `openTriangle x z` -/

private noncomputable def colMat (a b : Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match j with | 0 => a i | 1 => b i

private lemma det_colMat (a b : Plane) : (colMat a b).det = a 0 * b 1 - a 1 * b 0 := by
  rw [Matrix.det_fin_two]; simp [colMat]; ring

private lemma mul_colMat (J : Matrix (Fin 2) (Fin 2) ℝ) (a b : Plane) :
    J * colMat a b = colMat (Matrix.toEuclideanLin J a) (Matrix.toEuclideanLin J b) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [colMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct]

private lemma det_colMat_z_tau {z : Plane} (hz : z ∈ ({e1, tau} : Set Plane)) :
    (colMat z (planeMul tau z)).det = √3 / 2 := by
  rw [det_colMat]
  have hsq : z 0 ^ 2 + z 1 ^ 2 = 1 := by rw [← plane_norm_sq]; rcases hz with rfl | rfl <;> simp
  simp only [planeMul_apply_zero, planeMul_apply_one, tau_zero, tau_one]
  linear_combination (√3 / 2) * hsq

/-- Signed determinant identity for `triJacobian ω x z` (`z ∈ {e1, tau}`). -/
theorem det_triJacobian_mul_sqrt3_div_two (ω : Config) (x : triangularLattice) {z : Plane}
    (hz : z ∈ ({e1, tau} : Set Plane)) :
    (triJacobian ω x z).det * (√3 / 2) =
      let u₁ := ω (x + ⟨z, mem_triangularLattice_of_mem_pair hz⟩) - ω x
      let u₂ := ω (x + ⟨planeMul tau z,
        planeMul_mem_triangularLattice_of_mem tau_mem_triangularLattice
          (mem_triangularLattice_of_mem_pair hz)⟩) - ω x
      u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 := by
  rw [← det_colMat_z_tau hz, ← Matrix.det_mul, mul_colMat,
    toEuclideanLin_triJacobian_self ω x hz, toEuclideanLin_triJacobian_tau_mul ω x hz, det_colMat]

/-- Image-measure formula on `openTriangle x z` (`z ∈ {e1, tau}`). -/
theorem volume_image_affineExt_openTriangle (ω : Config) (x : triangularLattice) {z : Plane}
    (hz : z ∈ ({e1, tau} : Set Plane)) :
    volume (affineExt ω '' openTriangle x z) =
      ENNReal.ofReal (|(triJacobian ω x z).det| * (√3 / 4)) := by
  set L := Matrix.toEuclideanLin (triJacobian ω x z)
  have himg : affineExt ω '' openTriangle x z =
      ((ω x - L (x : Plane)) + ·) '' (L '' openTriangle x z) := by
    rw [image_image]; refine image_congr fun q hq ↦ ?_
    rw [affineExt_eq_affine_on_closedTriangle ω x hz (openTriangle_subset_closedTriangle x z hq)]
    simp only [map_sub]; abel
  rw [himg, image_add_left, measure_preimage_add, volume.addHaar_image_linearMap,
    LinearMap.det_toLpLin, volume_openTriangle x hz, ← ENNReal.ofReal_mul (abs_nonneg _)]

/-- Heron area identity for the deformed triangle image. -/
theorem abs_det_triJacobian_mul_area_eq_heronArea (ω : Config) (x : triangularLattice)
    {z : Plane} (hz : z ∈ ({e1, tau} : Set Plane)) :
    |(triJacobian ω x z).det| * (√3 / 4) =
      heronArea
        ‖ω (x + ⟨z, mem_triangularLattice_of_mem_pair hz⟩) - ω x‖
        ‖ω (x + ⟨planeMul tau z,
          planeMul_mem_triangularLattice_of_mem tau_mem_triangularLattice
            (mem_triangularLattice_of_mem_pair hz)⟩) - ω x‖
        ‖ω (x + ⟨z, mem_triangularLattice_of_mem_pair hz⟩) -
          ω (x + ⟨planeMul tau z,
            planeMul_mem_triangularLattice_of_mem tau_mem_triangularLattice
              (mem_triangularLattice_of_mem_pair hz)⟩)‖ := by
  set u₁ := ω (x + ⟨z, mem_triangularLattice_of_mem_pair hz⟩) - ω x
  set u₂ := ω (x + ⟨planeMul tau z,
    planeMul_mem_triangularLattice_of_mem tau_mem_triangularLattice
      (mem_triangularLattice_of_mem_pair hz)⟩) - ω x
  rw [show ω (x + ⟨z, mem_triangularLattice_of_mem_pair hz⟩) -
      ω (x + ⟨planeMul tau z, _⟩) = u₁ - u₂ by simp only [u₁, u₂]; abel,
    heronArea_eq_half_abs_det u₁ u₂]
  have hdet := congrArg abs (det_triJacobian_mul_sqrt3_div_two ω x hz)
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ √3 / 2)] at hdet; linarith

/-! ### Continuity and quantitative/global Lipschitz bounds -/

private lemma two_piece_lip {g : ℝ → Plane} {a₁ b₁ a₂ b₂ : Plane} {c K : ℝ}
    (hjoin : a₁ + c • b₁ = a₂ + c • b₂) (hb₁ : ‖b₁‖ ≤ K) (hb₂ : ‖b₂‖ ≤ K)
    (hleft : ∀ s, s ≤ c → g s = a₁ + s • b₁) (hright : ∀ s, c < s → g s = a₂ + s • b₂)
    (s₁ s₂ : ℝ) : ‖g s₂ - g s₁‖ ≤ K * |s₂ - s₁| := by
  have hright' (s : ℝ) (hs : c ≤ s) : g s = a₂ + s • b₂ := by
    rcases eq_or_lt_of_le hs with rfl | hlt; · rw [hleft c le_rfl, hjoin]
    · exact hright s hlt
  wlog hle : s₁ ≤ s₂ generalizing s₁ s₂
  · rw [norm_sub_rev, abs_sub_comm]; exact this s₂ s₁ (le_of_not_ge hle)
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  rcases le_or_gt s₂ c with hs₂ | hs₂
  · rw [hleft s₂ hs₂, hleft s₁ (hle.trans hs₂),
      show (a₁ + s₂ • b₁) - (a₁ + s₁ • b₁) = (s₂ - s₁) • b₁ by module,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle), mul_comm]
    exact mul_le_mul_of_nonneg_right hb₁ (sub_nonneg.mpr hle)
  · rcases le_or_gt c s₁ with hs₁ | hs₁
    · rw [hright' s₂ hs₂.le, hright' s₁ hs₁,
        show (a₂ + s₂ • b₂) - (a₂ + s₁ • b₂) = (s₂ - s₁) • b₂ by module,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle), mul_comm]
      exact mul_le_mul_of_nonneg_right hb₂ (sub_nonneg.mpr hle)
    · calc ‖g s₂ - g s₁‖ ≤ ‖g s₂ - g c‖ + ‖g c - g s₁‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ K * (s₂ - c) + K * (c - s₁) := by
            gcongr
            · rw [hright' s₂ hs₂.le, hright' c le_rfl,
                show (a₂ + s₂ • b₂) - (a₂ + c • b₂) = (s₂ - c) • b₂ by module,
                norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), mul_comm]
              exact mul_le_mul_of_nonneg_right hb₂ (by linarith)
            · rw [hleft c le_rfl, hleft s₁ hs₁.le,
                show (a₁ + c • b₁) - (a₁ + s₁ • b₁) = (c - s₁) • b₁ by module,
                norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), mul_comm]
              exact mul_le_mul_of_nonneg_right hb₁ (by linarith)
        _ = K * (s₂ - s₁) := by ring

private noncomputable def cellInterp (w00 w10 w01 w11 : Plane) (s t : ℝ) : Plane :=
  if s + t ≤ 1 then (1 - s - t) • w00 + s • w10 + t • w01
  else (1 - t) • w10 + (1 - s) • w01 + (s + t - 1) • w11

private lemma cellInterp_lip (w00 w10 w01 w11 : Plane) {M : ℝ}
    (h00 : ‖w00‖ ≤ M) (h10 : ‖w10‖ ≤ M) (h01 : ‖w01‖ ≤ M) (h11 : ‖w11‖ ≤ M)
    (s₁ t₁ s₂ t₂ : ℝ) :
    ‖cellInterp w00 w10 w01 w11 s₁ t₁ - cellInterp w00 w10 w01 w11 s₂ t₂‖ ≤
      2 * M * (|s₁ - s₂| + |t₁ - t₂|) := by
  have hh : ‖cellInterp w00 w10 w01 w11 s₁ t₁ - cellInterp w00 w10 w01 w11 s₂ t₁‖ ≤
      2 * M * |s₁ - s₂| :=
    two_piece_lip (g := fun s ↦ cellInterp w00 w10 w01 w11 s t₁) (c := 1 - t₁) (K := 2 * M)
      (a₁ := (1 - t₁) • w00 + t₁ • w01) (b₁ := w10 - w00)
      (a₂ := (1 - t₁) • w10 + w01 + (t₁ - 1) • w11) (b₂ := w11 - w01)
      (by module) (by linarith [norm_sub_le w10 w00]) (by linarith [norm_sub_le w11 w01])
      (fun s hs ↦ by simp only [cellInterp, show s + t₁ ≤ 1 by linarith, ↓reduceIte]; module)
      (fun s hs ↦ by simp only [cellInterp, show ¬(s + t₁ ≤ 1) by linarith, ↓reduceIte]; module)
      s₂ s₁
  have hv : ‖cellInterp w00 w10 w01 w11 s₂ t₁ - cellInterp w00 w10 w01 w11 s₂ t₂‖ ≤
      2 * M * |t₁ - t₂| :=
    two_piece_lip (g := fun t ↦ cellInterp w00 w10 w01 w11 s₂ t) (c := 1 - s₂) (K := 2 * M)
      (a₁ := (1 - s₂) • w00 + s₂ • w10) (b₁ := w01 - w00)
      (a₂ := w10 + (1 - s₂) • w01 + (s₂ - 1) • w11) (b₂ := w11 - w10)
      (by module) (by linarith [norm_sub_le w01 w00]) (by linarith [norm_sub_le w11 w10])
      (fun t ht ↦ by simp only [cellInterp, show s₂ + t ≤ 1 by linarith, ↓reduceIte]; module)
      (fun t ht ↦ by simp only [cellInterp, show ¬(s₂ + t ≤ 1) by linarith, ↓reduceIte]; module)
      t₂ t₁
  calc ‖cellInterp w00 w10 w01 w11 s₁ t₁ - cellInterp w00 w10 w01 w11 s₂ t₂‖
      ≤ ‖cellInterp w00 w10 w01 w11 s₁ t₁ - cellInterp w00 w10 w01 w11 s₂ t₁‖ +
        ‖cellInterp w00 w10 w01 w11 s₂ t₁ - cellInterp w00 w10 w01 w11 s₂ t₂‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 * M * |s₁ - s₂| + 2 * M * |t₁ - t₂| := add_le_add hh hv
    _ = 2 * M * (|s₁ - s₂| + |t₁ - t₂|) := by ring

private lemma unit_square_lip (ω : Config) (i j : ℤ) {M : ℝ}
    (h00 : ‖ω (latticeElem i j)‖ ≤ M) (h10 : ‖ω (latticeElem (i + 1) j)‖ ≤ M)
    (h01 : ‖ω (latticeElem i (j + 1))‖ ≤ M) (h11 : ‖ω (latticeElem (i + 1) (j + 1))‖ ≤ M)
    {u₁ v₁ u₂ v₂ : ℝ}
    (hu₁ : (i : ℝ) ≤ u₁ ∧ u₁ ≤ i + 1) (hv₁ : (j : ℝ) ≤ v₁ ∧ v₁ ≤ j + 1)
    (hu₂ : (i : ℝ) ≤ u₂ ∧ u₂ ≤ i + 1) (hv₂ : (j : ℝ) ≤ v₂ ∧ v₂ ≤ j + 1) :
    ‖affineExt ω (latticeCoordEquiv.symm (u₁, v₁)) -
        affineExt ω (latticeCoordEquiv.symm (u₂, v₂))‖ ≤
      2 * M * (|u₁ - u₂| + |v₁ - v₂|) := by
  have heq (u v : ℝ) (hu : (i : ℝ) ≤ u ∧ u ≤ i + 1) (hv : (j : ℝ) ≤ v ∧ v ≤ j + 1) :
      affineExt ω (latticeCoordEquiv.symm (u, v)) =
        cellInterp (ω (latticeElem i j)) (ω (latticeElem (i + 1) j))
          (ω (latticeElem i (j + 1))) (ω (latticeElem (i + 1) (j + 1))) (u - i) (v - j) := by
    have hp : (u, v) = ((i : ℝ) + (u - i), (j : ℝ) + (v - j)) := by ext <;> simp
    rw [hp, affineExt_unit_square ω i j (by linarith) (by linarith) (by linarith) (by linarith)]
    rfl
  rw [heq u₁ v₁ hu₁ hv₁, heq u₂ v₂ hu₂ hv₂,
    show |u₁ - u₂| = |(u₁ - i) - (u₂ - i)| by ring_nf,
    show |v₁ - v₂| = |(v₁ - j) - (v₂ - j)| by ring_nf]
  exact cellInterp_lip _ _ _ _ h00 h10 h01 h11 _ _ _ _

/-- `affineExt ω` is continuous on `Plane` for every configuration `ω : Config`. -/
theorem continuous_affineExt (ω : Config) : Continuous (affineExt ω) := by
  set F : ℝ × ℝ → Plane := fun uv ↦ affineExt ω (latticeCoordEquiv.symm uv)
  have hF_cell (i j : ℤ) : ContinuousOn F (Icc (i : ℝ) (i + 1) ×ˢ Icc (j : ℝ) (j + 1)) := by
    rw [Metric.continuousOn_iff]; intro ⟨u₁, v₁⟩ ⟨hu₁, hv₁⟩ ε hε; dsimp only at hu₁ hv₁
    set M := ‖ω (latticeElem i j)‖ + ‖ω (latticeElem (i + 1) j)‖ +
      ‖ω (latticeElem i (j + 1))‖ + ‖ω (latticeElem (i + 1) (j + 1))‖
    have hM : 0 ≤ M := by positivity
    refine ⟨ε / (4 * M + 1), div_pos hε (by positivity), fun ⟨u₂, v₂⟩ ⟨hu₂, hv₂⟩ hd ↦ ?_⟩
    dsimp only [F] at hu₂ hv₂ ⊢
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hd; dsimp only at hd
    rw [dist_eq_norm, norm_sub_rev]
    have n00 := norm_nonneg (ω (latticeElem i j))
    have n10 := norm_nonneg (ω (latticeElem (i + 1) j))
    have n01 := norm_nonneg (ω (latticeElem i (j + 1)))
    have n11 := norm_nonneg (ω (latticeElem (i + 1) (j + 1)))
    have hb := unit_square_lip ω i j (M := M) (by linarith) (by linarith) (by linarith)
      (by linarith) hu₁ hv₁ hu₂ hv₂
    have hsum : |u₁ - u₂| + |v₁ - v₂| < 2 * (ε / (4 * M + 1)) := by
      rw [abs_sub_comm u₁ u₂, abs_sub_comm v₁ v₂]; linarith [hd.1, hd.2]
    have hmul := mul_le_mul_of_nonneg_left hsum.le (by positivity : 0 ≤ 2 * M)
    have hlt : 2 * M * (2 * (ε / (4 * M + 1))) < ε := by
      rw [show 2 * M * (2 * (ε / (4 * M + 1))) = 4 * M * ε / (4 * M + 1) by ring,
        div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  have hF : Continuous F := by
    rw [continuous_iff_continuousAt]; rintro ⟨u₀, v₀⟩
    set i := ⌊u₀⌋; set j := ⌊v₀⌋
    have hcl (a b : ℤ) : IsClosed (Icc (a : ℝ) (a + 1) ×ˢ Icc (b : ℝ) (b + 1)) :=
      isClosed_Icc.prod isClosed_Icc
    have hall := ((hF_cell (i - 1) (j - 1)).union_of_isClosed (hF_cell i (j - 1))
        (hcl _ _) (hcl _ _)).union_of_isClosed
      ((hF_cell (i - 1) j).union_of_isClosed (hF_cell i j) (hcl _ _) (hcl _ _))
      ((hcl _ _).union (hcl _ _)) ((hcl _ _).union (hcl _ _))
    refine hall.continuousAt (Filter.mem_of_superset
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
        (s := Ioo ((i : ℝ) - 1) (i + 1) ×ˢ Ioo ((j : ℝ) - 1) (j + 1))
        ⟨⟨by linarith [Int.floor_le u₀], Int.lt_floor_add_one u₀⟩,
          ⟨by linarith [Int.floor_le v₀], Int.lt_floor_add_one v₀⟩⟩) ?_)
    rintro ⟨u, v⟩ ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
    rcases le_or_gt u i with hui | hui <;> rcases le_or_gt v j with hvj | hvj
    · left; left; exact ⟨⟨by push_cast; linarith, by push_cast; linarith⟩,
        ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
    · right; left; exact ⟨⟨by push_cast; linarith, by push_cast; linarith⟩, ⟨hvj.le, hv2.le⟩⟩
    · left; right; exact ⟨⟨hui.le, hu2.le⟩, ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
    · right; right; exact ⟨⟨hui.le, hu2.le⟩, ⟨hvj.le, hv2.le⟩⟩
  have heq : affineExt ω = F ∘ latticeCoordEquiv :=
    funext fun p ↦ by simp only [F, Function.comp_apply, latticeCoordEquiv.symm_apply_apply]
  rw [heq]; exact hF.comp latticeCoordEquiv.continuous

private lemma step_int_lip (G : ℝ → Plane) {L : ℝ}
    (hunit : ∀ k : ℤ, ∀ a b : ℝ, (k : ℝ) ≤ a → a ≤ b → b ≤ k + 1 → ‖G a - G b‖ ≤ L * (b - a))
    (u₁ u₂ : ℝ) : ‖G u₁ - G u₂‖ ≤ L * |u₁ - u₂| := by
  have h1D : ∀ n : ℕ, ∀ a b : ℝ, a ≤ b → ⌊b⌋ ≤ ⌊a⌋ + n → ‖G a - G b‖ ≤ L * (b - a) := by
    intro n; induction n with
    | zero =>
      intro a b hab hfl
      have hle : (⌊b⌋ : ℝ) ≤ ⌊a⌋ := by exact_mod_cast (show ⌊b⌋ ≤ ⌊a⌋ by omega)
      exact hunit ⌊a⌋ a b (Int.floor_le a) hab (by linarith [Int.lt_floor_add_one b])
    | succ n ih =>
      intro a b hab hfl
      rcases le_or_gt b ((⌊a⌋ : ℝ) + 1) with hb1 | hb1
      · exact hunit ⌊a⌋ a b (Int.floor_le a) hab hb1
      · set m : ℝ := ((⌊a⌋ + 1 : ℤ) : ℝ)
        have ham : a ≤ m := by
          simp only [m, Int.cast_add, Int.cast_one]; exact (Int.lt_floor_add_one a).le
        have hmb : m ≤ b := by simp only [m, Int.cast_add, Int.cast_one]; exact hb1.le
        have hflm : ⌊m⌋ = ⌊a⌋ + 1 := Int.floor_intCast _
        have s1 := hunit ⌊a⌋ a m (Int.floor_le a) ham
          (by simp only [m, Int.cast_add, Int.cast_one]; exact le_rfl)
        have s2 := ih m b hmb (by omega)
        calc ‖G a - G b‖ ≤ ‖G a - G m‖ + ‖G m - G b‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ L * (m - a) + L * (b - m) := add_le_add s1 s2
          _ = L * (b - a) := by ring
  rcases le_total u₁ u₂ with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact h1D (⌊u₂⌋ - ⌊u₁⌋).toNat u₁ u₂ h (by have := Int.floor_mono h; omega)
  · rw [norm_sub_rev, abs_of_nonneg (sub_nonneg.mpr h)]
    exact h1D (⌊u₁⌋ - ⌊u₂⌋).toNat u₂ u₁ h (by have := Int.floor_mono h; omega)

private lemma global_coord_lip {ω : Config} {M : ℝ}
    (hbound : ∀ x : triangularLattice, ‖ω x‖ ≤ M) (u₁ v₁ u₂ v₂ : ℝ) :
    ‖affineExt ω (latticeCoordEquiv.symm (u₁, v₁)) -
        affineExt ω (latticeCoordEquiv.symm (u₂, v₂))‖ ≤
      2 * M * (|u₁ - u₂| + |v₁ - v₂|) := by
  have hu := step_int_lip (fun u ↦ affineExt ω (latticeCoordEquiv.symm (u, v₁))) (L := 2 * M)
    (fun k a b hka hab hbk ↦ by
      have h := unit_square_lip ω k ⌊v₁⌋ (hbound _) (hbound _) (hbound _) (hbound _)
        ⟨hka, hab.trans hbk⟩ ⟨Int.floor_le v₁, (Int.lt_floor_add_one v₁).le⟩
        ⟨hka.trans hab, hbk⟩ ⟨Int.floor_le v₁, (Int.lt_floor_add_one v₁).le⟩
      rwa [sub_self, abs_zero, add_zero, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)] at h)
    u₁ u₂
  have hv := step_int_lip (fun v ↦ affineExt ω (latticeCoordEquiv.symm (u₂, v))) (L := 2 * M)
    (fun k a b hka hab hbk ↦ by
      have h := unit_square_lip ω ⌊u₂⌋ k (hbound _) (hbound _) (hbound _) (hbound _)
        ⟨Int.floor_le u₂, (Int.lt_floor_add_one u₂).le⟩ ⟨hka, hab.trans hbk⟩
        ⟨Int.floor_le u₂, (Int.lt_floor_add_one u₂).le⟩ ⟨hka.trans hab, hbk⟩
      rwa [sub_self, abs_zero, zero_add, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)] at h)
    v₁ v₂
  calc ‖affineExt ω (latticeCoordEquiv.symm (u₁, v₁)) -
          affineExt ω (latticeCoordEquiv.symm (u₂, v₂))‖
      ≤ ‖affineExt ω (latticeCoordEquiv.symm (u₁, v₁)) -
          affineExt ω (latticeCoordEquiv.symm (u₂, v₁))‖ +
        ‖affineExt ω (latticeCoordEquiv.symm (u₂, v₁)) -
          affineExt ω (latticeCoordEquiv.symm (u₂, v₂))‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 * M * |u₁ - u₂| + 2 * M * |v₁ - v₂| := add_le_add hu hv
    _ = 2 * M * (|u₁ - u₂| + |v₁ - v₂|) := by ring

private lemma latticeCoordEquiv_l1_le_three_norm (d : Plane) :
    |(latticeCoordEquiv d).1| + |(latticeCoordEquiv d).2| ≤ 3 * ‖d‖ := by
  have hd0 : |d 0| ≤ ‖d‖ := by
    have hsq := plane_norm_sq d; rw [← sq_abs (d 0)] at hsq
    nlinarith [sq_nonneg (d 1), norm_nonneg d, abs_nonneg (d 0)]
  have hd1 : |d 1| ≤ ‖d‖ := by
    have hsq := plane_norm_sq d; rw [← sq_abs (d 1)] at hsq
    nlinarith [sq_nonneg (d 0), norm_nonneg d, abs_nonneg (d 1)]
  have hs3_pos : (0 : ℝ) < √3 := by positivity
  have h1 : |d 0 - d 1 / √3| ≤ |d 0| + |d 1| / √3 :=
    calc |d 0 - d 1 / √3| = |d 0 + -(d 1 / √3)| := by ring_nf
      _ ≤ |d 0| + |-(d 1 / √3)| := abs_add_le _ _
      _ = |d 0| + |d 1| / √3 := by rw [abs_neg, abs_div, abs_of_pos hs3_pos]
  have h2 : |2 * d 1 / √3| = 2 * |d 1| / √3 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hs3_pos]
  have hdiv : 3 * |d 1| / √3 ≤ 2 * ‖d‖ := by
    rw [div_le_iff₀ hs3_pos]
    have hsq : (3 : ℝ) ^ 2 < (2 * √3) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [abs_nonneg (d 1)]
  rw [latticeCoordEquiv_def]; dsimp only
  calc |d 0 - d 1 / √3| + |2 * d 1 / √3|
      ≤ (|d 0| + |d 1| / √3) + 2 * |d 1| / √3 := add_le_add h1 h2.le
    _ = |d 0| + 3 * |d 1| / √3 := by ring
    _ ≤ ‖d‖ + 2 * ‖d‖ := add_le_add hd0 hdiv
    _ = 3 * ‖d‖ := by ring

/-- Quantitative global Lipschitz bound for `N I`-periodic difference configurations `δ`
(`IsPeriodic N 0 δ`, `1 ≤ N`), with universal constant `C_lip > 0` independent of `δ` and `N`. -/
theorem exists_lip_bound_periodic_zero {N : ℕ} (hN : 1 ≤ N) :
    ∃ C_lip > 0, ∀ δ : Config, IsPeriodic N 0 δ → ∀ p q : Plane,
      ‖affineExt δ p - affineExt δ q‖ ≤
        C_lip * (∑ x ∈ boxLattice N, ‖δ x‖) * ‖p - q‖ := by
  refine ⟨6, by norm_num, fun δ hδ p q ↦ ?_⟩
  set M := ∑ x ∈ boxLattice N, ‖δ x‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hbound : ∀ x : triangularLattice, ‖δ x‖ ≤ M := fun x ↦ by
    have hx := eq_modBoxLattice_add_nsmul_divBoxLattice N hN x
    have hper := hδ (modBoxLattice N hN x).1 (divBoxLattice N x)
    rw [zero_mul, zero_smul, add_zero] at hper; rw [hx, hper]
    exact Finset.single_le_sum (f := fun r ↦ ‖δ r‖) (fun _ _ ↦ norm_nonneg _)
      (modBoxLattice N hN x).2
  calc ‖affineExt δ p - affineExt δ q‖
      = ‖affineExt δ (latticeCoordEquiv.symm (latticeCoordEquiv p)) -
          affineExt δ (latticeCoordEquiv.symm (latticeCoordEquiv q))‖ := by
            rw [latticeCoordEquiv.symm_apply_apply, latticeCoordEquiv.symm_apply_apply]
    _ ≤ 2 * M * (|(latticeCoordEquiv p).1 - (latticeCoordEquiv q).1| +
          |(latticeCoordEquiv p).2 - (latticeCoordEquiv q).2|) :=
        global_coord_lip hbound _ _ _ _
    _ = 2 * M * (|(latticeCoordEquiv (p - q)).1| + |(latticeCoordEquiv (p - q)).2|) := by
        rw [map_sub]; rfl
    _ ≤ 2 * M * (3 * ‖p - q‖) :=
        mul_le_mul_of_nonneg_left (latticeCoordEquiv_l1_le_three_norm (p - q)) (by positivity)
    _ = 6 * M * ‖p - q‖ := by ring

/-- Every periodic configuration `ω` (`IsPeriodic N l ω`, `1 ≤ N`) has a globally Lipschitz
piecewise-affine extension `affineExt ω`. -/
theorem lipschitz_affineExt_of_isPeriodic {N : ℕ} (hN : 1 ≤ N) {l : ℝ} {ω : Config}
    (hω : IsPeriodic N l ω) :
    ∃ K : ℝ≥0, LipschitzWith K (affineExt ω) := by
  rcases exists_lip_bound_periodic_zero hN with ⟨C_lip, hC_pos, hlip0⟩
  set δ : Config := ω - scaledStandardConfig l
  have hδ : IsPeriodic N 0 δ := fun x y ↦ by
    simp only [δ, Pi.sub_apply, hω x y, isPeriodic_scaledStandardConfig N l x y, zero_mul,
      zero_smul, add_zero]; abel
  set M := ∑ x ∈ boxLattice N, ‖δ x‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set K : ℝ := C_lip * M + |l|
  refine ⟨⟨K, by positivity⟩, LipschitzWith.of_dist_le_mul fun p q ↦ ?_⟩
  simp only [dist_eq_norm]
  have hsplit (r : Plane) : affineExt ω r = affineExt δ r + l • r := by
    rw [show ω = δ + scaledStandardConfig l by simp [δ], affineExt_add,
      affineExt_scaledStandardConfig]
  rw [hsplit p, hsplit q,
    show (affineExt δ p + l • p) - (affineExt δ q + l • q) =
      (affineExt δ p - affineExt δ q) + l • (p - q) by module]
  calc ‖(affineExt δ p - affineExt δ q) + l • (p - q)‖
      ≤ ‖affineExt δ p - affineExt δ q‖ + ‖l • (p - q)‖ := norm_add_le _ _
    _ ≤ C_lip * M * ‖p - q‖ + |l| * ‖p - q‖ := by
        gcongr
        · exact hlip0 δ hδ p q
        · rw [norm_smul, Real.norm_eq_abs]
    _ = K * ‖p - q‖ := by simp only [K]; ring

/-! ### Exact discrete telescoping sum over `boxTriangles N` -/

/-- Exact discrete telescoping identity over `boxTriangles N`: for `IsPeriodic N l ω`,
`∑ T ∈ boxTriangles N, (triJacobianSet ω T - l • 1) = 0`. -/
theorem sum_boxTriangles_triJacobianSet_sub_smul_one {N : ℕ} {l : ℝ} {ω : Config}
    (hω : IsPeriodic N l ω) :
    ∑ T ∈ boxTriangles N, (triJacobianSet ω T - l • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 := by
  have he1 : e1 ∈ ({e1, tau} : Set Plane) := by simp
  have htau : tau ∈ ({e1, tau} : Set Plane) := by simp
  have hsum_split : ∑ T ∈ boxTriangles N, triJacobianSet ω T =
      ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
        (triJacobian ω (latticeElem a b) e1 + triJacobian ω (latticeElem (a + 1) b) tau) := by
    rw [sum_boxTriangles]; simp only [triJacobianSet_openTriangle _ _ he1,
      triJacobianSet_openTriangle _ _ htau]
  have hconst : ∑ _T ∈ boxTriangles N, l • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (2 * (N : ℝ) ^ 2 * l) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Finset.sum_const, card_boxTriangles, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; push_cast; rfl
  have hlin_ext {L : Plane →ₗ[ℝ] Plane} (h1 : L e1 = 0) (h2 : L tau = 0) : L = 0 := by
    ext v; rw [← latticeCoordEquiv.symm_apply_apply v, latticeCoordEquiv_symm_apply, map_add,
      map_smul, map_smul, h1, h2, smul_zero, smul_zero, add_zero, LinearMap.zero_apply]
  apply Matrix.toEuclideanLin.injective; rw [map_zero]; apply hlin_ext
  · rw [Finset.sum_sub_distrib, hsum_split, hconst, map_sub, map_sum]
    simp only [map_sum, map_add, LinearMap.sub_apply, map_smul, Matrix.toLpLin_one,
      LinearMap.smul_apply, LinearMap.id_apply]
    have cell_e1 (a b : ℕ) :
        (Matrix.toEuclideanLin (triJacobian ω (latticeElem a b) e1) +
          Matrix.toEuclideanLin (triJacobian ω (latticeElem (a + 1) b) tau)) e1 =
        (ω (latticeElem ((a + 1 : ℕ) : ℤ) b) - ω (latticeElem a b)) +
          (ω (latticeElem ((a + 1 : ℕ) : ℤ) (b + 1)) - ω (latticeElem a (b + 1))) := by
      rw [LinearMap.add_apply, toEuclideanLin_triJacobian_self ω _ he1]
      conv_lhs => rhs; rw [show e1 = tau - planeMul tau tau by rw [planeMul_tau_tau]; abel]
      rw [toEuclideanLin_triJacobian_sub ω _ htau]
      congr 1
      · congr 2; apply Subtype.ext; simp [latticePt_def, add_smul]; abel
      · congr 1
        · congr 1; apply Subtype.ext; simp [latticePt_def, add_smul]; abel
        · congr 1; apply Subtype.ext; simp [planeMul_tau_tau, latticePt_def, add_smul]; abel
    simp_rw [LinearMap.sum_apply, cell_e1]; rw [Finset.sum_comm]
    have row_sum (c : ℤ) :
        ∑ a ∈ Finset.range N, (ω (latticeElem ((a + 1 : ℕ) : ℤ) c) - ω (latticeElem a c)) =
          (l * N : ℝ) • e1 := by
      rw [Finset.sum_range_sub (fun a : ℕ ↦ ω (latticeElem a c))]
      have hper : latticeElem N c = latticeElem 0 c + N • latticeElem 1 0 := by
        apply latticeCoordInt.injective; rw [latticeCoordInt_add, latticeCoordInt_nsmul,
          latticeCoordInt_latticeElem, latticeCoordInt_latticeElem, latticeCoordInt_latticeElem]
        ext <;> simp
      rw [Nat.cast_zero, hper, hω (latticeElem 0 c) (latticeElem 1 0),
        show (latticeElem 1 0 : Plane) = e1 by simp [latticePt_def], add_sub_cancel_left]
    simp_rw [fun b : ℕ ↦ show (∑ a ∈ Finset.range N,
        ((ω (latticeElem ((a + 1 : ℕ) : ℤ) b) - ω (latticeElem a b)) +
          (ω (latticeElem ((a + 1 : ℕ) : ℤ) (b + 1)) - ω (latticeElem a (b + 1))))) =
        (2 * l * N : ℝ) • e1 by rw [Finset.sum_add_distrib, row_sum b, row_sum (b + 1)]; module]
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; module
  · rw [Finset.sum_sub_distrib, hsum_split, hconst, map_sub, map_sum]
    simp only [map_sum, map_add, LinearMap.sub_apply, map_smul, Matrix.toLpLin_one,
      LinearMap.smul_apply, LinearMap.id_apply]
    have cell_tau (a b : ℕ) :
        (Matrix.toEuclideanLin (triJacobian ω (latticeElem a b) e1) +
          Matrix.toEuclideanLin (triJacobian ω (latticeElem (a + 1) b) tau)) tau =
        (ω (latticeElem a ((b + 1 : ℕ) : ℤ)) - ω (latticeElem a b)) +
          (ω (latticeElem (a + 1) ((b + 1 : ℕ) : ℤ)) - ω (latticeElem (a + 1) b)) := by
      rw [LinearMap.add_apply]
      conv_lhs => lhs; rw [(planeMul_e1 tau).symm]
      rw [toEuclideanLin_triJacobian_tau_mul ω _ he1, toEuclideanLin_triJacobian_self ω _ htau]
      congr 1
      · congr 2; apply Subtype.ext; simp [planeMul_e1, latticePt_def, add_smul]; abel
      · congr 2; apply Subtype.ext; simp [latticePt_def, add_smul]; abel
    simp_rw [LinearMap.sum_apply, cell_tau]
    have col_sum (c : ℤ) :
        ∑ b ∈ Finset.range N, (ω (latticeElem c ((b + 1 : ℕ) : ℤ)) - ω (latticeElem c b)) =
          (l * N : ℝ) • tau := by
      rw [Finset.sum_range_sub (fun b : ℕ ↦ ω (latticeElem c b))]
      have hper : latticeElem c N = latticeElem c 0 + N • latticeElem 0 1 := by
        apply latticeCoordInt.injective; rw [latticeCoordInt_add, latticeCoordInt_nsmul,
          latticeCoordInt_latticeElem, latticeCoordInt_latticeElem, latticeCoordInt_latticeElem]
        ext <;> simp
      rw [Nat.cast_zero, hper, hω (latticeElem c 0) (latticeElem 0 1),
        show (latticeElem 0 1 : Plane) = tau by simp [latticePt_def], add_sub_cancel_left]
    simp_rw [fun a : ℕ ↦ show (∑ b ∈ Finset.range N,
        ((ω (latticeElem a ((b + 1 : ℕ) : ℤ)) - ω (latticeElem a b)) +
          (ω (latticeElem (a + 1) ((b + 1 : ℕ) : ℤ)) - ω (latticeElem (a + 1) b)))) =
        (2 * l * N : ℝ) • tau by rw [Finset.sum_add_distrib, col_sum a, col_sum (a + 1)]; module]
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; module

end Papers.arxiv_1311_5523

end
