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
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Algebra.Order.Star.Real

/-!
# Formalization Note Counterexamples for Fast Subspace Approximation via Greedy Least-Squares

Compiling genuine-carrier counterexamples documenting two statement discrepancies in Mark Iwen
and Felix Krahmer, *Fast Subspace Approximation via Greedy Least-Squares* (`arXiv:1312.1413v1`):

1. **Lemma 1(6) (Section 2.2) off-by-one singular value index**:
   For the symmetric positive definite matrix `Q = diag(4, 1) ∈ ℝ^{2 × 2}` and target dimension
   `n = 1`, the Euclidean Kolmogorov `1`-width of the ellipsoid `E = { x | xᵀ Q x ≤ 1 }` is
   `d^{(∞)}_1(E, ℝ^2) = 1 / 2`, whereas the paper's formula `√(1 / σ_{N - n + 1}(Q))` evaluates
   to `√(1 / σ_2(Q)) = √(1 / 1) = 1 ≠ 1 / 2` (in `0`-indexed Lean: `Q.singularValue (2 - 1) = 1`,
   while `Q.singularValue (2 - 1 - 1) = 4` gives the true width `1 / 2`). Similarly, for `N = 1`,
   `n = 1`, `Q = diag(1)`, `d^{(∞)}_1(E, ℝ^1) = 0 ≠ 1 = √(1 / σ_1(Q))`.
2. **Lemma 3 (Section 3, Eq. (28)) strict inequality `<` in the degenerate case**:
   For `N = 2`, `n = 2`, `ξ = 2 ∈ (1, ∞)`, and the symmetric full-spanning point set
   `P = {0, e_0, -e_0, e_1, -e_1} ⊂ ℝ^2` (`span(P) = ℝ^2`), we have `d^{(∞)}_2(P, ℝ^2) = 0`, so
   every `2`-dimensional subspace `S` and nonempty `P' ⊆ P` satisfies `0 ≤ d^{(∞)}(P', S)`,
   violating the strict inequality `d^{(∞)}(P', S) < √ξ · d^{(∞)}_n(P, ℝ^N)`.

## Main declarations

* `Papers.«arxiv-1312.1413».erratum_lemma1_part6_fin_two`
* `Papers.«arxiv-1312.1413».erratum_lemma1_part6_fin_one`
* `Papers.«arxiv-1312.1413».erratum_lemma3_strict_ineq_degenerate`

## Source correspondence

* `Kolm_Width_JVer_SUBMITTED.tex`:
  - Lemma 1(6) (Section 2.2) -> `erratum_lemma1_part6_fin_two`,
    `erratum_lemma1_part6_fin_one`
  - Lemma 3 (Section 3, Eq. (28)) -> `erratum_lemma3_strict_ineq_degenerate`
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_1312_1413

open scoped Papers.arxiv_1312_1413

/-! ### Helper Lemmas on Ellipsoids and Kolmogorov Widths -/

private lemma zero_mem_psdEllipsoid {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) :
    (0 : EuclideanSpace ℝ (Fin N)) ∈ psdEllipsoid Q := by
  rw [mem_psdEllipsoid_iff, inner_zero_left]
  exact zero_le_one

private lemma bddAbove_dInfty_image_of_norm_le {N : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin N))} {R : ℝ} (hR : ∀ x ∈ T, ‖x‖ ≤ R)
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin N))) [Nonempty A] :
    BddAbove ((fun x ↦ ‖x - affineProj A x‖) '' T) := by
  refine ⟨R + ‖affineOffset A‖, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  have hsum : A.direction.starProjection x + A.directionᗮ.starProjection x = x :=
    Submodule.starProjection_add_starProjection_orthogonal x
  have hdecomp : x - affineProj A x =
      A.directionᗮ.starProjection x - affineOffset A := by
    rw [affineProj_def, affineParallelSubspace_def, ← sub_sub, sub_eq_iff_eq_add,
      sub_add_cancel]
    exact (eq_sub_of_add_eq' hsum).symm
  calc ‖x - affineProj A x‖
      = ‖A.directionᗮ.starProjection x - affineOffset A‖ := by rw [hdecomp]
    _ ≤ ‖A.directionᗮ.starProjection x‖ + ‖affineOffset A‖ := norm_sub_le _ _
    _ ≤ ‖x‖ + ‖affineOffset A‖ :=
        add_le_add_left (Submodule.norm_starProjection_apply_le _ _) _
    _ ≤ R + ‖affineOffset A‖ := by linarith [hR x hx]

private lemma dInfty_nonneg_of_mem_of_bddAbove {N : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin N))} {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ T)
    {A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin N))} [Nonempty A]
    (hbdd : BddAbove ((fun x ↦ ‖x - affineProj A x‖) '' T)) :
    0 ≤ dInfty T A := by
  rw [dInfty_def]
  exact (norm_nonneg _).trans (le_csSup hbdd ⟨x₀, hx₀, rfl⟩)

private lemma singularValue_diagonal_of_antitone {N : ℕ} (d : Fin N → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hanti : Antitone d) (k : Fin N) :
    (Matrix.diagonal d).singularValue k = d k := by
  have h := Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin N) ℝ) d
    (Equiv.refl (Fin N))
    (fun i j hij ↦ by
      simpa only [Equiv.refl_apply, Real.norm_eq_abs, abs_of_nonneg (hd _)] using hanti hij) k
  rw [Equiv.refl_apply, Real.norm_eq_abs, abs_of_nonneg (hd k)] at h
  simpa only [Matrix.singularValue_def, Matrix.toEuclideanLin_eq_toLin_orthonormal] using h

private lemma inner_diagonal_toEuclideanLin {N : ℕ} (d : Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    ⟪x, (Matrix.diagonal d).toEuclideanLin x⟫_ℝ = ∑ i, d i * (x.ofLp i) ^ 2 := by
  have h := Matrix.re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℝ) d x
  simp only [RCLike.re_to_real, real_inner_comm, Real.norm_eq_abs, sq_abs] at h
  change ⟪x, (Matrix.diagonal d).toEuclideanLin x⟫_ℝ = ∑ i, x.ofLp i ^ 2 * d i at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma mem_psdEllipsoid_diag_two_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ psdEllipsoid (Matrix.diagonal (![4, 1] : Fin 2 → ℝ)) ↔
      4 * (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 ≤ 1 := by
  rw [mem_psdEllipsoid_iff, inner_diagonal_toEuclideanLin, Fin.sum_univ_two]
  simp

private lemma psdEllipsoid_diag_two_bounds {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ psdEllipsoid (Matrix.diagonal (![4, 1] : Fin 2 → ℝ))) :
    |x.ofLp 0| ≤ 1 / 2 ∧ ‖x‖ ≤ 1 := by
  rw [mem_psdEllipsoid_diag_two_iff] at hx
  refine ⟨?_, ?_⟩
  · have hsq : |x.ofLp 0| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [sq_abs]
      nlinarith [sq_nonneg (x.ofLp 1)]
    exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2
  · have hnormsq : ‖x‖ ^ 2 ≤ 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (x.ofLp 0)]
    exact (abs_le_of_sq_le_sq' (by nlinarith) (by norm_num)).2

private lemma dInftyWidth_psdEllipsoid_diag_two_le :
    dInftyWidth 1 (psdEllipsoid (Matrix.diagonal (![4, 1] : Fin 2 → ℝ))) ⊤ ≤ 1 / 2 := by
  let Q := Matrix.diagonal (![4, 1] : Fin 2 → ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let W₁ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₁}
  have he₁_ne : e₁ ≠ 0 := by
    intro h
    have := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) h
    simp [e₁] at this
  have hW₁_dim : Module.finrank ℝ W₁ = 1 := finrank_span_singleton he₁_ne
  let A₁ : Gamma 2 1 ⊤ := Gamma.ofSubmodule W₁ le_top hW₁_dim
  have hb : BddBelow ((fun A : Gamma 2 1 ⊤ ↦
      dInfty (psdEllipsoid Q) A.toAffineSubspace) '' Set.univ) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨A, -, rfl⟩
    exact dInfty_nonneg_of_mem_of_bddAbove (zero_mem_psdEllipsoid Q)
      (bddAbove_dInfty_image_of_norm_le (fun _ hx ↦ (psdEllipsoid_diag_two_bounds hx).2) _)
  refine (csInf_le hb ⟨A₁, Set.mem_univ _, rfl⟩).trans ?_
  change dInfty (psdEllipsoid Q) A₁.toAffineSubspace ≤ 1 / 2
  rw [dInfty_def]
  refine csSup_le ⟨‖(0 : EuclideanSpace ℝ (Fin 2)) - affineProj A₁.toAffineSubspace 0‖,
      0, zero_mem_psdEllipsoid Q, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  let y : EuclideanSpace ℝ (Fin 2) := x.ofLp 1 • e₁
  have hy : y ∈ W₁ := Submodule.mem_span_singleton.mpr ⟨x.ofLp 1, rfl⟩
  have hxy_orth : x - y ∈ W₁ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [e₁, y, PiLp.inner_apply]
  have : Nonempty W₁.toAffineSubspace := ⟨⟨0, Submodule.mem_toAffineSubspace.mpr W₁.zero_mem⟩⟩
  have hproj : affineProj A₁.toAffineSubspace x = y := by
    change affineProj W₁.toAffineSubspace x = y
    rw [affineProj_toAffineSubspace,
      show x = y + (x - y) by abel, map_add,
      Submodule.starProjection_eq_self_iff.mpr hy,
      (Submodule.starProjection_apply_eq_zero_iff W₁).mpr hxy_orth, add_zero]
  rw [hproj]
  have hdiff_norm : ‖x - y‖ = |x.ofLp 0| := by
    have hsq : ‖x - y‖ ^ 2 = |x.ofLp 0| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [e₁, y, Real.norm_eq_abs]
    have h1 : 0 ≤ ‖x - y‖ := norm_nonneg _
    have h2 : 0 ≤ |x.ofLp 0| := abs_nonneg _
    nlinarith
  rw [hdiff_norm]
  exact (psdEllipsoid_diag_two_bounds hx).1

private lemma dInftyWidth_psdEllipsoid_diag_two_ge :
    1 / 2 ≤ dInftyWidth 1 (psdEllipsoid (Matrix.diagonal (![4, 1] : Fin 2 → ℝ))) ⊤ := by
  let Q := Matrix.diagonal (![4, 1] : Fin 2 → ℝ)
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    have := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) h
    simp [e₀] at this
  let A₀ : Gamma 2 1 ⊤ := Gamma.ofSubmodule (Submodule.span ℝ {e₀}) le_top
    (finrank_span_singleton he₀_ne)
  refine le_csInf ⟨dInfty (psdEllipsoid Q) A₀.toAffineSubspace, ⟨A₀, Set.mem_univ _, rfl⟩⟩ ?_
  rintro _ ⟨A, -, rfl⟩
  have hdir_ne : A.toAffineSubspace.direction ≠ ⊥ := by
    intro hbot
    have := A.finrank_eq
    rw [hbot, finrank_bot] at this
    exact zero_ne_one this
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdir_ne
  let v : EuclideanSpace ℝ (Fin 2) := ‖w‖⁻¹ • w
  have hv_mem : v ∈ A.toAffineSubspace.direction := A.toAffineSubspace.direction.smul_mem _ hw_mem
  have hv_norm : ‖v‖ = 1 := norm_smul_inv_norm hw_ne
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv_norm]; exact one_ne_zero)
  have hv_sq : (v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2 = 1 := by
    have h := congr_arg (fun t : ℝ ↦ t ^ 2) hv_norm
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hspan_eq : Submodule.span ℝ {v} = A.toAffineSubspace.direction :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hv_mem)
      ((finrank_span_singleton hv_ne).trans A.finrank_eq.symm)
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-v.ofLp 1, v.ofLp 0]
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      linarith
    exact (abs_le_of_sq_le_sq' (by nlinarith) (by norm_num)).2.antisymm
      (by
        by_contra hlt
        push Not at hlt
        nlinarith [norm_nonneg u])
  have huv : ⟪v, u⟫_ℝ = 0 := by
    simp only [u, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    ring
  have hu_orth : u ∈ (A.toAffineSubspace.direction)ᗮ := by
    rw [← hspan_eq, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact huv
  let R : ℝ := Real.sqrt ((1 / 4 : ℝ) * (v.ofLp 1) ^ 2 + (v.ofLp 0) ^ 2)
  have hR_sq_ge : (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) * (v.ofLp 1) ^ 2 + (v.ofLp 0) ^ 2 := by
    nlinarith [sq_nonneg (v.ofLp 0)]
  have hR_ge : 1 / 2 ≤ R := by
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hR_sq_ge
  have hR_pos : 0 < R := by linarith
  have hR_sq : R ^ 2 = (1 / 4 : ℝ) * (v.ofLp 1) ^ 2 + (v.ofLp 0) ^ 2 :=
    Real.sq_sqrt (by linarith)
  let x : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![-(1 / 4 : ℝ) * v.ofLp 1 / R, v.ofLp 0 / R]
  have hx_mem : x ∈ psdEllipsoid Q := by
    rw [mem_psdEllipsoid_diag_two_iff]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hR2_ne : R ^ 2 ≠ 0 := pow_ne_zero 2 hR_pos.ne'
    calc 4 * (-(1 / 4 : ℝ) * v.ofLp 1 / R) ^ 2 + (v.ofLp 0 / R) ^ 2
        = ((1 / 4 : ℝ) * (v.ofLp 1) ^ 2 + (v.ofLp 0) ^ 2) / R ^ 2 := by ring
      _ = R ^ 2 / R ^ 2 := by rw [hR_sq]
      _ = 1 := div_self hR2_ne
      _ ≤ 1 := le_rfl
  have hnegx_mem : -x ∈ psdEllipsoid Q := by
    rw [mem_psdEllipsoid_diag_two_iff]
    have h0 : (-x).ofLp 0 = -x.ofLp 0 := rfl
    have h1 : (-x).ofLp 1 = -x.ofLp 1 := rfl
    rw [h0, h1, neg_sq, neg_sq]
    rw [mem_psdEllipsoid_diag_two_iff] at hx_mem
    exact hx_mem
  have hux : ⟪u, x⟫_ℝ = R := by
    simp only [u, x, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    calc -(1 / 4 : ℝ) * v.ofLp 1 / R * -v.ofLp 1 + v.ofLp 0 / R * v.ofLp 0
        = ((1 / 4 : ℝ) * (v.ofLp 1) ^ 2 + (v.ofLp 0) ^ 2) / R := by ring
      _ = R ^ 2 / R := by rw [hR_sq]
      _ = R := by field_simp [hR_pos.ne']
  have hinner_proj (z : EuclideanSpace ℝ (Fin 2)) :
      ⟪u, z - affineProj A.toAffineSubspace z⟫_ℝ =
        ⟪u, z⟫_ℝ - ⟪u, affineOffset A.toAffineSubspace⟫_ℝ := by
    have hproj_orth : ⟪u, A.toAffineSubspace.direction.starProjection z⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal A.toAffineSubspace.direction u).mp hu_orth _
        (Submodule.starProjection_apply_mem A.toAffineSubspace.direction z)
    rw [affineProj_def, affineParallelSubspace_def, inner_sub_right, inner_add_right,
      hproj_orth, zero_add]
  have hbdd : BddAbove ((fun z ↦ ‖z - affineProj A.toAffineSubspace z‖) '' psdEllipsoid Q) :=
    bddAbove_dInfty_image_of_norm_le (fun _ hz ↦ (psdEllipsoid_diag_two_bounds hz).2) _
  have h1 : R - ⟪u, affineOffset A.toAffineSubspace⟫_ℝ ≤
      dInfty (psdEllipsoid Q) A.toAffineSubspace := by
    calc R - ⟪u, affineOffset A.toAffineSubspace⟫_ℝ
        = ⟪u, x - affineProj A.toAffineSubspace x⟫_ℝ := by rw [hinner_proj, hux]
      _ ≤ ‖u‖ * ‖x - affineProj A.toAffineSubspace x‖ := real_inner_le_norm _ _
      _ = ‖x - affineProj A.toAffineSubspace x‖ := by rw [hu_norm, one_mul]
      _ ≤ dInfty (psdEllipsoid Q) A.toAffineSubspace :=
          le_csSup hbdd ⟨x, hx_mem, rfl⟩
  have h2 : R + ⟪u, affineOffset A.toAffineSubspace⟫_ℝ ≤
      dInfty (psdEllipsoid Q) A.toAffineSubspace := by
    calc R + ⟪u, affineOffset A.toAffineSubspace⟫_ℝ
        = -⟪u, (-x) - affineProj A.toAffineSubspace (-x)⟫_ℝ := by
          rw [hinner_proj, inner_neg_right, hux]; ring
      _ = ⟪-u, (-x) - affineProj A.toAffineSubspace (-x)⟫_ℝ := by rw [inner_neg_left]
      _ ≤ ‖-u‖ * ‖(-x) - affineProj A.toAffineSubspace (-x)‖ := real_inner_le_norm _ _
      _ = ‖(-x) - affineProj A.toAffineSubspace (-x)‖ := by rw [norm_neg, hu_norm, one_mul]
      _ ≤ dInfty (psdEllipsoid Q) A.toAffineSubspace :=
          le_csSup hbdd ⟨-x, hnegx_mem, rfl⟩
  linarith

/-! ### Main Counterexample Theorems -/

/-- **Note 1 (`N = 2`, `n = 1`) — Lemma 1(6) (Section 2.2)**:
For the symmetric positive definite matrix `Q = diag(4, 1) ∈ ℝ^{2 × 2}`, the ellipsoid
`E = { x ∈ ℝ^2 | xᵀ Q x ≤ 1 }` has Euclidean Kolmogorov `1`-width `d^{(∞)}_1(E, ℝ^2) = 1 / 2`,
whereas the paper's formula `√(1 / σ_{N - n + 1}(Q))` (in `0`-indexed Lean:
`Real.sqrt (1 / Q.singularValue (2 - 1))`) evaluates to `√(1 / 1) = 1 ≠ 1 / 2`.
The corrected index `N - n - 1` (`2 - 1 - 1 = 0`) yields `√(1 / 4) = 1 / 2`. -/
theorem erratum_lemma1_part6_fin_two :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal (![4, 1] : Fin 2 → ℝ)
    Q.PosDef ∧
      dInftyWidth 1 (psdEllipsoid Q) ⊤ = 1 / 2 ∧
      Real.sqrt (1 / Q.singularValue (2 - 1)) = 1 ∧
      Real.sqrt (1 / Q.singularValue (2 - 1 - 1)) = 1 / 2 ∧
      dInftyWidth 1 (psdEllipsoid Q) ⊤ ≠ Real.sqrt (1 / Q.singularValue (2 - 1)) := by
  intro Q
  have hpos : Q.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hd : ∀ i : Fin 2, 0 ≤ (![4, 1] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have hanti : Antitone (![4, 1] : Fin 2 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hsv1 : Q.singularValue (2 - 1) = 1 := by
    simpa using singularValue_diagonal_of_antitone (![4, 1] : Fin 2 → ℝ) hd hanti 1
  have hsv0 : Q.singularValue (2 - 1 - 1) = 4 := by
    simpa using singularValue_diagonal_of_antitone (![4, 1] : Fin 2 → ℝ) hd hanti 0
  have hwidth : dInftyWidth 1 (psdEllipsoid Q) ⊤ = 1 / 2 :=
    le_antisymm dInftyWidth_psdEllipsoid_diag_two_le dInftyWidth_psdEllipsoid_diag_two_ge
  have hsqrt1 : Real.sqrt (1 / Q.singularValue (2 - 1)) = 1 := by
    rw [hsv1, div_one, Real.sqrt_one]
  have hsqrt0 : Real.sqrt (1 / Q.singularValue (2 - 1 - 1)) = 1 / 2 := by
    rw [hsv0, show (1 / (4 : ℝ)) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hpos, hwidth, hsqrt1, hsqrt0, ?_⟩
  rw [hwidth, hsqrt1]
  norm_num

/-- **Note 1 (`N = 1`, `n = 1`) — Lemma 1(6) (Section 2.2)**:
For `N = 1`, `n = 1`, and `Q = diag(1) ∈ ℝ^{1 × 1}`, the ellipsoid `E = [-1, 1] ⊂ ℝ^1` is
contained in the `1`-dimensional ambient subspace `ℝ^1`, so `d^{(∞)}_1(E, ℝ^1) = 0`, whereas
`Real.sqrt (1 / Q.singularValue (1 - 1)) = 1 ≠ 0`. -/
theorem erratum_lemma1_part6_fin_one :
    let Q : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (![1] : Fin 1 → ℝ)
    Q.PosDef ∧
      dInftyWidth 1 (psdEllipsoid Q) ⊤ = 0 ∧
      Real.sqrt (1 / Q.singularValue (1 - 1)) = 1 ∧
      dInftyWidth 1 (psdEllipsoid Q) ⊤ ≠ Real.sqrt (1 / Q.singularValue (1 - 1)) := by
  intro Q
  have hpos : Q.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i; fin_cases i; norm_num
  have hd : ∀ i : Fin 1, 0 ≤ (![1] : Fin 1 → ℝ) i := fun i ↦ by fin_cases i; norm_num
  have hanti : Antitone (![1] : Fin 1 → ℝ) := fun i j _ ↦ by
    fin_cases i; fin_cases j; exact le_rfl
  have hsv0 : Q.singularValue (1 - 1) = 1 := by
    simpa using singularValue_diagonal_of_antitone (![1] : Fin 1 → ℝ) hd hanti 0
  have htop_dim : Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 1))) = 1 := by
    rw [finrank_top, finrank_euclideanSpace_fin]
  let A_top : Gamma 1 1 ⊤ := Gamma.ofSubmodule ⊤ le_rfl htop_dim
  have hbdd_ell : ∀ x ∈ psdEllipsoid Q, ‖x‖ ≤ 1 := by
    intro x hx
    rw [mem_psdEllipsoid_iff, inner_diagonal_toEuclideanLin, Fin.sum_univ_one] at hx
    simp only [Matrix.cons_val_zero, one_mul] at hx
    have hnormsq : ‖x‖ ^ 2 ≤ 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp only [Real.norm_eq_abs, sq_abs]
      linarith
    exact (abs_le_of_sq_le_sq' (by nlinarith) (by norm_num)).2
  have hwidth : dInftyWidth 1 (psdEllipsoid Q) ⊤ = 0 := by
    refine le_antisymm ?_ ?_
    · have hb : BddBelow ((fun A : Gamma 1 1 ⊤ ↦
          dInfty (psdEllipsoid Q) A.toAffineSubspace) '' Set.univ) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨A, -, rfl⟩
        exact dInfty_nonneg_of_mem_of_bddAbove (zero_mem_psdEllipsoid Q)
          (bddAbove_dInfty_image_of_norm_le hbdd_ell _)
      refine (csInf_le hb ⟨A_top, Set.mem_univ _, rfl⟩).trans ?_
      change dInfty (psdEllipsoid Q) A_top.toAffineSubspace ≤ 0
      rw [dInfty_def]
      refine csSup_le ⟨‖(0 : EuclideanSpace ℝ (Fin 1)) - affineProj A_top.toAffineSubspace 0‖,
          0, zero_mem_psdEllipsoid Q, rfl⟩ ?_
      rintro _ ⟨x, -, rfl⟩
      dsimp only
      have : Nonempty (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 1))).toAffineSubspace :=
        ⟨⟨0, Submodule.mem_toAffineSubspace.mpr Submodule.mem_top⟩⟩
      have hproj : affineProj A_top.toAffineSubspace x = x := by
        change affineProj (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 1))).toAffineSubspace x = x
        rw [affineProj_toAffineSubspace,
          Submodule.starProjection_eq_self_iff.mpr Submodule.mem_top]
      simp [hproj]
    · refine le_csInf ⟨dInfty (psdEllipsoid Q) A_top.toAffineSubspace,
          ⟨A_top, Set.mem_univ _, rfl⟩⟩ ?_
      rintro _ ⟨A, -, rfl⟩
      exact dInfty_nonneg_of_mem_of_bddAbove (zero_mem_psdEllipsoid Q)
        (bddAbove_dInfty_image_of_norm_le hbdd_ell _)
  have hsqrt : Real.sqrt (1 / Q.singularValue (1 - 1)) = 1 := by
    rw [hsv0, div_one, Real.sqrt_one]
  refine ⟨hpos, hwidth, hsqrt, ?_⟩
  rw [hwidth, hsqrt]
  norm_num

/-- **Note 2 — Lemma 3 (Section 3, Eq. (28)) strict inequality `<` when `d^{(∞)}_n(P, ℝ^N) = 0`**:
For `N = 2`, `n = 2`, `ξ = 2 ∈ (1, ∞)`, and the symmetric full-spanning point set
`P = {0, e_0, -e_0, e_1, -e_1} ⊂ ℝ^2` (satisfying the Section 2.2 standing assumption
`span(P) = ℝ^2`), the Kolmogorov `2`-width vanishes (`d^{(∞)}_2(P, ℝ^2) = 0`), while for every
`2`-dimensional subspace `S ≤ ℝ^2` and every nonempty `P' ⊆ P`, `0 ≤ d^{(∞)}(P', S)`. Hence the
strict inequality `d^{(∞)}(P', S) < √ξ · d^{(∞)}_n(P, ℝ^N)` fails. -/
theorem erratum_lemma3_strict_ineq_degenerate :
    let P : Finset (EuclideanSpace ℝ (Fin 2)) :=
      {0, EuclideanSpace.single 0 1, -EuclideanSpace.single 0 1,
          EuclideanSpace.single 1 1, -EuclideanSpace.single 1 1}
    IsSymmetricPointSet P ∧
      Submodule.span ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) = ⊤ ∧
      dInftyWidth 2 (P : Set (EuclideanSpace ℝ (Fin 2))) ⊤ = 0 ∧
      ∀ (S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
        (P' : Finset (EuclideanSpace ℝ (Fin 2))),
        Module.finrank ℝ S = 2 → P' ⊆ P → P'.Nonempty →
        have : Nonempty S.toAffineSubspace := ⟨⟨0, Submodule.mem_toAffineSubspace.mpr S.zero_mem⟩⟩
        ¬ (dInfty (P' : Set (EuclideanSpace ℝ (Fin 2))) S.toAffineSubspace <
            Real.sqrt 2 * dInftyWidth 2 (P : Set (EuclideanSpace ℝ (Fin 2))) ⊤) := by
  intro P
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hcoord : ∀ a b : EuclideanSpace ℝ (Fin 2), a = b →
      a.ofLp 0 = b.ofLp 0 ∧ a.ofLp 1 = b.ofLp 1 := fun _ _ h ↦ by subst h; exact ⟨rfl, rfl⟩
  have hne1 : (0 : EuclideanSpace ℝ (Fin 2)) ∉ ({e₀, -e₀, e₁, -e₁} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h | h) <;>
      · rcases hcoord _ _ h with ⟨h0, h1⟩
        simp [e₀, e₁] at h0 h1
  have hne2 : e₀ ∉ ({-e₀, e₁, -e₁} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h)
    · rcases hcoord _ _ h with ⟨h0, _⟩
      have h1 : e₀.ofLp 0 = 1 := by simp [e₀]
      have h2 : (-e₀).ofLp 0 = -1 := by simp [e₀]
      linarith
    · rcases hcoord _ _ h with ⟨h0, _⟩
      simp [e₀, e₁] at h0
    · rcases hcoord _ _ h with ⟨h0, _⟩
      simp [e₀, e₁] at h0
  have hne3 : -e₀ ∉ ({e₁, -e₁} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;>
      · rcases hcoord _ _ h with ⟨h0, h1⟩
        simp [e₀, e₁] at h0 h1
  have hne4 : e₁ ∉ ({-e₁} : Finset _) := by
    rw [Finset.mem_singleton]
    intro h
    rcases hcoord _ _ h with ⟨_, h1⟩
    have h2 : e₁.ofLp 1 = 1 := by simp [e₁]
    have h3 : (-e₁).ofLp 1 = -1 := by simp [e₁]
    linarith
  have hmean : pointMean P = 0 := by
    rw [pointMean_def]
    have hsum : ∑ x ∈ P, x = 0 := by
      change ∑ x ∈ insert (0 : EuclideanSpace ℝ (Fin 2))
        (insert e₀ (insert (-e₀) (insert e₁ {-e₁}))), x = 0
      rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_insert hne3,
        Finset.sum_insert hne4, Finset.sum_singleton]
      abel
    rw [hsum, smul_zero]
  have hsymm : IsSymmetricPointSet P := by
    rw [isSymmetricPointSet_def, symmetrizeFinset_def, hmean]
    ext x
    simp only [P, sub_zero, zero_sub, Finset.mem_union, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      exact Or.inl (Or.inl ⟨x, hx, rfl⟩)
    · rintro ((⟨y, rfl | rfl | rfl | rfl | rfl, rfl⟩ |
          ⟨y, rfl | rfl | rfl | rfl | rfl, rfl⟩) | rfl) <;>
        simp [neg_neg]
  have hspan : Submodule.span ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = x.ofLp 0 • e₀ + x.ofLp 1 • e₁ := by
      ext i
      fin_cases i <;> simp [e₀, e₁]
    rw [hx]
    refine Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [P, e₀])))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [P, e₁])))
  have htop_dim : Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) = 2 := by
    rw [finrank_top, finrank_euclideanSpace_fin]
  let A_top : Gamma 2 2 ⊤ := Gamma.ofSubmodule ⊤ le_rfl htop_dim
  have h0_mem_P : (0 : EuclideanSpace ℝ (Fin 2)) ∈ (P : Set (EuclideanSpace ℝ (Fin 2))) := by
    simp [P]
  have hwidth : dInftyWidth 2 (P : Set (EuclideanSpace ℝ (Fin 2))) ⊤ = 0 := by
    refine le_antisymm ?_ ?_
    · have hb : BddBelow ((fun A : Gamma 2 2 ⊤ ↦
          dInfty (P : Set (EuclideanSpace ℝ (Fin 2))) A.toAffineSubspace) '' Set.univ) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨A, -, rfl⟩
        exact dInfty_nonneg_of_mem_of_bddAbove h0_mem_P
          (Set.Finite.bddAbove (Set.Finite.image _ P.finite_toSet))
      refine (csInf_le hb ⟨A_top, Set.mem_univ _, rfl⟩).trans ?_
      change dInfty (P : Set (EuclideanSpace ℝ (Fin 2))) A_top.toAffineSubspace ≤ 0
      rw [dInfty_def]
      refine csSup_le ⟨‖(0 : EuclideanSpace ℝ (Fin 2)) - affineProj A_top.toAffineSubspace 0‖,
          0, h0_mem_P, rfl⟩ ?_
      rintro _ ⟨x, -, rfl⟩
      dsimp only
      have : Nonempty (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))).toAffineSubspace :=
        ⟨⟨0, Submodule.mem_toAffineSubspace.mpr Submodule.mem_top⟩⟩
      have hproj : affineProj A_top.toAffineSubspace x = x := by
        change affineProj (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))).toAffineSubspace x = x
        rw [affineProj_toAffineSubspace,
          Submodule.starProjection_eq_self_iff.mpr Submodule.mem_top]
      simp [hproj]
    · refine le_csInf ⟨dInfty (P : Set (EuclideanSpace ℝ (Fin 2))) A_top.toAffineSubspace,
          ⟨A_top, Set.mem_univ _, rfl⟩⟩ ?_
      rintro _ ⟨A, -, rfl⟩
      exact dInfty_nonneg_of_mem_of_bddAbove h0_mem_P
        (Set.Finite.bddAbove (Set.Finite.image _ P.finite_toSet))
  refine ⟨hsymm, hspan, hwidth, fun S P' _ _ hP'_ne hlt ↦ ?_⟩
  let _ : Nonempty S.toAffineSubspace := ⟨⟨0, Submodule.mem_toAffineSubspace.mpr S.zero_mem⟩⟩
  obtain ⟨x₀, hx₀⟩ := hP'_ne
  have hd_nonneg : 0 ≤ dInfty (P' : Set (EuclideanSpace ℝ (Fin 2))) S.toAffineSubspace :=
    dInfty_nonneg_of_mem_of_bddAbove (Finset.mem_coe.mpr hx₀)
      (Set.Finite.bddAbove (Set.Finite.image _ P'.finite_toSet))
  rw [hwidth, mul_zero] at hlt
  linarith

end Papers.arxiv_1312_1413
