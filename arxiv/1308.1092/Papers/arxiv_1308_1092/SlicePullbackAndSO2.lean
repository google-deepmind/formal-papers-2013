module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott T Alsid, Mario A Serna, "Unifying
   Geometrical Representations of Gauge Theory", arXiv:1308.1092 (v3),
   https://arxiv.org/abs/1308.1092, DOI: https://doi.org/10.1007/s10701-014-9841-x. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1308_1092.Defs
public import Papers.arxiv_1308_1092.GrassmannianToKaluzaKlein
public import Papers.arxiv_1308_1092.NashTetradFrame
public import Papers.arxiv_1308_1092.HiddenSpatialToGrassmannian

import Papers.arxiv_1308_1092.HaagensenJohnsonSpin
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Slice Coordinate Reparametrization, O(n) Gauge Invariance, and SO(2) Bridge

Formalizes the gauge/coordinate invariance results at the end of Section 4 and the `SO(2)`
pullback and hidden-spatial-geometry gauge-potential theorems at the opening of Section 5 of Alsid
and Serna (2015), *Unifying Geometrical Representations of Gauge Theory* (`arXiv:1308.1092v3`),
together with arbitrary-signature and slice-pulled-back Kaluza–Klein induced metrics
(`kkSignedInducedMetric`, `sliceLorentzMetric`, `kkSliceImmersion`, `kkSliceInducedMetric`).

## Main declarations

- `tetradMetric_orthogonal_mul`, `det_orthogonal_mul_ne_zero`,
  `tetradToGrassmannianFrame_orthogonal_mul`,
  `frameSpan_tetradToGrassmannianFrame_orthogonal_mul`: invariance of the metric, Grassmannian
  frame orbit, and tangent plane under local `O(n)` color gauge rotations.
- `range_comp_surjective`, `coordTangents_comp`, `span_coordTangents_comp_eq`: slice
  coordinate-reparametrization invariance of the immersed surface and tangent spaces.
- `grassmannianConn_complexifyFrame_so2`: `SO(2)` generator decomposition (Eq. (23)).
- `abelianFieldStrength_pullbackPotential_at`, `abelianFieldStrength_pullbackPotential`: slice
  pullback naturality of the Abelian field strength (Eq. (24)).
- `eq_hsgConnSO2_of_so2_tetrad_eq`, `so2_tetrad_grassmannian_eq_of_eventuallyEq`,
  `hsgConnSO2_eq_so2VectorPotential_of_eventuallyEq`, `so2_tetrad_grassmannian_eq`,
  `hsgConnSO2_eq_so2VectorPotential`: exact recovery of `so2VectorPotential` from `hsgConnSO2`
  (Eqs. (25)–(26)).
- `kkSignedInducedMetric`, `kkSignedInducedMetric_uniform_bound`, `sliceLorentzMetric`,
  `kkSliceImmersion`, `kkSliceInducedMetric`, `kkSliceInducedMetric_uniform_bound`:
  arbitrary-signature and 4D-slice Kaluza–Klein induced metrics and `O(R²)` limits.

## Source correspondence

- `FOOP-ThreeSchools.tex` (`arXiv:1308.1092v3`), end of Section 4 and opening of Section 5
  (Eqs. (23)–(26), lines 441–482), and Section 3/5 Kaluza–Klein slice pullbacks (Eq. (11)).
-/

public section

open scoped ContDiff Matrix Topology
open TauCeti

namespace Papers.arxiv_1308_1092

noncomputable section

/-! ### Gauge and Slice Coordinate-Reparametrization Invariance -/

/-- Local `O(n)` color gauge rotations `U' = R * U` (`R ∈ Matrix.orthogonalGroup (Fin n) ℝ`) leave
the hidden spatial metric `tetradMetric` invariant. -/
@[simp]
theorem tetradMetric_orthogonal_mul {n : ℕ} (R : Matrix.orthogonalGroup (Fin n) ℝ)
    (U : Matrix (Fin n) (Fin n) ℝ) :
    tetradMetric (R.1 * U) = tetradMetric U := by
  have hR : R.1ᵀ * R.1 = 1 :=
    mul_eq_one_comm.mp ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp R.2)
  have h1 : tetradMetric (R.1 * U) = (R.1 * U)ᵀ * (R.1 * U) := by
    ext j k; simp only [tetradMetric_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have h2 : tetradMetric U = Uᵀ * U := by
    ext j k; simp only [tetradMetric_apply, Matrix.mul_apply, Matrix.transpose_apply]
  calc
    tetradMetric (R.1 * U) = Uᵀ * R.1ᵀ * (R.1 * U) := by rw [h1, Matrix.transpose_mul]
    _ = Uᵀ * (R.1ᵀ * R.1) * U := by simp only [Matrix.mul_assoc]
    _ = tetradMetric U := by rw [hR, Matrix.mul_one, h2]

/-- Multiplying a nonsingular tetrad `U` on the left by `R ∈ O(n)` preserves `det ≠ 0`. -/
theorem det_orthogonal_mul_ne_zero {n : ℕ} (R : Matrix.orthogonalGroup (Fin n) ℝ)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U.det ≠ 0) :
    (R.1 * U).det ≠ 0 := by
  rw [Matrix.det_mul]
  have hR : R.1.det ≠ 0 := by
    intro h0
    have h1 := congr_arg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp R.2)
    rw [Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  exact mul_ne_zero hR hU

/-- Rotating the tetrad color index by `R ∈ O(n)` acts on `tetradToGrassmannianFrame` by the
canonical `TauCeti` unitary/orthogonal frame action `R • f`. -/
theorem tetradToGrassmannianFrame_orthogonal_mul {n N : ℕ} (t : Fin n → Fin N → ℝ)
    (R : Matrix.orthogonalGroup (Fin n) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (ht : tangentMetric t = tetradMetric U) (hU : U.det ≠ 0) :
    tetradToGrassmannianFrame t (R.1 * U)
      (ht.trans (tetradMetric_orthogonal_mul R U).symm)
      (det_orthogonal_mul_ne_zero R hU) =
      R • tetradToGrassmannianFrame t U ht hU := by
  have hRU_inv : (R.1 * U)⁻¹ = U⁻¹ * R.1ᵀ := by
    have hdet : (R.1 * U).det ≠ 0 := det_orthogonal_mul_ne_zero R hU
    have hR : R.1 * R.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp R.2
    have hmul : (R.1 * U) * (U⁻¹ * R.1ᵀ) = 1 := by
      calc
        (R.1 * U) * (U⁻¹ * R.1ᵀ) = R.1 * (U * (U⁻¹ * R.1ᵀ)) := Matrix.mul_assoc _ _ _
        _ = R.1 * ((U * U⁻¹) * R.1ᵀ) := by rw [Matrix.mul_assoc U]
        _ = R.1 * R.1ᵀ := by rw [mul_inv_of_det_ne_zero hU, Matrix.one_mul]
        _ = 1 := hR
    calc
      (R.1 * U)⁻¹ = (R.1 * U)⁻¹ * ((R.1 * U) * (U⁻¹ * R.1ᵀ)) := by rw [hmul, Matrix.mul_one]
      _ = ((R.1 * U)⁻¹ * (R.1 * U)) * (U⁻¹ * R.1ᵀ) := by rw [← Matrix.mul_assoc]
      _ = U⁻¹ * R.1ᵀ := by rw [inv_mul_of_det_ne_zero hdet, Matrix.one_mul]
  apply Subtype.ext
  ext a r
  simp only [tetradToGrassmannianFrame_apply, hRU_inv, finiteOrthonormalFrame.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- Local `O(n)` color gauge transformations leave the Grassmannian tangent subspace `frameSpan`
invariant. -/
theorem frameSpan_tetradToGrassmannianFrame_orthogonal_mul {n N : ℕ} (t : Fin n → Fin N → ℝ)
    (R : Matrix.orthogonalGroup (Fin n) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (ht : tangentMetric t = tetradMetric U) (hU : U.det ≠ 0) :
    finiteGrassmannian.frameSpan
        (tetradToGrassmannianFrame t (R.1 * U)
          (ht.trans (tetradMetric_orthogonal_mul R U).symm)
          (det_orthogonal_mul_ne_zero R hU)).toFullRankFrame =
      finiteGrassmannian.frameSpan (tetradToGrassmannianFrame t U ht hU).toFullRankFrame := by
  rw [tetradToGrassmannianFrame_orthogonal_mul,
    finiteGrassmannian.frameSpan_toFullRankFrame_smul]

/-- Surjective coordinate reparametrizations `ψ` on the slice preserve the immersed surface
`Set.range X`. -/
theorem range_comp_surjective {n N : ℕ} (X : (Fin n → ℝ) → (Fin N → ℝ))
    {ψ : (Fin n → ℝ) → (Fin n → ℝ)} (hψ : Function.Surjective ψ) :
    Set.range (X ∘ ψ) = Set.range X :=
  hψ.range_comp X

/-- Chain rule for coordinate tangent vectors under a differentiable slice reparametrization `ψ`. -/
theorem coordTangents_comp {m n N : ℕ} {X : (Fin n → ℝ) → (Fin N → ℝ)}
    {ψ : (Fin m → ℝ) → (Fin n → ℝ)} {y' : Fin m → ℝ}
    (hψ : DifferentiableAt ℝ ψ y') (hX : DifferentiableAt ℝ X (ψ y')) (j : Fin m) (r : Fin N) :
    coordTangents (X ∘ ψ) y' j r =
      ∑ i : Fin n, partialDeriv (fun z ↦ ψ z i) j y' * coordTangents X (ψ y') i r := by
  have hcomp : HasFDerivAt (X ∘ ψ) ((fderiv ℝ X (ψ y')).comp (fderiv ℝ ψ y')) y' :=
    hX.hasFDerivAt.comp y' hψ.hasFDerivAt
  have hval := congr_fun (partialDeriv_eq_of_hasFDerivAt hcomp (μ := j)) r
  rw [coordTangents_def, hval, ContinuousLinearMap.comp_apply]
  have hpi : fderiv ℝ ψ y' (Pi.single j 1) =
      ∑ i : Fin n, partialDeriv (fun z ↦ ψ z i) j y' • Pi.single i 1 := by
    ext i
    let pr : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) i
    have hc : HasFDerivAt (fun z ↦ pr (ψ z)) (pr.comp (fderiv ℝ ψ y')) y' :=
      pr.hasFDerivAt.comp y' hψ.hasFDerivAt
    have hp := partialDeriv_eq_of_hasFDerivAt hc (μ := j)
    change (fderiv ℝ ψ y') (Pi.single j 1) i =
      (∑ k : Fin n, partialDeriv (fun z ↦ ψ z k) j y' • (Pi.single k (1 : ℝ) : Fin n → ℝ)) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact hp.symm
  rw [hpi, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coordTangents_def,
    partialDeriv_def]

/-- Invertible slice coordinate reparametrizations `ψ` preserve the tangent subspace spanned by
`coordTangents` at `ψ y'`. -/
theorem span_coordTangents_comp_eq {n N : ℕ} {X : (Fin n → ℝ) → (Fin N → ℝ)}
    {ψ : (Fin n → ℝ) → (Fin n → ℝ)} {y' : Fin n → ℝ}
    (hψ : DifferentiableAt ℝ ψ y') (hX : DifferentiableAt ℝ X (ψ y'))
    (hJ : (Matrix.of fun i j : Fin n ↦ partialDeriv (fun z ↦ ψ z i) j y').det ≠ 0) :
    Submodule.span ℝ (Set.range (coordTangents (X ∘ ψ) y')) =
      Submodule.span ℝ (Set.range (coordTangents X (ψ y'))) := by
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ partialDeriv (fun z ↦ ψ z i) j y'
  have hJ_mul : J * J⁻¹ = 1 := mul_inv_of_det_ne_zero hJ
  have hlin : ∀ j : Fin n, coordTangents (X ∘ ψ) y' j =
      ∑ i : Fin n, J i j • coordTangents X (ψ y') i := fun j ↦ by
    ext r
    simpa [J] using coordTangents_comp hψ hX j r
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [hlin j]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have hinv_lin : coordTangents X (ψ y') k =
        ∑ j : Fin n, J⁻¹ j k • coordTangents (X ∘ ψ) y' j := by
      ext r
      calc
        coordTangents X (ψ y') k r =
            ∑ i : Fin n, (if k = i then (1 : ℝ) else 0) * coordTangents X (ψ y') i r := by simp
        _ = ∑ i : Fin n, (J * J⁻¹) i k * coordTangents X (ψ y') i r := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [hJ_mul, Matrix.one_apply, eq_comm (a := i) (b := k)]
        _ = ∑ j : Fin n, J⁻¹ j k * coordTangents (X ∘ ψ) y' j r := by
          simp_rw [hlin]
          simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (∑ j : Fin n, J⁻¹ j k • coordTangents (X ∘ ψ) y' j) r := by simp
    rw [hinv_lin]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-! ### Section 5 Intro: SO(2) Specialization and Slice Pullbacks -/

/-- `SO(2)` specialization of the Grassmannian gauge potential (Section 5, Eq. (23)): for any
differentiable real `2`-frame `f`, `grassmannianConn (complexifyFrame ∘ f) j x` equals
`(so2VectorPotential f j x : ℂ) • so2Gen`. -/
theorem grassmannianConn_complexifyFrame_so2 {d N : ℕ}
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N} {j : Fin d} {x : Fin d → ℝ}
    (hf : ∀ b : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 b k) x) :
    grassmannianConn (fun y ↦ complexifyFrame (f y)) j x =
      (so2VectorPotential f j x : ℂ) • so2Gen := by
  have hskew := realFrameConn_transpose hf (μ := j)
  have h00 := realFrameConn_self hf (μ := j) 0
  have h11 := realFrameConn_self hf (μ := j) 1
  have h10 : realFrameConn f j x 1 0 = so2VectorPotential f j x := by
    rw [so2VectorPotential_def, realFrameConn_apply]
  have h01 : realFrameConn f j x 0 1 = -so2VectorPotential f j x := by
    have h := congr_fun (congr_fun hskew 1) 0
    rw [Matrix.transpose_apply, Matrix.neg_apply, h10] at h
    exact h
  ext a b
  rw [grassmannianConn_complexifyFrame_apply hf a b]
  revert b; rw [Fin.forall_fin_two]
  revert a; rw [Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [Matrix.smul_apply, smul_eq_mul, so2Gen_apply, leviCivita2_01, leviCivita2_10,
      leviCivita2_self, h00, h11, h01, h10, Complex.ofReal_zero, Complex.ofReal_one,
      Complex.ofReal_neg] <;>
    ring

/-- Pointwise naturality of the Abelian field strength under pullback along a slice `φ` of class
`C²` at `y` for any potential `A` differentiable at `φ y` (Section 5, Eq. (24)). -/
theorem abelianFieldStrength_pullbackPotential_at {m d : ℕ}
    {φ : (Fin m → ℝ) → (Fin d → ℝ)} {A : Fin d → (Fin d → ℝ) → ℝ} {y : Fin m → ℝ}
    (hφ : ContDiffAt ℝ 2 φ y) (hA : ∀ μ : Fin d, DifferentiableAt ℝ (A μ) (φ y))
    (i j : Fin m) :
    abelianFieldStrength (pullbackPotential φ A) i j y =
      pullbackFieldStrength φ (abelianFieldStrength A) i j y := by
  have hφ_diff : DifferentiableAt ℝ φ y := hφ.differentiableAt (by simp)
  have hφ_fderiv : DifferentiableAt ℝ (fderiv ℝ φ) y :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdφ_diff : ∀ k : Fin m, ∀ μ : Fin d,
      DifferentiableAt ℝ (fun z ↦ partialDeriv (fun w ↦ φ w μ) k z) y := by
    intro k μ
    let pr : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) μ
    let ev : ((Fin m → ℝ) →L[ℝ] (Fin d → ℝ)) →L[ℝ] ℝ :=
      pr.comp (ContinuousLinearMap.apply ℝ (Fin d → ℝ) (Pi.single k 1))
    have hfun : (fun z ↦ partialDeriv (fun w ↦ φ w μ) k z) =ᶠ[𝓝 y]
        fun z ↦ ev (fderiv ℝ φ z) := by
      have hnhds : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ φ z :=
        (hφ.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by simp)
      refine hnhds.mono fun z hz ↦ ?_
      have hc : HasFDerivAt (fun w ↦ pr (φ w)) (pr.comp (fderiv ℝ φ z)) z :=
        pr.hasFDerivAt.comp z hz.hasFDerivAt
      simpa [ev, pr, partialDeriv_def] using partialDeriv_eq_of_hasFDerivAt hc (μ := k)
    exact (ev.differentiableAt.comp y hφ_fderiv).congr_of_eventuallyEq hfun
  have hφμ_cd : ∀ μ : Fin d, ContDiffAt ℝ 2 (fun w ↦ φ w μ) y := fun μ ↦
    ((contDiffAt_pi.mp hφ) μ)
  have hA_comp_diff : ∀ μ : Fin d, DifferentiableAt ℝ (fun z ↦ A μ (φ z)) y := fun μ ↦
    (hA μ).comp y hφ_diff
  have hA_comp : ∀ μ : Fin d, ∀ k : Fin m,
      partialDeriv (fun z ↦ A μ (φ z)) k y =
        ∑ ν : Fin d, partialDeriv (fun w ↦ φ w ν) k y * partialDeriv (A μ) ν (φ y) := by
    intro μ k
    have hc : HasFDerivAt (fun z ↦ A μ (φ z))
        ((fderiv ℝ (A μ) (φ y)).comp (fderiv ℝ φ y)) y :=
      (hA μ).hasFDerivAt.comp y hφ_diff.hasFDerivAt
    rw [partialDeriv_eq_of_hasFDerivAt hc, ContinuousLinearMap.comp_apply]
    have hpi : fderiv ℝ φ y (Pi.single k 1) =
        ∑ ν : Fin d, partialDeriv (fun w ↦ φ w ν) k y • Pi.single ν 1 := by
      ext ν
      let pr : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) ν
      have hpr : HasFDerivAt (fun w ↦ pr (φ w)) (pr.comp (fderiv ℝ φ y)) y :=
        pr.hasFDerivAt.comp y hφ_diff.hasFDerivAt
      have hp := partialDeriv_eq_of_hasFDerivAt hpr (μ := k)
      change (fderiv ℝ φ y) (Pi.single k 1) ν =
        (∑ l : Fin d, partialDeriv (fun w ↦ φ w l) k y • (Pi.single l (1 : ℝ) : Fin d → ℝ)) ν
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact hp.symm
    rw [hpi, map_sum]
    simp [partialDeriv_def]
  have hp_pull : ∀ k l : Fin m,
      partialDeriv (pullbackPotential φ A l) k y =
        (∑ μ : Fin d, partialDeriv (partialDeriv (fun w ↦ φ w μ) l) k y * A μ (φ y)) +
        ∑ μ : Fin d, ∑ ν : Fin d,
          partialDeriv (fun w ↦ φ w ν) k y * partialDeriv (fun w ↦ φ w μ) l y *
            partialDeriv (A μ) ν (φ y) := by
    intro k l
    have hp_def : pullbackPotential φ A l =
        fun z ↦ ∑ μ : Fin d, partialDeriv (fun w ↦ φ w μ) l z * A μ (φ z) := by
      ext z; exact pullbackPotential_def φ A l z
    have hterm : ∀ μ : Fin d,
        DifferentiableAt ℝ (fun z ↦ partialDeriv (fun w ↦ φ w μ) l z * A μ (φ z)) y :=
      fun μ ↦ (hdφ_diff l μ).fun_mul (hA_comp_diff μ)
    rw [hp_def, partialDeriv_sum fun μ _ ↦ hterm μ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [partialDeriv_mul (hdφ_diff l μ) (hA_comp_diff μ), hA_comp μ k, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun ν _ ↦ by ring
  rw [abelianFieldStrength_def, pullbackFieldStrength_def, hp_pull i j, hp_pull j i]
  have hclairaut : (∑ μ : Fin d, partialDeriv (partialDeriv (fun w ↦ φ w μ) j) i y * A μ (φ y)) =
      ∑ μ : Fin d, partialDeriv (partialDeriv (fun w ↦ φ w μ) i) j y * A μ (φ y) :=
    Finset.sum_congr rfl fun μ _ ↦ by rw [partialDeriv_comm_of_contDiffAt (hφμ_cd μ) i j]
  have hswap : (∑ μ : Fin d, ∑ ν : Fin d,
      partialDeriv (fun w ↦ φ w ν) i y * partialDeriv (fun w ↦ φ w μ) j y *
        partialDeriv (A μ) ν (φ y)) =
      ∑ μ : Fin d, ∑ ν : Fin d,
        partialDeriv (fun w ↦ φ w μ) i y * partialDeriv (fun w ↦ φ w ν) j y *
          partialDeriv (A ν) μ (φ y) :=
    Finset.sum_comm
  have hterm2 : (∑ μ : Fin d, ∑ ν : Fin d,
      partialDeriv (fun w ↦ φ w ν) j y * partialDeriv (fun w ↦ φ w μ) i y *
        partialDeriv (A μ) ν (φ y)) =
      ∑ μ : Fin d, ∑ ν : Fin d,
        partialDeriv (fun w ↦ φ w μ) i y * partialDeriv (fun w ↦ φ w ν) j y *
          partialDeriv (A μ) ν (φ y) :=
    Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by ring
  rw [hclairaut, hswap, hterm2]
  have hrhs : (∑ μ : Fin d, ∑ ν : Fin d,
      partialDeriv (fun z ↦ φ z μ) i y * partialDeriv (fun z ↦ φ z ν) j y *
        abelianFieldStrength A μ ν (φ y)) =
      (∑ μ : Fin d, ∑ ν : Fin d,
        partialDeriv (fun w ↦ φ w μ) i y * partialDeriv (fun w ↦ φ w ν) j y *
          partialDeriv (A ν) μ (φ y)) -
      ∑ μ : Fin d, ∑ ν : Fin d,
        partialDeriv (fun w ↦ φ w μ) i y * partialDeriv (fun w ↦ φ w ν) j y *
          partialDeriv (A μ) ν (φ y) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [abelianFieldStrength_def]
    ring
  linarith

/-- Pullback naturality of the Abelian field strength (Section 5, Eq. (24)): for any `C²`
slice `φ : (Fin m → ℝ) → (Fin d → ℝ)` and `C¹` potential `A : Fin d → (Fin d → ℝ) → ℝ`,
`abelianFieldStrength (pullbackPotential φ A)` equals
`pullbackFieldStrength φ (abelianFieldStrength A)`. -/
theorem abelianFieldStrength_pullbackPotential {m d : ℕ}
    {φ : (Fin m → ℝ) → (Fin d → ℝ)} {A : Fin d → (Fin d → ℝ) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hA : ∀ μ : Fin d, ContDiff ℝ 1 (A μ))
    (i j : Fin m) (y : Fin m → ℝ) :
    abelianFieldStrength (pullbackPotential φ A) i j y =
      pullbackFieldStrength φ (abelianFieldStrength A) i j y :=
  abelianFieldStrength_pullbackPotential_at hφ.contDiffAt
    (fun μ ↦ (hA μ).contDiffAt.differentiableAt one_ne_zero) i j

/-- Algebraic `SO(2)` potential inversion: any scalar `1`-form `A` satisfying the repaired 2D
tetrad covariant-derivative equation at `x` (`g x = tetradMetric (u x)`, `(u x).det ≠ 0`) equals
`hsgConnSO2 g u j x` (Eqs. (25)–(26)). -/
theorem eq_hsgConnSO2_of_so2_tetrad_eq
    {g u : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {A : Fin 2 → (Fin 2 → ℝ) → ℝ} {j : Fin 2} {x : Fin 2 → ℝ}
    (hgx : g x = tetradMetric (u x)) (hu_det : (u x).det ≠ 0)
    (heq : ∀ a k : Fin 2,
      partialDeriv (fun y ↦ u y a k) j x -
        ∑ b : Fin 2, leviCivita2 a b * A j x * u x b k -
        ∑ i : Fin 2, u x a i * christoffelSymbol g i j k x = 0) :
    hsgConnSO2 g u j x = A j x := by
  have hsub : ∀ a k : Fin 2,
      partialDeriv (fun y ↦ u y a k) j x - ∑ i : Fin 2, christoffelSymbol g i j k x * u x a i =
        A j x * ∑ b : Fin 2, leviCivita2 a b * u x b k := fun a k ↦ by
    have hk := heq a k
    have hcomm : (∑ i : Fin 2, christoffelSymbol g i j k x * u x a i) =
        ∑ i : Fin 2, u x a i * christoffelSymbol g i j k x :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hfactor : (∑ b : Fin 2, leviCivita2 a b * A j x * u x b k) =
        A j x * ∑ b : Fin 2, leviCivita2 a b * u x b k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    linarith
  have hUgu : u x * (g x)⁻¹ * (u x)ᵀ = 1 := by
    rw [hgx, inv_tetradMetric hu_det]
    calc
      u x * ((u x)⁻¹ * ((u x)⁻¹)ᵀ) * (u x)ᵀ =
          (u x * (u x)⁻¹) * (((u x)⁻¹)ᵀ * (u x)ᵀ) := by
        rw [← Matrix.mul_assoc (u x) (u x)⁻¹, Matrix.mul_assoc (u x * (u x)⁻¹)]
      _ = (u x * (u x)⁻¹) * (u x * (u x)⁻¹)ᵀ := by rw [Matrix.transpose_mul]
      _ = 1 := by rw [mul_inv_of_det_ne_zero hu_det, Matrix.transpose_one, Matrix.mul_one]
  have hkl : ∀ b c : Fin 2,
      (∑ k : Fin 2, ∑ l : Fin 2, u x b k * (g x)⁻¹ k l * u x c l) =
        if b = c then 1 else 0 := fun b c ↦ by
    have h := congr_fun (congr_fun hUgu b) c
    rw [Matrix.one_apply] at h
    rw [← h]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hsgConnSO2_def]
  simp_rw [hsub]
  have hfactor : (1 / 2 : ℝ) * (∑ a : Fin 2, ∑ c : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2,
      leviCivita2 a c * (g x)⁻¹ k l * u x c l *
        (A j x * ∑ b : Fin 2, leviCivita2 a b * u x b k)) =
      A j x * ((1 / 2 : ℝ) * ∑ a : Fin 2, ∑ c : Fin 2, ∑ b : Fin 2,
        leviCivita2 a c * leviCivita2 a b *
          ∑ k : Fin 2, ∑ l : Fin 2, u x b k * (g x)⁻¹ k l * u x c l) := by
    simp only [Fin.sum_univ_two]
    ring
  rw [hfactor]
  simp_rw [hkl]
  simp [Fin.sum_univ_two]
  ring

/-- Repaired `SO(2)` tetrad equation (Eq. (25)), local `EventuallyEq` form:
`∂_j u^a_k - ∑_b ε^{ab} A_j u^b_k - ∑_i u^a_i Γ^i_{jk} = 0` where `A = so2VectorPotential F`. -/
theorem so2_tetrad_grassmannian_eq_of_eventuallyEq {N : ℕ}
    {X : (Fin 2 → ℝ) → (Fin N → ℝ)} {u g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {F : (Fin 2 → ℝ) → finiteOrthonormalFrame ℝ 2 N} {x : Fin 2 → ℝ}
    (hX : ContDiffAt ℝ 2 X x)
    (hu_diff : ∀ a k : Fin 2, DifferentiableAt ℝ (fun y ↦ u y a k) x)
    (hu_det : (u x).det ≠ 0)
    (ht : tangentMetric (coordTangents X x) = tetradMetric (u x))
    (hg : g =ᶠ[𝓝 x] fun y ↦ tangentMetric (coordTangents X y))
    (hF : ∀ᶠ y in 𝓝 x, ∀ a r, (F y).1 a r = ∑ i : Fin 2, (u y)⁻¹ i a * coordTangents X y i r)
    (j a k : Fin 2) :
    partialDeriv (fun y ↦ u y a k) j x -
      ∑ b : Fin 2, leviCivita2 a b * so2VectorPotential F j x * u x b k -
      ∑ i : Fin 2, u x a i * christoffelSymbol g i j k x = 0 := by
  have hF_diff : ∀ c : Fin 2, ∀ r : Fin N, DifferentiableAt ℝ (fun y ↦ (F y).1 c r) x :=
    differentiableAt_tetradToFrame_of_nhds hX hu_diff hu_det hF
  have h20 := tetrad_grassmannian_realFrameConn_eq_of_eventuallyEq
    hX hu_diff hu_det ht hg hF j a k
  have hskew := realFrameConn_transpose hF_diff (μ := j)
  have h00 := realFrameConn_self hF_diff (μ := j) 0
  have h11 := realFrameConn_self hF_diff (μ := j) 1
  have h10 : realFrameConn F j x 1 0 = so2VectorPotential F j x := by
    rw [so2VectorPotential_def, realFrameConn_apply]
  have h01 : realFrameConn F j x 0 1 = -so2VectorPotential F j x := by
    have h := congr_fun (congr_fun hskew 1) 0
    rw [Matrix.transpose_apply, Matrix.neg_apply, h10] at h
    exact h
  have hconn : (∑ b : Fin 2, realFrameConn F j x a b * u x b k) =
      -∑ b : Fin 2, leviCivita2 a b * so2VectorPotential F j x * u x b k := by
    rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl <;>
      simp only [Fin.sum_univ_two, leviCivita2_01, leviCivita2_10, leviCivita2_self,
        h00, h11, h01, h10] <;>
      ring
  linarith

/-- `SO(2)` hidden-spatial-geometry gauge potential recovery (Eqs. (25)–(26)), local
`EventuallyEq` form: `hsgConnSO2 g u j x = so2VectorPotential F j x` whenever `F` agrees with
`tetradToGrassmannianFrame` on a neighborhood of `x`. -/
theorem hsgConnSO2_eq_so2VectorPotential_of_eventuallyEq {N : ℕ}
    {X : (Fin 2 → ℝ) → (Fin N → ℝ)} {u g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {F : (Fin 2 → ℝ) → finiteOrthonormalFrame ℝ 2 N} {x : Fin 2 → ℝ}
    (hX : ContDiffAt ℝ 2 X x)
    (hu_diff : ∀ a k : Fin 2, DifferentiableAt ℝ (fun y ↦ u y a k) x)
    (hu_det : (u x).det ≠ 0)
    (ht : tangentMetric (coordTangents X x) = tetradMetric (u x))
    (hg : g =ᶠ[𝓝 x] fun y ↦ tangentMetric (coordTangents X y))
    (hF : ∀ᶠ y in 𝓝 x, ∀ a r, (F y).1 a r = ∑ i : Fin 2, (u y)⁻¹ i a * coordTangents X y i r)
    (j : Fin 2) :
    hsgConnSO2 g u j x = so2VectorPotential F j x :=
  eq_hsgConnSO2_of_so2_tetrad_eq (hg.eq_of_nhds.trans ht) hu_det fun a k ↦
    so2_tetrad_grassmannian_eq_of_eventuallyEq hX hu_diff hu_det ht hg hF j a k

/-- Repaired `SO(2)` tetrad equation (Eq. (25)) for a globally nonsingular tetrad `u`
and `F y = tetradToGrassmannianFrame (coordTangents X y) (u y) (ht y) (hu_det y)`. -/
theorem so2_tetrad_grassmannian_eq {N : ℕ}
    {X : (Fin 2 → ℝ) → (Fin N → ℝ)} {u : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {x : Fin 2 → ℝ}
    (hX : ContDiffAt ℝ 2 X x)
    (hu_diff : ∀ a k : Fin 2, DifferentiableAt ℝ (fun y ↦ u y a k) x)
    (ht : ∀ y, tangentMetric (coordTangents X y) = tetradMetric (u y))
    (hu_det : ∀ y, (u y).det ≠ 0) (j a k : Fin 2) :
    let F : (Fin 2 → ℝ) → finiteOrthonormalFrame ℝ 2 N :=
      fun y ↦ tetradToGrassmannianFrame (coordTangents X y) (u y) (ht y) (hu_det y)
    partialDeriv (fun y ↦ u y a k) j x -
      ∑ b : Fin 2, leviCivita2 a b * so2VectorPotential F j x * u x b k -
      ∑ i : Fin 2, u x a i * christoffelSymbol (fun y ↦ tetradMetric (u y)) i j k x = 0 :=
  so2_tetrad_grassmannian_eq_of_eventuallyEq hX hu_diff (hu_det x) (ht x)
    (Filter.Eventually.of_forall fun y ↦ (ht y).symm)
    (Filter.Eventually.of_forall fun y a r ↦
      tetradToGrassmannianFrame_apply (coordTangents X y) (u y) (ht y) (hu_det y) a r) j a k

/-- Exact `SO(2)` hidden-spatial-geometry gauge potential recovery (Eqs. (25)–(26)): for any
`C²` immersion `X` and differentiable nonsingular `2 × 2` tetrad `u` with
`tangentMetric (coordTangents X y) = tetradMetric (u y)`, `hsgConnSO2` equals `so2VectorPotential`
of `tetradToGrassmannianFrame`. -/
theorem hsgConnSO2_eq_so2VectorPotential {N : ℕ}
    {X : (Fin 2 → ℝ) → (Fin N → ℝ)} {u : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    {x : Fin 2 → ℝ}
    (hX : ContDiffAt ℝ 2 X x)
    (hu_diff : ∀ a k : Fin 2, DifferentiableAt ℝ (fun y ↦ u y a k) x)
    (ht : ∀ y, tangentMetric (coordTangents X y) = tetradMetric (u y))
    (hu_det : ∀ y, (u y).det ≠ 0) (j : Fin 2) :
    hsgConnSO2 (fun y ↦ tetradMetric (u y)) u j x =
      so2VectorPotential
        (fun y ↦ tetradToGrassmannianFrame (coordTangents X y) (u y) (ht y) (hu_det y)) j x :=
  hsgConnSO2_eq_so2VectorPotential_of_eventuallyEq hX hu_diff (hu_det x) (ht x)
    (Filter.Eventually.of_forall fun y ↦ (ht y).symm)
    (Filter.Eventually.of_forall fun y a r ↦
      tetradToGrassmannianFrame_apply (coordTangents X y) (u y) (ht y) (hu_det y) a r) j

/-! ### Arbitrary-Signature and Slice Kaluza–Klein Induced Metrics -/

private lemma signedInner_append_ones {d N : ℕ} (s : Fin d → ℝ) (u₁ v₁ : Fin d → ℝ)
    (u₂ v₂ : Fin N → ℝ) :
    PseudoEuclidean.signedInner (Fin.append s (fun _ : Fin N ↦ 1))
        (Fin.append u₁ u₂) (Fin.append v₁ v₂) =
      PseudoEuclidean.signedInner s u₁ v₁ + ∑ k : Fin N, u₂ k * v₂ k := by
  simp only [PseudoEuclidean.signedInner_apply, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    one_mul]

private lemma signedInner_single_single {d : ℕ} (s : Fin d → ℝ) (μ ν : Fin d) :
    PseudoEuclidean.signedInner s (Pi.single μ 1) (Pi.single ν 1) = Matrix.diagonal s μ ν := by
  rw [PseudoEuclidean.signedInner_apply, Fintype.sum_eq_single μ]
  · by_cases h : μ = ν
    · subst h; simp
    · simp [h]
  · intro i hi
    simp [Pi.single_eq_of_ne hi]

/-- Induced `(d + 1) × (d + 1)` Kaluza–Klein metric of `kkImmersion f R` with arbitrary causal
base signature `s : Fin d → ℝ` (e.g., `![1, -1]` for `(σ, τ)` slices with `σ` spatial and `τ`
temporal, or `![1, 1]` for purely spatial slices). -/
def kkSignedInducedMetric {d N : ℕ} (s : Fin d → ℝ)
    (f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N) (R : ℝ)
    (z : Fin (d + 1) → ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun A B ↦
    PseudoEuclidean.signedInner (Fin.append s (fun _ : Fin N ↦ 1))
      (partialDeriv (kkImmersion f R) A z) (partialDeriv (kkImmersion f R) B z)

/-- Definitional formula for `kkSignedInducedMetric`. -/
theorem kkSignedInducedMetric_def {d N : ℕ} (s : Fin d → ℝ)
    (f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N) (R : ℝ) (z : Fin (d + 1) → ℝ) :
    kkSignedInducedMetric s f R z = Matrix.of fun A B ↦
      PseudoEuclidean.signedInner (Fin.append s (fun _ : Fin N ↦ 1))
        (partialDeriv (kkImmersion f R) A z) (partialDeriv (kkImmersion f R) B z) := by rfl

@[simp]
theorem kkSignedInducedMetric_apply {d N : ℕ} (s : Fin d → ℝ)
    (f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N) (R : ℝ) (z : Fin (d + 1) → ℝ)
    (A B : Fin (d + 1)) :
    kkSignedInducedMetric s f R z A B =
      PseudoEuclidean.signedInner (Fin.append s (fun _ : Fin N ↦ 1))
        (partialDeriv (kkImmersion f R) A z) (partialDeriv (kkImmersion f R) B z) := by rfl

/-- Symmetry `g̃_{AB} = g̃_{BA}` of `kkSignedInducedMetric`. -/
theorem kkSignedInducedMetric_symm {d N : ℕ} (s : Fin d → ℝ)
    (f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N) (R : ℝ) (z : Fin (d + 1) → ℝ)
    (A B : Fin (d + 1)) :
    kkSignedInducedMetric s f R z A B = kkSignedInducedMetric s f R z B A := by
  simp only [kkSignedInducedMetric_apply, PseudoEuclidean.signedInner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact `(5, 5)` component `g̃_{55} = 1` of `kkSignedInducedMetric` when `0 < d` and `R ≠ 0`. -/
theorem kkSignedInducedMetric_last_last {d N : ℕ} (hd : 0 < d) (s : Fin d → ℝ)
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N} {R : ℝ} (hR : R ≠ 0)
    {z : Fin (d + 1) → ℝ}
    (hf : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k)
      (fun ν ↦ z ν.castSucc)) :
    kkSignedInducedMetric s f R z (Fin.last d) (Fin.last d) = 1 := by
  have h1 := kkInducedMetric_last_last hd hR hf
  rw [kkInducedMetric_apply, partialDeriv_kkImmersion_last hR hf, lorentzInner_append hd] at h1
  rw [kkSignedInducedMetric_apply, partialDeriv_kkImmersion_last hR hf, signedInner_append_ones]
  have hz1 : PseudoEuclidean.signedInner s 0 0 = 0 := by simp [PseudoEuclidean.signedInner_apply]
  have hz2 : lorentzInner d 0 0 = 0 := by simp
  linarith

/-- Exact `(μ, 5)` component `g̃_{μ5} = R A_μ(x)` of `kkSignedInducedMetric` (Eq. (11)). -/
theorem kkSignedInducedMetric_castSucc_last {d N : ℕ} (hd : 0 < d) (s : Fin d → ℝ)
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N} {R : ℝ} (hR : R ≠ 0)
    {μ : Fin d} {z : Fin (d + 1) → ℝ}
    (hf : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k)
      (fun ν ↦ z ν.castSucc)) :
    kkSignedInducedMetric s f R z μ.castSucc (Fin.last d) =
      R * so2VectorPotential f μ (fun ν ↦ z ν.castSucc) := by
  have h1 := kkInducedMetric_castSucc_last hd hR (μ := μ) hf
  rw [kkInducedMetric_apply, partialDeriv_kkImmersion_castSucc hf,
    partialDeriv_kkImmersion_last hR hf, lorentzInner_append hd] at h1
  rw [kkSignedInducedMetric_apply, partialDeriv_kkImmersion_castSucc hf,
    partialDeriv_kkImmersion_last hR hf, signedInner_append_ones]
  have hz1 : PseudoEuclidean.signedInner s (Pi.single μ 1) 0 = 0 := by
    simp [PseudoEuclidean.signedInner_apply]
  have hz2 : lorentzInner d (Pi.single μ 1) 0 = 0 := by simp
  linarith

/-- Exact `(5, ν)` component `g̃_{5ν} = R A_ν(x)` of `kkSignedInducedMetric`. -/
theorem kkSignedInducedMetric_last_castSucc {d N : ℕ} (hd : 0 < d) (s : Fin d → ℝ)
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N} {R : ℝ} (hR : R ≠ 0)
    {ν : Fin d} {z : Fin (d + 1) → ℝ}
    (hf : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k)
      (fun ρ ↦ z ρ.castSucc)) :
    kkSignedInducedMetric s f R z (Fin.last d) ν.castSucc =
      R * so2VectorPotential f ν (fun ρ ↦ z ρ.castSucc) := by
  rw [kkSignedInducedMetric_symm, kkSignedInducedMetric_castSucc_last hd s hR hf]

/-- Entrywise equality of the Kaluza–Klein remainder between `kkSignedInducedMetric s` and
`kkInducedMetric`. -/
theorem kkSignedInducedMetric_sub_kaluzaKleinMetric_eq {d N : ℕ} (hd : 0 < d) (s : Fin d → ℝ)
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N} {R : ℝ} (hR : R ≠ 0)
    {x : Fin d → ℝ} {x5 : ℝ}
    (hf : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k) x)
    (A B : Fin (d + 1)) :
    kkSignedInducedMetric s f R (Fin.snoc x x5) A B -
        kaluzaKleinMetric (Matrix.diagonal s) R (fun ρ ↦ so2VectorPotential f ρ x) A B =
      kkInducedMetric f R (Fin.snoc x x5) A B -
        kaluzaKleinMetric (Matrix.diagonal (lorentzSign d)) R
          (fun ρ ↦ so2VectorPotential f ρ x) A B := by
  have hsnoc : (fun ν : Fin d ↦ (Fin.snoc x x5 : Fin (d + 1) → ℝ) ν.castSucc) = x := by
    ext ν; simp
  have hf' : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k)
      (fun ν ↦ (Fin.snoc x x5 : Fin (d + 1) → ℝ) ν.castSucc) := by simpa [hsnoc] using hf
  refine Fin.lastCases ?_ (fun μ ↦ ?_) A
  · refine Fin.lastCases ?_ (fun ν ↦ ?_) B
    · rw [kkSignedInducedMetric_last_last hd s hR hf', kkInducedMetric_last_last hd hR hf',
        kaluzaKleinMetric_last_last, kaluzaKleinMetric_last_last]
    · rw [kkSignedInducedMetric_last_castSucc hd s hR hf',
        kkInducedMetric_last_castSucc hd hR hf', kaluzaKleinMetric_last_castSucc,
        kaluzaKleinMetric_last_castSucc]
  · refine Fin.lastCases ?_ (fun ν ↦ ?_) B
    · rw [kkSignedInducedMetric_castSucc_last hd s hR hf',
        kkInducedMetric_castSucc_last hd hR hf', kaluzaKleinMetric_castSucc_last,
        kaluzaKleinMetric_castSucc_last]
    · rw [kkSignedInducedMetric_apply, kkInducedMetric_apply,
        partialDeriv_kkImmersion_castSucc (μ := μ) hf',
        partialDeriv_kkImmersion_castSucc (μ := ν) hf', lorentzInner_append hd,
        signedInner_append_ones, lorentzInner_def, signedInner_single_single,
        signedInner_single_single, kaluzaKleinMetric_castSucc_castSucc,
        kaluzaKleinMetric_castSucc_castSucc]
      ring

/-- Uniform `O(R²)` bound between `kkSignedInducedMetric s` and
`kaluzaKleinMetric (Matrix.diagonal s)` across all `(A, B)`, `R ≠ 0`, and `x^5 : ℝ`. -/
theorem kkSignedInducedMetric_uniform_bound {d N : ℕ} (hd : 0 < d) (s : Fin d → ℝ)
    {f : (Fin d → ℝ) → finiteOrthonormalFrame ℝ 2 N} {x : Fin d → ℝ}
    (hf : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k) x) :
    ∃ C ≥ 0, ∀ (A B : Fin (d + 1)) (R : ℝ), R ≠ 0 → ∀ x5 : ℝ,
      |kkSignedInducedMetric s f R (Fin.snoc x x5) A B -
          kaluzaKleinMetric (Matrix.diagonal s) R
            (fun ρ ↦ so2VectorPotential f ρ x) A B| ≤ C * R ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := kkInducedMetric_uniform_bound hd hf
  refine ⟨C, hC0, fun A B R hR x5 ↦ ?_⟩
  rw [kkSignedInducedMetric_sub_kaluzaKleinMetric_eq hd s hR hf]
  exact hC A B R hR x5

/-- Pulled-back Minkowski metric `g_{μν} = η(∂_μ φ, ∂_ν φ)` on a slice
`φ : (Fin m → ℝ) → (Fin d → ℝ)`. -/
def sliceLorentzMetric {m d : ℕ} (φ : (Fin m → ℝ) → (Fin d → ℝ)) (x : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun μ ν ↦ lorentzInner d (partialDeriv φ μ x) (partialDeriv φ ν x)

/-- Definitional formula for `sliceLorentzMetric`. -/
theorem sliceLorentzMetric_def {m d : ℕ} (φ : (Fin m → ℝ) → (Fin d → ℝ)) (x : Fin m → ℝ) :
    sliceLorentzMetric φ x =
      Matrix.of fun μ ν ↦ lorentzInner d (partialDeriv φ μ x) (partialDeriv φ ν x) := by rfl

@[simp]
theorem sliceLorentzMetric_apply {m d : ℕ} (φ : (Fin m → ℝ) → (Fin d → ℝ)) (x : Fin m → ℝ)
    (μ ν : Fin m) :
    sliceLorentzMetric φ x μ ν = lorentzInner d (partialDeriv φ μ x) (partialDeriv φ ν x) := by rfl

/-- Slice Kaluza–Klein immersion `(u, x^5) ↦ (φ(u), kkRingVec (f u) R x^5)` from `(m + 1)`
dimensions into `(d + N)`-dimensional Lorentzian space (the 4D+N Kaluza–Klein immersion Eq. (12)
restricted to a spacetime slice `φ`). -/
def kkSliceImmersion {m d N : ℕ} (φ : (Fin m → ℝ) → (Fin d → ℝ))
    (f : (Fin m → ℝ) → finiteOrthonormalFrame ℝ 2 N) (R : ℝ)
    (z : Fin (m + 1) → ℝ) : Fin (d + N) → ℝ :=
  Fin.append (φ (fun ν ↦ z ν.castSucc))
    (kkRingVec (f (fun ν ↦ z ν.castSucc)) R (z (Fin.last m)))

/-- Definitional formula for `kkSliceImmersion`. -/
theorem kkSliceImmersion_def {m d N : ℕ} (φ : (Fin m → ℝ) → (Fin d → ℝ))
    (f : (Fin m → ℝ) → finiteOrthonormalFrame ℝ 2 N) (R : ℝ) (z : Fin (m + 1) → ℝ) :
    kkSliceImmersion φ f R z =
      Fin.append (φ (fun ν ↦ z ν.castSucc))
        (kkRingVec (f (fun ν ↦ z ν.castSucc)) R (z (Fin.last m))) := by rfl

@[simp]
theorem kkSliceImmersion_castAdd {m d N : ℕ} (φ : (Fin m → ℝ) → (Fin d → ℝ))
    (f : (Fin m → ℝ) → finiteOrthonormalFrame ℝ 2 N) (R : ℝ) (z : Fin (m + 1) → ℝ)
    (μ : Fin d) :
    kkSliceImmersion φ f R z (Fin.castAdd N μ) = φ (fun ν ↦ z ν.castSucc) μ := by
  simp [kkSliceImmersion_def]

@[simp]
theorem kkSliceImmersion_natAdd {m d N : ℕ} (φ : (Fin m → ℝ) → (Fin d → ℝ))
    (f : (Fin m → ℝ) → finiteOrthonormalFrame ℝ 2 N) (R : ℝ) (z : Fin (m + 1) → ℝ)
    (k : Fin N) :
    kkSliceImmersion φ f R z (Fin.natAdd d k) =
      kkRingVec (f (fun ν ↦ z ν.castSucc)) R (z (Fin.last m)) k := by
  simp [kkSliceImmersion_def]

/-- Induced `(m + 1) × (m + 1)` pseudo-Riemannian metric of `kkSliceImmersion` in `(d + N)`
dimensions with Lorentzian signature `lorentzSign (d + N)`. -/
def kkSliceInducedMetric {m d N : ℕ} (φ : (Fin m → ℝ) → (Fin d → ℝ))
    (f : (Fin m → ℝ) → finiteOrthonormalFrame ℝ 2 N) (R : ℝ)
    (z : Fin (m + 1) → ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun A B ↦
    lorentzInner (d + N) (partialDeriv (kkSliceImmersion φ f R) A z)
      (partialDeriv (kkSliceImmersion φ f R) B z)

/-- Definitional formula for `kkSliceInducedMetric`. -/
theorem kkSliceInducedMetric_def {m d N : ℕ} (φ : (Fin m → ℝ) → (Fin d → ℝ))
    (f : (Fin m → ℝ) → finiteOrthonormalFrame ℝ 2 N) (R : ℝ) (z : Fin (m + 1) → ℝ) :
    kkSliceInducedMetric φ f R z = Matrix.of fun A B ↦
      lorentzInner (d + N) (partialDeriv (kkSliceImmersion φ f R) A z)
        (partialDeriv (kkSliceImmersion φ f R) B z) := by rfl

@[simp]
theorem kkSliceInducedMetric_apply {m d N : ℕ} (φ : (Fin m → ℝ) → (Fin d → ℝ))
    (f : (Fin m → ℝ) → finiteOrthonormalFrame ℝ 2 N) (R : ℝ) (z : Fin (m + 1) → ℝ)
    (A B : Fin (m + 1)) :
    kkSliceInducedMetric φ f R z A B =
      lorentzInner (d + N) (partialDeriv (kkSliceImmersion φ f R) A z)
        (partialDeriv (kkSliceImmersion φ f R) B z) := by rfl

/-- Symmetry `g̃_{AB} = g̃_{BA}` of `kkSliceInducedMetric`. -/
theorem kkSliceInducedMetric_symm {m d N : ℕ} (φ : (Fin m → ℝ) → (Fin d → ℝ))
    (f : (Fin m → ℝ) → finiteOrthonormalFrame ℝ 2 N) (R : ℝ) (z : Fin (m + 1) → ℝ)
    (A B : Fin (m + 1)) :
    kkSliceInducedMetric φ f R z A B = kkSliceInducedMetric φ f R z B A := by
  simp only [kkSliceInducedMetric_apply, lorentzInner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private def kkSliceProjInit (m : ℕ) : (Fin (m + 1) → ℝ) →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi fun ν : Fin m ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℝ) ν.castSucc

private lemma kkSliceProjInit_single_castSucc {m : ℕ} (μ : Fin m) :
    kkSliceProjInit m (Pi.single μ.castSucc 1) = Pi.single μ 1 := by
  ext ν; simp [kkSliceProjInit, Pi.single_apply, Fin.castSucc_inj]

private lemma kkSliceProjInit_single_last (m : ℕ) :
    kkSliceProjInit m (Pi.single (Fin.last m) 1) = 0 := by
  ext ν
  simp [kkSliceProjInit, (Fin.castSucc_lt_last ν).ne]

private def kkSliceFDerivCLM {m d N : ℕ} (φ : (Fin m → ℝ) → (Fin d → ℝ))
    (f : (Fin m → ℝ) → finiteOrthonormalFrame ℝ 2 N) (R : ℝ) (z : Fin (m + 1) → ℝ) :
    (Fin (m + 1) → ℝ) →L[ℝ] (Fin (d + N) → ℝ) :=
  let x : Fin m → ℝ := fun ν ↦ z ν.castSucc
  let x5 : ℝ := z (Fin.last m)
  let pInit := kkSliceProjInit m
  let pLast : (Fin (m + 1) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)
  let df0 := fun k : Fin N ↦ (fderiv ℝ (fun y ↦ (f y).1 0 k) x).comp pInit
  let df1 := fun k : Fin N ↦ (fderiv ℝ (fun y ↦ (f y).1 1 k) x).comp pInit
  ContinuousLinearMap.pi fun I ↦
    Fin.addCases
      (fun μ : Fin d ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) μ).comp
          ((fderiv ℝ φ x).comp pInit))
      (fun k : Fin N ↦
        Real.cos (x5 / R) • (R • df0 k) +
          (R * (f x).1 0 k * (-Real.sin (x5 / R) * R⁻¹)) • pLast +
          (Real.sin (x5 / R) • (R • df1 k) +
            (R * (f x).1 1 k * (Real.cos (x5 / R) * R⁻¹)) • pLast))
      I

private lemma hasFDerivAt_kkSliceImmersion {m d N : ℕ}
    {φ : (Fin m → ℝ) → (Fin d → ℝ)}
    {f : (Fin m → ℝ) → finiteOrthonormalFrame ℝ 2 N} {R : ℝ} {z : Fin (m + 1) → ℝ}
    (hφ : DifferentiableAt ℝ φ (fun ν ↦ z ν.castSucc))
    (hf : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k)
      (fun ν ↦ z ν.castSucc)) :
    HasFDerivAt (kkSliceImmersion φ f R) (kkSliceFDerivCLM φ f R z) z := by
  rw [kkSliceFDerivCLM, hasFDerivAt_pi]
  intro I
  let x : Fin m → ℝ := fun ν ↦ z ν.castSucc
  let pInit := kkSliceProjInit m
  let pLast : (Fin (m + 1) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)
  refine Fin.addCases (fun μ ↦ ?_) (fun k ↦ ?_) I
  · simp only [Fin.addCases_left]
    have hcomp : HasFDerivAt (fun w ↦ φ (pInit w)) ((fderiv ℝ φ x).comp pInit) z :=
      hφ.hasFDerivAt.comp z pInit.hasFDerivAt
    have hproj :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) μ).hasFDerivAt.comp z hcomp
    exact hproj.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by
        simp [kkSliceImmersion_castAdd, pInit, kkSliceProjInit])
  · simp only [Fin.addCases_right]
    have hpf0 : HasFDerivAt (fun w ↦ (f (pInit w)).1 0 k)
        ((fderiv ℝ (fun y ↦ (f y).1 0 k) x).comp pInit) z :=
      show HasFDerivAt ((fun y ↦ (f y).1 0 k) ∘ pInit) _ z from
        (hf 0 k).hasFDerivAt.comp z pInit.hasFDerivAt
    have hpf1 : HasFDerivAt (fun w ↦ (f (pInit w)).1 1 k)
        ((fderiv ℝ (fun y ↦ (f y).1 1 k) x).comp pInit) z :=
      show HasFDerivAt ((fun y ↦ (f y).1 1 k) ∘ pInit) _ z from
        (hf 1 k).hasFDerivAt.comp z pInit.hasFDerivAt
    have hdiv : HasFDerivAt (fun w : Fin (m + 1) → ℝ ↦ w (Fin.last m) / R) (R⁻¹ • pLast) z :=
      (R⁻¹ • pLast).hasFDerivAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ by simp [pLast, div_eq_inv_mul])
    have hcos_eq : (-Real.sin (z (Fin.last m) / R)) • (R⁻¹ • pLast) =
        (-Real.sin (z (Fin.last m) / R) * R⁻¹) • pLast := by
      ext v; simp [pLast]; ring
    have hcos : HasFDerivAt (fun w : Fin (m + 1) → ℝ ↦ Real.cos (w (Fin.last m) / R))
        ((-Real.sin (z (Fin.last m) / R) * R⁻¹) • pLast) z := by
      rw [← hcos_eq]
      exact (Real.hasDerivAt_cos (z (Fin.last m) / R)).comp_hasFDerivAt z hdiv
    have hsin_eq : Real.cos (z (Fin.last m) / R) • (R⁻¹ • pLast) =
        (Real.cos (z (Fin.last m) / R) * R⁻¹) • pLast := by
      ext v; simp [pLast]; ring
    have hsin : HasFDerivAt (fun w : Fin (m + 1) → ℝ ↦ Real.sin (w (Fin.last m) / R))
        ((Real.cos (z (Fin.last m) / R) * R⁻¹) • pLast) z := by
      rw [← hsin_eq]
      exact (Real.hasDerivAt_sin (z (Fin.last m) / R)).comp_hasFDerivAt z hdiv
    have hterm0 := (hpf0.const_mul R).mul hcos
    have hterm1 := (hpf1.const_mul R).mul hsin
    convert hterm0.add hterm1 using 1
    · ext w; simp [kkSliceImmersion_natAdd, pInit, kkSliceProjInit]
    · ext v; simp [x, pInit, pLast, kkSliceProjInit]; ring

/-- Slice coordinate tangent vector `∂_μ X` of `kkSliceImmersion`. -/
theorem partialDeriv_kkSliceImmersion_castSucc {m d N : ℕ}
    {φ : (Fin m → ℝ) → (Fin d → ℝ)}
    {f : (Fin m → ℝ) → finiteOrthonormalFrame ℝ 2 N} {R : ℝ} {μ : Fin m}
    {z : Fin (m + 1) → ℝ}
    (hφ : DifferentiableAt ℝ φ (fun ν ↦ z ν.castSucc))
    (hf : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k)
      (fun ν ↦ z ν.castSucc)) :
    partialDeriv (kkSliceImmersion φ f R) μ.castSucc z =
      Fin.append (partialDeriv φ μ (fun ν ↦ z ν.castSucc)) (fun k ↦
        R * (Real.cos (z (Fin.last m) / R) *
            partialDeriv (fun y ↦ (f y).1 0 k) μ (fun ν ↦ z ν.castSucc) +
          Real.sin (z (Fin.last m) / R) *
            partialDeriv (fun y ↦ (f y).1 1 k) μ (fun ν ↦ z ν.castSucc))) := by
  rw [partialDeriv_eq_of_hasFDerivAt (hasFDerivAt_kkSliceImmersion hφ hf)]
  ext I
  refine Fin.addCases (fun ν ↦ ?_) (fun k ↦ ?_) I
  · simp [kkSliceFDerivCLM, kkSliceProjInit_single_castSucc, partialDeriv_def]
  · have hlast : (Pi.single μ.castSucc (1 : ℝ) : Fin (m + 1) → ℝ) (Fin.last m) = 0 := by
      simp [(Fin.castSucc_lt_last μ).ne']
    simp only [kkSliceFDerivCLM, ContinuousLinearMap.pi_apply, Fin.addCases_right,
      Fin.append_right, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, kkSliceProjInit_single_castSucc, hlast, smul_eq_mul,
      partialDeriv_def]
    ring

/-- Fifth-coordinate tangent vector `∂_5 X` of `kkSliceImmersion` when `R ≠ 0`. -/
theorem partialDeriv_kkSliceImmersion_last {m d N : ℕ}
    {φ : (Fin m → ℝ) → (Fin d → ℝ)}
    {f : (Fin m → ℝ) → finiteOrthonormalFrame ℝ 2 N} {R : ℝ} (hR : R ≠ 0)
    {z : Fin (m + 1) → ℝ}
    (hφ : DifferentiableAt ℝ φ (fun ν ↦ z ν.castSucc))
    (hf : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k)
      (fun ν ↦ z ν.castSucc)) :
    partialDeriv (kkSliceImmersion φ f R) (Fin.last m) z =
      Fin.append 0 (fun k ↦
        -(f (fun ν ↦ z ν.castSucc)).1 0 k * Real.sin (z (Fin.last m) / R) +
          (f (fun ν ↦ z ν.castSucc)).1 1 k * Real.cos (z (Fin.last m) / R)) := by
  rw [partialDeriv_eq_of_hasFDerivAt (hasFDerivAt_kkSliceImmersion hφ hf)]
  ext I
  refine Fin.addCases (fun ν ↦ ?_) (fun k ↦ ?_) I
  · simp [kkSliceFDerivCLM, kkSliceProjInit_single_last]
  · simp only [kkSliceFDerivCLM, ContinuousLinearMap.pi_apply, Fin.addCases_right,
      Fin.append_right, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, kkSliceProjInit_single_last, map_zero, Pi.single_eq_same,
      smul_eq_mul]
    have hR1 : R * R⁻¹ = 1 := mul_inv_cancel₀ hR
    linear_combination
      (-(f (fun ν ↦ z ν.castSucc)).1 0 k * Real.sin (z (Fin.last m) / R) +
        (f (fun ν ↦ z ν.castSucc)).1 1 k * Real.cos (z (Fin.last m) / R)) * hR1

/-- Exact `(5, 5)` component `g̃_{55} = 1` of `kkSliceInducedMetric` when `0 < m`, `0 < d`,
and `R ≠ 0`. -/
theorem kkSliceInducedMetric_last_last {m d N : ℕ} (hm : 0 < m) (hd : 0 < d)
    {φ : (Fin m → ℝ) → (Fin d → ℝ)}
    {f : (Fin m → ℝ) → finiteOrthonormalFrame ℝ 2 N} {R : ℝ} (hR : R ≠ 0)
    {z : Fin (m + 1) → ℝ}
    (hφ : DifferentiableAt ℝ φ (fun ν ↦ z ν.castSucc))
    (hf : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k)
      (fun ν ↦ z ν.castSucc)) :
    kkSliceInducedMetric φ f R z (Fin.last m) (Fin.last m) = 1 := by
  have h1 := kkInducedMetric_last_last hm hR hf
  rw [kkInducedMetric_apply, partialDeriv_kkImmersion_last hR hf, lorentzInner_append hm] at h1
  rw [kkSliceInducedMetric_apply, partialDeriv_kkSliceImmersion_last hR hφ hf,
    lorentzInner_append hd]
  have hz1 : lorentzInner d 0 0 = 0 := by simp
  have hz2 : lorentzInner m 0 0 = 0 := by simp
  linarith

/-- Exact `(μ, 5)` component `g̃_{μ5} = R A_μ(x)` of `kkSliceInducedMetric` (Eq. (11)). -/
theorem kkSliceInducedMetric_castSucc_last {m d N : ℕ} (hm : 0 < m) (hd : 0 < d)
    {φ : (Fin m → ℝ) → (Fin d → ℝ)}
    {f : (Fin m → ℝ) → finiteOrthonormalFrame ℝ 2 N} {R : ℝ} (hR : R ≠ 0)
    {μ : Fin m} {z : Fin (m + 1) → ℝ}
    (hφ : DifferentiableAt ℝ φ (fun ν ↦ z ν.castSucc))
    (hf : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k)
      (fun ν ↦ z ν.castSucc)) :
    kkSliceInducedMetric φ f R z μ.castSucc (Fin.last m) =
      R * so2VectorPotential f μ (fun ν ↦ z ν.castSucc) := by
  have h1 := kkInducedMetric_castSucc_last hm hR (μ := μ) hf
  rw [kkInducedMetric_apply, partialDeriv_kkImmersion_castSucc hf,
    partialDeriv_kkImmersion_last hR hf, lorentzInner_append hm] at h1
  rw [kkSliceInducedMetric_apply, partialDeriv_kkSliceImmersion_castSucc hφ hf,
    partialDeriv_kkSliceImmersion_last hR hφ hf, lorentzInner_append hd]
  have hz1 : lorentzInner d (partialDeriv φ μ (fun ν ↦ z ν.castSucc)) 0 = 0 := by simp
  have hz2 : lorentzInner m (Pi.single μ 1) 0 = 0 := by simp
  linarith

/-- Exact `(5, ν)` component `g̃_{5ν} = R A_ν(x)` of `kkSliceInducedMetric`. -/
theorem kkSliceInducedMetric_last_castSucc {m d N : ℕ} (hm : 0 < m) (hd : 0 < d)
    {φ : (Fin m → ℝ) → (Fin d → ℝ)}
    {f : (Fin m → ℝ) → finiteOrthonormalFrame ℝ 2 N} {R : ℝ} (hR : R ≠ 0)
    {ν : Fin m} {z : Fin (m + 1) → ℝ}
    (hφ : DifferentiableAt ℝ φ (fun ρ ↦ z ρ.castSucc))
    (hf : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k)
      (fun ρ ↦ z ρ.castSucc)) :
    kkSliceInducedMetric φ f R z (Fin.last m) ν.castSucc =
      R * so2VectorPotential f ν (fun ρ ↦ z ρ.castSucc) := by
  rw [kkSliceInducedMetric_symm, kkSliceInducedMetric_castSucc_last hm hd hR hφ hf]

/-- Entrywise equality of the Kaluza–Klein remainder between `kkSliceInducedMetric φ` (with
pulled-back base metric `sliceLorentzMetric φ x`) and `kkInducedMetric`. -/
theorem kkSliceInducedMetric_sub_kaluzaKleinMetric_eq {m d N : ℕ} (hm : 0 < m) (hd : 0 < d)
    {φ : (Fin m → ℝ) → (Fin d → ℝ)}
    {f : (Fin m → ℝ) → finiteOrthonormalFrame ℝ 2 N} {R : ℝ} (hR : R ≠ 0)
    {x : Fin m → ℝ} {x5 : ℝ}
    (hφ : DifferentiableAt ℝ φ x)
    (hf : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k) x)
    (A B : Fin (m + 1)) :
    kkSliceInducedMetric φ f R (Fin.snoc x x5) A B -
        kaluzaKleinMetric (sliceLorentzMetric φ x) R
          (fun ρ ↦ so2VectorPotential f ρ x) A B =
      kkInducedMetric f R (Fin.snoc x x5) A B -
        kaluzaKleinMetric (Matrix.diagonal (lorentzSign m)) R
          (fun ρ ↦ so2VectorPotential f ρ x) A B := by
  have hsnoc : (fun ν : Fin m ↦ (Fin.snoc x x5 : Fin (m + 1) → ℝ) ν.castSucc) = x := by
    ext ν; simp
  have hφ' : DifferentiableAt ℝ φ (fun ν ↦ (Fin.snoc x x5 : Fin (m + 1) → ℝ) ν.castSucc) := by
    simpa [hsnoc] using hφ
  have hf' : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k)
      (fun ν ↦ (Fin.snoc x x5 : Fin (m + 1) → ℝ) ν.castSucc) := by simpa [hsnoc] using hf
  refine Fin.lastCases ?_ (fun μ ↦ ?_) A
  · refine Fin.lastCases ?_ (fun ν ↦ ?_) B
    · rw [kkSliceInducedMetric_last_last hm hd hR hφ' hf', kkInducedMetric_last_last hm hR hf',
        kaluzaKleinMetric_last_last, kaluzaKleinMetric_last_last]
    · rw [kkSliceInducedMetric_last_castSucc hm hd hR hφ' hf',
        kkInducedMetric_last_castSucc hm hR hf', kaluzaKleinMetric_last_castSucc,
        kaluzaKleinMetric_last_castSucc]
  · refine Fin.lastCases ?_ (fun ν ↦ ?_) B
    · rw [kkSliceInducedMetric_castSucc_last hm hd hR hφ' hf',
        kkInducedMetric_castSucc_last hm hR hf', kaluzaKleinMetric_castSucc_last,
        kaluzaKleinMetric_castSucc_last]
    · rw [kkSliceInducedMetric_apply, kkInducedMetric_apply,
        partialDeriv_kkSliceImmersion_castSucc (μ := μ) hφ' hf',
        partialDeriv_kkSliceImmersion_castSucc (μ := ν) hφ' hf',
        partialDeriv_kkImmersion_castSucc (μ := μ) hf',
        partialDeriv_kkImmersion_castSucc (μ := ν) hf',
        lorentzInner_append hd, lorentzInner_append hm,
        kaluzaKleinMetric_castSucc_castSucc, kaluzaKleinMetric_castSucc_castSucc,
        sliceLorentzMetric_apply, hsnoc]
      have hdiag : lorentzInner m (Pi.single μ 1) (Pi.single ν 1) =
          Matrix.diagonal (lorentzSign m) μ ν := by
        rw [lorentzInner_apply, Fintype.sum_eq_single μ]
        · by_cases h : μ = ν
          · subst h; simp
          · simp [h]
        · intro i hi; simp [Pi.single_eq_of_ne hi]
      rw [hdiag]
      ring

/-- Uniform `O(R²)` bound between `kkSliceInducedMetric φ` and
`kaluzaKleinMetric (sliceLorentzMetric φ x)` across all `(A, B)`, `R ≠ 0`, and `x^5 : ℝ`. -/
theorem kkSliceInducedMetric_uniform_bound {m d N : ℕ} (hm : 0 < m) (hd : 0 < d)
    {φ : (Fin m → ℝ) → (Fin d → ℝ)}
    {f : (Fin m → ℝ) → finiteOrthonormalFrame ℝ 2 N} {x : Fin m → ℝ}
    (hφ : DifferentiableAt ℝ φ x)
    (hf : ∀ a : Fin 2, ∀ k : Fin N, DifferentiableAt ℝ (fun y ↦ (f y).1 a k) x) :
    ∃ C ≥ 0, ∀ (A B : Fin (m + 1)) (R : ℝ), R ≠ 0 → ∀ x5 : ℝ,
      |kkSliceInducedMetric φ f R (Fin.snoc x x5) A B -
          kaluzaKleinMetric (sliceLorentzMetric φ x) R
            (fun ρ ↦ so2VectorPotential f ρ x) A B| ≤ C * R ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := kkInducedMetric_uniform_bound hm hf
  refine ⟨C, hC0, fun A B R hR x5 ↦ ?_⟩
  rw [kkSliceInducedMetric_sub_kaluzaKleinMetric_eq hm hd hR hφ hf]
  exact hC A B R hR x5

end

end Papers.arxiv_1308_1092
