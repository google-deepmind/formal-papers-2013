module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanfang Zhang, Jinchuan Hou, Xiaofei Qi,
   "Characterizing derivations for any nest algebras on Banach spaces by their behaviors at an
   injective operator", arXiv:1311.5276 (v1), https://arxiv.org/abs/1311.5276. Original paper
   copyright (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1311_5276.DerivableLemmas
public import Papers.arxiv_1311_5276.UpperGapLemmas
public import Papers.arxiv_1311_5276.LowerGapLemmas

/-!
# Boundary-Gap Derivation Proofs: Section 3 Cases 1 and 2 (`arXiv:1311.5276v1`)

This module formalizes Section 3, Case 1 (`main.tex:791-971`, Claims 1.1 and 1.2) and Case 2
(`main.tex:973-977`) of Yanfang Zhang, Jinchuan Hou, and Xiaofei Qi (`arXiv:1311.5276v1`). When a
nest `𝒩` on a complex Banach space `X` with `dim X ≥ 2` has an upper gap (`X₋ ≠ X`, Case 1) or
a lower gap (`{0}₊ ≠ {0}`, Case 2), any linear map `δ : Alg 𝒩 →ₗ[ℂ] Alg 𝒩` derivable at an
injective or dense-range operator `Z ∈ Alg 𝒩` is a derivation.

## Main declarations

- `Papers.«arxiv-1311.5276».case_1_denseRange`: Section 3, Claim 1.1 (`X₋ ≠ X`, `Z` dense range).
- `Papers.«arxiv-1311.5276».case_1_injective`: Section 3, Claim 1.2 (`X₋ ≠ X`, `Z` injective).
- `Papers.«arxiv-1311.5276».case_1`: Section 3, Case 1 (`X₋ ≠ X`).
- `Papers.«arxiv-1311.5276».case_2_denseRange`: Section 3, Case 2 (`{0}₊ ≠ {0}`, `Z` dense range).
- `Papers.«arxiv-1311.5276».case_2_injective`: Section 3, Case 2 (`{0}₊ ≠ {0}`, `Z` injective).
- `Papers.«arxiv-1311.5276».case_2`: Section 3, Case 2 (`{0}₊ ≠ {0}`).

## Source correspondence

Compiled source: `main.tex` (`arXiv:1311.5276v1`).
- Section 3, Case 1 (`main.tex:791-971`), Claims 1.1–1.2, Eqs. (3.3)–(3.4):
  `case_1_denseRange`, `case_1_injective`, `case_1`.
- Section 3, Case 2 (`main.tex:973-977`):
  `case_2_denseRange`, `case_2_injective`, `case_2`.
-/

public section

namespace Papers.arxiv_1311_5276

open ContinuousLinearMap
open scoped Ring

/-! ### Shared Rank-One Derivability, Resolvent Cancellation, and Two-Parameter Helpers -/

section SharedHelpers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {𝒩 : Set (ClosedSubmodule ℂ X)}

private lemma precomp_add (A B : X →L[ℂ] X) :
    (precomp ℂ (A + B) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) =
      precomp ℂ A + precomp ℂ B := by
  ext g z; simp

private lemma precomp_sub (A B : X →L[ℂ] X) :
    (precomp ℂ (A - B) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) =
      precomp ℂ A - precomp ℂ B := by
  ext g z; simp

private lemma precomp_neg (A : X →L[ℂ] X) :
    (precomp ℂ (-A) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) =
      -(precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) := by
  ext g z; simp

private lemma precomp_smul (c : ℂ) (A : X →L[ℂ] X) :
    (precomp ℂ (c • A) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) =
      c • (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) := by
  ext g z; simp

lemma derivable_smulRight_mul_of_denseRange
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[ℂ] BanachNest.nestAlgebra 𝒩}
    {Z : BanachNest.nestAlgebra 𝒩} (hZ : DenseRange (Z : X →L[ℂ] X))
    (hδ : IsDerivableAt δ Z) (u : BanachNest.nestAlgebra 𝒩) {x : X} {f : StrongDual ℂ X}
    (hu : (u : X →L[ℂ] X) = f.smulRight x) :
    δ (u * Z) = δ u * Z + u * δ Z := by
  have h26 := lemma_2_6_denseRange hZ hδ
  by_cases hfx : f x = 0
  · have hsq : u ^ 2 = 0 := (sq_eq_zero_nestAlgebra_iff u.2).mpr <| by
      rw [hu]
      exact BanachNest.smulRight_sq_eq_zero_of_apply_eq_zero hfx
    exact (h26.2 u hsq).1
  · let P : BanachNest.nestAlgebra 𝒩 := (f x)⁻¹ • u
    have hP_eq : (P : X →L[ℂ] X) = ((f x)⁻¹ • f).smulRight x := by
      change (f x)⁻¹ • (u : X →L[ℂ] X) = _
      rw [hu]
      ext z
      simp [smul_smul]
    have hP_idem : IsIdempotentElem P := (isIdempotentElem_nestAlgebra_iff P.2).mpr <| by
      rw [hP_eq]
      exact BanachNest.isIdempotentElem_smulRight_of_apply_eq_one
        (by simp [smul_eq_mul, inv_mul_cancel₀ hfx])
    have hPZ := (h26.1 P hP_idem).1
    have huP : u = f x • P := by
      ext1
      change (u : X →L[ℂ] X) = f x • ((f x)⁻¹ • (u : X →L[ℂ] X))
      rw [smul_smul, mul_inv_cancel₀ hfx, one_smul]
    have hδu : δ u = f x • δ P := by rw [huP, map_smul]
    calc δ (u * Z) = δ ((f x • P) * Z) := by rw [← huP]
      _ = f x • δ (P * Z) := by rw [Algebra.smul_mul_assoc, map_smul]
      _ = f x • (δ P * Z + P * δ Z) := by rw [hPZ]
      _ = δ u * Z + u * δ Z := by
          rw [smul_add, ← Algebra.smul_mul_assoc, ← Algebra.smul_mul_assoc, ← hδu, ← huP]

lemma derivable_mul_smulRight_of_injective
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[ℂ] BanachNest.nestAlgebra 𝒩}
    {Z : BanachNest.nestAlgebra 𝒩} (hZ : Function.Injective (Z : X →L[ℂ] X))
    (hδ : IsDerivableAt δ Z) (u : BanachNest.nestAlgebra 𝒩) {x : X} {f : StrongDual ℂ X}
    (hu : (u : X →L[ℂ] X) = f.smulRight x) :
    δ (Z * u) = δ Z * u + Z * δ u := by
  have h26 := lemma_2_6_injective hZ hδ
  by_cases hfx : f x = 0
  · have hsq : u ^ 2 = 0 := (sq_eq_zero_nestAlgebra_iff u.2).mpr <| by
      rw [hu]
      exact BanachNest.smulRight_sq_eq_zero_of_apply_eq_zero hfx
    exact (h26.2 u hsq).1
  · let P : BanachNest.nestAlgebra 𝒩 := (f x)⁻¹ • u
    have hP_eq : (P : X →L[ℂ] X) = ((f x)⁻¹ • f).smulRight x := by
      change (f x)⁻¹ • (u : X →L[ℂ] X) = _
      rw [hu]
      ext z
      simp [smul_smul]
    have hP_idem : IsIdempotentElem P := (isIdempotentElem_nestAlgebra_iff P.2).mpr <| by
      rw [hP_eq]
      exact BanachNest.isIdempotentElem_smulRight_of_apply_eq_one
        (by simp [smul_eq_mul, inv_mul_cancel₀ hfx])
    have hZP := (h26.1 P hP_idem).1
    have huP : u = f x • P := by
      ext1
      change (u : X →L[ℂ] X) = f x • ((f x)⁻¹ • (u : X →L[ℂ] X))
      rw [smul_smul, mul_inv_cancel₀ hfx, one_smul]
    have hδu : δ u = f x • δ P := by rw [huP, map_smul]
    calc δ (Z * u) = δ (Z * (f x • P)) := by rw [← huP]
      _ = f x • δ (Z * P) := by rw [Algebra.mul_smul_comm, map_smul]
      _ = f x • (δ Z * P + Z * δ P) := by rw [hZP]
      _ = δ Z * u + Z * δ u := by
          rw [smul_add, ← Algebra.mul_smul_comm, ← Algebra.mul_smul_comm, ← hδu, ← huP]

lemma resolvent_norm_lt {T : X →L[ℂ] X} {x : X} {f : StrongDual ℂ X} {μ : ℂ}
    (hμ : ‖T‖ + ‖x‖ * ‖f‖ < ‖μ‖) : ‖T‖ < ‖μ‖ :=
  lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg (norm_nonneg x) (norm_nonneg f))) hμ

lemma small_nonzero_left {T : X →L[ℂ] X} {μ : ℂ} (hTμ : ‖T‖ < ‖μ‖)
    (x : X) (f : StrongDual ℂ X) :
    let t : ℂ := ((‖μ‖ - ‖T‖) / (2 * (‖x‖ * ‖f‖ + 1)) : ℝ)
    t ≠ 0 ∧ ‖T‖ + ‖t • x‖ * ‖f‖ < ‖μ‖ := by
  intro t
  have hpos : 0 < ‖μ‖ - ‖T‖ := sub_pos.mpr hTμ
  have hden : 0 < 2 * (‖x‖ * ‖f‖ + 1) := by positivity
  have hr_pos : 0 < (‖μ‖ - ‖T‖) / (2 * (‖x‖ * ‖f‖ + 1)) := div_pos hpos hden
  refine ⟨Complex.ofReal_ne_zero.mpr hr_pos.ne', ?_⟩
  have hnt : ‖t‖ = (‖μ‖ - ‖T‖) / (2 * (‖x‖ * ‖f‖ + 1)) := by
    dsimp only [t]
    rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  have hlt : ‖t • x‖ * ‖f‖ < ‖μ‖ - ‖T‖ := by
    rw [norm_smul, hnt, mul_assoc]
    calc ((‖μ‖ - ‖T‖) / (2 * (‖x‖ * ‖f‖ + 1))) * (‖x‖ * ‖f‖)
        < ((‖μ‖ - ‖T‖) / (2 * (‖x‖ * ‖f‖ + 1))) * (‖x‖ * ‖f‖ + 1) := by
          gcongr
          linarith
      _ = (‖μ‖ - ‖T‖) / 2 := by field_simp
      _ < ‖μ‖ - ‖T‖ := half_lt_self hpos
  linarith

private lemma small_nonzero_right {T : X →L[ℂ] X} {μ : ℂ} (hTμ : ‖T‖ < ‖μ‖)
    (x : X) (f : StrongDual ℂ X) :
    let t : ℂ := ((‖μ‖ - ‖T‖) / (2 * (‖x‖ * ‖f‖ + 1)) : ℝ)
    t ≠ 0 ∧ ‖T‖ + ‖x‖ * ‖t • f‖ < ‖μ‖ := by
  intro t
  have hpos : 0 < ‖μ‖ - ‖T‖ := sub_pos.mpr hTμ
  have hden : 0 < 2 * (‖x‖ * ‖f‖ + 1) := by positivity
  have hr_pos : 0 < (‖μ‖ - ‖T‖) / (2 * (‖x‖ * ‖f‖ + 1)) := div_pos hpos hden
  refine ⟨Complex.ofReal_ne_zero.mpr hr_pos.ne', ?_⟩
  have hnt : ‖t‖ = (‖μ‖ - ‖T‖) / (2 * (‖x‖ * ‖f‖ + 1)) := by
    dsimp only [t]
    rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  have hlt : ‖x‖ * ‖t • f‖ < ‖μ‖ - ‖T‖ := by
    rw [norm_smul, hnt, mul_left_comm]
    calc ((‖μ‖ - ‖T‖) / (2 * (‖x‖ * ‖f‖ + 1))) * (‖x‖ * ‖f‖)
        < ((‖μ‖ - ‖T‖) / (2 * (‖x‖ * ‖f‖ + 1))) * (‖x‖ * ‖f‖ + 1) := by
          gcongr
          linarith
      _ = (‖μ‖ - ‖T‖) / 2 := by field_simp
      _ < ‖μ‖ - ‖T‖ := half_lt_self hpos
  linarith

private lemma resolvent_pair_spec [CompleteSpace X]
    (T : BanachNest.nestAlgebra 𝒩) {x : X} {f : StrongDual ℂ X}
    (hxf : f.smulRight x ∈ BanachNest.nestAlgebra 𝒩)
    {μ : ℂ} (hμ : ‖(T : X →L[ℂ] X)‖ + ‖x‖ * ‖f‖ < ‖μ‖) :
    let R_op : X →L[ℂ] X := μ • (1 : X →L[ℂ] X) - (T : X →L[ℂ] X)
    let W_op : X →L[ℂ] X := R_op⁻¹ʳ
    let W : BanachNest.nestAlgebra 𝒩 :=
      ⟨W_op, BanachNest.inv_smul_one_sub_mem_nestAlgebra T.2 (resolvent_norm_lt hμ)⟩
    let R : BanachNest.nestAlgebra 𝒩 :=
      ⟨R_op, sub_mem ((BanachNest.nestAlgebra 𝒩).smul_mem (one_mem _) μ) T.2⟩
    let u : BanachNest.nestAlgebra 𝒩 := ⟨f.smulRight x, hxf⟩
    let v : BanachNest.nestAlgebra 𝒩 := W * u * W
    let c : ℂ := (1 - f (W_op x))⁻¹
    R_op * W_op = 1 ∧ W_op * R_op = 1 ∧ R * W = 1 ∧ W * R = 1 ∧
      (R - u) * (W + c • v) = 1 ∧ (W + c • v) * (R - u) = 1 := by
  intro R_op W_op W R u v c
  obtain ⟨_, -, _, hAB, hBA⟩ := smul_one_sub_smulRight_inv_spec T.2 hxf hμ
  have hunit : IsUnit R_op := BanachNest.isUnit_smul_one_sub_of_norm_lt (resolvent_norm_lt hμ)
  have hRW_op : R_op * W_op = 1 := Ring.mul_inverse_cancel R_op hunit
  have hWR_op : W_op * R_op = 1 := Ring.inverse_mul_cancel R_op hunit
  have hBinv_eq : ((W + c • v : BanachNest.nestAlgebra 𝒩) : X →L[ℂ] X) =
      (1 + c • f.smulRight (W_op x)) * W_op := by
    change W_op + c • (W_op * f.smulRight x * W_op) = _
    rw [add_mul, one_mul, smul_mul_assoc, comp_smulRight]
  refine ⟨hRW_op, hWR_op, Subtype.ext hRW_op, Subtype.ext hWR_op, Subtype.ext ?_, Subtype.ext ?_⟩
  · change (R_op - f.smulRight x) * ((W + c • v : BanachNest.nestAlgebra 𝒩) : X →L[ℂ] X) = 1
    rw [hBinv_eq]; exact hAB
  · change ((W + c • v : BanachNest.nestAlgebra 𝒩) : X →L[ℂ] X) * (R_op - f.smulRight x) = 1
    rw [hBinv_eq]; exact hBA

/-- Cancelling `Z` on the right in `Z = A * (Binv * Z)` produces an operator identity in
`X →L[ℂ] X` independent of `Z` and of the gap case. -/
lemma denseRange_resolvent_cancel [CompleteSpace X]
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[ℂ] BanachNest.nestAlgebra 𝒩}
    {Z : BanachNest.nestAlgebra 𝒩} (hZ : DenseRange (Z : X →L[ℂ] X))
    (hδ : IsDerivableAt δ Z) (T : BanachNest.nestAlgebra 𝒩)
    {x : X} {f : StrongDual ℂ X} (hxf : f.smulRight x ∈ BanachNest.nestAlgebra 𝒩)
    {μ : ℂ} (hμ : ‖(T : X →L[ℂ] X)‖ + ‖x‖ * ‖f‖ < ‖μ‖) :
    let R_op : X →L[ℂ] X := μ • (1 : X →L[ℂ] X) - (T : X →L[ℂ] X)
    let W_op : X →L[ℂ] X := R_op⁻¹ʳ
    let W : BanachNest.nestAlgebra 𝒩 :=
      ⟨W_op, BanachNest.inv_smul_one_sub_mem_nestAlgebra T.2 (resolvent_norm_lt hμ)⟩
    let u : BanachNest.nestAlgebra 𝒩 := ⟨f.smulRight x, hxf⟩
    let v : BanachNest.nestAlgebra 𝒩 := W * u * W
    let c : ℂ := (1 - f (W_op x))⁻¹
    let DT : X →L[ℂ] X := (δ T : X →L[ℂ] X)
    let Du : X →L[ℂ] X := (δ u : X →L[ℂ] X)
    let Dv : X →L[ℂ] X := (δ v : X →L[ℂ] X)
    (-(c • DT * (v : X →L[ℂ] X)) - Du * W_op - c • Du * (v : X →L[ℂ] X) +
      c • R_op * Dv - (u : X →L[ℂ] X) * W_op * DT * W_op -
      c • (u : X →L[ℂ] X) * Dv) = 0 := by
  intro R_op W_op W u v c DT Du Dv
  let R : BanachNest.nestAlgebra 𝒩 := ⟨R_op, sub_mem ((BanachNest.nestAlgebra 𝒩).smul_mem
    (one_mem _) μ) T.2⟩
  let A : BanachNest.nestAlgebra 𝒩 := R - u
  let Binv : BanachNest.nestAlgebra 𝒩 := W + c • v
  obtain ⟨hRW_op, -, hRW, hWR, hAB_alg, -⟩ := resolvent_pair_spec T hxf hμ
  have hfac : A * (Binv * Z) = Z := by rw [← mul_assoc, hAB_alg, one_mul]
  have hδ1 : δ 1 = 0 := lemma_2_5 (Or.inr hZ) hδ
  have hδR : δ R = -δ T := by
    have hR_eq : R = μ • 1 - T := rfl
    rw [hR_eq, map_sub, map_smul, hδ1, smul_zero, zero_sub]
  have hδA : δ A = -δ T - δ u := by
    have hA_eq : A = R - u := rfl
    rw [hA_eq, map_sub, hδR]
  have hv_eq : (v : X →L[ℂ] X) = (precomp ℂ W_op f).smulRight (W_op x) := by
    change W_op * f.smulRight x * W_op = _
    rw [comp_smulRight, smulRight_comp]
  have hδWZ : δ (W * Z) = W * δ Z + W * δ T * W * Z := by
    have h := derivable_inv_mul hδ hRW hWR
    rw [hδR, mul_neg, neg_mul, neg_mul, sub_neg_eq_add] at h
    exact h
  have hδvZ : δ (v * Z) = δ v * Z + v * δ Z :=
    derivable_smulRight_mul_of_denseRange hZ hδ v hv_eq
  have hδBZ : δ (Binv * Z) = (W + c • v) * δ Z + (W * δ T * W + c • δ v) * Z := by
    have hB_eq : Binv * Z = W * Z + c • (v * Z) := by
      change (W + c • v) * Z = _
      rw [add_mul, Algebra.smul_mul_assoc]
    rw [hB_eq, map_add, map_smul, hδWZ, hδvZ]
    simp only [add_mul, smul_add, Algebra.smul_mul_assoc]
    abel
  have hder_val := congrArg Subtype.val (isDerivableAt_iff.mp hδ A (Binv * Z) hfac)
  have hAδB : (A * δ (Binv * Z) : X →L[ℂ] X) =
      (δ Z : X →L[ℂ] X) + (A : X →L[ℂ] X) * (W_op * DT * W_op + c • Dv) * (Z : X →L[ℂ] X) := by
    have hB_val : (δ (Binv * Z) : X →L[ℂ] X) =
        (Binv : X →L[ℂ] X) * (δ Z : X →L[ℂ] X) + (W_op * DT * W_op + c • Dv) * (Z : X →L[ℂ] X) :=
      congrArg Subtype.val hδBZ
    have hAB_val : (A : X →L[ℂ] X) * (Binv : X →L[ℂ] X) = 1 := congrArg Subtype.val hAB_alg
    rw [hB_val, mul_add, ← mul_assoc (A : X →L[ℂ] X) (Binv : X →L[ℂ] X), hAB_val, one_mul]
    simp only [mul_assoc]
  have hδAB : (δ A * (Binv * Z) : X →L[ℂ] X) =
      ((-DT - Du) * (W_op + c • (v : X →L[ℂ] X))) * (Z : X →L[ℂ] X) := by
    have hA_val : (δ A : X →L[ℂ] X) = -DT - Du := congrArg Subtype.val hδA
    change (δ A : X →L[ℂ] X) * ((Binv : X →L[ℂ] X) * (Z : X →L[ℂ] X)) = _
    rw [hA_val, ← mul_assoc]
    rfl
  have htot : ((-DT - Du) * (W_op + c • (v : X →L[ℂ] X)) +
      (R_op - (u : X →L[ℂ] X)) * (W_op * DT * W_op + c • Dv)) * (Z : X →L[ℂ] X) = 0 := by
    have h1 : (δ Z : X →L[ℂ] X) +
        ((-DT - Du) * (W_op + c • (v : X →L[ℂ] X)) +
          (R_op - (u : X →L[ℂ] X)) * (W_op * DT * W_op + c • Dv)) * (Z : X →L[ℂ] X) =
        (δ Z : X →L[ℂ] X) := by
      calc (δ Z : X →L[ℂ] X) +
            ((-DT - Du) * (W_op + c • (v : X →L[ℂ] X)) +
              (R_op - (u : X →L[ℂ] X)) * (W_op * DT * W_op + c • Dv)) * (Z : X →L[ℂ] X)
          = ((-DT - Du) * (W_op + c • (v : X →L[ℂ] X))) * (Z : X →L[ℂ] X) +
              ((δ Z : X →L[ℂ] X) + (A : X →L[ℂ] X) * (W_op * DT * W_op + c • Dv) *
                (Z : X →L[ℂ] X)) := by
            rw [add_mul]; abel
        _ = (δ A * (Binv * Z) + A * δ (Binv * Z) : X →L[ℂ] X) := by rw [hδAB, hAδB]
        _ = (δ Z : X →L[ℂ] X) := hder_val
    exact add_left_cancel (a := (δ Z : X →L[ℂ] X)) (by rw [h1, add_zero])
  have hcancel := eq_zero_of_mul_eq_zero_of_denseRange hZ htot
  calc -(c • DT * (v : X →L[ℂ] X)) - Du * W_op - c • Du * (v : X →L[ℂ] X) +
        c • R_op * Dv - (u : X →L[ℂ] X) * W_op * DT * W_op - c • (u : X →L[ℂ] X) * Dv
      = (-DT * W_op + R_op * W_op * DT * W_op) +
          (-(c • DT * (v : X →L[ℂ] X)) - Du * W_op - c • Du * (v : X →L[ℂ] X) +
            c • R_op * Dv - (u : X →L[ℂ] X) * W_op * DT * W_op - c • (u : X →L[ℂ] X) * Dv) := by
        rw [hRW_op, one_mul, neg_mul, neg_add_cancel, zero_add]
    _ = (-DT - Du) * (W_op + c • (v : X →L[ℂ] X)) +
          (R_op - (u : X →L[ℂ] X)) * (W_op * DT * W_op + c • Dv) := by
        simp only [sub_mul, mul_add, neg_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
        module
    _ = 0 := hcancel

/-- Cancelling `Z` on the left in `Z = (Z * Binv) * A` produces the raw operator identity in
`X →L[ℂ] X` before multiplying by `R` on the left. -/
lemma injective_resolvent_cancel_raw [CompleteSpace X]
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[ℂ] BanachNest.nestAlgebra 𝒩}
    {Z : BanachNest.nestAlgebra 𝒩} (hZ : Function.Injective (Z : X →L[ℂ] X))
    (hδ : IsDerivableAt δ Z) (T : BanachNest.nestAlgebra 𝒩)
    {x : X} {f : StrongDual ℂ X} (hxf : f.smulRight x ∈ BanachNest.nestAlgebra 𝒩)
    {μ : ℂ} (hμ : ‖(T : X →L[ℂ] X)‖ + ‖x‖ * ‖f‖ < ‖μ‖) :
    let R_op : X →L[ℂ] X := μ • (1 : X →L[ℂ] X) - (T : X →L[ℂ] X)
    let W_op : X →L[ℂ] X := R_op⁻¹ʳ
    let u : BanachNest.nestAlgebra 𝒩 := ⟨f.smulRight x, hxf⟩
    let v : BanachNest.nestAlgebra 𝒩 :=
      ⟨W_op, BanachNest.inv_smul_one_sub_mem_nestAlgebra T.2 (resolvent_norm_lt hμ)⟩ * u *
        ⟨W_op, BanachNest.inv_smul_one_sub_mem_nestAlgebra T.2 (resolvent_norm_lt hμ)⟩
    ((W_op * (δ T : X →L[ℂ] X) * W_op +
        (1 - f (W_op x))⁻¹ • (δ v : X →L[ℂ] X)) * (R_op - (u : X →L[ℂ] X)) +
      (W_op + (1 - f (W_op x))⁻¹ • (v : X →L[ℂ] X)) *
        (-(δ T : X →L[ℂ] X) - (δ u : X →L[ℂ] X))) = 0 := by
  intro R_op W_op u v
  let W : BanachNest.nestAlgebra 𝒩 :=
    ⟨W_op, BanachNest.inv_smul_one_sub_mem_nestAlgebra T.2 (resolvent_norm_lt hμ)⟩
  let c : ℂ := (1 - f (W_op x))⁻¹
  let DT : X →L[ℂ] X := (δ T : X →L[ℂ] X)
  let Du : X →L[ℂ] X := (δ u : X →L[ℂ] X)
  let Dv : X →L[ℂ] X := (δ v : X →L[ℂ] X)
  let R : BanachNest.nestAlgebra 𝒩 := ⟨R_op, sub_mem ((BanachNest.nestAlgebra 𝒩).smul_mem
    (one_mem _) μ) T.2⟩
  let A : BanachNest.nestAlgebra 𝒩 := R - u
  let Binv : BanachNest.nestAlgebra 𝒩 := W + c • v
  obtain ⟨-, -, hRW, hWR, -, hBA_alg⟩ := resolvent_pair_spec T hxf hμ
  have hfac : (Z * Binv) * A = Z := by rw [mul_assoc, hBA_alg, mul_one]
  have hδ1 : δ 1 = 0 := lemma_2_5 (Or.inl hZ) hδ
  have hδR : δ R = -δ T := by
    have hR_eq : R = μ • 1 - T := rfl
    rw [hR_eq, map_sub, map_smul, hδ1, smul_zero, zero_sub]
  have hδA : δ A = -δ T - δ u := by
    have hA_eq : A = R - u := rfl
    rw [hA_eq, map_sub, hδR]
  have hv_eq : (v : X →L[ℂ] X) = (precomp ℂ W_op f).smulRight (W_op x) := by
    change W_op * f.smulRight x * W_op = _
    rw [comp_smulRight, smulRight_comp]
  have hδZW : δ (Z * W) = δ Z * W + Z * W * δ T * W := by
    have h := derivable_mul_inv hδ hRW hWR
    rw [hδR, mul_neg, neg_mul, sub_neg_eq_add] at h
    exact h
  have hδZv : δ (Z * v) = δ Z * v + Z * δ v :=
    derivable_mul_smulRight_of_injective hZ hδ v hv_eq
  have hδZB : δ (Z * Binv) = δ Z * (W + c • v) + Z * (W * δ T * W + c • δ v) := by
    have hB_eq : Z * Binv = Z * W + c • (Z * v) := by
      change Z * (W + c • v) = _
      rw [mul_add, Algebra.mul_smul_comm]
    rw [hB_eq, map_add, map_smul, hδZW, hδZv]
    simp only [mul_add, smul_add, Algebra.mul_smul_comm, mul_assoc]
    abel
  have hder_val := congrArg Subtype.val (isDerivableAt_iff.mp hδ (Z * Binv) A hfac)
  have hδBA : (δ (Z * Binv) * A : X →L[ℂ] X) =
      (δ Z : X →L[ℂ] X) + (Z : X →L[ℂ] X) * (W_op * DT * W_op + c • Dv) * (A : X →L[ℂ] X) := by
    have hB_val : (δ (Z * Binv) : X →L[ℂ] X) =
        (δ Z : X →L[ℂ] X) * (Binv : X →L[ℂ] X) + (Z : X →L[ℂ] X) * (W_op * DT * W_op + c • Dv) :=
      congrArg Subtype.val hδZB
    have hBA_val : (Binv : X →L[ℂ] X) * (A : X →L[ℂ] X) = 1 := congrArg Subtype.val hBA_alg
    rw [hB_val, add_mul, mul_assoc (δ Z : X →L[ℂ] X) (Binv : X →L[ℂ] X), hBA_val, mul_one]
  have hBδA : ((Z * Binv) * δ A : X →L[ℂ] X) =
      (Z : X →L[ℂ] X) * ((W_op + c • (v : X →L[ℂ] X)) * (-DT - Du)) := by
    have hA_val : (δ A : X →L[ℂ] X) = -DT - Du := congrArg Subtype.val hδA
    change ((Z : X →L[ℂ] X) * (Binv : X →L[ℂ] X)) * (δ A : X →L[ℂ] X) = _
    rw [hA_val, mul_assoc]
    rfl
  have htot : (Z : X →L[ℂ] X) * ((W_op * DT * W_op + c • Dv) * (R_op - (u : X →L[ℂ] X)) +
      (W_op + c • (v : X →L[ℂ] X)) * (-DT - Du)) = 0 := by
    have h1 : (δ Z : X →L[ℂ] X) +
        (Z : X →L[ℂ] X) * ((W_op * DT * W_op + c • Dv) * (R_op - (u : X →L[ℂ] X)) +
          (W_op + c • (v : X →L[ℂ] X)) * (-DT - Du)) =
        (δ Z : X →L[ℂ] X) := by
      calc (δ Z : X →L[ℂ] X) +
            (Z : X →L[ℂ] X) * ((W_op * DT * W_op + c • Dv) * (R_op - (u : X →L[ℂ] X)) +
              (W_op + c • (v : X →L[ℂ] X)) * (-DT - Du))
          = ((δ Z : X →L[ℂ] X) +
              (Z : X →L[ℂ] X) * (W_op * DT * W_op + c • Dv) * (A : X →L[ℂ] X)) +
              (Z : X →L[ℂ] X) * ((W_op + c • (v : X →L[ℂ] X)) * (-DT - Du)) := by
            change (δ Z : X →L[ℂ] X) +
                (Z : X →L[ℂ] X) * ((W_op * DT * W_op + c • Dv) * (A : X →L[ℂ] X) +
                  (W_op + c • (v : X →L[ℂ] X)) * (-DT - Du)) = _
            rw [mul_add]; simp only [mul_assoc]; abel
        _ = (δ (Z * Binv) * A + (Z * Binv) * δ A : X →L[ℂ] X) := by rw [hδBA, hBδA]
        _ = (δ Z : X →L[ℂ] X) := hder_val
    exact add_left_cancel (a := (δ Z : X →L[ℂ] X)) (by rw [h1, add_zero])
  exact eq_zero_of_mul_eq_zero_of_injective hZ htot

/-- Cancelling `Z` on the left in `Z = (Z * Binv) * A` and multiplying by `R` on the left yields
the injective counterpart in `X →L[ℂ] X`. -/
private lemma injective_resolvent_cancel [CompleteSpace X]
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[ℂ] BanachNest.nestAlgebra 𝒩}
    {Z : BanachNest.nestAlgebra 𝒩} (hZ : Function.Injective (Z : X →L[ℂ] X))
    (hδ : IsDerivableAt δ Z) (T : BanachNest.nestAlgebra 𝒩)
    {x : X} {f : StrongDual ℂ X} (hxf : f.smulRight x ∈ BanachNest.nestAlgebra 𝒩)
    {μ : ℂ} (hμ : ‖(T : X →L[ℂ] X)‖ + ‖x‖ * ‖f‖ < ‖μ‖) :
    let R_op : X →L[ℂ] X := μ • (1 : X →L[ℂ] X) - (T : X →L[ℂ] X)
    let W_op : X →L[ℂ] X := R_op⁻¹ʳ
    let u : BanachNest.nestAlgebra 𝒩 := ⟨f.smulRight x, hxf⟩
    let W : BanachNest.nestAlgebra 𝒩 :=
      ⟨W_op, BanachNest.inv_smul_one_sub_mem_nestAlgebra T.2 (resolvent_norm_lt hμ)⟩
    let c : ℂ := (1 - f (W_op x))⁻¹
    (-(δ T : X →L[ℂ] X) * W_op * (u : X →L[ℂ] X) - (δ u : X →L[ℂ] X) +
      c • R_op * (δ (W * u * W) : X →L[ℂ] X) * R_op -
      c • R_op * (δ (W * u * W) : X →L[ℂ] X) * (u : X →L[ℂ] X) -
      c • R_op * ((W * u * W : BanachNest.nestAlgebra 𝒩) : X →L[ℂ] X) * (δ T : X →L[ℂ] X) -
      c • R_op * ((W * u * W : BanachNest.nestAlgebra 𝒩) : X →L[ℂ] X) * (δ u : X →L[ℂ] X)) = 0 := by
  intro R_op W_op u W c
  let v : BanachNest.nestAlgebra 𝒩 := W * u * W
  let DT : X →L[ℂ] X := (δ T : X →L[ℂ] X)
  let Du : X →L[ℂ] X := (δ u : X →L[ℂ] X)
  let Dv : X →L[ℂ] X := (δ v : X →L[ℂ] X)
  change (-DT * W_op * (u : X →L[ℂ] X) - Du + c • R_op * Dv * R_op -
    c • R_op * Dv * (u : X →L[ℂ] X) - c • R_op * (v : X →L[ℂ] X) * DT -
    c • R_op * (v : X →L[ℂ] X) * Du) = 0
  obtain ⟨hRW_op, hWR_op, -⟩ := resolvent_pair_spec T hxf hμ
  change R_op * W_op = 1 at hRW_op
  change W_op * R_op = 1 at hWR_op
  have hraw := injective_resolvent_cancel_raw hZ hδ T hxf hμ
  dsimp only at hraw
  have hcancel := congrArg (fun M ↦ R_op * M) hraw
  rw [mul_zero] at hcancel
  calc -DT * W_op * (u : X →L[ℂ] X) - Du + c • R_op * Dv * R_op -
        c • R_op * Dv * (u : X →L[ℂ] X) - c • R_op * (v : X →L[ℂ] X) * DT -
        c • R_op * (v : X →L[ℂ] X) * Du
      = (R_op * W_op * DT * W_op * R_op - R_op * W_op * DT) +
          (-R_op * W_op * DT * W_op * (u : X →L[ℂ] X) - R_op * W_op * Du +
            c • R_op * Dv * R_op - c • R_op * Dv * (u : X →L[ℂ] X) -
            c • R_op * (v : X →L[ℂ] X) * DT - c • R_op * (v : X →L[ℂ] X) * Du) := by
        simp only [hRW_op, one_mul, neg_mul]
        rw [mul_assoc DT W_op R_op, hWR_op, mul_one, sub_self, zero_add]
    _ = R_op * ((W_op * DT * W_op + c • Dv) * (R_op - (u : X →L[ℂ] X)) +
          (W_op + c • (v : X →L[ℂ] X)) * (-DT - Du)) := by
        simp only [mul_add, add_mul, mul_sub, mul_neg, neg_mul, smul_mul_assoc,
          mul_smul_comm, mul_assoc]
        module
    _ = 0 := hcancel

lemma eq_zero_of_two_resolvent_linear {E : Type*} [AddCommGroup E] [Module ℂ E]
    [Nontrivial E] (S : E →ₗ[ℂ] E) (D : E → E) (r : ℝ)
    (hr : 0 ≤ r)
    (hscalar : ∀ c : ℂ, (∀ y : E, S y = c • y) → ∀ y : E, D y = 0)
    (hres : ∀ μ : ℂ, r < ‖μ‖ → ∃ β : ℂ, ∀ y : E, D y = β • (μ • y - S y)) :
    ∀ y : E, D y = 0 := by
  by_cases hs : ∃ c : ℂ, ∀ y : E, S y = c • y
  · obtain ⟨c, hc⟩ := hs
    exact hscalar c hc
  · push Not at hs
    let μ₁ : ℂ := ((r + 1 : ℝ) : ℂ)
    let μ₂ : ℂ := ((r + 2 : ℝ) : ℂ)
    have hμ₁ : r < ‖μ₁‖ := by
      dsimp only [μ₁]
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    have hμ₂ : r < ‖μ₂‖ := by
      dsimp only [μ₂]
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    have hμ_ne : μ₁ ≠ μ₂ := by
      intro h
      have h' := Complex.ofReal_inj.mp h
      linarith
    obtain ⟨β₁, hβ₁⟩ := hres μ₁ hμ₁
    obtain ⟨β₂, hβ₂⟩ := hres μ₂ hμ₂
    have hβ_eq : β₁ = β₂ := by
      by_contra h12
      have hsub : β₁ - β₂ ≠ 0 := sub_ne_zero.mpr h12
      obtain ⟨y₀, hy₀⟩ := hs ((β₁ * μ₁ - β₂ * μ₂) / (β₁ - β₂))
      apply hy₀
      have heq : β₁ • (μ₁ • y₀ - S y₀) = β₂ • (μ₂ • y₀ - S y₀) := (hβ₁ y₀).symm.trans (hβ₂ y₀)
      have hlin : (β₁ - β₂) • S y₀ = (β₁ * μ₁ - β₂ * μ₂) • y₀ := by
        have h1 : β₁ • (μ₁ • y₀ - S y₀) - β₂ • (μ₂ • y₀ - S y₀) = 0 := sub_eq_zero.mpr heq
        calc (β₁ - β₂) • S y₀
            = (β₁ * μ₁ - β₂ * μ₂) • y₀ -
                (β₁ • (μ₁ • y₀ - S y₀) - β₂ • (μ₂ • y₀ - S y₀)) := by
              simp only [sub_smul, smul_sub, smul_smul]; abel
          _ = (β₁ * μ₁ - β₂ * μ₂) • y₀ := by rw [h1, sub_zero]
      calc S y₀ = (β₁ - β₂)⁻¹ • ((β₁ - β₂) • S y₀) := (inv_smul_smul₀ hsub (S y₀)).symm
        _ = (β₁ - β₂)⁻¹ • ((β₁ * μ₁ - β₂ * μ₂) • y₀) := by rw [hlin]
        _ = ((β₁ * μ₁ - β₂ * μ₂) / (β₁ - β₂)) • y₀ := by
            rw [smul_smul, div_eq_inv_mul]
    obtain ⟨y₀, hy₀⟩ := exists_ne (0 : E)
    have hmul0 : (β₁ * (μ₁ - μ₂)) • y₀ = 0 := by
      have heq : β₁ • (μ₁ • y₀ - S y₀) = β₁ • (μ₂ • y₀ - S y₀) := by
        calc β₁ • (μ₁ • y₀ - S y₀) = D y₀ := (hβ₁ y₀).symm
          _ = β₂ • (μ₂ • y₀ - S y₀) := hβ₂ y₀
          _ = β₁ • (μ₂ • y₀ - S y₀) := by rw [hβ_eq]
      calc (β₁ * (μ₁ - μ₂)) • y₀
          = β₁ • (μ₁ • y₀ - S y₀) - β₁ • (μ₂ • y₀ - S y₀) := by
            simp only [mul_sub, sub_smul, smul_sub, smul_smul]; abel
        _ = 0 := sub_eq_zero.mpr heq
    have hβ10 : β₁ = 0 :=
      ((mul_eq_zero.mp ((smul_eq_zero.mp hmul0).resolve_right hy₀)).resolve_right
        (sub_ne_zero.mpr hμ_ne))
    intro y
    rw [hβ₁ y, hβ10, zero_smul]

end SharedHelpers

/-! ### Section 3, Case 1: `X₋ ≠ X` (`predSubspace 𝒩 ⊤ ≠ ⊤`) -/

section Case1

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
variable {𝒩 : Set (ClosedSubmodule ℂ X)}

private lemma case_1_of_inner_commutator
    (hdim : 2 ≤ Module.rank ℂ X)
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[ℂ] BanachNest.nestAlgebra 𝒩}
    (hδ1 : δ 1 = 0) (B_map : X →ₗ[ℂ] X)
    (hcomm : ∀ (T : BanachNest.nestAlgebra 𝒩) {μ : ℂ},
      ‖(T : X →L[ℂ] X)‖ < ‖μ‖ →
      let R_op : X →L[ℂ] X := μ • (1 : X →L[ℂ] X) - (T : X →L[ℂ] X)
      let W_op : X →L[ℂ] X := R_op⁻¹ʳ
      ∀ x : X, (δ T : X →L[ℂ] X) (W_op x) - R_op (B_map (W_op x)) + B_map x ∈
        Submodule.span ℂ {x}) :
    IsDerivation δ := by
  have : Nontrivial X := nontrivial_of_two_le_rank hdim
  have hformula : ∀ (T : BanachNest.nestAlgebra 𝒩) (y : X),
      (δ T : X →L[ℂ] X) y + (T : X →L[ℂ] X) (B_map y) - B_map ((T : X →L[ℂ] X) y) = 0 := by
    intro T
    let S : X →ₗ[ℂ] X := ((T : X →L[ℂ] X) : X →ₗ[ℂ] X)
    let D : X → X := fun y ↦ (δ T : X →L[ℂ] X) y + S (B_map y) - B_map (S y)
    refine eq_zero_of_two_resolvent_linear S D ‖(T : X →L[ℂ] X)‖ (norm_nonneg _)
      (fun c hc y ↦ ?_) (fun μ hTμ ↦ ?_)
    · have hTc : T = c • (1 : BanachNest.nestAlgebra 𝒩) := by
        ext1; ext z
        exact hc z
      have hδT : (δ T : X →L[ℂ] X) = 0 := by
        rw [hTc, map_smul, hδ1, smul_zero]; rfl
      have hSy : S y = c • y := hc y
      have hSBy : S (B_map y) = c • B_map y := hc (B_map y)
      dsimp only [D]
      rw [hδT, zero_apply, zero_add, hSy, hSBy, map_smul, sub_self]
    · let R_op : X →L[ℂ] X := μ • (1 : X →L[ℂ] X) - (T : X →L[ℂ] X)
      let W_op : X →L[ℂ] X := R_op⁻¹ʳ
      have hunit : IsUnit R_op := BanachNest.isUnit_smul_one_sub_of_norm_lt hTμ
      have hRW : R_op * W_op = 1 := Ring.mul_inverse_cancel R_op hunit
      have hWR : W_op * R_op = 1 := Ring.inverse_mul_cancel R_op hunit
      let L : X →ₗ[ℂ] X :=
        { toFun := fun x ↦ (δ T : X →L[ℂ] X) (W_op x) - R_op (B_map (W_op x)) + B_map x
          map_add' := fun a b ↦ by
            simp only [map_add]
            abel
          map_smul' := fun k a ↦ by
            simp only [map_smul, RingHom.id_apply, smul_sub, smul_add] }
      obtain ⟨β, hβ⟩ := eq_smul_id_of_forall_mem_span (⊤ : Submodule ℂ X) L
        (fun x _ ↦ hcomm T hTμ x)
      refine ⟨β, fun y ↦ ?_⟩
      have hLy := hβ (R_op y) trivial
      have hWRy : W_op (R_op y) = y := by
        simpa [mul_apply_eq_comp] using DFunLike.congr_fun hWR y
      have hL_val : L (R_op y) = (δ T : X →L[ℂ] X) y + (T : X →L[ℂ] X) (B_map y) -
          B_map ((T : X →L[ℂ] X) y) := by
        dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hWRy]
        have hRBy : R_op (B_map y) = μ • B_map y - (T : X →L[ℂ] X) (B_map y) := by
          simp [R_op, sub_apply, smul_apply]
        have hBRy : B_map (R_op y) = μ • B_map y - B_map ((T : X →L[ℂ] X) y) := by
          have h1 : R_op y = μ • y - (T : X →L[ℂ] X) y := by
            simp [R_op, sub_apply, smul_apply]
          rw [h1, map_sub, map_smul]
        rw [hRBy, hBRy]
        abel
      change (δ T : X →L[ℂ] X) y + (T : X →L[ℂ] X) (B_map y) - B_map ((T : X →L[ℂ] X) y) =
        β • (μ • y - (T : X →L[ℂ] X) y)
      rw [← hL_val, hLy]
      rfl
  rw [isDerivation_iff]
  intro T₁ T₂
  ext1; ext y
  have h12 := hformula (T₁ * T₂) y
  have h1 := hformula T₁ ((T₂ : X →L[ℂ] X) y)
  have h2 := hformula T₂ y
  have hT12 : (δ (T₁ * T₂) : X →L[ℂ] X) y =
      B_map ((T₁ : X →L[ℂ] X) ((T₂ : X →L[ℂ] X) y)) -
        (T₁ : X →L[ℂ] X) ((T₂ : X →L[ℂ] X) (B_map y)) := by
    have heq := eq_add_of_sub_eq h12
    rw [zero_add] at heq
    have hmul : ∀ z, ((T₁ * T₂ : BanachNest.nestAlgebra 𝒩) : X →L[ℂ] X) z =
        (T₁ : X →L[ℂ] X) ((T₂ : X →L[ℂ] X) z) := fun _ ↦ rfl
    rw [hmul, hmul] at heq
    exact eq_sub_of_add_eq heq
  have hT1 : (δ T₁ : X →L[ℂ] X) ((T₂ : X →L[ℂ] X) y) =
      B_map ((T₁ : X →L[ℂ] X) ((T₂ : X →L[ℂ] X) y)) -
        (T₁ : X →L[ℂ] X) (B_map ((T₂ : X →L[ℂ] X) y)) :=
    eq_sub_of_add_eq ((eq_add_of_sub_eq h1).trans (zero_add _))
  have hT2 : (δ T₂ : X →L[ℂ] X) y =
      B_map ((T₂ : X →L[ℂ] X) y) - (T₂ : X →L[ℂ] X) (B_map y) :=
    eq_sub_of_add_eq ((eq_add_of_sub_eq h2).trans (zero_add _))
  change (δ (T₁ * T₂) : X →L[ℂ] X) y =
    (δ T₁ : X →L[ℂ] X) ((T₂ : X →L[ℂ] X) y) + (T₁ : X →L[ℂ] X) ((δ T₂ : X →L[ℂ] X) y)
  rw [hT12, hT1, hT2, map_sub]
  abel

/-- **Section 3, Claim 1.1** (`main.tex:815-892`): when `X₋ ≠ X` (`predSubspace 𝒩 ⊤ ≠ ⊤`), every
linear map `δ : Alg 𝒩 →ₗ[ℂ] Alg 𝒩` derivable at a dense-range operator `Z ∈ Alg 𝒩` is a
derivation. -/
theorem case_1_denseRange (h𝒩 : BanachNest.IsNest 𝒩) (hdim : 2 ≤ Module.rank ℂ X)
    (hpred : BanachNest.predSubspace 𝒩 ⊤ ≠ ⊤)
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[ℂ] BanachNest.nestAlgebra 𝒩}
    {Z : BanachNest.nestAlgebra 𝒩} (hZ : DenseRange (Z : X →L[ℂ] X))
    (hδ : IsDerivableAt δ Z) :
    IsDerivation δ := by
  have hδ1 : δ 1 = 0 := lemma_2_5 (Or.inr hZ) hδ
  have h26 := idemNil_of_derivableAt (Or.inr hZ) hδ
  obtain ⟨-, hlem⟩ := lemma_2_2 h𝒩 hdim h26.1 h26.2 hpred
  obtain ⟨B_map, C_map, hBC⟩ := hlem
  have hlt : BanachNest.predSubspace 𝒩 ⊤ < ⊤ := lt_of_le_of_ne le_top hpred
  obtain ⟨f₀, hf₀, hf₀0⟩ := BanachNest.exists_ne_zero_mem_dualAnnihilator_of_lt_top hlt
  refine case_1_of_inner_commutator hdim hδ1 B_map fun T μ hTμ x ↦ ?_
  by_cases hx0 : x = 0
  · subst hx0
    simp only [map_zero, sub_self, add_zero]
    exact zero_mem _
  · obtain ⟨ht0, hμ⟩ := small_nonzero_left hTμ x f₀
    let t : ℂ := ((‖μ‖ - ‖(T : X →L[ℂ] X)‖) / (2 * (‖x‖ * ‖f₀‖ + 1)) : ℝ)
    let tx : X := t • x
    change t ≠ 0 at ht0
    change ‖(T : X →L[ℂ] X)‖ + ‖tx‖ * ‖f₀‖ < ‖μ‖ at hμ
    have hxf : f₀.smulRight tx ∈ BanachNest.nestAlgebra 𝒩 :=
      (lemma_2_1 h𝒩 tx f₀).mpr ⟨⊤, h𝒩.top_mem, trivial, hf₀⟩
    let R_op : X →L[ℂ] X := μ • (1 : X →L[ℂ] X) - (T : X →L[ℂ] X)
    let W_op : X →L[ℂ] X := R_op⁻¹ʳ
    let W : BanachNest.nestAlgebra 𝒩 :=
      ⟨W_op, BanachNest.inv_smul_one_sub_mem_nestAlgebra T.2 hTμ⟩
    let g : StrongDual ℂ X := precomp ℂ W_op f₀
    have hg : g ∈ BanachNest.dualAnnihilator (BanachNest.predSubspace 𝒩 ⊤) :=
      BanachNest.precomp_mem_dualAnnihilator_of_mem_nestAlgebra W.2
        (h𝒩.predSubspace_mem ⊤) hf₀
    have hunit : IsUnit R_op := BanachNest.isUnit_smul_one_sub_of_norm_lt hTμ
    have hRW_op : R_op * W_op = 1 := Ring.mul_inverse_cancel R_op hunit
    have hWR_op : W_op * R_op = 1 := Ring.inverse_mul_cancel R_op hunit
    have hg0 : g ≠ 0 := fun hg_zero ↦ hf₀0 <| ContinuousLinearMap.ext fun z ↦ by
      have hRz : g (R_op z) = 0 := by rw [hg_zero, zero_apply]
      have hWRz : W_op (R_op z) = z := by
        simpa [mul_apply_eq_comp] using DFunLike.congr_fun hWR_op z
      simpa [g, hWRz] using hRz
    have hc_ne : (1 - f₀ (W_op tx))⁻¹ ≠ 0 :=
      (smul_one_sub_smulRight_inv_spec T.2 hxf hμ).2.1 |> inv_ne_zero
    let α : ℂ := f₀ (W_op tx)
    let c : ℂ := (1 - α)⁻¹
    have hcα : 1 + c * α = c := by
      have h1 : 1 - α ≠ 0 := (smul_one_sub_smulRight_inv_spec T.2 hxf hμ).2.1
      dsimp only [c]; field_simp [h1]; ring
    have hcan := denseRange_resolvent_cancel hZ hδ T hxf hμ
    dsimp only at hcan
    let DT : X →L[ℂ] X := (δ T : X →L[ℂ] X)
    let u : BanachNest.nestAlgebra 𝒩 := ⟨f₀.smulRight tx, hxf⟩
    let v : BanachNest.nestAlgebra 𝒩 := W * u * W
    have hv_eq : (v : X →L[ℂ] X) = g.smulRight (W_op tx) := by
      change W_op * f₀.smulRight tx * W_op = _
      rw [comp_smulRight, smulRight_comp]
    have hDu := (hBC tx f₀ hf₀).1
    have hDv_raw := (hBC (W_op tx) g hg).1
    have hDv : (δ v : X →L[ℂ] X) =
        g.smulRight (B_map (W_op tx)) + (C_map ⟨g, hg⟩).smulRight (W_op tx) := by
      have hv_sub : v = ⟨g.smulRight (W_op tx),
          (lemma_2_1 h𝒩 (W_op tx) g).mpr ⟨⊤, h𝒩.top_mem, trivial, hg⟩⟩ := Subtype.ext hv_eq
      rw [hv_sub]; exact hDv_raw
    have hcl3 := (hBC (W_op tx) f₀ hf₀).2
    have hRWtx : R_op (W_op tx) = tx := by
      simpa [mul_apply_eq_comp] using DFunLike.congr_fun hRW_op tx
    have hmain :
        g.smulRight (c • (-DT (W_op tx) - B_map tx + R_op (B_map (W_op tx)))) +
        (c • C_map ⟨g, hg⟩ - precomp ℂ W_op (C_map ⟨f₀, hf₀⟩) -
          precomp ℂ (DT * W_op) g - (c * α) • C_map ⟨g, hg⟩).smulRight tx = 0 := by
      rw [← hcan]
      ext z
      have hu_eq : (u : X →L[ℂ] X) = f₀.smulRight tx := rfl
      have h1 : (δ u : X →L[ℂ] X) =
          f₀.smulRight (B_map tx) + (C_map ⟨f₀, hf₀⟩).smulRight tx := hDu
      change (g.smulRight (c • (-DT (W_op tx) - B_map tx + R_op (B_map (W_op tx)))) +
          (c • C_map ⟨g, hg⟩ - precomp ℂ W_op (C_map ⟨f₀, hf₀⟩) -
            precomp ℂ (DT * W_op) g - (c * α) • C_map ⟨g, hg⟩).smulRight tx) z =
        (-(c • DT * (v : X →L[ℂ] X)) - (δ u : X →L[ℂ] X) * W_op -
          c • (δ u : X →L[ℂ] X) * (v : X →L[ℂ] X) + c • R_op * (δ v : X →L[ℂ] X) -
          (u : X →L[ℂ] X) * W_op * DT * W_op - c • (u : X →L[ℂ] X) * (δ v : X →L[ℂ] X)) z
      rw [hv_eq, hu_eq, h1, hDv]
      simp only [sub_apply, add_apply, neg_apply, smul_apply, mul_apply_eq_comp, comp_apply,
        smulRight_apply, precomp_apply, smul_eq_mul]
      change g z • (c • (-DT (W_op tx) - B_map tx + R_op (B_map (W_op tx)))) +
          (c * C_map ⟨g, hg⟩ z - C_map ⟨f₀, hf₀⟩ (W_op z) - g (DT (W_op z)) -
            c * α * C_map ⟨g, hg⟩ z) • tx =
        -(c • DT (g z • W_op tx)) -
          (f₀ (W_op z) • B_map tx + C_map ⟨f₀, hf₀⟩ (W_op z) • tx) -
          c • (f₀ (g z • W_op tx) • B_map tx + C_map ⟨f₀, hf₀⟩ (g z • W_op tx) • tx) +
          c • R_op (g z • B_map (W_op tx) + C_map ⟨g, hg⟩ z • W_op tx) -
          f₀ (W_op (DT (W_op z))) • tx -
          c • f₀ (g z • B_map (W_op tx) + C_map ⟨g, hg⟩ z • W_op tx) • tx
      conv_rhs =>
        simp only [map_add, map_smul, smul_add, smul_sub, smul_neg, smul_smul, hRWtx]
      have hα_def : f₀ (W_op tx) = α := rfl
      have hg_eq : g (DT (W_op z)) = f₀ (W_op (DT (W_op z))) := rfl
      have hC3 : c * (g z * C_map ⟨f₀, hf₀⟩ (W_op tx)) +
          c * (g z * f₀ (B_map (W_op tx))) = 0 := by
        calc c * (g z * C_map ⟨f₀, hf₀⟩ (W_op tx)) + c * (g z * f₀ (B_map (W_op tx)))
            = c * g z * (f₀ (B_map (W_op tx)) + C_map ⟨f₀, hf₀⟩ (W_op tx)) := by ring
          _ = 0 := by rw [hcl3, mul_zero]
      rw [hα_def, hg_eq]
      have hB_vec : (-(c * g z)) • B_map tx =
          -(f₀ (W_op z) • B_map tx) - (c * (g z * α)) • B_map tx := by
        have h : -(c * g z) = -g z - c * (g z * α) := by linear_combination g z * hcα
        change (-(c * g z)) • B_map tx = -(g z • B_map tx) - (c * (g z * α)) • B_map tx
        rw [h, sub_smul, neg_smul]
      calc g z • (c • (-DT (W_op tx) - B_map tx + R_op (B_map (W_op tx)))) +
            (c * C_map ⟨g, hg⟩ z - C_map ⟨f₀, hf₀⟩ (W_op z) - f₀ (W_op (DT (W_op z))) -
              c * α * C_map ⟨g, hg⟩ z) • tx
          = (-(c * g z)) • DT (W_op tx) + (-(c * g z)) • B_map tx +
              (c * g z) • R_op (B_map (W_op tx)) +
              ((c * C_map ⟨g, hg⟩ z - c * (C_map ⟨g, hg⟩ z * α)) -
                C_map ⟨f₀, hf₀⟩ (W_op z) - f₀ (W_op (DT (W_op z))) -
                (c * (g z * C_map ⟨f₀, hf₀⟩ (W_op tx)) +
                  c * (g z * f₀ (B_map (W_op tx))))) • tx := by
            rw [hC3, sub_zero]
            module
        _ = _ := by
            rw [hB_vec]
            module
    obtain ⟨u_eval, hu_eval⟩ := ContinuousLinearMap.exists_ne_zero hg0
    let y : X := (g u_eval)⁻¹ • u_eval
    have hgy : g y = 1 := by simp [y, map_smul, smul_eq_mul, inv_mul_cancel₀ hu_eval]
    have hev := DFunLike.congr_fun hmain y
    simp only [add_apply, smulRight_apply, hgy, one_smul, zero_apply] at hev
    have htx_span : c • (-DT (W_op tx) - B_map tx + R_op (B_map (W_op tx))) ∈
        Submodule.span ℂ {x} := by
      rw [eq_neg_of_add_eq_zero_left hev]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_singleton x))))
    have htx_span' : -DT (W_op tx) - B_map tx + R_op (B_map (W_op tx)) ∈
        Submodule.span ℂ {x} := by
      rw [← inv_smul_smul₀ hc_ne (-DT (W_op tx) - B_map tx + R_op (B_map (W_op tx)))]
      exact Submodule.smul_mem _ _ htx_span
    have hlin : -DT (W_op tx) - B_map tx + R_op (B_map (W_op tx)) =
        (-t) • (DT (W_op x) - R_op (B_map (W_op x)) + B_map x) := by
      dsimp only [tx]
      simp only [map_smul, smul_sub, smul_add, neg_smul]
      module
    rw [hlin] at htx_span'
    have hnt_ne : -t ≠ 0 := neg_ne_zero.mpr ht0
    rw [← inv_smul_smul₀ hnt_ne (DT (W_op x) - R_op (B_map (W_op x)) + B_map x)]
    exact Submodule.smul_mem _ _ htx_span'

/-- **Section 3, Claim 1.2** (`main.tex:894-971`): when `X₋ ≠ X` (`predSubspace 𝒩 ⊤ ≠ ⊤`), every
linear map `δ : Alg 𝒩 →ₗ[ℂ] Alg 𝒩` derivable at an injective operator `Z ∈ Alg 𝒩` is a
derivation. -/
theorem case_1_injective (h𝒩 : BanachNest.IsNest 𝒩) (hdim : 2 ≤ Module.rank ℂ X)
    (hpred : BanachNest.predSubspace 𝒩 ⊤ ≠ ⊤)
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[ℂ] BanachNest.nestAlgebra 𝒩}
    {Z : BanachNest.nestAlgebra 𝒩} (hZ : Function.Injective (Z : X →L[ℂ] X))
    (hδ : IsDerivableAt δ Z) :
    IsDerivation δ := by
  have hδ1 : δ 1 = 0 := lemma_2_5 (Or.inl hZ) hδ
  have h26 := idemNil_of_derivableAt (Or.inl hZ) hδ
  obtain ⟨-, hlem⟩ := lemma_2_2 h𝒩 hdim h26.1 h26.2 hpred
  obtain ⟨B_map, C_map, hBC⟩ := hlem
  have hlt : BanachNest.predSubspace 𝒩 ⊤ < ⊤ := lt_of_le_of_ne le_top hpred
  obtain ⟨f₀, hf₀, hf₀0⟩ := BanachNest.exists_ne_zero_mem_dualAnnihilator_of_lt_top hlt
  refine case_1_of_inner_commutator hdim hδ1 B_map fun T μ hTμ x ↦ ?_
  by_cases hx0 : x = 0
  · subst hx0
    simp only [map_zero, sub_self, add_zero]
    exact zero_mem _
  · obtain ⟨ht0, hμ⟩ := small_nonzero_left hTμ x f₀
    let t : ℂ := ((‖μ‖ - ‖(T : X →L[ℂ] X)‖) / (2 * (‖x‖ * ‖f₀‖ + 1)) : ℝ)
    let tx : X := t • x
    change t ≠ 0 at ht0
    change ‖(T : X →L[ℂ] X)‖ + ‖tx‖ * ‖f₀‖ < ‖μ‖ at hμ
    have hxf : f₀.smulRight tx ∈ BanachNest.nestAlgebra 𝒩 :=
      (lemma_2_1 h𝒩 tx f₀).mpr ⟨⊤, h𝒩.top_mem, trivial, hf₀⟩
    let R_op : X →L[ℂ] X := μ • (1 : X →L[ℂ] X) - (T : X →L[ℂ] X)
    let W_op : X →L[ℂ] X := R_op⁻¹ʳ
    let W : BanachNest.nestAlgebra 𝒩 :=
      ⟨W_op, BanachNest.inv_smul_one_sub_mem_nestAlgebra T.2 hTμ⟩
    let g : StrongDual ℂ X := precomp ℂ W_op f₀
    have hg : g ∈ BanachNest.dualAnnihilator (BanachNest.predSubspace 𝒩 ⊤) :=
      BanachNest.precomp_mem_dualAnnihilator_of_mem_nestAlgebra W.2
        (h𝒩.predSubspace_mem ⊤) hf₀
    have hunit : IsUnit R_op := BanachNest.isUnit_smul_one_sub_of_norm_lt hTμ
    have hRW_op : R_op * W_op = 1 := Ring.mul_inverse_cancel R_op hunit
    have hWR_op : W_op * R_op = 1 := Ring.inverse_mul_cancel R_op hunit
    let α : ℂ := f₀ (W_op tx)
    let c : ℂ := (1 - α)⁻¹
    have hcα' : c - c * α = 1 := by
      have h1 : 1 - α ≠ 0 := (smul_one_sub_smulRight_inv_spec T.2 hxf hμ).2.1
      dsimp only [c]; field_simp [h1]
    have hcan := injective_resolvent_cancel hZ hδ T hxf hμ
    dsimp only at hcan
    let DT : X →L[ℂ] X := (δ T : X →L[ℂ] X)
    let u : BanachNest.nestAlgebra 𝒩 := ⟨f₀.smulRight tx, hxf⟩
    let v : BanachNest.nestAlgebra 𝒩 := W * u * W
    have hv_eq : (v : X →L[ℂ] X) = g.smulRight (W_op tx) := by
      change W_op * f₀.smulRight tx * W_op = _
      rw [comp_smulRight, smulRight_comp]
    have hDu := (hBC tx f₀ hf₀).1
    have hDv_raw := (hBC (W_op tx) g hg).1
    have hDv : (δ v : X →L[ℂ] X) =
        g.smulRight (B_map (W_op tx)) + (C_map ⟨g, hg⟩).smulRight (W_op tx) := by
      have hv_sub : v = ⟨g.smulRight (W_op tx),
          (lemma_2_1 h𝒩 (W_op tx) g).mpr ⟨⊤, h𝒩.top_mem, trivial, hg⟩⟩ := Subtype.ext hv_eq
      rw [hv_sub]; exact hDv_raw
    have hcl3 := (hBC tx g hg).2
    have hRWtx : R_op (W_op tx) = tx := by
      simpa [mul_apply_eq_comp] using DFunLike.congr_fun hRW_op tx
    have hmain :
        f₀.smulRight (-DT (W_op tx) - B_map tx + R_op (B_map (W_op tx))) +
        (c • precomp ℂ R_op (C_map ⟨g, hg⟩) - c • precomp ℂ DT g - C_map ⟨f₀, hf₀⟩ -
          (c * α) • C_map ⟨f₀, hf₀⟩).smulRight tx = 0 := by
      rw [← hcan]
      ext z
      have hu_eq : (u : X →L[ℂ] X) = f₀.smulRight tx := rfl
      have h1 : (δ u : X →L[ℂ] X) =
          f₀.smulRight (B_map tx) + (C_map ⟨f₀, hf₀⟩).smulRight tx := hDu
      change (f₀.smulRight (-DT (W_op tx) - B_map tx + R_op (B_map (W_op tx))) +
          (c • precomp ℂ R_op (C_map ⟨g, hg⟩) - c • precomp ℂ DT g - C_map ⟨f₀, hf₀⟩ -
            (c * α) • C_map ⟨f₀, hf₀⟩).smulRight tx) z =
        (-DT * W_op * (u : X →L[ℂ] X) - (δ u : X →L[ℂ] X) +
          c • R_op * (δ v : X →L[ℂ] X) * R_op - c • R_op * (δ v : X →L[ℂ] X) * (u : X →L[ℂ] X) -
          c • R_op * (v : X →L[ℂ] X) * DT - c • R_op * (v : X →L[ℂ] X) * (δ u : X →L[ℂ] X)) z
      rw [hv_eq, hu_eq, h1, hDv]
      simp only [sub_apply, add_apply, neg_apply, smul_apply, mul_apply_eq_comp, comp_apply,
        smulRight_apply, precomp_apply, smul_eq_mul]
      have hgRz : g (R_op z) = f₀ z := by
        have hWRz : W_op (R_op z) = z := by
          simpa [mul_apply_eq_comp] using DFunLike.congr_fun hWR_op z
        simp [g, hWRz]
      have hg_tx : g tx = α := rfl
      have hC3 : c * (f₀ z * C_map ⟨g, hg⟩ tx) + c * (f₀ z * g (B_map tx)) = 0 := by
        calc c * (f₀ z * C_map ⟨g, hg⟩ tx) + c * (f₀ z * g (B_map tx))
            = c * f₀ z * (g (B_map tx) + C_map ⟨g, hg⟩ tx) := by ring
          _ = 0 := by rw [hcl3, mul_zero]
      change f₀ z • (-DT (W_op tx) - B_map tx + R_op (B_map (W_op tx))) +
          (c * C_map ⟨g, hg⟩ (R_op z) - c * g (DT z) - C_map ⟨f₀, hf₀⟩ z -
            c * α * C_map ⟨f₀, hf₀⟩ z) • tx =
        -DT (W_op (f₀ z • tx)) -
          (f₀ z • B_map tx + C_map ⟨f₀, hf₀⟩ z • tx) +
          c • R_op (g (R_op z) • B_map (W_op tx) + C_map ⟨g, hg⟩ (R_op z) • W_op tx) -
          c • R_op (g (f₀ z • tx) • B_map (W_op tx) + C_map ⟨g, hg⟩ (f₀ z • tx) • W_op tx) -
          c • R_op (g (DT z) • W_op tx) -
          c • R_op (g (f₀ z • B_map tx + C_map ⟨f₀, hf₀⟩ z • tx) • W_op tx)
      conv_rhs =>
        simp only [map_add, map_smul, smul_add, smul_sub, smul_neg, smul_smul, hRWtx, hgRz, hg_tx]
      have hRcoeff : c * f₀ z - c * (f₀ z * α) = f₀ z := by linear_combination f₀ z * hcα'
      calc f₀ z • (-DT (W_op tx) - B_map tx + R_op (B_map (W_op tx))) +
            (c * C_map ⟨g, hg⟩ (R_op z) - c * g (DT z) - C_map ⟨f₀, hf₀⟩ z -
              c * α * C_map ⟨f₀, hf₀⟩ z) • tx
          = (-f₀ z) • DT (W_op tx) + (-f₀ z) • B_map tx +
              (c * f₀ z - c * (f₀ z * α)) • R_op (B_map (W_op tx)) +
              (c * C_map ⟨g, hg⟩ (R_op z) - c * g (DT z) - C_map ⟨f₀, hf₀⟩ z -
                c * (C_map ⟨f₀, hf₀⟩ z * α) -
                (c * (f₀ z * C_map ⟨g, hg⟩ tx) + c * (f₀ z * g (B_map tx)))) • tx := by
            rw [hRcoeff, hC3, sub_zero]
            module
        _ = _ := by
            module
    obtain ⟨u_eval, hu_eval⟩ := ContinuousLinearMap.exists_ne_zero hf₀0
    let y : X := (f₀ u_eval)⁻¹ • u_eval
    have hfy : f₀ y = 1 := by simp [y, map_smul, smul_eq_mul, inv_mul_cancel₀ hu_eval]
    have hev := DFunLike.congr_fun hmain y
    simp only [add_apply, smulRight_apply, hfy, one_smul, zero_apply] at hev
    have htx_span : -DT (W_op tx) - B_map tx + R_op (B_map (W_op tx)) ∈
        Submodule.span ℂ {x} := by
      rw [eq_neg_of_add_eq_zero_left hev]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_singleton x))))
    have hlin : -DT (W_op tx) - B_map tx + R_op (B_map (W_op tx)) =
        (-t) • (DT (W_op x) - R_op (B_map (W_op x)) + B_map x) := by
      dsimp only [tx]
      simp only [map_smul, smul_sub, smul_add, neg_smul]
      module
    rw [hlin] at htx_span
    have hnt_ne : -t ≠ 0 := neg_ne_zero.mpr ht0
    rw [← inv_smul_smul₀ hnt_ne (DT (W_op x) - R_op (B_map (W_op x)) + B_map x)]
    exact Submodule.smul_mem _ _ htx_span

/-- **Section 3, Case 1** (`main.tex:791-971`): when `X₋ ≠ X` (`predSubspace 𝒩 ⊤ ≠ ⊤`), every
linear map `δ : Alg 𝒩 →ₗ[ℂ] Alg 𝒩` derivable at an injective or dense-range operator
`Z ∈ Alg 𝒩` is a derivation. -/
theorem case_1 (h𝒩 : BanachNest.IsNest 𝒩) (hdim : 2 ≤ Module.rank ℂ X)
    (hpred : BanachNest.predSubspace 𝒩 ⊤ ≠ ⊤)
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[ℂ] BanachNest.nestAlgebra 𝒩}
    {Z : BanachNest.nestAlgebra 𝒩}
    (hZ : Function.Injective (Z : X →L[ℂ] X) ∨ DenseRange (Z : X →L[ℂ] X))
    (hδ : IsDerivableAt δ Z) :
    IsDerivation δ :=
  hZ.elim (fun h ↦ case_1_injective h𝒩 hdim hpred h hδ)
    (fun h ↦ case_1_denseRange h𝒩 hdim hpred h hδ)

end Case1

/-! ### Section 3, Case 2: `{0} ≠ {0}₊` (`succSubspace 𝒩 ⊥ ≠ ⊥`) -/

section Case2

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
variable {𝒩 : Set (ClosedSubmodule ℂ X)}

omit [CompleteSpace X] in
private lemma precomp_injective {A B : X →L[ℂ] X}
    (h : (precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) = precomp ℂ B) : A = B := by
  ext x
  by_contra hne
  have hbot : A x - B x ∉ (⊥ : ClosedSubmodule ℂ X) := by
    simpa [ClosedSubmodule.mem_bot, sub_eq_zero] using hne
  obtain ⟨f, -, hf⟩ := BanachNest.exists_mem_dualAnnihilator_apply_eq_one hbot
  have h0 : f (A x) = f (B x) := DFunLike.congr_fun (DFunLike.congr_fun h f) x
  simp [map_sub, h0] at hf

private lemma case_2_of_dual_commutator
    (hdim : 2 ≤ Module.rank ℂ X)
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[ℂ] BanachNest.nestAlgebra 𝒩}
    (hδ1 : δ 1 = 0) (B_dual : StrongDual ℂ X →ₗ[ℂ] StrongDual ℂ X)
    (hcomm : ∀ (T : BanachNest.nestAlgebra 𝒩) {μ : ℂ},
      ‖(T : X →L[ℂ] X)‖ < ‖μ‖ →
      let R_op : X →L[ℂ] X := μ • (1 : X →L[ℂ] X) - (T : X →L[ℂ] X)
      let W_op : X →L[ℂ] X := R_op⁻¹ʳ
      ∀ f : StrongDual ℂ X,
        (precomp ℂ R_op : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)
            (B_dual (precomp ℂ W_op f)) -
          B_dual f -
          (precomp ℂ (δ T : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)
            (precomp ℂ W_op f) ∈
          Submodule.span ℂ {f}) :
    IsDerivation δ := by
  have : Nontrivial (StrongDual ℂ X) := nontrivial_of_two_le_rank (two_le_rank_dual hdim)
  have hformula : ∀ (T : BanachNest.nestAlgebra 𝒩) (h : StrongDual ℂ X),
      (precomp ℂ (δ T : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) h +
        (precomp ℂ (T : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) (B_dual h) -
        B_dual ((precomp ℂ (T : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) h) = 0 := by
    intro T
    let Ts : StrongDual ℂ X →L[ℂ] StrongDual ℂ X := precomp ℂ (T : X →L[ℂ] X)
    let S : StrongDual ℂ X →ₗ[ℂ] StrongDual ℂ X := (Ts : StrongDual ℂ X →ₗ[ℂ] StrongDual ℂ X)
    let D : StrongDual ℂ X → StrongDual ℂ X := fun h ↦
      (precomp ℂ (δ T : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) h +
        S (B_dual h) - B_dual (S h)
    refine eq_zero_of_two_resolvent_linear S D ‖(T : X →L[ℂ] X)‖ (norm_nonneg _)
      (fun c hc h ↦ ?_) (fun μ hTμ ↦ ?_)
    · have hTc_dual : Ts = c • (1 : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) := by
        ext g z; exact DFunLike.congr_fun (hc g) z
      have hTc_op : (T : X →L[ℂ] X) = c • (1 : X →L[ℂ] X) := precomp_injective <| by
        calc (precomp ℂ (T : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)
            = Ts := rfl
          _ = c • (1 : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) := hTc_dual
          _ = precomp ℂ (c • (1 : X →L[ℂ] X)) := by ext g z; simp
      have hTc : T = c • (1 : BanachNest.nestAlgebra 𝒩) := Subtype.ext hTc_op
      have hδT : (δ T : X →L[ℂ] X) = 0 := by rw [hTc, map_smul, hδ1, smul_zero]; rfl
      have hSh : S h = c • h := hc h
      have hSBh : S (B_dual h) = c • B_dual h := hc (B_dual h)
      dsimp only [D]
      rw [hδT]
      simp [hSh, hSBh, map_smul]
    · let R_op : X →L[ℂ] X := μ • (1 : X →L[ℂ] X) - (T : X →L[ℂ] X)
      let W_op : X →L[ℂ] X := R_op⁻¹ʳ
      have hunit : IsUnit R_op := BanachNest.isUnit_smul_one_sub_of_norm_lt hTμ
      have hRW : R_op * W_op = 1 := Ring.mul_inverse_cancel R_op hunit
      let Rs : StrongDual ℂ X →L[ℂ] StrongDual ℂ X := precomp ℂ R_op
      let Ws : StrongDual ℂ X →L[ℂ] StrongDual ℂ X := precomp ℂ W_op
      let L : StrongDual ℂ X →ₗ[ℂ] StrongDual ℂ X :=
        { toFun := fun f ↦ Rs (B_dual (Ws f)) - B_dual f -
            (precomp ℂ (δ T : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) (Ws f)
          map_add' := fun a b ↦ by
            simp only [map_add]
            abel
          map_smul' := fun k a ↦ by
            simp only [map_smul, RingHom.id_apply, smul_sub] }
      obtain ⟨β, hβ⟩ := eq_smul_id_of_forall_mem_span (⊤ : Submodule ℂ (StrongDual ℂ X)) L
        (fun f _ ↦ hcomm T hTμ f)
      refine ⟨-β, fun h ↦ ?_⟩
      have hL_eval := hβ (Rs h) trivial
      have hWs_eval : ∀ g : StrongDual ℂ X, Ws (Rs g) = g := fun g ↦ by
        ext y
        have hRWy : R_op (W_op y) = y := by
          simpa [mul_apply_eq_comp] using DFunLike.congr_fun hRW y
        change g (R_op (W_op y)) = g y
        rw [hRWy]
      have hRs_eq : ∀ g : StrongDual ℂ X, Rs g = μ • g - S g := fun g ↦ by
        ext y
        simp [Rs, S, Ts, R_op, sub_apply, smul_apply]
      have hL_val : L (Rs h) = -D h := by
        dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk, D]
        rw [hWs_eval h, hRs_eq (B_dual h), hRs_eq h, map_sub, map_smul]
        abel
      have hfinal : -D h = β • (μ • h - S h) := by
        rw [← hL_val, hL_eval, hRs_eq h]
      calc D h = -(-D h) := (neg_neg _).symm
        _ = -(β • (μ • h - S h)) := by rw [hfinal]
        _ = (-β) • (μ • h - S h) := by rw [neg_smul]
  rw [isDerivation_iff]
  intro T₁ T₂
  apply Subtype.ext
  apply precomp_injective
  ext f y
  have h12 := hformula (T₁ * T₂) f
  have h1 := hformula T₁ f
  have h2 := hformula T₂ ((precomp ℂ (T₁ : X →L[ℂ] X) :
    StrongDual ℂ X →L[ℂ] StrongDual ℂ X) f)
  have hT12 : (precomp ℂ (δ (T₁ * T₂) : X →L[ℂ] X) :
      StrongDual ℂ X →L[ℂ] StrongDual ℂ X) f =
      B_dual ((precomp ℂ (T₂ : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)
        ((precomp ℂ (T₁ : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) f)) -
      (precomp ℂ (T₂ : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)
        ((precomp ℂ (T₁ : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) (B_dual f)) := by
    have hpre_mul : (precomp ℂ ((T₁ * T₂ : BanachNest.nestAlgebra 𝒩) : X →L[ℂ] X) :
        StrongDual ℂ X →L[ℂ] StrongDual ℂ X) f =
        (precomp ℂ (T₂ : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)
          ((precomp ℂ (T₁ : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) f) := by
      ext z; rfl
    have hpre_mulB : (precomp ℂ ((T₁ * T₂ : BanachNest.nestAlgebra 𝒩) : X →L[ℂ] X) :
        StrongDual ℂ X →L[ℂ] StrongDual ℂ X) (B_dual f) =
        (precomp ℂ (T₂ : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)
          ((precomp ℂ (T₁ : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) (B_dual f)) := by
      ext z; rfl
    rw [hpre_mul, hpre_mulB] at h12
    exact eq_sub_of_add_eq ((eq_add_of_sub_eq h12).trans (zero_add _))
  have hT1 : (precomp ℂ (δ T₁ : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) f =
      B_dual ((precomp ℂ (T₁ : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) f) -
      (precomp ℂ (T₁ : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) (B_dual f) :=
    eq_sub_of_add_eq ((eq_add_of_sub_eq h1).trans (zero_add _))
  have hT2 : (precomp ℂ (δ T₂ : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)
      ((precomp ℂ (T₁ : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) f) =
      B_dual ((precomp ℂ (T₂ : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)
        ((precomp ℂ (T₁ : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) f)) -
      (precomp ℂ (T₂ : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)
        (B_dual ((precomp ℂ (T₁ : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) f)) :=
    eq_sub_of_add_eq ((eq_add_of_sub_eq h2).trans (zero_add _))
  have hrhs : (precomp ℂ ((δ T₁ * T₂ + T₁ * δ T₂ : BanachNest.nestAlgebra 𝒩) : X →L[ℂ] X) :
      StrongDual ℂ X →L[ℂ] StrongDual ℂ X) f =
      (precomp ℂ (T₂ : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)
        ((precomp ℂ (δ T₁ : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) f) +
      (precomp ℂ (δ T₂ : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)
        ((precomp ℂ (T₁ : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) f) := by
    ext z
    simp [precomp_apply, mul_apply_eq_comp]
  rw [hrhs, hT12, hT1, hT2, map_sub]
  have heq : (precomp ℂ (T₂ : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)
      (B_dual ((precomp ℂ (T₁ : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) f)) -
      (precomp ℂ (T₂ : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)
        ((precomp ℂ (T₁ : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) (B_dual f)) +
      (B_dual ((precomp ℂ (T₂ : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)
        ((precomp ℂ (T₁ : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) f)) -
        (precomp ℂ (T₂ : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)
          (B_dual ((precomp ℂ (T₁ : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) f))) =
      B_dual ((precomp ℂ (T₂ : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)
        ((precomp ℂ (T₁ : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) f)) -
      (precomp ℂ (T₂ : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)
        ((precomp ℂ (T₁ : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) (B_dual f)) := by
    abel
  exact congrArg (fun φ : StrongDual ℂ X ↦ φ y) heq.symm

/-- **Section 3, Case 2 (dense-range branch)** (`main.tex:973-977`): when `{0} ≠ {0}₊`
(`succSubspace 𝒩 ⊥ ≠ ⊥`), every linear map `δ : Alg 𝒩 →ₗ[ℂ] Alg 𝒩` derivable at a
dense-range operator `Z ∈ Alg 𝒩` is a derivation. -/
theorem case_2_denseRange (h𝒩 : BanachNest.IsNest 𝒩) (hdim : 2 ≤ Module.rank ℂ X)
    (hsucc : BanachNest.succSubspace 𝒩 ⊥ ≠ ⊥)
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[ℂ] BanachNest.nestAlgebra 𝒩}
    {Z : BanachNest.nestAlgebra 𝒩} (hZ : DenseRange (Z : X →L[ℂ] X))
    (hδ : IsDerivableAt δ Z) :
    IsDerivation δ := by
  have hδ1 : δ 1 = 0 := lemma_2_5 (Or.inr hZ) hδ
  have h26 := idemNil_of_derivableAt (Or.inr hZ) hδ
  obtain ⟨-, hlem⟩ := lemma_2_3 h𝒩 hdim h26.1 h26.2 hsucc
  obtain ⟨B_dual, C_bi, hBC⟩ := hlem
  have hne : ∃ x₀ ∈ BanachNest.succSubspace 𝒩 ⊥, x₀ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hsucc (le_bot_iff.mp fun x hx ↦ ClosedSubmodule.mem_bot.mpr (hnone x hx))
  obtain ⟨x₀, hx₀, hx₀0⟩ := hne
  have hx₀_bot : x₀ ∉ (⊥ : ClosedSubmodule ℂ X) := by
    simpa [ClosedSubmodule.mem_bot] using hx₀0
  obtain ⟨g₀, -, hg₀x⟩ := BanachNest.exists_mem_dualAnnihilator_apply_eq_one hx₀_bot
  refine case_2_of_dual_commutator hdim hδ1 B_dual fun T μ hTμ f ↦ ?_
  by_cases hf0 : f = 0
  · subst hf0
    simp only [map_zero, sub_self]
    exact zero_mem _
  · obtain ⟨ht0, hμ⟩ := small_nonzero_right hTμ x₀ f
    let t : ℂ := ((‖μ‖ - ‖(T : X →L[ℂ] X)‖) / (2 * (‖x₀‖ * ‖f‖ + 1)) : ℝ)
    change t ≠ 0 at ht0
    change ‖(T : X →L[ℂ] X)‖ + ‖x₀‖ * ‖t • f‖ < ‖μ‖ at hμ
    let tf : StrongDual ℂ X := t • f
    have hxf : tf.smulRight x₀ ∈ BanachNest.nestAlgebra 𝒩 :=
      smulRight_mem_nestAlgebra_of_mem_succSubspace h𝒩 hx₀ tf
    let R_op : X →L[ℂ] X := μ • (1 : X →L[ℂ] X) - (T : X →L[ℂ] X)
    let W_op : X →L[ℂ] X := R_op⁻¹ʳ
    let W : BanachNest.nestAlgebra 𝒩 :=
      ⟨W_op, BanachNest.inv_smul_one_sub_mem_nestAlgebra T.2 hTμ⟩
    have hWx₀ : W_op x₀ ∈ BanachNest.succSubspace 𝒩 ⊥ :=
      BanachNest.mem_nestAlgebra_iff.mp W.2
        (BanachNest.succSubspace 𝒩 ⊥) (h𝒩.succSubspace_mem ⊥) x₀ hx₀
    have hunit : IsUnit R_op := BanachNest.isUnit_smul_one_sub_of_norm_lt hTμ
    have hRW_op : R_op * W_op = 1 := Ring.mul_inverse_cancel R_op hunit
    have hWR_op : W_op * R_op = 1 := Ring.inverse_mul_cancel R_op hunit
    let α : ℂ := tf (W_op x₀)
    let c : ℂ := (1 - α)⁻¹
    have hc_ne : c ≠ 0 :=
      (smul_one_sub_smulRight_inv_spec T.2 hxf hμ).2.1 |> inv_ne_zero
    have hcα : 1 + c * α = c := by
      have h1 : 1 - α ≠ 0 := (smul_one_sub_smulRight_inv_spec T.2 hxf hμ).2.1
      dsimp only [c]; field_simp [h1]; ring
    have hcα' : c - c * α = 1 := by
      have h1 : 1 - α ≠ 0 := (smul_one_sub_smulRight_inv_spec T.2 hxf hμ).2.1
      dsimp only [c]; field_simp [h1]
    have hcan := denseRange_resolvent_cancel hZ hδ T hxf hμ
    dsimp only at hcan
    let DT : X →L[ℂ] X := (δ T : X →L[ℂ] X)
    let u : BanachNest.nestAlgebra 𝒩 := ⟨tf.smulRight x₀, hxf⟩
    let v : BanachNest.nestAlgebra 𝒩 := W * u * W
    let Wtf : StrongDual ℂ X := (precomp ℂ W_op : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) tf
    have hv_eq : (v : X →L[ℂ] X) = Wtf.smulRight (W_op x₀) := by
      change W_op * tf.smulRight x₀ * W_op = _
      rw [comp_smulRight, smulRight_comp]
    have hpre_can := congrArg
      (fun M : X →L[ℂ] X ↦ (precomp ℂ M : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)) hcan
    have hDu_pre := (hBC x₀ hx₀ tf).1
    have hDv_pre_raw := (hBC (W_op x₀) hWx₀ Wtf).1
    have hDv_pre : (precomp ℂ (δ v : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) =
        (NormedSpace.inclusionInDoubleDual ℂ X (W_op x₀)).smulRight (B_dual Wtf) +
        (C_bi ⟨NormedSpace.inclusionInDoubleDual ℂ X (W_op x₀),
          mem_kappaSuccSubspace_iff.mpr ⟨W_op x₀, hWx₀, rfl⟩⟩).smulRight Wtf := by
      have hv_sub : v = ⟨Wtf.smulRight (W_op x₀),
          smulRight_mem_nestAlgebra_of_mem_succSubspace h𝒩 hWx₀ Wtf⟩ := Subtype.ext hv_eq
      rw [hv_sub]; exact hDv_pre_raw
    have hcl3 := (hBC (W_op x₀) hWx₀ tf).2
    let Rs : StrongDual ℂ X →L[ℂ] StrongDual ℂ X := precomp ℂ R_op
    let Ws : StrongDual ℂ X →L[ℂ] StrongDual ℂ X := precomp ℂ W_op
    let DTs : StrongDual ℂ X →L[ℂ] StrongDual ℂ X := precomp ℂ DT
    let C₀ : StrongDual ℂ (StrongDual ℂ X) :=
      C_bi ⟨NormedSpace.inclusionInDoubleDual ℂ X x₀,
        mem_kappaSuccSubspace_iff.mpr ⟨x₀, hx₀, rfl⟩⟩
    let C₁ : StrongDual ℂ (StrongDual ℂ X) :=
      C_bi ⟨NormedSpace.inclusionInDoubleDual ℂ X (W_op x₀),
        mem_kappaSuccSubspace_iff.mpr ⟨W_op x₀, hWx₀, rfl⟩⟩
    have hev_pre : (precomp ℂ (-(c • DT * (v : X →L[ℂ] X)) - (δ u : X →L[ℂ] X) * W_op -
        c • (δ u : X →L[ℂ] X) * (v : X →L[ℂ] X) + c • R_op * (δ v : X →L[ℂ] X) -
        (u : X →L[ℂ] X) * W_op * DT * W_op - c • (u : X →L[ℂ] X) * (δ v : X →L[ℂ] X)) :
        StrongDual ℂ X →L[ℂ] StrongDual ℂ X) g₀ = 0 := by
      have h0 : (precomp ℂ (0 : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) = 0 := by
        ext p q; simp
      rw [hpre_can, h0, zero_apply]
    have hpre_mul : ∀ (A B : X →L[ℂ] X) (φ : StrongDual ℂ X),
        (precomp ℂ (A * B) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) φ =
          (precomp ℂ B : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)
            ((precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) φ) := fun A B φ ↦ by
      ext z; simp [mul_apply_eq_comp]
    have hRWx₀ : R_op (W_op x₀) = x₀ := by
      simpa [mul_apply_eq_comp] using DFunLike.congr_fun hRW_op x₀
    have hDu_eval : ∀ φ : StrongDual ℂ X,
        (precomp ℂ (δ u : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) φ =
          φ x₀ • B_dual tf + C₀ φ • tf := fun φ ↦ by
      dsimp only [C₀]
      rw [hDu_pre]
      ext z
      simp [NormedSpace.dual_def]
    have hDv_eval : ∀ φ : StrongDual ℂ X,
        (precomp ℂ (δ v : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) φ =
          φ (W_op x₀) • B_dual Wtf + C₁ φ • Wtf := fun φ ↦ by
      dsimp only [C₁]
      rw [hDv_pre]
      ext z
      simp [NormedSpace.dual_def]
    have hu_eval : ∀ φ : StrongDual ℂ X,
        (precomp ℂ (u : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) φ = φ x₀ • tf :=
      fun φ ↦ by
        have hu_eq : (u : X →L[ℂ] X) = tf.smulRight x₀ := rfl
        rw [hu_eq, BanachNest.precomp_smulRight]
        ext z
        simp [NormedSpace.dual_def]
    have hv_eval : ∀ φ : StrongDual ℂ X,
        (precomp ℂ (v : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) φ =
          φ (W_op x₀) • Wtf := fun φ ↦ by
      rw [hv_eq, BanachNest.precomp_smulRight]
      ext z
      simp [NormedSpace.dual_def]
    have hC3 : c * B_dual tf (W_op x₀) + c * C₁ tf = 0 := by
      have h1 : (NormedSpace.inclusionInDoubleDual ℂ X (W_op x₀)) (B_dual tf) + C₁ tf = 0 := hcl3
      simp only [NormedSpace.dual_def] at h1
      calc c * B_dual tf (W_op x₀) + c * C₁ tf
          = c * (B_dual tf (W_op x₀) + C₁ tf) := by ring
        _ = 0 := by rw [h1, mul_zero]
    have hRs_g₀ : Rs g₀ (W_op x₀) = 1 := by
      change g₀ (R_op (W_op x₀)) = 1
      rw [hRWx₀, hg₀x]
    have hWtf_x₀ : Wtf x₀ = α := rfl
    have htf_Wx₀ : tf (W_op x₀) = α := rfl
    have hWs_tf : Ws tf = Wtf := rfl
    let scalarCoeff : ℂ := -(c * g₀ (DT (W_op x₀))) - C₀ g₀ - (c * α) * C₀ g₀ +
      c * C₁ (Rs g₀)
    have hcomb : B_dual Wtf - Ws (B_dual tf) - Ws (DTs Wtf) + scalarCoeff • Wtf = 0 := by
      rw [← hev_pre]
      simp only [smul_mul_assoc, precomp_sub, precomp_add, precomp_neg, precomp_smul, sub_apply,
        add_apply, neg_apply, smul_apply]
      rw [hpre_mul DT (v : X →L[ℂ] X) g₀]
      rw [hpre_mul (δ u : X →L[ℂ] X) W_op g₀]
      rw [hpre_mul (δ u : X →L[ℂ] X) (v : X →L[ℂ] X) g₀]
      rw [hpre_mul R_op (δ v : X →L[ℂ] X) g₀]
      rw [hpre_mul ((u : X →L[ℂ] X) * W_op * DT) W_op g₀]
      rw [hpre_mul ((u : X →L[ℂ] X) * W_op) DT _]
      rw [hpre_mul (u : X →L[ℂ] X) W_op _]
      rw [hpre_mul (u : X →L[ℂ] X) (δ v : X →L[ℂ] X) g₀]
      rw [hu_eval g₀, hg₀x, one_smul, hWs_tf]
      rw [hv_eval ((precomp ℂ DT : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) g₀)]
      rw [hDu_eval g₀, hg₀x, one_smul]
      rw [hv_eval (B_dual tf + C₀ g₀ • tf)]
      rw [hDv_eval (Rs g₀), hRs_g₀, one_smul]
      rw [hDv_eval tf, htf_Wx₀]
      have hDT_eval : ((precomp ℂ DT : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) g₀) (W_op x₀) =
          g₀ (DT (W_op x₀)) := rfl
      change B_dual Wtf - Ws (B_dual tf) - Ws (DTs Wtf) + scalarCoeff • Wtf =
        -(c • (((precomp ℂ DT : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) g₀) (W_op x₀) • Wtf)) -
          (Ws (B_dual tf + C₀ g₀ • tf)) -
          c • ((B_dual tf + C₀ g₀ • tf) (W_op x₀) • Wtf) +
          c • (B_dual Wtf + C₁ (Rs g₀) • Wtf) -
          Ws (DTs Wtf) -
          c • (α • B_dual Wtf + C₁ tf • Wtf)
      simp only [hDT_eval, add_apply, map_add, map_smul, hWs_tf, smul_apply, smul_eq_mul, htf_Wx₀]
      have hBcoeff : (1 : ℂ) • B_dual Wtf = (c - c * α) • B_dual Wtf := by rw [hcα']
      calc B_dual Wtf - Ws (B_dual tf) - Ws (DTs Wtf) + scalarCoeff • Wtf
          = (c - c * α) • B_dual Wtf - Ws (B_dual tf) - Ws (DTs Wtf) +
              (scalarCoeff - (c * B_dual tf (W_op x₀) + c * C₁ tf)) • Wtf := by
            rw [hC3, sub_zero, ← hBcoeff, one_smul]
        _ = _ := by
            dsimp only [scalarCoeff]
            module
    have hRs_comb := congrArg Rs hcomb
    have hRsWs : ∀ φ : StrongDual ℂ X, Rs (Ws φ) = φ := fun φ ↦ by
      ext z
      have hWRy : W_op (R_op z) = z := by
        simpa [mul_apply_eq_comp] using DFunLike.congr_fun hWR_op z
      change φ (W_op (R_op z)) = φ z
      rw [hWRy]
    have hRs_Wtf : Rs Wtf = tf := hRsWs tf
    rw [map_zero, map_add, map_sub, map_sub] at hRs_comb
    rw [map_smul Rs scalarCoeff Wtf, hRs_Wtf, hRsWs, hRsWs] at hRs_comb
    have hmem_tf : Rs (B_dual (Ws tf)) - B_dual tf - DTs (Ws tf) ∈ Submodule.span ℂ {tf} := by
      have heq : Rs (B_dual (Ws tf)) - B_dual tf - DTs (Ws tf) = (-scalarCoeff) • tf := by
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_left hRs_comb
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton tf))
    have hlin : Rs (B_dual (Ws tf)) - B_dual tf - DTs (Ws tf) =
        t • (Rs (B_dual (Ws f)) - B_dual f - DTs (Ws f)) := by
      have h1 : tf = t • f := rfl
      rw [h1]
      simp only [map_smul, smul_sub]
    have hspan_le : Submodule.span ℂ {tf} ≤ Submodule.span ℂ {f} :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (Submodule.smul_mem _ t (Submodule.subset_span (Set.mem_singleton f))))
    have hmem_f := hspan_le hmem_tf
    rw [hlin] at hmem_f
    rw [← inv_smul_smul₀ ht0 (Rs (B_dual (Ws f)) - B_dual f - DTs (Ws f))]
    exact Submodule.smul_mem _ _ hmem_f

/-- **Section 3, Case 2 (injective branch)** (`main.tex:973-977`): when `{0} ≠ {0}₊`
(`succSubspace 𝒩 ⊥ ≠ ⊥`), every linear map `δ : Alg 𝒩 →ₗ[ℂ] Alg 𝒩` derivable at an
injective operator `Z ∈ Alg 𝒩` is a derivation. -/
theorem case_2_injective (h𝒩 : BanachNest.IsNest 𝒩) (hdim : 2 ≤ Module.rank ℂ X)
    (hsucc : BanachNest.succSubspace 𝒩 ⊥ ≠ ⊥)
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[ℂ] BanachNest.nestAlgebra 𝒩}
    {Z : BanachNest.nestAlgebra 𝒩} (hZ : Function.Injective (Z : X →L[ℂ] X))
    (hδ : IsDerivableAt δ Z) :
    IsDerivation δ := by
  have hδ1 : δ 1 = 0 := lemma_2_5 (Or.inl hZ) hδ
  have h26 := idemNil_of_derivableAt (Or.inl hZ) hδ
  obtain ⟨-, hlem⟩ := lemma_2_3 h𝒩 hdim h26.1 h26.2 hsucc
  obtain ⟨B_dual, C_bi, hBC⟩ := hlem
  have hne : ∃ x₀ ∈ BanachNest.succSubspace 𝒩 ⊥, x₀ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hsucc (le_bot_iff.mp fun x hx ↦ ClosedSubmodule.mem_bot.mpr (hnone x hx))
  obtain ⟨x₀, hx₀, hx₀0⟩ := hne
  have hx₀_bot : x₀ ∉ (⊥ : ClosedSubmodule ℂ X) := by
    simpa [ClosedSubmodule.mem_bot] using hx₀0
  obtain ⟨g₀, -, hg₀x⟩ := BanachNest.exists_mem_dualAnnihilator_apply_eq_one hx₀_bot
  refine case_2_of_dual_commutator hdim hδ1 B_dual fun T μ hTμ f ↦ ?_
  by_cases hf0 : f = 0
  · subst hf0
    simp only [map_zero, sub_self]
    exact zero_mem _
  · obtain ⟨ht0, hμ⟩ := small_nonzero_right hTμ x₀ f
    let t : ℂ := ((‖μ‖ - ‖(T : X →L[ℂ] X)‖) / (2 * (‖x₀‖ * ‖f‖ + 1)) : ℝ)
    change t ≠ 0 at ht0
    change ‖(T : X →L[ℂ] X)‖ + ‖x₀‖ * ‖t • f‖ < ‖μ‖ at hμ
    let tf : StrongDual ℂ X := t • f
    have hxf : tf.smulRight x₀ ∈ BanachNest.nestAlgebra 𝒩 :=
      smulRight_mem_nestAlgebra_of_mem_succSubspace h𝒩 hx₀ tf
    let R_op : X →L[ℂ] X := μ • (1 : X →L[ℂ] X) - (T : X →L[ℂ] X)
    let W_op : X →L[ℂ] X := R_op⁻¹ʳ
    let W : BanachNest.nestAlgebra 𝒩 :=
      ⟨W_op, BanachNest.inv_smul_one_sub_mem_nestAlgebra T.2 hTμ⟩
    have hWx₀ : W_op x₀ ∈ BanachNest.succSubspace 𝒩 ⊥ :=
      BanachNest.mem_nestAlgebra_iff.mp W.2
        (BanachNest.succSubspace 𝒩 ⊥) (h𝒩.succSubspace_mem ⊥) x₀ hx₀
    have hunit : IsUnit R_op := BanachNest.isUnit_smul_one_sub_of_norm_lt hTμ
    have hRW_op : R_op * W_op = 1 := Ring.mul_inverse_cancel R_op hunit
    have hWR_op : W_op * R_op = 1 := Ring.inverse_mul_cancel R_op hunit
    let α : ℂ := tf (W_op x₀)
    let c : ℂ := (1 - α)⁻¹
    have hc_ne : c ≠ 0 :=
      (smul_one_sub_smulRight_inv_spec T.2 hxf hμ).2.1 |> inv_ne_zero
    have hcα : 1 + c * α = c := by
      have h1 : 1 - α ≠ 0 := (smul_one_sub_smulRight_inv_spec T.2 hxf hμ).2.1
      dsimp only [c]; field_simp [h1]; ring
    have hcan := injective_resolvent_cancel hZ hδ T hxf hμ
    dsimp only at hcan
    let DT : X →L[ℂ] X := (δ T : X →L[ℂ] X)
    let u : BanachNest.nestAlgebra 𝒩 := ⟨tf.smulRight x₀, hxf⟩
    let v : BanachNest.nestAlgebra 𝒩 := W * u * W
    let Wtf : StrongDual ℂ X := (precomp ℂ W_op : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) tf
    have hv_eq : (v : X →L[ℂ] X) = Wtf.smulRight (W_op x₀) := by
      change W_op * tf.smulRight x₀ * W_op = _
      rw [comp_smulRight, smulRight_comp]
    have hpre_can := congrArg
      (fun M : X →L[ℂ] X ↦ (precomp ℂ M : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)) hcan
    have hDu_pre := (hBC x₀ hx₀ tf).1
    have hDv_pre_raw := (hBC (W_op x₀) hWx₀ Wtf).1
    have hDv_pre : (precomp ℂ (δ v : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) =
        (NormedSpace.inclusionInDoubleDual ℂ X (W_op x₀)).smulRight (B_dual Wtf) +
        (C_bi ⟨NormedSpace.inclusionInDoubleDual ℂ X (W_op x₀),
          mem_kappaSuccSubspace_iff.mpr ⟨W_op x₀, hWx₀, rfl⟩⟩).smulRight Wtf := by
      have hv_sub : v = ⟨Wtf.smulRight (W_op x₀),
          smulRight_mem_nestAlgebra_of_mem_succSubspace h𝒩 hWx₀ Wtf⟩ := Subtype.ext hv_eq
      rw [hv_sub]; exact hDv_pre_raw
    let Rs : StrongDual ℂ X →L[ℂ] StrongDual ℂ X := precomp ℂ R_op
    let DTs : StrongDual ℂ X →L[ℂ] StrongDual ℂ X := precomp ℂ DT
    let Ws : StrongDual ℂ X →L[ℂ] StrongDual ℂ X := precomp ℂ W_op
    let C₀ : StrongDual ℂ (StrongDual ℂ X) :=
      C_bi ⟨NormedSpace.inclusionInDoubleDual ℂ X x₀,
        mem_kappaSuccSubspace_iff.mpr ⟨x₀, hx₀, rfl⟩⟩
    let C₁ : StrongDual ℂ (StrongDual ℂ X) :=
      C_bi ⟨NormedSpace.inclusionInDoubleDual ℂ X (W_op x₀),
        mem_kappaSuccSubspace_iff.mpr ⟨W_op x₀, hWx₀, rfl⟩⟩
    have hev_pre : (precomp ℂ (-DT * W_op * (u : X →L[ℂ] X) - (δ u : X →L[ℂ] X) +
        c • R_op * (δ v : X →L[ℂ] X) * R_op - c • R_op * (δ v : X →L[ℂ] X) * (u : X →L[ℂ] X) -
        c • R_op * (v : X →L[ℂ] X) * DT - c • R_op * (v : X →L[ℂ] X) * (δ u : X →L[ℂ] X)) :
        StrongDual ℂ X →L[ℂ] StrongDual ℂ X) g₀ = 0 := by
      have h0 : (precomp ℂ (0 : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) = 0 := by
        ext p q; simp
      rw [hpre_can, h0, zero_apply]
    have hpre_mul : ∀ (A B : X →L[ℂ] X) (φ : StrongDual ℂ X),
        (precomp ℂ (A * B) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) φ =
          (precomp ℂ B : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)
            ((precomp ℂ A : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) φ) := fun A B φ ↦ by
      ext z; simp [mul_apply_eq_comp]
    have hRWx₀ : R_op (W_op x₀) = x₀ := by
      simpa [mul_apply_eq_comp] using DFunLike.congr_fun hRW_op x₀
    have hDu_eval : ∀ φ : StrongDual ℂ X,
        (precomp ℂ (δ u : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) φ =
          φ x₀ • B_dual tf + C₀ φ • tf := fun φ ↦ by
      dsimp only [C₀]
      rw [hDu_pre]
      ext z
      simp [NormedSpace.dual_def]
    have hDv_eval : ∀ φ : StrongDual ℂ X,
        (precomp ℂ (δ v : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) φ =
          φ (W_op x₀) • B_dual Wtf + C₁ φ • Wtf := fun φ ↦ by
      dsimp only [C₁]
      rw [hDv_pre]
      ext z
      simp [NormedSpace.dual_def]
    have hu_eval : ∀ φ : StrongDual ℂ X,
        (precomp ℂ (u : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) φ = φ x₀ • tf :=
      fun φ ↦ by
        have hu_eq : (u : X →L[ℂ] X) = tf.smulRight x₀ := rfl
        rw [hu_eq, BanachNest.precomp_smulRight]
        ext z
        simp [NormedSpace.dual_def]
    have hv_eval : ∀ φ : StrongDual ℂ X,
        (precomp ℂ (v : X →L[ℂ] X) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) φ =
          φ (W_op x₀) • Wtf := fun φ ↦ by
      rw [hv_eq, BanachNest.precomp_smulRight]
      ext z
      simp [NormedSpace.dual_def]
    have hRs_g₀ : Rs g₀ (W_op x₀) = 1 := by
      change g₀ (R_op (W_op x₀)) = 1
      rw [hRWx₀, hg₀x]
    have hWtf_x₀ : Wtf x₀ = α := rfl
    have hRs_Wtf : Rs Wtf = tf := by
      ext z
      have hWRy : W_op (R_op z) = z := by
        simpa [mul_apply_eq_comp] using DFunLike.congr_fun hWR_op z
      change tf (W_op (R_op z)) = tf z
      rw [hWRy]
    let d1 : ℂ := ((precomp ℂ (-DT * W_op) : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) g₀) x₀
    let d4 : ℂ := (B_dual Wtf + C₁ (Rs g₀) • Wtf) x₀
    let scalarCoeff : ℂ := d1 - C₀ g₀ + c * C₁ (Rs g₀) - c * d4 - c * C₀ Wtf
    have hcomb : c • (Rs (B_dual Wtf) - B_dual tf - DTs Wtf) + scalarCoeff • tf = 0 := by
      rw [← hev_pre]
      simp only [smul_mul_assoc, precomp_sub, precomp_add, precomp_smul, sub_apply, add_apply,
        smul_apply]
      rw [hpre_mul (-DT * W_op) (u : X →L[ℂ] X) g₀]
      rw [hpre_mul (R_op * (δ v : X →L[ℂ] X)) R_op g₀]
      rw [hpre_mul R_op (δ v : X →L[ℂ] X) g₀]
      rw [hpre_mul (R_op * (δ v : X →L[ℂ] X)) (u : X →L[ℂ] X) g₀]
      rw [hpre_mul R_op (δ v : X →L[ℂ] X) g₀]
      rw [hpre_mul (R_op * (v : X →L[ℂ] X)) DT g₀]
      rw [hpre_mul R_op (v : X →L[ℂ] X) g₀]
      rw [hpre_mul (R_op * (v : X →L[ℂ] X)) (δ u : X →L[ℂ] X) g₀]
      rw [hpre_mul R_op (v : X →L[ℂ] X) g₀]
      rw [hu_eval _]
      rw [hDu_eval g₀, hg₀x, one_smul]
      rw [hv_eval (Rs g₀), hRs_g₀, one_smul]
      rw [hDv_eval (Rs g₀), hRs_g₀, one_smul]
      rw [hu_eval _]
      rw [hDu_eval Wtf, hWtf_x₀]
      change c • (Rs (B_dual Wtf) - B_dual tf - DTs Wtf) + scalarCoeff • tf =
        d1 • tf - (B_dual tf + C₀ g₀ • tf) +
          c • Rs (B_dual Wtf + C₁ (Rs g₀) • Wtf) -
          c • (d4 • tf) -
          c • DTs Wtf - c • (α • B_dual tf + C₀ Wtf • tf)
      simp only [map_add, map_smul, hRs_Wtf]
      have hBcoeff : (-c) • B_dual tf = (-1 - c * α) • B_dual tf := by
        have h1 : -c = -1 - c * α := by linear_combination hcα
        rw [h1]
      calc c • (Rs (B_dual Wtf) - B_dual tf - DTs Wtf) + scalarCoeff • tf
          = c • Rs (B_dual Wtf) + (-c) • B_dual tf - c • DTs Wtf + scalarCoeff • tf := by
            simp only [smul_sub, neg_smul]; abel
        _ = c • Rs (B_dual Wtf) + (-1 - c * α) • B_dual tf - c • DTs Wtf +
              scalarCoeff • tf := by rw [hBcoeff]
        _ = _ := by
            dsimp only [scalarCoeff]
            module
    have hmem_tf : Rs (B_dual (Ws tf)) - B_dual tf - DTs (Ws tf) ∈ Submodule.span ℂ {tf} := by
      have h1 : c • (Rs (B_dual Wtf) - B_dual tf - DTs Wtf) = (-scalarCoeff) • tf := by
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_left hcomb
      have h2 : Rs (B_dual Wtf) - B_dual tf - DTs Wtf = (c⁻¹ * -scalarCoeff) • tf := by
        rw [← inv_smul_smul₀ hc_ne (Rs (B_dual Wtf) - B_dual tf - DTs Wtf), h1, smul_smul]
      change Rs (B_dual Wtf) - B_dual tf - DTs Wtf ∈ Submodule.span ℂ {tf}
      rw [h2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton tf))
    have hlin : Rs (B_dual (Ws tf)) - B_dual tf - DTs (Ws tf) =
        t • (Rs (B_dual (Ws f)) - B_dual f - DTs (Ws f)) := by
      have h1 : tf = t • f := rfl
      rw [h1]
      simp only [map_smul, smul_sub]
    have hspan_le : Submodule.span ℂ {tf} ≤ Submodule.span ℂ {f} :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (Submodule.smul_mem _ t (Submodule.subset_span (Set.mem_singleton f))))
    have hmem_f := hspan_le hmem_tf
    rw [hlin] at hmem_f
    rw [← inv_smul_smul₀ ht0 (Rs (B_dual (Ws f)) - B_dual f - DTs (Ws f))]
    exact Submodule.smul_mem _ _ hmem_f

/-- **Section 3, Case 2** (`main.tex:973-977`): when `{0} ≠ {0}₊` (`succSubspace 𝒩 ⊥ ≠ ⊥`), every
linear map `δ : Alg 𝒩 →ₗ[ℂ] Alg 𝒩` derivable at an injective or dense-range operator
`Z ∈ Alg 𝒩` is a derivation. -/
theorem case_2 (h𝒩 : BanachNest.IsNest 𝒩) (hdim : 2 ≤ Module.rank ℂ X)
    (hsucc : BanachNest.succSubspace 𝒩 ⊥ ≠ ⊥)
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[ℂ] BanachNest.nestAlgebra 𝒩}
    {Z : BanachNest.nestAlgebra 𝒩}
    (hZ : Function.Injective (Z : X →L[ℂ] X) ∨ DenseRange (Z : X →L[ℂ] X))
    (hδ : IsDerivableAt δ Z) :
    IsDerivation δ :=
  hZ.elim (fun h ↦ case_2_injective h𝒩 hdim hsucc h hδ)
    (fun h ↦ case_2_denseRange h𝒩 hdim hsucc h hδ)

end Case2

end Papers.arxiv_1311_5276
