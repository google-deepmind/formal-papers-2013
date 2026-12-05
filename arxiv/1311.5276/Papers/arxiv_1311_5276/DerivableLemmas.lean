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

public import Papers.arxiv_1311_5276.Defs
public import Mathlib.Analysis.Complex.Basic

/-!
# Derivable-Point Identities: Lemmas 2.5, 2.6, and Equations (3.1)–(3.2) (`arXiv:1311.5276v1`)

This module formalizes Lemma 2.5 (`main.tex:670-681`), Lemma 2.6 (`main.tex:684-757`), and the
invertible-factorization identities Eqs. (3.1)–(3.2) from Yanfang Zhang, Jinchuan Hou, and
Xiaofei Qi (`arXiv:1311.5276v1`).

## Main declarations

- `Papers.«arxiv-1311.5276».lemma_2_5`: a linear map `δ` derivable at an injective or
  dense-range operator `Z ∈ nestAlgebra 𝒩` satisfies `δ 1 = 0`.
- `Papers.«arxiv-1311.5276».lemma_2_6_denseRange`,
  `Papers.«arxiv-1311.5276».lemma_2_6_injective`: characterizations on idempotents `P` and
  square-zero operators `N`, together with `δ(PZ)`/`δ(ZP)` and `δ(NZ)`/`δ(ZN)`.
- `Papers.«arxiv-1311.5276».idemNil_of_derivableAt`: combines Lemmas 2.5–2.6 to yield the
  idempotent and square-zero hypotheses of Lemmas 2.2–2.4.
- `Papers.«arxiv-1311.5276».derivable_inv_mul` &
  `Papers.«arxiv-1311.5276».derivable_mul_inv`: Equations (3.1) and (3.2) for invertible
  operators in `nestAlgebra 𝒩`.

## Source correspondence

Compiled source: `main.tex` (`arXiv:1311.5276v1`).
- Lemma 2.5 (`main.tex:670-681`): `lemma_2_5`.
- Lemma 2.6 (`main.tex:684-757`): `lemma_2_6_denseRange`, `lemma_2_6_injective`,
  `idemNil_of_derivableAt`.
- Eqs. (3.1)–(3.2) (`main.tex:777-786`): `derivable_inv_mul`, `derivable_mul_inv`.
-/

public section

namespace Papers.arxiv_1311_5276

open ContinuousLinearMap

/-! ### Cancellation by Injective or Dense-Range Operators in `nestAlgebra 𝒩` -/

section Cancellation

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {𝒩 : Set (ClosedSubmodule 𝕜 X)}

lemma eq_zero_of_mul_eq_zero_of_denseRange {T Z : X →L[𝕜] X} (hZ : DenseRange Z)
    (hTZ : T * Z = 0) : T = 0 := by
  have hEq : (T : X → X) ∘ (Z : X → X) = (0 : X →L[𝕜] X) ∘ (Z : X → X) := by
    ext x
    simpa [mul_apply_eq_comp] using DFunLike.congr_fun hTZ x
  exact ContinuousLinearMap.ext (congrFun (hZ.equalizer T.continuous continuous_zero hEq))

lemma eq_zero_of_mul_eq_zero_of_injective {Z T : X →L[𝕜] X} (hZ : Function.Injective Z)
    (hZT : Z * T = 0) : T = 0 := by
  refine ContinuousLinearMap.ext fun x ↦ hZ ?_
  have hx : Z (T x) = 0 := by
    simpa [mul_apply_eq_comp] using DFunLike.congr_fun hZT x
  simpa using hx

lemma eq_zero_of_alg_mul_eq_zero_of_denseRange {T Z : BanachNest.nestAlgebra 𝒩}
    (hZ : DenseRange (Z : X →L[𝕜] X)) (hTZ : T * Z = 0) : T = 0 := by
  apply Subtype.ext
  refine eq_zero_of_mul_eq_zero_of_denseRange hZ ?_
  exact congrArg Subtype.val hTZ

lemma eq_zero_of_alg_mul_eq_zero_of_injective {Z T : BanachNest.nestAlgebra 𝒩}
    (hZ : Function.Injective (Z : X →L[𝕜] X)) (hZT : Z * T = 0) : T = 0 := by
  apply Subtype.ext
  refine eq_zero_of_mul_eq_zero_of_injective hZ ?_
  exact congrArg Subtype.val hZT

end Cancellation

/-! ### Lemma 2.5: `δ(I) = 0` -/

section Lemma25

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {𝒩 : Set (ClosedSubmodule 𝕜 X)}

/-- **Lemma 2.5** (`main.tex:670-681`): if `δ : Alg 𝒩 →ₗ[𝕜] Alg 𝒩` is derivable at an
injective or dense-range operator `Z ∈ Alg 𝒩`, then `δ 1 = 0`. -/
theorem lemma_2_5 {δ : BanachNest.nestAlgebra 𝒩 →ₗ[𝕜] BanachNest.nestAlgebra 𝒩}
    {Z : BanachNest.nestAlgebra 𝒩}
    (hZ : Function.Injective (Z : X →L[𝕜] X) ∨ DenseRange (Z : X →L[𝕜] X))
    (hδ : IsDerivableAt δ Z) :
    δ 1 = 0 := by
  rcases hZ with hZinj | hZdense
  · have h1 : δ Z * 1 + Z * δ 1 = δ Z := isDerivableAt_iff.mp hδ Z 1 (mul_one Z)
    rw [mul_one] at h1
    have hmul : Z * δ 1 = 0 := add_left_cancel (a := δ Z) (by rw [h1, add_zero])
    exact eq_zero_of_alg_mul_eq_zero_of_injective hZinj hmul
  · have h1 : δ 1 * Z + 1 * δ Z = δ Z := isDerivableAt_iff.mp hδ 1 Z (one_mul Z)
    rw [one_mul] at h1
    have hmul : δ 1 * Z = 0 := add_right_cancel (b := δ Z) (by rw [h1, zero_add])
    exact eq_zero_of_alg_mul_eq_zero_of_denseRange hZdense hmul

end Lemma25

/-! ### Lemma 2.6: Idempotent and Square-Zero Identities -/

section Lemma26

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {𝒩 : Set (ClosedSubmodule ℂ X)}

private noncomputable def omegaMinus : ℂ := (1 - Complex.I * Real.sqrt 3) / 2

private noncomputable def omegaPlus : ℂ := (1 + Complex.I * Real.sqrt 3) / 2

private lemma omegaMinus_add_omegaPlus : omegaMinus + omegaPlus = 1 := by
  simp only [omegaMinus, omegaPlus]
  ring

private lemma omegaMinus_mul_omegaPlus : omegaMinus * omegaPlus = 1 := by
  simp only [omegaMinus, omegaPlus]
  have hsq : (Complex.I * (Real.sqrt 3 : ℂ)) ^ 2 = -3 := by
    rw [mul_pow, Complex.I_sq]
    norm_cast
    simp
  calc ((1 - Complex.I * Real.sqrt 3) / 2) * ((1 + Complex.I * Real.sqrt 3) / 2)
      = (1 - (Complex.I * (Real.sqrt 3 : ℂ)) ^ 2) / 4 := by ring
    _ = (1 - (-3 : ℂ)) / 4 := by rw [hsq]
    _ = 1 := by norm_num

private lemma omegaPlus_sub_omegaMinus_ne_zero : omegaPlus - omegaMinus ≠ 0 := by
  simp only [omegaPlus, omegaMinus]
  have hdiff : (1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2 -
      (1 - Complex.I * (Real.sqrt 3 : ℂ)) / 2 = Complex.I * Real.sqrt 3 := by ring
  rw [hdiff]
  refine mul_ne_zero Complex.I_ne_zero ?_
  exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'

private lemma one_sub_omega_mul_idem {P : BanachNest.nestAlgebra 𝒩}
    (hP : IsIdempotentElem P) (a b : ℂ) (hab : a + b = 1) (hmul : a * b = 1) :
    (1 - a • P) * (1 - b • P) = 1 := by
  have hPP : P * P = P := hP
  calc (1 - a • P) * (1 - b • P)
      = 1 - (a + b) • P + (a * b) • (P * P) := by
        simp only [sub_mul, mul_sub, one_mul, mul_one, Algebra.smul_mul_assoc,
          Algebra.mul_smul_comm, smul_sub, smul_smul, add_smul, mul_comm b a]
        abel
    _ = 1 - (1 : ℂ) • P + (1 : ℂ) • P := by rw [hab, hmul, hPP]
    _ = 1 := by simp

private lemma denseRange_idem_eq {δ : BanachNest.nestAlgebra 𝒩 →ₗ[ℂ] BanachNest.nestAlgebra 𝒩}
    {Z : BanachNest.nestAlgebra 𝒩} (hδ1 : δ 1 = 0) (hδ : IsDerivableAt δ Z)
    {P : BanachNest.nestAlgebra 𝒩} (hP : IsIdempotentElem P) (a b : ℂ)
    (hab : a + b = 1) (hmul : a * b = 1) :
    -a • (δ P * Z) + δ P * P * Z - b • δ (P * Z) - a • (P * δ Z) + P * δ (P * Z) = 0 := by
  have hfac : (1 - a • P) * ((1 - b • P) * Z) = Z := by
    rw [← mul_assoc, one_sub_omega_mul_idem hP a b hab hmul, one_mul]
  have heq := isDerivableAt_iff.mp hδ (1 - a • P) ((1 - b • P) * Z) hfac
  have hd1 : δ (1 - a • P) = -a • δ P := by
    rw [map_sub, hδ1, zero_sub, map_smul, neg_smul]
  have hd2 : δ ((1 - b • P) * Z) = δ Z - b • δ (P * Z) := by
    rw [sub_mul, one_mul, Algebra.smul_mul_assoc, map_sub, map_smul]
  rw [hd1, hd2] at heq
  have hexp : (-a • δ P) * ((1 - b • P) * Z) + (1 - a • P) * (δ Z - b • δ (P * Z)) =
      δ Z + (-a • (δ P * Z) + (a * b) • (δ P * P * Z) - b • δ (P * Z) - a • (P * δ Z) +
        (a * b) • (P * δ (P * Z))) := by
    simp only [mul_sub, sub_mul, one_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_sub, smul_neg, neg_smul, neg_mul, smul_smul, mul_assoc, mul_comm b a]
    abel
  rw [hexp] at heq
  simp only [hmul, one_smul] at heq
  exact add_left_cancel (a := δ Z) (by rw [heq, add_zero])

private lemma injective_idem_eq {δ : BanachNest.nestAlgebra 𝒩 →ₗ[ℂ] BanachNest.nestAlgebra 𝒩}
    {Z : BanachNest.nestAlgebra 𝒩} (hδ1 : δ 1 = 0) (hδ : IsDerivableAt δ Z)
    {P : BanachNest.nestAlgebra 𝒩} (hP : IsIdempotentElem P) (a b : ℂ)
    (hab : a + b = 1) (hmul : a * b = 1) :
    -b • (Z * δ P) + Z * P * δ P - a • δ (Z * P) - b • (δ Z * P) + δ (Z * P) * P = 0 := by
  have hfac : (Z * (1 - a • P)) * (1 - b • P) = Z := by
    rw [mul_assoc, one_sub_omega_mul_idem hP a b hab hmul, mul_one]
  have heq := isDerivableAt_iff.mp hδ (Z * (1 - a • P)) (1 - b • P) hfac
  have hd1 : δ (Z * (1 - a • P)) = δ Z - a • δ (Z * P) := by
    rw [mul_sub, mul_one, Algebra.mul_smul_comm, map_sub, map_smul]
  have hd2 : δ (1 - b • P) = -b • δ P := by
    rw [map_sub, hδ1, zero_sub, map_smul, neg_smul]
  rw [hd1, hd2] at heq
  have hexp : (δ Z - a • δ (Z * P)) * (1 - b • P) + (Z * (1 - a • P)) * (-b • δ P) =
      δ Z + (-b • (Z * δ P) + (a * b) • (Z * P * δ P) - a • δ (Z * P) - b • (δ Z * P) +
        (a * b) • (δ (Z * P) * P)) := by
    simp only [mul_sub, sub_mul, mul_one, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_sub, neg_smul, mul_neg, smul_smul, mul_assoc, mul_comm b a]
    abel
  rw [hexp] at heq
  simp only [hmul, one_smul] at heq
  exact add_left_cancel (a := δ Z) (by rw [heq, add_zero])

/-- **Lemma 2.6(1)–(2)** (`main.tex:684-697`): if `δ : Alg 𝒩 →ₗ[ℂ] Alg 𝒩` is derivable at a
dense-range operator `Z ∈ Alg 𝒩`, then for every idempotent `P ∈ Alg 𝒩` we have
`δ(PZ) = δ(P)Z + Pδ(Z)` and `δ(P) = δ(P)P + Pδ(P)`, and for every square-zero `N ∈ Alg 𝒩` we
have `δ(NZ) = δ(N)Z + Nδ(Z)` and `δ(N)N + Nδ(N) = 0`. -/
theorem lemma_2_6_denseRange
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[ℂ] BanachNest.nestAlgebra 𝒩}
    {Z : BanachNest.nestAlgebra 𝒩} (hZ : DenseRange (Z : X →L[ℂ] X))
    (hδ : IsDerivableAt δ Z) :
    (∀ P : BanachNest.nestAlgebra 𝒩, IsIdempotentElem P →
      δ (P * Z) = δ P * Z + P * δ Z ∧ δ P = δ P * P + P * δ P) ∧
    (∀ N : BanachNest.nestAlgebra 𝒩, N ^ 2 = 0 →
      δ (N * Z) = δ N * Z + N * δ Z ∧ δ N * N + N * δ N = 0) := by
  have hδ1 : δ 1 = 0 := lemma_2_5 (Or.inr hZ) hδ
  refine ⟨fun P hP ↦ ?_, fun N hN ↦ ?_⟩
  · have h1 := denseRange_idem_eq hδ1 hδ hP omegaMinus omegaPlus
      omegaMinus_add_omegaPlus omegaMinus_mul_omegaPlus
    have h2 := denseRange_idem_eq hδ1 hδ hP omegaPlus omegaMinus
      (add_comm omegaMinus omegaPlus ▸ omegaMinus_add_omegaPlus)
      (mul_comm omegaMinus omegaPlus ▸ omegaMinus_mul_omegaPlus)
    have hdiff : (omegaPlus - omegaMinus) • (δ P * Z + P * δ Z - δ (P * Z)) = 0 := by
      have hsub := congrArg₂ (· - ·) h1 h2
      rw [sub_zero] at hsub
      calc (omegaPlus - omegaMinus) • (δ P * Z + P * δ Z - δ (P * Z))
          = (-omegaMinus • (δ P * Z) + δ P * P * Z - omegaPlus • δ (P * Z) -
              omegaMinus • (P * δ Z) + P * δ (P * Z)) -
            (-omegaPlus • (δ P * Z) + δ P * P * Z - omegaMinus • δ (P * Z) -
              omegaPlus • (P * δ Z) + P * δ (P * Z)) := by
            simp only [sub_smul, smul_sub, smul_add, neg_smul]
            abel
        _ = 0 := hsub
    have hPZ : δ (P * Z) = δ P * Z + P * δ Z := by
      have h0 := (smul_eq_zero.mp hdiff).resolve_left omegaPlus_sub_omegaMinus_ne_zero
      exact (sub_eq_zero.mp h0).symm
    have hmul0 : (δ P * P + P * δ P - δ P) * Z = 0 := by
      rw [hPZ] at h1
      simp only [mul_add, smul_add, mul_assoc] at h1
      rw [← mul_assoc P P (δ Z), hP.eq] at h1
      have h1' : δ P * P * Z + P * δ P * Z - (omegaMinus + omegaPlus) • (δ P * Z) +
          (P * δ Z - (omegaMinus + omegaPlus) • (P * δ Z)) = 0 := by
        rw [← h1]
        simp only [add_smul, neg_smul, mul_assoc]
        abel
      simp only [omegaMinus_add_omegaPlus, one_smul, sub_self, add_zero] at h1'
      simpa only [sub_mul, add_mul] using h1'
    have hPeq : δ P = δ P * P + P * δ P :=
      (sub_eq_zero.mp (eq_zero_of_alg_mul_eq_zero_of_denseRange hZ hmul0)).symm
    exact ⟨hPZ, hPeq⟩
  · have hNN : N * N = 0 := by simpa [sq] using hN
    have hfac1 : (1 - N) * ((1 + N) * Z) = Z := by
      calc (1 - N) * ((1 + N) * Z) = (1 - N * N) * Z := by noncomm_ring
        _ = Z := by rw [hNN, sub_zero, one_mul]
    have hfac2 : (1 + N) * ((1 - N) * Z) = Z := by
      calc (1 + N) * ((1 - N) * Z) = (1 - N * N) * Z := by noncomm_ring
        _ = Z := by rw [hNN, sub_zero, one_mul]
    have heq1 : δ N * Z + δ N * N * Z - δ (N * Z) + N * δ Z + N * δ (N * Z) = 0 := by
      have h := isDerivableAt_iff.mp hδ (1 - N) ((1 + N) * Z) hfac1
      rw [map_sub, hδ1, zero_sub, add_mul, one_mul, map_add] at h
      exact Eq.trans (by noncomm_ring) (sub_eq_zero.mpr h.symm)
    have heq2 : -δ N * Z + δ N * N * Z + δ (N * Z) - N * δ Z + N * δ (N * Z) = 0 := by
      have h := isDerivableAt_iff.mp hδ (1 + N) ((1 - N) * Z) hfac2
      rw [map_add, hδ1, zero_add, sub_mul, one_mul, map_sub] at h
      exact Eq.trans (by noncomm_ring) (sub_eq_zero.mpr h.symm)
    have h2 : (2 : ℂ) • (δ (N * Z) - δ N * Z - N * δ Z) = 0 := by
      have hsub := congrArg₂ (· - ·) heq2 heq1
      rw [sub_zero] at hsub
      calc (2 : ℂ) • (δ (N * Z) - δ N * Z - N * δ Z)
          = (-δ N * Z + δ N * N * Z + δ (N * Z) - N * δ Z + N * δ (N * Z)) -
            (δ N * Z + δ N * N * Z - δ (N * Z) + N * δ Z + N * δ (N * Z)) := by
            rw [two_smul]
            noncomm_ring
        _ = 0 := hsub
    have hNZ : δ (N * Z) = δ N * Z + N * δ Z := by
      have h0 := (smul_eq_zero.mp h2).resolve_left (by norm_num : (2 : ℂ) ≠ 0)
      rw [sub_eq_zero] at h0
      exact (eq_add_of_sub_eq h0).trans (add_comm _ _)
    have hmul0 : (δ N * N + N * δ N) * Z = 0 := by
      rw [hNZ] at heq1
      have hNN' : N * (N * δ Z) = 0 := by rw [← mul_assoc, hNN, zero_mul]
      have hexp : (δ N * N + N * δ N) * Z =
          (δ N * Z + δ N * N * Z - (δ N * Z + N * δ Z) + N * δ Z +
            N * (δ N * Z + N * δ Z)) - N * (N * δ Z) := by noncomm_ring
      rw [hexp, heq1, hNN', sub_zero]
    exact ⟨hNZ, eq_zero_of_alg_mul_eq_zero_of_denseRange hZ hmul0⟩

/-- **Lemma 2.6(1')–(2')** (`main.tex:699-707`): if `δ : Alg 𝒩 →ₗ[ℂ] Alg 𝒩` is derivable at an
injective operator `Z ∈ Alg 𝒩`, then for every idempotent `P ∈ Alg 𝒩` we have
`δ(ZP) = δ(Z)P + Zδ(P)` and `δ(P) = δ(P)P + Pδ(P)`, and for every square-zero `N ∈ Alg 𝒩` we
have `δ(ZN) = δ(Z)N + Zδ(N)` and `δ(N)N + Nδ(N) = 0`. -/
theorem lemma_2_6_injective
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[ℂ] BanachNest.nestAlgebra 𝒩}
    {Z : BanachNest.nestAlgebra 𝒩} (hZ : Function.Injective (Z : X →L[ℂ] X))
    (hδ : IsDerivableAt δ Z) :
    (∀ P : BanachNest.nestAlgebra 𝒩, IsIdempotentElem P →
      δ (Z * P) = δ Z * P + Z * δ P ∧ δ P = δ P * P + P * δ P) ∧
    (∀ N : BanachNest.nestAlgebra 𝒩, N ^ 2 = 0 →
      δ (Z * N) = δ Z * N + Z * δ N ∧ δ N * N + N * δ N = 0) := by
  have hδ1 : δ 1 = 0 := lemma_2_5 (Or.inl hZ) hδ
  refine ⟨fun P hP ↦ ?_, fun N hN ↦ ?_⟩
  · have h1 := injective_idem_eq hδ1 hδ hP omegaMinus omegaPlus
      omegaMinus_add_omegaPlus omegaMinus_mul_omegaPlus
    have h2 := injective_idem_eq hδ1 hδ hP omegaPlus omegaMinus
      (add_comm omegaMinus omegaPlus ▸ omegaMinus_add_omegaPlus)
      (mul_comm omegaMinus omegaPlus ▸ omegaMinus_mul_omegaPlus)
    have hdiff : (omegaPlus - omegaMinus) • (δ Z * P + Z * δ P - δ (Z * P)) = 0 := by
      have hsub := congrArg₂ (· - ·) h2 h1
      rw [sub_zero] at hsub
      calc (omegaPlus - omegaMinus) • (δ Z * P + Z * δ P - δ (Z * P))
          = (-omegaMinus • (Z * δ P) + Z * P * δ P - omegaPlus • δ (Z * P) -
              omegaMinus • (δ Z * P) + δ (Z * P) * P) -
            (-omegaPlus • (Z * δ P) + Z * P * δ P - omegaMinus • δ (Z * P) -
              omegaPlus • (δ Z * P) + δ (Z * P) * P) := by
            simp only [sub_smul, smul_sub, smul_add, neg_smul]
            abel
        _ = 0 := hsub
    have hZP : δ (Z * P) = δ Z * P + Z * δ P := by
      have h0 := (smul_eq_zero.mp hdiff).resolve_left omegaPlus_sub_omegaMinus_ne_zero
      exact (sub_eq_zero.mp h0).symm
    have hmul0 : Z * (δ P * P + P * δ P - δ P) = 0 := by
      rw [hZP] at h1
      have hPP : (δ Z * P + Z * δ P) * P = δ Z * P + Z * (δ P * P) := by
        rw [add_mul, mul_assoc (δ Z) P P, hP.eq, mul_assoc Z (δ P) P]
      rw [hPP] at h1
      simp only [smul_add, mul_assoc] at h1
      have h1' : Z * (P * δ P) + Z * (δ P * P) - (omegaMinus + omegaPlus) • (Z * δ P) +
          (δ Z * P - (omegaMinus + omegaPlus) • (δ Z * P)) = 0 := by
        rw [← h1]
        simp only [add_smul, neg_smul]
        abel
      simp only [omegaMinus_add_omegaPlus, one_smul, sub_self, add_zero] at h1'
      have hexp : Z * (δ P * P + P * δ P - δ P) =
          Z * (P * δ P) + Z * (δ P * P) - Z * δ P := by
        simp only [mul_sub, mul_add]
        abel
      rw [hexp]
      exact h1'
    have hPeq : δ P = δ P * P + P * δ P :=
      (sub_eq_zero.mp (eq_zero_of_alg_mul_eq_zero_of_injective hZ hmul0)).symm
    exact ⟨hZP, hPeq⟩
  · have hNN : N * N = 0 := by simpa [sq] using hN
    have hfac1 : (Z * (1 - N)) * (1 + N) = Z := by
      calc (Z * (1 - N)) * (1 + N) = Z * (1 - N * N) := by noncomm_ring
        _ = Z := by rw [hNN, sub_zero, mul_one]
    have hfac2 : (Z * (1 + N)) * (1 - N) = Z := by
      calc (Z * (1 + N)) * (1 - N) = Z * (1 - N * N) := by noncomm_ring
        _ = Z := by rw [hNN, sub_zero, mul_one]
    have heq1 : δ Z * N - δ (Z * N) - δ (Z * N) * N + Z * δ N - Z * N * δ N = 0 := by
      have h := isDerivableAt_iff.mp hδ (Z * (1 - N)) (1 + N) hfac1
      rw [mul_sub, mul_one, map_sub, map_add, hδ1, zero_add] at h
      exact Eq.trans (by noncomm_ring) (sub_eq_zero.mpr h)
    have heq2 : -δ Z * N + δ (Z * N) - δ (Z * N) * N - Z * δ N - Z * N * δ N = 0 := by
      have h := isDerivableAt_iff.mp hδ (Z * (1 + N)) (1 - N) hfac2
      rw [mul_add, mul_one, map_add, map_sub, hδ1, zero_sub] at h
      exact Eq.trans (by noncomm_ring) (sub_eq_zero.mpr h)
    have h2 : (2 : ℂ) • (δ (Z * N) - δ Z * N - Z * δ N) = 0 := by
      have hsub := congrArg₂ (· - ·) heq2 heq1
      rw [sub_zero] at hsub
      calc (2 : ℂ) • (δ (Z * N) - δ Z * N - Z * δ N)
          = (-δ Z * N + δ (Z * N) - δ (Z * N) * N - Z * δ N - Z * N * δ N) -
            (δ Z * N - δ (Z * N) - δ (Z * N) * N + Z * δ N - Z * N * δ N) := by
            rw [two_smul]
            noncomm_ring
        _ = 0 := hsub
    have hZN : δ (Z * N) = δ Z * N + Z * δ N := by
      have h0 := (smul_eq_zero.mp h2).resolve_left (by norm_num : (2 : ℂ) ≠ 0)
      rw [sub_eq_zero] at h0
      exact (eq_add_of_sub_eq h0).trans (add_comm _ _)
    have hmul0 : Z * (δ N * N + N * δ N) = 0 := by
      rw [hZN] at heq1
      have hNN' : δ Z * (N * N) = 0 := by rw [hNN, mul_zero]
      have hexp : Z * (δ N * N + N * δ N) =
          -(δ Z * N - (δ Z * N + Z * δ N) - (δ Z * N + Z * δ N) * N + Z * δ N -
            Z * N * δ N) - δ Z * (N * N) := by noncomm_ring
      rw [hexp, heq1, hNN', neg_zero, sub_zero]
    exact ⟨hZN, eq_zero_of_alg_mul_eq_zero_of_injective hZ hmul0⟩

/-- Combined idempotent and square-zero consequence (`main.tex:761-763`) of Lemmas 2.5–2.6 for
any linear map derivable at an injective or dense-range operator `Z ∈ Alg 𝒩`. -/
theorem idemNil_of_derivableAt
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[ℂ] BanachNest.nestAlgebra 𝒩}
    {Z : BanachNest.nestAlgebra 𝒩}
    (hZ : Function.Injective (Z : X →L[ℂ] X) ∨ DenseRange (Z : X →L[ℂ] X))
    (hδ : IsDerivableAt δ Z) :
    (∀ P : BanachNest.nestAlgebra 𝒩, IsIdempotentElem P → δ P = δ P * P + P * δ P) ∧
    (∀ N : BanachNest.nestAlgebra 𝒩, N ^ 2 = 0 → δ N * N + N * δ N = 0) := by
  rcases hZ with hZinj | hZdense
  · have h := lemma_2_6_injective hZinj hδ
    exact ⟨fun P hP ↦ (h.1 P hP).2, fun N hN ↦ (h.2 N hN).2⟩
  · have h := lemma_2_6_denseRange hZdense hδ
    exact ⟨fun P hP ↦ (h.1 P hP).2, fun N hN ↦ (h.2 N hN).2⟩

end Lemma26

/-! ### Invertible Factorization Identities (Equations 3.1 and 3.2) -/

section InvertibleIdentities

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {𝒩 : Set (ClosedSubmodule 𝕜 X)}

/-- **Equation (3.1)** (`main.tex:783-784`): if `δ` is derivable at `Z` and `A * B = 1`,
`B * A = 1` in `nestAlgebra 𝒩`, then `δ (B * Z) = B * δ Z - B * δ A * B * Z`. -/
theorem derivable_inv_mul {δ : BanachNest.nestAlgebra 𝒩 →ₗ[𝕜] BanachNest.nestAlgebra 𝒩}
    {Z A B : BanachNest.nestAlgebra 𝒩} (hδ : IsDerivableAt δ Z)
    (hAB : A * B = 1) (hBA : B * A = 1) :
    δ (B * Z) = B * δ Z - B * δ A * B * Z := by
  have hfac : A * (B * Z) = Z := by rw [← mul_assoc, hAB, one_mul]
  have h := isDerivableAt_iff.mp hδ A (B * Z) hfac
  have hm := congrArg (fun u ↦ B * u) h
  rw [mul_add, ← mul_assoc B A (δ (B * Z)), hBA, one_mul] at hm
  calc δ (B * Z)
      = B * δ Z - B * (δ A * (B * Z)) := eq_sub_of_add_eq' hm
    _ = B * δ Z - B * δ A * B * Z := by simp only [mul_assoc]

/-- **Equation (3.2)** (`main.tex:785-786`): if `δ` is derivable at `Z` and `A * B = 1`,
`B * A = 1` in `nestAlgebra 𝒩`, then `δ (Z * B) = δ Z * B - Z * B * δ A * B`. -/
theorem derivable_mul_inv {δ : BanachNest.nestAlgebra 𝒩 →ₗ[𝕜] BanachNest.nestAlgebra 𝒩}
    {Z A B : BanachNest.nestAlgebra 𝒩} (hδ : IsDerivableAt δ Z)
    (hAB : A * B = 1) (hBA : B * A = 1) :
    δ (Z * B) = δ Z * B - Z * B * δ A * B := by
  have hfac : (Z * B) * A = Z := by rw [mul_assoc, hBA, mul_one]
  have h := isDerivableAt_iff.mp hδ (Z * B) A hfac
  have hm := congrArg (fun u ↦ u * B) h
  rw [add_mul, mul_assoc (δ (Z * B)) A B, hAB, mul_one] at hm
  exact eq_sub_of_add_eq hm

end InvertibleIdentities

end Papers.arxiv_1311_5276
