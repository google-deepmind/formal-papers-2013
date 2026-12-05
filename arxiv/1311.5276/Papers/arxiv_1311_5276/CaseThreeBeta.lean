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

public import Papers.arxiv_1311_5276.CaseOneAndTwo
public import Papers.arxiv_1311_5276.ContinuousEndLemmas

/-!
# Continuous-End Scalar Term Vanishing: Section 3 Case 3 (`arXiv:1311.5276v1`)

This module proves Equation (3.8) (`main.tex:1106-1120`) and shows that the scalar functional `β`
from Lemma 2.4 vanishes identically on `(𝒟₁(𝒩) × 𝒟₂(𝒩)) ∩ Alg 𝒩` in both the dense-range
(`main.tex:1192-1237`) and injective (`main.tex:1286-1293`) branches of Section 3, Case 3.

## Main declarations

- `Papers.«arxiv-1311.5276».case_3_eq_3_8`: Equation (3.8), evaluating `f (B x) + C f x` in terms
  of `β x f`.
- `Papers.«arxiv-1311.5276».exists_resolvent_witness`,
  `Papers.«arxiv-1311.5276».not_finiteDimensional_ambient`: non-eigenvector resolvent witness and
  ambient infinite-dimensionality in Case 3.
- `Papers.«arxiv-1311.5276».beta_eq_zero_denseRange`: vanishing of `β` when `Z` has dense range.
- `Papers.«arxiv-1311.5276».beta_eq_zero_injective`: vanishing of `β` when `Z` is injective.

## Source correspondence

Compiled source: `main.tex` (`arXiv:1311.5276v1`).
- Section 3, Case 3, Eq. (3.8) (`main.tex:1106-1120`): `case_3_eq_3_8`.
- Section 3, Claim 3.1, Eqs. (3.10)–(3.13) (`main.tex:1192-1237`): `beta_eq_zero_denseRange`.
- Section 3, Claim 3.2 (`main.tex:1286-1293`): `beta_eq_zero_injective`.
-/

public section

namespace Papers.arxiv_1311_5276

open ContinuousLinearMap
open scoped Ring

section Case3BetaHelpers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {𝒩 : Set (ClosedSubmodule ℂ X)}

/-- **Equation (3.8)** (`main.tex:1106-1120`): for any `x ∈ 𝒟₁(𝒩)` and `f ∈ 𝒟₂(𝒩)` with
`f.smulRight x ∈ Alg 𝒩`, `f (B x) + C f x` equals `0` if `f x ≠ 0` and `-2 * β x f` if `f x = 0`.
-/
theorem case_3_eq_3_8
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[ℂ] BanachNest.nestAlgebra 𝒩}
    (hidem : ∀ P : BanachNest.nestAlgebra 𝒩, IsIdempotentElem P → δ P = δ P * P + P * δ P)
    (hnil : ∀ N : BanachNest.nestAlgebra 𝒩, N ^ 2 = 0 → δ N * N + N * δ N = 0)
    (β : X → StrongDual ℂ X → ℂ)
    (B : BanachNest.leftDenseSubspace 𝒩 →ₗ[ℂ] BanachNest.leftDenseSubspace 𝒩)
    (C : BanachNest.rightAnnihilatorSubspace 𝒩 →ₗ[ℂ] BanachNest.rightAnnihilatorSubspace 𝒩)
    (hβ0 : ∀ (x : X) (f : StrongDual ℂ X),
      x = 0 ∨ f = 0 ∨ f x ≠ 0 ∨ f.smulRight x ∉ BanachNest.nestAlgebra 𝒩 → β x f = 0)
    (hBC : ∀ (x : BanachNest.leftDenseSubspace 𝒩) (f : BanachNest.rightAnnihilatorSubspace 𝒩)
      (hxf : (f : StrongDual ℂ X).smulRight (x : X) ∈ BanachNest.nestAlgebra 𝒩),
      (δ ⟨(f : StrongDual ℂ X).smulRight (x : X), hxf⟩ : X →L[ℂ] X) - β x f • 1 =
        (f : StrongDual ℂ X).smulRight (B x : X) +
          (C f : StrongDual ℂ X).smulRight (x : X))
    (x : BanachNest.leftDenseSubspace 𝒩) (f : BanachNest.rightAnnihilatorSubspace 𝒩)
    (hxf : (f : StrongDual ℂ X).smulRight (x : X) ∈ BanachNest.nestAlgebra 𝒩) :
    ((f : StrongDual ℂ X) (B x : X) + (C f : StrongDual ℂ X) (x : X) =
      if (f : StrongDual ℂ X) (x : X) = 0 then -2 * β x f else 0) := by
  by_cases hx0 : (x : X) = 0
  · have hβ : β (0 : X) (f : StrongDual ℂ X) = 0 := by
      simpa only [hx0] using hβ0 x f (Or.inl hx0)
    have hxsub : x = 0 := Subtype.ext hx0
    rw [hxsub]
    simp only [map_zero, ZeroMemClass.coe_zero, add_zero, ↓reduceIte, hβ, mul_zero]
  · by_cases hf0 : (f : StrongDual ℂ X) = 0
    · have hβ : β (x : X) (0 : StrongDual ℂ X) = 0 := by
        simpa only [hf0] using hβ0 x f (Or.inr (Or.inl hf0))
      have hfsub : f = 0 := Subtype.ext hf0
      rw [hfsub]
      simp only [ZeroMemClass.coe_zero, zero_apply, map_zero, add_zero, ↓reduceIte, hβ, mul_zero]
    · have hsr0 : (f : StrongDual ℂ X).smulRight (x : X) ≠ 0 := fun h ↦ by
        rcases BanachNest.smulRight_eq_zero_iff.mp h with h1 | h2
        · exact hx0 h1
        · exact hf0 h2
      have hδu : (δ ⟨(f : StrongDual ℂ X).smulRight (x : X), hxf⟩ : X →L[ℂ] X) =
          (f : StrongDual ℂ X).smulRight (B x : X) +
            (C f : StrongDual ℂ X).smulRight (x : X) + β x f • 1 :=
        eq_add_of_sub_eq (hBC x f hxf)
      by_cases hfx : (f : StrongDual ℂ X) (x : X) = 0
      · simp only [hfx, ↓reduceIte]
        have hsq : (⟨(f : StrongDual ℂ X).smulRight (x : X), hxf⟩ :
            BanachNest.nestAlgebra 𝒩) ^ 2 = 0 :=
          (sq_eq_zero_nestAlgebra_iff hxf).mpr
            (BanachNest.smulRight_sq_eq_zero_of_apply_eq_zero hfx)
        have hnil_val : (δ ⟨(f : StrongDual ℂ X).smulRight (x : X), hxf⟩ : X →L[ℂ] X) *
              (f : StrongDual ℂ X).smulRight (x : X) +
            (f : StrongDual ℂ X).smulRight (x : X) *
              (δ ⟨(f : StrongDual ℂ X).smulRight (x : X), hxf⟩ : X →L[ℂ] X) = 0 :=
          congrArg Subtype.val (hnil _ hsq)
        rw [hδu] at hnil_val
        simp only [add_mul, mul_add, BanachNest.smulRight_mul_smulRight, hfx, zero_smul, zero_add,
          add_zero, smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at hnil_val
        have hsmul : ((f : StrongDual ℂ X) (B x : X) + (C f : StrongDual ℂ X) (x : X) +
            2 * β x f) • (f : StrongDual ℂ X).smulRight (x : X) = 0 := by
          calc ((f : StrongDual ℂ X) (B x : X) + (C f : StrongDual ℂ X) (x : X) +
                2 * β x f) • (f : StrongDual ℂ X).smulRight (x : X)
              = (C f : StrongDual ℂ X) (x : X) • (f : StrongDual ℂ X).smulRight (x : X) +
                  β x f • (f : StrongDual ℂ X).smulRight (x : X) +
                  ((f : StrongDual ℂ X) (B x : X) • (f : StrongDual ℂ X).smulRight (x : X) +
                    β x f • (f : StrongDual ℂ X).smulRight (x : X)) := by
                rw [two_mul]
                simp only [add_smul]
                abel
            _ = 0 := hnil_val
        have hcoeff := (smul_eq_zero.mp hsmul).resolve_right hsr0
        linear_combination hcoeff
      · simp only [hfx, ↓reduceIte]
        have hβ : β (x : X) (f : StrongDual ℂ X) = 0 := hβ0 x f (Or.inr (Or.inr (Or.inl hfx)))
        let P : BanachNest.nestAlgebra 𝒩 :=
          ((f : StrongDual ℂ X) (x : X))⁻¹ • ⟨(f : StrongDual ℂ X).smulRight (x : X), hxf⟩
        have hP_eq : (P : X →L[ℂ] X) =
            (((f : StrongDual ℂ X) (x : X))⁻¹ • (f : StrongDual ℂ X)).smulRight (x : X) := by
          ext z
          simp [P, smul_smul]
        have hPidem : IsIdempotentElem P := (isIdempotentElem_nestAlgebra_iff P.2).mpr <| by
          rw [hP_eq]
          exact BanachNest.isIdempotentElem_smulRight_of_apply_eq_one
            (by simp [smul_eq_mul, inv_mul_cancel₀ hfx])
        have hPmul : P * δ P * P = 0 := by
          have hl := congrArg (fun u ↦ P * u) (hidem P hPidem)
          rw [mul_add, ← mul_assoc P P (δ P), hPidem.eq] at hl
          have hl' : P * δ P * P + P * δ P = 0 + P * δ P := by
            rw [zero_add, mul_assoc P (δ P) P]
            exact hl.symm
          exact add_right_cancel hl'
        have huP : (⟨(f : StrongDual ℂ X).smulRight (x : X), hxf⟩ :
            BanachNest.nestAlgebra 𝒩) = (f : StrongDual ℂ X) (x : X) • P := by
          ext1
          change (f : StrongDual ℂ X).smulRight (x : X) =
            (f : StrongDual ℂ X) (x : X) • (((f : StrongDual ℂ X) (x : X))⁻¹ •
              (f : StrongDual ℂ X).smulRight (x : X))
          rw [smul_smul, mul_inv_cancel₀ hfx, one_smul]
        have htrip : (f : StrongDual ℂ X).smulRight (x : X) *
            (δ ⟨(f : StrongDual ℂ X).smulRight (x : X), hxf⟩ : X →L[ℂ] X) *
            (f : StrongDual ℂ X).smulRight (x : X) = 0 := by
          have hu_eq : (⟨(f : StrongDual ℂ X).smulRight (x : X), hxf⟩ :
              BanachNest.nestAlgebra 𝒩) * δ ⟨(f : StrongDual ℂ X).smulRight (x : X), hxf⟩ *
              ⟨(f : StrongDual ℂ X).smulRight (x : X), hxf⟩ = 0 := by
            rw [huP, map_smul]
            simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hPmul, smul_zero]
          exact congrArg Subtype.val hu_eq
        rw [hδu, hβ, zero_smul, add_zero] at htrip
        simp only [mul_add, add_mul, BanachNest.smulRight_mul_smulRight, smul_mul_assoc,
          smul_smul] at htrip
        have hsmul : ((f : StrongDual ℂ X) (x : X) *
            ((f : StrongDual ℂ X) (B x : X) + (C f : StrongDual ℂ X) (x : X))) •
            (f : StrongDual ℂ X).smulRight (x : X) = 0 := by
          calc ((f : StrongDual ℂ X) (x : X) *
                ((f : StrongDual ℂ X) (B x : X) + (C f : StrongDual ℂ X) (x : X))) •
                (f : StrongDual ℂ X).smulRight (x : X)
              = ((f : StrongDual ℂ X) (B x : X) * (f : StrongDual ℂ X) (x : X)) •
                  (f : StrongDual ℂ X).smulRight (x : X) +
                ((f : StrongDual ℂ X) (x : X) * (C f : StrongDual ℂ X) (x : X)) •
                  (f : StrongDual ℂ X).smulRight (x : X) := by
                rw [mul_add, add_smul, mul_comm ((f : StrongDual ℂ X) (x : X))
                  ((f : StrongDual ℂ X) (B x : X))]
            _ = 0 := htrip
        have hcoeff := (smul_eq_zero.mp hsmul).resolve_right hsr0
        exact (mul_eq_zero.mp hcoeff).resolve_left hfx

private lemma exists_mem_nestAlgebra_not_mem_span (h𝒩 : BanachNest.IsNest 𝒩)
    (hsucc : BanachNest.succSubspace 𝒩 ⊥ = ⊥) {x : X} (hx0 : x ≠ 0) :
    ∃ T ∈ BanachNest.nestAlgebra 𝒩, T x ∉ Submodule.span ℂ {x} := by
  have hsupp_bot : ⊥ < BanachNest.suppSubspace 𝒩 x :=
    bot_lt_iff_ne_bot.mpr (mt (h𝒩.suppSubspace_eq_bot_iff).mp hx0)
  obtain ⟨K, hK, hKbot, hKlt⟩ :=
    h𝒩.exists_between_of_succSubspace_eq_bot hsucc (h𝒩.suppSubspace_mem x) hsupp_bot
  have hy_ex : ∃ y ∈ K, y ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hKbot.ne' (le_bot_iff.mp fun y hy ↦ ClosedSubmodule.mem_bot.mpr (hnone y hy))
  obtain ⟨y, hyK, hy0⟩ := hy_ex
  have hxK : x ∉ K := fun hmem ↦ not_le_of_gt hKlt (BanachNest.suppSubspace_le_of_mem hK hmem)
  have hy_span : y ∉ Submodule.span ℂ {x} := by
    intro hmem
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hc0 : c ≠ 0 := fun h0 ↦ hy0 (by rw [← hc, h0, zero_smul])
    exact hxK (by rw [← inv_smul_smul₀ hc0 x, hc]; exact K.smul_mem c⁻¹ hyK)
  obtain ⟨h, hhK, hhx⟩ := BanachNest.exists_mem_dualAnnihilator_apply_eq_one hxK
  refine ⟨h.smulRight y, BanachNest.smulRight_mem_nestAlgebra_of_mem_dualAnnihilator h𝒩 hK hyK hhK,
    ?_⟩
  simpa [smulRight_apply, hhx] using hy_span

private lemma resolvent_apply_not_mem_span {T : X →L[ℂ] X} {x : X}
    (hx0 : x ≠ 0) (hTx : T x ∉ Submodule.span ℂ {x}) {μ : ℂ} (hTμ : ‖T‖ < ‖μ‖)
    [CompleteSpace X] :
    (μ • (1 : X →L[ℂ] X) - T)⁻¹ʳ x ∉ Submodule.span ℂ {x} := by
  let R_op : X →L[ℂ] X := μ • (1 : X →L[ℂ] X) - T
  let W_op : X →L[ℂ] X := R_op⁻¹ʳ
  have hRW : R_op * W_op = 1 := Ring.mul_inverse_cancel R_op
    (BanachNest.isUnit_smul_one_sub_of_norm_lt hTμ)
  intro hmem
  rw [Submodule.mem_span_singleton] at hmem
  obtain ⟨a, ha⟩ := hmem
  have hRWx : R_op (W_op x) = x := by
    simpa [mul_apply_eq_comp] using DFunLike.congr_fun hRW x
  rw [← ha, map_smul] at hRWx
  have hRx : R_op x = μ • x - T x := by simp [R_op, sub_apply, smul_apply]
  rw [hRx, smul_sub, smul_smul] at hRWx
  have ha0 : a = 0 := by
    by_contra hnz
    apply hTx
    rw [Submodule.mem_span_singleton]
    refine ⟨a⁻¹ * (a * μ - 1), ?_⟩
    have hlin : a • T x = (a * μ - 1) • x := by
      have h1 : (a * μ) • x - a • T x = x := hRWx
      calc a • T x = (a * μ) • x - ((a * μ) • x - a • T x) := by abel
        _ = (a * μ) • x - x := by rw [h1]
        _ = (a * μ - 1) • x := by rw [sub_smul, one_smul]
    calc (a⁻¹ * (a * μ - 1)) • x = a⁻¹ • ((a * μ - 1) • x) := by rw [mul_smul]
      _ = a⁻¹ • (a • T x) := by rw [← hlin]
      _ = T x := inv_smul_smul₀ hnz (T x)
  simp only [ha0, zero_mul, zero_smul, sub_zero] at hRWx
  exact hx0 hRWx.symm

private lemma eq_zero_of_linear_add_sq {M : Type*} [AddCommGroup M] [Module ℂ M]
    {E₁ E₂ : M} (h1 : (1 : ℂ) • E₁ + (1 : ℂ) ^ 2 • E₂ = 0)
    (h2 : (2⁻¹ : ℂ) • E₁ + (2⁻¹ : ℂ) ^ 2 • E₂ = 0) : E₂ = 0 := by
  have hcomb : (2⁻¹ : ℂ) • E₂ = 0 := by
    calc (2⁻¹ : ℂ) • E₂
        = ((1 : ℂ) • E₁ + (1 : ℂ) ^ 2 • E₂) -
            (2 : ℂ) • ((2⁻¹ : ℂ) • E₁ + (2⁻¹ : ℂ) ^ 2 • E₂) := by
          simp only [smul_add, smul_smul, one_pow, one_smul]
          rw [show (2 : ℂ) * 2⁻¹ = 1 by norm_num, one_smul,
            show (2 : ℂ) * (2⁻¹ ^ 2) = 2⁻¹ by norm_num]
          module
      _ = 0 := by rw [h1, h2, smul_zero, sub_zero]
  exact (smul_eq_zero.mp hcomb).resolve_left (by norm_num)

private lemma sum_smulRight_seven
    (g₀ g₁ g₂ g₃ g₄ g₅ g₆ : StrongDual ℂ X) (u₀ u₁ u₂ u₃ u₄ u₅ u₆ : X) :
    ∑ i ∈ (Finset.univ : Finset (Fin 7)),
        (![g₀, g₁, g₂, g₃, g₄, g₅, g₆] i).smulRight (![u₀, u₁, u₂, u₃, u₄, u₅, u₆] i) =
      g₀.smulRight u₀ + g₁.smulRight u₁ + g₂.smulRight u₂ + g₃.smulRight u₃ +
        g₄.smulRight u₄ + g₅.smulRight u₅ + g₆.smulRight u₆ := by
  rw [Fin.sum_univ_seven]
  rfl

private lemma sum_smulRight_eight
    (g₀ g₁ g₂ g₃ g₄ g₅ g₆ g₇ : StrongDual ℂ X) (u₀ u₁ u₂ u₃ u₄ u₅ u₆ u₇ : X) :
    ∑ i ∈ (Finset.univ : Finset (Fin 8)),
        (![g₀, g₁, g₂, g₃, g₄, g₅, g₆, g₇] i).smulRight
          (![u₀, u₁, u₂, u₃, u₄, u₅, u₆, u₇] i) =
      g₀.smulRight u₀ + g₁.smulRight u₁ + g₂.smulRight u₂ + g₃.smulRight u₃ +
        g₄.smulRight u₄ + g₅.smulRight u₅ + g₆.smulRight u₆ + g₇.smulRight u₇ := by
  rw [Fin.sum_univ_eight]
  rfl

private lemma mem_span_singleton_of_smulRight_add_eq_zero
    {g₁ g₂ : StrongDual ℂ X} {y₁ y₂ : X} (hg₁ : g₁ ≠ 0)
    (heq : g₁.smulRight y₁ + g₂.smulRight y₂ = 0) :
    y₁ ∈ Submodule.span ℂ {y₂} := by
  obtain ⟨z, hz⟩ := ContinuousLinearMap.exists_ne_zero hg₁
  have hev := DFunLike.congr_fun heq z
  simp only [add_apply, smulRight_apply, zero_apply] at hev
  rw [Submodule.mem_span_singleton]
  refine ⟨-(g₁ z)⁻¹ * g₂ z, ?_⟩
  have h1 := eq_neg_of_add_eq_zero_left hev
  calc (-(g₁ z)⁻¹ * g₂ z) • y₂ = (g₁ z)⁻¹ • (-(g₂ z • y₂)) := by
        rw [neg_mul, neg_smul, mul_smul, smul_neg]
    _ = (g₁ z)⁻¹ • (g₁ z • y₁) := by rw [← h1]
    _ = y₁ := inv_smul_smul₀ hz y₁

/-- Non-eigenvector resolvent witness in Case 3: produces `T₀ ∈ Alg 𝒩`, `μ₀, t : ℂ` with
`‖T₀‖ + ‖t • x₀‖ * ‖f₀‖ < ‖μ₀‖`, `(μ₀ • 1 - T₀)⁻¹ʳ (t • x₀) ∉ span {t • x₀}`, surjectivity of
the resolvent, and nonvanishing of `(precomp ℂ W_op) f₀`. -/
lemma exists_resolvent_witness [CompleteSpace X]
    (h𝒩 : BanachNest.IsNest 𝒩) (hsucc : BanachNest.succSubspace 𝒩 ⊥ = ⊥)
    {x₀ : X} (hx₀0 : x₀ ≠ 0) (f₀ : StrongDual ℂ X) (hf₀0 : f₀ ≠ 0) :
    ∃ (T₀ : BanachNest.nestAlgebra 𝒩) (μ₀ t : ℂ),
      t ≠ 0 ∧ ‖(T₀ : X →L[ℂ] X)‖ < ‖μ₀‖ ∧
      ‖(T₀ : X →L[ℂ] X)‖ + ‖t • x₀‖ * ‖f₀‖ < ‖μ₀‖ ∧
      ((μ₀ • (1 : X →L[ℂ] X) - (T₀ : X →L[ℂ] X))⁻¹ʳ : X →L[ℂ] X) (t • x₀) ∉
        Submodule.span ℂ {t • x₀} ∧
      Function.Surjective (((μ₀ • (1 : X →L[ℂ] X) - (T₀ : X →L[ℂ] X))⁻¹ʳ : X →L[ℂ] X)) ∧
      (precomp ℂ ((μ₀ • (1 : X →L[ℂ] X) - (T₀ : X →L[ℂ] X))⁻¹ʳ : X →L[ℂ] X) :
        StrongDual ℂ X →L[ℂ] StrongDual ℂ X) f₀ ≠ 0 := by
  obtain ⟨T₀_op, hT₀_mem, hT₀x₀⟩ := exists_mem_nestAlgebra_not_mem_span h𝒩 hsucc hx₀0
  let T₀ : BanachNest.nestAlgebra 𝒩 := ⟨T₀_op, hT₀_mem⟩
  let μ₀ : ℂ := ((‖(T₀ : X →L[ℂ] X)‖ + 1 : ℝ) : ℂ)
  have hT₀μ : ‖(T₀ : X →L[ℂ] X)‖ < ‖μ₀‖ := by
    have hpos : 0 ≤ ‖(T₀ : X →L[ℂ] X)‖ + 1 := by positivity
    dsimp only [μ₀]
    rw [Complex.norm_real, Real.norm_of_nonneg hpos]
    linarith
  obtain ⟨ht0, hμ⟩ := small_nonzero_left hT₀μ x₀ f₀
  let t : ℂ := ((‖μ₀‖ - ‖(T₀ : X →L[ℂ] X)‖) / (2 * (‖x₀‖ * ‖f₀‖ + 1)) : ℝ)
  change t ≠ 0 at ht0
  change ‖(T₀ : X →L[ℂ] X)‖ + ‖t • x₀‖ * ‖f₀‖ < ‖μ₀‖ at hμ
  let R_op : X →L[ℂ] X := μ₀ • (1 : X →L[ℂ] X) - (T₀ : X →L[ℂ] X)
  let W_op : X →L[ℂ] X := R_op⁻¹ʳ
  have hunit : IsUnit R_op := BanachNest.isUnit_smul_one_sub_of_norm_lt hT₀μ
  have hWR : W_op * R_op = 1 := Ring.inverse_mul_cancel R_op hunit
  have hnot_span0 : W_op x₀ ∉ Submodule.span ℂ {x₀} :=
    resolvent_apply_not_mem_span hx₀0 hT₀x₀ hT₀μ
  have hnot_span : W_op (t • x₀) ∉ Submodule.span ℂ {t • x₀} := by
    intro hmem
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨a, ha⟩ := hmem
    apply hnot_span0
    rw [Submodule.mem_span_singleton]
    refine ⟨a, ?_⟩
    rw [map_smul, smul_comm a t x₀] at ha
    exact smul_right_injective X ht0 ha
  have hsurj : Function.Surjective W_op := fun z ↦ ⟨R_op z, by
    simpa [mul_apply_eq_comp] using DFunLike.congr_fun hWR z⟩
  have hpre0 : (precomp ℂ W_op : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) f₀ ≠ 0 := by
    intro h0
    apply hf₀0
    ext z
    obtain ⟨y, hy⟩ := hsurj z
    have hev := DFunLike.congr_fun h0 y
    simpa [hy] using hev
  exact ⟨T₀, μ₀, t, ht0, hT₀μ, hμ, hnot_span, hsurj, hpre0⟩

/-- In Case 3 (`dim X ≥ 2` and `{0}₊ = {0}`), `X` is infinite-dimensional. -/
lemma not_finiteDimensional_ambient (h𝒩 : BanachNest.IsNest 𝒩)
    (hdim : 2 ≤ Module.rank ℂ X) (hsucc : BanachNest.succSubspace 𝒩 ⊥ = ⊥) :
    ¬ FiniteDimensional ℂ X := by
  have _ : Nontrivial X := nontrivial_of_two_le_rank hdim
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hbot : (⊥ : ClosedSubmodule ℂ X) < ⊤ := lt_of_le_of_ne bot_le fun h ↦
    hx (ClosedSubmodule.mem_bot.mp (by rw [h]; trivial))
  have hnt := not_finiteDimensional_of_bot_lt h𝒩 hsucc h𝒩.top_mem hbot
  intro hfin
  exact hnt (Submodule.finiteDimensional_of_le le_top)

/-- Vanishing of `β` in Section 3, Claim 3.1 (`main.tex:1192-1237`) when `Z` has dense range. -/
theorem beta_eq_zero_denseRange [CompleteSpace X]
    (h𝒩 : BanachNest.IsNest 𝒩) (hdim : 2 ≤ Module.rank ℂ X)
    (hsucc : BanachNest.succSubspace 𝒩 ⊥ = ⊥)
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[ℂ] BanachNest.nestAlgebra 𝒩}
    {Z : BanachNest.nestAlgebra 𝒩} (hZ : DenseRange (Z : X →L[ℂ] X))
    (hδ : IsDerivableAt δ Z)
    (hidem : ∀ P : BanachNest.nestAlgebra 𝒩, IsIdempotentElem P → δ P = δ P * P + P * δ P)
    (hnil : ∀ N : BanachNest.nestAlgebra 𝒩, N ^ 2 = 0 → δ N * N + N * δ N = 0)
    (β : X → StrongDual ℂ X → ℂ)
    (B : BanachNest.leftDenseSubspace 𝒩 →ₗ[ℂ] BanachNest.leftDenseSubspace 𝒩)
    (C : BanachNest.rightAnnihilatorSubspace 𝒩 →ₗ[ℂ] BanachNest.rightAnnihilatorSubspace 𝒩)
    (hβ_smulLeft : ∀ (c : ℂ) (x : X) (f : StrongDual ℂ X),
      f.smulRight x ∈ BanachNest.nestAlgebra 𝒩 → β (c • x) f = c * β x f)
    (hβ0 : ∀ (x : X) (f : StrongDual ℂ X),
      x = 0 ∨ f = 0 ∨ f x ≠ 0 ∨ f.smulRight x ∉ BanachNest.nestAlgebra 𝒩 → β x f = 0)
    (hBC : ∀ (x : BanachNest.leftDenseSubspace 𝒩) (f : BanachNest.rightAnnihilatorSubspace 𝒩)
      (hxf : (f : StrongDual ℂ X).smulRight (x : X) ∈ BanachNest.nestAlgebra 𝒩),
      (δ ⟨(f : StrongDual ℂ X).smulRight (x : X), hxf⟩ : X →L[ℂ] X) - β x f • 1 =
        (f : StrongDual ℂ X).smulRight (B x : X) + (C f : StrongDual ℂ X).smulRight (x : X))
    (x₀ : BanachNest.leftDenseSubspace 𝒩) (f₀ : BanachNest.rightAnnihilatorSubspace 𝒩)
    (hxf : (f₀ : StrongDual ℂ X).smulRight (x₀ : X) ∈ BanachNest.nestAlgebra 𝒩) :
    β (x₀ : X) (f₀ : StrongDual ℂ X) = 0 := by
  by_cases hx₀0 : (x₀ : X) = 0
  · exact hβ0 _ _ (Or.inl hx₀0)
  · by_cases hf₀0 : (f₀ : StrongDual ℂ X) = 0
    · exact hβ0 _ _ (Or.inr (Or.inl hf₀0))
    · by_cases hf₀x₀ : (f₀ : StrongDual ℂ X) (x₀ : X) = 0
      · obtain ⟨T₀, μ₀, t, ht0, hT₀μ, hμ, hnot_span, hsurj, hWf₀0⟩ :=
          exists_resolvent_witness h𝒩 hsucc hx₀0 (f₀ : StrongDual ℂ X) hf₀0
        let R_op : X →L[ℂ] X := μ₀ • (1 : X →L[ℂ] X) - (T₀ : X →L[ℂ] X)
        let W_op : X →L[ℂ] X := R_op⁻¹ʳ
        let W : BanachNest.nestAlgebra 𝒩 :=
          ⟨W_op, BanachNest.inv_smul_one_sub_mem_nestAlgebra T₀.2 hT₀μ⟩
        let tx : X := t • (x₀ : X)
        let txE : BanachNest.leftDenseSubspace 𝒩 := t • x₀
        have hu₁_mem : (f₀ : StrongDual ℂ X).smulRight tx ∈ BanachNest.nestAlgebra 𝒩 := by
          rw [show (f₀ : StrongDual ℂ X).smulRight tx =
            t • (f₀ : StrongDual ℂ X).smulRight (x₀ : X) by ext z; simp [tx, smul_smul, mul_comm]]
          exact (BanachNest.nestAlgebra 𝒩).smul_mem hxf t
        let u₁ : BanachNest.nestAlgebra 𝒩 := ⟨(f₀ : StrongDual ℂ X).smulRight tx, hu₁_mem⟩
        let v₁ : BanachNest.nestAlgebra 𝒩 := W * u₁ * W
        let Wf₀_clm : StrongDual ℂ X := precomp ℂ W_op (f₀ : StrongDual ℂ X)
        let Wf₀ : BanachNest.rightAnnihilatorSubspace 𝒩 :=
          ⟨Wf₀_clm, BanachNest.precomp_mem_rightAnnihilatorSubspace_of_mem_nestAlgebra
            h𝒩 W.2 f₀.2⟩
        let Wtx : BanachNest.leftDenseSubspace 𝒩 :=
          ⟨W_op tx, BanachNest.map_mem_leftDenseSubspace_of_mem_nestAlgebra W.2 txE.2⟩
        have hv₁_eq : (v₁ : X →L[ℂ] X) = Wf₀_clm.smulRight (W_op tx) := by
          change W_op * (f₀ : StrongDual ℂ X).smulRight tx * W_op = _
          rw [comp_smulRight, smulRight_comp]
        have hv₁_mem : Wf₀_clm.smulRight (W_op tx) ∈ BanachNest.nestAlgebra 𝒩 :=
          hv₁_eq ▸ v₁.2
        let α : ℂ := (f₀ : StrongDual ℂ X) (W_op tx)
        let DT : X →L[ℂ] X := (δ T₀ : X →L[ℂ] X)
        let Du₁ : X →L[ℂ] X := (δ u₁ : X →L[ℂ] X)
        let Dv₁ : X →L[ℂ] X := (δ v₁ : X →L[ℂ] X)
        let E₁ : X →L[ℂ] X := -DT * (v₁ : X →L[ℂ] X) - Du₁ * W_op + R_op * Dv₁ -
          (u₁ : X →L[ℂ] X) * W_op * DT * W_op
        let E₂ : X →L[ℂ] X := α • (Du₁ * W_op) - Du₁ * (v₁ : X →L[ℂ] X) +
          α • ((u₁ : X →L[ℂ] X) * W_op * DT * W_op) - (u₁ : X →L[ℂ] X) * Dv₁
        have hparam : ∀ s : ℂ, ‖s‖ ≤ 1 → s • E₁ + s ^ 2 • E₂ = 0 := fun s hs ↦ by
          have hμs : ‖(T₀ : X →L[ℂ] X)‖ + ‖s • tx‖ * ‖(f₀ : StrongDual ℂ X)‖ < ‖μ₀‖ := by
            calc ‖(T₀ : X →L[ℂ] X)‖ + ‖s • tx‖ * ‖(f₀ : StrongDual ℂ X)‖
                = ‖(T₀ : X →L[ℂ] X)‖ + (‖s‖ * ‖tx‖) * ‖(f₀ : StrongDual ℂ X)‖ := by rw [norm_smul]
              _ ≤ ‖(T₀ : X →L[ℂ] X)‖ + (1 * ‖tx‖) * ‖(f₀ : StrongDual ℂ X)‖ := by gcongr
              _ < ‖μ₀‖ := by simpa only [one_mul] using hμ
          have hus_mem : (f₀ : StrongDual ℂ X).smulRight (s • tx) ∈ BanachNest.nestAlgebra 𝒩 := by
            rw [show (f₀ : StrongDual ℂ X).smulRight (s • tx) =
              s • (u₁ : X →L[ℂ] X) by ext z; simp [u₁, smul_smul, mul_comm]]
            exact (BanachNest.nestAlgebra 𝒩).smul_mem u₁.2 s
          have hcan := denseRange_resolvent_cancel hZ hδ T₀ hus_mem hμs
          dsimp only at hcan
          have hus_eq : (⟨(f₀ : StrongDual ℂ X).smulRight (s • tx), hus_mem⟩ :
              BanachNest.nestAlgebra 𝒩) = s • u₁ :=
            Subtype.ext (by ext z; simp [u₁, smul_smul, mul_comm])
          have hvs_eq : W * (s • u₁) * W = s • v₁ := by
            change W * (s • u₁) * W = s • (W * u₁ * W)
            rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
          have h1_ne : 1 - (f₀ : StrongDual ℂ X) (W_op (s • tx)) ≠ 0 :=
            (smul_one_sub_smulRight_inv_spec T₀.2 hus_mem hμs).2.1
          have hfWs : (f₀ : StrongDual ℂ X) (W_op (s • tx)) = s * α := by
            simp only [map_smul, smul_eq_mul, α]
          rw [hus_eq, hvs_eq, hfWs] at hcan
          have hcs : (1 - s * α) * (1 - s * α)⁻¹ = 1 :=
            mul_inv_cancel₀ (hfWs ▸ h1_ne)
          have hscal := congrArg (fun M : X →L[ℂ] X ↦ (1 - s * α) • M) hcan
          rw [smul_zero] at hscal
          have hdu_s : ((δ (s • u₁) : BanachNest.nestAlgebra 𝒩) : X →L[ℂ] X) = s • Du₁ := by
            rw [map_smul]; rfl
          have hdv_s : ((δ (s • v₁) : BanachNest.nestAlgebra 𝒩) : X →L[ℂ] X) = s • Dv₁ := by
            rw [map_smul]; rfl
          have hu_s : (f₀ : StrongDual ℂ X).smulRight (s • tx) = s • (u₁ : X →L[ℂ] X) := by
            ext z; simp [u₁, smul_smul, mul_comm]
          have hv_s : ((s • v₁ : BanachNest.nestAlgebra 𝒩) : X →L[ℂ] X) = s • (v₁ : X →L[ℂ] X) :=
            rfl
          rw [hdu_s, hdv_s, hu_s, hv_s] at hscal
          let c_s : ℂ := (1 - s * α)⁻¹
          change (1 - s * α) • (-(c_s • DT * (s • (v₁ : X →L[ℂ] X))) - (s • Du₁) * W_op -
            c_s • (s • Du₁) * (s • (v₁ : X →L[ℂ] X)) + c_s • R_op * (s • Dv₁) -
            (s • (u₁ : X →L[ℂ] X)) * W_op * DT * W_op -
            c_s • (s • (u₁ : X →L[ℂ] X)) * (s • Dv₁)) = 0 at hscal
          have hc1 : (1 - s * α) * (s * c_s) = s := by
            calc (1 - s * α) * (s * c_s) = s * ((1 - s * α) * c_s) := by ring
              _ = s := by rw [hcs, mul_one]
          have hc2 : (1 - s * α) * (s * (c_s * s)) = s ^ 2 := by
            calc (1 - s * α) * (s * (c_s * s)) = s ^ 2 * ((1 - s * α) * c_s) := by ring
              _ = s ^ 2 := by rw [hcs, mul_one]
          have hma : (1 - s * α) * s = s - s ^ 2 * α := by ring
          simp only [smul_sub, smul_add, smul_neg, smul_mul_assoc, mul_smul_comm] at hscal
          simp only [smul_smul, hc1, hc2, hma, sub_smul] at hscal
          rw [← hscal]
          dsimp only [E₁, E₂]
          simp only [smul_sub, smul_add, smul_neg, neg_mul, smul_smul]
          module
        have hE₂ : E₂ = 0 := eq_zero_of_linear_add_sq
          (hparam 1 (by simp)) (hparam (2⁻¹ : ℂ) (by norm_num))
        have hDu₁_val : Du₁ = (f₀ : StrongDual ℂ X).smulRight (B txE : X) +
            (C f₀ : StrongDual ℂ X).smulRight tx + β tx (f₀ : StrongDual ℂ X) • 1 :=
          eq_add_of_sub_eq (hBC txE f₀ hu₁_mem)
        have hDv₁_val : Dv₁ = Wf₀_clm.smulRight (B Wtx : X) +
            (C Wf₀ : StrongDual ℂ X).smulRight (W_op tx) + β (W_op tx) Wf₀_clm • 1 := by
          have hv_sub : v₁ = ⟨Wf₀_clm.smulRight (W_op tx), hv₁_mem⟩ := Subtype.ext hv₁_eq
          have h := hBC Wtx Wf₀ hv₁_mem
          rw [← hv_sub] at h
          exact eq_add_of_sub_eq h
        have hW_u₁_mem : (f₀ : StrongDual ℂ X).smulRight (W_op tx) ∈ BanachNest.nestAlgebra 𝒩 := by
          rw [← comp_smulRight]
          exact mul_mem W.2 u₁.2
        have hβ1 : α * β tx (f₀ : StrongDual ℂ X) = 0 := by
          have heq_W : (α * β tx (f₀ : StrongDual ℂ X)) • W_op =
              (-α) • Wf₀_clm.smulRight (B txE : X) +
              (-α) • (precomp ℂ W_op (C f₀ : StrongDual ℂ X)).smulRight tx +
              Wf₀_clm.smulRight (α • (B txE : X) + (C f₀ : StrongDual ℂ X) (W_op tx) • tx) +
              (β tx (f₀ : StrongDual ℂ X) • Wf₀_clm).smulRight (W_op tx) +
              (-α) • (precomp ℂ (W_op * DT * W_op) (f₀ : StrongDual ℂ X)).smulRight tx +
              ((f₀ : StrongDual ℂ X) (B Wtx : X)) • Wf₀_clm.smulRight tx +
              α • (C Wf₀ : StrongDual ℂ X).smulRight tx +
              (β (W_op tx) Wf₀_clm • (f₀ : StrongDual ℂ X)).smulRight tx := by
            have hDuW : Du₁ * W_op = Wf₀_clm.smulRight (B txE : X) +
                (precomp ℂ W_op (C f₀ : StrongDual ℂ X)).smulRight tx +
                β tx (f₀ : StrongDual ℂ X) • W_op := by
              rw [hDu₁_val, add_mul, add_mul, smulRight_comp, smulRight_comp, smul_mul_assoc,
                one_mul]
            have hDuv : Du₁ * (v₁ : X →L[ℂ] X) =
                Wf₀_clm.smulRight (α • (B txE : X) + (C f₀ : StrongDual ℂ X) (W_op tx) • tx) +
                (β tx (f₀ : StrongDual ℂ X) • Wf₀_clm).smulRight (W_op tx) := by
              rw [hv₁_eq, hDu₁_val, add_mul, add_mul, BanachNest.smulRight_mul_smulRight,
                BanachNest.smulRight_mul_smulRight, smul_mul_assoc, one_mul]
              ext z
              simp only [add_apply, smul_apply, smulRight_apply, smul_eq_mul, smul_add, smul_smul]
              have hα' : (f₀ : StrongDual ℂ X) (W_op tx) = α := rfl
              rw [hα']
              module
            have huWD : (u₁ : X →L[ℂ] X) * W_op * DT * W_op =
                (precomp ℂ (W_op * DT * W_op) (f₀ : StrongDual ℂ X)).smulRight tx := by
              change (f₀ : StrongDual ℂ X).smulRight tx * W_op * DT * W_op = _
              rw [mul_assoc _ W_op DT, mul_assoc _ (W_op * DT) W_op, smulRight_comp]
            have huDv : (u₁ : X →L[ℂ] X) * Dv₁ =
                ((f₀ : StrongDual ℂ X) (B Wtx : X)) • Wf₀_clm.smulRight tx +
                α • (C Wf₀ : StrongDual ℂ X).smulRight tx +
                (β (W_op tx) Wf₀_clm • (f₀ : StrongDual ℂ X)).smulRight tx := by
              change (f₀ : StrongDual ℂ X).smulRight tx * Dv₁ = _
              rw [hDv₁_val, mul_add, mul_add, BanachNest.smulRight_mul_smulRight,
                BanachNest.smulRight_mul_smulRight, mul_smul_comm, mul_one]
              ext z
              simp only [add_apply, smul_apply, smulRight_apply, smul_eq_mul, smul_smul]
              have hα' : (f₀ : StrongDual ℂ X) (W_op tx) = α := rfl
              rw [hα']
            have hE_eq : (α * β tx (f₀ : StrongDual ℂ X)) • W_op -
                ((-α) • Wf₀_clm.smulRight (B txE : X) +
                  (-α) • (precomp ℂ W_op (C f₀ : StrongDual ℂ X)).smulRight tx +
                  Wf₀_clm.smulRight (α • (B txE : X) + (C f₀ : StrongDual ℂ X) (W_op tx) • tx) +
                  (β tx (f₀ : StrongDual ℂ X) • Wf₀_clm).smulRight (W_op tx) +
                  (-α) • (precomp ℂ (W_op * DT * W_op) (f₀ : StrongDual ℂ X)).smulRight tx +
                  ((f₀ : StrongDual ℂ X) (B Wtx : X)) • Wf₀_clm.smulRight tx +
                  α • (C Wf₀ : StrongDual ℂ X).smulRight tx +
                  (β (W_op tx) Wf₀_clm • (f₀ : StrongDual ℂ X)).smulRight tx) = E₂ := by
              dsimp only [E₂]
              rw [hDuW, hDuv, huWD, huDv]
              ext z
              simp only [sub_apply, add_apply, smul_apply, smulRight_apply, smul_eq_mul, smul_add,
                smul_smul]
              module
            rw [hE₂] at hE_eq
            exact sub_eq_zero.mp hE_eq
          let u_arr : Fin 8 → X := ![(B txE : X), tx, α • (B txE : X) +
            (C f₀ : StrongDual ℂ X) (W_op tx) • tx, W_op tx, tx, tx, tx, tx]
          let g_arr : Fin 8 → StrongDual ℂ X := ![(-α) • Wf₀_clm,
            (-α) • precomp ℂ W_op (C f₀ : StrongDual ℂ X), Wf₀_clm,
            β tx (f₀ : StrongDual ℂ X) • Wf₀_clm,
            (-α) • precomp ℂ (W_op * DT * W_op) (f₀ : StrongDual ℂ X),
            ((f₀ : StrongDual ℂ X) (B Wtx : X)) • Wf₀_clm, α • (C Wf₀ : StrongDual ℂ X),
            β (W_op tx) Wf₀_clm • (f₀ : StrongDual ℂ X)]
          refine coeff_eq_zero_of_smul_eq_finset_sum_smulRight
            (not_finiteDimensional_ambient h𝒩 hdim hsucc) hsurj Finset.univ u_arr g_arr ?_
          rw [heq_W, sum_smulRight_eight]
          ext z
          simp only [add_apply, smul_apply, smulRight_apply, smul_eq_mul, smul_add, smul_smul]
        have hβtx0 : β tx (f₀ : StrongDual ℂ X) = 0 := by
          by_cases hα0 : α = 0
          · have h38 := case_3_eq_3_8 hidem hnil β B C hβ0 hBC Wtx f₀ hW_u₁_mem
            change (f₀ : StrongDual ℂ X) (B Wtx : X) + (C f₀ : StrongDual ℂ X) (W_op tx) =
              if α = 0 then -2 * β (W_op tx) (f₀ : StrongDual ℂ X) else 0 at h38
            simp only [hα0, ↓reduceIte] at h38
            have hE_simp : (β tx (f₀ : StrongDual ℂ X) • Wf₀_clm).smulRight (W_op tx) +
                ((-2 * β (W_op tx) (f₀ : StrongDual ℂ X)) • Wf₀_clm +
                  β (W_op tx) Wf₀_clm • (f₀ : StrongDual ℂ X)).smulRight tx = 0 := by
              have hDuv : Du₁ * (v₁ : X →L[ℂ] X) =
                  ((C f₀ : StrongDual ℂ X) (W_op tx)) • Wf₀_clm.smulRight tx +
                  (β tx (f₀ : StrongDual ℂ X) • Wf₀_clm).smulRight (W_op tx) := by
                rw [hv₁_eq, hDu₁_val, add_mul, add_mul, BanachNest.smulRight_mul_smulRight,
                  BanachNest.smulRight_mul_smulRight, smul_mul_assoc, one_mul]
                have hf0' : (f₀ : StrongDual ℂ X) (W_op tx) = 0 := hα0
                ext z
                simp only [add_apply, smul_apply, smulRight_apply, smul_eq_mul, hf0', zero_smul,
                  zero_add, smul_smul]
              have huDv : (u₁ : X →L[ℂ] X) * Dv₁ =
                  ((f₀ : StrongDual ℂ X) (B Wtx : X)) • Wf₀_clm.smulRight tx +
                  (β (W_op tx) Wf₀_clm • (f₀ : StrongDual ℂ X)).smulRight tx := by
                change (f₀ : StrongDual ℂ X).smulRight tx * Dv₁ = _
                rw [hDv₁_val, mul_add, mul_add, BanachNest.smulRight_mul_smulRight,
                  BanachNest.smulRight_mul_smulRight, mul_smul_comm, mul_one]
                have hf0' : (f₀ : StrongDual ℂ X) (W_op tx) = 0 := hα0
                ext z
                simp only [add_apply, smul_apply, smulRight_apply, smul_eq_mul, hf0', zero_smul,
                  add_zero, smul_smul]
              have hE0 : Du₁ * (v₁ : X →L[ℂ] X) + (u₁ : X →L[ℂ] X) * Dv₁ = 0 := by
                rw [← neg_eq_zero]
                have h2 := hE₂
                dsimp only [E₂] at h2
                simp only [hα0, zero_smul] at h2
                calc -(Du₁ * (v₁ : X →L[ℂ] X) + (u₁ : X →L[ℂ] X) * Dv₁)
                    = 0 - Du₁ * (v₁ : X →L[ℂ] X) + 0 - (u₁ : X →L[ℂ] X) * Dv₁ := by abel
                  _ = 0 := h2
              rw [hDuv, huDv] at hE0
              rw [← hE0]
              ext z
              simp only [add_apply, smul_apply, smulRight_apply, smul_eq_mul]
              calc (β tx (f₀ : StrongDual ℂ X) * Wf₀_clm z) • W_op tx +
                    ((-2 * β (W_op tx) (f₀ : StrongDual ℂ X)) * Wf₀_clm z +
                      β (W_op tx) Wf₀_clm * (f₀ : StrongDual ℂ X) z) • tx
                  = (β tx (f₀ : StrongDual ℂ X) * Wf₀_clm z) • W_op tx +
                    (((f₀ : StrongDual ℂ X) (B Wtx : X) +
                      (C f₀ : StrongDual ℂ X) (W_op tx)) * Wf₀_clm z +
                      β (W_op tx) Wf₀_clm * (f₀ : StrongDual ℂ X) z) • tx := by rw [← h38]
                _ = _ := by module
            by_contra hnz
            exact hnot_span (mem_span_singleton_of_smulRight_add_eq_zero
              (smul_ne_zero hnz hWf₀0) hE_simp)
          · exact (mul_eq_zero.mp hβ1).resolve_left hα0
        have hsm := hβ_smulLeft t (x₀ : X) (f₀ : StrongDual ℂ X) hxf
        change β tx (f₀ : StrongDual ℂ X) = t * β (x₀ : X) (f₀ : StrongDual ℂ X) at hsm
        rw [hβtx0] at hsm
        exact (mul_eq_zero.mp hsm.symm).resolve_left ht0
      · exact hβ0 _ _ (Or.inr (Or.inr (Or.inl hf₀x₀)))

/-- Vanishing of `β` in Section 3, Claim 3.2 (`main.tex:1286-1293`) when `Z` is injective. -/
theorem beta_eq_zero_injective [CompleteSpace X]
    (h𝒩 : BanachNest.IsNest 𝒩) (hdim : 2 ≤ Module.rank ℂ X)
    (hsucc : BanachNest.succSubspace 𝒩 ⊥ = ⊥)
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[ℂ] BanachNest.nestAlgebra 𝒩}
    {Z : BanachNest.nestAlgebra 𝒩} (hZ : Function.Injective (Z : X →L[ℂ] X))
    (hδ : IsDerivableAt δ Z)
    (hidem : ∀ P : BanachNest.nestAlgebra 𝒩, IsIdempotentElem P → δ P = δ P * P + P * δ P)
    (hnil : ∀ N : BanachNest.nestAlgebra 𝒩, N ^ 2 = 0 → δ N * N + N * δ N = 0)
    (β : X → StrongDual ℂ X → ℂ)
    (B : BanachNest.leftDenseSubspace 𝒩 →ₗ[ℂ] BanachNest.leftDenseSubspace 𝒩)
    (C : BanachNest.rightAnnihilatorSubspace 𝒩 →ₗ[ℂ] BanachNest.rightAnnihilatorSubspace 𝒩)
    (hβ_smulLeft : ∀ (c : ℂ) (x : X) (f : StrongDual ℂ X),
      f.smulRight x ∈ BanachNest.nestAlgebra 𝒩 → β (c • x) f = c * β x f)
    (hβ_smulRight : ∀ (c : ℂ) (x : X) (f : StrongDual ℂ X),
      f.smulRight x ∈ BanachNest.nestAlgebra 𝒩 → β x (c • f) = c * β x f)
    (hβ0 : ∀ (x : X) (f : StrongDual ℂ X),
      x = 0 ∨ f = 0 ∨ f x ≠ 0 ∨ f.smulRight x ∉ BanachNest.nestAlgebra 𝒩 → β x f = 0)
    (hBC : ∀ (x : BanachNest.leftDenseSubspace 𝒩) (f : BanachNest.rightAnnihilatorSubspace 𝒩)
      (hxf : (f : StrongDual ℂ X).smulRight (x : X) ∈ BanachNest.nestAlgebra 𝒩),
      (δ ⟨(f : StrongDual ℂ X).smulRight (x : X), hxf⟩ : X →L[ℂ] X) - β x f • 1 =
        (f : StrongDual ℂ X).smulRight (B x : X) + (C f : StrongDual ℂ X).smulRight (x : X))
    (x₀ : BanachNest.leftDenseSubspace 𝒩) (f₀ : BanachNest.rightAnnihilatorSubspace 𝒩)
    (hxf : (f₀ : StrongDual ℂ X).smulRight (x₀ : X) ∈ BanachNest.nestAlgebra 𝒩) :
    β (x₀ : X) (f₀ : StrongDual ℂ X) = 0 := by
  by_cases hx₀0 : (x₀ : X) = 0
  · exact hβ0 _ _ (Or.inl hx₀0)
  · by_cases hf₀0 : (f₀ : StrongDual ℂ X) = 0
    · exact hβ0 _ _ (Or.inr (Or.inl hf₀0))
    · by_cases hf₀x₀ : (f₀ : StrongDual ℂ X) (x₀ : X) = 0
      · obtain ⟨T₀, μ₀, t, ht0, hT₀μ, hμ, hnot_span, hsurj, hWf₀0⟩ :=
          exists_resolvent_witness h𝒩 hsucc hx₀0 (f₀ : StrongDual ℂ X) hf₀0
        let R_op : X →L[ℂ] X := μ₀ • (1 : X →L[ℂ] X) - (T₀ : X →L[ℂ] X)
        let W_op : X →L[ℂ] X := R_op⁻¹ʳ
        have hWR_op : W_op * R_op = 1 :=
          Ring.inverse_mul_cancel R_op (BanachNest.isUnit_smul_one_sub_of_norm_lt hT₀μ)
        let W : BanachNest.nestAlgebra 𝒩 :=
          ⟨W_op, BanachNest.inv_smul_one_sub_mem_nestAlgebra T₀.2 hT₀μ⟩
        let tx : X := t • (x₀ : X)
        let txE : BanachNest.leftDenseSubspace 𝒩 := t • x₀
        have hu₁_mem : (f₀ : StrongDual ℂ X).smulRight tx ∈ BanachNest.nestAlgebra 𝒩 := by
          rw [show (f₀ : StrongDual ℂ X).smulRight tx =
            t • (f₀ : StrongDual ℂ X).smulRight (x₀ : X) by ext z; simp [tx, smul_smul, mul_comm]]
          exact (BanachNest.nestAlgebra 𝒩).smul_mem hxf t
        let u₁ : BanachNest.nestAlgebra 𝒩 := ⟨(f₀ : StrongDual ℂ X).smulRight tx, hu₁_mem⟩
        let v₁ : BanachNest.nestAlgebra 𝒩 := W * u₁ * W
        let Wf₀_clm : StrongDual ℂ X := precomp ℂ W_op (f₀ : StrongDual ℂ X)
        let Wf₀ : BanachNest.rightAnnihilatorSubspace 𝒩 :=
          ⟨Wf₀_clm, BanachNest.precomp_mem_rightAnnihilatorSubspace_of_mem_nestAlgebra
            h𝒩 W.2 f₀.2⟩
        let Wtx : BanachNest.leftDenseSubspace 𝒩 :=
          ⟨W_op tx, BanachNest.map_mem_leftDenseSubspace_of_mem_nestAlgebra W.2 txE.2⟩
        have hv₁_eq : (v₁ : X →L[ℂ] X) = Wf₀_clm.smulRight (W_op tx) := by
          change W_op * (f₀ : StrongDual ℂ X).smulRight tx * W_op = _
          rw [comp_smulRight, smulRight_comp]
        have hv₁_mem : Wf₀_clm.smulRight (W_op tx) ∈ BanachNest.nestAlgebra 𝒩 :=
          hv₁_eq ▸ v₁.2
        let α : ℂ := (f₀ : StrongDual ℂ X) (W_op tx)
        let DT : X →L[ℂ] X := (δ T₀ : X →L[ℂ] X)
        let Du₁ : X →L[ℂ] X := (δ u₁ : X →L[ℂ] X)
        let Dv₁ : X →L[ℂ] X := (δ v₁ : X →L[ℂ] X)
        let E₁ : X →L[ℂ] X := -(W_op * DT * W_op * (u₁ : X →L[ℂ] X)) + Dv₁ * R_op -
          W_op * Du₁ - (v₁ : X →L[ℂ] X) * DT
        let E₂ : X →L[ℂ] X := α • (W_op * DT * W_op * (u₁ : X →L[ℂ] X)) + α • (W_op * Du₁) -
          Dv₁ * (u₁ : X →L[ℂ] X) - (v₁ : X →L[ℂ] X) * Du₁
        have hparam : ∀ s : ℂ, ‖s‖ ≤ 1 → s • E₁ + s ^ 2 • E₂ = 0 := fun s hs ↦ by
          have hμs : ‖(T₀ : X →L[ℂ] X)‖ + ‖s • tx‖ * ‖(f₀ : StrongDual ℂ X)‖ < ‖μ₀‖ := by
            calc ‖(T₀ : X →L[ℂ] X)‖ + ‖s • tx‖ * ‖(f₀ : StrongDual ℂ X)‖
                = ‖(T₀ : X →L[ℂ] X)‖ + (‖s‖ * ‖tx‖) * ‖(f₀ : StrongDual ℂ X)‖ := by rw [norm_smul]
              _ ≤ ‖(T₀ : X →L[ℂ] X)‖ + (1 * ‖tx‖) * ‖(f₀ : StrongDual ℂ X)‖ := by gcongr
              _ < ‖μ₀‖ := by simpa only [one_mul] using hμ
          have hus_mem : (f₀ : StrongDual ℂ X).smulRight (s • tx) ∈ BanachNest.nestAlgebra 𝒩 := by
            rw [show (f₀ : StrongDual ℂ X).smulRight (s • tx) =
              s • (u₁ : X →L[ℂ] X) by ext z; simp [u₁, smul_smul, mul_comm]]
            exact (BanachNest.nestAlgebra 𝒩).smul_mem u₁.2 s
          have hcan := injective_resolvent_cancel_raw hZ hδ T₀ hus_mem hμs
          dsimp only at hcan
          have hus_eq : (⟨(f₀ : StrongDual ℂ X).smulRight (s • tx), hus_mem⟩ :
              BanachNest.nestAlgebra 𝒩) = s • u₁ :=
            Subtype.ext (by ext z; simp [u₁, smul_smul, mul_comm])
          have hvs_eq : W * (s • u₁) * W = s • v₁ := by
            change W * (s • u₁) * W = s • (W * u₁ * W)
            rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
          have h1_ne : 1 - (f₀ : StrongDual ℂ X) (W_op (s • tx)) ≠ 0 :=
            (smul_one_sub_smulRight_inv_spec T₀.2 hus_mem hμs).2.1
          have hfWs : (f₀ : StrongDual ℂ X) (W_op (s • tx)) = s * α := by
            simp only [map_smul, smul_eq_mul, α]
          rw [hus_eq, hvs_eq, hfWs] at hcan
          have hcs : (1 - s * α) * (1 - s * α)⁻¹ = 1 :=
            mul_inv_cancel₀ (hfWs ▸ h1_ne)
          have hscal := congrArg (fun M : X →L[ℂ] X ↦ (1 - s * α) • M) hcan
          rw [smul_zero] at hscal
          have hdu_s : ((δ (s • u₁) : BanachNest.nestAlgebra 𝒩) : X →L[ℂ] X) = s • Du₁ := by
            rw [map_smul]; rfl
          have hdv_s : ((δ (s • v₁) : BanachNest.nestAlgebra 𝒩) : X →L[ℂ] X) = s • Dv₁ := by
            rw [map_smul]; rfl
          have hu_s : (f₀ : StrongDual ℂ X).smulRight (s • tx) = s • (u₁ : X →L[ℂ] X) := by
            ext z; simp [u₁, smul_smul, mul_comm]
          have hv_s : ((s • v₁ : BanachNest.nestAlgebra 𝒩) : X →L[ℂ] X) = s • (v₁ : X →L[ℂ] X) :=
            rfl
          rw [hdu_s, hdv_s, hu_s, hv_s] at hscal
          let c_s : ℂ := (1 - s * α)⁻¹
          change (1 - s * α) • ((W_op * DT * W_op + c_s • (s • Dv₁)) *
              (R_op - s • (u₁ : X →L[ℂ] X)) +
            (W_op + c_s • (s • (v₁ : X →L[ℂ] X))) * (-DT - s • Du₁)) = 0 at hscal
          have h0 : W_op * DT * W_op * R_op = W_op * DT := by
            rw [mul_assoc (W_op * DT) W_op R_op, hWR_op, mul_one]
          have hcancel : ∀ M : X →L[ℂ] X, (1 - s * α) • (c_s • M) = M := fun M ↦ by
            rw [smul_smul, hcs, one_smul]
          have hc2 : (1 - s * α) * (s * (c_s * s)) = s ^ 2 := by
            calc (1 - s * α) * (s * (c_s * s)) = s ^ 2 * ((1 - s * α) * c_s) := by ring
              _ = s ^ 2 := by rw [hcs, mul_one]
          have hma : (1 - s * α) * s = s - s ^ 2 * α := by ring
          simp only [add_mul, mul_sub, mul_neg, h0, smul_add, smul_sub, smul_neg,
            smul_mul_assoc, mul_smul_comm, hcancel] at hscal
          simp only [smul_smul, hc2, hma, sub_smul] at hscal
          rw [← hscal]
          dsimp only [E₁, E₂]
          simp only [smul_add, smul_sub, smul_neg, smul_smul]
          module
        have hE₂ : E₂ = 0 := eq_zero_of_linear_add_sq
          (hparam 1 (by simp)) (hparam (2⁻¹ : ℂ) (by norm_num))
        have hDu₁_val : Du₁ = (f₀ : StrongDual ℂ X).smulRight (B txE : X) +
            (C f₀ : StrongDual ℂ X).smulRight tx + β tx (f₀ : StrongDual ℂ X) • 1 :=
          eq_add_of_sub_eq (hBC txE f₀ hu₁_mem)
        have hDv₁_val : Dv₁ = Wf₀_clm.smulRight (B Wtx : X) +
            (C Wf₀ : StrongDual ℂ X).smulRight (W_op tx) + β (W_op tx) Wf₀_clm • 1 := by
          have hv_sub : v₁ = ⟨Wf₀_clm.smulRight (W_op tx), hv₁_mem⟩ := Subtype.ext hv₁_eq
          have h := hBC Wtx Wf₀ hv₁_mem
          rw [← hv_sub] at h
          exact eq_add_of_sub_eq h
        have hW_u₁_mem : Wf₀_clm.smulRight tx ∈ BanachNest.nestAlgebra 𝒩 := by
          rw [← smulRight_comp]
          exact mul_mem u₁.2 W.2
        have hβ1 : α * β tx (f₀ : StrongDual ℂ X) = 0 := by
          have hWDT : W_op * DT * W_op * (u₁ : X →L[ℂ] X) =
              (f₀ : StrongDual ℂ X).smulRight (W_op (DT (W_op tx))) := by
            change W_op * DT * W_op * (f₀ : StrongDual ℂ X).smulRight tx = _
            rw [mul_assoc (W_op * DT) W_op _, comp_smulRight, mul_assoc W_op DT _,
              comp_smulRight, comp_smulRight]
          have hWDu : W_op * Du₁ = (f₀ : StrongDual ℂ X).smulRight (W_op (B txE : X)) +
              (C f₀ : StrongDual ℂ X).smulRight (W_op tx) + β tx (f₀ : StrongDual ℂ X) • W_op := by
            rw [hDu₁_val, mul_add, mul_add, comp_smulRight, comp_smulRight, mul_smul_comm, mul_one]
          have hDvu : Dv₁ * (u₁ : X →L[ℂ] X) =
              (α • (f₀ : StrongDual ℂ X)).smulRight (B Wtx : X) +
              (f₀ : StrongDual ℂ X).smulRight (((C Wf₀ : StrongDual ℂ X) tx) • (W_op tx)) +
              (β (W_op tx) Wf₀_clm • (f₀ : StrongDual ℂ X)).smulRight tx := by
            change Dv₁ * (f₀ : StrongDual ℂ X).smulRight tx = _
            rw [hDv₁_val, add_mul, add_mul, BanachNest.smulRight_mul_smulRight,
              BanachNest.smulRight_mul_smulRight, smul_mul_assoc, one_mul]
            ext z
            simp only [add_apply, smul_apply, smulRight_apply, smul_eq_mul, smul_smul]
            have hα' : Wf₀_clm tx = α := rfl
            rw [hα']
            module
          have hvDu : (v₁ : X →L[ℂ] X) * Du₁ =
              (f₀ : StrongDual ℂ X).smulRight (Wf₀_clm (B txE : X) • W_op tx) +
              α • (C f₀ : StrongDual ℂ X).smulRight (W_op tx) +
              (β tx (f₀ : StrongDual ℂ X) • Wf₀_clm).smulRight (W_op tx) := by
            rw [hv₁_eq, hDu₁_val, mul_add, mul_add, BanachNest.smulRight_mul_smulRight,
              BanachNest.smulRight_mul_smulRight, mul_smul_comm, mul_one]
            ext z
            simp only [add_apply, smul_apply, smulRight_apply, smul_eq_mul, smul_smul]
            have hα' : Wf₀_clm tx = α := rfl
            rw [hα']
            module
          have heq_W : (α * β tx (f₀ : StrongDual ℂ X)) • W_op =
              (-α) • (f₀ : StrongDual ℂ X).smulRight (W_op (DT (W_op tx))) +
              (-α) • (f₀ : StrongDual ℂ X).smulRight (W_op (B txE : X)) +
              (α • (f₀ : StrongDual ℂ X)).smulRight (B Wtx : X) +
              (f₀ : StrongDual ℂ X).smulRight (((C Wf₀ : StrongDual ℂ X) tx) • (W_op tx)) +
              (β (W_op tx) Wf₀_clm • (f₀ : StrongDual ℂ X)).smulRight tx +
              (f₀ : StrongDual ℂ X).smulRight (Wf₀_clm (B txE : X) • W_op tx) +
              (β tx (f₀ : StrongDual ℂ X) • Wf₀_clm).smulRight (W_op tx) := by
            have hE_eq : (α * β tx (f₀ : StrongDual ℂ X)) • W_op -
                ((-α) • (f₀ : StrongDual ℂ X).smulRight (W_op (DT (W_op tx))) +
                  (-α) • (f₀ : StrongDual ℂ X).smulRight (W_op (B txE : X)) +
                  (α • (f₀ : StrongDual ℂ X)).smulRight (B Wtx : X) +
                  (f₀ : StrongDual ℂ X).smulRight (((C Wf₀ : StrongDual ℂ X) tx) • (W_op tx)) +
                  (β (W_op tx) Wf₀_clm • (f₀ : StrongDual ℂ X)).smulRight tx +
                  (f₀ : StrongDual ℂ X).smulRight (Wf₀_clm (B txE : X) • W_op tx) +
                  (β tx (f₀ : StrongDual ℂ X) • Wf₀_clm).smulRight (W_op tx)) = E₂ := by
              dsimp only [E₂]
              rw [hWDT, hWDu, hDvu, hvDu]
              ext z
              simp only [sub_apply, add_apply, smul_apply, smulRight_apply, smul_eq_mul, smul_smul]
              module
            rw [hE₂] at hE_eq
            exact sub_eq_zero.mp hE_eq
          let u_arr : Fin 7 → X := ![W_op (DT (W_op tx)), W_op (B txE : X), (B Wtx : X),
            ((C Wf₀ : StrongDual ℂ X) tx) • (W_op tx), tx, Wf₀_clm (B txE : X) • W_op tx,
            W_op tx]
          let g_arr : Fin 7 → StrongDual ℂ X := ![(-α) • (f₀ : StrongDual ℂ X),
            (-α) • (f₀ : StrongDual ℂ X), α • (f₀ : StrongDual ℂ X), (f₀ : StrongDual ℂ X),
            β (W_op tx) Wf₀_clm • (f₀ : StrongDual ℂ X), (f₀ : StrongDual ℂ X),
            β tx (f₀ : StrongDual ℂ X) • Wf₀_clm]
          refine coeff_eq_zero_of_smul_eq_finset_sum_smulRight
            (not_finiteDimensional_ambient h𝒩 hdim hsucc) hsurj Finset.univ u_arr g_arr ?_
          rw [heq_W, sum_smulRight_seven]
          ext z
          simp only [add_apply, smul_apply, smulRight_apply, smul_eq_mul, smul_smul]
        have hβtx0 : β tx (f₀ : StrongDual ℂ X) = 0 := by
          by_cases hα0 : α = 0
          · have h38 := case_3_eq_3_8 hidem hnil β B C hβ0 hBC txE Wf₀ hW_u₁_mem
            change Wf₀_clm (B txE : X) + (C Wf₀ : StrongDual ℂ X) tx =
              if α = 0 then -2 * β tx Wf₀_clm else 0 at h38
            simp only [hα0, ↓reduceIte] at h38
            have hDvu : Dv₁ * (u₁ : X →L[ℂ] X) =
                (f₀ : StrongDual ℂ X).smulRight (((C Wf₀ : StrongDual ℂ X) tx) • (W_op tx) +
                  β (W_op tx) Wf₀_clm • tx) := by
              change Dv₁ * (f₀ : StrongDual ℂ X).smulRight tx = _
              rw [hDv₁_val, add_mul, add_mul, BanachNest.smulRight_mul_smulRight,
                BanachNest.smulRight_mul_smulRight, smul_mul_assoc, one_mul]
              have hwf0 : Wf₀_clm tx = 0 := hα0
              ext z
              simp only [add_apply, smul_apply, smulRight_apply, hwf0, zero_smul,
                zero_add, smul_add, smul_smul]
              module
            have hvDu : (v₁ : X →L[ℂ] X) * Du₁ =
                (f₀ : StrongDual ℂ X).smulRight (Wf₀_clm (B txE : X) • W_op tx) +
                (β tx (f₀ : StrongDual ℂ X) • Wf₀_clm).smulRight (W_op tx) := by
              rw [hv₁_eq, hDu₁_val, mul_add, mul_add, BanachNest.smulRight_mul_smulRight,
                BanachNest.smulRight_mul_smulRight, mul_smul_comm, mul_one]
              have hwf0 : Wf₀_clm tx = 0 := hα0
              ext z
              simp only [add_apply, smul_apply, smulRight_apply, smul_eq_mul, hwf0, zero_smul,
                add_zero, smul_smul]
              module
            have hE0 : Dv₁ * (u₁ : X →L[ℂ] X) + (v₁ : X →L[ℂ] X) * Du₁ = 0 := by
              rw [← neg_eq_zero]
              have h2 := hE₂
              dsimp only [E₂] at h2
              simp only [hα0, zero_smul, zero_add] at h2
              calc -(Dv₁ * (u₁ : X →L[ℂ] X) + (v₁ : X →L[ℂ] X) * Du₁)
                  = 0 - Dv₁ * (u₁ : X →L[ℂ] X) - (v₁ : X →L[ℂ] X) * Du₁ := by abel
                _ = 0 := h2
            let g₁ : StrongDual ℂ X :=
              β tx (f₀ : StrongDual ℂ X) • Wf₀_clm + (-2 * β tx Wf₀_clm) • (f₀ : StrongDual ℂ X)
            let g₂ : StrongDual ℂ X := β (W_op tx) Wf₀_clm • (f₀ : StrongDual ℂ X)
            have hg_eq : g₁.smulRight (W_op tx) + g₂.smulRight tx = 0 := by
              rw [hDvu, hvDu] at hE0
              rw [← hE0]
              ext z
              simp only [g₁, g₂, add_apply, smul_apply, smulRight_apply, smul_eq_mul]
              calc (β tx (f₀ : StrongDual ℂ X) * Wf₀_clm z +
                      (-2 * β tx Wf₀_clm) * (f₀ : StrongDual ℂ X) z) • W_op tx +
                    (β (W_op tx) Wf₀_clm * (f₀ : StrongDual ℂ X) z) • tx
                  = (β tx (f₀ : StrongDual ℂ X) * Wf₀_clm z +
                      (Wf₀_clm (B txE : X) + (C Wf₀ : StrongDual ℂ X) tx) *
                        (f₀ : StrongDual ℂ X) z) • W_op tx +
                    (β (W_op tx) Wf₀_clm * (f₀ : StrongDual ℂ X) z) • tx := by rw [← h38]
                _ = _ := by
                    simp only [smul_add, smul_smul]
                    module
            by_contra hnz
            by_cases hg₁0 : g₁ = 0
            · let k : ℂ := (β tx (f₀ : StrongDual ℂ X))⁻¹ * (2 * β tx Wf₀_clm)
              have hWf_eq : Wf₀_clm = k • (f₀ : StrongDual ℂ X) := by
                have hk' : β tx (f₀ : StrongDual ℂ X) • Wf₀_clm =
                    (2 * β tx Wf₀_clm) • (f₀ : StrongDual ℂ X) := by
                  have h0 : β tx (f₀ : StrongDual ℂ X) • Wf₀_clm -
                      (2 * β tx Wf₀_clm) • (f₀ : StrongDual ℂ X) = 0 := by
                    simpa [g₁, sub_eq_add_neg, neg_smul] using hg₁0
                  exact sub_eq_zero.mp h0
                calc Wf₀_clm = (β tx (f₀ : StrongDual ℂ X))⁻¹ •
                      (β tx (f₀ : StrongDual ℂ X) • Wf₀_clm) := (inv_smul_smul₀ hnz _).symm
                  _ = (β tx (f₀ : StrongDual ℂ X))⁻¹ •
                      ((2 * β tx Wf₀_clm) • (f₀ : StrongDual ℂ X)) := by rw [hk']
                  _ = k • (f₀ : StrongDual ℂ X) := by rw [smul_smul]
              have hk0 : k ≠ 0 := fun h0 ↦ hWf₀0 (by change Wf₀_clm = 0; rw [hWf_eq, h0, zero_smul])
              have hβ_right := hβ_smulRight k tx (f₀ : StrongDual ℂ X) hu₁_mem
              rw [← hWf_eq] at hβ_right
              have hk2 : k = 2 * k := by
                calc k = (β tx (f₀ : StrongDual ℂ X))⁻¹ * (2 * β tx Wf₀_clm) := rfl
                  _ = (β tx (f₀ : StrongDual ℂ X))⁻¹ * (2 * (k * β tx (f₀ : StrongDual ℂ X))) := by
                      rw [hβ_right]
                  _ = 2 * k := by field_simp [hnz]
              have h0 : k = 0 := by linear_combination -hk2
              exact hk0 h0
            · exact hnot_span (mem_span_singleton_of_smulRight_add_eq_zero hg₁0 hg_eq)
          · exact (mul_eq_zero.mp hβ1).resolve_left hα0
        have hsm := hβ_smulLeft t (x₀ : X) (f₀ : StrongDual ℂ X) hxf
        change β tx (f₀ : StrongDual ℂ X) = t * β (x₀ : X) (f₀ : StrongDual ℂ X) at hsm
        rw [hβtx0] at hsm
        exact (mul_eq_zero.mp hsm.symm).resolve_left ht0
      · exact hβ0 _ _ (Or.inr (Or.inr (Or.inl hf₀x₀)))

end Case3BetaHelpers

end Papers.arxiv_1311_5276
