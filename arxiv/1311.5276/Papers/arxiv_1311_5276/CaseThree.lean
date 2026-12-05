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

public import Papers.arxiv_1311_5276.CaseThreeBeta

/-!
# Continuous-End Derivation Proof: Section 3 Case 3 (`arXiv:1311.5276v1`)

This module formalizes Section 3, Case 3 (`main.tex:1085-1295`, Claims 3.1 and 3.2) of
Yanfang Zhang, Jinchuan Hou, and Xiaofei Qi (`arXiv:1311.5276v1`), building on
`CaseThreeBeta.lean`. When a nest `𝒩` on a complex Banach space `X` with `dim X ≥ 2` has
continuous endpoints (`X₋ = X` and `{0}₊ = {0}`), any linear map `δ : Alg 𝒩 →ₗ[ℂ] Alg 𝒩`
derivable at an injective or dense-range operator `Z ∈ Alg 𝒩` is a derivation.

## Main declarations

- `Papers.«arxiv-1311.5276».case_3_denseRange`: Section 3, Claim 3.1 (`X₋ = X`, `{0}₊ = {0}`,
  `Z` dense range).
- `Papers.«arxiv-1311.5276».case_3_injective`: Section 3, Claim 3.2 (`X₋ = X`, `{0}₊ = {0}`,
  `Z` injective).
- `Papers.«arxiv-1311.5276».case_3`: Section 3, Case 3 (`X₋ = X`, `{0}₊ = {0}`).

## Source correspondence

Compiled source: `main.tex` (`arXiv:1311.5276v1`).
- Section 3, Claim 3.1, Eqs. (3.9) and (3.14) (`main.tex:1237-1284`): `case_3_denseRange`.
- Section 3, Claim 3.2 (`main.tex:1286-1293`): `case_3_injective`.
- Combined Case 3 (`main.tex:1085-1295`): `case_3`.
-/

public section

namespace Papers.arxiv_1311_5276

open ContinuousLinearMap
open scoped Ring

section Case3

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {𝒩 : Set (ClosedSubmodule ℂ X)}

private def restrictLeftDense {T : X →L[ℂ] X} (hT : T ∈ BanachNest.nestAlgebra 𝒩) :
    BanachNest.leftDenseSubspace 𝒩 →ₗ[ℂ] BanachNest.leftDenseSubspace 𝒩 where
  toFun x := ⟨T (x : X), BanachNest.map_mem_leftDenseSubspace_of_mem_nestAlgebra hT x.2⟩
  map_add' _ _ := Subtype.ext (map_add T _ _)
  map_smul' _ _ := Subtype.ext (map_smul T _ _)

private lemma case_3_of_leftDense_commutator [CompleteSpace X]
    (h𝒩 : BanachNest.IsNest 𝒩) (hdim : 2 ≤ Module.rank ℂ X)
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[ℂ] BanachNest.nestAlgebra 𝒩}
    (hδ1 : δ 1 = 0)
    (B : BanachNest.leftDenseSubspace 𝒩 →ₗ[ℂ] BanachNest.leftDenseSubspace 𝒩)
    (hcomm : ∀ (T : BanachNest.nestAlgebra 𝒩) {μ : ℂ}
      (hTμ : ‖(T : X →L[ℂ] X)‖ < ‖μ‖),
      let R_op : X →L[ℂ] X := μ • (1 : X →L[ℂ] X) - (T : X →L[ℂ] X)
      let W_op : X →L[ℂ] X := R_op⁻¹ʳ
      ∀ x : BanachNest.leftDenseSubspace 𝒩,
        (δ T : X →L[ℂ] X) (W_op (x : X)) - R_op (B ⟨W_op (x : X),
          BanachNest.map_mem_leftDenseSubspace_of_mem_nestAlgebra
            (BanachNest.inv_smul_one_sub_mem_nestAlgebra T.2 hTμ) x.2⟩ : X) +
          (B x : X) ∈ Submodule.span ℂ {(x : X)}) :
    IsDerivation δ := by
  have _ : Nontrivial X := nontrivial_of_two_le_rank hdim
  have hdense : Dense (BanachNest.leftDenseSubspace 𝒩 : Set X) :=
    BanachNest.dense_leftDenseSubspace h𝒩
  have : Nontrivial (BanachNest.leftDenseSubspace 𝒩) := by
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
    obtain ⟨y, hy0, hyD⟩ := hdense.inter_open_nonempty {z : X | z ≠ 0} isOpen_ne ⟨x₀, hx₀⟩
    exact ⟨⟨⟨y, hyD⟩, 0, fun h ↦ hy0 (congrArg Subtype.val h)⟩⟩
  have hformula : ∀ (T : BanachNest.nestAlgebra 𝒩) (y : BanachNest.leftDenseSubspace 𝒩),
      (δ T : X →L[ℂ] X) (y : X) + (T : X →L[ℂ] X) (B y : X) -
        (B (restrictLeftDense T.2 y) : X) = 0 := by
    intro T
    let E := BanachNest.leftDenseSubspace 𝒩
    let S : E →ₗ[ℂ] E := restrictLeftDense T.2
    let DT_E : E →ₗ[ℂ] E := restrictLeftDense (δ T).2
    let D : E → E := fun y ↦ DT_E y + S (B y) - B (S y)
    have hD0 := eq_zero_of_two_resolvent_linear S D ‖(T : X →L[ℂ] X)‖ (norm_nonneg _)
      (fun c hc y ↦ ?_) (fun μ hTμ ↦ ?_)
    · intro y
      exact congrArg Subtype.val (hD0 y)
    · have hTc : T = c • (1 : BanachNest.nestAlgebra 𝒩) := by
        apply Subtype.ext
        apply ContinuousLinearMap.ext
        refine congrFun (Continuous.ext_on hdense (T : X →L[ℂ] X).continuous
          (c • (1 : X →L[ℂ] X)).continuous fun z hz ↦ ?_)
        exact congrArg Subtype.val (hc ⟨z, hz⟩)
      have hδT : (δ T : X →L[ℂ] X) = 0 := by rw [hTc, map_smul, hδ1, smul_zero]; rfl
      apply Subtype.ext
      have hTBy : (T : X →L[ℂ] X) (B y : X) = c • (B y : X) :=
        congrArg Subtype.val (hc (B y))
      change (δ T : X →L[ℂ] X) (y : X) + (T : X →L[ℂ] X) (B y : X) - (B (S y) : X) = 0
      rw [hδT, zero_apply, zero_add, hTBy, hc y, map_smul]
      simp only [Submodule.coe_smul, sub_self]
    · let R_op : X →L[ℂ] X := μ • (1 : X →L[ℂ] X) - (T : X →L[ℂ] X)
      let W_op : X →L[ℂ] X := R_op⁻¹ʳ
      have hW_mem : W_op ∈ BanachNest.nestAlgebra 𝒩 :=
        BanachNest.inv_smul_one_sub_mem_nestAlgebra T.2 hTμ
      have hR_mem : R_op ∈ BanachNest.nestAlgebra 𝒩 :=
        sub_mem ((BanachNest.nestAlgebra 𝒩).smul_mem (one_mem _) μ) T.2
      have hWR : W_op * R_op = 1 :=
        Ring.inverse_mul_cancel R_op (BanachNest.isUnit_smul_one_sub_of_norm_lt hTμ)
      let R_E : E →ₗ[ℂ] E := restrictLeftDense hR_mem
      let W_E : E →ₗ[ℂ] E := restrictLeftDense hW_mem
      let L : E →ₗ[ℂ] E :=
        { toFun := fun x ↦ DT_E (W_E x) - R_E (B (W_E x)) + B x
          map_add' := fun a b ↦ by simp only [map_add]; abel
          map_smul' := fun k a ↦ by simp only [map_smul, RingHom.id_apply, smul_sub, smul_add] }
      have hL_span : ∀ x : E, L x ∈ Submodule.span ℂ {x} := fun x ↦ by
        have hmem := hcomm T hTμ x
        rw [Submodule.mem_span_singleton] at hmem ⊢
        obtain ⟨a, ha⟩ := hmem
        exact ⟨a, Subtype.ext ha⟩
      obtain ⟨β, hβ⟩ := eq_smul_id_of_forall_mem_span (⊤ : Submodule ℂ E) L (fun x _ ↦ hL_span x)
      refine ⟨β, fun y ↦ ?_⟩
      have hLy := hβ (R_E y) trivial
      have hWRy : W_E (R_E y) = y := Subtype.ext (DFunLike.congr_fun hWR (y : X))
      have hRy : R_E y = μ • y - S y := Subtype.ext rfl
      have hL_val : L (R_E y) = D y := Subtype.ext <| by
        change (DT_E (W_E (R_E y)) : X) - (R_E (B (W_E (R_E y))) : X) + (B (R_E y) : X) =
          (DT_E y : X) + (S (B y) : X) - (B (S y) : X)
        rw [hWRy, hRy, map_sub, map_smul]
        have hRBy : (R_E (B y) : X) = μ • (B y : X) - (T : X →L[ℂ] X) (B y : X) := rfl
        change (δ T : X →L[ℂ] X) (y : X) - (R_E (B y) : X) +
          (μ • (B y : X) - (B (S y) : X)) = _
        rw [hRBy]
        change (δ T : X →L[ℂ] X) (y : X) - (μ • (B y : X) - (T : X →L[ℂ] X) (B y : X)) +
            (μ • (B y : X) - (B (S y) : X)) =
          (δ T : X →L[ℂ] X) (y : X) + (T : X →L[ℂ] X) (B y : X) - (B (S y) : X)
        abel
      rw [← hL_val, hLy, hRy]
  rw [isDerivation_iff]
  intro T₁ T₂
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  refine congrFun (Continuous.ext_on hdense ((δ (T₁ * T₂) : X →L[ℂ] X)).continuous
    ((δ T₁ * T₂ + T₁ * δ T₂ : BanachNest.nestAlgebra 𝒩) : X →L[ℂ] X).continuous fun y hy ↦ ?_)
  let yE : BanachNest.leftDenseSubspace 𝒩 := ⟨y, hy⟩
  have h12 := hformula (T₁ * T₂) yE
  have h1 := hformula T₁ (restrictLeftDense T₂.2 yE)
  have h2 := hformula T₂ yE
  have hres12 : restrictLeftDense (T₁ * T₂).2 yE =
      restrictLeftDense T₁.2 (restrictLeftDense T₂.2 yE) := Subtype.ext rfl
  rw [hres12] at h12
  have hT12 : (δ (T₁ * T₂) : X →L[ℂ] X) y =
      (B (restrictLeftDense T₁.2 (restrictLeftDense T₂.2 yE)) : X) -
        (T₁ : X →L[ℂ] X) ((T₂ : X →L[ℂ] X) (B yE : X)) :=
    eq_sub_of_add_eq ((eq_add_of_sub_eq h12).trans (zero_add _))
  have hT1 : (δ T₁ : X →L[ℂ] X) ((T₂ : X →L[ℂ] X) y) =
      (B (restrictLeftDense T₁.2 (restrictLeftDense T₂.2 yE)) : X) -
        (T₁ : X →L[ℂ] X) (B (restrictLeftDense T₂.2 yE) : X) :=
    eq_sub_of_add_eq ((eq_add_of_sub_eq h1).trans (zero_add _))
  have hT2 : (δ T₂ : X →L[ℂ] X) y =
      (B (restrictLeftDense T₂.2 yE) : X) - (T₂ : X →L[ℂ] X) (B yE : X) :=
    eq_sub_of_add_eq ((eq_add_of_sub_eq h2).trans (zero_add _))
  change (δ (T₁ * T₂) : X →L[ℂ] X) y =
    (δ T₁ : X →L[ℂ] X) ((T₂ : X →L[ℂ] X) y) + (T₁ : X →L[ℂ] X) ((δ T₂ : X →L[ℂ] X) y)
  rw [hT12, hT1, hT2, map_sub]
  abel

private lemma exists_nonzero_dual_smulRight_mem [Nontrivial X] (h𝒩 : BanachNest.IsNest 𝒩)
    {x : BanachNest.leftDenseSubspace 𝒩} (hx0 : (x : X) ≠ 0) :
    ∃ f₀ : BanachNest.rightAnnihilatorSubspace 𝒩,
      (f₀ : StrongDual ℂ X) ≠ 0 ∧
      (f₀ : StrongDual ℂ X).smulRight (x : X) ∈ BanachNest.nestAlgebra 𝒩 := by
  obtain ⟨N, hN, hN_pred, hxN⟩ := (BanachNest.mem_leftDenseSubspace_iff h𝒩).mp x.2
  have hN_lt : BanachNest.predSubspace 𝒩 N < ⊤ := lt_of_le_of_ne le_top hN_pred
  obtain ⟨f₀, hf₀_ann, hf₀0⟩ := BanachNest.exists_ne_zero_mem_dualAnnihilator_of_lt_top hN_lt
  have hN0 : N ≠ ⊥ := fun hbot ↦ hx0 (ClosedSubmodule.mem_bot.mp (hbot ▸ hxN))
  exact ⟨⟨f₀, BanachNest.mem_rightAnnihilatorSubspace_of_mem hN hN0 hf₀_ann⟩, hf₀0,
    (lemma_2_1 h𝒩 (x : X) f₀).mpr ⟨N, hN, hxN, hf₀_ann⟩⟩

private lemma unscale_commutator_mem_span [CompleteSpace X]
    {T : BanachNest.nestAlgebra 𝒩} {μ : ℂ} (hTμ : ‖(T : X →L[ℂ] X)‖ < ‖μ‖)
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[ℂ] BanachNest.nestAlgebra 𝒩}
    (B : BanachNest.leftDenseSubspace 𝒩 →ₗ[ℂ] BanachNest.leftDenseSubspace 𝒩)
    {x : BanachNest.leftDenseSubspace 𝒩} {t : ℂ} (ht0 : t ≠ 0)
    (hmem : -(δ T : X →L[ℂ] X) ((μ • (1 : X →L[ℂ] X) - (T : X →L[ℂ] X))⁻¹ʳ (t • (x : X))) -
        (B (t • x) : X) +
        (μ • (1 : X →L[ℂ] X) - (T : X →L[ℂ] X)) (B ⟨(μ • (1 : X →L[ℂ] X) -
          (T : X →L[ℂ] X))⁻¹ʳ (t • (x : X)),
          BanachNest.map_mem_leftDenseSubspace_of_mem_nestAlgebra
            (BanachNest.inv_smul_one_sub_mem_nestAlgebra T.2 hTμ) (t • x).2⟩ : X) ∈
      Submodule.span ℂ {(x : X)}) :
    let R_op : X →L[ℂ] X := μ • (1 : X →L[ℂ] X) - (T : X →L[ℂ] X)
    let W_op : X →L[ℂ] X := R_op⁻¹ʳ
    (δ T : X →L[ℂ] X) (W_op (x : X)) - R_op (B ⟨W_op (x : X),
      BanachNest.map_mem_leftDenseSubspace_of_mem_nestAlgebra
        (BanachNest.inv_smul_one_sub_mem_nestAlgebra T.2 hTμ) x.2⟩ : X) +
      (B x : X) ∈ Submodule.span ℂ {(x : X)} := by
  intro R_op W_op
  let Wx : BanachNest.leftDenseSubspace 𝒩 := ⟨W_op (x : X),
    BanachNest.map_mem_leftDenseSubspace_of_mem_nestAlgebra
      (BanachNest.inv_smul_one_sub_mem_nestAlgebra T.2 hTμ) x.2⟩
  let Wtx : BanachNest.leftDenseSubspace 𝒩 := ⟨W_op (t • (x : X)),
    BanachNest.map_mem_leftDenseSubspace_of_mem_nestAlgebra
      (BanachNest.inv_smul_one_sub_mem_nestAlgebra T.2 hTμ) (t • x).2⟩
  have hWtx_eq : Wtx = t • Wx := Subtype.ext (map_smul W_op t (x : X))
  have hlin : -(δ T : X →L[ℂ] X) (W_op (t • (x : X))) - (B (t • x) : X) + R_op (B Wtx : X) =
      (-t) • ((δ T : X →L[ℂ] X) (W_op (x : X)) - R_op (B Wx : X) + (B x : X)) := by
    have hBWtx : (B Wtx : X) = t • (B Wx : X) := by
      rw [hWtx_eq, map_smul]; rfl
    have hBtx : (B (t • x) : X) = t • (B x : X) := by
      rw [map_smul]; rfl
    rw [map_smul, map_smul, hBWtx, hBtx, map_smul, smul_add, smul_sub, neg_smul]
    module
  rw [hlin] at hmem
  rw [← inv_smul_smul₀ (neg_ne_zero.mpr ht0)
    ((δ T : X →L[ℂ] X) (W_op (x : X)) - R_op (B Wx : X) + (B x : X))]
  exact Submodule.smul_mem _ _ hmem

private lemma comm_mem_span_of_zero [CompleteSpace X]
    {T : BanachNest.nestAlgebra 𝒩} {μ : ℂ} (hTμ : ‖(T : X →L[ℂ] X)‖ < ‖μ‖)
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[ℂ] BanachNest.nestAlgebra 𝒩}
    (B : BanachNest.leftDenseSubspace 𝒩 →ₗ[ℂ] BanachNest.leftDenseSubspace 𝒩)
    {x : BanachNest.leftDenseSubspace 𝒩} (hx0 : (x : X) = 0) :
    let R_op : X →L[ℂ] X := μ • (1 : X →L[ℂ] X) - (T : X →L[ℂ] X)
    let W_op : X →L[ℂ] X := R_op⁻¹ʳ
    (δ T : X →L[ℂ] X) (W_op (x : X)) - R_op (B ⟨W_op (x : X),
      BanachNest.map_mem_leftDenseSubspace_of_mem_nestAlgebra
        (BanachNest.inv_smul_one_sub_mem_nestAlgebra T.2 hTμ) x.2⟩ : X) +
      (B x : X) ∈ Submodule.span ℂ {(x : X)} := by
  intro R_op W_op
  have hxsub : x = 0 := Subtype.ext hx0
  subst hxsub
  have hW0 : (⟨W_op ((0 : BanachNest.leftDenseSubspace 𝒩) : X),
      BanachNest.map_mem_leftDenseSubspace_of_mem_nestAlgebra
        (BanachNest.inv_smul_one_sub_mem_nestAlgebra T.2 hTμ)
        (0 : BanachNest.leftDenseSubspace 𝒩).2⟩ :
      BanachNest.leftDenseSubspace 𝒩) = 0 :=
    Subtype.ext (show W_op ((0 : BanachNest.leftDenseSubspace 𝒩) : X) =
      ((0 : BanachNest.leftDenseSubspace 𝒩) : X) by simp)
  rw [hW0]
  simp only [ZeroMemClass.coe_zero, map_zero, sub_zero, add_zero]
  exact Submodule.zero_mem _

/-- **Section 3, Claim 3.1** (`main.tex:1134-1284`): when `X₋ = X` and `{0}₊ = {0}`, every
linear map `δ : Alg 𝒩 →ₗ[ℂ] Alg 𝒩` derivable at a dense-range operator `Z ∈ Alg 𝒩` is a
derivation. -/
theorem case_3_denseRange [CompleteSpace X]
    (h𝒩 : BanachNest.IsNest 𝒩) (hdim : 2 ≤ Module.rank ℂ X)
    (hpred : BanachNest.predSubspace 𝒩 ⊤ = ⊤) (hsucc : BanachNest.succSubspace 𝒩 ⊥ = ⊥)
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[ℂ] BanachNest.nestAlgebra 𝒩}
    {Z : BanachNest.nestAlgebra 𝒩} (hZ : DenseRange (Z : X →L[ℂ] X))
    (hδ : IsDerivableAt δ Z) :
    IsDerivation δ := by
  have _ : Nontrivial X := nontrivial_of_two_le_rank hdim
  have hδ1 : δ 1 = 0 := lemma_2_5 (Or.inr hZ) hδ
  have h26 := idemNil_of_derivableAt (Or.inr hZ) hδ
  obtain ⟨β, B, C, _, hβ_smulLeft, _, _, hβ0, _, hBC⟩ :=
    lemma_2_4 h𝒩 h26.1 h26.2 hpred hsucc
  have hβ_zero : ∀ (x : BanachNest.leftDenseSubspace 𝒩)
      (f : BanachNest.rightAnnihilatorSubspace 𝒩)
      (hxf : (f : StrongDual ℂ X).smulRight (x : X) ∈ BanachNest.nestAlgebra 𝒩),
      β (x : X) (f : StrongDual ℂ X) = 0 := fun x f hxf ↦
    beta_eq_zero_denseRange h𝒩 hdim hsucc hZ hδ h26.1 h26.2 β B C hβ_smulLeft hβ0 hBC x f hxf
  have hBC0 : ∀ (x : BanachNest.leftDenseSubspace 𝒩)
      (f : BanachNest.rightAnnihilatorSubspace 𝒩)
      (hxf : (f : StrongDual ℂ X).smulRight (x : X) ∈ BanachNest.nestAlgebra 𝒩),
      (δ ⟨(f : StrongDual ℂ X).smulRight (x : X), hxf⟩ : X →L[ℂ] X) =
        (f : StrongDual ℂ X).smulRight (B x : X) + (C f : StrongDual ℂ X).smulRight (x : X) := by
    intro x f hxf
    have h := hBC x f hxf
    rw [hβ_zero x f hxf, zero_smul, sub_zero] at h
    exact h
  have h38_0 : ∀ (x : BanachNest.leftDenseSubspace 𝒩)
      (f : BanachNest.rightAnnihilatorSubspace 𝒩)
      (hxf : (f : StrongDual ℂ X).smulRight (x : X) ∈ BanachNest.nestAlgebra 𝒩),
      (f : StrongDual ℂ X) (B x : X) + (C f : StrongDual ℂ X) (x : X) = 0 := by
    intro x f hxf
    have h := case_3_eq_3_8 h26.1 h26.2 β B C hβ0 hBC x f hxf
    rw [hβ_zero x f hxf] at h
    simpa only [mul_zero, ite_self] using h
  refine case_3_of_leftDense_commutator h𝒩 hdim hδ1 B fun T μ hTμ x ↦ ?_
  by_cases hx0 : (x : X) = 0
  · exact comm_mem_span_of_zero hTμ B hx0
  · obtain ⟨f₀, hf₀0, hxf_orig⟩ := exists_nonzero_dual_smulRight_mem h𝒩 hx0
    obtain ⟨ht0, hμ⟩ := small_nonzero_left hTμ (x : X) (f₀ : StrongDual ℂ X)
    let t : ℂ := ((‖μ‖ - ‖(T : X →L[ℂ] X)‖) /
      (2 * (‖(x : X)‖ * ‖(f₀ : StrongDual ℂ X)‖ + 1)) : ℝ)
    let tx : X := t • (x : X)
    let txE : BanachNest.leftDenseSubspace 𝒩 := t • x
    change t ≠ 0 at ht0
    change ‖(T : X →L[ℂ] X)‖ + ‖tx‖ * ‖(f₀ : StrongDual ℂ X)‖ < ‖μ‖ at hμ
    have hxf : (f₀ : StrongDual ℂ X).smulRight tx ∈ BanachNest.nestAlgebra 𝒩 := by
      rw [show (f₀ : StrongDual ℂ X).smulRight tx =
        t • (f₀ : StrongDual ℂ X).smulRight (x : X) by ext z; simp [tx, smul_smul, mul_comm]]
      exact (BanachNest.nestAlgebra 𝒩).smul_mem hxf_orig t
    let R_op : X →L[ℂ] X := μ • (1 : X →L[ℂ] X) - (T : X →L[ℂ] X)
    let W_op : X →L[ℂ] X := R_op⁻¹ʳ
    let W : BanachNest.nestAlgebra 𝒩 :=
      ⟨W_op, BanachNest.inv_smul_one_sub_mem_nestAlgebra T.2 hTμ⟩
    let g_clm : StrongDual ℂ X := precomp ℂ W_op (f₀ : StrongDual ℂ X)
    let g : BanachNest.rightAnnihilatorSubspace 𝒩 :=
      ⟨g_clm, BanachNest.precomp_mem_rightAnnihilatorSubspace_of_mem_nestAlgebra h𝒩 W.2 f₀.2⟩
    let Wtx : BanachNest.leftDenseSubspace 𝒩 :=
      ⟨W_op tx, BanachNest.map_mem_leftDenseSubspace_of_mem_nestAlgebra W.2 txE.2⟩
    have hunit : IsUnit R_op := BanachNest.isUnit_smul_one_sub_of_norm_lt hTμ
    have hRW_op : R_op * W_op = 1 := Ring.mul_inverse_cancel R_op hunit
    have hWR_op : W_op * R_op = 1 := Ring.inverse_mul_cancel R_op hunit
    have hg0 : g_clm ≠ 0 := fun hg_zero ↦ hf₀0 <| ContinuousLinearMap.ext fun z ↦ by
      have hRz : g_clm (R_op z) = 0 := by rw [hg_zero, zero_apply]
      have hWRz : W_op (R_op z) = z := DFunLike.congr_fun hWR_op z
      change (f₀ : StrongDual ℂ X) (W_op (R_op z)) = 0 at hRz
      rwa [hWRz] at hRz
    let α : ℂ := (f₀ : StrongDual ℂ X) (W_op tx)
    let c : ℂ := (1 - α)⁻¹
    have hc_ne : c ≠ 0 := (smul_one_sub_smulRight_inv_spec T.2 hxf hμ).2.1 |> inv_ne_zero
    have hcα : 1 + c * α = c := by
      have h1 : 1 - α ≠ 0 := (smul_one_sub_smulRight_inv_spec T.2 hxf hμ).2.1
      dsimp only [c]; field_simp [h1]; ring
    have hcan := denseRange_resolvent_cancel hZ hδ T hxf hμ
    dsimp only at hcan
    let DT : X →L[ℂ] X := (δ T : X →L[ℂ] X)
    let u : BanachNest.nestAlgebra 𝒩 := ⟨(f₀ : StrongDual ℂ X).smulRight tx, hxf⟩
    let v : BanachNest.nestAlgebra 𝒩 := W * u * W
    have hv_eq : (v : X →L[ℂ] X) = g_clm.smulRight (W_op tx) := by
      change W_op * (f₀ : StrongDual ℂ X).smulRight tx * W_op = _
      rw [comp_smulRight, smulRight_comp]
    have hv_mem : g_clm.smulRight (W_op tx) ∈ BanachNest.nestAlgebra 𝒩 := hv_eq ▸ v.2
    have hW_u_mem : (f₀ : StrongDual ℂ X).smulRight (W_op tx) ∈ BanachNest.nestAlgebra 𝒩 := by
      rw [← comp_smulRight]
      exact mul_mem W.2 u.2
    have hDu : (δ u : X →L[ℂ] X) =
        (f₀ : StrongDual ℂ X).smulRight (B txE : X) + (C f₀ : StrongDual ℂ X).smulRight tx :=
      hBC0 txE f₀ hxf
    have hDv : (δ v : X →L[ℂ] X) =
        g_clm.smulRight (B Wtx : X) + (C g : StrongDual ℂ X).smulRight (W_op tx) := by
      have hv_sub : v = ⟨g_clm.smulRight (W_op tx), hv_mem⟩ := Subtype.ext hv_eq
      rw [hv_sub]
      exact hBC0 Wtx g hv_mem
    have hcl3 : (f₀ : StrongDual ℂ X) (B Wtx : X) + (C f₀ : StrongDual ℂ X) (W_op tx) = 0 :=
      h38_0 Wtx f₀ hW_u_mem
    have hRWtx : R_op (W_op tx) = tx := DFunLike.congr_fun hRW_op tx
    have hmain :
        g_clm.smulRight (c • (-DT (W_op tx) - (B txE : X) + R_op (B Wtx : X))) +
        (c • (C g : StrongDual ℂ X) - precomp ℂ W_op (C f₀ : StrongDual ℂ X) -
          precomp ℂ (DT * W_op) g_clm - (c * α) • (C g : StrongDual ℂ X)).smulRight tx = 0 := by
      rw [← hcan]
      ext z
      have hu_eq : (u : X →L[ℂ] X) = (f₀ : StrongDual ℂ X).smulRight tx := rfl
      change (g_clm.smulRight (c • (-DT (W_op tx) - (B txE : X) + R_op (B Wtx : X))) +
          (c • (C g : StrongDual ℂ X) - precomp ℂ W_op (C f₀ : StrongDual ℂ X) -
            precomp ℂ (DT * W_op) g_clm -
            (c * α) • (C g : StrongDual ℂ X)).smulRight tx) z =
        (-(c • DT * (v : X →L[ℂ] X)) - (δ u : X →L[ℂ] X) * W_op -
          c • (δ u : X →L[ℂ] X) * (v : X →L[ℂ] X) + c • R_op * (δ v : X →L[ℂ] X) -
          (u : X →L[ℂ] X) * W_op * DT * W_op - c • (u : X →L[ℂ] X) * (δ v : X →L[ℂ] X)) z
      rw [hv_eq, hu_eq, hDu, hDv]
      simp only [sub_apply, add_apply, neg_apply, smul_apply, mul_apply_eq_comp, comp_apply,
        smulRight_apply, precomp_apply, smul_eq_mul]
      change g_clm z • (c • (-DT (W_op tx) - (B txE : X) + R_op (B Wtx : X))) +
          (c * (C g : StrongDual ℂ X) z - (C f₀ : StrongDual ℂ X) (W_op z) -
            g_clm (DT (W_op z)) - c * α * (C g : StrongDual ℂ X) z) • tx =
        -(c • DT (g_clm z • W_op tx)) -
          ((f₀ : StrongDual ℂ X) (W_op z) • (B txE : X) +
            (C f₀ : StrongDual ℂ X) (W_op z) • tx) -
          c • ((f₀ : StrongDual ℂ X) (g_clm z • W_op tx) • (B txE : X) +
            (C f₀ : StrongDual ℂ X) (g_clm z • W_op tx) • tx) +
          c • R_op (g_clm z • (B Wtx : X) + (C g : StrongDual ℂ X) z • W_op tx) -
          (f₀ : StrongDual ℂ X) (W_op (DT (W_op z))) • tx -
          c • (f₀ : StrongDual ℂ X) (g_clm z • (B Wtx : X) +
            (C g : StrongDual ℂ X) z • W_op tx) • tx
      conv_rhs =>
        simp only [map_add, map_smul, smul_add, smul_sub, smul_neg, smul_smul, hRWtx]
      have hα_def : (f₀ : StrongDual ℂ X) (W_op tx) = α := rfl
      have hg_eq : g_clm (DT (W_op z)) = (f₀ : StrongDual ℂ X) (W_op (DT (W_op z))) := rfl
      have hC3 : c * (g_clm z * (C f₀ : StrongDual ℂ X) (W_op tx)) +
          c * (g_clm z * (f₀ : StrongDual ℂ X) (B Wtx : X)) = 0 := by
        calc c * (g_clm z * (C f₀ : StrongDual ℂ X) (W_op tx)) +
              c * (g_clm z * (f₀ : StrongDual ℂ X) (B Wtx : X))
            = c * g_clm z * ((f₀ : StrongDual ℂ X) (B Wtx : X) +
                (C f₀ : StrongDual ℂ X) (W_op tx)) := by ring
          _ = 0 := by rw [hcl3, mul_zero]
      rw [hα_def, hg_eq]
      have hB_vec : (-(c * g_clm z)) • (B txE : X) =
          -((f₀ : StrongDual ℂ X) (W_op z) • (B txE : X)) -
            (c * (g_clm z * α)) • (B txE : X) := by
        have h : -(c * g_clm z) = -g_clm z - c * (g_clm z * α) := by
          linear_combination g_clm z * hcα
        change (-(c * g_clm z)) • (B txE : X) =
          -(g_clm z • (B txE : X)) - (c * (g_clm z * α)) • (B txE : X)
        rw [h, sub_smul, neg_smul]
      calc g_clm z • (c • (-DT (W_op tx) - (B txE : X) + R_op (B Wtx : X))) +
            (c * (C g : StrongDual ℂ X) z - (C f₀ : StrongDual ℂ X) (W_op z) -
              (f₀ : StrongDual ℂ X) (W_op (DT (W_op z))) -
              c * α * (C g : StrongDual ℂ X) z) • tx
          = (-(c * g_clm z)) • DT (W_op tx) + (-(c * g_clm z)) • (B txE : X) +
              (c * g_clm z) • R_op (B Wtx : X) +
              ((c * (C g : StrongDual ℂ X) z - c * ((C g : StrongDual ℂ X) z * α)) -
                (C f₀ : StrongDual ℂ X) (W_op z) - (f₀ : StrongDual ℂ X) (W_op (DT (W_op z))) -
                (c * (g_clm z * (C f₀ : StrongDual ℂ X) (W_op tx)) +
                  c * (g_clm z * (f₀ : StrongDual ℂ X) (B Wtx : X)))) • tx := by
            rw [hC3, sub_zero]
            module
        _ = _ := by
            rw [hB_vec]
            module
    obtain ⟨u_eval, hu_eval⟩ := ContinuousLinearMap.exists_ne_zero hg0
    let y : X := (g_clm u_eval)⁻¹ • u_eval
    have hgy : g_clm y = 1 := by simp [y, map_smul, smul_eq_mul, inv_mul_cancel₀ hu_eval]
    have hev := DFunLike.congr_fun hmain y
    simp only [add_apply, smulRight_apply, hgy, one_smul, zero_apply] at hev
    have htx_span : c • (-DT (W_op tx) - (B txE : X) + R_op (B Wtx : X)) ∈
        Submodule.span ℂ {(x : X)} := by
      rw [eq_neg_of_add_eq_zero_left hev]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_singleton (x : X)))))
    have htx_span' : -DT (W_op tx) - (B txE : X) + R_op (B Wtx : X) ∈
        Submodule.span ℂ {(x : X)} := by
      rw [← inv_smul_smul₀ hc_ne (-DT (W_op tx) - (B txE : X) + R_op (B Wtx : X))]
      exact Submodule.smul_mem _ _ htx_span
    exact unscale_commutator_mem_span hTμ B ht0 htx_span'

/-- **Section 3, Claim 3.2** (`main.tex:1286-1293`): when `X₋ = X` and `{0}₊ = {0}`, every
linear map `δ : Alg 𝒩 →ₗ[ℂ] Alg 𝒩` derivable at an injective operator `Z ∈ Alg 𝒩` is a
derivation. -/
theorem case_3_injective [CompleteSpace X]
    (h𝒩 : BanachNest.IsNest 𝒩) (hdim : 2 ≤ Module.rank ℂ X)
    (hpred : BanachNest.predSubspace 𝒩 ⊤ = ⊤) (hsucc : BanachNest.succSubspace 𝒩 ⊥ = ⊥)
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[ℂ] BanachNest.nestAlgebra 𝒩}
    {Z : BanachNest.nestAlgebra 𝒩} (hZ : Function.Injective (Z : X →L[ℂ] X))
    (hδ : IsDerivableAt δ Z) :
    IsDerivation δ := by
  have _ : Nontrivial X := nontrivial_of_two_le_rank hdim
  have hδ1 : δ 1 = 0 := lemma_2_5 (Or.inl hZ) hδ
  have h26 := idemNil_of_derivableAt (Or.inl hZ) hδ
  obtain ⟨β, B, C, _, hβ_smulLeft, _, hβ_smulRight, hβ0, _, hBC⟩ :=
    lemma_2_4 h𝒩 h26.1 h26.2 hpred hsucc
  have hβ_zero : ∀ (x : BanachNest.leftDenseSubspace 𝒩)
      (f : BanachNest.rightAnnihilatorSubspace 𝒩)
      (hxf : (f : StrongDual ℂ X).smulRight (x : X) ∈ BanachNest.nestAlgebra 𝒩),
      β (x : X) (f : StrongDual ℂ X) = 0 := fun x f hxf ↦
    beta_eq_zero_injective h𝒩 hdim hsucc hZ hδ h26.1 h26.2 β B C hβ_smulLeft hβ_smulRight
      hβ0 hBC x f hxf
  have hBC0 : ∀ (x : BanachNest.leftDenseSubspace 𝒩)
      (f : BanachNest.rightAnnihilatorSubspace 𝒩)
      (hxf : (f : StrongDual ℂ X).smulRight (x : X) ∈ BanachNest.nestAlgebra 𝒩),
      (δ ⟨(f : StrongDual ℂ X).smulRight (x : X), hxf⟩ : X →L[ℂ] X) =
        (f : StrongDual ℂ X).smulRight (B x : X) + (C f : StrongDual ℂ X).smulRight (x : X) := by
    intro x f hxf
    have h := hBC x f hxf
    rw [hβ_zero x f hxf, zero_smul, sub_zero] at h
    exact h
  have h38_0 : ∀ (x : BanachNest.leftDenseSubspace 𝒩)
      (f : BanachNest.rightAnnihilatorSubspace 𝒩)
      (hxf : (f : StrongDual ℂ X).smulRight (x : X) ∈ BanachNest.nestAlgebra 𝒩),
      (f : StrongDual ℂ X) (B x : X) + (C f : StrongDual ℂ X) (x : X) = 0 := by
    intro x f hxf
    have h := case_3_eq_3_8 h26.1 h26.2 β B C hβ0 hBC x f hxf
    rw [hβ_zero x f hxf] at h
    simpa only [mul_zero, ite_self] using h
  refine case_3_of_leftDense_commutator h𝒩 hdim hδ1 B fun T μ hTμ x ↦ ?_
  by_cases hx0 : (x : X) = 0
  · exact comm_mem_span_of_zero hTμ B hx0
  · obtain ⟨f₀, hf₀0, hxf_orig⟩ := exists_nonzero_dual_smulRight_mem h𝒩 hx0
    obtain ⟨ht0, hμ⟩ := small_nonzero_left hTμ (x : X) (f₀ : StrongDual ℂ X)
    let t : ℂ := ((‖μ‖ - ‖(T : X →L[ℂ] X)‖) /
      (2 * (‖(x : X)‖ * ‖(f₀ : StrongDual ℂ X)‖ + 1)) : ℝ)
    let tx : X := t • (x : X)
    let txE : BanachNest.leftDenseSubspace 𝒩 := t • x
    change t ≠ 0 at ht0
    change ‖(T : X →L[ℂ] X)‖ + ‖tx‖ * ‖(f₀ : StrongDual ℂ X)‖ < ‖μ‖ at hμ
    have hxf : (f₀ : StrongDual ℂ X).smulRight tx ∈ BanachNest.nestAlgebra 𝒩 := by
      rw [show (f₀ : StrongDual ℂ X).smulRight tx =
        t • (f₀ : StrongDual ℂ X).smulRight (x : X) by ext z; simp [tx, smul_smul, mul_comm]]
      exact (BanachNest.nestAlgebra 𝒩).smul_mem hxf_orig t
    let R_op : X →L[ℂ] X := μ • (1 : X →L[ℂ] X) - (T : X →L[ℂ] X)
    let W_op : X →L[ℂ] X := R_op⁻¹ʳ
    let W : BanachNest.nestAlgebra 𝒩 :=
      ⟨W_op, BanachNest.inv_smul_one_sub_mem_nestAlgebra T.2 hTμ⟩
    let g_clm : StrongDual ℂ X := precomp ℂ W_op (f₀ : StrongDual ℂ X)
    let g : BanachNest.rightAnnihilatorSubspace 𝒩 :=
      ⟨g_clm, BanachNest.precomp_mem_rightAnnihilatorSubspace_of_mem_nestAlgebra h𝒩 W.2 f₀.2⟩
    let Wtx : BanachNest.leftDenseSubspace 𝒩 :=
      ⟨W_op tx, BanachNest.map_mem_leftDenseSubspace_of_mem_nestAlgebra W.2 txE.2⟩
    have hunit : IsUnit R_op := BanachNest.isUnit_smul_one_sub_of_norm_lt hTμ
    have hRW_op : R_op * W_op = 1 := Ring.mul_inverse_cancel R_op hunit
    have hWR_op : W_op * R_op = 1 := Ring.inverse_mul_cancel R_op hunit
    let α : ℂ := (f₀ : StrongDual ℂ X) (W_op tx)
    let c : ℂ := (1 - α)⁻¹
    have hcα' : c - c * α = 1 := by
      have h1 : 1 - α ≠ 0 := (smul_one_sub_smulRight_inv_spec T.2 hxf hμ).2.1
      dsimp only [c]; field_simp [h1]
    have hraw := injective_resolvent_cancel_raw hZ hδ T hxf hμ
    dsimp only at hraw
    let DT : X →L[ℂ] X := (δ T : X →L[ℂ] X)
    let u : BanachNest.nestAlgebra 𝒩 := ⟨(f₀ : StrongDual ℂ X).smulRight tx, hxf⟩
    let v : BanachNest.nestAlgebra 𝒩 := W * u * W
    have hcan : -DT * W_op * (u : X →L[ℂ] X) - (δ u : X →L[ℂ] X) +
        c • R_op * (δ v : X →L[ℂ] X) * R_op -
        c • R_op * (δ v : X →L[ℂ] X) * (u : X →L[ℂ] X) -
        c • R_op * (v : X →L[ℂ] X) * DT -
        c • R_op * (v : X →L[ℂ] X) * (δ u : X →L[ℂ] X) = 0 := by
      have hmul := congrArg (fun M : X →L[ℂ] X ↦ R_op * M) hraw
      rw [mul_zero] at hmul
      calc -DT * W_op * (u : X →L[ℂ] X) - (δ u : X →L[ℂ] X) +
            c • R_op * (δ v : X →L[ℂ] X) * R_op -
            c • R_op * (δ v : X →L[ℂ] X) * (u : X →L[ℂ] X) -
            c • R_op * (v : X →L[ℂ] X) * DT -
            c • R_op * (v : X →L[ℂ] X) * (δ u : X →L[ℂ] X)
          = (R_op * W_op * DT * W_op * R_op - R_op * W_op * DT) +
              (-R_op * W_op * DT * W_op * (u : X →L[ℂ] X) - R_op * W_op * (δ u : X →L[ℂ] X) +
                c • R_op * (δ v : X →L[ℂ] X) * R_op -
                c • R_op * (δ v : X →L[ℂ] X) * (u : X →L[ℂ] X) -
                c • R_op * (v : X →L[ℂ] X) * DT -
                c • R_op * (v : X →L[ℂ] X) * (δ u : X →L[ℂ] X)) := by
            simp only [hRW_op, one_mul, neg_mul]
            rw [mul_assoc DT W_op R_op, hWR_op, mul_one, sub_self, zero_add]
        _ = R_op * ((W_op * DT * W_op + c • (δ v : X →L[ℂ] X)) * (R_op - (u : X →L[ℂ] X)) +
              (W_op + c • (v : X →L[ℂ] X)) * (-DT - (δ u : X →L[ℂ] X))) := by
            simp only [mul_add, add_mul, mul_sub, mul_neg, neg_mul, smul_mul_assoc,
              mul_smul_comm, mul_assoc]
            module
        _ = 0 := hmul
    have hv_eq : (v : X →L[ℂ] X) = g_clm.smulRight (W_op tx) := by
      change W_op * (f₀ : StrongDual ℂ X).smulRight tx * W_op = _
      rw [comp_smulRight, smulRight_comp]
    have hv_mem : g_clm.smulRight (W_op tx) ∈ BanachNest.nestAlgebra 𝒩 := hv_eq ▸ v.2
    have huW_mem : g_clm.smulRight tx ∈ BanachNest.nestAlgebra 𝒩 := by
      rw [← smulRight_comp]
      exact mul_mem u.2 W.2
    have hDu : (δ u : X →L[ℂ] X) =
        (f₀ : StrongDual ℂ X).smulRight (B txE : X) + (C f₀ : StrongDual ℂ X).smulRight tx :=
      hBC0 txE f₀ hxf
    have hDv : (δ v : X →L[ℂ] X) =
        g_clm.smulRight (B Wtx : X) + (C g : StrongDual ℂ X).smulRight (W_op tx) := by
      have hv_sub : v = ⟨g_clm.smulRight (W_op tx), hv_mem⟩ := Subtype.ext hv_eq
      rw [hv_sub]
      exact hBC0 Wtx g hv_mem
    have hcl3 : g_clm (B txE : X) + (C g : StrongDual ℂ X) tx = 0 :=
      h38_0 txE g huW_mem
    have hRWtx : R_op (W_op tx) = tx := DFunLike.congr_fun hRW_op tx
    have hmain :
        (f₀ : StrongDual ℂ X).smulRight (-DT (W_op tx) - (B txE : X) + R_op (B Wtx : X)) +
        (c • precomp ℂ R_op (C g : StrongDual ℂ X) - c • precomp ℂ DT g_clm -
          (C f₀ : StrongDual ℂ X) - (c * α) • (C f₀ : StrongDual ℂ X)).smulRight tx = 0 := by
      rw [← hcan]
      ext z
      have hu_eq : (u : X →L[ℂ] X) = (f₀ : StrongDual ℂ X).smulRight tx := rfl
      change ((f₀ : StrongDual ℂ X).smulRight (-DT (W_op tx) - (B txE : X) + R_op (B Wtx : X)) +
          (c • precomp ℂ R_op (C g : StrongDual ℂ X) - c • precomp ℂ DT g_clm -
            (C f₀ : StrongDual ℂ X) - (c * α) • (C f₀ : StrongDual ℂ X)).smulRight tx) z =
        (-DT * W_op * (u : X →L[ℂ] X) - (δ u : X →L[ℂ] X) +
          c • R_op * (δ v : X →L[ℂ] X) * R_op - c • R_op * (δ v : X →L[ℂ] X) * (u : X →L[ℂ] X) -
          c • R_op * (v : X →L[ℂ] X) * DT - c • R_op * (v : X →L[ℂ] X) * (δ u : X →L[ℂ] X)) z
      rw [hv_eq, hu_eq, hDu, hDv]
      simp only [sub_apply, add_apply, neg_apply, smul_apply, mul_apply_eq_comp, comp_apply,
        smulRight_apply, precomp_apply, smul_eq_mul]
      have hgRz : g_clm (R_op z) = (f₀ : StrongDual ℂ X) z := by
        have hWRz : W_op (R_op z) = z := DFunLike.congr_fun hWR_op z
        simp [g_clm, hWRz]
      have hg_tx : g_clm tx = α := rfl
      have hC3 : c * ((f₀ : StrongDual ℂ X) z * (C g : StrongDual ℂ X) tx) +
          c * ((f₀ : StrongDual ℂ X) z * g_clm (B txE : X)) = 0 := by
        calc c * ((f₀ : StrongDual ℂ X) z * (C g : StrongDual ℂ X) tx) +
              c * ((f₀ : StrongDual ℂ X) z * g_clm (B txE : X))
            = c * (f₀ : StrongDual ℂ X) z * (g_clm (B txE : X) +
                (C g : StrongDual ℂ X) tx) := by ring
          _ = 0 := by rw [hcl3, mul_zero]
      change (f₀ : StrongDual ℂ X) z • (-DT (W_op tx) - (B txE : X) + R_op (B Wtx : X)) +
          (c * (C g : StrongDual ℂ X) (R_op z) - c * g_clm (DT z) - (C f₀ : StrongDual ℂ X) z -
            c * α * (C f₀ : StrongDual ℂ X) z) • tx =
        -DT (W_op ((f₀ : StrongDual ℂ X) z • tx)) -
          ((f₀ : StrongDual ℂ X) z • (B txE : X) + (C f₀ : StrongDual ℂ X) z • tx) +
          c • R_op (g_clm (R_op z) • (B Wtx : X) +
            (C g : StrongDual ℂ X) (R_op z) • W_op tx) -
          c • R_op (g_clm ((f₀ : StrongDual ℂ X) z • tx) • (B Wtx : X) +
            (C g : StrongDual ℂ X) ((f₀ : StrongDual ℂ X) z • tx) • W_op tx) -
          c • R_op (g_clm (DT z) • W_op tx) -
          c • R_op (g_clm ((f₀ : StrongDual ℂ X) z • (B txE : X) +
            (C f₀ : StrongDual ℂ X) z • tx) • W_op tx)
      conv_rhs =>
        simp only [map_add, map_smul, smul_add, smul_sub, smul_neg, smul_smul, hRWtx, hgRz, hg_tx]
      have hRcoeff : c * (f₀ : StrongDual ℂ X) z - c * ((f₀ : StrongDual ℂ X) z * α) =
          (f₀ : StrongDual ℂ X) z := by
        linear_combination (f₀ : StrongDual ℂ X) z * hcα'
      calc (f₀ : StrongDual ℂ X) z • (-DT (W_op tx) - (B txE : X) + R_op (B Wtx : X)) +
            (c * (C g : StrongDual ℂ X) (R_op z) - c * g_clm (DT z) - (C f₀ : StrongDual ℂ X) z -
              c * α * (C f₀ : StrongDual ℂ X) z) • tx
          = (-(f₀ : StrongDual ℂ X) z) • DT (W_op tx) + (-(f₀ : StrongDual ℂ X) z) • (B txE : X) +
              (c * (f₀ : StrongDual ℂ X) z - c * ((f₀ : StrongDual ℂ X) z * α)) •
                R_op (B Wtx : X) +
              (c * (C g : StrongDual ℂ X) (R_op z) - c * g_clm (DT z) - (C f₀ : StrongDual ℂ X) z -
                c * ((C f₀ : StrongDual ℂ X) z * α) -
                (c * ((f₀ : StrongDual ℂ X) z * (C g : StrongDual ℂ X) tx) +
                  c * ((f₀ : StrongDual ℂ X) z * g_clm (B txE : X)))) • tx := by
            rw [hRcoeff, hC3, sub_zero]
            module
        _ = _ := by
            module
    obtain ⟨u_eval, hu_eval⟩ := ContinuousLinearMap.exists_ne_zero hf₀0
    let y : X := ((f₀ : StrongDual ℂ X) u_eval)⁻¹ • u_eval
    have hfy : (f₀ : StrongDual ℂ X) y = 1 := by
      simp [y, map_smul, smul_eq_mul, inv_mul_cancel₀ hu_eval]
    have hev := DFunLike.congr_fun hmain y
    simp only [add_apply, smulRight_apply, hfy, one_smul, zero_apply] at hev
    have htx_span : -DT (W_op tx) - (B txE : X) + R_op (B Wtx : X) ∈
        Submodule.span ℂ {(x : X)} := by
      rw [eq_neg_of_add_eq_zero_left hev]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_singleton (x : X)))))
    exact unscale_commutator_mem_span hTμ B ht0 htx_span

/-- **Section 3, Case 3** (`main.tex:1085-1295`): when `X₋ = X` and `{0}₊ = {0}`, every
linear map `δ : Alg 𝒩 →ₗ[ℂ] Alg 𝒩` derivable at an injective or dense-range operator
`Z ∈ Alg 𝒩` is a derivation. -/
theorem case_3 [CompleteSpace X]
    (h𝒩 : BanachNest.IsNest 𝒩) (hdim : 2 ≤ Module.rank ℂ X)
    (hpred : BanachNest.predSubspace 𝒩 ⊤ = ⊤) (hsucc : BanachNest.succSubspace 𝒩 ⊥ = ⊥)
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[ℂ] BanachNest.nestAlgebra 𝒩}
    {Z : BanachNest.nestAlgebra 𝒩}
    (hZ : Function.Injective (Z : X →L[ℂ] X) ∨ DenseRange (Z : X →L[ℂ] X))
    (hδ : IsDerivableAt δ Z) :
    IsDerivation δ :=
  hZ.elim (fun h ↦ case_3_injective h𝒩 hdim hpred hsucc h hδ)
    (fun h ↦ case_3_denseRange h𝒩 hdim hpred hsucc h hδ)

end Case3

end Papers.arxiv_1311_5276
