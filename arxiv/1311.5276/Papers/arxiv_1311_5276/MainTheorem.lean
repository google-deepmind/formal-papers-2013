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

public import Papers.arxiv_1311_5276.CaseThree
public import Papers.arxiv_1311_5276.ErrataL1

import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Main Theorems and Non-Vacuity Witnesses (`arXiv:1311.5276v1`)

This module proves Theorem 1.1 (`main.tex:127-134`) and Corollary 1.2 (`main.tex:138-141`) of
Yanfang Zhang, Jinchuan Hou, and Xiaofei Qi, *Characterizing derivations for any nest algebras on
Banach spaces by their behaviors at an injective operator* (`arXiv:1311.5276v1`), together with
non-degenerate finite-dimensional and infinite-dimensional non-vacuity witnesses.

## Main declarations

- `Papers.«arxiv-1311.5276».theorem_1_1`: for any nest `𝒩` on a complex Banach space `X` with
  `2 ≤ Module.rank ℂ X` and any injective or dense-range `Z ∈ BanachNest.nestAlgebra 𝒩`, a
  linear map `δ` on `nestAlgebra 𝒩` is derivable at `Z` iff `δ` is a derivation.
- `Papers.«arxiv-1311.5276».allDerivablePoint_of_injective_or_denseRange`: every injective or
  dense-range operator in `BanachNest.nestAlgebra 𝒩` is an all-derivable point.
- `Papers.«arxiv-1311.5276».allDerivablePoint_of_isUnit_operator` &
  `Papers.«arxiv-1311.5276».corollary_1_2`: every invertible operator in `nestAlgebra 𝒩`
  (whether invertible in `X →L[ℂ] X` or in `nestAlgebra 𝒩`) is an all-derivable point.
- `Papers.«arxiv-1311.5276».theorem_1_1_nonvacuous_witness` &
  `Papers.«arxiv-1311.5276».theorem_1_1_infDim_nonvacuous_witness`: concrete non-degenerate
  witnesses on `Fin 2 → ℂ` (`BanachNest.fin2Chain ℂ`) and `lp (fun _ : ℤ ↦ ℂ) 1` (`l1IntNest`).

## Source correspondence

Compiled source: `main.tex` (`arXiv:1311.5276v1`).
- Theorem 1.1 (`main.tex:127-134`, proof `main.tex:771-1295`): `theorem_1_1`,
  `allDerivablePoint_of_injective_or_denseRange`.
- Corollary 1.2 (`main.tex:138-141`): `allDerivablePoint_of_isUnit_operator`, `corollary_1_2`.

## Formalization notes

None for Theorem 1.1 or Corollary 1.2 (all 18 core results hold unconditionally; see
`Papers/arxiv-1311.5276/README.md` (`## Formalization Notes`) for three Section 2 prose-remark
counterexamples).
-/

public section

namespace Papers.arxiv_1311_5276

open ContinuousLinearMap
open scoped ENNReal

section MainResults

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
variable {𝒩 : Set (ClosedSubmodule ℂ X)}

/-- **Theorem 1.1** (`main.tex:127-134`): let `𝒩` be a nest on a complex Banach space `X` with
`2 ≤ Module.rank ℂ X`, and let `Z ∈ BanachNest.nestAlgebra 𝒩` be injective or have dense range.
Then a linear map `δ : Alg 𝒩 →ₗ[ℂ] Alg 𝒩` is derivable at `Z` iff `δ` is a derivation. -/
theorem theorem_1_1 (h𝒩 : BanachNest.IsNest 𝒩) (hdim : 2 ≤ Module.rank ℂ X)
    {δ : BanachNest.nestAlgebra 𝒩 →ₗ[ℂ] BanachNest.nestAlgebra 𝒩}
    {Z : BanachNest.nestAlgebra 𝒩}
    (hZ : Function.Injective (Z : X →L[ℂ] X) ∨ DenseRange (Z : X →L[ℂ] X)) :
    IsDerivableAt δ Z ↔ IsDerivation δ := by
  refine ⟨fun hδ ↦ ?_, fun hδ ↦ hδ.isDerivableAt Z⟩
  by_cases hpred : BanachNest.predSubspace 𝒩 ⊤ = ⊤
  · by_cases hsucc : BanachNest.succSubspace 𝒩 ⊥ = ⊥
    · exact case_3 h𝒩 hdim hpred hsucc hZ hδ
    · exact case_2 h𝒩 hdim hsucc hZ hδ
  · exact case_1 h𝒩 hdim hpred hZ hδ

/-- **Theorem 1.1 (all-derivable formulation)** (`main.tex:132-134`): every injective operator and
every operator with dense range in `BanachNest.nestAlgebra 𝒩` (`2 ≤ Module.rank ℂ X`) is an
all-derivable point of `BanachNest.nestAlgebra 𝒩`. -/
theorem allDerivablePoint_of_injective_or_denseRange
    (h𝒩 : BanachNest.IsNest 𝒩) (hdim : 2 ≤ Module.rank ℂ X)
    {Z : BanachNest.nestAlgebra 𝒩}
    (hZ : Function.Injective (Z : X →L[ℂ] X) ∨ DenseRange (Z : X →L[ℂ] X)) :
    IsAllDerivablePoint ℂ Z :=
  (isAllDerivablePoint_iff ℂ).mpr fun _ hδ ↦ (theorem_1_1 h𝒩 hdim hZ).mp hδ

/-- Any operator `Z ∈ BanachNest.nestAlgebra 𝒩` that is invertible in `X →L[ℂ] X` (`IsUnit` on
`X →L[ℂ] X`) is an all-derivable point of `BanachNest.nestAlgebra 𝒩`. -/
theorem allDerivablePoint_of_isUnit_operator
    (h𝒩 : BanachNest.IsNest 𝒩) (hdim : 2 ≤ Module.rank ℂ X)
    {Z : BanachNest.nestAlgebra 𝒩} (hZ : IsUnit (Z : X →L[ℂ] X)) :
    IsAllDerivablePoint ℂ Z := by
  obtain ⟨u, hu⟩ := hZ
  have hinj : Function.Injective (Z : X →L[ℂ] X) := by
    intro x y hxy
    have hx : ((u⁻¹ : (X →L[ℂ] X)ˣ) : X →L[ℂ] X) ((u : X →L[ℂ] X) x) = x :=
      DFunLike.congr_fun u.inv_mul x
    have hy : ((u⁻¹ : (X →L[ℂ] X)ˣ) : X →L[ℂ] X) ((u : X →L[ℂ] X) y) = y :=
      DFunLike.congr_fun u.inv_mul y
    have hxy' : (u : X →L[ℂ] X) x = (u : X →L[ℂ] X) y := by simpa [hu] using hxy
    calc x = ((u⁻¹ : (X →L[ℂ] X)ˣ) : X →L[ℂ] X) ((u : X →L[ℂ] X) x) := hx.symm
      _ = ((u⁻¹ : (X →L[ℂ] X)ˣ) : X →L[ℂ] X) ((u : X →L[ℂ] X) y) := congrArg _ hxy'
      _ = y := hy
  exact allDerivablePoint_of_injective_or_denseRange h𝒩 hdim (Or.inl hinj)

/-- **Corollary 1.2** (`main.tex:138-141`): every invertible element (`IsUnit`) of
`BanachNest.nestAlgebra 𝒩` (`2 ≤ Module.rank ℂ X`) is an all-derivable point of
`BanachNest.nestAlgebra 𝒩`. -/
theorem corollary_1_2 (h𝒩 : BanachNest.IsNest 𝒩) (hdim : 2 ≤ Module.rank ℂ X)
    {Z : BanachNest.nestAlgebra 𝒩} (hZ : IsUnit Z) :
    IsAllDerivablePoint ℂ Z :=
  allDerivablePoint_of_isUnit_operator h𝒩 hdim (hZ.map (BanachNest.nestAlgebra 𝒩).val)

end MainResults

section NonVacuityWitnesses

/-- Non-degenerate finite-dimensional witness for Theorem 1.1 and Corollary 1.2 on
`Fin 2 → ℂ` with the non-trivial flag nest `BanachNest.fin2Chain ℂ` and non-scalar unipotent
operator `Z = 1 + e₀ ⊗ e₁*`. -/
theorem theorem_1_1_nonvacuous_witness :
    let e₀ : Fin 2 → ℂ := ![1, 0]
    let f₁ : StrongDual ℂ (Fin 2 → ℂ) := ContinuousLinearMap.proj 1
    let u : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) := f₁.smulRight e₀
    let Z_op : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) := 1 + u
    ∃ (Z : BanachNest.nestAlgebra (BanachNest.fin2Chain ℂ)),
      (Z : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) = Z_op ∧
      BanachNest.IsNest (BanachNest.fin2Chain ℂ) ∧
      2 ≤ Module.rank ℂ (Fin 2 → ℂ) ∧
      BanachNest.nestAlgebra (BanachNest.fin2Chain ℂ) ≠ ⊤ ∧
      Z ≠ 1 ∧
      IsUnit Z ∧
      Function.Injective (Z : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) ∧
      DenseRange (Z : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) ∧
      IsAllDerivablePoint ℂ Z := by
  intro e₀ f₁ u Z_op
  have h𝒩 : BanachNest.IsNest (BanachNest.fin2Chain ℂ) := BanachNest.isNest_fin2Chain ℂ
  have hdim : 2 ≤ Module.rank ℂ (Fin 2 → ℂ) := by simp
  have hne_top : BanachNest.nestAlgebra (BanachNest.fin2Chain ℂ) ≠ ⊤ := fun htop ↦
    BanachNest.smulRight_not_mem_nestAlgebra_fin2Chain ℂ (htop ▸ trivial)
  have hu_mem : u ∈ BanachNest.nestAlgebra (BanachNest.fin2Chain ℂ) :=
    BanachNest.smulRight_mem_nestAlgebra_fin2Chain ℂ
  have hu_sq : u * u = 0 := by
    rw [BanachNest.smulRight_sq]
    have hf0 : f₁ e₀ = 0 := rfl
    rw [hf0, zero_smul]
  let Z : BanachNest.nestAlgebra (BanachNest.fin2Chain ℂ) := ⟨Z_op, add_mem (one_mem _) hu_mem⟩
  let W : BanachNest.nestAlgebra (BanachNest.fin2Chain ℂ) := ⟨1 - u, sub_mem (one_mem _) hu_mem⟩
  have hZW : Z * W = 1 := by
    ext1
    change (1 + u) * (1 - u) = (1 : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ))
    calc (1 + u) * (1 - u) = (1 - u) + (u - u * u) := by
          rw [add_mul, one_mul, mul_sub, mul_one]
      _ = 1 := by rw [hu_sq, sub_zero, sub_add_cancel]
  have hWZ : W * Z = 1 := by
    ext1
    change (1 - u) * (1 + u) = (1 : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ))
    calc (1 - u) * (1 + u) = (1 + u) - (u + u * u) := by
          rw [sub_mul, one_mul, mul_add, mul_one]
      _ = 1 := by rw [hu_sq, add_zero, add_sub_cancel_right]
  have hunit : IsUnit Z := ⟨⟨Z, W, hZW, hWZ⟩, rfl⟩
  have hZne1 : Z ≠ 1 := fun h1 ↦ by
    have hev := DFunLike.congr_fun (congrArg Subtype.val h1) ![0, 1]
    have h0 : (![1, 0] : Fin 2 → ℂ) 0 = (0 : ℂ) := by
      have := congrArg (fun v : Fin 2 → ℂ ↦ v 0) hev
      simp [Z, Z_op, u, f₁, e₀] at this
    norm_num at h0
  have hinj : Function.Injective (Z : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) := fun x y hxy ↦ by
    have h1 := congrArg (fun v ↦ (W : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) v) hxy
    have hWZx : ((W * Z : BanachNest.nestAlgebra (BanachNest.fin2Chain ℂ)) :
        (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) x = x := by rw [hWZ]; rfl
    have hWZy : ((W * Z : BanachNest.nestAlgebra (BanachNest.fin2Chain ℂ)) :
        (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) y = y := by rw [hWZ]; rfl
    simpa [mul_apply_eq_comp] using hWZx.symm.trans (h1.trans hWZy)
  have hsurj : Function.Surjective (Z : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) := fun y ↦ by
    refine ⟨(W : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) y, ?_⟩
    have hZWy : ((Z * W : BanachNest.nestAlgebra (BanachNest.fin2Chain ℂ)) :
        (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)) y = y := by rw [hZW]; rfl
    simpa [mul_apply_eq_comp] using hZWy
  refine ⟨Z, rfl, h𝒩, hdim, hne_top, hZne1, hunit, hinj, hsurj.denseRange,
    corollary_1_2 h𝒩 hdim hunit⟩

/-- Non-degenerate infinite-dimensional Case-3 witness for Theorem 1.1 and Corollary 1.2 on
`lp (fun _ : ℤ ↦ ℂ) 1` with bilateral coordinate nest `l1IntNest` (`X₋ = X` and `{0}₊ = {0}`)
and non-scalar unipotent operator `Z = 1 + e₀ ⊗ e₁*`. -/
theorem theorem_1_1_infDim_nonvacuous_witness :
    let X := lp (fun _ : ℤ ↦ ℂ) 1
    let e₀ : X := lp.single (1 : ℝ≥0∞) (0 : ℤ) (1 : ℂ)
    let f₁ : StrongDual ℂ X := lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 1 (1 : ℤ)
    let u : X →L[ℂ] X := f₁.smulRight e₀
    let Z_op : X →L[ℂ] X := 1 + u
    ∃ (Z : BanachNest.nestAlgebra l1IntNest),
      (Z : X →L[ℂ] X) = Z_op ∧
      BanachNest.IsNest l1IntNest ∧
      ¬ FiniteDimensional ℂ X ∧
      2 ≤ Module.rank ℂ X ∧
      BanachNest.predSubspace l1IntNest ⊤ = ⊤ ∧
      BanachNest.succSubspace l1IntNest ⊥ = ⊥ ∧
      BanachNest.nestAlgebra l1IntNest ≠ ⊤ ∧
      Z ≠ 1 ∧
      IsUnit Z ∧
      Function.Injective (Z : X →L[ℂ] X) ∧
      DenseRange (Z : X →L[ℂ] X) ∧
      IsAllDerivablePoint ℂ Z := by
  intro X e₀ f₁ u Z_op
  obtain ⟨h𝒩, hdim, hpred, hsucc, -⟩ := errata_rightAnnihilatorSubspace_not_dense_l1_int
  have hinf : ¬ FiniteDimensional ℂ X := not_finiteDimensional_ambient h𝒩 hdim hsucc
  have hu_mem : u ∈ BanachNest.nestAlgebra l1IntNest := by
    rw [BanachNest.mem_nestAlgebra_iff]
    intro M hM x hx
    rw [mem_l1IntNest_iff] at hM
    rcases hM with rfl | rfl | ⟨n, rfl⟩
    · rw [ClosedSubmodule.mem_bot] at hx
      simp [hx]
    · trivial
    · by_cases hn : n ≤ 0
      · have hx1 : x 1 = 0 := mem_leTruncSubspace_iff.mp hx 1 (by omega)
        have hfx : f₁ x = 0 := by
          dsimp only [f₁]
          rw [lp.evalCLM_apply]
          exact hx1
        simp only [u, smulRight_apply, hfx, zero_smul]
        exact zero_mem _
      · have hn_pos : 0 < n := lt_of_not_ge hn
        exact (leTruncSubspace 1 n).smul_mem (f₁ x) (single_mem_leTrunc_of_lt hn_pos (1 : ℂ))
  have hne_top : BanachNest.nestAlgebra l1IntNest ≠ ⊤ := fun htop ↦ by
    let e₁ : X := lp.single (1 : ℝ≥0∞) (1 : ℤ) (1 : ℂ)
    let f₀ : StrongDual ℂ X := lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 1 (0 : ℤ)
    have hmem : f₀.smulRight e₁ ∈ BanachNest.nestAlgebra l1IntNest := htop ▸ trivial
    have he0 : e₀ ∈ leTruncSubspace (ι := ℤ) 1 (1 : ℤ) :=
      single_mem_leTrunc_of_lt (by norm_num : (0 : ℤ) < 1) (1 : ℂ)
    have happ := BanachNest.mem_nestAlgebra_iff.mp hmem (leTruncSubspace 1 (1 : ℤ))
      (mem_l1IntNest_iff.mpr (Or.inr (Or.inr ⟨1, rfl⟩))) e₀ he0
    have h1 := mem_leTruncSubspace_iff.mp happ 1 le_rfl
    have hf0e0 : f₀ e₀ = 1 := by
      dsimp only [f₀, e₀]
      rw [lp.evalCLM_apply]
      simp
    simp only [smulRight_apply, hf0e0, one_smul, e₁, lp.coeFn_single, Pi.single_eq_same] at h1
    exact one_ne_zero h1
  have hu_sq : u * u = 0 := by
    rw [BanachNest.smulRight_sq]
    have hf1e0 : f₁ e₀ = 0 := by
      dsimp only [f₁, e₀]
      rw [lp.evalCLM_apply]
      simp
    rw [hf1e0, zero_smul]
  let Z : BanachNest.nestAlgebra l1IntNest := ⟨Z_op, add_mem (one_mem _) hu_mem⟩
  let W : BanachNest.nestAlgebra l1IntNest := ⟨1 - u, sub_mem (one_mem _) hu_mem⟩
  have hZW : Z * W = 1 := by
    ext1
    change (1 + u) * (1 - u) = (1 : X →L[ℂ] X)
    calc (1 + u) * (1 - u) = (1 - u) + (u - u * u) := by
          rw [add_mul, one_mul, mul_sub, mul_one]
      _ = 1 := by rw [hu_sq, sub_zero, sub_add_cancel]
  have hWZ : W * Z = 1 := by
    ext1
    change (1 - u) * (1 + u) = (1 : X →L[ℂ] X)
    calc (1 - u) * (1 + u) = (1 + u) - (u + u * u) := by
          rw [sub_mul, one_mul, mul_add, mul_one]
      _ = 1 := by rw [hu_sq, add_zero, add_sub_cancel_right]
  have hunit : IsUnit Z := ⟨⟨Z, W, hZW, hWZ⟩, rfl⟩
  have hZne1 : Z ≠ 1 := fun h1 ↦ by
    let e₁ : X := lp.single (1 : ℝ≥0∞) (1 : ℤ) (1 : ℂ)
    have hev := DFunLike.congr_fun (congrArg Subtype.val h1) e₁
    have hval := congrArg (fun x : X ↦ x 0) hev
    have hf1e1 : f₁ e₁ = 1 := by
      dsimp only [f₁, e₁]
      rw [lp.evalCLM_apply]
      simp
    have he10 : e₁ 0 = 0 := by simp [e₁]
    simp only [Z, Z_op, add_apply, one_apply_eq_self, u, smulRight_apply, hf1e1, one_smul,
      lp.coeFn_add, Pi.add_apply, he10, zero_add, e₀, lp.coeFn_single, Pi.single_eq_same] at hval
    exact one_ne_zero hval
  have hinj : Function.Injective (Z : X →L[ℂ] X) := fun x y hxy ↦ by
    have h1 := congrArg (fun v ↦ (W : X →L[ℂ] X) v) hxy
    have hWZx : ((W * Z : BanachNest.nestAlgebra l1IntNest) : X →L[ℂ] X) x = x := by
      rw [hWZ]; rfl
    have hWZy : ((W * Z : BanachNest.nestAlgebra l1IntNest) : X →L[ℂ] X) y = y := by
      rw [hWZ]; rfl
    simpa [mul_apply_eq_comp] using hWZx.symm.trans (h1.trans hWZy)
  have hsurj : Function.Surjective (Z : X →L[ℂ] X) := fun y ↦ by
    refine ⟨(W : X →L[ℂ] X) y, ?_⟩
    have hZWy : ((Z * W : BanachNest.nestAlgebra l1IntNest) : X →L[ℂ] X) y = y := by
      rw [hZW]; rfl
    simpa [mul_apply_eq_comp] using hZWy
  refine ⟨Z, rfl, h𝒩, hinf, hdim, hpred, hsucc, hne_top, hZne1, hunit, hinj, hsurj.denseRange,
    corollary_1_2 h𝒩 hdim hunit⟩

end NonVacuityWitnesses

end Papers.arxiv_1311_5276
