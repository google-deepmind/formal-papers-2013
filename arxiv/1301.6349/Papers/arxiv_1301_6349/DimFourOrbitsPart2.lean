module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Hegazi, H. Abdelwahab, "Construction
   of Nilpotent Jordan Algebras Over any Arbitrary Fields", arXiv:1301.6349v4,
   https://arxiv.org/abs/1301.6349. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1301_6349.ModelsDimFourProps
public import Papers.arxiv_1301_6349.DimThreeClassification

import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Orbit 3: Four-Dimensional Central Extensions of `J33 α` and `J33Alt`

Formalization of Orbit 3 of Section 7.4 (`main.tex`,
`arXiv:1301.6349v4`). Source discrepancies: the `Aut(J33^α)` diagonal condition omits `α` on
`a₁₂² + α a₂₂² = α a₃₃` (repaired in `aut_J33_iff`); intermediate cocycle action formulas have
typos; the real orbit table temporarily shifts labels before the final real classification
theorems.
-/

public section

namespace Papers.arxiv_1301_6349

open CommJordan
open LinearMap (BilinAlg ofBilinAlg)
open NonAssocAlgebra (annihilator)

universe u v

section Helpers
private theorem bilinAlg_ext_fin {K : Type u} [CommRing K] {n : ℕ}
    {μ : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K)} {x y : BilinAlg μ}
    (h : ∀ i : Fin n, x.val i = y.val i) : x = y := BilinAlg.ext (funext h)
private theorem bilinAlg_ext_fin3 {K : Type u} [CommRing K]
    {μ : (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K)} {x y : BilinAlg μ}
    (h0 : x.val 0 = y.val 0) (h1 : x.val 1 = y.val 1) (h2 : x.val 2 = y.val 2) : x = y :=
  bilinAlg_ext_fin fun i ↦ by fin_cases i <;> [exact h0; exact h1; exact h2]
private theorem exists_centralExt_comap {K : Type u} [Field K] {J A : Type*}
    [NonUnitalNonAssocCommRing J] [Module K J] [IsScalarTower K J J] [SMulCommClass K J J]
    [IsCommJordan J] [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A]
    [SMulCommClass K A A] (hZ : Module.finrank K (annihilator K J) = 1)
    (eQ : (J ⧸ annihilatorIdeal K J) ≃ₙₐ[K] A) :
    ∃ θ : cocycleSubmodule K A (Fin 1 → K),
      annihilator K A ⊓ cocycleRadical (θ : A →ₗ[K] A →ₗ[K] (Fin 1 → K)) = ⊥ ∧
        Nonempty (CentralExt θ ≃ₙₐ[K] J) := by
  have : FiniteDimensional K (annihilator K J) := Module.finite_of_finrank_pos (by rw [hZ]; omega)
  obtain ⟨θ₀, hθ₀, ⟨Φ₀⟩⟩ := CentralExt.exists_equiv_fin_quotient_annihilator (K := K) (J := J) hZ
  exact ⟨comapCocycle eQ.symm θ₀, by rw [comapCocycle_coe,
    annihilator_inf_cocycleRadical_comapBilin, hθ₀, Submodule.comap_bot,
    LinearMap.ker_eq_bot.mpr eQ.symm.injective],
    ⟨(CentralExt.equivOfEquiv eQ (LinearEquiv.refl K (Fin 1 → K)) θ₀).trans Φ₀⟩⟩
private theorem linearIndependent_centralExt_triang {K : Type u} [Field K] {A : Type*}
    [NonUnitalNonAssocCommRing A] [Module K A] (f : A →ₗ[K] (Fin 3 → K))
    (θ : cocycleSubmodule K A (Fin 1 → K)) (v : Fin 4 → CentralExt θ)
    (h20 : f (v 2).base 0 = 0) (h21 : f (v 2).base 1 = 0) (h22 : f (v 2).base 2 ≠ 0)
    (h3b : (v 3).base = 0) (h3c : (v 3).center 0 ≠ 0)
    (hdet : f (v 0).base 0 * f (v 1).base 1 - f (v 0).base 1 * f (v 1).base 0 ≠ 0) :
    LinearIndependent K v := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hb k : c 0 * f (v 0).base k + c 1 * f (v 1).base k + c 2 * f (v 2).base k = 0 := by
    simpa [Fin.sum_univ_four, h3b] using congrArg (fun p : CentralExt θ ↦ f p.base k) hc
  have hb0 : c 0 * f (v 0).base 0 + c 1 * f (v 1).base 0 = 0 := by simpa [h20] using hb 0
  have hb1 : c 0 * f (v 0).base 1 + c 1 * f (v 1).base 1 = 0 := by simpa [h21] using hb 1
  have h2d {x : K} (a b : K) (h : x * (f (v 0).base 0 * f (v 1).base 1 -
      f (v 0).base 1 * f (v 1).base 0) = a * (c 0 * f (v 0).base 0 + c 1 * f (v 1).base 0) +
      b * (c 0 * f (v 0).base 1 + c 1 * f (v 1).base 1)) : x = 0 :=
    (mul_eq_zero.mp (by rw [h, hb0, hb1]; ring)).resolve_right hdet
  have hc0 : c 0 = 0 := h2d (f (v 1).base 1) (-f (v 1).base 0) (by ring)
  have hc1 : c 1 = 0 := h2d (-f (v 0).base 1) (f (v 0).base 0) (by ring)
  have hc2 : c 2 = 0 := (mul_eq_zero.mp <| by simpa [hc0, hc1] using hb 2).resolve_right h22
  have hc3 : c 3 = 0 := (mul_eq_zero.mp <| by
    simpa [Fin.sum_univ_four, hc0, hc1, hc2] using
      congrArg (fun p : CentralExt θ ↦ p.center 0) hc).resolve_right h3c
  intro i; fin_cases i <;> assumption
private noncomputable def centralExtEquivFin4 {K : Type u} [Field K] {A B : Type*}
    [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [NonUnitalNonAssocCommRing B] [Module K B] [IsScalarTower K B B]
    [SMulCommClass K B B] (hA : Module.finrank K A = 3) (θ : cocycleSubmodule K A (Fin 1 → K))
    (v : Fin 4 → CentralExt θ) (hlin : LinearIndependent K v) (bB : Module.Basis (Fin 4) K B)
    (c00 c11 c01 c02 c12 : K) (h00 : v 0 * v 0 = c00 • v 2) (h11 : v 1 * v 1 = c11 • v 2)
    (h01 : v 0 * v 1 = c01 • v 3) (h02 : v 0 * v 2 = c02 • v 3) (h12 : v 1 * v 2 = c12 • v 3)
    (h22 : v 2 * v 2 = 0) (h3b : (v 3).base = 0) (hB : bB 0 * bB 0 = c00 • bB 2 ∧
      bB 1 * bB 1 = c11 • bB 2 ∧ bB 0 * bB 1 = c01 • bB 3 ∧ bB 0 * bB 2 = c02 • bB 3 ∧
      bB 1 * bB 2 = c12 • bB 3 ∧ bB 2 * bB 2 = 0 ∧ ∀ x : B, x * bB 3 = 0) :
    CentralExt θ ≃ₙₐ[K] B := by
  obtain ⟨hB00, hB11, hB01, hB02, hB12, hB22, hB3⟩ := hB
  have : Module.Finite K A := Module.finite_of_finrank_pos (by rw [hA]; omega)
  let bA := basisOfLinearIndependentOfCardEqFinrank hlin
    (by rw [(CentralExt.toProdLinearEquiv (R := K) θ).finrank_eq, Module.finrank_prod, hA,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_fin])
  let e : CentralExt θ ≃ₗ[K] B := bA.equiv bB (Equiv.refl (Fin 4))
  have hbk k : bA k = v k := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hlin _) k
  have hev k : e (v k) = bB k := hbk k ▸ Module.Basis.equiv_apply bA k bB (Equiv.refl (Fin 4))
  have hv3 (x : CentralExt θ) : x * v 3 = 0 := CentralExt.ext (by simp [h3b]) (by simp [h3b])
  have hmul_basis (i j : Fin 4) : e (v i * v j) = bB i * bB j := by
    match i, j with
    | 0, 0 => rw [h00, map_smul, hev, hB00] | 0, 1 => rw [h01, map_smul, hev, hB01]
    | 0, 2 => rw [h02, map_smul, hev, hB02] | 1, 1 => rw [h11, map_smul, hev, hB11]
    | 1, 2 => rw [h12, map_smul, hev, hB12] | 2, 2 => rw [h22, map_zero, hB22]
    | 1, 0 => rw [mul_comm (v 1), h01, map_smul, hev, mul_comm (bB 1), hB01]
    | 2, 0 => rw [mul_comm (v 2), h02, map_smul, hev, mul_comm (bB 2), hB02]
    | 2, 1 => rw [mul_comm (v 2), h12, map_smul, hev, mul_comm (bB 2), hB12]
    | 0, 3 | 1, 3 | 2, 3 => rw [hv3, map_zero, hB3]
    | 3, 0 | 3, 1 | 3, 2 | 3, 3 => rw [mul_comm (v 3), hv3, map_zero, mul_comm (bB 3), hB3]
  have hrepr x : ∑ i : Fin 4, bA.repr x i • v i = x := by simpa [hbk] using bA.sum_repr x
  exact { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv,
          map_add' := map_add e, map_smul' := map_smul e, map_mul' := fun x y ↦ by
            conv_lhs => rw [← hrepr x, ← hrepr y]
            conv_rhs => rw [← hrepr x, ← hrepr y]
            simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum,
              map_smul, hmul_basis, hev] }
private noncomputable def centralExtEquivJ48 {K : Type u} [Field K] {A : Type*}
    [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (hA : Module.finrank K A = 3) (θ : cocycleSubmodule K A (Fin 1 → K))
    (v : Fin 4 → CentralExt θ) (hlin : LinearIndependent K v) (γ : K) (h00 : v 0 * v 0 = v 2)
    (h11 : v 1 * v 1 = γ • v 2) (h01 : v 0 * v 1 = 0) (h02 : v 0 * v 2 = v 3)
    (h12 : v 1 * v 2 = 0) (h22 : v 2 * v 2 = 0) (h3b : (v 3).base = 0) :
    CentralExt θ ≃ₙₐ[K] J48 K γ :=
  centralExtEquivFin4 hA θ v hlin (j48Basis K γ) 1 γ 0 1 0 (by simpa using h00) h11
    (by simpa using h01) (by simpa using h02) (by simpa using h12) h22 h3b
    (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ ↦ ?_⟩ <;>
          exact bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp)
private theorem centralExt_mul_D {K : Type u} [Field K] {A : Type*} [NonUnitalNonAssocCommRing A]
    [Module K A] (θ : cocycleSubmodule K A (Fin 1 → K)) (p q : CentralExt θ) (c : K)
    (hb : p.base * q.base = 0) (hc : θ.1 p.base q.base 0 = c) :
    p * q = c • (⟨0, fun _ ↦ 1⟩ : CentralExt θ) :=
  CentralExt.ext (by simpa using hb) (funext (Fin.forall_fin_one.mpr (by simpa using hc)))
private def swap01Equiv {K : Type u} [CommRing K]
    {μ : (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K)}
    (h : ∀ x y : Fin 3 → K, μ x y 2 = μ ![x 1, x 0, x 2] ![y 1, y 0, y 2] 2)
    (h01 : ∀ x y : Fin 3 → K, μ x y 0 = 0 ∧ μ x y 1 = 0) : BilinAlg μ ≃ₙₐ[K] BilinAlg μ := {
  toFun x := ⟨![x.val 1, x.val 0, x.val 2]⟩, invFun x := ⟨![x.val 1, x.val 0, x.val 2]⟩
  left_inv _ := bilinAlg_ext_fin3 rfl rfl rfl, right_inv _ := bilinAlg_ext_fin3 rfl rfl rfl
  map_mul' x y := bilinAlg_ext_fin3 (by simp [h01]) (by simp [h01]) (h x.val y.val)
  map_add' _ _ := bilinAlg_ext_fin3 rfl rfl rfl, map_smul' _ _ := bilinAlg_ext_fin3 rfl rfl rfl }
private theorem comapCocycle_equiv {K : Type u} [Field K] {A : Type*}
    [NonUnitalNonAssocCommRing A] [Module K A]
    (e : A ≃ₙₐ[K] A) (b₀ b₁ b₂ : A) (h0 : e b₀ = b₁) (h2 : e b₂ = b₂)
    (θ : cocycleSubmodule K A (Fin 1 → K)) (hθ : θ.1 b₁ b₂ 0 ≠ 0) :
    ∃ η : cocycleSubmodule K A (Fin 1 → K),
      η.1 b₀ b₂ 0 ≠ 0 ∧ Nonempty (CentralExt θ ≃ₙₐ[K] CentralExt η) :=
  ⟨comapCocycle e θ, by rw [comapCocycle_coe, comapBilin_apply, h0, h2]; exact hθ,
    ⟨(CentralExt.equivOfEquiv e.symm (LinearEquiv.refl K (Fin 1 → K)) θ).symm⟩⟩
private theorem theta_fin3_nondeg {K : Type u} [Field K] {A : Type*}
    [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis (Fin 3) K A) (hZ : annihilator K A = Submodule.span K {b 2})
    (θ : cocycleSubmodule K A (Fin 1 → K)) (h22 : θ.1 (b 2) (b 2) 0 = 0)
    (hθ : annihilator K A ⊓ cocycleRadical θ.1 = ⊥) :
    θ.1 (b 0) (b 2) 0 ≠ 0 ∨ θ.1 (b 1) (b 2) 0 ≠ 0 := by
  by_contra h0; push Not at h0
  refine b.ne_zero 2 ((Submodule.mem_bot K).mp (hθ ▸ Submodule.mem_inf.mpr
    ⟨hZ ▸ Submodule.subset_span rfl, mem_cocycleRadical_iff.mpr fun y ↦ funext
      (Fin.forall_fin_one.mpr <| by
        change θ.1 (b 2) y 0 = 0; conv_lhs => rw [← b.sum_repr y, Fin.sum_univ_three]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, (isJordanCocycle_of_mem θ).1 (b 2), h22, h0.1, h0.2,
          mul_zero, add_zero])⟩))
private theorem lc3_mul {K : Type u} [CommRing K] {R : Type*}
    [NonUnitalNonAssocCommRing R] [Module K R] [IsScalarTower K R R] [SMulCommClass K R R]
    {A₁ B₁ C₁ D : R} {β α₃ α₄ : K} (hAA : A₁ * A₁ = 0) (hBB : B₁ * B₁ = β • D)
    (hAB : A₁ * B₁ = C₁) (hAC : A₁ * C₁ = α₃ • D) (hBC : B₁ * C₁ = α₄ • D) (hCC : C₁ * C₁ = 0)
    {a₀ b₀ c₀ a₁ b₁ c₁ : K} (c₂ d₂ : K) (hc : a₀ * b₁ + b₀ * a₁ = c₂)
    (hd : b₀ * b₁ * β + (a₀ * c₁ + c₀ * a₁) * α₃ + (b₀ * c₁ + c₀ * b₁) * α₄ = d₂) :
    (a₀ • A₁ + b₀ • B₁ + c₀ • C₁) * (a₁ • A₁ + b₁ • B₁ + c₁ • C₁) = c₂ • C₁ + d₂ • D := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_comm B₁ A₁, mul_comm C₁ A₁,
    mul_comm C₁ B₁, hAA, hBB, hAB, hAC, hBC, hCC, smul_zero, add_zero, zero_add, smul_add,
    smul_smul]; rw [← hc, ← hd]; module
private def upper3Fun {K : Type u} [CommRing K] (M : Matrix (Fin 3) (Fin 3) K) (x : Fin 3 → K) :
    Fin 3 → K :=
  ![M 0 0 * x 0 + M 0 1 * x 1, M 1 0 * x 0 + M 1 1 * x 1, M 2 0 * x 0 + M 2 1 * x 1 + M 2 2 * x 2]
private noncomputable def matrix3UpperAlgEquiv {K : Type u} [Field K]
    {μ : (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K)} (M : Matrix (Fin 3) (Fin 3) K)
    (hd3 : M 2 2 ≠ 0) (hδ : M 0 0 * M 1 1 - M 1 0 * M 0 1 ≠ 0)
    (hm01 : ∀ x y : BilinAlg μ, (x * y).val 0 = 0 ∧ (x * y).val 1 = 0)
    (hm2 : ∀ x y : BilinAlg μ,
      M 2 2 * (x * y).val 2 = (⟨upper3Fun M x.val⟩ * ⟨upper3Fun M y.val⟩ : BilinAlg μ).val 2) :
    BilinAlg μ ≃ₙₐ[K] BilinAlg μ :=
  let δ := M 0 0 * M 1 1 - M 1 0 * M 0 1
  { toFun := fun x ↦ ⟨upper3Fun M x.val⟩
    invFun := fun y ↦ let u0 := δ⁻¹ * (M 1 1 * y.val 0 - M 0 1 * y.val 1)
      let u1 := δ⁻¹ * (-M 1 0 * y.val 0 + M 0 0 * y.val 1)
      ⟨![u0, u1, (M 2 2)⁻¹ * (y.val 2 - M 2 0 * u0 - M 2 1 * u1)]⟩
    left_inv := fun _ ↦ bilinAlg_ext_fin fun i ↦ by
      fin_cases i <;> dsimp [upper3Fun, δ] <;> field_simp [hδ, hd3] <;> ring
    right_inv := fun _ ↦ bilinAlg_ext_fin fun i ↦ by
      fin_cases i <;> dsimp [upper3Fun, δ] <;> field_simp [hδ, hd3] <;> ring
    map_mul' := fun x y ↦ bilinAlg_ext_fin3 (by simp [upper3Fun, hm01])
      (by simp [upper3Fun, hm01]) (by
        change M 2 0 * (x * y).val 0 + M 2 1 * (x * y).val 1 + M 2 2 * (x * y).val 2 = _
        rw [(hm01 x y).1, (hm01 x y).2]; simp only [mul_zero, zero_add]; exact hm2 x y)
    map_add' := fun _ _ ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp [upper3Fun] <;> ring
    map_smul' := fun _ _ ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp [upper3Fun] <;> ring }
end Helpers

/-! ### Section 7.4 Remark: Isomorphism Between `J33 K 1` and `J33Alt K` -/

section RemarkIsomorphism
/-- When `2` is invertible in `K` and `σ : K` satisfies `σ ^ 2 + 1 = 0`, `J33 K 1 ≃ₙₐ[K] J33Alt K`
(Section 7.4, Orbit 3 remark). -/
theorem equiv_J33Alt_J33_of_sq_add_one {K : Type u} [Field K] [Invertible (2 : K)] {σ : K}
    (hσ : σ ^ 2 + 1 = 0) : Nonempty (J33 K 1 ≃ₙₐ[K] J33Alt K) := by
  have hσ2 : σ ^ 2 = -1 := eq_neg_of_add_eq_zero_left hσ
  have hσ_mul (y : K) : σ * (σ * y) = -y := by rw [← mul_assoc, ← sq, hσ2, neg_one_mul]
  let h₂ : K := ⅟(2 : K)
  have h2 : (2 : K) ≠ 0 := Invertible.ne_zero 2; have hinv2 : h₂ = 2⁻¹ := invOf_eq_inv 2
  exact ⟨{
    toFun := fun x ↦ ⟨![h₂ * (x.val 0 - σ * x.val 1), h₂ * (x.val 0 + σ * x.val 1), h₂ * x.val 2]⟩
    invFun := fun u ↦ ⟨![u.val 0 + u.val 1, σ * (u.val 0 - u.val 1), 2 * u.val 2]⟩
    left_inv := fun x ↦ bilinAlg_ext_fin3 (by dsimp; rw [hinv2]; field_simp [h2]; ring)
      (by dsimp; rw [show σ * (h₂ * (x.val 0 - σ * x.val 1) - h₂ * (x.val 0 + σ * x.val 1)) =
            -(2 * h₂ * (σ * (σ * x.val 1))) by ring, hσ_mul, mul_invOf_self]; ring)
      (by dsimp; rw [← mul_assoc, mul_invOf_self, one_mul])
    right_inv := fun _ ↦ bilinAlg_ext_fin3 (by dsimp; rw [hσ_mul, hinv2]; field_simp [h2]; ring)
      (by dsimp; rw [hσ_mul, hinv2]; field_simp [h2]; ring)
      (by dsimp; rw [← mul_assoc, invOf_mul_self, one_mul])
    map_mul' := fun x y ↦ bilinAlg_ext_fin3 (by simp) (by simp) (by
      simp only [BilinAlg.mul_val, j33AltMul_apply_2, j33Mul_apply_2, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_mul]; dsimp
      rw [show x.val 0 * y.val 0 + x.val 1 * y.val 1 =
        x.val 0 * y.val 0 - σ ^ 2 * (x.val 1 * y.val 1) by rw [hσ2]; ring, hinv2]
      field_simp [h2]; ring)
    map_add' := fun _ _ ↦ bilinAlg_ext_fin3 (by simp; ring) (by simp; ring) (by simp; ring)
    map_smul' := fun _ _ ↦ bilinAlg_ext_fin3 (by simp; ring) (by simp; ring) (by simp; ring) }⟩
end RemarkIsomorphism

/-! ### True `Aut(J33 K α)` and `Aut(J33Alt K)` Characterizations -/

section Automorphisms
private theorem aut_fin3_annihilator {K : Type u} [Field K] {A : Type*}
    [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis (Fin 3) K A) (f : A ≃ₗ[K] (Fin 3 → K))
    (hb : ∀ j i : Fin 3, (f (b j)) i = (Pi.single j (1 : K) : Fin 3 → K) i)
    (hZ : annihilator K A = Submodule.span K {b 2}) (Φ : A ≃ₙₐ[K] A)
    (M : Matrix (Fin 3) (Fin 3) K) (hΦ : ∀ i j : Fin 3, (f (Φ (b j))) i = M i j) :
    M 0 2 = 0 ∧ M 1 2 = 0 ∧ M 2 2 ≠ 0 := by
  have hmem : Φ (b 2) ∈ annihilator K A :=
    (NonAssocAlgebra.annihilator_map Φ).symm ▸ ⟨b 2, hZ ▸ Submodule.subset_span rfl, rfl⟩
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hZ ▸ hmem)
  refine ⟨by rw [← hΦ 0 2, ← hr, map_smul]; simp [hb],
    by rw [← hΦ 1 2, ← hr, map_smul]; simp [hb],
    (by rw [← hΦ 2 2, ← hr, map_smul]; simp [hb] : M 2 2 = r).symm ▸ fun h0 ↦
      b.ne_zero 2 (Φ.injective (by change Φ (b 2) = Φ 0; rw [← hr, h0, zero_smul, map_zero]))⟩

/-- Characterization of `Aut(J33 K α)` (`α ≠ 0`, Section 7.4, Orbit 3, correcting the omitted
factor `α` on `a₁₂² + α a₂₂² = α a₃₃`). -/
theorem aut_J33_iff {K : Type u} [Field K] {α : K} (hα : α ≠ 0) (M : Matrix (Fin 3) (Fin 3) K) :
    (∃ Φ : J33 K α ≃ₙₐ[K] J33 K α, ∀ i j : Fin 3, (Φ (j33Basis K α j)).val i = M i j) ↔
      M 0 2 = 0 ∧ M 1 2 = 0 ∧ M 0 0 ^ 2 + α * M 1 0 ^ 2 = M 2 2 ∧
        M 0 1 ^ 2 + α * M 1 1 ^ 2 = α * M 2 2 ∧ M 0 0 * M 0 1 + α * (M 1 0 * M 1 1) = 0 ∧
        M 2 2 * (M 0 0 * M 1 1 - M 1 0 * M 0 1) ≠ 0 := by
  constructor
  · rintro ⟨Φ, hΦ⟩; let b := j33Basis K α
    obtain ⟨h02, h12, hm22⟩ := aut_fin3_annihilator b (ofBilinAlg (j33Mul K α))
      (fun _ _ ↦ by simp [b]) (annihilator_J33 K hα) Φ M hΦ
    have hmul i j : (Φ (b i * b j)).val 2 = M 0 i * M 0 j + α * (M 1 i * M 1 j) := by
      simp [b, map_mul, hΦ]
    have hb00 : b 0 * b 0 = b 2 := bilinAlg_ext_fin3 (by simp [b]) (by simp [b]) (by simp [b])
    have hb11 : b 1 * b 1 = α • b 2 := bilinAlg_ext_fin3 (by simp [b]) (by simp [b]) (by simp [b])
    have hb01 : b 0 * b 1 = 0 := bilinAlg_ext_fin3 (by simp [b]) (by simp [b]) (by simp [b])
    have h00 : M 0 0 ^ 2 + α * M 1 0 ^ 2 = M 2 2 := by rw [sq, sq, ← hmul 0 0, hb00, hΦ]
    have h11 : M 0 1 ^ 2 + α * M 1 1 ^ 2 = α * M 2 2 := by
      rw [sq, sq, ← hmul 1 1, hb11, map_smul, BilinAlg.smul_val, Pi.smul_apply, smul_eq_mul, hΦ]
    have h01 : M 0 0 * M 0 1 + α * (M 1 0 * M 1 1) = 0 := by rw [← hmul 0 1, hb01, map_zero]; rfl
    refine ⟨h02, h12, h00, h11, h01, mul_ne_zero hm22 fun hd ↦ mul_ne_zero hα (pow_ne_zero 2 hm22)
      (by linear_combination -(M 0 1 ^ 2 + α * M 1 1 ^ 2) * h00 - M 2 2 * h11 +
        (M 0 0 * M 0 1 + α * (M 1 0 * M 1 1)) * h01 + α * (M 0 0 * M 1 1 - M 1 0 * M 0 1) * hd)⟩
  · rintro ⟨h02, h12, h00, h11, h01, hdet⟩; obtain ⟨hd3, hδ⟩ := mul_ne_zero_iff.mp hdet
    refine ⟨matrix3UpperAlgEquiv M hd3 hδ (fun _ _ ↦ ⟨by simp, by simp⟩) fun x y ↦ ?_,
      fun i j ↦ by fin_cases i <;> fin_cases j <;>
        simp [matrix3UpperAlgEquiv, upper3Fun, h02, h12]⟩
    simp only [BilinAlg.mul_val, j33Mul_apply_2]; dsimp [upper3Fun]
    linear_combination -(x.val 0 * y.val 0) * h00 - (x.val 1 * y.val 1) * h11 -
      (x.val 0 * y.val 1 + x.val 1 * y.val 0) * h01

/-- Characterization of `Aut(J33Alt K)` when `2` is invertible (Section 7.4, Orbit 3 remark). -/
theorem aut_J33Alt_iff {K : Type u} [Field K] [Invertible (2 : K)]
    (M : Matrix (Fin 3) (Fin 3) K) :
    (∃ Φ : J33Alt K ≃ₙₐ[K] J33Alt K, ∀ i j : Fin 3, (Φ (j33AltBasis K j)).val i = M i j) ↔
      M 0 2 = 0 ∧ M 1 2 = 0 ∧ M 2 2 = M 0 0 * M 1 1 + M 1 0 * M 0 1 ∧
        M 0 0 * M 1 0 = 0 ∧ M 0 1 * M 1 1 = 0 ∧
        M 0 0 ^ 2 * M 1 1 ^ 2 - M 0 1 ^ 2 * M 1 0 ^ 2 ≠ 0 := by
  constructor
  · rintro ⟨Φ, hΦ⟩; let b := j33AltBasis K
    obtain ⟨h02, h12, hm22⟩ := aut_fin3_annihilator b (ofBilinAlg (j33AltMul K))
      (fun _ _ ↦ by simp [b]) (annihilator_J33Alt K) Φ M hΦ
    have hmul i j : (Φ (b i * b j)).val 2 = M 0 i * M 1 j + M 1 i * M 0 j := by
      simp [b, map_mul, hΦ]
    have hdiag k (hk : b k * b k = 0) : M 0 k * M 1 k = 0 := (mul_eq_zero.mp (by
      rw [show (2 : K) * (M 0 k * M 1 k) = M 0 k * M 1 k + M 1 k * M 0 k by ring,
        ← hmul k k, hk, map_zero]; rfl)).resolve_left (Invertible.ne_zero (2 : K))
    have hm00 := hdiag 0 (bilinAlg_ext_fin3 (by simp [b]) (by simp [b]) (by simp [b]))
    have hm11 := hdiag 1 (bilinAlg_ext_fin3 (by simp [b]) (by simp [b]) (by simp [b]))
    have hb01 : b 0 * b 1 = b 2 := bilinAlg_ext_fin3 (by simp [b]) (by simp [b]) (by simp [b])
    have h01 : M 2 2 = M 0 0 * M 1 1 + M 1 0 * M 0 1 := by rw [← hmul 0 1, hb01, hΦ]
    refine ⟨h02, h12, h01, hm00, hm11, fun h ↦ pow_ne_zero 4 hm22 (by
      rw [h01]; linear_combination (M 0 0 ^ 2 * M 1 1 ^ 2 - M 0 1 ^ 2 * M 1 0 ^ 2) * h +
        4 * (M 0 0 * M 1 1 + M 1 0 * M 0 1) ^ 2 * (M 0 1 * M 1 1) * hm00)⟩
  · rintro ⟨h02, h12, h22, h00, h11, hdet⟩
    have hprod : M 2 2 * (M 0 0 * M 1 1 - M 1 0 * M 0 1) ≠ 0 := by
      rw [h22]; simpa [show (M 0 0 * M 1 1 + M 1 0 * M 0 1) * (M 0 0 * M 1 1 - M 1 0 * M 0 1) =
        M 0 0 ^ 2 * M 1 1 ^ 2 - M 0 1 ^ 2 * M 1 0 ^ 2 by ring] using hdet
    obtain ⟨hd3, hδ⟩ := mul_ne_zero_iff.mp hprod
    refine ⟨matrix3UpperAlgEquiv M hd3 hδ (fun _ _ ↦ ⟨by simp, by simp⟩) fun x y ↦ ?_,
      fun i j ↦ by fin_cases i <;> fin_cases j <;>
        simp [matrix3UpperAlgEquiv, upper3Fun, h02, h12]⟩
    simp only [BilinAlg.mul_val, j33AltMul_apply_2]; dsimp [upper3Fun]
    linear_combination (x.val 0 * y.val 1 + x.val 1 * y.val 0) * h22 -
      2 * (x.val 0 * y.val 0) * h00 - 2 * (x.val 1 * y.val 1) * h11
end Automorphisms

/-! ### 1-Dimensional Central Extensions of `J33Alt K` (Section 7.4, Orbit 3 Remark) -/

section J33AltExtensions
private theorem theta_j33Alt_e2_e2_eq_zero {K : Type u} [Field K] [Invertible (2 : K)]
    (θ : cocycleSubmodule K (J33Alt K) (Fin 1 → K)) :
    θ.1 (j33AltBasis K 2) (j33AltBasis K 2) 0 = 0 := by
  let e₀ := j33AltBasis K 0; let e₁ := j33AltBasis K 1; let e₂ := j33AltBasis K 2
  have h1 : (e₀ + e₁) * (e₀ + e₁) = (2 : K) • e₂ :=
    bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp [e₀, e₁, e₂]; ring
  have h2 : (e₀ + e₁) * e₀ = e₂ := bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp [e₀, e₁, e₂]
  have h3 : ((2 : K) • e₂) * e₀ = 0 := bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp [e₂]
  have hcoc := congrFun ((isJordanCocycle_of_mem θ).2 (e₀ + e₁) e₀) 0; rw [h1, h2, h3] at hcoc
  exact (mul_eq_zero.mp (by simpa using hcoc)).resolve_left (Invertible.ne_zero (2 : K))
private theorem theta_j33Alt_val {K : Type u} [Field K] [Invertible (2 : K)]
    (θ : cocycleSubmodule K (J33Alt K) (Fin 1 → K)) (x y : J33Alt K) :
    θ.1 x y 0 = θ.1 (j33AltBasis K 0) (j33AltBasis K 0) 0 * (x.val 0 * y.val 0) +
      θ.1 (j33AltBasis K 1) (j33AltBasis K 1) 0 * (x.val 1 * y.val 1) +
      θ.1 (j33AltBasis K 0) (j33AltBasis K 1) 0 * (x.val 0 * y.val 1 + x.val 1 * y.val 0) +
      θ.1 (j33AltBasis K 0) (j33AltBasis K 2) 0 * (x.val 0 * y.val 2 + x.val 2 * y.val 0) +
      θ.1 (j33AltBasis K 1) (j33AltBasis K 2) 0 * (x.val 1 * y.val 2 + x.val 2 * y.val 1) := by
  let b := j33AltBasis K; have hsymm := (isJordanCocycle_of_mem θ).1
  have hd (z : J33Alt K) : z = z.val 0 • b 0 + z.val 1 • b 1 + z.val 2 • b 2 :=
    bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp [b]
  conv_lhs => rw [hd x, hd y]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, b, hsymm (j33AltBasis K 1) (j33AltBasis K 0),
    hsymm (j33AltBasis K 2) (j33AltBasis K 0), hsymm (j33AltBasis K 2) (j33AltBasis K 1),
    theta_j33Alt_e2_e2_eq_zero θ, mul_zero, add_zero]; ring
private theorem exists_j33Alt_frame {K : Type u} [Field K] [Invertible (2 : K)]
    (θ : cocycleSubmodule K (J33Alt K) (Fin 1 → K)) (r₂ : K)
    (hα₃ : θ.1 (j33AltBasis K 0) (j33AltBasis K 2) 0 ≠ 0) :
    ∃ A₁ B₁ C₁ D : CentralExt θ, D.base = 0 ∧ A₁ * A₁ = 0 ∧
      B₁ * B₁ = (θ.1 (j33AltBasis K 1) (j33AltBasis K 1) 0 -
        2 * r₂ * θ.1 (j33AltBasis K 1) (j33AltBasis K 2) 0) • D ∧
      A₁ * B₁ = C₁ ∧ A₁ * C₁ = θ.1 (j33AltBasis K 0) (j33AltBasis K 2) 0 • D ∧
      B₁ * C₁ = θ.1 (j33AltBasis K 1) (j33AltBasis K 2) 0 • D ∧ C₁ * C₁ = 0 ∧
      ∀ a₀ b₀ c₀ a₁ b₁ c₁ c₂ d₃ : K, a₀ * b₁ - b₀ * a₁ ≠ 0 → c₂ ≠ 0 → d₃ ≠ 0 →
        LinearIndependent K ![a₀ • A₁ + b₀ • B₁ + c₀ • C₁, a₁ • A₁ + b₁ • B₁ + c₁ • C₁,
          (0 : K) • A₁ + (0 : K) • B₁ + c₂ • C₁, d₃ • D] := by
  let r₁ := ⅟(2 : K) * θ.1 (j33AltBasis K 0) (j33AltBasis K 0) 0 *
    (θ.1 (j33AltBasis K 0) (j33AltBasis K 2) 0)⁻¹
  let A₁ : CentralExt θ := ⟨⟨![1, 0, -r₁]⟩, 0⟩; let B₁ : CentralExt θ := ⟨⟨![0, 1, -r₂]⟩, 0⟩
  let C₁ : CentralExt θ := A₁ * B₁; let D : CentralExt θ := ⟨0, fun _ ↦ 1⟩
  have h0 (p q : CentralExt θ)
      (h : p.base.val 0 * q.base.val 1 + p.base.val 1 * q.base.val 0 = 0) :
      p.base * q.base = 0 := bilinAlg_ext_fin3 (by simp) (by simp) (by simp [h])
  have hAA0 : θ.1 A₁.base A₁.base 0 = 0 := by
    rw [theta_j33Alt_val]; simp [A₁, r₁, invOf_eq_inv]
    field_simp [Invertible.ne_zero (2 : K), hα₃]; ring
  refine ⟨A₁, B₁, C₁, D, rfl,
    (centralExt_mul_D θ A₁ A₁ 0 (h0 _ _ (by simp [A₁])) hAA0).trans (zero_smul _ _),
    centralExt_mul_D θ B₁ B₁ _ (h0 _ _ (by simp [B₁])) (by rw [theta_j33Alt_val]; simp [B₁]; ring),
    rfl, centralExt_mul_D θ A₁ C₁ _ (h0 _ _ (by simp [A₁, C₁]))
      (by rw [theta_j33Alt_val]; simp [A₁, C₁, B₁]),
    centralExt_mul_D θ B₁ C₁ _ (h0 _ _ (by simp [B₁, C₁]))
      (by rw [theta_j33Alt_val]; simp [B₁, C₁, A₁]),
    (centralExt_mul_D θ C₁ C₁ 0 (h0 _ _ (by simp [C₁]))
      (by rw [theta_j33Alt_val]; simp [C₁])).trans (zero_smul _ _),
    fun a₀ b₀ c₀ a₁ b₁ c₁ c₂ d₃ hdet hc₂ hd₃ ↦ linearIndependent_centralExt_triang
      (ofBilinAlg (j33AltMul K)).toLinearMap θ _ (by simp [C₁]) (by simp [C₁])
      (by simpa [C₁, A₁, B₁] using hc₂) (by simp [D]) (by simpa [D] using hd₃)
      (by simpa [A₁, B₁, C₁] using hdet)⟩
private theorem dim4_ext_J33Alt_alpha4_zero {K : Type u} [Field K] [Invertible (2 : K)]
    (θ : cocycleSubmodule K (J33Alt K) (Fin 1 → K))
    (hα₃ : θ.1 (j33AltBasis K 0) (j33AltBasis K 2) 0 ≠ 0)
    (hα₄ : θ.1 (j33AltBasis K 1) (j33AltBasis K 2) 0 = 0) :
    Nonempty (CentralExt θ ≃ₙₐ[K] J49 K) ∨ Nonempty (CentralExt θ ≃ₙₐ[K] J410 K) := by
  let α₂ := θ.1 (j33AltBasis K 1) (j33AltBasis K 1) 0
  let α₃ := θ.1 (j33AltBasis K 0) (j33AltBasis K 2) 0
  obtain ⟨A₁, B₁, C₁, D, hDb, hAA, hBB, hAB, hAC, hBC, hCC, hli⟩ := exists_j33Alt_frame θ 0 hα₃
  rw [hα₄] at hBB hBC; simp only [mul_zero, sub_zero] at hBB
  let lin (a b c : K) : CentralExt θ := a • A₁ + b • B₁ + c • C₁
  have hm {a₀ b₀ c₀ a₁ b₁ c₁ : K} c₂ d₂ (hc : a₀ * b₁ + b₀ * a₁ = c₂)
      (hd : b₀ * b₁ * α₂ + (a₀ * c₁ + c₀ * a₁) * α₃ = d₂) :
      lin a₀ b₀ c₀ * lin a₁ b₁ c₁ = c₂ • C₁ + d₂ • D :=
    lc3_mul hAA hBB hAB hAC hBC hCC c₂ d₂ hc (by simpa using hd)
  let h₂ : K := ⅟(2 : K); have h2 : (2 : K) ≠ 0 := Invertible.ne_zero 2
  have hinv2 : h₂ = 2⁻¹ := invOf_eq_inv 2; have h₂0 : h₂ ≠ 0 := hinv2 ▸ inv_ne_zero h2
  have hl (t : K) : h₂ * t + t * h₂ = t := by rw [hinv2]; field_simp [h2]; ring
  have hd (t : K) : h₂ * (-t) - t * h₂ = -t := by rw [hinv2]; field_simp [h2]; ring
  by_cases hβ : α₂ = 0
  · let v : Fin 4 → CentralExt θ := ![lin h₂ 1 0, lin h₂ (-1) 0, lin 0 0 1, (h₂ * α₃) • D]
    have hlin := hli h₂ 1 0 h₂ (-1) 0 1 (h₂ * α₃)
      (by rw [hd]; exact neg_ne_zero.mpr one_ne_zero) one_ne_zero (mul_ne_zero h₂0 hα₃)
    refine Or.inl ⟨centralExtEquivFin4 (finrank_J33Alt K) θ v hlin (j49Basis K) 1 (-1) 0 1 1
      (by dsimp [v]; rw [hm 1 0 (hl 1) (by simp [hβ])]; simp [lin])
      (by dsimp [v]; rw [hm (-1) 0 (hl (-1)) (by simp [hβ])]; simp [lin])
      (by dsimp [v]; rw [hm 0 0 (by ring) (by simp [hβ])]; simp)
      (by dsimp [v]; rw [hm 0 (h₂ * α₃) (by ring) (by ring)]; simp)
      (by dsimp [v]; rw [hm 0 (h₂ * α₃) (by ring) (by ring)]; simp)
      (by dsimp [v]; rw [hm 0 0 (by ring) (by ring)]; simp) (by simp [v, hDb])
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ ↦ ?_⟩ <;>
            exact bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp)⟩
  · let c' := -(α₃ * h₂ ^ 2 * α₂⁻¹); let q := h₂ ^ 2 * c'; let d' := h₂ * α₃ * c'
    have hc'0 : c' ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hα₃ (pow_ne_zero 2 h₂0)) (inv_ne_zero hβ))
    let v : Fin 4 → CentralExt θ := ![lin h₂ c' q, lin h₂ (-c') q, lin 0 0 c', d' • D]
    have hlin := hli h₂ c' q h₂ (-c') q c' d'
      (by rw [hd]; exact neg_ne_zero.mpr hc'0) hc'0 (mul_ne_zero (mul_ne_zero h₂0 hα₃) hc'0)
    have hq_eq : c' * c' * α₂ + (h₂ * q + q * h₂) * α₃ = 0 := by
      dsimp [q, c', α₂, α₃]; rw [hinv2]; field_simp [h2, hβ]; ring
    refine Or.inr ⟨centralExtEquivFin4 (finrank_J33Alt K) θ v hlin (j410Basis K) 1 (-1) 1 1 1
      (by dsimp [v]; rw [hm c' 0 (hl c') hq_eq]; simp [lin])
      (by dsimp [v]; rw [hm (-c') 0 (hl (-c')) (by rw [neg_mul_neg]; exact hq_eq)]; simp [lin])
      (by dsimp [v]; rw [hm 0 d' (by ring) (by
            dsimp [d', q, c', α₂, α₃]; rw [hinv2]; field_simp [h2, hβ]; ring)]; simp)
      (by dsimp [v]; rw [hm 0 d' (by ring) (by dsimp [d']; ring)]; simp)
      (by dsimp [v]; rw [hm 0 d' (by ring) (by dsimp [d']; ring)]; simp)
      (by dsimp [v]; rw [hm 0 0 (by ring) (by ring)]; simp) (by simp [v, hDb])
      (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ ↦ ?_⟩ <;>
            exact bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp)⟩
private theorem extJ33AltAlpha4NeCore {K : Type u} [Field K] [Invertible (2 : K)]
    (θ : cocycleSubmodule K (J33Alt K) (Fin 1 → K))
    (hα₃ : θ.1 (j33AltBasis K 0) (j33AltBasis K 2) 0 ≠ 0)
    (hα₄ : θ.1 (j33AltBasis K 1) (j33AltBasis K 2) 0 ≠ 0)
    (ε γ : K) (hε : ε ≠ 0) (hε2 : ε ^ 2 * (-1) = γ) :
    Nonempty (CentralExt θ ≃ₙₐ[K] J48 K γ) := by
  let α₂ := θ.1 (j33AltBasis K 1) (j33AltBasis K 1) 0
  let α₃ := θ.1 (j33AltBasis K 0) (j33AltBasis K 2) 0
  let α₄ := θ.1 (j33AltBasis K 1) (j33AltBasis K 2) 0
  let τ := α₃ * α₄⁻¹; have hτ0 : τ ≠ 0 := mul_ne_zero hα₃ (inv_ne_zero hα₄)
  let h₂ : K := ⅟(2 : K); have h2 : (2 : K) ≠ 0 := Invertible.ne_zero 2
  have hinv2 : h₂ = 2⁻¹ := invOf_eq_inv 2; have h₂0 : h₂ ≠ 0 := hinv2 ▸ inv_ne_zero h2
  obtain ⟨A₁, B₁, C₁, D, hDb, hAA, hBB, hAB, hAC, hBC, hCC, hli⟩ :=
    exists_j33Alt_frame θ (h₂ * α₂ * α₄⁻¹) hα₃
  have hBB0 : B₁ * B₁ = (0 : K) • D := by
    rw [hBB]; congr 1; dsimp [α₂, α₄]; rw [hinv2]; field_simp [h2, hα₄]; ring
  let lin (a b c : K) : CentralExt θ := a • A₁ + b • B₁ + c • C₁
  have hm {a₀ b₀ c₀ a₁ b₁ c₁ : K} c₂ d₂ (hc : a₀ * b₁ + b₀ * a₁ = c₂)
      (hd : (a₀ * c₁ + c₀ * a₁) * α₃ + (b₀ * c₁ + c₀ * b₁) * α₄ = d₂) :
      lin a₀ b₀ c₀ * lin a₁ b₁ c₁ = c₂ • C₁ + d₂ • D :=
    lc3_mul hAA hBB0 hAB hAC hBC hCC c₂ d₂ hc (by simpa using hd)
  let v : Fin 4 → CentralExt θ :=
    ![lin h₂ (h₂ * τ) 0, lin (h₂ * ε) (-(h₂ * ε * τ)) 0, lin 0 0 (h₂ * τ), (h₂ * α₃ * τ) • D]
  have hlin := hli h₂ (h₂ * τ) 0 (h₂ * ε) (-(h₂ * ε * τ)) 0 (h₂ * τ) (h₂ * α₃ * τ)
    (by rw [show h₂ * (-(h₂ * ε * τ)) - (h₂ * τ) * (h₂ * ε) = -(h₂ * ε * τ) by
          rw [hinv2]; field_simp [h2]; ring]
        exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h₂0 hε) hτ0))
    (mul_ne_zero h₂0 hτ0) (mul_ne_zero (mul_ne_zero h₂0 hα₃) hτ0)
  exact ⟨centralExtEquivJ48 (finrank_J33Alt K) θ v hlin γ
    (by dsimp [v]; rw [hm (h₂ * τ) 0 (by rw [hinv2]; field_simp [h2]; ring) (by ring)]; simp [lin])
    (by dsimp [v]; rw [hm (γ * (h₂ * τ)) 0 (by rw [← hε2, hinv2]; field_simp [h2]; ring)
          (by ring)]; simp [lin, smul_smul]) (by dsimp [v]; rw [hm 0 0 (by ring) (by ring)]; simp)
    (by dsimp [v]; rw [hm 0 (h₂ * α₃ * τ) (by ring)
          (by dsimp [τ, α₃, α₄]; rw [hinv2]; field_simp [h2, hα₄]; ring)]; simp)
    (by dsimp [v]; rw [hm 0 0 (by ring) (by dsimp [τ, α₃, α₄]; field_simp [hα₄]; ring)]; simp)
    (by dsimp [v]; rw [hm 0 0 (by ring) (by ring)]; simp) (by simp [v, hDb])⟩
private theorem dim4_ext_J33Alt_gen {K : Type u} [Field K] [Invertible (2 : K)]
    (θ : cocycleSubmodule K (J33Alt K) (Fin 1 → K))
    (hθ : annihilator K (J33Alt K) ⊓ cocycleRadical θ.1 = ⊥)
    (ε γ : K) (hε : ε ≠ 0) (hε2 : ε ^ 2 * (-1) = γ) :
    Nonempty (CentralExt θ ≃ₙₐ[K] J48 K γ) ∨ Nonempty (CentralExt θ ≃ₙₐ[K] J49 K) ∨
      Nonempty (CentralExt θ ≃ₙₐ[K] J410 K) := by
  have hsplit (η : cocycleSubmodule K (J33Alt K) (Fin 1 → K))
      (hη₃ : η.1 (j33AltBasis K 0) (j33AltBasis K 2) 0 ≠ 0) :
      Nonempty (CentralExt η ≃ₙₐ[K] J48 K γ) ∨ Nonempty (CentralExt η ≃ₙₐ[K] J49 K) ∨
        Nonempty (CentralExt η ≃ₙₐ[K] J410 K) := by
    by_cases hη₄ : η.1 (j33AltBasis K 1) (j33AltBasis K 2) 0 = 0
    · exact Or.inr (dim4_ext_J33Alt_alpha4_zero η hη₃ hη₄)
    · exact Or.inl (extJ33AltAlpha4NeCore η hη₃ hη₄ ε γ hε hε2)
  rcases theta_fin3_nondeg (j33AltBasis K) (annihilator_J33Alt K) θ (theta_j33Alt_e2_e2_eq_zero θ)
    hθ with h3 | h4
  · exact hsplit θ h3
  · obtain ⟨η, hη, ⟨hΦ⟩⟩ := comapCocycle_equiv
      (swap01Equiv (fun _ _ ↦ by simp; ring) fun _ _ ↦ ⟨by simp, by simp⟩)
      (j33AltBasis K 0) (j33AltBasis K 1) (j33AltBasis K 2)
      (by refine bilinAlg_ext_fin3 ?_ ?_ ?_ <;> simp [swap01Equiv])
      (by refine bilinAlg_ext_fin3 ?_ ?_ rfl <;> simp [swap01Equiv]) θ h4
    rcases hsplit η hη with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ <;> [exact Or.inl ⟨hΦ.trans e⟩;
      exact Or.inr (Or.inl ⟨hΦ.trans e⟩); exact Or.inr (Or.inr ⟨hΦ.trans e⟩)]

/-- Classification of 1-dimensional central-component-free central extensions of `J33Alt K` when
`2` is invertible and `σ ^ 2 + 1 = 0`: every such extension is isomorphic to `J48 K 1`, `J49 K`,
or `J410 K` (Section 7.4, Orbit 3 Remark). -/
theorem dim4_ext_J33Alt_of_sq_add_one {K : Type u} [Field K] [Invertible (2 : K)] {σ : K}
    (hσ : σ ^ 2 + 1 = 0) (θ : cocycleSubmodule K (J33Alt K) (Fin 1 → K))
    (hθ : annihilator K (J33Alt K) ⊓
      cocycleRadical (θ : J33Alt K →ₗ[K] J33Alt K →ₗ[K] (Fin 1 → K)) = ⊥) :
    Nonempty (CentralExt θ ≃ₙₐ[K] J48 K 1) ∨ Nonempty (CentralExt θ ≃ₙₐ[K] J49 K) ∨
      Nonempty (CentralExt θ ≃ₙₐ[K] J410 K) :=
  dim4_ext_J33Alt_gen θ hθ σ 1 (fun h0 ↦ by simp [h0] at hσ)
    (by rw [eq_neg_of_add_eq_zero_left hσ]; ring)

/-- Classification of 1-dimensional central-component-free central extensions of `J33Alt K` over
any field `K` with `2` invertible: every such extension is isomorphic to `J48 K (-1)`, `J49 K`, or
`J410 K` (used over `ℝ` via `equiv_J33Alt_J33_neg_one`). -/
theorem dim4_ext_J33Alt {K : Type u} [Field K] [Invertible (2 : K)]
    (θ : cocycleSubmodule K (J33Alt K) (Fin 1 → K))
    (hθ : annihilator K (J33Alt K) ⊓
      cocycleRadical (θ : J33Alt K →ₗ[K] J33Alt K →ₗ[K] (Fin 1 → K)) = ⊥) :
    Nonempty (CentralExt θ ≃ₙₐ[K] J48 K (-1)) ∨ Nonempty (CentralExt θ ≃ₙₐ[K] J49 K) ∨
      Nonempty (CentralExt θ ≃ₙₐ[K] J410 K) :=
  dim4_ext_J33Alt_gen θ hθ 1 (-1) one_ne_zero (by ring)
end J33AltExtensions

/-! ### Orbit 3 Main Reductions Over Algebraically Closed Fields and `ℝ` -/

section Orbit3Main
private theorem theta_j33_one_e2_e2_eq_zero {K : Type u} [Field K]
    (θ : cocycleSubmodule K (J33 K 1) (Fin 1 → K)) :
    θ.1 (j33Basis K 1 2) (j33Basis K 1 2) 0 = 0 := by
  let e₀ := j33Basis K 1 0; let e₂ := j33Basis K 1 2
  have h1 : e₀ * e₀ = e₂ := bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp [e₀, e₂]
  have h2 : e₂ * e₀ = 0 := bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp [e₂]
  have hcoc := congrFun ((isJordanCocycle_of_mem θ).2 e₀ e₀) 0
  rw [h1, h2] at hcoc; simpa using hcoc
private theorem dim4_ext_J33_one_of_not_sq_add_one {K : Type u} [Field K] [Invertible (2 : K)]
    (hno : ∀ σ : K, σ ^ 2 + 1 ≠ 0) {J : Type v} [NonUnitalNonAssocCommRing J] [Module K J]
    [IsScalarTower K J J] [SMulCommClass K J J] [IsCommJordan J]
    (hZ : Module.finrank K (annihilator K J) = 1)
    (eQ : (J ⧸ annihilatorIdeal K J) ≃ₙₐ[K] J33 K 1) : Nonempty (J ≃ₙₐ[K] J48 K 1) := by
  obtain ⟨θ₀, hθ₀, ⟨Φ₀⟩⟩ := exists_centralExt_comap hZ eQ
  have hbuild (η : cocycleSubmodule K (J33 K 1) (Fin 1 → K))
      (hr : η.1 (j33Basis K 1 0) (j33Basis K 1 2) 0 ≠ 0) :
      Nonempty (CentralExt η ≃ₙₐ[K] J48 K 1) := by
    let e₀ := j33Basis K 1 0; let e₁ := j33Basis K 1 1; let e₂ := j33Basis K 1 2
    let r := η.1 e₀ e₂ 0; let s := η.1 e₁ e₂ 0 / r
    have h1s : 1 + s ^ 2 ≠ 0 := by rw [add_comm]; exact hno s
    let u : J33 K 1 := ⟨![1, s, 0]⟩; let v₀ : J33 K 1 := ⟨![-s, 1, 0]⟩
    let w : J33 K 1 := ⟨![0, 0, 1 + s ^ 2]⟩; let lam := r * (1 + s ^ 2) ^ 2
    let U : CentralExt η := ⟨u, 0⟩; let V : CentralExt η := ⟨v₀, 0⟩
    let W : CentralExt η := ⟨w, 0⟩; let D : CentralExt η := ⟨0, fun _ ↦ 1⟩
    have hlam : lam ≠ 0 := mul_ne_zero hr (pow_ne_zero 2 h1s)
    let cuu := η.1 u u 0; let cvv := η.1 v₀ v₀ 0; let cuv := η.1 u v₀ 0
    let t₁ := ⅟(2 : K) * (cvv - cuu) * lam⁻¹; let t₂ := -(cuv * lam⁻¹)
    let vec (a b c d : K) : CentralExt η := a • U + b • V + c • W + d • D
    let bvec : Fin 4 → CentralExt η := ![vec 1 0 t₁ 0, vec 0 1 t₂ 0, vec 0 0 1 cvv, vec 0 0 0 lam]
    have hw : w = (1 + s ^ 2) • e₂ := bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp [w, e₂]
    have hJ33 (x y : J33 K 1) : x * y = (x.val 0 * y.val 0 + x.val 1 * y.val 1) • e₂ :=
      bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp [e₂]
    have hηw (x : J33 K 1) : η.1 x w 0 = (1 + s ^ 2) * (x.val 0 * r + x.val 1 * η.1 e₁ e₂ 0) := by
      conv_lhs => rw [show x = x.val 0 • e₀ + x.val 1 • e₁ + x.val 2 • e₂ from
        bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp [e₀, e₁, e₂], hw]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]; dsimp [e₀, e₁, e₂, r]; rw [theta_j33_one_e2_e2_eq_zero η]; ring
    have hs : η.1 e₁ e₂ 0 = r * s := (mul_div_cancel₀ (η.1 e₁ e₂ 0) hr).symm
    have hsq_eq (x : J33 K 1) (hx : x.val 0 * x.val 0 + x.val 1 * x.val 1 = 1 + s ^ 2) :
        (⟨x, 0⟩ : CentralExt η) * ⟨x, 0⟩ = W + η.1 x x 0 • D := CentralExt.ext
      (by simp [D, W, hJ33, hx, hw]) (funext (Fin.forall_fin_one.mpr <| by simp [W, D]))
    have hUU : U * U = W + cuu • D := hsq_eq u (by dsimp [u]; ring)
    have hVV : V * V = W + cvv • D := hsq_eq v₀ (by dsimp [v₀]; ring)
    have hUV : U * V = cuv • D :=
      centralExt_mul_D η U V cuv (by dsimp [U, V]; rw [hJ33]; simp [u, v₀]) rfl
    have hUW : U * W = lam • D := centralExt_mul_D η U W lam (by dsimp [U, W]; rw [hJ33]; simp [w])
      (by dsimp [U, W]; rw [hηw]; simp [u, hs, lam]; ring)
    have hVW : V * W = 0 := (centralExt_mul_D η V W 0 (by dsimp [V, W]; rw [hJ33]; simp [w])
      (by dsimp [V, W]; rw [hηw]; dsimp [v₀]; rw [hs]; ring)).trans (zero_smul _ _)
    have hWW : W * W = 0 := (centralExt_mul_D η W W 0 (by dsimp [W]; rw [hJ33]; simp [w])
      (by dsimp [W]; rw [hw]; simp [e₂, theta_j33_one_e2_e2_eq_zero η])).trans (zero_smul _ _)
    have hD (x : CentralExt η) : x * D = 0 := CentralExt.ext (by simp [D]) (by simp [D])
    have hmul a₀ b₀ c₀ d₀ a₁ b₁ c₁ d₁ :
        vec a₀ b₀ c₀ d₀ * vec a₁ b₁ c₁ d₁ = (a₀ * a₁ + b₀ * b₁) • W + (a₀ * a₁ * cuu +
          b₀ * b₁ * cvv + (a₀ * b₁ + b₀ * a₁) * cuv + (a₀ * c₁ + c₀ * a₁) * lam) • D := by
      simp only [vec, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_comm V U, mul_comm W U,
        mul_comm W V, mul_comm D _, hD, hUU, hVV, hUV, hUW, hVW, hWW, smul_zero, add_zero, smul_add,
        smul_smul]; module
    have hdet : (bvec 0).base.val 0 * (bvec 1).base.val 1 -
        (bvec 0).base.val 1 * (bvec 1).base.val 0 ≠ 0 := by
      rw [show (bvec 0).base.val 0 * (bvec 1).base.val 1 - (bvec 0).base.val 1 *
        (bvec 1).base.val 0 = 1 + s ^ 2 by simp [bvec, vec, U, V, W, D, u, v₀, w]; ring]; exact h1s
    have hlin := linearIndependent_centralExt_triang
      (ofBilinAlg (j33Mul K 1)).toLinearMap η bvec (by simp [bvec, vec, W, D, w])
      (by simp [bvec, vec, W, D, w]) (by simpa [bvec, vec, W, D, w] using h1s)
      (by simp [bvec, vec, D]) (by simpa [bvec, vec, D] using hlam) hdet
    have ht₁ : 1 * 1 * cuu + 0 * 0 * cvv + (1 * 0 + 0 * 1) * cuv + (1 * t₁ + t₁ * 1) * lam =
        cvv := by dsimp [t₁]; rw [invOf_eq_inv]; field_simp [Invertible.ne_zero (2 : K), hlam]; ring
    exact ⟨centralExtEquivJ48 (finrank_J33 K 1) η bvec hlin 1
      (by dsimp [bvec]; rw [hmul, ht₁]; simp [vec]) (by dsimp [bvec]; rw [hmul]; simp [vec])
      (by dsimp [bvec]; rw [hmul]; simp [t₂, hlam])
      (by dsimp [bvec]; rw [hmul]; simp [vec]) (by dsimp [bvec]; rw [hmul]; simp)
      (by dsimp [bvec]; rw [hmul]; simp) (by simp [bvec, vec, D])⟩
  rcases theta_fin3_nondeg (j33Basis K 1) (annihilator_J33 K one_ne_zero) θ₀
    (theta_j33_one_e2_e2_eq_zero θ₀) hθ₀ with hr0 | hr1
  · obtain ⟨ψ⟩ := hbuild θ₀ hr0; exact ⟨Φ₀.symm.trans ψ⟩
  · obtain ⟨η, hη, ⟨hΦ₁⟩⟩ := comapCocycle_equiv
      (swap01Equiv (fun _ _ ↦ by simp; ring) fun _ _ ↦ ⟨by simp, by simp⟩)
      (j33Basis K 1 0) (j33Basis K 1 1) (j33Basis K 1 2)
      (by refine bilinAlg_ext_fin3 ?_ ?_ ?_ <;> simp [swap01Equiv])
      (by refine bilinAlg_ext_fin3 ?_ ?_ rfl <;> simp [swap01Equiv]) θ₀ hr1
    obtain ⟨ψ⟩ := hbuild η hη; exact ⟨Φ₀.symm.trans (hΦ₁.trans ψ)⟩

/-- Over an algebraically closed field `K` with `char(K) ≠ 2`, every 1-dimensional central
extension of `J33 K 1` with `dim Z(J) = 1` is isomorphic to `J48 K 1`, `J49 K`, or `J410 K`. -/
theorem dim4_ext_J33_algClosed {K : Type u} [Field K] [IsAlgClosed K] [Invertible (2 : K)]
    {J : Type v} [NonUnitalNonAssocCommRing J] [Module K J] [IsScalarTower K J J]
    [SMulCommClass K J J] [IsCommJordan J] (hZ : Module.finrank K (annihilator K J) = 1)
    (eQ : (J ⧸ annihilatorIdeal K J) ≃ₙₐ[K] J33 K 1) :
    Nonempty (J ≃ₙₐ[K] J48 K 1) ∨ Nonempty (J ≃ₙₐ[K] J49 K) ∨ Nonempty (J ≃ₙₐ[K] J410 K) := by
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 + 1 : Polynomial K) (by
    rw [← Polynomial.C_1, Polynomial.degree_X_pow_add_C (by norm_num)]; simp)
  have hσ2 : σ ^ 2 + 1 = 0 := by simpa [Polynomial.IsRoot] using hσ
  obtain ⟨eAlt⟩ := equiv_J33Alt_J33_of_sq_add_one hσ2
  obtain ⟨θ, hθ, ⟨Φ⟩⟩ := exists_centralExt_comap hZ (eQ.trans eAlt)
  rcases dim4_ext_J33Alt_of_sq_add_one hσ2 θ hθ with ⟨⟨ψ⟩⟩ | ⟨⟨ψ⟩⟩ | ⟨⟨ψ⟩⟩ <;>
    [exact Or.inl ⟨Φ.symm.trans ψ⟩; exact Or.inr (Or.inl ⟨Φ.symm.trans ψ⟩);
      exact Or.inr (Or.inr ⟨Φ.symm.trans ψ⟩)]

/-- Over `ℝ`, every 1-dimensional central extension of `J33 ℝ 1` with `dim Z(J) = 1` is isomorphic
to `J48 ℝ 1`. -/
theorem dim4_ext_J33_one_real {J : Type v} [NonUnitalNonAssocCommRing J] [Module ℝ J]
    [IsScalarTower ℝ J J] [SMulCommClass ℝ J J] [IsCommJordan J]
    (hZ : Module.finrank ℝ (annihilator ℝ J) = 1)
    (eQ : (J ⧸ annihilatorIdeal ℝ J) ≃ₙₐ[ℝ] J33 ℝ 1) : Nonempty (J ≃ₙₐ[ℝ] J48 ℝ 1) :=
  dim4_ext_J33_one_of_not_sq_add_one (fun σ h ↦ by nlinarith [sq_nonneg σ]) hZ eQ

/-- Over `ℝ`, every 1-dimensional central extension of `J33 ℝ (-1)` with `dim Z(J) = 1` is
isomorphic to `J48 ℝ (-1)`, `J49 ℝ`, or `J410 ℝ` (via `equiv_J33Alt_J33_neg_one`). -/
theorem dim4_ext_J33_neg_one_real {J : Type v} [NonUnitalNonAssocCommRing J] [Module ℝ J]
    [IsScalarTower ℝ J J] [SMulCommClass ℝ J J] [IsCommJordan J]
    (hZ : Module.finrank ℝ (annihilator ℝ J) = 1)
    (eQ : (J ⧸ annihilatorIdeal ℝ J) ≃ₙₐ[ℝ] J33 ℝ (-1)) :
    Nonempty (J ≃ₙₐ[ℝ] J48 ℝ (-1)) ∨ Nonempty (J ≃ₙₐ[ℝ] J49 ℝ) ∨ Nonempty (J ≃ₙₐ[ℝ] J410 ℝ) := by
  obtain ⟨eAlt⟩ := equiv_J33Alt_J33_neg_one (K := ℝ)
  obtain ⟨θ, hθ, ⟨Φ⟩⟩ := exists_centralExt_comap hZ (eQ.trans eAlt.symm)
  rcases dim4_ext_J33Alt θ hθ with ⟨⟨ψ⟩⟩ | ⟨⟨ψ⟩⟩ | ⟨⟨ψ⟩⟩ <;> [exact Or.inl ⟨Φ.symm.trans ψ⟩;
    exact Or.inr (Or.inl ⟨Φ.symm.trans ψ⟩); exact Or.inr (Or.inr ⟨Φ.symm.trans ψ⟩)]

/-- Over `ℝ`, Orbit 3 classification for 1-dimensional central extensions with `dim Z(J) = 1`:
quotients `J33 ℝ 1` yield `J48 ℝ 1`, while quotients `J33 ℝ (-1)` yield `J48 ℝ (-1)`, `J49 ℝ`,
or `J410 ℝ`. -/
theorem dim4_ext_J33_real {J : Type v} [NonUnitalNonAssocCommRing J] [Module ℝ J]
    [IsScalarTower ℝ J J] [SMulCommClass ℝ J J] [IsCommJordan J]
    (hZ : Module.finrank ℝ (annihilator ℝ J) = 1) :
    (((J ⧸ annihilatorIdeal ℝ J) ≃ₙₐ[ℝ] J33 ℝ 1) → Nonempty (J ≃ₙₐ[ℝ] J48 ℝ 1)) ∧
      (((J ⧸ annihilatorIdeal ℝ J) ≃ₙₐ[ℝ] J33 ℝ (-1)) →
        Nonempty (J ≃ₙₐ[ℝ] J48 ℝ (-1)) ∨ Nonempty (J ≃ₙₐ[ℝ] J49 ℝ) ∨
          Nonempty (J ≃ₙₐ[ℝ] J410 ℝ)) :=
  ⟨dim4_ext_J33_one_real hZ, dim4_ext_J33_neg_one_real hZ⟩
end Orbit3Main

end Papers.arxiv_1301_6349
