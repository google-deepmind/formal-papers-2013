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

import TauCeti.LinearAlgebra.BilinearForm.Diagonalization
import TauCeti.LinearAlgebra.QuadraticForm.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dimension-4 Nilpotent Jordan Orbits (Part 1: `J31`, `J32`, `J34`, and `J21` Rank 2)

Central-extension orbit classification for 4-dimensional central-component-free nilpotent
commutative Jordan algebras over `J31`, `J32`, `J34` (1-dim center) and `J21` (2-dim center),
together with the dimension-4 center bounds and exclusion of `J22`.

## Main declarations

- `finrank_annihilator_dim_four_mem`: `dim Z(J) ∈ {1, 2}` for 4-dim central-component-free `J`.
- `isEmpty_allowableSubspaces_J22_of_two_le`,
  `not_quotient_annihilator_equiv_J22_of_finrank_two`: rules out 2-dim extensions of `J22 K`.
- `dim4_ext_J31_algClosed`, `dim4_ext_J31_real`: 1-dimensional central extensions of `J31`.
- `dim4_ext_J32`: 1-dimensional central extensions of `J32` (with `Invertible (2 : K)`).
- `dim4_ext_J34`: 1-dimensional central extensions of `J34` over any field `K`.
- `dim4_ext_J21_algClosed`, `dim4_ext_J21_real`: 2-dimensional central extensions of `J21`.

## Source correspondence

- `main.tex` (`arXiv:1301.6349v4`, Section 7.4): Orbit 1 (`J31`),
  Orbit 2 (`J32`), Orbit 4 (`J34`), and Orbit 5 (`J21` rank 2).

## Formalization Notes

- In Section 7.4 (Orbit 2, Case 2 `α₃ = 0` on `J32`), nondegeneracy `Z(J32) ⊓ θ^⊥ = ⊥` requires
  `α₄ ≠ 0` (in addition to `α₁ ≠ 0`), rather than `(α₂, α₄) ≠ (0, 0)`.
- In Section 7.4 (Orbit 4), the real table header prints `J_{4,12}(ℝ)` instead of `J_{4,11}(ℝ)`.
-/

public section
namespace Papers.arxiv_1301_6349
open CommJordan
open LinearMap (BilinAlg toBilinAlg)
open NonAssocAlgebra (annihilator)
universe u v

section Helpers
private theorem vec3_0 {α : Type*} (a b c : α) : ![a, b, c] 0 = a := rfl
private theorem vec3_1 {α : Type*} (a b c : α) : ![a, b, c] 1 = b := rfl
private theorem vec3_2 {α : Type*} (a b c : α) : ![a, b, c] 2 = c := rfl
private theorem vec4_0 {α : Type*} (a b c d : α) : ![a, b, c, d] 0 = a := rfl
private theorem vec4_1 {α : Type*} (a b c d : α) : ![a, b, c, d] 1 = b := rfl
private theorem vec4_2 {α : Type*} (a b c d : α) : ![a, b, c, d] 2 = c := rfl
private theorem vec4_3 {α : Type*} (a b c d : α) : ![a, b, c, d] 3 = d := rfl
private theorem fin2_eq_zero {K : Type*} [Zero K] {v : Fin 2 → K} (h0 : v 0 = 0)
    (h1 : v 1 = 0) : v = 0 := funext fun i ↦ by fin_cases i <;> [exact h0; exact h1]
private theorem bilinAlg_ext_fin {K : Type u} [CommRing K] {n : ℕ}
    {μ : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K)} {x y : BilinAlg μ}
    (h : ∀ i : Fin n, x.val i = y.val i) : x = y := BilinAlg.ext (funext h)
private theorem bilinAlg_ext_fin3 {K : Type u} [CommRing K]
    {μ : (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K)} {x y : BilinAlg μ}
    (h0 : x.val 0 = y.val 0) (h1 : x.val 1 = y.val 1) (h2 : x.val 2 = y.val 2) : x = y :=
  bilinAlg_ext_fin fun i ↦ by fin_cases i <;> [exact h0; exact h1; exact h2]
private theorem bilinAlg_ext_fin4 {K : Type u} [CommRing K]
    {μ : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K)} {x y : BilinAlg μ}
    (h0 : x.val 0 = y.val 0) (h1 : x.val 1 = y.val 1) (h2 : x.val 2 = y.val 2)
    (h3 : x.val 3 = y.val 3) : x = y :=
  bilinAlg_ext_fin fun i ↦ by fin_cases i <;> [exact h0; exact h1; exact h2; exact h3]
private theorem exists_centralExt_comap {K : Type u} [Field K] {J A : Type*}
    [NonUnitalNonAssocCommRing J] [Module K J] [IsScalarTower K J J] [SMulCommClass K J J]
    [IsCommJordan J] [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A]
    [SMulCommClass K A A] {s : ℕ} [NeZero s]
    (hZ : Module.finrank K (annihilator K J) = s) (eQ : (J ⧸ annihilatorIdeal K J) ≃ₙₐ[K] A) :
    ∃ θ : cocycleSubmodule K A (Fin s → K),
      annihilator K A ⊓ cocycleRadical (θ : A →ₗ[K] A →ₗ[K] (Fin s → K)) = ⊥ ∧
        Nonempty (CentralExt θ ≃ₙₐ[K] J) := by
  have : FiniteDimensional K (annihilator K J) :=
    Module.finite_of_finrank_pos (by rw [hZ]; exact NeZero.pos s)
  obtain ⟨θ₀, hθ₀, ⟨Φ₀⟩⟩ := CentralExt.exists_equiv_fin_quotient_annihilator (K := K) (J := J) hZ
  refine ⟨comapCocycle eQ.symm θ₀, ?_,
    ⟨(CentralExt.equivOfEquiv eQ (LinearEquiv.refl K (Fin s → K)) θ₀).trans Φ₀⟩⟩
  rw [comapCocycle_coe, annihilator_inf_cocycleRadical_comapBilin, hθ₀, Submodule.comap_bot,
    LinearMap.ker_eq_bot.mpr eQ.symm.injective]
private theorem bilinAlg_fin2_decomp {K : Type u} [CommRing K]
    {μ : (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] (Fin 2 → K)}
    (b : Module.Basis (Fin 2) K (BilinAlg μ)) (hb : ∀ i : Fin 2, (b i).val = Pi.single i (1 : K))
    (x : BilinAlg μ) : x = x.val 0 • b 0 + x.val 1 • b 1 :=
  bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp [hb]
private theorem bilinAlg_fin3_decomp {K : Type u} [CommRing K]
    {μ : (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K)}
    (b : Module.Basis (Fin 3) K (BilinAlg μ)) (hb : ∀ i : Fin 3, (b i).val = Pi.single i (1 : K))
    (x : BilinAlg μ) : x = x.val 0 • b 0 + x.val 1 • b 1 + x.val 2 • b 2 :=
  bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp [hb]
private noncomputable def j21PairBasis {K : Type u} [Field K] {u v : J21 K}
    (hlin : LinearIndependent K ![u, v]) : Module.Basis (Fin 2) K (J21 K) :=
  basisOfLinearIndependentOfCardEqFinrank hlin (by rw [finrank_J21, Fintype.card_fin])
private theorem j21PairBasis_decomp {K : Type u} [Field K] {u v : J21 K}
    (b : Module.Basis (Fin 2) K (J21 K)) (hb0 : b 0 = u) (hb1 : b 1 = v) (w : J21 K) :
    w = b.repr w 0 • u + b.repr w 1 • v := by
  have hs := (b.sum_repr w).symm; rwa [Fin.sum_univ_two, hb0, hb1] at hs
end Helpers

/-! ### Dimension-4 Center Bounds and `J22` Exclusion -/

section DimFourBounds
/-- Any 4-dimensional nilpotent commutative Jordan `K`-algebra without a nonzero central
component has 1- or 2-dimensional annihilator. -/
theorem finrank_annihilator_dim_four_mem {K : Type u} [Field K] {J : Type v}
    [NonUnitalNonAssocCommRing J] [Module K J] [IsScalarTower K J J] [SMulCommClass K J J]
    [IsCommJordan J] (hdim : Module.finrank K J = 4) (hnil : NonAssocAlgebra.IsNilpotent K J)
    (hns : ¬ HasCentralComponent K J) :
    Module.finrank K (annihilator K J) = 1 ∨ Module.finrank K (annihilator K J) = 2 := by
  have : Module.Finite K J := Module.finite_of_finrank_pos (by rw [hdim]; norm_num)
  have : Nontrivial J := Module.nontrivial_of_finrank_pos (by rw [hdim]; norm_num)
  obtain ⟨_, hlt⟩ := one_le_finrank_annihilator_lt_of_not_hasCentralComponent hnil hns
  rw [hdim] at hlt; by_contra hne; have h3 : Module.finrank K (annihilator K J) = 3 := by omega
  obtain ⟨J₀, _⟩ := NoCentralCompNilpotentJordan.ofUniversal (K := K) hdim hnil hns h3
  have : Module.Finite K J₀.1 := J₀.2.1
  have hQdim : Module.finrank K (J₀.1 ⧸ annihilatorIdeal K J₀.1) = 1 := by
    have hsum := Submodule.finrank_quotient_add_finrank (annihilatorIdeal K J₀.1).toSubmodule
    change Module.finrank K (J₀.1 ⧸ annihilatorIdeal K J₀.1) +
      Module.finrank K (annihilator K J₀.1) = Module.finrank K J₀.1 at hsum
    rw [J₀.2.2.1, J₀.2.2.2.2.2] at hsum; omega
  obtain ⟨eA⟩ := equiv_abelian_of_finrank_eq_one hQdim (NonAssocAlgebra.IsNilpotent.map_surjective
    (annihilatorIdeal K J₀.1).mkQ_surjective J₀.2.2.2.1)
  obtain ⟨W, _⟩ := exists_allowable_equiv_of_quotient_equiv J₀.2.2.2.2.1 J₀.2.2.2.2.2 eA
  exact (isEmpty_allowableSubspaces_abelian_of_two_le (K := K) (s := 3) (by omega)).false W

/-- For every `s ≥ 2`, `allowableSubspaces K (J22 K) s` is empty because `H^2(J22 K, K)` is at
most 1-dimensional. -/
theorem isEmpty_allowableSubspaces_J22_of_two_le {K : Type u} [Field K] {s : ℕ} (hs : 2 ≤ s) :
    IsEmpty (allowableSubspaces K (J22 K) s) := by
  refine ⟨fun ⟨W, hdim, _⟩ ↦ ?_⟩
  let e₀ := j22Basis K 0; let e₁ := j22Basis K 1
  let η₀ : cocycleSubmodule K (J22 K) K := ⟨LinearMap.mk₂ K
    (fun x y ↦ x.val 0 * y.val 1 + x.val 1 * y.val 0) (fun _ _ _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring),
    ⟨fun _ _ ↦ by dsimp; ring, fun x y ↦ by simp⟩⟩
  let c₀ := H2.mk K (J22 K) K η₀
  have hspan : W ≤ Submodule.span K {c₀} := fun c _ ↦ by
    induction c using H2.induction_on with
    | h θ =>
      have hsq : (e₀ + e₁) * (e₀ + e₁) = e₁ := bilinAlg_ext_fin fun i ↦ by
        fin_cases i <;> simp [e₀, e₁]
      have hmul : (e₀ + e₁) * e₀ = e₁ := bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp [e₀, e₁]
      have he₁₀ : e₁ * e₀ = 0 := bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp [e₀, e₁]
      have h11 : (θ : J22 K →ₗ[K] J22 K →ₗ[K] K) e₁ e₁ = 0 := by
        have h0 := (isJordanCocycle_of_mem θ).2 (e₀ + e₁) e₀
        rw [hsq, hmul, he₁₀] at h0; simpa using h0
      let r := (θ : J22 K →ₗ[K] J22 K →ₗ[K] K) e₀ e₁
      let f : J22 K →ₗ[K] K := {
        toFun := fun x ↦ (θ : J22 K →ₗ[K] J22 K →ₗ[K] K) e₀ e₀ * x.val 1,
        map_add' := fun _ _ ↦ by simp [mul_add], map_smul' := fun _ _ ↦ by simp; ring }
      have hmk : H2.mk K (J22 K) K θ = r • c₀ := by
        rw [← map_smul]; refine H2.mk_eq_mk_iff.mpr ⟨f, LinearMap.ext₂ fun x y ↦ ?_⟩
        conv_lhs => rw [bilinAlg_fin2_decomp (j22Basis K) (fun i ↦ by simp) x,
          bilinAlg_fin2_decomp (j22Basis K) (fun i ↦ by simp) y]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          show j22Basis K 0 = e₀ from rfl, show j22Basis K 1 = e₁ from rfl,
          (isJordanCocycle_of_mem θ).1 e₁ e₀, h11, mul_zero, add_zero, SetLike.val_smul, η₀,
          LinearMap.mk₂_apply, coboundaryBilin_apply, f, LinearMap.coe_mk, AddHom.coe_mk,
          BilinAlg.mul_val, j22Mul_apply_1]; dsimp only [r]; ring
      rw [hmk]; exact Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_singleton c₀))
  have h1 : Module.finrank K (Submodule.span K {c₀}) ≤ 1 := by
    by_cases hc0 : c₀ = 0
    · rw [hc0, Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
    · rw [finrank_span_singleton hc0]
  have hle := Submodule.finrank_mono hspan; omega

/-- No central-component-free Jordan algebra `J` with `dim Z(J) = 2` has `J ⧸ Z(J) ≃ₙₐ[K] J22 K`.
-/
theorem not_quotient_annihilator_equiv_J22_of_finrank_two {K : Type u} [Field K] {J : Type v}
    [NonUnitalNonAssocCommRing J] [Module K J] [IsScalarTower K J J] [SMulCommClass K J J]
    [IsCommJordan J] (hns : ¬ HasCentralComponent K J)
    (hZ : Module.finrank K (annihilator K J) = 2) :
    ¬ Nonempty ((J ⧸ annihilatorIdeal K J) ≃ₙₐ[K] J22 K) := by
  rintro ⟨eQ⟩; obtain ⟨θ, hθ, ⟨Φ⟩⟩ := exists_centralExt_comap (s := 2) hZ eQ
  have hli : LinearIndependent K (fun i : Fin 2 ↦ H2.mk K (J22 K) K (coordCocycle θ i)) := by
    by_contra hdep; exact hns ((hasCentralComponent_congr Φ).mp
      ((CentralExt.hasCentralComponent_iff_not_linearIndependent θ hθ).mpr hdep))
  exact (isEmpty_allowableSubspaces_J22_of_two_le (K := K) (s := 2) le_rfl).false
    ⟨coordSpan θ, by rw [coordSpan_def, finrank_span_eq_card hli, Fintype.card_fin],
      by rw [← annihilator_inf_cocycleRadical_eq_subspaceRadical, hθ]⟩
end DimFourBounds

/-! ### Orbit 1: 1-Dimensional Central Extensions of `J31` (Section 7.4) -/

section OrbitJ31
private def j31BilinForm {K : Type u} [Field K] (θ : cocycleSubmodule K (J31 K) (Fin 1 → K)) :
    LinearMap.BilinForm K (Fin 3 → K) :=
  ((θ : J31 K →ₗ[K] J31 K →ₗ[K] (Fin 1 → K)).compr₂ (LinearMap.proj 0)).compl₁₂
    (toBilinAlg (j31Mul K)).toLinearMap
    (toBilinAlg (j31Mul K)).toLinearMap
private theorem j31BilinForm_isSymm {K : Type u} [Field K]
    (θ : cocycleSubmodule K (J31 K) (Fin 1 → K)) : (j31BilinForm θ).IsSymm :=
  ⟨fun x y ↦ congrFun ((isJordanCocycle_of_mem θ).1 ⟨x⟩ ⟨y⟩) 0⟩
private theorem j31BilinForm_nondegenerate {K : Type u} [Field K]
    (θ : cocycleSubmodule K (J31 K) (Fin 1 → K))
    (hθ : annihilator K (J31 K) ⊓ cocycleRadical (θ : J31 K →ₗ[K] J31 K →ₗ[K] (Fin 1 → K)) = ⊥) :
    (j31BilinForm θ).Nondegenerate := by
  have hleft : LinearMap.SeparatingLeft (j31BilinForm θ) := fun x hx ↦ by
    have hrad : (⟨x⟩ : J31 K) ∈ cocycleRadical (θ : J31 K →ₗ[K] J31 K →ₗ[K] (Fin 1 → K)) :=
      mem_cocycleRadical_iff.mpr fun y ↦ funext (Fin.forall_fin_one.mpr (hx y.val))
    exact congrArg BilinAlg.val ((Submodule.mem_bot K).mp
      (hθ ▸ Submodule.mem_inf.mpr ⟨annihilator_J31 K ▸ Submodule.mem_top, hrad⟩))
  exact ⟨hleft, fun y hy ↦ hleft y fun x ↦ ((j31BilinForm_isSymm θ).eq y x).trans (hy x)⟩
private noncomputable def centralExtJ31EquivJ45 {K : Type u} [Field K]
    (θ : cocycleSubmodule K (J31 K) (Fin 1 → K)) (α s : K) (hs : s ≠ 0)
    (eL : (Fin 3 → K) ≃ₗ[K] (Fin 3 → K))
    (hB : ∀ x y : Fin 3 → K, (θ : J31 K →ₗ[K] J31 K →ₗ[K] (Fin 1 → K)) ⟨x⟩ ⟨y⟩ 0 =
        s * (eL x 0 * eL y 0 + eL x 1 * eL y 1 + α * (eL x 2 * eL y 2))) :
    CentralExt θ ≃ₙₐ[K] J45 K α where
  toFun p := ⟨![eL p.base.val 0, eL p.base.val 1, eL p.base.val 2, s⁻¹ * p.center 0]⟩
  invFun u := ⟨⟨eL.symm ![u.val 0, u.val 1, u.val 2]⟩, fun _ ↦ s * u.val 3⟩
  left_inv p := CentralExt.ext (BilinAlg.ext (by
    dsimp only; conv_rhs => rw [← eL.symm_apply_apply p.base.val]
    congr 1; ext i; fin_cases i <;> rfl)) (funext (Fin.forall_fin_one.mpr <| by
      dsimp only; rw [vec4_3, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]))
  right_inv _ := bilinAlg_ext_fin4 (by simp) (by simp) (by simp)
    (by dsimp only; rw [vec4_3, ← mul_assoc, inv_mul_cancel₀ hs, one_mul])
  map_mul' p q := bilinAlg_ext_fin4 (by simp [CentralExt.mul_base, j31_mul_eq_zero])
    (by simp [CentralExt.mul_base, j31_mul_eq_zero])
    (by simp [CentralExt.mul_base, j31_mul_eq_zero])
    (by simp only [BilinAlg.mul_val, j45Mul_apply_3, CentralExt.mul_center, vec4_0, vec4_1,
          vec4_2, vec4_3]; rw [hB p.base.val q.base.val, ← mul_assoc, inv_mul_cancel₀ hs, one_mul])
  map_add' _ _ := bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp [mul_add]
  map_smul' _ _ := bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp [mul_left_comm]

/-- Over an algebraically closed field `K` with `Invertible (2 : K)`, any 1-dimensional central
extension of `J31 K` with `θ^⊥ = ⊥` is isomorphic to `J45 K 1` (Section 7.4, Orbit 1). -/
theorem dim4_ext_J31_algClosed {K : Type u} [Field K] [IsAlgClosed K] [Invertible (2 : K)]
    {J : Type v} [NonUnitalNonAssocCommRing J] [Module K J] [IsScalarTower K J J]
    [SMulCommClass K J J] [IsCommJordan J] (hZ : Module.finrank K (annihilator K J) = 1)
    (eQ : (J ⧸ annihilatorIdeal K J) ≃ₙₐ[K] J31 K) : Nonempty (J ≃ₙₐ[K] J45 K 1) := by
  obtain ⟨θ, hθ, ⟨Φ⟩⟩ := exists_centralExt_comap (s := 1) hZ eQ
  let B := j31BilinForm θ; have hsymm := j31BilinForm_isSymm θ
  have halt : B.IsAlt → B = 0 := fun ha ↦ LinearMap.ext₂ fun x y ↦ by
    have h2 : (2 : K) * B x y = B (x + y) (x + y) - B x x - B y y := by
      simp only [map_add, LinearMap.add_apply]; rw [hsymm.eq y x]; ring
    rw [ha.self_eq_zero, ha.self_eq_zero, ha.self_eq_zero, sub_self, sub_zero] at h2
    exact (mul_eq_zero.mp h2).resolve_left (Invertible.ne_zero (2 : K))
  obtain ⟨v, hv⟩ := hsymm.exists_basis_toMatrix_eq_one IsAlgClosed.isSquare
    (j31BilinForm_nondegenerate θ hθ) halt
  let f : Fin 3 ≃ Fin (Module.finrank K (Fin 3 → K)) := finCongr (by simp)
  let w := v.reindex f.symm
  have hw : ∀ i j : Fin 3, B (w i) (w j) = if i = j then 1 else 0 := fun i j ↦ by
    simpa [w, LinearMap.BilinForm.toMatrix_apply, Matrix.one_apply] using
      congrFun (congrFun hv (f i)) (f j)
  refine ⟨Φ.symm.trans (centralExtJ31EquivJ45 θ 1 1 one_ne_zero w.equivFun fun x y ↦ ?_)⟩
  change B x y = _; rw [← w.sum_repr x, ← w.sum_repr y]
  simp only [Fin.sum_univ_three, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, hw, Module.Basis.equivFun_apply]; simp [Fin.isValue]; ring

/-- Over `ℝ`, any 1-dimensional central extension of `J31 ℝ` with `θ^⊥ = ⊥` is isomorphic to
`J45 ℝ 1` or `J45 ℝ (-1)` (Section 7.4, Orbit 1). -/
theorem dim4_ext_J31_real {J : Type v} [NonUnitalNonAssocCommRing J] [Module ℝ J]
    [IsScalarTower ℝ J J] [SMulCommClass ℝ J J] [IsCommJordan J]
    (hZ : Module.finrank ℝ (annihilator ℝ J) = 1)
    (eQ : (J ⧸ annihilatorIdeal ℝ J) ≃ₙₐ[ℝ] J31 ℝ) :
    Nonempty (J ≃ₙₐ[ℝ] J45 ℝ 1) ∨ Nonempty (J ≃ₙₐ[ℝ] J45 ℝ (-1)) := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  obtain ⟨θ, hθ, ⟨Φ⟩⟩ := exists_centralExt_comap (s := 1) hZ eQ
  let B := j31BilinForm θ; have hsymm := j31BilinForm_isSymm θ; let Q := B.toQuadraticMap
  have hQ : Q.Nondegenerate :=
    (j31BilinForm_nondegenerate θ hθ).toQuadraticMap (LinearMap.BilinForm.isSymm_iff_flip.mp hsymm)
  obtain ⟨e⟩ := QuadraticForm.equivalent_weightedSumSquares_ite_lt_sigNeg Q hQ
  let f : Fin 3 ≃ Fin (Module.finrank ℝ (Fin 3 → ℝ)) := finCongr (by simp)
  let eL : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) := e.toLinearEquiv.trans (LinearEquiv.funCongrLeft ℝ ℝ f)
  let q := sigNeg Q
  have hBsum : ∀ x y : Fin 3 → ℝ, B x y =
      ∑ i : Fin 3, (if (i : ℕ) < q then (-1 : ℝ) else 1) * (eL x i * eL y i) := fun x y ↦ by
    have hpol : 2 * B x y = Q (x + y) - Q x - Q y := by
      change 2 * B x y = B (x + y) (x + y) - B x x - B y y
      simp only [map_add, LinearMap.add_apply]; rw [hsymm.eq y x]; ring
    have heq : ∀ z : Fin 3 → ℝ, Q z =
        ∑ i : Fin 3, (if (i : ℕ) < q then (-1 : ℝ) else 1) * (eL z i * eL z i) := fun z ↦ by
      have hm := (e.map_app z).symm; rw [QuadraticMap.weightedSumSquares_apply] at hm
      rw [hm, ← Fintype.sum_equiv f.symm]; intro j; simp [eL, f, q]
    rw [heq (x + y), heq x, heq y] at hpol
    simp only [map_add, Pi.add_apply, Fin.sum_univ_three] at hpol; rw [Fin.sum_univ_three]; linarith
  have hq : q ≤ 3 := by
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Q hQ
    rw [Module.finrank_fin_fun] at hsum; change sigPos Q + q = 3 at hsum; omega
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with hq0 | hq1 | hq2 | hq3
  · exact Or.inl ⟨Φ.symm.trans (centralExtJ31EquivJ45 θ 1 1 one_ne_zero eL fun x y ↦ by
      change B x y = _; rw [hBsum x y, Fin.sum_univ_three, hq0]; simp)⟩
  · let ePerm := LinearEquiv.funCongrLeft ℝ ℝ (Equiv.swap (0 : Fin 3) 2)
    refine Or.inr ⟨Φ.symm.trans (centralExtJ31EquivJ45 θ (-1) 1 one_ne_zero (eL.trans ePerm)
      fun x y ↦ ?_)⟩
    change B x y = _; rw [hBsum x y, Fin.sum_univ_three, hq1]
    simp [ePerm, Equiv.swap_apply_of_ne_of_ne]; ring
  · exact Or.inr ⟨Φ.symm.trans (centralExtJ31EquivJ45 θ (-1) (-1) (by norm_num) eL fun x y ↦ by
      change B x y = _; rw [hBsum x y, Fin.sum_univ_three, hq2]; simp; ring)⟩
  · exact Or.inl ⟨Φ.symm.trans (centralExtJ31EquivJ45 θ 1 (-1) (by norm_num) eL fun x y ↦ by
      change B x y = _; rw [hBsum x y, Fin.sum_univ_three, hq3]; simp; ring)⟩
end OrbitJ31

/-! ### Orbit 2: 1-Dimensional Central Extensions of `J32` (Section 7.4) -/

section OrbitJ32
private theorem theta_j32_e1_e1 {K : Type u} [Field K]
    (θ : cocycleSubmodule K (J32 K) (Fin 1 → K)) :
    (θ : J32 K →ₗ[K] J32 K →ₗ[K] (Fin 1 → K)) (j32Basis K 1) (j32Basis K 1) 0 = 0 := by
  have he00 : j32Basis K 0 * j32Basis K 0 = j32Basis K 1 := bilinAlg_ext_fin fun i ↦ by
    fin_cases i <;> simp
  have he10 : j32Basis K 1 * j32Basis K 0 = 0 := bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp
  have h := congrFun ((isJordanCocycle_of_mem θ).2 (j32Basis K 0) (j32Basis K 0)) 0
  rw [he00, he10] at h; simpa using h

private theorem j32_cocycle_eval {K : Type u} [Field K]
    (θ : cocycleSubmodule K (J32 K) (Fin 1 → K)) (x y : J32 K) :
    (θ : J32 K →ₗ[K] J32 K →ₗ[K] (Fin 1 → K)) x y 0 =
      (θ : J32 K →ₗ[K] J32 K →ₗ[K] (Fin 1 → K)) (j32Basis K 0) (j32Basis K 0) 0 *
        (x.val 0 * y.val 0) +
      (θ : J32 K →ₗ[K] J32 K →ₗ[K] (Fin 1 → K)) (j32Basis K 0) (j32Basis K 1) 0 *
        (x.val 0 * y.val 1 + x.val 1 * y.val 0) +
      (θ : J32 K →ₗ[K] J32 K →ₗ[K] (Fin 1 → K)) (j32Basis K 0) (j32Basis K 2) 0 *
        (x.val 0 * y.val 2 + x.val 2 * y.val 0) +
      (θ : J32 K →ₗ[K] J32 K →ₗ[K] (Fin 1 → K)) (j32Basis K 1) (j32Basis K 2) 0 *
        (x.val 1 * y.val 2 + x.val 2 * y.val 1) +
      (θ : J32 K →ₗ[K] J32 K →ₗ[K] (Fin 1 → K)) (j32Basis K 2) (j32Basis K 2) 0 *
        (x.val 2 * y.val 2) := by
  have hsym := (isJordanCocycle_of_mem θ).1
  conv_lhs => rw [bilinAlg_fin3_decomp (j32Basis K) (fun i ↦ by simp) x,
    bilinAlg_fin3_decomp (j32Basis K) (fun i ↦ by simp) y]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, hsym (j32Basis K 1) (j32Basis K 0),
    hsym (j32Basis K 2) (j32Basis K 0), hsym (j32Basis K 2) (j32Basis K 1),
    theta_j32_e1_e1 θ, mul_zero, add_zero]; ring

private theorem theta_j32_nondeg_of_e12_eq_zero {K : Type u} [Field K]
    (θ : cocycleSubmodule K (J32 K) (Fin 1 → K))
    (hθ : annihilator K (J32 K) ⊓ cocycleRadical (θ : J32 K →ₗ[K] J32 K →ₗ[K] (Fin 1 → K)) = ⊥)
    (h3 : (θ : J32 K →ₗ[K] J32 K →ₗ[K] (Fin 1 → K)) (j32Basis K 1) (j32Basis K 2) 0 = 0) :
    (θ : J32 K →ₗ[K] J32 K →ₗ[K] (Fin 1 → K)) (j32Basis K 0) (j32Basis K 1) 0 ≠ 0 ∧
      (θ : J32 K →ₗ[K] J32 K →ₗ[K] (Fin 1 → K)) (j32Basis K 2) (j32Basis K 2) 0 ≠ 0 := by
  let f := (θ : J32 K →ₗ[K] J32 K →ₗ[K] (Fin 1 → K))
  let α₁ := f (j32Basis K 0) (j32Basis K 1) 0; let α₂ := f (j32Basis K 0) (j32Basis K 2) 0
  have h1 : α₁ ≠ 0 := fun h0 ↦ (j32Basis K).ne_zero 1 ((Submodule.mem_bot K).mp (hθ ▸
    Submodule.mem_inf.mpr ⟨annihilator_J32 K ▸ Submodule.subset_span (by simp),
      mem_cocycleRadical_iff.mpr fun y ↦ funext (Fin.forall_fin_one.mpr <| by
        have h0' : (θ : J32 K →ₗ[K] J32 K →ₗ[K] (Fin 1 → K))
          (j32Basis K 0) (j32Basis K 1) 0 = 0 := h0
        rw [j32_cocycle_eval, h0', h3]; simp)⟩))
  refine ⟨h1, fun h4 ↦ ?_⟩; let z : J32 K := α₂ • j32Basis K 1 - α₁ • j32Basis K 2
  have hz_ne : z ≠ 0 := fun hz0 ↦ h1 (by simpa [z] using congrArg (fun u : J32 K ↦ u.val 2) hz0)
  have hz_ann : z ∈ annihilator K (J32 K) := by
    rw [annihilator_J32, Submodule.mem_span_pair]; exact ⟨α₂, -α₁, by simp [z, sub_eq_add_neg]⟩
  have hz_rad : z ∈ cocycleRadical f := mem_cocycleRadical_iff.mpr fun y ↦ funext
    (Fin.forall_fin_one.mpr <| by rw [j32_cocycle_eval, h3, h4]; simp [z]; ring)
  exact hz_ne ((Submodule.mem_bot K).mp (hθ ▸ Submodule.mem_inf.mpr ⟨hz_ann, hz_rad⟩))

private noncomputable def centralExtJ32EquivJ46 {K : Type u} [Field K] [Invertible (2 : K)]
    (θ : cocycleSubmodule K (J32 K) (Fin 1 → K))
    (h3 : (θ : J32 K →ₗ[K] J32 K →ₗ[K] (Fin 1 → K)) (j32Basis K 1) (j32Basis K 2) 0 ≠ 0) :
    CentralExt θ ≃ₙₐ[K] J46 K := by
  let f := (θ : J32 K →ₗ[K] J32 K →ₗ[K] (Fin 1 → K)); let b := j32Basis K
  let α₀ := f (b 0) (b 0) 0; let α₁ := f (b 0) (b 1) 0; let α₂ := f (b 0) (b 2) 0
  let α₃ := f (b 1) (b 2) 0; let α₄ := f (b 2) (b 2) 0
  have hα₃ : α₃ ≠ 0 := h3; have h2 : (2 : K) ≠ 0 := Invertible.ne_zero (2 : K)
  let v := -α₁ * α₃⁻¹; let w := -(2 : K)⁻¹ * α₄ * α₃⁻¹
  let u := -(α₂ + w * α₁ + v * α₄ + v * w * α₃) * α₃⁻¹
  let k := α₀ + 2 * u * α₁ + 2 * v * α₂ + 2 * u * v * α₃ + v ^ 2 * α₄
  refine {
    toFun := fun p ↦ let x₀ := p.base.val 0; let x₂ := p.base.val 2 - v * x₀
      let x₁ := p.base.val 1 - u * x₀ - w * x₂; ⟨![x₀, x₁, x₂, α₃⁻¹ * (p.center 0 - k * x₁)]⟩
    invFun := fun z ↦ ⟨⟨![z.val 0, z.val 1 + u * z.val 0 + w * z.val 2, z.val 2 + v * z.val 0]⟩,
      fun _ ↦ k * z.val 1 + α₃ * z.val 3⟩
    left_inv := fun _ ↦ CentralExt.ext (bilinAlg_ext_fin3 (by dsimp only; rw [vec3_0, vec4_0])
      (by dsimp only; rw [vec3_1, vec4_0, vec4_1, vec4_2]; ring)
      (by dsimp only; rw [vec3_2, vec4_0, vec4_2]; ring)) (funext (Fin.forall_fin_one.mpr <| by
        dsimp only; rw [vec4_1, vec4_3]; field_simp [hα₃]; ring))
    right_inv := fun _ ↦ bilinAlg_ext_fin4 rfl (by simp; ring) (by simp)
      (by dsimp only; rw [vec4_3, vec3_0, vec3_1, vec3_2]; field_simp [hα₃]; ring)
    map_mul' := fun _ _ ↦ bilinAlg_ext_fin4 (by simp) (by simp [CentralExt.mul_base])
      (by simp [CentralExt.mul_base]) (by
        simp only [BilinAlg.mul_val, j46Mul_apply_3, CentralExt.mul_base, CentralExt.mul_center,
          vec4_1, vec4_2, vec4_3]; rw [j32_cocycle_eval]
        simp only [j32Mul_apply_0, j32Mul_apply_1, j32Mul_apply_2]
        dsimp only [v, w, u, k, α₀, α₁, α₂, α₃, α₄, f, b]; field_simp [hα₃, h2]; ring)
    map_add' := fun _ _ ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp <;> ring
    map_smul' := fun _ _ ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp <;> ring }

private noncomputable def centralExtJ32EquivJ47 {K : Type u} [Field K]
    (θ : cocycleSubmodule K (J32 K) (Fin 1 → K))
    (h3 : (θ : J32 K →ₗ[K] J32 K →ₗ[K] (Fin 1 → K)) (j32Basis K 1) (j32Basis K 2) 0 = 0)
    (h1 : (θ : J32 K →ₗ[K] J32 K →ₗ[K] (Fin 1 → K)) (j32Basis K 0) (j32Basis K 1) 0 ≠ 0)
    (h4 : (θ : J32 K →ₗ[K] J32 K →ₗ[K] (Fin 1 → K)) (j32Basis K 2) (j32Basis K 2) 0 ≠ 0) :
    CentralExt θ ≃ₙₐ[K] J47 K := by
  let f := (θ : J32 K →ₗ[K] J32 K →ₗ[K] (Fin 1 → K)); let b := j32Basis K
  let α₀ := f (b 0) (b 0) 0; let α₁ := f (b 0) (b 1) 0
  let α₂ := f (b 0) (b 2) 0; let α₄ := f (b 2) (b 2) 0
  have hα₁ : α₁ ≠ 0 := h1; have hα₄ : α₄ ≠ 0 := h4; let r := α₁ * α₄; let s := α₁ ^ 2 * α₄
  have hr : r ≠ 0 := mul_ne_zero hα₁ hα₄; have hs : s ≠ 0 := mul_ne_zero (pow_ne_zero 2 hα₁) hα₄
  have hr3 : r ^ 3 * α₁ ≠ 0 := mul_ne_zero (pow_ne_zero 3 hr) hα₁
  refine {
    toFun := fun p ↦ ⟨![r⁻¹ * p.base.val 0, (r ^ 2)⁻¹ * (p.base.val 1 + α₂ * α₁⁻¹ * p.base.val 2),
      s⁻¹ * p.base.val 2,
      (r ^ 3 * α₁)⁻¹ * (p.center 0 - α₀ * (p.base.val 1 + α₂ * α₁⁻¹ * p.base.val 2))]⟩
    invFun := fun z ↦ ⟨⟨![r * z.val 0, r ^ 2 * z.val 1 - s * (α₂ * α₁⁻¹) * z.val 2, s * z.val 2]⟩,
      fun _ ↦ α₀ * (r ^ 2 * z.val 1) + (r ^ 3 * α₁) * z.val 3⟩
    left_inv := fun _ ↦ CentralExt.ext (bilinAlg_ext_fin3
      (by dsimp only; rw [vec3_0, vec4_0]; field_simp [hr])
      (by dsimp only; rw [vec3_1, vec4_1, vec4_2]; field_simp [hr, hs, hα₁]; ring)
      (by dsimp only; rw [vec3_2, vec4_2]; field_simp [hs])) (funext (Fin.forall_fin_one.mpr <| by
        dsimp only; rw [vec4_1, vec4_3]; field_simp [hr, hr3, hα₁]; ring))
    right_inv := fun _ ↦ bilinAlg_ext_fin4 (by dsimp only; rw [vec4_0, vec3_0]; field_simp [hr])
      (by dsimp only; rw [vec4_1, vec3_1, vec3_2]; field_simp [hr]; ring)
      (by dsimp only; rw [vec4_2, vec3_2]; field_simp [hs])
      (by dsimp only; rw [vec4_3, vec3_1, vec3_2]; field_simp [hr3]; ring)
    map_mul' := fun _ _ ↦ bilinAlg_ext_fin4 (by simp) (by simp [CentralExt.mul_base]; ring)
      (by simp [CentralExt.mul_base]) (by
        simp only [BilinAlg.mul_val, j47Mul_apply_3, CentralExt.mul_base, CentralExt.mul_center,
          vec4_0, vec4_1, vec4_2, vec4_3]; rw [j32_cocycle_eval, h3]
        simp only [j32Mul_apply_1, j32Mul_apply_2]
        dsimp only [r, s, α₀, α₁, α₂, α₄, f, b]; field_simp [hα₁, hα₄]; ring)
    map_add' := fun _ _ ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp <;> ring
    map_smul' := fun _ _ ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp <;> ring }

/-- Over any field `K` with `Invertible (2 : K)`, every 1-dimensional central extension of
`J32 K` with `Z(J32 K) ⊓ θ^⊥ = ⊥` is isomorphic to `J46 K` or `J47 K` (Section 7.4, Orbit 2). -/
theorem dim4_ext_J32 {K : Type u} [Field K] [Invertible (2 : K)] {J : Type v}
    [NonUnitalNonAssocCommRing J] [Module K J] [IsScalarTower K J J] [SMulCommClass K J J]
    [IsCommJordan J] (hZ : Module.finrank K (annihilator K J) = 1)
    (eQ : (J ⧸ annihilatorIdeal K J) ≃ₙₐ[K] J32 K) :
    Nonempty (J ≃ₙₐ[K] J46 K) ∨ Nonempty (J ≃ₙₐ[K] J47 K) := by
  obtain ⟨θ, hθ, ⟨Φ⟩⟩ := exists_centralExt_comap (s := 1) hZ eQ
  by_cases h3 : (θ : J32 K →ₗ[K] J32 K →ₗ[K] (Fin 1 → K)) (j32Basis K 1) (j32Basis K 2) 0 = 0
  · obtain ⟨h1, h4⟩ := theta_j32_nondeg_of_e12_eq_zero θ hθ h3
    exact Or.inr ⟨Φ.symm.trans (centralExtJ32EquivJ47 θ h3 h1 h4)⟩
  · exact Or.inl ⟨Φ.symm.trans (centralExtJ32EquivJ46 θ h3)⟩
end OrbitJ32

/-! ### Orbit 4: 1-Dimensional Central Extensions of `J34` (Section 7.4) -/

section OrbitJ34
private theorem theta_j34_relations {K : Type u} [Field K]
    (θ : cocycleSubmodule K (J34 K) (Fin 1 → K))
    (hθ : annihilator K (J34 K) ⊓ cocycleRadical (θ : J34 K →ₗ[K] J34 K →ₗ[K] (Fin 1 → K)) = ⊥) :
    (θ : J34 K →ₗ[K] J34 K →ₗ[K] (Fin 1 → K)) (j34Basis K 1) (j34Basis K 2) 0 = 0 ∧
      (θ : J34 K →ₗ[K] J34 K →ₗ[K] (Fin 1 → K)) (j34Basis K 1) (j34Basis K 1) 0 =
        (θ : J34 K →ₗ[K] J34 K →ₗ[K] (Fin 1 → K)) (j34Basis K 0) (j34Basis K 2) 0 ∧
      (θ : J34 K →ₗ[K] J34 K →ₗ[K] (Fin 1 → K)) (j34Basis K 2) (j34Basis K 2) 0 = 0 ∧
      (θ : J34 K →ₗ[K] J34 K →ₗ[K] (Fin 1 → K)) (j34Basis K 0) (j34Basis K 2) 0 ≠ 0 := by
  let f := (θ : J34 K →ₗ[K] J34 K →ₗ[K] (Fin 1 → K))
  let e₀ := j34Basis K 0; let e₁ := j34Basis K 1; let e₂ := j34Basis K 2
  have he00 : e₀ * e₀ = e₁ := bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp [e₀, e₁]
  have he01 : e₀ * e₁ = e₂ := bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp [e₀, e₁, e₂]
  have he11 : e₁ * e₁ = 0 := bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp [e₁]
  have h12 : f e₁ e₂ 0 = 0 := by
    have h := congrFun ((isJordanCocycle_of_mem θ).2 e₀ e₁) 0; rw [he00, he01, he11] at h
    simpa [f] using h
  have h11 : f e₁ e₁ 0 = f e₀ e₂ 0 := by
    have h := congrFun ((isJordanCocycle_of_mem θ).2 e₀ e₀) 0; rw [he00, mul_comm e₁ e₀, he01] at h
    exact h
  have h22 : f e₂ e₂ 0 = 0 := by
    have h := congrFun ((isJordanCocycle_of_mem θ).2 (e₀ + e₂) e₀) 0
    have hsq : (e₀ + e₂) * (e₀ + e₂) = e₁ := bilinAlg_ext_fin fun i ↦ by
      fin_cases i <;> simp [e₀, e₁, e₂]
    have hmul : (e₀ + e₂) * e₀ = e₁ := bilinAlg_ext_fin fun i ↦ by
      fin_cases i <;> simp [e₀, e₁, e₂]
    rw [hsq, hmul, mul_comm e₁ e₀, he01, map_add, LinearMap.add_apply, Pi.add_apply] at h
    rw [show f e₁ e₁ 0 = f e₀ e₂ 0 from h11] at h; exact add_eq_left.mp h.symm
  have hr : f e₀ e₂ 0 ≠ 0 := fun h0 ↦ by
    have hrad : e₂ ∈ cocycleRadical f := mem_cocycleRadical_iff.mpr fun y ↦ funext
      (Fin.forall_fin_one.mpr <| by
        rw [bilinAlg_fin3_decomp (j34Basis K) (fun i ↦ by simp) y, map_add, map_add,
          map_smul, map_smul, map_smul]
        change y.val 0 * f e₂ e₀ 0 + y.val 1 * f e₂ e₁ 0 + y.val 2 * f e₂ e₂ 0 = 0
        rw [(isJordanCocycle_of_mem θ).1 e₂ e₀, (isJordanCocycle_of_mem θ).1 e₂ e₁, h0, h12, h22]
        ring)
    exact (j34Basis K).ne_zero 2 ((Submodule.mem_bot K).mp (hθ ▸ Submodule.mem_inf.mpr
      ⟨annihilator_J34 K ▸ Submodule.subset_span (Set.mem_singleton _), hrad⟩))
  exact ⟨h12, h11, h22, hr⟩

/-- Over ANY field `K`, every 1-dimensional central extension of `J34 K` with
`Z(J34 K) ⊓ θ^⊥ = ⊥` is isomorphic to `J411 K` (Section 7.4, Orbit 4). -/
theorem dim4_ext_J34 {K : Type u} [Field K] {J : Type v} [NonUnitalNonAssocCommRing J]
    [Module K J] [IsScalarTower K J J] [SMulCommClass K J J] [IsCommJordan J]
    (hZ : Module.finrank K (annihilator K J) = 1)
    (eQ : (J ⧸ annihilatorIdeal K J) ≃ₙₐ[K] J34 K) : Nonempty (J ≃ₙₐ[K] J411 K) := by
  obtain ⟨θ, hθ, ⟨Φ⟩⟩ := exists_centralExt_comap (s := 1) hZ eQ
  obtain ⟨h12, h11, h22, hr⟩ := theta_j34_relations θ hθ
  let f := (θ : J34 K →ₗ[K] J34 K →ₗ[K] (Fin 1 → K)); let b := j34Basis K
  let p₀ := f (b 0) (b 0) 0; let p₁ := f (b 0) (b 1) 0; let r := f (b 0) (b 2) 0
  have hr' : r ≠ 0 := hr
  have hθval : ∀ x y : J34 K, (θ : J34 K →ₗ[K] J34 K →ₗ[K] (Fin 1 → K)) x y 0 =
      p₀ * (x.val 0 * y.val 0) + p₁ * (x.val 0 * y.val 1 + x.val 1 * y.val 0) +
      r * (x.val 0 * y.val 2 + x.val 2 * y.val 0 + x.val 1 * y.val 1) := fun x y ↦ by
    have hsym := (isJordanCocycle_of_mem θ).1
    conv_lhs => rw [bilinAlg_fin3_decomp (j34Basis K) (fun i ↦ by simp) x,
      bilinAlg_fin3_decomp (j34Basis K) (fun i ↦ by simp) y]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, hsym (j34Basis K 1) (j34Basis K 0),
      hsym (j34Basis K 2) (j34Basis K 0), hsym (j34Basis K 2) (j34Basis K 1),
      h12, h11, h22, mul_zero, add_zero]; dsimp only [p₀, p₁, r, f, b]; ring
  exact ⟨Φ.symm.trans {
    toFun := fun p ↦ ⟨![p.base.val 0, p.base.val 1, p.base.val 2,
      r⁻¹ * (p.center 0 - p₀ * p.base.val 1 - p₁ * p.base.val 2)]⟩
    invFun := fun u ↦ ⟨⟨![u.val 0, u.val 1, u.val 2]⟩,
      fun _ ↦ p₀ * u.val 1 + p₁ * u.val 2 + r * u.val 3⟩
    left_inv := fun _ ↦ CentralExt.ext (bilinAlg_ext_fin fun i ↦ by fin_cases i <;> rfl)
      (funext (Fin.forall_fin_one.mpr <| by
        dsimp only; rw [vec4_1, vec4_2, vec4_3]; field_simp [hr']; ring))
    right_inv := fun _ ↦ bilinAlg_ext_fin4 rfl rfl rfl
      (by dsimp only; rw [vec4_3, vec3_1, vec3_2]; field_simp [hr']; ring)
    map_mul' := fun p q ↦ bilinAlg_ext_fin4 (by simp) (by simp) (by simp) (by
      simp only [BilinAlg.mul_val, j411Mul_apply_3, CentralExt.mul_base, CentralExt.mul_center,
        vec4_0, vec4_1, vec4_2, vec4_3]
      rw [hθval]; simp only [j34Mul_apply_1, j34Mul_apply_2]; field_simp [hr']; ring)
    map_add' := fun _ _ ↦ bilinAlg_ext_fin4 (by simp) (by simp) (by simp) (by simp; ring)
    map_smul' := fun _ _ ↦ bilinAlg_ext_fin4 (by simp) (by simp) (by simp) (by simp; ring) }⟩
end OrbitJ34

/-! ### Orbit 5: 2-Dimensional Central Extensions of `J21` (Section 7.4) -/

section OrbitJ21
open scoped Matrix

private theorem linIndep_of_cocycle_J21 {K : Type u} [Field K]
    (θ : cocycleSubmodule K (J21 K) (Fin 2 → K))
    (hli : LinearIndependent K (fun i : Fin 2 ↦ H2.mk K (J21 K) K (coordCocycle θ i)))
    {a₀ b₀ : J21 K} (hab : LinearIndependent K ![a₀, b₀])
    (hbb : (θ : J21 K →ₗ[K] J21 K →ₗ[K] (Fin 2 → K)) b₀ b₀ ∈
      Submodule.span K {(θ : J21 K →ₗ[K] J21 K →ₗ[K] (Fin 2 → K)) a₀ a₀}) :
    LinearIndependent K ![(θ : J21 K →ₗ[K] J21 K →ₗ[K] (Fin 2 → K)) a₀ a₀,
      (θ : J21 K →ₗ[K] J21 K →ₗ[K] (Fin 2 → K)) a₀ b₀] := by
  let f := (θ : J21 K →ₗ[K] J21 K →ₗ[K] (Fin 2 → K)); let u := f a₀ a₀; let v := f a₀ b₀
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hbb
  have horth : ∀ s : Fin 2 → K, s 0 * u 0 + s 1 * u 1 = 0 → s 0 * v 0 + s 1 * v 1 = 0 →
      s = 0 := fun s hs0 hs1 ↦ by
    let b := j21PairBasis hab
    have hb0 : b 0 = a₀ := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hab _) 0
    have hb1 : b 1 = b₀ := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hab _) 1
    have hη : s 0 • coordCocycle θ 0 + s 1 • coordCocycle θ 1 = 0 := by
      refine Subtype.ext (LinearMap.ext₂ fun x y ↦ ?_)
      conv_lhs => rw [j21PairBasis_decomp b hb0 hb1 x, j21PairBasis_decomp b hb0 hb1 y]
      simp only [Submodule.coe_add, SetLike.val_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, coordCocycle_apply, map_add, map_smul, (isJordanCocycle_of_mem θ).1 b₀ a₀,
        ZeroMemClass.coe_zero, LinearMap.zero_apply]
      rw [← hα]; simp only [Pi.smul_apply, smul_eq_mul]
      change b.repr y 0 * (b.repr x 0 * (s 0 * u 0 + s 1 * u 1) + b.repr x 1 * (s 0 * v 0 +
          s 1 * v 1)) + b.repr y 1 * (b.repr x 0 * (s 0 * v 0 + s 1 * v 1) + b.repr x 1 *
          (s 0 * (α * u 0) + s 1 * (α * u 1))) = 0
      linear_combination (b.repr x 0 * b.repr y 0 + b.repr x 1 * b.repr y 1 * α) * hs0 +
        (b.repr x 0 * b.repr y 1 + b.repr x 1 * b.repr y 0) * hs1
    exact funext ((Fintype.linearIndependent_iff.mp hli) s (by
      rw [Fin.sum_univ_two, ← map_smul, ← map_smul, ← map_add, hη, map_zero]))
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hc' : c 0 • u + c 1 • v = 0 := by simpa [Fin.sum_univ_two] using hc
  by_cases hu0 : u = 0
  · by_cases hv0 : v = 0
    · exact absurd (congrFun (horth ![1, 0] (by simp [hu0]) (by simp [hv0])) 0) one_ne_zero
    · have hs := horth ![-(v 1), v 0] (by simp [hu0]) (by simp; ring)
      exact absurd (fin2_eq_zero (congrFun hs 1) (neg_eq_zero.mp (congrFun hs 0))) hv0
  · by_cases hc1 : c 1 = 0
    · rw [hc1, zero_smul, add_zero, smul_eq_zero] at hc'
      intro i; fin_cases i <;> [exact hc'.resolve_right hu0; exact hc1]
    · have hs := horth ![-(u 1), u 0] (by simp; ring) (by
        have h0 := congrFun hc' 0; have h1 := congrFun hc' 1
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
        apply mul_left_cancel₀ hc1; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination u 0 * h1 - u 1 * h0)
      exact absurd (fin2_eq_zero (congrFun hs 1) (neg_eq_zero.mp (congrFun hs 0))) hu0

private noncomputable def centralExtJ21EquivJ413 {K : Type u} [Field K]
    (θ : cocycleSubmodule K (J21 K) (Fin 2 → K))
    (hli : LinearIndependent K (fun i : Fin 2 ↦ H2.mk K (J21 K) K (coordCocycle θ i)))
    {a₀ b₀ : J21 K} (hab : LinearIndependent K ![a₀, b₀]) {α : K}
    (hbb : (θ : J21 K →ₗ[K] J21 K →ₗ[K] (Fin 2 → K)) b₀ b₀ =
      α • (θ : J21 K →ₗ[K] J21 K →ₗ[K] (Fin 2 → K)) a₀ a₀) : CentralExt θ ≃ₙₐ[K] J413 K α := by
  let f := (θ : J21 K →ₗ[K] J21 K →ₗ[K] (Fin 2 → K)); let u := f a₀ a₀; let v := f a₀ b₀
  have huv := linIndep_of_cocycle_J21 θ hli hab (Submodule.mem_span_singleton.mpr ⟨α, hbb.symm⟩)
  let b := j21PairBasis hab
  have hb0 : b 0 = a₀ := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hab _) 0
  have hb1 : b 1 = b₀ := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hab _) 1
  let c : Module.Basis (Fin 2) K (Fin 2 → K) :=
    basisOfLinearIndependentOfCardEqFinrank huv (by rw [Module.finrank_fin_fun, Fintype.card_fin])
  have hc0 : c 0 = u := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank huv _) 0
  have hc1 : c 1 = v := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank huv _) 1
  have hθc : ∀ x y : J21 K, (θ : J21 K →ₗ[K] J21 K →ₗ[K] (Fin 2 → K)) x y =
      (b.repr x 0 * b.repr y 0 + α * (b.repr x 1 * b.repr y 1)) • c 0 +
      (b.repr x 0 * b.repr y 1 + b.repr x 1 * b.repr y 0) • c 1 := fun x y ↦ by
    conv_lhs => rw [j21PairBasis_decomp b hb0 hb1 x, j21PairBasis_decomp b hb0 hb1 y]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      (isJordanCocycle_of_mem θ).1 b₀ a₀, hbb, hc0, hc1]; module
  exact {
    toFun := fun p ↦ ⟨![b.repr p.base 0, b.repr p.base 1, c.repr p.center 0, c.repr p.center 1]⟩
    invFun := fun z ↦ ⟨z.val 0 • a₀ + z.val 1 • b₀, z.val 2 • u + z.val 3 • v⟩
    left_inv := fun p ↦ CentralExt.ext (j21PairBasis_decomp b hb0 hb1 p.base).symm (by
      dsimp only; rw [vec4_2, vec4_3]
      have hs := (c.sum_repr p.center).symm; rw [Fin.sum_univ_two, hc0, hc1] at hs; exact hs.symm)
    right_inv := fun _ ↦ bilinAlg_ext_fin4 (by dsimp only; rw [vec4_0, ← hb0, ← hb1]; simp)
      (by dsimp only; rw [vec4_1, ← hb0, ← hb1]; simp)
      (by dsimp only; rw [vec4_2, ← hc0, ← hc1]; simp)
      (by dsimp only; rw [vec4_3, ← hc0, ← hc1]; simp)
    map_mul' := fun _ _ ↦ bilinAlg_ext_fin4 (by simp [CentralExt.mul_base, j21_mul_eq_zero])
      (by simp [CentralExt.mul_base, j21_mul_eq_zero])
      (by simp [CentralExt.mul_center, hθc]) (by simp [CentralExt.mul_center, hθc])
    map_add' := fun _ _ ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp
    map_smul' := fun _ _ ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp }

private def j413ZeroEquivJ412 (K : Type u) [CommRing K] : J413 K 0 ≃ₙₐ[K] J412 K where
  toFun x := ⟨x.val⟩; invFun y := ⟨y.val⟩; left_inv _ := rfl; right_inv _ := rfl
  map_mul' _ _ := bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp
  map_add' _ _ := rfl; map_smul' _ _ := rfl

private theorem equiv_J413_of_sq_mul {K : Type u} [Field K] {α β r : K}
    (hα : α ≠ 0) (hr : α = r * r * β) : Nonempty (J413 K α ≃ₙₐ[K] J413 K β) := by
  have hr0 : r ≠ 0 := fun h0 ↦ hα (by simp [hr, h0])
  let u := Units.mk0 r⁻¹ (inv_ne_zero hr0)
  have h : β = (u : K) ^ 2 * α := by rw [hr, Units.val_mk0, pow_two]; field_simp [hr0]
  exact ⟨{
    toFun := fun x ↦ ⟨![x.val 0, (u⁻¹ : Kˣ) • x.val 1, x.val 2, (u⁻¹ : Kˣ) • x.val 3]⟩
    invFun := fun y ↦ ⟨![y.val 0, (u : Kˣ) • y.val 1, y.val 2, (u : Kˣ) • y.val 3]⟩
    left_inv := fun _ ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp
    right_inv := fun _ ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp
    map_mul' := fun x y ↦ bilinAlg_ext_fin4 (by simp) (by simp) (by
      simp only [BilinAlg.mul_val, j413Mul_apply_2, Matrix.cons_val_zero, Matrix.cons_val_one, h,
        Units.smul_def, smul_eq_mul]
      calc x.val 0 * y.val 0 + α * (x.val 1 * y.val 1) = x.val 0 * y.val 0 +
            ((u : K) * ((u⁻¹ : Kˣ) : K)) ^ 2 * (α * (x.val 1 * y.val 1)) := by
              rw [Units.mul_inv, one_pow, one_mul]
        _ = _ := by ring) (by simp [Units.smul_def]; ring)
    map_add' := fun _ _ ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp
    map_smul' := fun _ _ ↦ bilinAlg_ext_fin4 (by simp) (by simp [Units.smul_def, mul_left_comm])
      (by simp) (by simp [Units.smul_def, mul_left_comm]) }⟩

private theorem exists_basis_diag_cocycle_J21 {K : Type u} [Field K] [Invertible (2 : K)]
    (θ : cocycleSubmodule K (J21 K) (Fin 2 → K)) :
    ∃ (a₀ b₀ : J21 K) (α : K), LinearIndependent K ![a₀, b₀] ∧
      (θ : J21 K →ₗ[K] J21 K →ₗ[K] (Fin 2 → K)) b₀ b₀ =
        α • (θ : J21 K →ₗ[K] J21 K →ₗ[K] (Fin 2 → K)) a₀ a₀ := by
  let f := (θ : J21 K →ₗ[K] J21 K →ₗ[K] (Fin 2 → K))
  let e : Fin 2 → J21 K := fun i ↦ j21Basis K i
  let u := f (e 0) (e 0); let v := f (e 0) (e 1); let w := f (e 1) (e 1)
  have hnot : ¬ LinearIndependent K ![u, v, w] := fun hl ↦ by
    have hcard := hl.fintype_card_le_finrank; rw [Fintype.card_fin, Module.finrank_fin_fun] at hcard
    omega
  obtain ⟨c, hc, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hnot
  let α := c 0; let β := c 1; let γ := c 2
  have hne : α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 := by
    fin_cases i₀ <;> [exact Or.inl hi₀; exact Or.inr (Or.inl hi₀); exact Or.inr (Or.inr hi₀)]
  have hrel : α • u + β • v + γ • w = 0 := by
    simpa [α, β, γ, Fin.sum_univ_three, add_assoc] using hc
  let M : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then α else ⅟(2 : K) * β) else (if j = 0 then ⅟(2 : K) * β else γ)
  have hMsymm : M.IsSymm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [M]
  obtain ⟨P, d, ⟨Pu, hPu⟩, hdiag⟩ := hMsymm.exists_isUnit_transpose_mul_mul_eq_diagonal
  let Q : Matrix (Fin 2) (Fin 2) K := (Pu⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ)
  have hPQ : P * Q = 1 := by rw [← hPu, Units.mul_inv]
  have hQP : Q * P = 1 := by rw [← hPu, Units.inv_mul]
  have hMdiag : Qᵀ * Matrix.diagonal d * Q = M := by
    rw [← hdiag]
    calc Qᵀ * (Pᵀ * M * P) * Q = (P * Q)ᵀ * M * (P * Q) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = M := by rw [hPQ, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  let e' : Fin 2 → J21 K := fun k ↦ Q k 0 • e 0 + Q k 1 • e 1
  have he'lin : LinearIndependent K ![e' 0, e' 1] := by
    rw [Fintype.linearIndependent_iff]; intro g hg k
    have hcoeff : ∀ j : Fin 2, g 0 * Q 0 j + g 1 * Q 1 j = 0 := fun j ↦ by
      have hlin : (g 0 * Q 0 0 + g 1 * Q 1 0) • e 0 + (g 0 * Q 0 1 + g 1 * Q 1 1) • e 1 = 0 := by
        calc _ = g 0 • e' 0 + g 1 • e' 1 := by simp only [e', smul_add, add_smul, ← mul_smul]; abel
          _ = 0 := by simpa [Fin.sum_univ_two] using hg
      have h0 := (Fintype.linearIndependent_iff.mp (j21Basis K).linearIndependent)
        ![g 0 * Q 0 0 + g 1 * Q 1 0, g 0 * Q 0 1 + g 1 * Q 1 1]
        (by simpa [e, Fin.sum_univ_two] using hlin) j
      fin_cases j <;> simpa using h0
    calc g k = ∑ l : Fin 2, g l * (Q * P) l k := by rw [hQP]; simp [Matrix.one_apply]
      _ = ∑ j : Fin 2, (g 0 * Q 0 j + g 1 * Q 1 j) * P j k := by
          simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
      _ = 0 := by simp [hcoeff]
  have hdiag_rel : d 0 • f (e' 0) (e' 0) + d 1 • f (e' 1) (e' 1) = 0 := by
    have hQ : ∀ i j : Fin 2, (Qᵀ * Matrix.diagonal d * Q) i j = M i j := fun i j ↦ by rw [hMdiag]
    have h00 := hQ 0 0; have h01 := hQ 0 1; have h11 := hQ 1 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, M, Matrix.of_apply,
      Fin.sum_univ_two, Fin.isValue, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide,
      show (1 : Fin 2) ≠ 0 by decide, mul_ite, mul_zero, add_zero, zero_add] at h00 h01 h11
    have hv01 : β = 2 * (Q 0 0 * d 0 * Q 0 1 + Q 1 0 * d 1 * Q 1 1) := by
      rw [h01, ← mul_assoc, mul_invOf_self, one_mul]
    simp only [e', f, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      (isJordanCocycle_of_mem θ).1 (e 1) (e 0)]
    ext idx; have hidx := congrFun hrel idx
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hidx ⊢
    change d 0 * _ + d 1 * _ = 0; rw [← h00, hv01, ← h11] at hidx; linear_combination hidx
  have hd_ne : d 0 ≠ 0 ∨ d 1 ≠ 0 := by
    by_contra hd0; push Not at hd0
    have hd : Matrix.diagonal d = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [hd0]
    have hM0 : M = 0 := by rw [← hMdiag, hd, Matrix.mul_zero, Matrix.zero_mul]
    have h00 := congrFun (congrFun hM0 0) 0; have h01 := congrFun (congrFun hM0 0) 1
    have h11 := congrFun (congrFun hM0 1) 1
    simp only [M, Matrix.of_apply, Matrix.zero_apply, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide] at h00 h01 h11
    have hβ : β = 0 := by rw [← one_mul β, ← mul_invOf_self (2 : K), mul_assoc, h01, mul_zero]
    rcases hne with h | h | h <;> exact h (by assumption)
  by_cases hd1 : d 1 = 0
  · have hd0 : d 0 ≠ 0 := hd_ne.resolve_right (not_not.mpr hd1)
    have he0 : f (e' 0) (e' 0) = 0 := by
      rw [hd1, zero_smul, add_zero, smul_eq_zero] at hdiag_rel; exact hdiag_rel.resolve_left hd0
    refine ⟨e' 1, e' 0, 0, Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_, by
      change f (e' 0) (e' 0) = 0 • f (e' 1) (e' 1); rw [he0, zero_smul]⟩
    have hg' := (Fintype.linearIndependent_iff.mp he'lin) ![g 1, g 0]
      (by simpa [Fin.sum_univ_two, add_comm] using hg)
    fin_cases i <;> [exact hg' 1; exact hg' 0]
  · refine ⟨e' 0, e' 1, -(d 0 / d 1), he'lin, ?_⟩
    have hsum := eq_neg_of_add_eq_zero_left hdiag_rel; ext i; have hi := congrFun hsum i
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; field_simp [hd1]; rw [hi]; ring

private theorem dim4_ext_J21_exists_equiv {K : Type u} [Field K] [Invertible (2 : K)]
    {J : Type v} [NonUnitalNonAssocCommRing J] [Module K J] [IsScalarTower K J J]
    [SMulCommClass K J J] [IsCommJordan J] (hns : ¬ HasCentralComponent K J)
    (hZ : Module.finrank K (annihilator K J) = 2)
    (eQ : (J ⧸ annihilatorIdeal K J) ≃ₙₐ[K] J21 K) :
    Nonempty (J ≃ₙₐ[K] J412 K) ∨ ∃ α : K, α ≠ 0 ∧ Nonempty (J ≃ₙₐ[K] J413 K α) := by
  obtain ⟨θ, hθ, ⟨Φ⟩⟩ := exists_centralExt_comap (s := 2) hZ eQ
  have hli : LinearIndependent K (fun i : Fin 2 ↦ H2.mk K (J21 K) K (coordCocycle θ i)) := by
    by_contra hdep; exact hns ((hasCentralComponent_congr Φ).mp
      ((CentralExt.hasCentralComponent_iff_not_linearIndependent θ hθ).mpr hdep))
  obtain ⟨a₀, b₀, α, hab, hbb⟩ := exists_basis_diag_cocycle_J21 θ
  let e1 := centralExtJ21EquivJ413 θ hli hab hbb
  by_cases hα : α = 0
  · subst hα; exact Or.inl ⟨Φ.symm.trans (e1.trans (j413ZeroEquivJ412 K))⟩
  · exact Or.inr ⟨α, hα, ⟨Φ.symm.trans e1⟩⟩

/-- Over an algebraically closed field `K` with `Invertible (2 : K)`, every 2-dimensional
central-component-free central extension of `J21 K` is isomorphic to `J412 K` or `J413 K 1`
(`L2446--2474`). -/
theorem dim4_ext_J21_algClosed {K : Type u} [Field K] [IsAlgClosed K] [Invertible (2 : K)]
    {J : Type v} [NonUnitalNonAssocCommRing J] [Module K J] [IsScalarTower K J J]
    [SMulCommClass K J J] [IsCommJordan J] (hns : ¬ HasCentralComponent K J)
    (hZ : Module.finrank K (annihilator K J) = 2)
    (eQ : (J ⧸ annihilatorIdeal K J) ≃ₙₐ[K] J21 K) :
    Nonempty (J ≃ₙₐ[K] J412 K) ∨ Nonempty (J ≃ₙₐ[K] J413 K 1) := by
  rcases dim4_ext_J21_exists_equiv hns hZ eQ with h | ⟨α, hα, ⟨e1⟩⟩
  · exact Or.inl h
  · obtain ⟨r, hr⟩ := IsAlgClosed.isSquare α
    exact Or.inr ⟨e1.trans (equiv_J413_of_sq_mul (β := 1) hα (by rw [hr, mul_one])).some⟩

/-- Over `ℝ`, every 2-dimensional central-component-free central extension of `J21 ℝ` is
isomorphic to `J412 ℝ`, `J413 ℝ 1`, or `J413 ℝ (-1)` (`L2476--2548`). -/
theorem dim4_ext_J21_real {J : Type v} [NonUnitalNonAssocCommRing J] [Module ℝ J]
    [IsScalarTower ℝ J J] [SMulCommClass ℝ J J] [IsCommJordan J]
    (hns : ¬ HasCentralComponent ℝ J) (hZ : Module.finrank ℝ (annihilator ℝ J) = 2)
    (eQ : (J ⧸ annihilatorIdeal ℝ J) ≃ₙₐ[ℝ] J21 ℝ) :
    Nonempty (J ≃ₙₐ[ℝ] J412 ℝ) ∨ Nonempty (J ≃ₙₐ[ℝ] J413 ℝ 1) ∨
      Nonempty (J ≃ₙₐ[ℝ] J413 ℝ (-1)) := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  rcases dim4_ext_J21_exists_equiv hns hZ eQ with h | ⟨α, hα, ⟨e1⟩⟩
  · exact Or.inl h
  · rcases lt_or_gt_of_ne hα with hneg | hpos
    · obtain ⟨r, hr⟩ := Real.isSquare_iff.mpr (by linarith : 0 ≤ -α)
      exact Or.inr (Or.inr ⟨e1.trans (equiv_J413_of_sq_mul (β := -1) hα (by linarith)).some⟩)
    · obtain ⟨r, hr⟩ := Real.isSquare_iff.mpr hpos.le
      exact Or.inr (Or.inl ⟨e1.trans (equiv_J413_of_sq_mul (β := 1) hα (by linarith)).some⟩)
end OrbitJ21
end Papers.arxiv_1301_6349
