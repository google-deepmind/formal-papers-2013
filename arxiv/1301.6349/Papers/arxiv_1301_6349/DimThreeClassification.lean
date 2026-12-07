module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Hegazi, H. Abdelwahab, "Construction
   of Nilpotent Jordan Algebras Over any Arbitrary Fields", arXiv:1301.6349v4,
   https://arxiv.org/abs/1301.6349. Public domain dedication under CC Public Domain
   (https://creativecommons.org/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Papers.arxiv_1301_6349.DimOneAndTwoClassification

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classification of 3-Dimensional Nilpotent Jordan Algebras (`arXiv:1301.6349v4`, Sec. 7.3)

Part 1 of Section 7.3 (`arXiv:1301.6349v4`): structural reduction over arbitrary fields `K`, exact
`J33 K α ≃ₙₐ[K] J33 K β` criterion over arbitrary fields `K`, `J33Alt K ≃ₙₐ[K] J33 K (-1)` for
`[Invertible (2 : K)]`, pairwise separations, the 4-algebra classification over algebraically
closed fields (`char ≠ 2`), the 5-algebra classification over `ℝ`, and associativity in dimension
`≤ 3`. See `DimThreeFieldsAndErrata.lean` for char-2, finite-field, rational, and errata results.
-/

public section

namespace Papers.arxiv_1301_6349

open CommJordan
open LinearMap (BilinAlg)
open NonAssocAlgebra (annihilator squareSubmodule)

universe u v

section Helpers
private theorem bilinAlg_ext_fin {K : Type u} [CommRing K] {n : ℕ}
    {μ : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K)} {x y : BilinAlg μ}
    (h : ∀ i : Fin n, x.val i = y.val i) : x = y := BilinAlg.ext (funext h)
private theorem bilinAlg_ext_fin3 {K : Type u} [CommRing K]
    {μ : (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K)} {x y : BilinAlg μ}
    (h0 : x.val 0 = y.val 0) (h1 : x.val 1 = y.val 1) (h2 : x.val 2 = y.val 2) : x = y :=
  bilinAlg_ext_fin fun i ↦ by fin_cases i <;> [exact h0; exact h1; exact h2]
private def prodAlgCongr {R L₁ L₂ M₁ M₂ : Type*} [CommRing R]
    [NonUnitalNonAssocCommRing L₁] [Module R L₁] [NonUnitalNonAssocCommRing L₂] [Module R L₂]
    [NonUnitalNonAssocCommRing M₁] [Module R M₁] [NonUnitalNonAssocCommRing M₂] [Module R M₂]
    (eL : L₁ ≃ₙₐ[R] L₂) (eM : M₁ ≃ₙₐ[R] M₂) : ProdAlg L₁ M₁ ≃ₙₐ[R] ProdAlg L₂ M₂ where
  toFun p := ⟨eL p.fst, eM p.snd⟩; invFun p := ⟨eL.symm p.fst, eM.symm p.snd⟩
  left_inv p := ProdAlg.ext (eL.symm_apply_apply p.fst) (eM.symm_apply_apply p.snd)
  right_inv p := ProdAlg.ext (eL.apply_symm_apply p.fst) (eM.apply_symm_apply p.snd)
  map_mul' p q := ProdAlg.ext (map_mul eL p.fst q.fst) (map_mul eM p.snd q.snd)
  map_add' p q := ProdAlg.ext (map_add eL p.fst q.fst) (map_add eM p.snd q.snd)
  map_smul' r p := ProdAlg.ext (map_smul eL r p.fst) (map_smul eM r p.snd)
private theorem mul_assoc_of_equiv {K A B : Type*} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] [NonUnitalNonAssocCommRing B] [Module K B]
    (e : A ≃ₙₐ[K] B) (hassoc : ∀ x y z : B, (x * y) * z = x * (y * z)) :
    ∀ x y z : A, (x * y) * z = x * (y * z) := fun x y z ↦
  e.injective (by simp only [map_mul]; exact hassoc (e x) (e y) (e z))
private theorem finrank_annihilator_congr {K A B : Type*} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [NonUnitalNonAssocCommRing B] [Module K B] [IsScalarTower K B B] [SMulCommClass K B B]
    (e : A ≃ₙₐ[K] B) :
    Module.finrank K (annihilator K A) = Module.finrank K (annihilator K B) := by
  rw [← NonAssocAlgebra.annihilator_map e, (NonAssocAlgebra.toLinearEquiv e).finrank_map_eq]
private theorem finrank_squareSubmodule_congr {K A B : Type*} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] [NonUnitalNonAssocCommRing B] [Module K B]
    (e : A ≃ₙₐ[K] B) :
    Module.finrank K (squareSubmodule K A) = Module.finrank K (squareSubmodule K B) := by
  rw [← NonAssocAlgebra.squareSubmodule_map e, (NonAssocAlgebra.toLinearEquiv e).finrank_map_eq]
private theorem not_equiv_ann {K A B : Type*} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [NonUnitalNonAssocCommRing B] [Module K B] [IsScalarTower K B B] [SMulCommClass K B B]
    (h : Module.finrank K (annihilator K A) ≠ Module.finrank K (annihilator K B)) :
    ¬ Nonempty (A ≃ₙₐ[K] B) := fun ⟨e⟩ ↦ h (finrank_annihilator_congr e)
private theorem not_equiv_sq {K A B : Type*} [Field K]
    [NonUnitalNonAssocCommRing A] [Module K A] [NonUnitalNonAssocCommRing B] [Module K B]
    (h : Module.finrank K (squareSubmodule K A) ≠ Module.finrank K (squareSubmodule K B)) :
    ¬ Nonempty (A ≃ₙₐ[K] B) := fun ⟨e⟩ ↦ h (finrank_squareSubmodule_congr e)
private theorem quotient_fin3_mk_eq {K : Type u} [Field K] {n : ℕ}
    (idx : FiniteNilpotentJordan K 3 → Fin n)
    (inv : Fin n → Quotient (finiteNilpotentJordanSetoid K 3))
    {A B : FiniteNilpotentJordan K 3} (e : A.1 ≃ₙₐ[K] B.1) {k : Fin n}
    (hcongr : ∀ {X Y : FiniteNilpotentJordan K 3}, Nonempty (X.1 ≃ₙₐ[K] Y.1) → idx X = idx Y)
    (hB : idx B = k) (hinv : inv k = ⟦B⟧) : inv (idx A) = ⟦A⟧ := by
  rw [(hcongr ⟨e⟩).trans hB, hinv]; exact Quotient.sound ⟨e.symm⟩
private theorem bilinAlg_fin2_decomp {K : Type u} [CommRing K]
    {μ : (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] (Fin 2 → K)}
    (b : Module.Basis (Fin 2) K (BilinAlg μ))
    (hb : ∀ i : Fin 2, (b i).val = Pi.single i (1 : K)) (x : BilinAlg μ) :
    x = x.val 0 • b 0 + x.val 1 • b 1 :=
  bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp [hb]
private noncomputable def j21PairBasis {K : Type u} [Field K] {u v : J21 K}
    (hlin : LinearIndependent K ![u, v]) : Module.Basis (Fin 2) K (J21 K) :=
  basisOfLinearIndependentOfCardEqFinrank hlin (by rw [finrank_J21, Fintype.card_fin])
private theorem j21PairBasis_decomp {K : Type u} [Field K] {u v : J21 K}
    (b : Module.Basis (Fin 2) K (J21 K)) (hb0 : b 0 = u) (hb1 : b 1 = v) (w : J21 K) :
    w = b.repr w 0 • u + b.repr w 1 • v := by
  have hs := (b.sum_repr w).symm; rwa [Fin.sum_univ_two, hb0, hb1] at hs
private theorem inv2_add_sub {K : Type u} [Field K] [Invertible (2 : K)] (a b : K) :
    ⅟(2 : K) * (a + b) + ⅟(2 : K) * (a - b) = a := by
  rw [show ⅟(2 : K) * (a + b) + ⅟(2 : K) * (a - b) = (⅟(2 : K) * 2) * a by ring,
    invOf_mul_self, one_mul]
private theorem inv2_sub_sub {K : Type u} [Field K] [Invertible (2 : K)] (a b : K) :
    ⅟(2 : K) * (a + b) - ⅟(2 : K) * (a - b) = b := by
  rw [show ⅟(2 : K) * (a + b) - ⅟(2 : K) * (a - b) = (⅟(2 : K) * 2) * b by ring,
    invOf_mul_self, one_mul]
private noncomputable def j33Diag {K : Type u} [Field K]
    (θ : cocycleSubmodule K (J21 K) (Fin 1 → K)) (u v : J21 K) (α : K)
    (huu : (θ : J21 K →ₗ[K] J21 K →ₗ[K] (Fin 1 → K)) u u 0 ≠ 0)
    (huv : (θ : J21 K →ₗ[K] J21 K →ₗ[K] (Fin 1 → K)) u v 0 = 0)
    (hvv : (θ : J21 K →ₗ[K] J21 K →ₗ[K] (Fin 1 → K)) v v 0 =
      α * (θ : J21 K →ₗ[K] J21 K →ₗ[K] (Fin 1 → K)) u u 0)
    (hlin : LinearIndependent K ![u, v]) : CentralExt θ ≃ₙₐ[K] J33 K α := by
  have hsymm := (isJordanCocycle_of_mem θ).1
  let b := j21PairBasis hlin
  have hb0 : b 0 = u := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hlin _) 0
  have hb1 : b 1 = v := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hlin _) 1
  let lam : K := (θ : J21 K →ₗ[K] J21 K →ₗ[K] (Fin 1 → K)) u u 0
  have hθval : ∀ x y : J21 K, (θ : J21 K →ₗ[K] J21 K →ₗ[K] (Fin 1 → K)) x y 0 =
      lam * (b.repr x 0 * b.repr y 0 + α * (b.repr x 1 * b.repr y 1)) := fun x y ↦ by
    conv_lhs => rw [j21PairBasis_decomp b hb0 hb1 x, j21PairBasis_decomp b hb0 hb1 y]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, (isJordanCocycle_of_mem θ).1 v u, huv, hvv, mul_zero,
      add_zero, zero_add]; ring
  exact { toFun := fun p ↦ ⟨![b.repr p.base 0, b.repr p.base 1, lam⁻¹ * p.center 0]⟩
          invFun := fun x ↦ ⟨x.val 0 • u + x.val 1 • v, fun _ ↦ lam * x.val 2⟩
          left_inv := fun p ↦ CentralExt.ext (j21PairBasis_decomp b hb0 hb1 p.base).symm
            (funext (Fin.forall_fin_one.mpr <| by
              change lam * (lam⁻¹ * p.center 0) = p.center 0
              rw [← mul_assoc, mul_inv_cancel₀ huu, one_mul]))
          right_inv := fun x ↦ bilinAlg_ext_fin3
            (by change b.repr (x.val 0 • u + x.val 1 • v) 0 = x.val 0; rw [← hb0, ← hb1]; simp)
            (by change b.repr (x.val 0 • u + x.val 1 • v) 1 = x.val 1; rw [← hb0, ← hb1]; simp)
            (by change lam⁻¹ * (lam * x.val 2) = x.val 2
                rw [← mul_assoc, inv_mul_cancel₀ huu, one_mul])
          map_mul' := fun p q ↦ bilinAlg_ext_fin3 (by simp) (by simp) (by
            simp only [BilinAlg.mul_val, j33Mul_apply_2, CentralExt.mul_center,
              Matrix.cons_val_zero, Matrix.cons_val_one]
            change lam⁻¹ * (θ : J21 K →ₗ[K] J21 K →ₗ[K] (Fin 1 → K)) p.base q.base 0 =
              b.repr p.base 0 * b.repr q.base 0 + α * (b.repr p.base 1 * b.repr q.base 1)
            rw [hθval, ← mul_assoc, inv_mul_cancel₀ huu, one_mul])
          map_add' := fun p q ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp [mul_add]
          map_smul' := fun r p ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp [mul_left_comm] }
end Helpers

/-! ### Bundled Representatives in Dimension 3 -/

section BundledObjs
/-- Bundled `FiniteNilpotentJordan K 3` representative for `J31 K`. -/
@[expose] def j31Obj (K : Type u) [Field K] : FiniteNilpotentJordan K 3 :=
  ⟨⟨J31 K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩,
    inferInstance, finrank_J31 K, isNilpotent_J31 K⟩
/-- Bundled `FiniteNilpotentJordan K 3` representative for `J32 K`. -/
@[expose] def j32Obj (K : Type u) [Field K] : FiniteNilpotentJordan K 3 :=
  ⟨⟨J32 K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩,
    inferInstance, finrank_J32 K, isNilpotent_J32 K⟩
/-- Bundled `FiniteNilpotentJordan K 3` representative for `J33 K α`. -/
@[expose] def j33Obj (K : Type u) [Field K] (α : K) : FiniteNilpotentJordan K 3 :=
  ⟨⟨J33 K α, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩,
    inferInstance, finrank_J33 K α, isNilpotent_J33 K α⟩
/-- Bundled `FiniteNilpotentJordan K 3` representative for `J33Alt K`. -/
@[expose] def j33AltObj (K : Type u) [Field K] : FiniteNilpotentJordan K 3 :=
  ⟨⟨J33Alt K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩,
    inferInstance, finrank_J33Alt K, isNilpotent_J33Alt K⟩
/-- Bundled `FiniteNilpotentJordan K 3` representative for `J34 K`. -/
@[expose] def j34Obj (K : Type u) [Field K] : FiniteNilpotentJordan K 3 :=
  ⟨⟨J34 K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩,
    inferInstance, finrank_J34 K, isNilpotent_J34 K⟩
/-- Canonical algebra equivalence `(j31Obj K).1 ≃ₙₐ[K] J31 K`. -/
def j31ObjEquiv (K : Type u) [Field K] : (j31Obj K).1 ≃ₙₐ[K] J31 K :=
  NonUnitalAlgEquiv.refl K _
/-- Canonical algebra equivalence `(j32Obj K).1 ≃ₙₐ[K] J32 K`. -/
def j32ObjEquiv (K : Type u) [Field K] : (j32Obj K).1 ≃ₙₐ[K] J32 K :=
  NonUnitalAlgEquiv.refl K _
/-- Canonical algebra equivalence `(j33Obj K α).1 ≃ₙₐ[K] J33 K α`. -/
def j33ObjEquiv (K : Type u) [Field K] (α : K) : (j33Obj K α).1 ≃ₙₐ[K] J33 K α :=
  NonUnitalAlgEquiv.refl K _
/-- Canonical algebra equivalence `(j33AltObj K).1 ≃ₙₐ[K] J33Alt K`. -/
def j33AltObjEquiv (K : Type u) [Field K] : (j33AltObj K).1 ≃ₙₐ[K] J33Alt K :=
  NonUnitalAlgEquiv.refl K _
/-- Canonical algebra equivalence `(j34Obj K).1 ≃ₙₐ[K] J34 K`. -/
def j34ObjEquiv (K : Type u) [Field K] : (j34Obj K).1 ≃ₙₐ[K] J34 K :=
  NonUnitalAlgEquiv.refl K _
end BundledObjs

/-! ### Structural Reduction Over Arbitrary Fields -/

section StructuralReduction
/-- A 3-dimensional nilpotent Jordan `K`-algebra with a nonzero central component is isomorphic
to `J31 K` or `J32 K`. -/
theorem nonempty_equiv_J31_or_J32_of_hasCentralComponent {K : Type u} [Field K] {J : Type v}
    [NonUnitalNonAssocCommRing J] [Module K J] [IsScalarTower K J J] [SMulCommClass K J J]
    [IsCommJordan J] (hdim : Module.finrank K J = 3) (hnil : NonAssocAlgebra.IsNilpotent K J)
    (hcc : HasCentralComponent K J) :
    Nonempty (J ≃ₙₐ[K] J31 K) ∨ Nonempty (J ≃ₙₐ[K] J32 K) := by
  have : FiniteDimensional K J := Module.finite_of_finrank_pos (by rw [hdim]; norm_num)
  obtain ⟨B, _, _, _, _, _, _, hnilB, hBdim, ⟨Φ⟩⟩ := (hasCentralComponent_nilpotent_iff hnil).mp hcc
  rcases equiv_J21_or_J22_of_finrank_eq_two (by omega : Module.finrank K B = 2) hnilB with
      ⟨⟨eB⟩⟩ | ⟨⟨eB⟩⟩ <;> [exact Or.inl ⟨Φ.trans ((prodAlgCongr eB
        (NonUnitalAlgEquiv.refl K (Abelian K))).trans (j31EquivProdAlg K).symm)⟩;
      exact Or.inr ⟨Φ.trans ((prodAlgCongr eB
        (NonUnitalAlgEquiv.refl K (Abelian K))).trans (j32EquivProdAlg K).symm)⟩]

/-- Any 3-dimensional nilpotent Jordan `K`-algebra with no nonzero central component has
1-dimensional annihilator. -/
theorem finrank_annihilator_eq_one_of_finrank_three_not_hasCentralComponent
    {K : Type u} [Field K] {J : Type v} [NonUnitalNonAssocCommRing J] [Module K J]
    [IsScalarTower K J J] [SMulCommClass K J J] [IsCommJordan J]
    (hdim : Module.finrank K J = 3) (hnil : NonAssocAlgebra.IsNilpotent K J)
    (hns : ¬ HasCentralComponent K J) : Module.finrank K (annihilator K J) = 1 := by
  have : Module.Finite K J := Module.finite_of_finrank_pos (by rw [hdim]; norm_num)
  have : Nontrivial J := Module.nontrivial_of_finrank_pos (by rw [hdim]; norm_num)
  obtain ⟨h1, hlt⟩ := one_le_finrank_annihilator_lt_of_not_hasCentralComponent hnil hns
  rw [hdim] at hlt; by_contra hne
  have h2 : Module.finrank K (annihilator K J) = 2 := by omega
  obtain ⟨J₀, _⟩ := NoCentralCompNilpotentJordan.ofUniversal (K := K) hdim hnil hns h2
  have : Module.Finite K J₀.1 := J₀.2.1
  have hQdim : Module.finrank K (J₀.1 ⧸ annihilatorIdeal K J₀.1) = 1 := by
    have hsum := Submodule.finrank_quotient_add_finrank (annihilatorIdeal K J₀.1).toSubmodule
    change Module.finrank K (J₀.1 ⧸ annihilatorIdeal K J₀.1) +
      Module.finrank K (annihilator K J₀.1) = Module.finrank K J₀.1 at hsum
    rw [J₀.2.2.1, J₀.2.2.2.2.2] at hsum; omega
  obtain ⟨eA⟩ := equiv_abelian_of_finrank_eq_one hQdim
    (NonAssocAlgebra.IsNilpotent.map_surjective (annihilatorIdeal K J₀.1).mkQ_surjective J₀.2.2.2.1)
  obtain ⟨W, _⟩ := exists_allowable_equiv_of_quotient_equiv J₀.2.2.2.2.1 J₀.2.2.2.2.2 eA
  exact (isEmpty_allowableSubspaces_abelian_of_two_le (K := K) (s := 2) le_rfl).false W

private theorem exists_centralExt_comap {K : Type u} [Field K] {J A : Type*}
    [NonUnitalNonAssocCommRing J] [Module K J] [IsScalarTower K J J] [SMulCommClass K J J]
    [IsCommJordan J] [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A]
    [SMulCommClass K A A]
    (hZ : Module.finrank K (annihilator K J) = 1) (eQ : (J ⧸ annihilatorIdeal K J) ≃ₙₐ[K] A) :
    ∃ θ : cocycleSubmodule K A (Fin 1 → K),
      annihilator K A ⊓ cocycleRadical (θ : A →ₗ[K] A →ₗ[K] (Fin 1 → K)) = ⊥ ∧
        Nonempty (CentralExt θ ≃ₙₐ[K] J) := by
  have : FiniteDimensional K (annihilator K J) := Module.finite_of_finrank_pos (by rw [hZ]; omega)
  obtain ⟨θ₀, hθ₀, ⟨Φ₀⟩⟩ := CentralExt.exists_equiv_fin_quotient_annihilator (K := K) (J := J) hZ
  refine ⟨comapCocycle eQ.symm θ₀, ?_,
    ⟨(CentralExt.equivOfEquiv eQ (LinearEquiv.refl K (Fin 1 → K)) θ₀).trans Φ₀⟩⟩
  rw [comapCocycle_coe, annihilator_inf_cocycleRadical_comapBilin, hθ₀, Submodule.comap_bot,
    LinearMap.ker_eq_bot.mpr eQ.symm.injective]

private theorem theta_fin1_e1_eq_zero {K : Type u} [Field K]
    (θ : cocycleSubmodule K (J22 K) (Fin 1 → K)) :
    (θ : J22 K →ₗ[K] J22 K →ₗ[K] (Fin 1 → K)) (j22Basis K 1) (j22Basis K 1) 0 = 0 := by
  let e₀ : J22 K := j22Basis K 0; let e₁ : J22 K := j22Basis K 1
  have he₀₀ : e₀ * e₀ = e₁ := bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp [e₀, e₁]
  have he₁₀ : e₁ * e₀ = 0 := bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp [e₀, e₁]
  have he₁₁ : e₁ * e₁ = 0 := bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp [e₁]
  have h0 := congrFun ((isJordanCocycle_of_mem θ).2 (e₀ + e₁) e₀) 0
  rw [show (e₀ + e₁) * (e₀ + e₁) = e₁ by
        rw [add_mul, mul_add, mul_add, he₀₀, he₁₀, mul_comm e₀ e₁, he₁₀, he₁₁]; simp,
      show (e₀ + e₁) * e₀ = e₁ by rw [add_mul, he₀₀, he₁₀, add_zero], he₁₀] at h0
  change (θ : J22 K →ₗ[K] J22 K →ₗ[K] (Fin 1 → K)) e₁ e₁ 0 =
    (θ : J22 K →ₗ[K] J22 K →ₗ[K] (Fin 1 → K)) (e₀ + e₁) 0 0 at h0
  simpa using h0

private theorem theta_fin1_e0_e1_ne_zero {K : Type u} [Field K]
    (θ : cocycleSubmodule K (J22 K) (Fin 1 → K))
    (hθ : annihilator K (J22 K) ⊓ cocycleRadical (θ : J22 K →ₗ[K] J22 K →ₗ[K] (Fin 1 → K)) = ⊥) :
    (θ : J22 K →ₗ[K] J22 K →ₗ[K] (Fin 1 → K)) (j22Basis K 0) (j22Basis K 1) 0 ≠ 0 := by
  intro h0
  have hrad : j22Basis K 1 ∈ cocycleRadical (θ : J22 K →ₗ[K] J22 K →ₗ[K] (Fin 1 → K)) := by
    rw [mem_cocycleRadical_iff]; intro y; funext k; fin_cases k
    rw [bilinAlg_fin2_decomp (j22Basis K) (fun i ↦ by simp) y, map_add, map_smul, map_smul]
    change y.val 0 * (θ : J22 K →ₗ[K] J22 K →ₗ[K] (Fin 1 → K)) (j22Basis K 1) (j22Basis K 0) 0 +
      y.val 1 * (θ : J22 K →ₗ[K] J22 K →ₗ[K] (Fin 1 → K)) (j22Basis K 1) (j22Basis K 1) 0 = 0
    rw [(isJordanCocycle_of_mem θ).1 (j22Basis K 1) (j22Basis K 0), h0, theta_fin1_e1_eq_zero θ]
    ring
  exact (j22Basis K).ne_zero 1 ((Submodule.mem_bot K).mp (hθ ▸ Submodule.mem_inf.mpr
    ⟨annihilator_J22 K ▸ Submodule.subset_span (Set.mem_singleton _), hrad⟩))

/-- If `J` is a 1-dimensional central extension of `J22 K` with `Z(J ⧸ Z(J)) ∩ θ^⊥ = ⊥`, then
`J ≃ₙₐ[K] J34 K` over any field `K`. -/
theorem equiv_J34_of_quotient_equiv_J22 {K : Type u} [Field K] {J : Type v}
    [NonUnitalNonAssocCommRing J] [Module K J] [IsScalarTower K J J] [SMulCommClass K J J]
    [IsCommJordan J] (hZ : Module.finrank K (annihilator K J) = 1)
    (eQ : (J ⧸ annihilatorIdeal K J) ≃ₙₐ[K] J22 K) : Nonempty (J ≃ₙₐ[K] J34 K) := by
  obtain ⟨θ, hθ, ⟨Φ⟩⟩ := exists_centralExt_comap hZ eQ
  have hβne := theta_fin1_e0_e1_ne_zero θ hθ
  let α : K := (θ : J22 K →ₗ[K] J22 K →ₗ[K] (Fin 1 → K)) (j22Basis K 0) (j22Basis K 0) 0
  let β : K := (θ : J22 K →ₗ[K] J22 K →ₗ[K] (Fin 1 → K)) (j22Basis K 0) (j22Basis K 1) 0
  have hθval : ∀ x y : J22 K, (θ : J22 K →ₗ[K] J22 K →ₗ[K] (Fin 1 → K)) x y 0 =
      α * (x.val 0 * y.val 0) + β * (x.val 0 * y.val 1 + x.val 1 * y.val 0) := fun x y ↦ by
    conv_lhs => rw [bilinAlg_fin2_decomp (j22Basis K) (fun i ↦ by simp) x,
      bilinAlg_fin2_decomp (j22Basis K) (fun i ↦ by simp) y]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, (isJordanCocycle_of_mem θ).1 (j22Basis K 1) (j22Basis K 0),
      theta_fin1_e1_eq_zero θ, mul_zero, add_zero]
    change y.val 0 * (x.val 0 * α + x.val 1 * β) + y.val 1 * (x.val 0 * β) = _; ring
  exact ⟨Φ.symm.trans {
    toFun := fun p ↦ ⟨![p.base.val 0, p.base.val 1, β⁻¹ * (p.center 0 - α * p.base.val 1)]⟩
    invFun := fun u ↦ ⟨⟨![u.val 0, u.val 1]⟩, fun _ ↦ β * u.val 2 + α * u.val 1⟩
    left_inv := fun p ↦ CentralExt.ext (bilinAlg_ext_fin fun i ↦ by fin_cases i <;> rfl)
      (funext (Fin.forall_fin_one.mpr <| by
        change β * (β⁻¹ * (p.center 0 - α * p.base.val 1)) + α * p.base.val 1 = p.center 0
        rw [← mul_assoc, mul_inv_cancel₀ hβne, one_mul, sub_add_cancel]))
    right_inv := fun u ↦ bilinAlg_ext_fin3 rfl rfl (by
      change β⁻¹ * (β * u.val 2 + α * u.val 1 - α * u.val 1) = u.val 2
      rw [add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ hβne, one_mul])
    map_mul' := fun p q ↦ bilinAlg_ext_fin3 (by simp) (by simp) (by
      simp only [BilinAlg.mul_val, j34Mul_apply_2, CentralExt.mul_base, CentralExt.mul_center,
        j22Mul_apply_1, Matrix.cons_val_zero, Matrix.cons_val_one]
      change β⁻¹ * ((θ : J22 K →ₗ[K] J22 K →ₗ[K] (Fin 1 → K)) p.base q.base 0 -
          α * (p.base.val 0 * q.base.val 0)) =
        p.base.val 0 * q.base.val 1 + p.base.val 1 * q.base.val 0
      rw [hθval, add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hβne, one_mul])
    map_add' := fun p q ↦ bilinAlg_ext_fin3 (by simp) (by simp) (by simp; ring)
    map_smul' := fun r p ↦ bilinAlg_ext_fin3 (by simp) (by simp) (by simp; ring) }⟩

private theorem cocycle_J21_nondeg {K : Type u} [Field K]
    (θ : cocycleSubmodule K (J21 K) (Fin 1 → K))
    (hθ : annihilator K (J21 K) ⊓ cocycleRadical (θ : J21 K →ₗ[K] J21 K →ₗ[K] (Fin 1 → K)) = ⊥)
    {u : J21 K} (hu : ∀ w : J21 K,
      (θ : J21 K →ₗ[K] J21 K →ₗ[K] (Fin 1 → K)) u w 0 = 0) : u = 0 := by
  have hrad : u ∈ cocycleRadical (θ : J21 K →ₗ[K] J21 K →ₗ[K] (Fin 1 → K)) := by
    rw [mem_cocycleRadical_iff]; intro w; funext k; fin_cases k; exact hu w
  exact (Submodule.mem_bot K).mp
    (hθ ▸ Submodule.mem_inf.mpr ⟨annihilator_J21 K ▸ Submodule.mem_top, hrad⟩)

/-- If `J` is a 1-dimensional central extension of `J21 K` whose cocycle `θ` is alternating, then
`J ≃ₙₐ[K] J33Alt K` over any field `K` (relevant in characteristic 2). -/
theorem equiv_J33Alt_of_quotient_equiv_J21_alt {K : Type u} [Field K]
    (θ : cocycleSubmodule K (J21 K) (Fin 1 → K))
    (hθ : annihilator K (J21 K) ⊓ cocycleRadical (θ : J21 K →ₗ[K] J21 K →ₗ[K] (Fin 1 → K)) = ⊥)
    (halt : ∀ x : J21 K, (θ : J21 K →ₗ[K] J21 K →ₗ[K] (Fin 1 → K)) x x 0 = 0) :
    Nonempty (CentralExt θ ≃ₙₐ[K] J33Alt K) := by
  let β : K := (θ : J21 K →ₗ[K] J21 K →ₗ[K] (Fin 1 → K)) (j21Basis K 0) (j21Basis K 1) 0
  have hβne : β ≠ 0 := fun h0 ↦ (j21Basis K).ne_zero 0 <| cocycle_J21_nondeg θ hθ fun w ↦ by
    rw [bilinAlg_fin2_decomp (j21Basis K) (fun i ↦ by simp) w, map_add, map_smul, map_smul]
    change w.val 0 * (θ : J21 K →ₗ[K] J21 K →ₗ[K] (Fin 1 → K)) (j21Basis K 0) (j21Basis K 0) 0 +
      w.val 1 * β = 0
    rw [halt (j21Basis K 0), h0, mul_zero, mul_zero, add_zero]
  have hθval : ∀ x y : J21 K, (θ : J21 K →ₗ[K] J21 K →ₗ[K] (Fin 1 → K)) x y 0 =
      β * (x.val 0 * y.val 1 + x.val 1 * y.val 0) := fun x y ↦ by
    conv_lhs => rw [bilinAlg_fin2_decomp (j21Basis K) (fun i ↦ by simp) x,
      bilinAlg_fin2_decomp (j21Basis K) (fun i ↦ by simp) y]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, halt (j21Basis K 0), halt (j21Basis K 1),
      (isJordanCocycle_of_mem θ).1 (j21Basis K 1) (j21Basis K 0), mul_zero, zero_add, add_zero]
    change y.val 0 * (x.val 1 * β) + y.val 1 * (x.val 0 * β) = _; ring
  exact ⟨{ toFun := fun p ↦ ⟨![p.base.val 0, p.base.val 1, β⁻¹ * p.center 0]⟩
           invFun := fun x ↦ ⟨⟨![x.val 0, x.val 1]⟩, fun _ ↦ β * x.val 2⟩
           left_inv := fun p ↦ CentralExt.ext (bilinAlg_ext_fin fun i ↦ by fin_cases i <;> rfl)
             (funext (Fin.forall_fin_one.mpr <| by
               change β * (β⁻¹ * p.center 0) = p.center 0
               rw [← mul_assoc, mul_inv_cancel₀ hβne, one_mul]))
           right_inv := fun x ↦ bilinAlg_ext_fin3 rfl rfl (by
             change β⁻¹ * (β * x.val 2) = x.val 2; rw [← mul_assoc, inv_mul_cancel₀ hβne, one_mul])
           map_mul' := fun p q ↦ bilinAlg_ext_fin3 (by simp) (by simp) (by
             simp only [BilinAlg.mul_val, j33AltMul_apply_2, CentralExt.mul_center,
               Matrix.cons_val_zero, Matrix.cons_val_one]
             change β⁻¹ * (θ : J21 K →ₗ[K] J21 K →ₗ[K] (Fin 1 → K)) p.base q.base 0 =
               p.base.val 0 * q.base.val 1 + p.base.val 1 * q.base.val 0
             rw [hθval, ← mul_assoc, inv_mul_cancel₀ hβne, one_mul])
           map_add' := fun p q ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp [mul_add]
           map_smul' := fun r p ↦ bilinAlg_ext_fin3 (by simp) (by simp) (by simp; ring) }⟩

/-- If `J` is a 1-dimensional central extension of `J21 K` with non-alternating cocycle `θ`, then
2-dimensional Gram--Schmidt produces `α ≠ 0` with `CentralExt θ ≃ₙₐ[K] J33 K α` over ANY field
`K`. -/
theorem equiv_J33_of_quotient_equiv_J21_not_alt {K : Type u} [Field K]
    (θ : cocycleSubmodule K (J21 K) (Fin 1 → K))
    (hθ : annihilator K (J21 K) ⊓ cocycleRadical (θ : J21 K →ₗ[K] J21 K →ₗ[K] (Fin 1 → K)) = ⊥)
    (hnalt : ¬ ∀ x : J21 K, (θ : J21 K →ₗ[K] J21 K →ₗ[K] (Fin 1 → K)) x x 0 = 0) :
    ∃ α : K, α ≠ 0 ∧ Nonempty (CentralExt θ ≃ₙₐ[K] J33 K α) := by
  push Not at hnalt; obtain ⟨u, huu⟩ := hnalt
  have hu0 : u ≠ 0 := fun h0 ↦ huu (by simp [h0])
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : J21 K, v₀ ∉ Submodule.span K {u} := by
    by_contra hall; push Not at hall
    have h1 := congrArg (fun S : Submodule K (J21 K) ↦ Module.finrank K S)
      (eq_top_iff.mpr fun x _ ↦ hall x).symm
    rw [finrank_top, finrank_J21, finrank_span_singleton hu0] at h1; omega
  let t : K := (θ : J21 K →ₗ[K] J21 K →ₗ[K] (Fin 1 → K)) u v₀ 0 /
    (θ : J21 K →ₗ[K] J21 K →ₗ[K] (Fin 1 → K)) u u 0
  let v : J21 K := v₀ - t • u
  have hv0 : v ∉ Submodule.span K {u} := fun hvmem ↦ hv₀ (by
    rw [show v₀ = v + t • u by simp [v]]
    exact Submodule.add_mem _ hvmem (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
  have huv : (θ : J21 K →ₗ[K] J21 K →ₗ[K] (Fin 1 → K)) u v 0 = 0 := by
    change (θ : J21 K →ₗ[K] J21 K →ₗ[K] (Fin 1 → K)) u (v₀ - t • u) 0 = 0
    rw [map_sub, map_smul]
    change (θ : J21 K →ₗ[K] J21 K →ₗ[K] (Fin 1 → K)) u v₀ 0 -
      t * (θ : J21 K →ₗ[K] J21 K →ₗ[K] (Fin 1 → K)) u u 0 = 0
    dsimp [t]; rw [div_mul_cancel₀ _ huu, sub_self]
  have hlin : LinearIndependent K ![u, v] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hsum : c 0 • u + c 1 • v = 0 := by simpa [Fin.sum_univ_two] using hc
    have hc1 : c 1 = 0 := by
      by_contra h1ne; refine hv0 (Submodule.mem_span_singleton.mpr ⟨-(c 1)⁻¹ * c 0, ?_⟩)
      have h2 := eq_neg_of_add_eq_zero_right hsum
      calc (-(c 1)⁻¹ * c 0) • u = (c 1)⁻¹ • (-(c 0 • u)) := by
            rw [neg_mul, neg_smul, mul_smul, smul_neg]
        _ = v := by rw [← h2, inv_smul_smul₀ h1ne]
    have hc0 : c 0 = 0 := by
      rw [hc1, zero_smul, add_zero, smul_eq_zero] at hsum; exact hsum.resolve_right hu0
    fin_cases i <;> assumption
  have hvv_ne : (θ : J21 K →ₗ[K] J21 K →ₗ[K] (Fin 1 → K)) v v 0 ≠ 0 := by
    intro hvv0
    have hrad : ∀ w : J21 K, (θ : J21 K →ₗ[K] J21 K →ₗ[K] (Fin 1 → K)) v w 0 = 0 := fun w ↦ by
      let b := j21PairBasis hlin
      have hb0 : b 0 = u := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hlin _) 0
      have hb1 : b 1 = v := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hlin _) 1
      conv_lhs => rw [j21PairBasis_decomp b hb0 hb1 w]
      simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        (isJordanCocycle_of_mem θ).1 v u, huv, hvv0, mul_zero, add_zero]
    exact hv0 ((cocycle_J21_nondeg θ hθ hrad).symm ▸ Submodule.zero_mem _)
  let α : K := (θ : J21 K →ₗ[K] J21 K →ₗ[K] (Fin 1 → K)) v v 0 /
    (θ : J21 K →ₗ[K] J21 K →ₗ[K] (Fin 1 → K)) u u 0
  exact ⟨α, div_ne_zero hvv_ne huu, ⟨j33Diag θ u v α huu huv (div_mul_cancel₀ _ huu).symm hlin⟩⟩

/-- Over ANY field `K`, every 3-dimensional nilpotent commutative Jordan algebra without a nonzero
central component is isomorphic to `J33 K α` (`α ≠ 0`), `J33Alt K`, or `J34 K`. -/
theorem equiv_J33_or_J33Alt_or_J34_of_not_hasCentralComponent {K : Type u} [Field K] {J : Type v}
    [NonUnitalNonAssocCommRing J] [Module K J] [IsScalarTower K J J] [SMulCommClass K J J]
    [IsCommJordan J] (hdim : Module.finrank K J = 3) (hnil : NonAssocAlgebra.IsNilpotent K J)
    (hns : ¬ HasCentralComponent K J) :
    (∃ α : K, α ≠ 0 ∧ Nonempty (J ≃ₙₐ[K] J33 K α)) ∨
      Nonempty (J ≃ₙₐ[K] J33Alt K) ∨ Nonempty (J ≃ₙₐ[K] J34 K) := by
  have hZ := finrank_annihilator_eq_one_of_finrank_three_not_hasCentralComponent hdim hnil hns
  have : Module.Finite K J := Module.finite_of_finrank_pos (by rw [hdim]; norm_num)
  have hQdim : Module.finrank K (J ⧸ annihilatorIdeal K J) = 2 := by
    have hsum := Submodule.finrank_quotient_add_finrank (annihilatorIdeal K J).toSubmodule
    change Module.finrank K (J ⧸ annihilatorIdeal K J) +
      Module.finrank K (annihilator K J) = Module.finrank K J at hsum
    rw [hdim, hZ] at hsum; omega
  rcases equiv_J21_or_J22_of_finrank_eq_two hQdim (NonAssocAlgebra.IsNilpotent.map_surjective
      (annihilatorIdeal K J).mkQ_surjective hnil) with ⟨⟨eQ⟩⟩ | ⟨⟨eQ⟩⟩
  · obtain ⟨θ, hθ, ⟨Φ⟩⟩ := exists_centralExt_comap hZ eQ
    by_cases halt : ∀ x : J21 K, (θ : J21 K →ₗ[K] J21 K →ₗ[K] (Fin 1 → K)) x x 0 = 0
    · exact Or.inr (Or.inl ⟨Φ.symm.trans (equiv_J33Alt_of_quotient_equiv_J21_alt θ hθ halt).some⟩)
    · obtain ⟨α, hα, ⟨ψ⟩⟩ := equiv_J33_of_quotient_equiv_J21_not_alt θ hθ halt
      exact Or.inl ⟨α, hα, ⟨Φ.symm.trans ψ⟩⟩
  · exact Or.inr (Or.inr (equiv_J34_of_quotient_equiv_J22 hZ eQ))
end StructuralReduction

/-! ### Exact `J33` Criterion and Characteristic-Zero / Square-Closed Specializations -/

section J33Criterion
/-- When `β = u ^ 2 * α` for `u : Kˣ`, `J33 K α ≃ₙₐ[K] J33 K β` over any commutative ring `K`. -/
theorem nonempty_equiv_J33_of_eq_sq_mul {K : Type u} [CommRing K] {α β : K} {u : Kˣ}
    (h : β = (u : K) ^ 2 * α) : Nonempty (J33 K α ≃ₙₐ[K] J33 K β) :=
  ⟨{ toFun := fun x ↦ ⟨![x.val 0, (u⁻¹ : Kˣ) • x.val 1, x.val 2]⟩
     invFun := fun y ↦ ⟨![y.val 0, (u : Kˣ) • y.val 1, y.val 2]⟩
     left_inv := fun x ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp
     right_inv := fun y ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp
     map_mul' := fun x y ↦ bilinAlg_ext_fin3 (by simp) (by simp) (by
       simp only [BilinAlg.mul_val, j33Mul_apply_2, Matrix.cons_val_zero, Matrix.cons_val_one, h,
         Units.smul_def, smul_eq_mul]
       calc x.val 0 * y.val 0 + α * (x.val 1 * y.val 1)
           = x.val 0 * y.val 0 + ((u : K) * ((u⁻¹ : Kˣ) : K)) ^ 2 * (α * (x.val 1 * y.val 1)) := by
             rw [Units.mul_inv, one_pow, one_mul]
         _ = _ := by ring)
     map_add' := fun x y ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp
     map_smul' := fun r x ↦ bilinAlg_ext_fin3 (by simp)
       (by simp [Units.smul_def, mul_left_comm]) (by simp) }⟩

/-- Exact isomorphism criterion for `J33 K α` (`α, β ≠ 0`) over any field `K`:
`J33 K α ≃ₙₐ[K] J33 K β` iff `β = u^2 * α` for some `u : Kˣ`. -/
theorem equiv_J33_iff_exists_sq {K : Type u} [Field K] {α β : K}
    (hα : α ≠ 0) (hβ : β ≠ 0) :
    Nonempty (J33 K α ≃ₙₐ[K] J33 K β) ↔ ∃ u : Kˣ, β = (u : K) ^ 2 * α := by
  refine ⟨fun ⟨Φ⟩ ↦ ?_, fun ⟨u, h⟩ ↦ nonempty_equiv_J33_of_eq_sq_mul h⟩
  have hZ : (NonAssocAlgebra.toLinearEquiv Φ) (j33Basis K α 2) ∈ annihilator K (J33 K β) := by
    rw [← NonAssocAlgebra.annihilator_map Φ]
    exact ⟨j33Basis K α 2, annihilator_J33 K hα ▸ Submodule.subset_span rfl, rfl⟩
  rw [annihilator_J33 K hβ, Submodule.mem_span_singleton] at hZ; obtain ⟨r, hr⟩ := hZ
  have hr0 : r ≠ 0 := fun h0 ↦ (j33Basis K α).ne_zero 2 <|
    Φ.injective ((by simpa [h0] using hr.symm : Φ (j33Basis K α 2) = 0).trans (map_zero Φ).symm)
  have hΦ2 : (Φ (j33Basis K α 2)).val 2 = r := by
    simpa using congrArg (fun u : J33 K β ↦ u.val 2) hr.symm
  let a0 := (Φ (j33Basis K α 0)).val 0; let a1 := (Φ (j33Basis K α 0)).val 1
  let b0 := (Φ (j33Basis K α 1)).val 0; let b1 := (Φ (j33Basis K α 1)).val 1
  have h00 : a0 * a0 + β * (a1 * a1) = r := by
    have hmul := congrArg (fun x : J33 K α ↦ (Φ x).val 2) (bilinAlg_ext_fin fun i ↦ by
      fin_cases i <;> simp : j33Basis K α 0 * j33Basis K α 0 = j33Basis K α 2)
    rw [map_mul] at hmul; simpa [a0, a1, hΦ2] using hmul
  have h11 : b0 * b0 + β * (b1 * b1) = r * α := by
    have hmul := congrArg (fun x : J33 K α ↦ (Φ x).val 2) (bilinAlg_ext_fin fun i ↦ by
      fin_cases i <;> simp : j33Basis K α 1 * j33Basis K α 1 = α • j33Basis K α 2)
    rw [map_mul, map_smul] at hmul; simpa [b0, b1, hΦ2, mul_comm] using hmul
  have h01 : a0 * b0 + β * (a1 * b1) = 0 := by
    have hmul : (Φ (j33Basis K α 0 * j33Basis K α 1)).val 2 = 0 := by
      rw [show j33Basis K α 0 * j33Basis K α 1 = 0 from bilinAlg_ext_fin fun i ↦ by
        fin_cases i <;> simp, map_zero, BilinAlg.zero_val, Pi.zero_apply]
    rw [map_mul] at hmul; simpa [a0, a1, b0, b1] using hmul
  let d : K := a0 * b1 - a1 * b0
  have hdet_eq : d ^ 2 * β = r ^ 2 * α := by
    calc d ^ 2 * β = (a0 * a0 + β * (a1 * a1)) * (b0 * b0 + β * (b1 * b1)) -
            (a0 * b0 + β * (a1 * b1)) ^ 2 := by dsimp [d]; ring
      _ = r ^ 2 * α := by rw [h00, h11, h01]; ring
  have hd0 : d ≠ 0 := fun hd ↦ by
    rw [hd, zero_pow two_ne_zero, zero_mul] at hdet_eq
    exact mul_ne_zero (pow_ne_zero 2 hr0) hα hdet_eq.symm
  refine ⟨Units.mk0 (r / d) (div_ne_zero hr0 hd0), ?_⟩
  rw [Units.val_mk0, div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 2 hd0), mul_comm, hdet_eq]

/-- When `α : K` is a nonzero square, `J33 K α ≃ₙₐ[K] J33 K 1` (without `Invertible 2`). -/
theorem equiv_J33_one_of_isSquare {K : Type u} [Field K] {α : K} (hα : α ≠ 0) (hsq : IsSquare α) :
    Nonempty (J33 K α ≃ₙₐ[K] J33 K 1) := by
  obtain ⟨r, rfl⟩ := hsq; have hr0 : r ≠ 0 := fun h0 ↦ hα (by simp [h0])
  exact nonempty_equiv_J33_of_eq_sq_mul (u := Units.mk0 r⁻¹ (inv_ne_zero hr0))
    (by simp [Units.val_mk0, pow_two]; field_simp [hr0])

/-- When `2` is invertible in `K`, `J33Alt K ≃ₙₐ[K] J33 K (-1)`. -/
theorem equiv_J33Alt_J33_neg_one {K : Type u} [Field K] [Invertible (2 : K)] :
    Nonempty (J33Alt K ≃ₙₐ[K] J33 K (-1)) :=
  ⟨{ toFun := fun x ↦ ⟨![⅟(2 : K) * (x.val 0 + x.val 1),
       ⅟(2 : K) * (x.val 0 - x.val 1), ⅟(2 : K) * x.val 2]⟩
     invFun := fun y ↦ ⟨![y.val 0 + y.val 1, y.val 0 - y.val 1, 2 * y.val 2]⟩
     left_inv := fun x ↦ bilinAlg_ext_fin3 (inv2_add_sub (x.val 0) (x.val 1))
       (inv2_sub_sub (x.val 0) (x.val 1))
       (by change 2 * (⅟(2 : K) * x.val 2) = x.val 2; rw [← mul_assoc, mul_invOf_self, one_mul])
     right_inv := fun y ↦ bilinAlg_ext_fin3
       (inv2_add_sub (y.val 0) (y.val 1) ▸ (by
         simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring))
       (inv2_sub_sub (y.val 0) (y.val 1) ▸ (by
         simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring))
       (by change ⅟(2 : K) * (2 * y.val 2) = y.val 2; rw [← mul_assoc, invOf_mul_self, one_mul])
     map_mul' := fun x y ↦ bilinAlg_ext_fin3 (by simp) (by simp) (by
       simp only [BilinAlg.mul_val, j33Mul_apply_2, j33AltMul_apply_2, Matrix.cons_val_zero,
         Matrix.cons_val_one]
       have hinv : (⅟(2 : K)) ^ 2 * 2 = ⅟(2 : K) := by rw [sq, mul_assoc, invOf_mul_self, mul_one]
       calc ⅟(2 : K) * (x.val 0 * y.val 1 + x.val 1 * y.val 0)
           = (⅟(2 : K) ^ 2 * 2) * (x.val 0 * y.val 1 + x.val 1 * y.val 0) := by rw [hinv]
         _ = _ := by ring)
     map_add' := fun x y ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp <;> ring
     map_smul' := fun r x ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp <;> ring }⟩

/-- Over any field `K` in which every element is a square and `2` is invertible, every
3-dimensional nilpotent commutative Jordan algebra is isomorphic to `J31 K`, `J32 K`, `J33 K 1`,
or `J34 K`. -/
theorem classification_dim_three_of_isSquare {K : Type u} [Field K] [Invertible (2 : K)]
    (hsq : ∀ x : K, IsSquare x) {J : Type v}
    [NonUnitalNonAssocCommRing J] [Module K J] [IsScalarTower K J J] [SMulCommClass K J J]
    [IsCommJordan J] (hdim : Module.finrank K J = 3) (hnil : NonAssocAlgebra.IsNilpotent K J) :
    Nonempty (J ≃ₙₐ[K] J31 K) ∨ Nonempty (J ≃ₙₐ[K] J32 K) ∨
      Nonempty (J ≃ₙₐ[K] J33 K 1) ∨ Nonempty (J ≃ₙₐ[K] J34 K) := by
  by_cases hcc : HasCentralComponent K J
  · exact (nonempty_equiv_J31_or_J32_of_hasCentralComponent hdim hnil hcc).imp id Or.inl
  · rcases equiv_J33_or_J33Alt_or_J34_of_not_hasCentralComponent hdim hnil hcc with
        ⟨α, hα, ⟨e⟩⟩ | ⟨⟨e⟩⟩ | h4
    · exact Or.inr (Or.inr (Or.inl ⟨e.trans (equiv_J33_one_of_isSquare hα (hsq α)).some⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨(e.trans (equiv_J33Alt_J33_neg_one (K := K)).some).trans
        (equiv_J33_one_of_isSquare (K := K) (by norm_num) (hsq (-1))).some⟩))
    · exact Or.inr (Or.inr (Or.inr h4))
end J33Criterion

/-! ### Pairwise Separations Over Arbitrary Fields -/

section Separations
theorem not_equiv_J31_J32 (K : Type u) [Field K] : ¬ Nonempty (J31 K ≃ₙₐ[K] J32 K) :=
  not_equiv_ann (by rw [finrank_annihilator_J31, finrank_annihilator_J32]; omega)
theorem not_equiv_J31_J33 (K : Type u) [Field K] {α : K} (hα : α ≠ 0) :
    ¬ Nonempty (J31 K ≃ₙₐ[K] J33 K α) :=
  not_equiv_ann (by rw [finrank_annihilator_J31, finrank_annihilator_J33 K hα]; omega)
theorem not_equiv_J31_J33Alt (K : Type u) [Field K] : ¬ Nonempty (J31 K ≃ₙₐ[K] J33Alt K) :=
  not_equiv_ann (by rw [finrank_annihilator_J31, finrank_annihilator_J33Alt]; omega)
theorem not_equiv_J31_J34 (K : Type u) [Field K] : ¬ Nonempty (J31 K ≃ₙₐ[K] J34 K) :=
  not_equiv_ann (by rw [finrank_annihilator_J31, finrank_annihilator_J34]; omega)
theorem not_equiv_J32_J33 (K : Type u) [Field K] {α : K} (hα : α ≠ 0) :
    ¬ Nonempty (J32 K ≃ₙₐ[K] J33 K α) :=
  not_equiv_ann (by rw [finrank_annihilator_J32, finrank_annihilator_J33 K hα]; omega)
theorem not_equiv_J32_J33Alt (K : Type u) [Field K] : ¬ Nonempty (J32 K ≃ₙₐ[K] J33Alt K) :=
  not_equiv_ann (by rw [finrank_annihilator_J32, finrank_annihilator_J33Alt]; omega)
theorem not_equiv_J32_J34 (K : Type u) [Field K] : ¬ Nonempty (J32 K ≃ₙₐ[K] J34 K) :=
  not_equiv_ann (by rw [finrank_annihilator_J32, finrank_annihilator_J34]; omega)
theorem not_equiv_J33_J34 (K : Type u) [Field K] (α : K) : ¬ Nonempty (J33 K α ≃ₙₐ[K] J34 K) :=
  not_equiv_sq (by rw [finrank_squareSubmodule_J33, finrank_squareSubmodule_J34]; omega)
theorem not_equiv_J33Alt_J34 (K : Type u) [Field K] : ¬ Nonempty (J33Alt K ≃ₙₐ[K] J34 K) :=
  not_equiv_sq (by rw [finrank_squareSubmodule_J33Alt, finrank_squareSubmodule_J34]; omega)
/-- In characteristic 2, `J33Alt K` and `J33 K α` are not isomorphic (`x^2 = 0` vs. `a^2 = c`). -/
theorem not_equiv_J33Alt_J33_of_char_two {K : Type u} [Field K] (h2 : (2 : K) = 0) (α : K) :
    ¬ Nonempty (J33Alt K ≃ₙₐ[K] J33 K α) := by
  rintro ⟨e⟩; let x : J33Alt K := e.symm (j33Basis K α 0)
  have hx2 : x * x = 0 := bilinAlg_ext_fin3 (by simp) (by simp) (by
    simp only [BilinAlg.mul_val, j33AltMul_apply_2, BilinAlg.zero_val, Pi.zero_apply]
    rw [show x.val 0 * x.val 1 + x.val 1 * x.val 0 = (2 : K) * (x.val 0 * x.val 1) by ring,
      h2, zero_mul])
  have hsq : j33Basis K α 0 * j33Basis K α 0 = 0 := by
    calc j33Basis K α 0 * j33Basis K α 0 = e x * e x := by simp [x]
      _ = e (x * x) := (map_mul e x x).symm
      _ = 0 := by rw [hx2, map_zero]
  simpa using congrArg (fun u : J33 K α ↦ u.val 2) hsq
end Separations

/-! ### Algebraically Closed Fields (`char ≠ 2`) -/

section AlgClosedDimThree
/-- Over an algebraically closed field `K` with `char(K) ≠ 2`, every 3-dimensional nilpotent
commutative Jordan algebra is isomorphic to one of `J31 K, J32 K, J33 K 1, J34 K`. -/
theorem classification_dim_three_algClosed {K : Type u} [Field K] [IsAlgClosed K]
    [Invertible (2 : K)] {J : Type v} [NonUnitalNonAssocCommRing J] [Module K J]
    [IsScalarTower K J J] [SMulCommClass K J J] [IsCommJordan J]
    (hdim : Module.finrank K J = 3) (hnil : NonAssocAlgebra.IsNilpotent K J) :
    Nonempty (J ≃ₙₐ[K] J31 K) ∨ Nonempty (J ≃ₙₐ[K] J32 K) ∨
      Nonempty (J ≃ₙₐ[K] J33 K 1) ∨ Nonempty (J ≃ₙₐ[K] J34 K) :=
  classification_dim_three_of_isSquare IsAlgClosed.isSquare hdim hnil

private noncomputable def algClosedThreeIndex {K : Type u} [Field K]
    (A : FiniteNilpotentJordan K 3) : Fin 4 :=
  let _ := Classical.propDecidable
  if Module.finrank K (annihilator K A.1) = 3 then 0
  else if Module.finrank K (annihilator K A.1) = 2 then 1
  else if Module.finrank K (squareSubmodule K A.1) = 1 then 2 else 3
private theorem algClosedThreeIndex_congr {K : Type u} [Field K]
    {A B : FiniteNilpotentJordan K 3} (h : Nonempty (A.1 ≃ₙₐ[K] B.1)) :
    algClosedThreeIndex A = algClosedThreeIndex B := by
  obtain ⟨e⟩ := h; dsimp [algClosedThreeIndex]
  rw [finrank_annihilator_congr e, finrank_squareSubmodule_congr e]
private theorem algClosedThreeIndex_vals (K : Type u) [Field K] :
    algClosedThreeIndex (j31Obj K) = 0 ∧ algClosedThreeIndex (j32Obj K) = 1 ∧
      algClosedThreeIndex (j33Obj K 1) = 2 ∧ algClosedThreeIndex (j34Obj K) = 3 := by
  dsimp [algClosedThreeIndex, j31Obj, j32Obj, j33Obj, j34Obj]
  rw [finrank_annihilator_J31, finrank_annihilator_J32, finrank_annihilator_J33 K one_ne_zero,
    finrank_squareSubmodule_J33, finrank_annihilator_J34, finrank_squareSubmodule_J34]
  simp

/-- Classification bijection `Quotient (finiteNilpotentJordanSetoid K 3) ≃ Fin 4` for
algebraically closed fields `K` with `char(K) ≠ 2`. -/
noncomputable def quotientFiniteNilpotentJordanThreeEquivAlgClosed (K : Type u) [Field K]
    [IsAlgClosed K] [Invertible (2 : K)] :
    Quotient (finiteNilpotentJordanSetoid K 3) ≃ Fin 4 :=
  let inv : Fin 4 → Quotient (finiteNilpotentJordanSetoid K 3) :=
    ![⟦j31Obj K⟧, ⟦j32Obj K⟧, ⟦j33Obj K 1⟧, ⟦j34Obj K⟧]
  { toFun := Quotient.lift algClosedThreeIndex fun _ _ h ↦ algClosedThreeIndex_congr h
    invFun := inv
    left_inv := fun q ↦ by
      obtain ⟨A, rfl⟩ := Quotient.exists_rep q
      have hv := algClosedThreeIndex_vals K
      rcases classification_dim_three_algClosed A.2.2.1 A.2.2.2 with
          ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ <;> first
        | exact quotient_fin3_mk_eq _ inv e (@algClosedThreeIndex_congr K _) hv.1 rfl
        | exact quotient_fin3_mk_eq _ inv e (@algClosedThreeIndex_congr K _) hv.2.1 rfl
        | exact quotient_fin3_mk_eq _ inv e (@algClosedThreeIndex_congr K _) hv.2.2.1 rfl
        | exact quotient_fin3_mk_eq _ inv e (@algClosedThreeIndex_congr K _) hv.2.2.2 rfl
    right_inv := fun i ↦ by
      have hv := algClosedThreeIndex_vals K
      fin_cases i <;> [exact hv.1; exact hv.2.1; exact hv.2.2.1; exact hv.2.2.2] }

/-- Over an algebraically closed field `K` with `char(K) ≠ 2`, there are exactly `4` isomorphism
classes of 3-dimensional nilpotent commutative Jordan algebras. -/
theorem card_quotient_finiteNilpotentJordan_three_algClosed (K : Type u) [Field K] [IsAlgClosed K]
    [Invertible (2 : K)] :
    Nat.card (Quotient (finiteNilpotentJordanSetoid K 3)) = 4 := by
  rw [Nat.card_congr (quotientFiniteNilpotentJordanThreeEquivAlgClosed K), Nat.card_fin]
end AlgClosedDimThree

/-! ### Real Field `ℝ` -/

section RealDimThree
/-- Over `ℝ`, `J33 ℝ 1` and `J33 ℝ (-1)` are not isomorphic. -/
theorem not_equiv_J33_real_one_neg_one : ¬ Nonempty (J33 ℝ 1 ≃ₙₐ[ℝ] J33 ℝ (-1)) := by
  rw [equiv_J33_iff_exists_sq one_ne_zero (by norm_num)]; rintro ⟨u, hu⟩
  linarith [mul_pos (sq_pos_of_ne_zero u.ne_zero) one_pos]

/-- Over `ℝ`, every 3-dimensional nilpotent commutative Jordan algebra is isomorphic to one of
`J31 ℝ, J32 ℝ, J33 ℝ 1, J33 ℝ (-1), J34 ℝ`. -/
theorem classification_dim_three_real {J : Type v} [NonUnitalNonAssocCommRing J] [Module ℝ J]
    [IsScalarTower ℝ J J] [SMulCommClass ℝ J J] [IsCommJordan J]
    (hdim : Module.finrank ℝ J = 3) (hnil : NonAssocAlgebra.IsNilpotent ℝ J) :
    Nonempty (J ≃ₙₐ[ℝ] J31 ℝ) ∨ Nonempty (J ≃ₙₐ[ℝ] J32 ℝ) ∨
      Nonempty (J ≃ₙₐ[ℝ] J33 ℝ 1) ∨ Nonempty (J ≃ₙₐ[ℝ] J33 ℝ (-1)) ∨
      Nonempty (J ≃ₙₐ[ℝ] J34 ℝ) := by
  by_cases hcc : HasCentralComponent ℝ J
  · exact (nonempty_equiv_J31_or_J32_of_hasCentralComponent hdim hnil hcc).imp id Or.inl
  · rcases equiv_J33_or_J33Alt_or_J34_of_not_hasCentralComponent hdim hnil hcc with
        ⟨α, hα, ⟨e⟩⟩ | ⟨⟨e⟩⟩ | h4
    · rcases lt_or_gt_of_ne hα with hneg | hpos
      · obtain ⟨r, hr⟩ := Real.isSquare_iff.mpr (by linarith : 0 ≤ -α)
        have hr0 : r ≠ 0 := fun h0 ↦ hα (by linarith [show (-α) = 0 by simp [hr, h0]])
        obtain ⟨e1⟩ := nonempty_equiv_J33_of_eq_sq_mul (u := Units.mk0 r⁻¹ (inv_ne_zero hr0))
          (α := α) (β := (-1 : ℝ)) (by
            rw [show α = -(r * r) by linarith, Units.val_mk0, pow_two]; field_simp [hr0])
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e.trans e1⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨e.trans (equiv_J33_one_of_isSquare hα
          (Real.isSquare_iff.mpr hpos.le)).some⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e.trans (equiv_J33Alt_J33_neg_one (K := ℝ)).some⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))

private noncomputable def realThreeIndex (A : FiniteNilpotentJordan ℝ 3) : Fin 5 :=
  let _ := Classical.propDecidable
  if Module.finrank ℝ (annihilator ℝ A.1) = 3 then 0
  else if Module.finrank ℝ (annihilator ℝ A.1) = 2 then 1
  else if Module.finrank ℝ (squareSubmodule ℝ A.1) = 2 then 4
  else if Nonempty (A.1 ≃ₙₐ[ℝ] J33 ℝ 1) then 2 else 3
private theorem realThreeIndex_congr {A B : FiniteNilpotentJordan ℝ 3}
    (h : Nonempty (A.1 ≃ₙₐ[ℝ] B.1)) : realThreeIndex A = realThreeIndex B := by
  obtain ⟨e⟩ := h
  have h1 : Nonempty (A.1 ≃ₙₐ[ℝ] J33 ℝ 1) ↔ Nonempty (B.1 ≃ₙₐ[ℝ] J33 ℝ 1) :=
    ⟨fun ⟨φ⟩ ↦ ⟨e.symm.trans φ⟩, fun ⟨φ⟩ ↦ ⟨e.trans φ⟩⟩
  dsimp [realThreeIndex]
  rw [finrank_annihilator_congr e, finrank_squareSubmodule_congr e, propext h1]
private theorem realThreeIndex_vals :
    realThreeIndex (j31Obj ℝ) = 0 ∧ realThreeIndex (j32Obj ℝ) = 1 ∧
      realThreeIndex (j33Obj ℝ 1) = 2 ∧ realThreeIndex (j33Obj ℝ (-1)) = 3 ∧
      realThreeIndex (j34Obj ℝ) = 4 := by
  have hrefl : Nonempty (J33 ℝ 1 ≃ₙₐ[ℝ] J33 ℝ 1) := ⟨NonUnitalAlgEquiv.refl ℝ _⟩
  have hne : ¬ Nonempty (J33 ℝ (-1) ≃ₙₐ[ℝ] J33 ℝ 1) := fun ⟨φ⟩ ↦
    not_equiv_J33_real_one_neg_one ⟨φ.symm⟩
  dsimp [realThreeIndex, j31Obj, j32Obj, j33Obj, j34Obj]
  rw [finrank_annihilator_J31, finrank_annihilator_J32, finrank_annihilator_J33 ℝ one_ne_zero,
    finrank_annihilator_J33 ℝ (by norm_num : (-1 : ℝ) ≠ 0), finrank_squareSubmodule_J33 ℝ 1,
    finrank_squareSubmodule_J33 ℝ (-1), finrank_annihilator_J34, finrank_squareSubmodule_J34]
  simp [hrefl, hne]

/-- Classification bijection `Quotient (finiteNilpotentJordanSetoid ℝ 3) ≃ Fin 5`. -/
noncomputable def quotientFiniteNilpotentJordanThreeEquivReal :
    Quotient (finiteNilpotentJordanSetoid ℝ 3) ≃ Fin 5 :=
  let inv : Fin 5 → Quotient (finiteNilpotentJordanSetoid ℝ 3) :=
    ![⟦j31Obj ℝ⟧, ⟦j32Obj ℝ⟧, ⟦j33Obj ℝ 1⟧, ⟦j33Obj ℝ (-1)⟧, ⟦j34Obj ℝ⟧]
  { toFun := Quotient.lift realThreeIndex fun _ _ h ↦ realThreeIndex_congr h
    invFun := inv
    left_inv := fun q ↦ by
      obtain ⟨A, rfl⟩ := Quotient.exists_rep q
      have hv := realThreeIndex_vals
      rcases classification_dim_three_real A.2.2.1 A.2.2.2 with
          ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ <;> first
        | exact quotient_fin3_mk_eq _ inv e (@realThreeIndex_congr) hv.1 rfl
        | exact quotient_fin3_mk_eq _ inv e (@realThreeIndex_congr) hv.2.1 rfl
        | exact quotient_fin3_mk_eq _ inv e (@realThreeIndex_congr) hv.2.2.1 rfl
        | exact quotient_fin3_mk_eq _ inv e (@realThreeIndex_congr) hv.2.2.2.1 rfl
        | exact quotient_fin3_mk_eq _ inv e (@realThreeIndex_congr) hv.2.2.2.2 rfl
    right_inv := fun i ↦ by
      have hv := realThreeIndex_vals
      fin_cases i <;> [exact hv.1; exact hv.2.1; exact hv.2.2.1; exact hv.2.2.2.1;
        exact hv.2.2.2.2] }

/-- Over `ℝ`, there are exactly `5` isomorphism classes of 3-dimensional nilpotent commutative
Jordan algebras. -/
theorem card_quotient_finiteNilpotentJordan_three_real :
    Nat.card (Quotient (finiteNilpotentJordanSetoid ℝ 3)) = 5 := by
  rw [Nat.card_congr quotientFiniteNilpotentJordanThreeEquivReal, Nat.card_fin]
end RealDimThree

/-! ### Associativity in Dimension `≤ 3` -/

section AssociativityLeThree
/-- Over ANY field `K`, every finite-dimensional nilpotent commutative Jordan algebra of dimension
`≤ 3` is associative (Section 7.3). -/
theorem associative_of_finrank_le_three {K : Type u} [Field K] {J : Type v}
    [NonUnitalNonAssocCommRing J] [Module K J] [IsScalarTower K J J] [SMulCommClass K J J]
    [IsCommJordan J] [Module.Finite K J] (hdim : Module.finrank K J ≤ 3)
    (hnil : NonAssocAlgebra.IsNilpotent K J) :
    ∀ x y z : J, (x * y) * z = x * (y * z) := by
  rcases lt_or_eq_of_le hdim with hlt | h3
  · exact associative_of_finrank_le_two (by omega) hnil
  · by_cases hcc : HasCentralComponent K J
    · rcases nonempty_equiv_J31_or_J32_of_hasCentralComponent h3 hnil hcc with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ <;>
        first | exact mul_assoc_of_equiv e mul_assoc_J31 | exact mul_assoc_of_equiv e mul_assoc_J32
    · rcases equiv_J33_or_J33Alt_or_J34_of_not_hasCentralComponent h3 hnil hcc with
          ⟨α, _, ⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ <;>
        first | exact mul_assoc_of_equiv e (mul_assoc_J33 α)
              | exact mul_assoc_of_equiv e mul_assoc_J33Alt
              | exact mul_assoc_of_equiv e mul_assoc_J34
end AssociativityLeThree

end Papers.arxiv_1301_6349
