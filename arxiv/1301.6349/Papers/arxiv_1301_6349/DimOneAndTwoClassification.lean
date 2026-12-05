module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Hegazi, H. Abdelwahab, "Construction
   of Nilpotent Jordan Algebras Over any Arbitrary Fields", arXiv:1301.6349v1,
   https://arxiv.org/abs/1301.6349. Public domain dedication under CC Public Domain
   (https://creativecommons.org/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.Jordan.SkjelbredSund
public import Papers.arxiv_1301_6349.ModelsLowDim

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Classification of Nilpotent Jordan Algebras of Dimensions 1 and 2

Sections 7.1–7.2 (`arXiv:1301.6349v1`) over an arbitrary field `K`: dimension-1 uniqueness
(`equiv_J11_of_finrank_eq_one`), `H²(J11 K, K)` orbit analysis
(`centralExt_j11_nonempty_equiv_J22`), dimension-2 classification (`classification_dim_two`,
`not_equiv_J21_J22`, `quotientFiniteNilpotentJordanTwoEquivBool`), and associativity in dimension
`≤ 2` (`associative_of_finrank_le_two`).

## Main declarations

- `equiv_J11_of_finrank_eq_one`, `quotientFiniteNilpotentJordanOneEquivPUnit`,
  `card_quotient_finiteNilpotentJordan_one`, `j11Cocycle`, `j11Allowable`,
  `centralExt_j11_nonempty_equiv_J22`, `nonempty_equiv_J21_of_hasCentralComponent`,
  `nonempty_equiv_J22_of_not_hasCentralComponent`, `classification_dim_two`, `not_equiv_J21_J22`,
  `quotientFiniteNilpotentJordanTwoEquivBool`, `card_quotient_finiteNilpotentJordan_two`,
  `associative_of_finrank_le_two`

## Source correspondence

`main.tex` (`arXiv:1301.6349v1`, Sections 7.1–7.2).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1301_6349

open CommJordan
open LinearMap (BilinAlg)
open NonAssocAlgebra (annihilator)

universe u v

section Helpers
private def prodAlgCongr {R L₁ L₂ M₁ M₂ : Type*} [CommRing R]
    [NonUnitalNonAssocCommRing L₁] [Module R L₁] [NonUnitalNonAssocCommRing L₂] [Module R L₂]
    [NonUnitalNonAssocCommRing M₁] [Module R M₁] [NonUnitalNonAssocCommRing M₂] [Module R M₂]
    (eL : L₁ ≃ₙₐ[R] L₂) (eM : M₁ ≃ₙₐ[R] M₂) : ProdAlg L₁ M₁ ≃ₙₐ[R] ProdAlg L₂ M₂ where
  toFun p := ⟨eL p.fst, eM p.snd⟩
  invFun p := ⟨eL.symm p.fst, eM.symm p.snd⟩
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
end Helpers

/-! ### Section 7.1: Nilpotent Jordan Algebras of Dimension 1 -/

section DimOne
/-- Every 1-dimensional nilpotent commutative non-associative `K`-algebra is `≃ₙₐ[K] J11 K`. -/
theorem equiv_J11_of_finrank_eq_one {K : Type u} [Field K] {J : Type v}
    [NonUnitalNonAssocCommRing J] [Module K J] [IsScalarTower K J J] [SMulCommClass K J J]
    (hdim : Module.finrank K J = 1) (hnil : NonAssocAlgebra.IsNilpotent K J) :
    Nonempty (J ≃ₙₐ[K] J11 K) := by
  obtain ⟨e⟩ := equiv_abelian_of_finrank_eq_one hdim hnil; exact ⟨e.trans (j11EquivAbelian K).symm⟩
/-- Every 1-dimensional nilpotent commutative non-associative `K`-algebra has zero product. -/
theorem mul_eq_zero_of_finrank_eq_one {K : Type u} [Field K] {J : Type v}
    [NonUnitalNonAssocCommRing J] [Module K J] [IsScalarTower K J J] [SMulCommClass K J J]
    (hdim : Module.finrank K J = 1) (hnil : NonAssocAlgebra.IsNilpotent K J) (x y : J) :
    x * y = 0 := by
  obtain ⟨e⟩ := equiv_J11_of_finrank_eq_one hdim hnil
  exact e.injective (by rw [map_mul, map_zero, j11_mul_eq_zero])
/-- Bundled `FiniteNilpotentJordan K 1` representative for `J11 K`. -/
def j11Obj (K : Type u) [Field K] : FiniteNilpotentJordan K 1 :=
  ⟨⟨J11 K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩,
    inferInstance, finrank_J11 K, isNilpotent_J11 K⟩
/-- Up to isomorphism, `J11 K` is the unique 1-dimensional nilpotent Jordan `K`-algebra. -/
def quotientFiniteNilpotentJordanOneEquivPUnit (K : Type u) [Field K] :
    Quotient (finiteNilpotentJordanSetoid K 1) ≃ PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ := ⟦j11Obj K⟧
  left_inv q := by
    obtain ⟨A, rfl⟩ := Quotient.exists_rep q
    exact Quotient.sound ⟨(equiv_J11_of_finrank_eq_one A.2.2.1 A.2.2.2).some.symm⟩
  right_inv _ := rfl
/-- Over any field `K`, `Quotient (finiteNilpotentJordanSetoid K 1)` has cardinality `1`. -/
theorem card_quotient_finiteNilpotentJordan_one (K : Type u) [Field K] :
    Nat.card (Quotient (finiteNilpotentJordanSetoid K 1)) = 1 := by
  rw [Nat.card_congr (quotientFiniteNilpotentJordanOneEquivPUnit K), Nat.card_unique]
end DimOne

/-! ### Section 7.2: Orbit Analysis on `J11` and Dimension-2 Classification -/

section DimTwoOrbits
/-- The canonical nonzero Jordan 2-cocycle `(x, y) ↦ x₀ y₀` (`Σ_{a,a}`) on `J11 K`. -/
def j11Cocycle (K : Type u) [CommRing K] : cocycleSubmodule K (J11 K) K where
  val := LinearMap.mk₂ K (fun x y ↦ x.val 0 * y.val 0)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
  property := ⟨fun _ _ ↦ by dsimp; ring, fun _ _ ↦ by simp⟩
@[simp] theorem j11Cocycle_apply (K : Type u) [CommRing K] (x y : J11 K) :
    (j11Cocycle K : J11 K →ₗ[K] J11 K →ₗ[K] K) x y = x.val 0 * y.val 0 := by rfl
/-- Over any commutative ring `K`, `δ C¹(J11 K, K) = 0`. -/
theorem coboundarySubmodule_J11 (K : Type u) [CommRing K] :
    coboundarySubmodule K (J11 K) K = ⊥ := by
  rw [eq_bot_iff]; intro θ hθ; obtain ⟨f, hf⟩ := mem_coboundarySubmodule_iff.mp hθ
  rw [Submodule.mem_bot]; refine Subtype.ext (LinearMap.ext₂ fun x y ↦ ?_)
  simpa [coboundaryBilin_apply] using LinearMap.congr_fun (LinearMap.congr_fun hf x) y
/-- Over any field `K`, `finrank K (coboundarySubmodule K (J11 K) K) = 0`. -/
theorem finrank_coboundarySubmodule_J11 (K : Type u) [Field K] :
    Module.finrank K (coboundarySubmodule K (J11 K) K) = 0 := by
  rw [coboundarySubmodule_J11, finrank_bot]
/-- Over a field `K`, `j11Cocycle K` is nonzero. -/
theorem j11Cocycle_ne_zero (K : Type u) [Field K] : j11Cocycle K ≠ 0 := by
  intro h0
  have h := LinearMap.congr_fun (LinearMap.congr_fun (congrArg Subtype.val h0) (j11Basis K 0))
    (j11Basis K 0)
  simp at h
/-- `Z²(J11 K, K)` is spanned by `j11Cocycle K`. -/
theorem cocycleSubmodule_J11_eq_span (K : Type u) [CommRing K] :
    (⊤ : Submodule K (cocycleSubmodule K (J11 K) K)) = Submodule.span K {j11Cocycle K} := by
  refine (eq_top_iff.mpr fun θ _ ↦ Submodule.mem_span_singleton.mpr ?_).symm
  refine ⟨(θ : J11 K →ₗ[K] J11 K →ₗ[K] K) (j11Basis K 0) (j11Basis K 0),
    Subtype.ext (LinearMap.ext₂ fun x y ↦ ?_)⟩
  have hx : x = x.val 0 • j11Basis K 0 := BilinAlg.ext (funext fun i ↦ by fin_cases i; simp)
  have hy : y = y.val 0 • j11Basis K 0 := BilinAlg.ext (funext fun i ↦ by fin_cases i; simp)
  conv_rhs => rw [hx, hy]
  simp only [SetLike.val_smul, LinearMap.smul_apply, smul_eq_mul, j11Cocycle_apply, map_smul]; ring
/-- Over any field `K`, `finrank K (cocycleSubmodule K (J11 K) K) = 1`. -/
theorem finrank_cocycleSubmodule_J11 (K : Type u) [Field K] :
    Module.finrank K (cocycleSubmodule K (J11 K) K) = 1 := by
  rw [← finrank_top, cocycleSubmodule_J11_eq_span, finrank_span_singleton (j11Cocycle_ne_zero K)]
/-- The cohomology class `[j11Cocycle K] ∈ H²(J11 K, K)` is nonzero. -/
theorem h2_J11_mk_ne_zero (K : Type u) [Field K] : H2.mk K (J11 K) K (j11Cocycle K) ≠ 0 := by
  intro h0; have hmem := H2.mk_eq_zero_iff.mp h0
  rw [coboundarySubmodule_J11, Submodule.mem_bot] at hmem; exact j11Cocycle_ne_zero K hmem
/-- `H²(J11 K, K)` is spanned by `[j11Cocycle K]`. -/
theorem h2_J11_eq_span (K : Type u) [Field K] :
    (⊤ : Submodule K (H2 K (J11 K) K)) = Submodule.span K {H2.mk K (J11 K) K (j11Cocycle K)} := by
  refine (eq_top_iff.mpr fun c _ ↦ ?_).symm
  induction c using H2.induction_on with
  | h θ =>
    have hmem : θ ∈ Submodule.span K {j11Cocycle K} := by
      rw [← cocycleSubmodule_J11_eq_span]; exact Submodule.mem_top
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
    rw [← hr, map_smul]; exact Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_singleton _))
/-- Over any field `K`, `finrank K (H2 K (J11 K) K) = 1`. -/
theorem finrank_h2_J11 (K : Type u) [Field K] : Module.finrank K (H2 K (J11 K) K) = 1 := by
  rw [← finrank_top, h2_J11_eq_span, finrank_span_singleton (h2_J11_mk_ne_zero K)]
private theorem annihilator_inf_cocycleRadical_j11Cocycle (K : Type u) [Field K] :
    annihilator K (J11 K) ⊓
        cocycleRadical (piCocycle ![j11Cocycle K] : J11 K →ₗ[K] J11 K →ₗ[K] (Fin 1 → K)) =
      ⊥ := by
  rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_inf, mem_cocycleRadical_iff] at hx
  have h0 : x.val 0 = 0 := by
    have h := congrFun (hx.2 (j11Basis K 0)) 0
    rw [← coordCocycle_apply (piCocycle ![j11Cocycle K]) 0 x (j11Basis K 0)] at h
    simpa only [coordCocycle_piCocycle, Matrix.cons_val_zero, Fin.isValue, j11Cocycle_apply,
      j11Basis_val, Pi.single_apply, ite_true, mul_one, Pi.zero_apply] using h
  exact (Submodule.mem_bot K).mpr (BilinAlg.ext (funext fun i ↦ by fin_cases i; exact h0))
private theorem coordSpan_piCocycle_j11Cocycle (K : Type u) [Field K] :
    coordSpan (piCocycle ![j11Cocycle K]) = ⊤ := by
  rw [coordSpan_def]
  have hr : Set.range (fun i : Fin 1 ↦
      H2.mk K (J11 K) K (coordCocycle (piCocycle ![j11Cocycle K]) i)) =
      {H2.mk K (J11 K) K (j11Cocycle K)} := by
    ext c; simp only [Set.mem_range, Fin.exists_fin_one, coordCocycle_piCocycle,
      Matrix.cons_val_zero, Set.mem_singleton_iff, Fin.isValue]; tauto
  rw [hr, h2_J11_eq_span]
/-- The unique 1-dimensional allowable subspace `⊤ ≤ H²(J11 K, K)`. -/
def j11Allowable (K : Type u) [Field K] : allowableSubspaces K (J11 K) 1 :=
  ⟨⊤, by rw [finrank_top, finrank_h2_J11],
    by rw [← coordSpan_piCocycle_j11Cocycle K, ← annihilator_inf_cocycleRadical_eq_subspaceRadical,
         annihilator_inf_cocycleRadical_j11Cocycle K]⟩
@[simp] theorem j11Allowable_coe (K : Type u) [Field K] : (j11Allowable K).1 = ⊤ := by rfl
/-- Every `W : allowableSubspaces K (J11 K) 1` coincides with `j11Allowable K`. -/
theorem allowableSubspaces_J11_eq (K : Type u) [Field K]
    (W : allowableSubspaces K (J11 K) 1) : W = j11Allowable K := by
  have : Module.Finite K (H2 K (J11 K) K) :=
    Module.finite_of_finrank_pos (by rw [finrank_h2_J11]; exact zero_lt_one)
  exact Subtype.ext (Submodule.eq_top_of_finrank_eq (by rw [W.2.1, finrank_h2_J11]))
/-- `allowableSubspaces K (J11 K) 1` has a single `Aut(J11 K)`-orbit. -/
def quotientAutOrbitJ11EquivPUnit (K : Type u) [Field K] :
    Quotient (autOrbitSetoid K (J11 K) 1) ≃ PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ := ⟦j11Allowable K⟧
  left_inv q := by obtain ⟨W, rfl⟩ := Quotient.exists_rep q; rw [allowableSubspaces_J11_eq K W]
  right_inv _ := rfl
/-- There is a unique `Aut(J11 K)`-orbit in `allowableSubspaces K (J11 K) 1`. -/
theorem card_quotient_autOrbit_J11 (K : Type u) [Field K] :
    Nat.card (Quotient (autOrbitSetoid K (J11 K) 1)) = 1 := by
  rw [Nat.card_congr (quotientAutOrbitJ11EquivPUnit K), Nat.card_unique]
/-- The trivial central extension of `J11 K` is isomorphic to `J21 K`. -/
def centralExtZeroJ11EquivJ21 (K : Type u) [CommRing K] :
    CentralExt (0 : cocycleSubmodule K (J11 K) K) ≃ₙₐ[K] J21 K :=
  centralExtZeroEquivProdAlg.trans (j21EquivProdAlg K).symm
/-- The central extension of `J11 K` by `j11Cocycle K` is explicitly isomorphic to `J22 K`. -/
def centralExtJ11CocycleEquivJ22 (K : Type u) [CommRing K] :
    CentralExt (piCocycle ![j11Cocycle K]) ≃ₙₐ[K] J22 K where
  toFun p := ⟨![p.base.val 0, p.center 0]⟩
  invFun u := ⟨⟨fun _ ↦ u.val 0⟩, fun _ ↦ u.val 1⟩
  left_inv p := CentralExt.ext (BilinAlg.ext (funext fun i ↦ by fin_cases i; rfl))
    (funext fun i ↦ by fin_cases i; rfl)
  right_inv u := BilinAlg.ext (funext fun i ↦ by fin_cases i <;> rfl)
  map_mul' p q := BilinAlg.ext (funext (Fin.forall_fin_two.mpr
    ⟨by simp [j22Mul_apply_0],
     by simp only [BilinAlg.mul_val, j22Mul_apply_1, Matrix.cons_val_zero,
          Matrix.cons_val_one]; rfl⟩))
  map_add' _ _ := BilinAlg.ext (funext fun i ↦ by fin_cases i <;> rfl)
  map_smul' _ _ := BilinAlg.ext (funext fun i ↦ by fin_cases i <;> rfl)
@[simp] theorem centralExtJ11CocycleEquivJ22_apply_val (K : Type u) [CommRing K]
    (p : CentralExt (piCocycle ![j11Cocycle K])) :
    (centralExtJ11CocycleEquivJ22 K p).val = ![p.base.val 0, p.center 0] := by rfl
@[simp] theorem centralExtJ11CocycleEquivJ22_symm_base (K : Type u) [CommRing K] (u : J22 K)
    (i : Fin 1) : ((centralExtJ11CocycleEquivJ22 K).symm u).base.val i = u.val 0 := by rfl
@[simp] theorem centralExtJ11CocycleEquivJ22_symm_center (K : Type u) [CommRing K] (u : J22 K)
    (i : Fin 1) : ((centralExtJ11CocycleEquivJ22 K).symm u).center i = u.val 1 := by rfl
/-- Every `W : allowableSubspaces K (J11 K) 1` yields
`CentralExt (cocycleOfAllowable W) ≃ₙₐ[K] J22 K`. -/
theorem centralExt_j11_nonempty_equiv_J22 (K : Type u) [Field K]
    (W : allowableSubspaces K (J11 K) 1) :
    Nonempty (CentralExt (cocycleOfAllowable W) ≃ₙₐ[K] J22 K) := by
  have hns : ¬ HasCentralComponent K (CentralExt (piCocycle ![j11Cocycle K])) := fun h ↦
    not_hasCentralComponent_J22 K
      ((hasCentralComponent_congr (centralExtJ11CocycleEquivJ22 K)).mp h)
  have heq : Nonempty (CentralExt (cocycleOfAllowable W) ≃ₙₐ[K]
      CentralExt (piCocycle ![j11Cocycle K])) := by
    rw [CentralExt.equiv_iff_exists_aut_map_coordSpan (cocycleOfAllowable W)
      (piCocycle ![j11Cocycle K]) (annihilator_inf_cocycleRadical_cocycleOfAllowable W)
      (annihilator_inf_cocycleRadical_j11Cocycle K)
      (not_hasCentralComponent_centralExt_cocycleOfAllowable W) hns]
    refine ⟨NonUnitalAlgEquiv.refl K (J11 K), ?_⟩
    rw [coordSpan_cocycleOfAllowable, allowableSubspaces_J11_eq K W, j11Allowable_coe,
      coordSpan_piCocycle_j11Cocycle]
    ext c; simp only [Submodule.mem_map, LinearEquiv.coe_coe, actH2_refl, exists_eq_right]
  obtain ⟨Φ⟩ := heq; exact ⟨Φ.trans (centralExtJ11CocycleEquivJ22 K)⟩
end DimTwoOrbits

section DimTwoClassification
/-- Bundled `FiniteNilpotentJordan K 2` representative for `J21 K`. -/
def j21Obj (K : Type u) [Field K] : FiniteNilpotentJordan K 2 :=
  ⟨⟨J21 K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩,
    inferInstance, finrank_J21 K, isNilpotent_J21 K⟩
/-- Bundled `FiniteNilpotentJordan K 2` representative for `J22 K`. -/
def j22Obj (K : Type u) [Field K] : FiniteNilpotentJordan K 2 :=
  ⟨⟨J22 K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩,
    inferInstance, finrank_J22 K, isNilpotent_J22 K⟩
/-- A 2-dim nilpotent Jordan `K`-algebra with a nonzero central component is `≃ₙₐ[K] J21 K`. -/
theorem nonempty_equiv_J21_of_hasCentralComponent {K : Type u} [Field K] {J : Type v}
    [NonUnitalNonAssocCommRing J] [Module K J] [IsScalarTower K J J] [SMulCommClass K J J]
    [IsCommJordan J] (hdim : Module.finrank K J = 2) (hnil : NonAssocAlgebra.IsNilpotent K J)
    (hcc : HasCentralComponent K J) : Nonempty (J ≃ₙₐ[K] J21 K) := by
  have : FiniteDimensional K J := Module.finite_of_finrank_pos (by rw [hdim]; norm_num)
  obtain ⟨B, _, _, _, _, _, _, hnilB, _, ⟨Φ⟩⟩ := (hasCentralComponent_nilpotent_iff hnil).mp hcc
  obtain ⟨eB⟩ := equiv_J11_of_finrank_eq_one (by omega : Module.finrank K B = 1) hnilB
  exact ⟨Φ.trans ((prodAlgCongr eB (NonUnitalAlgEquiv.refl K (Abelian K))).trans
    (j21EquivProdAlg K).symm)⟩
/-- A 2-dim nilpotent Jordan `K`-algebra with no nonzero central component is `≃ₙₐ[K] J22 K`. -/
theorem nonempty_equiv_J22_of_not_hasCentralComponent {K : Type u} [Field K] {J : Type v}
    [NonUnitalNonAssocCommRing J] [Module K J] [IsScalarTower K J J] [SMulCommClass K J J]
    [IsCommJordan J] (hdim : Module.finrank K J = 2) (hnil : NonAssocAlgebra.IsNilpotent K J)
    (hns : ¬ HasCentralComponent K J) : Nonempty (J ≃ₙₐ[K] J22 K) := by
  have : Module.Finite K J := Module.finite_of_finrank_pos (by rw [hdim]; norm_num)
  have : Nontrivial J := Module.nontrivial_of_finrank_pos (by rw [hdim]; norm_num)
  have hJannBounds := one_le_finrank_annihilator_lt_of_not_hasCentralComponent hnil hns
  have hJann : Module.finrank K (annihilator K J) = 1 := by omega
  obtain ⟨J₀, e₀⟩ := NoCentralCompNilpotentJordan.ofUniversal (K := K) hdim hnil hns hJann
  have : Module.Finite K J₀.1 := J₀.2.1
  have hQdim : Module.finrank K (J₀.1 ⧸ annihilatorIdeal K J₀.1) = 1 := by
    have hsum := Submodule.finrank_quotient_add_finrank (annihilatorIdeal K J₀.1).toSubmodule
    change Module.finrank K (J₀.1 ⧸ annihilatorIdeal K J₀.1) +
      Module.finrank K (annihilator K J₀.1) = Module.finrank K J₀.1 at hsum
    rw [J₀.2.2.1, J₀.2.2.2.2.2] at hsum; omega
  obtain ⟨eA⟩ := equiv_J11_of_finrank_eq_one hQdim (NonAssocAlgebra.IsNilpotent.map_surjective
    (annihilatorIdeal K J₀.1).mkQ_surjective J₀.2.2.2.1)
  obtain ⟨W, ⟨Φ⟩⟩ := exists_allowable_equiv_of_quotient_equiv J₀.2.2.2.2.1 J₀.2.2.2.2.2 eA
  obtain ⟨ψ⟩ := centralExt_j11_nonempty_equiv_J22 K W; exact ⟨(e₀.trans Φ.symm).trans ψ⟩
/-- Classification of 2-dim nilpotent Jordan `K`-algebras (Section 7.2): `J21 K` vs `J22 K`. -/
theorem classification_dim_two {K : Type u} [Field K] {J : Type v}
    [NonUnitalNonAssocCommRing J] [Module K J] [IsScalarTower K J J] [SMulCommClass K J J]
    [IsCommJordan J] (hdim : Module.finrank K J = 2) (hnil : NonAssocAlgebra.IsNilpotent K J) :
    (HasCentralComponent K J → Nonempty (J ≃ₙₐ[K] J21 K)) ∧
      (¬ HasCentralComponent K J → Nonempty (J ≃ₙₐ[K] J22 K)) :=
  ⟨nonempty_equiv_J21_of_hasCentralComponent hdim hnil,
    nonempty_equiv_J22_of_not_hasCentralComponent hdim hnil⟩
/-- Every 2-dim nilpotent commutative Jordan `K`-algebra is `≃ₙₐ[K] J21 K` or `J22 K`. -/
theorem equiv_J21_or_J22_of_finrank_eq_two {K : Type u} [Field K] {J : Type v}
    [NonUnitalNonAssocCommRing J] [Module K J] [IsScalarTower K J J] [SMulCommClass K J J]
    [IsCommJordan J] (hdim : Module.finrank K J = 2) (hnil : NonAssocAlgebra.IsNilpotent K J) :
    Nonempty (J ≃ₙₐ[K] J21 K) ∨ Nonempty (J ≃ₙₐ[K] J22 K) := by
  by_cases hcc : HasCentralComponent K J
  · exact Or.inl ((classification_dim_two hdim hnil).1 hcc)
  · exact Or.inr ((classification_dim_two hdim hnil).2 hcc)
/-- Over any field `K`, `J21 K` and `J22 K` are not isomorphic. -/
theorem not_equiv_J21_J22 (K : Type u) [Field K] : ¬ Nonempty (J21 K ≃ₙₐ[K] J22 K) := by
  rintro ⟨e⟩
  exact not_hasCentralComponent_J22 K ((hasCentralComponent_congr e).mp (hasCentralComponent_J21 K))
/-- A 2-dim nilpotent Jordan `K`-algebra is `≃ₙₐ[K] J21 K` iff it has a central component. -/
theorem equiv_J21_iff_hasCentralComponent {K : Type u} [Field K] {J : Type v}
    [NonUnitalNonAssocCommRing J] [Module K J] [IsScalarTower K J J] [SMulCommClass K J J]
    [IsCommJordan J] (hdim : Module.finrank K J = 2) (hnil : NonAssocAlgebra.IsNilpotent K J) :
    Nonempty (J ≃ₙₐ[K] J21 K) ↔ HasCentralComponent K J :=
  ⟨fun ⟨e⟩ ↦ (hasCentralComponent_congr e).mpr (hasCentralComponent_J21 K),
    (classification_dim_two hdim hnil).1⟩
/-- A 2-dim nilpotent Jordan `K`-algebra is `≃ₙₐ[K] J22 K` iff it has no central component. -/
theorem equiv_J22_iff_not_hasCentralComponent {K : Type u} [Field K] {J : Type v}
    [NonUnitalNonAssocCommRing J] [Module K J] [IsScalarTower K J J] [SMulCommClass K J J]
    [IsCommJordan J] (hdim : Module.finrank K J = 2) (hnil : NonAssocAlgebra.IsNilpotent K J) :
    Nonempty (J ≃ₙₐ[K] J22 K) ↔ ¬ HasCentralComponent K J :=
  ⟨fun ⟨e⟩ hcc ↦ not_hasCentralComponent_J22 K ((hasCentralComponent_congr e).mp hcc),
    (classification_dim_two hdim hnil).2⟩
/-- Classification bijection `Quotient (finiteNilpotentJordanSetoid K 2) ≃ Bool`. -/
noncomputable def quotientFiniteNilpotentJordanTwoEquivBool (K : Type u) [Field K] :
    Quotient (finiteNilpotentJordanSetoid K 2) ≃ Bool :=
  let _ := Classical.propDecidable
  { toFun := Quotient.lift (fun A ↦ decide (HasCentralComponent K A.1)) fun _ _ ⟨e⟩ ↦ by
      simp [hasCentralComponent_congr e]
    invFun := fun b ↦ cond b ⟦j21Obj K⟧ ⟦j22Obj K⟧
    left_inv := fun q ↦ by
      obtain ⟨A, rfl⟩ := Quotient.exists_rep q
      by_cases hcc : HasCentralComponent K A.1
      · change cond (decide (HasCentralComponent K A.1)) ⟦j21Obj K⟧ ⟦j22Obj K⟧ = ⟦A⟧
        rw [decide_eq_true hcc, Bool.cond_true]
        exact Quotient.sound
          ⟨(nonempty_equiv_J21_of_hasCentralComponent A.2.2.1 A.2.2.2 hcc).some.symm⟩
      · change cond (decide (HasCentralComponent K A.1)) ⟦j21Obj K⟧ ⟦j22Obj K⟧ = ⟦A⟧
        rw [decide_eq_false hcc, Bool.cond_false]
        exact Quotient.sound
          ⟨(nonempty_equiv_J22_of_not_hasCentralComponent A.2.2.1 A.2.2.2 hcc).some.symm⟩
    right_inv := fun b ↦ by
      cases b
      · exact decide_eq_false (not_hasCentralComponent_J22 K)
      · exact decide_eq_true (hasCentralComponent_J21 K) }
@[simp] theorem quotientFiniteNilpotentJordanTwoEquivBool_j21 (K : Type u) [Field K] :
    quotientFiniteNilpotentJordanTwoEquivBool K ⟦j21Obj K⟧ = true :=
  ((quotientFiniteNilpotentJordanTwoEquivBool K).eq_symm_apply).mp rfl
@[simp] theorem quotientFiniteNilpotentJordanTwoEquivBool_j22 (K : Type u) [Field K] :
    quotientFiniteNilpotentJordanTwoEquivBool K ⟦j22Obj K⟧ = false :=
  ((quotientFiniteNilpotentJordanTwoEquivBool K).eq_symm_apply).mp rfl
/-- Over any field `K`, `Quotient (finiteNilpotentJordanSetoid K 2)` has cardinality `2`. -/
theorem card_quotient_finiteNilpotentJordan_two (K : Type u) [Field K] :
    Nat.card (Quotient (finiteNilpotentJordanSetoid K 2)) = 2 := by
  rw [Nat.card_congr (quotientFiniteNilpotentJordanTwoEquivBool K), Nat.card_eq_fintype_card,
    Fintype.card_bool]
/-- Every finite-dim nilpotent commutative Jordan `K`-algebra of dim `≤ 2` is associative. -/
theorem associative_of_finrank_le_two {K : Type u} [Field K] {J : Type v}
    [NonUnitalNonAssocCommRing J] [Module K J] [IsScalarTower K J J] [SMulCommClass K J J]
    [IsCommJordan J] [Module.Finite K J] (hdim : Module.finrank K J ≤ 2)
    (hnil : NonAssocAlgebra.IsNilpotent K J) :
    ∀ x y z : J, (x * y) * z = x * (y * z) := by
  rcases (by omega : Module.finrank K J = 0 ∨ Module.finrank K J = 1 ∨ Module.finrank K J = 2)
      with h0 | h1 | h2
  · have hsub : Subsingleton J := Module.finrank_zero_iff.mp h0
    intro x y z; exact Subsingleton.elim _ _
  · obtain ⟨e⟩ := equiv_J11_of_finrank_eq_one h1 hnil; exact mul_assoc_of_equiv e mul_assoc_J11
  · rcases equiv_J21_or_J22_of_finrank_eq_two h2 hnil with hJ | hJ
    · obtain ⟨e⟩ := hJ; exact mul_assoc_of_equiv e mul_assoc_J21
    · obtain ⟨e⟩ := hJ; exact mul_assoc_of_equiv e mul_assoc_J22
end DimTwoClassification

end Papers.arxiv_1301_6349
