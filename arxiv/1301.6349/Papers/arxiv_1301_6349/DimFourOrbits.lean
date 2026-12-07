module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Hegazi, H. Abdelwahab, "Construction
   of Nilpotent Jordan Algebras Over any Arbitrary Fields", arXiv:1301.6349v4,
   https://arxiv.org/abs/1301.6349. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1301_6349.DimFourOrbitsPart1
public import Papers.arxiv_1301_6349.DimFourOrbitsPart2

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Dimension-4 Orbit Classification Summary and Separating Invariants

Assembles Parts 1 and 2 of the Section 7.4 Skjelbred--Sund orbit analysis into exhaustive lists
for central-component-free 4-dimensional nilpotent commutative Jordan algebras over algebraically
closed fields (`char ≠ 2`) and over `ℝ`, together with isomorphism-invariant quotient, square, and
`centralizerOfSq` separating invariants used in the dimension-4 classification theorems.

## Main declarations

- `exists_dim4_not_hasCentralComponent_algClosed`, `exists_dim4_not_hasCentralComponent_real`
- `quotientAnnihilatorCongr`, `hasCentralComponent_quotient_annihilator_congr`,
  `forall_sq_eq_zero_imp_mem_annihilator_congr`,
  `forall_quotient_sq_eq_zero_imp_mem_annihilator_congr`
- `centralizerOfSq`, `exists_centralizerOfSq_sq_notMem_annihilator_J48`,
  `forall_centralizerOfSq_sq_eq_zero_J49`, `centralizerOfSq_J410_profile`
- `quotientAnnihilator_J46_equiv_J32`, `quotientAnnihilator_J48_equiv_J33`,
  `quotientAnnihilator_J49_equiv_J33`, `quotientAnnihilator_J410_equiv_J33`
- `j32ErratumCocycle`, `erratum_j32_case2_counterexample`, `j33ErratumCocycle`,
  `erratum_aut_J33_diag_counterexample`, `erratum_aut_J33_cocycleAction_counterexample`

## Source correspondence

- `main.tex` (`arXiv:1301.6349v4`, Section 7.4, Orbits 1--5).

## Formalization Notes

- `erratum_j32_case2_counterexample`: refutes Section 7.4 Orbit 2 Case 2 condition
  (`(α₂, α₄) ≠ (0, 0)` in `α₃ = 0` for `J32`; `α₄ ≠ 0` is required).
- `erratum_aut_J33_diag_counterexample` and `erratum_aut_J33_cocycleAction_counterexample`: refute
  Section 7.4 Orbit 3 `Aut(J33^α)` condition (`a₁₂² + α a₂₂² = a₃₃` instead of `α a₃₃`) and the
  `α₄'`, `α₅'` cocycle action formulas.
-/

public section

namespace Papers.arxiv_1301_6349

open CommJordan
open LinearMap (BilinAlg)
open NonAssocAlgebra (annihilator squareSubmodule)

universe u v

section Helpers

private noncomputable def quotientEquivOfAnnihilator {K : Type u} [Field K] {J A : Type*}
    [NonUnitalNonAssocCommRing J] [Module K J] [IsScalarTower K J J] [SMulCommClass K J J]
    [NonUnitalNonAssocCommRing A] [Module K A]
    (proj : J →ₙₐ[K] A) (hsurj : Function.Surjective proj)
    (hker : ∀ x : J, proj x = 0 ↔ x ∈ annihilator K J) :
    (J ⧸ annihilatorIdeal K J) ≃ₙₐ[K] A :=
  let I := annihilatorIdeal K J
  let f : (J ⧸ I) →ₙₐ[K] A := I.liftQ proj fun x hx ↦
    NonAssocAlgebra.Ideal.mem_ker.mpr ((hker x).mpr ((mem_annihilatorIdeal_iff K).mp hx))
  { toFun := f
    invFun := fun a ↦ I.mkQ (Classical.choose (hsurj a))
    left_inv := fun q ↦ by
      obtain ⟨x, rfl⟩ := I.mkQ_surjective q
      dsimp only [f]
      rw [NonAssocAlgebra.Ideal.liftQ_mkQ, ← sub_eq_zero, ← map_sub,
        NonAssocAlgebra.Ideal.mkQ_eq_zero_iff, mem_annihilatorIdeal_iff, ← hker, map_sub,
        Classical.choose_spec (hsurj (proj x)), sub_self]
    right_inv := fun a ↦ by
      dsimp only [f]
      rw [NonAssocAlgebra.Ideal.liftQ_mkQ, Classical.choose_spec (hsurj a)]
    map_mul' := map_mul f
    map_add' := map_add f
    map_smul' := map_smul f }

private theorem mem_annihilator_fin4_iff {K : Type u} [CommRing K]
    {μ : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K)} {x b : BilinAlg μ}
    (hb : b.val = Pi.single 3 (1 : K))
    (hann : annihilator K (BilinAlg μ) = Submodule.span K {b}) :
    x ∈ annihilator K (BilinAlg μ) ↔ x.val 0 = 0 ∧ x.val 1 = 0 ∧ x.val 2 = 0 := by
  rw [hann, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨?_, ?_, ?_⟩ <;> [have h := congrArg (fun z : BilinAlg μ ↦ z.val 0) hc;
      have h := congrArg (fun z : BilinAlg μ ↦ z.val 1) hc;
      have h := congrArg (fun z : BilinAlg μ ↦ z.val 2) hc] <;> simpa [hb] using h.symm
  · rintro ⟨h0, h1, h2⟩
    refine ⟨x.val 3, BilinAlg.ext (funext fun i ↦ ?_)⟩
    fin_cases i <;> simp [hb, h0, h1, h2]

end Helpers

/-! ### Exhaustive Orbit Realizations Without Central Component -/

section ExhaustiveOrbits

/-- Over an algebraically closed field `K` with `Invertible (2 : K)`, every 4-dimensional
central-component-free nilpotent commutative Jordan algebra is isomorphic to one of the 9
representative algebras `J45 K 1` through `J413 K 1`. -/
theorem exists_dim4_not_hasCentralComponent_algClosed {K : Type u} [Field K] [IsAlgClosed K]
    [Invertible (2 : K)] {J : Type v} [NonUnitalNonAssocCommRing J] [Module K J]
    [IsScalarTower K J J] [SMulCommClass K J J] [IsCommJordan J]
    (hdim : Module.finrank K J = 4) (hnil : NonAssocAlgebra.IsNilpotent K J)
    (hns : ¬ HasCentralComponent K J) :
    Nonempty (J ≃ₙₐ[K] J45 K 1) ∨ Nonempty (J ≃ₙₐ[K] J46 K) ∨ Nonempty (J ≃ₙₐ[K] J47 K) ∨
      Nonempty (J ≃ₙₐ[K] J48 K 1) ∨ Nonempty (J ≃ₙₐ[K] J49 K) ∨ Nonempty (J ≃ₙₐ[K] J410 K) ∨
      Nonempty (J ≃ₙₐ[K] J411 K) ∨ Nonempty (J ≃ₙₐ[K] J412 K) ∨ Nonempty (J ≃ₙₐ[K] J413 K 1) := by
  have : Module.Finite K J := Module.finite_of_finrank_pos (by rw [hdim]; norm_num)
  let Q := J ⧸ annihilatorIdeal K J
  have hnilQ : NonAssocAlgebra.IsNilpotent K Q :=
    NonAssocAlgebra.IsNilpotent.map_surjective (annihilatorIdeal K J).mkQ_surjective hnil
  have hsum : Module.finrank K Q + Module.finrank K (annihilator K J) = 4 := by
    have hs := Submodule.finrank_quotient_add_finrank (annihilatorIdeal K J).toSubmodule
    change Module.finrank K Q + Module.finrank K (annihilator K J) = Module.finrank K J at hs
    rw [hs, hdim]
  rcases finrank_annihilator_dim_four_mem hdim hnil hns with h1 | h2
  · have hQ3 : Module.finrank K Q = 3 := by omega
    rcases classification_dim_three_algClosed hQ3 hnilQ with ⟨⟨eQ⟩⟩ | ⟨⟨eQ⟩⟩ | ⟨⟨eQ⟩⟩ | ⟨⟨eQ⟩⟩
    · exact Or.inl (dim4_ext_J31_algClosed h1 eQ)
    · rcases dim4_ext_J32 h1 eQ with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · rcases dim4_ext_J33_algClosed h1 eQ with h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (dim4_ext_J34 h1 eQ)))))))
  · have hQ2 : Module.finrank K Q = 2 := by omega
    rcases equiv_J21_or_J22_of_finrank_eq_two hQ2 hnilQ with h21 | h22
    · obtain ⟨eQ⟩ := h21
      rcases dim4_ext_J21_algClosed hns h2 eQ with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
    · exact False.elim (not_quotient_annihilator_equiv_J22_of_finrank_two hns h2 h22)

/-- Over `ℝ`, every 4-dimensional central-component-free nilpotent commutative Jordan algebra is
isomorphic to one of the 12 representative algebras `J45 ℝ (±1)` through `J413 ℝ (±1)`. -/
theorem exists_dim4_not_hasCentralComponent_real {J : Type v} [NonUnitalNonAssocCommRing J]
    [Module ℝ J] [IsScalarTower ℝ J J] [SMulCommClass ℝ J J] [IsCommJordan J]
    (hdim : Module.finrank ℝ J = 4) (hnil : NonAssocAlgebra.IsNilpotent ℝ J)
    (hns : ¬ HasCentralComponent ℝ J) :
    Nonempty (J ≃ₙₐ[ℝ] J45 ℝ 1) ∨ Nonempty (J ≃ₙₐ[ℝ] J45 ℝ (-1)) ∨ Nonempty (J ≃ₙₐ[ℝ] J46 ℝ) ∨
      Nonempty (J ≃ₙₐ[ℝ] J47 ℝ) ∨ Nonempty (J ≃ₙₐ[ℝ] J48 ℝ 1) ∨
      Nonempty (J ≃ₙₐ[ℝ] J48 ℝ (-1)) ∨ Nonempty (J ≃ₙₐ[ℝ] J49 ℝ) ∨
      Nonempty (J ≃ₙₐ[ℝ] J410 ℝ) ∨ Nonempty (J ≃ₙₐ[ℝ] J411 ℝ) ∨ Nonempty (J ≃ₙₐ[ℝ] J412 ℝ) ∨
      Nonempty (J ≃ₙₐ[ℝ] J413 ℝ 1) ∨ Nonempty (J ≃ₙₐ[ℝ] J413 ℝ (-1)) := by
  have : Module.Finite ℝ J := Module.finite_of_finrank_pos (by rw [hdim]; norm_num)
  let Q := J ⧸ annihilatorIdeal ℝ J
  have hnilQ : NonAssocAlgebra.IsNilpotent ℝ Q :=
    NonAssocAlgebra.IsNilpotent.map_surjective (annihilatorIdeal ℝ J).mkQ_surjective hnil
  have hsum : Module.finrank ℝ Q + Module.finrank ℝ (annihilator ℝ J) = 4 := by
    have hs := Submodule.finrank_quotient_add_finrank (annihilatorIdeal ℝ J).toSubmodule
    change Module.finrank ℝ Q + Module.finrank ℝ (annihilator ℝ J) = Module.finrank ℝ J at hs
    rw [hs, hdim]
  rcases finrank_annihilator_dim_four_mem hdim hnil hns with h1 | h2
  · have hQ3 : Module.finrank ℝ Q = 3 := by omega
    rcases classification_dim_three_real hQ3 hnilQ with
        ⟨⟨eQ⟩⟩ | ⟨⟨eQ⟩⟩ | ⟨⟨eQ⟩⟩ | ⟨⟨eQ⟩⟩ | ⟨⟨eQ⟩⟩
    · rcases dim4_ext_J31_real h1 eQ with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases dim4_ext_J32 h1 eQ with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (dim4_ext_J33_one_real h1 eQ)))))
    · rcases dim4_ext_J33_neg_one_real h1 eQ with h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (dim4_ext_J34 h1 eQ)))))))))
  · have hQ2 : Module.finrank ℝ Q = 2 := by omega
    rcases equiv_J21_or_J22_of_finrank_eq_two hQ2 hnilQ with h21 | h22
    · obtain ⟨eQ⟩ := h21
      rcases dim4_ext_J21_real hns h2 eQ with h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl h)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inl h))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr h))))))))))
    · exact False.elim (not_quotient_annihilator_equiv_J22_of_finrank_two hns h2 h22)

end ExhaustiveOrbits

/-! ### Shared Isomorphism Invariants for Dimension-4 Separations -/

section SharedInvariants

/-- Algebra equivalence `e : A ≃ₙₐ[K] B` induces an equivalence on quotients by annihilators. -/
noncomputable def quotientAnnihilatorCongr {K : Type u} [Field K] {A B : Type*}
    [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [NonUnitalNonAssocCommRing B] [Module K B] [IsScalarTower K B B] [SMulCommClass K B B]
    (e : A ≃ₙₐ[K] B) :
    (A ⧸ annihilatorIdeal K A) ≃ₙₐ[K] (B ⧸ annihilatorIdeal K B) := by
  let I₁ := annihilatorIdeal K A; let I₂ := annihilatorIdeal K B
  let f : (A ⧸ I₁) →ₙₐ[K] (B ⧸ I₂) := I₁.liftQ (I₂.mkQ.comp (e : A →ₙₐ[K] B)) fun x hx ↦ by
    rw [NonAssocAlgebra.Ideal.mem_ker, NonUnitalAlgHom.comp_apply]
    change I₂.mkQ (e x) = 0
    rw [NonAssocAlgebra.Ideal.mkQ_eq_zero_iff, mem_annihilatorIdeal_iff,
      ← NonAssocAlgebra.annihilator_map e]
    exact ⟨x, (mem_annihilatorIdeal_iff K).mp hx, rfl⟩
  let g : (B ⧸ I₂) →ₙₐ[K] (A ⧸ I₁) := I₂.liftQ (I₁.mkQ.comp (e.symm : B →ₙₐ[K] A)) fun y hy ↦ by
    rw [NonAssocAlgebra.Ideal.mem_ker, NonUnitalAlgHom.comp_apply]
    change I₁.mkQ (e.symm y) = 0
    rw [NonAssocAlgebra.Ideal.mkQ_eq_zero_iff, mem_annihilatorIdeal_iff,
      ← NonAssocAlgebra.annihilator_map e.symm]
    exact ⟨y, (mem_annihilatorIdeal_iff K).mp hy, rfl⟩
  exact
    { toFun := f, invFun := g
      left_inv := fun q ↦ by
        obtain ⟨x, rfl⟩ := I₁.mkQ_surjective q
        dsimp only [f, g]
        rw [NonAssocAlgebra.Ideal.liftQ_mkQ, NonUnitalAlgHom.comp_apply,
          NonAssocAlgebra.Ideal.liftQ_mkQ, NonUnitalAlgHom.comp_apply]
        change I₁.mkQ (e.symm (e x)) = I₁.mkQ x
        rw [e.symm_apply_apply]
      right_inv := fun q ↦ by
        obtain ⟨y, rfl⟩ := I₂.mkQ_surjective q
        dsimp only [f, g]
        rw [NonAssocAlgebra.Ideal.liftQ_mkQ, NonUnitalAlgHom.comp_apply,
          NonAssocAlgebra.Ideal.liftQ_mkQ, NonUnitalAlgHom.comp_apply]
        change I₂.mkQ (e (e.symm y)) = I₂.mkQ y
        rw [e.apply_symm_apply]
      map_mul' := map_mul f, map_add' := map_add f, map_smul' := map_smul f }

/-- `HasCentralComponent K (A ⧸ Z(A))` is invariant under algebra isomorphism. -/
theorem hasCentralComponent_quotient_annihilator_congr {K : Type u} [Field K] {A B : Type*}
    [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [NonUnitalNonAssocCommRing B] [Module K B] [IsScalarTower K B B] [SMulCommClass K B B]
    (e : A ≃ₙₐ[K] B) :
    HasCentralComponent K (A ⧸ annihilatorIdeal K A) ↔
      HasCentralComponent K (B ⧸ annihilatorIdeal K B) :=
  hasCentralComponent_congr (quotientAnnihilatorCongr e)

/-- The property `∀ x, x * x = 0 → x ∈ annihilator K A` is invariant under isomorphism. -/
theorem forall_sq_eq_zero_imp_mem_annihilator_congr {K : Type u} [Field K] {A B : Type*}
    [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [NonUnitalNonAssocCommRing B] [Module K B] [IsScalarTower K B B] [SMulCommClass K B B]
    (e : A ≃ₙₐ[K] B) :
    (∀ x : A, x * x = 0 → x ∈ annihilator K A) ↔
      (∀ y : B, y * y = 0 → y ∈ annihilator K B) := by
  have himg : ∀ x : A, e x ∈ annihilator K B ↔ x ∈ annihilator K A := fun x ↦ by
    rw [← NonAssocAlgebra.annihilator_map e]
    exact ⟨fun ⟨a, ha, h⟩ ↦ e.injective h ▸ ha, fun hx ↦ ⟨x, hx, rfl⟩⟩
  constructor
  · intro h y hy
    have h0 : e.symm y * e.symm y = 0 := by rw [← map_mul, hy, map_zero]
    have hm := h (e.symm y) h0
    simpa using (himg (e.symm y)).mpr hm
  · intro h x hx
    exact (himg x).mp (h (e x) (by rw [← map_mul, hx, map_zero]))

/-- Invariance of `∀ q ∈ A ⧸ Z(A), q * q = 0 → q ∈ Z(A ⧸ Z(A))`. -/
theorem forall_quotient_sq_eq_zero_imp_mem_annihilator_congr {K : Type u} [Field K] {A B : Type*}
    [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [NonUnitalNonAssocCommRing B] [Module K B] [IsScalarTower K B B] [SMulCommClass K B B]
    (e : A ≃ₙₐ[K] B) :
    (∀ q : A ⧸ annihilatorIdeal K A, q * q = 0 →
        q ∈ annihilator K (A ⧸ annihilatorIdeal K A)) ↔
      (∀ q : B ⧸ annihilatorIdeal K B, q * q = 0 →
        q ∈ annihilator K (B ⧸ annihilatorIdeal K B)) :=
  forall_sq_eq_zero_imp_mem_annihilator_congr (quotientAnnihilatorCongr e)

/-- Centralizer of `squareSubmodule K J` in `J`: `{ x : J | ∀ y ∈ J², x * y = 0 }`. -/
def centralizerOfSq (K : Type u) [CommRing K] (J : Type*) [NonUnitalNonAssocCommRing J]
    [Module K J] [IsScalarTower K J J] : Submodule K J where
  carrier := {x : J | ∀ y ∈ squareSubmodule K J, x * y = 0}
  zero_mem' y _ := zero_mul y
  add_mem' hx hy z hz := by rw [add_mul, hx z hz, hy z hz, add_zero]
  smul_mem' r _ hx z hz := by rw [smul_mul_assoc, hx z hz, smul_zero]

@[simp] theorem mem_centralizerOfSq_iff {K : Type u} [CommRing K] {J : Type*}
    [NonUnitalNonAssocCommRing J] [Module K J] [IsScalarTower K J J]
    {x : J} : x ∈ centralizerOfSq K J ↔ ∀ y ∈ squareSubmodule K J, x * y = 0 :=
  Iff.rfl

/-- Image of `centralizerOfSq K A` under `e : A ≃ₙₐ[K] B` equals `centralizerOfSq K B`. -/
theorem centralizerOfSq_map {K : Type u} [CommRing K] {A B : Type*}
    [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A]
    [NonUnitalNonAssocCommRing B] [Module K B] [IsScalarTower K B B]
    (e : A ≃ₙₐ[K] B) :
    (centralizerOfSq K A).map (NonAssocAlgebra.toLinearEquiv e).toLinearMap =
      centralizerOfSq K B := by
  ext y
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩ z hz
    rw [← NonAssocAlgebra.squareSubmodule_map e] at hz
    rcases hz with ⟨w, hw, rfl⟩
    change e x * e w = 0
    rw [← map_mul, hx w hw, map_zero]
  · intro hy
    refine ⟨e.symm y, fun w hw ↦ e.injective ?_, by simp⟩
    have hmem : e w ∈ squareSubmodule K B := by
      rw [← NonAssocAlgebra.squareSubmodule_map e]; exact ⟨w, hw, rfl⟩
    simpa [map_mul] using hy (e w) hmem

/-- Isomorphism invariance of the three `centralizerOfSq` square predicates. -/
theorem centralizerOfSq_invariants_congr {K : Type u} [CommRing K] {A B : Type*}
    [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [NonUnitalNonAssocCommRing B] [Module K B] [IsScalarTower K B B] [SMulCommClass K B B]
    (e : A ≃ₙₐ[K] B) :
    ((∃ x ∈ centralizerOfSq K A, x * x ∉ annihilator K A) ↔
        (∃ y ∈ centralizerOfSq K B, y * y ∉ annihilator K B)) ∧
      ((∀ x ∈ centralizerOfSq K A, x * x = 0) ↔
        (∀ y ∈ centralizerOfSq K B, y * y = 0)) ∧
      (((∀ x ∈ centralizerOfSq K A, x * x ∈ annihilator K A) ∧
          ∃ x ∈ centralizerOfSq K A, x * x ≠ 0) ↔
        ((∀ y ∈ centralizerOfSq K B, y * y ∈ annihilator K B) ∧
          ∃ y ∈ centralizerOfSq K B, y * y ≠ 0)) := by
  have hmemC : ∀ x : A, e x ∈ centralizerOfSq K B ↔ x ∈ centralizerOfSq K A := fun x ↦ by
    rw [← centralizerOfSq_map e, Submodule.mem_map]
    exact ⟨fun ⟨a, ha, h⟩ ↦ (NonAssocAlgebra.toLinearEquiv e).injective h ▸ ha,
      fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hmemZ : ∀ x : A, e x ∈ annihilator K B ↔ x ∈ annihilator K A := fun x ↦ by
    rw [← NonAssocAlgebra.annihilator_map e]
    exact ⟨fun ⟨a, ha, h⟩ ↦ e.injective h ▸ ha, fun hx ↦ ⟨x, hx, rfl⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · rintro ⟨x, hxC, hxZ⟩
      refine ⟨e x, (hmemC x).mpr hxC, fun h ↦ hxZ ?_⟩
      rw [← map_mul] at h
      exact (hmemZ (x * x)).mp h
    · rintro ⟨y, hyC, hyZ⟩
      refine ⟨e.symm y, (hmemC (e.symm y)).mp (by simpa using hyC), fun h ↦ hyZ ?_⟩
      have h' := (hmemZ (e.symm y * e.symm y)).mpr h
      simpa [map_mul] using h'
  · constructor
    · intro h y hyC
      have hx := h (e.symm y) ((hmemC (e.symm y)).mp (by simpa using hyC))
      simpa [map_mul] using congrArg e hx
    · intro h x hxC
      exact e.injective (by rw [map_mul, map_zero]; exact h (e x) ((hmemC x).mpr hxC))
  · constructor
    · rintro ⟨h1, x, hxC, hx0⟩
      refine ⟨fun y hyC ↦ ?_, e x, (hmemC x).mpr hxC, fun h ↦ hx0 ?_⟩
      · have h' := (hmemZ (e.symm y * e.symm y)).mpr
          (h1 (e.symm y) ((hmemC (e.symm y)).mp (by simpa using hyC)))
        simpa [map_mul] using h'
      · rw [← map_mul] at h
        exact e.injective (h.trans (map_zero e).symm)
    · rintro ⟨h1, y, hyC, hy0⟩
      refine ⟨fun x hxC ↦ (hmemZ (x * x)).mp ?_, e.symm y,
        (hmemC (e.symm y)).mp (by simpa using hyC), fun h ↦ hy0 ?_⟩
      · rw [map_mul]; exact h1 (e x) ((hmemC x).mpr hxC)
      · have := congrArg e h; simpa [map_mul] using this

end SharedInvariants

/-! ### Quotient and `centralizerOfSq` Profiles of `J46`, `J48`, `J49`, `J410` -/

section ConcreteProfiles

/-- Quotient of `J46 K` by its annihilator is isomorphic to `J32 K`. -/
noncomputable def quotientAnnihilator_J46_equiv_J32 (K : Type u) [Field K] :
    (J46 K ⧸ annihilatorIdeal K (J46 K)) ≃ₙₐ[K] J32 K :=
  quotientEquivOfAnnihilator
    { toFun := fun x ↦ ⟨![x.val 0, x.val 1, x.val 2]⟩
      map_zero' := BilinAlg.ext (funext fun i ↦ by fin_cases i <;> rfl)
      map_add' := fun _ _ ↦ BilinAlg.ext (funext fun i ↦ by fin_cases i <;> rfl)
      map_smul' := fun _ _ ↦ BilinAlg.ext (funext fun i ↦ by fin_cases i <;> rfl)
      map_mul' := fun _ _ ↦ BilinAlg.ext (funext fun i ↦ by fin_cases i <;> simp) }
    (fun y ↦ ⟨⟨![y.val 0, y.val 1, y.val 2, 0]⟩, BilinAlg.ext (funext fun i ↦ by
      fin_cases i <;> rfl)⟩)
    (fun x ↦ by
      change (⟨![x.val 0, x.val 1, x.val 2]⟩ : J32 K) = 0 ↔ x ∈ annihilator K (J46 K)
      rw [mem_annihilator_fin4_iff (j46Basis_val 3) (annihilator_J46 K)]
      constructor
      · intro h
        exact ⟨congrArg (fun z : J32 K ↦ z.val 0) h,
          congrArg (fun z : J32 K ↦ z.val 1) h, congrArg (fun z : J32 K ↦ z.val 2) h⟩
      · rintro ⟨h0, h1, h2⟩
        exact BilinAlg.ext (funext fun i ↦ by fin_cases i <;> simp [h0, h1, h2]))

/-- For `α ≠ 0`, `J48 K α ⧸ Z(J48 K α) ≃ₙₐ[K] J33 K α`. -/
noncomputable def quotientAnnihilator_J48_equiv_J33 {K : Type u} [Field K] {α : K}
    (hα : α ≠ 0) :
    (J48 K α ⧸ annihilatorIdeal K (J48 K α)) ≃ₙₐ[K] J33 K α :=
  quotientEquivOfAnnihilator
    { toFun := fun x ↦ ⟨![x.val 0, x.val 1, x.val 2]⟩
      map_zero' := BilinAlg.ext (funext fun i ↦ by fin_cases i <;> rfl)
      map_add' := fun _ _ ↦ BilinAlg.ext (funext fun i ↦ by fin_cases i <;> rfl)
      map_smul' := fun _ _ ↦ BilinAlg.ext (funext fun i ↦ by fin_cases i <;> rfl)
      map_mul' := fun _ _ ↦ BilinAlg.ext (funext fun i ↦ by fin_cases i <;> simp) }
    (fun y ↦ ⟨⟨![y.val 0, y.val 1, y.val 2, 0]⟩, BilinAlg.ext (funext fun i ↦ by
      fin_cases i <;> rfl)⟩)
    (fun x ↦ by
      change (⟨![x.val 0, x.val 1, x.val 2]⟩ : J33 K α) = 0 ↔ x ∈ annihilator K (J48 K α)
      rw [mem_annihilator_fin4_iff (j48Basis_val α 3) (annihilator_J48 K hα)]
      constructor
      · intro h
        exact ⟨congrArg (fun z : J33 K α ↦ z.val 0) h,
          congrArg (fun z : J33 K α ↦ z.val 1) h, congrArg (fun z : J33 K α ↦ z.val 2) h⟩
      · rintro ⟨h0, h1, h2⟩
        exact BilinAlg.ext (funext fun i ↦ by fin_cases i <;> simp [h0, h1, h2]))

/-- `J49 K ⧸ Z(J49 K) ≃ₙₐ[K] J33 K (-1)`. -/
noncomputable def quotientAnnihilator_J49_equiv_J33 (K : Type u) [Field K] :
    (J49 K ⧸ annihilatorIdeal K (J49 K)) ≃ₙₐ[K] J33 K (-1) :=
  quotientEquivOfAnnihilator
    { toFun := fun x ↦ ⟨![x.val 0, x.val 1, x.val 2]⟩
      map_zero' := BilinAlg.ext (funext fun i ↦ by fin_cases i <;> rfl)
      map_add' := fun _ _ ↦ BilinAlg.ext (funext fun i ↦ by fin_cases i <;> rfl)
      map_smul' := fun _ _ ↦ BilinAlg.ext (funext fun i ↦ by fin_cases i <;> rfl)
      map_mul' := fun _ _ ↦ BilinAlg.ext (funext fun i ↦ by fin_cases i <;> simp [sub_eq_add_neg]) }
    (fun y ↦ ⟨⟨![y.val 0, y.val 1, y.val 2, 0]⟩, BilinAlg.ext (funext fun i ↦ by
      fin_cases i <;> rfl)⟩)
    (fun x ↦ by
      change (⟨![x.val 0, x.val 1, x.val 2]⟩ : J33 K (-1)) = 0 ↔ x ∈ annihilator K (J49 K)
      rw [mem_annihilator_fin4_iff (j49Basis_val 3) (annihilator_J49 K)]
      constructor
      · intro h
        exact ⟨congrArg (fun z : J33 K (-1) ↦ z.val 0) h,
          congrArg (fun z : J33 K (-1) ↦ z.val 1) h, congrArg (fun z : J33 K (-1) ↦ z.val 2) h⟩
      · rintro ⟨h0, h1, h2⟩
        exact BilinAlg.ext (funext fun i ↦ by fin_cases i <;> simp [h0, h1, h2]))

/-- `J410 K ⧸ Z(J410 K) ≃ₙₐ[K] J33 K (-1)`. -/
noncomputable def quotientAnnihilator_J410_equiv_J33 (K : Type u) [Field K] :
    (J410 K ⧸ annihilatorIdeal K (J410 K)) ≃ₙₐ[K] J33 K (-1) :=
  quotientEquivOfAnnihilator
    { toFun := fun x ↦ ⟨![x.val 0, x.val 1, x.val 2]⟩
      map_zero' := BilinAlg.ext (funext fun i ↦ by fin_cases i <;> rfl)
      map_add' := fun _ _ ↦ BilinAlg.ext (funext fun i ↦ by fin_cases i <;> rfl)
      map_smul' := fun _ _ ↦ BilinAlg.ext (funext fun i ↦ by fin_cases i <;> rfl)
      map_mul' := fun _ _ ↦ BilinAlg.ext (funext fun i ↦ by fin_cases i <;> simp [sub_eq_add_neg]) }
    (fun y ↦ ⟨⟨![y.val 0, y.val 1, y.val 2, 0]⟩, BilinAlg.ext (funext fun i ↦ by
      fin_cases i <;> rfl)⟩)
    (fun x ↦ by
      change (⟨![x.val 0, x.val 1, x.val 2]⟩ : J33 K (-1)) = 0 ↔ x ∈ annihilator K (J410 K)
      rw [mem_annihilator_fin4_iff (j410Basis_val 3) (annihilator_J410 K)]
      constructor
      · intro h
        exact ⟨congrArg (fun z : J33 K (-1) ↦ z.val 0) h,
          congrArg (fun z : J33 K (-1) ↦ z.val 1) h, congrArg (fun z : J33 K (-1) ↦ z.val 2) h⟩
      · rintro ⟨h0, h1, h2⟩
        exact BilinAlg.ext (funext fun i ↦ by fin_cases i <;> simp [h0, h1, h2]))

/-- In `J48 K α` (`α ≠ 0`), `j48Basis K α 1 ∈ centralizerOfSq` has square outside the center. -/
theorem exists_centralizerOfSq_sq_notMem_annihilator_J48 {K : Type u} [Field K] {α : K}
    (hα : α ≠ 0) :
    ∃ x ∈ centralizerOfSq K (J48 K α), x * x ∉ annihilator K (J48 K α) := by
  refine ⟨j48Basis K α 1, fun y hy ↦ ?_, fun hmem ↦ hα ?_⟩
  · rw [squareSubmodule_J48, Submodule.mem_span_pair] at hy
    rcases hy with ⟨c, d, rfl⟩
    exact BilinAlg.ext (funext fun i ↦ by fin_cases i <;> simp)
  · rw [mem_annihilator_fin4_iff (j48Basis_val α 3) (annihilator_J48 K hα)] at hmem
    simpa using hmem.2.2

/-- In `J49 K`, every element of `centralizerOfSq K (J49 K)` has square zero. -/
theorem forall_centralizerOfSq_sq_eq_zero_J49 (K : Type u) [Field K] :
    ∀ x ∈ centralizerOfSq K (J49 K), x * x = 0 := by
  intro x hx
  have hmul := hx (j49Basis K 2)
    (squareSubmodule_J49 K ▸ Submodule.mem_span_pair.mpr ⟨1, 0, by simp⟩)
  have hsum : x.val 0 + x.val 1 = 0 := by
    have h3 := congrArg (fun z : J49 K ↦ z.val 3) hmul
    simpa using h3
  have hx0 : x.val 0 = -x.val 1 := eq_neg_of_add_eq_zero_left hsum
  exact BilinAlg.ext (funext fun i ↦ by
    fin_cases i
    · simp
    · simp
    · simp [hx0]
    · simp only [BilinAlg.mul_val, Fin.reduceFinMk, j49Mul_apply_3, BilinAlg.zero_val,
        Pi.zero_apply]
      rw [show x.val 0 * x.val 2 + x.val 2 * x.val 0 + x.val 1 * x.val 2 + x.val 2 * x.val 1 =
        2 * (x.val 0 + x.val 1) * x.val 2 by ring, hsum, mul_zero, zero_mul])

/-- In `J410 K` (`Invertible (2 : K)`), every element of `centralizerOfSq` squares into `Z`, and
`⟨![1, -1, 0, 0]⟩^2 ≠ 0`. -/
theorem centralizerOfSq_J410_profile (K : Type u) [Field K] [Invertible (2 : K)] :
    (∀ x ∈ centralizerOfSq K (J410 K), x * x ∈ annihilator K (J410 K)) ∧
      ∃ x ∈ centralizerOfSq K (J410 K), x * x ≠ 0 := by
  refine ⟨fun x hx ↦ ?_, ⟨![1, -1, 0, 0]⟩, fun y hy ↦ ?_, fun h0 ↦ ?_⟩
  · have hmul := hx (j410Basis K 2)
      (squareSubmodule_J410 K ▸ Submodule.mem_span_pair.mpr ⟨1, 0, by simp⟩)
    have hsum : x.val 0 + x.val 1 = 0 := by
      have h3 := congrArg (fun z : J410 K ↦ z.val 3) hmul
      simpa using h3
    rw [mem_annihilator_fin4_iff (j410Basis_val 3) (annihilator_J410 K)]
    refine ⟨by simp, by simp, ?_⟩
    simp only [BilinAlg.mul_val, j410Mul_apply_2]
    have : x.val 0 = -x.val 1 := eq_neg_of_add_eq_zero_left hsum
    rw [this]; ring
  · rw [squareSubmodule_J410, Submodule.mem_span_pair] at hy
    rcases hy with ⟨c, d, rfl⟩
    exact BilinAlg.ext (funext fun i ↦ by fin_cases i <;> simp)
  · have h3 := congrArg (fun z : J410 K ↦ z.val 3) h0
    simp only [BilinAlg.mul_val, j410Mul_apply_3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, BilinAlg.zero_val, Pi.zero_apply] at h3
    have hneg2 : -(2 : K) = 0 := by linear_combination h3
    exact Invertible.ne_zero (2 : K) (neg_eq_zero.mp hneg2)

end ConcreteProfiles

/-! ### Section 7.4 Source Discrepancy Counterexamples -/

section ErrataCounterexamples

/-- Counterexample cocycle `θ = Σ_{a,b} + Σ_{a,c}` on `J32 K` (`α₁ = 1, α₂ = 1, α₃ = 0, α₄ = 0`).
-/
def j32ErratumCocycle (K : Type u) [Field K] : cocycleSubmodule K (J32 K) (Fin 1 → K) :=
  ⟨LinearMap.mk₂ K
    (fun x y _ ↦ (x.val 0 * y.val 1 + x.val 1 * y.val 0) +
      (x.val 0 * y.val 2 + x.val 2 * y.val 0))
    (fun _ _ _ ↦ funext fun _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ funext fun _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ funext fun _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ funext fun _ ↦ by dsimp; ring),
   ⟨fun _ _ ↦ funext fun _ ↦ by dsimp; ring, fun _ _ ↦ funext fun _ ↦ by simp⟩⟩

/-- Erratum counterexample (Section 7.4, Orbit 2, Case 2 `α₃ = 0`): for 1-dimensional central
extensions of `J32 K`, the cocycle `j32ErratumCocycle K` has `α₁ = 1 ≠ 0` and
`(α₂, α₄) = (1, 0) ≠ (0, 0)`, yet `b - c ≠ 0` lies in `Z(J32 K) ⊓ θ^⊥` and `CentralExt θ` has a
nonzero central component (`α₄ ≠ 0` is required). -/
theorem erratum_j32_case2_counterexample (K : Type u) [Field K] :
    let θ := j32ErratumCocycle K
    let f := (θ : J32 K →ₗ[K] J32 K →ₗ[K] (Fin 1 → K))
    let b := j32Basis K
    let z : J32 K := b 1 - b 2
    f (b 1) (b 2) 0 = 0 ∧ f (b 0) (b 1) 0 ≠ 0 ∧ f (b 0) (b 2) 0 ≠ 0 ∧ f (b 2) (b 2) 0 = 0 ∧
      z ≠ 0 ∧ z ∈ annihilator K (J32 K) ⊓ cocycleRadical f ∧
      HasCentralComponent K (CentralExt θ) := by
  intro θ f b z
  have h12 : f (b 1) (b 2) 0 = 0 := by simp [f, θ, j32ErratumCocycle, b]
  have h01 : f (b 0) (b 1) 0 ≠ 0 := by simp [f, θ, j32ErratumCocycle, b]
  have h02 : f (b 0) (b 2) 0 ≠ 0 := by simp [f, θ, j32ErratumCocycle, b]
  have h22 : f (b 2) (b 2) 0 = 0 := by simp [f, θ, j32ErratumCocycle, b]
  have hz_ne : z ≠ 0 := fun h0 ↦
    (one_ne_zero : (1 : K) ≠ 0) (by simpa [z, b] using congrArg (fun u : J32 K ↦ u.val 1) h0)
  have hz_ann : z ∈ annihilator K (J32 K) := by
    rw [annihilator_J32, Submodule.mem_span_pair]
    exact ⟨1, -1, by simp [z, b, sub_eq_add_neg]⟩
  have hz_rad : z ∈ cocycleRadical f := mem_cocycleRadical_iff.mpr fun y ↦ funext
    (Fin.forall_fin_one.mpr <| by
      change f z y 0 = 0
      simp only [f, θ, j32ErratumCocycle, LinearMap.mk₂_apply, z, b, BilinAlg.sub_val,
        Pi.sub_apply, j32Basis_val, Pi.single_apply, Fin.isValue]
      norm_num)
  refine ⟨h12, h01, h02, h22, hz_ne, Submodule.mem_inf.mpr ⟨hz_ann, hz_rad⟩, ?_⟩
  rw [hasCentralComponent_iff_not_annihilator_le_squareSubmodule]
  intro hle
  let zExt : CentralExt θ := ⟨z, 0⟩
  have hzExt_ann : zExt ∈ annihilator K (CentralExt θ) :=
    NonAssocAlgebra.mem_annihilator_iff.mpr fun q ↦ by
      have hz_mul : z * q.base = 0 := (NonAssocAlgebra.mem_annihilator_iff.mp hz_ann q.base).1
      have hfz : f z q.base = 0 := mem_cocycleRadical_iff.mp hz_rad q.base
      have hzq : zExt * q = 0 := CentralExt.ext hz_mul hfz
      exact ⟨hzq, (mul_comm q zExt).trans hzq⟩
  let kProj : CentralExt θ →ₗ[K] K :=
    { toFun := fun p ↦ p.base.val 2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hsq : squareSubmodule K (CentralExt θ) ≤ LinearMap.ker kProj :=
    NonAssocAlgebra.squareSubmodule_def K (CentralExt θ) ▸
      NonAssocAlgebra.mulSubmodule_le_iff.mpr fun p _ q _ ↦ by
        simp [kProj, CentralExt.mul_base]
  have hker := LinearMap.mem_ker.mp (hsq (hle hzExt_ann))
  simp [kProj, zExt, z, b] at hker

/-- Cocycle `Σ_{a,c}` on `J33 K α` (`α₁ = α₂ = α₃ = α₅ = 0, α₄ = 1`). -/
def j33ErratumCocycle (K : Type u) [Field K] (α : K) :
    cocycleSubmodule K (J33 K α) (Fin 1 → K) :=
  ⟨LinearMap.mk₂ K (fun x y _ ↦ x.val 0 * y.val 2 + x.val 2 * y.val 0)
    (fun _ _ _ ↦ funext fun _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ funext fun _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ funext fun _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ funext fun _ ↦ by dsimp; ring),
   ⟨fun _ _ ↦ funext fun _ ↦ by dsimp; ring, fun _ _ ↦ funext fun _ ↦ by simp⟩⟩

/-- Erratum counterexample (Section 7.4, Orbit 3 `Aut(J33^α)`): for every field `K` and `α ≠ 1`
(such as `K = ℝ, α = -1`), the identity automorphism `Φ = 1 ∈ Aut(J33 K α)` has matrix `M = 1`,
satisfies `a₁₂² + α a₂₂² = α a₃₃`, and falsifies `a₁₂² + α a₂₂² = a₃₃`. -/
theorem erratum_aut_J33_diag_counterexample {K : Type u} [Field K] {α : K} (hα1 : α ≠ 1) :
    let Φ : J33 K α ≃ₙₐ[K] J33 K α := NonUnitalAlgEquiv.refl K (J33 K α)
    let M : Matrix (Fin 3) (Fin 3) K := 1
    (∀ i j : Fin 3, (Φ (j33Basis K α j)).val i = M i j) ∧
      M 0 1 ^ 2 + α * M 1 1 ^ 2 = α * M 2 2 ∧ M 0 1 ^ 2 + α * M 1 1 ^ 2 ≠ M 2 2 := by
  intro Φ M
  refine ⟨fun i j ↦ ?_, by simp [M], by simpa [M] using hα1⟩
  fin_cases i <;> fin_cases j <;> simp [Φ, M]

/-- Erratum counterexample (Section 7.4, Orbit 3 cocycle action): for `θ = j33ErratumCocycle K α`
(`Σ_{a,c}`, `α₃ = 0, α₄ = 1, α₅ = 0`) and `Φ = NonUnitalAlgEquiv.refl K (J33 K α)` (`M = 1, δ = 1`),
the true action leaves `(α₄', α₅') = (1, 0)` invariant, whereas the source formula yields `(0, 1)`.
-/
theorem erratum_aut_J33_cocycleAction_counterexample (K : Type u) [Field K] (α : K) :
    let Φ : J33 K α ≃ₙₐ[K] J33 K α := NonUnitalAlgEquiv.refl K (J33 K α)
    let M : Matrix (Fin 3) (Fin 3) K := 1
    let δ : K := M 0 0 * M 1 1 - M 1 0 * M 0 1
    let θ := j33ErratumCocycle K α
    let b := j33Basis K α
    let α₃ := θ.1 (b 0) (b 1) 0
    let α₄ := θ.1 (b 0) (b 2) 0
    let η := actCocycle (V := Fin 1 → K) Φ θ
    η.1 (b 0) (b 2) 0 = 1 ∧ η.1 (b 1) (b 2) 0 = 0 ∧
      δ * (M 1 1 * α * α₃ - M 0 1 * α₄) ≠ η.1 (b 0) (b 2) 0 ∧
      M 2 2 * (M 0 1 * α₃ + M 1 1 * α₄) ≠ η.1 (b 1) (b 2) 0 := by
  intro Φ M δ θ b α₃ α₄ η
  have h02 : η.1 (b 0) (b 2) 0 = 1 := by simp [η, Φ, θ, j33ErratumCocycle, b]
  have h12 : η.1 (b 1) (b 2) 0 = 0 := by simp [η, Φ, θ, j33ErratumCocycle, b]
  have hα₃ : α₃ = 0 := by simp [α₃, θ, j33ErratumCocycle, b]
  have hα₄ : α₄ = 1 := by simp [α₄, θ, j33ErratumCocycle, b]
  refine ⟨h02, h12, ?_, ?_⟩
  · simp [h02, hα₃, hα₄, δ, M]
  · simp [h12, hα₃, hα₄, M]

end ErrataCounterexamples

end Papers.arxiv_1301_6349
