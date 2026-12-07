module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Hegazi, H. Abdelwahab, "Construction
   of Nilpotent Jordan Algebras Over any Arbitrary Fields", arXiv:1301.6349v4,
   https://arxiv.org/abs/1301.6349. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.Jordan.SkjelbredSund
public import Papers.arxiv_1301_6349.ModelsLowDim

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Jordan Extensions, Second Cohomology, and the Skjelbred--Sund Method

Sections 1--5 of `arXiv:1301.6349v4` on canonical `CommJordan` and `NonAssocAlgebra` carriers:
nilpotency and centers (Sec. 1: `jordanIdentity_iff_isCommJordan`, `rightPower_succ_eq_mul`,
`isRightNilpotent_iff_isNilpotent_finDim`, `mem_center_iff`, `center_ne_bot_of_isNilpotent`),
extensions (Sec. 2), 2-cocycles and `H^2` (Sec. 3), Skjelbred--Sund method and Erratum #1 on
`J31 K` (Sec. 4: `centralExt_equiv_iff_aut_orbit`, `centralExt_hasCentralComponent_iff`,
`isStepDescendant_centralExt_iff_paper`, `paperAllowablePerCoord`, `erratumCounterAllowable`,
`erratumCounter_not_paperAllowablePerCoord`, `erratumCounter_not_equiv_of_paperAllowablePerCoord`),
and classification/linearization remarks (Sec. 5).

Errata: the Section 4 definition of `U_r(J)` (`paperAllowablePerCoord`) is strictly narrower than
`allowableSubspaces` and misses `erratumCounterAllowable` on `J31 K`; the Section 4 step-`r`
descendant theorem writes "Lie algebra" instead of Jordan algebra.
-/

public section

namespace Papers.arxiv_1301_6349

open CommJordan
open LinearMap (BilinAlg)
open NonAssocAlgebra (annihilator lowerPower rightPower squareSubmodule)

universe u v

/-! ### Section 1: Jordan Algebras, Nilpotency, and Centers -/

section Section1

/-- Commutative `J` is commutative Jordan iff `(x * x) * (x * y) = x * ((x * x) * y)`. -/
theorem jordanIdentity_iff_isCommJordan {J : Type*} [NonUnitalNonAssocCommRing J] :
    IsCommJordan J ↔ ∀ x y : J, (x * x) * (x * y) = x * ((x * x) * y) :=
  ⟨fun _ x y ↦ by rw [mul_comm (x * x) (x * y), IsCommJordan.lmul_comm_rmul_rmul, mul_comm y],
   fun h ↦ ⟨fun x y ↦ by rw [mul_comm (x * y) (x * x), h x y, mul_comm (x * x) y]⟩⟩

/-- Inductive recurrence `c^{m+1}(J) = c^m(J) ∘ J` for `1 ≤ m`. -/
theorem rightPower_succ_eq_mul (K J : Type*) [Field K] [NonUnitalNonAssocCommRing J] [Module K J]
    {m : ℕ} (hm : 1 ≤ m) :
    rightPower K J (m + 1) = NonAssocAlgebra.mulSubmodule K (rightPower K J m) ⊤ :=
  NonAssocAlgebra.rightPower_succ K J hm

/-- Over a field `K`, finite-dimensional commutative algebras are right-nilpotent iff nilpotent. -/
theorem isRightNilpotent_iff_isNilpotent_finDim (K : Type*) (J : Type u) [Field K]
    [NonUnitalNonAssocCommRing J] [Module K J] [IsScalarTower K J J] [SMulCommClass K J J]
    [FiniteDimensional K J] :
    NonAssocAlgebra.IsRightNilpotent K J ↔ NonAssocAlgebra.IsNilpotent K J :=
  NonAssocAlgebra.isRightNilpotent_iff_isNilpotent_of_finiteDimensional K J

/-- Every nontrivial nilpotent commutative algebra over `K` admits a nilpotency index `n > 1`. -/
theorem exists_isNilpotentOfIndex_of_isNilpotent (K J : Type*) [Field K]
    [NonUnitalNonAssocCommRing J] [Module K J] [Nontrivial J]
    (h : NonAssocAlgebra.IsNilpotent K J) :
    ∃ n : ℕ, NonAssocAlgebra.IsNilpotentOfIndex K J n := by
  classical
  let n := Nat.find h; have hn : 1 ≤ n ∧ lowerPower K J n = ⊥ := Nat.find_spec h
  have hn1 : 1 < n := by
    by_contra hle; obtain ⟨x, hx⟩ := exists_ne (0 : J)
    have hbot : (⊤ : Submodule K J) = ⊥ := by
      simpa [show n = 1 by omega, NonAssocAlgebra.lowerPower_one] using hn.2
    exact hx ((Submodule.mem_bot K).mp (hbot ▸ Submodule.mem_top))
  exact ⟨n, hn1, hn.2, fun hbot ↦ Nat.find_min h (Nat.sub_lt hn.1 one_pos) ⟨by omega, hbot⟩⟩

/-- Center membership `x ∈ Z(J)` is characterized by `∀ y : J, x * y = 0`. -/
theorem mem_center_iff {K J : Type*} [Field K] [NonUnitalNonAssocCommRing J] [Module K J]
    [IsScalarTower K J J] [SMulCommClass K J J] {x : J} :
    x ∈ annihilator K J ↔ ∀ y : J, x * y = 0 :=
  NonAssocAlgebra.mem_annihilator_iff.trans
    ⟨fun h y ↦ (h y).1, fun h y ↦ ⟨h y, (mul_comm y x).trans (h y)⟩⟩

/-- Every nontrivial nilpotent commutative algebra over `K` has nonzero center `Z(J) ≠ ⊥`. -/
theorem center_ne_bot_of_isNilpotent (K J : Type*) [Field K] [NonUnitalNonAssocCommRing J]
    [Module K J] [IsScalarTower K J J] [SMulCommClass K J J] [Nontrivial J]
    (h : NonAssocAlgebra.IsNilpotent K J) : annihilator K J ≠ ⊥ :=
  NonAssocAlgebra.annihilator_ne_bot_of_isNilpotent h

end Section1

/-! ### Section 2: Extensions of Jordan Algebras -/

section Section2

variable {K L J M : Type*} [Field K] [NonUnitalNonAssocCommRing L] [Module K L]
  [NonUnitalNonAssocCommRing J] [Module K J] [NonUnitalNonAssocCommRing M] [Module K M]

/-- The direct product `ProdAlg L M` yields canonical extensions in both projections. -/
theorem prodAlg_isExtension :
    IsExtension (ProdAlg.inl K L M) (ProdAlg.sndHom K L M) ∧
      IsExtension (ProdAlg.inr K L M) (ProdAlg.fstHom K L M) :=
  ⟨isExtension_prodAlg_inl_sndHom, isExtension_prodAlg_inr_fstHom⟩

/-- First isomorphism theorem for an extension `L →ε J →proj M`: `J ⧸ ker proj ≃ₙₐ[K] M`. -/
noncomputable def quotientExtensionEquiv {ε : L →ₙₐ[K] J} {proj : J →ₙₐ[K] M}
    (h : IsExtension ε proj) : (J ⧸ NonAssocAlgebra.Ideal.ker proj) ≃ₙₐ[K] M :=
  quotientKerEquivOfSurjective proj h.2.1

/-- `IsExtension ε proj` holds iff `0 → L →ε J →proj M → 0` is exact. -/
theorem isExtension_iff_exact_seq {ε : L →ₙₐ[K] J} {proj : J →ₙₐ[K] M} :
    IsExtension ε proj ↔ Function.Injective ε ∧ Function.Surjective proj ∧
      Set.range ε = (NonAssocAlgebra.Ideal.ker proj : Set J) :=
  isExtension_iff_exact

/-- Equivalence of extensions `IsEquivExtension` is reflexive, symmetric, and transitive. -/
theorem isEquivExtension_equivalence {J₁ J₂ J₃ : Type*} [NonUnitalNonAssocCommRing J₁] [Module K J₁]
    [NonUnitalNonAssocCommRing J₂] [Module K J₂] [NonUnitalNonAssocCommRing J₃] [Module K J₃] :
    (∀ (ε : L →ₙₐ[K] J₁) (p : J₁ →ₙₐ[K] M), IsEquivExtension ε p ε p) ∧
      (∀ (ε₁ : L →ₙₐ[K] J₁) (p₁ : J₁ →ₙₐ[K] M) (ε₂ : L →ₙₐ[K] J₂) (p₂ : J₂ →ₙₐ[K] M),
        IsEquivExtension ε₁ p₁ ε₂ p₂ → IsEquivExtension ε₂ p₂ ε₁ p₁) ∧
      (∀ (ε₁ : L →ₙₐ[K] J₁) (p₁ : J₁ →ₙₐ[K] M) (ε₂ : L →ₙₐ[K] J₂) (p₂ : J₂ →ₙₐ[K] M)
        (ε₃ : L →ₙₐ[K] J₃) (p₃ : J₃ →ₙₐ[K] M), IsEquivExtension ε₁ p₁ ε₂ p₂ →
        IsEquivExtension ε₂ p₂ ε₃ p₃ → IsEquivExtension ε₁ p₁ ε₃ p₃) :=
  ⟨isEquivExtension_refl, fun _ _ _ _ ↦ isEquivExtension_symm,
    fun _ _ _ _ _ _ ↦ isEquivExtension_trans⟩

/-- Every trivial extension splits, and an extension is trivial iff equivalent to `ProdAlg`. -/
theorem isTrivialExtension_iff_prodAlg {ε : L →ₙₐ[K] J} {proj : J →ₙₐ[K] M} :
    (IsTrivialExtension ε proj → IsSplitExtension ε proj) ∧
      (IsTrivialExtension ε proj ↔
        IsEquivExtension ε proj (ProdAlg.inl K L M) (ProdAlg.sndHom K L M)) :=
  ⟨IsTrivialExtension.isSplitExtension, isTrivialExtension_iff_isEquivExtension_prodAlg⟩

/-- In any central extension `L →ε J →proj M`, `L` has trivial multiplication. -/
theorem isCentralExtension_kernel_mul_eq_zero [IsScalarTower K J J] [SMulCommClass K J J]
    {ε : L →ₙₐ[K] J} {proj : J →ₙₐ[K] M} (h : IsCentralExtension ε proj) (x y : L) : x * y = 0 :=
  h.mul_eq_zero x y

end Section2

/-! ### Section 3: 2-Cocycles, Coboundaries, and `H^2` -/

section Section3

variable {K J V : Type*} [Field K] [NonUnitalNonAssocCommRing J] [Module K J]
  [IsScalarTower K J J] [SMulCommClass K J J] [IsCommJordan J] [AddCommGroup V] [Module K V]

/-- `BilinExt θ` is commutative Jordan iff `θ ∈ cocycleSubmodule`, giving `CentralExt θ`. -/
theorem bilinExt_and_centralExt_characterization (θ : J →ₗ[K] J →ₗ[K] V) :
    (((∀ u v : BilinExt θ, u * v = v * u) ∧
        (∀ u v : BilinExt θ, u * v * (u * u) = u * (v * (u * u)))) ↔
      θ ∈ cocycleSubmodule K J V) ∧
      (∀ hθ : θ ∈ cocycleSubmodule K J V,
        IsCentralExtension (CentralExt.inl (⟨θ, hθ⟩ : cocycleSubmodule K J V))
          (CentralExt.proj (⟨θ, hθ⟩ : cocycleSubmodule K J V))) :=
  ⟨isJordanCocycle_iff_bilinExt θ, fun _ ↦ CentralExt.isCentralExtension_centralExt⟩

/-- Any central extension with a linear section `s` is isomorphic to `CentralExt θ`. -/
theorem exists_cocycle_equiv_of_section {L P M : Type*} [NonUnitalNonAssocCommRing L] [Module K L]
    [NonUnitalNonAssocCommRing P] [Module K P] [IsScalarTower K P P] [SMulCommClass K P P]
    [IsCommJordan P] [NonUnitalNonAssocCommRing M] [Module K M] [IsScalarTower K M M]
    [SMulCommClass K M M] [IsCommJordan M] {ε : L →ₙₐ[K] P} {proj : P →ₙₐ[K] M}
    (hext : IsCentralExtension ε proj) (s : M →ₗ[K] P) (hs : ∀ m : M, proj (s m) = m) :
    ∃ θ : cocycleSubmodule K M L, Nonempty (P ≃ₙₐ[K] CentralExt θ) :=
  ⟨sectionCocycle hext s hs, ⟨centralExtEquivOfSection hext s hs⟩⟩

/-- Every coboundary `δ f` is a 2-cocycle, and cohomologous cocycles yield equivalent extensions. -/
theorem coboundary_and_cohomologous_equiv (f : J →ₗ[K] V) {θ₁ θ₂ : cocycleSubmodule K J V}
    (h : H2.mk K J V θ₁ = H2.mk K J V θ₂) :
    IsJordanCocycle (coboundaryBilin f) ∧ IsEquivExtension (CentralExt.inl θ₂)
      (CentralExt.proj θ₂) (CentralExt.inl θ₁) (CentralExt.proj θ₁) ∧
      Nonempty (CentralExt θ₁ ≃ₙₐ[K] CentralExt θ₂) :=
  ⟨isJordanCocycle_coboundaryBilin f, isEquivExtension_of_h2_eq h,
    ⟨(isEquivExtension_of_h2_eq h).choose.symm⟩⟩

/-- The zero cocycle gives `ProdAlg J (Abelian V)`, and coboundary extensions are trivial. -/
theorem trivial_and_coboundary_extension {θ : cocycleSubmodule K J V}
    (hθ : θ ∈ coboundarySubmodule K J V) :
    Nonempty (CentralExt (0 : cocycleSubmodule K J V) ≃ₙₐ[K] ProdAlg J (Abelian V)) ∧
      IsTrivialExtension (CentralExt.inl θ) (CentralExt.proj θ) := by
  obtain ⟨f, hf⟩ := mem_coboundarySubmodule_iff.mp hθ
  have hcob : θ = coboundaryHom K J V f := Subtype.ext hf
  subst hcob; exact ⟨⟨centralExtZeroEquivProdAlg⟩, isTrivialExtension_centralExt_coboundary f⟩

/-- `piCocycle η` is a 2-coboundary iff each component `η i` is. -/
theorem piCocycle_mem_coboundarySubmodule_iff {m : ℕ} (η : Fin m → cocycleSubmodule K J K) :
    piCocycle η ∈ coboundarySubmodule K J (Fin m → K) ↔
      ∀ i : Fin m, η i ∈ coboundarySubmodule K J K := by
  have hpi : ∀ x y i, (piCocycle η : J →ₗ[K] J →ₗ[K] (Fin m → K)) x y i =
      (η i : J →ₗ[K] J →ₗ[K] K) x y := fun x y i ↦ by
    rw [← coordCocycle_apply, coordCocycle_piCocycle]
  simp only [mem_coboundarySubmodule_iff]
  refine ⟨fun ⟨f, hf⟩ i ↦ ⟨(LinearMap.proj i).comp f, LinearMap.ext₂ fun x y ↦ ?_⟩, fun h ↦ ?_⟩
  · simpa [coboundaryBilin_apply, hpi] using
      congrFun (LinearMap.congr_fun (LinearMap.congr_fun hf x) y) i
  · choose f hf using h; refine ⟨LinearMap.pi f, LinearMap.ext₂ fun x y ↦ funext fun i ↦ ?_⟩
    simpa [coboundaryBilin_apply, hpi] using LinearMap.congr_fun (LinearMap.congr_fun (hf i) x) y

/-- Over a field `K`, for finite-dimensional `J`, `dim δ C^1(J, K) = dim J^2`. -/
theorem finrank_coboundarySubmodule_eq_square [FiniteDimensional K J] :
    Module.finrank K (coboundarySubmodule K J K) = Module.finrank K (squareSubmodule K J) :=
  finrank_coboundarySubmodule K J

end Section3

/-! ### Section 4: Skjelbred--Sund Method and Erratum #1 -/

section Section4

section

variable {K : Type u} {J : Type v} [Field K] [NonUnitalNonAssocCommRing J] [Module K J]
  [IsScalarTower K J J] [SMulCommClass K J J] [IsCommJordan J]

/-- Finite-dimensional `J` with `Z(J) ≠ ⊥` is a central extension of `J ⧸ Z(J)`. -/
theorem quotient_center_centralExt [FiniteDimensional K J] (hZ : annihilator K J ≠ ⊥) :
    (∃ θ : cocycleSubmodule K (J ⧸ annihilatorIdeal K J) (annihilatorIdeal K J),
        Nonempty (J ≃ₙₐ[K] CentralExt θ)) ∧
      Module.finrank K (J ⧸ annihilatorIdeal K J) < Module.finrank K J ∧
      (NonAssocAlgebra.IsNilpotent K J →
        NonAssocAlgebra.IsNilpotent K (J ⧸ annihilatorIdeal K J)) :=
  ⟨exists_centralExt_algEquiv_quotient_annihilator K, finrank_quotient_annihilatorIdeal_lt K hZ,
    fun h ↦ NonAssocAlgebra.IsNilpotent.map_surjective (annihilatorIdeal K J).mkQ_surjective h⟩

omit [IsCommJordan J] in
/-- `cocycleRadical (piCocycle η) = ⨅ i, cocycleRadical (η i)` and `Z(J_θ) = (Z(J) ∩ θ^⊥) × V`. -/
theorem cocycleRadical_piCocycle_and_center {V : Type*} [AddCommGroup V] [Module K V]
    {r : ℕ} (η : Fin r → cocycleSubmodule K J K) (θ : cocycleSubmodule K J V) :
    cocycleRadical (piCocycle η : J →ₗ[K] J →ₗ[K] (Fin r → K)) =
        ⨅ i, cocycleRadical (η i : J →ₗ[K] J →ₗ[K] K) ∧
      NonAssocAlgebra.annihilator K (CentralExt θ) =
        Submodule.comap (CentralExt.toProdLinearEquiv (R := K) θ).toLinearMap
          ((annihilator K J ⊓ cocycleRadical (θ : J →ₗ[K] J →ₗ[K] V)).prod ⊤) ∧
      (NonAssocAlgebra.annihilator K (CentralExt θ) =
          (NonAssocAlgebra.Ideal.ker (CentralExt.proj θ)).toSubmodule ↔
        annihilator K J ⊓ cocycleRadical (θ : J →ₗ[K] J →ₗ[K] V) = ⊥) := by
  refine ⟨?_, CentralExt.annihilator_eq θ, CentralExt.annihilator_eq_ker_proj_iff θ⟩
  have hpi : ∀ x y i, (piCocycle η : J →ₗ[K] J →ₗ[K] (Fin r → K)) x y i =
      (η i : J →ₗ[K] J →ₗ[K] K) x y := fun x y i ↦ by
    rw [← coordCocycle_apply, coordCocycle_piCocycle]
  ext x; simp only [mem_cocycleRadical_iff, Submodule.mem_iInf]
  exact ⟨fun h i y ↦ hpi x y i ▸ congrFun (h y) i,
    fun h y ↦ funext fun i ↦ (hpi x y i).symm ▸ h i y⟩

/-- Characterization of `Aut(J_θ)` when `Z(J) ∩ θ^⊥ = ⊥` (Section 4, automorphism lemma). -/
def centralExtAutEquiv {V : Type*} [AddCommGroup V] [Module K V] (θ : cocycleSubmodule K J V)
    (hθ : annihilator K J ⊓ cocycleRadical (θ : J →ₗ[K] J →ₗ[K] V) = ⊥) :
    (CentralExt θ ≃ₙₐ[K] CentralExt θ) ≃
      { t : (J ≃ₙₐ[K] J) × (V ≃ₗ[K] V) × (J →ₗ[K] V) //
        actBilin (V := V) t.1 (θ : J →ₗ[K] J →ₗ[K] V) =
          coboundaryBilin t.2.2 + postcompBilin (t.2.1 : V →ₗ[K] V) (θ : J →ₗ[K] J →ₗ[K] V) } :=
  CentralExt.autEquiv θ hθ

private def coordSpanMap {m : ℕ} (θ : cocycleSubmodule K J (Fin m → K)) :
    (Fin m → K) →ₗ[K] coordSpan θ where
  toFun v := ⟨∑ i : Fin m, v i • H2.mk K J K (coordCocycle θ i),
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  map_add' _ _ := Subtype.ext <| by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := Subtype.ext <| by simp [mul_smul, ← Finset.smul_sum]

private lemma coordSpanMap_surjective {m : ℕ} (θ : cocycleSubmodule K J (Fin m → K)) :
    Function.Surjective (coordSpanMap θ) := fun ⟨_, hc⟩ ↦ by
  rw [coordSpan_def, Submodule.mem_span_range_iff_exists_fun] at hc
  obtain ⟨v, hv⟩ := hc; exact ⟨v, Subtype.ext hv⟩

private lemma coordSpan_map_le_of_rel {m : ℕ} (θ θ' : cocycleSubmodule K J (Fin m → K))
    (φ : J ≃ₙₐ[K] J) (ψ : (Fin m → K) →ₗ[K] (Fin m → K)) (μ : J →ₗ[K] (Fin m → K))
    (hrel : ∀ x y : J, (θ' : J →ₗ[K] J →ₗ[K] (Fin m → K)) (φ x) (φ y) =
      ψ ((θ : J →ₗ[K] J →ₗ[K] (Fin m → K)) x y) + μ (x * y)) :
    (coordSpan θ').map (actH2 (V := K) φ : H2 K J K →ₗ[K] H2 K J K) ≤ coordSpan θ := by
  rw [coordSpan_def, Submodule.map_span, Submodule.span_le]; rintro c ⟨d, ⟨i, rfl⟩, rfl⟩
  let M : Fin m → K := fun j ↦ ψ (Pi.single j (1 : K)) i
  have hψv : ∀ v : Fin m → K, ψ v i = ∑ j : Fin m, M j * v j := fun v ↦ by
    conv_lhs => rw [show v = ∑ j : Fin m, v j • Pi.single j (1 : K) by
      ext k; simp [Finset.sum_apply, Pi.single_apply], map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, M, mul_comm]
  change actH2 (V := K) φ (H2.mk K J K (coordCocycle θ' i)) ∈ coordSpan θ
  rw [actH2_mk, show H2.mk K J K (actCocycle (V := K) φ (coordCocycle θ' i)) =
      ∑ j : Fin m, M j • H2.mk K J K (coordCocycle θ j) from by
    simp_rw [← map_smul, ← map_sum]
    refine H2.mk_eq_mk_iff.mpr ⟨(LinearMap.proj i).comp μ, LinearMap.ext₂ fun x y ↦ ?_⟩
    simp only [actCocycle_apply_coe, actBilin_apply, coordCocycle_apply, LinearMap.add_apply,
      coboundaryBilin_apply, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.coe_sum,
      LinearMap.sum_apply, SetLike.val_smul, LinearMap.smul_apply, smul_eq_mul, hrel,
      Pi.add_apply, hψv]]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private lemma coordSpan_map_le_of_centralExtEquiv {m : ℕ}
    {θ η : cocycleSubmodule K J (Fin m → K)}
    (hθ : annihilator K J ⊓ cocycleRadical (θ : J →ₗ[K] J →ₗ[K] (Fin m → K)) = ⊥)
    (hη : annihilator K J ⊓ cocycleRadical (η : J →ₗ[K] J →ₗ[K] (Fin m → K)) = ⊥)
    (Φ : CentralExt θ ≃ₙₐ[K] CentralExt η) :
    ∃ φ : J ≃ₙₐ[K] J,
      (coordSpan η).map (actH2 (V := K) φ : H2 K J K →ₗ[K] H2 K J K) ≤ coordSpan θ ∧
        (coordSpan θ).map (actH2 (V := K) φ.symm : H2 K J K →ₗ[K] H2 K J K) ≤ coordSpan η := by
  have hb0 : ∀ {A B : cocycleSubmodule K J (Fin m → K)}
      (_ : annihilator K J ⊓ cocycleRadical (B : J →ₗ[K] J →ₗ[K] (Fin m → K)) = ⊥)
      (Ψ : CentralExt A ≃ₙₐ[K] CentralExt B) (v : Fin m → K), (Ψ ⟨0, v⟩).base = 0 := by
    intro A B hB Ψ v
    have hm : Ψ ⟨0, v⟩ ∈ NonAssocAlgebra.annihilator K (CentralExt B) := by
      rw [← NonAssocAlgebra.annihilator_map Ψ]
      exact ⟨⟨0, v⟩, CentralExt.mem_annihilator_iff.mpr
        ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, rfl⟩
    rwa [(CentralExt.annihilator_eq_ker_proj_iff B).mpr hB, NonAssocAlgebra.Ideal.mem_toSubmodule,
      NonAssocAlgebra.Ideal.mem_ker, CentralExt.proj_apply] at hm
  have hle_dir : ∀ {A B : cocycleSubmodule K J (Fin m → K)}
      (_ : annihilator K J ⊓ cocycleRadical (B : J →ₗ[K] J →ₗ[K] (Fin m → K)) = ⊥)
      (Ψ : CentralExt A ≃ₙₐ[K] CentralExt B) (φ' : J ≃ₙₐ[K] J), (∀ x, φ' x = (Ψ ⟨x, 0⟩).base) →
      (coordSpan B).map (actH2 (V := K) φ' : H2 K J K →ₗ[K] H2 K J K) ≤ coordSpan A := by
    intro A B hB Ψ φ' hf
    let L : J × (Fin m → K) →ₗ[K] (Fin m → K) := (LinearMap.snd K J _).comp
      ((CentralExt.toProdLinearEquiv (R := K) B).toLinearMap.comp
        (({ toFun := Ψ, map_add' := map_add Ψ, map_smul' := map_smul Ψ } : _ →ₗ[K] _).comp
          (CentralExt.toProdLinearEquiv (R := K) A).symm.toLinearMap))
    refine coordSpan_map_le_of_rel A B φ' (L.comp (LinearMap.inr K J _))
      (L.comp (LinearMap.inl K J _)) fun x y ↦ ?_
    have hp := congrArg CentralExt.center (Ψ.map_mul ⟨x, 0⟩ ⟨y, 0⟩)
    change (Ψ ⟨x * y, _⟩).center = (Ψ ⟨x, 0⟩ * Ψ ⟨y, 0⟩).center at hp
    rw [show (⟨x * y, (A : J →ₗ[K] J →ₗ[K] (Fin m → K)) x y⟩ : CentralExt A) =
        ⟨x * y, 0⟩ + ⟨0, (A : J →ₗ[K] J →ₗ[K] (Fin m → K)) x y⟩ from
      CentralExt.ext (add_zero _).symm (zero_add _).symm, map_add, CentralExt.add_center,
      show ∀ v, Ψ ⟨0, v⟩ = ⟨0, (Ψ ⟨0, v⟩).center⟩ from fun v ↦ CentralExt.ext (hb0 hB Ψ v) rfl,
      CentralExt.mul_center, ← hf x, ← hf y] at hp
    exact hp.symm.trans (add_comm _ _)
  have hinv : ∀ {A B : cocycleSubmodule K J (Fin m → K)}
      (_ : annihilator K J ⊓ cocycleRadical (A : J →ₗ[K] J →ₗ[K] (Fin m → K)) = ⊥)
      (Ψ : CentralExt A ≃ₙₐ[K] CentralExt B) (x : J), (Ψ.symm ⟨(Ψ ⟨x, 0⟩).base, 0⟩).base = x :=
    fun hA Ψ x ↦ by
      have h2 := congrArg Ψ.symm (CentralExt.ext (add_zero _).symm (zero_add _).symm :
        Ψ ⟨x, 0⟩ = ⟨(Ψ ⟨x, 0⟩).base, 0⟩ + ⟨0, (Ψ ⟨x, 0⟩).center⟩)
      rw [Ψ.symm_apply_apply, map_add] at h2
      simpa [hb0 hA Ψ.symm] using (congrArg CentralExt.base h2).symm
  let φ : J ≃ₙₐ[K] J :=
    { toFun := fun x ↦ (Φ ⟨x, 0⟩).base, invFun := fun x ↦ (Φ.symm ⟨x, 0⟩).base
      left_inv := hinv hθ Φ, right_inv := hinv hη Φ.symm
      map_add' := fun x y ↦ by rw [show (⟨x + y, 0⟩ : CentralExt θ) = ⟨x, 0⟩ + ⟨y, 0⟩ from
        CentralExt.ext rfl (add_zero 0).symm, map_add, CentralExt.add_base]
      map_smul' := fun r x ↦ by rw [show (⟨r • x, 0⟩ : CentralExt θ) = r • (⟨x, 0⟩ :
        CentralExt θ) from CentralExt.ext rfl (smul_zero r).symm, map_smul, CentralExt.smul_base]
      map_mul' := fun x y ↦ by
        rw [show (⟨x * y, 0⟩ : CentralExt θ) = (⟨x, 0⟩ : CentralExt θ) * ⟨y, 0⟩ -
            ⟨0, (θ : J →ₗ[K] J →ₗ[K] (Fin m → K)) x y⟩ from
          CentralExt.ext (sub_zero _).symm (sub_self _).symm, map_sub, map_mul,
          show Φ ⟨0, _⟩ = ⟨0, (Φ ⟨0, _⟩).center⟩ from CentralExt.ext (hb0 hη Φ _) rfl,
          CentralExt.sub_base, CentralExt.mul_base, sub_zero] }
  exact ⟨φ, hle_dir hη Φ φ (fun _ ↦ rfl), hle_dir hθ Φ.symm φ.symm (fun _ ↦ rfl)⟩

private lemma exists_linearEquiv_comp_eq {m : ℕ} {W : Type*} [AddCommGroup W] [Module K W]
    (g₁ g₂ : (Fin m → K) →ₗ[K] W) (hg₁ : Function.Surjective g₁) (hg₂ : Function.Surjective g₂) :
    ∃ ψ : (Fin m → K) ≃ₗ[K] (Fin m → K), ∀ v, g₁ (ψ v) = g₂ v := by
  have : Module.Finite K W := Module.Finite.of_surjective g₁ hg₁
  have mkSplit : ∀ (g : (Fin m → K) →ₗ[K] W), Function.Surjective g →
      ∃ e : (Fin m → K) ≃ₗ[K] LinearMap.ker g × W, ∀ p, g (e.symm p) = p.2 := fun g hg ↦ by
    obtain ⟨S, hS⟩ := Submodule.exists_isCompl (LinearMap.ker g)
    let eS := LinearEquiv.ofBijective (g.domRestrict S)
      ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦
          Subtype.ext ((Submodule.mem_bot K).mp ((disjoint_iff.mp hS.disjoint) ▸ ⟨hx, x.2⟩)),
        fun w ↦ by
          obtain ⟨v, rfl⟩ := hg w
          obtain ⟨k, hk, s, hs, rfl⟩ :=
            Submodule.mem_sup.mp (hS.sup_eq_top ▸ Submodule.mem_top : v ∈ _)
          exact ⟨⟨s, hs⟩, by simp [map_add, LinearMap.mem_ker.mp hk]⟩⟩
    refine ⟨(Submodule.prodEquivOfIsCompl _ S hS).symm.trans ((LinearEquiv.refl K _).prodCongr eS),
      fun p ↦ ?_⟩
    have hp : ((Submodule.prodEquivOfIsCompl (LinearMap.ker g) S hS).symm.trans
        ((LinearEquiv.refl K _).prodCongr eS)).symm p = (p.1 : Fin m → K) + (eS.symm p.2 : _) :=
      LinearMap.coprod_apply _ _ _
    rw [hp, map_add, LinearMap.mem_ker.mp p.1.2, zero_add]; exact eS.apply_symm_apply p.2
  obtain ⟨e₁, he₁⟩ := mkSplit g₁ hg₁; obtain ⟨e₂, he₂⟩ := mkSplit g₂ hg₂
  have hfin : Module.finrank K (LinearMap.ker g₂) = Module.finrank K (LinearMap.ker g₁) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker g₁
    have h2 := LinearMap.finrank_range_add_finrank_ker g₂
    rw [LinearMap.range_eq_top.mpr hg₁, finrank_top] at h1
    rw [LinearMap.range_eq_top.mpr hg₂, finrank_top] at h2; omega
  exact ⟨e₂.trans (((LinearEquiv.ofFinrankEq _ _ hfin).prodCongr
      (LinearEquiv.refl K W)).trans e₁.symm), fun v ↦ by
    have hv := he₂ (e₂ v); rw [e₂.symm_apply_apply] at hv; exact (he₁ _).trans hv.symm⟩

omit [IsScalarTower K J J] [SMulCommClass K J J] [IsCommJordan J] in
private lemma sum_single_comp_eq {m : ℕ} (α β : (Fin m → K) →ₗ[K] (Fin m → K))
    (h : ∀ v, α (β v) = v) (w : Fin m → K) (i : Fin m) :
    ∑ k : Fin m, β (Pi.single i (1 : K)) k * (∑ j : Fin m, α (Pi.single k (1 : K)) j * w j) =
      w i := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  have hs : ∀ j, (∑ k : Fin m, β (Pi.single i (1 : K)) k * (α (Pi.single k (1 : K)) j * w j)) =
      (Pi.single i (1 : K) : Fin m → K) j * w j := fun j ↦ by
    have h2 := congrFun (congrArg α (show β (Pi.single i (1 : K)) =
      ∑ k : Fin m, β (Pi.single i (1 : K)) k • Pi.single k (1 : K) by
      ext l; simp [Finset.sum_apply, Pi.single_apply])) j
    rw [h, map_sum] at h2
    simp_rw [← mul_assoc, ← Finset.sum_mul, show ∑ k : Fin m,
        β (Pi.single i (1 : K)) k * α (Pi.single k (1 : K)) j =
        (Pi.single i (1 : K) : Fin m → K) j from by
      simpa [Finset.sum_apply, smul_eq_mul] using h2.symm]
  simp [hs, Pi.single_apply]

/-- Isomorphism criterion (`main.tex:904`): for `Z(J) ∩ θ^⊥ = Z(J) ∩ η^⊥ = ⊥`,
`CentralExt θ ≃ₙₐ[K] CentralExt η` iff `coordSpan θ` and `coordSpan η` lie in the same
`Aut(J)`-orbit inside `H^2(J, K)` (without requiring central-component exclusion). -/
theorem centralExt_equiv_iff_aut_orbit {m : ℕ} (θ η : cocycleSubmodule K J (Fin m → K))
    (hθ : annihilator K J ⊓ cocycleRadical (θ : J →ₗ[K] J →ₗ[K] (Fin m → K)) = ⊥)
    (hη : annihilator K J ⊓ cocycleRadical (η : J →ₗ[K] J →ₗ[K] (Fin m → K)) = ⊥) :
    Nonempty (CentralExt θ ≃ₙₐ[K] CentralExt η) ↔
      ∃ φ : J ≃ₙₐ[K] J,
        (coordSpan θ).map (actH2 (V := K) φ : H2 K J K →ₗ[K] H2 K J K) = coordSpan η := by
  constructor
  · rintro ⟨Φ⟩; obtain ⟨φ, hle1, hle2⟩ := coordSpan_map_le_of_centralExtEquiv hθ hη Φ
    refine ⟨φ.symm, le_antisymm hle2 fun c hc ↦ ?_⟩
    exact (by rw [← actH2_symm]; exact (actH2 (V := K) φ).symm_apply_apply c :
      actH2 (V := K) φ.symm (actH2 (V := K) φ c) = c) ▸
      Submodule.mem_map_of_mem (hle1 (Submodule.mem_map_of_mem hc))
  · rintro ⟨φ, hmap⟩
    let E : coordSpan θ ≃ₗ[K] coordSpan η :=
      ((actH2 (V := K) φ).submoduleMap (coordSpan θ)).trans (LinearEquiv.ofEq _ _ hmap)
    obtain ⟨ψ, hψ⟩ := exists_linearEquiv_comp_eq ((E : _ →ₗ[K] _).comp (coordSpanMap θ))
      (coordSpanMap η) (E.surjective.comp (coordSpanMap_surjective θ)) (coordSpanMap_surjective η)
    let χ : (Fin m → K) ≃ₗ[K] (Fin m → K) :=
      { toFun := fun w k ↦ ∑ j : Fin m, ψ (Pi.single k (1 : K)) j * w j
        invFun := fun u j ↦ ∑ k : Fin m, ψ.symm (Pi.single j (1 : K)) k * u k
        left_inv := fun w ↦ funext fun i ↦
          sum_single_comp_eq (ψ : _ →ₗ[K] _) (ψ.symm : _ →ₗ[K] _) ψ.apply_symm_apply w i
        right_inv := fun u ↦ funext fun k ↦
          sum_single_comp_eq (ψ.symm : _ →ₗ[K] _) (ψ : _ →ₗ[K] _) ψ.symm_apply_apply u k
        map_add' := fun _ _ ↦ funext fun _ ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [Finset.mul_sum, mul_left_comm] }
    let ζ := postcompCocycle (χ : (Fin m → K) →ₗ[K] (Fin m → K)) (comapCocycle φ.symm.symm θ)
    have hcoord_eq : ∀ k : Fin m,
        H2.mk K J K (coordCocycle ζ k) = H2.mk K J K (coordCocycle η k) := fun k ↦ by
      have hk := congrArg Subtype.val (hψ (Pi.single k (1 : K)))
      change actH2 (V := K) φ (∑ j : Fin m, ψ (Pi.single k (1 : K)) j •
          H2.mk K J K (coordCocycle θ j)) =
        ∑ i : Fin m, (Pi.single k (1 : K) : Fin m → K) i • H2.mk K J K (coordCocycle η i) at hk
      rw [map_sum] at hk
      have hsum : (∑ j : Fin m, actH2 (V := K) φ (ψ (Pi.single k (1 : K)) j •
            H2.mk K J K (coordCocycle θ j))) = H2.mk K J K (coordCocycle ζ k) := by
        simp_rw [map_smul, actH2_mk, ← map_smul, ← map_sum]
        congr 1; refine Subtype.ext (LinearMap.ext₂ fun x y ↦ ?_)
        simp only [actCocycle_apply_coe, actBilin_apply, Submodule.coe_sum, LinearMap.sum_apply,
          coordCocycle_apply, ζ, postcompCocycle_coe, postcompBilin_apply, comapCocycle_coe,
          comapBilin_apply, NonUnitalAlgEquiv.symm_symm, SetLike.val_smul, LinearMap.smul_apply,
          smul_eq_mul, χ]; rfl
      simpa [Pi.single_apply] using hsum.symm.trans hk
    choose μᵢ hμᵢ using fun i ↦ H2.mk_eq_mk_iff.mp (hcoord_eq i)
    let μ : J →ₗ[K] (Fin m → K) :=
      { toFun := fun x i ↦ μᵢ i x, map_add' := fun x y ↦ funext fun i ↦ map_add (μᵢ i) x y
        map_smul' := fun r x ↦ funext fun i ↦ map_smul (μᵢ i) r x }
    have hcob : (ζ : J →ₗ[K] J →ₗ[K] (Fin m → K)) =
        (η : J →ₗ[K] J →ₗ[K] (Fin m → K)) + coboundaryBilin μ :=
      LinearMap.ext₂ fun x y ↦ funext fun i ↦ by
        simpa [coboundaryBilin_apply, μ] using LinearMap.congr_fun (LinearMap.congr_fun (hμᵢ i) x) y
    exact ⟨(CentralExt.equivOfEquiv φ.symm χ θ).symm.trans (shearEquiv μ hcob).symm⟩

/-- Central-component criterion (`main.tex:932`): when `Z(J) ∩ θ^⊥ = ⊥`, `CentralExt θ` has a
central component iff `[θ_i] ∈ H^2(J, K)` are linearly dependent. -/
theorem centralExt_hasCentralComponent_iff {s : ℕ} (θ : cocycleSubmodule K J (Fin s → K))
    (hθ : annihilator K J ⊓ cocycleRadical (θ : J →ₗ[K] J →ₗ[K] (Fin s → K)) = ⊥) :
    HasCentralComponent K (CentralExt θ) ↔
      ¬ LinearIndependent K (fun i : Fin s ↦ H2.mk K J K (coordCocycle θ i)) :=
  CentralExt.hasCentralComponent_iff_not_linearIndependent θ hθ

/-- Every finite-dimensional nilpotent Jordan algebra over `K` either is a step-`r` descendant of
`J ⧸ Z(J)` without central components, or splits `ProdAlg B (Abelian K)`. -/
theorem finiteNilpotent_dichotomy [FiniteDimensional K J]
    (hnil : NonAssocAlgebra.IsNilpotent K J) :
    (¬ HasCentralComponent K J ∧
        IsStepDescendant K (J ⧸ annihilatorIdeal K J) J (Module.finrank K (annihilator K J))) ∨
      ∃ (B : Type v) (_ : NonUnitalNonAssocCommRing B) (_ : Module K B)
        (_ : IsScalarTower K B B) (_ : SMulCommClass K B B) (_ : IsCommJordan B),
        Module.Finite K B ∧ NonAssocAlgebra.IsNilpotent K B ∧
          Module.finrank K B + 1 = Module.finrank K J ∧
          Nonempty (J ≃ₙₐ[K] ProdAlg B (Abelian K)) := by
  by_cases hcc : HasCentralComponent K J
  · exact Or.inr ((hasCentralComponent_nilpotent_iff hnil).mp hcc)
  · exact Or.inl ⟨hcc, ⟨⟨⟨NonUnitalAlgEquiv.refl K _⟩,
      not_not.mp (hasCentralComponent_iff_not_annihilator_le_squareSubmodule.not.mp hcc)⟩, rfl⟩⟩

/-- Jordan algebra theorem (`main.tex:989`) characterizing step-`r` descendants `CentralExt θ`. -/
theorem isStepDescendant_centralExt_iff_paper [FiniteDimensional K (annihilator K J)] {r : ℕ}
    (θ : cocycleSubmodule K J (Fin r → K)) :
    IsStepDescendant K J (CentralExt θ) r ↔
      (annihilator K J ⊓ cocycleRadical (θ : J →ₗ[K] J →ₗ[K] (Fin r → K)) = ⊥) ∧
        Module.finrank K (coordSpan θ) = r := by
  constructor
  · rintro ⟨hdesc, hfin⟩
    have hθ : annihilator K J ⊓ cocycleRadical (θ : J →ₗ[K] J →ₗ[K] (Fin r → K)) = ⊥ := by
      have _instFin1 : FiniteDimensional K
          (annihilator K J ⊓ cocycleRadical (θ : J →ₗ[K] J →ₗ[K] (Fin r → K)) : Submodule K J) :=
        Submodule.finiteDimensional_of_le (inf_le_left : _ ≤ annihilator K J)
      let e : NonAssocAlgebra.annihilator K (CentralExt θ) ≃ₗ[K]
          ↥(annihilator K J ⊓ cocycleRadical (θ : J →ₗ[K] J →ₗ[K] (Fin r → K))) × (Fin r → K) :=
        ((CentralExt.toProdLinearEquiv (R := K) θ).submoduleMap _).trans
          ((LinearEquiv.ofEq _ _ (by rw [CentralExt.annihilator_eq θ,
            Submodule.map_comap_eq_of_surjective
              (CentralExt.toProdLinearEquiv (R := K) θ).surjective])).trans
            ((Submodule.prodEquiv _ _).trans
              (LinearEquiv.prodCongr (LinearEquiv.refl K _) Submodule.topEquiv)))
      have hsum := e.finrank_eq
      rw [hfin, Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hsum
      exact Submodule.finrank_eq_zero.mp (by omega)
    have hli : LinearIndependent K (fun i : Fin r ↦ H2.mk K J K (coordCocycle θ i)) := by
      by_contra hdep; exact ((isStepDescendant_centralExt_iff θ hθ).mp ⟨hdesc, hfin⟩)
        ((CentralExt.hasCentralComponent_iff_not_linearIndependent θ hθ).mpr hdep)
    exact ⟨hθ, by rw [coordSpan_def, finrank_span_eq_card hli, Fintype.card_fin]⟩
  · rintro ⟨hθ, hdim⟩
    have hker : LinearMap.ker (coordSpanMap θ) = ⊥ := by
      have h := LinearMap.finrank_range_add_finrank_ker (coordSpanMap θ)
      rw [LinearMap.range_eq_top.mpr (coordSpanMap_surjective θ), finrank_top, hdim,
        Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
      exact Submodule.finrank_eq_zero.mp (by omega)
    exact (isStepDescendant_centralExt_iff θ hθ).mpr fun hcc ↦
      ((CentralExt.hasCentralComponent_iff_not_linearIndependent θ hθ).mp hcc)
        (Fintype.linearIndependent_iff.mpr fun g hg i ↦ congrFun ((Submodule.mem_bot K).mp
          (hker ▸ LinearMap.mem_ker.mpr (Subtype.ext hg))) i)

/-- Orbit criterion (`main.tex:999–1003`) for step-`r` descendants `CentralExt θ`, `CentralExt η`.
-/
theorem descendant_centralExt_equiv_iff_aut_orbit [FiniteDimensional K (annihilator K J)] {r : ℕ}
    {θ η : cocycleSubmodule K J (Fin r → K)} (hθd : IsStepDescendant K J (CentralExt θ) r)
    (hηd : IsStepDescendant K J (CentralExt η) r) :
    Nonempty (CentralExt θ ≃ₙₐ[K] CentralExt η) ↔
      ∃ φ : J ≃ₙₐ[K] J,
        (coordSpan θ).map (actH2 (V := K) φ : H2 K J K →ₗ[K] H2 K J K) = coordSpan η :=
  have ⟨hθ, _⟩ := (isStepDescendant_centralExt_iff_paper θ).mp hθd
  have ⟨hη, _⟩ := (isStepDescendant_centralExt_iff_paper η).mp hηd
  CentralExt.equiv_iff_exists_aut_map_coordSpan θ η hθ hη
    ((isStepDescendant_centralExt_iff θ hθ).mp hθd) ((isStepDescendant_centralExt_iff η hη).mp hηd)

/-! #### Erratum #1: Per-Coordinate vs Joint Allowable Subspaces -/

variable (K J) in
/-- Per-coordinate allowability (`main.tex:1029–1032`): `W` admits a basis `θ` with
`annihilator K J ⊓ classRadical (θ i) = ⊥` for every `i`. -/
def paperAllowablePerCoord (r : ℕ) (W : Submodule K (H2 K J K)) : Prop :=
  ∃ θ : Fin r → H2 K J K, LinearIndependent K θ ∧ Submodule.span K (Set.range θ) = W ∧
    ∀ i : Fin r, annihilator K J ⊓ classRadical (θ i) = ⊥

@[simp, grind =]
theorem paperAllowablePerCoord_iff {r : ℕ} {W : Submodule K (H2 K J K)} :
    paperAllowablePerCoord K J r W ↔
      ∃ θ : Fin r → H2 K J K, LinearIndependent K θ ∧ Submodule.span K (Set.range θ) = W ∧
        ∀ i : Fin r, annihilator K J ⊓ classRadical (θ i) = ⊥ :=
  Iff.rfl

private lemma classRadical_eq_bot_of_inf {c : H2 K J K}
    (h : annihilator K J ⊓ classRadical c = ⊥) : classRadical c = ⊥ := by
  have hsub : classRadical c ≤ annihilator K J := by
    induction hc : c using H2.induction_on with | h η => rw [classRadical_mk]; exact inf_le_left
  rwa [inf_of_le_right hsub] at h

/-- Every per-coordinate allowable subspace (`r ≥ 1`) has `finrank = r` and `subspaceRadical = ⊥`.
-/
theorem allowable_of_paperAllowablePerCoord {r : ℕ} [NeZero r]
    {W : Submodule K (H2 K J K)} (hW : paperAllowablePerCoord K J r W) :
    Module.finrank K W = r ∧ subspaceRadical W = ⊥ := by
  obtain ⟨θ, hli, hspan, hrad⟩ := hW
  exact ⟨by rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin], eq_bot_iff.mpr
    (classRadical_eq_bot_of_inf (hrad 0) ▸
      (subspaceRadical_def W ▸ iInf₂_le (θ 0) (hspan ▸ Submodule.subset_span ⟨0, rfl⟩)))⟩

/-- Both `paperAllowablePerCoord` and `allowableSubspaces` are stable under `Aut(J)`. -/
theorem allowable_aut_invariant {r : ℕ} (φ : J ≃ₙₐ[K] J) :
    (∀ W : Submodule K (H2 K J K), paperAllowablePerCoord K J r W →
      paperAllowablePerCoord K J r (W.map (actH2 (V := K) φ : H2 K J K →ₗ[K] H2 K J K))) ∧
      (∀ W : allowableSubspaces K J r,
        subspaceRadical (W.1.map (actH2 (V := K) φ : H2 K J K →ₗ[K] H2 K J K)) = ⊥) := by
  refine ⟨fun W ⟨θ, hli, hspan, hrad⟩ ↦ ⟨fun i ↦ actH2 (V := K) φ (θ i),
    hli.map' _ (LinearMap.ker_eq_bot.mpr (actH2 (V := K) φ).injective), ?_, fun i ↦ by
      rw [classRadical_actH2, classRadical_eq_bot_of_inf (hrad i), Submodule.comap_bot,
        LinearMap.ker_eq_bot.mpr φ.injective, inf_bot_eq]⟩,
    fun W ↦ subspaceRadical_map_actH2_eq_bot φ W.2.2⟩
  change Submodule.span K (Set.range ((actH2 (V := K) φ : H2 K J K →ₗ[K] H2 K J K) ∘ θ)) = _
  rw [Set.range_comp, ← Submodule.map_span, hspan]

end

private def erratumCocycleOfIdx (K : Type u) [Field K] (k : Fin 3) :
    cocycleSubmodule K (J31 K) K :=
  ⟨LinearMap.mk₂ K (fun x y ↦ x.val 0 * y.val k + x.val k * y.val 0)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring),
   ⟨fun _ _ ↦ by dsimp; ring, fun _ _ ↦ by simp⟩⟩

/-- First counterexample cocycle `θ₁(x, y) = x₀ y₁ + x₁ y₀` on `J31 K`. -/
def erratumCounterCocycle1 (K : Type u) [Field K] : cocycleSubmodule K (J31 K) K :=
  erratumCocycleOfIdx K 1

@[simp] theorem erratumCounterCocycle1_apply (K : Type u) [Field K] (x y : J31 K) :
    (erratumCounterCocycle1 K : J31 K →ₗ[K] J31 K →ₗ[K] K) x y =
      x.val 0 * y.val 1 + x.val 1 * y.val 0 := by rfl

/-- Second counterexample cocycle `θ₂(x, y) = x₀ y₂ + x₂ y₀` on `J31 K`. -/
def erratumCounterCocycle2 (K : Type u) [Field K] : cocycleSubmodule K (J31 K) K :=
  erratumCocycleOfIdx K 2

@[simp] theorem erratumCounterCocycle2_apply (K : Type u) [Field K] (x y : J31 K) :
    (erratumCounterCocycle2 K : J31 K →ₗ[K] J31 K →ₗ[K] K) x y =
      x.val 0 * y.val 2 + x.val 2 * y.val 0 := by rfl

private theorem erratumCounter_linearIndependent (K : Type u) [Field K] :
    LinearIndependent K ![H2.mk K (J31 K) K (erratumCounterCocycle1 K),
      H2.mk K (J31 K) K (erratumCounterCocycle2 K)] := by
  rw [Fintype.linearIndependent_iff]; intro a ha i
  obtain ⟨f, hf⟩ := mem_coboundarySubmodule_iff.mp (H2.mk_eq_zero_iff.mp (by
    simpa [Fin.sum_univ_two] using ha :
      H2.mk K (J31 K) K (a 0 • erratumCounterCocycle1 K + a 1 • erratumCounterCocycle2 K) = 0))
  have hev : ∀ x y : J31 K, a 0 * (x.val 0 * y.val 1 + x.val 1 * y.val 0) +
      a 1 * (x.val 0 * y.val 2 + x.val 2 * y.val 0) = 0 := fun x y ↦ by
    simpa [coboundaryBilin_apply, j31_mul_eq_zero] using
      LinearMap.congr_fun (LinearMap.congr_fun hf x) y
  have h01 := hev (j31Basis K 0) (j31Basis K 1); have h02 := hev (j31Basis K 0) (j31Basis K 2)
  simp only [j31Basis_val, Pi.single_apply] at h01 h02
  fin_cases i <;> [simpa using h01; simpa using h02]

/-- `W = span {[θ₁], [θ₂]} ≤ H^2(J31 K, K)` lies in `allowableSubspaces K (J31 K) 2`. -/
noncomputable def erratumCounterAllowable (K : Type u) [Field K] :
    allowableSubspaces K (J31 K) 2 :=
  let c₁ := H2.mk K (J31 K) K (erratumCounterCocycle1 K)
  let c₂ := H2.mk K (J31 K) K (erratumCounterCocycle2 K)
  let W : Submodule K (H2 K (J31 K) K) := Submodule.span K {c₁, c₂}
  ⟨W, by rw [show W = Submodule.span K (Set.range ![c₁, c₂]) by
      rw [show Set.range ![c₁, c₂] = {c₁, c₂} by ext x; simp; tauto],
      finrank_span_eq_card (erratumCounter_linearIndependent K), Fintype.card_fin], by
    let θ := piCocycle ![erratumCounterCocycle1 K, erratumCounterCocycle2 K]
    rw [← show coordSpan θ = W by rw [coordSpan_def]; congr 1; ext y; simp only [Set.mem_range,
        Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff, Matrix.cons_val_zero,
        Matrix.cons_val_one, θ, coordCocycle_piCocycle, c₁, c₂]; tauto,
      ← annihilator_inf_cocycleRadical_eq_subspaceRadical, eq_bot_iff]
    intro x hx; rw [Submodule.mem_inf, mem_cocycleRadical_iff] at hx
    have hc : ∀ (i : Fin 2) (k : Fin 3),
        (coordCocycle θ i : J31 K →ₗ[K] J31 K →ₗ[K] K) x (j31Basis K k) = 0 := fun i k ↦ by
      simpa [coordCocycle_apply] using congrFun (hx.2 (j31Basis K k)) i
    exact (Submodule.mem_bot K).mpr (BilinAlg.ext (funext fun i ↦ by
      fin_cases i <;> [simpa [θ, coordCocycle_piCocycle, Pi.single_apply] using hc 0 1;
        simpa [θ, coordCocycle_piCocycle, Pi.single_apply] using hc 0 0;
        simpa [θ, coordCocycle_piCocycle, Pi.single_apply] using hc 1 0]))⟩

@[simp] theorem erratumCounterAllowable_coe (K : Type u) [Field K] :
    (erratumCounterAllowable K).1 =
      Submodule.span K {H2.mk K (J31 K) K (erratumCounterCocycle1 K),
        H2.mk K (J31 K) K (erratumCounterCocycle2 K)} := by rfl

/-- `CentralExt (cocycleOfAllowable (erratumCounterAllowable K))` is a central-component-free
step-2 descendant of `J31 K`. -/
theorem erratumCounter_isStepDescendant (K : Type u) [Field K] :
    IsStepDescendant K (J31 K) (CentralExt (cocycleOfAllowable (erratumCounterAllowable K))) 2 ∧
      ¬ HasCentralComponent K (CentralExt (cocycleOfAllowable (erratumCounterAllowable K))) :=
  ⟨(isStepDescendant_centralExt_iff _
      (annihilator_inf_cocycleRadical_cocycleOfAllowable (erratumCounterAllowable K))).mpr
      (not_hasCentralComponent_centralExt_cocycleOfAllowable (erratumCounterAllowable K)),
    not_hasCentralComponent_centralExt_cocycleOfAllowable (erratumCounterAllowable K)⟩

/-- Erratum #1: every class in `erratumCounterAllowable K` has nonzero radical in `Z(J31 K)`, so
`erratumCounterAllowable K` fails `paperAllowablePerCoord`. -/
theorem erratumCounter_not_paperAllowablePerCoord (K : Type u) [Field K] :
    (∀ c ∈ (erratumCounterAllowable K).1, classRadical c ≠ ⊥) ∧
      ¬ paperAllowablePerCoord K (J31 K) 2 (erratumCounterAllowable K).1 := by
  have hall : ∀ c ∈ (erratumCounterAllowable K).1, classRadical c ≠ ⊥ := by
    intro c hc hbot
    rw [erratumCounterAllowable_coe, Submodule.mem_span_pair] at hc; obtain ⟨a, b, rfl⟩ := hc
    let v : J31 K := ⟨![0, -b, a]⟩
    by_cases hv : v = 0
    · have ha : a = 0 := congrArg (fun u : J31 K ↦ u.val 2) hv
      have hb : b = 0 := neg_eq_zero.mp (congrArg (fun u : J31 K ↦ u.val 1) hv)
      rw [show a • H2.mk K (J31 K) K (erratumCounterCocycle1 K) +
          b • H2.mk K (J31 K) K (erratumCounterCocycle2 K) = 0 by simp [ha, hb],
        classRadical_zero, annihilator_J31 K] at hbot
      exact (j31Basis K).ne_zero 0 ((Submodule.mem_bot K).mp (hbot ▸ Submodule.mem_top))
    · refine hv ((Submodule.mem_bot K).mp (hbot ▸ ?_))
      rw [show a • H2.mk K (J31 K) K (erratumCounterCocycle1 K) +
          b • H2.mk K (J31 K) K (erratumCounterCocycle2 K) =
          H2.mk K (J31 K) K (a • erratumCounterCocycle1 K + b • erratumCounterCocycle2 K) by simp,
        classRadical_mk, Submodule.mem_inf, annihilator_J31 K, mem_cocycleRadical_iff]
      refine ⟨Submodule.mem_top, fun y ↦ ?_⟩
      simp only [Submodule.coe_add, SetLike.val_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, erratumCounterCocycle1_apply, erratumCounterCocycle2_apply, v]
      change a * (0 * y.val 1 + (-b) * y.val 0) + b * (0 * y.val 2 + a * y.val 0) = 0; ring
  refine ⟨hall, fun ⟨θ, _, hspan, hrad⟩ ↦ ?_⟩
  have hinf := hrad 0; rw [annihilator_J31 K, top_inf_eq] at hinf
  exact hall (θ 0) (hspan ▸ Submodule.subset_span ⟨0, rfl⟩) hinf

/-- Consequently, `paperAllowablePerCoord` omits central-component-free step-2 descendants of
`J31 K`, refuting the literal Section 4 Skjelbred--Sund theorem under `paperAllowablePerCoord`.
-/
theorem erratumCounter_not_equiv_of_paperAllowablePerCoord (K : Type u) [Field K] :
    ¬ ∃ θ : cocycleSubmodule K (J31 K) (Fin 2 → K),
      paperAllowablePerCoord K (J31 K) 2 (coordSpan θ) ∧
        Nonempty (CentralExt θ ≃ₙₐ[K]
          CentralExt (cocycleOfAllowable (erratumCounterAllowable K))) := by
  rintro ⟨θ, hpaper, ⟨Φ⟩⟩
  have ⟨_, hradθ⟩ := allowable_of_paperAllowablePerCoord (r := 2) hpaper
  rw [← annihilator_inf_cocycleRadical_eq_subspaceRadical] at hradθ
  obtain ⟨φ, hmap⟩ := (CentralExt.equiv_iff_exists_aut_map_coordSpan θ
    (cocycleOfAllowable (erratumCounterAllowable K)) hradθ
    (annihilator_inf_cocycleRadical_cocycleOfAllowable (erratumCounterAllowable K))
    (fun hcc ↦ (erratumCounter_isStepDescendant K).2 ((hasCentralComponent_congr Φ).mp hcc))
    (erratumCounter_isStepDescendant K).2).mp ⟨Φ⟩
  rw [coordSpan_cocycleOfAllowable] at hmap
  exact (erratumCounter_not_paperAllowablePerCoord K).2
    (hmap ▸ (allowable_aut_invariant (K := K) (J := J31 K) (r := 2) φ).1 (coordSpan θ) hpaper)

/-- Repaired Section 4 Skjelbred--Sund fixed-quotient and global classification bijections. -/
theorem skjelbredSund_bijections (K : Type u) [Field K] (A : Type u)
    [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [IsCommJordan A] (hA : NonAssocAlgebra.IsNilpotent K A) {n s : ℕ}
    (hs1 : 1 ≤ s) (hsn : s < n) :
    Nonempty (Quotient (autOrbitSetoid K A s) ≃ Quotient (fixedQuotientSetoid K A s)) ∧
      Nonempty ((Σ c : Quotient (finiteNilpotentJordanSetoid K (n - s)),
        Quotient (autOrbitSetoid K c.out.1 s)) ≃
          Quotient (noCentralCompNilpotentJordanSetoid K n s)) :=
  let _ : NeZero s := ⟨by omega⟩
  ⟨⟨extOfAllowableEquiv K A s hA⟩, ⟨skjelbredSundEquiv K hs1 hsn⟩⟩
end Section4

/-! ### Section 5: Classification Procedure and Remarks -/
section Section5
variable {K : Type u} {J : Type v} [Field K] [NonUnitalNonAssocCommRing J] [Module K J]
  [IsScalarTower K J J] [SMulCommClass K J J] [IsCommJordan J]

/-- For any finite basis `b` of `J`, `coboundarySubmodule K J K` is spanned by the dual-basis
coboundaries `coboundaryHom K J K (b.coord i)`. -/
theorem coboundarySubmodule_eq_span_dual {ι : Type*} [Finite ι] (b : Module.Basis ι K J) :
    coboundarySubmodule K J K =
      Submodule.span K (Set.range fun i : ι ↦ coboundaryHom K J K (b.coord i)) := by
  let _ := Fintype.ofFinite ι; classical
  refine le_antisymm ?_ (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ ⟨b.coord i, rfl⟩)
  rintro θ hθ; obtain ⟨f, hf⟩ := mem_coboundarySubmodule_iff.mp hθ
  have hfsum : f = ∑ i : ι, f (b i) • b.coord i := b.ext fun i ↦ by simp
  rw [show θ = ∑ i : ι, f (b i) • coboundaryHom K J K (b.coord i) by
    apply Subtype.ext; ext x y
    rw [hf, coboundaryBilin_apply, LinearMap.congr_fun hfsum (x * y)]
    simp only [Submodule.coe_sum, LinearMap.sum_apply, SetLike.val_smul, LinearMap.smul_apply,
      coboundaryHom_apply_coe, coboundaryBilin_apply]]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

omit [IsScalarTower K J J] [SMulCommClass K J J] [IsCommJordan J] in
/-- Section 5, Remark 1: linearization holds in `char K ≠ 2`, converse in `char K ≠ 3`,
with `ZMod 3` sharpness. -/
theorem cocycle_linearization_summary {V : Type*} [AddCommGroup V] [Module K V]
    (θ : J →ₗ[K] J →ₗ[K] V) :
    ((2 : K) ≠ 0 → IsJordanCocycle θ → IsLinearizedJordanCocycle θ) ∧
      ((3 : K) ≠ 0 → IsLinearizedJordanCocycle θ → IsJordanCocycle θ) ∧
      ∃ (J₀ : Type) (_ : NonUnitalNonAssocCommRing J₀) (_ : Module (ZMod 3) J₀)
        (_ : IsCommJordan J₀) (θ₀ : J₀ →ₗ[ZMod 3] J₀ →ₗ[ZMod 3] ZMod 3),
        IsLinearizedJordanCocycle θ₀ ∧ ¬ IsJordanCocycle θ₀ :=
  ⟨fun h2 hθ ↦ let _ := invertibleOfNonzero h2; isLinearizedJordanCocycle_of_isJordanCocycle hθ,
   fun h3 hlin ↦ let _ := invertibleOfNonzero h3; isJordanCocycle_of_isLinearizedJordanCocycle hlin,
   not_isJordanCocycle_of_isLinearized_zmod3⟩

/-- Section 5, Remark 3: finite-dimensional nilpotent Jordan algebras with central
components are precisely products `ProdAlg B (Abelian K)` (see also Remark 2 via
`centralExtAutEquiv` and `centralExt_equiv_iff_aut_orbit`). -/
theorem prodAlg_abelian_summary [FiniteDimensional K J] (hnil : NonAssocAlgebra.IsNilpotent K J) :
    (HasCentralComponent K J ↔
      ∃ (B : Type v) (_ : NonUnitalNonAssocCommRing B) (_ : Module K B)
        (_ : IsScalarTower K B B) (_ : SMulCommClass K B B) (_ : IsCommJordan B),
        Module.Finite K B ∧ NonAssocAlgebra.IsNilpotent K B ∧
          Module.finrank K B + 1 = Module.finrank K J ∧
          Nonempty (J ≃ₙₐ[K] ProdAlg B (Abelian K))) ∧
      (NonAssocAlgebra.IsNilpotent K (ProdAlg J (Abelian K)) ∧
        HasCentralComponent K (ProdAlg J (Abelian K)) ∧
        Module.finrank K (ProdAlg J (Abelian K)) = Module.finrank K J + 1) := by
  refine ⟨hasCentralComponent_nilpotent_iff hnil,
    (NonAssocAlgebra.isNilpotent_congr (centralExtZeroEquivProdAlg (R := K) (J := J) (V := K))).mp
      (isNilpotent_centralExt_of_isNilpotent 0 hnil), ?_, ?_⟩
  · rw [hasCentralComponent_iff_not_annihilator_le_squareSubmodule]; intro hle
    have hz : (⟨0, Abelian.mk 1⟩ : ProdAlg J (Abelian K)) ∈
        NonAssocAlgebra.annihilator K (ProdAlg J (Abelian K)) :=
      NonAssocAlgebra.mem_annihilator_iff.mpr fun y ↦
        ⟨ProdAlg.ext (zero_mul y.fst) rfl, ProdAlg.ext (mul_zero y.fst) rfl⟩
    exact one_ne_zero (congrArg Abelian.val ((NonAssocAlgebra.squareSubmodule_def K
      (ProdAlg J (Abelian K)) ▸ NonAssocAlgebra.mulSubmodule_le_iff.mpr fun _ _ _ _ ↦ rfl :
      NonAssocAlgebra.squareSubmodule K (ProdAlg J (Abelian K)) ≤
        LinearMap.ker (NonAssocAlgebra.Ideal.homToLinearMap (ProdAlg.sndHom K J (Abelian K))))
      (hle hz)))
  · rw [((ProdAlg.toProdLinearEquiv K J (Abelian K)).trans (LinearEquiv.prodCongr
      (LinearEquiv.refl K J) (Abelian.toLinearEquiv K K))).finrank_eq,
      Module.finrank_prod, Module.finrank_self]
end Section5

end Papers.arxiv_1301_6349
