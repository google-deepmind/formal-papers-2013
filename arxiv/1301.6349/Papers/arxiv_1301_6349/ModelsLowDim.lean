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

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Low-Dimensional Nilpotent Jordan Algebra Models (`dim ≤ 3`)

Explicit `LinearMap.BilinAlg` models `J11, J21, J22, J31, J32, J33 K α, J33Alt, J34` over an
arbitrary commutative ring or field `K` (Sections 7.1–7.3 of `arXiv:1301.6349v4`), with bases,
nilpotency, annihilators, squares, central-component criteria, associativity, and direct-product
isomorphisms. Source discrepancies: `α ≠ 0` is required for `annihilator_J33` and
`not_hasCentralComponent_J33` (`hasCentralComponent_J33_zero` holds at `α = 0`).
-/

public section

namespace Papers.arxiv_1301_6349

open CommJordan
open LinearMap (BilinAlg toBilinAlg ofBilinAlg)
open NonAssocAlgebra (annihilator squareSubmodule)

universe u

section Helpers
open NonAssocAlgebra (lowerPower lowerPower_two lowerPower_eq_iSup squareSubmodule_def
  mulSubmodule_le_iff mem_annihilator_iff mul_mem_squareSubmodule)
private def bilCoord (K : Type u) [CommRing K] {n : ℕ} (i j : Fin n) :
    (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] K :=
  (LinearMap.mul K K).compl₁₂ (LinearMap.proj i) (LinearMap.proj j)
private def singleBilin {K : Type u} [CommRing K] {n : ℕ} (k : Fin n)
    (b : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] K) :
    (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K) :=
  b.compr₂ (LinearMap.single K (fun _ : Fin n ↦ K) k)
private noncomputable def finBasisOfBilinAlg {K : Type u} [CommRing K] {n : ℕ}
    (μ : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K)) :
    Module.Basis (Fin n) K (BilinAlg μ) :=
  (Pi.basisFun K (Fin n)).map (toBilinAlg μ)
private theorem finBasisOfBilinAlg_val {K : Type u} [CommRing K] {n : ℕ}
    (μ : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K)) (i : Fin n) :
    (finBasisOfBilinAlg μ i).val = Pi.single i 1 := by simp [finBasisOfBilinAlg]
private theorem finBasisOfBilinAlg_repr {K : Type u} [CommRing K] {n : ℕ}
    (μ : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K)) (x : BilinAlg μ) (i : Fin n) :
    (finBasisOfBilinAlg μ).repr x i = x.val i := by
  change (Pi.basisFun K (Fin n)).repr ((toBilinAlg μ).symm x) i = x.val i
  simp; rfl
private theorem bilinAlg_ext_fin {K : Type u} [CommRing K] {n : ℕ}
    {μ : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K)} {x y : BilinAlg μ}
    (h : ∀ i : Fin n, x.val i = y.val i) : x = y := BilinAlg.ext (funext h)
private theorem finrank_of_basis {K : Type u} [CommRing K] [StrongRankCondition K] {n : ℕ}
    {A : Type*} [AddCommGroup A] [Module K A] (b : Module.Basis (Fin n) K A) :
    Module.finrank K A = n := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin n)
private theorem isCommJordan_of_assoc {K : Type u} [CommRing K] {V : Type*} [AddCommGroup V]
    [Module K V] {μ : V →ₗ[K] V →ₗ[K] V} (hsymm : ∀ x y : V, μ x y = μ y x)
    (hassoc : ∀ x y z : BilinAlg μ, (x * y) * z = x * (y * z)) :
    @IsCommJordan (BilinAlg μ) (bilinAlgCommRingOfSymm hsymm).toCommMagma :=
  bilinAlgIsCommJordanOf hsymm fun x y ↦ by
    have h1 := congrArg BilinAlg.val (hassoc ⟨μ x x⟩ ⟨x⟩ ⟨y⟩)
    have h2 := congrArg BilinAlg.val (hassoc ⟨x⟩ ⟨μ x x⟩ ⟨y⟩)
    simp only [BilinAlg.mul_val] at h1 h2; rw [← h1, hsymm (μ x x) x, h2]
private theorem isNilpotent_of_mul_eq_zero {K : Type u} [CommRing K] {A : Type*}
    [NonUnitalNonAssocCommRing A] [Module K A] (hmul : ∀ x y : A, x * y = 0) :
    NonAssocAlgebra.IsNilpotent K A :=
  ⟨2, by omega, by rw [lowerPower_two, squareSubmodule_def, eq_bot_iff, mulSubmodule_le_iff]
                   exact fun x _ y _ ↦ (Submodule.mem_bot K).mpr (hmul x y)⟩
private theorem isNilpotent_of_mul_mul_eq_zero {K : Type u} [CommRing K] {A : Type*}
    [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (hmul3 : ∀ x y z : A, (x * y) * z = 0) : NonAssocAlgebra.IsNilpotent K A := by
  have hsq : squareSubmodule K A ≤ annihilator K A :=
    squareSubmodule_def K A ▸ mulSubmodule_le_iff.mpr fun x _ y _ ↦
      mem_annihilator_iff.mpr fun z ↦ ⟨hmul3 x y z, (mul_comm z (x * y)).trans (hmul3 x y z)⟩
  refine ⟨3, by omega, (lowerPower_eq_iSup K A (by omega)).trans <| eq_bot_iff.mpr <|
    iSup₂_le fun i hi ↦ ?_⟩
  simp only [Finset.mem_Ico] at hi; rw [mulSubmodule_le_iff]
  intro x hx y hy; rw [Submodule.mem_bot]
  rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
  · exact (mem_annihilator_iff.mp (hsq (lowerPower_two K A ▸ hy)) x).2
  · exact (mem_annihilator_iff.mp (hsq (lowerPower_two K A ▸ hx)) y).1
private def coordKer {K : Type u} [CommRing K] {n : ℕ}
    (μ : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K)) (i : Fin n) :
    Submodule K (BilinAlg μ) :=
  LinearMap.ker ((LinearMap.proj i).comp (ofBilinAlg μ).toLinearMap)
private theorem isNilpotent_of_two_step {K : Type u} [CommRing K] {A : Type*}
    [NonUnitalNonAssocCommRing A] [Module K A] (S₁ S₂ : Submodule K A)
    (hsq : squareSubmodule K A ≤ S₁) (hm : ∀ u ∈ S₁, ∀ v : A, u * v ∈ S₂)
    (h22 : ∀ x ∈ S₁, ∀ y ∈ S₁, x * y = 0) (h3 : ∀ x ∈ S₂, ∀ y : A, x * y = 0) :
    NonAssocAlgebra.IsNilpotent K A := by
  have hp2 : lowerPower K A 2 ≤ S₁ := (lowerPower_two K A).symm ▸ hsq
  have hp3 : lowerPower K A 3 ≤ S₂ := by
    refine (lowerPower_eq_iSup K A (by omega)).trans_le (iSup₂_le fun i hi ↦ ?_)
    simp only [Finset.mem_Ico] at hi; rw [mulSubmodule_le_iff]; intro x hx y hy
    rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
    · rw [mul_comm]; exact hm y (hp2 hy) x
    · exact hm x (hp2 hx) y
  refine ⟨4, by omega, (lowerPower_eq_iSup K A (by omega)).trans <| eq_bot_iff.mpr <|
    iSup₂_le fun i hi ↦ ?_⟩
  simp only [Finset.mem_Ico] at hi; rw [mulSubmodule_le_iff]
  intro x hx y hy; rw [Submodule.mem_bot]
  rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl
  · rw [mul_comm]; exact h3 y (hp3 hy) x
  · exact h22 x (hp2 hx) y (hp2 hy)
  · exact h3 x (hp3 hx) y
private theorem annihilator_eq_top_of_mul_eq_zero {K : Type u} [CommRing K] {A : Type*}
    [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (hmul : ∀ x y : A, x * y = 0) : annihilator K A = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ mem_annihilator_iff.mpr fun y ↦ ⟨hmul x y, hmul y x⟩
private theorem squareSubmodule_eq_bot_of_mul_eq_zero {K : Type u} [CommRing K] {A : Type*}
    [NonUnitalNonAssocCommRing A] [Module K A] (hmul : ∀ x y : A, x * y = 0) :
    squareSubmodule K A = ⊥ :=
  eq_bot_iff.mpr <| (squareSubmodule_def K A).symm ▸
    mulSubmodule_le_iff.mpr fun x _ y _ ↦ (Submodule.mem_bot K).mpr (hmul x y)
private theorem annihilator_eq_span_singleton {K : Type u} [CommRing K] {A : Type*}
    [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (z : A) (hleft : ∀ x : A, (∀ y : A, x * y = 0) → x ∈ Submodule.span K {z})
    (hright : ∀ y : A, z * y = 0) : annihilator K A = Submodule.span K {z} := by
  ext x; rw [mem_annihilator_iff]
  refine ⟨fun hx ↦ hleft x fun y ↦ (hx y).1, fun hx y ↦ ?_⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
  have hrz : (r • z) * y = 0 := by rw [smul_mul_assoc, hright y, smul_zero]
  exact ⟨hrz, (mul_comm y (r • z)).trans hrz⟩
private theorem annihilator_fin3_2 {K : Type u} [CommRing K] {A : Type*}
    [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis (Fin 3) K A)
    (h01 : ∀ x : A, (∀ y : A, x * y = 0) → b.repr x 0 = 0 ∧ b.repr x 1 = 0)
    (h2 : ∀ y : A, b 2 * y = 0) : annihilator K A = Submodule.span K {b 2} :=
  annihilator_eq_span_singleton (b 2) (fun x hx ↦ Submodule.mem_span_singleton.mpr
    ⟨b.repr x 2, b.ext_elem fun i ↦ by have ⟨h0, h1⟩ := h01 x hx; fin_cases i <;> simp [h0, h1]⟩)
    h2
private theorem squareSubmodule_eq_span_singleton {K : Type u} [CommRing K] {A : Type*}
    [NonUnitalNonAssocCommRing A] [Module K A] (z : A)
    (hmem : ∀ x y : A, x * y ∈ Submodule.span K {z}) (hgen : ∃ a b : A, a * b = z) :
    squareSubmodule K A = Submodule.span K {z} :=
  le_antisymm ((squareSubmodule_def K A).symm ▸ mulSubmodule_le_iff.mpr fun x _ y _ ↦ hmem x y)
    (by rcases hgen with ⟨a, b, rfl⟩
        exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mul_mem_squareSubmodule a b)))
private theorem squareSubmodule_eq_span_pair {K : Type u} [CommRing K] {A : Type*}
    [NonUnitalNonAssocCommRing A] [Module K A] (z₁ z₂ : A)
    (hmem : ∀ x y : A, x * y ∈ Submodule.span K {z₁, z₂})
    (hg1 : ∃ a b : A, a * b = z₁) (hg2 : ∃ a b : A, a * b = z₂) :
    squareSubmodule K A = Submodule.span K {z₁, z₂} :=
  le_antisymm ((squareSubmodule_def K A).symm ▸ mulSubmodule_le_iff.mpr fun x _ y _ ↦ hmem x y)
    (Submodule.span_le.mpr fun z hz ↦ by
      rcases hz with rfl | rfl
      · rcases hg1 with ⟨a, b, rfl⟩; exact mul_mem_squareSubmodule a b
      · rcases hg2 with ⟨a, b, rfl⟩; exact mul_mem_squareSubmodule a b)
private theorem finrank_span_basis_pair {K : Type u} [Field K] {ι M : Type*}
    [AddCommGroup M] [Module K M] (b : Module.Basis ι K M) {i j : ι} (hij : i ≠ j) :
    Module.finrank K (Submodule.span K {b i, b j}) = 2 := by
  have hinj : Function.Injective ![i, j] := fun a c hac ↦ by
    fin_cases a <;> fin_cases c <;> simp_all [hij.symm]
  have hr : Set.range (b ∘ ![i, j]) = {b i, b j} := by
    ext x; simp [Fin.exists_fin_two]; tauto
  rw [← hr, finrank_span_eq_card (b.linearIndependent.comp _ hinj), Fintype.card_fin]
private theorem hasCentralComponent_of_notMem {K : Type u} [Field K] {A : Type*}
    [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    {z : A} (hz1 : z ∈ annihilator K A) (hz2 : z ∉ squareSubmodule K A) :
    HasCentralComponent K A :=
  hasCentralComponent_iff_not_annihilator_le_squareSubmodule.mpr fun h ↦ hz2 (h hz1)
private theorem hasCentralComponent_of_mul_eq_zero {K : Type u} [Field K] {n : ℕ} {A : Type*}
    [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis (Fin (n + 1)) K A) (hmul : ∀ x y : A, x * y = 0) :
    HasCentralComponent K A :=
  hasCentralComponent_of_notMem (z := b 0)
    (by rw [annihilator_eq_top_of_mul_eq_zero hmul]; exact Submodule.mem_top)
    (by rw [squareSubmodule_eq_bot_of_mul_eq_zero hmul, Submodule.mem_bot]; exact b.ne_zero 0)
private theorem not_hasCentralComponent_of_le {K : Type u} [Field K] {A : Type*}
    [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (hle : annihilator K A ≤ squareSubmodule K A) : ¬ HasCentralComponent K A :=
  hasCentralComponent_iff_not_annihilator_le_squareSubmodule.not.mpr (not_not.mpr hle)
end Helpers

/-! ### Dimension 1: `J11` -/

/-- Bilinear multiplication map on `Fin 1 → K` for `J11 K` (identically `0`). -/
def j11Mul (K : Type u) [CommRing K] : (Fin 1 → K) →ₗ[K] (Fin 1 → K) →ₗ[K] (Fin 1 → K) := 0
@[simp] theorem j11Mul_apply_0 {K : Type u} [CommRing K] (x y : Fin 1 → K) :
    j11Mul K x y 0 = 0 := by rfl
theorem j11Mul_symm (K : Type u) [CommRing K] (x y : Fin 1 → K) :
    j11Mul K x y = j11Mul K y x := by rfl
/-- The unique 1-dimensional nilpotent Jordan algebra `J11 K` (`a^2 = 0`). -/
abbrev J11 (K : Type u) [CommRing K] : Type u := BilinAlg (j11Mul K)
/-- Commutative non-unital non-associative ring instance on `J11 K`. -/
instance instNonUnitalNonAssocCommRingJ11 (K : Type u) [CommRing K] :
    NonUnitalNonAssocCommRing (J11 K) := bilinAlgCommRingOfSymm (j11Mul_symm K)
@[simp] theorem j11_mul_eq_zero {K : Type u} [CommRing K] (x y : J11 K) : x * y = 0 :=
  bilinAlg_ext_fin fun i ↦ by fin_cases i; simp
/-- `J11 K` is associative. -/
theorem mul_assoc_J11 {K : Type u} [CommRing K] (x y z : J11 K) :
    (x * y) * z = x * (y * z) := by simp
/-- Commutative Jordan algebra instance on `J11 K`. -/
instance instIsCommJordanJ11 (K : Type u) [CommRing K] : IsCommJordan (J11 K) :=
  isCommJordan_of_assoc (j11Mul_symm K) mul_assoc_J11
/-- `J11 K` is finite-dimensional over `K`. -/
instance instModuleFiniteJ11 (K : Type u) [CommRing K] : Module.Finite K (J11 K) :=
  Module.Finite.equiv (toBilinAlg (j11Mul K))
/-- Standard `K`-basis of `J11 K`. -/
noncomputable def j11Basis (K : Type u) [CommRing K] : Module.Basis (Fin 1) K (J11 K) :=
  finBasisOfBilinAlg (j11Mul K)
@[simp] theorem j11Basis_val {K : Type u} [CommRing K] (i : Fin 1) :
    (j11Basis K i).val = Pi.single i 1 := finBasisOfBilinAlg_val _ i
@[simp] theorem j11Basis_repr {K : Type u} [CommRing K] (x : J11 K) (i : Fin 1) :
    (j11Basis K).repr x i = x.val i := finBasisOfBilinAlg_repr _ x i
/-- `Module.finrank K (J11 K) = 1`. -/
theorem finrank_J11 (K : Type u) [CommRing K] [StrongRankCondition K] :
    Module.finrank K (J11 K) = 1 := finrank_of_basis (j11Basis K)
/-- `J11 K` is nilpotent. -/
theorem isNilpotent_J11 (K : Type u) [CommRing K] : NonAssocAlgebra.IsNilpotent K (J11 K) :=
  isNilpotent_of_mul_eq_zero j11_mul_eq_zero
/-- `Z(J11 K) = ⊤`. -/
theorem annihilator_J11 (K : Type u) [CommRing K] : annihilator K (J11 K) = ⊤ :=
  annihilator_eq_top_of_mul_eq_zero j11_mul_eq_zero
/-- `dim Z(J11 K) = 1`. -/
theorem finrank_annihilator_J11 (K : Type u) [Field K] :
    Module.finrank K (annihilator K (J11 K)) = 1 := by
  rw [annihilator_J11, finrank_top, finrank_J11]
/-- `(J11 K)^2 = ⊥`. -/
theorem squareSubmodule_J11 (K : Type u) [CommRing K] : squareSubmodule K (J11 K) = ⊥ :=
  squareSubmodule_eq_bot_of_mul_eq_zero j11_mul_eq_zero
/-- `dim (J11 K)^2 = 0`. -/
theorem finrank_squareSubmodule_J11 (K : Type u) [Field K] :
    Module.finrank K (squareSubmodule K (J11 K)) = 0 := by rw [squareSubmodule_J11, finrank_bot]
/-- `J11 K` has a nonzero central component. -/
theorem hasCentralComponent_J11 (K : Type u) [Field K] : HasCentralComponent K (J11 K) :=
  hasCentralComponent_of_mul_eq_zero (j11Basis K) j11_mul_eq_zero
/-- Canonical algebra isomorphism `J11 K ≃ₙₐ[K] CommJordan.Abelian K`. -/
def j11EquivAbelian (K : Type u) [CommRing K] : J11 K ≃ₙₐ[K] Abelian K where
  toFun x := ⟨x.val 0⟩; invFun a := ⟨fun _ ↦ a.val⟩
  left_inv x := bilinAlg_ext_fin fun i ↦ by fin_cases i; rfl
  right_inv _ := rfl; map_mul' _ _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp] theorem j11EquivAbelian_apply_val {K : Type u} [CommRing K] (x : J11 K) :
    (j11EquivAbelian K x).val = x.val 0 := by rfl
@[simp] theorem j11EquivAbelian_symm_val {K : Type u} [CommRing K]
    (a : Abelian K) (i : Fin 1) : ((j11EquivAbelian K).symm a).val i = a.val := by rfl

/-! ### Dimension 2: `J21` and `J22` -/

/-- Bilinear multiplication map on `Fin 2 → K` for `J21 K` (identically `0`). -/
def j21Mul (K : Type u) [CommRing K] : (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] (Fin 2 → K) := 0
@[simp] theorem j21Mul_apply_0 {K : Type u} [CommRing K] (x y : Fin 2 → K) :
    j21Mul K x y 0 = 0 := by rfl
@[simp] theorem j21Mul_apply_1 {K : Type u} [CommRing K] (x y : Fin 2 → K) :
    j21Mul K x y 1 = 0 := by rfl
theorem j21Mul_symm (K : Type u) [CommRing K] (x y : Fin 2 → K) :
    j21Mul K x y = j21Mul K y x := by rfl
/-- The 2-dimensional abelian nilpotent Jordan algebra `J21 K = J11 K ⊕ J11 K`. -/
abbrev J21 (K : Type u) [CommRing K] : Type u := BilinAlg (j21Mul K)
/-- Commutative non-unital non-associative ring instance on `J21 K`. -/
instance instNonUnitalNonAssocCommRingJ21 (K : Type u) [CommRing K] :
    NonUnitalNonAssocCommRing (J21 K) := bilinAlgCommRingOfSymm (j21Mul_symm K)
@[simp] theorem j21_mul_eq_zero {K : Type u} [CommRing K] (x y : J21 K) : x * y = 0 :=
  bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp
/-- `J21 K` is associative. -/
theorem mul_assoc_J21 {K : Type u} [CommRing K] (x y z : J21 K) :
    (x * y) * z = x * (y * z) := by simp
/-- Commutative Jordan algebra instance on `J21 K`. -/
instance instIsCommJordanJ21 (K : Type u) [CommRing K] : IsCommJordan (J21 K) :=
  isCommJordan_of_assoc (j21Mul_symm K) mul_assoc_J21
/-- `J21 K` is finite-dimensional over `K`. -/
instance instModuleFiniteJ21 (K : Type u) [CommRing K] : Module.Finite K (J21 K) :=
  Module.Finite.equiv (toBilinAlg (j21Mul K))
/-- Standard `K`-basis of `J21 K`. -/
noncomputable def j21Basis (K : Type u) [CommRing K] : Module.Basis (Fin 2) K (J21 K) :=
  finBasisOfBilinAlg (j21Mul K)
@[simp] theorem j21Basis_val {K : Type u} [CommRing K] (i : Fin 2) :
    (j21Basis K i).val = Pi.single i 1 := finBasisOfBilinAlg_val _ i
@[simp] theorem j21Basis_repr {K : Type u} [CommRing K] (x : J21 K) (i : Fin 2) :
    (j21Basis K).repr x i = x.val i := finBasisOfBilinAlg_repr _ x i
/-- `Module.finrank K (J21 K) = 2`. -/
theorem finrank_J21 (K : Type u) [CommRing K] [StrongRankCondition K] :
    Module.finrank K (J21 K) = 2 := finrank_of_basis (j21Basis K)
/-- `J21 K` is nilpotent. -/
theorem isNilpotent_J21 (K : Type u) [CommRing K] : NonAssocAlgebra.IsNilpotent K (J21 K) :=
  isNilpotent_of_mul_eq_zero j21_mul_eq_zero
/-- `Z(J21 K) = ⊤`. -/
theorem annihilator_J21 (K : Type u) [CommRing K] : annihilator K (J21 K) = ⊤ :=
  annihilator_eq_top_of_mul_eq_zero j21_mul_eq_zero
/-- `dim Z(J21 K) = 2`. -/
theorem finrank_annihilator_J21 (K : Type u) [Field K] :
    Module.finrank K (annihilator K (J21 K)) = 2 := by
  rw [annihilator_J21, finrank_top, finrank_J21]
/-- `(J21 K)^2 = ⊥`. -/
theorem squareSubmodule_J21 (K : Type u) [CommRing K] : squareSubmodule K (J21 K) = ⊥ :=
  squareSubmodule_eq_bot_of_mul_eq_zero j21_mul_eq_zero
/-- `dim (J21 K)^2 = 0`. -/
theorem finrank_squareSubmodule_J21 (K : Type u) [Field K] :
    Module.finrank K (squareSubmodule K (J21 K)) = 0 := by rw [squareSubmodule_J21, finrank_bot]
/-- `J21 K` has a nonzero central component. -/
theorem hasCentralComponent_J21 (K : Type u) [Field K] : HasCentralComponent K (J21 K) :=
  hasCentralComponent_of_mul_eq_zero (j21Basis K) j21_mul_eq_zero
/-- Direct-product isomorphism `J21 K ≃ₙₐ[K] CommJordan.ProdAlg (J11 K) (CommJordan.Abelian K)`. -/
def j21EquivProdAlg (K : Type u) [CommRing K] : J21 K ≃ₙₐ[K] ProdAlg (J11 K) (Abelian K) where
  toFun x := ⟨⟨fun _ ↦ x.val 0⟩, ⟨x.val 1⟩⟩; invFun p := ⟨![p.fst.val 0, p.snd.val]⟩
  left_inv x := bilinAlg_ext_fin fun i ↦ by fin_cases i <;> rfl
  right_inv _ := ProdAlg.ext (bilinAlg_ext_fin fun i ↦ by fin_cases i; rfl) rfl
  map_mul' _ _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp] theorem j21EquivProdAlg_fst_val {K : Type u} [CommRing K] (x : J21 K) (i : Fin 1) :
    (j21EquivProdAlg K x).fst.val i = x.val 0 := by rfl
@[simp] theorem j21EquivProdAlg_snd_val {K : Type u} [CommRing K] (x : J21 K) :
    (j21EquivProdAlg K x).snd.val = x.val 1 := by rfl
@[simp] theorem j21EquivProdAlg_symm_val_0 {K : Type u} [CommRing K]
    (p : ProdAlg (J11 K) (Abelian K)) : ((j21EquivProdAlg K).symm p).val 0 = p.fst.val 0 := by rfl
@[simp] theorem j21EquivProdAlg_symm_val_1 {K : Type u} [CommRing K]
    (p : ProdAlg (J11 K) (Abelian K)) : ((j21EquivProdAlg K).symm p).val 1 = p.snd.val := by rfl

/-- Bilinear multiplication map on `Fin 2 → K` for `J22 K` (`a^2 = b`). -/
def j22Mul (K : Type u) [CommRing K] : (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] (Fin 2 → K) :=
  singleBilin 1 (bilCoord K 0 0)
@[simp] theorem j22Mul_apply_0 {K : Type u} [CommRing K] (x y : Fin 2 → K) :
    j22Mul K x y 0 = 0 := by simp [j22Mul, singleBilin, bilCoord]
@[simp] theorem j22Mul_apply_1 {K : Type u} [CommRing K] (x y : Fin 2 → K) :
    j22Mul K x y 1 = x 0 * y 0 := by simp [j22Mul, singleBilin, bilCoord]
theorem j22Mul_symm (K : Type u) [CommRing K] (x y : Fin 2 → K) :
    j22Mul K x y = j22Mul K y x := by ext i; fin_cases i <;> simp [mul_comm]
/-- The 2-dimensional non-abelian nilpotent Jordan algebra `J22 K` (`a^2 = b`). -/
abbrev J22 (K : Type u) [CommRing K] : Type u := BilinAlg (j22Mul K)
/-- Commutative non-unital non-associative ring instance on `J22 K`. -/
instance instNonUnitalNonAssocCommRingJ22 (K : Type u) [CommRing K] :
    NonUnitalNonAssocCommRing (J22 K) := bilinAlgCommRingOfSymm (j22Mul_symm K)
/-- `J22 K` is associative. -/
theorem mul_assoc_J22 {K : Type u} [CommRing K] (x y z : J22 K) : (x * y) * z = x * (y * z) :=
  bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp
/-- Commutative Jordan algebra instance on `J22 K`. -/
instance instIsCommJordanJ22 (K : Type u) [CommRing K] : IsCommJordan (J22 K) :=
  isCommJordan_of_assoc (j22Mul_symm K) mul_assoc_J22
/-- `J22 K` is finite-dimensional over `K`. -/
instance instModuleFiniteJ22 (K : Type u) [CommRing K] : Module.Finite K (J22 K) :=
  Module.Finite.equiv (toBilinAlg (j22Mul K))
/-- Standard `K`-basis of `J22 K`. -/
noncomputable def j22Basis (K : Type u) [CommRing K] : Module.Basis (Fin 2) K (J22 K) :=
  finBasisOfBilinAlg (j22Mul K)
@[simp] theorem j22Basis_val {K : Type u} [CommRing K] (i : Fin 2) :
    (j22Basis K i).val = Pi.single i 1 := finBasisOfBilinAlg_val _ i
@[simp] theorem j22Basis_repr {K : Type u} [CommRing K] (x : J22 K) (i : Fin 2) :
    (j22Basis K).repr x i = x.val i := finBasisOfBilinAlg_repr _ x i
/-- `Module.finrank K (J22 K) = 2`. -/
theorem finrank_J22 (K : Type u) [CommRing K] [StrongRankCondition K] :
    Module.finrank K (J22 K) = 2 := finrank_of_basis (j22Basis K)
/-- `J22 K` is nilpotent. -/
theorem isNilpotent_J22 (K : Type u) [CommRing K] : NonAssocAlgebra.IsNilpotent K (J22 K) :=
  isNilpotent_of_mul_mul_eq_zero fun x y z ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp
/-- `Z(J22 K) = span K {b}`. -/
theorem annihilator_J22 (K : Type u) [CommRing K] :
    annihilator K (J22 K) = Submodule.span K {j22Basis K 1} :=
  annihilator_eq_span_singleton (j22Basis K 1)
    (fun x hx ↦ Submodule.mem_span_singleton.mpr ⟨x.val 1, by
      have h0 : x.val 0 = 0 := by simpa using congrArg (fun u : J22 K ↦ u.val 1) (hx (j22Basis K 0))
      exact bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp [h0]⟩)
    (fun _ ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp)
/-- `dim Z(J22 K) = 1`. -/
theorem finrank_annihilator_J22 (K : Type u) [Field K] :
    Module.finrank K (annihilator K (J22 K)) = 1 := by
  rw [annihilator_J22, finrank_span_singleton ((j22Basis K).ne_zero 1)]
/-- `(J22 K)^2 = span K {b}`. -/
theorem squareSubmodule_J22 (K : Type u) [CommRing K] :
    squareSubmodule K (J22 K) = Submodule.span K {j22Basis K 1} :=
  squareSubmodule_eq_span_singleton (j22Basis K 1) (fun x y ↦ Submodule.mem_span_singleton.mpr
    ⟨x.val 0 * y.val 0, bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp⟩)
    ⟨j22Basis K 0, j22Basis K 0, bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp⟩
/-- `dim (J22 K)^2 = 1`. -/
theorem finrank_squareSubmodule_J22 (K : Type u) [Field K] :
    Module.finrank K (squareSubmodule K (J22 K)) = 1 := by
  rw [squareSubmodule_J22, finrank_span_singleton ((j22Basis K).ne_zero 1)]
/-- `J22 K` has no nonzero central component. -/
theorem not_hasCentralComponent_J22 (K : Type u) [Field K] : ¬ HasCentralComponent K (J22 K) :=
  not_hasCentralComponent_of_le (by rw [annihilator_J22, squareSubmodule_J22])

/-! ### Dimension 3: `J31`, `J32`, `J33`, `J33Alt`, and `J34` -/

/-- Bilinear multiplication map on `Fin 3 → K` for `J31 K` (identically `0`). -/
def j31Mul (K : Type u) [CommRing K] : (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) := 0
@[simp] theorem j31Mul_apply_0 {K : Type u} [CommRing K] (x y : Fin 3 → K) :
    j31Mul K x y 0 = 0 := by rfl
@[simp] theorem j31Mul_apply_1 {K : Type u} [CommRing K] (x y : Fin 3 → K) :
    j31Mul K x y 1 = 0 := by rfl
@[simp] theorem j31Mul_apply_2 {K : Type u} [CommRing K] (x y : Fin 3 → K) :
    j31Mul K x y 2 = 0 := by rfl
theorem j31Mul_symm (K : Type u) [CommRing K] (x y : Fin 3 → K) :
    j31Mul K x y = j31Mul K y x := by rfl
/-- The 3-dimensional abelian nilpotent Jordan algebra `J31 K = J21 K ⊕ J11 K`. -/
abbrev J31 (K : Type u) [CommRing K] : Type u := BilinAlg (j31Mul K)
/-- Commutative non-unital non-associative ring instance on `J31 K`. -/
instance instNonUnitalNonAssocCommRingJ31 (K : Type u) [CommRing K] :
    NonUnitalNonAssocCommRing (J31 K) := bilinAlgCommRingOfSymm (j31Mul_symm K)
@[simp] theorem j31_mul_eq_zero {K : Type u} [CommRing K] (x y : J31 K) : x * y = 0 :=
  bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp
/-- `J31 K` is associative. -/
theorem mul_assoc_J31 {K : Type u} [CommRing K] (x y z : J31 K) :
    (x * y) * z = x * (y * z) := by simp
/-- Commutative Jordan algebra instance on `J31 K`. -/
instance instIsCommJordanJ31 (K : Type u) [CommRing K] : IsCommJordan (J31 K) :=
  isCommJordan_of_assoc (j31Mul_symm K) mul_assoc_J31
/-- `J31 K` is finite-dimensional over `K`. -/
instance instModuleFiniteJ31 (K : Type u) [CommRing K] : Module.Finite K (J31 K) :=
  Module.Finite.equiv (toBilinAlg (j31Mul K))
/-- Standard `K`-basis of `J31 K`. -/
noncomputable def j31Basis (K : Type u) [CommRing K] : Module.Basis (Fin 3) K (J31 K) :=
  finBasisOfBilinAlg (j31Mul K)
@[simp] theorem j31Basis_val {K : Type u} [CommRing K] (i : Fin 3) :
    (j31Basis K i).val = Pi.single i 1 := finBasisOfBilinAlg_val _ i
@[simp] theorem j31Basis_repr {K : Type u} [CommRing K] (x : J31 K) (i : Fin 3) :
    (j31Basis K).repr x i = x.val i := finBasisOfBilinAlg_repr _ x i
/-- `Module.finrank K (J31 K) = 3`. -/
theorem finrank_J31 (K : Type u) [CommRing K] [StrongRankCondition K] :
    Module.finrank K (J31 K) = 3 := finrank_of_basis (j31Basis K)
/-- `J31 K` is nilpotent. -/
theorem isNilpotent_J31 (K : Type u) [CommRing K] : NonAssocAlgebra.IsNilpotent K (J31 K) :=
  isNilpotent_of_mul_eq_zero j31_mul_eq_zero
/-- `Z(J31 K) = ⊤`. -/
theorem annihilator_J31 (K : Type u) [CommRing K] : annihilator K (J31 K) = ⊤ :=
  annihilator_eq_top_of_mul_eq_zero j31_mul_eq_zero
/-- `dim Z(J31 K) = 3`. -/
theorem finrank_annihilator_J31 (K : Type u) [Field K] :
    Module.finrank K (annihilator K (J31 K)) = 3 := by
  rw [annihilator_J31, finrank_top, finrank_J31]
/-- `(J31 K)^2 = ⊥`. -/
theorem squareSubmodule_J31 (K : Type u) [CommRing K] : squareSubmodule K (J31 K) = ⊥ :=
  squareSubmodule_eq_bot_of_mul_eq_zero j31_mul_eq_zero
/-- `dim (J31 K)^2 = 0`. -/
theorem finrank_squareSubmodule_J31 (K : Type u) [Field K] :
    Module.finrank K (squareSubmodule K (J31 K)) = 0 := by rw [squareSubmodule_J31, finrank_bot]
/-- `J31 K` has a nonzero central component. -/
theorem hasCentralComponent_J31 (K : Type u) [Field K] : HasCentralComponent K (J31 K) :=
  hasCentralComponent_of_mul_eq_zero (j31Basis K) j31_mul_eq_zero
/-- Direct-product isomorphism `J31 K ≃ₙₐ[K] CommJordan.ProdAlg (J21 K) (CommJordan.Abelian K)`. -/
def j31EquivProdAlg (K : Type u) [CommRing K] : J31 K ≃ₙₐ[K] ProdAlg (J21 K) (Abelian K) where
  toFun x := ⟨⟨fun i ↦ x.val i.castSucc⟩, ⟨x.val 2⟩⟩
  invFun p := ⟨![p.fst.val 0, p.fst.val 1, p.snd.val]⟩
  left_inv x := bilinAlg_ext_fin fun i ↦ by fin_cases i <;> rfl
  right_inv _ := ProdAlg.ext (bilinAlg_ext_fin fun i ↦ by fin_cases i <;> rfl) rfl
  map_mul' _ _ := ProdAlg.ext (bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp) rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp] theorem j31EquivProdAlg_fst_val {K : Type u} [CommRing K] (x : J31 K) (i : Fin 2) :
    (j31EquivProdAlg K x).fst.val i = x.val i.castSucc := by rfl
@[simp] theorem j31EquivProdAlg_snd_val {K : Type u} [CommRing K] (x : J31 K) :
    (j31EquivProdAlg K x).snd.val = x.val 2 := by rfl
@[simp] theorem j31EquivProdAlg_symm_val_0 {K : Type u} [CommRing K]
    (p : ProdAlg (J21 K) (Abelian K)) : ((j31EquivProdAlg K).symm p).val 0 = p.fst.val 0 := by rfl
@[simp] theorem j31EquivProdAlg_symm_val_1 {K : Type u} [CommRing K]
    (p : ProdAlg (J21 K) (Abelian K)) : ((j31EquivProdAlg K).symm p).val 1 = p.fst.val 1 := by rfl
@[simp] theorem j31EquivProdAlg_symm_val_2 {K : Type u} [CommRing K]
    (p : ProdAlg (J21 K) (Abelian K)) : ((j31EquivProdAlg K).symm p).val 2 = p.snd.val := by rfl

/-- Bilinear multiplication map on `Fin 3 → K` for `J32 K` (`a^2 = b`). -/
def j32Mul (K : Type u) [CommRing K] : (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  singleBilin 1 (bilCoord K 0 0)
@[simp] theorem j32Mul_apply_0 {K : Type u} [CommRing K] (x y : Fin 3 → K) :
    j32Mul K x y 0 = 0 := by simp [j32Mul, singleBilin, bilCoord]
@[simp] theorem j32Mul_apply_1 {K : Type u} [CommRing K] (x y : Fin 3 → K) :
    j32Mul K x y 1 = x 0 * y 0 := by simp [j32Mul, singleBilin, bilCoord]
@[simp] theorem j32Mul_apply_2 {K : Type u} [CommRing K] (x y : Fin 3 → K) :
    j32Mul K x y 2 = 0 := by simp [j32Mul, singleBilin, bilCoord]
theorem j32Mul_symm (K : Type u) [CommRing K] (x y : Fin 3 → K) :
    j32Mul K x y = j32Mul K y x := by ext i; fin_cases i <;> simp [mul_comm]
/-- The 3-dimensional nilpotent Jordan algebra `J32 K = J22 K ⊕ J11 K` (`a^2 = b`). -/
abbrev J32 (K : Type u) [CommRing K] : Type u := BilinAlg (j32Mul K)
/-- Commutative non-unital non-associative ring instance on `J32 K`. -/
instance instNonUnitalNonAssocCommRingJ32 (K : Type u) [CommRing K] :
    NonUnitalNonAssocCommRing (J32 K) := bilinAlgCommRingOfSymm (j32Mul_symm K)
/-- `J32 K` is associative. -/
theorem mul_assoc_J32 {K : Type u} [CommRing K] (x y z : J32 K) : (x * y) * z = x * (y * z) :=
  bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp
/-- Commutative Jordan algebra instance on `J32 K`. -/
instance instIsCommJordanJ32 (K : Type u) [CommRing K] : IsCommJordan (J32 K) :=
  isCommJordan_of_assoc (j32Mul_symm K) mul_assoc_J32
/-- `J32 K` is finite-dimensional over `K`. -/
instance instModuleFiniteJ32 (K : Type u) [CommRing K] : Module.Finite K (J32 K) :=
  Module.Finite.equiv (toBilinAlg (j32Mul K))
/-- Standard `K`-basis of `J32 K`. -/
noncomputable def j32Basis (K : Type u) [CommRing K] : Module.Basis (Fin 3) K (J32 K) :=
  finBasisOfBilinAlg (j32Mul K)
@[simp] theorem j32Basis_val {K : Type u} [CommRing K] (i : Fin 3) :
    (j32Basis K i).val = Pi.single i 1 := finBasisOfBilinAlg_val _ i
@[simp] theorem j32Basis_repr {K : Type u} [CommRing K] (x : J32 K) (i : Fin 3) :
    (j32Basis K).repr x i = x.val i := finBasisOfBilinAlg_repr _ x i
/-- `Module.finrank K (J32 K) = 3`. -/
theorem finrank_J32 (K : Type u) [CommRing K] [StrongRankCondition K] :
    Module.finrank K (J32 K) = 3 := finrank_of_basis (j32Basis K)
/-- `J32 K` is nilpotent. -/
theorem isNilpotent_J32 (K : Type u) [CommRing K] : NonAssocAlgebra.IsNilpotent K (J32 K) :=
  isNilpotent_of_mul_mul_eq_zero fun x y z ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp
/-- `Z(J32 K) = span K {b, c}`. -/
theorem annihilator_J32 (K : Type u) [CommRing K] :
    annihilator K (J32 K) = Submodule.span K {j32Basis K 1, j32Basis K 2} := by
  ext x; rw [NonAssocAlgebra.mem_annihilator_iff, Submodule.mem_span_pair]
  refine ⟨fun hx ↦ ?_, fun ⟨r, s, hr⟩ y ↦ ?_⟩
  · have h0 : x.val 0 = 0 := by simpa using congrArg (fun u : J32 K ↦ u.val 1) (hx (j32Basis K 0)).1
    exact ⟨x.val 1, x.val 2, bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp [h0]⟩
  · subst hr; exact ⟨bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp,
      bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp⟩
/-- `dim Z(J32 K) = 2`. -/
theorem finrank_annihilator_J32 (K : Type u) [Field K] :
    Module.finrank K (annihilator K (J32 K)) = 2 := by
  rw [annihilator_J32, finrank_span_basis_pair (j32Basis K) (by decide)]
/-- `(J32 K)^2 = span K {b}`. -/
theorem squareSubmodule_J32 (K : Type u) [CommRing K] :
    squareSubmodule K (J32 K) = Submodule.span K {j32Basis K 1} :=
  squareSubmodule_eq_span_singleton (j32Basis K 1) (fun x y ↦ Submodule.mem_span_singleton.mpr
    ⟨x.val 0 * y.val 0, bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp⟩)
    ⟨j32Basis K 0, j32Basis K 0, bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp⟩
/-- `dim (J32 K)^2 = 1`. -/
theorem finrank_squareSubmodule_J32 (K : Type u) [Field K] :
    Module.finrank K (squareSubmodule K (J32 K)) = 1 := by
  rw [squareSubmodule_J32, finrank_span_singleton ((j32Basis K).ne_zero 1)]
/-- `J32 K` has a nonzero central component. -/
theorem hasCentralComponent_J32 (K : Type u) [Field K] : HasCentralComponent K (J32 K) :=
  hasCentralComponent_of_notMem (z := j32Basis K 2)
    (annihilator_J32 K ▸ Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    (by rw [squareSubmodule_J32, Submodule.mem_span_singleton]; rintro ⟨r, hr⟩
        simpa using congrArg (fun u : J32 K ↦ u.val 2) hr)
/-- Direct-product isomorphism `J32 K ≃ₙₐ[K] CommJordan.ProdAlg (J22 K) (CommJordan.Abelian K)`. -/
def j32EquivProdAlg (K : Type u) [CommRing K] : J32 K ≃ₙₐ[K] ProdAlg (J22 K) (Abelian K) where
  toFun x := ⟨⟨fun i ↦ x.val i.castSucc⟩, ⟨x.val 2⟩⟩
  invFun p := ⟨![p.fst.val 0, p.fst.val 1, p.snd.val]⟩
  left_inv x := bilinAlg_ext_fin fun i ↦ by fin_cases i <;> rfl
  right_inv _ := ProdAlg.ext (bilinAlg_ext_fin fun i ↦ by fin_cases i <;> rfl) rfl
  map_mul' _ _ := ProdAlg.ext (bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp) rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp] theorem j32EquivProdAlg_fst_val {K : Type u} [CommRing K] (x : J32 K) (i : Fin 2) :
    (j32EquivProdAlg K x).fst.val i = x.val i.castSucc := by rfl
@[simp] theorem j32EquivProdAlg_snd_val {K : Type u} [CommRing K] (x : J32 K) :
    (j32EquivProdAlg K x).snd.val = x.val 2 := by rfl
@[simp] theorem j32EquivProdAlg_symm_val_0 {K : Type u} [CommRing K]
    (p : ProdAlg (J22 K) (Abelian K)) : ((j32EquivProdAlg K).symm p).val 0 = p.fst.val 0 := by rfl
@[simp] theorem j32EquivProdAlg_symm_val_1 {K : Type u} [CommRing K]
    (p : ProdAlg (J22 K) (Abelian K)) : ((j32EquivProdAlg K).symm p).val 1 = p.fst.val 1 := by rfl
@[simp] theorem j32EquivProdAlg_symm_val_2 {K : Type u} [CommRing K]
    (p : ProdAlg (J22 K) (Abelian K)) : ((j32EquivProdAlg K).symm p).val 2 = p.snd.val := by rfl

/-- Bilinear multiplication map on `Fin 3 → K` for `J33 K α` (`a^2 = c`, `b^2 = α c`). -/
def j33Mul (K : Type u) [CommRing K] (α : K) :
    (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  singleBilin 2 (bilCoord K 0 0 + α • bilCoord K 1 1)
@[simp] theorem j33Mul_apply_0 {K : Type u} [CommRing K] (α : K) (x y : Fin 3 → K) :
    j33Mul K α x y 0 = 0 := by simp [j33Mul, singleBilin, bilCoord]
@[simp] theorem j33Mul_apply_1 {K : Type u} [CommRing K] (α : K) (x y : Fin 3 → K) :
    j33Mul K α x y 1 = 0 := by simp [j33Mul, singleBilin, bilCoord]
@[simp] theorem j33Mul_apply_2 {K : Type u} [CommRing K] (α : K) (x y : Fin 3 → K) :
    j33Mul K α x y 2 = x 0 * y 0 + α * (x 1 * y 1) := by simp [j33Mul, singleBilin, bilCoord]
theorem j33Mul_symm (K : Type u) [CommRing K] (α : K) (x y : Fin 3 → K) :
    j33Mul K α x y = j33Mul K α y x := by ext i; fin_cases i <;> simp; ring
/-- The 3-dimensional nilpotent Jordan algebra family `J33 K α` (`a^2 = c`, `b^2 = α c`). -/
abbrev J33 (K : Type u) [CommRing K] (α : K) : Type u := BilinAlg (j33Mul K α)
/-- Commutative non-unital non-associative ring instance on `J33 K α`. -/
instance instNonUnitalNonAssocCommRingJ33 (K : Type u) [CommRing K] (α : K) :
    NonUnitalNonAssocCommRing (J33 K α) := bilinAlgCommRingOfSymm (j33Mul_symm K α)
/-- `J33 K α` is associative. -/
theorem mul_assoc_J33 {K : Type u} [CommRing K] (α : K) (x y z : J33 K α) :
    (x * y) * z = x * (y * z) := bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp
/-- Commutative Jordan algebra instance on `J33 K α`. -/
instance instIsCommJordanJ33 (K : Type u) [CommRing K] (α : K) : IsCommJordan (J33 K α) :=
  isCommJordan_of_assoc (j33Mul_symm K α) (mul_assoc_J33 α)
/-- `J33 K α` is finite-dimensional over `K`. -/
instance instModuleFiniteJ33 (K : Type u) [CommRing K] (α : K) : Module.Finite K (J33 K α) :=
  Module.Finite.equiv (toBilinAlg (j33Mul K α))
/-- Standard `K`-basis of `J33 K α`. -/
noncomputable def j33Basis (K : Type u) [CommRing K] (α : K) : Module.Basis (Fin 3) K (J33 K α) :=
  finBasisOfBilinAlg (j33Mul K α)
@[simp] theorem j33Basis_val {K : Type u} [CommRing K] (α : K) (i : Fin 3) :
    (j33Basis K α i).val = Pi.single i 1 := finBasisOfBilinAlg_val _ i
@[simp] theorem j33Basis_repr {K : Type u} [CommRing K] (α : K) (x : J33 K α) (i : Fin 3) :
    (j33Basis K α).repr x i = x.val i := finBasisOfBilinAlg_repr _ x i
/-- `Module.finrank K (J33 K α) = 3`. -/
theorem finrank_J33 (K : Type u) [CommRing K] [StrongRankCondition K] (α : K) :
    Module.finrank K (J33 K α) = 3 := finrank_of_basis (j33Basis K α)
/-- `J33 K α` is nilpotent for every `α : K`. -/
theorem isNilpotent_J33 (K : Type u) [CommRing K] (α : K) :
    NonAssocAlgebra.IsNilpotent K (J33 K α) :=
  isNilpotent_of_mul_mul_eq_zero fun x y z ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp
/-- For `α ≠ 0`, `Z(J33 K α) = span K {c}`. -/
theorem annihilator_J33 (K : Type u) [Field K] {α : K} (hα : α ≠ 0) :
    annihilator K (J33 K α) = Submodule.span K {j33Basis K α 2} :=
  annihilator_fin3_2 (j33Basis K α)
    (fun _ hx ↦ ⟨by simpa using congrArg (fun u : J33 K α ↦ u.val 2) (hx (j33Basis K α 0)),
      by simpa [hα] using congrArg (fun u : J33 K α ↦ u.val 2) (hx (j33Basis K α 1))⟩)
    (fun _ ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp)
/-- For `α ≠ 0`, `dim Z(J33 K α) = 1`. -/
theorem finrank_annihilator_J33 (K : Type u) [Field K] {α : K} (hα : α ≠ 0) :
    Module.finrank K (annihilator K (J33 K α)) = 1 := by
  rw [annihilator_J33 K hα, finrank_span_singleton ((j33Basis K α).ne_zero 2)]
/-- For every `α : K`, `(J33 K α)^2 = span K {c}`. -/
theorem squareSubmodule_J33 (K : Type u) [CommRing K] (α : K) :
    squareSubmodule K (J33 K α) = Submodule.span K {j33Basis K α 2} :=
  squareSubmodule_eq_span_singleton (j33Basis K α 2) (fun x y ↦ Submodule.mem_span_singleton.mpr
    ⟨x.val 0 * y.val 0 + α * (x.val 1 * y.val 1), bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp⟩)
    ⟨j33Basis K α 0, j33Basis K α 0, bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp⟩
/-- For every `α : K`, `dim (J33 K α)^2 = 1`. -/
theorem finrank_squareSubmodule_J33 (K : Type u) [Field K] (α : K) :
    Module.finrank K (squareSubmodule K (J33 K α)) = 1 := by
  rw [squareSubmodule_J33, finrank_span_singleton ((j33Basis K α).ne_zero 2)]
/-- For `α ≠ 0`, `J33 K α` has no nonzero central component. -/
theorem not_hasCentralComponent_J33 (K : Type u) [Field K] {α : K} (hα : α ≠ 0) :
    ¬ HasCentralComponent K (J33 K α) :=
  not_hasCentralComponent_of_le (by rw [annihilator_J33 K hα, squareSubmodule_J33])
/-- At `α = 0`, `J33 K 0` splits off a nonzero central component spanned by `b`. -/
theorem hasCentralComponent_J33_zero (K : Type u) [Field K] : HasCentralComponent K (J33 K 0) :=
  hasCentralComponent_of_notMem (z := j33Basis K 0 1)
    (NonAssocAlgebra.mem_annihilator_iff.mpr fun _ ↦
      ⟨bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp,
       bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp⟩)
    (by rw [squareSubmodule_J33, Submodule.mem_span_singleton]; rintro ⟨r, hr⟩
        simpa using congrArg (fun u : J33 K 0 ↦ u.val 1) hr)

/-- Bilinear multiplication map on `Fin 3 → K` for `J33Alt K` (`a * b = c`). -/
def j33AltMul (K : Type u) [CommRing K] : (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  singleBilin 2 (bilCoord K 0 1 + bilCoord K 1 0)
@[simp] theorem j33AltMul_apply_0 {K : Type u} [CommRing K] (x y : Fin 3 → K) :
    j33AltMul K x y 0 = 0 := by simp [j33AltMul, singleBilin, bilCoord]
@[simp] theorem j33AltMul_apply_1 {K : Type u} [CommRing K] (x y : Fin 3 → K) :
    j33AltMul K x y 1 = 0 := by simp [j33AltMul, singleBilin, bilCoord]
@[simp] theorem j33AltMul_apply_2 {K : Type u} [CommRing K] (x y : Fin 3 → K) :
    j33AltMul K x y 2 = x 0 * y 1 + x 1 * y 0 := by simp [j33AltMul, singleBilin, bilCoord]
theorem j33AltMul_symm (K : Type u) [CommRing K] (x y : Fin 3 → K) :
    j33AltMul K x y = j33AltMul K y x := by ext i; fin_cases i <;> simp; ring
/-- The 3-dimensional nilpotent Jordan algebra `J33Alt K` (`a * b = c`). -/
abbrev J33Alt (K : Type u) [CommRing K] : Type u := BilinAlg (j33AltMul K)
/-- Commutative non-unital non-associative ring instance on `J33Alt K`. -/
instance instNonUnitalNonAssocCommRingJ33Alt (K : Type u) [CommRing K] :
    NonUnitalNonAssocCommRing (J33Alt K) := bilinAlgCommRingOfSymm (j33AltMul_symm K)
/-- `J33Alt K` is associative. -/
theorem mul_assoc_J33Alt {K : Type u} [CommRing K] (x y z : J33Alt K) :
    (x * y) * z = x * (y * z) := bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp
/-- Commutative Jordan algebra instance on `J33Alt K`. -/
instance instIsCommJordanJ33Alt (K : Type u) [CommRing K] : IsCommJordan (J33Alt K) :=
  isCommJordan_of_assoc (j33AltMul_symm K) mul_assoc_J33Alt
/-- `J33Alt K` is finite-dimensional over `K`. -/
instance instModuleFiniteJ33Alt (K : Type u) [CommRing K] : Module.Finite K (J33Alt K) :=
  Module.Finite.equiv (toBilinAlg (j33AltMul K))
/-- Standard `K`-basis of `J33Alt K`. -/
noncomputable def j33AltBasis (K : Type u) [CommRing K] : Module.Basis (Fin 3) K (J33Alt K) :=
  finBasisOfBilinAlg (j33AltMul K)
@[simp] theorem j33AltBasis_val {K : Type u} [CommRing K] (i : Fin 3) :
    (j33AltBasis K i).val = Pi.single i 1 := finBasisOfBilinAlg_val _ i
@[simp] theorem j33AltBasis_repr {K : Type u} [CommRing K] (x : J33Alt K) (i : Fin 3) :
    (j33AltBasis K).repr x i = x.val i := finBasisOfBilinAlg_repr _ x i
/-- `Module.finrank K (J33Alt K) = 3`. -/
theorem finrank_J33Alt (K : Type u) [CommRing K] [StrongRankCondition K] :
    Module.finrank K (J33Alt K) = 3 := finrank_of_basis (j33AltBasis K)
/-- `J33Alt K` is nilpotent. -/
theorem isNilpotent_J33Alt (K : Type u) [CommRing K] : NonAssocAlgebra.IsNilpotent K (J33Alt K) :=
  isNilpotent_of_mul_mul_eq_zero fun x y z ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp
/-- `Z(J33Alt K) = span K {c}`. -/
theorem annihilator_J33Alt (K : Type u) [CommRing K] :
    annihilator K (J33Alt K) = Submodule.span K {j33AltBasis K 2} :=
  annihilator_fin3_2 (j33AltBasis K)
    (fun _ hx ↦ ⟨by simpa using congrArg (fun u : J33Alt K ↦ u.val 2) (hx (j33AltBasis K 1)),
      by simpa using congrArg (fun u : J33Alt K ↦ u.val 2) (hx (j33AltBasis K 0))⟩)
    (fun _ ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp)
/-- `dim Z(J33Alt K) = 1`. -/
theorem finrank_annihilator_J33Alt (K : Type u) [Field K] :
    Module.finrank K (annihilator K (J33Alt K)) = 1 := by
  rw [annihilator_J33Alt, finrank_span_singleton ((j33AltBasis K).ne_zero 2)]
/-- `(J33Alt K)^2 = span K {c}`. -/
theorem squareSubmodule_J33Alt (K : Type u) [CommRing K] :
    squareSubmodule K (J33Alt K) = Submodule.span K {j33AltBasis K 2} :=
  squareSubmodule_eq_span_singleton (j33AltBasis K 2) (fun x y ↦ Submodule.mem_span_singleton.mpr
    ⟨x.val 0 * y.val 1 + x.val 1 * y.val 0, bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp⟩)
    ⟨j33AltBasis K 0, j33AltBasis K 1, bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp⟩
/-- `dim (J33Alt K)^2 = 1`. -/
theorem finrank_squareSubmodule_J33Alt (K : Type u) [Field K] :
    Module.finrank K (squareSubmodule K (J33Alt K)) = 1 := by
  rw [squareSubmodule_J33Alt, finrank_span_singleton ((j33AltBasis K).ne_zero 2)]
/-- `J33Alt K` has no nonzero central component. -/
theorem not_hasCentralComponent_J33Alt (K : Type u) [Field K] :
    ¬ HasCentralComponent K (J33Alt K) :=
  not_hasCentralComponent_of_le (by rw [annihilator_J33Alt, squareSubmodule_J33Alt])

/-- Bilinear multiplication map on `Fin 3 → K` for `J34 K` (`a^2 = b`, `a * b = c`). -/
def j34Mul (K : Type u) [CommRing K] : (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  singleBilin 1 (bilCoord K 0 0) + singleBilin 2 (bilCoord K 0 1 + bilCoord K 1 0)
@[simp] theorem j34Mul_apply_0 {K : Type u} [CommRing K] (x y : Fin 3 → K) :
    j34Mul K x y 0 = 0 := by simp [j34Mul, singleBilin, bilCoord]
@[simp] theorem j34Mul_apply_1 {K : Type u} [CommRing K] (x y : Fin 3 → K) :
    j34Mul K x y 1 = x 0 * y 0 := by simp [j34Mul, singleBilin, bilCoord]
@[simp] theorem j34Mul_apply_2 {K : Type u} [CommRing K] (x y : Fin 3 → K) :
    j34Mul K x y 2 = x 0 * y 1 + x 1 * y 0 := by simp [j34Mul, singleBilin, bilCoord]
theorem j34Mul_symm (K : Type u) [CommRing K] (x y : Fin 3 → K) :
    j34Mul K x y = j34Mul K y x := by ext i; fin_cases i <;> simp <;> ring
/-- The 3-dimensional nilpotent Jordan algebra `J34 K` (`a^2 = b`, `a * b = c`). -/
abbrev J34 (K : Type u) [CommRing K] : Type u := BilinAlg (j34Mul K)
/-- Commutative non-unital non-associative ring instance on `J34 K`. -/
instance instNonUnitalNonAssocCommRingJ34 (K : Type u) [CommRing K] :
    NonUnitalNonAssocCommRing (J34 K) := bilinAlgCommRingOfSymm (j34Mul_symm K)
/-- `J34 K` is associative. -/
theorem mul_assoc_J34 {K : Type u} [CommRing K] (x y z : J34 K) : (x * y) * z = x * (y * z) :=
  bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp; ring
/-- Commutative Jordan algebra instance on `J34 K`. -/
instance instIsCommJordanJ34 (K : Type u) [CommRing K] : IsCommJordan (J34 K) :=
  isCommJordan_of_assoc (j34Mul_symm K) mul_assoc_J34
/-- `J34 K` is finite-dimensional over `K`. -/
instance instModuleFiniteJ34 (K : Type u) [CommRing K] : Module.Finite K (J34 K) :=
  Module.Finite.equiv (toBilinAlg (j34Mul K))
/-- Standard `K`-basis of `J34 K`. -/
noncomputable def j34Basis (K : Type u) [CommRing K] : Module.Basis (Fin 3) K (J34 K) :=
  finBasisOfBilinAlg (j34Mul K)
@[simp] theorem j34Basis_val {K : Type u} [CommRing K] (i : Fin 3) :
    (j34Basis K i).val = Pi.single i 1 := finBasisOfBilinAlg_val _ i
@[simp] theorem j34Basis_repr {K : Type u} [CommRing K] (x : J34 K) (i : Fin 3) :
    (j34Basis K).repr x i = x.val i := finBasisOfBilinAlg_repr _ x i
/-- `Module.finrank K (J34 K) = 3`. -/
theorem finrank_J34 (K : Type u) [CommRing K] [StrongRankCondition K] :
    Module.finrank K (J34 K) = 3 := finrank_of_basis (j34Basis K)
/-- `J34 K` is nilpotent (of index 4). -/
theorem isNilpotent_J34 (K : Type u) [CommRing K] : NonAssocAlgebra.IsNilpotent K (J34 K) :=
  isNilpotent_of_two_step (coordKer (j34Mul K) 0) (coordKer (j34Mul K) 0 ⊓ coordKer (j34Mul K) 1)
    ((NonAssocAlgebra.squareSubmodule_def K (J34 K)).symm ▸
      NonAssocAlgebra.mulSubmodule_le_iff.mpr fun x _ y _ ↦ by simp [coordKer])
    (fun u hu v ↦ by have h0 : u.val 0 = 0 := hu; simp [coordKer, h0])
    (fun x hx y hy ↦ bilinAlg_ext_fin fun i ↦ by
      have h0 : x.val 0 = 0 := hx; have h1 : y.val 0 = 0 := hy; fin_cases i <;> simp [h0, h1])
    (fun x ⟨hx0, hx1⟩ y ↦ bilinAlg_ext_fin fun i ↦ by
      have h0 : x.val 0 = 0 := hx0; have h1 : x.val 1 = 0 := hx1; fin_cases i <;> simp [h0, h1])
/-- `Z(J34 K) = span K {c}`. -/
theorem annihilator_J34 (K : Type u) [CommRing K] :
    annihilator K (J34 K) = Submodule.span K {j34Basis K 2} :=
  annihilator_fin3_2 (j34Basis K)
    (fun x hx ↦ by
      have h0 : x.val 0 = 0 := by simpa using congrArg (fun u : J34 K ↦ u.val 1) (hx (j34Basis K 0))
      exact ⟨h0, by simpa [h0] using congrArg (fun u : J34 K ↦ u.val 2) (hx (j34Basis K 0))⟩)
    (fun _ ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp)
/-- `dim Z(J34 K) = 1`. -/
theorem finrank_annihilator_J34 (K : Type u) [Field K] :
    Module.finrank K (annihilator K (J34 K)) = 1 := by
  rw [annihilator_J34, finrank_span_singleton ((j34Basis K).ne_zero 2)]
/-- `(J34 K)^2 = span K {b, c}`. -/
theorem squareSubmodule_J34 (K : Type u) [CommRing K] :
    squareSubmodule K (J34 K) = Submodule.span K {j34Basis K 1, j34Basis K 2} :=
  squareSubmodule_eq_span_pair (j34Basis K 1) (j34Basis K 2)
    (fun x y ↦ Submodule.mem_span_pair.mpr ⟨x.val 0 * y.val 0,
      x.val 0 * y.val 1 + x.val 1 * y.val 0, bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp⟩)
    ⟨j34Basis K 0, j34Basis K 0, bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp⟩
    ⟨j34Basis K 0, j34Basis K 1, bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp⟩
/-- `dim (J34 K)^2 = 2`. -/
theorem finrank_squareSubmodule_J34 (K : Type u) [Field K] :
    Module.finrank K (squareSubmodule K (J34 K)) = 2 := by
  rw [squareSubmodule_J34, finrank_span_basis_pair (j34Basis K) (by decide)]
/-- `J34 K` has no nonzero central component. -/
theorem not_hasCentralComponent_J34 (K : Type u) [Field K] : ¬ HasCentralComponent K (J34 K) :=
  not_hasCentralComponent_of_le <| by
    rw [annihilator_J34, squareSubmodule_J34]; exact Submodule.span_mono (by simp)

end Papers.arxiv_1301_6349
