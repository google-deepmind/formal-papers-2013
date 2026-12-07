module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Hegazi, H. Abdelwahab, "Construction
   of Nilpotent Jordan Algebras Over any Arbitrary Fields", arXiv:1301.6349v4,
   https://arxiv.org/abs/1301.6349. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1301_6349.ModelsLowDim

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Four-Dimensional Nilpotent Jordan Algebra Models

Explicit `LinearMap.BilinAlg` models `J41` through `J413` on `Fin 4 → K` over an arbitrary
commutative ring or field `K`, together with their ring, commutative Jordan, finite-dimensional,
basis, `finrank`, and associativity theorems.

## Main declarations

- `Papers.arxiv_1301_6349.J41` through `Papers.arxiv_1301_6349.J413`: the 13 four-dimensional
  nilpotent Jordan algebra families from Section 7.4 of `arXiv:1301.6349v4`.
- `Papers.arxiv_1301_6349.j41Basis` through `Papers.arxiv_1301_6349.j413Basis`,
  `finrank_J41` through `finrank_J413`, associativity (`mul_assoc_J41`..`mul_assoc_J45`,
  `mul_assoc_J47`, `mul_assoc_J411`..`mul_assoc_J413`), and non-associativity witnesses
  (`exists_not_mul_assoc_J46`, `exists_not_mul_assoc_J48`, `exists_not_mul_assoc_J49`,
  `exists_not_mul_assoc_J410`), and `j41EquivProdAlg`..`j44EquivProdAlg`.

## Source correspondence

- `main.tex` (`arXiv:1301.6349v4`, Section 7.4): classification tables
  for 4-dimensional nilpotent Jordan algebras (`J_{4,1}` through `J_{4,13}`) and associative
  subclass identification (`J_{4,1}, J_{4,2}, J_{4,3}, J_{4,4}, J_{4,5}, J_{4,7}, J_{4,11},
  J_{4,12}, J_{4,13}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1301_6349

open CommJordan
open LinearMap (BilinAlg toBilinAlg)

universe u

section Helpers
private def bilCoord (K : Type u) [CommRing K] {n : ℕ} (i j : Fin n) :
    (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] K :=
  (LinearMap.mul K K).compl₁₂ (LinearMap.proj i) (LinearMap.proj j)
private def symmCoord (K : Type u) [CommRing K] {n : ℕ} (i j : Fin n) :
    (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] K :=
  bilCoord K i j + bilCoord K j i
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
end Helpers

/-! ### `J41`: Abelian 4-dimensional algebra -/

/-- Bilinear multiplication map on `Fin 4 → K` for `J41 K` (identically `0`). -/
def j41Mul (K : Type u) [CommRing K] : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) := 0
@[simp] theorem j41Mul_apply_0 {K : Type u} [CommRing K] (x y : Fin 4 → K) :
    j41Mul K x y 0 = 0 := by rfl
@[simp] theorem j41Mul_apply_1 {K : Type u} [CommRing K] (x y : Fin 4 → K) :
    j41Mul K x y 1 = 0 := by rfl
@[simp] theorem j41Mul_apply_2 {K : Type u} [CommRing K] (x y : Fin 4 → K) :
    j41Mul K x y 2 = 0 := by rfl
@[simp] theorem j41Mul_apply_3 {K : Type u} [CommRing K] (x y : Fin 4 → K) :
    j41Mul K x y 3 = 0 := by rfl
/-- Symmetry of `j41Mul K`. -/
theorem j41Mul_symm (K : Type u) [CommRing K] (x y : Fin 4 → K) :
    j41Mul K x y = j41Mul K y x := by rfl
/-- The 4-dimensional abelian nilpotent Jordan algebra `J41 K`. -/
abbrev J41 (K : Type u) [CommRing K] : Type u := BilinAlg (j41Mul K)
/-- Commutative non-unital non-associative ring instance on `J41 K`. -/
instance instNonUnitalNonAssocCommRingJ41 (K : Type u) [CommRing K] :
    NonUnitalNonAssocCommRing (J41 K) := bilinAlgCommRingOfSymm (j41Mul_symm K)
@[simp] theorem j41_mul_eq_zero {K : Type u} [CommRing K] (x y : J41 K) : x * y = 0 :=
  bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp
/-- `J41 K` is associative. -/
theorem mul_assoc_J41 {K : Type u} [CommRing K] (x y z : J41 K) : (x * y) * z = x * (y * z) := by
  simp
/-- Commutative Jordan algebra instance on `J41 K`. -/
instance instIsCommJordanJ41 (K : Type u) [CommRing K] : IsCommJordan (J41 K) :=
  isCommJordan_of_assoc (j41Mul_symm K) mul_assoc_J41
/-- `J41 K` is finite-dimensional over `K`. -/
instance instModuleFiniteJ41 (K : Type u) [CommRing K] : Module.Finite K (J41 K) :=
  Module.Finite.equiv (toBilinAlg (j41Mul K))
/-- Standard `K`-basis of `J41 K`. -/
noncomputable def j41Basis (K : Type u) [CommRing K] : Module.Basis (Fin 4) K (J41 K) :=
  finBasisOfBilinAlg (j41Mul K)
@[simp] theorem j41Basis_val {K : Type u} [CommRing K] (i : Fin 4) :
    (j41Basis K i).val = Pi.single i 1 := finBasisOfBilinAlg_val _ i
@[simp] theorem j41Basis_repr {K : Type u} [CommRing K] (x : J41 K) (i : Fin 4) :
    (j41Basis K).repr x i = x.val i := finBasisOfBilinAlg_repr _ x i
/-- `Module.finrank K (J41 K) = 4`. -/
theorem finrank_J41 (K : Type u) [CommRing K] [StrongRankCondition K] :
    Module.finrank K (J41 K) = 4 := finrank_of_basis (j41Basis K)
/-- Direct-product isomorphism `J41 K ≃ₙₐ[K] CommJordan.ProdAlg (J31 K) (CommJordan.Abelian K)`. -/
def j41EquivProdAlg (K : Type u) [CommRing K] : J41 K ≃ₙₐ[K] ProdAlg (J31 K) (Abelian K) where
  toFun x := ⟨⟨fun i ↦ x.val i.castSucc⟩, ⟨x.val 3⟩⟩
  invFun p := ⟨![p.fst.val 0, p.fst.val 1, p.fst.val 2, p.snd.val]⟩
  left_inv x := bilinAlg_ext_fin fun i ↦ by fin_cases i <;> rfl
  right_inv _ := ProdAlg.ext (bilinAlg_ext_fin fun i ↦ by fin_cases i <;> rfl) rfl
  map_mul' _ _ := ProdAlg.ext (bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp)
    (Abelian.ext (by simp))
  map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp] theorem j41EquivProdAlg_fst_val {K : Type u} [CommRing K] (x : J41 K) (i : Fin 3) :
    (j41EquivProdAlg K x).fst.val i = x.val i.castSucc := by rfl
@[simp] theorem j41EquivProdAlg_snd_val {K : Type u} [CommRing K] (x : J41 K) :
    (j41EquivProdAlg K x).snd.val = x.val 3 := by rfl
@[simp] theorem j41EquivProdAlg_symm_val_0 {K : Type u} [CommRing K]
    (p : ProdAlg (J31 K) (Abelian K)) : ((j41EquivProdAlg K).symm p).val 0 = p.fst.val 0 := by rfl
@[simp] theorem j41EquivProdAlg_symm_val_1 {K : Type u} [CommRing K]
    (p : ProdAlg (J31 K) (Abelian K)) : ((j41EquivProdAlg K).symm p).val 1 = p.fst.val 1 := by rfl
@[simp] theorem j41EquivProdAlg_symm_val_2 {K : Type u} [CommRing K]
    (p : ProdAlg (J31 K) (Abelian K)) : ((j41EquivProdAlg K).symm p).val 2 = p.fst.val 2 := by rfl
@[simp] theorem j41EquivProdAlg_symm_val_3 {K : Type u} [CommRing K]
    (p : ProdAlg (J31 K) (Abelian K)) : ((j41EquivProdAlg K).symm p).val 3 = p.snd.val := by rfl

/-! ### `J42`: `a^2 = b` -/

/-- Bilinear multiplication map on `Fin 4 → K` for `J42 K` (`a^2 = b`). -/
def j42Mul (K : Type u) [CommRing K] : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  singleBilin 1 (bilCoord K 0 0)
@[simp] theorem j42Mul_apply_0 {K : Type u} [CommRing K] (x y : Fin 4 → K) :
    j42Mul K x y 0 = 0 := by simp [j42Mul, singleBilin, bilCoord]
@[simp] theorem j42Mul_apply_1 {K : Type u} [CommRing K] (x y : Fin 4 → K) :
    j42Mul K x y 1 = x 0 * y 0 := by simp [j42Mul, singleBilin, bilCoord]
@[simp] theorem j42Mul_apply_2 {K : Type u} [CommRing K] (x y : Fin 4 → K) :
    j42Mul K x y 2 = 0 := by simp [j42Mul, singleBilin, bilCoord]
@[simp] theorem j42Mul_apply_3 {K : Type u} [CommRing K] (x y : Fin 4 → K) :
    j42Mul K x y 3 = 0 := by simp [j42Mul, singleBilin, bilCoord]
/-- Symmetry of `j42Mul K`. -/
theorem j42Mul_symm (K : Type u) [CommRing K] (x y : Fin 4 → K) :
    j42Mul K x y = j42Mul K y x := by ext i; fin_cases i <;> simp [mul_comm]
/-- The 4-dimensional nilpotent Jordan algebra `J42 K` (`a^2 = b`). -/
abbrev J42 (K : Type u) [CommRing K] : Type u := BilinAlg (j42Mul K)
/-- Commutative non-unital non-associative ring instance on `J42 K`. -/
instance instNonUnitalNonAssocCommRingJ42 (K : Type u) [CommRing K] :
    NonUnitalNonAssocCommRing (J42 K) := bilinAlgCommRingOfSymm (j42Mul_symm K)
/-- `J42 K` is associative. -/
theorem mul_assoc_J42 {K : Type u} [CommRing K] (x y z : J42 K) : (x * y) * z = x * (y * z) :=
  bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp
/-- Commutative Jordan algebra instance on `J42 K`. -/
instance instIsCommJordanJ42 (K : Type u) [CommRing K] : IsCommJordan (J42 K) :=
  isCommJordan_of_assoc (j42Mul_symm K) mul_assoc_J42
/-- `J42 K` is finite-dimensional over `K`. -/
instance instModuleFiniteJ42 (K : Type u) [CommRing K] : Module.Finite K (J42 K) :=
  Module.Finite.equiv (toBilinAlg (j42Mul K))
/-- Standard `K`-basis of `J42 K`. -/
noncomputable def j42Basis (K : Type u) [CommRing K] : Module.Basis (Fin 4) K (J42 K) :=
  finBasisOfBilinAlg (j42Mul K)
@[simp] theorem j42Basis_val {K : Type u} [CommRing K] (i : Fin 4) :
    (j42Basis K i).val = Pi.single i 1 := finBasisOfBilinAlg_val _ i
@[simp] theorem j42Basis_repr {K : Type u} [CommRing K] (x : J42 K) (i : Fin 4) :
    (j42Basis K).repr x i = x.val i := finBasisOfBilinAlg_repr _ x i
/-- `Module.finrank K (J42 K) = 4`. -/
theorem finrank_J42 (K : Type u) [CommRing K] [StrongRankCondition K] :
    Module.finrank K (J42 K) = 4 := finrank_of_basis (j42Basis K)
/-- Direct-product isomorphism `J42 K ≃ₙₐ[K] CommJordan.ProdAlg (J32 K) (CommJordan.Abelian K)`. -/
def j42EquivProdAlg (K : Type u) [CommRing K] : J42 K ≃ₙₐ[K] ProdAlg (J32 K) (Abelian K) where
  toFun x := ⟨⟨fun i ↦ x.val i.castSucc⟩, ⟨x.val 3⟩⟩
  invFun p := ⟨![p.fst.val 0, p.fst.val 1, p.fst.val 2, p.snd.val]⟩
  left_inv x := bilinAlg_ext_fin fun i ↦ by fin_cases i <;> rfl
  right_inv _ := ProdAlg.ext (bilinAlg_ext_fin fun i ↦ by fin_cases i <;> rfl) rfl
  map_mul' _ _ := ProdAlg.ext (bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp)
    (Abelian.ext (by simp))
  map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp] theorem j42EquivProdAlg_fst_val {K : Type u} [CommRing K] (x : J42 K) (i : Fin 3) :
    (j42EquivProdAlg K x).fst.val i = x.val i.castSucc := by rfl
@[simp] theorem j42EquivProdAlg_snd_val {K : Type u} [CommRing K] (x : J42 K) :
    (j42EquivProdAlg K x).snd.val = x.val 3 := by rfl
@[simp] theorem j42EquivProdAlg_symm_val_0 {K : Type u} [CommRing K]
    (p : ProdAlg (J32 K) (Abelian K)) : ((j42EquivProdAlg K).symm p).val 0 = p.fst.val 0 := by rfl
@[simp] theorem j42EquivProdAlg_symm_val_1 {K : Type u} [CommRing K]
    (p : ProdAlg (J32 K) (Abelian K)) : ((j42EquivProdAlg K).symm p).val 1 = p.fst.val 1 := by rfl
@[simp] theorem j42EquivProdAlg_symm_val_2 {K : Type u} [CommRing K]
    (p : ProdAlg (J32 K) (Abelian K)) : ((j42EquivProdAlg K).symm p).val 2 = p.fst.val 2 := by rfl
@[simp] theorem j42EquivProdAlg_symm_val_3 {K : Type u} [CommRing K]
    (p : ProdAlg (J32 K) (Abelian K)) : ((j42EquivProdAlg K).symm p).val 3 = p.snd.val := by rfl

/-! ### `J43`: `a^2 = c, b^2 = α c` -/

/-- Bilinear multiplication map on `Fin 4 → K` for `J43 K α` (`a^2 = c`, `b^2 = α c`). -/
def j43Mul (K : Type u) [CommRing K] (α : K) :
    (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  singleBilin 2 (bilCoord K 0 0 + α • bilCoord K 1 1)
@[simp] theorem j43Mul_apply_0 {K : Type u} [CommRing K] (α : K) (x y : Fin 4 → K) :
    j43Mul K α x y 0 = 0 := by simp [j43Mul, singleBilin, bilCoord]
@[simp] theorem j43Mul_apply_1 {K : Type u} [CommRing K] (α : K) (x y : Fin 4 → K) :
    j43Mul K α x y 1 = 0 := by simp [j43Mul, singleBilin, bilCoord]
@[simp] theorem j43Mul_apply_2 {K : Type u} [CommRing K] (α : K) (x y : Fin 4 → K) :
    j43Mul K α x y 2 = x 0 * y 0 + α * (x 1 * y 1) := by simp [j43Mul, singleBilin, bilCoord]
@[simp] theorem j43Mul_apply_3 {K : Type u} [CommRing K] (α : K) (x y : Fin 4 → K) :
    j43Mul K α x y 3 = 0 := by simp [j43Mul, singleBilin, bilCoord]
/-- Symmetry of `j43Mul K α`. -/
theorem j43Mul_symm (K : Type u) [CommRing K] (α : K) (x y : Fin 4 → K) :
    j43Mul K α x y = j43Mul K α y x := by ext i; fin_cases i <;> simp; ring
/-- The 4-dimensional nilpotent Jordan algebra family `J43 K α` (`a^2 = c`, `b^2 = α c`). -/
abbrev J43 (K : Type u) [CommRing K] (α : K) : Type u := BilinAlg (j43Mul K α)
/-- Commutative non-unital non-associative ring instance on `J43 K α`. -/
instance instNonUnitalNonAssocCommRingJ43 (K : Type u) [CommRing K] (α : K) :
    NonUnitalNonAssocCommRing (J43 K α) := bilinAlgCommRingOfSymm (j43Mul_symm K α)
/-- `J43 K α` is associative. -/
theorem mul_assoc_J43 {K : Type u} [CommRing K] (α : K) (x y z : J43 K α) :
    (x * y) * z = x * (y * z) := bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp
/-- Commutative Jordan algebra instance on `J43 K α`. -/
instance instIsCommJordanJ43 (K : Type u) [CommRing K] (α : K) : IsCommJordan (J43 K α) :=
  isCommJordan_of_assoc (j43Mul_symm K α) (mul_assoc_J43 α)
/-- `J43 K α` is finite-dimensional over `K`. -/
instance instModuleFiniteJ43 (K : Type u) [CommRing K] (α : K) : Module.Finite K (J43 K α) :=
  Module.Finite.equiv (toBilinAlg (j43Mul K α))
/-- Standard `K`-basis of `J43 K α`. -/
noncomputable def j43Basis (K : Type u) [CommRing K] (α : K) :
    Module.Basis (Fin 4) K (J43 K α) := finBasisOfBilinAlg (j43Mul K α)
@[simp] theorem j43Basis_val {K : Type u} [CommRing K] (α : K) (i : Fin 4) :
    (j43Basis K α i).val = Pi.single i 1 := finBasisOfBilinAlg_val _ i
@[simp] theorem j43Basis_repr {K : Type u} [CommRing K] (α : K) (x : J43 K α) (i : Fin 4) :
    (j43Basis K α).repr x i = x.val i := finBasisOfBilinAlg_repr _ x i
/-- `Module.finrank K (J43 K α) = 4`. -/
theorem finrank_J43 (K : Type u) [CommRing K] [StrongRankCondition K] (α : K) :
    Module.finrank K (J43 K α) = 4 := finrank_of_basis (j43Basis K α)
/-- Direct-product isomorphism `J43 K α ≃ₙₐ[K] ProdAlg (J33 K α) (Abelian K)`. -/
def j43EquivProdAlg (K : Type u) [CommRing K] (α : K) :
    J43 K α ≃ₙₐ[K] ProdAlg (J33 K α) (Abelian K) where
  toFun x := ⟨⟨fun i ↦ x.val i.castSucc⟩, ⟨x.val 3⟩⟩
  invFun p := ⟨![p.fst.val 0, p.fst.val 1, p.fst.val 2, p.snd.val]⟩
  left_inv x := bilinAlg_ext_fin fun i ↦ by fin_cases i <;> rfl
  right_inv _ := ProdAlg.ext (bilinAlg_ext_fin fun i ↦ by fin_cases i <;> rfl) rfl
  map_mul' _ _ := ProdAlg.ext (bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp)
    (Abelian.ext (by simp))
  map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp] theorem j43EquivProdAlg_fst_val {K : Type u} [CommRing K] (α : K) (x : J43 K α)
    (i : Fin 3) : (j43EquivProdAlg K α x).fst.val i = x.val i.castSucc := by rfl
@[simp] theorem j43EquivProdAlg_snd_val {K : Type u} [CommRing K] (α : K) (x : J43 K α) :
    (j43EquivProdAlg K α x).snd.val = x.val 3 := by rfl
@[simp] theorem j43EquivProdAlg_symm_val_0 {K : Type u} [CommRing K] (α : K)
    (p : ProdAlg (J33 K α) (Abelian K)) :
    ((j43EquivProdAlg K α).symm p).val 0 = p.fst.val 0 := by rfl
@[simp] theorem j43EquivProdAlg_symm_val_1 {K : Type u} [CommRing K] (α : K)
    (p : ProdAlg (J33 K α) (Abelian K)) :
    ((j43EquivProdAlg K α).symm p).val 1 = p.fst.val 1 := by rfl
@[simp] theorem j43EquivProdAlg_symm_val_2 {K : Type u} [CommRing K] (α : K)
    (p : ProdAlg (J33 K α) (Abelian K)) :
    ((j43EquivProdAlg K α).symm p).val 2 = p.fst.val 2 := by rfl
@[simp] theorem j43EquivProdAlg_symm_val_3 {K : Type u} [CommRing K] (α : K)
    (p : ProdAlg (J33 K α) (Abelian K)) :
    ((j43EquivProdAlg K α).symm p).val 3 = p.snd.val := by rfl

/-! ### `J44`: `a^2 = b, a ∘ b = c` -/

/-- Bilinear multiplication map on `Fin 4 → K` for `J44 K` (`a^2 = b`, `a ∘ b = c`). -/
def j44Mul (K : Type u) [CommRing K] : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  singleBilin 1 (bilCoord K 0 0) + singleBilin 2 (symmCoord K 0 1)
@[simp] theorem j44Mul_apply_0 {K : Type u} [CommRing K] (x y : Fin 4 → K) :
    j44Mul K x y 0 = 0 := by simp [j44Mul, singleBilin, bilCoord, symmCoord]
@[simp] theorem j44Mul_apply_1 {K : Type u} [CommRing K] (x y : Fin 4 → K) :
    j44Mul K x y 1 = x 0 * y 0 := by simp [j44Mul, singleBilin, bilCoord, symmCoord]
@[simp] theorem j44Mul_apply_2 {K : Type u} [CommRing K] (x y : Fin 4 → K) :
    j44Mul K x y 2 = x 0 * y 1 + x 1 * y 0 := by simp [j44Mul, singleBilin, bilCoord, symmCoord]
@[simp] theorem j44Mul_apply_3 {K : Type u} [CommRing K] (x y : Fin 4 → K) :
    j44Mul K x y 3 = 0 := by simp [j44Mul, singleBilin, bilCoord, symmCoord]
/-- Symmetry of `j44Mul K`. -/
theorem j44Mul_symm (K : Type u) [CommRing K] (x y : Fin 4 → K) :
    j44Mul K x y = j44Mul K y x := by ext i; fin_cases i <;> simp <;> ring
/-- The 4-dimensional nilpotent Jordan algebra `J44 K` (`a^2 = b`, `a ∘ b = c`). -/
abbrev J44 (K : Type u) [CommRing K] : Type u := BilinAlg (j44Mul K)
/-- Commutative non-unital non-associative ring instance on `J44 K`. -/
instance instNonUnitalNonAssocCommRingJ44 (K : Type u) [CommRing K] :
    NonUnitalNonAssocCommRing (J44 K) := bilinAlgCommRingOfSymm (j44Mul_symm K)
/-- `J44 K` is associative. -/
theorem mul_assoc_J44 {K : Type u} [CommRing K] (x y z : J44 K) : (x * y) * z = x * (y * z) :=
  bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp; ring
/-- Commutative Jordan algebra instance on `J44 K`. -/
instance instIsCommJordanJ44 (K : Type u) [CommRing K] : IsCommJordan (J44 K) :=
  isCommJordan_of_assoc (j44Mul_symm K) mul_assoc_J44
/-- `J44 K` is finite-dimensional over `K`. -/
instance instModuleFiniteJ44 (K : Type u) [CommRing K] : Module.Finite K (J44 K) :=
  Module.Finite.equiv (toBilinAlg (j44Mul K))
/-- Standard `K`-basis of `J44 K`. -/
noncomputable def j44Basis (K : Type u) [CommRing K] : Module.Basis (Fin 4) K (J44 K) :=
  finBasisOfBilinAlg (j44Mul K)
@[simp] theorem j44Basis_val {K : Type u} [CommRing K] (i : Fin 4) :
    (j44Basis K i).val = Pi.single i 1 := finBasisOfBilinAlg_val _ i
@[simp] theorem j44Basis_repr {K : Type u} [CommRing K] (x : J44 K) (i : Fin 4) :
    (j44Basis K).repr x i = x.val i := finBasisOfBilinAlg_repr _ x i
/-- `Module.finrank K (J44 K) = 4`. -/
theorem finrank_J44 (K : Type u) [CommRing K] [StrongRankCondition K] :
    Module.finrank K (J44 K) = 4 := finrank_of_basis (j44Basis K)
/-- Direct-product isomorphism `J44 K ≃ₙₐ[K] CommJordan.ProdAlg (J34 K) (CommJordan.Abelian K)`. -/
def j44EquivProdAlg (K : Type u) [CommRing K] : J44 K ≃ₙₐ[K] ProdAlg (J34 K) (Abelian K) where
  toFun x := ⟨⟨fun i ↦ x.val i.castSucc⟩, ⟨x.val 3⟩⟩
  invFun p := ⟨![p.fst.val 0, p.fst.val 1, p.fst.val 2, p.snd.val]⟩
  left_inv x := bilinAlg_ext_fin fun i ↦ by fin_cases i <;> rfl
  right_inv _ := ProdAlg.ext (bilinAlg_ext_fin fun i ↦ by fin_cases i <;> rfl) rfl
  map_mul' _ _ := ProdAlg.ext (bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp)
    (Abelian.ext (by simp))
  map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp] theorem j44EquivProdAlg_fst_val {K : Type u} [CommRing K] (x : J44 K) (i : Fin 3) :
    (j44EquivProdAlg K x).fst.val i = x.val i.castSucc := by rfl
@[simp] theorem j44EquivProdAlg_snd_val {K : Type u} [CommRing K] (x : J44 K) :
    (j44EquivProdAlg K x).snd.val = x.val 3 := by rfl
@[simp] theorem j44EquivProdAlg_symm_val_0 {K : Type u} [CommRing K]
    (p : ProdAlg (J34 K) (Abelian K)) : ((j44EquivProdAlg K).symm p).val 0 = p.fst.val 0 := by rfl
@[simp] theorem j44EquivProdAlg_symm_val_1 {K : Type u} [CommRing K]
    (p : ProdAlg (J34 K) (Abelian K)) : ((j44EquivProdAlg K).symm p).val 1 = p.fst.val 1 := by rfl
@[simp] theorem j44EquivProdAlg_symm_val_2 {K : Type u} [CommRing K]
    (p : ProdAlg (J34 K) (Abelian K)) : ((j44EquivProdAlg K).symm p).val 2 = p.fst.val 2 := by rfl
@[simp] theorem j44EquivProdAlg_symm_val_3 {K : Type u} [CommRing K]
    (p : ProdAlg (J34 K) (Abelian K)) : ((j44EquivProdAlg K).symm p).val 3 = p.snd.val := by rfl

/-! ### `J45`: `a^2 = d, b^2 = d, c^2 = α d` -/

/-- Bilinear multiplication map on `Fin 4 → K` for `J45 K α` (`a^2 = b^2 = d`, `c^2 = α d`). -/
def j45Mul (K : Type u) [CommRing K] (α : K) :
    (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  singleBilin 3 (bilCoord K 0 0 + bilCoord K 1 1 + α • bilCoord K 2 2)
@[simp] theorem j45Mul_apply_0 {K : Type u} [CommRing K] (α : K) (x y : Fin 4 → K) :
    j45Mul K α x y 0 = 0 := by simp [j45Mul, singleBilin, bilCoord]
@[simp] theorem j45Mul_apply_1 {K : Type u} [CommRing K] (α : K) (x y : Fin 4 → K) :
    j45Mul K α x y 1 = 0 := by simp [j45Mul, singleBilin, bilCoord]
@[simp] theorem j45Mul_apply_2 {K : Type u} [CommRing K] (α : K) (x y : Fin 4 → K) :
    j45Mul K α x y 2 = 0 := by simp [j45Mul, singleBilin, bilCoord]
@[simp] theorem j45Mul_apply_3 {K : Type u} [CommRing K] (α : K) (x y : Fin 4 → K) :
    j45Mul K α x y 3 = x 0 * y 0 + x 1 * y 1 + α * (x 2 * y 2) := by
  simp [j45Mul, singleBilin, bilCoord]
/-- Symmetry of `j45Mul K α`. -/
theorem j45Mul_symm (K : Type u) [CommRing K] (α : K) (x y : Fin 4 → K) :
    j45Mul K α x y = j45Mul K α y x := by ext i; fin_cases i <;> simp; ring
/-- The 4-dimensional nilpotent Jordan algebra family `J45 K α` (`a^2 = b^2 = d`, `c^2 = α d`). -/
abbrev J45 (K : Type u) [CommRing K] (α : K) : Type u := BilinAlg (j45Mul K α)
/-- Commutative non-unital non-associative ring instance on `J45 K α`. -/
instance instNonUnitalNonAssocCommRingJ45 (K : Type u) [CommRing K] (α : K) :
    NonUnitalNonAssocCommRing (J45 K α) := bilinAlgCommRingOfSymm (j45Mul_symm K α)
/-- `J45 K α` is associative. -/
theorem mul_assoc_J45 {K : Type u} [CommRing K] (α : K) (x y z : J45 K α) :
    (x * y) * z = x * (y * z) := bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp
/-- Commutative Jordan algebra instance on `J45 K α`. -/
instance instIsCommJordanJ45 (K : Type u) [CommRing K] (α : K) : IsCommJordan (J45 K α) :=
  isCommJordan_of_assoc (j45Mul_symm K α) (mul_assoc_J45 α)
/-- `J45 K α` is finite-dimensional over `K`. -/
instance instModuleFiniteJ45 (K : Type u) [CommRing K] (α : K) : Module.Finite K (J45 K α) :=
  Module.Finite.equiv (toBilinAlg (j45Mul K α))
/-- Standard `K`-basis of `J45 K α`. -/
noncomputable def j45Basis (K : Type u) [CommRing K] (α : K) :
    Module.Basis (Fin 4) K (J45 K α) := finBasisOfBilinAlg (j45Mul K α)
@[simp] theorem j45Basis_val {K : Type u} [CommRing K] (α : K) (i : Fin 4) :
    (j45Basis K α i).val = Pi.single i 1 := finBasisOfBilinAlg_val _ i
@[simp] theorem j45Basis_repr {K : Type u} [CommRing K] (α : K) (x : J45 K α) (i : Fin 4) :
    (j45Basis K α).repr x i = x.val i := finBasisOfBilinAlg_repr _ x i
/-- `Module.finrank K (J45 K α) = 4`. -/
theorem finrank_J45 (K : Type u) [CommRing K] [StrongRankCondition K] (α : K) :
    Module.finrank K (J45 K α) = 4 := finrank_of_basis (j45Basis K α)

/-! ### `J46`: `a^2 = b, b ∘ c = d` -/

/-- Bilinear multiplication map on `Fin 4 → K` for `J46 K` (`a^2 = b`, `b ∘ c = d`). -/
def j46Mul (K : Type u) [CommRing K] : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  singleBilin 1 (bilCoord K 0 0) + singleBilin 3 (symmCoord K 1 2)
@[simp] theorem j46Mul_apply_0 {K : Type u} [CommRing K] (x y : Fin 4 → K) :
    j46Mul K x y 0 = 0 := by simp [j46Mul, singleBilin, bilCoord, symmCoord]
@[simp] theorem j46Mul_apply_1 {K : Type u} [CommRing K] (x y : Fin 4 → K) :
    j46Mul K x y 1 = x 0 * y 0 := by simp [j46Mul, singleBilin, bilCoord, symmCoord]
@[simp] theorem j46Mul_apply_2 {K : Type u} [CommRing K] (x y : Fin 4 → K) :
    j46Mul K x y 2 = 0 := by simp [j46Mul, singleBilin, bilCoord, symmCoord]
@[simp] theorem j46Mul_apply_3 {K : Type u} [CommRing K] (x y : Fin 4 → K) :
    j46Mul K x y 3 = x 1 * y 2 + x 2 * y 1 := by simp [j46Mul, singleBilin, bilCoord, symmCoord]
/-- Symmetry of `j46Mul K`. -/
theorem j46Mul_symm (K : Type u) [CommRing K] (x y : Fin 4 → K) :
    j46Mul K x y = j46Mul K y x := by ext i; fin_cases i <;> simp <;> ring
/-- The 4-dimensional non-associative nilpotent Jordan algebra `J46 K` (`a^2 = b`, `b ∘ c = d`). -/
abbrev J46 (K : Type u) [CommRing K] : Type u := BilinAlg (j46Mul K)
/-- Commutative non-unital non-associative ring instance on `J46 K`. -/
instance instNonUnitalNonAssocCommRingJ46 (K : Type u) [CommRing K] :
    NonUnitalNonAssocCommRing (J46 K) := bilinAlgCommRingOfSymm (j46Mul_symm K)
/-- Commutative Jordan algebra instance on `J46 K`. -/
instance instIsCommJordanJ46 (K : Type u) [CommRing K] : IsCommJordan (J46 K) :=
  bilinAlgIsCommJordanOf (j46Mul_symm K) fun x y ↦ by ext i; fin_cases i <;> simp
/-- `J46 K` is finite-dimensional over `K`. -/
instance instModuleFiniteJ46 (K : Type u) [CommRing K] : Module.Finite K (J46 K) :=
  Module.Finite.equiv (toBilinAlg (j46Mul K))
/-- Standard `K`-basis of `J46 K`. -/
noncomputable def j46Basis (K : Type u) [CommRing K] : Module.Basis (Fin 4) K (J46 K) :=
  finBasisOfBilinAlg (j46Mul K)
@[simp] theorem j46Basis_val {K : Type u} [CommRing K] (i : Fin 4) :
    (j46Basis K i).val = Pi.single i 1 := finBasisOfBilinAlg_val _ i
@[simp] theorem j46Basis_repr {K : Type u} [CommRing K] (x : J46 K) (i : Fin 4) :
    (j46Basis K).repr x i = x.val i := finBasisOfBilinAlg_repr _ x i
/-- `Module.finrank K (J46 K) = 4`. -/
theorem finrank_J46 (K : Type u) [CommRing K] [StrongRankCondition K] :
    Module.finrank K (J46 K) = 4 := finrank_of_basis (j46Basis K)
/-- `J46 K` is not associative when `K` is nontrivial (`(a * a) * c = d ≠ 0 = a * (a * c)`). -/
theorem exists_not_mul_assoc_J46 (K : Type u) [CommRing K] [Nontrivial K] :
    ∃ x y z : J46 K, (x * y) * z ≠ x * (y * z) :=
  ⟨j46Basis K 0, j46Basis K 0, j46Basis K 2, fun h ↦ by
    have h3 := congrArg (fun u : J46 K ↦ u.val 3) h
    simp at h3⟩

/-! ### `J47`: `a^2 = b, a ∘ b = d, c^2 = d` -/

/-- Bilinear multiplication map on `Fin 4 → K` for `J47 K` (`a^2 = b`, `a ∘ b = d`, `c^2 = d`). -/
def j47Mul (K : Type u) [CommRing K] : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  singleBilin 1 (bilCoord K 0 0) + singleBilin 3 (symmCoord K 0 1 + bilCoord K 2 2)
@[simp] theorem j47Mul_apply_0 {K : Type u} [CommRing K] (x y : Fin 4 → K) :
    j47Mul K x y 0 = 0 := by simp [j47Mul, singleBilin, bilCoord, symmCoord]
@[simp] theorem j47Mul_apply_1 {K : Type u} [CommRing K] (x y : Fin 4 → K) :
    j47Mul K x y 1 = x 0 * y 0 := by simp [j47Mul, singleBilin, bilCoord, symmCoord]
@[simp] theorem j47Mul_apply_2 {K : Type u} [CommRing K] (x y : Fin 4 → K) :
    j47Mul K x y 2 = 0 := by simp [j47Mul, singleBilin, bilCoord, symmCoord]
@[simp] theorem j47Mul_apply_3 {K : Type u} [CommRing K] (x y : Fin 4 → K) :
    j47Mul K x y 3 = x 0 * y 1 + x 1 * y 0 + x 2 * y 2 := by
  simp [j47Mul, singleBilin, bilCoord, symmCoord]
/-- Symmetry of `j47Mul K`. -/
theorem j47Mul_symm (K : Type u) [CommRing K] (x y : Fin 4 → K) :
    j47Mul K x y = j47Mul K y x := by ext i; fin_cases i <;> simp <;> ring
/-- The 4-dimensional nilpotent Jordan algebra `J47 K` (`a^2 = b`, `a ∘ b = d`, `c^2 = d`). -/
abbrev J47 (K : Type u) [CommRing K] : Type u := BilinAlg (j47Mul K)
/-- Commutative non-unital non-associative ring instance on `J47 K`. -/
instance instNonUnitalNonAssocCommRingJ47 (K : Type u) [CommRing K] :
    NonUnitalNonAssocCommRing (J47 K) := bilinAlgCommRingOfSymm (j47Mul_symm K)
/-- `J47 K` is associative. -/
theorem mul_assoc_J47 {K : Type u} [CommRing K] (x y z : J47 K) : (x * y) * z = x * (y * z) :=
  bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp; ring
/-- Commutative Jordan algebra instance on `J47 K`. -/
instance instIsCommJordanJ47 (K : Type u) [CommRing K] : IsCommJordan (J47 K) :=
  isCommJordan_of_assoc (j47Mul_symm K) mul_assoc_J47
/-- `J47 K` is finite-dimensional over `K`. -/
instance instModuleFiniteJ47 (K : Type u) [CommRing K] : Module.Finite K (J47 K) :=
  Module.Finite.equiv (toBilinAlg (j47Mul K))
/-- Standard `K`-basis of `J47 K`. -/
noncomputable def j47Basis (K : Type u) [CommRing K] : Module.Basis (Fin 4) K (J47 K) :=
  finBasisOfBilinAlg (j47Mul K)
@[simp] theorem j47Basis_val {K : Type u} [CommRing K] (i : Fin 4) :
    (j47Basis K i).val = Pi.single i 1 := finBasisOfBilinAlg_val _ i
@[simp] theorem j47Basis_repr {K : Type u} [CommRing K] (x : J47 K) (i : Fin 4) :
    (j47Basis K).repr x i = x.val i := finBasisOfBilinAlg_repr _ x i
/-- `Module.finrank K (J47 K) = 4`. -/
theorem finrank_J47 (K : Type u) [CommRing K] [StrongRankCondition K] :
    Module.finrank K (J47 K) = 4 := finrank_of_basis (j47Basis K)

/-! ### `J48`: `a^2 = c, b^2 = α c, a ∘ c = d` -/

/-- Bilinear multiplication map on `Fin 4 → K` for `J48 K α` (`a^2 = c`, `b^2 = α c`,
`a ∘ c = d`). -/
def j48Mul (K : Type u) [CommRing K] (α : K) :
    (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  singleBilin 2 (bilCoord K 0 0 + α • bilCoord K 1 1) + singleBilin 3 (symmCoord K 0 2)
@[simp] theorem j48Mul_apply_0 {K : Type u} [CommRing K] (α : K) (x y : Fin 4 → K) :
    j48Mul K α x y 0 = 0 := by simp [j48Mul, singleBilin, bilCoord, symmCoord]
@[simp] theorem j48Mul_apply_1 {K : Type u} [CommRing K] (α : K) (x y : Fin 4 → K) :
    j48Mul K α x y 1 = 0 := by simp [j48Mul, singleBilin, bilCoord, symmCoord]
@[simp] theorem j48Mul_apply_2 {K : Type u} [CommRing K] (α : K) (x y : Fin 4 → K) :
    j48Mul K α x y 2 = x 0 * y 0 + α * (x 1 * y 1) := by
  simp [j48Mul, singleBilin, bilCoord, symmCoord]
@[simp] theorem j48Mul_apply_3 {K : Type u} [CommRing K] (α : K) (x y : Fin 4 → K) :
    j48Mul K α x y 3 = x 0 * y 2 + x 2 * y 0 := by
  simp [j48Mul, singleBilin, bilCoord, symmCoord]
/-- Symmetry of `j48Mul K α`. -/
theorem j48Mul_symm (K : Type u) [CommRing K] (α : K) (x y : Fin 4 → K) :
    j48Mul K α x y = j48Mul K α y x := by ext i; fin_cases i <;> simp <;> ring
/-- The 4-dimensional nilpotent Jordan algebra family `J48 K α` (`a^2 = c`, `b^2 = α c`,
`a ∘ c = d`). -/
abbrev J48 (K : Type u) [CommRing K] (α : K) : Type u := BilinAlg (j48Mul K α)
/-- Commutative non-unital non-associative ring instance on `J48 K α`. -/
instance instNonUnitalNonAssocCommRingJ48 (K : Type u) [CommRing K] (α : K) :
    NonUnitalNonAssocCommRing (J48 K α) := bilinAlgCommRingOfSymm (j48Mul_symm K α)
/-- Commutative Jordan algebra instance on `J48 K α`. -/
instance instIsCommJordanJ48 (K : Type u) [CommRing K] (α : K) : IsCommJordan (J48 K α) :=
  bilinAlgIsCommJordanOf (j48Mul_symm K α) fun x y ↦ by ext i; fin_cases i <;> simp
/-- `J48 K α` is finite-dimensional over `K`. -/
instance instModuleFiniteJ48 (K : Type u) [CommRing K] (α : K) : Module.Finite K (J48 K α) :=
  Module.Finite.equiv (toBilinAlg (j48Mul K α))
/-- Standard `K`-basis of `J48 K α`. -/
noncomputable def j48Basis (K : Type u) [CommRing K] (α : K) :
    Module.Basis (Fin 4) K (J48 K α) := finBasisOfBilinAlg (j48Mul K α)
@[simp] theorem j48Basis_val {K : Type u} [CommRing K] (α : K) (i : Fin 4) :
    (j48Basis K α i).val = Pi.single i 1 := finBasisOfBilinAlg_val _ i
@[simp] theorem j48Basis_repr {K : Type u} [CommRing K] (α : K) (x : J48 K α) (i : Fin 4) :
    (j48Basis K α).repr x i = x.val i := finBasisOfBilinAlg_repr _ x i
/-- `Module.finrank K (J48 K α) = 4`. -/
theorem finrank_J48 (K : Type u) [CommRing K] [StrongRankCondition K] (α : K) :
    Module.finrank K (J48 K α) = 4 := finrank_of_basis (j48Basis K α)
/-- For `α ≠ 0`, `J48 K α` is not associative (`(a * b) * b = 0 ≠ α d = a * (b * b)`). -/
theorem exists_not_mul_assoc_J48 (K : Type u) [CommRing K] {α : K} (hα : α ≠ 0) :
    ∃ x y z : J48 K α, (x * y) * z ≠ x * (y * z) :=
  ⟨j48Basis K α 0, j48Basis K α 1, j48Basis K α 1, fun h ↦
    hα (by simpa using (congrArg (fun u : J48 K α ↦ u.val 3) h).symm)⟩

/-! ### `J49`: `a^2 = c, b^2 = -c, a ∘ c = d, b ∘ c = d` -/

/-- Bilinear multiplication map on `Fin 4 → K` for `J49 K` (`a^2 = c`, `b^2 = -c`, `a ∘ c = d`,
`b ∘ c = d`). -/
def j49Mul (K : Type u) [CommRing K] : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  singleBilin 2 (bilCoord K 0 0 - bilCoord K 1 1) +
    singleBilin 3 (symmCoord K 0 2 + symmCoord K 1 2)
@[simp] theorem j49Mul_apply_0 {K : Type u} [CommRing K] (x y : Fin 4 → K) :
    j49Mul K x y 0 = 0 := by simp [j49Mul, singleBilin, bilCoord, symmCoord]
@[simp] theorem j49Mul_apply_1 {K : Type u} [CommRing K] (x y : Fin 4 → K) :
    j49Mul K x y 1 = 0 := by simp [j49Mul, singleBilin, bilCoord, symmCoord]
@[simp] theorem j49Mul_apply_2 {K : Type u} [CommRing K] (x y : Fin 4 → K) :
    j49Mul K x y 2 = x 0 * y 0 - x 1 * y 1 := by simp [j49Mul, singleBilin, bilCoord, symmCoord]
@[simp] theorem j49Mul_apply_3 {K : Type u} [CommRing K] (x y : Fin 4 → K) :
    j49Mul K x y 3 = x 0 * y 2 + x 2 * y 0 + x 1 * y 2 + x 2 * y 1 := by
  simp [j49Mul, singleBilin, bilCoord, symmCoord]; ring
/-- Symmetry of `j49Mul K`. -/
theorem j49Mul_symm (K : Type u) [CommRing K] (x y : Fin 4 → K) :
    j49Mul K x y = j49Mul K y x := by ext i; fin_cases i <;> simp <;> ring
/-- The 4-dimensional non-associative nilpotent Jordan algebra `J49 K`. -/
abbrev J49 (K : Type u) [CommRing K] : Type u := BilinAlg (j49Mul K)
/-- Commutative non-unital non-associative ring instance on `J49 K`. -/
instance instNonUnitalNonAssocCommRingJ49 (K : Type u) [CommRing K] :
    NonUnitalNonAssocCommRing (J49 K) := bilinAlgCommRingOfSymm (j49Mul_symm K)
/-- Commutative Jordan algebra instance on `J49 K`. -/
instance instIsCommJordanJ49 (K : Type u) [CommRing K] : IsCommJordan (J49 K) :=
  bilinAlgIsCommJordanOf (j49Mul_symm K) fun x y ↦ by ext i; fin_cases i <;> simp
/-- `J49 K` is finite-dimensional over `K`. -/
instance instModuleFiniteJ49 (K : Type u) [CommRing K] : Module.Finite K (J49 K) :=
  Module.Finite.equiv (toBilinAlg (j49Mul K))
/-- Standard `K`-basis of `J49 K`. -/
noncomputable def j49Basis (K : Type u) [CommRing K] : Module.Basis (Fin 4) K (J49 K) :=
  finBasisOfBilinAlg (j49Mul K)
@[simp] theorem j49Basis_val {K : Type u} [CommRing K] (i : Fin 4) :
    (j49Basis K i).val = Pi.single i 1 := finBasisOfBilinAlg_val _ i
@[simp] theorem j49Basis_repr {K : Type u} [CommRing K] (x : J49 K) (i : Fin 4) :
    (j49Basis K).repr x i = x.val i := finBasisOfBilinAlg_repr _ x i
/-- `Module.finrank K (J49 K) = 4`. -/
theorem finrank_J49 (K : Type u) [CommRing K] [StrongRankCondition K] :
    Module.finrank K (J49 K) = 4 := finrank_of_basis (j49Basis K)
/-- `J49 K` is not associative when `K` is nontrivial (`(a * b) * b = 0 ≠ -d = a * (b * b)`). -/
theorem exists_not_mul_assoc_J49 (K : Type u) [CommRing K] [Nontrivial K] :
    ∃ x y z : J49 K, (x * y) * z ≠ x * (y * z) :=
  ⟨j49Basis K 0, j49Basis K 1, j49Basis K 1, fun h ↦ by
    have h3 := congrArg (fun u : J49 K ↦ u.val 3) h
    simp at h3⟩

/-! ### `J410`: `a^2 = c, b^2 = -c, a ∘ c = d, b ∘ c = d, a ∘ b = d` -/

/-- Bilinear multiplication map on `Fin 4 → K` for `J410 K` (`a^2 = c`, `b^2 = -c`, `a ∘ c = d`,
`b ∘ c = d`, `a ∘ b = d`). -/
def j410Mul (K : Type u) [CommRing K] : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  singleBilin 2 (bilCoord K 0 0 - bilCoord K 1 1) +
    singleBilin 3 (symmCoord K 0 2 + symmCoord K 1 2 + symmCoord K 0 1)
@[simp] theorem j410Mul_apply_0 {K : Type u} [CommRing K] (x y : Fin 4 → K) :
    j410Mul K x y 0 = 0 := by simp [j410Mul, singleBilin, bilCoord, symmCoord]
@[simp] theorem j410Mul_apply_1 {K : Type u} [CommRing K] (x y : Fin 4 → K) :
    j410Mul K x y 1 = 0 := by simp [j410Mul, singleBilin, bilCoord, symmCoord]
@[simp] theorem j410Mul_apply_2 {K : Type u} [CommRing K] (x y : Fin 4 → K) :
    j410Mul K x y 2 = x 0 * y 0 - x 1 * y 1 := by simp [j410Mul, singleBilin, bilCoord, symmCoord]
@[simp] theorem j410Mul_apply_3 {K : Type u} [CommRing K] (x y : Fin 4 → K) :
    j410Mul K x y 3 = x 0 * y 2 + x 2 * y 0 + x 1 * y 2 + x 2 * y 1 + x 0 * y 1 + x 1 * y 0 := by
  simp [j410Mul, singleBilin, bilCoord, symmCoord]; ring
/-- Symmetry of `j410Mul K`. -/
theorem j410Mul_symm (K : Type u) [CommRing K] (x y : Fin 4 → K) :
    j410Mul K x y = j410Mul K y x := by ext i; fin_cases i <;> simp <;> ring
/-- The 4-dimensional non-associative nilpotent Jordan algebra `J410 K`. -/
abbrev J410 (K : Type u) [CommRing K] : Type u := BilinAlg (j410Mul K)
/-- Commutative non-unital non-associative ring instance on `J410 K`. -/
instance instNonUnitalNonAssocCommRingJ410 (K : Type u) [CommRing K] :
    NonUnitalNonAssocCommRing (J410 K) := bilinAlgCommRingOfSymm (j410Mul_symm K)
/-- Commutative Jordan algebra instance on `J410 K`. -/
instance instIsCommJordanJ410 (K : Type u) [CommRing K] : IsCommJordan (J410 K) :=
  bilinAlgIsCommJordanOf (j410Mul_symm K) fun x y ↦ by ext i; fin_cases i <;> simp
/-- `J410 K` is finite-dimensional over `K`. -/
instance instModuleFiniteJ410 (K : Type u) [CommRing K] : Module.Finite K (J410 K) :=
  Module.Finite.equiv (toBilinAlg (j410Mul K))
/-- Standard `K`-basis of `J410 K`. -/
noncomputable def j410Basis (K : Type u) [CommRing K] : Module.Basis (Fin 4) K (J410 K) :=
  finBasisOfBilinAlg (j410Mul K)
@[simp] theorem j410Basis_val {K : Type u} [CommRing K] (i : Fin 4) :
    (j410Basis K i).val = Pi.single i 1 := finBasisOfBilinAlg_val _ i
@[simp] theorem j410Basis_repr {K : Type u} [CommRing K] (x : J410 K) (i : Fin 4) :
    (j410Basis K).repr x i = x.val i := finBasisOfBilinAlg_repr _ x i
/-- `Module.finrank K (J410 K) = 4`. -/
theorem finrank_J410 (K : Type u) [CommRing K] [StrongRankCondition K] :
    Module.finrank K (J410 K) = 4 := finrank_of_basis (j410Basis K)
/-- `J410 K` is not associative when `K` is nontrivial (`(a * b) * b = 0 ≠ -d = a * (b * b)`). -/
theorem exists_not_mul_assoc_J410 (K : Type u) [CommRing K] [Nontrivial K] :
    ∃ x y z : J410 K, (x * y) * z ≠ x * (y * z) :=
  ⟨j410Basis K 0, j410Basis K 1, j410Basis K 1, fun h ↦ by
    have h3 := congrArg (fun u : J410 K ↦ u.val 3) h
    simp at h3⟩

/-! ### `J411`: `a^2 = b, a ∘ b = c, a ∘ c = d, b^2 = d` -/

/-- Bilinear multiplication map on `Fin 4 → K` for `J411 K` (`a^2 = b`, `a ∘ b = c`, `a ∘ c = d`,
`b^2 = d`). -/
def j411Mul (K : Type u) [CommRing K] : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  singleBilin 1 (bilCoord K 0 0) + singleBilin 2 (symmCoord K 0 1) +
    singleBilin 3 (symmCoord K 0 2 + bilCoord K 1 1)
@[simp] theorem j411Mul_apply_0 {K : Type u} [CommRing K] (x y : Fin 4 → K) :
    j411Mul K x y 0 = 0 := by simp [j411Mul, singleBilin, bilCoord, symmCoord]
@[simp] theorem j411Mul_apply_1 {K : Type u} [CommRing K] (x y : Fin 4 → K) :
    j411Mul K x y 1 = x 0 * y 0 := by simp [j411Mul, singleBilin, bilCoord, symmCoord]
@[simp] theorem j411Mul_apply_2 {K : Type u} [CommRing K] (x y : Fin 4 → K) :
    j411Mul K x y 2 = x 0 * y 1 + x 1 * y 0 := by simp [j411Mul, singleBilin, bilCoord, symmCoord]
@[simp] theorem j411Mul_apply_3 {K : Type u} [CommRing K] (x y : Fin 4 → K) :
    j411Mul K x y 3 = x 0 * y 2 + x 2 * y 0 + x 1 * y 1 := by
  simp [j411Mul, singleBilin, bilCoord, symmCoord]
/-- Symmetry of `j411Mul K`. -/
theorem j411Mul_symm (K : Type u) [CommRing K] (x y : Fin 4 → K) :
    j411Mul K x y = j411Mul K y x := by ext i; fin_cases i <;> simp <;> ring
/-- The 4-dimensional nilpotent Jordan algebra `J411 K`. -/
abbrev J411 (K : Type u) [CommRing K] : Type u := BilinAlg (j411Mul K)
/-- Commutative non-unital non-associative ring instance on `J411 K`. -/
instance instNonUnitalNonAssocCommRingJ411 (K : Type u) [CommRing K] :
    NonUnitalNonAssocCommRing (J411 K) := bilinAlgCommRingOfSymm (j411Mul_symm K)
/-- `J411 K` is associative. -/
theorem mul_assoc_J411 {K : Type u} [CommRing K] (x y z : J411 K) : (x * y) * z = x * (y * z) :=
  bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp <;> ring
/-- Commutative Jordan algebra instance on `J411 K`. -/
instance instIsCommJordanJ411 (K : Type u) [CommRing K] : IsCommJordan (J411 K) :=
  isCommJordan_of_assoc (j411Mul_symm K) mul_assoc_J411
/-- `J411 K` is finite-dimensional over `K`. -/
instance instModuleFiniteJ411 (K : Type u) [CommRing K] : Module.Finite K (J411 K) :=
  Module.Finite.equiv (toBilinAlg (j411Mul K))
/-- Standard `K`-basis of `J411 K`. -/
noncomputable def j411Basis (K : Type u) [CommRing K] : Module.Basis (Fin 4) K (J411 K) :=
  finBasisOfBilinAlg (j411Mul K)
@[simp] theorem j411Basis_val {K : Type u} [CommRing K] (i : Fin 4) :
    (j411Basis K i).val = Pi.single i 1 := finBasisOfBilinAlg_val _ i
@[simp] theorem j411Basis_repr {K : Type u} [CommRing K] (x : J411 K) (i : Fin 4) :
    (j411Basis K).repr x i = x.val i := finBasisOfBilinAlg_repr _ x i
/-- `Module.finrank K (J411 K) = 4`. -/
theorem finrank_J411 (K : Type u) [CommRing K] [StrongRankCondition K] :
    Module.finrank K (J411 K) = 4 := finrank_of_basis (j411Basis K)

/-! ### `J412`: `a^2 = c, a ∘ b = d` -/

/-- Bilinear multiplication map on `Fin 4 → K` for `J412 K` (`a^2 = c`, `a ∘ b = d`). -/
def j412Mul (K : Type u) [CommRing K] : (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  singleBilin 2 (bilCoord K 0 0) + singleBilin 3 (symmCoord K 0 1)
@[simp] theorem j412Mul_apply_0 {K : Type u} [CommRing K] (x y : Fin 4 → K) :
    j412Mul K x y 0 = 0 := by simp [j412Mul, singleBilin, bilCoord, symmCoord]
@[simp] theorem j412Mul_apply_1 {K : Type u} [CommRing K] (x y : Fin 4 → K) :
    j412Mul K x y 1 = 0 := by simp [j412Mul, singleBilin, bilCoord, symmCoord]
@[simp] theorem j412Mul_apply_2 {K : Type u} [CommRing K] (x y : Fin 4 → K) :
    j412Mul K x y 2 = x 0 * y 0 := by simp [j412Mul, singleBilin, bilCoord, symmCoord]
@[simp] theorem j412Mul_apply_3 {K : Type u} [CommRing K] (x y : Fin 4 → K) :
    j412Mul K x y 3 = x 0 * y 1 + x 1 * y 0 := by simp [j412Mul, singleBilin, bilCoord, symmCoord]
/-- Symmetry of `j412Mul K`. -/
theorem j412Mul_symm (K : Type u) [CommRing K] (x y : Fin 4 → K) :
    j412Mul K x y = j412Mul K y x := by ext i; fin_cases i <;> simp <;> ring
/-- The 4-dimensional nilpotent Jordan algebra `J412 K` (`a^2 = c`, `a ∘ b = d`). -/
abbrev J412 (K : Type u) [CommRing K] : Type u := BilinAlg (j412Mul K)
/-- Commutative non-unital non-associative ring instance on `J412 K`. -/
instance instNonUnitalNonAssocCommRingJ412 (K : Type u) [CommRing K] :
    NonUnitalNonAssocCommRing (J412 K) := bilinAlgCommRingOfSymm (j412Mul_symm K)
/-- `J412 K` is associative. -/
theorem mul_assoc_J412 {K : Type u} [CommRing K] (x y z : J412 K) : (x * y) * z = x * (y * z) :=
  bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp
/-- Commutative Jordan algebra instance on `J412 K`. -/
instance instIsCommJordanJ412 (K : Type u) [CommRing K] : IsCommJordan (J412 K) :=
  isCommJordan_of_assoc (j412Mul_symm K) mul_assoc_J412
/-- `J412 K` is finite-dimensional over `K`. -/
instance instModuleFiniteJ412 (K : Type u) [CommRing K] : Module.Finite K (J412 K) :=
  Module.Finite.equiv (toBilinAlg (j412Mul K))
/-- Standard `K`-basis of `J412 K`. -/
noncomputable def j412Basis (K : Type u) [CommRing K] : Module.Basis (Fin 4) K (J412 K) :=
  finBasisOfBilinAlg (j412Mul K)
@[simp] theorem j412Basis_val {K : Type u} [CommRing K] (i : Fin 4) :
    (j412Basis K i).val = Pi.single i 1 := finBasisOfBilinAlg_val _ i
@[simp] theorem j412Basis_repr {K : Type u} [CommRing K] (x : J412 K) (i : Fin 4) :
    (j412Basis K).repr x i = x.val i := finBasisOfBilinAlg_repr _ x i
/-- `Module.finrank K (J412 K) = 4`. -/
theorem finrank_J412 (K : Type u) [CommRing K] [StrongRankCondition K] :
    Module.finrank K (J412 K) = 4 := finrank_of_basis (j412Basis K)

/-! ### `J413`: `a^2 = c, b^2 = α c, a ∘ b = d` -/

/-- Bilinear multiplication map on `Fin 4 → K` for `J413 K α` (`a^2 = c`, `b^2 = α c`,
`a ∘ b = d`). -/
def j413Mul (K : Type u) [CommRing K] (α : K) :
    (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  singleBilin 2 (bilCoord K 0 0 + α • bilCoord K 1 1) + singleBilin 3 (symmCoord K 0 1)
@[simp] theorem j413Mul_apply_0 {K : Type u} [CommRing K] (α : K) (x y : Fin 4 → K) :
    j413Mul K α x y 0 = 0 := by simp [j413Mul, singleBilin, bilCoord, symmCoord]
@[simp] theorem j413Mul_apply_1 {K : Type u} [CommRing K] (α : K) (x y : Fin 4 → K) :
    j413Mul K α x y 1 = 0 := by simp [j413Mul, singleBilin, bilCoord, symmCoord]
@[simp] theorem j413Mul_apply_2 {K : Type u} [CommRing K] (α : K) (x y : Fin 4 → K) :
    j413Mul K α x y 2 = x 0 * y 0 + α * (x 1 * y 1) := by
  simp [j413Mul, singleBilin, bilCoord, symmCoord]
@[simp] theorem j413Mul_apply_3 {K : Type u} [CommRing K] (α : K) (x y : Fin 4 → K) :
    j413Mul K α x y 3 = x 0 * y 1 + x 1 * y 0 := by
  simp [j413Mul, singleBilin, bilCoord, symmCoord]
/-- Symmetry of `j413Mul K α`. -/
theorem j413Mul_symm (K : Type u) [CommRing K] (α : K) (x y : Fin 4 → K) :
    j413Mul K α x y = j413Mul K α y x := by ext i; fin_cases i <;> simp <;> ring
/-- The 4-dimensional nilpotent Jordan algebra family `J413 K α` (`a^2 = c`, `b^2 = α c`,
`a ∘ b = d`). -/
abbrev J413 (K : Type u) [CommRing K] (α : K) : Type u := BilinAlg (j413Mul K α)
/-- Commutative non-unital non-associative ring instance on `J413 K α`. -/
instance instNonUnitalNonAssocCommRingJ413 (K : Type u) [CommRing K] (α : K) :
    NonUnitalNonAssocCommRing (J413 K α) := bilinAlgCommRingOfSymm (j413Mul_symm K α)
/-- `J413 K α` is associative. -/
theorem mul_assoc_J413 {K : Type u} [CommRing K] (α : K) (x y z : J413 K α) :
    (x * y) * z = x * (y * z) := bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp
/-- Commutative Jordan algebra instance on `J413 K α`. -/
instance instIsCommJordanJ413 (K : Type u) [CommRing K] (α : K) : IsCommJordan (J413 K α) :=
  isCommJordan_of_assoc (j413Mul_symm K α) (mul_assoc_J413 α)
/-- `J413 K α` is finite-dimensional over `K`. -/
instance instModuleFiniteJ413 (K : Type u) [CommRing K] (α : K) : Module.Finite K (J413 K α) :=
  Module.Finite.equiv (toBilinAlg (j413Mul K α))
/-- Standard `K`-basis of `J413 K α`. -/
noncomputable def j413Basis (K : Type u) [CommRing K] (α : K) :
    Module.Basis (Fin 4) K (J413 K α) := finBasisOfBilinAlg (j413Mul K α)
@[simp] theorem j413Basis_val {K : Type u} [CommRing K] (α : K) (i : Fin 4) :
    (j413Basis K α i).val = Pi.single i 1 := finBasisOfBilinAlg_val _ i
@[simp] theorem j413Basis_repr {K : Type u} [CommRing K] (α : K) (x : J413 K α) (i : Fin 4) :
    (j413Basis K α).repr x i = x.val i := finBasisOfBilinAlg_repr _ x i
/-- `Module.finrank K (J413 K α) = 4`. -/
theorem finrank_J413 (K : Type u) [CommRing K] [StrongRankCondition K] (α : K) :
    Module.finrank K (J413 K α) = 4 := finrank_of_basis (j413Basis K α)

end Papers.arxiv_1301_6349
