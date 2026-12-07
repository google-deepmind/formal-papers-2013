module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Hegazi, H. Abdelwahab, "Construction
   of Nilpotent Jordan Algebras Over any Arbitrary Fields", arXiv:1301.6349v4,
   https://arxiv.org/abs/1301.6349. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1301_6349.ModelsDimFour

import Mathlib.Tactic.FinCases

/-!
# Structural Properties of Four-Dimensional Nilpotent Jordan Algebras

Nilpotency, annihilators, square submodules, and central-component criteria for the 13
four-dimensional models `J41`..`J413`.

## Main declarations

- `isNilpotent_J41` through `isNilpotent_J413`
- `annihilator_J41`..`annihilator_J413` and `finrank_annihilator_J41`..`finrank_annihilator_J413`
- `squareSubmodule_J41`..`squareSubmodule_J413` and
  `finrank_squareSubmodule_J41`..`finrank_squareSubmodule_J413`
- `hasCentralComponent_J41`..`hasCentralComponent_J44` and
  `not_hasCentralComponent_J45`..`not_hasCentralComponent_J413`

## Source correspondence

- `main.tex` (`arXiv:1301.6349v4`, Section 7.4): central-component
  split `J_{4,1}`..`J_{4,4}` and non-split classification `J_{4,5}`..`J_{4,13}`.

## Formalization Notes

None (note `α ≠ 0` is required for `annihilator_J43`, `annihilator_J45`, `annihilator_J48`,
`not_hasCentralComponent_J45`, and `not_hasCentralComponent_J48`).
-/

public section

namespace Papers.arxiv_1301_6349

open CommJordan
open LinearMap (BilinAlg)
open NonAssocAlgebra (annihilator squareSubmodule)

universe u

section Helpers
open NonAssocAlgebra (lowerPower lowerPower_two lowerPower_eq_iSup squareSubmodule_def
  mulSubmodule_le_iff mem_annihilator_iff mul_mem_squareSubmodule)
private theorem bilinAlg_ext_fin {K : Type u} [CommRing K] {n : ℕ}
    {μ : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K)} {x y : BilinAlg μ}
    (h : ∀ i : Fin n, x.val i = y.val i) : x = y := BilinAlg.ext (funext h)
private noncomputable def basisCoordKer {K : Type u} [CommRing K] {A : Type*} [AddCommGroup A]
    [Module K A] (b : Module.Basis (Fin 4) K A) (i : Fin 4) : Submodule K A :=
  LinearMap.ker (b.coord i)
private theorem mem_basisCoordKer {K : Type u} [CommRing K] {A : Type*} [AddCommGroup A]
    [Module K A] (b : Module.Basis (Fin 4) K A) (i : Fin 4) (x : A) :
    x ∈ basisCoordKer b i ↔ b.repr x i = 0 := by
  simp [basisCoordKer]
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
private theorem isNilpotent_fin4_two_step {K : Type u} [CommRing K] {A : Type*}
    [NonUnitalNonAssocCommRing A] [Module K A] (b : Module.Basis (Fin 4) K A)
    {f : A → Fin 4 → K} (hf : ∀ x i, b.repr x i = f x i) (i₀ i₁ j₀ j₁ j₂ : Fin 4)
    (hsq : ∀ x y : A, f (x * y) i₀ = 0 ∧ f (x * y) i₁ = 0)
    (hm : ∀ u v : A, f u i₀ = 0 → f u i₁ = 0 →
      (f (u * v) j₀ = 0 ∧ f (u * v) j₁ = 0) ∧ f (u * v) j₂ = 0)
    (h22 : ∀ x y : A, f x i₀ = 0 → f x i₁ = 0 → f y i₀ = 0 → f y i₁ = 0 → x * y = 0)
    (h3 : ∀ x y : A, f x j₀ = 0 → f x j₁ = 0 → f x j₂ = 0 → x * y = 0) :
    NonAssocAlgebra.IsNilpotent K A := by
  let S₁ : Submodule K A := basisCoordKer b i₀ ⊓ basisCoordKer b i₁
  let S₂ : Submodule K A := basisCoordKer b j₀ ⊓ basisCoordKer b j₁ ⊓ basisCoordKer b j₂
  have hp2 : lowerPower K A 2 ≤ S₁ :=
    (lowerPower_two K A).symm ▸ (squareSubmodule_def K A).symm ▸
      mulSubmodule_le_iff.mpr fun x _ y _ ↦ by
        simp only [S₁, Submodule.mem_inf, mem_basisCoordKer, hf]
        exact hsq x y
  have hp3 : lowerPower K A 3 ≤ S₂ := by
    refine (lowerPower_eq_iSup K A (by omega)).trans_le (iSup₂_le fun i hi ↦ ?_)
    simp only [Finset.mem_Ico] at hi; rw [mulSubmodule_le_iff]; intro x hx y hy
    have hmul : ∀ u ∈ S₁, ∀ v : A, u * v ∈ S₂ := fun u hu v ↦ by
      simp only [S₁, S₂, Submodule.mem_inf, mem_basisCoordKer, hf] at hu ⊢
      exact hm u v hu.1 hu.2
    rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
    · rw [mul_comm]; exact hmul y (hp2 hy) x
    · exact hmul x (hp2 hx) y
  refine ⟨4, by omega, (lowerPower_eq_iSup K A (by omega)).trans <| eq_bot_iff.mpr <|
    iSup₂_le fun i hi ↦ ?_⟩
  simp only [Finset.mem_Ico] at hi; rw [mulSubmodule_le_iff]
  intro x hx y hy; rw [Submodule.mem_bot]
  have hm1 : ∀ z ∈ S₁, f z i₀ = 0 ∧ f z i₁ = 0 := fun z hz ↦ by
    simpa only [S₁, Submodule.mem_inf, mem_basisCoordKer, hf] using hz
  have hm2 : ∀ z ∈ S₂, (f z j₀ = 0 ∧ f z j₁ = 0) ∧ f z j₂ = 0 := fun z hz ↦ by
    simpa only [S₂, Submodule.mem_inf, mem_basisCoordKer, hf] using hz
  rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl
  · have h := hm2 y (hp3 hy); rw [mul_comm]; exact h3 y x h.1.1 h.1.2 h.2
  · have hx' := hm1 x (hp2 hx); have hy' := hm1 y (hp2 hy)
    exact h22 x y hx'.1 hx'.2 hy'.1 hy'.2
  · have h := hm2 x (hp3 hx); exact h3 x y h.1.1 h.1.2 h.2
private theorem isNilpotent_of_three_step {K : Type u} [CommRing K] {A : Type*}
    [NonUnitalNonAssocCommRing A] [Module K A] (S₁ S₂ S₃ : Submodule K A)
    (hsq : squareSubmodule K A ≤ S₁) (hm1 : ∀ u ∈ S₁, ∀ v : A, u * v ∈ S₂)
    (hm2 : ∀ u ∈ S₂, ∀ v : A, u * v ∈ S₃) (h22 : ∀ x ∈ S₁, ∀ y ∈ S₁, x * y ∈ S₃)
    (h23 : ∀ x ∈ S₁, ∀ y ∈ S₂, x * y = 0) (h4 : ∀ x ∈ S₃, ∀ y : A, x * y = 0) :
    NonAssocAlgebra.IsNilpotent K A := by
  have hp2 : lowerPower K A 2 ≤ S₁ := (lowerPower_two K A).symm ▸ hsq
  have hp3 : lowerPower K A 3 ≤ S₂ := by
    refine (lowerPower_eq_iSup K A (by omega)).trans_le (iSup₂_le fun i hi ↦ ?_)
    simp only [Finset.mem_Ico] at hi; rw [mulSubmodule_le_iff]; intro x hx y hy
    rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
    · rw [mul_comm]; exact hm1 y (hp2 hy) x
    · exact hm1 x (hp2 hx) y
  have hp4 : lowerPower K A 4 ≤ S₃ := by
    refine (lowerPower_eq_iSup K A (by omega)).trans_le (iSup₂_le fun i hi ↦ ?_)
    simp only [Finset.mem_Ico] at hi; rw [mulSubmodule_le_iff]; intro x hx y hy
    rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl
    · rw [mul_comm]; exact hm2 y (hp3 hy) x
    · exact h22 x (hp2 hx) y (hp2 hy)
    · exact hm2 x (hp3 hx) y
  refine ⟨5, by omega, (lowerPower_eq_iSup K A (by omega)).trans <| eq_bot_iff.mpr <|
    iSup₂_le fun i hi ↦ ?_⟩
  simp only [Finset.mem_Ico] at hi; rw [mulSubmodule_le_iff]
  intro x hx y hy; rw [Submodule.mem_bot]
  rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl
  · rw [mul_comm]; exact h4 y (hp4 hy) x
  · exact h23 x (hp2 hx) y (hp3 hy)
  · rw [mul_comm]; exact h23 y (hp2 hy) x (hp3 hx)
  · exact h4 x (hp4 hx) y
private theorem mem_span_triple {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    {x a b c : M} :
    x ∈ Submodule.span K {a, b, c} ↔ ∃ r s t : K, r • a + s • b + t • c = x := by
  rw [Submodule.mem_span_insert]
  constructor
  · rintro ⟨r, y, hy, rfl⟩
    obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.mp hy
    exact ⟨r, s, t, by rw [add_assoc]⟩
  · rintro ⟨r, s, t, rfl⟩
    exact ⟨r, s • b + t • c, Submodule.mem_span_pair.mpr ⟨s, t, rfl⟩, add_assoc _ _ _⟩
private theorem annihilator_eq_top_of_mul_eq_zero {K : Type u} [CommRing K] {A : Type*}
    [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (hmul : ∀ x y : A, x * y = 0) : annihilator K A = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ mem_annihilator_iff.mpr fun y ↦ ⟨hmul x y, hmul y x⟩
private theorem squareSubmodule_eq_bot_of_mul_eq_zero {K : Type u} [CommRing K] {A : Type*}
    [NonUnitalNonAssocCommRing A] [Module K A] (hmul : ∀ x y : A, x * y = 0) :
    squareSubmodule K A = ⊥ :=
  eq_bot_iff.mpr <| (squareSubmodule_def K A).symm ▸
    mulSubmodule_le_iff.mpr fun x _ y _ ↦ (Submodule.mem_bot K).mpr (hmul x y)
private theorem annihilator_fin4_3 {K : Type u} [CommRing K] {A : Type*}
    [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis (Fin 4) K A) {f : A → Fin 4 → K} (hf : ∀ x i, b.repr x i = f x i)
    (h012 : ∀ x : A, (∀ y, x * y = 0) → f x 0 = 0 ∧ f x 1 = 0 ∧ f x 2 = 0)
    (h3 : ∀ y : A, b 3 * y = 0) : annihilator K A = Submodule.span K {b 3} := by
  ext x; rw [mem_annihilator_iff, Submodule.mem_span_singleton]
  refine ⟨fun hx ↦ ?_, fun ⟨r, hr⟩ y ↦ ?_⟩
  · have ⟨h0, h1, h2⟩ := h012 x fun y ↦ (hx y).1
    exact ⟨b.repr x 3, b.ext_elem fun i ↦ by fin_cases i <;> simp [hf, h0, h1, h2]⟩
  · subst hr
    have hxy : (r • b 3) * y = 0 := by rw [smul_mul_assoc, h3 y, smul_zero]
    exact ⟨hxy, (mul_comm y _).trans hxy⟩
private theorem annihilator_fin4_23 {K : Type u} [CommRing K] {A : Type*}
    [NonUnitalNonAssocCommRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis (Fin 4) K A) {f : A → Fin 4 → K} (hf : ∀ x i, b.repr x i = f x i)
    (h01 : ∀ x : A, (∀ y, x * y = 0) → f x 0 = 0 ∧ f x 1 = 0)
    (h2 : ∀ y : A, b 2 * y = 0) (h3 : ∀ y : A, b 3 * y = 0) :
    annihilator K A = Submodule.span K {b 2, b 3} := by
  ext x; rw [mem_annihilator_iff, Submodule.mem_span_pair]
  refine ⟨fun hx ↦ ?_, fun ⟨r, s, hr⟩ y ↦ ?_⟩
  · have ⟨h0, h1⟩ := h01 x fun y ↦ (hx y).1
    exact ⟨b.repr x 2, b.repr x 3, b.ext_elem fun i ↦ by fin_cases i <;> simp [hf, h0, h1]⟩
  · subst hr
    have hxy : (r • b 2 + s • b 3) * y = 0 := by
      rw [add_mul, smul_mul_assoc, smul_mul_assoc, h2 y, h3 y, smul_zero, smul_zero, add_zero]
    exact ⟨hxy, (mul_comm y _).trans hxy⟩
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
private theorem squareSubmodule_fin4_pair {K : Type u} [CommRing K] {A : Type*}
    [NonUnitalNonAssocCommRing A] [Module K A] (b : Module.Basis (Fin 4) K A)
    {f : A → Fin 4 → K} (hf : ∀ x i, b.repr x i = f x i)
    (i₀ i₁ j₀ j₁ : Fin 4) (hcov : ∀ k : Fin 4, k = i₀ ∨ k = i₁ ∨ k = j₀ ∨ k = j₁)
    (hij : i₀ ≠ i₁) (hj₀ : j₀ ≠ i₀ ∧ j₀ ≠ i₁) (hj₁ : j₁ ≠ i₀ ∧ j₁ ≠ i₁)
    (hzero : ∀ x y : A, f (x * y) j₀ = 0 ∧ f (x * y) j₁ = 0)
    (hg0 : ∃ x y : A, x * y = b i₀) (hg1 : ∃ x y : A, x * y = b i₁) :
    squareSubmodule K A = Submodule.span K {b i₀, b i₁} :=
  squareSubmodule_eq_span_pair (b i₀) (b i₁)
    (fun x y ↦ Submodule.mem_span_pair.mpr ⟨f (x * y) i₀, f (x * y) i₁, b.ext_elem fun k ↦ by
      have ⟨hz0, hz1⟩ := hzero x y
      rcases hcov k with rfl | rfl | rfl | rfl
      · simp [hf, hij.symm]
      · simp [hf, hij]
      · simp [hf, hj₀.1, hj₀.2, hz0]
      · simp [hf, hj₁.1, hj₁.2, hz1]⟩)
    hg0 hg1
private theorem squareSubmodule_eq_span_triple {K : Type u} [CommRing K] {A : Type*}
    [NonUnitalNonAssocCommRing A] [Module K A] (z₁ z₂ z₃ : A)
    (hmem : ∀ x y : A, x * y ∈ Submodule.span K {z₁, z₂, z₃})
    (hg1 : ∃ a b : A, a * b = z₁) (hg2 : ∃ a b : A, a * b = z₂)
    (hg3 : ∃ a b : A, a * b = z₃) :
    squareSubmodule K A = Submodule.span K {z₁, z₂, z₃} :=
  le_antisymm ((squareSubmodule_def K A).symm ▸ mulSubmodule_le_iff.mpr fun x _ y _ ↦ hmem x y)
    (Submodule.span_le.mpr fun z hz ↦ by
      rcases hz with rfl | rfl | rfl
      · rcases hg1 with ⟨a, b, rfl⟩; exact mul_mem_squareSubmodule a b
      · rcases hg2 with ⟨a, b, rfl⟩; exact mul_mem_squareSubmodule a b
      · rcases hg3 with ⟨a, b, rfl⟩; exact mul_mem_squareSubmodule a b)
private theorem finrank_span_basis_pair {K : Type u} [Field K] {ι M : Type*}
    [AddCommGroup M] [Module K M] (b : Module.Basis ι K M) {i j : ι} (hij : i ≠ j) :
    Module.finrank K (Submodule.span K {b i, b j}) = 2 := by
  have hinj : Function.Injective ![i, j] := fun a c hac ↦ by
    fin_cases a <;> fin_cases c <;> simp_all [hij.symm]
  have hr : Set.range (b ∘ ![i, j]) = {b i, b j} := by ext x; simp [Fin.exists_fin_two]; tauto
  rw [← hr, finrank_span_eq_card (b.linearIndependent.comp _ hinj), Fintype.card_fin]
private theorem finrank_span_basis_triple {K : Type u} [Field K] {ι M : Type*}
    [AddCommGroup M] [Module K M] (b : Module.Basis ι K M) {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Module.finrank K (Submodule.span K {b i, b j, b k}) = 3 := by
  have hinj : Function.Injective ![i, j, k] := fun a c hac ↦ by
    fin_cases a <;> fin_cases c <;> simp_all [hij.symm, hik.symm, hjk.symm]
  have hr : Set.range (b ∘ ![i, j, k]) = {b i, b j, b k} := by
    ext x; simp only [Set.mem_range, Function.comp_apply, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨a, ha⟩ ↦ by fin_cases a <;> simp [← ha], fun hx ↦ by
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩⟩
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

/-! ### `J41` through `J44`: Algebras with central component -/

/-- `J41 K` is nilpotent. -/
theorem isNilpotent_J41 (K : Type u) [CommRing K] : NonAssocAlgebra.IsNilpotent K (J41 K) :=
  isNilpotent_of_mul_eq_zero j41_mul_eq_zero
/-- `Z(J41 K) = ⊤`. -/
theorem annihilator_J41 (K : Type u) [CommRing K] : annihilator K (J41 K) = ⊤ :=
  annihilator_eq_top_of_mul_eq_zero j41_mul_eq_zero
/-- `dim Z(J41 K) = 4`. -/
theorem finrank_annihilator_J41 (K : Type u) [Field K] :
    Module.finrank K (annihilator K (J41 K)) = 4 := by
  rw [annihilator_J41, finrank_top, finrank_J41]
/-- `(J41 K)^2 = ⊥`. -/
theorem squareSubmodule_J41 (K : Type u) [CommRing K] : squareSubmodule K (J41 K) = ⊥ :=
  squareSubmodule_eq_bot_of_mul_eq_zero j41_mul_eq_zero
/-- `dim (J41 K)^2 = 0`. -/
theorem finrank_squareSubmodule_J41 (K : Type u) [Field K] :
    Module.finrank K (squareSubmodule K (J41 K)) = 0 := by rw [squareSubmodule_J41, finrank_bot]
/-- `J41 K` has a nonzero central component. -/
theorem hasCentralComponent_J41 (K : Type u) [Field K] : HasCentralComponent K (J41 K) :=
  hasCentralComponent_of_mul_eq_zero (j41Basis K) j41_mul_eq_zero

/-- `J42 K` is nilpotent. -/
theorem isNilpotent_J42 (K : Type u) [CommRing K] : NonAssocAlgebra.IsNilpotent K (J42 K) :=
  isNilpotent_of_mul_mul_eq_zero fun x y z ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp
/-- `Z(J42 K) = span K {b, c, d}`. -/
theorem annihilator_J42 (K : Type u) [CommRing K] :
    annihilator K (J42 K) = Submodule.span K {j42Basis K 1, j42Basis K 2, j42Basis K 3} := by
  ext x; rw [NonAssocAlgebra.mem_annihilator_iff, mem_span_triple]
  refine ⟨fun hx ↦ ?_, fun ⟨r, s, t, hr⟩ y ↦ ?_⟩
  · have h0 : x.val 0 = 0 := by simpa using congrArg (fun u : J42 K ↦ u.val 1) (hx (j42Basis K 0)).1
    exact ⟨x.val 1, x.val 2, x.val 3, bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp [h0]⟩
  · subst hr; exact ⟨bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp,
      bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp⟩
/-- `dim Z(J42 K) = 3`. -/
theorem finrank_annihilator_J42 (K : Type u) [Field K] :
    Module.finrank K (annihilator K (J42 K)) = 3 := by
  rw [annihilator_J42, finrank_span_basis_triple (j42Basis K) (by decide) (by decide) (by decide)]
/-- `(J42 K)^2 = span K {b}`. -/
theorem squareSubmodule_J42 (K : Type u) [CommRing K] :
    squareSubmodule K (J42 K) = Submodule.span K {j42Basis K 1} :=
  squareSubmodule_eq_span_singleton (j42Basis K 1) (fun x y ↦ Submodule.mem_span_singleton.mpr
    ⟨x.val 0 * y.val 0, bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp⟩)
    ⟨j42Basis K 0, j42Basis K 0, bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp⟩
/-- `dim (J42 K)^2 = 1`. -/
theorem finrank_squareSubmodule_J42 (K : Type u) [Field K] :
    Module.finrank K (squareSubmodule K (J42 K)) = 1 := by
  rw [squareSubmodule_J42, finrank_span_singleton ((j42Basis K).ne_zero 1)]
/-- `J42 K` has a nonzero central component. -/
theorem hasCentralComponent_J42 (K : Type u) [Field K] : HasCentralComponent K (J42 K) :=
  hasCentralComponent_of_notMem (z := j42Basis K 3)
    (annihilator_J42 K ▸ Submodule.subset_span (by simp))
    (by rw [squareSubmodule_J42, Submodule.mem_span_singleton]; rintro ⟨r, hr⟩
        simpa using congrArg (fun u : J42 K ↦ u.val 3) hr)

/-- `J43 K α` is nilpotent. -/
theorem isNilpotent_J43 (K : Type u) [CommRing K] (α : K) :
    NonAssocAlgebra.IsNilpotent K (J43 K α) :=
  isNilpotent_of_mul_mul_eq_zero fun x y z ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp
/-- For `α ≠ 0`, `Z(J43 K α) = span K {c, d}`. -/
theorem annihilator_J43 (K : Type u) [Field K] {α : K} (hα : α ≠ 0) :
    annihilator K (J43 K α) = Submodule.span K {j43Basis K α 2, j43Basis K α 3} :=
  annihilator_fin4_23 (j43Basis K α) (j43Basis_repr α)
    (fun _ hx ↦ ⟨by simpa using congrArg (fun u : J43 K α ↦ u.val 2) (hx (j43Basis K α 0)),
      by simpa [hα] using congrArg (fun u : J43 K α ↦ u.val 2) (hx (j43Basis K α 1))⟩)
    (fun _ ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp)
    (fun _ ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp)
/-- For `α ≠ 0`, `dim Z(J43 K α) = 2`. -/
theorem finrank_annihilator_J43 (K : Type u) [Field K] {α : K} (hα : α ≠ 0) :
    Module.finrank K (annihilator K (J43 K α)) = 2 := by
  rw [annihilator_J43 K hα, finrank_span_basis_pair (j43Basis K α) (by decide)]
/-- `(J43 K α)^2 = span K {c}`. -/
theorem squareSubmodule_J43 (K : Type u) [CommRing K] (α : K) :
    squareSubmodule K (J43 K α) = Submodule.span K {j43Basis K α 2} :=
  squareSubmodule_eq_span_singleton (j43Basis K α 2) (fun x y ↦ Submodule.mem_span_singleton.mpr
    ⟨x.val 0 * y.val 0 + α * (x.val 1 * y.val 1), bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp⟩)
    ⟨j43Basis K α 0, j43Basis K α 0, bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp⟩
/-- `dim (J43 K α)^2 = 1`. -/
theorem finrank_squareSubmodule_J43 (K : Type u) [Field K] (α : K) :
    Module.finrank K (squareSubmodule K (J43 K α)) = 1 := by
  rw [squareSubmodule_J43, finrank_span_singleton ((j43Basis K α).ne_zero 2)]
/-- `J43 K α` has a nonzero central component for every `α : K`. -/
theorem hasCentralComponent_J43 (K : Type u) [Field K] (α : K) :
    HasCentralComponent K (J43 K α) :=
  hasCentralComponent_of_notMem (z := j43Basis K α 3)
    (NonAssocAlgebra.mem_annihilator_iff.mpr fun _ ↦
      ⟨bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp,
       bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp⟩)
    (by rw [squareSubmodule_J43, Submodule.mem_span_singleton]; rintro ⟨r, hr⟩
        simpa using congrArg (fun u : J43 K α ↦ u.val 3) hr)

/-- `J44 K` is nilpotent. -/
theorem isNilpotent_J44 (K : Type u) [CommRing K] : NonAssocAlgebra.IsNilpotent K (J44 K) :=
  isNilpotent_fin4_two_step (j44Basis K) j44Basis_repr 0 0 0 1 3 (fun _ _ ↦ ⟨by simp, by simp⟩)
    (fun _ _ h0 _ ↦ ⟨⟨by simp, by simp [h0]⟩, by simp⟩)
    (fun _ _ hx0 _ hy0 _ ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp [hx0, hy0])
    (fun _ _ hx0 hx1 _ ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp [hx0, hx1])
/-- `Z(J44 K) = span K {c, d}`. -/
theorem annihilator_J44 (K : Type u) [CommRing K] :
    annihilator K (J44 K) = Submodule.span K {j44Basis K 2, j44Basis K 3} :=
  annihilator_fin4_23 (j44Basis K) j44Basis_repr
    (fun x hx ↦ by
      have h0 : x.val 0 = 0 := by simpa using congrArg (fun u : J44 K ↦ u.val 1) (hx (j44Basis K 0))
      exact ⟨h0, by simpa [h0] using congrArg (fun u : J44 K ↦ u.val 2) (hx (j44Basis K 0))⟩)
    (fun _ ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp)
    (fun _ ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp)
/-- `dim Z(J44 K) = 2`. -/
theorem finrank_annihilator_J44 (K : Type u) [Field K] :
    Module.finrank K (annihilator K (J44 K)) = 2 := by
  rw [annihilator_J44, finrank_span_basis_pair (j44Basis K) (by decide)]
/-- `(J44 K)^2 = span K {b, c}`. -/
theorem squareSubmodule_J44 (K : Type u) [CommRing K] :
    squareSubmodule K (J44 K) = Submodule.span K {j44Basis K 1, j44Basis K 2} :=
  squareSubmodule_fin4_pair (j44Basis K) j44Basis_repr 1 2 0 3
    (fun k ↦ by fin_cases k <;> simp) (by decide) (by decide) (by decide)
    (fun _ _ ↦ ⟨by simp, by simp⟩)
    ⟨j44Basis K 0, j44Basis K 0, bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp⟩
    ⟨j44Basis K 0, j44Basis K 1, bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp⟩
/-- `dim (J44 K)^2 = 2`. -/
theorem finrank_squareSubmodule_J44 (K : Type u) [Field K] :
    Module.finrank K (squareSubmodule K (J44 K)) = 2 := by
  rw [squareSubmodule_J44, finrank_span_basis_pair (j44Basis K) (by decide)]
/-- `J44 K` has a nonzero central component. -/
theorem hasCentralComponent_J44 (K : Type u) [Field K] : HasCentralComponent K (J44 K) :=
  hasCentralComponent_of_notMem (z := j44Basis K 3)
    (annihilator_J44 K ▸ Submodule.subset_span (by simp))
    (by rw [squareSubmodule_J44, Submodule.mem_span_pair]; rintro ⟨r, s, hr⟩
        simpa using congrArg (fun u : J44 K ↦ u.val 3) hr)

/-! ### `J45` through `J413`: Algebras without central component -/

/-- `J45 K α` is nilpotent. -/
theorem isNilpotent_J45 (K : Type u) [CommRing K] (α : K) :
    NonAssocAlgebra.IsNilpotent K (J45 K α) :=
  isNilpotent_of_mul_mul_eq_zero fun x y z ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp
/-- For `α ≠ 0`, `Z(J45 K α) = span K {d}`. -/
theorem annihilator_J45 (K : Type u) [Field K] {α : K} (hα : α ≠ 0) :
    annihilator K (J45 K α) = Submodule.span K {j45Basis K α 3} :=
  annihilator_fin4_3 (j45Basis K α) (j45Basis_repr α)
    (fun _ hx ↦ ⟨by simpa using congrArg (fun u : J45 K α ↦ u.val 3) (hx (j45Basis K α 0)),
      by simpa using congrArg (fun u : J45 K α ↦ u.val 3) (hx (j45Basis K α 1)),
      by simpa [hα] using congrArg (fun u : J45 K α ↦ u.val 3) (hx (j45Basis K α 2))⟩)
    (fun _ ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp)
/-- For `α ≠ 0`, `dim Z(J45 K α) = 1`. -/
theorem finrank_annihilator_J45 (K : Type u) [Field K] {α : K} (hα : α ≠ 0) :
    Module.finrank K (annihilator K (J45 K α)) = 1 := by
  rw [annihilator_J45 K hα, finrank_span_singleton ((j45Basis K α).ne_zero 3)]
/-- `(J45 K α)^2 = span K {d}`. -/
theorem squareSubmodule_J45 (K : Type u) [CommRing K] (α : K) :
    squareSubmodule K (J45 K α) = Submodule.span K {j45Basis K α 3} :=
  squareSubmodule_eq_span_singleton (j45Basis K α 3) (fun x y ↦ Submodule.mem_span_singleton.mpr
    ⟨x.val 0 * y.val 0 + x.val 1 * y.val 1 + α * (x.val 2 * y.val 2),
      bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp⟩)
    ⟨j45Basis K α 0, j45Basis K α 0, bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp⟩
/-- `dim (J45 K α)^2 = 1`. -/
theorem finrank_squareSubmodule_J45 (K : Type u) [Field K] (α : K) :
    Module.finrank K (squareSubmodule K (J45 K α)) = 1 := by
  rw [squareSubmodule_J45, finrank_span_singleton ((j45Basis K α).ne_zero 3)]
/-- For `α ≠ 0`, `J45 K α` has no nonzero central component. -/
theorem not_hasCentralComponent_J45 (K : Type u) [Field K] {α : K} (hα : α ≠ 0) :
    ¬ HasCentralComponent K (J45 K α) :=
  not_hasCentralComponent_of_le (by rw [annihilator_J45 K hα, squareSubmodule_J45])

/-- `J46 K` is nilpotent. -/
theorem isNilpotent_J46 (K : Type u) [CommRing K] : NonAssocAlgebra.IsNilpotent K (J46 K) :=
  isNilpotent_fin4_two_step (j46Basis K) j46Basis_repr 0 2 0 1 2 (fun _ _ ↦ ⟨by simp, by simp⟩)
    (fun _ _ h0 _ ↦ ⟨⟨by simp, by simp [h0]⟩, by simp⟩)
    (fun _ _ hx0 hx2 hy0 hy2 ↦
      bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp [hx0, hx2, hy0, hy2])
    (fun _ _ hx0 hx1 hx2 ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp [hx0, hx1, hx2])
/-- `Z(J46 K) = span K {d}`. -/
theorem annihilator_J46 (K : Type u) [CommRing K] :
    annihilator K (J46 K) = Submodule.span K {j46Basis K 3} :=
  annihilator_fin4_3 (j46Basis K) j46Basis_repr
    (fun _ hx ↦ ⟨by simpa using congrArg (fun u : J46 K ↦ u.val 1) (hx (j46Basis K 0)),
      by simpa using congrArg (fun u : J46 K ↦ u.val 3) (hx (j46Basis K 2)),
      by simpa using congrArg (fun u : J46 K ↦ u.val 3) (hx (j46Basis K 1))⟩)
    (fun _ ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp)
/-- `dim Z(J46 K) = 1`. -/
theorem finrank_annihilator_J46 (K : Type u) [Field K] :
    Module.finrank K (annihilator K (J46 K)) = 1 := by
  rw [annihilator_J46, finrank_span_singleton ((j46Basis K).ne_zero 3)]
/-- `(J46 K)^2 = span K {b, d}`. -/
theorem squareSubmodule_J46 (K : Type u) [CommRing K] :
    squareSubmodule K (J46 K) = Submodule.span K {j46Basis K 1, j46Basis K 3} :=
  squareSubmodule_fin4_pair (j46Basis K) j46Basis_repr 1 3 0 2
    (fun k ↦ by fin_cases k <;> simp) (by decide) (by decide) (by decide)
    (fun _ _ ↦ ⟨by simp, by simp⟩)
    ⟨j46Basis K 0, j46Basis K 0, bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp⟩
    ⟨j46Basis K 1, j46Basis K 2, bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp⟩
/-- `dim (J46 K)^2 = 2`. -/
theorem finrank_squareSubmodule_J46 (K : Type u) [Field K] :
    Module.finrank K (squareSubmodule K (J46 K)) = 2 := by
  rw [squareSubmodule_J46, finrank_span_basis_pair (j46Basis K) (by decide)]
/-- `J46 K` has no nonzero central component. -/
theorem not_hasCentralComponent_J46 (K : Type u) [Field K] : ¬ HasCentralComponent K (J46 K) :=
  not_hasCentralComponent_of_le <| by
    rw [annihilator_J46, squareSubmodule_J46]; exact Submodule.span_mono (by simp)

/-- `J47 K` is nilpotent. -/
theorem isNilpotent_J47 (K : Type u) [CommRing K] : NonAssocAlgebra.IsNilpotent K (J47 K) :=
  isNilpotent_fin4_two_step (j47Basis K) j47Basis_repr 0 2 0 1 2 (fun _ _ ↦ ⟨by simp, by simp⟩)
    (fun _ _ h0 _ ↦ ⟨⟨by simp, by simp [h0]⟩, by simp⟩)
    (fun _ _ hx0 hx2 hy0 hy2 ↦
      bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp [hx0, hx2, hy0, hy2])
    (fun _ _ hx0 hx1 hx2 ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp [hx0, hx1, hx2])
/-- `Z(J47 K) = span K {d}`. -/
theorem annihilator_J47 (K : Type u) [CommRing K] :
    annihilator K (J47 K) = Submodule.span K {j47Basis K 3} :=
  annihilator_fin4_3 (j47Basis K) j47Basis_repr
    (fun x hx ↦ by
      have h0 : x.val 0 = 0 := by simpa using congrArg (fun u : J47 K ↦ u.val 1) (hx (j47Basis K 0))
      exact ⟨h0, by simpa [h0] using congrArg (fun u : J47 K ↦ u.val 3) (hx (j47Basis K 0)),
        by simpa using congrArg (fun u : J47 K ↦ u.val 3) (hx (j47Basis K 2))⟩)
    (fun _ ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp)
/-- `dim Z(J47 K) = 1`. -/
theorem finrank_annihilator_J47 (K : Type u) [Field K] :
    Module.finrank K (annihilator K (J47 K)) = 1 := by
  rw [annihilator_J47, finrank_span_singleton ((j47Basis K).ne_zero 3)]
/-- `(J47 K)^2 = span K {b, d}`. -/
theorem squareSubmodule_J47 (K : Type u) [CommRing K] :
    squareSubmodule K (J47 K) = Submodule.span K {j47Basis K 1, j47Basis K 3} :=
  squareSubmodule_fin4_pair (j47Basis K) j47Basis_repr 1 3 0 2
    (fun k ↦ by fin_cases k <;> simp) (by decide) (by decide) (by decide)
    (fun _ _ ↦ ⟨by simp, by simp⟩)
    ⟨j47Basis K 0, j47Basis K 0, bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp⟩
    ⟨j47Basis K 2, j47Basis K 2, bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp⟩
/-- `dim (J47 K)^2 = 2`. -/
theorem finrank_squareSubmodule_J47 (K : Type u) [Field K] :
    Module.finrank K (squareSubmodule K (J47 K)) = 2 := by
  rw [squareSubmodule_J47, finrank_span_basis_pair (j47Basis K) (by decide)]
/-- `J47 K` has no nonzero central component. -/
theorem not_hasCentralComponent_J47 (K : Type u) [Field K] : ¬ HasCentralComponent K (J47 K) :=
  not_hasCentralComponent_of_le <| by
    rw [annihilator_J47, squareSubmodule_J47]; exact Submodule.span_mono (by simp)

/-- `J48 K α` is nilpotent. -/
theorem isNilpotent_J48 (K : Type u) [CommRing K] (α : K) :
    NonAssocAlgebra.IsNilpotent K (J48 K α) :=
  isNilpotent_fin4_two_step (j48Basis K α) (j48Basis_repr α) 0 1 0 1 2
    (fun _ _ ↦ ⟨by simp, by simp⟩) (fun _ _ h0 h1 ↦ ⟨⟨by simp, by simp⟩, by simp [h0, h1]⟩)
    (fun _ _ hx0 hx1 hy0 hy1 ↦
      bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp [hx0, hx1, hy0, hy1])
    (fun _ _ hx0 hx1 hx2 ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp [hx0, hx1, hx2])
/-- For `α ≠ 0`, `Z(J48 K α) = span K {d}`. -/
theorem annihilator_J48 (K : Type u) [Field K] {α : K} (hα : α ≠ 0) :
    annihilator K (J48 K α) = Submodule.span K {j48Basis K α 3} :=
  annihilator_fin4_3 (j48Basis K α) (j48Basis_repr α)
    (fun x hx ↦ by
      have h0 : x.val 0 = 0 := by
        simpa using congrArg (fun u : J48 K α ↦ u.val 2) (hx (j48Basis K α 0))
      exact ⟨h0, by simpa [hα] using congrArg (fun u : J48 K α ↦ u.val 2) (hx (j48Basis K α 1)),
        by simpa [h0] using congrArg (fun u : J48 K α ↦ u.val 3) (hx (j48Basis K α 0))⟩)
    (fun _ ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp)
/-- For `α ≠ 0`, `dim Z(J48 K α) = 1`. -/
theorem finrank_annihilator_J48 (K : Type u) [Field K] {α : K} (hα : α ≠ 0) :
    Module.finrank K (annihilator K (J48 K α)) = 1 := by
  rw [annihilator_J48 K hα, finrank_span_singleton ((j48Basis K α).ne_zero 3)]
/-- `(J48 K α)^2 = span K {c, d}`. -/
theorem squareSubmodule_J48 (K : Type u) [CommRing K] (α : K) :
    squareSubmodule K (J48 K α) = Submodule.span K {j48Basis K α 2, j48Basis K α 3} :=
  squareSubmodule_fin4_pair (j48Basis K α) (j48Basis_repr α) 2 3 0 1
    (fun k ↦ by fin_cases k <;> simp) (by decide) (by decide) (by decide)
    (fun _ _ ↦ ⟨by simp, by simp⟩)
    ⟨j48Basis K α 0, j48Basis K α 0, bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp⟩
    ⟨j48Basis K α 0, j48Basis K α 2, bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp⟩
/-- `dim (J48 K α)^2 = 2`. -/
theorem finrank_squareSubmodule_J48 (K : Type u) [Field K] (α : K) :
    Module.finrank K (squareSubmodule K (J48 K α)) = 2 := by
  rw [squareSubmodule_J48, finrank_span_basis_pair (j48Basis K α) (by decide)]
/-- For `α ≠ 0`, `J48 K α` has no nonzero central component. -/
theorem not_hasCentralComponent_J48 (K : Type u) [Field K] {α : K} (hα : α ≠ 0) :
    ¬ HasCentralComponent K (J48 K α) :=
  not_hasCentralComponent_of_le <| by
    rw [annihilator_J48 K hα, squareSubmodule_J48]; exact Submodule.span_mono (by simp)

/-- `J49 K` is nilpotent. -/
theorem isNilpotent_J49 (K : Type u) [CommRing K] : NonAssocAlgebra.IsNilpotent K (J49 K) :=
  isNilpotent_fin4_two_step (j49Basis K) j49Basis_repr 0 1 0 1 2 (fun _ _ ↦ ⟨by simp, by simp⟩)
    (fun _ _ h0 h1 ↦ ⟨⟨by simp, by simp⟩, by simp [h0, h1]⟩)
    (fun _ _ hx0 hx1 hy0 hy1 ↦
      bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp [hx0, hx1, hy0, hy1])
    (fun _ _ hx0 hx1 hx2 ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp [hx0, hx1, hx2])
/-- `Z(J49 K) = span K {d}`. -/
theorem annihilator_J49 (K : Type u) [CommRing K] :
    annihilator K (J49 K) = Submodule.span K {j49Basis K 3} :=
  annihilator_fin4_3 (j49Basis K) j49Basis_repr
    (fun x hx ↦ by
      have h0 : x.val 0 = 0 := by simpa using congrArg (fun u : J49 K ↦ u.val 2) (hx (j49Basis K 0))
      have h1 : x.val 1 = 0 := by simpa using congrArg (fun u : J49 K ↦ u.val 2) (hx (j49Basis K 1))
      exact ⟨h0, h1, by
        simpa [h0, h1] using congrArg (fun u : J49 K ↦ u.val 3) (hx (j49Basis K 0))⟩)
    (fun _ ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp)
/-- `dim Z(J49 K) = 1`. -/
theorem finrank_annihilator_J49 (K : Type u) [Field K] :
    Module.finrank K (annihilator K (J49 K)) = 1 := by
  rw [annihilator_J49, finrank_span_singleton ((j49Basis K).ne_zero 3)]
/-- `(J49 K)^2 = span K {c, d}`. -/
theorem squareSubmodule_J49 (K : Type u) [CommRing K] :
    squareSubmodule K (J49 K) = Submodule.span K {j49Basis K 2, j49Basis K 3} :=
  squareSubmodule_fin4_pair (j49Basis K) j49Basis_repr 2 3 0 1
    (fun k ↦ by fin_cases k <;> simp) (by decide) (by decide) (by decide)
    (fun _ _ ↦ ⟨by simp, by simp⟩)
    ⟨j49Basis K 0, j49Basis K 0, bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp⟩
    ⟨j49Basis K 0, j49Basis K 2, bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp⟩
/-- `dim (J49 K)^2 = 2`. -/
theorem finrank_squareSubmodule_J49 (K : Type u) [Field K] :
    Module.finrank K (squareSubmodule K (J49 K)) = 2 := by
  rw [squareSubmodule_J49, finrank_span_basis_pair (j49Basis K) (by decide)]
/-- `J49 K` has no nonzero central component. -/
theorem not_hasCentralComponent_J49 (K : Type u) [Field K] : ¬ HasCentralComponent K (J49 K) :=
  not_hasCentralComponent_of_le <| by
    rw [annihilator_J49, squareSubmodule_J49]; exact Submodule.span_mono (by simp)

/-- `J410 K` is nilpotent. -/
theorem isNilpotent_J410 (K : Type u) [CommRing K] : NonAssocAlgebra.IsNilpotent K (J410 K) :=
  isNilpotent_fin4_two_step (j410Basis K) j410Basis_repr 0 1 0 1 2 (fun _ _ ↦ ⟨by simp, by simp⟩)
    (fun _ _ h0 h1 ↦ ⟨⟨by simp, by simp⟩, by simp [h0, h1]⟩)
    (fun _ _ hx0 hx1 hy0 hy1 ↦
      bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp [hx0, hx1, hy0, hy1])
    (fun _ _ hx0 hx1 hx2 ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp [hx0, hx1, hx2])
/-- `Z(J410 K) = span K {d}`. -/
theorem annihilator_J410 (K : Type u) [CommRing K] :
    annihilator K (J410 K) = Submodule.span K {j410Basis K 3} :=
  annihilator_fin4_3 (j410Basis K) j410Basis_repr
    (fun x hx ↦ by
      have h0 : x.val 0 = 0 := by
        simpa using congrArg (fun u : J410 K ↦ u.val 2) (hx (j410Basis K 0))
      have h1 : x.val 1 = 0 := by
        simpa using congrArg (fun u : J410 K ↦ u.val 2) (hx (j410Basis K 1))
      exact ⟨h0, h1, by
        simpa [h0, h1] using congrArg (fun u : J410 K ↦ u.val 3) (hx (j410Basis K 0))⟩)
    (fun _ ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp)
/-- `dim Z(J410 K) = 1`. -/
theorem finrank_annihilator_J410 (K : Type u) [Field K] :
    Module.finrank K (annihilator K (J410 K)) = 1 := by
  rw [annihilator_J410, finrank_span_singleton ((j410Basis K).ne_zero 3)]
/-- `(J410 K)^2 = span K {c, d}`. -/
theorem squareSubmodule_J410 (K : Type u) [CommRing K] :
    squareSubmodule K (J410 K) = Submodule.span K {j410Basis K 2, j410Basis K 3} :=
  squareSubmodule_fin4_pair (j410Basis K) j410Basis_repr 2 3 0 1
    (fun k ↦ by fin_cases k <;> simp) (by decide) (by decide) (by decide)
    (fun _ _ ↦ ⟨by simp, by simp⟩)
    ⟨j410Basis K 0, j410Basis K 0, bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp⟩
    ⟨j410Basis K 0, j410Basis K 2, bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp⟩
/-- `dim (J410 K)^2 = 2`. -/
theorem finrank_squareSubmodule_J410 (K : Type u) [Field K] :
    Module.finrank K (squareSubmodule K (J410 K)) = 2 := by
  rw [squareSubmodule_J410, finrank_span_basis_pair (j410Basis K) (by decide)]
/-- `J410 K` has no nonzero central component. -/
theorem not_hasCentralComponent_J410 (K : Type u) [Field K] : ¬ HasCentralComponent K (J410 K) :=
  not_hasCentralComponent_of_le <| by
    rw [annihilator_J410, squareSubmodule_J410]; exact Submodule.span_mono (by simp)

/-- `J411 K` is nilpotent (of index 5). -/
theorem isNilpotent_J411 (K : Type u) [CommRing K] : NonAssocAlgebra.IsNilpotent K (J411 K) :=
  isNilpotent_of_three_step (basisCoordKer (j411Basis K) 0)
    (basisCoordKer (j411Basis K) 0 ⊓ basisCoordKer (j411Basis K) 1)
    (basisCoordKer (j411Basis K) 0 ⊓ basisCoordKer (j411Basis K) 1 ⊓ basisCoordKer (j411Basis K) 2)
    ((NonAssocAlgebra.squareSubmodule_def K (J411 K)).symm ▸
      NonAssocAlgebra.mulSubmodule_le_iff.mpr fun x _ y _ ↦ by simp [mem_basisCoordKer])
    (fun u hu v ↦ by
      have h0 : u.val 0 = 0 := by simpa [mem_basisCoordKer] using hu
      simp [mem_basisCoordKer, h0])
    (fun u ⟨hu0, hu1⟩ v ↦ by
      have h0 : u.val 0 = 0 := by simpa [mem_basisCoordKer] using hu0
      have h1 : u.val 1 = 0 := by simpa [mem_basisCoordKer] using hu1
      simp [mem_basisCoordKer, h0, h1])
    (fun x hx y hy ↦ by
      have h0 : x.val 0 = 0 := by simpa [mem_basisCoordKer] using hx
      have k0 : y.val 0 = 0 := by simpa [mem_basisCoordKer] using hy
      simp [mem_basisCoordKer, h0, k0])
    (fun x hx y ⟨hy0, hy1⟩ ↦ bilinAlg_ext_fin fun i ↦ by
      have h0 : x.val 0 = 0 := by simpa [mem_basisCoordKer] using hx
      have k0 : y.val 0 = 0 := by simpa [mem_basisCoordKer] using hy0
      have k1 : y.val 1 = 0 := by simpa [mem_basisCoordKer] using hy1
      fin_cases i <;> simp [h0, k0, k1])
    (fun x ⟨⟨hx0, hx1⟩, hx2⟩ y ↦ bilinAlg_ext_fin fun i ↦ by
      have h0 : x.val 0 = 0 := by simpa [mem_basisCoordKer] using hx0
      have h1 : x.val 1 = 0 := by simpa [mem_basisCoordKer] using hx1
      have h2 : x.val 2 = 0 := by simpa [mem_basisCoordKer] using hx2
      fin_cases i <;> simp [h0, h1, h2])
/-- `Z(J411 K) = span K {d}`. -/
theorem annihilator_J411 (K : Type u) [CommRing K] :
    annihilator K (J411 K) = Submodule.span K {j411Basis K 3} :=
  annihilator_fin4_3 (j411Basis K) j411Basis_repr
    (fun x hx ↦ by
      have h0 : x.val 0 = 0 := by
        simpa using congrArg (fun u : J411 K ↦ u.val 1) (hx (j411Basis K 0))
      have h1 : x.val 1 = 0 := by
        simpa [h0] using congrArg (fun u : J411 K ↦ u.val 2) (hx (j411Basis K 0))
      exact ⟨h0, h1, by
        simpa [h0, h1] using congrArg (fun u : J411 K ↦ u.val 3) (hx (j411Basis K 0))⟩)
    (fun _ ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp)
/-- `dim Z(J411 K) = 1`. -/
theorem finrank_annihilator_J411 (K : Type u) [Field K] :
    Module.finrank K (annihilator K (J411 K)) = 1 := by
  rw [annihilator_J411, finrank_span_singleton ((j411Basis K).ne_zero 3)]
/-- `(J411 K)^2 = span K {b, c, d}`. -/
theorem squareSubmodule_J411 (K : Type u) [CommRing K] :
    squareSubmodule K (J411 K) = Submodule.span K {j411Basis K 1, j411Basis K 2, j411Basis K 3} :=
  squareSubmodule_eq_span_triple (j411Basis K 1) (j411Basis K 2) (j411Basis K 3)
    (fun x y ↦ mem_span_triple.mpr ⟨x.val 0 * y.val 0, x.val 0 * y.val 1 + x.val 1 * y.val 0,
      x.val 0 * y.val 2 + x.val 2 * y.val 0 + x.val 1 * y.val 1,
      bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp⟩)
    ⟨j411Basis K 0, j411Basis K 0, bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp⟩
    ⟨j411Basis K 0, j411Basis K 1, bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp⟩
    ⟨j411Basis K 0, j411Basis K 2, bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp⟩
/-- `dim (J411 K)^2 = 3`. -/
theorem finrank_squareSubmodule_J411 (K : Type u) [Field K] :
    Module.finrank K (squareSubmodule K (J411 K)) = 3 := by
  rw [squareSubmodule_J411,
    finrank_span_basis_triple (j411Basis K) (by decide) (by decide) (by decide)]
/-- `J411 K` has no nonzero central component. -/
theorem not_hasCentralComponent_J411 (K : Type u) [Field K] : ¬ HasCentralComponent K (J411 K) :=
  not_hasCentralComponent_of_le <| by
    rw [annihilator_J411, squareSubmodule_J411]; exact Submodule.span_mono (by simp)

/-- `J412 K` is nilpotent. -/
theorem isNilpotent_J412 (K : Type u) [CommRing K] : NonAssocAlgebra.IsNilpotent K (J412 K) :=
  isNilpotent_of_mul_mul_eq_zero fun x y z ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp
/-- `Z(J412 K) = span K {c, d}`. -/
theorem annihilator_J412 (K : Type u) [CommRing K] :
    annihilator K (J412 K) = Submodule.span K {j412Basis K 2, j412Basis K 3} :=
  annihilator_fin4_23 (j412Basis K) j412Basis_repr
    (fun x hx ↦ by
      have h0 : x.val 0 = 0 := by
        simpa using congrArg (fun u : J412 K ↦ u.val 2) (hx (j412Basis K 0))
      exact ⟨h0, by simpa [h0] using congrArg (fun u : J412 K ↦ u.val 3) (hx (j412Basis K 0))⟩)
    (fun _ ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp)
    (fun _ ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp)
/-- `dim Z(J412 K) = 2`. -/
theorem finrank_annihilator_J412 (K : Type u) [Field K] :
    Module.finrank K (annihilator K (J412 K)) = 2 := by
  rw [annihilator_J412, finrank_span_basis_pair (j412Basis K) (by decide)]
/-- `(J412 K)^2 = span K {c, d}`. -/
theorem squareSubmodule_J412 (K : Type u) [CommRing K] :
    squareSubmodule K (J412 K) = Submodule.span K {j412Basis K 2, j412Basis K 3} :=
  squareSubmodule_fin4_pair (j412Basis K) j412Basis_repr 2 3 0 1
    (fun k ↦ by fin_cases k <;> simp) (by decide) (by decide) (by decide)
    (fun _ _ ↦ ⟨by simp, by simp⟩)
    ⟨j412Basis K 0, j412Basis K 0, bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp⟩
    ⟨j412Basis K 0, j412Basis K 1, bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp⟩
/-- `dim (J412 K)^2 = 2`. -/
theorem finrank_squareSubmodule_J412 (K : Type u) [Field K] :
    Module.finrank K (squareSubmodule K (J412 K)) = 2 := by
  rw [squareSubmodule_J412, finrank_span_basis_pair (j412Basis K) (by decide)]
/-- `J412 K` has no nonzero central component. -/
theorem not_hasCentralComponent_J412 (K : Type u) [Field K] : ¬ HasCentralComponent K (J412 K) :=
  not_hasCentralComponent_of_le (by rw [annihilator_J412, squareSubmodule_J412])

/-- `J413 K α` is nilpotent. -/
theorem isNilpotent_J413 (K : Type u) [CommRing K] (α : K) :
    NonAssocAlgebra.IsNilpotent K (J413 K α) :=
  isNilpotent_of_mul_mul_eq_zero fun x y z ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp
/-- For every `α : K`, `Z(J413 K α) = span K {c, d}`. -/
theorem annihilator_J413 (K : Type u) [CommRing K] (α : K) :
    annihilator K (J413 K α) = Submodule.span K {j413Basis K α 2, j413Basis K α 3} :=
  annihilator_fin4_23 (j413Basis K α) (j413Basis_repr α)
    (fun _ hx ↦ ⟨by simpa using congrArg (fun u : J413 K α ↦ u.val 3) (hx (j413Basis K α 1)),
      by simpa using congrArg (fun u : J413 K α ↦ u.val 3) (hx (j413Basis K α 0))⟩)
    (fun _ ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp)
    (fun _ ↦ bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp)
/-- `dim Z(J413 K α) = 2`. -/
theorem finrank_annihilator_J413 (K : Type u) [Field K] (α : K) :
    Module.finrank K (annihilator K (J413 K α)) = 2 := by
  rw [annihilator_J413, finrank_span_basis_pair (j413Basis K α) (by decide)]
/-- `(J413 K α)^2 = span K {c, d}`. -/
theorem squareSubmodule_J413 (K : Type u) [CommRing K] (α : K) :
    squareSubmodule K (J413 K α) = Submodule.span K {j413Basis K α 2, j413Basis K α 3} :=
  squareSubmodule_fin4_pair (j413Basis K α) (j413Basis_repr α) 2 3 0 1
    (fun k ↦ by fin_cases k <;> simp) (by decide) (by decide) (by decide)
    (fun _ _ ↦ ⟨by simp, by simp⟩)
    ⟨j413Basis K α 0, j413Basis K α 0, bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp⟩
    ⟨j413Basis K α 0, j413Basis K α 1, bilinAlg_ext_fin fun i ↦ by fin_cases i <;> simp⟩
/-- `dim (J413 K α)^2 = 2`. -/
theorem finrank_squareSubmodule_J413 (K : Type u) [Field K] (α : K) :
    Module.finrank K (squareSubmodule K (J413 K α)) = 2 := by
  rw [squareSubmodule_J413, finrank_span_basis_pair (j413Basis K α) (by decide)]
/-- `J413 K α` has no nonzero central component for every `α : K`. -/
theorem not_hasCentralComponent_J413 (K : Type u) [Field K] (α : K) :
    ¬ HasCentralComponent K (J413 K α) :=
  not_hasCentralComponent_of_le (by rw [annihilator_J413, squareSubmodule_J413])

end Papers.arxiv_1301_6349
