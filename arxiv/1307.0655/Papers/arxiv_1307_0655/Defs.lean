module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eszter Gselmann, "On the modified entropy
   equation", arXiv:1307.0655, https://arxiv.org/abs/1307.0655. Original paper copyright (c)
   2013 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PaperLib.Analysis.FunctionalEquation.ConeHom

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions for the Modified Entropy Equation (`arXiv:1307.0655v1`)

Core domain predicates, symmetry predicates, functional equations, and Shannon-type normal forms
for Eszter Gselmann, *"On the modified entropy equation"* (`arXiv:1307.0655v1`).

## Main declarations

- `Papers.arxiv_1307_0655.IsSymmetric3`, `isSymmetric3_def`, `isSymmetric3_iff`:
  three-variable symmetry on a subset `I`.
- `Papers.arxiv_1307_0655.IsModifiedEntropyEqOn`, `isModifiedEntropyEqOn_def`,
  `isModifiedEntropyEqOn_iff`, `isModifiedEntropyEqOn_openPosOrthant_iff`:
  Gselmann's modified entropy equation
  `f x y z = f x (y + z) 0 + μ (y + z) * f 0 (y / (y + z)) (z / (y + z))`.
- `Papers.arxiv_1307_0655.aczelDomain`, `kaminskiMikusinskiDomain`,
  `kaminskiMikusinskiInterior`:
  three-variable domains `\mathcal{D}`, `S`, and `S^\circ` in `ℝ × ℝ × ℝ`.
- `Papers.arxiv_1307_0655.IsClassicalEntropyEqOn`, `IsPosHomog3On`, `shannonEntropy3`:
  the classical three-variable entropy equation, positive homogeneity of degree `1`, and the
  three-variable Shannon entropy form `x log x + y log y + z log z - (x + y + z) log (x + y + z)`.

## Source correspondence

- `main.tex`:
  - Equation (1.1) (lines 80–83): `IsModifiedEntropyEqOn`.
  - Equation (1.2) (lines 89–92): `IsModifiedEntropyEqOn` with `k = 1` and `μ = id`.
  - Equation (1.3) (lines 97–100) and Theorem 3.4 (lines 825–849):
    `aczelDomain`, `kaminskiMikusinskiDomain`, `IsClassicalEntropyEqOn`, `IsPosHomog3On`,
    `shannonEntropy3`.
  - Corollary 3.5 (lines 925–941): `kaminskiMikusinskiInterior`.
-/

public section

namespace Papers.arxiv_1307_0655

section ThreeVarEquations

/-- A three-variable real-valued function `f` is symmetric on `I` when it is invariant under
swapping its first two arguments and swapping its last two arguments (generating all `S₃`
permutations on `I ×ˢ I ×ˢ I`). -/
@[expose] def IsSymmetric3 {α : Type*} (I : Set α) (f : α → α → α → ℝ) : Prop :=
  ∀ ⦃x y z : α⦄, x ∈ I → y ∈ I → z ∈ I → f x y z = f y x z ∧ f x y z = f x z y

/-- Definitional equality for `IsSymmetric3`. -/
theorem isSymmetric3_def {α : Type*} (I : Set α) (f : α → α → α → ℝ) :
    IsSymmetric3 I f =
      ∀ ⦃x y z : α⦄, x ∈ I → y ∈ I → z ∈ I → f x y z = f y x z ∧ f x y z = f x z y :=
  rfl

/-- Characterization of `IsSymmetric3`. -/
@[simp]
theorem isSymmetric3_iff {α : Type*} {I : Set α} {f : α → α → α → ℝ} :
    IsSymmetric3 I f ↔
      ∀ ⦃x y z : α⦄, x ∈ I → y ∈ I → z ∈ I → f x y z = f y x z ∧ f x y z = f x z y :=
  Iff.rfl

theorem IsSymmetric3.swap_xy {α : Type*} {I : Set α} {f : α → α → α → ℝ}
    (hf : IsSymmetric3 I f) {x y z : α} (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) :
    f x y z = f y x z :=
  (hf hx hy hz).1

theorem IsSymmetric3.swap_yz {α : Type*} {I : Set α} {f : α → α → α → ℝ}
    (hf : IsSymmetric3 I f) {x y z : α} (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) :
    f x y z = f x z y :=
  (hf hx hy hz).2

theorem IsSymmetric3.swap_xz {α : Type*} {I : Set α} {f : α → α → α → ℝ}
    (hf : IsSymmetric3 I f) {x y z : α} (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) :
    f x y z = f z y x := by
  calc f x y z = f y x z := hf.swap_xy hx hy hz
    _ = f y z x := hf.swap_yz hy hx hz
    _ = f z y x := hf.swap_xy hy hz hx

theorem IsSymmetric3.cycle_xyz {α : Type*} {I : Set α} {f : α → α → α → ℝ}
    (hf : IsSymmetric3 I f) {x y z : α} (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) :
    f x y z = f y z x :=
  (hf.swap_xy hx hy hz).trans (hf.swap_yz hy hx hz)

theorem IsSymmetric3.cycle_xzy {α : Type*} {I : Set α} {f : α → α → α → ℝ}
    (hf : IsSymmetric3 I f) {x y z : α} (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) :
    f x y z = f z x y :=
  (hf.swap_yz hx hy hz).trans (hf.swap_xy hx hz hy)

theorem IsSymmetric3.mono {α : Type*} {I J : Set α} {f : α → α → α → ℝ}
    (hf : IsSymmetric3 J f) (hIJ : I ⊆ J) : IsSymmetric3 I f :=
  fun _ _ _ hx hy hz ↦ hf (hIJ hx) (hIJ hy) (hIJ hz)

/-- The **modified entropy equation** (Equation (1.1), `main.tex:80-83`) on a subset
`I ⊆ (ι → ℝ)`:
`f x y z = f x (y + z) 0 + μ (y + z) * f 0 (y / (y + z)) (z / (y + z))` for all `x, y, z ∈ I`. -/
@[expose] def IsModifiedEntropyEqOn {ι : Type*} (I : Set (ι → ℝ)) (μ : (ι → ℝ) → ℝ)
    (f : (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → ℝ) : Prop :=
  ∀ ⦃x y z : ι → ℝ⦄, x ∈ I → y ∈ I → z ∈ I →
    f x y z = f x (y + z) 0 + μ (y + z) * f 0 (y / (y + z)) (z / (y + z))

/-- Definitional equality for `IsModifiedEntropyEqOn`. -/
theorem isModifiedEntropyEqOn_def {ι : Type*} (I : Set (ι → ℝ)) (μ : (ι → ℝ) → ℝ)
    (f : (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → ℝ) :
    IsModifiedEntropyEqOn I μ f =
      ∀ ⦃x y z : ι → ℝ⦄, x ∈ I → y ∈ I → z ∈ I →
        f x y z = f x (y + z) 0 + μ (y + z) * f 0 (y / (y + z)) (z / (y + z)) :=
  rfl

/-- Characterization of `IsModifiedEntropyEqOn`. -/
@[simp]
theorem isModifiedEntropyEqOn_iff {ι : Type*} {I : Set (ι → ℝ)} {μ : (ι → ℝ) → ℝ}
    {f : (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → ℝ} :
    IsModifiedEntropyEqOn I μ f ↔
      ∀ ⦃x y z : ι → ℝ⦄, x ∈ I → y ∈ I → z ∈ I →
        f x y z = f x (y + z) 0 + μ (y + z) * f 0 (y / (y + z)) (z / (y + z)) :=
  Iff.rfl

/-- Characterization of `IsModifiedEntropyEqOn` on `Real.openPosOrthant ι`. -/
theorem isModifiedEntropyEqOn_openPosOrthant_iff {ι : Type*} {μ : (ι → ℝ) → ℝ}
    {f : (ι → ℝ) → (ι → ℝ) → (ι → ℝ) → ℝ} :
    IsModifiedEntropyEqOn (Real.openPosOrthant ι) μ f ↔
      ∀ ⦃x y z : ι → ℝ⦄,
        x ∈ Real.openPosOrthant ι → y ∈ Real.openPosOrthant ι → z ∈ Real.openPosOrthant ι →
          f x y z = f x (y + z) 0 + μ (y + z) * f 0 (y / (y + z)) (z / (y + z)) :=
  Iff.rfl

end ThreeVarEquations

section AczelEntropy

/-- Aczél's domain `\mathcal{D} = {(x, y, z) ∈ ℝ³ | x ≥ 0, y ≥ 0, z ≥ 0, x + y + z > 0}`. -/
@[expose] def aczelDomain : Set (ℝ × ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ 0 < p.1 + p.2.1 + p.2.2}

/-- Definitional equality for `aczelDomain`. -/
theorem aczelDomain_def :
    aczelDomain = {p : ℝ × ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ 0 < p.1 + p.2.1 + p.2.2} :=
  rfl

/-- Membership characterization for `aczelDomain`. -/
@[simp]
theorem mem_aczelDomain_iff {x y z : ℝ} :
    (x, y, z) ∈ aczelDomain ↔ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 < x + y + z :=
  Iff.rfl

/-- Kamiński–Mikusiński domain `S = {(x, y, z) ∈ ℝ³ | x ≥ 0, y ≥ 0, z ≥ 0, x y + y z + z x > 0}`
excluding triples where two or more coordinates vanish. -/
@[expose] def kaminskiMikusinskiDomain : Set (ℝ × ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ 0 < p.1 * p.2.1 + p.2.1 * p.2.2 + p.2.2 * p.1}

/-- Definitional equality for `kaminskiMikusinskiDomain`. -/
theorem kaminskiMikusinskiDomain_def :
    kaminskiMikusinskiDomain =
      {p : ℝ × ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧
        0 < p.1 * p.2.1 + p.2.1 * p.2.2 + p.2.2 * p.1} :=
  rfl

/-- Membership characterization for `kaminskiMikusinskiDomain`. -/
@[simp]
theorem mem_kaminskiMikusinskiDomain_iff {x y z : ℝ} :
    (x, y, z) ∈ kaminskiMikusinskiDomain ↔
      0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 < x * y + y * z + z * x :=
  Iff.rfl

/-- Open interior `S^\circ = {(x, y, z) ∈ ℝ³ | x > 0, y > 0, z > 0}` of
`kaminskiMikusinskiDomain`. -/
@[expose] def kaminskiMikusinskiInterior : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2}

/-- Definitional equality for `kaminskiMikusinskiInterior`. -/
theorem kaminskiMikusinskiInterior_def :
    kaminskiMikusinskiInterior = {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2} :=
  rfl

/-- Membership characterization for `kaminskiMikusinskiInterior`. -/
@[simp]
theorem mem_kaminskiMikusinskiInterior_iff {x y z : ℝ} :
    (x, y, z) ∈ kaminskiMikusinskiInterior ↔ 0 < x ∧ 0 < y ∧ 0 < z :=
  Iff.rfl

theorem kaminskiMikusinskiInterior_subset :
    kaminskiMikusinskiInterior ⊆ kaminskiMikusinskiDomain := by
  rintro ⟨x, y, z⟩ ⟨hx, hy, hz⟩
  exact ⟨hx.le, hy.le, hz.le, by positivity⟩

theorem kaminskiMikusinskiDomain_subset_aczelDomain :
    kaminskiMikusinskiDomain ⊆ aczelDomain := by
  rintro ⟨x, y, z⟩ ⟨hx, hy, hz, hprod⟩
  refine ⟨hx, hy, hz, ?_⟩
  by_contra hsum
  push Not at hsum
  have hx0 : x = 0 := by linarith
  have hy0 : y = 0 := by linarith
  have hz0 : z = 0 := by linarith
  simp [hx0, hy0, hz0] at hprod

/-- The classical three-variable **entropy equation** `f(x, y, z) = f(x + y, z, 0) + f(x, y, 0)`
on a subset `D ⊆ ℝ × ℝ × ℝ`. -/
@[expose] def IsClassicalEntropyEqOn (D : Set (ℝ × ℝ × ℝ)) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃x y z : ℝ⦄, (x, y, z) ∈ D → f x y z = f (x + y) z 0 + f x y 0

/-- Definitional equality for `IsClassicalEntropyEqOn`. -/
theorem isClassicalEntropyEqOn_def (D : Set (ℝ × ℝ × ℝ)) (f : ℝ → ℝ → ℝ → ℝ) :
    IsClassicalEntropyEqOn D f =
      ∀ ⦃x y z : ℝ⦄, (x, y, z) ∈ D → f x y z = f (x + y) z 0 + f x y 0 :=
  rfl

/-- Characterization of `IsClassicalEntropyEqOn`. -/
@[simp]
theorem isClassicalEntropyEqOn_iff {D : Set (ℝ × ℝ × ℝ)} {f : ℝ → ℝ → ℝ → ℝ} :
    IsClassicalEntropyEqOn D f ↔
      ∀ ⦃x y z : ℝ⦄, (x, y, z) ∈ D → f x y z = f (x + y) z 0 + f x y 0 :=
  Iff.rfl

/-- Positive homogeneity of degree `1` on a subset `D ⊆ ℝ × ℝ × ℝ`:
`f(λ x, λ y, λ z) = λ f(x, y, z)` for all `λ > 0` and `(x, y, z) ∈ D`. -/
@[expose] def IsPosHomog3On (D : Set (ℝ × ℝ × ℝ)) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃lam x y z : ℝ⦄, 0 < lam → (x, y, z) ∈ D → f (lam * x) (lam * y) (lam * z) = lam * f x y z

/-- Definitional equality for `IsPosHomog3On`. -/
theorem isPosHomog3On_def (D : Set (ℝ × ℝ × ℝ)) (f : ℝ → ℝ → ℝ → ℝ) :
    IsPosHomog3On D f =
      ∀ ⦃lam x y z : ℝ⦄, 0 < lam → (x, y, z) ∈ D →
        f (lam * x) (lam * y) (lam * z) = lam * f x y z :=
  rfl

/-- Characterization of `IsPosHomog3On`. -/
@[simp]
theorem isPosHomog3On_iff {D : Set (ℝ × ℝ × ℝ)} {f : ℝ → ℝ → ℝ → ℝ} :
    IsPosHomog3On D f ↔
      ∀ ⦃lam x y z : ℝ⦄, 0 < lam → (x, y, z) ∈ D →
        f (lam * x) (lam * y) (lam * z) = lam * f x y z :=
  Iff.rfl

/-- Standard three-variable Shannon entropy form
`x * log x + y * log y + z * log z - (x + y + z) * log (x + y + z)` (with `0 * log 0 = 0`). -/
@[expose] noncomputable def shannonEntropy3 (x y z : ℝ) : ℝ :=
  x * Real.log x + y * Real.log y + z * Real.log z - (x + y + z) * Real.log (x + y + z)

/-- Definitional equality for `shannonEntropy3`. -/
theorem shannonEntropy3_def :
    shannonEntropy3 = fun x y z : ℝ ↦
      x * Real.log x + y * Real.log y + z * Real.log z - (x + y + z) * Real.log (x + y + z) :=
  rfl

/-- Evaluation lemma for `shannonEntropy3`. -/
@[simp]
theorem shannonEntropy3_apply (x y z : ℝ) :
    shannonEntropy3 x y z =
      x * Real.log x + y * Real.log y + z * Real.log z - (x + y + z) * Real.log (x + y + z) :=
  rfl

theorem shannonEntropy3_swap_xy (x y z : ℝ) : shannonEntropy3 x y z = shannonEntropy3 y x z := by
  simp only [shannonEntropy3_apply]; ring

theorem shannonEntropy3_swap_yz (x y z : ℝ) : shannonEntropy3 x y z = shannonEntropy3 x z y := by
  simp only [shannonEntropy3_apply]; ring

theorem shannonEntropy3_posHomog {lam x y z : ℝ} (hlam : 0 < lam)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    shannonEntropy3 (lam * x) (lam * y) (lam * z) = lam * shannonEntropy3 x y z := by
  have hmul : ∀ u : ℝ, 0 ≤ u → (lam * u) * Real.log (lam * u) =
      lam * (u * Real.log u) + lam * u * Real.log lam := fun u hu ↦ by
    rcases eq_or_lt_of_le hu with rfl | hupos
    · simp
    · rw [Real.log_mul hlam.ne' hupos.ne']; ring
  simp only [shannonEntropy3_apply, ← mul_add lam]
  rw [hmul x hx, hmul y hy, hmul z hz, hmul (x + y + z) (by linarith)]
  ring

theorem shannonEntropy3_classicalEntropyEq (x y z : ℝ) :
    shannonEntropy3 x y z = shannonEntropy3 (x + y) z 0 + shannonEntropy3 x y 0 := by
  simp only [shannonEntropy3_apply, zero_mul, add_zero]
  ring

end AczelEntropy

end Papers.arxiv_1307_0655
