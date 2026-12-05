module
/- Source paper attribution (adapted work):
   Adapted from: Eszter Gselmann, "Notes on the characterization of derivations",
   arXiv:1307.0633 (v1), https://arxiv.org/abs/1307.0633 (to appear in Acta Sci. Math. (Szeged)).
   Copyright (c) 2013 Eszter Gselmann, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/,
   https://creativecommons.org/licenses/by/3.0/legalcode), provided without warranties (see
   Section 5 of CC BY 3.0). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original author is implied.
-/

public import Mathlib.FieldTheory.RatFunc.Basic
public import Papers.arxiv_1307_0633.Cocycle
public import Papers.arxiv_1307_0633.Preliminaries

import Mathlib.Algebra.Field.ZMod
import TauCeti.RingTheory.Derivation.FormallyEtale

/-!
# Characterization of Derivations via a Single Functional Equation

This module formalizes Section 2 of Eszter Gselmann, *Notes on the characterization of derivations*
(`arXiv:1307.0633v1`), characterizing solutions `(f, g)` of the two-function Cauchy--Leibniz
equation
`f (x + y) - f x - f y = g (x * y) - x • g y - y • g x`
over fields and deducing the single-equation characterization of ring derivations
`λ • (f (x + y) - f x - f y) + μ • (f (x * y) - x • f y - y • f x) = 0`.

## Main declarations

* `Derivation.apply_zero_eq_zero_of_cauchyDiff_eq_leibnizDiff`,
  `Derivation.cauchyDiff_homog_of_cauchyDiff_eq_leibnizDiff`,
  `Derivation.isRightHomogeneousKernel_cauchyDiff_of_cauchyDiff_eq_leibnizDiff`,
  `Derivation.exists_leibniz_add_additive_of_cauchyDiff_eq_leibnizDiff`: characteristic-free
  reduction of `f (x + y) - f x - f y = g (x * y) - x • g y - y • g x` over an arbitrary field `F`,
  proving `f 0 = 0`, `g 0 = 0`, homogeneity of `cauchyDiff g`, and decomposition `g = φ + α` into a
  Leibniz map `φ` and an additive map `α` satisfying
  `f (x + y) - f x - f y = α (x * y) - x • α y - y • α x`.
* `Derivation.cauchyDiff_eq_leibnizDiff_iff`,
  `Derivation.cauchyDiff_eq_leibnizDiff_iff_addMonoidHom`: over any field `F` with `(2 : F) ≠ 0`,
  full characterization of pairs `(f, g)` via additive `α, β : F → X` and Leibniz `φ : F → X` with
  `f x = β x + (1 / 2 : F) • α (x ^ 2) - x • α x` and `g x = φ x + α x`.
* `Derivation.not_exists_companion_zmod_two`,
  `Derivation.apply_sq_eq_zero_of_charP_two`,
  `Derivation.exists_left_cauchyDiff_eq_leibnizDiff_iff_of_charP_two`,
  `Derivation.cauchyDiff_eq_leibnizDiff_iff_of_charP_two`: characteristic-`2` counterexample on
  `ZMod 2` showing that `g = φ + α` need not admit a companion `f` when `α (x ^ 2) ≠ 0`, together
  with the exact `[CharP F 2]` solvability condition `∀ x, α (x ^ 2) = 0` and full `(f, g)`
  characterization via `ZMod 2`-basis quadratic companions.
* `Derivation.exists_extension_of_pos_cauchyDiff_eq_leibnizDiff`: extension and structural
  representation of solutions `f, g : {x : F // 0 < x} → X` on the positive cone of an ordered
  field `F`.
* `Derivation.isRingDerivation_iff_linear_comb_eq_zero`,
  `Derivation.exists_derivation_iff_linear_comb_eq_zero`: unconditional single-equation
  characterization of derivations `f : F → X` over any field `F` of arbitrary characteristic (with
  no `(2 : F) ≠ 0` restriction) for fixed nonzero scalars `lam, mu : F`.
* `Derivation.exists_nontrivial_solution_real`,
  `Derivation.exists_charTwo_derivation_ne_zero_ratFunc`: concrete nontrivial witnesses on `(ℝ, ℝ)`
  and on `RatFunc (ZMod 2)` under standard Lean axioms.

## Source correspondence

* Section 2, `\label{Eq2.1}`--`\label{Eq2.3}` (lines 336--438 of
  `main.tex`, `arXiv:1307.0633v1`):
  `Derivation.apply_zero_eq_zero_of_cauchyDiff_eq_leibnizDiff`,
  `Derivation.cauchyDiff_homog_of_cauchyDiff_eq_leibnizDiff`,
  `Derivation.isRightHomogeneousKernel_cauchyDiff_of_cauchyDiff_eq_leibnizDiff`,
  `Derivation.exists_leibniz_add_additive_of_cauchyDiff_eq_leibnizDiff`.
* Section 2, `\label{T2.1}` (lines 304--333 and 439--470 of
  `main.tex`, `arXiv:1307.0633v1`):
  `Derivation.cauchyDiff_eq_leibnizDiff_iff`,
  `Derivation.cauchyDiff_eq_leibnizDiff_iff_addMonoidHom`,
  `Derivation.not_exists_companion_zmod_two`,
  `Derivation.apply_sq_eq_zero_of_charP_two`,
  `Derivation.exists_left_cauchyDiff_eq_leibnizDiff_iff_of_charP_two`,
  `Derivation.cauchyDiff_eq_leibnizDiff_iff_of_charP_two`.
* Section 2, unnumbered positive-cone corollary (lines 475--502 of
  `main.tex`, `arXiv:1307.0633v1`):
  `Derivation.exists_extension_of_pos_cauchyDiff_eq_leibnizDiff`.
* Section 2, `\label{C2.2}` (lines 508--518 of
  `main.tex`, `arXiv:1307.0633v1`):
  `Derivation.isRingDerivation_iff_linear_comb_eq_zero`,
  `Derivation.exists_derivation_iff_linear_comb_eq_zero`,
  `Derivation.exists_nontrivial_solution_real`,
  `Derivation.exists_charTwo_derivation_ne_zero_ratFunc`.

-/

@[expose] public section

namespace Papers.arxiv_1307_0633

namespace Derivation

/-! ### 1. Characteristic-Free Core Reduction of the Cauchy--Leibniz Equation -/

section CoreReduction

variable {F X : Type*} [Field F] [AddCommGroup X] [Module F X]

/-- Every solution pair `(f, g)` of `f (x + y) - f x - f y = g (x * y) - x • g y - y • g x` over a
field `F` satisfies `f 0 = 0` and `g 0 = 0` (in arbitrary characteristic). -/
theorem apply_zero_eq_zero_of_cauchyDiff_eq_leibnizDiff {f g : F → X}
    (heq : ∀ x y : F, f (x + y) - f x - f y = g (x * y) - x • g y - y • g x) :
    f 0 = 0 ∧ g 0 = 0 := by
  have hf0 : f 0 = 0 := by
    have h01 := heq 0 1
    simp only [zero_add, zero_mul, zero_smul, one_smul, sub_zero] at h01
    have h01' : -f 0 = 0 := by
      calc -f 0 = f 1 - f 0 - f 1 := by abel
        _ = g 0 - g 0 := h01
        _ = 0 := sub_self (g 0)
    exact neg_eq_zero.mp h01'
  have hg0 : g 0 = 0 := by
    have h00 := heq 0 0
    simp only [add_zero, mul_zero, zero_smul, hf0, sub_zero] at h00
    exact h00.symm
  exact ⟨hf0, hg0⟩

/-- Over any field `F` (of arbitrary characteristic), if `f, g : F → X` satisfy
`f (x + y) - f x - f y = g (x * y) - x • g y - y • g x`, then the Cauchy difference `cauchyDiff g`
is homogeneous: `cauchyDiff g (t * x, t * y) = t • cauchyDiff g (x, y)` for all `t, x, y : F`. -/
theorem cauchyDiff_homog_of_cauchyDiff_eq_leibnizDiff {f g : F → X}
    (heq : ∀ x y : F, f (x + y) - f x - f y = g (x * y) - x • g y - y • g x) (t x y : F) :
    cauchyDiff g (t * x, t * y) = t • cauchyDiff g (x, y) := by
  have hg0 : g 0 = 0 := (apply_zero_eq_zero_of_cauchyDiff_eq_leibnizDiff heq).2
  have hDgCf : ∀ u v : F, leibnizDiff g (u, v) = cauchyDiff f (u, v) := fun u v ↦ by
    rw [leibnizDiff_apply, cauchyDiff_apply, heq u v]
  have hrel : ∀ u v z : F,
      (cauchyDiff g (u * z, v * z) - z • cauchyDiff g (u, v)) -
        (cauchyDiff g (u * z, u * v) - u • cauchyDiff g (z, v)) = 0 := fun u v z ↦ by
    have h1 := cauchyDiff_leibnizDiff_distributive g u v z
    have h2 := cauchyDiff_leibnizDiff_distributive g z v u
    rw [mul_comm z u, mul_comm v u] at h2
    have hdiff := congr_arg₂ (· - ·) h1 h2
    rw [hDgCf (u + v) z, hDgCf u z, hDgCf v z, hDgCf (z + v) u, hDgCf z u, hDgCf v u] at hdiff
    have hCf_zero :
        (cauchyDiff f (u + v, z) - cauchyDiff f (u, z) - cauchyDiff f (v, z)) -
          (cauchyDiff f (z + v, u) - cauchyDiff f (z, u) - cauchyDiff f (v, u)) = 0 := by
      have hs1 : cauchyDiff f (z + v, u) = cauchyDiff f (u, v + z) := by
        rw [add_comm z v, cauchyDiff_symm f]
      have hs2 : cauchyDiff f (z, u) = cauchyDiff f (u, z) := cauchyDiff_symm f z u
      have hs3 : cauchyDiff f (v, u) = cauchyDiff f (u, v) := cauchyDiff_symm f v u
      have hcoc := cauchyDiff_cocycle f u v z
      rw [hs1, hs2, hs3]
      calc (cauchyDiff f (u + v, z) - cauchyDiff f (u, z) - cauchyDiff f (v, z)) -
            (cauchyDiff f (u, v + z) - cauchyDiff f (u, z) - cauchyDiff f (u, v))
          = (cauchyDiff f (u + v, z) + cauchyDiff f (u, v)) -
              (cauchyDiff f (u, v + z) + cauchyDiff f (v, z)) := by abel
        _ = 0 := sub_eq_zero.mpr hcoc
    exact hdiff.trans hCf_zero
  have h1y : ∀ u v : F, cauchyDiff g (u, u * v) = u • cauchyDiff g (1, v) := fun u v ↦ by
    have h := hrel u v 1
    simp only [mul_one, one_smul, sub_self, zero_sub, neg_eq_zero] at h
    exact sub_eq_zero.mp h
  have hdiv : ∀ {u : F} (hu : u ≠ 0) (v : F),
      cauchyDiff g (u, v) = u • cauchyDiff g (1, u⁻¹ * v) := fun {u} hu v ↦ by
    have h := h1y u (u⁻¹ * v)
    rwa [mul_inv_cancel_left₀ hu v] at h
  have hCg0L : ∀ v : F, cauchyDiff g (0, v) = 0 := fun v ↦ by
    rw [cauchyDiff_apply, zero_add, hg0, sub_zero, sub_self]
  rcases eq_or_ne t 0 with rfl | ht
  · rw [zero_mul, zero_mul, zero_smul, hCg0L 0]
  · rcases eq_or_ne x 0 with rfl | hx
    · rw [mul_zero, hCg0L (t * y), hCg0L y, smul_zero]
    · have htx : t * x ≠ 0 := mul_ne_zero ht hx
      have hinv : (t * x)⁻¹ * (t * y) = x⁻¹ * y := by
        rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ ht]
      rw [hdiv htx (t * y), hinv, mul_smul, ← hdiv hx y]

/-- Right-homogeneous kernel formulation of
`Derivation.cauchyDiff_homog_of_cauchyDiff_eq_leibnizDiff`. -/
theorem isRightHomogeneousKernel_cauchyDiff_of_cauchyDiff_eq_leibnizDiff {f g : F → X}
    (heq : ∀ x y : F, f (x + y) - f x - f y = g (x * y) - x • g y - y • g x) :
    IsRightHomogeneousKernel (cauchyDiff g) := by
  rw [isRightHomogeneousKernel_iff]
  intro a b c
  rw [mul_comm a c, mul_comm b c]
  exact cauchyDiff_homog_of_cauchyDiff_eq_leibnizDiff heq c a b

/-- Characteristic-free decomposition of solutions of
`f (x + y) - f x - f y = g (x * y) - x • g y - y • g x` over any field `F`: `g` decomposes as
`g = φ + α` with `φ` a Leibniz map and `α` additive such that
`f (x + y) - f x - f y = α (x * y) - x • α y - y • α x`. -/
theorem exists_leibniz_add_additive_of_cauchyDiff_eq_leibnizDiff {f g : F → X}
    (heq : ∀ x y : F, f (x + y) - f x - f y = g (x * y) - x • g y - y • g x) :
    ∃ φ α : F → X,
      IsLeibnizMap φ ∧
      (∀ x y : F, α (x + y) = α x + α y) ∧
      (∀ x : F, g x = φ x + α x) ∧
      ∀ x y : F, f (x + y) - f x - f y = α (x * y) - x • α y - y • α x := by
  have hη : ∀ a b c : F, cauchyDiff g (a * c, b * c) = c • cauchyDiff g (a, b) :=
    isRightHomogeneousKernel_iff.mp
      (isRightHomogeneousKernel_cauchyDiff_of_cauchyDiff_eq_leibnizDiff heq)
  obtain ⟨φ, hφ, hCgφ⟩ := exists_isLeibnizMap_cauchyDiff_iff.mpr
    ⟨cauchyDiff_symm g, cauchyDiff_cocycle g, hη, sum_Icc_ringChar_cauchyDiff_one g⟩
  let α : F → X := g - φ
  have hCα : cauchyDiff α = 0 := by
    rw [cauchyDiff_sub]
    ext ⟨x, y⟩
    simp only [Pi.sub_apply, Pi.zero_apply, hCgφ x y, cauchyDiff_apply, sub_self]
  have hα_add : ∀ x y : F, α (x + y) = α x + α y := cauchyDiff_eq_zero_iff.mp hCα
  have hg_eq : g = φ + α := by
    ext x
    dsimp [α]
    abel
  have hDφ : leibnizDiff φ = 0 := leibnizDiff_eq_zero_iff_isLeibnizMap.mpr hφ
  refine ⟨φ, α, hφ, hα_add, fun x ↦ by rw [hg_eq]; rfl, fun x y ↦ ?_⟩
  have hDg : leibnizDiff g (x, y) = leibnizDiff α (x, y) := by
    rw [hg_eq, leibnizDiff_add, hDφ, zero_add]
  rw [heq x y, ← leibnizDiff_apply g x y, hDg, leibnizDiff_apply]

end CoreReduction

/-! ### 2. Main Theorem over Fields of Characteristic Different from `2` -/

section CharNeTwo

variable {F X : Type*} [Field F] [AddCommGroup X] [Module F X]

private lemma cauchyDiff_trace_of_additive (h2 : (2 : F) ≠ 0) {α : F → X}
    (hα : ∀ x y : F, α (x + y) = α x + α y) (x y : F) :
    ((1 / 2 : F) • α ((x + y) ^ 2) - (x + y) • α (x + y)) -
        ((1 / 2 : F) • α (x ^ 2) - x • α x) - ((1 / 2 : F) • α (y ^ 2) - y • α y) =
      α (x * y) - x • α y - y • α x := by
  have hsq : (x + y) ^ 2 = (x ^ 2 + y ^ 2) + (x * y + x * y) := by ring
  have hα_sq : α ((x + y) ^ 2) = α (x ^ 2) + α (y ^ 2) + (α (x * y) + α (x * y)) := by
    rw [hsq, hα, hα, hα]
  have htwo_smul : α (x * y) + α (x * y) = (2 : F) • α (x * y) := by
    rw [← one_smul F (α (x * y)), ← add_smul, one_add_one_eq_two, one_smul]
  have hhalf : (1 / 2 : F) • α ((x + y) ^ 2) =
      (1 / 2 : F) • α (x ^ 2) + (1 / 2 : F) • α (y ^ 2) + α (x * y) := by
    rw [hα_sq, smul_add, smul_add, htwo_smul, smul_smul, one_div_mul_cancel h2, one_smul]
  have hlin : (x + y) • α (x + y) = x • α x + x • α y + y • α x + y • α y := by
    rw [hα x y, add_smul, smul_add, smul_add]
    abel
  rw [hhalf, hlin]
  abel

/-- Over any field `F` with `(2 : F) ≠ 0` and any `F`-vector space `X`, functions `f, g : F → X`
satisfy `f (x + y) - f x - f y = g (x * y) - x • g y - y • g x` for all `x, y : F` if and only if
there exist additive functions `α, β : F → X` and a Leibniz map `φ : F → X` such that
`f x = β x + (1 / 2 : F) • α (x ^ 2) - x • α x` and `g x = φ x + α x` for all `x : F`. -/
theorem cauchyDiff_eq_leibnizDiff_iff (h2 : (2 : F) ≠ 0) {f g : F → X} :
    (∀ x y : F, f (x + y) - f x - f y = g (x * y) - x • g y - y • g x) ↔
      ∃ α β φ : F → X,
        (∀ x y : F, α (x + y) = α x + α y) ∧
        (∀ x y : F, β (x + y) = β x + β y) ∧
        (∀ x y : F, φ (x * y) = x • φ y + y • φ x) ∧
        (∀ x : F, f x = β x + (1 / 2 : F) • α (x ^ 2) - x • α x) ∧
        ∀ x : F, g x = φ x + α x := by
  constructor
  · intro heq
    obtain ⟨φ, α, hφ, hα, hg, hfα⟩ := exists_leibniz_add_additive_of_cauchyDiff_eq_leibnizDiff heq
    let q : F → X := fun x ↦ (1 / 2 : F) • α (x ^ 2) - x • α x
    let β : F → X := f - q
    have hβ : ∀ x y : F, β (x + y) = β x + β y := by
      rw [← cauchyDiff_eq_zero_iff, cauchyDiff_sub]
      ext ⟨x, y⟩
      simp only [Pi.sub_apply, Pi.zero_apply, cauchyDiff_apply, hfα x y]
      dsimp [q]
      rw [cauchyDiff_trace_of_additive h2 hα x y, sub_self]
    refine ⟨α, β, φ, hα, hβ, isLeibnizMap_iff.mp hφ, fun x ↦ ?_, hg⟩
    dsimp [β, q]
    abel
  · rintro ⟨α, β, φ, hα, hβ, hφ, hf, hg⟩
    intro x y
    let q : F → X := fun u ↦ (1 / 2 : F) • α (u ^ 2) - u • α u
    have hfq : ∀ u : F, f u = β u + q u := fun u ↦ by
      rw [hf u]
      dsimp [q]
      abel
    have hLHS : f (x + y) - f x - f y = q (x + y) - q x - q y := by
      rw [hfq (x + y), hfq x, hfq y, hβ x y]
      abel
    have hRHS : g (x * y) - x • g y - y • g x = α (x * y) - x • α y - y • α x := by
      rw [hg (x * y), hg y, hg x, hφ x y, smul_add, smul_add]
      abel
    rw [hLHS, hRHS]
    exact cauchyDiff_trace_of_additive h2 hα x y

/-- Bundled `AddMonoidHom` formulation of `Derivation.cauchyDiff_eq_leibnizDiff_iff` over any field
`F` with `(2 : F) ≠ 0`. -/
theorem cauchyDiff_eq_leibnizDiff_iff_addMonoidHom (h2 : (2 : F) ≠ 0) {f g : F → X} :
    (∀ x y : F, f (x + y) - f x - f y = g (x * y) - x • g y - y • g x) ↔
      ∃ (α β : F →+ X) (φ : F → X),
        IsLeibnizMap φ ∧
        (∀ x : F, f x = β x + (1 / 2 : F) • α (x ^ 2) - x • α x) ∧
        ∀ x : F, g x = φ x + α x := by
  rw [cauchyDiff_eq_leibnizDiff_iff h2]
  constructor
  · rintro ⟨α, β, φ, hα, hβ, hφ, hf, hg⟩
    exact ⟨AddMonoidHom.mk' α hα, AddMonoidHom.mk' β hβ, φ, isLeibnizMap_iff.mpr hφ, hf, hg⟩
  · rintro ⟨α, β, φ, hφ, hf, hg⟩
    exact ⟨⇑α, ⇑β, φ, α.map_add, β.map_add, isLeibnizMap_iff.mp hφ, hf, hg⟩

end CharNeTwo

/-! ### 3. Characteristic-`2` Disproof and Complete `[CharP F 2]` Characterization -/

/-- Counterexample in characteristic `2` on `F = X = ZMod 2`: for the additive identity map
`α = id` and the zero Leibniz map `φ = 0`, the sum `g x = φ x + α x` admits no companion function
`f : ZMod 2 → ZMod 2` satisfying `f (x + y) - f x - f y = g (x * y) - x • g y - y • g x`. -/
theorem not_exists_companion_zmod_two :
    let α : ZMod 2 → ZMod 2 := id
    let φ : ZMod 2 → ZMod 2 := 0
    let g : ZMod 2 → ZMod 2 := fun x ↦ φ x + α x
    (∀ x y : ZMod 2, α (x + y) = α x + α y) ∧
      (∀ x y : ZMod 2, φ (x * y) = x • φ y + y • φ x) ∧
      ¬ ∃ f : ZMod 2 → ZMod 2,
        ∀ x y : ZMod 2, f (x + y) - f x - f y = g (x * y) - x • g y - y • g x := by
  refine ⟨fun _ _ ↦ rfl, fun _ _ ↦ by simp, ?_⟩
  rintro ⟨f, hf⟩
  have hf0 : f 0 = 0 := by
    have h01 := hf 0 1
    simp only [zero_add, zero_mul, zero_smul, one_smul, Pi.zero_apply, id_eq] at h01
    have h01' : -f 0 = 0 := by
      calc -f 0 = f 1 - f 0 - f 1 := by abel
        _ = 0 := by simpa using h01
    exact neg_eq_zero.mp h01'
  have h11 := hf 1 1
  have htwo : (1 : ZMod 2) + 1 = 0 := by decide
  have hself : ∀ y : ZMod 2, y + y = 0 := by decide
  rw [htwo, hf0, mul_one, one_smul] at h11
  have h11' : (0 : ZMod 2) = 1 := by
    calc (0 : ZMod 2) = 0 - (f 1 + f 1) := by rw [hself (f 1), sub_self]
      _ = 0 - f 1 - f 1 := (sub_sub 0 (f 1) (f 1)).symm
      _ = (0 + id 1) - (0 + id 1) - (0 + id 1) := h11
      _ = 1 := by decide
  exact zero_ne_one h11'

private lemma two_eq_zero_of_charP_two (K : Type*) [Field K] [CharP K 2] : (2 : K) = 0 := by
  simpa using CharP.cast_eq_zero K 2

private lemma add_self_eq_zero_of_charP_two (K : Type*) [Field K] [CharP K 2] {Y : Type*}
    [AddCommGroup Y] [Module K Y] (v : Y) : v + v = 0 := by
  rw [← one_smul K v, ← add_smul, one_add_one_eq_two, two_eq_zero_of_charP_two K, zero_smul]

section CharTwo

variable {F X : Type*} [Field F] [CharP F 2] [AddCommGroup X] [Module F X]

/-- Over any field `F` of characteristic `2`, every solution pair `(f, g)` of
`f (x + y) - f x - f y = g (x * y) - x • g y - y • g x` satisfies `g (x ^ 2) = 0` for all `x : F`.
-/
theorem apply_sq_eq_zero_of_charP_two {f g : F → X}
    (heq : ∀ x y : F, f (x + y) - f x - f y = g (x * y) - x • g y - y • g x) (x : F) :
    g (x ^ 2) = 0 := by
  have hf0 : f 0 = 0 := (apply_zero_eq_zero_of_cauchyDiff_eq_leibnizDiff heq).1
  have hx2 : x + x = 0 := by
    rw [← two_mul, two_eq_zero_of_charP_two F, zero_mul]
  have hxx := heq x x
  rw [hx2, hf0, ← sq, sub_sub, sub_sub, add_self_eq_zero_of_charP_two F (f x),
    add_self_eq_zero_of_charP_two F (x • g x), sub_zero, sub_zero] at hxx
  exact hxx.symm

private lemma exists_cauchyDiff_eq_leibnizDiff_of_sq_eq_zero {α : F → X}
    (hα_add : ∀ x y : F, α (x + y) = α x + α y) (hα_sq : ∀ x : F, α (x ^ 2) = 0) :
    ∃ q : F → X, ∀ x y : F, q (x + y) - q x - q y = α (x * y) - x • α y - y • α x := by
  classical
  let B : F →+ F →+ X :=
    AddMonoidHom.mk' (fun u ↦ AddMonoidHom.mk' (fun v ↦ leibnizDiff α (u, v)) fun v₁ v₂ ↦ by
      simp only [leibnizDiff_apply, mul_add, hα_add, smul_add, add_smul]
      abel) fun u₁ u₂ ↦ by
      ext v
      simp only [AddMonoidHom.add_apply, AddMonoidHom.mk'_apply, leibnizDiff_apply, add_mul,
        hα_add, add_smul, smul_add]
      abel
  have hB_apply : ∀ u v : F, B u v = leibnizDiff α (u, v) := fun _ _ ↦ rfl
  have hB_symm : ∀ u v : F, B u v = B v u := fun u v ↦ leibnizDiff_symm α u v
  have hB_diag : ∀ u : F, B u u = 0 := fun u ↦ by
    rw [hB_apply, leibnizDiff_apply, ← sq, hα_sq u, sub_sub,
      add_self_eq_zero_of_charP_two F (u • α u), sub_zero]
  let _ : Algebra (ZMod 2) F := (ZMod.castHom (dvd_refl 2) F).toAlgebra
  have hsmul_zmod : ∀ (c : ZMod 2) (u : F), c • u = if c = 0 then 0 else u := fun c u ↦ by
    fin_cases c
    · exact zero_smul (ZMod 2) u
    · exact one_smul (ZMod 2) u
  let ι := _root_.Module.Basis.ofVectorSpaceIndex (ZMod 2) F
  let b := _root_.Module.Basis.ofVectorSpace (ZMod 2) F
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let coord : F → ι → F := fun w i ↦ (b.repr w i) • b i
  have hcoord_add : ∀ x y i, coord (x + y) i = coord x i + coord y i := fun x y i ↦ by
    dsimp [coord]
    rw [map_add, Finsupp.add_apply, add_smul]
  have hcoord_zero : ∀ {w : F} {i : ι}, i ∉ (b.repr w).support → coord w i = 0 :=
    fun {w i} hi ↦ by
      dsimp [coord]
      rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
  have hsum_coord : ∀ {w : F} {S : Finset ι}, (b.repr w).support ⊆ S →
      ∑ i ∈ S, coord w i = w := fun {w S} hS ↦ by
    rw [← Finset.sum_subset hS (fun i _ hi ↦ hcoord_zero hi)]
    have hlin := b.linearCombination_repr w
    rwa [Finsupp.linearCombination_apply, Finsupp.sum] at hlin
  have hcoord_diag : ∀ x y i, B (coord x i) (coord y i) = 0 := fun x y i ↦ by
    dsimp [coord]
    rw [hsmul_zmod (b.repr x i), hsmul_zmod (b.repr y i)]
    split_ifs with hx hy hy
    · simp
    · simp
    · simp
    · exact hB_diag (b i)
  let q : F → X := fun w ↦
    ∑ i ∈ (b.repr w).support, ∑ j ∈ (b.repr w).support.filter (· < i), B (coord w i) (coord w j)
  have hq_subset : ∀ {w : F} {S : Finset ι}, (b.repr w).support ⊆ S →
      q w = ∑ i ∈ S, ∑ j ∈ S.filter (· < i), B (coord w i) (coord w j) := fun {w S} hS ↦ by
    dsimp [q]
    have h1 : (∑ i ∈ (b.repr w).support,
          ∑ j ∈ (b.repr w).support.filter (· < i), B (coord w i) (coord w j)) =
        ∑ i ∈ S, ∑ j ∈ (b.repr w).support.filter (· < i), B (coord w i) (coord w j) :=
      Finset.sum_subset hS fun i _ hi ↦ by
        rw [hcoord_zero hi, map_zero]
        simp
    have h2 : (∑ i ∈ S, ∑ j ∈ (b.repr w).support.filter (· < i), B (coord w i) (coord w j)) =
        ∑ i ∈ S, ∑ j ∈ S.filter (· < i), B (coord w i) (coord w j) :=
      Finset.sum_congr rfl fun i _ ↦
        Finset.sum_subset (Finset.filter_subset_filter _ hS) fun j hj hjn ↦ by
          have hji : j < i := (Finset.mem_filter.mp hj).2
          have hj_supp : j ∉ (b.repr w).support := fun hmem ↦
            hjn (Finset.mem_filter.mpr ⟨hmem, hji⟩)
          rw [hcoord_zero hj_supp, map_zero]
    exact h1.trans h2
  refine ⟨q, fun x y ↦ ?_⟩
  let S : Finset ι := (b.repr x).support ∪ (b.repr y).support
  have hSx : (b.repr x).support ⊆ S := Finset.subset_union_left
  have hSy : (b.repr y).support ⊆ S := Finset.subset_union_right
  have hSxy : (b.repr (x + y)).support ⊆ S := by
    rw [map_add]
    exact Finsupp.support_add
  rw [hq_subset hSxy, hq_subset hSx, hq_subset hSy, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  have hterm : ∑ i ∈ S,
      ((∑ j ∈ S.filter (· < i), B (coord (x + y) i) (coord (x + y) j)) -
        (∑ j ∈ S.filter (· < i), B (coord x i) (coord x j)) -
        ∑ j ∈ S.filter (· < i), B (coord y i) (coord y j)) =
      (∑ i ∈ S, ∑ j ∈ S.filter (· < i), B (coord x i) (coord y j)) +
        ∑ i ∈ S, ∑ j ∈ S.filter (· < i), B (coord y i) (coord x j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hcoord_add, hcoord_add, map_add B, AddMonoidHom.add_apply, map_add (B (coord x i)),
      map_add (B (coord y i))]
    abel
  have hswap : (∑ i ∈ S, ∑ j ∈ S.filter (· < i), B (coord y i) (coord x j)) =
      ∑ i ∈ S, ∑ j ∈ S.filter (i < ·), B (coord x i) (coord y j) := by
    have h1 : ∀ i j, B (coord y i) (coord x j) = B (coord x j) (coord y i) :=
      fun i j ↦ hB_symm (coord y i) (coord x j)
    simp_rw [h1, Finset.sum_filter]
    rw [Finset.sum_comm]
  rw [hterm, hswap, ← Finset.sum_add_distrib]
  have hfull : (∑ i ∈ S, ((∑ j ∈ S.filter (· < i), B (coord x i) (coord y j)) +
      ∑ j ∈ S.filter (i < ·), B (coord x i) (coord y j))) =
      ∑ i ∈ S, ∑ j ∈ S, B (coord x i) (coord y j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter_add_sum_filter_not S (· < i)]
    congr 1
    refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hjn ↦ ?_)
    · obtain ⟨hjS, hij⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hjS, not_lt_of_gt hij⟩
    · obtain ⟨hjS, hnotlt⟩ := Finset.mem_filter.mp hj
      have hij_eq : i = j := eq_of_le_of_not_lt (le_of_not_gt hnotlt)
        (fun hij ↦ hjn (Finset.mem_filter.mpr ⟨hjS, hij⟩))
      rw [← hij_eq]
      exact hcoord_diag x y i
  rw [hfull]
  have hbilin : (∑ i ∈ S, ∑ j ∈ S, B (coord x i) (coord y j)) = B x y := by
    simp_rw [← map_sum (B _), hsum_coord hSy]
    let By : F →+ X := AddMonoidHom.mk' (fun u ↦ B u y) fun u₁ u₂ ↦ by
      rw [map_add B, AddMonoidHom.add_apply]
    change (∑ i ∈ S, By (coord x i)) = By x
    rw [← map_sum By, hsum_coord hSx]
  rw [hbilin, hB_apply, leibnizDiff_apply]

/-- Over a field `F` of characteristic `2`, a map `g : F → X` admits a companion `f : F → X` solving
`f (x + y) - f x - f y = g (x * y) - x • g y - y • g x` if and only if `g = φ + α` for an additive
map `α : F → X` vanishing on all squares (`∀ x, α (x ^ 2) = 0`) and a Leibniz map `φ : F → X`. -/
theorem exists_left_cauchyDiff_eq_leibnizDiff_iff_of_charP_two {g : F → X} :
    (∃ f : F → X, ∀ x y : F, f (x + y) - f x - f y = g (x * y) - x • g y - y • g x) ↔
      ∃ α φ : F → X,
        (∀ x y : F, α (x + y) = α x + α y) ∧
        (∀ x : F, α (x ^ 2) = 0) ∧
        IsLeibnizMap φ ∧
        ∀ x : F, g x = φ x + α x := by
  constructor
  · rintro ⟨f, heq⟩
    obtain ⟨φ, α, hφ, hα, hg, hfα⟩ := exists_leibniz_add_additive_of_cauchyDiff_eq_leibnizDiff heq
    exact ⟨α, φ, hα, apply_sq_eq_zero_of_charP_two hfα, hφ, hg⟩
  · rintro ⟨α, φ, hα_add, hα_sq, hφ, hg⟩
    obtain ⟨q, hq⟩ := exists_cauchyDiff_eq_leibnizDiff_of_sq_eq_zero hα_add hα_sq
    refine ⟨q, fun x y ↦ ?_⟩
    rw [hq x y, hg (x * y), hg y, hg x, isLeibnizMap_iff.mp hφ x y, smul_add, smul_add]
    abel

/-- Full two-function solution characterization in `[CharP F 2]`: `f, g : F → X` satisfy
`f (x + y) - f x - f y = g (x * y) - x • g y - y • g x` if and only if `f = β + q` and `g = φ + α`
with `α, β : F → X` additive, `∀ x, α (x ^ 2) = 0`, `IsLeibnizMap φ`, and `cauchyDiff q =
leibnizDiff α`. -/
theorem cauchyDiff_eq_leibnizDiff_iff_of_charP_two {f g : F → X} :
    (∀ x y : F, f (x + y) - f x - f y = g (x * y) - x • g y - y • g x) ↔
      ∃ α β φ q : F → X,
        (∀ x y : F, α (x + y) = α x + α y) ∧
        (∀ x : F, α (x ^ 2) = 0) ∧
        (∀ x y : F, β (x + y) = β x + β y) ∧
        IsLeibnizMap φ ∧
        (∀ x y : F, q (x + y) - q x - q y = α (x * y) - x • α y - y • α x) ∧
        (∀ x : F, f x = β x + q x) ∧
        ∀ x : F, g x = φ x + α x := by
  constructor
  · intro heq
    obtain ⟨φ, α, hφ, hα, hg, hfα⟩ := exists_leibniz_add_additive_of_cauchyDiff_eq_leibnizDiff heq
    have hα_sq : ∀ x : F, α (x ^ 2) = 0 := apply_sq_eq_zero_of_charP_two hfα
    obtain ⟨q, hq⟩ := exists_cauchyDiff_eq_leibnizDiff_of_sq_eq_zero hα hα_sq
    let β : F → X := f - q
    have hβ : ∀ x y : F, β (x + y) = β x + β y := by
      rw [← cauchyDiff_eq_zero_iff, cauchyDiff_sub]
      ext ⟨x, y⟩
      simp only [Pi.sub_apply, Pi.zero_apply, cauchyDiff_apply, hfα x y, hq x y, sub_self]
    exact ⟨α, β, φ, q, hα, hα_sq, hβ, hφ, hq, fun x ↦ by dsimp [β]; abel, hg⟩
  · rintro ⟨α, β, φ, q, _, _, hβ, hφ, hq, hf, hg⟩ x y
    rw [hf (x + y), hf x, hf y, hβ x y, hg (x * y), hg y, hg x, isLeibnizMap_iff.mp hφ x y,
      smul_add, smul_add]
    calc (β x + β y + q (x + y)) - (β x + q x) - (β y + q y)
        = q (x + y) - q x - q y := by abel
      _ = α (x * y) - x • α y - y • α x := hq x y
      _ = (x • φ y + y • φ x + α (x * y)) - (x • φ y + x • α y) - (y • φ x + y • α x) := by abel

end CharTwo

/-! ### 4. Positive-Cone Corollary over Ordered Fields -/

section OrderedFieldPositiveCone

variable {F X : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [AddCommGroup X]

private lemma exists_additive_extension_of_pos {hpos : {x : F // 0 < x} → X}
    (hadd : ∀ x y : {x : F // 0 < x}, hpos ⟨x.1 + y.1, add_pos x.2 y.2⟩ = hpos x + hpos y) :
    ∃ h : F → X, (∀ u v : F, h (u + v) = h u + h v) ∧ ∀ x : {x : F // 0 < x}, h x.1 = hpos x := by
  let posPart : F → {x : F // 0 < x} := fun u ↦
    ⟨max u 0 + 1, add_pos_of_nonneg_of_pos (le_max_right u 0) one_pos⟩
  have hposPart_diff : ∀ u : F, (posPart u).1 - (posPart (-u)).1 = u := fun u ↦ by
    dsimp [posPart]
    rcases le_total 0 u with hu | hu
    · have hnu : -u ≤ 0 := neg_nonpos.mpr hu
      rw [max_eq_left hu, max_eq_right hnu]
      ring
    · have hnu : 0 ≤ -u := neg_nonneg.mpr hu
      rw [max_eq_right hu, max_eq_left hnu]
      ring
  let h : F → X := fun u ↦ hpos (posPart u) - hpos (posPart (-u))
  have hh_diff : ∀ (u : F) (p q : {x : F // 0 < x}), p.1 - q.1 = u → h u = hpos p - hpos q :=
    fun u p q hpq ↦ by
      dsimp [h]
      have hsum_val : (posPart u).1 + q.1 = p.1 + (posPart (-u)).1 := by
        have h1 := hposPart_diff u
        calc (posPart u).1 + q.1 = ((posPart u).1 - (posPart (-u)).1) + q.1 + (posPart (-u)).1 := by
              abel
          _ = (p.1 - q.1) + q.1 + (posPart (-u)).1 := by rw [h1, hpq]
          _ = p.1 + (posPart (-u)).1 := by abel
      have hsum_sub : (⟨(posPart u).1 + q.1, add_pos (posPart u).2 q.2⟩ : {x : F // 0 < x}) =
          ⟨p.1 + (posPart (-u)).1, add_pos p.2 (posPart (-u)).2⟩ := Subtype.ext hsum_val
      have hsum_map : hpos (posPart u) + hpos q = hpos p + hpos (posPart (-u)) := by
        rw [← hadd, hsum_sub, hadd]
      calc hpos (posPart u) - hpos (posPart (-u))
          = (hpos (posPart u) + hpos q) - hpos q - hpos (posPart (-u)) := by abel
        _ = (hpos p + hpos (posPart (-u))) - hpos q - hpos (posPart (-u)) := by rw [hsum_map]
        _ = hpos p - hpos q := by abel
  refine ⟨h, fun u v ↦ ?_, fun x ↦ ?_⟩
  · let pu := posPart u
    let qu := posPart (-u)
    let pv := posPart v
    let qv := posPart (-v)
    have hpq_uv : (⟨pu.1 + pv.1, add_pos pu.2 pv.2⟩ : {x : F // 0 < x}).1 -
        (⟨qu.1 + qv.1, add_pos qu.2 qv.2⟩ : {x : F // 0 < x}).1 = u + v := by
      dsimp
      have hu := hposPart_diff u
      have hv := hposPart_diff v
      calc (pu.1 + pv.1) - (qu.1 + qv.1) = (pu.1 - qu.1) + (pv.1 - qv.1) := by abel
        _ = u + v := by rw [hu, hv]
    rw [hh_diff (u + v) ⟨pu.1 + pv.1, add_pos pu.2 pv.2⟩ ⟨qu.1 + qv.1, add_pos qu.2 qv.2⟩ hpq_uv,
      hadd pu pv, hadd qu qv]
    dsimp [h, pu, qu, pv, qv]
    abel
  · let oneP : {x : F // 0 < x} := ⟨1, one_pos⟩
    have hx1 : (⟨x.1 + 1, add_pos x.2 one_pos⟩ : {x : F // 0 < x}).1 - oneP.1 = x.1 :=
      add_sub_cancel_right x.1 1
    rw [hh_diff x.1 ⟨x.1 + 1, add_pos x.2 one_pos⟩ oneP hx1, hadd x oneP, add_sub_cancel_right]

variable [Module F X]

/-- Over an ordered field `F` and an `F`-vector space `X`, any functions
`f, g : {x : F // 0 < x} → X` satisfying
`f (x + y) - f x - f y = g (x * y) - x • g y - y • g x` on `{x : F // 0 < x}` extend to global
functions `f_ext, g_ext : F → X` represented by additive functions `α, β : F → X` and a Leibniz map
`φ : F → X` via `f_ext x = β x + (1 / 2 : F) • α (x ^ 2) - x • α x` and `g_ext x = φ x + α x`. -/
theorem exists_extension_of_pos_cauchyDiff_eq_leibnizDiff {f g : {x : F // 0 < x} → X}
    (heq : ∀ x y : {x : F // 0 < x},
      f ⟨x.1 + y.1, add_pos x.2 y.2⟩ - f x - f y =
        g ⟨x.1 * y.1, mul_pos x.2 y.2⟩ - x.1 • g y - y.1 • g x) :
    ∃ f_ext g_ext α β φ : F → X,
      ((∀ x : {x : F // 0 < x}, f_ext x.1 = f x) ∧
        ∀ x : {x : F // 0 < x}, g_ext x.1 = g x) ∧
      ((∀ x y : F, α (x + y) = α x + α y) ∧
        ∀ x y : F, β (x + y) = β x + β y) ∧
      (∀ x y : F, φ (x * y) = x • φ y + y • φ x) ∧
      (∀ x : F, f_ext x = β x + (1 / 2 : F) • α (x ^ 2) - x • α x) ∧
      ∀ x : F, g_ext x = φ x + α x := by
  let Cf : {x : F // 0 < x} × {x : F // 0 < x} → X :=
    fun p ↦ f ⟨p.1.1 + p.2.1, add_pos p.1.2 p.2.2⟩ - f p.1 - f p.2
  let Cg : {x : F // 0 < x} × {x : F // 0 < x} → X :=
    fun p ↦ g ⟨p.1.1 + p.2.1, add_pos p.1.2 p.2.2⟩ - g p.1 - g p.2
  let Dg : {x : F // 0 < x} × {x : F // 0 < x} → X :=
    fun p ↦ g ⟨p.1.1 * p.2.1, mul_pos p.1.2 p.2.2⟩ - p.1.1 • g p.2 - p.2.1 • g p.1
  have hCg_symm : ∀ a b : {x : F // 0 < x}, Cg (a, b) = Cg (b, a) := fun a b ↦ by
    dsimp [Cg]
    rw [show (⟨a.1 + b.1, add_pos a.2 b.2⟩ : {x : F // 0 < x}) = ⟨b.1 + a.1, add_pos b.2 a.2⟩ from
      Subtype.ext (add_comm a.1 b.1)]
    abel
  have hCg_coc : ∀ a b c : {x : F // 0 < x},
      Cg (⟨a.1 + b.1, add_pos a.2 b.2⟩, c) + Cg (a, b) =
        Cg (a, ⟨b.1 + c.1, add_pos b.2 c.2⟩) + Cg (b, c) := fun a b c ↦ by
    dsimp [Cg]
    rw [show (⟨(a.1 + b.1) + c.1, add_pos (add_pos a.2 b.2) c.2⟩ : {x : F // 0 < x}) =
      ⟨a.1 + (b.1 + c.1), add_pos a.2 (add_pos b.2 c.2)⟩ from Subtype.ext (add_assoc a.1 b.1 c.1)]
    abel
  have hCg_dist : ∀ a b c : {x : F // 0 < x},
      Cg (⟨a.1 * c.1, mul_pos a.2 c.2⟩, ⟨b.1 * c.1, mul_pos b.2 c.2⟩) - c.1 • Cg (a, b) =
        Dg (⟨a.1 + b.1, add_pos a.2 b.2⟩, c) - Dg (a, c) - Dg (b, c) := fun a b c ↦ by
    dsimp [Cg, Dg]
    rw [show (⟨a.1 * c.1 + b.1 * c.1, add_pos (mul_pos a.2 c.2) (mul_pos b.2 c.2)⟩ :
        {x : F // 0 < x}) = ⟨(a.1 + b.1) * c.1, mul_pos (add_pos a.2 b.2) c.2⟩ from
      Subtype.ext (add_mul a.1 b.1 c.1).symm]
    simp only [smul_sub, add_smul]
    abel
  have hCf_symm : ∀ a b : {x : F // 0 < x}, Cf (a, b) = Cf (b, a) := fun a b ↦ by
    dsimp [Cf]
    rw [show (⟨a.1 + b.1, add_pos a.2 b.2⟩ : {x : F // 0 < x}) = ⟨b.1 + a.1, add_pos b.2 a.2⟩ from
      Subtype.ext (add_comm a.1 b.1)]
    abel
  have hCf_coc : ∀ a b c : {x : F // 0 < x},
      Cf (⟨a.1 + b.1, add_pos a.2 b.2⟩, c) + Cf (a, b) =
        Cf (a, ⟨b.1 + c.1, add_pos b.2 c.2⟩) + Cf (b, c) := fun a b c ↦ by
    dsimp [Cf]
    rw [show (⟨(a.1 + b.1) + c.1, add_pos (add_pos a.2 b.2) c.2⟩ : {x : F // 0 < x}) =
      ⟨a.1 + (b.1 + c.1), add_pos a.2 (add_pos b.2 c.2)⟩ from Subtype.ext (add_assoc a.1 b.1 c.1)]
    abel
  have hrel : ∀ u v z : {x : F // 0 < x},
      (Cg (⟨u.1 * z.1, mul_pos u.2 z.2⟩, ⟨v.1 * z.1, mul_pos v.2 z.2⟩) - z.1 • Cg (u, v)) -
        (Cg (⟨u.1 * z.1, mul_pos u.2 z.2⟩, ⟨u.1 * v.1, mul_pos u.2 v.2⟩) - u.1 • Cg (z, v)) = 0 :=
    fun u v z ↦ by
      have h1 := hCg_dist u v z
      have h2 := hCg_dist z v u
      have hzu : (⟨z.1 * u.1, mul_pos z.2 u.2⟩ : {x : F // 0 < x}) =
          ⟨u.1 * z.1, mul_pos u.2 z.2⟩ := Subtype.ext (mul_comm z.1 u.1)
      have hvu : (⟨v.1 * u.1, mul_pos v.2 u.2⟩ : {x : F // 0 < x}) =
          ⟨u.1 * v.1, mul_pos u.2 v.2⟩ := Subtype.ext (mul_comm v.1 u.1)
      rw [hzu, hvu] at h2
      have hdiff := congr_arg₂ (· - ·) h1 h2
      have hDgCf : ∀ a b : {x : F // 0 < x}, Dg (a, b) = Cf (a, b) := fun a b ↦ (heq a b).symm
      rw [hDgCf, hDgCf, hDgCf, hDgCf, hDgCf, hDgCf] at hdiff
      have hzv : (⟨z.1 + v.1, add_pos z.2 v.2⟩ : {x : F // 0 < x}) =
          ⟨v.1 + z.1, add_pos v.2 z.2⟩ := Subtype.ext (add_comm z.1 v.1)
      rw [hzv, hCf_symm ⟨v.1 + z.1, add_pos v.2 z.2⟩ u, hCf_symm z u, hCf_symm v u] at hdiff
      have hcoc := hCf_coc u v z
      exact hdiff.trans (by
        calc (Cf (⟨u.1 + v.1, add_pos u.2 v.2⟩, z) - Cf (u, z) - Cf (v, z)) -
              (Cf (u, ⟨v.1 + z.1, add_pos v.2 z.2⟩) - Cf (u, z) - Cf (u, v))
            = (Cf (⟨u.1 + v.1, add_pos u.2 v.2⟩, z) + Cf (u, v)) -
                (Cf (u, ⟨v.1 + z.1, add_pos v.2 z.2⟩) + Cf (v, z)) := by abel
          _ = 0 := sub_eq_zero.mpr hcoc)
  let oneP : {x : F // 0 < x} := ⟨1, one_pos⟩
  have h1y : ∀ u v : {x : F // 0 < x},
      Cg (u, ⟨u.1 * v.1, mul_pos u.2 v.2⟩) = u.1 • Cg (oneP, v) := fun u v ↦ by
    have h := hrel u v oneP
    have hu1 : (⟨u.1 * oneP.1, mul_pos u.2 oneP.2⟩ : {x : F // 0 < x}) = u :=
      Subtype.ext (mul_one u.1)
    have hv1 : (⟨v.1 * oneP.1, mul_pos v.2 oneP.2⟩ : {x : F // 0 < x}) = v :=
      Subtype.ext (mul_one v.1)
    rw [hu1, hv1, show oneP.1 = 1 from rfl, one_smul, sub_self, zero_sub, neg_eq_zero] at h
    exact sub_eq_zero.mp h
  have hdiv : ∀ u v : {x : F // 0 < x},
      Cg (u, v) = u.1 • Cg (oneP, ⟨u.1⁻¹ * v.1, mul_pos (inv_pos.mpr u.2) v.2⟩) := fun u v ↦ by
    have h := h1y u ⟨u.1⁻¹ * v.1, mul_pos (inv_pos.mpr u.2) v.2⟩
    have huv : (⟨u.1 * (u.1⁻¹ * v.1), mul_pos u.2 (mul_pos (inv_pos.mpr u.2) v.2)⟩ :
        {x : F // 0 < x}) = v := Subtype.ext (mul_inv_cancel_left₀ u.2.ne' v.1)
    rwa [huv] at h
  have hCg_hom : ∀ a b c : {x : F // 0 < x},
      Cg (⟨a.1 * c.1, mul_pos a.2 c.2⟩, ⟨b.1 * c.1, mul_pos b.2 c.2⟩) = c.1 • Cg (a, b) :=
    fun a b c ↦ by
      rw [hdiv ⟨a.1 * c.1, mul_pos a.2 c.2⟩ ⟨b.1 * c.1, mul_pos b.2 c.2⟩, hdiv a b]
      have hquot : (⟨(a.1 * c.1)⁻¹ * (b.1 * c.1),
          mul_pos (inv_pos.mpr (mul_pos a.2 c.2)) (mul_pos b.2 c.2)⟩ : {x : F // 0 < x}) =
          ⟨a.1⁻¹ * b.1, mul_pos (inv_pos.mpr a.2) b.2⟩ := by
        apply Subtype.ext
        dsimp
        have ha0 : a.1 ≠ 0 := a.2.ne'
        have hc0 : c.1 ≠ 0 := c.2.ne'
        field_simp
      rw [hquot]
      dsimp
      rw [mul_comm a.1 c.1, mul_smul]
  obtain ⟨φ, hφ, hCgφ⟩ :=
    exists_global_isLeibnizMap_pos_cauchyDiff_iff.mpr ⟨hCg_symm, hCg_coc, hCg_hom⟩
  have hα_pos_add : ∀ x y : {x : F // 0 < x},
      (g ⟨x.1 + y.1, add_pos x.2 y.2⟩ - φ (x.1 + y.1)) = (g x - φ x.1) + (g y - φ y.1) :=
    fun x y ↦ by
      have h := hCgφ x y
      dsimp [Cg] at h
      calc g ⟨x.1 + y.1, add_pos x.2 y.2⟩ - φ (x.1 + y.1)
          = (g ⟨x.1 + y.1, add_pos x.2 y.2⟩ - g x - g y) - (φ (x.1 + y.1) - φ x.1 - φ y.1) +
              (g x - φ x.1) + (g y - φ y.1) := by abel
        _ = (g x - φ x.1) + (g y - φ y.1) := by rw [h, sub_self, zero_add]
  obtain ⟨α, hα_add, hα_ext⟩ := exists_additive_extension_of_pos
    (hpos := fun x ↦ g x - φ x.1) hα_pos_add
  have hg_pos : ∀ x : {x : F // 0 < x}, g x = φ x.1 + α x.1 := fun x ↦ by
    rw [hα_ext x]
    abel
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  let q : F → X := fun u ↦ (1 / 2 : F) • α (u ^ 2) - u • α u
  have hβ_pos_add : ∀ x y : {x : F // 0 < x},
      (f ⟨x.1 + y.1, add_pos x.2 y.2⟩ - q (x.1 + y.1)) = (f x - q x.1) + (f y - q y.1) :=
    fun x y ↦ by
      have h1 := heq x y
      rw [hg_pos ⟨x.1 * y.1, mul_pos x.2 y.2⟩, hg_pos y, hg_pos x] at h1
      dsimp only at h1
      rw [isLeibnizMap_iff.mp hφ x.1 y.1, smul_add, smul_add] at h1
      have h2' : f ⟨x.1 + y.1, add_pos x.2 y.2⟩ - f x - f y = q (x.1 + y.1) - q x.1 - q y.1 := by
        calc f ⟨x.1 + y.1, add_pos x.2 y.2⟩ - f x - f y
            = (x.1 • φ y.1 + y.1 • φ x.1 + α (x.1 * y.1)) -
                (x.1 • φ y.1 + x.1 • α y.1) - (y.1 • φ x.1 + y.1 • α x.1) := h1
          _ = α (x.1 * y.1) - x.1 • α y.1 - y.1 • α x.1 := by abel
          _ = q (x.1 + y.1) - q x.1 - q y.1 :=
            (cauchyDiff_trace_of_additive h2 hα_add x.1 y.1).symm
      calc f ⟨x.1 + y.1, add_pos x.2 y.2⟩ - q (x.1 + y.1)
          = (f ⟨x.1 + y.1, add_pos x.2 y.2⟩ - f x - f y) - (q (x.1 + y.1) - q x.1 - q y.1) +
              (f x - q x.1) + (f y - q y.1) := by abel
        _ = (f x - q x.1) + (f y - q y.1) := by rw [h2', sub_self, zero_add]
  obtain ⟨β, hβ_add, hβ_ext⟩ := exists_additive_extension_of_pos
    (hpos := fun x ↦ f x - q x.1) hβ_pos_add
  let f_ext : F → X := fun u ↦ β u + (1 / 2 : F) • α (u ^ 2) - u • α u
  let g_ext : F → X := fun u ↦ φ u + α u
  refine ⟨f_ext, g_ext, α, β, φ, ⟨fun x ↦ ?_, fun x ↦ (hg_pos x).symm⟩, ⟨hα_add, hβ_add⟩,
    isLeibnizMap_iff.mp hφ, fun _ ↦ rfl, fun _ ↦ rfl⟩
  dsimp [f_ext]
  rw [hβ_ext x]
  dsimp [q]
  abel

end OrderedFieldPositiveCone

/-! ### 5. Unconditional Single-Equation Characterization of Derivations -/

section SingleEquationCharacterization

variable {F X : Type*} [Field F] [AddCommGroup X] [Module F X]

/-- Over **any** field `F` (of arbitrary characteristic, including characteristic `2`) and any
`F`-vector space `X`, given fixed nonzero scalars `lam, mu : F`, a map `f : F → X` is a ring
derivation if and only if
`lam • (f (x + y) - f x - f y) + mu • (f (x * y) - x • f y - y • f x) = 0` for all `x, y : F`. -/
theorem isRingDerivation_iff_linear_comb_eq_zero {lam mu : F} (hlam : lam ≠ 0) (hmu : mu ≠ 0)
    {f : F → X} :
    IsRingDerivation f ↔
      ∀ x y : F, lam • (f (x + y) - f x - f y) + mu • (f (x * y) - x • f y - y • f x) = 0 := by
  constructor
  · intro hf x y
    rw [hf.map_add x y, hf.map_mul x y, add_sub_cancel_left, sub_self, add_sub_cancel_left,
      sub_self, smul_zero, smul_zero, add_zero]
  · intro hcomb
    let ν : F := -(mu / lam)
    have hν : ν ≠ 0 := neg_ne_zero.mpr (div_ne_zero hmu hlam)
    let g : F → X := ν • f
    have hCfDf : ∀ x y : F, cauchyDiff f (x, y) = ν • leibnizDiff f (x, y) := fun x y ↦ by
      have h1 := congr_arg (lam⁻¹ • ·) (hcomb x y)
      rw [smul_zero, smul_add, inv_smul_smul₀ hlam, smul_smul] at h1
      have hmul : lam⁻¹ * mu = mu / lam := by rw [div_eq_mul_inv, mul_comm]
      rw [hmul, ← cauchyDiff_apply, ← leibnizDiff_apply] at h1
      have h2 := eq_neg_of_add_eq_zero_left h1
      rwa [← neg_smul] at h2
    have heq : ∀ x y : F, f (x + y) - f x - f y = g (x * y) - x • g y - y • g x := fun x y ↦ by
      rw [← cauchyDiff_apply, hCfDf x y, ← leibnizDiff_apply g x y]
      have hsmul : leibnizDiff g = ν • leibnizDiff f := leibnizDiff_smul ν f
      rw [hsmul, Pi.smul_apply]
    have hCf_hom : ∀ a b c : F, cauchyDiff f (a * c, b * c) = c • cauchyDiff f (a, b) :=
      fun a b c ↦ by
        have hg_hom := cauchyDiff_homog_of_cauchyDiff_eq_leibnizDiff heq c a b
        rw [mul_comm c a, mul_comm c b] at hg_hom
        have hCg : cauchyDiff g = ν • cauchyDiff f := cauchyDiff_smul ν f
        rw [hCg, Pi.smul_apply, Pi.smul_apply, smul_comm c ν] at hg_hom
        have hcancel := congr_arg (ν⁻¹ • ·) hg_hom
        rwa [inv_smul_smul₀ hν, inv_smul_smul₀ hν] at hcancel
    obtain ⟨ψ, hψ, hCfψ⟩ := exists_isLeibnizMap_cauchyDiff_iff.mpr
      ⟨cauchyDiff_symm f, cauchyDiff_cocycle f, hCf_hom, sum_Icc_ringChar_cauchyDiff_one f⟩
    let γ : F → X := f - ψ
    have hCγ : cauchyDiff γ = 0 := by
      rw [cauchyDiff_sub]
      ext ⟨x, y⟩
      simp only [Pi.sub_apply, Pi.zero_apply, hCfψ x y, cauchyDiff_apply, sub_self]
    have hγ_add : ∀ x y : F, γ (x + y) = γ x + γ y := cauchyDiff_eq_zero_iff.mp hCγ
    have hf_decomp : f = ψ + γ := by
      ext x
      dsimp [γ]
      abel
    have hDψ : leibnizDiff ψ = 0 := leibnizDiff_eq_zero_iff_isLeibnizMap.mpr hψ
    have hCψ_eq_Dγ : ∀ x y : F, cauchyDiff ψ (x, y) = ν • leibnizDiff γ (x, y) := fun x y ↦ by
      have hCf_eq : cauchyDiff f (x, y) = cauchyDiff ψ (x, y) := by
        rw [hf_decomp, cauchyDiff_add, hCγ, add_zero]
      have hDf_eq : leibnizDiff f (x, y) = leibnizDiff γ (x, y) := by
        rw [hf_decomp, leibnizDiff_add, hDψ, zero_add]
      rw [← hCf_eq, ← hDf_eq]
      exact hCfDf x y
    have hCψ_hom : ∀ a b c : F, cauchyDiff ψ (a * c, b * c) = c • cauchyDiff ψ (a, b) :=
      (cauchyDiff_of_isLeibnizMap hψ).2.2.1
    have hDγ_hom : ∀ a b c : F, leibnizDiff γ (a * c, b * c) = c • leibnizDiff γ (a, b) :=
      fun a b c ↦ by
        have h1 := hCψ_hom a b c
        rw [hCψ_eq_Dγ (a * c) (b * c), hCψ_eq_Dγ a b, smul_comm c ν] at h1
        have hcancel := congr_arg (ν⁻¹ • ·) h1
        rwa [inv_smul_smul₀ hν, inv_smul_smul₀ hν] at hcancel
    have hDγ_addL : ∀ x₁ x₂ y : F,
        leibnizDiff γ (x₁ + x₂, y) = leibnizDiff γ (x₁, y) + leibnizDiff γ (x₂, y) :=
      fun x₁ x₂ y ↦ by
        simp only [leibnizDiff_apply, add_mul, hγ_add, add_smul, smul_add]
        abel
    have hDγ_addR : ∀ x y₁ y₂ : F,
        leibnizDiff γ (x, y₁ + y₂) = leibnizDiff γ (x, y₁) + leibnizDiff γ (x, y₂) :=
      fun x y₁ y₂ ↦ by
        simp only [leibnizDiff_apply, mul_add, hγ_add, smul_add, add_smul]
        abel
    have hcross : ∀ x y u v : F,
        leibnizDiff γ (x * u, y * v) + leibnizDiff γ (x * v, y * u) = 0 := fun x y u v ↦ by
      have hL : leibnizDiff γ (x * (u + v), y * (u + v)) =
          (leibnizDiff γ (x * u, y * u) + leibnizDiff γ (x * v, y * v)) +
            (leibnizDiff γ (x * u, y * v) + leibnizDiff γ (x * v, y * u)) := by
        rw [mul_add x u v, mul_add y u v, hDγ_addL, hDγ_addR, hDγ_addR]
        abel
      have hR : leibnizDiff γ (x * (u + v), y * (u + v)) =
          leibnizDiff γ (x * u, y * u) + leibnizDiff γ (x * v, y * v) := by
        rw [hDγ_hom x y (u + v), add_smul, ← hDγ_hom x y u, ← hDγ_hom x y v]
      have heq_both := hL.symm.trans hR
      calc leibnizDiff γ (x * u, y * v) + leibnizDiff γ (x * v, y * u)
          = ((leibnizDiff γ (x * u, y * u) + leibnizDiff γ (x * v, y * v)) +
              (leibnizDiff γ (x * u, y * v) + leibnizDiff γ (x * v, y * u))) -
              (leibnizDiff γ (x * u, y * u) + leibnizDiff γ (x * v, y * v)) := by abel
        _ = 0 := by rw [heq_both, sub_self]
    have hDγ_formula : ∀ u y : F, leibnizDiff γ (u, y) = (u * y) • γ 1 := fun u y ↦ by
      have hc := hcross 1 y u 1
      rw [one_mul, mul_one, one_mul, mul_comm y u] at hc
      have h1w : leibnizDiff γ (1, u * y) = -((u * y) • γ 1) := by
        rw [leibnizDiff_apply, one_mul, one_smul, sub_self, zero_sub]
      rw [h1w, ← sub_eq_add_neg] at hc
      exact sub_eq_zero.mp hc
    have hγ1 : γ 1 = 0 := by
      by_cases h2 : (2 : F) = 0
      · have h11 := hCψ_eq_Dγ 1 1
        rw [cauchyDiff_apply, one_add_one_eq_two, h2, hψ.map_zero_eq_zero, hψ.map_one_eq_zero,
          sub_zero, sub_zero, hDγ_formula 1 1, one_mul, one_smul] at h11
        have hcancel := congr_arg (ν⁻¹ • ·) h11.symm
        rwa [inv_smul_smul₀ hν, smul_zero] at hcancel
      · have hhom2 := hDγ_hom 1 1 2
        rw [one_mul, hDγ_formula 2 2, hDγ_formula 1 1, one_mul, one_smul, mul_smul] at hhom2
        have htwo_add : (2 : F) • ((2 : F) • γ 1) = (2 : F) • γ 1 + (2 : F) • γ 1 := by
          rw [← one_add_one_eq_two, add_smul, one_smul]
        rw [htwo_add] at hhom2
        have h2γ1 : (2 : F) • γ 1 = 0 := add_eq_left.mp hhom2
        have hcancel := congr_arg ((2 : F)⁻¹ • ·) h2γ1
        rwa [inv_smul_smul₀ h2, smul_zero] at hcancel
    have hDγ_zero : leibnizDiff γ = 0 := by
      ext ⟨u, y⟩
      rw [Pi.zero_apply, hDγ_formula u y, hγ1, smul_zero]
    have hDf_zero : leibnizDiff f = 0 := by
      rw [hf_decomp, leibnizDiff_add, hDψ, hDγ_zero, add_zero]
    have hCf_zero : cauchyDiff f = 0 := by
      ext ⟨x, y⟩
      rw [Pi.zero_apply, hCfDf x y, hDf_zero, Pi.zero_apply, smul_zero]
    exact isRingDerivation_iff.mpr
      ⟨cauchyDiff_eq_zero_iff.mp hCf_zero,
        isLeibnizMap_iff.mp (leibnizDiff_eq_zero_iff_isLeibnizMap.mp hDf_zero)⟩

/-- Bundled `Derivation ℤ F X` corollary of `Derivation.isRingDerivation_iff_linear_comb_eq_zero`,
valid unconditionally over every field `F` of arbitrary characteristic. -/
theorem exists_derivation_iff_linear_comb_eq_zero {lam mu : F} (hlam : lam ≠ 0) (hmu : mu ≠ 0)
    {f : F → X} :
    (∃ D : _root_.Derivation ℤ F X, ⇑D = f) ↔
      ∀ x y : F, lam • (f (x + y) - f x - f y) + mu • (f (x * y) - x • f y - y • f x) = 0 := by
  rw [← isRingDerivation_iff_exists_derivation, isRingDerivation_iff_linear_comb_eq_zero hlam hmu]

end SingleEquationCharacterization

/-! ### 6. Concrete Nontrivial Intended-Domain Witnesses -/

section Witnesses

/-- Concrete nontrivial joint witness on `(ℝ, ℝ)`: there exist `f, g, α, β, φ : ℝ → ℝ` with
`α ≠ 0`, `β ≠ 0`, `φ ≠ 0` such that `α, β` are additive, `φ` is a nontrivial ring derivation on `ℝ`
satisfying the single linear-combination equation for all nonzero `lam, mu : ℝ`, `f` is
non-additive, `g` is not a Leibniz map, and `(f, g)` solves the Cauchy--Leibniz equation both on
`ℝ` and on `{x : ℝ // 0 < x}`. -/
theorem exists_nontrivial_solution_real :
    ∃ f g α β φ : ℝ → ℝ,
      α ≠ 0 ∧
      β ≠ 0 ∧
      φ ≠ 0 ∧
      IsRingDerivation φ ∧
      (∀ lam mu : ℝ, lam ≠ 0 → mu ≠ 0 →
        ∀ x y : ℝ, lam • (φ (x + y) - φ x - φ y) + mu • (φ (x * y) - x • φ y - y • φ x) = 0) ∧
      (¬ ∀ x y : ℝ, f (x + y) = f x + f y) ∧
      ¬ IsLeibnizMap g ∧
      (∀ x y : ℝ, f (x + y) - f x - f y = g (x * y) - x • g y - y • g x) ∧
      (∀ x y : {x : ℝ // 0 < x},
        f (x.1 + y.1) - f x.1 - f y.1 = g (x.1 * y.1) - x.1 • g y.1 - y.1 • g x.1) ∧
      (∀ x : ℝ, f x = β x + (1 / 2 : ℝ) • α (x ^ 2) - x • α x) ∧
      ∀ x : ℝ, g x = φ x + α x := by
  obtain ⟨φ, hφ_der, hφ_ne⟩ := exists_isRingDerivation_real_ne_zero
  let α : ℝ → ℝ := id
  let β : ℝ → ℝ := id
  let f : ℝ → ℝ := fun x ↦ β x + (1 / 2 : ℝ) • α (x ^ 2) - x • α x
  let g : ℝ → ℝ := fun x ↦ φ x + α x
  have hα_ne : α ≠ 0 := fun h ↦ one_ne_zero (_root_.congr_fun h 1)
  have hβ_ne : β ≠ 0 := fun h ↦ one_ne_zero (_root_.congr_fun h 1)
  have heq : ∀ x y : ℝ, f (x + y) - f x - f y = g (x * y) - x • g y - y • g x :=
    (cauchyDiff_eq_leibnizDiff_iff (two_ne_zero : (2 : ℝ) ≠ 0)).mpr
      ⟨α, β, φ, fun _ _ ↦ rfl, fun _ _ ↦ rfl, hφ_der.map_mul, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hf_not_add : ¬ ∀ x y : ℝ, f (x + y) = f x + f y := by
    intro hf_add
    have h11 := hf_add 1 1
    dsimp [f, α, β] at h11
    norm_num at h11
  have hg_not_leib : ¬ IsLeibnizMap g := by
    intro hg_leib
    have hg1 : g 1 = 0 := hg_leib.map_one_eq_zero
    dsimp [g, α] at hg1
    rw [hφ_der.map_one_eq_zero, zero_add] at hg1
    exact one_ne_zero hg1
  refine ⟨f, g, α, β, φ, hα_ne, hβ_ne, hφ_ne, hφ_der,
    fun lam mu hlam hmu ↦ (isRingDerivation_iff_linear_comb_eq_zero hlam hmu).mp hφ_der,
    hf_not_add, hg_not_leib, heq, fun x y ↦ heq x.1 y.1, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Concrete nontrivial characteristic-`2` derivation witness on `RatFunc (ZMod 2)`: extending the
formal polynomial derivative along the localization `Polynomial (ZMod 2) → RatFunc (ZMod 2)` yields
a nonzero ring derivation `f : RatFunc (ZMod 2) → RatFunc (ZMod 2)` satisfying the single-equation
characterization `f (x + y) - f x - f y + (f (x * y) - x • f y - y • f x) = 0`. -/
theorem exists_charTwo_derivation_ne_zero_ratFunc :
    ∃ f : RatFunc (ZMod 2) → RatFunc (ZMod 2),
      f ≠ 0 ∧
      IsRingDerivation f ∧
      ∀ x y : RatFunc (ZMod 2),
        f (x + y) - f x - f y + (f (x * y) - x • f y - y • f x) = 0 := by
  let S := Polynomial (ZMod 2)
  let K := RatFunc (ZMod 2)
  let dS : _root_.Derivation ℤ S S :=
    (isRingDerivation_polynomial_derivative (R := ZMod 2)).toDerivation
  let D₀ : _root_.Derivation ℤ S K := (Algebra.linearMap S K).compDer dS
  have _ : Algebra.FormallyEtale S K :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors S)
  let D : _root_.Derivation ℤ K K := D₀.extendOfFormallyEtale K
  have hDX : D (algebraMap S K Polynomial.X) = 1 := by
    rw [_root_.Derivation.extendOfFormallyEtale_algebraMap]
    change algebraMap S K
      ((isRingDerivation_polynomial_derivative (R := ZMod 2)).toDerivation Polynomial.X) = 1
    rw [IsRingDerivation.toDerivation_apply, Polynomial.derivative_X, map_one]
  have hf_ne : (⇑D : K → K) ≠ 0 := by
    intro h0
    have hval := _root_.congr_fun h0 (algebraMap S K Polynomial.X)
    rw [hDX, Pi.zero_apply] at hval
    exact one_ne_zero hval
  have hf_der : IsRingDerivation (⇑D : K → K) := isRingDerivation D
  refine ⟨⇑D, hf_ne, hf_der, fun x y ↦ ?_⟩
  have h1 :=
    (isRingDerivation_iff_linear_comb_eq_zero (one_ne_zero : (1 : K) ≠ 0)
      (one_ne_zero : (1 : K) ≠ 0)).mp hf_der x y
  simpa only [one_smul] using h1

end Witnesses

end Derivation

end Papers.arxiv_1307_0633
