module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Pourbarat, "Stable intersection of
   middle-$\alpha$ Cantor sets", arXiv:1306.5879 (v2), https://arxiv.org/abs/1306.5879. Original
   paper copyright (c) 2013 M. Pourbarat, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Papers.arxiv_1306_5879.MiddleAlphaThickness

import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-!
# Type-$\Sigma$ Expanding Maps and Ultrametric Shift Spaces

This module formalizes the symbolic dynamics, left-infinite shift space $\Sigma^-$ with its
compact Hausdorff topology and cylinder-length ultrametric, $C^{1+\varepsilon}$ expanding maps of
type $\Sigma$, contracting inverse branches $f_{a,b}$ and $f_{\underline{a}}$, cylinder intervals
$I(\underline{a})$, and the equivalence with Markov-domain regular Cantor presentations from
`MiddleAlphaThickness.lean`, in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_1306_5879.TwoSidedSFT`, `IsMixingSFT`, `EveryLetterOccurs`, `AdmissibleWord`:
  two-sided subshifts of finite type, topological mixing, letter occurrence, and finite words.
* `Papers.arxiv_1306_5879.LeftShiftSpace`, `thetaZero`, `thetaSuffix`, `appendRight`,
  `appendWord`: the left-infinite shift space $\Sigma^-$ with its compact Hausdorff topology.
* `Papers.arxiv_1306_5879.TypeSigmaExpandingMap`, `invBranch`, `wordInvBranch`, `wordInterval`:
  $C^{1+\varepsilon}$ expanding maps of type $\Sigma$, inverse branches $f_{a,b}$, word compositions
  $f_{\underline{a}}$, cylinder intervals $I(\underline{a})$, and equivalence with
  `RegularCantorPresentation`.
* `Papers.arxiv_1306_5879.leftShiftDist`, `metricSpaceLeftShiftOfUnitBase`: ultrametric distance
  on `LeftShiftSpace B` inducing the product topology when base intervals have unit length.

## Source correspondence

* Section 2, Part 1 (`H.tex`, lines 184–225): subshift of finite type $\Sigma$, left shift space
  $\Sigma^-$ with ultrametric $d$, expanding maps of type $\Sigma$, equivalence with Section 1
  presentations (`H.tex` line 205), inverse branches $f_{a,b}$ and $f_{\underline{a}}$, and
  cylinder intervals $I(\underline{a})$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1306_5879

open Filter Function MeasureTheory Metric Set intervalIntegral
open scoped NNReal ENNReal Topology Affine

/-! ### 1. Subshifts of finite type, admissible words, and left-infinite shift space -/

section Symbolic

variable {A : Type*}

/-- The two-sided subshift of finite type $\Sigma \subseteq A^{\mathbb{Z}}$ determined by `B`. -/
def TwoSidedSFT (B : Finset (A × A)) : Set (ℤ → A) := {ω | ∀ n : ℤ, (ω n, ω (n + 1)) ∈ B}
lemma TwoSidedSFT_def (B : Finset (A × A)) :
    TwoSidedSFT B = {ω | ∀ n : ℤ, (ω n, ω (n + 1)) ∈ B} := rfl
@[simp, grind =] lemma mem_twoSidedSFT_iff {B : Finset (A × A)} {ω : ℤ → A} :
    ω ∈ TwoSidedSFT B ↔ ∀ n : ℤ, (ω n, ω (n + 1)) ∈ B := Iff.rfl

/-- Every letter of `A` appears in at least one bi-infinite sequence of `TwoSidedSFT B`. -/
def EveryLetterOccurs (B : Finset (A × A)) : Prop :=
  ∀ a : A, ∃ ω ∈ TwoSidedSFT B, ∃ n : ℤ, ω n = a
lemma EveryLetterOccurs_def (B : Finset (A × A)) :
    EveryLetterOccurs B = ∀ a : A, ∃ ω ∈ TwoSidedSFT B, ∃ n : ℤ, ω n = a := rfl
@[simp, grind =] lemma everyLetterOccurs_iff {B : Finset (A × A)} :
    EveryLetterOccurs B ↔ ∀ a : A, ∃ ω ∈ TwoSidedSFT B, ∃ n : ℤ, ω n = a := Iff.rfl

/-- An admissible word of transition length `n` in the subshift defined by `B`. -/
structure AdmissibleWord (B : Finset (A × A)) (n : ℕ) where
  /-- Underlying letter sequence `(a_0, ..., a_n)` of the admissible word. -/
  toFun : Fin (n + 1) → A
  step_mem : ∀ k : Fin n, (toFun k.castSucc, toFun k.succ) ∈ B

instance {B : Finset (A × A)} {n : ℕ} : CoeFun (AdmissibleWord B n) (fun _ ↦ Fin (n + 1) → A) where
  coe := AdmissibleWord.toFun

@[ext] lemma AdmissibleWord.ext {B : Finset (A × A)} {n : ℕ} {w₁ w₂ : AdmissibleWord B n}
    (h : ∀ i : Fin (n + 1), w₁ i = w₂ i) : w₁ = w₂ := by
  cases w₁; cases w₂; simp only [mk.injEq]; funext i; exact h i

/-- Initial letter $a_0$ of an admissible word. -/
def AdmissibleWord.head {B : Finset (A × A)} {n : ℕ} (w : AdmissibleWord B n) : A := w 0
lemma AdmissibleWord.head_def {B : Finset (A × A)} {n : ℕ} (w : AdmissibleWord B n) :
    w.head = w 0 := rfl
@[simp, grind =] lemma AdmissibleWord.head_apply {B : Finset (A × A)} {n : ℕ}
    (w : AdmissibleWord B n) : w.head = w 0 := rfl

/-- Terminal letter $a_n$ of an admissible word. -/
def AdmissibleWord.last {B : Finset (A × A)} {n : ℕ} (w : AdmissibleWord B n) : A := w (Fin.last n)
lemma AdmissibleWord.last_def {B : Finset (A × A)} {n : ℕ} (w : AdmissibleWord B n) :
    w.last = w (Fin.last n) := rfl
@[simp, grind =] lemma AdmissibleWord.last_apply {B : Finset (A × A)} {n : ℕ}
    (w : AdmissibleWord B n) : w.last = w (Fin.last n) := rfl

/-- Zero-step admissible word `(a)` at a single letter `a : A`. -/
def AdmissibleWord.nil (B : Finset (A × A)) (a : A) : AdmissibleWord B 0 :=
  ⟨fun _ ↦ a, fun k ↦ k.elim0⟩
@[simp, grind =] lemma AdmissibleWord.nil_apply (B : Finset (A × A)) (a : A) (i : Fin 1) :
    AdmissibleWord.nil B a i = a := rfl

/-- Single-transition admissible word `(a, b)` associated with `(a, b) ∈ B`. -/
def AdmissibleWord.single {B : Finset (A × A)} (a b : A) (h : (a, b) ∈ B) :
    AdmissibleWord B 1 where
  toFun := fun i ↦ if i.val = 0 then a else b
  step_mem := fun k ↦ by have hk : k.val = 0 := by omega
                         simpa [Fin.val_castSucc, Fin.val_succ, hk] using h
@[grind =] lemma AdmissibleWord.single_head {B : Finset (A × A)} (a b : A) (h : (a, b) ∈ B) :
    (AdmissibleWord.single a b h).head = a := rfl
@[grind =] lemma AdmissibleWord.single_last {B : Finset (A × A)} (a b : A) (h : (a, b) ∈ B) :
    (AdmissibleWord.single a b h).last = b := rfl

/-- Drop the initial transition from an admissible word of length `n + 1`. -/
def AdmissibleWord.tail {B : Finset (A × A)} {n : ℕ} (w : AdmissibleWord B (n + 1)) :
    AdmissibleWord B n where
  toFun := fun i ↦ w i.succ
  step_mem := fun k ↦ by
    have h1 : k.castSucc.succ = k.succ.castSucc := by ext; simp [Fin.val_castSucc]
    rw [h1]; exact w.step_mem k.succ
@[simp, grind =] lemma AdmissibleWord.tail_apply {B : Finset (A × A)} {n : ℕ}
    (w : AdmissibleWord B (n + 1)) (i : Fin (n + 1)) : w.tail i = w i.succ := rfl
@[simp, grind =] lemma AdmissibleWord.tail_head {B : Finset (A × A)} {n : ℕ}
    (w : AdmissibleWord B (n + 1)) : w.tail.head = w 1 := rfl
@[simp, grind =] lemma AdmissibleWord.tail_last {B : Finset (A × A)} {n : ℕ}
    (w : AdmissibleWord B (n + 1)) : w.tail.last = w.last := by simp [Fin.succ_last]

/-- Drop the final transition from an admissible word of length `n + 1`. -/
def AdmissibleWord.init {B : Finset (A × A)} {n : ℕ} (w : AdmissibleWord B (n + 1)) :
    AdmissibleWord B n where
  toFun := fun i ↦ w i.castSucc
  step_mem := fun k ↦ by
    have h2 : k.succ.castSucc = k.castSucc.succ := by ext; simp [Fin.val_castSucc]
    rw [h2]; exact w.step_mem k.castSucc
@[simp, grind =] lemma AdmissibleWord.init_apply {B : Finset (A × A)} {n : ℕ}
    (w : AdmissibleWord B (n + 1)) (i : Fin (n + 1)) : w.init i = w i.castSucc := rfl
@[simp, grind =] lemma AdmissibleWord.init_head {B : Finset (A × A)} {n : ℕ}
    (w : AdmissibleWord B (n + 1)) : w.init.head = w.head := rfl
@[simp, grind =] lemma AdmissibleWord.init_last {B : Finset (A × A)} {n : ℕ}
    (w : AdmissibleWord B (n + 1)) : w.init.last = w (Fin.castSucc (Fin.last n)) := rfl

/-- Concatenation of two admissible words `w₁` and `w₂` with `w₁.last = w₂.head`. -/
def AdmissibleWord.concat {B : Finset (A × A)} {m n : ℕ} (w₁ : AdmissibleWord B m)
    (w₂ : AdmissibleWord B n) (h : w₁.last = w₂.head) : AdmissibleWord B (m + n) where
  toFun := fun i ↦ if hi : i.val ≤ m then w₁ ⟨i.val, by omega⟩ else w₂ ⟨i.val - m, by omega⟩
  step_mem := fun k ↦ by
    by_cases hk : k.val < m
    · have h1 : k.castSucc.val ≤ m := by simp [Fin.val_castSucc]; omega
      have h2 : k.succ.val ≤ m := by simp [Fin.val_succ]; omega
      rw [dite_eq_left h1, dite_eq_left h2]
      have ha : (⟨k.castSucc.val, h1.trans_lt (Nat.lt_succ_self m)⟩ : Fin (m + 1)) =
          (⟨k.val, hk⟩ : Fin m).castSucc := by ext; simp [Fin.val_castSucc]
      have hb : (⟨k.succ.val, h2.trans_lt (Nat.lt_succ_self m)⟩ : Fin (m + 1)) =
          (⟨k.val, hk⟩ : Fin m).succ := by ext; simp [Fin.val_succ]
      rw [ha, hb]; exact w₁.step_mem ⟨k.val, hk⟩
    · by_cases hkm : k.val = m
      · have hn : 0 < n := by omega
        have h1 : k.castSucc.val ≤ m := by simp [Fin.val_castSucc, hkm]
        have h2 : ¬ k.succ.val ≤ m := by simp [Fin.val_succ, hkm]
        rw [dite_eq_left h1, dite_eq_right h2]
        have ha : w₁ ⟨k.castSucc.val, h1.trans_lt (Nat.lt_succ_self m)⟩ = w₁.last := by
          rw [AdmissibleWord.last_def]; congr 1; ext; simp [Fin.val_castSucc, hkm]
        have hb : w₂ ⟨k.succ.val - m, by simp [Fin.val_succ]; omega⟩ = w₂ (⟨0, hn⟩ : Fin n).succ :=
          by congr 1; ext; simp [Fin.val_succ, hkm]
        rw [ha, h, AdmissibleWord.head_def, hb]; exact w₂.step_mem ⟨0, hn⟩
      · have h1 : ¬ k.castSucc.val ≤ m := by simp [Fin.val_castSucc]; omega
        have h2 : ¬ k.succ.val ≤ m := by simp [Fin.val_succ]; omega
        rw [dite_eq_right h1, dite_eq_right h2]
        have ha : (⟨k.castSucc.val - m, by simp [Fin.val_castSucc]; omega⟩ : Fin (n + 1)) =
            (⟨k.val - m, by omega⟩ : Fin n).castSucc := by ext; simp [Fin.val_castSucc]
        have hb : (⟨k.succ.val - m, by simp [Fin.val_succ]; omega⟩ : Fin (n + 1)) =
            (⟨k.val - m, by omega⟩ : Fin n).succ := by ext; simp [Fin.val_succ]; omega
        rw [ha, hb]; exact w₂.step_mem ⟨k.val - m, by omega⟩

@[grind =] lemma AdmissibleWord.concat_head {B : Finset (A × A)} {m n : ℕ}
    (w₁ : AdmissibleWord B m) (w₂ : AdmissibleWord B n) (h : w₁.last = w₂.head) :
    (w₁.concat w₂ h).head = w₁.head := by simp [AdmissibleWord.concat]

@[grind =] lemma AdmissibleWord.concat_last {B : Finset (A × A)} {m n : ℕ}
    (w₁ : AdmissibleWord B m) (w₂ : AdmissibleWord B n) (h : w₁.last = w₂.head) :
    (w₁.concat w₂ h).last = w₂.last := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · change (if hi : (Fin.last (m + 0)).val ≤ m then w₁ ⟨(Fin.last (m + 0)).val, _⟩
      else w₂ ⟨(Fin.last (m + 0)).val - m, _⟩) = w₂ (Fin.last 0)
    rw [dite_eq_left (by simp)]
    have ha : w₁ ⟨(Fin.last (m + 0)).val, by simp⟩ = w₁.last := by
      rw [AdmissibleWord.last_def]; congr 1
    rw [ha, h]; rfl
  · change (if hi : (Fin.last (m + n)).val ≤ m then w₁ ⟨(Fin.last (m + n)).val, _⟩
      else w₂ ⟨(Fin.last (m + n)).val - m, _⟩) = w₂ (Fin.last n)
    rw [dite_eq_right (by simp; omega)]; congr 1; ext; simp

/-- Topological mixing for a subshift of finite type. -/
def IsMixingSFT (B : Finset (A × A)) : Prop :=
  ∃ N ≥ 1, ∀ n ≥ N, ∀ a b : A, ∃ w : AdmissibleWord B n, w.head = a ∧ w.last = b
lemma IsMixingSFT_def (B : Finset (A × A)) : IsMixingSFT B =
    (∃ N ≥ 1, ∀ n ≥ N, ∀ a b : A, ∃ w : AdmissibleWord B n, w.head = a ∧ w.last = b) := rfl
@[simp, grind =] lemma isMixingSFT_iff {B : Finset (A × A)} : IsMixingSFT B ↔
    ∃ N ≥ 1, ∀ n ≥ N, ∀ a b : A, ∃ w : AdmissibleWord B n, w.head = a ∧ w.last = b := Iff.rfl

/-- The left-infinite shift space $\Sigma^- := \{(\theta_i)_{i \le 0} \mid (\theta_i, \theta_{i+1})
\in B \text{ for all } i < 0\}$. -/
def LeftShiftSpace (B : Finset (A × A)) : Type _ :=
  {θ : {z : ℤ // z ≤ 0} → A // ∀ i : ℤ, (hi : i < 0) → (θ ⟨i, hi.le⟩, θ ⟨i + 1, by omega⟩) ∈ B}
lemma LeftShiftSpace_def (B : Finset (A × A)) : LeftShiftSpace B =
    {θ : {z : ℤ // z ≤ 0} → A //
      ∀ i : ℤ, (hi : i < 0) → (θ ⟨i, hi.le⟩, θ ⟨i + 1, by omega⟩) ∈ B} := rfl

/-- Underlying sequence `{z : ℤ // z ≤ 0} → A` of an element in `LeftShiftSpace B`. -/
def LeftShiftSpace.seq {B : Finset (A × A)} (θ : LeftShiftSpace B) : {z : ℤ // z ≤ 0} → A :=
  Subtype.val θ
lemma LeftShiftSpace.step_mem {B : Finset (A × A)} (θ : LeftShiftSpace B) (i : ℤ) (hi : i < 0) :
    (θ.seq ⟨i, hi.le⟩, θ.seq ⟨i + 1, by omega⟩) ∈ B := Subtype.property θ i hi

instance {B : Finset (A × A)} : CoeFun (LeftShiftSpace B) (fun _ ↦ {z : ℤ // z ≤ 0} → A) where
  coe := LeftShiftSpace.seq

@[ext] lemma LeftShiftSpace.ext {B : Finset (A × A)} {θ₁ θ₂ : LeftShiftSpace B}
    (h : ∀ i : {z : ℤ // z ≤ 0}, θ₁ i = θ₂ i) : θ₁ = θ₂ := Subtype.ext (funext h)
lemma LeftShiftSpace.seq_injective {B : Finset (A × A)} :
    Injective (LeftShiftSpace.seq (B := B)) := Subtype.val_injective

/-- Evaluation of a left-infinite sequence at `-(k : ℕ)`. -/
def thetaAt {B : Finset (A × A)} (θ : LeftShiftSpace B) (k : ℕ) : A := θ ⟨-(k : ℤ), by omega⟩
lemma thetaAt_def {B : Finset (A × A)} (θ : LeftShiftSpace B) (k : ℕ) :
    thetaAt θ k = θ ⟨-(k : ℤ), by omega⟩ := rfl
@[simp, grind =] lemma thetaAt_apply {B : Finset (A × A)} (θ : LeftShiftSpace B) (k : ℕ) :
    thetaAt θ k = θ ⟨-(k : ℤ), by omega⟩ := rfl

/-- Zero-th coordinate $\theta_0$ of $\underline{\theta} \in \Sigma^-$. -/
def thetaZero {B : Finset (A × A)} (θ : LeftShiftSpace B) : A := θ ⟨0, le_rfl⟩
lemma thetaZero_def {B : Finset (A × A)} (θ : LeftShiftSpace B) : thetaZero θ = θ ⟨0, le_rfl⟩ := rfl
@[grind =] lemma thetaZero_eq_thetaAt_zero {B : Finset (A × A)} (θ : LeftShiftSpace B) :
    thetaAt θ 0 = thetaZero θ := rfl

/-- Left shift dropping $\theta_0$. -/
def shiftLeft {B : Finset (A × A)} (θ : LeftShiftSpace B) : LeftShiftSpace B :=
  ⟨fun z ↦ θ ⟨z.1 - 1, by omega⟩, fun i hi ↦ by
    have h2 : (⟨i + 1 - 1, by omega⟩ : {z : ℤ // z ≤ 0}) = ⟨i - 1 + 1, by omega⟩ :=
      Subtype.ext (by dsimp; omega)
    change (θ ⟨i - 1, _⟩, θ ⟨i + 1 - 1, _⟩) ∈ B; rw [h2]; exact θ.step_mem (i - 1) (by omega)⟩
@[simp, grind =] lemma shiftLeft_apply {B : Finset (A × A)} (θ : LeftShiftSpace B)
    (z : {z : ℤ // z ≤ 0}) : shiftLeft θ z = θ ⟨z.1 - 1, by omega⟩ := rfl
@[simp, grind =] lemma thetaZero_shiftLeft {B : Finset (A × A)} (θ : LeftShiftSpace B) :
    thetaZero (shiftLeft θ) = thetaAt θ 1 := rfl
lemma shiftLeft_step_mem {B : Finset (A × A)} (θ : LeftShiftSpace B) :
    (thetaZero (shiftLeft θ), thetaZero θ) ∈ B := by
  have h1 : (⟨(0 : ℤ) - 1, by omega⟩ : {z : ℤ // z ≤ 0}) = ⟨-1, by omega⟩ := rfl
  have h2 : (⟨(0 : ℤ), le_rfl⟩ : {z : ℤ // z ≤ 0}) = ⟨-1 + 1, by omega⟩ := rfl
  rw [thetaZero_def, thetaZero_def, shiftLeft_apply, h1, h2]; exact θ.step_mem (-1) (by omega)

/-- Finite suffix $\underline{\theta}^n := (\theta_{-n}, \dots, \theta_0)$ of length `n`. -/
def thetaSuffix {B : Finset (A × A)} (θ : LeftShiftSpace B) (n : ℕ) : AdmissibleWord B n where
  toFun := fun i ↦ θ ⟨(i.val : ℤ) - (n : ℤ), by omega⟩
  step_mem := fun k ↦ by
    have hk : (k.val : ℤ) - (n : ℤ) < 0 := by omega
    have h1 : (⟨(k.castSucc.val : ℤ) - (n : ℤ), by omega⟩ : {z : ℤ // z ≤ 0}) =
        ⟨(k.val : ℤ) - (n : ℤ), hk.le⟩ := Subtype.ext (by simp [Fin.val_castSucc])
    have h2 : (⟨(k.succ.val : ℤ) - (n : ℤ), by omega⟩ : {z : ℤ // z ≤ 0}) =
        ⟨(k.val : ℤ) - (n : ℤ) + 1, by omega⟩ := Subtype.ext (by simp [Fin.val_succ]; omega)
    rw [h1, h2]; exact θ.step_mem ((k.val : ℤ) - (n : ℤ)) hk
lemma thetaSuffix_def {B : Finset (A × A)} (θ : LeftShiftSpace B) (n : ℕ) :
    (thetaSuffix θ n : Fin (n + 1) → A) = fun i ↦ θ ⟨(i.val : ℤ) - (n : ℤ), by omega⟩ := rfl
@[simp, grind =] lemma thetaSuffix_apply {B : Finset (A × A)} (θ : LeftShiftSpace B) (n : ℕ)
    (i : Fin (n + 1)) : thetaSuffix θ n i = θ ⟨(i.val : ℤ) - (n : ℤ), by omega⟩ := rfl
@[grind =] lemma thetaSuffix_head {B : Finset (A × A)} (θ : LeftShiftSpace B) (n : ℕ) :
    (thetaSuffix θ n).head = thetaAt θ n := by simp
@[grind =] lemma thetaSuffix_last {B : Finset (A × A)} (θ : LeftShiftSpace B) (n : ℕ) :
    (thetaSuffix θ n).last = thetaZero θ := by simp [thetaZero_def]
@[simp, grind =] lemma thetaSuffix_zero {B : Finset (A × A)} (θ : LeftShiftSpace B) :
    thetaSuffix θ 0 = AdmissibleWord.nil B (thetaZero θ) := by
  ext i; have hi : i = 0 := by ext; omega
  subst hi; simp [thetaZero_def]

/-- Right-append a single admissible letter $a_1$ to $\underline{\theta} \in \Sigma^-$. -/
def appendRight {B : Finset (A × A)} (θ : LeftShiftSpace B) (a₁ : A)
    (h : (thetaZero θ, a₁) ∈ B) : LeftShiftSpace B :=
  ⟨fun z ↦ if hz : z.1 = 0 then a₁ else θ ⟨z.1 + 1, by omega⟩, fun i hi ↦ by
    have hi0 : i ≠ 0 := hi.ne
    change (if hz : i = 0 then a₁ else θ ⟨i + 1, _⟩,
      if hz : i + 1 = 0 then a₁ else θ ⟨i + 1 + 1, _⟩) ∈ B
    by_cases hi1 : i + 1 = 0
    · rw [dite_eq_right hi0, dite_eq_left hi1]
      have hz : (⟨i + 1, by omega⟩ : {z : ℤ // z ≤ 0}) = ⟨0, le_rfl⟩ := Subtype.ext hi1
      rwa [hz]
    · rw [dite_eq_right hi0, dite_eq_right hi1]; exact θ.step_mem (i + 1) (by omega)⟩
lemma appendRight_def {B : Finset (A × A)} (θ : LeftShiftSpace B) (a₁ : A)
    (h : (thetaZero θ, a₁) ∈ B) (z : {z : ℤ // z ≤ 0}) :
    appendRight θ a₁ h z = if hz : z.1 = 0 then a₁ else θ ⟨z.1 + 1, by omega⟩ := rfl
@[simp, grind =] lemma thetaZero_appendRight {B : Finset (A × A)} (θ : LeftShiftSpace B) (a₁ : A)
    (h : (thetaZero θ, a₁) ∈ B) : thetaZero (appendRight θ a₁ h) = a₁ := rfl
@[simp, grind =] lemma shiftLeft_appendRight {B : Finset (A × A)} (θ : LeftShiftSpace B) (a₁ : A)
    (h : (thetaZero θ, a₁) ∈ B) : shiftLeft (appendRight θ a₁ h) = θ := by
  ext z; have hz : z.1 - 1 ≠ 0 := by have := z.2; omega
  rw [shiftLeft_apply, appendRight_def, dite_eq_right hz]
  exact congrArg _ (Subtype.ext (by dsimp; omega))
@[simp, grind =] lemma appendRight_shiftLeft {B : Finset (A × A)} (θ : LeftShiftSpace B) :
    appendRight (shiftLeft θ) (thetaZero θ) (shiftLeft_step_mem θ) = θ := by
  ext z; by_cases hz : z.1 = 0
  · have hz0 : z = ⟨0, le_rfl⟩ := Subtype.ext hz; subst hz0; rfl
  · rw [appendRight_def, dite_eq_right hz, shiftLeft_apply]
    exact congrArg _ (Subtype.ext (by dsimp; omega))
@[grind =] lemma thetaSuffix_succ_appendRight {B : Finset (A × A)} (θ : LeftShiftSpace B)
    (a₁ : A) (h : (thetaZero θ, a₁) ∈ B) (n : ℕ) :
    (thetaSuffix (appendRight θ a₁ h) (n + 1)).init = thetaSuffix θ n := by
  ext i; rw [AdmissibleWord.init_apply, thetaSuffix_apply, thetaSuffix_apply, appendRight_def,
    dite_eq_right (by simp [Fin.val_castSucc]; omega)]
  exact congrArg _ (Subtype.ext (by simp [Fin.val_castSucc]; omega))

/-- Multi-step right-append of an admissible word `w` onto `θ : LeftShiftSpace B`. -/
def appendWord {B : Finset (A × A)} (θ : LeftShiftSpace B) {ℓ : ℕ} (w : AdmissibleWord B ℓ)
    (hw : w.head = thetaZero θ) : LeftShiftSpace B :=
  ⟨fun z ↦ if hz : -(ℓ : ℤ) < z.1 then w ⟨(z.1 + (ℓ : ℤ)).toNat, by omega⟩
    else θ ⟨z.1 + (ℓ : ℤ), by omega⟩,
   fun i hi ↦ by
    change (if hz : -(ℓ : ℤ) < i then w ⟨(i + (ℓ : ℤ)).toNat, _⟩ else θ ⟨i + (ℓ : ℤ), _⟩,
      if hz : -(ℓ : ℤ) < i + 1 then w ⟨(i + 1 + (ℓ : ℤ)).toNat, _⟩
      else θ ⟨i + 1 + (ℓ : ℤ), _⟩) ∈ B
    by_cases h1 : -(ℓ : ℤ) < i
    · rw [dite_eq_left h1, dite_eq_left (by omega)]
      have ha : (⟨(i + (ℓ : ℤ)).toNat, by omega⟩ : Fin (ℓ + 1)) =
          (⟨(i + (ℓ : ℤ)).toNat, by omega⟩ : Fin ℓ).castSucc := by ext; simp
      have hb : (⟨(i + 1 + (ℓ : ℤ)).toNat, by omega⟩ : Fin (ℓ + 1)) =
          (⟨(i + (ℓ : ℤ)).toNat, by omega⟩ : Fin ℓ).succ := by ext; simp; omega
      rw [ha, hb]; exact w.step_mem ⟨(i + (ℓ : ℤ)).toNat, by omega⟩
    · by_cases h2 : -(ℓ : ℤ) < i + 1
      · have hi_eq : i = -(ℓ : ℤ) := by omega
        have hℓ : 0 < ℓ := by omega
        rw [dite_eq_right h1, dite_eq_left h2]
        have hθ0 : θ ⟨i + (ℓ : ℤ), by omega⟩ = thetaZero θ := by
          rw [thetaZero_def]; exact congrArg _ (Subtype.ext (by dsimp; omega))
        have hw1 : w ⟨(i + 1 + (ℓ : ℤ)).toNat, by omega⟩ = w (⟨0, hℓ⟩ : Fin ℓ).succ := by
          congr 1; ext; simp [hi_eq]
        rw [hθ0, ← hw, AdmissibleWord.head_def, hw1]; exact w.step_mem ⟨0, hℓ⟩
      · rw [dite_eq_right h1, dite_eq_right h2]
        have hb : (⟨i + 1 + (ℓ : ℤ), by omega⟩ : {z : ℤ // z ≤ 0}) =
            ⟨i + (ℓ : ℤ) + 1, by omega⟩ := Subtype.ext (by dsimp; omega)
        rw [hb]; exact θ.step_mem (i + (ℓ : ℤ)) (by omega)⟩

lemma appendWord_def {B : Finset (A × A)} (θ : LeftShiftSpace B) {ℓ : ℕ}
    (w : AdmissibleWord B ℓ) (hw : w.head = thetaZero θ) (z : {z : ℤ // z ≤ 0}) :
    appendWord θ w hw z = if hz : -(ℓ : ℤ) < z.1 then w ⟨(z.1 + (ℓ : ℤ)).toNat, by omega⟩
      else θ ⟨z.1 + (ℓ : ℤ), by omega⟩ := rfl
@[simp, grind =] lemma thetaZero_appendWord {B : Finset (A × A)} (θ : LeftShiftSpace B) {ℓ : ℕ}
    (w : AdmissibleWord B ℓ) (hw : w.head = thetaZero θ) :
    thetaZero (appendWord θ w hw) = w.last := by
  rw [thetaZero_def, appendWord_def]
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · rw [dite_eq_right (by simp)]
    have hz : θ ⟨(⟨0, le_rfl⟩ : {z : ℤ // z ≤ 0}).1 + (0 : ℕ), by simp⟩ = thetaZero θ := rfl
    rw [hz, ← hw]; rfl
  · have hlt : -(ℓ : ℤ) < (⟨0, le_rfl⟩ : {z : ℤ // z ≤ 0}).1 := by simp; omega
    rw [dite_eq_left hlt, AdmissibleWord.last_def]; congr 1; ext; simp
@[simp, grind =] lemma appendWord_nil {B : Finset (A × A)} (θ : LeftShiftSpace B)
    (hw : (AdmissibleWord.nil B (thetaZero θ)).head = thetaZero θ) :
    appendWord θ (AdmissibleWord.nil B (thetaZero θ)) hw = θ := by
  ext z; rw [appendWord_def, dite_eq_right (by have := z.2; omega)]
  exact congrArg _ (Subtype.ext (by simp))
@[simp, grind =] lemma appendWord_single {B : Finset (A × A)} (θ : LeftShiftSpace B) (a₁ : A)
    (h : (thetaZero θ, a₁) ∈ B)
    (hw : (AdmissibleWord.single (thetaZero θ) a₁ h).head = thetaZero θ) :
    appendWord θ (AdmissibleWord.single (thetaZero θ) a₁ h) hw = appendRight θ a₁ h := by
  ext z; rw [appendWord_def, appendRight_def]
  by_cases hz : z.1 = 0
  · rw [dite_eq_left (by omega), dite_eq_left hz]; simp [AdmissibleWord.single, hz]
  · rw [dite_eq_right (by have := z.2; omega), dite_eq_right hz]; rfl

/-- Subspace product topology on `LeftShiftSpace B`. -/
@[instance_reducible] instance instTopologicalSpaceLeftShiftSpace (B : Finset (A × A)) :
    TopologicalSpace (LeftShiftSpace B) :=
  TopologicalSpace.induced LeftShiftSpace.seq (@Pi.topologicalSpace _ _ (fun _ ↦ ⊥))

private lemma isEmbedding_leftShiftSeq (B : Finset (A × A)) :
    @Topology.IsEmbedding (LeftShiftSpace B) ({z : ℤ // z ≤ 0} → A)
      (instTopologicalSpaceLeftShiftSpace B) (@Pi.topologicalSpace _ _ (fun _ ↦ ⊥))
      LeftShiftSpace.seq := by
  let _ : TopologicalSpace A := ⊥
  exact { toIsInducing := ⟨rfl⟩, injective := LeftShiftSpace.seq_injective }

/-- The left-infinite shift space `LeftShiftSpace B` over a finite alphabet is compact. -/
instance instCompactSpaceLeftShiftSpace [Finite A] (B : Finset (A × A)) :
    CompactSpace (LeftShiftSpace B) := by
  let _ : TopologicalSpace A := ⊥; have _ : DiscreteTopology A := ⟨rfl⟩
  have hrange : range (LeftShiftSpace.seq (B := B)) =
      ⋂ (i : ℤ) (hi : i < 0),
        (fun θ : {z : ℤ // z ≤ 0} → A ↦ (θ ⟨i, hi.le⟩, θ ⟨i + 1, by omega⟩)) ⁻¹'
          (B : Set (A × A)) := by
    ext θ; simp only [mem_range, mem_iInter, mem_preimage, Finset.mem_coe]
    exact ⟨fun ⟨τ, hτ⟩ i hi ↦ hτ ▸ τ.step_mem i hi, fun hθ ↦ ⟨⟨θ, hθ⟩, rfl⟩⟩
  rw [← isCompact_univ_iff]; refine (isEmbedding_leftShiftSeq B).isCompact_iff.mpr ?_
  rw [image_univ, hrange]
  exact (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    IsClosed.preimage ((continuous_apply _).prodMk (continuous_apply _))
      (isClosed_discrete (B : Set (A × A)))).isCompact

/-- The left-infinite shift space `LeftShiftSpace B` is Hausdorff. -/
instance instT2SpaceLeftShiftSpace (B : Finset (A × A)) : T2Space (LeftShiftSpace B) := by
  let _ : TopologicalSpace A := ⊥; have _ : DiscreteTopology A := ⟨rfl⟩
  exact (isEmbedding_leftShiftSeq B).t2Space

/-- Evaluation at any nonpositive coordinate is continuous on `LeftShiftSpace B`. -/
lemma continuous_eval_leftShift {B : Finset (A × A)} (z : {z : ℤ // z ≤ 0}) :
    @Continuous (LeftShiftSpace B) A (instTopologicalSpaceLeftShiftSpace B) ⊥ (fun θ ↦ θ z) := by
  let _ : TopologicalSpace A := ⊥
  exact (continuous_apply z).comp (continuous_induced_dom (f := LeftShiftSpace.seq))

/-- Right-appending `(a₀, a₁) ∈ B` is continuous on `{θ | thetaZero θ = a₀}`. -/
lemma continuous_appendRight {B : Finset (A × A)} (θ : LeftShiftSpace B) (a₁ : A)
    (h : (thetaZero θ, a₁) ∈ B) :
    Continuous (fun τ : {τ : LeftShiftSpace B // thetaZero τ = thetaZero θ} ↦
      appendRight τ.1 a₁ (by rwa [τ.2])) := by
  let _ : TopologicalSpace A := ⊥
  refine continuous_induced_rng.mpr (continuous_pi fun z ↦ ?_)
  by_cases hz : z.1 = 0
  · have h_eq : (fun τ : {τ : LeftShiftSpace B // thetaZero τ = thetaZero θ} ↦
        appendRight τ.1 a₁ (by rwa [τ.2]) z) = fun _ ↦ a₁ := funext fun _ ↦ dite_eq_left hz
    change Continuous (fun τ : {τ : LeftShiftSpace B // thetaZero τ = thetaZero θ} ↦
      appendRight τ.1 a₁ (by rwa [τ.2]) z); rw [h_eq]; exact continuous_const
  · have h_eq : (fun τ : {τ : LeftShiftSpace B // thetaZero τ = thetaZero θ} ↦
        appendRight τ.1 a₁ (by rwa [τ.2]) z) =
        fun τ ↦ τ.1 ⟨z.1 + 1, by have := z.2; omega⟩ := funext fun _ ↦ dite_eq_right hz
    change Continuous (fun τ : {τ : LeftShiftSpace B // thetaZero τ = thetaZero θ} ↦
      appendRight τ.1 a₁ (by rwa [τ.2]) z); rw [h_eq]
    exact (continuous_eval_leftShift ⟨z.1 + 1, by have := z.2; omega⟩).comp continuous_subtype_val

lemma exists_mismatch_of_ne {B : Finset (A × A)} {θ₁ θ₂ : LeftShiftSpace B}
    (hne : θ₁ ≠ θ₂) (h0 : thetaZero θ₁ = thetaZero θ₂) :
    ∃ m : ℕ, thetaAt θ₁ (m + 1) ≠ thetaAt θ₂ (m + 1) := by
  by_contra hall; push Not at hall; apply hne; ext z
  obtain ⟨k, hk⟩ : ∃ k : ℕ, z.1 = -(k : ℤ) := ⟨(-z.1).toNat, by have := z.2; omega⟩
  have hz_eq : z = ⟨-(k : ℤ), by omega⟩ := Subtype.ext hk
  rw [hz_eq]; cases k with | zero => exact h0 | succ m => exact hall m

/-- Longest common suffix length $n$ for $\theta_1 \neq \theta_2 \in \Sigma^-$ with
$\theta_{1,0} = \theta_{2,0}$ (defaulting to `0` otherwise). -/
noncomputable def commonSuffixLen [DecidableEq A] {B : Finset (A × A)}
    (θ₁ θ₂ : LeftShiftSpace B) : ℕ :=
  let _ := Classical.decEq (LeftShiftSpace B)
  if hne : θ₁ ≠ θ₂ then
    if h0 : thetaZero θ₁ = thetaZero θ₂ then Nat.find (exists_mismatch_of_ne hne h0) else 0
  else 0

private lemma thetaAt_eq_of_le_commonSuffixLen [DecidableEq A] {B : Finset (A × A)}
    {θ₁ θ₂ : LeftShiftSpace B} (hne : θ₁ ≠ θ₂) (h0 : thetaZero θ₁ = thetaZero θ₂) {j : ℕ}
    (hj : j ≤ commonSuffixLen θ₁ θ₂) : thetaAt θ₁ j = thetaAt θ₂ j := by
  cases j with
  | zero => exact h0
  | succ m =>
    have hm : m < Nat.find (exists_mismatch_of_ne hne h0) := by
      unfold commonSuffixLen at hj; rw [dite_eq_left hne, dite_eq_left h0] at hj; omega
    exact not_ne_iff.mp (Nat.find_min (exists_mismatch_of_ne hne h0) hm)

private lemma thetaAt_ne_succ_commonSuffixLen [DecidableEq A] {B : Finset (A × A)}
    {θ₁ θ₂ : LeftShiftSpace B} (hne : θ₁ ≠ θ₂) (h0 : thetaZero θ₁ = thetaZero θ₂) :
    thetaAt θ₁ (commonSuffixLen θ₁ θ₂ + 1) ≠ thetaAt θ₂ (commonSuffixLen θ₁ θ₂ + 1) := by
  have heq : commonSuffixLen θ₁ θ₂ = Nat.find (exists_mismatch_of_ne hne h0) := by
    unfold commonSuffixLen; rw [dite_eq_left hne, dite_eq_left h0]
  rw [heq]; exact Nat.find_spec (exists_mismatch_of_ne hne h0)

private lemma commonSuffixLen_comm [DecidableEq A] {B : Finset (A × A)}
    (θ₁ θ₂ : LeftShiftSpace B) : commonSuffixLen θ₁ θ₂ = commonSuffixLen θ₂ θ₁ := by
  by_cases hne : θ₁ = θ₂
  · subst hne; rfl
  · have hne' : θ₂ ≠ θ₁ := Ne.symm hne
    by_cases h0 : thetaZero θ₁ = thetaZero θ₂
    · apply le_antisymm
      · by_contra hlt; push Not at hlt
        exact thetaAt_ne_succ_commonSuffixLen hne' h0.symm
          (thetaAt_eq_of_le_commonSuffixLen hne h0 hlt).symm
      · by_contra hlt; push Not at hlt
        exact thetaAt_ne_succ_commonSuffixLen hne h0
          (thetaAt_eq_of_le_commonSuffixLen hne' h0.symm hlt).symm
    · unfold commonSuffixLen
      rw [dite_eq_left hne, dite_eq_right h0, dite_eq_left hne', dite_eq_right (Ne.symm h0)]

private lemma thetaSuffix_eq_of_le_commonSuffixLen [DecidableEq A] {B : Finset (A × A)}
    {θ₁ θ₂ : LeftShiftSpace B} (hne : θ₁ ≠ θ₂) (h0 : thetaZero θ₁ = thetaZero θ₂) {n : ℕ}
    (hn : n ≤ commonSuffixLen θ₁ θ₂) : thetaSuffix θ₁ n = thetaSuffix θ₂ n := by
  ext i
  have h := thetaAt_eq_of_le_commonSuffixLen hne h0
    (show n - i.val ≤ commonSuffixLen θ₁ θ₂ by omega)
  simp only [thetaSuffix_apply, thetaAt_apply] at h ⊢
  have hz : (⟨(i.val : ℤ) - (n : ℤ), by omega⟩ : {z : ℤ // z ≤ 0}) =
      ⟨-((n - i.val : ℕ) : ℤ), by omega⟩ := Subtype.ext (by dsimp; omega)
  rwa [hz]

end Symbolic

/-! ### 2. Type-$\Sigma$ expanding maps, inverse branches, and ultrametric distance -/

section ExpandingMap

/-- A $C^{1+\varepsilon}$ expanding map of type $\Sigma$ over a finite alphabet `A` and transition
set `B : Finset (A × A)`. -/
structure TypeSigmaExpandingMap {A : Type*} [Fintype A] [DecidableEq A] (B : Finset (A × A)) where
  /-- Left endpoints of the base intervals $I(a)$. -/
  baseLeft : A → ℝ
  /-- Right endpoints of the base intervals $I(a)$. -/
  baseRight : A → ℝ
  lt_base : ∀ a : A, baseLeft a < baseRight a
  /-- Left endpoints of the transition subintervals $I(a, b)$. -/
  subLeft : B → ℝ
  /-- Right endpoints of the transition subintervals $I(a, b)$. -/
  subRight : B → ℝ
  lt_sub : ∀ e : B, subLeft e < subRight e
  sub_subset_base : ∀ e : B, Icc (subLeft e) (subRight e) ⊆ Icc (baseLeft e.1.1) (baseRight e.1.1)
  pairwise_disjoint_sub :
    Pairwise fun e₁ e₂ : B ↦
      e₁.1.1 = e₂.1.1 → Disjoint (Icc (subLeft e₁) (subRight e₁)) (Icc (subLeft e₂) (subRight e₂))
  /-- Expanding branch map $g|_{I(a, b)}$ for each transition $(a, b) \in B$. -/
  branch : B → ℝ → ℝ
  /-- Open neighborhood of $I(a, b)$ on which `branch` is $C^1$. -/
  branchNbhd : B → Set ℝ
  isOpen_branchNbhd : ∀ e : B, IsOpen (branchNbhd e)
  sub_subset_branchNbhd : ∀ e : B, Icc (subLeft e) (subRight e) ⊆ branchNbhd e
  /-- Uniform Hölder exponent $\varepsilon > 0$ of branch derivatives. -/
  holderExp : ℝ
  holderExp_pos : 0 < holderExp
  /-- Uniform Hölder constant $C \ge 0$ of branch derivatives. -/
  holderConst : ℝ≥0
  contDiffOn_branch : ∀ e : B, ContDiffOn ℝ 1 (branch e) (branchNbhd e)
  holderOn_deriv :
    ∀ e : B,
      HolderOnWith holderConst (Real.toNNReal holderExp) (deriv (branch e))
        (Icc (subLeft e) (subRight e))
  one_lt_abs_deriv : ∀ e : B, ∀ t ∈ Icc (subLeft e) (subRight e), 1 < |deriv (branch e) t|
  image_branch :
    ∀ e : B, branch e '' Icc (subLeft e) (subRight e) = Icc (baseLeft e.1.2) (baseRight e.1.2)

variable {A : Type*} [Fintype A] [DecidableEq A] {B : Finset (A × A)}

namespace TypeSigmaExpandingMap

/-- Base compact interval $I(a) = [\text{baseLeft } a, \text{baseRight } a]$. -/
def baseInterval (g : TypeSigmaExpandingMap B) (a : A) : Set ℝ := Icc (g.baseLeft a) (g.baseRight a)
lemma baseInterval_def (g : TypeSigmaExpandingMap B) (a : A) :
    g.baseInterval a = Icc (g.baseLeft a) (g.baseRight a) := rfl
@[simp, grind =] lemma mem_baseInterval_iff (g : TypeSigmaExpandingMap B) (a : A) (x : ℝ) :
    x ∈ g.baseInterval a ↔ g.baseLeft a ≤ x ∧ x ≤ g.baseRight a := Iff.rfl

/-- Subinterval $I(e) = [\text{subLeft } e, \text{subRight } e]$ for a transition $e \in B$. -/
def subInterval (g : TypeSigmaExpandingMap B) (e : B) : Set ℝ := Icc (g.subLeft e) (g.subRight e)
lemma subInterval_def (g : TypeSigmaExpandingMap B) (e : B) :
    g.subInterval e = Icc (g.subLeft e) (g.subRight e) := rfl
@[simp, grind =] lemma mem_subInterval_iff (g : TypeSigmaExpandingMap B) (e : B) (x : ℝ) :
    x ∈ g.subInterval e ↔ g.subLeft e ≤ x ∧ x ≤ g.subRight e := Iff.rfl

/-- Length of the base interval $I(a)$. -/
def baseLength (g : TypeSigmaExpandingMap B) (a : A) : ℝ := g.baseRight a - g.baseLeft a
lemma baseLength_def (g : TypeSigmaExpandingMap B) (a : A) :
    g.baseLength a = g.baseRight a - g.baseLeft a := rfl
lemma baseLength_pos (g : TypeSigmaExpandingMap B) (a : A) : 0 < g.baseLength a :=
  sub_pos.mpr (g.lt_base a)

/-- An expanding map of type $\Sigma$ is affine if every branch restricts to $x \mapsto p x + q$. -/
def IsAffine (g : TypeSigmaExpandingMap B) : Prop :=
  ∀ e : B, ∃ p q : ℝ, ∀ x ∈ g.subInterval e, g.branch e x = p * x + q
lemma IsAffine_def (g : TypeSigmaExpandingMap B) :
    g.IsAffine = ∀ e : B, ∃ p q : ℝ, ∀ x ∈ g.subInterval e, g.branch e x = p * x + q := rfl
@[simp, grind =] lemma isAffine_iff (g : TypeSigmaExpandingMap B) :
    g.IsAffine ↔ ∀ e : B, ∃ p q : ℝ, ∀ x ∈ g.subInterval e, g.branch e x = p * x + q := Iff.rfl

lemma contDiffAt_branch (g : TypeSigmaExpandingMap B) (e : B) {t : ℝ} (ht : t ∈ g.subInterval e) :
    ContDiffAt ℝ 1 (g.branch e) t :=
  (g.contDiffOn_branch e).contDiffAt
    ((g.isOpen_branchNbhd e).mem_nhds (g.sub_subset_branchNbhd e ht))

lemma differentiableAt_branch (g : TypeSigmaExpandingMap B) (e : B) {t : ℝ}
    (ht : t ∈ g.subInterval e) : DifferentiableAt ℝ (g.branch e) t :=
  (g.contDiffAt_branch e ht).differentiableAt one_ne_zero

lemma continuousOn_branch (g : TypeSigmaExpandingMap B) (e : B) :
    ContinuousOn (g.branch e) (g.subInterval e) :=
  (g.contDiffOn_branch e).continuousOn.mono (g.sub_subset_branchNbhd e)

lemma continuousOn_deriv_branch (g : TypeSigmaExpandingMap B) (e : B) :
    ContinuousOn (deriv (g.branch e)) (g.subInterval e) :=
  (((contDiffOn_succ_iff_deriv_of_isOpen (n := 0) (g.isOpen_branchNbhd e)).mp
    (g.contDiffOn_branch e)).2.2.continuousOn).mono (g.sub_subset_branchNbhd e)

lemma deriv_branch_ne_zero (g : TypeSigmaExpandingMap B) (e : B) {t : ℝ}
    (ht : t ∈ g.subInterval e) : deriv (g.branch e) t ≠ 0 := by
  intro h0; have h1 := g.one_lt_abs_deriv e t ht; rw [h0, abs_zero] at h1; linarith

/-- On each connected subinterval $I(e)$, `deriv (branch e)` is either $> 1$ or $< -1$ everywhere.
-/
theorem deriv_branch_sign_dichotomy (g : TypeSigmaExpandingMap B) (e : B) :
    (∀ t ∈ g.subInterval e, 1 < deriv (g.branch e) t) ∨
      (∀ t ∈ g.subInterval e, deriv (g.branch e) t < -1) := by
  have hleft : g.subLeft e ∈ g.subInterval e := left_mem_Icc.mpr (g.lt_sub e).le
  have hconn : IsPreconnected (deriv (g.branch e) '' Icc (g.subLeft e) (g.subRight e)) :=
    isPreconnected_Icc.image _ (g.continuousOn_deriv_branch e)
  rcases lt_abs.mp (g.one_lt_abs_deriv e (g.subLeft e) hleft) with hpos | hneg
  · left; intro t ht
    rcases lt_abs.mp (g.one_lt_abs_deriv e t ht) with htpos | htneg
    · exact htpos
    · exfalso
      rcases hconn.ordConnected.out (mem_image_of_mem _ ht) (mem_image_of_mem _ hleft)
        ⟨(by linarith : deriv (g.branch e) t ≤ 0), hpos.le.trans' zero_le_one⟩ with ⟨z, hz, hz0⟩
      exact g.deriv_branch_ne_zero e hz hz0
  · right; intro t ht
    rcases lt_abs.mp (g.one_lt_abs_deriv e t ht) with htpos | htneg
    · exfalso
      rcases hconn.ordConnected.out (mem_image_of_mem _ hleft) (mem_image_of_mem _ ht)
        ⟨by linarith, zero_le_one.trans htpos.le⟩ with ⟨z, hz, hz0⟩
      exact g.deriv_branch_ne_zero e hz hz0
    · linarith

/-- Every branch `g.branch e` is strictly monotone or strictly antitone on `g.subInterval e`. -/
theorem strictMonoOn_or_strictAntiOn_branch (g : TypeSigmaExpandingMap B) (e : B) :
    StrictMonoOn (g.branch e) (g.subInterval e) ∨ StrictAntiOn (g.branch e) (g.subInterval e) := by
  rcases g.deriv_branch_sign_dichotomy e with hpos | hneg
  · left
    exact strictMonoOn_of_deriv_pos (convex_Icc _ _) (g.continuousOn_branch e) fun x hx ↦
      zero_lt_one.trans (hpos x (interior_subset hx))
  · right
    have hneg_mono : StrictMonoOn (-(g.branch e)) (g.subInterval e) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) (g.continuousOn_branch e).neg fun x hx ↦ by
        rw [deriv.neg]; linarith [hneg x (interior_subset hx)]
    exact fun _ hx _ hy hxy ↦ neg_lt_neg_iff.mp (hneg_mono hx hy hxy)

/-- Every branch `g.branch e` is injective on `g.subInterval e`. -/
theorem injOn_branch (g : TypeSigmaExpandingMap B) (e : B) :
    InjOn (g.branch e) (g.subInterval e) :=
  (g.strictMonoOn_or_strictAntiOn_branch e).elim StrictMonoOn.injOn StrictAntiOn.injOn

/-- Every branch `g.branch e` maps `g.subInterval e` bijectively onto `g.baseInterval e.1.2`. -/
theorem bijOn_branch (g : TypeSigmaExpandingMap B) (e : B) :
    BijOn (g.branch e) (g.subInterval e) (g.baseInterval e.1.2) := by
  refine ⟨fun x hx ↦ ?_, g.injOn_branch e, fun y hy ↦ ?_⟩
  · rw [baseInterval_def, ← g.image_branch e]; exact mem_image_of_mem _ hx
  · rwa [baseInterval_def, ← g.image_branch e] at hy

/-- Contracting inverse branch $f_{a,b} := (g|_{I(a,b)})^{-1}$. -/
noncomputable def invBranch (g : TypeSigmaExpandingMap B) (e : B) : ℝ → ℝ :=
  invFunOn (g.branch e) (g.subInterval e)
lemma invBranch_def (g : TypeSigmaExpandingMap B) (e : B) :
    g.invBranch e = invFunOn (g.branch e) (g.subInterval e) := rfl
lemma invOn_invBranch (g : TypeSigmaExpandingMap B) (e : B) :
    InvOn (g.invBranch e) (g.branch e) (g.subInterval e) (g.baseInterval e.1.2) :=
  (g.bijOn_branch e).invOn_invFunOn
@[simp, grind =] lemma invBranch_branch (g : TypeSigmaExpandingMap B) (e : B) {t : ℝ}
    (ht : t ∈ g.subInterval e) : g.invBranch e (g.branch e t) = t := (g.invOn_invBranch e).1 ht
@[simp, grind =] lemma branch_invBranch (g : TypeSigmaExpandingMap B) (e : B) {x : ℝ}
    (hx : x ∈ g.baseInterval e.1.2) : g.branch e (g.invBranch e x) = x :=
  (g.invOn_invBranch e).2 hx

lemma mapsTo_invBranch (g : TypeSigmaExpandingMap B) (e : B) :
    MapsTo (g.invBranch e) (g.baseInterval e.1.2) (g.subInterval e) := by
  intro x hx
  have hx' : x ∈ g.branch e '' g.subInterval e := by
    rw [subInterval_def, g.image_branch e, ← baseInterval_def]; exact hx
  exact invFunOn_mem hx'

/-- `invBranch e` maps `baseInterval e.1.2` bijectively onto `subInterval e`. -/
theorem bijOn_invBranch (g : TypeSigmaExpandingMap B) (e : B) :
    BijOn (g.invBranch e) (g.baseInterval e.1.2) (g.subInterval e) :=
  (g.invOn_invBranch e).symm.bijOn (g.mapsTo_invBranch e) (g.bijOn_branch e).mapsTo

@[simp, grind =] lemma image_invBranch_baseInterval (g : TypeSigmaExpandingMap B) (e : B) :
    g.invBranch e '' g.baseInterval e.1.2 = g.subInterval e := (g.bijOn_invBranch e).image_eq

/-- Every inverse branch `g.invBranch e` is strictly monotone or strictly antitone. -/
theorem strictMonoOn_or_strictAntiOn_invBranch (g : TypeSigmaExpandingMap B) (e : B) :
    StrictMonoOn (g.invBranch e) (g.baseInterval e.1.2) ∨
      StrictAntiOn (g.invBranch e) (g.baseInterval e.1.2) := by
  rcases g.strictMonoOn_or_strictAntiOn_branch e with hmono | hanti
  · left; intro x hx y hy hxy; by_contra hle; push Not at hle
    rcases hle.eq_or_lt with heq | hlt
    · exact hxy.ne (by rw [← g.branch_invBranch e hx, ← g.branch_invBranch e hy, heq])
    · have hbx := hmono (g.mapsTo_invBranch e hy) (g.mapsTo_invBranch e hx) hlt
      rw [g.branch_invBranch e hy, g.branch_invBranch e hx] at hbx; linarith
  · right; intro x hx y hy hxy; by_contra hle; push Not at hle
    rcases hle.eq_or_lt with heq | hlt
    · exact hxy.ne (by rw [← g.branch_invBranch e hx, ← g.branch_invBranch e hy, heq])
    · have hbx := hanti (g.mapsTo_invBranch e hx) (g.mapsTo_invBranch e hy) hlt
      rw [g.branch_invBranch e hx, g.branch_invBranch e hy] at hbx; linarith

/-- Bundled homeomorphism between `g.subInterval e` and `g.baseInterval e.1.2`. -/
noncomputable def branchHomeomorph (g : TypeSigmaExpandingMap B) (e : B) :
    g.subInterval e ≃ₜ g.baseInterval e.1.2 := by
  have _ : CompactSpace (g.subInterval e) := isCompact_iff_compactSpace.mp isCompact_Icc
  let equiv : g.subInterval e ≃ g.baseInterval e.1.2 :=
    { toFun := fun t ↦ ⟨g.branch e t.1, (g.bijOn_branch e).mapsTo t.2⟩
      invFun := fun x ↦ ⟨g.invBranch e x.1, g.mapsTo_invBranch e x.2⟩
      left_inv := fun t ↦ Subtype.ext (g.invBranch_branch e t.2)
      right_inv := fun x ↦ Subtype.ext (g.branch_invBranch e x.2) }
  exact (((g.continuousOn_branch e).comp_continuous continuous_subtype_val
    fun t ↦ t.2).subtype_mk _).homeoOfEquivCompactToT2 (f := equiv)

lemma continuousOn_invBranch (g : TypeSigmaExpandingMap B) (e : B) :
    ContinuousOn (g.invBranch e) (g.baseInterval e.1.2) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp (g.branchHomeomorph e).continuous_symm

/-- Differentiability of `invBranch e` within `baseInterval e.1.2`. -/
theorem hasDerivWithinAt_invBranch (g : TypeSigmaExpandingMap B) (e : B) {x : ℝ}
    (hx : x ∈ g.baseInterval e.1.2) :
    HasDerivWithinAt (g.invBranch e) (deriv (g.branch e) (g.invBranch e x))⁻¹
      (g.baseInterval e.1.2) x := by
  have ht : g.invBranch e x ∈ g.subInterval e := g.mapsTo_invBranch e hx
  have hf_ne : deriv (g.branch e) (g.invBranch e x) ≠ 0 := g.deriv_branch_ne_zero e ht
  let f'equiv : ℝ ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv (g.branch e) (g.invBranch e x)) hf_ne)
  have hf_eq : (f'equiv : ℝ →L[ℝ] ℝ) =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv (g.branch e) (g.invBranch e x)) := by
    ext; simp [f'equiv, ContinuousLinearEquiv.unitsEquivAut_apply]
  have hf_fderiv' : HasFDerivWithinAt (g.branch e) (f'equiv : ℝ →L[ℝ] ℝ)
      (g.subInterval e) (g.invBranch e x) := by
    rw [hf_eq]; exact (g.differentiableAt_branch e ht).hasDerivAt.hasDerivWithinAt.hasFDerivWithinAt
  have htend := (g.continuousOn_invBranch e x hx).tendsto_nhdsWithin (g.mapsTo_invBranch e)
  have hfg : ∀ᶠ y in 𝓝[g.baseInterval e.1.2] x, g.branch e (g.invBranch e y) = y := by
    filter_upwards [self_mem_nhdsWithin] with y hy; exact g.branch_invBranch e hy
  have hinv_fderiv := HasFDerivWithinAt.of_local_left_inverse htend hf_fderiv' hx hfg
  have hsymm_one : f'equiv.symm 1 = (deriv (g.branch e) (g.invBranch e x))⁻¹ := by
    apply f'equiv.injective; rw [f'equiv.apply_symm_apply]
    simp [f'equiv, ContinuousLinearEquiv.unitsEquivAut_apply, inv_mul_cancel₀ hf_ne]
  simpa [hsymm_one] using hinv_fderiv.hasDerivWithinAt

lemma derivWithin_invBranch (g : TypeSigmaExpandingMap B) (e : B) {x : ℝ}
    (hx : x ∈ g.baseInterval e.1.2) :
    derivWithin (g.invBranch e) (g.baseInterval e.1.2) x =
      (deriv (g.branch e) (g.invBranch e x))⁻¹ :=
  (g.hasDerivWithinAt_invBranch e hx).derivWithin (uniqueDiffOn_Icc (g.lt_base e.1.2) x hx)

lemma contDiffOn_invBranch (g : TypeSigmaExpandingMap B) (e : B) :
    ContDiffOn ℝ 1 (g.invBranch e) (g.baseInterval e.1.2) := by
  rw [baseInterval_def, contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc (g.lt_base e.1.2)),
    ← baseInterval_def]
  refine ⟨fun x hx ↦ (g.hasDerivWithinAt_invBranch e hx).differentiableWithinAt, ?_⟩
  refine ContinuousOn.congr ?_ (fun x hx ↦ g.derivWithin_invBranch e hx)
  exact ((g.continuousOn_deriv_branch e).comp (g.continuousOn_invBranch e)
    (g.mapsTo_invBranch e)).inv₀ fun x hx ↦ g.deriv_branch_ne_zero e (g.mapsTo_invBranch e hx)

/-- Minimum expansion factor $\gamma_{\min} > 1$ across all transitions $e \in B$. -/
noncomputable def minExpansion (g : TypeSigmaExpandingMap B) : ℝ :=
  if hB : B.Nonempty then
    B.attach.inf' (Finset.attach_nonempty_iff.mpr hB) fun e ↦
      sInf ((fun t ↦ |deriv (g.branch e) t|) '' g.subInterval e)
  else 2

/-- Maximum expansion factor $\gamma_{\max} \ge \gamma_{\min} > 1$ across all transitions $e \in B$.
-/
noncomputable def maxExpansion (g : TypeSigmaExpandingMap B) : ℝ :=
  if hB : B.Nonempty then
    B.attach.sup' (Finset.attach_nonempty_iff.mpr hB) fun e ↦
      sSup ((fun t ↦ |deriv (g.branch e) t|) '' g.subInterval e)
  else 2

lemma one_lt_minExpansion (g : TypeSigmaExpandingMap B) : 1 < g.minExpansion := by
  unfold minExpansion; split_ifs with hB
  · rw [Finset.lt_inf'_iff]; intro e _
    have hcomp : IsCompact ((fun t ↦ |deriv (g.branch e) t|) '' g.subInterval e) :=
      isCompact_Icc.image_of_continuousOn (g.continuousOn_deriv_branch e).abs
    have hne : ((fun t ↦ |deriv (g.branch e) t|) '' g.subInterval e).Nonempty :=
      (nonempty_Icc.mpr (g.lt_sub e).le).image _
    rcases hcomp.sInf_mem hne with ⟨t, ht, hts⟩
    rw [← hts]; exact g.one_lt_abs_deriv e t ht
  · norm_num

lemma minExpansion_le_abs_deriv_branch (g : TypeSigmaExpandingMap B) (e : B) {t : ℝ}
    (ht : t ∈ g.subInterval e) : g.minExpansion ≤ |deriv (g.branch e) t| := by
  have hB : B.Nonempty := ⟨e.1, e.2⟩
  unfold minExpansion; rw [dite_eq_left hB]
  refine (Finset.inf'_le _ (Finset.mem_attach _ e)).trans ?_
  have hcomp : IsCompact ((fun s ↦ |deriv (g.branch e) s|) '' g.subInterval e) :=
    isCompact_Icc.image_of_continuousOn (g.continuousOn_deriv_branch e).abs
  exact csInf_le hcomp.bddBelow (mem_image_of_mem _ ht)

lemma abs_deriv_branch_le_maxExpansion (g : TypeSigmaExpandingMap B) (e : B) {t : ℝ}
    (ht : t ∈ g.subInterval e) : |deriv (g.branch e) t| ≤ g.maxExpansion := by
  have hB : B.Nonempty := ⟨e.1, e.2⟩
  unfold maxExpansion; rw [dite_eq_left hB]
  refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_attach _ e))
  have hcomp : IsCompact ((fun s ↦ |deriv (g.branch e) s|) '' g.subInterval e) :=
    isCompact_Icc.image_of_continuousOn (g.continuousOn_deriv_branch e).abs
  exact le_csSup hcomp.bddAbove (mem_image_of_mem _ ht)

lemma minExpansion_le_maxExpansion (g : TypeSigmaExpandingMap B) :
    g.minExpansion ≤ g.maxExpansion := by
  by_cases hB : B.Nonempty
  · rcases hB with ⟨ev, he⟩
    have ht : g.subLeft ⟨ev, he⟩ ∈ g.subInterval ⟨ev, he⟩ := left_mem_Icc.mpr (g.lt_sub _).le
    exact (g.minExpansion_le_abs_deriv_branch _ ht).trans (g.abs_deriv_branch_le_maxExpansion _ ht)
  · simp [minExpansion, maxExpansion, hB]

lemma le_minExpansion (g : TypeSigmaExpandingMap B) (hB : B.Nonempty) {c : ℝ}
    (hc : ∀ e : B, ∀ t ∈ g.subInterval e, c ≤ |deriv (g.branch e) t|) : c ≤ g.minExpansion := by
  unfold minExpansion; rw [dite_eq_left hB, Finset.le_inf'_iff]; intro e _
  exact le_csInf ((nonempty_Icc.mpr (g.lt_sub e).le).image _) fun _ ⟨t, ht, h⟩ ↦ h ▸ hc e t ht

lemma maxExpansion_le (g : TypeSigmaExpandingMap B) (hB : B.Nonempty) {c : ℝ}
    (hc : ∀ e : B, ∀ t ∈ g.subInterval e, |deriv (g.branch e) t| ≤ c) : g.maxExpansion ≤ c := by
  unfold maxExpansion; rw [dite_eq_left hB, Finset.sup'_le_iff]; intro e _
  exact csSup_le ((nonempty_Icc.mpr (g.lt_sub e).le).image _) fun _ ⟨t, ht, h⟩ ↦ h ▸ hc e t ht

/-- Uniform upper contraction factor $\lambda := \gamma_{\min}^{-1} \in (0, 1)$. -/
noncomputable def contractionRate (g : TypeSigmaExpandingMap B) : ℝ := (g.minExpansion)⁻¹

lemma contractionRate_def (g : TypeSigmaExpandingMap B) :
    g.contractionRate = (g.minExpansion)⁻¹ := rfl

/-- Uniform lower derivative bound $\mu := \gamma_{\max}^{-1} \in (0, \lambda]$. -/
noncomputable def minContractionRate (g : TypeSigmaExpandingMap B) : ℝ := (g.maxExpansion)⁻¹

lemma minContractionRate_def (g : TypeSigmaExpandingMap B) :
    g.minContractionRate = (g.maxExpansion)⁻¹ := rfl

lemma minContractionRate_pos (g : TypeSigmaExpandingMap B) : 0 < g.minContractionRate :=
  inv_pos.mpr ((zero_lt_one.trans g.one_lt_minExpansion).trans_le g.minExpansion_le_maxExpansion)
lemma minContractionRate_le_contractionRate (g : TypeSigmaExpandingMap B) :
    g.minContractionRate ≤ g.contractionRate :=
  inv_anti₀ (zero_lt_one.trans g.one_lt_minExpansion) g.minExpansion_le_maxExpansion
lemma contractionRate_lt_one (g : TypeSigmaExpandingMap B) : g.contractionRate < 1 :=
  inv_lt_one_of_one_lt₀ g.one_lt_minExpansion
lemma contractionRate_pos (g : TypeSigmaExpandingMap B) : 0 < g.contractionRate :=
  g.minContractionRate_pos.trans_le g.minContractionRate_le_contractionRate

/-- Uniform upper and lower contraction bounds on `|derivWithin (g.invBranch e)|`. -/
theorem abs_derivWithin_invBranch_bounds (g : TypeSigmaExpandingMap B) (e : B) {x : ℝ}
    (hx : x ∈ g.baseInterval e.1.2) :
    g.minContractionRate ≤ |derivWithin (g.invBranch e) (g.baseInterval e.1.2) x| ∧
      |derivWithin (g.invBranch e) (g.baseInterval e.1.2) x| ≤ g.contractionRate := by
  rw [g.derivWithin_invBranch e hx, abs_inv]
  have ht := g.mapsTo_invBranch e hx
  have h1 := g.minExpansion_le_abs_deriv_branch e ht
  have hmin_pos : 0 < g.minExpansion := zero_lt_one.trans g.one_lt_minExpansion
  exact ⟨inv_anti₀ (hmin_pos.trans_le h1) (g.abs_deriv_branch_le_maxExpansion e ht),
    inv_anti₀ hmin_pos h1⟩

/-- Uniform contraction witness $(\mu, \lambda)$ with $0 < \mu \le \lambda < 1$. -/
theorem exists_uniform_contraction_bounds (g : TypeSigmaExpandingMap B) :
    ∃ μ lam : ℝ, 0 < μ ∧ μ ≤ lam ∧ lam < 1 ∧
      ∀ e : B, ∀ x ∈ g.baseInterval e.1.2,
        μ ≤ |derivWithin (g.invBranch e) (g.baseInterval e.1.2) x| ∧
          |derivWithin (g.invBranch e) (g.baseInterval e.1.2) x| ≤ lam :=
  ⟨g.minContractionRate, g.contractionRate, g.minContractionRate_pos,
    g.minContractionRate_le_contractionRate, g.contractionRate_lt_one,
    fun e _ hx ↦ g.abs_derivWithin_invBranch_bounds e hx⟩

lemma lipschitzOnWith_invBranch (g : TypeSigmaExpandingMap B) (e : B) :
    LipschitzOnWith (Real.toNNReal g.contractionRate) (g.invBranch e) (g.baseInterval e.1.2) := by
  refine Convex.lipschitzOnWith_of_nnNorm_derivWithin_le (convex_Icc _ _)
    (fun x hx ↦ (g.hasDerivWithinAt_invBranch e hx).differentiableWithinAt) fun x hx ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
    Real.coe_toNNReal _ g.contractionRate_pos.le]
  exact (g.abs_derivWithin_invBranch_bounds e hx).2

lemma dist_invBranch_le (g : TypeSigmaExpandingMap B) (e : B) {x y : ℝ}
    (hx : x ∈ g.baseInterval e.1.2) (hy : y ∈ g.baseInterval e.1.2) :
    |g.invBranch e x - g.invBranch e y| ≤ g.contractionRate * |x - y| := by
  simpa [Real.dist_eq, Real.coe_toNNReal _ g.contractionRate_pos.le] using
    (g.lipschitzOnWith_invBranch e).dist_le_mul x hx y hy

private lemma abs_log_sub_log_le_of_one_le {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    |Real.log u - Real.log v| ≤ |u - v| := by
  have hlip : LipschitzOnWith 1 Real.log (Ici (1 : ℝ)) := by
    refine Convex.lipschitzOnWith_of_nnNorm_derivWithin_le (convex_Ici 1)
      (fun x (hx : 1 ≤ x) ↦ (Real.differentiableAt_log (by linarith)).differentiableWithinAt)
      fun x (hx : 1 ≤ x) ↦ ?_
    have hderiv : HasDerivWithinAt Real.log x⁻¹ (Ici 1) x :=
      (Real.hasDerivAt_log (by linarith)).hasDerivWithinAt
    rw [hderiv.derivWithin (uniqueDiffOn_Ici 1 x hx), ← NNReal.coe_le_coe, coe_nnNorm,
      Real.norm_eq_abs, abs_of_pos (by positivity), NNReal.coe_one]
    exact inv_le_one_of_one_le₀ hx
  simpa [Real.dist_eq] using hlip.dist_le_mul u hu v hv

/-- Explicit uniform Hölder constant for `x ↦ log |derivWithin (g.invBranch e) ... x|`. -/
noncomputable def logDerivHolderConst (g : TypeSigmaExpandingMap B) : ℝ≥0 :=
  g.holderConst * (Real.toNNReal g.contractionRate) ^ g.holderExp

lemma logDerivHolderConst_coe (g : TypeSigmaExpandingMap B) :
    (g.logDerivHolderConst : ℝ) = (g.holderConst : ℝ) * g.contractionRate ^ g.holderExp := by
  rw [logDerivHolderConst, NNReal.coe_mul, NNReal.coe_rpow,
    Real.coe_toNNReal _ g.contractionRate_pos.le]

/-- Uniform `holderExp`-Hölder bound on `x ↦ log |derivWithin (g.invBranch e) ... x|`. -/
theorem abs_log_abs_derivWithin_invBranch_sub_le (g : TypeSigmaExpandingMap B) (e : B) {x y : ℝ}
    (hx : x ∈ g.baseInterval e.1.2) (hy : y ∈ g.baseInterval e.1.2) :
    abs (Real.log |derivWithin (g.invBranch e) (g.baseInterval e.1.2) x| -
        Real.log |derivWithin (g.invBranch e) (g.baseInterval e.1.2) y|) ≤
      (g.logDerivHolderConst : ℝ) * |x - y| ^ g.holderExp := by
  rw [g.derivWithin_invBranch e hx, g.derivWithin_invBranch e hy, abs_inv, abs_inv,
    Real.log_inv, Real.log_inv, neg_sub_neg, abs_sub_comm]
  have htx := g.mapsTo_invBranch e hx; have hty := g.mapsTo_invBranch e hy
  have h1 := abs_log_sub_log_le_of_one_le (g.one_lt_abs_deriv e _ htx).le
    (g.one_lt_abs_deriv e _ hty).le
  have h2 := abs_abs_sub_abs_le_abs_sub (deriv (g.branch e) (g.invBranch e x))
    (deriv (g.branch e) (g.invBranch e y))
  have h3 := (g.holderOn_deriv e).dist_le htx hty
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ g.holderExp_pos.le] at h3
  have hmul : (g.holderConst : ℝ) * |g.invBranch e x - g.invBranch e y| ^ g.holderExp ≤
      (g.holderConst : ℝ) * (g.contractionRate * |x - y|) ^ g.holderExp :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) (g.dist_invBranch_le e hx hy) g.holderExp_pos.le)
      (NNReal.coe_nonneg _)
  have heq : (g.holderConst : ℝ) * (g.contractionRate * |x - y|) ^ g.holderExp =
      (g.logDerivHolderConst : ℝ) * |x - y| ^ g.holderExp := by
    rw [Real.mul_rpow g.contractionRate_pos.le (abs_nonneg _), ← mul_assoc]
    simp [logDerivHolderConst, Real.coe_toNNReal _ g.contractionRate_pos.le]
  exact ((h1.trans h2).trans h3).trans (heq ▸ hmul)

/-- `x ↦ log |derivWithin (g.invBranch e) (g.baseInterval e.1.2) x|` is `holderExp`-Hölder. -/
theorem holderOnWith_log_abs_derivWithin_invBranch (g : TypeSigmaExpandingMap B) (e : B) :
    HolderOnWith g.logDerivHolderConst (Real.toNNReal g.holderExp)
      (fun x ↦ Real.log |derivWithin (g.invBranch e) (g.baseInterval e.1.2) x|)
      (g.baseInterval e.1.2) := by
  intro x hx y hy
  rw [edist_nndist, edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ (NNReal.coe_nonneg _),
    ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_mul,
    NNReal.coe_rpow, coe_nndist, coe_nndist, Real.dist_eq, Real.dist_eq,
    Real.coe_toNNReal _ g.holderExp_pos.le]
  exact g.abs_log_abs_derivWithin_invBranch_sub_le e hx hy

/-- Word contracting map $f_{\underline{a}} := f_{a_0, a_1} \circ \dots \circ f_{a_{n-1}, a_n}$. -/
noncomputable def wordInvBranch (g : TypeSigmaExpandingMap B) :
    ∀ {n : ℕ}, AdmissibleWord B n → ℝ → ℝ
  | 0, _ => id
  | _ + 1, w => g.invBranch ⟨(w 0, w 1), w.step_mem 0⟩ ∘ g.wordInvBranch w.tail

lemma wordInvBranch_zero (g : TypeSigmaExpandingMap B) (w : AdmissibleWord B 0) :
    g.wordInvBranch w = id := rfl
@[simp, grind =] lemma wordInvBranch_zero_apply (g : TypeSigmaExpandingMap B)
    (w : AdmissibleWord B 0) (x : ℝ) : g.wordInvBranch w x = x := rfl
lemma wordInvBranch_succ (g : TypeSigmaExpandingMap B) {n : ℕ} (w : AdmissibleWord B (n + 1)) :
    g.wordInvBranch w = g.invBranch ⟨(w 0, w 1), w.step_mem 0⟩ ∘ g.wordInvBranch w.tail := rfl
@[simp, grind =] lemma wordInvBranch_succ_apply (g : TypeSigmaExpandingMap B) {n : ℕ}
    (w : AdmissibleWord B (n + 1)) (x : ℝ) :
    g.wordInvBranch w x = g.invBranch ⟨(w 0, w 1), w.step_mem 0⟩ (g.wordInvBranch w.tail x) := rfl

lemma wordInvBranch_init_comp (g : TypeSigmaExpandingMap B) {n : ℕ}
    (w : AdmissibleWord B (n + 1)) :
    g.wordInvBranch w =
      g.wordInvBranch w.init ∘
        g.invBranch ⟨(w (Fin.last n).castSucc, w (Fin.last n).succ),
          w.step_mem (Fin.last n)⟩ := by
  induction n with
  | zero => funext x; simp
  | succ m ih =>
    funext x
    have htail_init : w.tail.init = w.init.tail := by ext i; rfl
    have hstep_eq :
        (⟨(w.tail (Fin.last m).castSucc, w.tail (Fin.last m).succ),
          w.tail.step_mem (Fin.last m)⟩ : B) =
        ⟨(w (Fin.last (m + 1)).castSucc, w (Fin.last (m + 1)).succ),
          w.step_mem (Fin.last (m + 1))⟩ := by ext <;> simp [Fin.succ_castSucc, Fin.succ_last]
    have h01 : (⟨(w.init 0, w.init 1), w.init.step_mem 0⟩ : B) =
        ⟨(w 0, w 1), w.step_mem 0⟩ := by ext <;> rfl
    rw [wordInvBranch_succ_apply, congr_fun (ih w.tail) x, Function.comp_apply, htail_init,
      hstep_eq, ← h01, ← wordInvBranch_succ_apply]; rfl

/-- Cylinder interval $I(\underline{a}) := f_{\underline{a}}(I(a_n))$. -/
noncomputable def wordInterval (g : TypeSigmaExpandingMap B) {n : ℕ} (w : AdmissibleWord B n) :
    Set ℝ := g.wordInvBranch w '' g.baseInterval w.last
lemma wordInterval_def (g : TypeSigmaExpandingMap B) {n : ℕ} (w : AdmissibleWord B n) :
    g.wordInterval w = g.wordInvBranch w '' g.baseInterval w.last := rfl
@[simp, grind =] lemma wordInterval_zero (g : TypeSigmaExpandingMap B) (w : AdmissibleWord B 0) :
    g.wordInterval w = g.baseInterval w.head := by simp [wordInterval_def, wordInvBranch_zero]

lemma mapsTo_wordInvBranch (g : TypeSigmaExpandingMap B) :
    ∀ {n : ℕ} (w : AdmissibleWord B n),
      MapsTo (g.wordInvBranch w) (g.baseInterval w.last) (g.baseInterval w.head)
  | 0, _ => fun _ hx ↦ hx
  | _ + 1, w => fun _ hx ↦
      g.sub_subset_base ⟨(w 0, w 1), w.step_mem 0⟩
        (g.mapsTo_invBranch ⟨(w 0, w 1), w.step_mem 0⟩
          (by simpa using g.mapsTo_wordInvBranch w.tail (by simpa using hx)))

lemma wordInterval_subset_base (g : TypeSigmaExpandingMap B) {n : ℕ} (w : AdmissibleWord B n) :
    g.wordInterval w ⊆ g.baseInterval w.head := (g.mapsTo_wordInvBranch w).image_subset

lemma wordInterval_succ_eq_image (g : TypeSigmaExpandingMap B) {n : ℕ}
    (w : AdmissibleWord B (n + 1)) :
    g.wordInterval w = g.invBranch ⟨(w 0, w 1), w.step_mem 0⟩ '' g.wordInterval w.tail := by
  rw [wordInterval_def, wordInvBranch_succ, image_comp, ← AdmissibleWord.tail_last w,
    ← wordInterval_def]

lemma strictMonoOn_or_strictAntiOn_wordInvBranch (g : TypeSigmaExpandingMap B) :
    ∀ {n : ℕ} (w : AdmissibleWord B n),
      StrictMonoOn (g.wordInvBranch w) (g.baseInterval w.last) ∨
        StrictAntiOn (g.wordInvBranch w) (g.baseInterval w.last)
  | 0, _ => Or.inl fun _ _ _ _ hxy ↦ hxy
  | _ + 1, w => by
      have hm : MapsTo (g.wordInvBranch w.tail) (g.baseInterval w.last) (g.baseInterval (w 1)) :=
        by simpa using g.mapsTo_wordInvBranch w.tail
      rcases g.strictMonoOn_or_strictAntiOn_invBranch ⟨(w 0, w 1), w.step_mem 0⟩ with h1 | h1 <;>
        rcases g.strictMonoOn_or_strictAntiOn_wordInvBranch w.tail with h2 | h2
      · exact Or.inl fun x hx y hy hxy ↦
          h1 (hm hx) (hm hy) (h2 (by simpa using hx) (by simpa using hy) hxy)
      · exact Or.inr fun x hx y hy hxy ↦
          h1 (hm hy) (hm hx) (h2 (by simpa using hx) (by simpa using hy) hxy)
      · exact Or.inr fun x hx y hy hxy ↦
          h1 (hm hx) (hm hy) (h2 (by simpa using hx) (by simpa using hy) hxy)
      · exact Or.inl fun x hx y hy hxy ↦
          h1 (hm hy) (hm hx) (h2 (by simpa using hx) (by simpa using hy) hxy)

lemma injOn_wordInvBranch (g : TypeSigmaExpandingMap B) {n : ℕ} (w : AdmissibleWord B n) :
    InjOn (g.wordInvBranch w) (g.baseInterval w.last) :=
  (g.strictMonoOn_or_strictAntiOn_wordInvBranch w).elim StrictMonoOn.injOn StrictAntiOn.injOn

lemma contDiffOn_wordInvBranch (g : TypeSigmaExpandingMap B) :
    ∀ {n : ℕ} (w : AdmissibleWord B n),
      ContDiffOn ℝ 1 (g.wordInvBranch w) (g.baseInterval w.last)
  | 0, _ => contDiffOn_id
  | _ + 1, w => (g.contDiffOn_invBranch ⟨(w 0, w 1), w.step_mem 0⟩).comp
      (by simpa using g.contDiffOn_wordInvBranch w.tail)
      (by simpa using g.mapsTo_wordInvBranch w.tail)

lemma continuousOn_wordInvBranch (g : TypeSigmaExpandingMap B) {n : ℕ} (w : AdmissibleWord B n) :
    ContinuousOn (g.wordInvBranch w) (g.baseInterval w.last) :=
  (g.contDiffOn_wordInvBranch w).continuousOn

/-- Left endpoint of the cylinder interval $I(\underline{a})$. -/
noncomputable def wordLeft (g : TypeSigmaExpandingMap B) {n : ℕ} (w : AdmissibleWord B n) : ℝ :=
  min (g.wordInvBranch w (g.baseLeft w.last)) (g.wordInvBranch w (g.baseRight w.last))

/-- Right endpoint of the cylinder interval $I(\underline{a})$. -/
noncomputable def wordRight (g : TypeSigmaExpandingMap B) {n : ℕ} (w : AdmissibleWord B n) : ℝ :=
  max (g.wordInvBranch w (g.baseLeft w.last)) (g.wordInvBranch w (g.baseRight w.last))

/-- Every cylinder interval $I(\underline{a})$ equals `[wordLeft g w, wordRight g w]`. -/
theorem wordInterval_eq_Icc (g : TypeSigmaExpandingMap B) {n : ℕ} (w : AdmissibleWord B n) :
    g.wordInterval w = Icc (g.wordLeft w) (g.wordRight w) := by
  have hle : g.baseLeft w.last ≤ g.baseRight w.last := (g.lt_base w.last).le
  have hL : g.baseLeft w.last ∈ g.baseInterval w.last := left_mem_Icc.mpr hle
  have hR : g.baseRight w.last ∈ g.baseInterval w.last := right_mem_Icc.mpr hle
  rcases g.strictMonoOn_or_strictAntiOn_wordInvBranch w with hmono | hanti
  · have hlt := hmono hL hR (g.lt_base w.last)
    rw [wordInterval_def, baseInterval_def,
      (g.continuousOn_wordInvBranch w).image_Icc_of_monotoneOn hle hmono.monotoneOn,
      wordLeft, wordRight, min_eq_left hlt.le, max_eq_right hlt.le]
  · have hlt := hanti hL hR (g.lt_base w.last)
    rw [wordInterval_def, baseInterval_def,
      (g.continuousOn_wordInvBranch w).image_Icc_of_antitoneOn hle hanti.antitoneOn,
      wordLeft, wordRight, min_eq_right hlt.le, max_eq_left hlt.le]

lemma lt_wordInterval (g : TypeSigmaExpandingMap B) {n : ℕ} (w : AdmissibleWord B n) :
    g.wordLeft w < g.wordRight w := by
  have hle : g.baseLeft w.last ≤ g.baseRight w.last := (g.lt_base w.last).le
  exact min_lt_max.mpr fun heq ↦ (g.lt_base w.last).ne
    ((g.injOn_wordInvBranch w) (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) heq)

/-- Length $|I(\underline{a})| = \text{wordRight } w - \text{wordLeft } w$. -/
noncomputable def wordLength (g : TypeSigmaExpandingMap B) {n : ℕ} (w : AdmissibleWord B n) : ℝ :=
  g.wordRight w - g.wordLeft w
lemma wordLength_def (g : TypeSigmaExpandingMap B) {n : ℕ} (w : AdmissibleWord B n) :
    g.wordLength w = g.wordRight w - g.wordLeft w := rfl
lemma wordLength_eq_abs_sub (g : TypeSigmaExpandingMap B) {n : ℕ} (w : AdmissibleWord B n) :
    g.wordLength w =
      |g.wordInvBranch w (g.baseRight w.last) - g.wordInvBranch w (g.baseLeft w.last)| := by
  rw [wordLength, wordRight, wordLeft, max_comm, min_comm, max_sub_min_eq_abs, abs_sub_comm]
lemma wordLength_pos (g : TypeSigmaExpandingMap B) {n : ℕ} (w : AdmissibleWord B n) :
    0 < g.wordLength w := sub_pos.mpr (g.lt_wordInterval w)
@[simp, grind =] lemma wordLength_zero (g : TypeSigmaExpandingMap B) (w : AdmissibleWord B 0) :
    g.wordLength w = g.baseLength w.head := by
  have hlast : w.last = w.head := rfl
  rw [wordLength_eq_abs_sub, wordInvBranch_zero_apply, wordInvBranch_zero_apply, hlast,
    ← baseLength_def, abs_of_pos (g.baseLength_pos w.head)]

lemma dist_wordInvBranch_le (g : TypeSigmaExpandingMap B) :
    ∀ {n : ℕ} (w : AdmissibleWord B n) {x y : ℝ},
      x ∈ g.baseInterval w.last → y ∈ g.baseInterval w.last →
        |g.wordInvBranch w x - g.wordInvBranch w y| ≤ g.contractionRate ^ n * |x - y|
  | 0, _, _, _, _, _ => by simp
  | n + 1, w, x, y, hx, hy => by
      rw [wordInvBranch_succ_apply, wordInvBranch_succ_apply]
      have hx_t : g.wordInvBranch w.tail x ∈ g.baseInterval (w 1) :=
        by simpa using g.mapsTo_wordInvBranch w.tail (by simpa using hx)
      have hy_t : g.wordInvBranch w.tail y ∈ g.baseInterval (w 1) :=
        by simpa using g.mapsTo_wordInvBranch w.tail (by simpa using hy)
      calc
        |g.invBranch ⟨(w 0, w 1), w.step_mem 0⟩ (g.wordInvBranch w.tail x) -
            g.invBranch ⟨(w 0, w 1), w.step_mem 0⟩ (g.wordInvBranch w.tail y)|
          ≤ g.contractionRate * |g.wordInvBranch w.tail x - g.wordInvBranch w.tail y| :=
            g.dist_invBranch_le ⟨(w 0, w 1), w.step_mem 0⟩ hx_t hy_t
        _ ≤ g.contractionRate * (g.contractionRate ^ n * |x - y|) :=
            mul_le_mul_of_nonneg_left
              (g.dist_wordInvBranch_le w.tail (by simpa using hx) (by simpa using hy))
              g.contractionRate_pos.le
        _ = g.contractionRate ^ (n + 1) * |x - y| := by ring

/-- Maximum length of any base interval $I(a)$ across $a \in A$. -/
noncomputable def maxBaseLength (g : TypeSigmaExpandingMap B) : ℝ :=
  if hA : (Finset.univ : Finset A).Nonempty then Finset.univ.sup' hA g.baseLength else 1
lemma baseLength_le_maxBaseLength (g : TypeSigmaExpandingMap B) (a : A) :
    g.baseLength a ≤ g.maxBaseLength := by
  have hA : (Finset.univ : Finset A).Nonempty := ⟨a, Finset.mem_univ a⟩
  unfold maxBaseLength; rw [dite_eq_left hA]; exact Finset.le_sup' g.baseLength (Finset.mem_univ a)
lemma maxBaseLength_pos (g : TypeSigmaExpandingMap B) : 0 < g.maxBaseLength := by
  unfold maxBaseLength; split_ifs with hA
  · rcases hA with ⟨a, ha⟩; exact (g.baseLength_pos a).trans_le (Finset.le_sup' g.baseLength ha)
  · norm_num

/-- Minimum length of any base interval $I(a)$ across $a \in A$. -/
noncomputable def minBaseLength (g : TypeSigmaExpandingMap B) : ℝ :=
  if hA : (Finset.univ : Finset A).Nonempty then Finset.univ.inf' hA g.baseLength else 1
lemma minBaseLength_le_baseLength (g : TypeSigmaExpandingMap B) (a : A) :
    g.minBaseLength ≤ g.baseLength a := by
  have hA : (Finset.univ : Finset A).Nonempty := ⟨a, Finset.mem_univ a⟩
  unfold minBaseLength; rw [dite_eq_left hA]; exact Finset.inf'_le g.baseLength (Finset.mem_univ a)
lemma minBaseLength_pos (g : TypeSigmaExpandingMap B) : 0 < g.minBaseLength := by
  unfold minBaseLength; split_ifs with hA
  · rw [Finset.lt_inf'_iff]; intro a _; exact g.baseLength_pos a
  · norm_num

/-- Geometric decay of cylinder interval lengths: $|I(\underline{a})| \le \lambda^n L_{\max}$. -/
theorem wordLength_le_geometric (g : TypeSigmaExpandingMap B) {n : ℕ} (w : AdmissibleWord B n) :
    g.wordLength w ≤ g.contractionRate ^ n * g.maxBaseLength := by
  rw [wordLength_eq_abs_sub]
  have hle : g.baseLeft w.last ≤ g.baseRight w.last := (g.lt_base w.last).le
  calc
    |g.wordInvBranch w (g.baseRight w.last) - g.wordInvBranch w (g.baseLeft w.last)|
      ≤ g.contractionRate ^ n * |g.baseRight w.last - g.baseLeft w.last| :=
        g.dist_wordInvBranch_le w (right_mem_Icc.mpr hle) (left_mem_Icc.mpr hle)
    _ = g.contractionRate ^ n * g.baseLength w.last := by
        rw [← baseLength_def, abs_of_pos (g.baseLength_pos w.last)]
    _ ≤ g.contractionRate ^ n * g.maxBaseLength :=
        mul_le_mul_of_nonneg_left (g.baseLength_le_maxBaseLength w.last)
          (pow_nonneg g.contractionRate_pos.le n)

/-- Antitonicity of suffix cylinder lengths. -/
lemma wordLength_thetaSuffix_anti (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B) :
    Antitone (fun n : ℕ ↦ g.wordLength (thetaSuffix θ n)) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have htail : (thetaSuffix θ (n + 1)).tail = thetaSuffix θ n := by
    ext i; simp only [AdmissibleWord.tail_apply, thetaSuffix_apply, Fin.val_succ]
    exact congrArg _ (Subtype.ext (by dsimp; omega))
  let e : B := ⟨(thetaSuffix θ (n + 1) 0, thetaSuffix θ (n + 1) 1),
    (thetaSuffix θ (n + 1)).step_mem 0⟩
  have hle : g.baseLeft (thetaZero θ) ≤ g.baseRight (thetaZero θ) := (g.lt_base _).le
  have hlast_n : (thetaSuffix θ n).last = thetaZero θ := thetaSuffix_last θ n
  have hL : g.baseLeft (thetaZero θ) ∈ g.baseInterval (thetaSuffix θ n).last := by
    rw [hlast_n]; exact left_mem_Icc.mpr hle
  have hR : g.baseRight (thetaZero θ) ∈ g.baseInterval (thetaSuffix θ n).last := by
    rw [hlast_n]; exact right_mem_Icc.mpr hle
  have hhead_eq : (thetaSuffix θ n).head = e.1.2 := by
    rw [AdmissibleWord.head_def, thetaSuffix_apply]
    change θ ⟨(0 : ℤ) - (n : ℤ), _⟩ = θ ⟨(1 : ℤ) - ((n + 1 : ℕ) : ℤ), _⟩
    exact congrArg _ (Subtype.ext (by dsimp; omega))
  have heL : g.wordInvBranch (thetaSuffix θ n) (g.baseLeft (thetaZero θ)) ∈
      g.baseInterval e.1.2 := hhead_eq ▸ g.mapsTo_wordInvBranch (thetaSuffix θ n) hL
  have heR : g.wordInvBranch (thetaSuffix θ n) (g.baseRight (thetaZero θ)) ∈
      g.baseInterval e.1.2 := hhead_eq ▸ g.mapsTo_wordInvBranch (thetaSuffix θ n) hR
  calc
    g.wordLength (thetaSuffix θ (n + 1))
      = |g.invBranch e (g.wordInvBranch (thetaSuffix θ n) (g.baseRight (thetaZero θ))) -
          g.invBranch e (g.wordInvBranch (thetaSuffix θ n) (g.baseLeft (thetaZero θ)))| := by
        rw [wordLength_eq_abs_sub, thetaSuffix_last, wordInvBranch_succ_apply,
          wordInvBranch_succ_apply, htail]
    _ ≤ g.contractionRate *
        |g.wordInvBranch (thetaSuffix θ n) (g.baseRight (thetaZero θ)) -
          g.wordInvBranch (thetaSuffix θ n) (g.baseLeft (thetaZero θ))| :=
        g.dist_invBranch_le e heR heL
    _ ≤ 1 * g.wordLength (thetaSuffix θ n) := by
        rw [wordLength_eq_abs_sub, thetaSuffix_last]
        exact mul_le_mul_of_nonneg_right g.contractionRate_lt_one.le (abs_nonneg _)
    _ = g.wordLength (thetaSuffix θ n) := one_mul _

lemma wordLength_pos_lower_bound (g : TypeSigmaExpandingMap B) :
    ∀ {n : ℕ} (w : AdmissibleWord B n),
      g.minContractionRate ^ n * g.minBaseLength ≤ g.wordLength w
  | 0, w => by simpa [wordLength_zero] using g.minBaseLength_le_baseLength w.head
  | n + 1, w => by
      let e : B := ⟨(w 0, w 1), w.step_mem 0⟩
      have hsub : g.wordInterval w.tail ⊆ g.baseInterval e.1.2 :=
        by simpa [e] using g.wordInterval_subset_base w.tail
      have hWL : g.wordLeft w.tail ∈ g.baseInterval e.1.2 := by
        apply hsub; rw [g.wordInterval_eq_Icc w.tail]
        exact left_mem_Icc.mpr (g.lt_wordInterval _).le
      have hWR : g.wordRight w.tail ∈ g.baseInterval e.1.2 := by
        apply hsub; rw [g.wordInterval_eq_Icc w.tail]
        exact right_mem_Icc.mpr (g.lt_wordInterval _).le
      have heq_img : g.wordInterval w = Icc (min (g.invBranch e (g.wordLeft w.tail))
          (g.invBranch e (g.wordRight w.tail)))
          (max (g.invBranch e (g.wordLeft w.tail)) (g.invBranch e (g.wordRight w.tail))) := by
        rw [g.wordInterval_succ_eq_image w, g.wordInterval_eq_Icc w.tail]
        have hle := (g.lt_wordInterval w.tail).le
        have hcont := (g.continuousOn_invBranch e).mono (Icc_subset_Icc hWL.1 hWR.2)
        rcases g.strictMonoOn_or_strictAntiOn_invBranch e with hm | ha
        · have hlt := hm hWL hWR (g.lt_wordInterval w.tail)
          rw [hcont.image_Icc_of_monotoneOn hle (hm.mono (Icc_subset_Icc hWL.1 hWR.2)).monotoneOn,
            min_eq_left hlt.le, max_eq_right hlt.le]
        · have hlt := ha hWL hWR (g.lt_wordInterval w.tail)
          rw [hcont.image_Icc_of_antitoneOn hle (ha.mono (Icc_subset_Icc hWL.1 hWR.2)).antitoneOn,
            min_eq_right hlt.le, max_eq_left hlt.le]
      have hlen : g.wordLength w =
          |g.invBranch e (g.wordRight w.tail) - g.invBranch e (g.wordLeft w.tail)| := by
        have hIcc := (g.wordInterval_eq_Icc w).symm.trans heq_img
        rcases (Icc_eq_Icc_iff (g.lt_wordInterval w).le).mp hIcc with ⟨hL_eq, hR_eq⟩
        rw [wordLength_def, hL_eq, hR_eq, max_comm, min_comm, max_sub_min_eq_abs, abs_sub_comm]
      have hmax_pos : 0 < g.maxExpansion :=
        (zero_lt_one.trans g.one_lt_minExpansion).trans_le g.minExpansion_le_maxExpansion
      have hmvt : g.wordLength w.tail ≤
          g.maxExpansion *
            |g.invBranch e (g.wordRight w.tail) - g.invBranch e (g.wordLeft w.tail)| := by
        have hlip : LipschitzOnWith (Real.toNNReal g.maxExpansion) (g.branch e)
            (g.subInterval e) := by
          refine Convex.lipschitzOnWith_of_nnNorm_derivWithin_le (convex_Icc _ _)
            (fun t ht ↦ (g.differentiableAt_branch e ht).differentiableWithinAt) fun t ht ↦ ?_
          have hd : derivWithin (g.branch e) (g.subInterval e) t = deriv (g.branch e) t :=
            (g.differentiableAt_branch e ht).hasDerivAt.hasDerivWithinAt.derivWithin
              (uniqueDiffOn_Icc (g.lt_sub e) t ht)
          rw [hd, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
            Real.coe_toNNReal _ hmax_pos.le]
          exact g.abs_deriv_branch_le_maxExpansion e ht
        have hd := hlip.dist_le_mul _ (g.mapsTo_invBranch e hWR) _ (g.mapsTo_invBranch e hWL)
        rw [Real.dist_eq, Real.dist_eq, g.branch_invBranch e hWR, g.branch_invBranch e hWL,
          ← wordLength_def, abs_of_pos (g.wordLength_pos w.tail),
          Real.coe_toNNReal _ hmax_pos.le] at hd
        exact hd
      have hdiv : g.minContractionRate * g.wordLength w.tail ≤ g.wordLength w := by
        rw [hlen, minContractionRate, inv_mul_le_iff₀ hmax_pos]; exact hmvt
      calc
        g.minContractionRate ^ (n + 1) * g.minBaseLength
          = g.minContractionRate * (g.minContractionRate ^ n * g.minBaseLength) := by ring
        _ ≤ g.minContractionRate * g.wordLength w.tail :=
            mul_le_mul_of_nonneg_left (g.wordLength_pos_lower_bound w.tail)
              g.minContractionRate_pos.le
        _ ≤ g.wordLength w := hdiv

/-- Maximal forward-invariant Cantor set $K = \bigcap_{n \ge 0} g^{-n}(\bigcup_{\mathcal{B}} I(e))$
defined inside the disjoint union $\Sigma_a I(a) \times \{a\}$. -/
def cantorSet (g : TypeSigmaExpandingMap B) : Set (ℝ × A) :=
  {p | ∀ n : ℕ, ∃ (w : AdmissibleWord B n), w.head = p.2 ∧ p.1 ∈ g.wordInterval w}

lemma cantorSet_def (g : TypeSigmaExpandingMap B) :
    g.cantorSet =
      {p | ∀ n : ℕ, ∃ (w : AdmissibleWord B n), w.head = p.2 ∧ p.1 ∈ g.wordInterval w} := rfl

@[simp, grind =]
lemma mem_cantorSet_iff (g : TypeSigmaExpandingMap B) (p : ℝ × A) :
    p ∈ g.cantorSet ↔
      ∀ n : ℕ, ∃ (w : AdmissibleWord B n), w.head = p.2 ∧ p.1 ∈ g.wordInterval w := Iff.rfl

end TypeSigmaExpandingMap

/-! ### 3. Ultrametric distance on the left shift space -/

/-- Ultrametric distance $d(\underline{\theta}_1, \underline{\theta}_2)$ on $\Sigma^-$. -/
noncomputable def leftShiftDist (g : TypeSigmaExpandingMap B) (θ₁ θ₂ : LeftShiftSpace B) : ℝ :=
  let _ := Classical.decEq (LeftShiftSpace B)
  if θ₁ = θ₂ then 0
  else if thetaZero θ₁ ≠ thetaZero θ₂ then 1
  else g.wordLength (thetaSuffix θ₁ (commonSuffixLen θ₁ θ₂))

lemma leftShiftDist_def (g : TypeSigmaExpandingMap B) (θ₁ θ₂ : LeftShiftSpace B) :
    leftShiftDist g θ₁ θ₂ =
      (let _ := Classical.decEq (LeftShiftSpace B)
       if θ₁ = θ₂ then 0
       else if thetaZero θ₁ ≠ thetaZero θ₂ then 1
       else g.wordLength (thetaSuffix θ₁ (commonSuffixLen θ₁ θ₂))) := rfl
@[simp, grind =] lemma leftShiftDist_self (g : TypeSigmaExpandingMap B) (θ : LeftShiftSpace B) :
    leftShiftDist g θ θ = 0 := by simp [leftShiftDist]

lemma leftShiftDist_comm (g : TypeSigmaExpandingMap B) (θ₁ θ₂ : LeftShiftSpace B) :
    leftShiftDist g θ₁ θ₂ = leftShiftDist g θ₂ θ₁ := by
  classical
  by_cases h12 : θ₁ = θ₂
  · subst h12; rfl
  · have h21 : θ₂ ≠ θ₁ := Ne.symm h12
    by_cases h0 : thetaZero θ₁ = thetaZero θ₂
    · have hsuf := thetaSuffix_eq_of_le_commonSuffixLen h12 h0 le_rfl
      simp only [leftShiftDist, h12, h21, ↓reduceIte, h0, ne_eq, not_true_eq_false]
      rw [commonSuffixLen_comm θ₂ θ₁, hsuf]
    · simp [leftShiftDist, h12, h21, h0, Ne.symm h0]

lemma leftShiftDist_nonneg (g : TypeSigmaExpandingMap B) (θ₁ θ₂ : LeftShiftSpace B) :
    0 ≤ leftShiftDist g θ₁ θ₂ := by
  classical
  unfold leftShiftDist; split_ifs
  · exact le_rfl
  · exact zero_le_one
  · exact (g.wordLength_pos _).le

lemma eq_of_leftShiftDist_eq_zero (g : TypeSigmaExpandingMap B) {θ₁ θ₂ : LeftShiftSpace B}
    (h : leftShiftDist g θ₁ θ₂ = 0) : θ₁ = θ₂ := by
  classical
  by_contra hne; unfold leftShiftDist at h
  rw [ite_eq_right_iff.mpr fun heq ↦ False.elim (hne heq)] at h
  by_cases h0 : thetaZero θ₁ ≠ thetaZero θ₂
  · rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot h0)] at h; norm_num at h
  · push Not at h0
    rw [ite_eq_right_iff.mpr fun hne0 ↦ False.elim (hne0 h0)] at h
    exact (g.wordLength_pos _).ne' h

/-- Strong ultrametric inequality for `leftShiftDist g` when all base intervals have unit length. -/
theorem leftShiftDist_triangle_max (g : TypeSigmaExpandingMap B)
    (hunit : ∀ a : A, g.baseRight a - g.baseLeft a = 1)
    (θ₁ θ₂ θ₃ : LeftShiftSpace B) :
    leftShiftDist g θ₁ θ₃ ≤ max (leftShiftDist g θ₁ θ₂) (leftShiftDist g θ₂ θ₃) := by
  classical
  have hle_one : ∀ τ₁ τ₂ : LeftShiftSpace B, leftShiftDist g τ₁ τ₂ ≤ 1 := by
    intro τ₁ τ₂; unfold leftShiftDist; split_ifs
    · norm_num
    · exact le_rfl
    · have hanti : g.wordLength (thetaSuffix τ₁ (commonSuffixLen τ₁ τ₂)) ≤
          g.wordLength (thetaSuffix τ₁ 0) := g.wordLength_thetaSuffix_anti τ₁ (Nat.zero_le _)
      refine hanti.trans ?_
      rw [thetaSuffix_zero, g.wordLength_zero, AdmissibleWord.head_def, AdmissibleWord.nil_apply,
        g.baseLength_def, hunit (thetaZero τ₁)]
  by_cases h13 : θ₁ = θ₃
  · subst h13; rw [leftShiftDist_self]; exact le_max_of_le_left (leftShiftDist_nonneg g θ₁ θ₂)
  by_cases h12 : θ₁ = θ₂
  · subst h12; exact le_max_right _ _
  by_cases h23 : θ₂ = θ₃
  · subst h23; exact le_max_left _ _
  by_cases h0_12 : thetaZero θ₁ ≠ thetaZero θ₂
  · have hd12 : leftShiftDist g θ₁ θ₂ = 1 := by simp [leftShiftDist, h12, h0_12]
    rw [hd12]; exact (hle_one θ₁ θ₃).trans (le_max_left _ _)
  push Not at h0_12
  by_cases h0_23 : thetaZero θ₂ ≠ thetaZero θ₃
  · have hd23 : leftShiftDist g θ₂ θ₃ = 1 := by simp [leftShiftDist, h23, h0_23]
    rw [hd23]; exact (hle_one θ₁ θ₃).trans (le_max_right _ _)
  push Not at h0_23
  have h0_13 : thetaZero θ₁ = thetaZero θ₃ := h0_12.trans h0_23
  have hm_le_13 : min (commonSuffixLen θ₁ θ₂) (commonSuffixLen θ₂ θ₃) ≤ commonSuffixLen θ₁ θ₃ := by
    by_contra hlt; push Not at hlt
    have hk12 : commonSuffixLen θ₁ θ₃ + 1 ≤ commonSuffixLen θ₁ θ₂ :=
      Nat.succ_le_of_lt (lt_of_lt_of_le hlt (min_le_left _ _))
    have hk23 : commonSuffixLen θ₁ θ₃ + 1 ≤ commonSuffixLen θ₂ θ₃ :=
      Nat.succ_le_of_lt (lt_of_lt_of_le hlt (min_le_right _ _))
    have eq1 := thetaAt_eq_of_le_commonSuffixLen h12 h0_12 hk12
    have eq2 := thetaAt_eq_of_le_commonSuffixLen h23 h0_23 hk23
    exact thetaAt_ne_succ_commonSuffixLen h13 h0_13 (eq1.trans eq2)
  have hd13 : leftShiftDist g θ₁ θ₃ = g.wordLength (thetaSuffix θ₁ (commonSuffixLen θ₁ θ₃)) := by
    simp [leftShiftDist, h13, h0_13]
  have hd12 : leftShiftDist g θ₁ θ₂ = g.wordLength (thetaSuffix θ₁ (commonSuffixLen θ₁ θ₂)) := by
    simp [leftShiftDist, h12, h0_12]
  have hd23 : leftShiftDist g θ₂ θ₃ = g.wordLength (thetaSuffix θ₂ (commonSuffixLen θ₂ θ₃)) := by
    simp [leftShiftDist, h23, h0_23]
  rw [hd13, hd12, hd23]
  have hstep : g.wordLength (thetaSuffix θ₁ (commonSuffixLen θ₁ θ₃)) ≤
      g.wordLength (thetaSuffix θ₁ (min (commonSuffixLen θ₁ θ₂) (commonSuffixLen θ₂ θ₃))) :=
    g.wordLength_thetaSuffix_anti θ₁ hm_le_13
  rcases min_cases (commonSuffixLen θ₁ θ₂) (commonSuffixLen θ₂ θ₃) with ⟨hm_eq, _⟩ | ⟨hm_eq, hle⟩
  · rw [hm_eq] at hstep; exact hstep.trans (le_max_left _ _)
  · rw [hm_eq, thetaSuffix_eq_of_le_commonSuffixLen h12 h0_12 hle.le] at hstep
    exact hstep.trans (le_max_right _ _)

/-- Equivalence between open sets in the subspace product topology on `LeftShiftSpace B` and
$\varepsilon$-ball openness for `leftShiftDist g`. -/
theorem isOpen_iff_leftShiftDist (g : TypeSigmaExpandingMap B) (s : Set (LeftShiftSpace B)) :
    IsOpen s ↔ ∀ θ ∈ s, ∃ ε > 0, ∀ τ, leftShiftDist g θ τ < ε → τ ∈ s := by
  constructor
  · intro hs θ hθ
    let _ : TopologicalSpace A := ⊥; have _ : DiscreteTopology A := ⟨rfl⟩
    rw [isOpen_induced_iff] at hs
    rcases hs with ⟨U, hU_open, rfl⟩
    have hmem_nhds : U ∈ 𝓝 θ.seq := hU_open.mem_nhds hθ
    rw [nhds_pi, Filter.mem_pi'] at hmem_nhds
    rcases hmem_nhds with ⟨I, t, ht_nhds, hIt_sub⟩
    let M : ℕ := I.sup fun z ↦ (-z.1).toNat
    have hpos : 0 < min (1 / 2 : ℝ) (g.minContractionRate ^ (M + 1) * g.minBaseLength) :=
      lt_min (by norm_num) (mul_pos (pow_pos g.minContractionRate_pos _) g.minBaseLength_pos)
    refine ⟨min (1 / 2) (g.minContractionRate ^ (M + 1) * g.minBaseLength), hpos, fun τ hdist ↦ ?_⟩
    apply hIt_sub; intro z hzI
    suffices h_eq : τ z = θ z by change τ z ∈ t z; rw [h_eq]; exact mem_of_mem_nhds (ht_nhds z)
    by_cases hθτ : θ = τ
    · subst hθτ; rfl
    have h0 : thetaZero θ = thetaZero τ := by
      by_contra hne0
      have hd1 : leftShiftDist g θ τ = 1 := by classical simp [leftShiftDist, hθτ, hne0]
      linarith [min_le_left (1 / 2 : ℝ) (g.minContractionRate ^ (M + 1) * g.minBaseLength)]
    have hd_eq : leftShiftDist g θ τ = g.wordLength (thetaSuffix θ (commonSuffixLen θ τ)) := by
      classical simp [leftShiftDist, hθτ, h0]
    have hlen_lt : g.wordLength (thetaSuffix θ (commonSuffixLen θ τ)) <
        g.minContractionRate ^ (M + 1) * g.minBaseLength :=
      (hd_eq ▸ hdist).trans_le (min_le_right _ _)
    have hM_lt : M < commonSuffixLen θ τ := by
      by_contra hle; push Not at hle
      have hlow := g.wordLength_pos_lower_bound (thetaSuffix θ (commonSuffixLen θ τ))
      have hpow : g.minContractionRate ^ (M + 1) ≤
          g.minContractionRate ^ commonSuffixLen θ τ :=
        pow_le_pow_of_le_one g.minContractionRate_pos.le
          (g.minContractionRate_le_contractionRate.trans g.contractionRate_lt_one.le) (by omega)
      have hge := (mul_le_mul_of_nonneg_right hpow g.minBaseLength_pos.le).trans hlow
      linarith
    have hz_le : (-z.1).toNat ≤ M :=
      Finset.le_sup (f := fun w : {z : ℤ // z ≤ 0} ↦ (-w.1).toNat) hzI
    have hz_eq_at : θ z = thetaAt θ (-z.1).toNat :=
      congrArg _ (Subtype.ext (by have := z.2; dsimp; omega))
    have hτ_eq_at : τ z = thetaAt τ (-z.1).toNat :=
      congrArg _ (Subtype.ext (by have := z.2; dsimp; omega))
    rw [hz_eq_at, hτ_eq_at]
    exact (thetaAt_eq_of_le_commonSuffixLen hθτ h0 (hz_le.trans hM_lt.le)).symm
  · intro H; rw [isOpen_iff_forall_mem_open]; intro θ hθ
    rcases H θ hθ with ⟨ε, hε, hball⟩
    have htend : Tendsto (fun n : ℕ ↦ g.contractionRate ^ n * g.maxBaseLength) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one g.contractionRate_pos.le
        g.contractionRate_lt_one).mul_const g.maxBaseLength
    rcases (htend.eventually (gt_mem_nhds hε)).exists with ⟨N, hN⟩
    let cyl : Set (LeftShiftSpace B) := {τ | ∀ k ≤ N, thetaAt τ k = thetaAt θ k}
    refine ⟨cyl, fun τ hτ ↦ hball τ ?_, ?_, fun _ _ ↦ rfl⟩
    · by_cases hθτ : θ = τ
      · subst hθτ; simpa using hε
      have h0 : thetaZero θ = thetaZero τ := (hτ 0 (Nat.zero_le N)).symm
      have hd_eq : leftShiftDist g θ τ = g.wordLength (thetaSuffix θ (commonSuffixLen θ τ)) := by
        classical simp [leftShiftDist, hθτ, h0]
      have hN_le : N ≤ commonSuffixLen θ τ := by
        by_contra hlt; push Not at hlt
        exact thetaAt_ne_succ_commonSuffixLen hθτ h0 (hτ (commonSuffixLen θ τ + 1) (by omega)).symm
      rw [hd_eq]
      exact ((g.wordLength_thetaSuffix_anti θ hN_le).trans
        (g.wordLength_le_geometric (thetaSuffix θ N))).trans_lt hN
    · have hcyl_eq : cyl = ⋂ k ∈ Finset.range (N + 1),
          (fun τ : LeftShiftSpace B ↦ τ ⟨-(k : ℤ), by omega⟩) ⁻¹' {thetaAt θ k} := by
        ext τ; simp only [cyl, Set.mem_ofPred_eq, mem_iInter, Finset.mem_range, Nat.lt_succ_iff,
          mem_preimage, mem_singleton_iff, thetaAt_apply]
      rw [hcyl_eq]
      refine isOpen_biInter_finset fun k _ ↦ ?_
      let _ : TopologicalSpace A := ⊥; have _ : DiscreteTopology A := ⟨rfl⟩
      exact (isOpen_discrete ({thetaAt θ k} : Set A)).preimage
        (continuous_eval_leftShift ⟨-(k : ℤ), by omega⟩)

/-- Canonical `MetricSpace` structure on `LeftShiftSpace B` induced by `leftShiftDist g`. -/
@[instance_reducible]
noncomputable def metricSpaceLeftShiftOfUnitBase (g : TypeSigmaExpandingMap B)
    (hunit : ∀ a : A, g.baseRight a - g.baseLeft a = 1) :
    MetricSpace (LeftShiftSpace B) :=
  MetricSpace.ofDistTopology (leftShiftDist g)
    (leftShiftDist_self g)
    (leftShiftDist_comm g)
    (fun x y z ↦ (leftShiftDist_triangle_max g hunit x y z).trans
      (max_le_add_of_nonneg (leftShiftDist_nonneg g x y) (leftShiftDist_nonneg g y z)))
    (isOpen_iff_leftShiftDist g)
    (fun _ _ ↦ eq_of_leftShiftDist_eq_zero g)

/-- Under unit base-interval lengths, `metricSpaceLeftShiftOfUnitBase g hunit` satisfies
`IsUltrametricDist`. -/
theorem isUltrametricDist_leftShiftOfUnitBase (g : TypeSigmaExpandingMap B)
    (hunit : ∀ a : A, g.baseRight a - g.baseLeft a = 1) :
    @IsUltrametricDist (LeftShiftSpace B) (metricSpaceLeftShiftOfUnitBase g hunit).toDist :=
  @IsUltrametricDist.mk (LeftShiftSpace B) (metricSpaceLeftShiftOfUnitBase g hunit).toDist
    (leftShiftDist_triangle_max g hunit)

end ExpandingMap

end Papers.arxiv_1306_5879
